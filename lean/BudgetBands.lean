import BudgetScales

/-! 以商定行，以余数的单调分段定格。判据等价于行中任意截止位置后面
都可找出一个有界区间，其某个次水平集达到给定的较小秩。 -/
noncomputable section
open Set Ordinal Cardinal Particion592.Rangos.Anclaje
open scoped Ordinal Cardinal
namespace Particion592.Rangos.BudgetRows
universe u
variable {a c : O.{u}} {e : ℕ → O.{u}} {g : O.{u} → ℕ}

structure Bands (a : O.{u}) where
  f : O.{u} → ℕ
  mono : Sube f (Iio (ω^a))
  thin : ∀ i, ¬ Alta (· < ·) a (Fibra f (Iio (ω^a)) i)

def levels (p : 0 < a) (num : Tiene e (ω^a)) : Bands a where
  f := tramo e (ω^a)
  mono := fun _ _ _ hy t => tramo_le num t.le hy
  thin := by
    intro i h
    obtain ⟨x,hx,k⟩ := h.hay
    refine no_cabe id (fun _ _ _ _ => id) p (numTramo num hx).2 ?_ h
    intro y hy
    rw [k,← hy.2]
    exact (numTramo num hy.1).1

def row (a x : O.{u}) := natural (x/(ω^a))
theorem qrow (a : O.{u}) {x} (hx : x < ω^(a+1)) : x/(ω^a) = (row a x : O.{u}) := by
  apply natural_eq
  simpa using (cociente a (b:=1) hx)

def quotient (a : O.{u}) : Bands (a+1) where
  f := row a
  mono := by
    intro x hx y hy t
    have u := Ordinal.div_le_left t.le (ω^a)
    rw [qrow a hx,qrow a hy] at u
    exact Nat.cast_le.mp u
  thin := by
    intro i
    apply fibras (d:=(i:O.{u})) zero_lt_one _ (by rw [opow_one];exact natCast_lt_omega0 _)
    intro x hx
    exact ((qrow a hx.1).trans (congrArg (fun l : ℕ => (l:O.{u})) hx.2)).le

theorem rest_mono (a : O.{u}) (i : ℕ) :
    Creciente (· < ·) (Fibra (row a) (Iio (ω^(a+1))) i) (fun x => x%(ω^a)) := by
  intro x hx y hy t
  apply resto t
  rw [qrow a hx.1,qrow a hy.1,hx.2,hy.2]

theorem in_rest (a x : O.{u}) : x%(ω^a) < ω^a := mod_lt _ (opow_pos _ omega0_pos).ne'

namespace Bands
variable (B : Bands a)
def slice : Slices a where
  row := row a
  part := fun x => B.f (x%(ω^a))
  mono := (quotient a).mono
  thin := (quotient a).thin
  withinRow := fun i x hx y hy t => B.mono _ (in_rest _ _) _ (in_rest _ _)
    (rest_mono a i _ hx _ hy t)
  small := by
    intro i j h
    apply B.thin j
    apply (h.imagen (s:=(· < ·)) (fun x => x%(ω^a))
      (fun _ hx _ hy => rest_mono a i _ hx.1 _ hy.1)).subir
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨in_rest _ _,hx.2⟩

theorem cofinal (n : ℕ) : ∃ x < ω^a, n < B.f x := by
  have full : Alta (· < ·) a (Iio (ω^a)) :=
    Copia.alta ⟨id,fun _ => id,fun _ _ lt _ => lt⟩
  exact (full.above Subset.rfl B.thin n).hay

theorem by_le {x y : O.{u}} (h : x ≤ y) (hy : y < ω^a) : B.f x ≤ B.f y := by
  rcases h.eq_or_lt with rfl|t
  · exact le_rfl
  exact B.mono _ (t.trans hy) _ hy t
end Bands

def Stretch (a : O.{u}) (g : O.{u} → ℕ) (i : ℕ) :=
  ∀ b < a, ∀ l < ω^a, ∃ v < ω^a, ∃ d : ℕ,
    Alta (· < ·) b {x | x < ω^(a+1) ∧ row a x = i ∧
      l < x%(ω^a) ∧ x%(ω^a) < v ∧ g x ≤ d}

def Wide (a : O.{u}) (g : O.{u} → ℕ) := ∀ n : ℕ, ∃ i > n, Stretch a g i

theorem stretch_iff (B : Bands a) (i : ℕ) :
    Stretch a g i ↔ B.slice.good g i := by
  constructor
  · intro h b hb n
    obtain ⟨l,hl,t⟩ := B.cofinal n
    obtain ⟨v,hv,d,big⟩ := h b hb l hl
    obtain ⟨j,_,k⟩ := big.pocos_colores B.slice.part (B.f v+1)
      (fun _ hx => Nat.lt_succ_of_le (B.by_le hx.2.2.2.1.le hv))
    obtain ⟨x,hx⟩ := k.hay
    refine ⟨j,t.trans_le ((B.by_le hx.1.2.2.1.le (in_rest _ _)).trans_eq hx.2),
      d,k.subir (fun _ y => ⟨⟨⟨y.1.1,y.1.2.1⟩,y.2⟩,y.1.2.2.2.2⟩)⟩
  intro h b hb l hl
  obtain ⟨j,r,d,q⟩ := h b hb (B.f l)
  obtain ⟨v,hv,k⟩ := B.cofinal j
  refine ⟨v,hv,d,q.subir ?_⟩
  intro x hx
  have eq : B.f (x%(ω^a)) = j := hx.1.2
  exact ⟨hx.1.1.1,hx.1.1.2,
    lt_of_not_ge (fun u => r.not_ge (eq.ge.trans (B.by_le u hl))),
    lt_of_not_ge (fun u => k.not_ge ((B.by_le u (in_rest _ _)).trans_eq eq)),hx.2⟩

theorem wide_iff (B : Bands a) : Wide a g ↔ B.slice.Grid g := by
  unfold Wide Slices.Grid
  simp only [stretch_iff B]

def third (c : O.{u}) (B : Bands c) (x : O.{u}) := B.f ((x%(ω^(c+1)))%(ω^c))

theorem two_rest (c : O.{u}) (i j : ℕ) :
    Creciente (· < ·) ((quotient c).slice.cell i j) (fun x => (x%(ω^(c+1)))%(ω^c)) :=
  fun x hx y hy t => rest_mono c j _ ⟨in_rest _ _,hx.2⟩ _ ⟨in_rest _ _,hy.2⟩
    (rest_mono (c+1) i x hx.1 y hy.1 t)

theorem third_mono (B : Bands c) (i j : ℕ) :
    Sube (third c B) ((quotient c).slice.cell i j) :=
  fun x hx y hy t => B.mono _ (in_rest _ _) _ (in_rest _ _) (two_rest c i j x hx y hy t)

theorem third_thin (B : Bands c) (i j k : ℕ) :
    ¬ Alta (· < ·) c (Fibra (third c B) ((quotient c).slice.cell i j) k) := by
  intro h
  apply B.thin k
  apply (h.imagen (s:=(· < ·)) (fun x => (x%(ω^(c+1)))%(ω^c))
    (fun _ hx _ hy => two_rest c i j _ hx.1 _ hy.1)).subir
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨in_rest _ _,hx.2⟩
end Particion592.Rangos.BudgetRows
#print axioms Particion592.Rangos.BudgetRows.wide_iff
#print axioms Particion592.Rangos.BudgetRows.third_thin
