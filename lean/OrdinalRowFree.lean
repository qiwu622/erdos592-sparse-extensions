import RowSelection
import OrdinalFinite

/-!
任意可数 ω^a（a>0）上，若各点在每一条 ω 行中仅有有限多个邻点，
则有严格前移、仍在各自原行的独立满序型嵌入。不假设无三角形。
-/
noncomputable section
open Set Ordinal Cardinal Particion592.Rangos.Anclaje
open scoped Ordinal Cardinal
namespace Particion592.Rangos.RowFree
universe u
variable {a α : O.{u}} {D : O.{u} → O.{u} → Prop}

def base (x : O.{u}) := ω * (x/ω)
def col (x : O.{u}) := natural (x%ω)
def pt (x : O.{u}) (n : ℕ) := base x + (n : O.{u})

theorem recover (x : O.{u}) : pt x (col x) = x := by
  unfold pt base col
  rw [← natural_eq (mod_lt _ omega0_pos.ne'),div_add_mod]

theorem lower (x : O.{u}) : base x ≤ x := by
  exact le_self_add.trans_eq (recover x)

theorem step (x : O.{u}) : StrictMono (pt x) :=
  fun _ _ lt => (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr lt)

theorem row_mem (ha : 0<a) {x : O.{u}} (hx : x < ω^a) (n : ℕ) :
    pt x n < ω^a := by
  have big : ω ≤ ω^a := by
    simpa only [opow_one] using
      (opow_le_opow_iff_right one_lt_omega0).mpr (Order.one_le_iff_ne_zero.mpr ha.ne')
  exact isPrincipal_add_omega0_opow a ((lower x).trans_lt hx) ((natCast_lt_omega0 n).trans_le big)

theorem other_row {x y : O.{u}} (le : x/ω < y/ω) (i j : ℕ) : pt x i < pt y j := by
  have h : x/ω + 1 ≤ y/ω := by
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt le
  apply lt_of_lt_of_le _ ((mul_le_mul_of_nonneg_left h zero_le).trans le_self_add)
  rw [mul_add,mul_one]
  exact (add_lt_add_iff_left _).mpr (natCast_lt_omega0 i)

/-- 有向关系在有序点对上作无向化。 -/
def Adj (D : O.{u} → O.{u} → Prop) (x y : O.{u}) :=
  x < y ∧ D x y ∨ y < x ∧ D y x

def RowThin (α : O.{u}) (D : O.{u} → O.{u} → Prop) :=
  ∀ x < α, ∀ y < α, ∃ b : ℕ, ∀ n > b, ¬ Adj D x (pt y n)

/-- 同时为可数多个副本选点，允许不同副本间也有禁边。 -/
theorem simultaneous (num : a.card ≤ ℵ₀) (ha : 0 < a)
    (R : ℕ → O.{u} → ℕ → O.{u} → Prop)
    (thin : ∀ i x, x < ω^a → ∀ j y, y < ω^a → ∃ b : ℕ,
      ∀ n > b, ¬ R i x j (pt y n) ∧ ¬ R j (pt y n) i x) :
    ∃ h : ℕ → O.{u} → O.{u}, (∀ i, Inside (ω^a) (h i)) ∧
      (∀ i x, x < ω^a → x < h i x ∧ h i x < x+ω) ∧
      ∀ i j x y, x < ω^a → y < ω^a → (i ≠ j ∨ x ≠ y) → ¬ R i (h i x) j (h j y) := by
  classical
  obtain ⟨e,enum⟩ := count_power num
  let X := Iio (ω^a)
  let t : X → ℕ := fun x => Nat.pair (indice e (base x.val)) (col x.val)
  have inj : ∀ x y, t x = t y → x = y := by
    intro x y eq
    obtain ⟨u,v⟩ := Nat.pair_eq_pair.mp eq
    have q := congrArg e u
    rw [igual enum ((lower x.val).trans_lt x.property),
        igual enum ((lower y.val).trans_lt y.property)] at q
    apply Subtype.ext
    exact (recover x.val).symm.trans ((congrArg₂ (fun w : O.{u} => fun n : ℕ => w+(n:O.{u}))
      q v).trans (recover y.val))
  let T := fun z : ℕ × X => Nat.pair z.1 (t z.2)
  have uniq (z w) (eq : T z = T w) : z = w := by
    obtain ⟨u,v⟩ := Nat.pair_eq_pair.mp eq
    exact Prod.ext u (inj _ _ v)
  let E := fun (z : ℕ × X) n (w : ℕ × X) m => R z.1 (pt z.2.val n) w.1 (pt w.2.val m)
  have small : RowSelection.Thin E :=
    fun z n w => thin _ _ (row_mem ha z.2.property n) _ _ w.2.property
  obtain ⟨v,grow,incr,free⟩ := RowSelection.above T uniq (fun z => col z.2.val) E small
  let h := fun i x => if hx : x < ω^a then pt x (v (i,⟨x,hx⟩)) else x
  have hval (i x) (hx : x < ω^a) : h i x = pt x (v (i,⟨x,hx⟩)) := dite_eq_left hx
  have inc (i x y) (xy : x < y) (hy : y < ω^a) : h i x < h i y := by
    have hx := xy.trans hy
    rw [hval i x hx,hval i y hy]
    rcases (Ordinal.div_le_left xy.le ω).eq_or_lt with eq|lt
    · have same : base x = base y := congrArg (fun q : O.{u} => ω*q) eq
      have c : col x < col y := by
        apply Nat.cast_lt (α:=O.{u}) |>.mp
        unfold col
        rw [← natural_eq (mod_lt _ omega0_pos.ne'),← natural_eq (mod_lt _ omega0_pos.ne')]
        exact resto xy eq
      have lt : t ⟨x,hx⟩ < t ⟨y,hy⟩ := by
        change Nat.pair (indice e (base x)) (col x) < Nat.pair (indice e (base y)) (col y)
        rw [same]
        exact Nat.pair_lt_pair_right _ c
      unfold pt
      rw [same]
      exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr (incr (i,⟨x,hx⟩) (i,⟨y,hy⟩) (Nat.pair_lt_pair_right i lt)))
    exact other_row lt _ _
  refine ⟨h,fun i => ⟨fun x hx => by rw [hval i x hx]; exact row_mem ha hx _,inc i⟩,?_,?_⟩
  · intro i x hx
    rw [hval i x hx]
    exact ⟨(recover x).symm.trans_lt (step x (grow (i,⟨x,hx⟩))),
      ((add_lt_add_iff_left _).mpr (natCast_lt_omega0 _)).trans_le (add_le_add_left (lower x) ω)⟩
  intro i j x y hx hy ne
  rw [hval i x hx,hval j y hy]
  apply free (i,⟨x,hx⟩) (j,⟨y,hy⟩)
  intro eq
  exact ne.elim (fun e => e (congrArg Prod.fst eq))
    (fun e => e (congrArg (fun z : ℕ × X => z.2.val) eq))

theorem row_free (num : a.card ≤ ℵ₀) (ha : 0 < a) (thin : RowThin (ω^a) D) :
    ∃ h, Inside (ω^a) h ∧ (∀ x < ω^a, x < h x ∧ h x < x+ω) ∧
      ∀ x y, x < y → y < ω^a → ¬ D (h x) (h y) := by
  let R := fun (_ : ℕ) (x : O.{u}) (_ : ℕ) y => x < y ∧ D x y
  have small : ∀ i x, x < ω^a → ∀ j y, y < ω^a → ∃ b : ℕ,
      ∀ n > b, ¬ R i x j (pt y n) ∧ ¬ R j (pt y n) i x := by
    intro _ x hx _ y hy
    obtain ⟨b,hb⟩ := thin _ hx _ hy
    exact ⟨b,fun n hn => ⟨fun p => hb n hn (.inl p),fun p => hb n hn (.inr p)⟩⟩
  obtain ⟨h,m,k,no⟩ := simultaneous num ha R small
  exact ⟨h 0,m 0,k 0,fun x y xy hy c =>
    no 0 0 x y (xy.trans hy) hy (.inr xy.ne) ⟨(m 0).inc x y xy hy,c⟩⟩

end Particion592.Rangos.RowFree
#print axioms Particion592.Rangos.RowFree.simultaneous
#print axioms Particion592.Rangos.RowFree.row_free
