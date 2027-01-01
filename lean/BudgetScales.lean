import BudgetCofinal

/-! 后继指数的两层划分和秩逼近。第二层取任意单调、每格秩严格不足的自然数标号。 -/
noncomputable section
open Set Ordinal Cardinal Particion592.Rangos.Anclaje
open scoped Ordinal Cardinal
namespace Particion592.Rangos.BudgetRows
universe u
variable {a b : O.{u}} {S : Set O.{u}}

theorem high_from_tail (p : 0 < a) (f : O.{u} → ℕ) (mono : Sube f S)
    (many : ∀ b < a, ∀ n : ℕ, ∃ j > n, Alta (· < ·) b (Fibra f S j)) :
    Alta (· < ·) a S := by
  obtain ⟨_,_,d⟩ := many 0 p 0
  obtain ⟨x,hx⟩ := d.hay
  rw [Alta]
  refine ⟨⟨x,hx.1⟩,?_⟩
  intro b hb n
  suffices ∀ m : ℕ, Cadena (· < ·) (Alta (· < ·) b) (above f S m) n from
    (this 0).subir (fun _ h => h.1)
  induction n with
  | zero => exact fun _ => .cero _
  | succ n ih =>
    intro m
    obtain ⟨j,mj,h⟩ := many b hb m
    refine .paso (A:=Fibra f S j) (fun _ t => ⟨t.1,mj.trans_eq t.2.symm⟩)
      (fun _ t => ⟨t.1,mj.trans t.2⟩) ?_ h (ih j)
    intro x hx y hy
    by_contra! k
    have le : f y ≤ f x := by
      rcases k.eq_or_lt with eq|l
      · exact (congrArg _ eq).le
      exact mono _ hy.1 _ hx.1 l
    exact hy.2.not_ge (le.trans_eq hx.2)

theorem tail_from_high (f : O.{u} → ℕ) (mono : Sube f S)
    (thin : ∀ j, ¬ Alta (· < ·) a (Fibra f S j)) (high : Alta (· < ·) a S)
    (hb : b < a) (n : ℕ) : ∃ j > n, Alta (· < ·) b (Fibra f S j) := by
  have h : b+1 ≤ a := by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hb
  obtain ⟨j,p⟩ := ((high.above Subset.rfl thin n).bajar h).suma_numerable f
    (fun _ hx _ hy => mono _ hx.1 _ hy.1)
  obtain ⟨x,hx⟩ := p.hay
  exact ⟨j,hx.1.2.trans_eq hx.2,p.subir fun _ t => ⟨t.1.1,t.2⟩⟩

theorem scales (num : a.card ≤ ℵ₀) (pos : 1 < a) :
    ∃ h : ℕ → O.{u}, (∀ i, 0 < h i ∧ h i < a) ∧ ∀ b < a, ∃ i, ∀ j ≥ i, b ≤ h j := by
  obtain ⟨e,enum⟩ := de_cardinal num
  let v i := if e i < a then e i else 1
  let h : ℕ → O.{u} := Nat.rec 1 fun i t => max t (v i)
  have step i : h (i+1) = max (h i) (v i) := rfl
  have mono : Monotone h := monotone_nat_of_le_succ fun i => by rw [step]; exact le_max_left _ _
  refine ⟨h,?_,?_⟩
  · intro i
    induction i with
    | zero => exact ⟨zero_lt_one,pos⟩
    | succ i ih =>
      rw [step]
      exact ⟨ih.1.trans_le (le_max_left _ _),max_lt ih.2 (by unfold v; split <;> assumption)⟩
  intro b hb
  obtain ⟨i,hi⟩ := enum b hb
  have l : e i < a := hi.symm ▸ hb
  refine ⟨i+1,fun j hj => le_trans ?_ (mono hj)⟩
  rw [step,show v i = b from (ite_eq_left l).trans hi]
  exact le_max_right _ _

theorem select_seq {P : ℕ → ℕ → Prop} (h : ∀ i n, ∃ j > n, P i j) :
    ∃ s, StrictMono s ∧ ∀ i, P i (s i) := by
  let s : ℕ → ℕ := Nat.rec (h 0 0).choose fun i x => (h (i+1) x).choose
  refine ⟨s,strictMono_nat_of_lt_succ (fun i => (h (i+1) (s i)).choose_spec.1),?_⟩
  rintro (_|i)
  · exact (h 0 0).choose_spec.2
  exact (h (i+1) (s i)).choose_spec.2

structure Slices (a : O.{u}) where
  row : O.{u} → ℕ
  part : O.{u} → ℕ
  mono : Sube row (Iio (ω^(a+1)))
  thin : ∀ i, ¬ Alta (· < ·) (a+1) (Fibra row (Iio (ω^(a+1))) i)
  withinRow : ∀ i, Sube part (Fibra row (Iio (ω^(a+1))) i)
  small : ∀ i j, ¬ Alta (· < ·) a (Fibra part (Fibra row (Iio (ω^(a+1))) i) j)

namespace Slices
variable (s : Slices a) (g : O.{u} → ℕ)
def cell (i j : ℕ) := Fibra s.part (Fibra s.row (Iio (ω^(a+1))) i) j
def good (i : ℕ) := ∀ b < a, ∀ n : ℕ, ∃ j > n, ∃ d : ℕ,
    Alta (· < ·) b {x | x ∈ s.cell i j ∧ g x ≤ d}
def Grid := ∀ n : ℕ, ∃ i > n, s.good g i

theorem abundance {U : Set O.{u}} (sub : U ⊆ Iio (ω^(a+1))) (big : Alta (· < ·) (a+1) U)
    (n : ℕ) : ∃ i > n, Alta (· < ·) a (Fibra s.row U i) :=
  tail_from_high _ (fun _ hx _ hy => s.mono _ (sub hx) _ (sub hy))
    (fun i h => s.thin i (h.subir fun _ t => ⟨sub t.1,t.2⟩)) big
    (lt_add_of_pos_right _ zero_lt_one) n

theorem inside {U : Set O.{u}} (sub : U ⊆ Iio (ω^(a+1))) {i}
    (big : Alta (· < ·) a (Fibra s.row U i)) (hb : b < a) (n : ℕ) :
    ∃ j > n, Alta (· < ·) b (Fibra s.part (Fibra s.row U i) j) :=
  tail_from_high _ (fun _ hx _ hy => s.withinRow i _ ⟨sub hx.1,hx.2⟩ _ ⟨sub hy.1,hy.2⟩)
    (fun j h => s.small i j (h.subir fun _ t => ⟨⟨sub t.1.1,t.1.2⟩,t.2⟩)) big hb n

end Slices
end Particion592.Rangos.BudgetRows
#print axioms Particion592.Rangos.BudgetRows.high_from_tail
#print axioms Particion592.Rangos.BudgetRows.Slices.inside
