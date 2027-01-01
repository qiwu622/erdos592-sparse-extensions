import OrdinalSteps

/-! 正轮次只需开区间上的初值。单独保留最后一个标签的局部秩估计。 -/
noncomputable section
open Set Ordinal Independent592.Margin
open scoped Ordinal
namespace Particion592.Rangos
universe w u
variable {X : Type u} {r : X → X → Prop} {C : O.{w} → Set X} {cab : X → ℕ}
variable {θ ξ : O.{w}}

def expense (θ ξ : O.{w}) := Independent592.Margin.iterate (ω^θ) (ω^ξ)

theorem expense_min (θ ξ : O.{w}) (m : ℕ) : ω^θ+1 ≤ expense θ ξ m := by
  unfold expense
  rw [closed]
  exact add_le_add_left (opow_le_opow_right omega0_pos le_self_add) _

theorem expense_pos (θ ξ : O.{w}) (m : ℕ) : 0 < expense θ ξ m :=
  (zero_lt_one.trans_le le_add_self).trans_le (expense_min θ ξ m)

variable (b : ℕ → O.{w} → Set X → Prop)
    (e : ∀ j, Esquema r C cab (niveles b j) (ω^ξ) 1 1)
    (hξ : 0 < ξ) (base : Tope r θ (C 0))
    (start : ∀ d < ω^ξ, ∀ T ⊆ C d, ¬ b 0 d T → Tope r θ T)

include e base in
theorem forkLocal (j : ℕ)
    (prev : ∀ d < ω^ξ, ∀ T ⊆ C d, ¬ b j d T → ¬ Alta r (expense θ ξ j) T)
    {d : O.{w}} (hd : d ≤ ω^ξ) {T : Set X} (sub : T ⊆ C d) (no : ¬ b (j+1) d T) :
    ¬ Alta r (expense θ ξ j * ω * (1+d)+1) T := by
  refine forkBound (e j) (expense_pos θ ξ j) prev ?_ hd sub no
  intro h
  apply base
  apply h.bajar
  have le : expense θ ξ j ≤ expense θ ξ j * ω :=
    (mul_one _).ge.trans (mul_le_mul_right one_lt_omega0.le _)
  exact (expense_min θ ξ j).trans (le.trans le_self_add)

include e hξ base start in
theorem forkRounds (m : ℕ) (d : O.{w}) (hd : d ≤ ω^ξ) (access : m = 0 → d < ω^ξ)
    (T : Set X) (sub : T ⊆ C d) (no : ¬ b m d T) : ¬ Alta r (expense θ ξ m) T := by
  induction m generalizing d T with
  | zero => exact start d (access rfl) T sub no
  | succ j ih =>
    intro h
    apply forkLocal b e base j (fun i hi => ih i hi.le (fun _ => hi)) hd sub no
    apply h.bajar
    have le : 1+d ≤ ω^ξ := (add_le_add_right hd 1).trans (add_omega0_opow (unit_lt hξ)).le
    unfold expense
    rw [Independent592.Margin.iterate]
    exact add_le_add_left (mul_le_mul_right le _) _

include e hξ base start in
theorem forkPositive (noFijo : ξ < ω^ξ) {m : ℕ} (hm : 0 < m) :
    Perdida r (θ+ω^ξ) (C (ω^ξ)) (b m (ω^ξ)) :=
  ⟨expense θ ξ m,expense_pos θ ξ m,(all_iff θ ξ).mpr ⟨hξ,noFijo⟩ m,
    forkRounds b e hξ base start m _ le_rfl (fun z => (hm.ne' z).elim)⟩

include e hξ in
theorem bifurcaciones (noFijo : ξ < ω^ξ) (base : Tope r θ (C 0))
    (inicio : ∀ d ≤ ω^ξ, ∀ T ⊆ C d, ¬ b 0 d T → Tope r θ T)
    (m : ℕ) : Perdida r (θ+ω^ξ) (C (ω^ξ)) (b m (ω^ξ)) := by
  cases m with
  | zero =>
    exact ⟨expense θ ξ 0,expense_pos θ ξ 0,(all_iff θ ξ).mpr ⟨hξ,noFijo⟩ 0,inicio _ le_rfl⟩
  | succ j => exact forkPositive b e hξ base (fun d h => inicio d h.le) noFijo (Nat.succ_pos j)

end Particion592.Rangos
#print axioms Particion592.Rangos.forkLocal
#print axioms Particion592.Rangos.forkRounds
#print axioms Particion592.Rangos.forkPositive
#print axioms Particion592.Rangos.bifurcaciones
