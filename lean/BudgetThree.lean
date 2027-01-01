import BudgetCofinal
import BudgetClassification

/-!
三项及其他不可分解极限指数下的任意逐点预算，允许无限零集与任意非单调性。
正向分类通过 forward_classification 使用固定稿本。
-/
noncomputable section
open Set Ordinal Cardinal Particion592.Rangos
open scoped Ordinal Cardinal
namespace Independent592
universe u
variable {γ : Ordinal.{u}} {g : Ordinal.{u} → ℕ}

theorem principal_limit (p : 0 < γ) : Limite (ω^γ) := by
  refine ⟨(opow_pos _ omega0_pos).ne',?_⟩
  rintro ⟨b,eq⟩
  have lt : b < ω^γ := eq.symm ▸ lt_add_of_pos_right _ zero_lt_one
  exact (isPrincipal_add_omega0_opow _ lt (Margin.unit_lt p)).ne eq.symm

theorem principal_budget (p : 0 < γ) (num : (ω^γ).card ≤ ℵ₀) :
    BudgetRamsey (ω^(ω^γ)) g ↔ Classified (ω^γ) ∨ ¬ LowRank (ω^γ) g := by
  have big : ω ≤ ω^γ := by
    simpa only [opow_one] using
      (opow_le_opow_iff_right one_lt_omega0).mpr (Order.one_le_iff_ne_zero.mpr p.ne')
  have three : (3 : Ordinal.{u}) < ω := by simpa using natCast_lt_omega0 (3 : ℕ)
  have h := limit_budget (g:=g) num (principal_limit p) (fun _ t => add_omega0_opow t)
  rw [forward_classification num,and_iff_left (three.trans_le big).ne'] at h
  constructor
  · intro ok
    by_contra! miss
    exact h.mpr miss ok
  rintro (yes|no) fail
  · exact (h.mp fail).1 yes
  exact no (h.mp fail).2

theorem principal_exception (p : 0 < γ) (num : (ω^γ).card ≤ ℵ₀) :
    BudgetRamsey (ω^(ω^γ)) g ↔ Ramsey (ω^(ω^γ)) ∨ ¬ LowRank (ω^γ) g := by
  rw [edge_via_layers num]
  exact principal_budget p num

theorem three_any_budget {x y z : Ordinal.{u}} (hy : y ≤ x) (hz : z ≤ y)
    (hx : x.card ≤ ℵ₀) (hyc : y.card ≤ ℵ₀) (hzc : z.card ≤ ℵ₀) :
    BudgetRamsey (ω^(ω^(ω^x+ω^y+ω^z))) g ↔
      ((x = 0 ∨ ω^x = x) ∧ (y = 0 ∨ ω^y = y) ∧ (z = 0 ∨ ω^z = z)) ∨
      (∀ b < ω^(ω^x+ω^y+ω^z), ∃ d, Alta (· < ·) b
        {t | t < ω^(ω^(ω^x+ω^y+ω^z)) ∧ g t ≤ d}) := by
  have p : 0 < ω^x + ω^y + ω^z := (opow_pos z omega0_pos).trans_le le_add_self
  rw [principal_budget p (countable_three hx hyc hzc),classified_three hy hz]
  apply or_congr_right
  intro _
  unfold LowRank
  push Not <;> rfl

end Independent592
#print axioms Independent592.principal_budget
#print axioms Independent592.principal_exception
#print axioms Independent592.three_any_budget
