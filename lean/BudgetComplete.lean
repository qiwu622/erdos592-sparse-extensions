import BudgetUniversal
import RecordClassification

/-! 任意可数指数、任意预算的显式分界。仅此分类入口调用正向覆盖。 -/
noncomputable section
open Set Ordinal Cardinal Particion592.Rangos Particion592.Rangos.BudgetRows
open scoped Ordinal Cardinal
namespace Independent592
universe u
variable {a : Ordinal.{u}} {g : Ordinal.{u} → ℕ}

theorem arbitrary_budget_bad (num : a.card ≤ ℵ₀) :
    ¬ BudgetRamsey (ω^a) g ↔ ¬ Classified a ∧ BudgetGap a g := by
  rw [all_budget_reduction num,forward_classification num]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.ne_three⟩,h.2⟩⟩

theorem arbitrary_budget (num : a.card ≤ ℵ₀) :
    BudgetRamsey (ω^a) g ↔ Classified a ∨ ¬ BudgetGap a g := by
  rw [← not_iff_not]
  push Not
  exact arbitrary_budget_bad num

theorem budget_vs_unrestricted (num : a.card ≤ ℵ₀) :
    BudgetRamsey (ω^a) g ↔ Ramsey (ω^a) ∨ ¬ BudgetGap a g := by
  rw [edge_via_layers num]
  exact arbitrary_budget num

theorem arbitrary_budget_explicit (num : a.card ≤ ℵ₀) :
    BudgetRamsey (ω^a) g ↔ Classified a ∨
      ((Limite a → ∀ b < a, ∃ d : ℕ, Alta (· < ·) b {x | x < ω^a ∧ g x ≤ d}) ∧
       ∀ d, a = d+1 → 2 < d → Wide d g) := by
  rw [arbitrary_budget num]
  unfold BudgetGap LowRank
  push Not
  rfl

/-- 可以先固定一张有限后邻图，然后任意选预算和单射编号。 -/
theorem common_classifier (num : a.card ≤ ℵ₀) :
    ∃ C, Universal a C ∧ ∀ (g t : Ordinal.{u} → ℕ), InjOn t (Iio (ω^a)) →
      (BadAt a (Cut C (fun x y => t y < g x)) ↔ ¬ Classified a ∧ BudgetGap a g) := by
  obtain ⟨C,s⟩ := universal_exists num
  exact ⟨C,s,fun g _ h => (s.index g h).trans (arbitrary_budget_bad num)⟩

end Independent592
#print axioms Independent592.common_classifier
#print axioms Independent592.arbitrary_budget_bad
#print axioms Independent592.arbitrary_budget
#print axioms Independent592.budget_vs_unrestricted
#print axioms Independent592.arbitrary_budget_explicit
