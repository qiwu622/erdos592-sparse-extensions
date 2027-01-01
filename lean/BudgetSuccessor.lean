import BudgetBands
import BudgetGridBad
import BudgetGridRed

/-! 任意可数后继指数 a+1≥4，任意自然数值预算的题面充要条件。 -/
noncomputable section
open Set Ordinal Cardinal Particion592.Rangos.Anclaje
open scoped Ordinal Cardinal
namespace Particion592.Rangos.BudgetRows
universe u
variable {a : O.{u}} {g : O.{u} → ℕ}

theorem successor_budget (num : (a+1).card ≤ ℵ₀) (ha : 2 < a) :
    Independent592.BudgetRamsey (ω^(a+1)) g ↔ Wide a g := by
  have p : 1 < a := one_lt_two.trans ha
  obtain ⟨e,enum⟩ := count_power num
  let B := levels (zero_lt_one.trans p) (cabe enum)
  refine ⟨?_,fun h => Slices.red num p ((wide_iff B).mp h)⟩
  intro red
  by_contra q
  by_cases s : ∃ c, a = c+1
  · obtain ⟨c,rfl⟩ := s
    have h : (1:O.{u}) < c := by
      by_contra! k
      apply ha.not_ge
      rw [← one_add_one_eq_two]
      gcongr
    let D := levels (zero_lt_one.trans h) (cabe (cabe enum))
    exact Slices.next_blue h enum (third c D) (third_mono D) (third_thin D)
      (fun t => q ((wide_iff (quotient c)).mpr t)) red
  exact Slices.limit_blue (s:=B.slice) ⟨(zero_lt_one.trans p).ne',s⟩ enum
    (fun t => q ((wide_iff B).mpr t)) red

theorem successor_grid (num : (a+1).card ≤ ℵ₀) (ha : 2 < a) (B : Bands a) :
    Independent592.BudgetRamsey (ω^(a+1)) g ↔ B.slice.Grid g :=
  (successor_budget num ha).trans (wide_iff B)

theorem successor_bad_iff (num : (a+1).card ≤ ℵ₀) (ha : 2 < a) :
    (∃ C, BadAt (a+1) C ∧ Capped (ω^(a+1)) C g) ↔ ¬ Wide a g :=
  (Independent592.budget_edges_iff _ _).symm.trans (not_congr (successor_budget num ha))

end Particion592.Rangos.BudgetRows
#print axioms Particion592.Rangos.BudgetRows.successor_budget
#print axioms Particion592.Rangos.BudgetRows.successor_bad_iff
