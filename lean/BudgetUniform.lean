import BudgetLimitAll
import BudgetSuccessor
import PackEdges

/-!
把任意逐点预算归约到有限后邻坏染色存在性。无需候选指数的正向覆盖。
极限指数考察全域次水平集，后继指数考察无界多行的有界区间。
-/
noncomputable section
open Set Ordinal Cardinal Particion592.Rangos Particion592.Rangos.Anclaje
open Particion592.Rangos.BudgetRows
open scoped Ordinal Cardinal
namespace Independent592
universe u
variable {a : Ordinal.{u}} {g : Ordinal.{u} → ℕ}

def BudgetGap (a : Ordinal.{u}) (g : Ordinal.{u} → ℕ) :=
  (Limite a ∧ LowRank a g) ∨ ∃ d, a = d+1 ∧ 2 < d ∧ ¬ Wide d g

theorem budget_below_four (h : a < (↑(4:ℕ) : Ordinal.{u})) (g : Ordinal.{u} → ℕ) :
    BudgetRamsey (ω^a) g := by
  have eq := natural_eq (h.trans (natCast_lt_omega0 _))
  have small : natural a < 4 := Nat.cast_lt (α:=Ordinal.{u}) |>.mp (eq.symm.trans_lt h)
  rw [eq]
  exact FinitePower.budget_small small g

theorem BudgetGap.ne_three (h : BudgetGap a g) : a ≠ 3 := by
  have eq : (2:Ordinal.{u}) + 1 = 3 := by exact_mod_cast (show 2+1 = (3:ℕ) by decide)
  intro u
  rcases h with ⟨lim,_⟩|⟨d,e,p,_⟩
  · exact lim.2 ⟨2,u.trans eq.symm⟩
  have v : (2:Ordinal.{u})+1 < d+1 := by
    rw [← Order.succ_eq_add_one,← Order.succ_eq_add_one]
    exact Order.succ_lt_succ p
  exact v.ne (eq.trans (u.symm.trans e))

theorem all_budget_reduction (num : a.card ≤ ℵ₀) :
    ¬ BudgetRamsey (ω^a) g ↔ ForwardBad a ∧ BudgetGap a g := by
  constructor
  · intro no
    obtain ⟨C,bad,cap⟩ := (budget_edges_iff _ _).mp no
    refine ⟨⟨C,bad,cap.finite⟩,?_⟩
    have four : (↑(4:ℕ) : Ordinal.{u}) ≤ a :=
      le_of_not_gt fun h => no (budget_below_four h g)
    by_cases succ : ∃ d, a = d+1
    · obtain ⟨d,rfl⟩ := succ
      have p : 2 < d := by
        by_contra! h
        have lt : (2:Ordinal.{u})+1 < ↑(4:ℕ) := by
          exact_mod_cast (show 2+1 < (4:ℕ) by decide)
        exact lt.not_ge (four.trans (by gcongr))
      exact .inr ⟨d,rfl,p,fun w => no ((successor_budget num p).mpr w)⟩
    have lim : Limite a := ⟨(lt_of_lt_of_le (by simp) four).ne',succ⟩
    exact .inl ⟨lim,((all_limit_budget num lim).mp no).2⟩
  rintro ⟨bad,⟨lim,low⟩|⟨d,rfl,p,w⟩⟩
  · exact (all_limit_budget num lim).mpr ⟨bad,low⟩
  exact fun yes => w ((successor_budget num p).mp yes)

theorem all_budget_cases (num : a.card ≤ ℵ₀) :
    BudgetRamsey (ω^a) g ↔ ¬ ForwardBad a ∨ ¬ BudgetGap a g := by
  rw [← not_iff_not]
  push Not
  exact all_budget_reduction num
/-- 构造坏染色这一向完全独立于候选指数的正向覆盖。 -/
theorem budget_counterexample (num : a.card ≤ ℵ₀)
    (no : ¬ Classified a) (gap : BudgetGap a g) :
    ¬ BudgetRamsey (ω^a) g :=
  (all_budget_reduction num).mpr ⟨(forward_universal num no gap.ne_three).bad,gap⟩

end Independent592
#print axioms Independent592.budget_counterexample
#print axioms Independent592.budget_below_four
#print axioms Independent592.BudgetGap.ne_three
#print axioms Independent592.all_budget_reduction
#print axioms Independent592.all_budget_cases
