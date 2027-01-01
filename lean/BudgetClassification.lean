import RecordClassification
import BudgetEdges

/-!
把预算、删边和三项判据统一在题面的无向边上。
候选指数的正向结论使用固定稿本的覆盖定理。
-/
noncomputable section
open Set Ordinal Cardinal Particion592.Rangos
open scoped Ordinal Cardinal
namespace Independent592
universe u
variable {a : Ordinal.{u}} {v : ℕ → ℕ} {g : Ordinal.{u} → ℕ}

theorem budget_classification (num : a.card ≤ ℵ₀) (p : ProperBudget (ω^a) g) :
    BudgetRamsey (ω^a) g ↔ Classified a ∨ a = 3 := by
  have h := (budget_reduction num p).trans (forward_classification num)
  exact ⟨fun ok => by
    by_contra! bad
    exact h.mpr bad ok, fun u => by
    by_contra bad
    exact u.elim (h.mp bad).1 (h.mp bad).2⟩

theorem budget_exception (num : a.card ≤ ℵ₀) (p : ProperBudget (ω^a) g) :
    BudgetRamsey (ω^a) g ↔ Ramsey (ω^a) ∨ a = 3 := by
  rw [edge_via_layers num]
  exact budget_classification num p

theorem robust_classification (num : a.card ≤ ℵ₀) :
    (∃ C, Robust a C) ↔ ¬ Classified a ∧ a ≠ 3 :=
  (robust_iff num).trans (forward_classification num)

theorem cuts_classification (num : a.card ≤ ℵ₀) :
    AllCuts a ↔ ¬ Classified a ∧ a ≠ 3 := by
  refine ⟨?_,fun h => optimal_all_cuts num (forward_universal num h.1 h.2)⟩
  rintro ⟨_,C,_,s,k,_⟩
  exact (forward_classification num).mp ⟨C,s.bad,k⟩

theorem sequence_classification (num : a.card ≤ ℵ₀) :
    (∀ t : Ordinal.{u} → ℕ, InjOn t (Iio (ω^a)) → ¬ BudgetRamsey (ω^a) (v ∘ t)) ↔
      (¬ Classified a ∧ a ≠ 3) ∧ Escapes v := by
  rw [← forward_classification num,← any_index_iff num]
  exact forall_congr' (fun _ => imp_congr_right (fun _ => budget_edges_iff _ _))

theorem monotone_classification (num : a.card ≤ ℵ₀) (mono : Monotone v)
    {t : Ordinal.{u} → ℕ} (inj : InjOn t (Iio (ω^a))) :
    ¬ BudgetRamsey (ω^a) (v ∘ t) ↔
      (¬ Classified a ∧ a ≠ 3) ∧ ∀ n, ∃ k, n < v k := by
  rw [budget_edges_iff,monotone_budget num mono inj,forward_classification num]

theorem three_budget {x y z : Ordinal.{u}} (hy : y ≤ x) (hz : z ≤ y)
    (hx : x.card ≤ ℵ₀) (hyc : y.card ≤ ℵ₀) (hzc : z.card ≤ ℵ₀)
    (p : ProperBudget (ω^(ω^(ω^x+ω^y+ω^z))) g) :
    BudgetRamsey (ω^(ω^(ω^x+ω^y+ω^z))) g ↔
      (x = 0 ∨ ω^x = x) ∧ (y = 0 ∨ ω^y = y) ∧ (z = 0 ∨ ω^z = z) := by
  have pos : 0 < ω^x + ω^y + ω^z := (opow_pos z omega0_pos).trans_le le_add_self
  have big : ω ≤ ω^(ω^x + ω^y + ω^z) := by
    simpa only [opow_one] using
      (opow_le_opow_iff_right one_lt_omega0).mpr (Order.one_le_iff_ne_zero.mpr pos.ne')
  have three : (3 : Ordinal.{u}) < ω := by simpa using natCast_lt_omega0 (3 : ℕ)
  rw [budget_classification (countable_three hx hyc hzc) p,or_iff_left (three.trans_le big).ne',
    classified_three hy hz]

end Independent592
#print axioms Independent592.budget_classification
#print axioms Independent592.budget_exception
#print axioms Independent592.robust_classification
#print axioms Independent592.cuts_classification
#print axioms Independent592.sequence_classification
#print axioms Independent592.monotone_classification
#print axioms Independent592.three_budget
