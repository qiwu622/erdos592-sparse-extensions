import BudgetLimitSplit

/-! 任意非零可数极限指数。这里只用有限后邻坏染色是否存在，不引用正向分类。 -/
noncomputable section
open Set Ordinal Cardinal Particion592.Rangos.Anclaje
open scoped Ordinal Cardinal
namespace Particion592.Rangos
universe u
variable {a : O.{u}} {g : O.{u} → ℕ}

theorem all_limit_budget (num : a.card ≤ ℵ₀) (lim : Limite a) :
    ¬ Independent592.BudgetRamsey (ω^a) g ↔ ForwardBad a ∧ LowRank a g := by
  constructor
  · intro h
    obtain ⟨C,u,cap⟩ := (Independent592.budget_edges_iff _ _).mp h
    refine ⟨⟨C,u,cap.finite⟩,?_⟩
    by_contra v
    obtain ⟨U,sub,big,free⟩ := cap.cofinal_red num lim v
    exact free (u.2 U sub big)
  intro h
  rcases quitar a lim.1 with ⟨d,rfl⟩|⟨x,y,rfl,le⟩
  · exact (limit_budget num lim (fun _ t => add_omega0_opow t)).mpr h
  have nz : y ≠ 0 := by
    rintro rfl
    exact lim.2 ⟨x,by rw [opow_zero]⟩
  have big : ω ≤ ω^y := by
    simpa only [opow_one] using
      (opow_le_opow_iff_right one_lt_omega0).mpr (Order.one_le_iff_ne_zero.mpr nz)
  have two : (2:Ordinal.{u}) < ω^y :=
    lt_of_lt_of_le (by simpa using (natCast_lt_omega0 2 : (↑(2:ℕ):Ordinal.{u}) < ω)) big
  obtain ⟨e,he⟩ := count_power num
  exact BudgetRows.split_blue lim two.le (by rwa [add_omega0_opow two]) (e:=e) he h.2

theorem limit_cofinal_iff (num : a.card ≤ ℵ₀) (lim : Limite a) :
    Independent592.BudgetRamsey (ω^a) g ↔ ¬ ForwardBad a ∨
      ∀ b < a, ∃ d : ℕ, Alta (· < ·) b {x | x < ω^a ∧ g x ≤ d} := by
  have h := all_limit_budget (g:=g) num lim
  unfold LowRank at h
  rw [← not_iff_not]
  push Not
  exact h
end Particion592.Rangos
#print axioms Particion592.Rangos.all_limit_budget
#print axioms Particion592.Rangos.limit_cofinal_iff
