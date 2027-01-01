import Mathlib.SetTheory.Ordinal.Principal

/-! 二叉分叉的精确迭代。这里的 1 始终加在右侧，乘法顺序也不能换。 -/
noncomputable section
open Ordinal
open scoped Ordinal
namespace Independent592.Margin
universe u
variable {a θ ξ : Ordinal.{u}}

def iterate (N L : Ordinal.{u}) : ℕ → Ordinal.{u}
  | 0 => N + 1
  | m+1 => iterate N L m * ω * L + 1

theorem absorb (ha : 0 < a) : (a+1)*ω = a*ω := by
  have two : a+1 ≤ a*(↑(2:ℕ) : Ordinal.{u}) := by
    rw [show (↑(2:ℕ) : Ordinal.{u}) = 1+1 by exact_mod_cast (rfl : (2:ℕ) = 1+1),
      mul_add, mul_one]
    exact add_le_add_right (Order.one_le_iff_ne_zero.mpr ha.ne') _
  apply le_antisymm _ (mul_le_mul_left le_self_add _)
  refine (mul_le_mul_left two ω).trans ?_
  rw [mul_assoc, natCast_mul_omega0 (by decide : 0 < 2)]

theorem closed (θ ξ : Ordinal.{u}) (m : ℕ) :
    iterate (ω^θ) (ω^ξ) m = ω^(θ+(1+ξ)*m)+1 := by
  induction m with
  | zero => simp [iterate]
  | succ m ih =>
    rw [iterate, ih, absorb (opow_pos _ omega0_pos), Nat.cast_succ, mul_add, mul_one,
      ← add_assoc θ, opow_add ω _ (1+ξ), opow_one_add, mul_assoc]

theorem unit_lt (h : 0 < ξ) : 1 < ω^ξ := by
  simpa using (opow_lt_opow_iff_right one_lt_omega0).mpr h

theorem finite (h : a < ω^ξ) (n : ℕ) : a*n < ω^ξ := by
  induction n with
  | zero => simpa using opow_pos ξ omega0_pos
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one]
    exact isPrincipal_add_omega0_opow _ ih h

theorem exact_test (θ ξ : Ordinal.{u}) (m : ℕ) :
    iterate (ω^θ) (ω^ξ) m < ω^(θ+ω^ξ) ↔ (1+ξ)*m < ω^ξ := by
  rw [closed]
  have equiv : ω^(θ+(1+ξ)*m) < ω^(θ+ω^ξ) ↔ (1+ξ)*m < ω^ξ := by
    rw [opow_lt_opow_iff_right one_lt_omega0, add_lt_add_iff_left]
  exact ⟨fun h => equiv.mp (lt_of_le_of_lt le_self_add h),
    fun h => isPrincipal_add_omega0_opow _ (equiv.mpr h)
      (unit_lt (lt_of_lt_of_le (opow_pos ξ omega0_pos) le_add_self))⟩

theorem first (θ ξ : Ordinal.{u}) :
    iterate (ω^θ) (ω^ξ) 1 < ω^(θ+ω^ξ) ↔ 0 < ξ ∧ ξ < ω^ξ := by
  rw [exact_test, Nat.cast_one, mul_one]
  constructor
  · intro h
    have h1 : 1 < ω^ξ := lt_of_le_of_lt le_self_add h
    refine ⟨?_, lt_of_le_of_lt le_add_self h⟩
    exact (opow_lt_opow_iff_right one_lt_omega0).mp (by simpa using h1)
  · exact fun h => isPrincipal_add_omega0_opow ξ (unit_lt h.1) h.2

theorem all_iff (θ ξ : Ordinal.{u}) :
    (∀ m : ℕ, iterate (ω^θ) (ω^ξ) m < ω^(θ+ω^ξ)) ↔ 0 < ξ ∧ ξ < ω^ξ := by
  refine ⟨fun h => (first θ ξ).mp (h 1), fun h m => (exact_test θ ξ m).mpr ?_⟩
  exact finite (isPrincipal_add_omega0_opow ξ (unit_lt h.1) h.2) m

theorem boundary (θ ξ : Ordinal.{u}) (h : ξ = 0 ∨ ω^ξ = ξ) :
    iterate (ω^θ) (ω^ξ) 1 = ω^(θ+ω^ξ)+1 := by
  rw [closed, Nat.cast_one, mul_one]
  have e : 1+ξ = ω^ξ := by
    rcases h with rfl | h
    · simp
    have hξ : 0 < ξ := h ▸ opow_pos ξ omega0_pos
    exact (congrArg (fun z => 1+z) h.symm).trans (add_omega0_opow (unit_lt hξ))
  rw [e]

/-- 第一轮已经判定所有正轮次的成败。 -/
theorem positive_iff (θ ξ : Ordinal.{u}) {m : ℕ} (hm : 0 < m) :
    iterate (ω^θ) (ω^ξ) m < ω^(θ+ω^ξ) ↔ ¬ (ξ = 0 ∨ ω^ξ = ξ) := by
  constructor
  · intro h b
    have le : (1:Ordinal.{u}) ≤ m := by exact_mod_cast hm
    have k := (exact_test θ ξ m).mp h
    have q : iterate (ω^θ) (ω^ξ) 1 < ω^(θ+ω^ξ) := by
      apply (exact_test θ ξ 1).mpr
      rw [Nat.cast_one]
      exact lt_of_le_of_lt (mul_le_mul_right le _) k
    rw [boundary θ ξ b] at q
    exact (not_lt_of_ge le_self_add) q
  · intro h
    exact (all_iff θ ξ).mpr ⟨lt_of_le_of_ne zero_le (fun e => h (.inl e.symm)),
      lt_of_le_of_ne (right_le_opow _ one_lt_omega0) (fun e => h (.inr e.symm))⟩ m

end Independent592.Margin
#print axioms Independent592.Margin.closed
#print axioms Independent592.Margin.exact_test
#print axioms Independent592.Margin.all_iff
#print axioms Independent592.Margin.boundary
#print axioms Independent592.Margin.positive_iff
