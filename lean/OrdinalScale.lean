import OrdinalMargin

/-! 用序数乘法描述区间宽度，并把正向的额外首项与负向的严格余量直接比较。 -/
noncomputable section
open Ordinal
open scoped Ordinal
namespace Independent592.Margin
universe u
variable {θ ξ κ R : Ordinal.{u}}

theorem absorb_power (h : 0 < R) (hk : 0 < κ) :
    (R+1)*ω^κ = R*ω^κ := by
  have e := Ordinal.add_sub_cancel_of_le (Order.one_le_iff_ne_zero.mpr hk.ne')
  conv => lhs; rw [← e, opow_one_add, ← mul_assoc, absorb h, mul_assoc, ← opow_one_add, e]

/-- 固定右乘子的全称上界，等价于只检查各纯幂。 -/
theorem width (θ κ : Ordinal.{u}) :
    (∀ b < θ, b+κ ≤ θ) ↔ (∀ R < ω^θ, R*ω^κ ≤ ω^θ) := by
  constructor
  · intro h r hr
    by_cases z : κ = 0
    · simpa [z] using hr.le
    by_cases e : θ = 0
    · subst θ
      have hz : r = 0 := by
        by_contra ne
        exact not_lt_of_ge (Order.one_le_iff_ne_zero.mpr ne) (by simpa using hr)
      simp [hz]
    obtain ⟨b,hb,n,hn⟩ := (lt_omega0_opow e).mp hr
    have hn' : 0 < n := by
      cases n with
      | zero => simp at hn
      | succ n => exact Nat.succ_pos _
    have eq : (n : Ordinal.{u})*ω^κ = ω^κ := by
      rw [← Ordinal.add_sub_cancel_of_le (Order.one_le_iff_ne_zero.mpr z),
        opow_one_add, ← mul_assoc, natCast_mul_omega0 hn']
    refine (mul_le_mul_left hn.le _).trans ?_
    rw [mul_assoc, eq, ← opow_add]
    exact opow_le_opow_right omega0_pos (h b hb)
  · intro h b hb
    apply (opow_le_opow_iff_right one_lt_omega0).mp
    rw [opow_add]
    exact h _ ((opow_lt_opow_iff_right one_lt_omega0).mpr hb)

theorem epsilon_scale (θ κ : Ordinal.{u}) (h : ω^κ = κ) :
    (ω^θ+1)*κ = ω^(θ+κ) := by
  have hp : 0 < κ := h ▸ opow_pos κ omega0_pos
  rw [opow_add, ← absorb_power (opow_pos θ omega0_pos) hp, h]

/-- 首项开销对无限纯幂没有影响，故正向的等式反过来刻画不动点。 -/
theorem scale_iff (θ ξ : Ordinal.{u}) (h : 0 < ξ) :
    (ω^θ+1)*ω^ξ = ω^(θ+ω^ξ) ↔ ω^ξ = ξ := by
  rw [absorb_power (opow_pos θ omega0_pos) h, ← opow_add]
  constructor
  · intro e
    by_contra ne
    have p := lt_of_le_of_ne (right_le_opow ξ one_lt_omega0) (Ne.symm ne)
    exact ((opow_lt_opow_iff_right one_lt_omega0).mpr
      ((add_lt_add_iff_left θ).mpr p)).ne e
  · intro e
    rw [e]

theorem duality (θ ξ : Ordinal.{u}) {m : ℕ} (hm : 0 < m) :
    iterate (ω^θ) (ω^ξ) m < ω^(θ+ω^ξ) ↔
      ξ ≠ 0 ∧ (ω^θ+1)*ω^ξ ≠ ω^(θ+ω^ξ) := by
  rw [positive_iff θ ξ hm, not_or]
  by_cases z : ξ = 0
  · simp [z]
  rw [ne_eq ((ω^θ+1)*ω^ξ), scale_iff θ ξ (lt_of_le_of_ne zero_le (Ne.symm z))]

end Independent592.Margin

namespace Particion592
universe u
open Independent592.Margin
variable {σ θ κ ξ : Ordinal.{u}}

theorem intervalo (hs : σ < θ+ω^ξ) (hk : κ ≤ ω^ξ) : σ+κ ≤ θ+ω^ξ := by
  refine (add_le_add_right hk σ).trans ?_
  rcases le_total σ θ with h | h
  · exact add_le_add_left h _
  have tail : σ-θ < ω^ξ := by
    apply (add_lt_add_iff_left θ).mp
    rwa [Ordinal.add_sub_cancel_of_le h]
  conv => lhs; lhs; rw [← Ordinal.add_sub_cancel_of_le h]
  rw [add_assoc, add_omega0_opow tail]

theorem cabeceras_epsilon (h : ω^κ = κ) (θ : Ordinal.{u}) :
    (ω^θ+1)*κ = ω^(θ+κ) := epsilon_scale θ κ h

end Particion592
#print axioms Independent592.Margin.width
#print axioms Independent592.Margin.duality
#print axioms Particion592.intervalo
#print axioms Particion592.cabeceras_epsilon
