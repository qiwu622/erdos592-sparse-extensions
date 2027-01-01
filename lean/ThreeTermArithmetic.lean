import Problem592Statement

/-! 展开 Cantor 正规形后三项的直接判据。此文件只依赖序数算术。 -/
open Cardinal Ordinal
open scoped Cardinal Ordinal

namespace Independent592
universe u

theorem classified_three {x y z : Ordinal.{u}} (hy : y ≤ x) (hz : z ≤ y) :
    Classified (ω ^ (ω ^ x + ω ^ y + ω ^ z)) ↔
      (x = 0 ∨ ω ^ x = x) ∧ (y = 0 ∨ ω ^ y = y) ∧ (z = 0 ∨ ω ^ z = z) := by
  have h : 0 < ω ^ x + ω ^ y + ω ^ z :=
    (opow_pos z omega0_pos).trans_le le_add_self
  have two : (2 : Ordinal.{u}) < ω ^ (ω ^ x + ω ^ y + ω ^ z) := by
    have small : (2 : Ordinal.{u}) < ω := by simpa using natCast_lt_omega0 (2 : ℕ)
    have big : (1 : Ordinal.{u}) ≤ ω ^ x + ω ^ y + ω ^ z :=
      Order.one_le_iff_ne_zero.mpr h.ne'
    exact small.trans_le ((opow_one ω).symm.le.trans (opow_le_opow_right omega0_pos big))
  rw [← cantor_form_iff, Erdos592.Canon.criterio, log_opow one_lt_omega0,
    Erdos592.Canon.prueba_iff, Erdos592.Canon.prueba, Erdos592.Canon.tres hy hz]
  simp [(opow_pos (ω ^ x + ω ^ y + ω ^ z) omega0_pos).ne', two.ne']

end Independent592

#print axioms Independent592.classified_three
