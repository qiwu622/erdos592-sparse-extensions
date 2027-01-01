import OrdinalCube

/-! 有限指数从三开始的精确分界，不依赖正向覆盖。 -/
noncomputable section
open Set Ordinal Cardinal
open scoped Ordinal Cardinal
namespace Particion592.Rangos
universe u

def ForwardBad (a : O.{u}) := ∃ C, BadAt a C ∧ FiniteForward (ω^a) C

theorem ForwardLayers.bad {a : O.{u}} (h : ForwardLayers a) : ForwardBad a := by
  obtain ⟨_,C,_,s,k⟩ := h
  exact ⟨C,s.bad,k⟩

theorem not_three : ¬ ForwardBad (3:O.{u}) := by
  rintro ⟨C,h,k⟩
  exact Modelos.Cube.no_forward_cube h k

theorem finite_high (n : ℕ) (h : 4 ≤ n) : ForwardLayers (n:O.{u}) := by
  have num : (n:O.{u}).card ≤ ℵ₀ :=
    (Ordinal.card_le_card (natCast_lt_omega0 n).le).trans card_omega0.le
  obtain ⟨e,he⟩ := count_power num
  let m := n-2
  have eq : (n:O.{u}) = (m:O.{u}) + 1 + 1 := by
    exact_mod_cast (show n = m+1+1 by unfold m; omega)
  rw [eq] at he ⊢
  exact Anclaje.quad_successor (by exact_mod_cast (show 2 ≤ m by unfold m; omega)) (e:=e) he

theorem finite_split (n : ℕ) (h : 3 ≤ n) : ForwardBad (n:O.{u}) ↔ 4 ≤ n := by
  refine ⟨?_,fun k => (finite_high n k).bad⟩
  intro p
  by_contra! lt
  have eq : n = 3 := by omega
  exact not_three (by simpa [eq] using p : ForwardBad (3:O.{u}))

end Particion592.Rangos
#print axioms Particion592.Rangos.finite_split
