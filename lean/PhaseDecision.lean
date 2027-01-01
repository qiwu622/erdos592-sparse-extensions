import PhasePositive
import MixPrices

/-! 二分递推的全部乘积域与完整正向之间的接口。 -/
noncomputable section
open Ordinal Cardinal Independent592
open scoped Ordinal Cardinal
namespace Audit592.PhaseProof
open Coord Coord.Threshold Coord.Corner Coord.Mix.Greedy MixCert
universe u

theorem test_iff {D : ℕ} (b : 11 ≤ D) :
    (∀ w, WordOK w → ProductCase w → reachable w D = true) ↔ Covers D := by
  constructor
  · exact fun h => coord_of b fun w hw k => (reachable_iff hw).mp (h w hw k)
  exact fun h w hw _ => (reachable_iff hw).mpr ((together_iff hw D).mp (h w hw))

theorem full (w) (hw : WordOK w) : reachable w 15 = true :=
  (reachable_iff hw).mpr ((together_iff hw 15).mp (coord w hw))

theorem witness (w) (hw : WordOK w) :
    ∃ d, 2 ≤ d ∧ d ≤ 15 ∧ (solve w).testBit (d+1) = true ∧
      ∃ P : Particion592.Reflejo.Perfil, P.numero=d+3 ∧ P.valido ∧ Particion592.Reflejo.tres P w := by
  obtain ⟨s,g,e⟩ := (reachable_iff hw).mp (full w hw)
  have k := (valid_iff_bit hw).mp ⟨s,g,rfl⟩
  exact ⟨_,(lower_and_peak g).1,e,k,(readers_iff_bit hw).mpr k⟩

end Audit592.PhaseProof
#print axioms Audit592.PhaseProof.test_iff
#print axioms Audit592.PhaseProof.full
#print axioms Audit592.PhaseProof.witness
