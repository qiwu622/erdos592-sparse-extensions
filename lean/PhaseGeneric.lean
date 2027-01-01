import MixReduction
import ThresholdTransfer

/-! 两条路线共用的序数出口。这里只需每个产品词本身有动作见证。 -/
noncomputable section
open Ordinal Cardinal Independent592
open scoped Ordinal Cardinal
namespace Audit592.PhaseProof
open Coord Coord.Threshold Coord.Corner MixCert
universe u

def Products (D : ℕ) := ∀ w, WordOK w → ProductCase w → Solo w D

theorem coord_of {D : ℕ} (d : 11 ≤ D) (ok : Products D) : Covers D :=
  fun w hw => (together_iff hw D).mpr ((all_iff d).mpr ok w hw)

theorem positive_of {D : ℕ} (d : 11 ≤ D) (ok : Products D)
    {a : Ordinal.{u}} (num : a.card ≤ ℵ₀) : Classified a → Ramsey (ω^a) :=
  (coord_of d ok).positive (by omega) num

theorem classification_of {D : ℕ} (d : 11 ≤ D) (ok : Products D)
    {a : Ordinal.{u}} (num : a.card ≤ ℵ₀) : Ramsey (ω^a) ↔ Classified a :=
  ⟨edge_necessary num,positive_of d ok num⟩

theorem triple_of {D : ℕ} (d : 11 ≤ D) (ok : Products D)
    {x y z : Ordinal.{u}} (hy : y ≤ x) (hz : z ≤ y)
    (num : (ω^(ω^x + ω^y + ω^z)).card ≤ ℵ₀) :
    Ramsey (ω^(ω^(ω^x + ω^y + ω^z))) ↔
    (x = 0 ∨ ω^x = x) ∧ (y = 0 ∨ ω^y = y) ∧ (z = 0 ∨ ω^z = z) :=
  (classification_of d ok num).trans (classified_three hy hz)

end Audit592.PhaseProof
#print axioms Audit592.PhaseProof.triple_of
