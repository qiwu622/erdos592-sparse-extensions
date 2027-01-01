import PhaseGeneric
import SourceHeads
import MixProfile

/-! 无条件分支。产品只使用固定稿本的二十份局部有限证书，
从三条读带到动作的路径走本目录的新编译定理。 -/
noncomputable section
open Ordinal Cardinal Independent592
open scoped Ordinal Cardinal
namespace Audit592.PhaseProof
open Coord Coord.Threshold Coord.Corner SourceLanguage SourceLanguage.Residual.Lift
universe u

theorem products : Products 15 := by
  rintro w hw ⟨z,p,m,k⟩
  have g : HeadCover z p := by
    rcases m with ⟨rfl,j⟩|⟨rfl,j⟩
    · exact Heads.all11 p j
    exact Heads.all12 p j
  obtain ⟨q,v,l,a⟩ := cover_product (fun f i => (List.mem_singleton.mp i).symm ▸ g) k
  exact Mix.Phase.twoWays hw v l a

theorem coord : Covers 15 := coord_of (by decide) products

theorem positive {a : Ordinal.{u}} (num : a.card ≤ ℵ₀) : Classified a → Ramsey (ω^a) :=
  positive_of (by decide) products num

theorem classification {a : Ordinal.{u}} (num : a.card ≤ ℵ₀) :
    Ramsey (ω^a) ↔ Classified a := ⟨edge_necessary num,positive num⟩

theorem triple {x y z : Ordinal.{u}} (hy : y ≤ x) (hz : z ≤ y)
    (num : (ω^(ω^x + ω^y + ω^z)).card ≤ ℵ₀) :
    Ramsey (ω^(ω^(ω^x + ω^y + ω^z))) ↔
    (x = 0 ∨ ω^x = x) ∧ (y = 0 ∨ ω^y = y) ∧ (z = 0 ∨ ω^z = z) :=
  (classification num).trans (classified_three hy hz)

end Audit592.PhaseProof
#print axioms Audit592.PhaseProof.products
#print axioms Audit592.PhaseProof.positive
#print axioms Audit592.PhaseProof.classification
#print axioms Audit592.PhaseProof.triple
