import MixReduction
import SourceHeads
import ThresholdTransfer

/-! 正向中只在产品语言的证明中调用固定稿本的局部轮廓和反射定理。
二十八个直接域完全改用三带的逐段构造。 -/
noncomputable section
open Ordinal Cardinal Independent592 Particion592
open scoped Ordinal Cardinal
namespace Audit592.MixCert
open Coord Coord.Corner Coord.Threshold SourceLanguage SourceLanguage.Residual.Lift

theorem product_solo {w : List Nat} (hw : WordOK w) (h : ProductCase w) : Solo w 15 := by
  obtain ⟨z,p,m,k⟩ := h
  have g : HeadCover z p := by
    rcases m with ⟨rfl,j⟩|⟨rfl,j⟩
    · exact Heads.all11 p j
    exact Heads.all12 p j
  have c := cover_product (fun f i => (List.mem_singleton.mp i).symm ▸ g) k
  obtain ⟨q,v,l,a⟩ := c
  exact (realizable_iff w 15).mp ⟨hw,Reflejo.por_perfil hw.1 v l a⟩

theorem coord : Covers 15 := by
  intro w hw
  exact (together_iff hw 15).mpr ((all_iff (by decide : 11 ≤ 15)).mpr
    (fun _ a p => product_solo a p) w hw)

universe u
theorem positive {a : Ordinal.{u}} (num : a.card ≤ ℵ₀) :
    Classified a → Ramsey (ω^a) := coord.positive (by decide) num

theorem classification {a : Ordinal.{u}} (num : a.card ≤ ℵ₀) :
    Ramsey (ω^a) ↔ Classified a := ⟨edge_necessary num,positive num⟩

theorem triple {x y z : Ordinal.{u}} (hy : y ≤ x) (hz : z ≤ y)
    (num : (ω^(ω^x + ω^y + ω^z)).card ≤ ℵ₀) :
    Ramsey (ω^(ω^(ω^x + ω^y + ω^z))) ↔
    (x = 0 ∨ ω^x = x) ∧ (y = 0 ∨ ω^y = y) ∧ (z = 0 ∨ ω^z = z) :=
  (classification num).trans (classified_three hy hz)

end Audit592.MixCert
#print axioms Audit592.MixCert.product_solo
#print axioms Audit592.MixCert.coord
#print axioms Audit592.MixCert.positive
#print axioms Audit592.MixCert.classification
#print axioms Audit592.MixCert.triple
