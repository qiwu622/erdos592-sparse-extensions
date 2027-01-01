import MixWindow
import CoordOuterBasis

/-! 在自定义转移函数上重新证明混合词分类。这里无任何外部机器语义或主机等式。 -/
namespace Audit592.MixCert
open SourceLanguage SourceLanguage.Combined SourceLanguage.OuterReduce
open SourceLanguage.Residual.Lift SourceLanguage.GapReduce
set_option maxRecDepth 131072
set_option maxHeartbeats 0
set_option Elab.async false

theorem upper : Combined.verify win proofRows (catalog.take 41) := by decide +kernel
theorem testsOK : tests.all (test win catalog) := by decide +kernel
theorem seedsOK : keys.all (seedTest win catalog) := by decide +kernel

theorem checks : Checks win :=
  ⟨sink,upper,by decide +kernel,by decide +kernel,by decide +kernel,testsOK,seedsOK⟩

theorem gaps : Verified win := by constructor <;> decide +kernel
theorem stays : Stable win := by constructor <;> decide +kernel

theorem directory : Need jump kept keys :=
  sufficient same checks gaps stays (List.Subset.refl _) (List.Subset.refl _)

theorem sharp (s : List Nat) (t : HeadsList) :
    Need jump s t ↔ kept ⊆ s ∧ keys ⊆ t :=
  OuterReduce.selection same checks gaps stays s t

end Audit592.MixCert
#print axioms Audit592.MixCert.directory
#print axioms Audit592.MixCert.sharp
