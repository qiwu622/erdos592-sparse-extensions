import CoordOuterBasis
import CoordGapMaster

/-! 在固定主自动机上实例化 27 行奇偶闭包与唯一极小余目录。 -/
namespace Audit592.SourceLanguage.OuterReduce
open Combined Residual.Lift Particion592.Nucleo.Superior
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

theorem stable : Stable view := by constructor <;> decide +kernel

theorem master_iff (s : List Nat) (t : HeadsList) :
    Need maestro.salto s t ↔ kept ⊆ s ∧ keys ⊆ t :=
  selection faithful checks GapReduce.verified stable s t

theorem master_min :
    Need maestro.salto kept keys ∧ kept.length+keys.length=48 ∧
    ∀ s t, Need maestro.salto s t → 28 ≤ s.length ∧ 20 ≤ t.length ∧ 48 ≤ s.length+t.length :=
  minimum faithful checks GapReduce.verified stable

end Audit592.SourceLanguage.OuterReduce
#print axioms Audit592.SourceLanguage.OuterReduce.master_iff
#print axioms Audit592.SourceLanguage.OuterReduce.master_min
