import CoordGapBasis
import DirectWindow

/-! 使 459 行状态闭包与 31 组排他见证绑定到固定版本主自动机。 -/
namespace Audit592.SourceLanguage.GapReduce
open Combined Residual.Lift Particion592.Nucleo.Superior
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

theorem t11 : verify view 1 1 gone rs11 := by decide +kernel
theorem t12 : verify view 1 2 gone rs12 := by decide +kernel
theorem t21 : verify view 2 1 gone rs21 := by decide +kernel
theorem t22 : verify view 2 2 gone rs22 := by decide +kernel
theorem hard_direct : samplesD.all (testD view) := by decide +kernel

theorem verified : Verified view := ⟨t11,t12,t21,t22,hard_direct⟩
theorem master_iff (s : List Nat) (t : HeadsList) :
    Basis maestro.salto s t ↔ (remain ⊆ s ∨ other ⊆ s) ∧ keys ⊆ t :=
  basis_iff faithful checks verified s t

theorem master_min :
    (∀ s t, Basis maestro.salto s t → 31 ≤ s.length ∧ 20 ≤ t.length ∧ 51 ≤ s.length+t.length) ∧
    Basis maestro.salto remain keys ∧ Basis maestro.salto other keys ∧ remain.length+keys.length=51 ∧
    other.length+keys.length=51 := minimum faithful checks verified

end Audit592.SourceLanguage.GapReduce
#print axioms Audit592.SourceLanguage.GapReduce.verified
#print axioms Audit592.SourceLanguage.GapReduce.master_iff
#print axioms Audit592.SourceLanguage.GapReduce.master_min
