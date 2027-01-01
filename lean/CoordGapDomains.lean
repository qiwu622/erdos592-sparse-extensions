import CoordGapMaster
import SourceHeads
import CompactCase5
import CompactCase6
import CompactCase7
import CompactCase11
import CompactCase12
import CompactCase15
import CompactCase16
import CompactCase17
import CompactCase18
import CompactCase19
import CompactCase20
import CompactCase21
import CompactCase22
import CompactCase23
import CompactCase24
import CompactCase25
import CompactCase26
import CompactCase27
import CompactCase28
import CompactCase29
import CompactCase30
import CompactCase31
import CompactCase32
import CompactCase33
import CompactCase34
import CompactCase35
import CompactCase36
import CompactCase37
import CompactCase38
import CompactCase39
import CompactCase40

/-! 只导入余下 31 个直接域和产品头局部证明。
未导入 CompactDomains、CompactExhaustive 或被消去的八个域。 -/
namespace Audit592.SourceLanguage.GapReduce
open Combined Residual.Lift Particion592 Particion592.Nucleo Particion592.Nucleo.Superior
open Particion592.Verificador Coord.Threshold Coord.Corner

theorem rest : ∀ q ∈ remain, Logrado maestro q := by
  unfold remain
  simp only [List.forall_mem_cons,List.not_mem_nil]
  exact ⟨domain5, domain6, domain7, domain11, domain12, domain15, domain16, domain17, domain18, domain19, domain20, domain21, domain22, domain23, domain24, domain25, domain26, domain27, domain28, domain29, domain30, domain31, domain32, domain33, domain34, domain35, domain36, domain37, domain38, domain39, domain40, fun _ h => h.elim⟩

theorem productCase : ∀ z p, Roster z p → HeadCover z p := by
  rintro z p (⟨rfl,m⟩|⟨rfl,m⟩)
  · exact Heads.all11 p m
  · exact Heads.all12 p m

theorem on_hard {w : List Nat} (hw : WordOK w) (h : ¬Solo w 3) : Cubre 15 w := by
  have direct {u q} (m : q ∈ remain) (a : ternaria u) (k : runDFA maestro.salto q u = true) :
      Cubre 15 u := by
    rw [run_eq] at k
    exact rest q m u a k
  have prod {u z p} (m : Roster z p) (k : Product [p] 1 z u) : Cubre 15 u := by
    apply cover_product _ k
    intro f hf
    have e := List.mem_singleton.mp hf
    subst f
    exact productCase z p m
  rcases master_min.2.1 w hw h with ⟨q,_,m,k|k⟩|⟨z,p,m,_,k|k⟩
  · exact direct m hw.2 k
  · exact (direct m (ternaria_vuelta hw.2) k).girar
  · exact prod m k
  · exact (prod m k).girar

end Audit592.SourceLanguage.GapReduce
#print axioms Audit592.SourceLanguage.GapReduce.on_hard
