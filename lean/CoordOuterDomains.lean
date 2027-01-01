import CoordOuterMaster
import SourceHeads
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

/-! 只为间隔判据不成立且偶位出现 3 的词调用余目录。 -/
namespace Audit592.SourceLanguage.OuterReduce
open Combined Residual.Lift Particion592 Particion592.Nucleo Particion592.Nucleo.Superior
open Particion592.Verificador Coord.Threshold Coord.Corner

theorem rest : ∀ q ∈ kept, Logrado maestro q := by
  change ∀ q ∈ [232,284,382,438,474,550,626,674,754,846,924,1008,1096,1148,1226,1318,1412,1466,1520,1580,1672,1736,1770,1832,1874,1954,2028,2106], Logrado maestro q
  simp only [List.forall_mem_cons,List.not_mem_nil]
  exact ⟨domain11, domain12, domain15, domain16, domain17, domain18, domain19, domain20, domain21, domain22, domain23, domain24, domain25, domain26, domain27, domain28, domain29, domain30, domain31, domain32, domain33, domain34, domain35, domain36, domain37, domain38, domain39, domain40, fun _ h => h.elim⟩

theorem productCase : ∀ z p, Roster z p → HeadCover z p := by
  rintro z p (⟨rfl,m⟩|⟨rfl,m⟩)
  · exact Heads.all11 p m
  · exact Heads.all12 p m

theorem on_mixed {w : List Nat} (hw : WordOK w) (h : ¬Solo w 3) (ex : ¬Outer.EvenTwo w) : Cubre 15 w := by
  have direct {u q} (m : q ∈ kept) (a : ternaria u) (k : runDFA maestro.salto q u = true) :
      Cubre 15 u := by
    rw [run_eq] at k
    exact rest q m u a k
  have prod {u z p} (m : Roster z p) (k : Product [p] 1 z u) : Cubre 15 u := by
    apply cover_product _ k
    intro f hf
    have e := List.mem_singleton.mp hf
    subst f
    exact productCase z p m
  rcases master_min.1 w hw h ex with ⟨q,_,m,k|k⟩|⟨z,p,m,_,k|k⟩
  · exact direct m hw.2 k
  · exact (direct m (ternaria_vuelta hw.2) k).girar
  · exact prod m k
  · exact (prod m k).girar

end Audit592.SourceLanguage.OuterReduce
#print axioms Audit592.SourceLanguage.OuterReduce.on_mixed
