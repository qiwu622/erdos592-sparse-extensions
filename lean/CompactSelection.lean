import DirectWindow
import EspejoK
import DirectasK

/-! 将双向选择的最优解直接送入覆盖问题，分离域内证明与产品证明。 -/
namespace Audit592.SourceLanguage.Combined
open Residual.Lift Particion592 Particion592.Nucleo Particion592.Nucleo.Superior Particion592.Verificador
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

def indices := (List.range 41).filter (fun i => i != 3 && i != 8)
def selected := indices.map fun i => catalog[i]!

theorem selected_mem : selected ∈ choices := by decide +kernel

theorem selected_total : Selection maestro.salto selected keys :=
  (master_attains selected_mem).1.1

theorem strict_example :
    runDFA maestro.salto 2762 [1,1,3,1,1,3,2] = true ∧
    runDFA maestro.salto 354 [1,1,3,1,1,3,2] = false := by
  have hw : Alphabet [1,1,3,1,1,3,2] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  exact ⟨Direct.matches_sound faithful checks.zero hw (by decide +kernel),
    Direct.matches_sound faithful checks.zero hw (by decide +kernel)⟩

theorem sufficient (domains : ∀ q ∈ selected, Logrado maestro q)
    (heads : ∀ z p, Roster z p → HeadCover z p) : ∀ w, ternaria w → w.length % 2 = 1 → Cubre 15 w := by
  intro w hw odd
  have direct {u q} (m : q ∈ selected) (a : ternaria u) (h : runDFA maestro.salto q u = true) :
      Cubre 15 u := by
    rw [run_eq] at h
    exact domains q m u a h
  have prod {u z p} (m : Roster z p) (h : Product [p] 1 z u) : Cubre 15 u := by
    apply cover_product _ h
    intro f hf
    have e := List.mem_singleton.mp hf
    subst f
    exact heads z p m
  rcases selected_total w hw odd with ⟨q,_,m,h|h⟩|⟨z,p,m,_,h|h⟩
  · exact direct m hw h
  · exact (direct m (ternaria_vuelta hw) h).girar
  · exact prod m h
  · exact (prod m h).girar

#print axioms selected_total
#print axioms strict_example
#print axioms sufficient
end Audit592.SourceLanguage.Combined
