import TresLecturas
import CostDirect
import CostBridge
import SourceUnique
import CoordBridge
import Coord141

/-! 将直接域的改进界和来源唯一性结合，抽出超出 11 的必要条件。 -/
namespace Audit592.Cost
open SourceLanguage SourceLanguage.Residual.Lift SourceLanguage.Combined
open Particion592 Particion592.Nucleo Particion592.Nucleo.Superior Particion592.Reflejo
open Particion592.Verificador
open Coord
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def Feasible (D : Nat) (w : List Nat) := ∃ xs, Coord.valid w xs = true ∧ cost w xs ≤ D

theorem feasible_of_cover {w D} (hw : Word w) (h : Cubre D w) : Feasible D w := by
  obtain ⟨p,b,k,y⟩ := h
  exact (realizable_iff w D).mp ⟨hw,por_perfil hw.1 b (by omega) y⟩

theorem high_unique {w} (hw : Word w) (no : ¬Feasible 11 w) :
    ∃ z p, Roster z p ∧ Reads z p w ∧ ∀ r q, Roster r q → Reads r q w → r = z ∧ q = p := by
  have direct {u q} (m : q ∈ selected) (a : ternaria u) (h : runDFA maestro.salto q u = true) :
      Cubre 11 u := by
    rw [run_eq] at h
    exact selected11 q m u a h
  rcases selected_total w hw.2 hw.1 with ⟨q,_,m,h|h⟩|⟨z,p,m,_,h⟩
  · exact False.elim (no (feasible_of_cover hw (direct m hw.2 h)))
  · exact False.elim (no (feasible_of_cover hw (direct m (ternaria_vuelta hw.2) h).girar))
  · exact ⟨z,p,m,h,fun _ _ n => reads_unique m n h⟩

def p4 : Pattern := ⟨0, [(true, 0), (false, 1), (false, 0), (true, 2)]⟩

theorem reads141 : Reads 1 p4 word141 := by
  have a : Mixed 1 1 word141 := by
    refine ⟨?_,?_,by decide +kernel,by decide +kernel,by decide +kernel,
      by decide +kernel,by decide +kernel⟩
    · refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
      intro u v h
      have ok : ¬ [3,3].IsInfix word141 := by decide +kernel
      exact ok ⟨u,v,by simpa using h.symm⟩
    · unfold Alphabet
      decide +kernel
  have f : Fits p4 (sources false word141) :=
    single (accepts_iff.mp (by decide +kernel))
  exact .inl (a.product List.mem_cons_self f)

theorem only141 {r q} (m : Roster r q) (h : Reads r q word141) : r = 1 ∧ q = p4 :=
  reads_unique (.inl ⟨rfl,by decide +kernel⟩) m reads141 h

#print axioms high_unique
#print axioms only141
end Audit592.Cost
