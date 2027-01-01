import CoordBridge
import UCompleto

/-! 仅引入任意长度的覆盖方向。最优性另证。 -/
namespace Audit592.Coord
open Particion592 Particion592.Reflejo

theorem uniform_upper (w : List Nat) (a : Word w) :
    ∃ xs, valid w xs = true ∧ cost w xs ≤ 15 := by
  obtain ⟨p,b,k,y⟩ := Nucleo.Superior.cubre_todas w a.2 a.1
  exact (realizable_iff w 15).mp ⟨a,por_perfil a.1 b (by omega) y⟩

#print axioms uniform_upper
end Audit592.Coord
