import RayLower
import RayProper
import RayBoardX
import RayBoardY
import RayBoardZ

/-! 三条读带使用同一张指令表。上下界都不导入完整的覆盖分类。 -/
namespace Audit592.Coord.Ray
open Threshold

theorem family_exact {w : List Nat} (p : Family w) :
    WordOK w ∧ 141 ≤ w.length ∧
    (∃ xs, valid w xs = true ∧ cost w xs = 15) ∧
    ∀ ys, valid w ys = true → 15 ≤ cost w ys := by
  have m := proper p
  have a : Mix.All (Mix.compile program false) (pad w) (pad w) (pad w) :=
    ⟨readX p,readY p,readZ p⟩
  obtain ⟨xs,g,u⟩ := Mix.play (D:=15) m.1 (Nat.le_of_eq size16) a
  exact ⟨m.1,m.2,⟨xs,g,Nat.le_antisymm u (family_lower p g)⟩,
    fun _ v => family_lower p v⟩

end Audit592.Coord.Ray
#print axioms Audit592.Coord.Ray.family_exact
