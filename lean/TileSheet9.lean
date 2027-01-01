import TileLanguage
import TileCase9

/-! 由 scripts/emit_tile_heads.py 生成。第 9 个来源产品上的三带覆盖。 -/
namespace Audit592.Tile
open Particion592.Nucleo SourceLanguage.Heads
set_option maxRecDepth 131072
set_option maxHeartbeats 0
set_option Elab.async false

theorem head9 : Complete 1 ⟨1, [(false, 2), (true, 0), (false, 1), (true, 0)]⟩ :=
  complete check9 (A := Case9.world) (R := Caso9.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Case9.chart

end Audit592.Tile
#print axioms Audit592.Tile.head9
