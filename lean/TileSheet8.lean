import TileLanguage
import TileCase8

/-! 由 scripts/emit_tile_heads.py 生成。第 8 个来源产品上的三带覆盖。 -/
namespace Audit592.Tile
open Particion592.Nucleo SourceLanguage.Heads
set_option maxRecDepth 131072
set_option maxHeartbeats 0
set_option Elab.async false

theorem head8 : Complete 1 ⟨0, [(true, 2), (true, 0), (false, 3), (true, 0), (false, 1), (true, 0)]⟩ :=
  complete check8 (A := Case8.world) (R := Caso8.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Case8.chart

end Audit592.Tile
#print axioms Audit592.Tile.head8
