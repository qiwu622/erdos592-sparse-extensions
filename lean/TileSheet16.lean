import TileLanguage
import TileCase16

/-! 由 scripts/emit_tile_heads.py 生成。第 16 个来源产品上的三带覆盖。 -/
namespace Audit592.Tile
open Particion592.Nucleo SourceLanguage.Heads
set_option maxRecDepth 131072
set_option maxHeartbeats 0
set_option Elab.async false

theorem head16 : Complete 2 ⟨2, [(true, 1), (false, 0), (true, 2), (false, 3), (true, 1), (false, 0), (true, 2), (false, 1)]⟩ :=
  complete check16 (A := Case16.world) (R := Caso16.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Case16.chart

end Audit592.Tile
#print axioms Audit592.Tile.head16
