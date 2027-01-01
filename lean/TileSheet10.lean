import TileLanguage
import TileCase10

/-! 由 scripts/emit_tile_heads.py 生成。第 10 个来源产品上的三带覆盖。 -/
namespace Audit592.Tile
open Particion592.Nucleo SourceLanguage.Heads
set_option maxRecDepth 131072
set_option maxHeartbeats 0
set_option Elab.async false

theorem head10 : Complete 1 ⟨0, [(true, 2), (true, 0), (false, 3), (true, 0), (false, 1)]⟩ :=
  complete check10 (A := Case10.world) (R := Caso10.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Case10.chart

end Audit592.Tile
#print axioms Audit592.Tile.head10
