import TileLanguage
import TileCase5

/-! 由 scripts/emit_tile_heads.py 生成。第 5 个来源产品上的三带覆盖。 -/
namespace Audit592.Tile
open Particion592.Nucleo SourceLanguage.Heads
set_option maxRecDepth 131072
set_option maxHeartbeats 0
set_option Elab.async false

theorem head5 : Complete 1 ⟨0, [(true, 2), (true, 0), (false, 1), (false, 0), (true, 2), (true, 0)]⟩ :=
  complete check5 (A := Case5.world) (R := Caso5.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Case5.chart

end Audit592.Tile
#print axioms Audit592.Tile.head5
