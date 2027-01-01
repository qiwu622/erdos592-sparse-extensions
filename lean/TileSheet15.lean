import TileLanguage
import TileCase15

/-! 由 scripts/emit_tile_heads.py 生成。第 15 个来源产品上的三带覆盖。 -/
namespace Audit592.Tile
open Particion592.Nucleo SourceLanguage.Heads
set_option maxRecDepth 131072
set_option maxHeartbeats 0
set_option Elab.async false

theorem head15 : Complete 2 ⟨2, [(true, 1), (false, 0), (true, 2), (false, 1), (true, 2), (false, 1)]⟩ :=
  complete check15 (A := Case15.world) (R := Caso15.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Case15.chart

end Audit592.Tile
#print axioms Audit592.Tile.head15
