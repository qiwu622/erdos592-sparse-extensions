import TileLanguage
import TileCase12

/-! 由 scripts/emit_tile_heads.py 生成。第 12 个来源产品上的三带覆盖。 -/
namespace Audit592.Tile
open Particion592.Nucleo SourceLanguage.Heads
set_option maxRecDepth 131072
set_option maxHeartbeats 0
set_option Elab.async false

theorem head12 : Complete 2 ⟨2, [(true, 0), (false, 0), (true, 2)]⟩ :=
  complete check12 (A := Case12.world) (R := Caso12.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Case12.chart

end Audit592.Tile
#print axioms Audit592.Tile.head12
