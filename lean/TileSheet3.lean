import TileLanguage
import TileCase3

/-! 由 scripts/emit_tile_heads.py 生成。第 3 个来源产品上的三带覆盖。 -/
namespace Audit592.Tile
open Particion592.Nucleo SourceLanguage.Heads
set_option maxRecDepth 131072
set_option maxHeartbeats 0
set_option Elab.async false

theorem head3 : Complete 1 ⟨2, [(true, 0), (false, 0), (true, 2)]⟩ :=
  complete check3 (A := Case3.world) (R := Caso3.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Case3.chart

end Audit592.Tile
#print axioms Audit592.Tile.head3
