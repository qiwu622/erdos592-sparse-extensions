import TileLanguage
import TileCase13

/-! 由 scripts/emit_tile_heads.py 生成。第 13 个来源产品上的三带覆盖。 -/
namespace Audit592.Tile
open Particion592.Nucleo SourceLanguage.Heads
set_option maxRecDepth 131072
set_option maxHeartbeats 0
set_option Elab.async false

theorem head13 : Complete 2 ⟨1, [(false, 0), (true, 3), (false, 0), (true, 2)]⟩ :=
  complete check13 (A := Case13.world) (R := Caso13.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Case13.chart

end Audit592.Tile
#print axioms Audit592.Tile.head13
