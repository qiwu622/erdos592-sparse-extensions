import TileLanguage
import TileCase6

/-! 由 scripts/emit_tile_heads.py 生成。第 6 个来源产品上的三带覆盖。 -/
namespace Audit592.Tile
open Particion592.Nucleo SourceLanguage.Heads
set_option maxRecDepth 131072
set_option maxHeartbeats 0
set_option Elab.async false

theorem head6 : Complete 1 ⟨0, [(true, 1), (false, 3), (true, 0), (false, 1), (true, 0)]⟩ :=
  complete check6 (A := Case6.world) (R := Caso6.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Case6.chart

end Audit592.Tile
#print axioms Audit592.Tile.head6
