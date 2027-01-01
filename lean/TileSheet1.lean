import TileLanguage
import TileCase1

/-! 由 scripts/emit_tile_heads.py 生成。第 1 个来源产品上的三带覆盖。 -/
namespace Audit592.Tile
open Particion592.Nucleo SourceLanguage.Heads
set_option maxRecDepth 131072
set_option maxHeartbeats 0
set_option Elab.async false

theorem head1 : Complete 1 ⟨1, [(false, 0), (true, 0), (false, 1)]⟩ :=
  complete check1 (A := Case1.world) (R := Caso1.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Case1.chart

end Audit592.Tile
#print axioms Audit592.Tile.head1
