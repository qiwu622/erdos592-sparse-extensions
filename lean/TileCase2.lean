import TileCover
import TileEntry
import ResCaso2
import ProCaso2N3

/-! 由 scripts/emit_tile592.py 生成。只读取底层表检查与空子句证明。 -/
open Particion592.Nucleo Particion592.Nucleo.Caso2
namespace Audit592.Tile.Case2
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false
noncomputable def world := completar baseL bancosL [pg3extra]
noncomputable def book : Banco := pg3Banco
private theorem sink : Muerto world := muerto (by decide +kernel)

private theorem paper3 {A : Mundo} (z : Muerto A) (h : Coinciden pg3M A 3) :
    Tiles A columnas pg3Banco := by
  have a := Lista.menu (table592% ProCaso2N3 Particion592.Nucleo.Caso2.listapg3F) (table592% ProCaso2N3 Particion592.Nucleo.Caso2.reglaspg3G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso2N3 Particion592.Nucleo.Caso2.prodpg3T) (M:=A) h z
  exact (merge (sheet z a u (no_gira _) (table592% ProCaso2N3 Particion592.Nucleo.Caso2.okpg3Y0)) (merge (sheet z a u (no_gira _) (table592% ProCaso2N3 Particion592.Nucleo.Caso2.okpg3Y1)) (sheet z a u (no_gira _) (table592% ProCaso2N3 Particion592.Nucleo.Caso2.okpg3Y2))))

#trasladar bancoL iniciales localMap "datos/L2.cam" "datos/R2.locales"
#trasladar book condiciones tileMap "datos/P2.cam" "datos/R2.perfiles"

theorem chart : Chart world columnas book :=
  close refutacion tileMap
    (localMap _ (acreditaL (ampliar _ _ _)))
    (paper3 sink ⟨rfl,rfl,rfl,rfl⟩)

end Audit592.Tile.Case2
#print axioms Audit592.Tile.Case2.chart
