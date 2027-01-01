import TileCover
import TileEntry
import ResCaso1
import ProCaso1N2

/-! 由 scripts/emit_tile592.py 生成。只读取底层表检查与空子句证明。 -/
open Particion592.Nucleo Particion592.Nucleo.Caso1
namespace Audit592.Tile.Case1
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false
noncomputable def world := completar baseL bancosL [pg2extra]
noncomputable def book : Banco := pg2Banco
private theorem sink : Muerto world := muerto (by decide +kernel)

private theorem paper2 {A : Mundo} (z : Muerto A) (h : Coinciden pg2M A 2) :
    Tiles A columnas pg2Banco := by
  have a := Lista.menu (table592% ProCaso1N2 Particion592.Nucleo.Caso1.listapg2F) (table592% ProCaso1N2 Particion592.Nucleo.Caso1.reglaspg2G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso1N2 Particion592.Nucleo.Caso1.prodpg2T) (M:=A) h z
  exact (merge (sheet z a u (no_gira _) (table592% ProCaso1N2 Particion592.Nucleo.Caso1.okpg2Y0)) (sheet z a u (no_gira _) (table592% ProCaso1N2 Particion592.Nucleo.Caso1.okpg2Y1)))

#trasladar bancoL iniciales localMap "datos/L1.cam" "datos/R1.locales"
#trasladar book condiciones tileMap "datos/P1.cam" "datos/R1.perfiles"

theorem chart : Chart world columnas book :=
  close refutacion tileMap
    (localMap _ (acreditaL (ampliar _ _ _)))
    (paper2 sink ⟨rfl,rfl,rfl,rfl⟩)

end Audit592.Tile.Case1
#print axioms Audit592.Tile.Case1.chart
