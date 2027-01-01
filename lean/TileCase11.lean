import TileCover
import TileEntry
import ResCaso11
import ProCaso11N2

/-! 由 scripts/emit_tile592.py 生成。只读取底层表检查与空子句证明。 -/
open Particion592.Nucleo Particion592.Nucleo.Caso11
namespace Audit592.Tile.Case11
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false
noncomputable def world := completar baseL bancosL [pg2extra]
noncomputable def book : Banco := pg2Banco
private theorem sink : Muerto world := muerto (by decide +kernel)

private theorem paper2 {A : Mundo} (z : Muerto A) (h : Coinciden pg2M A 2) :
    Tiles A columnas pg2Banco := by
  have a := Lista.menu (table592% ProCaso11N2 Particion592.Nucleo.Caso11.listapg2F) (table592% ProCaso11N2 Particion592.Nucleo.Caso11.reglaspg2G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso11N2 Particion592.Nucleo.Caso11.prodpg2T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso11N2 Particion592.Nucleo.Caso11.okpg2Y0)) (merge (sheet z a u (no_gira _) (table592% ProCaso11N2 Particion592.Nucleo.Caso11.okpg2Y1)) (sheet z a u (no_gira _) (table592% ProCaso11N2 Particion592.Nucleo.Caso11.okpg2Y2)))) (merge (sheet z a u (no_gira _) (table592% ProCaso11N2 Particion592.Nucleo.Caso11.okpg2Y3)) (merge (sheet z a u (no_gira _) (table592% ProCaso11N2 Particion592.Nucleo.Caso11.okpg2Y4)) (sheet z a u (no_gira _) (table592% ProCaso11N2 Particion592.Nucleo.Caso11.okpg2Y5)))))

#trasladar bancoL iniciales localMap "datos/L11.cam" "datos/R11.locales"
#trasladar book condiciones tileMap "datos/P11.cam" "datos/R11.perfiles"

theorem chart : Chart world columnas book :=
  close refutacion tileMap
    (localMap _ (acreditaL (ampliar _ _ _)))
    (paper2 sink ⟨rfl,rfl,rfl,rfl⟩)

end Audit592.Tile.Case11
#print axioms Audit592.Tile.Case11.chart
