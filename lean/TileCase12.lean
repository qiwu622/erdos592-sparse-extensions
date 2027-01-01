import TileCover
import TileEntry
import ResCaso12
import ProCaso12N2
import ProCaso12N3

/-! 由 scripts/emit_tile592.py 生成。只读取底层表检查与空子句证明。 -/
open Particion592.Nucleo Particion592.Nucleo.Caso12
namespace Audit592.Tile.Case12
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false
noncomputable def world := completar baseL bancosL [pg2extra,pg3extra]
noncomputable def book : Banco := (Coleccion.rama pg2Banco pg3Banco)
private theorem sink : Muerto world := muerto (by decide +kernel)

private theorem paper2 {A : Mundo} (z : Muerto A) (h : Coinciden pg2M A 2) :
    Tiles A columnas pg2Banco := by
  have a := Lista.menu (table592% ProCaso12N2 Particion592.Nucleo.Caso12.listapg2F) (table592% ProCaso12N2 Particion592.Nucleo.Caso12.reglaspg2G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso12N2 Particion592.Nucleo.Caso12.prodpg2T) (M:=A) h z
  exact (merge (sheet z a u (no_gira _) (table592% ProCaso12N2 Particion592.Nucleo.Caso12.okpg2Y0)) (sheet z a u (no_gira _) (table592% ProCaso12N2 Particion592.Nucleo.Caso12.okpg2Y1)))

private theorem paper3 {A : Mundo} (z : Muerto A) (h : Coinciden pg3M A 3) :
    Tiles A columnas pg3Banco := by
  have a := Lista.menu (table592% ProCaso12N3 Particion592.Nucleo.Caso12.listapg3F) (table592% ProCaso12N3 Particion592.Nucleo.Caso12.reglaspg3G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso12N3 Particion592.Nucleo.Caso12.prodpg3T) (M:=A) h z
  exact (sheet z a u (no_gira _) (table592% ProCaso12N3 Particion592.Nucleo.Caso12.okpg3Y0))

#trasladar bancoL iniciales localMap "datos/L12.cam" "datos/R12.locales"
#trasladar book condiciones tileMap "datos/P12.cam" "datos/R12.perfiles"

theorem chart : Chart world columnas book :=
  close refutacion tileMap
    (localMap _ (acreditaL (ampliar _ _ _)))
    (merge (paper2 sink ⟨rfl,rfl,rfl,rfl⟩) (paper3 sink ⟨rfl,rfl,rfl,rfl⟩))

end Audit592.Tile.Case12
#print axioms Audit592.Tile.Case12.chart
