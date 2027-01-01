import TileCover
import TileEntry
import ResCaso9
import ProCaso9N3
import ProCaso9N4

/-! 由 scripts/emit_tile592.py 生成。只读取底层表检查与空子句证明。 -/
open Particion592.Nucleo Particion592.Nucleo.Caso9
namespace Audit592.Tile.Case9
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false
noncomputable def world := completar baseL bancosL [pg3extra,pg4extra]
noncomputable def book : Banco := (Coleccion.rama pg3Banco pg4Banco)
private theorem sink : Muerto world := muerto (by decide +kernel)

private theorem paper3 {A : Mundo} (z : Muerto A) (h : Coinciden pg3M A 3) :
    Tiles A columnas pg3Banco := by
  have a := Lista.menu (table592% ProCaso9N3 Particion592.Nucleo.Caso9.listapg3F) (table592% ProCaso9N3 Particion592.Nucleo.Caso9.reglaspg3G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso9N3 Particion592.Nucleo.Caso9.prodpg3T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso9N3 Particion592.Nucleo.Caso9.okpg3Y0)) (merge (sheet z a u (no_gira _) (table592% ProCaso9N3 Particion592.Nucleo.Caso9.okpg3Y1)) (sheet z a u (no_gira _) (table592% ProCaso9N3 Particion592.Nucleo.Caso9.okpg3Y2)))) (merge (merge (sheet z a u (no_gira _) (table592% ProCaso9N3 Particion592.Nucleo.Caso9.okpg3Y3)) (sheet z a u (no_gira _) (table592% ProCaso9N3 Particion592.Nucleo.Caso9.okpg3Y4))) (merge (sheet z a u (no_gira _) (table592% ProCaso9N3 Particion592.Nucleo.Caso9.okpg3Y5)) (sheet z a u (no_gira _) (table592% ProCaso9N3 Particion592.Nucleo.Caso9.okpg3Y6)))))

private theorem paper4 {A : Mundo} (z : Muerto A) (h : Coinciden pg4M A 4) :
    Tiles A columnas pg4Banco := by
  have a := Lista.menu (table592% ProCaso9N4 Particion592.Nucleo.Caso9.listapg4F) (table592% ProCaso9N4 Particion592.Nucleo.Caso9.reglaspg4G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso9N4 Particion592.Nucleo.Caso9.prodpg4T) (M:=A) h z
  exact (merge (sheet z a u (no_gira _) (table592% ProCaso9N4 Particion592.Nucleo.Caso9.okpg4Y0)) (sheet z a u (no_gira _) (table592% ProCaso9N4 Particion592.Nucleo.Caso9.okpg4Y1)))

#trasladar bancoL iniciales localMap "datos/L9.cam" "datos/R9.locales"
#trasladar book condiciones tileMap "datos/P9.cam" "datos/R9.perfiles"

theorem chart : Chart world columnas book :=
  close refutacion tileMap
    (localMap _ (acreditaL (ampliar _ _ _)))
    (merge (paper3 sink ⟨rfl,rfl,rfl,rfl⟩) (paper4 sink ⟨rfl,rfl,rfl,rfl⟩))

end Audit592.Tile.Case9
#print axioms Audit592.Tile.Case9.chart
