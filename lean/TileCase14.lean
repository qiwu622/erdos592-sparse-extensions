import TileCover
import TileEntry
import ResCaso14
import ProCaso14N6
import ProCaso14N7

/-! 由 scripts/emit_tile592.py 生成。只读取底层表检查与空子句证明。 -/
open Particion592.Nucleo Particion592.Nucleo.Caso14
namespace Audit592.Tile.Case14
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false
noncomputable def world := completar baseL bancosL [pg6extra,pg7extra]
noncomputable def book : Banco := (Coleccion.rama pg6Banco pg7Banco)
private theorem sink : Muerto world := muerto (by decide +kernel)

private theorem paper6 {A : Mundo} (z : Muerto A) (h : Coinciden pg6M A 6) :
    Tiles A columnas pg6Banco := by
  have a := Lista.menu (table592% ProCaso14N6 Particion592.Nucleo.Caso14.listapg6F) (table592% ProCaso14N6 Particion592.Nucleo.Caso14.reglaspg6G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso14N6 Particion592.Nucleo.Caso14.prodpg6T) (M:=A) h z
  exact (merge (sheet z a u (no_gira _) (table592% ProCaso14N6 Particion592.Nucleo.Caso14.okpg6Y0)) (merge (sheet z a u (no_gira _) (table592% ProCaso14N6 Particion592.Nucleo.Caso14.okpg6Y1)) (sheet z a u (no_gira _) (table592% ProCaso14N6 Particion592.Nucleo.Caso14.okpg6Y2))))

private theorem paper7 {A : Mundo} (z : Muerto A) (h : Coinciden pg7M A 7) :
    Tiles A columnas pg7Banco := by
  have a := Lista.menu (table592% ProCaso14N7 Particion592.Nucleo.Caso14.listapg7F) (table592% ProCaso14N7 Particion592.Nucleo.Caso14.reglaspg7G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso14N7 Particion592.Nucleo.Caso14.prodpg7T) (M:=A) h z
  exact (sheet z a u (no_gira _) (table592% ProCaso14N7 Particion592.Nucleo.Caso14.okpg7Y0))

#trasladar bancoL iniciales localMap "datos/L14.cam" "datos/R14.locales"
#trasladar book condiciones tileMap "datos/P14.cam" "datos/R14.perfiles"

theorem chart : Chart world columnas book :=
  close refutacion tileMap
    (localMap _ (acreditaL (ampliar _ _ _)))
    (merge (paper6 sink ⟨rfl,rfl,rfl,rfl⟩) (paper7 sink ⟨rfl,rfl,rfl,rfl⟩))

end Audit592.Tile.Case14
#print axioms Audit592.Tile.Case14.chart
