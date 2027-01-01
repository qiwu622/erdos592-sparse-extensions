import TileCover
import TileEntry
import ResCaso15
import ProCaso15N8
import ProCaso15N9

/-! 由 scripts/emit_tile592.py 生成。只读取底层表检查与空子句证明。 -/
open Particion592.Nucleo Particion592.Nucleo.Caso15
namespace Audit592.Tile.Case15
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false
noncomputable def world := completar baseL bancosL [pg8extra,pg9extra]
noncomputable def book : Banco := (Coleccion.rama pg8Banco pg9Banco)
private theorem sink : Muerto world := muerto (by decide +kernel)

private theorem paper8 {A : Mundo} (z : Muerto A) (h : Coinciden pg8M A 8) :
    Tiles A columnas pg8Banco := by
  have a := Lista.menu (table592% ProCaso15N8 Particion592.Nucleo.Caso15.listapg8F) (table592% ProCaso15N8 Particion592.Nucleo.Caso15.reglaspg8G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso15N8 Particion592.Nucleo.Caso15.prodpg8T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso15N8 Particion592.Nucleo.Caso15.okpg8Y0)) (sheet z a u (no_gira _) (table592% ProCaso15N8 Particion592.Nucleo.Caso15.okpg8Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso15N8 Particion592.Nucleo.Caso15.okpg8Y2)) (sheet z a u (no_gira _) (table592% ProCaso15N8 Particion592.Nucleo.Caso15.okpg8Y3))))

private theorem paper9 {A : Mundo} (z : Muerto A) (h : Coinciden pg9M A 9) :
    Tiles A columnas pg9Banco := by
  have a := Lista.menu (table592% ProCaso15N9 Particion592.Nucleo.Caso15.listapg9F) (table592% ProCaso15N9 Particion592.Nucleo.Caso15.reglaspg9G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso15N9 Particion592.Nucleo.Caso15.prodpg9T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso15N9 Particion592.Nucleo.Caso15.okpg9Y0)) (sheet z a u (no_gira _) (table592% ProCaso15N9 Particion592.Nucleo.Caso15.okpg9Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso15N9 Particion592.Nucleo.Caso15.okpg9Y2)) (sheet z a u (no_gira _) (table592% ProCaso15N9 Particion592.Nucleo.Caso15.okpg9Y3))))

#trasladar bancoL iniciales localMap "datos/L15.cam" "datos/R15.locales"
#trasladar book condiciones tileMap "datos/P15.cam" "datos/R15.perfiles"

theorem chart : Chart world columnas book :=
  close refutacion tileMap
    (localMap _ (acreditaL (ampliar _ _ _)))
    (merge (paper8 sink ⟨rfl,rfl,rfl,rfl⟩) (paper9 sink ⟨rfl,rfl,rfl,rfl⟩))

end Audit592.Tile.Case15
#print axioms Audit592.Tile.Case15.chart
