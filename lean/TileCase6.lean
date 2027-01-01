import TileCover
import TileEntry
import ResCaso6
import ProCaso6N7
import ProCaso6N8
import ProCaso6N9
import ProCaso6N10
import ProCaso6N11
import ProCaso6N12

/-! 由 scripts/emit_tile592.py 生成。只读取底层表检查与空子句证明。 -/
open Particion592.Nucleo Particion592.Nucleo.Caso6
namespace Audit592.Tile.Case6
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false
noncomputable def world := completar baseL bancosL [pg7extra,pg8extra,pg9extra,pg10extra,pg11extra,pg12extra]
noncomputable def book : Banco := (Coleccion.rama (Coleccion.rama pg7Banco (Coleccion.rama pg8Banco pg9Banco)) (Coleccion.rama pg10Banco (Coleccion.rama pg11Banco pg12Banco)))
private theorem sink : Muerto world := muerto (by decide +kernel)

private theorem paper7 {A : Mundo} (z : Muerto A) (h : Coinciden pg7M A 7) :
    Tiles A columnas pg7Banco := by
  have a := Lista.menu (table592% ProCaso6N7 Particion592.Nucleo.Caso6.listapg7F) (table592% ProCaso6N7 Particion592.Nucleo.Caso6.reglaspg7G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso6N7 Particion592.Nucleo.Caso6.prodpg7T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso6N7 Particion592.Nucleo.Caso6.okpg7Y0)) (sheet z a u (no_gira _) (table592% ProCaso6N7 Particion592.Nucleo.Caso6.okpg7Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso6N7 Particion592.Nucleo.Caso6.okpg7Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso6N7 Particion592.Nucleo.Caso6.okpg7Y3)) (sheet z a u (no_gira _) (table592% ProCaso6N7 Particion592.Nucleo.Caso6.okpg7Y4)))))

private theorem paper8 {A : Mundo} (z : Muerto A) (h : Coinciden pg8M A 8) :
    Tiles A columnas pg8Banco := by
  have a := Lista.menu (table592% ProCaso6N8 Particion592.Nucleo.Caso6.listapg8F) (table592% ProCaso6N8 Particion592.Nucleo.Caso6.reglaspg8G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso6N8 Particion592.Nucleo.Caso6.prodpg8T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso6N8 Particion592.Nucleo.Caso6.okpg8Y0)) (sheet z a u (no_gira _) (table592% ProCaso6N8 Particion592.Nucleo.Caso6.okpg8Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso6N8 Particion592.Nucleo.Caso6.okpg8Y2)) (sheet z a u (no_gira _) (table592% ProCaso6N8 Particion592.Nucleo.Caso6.okpg8Y3))))

private theorem paper9 {A : Mundo} (z : Muerto A) (h : Coinciden pg9M A 9) :
    Tiles A columnas pg9Banco := by
  have a := Lista.menu (table592% ProCaso6N9 Particion592.Nucleo.Caso6.listapg9F) (table592% ProCaso6N9 Particion592.Nucleo.Caso6.reglaspg9G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso6N9 Particion592.Nucleo.Caso6.prodpg9T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso6N9 Particion592.Nucleo.Caso6.okpg9Y0)) (sheet z a u (no_gira _) (table592% ProCaso6N9 Particion592.Nucleo.Caso6.okpg9Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso6N9 Particion592.Nucleo.Caso6.okpg9Y2)) (sheet z a u (no_gira _) (table592% ProCaso6N9 Particion592.Nucleo.Caso6.okpg9Y3))))

private theorem paper10 {A : Mundo} (z : Muerto A) (h : Coinciden pg10M A 10) :
    Tiles A columnas pg10Banco := by
  have a := Lista.menu (table592% ProCaso6N10 Particion592.Nucleo.Caso6.listapg10F) (table592% ProCaso6N10 Particion592.Nucleo.Caso6.reglaspg10G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso6N10 Particion592.Nucleo.Caso6.prodpg10T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso6N10 Particion592.Nucleo.Caso6.okpg10Y0)) (sheet z a u (no_gira _) (table592% ProCaso6N10 Particion592.Nucleo.Caso6.okpg10Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso6N10 Particion592.Nucleo.Caso6.okpg10Y2)) (sheet z a u (no_gira _) (table592% ProCaso6N10 Particion592.Nucleo.Caso6.okpg10Y3))))

private theorem paper11 {A : Mundo} (z : Muerto A) (h : Coinciden pg11M A 11) :
    Tiles A columnas pg11Banco := by
  have a := Lista.menu (table592% ProCaso6N11 Particion592.Nucleo.Caso6.listapg11F) (table592% ProCaso6N11 Particion592.Nucleo.Caso6.reglaspg11G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso6N11 Particion592.Nucleo.Caso6.prodpg11T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso6N11 Particion592.Nucleo.Caso6.okpg11Y0)) (sheet z a u (no_gira _) (table592% ProCaso6N11 Particion592.Nucleo.Caso6.okpg11Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso6N11 Particion592.Nucleo.Caso6.okpg11Y2)) (sheet z a u (no_gira _) (table592% ProCaso6N11 Particion592.Nucleo.Caso6.okpg11Y3))))

private theorem paper12 {A : Mundo} (z : Muerto A) (h : Coinciden pg12M A 12) :
    Tiles A columnas pg12Banco := by
  have a := Lista.menu (table592% ProCaso6N12 Particion592.Nucleo.Caso6.listapg12F) (table592% ProCaso6N12 Particion592.Nucleo.Caso6.reglaspg12G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso6N12 Particion592.Nucleo.Caso6.prodpg12T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso6N12 Particion592.Nucleo.Caso6.okpg12Y0)) (sheet z a u (no_gira _) (table592% ProCaso6N12 Particion592.Nucleo.Caso6.okpg12Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso6N12 Particion592.Nucleo.Caso6.okpg12Y2)) (sheet z a u (no_gira _) (table592% ProCaso6N12 Particion592.Nucleo.Caso6.okpg12Y3))))

#trasladar bancoL iniciales localMap "datos/L6.cam" "datos/R6.locales"
#trasladar book condiciones tileMap "datos/P6.cam" "datos/R6.perfiles"

theorem chart : Chart world columnas book :=
  close refutacion tileMap
    (localMap _ (acreditaL (ampliar _ _ _)))
    (merge (merge (paper7 sink ⟨rfl,rfl,rfl,rfl⟩) (merge (paper8 sink ⟨rfl,rfl,rfl,rfl⟩) (paper9 sink ⟨rfl,rfl,rfl,rfl⟩))) (merge (paper10 sink ⟨rfl,rfl,rfl,rfl⟩) (merge (paper11 sink ⟨rfl,rfl,rfl,rfl⟩) (paper12 sink ⟨rfl,rfl,rfl,rfl⟩))))

end Audit592.Tile.Case6
#print axioms Audit592.Tile.Case6.chart
