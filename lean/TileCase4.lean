import TileCover
import TileEntry
import ResCaso4
import ProCaso4N8
import ProCaso4N9
import ProCaso4N10
import ProCaso4N11
import ProCaso4N12
import ProCaso4N13
import ProCaso4N14
import ProCaso4N15
import ProCaso4N16

/-! 由 scripts/emit_tile592.py 生成。只读取底层表检查与空子句证明。 -/
open Particion592.Nucleo Particion592.Nucleo.Caso4
namespace Audit592.Tile.Case4
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false
noncomputable def world := completar baseL bancosL [pg8extra,pg9extra,pg10extra,pg11extra,pg12extra,pg13extra,pg14extra,pg15extra,pg16extra]
noncomputable def book : Banco := (Coleccion.rama (Coleccion.rama (Coleccion.rama pg8Banco pg9Banco) (Coleccion.rama pg10Banco pg11Banco)) (Coleccion.rama (Coleccion.rama pg12Banco pg13Banco) (Coleccion.rama pg14Banco (Coleccion.rama pg15Banco pg16Banco))))
private theorem sink : Muerto world := muerto (by decide +kernel)

private theorem paper8 {A : Mundo} (z : Muerto A) (h : Coinciden pg8M A 8) :
    Tiles A columnas pg8Banco := by
  have a := Lista.menu (table592% ProCaso4N8 Particion592.Nucleo.Caso4.listapg8F) (table592% ProCaso4N8 Particion592.Nucleo.Caso4.reglaspg8G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso4N8 Particion592.Nucleo.Caso4.prodpg8T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso4N8 Particion592.Nucleo.Caso4.okpg8Y0)) (sheet z a u (no_gira _) (table592% ProCaso4N8 Particion592.Nucleo.Caso4.okpg8Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso4N8 Particion592.Nucleo.Caso4.okpg8Y2)) (sheet z a u (no_gira _) (table592% ProCaso4N8 Particion592.Nucleo.Caso4.okpg8Y3))))

private theorem paper9 {A : Mundo} (z : Muerto A) (h : Coinciden pg9M A 9) :
    Tiles A columnas pg9Banco := by
  have a := Lista.menu (table592% ProCaso4N9 Particion592.Nucleo.Caso4.listapg9F) (table592% ProCaso4N9 Particion592.Nucleo.Caso4.reglaspg9G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso4N9 Particion592.Nucleo.Caso4.prodpg9T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso4N9 Particion592.Nucleo.Caso4.okpg9Y0)) (sheet z a u (no_gira _) (table592% ProCaso4N9 Particion592.Nucleo.Caso4.okpg9Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso4N9 Particion592.Nucleo.Caso4.okpg9Y2)) (sheet z a u (no_gira _) (table592% ProCaso4N9 Particion592.Nucleo.Caso4.okpg9Y3))))

private theorem paper10 {A : Mundo} (z : Muerto A) (h : Coinciden pg10M A 10) :
    Tiles A columnas pg10Banco := by
  have a := Lista.menu (table592% ProCaso4N10 Particion592.Nucleo.Caso4.listapg10F) (table592% ProCaso4N10 Particion592.Nucleo.Caso4.reglaspg10G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso4N10 Particion592.Nucleo.Caso4.prodpg10T) (M:=A) h z
  exact (merge (sheet z a u (no_gira _) (table592% ProCaso4N10 Particion592.Nucleo.Caso4.okpg10Y0)) (merge (sheet z a u (no_gira _) (table592% ProCaso4N10 Particion592.Nucleo.Caso4.okpg10Y1)) (sheet z a u (no_gira _) (table592% ProCaso4N10 Particion592.Nucleo.Caso4.okpg10Y2))))

private theorem paper11 {A : Mundo} (z : Muerto A) (h : Coinciden pg11M A 11) :
    Tiles A columnas pg11Banco := by
  have a := Lista.menu (table592% ProCaso4N11 Particion592.Nucleo.Caso4.listapg11F) (table592% ProCaso4N11 Particion592.Nucleo.Caso4.reglaspg11G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso4N11 Particion592.Nucleo.Caso4.prodpg11T) (M:=A) h z
  exact (merge (sheet z a u (no_gira _) (table592% ProCaso4N11 Particion592.Nucleo.Caso4.okpg11Y0)) (merge (sheet z a u (no_gira _) (table592% ProCaso4N11 Particion592.Nucleo.Caso4.okpg11Y1)) (sheet z a u (no_gira _) (table592% ProCaso4N11 Particion592.Nucleo.Caso4.okpg11Y2))))

private theorem paper12 {A : Mundo} (z : Muerto A) (h : Coinciden pg12M A 12) :
    Tiles A columnas pg12Banco := by
  have a := Lista.menu (table592% ProCaso4N12 Particion592.Nucleo.Caso4.listapg12F) (table592% ProCaso4N12 Particion592.Nucleo.Caso4.reglaspg12G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso4N12 Particion592.Nucleo.Caso4.prodpg12T) (M:=A) h z
  exact (merge (sheet z a u (no_gira _) (table592% ProCaso4N12 Particion592.Nucleo.Caso4.okpg12Y0)) (merge (sheet z a u (no_gira _) (table592% ProCaso4N12 Particion592.Nucleo.Caso4.okpg12Y1)) (sheet z a u (no_gira _) (table592% ProCaso4N12 Particion592.Nucleo.Caso4.okpg12Y2))))

private theorem paper13 {A : Mundo} (z : Muerto A) (h : Coinciden pg13M A 13) :
    Tiles A columnas pg13Banco := by
  have a := Lista.menu (table592% ProCaso4N13 Particion592.Nucleo.Caso4.listapg13F) (table592% ProCaso4N13 Particion592.Nucleo.Caso4.reglaspg13G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso4N13 Particion592.Nucleo.Caso4.prodpg13T) (M:=A) h z
  exact (merge (sheet z a u (no_gira _) (table592% ProCaso4N13 Particion592.Nucleo.Caso4.okpg13Y0)) (merge (sheet z a u (no_gira _) (table592% ProCaso4N13 Particion592.Nucleo.Caso4.okpg13Y1)) (sheet z a u (no_gira _) (table592% ProCaso4N13 Particion592.Nucleo.Caso4.okpg13Y2))))

private theorem paper14 {A : Mundo} (z : Muerto A) (h : Coinciden pg14M A 14) :
    Tiles A columnas pg14Banco := by
  have a := Lista.menu (table592% ProCaso4N14 Particion592.Nucleo.Caso4.listapg14F) (table592% ProCaso4N14 Particion592.Nucleo.Caso4.reglaspg14G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso4N14 Particion592.Nucleo.Caso4.prodpg14T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso4N14 Particion592.Nucleo.Caso4.okpg14Y0)) (sheet z a u (no_gira _) (table592% ProCaso4N14 Particion592.Nucleo.Caso4.okpg14Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso4N14 Particion592.Nucleo.Caso4.okpg14Y2)) (sheet z a u (no_gira _) (table592% ProCaso4N14 Particion592.Nucleo.Caso4.okpg14Y3))))

private theorem paper15 {A : Mundo} (z : Muerto A) (h : Coinciden pg15M A 15) :
    Tiles A columnas pg15Banco := by
  have a := Lista.menu (table592% ProCaso4N15 Particion592.Nucleo.Caso4.listapg15F) (table592% ProCaso4N15 Particion592.Nucleo.Caso4.reglaspg15G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso4N15 Particion592.Nucleo.Caso4.prodpg15T) (M:=A) h z
  exact (merge (sheet z a u (no_gira _) (table592% ProCaso4N15 Particion592.Nucleo.Caso4.okpg15Y0)) (merge (sheet z a u (no_gira _) (table592% ProCaso4N15 Particion592.Nucleo.Caso4.okpg15Y1)) (sheet z a u (no_gira _) (table592% ProCaso4N15 Particion592.Nucleo.Caso4.okpg15Y2))))

private theorem paper16 {A : Mundo} (z : Muerto A) (h : Coinciden pg16M A 16) :
    Tiles A columnas pg16Banco := by
  have a := Lista.menu (table592% ProCaso4N16 Particion592.Nucleo.Caso4.listapg16F) (table592% ProCaso4N16 Particion592.Nucleo.Caso4.reglaspg16G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso4N16 Particion592.Nucleo.Caso4.prodpg16T) (M:=A) h z
  exact (merge (sheet z a u (no_gira _) (table592% ProCaso4N16 Particion592.Nucleo.Caso4.okpg16Y0)) (sheet z a u (no_gira _) (table592% ProCaso4N16 Particion592.Nucleo.Caso4.okpg16Y1)))

#trasladar bancoL iniciales localMap "datos/L4.cam" "datos/R4.locales"
#trasladar book condiciones tileMap "datos/P4.cam" "datos/R4.perfiles"

theorem chart : Chart world columnas book :=
  close refutacion tileMap
    (localMap _ (acreditaL (ampliar _ _ _)))
    (merge (merge (merge (paper8 sink ⟨rfl,rfl,rfl,rfl⟩) (paper9 sink ⟨rfl,rfl,rfl,rfl⟩)) (merge (paper10 sink ⟨rfl,rfl,rfl,rfl⟩) (paper11 sink ⟨rfl,rfl,rfl,rfl⟩))) (merge (merge (paper12 sink ⟨rfl,rfl,rfl,rfl⟩) (paper13 sink ⟨rfl,rfl,rfl,rfl⟩)) (merge (paper14 sink ⟨rfl,rfl,rfl,rfl⟩) (merge (paper15 sink ⟨rfl,rfl,rfl,rfl⟩) (paper16 sink ⟨rfl,rfl,rfl,rfl⟩)))))

end Audit592.Tile.Case4
#print axioms Audit592.Tile.Case4.chart
