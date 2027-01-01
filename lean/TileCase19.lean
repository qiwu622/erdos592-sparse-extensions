import TileCover
import TileEntry
import ResCaso19
import ProCaso19N9
import ProCaso19N10
import ProCaso19N11
import ProCaso19N12
import ProCaso19N13
import ProCaso19N14

/-! 由 scripts/emit_tile592.py 生成。只读取底层表检查与空子句证明。 -/
open Particion592.Nucleo Particion592.Nucleo.Caso19
namespace Audit592.Tile.Case19
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false
noncomputable def world := completar baseL bancosL [pg9extra,pg10extra,pg11extra,pg12extra,pg13extra,pg14extra]
noncomputable def book : Banco := (Coleccion.rama (Coleccion.rama pg9Banco (Coleccion.rama pg10Banco pg11Banco)) (Coleccion.rama pg12Banco (Coleccion.rama pg13Banco pg14Banco)))
private theorem sink : Muerto world := muerto (by decide +kernel)

private theorem paper9 {A : Mundo} (z : Muerto A) (h : Coinciden pg9M A 9) :
    Tiles A columnas pg9Banco := by
  have a := Lista.menu (table592% ProCaso19N9 Particion592.Nucleo.Caso19.listapg9F) (table592% ProCaso19N9 Particion592.Nucleo.Caso19.reglaspg9G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso19N9 Particion592.Nucleo.Caso19.prodpg9T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso19N9 Particion592.Nucleo.Caso19.okpg9Y0)) (sheet z a u (no_gira _) (table592% ProCaso19N9 Particion592.Nucleo.Caso19.okpg9Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso19N9 Particion592.Nucleo.Caso19.okpg9Y2)) (sheet z a u (no_gira _) (table592% ProCaso19N9 Particion592.Nucleo.Caso19.okpg9Y3))))

private theorem paper10 {A : Mundo} (z : Muerto A) (h : Coinciden pg10M A 10) :
    Tiles A columnas pg10Banco := by
  have a := Lista.menu (table592% ProCaso19N10 Particion592.Nucleo.Caso19.listapg10F) (table592% ProCaso19N10 Particion592.Nucleo.Caso19.reglaspg10G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso19N10 Particion592.Nucleo.Caso19.prodpg10T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso19N10 Particion592.Nucleo.Caso19.okpg10Y0)) (sheet z a u (no_gira _) (table592% ProCaso19N10 Particion592.Nucleo.Caso19.okpg10Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso19N10 Particion592.Nucleo.Caso19.okpg10Y2)) (sheet z a u (no_gira _) (table592% ProCaso19N10 Particion592.Nucleo.Caso19.okpg10Y3))))

private theorem paper11 {A : Mundo} (z : Muerto A) (h : Coinciden pg11M A 11) :
    Tiles A columnas pg11Banco := by
  have a := Lista.menu (table592% ProCaso19N11 Particion592.Nucleo.Caso19.listapg11F) (table592% ProCaso19N11 Particion592.Nucleo.Caso19.reglaspg11G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso19N11 Particion592.Nucleo.Caso19.prodpg11T) (M:=A) h z
  exact (merge (sheet z a u (no_gira _) (table592% ProCaso19N11 Particion592.Nucleo.Caso19.okpg11Y0)) (merge (sheet z a u (no_gira _) (table592% ProCaso19N11 Particion592.Nucleo.Caso19.okpg11Y1)) (sheet z a u (no_gira _) (table592% ProCaso19N11 Particion592.Nucleo.Caso19.okpg11Y2))))

private theorem paper12 {A : Mundo} (z : Muerto A) (h : Coinciden pg12M A 12) :
    Tiles A columnas pg12Banco := by
  have a := Lista.menu (table592% ProCaso19N12 Particion592.Nucleo.Caso19.listapg12F) (table592% ProCaso19N12 Particion592.Nucleo.Caso19.reglaspg12G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso19N12 Particion592.Nucleo.Caso19.prodpg12T) (M:=A) h z
  exact (merge (sheet z a u (no_gira _) (table592% ProCaso19N12 Particion592.Nucleo.Caso19.okpg12Y0)) (merge (sheet z a u (no_gira _) (table592% ProCaso19N12 Particion592.Nucleo.Caso19.okpg12Y1)) (sheet z a u (no_gira _) (table592% ProCaso19N12 Particion592.Nucleo.Caso19.okpg12Y2))))

private theorem paper13 {A : Mundo} (z : Muerto A) (h : Coinciden pg13M A 13) :
    Tiles A columnas pg13Banco := by
  have a := Lista.menu (table592% ProCaso19N13 Particion592.Nucleo.Caso19.listapg13F) (table592% ProCaso19N13 Particion592.Nucleo.Caso19.reglaspg13G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso19N13 Particion592.Nucleo.Caso19.prodpg13T) (M:=A) h z
  exact (merge (sheet z a u (no_gira _) (table592% ProCaso19N13 Particion592.Nucleo.Caso19.okpg13Y0)) (merge (sheet z a u (no_gira _) (table592% ProCaso19N13 Particion592.Nucleo.Caso19.okpg13Y1)) (sheet z a u (no_gira _) (table592% ProCaso19N13 Particion592.Nucleo.Caso19.okpg13Y2))))

private theorem paper14 {A : Mundo} (z : Muerto A) (h : Coinciden pg14M A 14) :
    Tiles A columnas pg14Banco := by
  have a := Lista.menu (table592% ProCaso19N14 Particion592.Nucleo.Caso19.listapg14F) (table592% ProCaso19N14 Particion592.Nucleo.Caso19.reglaspg14G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso19N14 Particion592.Nucleo.Caso19.prodpg14T) (M:=A) h z
  exact (sheet z a u (no_gira _) (table592% ProCaso19N14 Particion592.Nucleo.Caso19.okpg14Y0))

#trasladar bancoL iniciales localMap "datos/L19.cam" "datos/R19.locales"
#trasladar book condiciones tileMap "datos/P19.cam" "datos/R19.perfiles"

theorem chart : Chart world columnas book :=
  close refutacion tileMap
    (localMap _ (acreditaL (ampliar _ _ _)))
    (merge (merge (paper9 sink ⟨rfl,rfl,rfl,rfl⟩) (merge (paper10 sink ⟨rfl,rfl,rfl,rfl⟩) (paper11 sink ⟨rfl,rfl,rfl,rfl⟩))) (merge (paper12 sink ⟨rfl,rfl,rfl,rfl⟩) (merge (paper13 sink ⟨rfl,rfl,rfl,rfl⟩) (paper14 sink ⟨rfl,rfl,rfl,rfl⟩))))

end Audit592.Tile.Case19
#print axioms Audit592.Tile.Case19.chart
