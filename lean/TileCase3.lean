import TileCover
import TileEntry
import ResCaso3
import ProCaso3N12
import ProCaso3N13
import ProCaso3N14
import ProCaso3N15
import ProCaso3N16
import ProCaso3N17
import ProCaso3N18
import ProCaso3N19

/-! 由 scripts/emit_tile592.py 生成。只读取底层表检查与空子句证明。 -/
open Particion592.Nucleo Particion592.Nucleo.Caso3
namespace Audit592.Tile.Case3
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false
noncomputable def world := completar baseL bancosL [pg12extra,pg13extra,pg14extra,pg15extra,pg16extra,pg17extra,pg18extra,pg19extra]
noncomputable def book : Banco := (Coleccion.rama (Coleccion.rama (Coleccion.rama pg12Banco pg13Banco) (Coleccion.rama pg14Banco pg15Banco)) (Coleccion.rama (Coleccion.rama pg16Banco pg17Banco) (Coleccion.rama pg18Banco pg19Banco)))
private theorem sink : Muerto world := muerto (by decide +kernel)

private theorem paper12 {A : Mundo} (z : Muerto A) (h : Coinciden pg12M A 12) :
    Tiles A columnas pg12Banco := by
  have a := Lista.menu (table592% ProCaso3N12 Particion592.Nucleo.Caso3.listapg12F) (table592% ProCaso3N12 Particion592.Nucleo.Caso3.reglaspg12G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso3N12 Particion592.Nucleo.Caso3.prodpg12T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso3N12 Particion592.Nucleo.Caso3.okpg12Y0)) (merge (sheet z a u (no_gira _) (table592% ProCaso3N12 Particion592.Nucleo.Caso3.okpg12Y1)) (sheet z a u (no_gira _) (table592% ProCaso3N12 Particion592.Nucleo.Caso3.okpg12Y2)))) (merge (sheet z a u (no_gira _) (table592% ProCaso3N12 Particion592.Nucleo.Caso3.okpg12Y3)) (merge (sheet z a u (no_gira _) (table592% ProCaso3N12 Particion592.Nucleo.Caso3.okpg12Y4)) (sheet z a u (no_gira _) (table592% ProCaso3N12 Particion592.Nucleo.Caso3.okpg12Y5)))))

private theorem paper13 {A : Mundo} (z : Muerto A) (h : Coinciden pg13M A 13) :
    Tiles A columnas pg13Banco := by
  have a := Lista.menu (table592% ProCaso3N13 Particion592.Nucleo.Caso3.listapg13F) (table592% ProCaso3N13 Particion592.Nucleo.Caso3.reglaspg13G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso3N13 Particion592.Nucleo.Caso3.prodpg13T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso3N13 Particion592.Nucleo.Caso3.okpg13Y0)) (sheet z a u (no_gira _) (table592% ProCaso3N13 Particion592.Nucleo.Caso3.okpg13Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso3N13 Particion592.Nucleo.Caso3.okpg13Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso3N13 Particion592.Nucleo.Caso3.okpg13Y3)) (sheet z a u (no_gira _) (table592% ProCaso3N13 Particion592.Nucleo.Caso3.okpg13Y4)))))

private theorem paper14 {A : Mundo} (z : Muerto A) (h : Coinciden pg14M A 14) :
    Tiles A columnas pg14Banco := by
  have a := Lista.menu (table592% ProCaso3N14 Particion592.Nucleo.Caso3.listapg14F) (table592% ProCaso3N14 Particion592.Nucleo.Caso3.reglaspg14G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso3N14 Particion592.Nucleo.Caso3.prodpg14T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso3N14 Particion592.Nucleo.Caso3.okpg14Y0)) (sheet z a u (no_gira _) (table592% ProCaso3N14 Particion592.Nucleo.Caso3.okpg14Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso3N14 Particion592.Nucleo.Caso3.okpg14Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso3N14 Particion592.Nucleo.Caso3.okpg14Y3)) (sheet z a u (no_gira _) (table592% ProCaso3N14 Particion592.Nucleo.Caso3.okpg14Y4)))))

private theorem paper15 {A : Mundo} (z : Muerto A) (h : Coinciden pg15M A 15) :
    Tiles A columnas pg15Banco := by
  have a := Lista.menu (table592% ProCaso3N15 Particion592.Nucleo.Caso3.listapg15F) (table592% ProCaso3N15 Particion592.Nucleo.Caso3.reglaspg15G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso3N15 Particion592.Nucleo.Caso3.prodpg15T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso3N15 Particion592.Nucleo.Caso3.okpg15Y0)) (sheet z a u (no_gira _) (table592% ProCaso3N15 Particion592.Nucleo.Caso3.okpg15Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso3N15 Particion592.Nucleo.Caso3.okpg15Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso3N15 Particion592.Nucleo.Caso3.okpg15Y3)) (sheet z a u (no_gira _) (table592% ProCaso3N15 Particion592.Nucleo.Caso3.okpg15Y4)))))

private theorem paper16 {A : Mundo} (z : Muerto A) (h : Coinciden pg16M A 16) :
    Tiles A columnas pg16Banco := by
  have a := Lista.menu (table592% ProCaso3N16 Particion592.Nucleo.Caso3.listapg16F) (table592% ProCaso3N16 Particion592.Nucleo.Caso3.reglaspg16G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso3N16 Particion592.Nucleo.Caso3.prodpg16T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso3N16 Particion592.Nucleo.Caso3.okpg16Y0)) (sheet z a u (no_gira _) (table592% ProCaso3N16 Particion592.Nucleo.Caso3.okpg16Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso3N16 Particion592.Nucleo.Caso3.okpg16Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso3N16 Particion592.Nucleo.Caso3.okpg16Y3)) (sheet z a u (no_gira _) (table592% ProCaso3N16 Particion592.Nucleo.Caso3.okpg16Y4)))))

private theorem paper17 {A : Mundo} (z : Muerto A) (h : Coinciden pg17M A 17) :
    Tiles A columnas pg17Banco := by
  have a := Lista.menu (table592% ProCaso3N17 Particion592.Nucleo.Caso3.listapg17F) (table592% ProCaso3N17 Particion592.Nucleo.Caso3.reglaspg17G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso3N17 Particion592.Nucleo.Caso3.prodpg17T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso3N17 Particion592.Nucleo.Caso3.okpg17Y0)) (sheet z a u (no_gira _) (table592% ProCaso3N17 Particion592.Nucleo.Caso3.okpg17Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso3N17 Particion592.Nucleo.Caso3.okpg17Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso3N17 Particion592.Nucleo.Caso3.okpg17Y3)) (sheet z a u (no_gira _) (table592% ProCaso3N17 Particion592.Nucleo.Caso3.okpg17Y4)))))

private theorem paper18 {A : Mundo} (z : Muerto A) (h : Coinciden pg18M A 18) :
    Tiles A columnas pg18Banco := by
  have a := Lista.menu (table592% ProCaso3N18 Particion592.Nucleo.Caso3.listapg18F) (table592% ProCaso3N18 Particion592.Nucleo.Caso3.reglaspg18G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso3N18 Particion592.Nucleo.Caso3.prodpg18T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso3N18 Particion592.Nucleo.Caso3.okpg18Y0)) (sheet z a u (no_gira _) (table592% ProCaso3N18 Particion592.Nucleo.Caso3.okpg18Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso3N18 Particion592.Nucleo.Caso3.okpg18Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso3N18 Particion592.Nucleo.Caso3.okpg18Y3)) (sheet z a u (no_gira _) (table592% ProCaso3N18 Particion592.Nucleo.Caso3.okpg18Y4)))))

private theorem paper19 {A : Mundo} (z : Muerto A) (h : Coinciden pg19M A 19) :
    Tiles A columnas pg19Banco := by
  have a := Lista.menu (table592% ProCaso3N19 Particion592.Nucleo.Caso3.listapg19F) (table592% ProCaso3N19 Particion592.Nucleo.Caso3.reglaspg19G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso3N19 Particion592.Nucleo.Caso3.prodpg19T) (M:=A) h z
  exact (merge (sheet z a u (no_gira _) (table592% ProCaso3N19 Particion592.Nucleo.Caso3.okpg19Y0)) (merge (sheet z a u (no_gira _) (table592% ProCaso3N19 Particion592.Nucleo.Caso3.okpg19Y1)) (sheet z a u (no_gira _) (table592% ProCaso3N19 Particion592.Nucleo.Caso3.okpg19Y2))))

#trasladar bancoL iniciales localMap "datos/L3.cam" "datos/R3.locales"
#trasladar book condiciones tileMap "datos/P3.cam" "datos/R3.perfiles"

theorem chart : Chart world columnas book :=
  close refutacion tileMap
    (localMap _ (acreditaL (ampliar _ _ _)))
    (merge (merge (merge (paper12 sink ⟨rfl,rfl,rfl,rfl⟩) (paper13 sink ⟨rfl,rfl,rfl,rfl⟩)) (merge (paper14 sink ⟨rfl,rfl,rfl,rfl⟩) (paper15 sink ⟨rfl,rfl,rfl,rfl⟩))) (merge (merge (paper16 sink ⟨rfl,rfl,rfl,rfl⟩) (paper17 sink ⟨rfl,rfl,rfl,rfl⟩)) (merge (paper18 sink ⟨rfl,rfl,rfl,rfl⟩) (paper19 sink ⟨rfl,rfl,rfl,rfl⟩))))

end Audit592.Tile.Case3
#print axioms Audit592.Tile.Case3.chart
