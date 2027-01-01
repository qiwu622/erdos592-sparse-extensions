import TileCover
import TileEntry
import ResCaso7
import ProCaso7N7
import ProCaso7N8
import ProCaso7N9
import ProCaso7N10
import ProCaso7N11
import ProCaso7N12
import ProCaso7N13
import ProCaso7N14
import ProCaso7N15
import ProCaso7N16
import ProCaso7N17
import ProCaso7N18
import ProCaso7N19
import ProCaso7N20

/-! 由 scripts/emit_tile592.py 生成。只读取底层表检查与空子句证明。 -/
open Particion592.Nucleo Particion592.Nucleo.Caso7
namespace Audit592.Tile.Case7
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false
noncomputable def world := completar baseL bancosL [pg7extra,pg8extra,pg9extra,pg10extra,pg11extra,pg12extra,pg13extra,pg14extra,pg15extra,pg16extra,pg17extra,pg18extra,pg19extra,pg20extra]
noncomputable def book : Banco := (Coleccion.rama (Coleccion.rama (Coleccion.rama pg7Banco (Coleccion.rama pg8Banco pg9Banco)) (Coleccion.rama (Coleccion.rama pg10Banco pg11Banco) (Coleccion.rama pg12Banco pg13Banco))) (Coleccion.rama (Coleccion.rama pg14Banco (Coleccion.rama pg15Banco pg16Banco)) (Coleccion.rama (Coleccion.rama pg17Banco pg18Banco) (Coleccion.rama pg19Banco pg20Banco))))
private theorem sink : Muerto world := muerto (by decide +kernel)

private theorem paper7 {A : Mundo} (z : Muerto A) (h : Coinciden pg7M A 7) :
    Tiles A columnas pg7Banco := by
  have a := Lista.menu (table592% ProCaso7N7 Particion592.Nucleo.Caso7.listapg7F) (table592% ProCaso7N7 Particion592.Nucleo.Caso7.reglaspg7G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso7N7 Particion592.Nucleo.Caso7.prodpg7T) (M:=A) h z
  exact (merge (merge (merge (sheet z a u (no_gira _) (table592% ProCaso7N7 Particion592.Nucleo.Caso7.okpg7Y0)) (sheet z a u (no_gira _) (table592% ProCaso7N7 Particion592.Nucleo.Caso7.okpg7Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso7N7 Particion592.Nucleo.Caso7.okpg7Y2)) (sheet z a u (no_gira _) (table592% ProCaso7N7 Particion592.Nucleo.Caso7.okpg7Y3)))) (merge (merge (sheet z a u (no_gira _) (table592% ProCaso7N7 Particion592.Nucleo.Caso7.okpg7Y4)) (sheet z a u (no_gira _) (table592% ProCaso7N7 Particion592.Nucleo.Caso7.okpg7Y5))) (merge (sheet z a u (no_gira _) (table592% ProCaso7N7 Particion592.Nucleo.Caso7.okpg7Y6)) (sheet z a u (no_gira _) (table592% ProCaso7N7 Particion592.Nucleo.Caso7.okpg7Y7)))))

private theorem paper8 {A : Mundo} (z : Muerto A) (h : Coinciden pg8M A 8) :
    Tiles A columnas pg8Banco := by
  have a := Lista.menu (table592% ProCaso7N8 Particion592.Nucleo.Caso7.listapg8F) (table592% ProCaso7N8 Particion592.Nucleo.Caso7.reglaspg8G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso7N8 Particion592.Nucleo.Caso7.prodpg8T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso7N8 Particion592.Nucleo.Caso7.okpg8Y0)) (merge (sheet z a u (no_gira _) (table592% ProCaso7N8 Particion592.Nucleo.Caso7.okpg8Y1)) (sheet z a u (no_gira _) (table592% ProCaso7N8 Particion592.Nucleo.Caso7.okpg8Y2)))) (merge (sheet z a u (no_gira _) (table592% ProCaso7N8 Particion592.Nucleo.Caso7.okpg8Y3)) (merge (sheet z a u (no_gira _) (table592% ProCaso7N8 Particion592.Nucleo.Caso7.okpg8Y4)) (sheet z a u (no_gira _) (table592% ProCaso7N8 Particion592.Nucleo.Caso7.okpg8Y5)))))

private theorem paper9 {A : Mundo} (z : Muerto A) (h : Coinciden pg9M A 9) :
    Tiles A columnas pg9Banco := by
  have a := Lista.menu (table592% ProCaso7N9 Particion592.Nucleo.Caso7.listapg9F) (table592% ProCaso7N9 Particion592.Nucleo.Caso7.reglaspg9G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso7N9 Particion592.Nucleo.Caso7.prodpg9T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso7N9 Particion592.Nucleo.Caso7.okpg9Y0)) (merge (sheet z a u (no_gira _) (table592% ProCaso7N9 Particion592.Nucleo.Caso7.okpg9Y1)) (sheet z a u (no_gira _) (table592% ProCaso7N9 Particion592.Nucleo.Caso7.okpg9Y2)))) (merge (sheet z a u (no_gira _) (table592% ProCaso7N9 Particion592.Nucleo.Caso7.okpg9Y3)) (merge (sheet z a u (no_gira _) (table592% ProCaso7N9 Particion592.Nucleo.Caso7.okpg9Y4)) (sheet z a u (no_gira _) (table592% ProCaso7N9 Particion592.Nucleo.Caso7.okpg9Y5)))))

private theorem paper10 {A : Mundo} (z : Muerto A) (h : Coinciden pg10M A 10) :
    Tiles A columnas pg10Banco := by
  have a := Lista.menu (table592% ProCaso7N10 Particion592.Nucleo.Caso7.listapg10F) (table592% ProCaso7N10 Particion592.Nucleo.Caso7.reglaspg10G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso7N10 Particion592.Nucleo.Caso7.prodpg10T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso7N10 Particion592.Nucleo.Caso7.okpg10Y0)) (sheet z a u (no_gira _) (table592% ProCaso7N10 Particion592.Nucleo.Caso7.okpg10Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso7N10 Particion592.Nucleo.Caso7.okpg10Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso7N10 Particion592.Nucleo.Caso7.okpg10Y3)) (sheet z a u (no_gira _) (table592% ProCaso7N10 Particion592.Nucleo.Caso7.okpg10Y4)))))

private theorem paper11 {A : Mundo} (z : Muerto A) (h : Coinciden pg11M A 11) :
    Tiles A columnas pg11Banco := by
  have a := Lista.menu (table592% ProCaso7N11 Particion592.Nucleo.Caso7.listapg11F) (table592% ProCaso7N11 Particion592.Nucleo.Caso7.reglaspg11G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso7N11 Particion592.Nucleo.Caso7.prodpg11T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso7N11 Particion592.Nucleo.Caso7.okpg11Y0)) (sheet z a u (no_gira _) (table592% ProCaso7N11 Particion592.Nucleo.Caso7.okpg11Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso7N11 Particion592.Nucleo.Caso7.okpg11Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso7N11 Particion592.Nucleo.Caso7.okpg11Y3)) (sheet z a u (no_gira _) (table592% ProCaso7N11 Particion592.Nucleo.Caso7.okpg11Y4)))))

private theorem paper12 {A : Mundo} (z : Muerto A) (h : Coinciden pg12M A 12) :
    Tiles A columnas pg12Banco := by
  have a := Lista.menu (table592% ProCaso7N12 Particion592.Nucleo.Caso7.listapg12F) (table592% ProCaso7N12 Particion592.Nucleo.Caso7.reglaspg12G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso7N12 Particion592.Nucleo.Caso7.prodpg12T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso7N12 Particion592.Nucleo.Caso7.okpg12Y0)) (sheet z a u (no_gira _) (table592% ProCaso7N12 Particion592.Nucleo.Caso7.okpg12Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso7N12 Particion592.Nucleo.Caso7.okpg12Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso7N12 Particion592.Nucleo.Caso7.okpg12Y3)) (sheet z a u (no_gira _) (table592% ProCaso7N12 Particion592.Nucleo.Caso7.okpg12Y4)))))

private theorem paper13 {A : Mundo} (z : Muerto A) (h : Coinciden pg13M A 13) :
    Tiles A columnas pg13Banco := by
  have a := Lista.menu (table592% ProCaso7N13 Particion592.Nucleo.Caso7.listapg13F) (table592% ProCaso7N13 Particion592.Nucleo.Caso7.reglaspg13G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso7N13 Particion592.Nucleo.Caso7.prodpg13T) (M:=A) h z
  exact (merge (sheet z a u (no_gira _) (table592% ProCaso7N13 Particion592.Nucleo.Caso7.okpg13Y0)) (merge (sheet z a u (no_gira _) (table592% ProCaso7N13 Particion592.Nucleo.Caso7.okpg13Y1)) (sheet z a u (no_gira _) (table592% ProCaso7N13 Particion592.Nucleo.Caso7.okpg13Y2))))

private theorem paper14 {A : Mundo} (z : Muerto A) (h : Coinciden pg14M A 14) :
    Tiles A columnas pg14Banco := by
  have a := Lista.menu (table592% ProCaso7N14 Particion592.Nucleo.Caso7.listapg14F) (table592% ProCaso7N14 Particion592.Nucleo.Caso7.reglaspg14G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso7N14 Particion592.Nucleo.Caso7.prodpg14T) (M:=A) h z
  exact (merge (merge (sheet z a u ((table592% ProCaso7N14 Particion592.Nucleo.Caso7.pg14gira) h) (table592% ProCaso7N14 Particion592.Nucleo.Caso7.okpg14Y0)) (merge (sheet z a u ((table592% ProCaso7N14 Particion592.Nucleo.Caso7.pg14gira) h) (table592% ProCaso7N14 Particion592.Nucleo.Caso7.okpg14Y1)) (sheet z a u ((table592% ProCaso7N14 Particion592.Nucleo.Caso7.pg14gira) h) (table592% ProCaso7N14 Particion592.Nucleo.Caso7.okpg14Y2)))) (merge (merge (sheet z a u ((table592% ProCaso7N14 Particion592.Nucleo.Caso7.pg14gira) h) (table592% ProCaso7N14 Particion592.Nucleo.Caso7.okpg14Y3)) (sheet z a u ((table592% ProCaso7N14 Particion592.Nucleo.Caso7.pg14gira) h) (table592% ProCaso7N14 Particion592.Nucleo.Caso7.okpg14Y4))) (merge (sheet z a u ((table592% ProCaso7N14 Particion592.Nucleo.Caso7.pg14gira) h) (table592% ProCaso7N14 Particion592.Nucleo.Caso7.okpg14Y5)) (sheet z a u ((table592% ProCaso7N14 Particion592.Nucleo.Caso7.pg14gira) h) (table592% ProCaso7N14 Particion592.Nucleo.Caso7.okpg14Y6)))))

private theorem paper15 {A : Mundo} (z : Muerto A) (h : Coinciden pg15M A 15) :
    Tiles A columnas pg15Banco := by
  have a := Lista.menu (table592% ProCaso7N15 Particion592.Nucleo.Caso7.listapg15F) (table592% ProCaso7N15 Particion592.Nucleo.Caso7.reglaspg15G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso7N15 Particion592.Nucleo.Caso7.prodpg15T) (M:=A) h z
  exact (merge (merge (sheet z a u ((table592% ProCaso7N15 Particion592.Nucleo.Caso7.pg15gira) h) (table592% ProCaso7N15 Particion592.Nucleo.Caso7.okpg15Y0)) (merge (sheet z a u ((table592% ProCaso7N15 Particion592.Nucleo.Caso7.pg15gira) h) (table592% ProCaso7N15 Particion592.Nucleo.Caso7.okpg15Y1)) (sheet z a u ((table592% ProCaso7N15 Particion592.Nucleo.Caso7.pg15gira) h) (table592% ProCaso7N15 Particion592.Nucleo.Caso7.okpg15Y2)))) (merge (merge (sheet z a u ((table592% ProCaso7N15 Particion592.Nucleo.Caso7.pg15gira) h) (table592% ProCaso7N15 Particion592.Nucleo.Caso7.okpg15Y3)) (sheet z a u ((table592% ProCaso7N15 Particion592.Nucleo.Caso7.pg15gira) h) (table592% ProCaso7N15 Particion592.Nucleo.Caso7.okpg15Y4))) (merge (sheet z a u ((table592% ProCaso7N15 Particion592.Nucleo.Caso7.pg15gira) h) (table592% ProCaso7N15 Particion592.Nucleo.Caso7.okpg15Y5)) (sheet z a u ((table592% ProCaso7N15 Particion592.Nucleo.Caso7.pg15gira) h) (table592% ProCaso7N15 Particion592.Nucleo.Caso7.okpg15Y6)))))

private theorem paper16 {A : Mundo} (z : Muerto A) (h : Coinciden pg16M A 16) :
    Tiles A columnas pg16Banco := by
  have a := Lista.menu (table592% ProCaso7N16 Particion592.Nucleo.Caso7.listapg16F) (table592% ProCaso7N16 Particion592.Nucleo.Caso7.reglaspg16G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso7N16 Particion592.Nucleo.Caso7.prodpg16T) (M:=A) h z
  exact (merge (merge (sheet z a u ((table592% ProCaso7N16 Particion592.Nucleo.Caso7.pg16gira) h) (table592% ProCaso7N16 Particion592.Nucleo.Caso7.okpg16Y0)) (merge (sheet z a u ((table592% ProCaso7N16 Particion592.Nucleo.Caso7.pg16gira) h) (table592% ProCaso7N16 Particion592.Nucleo.Caso7.okpg16Y1)) (sheet z a u ((table592% ProCaso7N16 Particion592.Nucleo.Caso7.pg16gira) h) (table592% ProCaso7N16 Particion592.Nucleo.Caso7.okpg16Y2)))) (merge (sheet z a u ((table592% ProCaso7N16 Particion592.Nucleo.Caso7.pg16gira) h) (table592% ProCaso7N16 Particion592.Nucleo.Caso7.okpg16Y3)) (merge (sheet z a u ((table592% ProCaso7N16 Particion592.Nucleo.Caso7.pg16gira) h) (table592% ProCaso7N16 Particion592.Nucleo.Caso7.okpg16Y4)) (sheet z a u ((table592% ProCaso7N16 Particion592.Nucleo.Caso7.pg16gira) h) (table592% ProCaso7N16 Particion592.Nucleo.Caso7.okpg16Y5)))))

private theorem paper17 {A : Mundo} (z : Muerto A) (h : Coinciden pg17M A 17) :
    Tiles A columnas pg17Banco := by
  have a := Lista.menu (table592% ProCaso7N17 Particion592.Nucleo.Caso7.listapg17F) (table592% ProCaso7N17 Particion592.Nucleo.Caso7.reglaspg17G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso7N17 Particion592.Nucleo.Caso7.prodpg17T) (M:=A) h z
  exact (merge (merge (sheet z a u ((table592% ProCaso7N17 Particion592.Nucleo.Caso7.pg17gira) h) (table592% ProCaso7N17 Particion592.Nucleo.Caso7.okpg17Y0)) (sheet z a u ((table592% ProCaso7N17 Particion592.Nucleo.Caso7.pg17gira) h) (table592% ProCaso7N17 Particion592.Nucleo.Caso7.okpg17Y1))) (merge (sheet z a u ((table592% ProCaso7N17 Particion592.Nucleo.Caso7.pg17gira) h) (table592% ProCaso7N17 Particion592.Nucleo.Caso7.okpg17Y2)) (sheet z a u ((table592% ProCaso7N17 Particion592.Nucleo.Caso7.pg17gira) h) (table592% ProCaso7N17 Particion592.Nucleo.Caso7.okpg17Y3))))

private theorem paper18 {A : Mundo} (z : Muerto A) (h : Coinciden pg18M A 18) :
    Tiles A columnas pg18Banco := by
  have a := Lista.menu (table592% ProCaso7N18 Particion592.Nucleo.Caso7.listapg18F) (table592% ProCaso7N18 Particion592.Nucleo.Caso7.reglaspg18G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso7N18 Particion592.Nucleo.Caso7.prodpg18T) (M:=A) h z
  exact (merge (merge (sheet z a u ((table592% ProCaso7N18 Particion592.Nucleo.Caso7.pg18gira) h) (table592% ProCaso7N18 Particion592.Nucleo.Caso7.okpg18Y0)) (sheet z a u ((table592% ProCaso7N18 Particion592.Nucleo.Caso7.pg18gira) h) (table592% ProCaso7N18 Particion592.Nucleo.Caso7.okpg18Y1))) (merge (sheet z a u ((table592% ProCaso7N18 Particion592.Nucleo.Caso7.pg18gira) h) (table592% ProCaso7N18 Particion592.Nucleo.Caso7.okpg18Y2)) (merge (sheet z a u ((table592% ProCaso7N18 Particion592.Nucleo.Caso7.pg18gira) h) (table592% ProCaso7N18 Particion592.Nucleo.Caso7.okpg18Y3)) (sheet z a u ((table592% ProCaso7N18 Particion592.Nucleo.Caso7.pg18gira) h) (table592% ProCaso7N18 Particion592.Nucleo.Caso7.okpg18Y4)))))

private theorem paper19 {A : Mundo} (z : Muerto A) (h : Coinciden pg19M A 19) :
    Tiles A columnas pg19Banco := by
  have a := Lista.menu (table592% ProCaso7N19 Particion592.Nucleo.Caso7.listapg19F) (table592% ProCaso7N19 Particion592.Nucleo.Caso7.reglaspg19G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso7N19 Particion592.Nucleo.Caso7.prodpg19T) (M:=A) h z
  exact (merge (merge (sheet z a u ((table592% ProCaso7N19 Particion592.Nucleo.Caso7.pg19gira) h) (table592% ProCaso7N19 Particion592.Nucleo.Caso7.okpg19Y0)) (sheet z a u ((table592% ProCaso7N19 Particion592.Nucleo.Caso7.pg19gira) h) (table592% ProCaso7N19 Particion592.Nucleo.Caso7.okpg19Y1))) (merge (sheet z a u ((table592% ProCaso7N19 Particion592.Nucleo.Caso7.pg19gira) h) (table592% ProCaso7N19 Particion592.Nucleo.Caso7.okpg19Y2)) (merge (sheet z a u ((table592% ProCaso7N19 Particion592.Nucleo.Caso7.pg19gira) h) (table592% ProCaso7N19 Particion592.Nucleo.Caso7.okpg19Y3)) (sheet z a u ((table592% ProCaso7N19 Particion592.Nucleo.Caso7.pg19gira) h) (table592% ProCaso7N19 Particion592.Nucleo.Caso7.okpg19Y4)))))

private theorem paper20 {A : Mundo} (z : Muerto A) (h : Coinciden pg20M A 20) :
    Tiles A columnas pg20Banco := by
  have a := Lista.menu (table592% ProCaso7N20 Particion592.Nucleo.Caso7.listapg20F) (table592% ProCaso7N20 Particion592.Nucleo.Caso7.reglaspg20G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso7N20 Particion592.Nucleo.Caso7.prodpg20T) (M:=A) h z
  exact (merge (sheet z a u ((table592% ProCaso7N20 Particion592.Nucleo.Caso7.pg20gira) h) (table592% ProCaso7N20 Particion592.Nucleo.Caso7.okpg20Y0)) (merge (sheet z a u ((table592% ProCaso7N20 Particion592.Nucleo.Caso7.pg20gira) h) (table592% ProCaso7N20 Particion592.Nucleo.Caso7.okpg20Y1)) (sheet z a u ((table592% ProCaso7N20 Particion592.Nucleo.Caso7.pg20gira) h) (table592% ProCaso7N20 Particion592.Nucleo.Caso7.okpg20Y2))))

#trasladar bancoL iniciales localMap "datos/L7.cam" "datos/R7.locales"
#trasladar book condiciones tileMap "datos/P7.cam" "datos/R7.perfiles"

theorem chart : Chart world columnas book :=
  close refutacion tileMap
    (localMap _ (acreditaL (ampliar _ _ _)))
    (merge (merge (merge (paper7 sink ⟨rfl,rfl,rfl,rfl⟩) (merge (paper8 sink ⟨rfl,rfl,rfl,rfl⟩) (paper9 sink ⟨rfl,rfl,rfl,rfl⟩))) (merge (merge (paper10 sink ⟨rfl,rfl,rfl,rfl⟩) (paper11 sink ⟨rfl,rfl,rfl,rfl⟩)) (merge (paper12 sink ⟨rfl,rfl,rfl,rfl⟩) (paper13 sink ⟨rfl,rfl,rfl,rfl⟩)))) (merge (merge (paper14 sink ⟨rfl,rfl,rfl,rfl⟩) (merge (paper15 sink ⟨rfl,rfl,rfl,rfl⟩) (paper16 sink ⟨rfl,rfl,rfl,rfl⟩))) (merge (merge (paper17 sink ⟨rfl,rfl,rfl,rfl⟩) (paper18 sink ⟨rfl,rfl,rfl,rfl⟩)) (merge (paper19 sink ⟨rfl,rfl,rfl,rfl⟩) (paper20 sink ⟨rfl,rfl,rfl,rfl⟩)))))

end Audit592.Tile.Case7
#print axioms Audit592.Tile.Case7.chart
