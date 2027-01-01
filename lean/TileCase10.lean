import TileCover
import TileEntry
import ResCaso10
import ProCaso10N15
import ProCaso10N16
import ProCaso10N17
import ProCaso10N18
import ProCaso10N19
import ProCaso10N20

/-! 由 scripts/emit_tile592.py 生成。只读取底层表检查与空子句证明。 -/
open Particion592.Nucleo Particion592.Nucleo.Caso10
namespace Audit592.Tile.Case10
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false
noncomputable def world := completar baseL bancosL [pg15extra,pg16extra,pg17extra,pg18extra,pg19extra,pg20extra]
noncomputable def book : Banco := (Coleccion.rama (Coleccion.rama pg15Banco (Coleccion.rama pg16Banco pg17Banco)) (Coleccion.rama pg18Banco (Coleccion.rama pg19Banco pg20Banco)))
private theorem sink : Muerto world := muerto (by decide +kernel)

private theorem paper15 {A : Mundo} (z : Muerto A) (h : Coinciden pg15M A 15) :
    Tiles A columnas pg15Banco := by
  have a := Lista.menu (table592% ProCaso10N15 Particion592.Nucleo.Caso10.listapg15F) (table592% ProCaso10N15 Particion592.Nucleo.Caso10.reglaspg15G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso10N15 Particion592.Nucleo.Caso10.prodpg15T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso10N15 Particion592.Nucleo.Caso10.okpg15Y0)) (merge (sheet z a u (no_gira _) (table592% ProCaso10N15 Particion592.Nucleo.Caso10.okpg15Y1)) (sheet z a u (no_gira _) (table592% ProCaso10N15 Particion592.Nucleo.Caso10.okpg15Y2)))) (merge (merge (sheet z a u (no_gira _) (table592% ProCaso10N15 Particion592.Nucleo.Caso10.okpg15Y3)) (sheet z a u (no_gira _) (table592% ProCaso10N15 Particion592.Nucleo.Caso10.okpg15Y4))) (merge (sheet z a u (no_gira _) (table592% ProCaso10N15 Particion592.Nucleo.Caso10.okpg15Y5)) (sheet z a u (no_gira _) (table592% ProCaso10N15 Particion592.Nucleo.Caso10.okpg15Y6)))))

private theorem paper16 {A : Mundo} (z : Muerto A) (h : Coinciden pg16M A 16) :
    Tiles A columnas pg16Banco := by
  have a := Lista.menu (table592% ProCaso10N16 Particion592.Nucleo.Caso10.listapg16F) (table592% ProCaso10N16 Particion592.Nucleo.Caso10.reglaspg16G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso10N16 Particion592.Nucleo.Caso10.prodpg16T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso10N16 Particion592.Nucleo.Caso10.okpg16Y0)) (merge (sheet z a u (no_gira _) (table592% ProCaso10N16 Particion592.Nucleo.Caso10.okpg16Y1)) (sheet z a u (no_gira _) (table592% ProCaso10N16 Particion592.Nucleo.Caso10.okpg16Y2)))) (merge (sheet z a u (no_gira _) (table592% ProCaso10N16 Particion592.Nucleo.Caso10.okpg16Y3)) (merge (sheet z a u (no_gira _) (table592% ProCaso10N16 Particion592.Nucleo.Caso10.okpg16Y4)) (sheet z a u (no_gira _) (table592% ProCaso10N16 Particion592.Nucleo.Caso10.okpg16Y5)))))

private theorem paper17 {A : Mundo} (z : Muerto A) (h : Coinciden pg17M A 17) :
    Tiles A columnas pg17Banco := by
  have a := Lista.menu (table592% ProCaso10N17 Particion592.Nucleo.Caso10.listapg17F) (table592% ProCaso10N17 Particion592.Nucleo.Caso10.reglaspg17G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso10N17 Particion592.Nucleo.Caso10.prodpg17T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso10N17 Particion592.Nucleo.Caso10.okpg17Y0)) (sheet z a u (no_gira _) (table592% ProCaso10N17 Particion592.Nucleo.Caso10.okpg17Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso10N17 Particion592.Nucleo.Caso10.okpg17Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso10N17 Particion592.Nucleo.Caso10.okpg17Y3)) (sheet z a u (no_gira _) (table592% ProCaso10N17 Particion592.Nucleo.Caso10.okpg17Y4)))))

private theorem paper18 {A : Mundo} (z : Muerto A) (h : Coinciden pg18M A 18) :
    Tiles A columnas pg18Banco := by
  have a := Lista.menu (table592% ProCaso10N18 Particion592.Nucleo.Caso10.listapg18F) (table592% ProCaso10N18 Particion592.Nucleo.Caso10.reglaspg18G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso10N18 Particion592.Nucleo.Caso10.prodpg18T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso10N18 Particion592.Nucleo.Caso10.okpg18Y0)) (sheet z a u (no_gira _) (table592% ProCaso10N18 Particion592.Nucleo.Caso10.okpg18Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso10N18 Particion592.Nucleo.Caso10.okpg18Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso10N18 Particion592.Nucleo.Caso10.okpg18Y3)) (sheet z a u (no_gira _) (table592% ProCaso10N18 Particion592.Nucleo.Caso10.okpg18Y4)))))

private theorem paper19 {A : Mundo} (z : Muerto A) (h : Coinciden pg19M A 19) :
    Tiles A columnas pg19Banco := by
  have a := Lista.menu (table592% ProCaso10N19 Particion592.Nucleo.Caso10.listapg19F) (table592% ProCaso10N19 Particion592.Nucleo.Caso10.reglaspg19G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso10N19 Particion592.Nucleo.Caso10.prodpg19T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso10N19 Particion592.Nucleo.Caso10.okpg19Y0)) (sheet z a u (no_gira _) (table592% ProCaso10N19 Particion592.Nucleo.Caso10.okpg19Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso10N19 Particion592.Nucleo.Caso10.okpg19Y2)) (sheet z a u (no_gira _) (table592% ProCaso10N19 Particion592.Nucleo.Caso10.okpg19Y3))))

private theorem paper20 {A : Mundo} (z : Muerto A) (h : Coinciden pg20M A 20) :
    Tiles A columnas pg20Banco := by
  have a := Lista.menu (table592% ProCaso10N20 Particion592.Nucleo.Caso10.listapg20F) (table592% ProCaso10N20 Particion592.Nucleo.Caso10.reglaspg20G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso10N20 Particion592.Nucleo.Caso10.prodpg20T) (M:=A) h z
  exact (sheet z a u ((table592% ProCaso10N20 Particion592.Nucleo.Caso10.pg20gira) h) (table592% ProCaso10N20 Particion592.Nucleo.Caso10.okpg20Y0))

#trasladar bancoL iniciales localMap "datos/L10.cam" "datos/R10.locales"
#trasladar book condiciones tileMap "datos/P10.cam" "datos/R10.perfiles"

theorem chart : Chart world columnas book :=
  close refutacion tileMap
    (localMap _ (acreditaL (ampliar _ _ _)))
    (merge (merge (paper15 sink ⟨rfl,rfl,rfl,rfl⟩) (merge (paper16 sink ⟨rfl,rfl,rfl,rfl⟩) (paper17 sink ⟨rfl,rfl,rfl,rfl⟩))) (merge (paper18 sink ⟨rfl,rfl,rfl,rfl⟩) (merge (paper19 sink ⟨rfl,rfl,rfl,rfl⟩) (paper20 sink ⟨rfl,rfl,rfl,rfl⟩))))

end Audit592.Tile.Case10
#print axioms Audit592.Tile.Case10.chart
