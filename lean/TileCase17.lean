import TileCover
import TileEntry
import ResCaso17
import ProCaso17N101
import ProCaso17N102
import ProCaso17N103
import ProCaso17N104

/-! 由 scripts/emit_tile592.py 生成。只读取底层表检查与空子句证明。 -/
open Particion592.Nucleo Particion592.Nucleo.Caso17
namespace Audit592.Tile.Case17
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false
noncomputable def world := completar baseL bancosL [pg101extra,pg102extra,pg103extra,pg104extra]
noncomputable def book : Banco := (Coleccion.rama (Coleccion.rama pg101Banco pg102Banco) (Coleccion.rama pg103Banco pg104Banco))
private theorem sink : Muerto world := muerto (by decide +kernel)

private theorem paper101 {A : Mundo} (z : Muerto A) (h : Coinciden pg101M A 101) :
    Tiles A columnas pg101Banco := by
  have a := Lista.menu (table592% ProCaso17N101 Particion592.Nucleo.Caso17.listapg101F) (table592% ProCaso17N101 Particion592.Nucleo.Caso17.reglaspg101G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso17N101 Particion592.Nucleo.Caso17.prodpg101T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso17N101 Particion592.Nucleo.Caso17.okpg101Y0)) (sheet z a u (no_gira _) (table592% ProCaso17N101 Particion592.Nucleo.Caso17.okpg101Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso17N101 Particion592.Nucleo.Caso17.okpg101Y2)) (sheet z a u (no_gira _) (table592% ProCaso17N101 Particion592.Nucleo.Caso17.okpg101Y3))))

private theorem paper102 {A : Mundo} (z : Muerto A) (h : Coinciden pg102M A 102) :
    Tiles A columnas pg102Banco := by
  have a := Lista.menu (table592% ProCaso17N102 Particion592.Nucleo.Caso17.listapg102F) (table592% ProCaso17N102 Particion592.Nucleo.Caso17.reglaspg102G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso17N102 Particion592.Nucleo.Caso17.prodpg102T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso17N102 Particion592.Nucleo.Caso17.okpg102Y0)) (sheet z a u (no_gira _) (table592% ProCaso17N102 Particion592.Nucleo.Caso17.okpg102Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso17N102 Particion592.Nucleo.Caso17.okpg102Y2)) (sheet z a u (no_gira _) (table592% ProCaso17N102 Particion592.Nucleo.Caso17.okpg102Y3))))

private theorem paper103 {A : Mundo} (z : Muerto A) (h : Coinciden pg103M A 103) :
    Tiles A columnas pg103Banco := by
  have a := Lista.menu (table592% ProCaso17N103 Particion592.Nucleo.Caso17.listapg103F) (table592% ProCaso17N103 Particion592.Nucleo.Caso17.reglaspg103G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso17N103 Particion592.Nucleo.Caso17.prodpg103T) (M:=A) h z
  exact (merge (sheet z a u (no_gira _) (table592% ProCaso17N103 Particion592.Nucleo.Caso17.okpg103Y0)) (merge (sheet z a u (no_gira _) (table592% ProCaso17N103 Particion592.Nucleo.Caso17.okpg103Y1)) (sheet z a u (no_gira _) (table592% ProCaso17N103 Particion592.Nucleo.Caso17.okpg103Y2))))

private theorem paper104 {A : Mundo} (z : Muerto A) (h : Coinciden pg104M A 104) :
    Tiles A columnas pg104Banco := by
  have a := Lista.menu (table592% ProCaso17N104 Particion592.Nucleo.Caso17.listapg104F) (table592% ProCaso17N104 Particion592.Nucleo.Caso17.reglaspg104G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso17N104 Particion592.Nucleo.Caso17.prodpg104T) (M:=A) h z
  exact (merge (sheet z a u (no_gira _) (table592% ProCaso17N104 Particion592.Nucleo.Caso17.okpg104Y0)) (merge (sheet z a u (no_gira _) (table592% ProCaso17N104 Particion592.Nucleo.Caso17.okpg104Y1)) (sheet z a u (no_gira _) (table592% ProCaso17N104 Particion592.Nucleo.Caso17.okpg104Y2))))

#trasladar bancoL iniciales localMap "datos/L17.cam" "datos/R17.locales"
#trasladar book condiciones tileMap "datos/P17.cam" "datos/R17.perfiles"

theorem chart : Chart world columnas book :=
  close refutacion tileMap
    (localMap _ (acreditaL (ampliar _ _ _)))
    (merge (merge (paper101 sink ⟨rfl,rfl,rfl,rfl⟩) (paper102 sink ⟨rfl,rfl,rfl,rfl⟩)) (merge (paper103 sink ⟨rfl,rfl,rfl,rfl⟩) (paper104 sink ⟨rfl,rfl,rfl,rfl⟩)))

end Audit592.Tile.Case17
#print axioms Audit592.Tile.Case17.chart
