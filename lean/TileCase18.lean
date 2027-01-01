import TileCover
import TileEntry
import ResCaso18
import ProCaso18N22
import ProCaso18N23
import ProCaso18N24
import ProCaso18N25

/-! 由 scripts/emit_tile592.py 生成。只读取底层表检查与空子句证明。 -/
open Particion592.Nucleo Particion592.Nucleo.Caso18
namespace Audit592.Tile.Case18
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false
noncomputable def world := completar baseL bancosL [pg22extra,pg23extra,pg24extra,pg25extra]
noncomputable def book : Banco := (Coleccion.rama (Coleccion.rama pg22Banco pg23Banco) (Coleccion.rama pg24Banco pg25Banco))
private theorem sink : Muerto world := muerto (by decide +kernel)

private theorem paper22 {A : Mundo} (z : Muerto A) (h : Coinciden pg22M A 22) :
    Tiles A columnas pg22Banco := by
  have a := Lista.menu (table592% ProCaso18N22 Particion592.Nucleo.Caso18.listapg22F) (table592% ProCaso18N22 Particion592.Nucleo.Caso18.reglaspg22G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso18N22 Particion592.Nucleo.Caso18.prodpg22T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso18N22 Particion592.Nucleo.Caso18.okpg22Y0)) (sheet z a u (no_gira _) (table592% ProCaso18N22 Particion592.Nucleo.Caso18.okpg22Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso18N22 Particion592.Nucleo.Caso18.okpg22Y2)) (sheet z a u (no_gira _) (table592% ProCaso18N22 Particion592.Nucleo.Caso18.okpg22Y3))))

private theorem paper23 {A : Mundo} (z : Muerto A) (h : Coinciden pg23M A 23) :
    Tiles A columnas pg23Banco := by
  have a := Lista.menu (table592% ProCaso18N23 Particion592.Nucleo.Caso18.listapg23F) (table592% ProCaso18N23 Particion592.Nucleo.Caso18.reglaspg23G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso18N23 Particion592.Nucleo.Caso18.prodpg23T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso18N23 Particion592.Nucleo.Caso18.okpg23Y0)) (sheet z a u (no_gira _) (table592% ProCaso18N23 Particion592.Nucleo.Caso18.okpg23Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso18N23 Particion592.Nucleo.Caso18.okpg23Y2)) (sheet z a u (no_gira _) (table592% ProCaso18N23 Particion592.Nucleo.Caso18.okpg23Y3))))

private theorem paper24 {A : Mundo} (z : Muerto A) (h : Coinciden pg24M A 24) :
    Tiles A columnas pg24Banco := by
  have a := Lista.menu (table592% ProCaso18N24 Particion592.Nucleo.Caso18.listapg24F) (table592% ProCaso18N24 Particion592.Nucleo.Caso18.reglaspg24G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso18N24 Particion592.Nucleo.Caso18.prodpg24T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso18N24 Particion592.Nucleo.Caso18.okpg24Y0)) (sheet z a u (no_gira _) (table592% ProCaso18N24 Particion592.Nucleo.Caso18.okpg24Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso18N24 Particion592.Nucleo.Caso18.okpg24Y2)) (sheet z a u (no_gira _) (table592% ProCaso18N24 Particion592.Nucleo.Caso18.okpg24Y3))))

private theorem paper25 {A : Mundo} (z : Muerto A) (h : Coinciden pg25M A 25) :
    Tiles A columnas pg25Banco := by
  have a := Lista.menu (table592% ProCaso18N25 Particion592.Nucleo.Caso18.listapg25F) (table592% ProCaso18N25 Particion592.Nucleo.Caso18.reglaspg25G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso18N25 Particion592.Nucleo.Caso18.prodpg25T) (M:=A) h z
  exact (sheet z a u (no_gira _) (table592% ProCaso18N25 Particion592.Nucleo.Caso18.okpg25Y0))

#trasladar bancoL iniciales localMap "datos/L18.cam" "datos/R18.locales"
#trasladar book condiciones tileMap "datos/P18.cam" "datos/R18.perfiles"

theorem chart : Chart world columnas book :=
  close refutacion tileMap
    (localMap _ (acreditaL (ampliar _ _ _)))
    (merge (merge (paper22 sink ⟨rfl,rfl,rfl,rfl⟩) (paper23 sink ⟨rfl,rfl,rfl,rfl⟩)) (merge (paper24 sink ⟨rfl,rfl,rfl,rfl⟩) (paper25 sink ⟨rfl,rfl,rfl,rfl⟩)))

end Audit592.Tile.Case18
#print axioms Audit592.Tile.Case18.chart
