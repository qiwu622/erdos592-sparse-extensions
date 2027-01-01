import TileCover
import TileEntry
import ResCaso8
import ProCaso8N18
import ProCaso8N19
import ProCaso8N20
import ProCaso8N21
import ProCaso8N22
import ProCaso8N23
import ProCaso8N24
import ProCaso8N25
import ProCaso8N26
import ProCaso8N27
import ProCaso8N28
import ProCaso8N29
import ProCaso8N30

/-! 由 scripts/emit_tile592.py 生成。只读取底层表检查与空子句证明。 -/
open Particion592.Nucleo Particion592.Nucleo.Caso8
namespace Audit592.Tile.Case8
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false
noncomputable def world := completar baseL bancosL [pg18extra,pg19extra,pg20extra,pg21extra,pg22extra,pg23extra,pg24extra,pg25extra,pg26extra,pg27extra,pg28extra,pg29extra,pg30extra]
noncomputable def book : Banco := (Coleccion.rama (Coleccion.rama (Coleccion.rama pg18Banco (Coleccion.rama pg19Banco pg20Banco)) (Coleccion.rama pg21Banco (Coleccion.rama pg22Banco pg23Banco))) (Coleccion.rama (Coleccion.rama pg24Banco (Coleccion.rama pg25Banco pg26Banco)) (Coleccion.rama (Coleccion.rama pg27Banco pg28Banco) (Coleccion.rama pg29Banco pg30Banco))))
private theorem sink : Muerto world := muerto (by decide +kernel)

private theorem paper18 {A : Mundo} (z : Muerto A) (h : Coinciden pg18M A 18) :
    Tiles A columnas pg18Banco := by
  have a := Lista.menu (table592% ProCaso8N18 Particion592.Nucleo.Caso8.listapg18F) (table592% ProCaso8N18 Particion592.Nucleo.Caso8.reglaspg18G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso8N18 Particion592.Nucleo.Caso8.prodpg18T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso8N18 Particion592.Nucleo.Caso8.okpg18Y0)) (merge (sheet z a u (no_gira _) (table592% ProCaso8N18 Particion592.Nucleo.Caso8.okpg18Y1)) (sheet z a u (no_gira _) (table592% ProCaso8N18 Particion592.Nucleo.Caso8.okpg18Y2)))) (merge (merge (sheet z a u (no_gira _) (table592% ProCaso8N18 Particion592.Nucleo.Caso8.okpg18Y3)) (sheet z a u (no_gira _) (table592% ProCaso8N18 Particion592.Nucleo.Caso8.okpg18Y4))) (merge (sheet z a u (no_gira _) (table592% ProCaso8N18 Particion592.Nucleo.Caso8.okpg18Y5)) (sheet z a u (no_gira _) (table592% ProCaso8N18 Particion592.Nucleo.Caso8.okpg18Y6)))))

private theorem paper19 {A : Mundo} (z : Muerto A) (h : Coinciden pg19M A 19) :
    Tiles A columnas pg19Banco := by
  have a := Lista.menu (table592% ProCaso8N19 Particion592.Nucleo.Caso8.listapg19F) (table592% ProCaso8N19 Particion592.Nucleo.Caso8.reglaspg19G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso8N19 Particion592.Nucleo.Caso8.prodpg19T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso8N19 Particion592.Nucleo.Caso8.okpg19Y0)) (merge (sheet z a u (no_gira _) (table592% ProCaso8N19 Particion592.Nucleo.Caso8.okpg19Y1)) (sheet z a u (no_gira _) (table592% ProCaso8N19 Particion592.Nucleo.Caso8.okpg19Y2)))) (merge (sheet z a u (no_gira _) (table592% ProCaso8N19 Particion592.Nucleo.Caso8.okpg19Y3)) (merge (sheet z a u (no_gira _) (table592% ProCaso8N19 Particion592.Nucleo.Caso8.okpg19Y4)) (sheet z a u (no_gira _) (table592% ProCaso8N19 Particion592.Nucleo.Caso8.okpg19Y5)))))

private theorem paper20 {A : Mundo} (z : Muerto A) (h : Coinciden pg20M A 20) :
    Tiles A columnas pg20Banco := by
  have a := Lista.menu (table592% ProCaso8N20 Particion592.Nucleo.Caso8.listapg20F) (table592% ProCaso8N20 Particion592.Nucleo.Caso8.reglaspg20G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso8N20 Particion592.Nucleo.Caso8.prodpg20T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso8N20 Particion592.Nucleo.Caso8.okpg20Y0)) (sheet z a u (no_gira _) (table592% ProCaso8N20 Particion592.Nucleo.Caso8.okpg20Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso8N20 Particion592.Nucleo.Caso8.okpg20Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso8N20 Particion592.Nucleo.Caso8.okpg20Y3)) (sheet z a u (no_gira _) (table592% ProCaso8N20 Particion592.Nucleo.Caso8.okpg20Y4)))))

private theorem paper21 {A : Mundo} (z : Muerto A) (h : Coinciden pg21M A 21) :
    Tiles A columnas pg21Banco := by
  have a := Lista.menu (table592% ProCaso8N21 Particion592.Nucleo.Caso8.listapg21F) (table592% ProCaso8N21 Particion592.Nucleo.Caso8.reglaspg21G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso8N21 Particion592.Nucleo.Caso8.prodpg21T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso8N21 Particion592.Nucleo.Caso8.okpg21Y0)) (sheet z a u (no_gira _) (table592% ProCaso8N21 Particion592.Nucleo.Caso8.okpg21Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso8N21 Particion592.Nucleo.Caso8.okpg21Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso8N21 Particion592.Nucleo.Caso8.okpg21Y3)) (sheet z a u (no_gira _) (table592% ProCaso8N21 Particion592.Nucleo.Caso8.okpg21Y4)))))

private theorem paper22 {A : Mundo} (z : Muerto A) (h : Coinciden pg22M A 22) :
    Tiles A columnas pg22Banco := by
  have a := Lista.menu (table592% ProCaso8N22 Particion592.Nucleo.Caso8.listapg22F) (table592% ProCaso8N22 Particion592.Nucleo.Caso8.reglaspg22G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso8N22 Particion592.Nucleo.Caso8.prodpg22T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso8N22 Particion592.Nucleo.Caso8.okpg22Y0)) (sheet z a u (no_gira _) (table592% ProCaso8N22 Particion592.Nucleo.Caso8.okpg22Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso8N22 Particion592.Nucleo.Caso8.okpg22Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso8N22 Particion592.Nucleo.Caso8.okpg22Y3)) (sheet z a u (no_gira _) (table592% ProCaso8N22 Particion592.Nucleo.Caso8.okpg22Y4)))))

private theorem paper23 {A : Mundo} (z : Muerto A) (h : Coinciden pg23M A 23) :
    Tiles A columnas pg23Banco := by
  have a := Lista.menu (table592% ProCaso8N23 Particion592.Nucleo.Caso8.listapg23F) (table592% ProCaso8N23 Particion592.Nucleo.Caso8.reglaspg23G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso8N23 Particion592.Nucleo.Caso8.prodpg23T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso8N23 Particion592.Nucleo.Caso8.okpg23Y0)) (sheet z a u (no_gira _) (table592% ProCaso8N23 Particion592.Nucleo.Caso8.okpg23Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso8N23 Particion592.Nucleo.Caso8.okpg23Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso8N23 Particion592.Nucleo.Caso8.okpg23Y3)) (sheet z a u (no_gira _) (table592% ProCaso8N23 Particion592.Nucleo.Caso8.okpg23Y4)))))

private theorem paper24 {A : Mundo} (z : Muerto A) (h : Coinciden pg24M A 24) :
    Tiles A columnas pg24Banco := by
  have a := Lista.menu (table592% ProCaso8N24 Particion592.Nucleo.Caso8.listapg24F) (table592% ProCaso8N24 Particion592.Nucleo.Caso8.reglaspg24G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso8N24 Particion592.Nucleo.Caso8.prodpg24T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso8N24 Particion592.Nucleo.Caso8.okpg24Y0)) (sheet z a u (no_gira _) (table592% ProCaso8N24 Particion592.Nucleo.Caso8.okpg24Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso8N24 Particion592.Nucleo.Caso8.okpg24Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso8N24 Particion592.Nucleo.Caso8.okpg24Y3)) (sheet z a u (no_gira _) (table592% ProCaso8N24 Particion592.Nucleo.Caso8.okpg24Y4)))))

private theorem paper25 {A : Mundo} (z : Muerto A) (h : Coinciden pg25M A 25) :
    Tiles A columnas pg25Banco := by
  have a := Lista.menu (table592% ProCaso8N25 Particion592.Nucleo.Caso8.listapg25F) (table592% ProCaso8N25 Particion592.Nucleo.Caso8.reglaspg25G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso8N25 Particion592.Nucleo.Caso8.prodpg25T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso8N25 Particion592.Nucleo.Caso8.okpg25Y0)) (sheet z a u (no_gira _) (table592% ProCaso8N25 Particion592.Nucleo.Caso8.okpg25Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso8N25 Particion592.Nucleo.Caso8.okpg25Y2)) (sheet z a u (no_gira _) (table592% ProCaso8N25 Particion592.Nucleo.Caso8.okpg25Y3))))

private theorem paper26 {A : Mundo} (z : Muerto A) (h : Coinciden pg26M A 26) :
    Tiles A columnas pg26Banco := by
  have a := Lista.menu (table592% ProCaso8N26 Particion592.Nucleo.Caso8.listapg26F) (table592% ProCaso8N26 Particion592.Nucleo.Caso8.reglaspg26G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso8N26 Particion592.Nucleo.Caso8.prodpg26T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso8N26 Particion592.Nucleo.Caso8.okpg26Y0)) (merge (sheet z a u (no_gira _) (table592% ProCaso8N26 Particion592.Nucleo.Caso8.okpg26Y1)) (sheet z a u (no_gira _) (table592% ProCaso8N26 Particion592.Nucleo.Caso8.okpg26Y2)))) (merge (sheet z a u (no_gira _) (table592% ProCaso8N26 Particion592.Nucleo.Caso8.okpg26Y3)) (merge (sheet z a u (no_gira _) (table592% ProCaso8N26 Particion592.Nucleo.Caso8.okpg26Y4)) (sheet z a u (no_gira _) (table592% ProCaso8N26 Particion592.Nucleo.Caso8.okpg26Y5)))))

private theorem paper27 {A : Mundo} (z : Muerto A) (h : Coinciden pg27M A 27) :
    Tiles A columnas pg27Banco := by
  have a := Lista.menu (table592% ProCaso8N27 Particion592.Nucleo.Caso8.listapg27F) (table592% ProCaso8N27 Particion592.Nucleo.Caso8.reglaspg27G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso8N27 Particion592.Nucleo.Caso8.prodpg27T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso8N27 Particion592.Nucleo.Caso8.okpg27Y0)) (sheet z a u (no_gira _) (table592% ProCaso8N27 Particion592.Nucleo.Caso8.okpg27Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso8N27 Particion592.Nucleo.Caso8.okpg27Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso8N27 Particion592.Nucleo.Caso8.okpg27Y3)) (sheet z a u (no_gira _) (table592% ProCaso8N27 Particion592.Nucleo.Caso8.okpg27Y4)))))

private theorem paper28 {A : Mundo} (z : Muerto A) (h : Coinciden pg28M A 28) :
    Tiles A columnas pg28Banco := by
  have a := Lista.menu (table592% ProCaso8N28 Particion592.Nucleo.Caso8.listapg28F) (table592% ProCaso8N28 Particion592.Nucleo.Caso8.reglaspg28G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso8N28 Particion592.Nucleo.Caso8.prodpg28T) (M:=A) h z
  exact (merge (sheet z a u (no_gira _) (table592% ProCaso8N28 Particion592.Nucleo.Caso8.okpg28Y0)) (sheet z a u (no_gira _) (table592% ProCaso8N28 Particion592.Nucleo.Caso8.okpg28Y1)))

private theorem paper29 {A : Mundo} (z : Muerto A) (h : Coinciden pg29M A 29) :
    Tiles A columnas pg29Banco := by
  have a := Lista.menu (table592% ProCaso8N29 Particion592.Nucleo.Caso8.listapg29F) (table592% ProCaso8N29 Particion592.Nucleo.Caso8.reglaspg29G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso8N29 Particion592.Nucleo.Caso8.prodpg29T) (M:=A) h z
  exact (merge (merge (sheet z a u ((table592% ProCaso8N29 Particion592.Nucleo.Caso8.pg29gira) h) (table592% ProCaso8N29 Particion592.Nucleo.Caso8.okpg29Y0)) (sheet z a u ((table592% ProCaso8N29 Particion592.Nucleo.Caso8.pg29gira) h) (table592% ProCaso8N29 Particion592.Nucleo.Caso8.okpg29Y1))) (merge (sheet z a u ((table592% ProCaso8N29 Particion592.Nucleo.Caso8.pg29gira) h) (table592% ProCaso8N29 Particion592.Nucleo.Caso8.okpg29Y2)) (merge (sheet z a u ((table592% ProCaso8N29 Particion592.Nucleo.Caso8.pg29gira) h) (table592% ProCaso8N29 Particion592.Nucleo.Caso8.okpg29Y3)) (sheet z a u ((table592% ProCaso8N29 Particion592.Nucleo.Caso8.pg29gira) h) (table592% ProCaso8N29 Particion592.Nucleo.Caso8.okpg29Y4)))))

private theorem paper30 {A : Mundo} (z : Muerto A) (h : Coinciden pg30M A 30) :
    Tiles A columnas pg30Banco := by
  have a := Lista.menu (table592% ProCaso8N30 Particion592.Nucleo.Caso8.listapg30F) (table592% ProCaso8N30 Particion592.Nucleo.Caso8.reglaspg30G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso8N30 Particion592.Nucleo.Caso8.prodpg30T) (M:=A) h z
  exact (merge (sheet z a u ((table592% ProCaso8N30 Particion592.Nucleo.Caso8.pg30gira) h) (table592% ProCaso8N30 Particion592.Nucleo.Caso8.okpg30Y0)) (sheet z a u ((table592% ProCaso8N30 Particion592.Nucleo.Caso8.pg30gira) h) (table592% ProCaso8N30 Particion592.Nucleo.Caso8.okpg30Y1)))

#trasladar bancoL iniciales localMap "datos/L8.cam" "datos/R8.locales"
#trasladar book condiciones tileMap "datos/P8.cam" "datos/R8.perfiles"

theorem chart : Chart world columnas book :=
  close refutacion tileMap
    (localMap _ (acreditaL (ampliar _ _ _)))
    (merge (merge (merge (paper18 sink ⟨rfl,rfl,rfl,rfl⟩) (merge (paper19 sink ⟨rfl,rfl,rfl,rfl⟩) (paper20 sink ⟨rfl,rfl,rfl,rfl⟩))) (merge (paper21 sink ⟨rfl,rfl,rfl,rfl⟩) (merge (paper22 sink ⟨rfl,rfl,rfl,rfl⟩) (paper23 sink ⟨rfl,rfl,rfl,rfl⟩)))) (merge (merge (paper24 sink ⟨rfl,rfl,rfl,rfl⟩) (merge (paper25 sink ⟨rfl,rfl,rfl,rfl⟩) (paper26 sink ⟨rfl,rfl,rfl,rfl⟩))) (merge (merge (paper27 sink ⟨rfl,rfl,rfl,rfl⟩) (paper28 sink ⟨rfl,rfl,rfl,rfl⟩)) (merge (paper29 sink ⟨rfl,rfl,rfl,rfl⟩) (paper30 sink ⟨rfl,rfl,rfl,rfl⟩)))))

end Audit592.Tile.Case8
#print axioms Audit592.Tile.Case8.chart
