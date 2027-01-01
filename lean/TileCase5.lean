import TileCover
import TileEntry
import ResCaso5
import ProCaso5N18
import ProCaso5N19
import ProCaso5N20
import ProCaso5N21
import ProCaso5N22
import ProCaso5N23
import ProCaso5N24
import ProCaso5N25
import ProCaso5N26
import ProCaso5N27
import ProCaso5N28
import ProCaso5N29
import ProCaso5N30
import ProCaso5N31
import ProCaso5N32
import ProCaso5N33
import ProCaso5N34
import ProCaso5N35
import ProCaso5N36
import ProCaso5N37
import ProCaso5N38
import ProCaso5N39
import ProCaso5N40
import ProCaso5N41
import ProCaso5N42
import ProCaso5N43
import ProCaso5N44
import ProCaso5N45
import ProCaso5N46

/-! 由 scripts/emit_tile592.py 生成。只读取底层表检查与空子句证明。 -/
open Particion592.Nucleo Particion592.Nucleo.Caso5
namespace Audit592.Tile.Case5
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false
noncomputable def world := completar baseL bancosL [pg18extra,pg19extra,pg20extra,pg21extra,pg22extra,pg23extra,pg24extra,pg25extra,pg26extra,pg27extra,pg28extra,pg29extra,pg30extra,pg31extra,pg32extra,pg33extra,pg34extra,pg35extra,pg36extra,pg37extra,pg38extra,pg39extra,pg40extra,pg41extra,pg42extra,pg43extra,pg44extra,pg45extra,pg46extra]
noncomputable def book : Banco := (Coleccion.rama (Coleccion.rama (Coleccion.rama (Coleccion.rama pg18Banco (Coleccion.rama pg19Banco pg20Banco)) (Coleccion.rama (Coleccion.rama pg21Banco pg22Banco) (Coleccion.rama pg23Banco pg24Banco))) (Coleccion.rama (Coleccion.rama pg25Banco (Coleccion.rama pg26Banco pg27Banco)) (Coleccion.rama (Coleccion.rama pg28Banco pg29Banco) (Coleccion.rama pg30Banco pg31Banco)))) (Coleccion.rama (Coleccion.rama (Coleccion.rama pg32Banco (Coleccion.rama pg33Banco pg34Banco)) (Coleccion.rama (Coleccion.rama pg35Banco pg36Banco) (Coleccion.rama pg37Banco pg38Banco))) (Coleccion.rama (Coleccion.rama (Coleccion.rama pg39Banco pg40Banco) (Coleccion.rama pg41Banco pg42Banco)) (Coleccion.rama (Coleccion.rama pg43Banco pg44Banco) (Coleccion.rama pg45Banco pg46Banco)))))
private theorem sink : Muerto world := muerto (by decide +kernel)

private theorem paper18 {A : Mundo} (z : Muerto A) (h : Coinciden pg18M A 18) :
    Tiles A columnas pg18Banco := by
  have a := Lista.menu (table592% ProCaso5N18 Particion592.Nucleo.Caso5.listapg18F) (table592% ProCaso5N18 Particion592.Nucleo.Caso5.reglaspg18G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso5N18 Particion592.Nucleo.Caso5.prodpg18T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso5N18 Particion592.Nucleo.Caso5.okpg18Y0)) (merge (sheet z a u (no_gira _) (table592% ProCaso5N18 Particion592.Nucleo.Caso5.okpg18Y1)) (sheet z a u (no_gira _) (table592% ProCaso5N18 Particion592.Nucleo.Caso5.okpg18Y2)))) (merge (merge (sheet z a u (no_gira _) (table592% ProCaso5N18 Particion592.Nucleo.Caso5.okpg18Y3)) (sheet z a u (no_gira _) (table592% ProCaso5N18 Particion592.Nucleo.Caso5.okpg18Y4))) (merge (sheet z a u (no_gira _) (table592% ProCaso5N18 Particion592.Nucleo.Caso5.okpg18Y5)) (sheet z a u (no_gira _) (table592% ProCaso5N18 Particion592.Nucleo.Caso5.okpg18Y6)))))

private theorem paper19 {A : Mundo} (z : Muerto A) (h : Coinciden pg19M A 19) :
    Tiles A columnas pg19Banco := by
  have a := Lista.menu (table592% ProCaso5N19 Particion592.Nucleo.Caso5.listapg19F) (table592% ProCaso5N19 Particion592.Nucleo.Caso5.reglaspg19G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso5N19 Particion592.Nucleo.Caso5.prodpg19T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso5N19 Particion592.Nucleo.Caso5.okpg19Y0)) (merge (sheet z a u (no_gira _) (table592% ProCaso5N19 Particion592.Nucleo.Caso5.okpg19Y1)) (sheet z a u (no_gira _) (table592% ProCaso5N19 Particion592.Nucleo.Caso5.okpg19Y2)))) (merge (sheet z a u (no_gira _) (table592% ProCaso5N19 Particion592.Nucleo.Caso5.okpg19Y3)) (merge (sheet z a u (no_gira _) (table592% ProCaso5N19 Particion592.Nucleo.Caso5.okpg19Y4)) (sheet z a u (no_gira _) (table592% ProCaso5N19 Particion592.Nucleo.Caso5.okpg19Y5)))))

private theorem paper20 {A : Mundo} (z : Muerto A) (h : Coinciden pg20M A 20) :
    Tiles A columnas pg20Banco := by
  have a := Lista.menu (table592% ProCaso5N20 Particion592.Nucleo.Caso5.listapg20F) (table592% ProCaso5N20 Particion592.Nucleo.Caso5.reglaspg20G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso5N20 Particion592.Nucleo.Caso5.prodpg20T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso5N20 Particion592.Nucleo.Caso5.okpg20Y0)) (sheet z a u (no_gira _) (table592% ProCaso5N20 Particion592.Nucleo.Caso5.okpg20Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso5N20 Particion592.Nucleo.Caso5.okpg20Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso5N20 Particion592.Nucleo.Caso5.okpg20Y3)) (sheet z a u (no_gira _) (table592% ProCaso5N20 Particion592.Nucleo.Caso5.okpg20Y4)))))

private theorem paper21 {A : Mundo} (z : Muerto A) (h : Coinciden pg21M A 21) :
    Tiles A columnas pg21Banco := by
  have a := Lista.menu (table592% ProCaso5N21 Particion592.Nucleo.Caso5.listapg21F) (table592% ProCaso5N21 Particion592.Nucleo.Caso5.reglaspg21G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso5N21 Particion592.Nucleo.Caso5.prodpg21T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso5N21 Particion592.Nucleo.Caso5.okpg21Y0)) (sheet z a u (no_gira _) (table592% ProCaso5N21 Particion592.Nucleo.Caso5.okpg21Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso5N21 Particion592.Nucleo.Caso5.okpg21Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso5N21 Particion592.Nucleo.Caso5.okpg21Y3)) (sheet z a u (no_gira _) (table592% ProCaso5N21 Particion592.Nucleo.Caso5.okpg21Y4)))))

private theorem paper22 {A : Mundo} (z : Muerto A) (h : Coinciden pg22M A 22) :
    Tiles A columnas pg22Banco := by
  have a := Lista.menu (table592% ProCaso5N22 Particion592.Nucleo.Caso5.listapg22F) (table592% ProCaso5N22 Particion592.Nucleo.Caso5.reglaspg22G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso5N22 Particion592.Nucleo.Caso5.prodpg22T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso5N22 Particion592.Nucleo.Caso5.okpg22Y0)) (sheet z a u (no_gira _) (table592% ProCaso5N22 Particion592.Nucleo.Caso5.okpg22Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso5N22 Particion592.Nucleo.Caso5.okpg22Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso5N22 Particion592.Nucleo.Caso5.okpg22Y3)) (sheet z a u (no_gira _) (table592% ProCaso5N22 Particion592.Nucleo.Caso5.okpg22Y4)))))

private theorem paper23 {A : Mundo} (z : Muerto A) (h : Coinciden pg23M A 23) :
    Tiles A columnas pg23Banco := by
  have a := Lista.menu (table592% ProCaso5N23 Particion592.Nucleo.Caso5.listapg23F) (table592% ProCaso5N23 Particion592.Nucleo.Caso5.reglaspg23G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso5N23 Particion592.Nucleo.Caso5.prodpg23T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso5N23 Particion592.Nucleo.Caso5.okpg23Y0)) (sheet z a u (no_gira _) (table592% ProCaso5N23 Particion592.Nucleo.Caso5.okpg23Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso5N23 Particion592.Nucleo.Caso5.okpg23Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso5N23 Particion592.Nucleo.Caso5.okpg23Y3)) (sheet z a u (no_gira _) (table592% ProCaso5N23 Particion592.Nucleo.Caso5.okpg23Y4)))))

private theorem paper24 {A : Mundo} (z : Muerto A) (h : Coinciden pg24M A 24) :
    Tiles A columnas pg24Banco := by
  have a := Lista.menu (table592% ProCaso5N24 Particion592.Nucleo.Caso5.listapg24F) (table592% ProCaso5N24 Particion592.Nucleo.Caso5.reglaspg24G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso5N24 Particion592.Nucleo.Caso5.prodpg24T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso5N24 Particion592.Nucleo.Caso5.okpg24Y0)) (sheet z a u (no_gira _) (table592% ProCaso5N24 Particion592.Nucleo.Caso5.okpg24Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso5N24 Particion592.Nucleo.Caso5.okpg24Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso5N24 Particion592.Nucleo.Caso5.okpg24Y3)) (sheet z a u (no_gira _) (table592% ProCaso5N24 Particion592.Nucleo.Caso5.okpg24Y4)))))

private theorem paper25 {A : Mundo} (z : Muerto A) (h : Coinciden pg25M A 25) :
    Tiles A columnas pg25Banco := by
  have a := Lista.menu (table592% ProCaso5N25 Particion592.Nucleo.Caso5.listapg25F) (table592% ProCaso5N25 Particion592.Nucleo.Caso5.reglaspg25G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso5N25 Particion592.Nucleo.Caso5.prodpg25T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso5N25 Particion592.Nucleo.Caso5.okpg25Y0)) (sheet z a u (no_gira _) (table592% ProCaso5N25 Particion592.Nucleo.Caso5.okpg25Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso5N25 Particion592.Nucleo.Caso5.okpg25Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso5N25 Particion592.Nucleo.Caso5.okpg25Y3)) (sheet z a u (no_gira _) (table592% ProCaso5N25 Particion592.Nucleo.Caso5.okpg25Y4)))))

private theorem paper26 {A : Mundo} (z : Muerto A) (h : Coinciden pg26M A 26) :
    Tiles A columnas pg26Banco := by
  have a := Lista.menu (table592% ProCaso5N26 Particion592.Nucleo.Caso5.listapg26F) (table592% ProCaso5N26 Particion592.Nucleo.Caso5.reglaspg26G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso5N26 Particion592.Nucleo.Caso5.prodpg26T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso5N26 Particion592.Nucleo.Caso5.okpg26Y0)) (sheet z a u (no_gira _) (table592% ProCaso5N26 Particion592.Nucleo.Caso5.okpg26Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso5N26 Particion592.Nucleo.Caso5.okpg26Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso5N26 Particion592.Nucleo.Caso5.okpg26Y3)) (sheet z a u (no_gira _) (table592% ProCaso5N26 Particion592.Nucleo.Caso5.okpg26Y4)))))

private theorem paper27 {A : Mundo} (z : Muerto A) (h : Coinciden pg27M A 27) :
    Tiles A columnas pg27Banco := by
  have a := Lista.menu (table592% ProCaso5N27 Particion592.Nucleo.Caso5.listapg27F) (table592% ProCaso5N27 Particion592.Nucleo.Caso5.reglaspg27G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso5N27 Particion592.Nucleo.Caso5.prodpg27T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso5N27 Particion592.Nucleo.Caso5.okpg27Y0)) (sheet z a u (no_gira _) (table592% ProCaso5N27 Particion592.Nucleo.Caso5.okpg27Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso5N27 Particion592.Nucleo.Caso5.okpg27Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso5N27 Particion592.Nucleo.Caso5.okpg27Y3)) (sheet z a u (no_gira _) (table592% ProCaso5N27 Particion592.Nucleo.Caso5.okpg27Y4)))))

private theorem paper28 {A : Mundo} (z : Muerto A) (h : Coinciden pg28M A 28) :
    Tiles A columnas pg28Banco := by
  have a := Lista.menu (table592% ProCaso5N28 Particion592.Nucleo.Caso5.listapg28F) (table592% ProCaso5N28 Particion592.Nucleo.Caso5.reglaspg28G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso5N28 Particion592.Nucleo.Caso5.prodpg28T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso5N28 Particion592.Nucleo.Caso5.okpg28Y0)) (sheet z a u (no_gira _) (table592% ProCaso5N28 Particion592.Nucleo.Caso5.okpg28Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso5N28 Particion592.Nucleo.Caso5.okpg28Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso5N28 Particion592.Nucleo.Caso5.okpg28Y3)) (sheet z a u (no_gira _) (table592% ProCaso5N28 Particion592.Nucleo.Caso5.okpg28Y4)))))

private theorem paper29 {A : Mundo} (z : Muerto A) (h : Coinciden pg29M A 29) :
    Tiles A columnas pg29Banco := by
  have a := Lista.menu (table592% ProCaso5N29 Particion592.Nucleo.Caso5.listapg29F) (table592% ProCaso5N29 Particion592.Nucleo.Caso5.reglaspg29G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso5N29 Particion592.Nucleo.Caso5.prodpg29T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso5N29 Particion592.Nucleo.Caso5.okpg29Y0)) (sheet z a u (no_gira _) (table592% ProCaso5N29 Particion592.Nucleo.Caso5.okpg29Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso5N29 Particion592.Nucleo.Caso5.okpg29Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso5N29 Particion592.Nucleo.Caso5.okpg29Y3)) (sheet z a u (no_gira _) (table592% ProCaso5N29 Particion592.Nucleo.Caso5.okpg29Y4)))))

private theorem paper30 {A : Mundo} (z : Muerto A) (h : Coinciden pg30M A 30) :
    Tiles A columnas pg30Banco := by
  have a := Lista.menu (table592% ProCaso5N30 Particion592.Nucleo.Caso5.listapg30F) (table592% ProCaso5N30 Particion592.Nucleo.Caso5.reglaspg30G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso5N30 Particion592.Nucleo.Caso5.prodpg30T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso5N30 Particion592.Nucleo.Caso5.okpg30Y0)) (sheet z a u (no_gira _) (table592% ProCaso5N30 Particion592.Nucleo.Caso5.okpg30Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso5N30 Particion592.Nucleo.Caso5.okpg30Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso5N30 Particion592.Nucleo.Caso5.okpg30Y3)) (sheet z a u (no_gira _) (table592% ProCaso5N30 Particion592.Nucleo.Caso5.okpg30Y4)))))

private theorem paper31 {A : Mundo} (z : Muerto A) (h : Coinciden pg31M A 31) :
    Tiles A columnas pg31Banco := by
  have a := Lista.menu (table592% ProCaso5N31 Particion592.Nucleo.Caso5.listapg31F) (table592% ProCaso5N31 Particion592.Nucleo.Caso5.reglaspg31G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso5N31 Particion592.Nucleo.Caso5.prodpg31T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso5N31 Particion592.Nucleo.Caso5.okpg31Y0)) (sheet z a u (no_gira _) (table592% ProCaso5N31 Particion592.Nucleo.Caso5.okpg31Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso5N31 Particion592.Nucleo.Caso5.okpg31Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso5N31 Particion592.Nucleo.Caso5.okpg31Y3)) (sheet z a u (no_gira _) (table592% ProCaso5N31 Particion592.Nucleo.Caso5.okpg31Y4)))))

private theorem paper32 {A : Mundo} (z : Muerto A) (h : Coinciden pg32M A 32) :
    Tiles A columnas pg32Banco := by
  have a := Lista.menu (table592% ProCaso5N32 Particion592.Nucleo.Caso5.listapg32F) (table592% ProCaso5N32 Particion592.Nucleo.Caso5.reglaspg32G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso5N32 Particion592.Nucleo.Caso5.prodpg32T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso5N32 Particion592.Nucleo.Caso5.okpg32Y0)) (sheet z a u (no_gira _) (table592% ProCaso5N32 Particion592.Nucleo.Caso5.okpg32Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso5N32 Particion592.Nucleo.Caso5.okpg32Y2)) (sheet z a u (no_gira _) (table592% ProCaso5N32 Particion592.Nucleo.Caso5.okpg32Y3))))

private theorem paper33 {A : Mundo} (z : Muerto A) (h : Coinciden pg33M A 33) :
    Tiles A columnas pg33Banco := by
  have a := Lista.menu (table592% ProCaso5N33 Particion592.Nucleo.Caso5.listapg33F) (table592% ProCaso5N33 Particion592.Nucleo.Caso5.reglaspg33G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso5N33 Particion592.Nucleo.Caso5.prodpg33T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso5N33 Particion592.Nucleo.Caso5.okpg33Y0)) (sheet z a u (no_gira _) (table592% ProCaso5N33 Particion592.Nucleo.Caso5.okpg33Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso5N33 Particion592.Nucleo.Caso5.okpg33Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso5N33 Particion592.Nucleo.Caso5.okpg33Y3)) (sheet z a u (no_gira _) (table592% ProCaso5N33 Particion592.Nucleo.Caso5.okpg33Y4)))))

private theorem paper34 {A : Mundo} (z : Muerto A) (h : Coinciden pg34M A 34) :
    Tiles A columnas pg34Banco := by
  have a := Lista.menu (table592% ProCaso5N34 Particion592.Nucleo.Caso5.listapg34F) (table592% ProCaso5N34 Particion592.Nucleo.Caso5.reglaspg34G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso5N34 Particion592.Nucleo.Caso5.prodpg34T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso5N34 Particion592.Nucleo.Caso5.okpg34Y0)) (sheet z a u (no_gira _) (table592% ProCaso5N34 Particion592.Nucleo.Caso5.okpg34Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso5N34 Particion592.Nucleo.Caso5.okpg34Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso5N34 Particion592.Nucleo.Caso5.okpg34Y3)) (sheet z a u (no_gira _) (table592% ProCaso5N34 Particion592.Nucleo.Caso5.okpg34Y4)))))

private theorem paper35 {A : Mundo} (z : Muerto A) (h : Coinciden pg35M A 35) :
    Tiles A columnas pg35Banco := by
  have a := Lista.menu (table592% ProCaso5N35 Particion592.Nucleo.Caso5.listapg35F) (table592% ProCaso5N35 Particion592.Nucleo.Caso5.reglaspg35G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso5N35 Particion592.Nucleo.Caso5.prodpg35T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso5N35 Particion592.Nucleo.Caso5.okpg35Y0)) (sheet z a u (no_gira _) (table592% ProCaso5N35 Particion592.Nucleo.Caso5.okpg35Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso5N35 Particion592.Nucleo.Caso5.okpg35Y2)) (sheet z a u (no_gira _) (table592% ProCaso5N35 Particion592.Nucleo.Caso5.okpg35Y3))))

private theorem paper36 {A : Mundo} (z : Muerto A) (h : Coinciden pg36M A 36) :
    Tiles A columnas pg36Banco := by
  have a := Lista.menu (table592% ProCaso5N36 Particion592.Nucleo.Caso5.listapg36F) (table592% ProCaso5N36 Particion592.Nucleo.Caso5.reglaspg36G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso5N36 Particion592.Nucleo.Caso5.prodpg36T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso5N36 Particion592.Nucleo.Caso5.okpg36Y0)) (sheet z a u (no_gira _) (table592% ProCaso5N36 Particion592.Nucleo.Caso5.okpg36Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso5N36 Particion592.Nucleo.Caso5.okpg36Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso5N36 Particion592.Nucleo.Caso5.okpg36Y3)) (sheet z a u (no_gira _) (table592% ProCaso5N36 Particion592.Nucleo.Caso5.okpg36Y4)))))

private theorem paper37 {A : Mundo} (z : Muerto A) (h : Coinciden pg37M A 37) :
    Tiles A columnas pg37Banco := by
  have a := Lista.menu (table592% ProCaso5N37 Particion592.Nucleo.Caso5.listapg37F) (table592% ProCaso5N37 Particion592.Nucleo.Caso5.reglaspg37G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso5N37 Particion592.Nucleo.Caso5.prodpg37T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso5N37 Particion592.Nucleo.Caso5.okpg37Y0)) (sheet z a u (no_gira _) (table592% ProCaso5N37 Particion592.Nucleo.Caso5.okpg37Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso5N37 Particion592.Nucleo.Caso5.okpg37Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso5N37 Particion592.Nucleo.Caso5.okpg37Y3)) (sheet z a u (no_gira _) (table592% ProCaso5N37 Particion592.Nucleo.Caso5.okpg37Y4)))))

private theorem paper38 {A : Mundo} (z : Muerto A) (h : Coinciden pg38M A 38) :
    Tiles A columnas pg38Banco := by
  have a := Lista.menu (table592% ProCaso5N38 Particion592.Nucleo.Caso5.listapg38F) (table592% ProCaso5N38 Particion592.Nucleo.Caso5.reglaspg38G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso5N38 Particion592.Nucleo.Caso5.prodpg38T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso5N38 Particion592.Nucleo.Caso5.okpg38Y0)) (sheet z a u (no_gira _) (table592% ProCaso5N38 Particion592.Nucleo.Caso5.okpg38Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso5N38 Particion592.Nucleo.Caso5.okpg38Y2)) (sheet z a u (no_gira _) (table592% ProCaso5N38 Particion592.Nucleo.Caso5.okpg38Y3))))

private theorem paper39 {A : Mundo} (z : Muerto A) (h : Coinciden pg39M A 39) :
    Tiles A columnas pg39Banco := by
  have a := Lista.menu (table592% ProCaso5N39 Particion592.Nucleo.Caso5.listapg39F) (table592% ProCaso5N39 Particion592.Nucleo.Caso5.reglaspg39G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso5N39 Particion592.Nucleo.Caso5.prodpg39T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso5N39 Particion592.Nucleo.Caso5.okpg39Y0)) (sheet z a u (no_gira _) (table592% ProCaso5N39 Particion592.Nucleo.Caso5.okpg39Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso5N39 Particion592.Nucleo.Caso5.okpg39Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso5N39 Particion592.Nucleo.Caso5.okpg39Y3)) (sheet z a u (no_gira _) (table592% ProCaso5N39 Particion592.Nucleo.Caso5.okpg39Y4)))))

private theorem paper40 {A : Mundo} (z : Muerto A) (h : Coinciden pg40M A 40) :
    Tiles A columnas pg40Banco := by
  have a := Lista.menu (table592% ProCaso5N40 Particion592.Nucleo.Caso5.listapg40F) (table592% ProCaso5N40 Particion592.Nucleo.Caso5.reglaspg40G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso5N40 Particion592.Nucleo.Caso5.prodpg40T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso5N40 Particion592.Nucleo.Caso5.okpg40Y0)) (sheet z a u (no_gira _) (table592% ProCaso5N40 Particion592.Nucleo.Caso5.okpg40Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso5N40 Particion592.Nucleo.Caso5.okpg40Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso5N40 Particion592.Nucleo.Caso5.okpg40Y3)) (sheet z a u (no_gira _) (table592% ProCaso5N40 Particion592.Nucleo.Caso5.okpg40Y4)))))

private theorem paper41 {A : Mundo} (z : Muerto A) (h : Coinciden pg41M A 41) :
    Tiles A columnas pg41Banco := by
  have a := Lista.menu (table592% ProCaso5N41 Particion592.Nucleo.Caso5.listapg41F) (table592% ProCaso5N41 Particion592.Nucleo.Caso5.reglaspg41G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso5N41 Particion592.Nucleo.Caso5.prodpg41T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso5N41 Particion592.Nucleo.Caso5.okpg41Y0)) (sheet z a u (no_gira _) (table592% ProCaso5N41 Particion592.Nucleo.Caso5.okpg41Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso5N41 Particion592.Nucleo.Caso5.okpg41Y2)) (merge (sheet z a u (no_gira _) (table592% ProCaso5N41 Particion592.Nucleo.Caso5.okpg41Y3)) (sheet z a u (no_gira _) (table592% ProCaso5N41 Particion592.Nucleo.Caso5.okpg41Y4)))))

private theorem paper42 {A : Mundo} (z : Muerto A) (h : Coinciden pg42M A 42) :
    Tiles A columnas pg42Banco := by
  have a := Lista.menu (table592% ProCaso5N42 Particion592.Nucleo.Caso5.listapg42F) (table592% ProCaso5N42 Particion592.Nucleo.Caso5.reglaspg42G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso5N42 Particion592.Nucleo.Caso5.prodpg42T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso5N42 Particion592.Nucleo.Caso5.okpg42Y0)) (sheet z a u (no_gira _) (table592% ProCaso5N42 Particion592.Nucleo.Caso5.okpg42Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso5N42 Particion592.Nucleo.Caso5.okpg42Y2)) (sheet z a u (no_gira _) (table592% ProCaso5N42 Particion592.Nucleo.Caso5.okpg42Y3))))

private theorem paper43 {A : Mundo} (z : Muerto A) (h : Coinciden pg43M A 43) :
    Tiles A columnas pg43Banco := by
  have a := Lista.menu (table592% ProCaso5N43 Particion592.Nucleo.Caso5.listapg43F) (table592% ProCaso5N43 Particion592.Nucleo.Caso5.reglaspg43G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso5N43 Particion592.Nucleo.Caso5.prodpg43T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso5N43 Particion592.Nucleo.Caso5.okpg43Y0)) (sheet z a u (no_gira _) (table592% ProCaso5N43 Particion592.Nucleo.Caso5.okpg43Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso5N43 Particion592.Nucleo.Caso5.okpg43Y2)) (sheet z a u (no_gira _) (table592% ProCaso5N43 Particion592.Nucleo.Caso5.okpg43Y3))))

private theorem paper44 {A : Mundo} (z : Muerto A) (h : Coinciden pg44M A 44) :
    Tiles A columnas pg44Banco := by
  have a := Lista.menu (table592% ProCaso5N44 Particion592.Nucleo.Caso5.listapg44F) (table592% ProCaso5N44 Particion592.Nucleo.Caso5.reglaspg44G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso5N44 Particion592.Nucleo.Caso5.prodpg44T) (M:=A) h z
  exact (merge (merge (sheet z a u (no_gira _) (table592% ProCaso5N44 Particion592.Nucleo.Caso5.okpg44Y0)) (sheet z a u (no_gira _) (table592% ProCaso5N44 Particion592.Nucleo.Caso5.okpg44Y1))) (merge (sheet z a u (no_gira _) (table592% ProCaso5N44 Particion592.Nucleo.Caso5.okpg44Y2)) (sheet z a u (no_gira _) (table592% ProCaso5N44 Particion592.Nucleo.Caso5.okpg44Y3))))

private theorem paper45 {A : Mundo} (z : Muerto A) (h : Coinciden pg45M A 45) :
    Tiles A columnas pg45Banco := by
  have a := Lista.menu (table592% ProCaso5N45 Particion592.Nucleo.Caso5.listapg45F) (table592% ProCaso5N45 Particion592.Nucleo.Caso5.reglaspg45G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso5N45 Particion592.Nucleo.Caso5.prodpg45T) (M:=A) h z
  exact (sheet z a u (no_gira _) (table592% ProCaso5N45 Particion592.Nucleo.Caso5.okpg45Y0))

private theorem paper46 {A : Mundo} (z : Muerto A) (h : Coinciden pg46M A 46) :
    Tiles A columnas pg46Banco := by
  have a := Lista.menu (table592% ProCaso5N46 Particion592.Nucleo.Caso5.listapg46F) (table592% ProCaso5N46 Particion592.Nucleo.Caso5.reglaspg46G) (M:=A) h
  have u := Probada.correcta (table592% ProCaso5N46 Particion592.Nucleo.Caso5.prodpg46T) (M:=A) h z
  exact (merge (sheet z a u ((table592% ProCaso5N46 Particion592.Nucleo.Caso5.pg46gira) h) (table592% ProCaso5N46 Particion592.Nucleo.Caso5.okpg46Y0)) (sheet z a u ((table592% ProCaso5N46 Particion592.Nucleo.Caso5.pg46gira) h) (table592% ProCaso5N46 Particion592.Nucleo.Caso5.okpg46Y1)))

#trasladar bancoL iniciales localMap "datos/L5.cam" "datos/R5.locales"
#trasladar book condiciones tileMap "datos/P5.cam" "datos/R5.perfiles"

theorem chart : Chart world columnas book :=
  close refutacion tileMap
    (localMap _ (acreditaL (ampliar _ _ _)))
    (merge (merge (merge (merge (paper18 sink ⟨rfl,rfl,rfl,rfl⟩) (merge (paper19 sink ⟨rfl,rfl,rfl,rfl⟩) (paper20 sink ⟨rfl,rfl,rfl,rfl⟩))) (merge (merge (paper21 sink ⟨rfl,rfl,rfl,rfl⟩) (paper22 sink ⟨rfl,rfl,rfl,rfl⟩)) (merge (paper23 sink ⟨rfl,rfl,rfl,rfl⟩) (paper24 sink ⟨rfl,rfl,rfl,rfl⟩)))) (merge (merge (paper25 sink ⟨rfl,rfl,rfl,rfl⟩) (merge (paper26 sink ⟨rfl,rfl,rfl,rfl⟩) (paper27 sink ⟨rfl,rfl,rfl,rfl⟩))) (merge (merge (paper28 sink ⟨rfl,rfl,rfl,rfl⟩) (paper29 sink ⟨rfl,rfl,rfl,rfl⟩)) (merge (paper30 sink ⟨rfl,rfl,rfl,rfl⟩) (paper31 sink ⟨rfl,rfl,rfl,rfl⟩))))) (merge (merge (merge (paper32 sink ⟨rfl,rfl,rfl,rfl⟩) (merge (paper33 sink ⟨rfl,rfl,rfl,rfl⟩) (paper34 sink ⟨rfl,rfl,rfl,rfl⟩))) (merge (merge (paper35 sink ⟨rfl,rfl,rfl,rfl⟩) (paper36 sink ⟨rfl,rfl,rfl,rfl⟩)) (merge (paper37 sink ⟨rfl,rfl,rfl,rfl⟩) (paper38 sink ⟨rfl,rfl,rfl,rfl⟩)))) (merge (merge (merge (paper39 sink ⟨rfl,rfl,rfl,rfl⟩) (paper40 sink ⟨rfl,rfl,rfl,rfl⟩)) (merge (paper41 sink ⟨rfl,rfl,rfl,rfl⟩) (paper42 sink ⟨rfl,rfl,rfl,rfl⟩))) (merge (merge (paper43 sink ⟨rfl,rfl,rfl,rfl⟩) (paper44 sink ⟨rfl,rfl,rfl,rfl⟩)) (merge (paper45 sink ⟨rfl,rfl,rfl,rfl⟩) (paper46 sink ⟨rfl,rfl,rfl,rfl⟩))))))

end Audit592.Tile.Case5
#print axioms Audit592.Tile.Case5.chart
