import CargarProdK

/-!
每个矩形由一个子句的假集刻画。先固定方向和轮廓，再对整个矩形上的
任意输入证明三份读带。原始表只用到菜单、乘积、镜像和逐行布尔检查。
-/
namespace Audit592.Tile
open Particion592 Particion592.Nucleo Particion592.Reflejo
open Particion592.Verificador (junta junta_gira)

def orient (flip : Bool) (w : List Nat) := if flip then w.reverse else w

def Rectangle (A : Mundo) (R : Cabecera) (c : Nat) : Prop :=
  ∃ (flip : Bool) (P : Perfil), P.valido ∧ P.numero ≤ 18 ∧
    ∀ U, Admite A R U → ¬disyuncion (valores A R U) c →
      tres P (orient flip (concatenar R U))

def Tiles (A : Mundo) (R : Cabecera) (B : Banco) : Prop :=
  ∀ i, Rectangle A R (B.en i)

def Chart (A : Mundo) (R : Cabecera) (B : Banco) : Prop :=
  Tiles A R B ∧ ∀ U, Admite A R U → ∃ i, ¬disyuncion (valores A R U) (B.en i)

variable {A : Mundo} {R : Cabecera} {d : Menu} {o : Origenes} {E : Espejos}
  {t : Testigo} {l : List Nat} {s : Verificador.Partes} {B C D : Banco}

/-- 直接使用三个菜单项，而不经已有的单词协调结论。 -/
theorem scan (z : Muerto A) (u : d.bien A) (v : Sirven A o)
    (g : t.arranque.casa d) (b : t.chequear d o l) (a : Autorizadas A l s) :
    tres (programa t.arranque.horario 0 1 2) (junta s) := by
  obtain ⟨T,h,q⟩ := u
  simp only [Inicio.casa,Bool.and_eq_true,decide_eq_true_eq] at g
  obtain ⟨⟨⟨⟨_,ok⟩,e⟩,f⟩,k⟩ := g
  have x := encaja_bien q e
  have y := encaja_bien q f
  have w := encaja_bien q k
  obtain ⟨bb,bz⟩ := Bool.and_eq_true_iff.mp b
  obtain ⟨bx,by'⟩ := Bool.and_eq_true_iff.mp bb
  have sx := consultar v bx _ a
  have sy := consultar v by' _ a
  have sz := consultar v bz _ a
  rw [(q _ x.cota).2] at sx
  rw [(q _ y.cota).2] at sy
  rw [(q _ w.cota).2] at sz
  exact ⟨proyeccion (p:=.activo) z h ok ⟨_,x,rfl⟩ (fun _ => rfl) a.bien sx,
    proyeccion (p:=.primero) z h ok ⟨_,y,rfl⟩ (fun _ => rfl) a.bien sy,
    proyeccion (p:=.segundo) z h ok ⟨_,w,rfl⟩ (fun _ => rfl) a.bien sz⟩

theorem tile (z : Muerto A) (u : d.bien A) (v : Sirven A o) (f : E.fiel A)
    (e : Testigo.ver R d o E t) : Rectangle A R (mascara (declaraciones t.opt)) := by
  obtain ⟨g,k⟩ := Bool.and_eq_true_iff.mp e
  obtain ⟨l,q⟩ := Bool.and_eq_true_iff.mp g
  obtain ⟨len,p⟩ := Bool.and_eq_true_iff.mp l
  have n := eq_of_beq len
  have r := q
  simp only [Inicio.casa,Bool.and_eq_true,decide_eq_true_eq] at r
  refine ⟨!t.giros.isEmpty, programa t.arranque.horario 0 1 2,
    bien r.1.1.1.2 0 1 2, ?_, ?_⟩
  · rw [ordenes]
    have := r.1.1.1.1
    omega
  intro U adm no
  have b := elecciones adm (by omega) (show propios R 0 t.opt from p) (fun i hi =>
    (Bool.not_eq_true _).mp (fun h => no ⟨i,en_mascara hi,h⟩))
  rw [n,← List.range_eq_range'] at b
  dsimp only at k
  split at k
  next hg =>
    rw [hg]
    exact scan z u v q k b
  next hg =>
    obtain ⟨r,h⟩ := Bool.and_eq_true_iff.mp k
    have j := scan z u v q h (Autorizadas.giro f r b)
    rw [junta_gira] at j
    rw [(Bool.not_eq_true _).mp hg]
    exact j

theorem sheet {ts : Coleccion Testigo} (z : Muerto A) (u : d.bien A)
    (v : Sirven A o) (f : E.fiel A) (e : ts.todas (Testigo.ver R d o E)) :
    Tiles A R (bancoP ts) := by
  intro i
  rw [bancoP,Coleccion.en_map]
  exact tile z u v f (Coleccion.de_todas e i)

theorem merge (p : Tiles A R B) (q : Tiles A R C) : Tiles A R (.rama B C) := by
  intro i
  rw [Coleccion.en]
  split
  · exact q _
  exact p _

/-- 列子句与矩形选择完全分开。归结只在任意真值赋值上使用一次。 -/
theorem chooseMask {v : Verdad} (r : Sigue (.rama C D) 0) (p : Incluye B D)
    (h : ∀ j, disyuncion v (C.en j)) : ∃ i, ¬disyuncion v (B.en i) := by
  apply Classical.byContradiction
  intro no
  let H : Hipotesis := fun f => f = v
  have hc : Acredita H C := by
    intro j w e
    rw [show w = v from e]
    exact h j
  have hb : Acredita H B := by
    intro i w e
    rw [show w = v from e]
    exact Classical.byContradiction fun x => no ⟨i,x⟩
  obtain ⟨i,bit,_⟩ := r H (acreditar hc (p H hb)) v rfl
  simp at bit

theorem close (r : Sigue (.rama C D) 0) (q : Incluye B D)
    (s : Acredita (Marco A R (fun _ => True)) C) (m : Tiles A R B) : Chart A R B := by
  refine ⟨m,?_⟩
  intro U a
  exact chooseMask r q fun j => s j _ ⟨U,a,trivial,rfl⟩

end Audit592.Tile
#print axioms Audit592.Tile.tile
#print axioms Audit592.Tile.close
