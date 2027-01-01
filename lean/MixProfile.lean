import MixAttach
import CoordOuterTools

/-! 把固定稿本的三个 reader 送入同一段程序。只读角色、原始谓词和两个归纳类型，
不调用稿本中从轮廓提取动作的定理。每份完整接受见证恰给出 numero-2 条指令。 -/
namespace Audit592.Coord.Mix.Phase
open Particion592.Reflejo Inverse Corner Threshold
variable {a b c : Actor} {g : Bool} {P : Perfil} {X Y Z : Diario} {w : Word} {D : Nat}

theorem readers (ab : a≠b) (ac : a≠c) (bc : b≠c) (v : P.valido)
    (t : lector P a b c g .activo X) (l : lector P a b c g .primero Y)
    (k : lector P a b c g .segundo Z)
    (x : Good (notes X)) (y : Good (notes Y)) (r : Good (notes Z)) :
    Done g (notes X) (notes Y) (notes Z) P.numero := by
  induction P generalizing a b c g X Y Z with
  | fin =>
    simp only [lector] at t l k
    subst X Y Z
    exact .last
  | izq p h f ih =>
    rw [Perfil.valido] at v
    simp only [lector,principal,doble,espera] at t l k
    obtain ⟨z,u,rfl,alt,act,hit,other,u'⟩ := t
    obtain ⟨q,s,rfl,pas,s'⟩ := l
    obtain ⟨j,i,rfl,lim,ex,i'⟩ := k
    rw [notes,List.map_append] at x ⊢
    have step : Fase p a b q j g h z := ⟨v.1,act,pas,lim,ex,hit,other⟩
    exact left ab alt step x y r (ih bc ab.symm ac.symm v.2 i' u' s' r
      (Good.suffix (notes z) x) (Good.next y))
  | der p h f ih =>
    rw [Perfil.valido] at v
    simp only [lector,principal,doble,espera] at t l k
    obtain ⟨z,u,rfl,alt,act,hit,other,u'⟩ := t
    obtain ⟨q,s,rfl,pas,s'⟩ := k
    obtain ⟨j,i,rfl,lim,ex,i'⟩ := l
    rw [notes,List.map_append] at x ⊢
    have step : Fase p b a q j g h z := ⟨v.1,act,pas,lim,ex,hit,other⟩
    exact right ab.symm alt step x r y (ih ac ab bc.symm v.2 i' u' s' y
      (Good.suffix (notes z) x) (Good.next r))

theorem Done.program {X : Word} {n : Nat} (ne : X≠[]) (k : Done false X X X n) :
    ∃ m, n=m+2 ∧ Program false X X X m := by
  cases k with
  | exec p => exact ⟨_,rfl,p⟩

theorem toProgram (hw : WordOK w) (v : P.valido) (t : tres P w) :
    ∃ m, P.numero=m+2 ∧ Program false (pad w) (pad w) (pad w) m := by
  obtain ⟨⟨t,⟨_,x⟩,a⟩,⟨l,⟨_,y⟩,b⟩,k,⟨_,r⟩,c⟩ := t
  have ok : Good (pad w) := .inr (prepared hw)
  have step := readers (by decide) (by decide) (by decide) v a b c
    (by rw [notes,x];exact ok) (by rw [notes,y];exact ok) (by rw [notes,r];exact ok)
  simp only [notes,x,y,r] at step
  exact Done.program (X:=pad w) (by simp [pad]) step

theorem realize (hw : WordOK w) (v : P.valido) (n : P.numero ≤ D+3) (t : tres P w) :
    Solo w D := by
  obtain ⟨m,e,s,rfl,_,g⟩ := toProgram hw v t
  exact Mix.play hw (by omega) g

theorem twoWays (hw : WordOK w) (v : P.valido) (n : P.numero ≤ D+3)
    (t : tres P w ∨ tres P w.reverse) : Solo w D := by
  rcases t with t|t
  · exact realize hw v n t
  have h : WordOK w.reverse := by simpa [WordOK] using hw
  simpa using Outer.revSolo (realize h v n t)

end Audit592.Coord.Mix.Phase
#print axioms Audit592.Coord.Mix.Phase.toProgram
#print axioms Audit592.Coord.Mix.Phase.twoWays
