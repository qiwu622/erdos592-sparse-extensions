import MixDraw

/-! 指令耗尽时，主带用除最后一个自由位外的所有字母构成一段。
奇偶性确定最后的角色。最后一个自由位与两条侧带正好组成 fin。 -/
namespace Audit592.Coord.Mix.Phase
open Particion592.Reflejo Inverse
variable {a b c : Actor} {g : Bool} {X Y Z : Word} {n : Nat}

def Written (a b c : Actor) (g : Bool) (X Y Z : Word) (n : Nat) :=
  ∃ P : Perfil, P.numero = n+2 ∧ P.valido ∧
    lector P a b c g .activo (draw a b X) ∧
    lector P a b c g .primero (draw a c Y) ∧
    lector P a b c g .segundo (draw b c Z)

def high : Cota := fun _ => 4

theorem last_pair (a b : Actor) (g : Bool) (ne : X ≠ []) (r : Range X) :
    ∃ d o z, ((a=d ∧ b=o) ∨ (a=o ∧ b=d)) ∧
      draw a b (X++[4]) = z ++ [(o,4)] ∧ Hasta d o a b z ∧ Activas high g z := by
  induction X generalizing a b g with
  | nil => contradiction
  | cons x X ih =>
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp r
    by_cases e : X=[]
    · subst X
      exact ⟨a,b,[(a,x)],.inl ⟨rfl,rfl⟩,rfl,.solo x,
        .paso u.1 u.2 (.inr (.inl u.2)) .nada⟩
    obtain ⟨d,o,z,alt,eq,k,f⟩ := ih b a false e v
    refine ⟨d,o,(a,x)::z,alt.elim (fun t => .inr t.symm) (fun t => .inl t.symm),
      ?_,.mas x k,.paso u.1 u.2 (.inr (.inl u.2)) f⟩
    rw [List.cons_append,draw,eq];rfl

theorem finish_written (a b c : Actor) (g : Bool)
    (r : Good X) (l : 2 ≤ X.length) : Written a b c g X [4] [4] 0 := by
  have hx := r.resolve_left (by intro e; simp [e] at l)
  obtain ⟨t,rfl⟩ := List.getLast?_eq_some_iff.mp hx.last
  have ne : t≠[] := by intro e; simp [e] at l
  have range : Range t := fun x m => hx.range x (List.mem_append_left _ m)
  obtain ⟨d,o,z,k,h,alt,f⟩ := last_pair a b g ne range
  rcases k with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨.izq high false .fin,rfl,⟨fun _ => ⟨(by decide : 1≤4),Nat.le_refl 4⟩,trivial⟩,?_,?_,?_⟩
    · exact ⟨z,[(b,4)],h,alt,f,Or.inl rfl,by simp,rfl⟩
    · exact ⟨4,[],rfl,Or.inl rfl,rfl⟩
    exact ⟨4,[],rfl,Nat.le_refl 4,by simp,rfl⟩
  · refine ⟨.der high false .fin,rfl,⟨fun _ => ⟨(by decide : 1≤4),Nat.le_refl 4⟩,trivial⟩,?_,?_,?_⟩
    · exact ⟨z,[(a,4)],h,alt,f,Or.inl rfl,by simp,rfl⟩
    · exact ⟨4,[],rfl,Nat.le_refl 4,by simp,rfl⟩
    exact ⟨4,[],rfl,Or.inl rfl,rfl⟩

end Audit592.Coord.Mix.Phase
#print axioms Audit592.Coord.Mix.Phase.finish_written
