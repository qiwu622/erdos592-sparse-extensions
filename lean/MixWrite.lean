import MixTerminal

/-! 从三条独立成功路径逐步重建同一份轮廓。上限无需精确取成侧带字母。
只要指令上的两个上限均在 1..4 内，就能赋予第三个角色任意合法上限。 -/
namespace Audit592.Coord.Mix.Phase
open Particion592.Reflejo Inverse Threshold Corner
variable {a b c : Actor} {g h : Bool} {X Y Z T : Word} {p q x n : Nat}

def caps (a : Actor) (p q : Nat) : Cota := fun i => if i=a then p else q
theorem capsL : caps a p q a = p := by simp [caps]
theorem capsR (e : a≠b) : caps a p q b = q := by simp [caps,e.symm]

theorem wait_ok (m : test p h x) (k : p ≤ 4) :
    p ≤ x ∧ (h=true → x=4 ∨ x=p) := by
  simp only [test,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    Bool.not_eq_true'] at m
  rcases m with rfl|⟨u,t⟩
  · exact ⟨k,fun _ => Or.inl rfl⟩
  exact ⟨u,fun z => Or.inr (t.resolve_left (by simp [z]))⟩

theorem suffix {d : Block} (s : Segment d X T) (a : Good X) : Good T := by
  obtain ⟨u,rfl⟩ := cut s
  exact Good.suffix u a

theorem write (ab : a≠b) (ac : a≠c) (bc : b≠c) {s : List Rule}
    (k : ∀ j ∈ s, Bounded j) (t : All (compile s g) X Y Z)
    (gx : Good X) (gy : Good Y) (gz : Good Z) : Written a b c g X Y Z s.length := by
  induction s generalizing a b c X Y Z g with
  | nil =>
    simp only [All,compile,Reads] at t
    obtain ⟨⟨_,l⟩,rfl,rfl⟩ := t
    exact finish_written _ _ _ _ gx l
  | cons j s ih =>
    obtain ⟨stop,h,p,q⟩ := j
    obtain ⟨⟨hp,hq⟩,kt⟩ := List.forall_mem_cons.mp k
    let f := caps a p q
    have fp : p=f a := capsL.symm
    have fq : q=f b := (capsR ab).symm
    have good : ∀ i, 1≤f i ∧ f i≤4 := by
      intro i
      unfold f caps
      split
      · exact hp
      exact hq
    cases stop
    · simp only [All,compile,Rule.start,Bool.false_eq_true,↓reduceIte,Reads] at t
      obtain ⟨⟨T,seg,j⟩,⟨y,Y,rfl,_,u,i⟩,z,Z,rfl,_,v,m⟩ := t
      obtain ⟨P,e,l,r,w,o⟩ := ih ac ab bc.symm kt ⟨i,j,m⟩ gy (suffix seg gx) gz.next
      obtain ⟨U,eq,alt,acts,hit,done⟩ := describe seg (a:=a) (b:=b) (p:=f) fp fq
      have ma := (hit : h=true → false=true ∨ alcanza f a U)
      have mb := (done (by rfl)).resolve_left (by simp)
      have rw := wait_ok u hp.2
      have dz := (wait_ok v hq.2).2 rfl
      rw [fp] at rw
      rw [fq] at dz
      refine ⟨.der f h P,by rw [Perfil.numero,e,List.length_cons],⟨good,l⟩,?_,?_,?_⟩
      · exact ⟨U,draw a b T,eq,alt,acts,mb,fun t => (ma t).resolve_left (by simp),w⟩
      · exact ⟨y,draw c a Y,rfl,rw.1,rw.2,r⟩
      exact ⟨z,draw c b Z,rfl,dz,o⟩
    · simp only [All,compile,Rule.start,↓reduceIte,Reads] at t
      obtain ⟨⟨T,seg,j⟩,⟨y,Y,rfl,_,u,i⟩,z,Z,rfl,_,v,m⟩ := t
      obtain ⟨P,e,l,r,w,o⟩ := ih bc ab.symm ac.symm kt ⟨m,j,i⟩ gz (suffix seg gx) gy.next
      obtain ⟨U,eq,alt,acts,hit,done⟩ := describe seg (a:=a) (b:=b) (p:=f) fp fq
      have ma := (hit (by rfl)).resolve_left (by simp)
      have mb := (done : h=true → false=true ∨ alcanza f b U)
      have dy := (wait_ok u hp.2).2 rfl
      have rw := wait_ok v hq.2
      rw [fp] at dy
      rw [fq] at rw
      refine ⟨.izq f h P,by rw [Perfil.numero,e,List.length_cons],⟨good,l⟩,?_,?_,?_⟩
      · exact ⟨U,draw b a T,eq,alt,acts,ma,fun t => (mb t).resolve_left (by simp),w⟩
      · exact ⟨y,draw c a Y,rfl,dy,o⟩
      exact ⟨z,draw c b Z,rfl,rw.1,rw.2,r⟩

theorem toProfile (hw : WordOK X) (k : Program false (pad X) (pad X) (pad X) n) :
    ∃ P : Perfil, P.numero=n+2 ∧ P.valido ∧ tres P X := by
  obtain ⟨s,rfl,m,r⟩ := k
  have g : Good (pad X) := .inr (prepared hw)
  obtain ⟨P,e,v,x,y,z⟩ := write (a:=0) (b:=1) (c:=2) (by decide) (by decide) (by decide) m r g g g
  exact ⟨P,e,v,⟨_,⟨roles _ _ (pad X),erase _ _ (pad X)⟩,x⟩,⟨_,⟨roles _ _ (pad X),erase _ _ (pad X)⟩,y⟩,_,⟨roles _ _ (pad X),erase _ _ (pad X)⟩,z⟩

theorem program_iff (hw : WordOK X) :
    Program false (pad X) (pad X) (pad X) n ↔
      ∃ P : Perfil, P.numero=n+2 ∧ P.valido ∧ tres P X := by
  refine ⟨toProfile hw,?_⟩
  rintro ⟨P,e,v,t⟩
  obtain ⟨m,h,k⟩ := toProgram hw v t
  obtain rfl : m=n := by omega
  exact k

theorem solo_iff (hw : WordOK X) (D : Nat) :
    Solo X D ↔ ∃ P : Perfil, P.valido ∧ P.numero ≤ D+3 ∧ tres P X := by
  refine ⟨?_,fun ⟨_,v,l,t⟩ => realize hw v l t⟩
  intro h
  obtain ⟨m,l,k⟩ := (exact_iff D hw).mp h
  obtain ⟨P,e,v,t⟩ := toProfile hw k
  exact ⟨P,v,by omega,t⟩

end Audit592.Coord.Mix.Phase
#print axioms Audit592.Coord.Mix.Phase.program_iff
#print axioms Audit592.Coord.Mix.Phase.solo_iff
