import CoordNear

/-! 在内部标出的区间两端加回动作。端点可升高，中间各游程保持。
末端 A 的后面确有 B，所以它不能占最后一个自由位。 -/
namespace Audit592.Coord.Corner.Pass
open Codes Threshold
variable {i j a b h k : Nat} {p m q l r s t d : Moves} {w : List Nat}

theorem extend_left (e : tape 0 1 s = l++(i,h)::t) (ij : j=0 ∨ j=1) (ne : i≠j)
    (p : Moves) :
    ∃ u k, tape 0 1 (p++s)=u++(i,k)::t ∧ h≤k ∧ (Has j p → u≠[]) := by
  induction p with
  | nil => exact ⟨_,_,e,Nat.le_refl _,fun z => by obtain ⟨_,x,_⟩ := z; contradiction⟩
  | cons x p ih =>
    obtain ⟨y,z⟩ := x
    obtain ⟨u,k,g,c,v⟩ := ih
    rw [List.cons_append]
    by_cases see : y=0 ∨ y=1
    · rw [visible _ _ see,g]
      cases u with
      | nil =>
        by_cases eq : y=i
        · subst y
          refine ⟨[],Nat.max z k,by simp [prependRun],Nat.le_trans c (Nat.le_max_right _ _),?_⟩
          rintro ⟨x,w,h⟩
          rcases List.mem_cons.mp w with rfl|w
          · exact (ne h).elim
          exact v ⟨x,w,h⟩
        exact ⟨[(y,z)],k,by simp [prependRun,eq],c,by simp⟩
      | cons x u =>
        obtain ⟨j',z'⟩ := x
        by_cases eq : y=j'
        · subst j'
          exact ⟨(y,Nat.max z z')::u,k,by simp [prependRun],c,by simp⟩
        exact ⟨(y,z)::(j',z')::u,k,by simp [prependRun,eq],c,by simp⟩
    rw [hidden _ _ (by omega : y≠0) (by omega : y≠1)]
    refine ⟨_,_,g,c,?_⟩
    rintro ⟨x,w,h⟩
    rcases List.mem_cons.mp w with rfl|w
    · change y=j at h; omega
    exact v ⟨x,w,h⟩

theorem extend_both (e : tape 0 1 m = l++(1,a)::(d++(0,b)::r))
    (tail : Has 1 q.reverse) (p : Moves) :
    ∃ u x y v, tape 0 1 (p++m++q)=u++(1,x)::(d++(0,y)::v) ∧
      a≤x ∧ b≤y ∧ v≠[] := by
  have rev : tape 0 1 m.reverse = r.reverse++(0,b)::(d.reverse++(1,a)::l.reverse) := by
    rw [tape_rev,e]
    simp
  obtain ⟨v,y,f,g,n⟩ := extend_left rev (.inr rfl) (by decide) q.reverse
  rw [← List.reverse_append,tape_rev] at f
  have g' : tape 0 1 (m++q) = l++(1,a)::(d++(0,y)::v.reverse) := by
    simpa using congrArg List.reverse f
  obtain ⟨u,x,t,j,_⟩ := extend_left g' (.inl rfl) (by decide) p
  exact ⟨u,x,y,v.reverse,by rw [List.append_assoc,t],j,g,by simpa using n tail⟩

theorem keep_arc (f : Frame p m q) (v : valid w (p++m++q) = true)
    (e : Arc a b h (tape 0 1 m)) :
    ∃ u x d y r, fits 0 1 (pad w) (u++(1,x)::(d++(0,y)::r)) = true ∧
      h≤x ∧ h≤y ∧ Ceiling 0 a d ∧ Ceiling 1 b d ∧ r≠[] := by
  have z := (parts (valid_rev v)).2.2.2.2
  have t := f.lst
  have first : Begins 2 (m.reverse++p.reverse) := by
    obtain ⟨k,l,r⟩ := t
    exact ⟨k,l++p.reverse,by rw [r]; rfl⟩
  have used := prefix_lt (tape_first z) (by rw [List.reverse_append,List.reverse_append]) first
    (by decide) (p:=q.reverse)
  obtain ⟨l,x,d,y,r,e,g,k,lo,hi⟩ := e
  obtain ⟨u,x',y',r',h,t,b,n⟩ := extend_both e used p
  have read := (parts v).2.2.1
  rw [h] at read
  exact ⟨_,_,_,_,_,read,Nat.le_trans g t,Nat.le_trans k b,lo,hi,n⟩

end Audit592.Coord.Corner.Pass
#print axioms Audit592.Coord.Corner.Pass.keep_arc
