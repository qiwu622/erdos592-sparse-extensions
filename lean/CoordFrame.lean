import CoordTurns

/-! 从首个 C 到末个 C 的闭区间。外部的两段各强制一次换对。
每个投影的两端各只贡献一个游程。 -/
namespace Audit592.Coord.Corner
open Codes Threshold
abbrev Moves := List Move
def Miss (i : Nat) (s : Moves) := ∀ x ∈ s, x.1 ≠ i
def Has (i : Nat) (s : Moves) := ∃ x ∈ s, x.1 = i
def Begins (i : Nat) (s : Moves) := ∃ h t, s=(i,h)::t
structure Frame (p m q : Moves) : Prop where
  left : Miss 2 p
  right : Miss 2 q
  fst : Begins 2 m
  lst : Begins 2 m.reverse
  plen : 2 ≤ p.length
  qlen : 2 ≤ q.length

variable {a b i j : Nat} {p m q s t : Moves} {w : List Nat}

theorem miss_of_not_has (h : ¬Has i s) : Miss i s := fun x u f => h ⟨x,u,f⟩
theorem Miss.rev (h : Miss i s) : Miss i s.reverse := fun x u => h x (List.mem_reverse.mp u)
theorem Has.rev (h : Has i s) : Has i s.reverse := by
  obtain ⟨x,u,f⟩ := h
  exact ⟨x,List.mem_reverse.mpr u,f⟩
theorem Frame.rev (h : Frame p m q) : Frame q.reverse m.reverse p.reverse :=
  ⟨h.right.rev,h.left.rev,h.lst,by simpa using h.fst,by simpa using h.qlen,by simpa using h.plen⟩

theorem prefix_lt (f : Begins i (tape i 2 s)) (d : s = p++m)
    (e : Begins 2 m) (ne : i≠2) : Has i p := by
  subst s
  apply Classical.byContradiction
  intro no
  have h := miss_of_not_has no
  clear no
  induction p with
  | nil =>
    obtain ⟨u,t,rfl⟩ := e
    obtain ⟨a,r,g⟩ := starts (a:=i) (b:=2) u t (.inr rfl)
    obtain ⟨b,q,k⟩ := f
    rw [List.nil_append,g] at k
    simp [Ne.symm ne] at k
  | cons x p ih =>
    obtain ⟨j,k⟩ := x
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp h
    rw [List.cons_append] at f
    by_cases z : j=2
    · subst j
      obtain ⟨a,r,g⟩ := starts (a:=i) (b:=2) k (p++m) (.inr rfl)
      obtain ⟨b,q,l⟩ := f
      rw [g] at l
      simp [Ne.symm ne] at l
    rw [hidden _ _ u z] at f
    exact ih f v

theorem tape_first (g : fits a b (pad w) s = true) : Begins a s := by
  cases s with
  | nil => contradiction
  | cons x s =>
    obtain ⟨i,h⟩ := x
    simp only [pad,List.cons_append,List.nil_append,fits,Bool.and_eq_true,beq_iff_eq] at g
    exact ⟨h,s,by rw [g.1.1]⟩

theorem prefix_long (v : valid w (p++m) = true) (e : Begins 2 m) : 2 ≤ p.length := by
  obtain ⟨_,_,_,y,z⟩ := parts v
  obtain ⟨a,h,u⟩ := prefix_lt (tape_first y) rfl e (by decide)
  obtain ⟨b,k,f⟩ := prefix_lt (tape_first z) rfl e (by decide)
  cases p with
  | nil => contradiction
  | cons x p =>
    cases p with
    | nil => simp at h k; subst a; subst b; omega
    | cons => simp

theorem alone (h : Miss b s) :
    tape a b s = [] ∨ ∃ k, tape a b s = [(a,k)] := by
  induction s with
  | nil => exact .inl rfl
  | cons x s ih =>
    obtain ⟨i,u⟩ := x
    obtain ⟨n,d⟩ := List.forall_mem_cons.mp h
    have t := ih d
    by_cases g : i=a
    · subst i
      rw [visible _ _ (.inl rfl)]
      rcases t with l|⟨k,l⟩
      · rw [l]; exact .inr ⟨u,rfl⟩
      rw [l]; exact .inr ⟨max u k,by simp [prependRun]⟩
    rw [hidden _ _ g n]
    exact t

theorem find_first (h : Has 2 s) : ∃ p k t, Miss 2 p ∧ s=p++(2,k)::t := by
  induction s with
  | nil => obtain ⟨_,u,_⟩ := h; contradiction
  | cons x s ih =>
    obtain ⟨i,u⟩ := x
    by_cases n : i=2
    · subst i; exact ⟨[],u,s,by simp [Miss],rfl⟩
    obtain ⟨y,l,f⟩ := h
    rcases List.mem_cons.mp l with rfl|l
    · contradiction
    obtain ⟨p,k,t,d,rfl⟩ := ih ⟨y,l,f⟩
    exact ⟨(i,u)::p,k,t,List.forall_mem_cons.mpr ⟨n,d⟩,rfl⟩

theorem has_c (v : valid w s = true) : Has 2 s := by
  apply Classical.byContradiction
  intro no
  have h := fits_len (parts v).2.2.2.1
  rcases alone (a:=0) (miss_of_not_has no) with g|⟨u,g⟩ <;> simp [g,pad] at h <;> omega

theorem get_frame (v : valid w s = true) : ∃ p m q, s=p++m++q ∧ Frame p m q := by
  obtain ⟨p,k,t,d,rfl⟩ := find_first (has_c v)
  have pl := prefix_long v ⟨k,t,rfl⟩
  have hr : Has 2 ((2,k)::t).reverse := Has.rev ⟨_,List.mem_cons_self,rfl⟩
  obtain ⟨q,j,l,e,f⟩ := find_first hr
  let m := ((2,j)::l).reverse
  have eq : (2,k)::t = m++q.reverse := by
    simpa [m,List.reverse_append] using congrArg List.reverse f
  have first : Begins 2 m := by
    unfold m at eq ⊢
    rw [List.reverse_cons,List.append_assoc] at eq
    rw [List.reverse_cons]
    generalize l.reverse = t' at eq ⊢
    cases t' with
    | nil => exact ⟨_,_,rfl⟩
    | cons x r =>
      simp only [List.cons_append,List.cons.injEq] at eq
      rw [List.cons_append,← eq.1]; exact ⟨_,_,rfl⟩
  have last : Begins 2 m.reverse := by
    rw [show m.reverse=(2,j)::l by simp [m]]
    exact ⟨_,_,rfl⟩
  have g := valid_rev v
  rw [List.reverse_append,f,List.append_assoc] at g
  have ql := prefix_long g ⟨_,_,rfl⟩
  exact ⟨p,m,q.reverse,by rw [eq,List.append_assoc],
    ⟨d,e.rev,first,last,pl,by simpa using ql⟩⟩

theorem turns_head (x : Move) (s : Moves) : turns s ≤ turns (x::s) := by
  cases s with
  | nil => exact Nat.le_refl 0
  | cons y s =>
    cases s with
    | nil => exact Nat.le_refl 0
    | cons => rw [turns]; exact Nat.le_add_left _ _

theorem snoc_turn (s : Moves) (x y z : Move) :
    turns (s++[x,y,z]) = turns (s++[x,y]) + (if x.1=z.1 then 0 else 1) := by
  induction s with
  | nil => simp [turns]
  | cons u s ih =>
    cases s with
    | nil => simp [turns]
    | cons v s =>
      cases s with
      | nil => simp [turns,Nat.add_assoc]
      | cons a s =>
        simp only [List.cons_append] at ih ⊢
        simp only [turns] at ih ⊢
        omega

theorem turns_rev (s : Moves) : turns s.reverse = turns s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    cases s with
    | nil => rfl
    | cons y s =>
      cases s with
      | nil => rfl
      | cons z s =>
        simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at ih ⊢
        change turns (s.reverse ++ [z,y,x]) = _
        rw [snoc_turn,ih,Nat.add_comm]
        by_cases e : x.1 = z.1
        · simp [turns,e]
        simp [turns,e,Ne.symm e]

theorem before_turn (h : Miss 2 p) (l : 2 ≤ p.length) (f : Begins 2 m) :
    turns m + 1 ≤ turns (p++m) := by
  obtain ⟨k,s,rfl⟩ := f
  induction p with
  | nil => contradiction
  | cons x p ih =>
    obtain ⟨n,d⟩ := List.forall_mem_cons.mp h
    cases p with
    | nil => contradiction
    | cons y p =>
      cases p with
      | nil =>
        have t := turns_head y ((2,k)::s)
        simp only [List.cons_append,List.nil_append]
        rw [turns,ite_eq_right n]
        omega
      | cons z p =>
        exact Nat.le_trans (ih d (by simp)) (turns_head _ _)

theorem Frame.inside (f : Frame p m q) :
    turns m + 2 ≤ turns (p++m++q) := by
  have g := before_turn f.left f.plen f.fst
  have t : Begins 2 (p++m).reverse := by
    obtain ⟨h,r,e⟩ := f.lst
    rw [List.reverse_append,e]
    exact ⟨_,_,rfl⟩
  have e := before_turn f.rev.left f.rev.plen t
  rw [← List.reverse_append,turns_rev,turns_rev] at e
  omega

end Audit592.Coord.Corner
#print axioms Audit592.Coord.Corner.get_frame
#print axioms Audit592.Coord.Corner.Frame.inside
