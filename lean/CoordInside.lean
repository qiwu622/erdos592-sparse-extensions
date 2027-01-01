import CoordFrame

/-! 去掉外侧两段后，AC、BC 各仅失去首尾两个自由游程。
因原词至少有一个字母，中段必须包含 A、B 两种动作。 -/
namespace Audit592.Coord.Corner
open Codes Threshold
variable {a i j : Nat} {p m q s t : Moves} {w : List Nat}

theorem front_cap (n : Miss 2 p) (u : Has i p) (f : Begins 2 m) (d : i≠2) :
    ∃ k, tape i 2 (p++m) = (i,k)::tape i 2 m := by
  induction p with
  | nil => obtain ⟨_,h,_⟩ := u; contradiction
  | cons x p ih =>
    obtain ⟨j,h⟩ := x
    obtain ⟨b,c⟩ := List.forall_mem_cons.mp n
    rw [List.cons_append]
    by_cases ex : Has i p
    · obtain ⟨l,y⟩ := ih c ex
      by_cases e : j=i
      · subst j
        rw [visible _ _ (.inl rfl),y]
        exact ⟨max h l,by simp [prependRun]⟩
      rw [hidden _ _ e b]
      exact ⟨_,y⟩
    have miss := miss_of_not_has ex
    obtain ⟨y,t,g⟩ := u
    have eq : j=i := by
      rcases List.mem_cons.mp t with rfl|r
      · exact g
      exact (miss y r g).elim
    subst j
    have z : tape i 2 (p++m) = tape i 2 m := by
      suffices aux : ∀ l : Moves, Miss 2 l → Miss i l → tape i 2 (l++m) = tape i 2 m from aux p c miss
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons x l ih =>
        cases x
        intro e v
        obtain ⟨e,r⟩ := List.forall_mem_cons.mp e
        obtain ⟨v,u⟩ := List.forall_mem_cons.mp v
        rw [List.cons_append,hidden _ _ v e,ih r u]
    obtain ⟨k,l,rfl⟩ := f
    obtain ⟨g,r,y⟩ := starts (a:=i) (b:=2) k l (.inr rfl)
    rw [visible _ _ (.inl rfl),z,y]
    exact ⟨h,by simp [prependRun,d]⟩

theorem Frame.wrap (f : Frame p m q) (v : valid w (p++m++q) = true) (d : i=0 ∨ i=1) :
    ∃ h k, tape i 2 (p++m++q) = (i,h)::(tape i 2 m ++ [(i,k)]) := by
  have c : ∀ {u s}, valid u s = true → Begins i (tape i 2 s) := by
    intro u s ok
    rcases d with rfl|rfl
    · exact tape_first (parts ok).2.2.2.1
    exact tape_first (parts ok).2.2.2.2
  have ne : i ≠ 2 := by omega
  have first : Begins 2 (m++q) := by
    obtain ⟨k,r,e⟩ := f.fst
    rw [e]; exact ⟨_,_,rfl⟩
  have last : Begins 2 (m.reverse++p.reverse) := by
    obtain ⟨k,r,e⟩ := f.lst
    rw [e]; exact ⟨_,_,rfl⟩
  have hp := prefix_lt (c v) (List.append_assoc _ _ _) first ne
  have vr := valid_rev v
  rw [List.reverse_append,List.reverse_append] at vr
  have hq := prefix_lt (c vr) rfl last ne
  obtain ⟨h,x⟩ := front_cap f.left hp first ne
  obtain ⟨k,y⟩ := front_cap f.rev.left hq f.lst ne
  have z := congrArg List.reverse y
  rw [← List.reverse_append,tape_rev,List.reverse_reverse,List.reverse_cons,
    tape_rev,List.reverse_reverse] at z
  exact ⟨h,k,by rw [List.append_assoc,x,z]⟩

theorem single (n : Miss i s) :
    tape i 2 s = [] ∨ ∃ k, tape i 2 s = [(2,k)] := by
  induction s with
  | nil => exact .inl rfl
  | cons x s ih =>
    obtain ⟨j,l⟩ := x
    obtain ⟨h,u⟩ := List.forall_mem_cons.mp n
    by_cases e : j=2
    · subst j
      rw [visible _ _ (.inr rfl)]
      rcases ih u with g|⟨k,g⟩
      · rw [g]; exact .inr ⟨l,rfl⟩
      rw [g]; exact .inr ⟨max l k,by simp [prependRun]⟩
    rw [hidden _ _ h e]; exact ih u

theorem Frame.both (f : Frame p m q) (v : valid w (p++m++q) = true) (d : i=0 ∨ i=1) :
    Has i m := by
  apply Classical.byContradiction
  intro no
  obtain ⟨h,k,g⟩ := f.wrap v d
  have len : (tape i 2 (p++m++q)).length = (pad w).length := by
    rcases d with rfl|rfl
    · exact fits_len (parts v).2.2.2.1
    exact fits_len (parts v).2.2.2.2
  rcases single (miss_of_not_has no) with e|⟨u,e⟩ <;> rw [g,e] at len <;> simp [pad] at len <;> omega

theorem trim_legal (v : legal a (p++m++q) = true) : legal 3 m = true := by
  have l : ∀ (s t : Moves) (b : Nat), legal b (s++t) = true → legal b s = true := by
    intro s
    induction s with
    | nil => intro _ _ _; rfl
    | cons x s ih =>
      cases x
      intro t b h
      simp only [List.cons_append,legal,Bool.and_eq_true] at h ⊢
      exact ⟨h.1,ih _ _ h.2⟩
  have h := l _ _ _ v
  clear v
  induction p generalizing a with
  | nil =>
    rw [List.nil_append] at h
    cases m with
    | nil => rfl
    | cons x m =>
      cases x
      simp only [legal,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at h ⊢
      exact ⟨⟨⟨⟨h.1.1.1.1,by omega⟩,h.1.1.2⟩,h.1.2⟩,h.2⟩
  | cons x p ih =>
    cases x
    simp only [List.cons_append,legal,Bool.and_eq_true] at h
    exact ih h.2

end Audit592.Coord.Corner
#print axioms Audit592.Coord.Corner.Frame.both
