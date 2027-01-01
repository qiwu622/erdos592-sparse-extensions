import CoordCentre

/-! 把 AB 带上相邻的两个上界定位到奇偶位置。末尾自由位一律以 3 填充。 -/
namespace Audit592.Coord.Corner
open Codes Threshold
variable {a b h k : Nat} {p m q s t : Moves} {w : List Nat}

theorem prefix_keep (e : tape 0 1 s = (0,h)::(1,k)::t) (p : Moves) :
    ∃ r j, tape 0 1 (p++s) = r++(0,j)::(1,k)::t ∧ h≤j ∧ (Has 1 p → r≠[]) := by
  induction p with
  | nil =>
    exact ⟨[],h,e,Nat.le_refl _,fun g => by obtain ⟨_,z,_⟩ := g; contradiction⟩
  | cons x p ih =>
    obtain ⟨i,l⟩ := x
    obtain ⟨r,j,d,u,g⟩ := ih
    rw [List.cons_append]
    by_cases y : i=0 ∨ i=1
    · rw [visible _ _ y,d]
      cases r with
      | nil =>
        rcases y with rfl|rfl
        · refine ⟨[],max l j,rfl,Nat.le_trans u (Nat.le_max_right _ _),?_⟩
          rintro ⟨b,z,q⟩
          rcases List.mem_cons.mp z with rfl|z
          · contradiction
          exact g ⟨b,z,q⟩
        exact ⟨[(1,l)],j,rfl,u,by simp⟩
      | cons x r =>
        obtain ⟨c,v⟩ := x
        by_cases eq : i=c
        · subst c
          exact ⟨(i,max l v)::r,j,by simp [prependRun],u,by simp⟩
        exact ⟨(i,l)::(c,v)::r,j,by simp [prependRun,eq],u,by simp⟩
    rw [hidden _ _ (by omega : i≠0) (by omega : i≠1)]
    refine ⟨_,_,d,u,?_⟩
    rintro ⟨b,z,q⟩
    rcases List.mem_cons.mp z with rfl|z
    · simp at q; omega
    exact g ⟨b,z,q⟩

theorem locate (f : Frame p m q) (v : valid w (p++m++q) = true) (o : OrderAB m) :
    ∃ r h k t, r≠[] ∧ Ceiling 0 h m ∧ Ceiling 1 k m ∧
      fits 0 1 (pad w) (r++(0,h)::(1,k)::t) = true := by
  obtain ⟨h,k,t,l,u,e⟩ := o.bound (f.both v (.inl rfl)) (f.both v (.inr rfl)) q
  obtain ⟨r,j,d,c,y⟩ := prefix_keep e p
  obtain ⟨_,_,a,_,b⟩ := parts v
  have x : Begins 2 (m++q) := by
    obtain ⟨i,s,e⟩ := f.fst
    rw [e]; exact ⟨_,_,rfl⟩
  have first := prefix_lt (tape_first b) (List.append_assoc _ _ _) x (by decide)
  rw [List.append_assoc,d] at a
  exact ⟨_,_,_,_,y first,l.up c,u,a⟩

theorem pack (w : List Nat) (e : w.length%2=1) : ∃ d, flat d = w++[3] := by
  cases w with
  | nil => contradiction
  | cons i w =>
    cases w with
    | nil => exact ⟨[(i,3)],rfl⟩
    | cons j w =>
      simp only [List.length_cons] at e
      obtain ⟨d,r⟩ := pack w (by omega)
      exact ⟨(i,j)::d,by rw [flat,r]; rfl⟩
termination_by w.length

theorem point {r : Moves} {w : List Nat} (hw : WordOK w)
    (g : fits 0 1 (w++[4,4]) (r++(0,h)::(1,k)::t) = true) :
    ∃ d z e, flat (d++(h,z)::e) = w++[3] ∧ (z=k ∨ z=3) := by
  cases w with
  | nil => exact (nomatch hw.1)
  | cons i w =>
    obtain ⟨odd,bd⟩ := hw
    obtain ⟨hi,u⟩ := List.forall_mem_cons.mp bd
    cases r with
    | nil =>
      simp only [List.cons_append,List.nil_append,fits,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at g
      have e : i=h := by omega
      subst i
      cases w with
      | nil => exact ⟨[],3,[],rfl,.inr rfl⟩
      | cons j w =>
        have hj := (List.forall_mem_cons.mp u).1
        simp only [List.cons_append,fits,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at g
        have q : j=k := by omega
        simp only [List.length_cons] at odd
        obtain ⟨d,f⟩ := pack w (by omega)
        exact ⟨[],j,d,by rw [List.nil_append,flat,f]; rfl,.inl q⟩
    | cons x r =>
      cases r with
      | nil =>
        cases w <;> simp [fits] at g
      | cons y r =>
        cases w with
        | nil =>
          have := fits_len g
          simp at this
          omega
        | cons j w =>
          simp only [List.length_cons] at odd
          simp only [List.cons_append,fits,Bool.and_eq_true] at g
          obtain ⟨d,z,l,f,hz⟩ := point ⟨by omega,(List.forall_mem_cons.mp u).2⟩ g.2.2
          exact ⟨(i,j)::d,z,l,by rw [List.cons_append,flat,f]; rfl,hz⟩
termination_by w.length

theorem place (hw : WordOK w) (n : p≠[])
    (g : fits 0 1 (pad w) (p++(0,h)::(1,k)::t) = true) :
    ∃ d z e, flat (d++(h,z)::e) = w++[3] ∧ (z=k ∨ z=3) := by
  cases p with
  | nil => contradiction
  | cons x p =>
    cases p with
    | nil => simp [pad,fits] at g
    | cons y p =>
      simp only [pad,List.cons_append,List.nil_append,fits,Bool.and_eq_true] at g
      exact point hw g.2.2

end Audit592.Coord.Corner
#print axioms Audit592.Coord.Corner.place
