import CoordBinary

/-! 至多两次换对时，中段能切成至多三段。首尾各只含一个非 C 角色，
中间或者也只含一个非 C 角色，或者完全没有 C。这里不需要合法性假设。 -/
namespace Audit592.Coord.Corner.Pass
variable {i : Nat} {x y : Move} {l m r s : Moves}

theorem first_change (a : x.1 ≠ i) (b : y.1 ≠ i) (s : Moves) :
    Miss i (x::y::s) ∨ ∃ l u v t, x::y::s=l++u::v::t ∧ Miss i l ∧
      turns (u::v::t) < turns (x::y::s) := by
  induction s generalizing x y with
  | nil => exact .inl (by simp [Miss,a,b])
  | cons z s ih =>
    by_cases e : x.1=z.1
    · rcases ih b (e ▸ a) with g | ⟨l,u,v,t,h,m,d⟩
      · exact .inl (List.forall_mem_cons.mpr ⟨a,g⟩)
      exact .inr ⟨x::l,u,v,t,by rw [List.cons_append,← h],
        List.forall_mem_cons.mpr ⟨a,m⟩,Nat.lt_of_lt_of_le d (turns_head _ _)⟩
    exact .inr ⟨[x],y,z,s,rfl,by simp [Miss,a],by rw [turns,ite_eq_right e]; omega⟩

def Side (s : Moves) := Miss 0 s ∨ Miss 1 s
def Thin (s : Moves) := Side s ∨ Miss 2 s

theorem absent (x y : Move) : ∃ i, i≤2 ∧ x.1≠i ∧ y.1≠i := by
  by_cases a : x.1=0 ∨ y.1=0
  · by_cases b : x.1=1 ∨ y.1=1
    · exact ⟨2,by decide,by omega,by omega⟩
    exact ⟨1,by decide,by omega,by omega⟩
  exact ⟨0,by decide,by omega,by omega⟩

theorem short_side (p : Thin s) (endC : Begins 2 s.reverse) : Side s := by
  rcases p with g|n
  · exact g
  obtain ⟨h,t,e⟩ := endC
  exact (n.rev (2,h) (by rw [e]; simp) rfl).elim

theorem thin_zero (n : turns (x::y::s)=0) : Thin (x::y::s) := by
  obtain ⟨i,b,u,v⟩ := absent x y
  rcases first_change u v s with g|⟨_,_,_,_,_,_,f⟩
  · rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact .inl (.inl g)
    · exact .inl (.inr g)
    exact .inr g
  omega

theorem end_change (n : turns (x::y::s)≤1) (endC : Begins 2 (x::y::s).reverse) :
    ∃ d r, x::y::s=d++r ∧ Thin d ∧ Side r := by
  obtain ⟨i,b,u,v⟩ := absent x y
  have thin (l : Moves) (m : Miss i l) : Thin l := by
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact .inl (.inl m)
    · exact .inl (.inr m)
    exact .inr m
  rcases first_change u v s with g|⟨l,a,c,t,e,f,q⟩
  · exact ⟨_,[],(List.append_nil _).symm,thin _ g,.inl (by simp [Miss])⟩
  refine ⟨l,a::c::t,e,thin _ f,short_side (thin_zero (by omega)) ?_⟩
  rw [e,List.reverse_append] at endC
  obtain ⟨k,p,h⟩ := endC
  generalize eq : (a::c::t).reverse = w at h ⊢
  cases w with
  | nil => simp at eq
  | cons z w =>
    simp only [List.cons_append,List.cons.injEq] at h
    exact ⟨k,w,by rw [h.1]⟩

theorem strips (startC : Begins 2 m) (endC : Begins 2 m.reverse) (n : turns m≤2) :
    ∃ l d r, m=l++d++r ∧ Side l ∧ Thin d ∧ Side r := by
  have done (g : Side m) : ∃ l d r, m=l++d++r ∧ Side l ∧ Thin d ∧ Side r :=
    ⟨m,[],[],by simp,g,.inl (.inl (by simp [Miss])),.inl (by simp [Miss])⟩
  obtain ⟨h,t,rfl⟩ := startC
  cases t with
  | nil => exact done (.inl (by simp [Miss]))
  | cons y t =>
    obtain ⟨i,b,u,v⟩ := absent (2,h) y
    have side (l : Moves) (miss : Miss i l) : Side l := by
      change 2≠i at u
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · exact .inl miss
      exact .inr miss
    rcases first_change u v t with g|⟨l,a,c,s,e,f,q⟩
    · exact done (side _ g)
    have k : Begins 2 (a::c::s).reverse := by
      rw [e,List.reverse_append] at endC
      obtain ⟨j,p,z⟩ := endC
      generalize eq : (a::c::s).reverse = w at z ⊢
      cases w with
      | nil => simp at eq
      | cons z' w =>
        simp only [List.cons_append,List.cons.injEq] at z
        exact ⟨j,w,by rw [z.1]⟩
    obtain ⟨d,r,m,j,o⟩ := end_change (by omega) k
    exact ⟨l,d,r,by rw [e,m,List.append_assoc],side _ f,j,o⟩

end Audit592.Coord.Corner.Pass
#print axioms Audit592.Coord.Corner.Pass.strips
