import CoordArc

/-! 若内部 AB 投影至多三个游程，两种高角色必相邻。 -/
namespace Audit592.Coord.Corner.Pass
open Codes Threshold
variable {a b h i j : Nat} {s t : Moves}

theorem letters (s : Moves) : ∀ x ∈ tape 0 1 s, x.1=0 ∨ x.1=1 := by
  induction s with
  | nil => simp [tape,project]
  | cons x s ih =>
    obtain ⟨i,k⟩ := x
    by_cases g : i=0 ∨ i=1
    · rw [visible _ _ g]
      generalize tape 0 1 s = l at ih ⊢
      cases l with
      | nil => exact List.forall_mem_cons.mpr ⟨g,by simp⟩
      | cons y l =>
        cases y
        rw [prependRun]
        split
        · exact List.forall_mem_cons.mpr ⟨g,(List.forall_mem_cons.mp ih).2⟩
        exact List.forall_mem_cons.mpr ⟨g,ih⟩
    rw [hidden _ _ (by omega : i≠0) (by omega : i≠1)]
    exact ih

def Near (h : Nat) (s : Moves) :=
  ∃ p i x j y q, s=p++(i,x)::(j,y)::q ∧ i≠j ∧ (i=0 ∨ i=1) ∧ (j=0 ∨ j=1) ∧ h≤x ∧ h≤y

theorem near (n : (tape 0 1 s).length≤3) (f : Tall 0 h (tape 0 1 s))
    (g : Tall 1 h (tape 0 1 s)) : Near h (tape 0 1 s) := by
  have alt : Alternates ((tape 0 1 s).map Prod.fst) := project.alternates _ _ _
  have l := letters s
  generalize tape 0 1 s = t at n f g alt l ⊢
  obtain ⟨a,u,v⟩ := f
  obtain ⟨b,w,z⟩ := g
  cases t with
  | nil => contradiction
  | cons x t =>
    obtain ⟨i,k⟩ := x
    cases t with
    | nil => simp at u w; omega
    | cons x t =>
      obtain ⟨j,m⟩ := x
      cases t with
      | nil =>
        simp [Alternates] at alt l u w
        exact ⟨[],i,k,j,m,[],rfl,alt,l.1,l.2,by omega,by omega⟩
      | cons x t =>
        obtain ⟨o,y⟩ := x
        have : t=[] := by simpa using n
        subst t
        simp [Alternates] at alt l u w
        by_cases r : h≤k
        · exact ⟨[],i,k,j,m,[(o,y)],rfl,alt.1,l.1,l.2.1,r,by omega⟩
        exact ⟨[(i,k)],j,m,o,y,[],rfl,alt.2,l.2.1,l.2.2,by omega,by omega⟩

theorem Near.arc (n : Near h s) : Arc a b h s ∨ Arc b a h s.reverse := by
  obtain ⟨p,i,x,j,y,q,rfl,g,u,v,f,k⟩ := n
  rcases u with rfl|rfl
  · have : j=1 := by omega
    subst j
    exact .inr ⟨q.reverse,y,[],x,p.reverse,by simp,k,f,
      by simp [Ceiling],by simp [Ceiling]⟩
  have : j=0 := by omega
  subst j
  exact .inl ⟨p,x,[],y,q,rfl,f,k,by simp [Ceiling],by simp [Ceiling]⟩

end Audit592.Coord.Corner.Pass
#print axioms Audit592.Coord.Corner.Pass.near
