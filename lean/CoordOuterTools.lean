import CoordEvenExact

/-! 只见一名角色的带在连续动作中取最大值。
若整段确实达到上限，可以先用一个同高度的动作代替该段。 -/
namespace Audit592.Coord.Corner.Outer
open Codes Threshold Pass
variable {a b i j x y : Nat} {p q r : Pairs} {s l : Moves}

def HitL (p : Pairs) (x : Nat) := Cap p x ∧ ∃ z, (x,z) ∈ p
def HitR (p : Pairs) (x : Nat) := LastCap p x ∧ ∃ z, (z,x) ∈ p

theorem ceiling {k : Nat} (see : i=a ∨ i=b)
    (h : tape a b ((i,x)::s)=(i,k)::l) : x≤k := by
  rw [visible _ _ see] at h
  generalize tape a b s = g at h
  cases g with
  | nil => simp [prependRun] at h; omega
  | cons t _ =>
    cases t
    simp only [prependRun] at h
    split at h <;> simp at h <;> first | omega | exact h.1 ▸ Nat.le_max_left _ _

theorem collapseL (see : i=a ∨ i=b) (na : j≠a) (nb : j≠b)
    (h : HitL p x) (s : Moves) :
    tape a b (act i j p s) = tape a b ((i,x)::s) := by
  obtain ⟨c,z,m⟩ := h
  obtain ⟨u,v,rfl⟩ := List.append_of_mem m
  have d : Cap u x := fun t k => c t (List.mem_append.mpr (.inl k))
  have e : Cap v x := fun t k => c t (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ k)))
  rw [act_app,act]
  have drop (p : Pairs) (l : Moves) :
      tape a b (act i j p ((i,x)::(j,z)::l)) = tape a b (act i j p ((i,x)::l)) := by
    induction p with
    | nil => rw [act,act,visible _ _ see,hidden _ _ na nb,visible _ _ see]
    | cons t u ih =>
      cases t
      rw [act,act,visible _ _ see,hidden _ _ na nb,visible _ _ see,hidden _ _ na nb,ih]
  rw [drop]
  obtain ⟨w,f,hf⟩ := starts (a:=a) (b:=b) x s see
  have d' : Cap u w := fun t m => Nat.le_trans (d t m) (ceiling see hf)
  rw [back see na nb d' ((front see na nb e s).trans hf),hf]

theorem collapseR (see : j=a ∨ j=b) (na : i≠a) (nb : i≠b)
    (h : HitR p y) (s : Moves) :
    tape a b (act i j p s) = tape a b ((j,y)::s) := by
  obtain ⟨c,z,m⟩ := h
  obtain ⟨u,v,rfl⟩ := List.append_of_mem m
  have d : LastCap u y := fun t k => c t (List.mem_append.mpr (.inl k))
  have e : LastCap v y := fun t k => c t (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ k)))
  obtain ⟨w,f,hf⟩ := starts (a:=a) (b:=b) y s see
  rw [act_app,act]
  have d' : LastCap u w := fun t m => Nat.le_trans (d t m) (ceiling see hf)
  exact (backSecond see na nb d' ((hidden z _ na nb).trans
    ((frontSecond see na nb e s).trans hf))).trans hf.symm

theorem revSolo {w : List Nat} {n : Nat} (h : Solo w n) : Solo w.reverse n := by
  obtain ⟨s,f,c⟩ := h
  exact ⟨s.reverse,valid_rev f,by rw [cost_rev]; exact c⟩

theorem relax {w : List Nat} {d e : Nat} (h : Solo w d) (b : d≤e) : Solo w e := by
  obtain ⟨s,f,c⟩ := h
  exact ⟨s,f,Nat.le_trans c b⟩

end Audit592.Coord.Corner.Outer
#print axioms Audit592.Coord.Corner.Outer.collapseL
#print axioms Audit592.Coord.Corner.Outer.collapseR
