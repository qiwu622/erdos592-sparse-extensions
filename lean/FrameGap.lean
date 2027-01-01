import FrameStep

/-! 一个区间只保留奇、偶两列的最大值。空区间用 (0,0)，不与非空区间混用。
满矩形的两个最大值可以由不同的位置提供。 -/
namespace Audit592.Coord.Frame
open Mix Tensor Corner Lift
variable {s z : Pairs} {c : Letter} {v : Trio}

def capOK (c : Letter) := c=(0,0) ∨ good c
def Inside (c : Letter) (s : Pairs) := Below c.1 c.2 s
def permits (v : Trio) (c : Letter) := capOK c ∧ (c=(0,0) ∨ step3 v (symbols c) v)

theorem maximum (f : Letter → Nat) (s : Pairs) (n : s ≠ []) :
    ∃ i ∈ s, ∀ j ∈ s, f j ≤ f i := by
  induction s with
  | nil => contradiction
  | cons i s ih =>
    by_cases h : s = []
    · subst s; exact ⟨_,List.mem_cons_self,by simp⟩
    obtain ⟨k,m,t⟩ := ih h
    by_cases a : f k ≤ f i
    · refine ⟨i,List.mem_cons_self,?_⟩
      exact List.forall_mem_cons.mpr ⟨Nat.le_refl _,fun j b => Nat.le_trans (t _ b) a⟩
    exact ⟨k,List.mem_cons_of_mem _ m,List.forall_mem_cons.mpr ⟨by omega,t⟩⟩

theorem best (h : Bounds s) (n : s ≠ []) :
    ∃ c, good c ∧ Roof c.1 c.2 s := by
  obtain ⟨⟨x,y⟩,m,i⟩ := maximum Prod.fst s n
  obtain ⟨⟨r,t⟩,p,j⟩ := maximum Prod.snd s n
  exact ⟨(x,t),⟨(h _ m).1,(h _ p).2⟩,⟨h,i,j⟩,⟨y,m⟩,r,p⟩

theorem single (g : good c) : Roof c.1 c.2 [c] := by
  obtain ⟨x,y⟩ := c
  exact ⟨⟨List.forall_mem_singleton.mpr g,by simp [Cap],by simp [LastCap]⟩,
    ⟨y,by simp⟩,x,by simp⟩

theorem swap {a b : Nat} (l : Roof a b s) (r : Below a b z)
    (h : step3 v (flat s) v) : step3 v (flat z) v :=
  ⟨loop l r h.1,loop l r h.2.1,loop l r h.2.2⟩

theorem pack (g : Bounds s) (h : step3 v (flat s) v) :
    ∃ c, permits v c ∧ Inside c s := by
  by_cases n : s=[]
  · subst s
    exact ⟨(0,0),⟨.inl rfl,.inl rfl⟩,g,by simp [Cap],by simp [LastCap]⟩
  obtain ⟨c,i,r⟩ := best g n
  have m : flat [c] = symbols c := by cases c; rfl
  exact ⟨_,⟨.inr i,.inr (m ▸ swap r (single i).toBelow h)⟩,r.toBelow⟩

theorem open_gap (k : permits v c) (a : Inside c s) : step3 v (flat s) v := by
  rcases k.1 with rfl|g
  · cases s with
    | nil => exact idle v
    | cons i s =>
      have p := (a.bounds i List.mem_cons_self).1.1
      have y : i.1 ≤ 0 := a.lo i List.mem_cons_self
      omega
  rcases k.2 with rfl|t
  · exact False.elim (by simp [good] at g)
  have m : flat [c] = symbols c := by cases c; rfl
  exact swap (single g) a (m.symm ▸ t)

end Audit592.Coord.Frame
#print axioms Audit592.Coord.Frame.pack
#print axioms Audit592.Coord.Frame.open_gap
