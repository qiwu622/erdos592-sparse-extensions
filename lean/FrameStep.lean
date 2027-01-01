import FrameBound

/-! 同一个字对为三条带分别读一次。所有不改变任务的相邻字对可合并为一个区间。
这里只对同一目标词同步分段，伸缩时允许目标词各自变化。 -/
namespace Audit592.Coord.Frame
open Mix Tensor Corner Lift
abbrev Letter := Nat × Nat
def good (c : Letter) := (1 ≤ c.1 ∧ c.1 ≤ 3) ∧ (1 ≤ c.2 ∧ c.2 ≤ 3)
variable {v u q : Trio} {w r : Word} {c : Letter} {s z : Pairs}

theorem idle (v : Trio) : step3 v [] v := by simp [step3,follow]

theorem cut (h : step3 v (w++r) q) : ∃ t, step3 v w t ∧ step3 t r q := by
  obtain ⟨a,i,j⟩ := (join _ _ _ _).mp h.1
  obtain ⟨b,k,l⟩ := (join _ _ _ _).mp h.2.1
  obtain ⟨d,m,n⟩ := (join _ _ _ _).mp h.2.2
  exact ⟨⟨a,b,d⟩,⟨i,k,m⟩,j,l,n⟩

theorem compose (h : step3 v w u) (g : step3 u r q) : step3 v (w++r) q :=
  ⟨(join _ _ _ _).mpr ⟨_,h.1,g.1⟩,(join _ _ _ _).mpr ⟨_,h.2.1,g.2.1⟩,
    (join _ _ _ _).mpr ⟨_,h.2.2,g.2.2⟩⟩

theorem read (h : All v (w++r) (w++r) (w++r)) :
    ∃ q, step3 v w q ∧ All q r r r := by
  obtain ⟨a,i,j⟩ := (Power.append _ _ _).mp h.1
  obtain ⟨b,k,l⟩ := (Power.append _ _ _).mp h.2.1
  obtain ⟨d,m,n⟩ := (Power.append _ _ _).mp h.2.2
  exact ⟨⟨a,b,d⟩,⟨i,k,m⟩,j,l,n⟩

def symbols (c : Letter) := [c.1,c.2]

theorem descend (m : step3 v (symbols c) u) : u=v ∨ total u < total v := by
  have a := path m.1
  have b := path m.2.1
  have d := path m.2.2
  unfold total
  rcases pair m.1 with i|i
  · rcases pair m.2.1 with j|j
    · rcases pair m.2.2 with k|k
      · left; cases u; cases v; congr 1
      right; omega
    right; omega
  right; omega

def Exit (v q : Trio) (s : Pairs) :=
  (s = [] ∧ q=v) ∨ ∃ i t u, s=i::t ∧ step3 v (symbols i) u ∧
    total u < total v ∧ step3 u (flat t) q

theorem first_exit (h : step3 v (flat s) q) :
    ∃ g t, s=g++t ∧ step3 v (flat g) v ∧ Exit v q t := by
  induction s with
  | nil =>
    have e : q = v := by
      cases q; cases v
      simp [step3,flat,follow] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      rfl
    exact ⟨[],[],rfl,idle _,.inl ⟨rfl,e⟩⟩
  | cons i s ih =>
    obtain ⟨x,y⟩ := i
    obtain ⟨u,l,r⟩ := cut (w:=symbols (x,y)) (r:=flat s) h
    rcases descend l with rfl|e
    · obtain ⟨g,t,rfl,a,b⟩ := ih r
      exact ⟨(x,y)::g,t,rfl,compose l a,b⟩
    exact ⟨[],_,rfl,idle _,.inr ⟨_,_,u,rfl,l,e,r⟩⟩

theorem sub (a : Bounds (s++z)) : Bounds s ∧ Bounds z :=
  ⟨fun _ m => a _ (List.mem_append_left _ m),fun _ m => a _ (List.mem_append_right _ m)⟩

theorem flat_head (c : Letter) (s : Pairs) : flat (c::s) = symbols c ++ flat s := by
  cases c; rfl

end Audit592.Coord.Frame
#print axioms Audit592.Coord.Frame.first_exit
