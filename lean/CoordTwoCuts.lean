import CoordThreshold

/-! 两个二值词要在同一张角色表上实现，动作的高度可分别选择。
这里的 1 表示未达到阈值，2 表示达到阈值，4 只用于自由端。 -/
namespace Audit592.Coord.Threshold

def cut (n i : Nat) : Nat := if n ≤ i then 2 else 1
def liftHigh (i : Nat) : Nat := if 2 ≤ i then 3 else 1
def joinH (i j : Nat) : Nat := max i (liftHigh j)
def Schedules (w r : List Nat) : Prop := ∃ xs, valid w xs = true ∧ xs.map Prod.fst = r

theorem cut_mix (n : Nat) : GoodMix (fun a _ => cut n a) := by
  constructor
  · intro a b _ _
    unfold cut
    split <;> split <;> split <;> omega
  intro a b _ _ _ _
  unfold cut
  split <;> omega

theorem join_mix : GoodMix joinH := by
  constructor
  · intro a b c d
    unfold joinH liftHigh
    split <;> split <;> split <;> omega
  intro a b _ _ _ _
  unfold joinH liftHigh
  split <;> omega

variable {w r : List Nat}

theorem read_cut (n : Nat) (hw : ∀ i ∈ w, 1 ≤ i ∧ i ≤ 3) :
    Read (fun a _ => cut n a) w w (w.map (cut n)) := by
  induction w with
  | nil => exact .nil
  | cons i w ih =>
    obtain ⟨hi,t⟩ := List.forall_mem_cons.mp hw
    exact .step (by omega) (by omega) (ih t)

theorem read_join (hw : ∀ i ∈ w, 1 ≤ i ∧ i ≤ 3) :
    Read joinH (w.map (cut 2)) (w.map (cut 3)) w := by
  induction w with
  | nil => exact .nil
  | cons i w ih =>
    obtain ⟨hi,t⟩ := List.forall_mem_cons.mp hw
    have e : i=1 ∨ i=2 ∨ i=3 := by omega
    rcases e with rfl|rfl|rfl <;> rw [List.map_cons,List.map_cons] <;>
      exact Read.step (f:=joinH) (by decide) (by decide) (ih t)

theorem Schedules.project (s : Schedules w r) (hw : WordOK w) (n : Nat) :
    Schedules (w.map (cut n)) r := by
  obtain ⟨xs,x,rfl⟩ := s
  obtain ⟨zs,t⟩ := Sync.make (xs:=xs) (ys:=xs) (fun a _ => cut n a) rfl
  refine ⟨zs,combine (cut_mix n) (read_cut n hw.2) ⟨by simpa using hw.1,?_⟩ t x x,t.left⟩
  intro j hj
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
  unfold cut
  split <;> omega

theorem schedules_iff (hw : WordOK w) : Schedules w r ↔
    Schedules (w.map (cut 2)) r ∧ Schedules (w.map (cut 3)) r := by
  refine ⟨fun s => ⟨s.project hw 2,s.project hw 3⟩,?_⟩
  rintro ⟨⟨xs,x,hx⟩,⟨ys,y,hy⟩⟩
  obtain ⟨zs,s⟩ := Sync.make joinH (hx.trans hy.symm)
  exact ⟨zs,combine join_mix (read_join hw.2) hw s x y,s.left.trans hx⟩

def charge (w r : List Nat) := 3 * (w.length + 4) - r.length - 3

theorem formula (w : List Nat) (xs : List Move) :
    charge w (xs.map Prod.fst) = cost w xs := by
  simp only [charge,cost,pad,List.length_map,List.length_append,List.length_cons,List.length_nil]
  omega

/-- 同一张表的代价只由长度决定，不必比较两份实现的高度。 -/
def Together (w : List Nat) (D : Nat) : Prop :=
  ∃ r, Schedules (w.map (cut 2)) r ∧ Schedules (w.map (cut 3)) r ∧ charge w r ≤ D

theorem together_iff (hw : WordOK w) (D : Nat) :
    Together w D ↔ ∃ xs, valid w xs = true ∧ cost w xs ≤ D := by
  constructor
  · rintro ⟨r,x,y,h⟩
    obtain ⟨xs,v,rfl⟩ := (schedules_iff hw).mpr ⟨x,y⟩
    exact ⟨xs,v,by rwa [formula] at h⟩
  rintro ⟨xs,x,h⟩
  obtain ⟨a,b⟩ := (schedules_iff (r:=xs.map Prod.fst) hw).mp ⟨_,x,rfl⟩
  exact ⟨_,a,b,by rwa [formula]⟩

end Audit592.Coord.Threshold
#print axioms Audit592.Coord.Threshold.schedules_iff
#print axioms Audit592.Coord.Threshold.together_iff
