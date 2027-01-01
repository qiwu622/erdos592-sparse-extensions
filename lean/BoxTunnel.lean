import BoxJourney
import BoxLeaves

/-! 同一个精细状态可以投影到原九状态机，也可恒等投影到已经筛过的机器。
第一行必须从起点出发，故把起点另置第零行，其余编号整体平移一位。 -/
namespace Audit592.Box.Build.Plane
open RUP.Tree
noncomputable section
variable {d u : DFA} {k : Nat} (p : Plane k d)

def Projects (u : DFA) (f : Nat → Nat) :=
  f p.init = u.start ∧ ∀ i x, 1 ≤ x ∧ x ≤ 3 → f (p.go i x) = u.next (f i) x

theorem orig : p.Projects d p.pos :=
  ⟨p.begin_pos,fun i _ hx => p.step_pos i hx⟩

theorem same (a : Nat → Bool) : p.Projects (p.machine a) id := ⟨rfl,fun _ _ _ => rfl⟩

def state : Nat → Nat
  | 0 => p.init
  | i+1 => i

def rowData (f : Nat → Nat) (i : Nat) : Row :=
  ⟨f i,i,i,p.go i 1+1,p.go i 2+1,p.go i 3+1⟩

def sieve (u : DFA) (f : Nat → Nat) (j : Nat) (b : Bool) (i : Nat) :=
  u.accept (f i) && ((i == j) == b)

def link (u : DFA) (f : Nat → Nat) (j : Nat) (b : Bool) : Link :=
  ⟨p.machine (sieve u f j b),
    Array.ofFn (fun i : Fin (cap k+1) => p.rowData f (p.state i.val))⟩

variable {f : Nat → Nat} {i j : Nat} {b : Bool}

theorem get_link (h : i < cap k+1) :
    (p.link u f j b).get i = p.rowData f (p.state i) := by
  simp [link,Link.get,h]

theorem loc (h : i < cap k+1) :
    (p.link u f j b).atRow i (f (p.state i)) (p.state i) (p.state i) := by
  simp only [Link.atRow,p.get_link h,rowData,beq_self_eq_true,Bool.and_true]
  exact decide_eq_true (by simpa [link] using h)

theorem link_ok (r : p.Projects u f) (j : Nat) (b : Bool) :
    (p.link u f j b).check u (p.part j) b := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · have a := p.loc (u:=u) (f:=f) (j:=j) (b:=b) (i:=0) (Nat.zero_lt_succ _)
    simp only [state,r.1] at a
    exact a
  apply all_rows
  intro i hi
  have l : i < cap k+1 := by simpa [link] using hi
  rw [p.get_link l]
  apply Bool.and_eq_true_iff.mpr
  constructor
  · change (!(sieve u f j b (p.state i)) || sieve u f j b (p.state i)) = true
    cases sieve u f j b (p.state i) <;> rfl
  apply all_letters
  intro x hx
  have z := p.loc (j:=j) (b:=b) (u:=u) (f:=f) (Nat.succ_lt_succ (p.step_lt (p.state i) hx))
  rw [state,r.2 _ _ hx] at z
  have n : (p.rowData f (p.state i)).next x = p.go (p.state i) x + 1 := by
    have a : x=1 ∨ x=2 ∨ x=3 := by omega
    rcases a with rfl|rfl|rfl <;> rfl
  rw [n]
  exact z

theorem halt {v : Vars} {c : Nat} {a : Nat → Bool} (h : ∀ i, i < cap k → a i = false) :
    narrow v c (p.machine a) [] [] := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨?_,all_rows ?_⟩,decide_eq_true p.start⟩
  · change (!a p.init) = true
    rw [h _ p.start]; rfl
  intro i m
  exact Bool.and_eq_true_iff.mpr ⟨by change (!a i) = true; rw [h _ m]; rfl,
    all_letters fun _ hx => decide_eq_true (p.step_lt i hx)⟩

end
end Audit592.Box.Build.Plane
#print axioms Audit592.Box.Build.Plane.link_ok
