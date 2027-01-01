import CoordTwoCuts

/-! 将奇长度词在右侧补一个自由高度 3，按奇偶两位置成对处理。
每一段的两个角色交替动作，第三个角色暂时等待。 -/
namespace Audit592.Coord.Corner
open Codes Threshold
abbrev Pairs := List (Nat × Nat)

def flat : Pairs → List Nat
  | [] => []
  | (h,k)::q => h::k::flat q

def act (a b : Nat) : Pairs → List Move → List Move
  | [],t => t
  | (h,k)::q,t => (a,h)::(b,k)::act a b q t

def Bounds (q : Pairs) : Prop := ∀ p ∈ q, (1 ≤ p.1 ∧ p.1 ≤ 3) ∧ (1 ≤ p.2 ∧ p.2 ≤ 3)
def Cap (q : Pairs) (v : Nat) : Prop := ∀ p ∈ q, p.1 ≤ v
def LastCap (q : Pairs) (v : Nat) : Prop := ∀ p ∈ q, p.2 ≤ v

variable {a b i j h k v : Nat} {p q : Pairs} {s t : List Move}

theorem flat_app (p q : Pairs) : flat (p++q) = flat p ++ flat q := by
  induction p with
  | nil => rfl
  | cons x p ih => cases x; simp only [List.cons_append,flat,ih]

theorem flat_size (p : Pairs) : (flat p).length = 2*p.length := by
  induction p with
  | nil => rfl
  | cons x p ih => cases x; simp only [flat,List.length_cons]; omega

theorem act_app (a b : Nat) (p q : Pairs) (s : List Move) :
    act a b (p++q) s = act a b p (act a b q s) := by
  induction p with
  | nil => rfl
  | cons x p ih => cases x; simp only [List.cons_append,act,ih]

theorem act_size (a b : Nat) (p : Pairs) (s : List Move) :
    (act a b p s).length = 2*p.length+s.length := by
  induction p with
  | nil => simp [act]
  | cons x p ih => cases x; simp only [act,List.length_cons]; omega

theorem legal_act (na : a < 3) (nb : b < 3) (ne : a ≠ b)
    (bd : Bounds p) (ok : legal b s = true) : legal b (act a b p s) = true := by
  induction p with
  | nil => exact ok
  | cons x p ih =>
    rcases x with ⟨u,w⟩
    obtain ⟨⟨⟨hu,gu⟩,hw,gw⟩,t⟩ := List.forall_mem_cons.mp bd
    simp only [act,legal,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq]
    exact ⟨⟨⟨⟨na,ne⟩,hu⟩,gu⟩,⟨⟨⟨nb,Ne.symm ne⟩,hw⟩,gw⟩,ih t⟩

theorem fits_act (p : Pairs) (ok : fits a b w s = true) :
    fits a b (flat p ++ w) (act a b p s) = true := by
  induction p with
  | nil => exact ok
  | cons x p ih =>
    cases x
    simp [flat,act,fits,ih]

theorem full (ne : a ≠ b) (e : tape a b s = (a,h)::t) (p : Pairs) :
    tape a b (act a b p s) = act a b p ((a,h)::t) := by
  induction p with
  | nil => exact e
  | cons x p ih =>
    rcases x with ⟨u,w⟩
    unfold tape at ih ⊢
    simp only [act,project,beq_self_eq_true,Bool.true_or,Bool.or_true,↓reduceIte,ih]
    cases p with
    | nil => simp [act,prependRun,ne,Ne.symm ne]
    | cons y p => cases y; simp [act,prependRun,ne,Ne.symm ne]

theorem visible (k : Nat) (s : List Move) (e : i=a ∨ i=b) :
    tape a b ((i,k)::s) = prependRun Nat.max i k (tape a b s) := by
  rcases e with rfl|rfl <;> simp [tape,project]

theorem hidden (k : Nat) (s : List Move) (e : i≠a) (f : i≠b) :
    tape a b ((i,k)::s) = tape a b s := by
  simp [tape,project,e,f]

/-- 一段中只有第一个角色可见，已读到同角色的上界。 -/
theorem front (see : i=a ∨ i=b) (na : j≠a) (nb : j≠b) (l : Cap p v) (s : List Move) :
    tape a b ((i,v)::act i j p s) = tape a b ((i,v)::s) := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    rcases x with ⟨u,w⟩
    obtain ⟨t,r⟩ := List.forall_mem_cons.mp l
    change u ≤ v at t
    rw [act,← ih r,visible _ _ see,visible _ _ see,hidden _ _ na nb,visible _ _ see]
    cases tape a b (act i j p s) with
    | nil => simp [prependRun,Nat.max_eq_left t]
    | cons x xs =>
      rcases x with ⟨z,d⟩
      by_cases h : i=z
      · subst z; simp only [prependRun,↓reduceIte,← Nat.max_assoc,Nat.max_eq_left t]
      simp [prependRun,h,Nat.max_eq_left t]

/-- 同样的上界在段尾出现。 -/
theorem back (see : i=a ∨ i=b) (na : j≠a) (nb : j≠b) (l : Cap p v)
    (e : tape a b s = (i,v)::t) :
    tape a b (act i j p s) = (i,v)::t := by
  induction p with
  | nil => exact e
  | cons x p ih =>
    rcases x with ⟨u,w⟩
    obtain ⟨g,r⟩ := List.forall_mem_cons.mp l
    change u ≤ v at g
    rw [act,visible _ _ see,hidden _ _ na nb,ih r]
    simp [prependRun,Nat.max_eq_right g]

theorem frontSecond (see : j=a ∨ j=b) (na : i≠a) (nb : i≠b)
    (l : LastCap p v) (s : List Move) :
    tape a b ((j,v)::act i j p s) = tape a b ((j,v)::s) := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    rcases x with ⟨u,w⟩
    obtain ⟨g,r⟩ := List.forall_mem_cons.mp l
    change w ≤ v at g
    rw [act,← ih r,visible _ _ see,hidden _ _ na nb,visible _ _ see,visible _ _ see]
    cases tape a b (act i j p s) with
    | nil => simp [prependRun,Nat.max_eq_left g]
    | cons x xs =>
      rcases x with ⟨z,d⟩
      by_cases h : j=z
      · subst z; simp only [prependRun,↓reduceIte,← Nat.max_assoc,Nat.max_eq_left g]
      simp [prependRun,h,Nat.max_eq_left g]

theorem Bounds.firstCap (b : Bounds p) : Cap p 3 := fun x h => (b x h).1.2
theorem Bounds.lastCap (b : Bounds p) : LastCap p 3 := fun x h => (b x h).2.2

end Audit592.Coord.Corner
#print axioms Audit592.Coord.Corner.front
#print axioms Audit592.Coord.Corner.back
