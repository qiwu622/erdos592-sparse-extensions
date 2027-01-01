import CodeFill

/-! 把二叉间隙树中的分支和叶子指定到整数编码的任务。 -/
namespace Audit592.Codes

/-- 标签 a 可通过第一孩子到达目标。每一层的整数均可临时提高。 -/
inductive FirstPath (target : Label) : Label → Type where
  | here : FirstPath target target
  | down {a : Label} (m : Nat) (pos : 0 < m) (live : 0 < arity a m)
      (rest : FirstPath target (child a m)) : FirstPath target a

inductive FirstPath.Above {t : Label} : {a : Label} → FirstPath t a → Nat → Prop where
  | here (lo : Nat) : Above .here lo
  | down {a : Label} {m : Nat} {pos live rest} {lo : Nat}
      (gt : lo < m) (more : Above rest m) : Above (.down (a := a) m pos live rest) lo

def firstPath (target a : Label) (ha : Le target a) (lo : Nat) :
    { p : FirstPath target a // p.Above lo } := by
  by_cases eq : target = a
  · subst a
    exact ⟨.here, .here _⟩
  · have hlt : Lt target a := ha.resolve_left eq
    let m := max lo target.2 + 1
    have gt : lo < m := by dsimp [m]; omega
    have hp : 0 < m := by omega
    have more : 0 < arity a m ∧ Le target (child a m) := by
      rcases a with ⟨b,h⟩
      rcases target with ⟨c,k⟩
      simp only [Lt] at hlt
      by_cases hh : h = 0
      · have hb : b ≠ 0 := by omega
        simp [arity, child, Le, Lt, hh, hb, m]
        omega
      · simp [arity, child, Le, Lt, hh]
        omega
    let p := firstPath target (child a m) more.2 m
    exact ⟨.down m hp more.1 p.val, .down gt p.property⟩
termination_by a
decreasing_by exact child_lt (Nat.ne_of_gt more.1)

theorem FirstPath.Above.uncons {a t : Label} {m lo : Nat}
    {pos : 0 < m} {live : 0 < arity a m} {rest : FirstPath t (child a m)}
    (h : FirstPath.Above (.down (a := a) m pos live rest) lo) :
    lo < m ∧ rest.Above m := by
  cases h with
  | down gt more => exact ⟨gt, more⟩

/-- 将带洞的下降路径填完整。到达目标之前，只会打开第一孩子。 -/
def FirstPath.close {a t : Label} (p : FirstPath t a) {lo : Nat}
    (h : p.Above lo) (atTarget : ∀ l, Filled t l) : Filled a lo :=
  match p with
  | .here => atTarget _
  | .down (a := a) m pos live rest =>
    let ih := rest.close h.uncons.2 atTarget
    let ts := fillForest (fill (child a m)) ih.hi (arity a m - 1)
    ⟨ts.hi, .node m (ih.tree :: ts.trees), .node pos (by simp [ts.count]; omega)
      (fun u hu => (List.mem_cons.mp hu).elim (fun e => e.symm ▸ ih.valid) (ts.valid u)),
      increasing_cons h.uncons.1 (increasing_append ih.ordered ts.ordered)⟩

/-- 二叉间隙骨架中的节点对应一个相邻叶对，叶子对应整数编码中的标记。 -/
inductive Shape where
  | leaf
  | fork (b : Nat) (left right : Shape)
  deriving Repr, DecidableEq

def Shape.task : Shape → Label
  | .leaf => zero
  | .fork b l r =>
    let k := b-1
    (k, 1 + max (if (l.task).1 = k then (l.task).2 else 0)
               (if (r.task).1 = k then (r.task).2 else 0))

/-- 给定根带上限，向下的带只能降低。 -/
def Shape.Fits : Nat → Shape → Prop
  | _, .leaf => True
  | k, .fork b l r => 1 ≤ b ∧ b ≤ k ∧ l.Fits b ∧ r.Fits b

theorem Shape.task_fst {s : Shape} {k : Nat} (h : s.Fits k) : s.task.1 ≤ k-1 := by
  cases s with
  | leaf => simp [Shape.task, zero]
  | fork b l r =>
    obtain ⟨_, hb, _, _⟩ := h
    simp only [Shape.task]
    omega

theorem Shape.task_le_root {s : Shape} (h : s.Fits 3) : Le s.task root :=
  .inr (.inl (by have := s.task_fst h; simp only [root]; omega))

theorem Shape.branch_band {k b : Nat} {l r : Shape} (h : (Shape.fork b l r).Fits k) :
    band (Shape.fork b l r).task = b := by
  obtain ⟨hb, _, _, _⟩ := h
  simp [band, Shape.task]
  omega

theorem Shape.branch_arity (b m : Nat) (l r : Shape) :
    arity (Shape.fork b l r).task m = m := by simp [arity, Shape.task]

theorem Shape.tasks_below {k b : Nat} {l r : Shape} (h : (Shape.fork b l r).Fits k) (m : Nat) :
    Le l.task (child (Shape.fork b l r).task m) ∧
    Le r.task (child (Shape.fork b l r).task m) := by
  obtain ⟨_, _, hl, hr⟩ := h
  have lf := l.task_fst hl
  have rf := r.task_fst hr
  simp only [child, Shape.task, Nat.add_eq_zero_iff, Nat.one_ne_zero, false_and, ne_eq, not_false_eq_true,
    ite_true, Nat.add_sub_cancel_left]
  constructor
  · by_cases eq : l.task.1 = b-1
    · have hle : l.task.2 ≤ max l.task.2 (if r.task.1 = b-1 then r.task.2 else 0) := Nat.le_max_left ..
      simp only [eq, ite_true]
      rcases Nat.eq_or_lt_of_le hle with he | ht
      · exact .inl (Prod.ext eq he)
      · exact .inr (.inr ⟨eq, ht⟩)
    · exact .inr (.inl (by omega))
  · by_cases eq : r.task.1 = b-1
    · have hle : r.task.2 ≤ max (if l.task.1 = b-1 then l.task.2 else 0) r.task.2 := Nat.le_max_right ..
      simp only [eq, ite_true]
      rcases Nat.eq_or_lt_of_le hle with he | ht
      · exact .inl (Prod.ext eq he)
      · exact .inr (.inr ⟨eq, ht⟩)
    · exact .inr (.inl (by omega))

end Audit592.Codes

#print axioms Audit592.Codes.firstPath
#print axioms Audit592.Codes.FirstPath.close
#print axioms Audit592.Codes.Shape.tasks_below
