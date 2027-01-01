import CodeSkeleton

/-! 允许在标记处提高下界的选择树，以及带标记二叉骨架的实现。 -/
namespace Audit592.Codes

abbrev Test := List Nat → List Nat → Prop

/-- 暂停 n 次。每次先交出已经固定的前缀，在外界给出的新下界之后选取标记整数。 -/
inductive Plays : Nat → Nat → Test → Prop where
  | done {lo hi : Nat} {P : Test} {xs : List Nat}
      (ord : Increasing lo hi xs) (ok : P xs []) : Plays 0 lo P
  | more {n lo hi : Nat} {P : Test} {xs : List Nat}
      (ord : Increasing lo hi xs)
      (pick : Nat → Nat) (gt : ∀ b, b < pick b)
      (resume : ∀ b, hi ≤ b → Plays n (pick b)
        fun ys ms => P (xs ++ pick b :: ys) (pick b :: ms)) : Plays (n+1) lo P

variable {n k lo hi : Nat} {P Q : Test}

theorem Plays.push (p : Plays n hi P) {xs : List Nat} (o : Increasing lo hi xs)
    (f : ∀ ys ms, P ys ms → Q (xs ++ ys) ms) : Plays n lo Q := by
  induction p generalizing lo xs Q with
  | done ord ok => exact .done (increasing_append o ord) (f _ _ ok)
  | more ord pick gt resume ih =>
    refine .more (increasing_append o ord) pick gt ?_
    intro b hb
    refine ih b hb (increasing_nil (pick b)) ?_
    intro ys ms h
    simpa only [List.nil_append, List.append_assoc] using f _ _ h

theorem Plays.map (p : Plays n lo P) (f : ∀ xs ms, P xs ms → Q xs ms) : Plays n lo Q := by
  exact p.push (increasing_nil lo) (by simpa only [List.nil_append] using f)

/-- 第一棵树的每个结果都可独立选取第二棵树。 -/
theorem Plays.seq (p : Plays n lo P)
    (next : ∀ xs ms, P xs ms → ∀ b : Nat, Plays k b fun ys ns => Q (xs ++ ys) (ms ++ ns)) :
    Plays (n+k) lo Q := by
  induction p generalizing Q with
  | @done lo hi P xs ord ok =>
    rw [Nat.zero_add]
    exact (next xs [] ok hi).push ord (by simp)
  | @more n lo hi P xs ord pick gt resume ih =>
    rw [Nat.succ_add]
    refine .more ord pick gt ?_
    intro b hb
    refine ih b hb ?_
    intro ys ms ok c
    apply (next _ _ ok c).map
    intro zs ns hg
    simpa only [List.append_assoc, List.cons_append] using hg

/-- 非标记的起始整数。 -/
theorem Plays.prepend {m : Nat} (p : Plays n m P) (gt : lo < m)
    (f : ∀ xs ms, P xs ms → Q (m :: xs) ms) : Plays n lo Q := by
  exact p.push (increasing_cons gt (increasing_nil m)) (by simpa using f)

def Shape.leaves : Shape → Nat
  | .leaf => 1
  | .fork _ l r => l.leaves + r.leaves

/-- ms 为切点处的整数。fs 以先序记录所选分叉的根整数，允许略过沿第一孩子下降的层。 -/
inductive Embeds : Label → Tree → Shape → List Nat → List Nat → Prop where
  | leaf (m : Nat) : Embeds zero (.node m []) .leaf [m] []
  | down {a : Label} {m : Nat} {u : Tree} {ts : List Tree} {s : Shape} {ms fs : List Nat}
      (e : Embeds (child a m) u s ms fs) : Embeds a (.node m (u :: ts)) s ms fs
  | fork {a : Label} {m b : Nat} {u v : Tree} {ts : List Tree} {l r : Shape}
      {ml mr fl fr : List Nat} (hb : band a = b)
      (el : Embeds (child a m) u l ml fl) (er : Embeds (child a m) v r mr fr) :
      Embeds a (.node m (u :: v :: ts)) (.fork b l r) (ml ++ mr) (m :: (fl ++ fr))

def Model (a : Label) (s : Shape) : Test := fun xs ms =>
  ∃ t fs, Valid a t ∧ preorder t = xs ∧ Embeds a t s ms fs

def Can (a : Label) (s : Shape) := ∀ lo : Nat, Plays s.leaves lo (Model a s)

theorem embed_tail {s : Shape} {a : Label} {m : Nat} (live : 0 < arity a m)
    (p : Plays s.leaves m (Model (child a m) s)) (gt : lo < m) :
    Plays s.leaves m (fun xs ms => Model a s (m :: xs) ms) := by
    change Plays (s.leaves + 0) m _
    refine p.seq ?_
    rintro xs ms ⟨u, fs, hu, rfl, e⟩ b
    let tail := fillForest (fill (child a m)) b (arity a m - 1)
    refine .done tail.ordered ⟨.node m (u :: tail.trees), fs,
      .node (by omega) (by simp [tail.count]; omega) ?_, by simp [preorder, forestOrder], ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | h
      · exact hu
      · exact tail.valid v h
    · simpa using Embeds.down (ts := tail.trees) e
theorem embed_down {s : Shape} {a : Label} {m : Nat} (live : 0 < arity a m)
    (p : Plays s.leaves m (Model (child a m) s)) (gt : lo < m) :
    Plays s.leaves lo (Model a s) :=
  (embed_tail live p gt).prepend gt fun _ _ h => h

theorem FirstPath.opens {s : Shape} {t a : Label} (p : FirstPath t a)
    (h : p.Above lo) (base : Can t s) : Plays s.leaves lo (Model a s) := by
  induction p generalizing lo with
  | here => exact base lo
  | down m pos live rest ih => exact embed_down live (ih h.uncons.2) h.uncons.1

theorem Can.promote {a t : Label} {s : Shape} (can : Can t s) (le : Le t a) : Can a s := by
  intro b
  let p := firstPath t a le b
  exact p.val.opens p.property can

theorem can_leaf : Can zero .leaf := by
  intro b
  refine .more (increasing_nil b) (·+1) (by intro; omega) ?_
  intro c _
  refine .done (increasing_nil _) ?_
  exact ⟨.node (c+1) [], [], .node (by omega) rfl (by simp), rfl, .leaf _⟩

theorem can_fork {b : Nat} {l r : Shape} (fits : (Shape.fork b l r).Fits k)
    (left : Can l.task l) (right : Can r.task r) : Can (Shape.fork b l r).task (.fork b l r) := by
  intro base
  let a := (Shape.fork b l r).task
  let m := base + 3
  obtain ⟨hl, hr⟩ := Shape.tasks_below fits m
  have grow : base < m := by omega
  have ord : arity a m = m := Shape.branch_arity ..
  have q : Plays (l.leaves + r.leaves) m
      (fun xs ms => Model a (.fork b l r) (m :: xs) ms) := by
    refine (left.promote hl m).seq ?_
    rintro _ _ ⟨u, fl, hu, rfl, el⟩ b₁
    change Plays (r.leaves + 0) b₁ _
    refine (right.promote hr b₁).seq ?_
    rintro _ _ ⟨v, fr, hv, rfl, er⟩ b₂
    let tail := fillForest (fill (child a m)) b₂ (m-2)
    refine .done tail.ordered ⟨.node m (u :: v :: tail.trees), m :: (fl ++ fr),
      .node (by omega) (by simp [ord, tail.count]; omega) ?_, by simp [preorder, forestOrder], ?_⟩
    · intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | rfl | h
      · exact hu
      · exact hv
      · exact tail.valid _ h
    · simpa only [List.append_nil] using Embeds.fork (ts := tail.trees) (Shape.branch_band fits) el er
  exact q.prepend grow fun _ _ h => h

theorem Shape.can_task {s : Shape} (fits : s.Fits k) : Can s.task s := by
  induction s generalizing k with
  | leaf => exact can_leaf
  | fork b l r il ir => exact can_fork fits (il fits.2.2.1) (ir fits.2.2.2)

theorem Shape.can_root {s : Shape} (fits : s.Fits 3) : Can root s :=
  (s.can_task fits).promote (s.task_le_root fits)

end Audit592.Codes
#print axioms Audit592.Codes.Plays.seq
#print axioms Audit592.Codes.Shape.can_root
