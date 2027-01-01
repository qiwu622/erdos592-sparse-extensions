import CodeRuns

/-! 把每个角色的峰值表交错，再投影到任意角色子集。每个角色只重编号一次。 -/
namespace Audit592.Codes

variable {α : Type} [DecidableEq α]

abbrev Peaks (α : Type) := List (α × Score)

def consume (cs : α → List Score) (a : α) : α → List Score :=
  fun b => if a = b then (cs b).tail else cs b

def weave : List α → (α → List Score) → Peaks α
  | [], _ => []
  | a::ts, cs => (a,(cs a).headD reserve) :: weave ts (consume cs a)

/-- 第二列使用抽象分叉编号。实际值由固定的逐角色重编号给出。 -/
inductive Aligned (u : α → Tree) (f : α → Nat → Nat) : List (Block α) → Peaks α → Prop where
  | nil : Aligned u f [] []
  | cons {a xs c L ps} (h : PeakOn (word (u a)) xs (c.rename (f a))) (t : Aligned u f L ps) :
      Aligned u f ((a,xs)::L) ((a,c)::ps)

variable {u : α → Tree} {f : α → Nat → Nat} {L : List (Block α)} {ps : Peaks α}
    {cs : α → List Score}

theorem weave.aligned
    (each : ∀ a, BlockPeaks (word (u a)) (blocksOf a L) ((cs a).map (Score.rename (f a)))) :
    Aligned u f L (weave (L.map Prod.fst) cs) := by
  induction L generalizing cs with
  | nil => exact .nil
  | cons t L ih =>
    rcases t with ⟨a,xs⟩
    have ha := each a
    rw [blocksOf_cons_same] at ha
    simp only [List.map_cons,weave]
    cases e : cs a with
    | nil => rw [e,List.map_nil] at ha; cases ha
    | cons c ds =>
      rw [e,List.map_cons] at ha
      cases ha with
      | cons first rest =>
        refine .cons first (ih ?_)
        intro b
        by_cases ab : a = b
        · subst b; simpa [consume,e] using rest
        · simpa [consume,ab,blocksOf_cons_diff ab] using each b

theorem Aligned.prepend {a : α} {xs : List Nat} {c : Score}
    (t : Aligned u f L ps) (h : PeakOn (word (u a)) xs (c.rename (f a))) (hf : Rises (f a)) :
    Aligned u f (prependRun joinWords a xs L) (prependRun Score.join a c ps) := by
  cases t with
  | nil => exact .cons h .nil
  | @cons b ys d L ps first rest =>
    by_cases ab : a = b
    · subst b
      simp only [prependRun,↓reduceIte]
      exact .cons (by rw [Score.rename_join hf]; exact h.concat first) rest
    · simp only [prependRun,ab,↓reduceIte]
      exact .cons h (.cons first rest)

theorem Aligned.projected (h : Aligned u f L ps) (hf : ∀ a, Rises (f a)) (keep : α → Bool) :
    Aligned u f (runs keep L) (project Score.join keep ps) := by
  unfold runs
  induction h with
  | nil => exact .nil
  | @cons a xs c L ps first rest ih =>
    cases h : keep a <;> simp only [project,h,Bool.false_eq_true,↓reduceIte]
    · exact ih
    · exact ih.prepend first (hf a)

def timeline (shapes : α → Shape) (turns : List α) := weave turns (fun a => (shapes a).scores)

/-- 同一批完整、互不相交的整数词同时实现所有投影，不需要给每条边另选整数。 -/
structure Simultaneous (lo : Nat) (ps : Peaks α) (u : α → Tree) (f : α → Nat → Nat) : Prop where
  valid : ∀ a, Valid root (u a)
  ordered : ∀ a, (preorder (u a)).Pairwise (· < ·)
  above : ∀ a, ∀ m ∈ preorder (u a), lo < m
  apart : ∀ a b, a ≠ b → ∀ m ∈ preorder (u a), m ∉ preorder (u b)
  rises : ∀ a, Rises (f a)
  views : ∀ keep, ∃ L, RunList keep u L ∧ Aligned u f L (project Score.join keep ps)

theorem realize_projections {shapes : α → Shape} {turns : List α} (lo : Nat)
    (fits : ∀ a, (shapes a).Fits 3) (ct : ∀ a, turns.count a = (shapes a).leaves+1) :
    ∃ u f, Simultaneous lo (timeline shapes turns) u f := by
  obtain ⟨L, hi, h⟩ := realize_shapes lo fits ct
  have words := fun a => h.blocks a (fits a)
  obtain ⟨u,more⟩ := Classical.skolem.mp words
  obtain ⟨f,data⟩ := Classical.skolem.mp more
  have valid := fun a => (data a).1
  have eq := fun a => (data a).2.1
  have rises := fun a => (data a).2.2.1
  have block := fun a => (data a).2.2.2
  have align : Aligned u f L (timeline shapes turns) := by
    rw [timeline,← h.roles]
    exact weave.aligned block
  refine ⟨u,f,valid,?_,?_,?_,rises,?_⟩
  · intro a; rw [eq]; exact (h.each a).1
  · intro a; rw [eq]; exact fun m hm => ((h.each a).2.1 m hm).1
  · intro a b ab; rw [eq,eq]; exact h.disjoint a b ab
  · intro keep
    exact ⟨_,runs.real h.nonempty h.ordered.1 (fun a => (eq a).symm) keep,
      align.projected rises keep⟩

end Audit592.Codes
#print axioms Audit592.Codes.weave.aligned
#print axioms Audit592.Codes.Aligned.projected
#print axioms Audit592.Codes.realize_projections
