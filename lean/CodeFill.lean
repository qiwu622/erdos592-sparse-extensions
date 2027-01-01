import Std

/-! 正整数先序编码。标签 (b,h) 表示 ω*b+h。 -/
namespace Audit592.Codes

abbrev Label := Nat × Nat

def zero : Label := (0, 0)
def root : Label := (3, 0)

def band (a : Label) : Nat := if a.2 = 0 then max 1 a.1 else a.1 + 1

def Lt (a b : Label) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)
def Le (a b : Label) : Prop := a = b ∨ Lt a b

instance (a b : Label) : Decidable (Lt a b) :=
  inferInstanceAs (Decidable (_ ∨ _))
instance (a b : Label) : Decidable (Le a b) :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem lt_trans {a b c : Label} (ab : Lt a b) (bc : Lt b c) : Lt a c := by
  unfold Lt at *
  omega

theorem band_mono {a b : Label} (ab : Le a b) : band a ≤ band b := by
  rcases ab with rfl | ab
  · exact Nat.le_refl _
  unfold Lt at ab
  unfold band
  split <;> split <;> omega

private theorem lt_wf : WellFounded Lt := by
  have p := (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  apply Subrelation.wf _ p
  intro a b h
  rcases h with h | ⟨eq, h⟩
  · exact Prod.Lex.left _ _ h
  · rcases a with ⟨x,i⟩
    rcases b with ⟨y,j⟩
    simp only at eq
    subst y
    exact Prod.Lex.right _ h

instance : WellFoundedRelation Label := ⟨Lt, lt_wf⟩

/-- 根整数决定孩子数及孩子标签。 -/
def arity (a : Label) (m : Nat) : Nat :=
  if a.2 ≠ 0 then m else if a.1 = 0 then 0 else 1

def child (a : Label) (m : Nat) : Label :=
  if a.2 ≠ 0 then (a.1, a.2-1) else (a.1-1, m)

theorem child_lt {a : Label} {m : Nat} (h : arity a m ≠ 0) : Lt (child a m) a := by
  by_cases h0 : a.2 = 0
  · have ha : a.1 ≠ 0 := by
      intro eq
      simp [arity, h0, eq] at h
    simp [child, Lt, h0]
    omega
  · simp [child, Lt, h0]
    omega

/-- 非空编码树。标签由任务传入，节点仅保存整数。 -/
inductive Tree where
  | node (value : Nat) (children : List Tree)

mutual
  def preorder : Tree → List Nat
    | .node m cs => m :: forestOrder cs
  def forestOrder : List Tree → List Nat
    | [] => []
    | t :: ts => preorder t ++ forestOrder ts
end

def Increasing (lo hi : Nat) (xs : List Nat) : Prop :=
  xs.Pairwise (· < ·) ∧ (∀ x ∈ xs, lo < x ∧ x ≤ hi) ∧ lo ≤ hi

theorem increasing_nil (n : Nat) : Increasing n n [] := by simp [Increasing]

theorem increasing_cons {lo hi m : Nat} {xs : List Nat}
    (hm : lo < m) (h : Increasing m hi xs) : Increasing lo hi (m :: xs) := by
  obtain ⟨pw, bounds, le⟩ := h
  refine ⟨List.pairwise_cons.mpr ⟨fun x hx => (bounds x hx).1, pw⟩, ?_, by omega⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · omega
  · have := bounds x hx
    omega

theorem increasing_append {lo mid hi : Nat} {xs ys : List Nat}
    (x : Increasing lo mid xs) (y : Increasing mid hi ys) : Increasing lo hi (xs ++ ys) := by
  obtain ⟨xp, xb, xl⟩ := x
  obtain ⟨yp, yb, yl⟩ := y
  refine ⟨List.pairwise_append.mpr ⟨xp,yp,?_⟩, ?_, by omega⟩
  · intro a ha b hb
    have := xb a ha
    have := yb b hb
    omega
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · have := xb a ha
      omega
    · have := yb a ha
      omega

inductive Valid : Label → Tree → Prop where
  | node {a : Label} {m : Nat} {cs : List Tree} (pos : 0 < m)
      (count : cs.length = arity a m) (each : ∀ t ∈ cs, Valid (child a m) t) : Valid a (.node m cs)

structure Filled (a : Label) (lo : Nat) where
  hi : Nat
  tree : Tree
  valid : Valid a tree
  ordered : Increasing lo hi (preorder tree)

structure FilledForest (a : Label) (lo n : Nat) where
  hi : Nat
  trees : List Tree
  count : trees.length = n
  valid : ∀ t ∈ trees, Valid a t
  ordered : Increasing lo hi (forestOrder trees)

def fillForest {a : Label} (f : ∀ lo, Filled a lo) (lo : Nat) : (n : Nat) → FilledForest a lo n
  | 0 => ⟨lo, [], rfl, by simp, increasing_nil lo⟩
  | n+1 =>
    let t := f lo
    let ts := fillForest f t.hi n
    ⟨ts.hi, t.tree :: ts.trees, by simp [ts.count], by
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact t.valid
      · exact ts.valid u hu,
      increasing_append t.ordered ts.ordered⟩

def fill (a : Label) (lo : Nat) : Filled a lo :=
  let m := lo+1
  if h : arity a m = 0 then
    ⟨m, .node m [], .node (by omega) (by simp [h]) (by simp),
      increasing_cons (by omega) (increasing_nil m)⟩
  else
    let ts := fillForest (fill (child a m)) m (arity a m)
    ⟨ts.hi, .node m ts.trees, .node (by omega) ts.count ts.valid,
      increasing_cons (by omega) ts.ordered⟩
termination_by a
decreasing_by exact child_lt h

/-- 需要打开指定的更低标签时，可把极限节点的首整数任意提高。 -/
theorem descend_step {target a : Label} (ta : Lt target a) (lo : Nat) :
    ∃ m, lo < m ∧ 0 < arity a m ∧ Le target (child a m) := by
  rcases a with ⟨b,h⟩
  rcases target with ⟨c,k⟩
  refine ⟨max lo k + 1, by omega, ?_⟩
  simp only [Lt] at ta
  by_cases hh : h = 0
  · have hb : b ≠ 0 := by omega
    simp [arity, child, Le, Lt, hh, hb]
    omega
  · simp [arity, child, Le, Lt, hh]
    omega

end Audit592.Codes

#print axioms Audit592.Codes.fill
#print axioms Audit592.Codes.descend_step
