import CodeSchedule

/-! 真实整数编码的优先级。第二分量保存来源整数，较早者有较高优先级。
    同一词内整数严格递增，故其反序和先序编号的反序一致。 -/
namespace Audit592.Codes

structure Score where
  tier : Nat
  origin : Nat
  deriving Repr, DecidableEq

def Score.Below (p q : Score) : Prop :=
  p.tier < q.tier ∨ p.tier = q.tier ∧ q.origin ≤ p.origin

instance (p q : Score) : Decidable (p.Below q) := inferInstanceAs (Decidable (_ ∨ _))

theorem Score.refl (p : Score) : p.Below p := .inr ⟨rfl,Nat.le_refl _⟩

theorem Score.trans {p q r : Score} (l : p.Below q) (h : q.Below r) : p.Below r := by
  unfold Below at *
  omega

theorem Score.antisymm {p q : Score} (l : p.Below q) (h : q.Below p) : p = q := by
  cases p; cases q
  simp only [Below, mk.injEq] at *
  omega

theorem Score.total (p q : Score) : p.Below q ∨ q.Below p := by
  unfold Below
  omega

def Score.join (p q : Score) : Score := if p.Below q then q else p

theorem Score.le_join (p q : Score) : p.Below (p.join q) ∧ q.Below (p.join q) := by
  unfold join
  split
  · exact ⟨by assumption, q.refl⟩
  · exact ⟨p.refl, (p.total q).resolve_left (by assumption)⟩

theorem Score.join_le {p q s : Score} (l : p.Below s) (h : q.Below s) : (p.join q).Below s := by
  unfold join
  split <;> assumption

def reserve : Score := ⟨4,0⟩
def branch (a : Label) (m : Nat) : Score := ⟨band a,m⟩
abbrev Entry := Nat × Score
abbrev Trace := List Entry

def keys (w : Trace) := w.map Prod.fst
def Ordered (w : Trace) := (keys w).Pairwise (· < ·)

/- exit 是写在整棵子树末端的值。在相邻孩子之间才传入当前父节点值。 -/
mutual
  def paint (a : Label) : Tree → Score → Trace
    | .node m [], e => [(m,e)]
    | .node m (t::ts), e => (m,⟨1,m⟩) :: paintForest (child a m) (branch a m) (t::ts) e
  def paintForest (a : Label) (d : Score) : List Tree → Score → Trace
    | [], _ => []
    | t::ts, e => paint a t (if ts.isEmpty then e else d) ++ paintForest a d ts e
end

@[simp] theorem keys_append (s t : Trace) : keys (s ++ t) = keys s ++ keys t := by simp [keys]
@[simp] theorem keys_cons (x : Entry) (s : Trace) : keys (x :: s) = x.1 :: keys s := rfl

mutual
  @[simp] theorem keys_paint (a : Label) (t : Tree) (e : Score) : keys (paint a t e) = preorder t := by
    cases t with
    | node m cs =>
      cases cs with
      | nil => simp [paint, preorder, forestOrder, keys]
      | cons t ts => simp only [paint, keys_cons, keys_forest, preorder]
  @[simp] theorem keys_forest (a : Label) (d : Score) (ts : List Tree) (e : Score) :
      keys (paintForest a d ts e) = forestOrder ts := by
    cases ts with
    | nil => rfl
    | cons t ts => rw [paintForest, keys_append, keys_paint, keys_forest, forestOrder]
end

theorem mem_keys {x : Entry} {s : Trace} (h : x ∈ s) : x.1 ∈ keys s := List.mem_map_of_mem h

theorem ordered_append {s t : Trace} (ord : Ordered (s ++ t)) :
    Ordered s ∧ Ordered t ∧ ∀ x ∈ s, ∀ y ∈ t, x.1 < y.1 := by
  rw [Ordered, keys_append, List.pairwise_append] at ord
  exact ⟨ord.1, ord.2.1, fun _ hx _ hy => ord.2.2 _ (mem_keys hx) _ (mem_keys hy)⟩

theorem ordered_cons {x : Entry} {t : Trace} (ord : Ordered (x::t)) :
    (∀ y ∈ t, x.1 < y.1) ∧ Ordered t := by
  rw [Ordered, keys_cons, List.pairwise_cons] at ord
  exact ⟨fun _ hy => ord.1 _ (mem_keys hy), ord.2⟩

/-- cap 控制除最后坐标外的所有值。最后坐标必有 exit 值。 -/
structure Bounded (w : Trace) (cap exit : Score) : Prop where
  last : ∃ z ∈ w, z.2 = exit ∧ ∀ p ∈ w, p.1 ≤ z.1
  interior : ∀ p ∈ w, ∀ q ∈ w, p.1 < q.1 → p.2.Below cap

variable {s t : Trace} {c d e : Score}

theorem Bounded.raise (h : Bounded s c e) (le : c.Below d) : Bounded s d e :=
  ⟨h.last, fun p hp q hq lt => Score.trans (h.interior p hp q hq lt) le⟩

theorem ordered_unique (ord : Ordered s) {p q : Entry} (hp : p ∈ s) (hq : q ∈ s)
    (eq : p.1 = q.1) : p = q := by
  induction s with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨low, rest⟩ := ordered_cons ord
    rcases List.mem_cons.mp hp with hpx | hpx <;> rcases List.mem_cons.mp hq with hqx | hqx
    · exact hpx.trans hqx.symm
    · have := low _ hqx; rw [hpx] at eq; omega
    · have := low _ hpx; rw [hqx] at eq; omega
    · exact ih rest hpx hqx

theorem Bounded.all (h : Bounded s c e) (ord : Ordered s) (le : e.Below c) :
    ∀ x ∈ s, x.2.Below c := by
  obtain ⟨z,hz,ze,high⟩ := h.last
  intro x hx
  rcases Nat.eq_or_lt_of_le (high x hx) with eq | lt
  · rw [ordered_unique ord hx hz eq, ze]; exact le
  · exact h.interior _ hx _ hz lt

theorem Bounded.prepend (h : Bounded t c e) (ord : Ordered (s ++ t))
    (pre : ∀ x ∈ s, x.2.Below c) : Bounded (s ++ t) c e := by
  obtain ⟨z,hz,ze,high⟩ := h.last
  have sep := (ordered_append ord).2.2
  constructor
  · refine ⟨z,List.mem_append_right _ hz,ze,fun p hp => ?_⟩
    rcases List.mem_append.mp hp with hp | hp
    · exact Nat.le_of_lt (sep _ hp _ hz)
    · exact high _ hp
  · intro p hp q hq lt
    rcases List.mem_append.mp hp with hp | hp
    · exact pre _ hp
    rcases List.mem_append.mp hq with hq | hq
    · have := sep _ hq _ hp; omega
    · exact h.interior _ hp _ hq lt

theorem Bounded.add_first {x : Entry} (h : Bounded t c e) (ord : Ordered (x::t))
    (le : x.2.Below c) : Bounded (x::t) c e :=
  h.prepend (s := [x]) ord (by simpa only [List.mem_singleton, forall_eq] using le)

def Tree.first : Tree → Nat | .node m _ => m

theorem first_key (a : Label) (u : Tree) (e : Score) : u.first ∈ keys (paint a u e) := by
  cases u; simp [preorder, Tree.first]

theorem branch_le {a : Label} {m : Nat} (live : 0 < arity a m) {u : Tree}
    (lower : m < u.first) : (branch (child a m) u.first).Below (branch a m) := by
  have h := band_mono (.inr (child_lt (Nat.ne_of_gt live)))
  unfold branch Score.Below
  simp only
  omega

theorem default_le (a : Label) (m : Nat) : (Score.mk 1 m).Below (branch a m) := by
  simp [Score.Below, branch, band]
  split <;> omega

theorem Valid.bounded {a : Label} {u : Tree} (hu : Valid a u) (exit : Score)
    (ord : Ordered (paint a u exit)) : Bounded (paint a u exit) (branch a u.first) exit := by
  induction hu generalizing exit with
  | @node a m cs pos count each ih =>
    cases cs with
    | nil =>
      rw [paint]
      constructor
      · exact ⟨(m,exit),by simp,rfl,by simp⟩
      · simp
    | cons v vs =>
      have live : 0 < arity a m := by rw [← count]; simp
      rw [paint] at ord ⊢
      apply Bounded.add_first _ ord (default_le a m)
      have lower : ∀ w ∈ v :: vs, m < w.first := by
        intro w hw
        have sub : ∀ ts : List Tree, w ∈ ts → w.first ∈ forestOrder ts := by
          intro ts
          induction ts with
          | nil => simp
          | cons t ts inner =>
            intro h
            rw [forestOrder]
            rcases List.mem_cons.mp h with rfl | h
            · exact List.mem_append_left _ (by cases w; simp [preorder, Tree.first])
            · exact List.mem_append_right _ (inner h)
        rw [Ordered, keys_cons, keys_forest, List.pairwise_cons] at ord
        exact ord.1 _ (sub _ hw)
      have step : ∀ w ∈ v::vs, ∀ f, Ordered (paint (child a m) w f) →
          Bounded (paint (child a m) w f) (branch a m) f := by
        intro w hw f ho
        exact (ih w hw f ho).raise (branch_le live (lower _ hw))
      have rest := (ordered_cons ord).2
      clear ih lower each ord count
      induction vs generalizing v with
      | nil =>
        simp only [paintForest, List.isEmpty_nil, ↓reduceIte, List.append_nil] at rest ⊢
        exact step _ (by simp) _ rest
      | cons w ws inner =>
        simp only [paintForest, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at rest ⊢
        obtain ⟨o₁,o₂,_⟩ := ordered_append rest
        exact (inner w (fun t ht => step t (by simp [ht])) o₂).prepend rest
          ((step v (by simp) _ o₁).all o₁ (Score.refl _))

end Audit592.Codes
#print axioms Audit592.Codes.Valid.bounded
