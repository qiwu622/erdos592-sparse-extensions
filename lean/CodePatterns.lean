import CodeProjection

/-! 将有限骨架的布尔检查提升为三个真实整数词的三条边同时满足精确的比较集。 -/
namespace Audit592.Codes

inductive Actor where | A | B | C deriving Repr, DecidableEq
inductive Edge where | AB | AC | BC deriving Repr, DecidableEq
open Actor Edge

def Edge.left : Edge → Actor | AB | AC => A | BC => B
def Edge.right : Edge → Actor | AB => B | AC | BC => C
def Edge.keep (e : Edge) (a : Actor) := decide (a = e.left ∨ a = e.right)

abbrev Comparison := Nat × Nat
abbrev View := Peaks Actor
abbrev Views := Edge → View

structure Template where
  size : Nat
  bands : List Nat
  tests : List Comparison
  deriving Repr, DecidableEq

/-- 每边第一个角色多一个游程。首两项和末两项不检查带。 -/
def roles (e : Edge) : Nat → List Actor
  | 0 => [e.left]
  | n+1 => e.left :: e.right :: roles e n

def looks (t : Template) (e : Edge) (v : View) : Bool :=
  decide (v.map Prod.fst = roles e t.size) &&
  decide (((v.drop 2).take (v.length - 4)).map (fun p => p.2.tier) = t.bands)

/-- 两下标存在、角色相同且左下标处严格更高。 -/
def above (v : View) (c : Comparison) : Bool :=
  match v[c.1]?, v[c.2]? with
  | some (a,x), some (b,y) => decide (a = b) && !decide (x.Below y)
  | _, _ => false

def everyEdge (p : Edge → Bool) := p AB && p AC && p BC

theorem everyEdge_iff {p : Edge → Bool} : everyEdge p = true ↔ ∀ e, p e = true := by
  simp only [everyEdge, Bool.and_eq_true]
  exact ⟨fun ⟨⟨x,y⟩,z⟩ e => by cases e <;> assumption,fun h => ⟨⟨h _,h _⟩,h _⟩⟩

def commonTests (t : Template) (vs : Views) :=
  t.tests.filter (fun c => everyEdge (fun e => above (vs e) c))

/-- 表中顺序仅用于方便反射，数学语义用成员关系表述。 -/
theorem mem_commonTests {t : Template} {vs : Views} {c : Comparison} :
    c ∈ commonTests t vs ↔ c ∈ t.tests ∧ ∀ e, above (vs e) c = true := by
  simp only [commonTests,List.mem_filter,everyEdge_iff]

inductive Measured (u : Actor → Tree) : List (Block Actor) → View → Prop where
  | nil : Measured u [] []
  | cons {a xs c L ps} (h : PeakOn (word (u a)) xs c) (t : Measured u L ps) :
      Measured u ((a,xs)::L) ((a,c)::ps)

/-- 完整证据只量化合法整数编码、真实游程、在坐标上取得的最大值。 -/
structure Observed (lo : Nat) (u : Actor → Tree) (vs : Views) : Prop where
  valid : ∀ a, Valid root (u a)
  ordered : ∀ a, (preorder (u a)).Pairwise (· < ·)
  bound : ∀ a, ∀ m ∈ preorder (u a), lo < m
  apart : ∀ a b, a ≠ b → ∀ m ∈ preorder (u a), m ∉ preorder (u b)
  reads : ∀ e : Edge, ∃ L, RunList e.keep u L ∧ Measured u L (vs e)

def Exact (t : Template) (ts : List Comparison) (lo : Nat) : Prop :=
  ∃ u vs, Observed lo u vs ∧ (∀ e, looks t e (vs e) = true) ∧ commonTests t vs = ts

def Triangle (t : Template) (ts : List Comparison) (lo : Nat) : Prop :=
  ∃ u vs, Observed lo u vs ∧ (∀ e, looks t e (vs e) = true) ∧
    ∀ c ∈ ts, ∀ e, above (vs e) c = true

theorem Exact.triangle {t : Template} {xs ys : List Comparison} {lo : Nat}
    (h : Exact t xs lo) (sub : ys ⊆ xs) : Triangle t ys lo := by
  obtain ⟨u,vs,m,l,rfl⟩ := h
  exact ⟨u,vs,m,l,fun _ hc => (mem_commonTests.mp (sub hc)).2⟩

def physical (f : Actor → Nat → Nat) (v : View) : View :=
  v.map (fun p => (p.1,p.2.rename (f p.1)))

variable {u : Actor → Tree} {f : Actor → Nat → Nat} {L : List (Block Actor)} {v : View}

theorem Aligned.measured (h : Aligned u f L v) : Measured u L (physical f v) := by
  induction h with
  | nil => exact .nil
  | cons first _ ih => exact .cons first ih

@[simp] theorem looks_physical (t : Template) (e : Edge) (f : Actor → Nat → Nat) (v : View) :
    looks t e (physical f v) = looks t e v := by
  simp [physical,looks,List.map_map,Function.comp_def,← List.map_drop,← List.map_take]

theorem above_physical (hf : ∀ a, Rises (f a)) (v : View) (c : Comparison) :
    above (physical f v) c = above v c := by
  simp only [above,physical,List.getElem?_map]
  cases v[c.1]? with
  | none => rfl
  | some p =>
    cases v[c.2]? with
    | none => rfl
    | some q =>
      rcases p with ⟨a,x⟩
      rcases q with ⟨b,y⟩
      by_cases h : a = b
      · subst b; simp [Score.rename_below (hf a)]
      · simp [h]

theorem common_physical (hf : ∀ a, Rises (f a)) (t : Template) (vs : Views) :
    commonTests t (fun e => physical f (vs e)) = commonTests t vs := by
  simp only [commonTests,above_physical hf]

def Shape.check : Nat → Shape → Bool
  | _, .leaf => true
  | k, .fork b l r => decide (1 ≤ b) && decide (b ≤ k) && l.check b && r.check b

theorem Shape.fits_of_check {k : Nat} {s : Shape} (h : s.check k = true) : s.Fits k := by
  induction s generalizing k with
  | leaf => trivial
  | fork b l r il ir =>
    simp only [Shape.check,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.1.1,h.1.1.2,il h.1.2,ir h.2⟩

structure Plan where
  a : Shape
  b : Shape
  c : Shape
  turns : List Actor

def Plan.shapes (p : Plan) : Actor → Shape | A => p.a | B => p.b | C => p.c

def Plan.ok (p : Plan) (a : Actor) :=
  (p.shapes a).check 3 && decide (p.turns.count a = (p.shapes a).leaves + 1)

def Plan.views (p : Plan) (e : Edge) : View := project Score.join e.keep (timeline p.shapes p.turns)

def Plan.verify (p : Plan) (t : Template) (ts : List Comparison) :=
  p.ok A && p.ok B && p.ok C && everyEdge (fun e => looks t e (p.views e)) &&
  decide (commonTests t p.views = ts)

theorem Plan.realize {p : Plan} {t : Template} {ts : List Comparison}
    (h : p.verify t ts = true) (lo : Nat) : Exact t ts lo := by
  simp only [verify,Bool.and_eq_true,everyEdge_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,pattern⟩,eq⟩ := h
  have ok : ∀ a, p.ok a = true := by intro a; cases a <;> assumption
  simp only [Plan.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨u,f,m⟩ := realize_projections (shapes := p.shapes) (turns := p.turns) lo
    (fun a => Shape.fits_of_check (ok a).1) (fun a => (ok a).2)
  refine ⟨u, fun e => physical f (p.views e), ⟨m.valid,m.ordered,m.above,m.apart,?_⟩,?_,?_⟩
  · intro e
    obtain ⟨L,r,aligned⟩ := m.views e.keep
    exact ⟨L,r,aligned.measured⟩
  · simpa only [looks_physical] using pattern
  · exact (common_physical m.rises t p.views).trans eq

end Audit592.Codes
#print axioms Audit592.Codes.Plan.realize
#print axioms Audit592.Codes.Exact.triangle
