import SourceReading

/-! 因子列的有限模拟。模拟关系与具体编码分开，前者只查三种后继。 -/
namespace Audit592.SourceLanguage

structure Window where
  contains : Nat → Bool
  step : Nat → Nat → Nat

def Faithful (v : Window) (jump : Nat → Nat → Nat) : Prop :=
  ∀ q, v.contains q → ∀ x, 1 ≤ x → x ≤ 3 → v.step q x = jump q x

def runDFA (jump : Nat → Nat → Nat) : Nat → List Nat → Bool
  | q, [] => q.testBit 0
  | q, x::w => runDFA jump (jump q x) w

def allThree (p : Nat → Bool) := p 1 && p 2 && p 3

theorem allThree_spec {p : Nat → Bool} (h : allThree p) {x : Nat}
    (hx : 1 ≤ x ∧ x ≤ 3) : p x = true := by
  obtain ⟨h,h3⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  rcases (show x = 1 ∨ x = 2 ∨ x = 3 by omega) with rfl|rfl|rfl <;> assumption

def Window.sink (v : Window) := v.contains 0 && allThree (fun x => v.step 0 x == 0)

theorem sink_sound {v : Window} {jump : Nat → Nat → Nat} (hv : Faithful v jump)
    (hz : v.sink) {w : List Nat} (ha : Alphabet w) : runDFA jump 0 w = false := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp hz
  induction w with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨hx,hw⟩ := List.forall_mem_cons.mp ha
    rw [runDFA,← hv _ a _ hx.1 hx.2,eq_of_beq (allThree_spec b hx),ih hw]

structure FState where
  q : Nat
  b : Bool
  prev : Nat
  deriving DecidableEq, Repr

abbrev Graph := List FState

def FState.edge (s : FState) (c : Column) (v : Window) (g : Graph) (x : Nat) : Bool :=
  if c.take s.b s.prev x then g.contains ⟨v.step s.q x,!s.b,x⟩
  else v.step s.q x == 0

def FState.check (s : FState) (c : Column) (v : Window) (g : Graph) :=
  v.contains s.q && (s.q.testBit 0 == c.endOK s.b s.prev) && allThree (s.edge c v g)

def Column.verify (c : Column) (v : Window) (q : Nat) (g : Graph) :=
  g.contains ⟨q,c.start,0⟩ && g.all (·.check c v g)

theorem simulate {v : Window} {jump : Nat → Nat → Nat} (hv : Faithful v jump)
    (hz : v.sink) {g : Graph} {c : Column} (ok : g.all (·.check c v g) = true)
    {w : List Nat} (ha : Alphabet w) {s : FState} (hs : s ∈ g) :
    runDFA jump s.q w = c.read s.b s.prev w := by
  induction w generalizing s with
  | nil =>
    obtain ⟨h,_⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok s hs)
    exact eq_of_beq (Bool.and_eq_true_iff.mp h).2
  | cons x w ih =>
    obtain ⟨hx,hw⟩ := List.forall_mem_cons.mp ha
    obtain ⟨h,e⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok s hs)
    have step := allThree_spec e hx
    rw [runDFA,← hv _ (Bool.and_eq_true_iff.mp h).1 _ hx.1 hx.2,Column.read]
    unfold FState.edge at step
    cases a : c.take s.b s.prev x with
    | true =>
      simp only [a, ↓reduceIte] at step
      rw [Bool.true_and]
      exact ih hw (List.contains_iff_mem.mp step)
    | false =>
      simp [a] at step
      rw [step, sink_sound hv hz hw, Bool.false_and]

theorem Column.verified {v : Window} {jump : Nat → Nat → Nat} (hv : Faithful v jump)
    (hz : v.sink) {q : Nat} {g : Graph} {c : Column} (ok : c.verify v q g = true)
    {w : List Nat} (ha : Alphabet w) : runDFA jump q w = true ↔ c.holds w := by
  obtain ⟨hs,hg⟩ := Bool.and_eq_true_iff.mp ok
  exact (show runDFA jump q w = c.read c.start 0 w from
    simulate hv hz hg ha (List.contains_iff_mem.mp hs)) ▸ c.exact ha

#print axioms Column.verified
end Audit592.SourceLanguage
