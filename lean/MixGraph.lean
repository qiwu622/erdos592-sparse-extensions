import MixTrace
import ProfileCover

/-! 一张表同时服务于三条带。每行给一个左状态、三个目标行、一个余任务集合。
闭包方向为「目标行所需的每个余任务都有来源」，不同带允许取不同来源。 -/
namespace Audit592.Coord.Mix.Graph
open SourceLanguage SourceLanguage.ProfileCover Code

def decode : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, a => (a &&& ((1 <<< 176)-1)) :: decode n (a >>> 176)
def tasks (r : Nat) := decode (width r) (r >>> 80)
def edge (v : Window) (s : Table) (r x : Nat) : Bool :=
  let j := field r x
  let t := s.get j
  decide (j<s.count) && (v.step (left r) x == left t) &&
    includes (advance (tasks r) x) (tasks t)

def validRow (v : Window) (s : Table) (i : Nat) :=
  let r := s.get i
  v.contains (left r) && (!(left r).testBit 0 || Code.finish (tasks r)) &&
    allThree (edge v s r)

def Closed (v : Window) (s : Table) : Prop := ∀ i, i<s.count → validRow v s i = true
def full (v : Window) (s : Table) := every (validRow v s) s.count

def initial (s : Table) (q i n : Nat) (t : Task) :=
  decide (i<s.count) && (left (s.get i) == q) && Fits n t &&
    includes (twice [n]) (tasks (s.get i))

variable {s : Table} {v : Window} {δ : Nat → Nat → Nat} {w : Word} {i q n : Nat} {t : Task}

theorem closed (h : full v s) : Closed v s :=
  fun _ e => every_spec h e

theorem follow (hv : Faithful v δ) (c : Closed v s) (a : Alphabet w) (b : i<s.count)
    (e : runDFA δ (left (s.get i)) w = true) : May (tasks (s.get i)) (w++[4,4]) := by
  induction w generalizing i with
  | nil =>
    have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (c i b)).1).2
    rw [runDFA] at e
    simp only [e,Bool.not_true,Bool.false_or] at ok
    exact Code.stop ok
  | cons x w ih =>
    obtain ⟨hx,hw⟩ := List.forall_mem_cons.mp a
    obtain ⟨p,h⟩ := Bool.and_eq_true_iff.mp (c i b)
    have d := allThree_spec h hx
    simp only [edge,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at d
    rw [runDFA,← hv _ (Bool.and_eq_true_iff.mp p).1 _ hx.1 hx.2,d.1.2] at e
    exact Code.add (liftMay d.2 (ih hw d.1.1 e))

theorem read (hv : Faithful v δ) (c : Closed v s) (a : Alphabet w)
    (e : runDFA δ q w = true) (u : initial s q i n t) : Reads t (pad w) := by
  simp only [initial,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at u
  rw [← u.1.1.2] at e
  exact Code.start u.1.2 u.2 (follow hv c a u.1.1.1 e)

structure Entry where
  atX : Nat
  atY : Nat
  atZ : Nat
  codeX : Nat
  codeY : Nat
  codeZ : Nat
  rules : List Rule

def triple (s : Table) (q D : Nat) (r : Entry) :=
  let t := compile r.rules false
  decide (r.rules.length ≤ D+1) && initial s q r.atX r.codeX t.x &&
    initial s q r.atY r.codeY t.y && initial s q r.atZ r.codeZ t.z

theorem cover {D : Nat} {r : Entry} (hv : Faithful v δ) (c : Closed v s)
    (k : triple s q D r) (a : Threshold.WordOK w) (e : runDFA δ q w = true) :
    ∃ xs, valid w xs = true ∧ cost w xs ≤ D := by
  simp only [triple,Bool.and_eq_true,decide_eq_true_eq] at k
  exact play a k.1.1.1 ⟨read hv c a.2 e k.1.1.2,read hv c a.2 e k.1.2,read hv c a.2 e k.2⟩

end Audit592.Coord.Mix.Graph
#print axioms Audit592.Coord.Mix.Graph.cover
