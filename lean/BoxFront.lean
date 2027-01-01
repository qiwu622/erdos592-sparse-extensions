import BoxDFA
import MixTrace

/-! 允许逐列、逐状态使用不同的包含极小集。反读时反向检查每一条实边。
行内不要求极小、互异或枚举全部可达集合，只要求保留一条成功读法。 -/
namespace Audit592.Box
open SourceLanguage Coord.Mix.Code

abbrev Front := List (List Nat)
def Safe (A : Front) (w : Text) := ∀ l ∈ A, May l w
def refines (A B : Front) := A.all (fun l => B.any (includes l))
def move (A : Front) (x : Nat) := A.map (fun l => advance l x)

theorem pull {A B : Front} {w : Text} (e : refines A B) (v : Safe B w) : Safe A w := by
  intro l m
  obtain ⟨t,k,r⟩ := List.any_eq_true.mp (List.all_eq_true.mp e _ m)
  exact liftMay r (v _ k)

theorem prepend {A : Front} {x : Nat} {w : Text} (v : Safe (move A x) w) :
    Safe A (x::w) :=
  fun l h => add (v _ (List.mem_map.mpr ⟨l,h,rfl⟩))

structure Chart where
  rows : Array Front
  out : Front

def Chart.get (c : Chart) (i : Nat) := c.rows[i]?.getD []

def direct (c : Chart) (d : DFA) (A : Front) :=
  decide (d.start < d.size) && refines A (c.get d.start) &&
  across (fun q =>
    (!(d.accept q) || refines (c.get q) c.out) &&
    triple (fun x =>
      let t := d.next q x
      decide (t < d.size) && refines (move (c.get q) x) (c.get t))) d.size

def mirror (c : Chart) (d : DFA) (A : Front) :=
  decide (d.start < d.size) && refines (c.get d.start) c.out &&
  across (fun q =>
    (!(d.accept q) || refines A (c.get q)) &&
    triple (fun x =>
      let t := d.next q x
      decide (t < d.size) && refines (move (c.get t) x) (c.get q))) d.size

variable {c : Chart} {d : DFA} {A : Front} {w z : Text}

theorem direct_sound (test : direct c d A) (ok : Alphabet w) (e : d.has w)
    (s : Safe c.out z) : Safe A (w++z) := by
  simp only [direct,Bool.and_eq_true,decide_eq_true_eq] at test
  suffices ∀ q, q<d.size → d.run q w → Safe (c.get q) (w++z) from
    pull test.1.2 (this _ test.1.1 e)
  clear e
  induction w with
  | nil =>
    intro q l k
    have r := (Bool.and_eq_true_iff.mp (across_at test.2 l)).1
    rw [DFA.run] at k
    exact pull (by simpa [k] using r) s
  | cons x w ih =>
    intro q l k
    obtain ⟨a,t⟩ := List.forall_mem_cons.mp ok
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp
      (choose (Bool.and_eq_true_iff.mp (across_at test.2 l)).2 a)
    exact prepend (pull v (ih t _ (of_decide_eq_true u) k))

theorem mirror_sound (test : mirror c d A) (ok : Alphabet w) (e : d.has w)
    (s : Safe c.out z) : Safe A (w.reverse++z) := by
  simp only [mirror,Bool.and_eq_true,decide_eq_true_eq] at test
  suffices ∀ q z, q<d.size → d.run q w → Safe (c.get q) z → Safe A (w.reverse++z) from
    this _ _ test.1.1 e (pull test.1.2 s)
  clear e s
  induction w with
  | nil =>
    intro q z l k h
    have r := (Bool.and_eq_true_iff.mp (across_at test.2 l)).1
    rw [DFA.run] at k
    exact pull (by simpa [k] using r) h
  | cons x w ih =>
    intro q z l k h
    obtain ⟨a,t⟩ := List.forall_mem_cons.mp ok
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp
      (choose (Bool.and_eq_true_iff.mp (across_at test.2 l)).2 a)
    simpa only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using
      ih t _ (x::z) (of_decide_eq_true u) k (prepend (pull v h))

end Audit592.Box
#print axioms Audit592.Box.direct_sound
#print axioms Audit592.Box.mirror_sound
