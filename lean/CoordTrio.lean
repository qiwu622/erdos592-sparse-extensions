import Coordination

/-! 三个投影有各自的补边目标。区分动作合法性与目标词的字母条件。 -/
namespace Audit592.Coord

def TrioFits (u v w : List Nat) (s : List Move) : Prop :=
  legal 3 s = true ∧ fits 0 1 (pad u) (tape 0 1 s) = true ∧
  fits 0 2 (pad v) (tape 0 2 s) = true ∧ fits 1 2 (pad w) (tape 1 2 s) = true

def width (u v w : List Nat) := (pad u).length + (pad v).length + (pad w).length

def JointPlay (u v w : List Nat) (D : Nat) :=
  ∃ s, TrioFits u v w s ∧ width u v w ≤ s.length + D + 3

theorem TrioFits.of_valid {w s} (h : valid w s = true) : TrioFits w w w s := by
  simp only [valid,Bool.and_eq_true] at h
  exact ⟨h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

theorem TrioFits.valid_of {w s} (h : TrioFits w w w s) (o : w.length % 2 = 1)
    (r : ∀ i ∈ w, 1 ≤ i ∧ i ≤ 3) : valid w s = true := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨⟨⟨⟨⟨o,r⟩,h.1⟩,h.2.1⟩,h.2.2.1⟩,h.2.2.2⟩

end Audit592.Coord
