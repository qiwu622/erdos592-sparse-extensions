import CoordTwoCuts
import CoordSmallAudit

/-! 同一词的两个阈值各自都有低代价实现，不能由此推断存在共同的低代价角色表。 -/
namespace Audit592.Coord.Threshold
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

def lowerPlay : List Move :=
  [(0,3),(1,3),(0,1),(1,2),(0,2),(2,3),(0,1),(2,2),(0,2),(2,2),(0,1),
   (2,3),(1,1),(2,2),(1,2),(2,2),(1,1),(2,3),(1,2),(0,1),(1,3),(0,3)]

def upperPlay : List Move :=
  [(0,3),(1,3),(0,1),(1,1),(0,2),(2,3),(0,1),(2,1),(0,2),(2,1),(0,1),
   (1,1),(0,1),(1,1),(2,1),(1,2),(2,1),(1,1),(2,3),(1,3),(0,3)]

theorem checked :
    valid (small.map (cut 2)) lowerPlay = true ∧ cost (small.map (cut 2)) lowerPlay = 2 ∧
    valid (small.map (cut 3)) upperPlay = true ∧ cost (small.map (cut 3)) upperPlay = 3 :=
  by decide +kernel

theorem separate :
    (∀ n, n = 2 ∨ n = 3 → ∃ xs, valid (small.map (cut n)) xs = true ∧
      cost (small.map (cut n)) xs ≤ 3) ∧ (∀ D, Together small D ↔ 4 ≤ D) := by
  refine ⟨?_,?_⟩
  · rintro _ (rfl|rfl)
    · exact ⟨_,checked.1,Nat.le_trans (Nat.le_of_eq checked.2.1) (by decide)⟩
    exact ⟨_,checked.2.2.1,Nat.le_of_eq checked.2.2.2⟩
  intro D
  have ok : WordOK small := by
    constructor
    · rfl
    intro i hi
    simp only [small,List.mem_cons,List.not_mem_nil,or_false] at hi
    omega
  rw [together_iff ok]
  constructor
  · rintro ⟨_,v,h⟩
    exact Nat.le_trans (small_bound v).2 h
  intro h
  exact ⟨_,small_exact.1,Nat.le_trans (Nat.le_of_eq small_exact.2.2.1) h⟩
end Audit592.Coord.Threshold
#print axioms Audit592.Coord.Threshold.separate
