import CoordSmall
namespace Audit592.Coord
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

def witness20 : List Move :=
 [(0,1),(1,1),(0,1),(1,2),(0,1),(2,1),(0,1),(2,2),(0,3),(2,1),
  (1,1),(2,2),(1,2),(0,1),(1,3),(2,2),(1,1),(2,1),(1,1),(0,1)]

theorem small_exact :
    valid small witness20 = true ∧ witness20.length = 20 ∧ cost small witness20 = 4 ∧
    ∀ xs, valid small xs = true → xs.length ≤ 20 ∧ 4 ≤ cost small xs := by
  refine ⟨?_,?_,?_,fun _ h => small_bound h⟩ <;> decide +kernel

theorem reject_edits :
    closed (pad small) 6 (rows5.setIfInBounds 0 ⟨start,1,1099512676353⟩) = false ∧
    closed (pad small) 6 (rows5.setIfInBounds 0 ⟨start,0,0⟩) = false ∧
    closed (pad small) 6 (rows5.setIfInBounds 1 ⟨start,0,0⟩) = false ∧
    closed (pad small) 6 (rows5.setIfInBounds 0 ⟨start,0,1048575⟩) = false := by
  decide +kernel

#print axioms small_exact
#print axioms reject_edits
end Audit592.Coord
