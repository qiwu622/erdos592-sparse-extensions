import PeakFive

/-! 同一目标独立复算。见证来自 CoordSmallAudit，不导入其闭包。 -/
namespace Audit592.Coord.PeakTable.PeakFive
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

def witness : List Move :=
 [(0,1),(1,1),(0,1),(1,2),(0,1),(2,1),(0,1),(2,2),(0,3),(2,1),
  (1,1),(2,2),(1,2),(0,1),(1,3),(2,2),(1,1),(2,1),(1,1),(0,1)]

theorem exact_cost :
    valid word witness = true ∧ witness.length = 20 ∧ cost word witness = 4 ∧
    ∀ xs, valid word xs = true → xs.length ≤ 20 ∧ 4 ≤ cost word xs := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro xs v
  have h := bound v
  change 3 < 27 - xs.length - 3 at h
  exact ⟨by omega,h⟩

theorem reject :
    closed (pad word) 6 (rows.setIfInBounds 0 ⟨start.strip,1,1⟩) = false ∧
    closed (pad word) 6 (rows.setIfInBounds 0 ⟨start.strip,0,0⟩) = false ∧
    closed (pad word) 6 (rows.setIfInBounds 0 ⟨start.strip,0,1048575⟩) = false ∧
    closed (pad word) 6 (rows.setIfInBounds 1 ⟨⟨⟨1,false⟩,⟨1,true⟩,⟨0,true⟩⟩,1,2097152⟩) = false ∧
    closed (pad word) 6 (rows.setIfInBounds 1 ⟨⟨⟨1,true⟩,⟨1,true⟩,⟨0,true⟩⟩,2,2097152⟩) = false ∧
    closed (pad word) 6 (rows.setIfInBounds 1 ⟨⟨⟨1,true⟩,⟨1,true⟩,⟨0,true⟩⟩,1,3145728⟩) = false ∧
    closed (pad word) 7 rows = false := by decide +kernel

#print axioms exact_cost
#print axioms reject
end Audit592.Coord.PeakTable.PeakFive
