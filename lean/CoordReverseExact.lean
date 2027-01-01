import CoordPotential
import CoordReverseCheck

/-! 此证明不导入 CoordNative、闭包表、正扫最优性或任意长度覆盖。 -/
namespace Audit592.Coord

private theorem complete_potential {s : State} {t : List Nat} (l : List Nat)
    (len : t.length = 145) (c : s.complete t = true) :
    potential l s = potential l ⟨⟨145,true⟩,⟨145,true⟩,⟨145,true⟩,0⟩ := by
  simp only [State.complete,Bool.and_eq_true,beq_iff_eq,len] at c
  obtain ⟨⟨⟨⟨⟨x,y⟩,z⟩,u⟩,v⟩,w⟩ := c
  simp only [potential,Cursor.code,x,y,z,u,v,w]

theorem reverse_lower {xs : List Move} (ok : valid word141 xs = true) :
    xs.length ≤ 417 ∧ 15 ≤ cost word141 xs := by
  obtain ⟨path,h⟩ := valid_walk ok
  have len : (pad word141).length = 145 := by simp [pad,witness_checked.1]
  have bound := plane_walk len checked_planes path
  rw [p_start,complete_potential reverseData len h,p_end,State.complete_level h,len] at bound
  rw [cost,len]; omega

theorem reverse_optimal :
    valid word141 witness417 = true ∧ witness417.length = 417 ∧ cost word141 witness417 = 15 ∧
    ∀ xs, valid word141 xs = true → xs.length ≤ 417 ∧ 15 ≤ cost word141 xs :=
  ⟨witness_checked.2.2.1,witness_checked.2.1,witness_checked.2.2.2,fun _ h => reverse_lower h⟩

#print axioms reverse_lower
#print axioms reverse_optimal
end Audit592.Coord
