import CoordOddBound

/-! 第一条精确分界。没有代价小于 2 的物理表。
代价 2 恰在某个奇位最大值的左邻或右邻不小于它时可达。 -/
namespace Audit592.Coord.Corner
open Threshold
variable {w : List Nat} {s : Moves}

def Adjacent (w : List Nat) : Prop := Right w ∨ Right w.reverse

theorem lower_and_peak (v : valid w s = true) :
    2 ≤ cost w s ∧ (cost w s ≤ 2 → Adjacent w) := by
  obtain ⟨p,m,q,rfl,f⟩ := get_frame v
  have t := f.inside
  have c := (cost_formula v).2
  by_cases d : 2 < cost w (p++m++q)
  · exact ⟨by omega,fun g => by omega⟩
  obtain ⟨l,g⟩ := f.orient v (by omega)
  refine ⟨by omega,fun _ => ?_⟩
  rcases g with o|o
  · exact .inl (f.right_peak v o)
  have r := valid_rev v
  rw [List.reverse_append,List.reverse_append,← List.append_assoc] at r
  exact .inr (f.rev.right_peak r o)

theorem exact_two (hw : WordOK w) :
    (∃ s, valid w s = true ∧ cost w s = 2) ↔ Adjacent w := by
  constructor
  · rintro ⟨s,v,e⟩
    exact (lower_and_peak v).2 (Nat.le_of_eq e)
  rintro (d|d)
  · exact cheap hw d
  obtain ⟨s,v,c⟩ := cheap (by simpa [WordOK] using hw) d
  have r := valid_rev v
  have y := (cost_rev _ _).trans c
  rw [List.reverse_reverse] at r y
  exact ⟨_,r,y⟩

theorem joint_two (hw : WordOK w) : Together w 2 ↔ Adjacent w := by
  rw [together_iff hw]
  constructor
  · rintro ⟨s,g,c⟩
    exact (lower_and_peak g).2 c
  intro h
  obtain ⟨s,v,c⟩ := (exact_two hw).mpr h
  exact ⟨_,v,Nat.le_of_eq c⟩

theorem harder (hw : WordOK w) :
    (∀ s, valid w s = true → 3 ≤ cost w s) ↔ ¬ Adjacent w := by
  constructor
  · intro f h
    obtain ⟨s,v,c⟩ := (exact_two hw).mpr h
    have := f s v
    omega
  intro n s v
  have y := mt (lower_and_peak v).2 n
  omega

end Audit592.Coord.Corner
#print axioms Audit592.Coord.Corner.lower_and_peak
#print axioms Audit592.Coord.Corner.exact_two
#print axioms Audit592.Coord.Corner.joint_two
#print axioms Audit592.Coord.Corner.harder
