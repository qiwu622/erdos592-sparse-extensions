import CoordGapPositive
import CoordCutWitness
import CoordReverseExact

/-! 统一预算下，分别求解两个二值词与求共同角色表等价的精确范围。
最小统一常数只在此处接入长词下界。 -/
namespace Audit592.Coord.GapProof
open Corner Corner.Pass Threshold

def Separate (w : List Nat) (D : Nat) :=
  Solo (w.map (cut 2)) D ∧ Solo (w.map (cut 3)) D

theorem separate_all {w : List Nat} (hw : WordOK w) {D : Nat} (h : 3≤D) :
    Separate w D := by
  have aux (n) : Solo (w.map (cut n)) D := by
    obtain ⟨s,v,c⟩ := cut_solo hw n
    exact ⟨s,v,c.trans h⟩
  exact ⟨aux 2,aux 3⟩

theorem sharp (D : Nat) : Covers D ↔ 15 ≤ D := by
  constructor
  · intro p
    obtain ⟨s,v,c⟩ := (together_iff long_ok D).mp (p _ long_ok)
    exact (reverse_lower v).2.trans c
  intro h w hw
  obtain ⟨s,v,c⟩ := (together_iff hw 15).mp (coord w hw)
  exact (together_iff hw D).mpr ⟨s,v,c.trans h⟩

theorem independent_iff (D : Nat) :
    (∀ w, WordOK w → (Together w D ↔ Separate w D)) ↔ D≤2 ∨ 15≤D := by
  constructor
  · intro h
    by_cases c : D≤2
    · exact .inl c
    exact .inr ((sharp D).mp fun w hw => (h w hw).mpr (separate_all hw (by omega)))
  rintro (lo|hi) w hw
  · exact separate_two hw D lo
  exact ⟨fun _ => separate_all hw (by omega),fun _ => (sharp D).mpr hi w hw⟩

theorem extra (K : Nat) :
    (∀ w, WordOK w → ∀ D, Separate w D → Together w (D+K)) ↔ 12≤K := by
  constructor
  · intro h
    have a : Covers (3+K) := fun w hw => h w hw 3 (separate_all hw (by decide))
    have := (sharp _).mp a
    omega
  intro h w hw D e
  by_cases c : D≤2
  · obtain ⟨s,v,b⟩ := (together_iff hw D).mp ((separate_two hw D c).mpr e)
    exact (together_iff hw _).mpr ⟨s,v,by omega⟩
  exact (sharp _).mpr (by omega) w hw

end Audit592.Coord.GapProof
#print axioms Audit592.Coord.GapProof.independent_iff
#print axioms Audit592.Coord.GapProof.extra
