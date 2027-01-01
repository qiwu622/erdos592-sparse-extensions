import MixSpectrum
import MixBits

/-! 精确代价判定。旧稿的三份日记与可执行的二分递推给出相同答案。 -/
namespace Audit592.Coord.Mix.Greedy
open Particion592.Reflejo Threshold Corner Spectrum Inverse
variable {w : Word} {d : Nat}

theorem valid_iff_bit (hw : WordOK w) :
    (∃ s, valid w s = true ∧ cost w s = d) ↔ (solve w).testBit (d+1) = true :=
  (cost_iff hw).trans ((turns_iff hw).symm.trans (exact_solve hw).symm)

theorem readers_iff_bit (hw : WordOK w) :
    (∃ P : Perfil, P.numero=d+3 ∧ P.valido ∧ tres P w) ↔
    (solve w).testBit (d+1) = true :=
  (profile_iff hw).symm.trans (valid_iff_bit hw)

def reachable (w : Word) (D : Nat) : Bool :=
  let answer := solve w
  (List.range (D+1)).any fun i => answer.testBit (i+1)

theorem reachable_iff (hw : WordOK w) : reachable w d = true ↔ Solo w d := by
  simp only [reachable,List.any_eq_true]
  constructor
  · rintro ⟨j,l,m⟩
    obtain ⟨s,g,e⟩ := (valid_iff_bit hw).mpr m
    exact ⟨s,g,by rw [e]; exact Nat.le_of_lt_succ (List.mem_range.mp l)⟩
  rintro ⟨s,g,e⟩
  exact ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le e),(valid_iff_bit hw).mp ⟨s,g,rfl⟩⟩

theorem symmetry (hw : WordOK w) (n : Nat) :
    (solve w).testBit n = true ↔ (solve w.reverse).testBit n = true := by
  have a : WordOK w.reverse := by simpa [WordOK] using hw
  rw [exact_solve hw,exact_solve a,turns_iff hw,turns_iff a,reversed hw]

end Audit592.Coord.Mix.Greedy
#print axioms Audit592.Coord.Mix.Greedy.valid_iff_bit
#print axioms Audit592.Coord.Mix.Greedy.readers_iff_bit
#print axioms Audit592.Coord.Mix.Greedy.reachable_iff
#print axioms Audit592.Coord.Mix.Greedy.symmetry
