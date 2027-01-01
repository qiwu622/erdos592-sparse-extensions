import CoordReverseExact
import CoordUniform

/-! 对任意奇长度，上界来自固定版本的正向覆盖，必要性来自单个逆扫证书。 -/
namespace Audit592.Coord
open Particion592.Reflejo

theorem word141_ok : Word word141 :=
  ((realizable_iff word141 15).mpr ⟨_,reverse_optimal.1,(Nat.le_of_eq reverse_optimal.2.2.1)⟩).1

theorem uniform_iff (D : Nat) :
    (∀ w, Word w → ∃ xs, valid w xs = true ∧ cost w xs ≤ D) ↔ 15 ≤ D := by
  constructor
  · intro h
    obtain ⟨xs,v,d⟩ := h word141 word141_ok
    exact Nat.le_trans (reverse_lower v).2 d
  · intro h w a
    obtain ⟨xs,v,d⟩ := uniform_upper w a
    exact ⟨xs,v,Nat.le_trans d h⟩

theorem realizable_uniform_iff (D : Nat) :
    (∀ w, Word w → realizable w D) ↔ 15 ≤ D := by
  rw [← uniform_iff]
  exact ⟨fun h w a => (realizable_iff w D).mp ⟨a,h w a⟩,
    fun h w a => ((realizable_iff w D).mpr (h w a)).2⟩

#print axioms uniform_iff
#print axioms realizable_uniform_iff
end Audit592.Coord
