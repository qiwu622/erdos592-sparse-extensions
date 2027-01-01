import CoordBridge
import SourceExhaustive
import CoordReverseExact

/-! 使用来源分解和五个位平面，从两侧独立替换固定版的统一常数证明。 -/
namespace Audit592.Coord.Source
open Particion592 Particion592.Reflejo

theorem uniform_upper (w : List Nat) (a : Word w) :
    ∃ xs, valid w xs = true ∧ cost w xs ≤ 15 := by
  obtain ⟨p,b,k,y⟩ := Audit592.SourceLanguage.Residual.exhaustive w a.2 a.1
  exact (realizable_iff w 15).mp ⟨a,por_perfil a.1 b (by omega) y⟩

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

theorem optimo (D : Nat) :
    (∀ w, Nucleo.ternaria w → w.length % 2 = 1 → realizable w D) ↔ 15 ≤ D := by
  rw [← realizable_uniform_iff]
  exact ⟨fun h w a => h w a.2 a.1, fun h w t o => h w ⟨o,t⟩⟩

#print axioms uniform_upper
#print axioms uniform_iff
#print axioms realizable_uniform_iff
#print axioms optimo
end Audit592.Coord.Source
