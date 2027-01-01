import CostLocal
import CoordReverseExact
import SourceHeadData
import ConCaso4

/-! 第四号头的统一上界在真实动作模型中也不可降低。 -/
namespace Audit592.Cost
open SourceLanguage SourceLanguage.Residual.Lift Coord
open Particion592.Nucleo Particion592.Verificador
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem four_upper : HeadD 15 1 p4 :=
  coveredD Heads.check4 (A := Caso4.universal) (R := Caso4.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Caso4.casoResuelto

theorem word_ok : Word word141 :=
  ((realizable_iff word141 15).mpr ⟨_,reverse_optimal.1,Nat.le_of_eq reverse_optimal.2.2.1⟩).1

theorem threshold141 (D : Nat) : Feasible D word141 ↔ 15 ≤ D := by
  constructor
  · rintro ⟨xs,v,h⟩
    exact Nat.le_trans (reverse_lower v).2 h
  · intro h
    exact ⟨_,reverse_optimal.1,by rw [reverse_optimal.2.2.1]; exact h⟩

def Uniform (D z : Nat) (p : Pattern) : Prop :=
  ∀ w, Word w → Reads z p w → Feasible D w

theorem to_uniform {D z p} (h : HeadD D z p) : Uniform D z p :=
  fun _ a m => feasible_of_cover a (head_reads h m)

theorem four_exact (D : Nat) : Uniform D 1 p4 ↔ 15 ≤ D := by
  constructor
  · intro h
    exact (threshold141 D).mp (h _ word_ok reads141)
  · intro h
    exact to_uniform fun us m => enlarge h (four_upper us m)

theorem four_profile_exact (D : Nat) : HeadD D 1 p4 ↔ 15 ≤ D :=
  ⟨fun a => (four_exact D).mp (to_uniform a),fun h us m => enlarge h (four_upper us m)⟩

#print axioms four_exact
#print axioms four_profile_exact
end Audit592.Cost
