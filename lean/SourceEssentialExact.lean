import SourceLiftExact
import SourceEssential

/-! 真实 maestro 的来源分类与固定 20 头不可删性。 -/
namespace Audit592.SourceLanguage.Residual.Lift
open Particion592.Nucleo Particion592.Nucleo.Superior

theorem master_image (a z : Nat) (bs : List Bool) (N : Nat) :
    (∃ w, Live maestro.salto w ∧ N ≤ w.length ∧ w.head? = some a ∧ w.getLast? = some z ∧
      sources false w = bs) ↔ Image a z bs :=
  all_endpoints (v := view) faithful lift_ok residual_ok a z bs N

theorem master_tail (select : Nat → Pattern → Prop) (N : Nat) :
    (∀ w, N ≤ w.length → Live maestro.salto w → CoveredBy select w) ↔
      ∀ z p, Roster z p → select z p :=
  tail_iff (v := view) faithful lift_ok residual_ok select N

#print axioms master_image
#print axioms master_tail
end Audit592.SourceLanguage.Residual.Lift
