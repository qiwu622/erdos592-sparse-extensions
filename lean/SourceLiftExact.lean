import SourceLift
import SourceExhaustive

/-! 第 50 次相减后的真实自动机。四类端点由同一个带参数的右逆给出。 -/
namespace Audit592.SourceLanguage.Residual.Lift
open Particion592.Nucleo Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

theorem lift_ok : check view = true := by decide +kernel

theorem master_lift {z} (hz : z = 1 ∨ z = 2) (n bs) :
    Live maestro.salto (encode n z bs) ↔ Allowed z bs :=
  exact_lift (v := view) faithful lift_ok hz n bs

theorem master_projection {z} (hz : z = 1 ∨ z = 2) (bs) :
    (∃ w, Live maestro.salto w ∧ w.head? = some 1 ∧ w.getLast? = some z ∧ sources false w = bs) ↔
      Allowed z bs := projection (v := view) faithful lift_ok residual_ok hz bs

#print axioms lift_ok
#print axioms master_lift
#print axioms master_projection
end Audit592.SourceLanguage.Residual.Lift
