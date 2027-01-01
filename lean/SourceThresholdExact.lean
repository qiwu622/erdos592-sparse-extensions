import SourceLowerExact
import SourceThreshold

/-! 第 50 步双向残余中的完整长度分类。 -/
namespace Audit592.SourceLanguage.Residual.Lift
open Particion592.Nucleo Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

theorem samples_ok : samples.all (sampleOK view) = true := by decide +kernel

theorem certificate : VerifiedLengths view maestro.salto nodes :=
  ⟨faithful,residual_ok,lift_ok,lower_ok,samples_ok⟩

theorem master_length {z p} (m : Roster z p) (L : Nat) :
    ((∃ w, w.length = L ∧ Live maestro.salto w ∧ Reads z p w) ↔ Required L z p) ∧
    ((∃ w, w.length = L ∧ Exclusive maestro.salto z p w) ↔ Required L z p) :=
  certificate.exact_length m L

theorem master_level (L : Nat) (select : Nat → Pattern → Prop) :
    TotalAt maestro.salto L select ↔ ∀ z p, Roster z p → Required L z p → select z p :=
  certificate.level L select

theorem master_sharp (L : Nat) :
    (∀ select, TotalAt maestro.salto L select → ∀ z p, Roster z p → select z p) ↔
      L % 2 = 1 ∧ 25 ≤ L :=
  certificate.sharp L

#print axioms samples_ok
#print axioms master_length
#print axioms master_level
#print axioms master_sharp
end Audit592.SourceLanguage.Residual.Lift
