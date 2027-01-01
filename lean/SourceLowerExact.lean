import SourceLength
import SourceEssentialExact

namespace Audit592.SourceLanguage.Residual.Lift
open Particion592.Nucleo Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

theorem lower_ok : lowerOK view = true := by decide +kernel

theorem master_minimum {w z p} (h : Live maestro.salto w) (a : Reads z p w) :
    threshold z p ≤ w.length := reading_lower (v := view) faithful residual_ok lower_ok h a

#print axioms lower_ok
#print axioms master_minimum
end Audit592.SourceLanguage.Residual.Lift
