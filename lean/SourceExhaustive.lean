import SourceHeads
import SourceResidualData
import UDirectas
import AgotarK
import CargarK

/-! 用前五十步残余和双向来源分解证明全覆盖。 -/
namespace Particion592.Nucleo.Generar
open Lean Elab Term
def sourceWindow : Entrada Expr := return mkApp2 (mkConst ``Ventana.mk) (← pqt) (← terna)
elab "sourceWindow% " path:str : term => leer path.getString sourceWindow
end Particion592.Nucleo.Generar

namespace Audit592.SourceLanguage.Residual
open Particion592 Particion592.Nucleo Particion592.Nucleo.Superior Particion592.Verificador
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def principal : Ventana := sourceWindow% "datos/U.ventana"
noncomputable def view : Window := ⟨principal.incluye,principal.salto⟩

theorem faithful : Fidedigna principal maestro := fidedigna (by decide +kernel)
theorem residual_ok : verify view nodes 3170 = true := by decide +kernel
theorem origin : resto Final.p 50 = 3170 := by decide +kernel

theorem residual_shape {w : List Nat} (v : ternaria w) (o : w.length % 2 = 1)
    (no : ¬ Cubre 15 w) : Shape w := by
  have a := subsiste serieFinal (by decide +kernel) casosDirectos faithful
    (by decide +kernel) (by decide +kernel) v o no (Nat.le_refl _)
  rw [origin] at a
  exact verified (v := view) (jump := maestro.salto) faithful residual_ok v (by rw [run_eq]; exact a)

theorem solved {w : List Nat} (h : Handled w) : Cubre 15 w :=
  h.elim (cover_product Heads.all11) (cover_product Heads.all12)

theorem exhaustive : Exhaustivo 15 := by
  intro w v o
  apply Classical.byContradiction
  intro no
  have a := residual_shape v o no
  have b := residual_shape (ternaria_vuelta v) (by simpa using o) (fun r => no r.girar)
  rcases reduce a b with h|h
  · exact no (solved h)
  · exact no (solved h).girar

#print axioms residual_ok
#print axioms exhaustive
end Audit592.SourceLanguage.Residual
