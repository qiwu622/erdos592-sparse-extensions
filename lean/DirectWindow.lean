import DirectMinimal
import SourceHeadBridge
import TableroK
import CargarK

/-! 从固定常量读取窗口，在主自动机上核验极小目录。无须相减表和第 50 步残余。 -/
namespace Particion592.Nucleo.Generar
open Lean Elab Term
def combinedWindow : Entrada Expr := return mkApp2 (mkConst ``Ventana.mk) (← pqt) (← terna)
elab "combinedWindow% " path:str : term => leer path.getString combinedWindow
end Particion592.Nucleo.Generar

namespace Audit592.SourceLanguage.Combined
open Residual.Lift Particion592.Nucleo Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def principal : Ventana := combinedWindow% "datos/U.ventana"
noncomputable def view : Window := ⟨principal.incluye, principal.salto⟩

theorem faithful : Faithful view maestro.salto :=
  fidedigna (A := maestro) (v := principal) (by decide +kernel)

theorem window_upper : verify view proofRows (catalog.take 41) := by decide +kernel
theorem window_tests : tests.all (test view catalog) := by decide +kernel
theorem window_seeds : keys.all (seedTest view catalog) := by decide +kernel

theorem checks : Checks view :=
  ⟨by decide +kernel,window_upper,by decide +kernel,by decide +kernel,by decide +kernel,
    window_tests,window_seeds⟩

theorem master_selection (s : List Nat) (t : HeadsList) :
    Selection maestro.salto s t ↔ (∃ a ∈ choices, a ⊆ s) ∧ keys ⊆ t :=
  select_iff faithful checks s t

theorem master_minimal (s : List Nat) (t : HeadsList) :
    Minimal maestro.salto s t ↔ (∃ a ∈ choices, a ⊆ s ∧ s ⊆ a) ∧ keys ⊆ t ∧ t ⊆ keys :=
  minimal_iff faithful checks s t

theorem master_bound {s : List Nat} {t : HeadsList} (h : Selection maestro.salto s t) :
    39 ≤ s.length ∧ 20 ≤ t.length ∧ 59 ≤ s.length + t.length := lower_bound faithful checks h

theorem master_attains {a} (m : a ∈ choices) :
    Minimal maestro.salto a keys ∧ a.length + keys.length = 59 := attains faithful checks m

#print axioms faithful
#print axioms checks
#print axioms master_selection
#print axioms master_minimal
#print axioms master_bound
#print axioms master_attains
end Audit592.SourceLanguage.Combined
