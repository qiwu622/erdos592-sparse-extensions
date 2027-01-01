import DirectData
import SourceHeads
import SourceResidualData
import UAplicar
import EspejoK
import CargarK

/-! 独立核对指定的 51 个起点。这里无需相减表或末端余语言序列。 -/
namespace Particion592.Nucleo.Generar
open Lean Elab Term
def directWindow : Entrada Expr := return mkApp2 (mkConst ``Ventana.mk) (← pqt) (← terna)
elab "directWindow% " path:str : term => leer path.getString directWindow
end Particion592.Nucleo.Generar

namespace Audit592.SourceLanguage.Direct
open Particion592 Particion592.Nucleo Particion592.Nucleo.Superior Particion592.Verificador
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def principal : Ventana := directWindow% "datos/U.ventana"
noncomputable def view : Window := ⟨principal.incluye,principal.salto⟩

theorem faithful : Faithful view maestro.salto := fidedigna (A := maestro) (v := principal) (by decide +kernel)
theorem sink : view.sink := by decide +kernel
theorem residual_ok : Residual.verify view Residual.nodes 3170 = true := by decide +kernel
theorem high : verify view rows required = true := by decide +kernel
theorem low : examples.all (uniqueWord view roster) = true := by decide +kernel

theorem roster_eq : roster.Nodup ∧ roster.length = 51 ∧ required.Nodup ∧ required.length = 47 ∧
    required = roster.filter (fun q => ![354,2490,2626,3094].contains q) := by decide +kernel

theorem master_selection (select : Nat → Prop) :
    Total maestro.salto roster select ↔ ∀ q ∈ required, select q :=
  criterion faithful sink low high select

theorem master_only (q : Nat) : (∃ w, Only maestro.salto roster q w) ↔ q ∈ required := by
  constructor
  · rintro ⟨w,_,a,o,k⟩
    obtain ⟨j,hj,m,b⟩ := (master_selection (· ∈ required)).mpr (fun _ h => h) _ a o
    rw [k _ hj] at b
    exact (eq_of_beq b) ▸ m
  · intro h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact ⟨_,unique_sound faithful sink (List.all_eq_true.mp low x hx)⟩

theorem residual_shape {w : List Nat} (a : ternaria w) (o : w.length % 2 = 1)
    (no : ¬ Cubre 15 w) (direct : ∀ q ∈ required, q ≠ 3170 → Logrado maestro q) :
    Residual.Shape w := by
  obtain ⟨q,hq,k⟩ := covered faithful high a o
  by_cases h : q = 3170
  · subst q; exact Residual.verified faithful residual_ok a k
  · rw [run_eq] at k
    exact (no (direct q hq h w a k)).elim

theorem solved {w : List Nat} (h : Residual.Handled w) : Cubre 15 w :=
  h.elim (cover_product Heads.all11) (cover_product Heads.all12)

theorem sufficient (direct : ∀ q ∈ required, q ≠ 3170 → Logrado maestro q) : Exhaustivo 15 := by
  intro w v o
  apply Classical.byContradiction
  intro no
  have a := residual_shape v o no direct
  have b := residual_shape (ternaria_vuelta v) (by simpa using o) (fun r => no r.girar) direct
  rcases Residual.reduce a b with h|h
  · exact no (solved h)
  · exact no (solved h).girar

#print axioms master_selection
#print axioms master_only
#print axioms sufficient
end Audit592.SourceLanguage.Direct
