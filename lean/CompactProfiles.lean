import CompactSelection
import UAplicar

/-! 仅用单列头取得全部直接轮廓的语义，不依赖相减批次或范围表。 -/
namespace Audit592.SourceLanguage.Combined
open Particion592.Nucleo Particion592.Nucleo.Superior Particion592.Verificador
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def entries : Lote := ⟨1968, ⟨0, columnas.nombres, 0⟩⟩

theorem profile_links : comprobarUnas columnas todosP entries caminos := by decide +kernel

theorem profile_sound (i : Nat) (h : i < 1968) : Logrado maestro (campo columnas.nombres i) := by
  intro w hw hit
  apply Classical.byContradiction
  intro no
  exact Bool.false_ne_true ((todos_los_perfiles base_nula todosA profile_links hw no i h).symm.trans hit)

#print axioms profile_links
#print axioms profile_sound
end Audit592.SourceLanguage.Combined
