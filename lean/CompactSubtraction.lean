import CompactSelection
import URestar
import UAplicar

/-! 可对照的相减版本，仅检查选中域，不导入 UFinal 或 UDirectas。 -/
namespace Audit592.SourceLanguage.Combined
open Particion592.Nucleo Particion592.Nucleo.Superior Particion592.Verificador
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

theorem profile_links : comprobarUnas columnas todosP todosS caminos := by decide +kernel
theorem chains : indices.all (fun i =>
    restar todosS (campo rangos (2*i+1)) (campo rangos (2*i)) catalog[i]!) := by decide +kernel

theorem selected_domains : ∀ q ∈ selected, Logrado maestro q := by
  intro q h
  obtain ⟨i,m,rfl⟩ := List.mem_map.mp h
  intro w hw hit
  apply Classical.byContradiction
  intro no
  have k := todos_los_perfiles base_nula todosA profile_links hw no
  have g := List.all_eq_true.mp chains i m
  exact Bool.false_ne_true ((sin_resto base_nula todasS k hw g).symm.trans hit)

#print axioms selected_domains
end Audit592.SourceLanguage.Combined
