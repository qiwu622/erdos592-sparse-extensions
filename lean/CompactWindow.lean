import CompactProfiles

namespace Audit592.SourceLanguage.Combined
open Particion592.Nucleo Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def expanded : Ventana :=
  let v : Ventana := ⟨15,⟨0,0,0⟩⟩
  let col := fun h => empaquetaFilas v.m (tam v.m) (recorte maestro v h)
  ⟨15,⟨col 1,col 2,col 3⟩⟩

noncomputable def largeView : Window := ⟨expanded.incluye, expanded.salto⟩

theorem largeFaithful : Faithful largeView maestro.salto :=
  fidedigna (A := maestro) (v := expanded) (by decide +kernel)

#print axioms largeFaithful
end Audit592.SourceLanguage.Combined
