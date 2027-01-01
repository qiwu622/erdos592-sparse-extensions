import CompactWindow
import ProfileCover

namespace Audit592.SourceLanguage.Combined
open Particion592.Nucleo Particion592.Nucleo.Superior Particion592.Verificador ProfileCover

theorem from_profiles (s : Table) (q links : Nat) (ok : Closed largeView s)
    (start : starts s (campo columnas.nombres) 1968 q links) : Logrado maestro q := by
  intro w hw hit
  rw [← run_eq] at hit
  obtain ⟨i,hi,e⟩ := ProfileCover.covered largeFaithful ok start hw hit
  rw [run_eq] at e
  exact profile_sound i hi w hw e

#print axioms from_profiles
end Audit592.SourceLanguage.Combined
