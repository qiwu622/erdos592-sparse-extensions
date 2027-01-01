import CompactDomains
import SourceHeads
import Restar

namespace Audit592.SourceLanguage.Combined
open Residual.Lift Particion592 Particion592.Nucleo Particion592.Verificador

theorem selected_heads : ∀ z p, Roster z p → HeadCover z p := by
  rintro z p (⟨rfl,m⟩|⟨rfl,m⟩)
  · exact Heads.all11 p m
  · exact Heads.all12 p m

theorem exhaustive : Exhaustivo 15 := sufficient selected_domains selected_heads

#print axioms exhaustive
end Audit592.SourceLanguage.Combined
