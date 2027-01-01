import Problem592Statement
import Cantor592
import Terminos592

/-! 把固定版本证明库的定理接到独立写出的题面。 -/

open Cardinal Ordinal
open scoped Cardinal Ordinal

namespace Independent592

universe u

theorem edge_form_iff (α : Ordinal.{u}) : Ramsey α ↔ Erdos592.por_colores α :=
  (edge_form_iff_bool α).trans (show BoolRamsey α ↔ Erdos592.por_colores α from Iff.rfl)

theorem classification_on_edges (β : Ordinal.{u}) (h : β.card ≤ ℵ₀) :
    Ramsey (ω ^ β) ↔ Classified β :=
  (edge_form_iff _).trans ((Erdos592.colores_y_cantor β h).trans (cantor_form_iff β))

theorem three_units : Ramsey (ω ^ (ω ^ (3 : Ordinal.{0}))) :=
  (edge_form_iff _).mpr Erdos592.tres_unidades

theorem omega_and_two : ¬ Ramsey (ω ^ (ω ^ ((ω : Ordinal.{0}) + 2))) :=
  fun h => Erdos592.omega_mas_dos ((edge_form_iff _).mp h)

theorem epsilon_and_two {e : Ordinal.{u}} (he : ω ^ e = e) (hc : e.card ≤ ℵ₀) :
    Ramsey (ω ^ (ω ^ (e + 2))) :=
  (edge_form_iff _).mpr (Erdos592.epsilon_mas_dos he hc)

end Independent592

#print Independent592.Classified
#check Independent592.classification_on_edges
#print axioms Independent592.edge_form_iff
#print axioms Independent592.classification_on_edges
#print axioms Independent592.three_units
#print axioms Independent592.omega_and_two
#print axioms Independent592.epsilon_and_two
