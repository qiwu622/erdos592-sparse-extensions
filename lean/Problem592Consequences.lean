import Problem592Bridge
import ThreeTermArithmetic

/-! 将独立题面与原图谓词相连，并在任意宇宙使用三项判据。 -/
open Cardinal Ordinal
open scoped Cardinal Ordinal

namespace Independent592
universe u

theorem edge_form_iff_graph (α : Ordinal.{u}) : Ramsey α ↔ OrdinalCardinalRamsey α α 3 :=
  (edge_form_iff α).trans ⟨Erdos592.grafos_de_colores, Erdos592.colores_de_grafos⟩

theorem classification_on_graphs (β : Ordinal.{u}) (h : β.card ≤ ℵ₀) :
    OrdinalCardinalRamsey (ω ^ β) (ω ^ β) 3 ↔ Classified β :=
  (edge_form_iff_graph _).symm.trans (classification_on_edges β h)

theorem countable_three {x y z : Ordinal.{u}} (hx : x.card ≤ ℵ₀) (hy : y.card ≤ ℵ₀)
    (hz : z.card ≤ ℵ₀) : (ω ^ (ω ^ x + ω ^ y + ω ^ z)).card ≤ ℵ₀ := by
  apply Particion592.Modelos.potencia_numerable
  rw [card_add, Cardinal.add_le_aleph0, card_add, Cardinal.add_le_aleph0]
  exact ⟨⟨Particion592.Modelos.potencia_numerable hx, Particion592.Modelos.potencia_numerable hy⟩,
    Particion592.Modelos.potencia_numerable hz⟩

theorem three_terms_on_edges {x y z : Ordinal.{u}} (hy : y ≤ x) (hz : z ≤ y)
    (hx : x.card ≤ ℵ₀) (hyc : y.card ≤ ℵ₀) (hzc : z.card ≤ ℵ₀) :
    Ramsey (ω ^ (ω ^ (ω ^ x + ω ^ y + ω ^ z))) ↔
      (x = 0 ∨ ω ^ x = x) ∧ (y = 0 ∨ ω ^ y = y) ∧ (z = 0 ∨ ω ^ z = z) :=
  (classification_on_edges _ (countable_three hx hyc hzc)).trans (classified_three hy hz)

theorem three_terms_on_graphs {x y z : Ordinal.{u}} (hy : y ≤ x) (hz : z ≤ y)
    (hx : x.card ≤ ℵ₀) (hyc : y.card ≤ ℵ₀) (hzc : z.card ≤ ℵ₀) :
    OrdinalCardinalRamsey (ω ^ (ω ^ (ω ^ x + ω ^ y + ω ^ z)))
      (ω ^ (ω ^ (ω ^ x + ω ^ y + ω ^ z))) 3 ↔
      (x = 0 ∨ ω ^ x = x) ∧ (y = 0 ∨ ω ^ y = y) ∧ (z = 0 ∨ ω ^ z = z) :=
  (edge_form_iff_graph _).symm.trans (three_terms_on_edges hy hz hx hyc hzc)

end Independent592

#print axioms Independent592.edge_form_iff_graph
#print axioms Independent592.classification_on_graphs
#print axioms Independent592.countable_three
#print axioms Independent592.three_terms_on_edges
#print axioms Independent592.three_terms_on_graphs
