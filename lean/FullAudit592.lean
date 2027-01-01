import Auditoria592
import Problem592Consequences

/-! 同时检查上游主定理、独立题面、正规形换算和任意宇宙的三项判据。 -/
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets := #[
    ``Particion592.Nucleo.Superior.cubre_todas, ``Particion592.Nucleo.optimo,
    ``erdos592_cobertura, ``erdos592_cubo, ``erdos592_tres_terminos,
    ``Erdos592.erdos_592, ``Erdos592.todos_los_ordinales, ``Erdos592.enunciado_con_colores,
    ``Erdos592.clasificacion, ``Erdos592.tres_unidades, ``Erdos592.omega_mas_dos,
    ``Erdos592.epsilon_mas_dos, ``Independent592.edge_form_iff_bool,
    ``Independent592.expandedCNF_eq, ``Independent592.cantor_form_iff,
    ``Independent592.edge_form_iff, ``Independent592.classification_on_edges,
    ``Independent592.three_units, ``Independent592.omega_and_two,
    ``Independent592.epsilon_and_two, ``Independent592.classified_three,
    ``Independent592.edge_form_iff_graph, ``Independent592.classification_on_graphs,
    ``Independent592.countable_three, ``Independent592.three_terms_on_edges,
    ``Independent592.three_terms_on_graphs]
  for t in targets do
    let used ← collectAxioms t
    for ax in used do
      unless allowed.contains ax do throwError "未允许的公理 {ax}，定理 {t}"
    logInfo m!"AXIOMS {t} {used}"
  logInfo m!"AXIOM_AUDIT_OK {targets.size}"

#print Independent592.Ramsey
#print Independent592.expandedCNF
#print Independent592.Classified
#check Independent592.classification_on_edges
#check Independent592.three_terms_on_edges
#check Independent592.three_terms_on_graphs
