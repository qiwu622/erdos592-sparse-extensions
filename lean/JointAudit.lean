import SourceOptimal
import Problem592Consequences

/-! 同时检查上游主定理、独立题面、正规形换算和任意宇宙的三项判据。 -/
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets := #[
    ``Audit592.SourceLanguage.Residual.exhaustive,
    ``Audit592.SourceLanguage.Residual.faithful,
    ``Audit592.SourceLanguage.Residual.residual_ok,
    ``Audit592.SourceLanguage.Residual.origin,
    ``Audit592.SourceLanguage.Residual.residual_shape,
    ``Audit592.SourceLanguage.Residual.solved,
    ``Audit592.SourceLanguage.Residual.reduce,
    ``Audit592.SourceLanguage.Residual.verified,
    ``Audit592.SourceLanguage.Checked.exact,
    ``Audit592.SourceLanguage.covered,
    ``Audit592.SourceLanguage.cover_product,
    ``Audit592.SourceLanguage.product11,
    ``Audit592.SourceLanguage.product12,
    ``Audit592.SourceLanguage.Heads.all11,
    ``Audit592.SourceLanguage.Heads.all12,
    ``Audit592.Coord.realizable_iff,
    ``Audit592.Coord.reverse_lower,
    ``Audit592.Coord.reverse_optimal,
    ``Audit592.Coord.Source.uniform_iff,
    ``Audit592.Coord.Source.realizable_uniform_iff,
    ``Audit592.Coord.Source.optimo,
    ``Audit592.Codes.Intervals.noModel1,
    ``Audit592.Codes.Intervals.noModel2,
    ``Audit592.Codes.Intervals.noModel3,
    ``Audit592.Codes.Intervals.noModel4,
    ``Audit592.SourceLanguage.Heads.head0,
    ``Audit592.SourceLanguage.Heads.head1,
    ``Audit592.SourceLanguage.Heads.head2,
    ``Audit592.SourceLanguage.Heads.head3,
    ``Audit592.SourceLanguage.Heads.head4,
    ``Audit592.SourceLanguage.Heads.head5,
    ``Audit592.SourceLanguage.Heads.head6,
    ``Audit592.SourceLanguage.Heads.head7,
    ``Audit592.SourceLanguage.Heads.head8,
    ``Audit592.SourceLanguage.Heads.head9,
    ``Audit592.SourceLanguage.Heads.head10,
    ``Audit592.SourceLanguage.Heads.head11,
    ``Audit592.SourceLanguage.Heads.head12,
    ``Audit592.SourceLanguage.Heads.head13,
    ``Audit592.SourceLanguage.Heads.head14,
    ``Audit592.SourceLanguage.Heads.head15,
    ``Audit592.SourceLanguage.Heads.head16,
    ``Audit592.SourceLanguage.Heads.head17,
    ``Audit592.SourceLanguage.Heads.head18,
    ``Audit592.SourceLanguage.Heads.head19,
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
