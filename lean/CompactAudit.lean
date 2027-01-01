import CompactManifest
import SourceOptimal
import Problem592Consequences

/-! 同时检查上游主定理、独立题面、正规形换算和任意宇宙的三项判据。 -/
open Lean Audit592.Manifest
set_option maxHeartbeats 0 in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets := #[
    ``Audit592.SourceLanguage.Combined.exhaustive,
    ``Audit592.SourceLanguage.Combined.sufficient,
    ``Audit592.SourceLanguage.Combined.selected_total,
    ``Audit592.SourceLanguage.Combined.selected_domains,
    ``Audit592.SourceLanguage.Combined.selected_heads,
    ``Audit592.SourceLanguage.Combined.chosen_eq,
    ``Audit592.SourceLanguage.Combined.largeFaithful,
    ``Audit592.SourceLanguage.Combined.profile_links,
    ``Audit592.SourceLanguage.Combined.profile_sound,
    ``Audit592.SourceLanguage.Combined.from_profiles,
    ``Audit592.SourceLanguage.Combined.window_upper,
    ``Audit592.SourceLanguage.Combined.window_tests,
    ``Audit592.SourceLanguage.Combined.window_seeds,
    ``Audit592.SourceLanguage.Combined.checks,
    ``Audit592.SourceLanguage.Combined.master_attains,
    ``Audit592.SourceLanguage.Combined.master_selection,
    ``Audit592.SourceLanguage.Combined.master_minimal,
    ``Audit592.SourceLanguage.Combined.master_bound,
    ``Audit592.SourceLanguage.Combined.criterion,
    ``Audit592.SourceLanguage.Combined.cover,
    ``Audit592.SourceLanguage.Combined.row_sound,
    ``Audit592.SourceLanguage.ProfileCover.simulate,
    ``Audit592.SourceLanguage.ProfileCover.covered,
    ``Audit592.SourceLanguage.ProfileCover.piece,
    ``Audit592.SourceLanguage.ProfileCover.join,
    ``Audit592.SourceLanguage.ProfileCover.close,
    ``Audit592.SourceLanguage.Residual.reduce,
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
    ``Independent592.three_terms_on_graphs] ++ heads ++ domains ++ checks
  unless heads.size == 20 && domains.size == 39 && checks.size == 171 &&
      targets.toList.eraseDups.length == targets.size do throwError "清单数量或唯一性错误"
  let env ← getEnv
  for t in targets do
    unless env.contains t do throwError "缺少审计目标 {t}"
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
