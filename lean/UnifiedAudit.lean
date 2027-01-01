import BridgeAudit
import BudgetComplete
import BudgetMutations

/-! 只列本次新增的目标。与旧四份清单在外层脚本中复查互斥性。 -/
open Lean Independent592 Particion592.Rangos Particion592.Rangos.BudgetRows
set_option maxHeartbeats 0 in
run_cmd do
  let targets := #[
    ``BudgetFusion.Scheme.shield, ``BudgetFusion.Scheme.common, ``BudgetFusion.Scheme.simultaneous,
    ``BudgetFusion.Scheme.separate, ``BudgetFusion.split_join, ``BudgetFusion.Scheme.many,
    ``BudgetFusion.Scheme.rows, ``BudgetFusion.split_available, ``BudgetFusion.Requests.tasks,
    ``BudgetFusion.combine_requests, ``BudgetFusion.Table.divide_reach,
    ``BudgetFusion.Table.divide_rich, ``BudgetFusion.Table.ready, ``BudgetFusion.Table.tasks,
    ``BudgetFusion.Table.extract, ``BudgetFusion.Table.fuse,
    ``BudgetObstructions.cap_box, ``BudgetObstructions.raise, ``BudgetObstructions.delay_hits,
    ``BudgetObstructions.fence_tri, ``BudgetObstructions.fence_hits,
    ``BudgetPivot.triangle, ``BudgetPivot.hits, ``BudgetPivot.first_drop,
    ``BudgetPivot.window_iff, ``BudgetPivot.edge_iff, ``BudgetPivot.cross_triangle,
    ``BudgetPivot.edge_cross, ``BudgetPivot.cross_hits, ``BudgetPivot.Mutations.check_ok,
    ``BudgetPivot.Mutations.counterexamples,
    ``BudgetReindex.exists_first, ``BudgetReindex.first, ``BudgetReindex.valid,
    ``BudgetReindex.optimal, ``BudgetReindex.mono, ``BudgetReindex.bounded, ``BudgetReindex.change,
    ``unique_name, ``BudgetRows.reach, ``BudgetRows.jobs, ``high_from_tail, ``tail_from_high,
    ``scales, ``select_seq, ``Slices.abundance, ``Slices.inside, ``Slices.red, ``capped_of_lt,
    ``Template.build, ``Template.bad, ``escaping_grid, ``Slices.fail, ``Slices.limit_template,
    ``Slices.next_template, ``Slices.limit_blue, ``Slices.next_blue, ``qrow, ``rest_mono,
    ``in_rest, ``Bands.cofinal, ``Bands.by_le, ``stretch_iff, ``wide_iff, ``two_rest,
    ``third_mono, ``third_thin, ``successor_budget, ``successor_grid, ``successor_bad_iff,
    ``low_min, ``bounded_grid, ``pivot_template, ``pivot_bad, ``split_template, ``split_blue,
    ``all_limit_budget, ``limit_cofinal_iff, ``budget_below_four, ``BudgetGap.ne_three,
    ``all_budget_reduction, ``all_budget_cases, ``budget_counterexample, ``BudgetGap.transfer,
    ``budget_transfer, ``principal_template, ``Independent592.limit_template, ``successor_template,
    ``fixed_template, ``by_index, ``universal_exists, ``Universal.index, ``Universal.columns,
    ``universal_test, ``arbitrary_budget_bad, ``arbitrary_budget, ``budget_vs_unrestricted,
    ``arbitrary_budget_explicit, ``common_classifier]
  unless targets.toList.eraseDups.length == targets.size do throwError "目标重复"
  for t in targets do
    let used ← collectAxioms t
    for ax in used do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "额外公理 {t} {ax}"
    logInfo m!"UNIFIED_AXIOMS {t} {used}"
  logInfo m!"UNIFIED_AUDIT_OK {targets.size}"
#print Independent592.BudgetGap
#print Particion592.Rangos.BudgetRows.Stretch
#print Independent592.Universal
#check Independent592.all_budget_reduction
#check Independent592.arbitrary_budget_explicit
#check Independent592.common_classifier
