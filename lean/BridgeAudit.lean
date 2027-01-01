import SparseAudit
import PackEdgeCount
import BudgetThree

/-! 新增的声明，避免与基线及稀疏审计重复。 -/
open Lean Independent592 Independent592.FinitePower Particion592.Rangos
set_option maxHeartbeats 0 in
run_cmd do
  let targets := #[
    ``BudgetFusion.transversal, ``BudgetFusion.miss_group, ``BudgetFusion.blocks,
    ``split_power, ``avoid_columns, ``rank_preserve, ``BadAt.rank_cut, ``low_cap,
    ``cofinal_seq, ``rich_interval, ``rich_blocks, ``Capped.cofinal_red, ``limit_budget,
    ``principal_limit, ``principal_budget, ``principal_exception, ``three_any_budget,
    ``PackFinite.matrix_count, ``PackFinite.first_count, ``PackFinite.sparse_count,
    ``PackFinite.ends_count, ``PackFinite.term_count, ``PackFinite.count_shapes,
    ``PackFinite.big_iff, ``PackFinite.ramsey, ``PackFinite.canon_all,
    ``PackFinite.normalize, ``PackFinite.code_fits, ``PackFinite.upper,
    ``PackFinite.interleave, ``PackFinite.colour_bad, ``PackFinite.colour_forward,
    ``PackFinite.lower, ``PackFinite.family_iff, ``PackFinite.strong_iff,
    ``PackFinite.separates, ``PackFinite.overloaded, ``PackFinite.no_early,
    ``PackFinite.fence_triangle, ``PackFinite.fence_hits, ``PackFinite.fence_cap,
    ``PackFinite.budget_iff, ``PackFinite.copy_iff, ``PackFinite.small_no_budget,
    ``val_lt, ``val_strict, ``val_onto, ``at_bijective, ``coords_lt, ``back_lt, ``same_row,
    ``roundtrip, ``decoded_bad, ``within_iff, ``budget_model, ``budget_grid, ``budget_small,
    ``rows_of_edges, ``edges_of_forward, ``packing_iff, ``binomial_paths, ``step_closed,
    ``packing_formula]
  unless targets.toList.eraseDups.length == targets.size do throwError "目标重复"
  for t in targets do
    let used ← collectAxioms t
    for ax in used do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "额外公理 {t} {ax}"
    logInfo m!"BRIDGE_AXIOMS {t} {used}"
  logInfo m!"BRIDGE_AUDIT_OK {targets.size}"
#print Particion592.Rangos.LowRank
#print Independent592.FinitePower.Packing
#check Independent592.three_any_budget
#check Independent592.FinitePower.budget_grid
#check Independent592.FinitePower.packing_formula
