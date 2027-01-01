import LayerAudit
import RecordExact
import RecordMutations
import BudgetClassification

/-! 联合公理审计。这里只收录分层审计之后新加入的声明。 -/
open Lean Independent592 Particion592.Rangos
set_option maxHeartbeats 0 in
run_cmd do
  let targets := #[
    ``RecordGap.supply, ``RecordGap.escape_seen, ``RecordGap.Stable.between,
    ``RecordGap.Supply.chain, ``RecordGap.Supply.grid, ``RecordGap.supply_iff_grid,
    ``RecordGap.triangle, ``RecordGap.hits, ``RecordGap.neighbours,
    ``RecordGap.Mutations.up_ok, ``RecordGap.Mutations.check_ok,
    ``RecordGap.Mutations.counterexamples,
    ``Anclaje.grid_of_two, ``Anclaje.record_layers, ``Anclaje.many_rank,
    ``Anclaje.record_limit, ``Anclaje.bounded_endpoint, ``Anclaje.record_successor,
    ``record_at_limit, ``forward_universal, ``sparse_excludes,
    ``forward_classification, ``optimal_forward_iff, ``forward_failure, ``sparse_alternative,
    ``RowSelection.select, ``RowSelection.above, ``RowFree.simultaneous, ``RowFree.row_free,
    ``RowFree.preserve, ``Layers.cut, ``FiniteForward.cut,
    ``Capped.finite, ``enum_budget, ``budget_host, ``BadAt.robust,
    ``robust_iff, ``capped_iff, ``Avoiding.cut, ``optimal_all_cuts, ``budget_witness,
    ``BoundedForward.finite, ``BoundedForward.stabilize, ``BoundedForward.countable,
    ``Capped.red, ``BadAt.low_small, ``Escapes.proper, ``any_index_iff, ``monotone_budget,
    ``budget_edges_iff, ``budget_reduction, ``budget_classification, ``budget_exception,
    ``robust_classification, ``cuts_classification, ``sequence_classification,
    ``monotone_classification, ``three_budget]
  unless targets.toList.eraseDups.length == targets.size do throwError "目标重复"
  for t in targets do
    let used ← collectAxioms t
    for ax in used do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "额外公理 {t} {ax}"
    logInfo m!"SPARSE_AXIOMS {t} {used}"
  logInfo m!"SPARSE_AUDIT_OK {targets.size}"
#print Independent592.Within
#print Independent592.BudgetRamsey
#print Particion592.Rangos.ProperBudget
#check Independent592.forward_failure
#check Independent592.budget_exception
#check Independent592.three_budget
#check Independent592.sequence_classification
