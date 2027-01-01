import UnifiedAudit
import ProofPaths

/-! 仅以声明值中的常量为边，核对新结论依赖的组合步骤及正向证明的使用范围。 -/
open Lean Audit592.ProofPaths Independent592 Particion592.Rangos Particion592.Rangos.BudgetRows

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let names ← IO.FS.lines "modules.txt"
  let mods := NameSet.ofList (names.toList.map String.toName)
  for name in names do
    unless env.header.moduleNames.contains name.toName do throwError "缺少模块 {name}"
  for name in ← IO.FS.lines "excluded.txt" do
    if env.header.moduleNames.contains name.toName then throwError "仍导入旧模块 {name}"
  let up := #[``Audit592.SourceLanguage.Combined.exhaustive,
    ``Audit592.SourceLanguage.Combined.sufficient,
    ``Audit592.SourceLanguage.ProfileCover.simulate]
  let down := #[``Audit592.Codes.Binary.dead1, ``Audit592.Codes.Binary.dead2,
    ``Audit592.Codes.Binary.dead3, ``Audit592.Codes.Binary.dead4]
  let fusion := #[``BudgetFusion.Scheme.common,``BudgetFusion.Scheme.shield,
    ``BudgetFusion.Scheme.simultaneous,``BudgetFusion.Scheme.many,``BudgetFusion.Scheme.rows,
    ``BudgetFusion.Table.extract,``BudgetFusion.Table.tasks,``BudgetFusion.split_available,
    ``BudgetFusion.combine_requests,``BudgetFusion.blocks,``BudgetFusion.transversal]
  let red := #[``Slices.red,``BudgetFusion.Table.fuse,``BudgetRows.jobs,``scales,``high_from_tail,
    ``Capped.red] ++ fusion
  let grid := #[``Slices.limit_template,``Slices.next_template,``BudgetObstructions.delay_hits,
    ``BudgetObstructions.fence_hits,``BudgetObstructions.fence_tri,``RecordGap.supply,
    ``BudgetObstructions.raise,``wide_iff,``stretch_iff,``third_thin,``third_mono]
  let cut := #[``BadAt.rank_cut,``rank_preserve,``Capped.cofinal_red,
    ``BudgetPivot.hits,``BudgetPivot.triangle,``bounded_grid,``low_min,``escaping_grid,
    ``split_template,``pivot_template,``all_limit_budget]
  let all := #[``budget_below_four,``FinitePower.budget_small,``successor_budget,
    ``budget_edges_iff] ++ cut ++ red ++ grid
  let uniform := #[``fixed_template,``principal_template,``Independent592.limit_template,
    ``successor_template,``BudgetReindex.bounded,``BudgetReindex.change,``budget_transfer,
    ``BudgetGap.transfer,``all_budget_reduction] ++ all
  let full := #[``forward_classification,``edge_via_layers,``forward_universal,``BudgetGap.ne_three,
    ``all_budget_reduction] ++ all
  let pairs : Array (Name × Bool × Bool × Array Name) := #[
    (``BudgetFusion.Table.fuse,false,false,fusion),
    (``BudgetPivot.cross_hits,false,false,#[``BudgetPivot.hits,``BudgetPivot.edge_cross,
      ``BudgetPivot.window_iff,``BudgetPivot.first_drop]),
    (``BudgetPivot.Mutations.counterexamples,false,false,#[``BudgetPivot.Mutations.check_ok,
      ``RecordGap.Mutations.up_ok,``BudgetPivot.triangle]),
    (``successor_budget,false,false,red ++ grid),
    (``limit_cofinal_iff,false,false,cut),
    (``all_budget_reduction,false,false,all),
    (``budget_counterexample,false,true,#[``forward_universal,``BudgetGap.ne_three] ++ all),
    (``universal_exists,false,false,uniform),
    (``universal_test,false,false,#[``universal_exists,``Universal.index,``by_index] ++ uniform),
    (``arbitrary_budget_explicit,true,true,full),
    (``budget_vs_unrestricted,true,true,full),
    (``common_classifier,true,true,#[``universal_exists,``Universal.index,``by_index,
      ``BudgetReindex.change,``fixed_template,``arbitrary_budget_bad] ++ full)]
  let mut n : Nat := 0
  let mut absent : Nat := 0
  for (src,positive,negative,required) in pairs do
    let s := fromValue env mods src
    for dst in up ++ down ++ required do
      let want := if up.contains dst then positive else if down.contains dst then negative else true
      let p := s.path? dst
      unless p.isSome == want do throwError "路径与预期不符 {src} {dst} {want}"
      if let some path := p then
        unless validate env src dst path do throwError "路径无效 {src} {dst}"
        logInfo m!"UNIFIED_PATH {String.intercalate " -> " (path.map Name.toString)}"
        n := n + 1
      else
        logInfo m!"UNIFIED_ABSENT {src} {dst}"
        absent := absent + 1
    logInfo m!"UNIFIED_ROOT {src} positive={positive} negative={negative} visited={s.queue.size}"
  logInfo m!"UNIFIED_PATHS_OK modules={names.size} roots={pairs.size} paths={n} absent={absent}"
