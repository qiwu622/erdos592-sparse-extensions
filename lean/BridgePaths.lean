import BridgeAudit
import ProofPaths

/-! 在证明值上检查新判据如何使用旧分类，及两个无向边结果对原生证明的实际调用。 -/
open Lean Audit592.ProofPaths Independent592 Independent592.FinitePower Particion592.Rangos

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
    ``Audit592.SourceLanguage.Combined.sufficient, ``Audit592.SourceLanguage.ProfileCover.simulate]
  let down := #[``Audit592.Codes.Binary.dead1, ``Audit592.Codes.Binary.dead2,
    ``Audit592.Codes.Binary.dead3, ``Audit592.Codes.Binary.dead4]
  let cut := #[``BudgetFusion.transversal,``rank_preserve,``split_power,``avoid_columns]
  let cof := #[``BudgetFusion.blocks,``BudgetFusion.miss_group,``rich_interval,``rich_blocks,
    ``Capped.red,``BoundedForward.countable]
  let both := #[``low_cap,``BadAt.rank_cut,``Capped.cofinal_red,``budget_edges_iff] ++ cut ++ cof
  let pc := #[``limit_budget,``forward_classification,``principal_limit] ++ both
  let edge := #[``val_onto,``val_strict,``at_bijective,``decoded_bad,``PackFinite.hits_emb]
  let budget := #[``budget_model,``within_iff] ++ edge
  let pairs : Array (Name × Bool × Array Name) := #[
    (``BadAt.rank_cut,false,cut),
    (``Capped.cofinal_red,false,cof),
    (``limit_budget,false,both),
    (``principal_budget,true,pc),
    (``principal_exception,true,pc),
    (``three_any_budget,true,#[``classified_three] ++ pc),
    (``budget_grid,false,#[``PackFinite.budget_iff,``PackFinite.no_early,``PackFinite.overloaded,
      ``PackFinite.separates,``PackFinite.fence_hits,``PackFinite.fence_triangle,``PackFinite.fence_cap] ++ budget),
    (``budget_small,false,#[``PackFinite.small_no_budget,``PackFinite.upper] ++ budget),
    (``packing_formula,false,#[``packing_iff,``binomial_paths,``same_row,``PackFinite.lower,
      ``PackFinite.upper,``PackFinite.count_shapes,``PackFinite.interleave,``PackFinite.normalize,
      ``PackFinite.ramsey] ++ edge)]
  let mut n : Nat := 0
  let mut absent : Nat := 0
  for (src,usesBoth,required) in pairs do
    let s := fromValue env mods src
    for dst in up ++ down ++ required do
      let want := usesBoth || required.contains dst
      let p := s.path? dst
      unless p.isSome == want do throwError "路径与预期不符 {src} {dst} {want}"
      if let some path := p then
        unless validate env src dst path do throwError "路径无效 {src} {dst}"
        logInfo m!"BRIDGE_PATH {String.intercalate " -> " (path.map Name.toString)}"
        n := n + 1
      else
        logInfo m!"BRIDGE_ABSENT {src} {dst}"
        absent := absent + 1
    logInfo m!"BRIDGE_ROOT {src} classified={usesBoth} visited={s.queue.size}"
  logInfo m!"BRIDGE_PATHS_OK modules={names.size} roots={pairs.size} paths={n} absent={absent}"
