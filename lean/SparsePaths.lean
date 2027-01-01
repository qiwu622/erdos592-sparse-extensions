import SparseAudit
import ProofPaths

/-! 仅以声明值中的常量为边，核对新结论依赖的组合步骤及正向证明的使用范围。 -/
open Lean Audit592.ProofPaths Independent592 Particion592.Rangos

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
  let record := #[``RecordGap.supply, ``RecordGap.hits, ``RecordGap.triangle,
    ``Anclaje.record_layers, ``Anclaje.record_limit, ``Anclaje.record_successor,
    ``Anclaje.bounded_endpoint, ``LayerProof.layers_of_inadmissible, ``pattern_forward]
  let thinning := #[``RowSelection.select, ``RowFree.simultaneous, ``RowFree.preserve]
  let cap := #[``BadAt.robust, ``budget_host, ``capped_iff] ++ thinning
  let bound := #[``BoundedForward.countable, ``BoundedForward.finite, ``BoundedForward.stabilize,
    ``Capped.red, ``BadAt.low_small]
  let full := #[``not_three, ``forward_universal, ``edge_via_layers] ++ record
  let pairs : Array (Name × Bool × Bool × Array Name) := #[
    (``RecordGap.supply_iff_grid,false,false,#[``RecordGap.supply,``RecordGap.Supply.grid,
      ``RecordGap.Supply.chain,``RecordGap.escape_seen]),
    (``forward_universal,false,true,record),
    (``forward_classification,true,true,full),
    (``forward_failure,true,true,full),
    (``budget_reduction,false,false,#[``budget_edges_iff] ++ cap),
    (``robust_iff,false,false,#[``BadAt.robust,``budget_host] ++ thinning),
    (``any_index_iff,false,false,cap ++ bound),
    (``monotone_budget,false,false,cap ++ bound),
    (``budget_witness,false,true,#[``Layers.cut,``budget_host,``forward_universal] ++ thinning ++ record),
    (``cuts_classification,true,true,#[``Layers.cut] ++ thinning ++ full),
    (``budget_exception,true,true,#[``budget_edges_iff] ++ cap ++ full),
    (``three_budget,true,true,#[``budget_edges_iff,``classified_three] ++ cap ++ full),
    (``sequence_classification,true,true,#[``budget_edges_iff] ++ cap ++ bound ++ full),
    (``monotone_classification,true,true,#[``budget_edges_iff] ++ cap ++ bound ++ full)]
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
        logInfo m!"SPARSE_PATH {String.intercalate " -> " (path.map Name.toString)}"
        n := n + 1
      else
        logInfo m!"SPARSE_ABSENT {src} {dst}"
        absent := absent + 1
    logInfo m!"SPARSE_ROOT {src} positive={positive} negative={negative} visited={s.queue.size}"
  logInfo m!"SPARSE_PATHS_OK modules={names.size} roots={pairs.size} paths={n} absent={absent}"
