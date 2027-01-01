import MixPositive

/-! 二十八个直接域不再依赖固定稿本的轮廓正确性定理。分别检查任意词、
任意指令、剩余产品等价、序数应用及全部单项路由。 -/
open Lean Independent592 Audit592 Audit592.Coord Audit592.Coord.Mix
set_option maxHeartbeats 0 in
run_cmd do
  let common := #[``stay,``turn,``build_segment,``compile_sound,``derive_iff,
    ``Code.step_sound,``Code.sound,``Graph.cover,``MixCert.route,``MixCert.routes,
    ``MixCert.directory,``MixCert.sharp,``MixCert.direct,``MixCert.direct_solo,
    ``MixCert.reduce,``MixCert.all_iff,``MixCert.product_solo,``MixCert.coord,
    ``MixCert.positive,``edge_necessary,``MixCert.classification,``MixCert.triple]
  let routes := (Array.range 157).map fun i => ("Audit592.MixCert.route" ++ toString i).toName
  let offers := (#[11,12] ++ (Array.range 26).map (· + 15)).map fun i =>
    ("Audit592.MixCert.offer" ++ toString i).toName
  let targets := common ++ routes ++ offers
  unless targets.toList.eraseDups.length == targets.size do throwError "目标名重复"
  for t in targets do
    let used ← collectAxioms t
    for a in used do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do
        throwError "发现额外公理 {t} {a}"
    logInfo m!"MIX_AXIOMS {t} {used}"
  logInfo m!"MIX_AUDIT_OK {targets.size}"
#print Independent592.Ramsey
#print Independent592.Classified
#check Audit592.MixCert.triple
