import CoordOuterPositive

/-! 同时核对一般组合定理、特定窗口、目录连接和三项分类。 -/
open Lean Audit592.Coord Audit592.Coord.Corner Audit592.SourceLanguage.OuterReduce
set_option maxHeartbeats 0 in
run_cmd do
  let targets := #[``Outer.short,``Outer.cutShort,``Outer.dLong,``Outer.eLong,
    ``Outer.deep_join,``Outer.two_case,``Outer.both_ends,``Outer.upper,``Outer.common,
    ``step_ok,``stable,``eliminated,``realize,``exclusive,``mix_seeds,
    ``need_direct,``need_heads,``selection,``minimum,``master_iff,``master_min,
    ``rest,``productCase,``on_mixed,``OuterProof.coord,``OuterProof.positive,
    ``OuterProof.classification,``OuterProof.triple,``Independent592.edge_necessary]
  unless targets.toList.eraseDups.length == targets.size do throwError "目标重复"
  for t in targets do
    let used ← collectAxioms t
    for ax in used do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "额外公理 {t} {ax}"
    logInfo m!"OUTER_AXIOMS {t} {used}"
  logInfo m!"OUTER_AUDIT_OK {targets.size}"
#print Independent592.Ramsey
#print Independent592.Classified
#check Audit592.Coord.OuterProof.classification
#check Audit592.Coord.OuterProof.triple
