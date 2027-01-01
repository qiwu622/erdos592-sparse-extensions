import CoordGapRange

/-! 核对新入口及其特有的组合引理。 -/
open Lean Audit592.Coord Audit592.Coord.Corner Audit592.Coord.Corner.Pass
open Audit592.SourceLanguage.GapReduce
set_option maxHeartbeats 0 in
run_cmd do
  let targets := #[
    ``Threshold.together_iff, ``Threshold.schedules_iff, ``Threshold.Covers.material,
    ``Threshold.Covers.forms, ``Threshold.Covers.three, ``Threshold.Covers.positive,
    ``cost_formula, ``lower_and_peak, ``exact_two, ``separate_two, ``cut_solo,
    ``Pass.build, ``Pass.necessary, ``Pass.exact_three, ``shared_three, ``four_or_more,
    ``scan_some, ``top_hit, ``decision, ``read_back, ``impossible, ``excludes, ``verified,
    ``force_direct, ``force_heads, ``basis_iff, ``master_iff, ``master_min,
    ``rest, ``productCase, ``on_hard, ``GapProof.cheap, ``GapProof.coord,
    ``GapProof.positive, ``GapProof.classification, ``GapProof.triple, ``GapProof.sharp,
    ``GapProof.independent_iff, ``GapProof.extra, ``long_solo, ``reverse_lower,
    ``Independent592.edge_necessary]
  unless targets.toList.eraseDups.length == targets.size do throwError "目标重复"
  for t in targets do
    let used ← collectAxioms t
    for ax in used do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "额外公理 {t} {ax}"
    logInfo m!"GAP_AXIOMS {t} {used}"
  logInfo m!"GAP_AUDIT_OK {targets.size}"
#print Independent592.Ramsey
#print Independent592.Classified
#check Audit592.Coord.GapProof.classification
#check Audit592.Coord.GapProof.triple
