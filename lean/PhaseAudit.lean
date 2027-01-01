import PhaseDecision
import BoxOrdinal

/-! 三条路径分别审计。非条件分类、从已接受证书的归约、精确代价判定。
不准许编译器返回值作为公理。 -/
open Lean Independent592 Audit592 Audit592.Coord Audit592.Coord.Mix
set_option maxHeartbeats 0 in
run_cmd do
  let common := #[``MixCert.all_iff,``MixCert.reduce,``MixCert.direct_solo,
    ``MixCert.directory,``MixCert.routes,``Graph.cover,``compile_sound,``build_segment,
    ``Phase.phase,``Phase.adjust,``Phase.readers,``Phase.toProgram,``Phase.twoWays,
    ``Phase.describe,``Phase.write,``Phase.toProfile,``Phase.program_iff,``Phase.solo_iff,
    ``Inverse.parse,``Inverse.extract,``Inverse.exact_iff,
    ``Spectrum.compile_length,``Spectrum.turns_iff,``Spectrum.length_iff,``Spectrum.interval,
    ``Spectrum.profile_iff,``Spectrum.profile_length,``Spectrum.reversed,
    ``Greedy.parse,``Greedy.Path.perform,``Greedy.count_iff,``Greedy.alternatives,
    ``Greedy.exact_bits,``Greedy.exact_solve,``Greedy.valid_iff_bit,``Greedy.readers_iff_bit,
    ``Greedy.reachable_iff,``Greedy.symmetry,``PhaseProof.test_iff,``PhaseProof.full,``PhaseProof.witness,
    ``Box.factors,``Box.Link.valid,``Box.narrow_sound,``Box.direct_sound,``Box.mirror_sound,
    ``Box.journey_sound,``Box.Plan.solo,``Box.RUP.unsat,``Box.Evidence.correct,
    ``Box.Certificate.product,``Box.checkAll_sound,``Box.products,``Box.classification,``Box.triple_of_accepted,
    ``PhaseProof.products,``PhaseProof.coord_of,``PhaseProof.positive_of,``PhaseProof.triple_of,
    ``PhaseProof.coord,``PhaseProof.positive,``edge_necessary,``PhaseProof.classification,``PhaseProof.triple]
  let routes := (Array.range 157).map fun i => ("Audit592.MixCert.route" ++ toString i).toName
  let offers := (#[11,12] ++ (Array.range 26).map (· + 15)).map fun i =>
    ("Audit592.MixCert.offer" ++ toString i).toName
  let heads := (Array.range 20).map fun i => ("Audit592.SourceLanguage.Heads.head" ++ toString i).toName
  let targets := common ++ routes ++ offers ++ heads
  unless targets.toList.eraseDups.length == targets.size do throwError "目标名重复"
  let env ← getEnv
  for t in targets do
    let some (.thmInfo _) := env.find? t | throwError "缺少定理 {t}"
    let used ← collectAxioms t
    for a in used do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do
        throwError "发现额外公理 {t} {a}"
    logInfo m!"PHASE_AXIOMS {t} {used}"
  logInfo m!"PHASE_AUDIT_OK {targets.size}"
#print Independent592.Ramsey
#print Independent592.Classified
#check Audit592.PhaseProof.triple
#check Audit592.Box.triple_of_accepted
