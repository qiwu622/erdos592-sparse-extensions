import PhaseAudit
import ProofPaths

/-! 对项目内的证明体做逐边复查。明确区分有局部头的无条件入口、
不含局部头的条件入口和只处理三份读带的精确判据。 -/
open Lean Independent592 Audit592 Audit592.Coord Audit592.Coord.Mix Audit592.ProofPaths

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let names ← IO.FS.lines "modules.txt"
  let mods := NameSet.ofList (names.toList.map String.toName)
  for name in names do
    unless env.header.moduleNames.contains name.toName do throwError "缺少模块 {name}"
  let skipped ← IO.FS.lines "excluded.txt"
  for name in skipped do
    if env.header.moduleNames.contains name.toName then throwError "禁用模块 {name}"
  let routes := (Array.range 157).map fun i => ("Audit592.MixCert.route" ++ toString i).toName
  let offers := (#[11,12] ++ (Array.range 26).map (· + 15)).map fun i =>
    ("Audit592.MixCert.offer" ++ toString i).toName
  let heads := (Array.range 20).map fun i => ("Audit592.SourceLanguage.Heads.head" ++ toString i).toName
  -- 单带左商同时用于 MixAttach 中的正向翻译和三带图的逐步验证。
  let shared := #[``derive_iff]
  let direct := #[``MixCert.direct_solo,``MixCert.routes,``MixCert.direct,``MixCert.route,
    ``Graph.cover,``Code.step_sound,``Code.sound,``SourceLanguage.ProfileCover.simulate]
  let red := #[``PhaseProof.coord_of,``MixCert.all_iff,``MixCert.reduce,``MixCert.directory,
    ``SourceLanguage.OuterReduce.sufficient,``Corner.Outer.upper,``Threshold.together_iff]
    ++ direct ++ shared ++ routes ++ offers
  let old := #[``Particion592.Reflejo.por_perfil] ++
    #["Audit592.MixCert.classification","Audit592.Coord.OuterProof.positive",
      "Audit592.Coord.GapProof.positive","Audit592.Coord.reverse_lower"].map String.toName
  let ord := #[``PhaseProof.positive_of,``Threshold.Covers.positive,``Threshold.Covers.three,
    ``Threshold.Covers.material,``Threshold.Covers.forms,``Threshold.operation,``classified_three]
  let neg := #[``edge_necessary,``Codes.Binary.dead1,``Codes.Binary.dead2,``Codes.Binary.dead3,``Codes.Binary.dead4]
  let play := #[``Mix.play,``compile_sound,``build_segment,``stay,``turn]
  let fromP := #[``Phase.twoWays,``Phase.realize,``Phase.toProgram,``Phase.readers,
    ``Phase.left,``Phase.right,``Phase.adjust,``Phase.phase]
  let loc := #[``PhaseProof.products,``SourceLanguage.cover_product] ++ fromP ++ heads
  let checked := #[``Box.products,``Box.Certificate.product,``Box.Certificate.solo,
    ``Box.RUP.unsat,``Box.RUP.spread_sound,``Box.factors,``Box.Evidence.correct,``Box.narrow_sound,
    ``Box.Link.valid,``Box.Plan.solo,``Box.journey_sound,``Box.direct_sound,``Box.mirror_sound]
  let both := #[``Phase.program_iff,``Phase.toProfile,``Phase.describe,``Phase.write,``Phase.toProgram,
    ``Spectrum.profile_iff,``Spectrum.compile_length,``Spectrum.compile_eq,``Inverse.extract,
    ``Greedy.valid_iff_bit,``Greedy.exact_solve,``Greedy.exact_bits,``Greedy.count_iff,
    ``Greedy.Path.perform,``Greedy.parse]
  let roots : Array (Name × Array Name × Array Name) := #[
    (``Greedy.readers_iff_bit,both ++ shared,old ++ heads ++ checked ++ direct ++ ord ++ neg),
    (``MixCert.all_iff,direct ++ shared ++ routes ++ offers,old ++ loc ++ checked ++ ord ++ neg),
    (``Box.triple_of_accepted,#[``PhaseProof.triple_of] ++ red ++ checked ++ play ++ ord ++ neg,old ++ loc),
    (``PhaseProof.triple,#[``PhaseProof.classification,``PhaseProof.positive] ++ red ++ play ++ loc ++ ord ++ neg,
      old ++ checked ++ #[``Greedy.parse,``Phase.write])]
  let mut n : Nat := 0
  let mut k : Nat := 0
  let mut faults : Nat := 0
  for (src,yes,no) in roots do
    let s := fromValue env mods src
    for dst in yes do
      let some path := s.path? dst | do
        logInfo m!"缺少路径 {src} {dst}"
        faults := faults+1
        continue
      unless validate env src dst path do throwError "路径错误 {src} {dst}"
      logInfo m!"PHASE_PATH {String.intercalate " -> " (path.map Name.toString)}"
      n := n+1
    for dst in no do
      if let some dep := s.path? dst then
        logInfo m!"意外依赖 {src} {dst} {dep}"
        faults := faults+1
        continue
      logInfo m!"PHASE_ABSENT {src} {dst}"
      k := k+1
    logInfo m!"PHASE_ROOT {src} visited={s.queue.size}"
  unless faults == 0 do throwError "路径检查失败 {faults} 项"
  logInfo m!"PHASE_PATHS_OK modules={names.size} excluded={skipped.size} roots={roots.size} paths={n} absent={k}"
