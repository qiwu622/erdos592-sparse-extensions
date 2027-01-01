import GapAudit
import ProofPaths

/-! 值引用检查。另将 592 项基线中不在新根传递闭包的所有模块列为禁止导入项。 -/
open Lean Audit592.ProofPaths Independent592 Audit592.Coord Audit592.Coord.Corner
open Audit592.Coord.Corner.Pass Audit592.SourceLanguage Audit592.SourceLanguage.GapReduce

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let names ← IO.FS.lines "modules.txt"
  let mods := NameSet.ofList (names.toList.map String.toName)
  for name in names do
    unless env.header.moduleNames.contains name.toName do throwError "缺少模块 {name}"
  let skipped ← IO.FS.lines "excluded.txt"
  for name in skipped do
    if env.header.moduleNames.contains name.toName then throwError "旧模块仍在 {name}"
  let domains := #[5,6,7,11,12] ++ (Array.range 26).map (· + 15)
  let ds := domains.map fun n => ("Audit592.SourceLanguage.Combined.domain" ++ toString n).toName
  let hs := (Array.range 20).map fun n => ("Audit592.SourceLanguage.Heads.head" ++ toString n).toName
  let pos := #[``GapProof.coord,``GapProof.cheap,``reject_iff,``exact_three,``Pass.build,
    ``Pass.necessary,``top_hit,``scan_some,``on_hard,``master_min,``verified,``excludes,``read_back,
    ``rest,``productCase,``ProfileCover.simulate,``Threshold.together_iff,``realizable_iff,
    ``Particion592.Reflejo.por_perfil] ++ ds ++ hs
  let lift := #[``GapProof.positive,``Threshold.Covers.positive,``Threshold.Covers.three,
    ``Threshold.Covers.forms,``Threshold.Covers.material,``Threshold.played,``Threshold.operation]
  let neg := #[``edge_necessary,``Audit592.Codes.Binary.dead1,``Audit592.Codes.Binary.dead2,
    ``Audit592.Codes.Binary.dead3,``Audit592.Codes.Binary.dead4]
  let sharp := #[``reverse_lower,``GapProof.sharp]
  let roots : Array (Name × Array Name × Array Name) := #[
    (``GapProof.triple,#[``GapProof.classification,``classified_three] ++ pos ++ lift ++ neg,sharp),
    (``GapProof.positive,pos ++ lift,neg ++ sharp),
    (``GapProof.extra,sharp ++ #[``GapProof.coord,``cut_solo,``separate_two],neg ++ lift),
    (``master_iff,#[``force_direct,``force_heads,``basis_iff,``read_back],neg ++ sharp ++ ds ++ hs)]
  let mut n : Nat := 0
  let mut k : Nat := 0
  for (src,yes,no) in roots do
    let s := fromValue env mods src
    for dst in yes do
      let some path := s.path? dst | throwError "缺少路径 {src} {dst}"
      unless validate env src dst path do throwError "路径错误 {src} {dst}"
      logInfo m!"GAP_PATH {String.intercalate " -> " (path.map Name.toString)}"
      n := n + 1
    for dst in no do
      if (s.path? dst).isSome then throwError "不应有路径 {src} {dst}"
      logInfo m!"GAP_ABSENT {src} {dst}"
      k := k + 1
    logInfo m!"GAP_ROOT {src} visited={s.queue.size}"
  logInfo m!"GAP_PATHS_OK modules={names.size} excluded={skipped.size} roots={roots.size} paths={n} absent={k}"
