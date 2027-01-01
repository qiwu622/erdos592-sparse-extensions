import OuterAudit
import ProofPaths

/-! 值引用检查。另将 592 项基线中不在新根传递闭包的所有模块列为禁止导入项。 -/
open Lean Audit592.ProofPaths Independent592 Audit592.Coord Audit592.Coord.Corner
open Audit592.Coord.Corner.Pass Audit592.SourceLanguage Audit592.SourceLanguage.OuterReduce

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
  let domains := #[11,12] ++ (Array.range 26).map (· + 15)
  let ds := domains.map fun n => ("Audit592.SourceLanguage.Combined.domain" ++ toString n).toName
  let hs := (Array.range 20).map fun n => ("Audit592.SourceLanguage.Heads.head" ++ toString n).toName
  let pos := #[``OuterProof.coord,``OuterProof.cheap,``reject_iff,``exact_three,``Pass.build,
    ``Pass.necessary,``top_hit,``scan_some,``on_mixed,``master_min,``GapReduce.verified,``GapReduce.excludes,``read_back,
    ``Outer.upper,``Outer.both_ends,``Outer.dLong,``Outer.eLong,``Outer.short,``Outer.cutShort,
    ``Outer.five,``EvenOne.bounded,``sufficient,``eliminated,``step_ok,``stable,
    ``rest,``productCase,``ProfileCover.simulate,``Threshold.together_iff,``realizable_iff,
    ``Particion592.Reflejo.por_perfil] ++ ds ++ hs
  let lift := #[``OuterProof.positive,``Threshold.Covers.positive,``Threshold.Covers.three,
    ``Threshold.Covers.forms,``Threshold.Covers.material,``Threshold.played,``Threshold.operation]
  let neg := #[``edge_necessary,``Audit592.Codes.Binary.dead1,``Audit592.Codes.Binary.dead2,
    ``Audit592.Codes.Binary.dead3,``Audit592.Codes.Binary.dead4]
  let old := #["Audit592.Coord.GapProof.coord","Audit592.Coord.GapProof.positive",
    "Audit592.SourceLanguage.GapReduce.on_hard","Audit592.SourceLanguage.Combined.domain5",
    "Audit592.SourceLanguage.Combined.domain6","Audit592.SourceLanguage.Combined.domain7",
    "Audit592.Coord.Outer31.bound","Audit592.Coord.reverse_lower"].map String.toName
  let roots : Array (Name × Array Name × Array Name) := #[
    (``OuterProof.triple,#[``OuterProof.classification,``classified_three] ++ pos ++ lift ++ neg,old),
    (``OuterProof.positive,pos ++ lift,neg ++ old),
    (``master_iff,#[``need_direct,``need_heads,``selection,``read_back,``step_ok,``stable,
      ``exclusive,``mix_seeds],neg ++ old ++ ds ++ hs),
    (``Outer.upper,#[``Outer.both_ends,``Outer.dLong,``Outer.eLong,``Outer.short,``Outer.cutShort,
      ``Outer.five,``EvenOne.bounded],neg ++ old ++ ds ++ hs ++ #[``master_min,``stable,``on_mixed])]
  let mut n : Nat := 0
  let mut k : Nat := 0
  for (src,yes,no) in roots do
    let s := fromValue env mods src
    for dst in yes do
      let some path := s.path? dst | throwError "缺少路径 {src} {dst}"
      unless validate env src dst path do throwError "路径错误 {src} {dst}"
      logInfo m!"OUTER_PATH {String.intercalate " -> " (path.map Name.toString)}"
      n := n + 1
    for dst in no do
      if (s.path? dst).isSome then throwError "不应有路径 {src} {dst}"
      logInfo m!"OUTER_ABSENT {src} {dst}"
      k := k + 1
    logInfo m!"OUTER_ROOT {src} visited={s.queue.size}"
  logInfo m!"OUTER_PATHS_OK modules={names.size} excluded={skipped.size} roots={roots.size} paths={n} absent={k}"
