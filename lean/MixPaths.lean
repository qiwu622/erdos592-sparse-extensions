import MixAudit
import ProofPaths

/-! 沿声明值搜索。逐项确认分类、不经产品局部证书的归约及产品局部证明各自的依赖。 -/
open Lean Independent592 Audit592 Audit592.ProofPaths Audit592.Coord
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
  let profiles := (Array.range 157).map fun i => ("Audit592.MixCert.route" ++ toString i).toName
  let ids := #[11,12] ++ (Array.range 26).map (· + 15)
  let offers := ids.map fun i => ("Audit592.MixCert.offer" ++ toString i).toName
  let heads := (Array.range 20).map fun i => ("Audit592.SourceLanguage.Heads.head" ++ toString i).toName
  let direct := #[``MixCert.direct_solo,``MixCert.routes,``MixCert.direct,``MixCert.route,
    ``Mix.Graph.cover,``Mix.compile_sound,``Mix.build_segment,``Mix.stay,``Mix.turn,
    ``Mix.Code.step_sound,``Mix.Code.sound,``Mix.derive_iff,``SourceLanguage.ProfileCover.simulate]
  let basis := #[``MixCert.directory,``SourceLanguage.OuterReduce.sufficient,``Corner.Outer.upper]
  let red := #[``MixCert.reduce] ++ basis ++ direct
  let products := #[``MixCert.product_solo,``SourceLanguage.cover_product,``Particion592.Reflejo.por_perfil] ++ heads
  let pos := #[``MixCert.coord,``MixCert.all_iff,``Threshold.together_iff] ++ red ++ products
  let ord := #[``MixCert.positive,``Threshold.Covers.positive,``Threshold.Covers.three,
    ``Threshold.Covers.material,``Threshold.Covers.forms,``Threshold.operation]
  let neg := #[``edge_necessary,``Codes.Binary.dead1,``Codes.Binary.dead2,``Codes.Binary.dead3,``Codes.Binary.dead4]
  let old := #["Audit592.Coord.OuterProof.coord","Audit592.Coord.OuterProof.positive",
    "Audit592.Coord.GapProof.coord","Audit592.Coord.GapProof.positive",
    "Audit592.Coord.reverse_lower"].map String.toName ++
    ids.map (fun i => ("Audit592.SourceLanguage.Combined.domain" ++ toString i).toName)
  let roots : Array (Name × Array Name × Array Name) := #[
    (``MixCert.triple,#[``MixCert.classification,``classified_three] ++ pos ++ ord ++ neg ++ profiles ++ offers,old),
    (``MixCert.positive,pos ++ ord,neg ++ old),
    (``MixCert.all_iff,red ++ profiles ++ offers,neg ++ old ++ products ++ ord),
    (``MixCert.direct_solo,direct.extract 1 direct.size,neg ++ old ++ products ++ ord ++ basis),
    (``MixCert.product_solo,products.extract 1 products.size,neg ++ old ++ direct ++ basis)]
  let mut n : Nat := 0
  let mut k : Nat := 0
  for (src,yes,no) in roots do
    let s := fromValue env mods src
    for dst in yes do
      let some path := s.path? dst | throwError "缺少路径 {src} {dst}"
      unless validate env src dst path do throwError "路径错误 {src} {dst}"
      logInfo m!"MIX_PATH {String.intercalate " -> " (path.map Name.toString)}"
      n := n+1
    for dst in no do
      if (s.path? dst).isSome then throwError "意外依赖 {src} {dst}"
      logInfo m!"MIX_ABSENT {src} {dst}"
      k := k+1
    logInfo m!"MIX_ROOT {src} visited={s.queue.size}"
  logInfo m!"MIX_PATHS_OK modules={names.size} excluded={skipped.size} roots={roots.size} paths={n} absent={k}"
