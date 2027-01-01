import CompactAudit
import ProofPaths

/-!
在隔离重建的环境外层执行。对合并审计本身没有引入新依赖。
模块名清单由已核验的重建计划生成。只有证明体或定义体中的常量引用算作一步。
-/
open Lean Audit592.ProofPaths Audit592.Manifest

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let names ← IO.FS.lines "modules.txt"
  let mods := NameSet.ofList (names.toList.map String.toName)
  for name in names do
    unless env.header.moduleNames.contains name.toName do throwError "缺少模块 {name}"
  let certs := #[``Audit592.Codes.Binary.dead1, ``Audit592.Codes.Binary.dead2,
    ``Audit592.Codes.Binary.dead3, ``Audit592.Codes.Binary.dead4]
  for i in [:4] do
    let oldModule := s!"Exclusion{i+1}".toName
    let oldProof := s!"Particion592.Cronologia.Caso{i+1}.imposible".toName
    if env.header.moduleNames.contains oldModule || env.contains oldProof then
      throwError "含原排除模块或原证明 {oldModule} {oldProof}"
    unless origin env certs[i]! == some (s!"ScanCert{i+1}".toName) do
      throwError "证书来源模块错误 {certs[i]!}"
    logInfo m!"EXCLUDED {oldModule} {oldProof}"
  for modName in ← IO.FS.lines "excluded.txt" do
    if env.header.moduleNames.contains modName.toName then throwError "仍导入 {modName}"
  for n in ["Audit592.SourceLanguage.Residual.exhaustive", "Audit592.SourceLanguage.Residual.residual_ok",
            "Particion592.Nucleo.Superior.cubre_todas", "Particion592.Nucleo.Superior.setenta",
            "Particion592.Nucleo.Superior.totalidad", "Particion592.Reflejo.Minimo.exacto",
            "Particion592.Reflejo.Minimo.cota_optima"] do
    if env.contains n.toName then throwError "旧证明仍在 {n}"
  for (d,n) in rows do
    let src := domain d
    let own := fromValue env mods src
    for dst in #[src] ++ blocks d n do
      unless origin env dst == some (s!"CompactCase{d}".toName) do throwError "模块错误 {dst}"
      let some path := own.path? dst | throwError "缺少局部路径 {src} {dst}"
      unless validate env src dst path do throwError "局部路径无效 {dst}"
    for dst in checks do
      unless (own.path? dst).isSome == (blocks d n).contains dst do throwError "跨域路径 {src} {dst}"
  let pos := #[``Audit592.SourceLanguage.Combined.exhaustive,
              ``Audit592.SourceLanguage.Combined.sufficient,
              ``Audit592.SourceLanguage.Combined.selected_domains,
              ``Audit592.SourceLanguage.Combined.selected_heads,
              ``Audit592.SourceLanguage.Combined.window_upper,
              ``Audit592.SourceLanguage.Combined.profile_links,
              ``Audit592.SourceLanguage.Combined.profile_sound,
              ``Audit592.SourceLanguage.Combined.from_profiles,
              ``Audit592.SourceLanguage.Combined.largeFaithful,
              ``Audit592.SourceLanguage.ProfileCover.covered,
              ``Audit592.SourceLanguage.ProfileCover.simulate] ++
             heads ++ domains ++ checks
  let lo := ``Audit592.Coord.reverse_lower
  let targets : Array (Name × List Nat × Bool × Bool) := #[
    (``Erdos592.erdos_592, [1,2,3,4], true, false),
    (``Independent592.classification_on_edges, [1,2,3,4], true, false),
    (``Independent592.three_terms_on_edges, [1,2,3,4], true, false),
    (``erdos592_tres_terminos, [1,2,3], true, false),
    (``Particion592.Rangos.negativo_tres, [1,2,3], false, false),
    (``Particion592.Rangos.negativo_cuatro, [4], false, false),
    (``erdos592_cobertura, [], true, false),
    (``Audit592.Coord.Source.optimo, [], true, true)]
  let mut count : Nat := 0
  for (src, wanted, upper, lower) in targets do
    let s := fromValue env mods src
    if (s.path? ``Audit592.SourceLanguage.Residual.verified).isSome then
      throwError "仍使用旧残余检查 {src}"
    for dst in certs ++ pos ++ #[lo] do
      let i := certs.idxOf dst + 1
      let need := if dst == lo then lower else if pos.contains dst then upper else wanted.contains i
      let path := s.path? dst
      unless path.isSome == need do throwError "引用与预期不符 {src} {dst} {need}"
      if let some chain := path then
        unless validate env src dst chain do throwError "路径无效 {src} {dst}"
        if certs.contains dst then
          unless chain.contains s!"Audit592.Codes.Intervals.noModel{i}".toName do
            throwError "未经过区间排除 {i}"
        if (src == ``Erdos592.erdos_592 && !checks.contains dst) || dst == lo then
          logInfo m!"PATH {chain.length - 1} {String.intercalate " -> " (chain.map Name.toString)}"
        count := count + 1
    logInfo m!"CHECKED {src} negative={wanted} upper={upper} lower={lower} visited={s.queue.size}"
  unless count == 1466 do throwError "路径数不符 {count}"
  logInfo m!"COMPACT_PATHS_OK modules={names.size} roots={targets.size} paths={count}"
