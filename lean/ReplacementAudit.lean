import FullAudit592
import ProofPaths

/-!
在隔离重建的环境外层执行。对合并审计本身没有引入新依赖。
模块名清单由已核验的重建计划生成。只有证明体或定义体中的常量引用算作一步。
-/
open Lean Audit592.ProofPaths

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
  let targets : Array (Name × List Nat) := #[
    (``Erdos592.erdos_592, [1,2,3,4]), (``Independent592.classification_on_edges, [1,2,3,4]),
    (``Independent592.three_terms_on_edges, [1,2,3,4]), (``erdos592_tres_terminos, [1,2,3]),
    (``Particion592.Rangos.negativo_tres, [1,2,3]), (``Particion592.Rangos.negativo_cuatro, [4]),
    (``erdos592_cobertura, [])]
  let mut count : Nat := 0
  for (src, wanted) in targets do
    let s := fromValue env mods src
    let mut found := []
    for i in [:4] do
      let dst := certs[i]!
      if let some path := s.path? dst then
        unless validate env src dst path do throwError "引用链失败 {src} {dst}"
        let mid := s!"Audit592.Codes.Intervals.noModel{i+1}".toName
        unless path.contains mid do throwError "缺少区间模型排除 {mid}"
        let chain := String.intercalate " -> " (path.map Name.toString)
        logInfo m!"PATH {i+1} {path.length - 1} {chain}"
        count := count + 1
        found := found ++ [i+1]
    logInfo m!"PATH_SET {src} {found} visited={s.queue.size}"
    unless found == wanted do throwError "与预期不符 {src} {wanted}"
  logInfo m!"REPLACEMENT_PATHS_OK modules={names.size} roots={targets.size} paths={count}"
