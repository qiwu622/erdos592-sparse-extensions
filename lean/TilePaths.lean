import TileAudit
import ProofPaths

/-! 对固定依赖闭包做可达性审计。保存由同一个根出发的树，
对所选路径直接重读每一条边，分支之间复用已经检查过的边。 -/
open Lean Independent592 Audit592 Audit592.Coord Audit592.Coord.Mix Audit592.ProofPaths
namespace Audit592.Tile.Audit

def old : Array Name :=
  #[``Particion592.Reflejo.por_perfil,``Particion592.Nucleo.aceptaP,
    ``Particion592.Nucleo.Testigo.bien,``Particion592.Nucleo.Testigo.resuelve,
    ``SourceLanguage.covered,``SourceLanguage.cover_product,
    ``Phase.twoWays,``Phase.toProgram,``Phase.realize,
    ``PhaseProof.positive_of,``PhaseProof.classification_of,``PhaseProof.triple_of] ++
  #["Audit592.MixCert.classification","Audit592.Coord.OuterProof.positive",
    "Audit592.Coord.GapProof.positive","Audit592.Coord.reverse_lower",
    "Audit592.PhaseProof.classification","Audit592.PhaseProof.products",
    "Audit592.PhaseProof.positive","Audit592.PhaseProof.triple",
    "Audit592.Box.classification","Audit592.Box.triple_of_accepted"].map String.toName ++
  indexes "Audit592.SourceLanguage.Heads.head" "" ++
  indexes "Particion592.Nucleo.Caso" ".casoResuelto"

def entries (env : Environment) (lines : Array String) (hidden : Bool) : CoreM (Array Name) := do
  let mut ns := #[]
  let mut used : NameSet := {}
  for line in lines do
    let [m,n] := line.splitOn " " | throwError "坏清单 {line}"
    let modName := m.toName
    let full := if hidden then
        Name.num (Name.str .anonymous "_private" ++ modName) 0 ++ n.toName
      else n.toName
    let some (.thmInfo _) := env.find? full | throwError "源定理不存在 {line}"
    unless origin env full == some modName do throwError "源模块不符 {line}"
    if used.contains full then throwError "清单内有重复 {full}"
    used := used.insert full
    ns := ns.push full
  return ns

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let names ← IO.FS.lines "modules.txt"
  let here ← getMainModule
  unless names.contains here.toString do throwError "未列本模块 {here}"
  let mods := NameSet.ofList ((names.filter (· != here.toString)).toList.map String.toName)
  for name in names do
    if name.toName == here then continue
    unless env.header.moduleNames.contains name.toName do throwError "缺少模块 {name}"
    if name.startsWith "ConCaso" || name.startsWith "LigaCaso" ||
        #["PhasePositive","PhaseAudit","PhasePaths","SourceHeads","BoxOrdinal"].contains name then
      throwError "不应出现的来源 {name}"
  let skipped ← IO.FS.lines "excluded.txt"
  for name in skipped do
    if env.header.moduleNames.contains name.toName then throwError "禁用模块 {name}"
  let needs ← IO.FS.lines "need.txt"
  let need ← Elab.Command.liftCoreM (entries env needs true)
  let avoids ← IO.FS.lines "avoid.txt"
  let skip ← Elab.Command.liftCoreM (entries env avoids false)
  unless need.size == 7125 && skip.size == 114 do throwError "来源数不符"
  let src := ``Tile.triple
  let s := fromValue env mods src
  let mut tree : NameMap Nat := (∅ : NameMap Nat).insert src 0
  let mut rows := #[s!"0\t0\t{src}"]
  let mut errors : Nat := 0
  let targets := mainTargets ++ need
  for dst in targets do
    let some path := s.path? dst | do
      if errors < 8 then logInfo m!"缺少路径 {dst}"
      errors := errors+1
      continue
    unless path.head? == some src && path.getLast? == some dst do throwError "端点错误 {dst}"
    for a in path, b in path.drop 1 do
      if tree.contains b then continue
      let some i := tree.find? a | throwError "缺少上级 {a}"
      unless validate env a b [a,b] do throwError "引用不成立 {a} {b}"
      tree := tree.insert b rows.size
      rows := rows.push s!"{rows.size}\t{i}\t{b}"
    if mainTargets.contains dst then
      logInfo m!"TILE_PATH {String.intercalate " -> " (path.map Name.toString)}"
  for dst in old ++ skip do
    if s.parent.contains dst then throwError "意外依赖 {dst}"
    logInfo m!"TILE_ABSENT {dst}"
  unless errors == 0 do throwError "共缺少 {errors} 条路径"
  IO.FS.writeFile "tree.tsv" (String.intercalate "\n" rows.toList ++ "\n")
  logInfo m!"TILE_PATHS_OK modules={names.size-1} excluded={skipped.size} visited={s.queue.size} targets={targets.size} absent={old.size+skip.size} edges={rows.size-1}"
end Audit592.Tile.Audit
