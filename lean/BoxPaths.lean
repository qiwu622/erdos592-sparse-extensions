import BoxAudit
import ProofPaths

/-! 从三项分类与预算判据分别追踪证明值。预算分支在共用的两个已审计结点处
停止展开。禁用检查在三项分支是全闭包的，在预算分支只针对截断前的部分。 -/
open Lean Independent592 Audit592 Audit592.Coord Audit592.Coord.Mix Audit592.ProofPaths
namespace Audit592.Box.Audit

def old : Array Name :=
  #[``Particion592.Reflejo.por_perfil,``Particion592.Nucleo.aceptaP,
    ``Particion592.Nucleo.Testigo.bien,``Particion592.Nucleo.Testigo.resuelve,
    ``SourceLanguage.covered,``SourceLanguage.cover_product,
    ``Phase.twoWays,``Phase.toProgram,``Phase.realize,
    ``Tile.diagonal,``Tile.Complete.solo,``PhaseProof.triple_of] ++
  #["Audit592.MixCert.classification","Audit592.Coord.OuterProof.positive",
    "Audit592.Coord.GapProof.positive","Audit592.Coord.reverse_lower",
    "Audit592.PhaseProof.classification","Audit592.PhaseProof.products",
    "Audit592.PhaseProof.positive","Audit592.PhaseProof.triple",
    "Audit592.Box.triple_of_accepted","Audit592.Tile.products","Audit592.Tile.classification",
    "Audit592.Tile.triple","Audit592.Tile.positive","Audit592.Tile.roster"].map String.toName ++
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

/-- 在指定定理处切断后继边，保留到达该点的路径。 -/
def frontier (env : Environment) (mods : NameSet) (src : Name) (stop : Array Name) :
    Search := Id.run do
  let mut s : Search := ⟨(∅ : NameMap Name).insert src src, #[src]⟩
  let mut i := 0
  while i < s.queue.size do
    let n := s.queue[i]!
    i := i + 1
    if stop.contains n then continue
    let some decl := env.find? n | continue
    let some body := decl.value? (allowOpaque := true) | continue
    for m in body.getUsedConstants do
      if s.parent.contains m then continue
      let some u := origin env m | continue
      if !mods.contains u then continue
      s := ⟨s.parent.insert m n, s.queue.push m⟩
  return s

def report (env : Environment) (tag : String) (src : Name) (s : Search)
    (main need deny : Array Name) : Elab.Command.CommandElabM Unit := do
  let mut tree : NameMap Nat := (∅ : NameMap Nat).insert src 0
  let mut rows := #[s!"0\t0\t{src}"]
  let mut errors : Nat := 0
  let targets := main ++ need
  for dst in targets do
    let some path := s.path? dst | do
      if errors < 15 then logInfo m!"{tag} 缺少路径 {dst}"
      errors := errors+1
      continue
    unless path.head? == some src && path.getLast? == some dst do throwError "端点错误 {dst}"
    for a in path, b in path.drop 1 do
      if tree.contains b then continue
      let some i := tree.find? a | throwError "缺少上级 {a}"
      unless validate env a b [a,b] do throwError "引用不成立 {a} {b}"
      tree := tree.insert b rows.size
      rows := rows.push s!"{rows.size}\t{i}\t{b}"
  for dst in deny do
    if s.parent.contains dst then throwError "{tag} 意外依赖 {dst}"
  unless errors == 0 do throwError "{tag} 共缺少 {errors} 条路径"
  let save (ext : String) (ls : Array String) := IO.FS.writeFile (tag ++ ext)
    (String.intercalate "\n" ls.toList ++ "\n")
  save ".tsv" rows
  save ".targets" (main.map Name.toString)
  save ".absent" (deny.map Name.toString)
  logInfo m!"BOX_PATH_OK {tag} visited={s.queue.size} main={main.size} need={need.size} absent={deny.size} edges={rows.size-1}"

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
        #["PhasePositive","PhaseAudit","PhasePaths","SourceHeads","TileOrdinal","TileAudit","TilePaths"].contains name then
      throwError "不应出现的来源 {name}"
  let skipped ← IO.FS.lines "excluded.txt"
  for name in skipped do
    if env.header.moduleNames.contains name.toName then throwError "禁用模块 {name}"
  let needs ← IO.FS.lines "need.txt"
  let need ← Elab.Command.liftCoreM (entries env needs true)
  let avoids ← IO.FS.lines "avoid.txt"
  let skip ← Elab.Command.liftCoreM (entries env avoids false)
  unless need.size == 7125 && skip.size == 114 do throwError "来源数不符"
  let cut := #[``Gateway.row,``certificate_iff]
  let price := ``Gateway.list_threshold
  let full := ``Gateway.triple
  let low := frontier env mods price cut
  report env "price" price low (cost ++ cut ++ #[``list_exact,``list_iff])
    #[] (old ++ skip ++ #[full,``classification,``Gateway.result,``Gateway.accepted,``products,``MixCert.reduce,``Tile.head4])
  for n in cut do
    unless ordinal.contains n do throwError "未审计截断点 {n}"
    logInfo m!"BOX_CUT {n}"
  let high := fromValue env mods full
  report env "ordinal" full high ordinal need (old ++ skip ++ cost)
  logInfo m!"BOX_PATHS_OK modules={names.size-1} excluded={skipped.size}"
end Audit592.Box.Audit
