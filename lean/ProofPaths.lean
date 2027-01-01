import Lean

/-!
只跟随声明的值中实际出现的常量。不会因为导入了某个模块或类型中出现某个
符号而添加边。队列按距离展开，给出最短引用路径。模块集合限定搜索范围。
-/
namespace Audit592.ProofPaths
open Lean

def origin (env : Environment) (n : Name) : Option Name := do
  let i ← env.getModuleIdxFor? n
  env.header.moduleNames[i.toNat]?

structure Search where
  parent : NameMap Name := {}
  queue : Array Name := #[]

def fromValue (env : Environment) (modules : NameSet) (src : Name) : Search := Id.run do
  let mut state : Search := ⟨(∅ : NameMap Name).insert src src, #[src]⟩
  let mut i := 0
  while i < state.queue.size do
    let n := state.queue[i]!
    i := i + 1
    let some decl := env.find? n | continue
    let some body := decl.value? (allowOpaque := true) | continue
    for m in body.getUsedConstants do
      if state.parent.contains m then continue
      let some modName := origin env m | continue
      if !modules.contains modName then continue
      state := ⟨state.parent.insert m n, state.queue.push m⟩
  return state

def Search.path? (s : Search) (dst : Name) : Option (List Name) := do
  let mut path := [dst]
  let mut n := dst
  for _ in [:s.queue.size] do
    let p ← s.parent.find? n
    if p == n then return path
    n := p
    path := p :: path
  none

/-- 重新读出路径上的证明体，逐边检查它确实是一条从 src 到 dst 的路径。 -/
def validate (env : Environment) (src dst : Name) (path : List Name) : Bool := Id.run do
  if path.head? != some src || path.getLast? != some dst then return false
  for a in path, b in path.drop 1 do
    let some info := env.find? a | return false
    let some body := info.value? (allowOpaque := true) | return false
    if !body.getUsedConstants.contains b then return false
  return true

end Audit592.ProofPaths
