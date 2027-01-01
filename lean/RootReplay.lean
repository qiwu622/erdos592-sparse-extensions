import Lean.CoreM
import Lean.Replay

/-! 只取指定定理的类型和值的传递依赖，含互归纳块。
在空内核环境中逐声明重放。导入环境只用于读出声明，
不得从中补齐重放时缺失的依赖。 -/
open Lean

def collectRoots (env : Environment) (roots : Array Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut todo := roots ++ #[``String.ofList,``Char.ofNat,``Eq]
  let mut i := 0
  while i < todo.size do
    let n := todo[i]!
    i := i+1
    if cs.contains n then continue
    let some ci := env.find? n | throw <| IO.userError s!"missing {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unsafe or partial {n}"
    match ci with
    | .axiomInfo _ =>
      if ![``propext,``Classical.choice,``Quot.sound].contains n then
        throw <| IO.userError s!"unexpected axiom {n}"
      IO.println s!"AXIOM {n}"
    | .inductInfo j => todo := todo ++ j.all.toArray
    | .quotInfo _ => todo := todo ++ #[``Quot,``Quot.mk,``Quot.lift,``Quot.ind]
    | _ => pure ()
    cs := cs.insert n ci
    for dep in ci.getUsedConstantsAsSet do
      if !cs.contains dep then todo := todo.push dep
  return cs

unsafe def main (args : List String) : IO Unit := do
  let mod :: rest := args | throw <| IO.userError "expected module and theorem names"
  if rest.isEmpty then throw <| IO.userError "no roots"
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{module := mod.toName}] {} fun env => do
    let roots := rest.toArray.map String.toName
    for n in roots do
      let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"not a theorem {n}"
    let cs ← collectRoots env roots
    IO.println s!"CLOSURE {mod} {cs.size}"
    let fresh ← mkEmptyEnvironment
    let k ← fresh.toKernelEnv.replay cs
    for (n,ci) in cs.toList do
      let some value := k.find? n | throw <| IO.userError s!"not replayed {n}"
      if value.type != ci.type then throw <| IO.userError s!"different type {n}"
    for n in roots do
      let some (.thmInfo r) := k.find? n | throw <| IO.userError s!"invalid root {n}"
      let some (.thmInfo s) := env.find? n | throw <| IO.userError s!"missing root {n}"
      if r.value != s.value then throw <| IO.userError s!"different value {n}"
      IO.println s!"ROOT_OK {n}"
    IO.println s!"ROOT_REPLAY_OK {mod} {roots.size} {cs.size}"
