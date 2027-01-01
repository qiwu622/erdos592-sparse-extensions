import Lean

/-! 只引用已有的低层已检声明。生成的证明项是具名常量，
不提取证明体、不添加公理、不改写已有模块。 -/
namespace Audit592.Tile
open Lean Elab Term

elab "table592% " m:ident n:ident : term => do
  let mod := m.getId
  let name := n.getId
  let key := Name.num (Name.str .anonymous "_private" ++ mod) 0 ++ name
  let env ← getEnv
  let some ci := env.find? key | throwError "找不到底层表定理 {key}"
  unless ci.isTheorem && ci.levelParams.isEmpty do throwError "不是无宇宙参数的定理 {key}"
  let some i := env.getModuleIdxFor? key | throwError "未导入 {key}"
  unless env.header.moduleNames[i.toNat]? == some mod do throwError "模块不匹配 {key}"
  pure (mkConst key)

end Audit592.Tile
