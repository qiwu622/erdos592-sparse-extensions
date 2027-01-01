import Lean
import CoordPlanes
import Coord141

/-! 只在 Colab 构建。输入文件由 scripts/coord_planes.py 产生。
按小端顺序递归拼接字节，每个平面只生成一个 Nat 字面量。 -/
namespace Audit592.Coord
open Lean Elab Term
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def planeBytes (b : ByteArray) (i n : Nat) : Nat :=
  if n ≤ 8 then
    (List.range n).foldr (fun j x => (x <<< 8) ||| b[i+j]!.toNat) 0
  else
    let k := n/2
    planeBytes b i k ||| (planeBytes b (i+k) (n-k) <<< (8*k))
termination_by n
decreasing_by all_goals omega

elab "inversePlanes%" : term => do
  let b ← IO.FS.readBinFile "reverse141.bin"
  let len := 292^3 / 8
  unless b.size == 5*len do throwError "位平面输入文件长度错误"
  let ns := (List.range 5).map fun j => mkRawNatLit (planeBytes b (len*j) len)
  return ns.foldr (fun x xs => mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) x xs)
    (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat))

noncomputable def reverseData : List Nat := inversePlanes%
noncomputable abbrev plane141 := checkPlane (pad word141) reverseData

theorem p_start : potential reverseData start = 18 := by decide +kernel
theorem p_end : potential reverseData ⟨⟨145,true⟩,⟨145,true⟩,⟨145,true⟩,0⟩ = 0 := by
  decide +kernel
#print axioms p_start
#print axioms p_end
end Audit592.Coord
