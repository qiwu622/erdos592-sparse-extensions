import CoordClosure
import Coord141

/-! 只在专属 Colab 编译。由 scripts/coord_large.py 在同目录写入 rows141.txt。
原生判定依赖编译器，单独标记。 -/
namespace Audit592.Coord
set_option maxRecDepth 8192
def unpackC (k : Nat) : Cursor := ⟨(k >>> 1) % 256,k % 2 == 1⟩
def unpackRow (v : Nat) : Entry :=
  ⟨⟨unpackC v,unpackC (v >>> 9),unpackC (v >>> 18),(v >>> 27) % 4⟩,
    (v >>> 29) % 32,v >>> 34⟩
def parseRows (raw : String) : Array Entry := Id.run do
  let mut result := #[]
  for line in raw.splitOn "\n" do
    if let some v := line.toNat? then result := result.push (unpackRow v)
  return result
def rows141 : Array Entry := parseRows (include_str "rows141.txt")
theorem native_closed : closed (pad word141) 17 rows141 = true := by native_decide
theorem native_optimal :
    valid word141 witness417 = true ∧ witness417.length = 417 ∧ cost word141 witness417 = 15 ∧
    ∀ xs, valid word141 xs = true → xs.length ≤ 417 ∧ 15 ≤ cost word141 xs := by
  refine ⟨witness_checked.2.2.1,witness_checked.2.1,witness_checked.2.2.2,?_⟩
  intro xs h
  obtain ⟨p,q⟩ := closed_bound native_closed h
  change xs.length + 17 < 435 at p
  exact ⟨by omega,q⟩
#print axioms native_closed
#print axioms native_optimal
end Audit592.Coord
