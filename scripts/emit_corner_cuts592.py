"""仅转写两个长见证。有效性与代价由原生 Lean 内核通过归约检查。"""
from pathlib import Path
import json, hashlib
from corner_blocks592 import base,out,long_word,cut,check
src=out/'word141-cuts.json'
data=json.loads(src.read_text())
assert [x[:2] for x in data]==[[2,2],[3,3]]
dest=base/'lean/CoordCutWitness.lean'
text="""import CoordCutExact
import Coord141

/-! 141 字母样本上，两份彼此独立的高度记录。
由 scripts/emit_corner_cuts592.py 转写，仅使用内核归约。 -/
namespace Audit592.Coord.Corner
open Threshold
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
"""
for n,d,r in data:
    assert check(r,cut(long_word(),n))==d
    text+='\ndef path'+str(n)+' : List Move := [\n'
    text+=',\n'.join('  '+','.join(f'({i},{h})' for i,h in r[j:j+12]) for j in range(0,len(r),12))+']\n'
    text+=f"""
theorem path{n}_ok :
    valid (word141.map (cut {n})) path{n} = true ∧ cost (word141.map (cut {n})) path{n} = {d} := by
  decide +kernel
"""
text+="""
theorem long_solo :
    Solo (word141.map (cut 2)) 2 ∧ Solo (word141.map (cut 3)) 3 :=
  ⟨⟨_,path2_ok.1,Nat.le_of_eq path2_ok.2⟩,⟨_,path3_ok.1,Nat.le_of_eq path3_ok.2⟩⟩

theorem long_ok : WordOK word141 := (parts witness_checked.2.2.1).1

end Audit592.Coord.Corner
#print axioms Audit592.Coord.Corner.long_solo
#print axioms Audit592.Coord.Corner.long_ok
"""
dest.write_text(text)
for p in (src,dest):print(hashlib.sha256(p.read_bytes()).hexdigest(),p.relative_to(base))
