"""只转写源数据，所有投影由 Lean 重算。"""
from pathlib import Path
from coordination import check

root = Path(__file__).resolve().parents[1]
lines = (root/'sources/joa-ejemplo15.txt').read_text().splitlines()
n,x,y = lines[0].split()
w = ''.join(a+b for a,b in zip(x,y))+x[-1]
actions = lines[4].split()
assert w[::2]==x and w[1::2]==y and len(w)==int(n)==141
assert check(w,actions)==15
moves = [(ord(a)-65,int(h)) for a,h in actions]
def literal(xs):
    return '[\n'+',\n'.join('  '+', '.join(map(str,xs[i:i+12])) for i in range(0,len(xs),12))+']'
(root/'lean/Coord141.lean').write_text(f'''import Coordination
/-! 由 scripts/emit_coord.py 转写 sources/joa-ejemplo15.txt 第一和第五行。 -/
namespace Audit592.Coord
def word141 : List Nat := {literal(list(w))}
def witness417 : List Move := {literal(moves)}
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem witness_checked :
    word141.length = 141 ∧ witness417.length = 417 ∧
    valid word141 witness417 = true ∧ cost word141 witness417 = 15 := by
  decide +kernel
#print axioms witness_checked
end Audit592.Coord
''')
