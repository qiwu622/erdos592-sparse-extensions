"""由物理动作和回跳位置生成有限闭包。Lean 内核独立检查起点、空步、实步、终点。"""
from pathlib import Path
import sys,re,hashlib
base=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(base/'verification/ray592'))
from derive import p,steps,xs,ends,nexts,compile
from emit_mixgraph592 import code
assert __debug__
jumps=set(map(int,re.findall(r'\d+',Path('lean/RayBack.lean').read_text().split('def sites : List Nat := [')[1].split(']')[0])))
assert len(jumps)==46 and all(p[-k]==p[2-k] for k in jumps)
seq=steps(xs)
assert len(seq)==16

def diagram(t):
    todo=[(145,(t,))]
    seen=set(todo)
    def add(k,v):
        assert v and k>=0
        if (k,v) not in seen:
            seen.add((k,v));todo.append((k,v))
    for k,v in todo:
        if k>0:add(k-1,nexts(v,p[-k]))
        else:assert ends(v)
        if k+2 in jumps:add(k+2,v)
    groups=[[] for _ in range(146)]
    for k,v in todo:groups[k].append(sorted(map(code,v)))
    # 只保留包含极小集，闭包在任一目标行上都允许丢弃多余任务。
    trimmed=[[r for r in rs if not any(set(s)<set(r) for s in rs)] for rs in groups]
    print('表',len(todo),'剪枝后',sum(map(len,trimmed)),'最大分支',max(map(len,trimmed)))
    return trimmed
def save(name,s):
    text=s+'\nend Audit592.Coord.Ray\n'
    f=Path('lean/'+name+'.lean')
    f.write_text(text)
    print(name,len(text.encode()),hashlib.sha256(text.encode()).hexdigest())
head='''
/-! 由 scripts/emit_ray_cover.py 生成。只在专属 CPU 编译。 -/
namespace Audit592.Coord.Ray
open Mix Mix.Code
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
'''
def rule(item):
    return '⟨'+','.join(str(k).lower() for k in item)+'⟩'
save('RayRules','import RayCover\nimport Coord141\nimport RayBack\n'+head+
 'def program : List Rule := [\n  '+',\n  '.join(map(rule,seq))+']\n\ntheorem size16 : program.length = 16 := by decide +kernel\n')
for j,t in zip('xyz',compile(seq)):
    rows=diagram(t)
    table=',\n  '.join(str(row) for row in rows)
    save('RayBoard'+j.upper(),'import RayRules\n'+head+f'''
private def data : Board := #[
  {table}]

private theorem ok : boardOK data (pad word141) allowed {code(t)} = true := by
  decide +kernel

theorem read{j.upper()} {{w : List Nat}} (h : Ray.Trace (pad word141) allowed 0 w.reverse) :
    Reads (compile program false).{j} w :=
  boardOK.reads ok h (by decide +kernel)
#print axioms read{j.upper()}
''')
