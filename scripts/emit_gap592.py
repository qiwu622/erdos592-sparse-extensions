"""生成双向不命中表、不可删见证及独立的本地小窗口。"""
from pathlib import Path
from itertools import product
import json,hashlib
from probe_gap592 import base,table,direct,search
from direct_combined import run,read_headers
assert __debug__
catalog=direct[:50]
old=json.loads((base/'experiments/direct-combined.json').read_text())
gone=[0,1,2,4,9,10,13,14]
drop=[direct[i] for i in gone]
left=[i for i in range(41) if i not in gone+[3,8]]
keep=[direct[i] for i in left]
heads=read_headers()
def only(w):
    hits=set()
    for u in [w,w[::-1]]:
        if u[0]=='1' and u[-1] in '12':
            s=''.join(str(i%2) for i,c in enumerate(u) if c=='3')
            hits.update(i for i,h in heads[int(u[-1])].items() if h.matches(s))
    assert not hits
    return [q for q in catalog if run(table,q,w) or run(table,q,w[::-1])]
def cases():
    found={}
    for a,b in ((1,1),(1,2),(2,1),(2,2)):
        hits,_=search(direct,a,b)
        for k,w in hits.items():
            if len(k)==1 and k[0] in left:
                i=k[0]
                g=only(w)
                assert g==([136,168] if i==7 else [direct[i]])
                found.setdefault(i,(g,w))
    return [found[i] for i in left]
def step(a,b,odd,z,x):
    if odd:
        if x==3 and z:return None
        return int(z and x<=a)
    return int(x==3 or z and x<=b)
def generate(a,b):
    rows=[(q,1,1,r,0,0) for q in drop for r in (0,1)]
    for q,y,f,r,h,p in rows:
        assert not (q&1 and not y and h and r and p==b)
        for x in ((a,) if not p else (1,2,3)):
            u=table[q][x-1]
            v=step(a,b,y,f,x)
            if not u or v is None:continue
            for z in (0,1):
                if step(b,a,y,z,x)==r:
                    row=u,1-y,v,z,int(h or y and x==3),x
                    if row not in rows:rows.append(row)
    return rows
def fmt(ns):return '['+','.join(map(str,ns))+']'
def build():
    checks=cases()
    print('保留域序号',left)
    data={'gone':drop,'left':left,'witnesses':checks,'rows':{}}
    out=['''import CoordGapReject

/-! 由 scripts/emit_gap592.py 生成。每行依次记录主机状态、奇偶、
正向状态、反向状态、已见奇位 3 的标志和上一个符号。 -/
namespace Audit592.SourceLanguage.GapReduce
open Combined Coord.Corner.Pass Residual.Lift
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false
''','def gone : List Nat := '+fmt(drop),'def remain : List Nat := '+fmt(keep),
'def other : List Nat := '+fmt([168 if q==136 else q for q in keep]),
'def samplesD : List (List Nat × List Nat) := [\n'+',\n'.join('  ('+fmt(g)+','+fmt(w)+')' for g,w in checks)+']',
'''def testD (v : Window) (t : List Nat × List Nat) := hard t.2 && test v catalog t
def testH (k : Nat × Pattern) := hard (encode 0 k.1 (seed k.2))

theorem hard_keys : keys.all testH = true := by decide +kernel
theorem sizes : remain.length=31 ∧ remain.Nodup ∧ other.length=31 ∧ other.Nodup ∧
    remain ≠ other ∧ remain ⊆ catalog ∧ other ⊆ catalog ∧
    (∃ d ∈ choices, d ⊆ gone ++ remain) ∧
    (∃ d ∈ choices, d ⊆ gone ++ other) := by decide +kernel
theorem forced :
    ∀ l ∈ pick (samplesD.map Prod.fst), remain ⊆ l ∨ other ⊆ l := by decide +kernel
''']
    for a,b in product([1,2],repeat=2):
        rows=generate(a,b)
        data['rows'][str(a)+str(b)]=rows
        print('端点',a,b,'行',len(rows))
        def row(q,y,f,r,h,p):
            return '  ⟨'+str(q)+','+','.join(('false','true')[x] for x in (y,f,r,h))+','+str(p)+'⟩'
        out.append(f'def rs{a}{b} : List Row := [\n'+',\n'.join(row(*r) for r in rows)+']')
    out.append('''structure Verified (v : Window) : Prop where
  t11 : verify v 1 1 gone rs11
  t12 : verify v 1 2 gone rs12
  t21 : verify v 2 1 gone rs21
  t22 : verify v 2 2 gone rs22
  data : samplesD.all (testD v)

end Audit592.SourceLanguage.GapReduce''')
    dest=base/'lean/CoordGapData.lean'
    dest.write_text('\n'.join(out)+'\n')
    (base/'verification/gap592/table.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
    cols=[sum(table.get(q,(0,0,0))[i]<<(32*(q//2)) for q in range(0,4096,2)) for i in range(3)]
    local=base/'verification/gap592/GapLocal.lean'
    local.write_text('''import CoordGapData
import SourceColumns
namespace Audit592.SourceLanguage.GapReduce
open Combined
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false
def raw : Packed := ⟨11,\n'''+',\n'.join(hex(c) for c in cols)+'''⟩
theorem local_data : Verified raw.win := by
  constructor <;> decide +kernel
end Audit592.SourceLanguage.GapReduce
#print axioms Audit592.SourceLanguage.GapReduce.local_data
''')
    for p in [dest,local]:print(p.name,hashlib.sha256(p.read_bytes()).hexdigest())
if __name__=='__main__':build()
