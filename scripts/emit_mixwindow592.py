"""用候选转移表定义一个独立的有限机器。表外指向 0，所需性质由 Lean 逐条证明。"""
from pathlib import Path
from hashlib import sha256
import json,struct
from emit_profiles import encode,combine
from direct_search import load
base=Path(__file__).resolve().parents[1]
direct=base/'experiments/direct.json'
trim=base/'experiments/refine-trim.json'
ids=[11,12,*range(15,41)]
def prefix(*imports):
    return ''.join('import '+i+'\n' for i in imports)+'''
/-! 由 scripts/emit_mixwindow592.py 生成。表项仅定义候选机器。 -/
namespace Audit592.MixCert
open SourceLanguage SourceLanguage.ProfileCover
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false
'''
end='end Audit592.MixCert\n'
def emit(where):
    B,R,D,T=load(direct)
    cert=json.loads(trim.read_text())
    ns=sorted(set(q for i in ids for q in cert[str(i)][0][4:]))
    assert len(ns)==157
    def save(name,s):
        p=where/(name+'.lean');p.write_text(s+end)
        print('DATA',name,sha256(p.read_bytes()).hexdigest(),p.stat().st_size)
    def table(x):
        x=list(x)
        return hex(int.from_bytes(struct.pack('<'+'H'*len(x),*x),'little'))
    view=prefix('ProfileCover')
    for x in range(3):
        blocks=[table(T.get(2*q,(0,0,0))[x] for q in range(j,j+2048)) for j in range(0,32768,2048)]
        view+='def bank'+str(x+1)+' : List Nat := [\n'+',\n'.join(blocks)+']\n'
    view+='''
def jump (q x : Nat) : Nat :=
  let b := if x=1 then bank1 else if x=2 then bank2 else bank3
  let j := q >>> 1
  field (b[j/2048]?.getD 0) (j%2048) ^^^ (q &&& 1)

def win : Window := ⟨fun _ => true,jump⟩
theorem same : Faithful win jump := fun _ _ _ _ _ => rfl
theorem sink : win.sink := by decide +kernel
'''
    view+='def names : Nat → Nat := field '+table(ns)+'\n'
    view+='def Offered (q : Nat) := ∀ w, Alphabet w → runDFA jump q w = true →\n  ∃ i, i<157 ∧ runDFA jump (names i) w = true\n'
    save('MixWindow',view)
    for i in ids:
        rs=cert[str(i)]; data=encode(rs,T)
        ln=len(rs)+1
        out=prefix('MixWindow')+f'def cert{i} : Table := ⟨{ln}, unpack [\n'+',\n'.join(data)+']⟩\n'
        ps=[]
        for a in range(0,ln,96):
            b=min(ln,a+96)
            out+=f'theorem row{i}_{a} : part win cert{i} {a} {b-a} := by decide +kernel\n'
            ps.append((a,b,f'(piece (v := win) (s := cert{i}) (a := {a}) (n := {b-a}) row{i}_{a})'))
        out+=f'theorem closed{i} : Closed win cert{i} := ProfileCover.close {combine(ps)}\n'
        links=table(ns.index(q) for q in rs[0][4:])
        out+=f'''theorem offer{i} : Offered {D[i]} := by
  intro w a hit
  exact ProfileCover.covered same closed{i} (links:={links}) (by decide +kernel) a hit
#print axioms offer{i}
'''
        save('MixTable'+str(i),out)
    out=prefix('MixIndex',*['MixTable'+str(i) for i in ids])
    out+='''theorem direct : ∀ q ∈ SourceLanguage.OuterReduce.kept, Offered q := by
  change ∀ q ∈ ['''+','.join(str(D[i]) for i in ids)+'''], Offered q
  simp only [List.forall_mem_cons,List.not_mem_nil]
  exact ⟨'''+', '.join('offer'+str(i) for i in ids)+''', fun _ h => h.elim⟩
#print axioms direct
'''
    save('MixOffers',out)
if __name__=='__main__':
    import sys
    where=Path(sys.argv[1]);where.mkdir(parents=True,exist_ok=True)
    emit(where)
