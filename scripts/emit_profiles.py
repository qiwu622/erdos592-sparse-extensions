#!/usr/bin/env python3
"""将域包含关系和逐边的来源见证压为 Lean 自然数。可在专属 Colab 独立重生。"""
import argparse, json, struct
from pathlib import Path
from hashlib import sha256
from direct_search import load

CASES = [i for i in range(41) if i not in (3,8)]

def seq16(seq):
    return struct.pack('<'+'H'*len(seq),*seq)

def number(dat):
    return hex(int.from_bytes(dat,'little'))

def encode(rows,table):
    n = len(rows)
    rows = rows+[[0,n,n,n]]
    dat = []
    for row in rows:
        q = row[0]
        nxt = [n if a == -1 else a for a in row[1:4]]
        states = row[4:]
        blank = next((k for k,t in enumerate(states) if t&1),0)
        assert not q&1 or states[blank]&1
        out = seq16([q,*nxt,len(states),blank,*states])
        for x,j in enumerate(nxt):
            assert 0<=j<=n and table[q][x]==rows[j][0]
            origin = {table[v][x]:a for a,v in enumerate(states)}
            src = bytes(origin[u] for u in rows[j][4:])
            assert len(src)<=len(states)<256
            out += src.ljust(len(states),b'\0')
        dat.append(out)
    blocks=[]
    for i in range(0,len(dat),32):
        data = dat[i:i+32]
        offsets = [66]
        for r in data: offsets.append(offsets[-1]+len(r))
        offsets += [offsets[-1]]*(33-len(offsets))
        blocks.append(number(seq16(offsets)+b''.join(data)))
    return blocks

def combine(pieces):
    if len(pieces)==1: return pieces[0][2]
    mid=len(pieces)//2
    a,b,c=pieces[0][0],pieces[mid][0],pieces[-1][1]
    return f'(ProfileCover.join (a := {a}) (b := {b}) (c := {c}) {combine(pieces[:mid])} {combine(pieces[mid:])})'

def theorem(d,q,links,rows,table,chunk):
    b=encode(rows,table)
    literal=',\n    '.join(b)
    n=len(rows)+1
    out=[f'noncomputable def cert{d} : Table := ⟨{n}, unpack [\n    {literal}]⟩\n']
    pieces=[]
    for a in range(0,n,chunk):
        e=min(a+chunk,n)
        name=f'check{d}_{a}'
        out.append(f'theorem {name} : part largeView cert{d} {a} {e-a} := by decide +kernel')
        pieces.append((a,e,f'(piece (v := largeView) (s := cert{d}) (a := {a}) (n := {e-a}) {name})'))
    out+=['',f'theorem closed{d} : Closed largeView cert{d} :=',f'  ProfileCover.close {combine(pieces)}','',
          f'theorem domain{d} : Logrado maestro {q} :=',
          f'  from_profiles cert{d} {q} {links} closed{d} (by decide +kernel)',
          f'#print axioms domain{d}','']
    return '\n'.join(out)

def header(imports):
    return ''.join('import '+s+'\n' for s in imports)+'''
/-! 由 scripts/emit_profiles.py 生成。所有分块、起点与来源均由内核检查。 -/
namespace Audit592.SourceLanguage.Combined
open Particion592.Nucleo Particion592.Nucleo.Superior ProfileCover
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

'''

END='end Audit592.SourceLanguage.Combined\n'

def aggregate(direct,imports):
    qs=', '.join(str(direct[i]) for i in CASES)
    return header(imports)+f'''theorem chosen_eq : selected = [{qs}] := by decide +kernel

theorem selected_domains : ∀ q ∈ selected, Logrado maestro q := by
  rw [chosen_eq]
  simp only [List.forall_mem_cons,List.not_mem_nil]
  exact ⟨{', '.join('domain'+str(i) for i in CASES)}, fun _ h => h.elim⟩

#print axioms selected_domains
'''+END

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--data',default='experiments/direct.json')
    p.add_argument('--cert',default='experiments/refine-trim.json')
    p.add_argument('--out',type=Path,default=Path('lean/compact'))
    p.add_argument('--chunk',type=int,default=128)
    p.add_argument('--cases',nargs='+',type=int)
    args=p.parse_args()
    assert args.chunk>0
    B,R,D,T=load(args.data)
    cert=json.loads(Path(args.cert).read_text())
    assert list(map(int,cert))==CASES
    args.out.mkdir(exist_ok=True,parents=True)
    def save(name,s):
        path=args.out/(name+'.lean')
        path.write_text(s)
        print(name,path.stat().st_size,sha256(path.read_bytes()).hexdigest(),flush=True)
    imports=[]
    for i in args.cases or CASES:
        rows=cert[str(i)]
        a,l=B[i]
        assert D[i]==rows[0][0] and len(R)==1968
        links=number(seq16([R.index(s,a,a+l) for s in rows[0][4:]]))
        name='CompactCase'+str(i)
        imports.append(name)
        save(name,header(['CompactBridge'])+theorem(i,D[i],links,rows,T,args.chunk)+END)
    if args.cases is None: save('CompactDomains',aggregate(D,imports))

if __name__=='__main__': main()
