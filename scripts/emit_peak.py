"""最高步三带证书。各层只向后一层或两层传递，允许删去同一游程向量的弱行。"""
from collections import defaultdict, Counter
from pathlib import Path
import sys

PAIRS=((0,1),(0,2),(1,2))

def generate(word,cap):
    assert len(word)%2==1 and set(word)<=set('123') and cap>=0
    tape=[0,4,4,*map(int,word[::-1]),4,4]
    n=len(tape)-1
    start=((0,0,0),7)
    def step(state,i):
        run,bits=state
        k=list(run)
        b=bits
        targets=[]
        for j,pair in enumerate(PAIRS):
            if i not in pair:
                continue
            if pair[k[j]%2]==i:
                if not (b>>j&1) or k[j]==n:
                    return
                k[j]+=1
                b&=~(1<<j)
            elif not k[j]:
                return
            targets.append((j,tape[k[j]]))
        if tuple(k)==run:
            return
        h=min(3,*(u for _,u in targets))
        for j,u in targets:
            if u==4 or u==h:
                b|=1<<j
        return tuple(k),b
    layers=[{} for _ in range(3*n+1)]
    layers[0][start]=0
    rows=[]
    incoming=defaultdict(list)
    stats=Counter()
    for lev,layer in enumerate(layers):
        for (run,m),d in sorted(layer.items()):
            if any(m!=b and (b&m)==m and layer.get((run,b),cap+1)<=d for b in range(8)):
                stats['pruned']+=1
                continue
            s=(run,m)
            assert not (lev==3*n and m==7), '预算内有完成路径'
            r=len(rows)
            rows.append([s,d,{}])
            assert r<2**20
            for b in range(8):
                if b&m!=b:
                    continue
                for number,i,limit in incoming.get((run,b),()):
                    refs=rows[number][2]
                    if d<=limit and i not in refs:
                        refs[i]=r
                        stats['better_bits']+=int(m!=b)
                        stats['less_cost']+=int(d<limit)
            for i in range(3):
                v=step(s,i)
                if v is None:
                    continue
                dest=sum(v[0])
                pay=d+dest-lev-1
                assert 1<=dest-lev<=2
                if pay>cap:
                    stats['over']+=1
                    continue
                incoming[v].append((r,i,pay))
                layers[dest][v]=min(pay,layers[dest].get(v,cap+1))
                stats['edges']+=1
    assert stats['edges']==sum(len(e) for _,_,e in rows)
    print('word',word,'cap',cap,'rows',len(rows),'stats',dict(stats))
    return rows

def render(rows):
    lines=[]
    for (run,b),d,refs in rows:
        state=','.join('⟨%d,%s⟩'%(k,str(bool(b>>j&1)).lower()) for j,k in enumerate(run))
        code=sum(x<<(20*i) for i,x in refs.items())
        lines.append('⟨⟨%s⟩,%d,%d⟩'%(state,d,code))
    return '#[\n'+',\n'.join(lines)+'\n]'

def main():
    word=sys.argv[1] if len(sys.argv)>1 else '12321'
    d=int(sys.argv[2]) if len(sys.argv)>2 else 3
    name=sys.argv[3] if len(sys.argv)>3 else 'PeakFive'
    assert name.isidentifier()
    rows=generate(word,d+3)
    dst=Path(__file__).resolve().parents[1]/'lean'/f'{name}.lean'
    dst.write_text(f'''import CoordPeakCheck
/-! 由 scripts/emit_peak.py 生成。 -/
namespace Audit592.Coord.PeakTable.{name}
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
def word : List Nat := [{','.join(word)}]
def rows : Array Row := {render(rows)}
theorem checked : closed (pad word) {d+3} rows = true := by decide +kernel
theorem bound {{xs}} (h : valid word xs = true) : {d} < cost word xs :=
  lower checked h
#print axioms bound
end Audit592.Coord.PeakTable.{name}
''')

if __name__=='__main__':
    main()
