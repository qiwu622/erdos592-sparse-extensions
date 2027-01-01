"""导出全高度闭包。索引每个占 20 位，生成器仅对奇数长度的词使用。"""
from pathlib import Path
from coord_bound import PAIRS,search

def table(w,b):
    assert len(w)%2 and set(w)<=set('123')
    layers,wins=search(w,b)
    assert not wins
    states={s:d for layer in layers for s,d in layer.items()}
    ids={s:i for i,s in enumerate(states)}
    assert len(ids)<2**20
    tape='44'+w[::-1]+'44'
    def advance(x,p,i,h):
        if i not in p: return x
        k,m=divmod(x,2)
        if i==p[k%2]:
            if k==len(tape) or k and not m: return -1
            k,m=k+1,0
        if not k: return -1
        u=int(tape[k-1])
        if h>u: return -1
        return 2*k+int(m or u==4 or h==u)
    for s,d in states.items():
        refs=0
        for i in range(3):
            if i==s[3]: continue
            for h in range(1,4):
                r=tuple(advance(x,p,i,h) for x,p in zip(s,PAIRS))+(i,)
                if min(r)<0: continue
                gap=d+sum(y//2-x//2 for x,y in zip(s[:3],r))-1
                if gap>b: continue
                assert states[r]<=gap
                refs|=ids[r]<<(20*(3*i+h-1))
        yield tuple(x or 1 for x in s[:3])+(s[3],d,refs)

def small():
    rows=list(table('12321',6))
    def fmt(row):
        x,y,z,i,d,r=row
        def cur(x): return f'⟨{x//2},{str(bool(x%2)).lower()}⟩'
        return f'⟨⟨{cur(x)},{cur(y)},{cur(z)},{i}⟩,{d},{r}⟩'
    out=Path('lean/CoordSmall.lean')
    with out.open('w') as f:
        print('import CoordClosure\nnamespace Audit592.Coord\nset_option maxRecDepth 12000\nset_option maxHeartbeats 8000000',file=f)
        print('def small : List Nat := [1,2,3,2,1]\ndef rows5 : Array Entry := #[',file=f)
        print(',\n'.join(map(fmt,rows))+']',file=f)
        print('''theorem small_closed : closed (pad small) 6 rows5 = true := by decide +kernel
theorem small_bound {xs : List Move} (h : valid small xs = true) :
    xs.length ≤ 20 ∧ 4 ≤ cost small xs := by
  obtain ⟨p,q⟩ := closed_bound small_closed h
  change xs.length + 6 < 27 at p
  exact ⟨by omega,q⟩
#print axioms small_bound
end Audit592.Coord''',file=f)

if __name__=='__main__': small()
