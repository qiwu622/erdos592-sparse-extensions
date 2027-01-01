"""无共同后缀标号时的所有交织。用偏序可拓扑排序性独立复核三角见证。"""
from itertools import combinations
from graphlib import TopologicalSorter,CycleError
from cube_patterns import split,pattern
from pathlib import Path
root=Path(__file__).resolve().parents[1]

def witness(p):
    n=len(p)//2
    g=TopologicalSorter()
    for i,j in combinations(range(3),2):
        used=[0]*3
        last=None
        for c in p:
            v=i if c=='x' else j
            cur=(v,used[v])
            used[v]+=1
            if last is not None:g.add(cur,last)
            last=cur
    try:order=list(g.static_order())
    except CycleError:return None
    t=[tuple(order.index((v,i)) for i in range(n)) for v in range(3)]
    assert all(pattern(a,b)==p for a,b in combinations(t,2))
    return t

def brute(n):
    found=set()
    for a,r in split(3*n,n):
        if a[0]:continue
        for i,j in split(2*n,n):
            b,c=[tuple(r[l] for l in w) for w in (i,j)]
            if b[0]<c[0] and pattern(a,b)==pattern(a,c)==pattern(b,c):
                found.add(pattern(a,b))
    return found

def alltypes(n):
    return {pattern(a,b):witness(pattern(a,b)) for a,b in split(2*n,n) if not a[0]}

if __name__=='__main__':
    assert __debug__
    for n in range(1,5):
        t=alltypes(n)
        assert brute(n)=={p for p in t if t[p]}
        print('width',n,'count',len(t),'triangle_free',[p for p in t if not t[p]])
        if n<=3:
            for p,w in t.items():print(p,w)
    assert [p for p,v in alltypes(3).items() if not v]==['xxyxyy']
