"""四元互异尾标号的混合三角形。独立地对每条边分配次序并检查偏序。"""
from itertools import combinations,product
from graphlib import TopologicalSorter,CycleError
from canonical_cube import alltypes

def triangle(ps):
    g=TopologicalSorter()
    for (a,b),p in zip(((0,1),(0,2),(1,2)),ps):
        count=dict(x=0,y=0)
        prev=None
        for ch in p:
            cur=(a if ch=='x' else b,count[ch])
            count[ch]+=1
            if prev is not None:g.add(cur,prev)
            prev=cur
    try: order=list(g.static_order())
    except CycleError:return None
    w=[tuple(order.index((v,i)) for i in range(4)) for v in range(3)]
    return w

def solve():
    from cube_patterns import pattern
    p=[x for x,t in alltypes(4).items() if not t]
    assert len(p)==8
    forbidden=set()
    for triple in product(p,repeat=3):
        w=triangle(triple)
        if w:
            assert tuple(pattern(a,b) for a,b in combinations(w,2))==triple
            forbidden.add(frozenset(triple))
    ok=[set(u) for k in range(9) for u in combinations(p,k) if not any(f.issubset(u) for f in forbidden)]
    print('patterns',p,'forbidden',len(forbidden),'compatible',len(ok))
    for a in ok:
        if not any(a<b for b in ok):print('maximal',sorted(a))
    x,y=[t for t in p if t.endswith('x')]
    print('reversed pair',x,y,'compatible',{x,y} in ok)
    for t in product([x,y],repeat=3):
        if triangle(t):print('triangle',t,triangle(t))
if __name__=='__main__':solve()
