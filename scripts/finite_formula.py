"""按返回对角线的分解、逐点比较及拓扑排序复验闭式。"""
from math import comb
from itertools import combinations,product
from canonical_cube import alltypes
from finite_pack import simple

def decompose(p):
    i=j=start=0
    for end,t in enumerate(p,1):
        i+=t=='x'
        j+=t=='y'
        if i!=j:continue
        m=(end-start)//2
        if p[start:end] not in ('x'*m+'y'*m,'y'*m+'x'*m):return None
        yield m,p[start]
        start=end

def triple(p):
    w=[[] for _ in range(3)]
    base=0
    for m,c in decompose(p):
        for i in range(3):
            j=i if c=='x' else 2-i
            w[i].extend(range(base+j*m,base+(j+1)*m))
        base+=3*m
    if base!=len(p)*3//2:return None
    for x,y in combinations(w,2):
        q=''.join('x' if t in x else 'y' for t in sorted(x+y))
        assert q==p
    return w

def run(n):
    total=rev=0
    for i in range(1,n+1):
        same=3**(i-1)
        fresh=comb(2*i-1,i)-same
        back=(comb(2*i-2,i) if i>1 else 0)-(same-1)//2
        total+=fresh
        rev+=back
        if i<=7:
            ts=alltypes(i)
            for p,t in ts.items():
                assert bool(t)==bool(triple(p))==(simple(p) is None),p
            assert (fresh,back)==(sum(not t for t in ts.values()),sum(p[-1]=='x' and not t for p,t in ts.items()))
        print(i,fresh,back,total,rev,'checked' if i<=7 else 'formula')
if __name__=='__main__':
    assert __debug__
    run(15)
