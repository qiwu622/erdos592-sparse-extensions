"""验证带共同前缀的四元路径型和八元补位见证。"""
from itertools import combinations
from canonical_cube import alltypes
from cube_patterns import pattern
from cube_compatibility import triangle

def classify(x,y):
    k=next(i for i in range(4) if x[i]!=y[i])
    assert x[k]<y[k] and set(x[k:]).isdisjoint(y[k:])
    return pattern(x[k:],y[k:])

def prefix_cases():
    for n in (4,3,2,1):
        k=4-n
        for p,t in alltypes(n).items():
            if t:
                t=[tuple(range(k))+tuple(i+k for i in w) for w in t]
                assert all(classify(x,y)==p for x,y in combinations(t,2))
            yield p,t

def main():
    assert __debug__
    pats=list(prefix_cases())
    assert len(pats)==49
    rev=[(p,t) for p,t in pats if p.endswith('x')]
    assert len(rev)==20
    for p,t in rev:print('width',len(p)//2,p,t)
    x,y=[p for p,t in rev if not t]
    assert (x,y)==('xxyxyyyx','xyyyxyxx')
    for a,b in [(x,y),(y,x)]:
        t=triangle([a,a,b])
        assert [classify(i,j) for i,j in combinations(t,2)]==[a,a,b]
        print('forbidden mix',a,a,b,t)
    print('PREFIX_OK all',len(pats),'right-last',len(pats)-len(rev),'left-last',len(rev),'triangles',sum(bool(t) for _,t in rev))
if __name__=='__main__':main()
