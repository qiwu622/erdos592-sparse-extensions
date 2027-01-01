"""宽度 n 同型三角的两种判据及各次幂的累积容量。"""
from canonical_cube import alltypes
from itertools import combinations

def simple(p):
    n=len(p)//2
    x=[i for i,a in enumerate(p) if a=='x']
    y=[i for i,a in enumerate(p) if a=='y']
    # 三条路径各取一点。两个相邻比较同向且跨越比较反向。
    for i,j,k in ((i,j,k) for i in range(n) for j in range(n) for k in range(n)):
        if x[i]<y[j] and x[j]<y[k] and x[i]>y[k]:return (i,j,k,'<')
        if x[i]>y[j] and x[j]>y[k] and x[i]<y[k]:return (i,j,k,'>')
    return None

def runs(p):
    return [len(t) for t in p.replace('xy','x y').replace('yx','y x').split()]

def main():
    assert __debug__
    tot=rev=0
    for n in range(1,8):
        pats=alltypes(n)
        for p,t in pats.items():
            assert bool(simple(p))==(t is None),p
        good=[p for p,t in pats.items() if not t]
        back=[p for p in good if p[-1]=='x']
        tot+=len(good)
        rev+=len(back)
        print(n,len(pats),len(good),len(back),tot,rev)
        if n<=5:
            for p in good:print(' ',p,simple(p),runs(p))
if __name__=='__main__': main()
