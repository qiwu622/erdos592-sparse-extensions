"""按相邻动作形成的无向边分段。每次更换无向边时，恰有第三对多一次投影交替。
输入只取固定例子的奇、偶位，不取其解或已有游标程序。"""
from pathlib import Path
from itertools import product
from collections import Counter
import hashlib,json
base=Path(__file__).resolve().parents[1]
out=base/'verification/corner592'
def layouts(n,turns):
    m=n+4
    # 由起止对和中间各对给出分段。各对用遗漏的顶点编号。
    labels=(t for t in product(range(3),repeat=max(turns-1,0)))
    for middle in labels:
        a=(2,)+middle+(2,)*(turns>0)
        if any(i==j for i,j in zip(a,a[1:])): continue
        joints=(0,)+tuple(3-i-j for i,j in zip(a,a[1:]))+(0,)
        need=[m-1-joints[1:-1].count(i) for i in range(3)]
        if any(need[i] and i not in a for i in range(3)): continue
        def rec(k,r,L):
            if k==len(a):
                if max(need)==0:
                    assert len(r)==1+3*(m-1)-turns
                    yield r,a,L
                return
            i=a[k]
            x,y=joints[k:k+2]
            assert x!=i!=y
            choices=range(1+int(x==y),need[i]+1,2) if i in a[k+1:] else [need[i]]
            for b in choices:
                if b<=0 or b%2!=(x!=y): continue
                need[i]-=b
                yield from rec(k+1,r+((3-i-x,x)*((b+1)//2))[:b],L+(b,))
                need[i]+=b
        yield from rec(0,(0,),())
def runs(r,n):
    m=n+4
    inc=[[] for _ in r]
    parts=[]
    for i,j in ((0,1),(0,2),(1,2)):
        blocks=[]
        for p,c in enumerate(r):
            if c not in (i,j): continue
            if not blocks or c!=r[blocks[-1][0]]:
                assert c==(i,j)[len(blocks)%2]
                blocks.append([])
            blocks[-1].append(p)
        assert len(blocks)==m
        for l,z in enumerate(blocks):
            v=l-2 if 2<=l<m-2 else -1
            for p in z: inc[p].append(v)
            if v>=0: parts.append((v,z))
    assert all(len(pair)==2 for pair in inc)
    return inc,parts
def height(r,w):
    inc,parts=runs(r,len(w))
    pad=w+(3,)
    h=[min(pad[i],pad[j]) for i,j in inc]
    if not all(max(h[p] for p in z)==w[v] for v,z in parts):return
    return list(zip(r,h))
def check(rh,w):
    for a,b in ((0,1),(0,2),(1,2)):
        t=[]
        for i,h in rh:
            assert 1<=h<=3
            if i in (a,b):
                if t and t[-1][0]==i: t[-1]=(i,max(h,t[-1][1]))
                else: t.append((i,h))
        assert len(t)==len(w)+4
        assert all(i==(a,b)[j%2] for j,(i,h) in enumerate(t))
        assert tuple(h for _,h in t[2:-2])==w
    assert all(x[0]!=y[0] for x,y in zip(rh,rh[1:]))
    return 3*(len(w)+4)-len(rh)-3
def long_word():
    n,u,v=(base/'sources/joa-ejemplo15.txt').read_text().splitlines()[0].split()
    w=tuple(map(int,''.join(x+y for x,y in zip(u,v))+u[-1]))
    assert len(w)==int(n)==141
    return w
def cut(w,n):return tuple(1+(x>=n) for x in w)
def witnesses(w):
    for n in (2,3):
        v=cut(w,n)
        for d in (2,3):
            for i,(r,a,l) in enumerate(layouts(len(w),d+1)):
                p=height(r,v)
                if p is not None:
                    assert d==check(p,v)
                    print(n,d,i,a,l,flush=True)
                    yield (n,d,p)
                    break
            else:continue
            break
        else: print(n,'未找到代价不超过 3 的表')
if __name__=='__main__':
    print('脚本',hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    data=list(witnesses(long_word()))
    (out/'word141-cuts.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
