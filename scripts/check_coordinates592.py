"""单个有限排列同时决定编号、分段及更新。验证能延伸成两步路的三种坐标构造。"""
from random import Random
from collections import Counter
from pathlib import Path
from hashlib import sha256
from json import dumps

assert __debug__
R=Random(5921231)
count=Counter()
proof={}

def perm(n, prescribe, high, length):
    """给定部分排列，保留前 length 个位置的上下界限制。"""
    assert max(prescribe)<length and len(set(prescribe.values()))==len(prescribe)
    assert min(prescribe.values())>=0 and max(prescribe.values())<n
    remain=set(range(n))-set(prescribe.values())
    highers=sorted(i for i in remain if i>=high)
    R.shuffle(highers)
    e=[]
    for j in range(length):
        z=prescribe[j] if j in prescribe else highers.pop()
        e.append(z)
        remain.discard(z)
    rest=sorted(remain)
    R.shuffle(rest)
    e+=rest
    assert sorted(e)==list(range(n))
    return e

def certify(name,e,f,t,z,path,cut):
    n=len(e)
    c=[None]*n
    for i,v in enumerate(e):c[v]=i
    assert all(e[c[i]]==i for i in range(n))
    g=[R.randrange(2*n+1) for _ in range(n)]
    a,b,d=path
    g[a],g[b]=c[b]+1+R.randrange(7),c[d]+1+R.randrange(7)
    mark=[f[i]+t[i] for i in range(n)]
    end=[mark[i]+c[i] for i in range(n)]
    assert f==sorted(f)
    edges=[]
    for x in range(n):
        m=n
        minima=[]
        last=-1
        seen=[]
        for j,v in enumerate(e):
            if x<=v<m:
                m=v
                last=j
            minima.append(m)
            seen.append(last)
        assert m==x
        out=set()
        for y in range(x+1,n):
            if name=='枢轴':
                B=mark[y]
                ok=(f[x]<f[y] and c[y]<t[x] and minima[f[y]]<n
                    and minima[f[y]]==minima[min(n-1,B)] and minima[c[y]]<minima[f[y]])
                cap=t[x]
            elif name=='延迟':
                k=seen[min(n-1,end[y])]
                ok=(mark[x]<f[y] and end[y]<end[x] and f[y]<k<mark[y])
                cap=end[x]
            else:
                ok=f[x]<f[y] and z[y]<t[x]<c[y]<z[x]
                cap=z[x]
            if ok:
                assert c[y]<cap
                count[name+'原边']+=1
                if c[y]<g[x]:
                    out.add(y)
        assert len(out)<=g[x]
        edges.append(out)
        count[name+'截边后']+=len(out)
    assert b in edges[a] and d in edges[b] and d not in edges[a],(name,path)
    for ys in edges:
        for y in ys:
            assert ys.isdisjoint(edges[y])
            count[name+'两步路']+=len(edges[y])
    count[name+'完整坐标图']+=1
    count[name+'考察点对']+=n*(n-1)//2
    proof.setdefault(name,dict(n=n,e前缀=e[:cut],路径=path,坐标表=[
        dict(x=x,c=c[x],f=f[x],t=t[x],z=z[x],g=g[x]) for x in path]))

def band(e,width):
    # 与枚举首次进入 [r,width) 的位置逐项对照。
    inv={x:i for i,x in enumerate(e)}
    m=len(e)
    v=[]
    for x in range(width-1,-1,-1):
        m=min(m,inv[x])
        v.append(m)
    assert v[::-1]==[next(i for i,t in enumerate(e) if x<=t<width) for x in range(width)]
    return v[::-1]

def pivot():
    w=R.randrange(12,17)
    q=R.randrange(10,14)
    n=w*q
    a=w+R.randrange(1,w-2)
    b=3*w+R.randrange(1,w)
    d=5*w+R.randrange(1,w)
    e=perm(n,{0:2,1:a+1,2:4,3:7*w,4:5,9:d,10:3,13:a,14:b,15:1},7*w+1,16)
    level=band(e,q)
    f=[level[i//w] for i in range(n)]
    t=[e.index(i//w) for i in range(n)]
    certify('枢轴',e,f,t,[0]*n,[a,b,d],16)

def delay():
    w=R.randrange(8,13)
    n=15*w
    a,b,d=w,3*w+2,8*w+4
    e=perm(
        n,{0:0,1:9*w,2:2,3:4,4:a+2,9:b+1,10:d,23:b,32:a},9*w+1,33)
    level=band(e,w)
    f=[i//w for i in range(n)]
    t=[level[i%w] for i in range(n)]
    certify('延迟',e,f,t,[0]*n,[a,b,d],33)

def fence():
    w=R.randrange(7,10)
    row=R.randrange(5,8)*w
    n=3*row
    a,b,d=4*w+6,row+w+3,2*row
    e=perm(n,{0:0,2:d,3:3,5:b,6:6},w,7)
    level=band(e,w)
    f=[i//row for i in range(n)]
    t=[(i%row)//w for i in range(n)]
    z=[level[i%w] for i in range(n)]
    certify('栅栏',e,f,t,z,[a,b,d],7)

if __name__=='__main__':
    for _ in range(64):
        pivot()
        delay()
        fence()
    print('脚本摘要',sha256(Path(__file__).read_bytes()).hexdigest())
    print(dumps(count,ensure_ascii=False,indent=1,sort_keys=True))
    print(dumps(proof,ensure_ascii=False,sort_keys=True))
    print('全部坐标图均含指定两步路，无三角且满足预算。有限检查不蕴涵无限命中。')
