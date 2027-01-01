"""三种独立计算。正向显式动作枚举以当前角色和三对真实游程为状态。
反向递推只看剩余长度与达标位。最短物理长度另由一次折返的解析条件检查。
穷举及长词仅在专属 CPU 运行。"""
from functools import lru_cache
from itertools import product
from collections import Counter
from pathlib import Path
from hashlib import sha256
import sys,json,re
assert __debug__
pairs=((0,1),(0,2),(1,2))

def prices(b):
    return [i-1 for i in range(b.bit_length()) if b>>i&1]

def project(w,s):
    assert all(a in (0,1,2) and 1<=h<=3 for a,h in s)
    assert all(x[0]!=y[0] for x,y in zip(s,s[1:]))
    p=(4,4)+w+(4,4)
    for pair in pairs:
        t=[]
        for a,h in s:
            if a not in pair:continue
            if t and t[-1][0]==a:t[-1]=(a,max(t[-1][1],h))
            else:t.append((a,h))
        assert len(t)==len(p)
        assert all(a==pair[j%2] and (p[j]==4 or h==p[j]) for j,(a,h) in enumerate(t))
    d=3*len(p)-len(s)-3
    assert d==sum(x[0]!=z[0] for x,z in zip(s,s[2:]))-1
    return d

def physical(w):
    # 游程 (已开启的数目，当前最大值)。每一步实际尝试全部合法角色及 1/2/3。
    p=(4,4)+w+(4,4)
    m=len(p)
    @lru_cache(None)
    def visit(last,positions):
        out=int(all(n==m for n,h in positions))
        for actor in range(3):
            if actor==last:continue
            for val in (1,2,3):
                u=[]
                for pair,(n,h) in zip(pairs,positions):
                    if actor in pair:
                        if n and actor==pair[(n-1)%2]:
                            h=max(h,val)
                        else:
                            if n==m or actor!=pair[n%2] or (n and p[n-1] not in (4,h)):break
                            n,h=n+1,val
                        if h>p[n-1]:break
                    u.append((n,h))
                else:
                    out |= visit(actor,tuple(u))<<1
        return out
    ans=visit(3,((0,0),)*3)
    size=visit.cache_info().currsize
    visit.cache_clear()
    return sorted(3*m-i-3 for i in range(ans.bit_length()) if ans>>i&1),size

def scan(w,mutation='',emit=False):
    p=(4,4)+w+(4,4)
    end=len(p)
    @lru_cache(None)
    def f(i,j,k,a,b,c):
        if i+1>=end or j>=end or k>=end:return 0
        if i+2==end and j+1==k+1==end:return 1
        x,y=p[i],p[j]
        if not (a or x==4 or x<=y or mutation=='drop_main'):return 0
        mark=(b or y<=x)
        if mutation=='erase':mark=False
        if mutation=='forget':mark=(y<=x)
        if mutation=='strict':mark=b or y<x
        if mutation=='invent':mark=True
        u=f(i+1,k,j,False,c,mark)
        if b or y==4 or y<=x or mutation=='drop_side':
            u |= f(k,i+1,j+1,False if mutation=='reset' else c,False,False)<<1
        return u
    v=f(0,0,0,False,False,False)
    size=f.cache_info().currsize
    ans=prices(v)
    samples={}
    if emit:
        for d in ans:
            i=j=k=0
            a=b=c=False
            A,B,C=0,1,2
            s=[];n=d+1
            while i+2!=end or j+1!=end or k+1!=end:
                x,y=p[i],p[j]
                s.append((A,min(3,x,y)))
                t=(i+1,k,j,False,c,b or y<=x)
                if f(*t)>>n&1:
                    i,j,k,a,b,c=t; A,B=B,A
                else:
                    assert n and (b or y==4 or y<=x)
                    i,j,k,a,b,c=k,i+1,j+1,c,False,False
                    A,B,C=B,C,A
                    n-=1
                    assert f(i,j,k,a,b,c)>>n&1
            s.extend(((A,min(3,p[i])),(B,min(3,p[i+1]))))
            assert n==0 and project(w,s)==d
            samples[d]=''.join(chr(97+t)+str(h) for t,h in s)
    f.cache_clear()
    return ans,size,samples

def peak(w):
    X=w[::2];Y=w[1::2]
    return [r for r in range(len(X)+1) if all(v==(X[i-1] if i<r else X[i] if i>r else max(X[i-1],X[i])) for i,v in enumerate(Y,1))]

def batch(maxlen=5,large=False):
    cnt=Counter();hist=Counter()
    mutants={};holes=[];digest=sha256()
    for m in range(1,maxlen+1,2):
        for w in product((1,2,3),repeat=m):
            v,sz,s=scan(w,emit=True)
            assert v and 2<=min(v)<=max(v)<=(3*m+5)//2
            assert bool(peak(w))==(2*v[-1]==3*m+5),(w,v,peak(w))
            if peak(w):assert v[0]==2
            if m<=7:
                t,n=physical(w)
                assert v==t,(w,v,t)
                cnt['物理状态']+=n
                cnt['双重逐词']+=1
            if m<=5:assert scan(w[::-1])[0]==v
            if len(v)!=v[-1]-v[0]+1 and len(holes)<3:holes.append([w,v])
            for mutation in ('drop_main','drop_side','erase','strict','reset','forget','invent'):
                if mutation in mutants:continue
                bad=scan(w,mutation)[0]
                if bad!=v:mutants[mutation]=[w,v,bad]
            hist[m,v[0],v[-1]]+=1
            cnt.update({'词':1,'可达代价':len(v),'最短长度达界':int(bool(peak(w))),'递推状态':sz})
            digest.update(bytes(w)+b':'+bytes(v)+b'\n')
        print('LENGTH',m,dict(cnt),len(mutants),flush=True)
    out={'统计':dict(cnt),'删改反例':mutants,'内部缺口':holes,'顺序摘要':digest.hexdigest(),
         '端点分布':[[*k,v] for k,v in sorted(hist.items())]}
    print('ALTER',mutants,'HOLES',holes,flush=True)
    if large:
        w=tuple(map(int,re.findall('[123]',Path('lean/Coord141.lean').read_text().split(':= [',1)[1].split(']',1)[0])))
        assert len(w)==141
        ans,size,ss=scan(w,emit=True)
        assert min(ans)==15
        out['长词']={'状态':size,'代价':ans,'动作':ss}
        print('LONG',size,len(ans),ans,flush=True)
    return out

if __name__=='__main__':
    full='--full' in sys.argv
    row=batch(7 if full else 3,full)
    out=json.dumps(row,ensure_ascii=False,sort_keys=True,indent=1)+'\n'
    if full:Path('spectrum.json').write_text(out)
    print('SPECTRUM_OK',sha256(out.encode()).hexdigest())
