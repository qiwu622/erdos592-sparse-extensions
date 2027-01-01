"""逐点预算证明的有限交叉检查。只用 Python 标准库，单线程，不读取 Lean 文件。"""
from collections import Counter
from itertools import product
import hashlib, json, random
from pathlib import Path

assert __debug__, '检查必须保留断言'
rng = random.Random(5920101)
inf = float('inf')
stats, examples = Counter(), {}

def record(e,x):
    """在线扫描，等值不更新。"""
    upper,events = inf,set()
    for i,t in enumerate(e):
        if x <= t < upper:
            upper=t
            events.add(i)
    return events

def witness(e,x,a,b,d):
    """直接搜索定义中的 i、k，不使用在线极小值。"""
    return any(x<=e[k]<e[i] and all(z<x or z>=e[i] for z in e[:b+1])
               for i in range(a+1) for k in range(d+1))

def quiet(events,a,b,d):
    return not any(a<j<=b for j in events) and any(b<j<=d for j in events)

def windows():
    for m,n in ((2,6),(3,5),(4,5)):
        for e in product(range(m), repeat=n):
            stats['枚举字']+=1
            for x in range(m+1):
                u=record(e,x)
                val=[min((t for t in e[:i+1] if x<=t),default=inf) for i in range(n)]
                for a in range(n):
                    for b in range(a,n):
                        for d in range(n):
                            p=witness(e,x,a,b,d)
                            q=any(j<=a for j in u) and quiet(u,a,b,d)
                            s=val[a]!=inf and val[a]==val[b] and val[d]<val[b]
                            assert p==q==s,(e,x,a,b,d,p,q,s)
                            stats['窗口']+=1
                            stats['有改进窗口']+=p
                            stats['首见早界不可缺于等价式']+=quiet(u,a,b,d) and not p
    assert stats['有改进窗口'] and stats['首见早界不可缺于等价式']

def cross():
    # 完整枚举三时刻的所有事件表，独立给每点三种标号。无需假设 l≤h。
    verts=list(product(range(3),range(3),range(3),range(8)))
    def edge(x,y):
        lo,hi,_,ev=x
        l,h,d,_=y
        return lo<=h and d<=hi and quiet([i for i in range(3) if ev>>i&1],l,h,d)
    rows=[{j for j,y in enumerate(verts) if edge(x,y)} for x in verts]
    for r in rows:
        for j in r:
            assert r.isdisjoint(rows[j])
            stats['交错表两步路']+=len(rows[j])
    stats['交错表有序三元组']=len(verts)**3
    assert stats['交错表两步路']

def compress():
    for seq in product(range(5),repeat=5):
        old=-1
        for n in range(6):
            k=next((j for j,t in enumerate(seq[:n]) if t>=n),n)
            feasible=[l for l in range(n+1) if max(seq[:l],default=-1)<n]
            assert k==max(feasible) and k>=old
            old=k
            for d in range(5):
                if k<=d:assert n<=max(d,*seq[:d+1])
            stats['换编号及最大初段']+=1
    for i in range(500):
        n=rng.randrange(3,22)
        e=list(range(n))
        rng.shuffle(e)
        target=rng.sample(range(n+7),n)
        price=[rng.randrange(n+1) for _ in e]
        tau=[target[y] for y in e]
        for x,g in enumerate(price):
            k=next((j for j,t in enumerate(tau[:g]) if t>=g),g)
            allowed={y for y in e if target[y]<g}
            assert set(e[:k])<=allowed and len(allowed)<=g
            for d in (0,1,3,n):
                assert (min(g,target[x])<=d)==(g<=d or target[x]<=d)
            stats['列删边及截断']+=1

def overlapping():
    def pair(a,b):return (a+b)**2+a
    # 同一任务、相同或相交的候选集合、跳号、不同组和界同时出现。
    for rep in range(80):
        m,k,s=rng.randrange(2,7),rng.randrange(2,5),rng.randrange(1,5)
        jobs=list(product(range(m),range(k),range(s)))
        jobs.sort(key=lambda a:pair(a[0],pair(*a[1:])))
        assert len({pair(i,pair(j,b)) for i,j,b in jobs})==len(jobs)
        masks=[rng.randint(1,15) for _ in range(m)]
        masks[1]=masks[0]
        good=lambda i,x: masks[i]>>(x%4)&1
        owner={}
        limit=(len(jobs)+s+1)*4
        for i,j,b in jobs:
            x=next(x for x in range(b+1,limit) if good(i,x) and x not in owner)
            owner[x]=j
        for i,j,b in jobs:
            assert any(own==j and x>b and good(i,x) for x,own in owner.items())
        # 另一份实现用反向增广路直接检查不同请求可取不同点。
        match={}
        def insert(q,seen):
            i,_,b=jobs[q]
            for x in range(limit-1,b,-1):
                if x in seen or not good(i,x):continue
                seen.add(x)
                if x not in match or insert(match[x],seen):
                    match[x]=q
                    return True
            return False
        assert all(insert(q,set()) for q in range(len(jobs)))
        assert len(match)==len(jobs)==len(owner)
        stats['重叠请求组实例']+=1
        stats['不同代表']+=len(owner)

def graph(name,e,f,p,z,g):
    n=len(f)
    assert all(i in e for i in range(n))
    c=[e.index(x) for x in range(n)]
    mark=[a+b for a,b in zip(f,p)]
    stop=[a+b for a,b in zip(mark,c)]
    seq=e+[max(e)]*(1+max(stop))
    us=[record(seq,x) for x in range(n)]
    def edge(x,y):
        a,b,d=f[y],mark[y],c[y]
        if name=='枢轴':
            core=f[x]<a and d<p[x]
            fast=core and any(j<=a for j in us[x]) and quiet(us[x],a,b,d)
            slow=core and witness(seq,x,a,b,d)
        elif name=='延迟':
            core=mark[x]<a and stop[y]<stop[x]
            last=max((j for j in us[x] if j<=stop[y]),default=-1)
            fast=core and a<last<b
            def upd(i):
                return seq[i]>=x and all(t<x or seq[i]<t for t in seq[:i])
            slow=core and any(upd(i) and not any(upd(k) for k in range(i+1,stop[y]+1))
                              for i in range(a+1,b))
        else:
            fast=f[x]<a and z[y]<p[x]<d<z[x]
            slow=f[x]<f[y] and p[x] in range(z[y]+1,c[y]) and c[y] in range(z[x])
        assert fast==slow,(name,x,y)
        return fast
    out=[]
    for x in range(n):
        raw={y for y in range(x+1,n) if edge(x,y)}
        targets={y for y in raw if c[y]<g[x]}
        assert targets==raw.intersection(e[:g[x]]) and len(targets)<=g[x]
        stats[name+'截掉边']+=len(raw-targets)
        stats[name+'保留边']+=len(targets)
        out.append(targets)
    for x,ys in enumerate(out):
        for y in ys:
            assert ys.isdisjoint(out[y]),(name,e,x,y,ys,out[y])
            for w in out[y]:
                stats[name+'两步路']+=1
                examples.setdefault(name,dict(e=e,f=f,p=p,z=z,g=g,path=[x,y,w]))
    stats[name+'图']+=1

def graphs():
    # 三份含辅助点的专门例子。编号 c 是第一次出现的位置。
    graph('枢轴',[4,1,4,3,4,4,0,2],[0,0,1,2,3],[8,0,4,0,0],[0]*5,[8,0,4,0,0])
    e=[5]*21
    for i,x in [(2,1),(5,3),(6,4),(14,2),(20,0)]:e[i]=x
    graph('延迟',e,[0,0,1,2,4,5],[0,0,2,1,2,0],[0]*6,[17,0,7,0,0,0])
    graph('栅栏',[3,3,2,3,0,1],[0,1,2,3],[4,1,0,0],[6,3,0,0],[7,3,0,0])
    for _ in range(1200):
        n=rng.randrange(5,12)
        e=list(range(n))
        rng.shuffle(e)
        for __ in range(rng.randrange(7)):e.insert(rng.randrange(len(e)+1),rng.randrange(n))
        f=sorted(rng.randrange(n+1) for i in range(n))
        p,z,g=([rng.randrange(n+4) for i in range(n)] for j in range(3))
        for name in ('枢轴','延迟','栅栏'):graph(name,e,f,p,z,g)
    for name in ('枢轴','延迟','栅栏'):
        assert stats[name+'截掉边'] and stats[name+'两步路'] and stats[name+'保留边'],name

def mutations():
    rows=[
      ('bound',[3,3,3,0,1,2],[0,1,2],[0,0,0],1,2),
      ('silence',[4,4,4,3,2,4,4,0,1],[0,1,2],[9,5,0],1,2),
      ('later',[0,1,2],[0,1,2],[3,3,3],1,2),
      ('order',[4,1,3,4,4,0,2],[0,0,1,0,0],[7,0,3,0,0],2,3)]
    for omit,e,f,p,y,z in rows:
        fails=set()
        for v,w in ((0,y),(0,z),(y,z)):
            a,b,d=f[w],f[w]+p[w],e.index(w)
            u=record(e+[0]*(b+1),v)
            clauses=dict(order=f[v]<a,bound=d<p[v],budget=d<10,
                early=any(j<=a for j in u),silence=not any(a<j<=b for j in u),
                later=any(b<j<=d for j in u))
            fails.update(k for k,u in clauses.items() if not u)
        assert fails=={omit}
        assert omit=='order' or f[0]<=f[y]<=f[z]
        stats['只删一项的三角']+=1
    # 删去预算条件，只能破坏度数界。这里 g(0)=0 却有蓝边。
    assert witness([2,2,0,1],0,1,1,3) and 3<4 and not 3<0

if __name__=='__main__':
    windows();cross();compress();overlapping();graphs();mutations()
    print('脚本摘要',hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    print(json.dumps(stats,ensure_ascii=False,sort_keys=True,indent=1))
    print('两步路见证',json.dumps(examples,ensure_ascii=False,sort_keys=True))
    print('有限交叉检查通过。有限图不验证无限命中性。')
