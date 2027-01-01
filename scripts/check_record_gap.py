"""独立检查记录染色。枚举按时刻从零开始，可重复。只在有限序上检查边谓词与反例。"""
from itertools import combinations,permutations,product
from random import Random
from collections import Counter
from hashlib import sha256

def direct(e,x):
    # 逐个应用原始全称定义，不做扫描。
    return [j for j,b in enumerate(e) if b>=x and
            all(v<x or b<v for v in e[:j])]

def last(e,x,b):
    # 由已见后继中的最小值和首次出现时刻直接给出末次更新。
    return min(((u,i) for i,u in enumerate(e[:b+1]) if u>=x),default=(None,-1))[1]

def scan(e,x):
    best=max(e)+1; out=[]
    for i,z in enumerate(e):
        if x<=z<best:
            out.append(i)
            best=z
    return out

def check(e,counts,h):
    for x in range(max(e)+1):
        if x not in e:continue
        marks=direct(e,x)
        assert marks==scan(e,x) and marks[-1]==e.index(x)
        for b in range(len(e)+2):
            z=last(e,x,b)
            assert z==max((j for j in marks if j<=b),default=-1)
            h.update(bytes((x,b,z+1)))
            counts['cutoffs']+=1
    counts['lists']+=1

def colour(e,f,g,code,counts,fail,h):
    n=len(f); p=[a+b for a,b in zip(f,g)]
    caps=[p[i]+code[i] for i in range(n)]
    R=[scan(e,x) for x in range(n)]
    assert all(e[code[i]]==i for i in range(n))
    for x,y in combinations(range(n),2):
        A=p[x]<f[y]
        B=caps[y]<caps[x]
        v=[k for k in R[x] if f[y]<k<p[y]]
        C=bool(v)
        D=any(all(j<=k or j>caps[y] for j in R[x]) for k in v)
        z=last(e,x,caps[y])
        assert D==(f[y]<z<p[y])
        if A and B and D:
            assert code[y]<caps[x]
            counts['edges']+=1
        counts['pairs']+=1
        h.update(bytes([int(A and B and D)]))
        for mode,ok in (('full',A and B and D),('no_gap',A and B and C),
                        ('no_stop',A and D),('no_separation',B and D),
                        ('no_update',A and B)):
            if ok:tables[mode].add((x,y))
    for mode,graph in tables.items():
        if mode not in fail:
            for x,y,z in combinations(range(n),3):
                if (x,y) in graph and (x,z) in graph and (y,z) in graph:
                    assert mode!='full'
                    fail[mode]=(e,f,g,code,(x,y,z),[R[i] for i in (x,y,z)])
                    break
        graph.clear()
    counts['graphs']+=1

def row_test():
    # 网格嵌入有理数顺序的截断。r 行的上确界编码为 (r,1)。
    # 枚举稀疏有重复，截止时刻之后按指定行补入一个新点。
    rng=Random(59211); tested=0
    for n in range(15):
        rows=list(range(3*n+8))
        for b in (0,1,n,2*n+7,100):
            e=[(rng.choice(rows),rng.randint(0,2000)) for _ in range(n+1)]
            i=next(i for i in rows if all(v[0]!=i for v in e))
            e+=[(i,10000)]
            k=len(e)-1
            while len(e)<=b:
                e.append(rng.choice([(i,10000),(rng.choice(rows),rng.randrange(8000))]))
            x=(i,1+max([0]+[t for r,t in e if r==i and t<10000]))
            e.append(x)
            u=direct(e,x)
            assert k>n and k in u and e.index(x)>b and not any(k<j<=b for j in u)
            tested+=1
    return tested

if __name__=='__main__':
    if not __debug__:raise SystemExit('需要开启断言')
    tables={k:set() for k in ['full','no_gap','no_stop','no_separation','no_update']}
    rng=Random(592);counts=Counter();fail={};h=sha256()
    for n in range(1,8):
        for e in permutations(range(n)):check(e,counts,h)
    for n in range(1,8):
        for e in product(range(3),repeat=n):check(e,counts,h)
    for _ in range(3200):
        n=rng.randrange(4,18)
        e=list(range(n))+rng.choices(range(n),k=2*n)
        rng.shuffle(e)
        code=[rng.choice([j for j,u in enumerate(e) if u==i]) for i in range(n)]
        f=sorted(rng.choices(range(n+1),k=n))
        g=rng.choices(range(n+3),k=n)
        colour(e,f,g,code,counts,fail,h)
    print(dict(counts),h.hexdigest(),'row_samples',row_test())
    for mode in sorted(fail):
        print(mode,*fail[mode])
    print('未找到变异三角',sorted(set(tables)-set(fail)-{'full'}))
    print('CHECK_RECORD_OK')
