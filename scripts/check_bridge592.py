"""独立有限复核。不导入旧枚举器或证明数据。用 python3 -B 运行。"""
from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random

if not __debug__:
    raise RuntimeError("需要启用断言")

def triple(left, right):
    """三对投影分别指定一条全序链。只加相邻边，Kahn 排序后重读三条链。"""
    m = len(left)
    adj = [[] for _ in range(3*m)]
    deg = [0]*(3*m)
    orders = []
    for a,b in ((0,m),(0,2*m),(m,2*m)):
        order = [None]*(2*m)
        for i,(x,y) in enumerate(zip(left,right)):
            order[x], order[y] = a+i, b+i
        for s,t in zip(order,order[1:]):
            adj[s].append(t)
            deg[t] += 1
        orders.append(order)
    ready = [v for v,d in enumerate(deg) if not d]
    result = []
    while ready:
        v = ready.pop()
        result.append(v)
        for w in adj[v]:
            deg[w] -= 1
            if deg[w] == 0:
                ready.append(w)
    if len(result)<3*m:
        return False
    for order in orders:
        vs = set(order)
        assert [v for v in result if v in vs] == order
    return True

def interleavings(limit=10):
    num = tests = moves = 0
    P = F = 0
    for m in range(1,limit+1):
        grouped = Counter()
        bad = finite = 0
        for l in combinations(range(2*m),m):
            r = tuple(v for v in range(2*m) if v not in l)
            ok = triple(l,r)
            first,last = l[0]<r[0], l[-1]>r[-1]
            grouped[first,last,ok] += 1
            num += 1
            if not first or ok:
                continue
            bad += 1
            finite += last
            # 同型过载。小宽度遍历多种共同前缀，较大宽度只验空前缀。
            for k in range(9-m if m<=7 else 1):
                prefix = tuple(range(k))
                x = prefix + tuple(v+k for v in l)
                y = prefix + tuple(v+k for v in r)
                assert len(x)>=3 and x<y
                c = y[-1]
                assert c>x[1] and c not in x
                d = (3*x[0]+7*x[1]+1)%6
                xx = tuple(v if v<c else v+d for v in x)
                assert xx[:2] == x[:2]
                ys = set()
                for offset in range(d+1):
                    yy = y[:-1]+(c+offset,)
                    labels = sorted(set(xx+yy))
                    ids = {w:i for i,w in enumerate(labels)}
                    assert tuple(ids[t] for t in xx) == x and tuple(ids[t] for t in yy) == y
                    assert xx<yy and set(xx).intersection(yy) == set(prefix)
                    ys.add(yy)
                assert len(ys) == d+1
                moves += len(ys)
                tests += 1
        for a,b in product((False,True),repeat=2):
            expected = (3**(m-1)-1)//2 + int(a!=b)
            choices = comb(2*m-2,m-int(a)-int(b)) if m>=int(a)+int(b) else 0
            assert grouped[a,b,True]==expected
            assert grouped[a,b,False]+expected == choices
        assert bad == comb(2*m-1,m)-3**(m-1)
        assert finite == comb(2*m-2,m)-(3**(m-1)-1)//2
        P += bad
        F += finite
        print(f"宽度 {m:2}  交织 {sum(grouped.values()):6}  新增 {bad:5} {finite:5}  累计 {P:5} {F:5}")
    print("交织总数",num,"过载验证",tests,"移动后邻点",moves)

def pair(a,b):
    return (a+b)**2+a

def index(x):
    r = 0
    for v in reversed(x):
        r = pair(v,r)
    return r

def fence_test():
    rng = Random(592)
    total = edges = paths = count = blocked = 0
    for n,side in ((4,7),(5,4),(6,4)):
        vs = list(product(range(side),repeat=n))
        labels = [index(x) for x in vs]
        assert len(set(labels)) == len(vs)
        # 通过区间生成潜在后邻点，再与直接关系的笛卡儿积逐个比对。
        lookup = {x:i for i,x in enumerate(vs)}
        rel = []
        for i,x in enumerate(vs):
            cuts = (range(x[0]+1,side),range(side),range(x[1]),range(x[1]+1,x[2]))
            row = [lookup[y] for y in product(*cuts,*([range(side)]*(n-4)))]
            assert row == [j for j,y in enumerate(vs) if x[0]<y[0] and y[2]<x[1]<y[3]<x[2]]
            rel.append(row)
        total += len(vs)**2
        # 原编号和有限截断上的按编号重新编号，二者都为单射。
        dense = {x:i for i,x in enumerate(sorted(labels))}
        for code in (labels,[dense[x] for x in labels]):
            for policy in range(5):
                if policy == 0:
                    g = [max(code)+1]*len(vs)
                elif policy == 1:
                    g = [code[rng.randrange(len(vs))]+rng.randrange(2) for _ in vs]
                elif policy == 2:
                    g = [code[(i*73+11)%len(vs)] if sum(x)%2 else 0 for i,x in enumerate(vs)]
                elif policy == 3:
                    g = [code[(x[0]*11+x[1]*5)%len(vs)] for x in vs]
                else:
                    g = [code[rng.choice(row)] if row else 0 for row in rel]
                adj = []
                for i,row in enumerate(rel):
                    dest = {j for j in row if code[j]<g[i]}
                    assert len(dest)<=g[i] and all(i<j for j in dest)
                    assert all((j in dest)==(code[j]<g[i]) for j in row)
                    edges += len(dest)
                    blocked += len(row)-len(dest)
                    adj.append(dest)
                for i,dest in enumerate(adj):
                    for j in dest:
                        assert adj[j].isdisjoint(dest)
                        paths += len(adj[j])
                count += 1
    assert edges and paths and blocked
    print("元组点对",total,"预算图",count,"蓝边",edges,"删边",blocked,"无捷径二步路",paths)

def deletion_test():
    # 四个大小为 4 的有序块，每个点在其余任一块内有至多一个禁邻点。
    # 遍历所有优先级顺序，用不同的排列产生不兼容的块间匹配。
    from itertools import permutations
    rng = Random(8592)
    checks = 0
    for _ in range(150):
        bad = [set() for _ in range(16)]
        for a,b in combinations(range(4),2):
            perm = list(range(4))
            rng.shuffle(perm)
            for u,v in enumerate(perm):
                x,y = 4*a+u,4*b+v
                bad[x].add(y)
                bad[y].add(x)
        for order in permutations(range(4)):
            chosen = {}
            for i in order:
                chosen[i] = next(x for x in range(4*i,4*i+4) if bad[x].isdisjoint(chosen.values()))
            w = [chosen[i] for i in range(4)]
            assert all(x<y and y not in bad[x] for x,y in combinations(w,2))
            checks += 1
    print("逐点避开删边的排程",checks)

def fusion_test():
    # 直接穷举所有点各自可命中的目标组表。某个组必须被足够多的点共同避开。
    cases = 0
    for d,k in ((0,5),(1,6),(2,5),(3,4)):
        masks = range((1<<(d+1))-1)
        for votes in product(masks, repeat=k):
            missed = [next(i for i in range(d+1) if not m>>i&1) for m in votes]
            best = max(range(d+1),key=missed.count)
            keep = [j for j in range(k) if missed[j]==best]
            assert len(keep)*(d+1)>=k
            assert all(not (votes[j]>>best&1) for j in keep)
            cases += 1
    # 多次筛选的组合，先固定源点表，再仅按余类保留后续原块。
    rng = Random(4592)
    rounds = 0
    for _ in range(180):
        blocks = list(range(720))
        saved = []
        while len(blocks)>1:
            i,tail = blocks[0],blocks[1:]
            d = 1+rng.randrange(4)
            target = [set(rng.sample(range(i+1,720),min(d,719-i))) for _ in range(17)]
            groups = [tail[r::d+1] for r in range(d+1)]
            keepers = [[j for j,t in enumerate(target) if t.isdisjoint(U)] for U in groups]
            r = max(range(d+1),key=lambda r:len(keepers[r]))
            assert len(keepers[r])*(d+1)>=len(target)
            saved.append((i,[target[j] for j in keepers[r]]))
            blocks = groups[r]
            rounds += 1
        for (i,X),(j,_) in combinations(saved,2):
            assert i<j and all(j not in t for t in X)
    print("有限组目标表",cases,"跨块筛选轮数",rounds)

if __name__=="__main__":
    interleavings()
    fence_test()
    deletion_test()
    fusion_test()
    print("全部有限检查通过。无穷结论另见证明。")
