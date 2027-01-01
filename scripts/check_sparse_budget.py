#!/usr/bin/env python3
"""独立有限复核。逐一比较末次更新、逐行选择、限额删边与正常着色的定义。"""
from itertools import product, permutations, combinations
from collections import Counter
from random import Random
from hashlib import sha256

counts = Counter()
digest = sha256()
rng = Random(5921231)

def check_record():
    # k 可以晚于 b。用全称更新定义与首个最小值分别求满足条件的时刻。
    for n in range(1, 7):
        for e in product(range(4), repeat=n):
            counts['枚举'] += 1
            for x in range(4):
                updated = [x <= y and all(z < x or y < z for z in e[:k])
                           for k,y in enumerate(e)]
                for b in range(n):
                    for k in range(n):
                        a = updated[k] and not any(updated[k+1:b+1])
                        # 不再使用更新递推。等价的静态区间条件同时排除重复上界。
                        p = e[:max(k,b)+1]
                        lower = max((z for z in p if z < e[k]), default=-1)
                        t = p.index(e[k]) == k and lower < x <= e[k]
                        assert t == a, (e,x,k,b)
                        if a:
                            assert all(e[j] < x for j in range(b+1) if e[j] < e[k])
                            counts['有效延迟'] += 1
                        counts['延迟测试'] += 1
                        digest.update(bytes([int(a)]))

def check_graphs():
    # 每一张有序简单图都考察，不预先假设无三角形。
    for n in range(1,7):
        pairs = list(combinations(range(n), 2))
        for bits in range(1 << len(pairs)):
            edges = [p for j,p in enumerate(pairs) if bits >> j & 1]
            out = [{y for z,y in edges if z == x} for x in range(n)]
            d = max(map(len, out))
            colours = [-1]*n
            for x in reversed(range(n)):
                ban = {colours[y] for y in out[x]}
                colours[x] = min(set(range(n+1))-ban)
            assert max(colours) <= d and min(colours) >= 0
            assert all(colours[x] != colours[y] for x,y in edges)
            if max(colours) == d:
                counts['取到贪心界'] += 1
            # 直接构造 H 的邻接矩阵，与按右端点排序后的列表取前 g(x) 个比较。
            code = list(range(n))
            rng.shuffle(code)
            order = sorted(range(n),key=code.__getitem__)
            g = [rng.randrange(n+2) for _ in range(n)]
            allowed = {(x,y) for x in range(n) for y in order[:g[x]] if x < y}
            cut = {(x,y) for x,y in edges if code[y] < g[x]}
            assert cut == allowed.intersection(edges)
            for y in range(n):
                assert sum(x == y for x,z in cut) <= g[y]
                assert all(g[x] <= code[y] for x in range(y) if (x,y) not in allowed)
            counts['全部图'] += 1
            counts['删边'] += len(edges)-len(cut)
            digest.update(bytes(colours+g+code))

def row_instance(order, forbidden, floors):
    # 独立实现。每步只记已选点，另按 Lean 状态的加法更新规则重放，比较两者。
    n = len(order)
    rule = {}
    for (i,a),(j,b) in forbidden:
        rule[i,a,j] = max(rule.get((i,a,j),0),b)
        rule[j,b,i] = max(rule.get((j,b,i),0),a)
    state = [0]*n
    chosen = {}
    for i in order:
        direct = sum(a+rule.get((j,a,i),0) for j,a in chosen.items())
        assert direct == state[i]
        x = 1+max(direct,floors[i])
        assert x > floors[i] and all(a < x for a in chosen.values())
        for j,a in chosen.items():
            assert ((j,a),(i,x)) not in forbidden and ((i,x),(j,a)) not in forbidden
        chosen[i] = x
        for j in range(n):
            state[j] += x + rule.get((i,x,j),0)
    digest.update(str(sorted(chosen.items())).encode())
    counts['选点情形'] += 1
    counts['选点'] += n

def check_rows():
    # 两任务有向禁边的所有小表，另测不同副本、空时刻和非均匀下界。
    pairs = [((i,a),(1-i,b)) for i in range(2) for a in (1,2) for b in (1,2,3)]
    for bits in range(1<<len(pairs)):
        forb = {p for j,p in enumerate(pairs) if bits>>j & 1}
        for order in permutations(range(2)):
            for floors in product(range(2),repeat=2):
                row_instance(order,forb,floors)
    for _ in range(400):
        n = rng.randrange(3,19)
        times = rng.sample(range(5*n),n)
        o = sorted(range(n),key=times.__getitem__)
        edges = {((rng.randrange(n),rng.randrange(20)),(rng.randrange(n),rng.randrange(20)))
                 for _ in range(10*n)}
        row_instance(o,edges,[rng.randrange(10) for _ in range(n)])

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('需要开启 Python 断言')
    check_record()
    check_graphs()
    check_rows()
    for k,v in sorted(counts.items()):
        print(k,v)
    print('证书摘要',digest.hexdigest())
    print('有限复核通过。无穷结论由 Lean 证明，超出本程序的枚举范围。')
