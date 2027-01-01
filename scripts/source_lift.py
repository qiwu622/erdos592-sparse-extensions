#!/usr/bin/env python3
"""来源投影的独立双向闭包、统一编码和逐头见证。"""
from functools import lru_cache
from collections import deque
from source_heads import read_data
from source_cover import read_headers, DIRECT, ensure

data = read_data()
T = {int(k): v for k, v in data['table'].items()}
start = data['final'][0][50] ^ 1
ensure(start == 3170 and T[0] == [0, 0, 0], '初态或死状态不符')
A = frozenset(q for q in T if q % 2)


def walk(w, q=start):
    for x in w:
        q = T[q][int(x)-1]
    return q


def source(w):
    return ''.join(str(i % 2) for i, a in enumerate(w) if a == '3')


@lru_cache(None)
def pre(r, a):
    return frozenset(q for q in T if T[q][a-1] in r)


def step(s, a):
    q, r, b = s
    return T[q][a-1], pre(r, a), 1-b


def accepts(s, z):
    q, r, b = s
    return not b and T[q][z-1] % 2 == 1 and T[start][z-1] in r


seed = step((start, A, 0), 1)


def reach(S):
    """对不改变来源串的 1、2 求闭包。"""
    todo = []
    seen = set()
    def add(s):
        if s[0] and s[1] and s not in seen:
            todo.append(s)
            seen.add(s)
    for s in S:
        add(s)
    for s in todo:
        for a in (1, 2):
            add(step(s, a))
    return frozenset(seen)


def advance(S, b):
    return reach(step(s, 3) for s in S if s[2] == b)


def project():
    init = reach([seed])
    sets = [init]
    for S in sets:
        for b in (0, 1):
            R = advance(S, b)
            if R not in sets:
                sets.append(R)
    print('来源子集', len(sets), '合计', sum(map(len, sets)), '并集', len(set.union(*map(set, sets))))
    # 与直接模式的导数及正向统一构造做同步积。逐条检查两个后继。
    P = '11'
    blocks = ['2132', '1312']
    ensure(walk(P*2) == walk(P), '前缀非幂等')
    rows = [(init, 0, tuple(DIRECT.values()), walk(P))]
    fw = set()
    for S, mask, ds, q in rows:
        fw.add((mask, ds, q))
        for z in (1, 2):
            wanted = mask == 3 and (z == 1 or not any(p.nullable() for p in ds))
            ensure(any(accepts(s, z) for s in S) == wanted == bool(walk(str(z), q) % 2),
                   ('来源或编码不符', mask, ds, q, z))
        for b, block in enumerate(blocks):
            s = (advance(S, b), mask | 1 << b, tuple(y for p in ds for y in p.derive(str(b))),
                 walk(block, q))
            if s not in rows:
                rows.append(s)
    bw = [(0, walk(str(z))) for z in (1, 2)]
    for mask, q in bw:
        r = walk(P, q)
        ensure(r == walk(P, r) and bool(r % 2) == (mask == 3), ('反向不符', mask, q))
        for b, block in enumerate(blocks):
            s = mask | 1 << b, walk(block[::-1], q)
            if s not in bw:
                bw.append(s)
    print('同步积', len(rows), '正向', len(fw), '反向', len(bw))


def shortest(t, z):
    # 前端已固定 1，搜索内部，终点单独补 z。后向条件记录整段反词的接受逆像。
    init = seed, 0
    reps = {init: '1'}
    todo = deque([init])
    while todo:
        s, i = todo.popleft()
        w = reps[s, i]
        if i == len(t) and accepts(s, z):
            return w+str(z)
        for a in (1, 2, 3):
            if a == 3 and (i == len(t) or int(t[i]) != s[2]):
                continue
            r = step(s, a)
            key = r, i+(a == 3)
            if r[0] and r[1] and key not in reps:
                reps[key] = w+str(a)
                todo.append(key)
    raise ValueError(('无解', t, z))


def witnesses():
    for z, heads in read_headers().items():
        for k, p in heads.items():
            t = p.t
            w = shortest(t, z)
            ensure(w[0] == '1' and w[-1] == str(z) and len(w) % 2 and source(w) == t
                   and walk(w) % 2 and walk(w[::-1]) % 2, ('见证不合法', k, w))
            hits = {j for j, h in heads.items() if h.matches(t) or (z == 1 and h.matches(t[::-1]))}
            ensure(hits == {k} and (z == 1 or not any(d.matches(t) for d in DIRECT.values())),
                   ('独占性失败', k, hits))
            print(k, '1'+str(z), t, len(w), w, walk(w), walk(w[::-1]))


if __name__ == '__main__':
    project()
    witnesses()
    print('SOURCE_LIFT_OK')
