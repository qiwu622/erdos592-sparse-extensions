"""独立检查扫描 JSON。只读 Lean 声明和数据文件，不使用生成器或搜索器。"""
from ast import literal_eval
from collections import Counter
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
EDGES = ((0, 1), (0, 2), (1, 2))


def require(value, reason):
    if not value:
        raise ValueError(reason)


def read_input(n):
    templates = (ROOT/'lean/BinaryWitnesses.lean').read_text()
    tests = (ROOT/'lean/BinaryForcing.lean').read_text()
    match = re.search(rf'^def t{n} : Template := ⟨(.+)⟩$', templates, re.M)
    size, bands, allowed = literal_eval(match[1])
    cs = [] if n == 4 else literal_eval(re.search(
        rf'^def sufficient{n} : List Comparison := (.+)$', tests, re.M)[1])
    require(len(bands) == 2*size - 3 and set(cs) <= set(allowed), 'Lean 模板不一致')
    return 2*size - 1, bands, cs


def strict_object(kvs):
    obj = dict(kvs)
    require(len(obj) == len(kvs), '键重复')
    return obj


def other(e, i):
    # 用第三个顶点和当前角色确定另一条边。
    return EDGES.index(tuple(sorted((3-sum(EDGES[e]), EDGES[e][i % 2]))))


def together(p):
    actors = [ends[i % 2] for ends, i in zip(EDGES, p)]
    return [(e, f) for e, f in EDGES if actors[e] == actors[f]]


def covers(src, target):
    p, slots, hist = src[:3]
    q, caps, kept = target[:3]
    return (p == q and all(r in hist for r in kept) and
            all(s is None or (c is not None and set(c) <= set(s))
                for s, c in zip(slots, caps)))


def validate(n, obj):
    last, bands, cs = read_input(n)
    levels = dict(enumerate(bands, 2))
    require(set(obj) == {'template', 'sufficient', 'layers'} and
            type(obj['template']) is int and obj['template'] == n and
            json.dumps(obj['sufficient']) == json.dumps(cs), '模板或比较集错误')
    layers = obj['layers']
    require(type(layers) is list and 0 < len(layers) <= 3*last+1, '层数错误')
    require(type(layers[0]) is list and len(layers[0]) == 1, '首层错误')
    stats = Counter()
    needed = {(0, 1)}

    def nat(k, maxval):
        return type(k) is int and 0 <= k <= maxval

    def valid_cap(cap):
        return type(cap) is list and all(nat(k, last) for k in cap) and cap == sorted(set(cap))

    def terminal(p):
        return p[1] == p[2] == last

    def contact(cap, i, j):
        if i not in levels or j not in levels or levels[i] < levels[j]:
            return []
        if levels[i] > levels[j]:
            return cap
        upper = {k for k, low in cs if low == j}
        return sorted(upper if cap is None else upper.intersection(cap))

    def conflict(x, y):
        e, i, u = x
        f, j, v = y
        return other(e, i) == f and other(f, j) == e and i in v and j in u

    for depth, rows in enumerate(layers):
        require(type(rows) is list, '层格式错误')
        for row in rows:
            require(type(row) is list and len(row) == 5, '行格式错误')
            p, slots, hist, a, b = row
            require(type(p) is list and len(p) == 3 and all(nat(i, last) for i in p)
                    and sum(p) == depth and not terminal(p), '位置或终态错误')
            require(type(slots) is list and len(slots) == 3 and
                    all(k is None or valid_cap(k) for k in slots), '槽格式错误')
            require(type(hist) is list, '历史格式错误')
            for rec in hist:
                require(type(rec) is list and len(rec) == 3, '记录格式错误')
                e, i, u = rec
                require(nat(e, 2) and nat(i, p[e]-1) and valid_cap(u) and u and
                        max(u) >= p[other(e, i)], '历史位置错误')
            for step, idx in enumerate((a, b), 1):
                j = depth+step
                require(nat(idx, len(layers[j]) if j < len(layers) else 0), '引用越界')
    require(covers(([0]*3, [None]*3, []), layers[0][0]), '初态无覆盖')
    for depth, rows in enumerate(layers):
        for idx, row in enumerate(rows, 1):
            require((depth, idx) in needed, '未引用表项')
            p, slots, hist, a, b = row
            stats['rows'] += 1
            stats['actions'] += 6
            pairs = together(p)
            stats['no_contact'] += 6-4*len(pairs)
            used = set()
            for e, f in pairs:
                caps = list(slots)
                for r, s in ((e, f), (f, e)):
                    caps[r] = contact(slots[r], p[r], p[s])
                # 同步动作可由两个不同读头各发起一次。
                for moved in ((e,), (f,), (e, f), (f, e)):
                    if any(p[k] == last or caps[k] is None for k in moved):
                        stats['blocked'] += 1
                        continue
                    fresh = [[k, p[k], caps[k]] for k in sorted(moved) if caps[k]]
                    records = fresh + hist
                    if any(conflict(x, y) for x in fresh for y in records):
                        stats['conflict'] += 1
                        continue
                    q = [i + (k in moved) for k, i in enumerate(p)]
                    require(not terminal(q), '可达终态')
                    if not together(q):
                        stats['stuck'] += 1
                        continue
                    pending = [None if k in moved else c for k, c in enumerate(caps)]
                    live = [r for r in records if max(r[2]) >= q[other(*r[:2])]]
                    delta = len(moved)
                    ref = (a, b)[delta-1]
                    require(ref > 0, '缺少引用')
                    target = layers[depth+delta][ref-1]
                    require(covers((q, pending, live), target),
                            f'后继弱化错误 {depth}/{idx} -> {depth+delta}/{ref}')
                    needed.add((depth+delta, ref))
                    used.add(delta)
                    stats['step'+str(delta)] += 1
            require(used == {d for d, r in enumerate((a, b), 1) if r}, '无用引用')
    require(sum(stats[k] for k in ('no_contact','blocked','conflict','stuck','step1','step2'))
            == stats['actions'], '动作计数错误')
    return stats


def corruptions(obj):
    layers = obj['layers']
    first = layers[0][0]
    yield first, 3, 0, '缺少引用'
    yield first, 4, 0, '缺少引用'
    yield first, 3, True, '引用越界'
    yield first, 4, len(layers[2])+1, '引用越界'
    yield first, 0, [0, 0, 1], '位置或终态错误'
    yield obj, 'sufficient', obj['sufficient']+[[2, 2]], '模板或比较集错误'
    # 首个单步只重置 AB，AC 与 BC 此后的槽不能倒退到未覆盖。
    child = layers[1][first[3]-1]
    yield child[1], 1, None, '后继弱化错误'
    yield child, 2, [[0, 0, [2]]], '后继弱化错误'
    yield first, 4, 2 if first[4] == 1 else 1, '后继弱化错误'


def main():
    total = Counter()
    rejected = 0
    for n in range(1, 5):
        data = json.loads((ROOT/f'experiments/scan{n}.json').read_text(), object_pairs_hook=strict_object)
        stats = validate(n, data)
        print('模板', n, '层数', len(data['layers']), dict(stats), flush=True)
        total.update(stats)
        for container, key, bad, reason in corruptions(data):
            original = container[key]
            container[key] = bad
            try:
                validate(n, data)
            except ValueError as err:
                require(str(err).startswith(reason), f'损坏测试错误原因不符 {reason} {err}')
                rejected += 1
            else:
                raise ValueError(f'损坏证书被接受 {reason}')
            finally:
                container[key] = original
    print('SCAN_CHECK_OK', dict(total), 'REJECTED', rejected)


if __name__ == '__main__':
    main()
