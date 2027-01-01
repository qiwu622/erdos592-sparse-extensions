"""多叉间隙树。一个父节点可同时给多个间隙赋值。"""

from functools import cache
from itertools import combinations

from check_ranks import PAIRS, need, pattern, project
from preorder import instance


def grouped(gaps, n, rules, *, binary=False):
    """各组按先序返回；每条比较的首个命中组必须只碰左侧。"""
    if not all(l and r and all(0 <= i < len(gaps) and gaps[i] == n for i in l + r)
               for l, r in rules):
        raise ValueError('非法规则')

    @cache
    def tree(lo, hi, live):
        if lo == hi:
            return ()
        top = max(gaps[lo:hi])
        candidates = tuple(i for i in range(lo, hi) if gaps[i] == top)
        if not live or top > n:
            splits = ((candidates[0],) if binary else candidates,)
        else:
            forbidden = set(i for _, r in live for i in r)
            eligible = tuple(i for i in candidates if i not in forbidden)
            sizes = (1,) if binary else range(1, len(eligible) + 1)
            splits = (g for k in sizes for g in combinations(eligible, k))
        for g in splits:
            pending = tuple((l, r) for l, r in live if not any(i in l for i in g))
            out = [g]
            for a, b in zip((lo,) + tuple(i + 1 for i in g), g + (hi,)):
                here = tuple((l, r) for l, r in pending if any(a <= i < b for i in l + r))
                child = tree(a, b, here)
                if child is None:
                    break
                out.extend(child)
                pending = tuple(rule for rule in pending if rule not in here)
            else:
                assert not pending
                return tuple(out)
        return None

    return tree(0, len(gaps), rules)


def certify(n, rel, actions, *, binary=False):
    shapes = []
    for v in 'ABC':
        gaps, rules = instance(actions, v, n, rel)
        shape = grouped(gaps, n, rules, binary=binary)
        if shape is None:
            return None
        shapes.append(shape)
    check(n, rel, actions, shapes)
    return tuple(shapes)


def check(n, rel, actions, shapes):
    """直接由证书重建带和优先级，并从头检查两两投影。"""
    band, full = pattern(n)
    need(rel <= full, '超出原题比较')
    need(all(u != v for (u, _), (v, _) in zip(actions, actions[1:])), '连续同一角色')
    result = list(actions)
    for v, shape in zip('ABC', shapes, strict=True):
        positions = [i for i, (a, _) in enumerate(actions) if a == v][1:-1]
        need(all(g and tuple(sorted(set(g))) == tuple(g) for g in shape), '组内次序错误')
        need(sorted(i for g in shape for i in g) == list(range(len(positions))), '划分错误')
        for j, g in enumerate(shape):
            need(len({actions[positions[i]][1][0] for i in g}) == 1, '组内带不同')
            for i in g:
                k = positions[i]
                result[k] = (v, (actions[k][1][0], len(shape) - j))

        def replay(lo, hi):
            if lo == hi:
                return ()
            level = max(result[positions[k]][1] for k in range(lo, hi))
            g = tuple(k for k in range(lo, hi) if result[positions[k]][1] == level)
            return (g,) + sum((replay(a, b) for a, b in
                               zip((lo,) + tuple(i + 1 for i in g), g + (hi,))), ())

        need(tuple(tuple(g) for g in shape) == replay(0, len(positions)), '多叉先序错误')
    for pair in PAIRS:
        runs = project(result, pair)
        need(len(runs) == len(band) + 1, '游程数错误')
        need(all(v == pair[i % 2] for i, (v, _) in enumerate(runs)), '角色错误')
        need(all(runs[i][1][0] == band[i] for i in range(2, len(band) - 1)), '投影带错误')
        need(all(runs[i][1] > runs[j][1] for i, j in rel), '投影比较错误')
    return result
