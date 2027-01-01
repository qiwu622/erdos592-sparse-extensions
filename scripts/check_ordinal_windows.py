"""独立检查有限支撑的正规形。序数用展开后的非增指数元组，ω 以上的指数用 (ω 系数, 常数项)。"""
from itertools import product, combinations_with_replacement

ZERO, ONE = (), ((0, 0),)
def add(x, y):
    if not y:
        return x
    return tuple(t for t in x if t >= y[0]) + y

def shift(t):
    # 解 1 + s = t。无限 t 时 s=t，包括带非零有限尾项的情形。
    assert t
    return t[1:] if t[0] == (0, 0) else t

def check():
    trials = pairs = intervals = trims = 0
    for a in [(0,1),(0,2),(0,3),(0,8),(1,0),(1,1),(2,0)]:
        D = (a,)
        below = [x for x in product(range(3), range(4)) if x < a]
        offsets = sorted([tuple(reversed(t)) for n in range(5)
                          for t in combinations_with_replacement(below,n)])
        assert all(add(ONE,shift(t)) == t for t in offsets if t)
        for phase in range(4):
            def edge(n):
                x = D*(2*n) + offsets[(n+phase)%len(offsets)]
                y = D*(2*n+1) + offsets[(3*n+phase)%len(offsets)]
                return x,y
            def embed(i):
                n = i.count(a)
                r = i[n:]
                x,y = edge(n)
                return add(y,shift(r)) if r else x
            prev = None
            for n in range(6):
                x,y = edge(n)
                assert x < y and add(y,D) <= edge(n+1)[0]
                assert (embed(D*n),embed(D*n+ONE)) == (x,y)
                pairs += 1
                z = D*(n+1)
                for t in offsets:
                    i = D*n+t
                    cur = embed(i)
                    assert prev is None or prev < cur
                    prev = cur
                    trials += 1
                    assert add(i,D) == z
                    for k in range(4):
                        end = add(i,D+ONE*k)
                        assert (i <= z < z+ONE < end) == (k>=2)
                        assert (i <= z < end) == (k>=1)
                        intervals += 1
                    cut = add(i,ONE)
                    assert i < cut < z and add(cut,D) == z
                    trims += 1
    print('CNF_OK',dict(points=trials, pairs=pairs, intervals=intervals, trims=trims))
    D=((0,1),)
    i=ONE
    assert not (D+ONE < add(i,D+ONE))
    print('REJECT length D+1: i=1, z=ω, z+1 excluded')
    assert add(D,ONE) != D
    print('REJECT shift r instead of r-1: r=1 maps to ω+1 instead of ω')
    assert add(D,ONE*3) == D+ONE*3
    print('REJECT spacing y+3: y=ω, r=4 maps to next first point ω+3')
    assert shift(D+ONE) != D
    print('REJECT removing last finite unit: 1+ω ≠ ω+1')
    assert add(ONE,D) != ONE+D
    print('REJECT concatenation without absorption: 1+ω = ω')

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('禁止关闭断言')
    check()
