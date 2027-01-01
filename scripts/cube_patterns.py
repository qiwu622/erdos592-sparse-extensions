"""枚举树中两条三元路径的合并次序，并穷尽三条路径对同模式的实现。"""
from itertools import combinations

def split(n, k):
    for a in combinations(range(n), k):
        yield a, tuple(i for i in range(n) if i not in a)

def pattern(x, y):
    return ''.join('x' if i in x else 'y' for i in sorted(x+y))

def table(n):
    target = {pattern(x,y): None for x,y in split(2*n,n) if x[0]<y[0] and x[-1]>y[-1]}
    for x,rest in split(3*n,n):
        if x[0] or x[-1] != 3*n-1: continue
        for u,v in split(2*n,n):
            y,z = [tuple(rest[i] for i in w) for w in (u,v)]
            p=pattern(x,y)
            if p == pattern(y,z) == pattern(x,z) and target[p] is None:
                target[p]=(x,y,z)
    return target

if __name__ == '__main__':
    for n in range(1,5):
        T=table(n)
        assert len(T)==(0,1,4,15)[n-1]
        assert {p for p,t in T.items() if t is None} == ({'xxyxyyyx','xyyyxyxx'} if n==4 else set())
        print('common_prefix',max(0,3-n),'width',n,'total',len(T))
        for p,t in T.items():
            print(p,t)
