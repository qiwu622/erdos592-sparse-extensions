"""求传递闭包下排除整数优先级路径的完整边界。独立核验另见 check_ranks。"""
from ast import literal_eval
import json
from pathlib import Path
from forward import P, closure
from priority_model import constraints, assign

root = Path(__file__).resolve().parents[1]
def data():
    n = 0
    for line in (root/'verification/core.log').read_text().splitlines():
        if line.startswith('pattern'):
            if n: yield n, minima, sorted(paths)
            n += 1
            if int(line.split()[1])!=n: raise ValueError('模式次序异常')
            paths = set()
            minima = [[]]
        elif line.startswith('minimum'):
            minima = literal_eval(line.split(' ', 2)[2])
        elif line.startswith(('cut ', 'delete ', 'essential ')) and line[-1].isdigit():
            paths.add(line.split()[-1])
    if n: yield n, minima, sorted(paths)

def classify(n,minima,paths):
    edges = sorted(closure(P[n-1][2]))
    def encode(pairs):
        return sum(1<<edges.index(x) for x in pairs)
    def decode(m):
        return [x for i,x in enumerate(edges) if m>>i&1]
    rules = [(encode([(a,b),(b,c)]),encode([(a,c)]))
             for a,b in edges for k,c in edges if k==b]
    def close(m):
        while True:
            old=m
            for both,one in rules:
                if m&both==both: m |= one
            if m==old:return m
    criteria=list(map(encode,minima))
    def good(m):return any(m&c==c for c in criteria)
    masks=range(1<<len(edges))
    closed=[close(m) for m in masks]
    ok=[good(c) for c in closed]
    small=[]; large=[]
    for m in masks:
        if ok[m]:
            if all(not ok[m^(1<<i)] for i in range(len(edges)) if m>>i&1):
                small.append(decode(m))
        elif all(ok[m|(1<<i)] for i in range(len(edges)) if not m>>i&1):
            assert closed[m]==m
            large.append(m)
    print(n,'闭包前后充分数',sum(map(good,masks)),sum(ok),'总数',len(masks),
          '闭关系数',len(set(closed)),'极小',small,'极大失败数',len(large))
    examples=[]
    for m in large:
        R=set(decode(m))
        for path in paths:
            try: st,q=constraints(n,path,R)
            except ValueError:continue
            rank,_=assign(st,q)
            if rank is not None:
                d=len(rank)//3
                examples.append(dict(missing=sorted(set(edges)-R),path=path,
                    ranks=[[rank[k,i] for i in range(d)] for k in range(3)]))
                break
        else:
            print('尚缺赋值',sorted(set(edges)-R))
    print('有赋值',len(examples))
    return dict(pattern=n,minima=small,examples=examples,unresolved=len(large)-len(examples))
if __name__=='__main__':
    results=[classify(*args) for args in data()]
    assert len(results)==4 and all(not r['unresolved'] for r in results)
    (root/'experiments/closed.json').write_text(json.dumps(results,indent=1)+'\n')
