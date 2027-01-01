"""在传递闭包之外使用间隙先序强制的比较。布尔格分类只依赖既有极小排除集。"""
from itertools import combinations
import json
from check_ranks import ROOT, pattern, relations, transitive, need


def atoms(n):
    band, full = pattern(n)
    triples = [t for t in combinations([i for i,b in enumerate(band) if b == n],3)
               if len({i%2 for i in t}) == 1]
    # 两个视角的角色不同，外部强制比较只能在同一个视角内加入。
    force = [((j,k),(i,k)) for i,j,k in triples] + [((k,i),(k,j)) for i,j,k in triples]
    fixed = {(i,k) for i,b in enumerate(band) for k,c in enumerate(band)
             if b == c == n and i < k and i%2 == k%2
             and any(n < band[j] < 5 for j in range(i+2,k,2))}
    return force, fixed


def saturate(n, rel, barriers=True):
    force, fixed = atoms(n)
    result = set(rel) | (fixed if barriers else set())
    while True:
        enlarged = transitive(result | {b for a,b in force if a in result})
        if enlarged == result:
            return result
        result = enlarged


def bounds(row, *, barriers=True):
    n=row['pattern']
    _,full=pattern(n)
    edges=sorted(full)
    force, fixed=atoms(n)
    bases=[relations(xs) for xs in row['minima']]
    band,_=pattern(n)
    all_edges=[(a,b) for a,x in enumerate(band) for b,y in enumerate(band)
               if x==n==y and a!=b and a%2==b%2]
    bits={e:1<<i for i,e in enumerate(all_edges)}
    def encode(es):return sum(bits[e] for e in es)
    def decode(mask):return frozenset(e for i,e in enumerate(edges) if mask>>i&1)
    implications=[(bits[a],bits[b]) for a,b in force]
    implications += [(bits[a,b]|bits[b,c],bits[a,c]) for a,b in all_edges
                     for j,c in all_edges if b==j and (a,c) in bits]
    need(all((a,c) in bits for a,b in all_edges for j,c in all_edges if b==j and a!=c), '传递边不全')
    tests=[encode(b) for b in bases]
    initial=encode(fixed) if barriers else 0
    def saturated(s):
        m=initial | encode(s)
        while True:
            old=m
            for p,q in implications:
                if m&p == p: m |= q
            if old==m:return m
    masks=range(1<<len(edges))
    excluded=[any(m&b==b for b in tests) for m in (saturated(decode(i)) for i in masks)]
    minima, frontier=[],[]
    for mask in masks:
        if excluded[mask]:
            if all(not excluded[mask ^ (1<<i)] for i in range(len(edges)) if mask>>i&1):
                minima.append(sorted(decode(mask)))
        elif all(excluded[mask | (1<<i)] for i in range(len(edges)) if not mask>>i&1):
            frontier.append(sorted(full-decode(mask)))
    previous = {relations(e['missing']) for e in row['examples']}
    return dict(pattern=n, excluded=sum(excluded), remaining=len(masks)-sum(excluded),
                minima=minima, missing=frontier,
                new=[m for m in frontier if frozenset(m) not in previous])


if __name__=='__main__':
    output=[]
    for row in json.loads((ROOT/'experiments/closed.json').read_text()):
        r=bounds(row,barriers=False)
        print('模式',r['pattern'],'充分排除数',r['excluded'],'余数',r['remaining'],
              '极小数',len(r['minima']),'极大边界数',len(r['missing']),flush=True)
        print('极小',r['minima'],'缺少',r['missing'],'新增',r['new'],flush=True)
        output.append(r)
    (ROOT/'experiments/refined.json').write_text(json.dumps(output,indent=1)+'\n')
