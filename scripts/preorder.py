"""物理间隙的先序树实现。只比较同一精细带的优先级。"""
from functools import lru_cache
import json
from check_ranks import PAIRS, ROOT, need, pattern, physical, relations, project


def instance(actions, v, n, rel):
    # 返回该角色的内部动作和各视角下精细带极大值的比较。
    indices = [i for i, (a, _) in enumerate(actions) if a == v][1:-1]
    gaps = [actions[i][1][0] for i in indices]
    pos = {i: k for k, i in enumerate(indices)}
    rules = []
    for pair in PAIRS:
        if v not in pair:
            continue
        runs = []
        last = None
        for i, (a, (b,_)) in enumerate(actions):
            if a not in pair:
                continue
            if a != last:
                runs.append([])
                last = a
            if a == v and b == n and i in pos:
                runs[-1].append(pos[i])
        for x,y in rel:
            if pair[x%2] == v:
                need(runs[x] and runs[y], '非空精细带缺失')
                rules.append((tuple(runs[x]),tuple(runs[y])))
    return gaps,tuple(sorted(set(rules)))


def preorder(gaps, n, rules):
    """输出先序中各内部节点对应的间隙下标。每对规则的最早下标必须来自左集合。"""
    @lru_cache(None)
    def tree(lo, hi, live):
        if lo >= hi:
            return ()
        top = max(gaps[lo:hi])
        for k in range(lo,hi):
            if gaps[k]!=top:
                continue
            if any(k in r for _,r in live):
                continue
            rest = tuple((l,r) for l,r in live if k not in l)
            # 先序中，先递归走访整个左侧，才会到达右侧。
            a = tuple((l,r) for l,r in rest if any(lo<=i<k for i in l+r))
            b = tuple((l,r) for l,r in rest if not any(lo<=i<k for i in l+r))
            left = tree(lo,k,a)
            if left is None:
                continue
            right = tree(k+1,hi,b)
            if right is not None:
                return (k,)+left+right
            if top!=n: # 更高带的分隔次序无需搜索，较低时已无规则。
                break
        return None
    return tree(0,len(gaps),rules)


def check_order(actions, n, rel, orders):
    result = list(actions)
    for v, order in zip('ABC', orders, strict=True):
        indices = [i for i,(a,_) in enumerate(actions) if a==v][1:-1]
        need(sorted(order)==list(range(len(indices))), '非法排列')
        for j,k in enumerate(order):
            i = indices[k]
            result[i] = (v,(actions[i][1][0],len(indices)-j))
        def walk(lo,hi):
            if lo>=hi:
                return ()
            k = max(range(lo,hi),key=lambda i:result[indices[i]][1])
            return (k,)+walk(lo,k)+walk(k+1,hi)
        need(tuple(order)==walk(0,len(indices)), '树先序不符')
    for actors in PAIRS:
        runs = project(result,actors)
        need(all(runs[x][1][0]==runs[y][1][0]==n and runs[x][1]>runs[y][1]
                 for x,y in rel), '比较失败')
    return result


def certify(n,rel,actions):
    orders = tuple(preorder(*((lambda t:(t[0],n,t[1]))(instance(actions,v,n,rel)))) for v in 'ABC')
    if all(r is not None for r in orders):
        check_order(actions,n,rel,orders)
    return orders


if __name__=='__main__':
    results=[]
    for row in json.loads((ROOT/'experiments/closed.json').read_text()):
        n=row['pattern']
        _,full=pattern(n)
        for e in row['examples']:
            rel=full-relations(e['missing'])
            acts=physical(n,rel,e['path'],e['ranks'])
            orders=certify(n,rel,acts)
            print(n,e['missing'],['ABC'[i] for i,r in enumerate(orders) if r is None])
            if None not in orders:
                results.append(dict(pattern=n,missing=e['missing'],actions=''.join(v+str(b) for v,(b,_) in acts),orders=orders))
    print('先序通过',len(results))
    (ROOT/'experiments/preorder.json').write_text(json.dumps(results,indent=1)+'\n')
