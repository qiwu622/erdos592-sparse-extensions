"""从物理动作直接复核四个模式的边界。除反向排除所需的 count 外不调用搜索代码。"""
from itertools import combinations, groupby
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
# 根据稿本表 1 独立抄录。用 x、y 名字编码行内比较。
ROWS = [
    ('111232111', '21111112', 'x312 x798 y432 y567'),
    ('11233211', '2212122', 'y421 y467'),
    ('113133211233311', '12222233212121', 'x536dcb y87'),
    ('11421', '1323', '')]
PAIRS = ('AB', 'AC', 'BC')
FREE = (5, 0)


def need(test, reason):
    if not test:
        raise ValueError(reason)


def pattern(n):
    need(type(n) is int and 1 <= n <= 4, '无效模式')
    x, y, rows = ROWS[n-1]
    band = list(map(int, '55' + ''.join(a+b for a,b in zip(x, y)) + x[-1] + '5'))
    full = set()
    for row in rows.split():
        idx = [2 * int(z, 16) + (row[0] == 'y') for z in row[1:]]
        need(all(band[i] == n for i in idx), '比较带错误')
        full.update(combinations(idx, 2))
    return band, frozenset(full)


def pair(u, v):
    return PAIRS.index(''.join(sorted([u,v])))


def project(actions, actors):
    return [(v, max(h for _,h in chunk))
            for v,chunk in groupby((a for a in actions if a[0] in actors), lambda a:a[0])]


def physical(n, rel, path, ranks):
    """按下次出现的先后次序恢复所有动作，再删除第三者并按最大值合并。"""
    band, full = pattern(n)
    need(rel <= full, '比较不属于原模式')
    end = len(band)-1
    need(len(ranks)==3 and all(len(r)==end+1 and all(type(t) is int for t in r)
                                for r in ranks), '秩数组错误')
    need(all(r[i]>r[j] for i,j in rel for r in ranks), '严格比较失败')
    def level(k,t):
        return FREE if band[t]==5 else (band[t], ranks[k][t])
    pos = [0,0,0]
    actions = []
    a,b,c = 'ABC'
    for z in path:
        need(pos[1:]!=[end,end], '已可终止')
        i,j = pair(a,b), pair(a,c)
        need(z in (str(1<<i), str((1<<i)+(1<<j))), '转向错误')
        need(pos[i]<end and (z==str(1<<i) or pos[j]<end), '越界')
        actions.append((a,min(level(i,pos[i]), level(j,pos[j]))))
        pos[i] += 1
        if z==str(1<<i):
            a,b,c = b,a,c
        else:
            pos[j] += 1
            a,b,c = b,c,a
    need(a=='C' and pos[1:]==[end,end], '提前终止')
    actions.append(('C', FREE))
    for t in range(pos[0],end):
        actions.append((b, level(0,t)))
        b,c = c,b
    need((b,c)==('B','A'), '尾部转向错误')
    actions.extend([('B',FREE), ('A',FREE)])
    # 两个视角都自由时任取一个合法高度。
    actions=[(v,(1,0) if h==FREE else h) for v,h in actions]
    need(all(u!=v for (u,_),(v,_) in zip(actions,actions[1:])), '连续同一角色')
    for k, actors in enumerate(PAIRS):
        runs = project(actions, actors)
        need(len(runs)==end+2, '游程数错误')
        for t,(v,h) in enumerate(runs):
            need(v==actors[t%2], '角色错误')
            if 2 <= t < end:
                need(h==level(k,t), '未取到要求的最大值')
    return actions


def transitive(rel):
    # 逐个中间点扩展可达性，与生成程序的位掩码迭代分开。
    result=set(rel)
    for k in sorted({a for a,b in rel} & {b for a,b in rel}):
        left = {i for i,j in result if j==k}
        right = {j for i,j in result if i==k}
        result.update((a,b) for a in left for b in right)
    return result


def invalid(n,rel,path,ranks):
    broken = [('',ranks),('0'+path[1:],ranks),('2'+path[1:],ranks),
              (path[:-1],ranks),(path+'1',ranks),(path,ranks[:2])]
    i,j = min(rel)
    r = [row.copy() for row in ranks]
    r[0][i] = r[0][j]
    broken.append((path,r))
    for p,rs in broken:
        try:
            physical(n,rel,p,rs)
        except ValueError:
            continue
        raise RuntimeError('未拒绝损坏的证书')
    return len(broken)


def relations(xs):
    need(all(len(x)==2 and all(type(i) is int for i in x) for x in xs), '比较格式错误')
    r = frozenset(map(tuple,xs))
    need(len(r)==len(xs), '重复比较')
    return r


def check(result):
    from forward import count, P, closure
    n=result['pattern']
    band,full=pattern(n)
    need(ROWS[n-1][:2]==P[n-1][:2] and full==closure(P[n-1][2]),'两种模式定义不一致')
    mins=[relations(m) for m in result['minima']]
    for m in mins:
        need(m<=full and count(n,transitive(m))==0,'排除失败')
    maxs=[]
    negative=0
    for data in result['examples']:
        missing=relations(data['missing'])
        need(missing<=full, '缺少的比较超出范围')
        m=full-missing
        maxs.append(m)
        acts=physical(n,m,data['path'],data['ranks'])
        negative += invalid(n,m,data['path'],data['ranks'])
        print(n,'缺',sorted(missing),'动作',len(acts),'双标',3*(len(band)+1)-len(acts)-3)
    for family in (mins,maxs):
        need(all(not a<=b and not b<=a for a,b in combinations(family,2)), '非反链')
    need(result['unresolved']==0, '证书有缺项')
    # 上闭排除集和下闭见证集恰好划分整个布尔格。无需信任生成程序的闭包表。
    yes=no=0
    for k in range(len(full)+1):
        for subset in combinations(full,k):
            S=set(subset)
            exclude=any(g<=S for g in mins)
            realize=any(S<=m for m in maxs)
            need(exclude!=realize,'比较格覆盖失败')
            yes+=exclude
            no+=realize
    print(n, '排除',yes,'存在',no,'极小排除',len(mins),'极大存在',len(maxs),'损坏拒绝',negative,flush=True)
    return yes,no,len(maxs),negative


if __name__=='__main__':
    results=json.loads((ROOT/'experiments/closed.json').read_text())
    need([r['pattern'] for r in results]==[1,2,3,4], '模式不全')
    totals=tuple(map(sum, zip(*(check(r) for r in results))))
    need(totals==(2345,67352,18,126), '总数错误')
    print('RANKS_AND_PHYSICAL_PROJECTIONS_OK',*totals)
