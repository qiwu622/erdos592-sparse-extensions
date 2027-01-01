"""独立证书检查。直接读取三条间隙树及角色交错，不用路径搜索、秩求解或树生成程序。"""
from copy import deepcopy
from itertools import combinations
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
# 稿本的 x_i 是第 2i 游程，y_i 是第 2i+1 游程。从 0 编号。
TABLE = [
    ('111232111', '21111112', [[3,1,2],[7,9,8]], [[4,3,2],[5,6,7]]),
    ('11233211', '2212122', [], [[4,2,1],[4,6,7]]),
    ('113133211233311', '12222233212121', [[5,3,6,13,12,11]], [[8,7]]),
    ('11421', '1323', [], [])]
OMIT = [{(7,5), (13,15)}, set(), {(24,22)}, set()]
ACTORS = 'ABC'


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def record(n):
    need(type(n) is int and 1 <= n <= 4,'模式编号错误')
    x,y,xs,ys = TABLE[n-1]
    levels = [None]*(2*len(x)+3)
    levels[2:-2:2],levels[3:-2:2] = map(int,x),map(int,y)
    rel = frozenset((2*i+p,2*j+p) for p,rows in enumerate([xs,ys])
                    for r in rows for i,j in combinations(r,2))
    need(all(levels[i]==n==levels[j] for i,j in rel),'比较与精细带不符')
    return levels,rel


def relations(raw,full):
    need(all(len(p)==2 and all(type(i) is int for i in p) for p in raw),'比较格式错误')
    x = frozenset(map(tuple,raw))
    need(len(x)==len(raw) and x<=full,'比较重复或越界')
    return x


def tree(data,size):
    """先序中的每个节点都必须在它的中序区间内，且带不超过母节点。"""
    order = data['preorder']
    bands = data['bands']
    need(type(bands) is str and len(bands)==size and set(bands)<=set('123'), '带的格式或长度错误')
    need(all(type(i) is int for i in order) and sorted(order)==list(range(size)), '间隙排列错误')
    positions = iter(order)
    def parse(a,b,cap):
        if a==b:
            return
        i=next(positions)
        need(a<=i<b, '树先序错误')
        need(bands[i]<=cap,'带沿祖先链上升')
        parse(a,i,bands[i])
        parse(i+1,b,bands[i])
    parse(0,size,'3')
    return [(4,0)]+[(int(b),size-order.index(i)) for i,b in enumerate(bands)]+[(4,0)]


def project(word,values,pair):
    # 只看两个角色。按该角色在全局动作中的序号取值，删掉第三者后逐个更新极大值。
    seen = dict.fromkeys(ACTORS,0)
    actors=[]
    peaks=[]
    for v in word:
        if v not in pair:
            continue
        h=values[v][seen[v]]
        seen[v]+=1
        if actors and actors[-1]==v:
            peaks[-1]=max(peaks[-1],h)
        else:
            peaks.append(h)
            actors.append(v)
    return ''.join(actors),peaks


def witness(n,case):
    levels,full=record(n)
    word = case['turns']
    need(type(word) is str and set(word)==set(ACTORS) and
         all(a!=b for a,b in zip(word,word[1:])), '交错错误')
    need(set(case['trees'])==set(ACTORS),'角色错误')
    need(all(word.count(v)>=2 for v in ACTORS),'角色首末动作缺失')
    heights = {v:tree(case['trees'][v],word.count(v)-2) for v in ACTORS}
    rel=full-relations(case['missing'],full)
    holds=set(full)
    for pair in ('AB','AC','BC'):
        actors,peaks = project(word,heights,pair)
        need(actors==pair*(len(levels)//2)+pair[0],'投影游程错误')
        need([b for b,_ in peaks[2:-2]]==levels[2:-2], '投影带错误')
        holds.intersection_update((i,j) for i,j in full if peaks[i]>peaks[j])
    need(rel<=holds,'严格比较不成立')
    # 在极大可实现集上，被删去的每个比较都必须至少在一条投影中失败。
    need(holds==rel,'证书未达到声称的精确边界')
    return rel


def derive(n,edges):
    levels,_=record(n)
    result=set(edges)
    while True:
        prev=frozenset(result)
        for x,y in prev:
            need(x!=y and x%2==y%2 and levels[x]==levels[y]==n,'导出非法或矛盾比较')
            for a,b in prev:
                if y==a:
                    result.add((x,b))
            # x>y 表示优先级。若 x 在 y 之前，可将 x 换成更早者。
            # 若 x 在 y 之后，可将 y 换成居中者。
            if x<y:
                result.update((a,y) for a in range(x%2,x,2) if levels[a]==n)
            else:
                result.update((x,b) for b in range(y+2,x,2) if levels[b]==n)
        if result==prev:
            return result


def mutations(n,sample):
    tests=[]
    def copy():
        tests.append(deepcopy(sample))
        return tests[-1]
    for v in ACTORS:
        t=copy()['trees'][v]['preorder']
        t[1]=t[0]
        copy()['trees'][v]['preorder'].pop()
        t=copy()['trees'][v]
        t['bands']='4'+t['bands'][1:]
        t=copy()['trees'][v]
        t['bands']='1'*len(t['bands'])
    copy()['turns']='A'+sample['turns']
    copy()['turns']=sample['turns'][1:]
    copy()['missing']=[]
    copy()['missing'].append([0,0])
    for t in tests:
        try:
            witness(n,t)
        except ValueError:
            continue
        raise RuntimeError(('未拒绝损坏证书',n,t))
    return len(tests)


def check(row):
    from forward import count, P, closure
    n=row['pattern']
    levels,full=record(n)
    need(TABLE[n-1][:2]==P[n-1][:2] and full==closure(P[n-1][2]),'两份模式不一致')
    mins=[relations(m,full) for m in row['minima']]
    common=full-OMIT[n-1]
    need(common==set.intersection(*(derive(n,m) for m in mins)) & full,'公共充分集错误')
    paths=count(n,common)
    need(paths==0,'充分集仍有路径')
    print('模式',n,'公共比较',sorted(common),'路径',paths, flush=True)
    maxs=[]
    neg=0
    for case in row['cases']:
        m=witness(n,case)
        maxs.append(m)
        neg+=mutations(n,case)
        print('  缺',sorted(full-m),'动作数',len(case['turns']))
    for f in (mins,maxs):
        need(all(not a<=b and not b<=a for a,b in combinations(f,2)),'非反链')
    excluded=realized=0
    for k in range(len(full)+1):
        for subset in combinations(full,k):
            S=frozenset(subset)
            a=any(m<=S for m in mins)
            b=any(S<=m for m in maxs)
            need(a!=b,'上闭和下闭没有恰好分割格')
            excluded+=a
            realized+=b
    print(n, '排除',excluded,'见证',realized,'极小数',len(mins),'最少比较',min(map(len,mins)),
          '极大数',len(maxs),'损坏拒绝',neg,flush=True)
    return excluded,realized,len(mins),len(maxs),neg


def main():
    data=json.loads((ROOT/'experiments/binary.json').read_text())
    need([r['pattern'] for r in data]==[1,2,3,4],'缺少模式')
    total=tuple(map(sum,zip(*(check(row) for row in data))))
    need(total==(3907,65790,11,18,288),'总数异常')
    print('BINARY_CERTIFICATES_OK',*total)


if __name__=='__main__':
    main()
