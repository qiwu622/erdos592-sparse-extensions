"""直接构造各角色串的游程交图。只依赖标准库，不导入既有逆扫或证书生成器。"""
from collections import Counter
from functools import lru_cache
from itertools import product
from pathlib import Path
import hashlib, json

PAIRS = ((0,1),(0,2),(1,2))

def roles(n):
    # 三个投影已开始游程的数目。连续两个同角色动作禁止。
    m = n+4
    @lru_cache(None)
    def completions(c,last):
        if c == (m,m,m):
            return 1,()
        a,ways = [],0
        for v in range(3):
            if v == last: continue
            t = list(c)
            for k,p in enumerate(PAIRS):
                if v not in p: continue
                if v == p[c[k] % 2]: t[k] += 1
                elif c[k] == 0: break
            else:
                if max(t) > m: continue
                t = tuple(t)
                num,_ = completions(t,v)
                if num:
                    ways += num
                    a.append((v,t))
        return ways,tuple(a)
    def visit(r,c,last):
        ways,choices = completions(c,last)
        if not choices:
            assert ways == 1
            yield r
        for v,t in choices:
            yield from visit(r+(v,),t,v)
    yield from visit((),(0,0,0),3)

def runs(r,n):
    # 每点连向其所在的两个游程。游程保存词下标，自由端记 -1。
    groups,idx = [],[[] for _ in r]
    for p in PAIRS:
        parts=[]
        for i,a in enumerate(r):
            if a not in p: continue
            if not parts or r[parts[-1][0]] != a:
                assert a == p[len(parts)%2]
                parts.append([])
            parts[-1].append(i)
        assert len(parts)==n+4
        for j,X in enumerate(parts):
            k = j-2 if 2<=j<n+2 else -1
            for i in X: idx[i].append(len(groups))
            groups.append((k,X))
    assert all(len(x)==2 for x in idx)
    clauses = set()
    for u,(k,X) in enumerate(groups):
        if k<0: continue
        js = frozenset(groups[sum(idx[i])-u][0] for i in X)
        if -1 not in js and k not in js:
            clauses.add((k,tuple(sorted(js))))
    return clauses,groups,idx

def direct(w,r):
    # 不逐步选动作，从同角色连续段的上界求每个位置可取的最大高度。
    n = len(w)
    _,groups,idx = runs(r,n)
    cap = lambda x: w[x] if x>=0 else 3
    hs = [min(cap(groups[k][0]) for k in t) for t in idx]
    if any(j>=0 and max(hs[i] for i in X)!=w[j] for j,X in groups): return None
    return ''.join('ABC'[a]+str(h) for a,h in zip(r,hs))

def simulate(w,play):
    actors,heights = play[::2],list(map(int,play[1::2]))
    assert all(x!=y for x,y in zip(actors,actors[1:])) and all(1<=h<=3 for h in heights)
    for p in ['AB','AC','BC']:
        t=[]
        for a,h in zip(actors,heights):
            if a not in p: continue
            if t and t[-1][0]==a: t[-1]=(a,max(t[-1][1],h))
            else: t.append((a,h))
        assert len(t)==len(w)+4 and all(x==p[i%2] for i,(x,_) in enumerate(t))
        assert tuple(h for _,h in t[2:-2])==w
    return 3*(len(w)+4)-len(actors)-3

def split(w,i):
    return tuple(1+int(x>=i) for x in w)

def verify(n):
    words = list(product((1,2,3),repeat=n))
    full = (1<<len(words))-1
    # 每个位单独代表一个完整的词，按各位置取值预制位集合。
    tall = {t:[sum(1<<i for i,w in enumerate(words) if w[k]>=t)
              for k in range(n)] for t in (2,3)}
    @lru_cache(None)
    def predicate(k,js):
        # 左边用数值直接比较，右边按两阈值分别要求有邻接游程。
        a=sum(1<<i for i,w in enumerate(words) if any(w[k]<=w[j] for j in js))
        b=full
        for t,tt in tall.items():
            c=full^tt[k]
            for j in js:c|=tt[j]
            b&=c
        assert a==b
        return a
    best=[None]*len(words)
    chosen=[None]*len(words)
    seen,accept,checked = 0,0,0
    counts={}
    for r in roles(n):
        seen+=1
        clauses,_,_=runs(r,n)
        mask=full
        for k,js in clauses:mask&=predicate(k,js)
        accept+=mask.bit_count()
        charge=3*(n+4)-len(r)-3
        if n<=3 or seen%97==1:
            # 从随机性无关的确定抽样复核最大高度及其真实投影。
            for i in (range(len(words)) if n<=3 else (0,seen%len(words),len(words)//3,len(words)-1)):
                s=direct(words[i],r)
                assert (s is not None)==bool(mask>>i&1)
                if s:assert simulate(words[i],s)==charge
                checked+=1
        if charge not in counts:
            counts.setdefault(charge,0)
        diff=mask & ~counts[charge]
        counts[charge]|=mask
        while diff:
            bit=diff&-diff
            i=bit.bit_length()-1
            if best[i] is None or charge<best[i]:
                chosen[i],best[i]=r,charge
            diff-=bit
    assert None not in best
    index=dict(zip(words,range(len(words))))
    def cost(w):return best[index[w]]
    def show(w):
        s=direct(w,chosen[index[w]])
        assert simulate(w,s)==cost(w)
        return [''.join(map(str,w)),cost(w),s]
    diffs=[]
    for w in words:
        assert cost(w)==cost(w[::-1])
        a,b=split(w,2),split(w,3)
        gap=cost(w)-max(cost(a),cost(b))
        assert gap>=0
        diffs.append(gap)
        r=chosen[index[w]]
        l,h=direct(a,r),direct(b,r)
        assert simulate(a,l)==simulate(b,h)==cost(w)
        merged=''.join(x+str(max(int(i),3 if int(j)>=2 else 1))
                       for x,i,j in zip(l[::2],l[1::2],h[1::2]))
        assert simulate(w,merged)==cost(w)
    w=words[diffs.index(max(diffs))]
    return dict(词长=n,角色表=seen,表词对=seen*len(words),可行表词对=accept,不同子句=predicate.cache_info().currsize,
                最大高度抽验=checked,全部词最优实现复演=len(words),最优代价分布=dict(Counter(best)),
                共用角色额外代价=dict(Counter(diffs)),最大差距见证=[show(v) for v in (w,split(w,2),split(w,3))])

if __name__=='__main__':
    assert __debug__
    print('脚本摘要',hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    for n in (1,3,5,7):
        print(json.dumps(verify(n),ensure_ascii=False,sort_keys=True),flush=True)
