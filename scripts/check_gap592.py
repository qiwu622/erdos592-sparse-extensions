"""独立复验。只读原始转移摘录、头定义和待检证书，不导入生成器或既有判定器。
逐动作枚举不使用换对公式。每个游程的上界同时与另一条带的游程上界取小；
以三进制序号表示词，用整数位集合一次检验所有高度赋值是否存在。
"""
from pathlib import Path
from itertools import product
from collections import Counter
from functools import reduce
from operator import or_
import hashlib,json,re
assert __debug__
P=Path(__file__).resolve().parents[1]
out=P/'verification/gap592'
def read(f):
    print(f.name,hashlib.sha256(f.read_bytes()).hexdigest(),flush=True)
    return f.read_text()
def all_roles(n):
    limit=n+4
    pairs=((0,1),(0,2),(1,2))
    def dfs(r,k):
        if len(r)+3*limit-sum(k)<3*limit-6:return
        if k==(limit,)*3:
            yield r
            return
        for x in range(3):
            if r and r[-1]==x:continue
            d=list(k)
            for j,(a,b) in enumerate(pairs):
                if x not in (a,b):continue
                if x==(a,b)[d[j]%2]:d[j]+=1
                elif not d[j]:break
                if d[j]>limit:break
            else:yield from dfs(r+(x,),tuple(d))
    yield from dfs((),(0,0,0))
def bits(n):
    N=3**n
    F=(1<<N)-1
    def upper(j,t):
        m=3**j
        b=((1<<((4-t)*m))-1)<<((t-1)*m)
        step=3*m
        while step<N:
            b|=b<<step
            step*=2
        return b&F
    return F,[[upper(j,t) for j in range(n)] for t in [2,3]]
def roles_mask(r,n,F,H):
    # 投影由删掉一个角色后按相同角色分段求出。
    positions=[[] for x in r]
    requirements=[]
    for missing in range(3):
        parts=[]
        for i,x in enumerate(r):
            if x==missing:continue
            if not parts or x!=r[parts[-1][0]]:parts.append([])
            parts[-1].append(i)
        assert len(parts)==n+4 and r[parts[0][0]]==int(missing==0)
        for j,block in enumerate(parts):
            p=j-2 if 2<=j<n+2 else -1
            for i in block:positions[i].append(p)
            if p>=0:requirements.append((p,block))
    assert all(len(z)==2 for z in positions)
    possible=F
    for p,block in requirements:
        other={sum(positions[i])-p for i in block}
        if p in other or -1 in other:continue
        for row in H:
            possible&=(F^row[p])|reduce(or_,(row[q] for q in other))
    return possible
def intervals(F,H):
    # 枚举两端，不调用有限状态扫描。先计算奇位最大值小于 3 的情形。
    n=len(H[0])
    result=F^reduce(or_,H[1][::2])
    for high in range(0,n,2):
        for left in range(0,high+1,2):
            m=H[1][high] & (H[1][left-1] if left else F)
            for row in H:
                m&=row[0] | (F^reduce(or_,row[left:high:2],0))
                m&=row[-1] | (F^reduce(or_,row[left+1:high:2],0))
            result|=m
    return result
def gaps(w,relax=''):
    h=max(w[::2])
    for i in range(0,len(w),2):
        if w[i]!=h:continue
        for j in range(0,i+1,2):
            if j and w[j-1]<h and relax!='门槛':continue
            if relax!='首界' and any(x>w[0] for x in w[j:i:2]):continue
            if relax!='末界' and any(x>w[-1] for x in w[j+1:i:2]):continue
            return True
    return False
def expensive(w):return not gaps(w) and not gaps(w[::-1])
def finite(n):
    F,H=bits(n)
    mask2=mask3=0
    count=Counter()
    for r in all_roles(n):
        d=3*(n+4)-len(r)-3
        assert d in [2,3]
        count[d]+=1
        m=roles_mask(r,n,F,H)
        if d==2:mask2|=m
        else:mask3|=m
    fwd=intervals(F,H)
    rev=intervals(F,[row[::-1] for row in H])
    assert (mask2|mask3)==(fwd|rev)
    if n<=9:
        for i,w in enumerate(product((1,2,3),repeat=n)):
            assert gaps(w)==bool((rev>>i)&1)
            assert expensive(w)==(not ((mask2|mask3)>>i)&1)
    print('长度',n,'表数',dict(count),'恰二',mask2.bit_count(),'恰三',(mask3&~mask2).bit_count(),
          '至少四',(F^(mask3|mask2)).bit_count(),'仅反读',(rev&~fwd).bit_count(),flush=True)
def mutated():
    bad={}
    for n in range(1,10,2):
        for w in product((1,2,3),repeat=n):
            if expensive(w):
                for label in ('首界','末界','门槛'):
                    if gaps(w,label) or gaps(w[::-1],label):bad.setdefault(label,w)
            elif not gaps(w):bad.setdefault('只正读',w)
            if len(bad)==4:break
        if len(bad)==4:break
    assert len(bad)==4
    print('删除条件的首个误判',{k:''.join(map(str,v)) for k,v in bad.items()})
def check_data():
    d=json.loads(read(P/'experiments/direct.json'))
    raw=d['table']
    D=d['direct'][:50]
    def step(q,x):
        if str(q) in raw:return raw[str(q)][x-1]
        return raw[str(q^1)][x-1]^1
    def test(q,w):
        for x in w:q=step(q,x)
        return q%2==1
    headers=[]
    for line in read(P/'experiments/product-headers.txt').splitlines():
        _,end,t,m=line.split()
        gaps=['','0*','1*','[01]*']
        expr=gaps[int(m[0])]+''.join(s+gaps[int(u)] for s,u in zip(t,m[1:]))
        headers.append((int(end),t,re.compile(expr)))
    def support(w):
        assert len(w)%2==1 and set(w)<={1,2,3} and expensive(w)
        Q=set()
        K=set()
        for u in [w,w[::-1]]:
            Q.update(q for q in D if test(q,u))
            if u[0]!=1 or '33' in ''.join(map(str,u)):continue
            src=''.join(str(j%2) for j,x in enumerate(u) if x==3)
            K.update(i for i,(b,_,p) in enumerate(headers) if u[-1]==b and p.fullmatch(src))
        return sorted(Q),sorted(K)
    data=json.loads(read(out/'table.json'))
    gone=data['gone']
    assert [D.index(q) for q in gone]==[0,1,2,4,9,10,13,14]
    left=data['left']
    assert sorted([D.index(q) for q in gone]+left+[3,8])==list(range(41))
    for g,w in data['witnesses']:
        assert support(list(map(int,w)))==(g,[])
    for i,(b,t,_) in enumerate(headers):
        w=list(map(int,'11'+''.join(('2132','1312')[int(x)] for x in t)+str(b)))
        assert support(w)==([],[i])
    minimal=list(product(*(g for g,_ in data['witnesses'])))
    assert len(minimal)==2 and all(len(set(a))==31 for a in minimal)
    assert set(minimal[0])=={D[k] for k in left}
    assert set(minimal[0])^set(minimal[1])=={136,168}
    print('排他见证',len(data['witnesses']),len(headers),'替换',136,168)
    # 另一种全长检查。无须生成器的逆读前驱枚举。
    # 在每个奇位 3 处激活反向候选。若其右侧出现高偶位或到达右端，
    # 且其间奇偶字母分别不过末首值，就与反向无间隔矛盾。
    for a,b in product((1,2),repeat=2):
        states=[(q,0,True,False,False,False) for q in gone]
        seen=set(states)
        for q,p,L,R,h,even in states:
            if not even and q%2 and p==b and h:assert R
            for x in ((a,) if p==0 else (1,2,3)):
                z=step(q,x)
                if z==0:continue
                if even:
                    if x==3 and R:continue
                    l=(x==3 or (L and x<=b))
                    r=R and x<=a
                else:
                    if x==3 and L:continue
                    l=L and x<=a
                    r=(x==3 or (R and x<=b))
                t=z,x,l,r,h or (x==3 and not even),not even
                if t not in seen:seen.add(t);states.append(t)
        print('单向重算闭包',a,b,len(states))
    # 核对所提交的 459 行，而非仅以行数判断。
    def validate(a,b,records):
        rs=set(map(tuple,records))
        if len(rs)!=len(records):return False
        if not all((q,1,1,r,0,0) in rs for q in gone for r in (0,1)):return False
        for q,odd,f,r,h,p in rs:
            if q%2 and not odd and h and r and p==b:return False
            for x in ((a,) if p==0 else (1,2,3)):
                z=step(q,x)
                if z==0 or (odd and f and x==3):continue
                on=int((not odd and x==3) or f and x<=(a if odd else b))
                for u in (0,1):
                    if odd and u and x==3:continue
                    back=int((not odd and x==3) or u and x<=(b if odd else a))
                    if r==back and (z,1-odd,on,u,int(h or (odd and x==3)),x) not in rs:return False
        return True
    deleted=0
    for label,rs in data['rows'].items():
        a,b=map(int,label)
        assert validate(a,b,rs)
        for i in range(len(rs)):
            assert not validate(a,b,rs[:i]+rs[i+1:])
            deleted+=1
    assert deleted==459
    print('逐行删除被拒绝',deleted,flush=True)
if __name__=='__main__':
    print('脚本',hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    check_data()
    mutated()
    for n in range(1,14,2):finite(n)
    print('GAP_INDEPENDENT_OK')
