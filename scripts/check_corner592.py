"""从逐动作 DFS 独立检验代价 2 的解析判据。
对给定角色表把高度限制写成每条带的析取子句，用整型位图并行检查所有词。
不调用既有逆扫、轮廓、有限机或 Lean 的程序。"""
import hashlib,json
from pathlib import Path
from itertools import product
from functools import reduce
from operator import or_
from corner_blocks592 import layouts,runs,check,cut,long_word,out
assert __debug__
def dfs(n):
    m=n+4
    # 每步至少在与上一动作形成的带上多一个游程。只用剩余游程数剪枝。
    def advance(r,counts):
        left=sum(m-t for t in counts)
        if len(r)+left<3*m-5: return
        if left==0:
            yield r
            return
        for actor in range(3):
            if r and actor==r[-1]: continue
            target=[]
            for (i,j),k in zip(((0,1),(0,2),(1,2)),counts):
                if actor==j and k==0: break
                a=k+int(actor==(i,j)[k%2])
                if a>m: break
                target.append(a)
            else:yield from advance(r+(actor,),tuple(target))
    return set(advance((),(0,0,0)))
def bits(n,base):
    N=base**n
    mask=(1<<N)-1
    def one(j,k):
        # 第 j 位取值至少 k，从 1 开始计值。
        r=base**j
        return mask//((1<<(base*r))-1)*(((1<<((base+1-k)*r))-1)<<((k-1)*r))
    # 对巨大整型避免长除法，按块自倍增。
    def many(j,k):
        r=base**j
        length=base*r
        b=((1<<((base+1-k)*r))-1)<<((k-1)*r)
        while length<N:
            b|=b<<length
            length*=2
        return mask&b
    H=[[many(j,k) for j in range(n)]+[mask] for k in range(2,base+1)]
    for h,k in enumerate(range(2,base+1)):
        for j in range(n):
            if n<=7:assert one(j,k)==H[h][j]
            assert H[h][j].bit_count()==N//base*(base+1-k)
    return mask,H
def constraints(r,n):
    inc,parts=runs(r,n)
    tests=set()
    for v,X in parts:
        other={sum(inc[p])-v for p in X}
        if -1 not in other and v not in other:tests.add((v,tuple(sorted(other))))
    return sorted(tests)
def accept(r,n,mask,H):
    # 每个游程必须有一个动作的另一条带也允许这个高度。全部动作同时取两限的最小值即可。
    a=mask
    for p,Q in constraints(r,n):
        for row in H:
            a&=(mask^row[p])|reduce(or_,(row[j] for j in Q))
    return a
def peak(n,mask,H):
    # 直接以词的奇位为候选，按位置逐一比较。两个方向的端位均作自由位。
    out=0
    for p in range(0,n,2):
        for q in (p-1,p+1):
            good=mask
            for row in H:
                exists=reduce(or_,row[:n:2])
                good&=(mask^exists)|(row[p]&row[q])
            out|=good
    return out
def table(n):
    roles=dfs(n)
    other={r for t in range(4) for r,_,_ in layouts(n,t)}
    assert roles==other and len(roles)==n+1
    mask,H=bits(n,3)
    joint=lo=hi=ambiguity=0
    for r in sorted(roles):
        assert len(r)==3*(n+4)-5
        m=accept(r,n,mask,H)
        ambiguity|=m&joint
        joint|=m
        lo|=accept(r,n,mask,H[:1])
        hi|=accept(r,n,mask,H[1:])
    assert joint==peak(n,mask,H)==(lo&hi)
    assert (joint,lo,hi)==tuple(peak(n,mask,J) for J in (H,H[:1],H[1:]))
    if n<=9:
        count=sum(any(x==max(w[::2]) and (i==0 or i==n-1 or max(w[i-1],w[i+1])>=x)
                  for i,x in enumerate(w) if i%2==0) for w in product(range(1,4),repeat=n))
        assert count==joint.bit_count()
    print(json.dumps(dict(长度=n,角色表=len(roles),总数=3**n,代价二=joint.bit_count(),
        未命中=(mask^joint).bit_count(),多解=ambiguity.bit_count()),ensure_ascii=False),flush=True)
def binary(n):
    mask,H=bits(n,2)
    found=0
    examples=[]
    for d in (2,3):
        for r,a,l in layouts(n,d+1):
            b=accept(r,n,mask,H)
            if b&~found: examples.append((a,l))
            found|=b
            if found==mask:break
        if d==2: assert found==peak(n,mask,H)
    r=mask^found
    j=(r&-r).bit_length()-1
    print('二值',n,'所用表',len(examples),'代价大于三',r.bit_count(),
          '首例',''.join(str(1+(j>>i&1)) for i in range(n)) if r else '无',flush=True)
if __name__=='__main__':
    for p in (Path(__file__),Path(__file__).with_name('corner_blocks592.py'),out/'word141-cuts.json'):
        print(p.name,hashlib.sha256(p.read_bytes()).hexdigest())
    for n in range(1,14,2):table(n)
    for n in range(1,20,2):binary(n)
    w=long_word()
    for n,d,p in json.loads((out/'word141-cuts.json').read_text()):
        assert check(p,cut(w,n))==d
        print('长词',n,'动作数',len(p),'代价',d)
    print('CORNER_INDEPENDENT_OK')
