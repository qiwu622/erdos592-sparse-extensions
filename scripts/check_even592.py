"""逐步生长三角色表，直接合并游程，复核最优代价和前缀构造。
本程序不导入现有协调搜索器、域表、间隔判定器或 Lean 导出文件。"""
import sys
from collections import Counter
from hashlib import sha256
from pathlib import Path
from itertools import product
from random import Random

assert __debug__
pairs=((0,1),(0,2),(1,2))

def skeletons(size,cap):
    # 按删除第三人的投影长度剪枝。每步至少增加一条投影长度。
    # 待增加长度之和加已用步数给出总步数的上界。
    minimum=3*size-3-cap
    def rec(roles,seen,width):
        if len(roles)+3*size-sum(width)<minimum:return
        if min(width)==size:
            yield roles
            return
        for a in range(3):
            if roles and a==roles[-1]:continue
            prev=list(seen)
            length=list(width)
            for i,(x,y) in enumerate(pairs):
                if a not in (x,y) or a==seen[i]:continue
                if length[i]==size or (seen[i]<0 and a!=x):break
                length[i]+=1
                prev[i]=a
            else:
                yield from rec(roles+(a,),prev,length)
    return rec((),[-1]*3,[0]*3)

def upperbits(n):
    size=3**n
    total=(1<<size)-1
    # 第一坐标是低位。掩码第 k 位表示 k 的 n 位三进制数字加一。
    rows=[]
    for j in range(n):
        stride=3**j
        copies=total//((1<<(3*stride))-1)
        low=((1<<stride)-1)*copies
        rows.append((total^low,low<<(2*stride)))
    rows.append((total,total))
    return total, rows

def mask(roles,n,total,rows):
    # 每步高度至多为两个需求的较小者。若这个赋值仍不达标，则无解。
    bounds=[[] for _ in roles]
    need=[]
    for x,y in pairs:
        runs=[]
        for i,a in enumerate(roles):
            if a==x or a==y:
                if not runs or roles[runs[-1][0]]!=a:runs.append([])
                runs[-1].append(i)
        assert len(runs)==n+4
        for j,group in enumerate(runs):
            assert roles[group[0]]==(x if j%2==0 else y)
            z=j-2 if 2<=j<n+2 else n
            for i in group:bounds[i].append(z)
            if z<n:need.append((z,group))
    assert all(len(b)==2 for b in bounds)
    ok=total
    for z,group in need:
        vs={sum(bounds[i])-z for i in group}
        if z in vs or n in vs:continue
        for h in [1,0]:
            hit=0
            for t in vs:hit|=rows[t][h]
            ok&=hit|(total^rows[z][h])
        if not ok:break
    return ok

def joint(roles):
    seq=''
    for a,b in zip(roles,roles[1:]):
        c=str(3-a-b)
        if not seq or seq[-1]!=c:seq+=c
    return seq

def digits(k,n):
    return tuple(1+k//(3**j)%3 for j in range(n))

def first(m,n):
    return ''.join(map(str,digits((m&-m).bit_length()-1,n))) if m else '-'

def independent(n):
    total,H=upperbits(n)
    seen=[0]*5
    bykind=Counter()
    d4={}
    for roles in skeletons(n+4,4):
        k=3*(n+4)-len(roles)-3
        assert 2<=k<=4
        bykind[k]+=1
        val=mask(roles,n,total,H)
        seen[k]|=val
        if k==4:
            a=joint(roles)
            d4[a]=d4.get(a,0)|val
    # 不作间隔扫描。取所有实际可选的首峰，分别计算受限前缀及反向情形。
    one=total
    for b,_ in H[1:n:2]:one&=total^b
    peak=0
    for a,b in H[:n:2]:peak|=b
    def low(h):
        good=total
        m=0
        for i in range(0,n,2):
            m|=good&h[i][1]
            if i+1<n:good&=total^(h[i][1]|h[i+1][0])
        return m&(total^h[n-1][0])
    sides=(low(H)|low(H[:n][::-1]))
    easy=seen[2]|seen[3]
    hard=total^easy
    exact=seen[4]&hard
    assert not (hard&one&~sides)
    assert not ((sides|one)&hard&~exact)
    # 若偶位全是 1，代价为 4 当且仅当首尾都是 1，首个奇位 3 之前
    # 和末个奇位 3 之后都出现过奇位 2。
    def twoBefore(h):
        ok=total
        bit=0
        for b,c in h[:n:2]:
            bit|=ok&b&~c
            ok&=total^c
        return bit
    expected=one&peak&~H[0][0]&~H[n-1][0]&twoBefore(H)&twoBefore(H[:n][::-1])
    assert expected==one&exact
    print('长度',n,'角色表数',dict(sorted(bykind.items())),'最小代价 2/3/4/>4',
          seen[2].bit_count(),(easy^seen[2]).bit_count(),exact.bit_count(),(hard^exact).bit_count(),
          '偶位1恰四',expected.bit_count(),first(expected,n),'前缀或镜像恰四',(sides&exact).bit_count(),
          '前缀外恰四',first(exact&~sides,n),'首个>4',first(hard^exact,n),flush=True)
    if n>=7:
        print('恰四的换对顺序',[(k,(m&hard).bit_count(),first(m&hard,n)) for k,m in sorted(d4.items()) if m&hard],flush=True)
        for k,m in sorted(d4.items()):
            rest=m&hard
            for a,b in d4.items():
                if a!=k:rest&=~b
            if rest:print('不可替代',k,rest.bit_count(),first(rest,n),flush=True)

def moves(w):
    i=next(i for i in range(0,len(w),2) if w[i]==2)
    j=next(i for i in range(0,len(w),2) if w[i]==3)
    assert i<j and w[0]==w[-1]==1 and max(w[1:j:2])==1
    def run(x,y,l):
        return [((x,y)[k%2],v) for k,v in enumerate(l)]
    return ([(0,3),(1,3),(2,3)]+run(1,2,w[:-1])+run(0,2,w[:i])+[(0,1)]+
            run(1,0,w[1:j])+[(0,2)]+run(2,0,w[i+1:]+(3,))+[(0,3)]+
            run(1,0,w[j+1:]+(3,3)))

def read(s,x,y):
    out=[]
    for a,v in s:
        if a in (x,y):
            if out and a==out[-1][0]:out[-1]=(a,max(out[-1][1],v))
            else:out.append((a,v))
    return out

def check(s,w):
    if any(a==b for (a,h),(b,g) in zip(s,s[1:])):return False
    for x,y in pairs:
        tape=read(s,x,y)
        if len(tape)!=len(w)+4 or any(a!=(x,y)[j%2] for j,(a,v) in enumerate(tape)):return False
        if tuple(v for a,v in tape[2:-2])!=w:return False
    return True

def examples():
    rng=Random(592)
    digest=sha256()
    count=Counter()
    defects={}
    kept=Counter()
    def test(w):
        s=moves(w)
        assert len(s)==3*len(w)+5 and check(s,w)
        digest.update(bytes(w)+bytes(a*4+v for a,v in s))
        count[w[-2]]+=1
        for label,k in [('删去暂停',len(w)+2+next(i for i in range(0,len(w),2) if w[i]==2)),
                         ('删去末端',-1),('删去初始C',2)]:
            if label not in defects:
                z=s.copy()
                z.pop(k)
                assert 3*(len(w)+4)-len(z)-3==5
                if not check(z,w):defects[label]=''.join(map(str,w))
                else:kept[label]+=1
    for n in range(7,16,2):
        for j in range(4,n-1,2):
            for u in product((1,2),repeat=j//2-1):
                if 2 not in u:continue
                p=(1,1)+tuple(v for a in u for v in (a,1))+(3,)
                for t in product((1,2,3),repeat=n-j-2):test(p+t+(1,))
    for _ in range(512):
        k=rng.randrange(1,120)
        b=rng.randrange(1,300,2)
        w=(1,1)+tuple(v for a in [2]+[rng.randint(1,2) for _ in range(k)] for v in (a,1))
        w+=(3,)+tuple(rng.randint(1,3) for _ in range(b))+(1,)
        test(w)
    assert set(defects)=={'删去末端','删去初始C'} and kept['删去暂停']==sum(count.values())
    print('删后仍合法但代价 5',dict(kept))
    print('逐步构造总数',sum(count.values()),'末偶位',dict(count),digest.hexdigest(),'删项反例',defects)
if __name__=='__main__':
    print('程序摘要',sha256(Path(__file__).read_bytes()).hexdigest(),flush=True)
    for n in range(1,int(sys.argv[1])+1,2):independent(n)
    examples()
    print('EVEN_INDEPENDENT_OK')
