"""首末为 1、偶位不超过 2。直接按位置构造，按角色合并，另用正向全高度图验下界。
只依赖 Python 标准库。"""
from collections import Counter
from hashlib import sha256
from itertools import product, groupby
from random import Random
from operator import itemgetter
import sys
assert __debug__
W = '1111121121211211311211212112111'
PAIRS = ('AB','AC','BC')

def projections(s):
    return tuple(''.join(str(max(x[1] for x in group))
        for _,group in groupby((x for x in s if x[0] in p),itemgetter(0))) for p in PAIRS)

def ok(w,s):
    if not all(a in 'ABC' and 1<=h<=3 for a,h in s):return False
    if any(a[0]==b[0] for a,b in zip(s,s[1:])):return False
    if any(next((r for r,_ in s if r in p),'')!=p[0] for p in PAIRS):return False
    return all(len(t)==len(w)+4 and t[2:-2]==w for t in projections(s))

def side(w):
    p=w.index('3')
    assert p%2==0
    x=w[:p:2].find('2')*2
    y=w[1:p:2].find('2')*2+1
    if y<0:return 'L'
    if x<0:return 'B'
    if x<y:return 'C'
    if '2' in w[x+1:p:2]:return 'E'
    return 'D'

def plan(w):
    ends=side(w)+side(w[::-1])
    if 'L' in ends:return 'L',[]
    if 'B' in ends:kind,rev='B',ends[1]!='B'
    elif 'C' in ends:kind,rev='C',ends[1]!='C'
    elif 'E' in ends:kind,rev='E',ends[0]!='E'
    else:kind,rev='D',False
    if rev:
        m,s=plan(w[::-1])
        assert kind==m
        return m,s[::-1]
    n=len(w)
    a=w.rindex('3')
    i=next(k for k in range(0,n,2) if w[k]!='1')
    last=[j for j in range(1,i,2) if w[j]=='2']
    if kind=='D':
        j=last.pop()
    h=last[-1] if last else -1
    s=[]
    def play(p,t):
        s.extend((p[j%len(p)],int(d)) for j,d in enumerate(t))
    play('AB','33'+w[:a])
    play('C','3')
    play('BC',w[:h+1])
    r=next(k for k in range(n-1,-1,-2) if w[k]!='1')
    if kind=='B':
        play('AC',w[:-1])
        play('BC',w[h+1:i])
        play('BA',w[a+1:])
        play('B',w[i])
        play('CB',w[i+1:])
    elif kind=='C':
        play('AC',w[:r])
        play('BC',w[h+1:i])
        play('BA',w[a+1:])
        play('CA',w[r+1:])
        play('C',w[i+1])
        play('BC',w[i+2:])
    elif kind=='D':
        b=next(k for k in range(a+2,n,2) if w[k]=='2')
        play('AC',w[:b])
        play('BC',w[h+1:j-1])
        play('BA',w[a+1:r+1])
        play('CA',w[b+1:-1])
        play('BC',w[j+1:i])
        play('BA',w[r+1:])
        play('B',w[i])
        play('CB',w[i+1:])
    else:
        l=max(k for k in range(r+1,n,2) if w[k]=='2')
        k=next(k for k in range(i+1,n,2) if w[k]=='2')
        play('AC',w[:r])
        play('BC',w[h+1:i])
        play('BA',w[a+1:l+1])
        play('CB',w[i+1:k])
        play('CA',w[r+1:-1])
        play('AB',w[l+1:])
        play('B',w[k+1])
        play('CB',w[k+2:])
    play('CBA','333')
    return kind,s

def exact(w):
    # 从第一步正向逐高度枚举。每条带记录实际游程最高值，独立于达标位和最大许可策略。
    t=(0,4,4,*map(int,w),4,4)
    n=len(t)-1
    def go(p,x,a,h):
        if a not in p:return x
        k,g=divmod(x,4)
        if p[k%2]==a:
            if k==n or (t[k]!=4 and g!=t[k]):return -1
            k,g=k+1,0
        if not k or h>t[k]:return -1
        return 4*k+max(g,h)
    table={(a,h):tuple(tuple(go(p,x,a,h) for x in range(4*(n+1))) for p in PAIRS)
           for a in 'ABC' for h in (1,2,3)}
    layers=[{} for _ in range(3*n+1)]
    layers[0][(0,0,0,'_')]=0
    edges=0
    for z,layer in enumerate(layers):
        for (x,y,b,last),q in layer.items():
            for (a,h),(f,g,k) in table.items():
                if a==last:continue
                i,j,l=f[x],g[y],k[b]
                if min(i,j,l)<0:continue
                m=i//4+j//4+l//4
                assert z<m<=z+2
                edges+=1
                key=i,j,l,a
                layers[m][key]=max(layers[m].get(key,0),q+1)
    d=max(layers[-1].values())
    print('全高度正向图',w,'状态',sum(map(len,layers)),'边',edges,'最长动作',d,'最小代价',3*n-3-d)
    return 3*n-3-d

def main():
    counts=Counter()
    cases=Counter()
    tests=Counter()
    examples={}
    digest=sha256()
    def check(w):
        name,s=plan(w)
        if name=='L':return
        d=3*(len(w)+4)-len(s)-3
        assert ok(w,s) and d<=8,(w,name,projections(s),d,s)
        cases[side(w)+side(w[::-1])]+=1
        counts[name,d]+=1
        examples.setdefault(name,w)
        digest.update((w+' '+''.join(a+str(h) for a,h in s)+'\n').encode())
        if tests[name]<200:
            i=next(i for i,(a,h) in enumerate(s) if a=='A' and h==3 and i>0)
            if not ok(w,s[:i]+s[i+1:]):tests[name]+=1
    for m in range(2,8):
        for p in product('123',repeat=m-1):
            if '3' not in p:continue
            for q in product('12',repeat=m):
                check(''.join(a+b for a,b in zip(('1',)+p,q))+'1')
    print('穷举至长度15',dict(sorted(counts.items())),flush=True)
    rng=Random(592)
    for _ in range(5000):
        def end():
            return ''.join(a+rng.choice('12') for a in ['1']+rng.choices('112',k=rng.randrange(1,27)))
        t='' if rng.randrange(2) else ''.join(rng.choice('123')+rng.choice('12') for _ in range(rng.randrange(1,25)))
        check(end()+t+'3'+end()[::-1])
    check(W)
    print('两侧组合',dict(sorted(cases.items())))
    print('含长词',dict(sorted(counts.items())),'样本',examples,'损坏检查',dict(tests),digest.hexdigest())
    assert len(cases)==16 and len(tests)==4 and min(tests.values())>=1
    assert exact(W)==8
    print('OUTER_INDEPENDENT_OK')
if __name__=='__main__':main()
