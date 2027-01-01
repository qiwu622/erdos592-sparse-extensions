"""20 个产品语言的独立核验。只读原始文本，不调用稿本程序、SAT 库、主机或 Lean 表。
给定任意长列词，定义变元为列自动机的接受位。局部子句、轮廓矩形和归结分别复核。
在标准 CPU 的 Colab 执行。所有删枝只基于确定性、后继集的包含关系或拒绝汇点。
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from time import monotonic
from functools import lru_cache
import json,sys

DIGEST='d78230a5aaa2601ca51d299bd313dd456b3ea54a7470fa7aea85e5d168791dc4'
assert __debug__, '必须启用断言'

def instances(src,headers):
    assert sha256(src.read_bytes()).hexdigest()==DIGEST
    expect=headers.read_text().splitlines()
    assert len(expect)==20
    h=None;k=0
    for line in src.open():
        fs=line.split()
        if not fs:continue
        op,*rest=fs
        if op=='caso':
            assert h is None and ' '.join(fs)==expect[k]
            z,b,g=rest
            assert len(g)==len(b)+1 and set(b)<=set('01') and set(g)<=set('0123')
            h=int(z),b,g
            variables={};c=[];r=[]
            continue
        assert h is not None
        if op=='fin':
            assert not rest and set(variables)==set(range(1,len(variables)+1))
            yield k,h,variables,c,r
            h=None;k+=1
            continue
        a=list(map(int,rest))
        if op=='@':
            j,x,n,*rows=a
            assert x>0 and x not in variables and 0<=j<len(g) and len(rows)==4*n and n
            d=tuple(zip(*[iter(rows)]*4,strict=True))
            assert all(bit in (0,1) and 0<=min(to) and max(to)<n for bit,*to in d)
            variables[x]=(j,d)
        elif op=='r':
            cut=a.index(0)
            assert a[-1]==0 and all(i>0 for i in a[cut+1:-1])
            r.append((tuple(a[:cut]),tuple(a[cut+1:-1])))
        else:
            assert not r and a and all(x!=0 and abs(x) in variables for x in a)
            c.append((op,tuple(a)))
    assert h is None and k==20

def refute(c,r,stat):
    # 取反目标子句，沿提示逐个单元传播。最后必须得到空子句。
    db=[None]+[u for _,u in c]
    for target,steps in r:
        bad=set(target)
        assert all(-a not in bad for a in bad)
        conflict=False
        for i in steps:
            assert 1<=i<len(db)
            if conflict:continue
            extra=set(db[i]).difference(bad)
            assert len(extra)<=1,(len(db),i,db[i],target,steps[:6],sorted(extra)[:4])
            if not extra:conflict=True
            else:
                x=extra.pop()
                assert -x not in bad
                bad.add(-x)
            stat['propagate']+=1
        assert conflict
        db.append(target)
    assert db[-1]==() and r
    stat['derived']+=len(r)

def base(h,j):
    z,b,g=h
    first=1-int(b[j-1]) if j else 0
    final=int(b[j]) if j<len(b) else 1
    q=[(first,0)];out=[]
    for s in q:
        if s is None:
            out.append((0,)+(q.index(None),)*3);continue
        e,last=s
        line=[int(e==final and last in (1,2) and (j<len(b) or last==z))]
        for x in range(1,4):
            ok=not (x==3 and (last in (0,3) or not (int(g[j]) & (1<<e))))
            if not j and not last:ok &= x==1
            t=(e^1,x) if ok else None
            if t not in q:q.append(t)
            line.append(q.index(t))
        out.append(tuple(line))
    return tuple(out)

@lru_cache(None)
def traps(d,bit):
    return frozenset(i for i,(b,x,y,z) in enumerate(d) if b!=bit and x==y==z==i)

@lru_cache(maxsize=30000)
def meet(d,e,bit):
    # 语言交后按右语言等价取商。每轮分割只看旧类，直到目标类不再变。
    q=[(0,0)];idx={q[0]:0};out=[]
    for a,b in q:
        u=d[a];v=e[b]
        row=[int(u[0] and v[0]==bit)]
        for x in range(1,4):
            key=u[x],v[x]
            if key not in idx:idx[key]=len(q);q.append(key)
            row.append(idx[key])
        out.append(row)
    part=[r[0] for r in out]
    while True:
        group={};nextp=[]
        for k,a,b,c in out:
            row=k,part[a],part[b],part[c]
            nextp.append(group.setdefault(row,len(group)))
        if part==nextp:
            result=tuple(group)
            # 逐行核对商映射与交自动机的交换性，包括初态及所有终态位。
            assert part[0]==0
            for j,(k,a,b,c) in enumerate(out):
                assert result[part[j]]==(k,part[a],part[b],part[c])
            return result
        part=nextp

def local(base,vs,clause,stat):
    j=vs[abs(clause[0])][0]
    assert all(vs[abs(x)][0]==j for x in clause)
    d=base[j]
    for x in clause:
        d=meet(d,vs[abs(x)][1],int(x<0))
        stat['local_rows']+=len(d)
        stat['local_max']=max(len(d),stat['local_max'])
        if not any(u[0] for u in d):break
    assert not any(u[0] for u in d),clause
    stat['local']+=1

def verify(src,headers,path,ids):
    start=monotonic();data=[]
    for k,h,vs,c,r in instances(src,headers):
        if ids and k not in ids:continue
        print('BEGIN',k,h,len(vs),len(c),len(r),flush=True)
        stat=Counter(variables=len(vs),states=sum(len(d) for j,d in vs.values()))
        refute(c,r,stat)
        bases=[base(h,j) for j in range(len(h[-1]))]
        for op,u in c:
            if op=='+':local(bases,vs,u,stat)
        print('COLUMNS',k,dict(stat),round(monotonic()-start,2),flush=True)
        for op,u in c:
            if op!='+':rectangle(bases,vs,u,op,stat)
        data.append([k,h,dict(sorted(stat.items()))])
        path.write_text(json.dumps(data,indent=1)+'\n')
        print('CASE_OK',k,dict(stat),round(monotonic()-start,2),flush=True)
        traps.cache_clear();meet.cache_clear();paths.cache_clear()
    assert [row[0] for row in data]==sorted(ids or range(20))
    print('ALL_OK',len(data),sha256(path.read_bytes()).hexdigest(),flush=True)

def instruction(p):
    # 角色用绝对名字。每对角色有自己的线性指令带。
    reverse=p.startswith('~'); p=p.removeprefix('~')
    assert 0<len(p)<=48 and len(p)%3==0
    a,b,c='abc'
    tapes={frozenset(key):[] for key in ['ab','ac','bc']}
    prev=False
    for r in range(0,len(p),3):
        mark,s,t=p[r:r+3]
        end=mark.lower()
        assert end in (a,b) and s in '1234' and t in '1234'
        bound=dict(zip(sorted([a,b]),[int(s),int(t)]))
        see=mark.isupper()
        tapes[frozenset((a,b))].append(('loop',a,b,end,bound,prev,see))
        for u in a,b:
            mode='eat' if u==end else 'test'
            tapes[frozenset((u,c))].append((mode,bound[u],see))
        a,b,c=(b if a==end else a),c,end
        prev=see
    for pair,L in tapes.items():L.append(('tail',) if c not in pair else ('one',))
    return reverse,list(tapes.values())

def flow(L):
    # NFA 在一个交替段中只记下一角色及两位达标标记。0 为已经终止的状态。
    # 使用位集存储状态族。peek 后继续读同一字母，入段时的宽限只用一次。
    def begin(i):
        if i==len(L):return (i,)
        if L[i][0]=='loop':return (i,L[i][1],0,L[i][5])
        if L[i][0]=='tail':return (i,2)
        return (i,)
    def moves(s,x):
        i=s[0]
        if i==len(L):return
        item=L[i];what=item[0]
        if what=='one':
            if x==4:yield begin(i+1)
        elif what=='tail':yield i,max(0,s[1]-1)
        elif what=='eat':
            if x in (item[1],4):yield begin(i+1)
        elif what=='test':
            if x in (item[1],4) or (not item[2] and x>item[1]):
                assert L[i+1][0] in ('loop','tail')
                yield from moves(begin(i+1),x)
        else:
            _,a,b,last,cap,_,out=item
            _,now,mask,free=s
            other=b if now==a else a
            if x!=4 and not free and x>cap[now]:return
            if x>=cap[now]:mask |= 1<<(now==b)
            if now==last and (cap[now]==4 or mask & (1<<(last==b))) and (not out or mask & (1<<(other==b))):
                yield begin(i+1)
            yield (i,other,mask,False)
    ids={begin(0):0};work=list(ids);accept=0;trans=[]
    for num,s in enumerate(work):
        if s==(len(L),) or (s==(len(L)-1,0) and L[-1][0]=='tail'):accept|=1<<num
        row=[0]*5
        for x in range(1,5):
            for u in moves(s,x):
                if u not in ids:
                    ids[u]=len(ids);work.append(u)
                row[x]|=1<<ids[u]
        trans.append(row)
    @lru_cache(None)
    def step(mask,x):
        r=0
        while mask:
            i=mask.bit_length()-1
            r |= trans[i][x]
            mask ^= 1<<i
        return r
    return step,accept,len(ids)

@lru_cache(maxsize=10000)
def paths(d,reverse):
    # 只留从初态能走到终态的路径，反读交换起终点并反向每条弧。
    init=[0];end=[q for q,row in enumerate(d) if row[0]]
    dead=traps(d,1)
    arcs=[[] for _ in d]
    for q,row in enumerate(d):
        if q in dead:continue
        for x in range(1,4):
            v=row[x]
            if v in dead:continue
            if reverse:arcs[v].append((x,q))
            else:arcs[q].append((x,v))
    return (end,init,arcs) if reverse else (init,end,arcs)

def insert(A,m):
    if any(n&m==n for n in A):return False
    A[:]=[n for n in A if n&m!=m]
    A.append(m)
    return True

def rectangle(bases,vs,u,op,stat):
    chosen=list(bases)
    marked=set()
    for lit in u:
        assert lit<0
        j,v=vs[-lit]
        assert j not in marked
        chosen[j]=v;marked.add(j)
    # 被约束列甚至可放宽到单个谓词的整个语言，因为只需证明包含。
    backwards,programs=instruction(op)
    if backwards:chosen.reverse()
    for tape,L in enumerate(programs):
        step,goal,n=flow(L)
        stat['nfa']+=n
        front=[step(step(1,4),4)]
        for i,d in enumerate(chosen):
            if i:front=[step(m,3) for m in front]
            entry,exit,arcs=paths(d,backwards)
            todo=[];minima=[[] for _ in arcs]
            for q in entry:
                for m in front:
                    if insert(minima[q],m):todo.append((q,m))
            for q,m in todo:
                if m not in minima[q]:continue
                for x,v in arcs[q]:
                    z=step(m,x)
                    if insert(minima[v],z):todo.append((v,z))
            front=[]
            for q in exit:
                for m in minima[q]:insert(front,m)
            assert front and 0 not in front,('prefix',op,u,tape,i,front)
            stat['visited']+=len(todo)
            stat['width']=max(stat['width'],len(front))
        assert all(step(step(m,4),4)&goal for m in front),('end',op,u,tape,front)
        step.cache_clear()
    stat['rectangles']+=1;stat['reverse']+=int(backwards)
    stat['cost_max']=max(stat['cost_max'],len(op.removeprefix('~'))//3-1)

if __name__=='__main__':verify(*map(Path,sys.argv[1:4]),set(map(int,sys.argv[4:])))
