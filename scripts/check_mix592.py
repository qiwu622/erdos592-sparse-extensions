"""与证书生成器独立。按物理角色给交替段编号，每个读带状态只记录
段号、下一个角色和达到过上限的角色集合，不解释 Lean 的余任务短码。"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import json,sys
assert __debug__
PAIRS=('ab','ac','bc')
def pair(a,b):return ''.join(sorted((a,b)))

class Plan:
    def __init__(self,s):
        self.program=s
        self.moves=[]
        self.strips={p:[] for p in PAIRS}
        a,b,c='abc'; free=False
        assert len(s)%3==0
        for i in range(0,len(s),3):
            cap=dict(zip(sorted((a,b)),map(int,s[i+1:i+3])))
            assert all(1<=x<=4 for x in cap.values())
            last=s[i].lower();high=last!=s[i]
            assert last in (a,b)
            other=a if last==b else b
            self.moves.append((a,b,c,cap,last,high,free))
            self.strips[pair(a,b)].append(('main',i//3))
            self.strips[pair(last,c)].append(('eat',cap[last]))
            self.strips[pair(other,c)].append(('guard',cap[other],high))
            a,b,c=other,c,last
            free=high
        self.close=(a,b,c)
        for p,t in self.strips.items():
            t.append(('tail',) if p==pair(a,b) else ('free',))
        self.automata={p:Machine(self,p) for p in PAIRS}

    def witness(self,w):
        W=(4,4)+tuple(w)+(4,4)
        sizes={}
        for m in self.automata.values():
            d={m.zero:{}}
            for x in W:
                new={}
                for state,cuts in d.items():
                    for v,r in m.single(state,x):
                        cut=cuts.copy()
                        if r is not None:cut[r]=cut.get(r,0)+1
                        new.setdefault(v,cut)
                d=new
            cuts=next(t for v,t in d.items() if m.final(v))
            assert not (sizes.keys() & cuts.keys())
            sizes.update(cuts)
        ptr=dict.fromkeys(PAIRS,0);moves=[]
        for i,(a,b,c,cap,last,high,free) in enumerate(self.moves):
            p=pair(a,b)
            for j in range(sizes[i]):
                role=(a,b)[j%2]
                x=W[ptr[p]];ptr[p]+=1
                moves.append((role,min(3,cap[role],x)))
            assert role==last
            ptr[pair(last,c)]+=1
        a,b,c=self.close
        for j,x in enumerate(W[ptr[pair(a,b)]:]):moves.append(((a,b)[j%2],min(3,x)))
        assert len(moves)==3*len(W)-len(self.moves)-2
        assert all(a!=b for (a,_),(b,_) in zip(moves,moves[1:]))
        # 直接按两个可见角色投影，合并所有相邻的同角色游程，再比较填充后的词。
        for p in PAIRS:
            out=[]
            for r,h in moves:
                assert 1<=h<=3
                if r not in p:continue
                if out and out[-1][0]==r:out[-1]=(r,max(h,out[-1][1]))
                else:out.append((r,h))
            assert len(out)==len(W)
            assert all(r==p[i%2] and x in (4,h) for i,((r,h),x) in enumerate(zip(out,W)))
        return ''.join(a+str(h) for a,h in moves)

class Machine:
    # side 的 guard 只检查下一步，不能多消费一个字母。
    zero=(0,'',0)
    def __init__(self,plan,pair):
        self.plan=plan
        self.seq=plan.strips[pair]
        self.go=lru_cache(None)(self._step)
    def single(self,state,x):
        i,r,H=state
        if i==len(self.seq):return
        step=self.seq[i]
        if step[0]=='guard':
            if x!=4 and (x<step[1] or step[2] and x!=step[1]):return
            i+=1;step=self.seq[i]
        tag=step[0]
        if tag=='free':
            if x==4:yield (i+1,'',0),None
        elif tag=='tail':yield (i,'',min(H+1,2)),None
        elif tag=='eat':
            if x in (4,step[1]):yield (i+1,'',0),None
        else:
            assert tag=='main'
            j=step[1];a,b,c,cap,last,high,free=self.plan.moves[j]
            who=r or a
            if x!=4 and x>cap[who] and (r or not free):return
            bit=lambda a:1<<'abc'.index(a)
            if x>=cap[who]:H|=bit(who)
            other=b if who==a else a
            if who==last and (H&bit(last) or cap[last]==4) and (not high or H&bit(other)):
                yield (i+1,'',0),j
            yield (i,other,H),j
    def _step(self,S,x):return frozenset(v for u in S for v,_ in self.single(u,x))
    def final(self,v):return v[0]==len(self.seq) or (self.seq[v[0]][0]=='tail' and v[2]>=2)
    def begin(self):return self.go(self.go(frozenset([self.zero]),4),4)
    def ok(self,S):return any(map(self.final,self.go(self.go(S,4),4)))

def check(rows,raw,trim,out):
    # 对候选表中每个入口及每一带重新遍历全部可达积状态，绝不读取生成器的带图。
    table=json.loads(Path(raw).read_text())['table']
    def edge(q,x):
        if str(q) in table:return table[str(q)][x-1]
        return table[str(q^1)][x-1]^1
    result=Counter();ex=None;fail=None
    entries=json.loads(Path(rows).read_text());roots=set()
    for i,q,s,_,_ in entries:
        assert i==len(roots) and q not in roots;roots.add(q)
        p=Plan(s)
        assert len(p.moves)<=12
        examples=set()
        for m in p.automata.values():
            start=(q,m.begin());todo=[start];paths={start:()}
            for a,S in todo:
                w=paths[a,S]
                if a&1:
                    assert m.ok(S),(a,s,w)
                    if len(w)%2:examples.add(w)
                    result['终态']+=1
                for x in (1,2,3):
                    b=edge(a,x)
                    if not b:continue
                    R=m.go(S,x)
                    assert R
                    result['实边']+=1
                    if (b,R) not in paths:
                        paths[b,R]=w+(x,);todo.append((b,R))
            result['积状态']+=len(todo)
        for w in sorted(examples):
            trace=p.witness(w)
            result['投影复算']+=1
            if ex is None or len(w)>len(ex[0]):ex=(w,s,trace)
            if fail is None:
                for j in range(1,len(s),3):
                    if s[j]=='1':continue
                    bad=s[:j]+'1'+s[j+1:]
                    for k,m in Plan(bad).automata.items():
                        S=m.begin()
                        for x in w:S=m.go(S,x)
                        if not m.ok(S):fail=(w,s,bad,k);break
                    if fail:break
        result['指令']+=1
    rs=json.loads(Path(trim).read_text())
    used=set()
    for j in [11,12,*range(15,41)]:
        graph=rs[str(j)]
        used.update(graph[0][4:])
        assert set(graph[0][4:])<=roots
        for q,a,b,c,*S in graph:
            result['域行']+=1
            assert not q&1 or any(n&1 for n in S)
            for x,k in enumerate((a,b,c),1):
                if k<0:assert not edge(q,x)
                else:
                    assert graph[k][0]==edge(q,x)
                    assert set(graph[k][4:])<={edge(n,x) for n in S}
    assert used==roots and ex and fail and len(roots)==157
    Path(out).write_text(json.dumps({'counts':dict(result),'longest':ex,'mutated':fail},ensure_ascii=False,indent=1)+'\n')
    print('INDEPENDENT',dict(result))
    print('TRACE',*ex);print('MUTATION',*fail)
    print('INDEPENDENT_OK')
if __name__=='__main__':check(*sys.argv[1:])
