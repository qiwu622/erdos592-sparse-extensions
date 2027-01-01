"""专属 Colab。对合法因子做交、补与最小化，分支排除低代价矩形，按实际动作复算。"""
from cost_factors import *
from cost_near import Oracle,head,source
from pysat.solvers import Solver
from functools import lru_cache
from time import monotonic
from collections import deque
import random

# 平坦 DFA，初态均为 0，状态 q 的第 4q 项为接受位。
def domain(header,j):
    z,t,m=header
    init=(int(t[j-1])^1 if j else 0,0)
    def step(s,c):
        if not s:return None
        b,p=s
        if not p and not j and c!=1:return None
        if c==3 and (p in (0,3) or not (int(m[j])>>b)&1):return None
        return 1-b,c
    def test(s):
        if not s:return 0
        b,p=s
        return int(p in (1,2) and b==(int(t[j]) if j<len(t) else 1) and (j<len(t) or p==z))
    return machine(init,test,step)

def machine(init,test,step):
    items=[init];ids={init:0};tab=[]
    for x in items:
        tab.append(test(x))
        for c in (1,2,3):
            y=step(x,c)
            if y not in ids:ids[y]=len(items);items.append(y)
            tab.append(ids[y])
    return tuple(tab)

def product(a,b,bit):
    return machine((0,0),lambda s:a[4*s[0]] & (b[4*s[1]]==bit),
                   lambda s,c:(a[4*s[0]+c],b[4*s[1]+c]))

def reduce_dfa(a):
    old=a[::4]
    if max(old)==0:return (0,0,0,0)
    while True:
        ids={};quot=[];out=[]
        for i in range(0,len(a),4):
            key=a[i],old[a[i+1]],old[a[i+2]],old[a[i+3]]
            if key not in ids:ids[key]=len(ids);out.extend(key)
            quot.append(ids[key])
        if tuple(quot)==old:return tuple(out)
        old=tuple(quot)

def shortest(a,rng=None):
    todo=[(0,'')];seen={0}
    for q,w in todo:
        if a[4*q]:return w
        for c in (rng.sample([1,2,3],3) if rng else [1,2,3]):
            r=a[4*q+c]
            if r not in seen:todo.append((r,w+str(c)));seen.add(r)

def accepts(a,w):
    s=0
    for c in w:s=a[4*s+int(c)]
    return a[4*s]

class Experiment:
    def __init__(self,k,header,vs,local,profiles,cap=14,seed=0):
        self.k=k;self.header=header;self.vs=vs;self.local=local
        self.rng=random.Random(seed);self.cap=cap
        self.low=[c for p,c in profiles if cost(p)<=cap]
        self.high=[(p,c) for p,c in profiles if cost(p)>cap]
        self.base=tuple(reduce_dfa(domain(header,j)) for j in range(len(header[2])))
        self.where={-x:j for x,(j,_) in vs.items()}
        self.groups=defaultdict(list)
        for x,(j,a) in vs.items():self.groups[j].append((x,a))
        self.s=Solver(name='cadical195',bootstrap_with=local+self.low)
        self.count=Counter()
        self.solve=Oracle('--trace');self.tested={}
        self.intersect=lru_cache(maxsize=4096)(self._add)
        self.evaluate=lru_cache(maxsize=1024)(self._eval)
    def close(self):
        self.s.delete();self.solve.close();self.intersect.cache_clear();self.evaluate.cache_clear()
    def _eval(self,j,w):
        return frozenset(-x for x,a in self.groups[j] if accepts(a,w))
    def _add(self,a,x):
        self.count['products']+=1
        r=product(a,self.vs[abs(x)][1],x>0)
        self.count['max_before']=max(self.count['max_before'],len(r)//4)
        out=reduce_dfa(r)
        self.count['max_after']=max(self.count['max_after'],len(out)//4)
        return out if sum(out[::4]) else None
    def walk(self,c,limits=300,randomize=False):
        chosen=tuple(-x for x in c)
        work=list(self.base)
        for x in chosen:
            j=self.vs[x][0]
            work[j]=self.intersect(work[j],x)
            if work[j] is None:return 'empty'
        seen=set();stack=[(tuple(work),chosen)]
        while stack:
            a,q=stack.pop()
            if a in seen:continue
            seen.add(a);self.count['states']+=1
            if len(seen)>limits:return 'cut'
            if not self.s.solve(assumptions=q):self.count['unsat']+=1;continue
            parts=[shortest(t,self.rng if randomize else None) for t in a]
            bits=frozenset().union(*(self.evaluate(j,w) for j,w in enumerate(parts)))
            assert all((-abs(x) in bits)==(x>0) for x in q)
            bad=[u for u in self.low if bits.issuperset(u)]
            if not bad:
                assert all(any((x not in bits) if x<0 else (-x in bits) for x in u) for u in self.local)
                return parts
            # 按 SAT 模型估计哪些列能从当前矩形逃逸。若某列不可逃，给出局部引理。
            md={x for x in self.s.get_model() if x<0}
            self.rng.shuffle(bad)
            best=None
            for u in sorted(bad,key=lambda u:sum(x in md for x in u))[:8]:
                opt=[]
                for x in u:
                    if -x in q:continue
                    j=self.where[x];r=self.intersect(a[j],x)
                    if r is None:
                        self.s.add_clause([-v for v in q if self.vs[abs(v)][0]==j]+[-x]);continue
                    opt.append((x,j,r))
                if best is None or len(opt)<len(best):best=opt
                if len(best)<=1:break
            if not best:self.count['dead']+=1
            self.rng.shuffle(best)
            for x,j,r in sorted(best,key=lambda o:o[0] in md):
                stack.append((a[:j]+(r,)+a[j+1:],q+(x,)))
        return 'empty'
    def run(self,path,limit,rep=1):
        start=monotonic();scores=Counter()
        with open(path,'w') as f:
            for r in range(rep):
                for i,(p,c) in enumerate(self.high):
                    u=self.walk(c,limit,r!=0)
                    if isinstance(u,list):
                        w='3'.join(u)
                        assert head(w)==self.k and len(w)%2==1 and all(accepts(a,v) for a,v in zip(self.base,u,strict=True))
                        if w not in self.tested:self.tested[w]=self.solve.solve(w) if len(w)<=245 else -2
                        d=self.tested[w];assert d!=-1
                        scores[d]+=1
                        print(i,r,p,d,len(w),source(w),' '.join(u),file=f,flush=True)
                        if d>=14 or d<0:print('CANDIDATE',self.k,i,r,d,len(w),source(w),w,flush=True)
                    else:scores[u]+=1
                    if i%10==0 or i==len(self.high)-1:print('products',self.k,r,i+1,round(monotonic()-start,2),len(self.tested),dict(scores),dict(self.count),flush=True)
if __name__=='__main__':
    for data in headers(list(map(int,sys.argv[3:])) or HOT):
        e=Experiment(*data)
        e.run('rect'+str(e.k)+'.tsv',int(sys.argv[1]),int(sys.argv[2]));e.close()
