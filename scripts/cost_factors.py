"""专属 Colab。固定稿本因子谓词与子句，去掉高代价轮廓后的精确实验。"""
from collections import Counter,defaultdict
from pathlib import Path
from hashlib import sha256
import sys

SOURCE=Path('../proof/verificacion/factores.txt')
DIGEST='d78230a5aaa2601ca51d299bd313dd456b3ea54a7470fa7aea85e5d168791dc4'
HOT=(4,5,8,10)

def headers(ids=HOT):
    assert sha256(SOURCE.read_bytes()).hexdigest()==DIGEST
    k=-1
    with SOURCE.open() as f:
        for line in f:
            if line.startswith('caso'):
                k+=1
                if k not in ids:continue
                _,z,t,m=line.split()
                vs={};local=[];profiles=[]
            elif k not in ids or not line.strip():continue
            elif line.startswith('fin'):
                assert set(vs)==set(range(1,len(vs)+1))
                assert all(x<0 for _,c in profiles for x in c)
                assert all(len({vs[abs(i)][0] for i in c})==1 for c in local)
                yield k,(int(z),t,m),vs,local,profiles
            elif line.startswith('@'):
                j,x,n,*a=map(int,line.split()[1:]);assert len(a)==4*n and x not in vs
                assert 0<=j<len(m)
                vs[x]=(j,tuple(a))
            elif line.startswith('+'):local.append(tuple(map(int,line.split()[1:])))
            elif line.startswith('r'):continue
            else:
                p,*c=line.split()
                assert len(p.lstrip('~'))%3==0
                profiles.append((p,tuple(map(int,c))))

def cost(p):return len(p.lstrip('~'))//3-1

def probe(k,header,vs,local,profiles,cap=14):
    from pysat.solvers import Solver
    h=[(p,c) for p,c in profiles if cost(p)>cap]
    base=local+[c for p,c in profiles if cost(p)<=cap]
    with Solver(name='cadical195',bootstrap_with=base) as s:
        print(k,header,'vars',len(vs),'local',len(local),'profiles',len(profiles),'cap',cap,'base',s.solve(),flush=True)
        n=0
        for p,c in h:
            if s.solve(assumptions=[-x for x in c]):
                n+=1
                if n<=3:print('sat',p,c,Counter(vs[-i][0] for i in c))
        print('propositional',k,n,'of',len(h),flush=True)
if __name__=='__main__':
    for data in headers():probe(*data)
