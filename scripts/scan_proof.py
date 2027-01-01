"""正向生成三读头证书。只用各模板的公共充分比较，并允许忘掉已证上界。"""
from collections import Counter
from itertools import combinations
from check_binary import record, need

SUFFICIENT = (
    ((2,4),(6,2),(9,5),(9,7),(11,13),(11,15),(14,18),(18,16)),
    ((5,3),(9,3),(9,5),(9,13),(9,15),(13,15)),
    ((10,6),(10,12),(12,22),(12,24),(12,26),(17,15),(26,22),(26,24)),
    ())
EDGES = ((0,1),(0,2),(1,2))
START = ((0,0,0),(None,None,None),())

def other(e,i):
    return ((1,2),(0,2),(0,1))[e][i%2]


def moves(pos):
    for i,j in combinations(range(3),2):
        if EDGES[i][pos[i]%2]==EDGES[j][pos[j]%2]:
            return ((i,),(j,),(i,j))
    return ()


class Scan:
    def __init__(self,n,cs=None):
        self.n=n
        self.tape,allowed=record(n)
        self.end=len(self.tape)-2
        self.cs=SUFFICIENT[n-1] if cs is None else cs
        need(set(self.cs)<=allowed,'使用了非法的优先级')
        self.above=[tuple(k for k,r in self.cs if r==i) for i in range(len(self.tape))]

    def meet(self,c,i,j):
        x,y=self.tape[i],self.tape[j]
        if x is None or y is None or x<y: return ()
        if y<x: return c
        if c is None: return self.above[j]
        return tuple(k for k in c if k in self.above[j])

    def done(self,s):
        return s[0][1]==s[0][2]==self.end

    def children(self,s):
        p,c,h=s
        actions=moves(p)
        if not actions: return
        u=list(c)
        for i in actions[-1]:
            j=other(i,p[i]); u[i]=self.meet(c[i],p[i],p[j])
        for a in actions:
            if any(p[k]>=self.end or u[k] is None for k in a): continue
            q=tuple(z+int(k in a) for k,z in enumerate(p))
            v=tuple(None if k in a else u[k] for k in range(3))
            new=tuple((k,p[k],u[k]) for k in a if u[k])
            if any(other(k,i)==l and other(l,j)==k and i in b and j in r
                   for k,i,r in new for l,j,b in h+new): continue
            g=tuple((k,i,r) for k,i,r in new+h if any(z>=q[other(k,i)] for z in r))
            yield q,v,g

    def layers(self):
        todo=[Counter() for _ in range(3*self.end+1)]; todo[0][START]=1
        for layer in todo:
            for s,count in layer.items():
                if self.done(s): continue
                for child in self.children(s):
                    todo[sum(child[0])][child]+=count
        return todo

    def stats(self):
        layers=self.layers()
        total=sum(count for layer in layers for s,count in layer.items() if self.done(s))
        num=sum(map(len,layers)); pos={s[0] for layer in layers for s in layer}
        print('模板',self.n,'路径',total,'状态',num,'读头位置',len(pos),'最大层',max(map(len,layers)),
              '最长历史',max(len(s[-1]) for layer in layers for s in layer),flush=True)
        return total

if __name__=='__main__':
    for n in range(1,5):
        need(Scan(n).stats()==0,'出现成功路径')
