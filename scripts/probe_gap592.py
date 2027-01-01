"""固定域在双向间隔条件下是否还有未覆盖的词。直接在二值扫描状态上走完整图。"""
from direct_search import load
from pathlib import Path
from collections import deque
from itertools import product
base=Path(__file__).resolve().parents[1]
bounds,roots,direct,table=load(base/'experiments/direct.json')
def tick(a,b,s,x):
    odd,f,r,h,_=s
    if odd:
        if x==3 and f:return None
        return False,f and x<=a,x==3 or (r and x<=b),h or x==3,x
    if x==3 and r:return None
    return True,x==3 or (f and x<=b),r and x<=a,h,x
def search(qs,a,b):
    init=(True,True,False,False,0)
    def t(qs,x):return tuple(table[q][x-1] for q in qs)
    q=t(qs,a),tick(a,b,init,a)
    rep={q:str(a)}
    todo=deque([q])
    hits={}
    while todo:
        v=todo.popleft()
        qs,s=v
        if s is None:continue
        odd,f,r,h,p=s
        if not odd and not r and h and p==b:
            k=tuple(i for i,q in enumerate(qs) if q&1)
            hits.setdefault(k,rep[v])
        for x in range(1,4):
            u=t(qs,x),tick(a,b,s,x)
            if u not in rep:rep[u]=rep[v]+str(x);todo.append(u)
    return hits,len(rep)
if __name__=='__main__':
    hits={}
    for a,b in ((1,1),(1,2),(2,1),(2,2)):
        h,n=search(direct,a,b)
        print('端点',a,b,'状态数',n,'支持数',len(h))
        for k,w in h.items():hits.setdefault(k,w)
    print('全空',sorted(set(range(len(direct)))-set(i for h in hits for i in h)))
    print('单独',sorted((k[0],w) for k,w in hits.items() if len(k)==1))
    print('极小非单独',sorted((k,w) for k,w in hits.items() if len(k)>1 and not any(set(j)<set(k) for j in hits if j)))
