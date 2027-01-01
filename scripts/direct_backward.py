"""在各直接域的可达部分逆读，直接检验所有后缀的接受向量。大规模搜索仅用于 Colab。"""
from direct_search import load
import sys,time
from collections import defaultdict

def closure(table,s):
    live=set(s)
    todo=list(live)
    for q in todo:
        for t in table[q]:
            if t not in live:live.add(t);todo.append(t)
    return sorted(live)

def search(table,s,cap):
    qs=closure(table,s)
    idx={q:i for i,q in enumerate(qs)}
    target=sum(1<<idx[q] for q in set(s))
    J=[[idx[table[q][x]] for q in qs] for x in range(3)]
    initial=sum(1<<i for i,q in enumerate(qs) if q&1)
    # 预计算按每八位的前像
    def tables(row):
        M=[0]*len(qs)
        for i,v in enumerate(row): M[v]|=1<<i
        result=[]
        for i in range(0,len(qs),8):
            if not any(M[i:i+8]):continue
            a=[0]
            for v in M[i:i+8]:a+=[j|v for j in a]
            result.append((i,a))
        return result
    layers=list(map(tables,J))
    seen={initial};todo=[initial]
    for a in todo:
        assert target&a
        if len(seen)>=cap:return len(qs),len(seen),'limit'
        for layer in layers:
            b=0
            for i,M in layer:b|=M[(a>>i)&255]
            if b not in seen:seen.add(b);todo.append(b)
    return len(qs),len(seen),'ok'

if __name__=='__main__':
    bounds,roots,direct,table=load(sys.argv[1])
    for i in map(int,sys.argv[3:]):
        a,k=bounds[i]
        s=roots[a:a+k]+[direct[i]^1]
        start=time.monotonic()
        print(i,k,*search(table,s,int(sys.argv[2])),round(time.monotonic()-start,3),flush=True)
