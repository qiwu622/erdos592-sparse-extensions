#!/usr/bin/env python3
"""核查直接域闭包并收缩循环义务。只在专属 Colab 作全尺寸优化。"""
from collections import deque,defaultdict
from pathlib import Path
from direct_search import load
from hashlib import sha256
import sys,tarfile,time,json,argparse

def read_raw(f):
    it=iter(f)
    n=int(next(it));rows=[]
    for s in it:
        q,*t=map(int,s.split());rows.append((q,tuple(t[:3]),frozenset(t[3:])))
    assert len(rows)==n and n>0
    return rows

def check(rows,T,d,start):
    assert rows and rows[0][0]==d and rows[0][2]<=start
    for i,(q,to,ss) in enumerate(rows):
        assert q and q in T and all(a in T for a in ss) and len(to)==3,(i,q)
        assert not (q&1) or any(a&1 for a in ss),(i,q,'nil')
        for x,j in enumerate(to):
            if j==-1:
                assert T[q][x]==0
            else:
                assert 0<=j<len(rows) and T[q][x]==rows[j][0],(i,q,x,j)
                assert rows[j][2]<={T[a][x] for a in ss},(i,q,x,j,'edge')
    return True

def trim(rows,T):
    need=[set() for _ in rows]
    prev=[[] for _ in rows];todo=deque()
    for i,(q,to,ss) in enumerate(rows):
        for x,j in enumerate(to):
            if j>=0:prev[j].append((i,x))
    # 优先选取已有后向依赖多的状态；若唯一，则无选择。
    def one(i,vals):
        if any(v in need[i] for v in vals):return
        if len(vals)==1:a=vals[0]
        else:
            a=min(vals,key=lambda a:(-sum(j>=0 and T[a][x] in need[j] for x,j in enumerate(rows[i][1])),a))
        need[i].add(a);todo.append((i,a))
    for i,(q,to,ss) in enumerate(rows):
        if q&1:one(i,[a for a in ss if a&1])
    while todo:
        j,b=todo.popleft()
        for i,x in prev[j]:one(i,[v for v in rows[i][2] if T[v][x]==b])
    return [(q,to,frozenset(ss)) for (q,to,_),ss in zip(rows,need)]

def reach(rows,start=0):
    new={start:0};order=[start]
    for i in order:
        for j in rows[i][1]:
            if j!=-1 and j not in new:new[j]=len(order);order.append(j)
    return [(rows[i][0],tuple(new.get(j,-1) for j in rows[i][1]),rows[i][2]) for i in order]

def redirect(rows,T):
    # 在整个证书中寻找目标相同、义务更少的行。稀有状态作为检索入口。
    by=defaultdict(list);ids=sorted(range(len(rows)),key=lambda i:(len(rows[i][2]),i))
    empty={};order={i:k for k,i in enumerate(ids)}
    for i in ids:
        q,_,ss=rows[i]
        if ss:by[q,min(ss,key=lambda a:(len(by[q,a]),a))].append(i)
        else:empty.setdefault(q,i)
    def better(q,ss,old):
        if q in empty:return empty[q]
        best=old
        for a in ss:
            for i in by.get((q,a),()):
                if order[i]>=order[best]:break
                if rows[i][2]<=ss:best=i;break
        return best
    new=[]
    for q,to,ss in rows:
        adj=tuple(-1 if j<0 else better(T[q][x],{T[a][x] for a in ss},j) for x,j in enumerate(to))
        new.append((q,adj,ss))
    return reach(new,better(rows[0][0],rows[0][2],0))

def stats(rows):return (len(rows),sum(len(s) for _,_,s in rows),len(rows[0][2]))

def reduce(rows,T,d,start):
    check(rows,T,d,start)
    for _ in range(50):
        nr=redirect(trim(rows,T),T)
        check(nr,T,d,start)
        if stats(nr) >= stats(rows):break
        rows=nr
    return rows

def save(rows):return [[q,*to,*sorted(ss)] for q,to,ss in rows]
def restore(rows):return [(r[0],tuple(r[1:4]),frozenset(r[4:])) for r in rows]

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--data',default='direct.json');p.add_argument('--archive',default='refine-first.tar.gz')
    p.add_argument('--out',default='refine-trim.json');p.add_argument('--cases',nargs='+',type=int,default=[i for i in range(41) if i not in (3,8)])
    args=p.parse_args();B,R,D,T=load(args.data)
    with tarfile.open(args.archive,'r:gz') as f:
        out={};st=[0]*6
        for i in args.cases:
            a,k=B[i];start=set(R[a:a+k]);t=time.process_time()
            raw=read_raw(f.extractfile('refine-%d.txt'%i));rows=reduce(raw,T,D[i],start)
            out[i]=save(rows);s=stats(raw)+stats(rows)
            st=[x+y for x,y in zip(st,s)]
            print(i,*s,round(time.process_time()-t,4),flush=True)
        print('TOTAL',*st)
        data=(json.dumps(out,separators=(',',':'))+'\n').encode();Path(args.out).write_bytes(data)
        print('TRIM',args.out,len(data),sha256(data).hexdigest())
if __name__=='__main__':main()
