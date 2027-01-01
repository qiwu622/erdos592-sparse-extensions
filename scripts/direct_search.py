#!/usr/bin/env python3
"""直接域的余语言并集。上界用于截断探测，'limit' 和 'timeout' 都不表示已证明。"""
import argparse, json, time
from collections import defaultdict, deque
from pathlib import Path

def load(path):
    data = json.loads(Path(path).read_text())
    table = {int(q):tuple(d) for q,d in data['table'].items()}
    table.update({q^1:tuple(x^1 for x in row) for q,row in list(table.items())})
    return data['bounds'],data['roots'],data['direct'],table

def expand(table, s, x):
    return frozenset(t for q in s if (t:=table[q][x]))

def taut(s):
    return 1 in s or any((q^1) in s for q in s if q&1)

def explore(table, start, parity, cap=20000, seconds=5, antichain=True):
    # parity 2 表示任意长度，0,1 分别表示未读后缀所需的奇偶性
    t0 = time.monotonic()
    todo = deque([(frozenset(start),parity,'')])
    chosen = defaultdict(list)
    active = set()
    exact = set()
    size = 0
    while todo:
        s,p,word = todo.popleft()
        if (s,p) in exact or taut(s): continue
        if not s or p!=1 and not any(q&1 for q in s):
            return 'fail',len(active),size,len(exact),word
        if len(exact)>=cap or size >= 4000000:
            return 'limit',len(active),size,len(exact),len(word)
        if len(exact)%250==0 and time.monotonic()-t0>seconds:
            return 'timeout',len(active),size,len(exact),len(word)
        exact.add((s,p))
        if antichain:
            if any(u < s for q in s for u in chosen[p,q]): continue
            key = min(s,key=lambda q:(len(chosen[p,q]),q))
            chosen[p,key].append(s)
        size += len(s)
        active.add((s,p))
        for x in range(3):
            t = expand(table,s,x)
            e = p if p==2 else 1-p
            if (t,e) not in exact: todo.append((t,e,word+str(x+1)))
    return 'ok',len(active),size,len(exact),max((len(s) for s,_ in active),default=0)

def main():
    p = argparse.ArgumentParser()
    p.add_argument('--data',default='direct.json')
    p.add_argument('--cap',type=int,default=20000)
    p.add_argument('--seconds',type=float,default=1.5)
    p.add_argument('--exact',action='store_true')
    p.add_argument('--cases',type=int,nargs='*',default=range(50))
    args=p.parse_args()
    bounds,roots,direct,table = load(args.data)
    def show(i,s,parity):
        before=time.monotonic()
        print(i,len(set(s)),*explore(table,s,parity,args.cap,args.seconds,not args.exact),
              round(time.monotonic()-before,3),flush=True)
    show('direct',direct,1)
    show('full',roots+direct[-1:],1)
    for i in args.cases:
        start,n = bounds[i]
        show(i,roots[start:start+n]+[direct[i]^1],2)

if __name__=='__main__': main()
