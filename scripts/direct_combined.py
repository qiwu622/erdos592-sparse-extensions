#!/usr/bin/env python3
"""50 个直接域和 20 个产品头。生成双向覆盖的上界、下界及替换证书。"""
from direct_cover import DATA,BASE,require
from direct_search import load,expand
from source_cover import DIRECT,read_headers
from collections import defaultdict
from itertools import product
import argparse,hashlib,json

PAIRS = [(24,28),(136,168),(354,2762)]
INIT = (0,0,0,tuple(DIRECT.values()),0)
def step(tag,x):
    if tag is None: return None
    b,f,p,g,m=tag
    if x==3 and p in (0,3): return None
    h=tuple(j for l in g for j in l.derive(str(b))) if x==3 else g
    return 1-b,f or x,x,h,m|(1<<b if x==3 else 0)

def finish(tag):
    if tag is None: return False
    b,f,p,g,m=tag
    return b and m==3 and ((f,p) in [(1,1),(2,1)] or (f,p)==(1,2) and not any(l.nullable() for l in g))

def shapes(direct,table):
    start=(tuple(direct),1,INIT)
    queue=[start]; rep={start:''}; out={}
    for s in queue:
        t,b,tag=s
        if not b and not finish(tag):
            k=tuple(q for q,r in zip(direct,t) if r&1)
            out.setdefault(k,rep[s])
        for x in range(3):
            u=tuple(table[q][x] for q in t),1-b,step(tag,x+1)
            if u not in rep:
                rep[u]=rep[s]+str(x+1);queue.append(u)
    require(() not in out,'形状覆盖失败')
    print('domains',len(direct),'reachable',len(rep),'supports',len(out),'singleton',sum(len(k)==1 for k in out))
    return out

def graph(direct,table):
    start=frozenset(direct),1,INIT
    queue=[start]; seen={start}; grouped=defaultdict(list)
    for s,b,tag in queue:
        require(b or finish(tag) or any(q&1 for q in s),'空后缀拒绝')
        grouped[b,tag].append(s)
        for x in range(3):
            a=expand(table,s,x),1-b,step(tag,x+1)
            if a not in seen: seen.add(a);queue.append(a)
    mins=defaultdict(list)
    for k,S in grouped.items():
        for s in sorted(S,key=lambda u:(len(u),sorted(u))):
            if not any(t<=s for t in mins[k]): mins[k].append(s)
    def red(s,b,tag):
        return next(t for t in mins[b,tag] if t<=s),b,tag
    root=red(*start); queue=[root]; idx={root:0}; rows=[]
    for s,b,tag in queue:
        edges=[]
        for x in range(3):
            a=red(expand(table,s,x),1-b,step(tag,x+1))
            if a not in idx: idx[a]=len(queue);queue.append(a)
            edges.append(idx[a])
        rows.append((sorted(s),b,tag,edges))
    print('shape rows',len(rows),'entries',sum(len(s) for s,*_ in rows),'edges',3*len(rows))
    return rows

def run(table,q,w):
    for x in w:q=table[q][int(x)-1]
    return q&1

def reach(table,q):
    todo=[q]; rep={q:''}
    for p in todo:
        for x,r in enumerate(table[p]):
            if r not in rep: rep[r]=rep[p]+str(x+1);todo.append(r)
    return rep

def mirror(table,a,b):
    A,B=reach(table,a),reach(table,b)
    def R(q,r):return run(table,q,B[r][::-1])
    for q,r in product(A,B):
        require(R(q,b)==q&1 and R(a,r)==r&1,'边界不一致')
        for i in range(3):require(R(table[q][i],r)==R(q,table[r][i]),'反读失败')
    print('mirror',a,b,len(A),len(B))
    return list(A),list(B),[(q,r) for q,r in product(A,B) if R(q,r)]

def inclusion(table,a,b):
    todo=[(a,b)]; seen=set(todo)
    for q,r in todo:
        require(not q&1 or r&1,'语言包含失败')
        for t in zip(table[q],table[r]):
            if t not in seen: seen.add(t);todo.append(t)
    print('included',a,b,len(todo))
    return todo

def witnesses(table,direct):
    hs=read_headers()
    def assess(w):
        D=set();H=set()
        for u in (w,w[::-1]):
            D.update(q for q in direct if run(table,q,u))
            if u[0]=='1' and u[-1] in '12' and '33' not in u:
                bs=''.join(str(i%2) for i,x in enumerate(u) if x=='3')
                H.update(int(i) for i,h in hs[int(u[-1])].items() if h.matches(bs))
        return sorted(D),sorted(H)
    basic=shapes(direct[:41],table)
    full=shapes(direct,table)
    common=[q for q in direct[:41] if all(q not in p for p in PAIRS)]
    require(len(common)==36 and all((q,) in basic for q in direct[:41]),'目录不一致')
    W=[]
    for group in [[q] for q in common]+list(map(list,PAIRS)):
        w=full[tuple(group)] if len(group)==1 or group==list(PAIRS[2]) else full[group[0],]
        require(assess(w)==(group,[]),(w,assess(w),group))
        W.append((group,w))
    heads={}
    for z,b in hs.items():
        for i,p in b.items():
            w='11'+''.join(('2132','1312')[int(x)] for x in p.t)+str(z)
            require(assess(w)==([],[int(i)]),'产品头见证失败')
            heads[i]=w
    choices=[sorted(common+list(c)) for c in product(*PAIRS)]
    for s in choices:
        # 正读闭包只保证 41 域。反读与包含由另一组证书处理。
        require(len(set(s))==39 and set(s)<=set(direct),'错误选项')
    print('groups',len(W),'heads',len(heads),'minimal',len(choices),'size',len(choices[0])+len(heads))
    print('witness lengths',max(len(w) for _,w in W),max(map(len,heads.values())))
    return dict(witnesses=W,heads=heads,choices=choices)

def lean(direct,rows,data,mirrors,inc):
    fmt=lambda a:'['+','.join(map(str,a))+']'
    tf=lambda b:'true' if b else 'false'
    lines=['import DirectCombined','','/-! scripts/direct_combined.py 生成。 -/',
        'namespace Audit592.SourceLanguage.Combined','open Residual','set_option maxRecDepth 65536',
        'set_option maxHeartbeats 0','set_option Elab.async false','',
        'def catalog : List Nat := '+fmt(direct),
        'def tests : List (List Nat × List Nat) := [',
        ',\n'.join('  ('+fmt(g)+','+fmt(w)+')' for g,w in data['witnesses'])+']',
        'def groups := tests.map Prod.fst',
        'def choices : List (List Nat) := ['+',\n'.join(fmt(s) for s in data['choices'])+']',
        'def inc : List (Nat × Nat) := '+fmt(inc)]
    for i,(A,B,R) in enumerate(mirrors):
        lines.append(f'def mirror{i} : Mirror := ⟨{fmt(A)},{fmt(B)},{fmt(R)}⟩')
    tags={}; derivs={}
    for _,_,t,_ in rows:
        if t is not None:
            tags.setdefault(t,len(tags));derivs.setdefault(t[3],len(derivs))
    for l,j in derivs.items():
        lines.append(f'private def ps{j} : List Pattern := '+fmt(p.lean() for p in l))
    for (b,f,p,g,m),j in tags.items():
        lines.append(f'private def tag{j} : Option Tag := some ⟨{tf(b)},{f},{p},{tf(m&1)},{tf(m&2)},ps{derivs[g]}⟩')
    tag=lambda t:'none' if t is None else f'tag{tags[t]}'
    lines+=['def proofRows : Array State := #[',',\n'.join(
        f'  ⟨⟨{fmt(s)},{b},{i},{j},{k}⟩,{tag(t)}⟩' for s,b,t,(i,j,k) in rows)+']',
        'end Audit592.SourceLanguage.Combined','']
    return '\n'.join(lines)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    file=BASE/'experiments/direct.json'
    require(hashlib.sha256(file.read_bytes()).hexdigest()==DATA,'输入不符')
    _,_,direct,table=load(file)
    direct=direct[:50]
    mirrors=[mirror(table,*p) for p in PAIRS[:2]]
    inc=inclusion(table,*PAIRS[2])
    require(not run(table,354,'1131132') and run(table,2762,'1131132'),'严格性失败')
    data=witnesses(table,direct)
    rows=graph(direct[:41],table)
    for file,s in [('experiments/direct-combined.json',json.dumps(data,indent=1)+'\n'),
                   ('lean/DirectCombinedData.lean',lean(direct,rows,data,mirrors,inc))]:
        f=BASE/file
        if args.write:f.write_text(s)
        require(f.read_text()==s,'重建不一致')
        print(file,len(s.encode()),hashlib.sha256(s.encode()).hexdigest())
if __name__=='__main__': main()
