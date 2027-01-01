#!/usr/bin/env python3
"""固定单向直接域目录。带标签积给出必要项，无标签反链给出充分性。"""
from pathlib import Path
from direct_search import load, expand
import argparse, hashlib, json

BASE = Path(__file__).resolve().parent.parent
DATA = '1991789dd07dc2e00733a16fa10a23980bf875f6376c85ddebcbfb065fdc8e32'

def require(b,s):
    if not b: raise ValueError(s)

def labeled(direct, table):
    start = tuple(direct), 1
    todo, seen, found = [(start, '')], {start}, {}
    for (t,p),w in todo:
        if not p:
            yes = tuple(i for i,q in enumerate(t) if q&1)
            found.setdefault(yes, w)
        for x in range(3):
            node = tuple(table[q][x] for q in t), 1-p
            if node not in seen:
                todo.append((node,w+str(x+1)))
                seen.add(node)
    one = {k[0] for k in found if len(k)==1}
    require(all(one.intersection(k) for k in found), '仅取单独必要域仍有漏洞')
    print('labeled',len(seen),'supports',len(found),'singletons',len(one),
          'omit', [i for i in range(len(direct)) if i not in one])
    return [(direct[i],list(map(int,found[i,]))) for i in sorted(one)]

def antichain(required, table):
    start = frozenset(required), 1
    todo, seen = [start], {start}
    for s,p in todo:
        require(p or any(q&1 for q in s), '空后缀不被覆盖')
        for x in range(3):
            node = expand(table,s,x), 1-p
            if node not in seen:
                todo.append(node)
                seen.add(node)
    minimal = [[],[]]
    for s,p in sorted(todo,key=lambda a: (len(a[0]),sorted(a[0]))):
        if not any(t <= s for t in minimal[p]):
            minimal[p].append(s)
    def reduce(s,p):
        return next(t for t in minimal[p] if t<=s), p
    first = reduce(*start)
    todo2,ids,rows = [first],{first:0},[]
    for s,p in todo2:
        targets = []
        for x in range(3):
            node = reduce(expand(table,s,x),1-p)
            if node not in ids:
                ids[node] = len(todo2)
                todo2.append(node)
            targets.append(ids[node])
        rows.append([sorted(s),p,targets])
    print('subsets',len(seen),'minimal',sum(map(len,minimal)),'used',len(rows),
          'states',sum(len(r) for r,p,ts in rows),'edges',3*len(rows))
    return rows

def valid(table, roster, examples, rows):
    if not (rows and table[0]==(0,0,0) and rows[0][1]==1): return False
    if not set(rows[0][0]) <= {i for i,w in examples}: return False
    for s,p,ts in rows:
        if not (p in (0,1) and len(ts)==3 and all(q in table for q in s)): return False
        if not p and not any(q&1 for q in s): return False
        for x,j in enumerate(ts):
            if not 0<=j<len(rows): return False
            t,a,_ = rows[j]
            if a!=1-p or not set(t)<={table[q][x] for q in s}: return False
    for q,w in examples:
        if q not in roster or len(w)%2!=1 or set(w)-{1,2,3}: return False
        for a in roster:
            r=a
            for x in w: r=table[r][x-1]
            if bool(r&1)!=(a==q): return False
    return True

def mutation_tests(table,roster,examples,rows):
    require(valid(table,roster,examples,rows),'原证书失败')
    count=0
    def reject(ws,ns):
        nonlocal count
        require(not valid(table,roster,ws,ns),'损坏证书被接受')
        count+=1
    s,p,ts=rows[0]
    for r in [[s,0,ts],[s,1,[0,*ts[1:]]],[s,1,[len(rows),*ts[1:]]],[[],1,ts],[[0],1,ts]]:
        reject(examples,[r,*rows[1:]])
    for i,(q,w) in enumerate(examples):
        for bad in [(q,w+[1]),(q,[0]+w[1:]),(examples[i-1][0],w)]:
            reject([bad,*examples[:i],*examples[i+1:]],rows)
    print('refused',count,'mutations')

def lean(roster, examples, rows):
    a=lambda l:'['+','.join(map(str,l))+']'
    return '\n'.join([
        'import DirectCover','', '/-! scripts/direct_cover.py 生成的提示，内核重新检查三个后继和全部独占词。 -/',
        'namespace Audit592.SourceLanguage.Direct', 'set_option maxRecDepth 65536',
        'set_option maxHeartbeats 0', 'set_option Elab.async false','',
        'def roster : List Nat := '+a(roster),
        'def examples : List (Nat × List Nat) := [',
        ',\n'.join(f'  ({q},{a(w)})' for q,w in examples)+']',
        'def required := examples.map Prod.fst',
        'def rows : Array Row := #[',
        ',\n'.join(f'  ⟨{a(s)},{p},{i},{j},{k}⟩' for s,p,(i,j,k) in rows)+']',
        '', 'end Audit592.SourceLanguage.Direct',''])

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    parser.add_argument('--data',type=Path,default=BASE/'experiments/direct.json')
    args=parser.parse_args()
    require(hashlib.sha256(args.data.read_bytes()).hexdigest()==DATA,'输入指纹不符')
    _,_,roster,table=load(args.data)
    examples=labeled(roster,table)
    required=[q for q,_ in examples]
    require(len(set(roster))==51 and set(roster)-set(required)=={354,2490,2626,3094},'选择不符')
    print('shortest exclusive lengths',[len(w) for _,w in examples])
    rows=antichain(required,table)
    mutation_tests(table,roster,examples,rows)
    for file,s in [('lean/DirectData.lean',lean(roster,examples,rows)),
                   ('experiments/direct-exclusive.json',json.dumps(dict(examples),indent=1)+'\n')]:
        f=BASE/file
        if args.write: f.write_text(s)
        require(f.read_text()==s,'提示不一致 '+file)
        print('verified',file,len(s.encode()),hashlib.sha256(s.encode()).hexdigest())

if __name__=='__main__': main()
