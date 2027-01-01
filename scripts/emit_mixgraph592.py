"""为混合词的直接域生成读带证书。只在 Colab 上运行完整构造。
源规则是候选。任何改动都要通过任意字母后继、终态和三个起点的内核检查。"""
from mix592 import parse,compile,derive,init,progs,nexts,done,table
from emit_mixwindow592 import direct,trim,ids
from hashlib import sha256
from pathlib import Path
from collections import defaultdict,Counter
import sys,json,struct

def code(t):
    k=t[0]
    if k=='e':return 0
    if k=='s':return 1
    if k=='r':return 2+8*t[1]
    tail=code(t[-1])*16384
    if k=='p':return tail+3+8*t[1]
    if k=='k':return tail+4+8*t[1]+512*t[2]
    assert k=='a'
    _,last,f,p,q,g,u,v,_=t
    return tail+7+8*p+64*q+512*last+1024*f+2048*g+4096*u+8192*v

def candidates():
    d=json.loads(direct.read_text())
    rs=json.loads(trim.read_text())
    found=defaultdict(set)
    for i in ids:
        a,k=d['bounds'][i]
        for q in rs[str(i)][0][4:]:
            c=progs[i][d['roots'][a:a+k].index(q)]
            found[q].add(c)
    return found

def closure(q,c):
    cases=[];idx={}
    def add(a,s):
        if not a:s=()
        if (a,s) not in idx:
            idx[a,s]=len(cases)
            cases.append((a,s))
        return idx[a,s]
    starts=[add(q,s) for s in init(c)]
    succ=[];prev=defaultdict(list)
    for j,(a,s) in enumerate(cases):
        assert not a&1 or done(s)
        row=[]
        for x,b in enumerate(table[a],1):
            k=add(b,nexts(s,x) if b else ())
            row.append(k);prev[k].append((j,x))
        succ.append(row)
    # 从空词接受见证逆向补足所有来源，删除无用分支，无需确定化完整性。
    need=[set() for _ in cases]
    work=[]
    def ensure(j,opts):
        options=set(opts)
        if need[j].isdisjoint(options):
            assert options
            u=min(options,key=code)
            need[j].add(u);work.append((j,u))
    for j,(a,s) in enumerate(cases):
        if a&1:ensure(j,(t for t in s if done((t,))))
    for j,u in work:
        for i,x in prev[j]:ensure(i,(t for t in cases[i][1] if u in derive(t,x)))
    # 合并修剪后完全相同的行。每个目标只保留一个确实可达的代表。
    seen={};order=[]
    def index(i):
        key=(cases[i][0],tuple(sorted(need[i])))
        if key not in seen:
            seen[key]=len(order);order.append(i)
        return seen[key]
    begin=[index(i) for i in starts]
    rows=[]
    for i in order:
        rows.append((cases[i][0],tuple(index(k) for k in succ[i]),tuple(sorted(need[i]))))
    for j,(a,to,s) in enumerate(rows):
        assert not a&1 or done(s)
        for x,k in enumerate(to,1):
            assert table[a][x-1]==rows[k][0]
            assert set(rows[k][2])<=set(nexts(s,x))
    return begin,rows

def pack(rows):
    data=[]
    for q,nxt,ts in rows:
        data.append(struct.pack('<5H',q,*nxt,len(ts))+b''.join(code(t).to_bytes(22,'little') for t in ts))
    out=[]
    for i in range(0,len(rows),32):
        block=data[i:i+32]; offsets=[66]
        for r in block:offsets.append(offsets[-1]+len(r))
        offsets+=[offsets[-1]]*(33-len(offsets))
        out.append(hex(int.from_bytes(struct.pack('<33H',*offsets)+b''.join(block),'little')))
    return ',\n'.join(out)

def emit(d):
    pool=candidates()
    assert len(pool)==157
    print('START_GRAPH',len(pool),sum(map(len,pool.values())))
    def header(deps):
        return ''.join('import '+m+'\n' for m in deps)+'''
/-! 由 scripts/emit_mixgraph592.py 生成。每个起点独立给出三带读法。 -/
namespace Audit592.MixCert
open Coord Coord.Corner Coord.Mix SourceLanguage
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false
'''
    def save(n,s):
        src=d/(n+'.lean')
        src.write_text(s+'end Audit592.MixCert\n')
        print('GRAPH_DATA',n,sha256(src.read_bytes()).hexdigest(),src.stat().st_size)
    paths=[];count=0;words=0;mx=0;hist=Counter();batches=[]
    group=[];sz=0
    def flush():
        nonlocal group,sz
        n='MixBatch'+str(len(batches))
        save(n,header(['MixRoot'])+'\n'.join(group))
        batches.append(n);group=[];sz=0
    for i,q in enumerate(sorted(pool)):
        c=min(pool[q],key=lambda s:(len(s),s))
        starts,rows=closure(q,c)
        cmds=parse(c)
        assert len(cmds)<=12
        hist[len(cmds)-1]+=1
        count+=len(rows); words+=sum(len(r[2]) for r in rows);mx=max(mx,max(len(r[2]) for r in rows))
        entry=' '.join(map(str,starts+[code(t) for t in compile(cmds)]))
        rules=','.join(f'⟨{str(a).lower()},{str(b).lower()},{p},{r}⟩' for a,b,p,r in cmds)
        group.append(f'''def graph{i} : ProfileCover.Table := ⟨{len(rows)},ProfileCover.unpack [
{pack(rows)}]⟩
def entry{i} : Graph.Entry := ⟨{entry.replace(' ',',')},[{rules}]⟩
theorem row{i} : Graph.full win graph{i} := by decide +kernel
theorem at{i} : Graph.triple graph{i} (names {i}) 11 entry{i} := by decide +kernel
theorem route{i} : Route {i} := route row{i} at{i}
''')
        paths.append([i,q,c,len(rows),sum(len(r[2]) for r in rows)])
        sz+=len(rows)
        if sz>=620:flush()
    if group:flush()
    (d/'routes.json').write_text(json.dumps(paths,indent=1)+'\n')
    # 全覆盖用逐次析取，从 0 起逐项给出 Route，避免依赖遍历的元程序。
    out=header(batches)
    out+='theorem routes : ∀ i, i<157 → Route i := by\n'
    out+='  have h : ∀ i ∈ ['+','.join(map(str,range(157)))+'], Route i := by\n'
    out+='    simp only [List.forall_mem_cons,List.not_mem_nil]\n'
    out+='    exact ⟨'+','.join('route'+str(i) for i in range(157))+',fun _ e => e.elim⟩\n'
    out+='  have e : List.range 157 = ['+','.join(map(str,range(157)))+'] := by decide +kernel\n'
    out+='  rw [← e] at h\n  exact fun i hi => h i (List.mem_range.mpr hi)\n#print axioms routes\n'
    save('MixRoutes',out)
    print('MIX_TOTAL',len(paths),len(batches),count,words,mx,sorted(hist.items()))
    (d/'batches.list').write_text(''.join(b+'\n' for b in batches))
if __name__=='__main__':emit(Path(sys.argv[1]))
