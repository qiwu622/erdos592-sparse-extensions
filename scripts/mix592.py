"""三带分解。只用固定版的若干上限字符串作为候选，不信任其自动机编号、接受语言或证明。"""
from pathlib import Path
from functools import lru_cache
from itertools import product
from collections import Counter,defaultdict
import json,sys
root=Path(__file__).resolve().parents[1]
cached=lru_cache(None)
def programs():
    it=iter((root/'sources/joa-perfiles.txt').read_text().splitlines())
    for i,line in enumerate(it):
        count=int(line.split()[-1])
        yield [next(it).strip() for _ in range(count)]
progs=list(programs())

def parse(s):
    assert len(s)%3==0
    a,b,c='abc'
    seq=[]
    for i in range(0,len(s),3):
        h=s[i];d=h.lower()
        assert d in (a,b)
        u,v=map(int,s[i+1:i+3])
        p,q=(u,v) if a<b else (v,u)
        seq.append((d==a,h.isupper(),p,q))
        a,b,c=(b,c,a) if d==a else (a,c,b)
    return tuple(seq)

# 用元组直接表示每条带上依次执行的规则。
def compile(seq):
    x,y,z=('r',2),('s',),('s',)
    for i in range(len(seq)-1,-1,-1):
        stop,g,p,q=seq[i]
        u=('a',stop,g,p,q,i>0 and seq[i-1][1],False,False,y)
        if stop:x,y,z=u,('p',p,z),('k',q,g,x)
        else:x,y,z=u,('k',p,g,x),('p',q,z)
    return x,y,z

@cached
def derive(t,x):
    if t[0]=='e':return ()
    if t[0]=='s':return (('e',),) if x==4 else ()
    if t[0]=='r':return (('r',max(0,t[1]-1)),)
    if t[0]=='p':return (t[2],) if x in (4,t[1]) else ()
    if t[0]=='k':
        _,p,f,u=t
        return derive(u,x) if x in (4,p) or not f and x>=p else ()
    _,stop,g,p,q,first,u,v,w=t
    if x!=4 and not first and x>p:return ()
    hit=u or p<=x
    a=('a',not stop,g,q,p,False,v,hit,w)
    return (w,a) if stop and (p==4 or hit) and (not g or v) else (a,)

@cached
def nexts(t,x):
    return tuple(sorted({v for u in t for v in derive(u,x)}))
@cached
def upto(t):return nexts(nexts(t,4),4)
@cached
def done(t):
    return any(x in [('e',),('r',0)] for x in upto(t))
@cached
def tick(s,x):
    t=tuple(nexts(u,x) for u in s)
    if all(t):return t
    return ()
@cached
def ok(s):
    return bool(s) and all(done(t) for t in s)

def init(s):
    return tuple(upto((t,)) for t in compile(parse(s)))
def accepts(s,w):
    g=init(s)
    for x in w:
        if not g:return False
        g=tick(g,int(x))
    return ok(g)

# 直接从本地保存的域起点取到可达行。只用于对照覆盖范围。
def domains():
    d=json.loads((root/'experiments/direct.json').read_text())
    table={int(q):tuple(u) for q,u in d['table'].items()}
    table.update({q^1:tuple(x^1 for x in u) for q,u in list(table.items())})
    return d['direct'],table
direct,table=domains()

def domain(i):
    if i=='xx':
        # 首末依次是 1,2。奇位先出现 3，偶位至少有一个 3，最后一次 3 在奇位。
        st=(0,0,0);seen={st:2};work=[st];d={0:(0,0,0)}
        for start,seen3,z in work:
            out=[]
            for x in (1,2,3):
                if start==0 and x!=1 or x==3 and start==1 and not seen3:
                    out.append(0);continue
                y=seen3
                if x==3:y=2 if start==1 else 1 if y<=1 else 3
                q=(2 if start==1 else 1,y,x)
                if q not in seen:
                    work.append(q);seen[q]=2*len(work)+int(q==(1,3,2))
                out.append(seen[q])
            d[seen[start,seen3,z]]=tuple(out)
        return 2,d
    return direct[int(i)],table

def walk(i,seqs,limit=3000):
    start,d=domain(i)
    st=(start,tuple(sorted(set(map(init,seqs)))))
    todo=[st]; seen={st:''}
    for q,G in todo:
        w=seen[(q,G)]
        if q&1 and not any(map(ok,G)):return w,len(todo)
        for x,a in enumerate(d[q],1):
            if not a:continue
            r=a,tuple(sorted(set(t for g in G if (t:=tick(g,x)))))
            if r not in seen:
                if len(todo)>=limit:return None,len(todo)
                seen[r]=w+str(x)
                todo.append(r)
    return True,len(todo)

def chosen(i):
    d=json.loads((root/'experiments/direct.json').read_text())
    w=json.loads((root/'experiments/refine-trim.json').read_text())[str(i)][0][4:]
    off,k=d['bounds'][i]
    return [progs[i][d['roots'][off:off+k].index(j)] for j in w]
if __name__=='__main__':
    for s in sys.argv[1:]:
        i=int(s)
        u=chosen(i)
        print(i,len(u),u if len(u)<12 else u[:4])
        print(walk(i,u,500),flush=True)
