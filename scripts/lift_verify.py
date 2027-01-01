"""对角词与非对角三元组的正向后缀动态规划。独立从头检查物理见证。
只在专属标准 CPU 运行。取回的数据可在本地只做短见证审计。"""
from pathlib import Path
from itertools import product
import subprocess,hashlib,sys,re,json,collections
assert __debug__
root=Path(__file__).resolve().parents[1]
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def family():
    _,x,y=(root/'sources/joa-ejemplo15.txt').read_text().splitlines()[0].split()
    t=''.join(a+b for a,b in zip(x,y))+x[-1]
    assert len(t)==141 and t==''.join(re.findall('[123]',(root/'lean/Coord141.lean').read_text().split(':= [')[1].split(']')[0]))
    out=[]
    # 按正读顺序枚举，禁 23 和末尾 2
    for n,m in enumerate([1,2,5,13,34,89,233]):
        batch=[]
        for p in product("123",repeat=n):
            code=''.join(p)
            if code.endswith('2') or '23' in code:continue
            batch.append(t[:-8]+''.join(a+'1' for a in code)+t[-8:])
        assert len(set(batch))==m
        out+=batch
    assert len(set(out))==377
    return out
def cases():
    ws=family()
    for w in ws:yield 'diag',(w,w,w)
    # 三个方向独立，刻意使长度各不相同。
    for i,j,k in [(0,1,143),(7,2,95),(46,137,376),(3,11,238)]:
        for _ in range(3):
            yield 'mixed',(ws[i],ws[j],ws[k])
            i,j,k=j,k,i
            yield 'mixed',(ws[j],ws[i],ws[k])
    for w in ['1','2','3','12321','11121','31211','231','223','131','121']:
        yield 'control',(w,w,w)
def decode(s):return [divmod(int(a)-1,3) for a in s]
def play(ws,s):
    assert re.fullmatch('[1-9]+',s)
    a=decode(s)
    assert all(x!=y for (x,_),(y,_) in zip(a,a[1:]))
    for w,(i,j) in zip(ws,[(0,1),(0,2),(1,2)],strict=True):
        moves=[]
        for v,z in a:
            if v not in (i,j):continue
            if moves and moves[-1][0]==v:moves[-1]=(v,max(z+1,moves[-1][1]))
            else:moves.append((v,z+1))
        assert len(moves)==len(w)+4
        assert [v for v,_ in moves]==[i if n%2==0 else j for n in range(len(w)+4)]
        assert ''.join(str(h) for _,h in moves[2:-2])==w
    return sum(map(len,ws))+9-len(a)
def verify(k,ws,line):
    vs,n,m,s=line.split()
    v=int(vs)
    assert int(n)>0 and int(m)>0
    assert play(ws,s)==v
    if k!='control':assert v==15
    return v,int(n),int(m)
def solve():
    subprocess.run(['g++','-std=c++17','-Wall','-Wextra','-Werror','-O3','scripts/lift_physical.cpp','-o','walk'],check=True)
    p=subprocess.Popen(['./walk'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    with Path('physical.tsv').open('x') as f:
        for i,(k,ws) in enumerate(cases()):
            print(*ws,file=p.stdin,flush=True)
            line=p.stdout.readline().strip()
            v,n,m=verify(k,ws,line)
            if k=='control':
                from check_spectrum592 import physical
                a,_=physical(tuple(map(int,ws[0])))
                assert a[0]==v
            print(i,k,line,sep='\t',file=f,flush=True)
            if i%40==0 or i==376 or i==400:print('READ',i,k,v,n,m,flush=True)
    p.stdin.close()
    assert p.wait()==0
def check(f):
    cnt=collections.Counter()
    states=edges=0
    failed=0
    for i,((k,ws),line) in enumerate(zip(cases(),f.read_text().splitlines(),strict=True)):
        j,q,r=line.split('\t')
        assert str(i)==j and k==q
        v,n,m=verify(k,ws,r)
        states+=n;edges+=m;cnt[k,v]+=1
        if i%17==0:
            try:play(ws,r.split()[-1][1:])
            except AssertionError:failed+=1
            else:raise ValueError('删除首动作后仍通过')
    assert cnt['diag',15]==377 and cnt['mixed',15]==24 and failed==25
    print('PHYSICAL_OK',sha(f),states,edges,sorted(cnt.items()),'漏首动作拒绝',failed)
if __name__=='__main__':
    if len(sys.argv)==1:solve();check(Path('physical.tsv'))
    else:check(Path(sys.argv[1]))
