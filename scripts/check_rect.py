"""在专属 Colab，独立从原始 DFA 表重放给定分段的全部因子子句，再核对真实代价。"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from subprocess import Popen, PIPE
import sys

from coordination import check
from coord_bound import search

FILE=Path('../proof/verificacion/factores.txt')
SHA='d78230a5aaa2601ca51d299bd313dd456b3ea54a7470fa7aea85e5d168791dc4'
HEADS={4:('1001','00102',13),5:('110011','0201020',8),
       8:('110101','0203010',66),10:('11010','020301',24)}

def tables(want):
    assert sha256(FILE.read_bytes()).hexdigest()==SHA
    case=-1
    with FILE.open() as f:
        for raw in f:
            fields=raw.split()
            if not fields:continue
            token=fields[0]
            if token=='caso':
                case+=1
                if case in want:
                    seed,mask,n=HEADS[case]
                    assert fields[1:]==['1',seed,mask]
                    var={};local=[];low=[];high=[]
                continue
            if case not in want:continue
            if token=='fin':
                assert set(var)==set(range(1,len(var)+1)) and len(high)==n
                yield case,var,local,low,high
            elif token=='@':
                j,x,m,*a=map(int,fields[1:])
                assert 0<=j<len(mask) and x not in var and len(a)==4*m and m>0
                rows=list(zip(*[iter(a)]*4,strict=True))
                assert all(b in (0,1) and min(r)>=0 and max(r)<m for b,*r in rows)
                var[x]=(j,rows)
            elif token=='+':local.append(tuple(map(int,fields[1:])))
            elif token!='r':
                c=tuple(map(int,fields[1:]))
                assert c and max(c)<0
                l=len(token.removeprefix('~'))
                assert l%3==0 and l<=48
                (high if l==48 else low).append((token,c))

def read(row,k):
    i,r,p,d,n,s,*us=row.split()
    t,m,_=HEADS[k]
    assert len(us)==len(m)==len(t)+1
    w='3'.join(us)
    assert w[0]==w[-1]=='1' and len(w)==int(n) and len(w)%2==1
    assert set(w)<=set('123') and '33' not in w
    assert s==''.join(str(x&1) for x,c in enumerate(w) if c=='3')
    offset=0
    for j,u in enumerate(us):
        assert u and u[0]!='3' and u[-1]!='3'
        for x,c in enumerate(u,offset):
            if c=='3':assert (1<<(x&1))&int(m[j])
        offset+=len(u)
        if j<len(t):
            assert w[offset]=='3' and offset%2==int(t[j])
            offset+=1
    assert offset==len(w)
    return int(i),int(r),p,int(d),w,us

def verify(record,var,local,low,high):
    i,r,p,d,w,us=record
    assert 0<=i<len(high) and high[i][0]==p and r>=0 and 0<=d<=15
    truth={}
    for x,(j,rows) in var.items():
        q=0
        for c in us[j]:q=rows[q][int(c)]
        truth[x]=bool(rows[q][0]);truth[-x]=not truth[x]
    assert all(any(map(truth.__getitem__,c)) for c in local)
    assert all(any(map(truth.__getitem__,c)) for _,c in low)
    matches=[a for a,(_,c) in enumerate(high) if not any(map(truth.__getitem__,c))]
    assert i in matches
    return len(matches)

def replay(items,flags):
    with Popen(['./cost_peak','--all','--trace',*flags],text=True,stdin=PIPE,stdout=PIPE) as proc:
        for w,d in items.items():
            print(d+3,w,file=proc.stdin,flush=True)
            val,states,edges,path=proc.stdout.readline().split()
            assert int(val)==d and int(states)>0 and int(edges)>0 and len(path)%2==0
            assert check(w,[path[i:i+2] for i in range(0,len(path),2)])==d
        proc.stdin.close()
        assert proc.wait()==0
    print('ACTIONS',flags,len(items),flush=True)

def main(prefix='rect',ids=(4,5,8,10),samples=1):
    assert __debug__ and set(ids)<=HEADS.keys()
    items={};examples=[];cases=set();total=0
    for k,var,local,low,high in tables(ids):
        path=Path(f'{prefix}{k}.tsv')
        data=path.read_bytes();assert data.endswith(b'\n')
        pairs=set();hits=Counter();costs=Counter();words={}
        for line in data.decode().splitlines():
            rec=read(line,k)
            i,r,p,d,w,us=rec
            assert (i,r) not in pairs
            pairs.add((i,r));hits[verify(rec,var,local,low,high)]+=1
            assert items.setdefault(w,d)==d
            words[w]=d;costs[d]+=1
        examples+=sorted(words,key=lambda w:(words[w],len(w),w),reverse=True)[:samples]
        print('CASE',k,sha256(data).hexdigest(),len(var),len(local),len(low),len(high),
              'rows',len(pairs),'words',len(words),'matches',dict(hits),'costs',dict(costs),flush=True)
        cases.add(k);total+=len(pairs)
    assert cases==set(ids) and total
    replay(items,[]);replay(items,['--forward'])
    for w in examples:
        _,wins=search(w,items[w]+2)
        assert not wins
        del _
    print('RECT_CHECK_OK',total,len(items),len(examples))
if __name__=='__main__':
    main(*( [sys.argv[1],list(map(int,sys.argv[3:])),int(sys.argv[2])] if len(sys.argv)>1 else [] ))
