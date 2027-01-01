#!/usr/bin/env python3
"""独立核查轮廓证书。从 U.mundo 的第一个库直接按位取值，不读搜索器导出的转移。
在 Colab 运行 python3 check_profiles.py ../build/datos refine-trim.json .
"""
from pathlib import Path
from functools import cache
import sys, re, json, hashlib
from collections import Counter

def check(b,why):
    if not b: raise ValueError(why)

def u32(f):
    a=f.read(4)
    check(len(a)==4,'short')
    return int.from_bytes(a,'little')

def blob(f):
    n=u32(f)
    a=f.read(n)
    check(len(a)==n,'size')
    return a

def fields(b,n):
    check(len(b)<=4*n,'extra')
    return [int.from_bytes(b[i:i+4],'little') for i in range(0,4*n,4)]

def master(path):
    with (path/'U.mundo').open('rb') as f:
        check([u32(f) for _ in range(3)]==[17,28,51],'bank')
        b=blob(f)
    @cache
    def jump(q,x):
        check(0<=q<65536 and 1<=x<=3,'window')
        val=0
        for k in range(28):
            p=(28*(x-1)+k)*131072+q//2
            if p<len(b)*8: val|=((b[p//8]>>(p%8))&1)<<k
        return val^(q%2)
    with (path/'U.cab').open('rb') as f:
        check(u32(f)==1 and int.from_bytes(blob(f),'little')==1,'head')
        names=fields(blob(f),1968)
        check(not f.read(1),'long head')
    with (path/'U.rangos').open('rb') as f:
        ranges=fields(blob(f),100)
        check(not f.read(1),'long ranges')
    return jump,names,ranges

def get(b,k):return (b>>(16*k))%65536

def read(p,d,rows):
    t=p.read_text()
    n,b=re.search(r'def cert%d : Table := ⟨(\d+), unpack \[(.*?)\]⟩'%d,t,re.S).groups()
    check(int(n)==len(rows)+1,'count')
    blocks=[int(x,16) for x in b.split(',')]
    q,links=re.search(r'from_profiles cert%d (\d+) (0x[0-9a-f]+)'%d,t).groups()
    check(len(blocks)==(int(n)+31)//32,'blocks')
    out=[]
    for i in range(int(n)):
        a,k=divmod(i,32)
        data=blocks[a]
        lo,hi=get(data,k),get(data,k+1)
        check(66<=lo<=hi<=65535,'offset')
        r=data>>(8*lo)
        w=get(r,4)
        check(hi-lo==12+5*w,'stride')
        ss=[get(r,6+j) for j in range(w)]
        nxt=[get(r,j) for j in (1,2,3)]
        orig=[[(r>>(96+16*w+8*(w*h+j)))&255 for j in range(w)] for h in range(3)]
        row=[get(r,0),*nxt,*ss]
        expect=rows[i] if i<len(rows) else [0,-1,-1,-1]
        check(row==[len(rows) if x==-1 else x for x in expect],'roundtrip')
        out.append((row,get(r,5),orig))
    return int(q),int(links,16),out

def validate(jump,names,ranges,d,q,links,out):
    check(out[0][0][0]==q,'left')
    a,l=ranges[2*d:2*d+2]
    for k,t in enumerate(out[0][0][4:]):
        j=get(links,k)
        check(a<=j<a+l and names[j]==t,'start')
    seen={0}
    queue=[0]
    counts=Counter()
    for i in queue:
        row,blank,src=out[i]
        q=row[0]
        ss=row[4:]
        check(q%2==0 or (blank<len(ss) and ss[blank]%2==1),'nil')
        check(len(set(ss))==len(ss),'duplicates')
        for x,j in enumerate(row[1:4],1):
            check(0<=j<len(out),'target')
            t=out[j][0]
            check(t[0]==jump(q,x),'jump')
            if j not in seen:queue.append(j);seen.add(j)
            counts['live' if t[0] else 'dead']+=1
            for k,s in enumerate(t[4:]):
                check(k<len(src[x-1]) and src[x-1][k]<len(ss),'origin')
                check(jump(ss[src[x-1][k]],x)==s,'transition')
                counts['matches']+=1
    check(len(seen-{len(out)-1})==len(out)-1,'unreachable')
    if len(out)-1 in seen:counts['dead']-=3
    return counts

def main(path,cert,gen):
    jump,names,ranges=master(path)
    domains=json.loads(cert.read_text())
    expected=set(range(41))-{3,8}
    check(set(map(int,domains))==expected,'catalog')
    totals=Counter()
    rejects=Counter()
    single=[]
    interior=[]
    for d in sorted(expected):
        rows=domains[str(d)]
        q,links,out=read(gen/f'CompactCase{d}.lean',d,rows)
        def test(a=q,b=links):return validate(jump,names,ranges,d,a,b,out)
        original=test()
        totals.update(original)
        def reject(name,fn):
            try: fn()
            except ValueError as e:
                check(str(e)==name,(str(e),name))
                rejects[name]+=1
                return
            raise ValueError(('accepted',name,d))
        reject('left',lambda:test(q^1))
        reject('start',lambda:test(q,links|65535))
        r=out[0][0]
        old=r[1]
        r[1]=len(out)
        reject('target',test)
        r[1]=0 if jump(q,1)!=q else len(out)-1
        reject('jump',test)
        r[1]=old
        x=next(x for x,j in enumerate(r[1:4]) if len(out[j][0])>4)
        src=out[0][2][x]
        old=src[0];src[0]=255
        reject('origin',test)
        src[0]=old
        for i,(row,blank,orig) in enumerate(out):
            if row[0]%2:
                out[i]=(row,65535,orig)
                reject('nil',test)
                out[i]=(row,blank,orig)
                break
        # 合法下标但转移错误，优先破坏内部行。宽度为一的表无可替换下标。
        def mutation():
            for i in [*range(1,len(out)),0]:
                row,_,orig=out[i]
                if len(row)<6:continue
                for x,j in enumerate(row[1:4]):
                    if len(out[j][0])<=4:continue
                    bad=next((k for k,v in enumerate(row[4:]) if jump(v,x+1)!=out[j][0][4]),None)
                    if bad is not None:return i,orig[x],bad
        m=mutation()
        if m is None:
            check(all(len(row)<=5 for row,_,_ in out),'unmutated wide row')
            single.append(d)
        else:
            i,src,bad=m
            if i:interior.append(d)
            old=src[0];src[0]=bad
            reject('transition',test)
            src[0]=old
        check(test()==original,'restore')
    print('SINGLE',single,'INTERIOR',interior)
    check(rejects['transition']+len(single)==len(expected),'mutation count')
    check(all(rejects[k]==39 for k in ['left','start','target','jump','origin','nil']),'negative tests')
    print('EDGES',dict(totals),'REJECTED',dict(rejects),sum(rejects.values()))
    check(totals['live']+totals['dead']==3*sum(map(len,domains.values())),'edge count')
    print('PROFILE_CHECK_OK',len(expected),hashlib.sha256(cert.read_bytes()).hexdigest())

if __name__=='__main__':main(*map(Path,sys.argv[1:]))
