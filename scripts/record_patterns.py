"""按三个投影的自动机判断两位固定前缀和任意游程的同型三角。"""
import itertools
from collections import deque

def prefixes():
    # a,b 是左路径上的头两位，c,d 是右路径上的头两位
    # x,y 表示相应路径其余标号的非空游程
    for p in ['acdb','acbd','abcd']:
        t,s,v=p[:3],p[3],['','y'] if p[2]=='d' else ['','x']
        for a in v:
            yield t+a+s

def moves(w,i,c):
    if i<len(w) and w[i] in ('abx' if c==0 else 'cdy'):yield i+1
    if i and w[i-1]=='xy'[c]:yield i

def trio(w, w2=None, w3=None):
    words=(w,w2 or w,w3 or w)
    pairs=((0,1),(0,2),(1,2))
    start=(0,0,0)
    end=tuple(map(len,words))
    q=deque([(start,'')]);seen={start}
    while q:
        s,t=q.popleft()
        if s==end:return t
        for c in range(3):
            for u in itertools.product(*(list(moves(words[i],s[i],p.index(c))) if c in p else [s[i]] for i,p in enumerate(pairs))):
                if u not in seen:
                    q.append((u,t+'ABC'[c]))
                    seen.add(u)
    return None

if __name__=='__main__':
    for k in range(1,13):
        no=[];tot=0
        for p in prefixes():
            for a in ['xy','yx']:
                s=p+(a*k)[:k]
                if 'x' not in s or 'y' not in s:continue
                tot+=1
                if trio(s) is None:no.append(s)
        print(k,tot,no)
