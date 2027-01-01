"""检查一个读头路径在每个顶点的完整优先级约束，可返回整数赋值。"""
from forward import P,edges,closure
from pathlib import Path

def constraints(n,path,above):
    if not 1 <= n <= len(P): raise ValueError('未知模式')
    x,y,rows=P[n-1]
    above=set(above)
    if not above <= closure(rows): raise ValueError('比较超出模式')
    t='55'+''.join(a+b for a,b in zip(x,y+'5'))
    p=[0]*3
    contacts=[set() for _ in edges]
    query={}
    for c in path:
        if p[1:]==[len(t)-1]*2: raise ValueError('终止后的移动')
        turn=[ab[i%2] for ab,i in zip(edges,p)]
        winners=[v for v in range(3) if turn.count(v)==2]
        if not winners: raise ValueError('轮转成环')
        vertex,=winners
        i,j=[e for e,a in enumerate(turn) if a==vertex]
        if c not in '123456' or int(c) & ~((1 << i) | (1 << j)):
            raise ValueError('空移动或非接触读头')
        contacts[i].add(p[j]); contacts[j].add(p[i])
        for k,l in [(i,j),(j,i)]:
            if not (int(c)>>k&1):continue
            a=p[k]
            if a>=len(t)-1 or (t[a]!='5' and max(t[b] for b in contacts[k])<t[a]):
                raise ValueError('越界或带级不足')
            if t[a]!='5' and max(t[b] for b in contacts[k])==t[a]:
                query[k,a]={(l,b) for b in contacts[k] if t[b]==t[a]}
            p[k]+=1; contacts[k].clear()
    if p[1:]!=[len(t)-1]*2: raise ValueError('未到首次终止')
    strict={(k,a) : {(k,r) for r,b in above if b==a} for k in range(3) for a in range(len(t))}
    return strict,query

def assign(strict,query):
    left=set(strict)
    done={}
    while left:
        layer={x for x in left if strict[x]<=done.keys()}
        while True:
            remove={x for x in layer if x in query and not query[x] & (done.keys()|layer)}
            if not remove: break
            layer-=remove
        if not layer:return None,frozenset(left)
        rank=min(done.values(),default=1)-1
        for x in layer: done[x]=rank
        left-=layer
    assert all(done[y]>done[x] for x in strict for y in strict[x])
    assert all(any(done[y]>=done[x] for y in U) for x,U in query.items())
    return done,frozenset()

if __name__=='__main__':
    folder=Path(__file__).resolve().parents[1]/'verification'
    n=0
    for s in (folder/'boundary.log').read_text().splitlines():
        if '候选' in s: continue
        if '充分集' in s:
            n+=1; continue
        if not s.startswith('缺 '):continue
        from ast import literal_eval
        missing,path=s[2:].split(' 见证 ')
        R=closure(P[n][2])-set(literal_eval(missing))
        m,blocked=assign(*constraints(n+1,path,R))
        print(n+1,missing,'有赋值' if m else '阻塞',len(blocked))
