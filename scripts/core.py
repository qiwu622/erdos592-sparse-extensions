"""先反向裁剪，再对优先级做灵敏度分析。状态中 0 表示已获无条件支持。"""
from functools import cache
from forward import P,closure,edges

def experiment(n):
    x,y,rows=P[n-1]
    tape=list(map(int,'55'+''.join(a+b for a,b in zip(x,y+'5'))))
    end=len(tape)-1
    root=((0,0,0),0)
    graph={}
    @cache
    def viable(pos,s):
        if pos[1]==pos[2]==end:
            graph[pos,s]=None
            return 1
        wins=[[] for _ in range(3)]
        for k,(a,b) in enumerate(edges):
            wins[(a,b)[pos[k]%2]].append(k)
        for v,ks in enumerate(wins):
            if len(ks)!=2: continue
            i,j=ks
            mask=s
            for k,l in ((i,j),(j,i)):
                if tape[pos[k]]<=tape[pos[l]]: mask|=1<<k
            children=[]
            total=0
            for step in ((i,),(j,),(i,j)):
                if any(pos[k]==end or not mask>>k&1 for k in step): continue
                nxt=tuple(a+(k in step) for k,a in enumerate(pos)),mask-sum(1<<k for k in step)
                w=viable(*nxt)
                if w:
                    children.append((step,nxt))
                    total+=w
            if total: graph[pos,s]=v,i,j,children
            return total
        return 0
    base=viable(*root)
    print('pattern',n,'paths',base,'reachable',viable.cache_info().currsize,'viable',len(graph),flush=True)
    assert base==[288,280,6780032,0][n-1]
    if not base:return
    order=sorted(graph,key=lambda z:sum(z[0]))
    def count(rel):
        above=[0]*len(tape)
        for a,b in rel: above[b]|=1<<a
        dp={root:{((-1,)*3,()):(1,'')}}
        total=0
        witness=''
        states=0
        for node in order:
            pos,s=node
            layer=dp.pop(node,{})
            states+=len(layer)
            for (pend,hist),(weight,path) in layer.items():
                if graph[node] is None:
                    total+=weight
                    if not witness:witness=path
                    continue
                v,i,j,moves=graph[node]
                c=list(pend)
                for k,l in ((i,j),(j,i)):
                    a,b=pos[k],pos[l]
                    if tape[a]<tape[b] or tape[a]==5:c[k]=0
                    elif tape[a]==tape[b]:c[k]&=above[b]
                for step,nxt in moves:
                    h=list(hist); p=c.copy()
                    for k in step:
                        assert c[k]>=0
                        if c[k]:
                            if any(u==v and t!=k and c[k]>>b&1 and m>>pos[k]&1 for u,t,b,m in h): break
                            h.append((v,k,pos[k],c[k]))
                        p[k]=-1
                    else:
                        h=tuple(sorted((u,t,b,m) for u,t,b,m in h if m>>nxt[0][next(e for e,pair in enumerate(edges) if u in pair and e!=t)]))
                        key=tuple(p),h
                        dest=dp.setdefault(nxt,{})
                        old,rep=dest.get(key,(0,''))
                        dest[key]=weight+old,rep or path+str(sum(1<<k for k in step))
        return total,states,witness
    full=closure(rows)
    result=count(full)
    print('full',*result)
    assert result[0]==0 and count(set())[0]==base
    adj={(a,b) for row in rows for a,b in zip(row,row[1:])}
    for a,b in sorted(full):
        c=full-{(a,b)}
        w=count(c)
        restored=w[0] if (a,b) in adj else 0
        print('delete',a,b,'raw',w[0],'transitive',restored,'path',w[2],flush=True)
    for row in rows:
        for i in range(1,len(row)):
            cut=closure([r for r in rows if r!=row]+[row[:i],row[i:]])
            print('cut',row[i-1],row[i],*count(cut),flush=True)
    reduced=full.copy()
    for pair in sorted(full-adj)+sorted(adj):
        if not count(reduced-{pair})[0]: reduced.remove(pair)
    from itertools import combinations
    mandatory={e for e in full if count(full-{e})[0]}
    for k in range(len(reduced)-len(mandatory)+1):
        choices=[sorted(mandatory.union(c)) for c in combinations(sorted(full-mandatory),k) if count(mandatory.union(c))[0]==0]
        print("minimum",len(mandatory)+k,choices,flush=True)
        if choices:break
    print('sufficient',sorted(reduced))
    assert not count(reduced)[0]
    for pair in sorted(reduced):
        w=count(reduced-{pair})
        assert w[0]
        print('essential within subset',*pair,*w)
if __name__=='__main__':
    for n in range(1,5): experiment(n)
