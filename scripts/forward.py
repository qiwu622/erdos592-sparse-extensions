"""按三个读头位置之和分层。只存每次接触后仍可能严格压过所有接触点的下标集合。"""
from collections import Counter
from itertools import product
P = [
("111232111","21111112",[[6,2,4],[14,18,16],[9,7,5],[11,13,15]]),
("11233211","2212122",[[9,5,3],[9,13,15]]),
("113133211233311","12222233212121",[[10,6,12,26,24,22],[17,15]]),
("11421","1323",[])]
edges = [(0,1),(0,2),(1,2)]
def count(n,rels):
    x,y,_=P[n-1]
    tape=[5,5]+[int(c) for pair in zip(x,y+'5') for c in pair]
    end=len(tape)-1
    higher=[0]*len(tape)
    for a,b in rels:
        assert tape[a]==tape[b]==n
        higher[b]|=1<<a
    layers=[Counter() for _ in range(3*end+1)]
    # -1 未获支持，0 已无严格上界，正数表示可用严格上界
    layers[0][((0,0,0),(-1,)*3,())]=1
    total=0
    for layer in layers:
        for (pos,pend,history),weight in layer.items():
            wins=[[] for _ in range(3)]
            for k,(a,b) in enumerate(edges):
                wins[(a,b)[pos[k]%2]].append(k)
            if max(map(len,wins))<2: continue
            vertex=next(i for i,v in enumerate(wins) if len(v)==2)
            if vertex==2 and pos[1]==pos[2]==end:
                total+=weight
                continue
            i,j=wins[vertex]
            cur=list(pend)
            for k,l in ((i,j),(j,i)):
                a,b=pos[k],pos[l]
                if tape[a]<tape[b] or tape[a]==5: cur[k]=0
                elif tape[a]==tape[b]: cur[k]&=higher[b]
            for step in ((i,),(j,),(i,j)):
                if any(pos[k]>=end or cur[k]<0 for k in step): continue
                p=list(pos); c=cur.copy(); h=list(history)
                for k in step:
                    if c[k]:
                        if any(v==vertex and t!=k and c[k]>>q&1 and mask>>p[k]&1
                               for v,t,q,mask in h): break
                        h.append((vertex,k,p[k],c[k]))
                    p[k]+=1; c[k]=-1
                else:
                    layers[sum(p)][tuple(p),tuple(c),tuple(sorted(h))]+=weight
        layer.clear()
    return total

def closure(rows):
    return {(a,b) for row in rows for i,a in enumerate(row) for b in row[i+1:]}
if __name__=='__main__':
    for n,(_,_,rows) in enumerate(P,1):
        full=closure(rows)
        base=count(n,set()); result=count(n,full)
        print(n,base,result,flush=True)
        assert base==[288,280,6780032,0][n-1] and result==0
        for row in rows:
            for i in range(1,len(row)):
                test=closure([r for r in rows if r!=row]+[row[:i],row[i:]])
                left=count(n,test)
                print('split',row[i-1],row[i],left,flush=True)
                if n==3 and row[i]==15: assert left==2532
