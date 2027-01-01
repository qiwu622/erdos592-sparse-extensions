"""从原始接触逐步重建见证。独立计算所有最小充分集的下界。"""
from itertools import combinations
from ast import literal_eval
from pathlib import Path
from forward import P
folder=Path(__file__).resolve().parents[1]/'verification'

def replay(n,path,R):
    x,y,_=P[n-1]
    t='55'+''.join(a+b for a,b in zip(x,y+'5'))
    p=[0,0,0]
    pending=[[],[],[]]
    closed=[]
    for d in path:
        assert p[1:]!=[len(t)-1]*2
        turn=[s[i%2] for s,i in zip(['AB','AC','BC'],p)]
        v,=[a for a in 'ABC' if turn.count(a)==2]
        i,j=[e for e in range(3) if turn[e]==v]
        step={'1':[0],'2':[1],'3':[0,1],'4':[2],'5':[0,2],'6':[1,2]}[d]
        assert set(step)<={i,j}
        pending[i].append(p[j])
        pending[j].append(p[i])
        for k in step:
            a=p[k]
            assert a<len(t)-1
            high=max(t[u] for u in pending[k])
            assert high>=t[a] or t[a]=='5'
            if high==t[a]!='5':
                U={u for u in pending[k] if t[u]==high}
                for w,l,b,V in closed:
                    if w==v and l!=k:
                        assert not ({(b,u) for u in U}|{(a,u) for u in V})<=R
                closed.append((v,k,a,U))
            pending[k]=[]
            p[k]+=1
    assert p[1:]==[len(t)-1]*2

def allpairs(rows):
    return {pair for row in rows for pair in combinations(row,2)}

ref=[]; checks=0
for line in (folder/'core.log').read_text().splitlines():
    f=line.split()
    if f[0]=='pattern':
        n=int(f[1]); rows=P[n-1][2]; full=allpairs(rows)
        ref.append(f'{n} {f[3]} 0')
        essential=set()
        if n==4: assert not full and f[3]=='0'
        continue
    if f[0]=='minimum':continue
    if f[0]=='full':
        assert f[1]=='0'
        continue
    if f[0]=='sufficient':
        S=set(literal_eval(line[11:]))
        assert essential<=S<=full
        print(n,'必需',sorted(essential),'候选',sorted(S))
        continue
    if f[0]=='essential':
        R=S-{tuple(map(int,f[3:5]))}
    else:
        a,b=map(int,f[1:3])
        if f[0]=='cut':
            ref.append('split '+' '.join(f[1:4]))
            R=full.copy()
            for row in rows:
                if a in row and b in row:
                    for u in row[:row.index(b)]:
                        for z in row[row.index(b):]: R.remove((u,z))
        else:
            assert f[0]=='delete'
            if f[4]=='0':continue
            essential.add((a,b))
            R=full-{(a,b)}
    replay(n,f[-1],R)
    checks+=1
assert ref==(folder/'forward.log').read_text().splitlines()
print('逐步回放通过',checks,'计数交叉核对',len(ref))
