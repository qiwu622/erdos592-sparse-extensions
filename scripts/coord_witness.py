"""从各层最小预算倒推一条短词见证，另用正向投影复核。"""
from coord_bound import search, PAIRS
from coordination import check

def witness(w,b):
    layers,wins=search(w,b)
    assert wins
    n=len(w)+4
    s=(2*n+1,)*3+(wins[0][0],)
    d=wins[0][1]
    result=[]
    t='44'+w[::-1]+'44'
    def move(x,p,a,h):
        if a not in p:return x
        k,m=divmod(x,2)
        if a==p[k%2]:
            if k==n or k and not m:return -1
            k,m=k+1,0
        if not k:return -1
        u=int(t[k-1])
        if h>u:return -1
        return k*2+int(m or u in (h,4))
    l=3*n
    while l:
        a=s[-1]
        q,r,g,h=next((q,r,g,h) for q in [l-1,l-2] if q>=0 for r,g in layers[q].items()
            if r[-1]!=a and g+l-q-1==d for h in range(1,4)
            if tuple(move(x,p,a,h) for x,p in zip(r,PAIRS))==s[:3])
        result.append((a,h))
        l,s,d=q,r,g
    assert check(w,[chr(65+a)+str(h) for a,h in result])==wins[0][1]-3
    return result
if __name__=='__main__': print(witness('12321',7))
