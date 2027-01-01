"""最高可行动作逆扫，统计用于有限排除证书的状态和支配关系。"""
import argparse
from collections import Counter
from coord_bound import read_word, PAIRS

def peak_scan(w, budget, verbose=True):
    t=[0,4,4,*map(int,w[::-1]),4,4]
    n=len(t)-1
    layers=[{} for _ in range(3*n+1)]
    layers[0][(1,1,1,3)] = 0
    def one(s,p,a):
        k,done=divmod(s,2)
        if a not in p:
            return s, 5
        if a==p[k%2]:
            if k==n or not done:
                return 0, 0
            k,done=k+1,0
        elif k==0:
            return 0, 0
        return 2*k+done, t[k]
    transition=[[[one(s,p,a) for p in PAIRS] for s in range(2*n+2)] for a in range(3)]
    stats=Counter()
    references={}
    for r,layer in enumerate(layers):
        for state,gap in layer.items():
            x,y,z,last=state
            if min(x,y,z)==2*n+1:
                stats['wins']+=1
            targets=[]
            for a,tab in enumerate(transition):
                if a==last:
                    continue
                (u,l),(v,m),(b,k)=tab[x][0],tab[y][1],tab[z][2]
                h=min(l,m,k,3)
                if not h:
                    continue
                u|=int(h==l or l==4)
                v|=int(h==m or m==4)
                b|=int(h==k or k==4)
                level=u//2+v//2+b//2
                assert r<level<=r+2
                d=gap+level-r-1
                if d>budget:
                    continue
                key=(u,v,b,a)
                if layers[level].get(key,budget+1)>d:
                    layers[level][key]=d
                targets.append(key)
                stats[level-r]+=1
            references[state]=targets
            stats['fan'+str(len(targets))]+=1
    stats['total']=len(references)
    stats['max_layer']=max(map(len,layers))
    stats['k3']=len({(x//2,y//2,z//2) for x,y,z,_ in references})
    stats['k4']=len({(x//2,y//2,z//2,a) for x,y,z,a in references})
    if verbose:
        print('length',len(w),'budget',budget,dict(stats),flush=True)
    return layers,references

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('word_file')
    parser.add_argument('budgets', type=int, nargs='+')
    args=parser.parse_args()
    w=read_word(args.word_file)
    for budget in args.budgets:
        peak_scan(w,budget)
