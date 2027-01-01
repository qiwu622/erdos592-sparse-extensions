"""独立核对三带动作。--solve 仅在专属 Colab 使用。"""
from itertools import groupby
from pathlib import Path
import sys

pairs = ((0,1),(0,2),(1,2))

def check(w, actions):
    assert set(w) <= set("123") and len(w)%2 == 1
    assert all(len(a)==2 and a[0] in 'ABC' and a[1] in '123' for a in actions)
    assert all(a[0]!=b[0] for a,b in zip(actions,actions[1:]))
    moves = [(ord(a)-65,int(h)) for a,h in actions]
    for pair in pairs:
        runs = [(a,max(h for _,h in g)) for a,g in groupby(
            (m for m in moves if m[0] in pair),key=lambda m:m[0])]
        assert len(runs)==len(w)+4, (pair,len(runs))
        for i,((a,h),goal) in enumerate(zip(runs,'44'+w+'44')):
            assert a==pair[i%2] and (goal=='4' or h==int(goal)),(pair,i,a,h,goal)
    return 3*(len(w)+4)-len(actions)-3

def solve(w):
    # 每条带已开启的游程数与当前游程是否达标。0 表示未开始。
    tape = [0,4,4,*map(int,w),4,4]
    n = len(tape)-1
    def step(s,p,a,h):
        if a not in p:
            return s
        k,done = divmod(s,2)
        if a==p[k%2]:
            if k==n or (k and not done):
                return -1
            k,done = k+1,0
        elif not k:
            return -1
        if h>tape[k]:
            return -1
        return 2*k+int(done or h==tape[k] or tape[k]==4)
    trans = [[[[step(s,p,a,h) for p in pairs] for s in range(2*n+2)]
              for h in range(1,4)] for a in range(3)]
    layers = [{} for _ in range(3*n+1)]
    layers[0][(0,0,0,3)] = 0
    states = edges = 0
    best = -1
    for r,layer in enumerate(layers):
        states += len(layer)
        for (x,y,z,last),d in layer.items():
            if x==y==z==2*n+1:
                best=max(best,d)
            for a in range(3):
                if a==last:
                    continue
                for t in trans[a]:
                    u,v,b=t[x][0],t[y][1],t[z][2]
                    if min(u,v,b)<0:
                        continue
                    j=u//2+v//2+b//2
                    assert r<j<=r+2
                    edges+=1
                    key=(u,v,b,a)
                    if layers[j].get(key,-1)<d+1:
                        layers[j][key]=d+1
        layer.clear()
    assert best>=0
    print(dict(length=len(w),states=states,edges=edges,longest=best,cost=3*n-best-3))
    return best

if __name__=='__main__':
    lines=Path(sys.argv[1]).read_text().splitlines()
    n,x,y=lines[0].split()
    w=''.join(a+b for a,b in zip(x,y))+x[-1]
    assert w[::2]==x and w[1::2]==y and len(w)==int(n)
    actions=lines[4].split()
    cost=check(w,actions)
    print(w,len(actions),cost)
    assert cost==15
    if '--solve' in sys.argv:
        assert solve('12321')==20
        assert solve(w)==len(actions)
