"""独立复验回跳势。不生成距离表，也不复用生成器的编码、转移和队列。
按数组片核实所有合法边，包括原词的不可达点。只在专属标准 CPU 上运行。
"""
from pathlib import Path
import re, hashlib
import numpy as np
assert __debug__
def digest(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()
source=Path('sources/joa-ejemplo15.txt').read_text().splitlines()
n,x,y=source[0].split()
assert len(x)==len(y)+1 and len(x)+len(y)==int(n)==141
word=''.join(a+b for a,b in zip(x,y))+x[-1]
assert word==''.join(re.findall('[123]',Path('lean/Coord141.lean').read_text().split(':= [')[1].split(']')[0]))
t='44'+word+'44'
allowed=set(map(int,re.findall(r'\d+',Path('lean/RayBack.lean').read_text().split('def sites : List Nat := [')[1].split(']')[0])))
file=Path('../raysearch01/loop.bin')
assert digest(file)=='64c1247075aa2615e9e0b505e53941cada06748d0ee5e6b3e0634899fbdd7c90'
f=np.fromfile(file,dtype=np.uint8)
m=len(t);n=2*(m+1)
assert f.size*8==5*n**3
# 以 (已开启,是否已满) 配对，保留自然的 x,y,z 次序。
a=np.zeros((n,)*3,dtype=np.int16,order='F')
for bit,plane in enumerate(f.reshape(5,-1)):
    a+=np.unpackbits(plane,bitorder='little').reshape(a.shape,order='F').astype(np.int16)<<bit
print('PLANES',digest(file),t[0:8],a.size,np.bincount(a.ravel()).tolist())
assert a[1,1,1]==18 and a[-1,-1,-1]==0 and a.max()==18
sides=[(0,1),(0,2),(1,2)]
def edges(pair,r,h):
    # 从词尾向前，按实际角色找旧游程或新游程，不对编号作固定增量。
    ans=[[],[]]
    for pos in range(m+1):
        for met in [False,True]:
            hits=[]
            for consume in (0,1):
                dest=pos+consume
                if dest==0 or dest>m or (consume and not met):continue
                if pair[(m-dest)%2]!=r:continue
                u=int(t[m-dest])
                if u<h:continue
                after=(met and not consume) or h==u or u==4
                hits.append(consume)
                ans[consume].append((2*pos+met,2*dest+after))
            assert len(hits)<=1
    return ans
checked=[0,0];tight=[0,0];profile=[]
for r in range(3):
    i,j=[k for k,p in enumerate(sides) if r in p]
    data=a.transpose(i,j,3-i-j)
    for h in range(1,4):
        for dx,X in enumerate(edges(sides[i],r,h)):
            for dy,Y in enumerate(edges(sides[j],r,h)):
                if not X or not Y or dx+dy==0:continue
                x,u=map(np.array,zip(*X));y,v=map(np.array,zip(*Y))
                d=dx+dy-1
                z=data[x[:,None],y,:]-data[u[:,None],v,:]
                assert z.max()<=d
                checked[d]+=z.size;tight[d]+=np.count_nonzero(z==d)
                if z.max()==d:profile.append((r,h,dx,dy))
print('NORMAL',checked,tight,len(profile))
assert sum(checked)>1000000 and all(tight)
good=[];bad=[];mutations=[];loops=0;eq=0
for k in range(5,144):
    if t[-k]!=t[2-k]:continue
    failure=None
    for i in range(3):
        w=np.moveaxis(a,i,0)
        for bit in (0,1):
            fst=2*k+bit
            delta=w[fst]-w[fst-4]
            if k in allowed:
                assert delta.max()<=0
                loops+=delta.size;eq+=np.count_nonzero(delta==0)
            if delta.max()>0 and failure is None:
                p,q=map(int,np.unravel_index(delta.argmax(),delta.shape))
                failure=[k,i,bit,p,q,int(w[fst,p,q]),int(w[fst-4,p,q])]
            if k in allowed and delta.min()<0 and not any(i==z[0] for z in mutations):
                p,q=map(int,np.unravel_index(delta.argmin(),delta.shape))
                mutations.append([i,k,bit,p,q,int(w[fst-4,p,q]),int(w[fst,p,q])])
    if failure is None:good.append(k)
    else:bad.append(failure)
print('LOOPS',loops,eq,len(good),good)
print('REVERSED',mutations)
print('OUTSIDE',len(bad),bad)
assert len(mutations)==3 and set(good)==allowed and len(allowed)==46 and len(bad)==18
print('ALL_PLANES_OK',sum(checked)+loops)
