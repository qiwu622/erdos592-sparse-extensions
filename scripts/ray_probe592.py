"""在专属标准 CPU 上检测能否把某个已达标的游标退两步而保持势不降。"""
from pathlib import Path
from hashlib import sha256
import numpy as np, re
assert __debug__
b=(Path('/content/review592/independent')/'reverse141.bin').read_bytes()
assert sha256(b).hexdigest()=='15e0dd24ebf99fa7d63a55b020f48ef57b720a524b2e46ff6f54e35520e68cfc'
s=Path('lean/Coord141.lean').read_text()
w=''.join(re.findall(r'[123]',s.split(':= [')[1].split(']')[0]))
r=('44'+w+'44')[::-1]
n=292
F=np.zeros((n,n,n),np.uint8)
for p in np.frombuffer(b,np.uint8).reshape(5,-1)[::-1]:
    F*=2
    F+=np.unpackbits(p,bitorder='little').reshape(n,n,n)
assert F[1,1,1]==18 and F[-1,-1,-1]==0 and np.count_nonzero(F)==774500
for d in (2,4,6,8):
    A=[]
    for j in (2,1,0):
        M=np.moveaxis(F,j,0)
        C=(M[2*d+3::2] > M[3:-2*d:2]).sum(axis=(1,2))
        A.append(C)
    S=sum(A)
    eligible=[(int(S[k-d-1]),k,r[k-d:k][::-1],r[k-1]) for k in range(d+1,144) if r[k-d-1]==r[k-1]]
    choices=[x for x in eligible if x[0]==0]
    print('FREE',d,len(choices),choices[:40],flush=True)
    print('BEST',d,sorted(eligible)[:6],flush=True)
    if d==2:print('ONES',[(k,c) for c,k,t,h in eligible if t=='11'])
print('PROBE_DONE')
