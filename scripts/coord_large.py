"""仅在专属 Colab 生成。每行按十进制存一个打包自然数。"""
from coord_bound import read_word
from coord_closure import table
from pathlib import Path
from hashlib import sha256

w=read_word('joa-ejemplo15.txt')
assert len(w)==141
out=Path('rows141.txt')
with out.open('w') as f:
    for j,(x,y,z,i,d,r) in enumerate(table(w,17)):
        assert max(x,y,z)<512 and i<4 and d<32
        print(x+(y<<9)+(z<<18)+(i<<27)+(d<<29)+(r<<34),file=f)
print('rows',j+1,'bytes',out.stat().st_size,'sha256',sha256(out.read_bytes()).hexdigest(),flush=True)
