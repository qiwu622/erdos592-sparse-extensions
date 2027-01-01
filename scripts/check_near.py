"""专属 Colab 上用全高度两方向核对代价 15 的邻居，并复验每个见证。"""
from cost_near import *
from pathlib import Path
from hashlib import sha256
from collections import Counter

f=Path('near.tsv')
print('sha256',sha256(f.read_bytes()).hexdigest())
rows=[(int(i),int(d),v) for i,d,v in map(str.split,f.read_text().splitlines())]
w=read_word('joa-ejemplo15.txt')
assert len(rows)==len({s for _,_,s in rows})==977
assert {s for _,_,s in rows}=={s for s in neighbors(w) if head(s)}
assert all(head(s)==i for i,_,s in rows)
a=[s for i,d,s in rows if d==15]
print('claimed',Counter((head(s),len(s)) for s in a))
for flags in [('--all','--trace'),('--all','--forward','--trace')]:
    solver=Oracle(*flags)
    for v in a:assert solver.solve(v)==15
    solver.close()
    print('verified',flags,len(a),flush=True)
