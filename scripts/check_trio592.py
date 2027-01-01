"""小规模独立复核。按输入符号在全部允许的回跳位置传播，不调用 Lean 或证书搜索器。"""
from pathlib import Path
from itertools import product
import re
assert __debug__
base=Path(__file__).resolve().parents[1]/'lean'
def numbers(name,key):
    s=(base/name).read_text().split(key,1)[1].split(':= [',1)[1].split(']',1)[0]
    return list(map(int,re.findall(r'\d+',s)))
w=numbers('Coord141.lean','def word141')
sites=numbers('RayBack.lean','def sites')
assert len(w)==141 and len(set(sites))==len(sites)==46
t=[None,4,4]+w[::-1]+[4,4]
assert len(t)==146
def accepts(text,sites):
    state={0}
    for x in text:
        out=set()
        for a in state:
            i=a+1
            if i>=len(t) or t[i]!=x:continue
            while True:
                if t[i]==x:out.add(i)
                if i not in sites or i<=2:break
                i-=2
        state=out
        if not state:return False
    return len(t)-1 in state
F=[0,1]
for _ in range(17):F.append(F[-2]+F[-1])
seen=set()
for n in range(7):
    count=0
    for code in product((1,2,3),repeat=n):
        if (code and code[0]==2) or (3,2) in zip(code,code[1:]):continue
        r=t[1:11]+[x for a in code for x in (1,a)]+t[11:]
        v=tuple(r[-3:1:-1])
        assert len(v)==141+2*n and all(1<=a<=3 for a in v) and v not in seen
        assert accepts(r,{11,13,15}) and accepts(r,set(sites))
        assert (n==0)==accepts(r,set())
        seen.add(v);count+=1
    assert count==F[2*n+1]
    print('n',n,'长度',141+2*n,'不同词数',count)
print('通过',len(seen),'个词的轨迹与计数复核。未计算最优代价。')
