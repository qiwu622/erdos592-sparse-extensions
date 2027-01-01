"""独立前向法复算充分集合；逐条回放最大失败集合。"""
from forward import count,P,closure
from audit import replay,folder
from ast import literal_eval
from itertools import combinations
from math import prod

def test(n,choices,paths):
    R=closure(P[n-1][2])
    minima=list(map(set,choices))
    for M in minima:
        assert M<=R and count(n,M)==0
    # 极小横截集的补集恰好为不包含这些充分集的极大元素
    H={frozenset()}
    for M in minima:
        H={h|{x} for h in H for x in M}
        H={h for h in H if not any(g<h for g in H)}
    for h in sorted(H,key=sorted):
        S=R-h
        good=None
        for path in paths:
            try: replay(n,path,S)
            except AssertionError:continue
            good=path
            break
        print('缺',sorted(h),'见证',good,flush=True)
        assert good
    # 对每个上锥用容斥，交集需包含并集
    success=sum((-1)**(j+1)*2**len(R-set.union(*c))
                for j in range(1,len(minima)+1) for c in combinations(minima,j))
    print(n,'充分集',success,'总数',2**len(R),'最小成功',len(minima),'最大失败',len(H),flush=True)

if __name__=='__main__':
    assert __debug__
    paths=[]
    n=0
    for line in (folder/'core.log').read_text().splitlines():
        if line.startswith('pattern'):
            if n:test(n,choices,paths)
            paths=[];n+=1;choices=[[]]
        elif line.startswith('minimum'):choices=literal_eval(line.split(' ',2)[2])
        elif line.startswith(('cut','essential','delete')) and line[-1].isdigit():
            paths.append(line.split()[-1])
    test(4,choices,paths)
