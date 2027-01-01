"""只删除一项的四个三点反例。枚举的其他值可在三顶点以外。"""
from itertools import combinations
from check_record_gap import direct,scan,last

cases={
    'separation':([2,1,1,1,0],[0,1,2],[0,0,0],[0,2,2]),
    'stop':([3,3,1,3,3,2,3,3,3,0],[0,2,3],[0,1,4],[0,2,6]),
    'update':([3,1,1,1,2,2,2,2,0],[0,2,3],[0,1,4],[0,2,2]),
    'gap':([3,3,2,2,2,2,1,1,1,1,1,0],[0,1,2],[0,1,5],[0,3,2])
}
def check():
    for mode,(e,v,f,g) in cases.items():
        assert sorted(set(v))==v and sorted(f)==f
        assert set(e)==set(range(max(e)+1))
        p=[i+j for i,j in zip(f,g)]
        t=[i+e.index(x) for i,x in zip(p,v)]
        fail=[];witness=[]
        for x,y in combinations(range(3),2):
            record=direct(e,v[x])
            assert record==scan(e,v[x])
            if not(p[x]<f[y] and t[y]<t[x] and f[y]<last(e,v[x],t[y])<p[y]):
                fail.append((x,y))
            assert mode=='separation' or p[x]<f[y]
            assert mode=='stop' or t[y]<t[x]
            k=next(k for k in range(f[y]+1,p[y]) if (mode=='update' or k in record)
                   and (mode=='gap' or all(j<=k or j>t[y] for j in record)))
            witness.append(k)
        assert fail
        print(mode,'枚举',e,'顶点',v,'f',f,'g',g,'截止',t,'见证',witness,'原规则排除',fail)
    print('MUTATION_OK',len(cases))
if __name__=='__main__':
    if not __debug__:raise SystemExit('须开启断言')
    check()
