"""从已有路径中恢复二叉间隙树。输出只含合并次序、带和先序，不依赖搜索状态。"""
import json
from check_ranks import ROOT, pattern, relations, physical
from priority_model import constraints, assign
from grouped_preorder import certify


def make(n,missing,candidates):
    band, full = pattern(n)
    rel = full - missing
    for e in candidates:
        if not relations(e['missing']) <= missing:
            continue
        path = e['path']
        rank, _ = assign(*constraints(n,path,rel))
        if rank is None:
            continue
        ranks = [[rank[k,i] for i in range(len(band))] for k in range(3)]
        actions = physical(n,rel,path,ranks)
        shapes = certify(n,rel,actions,binary=True)
        if shapes is None:
            continue
        print(n, sorted(missing),len(actions),path)
        return dict(missing=sorted(missing), turns=''.join(v for v,_ in actions),
                    trees={v:dict(bands=''.join(str(b) for t,(b,_) in actions if t==v)[1:-1],
                                  preorder=[i for (i,) in s])
                           for v,s in zip('ABC',shapes,strict=True)})
    raise RuntimeError((n,missing,'无可用路径'))


def main():
    folder = ROOT / 'experiments'
    old = json.loads((folder/'closed.json').read_text())
    new = json.loads((folder/'refined.json').read_text())
    data=[]
    for n,(prev,row) in enumerate(zip(old,new,strict=True),1):
        if not n==prev['pattern']==row['pattern']:
            raise ValueError('模式顺序错误')
        cases=[make(n,relations(m),prev['examples']) for m in row['missing']]
        data.append(dict(pattern=n,minima=row['minima'],cases=cases))
    (folder/"binary.json").write_text(json.dumps(data,indent=1)+"\n")


if __name__=='__main__':
    main()
