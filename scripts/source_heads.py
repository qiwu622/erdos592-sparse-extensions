#!/usr/bin/env python3
"""独立核对每个头每一列的所有可达状态，输出 Lean 内核可读证书。"""
from __future__ import annotations
import argparse
import hashlib
import json
from collections import Counter
from pathlib import Path
from source_cover import ROOT, ensure, read_headers
from source_extract import rows

DATA = ROOT / 'verification/source-extract.log'
DIGEST = 'deeb276823634ab00075b3d2dc93acb90e06851cf603dba4862f812d0e5f1d03'


def read_data(file=DATA):
    data = json.loads(Path(file).read_text().split('@@@DATA')[1].split('@@@END')[0])
    digest = hashlib.sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest()
    ensure(digest == DIGEST, ('提取数据摘要不同',digest))
    return data


def packed(col):
    ensure(all(0 <= q < 1 << 32 for q in col), '超出 32 位')
    return hex(sum(q << (32*i) for i,q in enumerate(col)))


def boolean(b):
    return 'true' if b else 'false'


def inspect(h,z,p,j):
    start = h['start'][j]
    end = int(p.t[j]) if j < len(p.t) else 1
    seen = [(start,int(p.t[j-1])^1 if j else 0,0)]
    illegal = 0
    for q,b,prev in seen:
        accept = prev not in (0,3) and b == end and (j < len(p.t) or prev == z)
        ensure(q & 1 == accept,('终止条件不等价',h['case'],j,q,b,prev))
        for x,dst in enumerate(rows(h['cols'],q),1):
            if (prev == 0 and j == 0 and x != 1) or (x == 3 and
                    (prev in (0,3) or not int(p.m[j]) >> b & 1)):
                ensure(dst == 0,('非法后继未进入死状态',h['case'],j,q,b,prev,x,dst))
                illegal += 1
                continue
            item = (dst,1-b,x)
            if item not in seen:
                seen.append(item)
    return seen, illegal


def emit():
    d = read_data()
    stats = Counter()
    lean = ['import SourceColumns', '', '/-! 由 scripts/source_heads.py 生成，逐列模拟的完整可达状态。 -/',
            'namespace Audit592.SourceLanguage.Heads', 'set_option maxRecDepth 65536',
            'set_option maxHeartbeats 0', 'set_option Elab.async false', '']
    target = ['import SourceHeadData','import SourceHeadBridge']+[f'import ConCaso{i}' for i in range(20)]
    target += ['', '/-! 由 scripts/source_heads.py 生成，只依赖各头的局部结论及核验过的窗口。 -/',
               'namespace Audit592.SourceLanguage.Heads','open Particion592.Nucleo',
               'set_option maxRecDepth 131072','set_option maxHeartbeats 0','set_option Elab.async false','']
    for z,ps in read_headers().items():
        for i,p in ps.items():
            h = d['heads'][int(i)]
            ensure(h['case'] == int(i) and len(h['start']) == len(p.m), ('列数错误',i))
            ensure(len(h['cols']) == 3 and all(len(c)==1<<h['m'] for c in h['cols']),('维数不符',i))
            ensure(rows(h['cols'],0) == [0,0,0],('零状态不是死状态',i))
            graphs = []
            for j in range(len(p.m)):
                seen, bad = inspect(h,z,p,j)
                stats['columns'] += 1
                stats['states'] += len(seen)
                stats[f'size{len(seen)}'] += 1
                stats['edges'] += 3*len(seen)
                stats['sink_edges'] += bad
                graphs.append('['+', '.join(f'⟨{q},{boolean(b)},{prev}⟩' for q,b,prev in seen)+']')
            v = ',\n  '.join(map(packed,h['cols']))
            gs = ',\n  '.join(graphs)
            lean += [f'def win{i} : Packed := ⟨{h["m"]},\n  {v}⟩',
                     f'def graphs{i} : List Graph := [\n  {gs}]',
                     f'theorem check{i} : Checked win{i}.win {z} {p.lean()} {h["start"]} graphs{i} = true :=',
                     '  by decide +kernel','']
            target += [f'theorem head{i} : HeadCover {z} {p.lean()} :=',
                       f'  covered check{i} (A := Caso{i}.universal) (R := Caso{i}.columnas)',
                       f'    (fidedigna (by decide +kernel)) (by decide +kernel) Caso{i}.casoResuelto', '']
        target += [f'theorem all1{z} : ∀ p ∈ heads1{z}, HeadCover {z} p := by',
                   '  intro p hp',f'  simp only [heads1{z},List.mem_cons,List.not_mem_nil,or_false] at hp',
                   '  rcases hp with '+'|'.join('rfl' for _ in ps)]
        target += [f'  · exact head{i}' for i in ps]+['']
    lean += ['#print axioms check16','end Audit592.SourceLanguage.Heads','']
    target += ['#print axioms all11','#print axioms all12','end Audit592.SourceLanguage.Heads','']
    print('heads',len(d['heads']),dict(stats))
    return {'SourceHeadData':'\n'.join(lean), 'SourceHeads':'\n'.join(target)}


def output(mods, write):
    for name,content in mods.items():
        path = ROOT / 'lean' / (name+'.lean')
        if write:
            path.write_text(content)
        else:
            ensure(path.read_text() == content, f'{name} 需要更新')
        print(name,len(content.encode()),hashlib.sha256(content.encode()).hexdigest())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    output(emit(),parser.parse_args().write)
