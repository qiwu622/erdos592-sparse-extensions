#!/usr/bin/env python3
"""只生成证书提示。正式核验使用 U.ventana 的完整数据和上游的窗口忠实性证明。"""
from __future__ import annotations
import argparse
from collections import Counter
from source_cover import DIRECT, ensure
from source_heads import read_data, boolean, output


def generate(data):
    table = {int(k):v for k,v in data['table'].items()}
    ensure(table[0] == [0,0,0], '零号不是死状态')
    start = (data['final'][0][50]^1,0,0,0,tuple(DIRECT.values()),0)
    states, idx = [start], {start:0}
    accept, counts = Counter(), Counter()
    edges, tags, derivs = [], {}, {}
    reps = ['']
    for i,s in enumerate(states):
        q,b,fr,pr,l,xy = s
        ensure(q and len(table[q]) == 3, ('窗口错误',q))
        tags.setdefault(s[1:],len(tags))
        derivs.setdefault(l,len(derivs))
        src = ''.join(str(k%2) for k,a in enumerate(reps[i]) if a == '3')
        empty = any(p.nullable() for p in l)
        ensure(empty == any(p.matches(src) for p in DIRECT.values()), ('来源导数错误',i,src))
        if q%2:
            ensure(b and xy == 3 and ((fr,pr) in ((1,1),(2,1)) or
                                      ((fr,pr) == (1,2) and not empty)), ('未覆盖',i,reps[i]))
            accept[str(fr)+str(pr)] += 1
        row = []
        for x,j in enumerate(table[q],1):
            if not j:
                row.append(0)
                counts['dead'] += 1
                continue
            counts['live'] += 1
            ensure(not (x == 3 and pr in (0,3)), ('非法后继',i,x))
            m = tuple(t for p in l for t in p.derive(str(b))) if x == 3 else l
            ns = (j,1-b,fr or x,x,m,xy | ((1<<b) if x==3 else 0))
            if ns not in idx:
                idx[ns] = len(states)
                states.append(ns)
                reps.append(reps[i]+str(x))
            row.append(idx[ns])
        edges.append(row)
    ensure(set(table) == {s[0] for s in states}|{0},'窗口的可达状态不匹配')
    print('start',start[0],'DFA',len(table),'nodes',len(states),'tags',len(tags),
          'derivatives',len(derivs),'max_list',max(map(len,derivs)),'max_rep',max(map(len,reps)))
    print('accept',dict(accept),'transitions',dict(counts))
    lines = ['import SourceResidualCheck', '', '/-! scripts/source_residual.py 生成。窗口表不在提示中。 -/',
             'namespace Audit592.SourceLanguage.Residual', 'set_option maxRecDepth 65536',
             'set_option maxHeartbeats 0', 'set_option Elab.async false', '']
    for l,j in derivs.items():
        lines.append(f'private def ps{j} : List Pattern := ['+', '.join(p.lean() for p in l)+']')
    for (b,fr,pr,l,xy),j in tags.items():
        lines.append(f'private def tag{j} : Tag := ⟨{boolean(b)},{fr},{pr},'+
                     f'{boolean(xy&1)},{boolean(xy&2)},ps{derivs[l]}⟩')
    lines += ['', 'def nodes : Array Node := #[']
    lines.append(',\n'.join(f'  ⟨{s[0]},tag{tags[s[1:]]},{a},{b},{c}⟩'
                           for s,(a,b,c) in zip(states,edges,strict=True))+']')
    lines += ['', 'end Audit592.SourceLanguage.Residual','']
    return {'SourceResidualData':'\n'.join(lines)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    output(generate(read_data()),parser.parse_args().write)
