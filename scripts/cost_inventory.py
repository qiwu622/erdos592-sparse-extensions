#!/usr/bin/env python3
"""独立解析所有 .ped 的小端字，输出逐头和逐批的时刻表长度统计。"""
from collections import Counter
from pathlib import Path
from hashlib import sha256
from struct import iter_unpack
import json, re, sys


def read(data):
    seq = (x for x, in iter_unpack('<I',data))
    offset, count = next(seq),next(seq)
    assert count > 0
    def fields():
        return [next(seq) for _ in range(next(seq))]
    for i in range(count):
        opts, mirrors = fields(),fields()
        length = next(seq)
        orders = [tuple(next(seq) for _ in range(4)) for _ in range(length)]
        indices = [next(seq) for _ in range(3)]
        assert all(x in (0,1) and y in (0,1) for _,_,x,y in orders)
        assert length >= 2 and len(opts)>0
        yield offset+3*i, opts, mirrors, orders, indices
    assert next(seq,None) is None


def inventory(directory):
    names=sorted(directory.glob('*.ped'))
    result={}
    for file in names:
        head,page,chunk = re.fullmatch(r'(U|P[0-9]+)-([0-9]+)-([0-9]+)\.ped',file.name).groups()
        buf=file.read_bytes()
        costs=Counter()
        reversed_rows=0
        for offset,opts,mirrors,orders,indices in read(buf):
            costs[len(orders)-2]+=1
            reversed_rows+=bool(mirrors)
        result.setdefault(head,{}).setdefault(int(page),{})[int(chunk)]={
            'histogram':dict(sorted(costs.items())), 'mirrored':reversed_rows, 'sha256':sha256(buf).hexdigest()}
    assert set(result)=={'U'}|{f'P{i}' for i in range(20)}
    total=0
    for head in ['U']+[f'P{i}' for i in range(20)]:
        hist=Counter()
        flipped=chunks=0
        for page,parts in sorted(result[head].items()):
            assert sorted(parts)==list(range(len(parts)))
            for part in parts.values():
                hist.update(part['histogram'])
                flipped+=part['mirrored']
                chunks+=1
        total+=hist.total()
        print(head,len(result[head]),chunks,hist.total(),flipped,max(hist),hist[max(hist)],dict(sorted(hist.items())))
    print('INVENTORY',len(names),total)
    return result

if __name__=='__main__':
    summary=inventory(Path(sys.argv[1]))
    report=json.dumps(summary,sort_keys=True,separators=(',',':'))+'\n'
    Path(sys.argv[2]).write_text(report)
    print('SHA256',sha256(report.encode()).hexdigest())
