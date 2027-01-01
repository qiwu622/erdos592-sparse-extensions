#!/usr/bin/env python3
"""在固定构建中恢复列起点和可达的主机转移，比较小窗口的覆盖范围。"""
from source_extract import Reader, unpack, window, rows, final, reachable
from functools import lru_cache
from collections import Counter
from pathlib import Path
import json

def read_natfile(name):
    r = Reader(name)
    x = r.nat()
    r.end()
    return x

def read_inputs():
    r = Reader('U.cab')
    assert r.u32() == 1 and r.nat() == 1
    cols = r.nat()
    r.end()
    ranges = unpack(read_natfile('U.rangos'), 100)
    bounds = list(zip(ranges[::2],ranges[1::2]))
    n = sum(v for _,v in bounds)
    assert n == 1968 and all(bounds[j][0] == sum(v for _,v in bounds[:j]) for j in range(50)), bounds
    roots = unpack(cols, n)
    assert max(roots)<1<<26 and cols>>32*n == 0
    paths = unpack(read_natfile('caminosD.bin'), n)
    return bounds,roots,paths

def jump_master():
    with Path('datos/U.mundo').open('rb') as f:
        def u32(): return int.from_bytes(f.read(4),'little')
        m,w,k = u32(),u32(),u32()
        assert (m,w,k)==(17,28,51)
        banks = [f.read(u32()) for i in range(k)]
        assert not f.read(1)
    @lru_cache(None)
    def master(q):
        b,i = divmod(q>>1,1<<m)
        dat = banks[b]
        byte,bit = divmod(i,8)
        n = 1<<(m-3)
        z = sum(((dat[j]>>bit)&1)<<p for p,j in enumerate(range(byte,min(len(dat),byte+3*w*n),n)))
        return tuple(((z>>(j*w))&((1<<w)-1))^(q&1) for j in range(3))
    return master

def main():
    bounds,roots,paths = read_inputs()
    print('bounds',bounds)
    print('roots',len(roots),len(set(roots)),min(roots),max(roots),'paths',min(paths),max(paths))
    m,v,sha = window('U.ventana')
    (a,b,c),shaf = final()
    direct = b[:50] + [a[50]^1]
    jump = jump_master()
    assert all(jump(2*i)==tuple(rows(v,2*i)) for i in range(1<<m))
    table = reachable(roots+direct,jump)
    print('reachable',len(table),'max',max(table),'banks',Counter(q>>18 for q in table))
    print('domains',len(reachable(direct,jump)),'profiles',len(reachable(roots,jump)))
    sizes = [len(reachable(roots[i:i+j]+[q^1],jump)) for (i,j),q in zip(bounds,direct)]
    print('local state counts',sizes)
    info = dict(bounds=bounds,roots=roots,direct=direct,table=table,sha=[sha,shaf])
    Path('direct.json').write_text(json.dumps(info,separators=(',',':'))+'\n')
    print('DIRECT_OK',Path('direct.json').stat().st_size)

if __name__=='__main__': main()
