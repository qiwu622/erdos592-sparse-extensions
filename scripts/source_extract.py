#!/usr/bin/env python3
"""只从专属 Colab 的固定构建提取有限窗口及首状态，避免复制大数据。"""
import hashlib
import io
import json
from pathlib import Path
from collections import deque

class Reader:
    def __init__(self, name):
        data = Path('datos', name).read_bytes()
        self.sha = hashlib.sha256(data).hexdigest()
        self.s = io.BytesIO(data)
    def get(self,n):
        a = self.s.read(n)
        if len(a) != n:
            raise ValueError('unexpected EOF')
        return int.from_bytes(a, 'little')
    def u32(self): return self.get(4)
    def nat(self): return self.get(self.u32())
    def skip(self): self.s.seek(self.u32(), 1)
    def end(self):
        if self.s.read(1): raise ValueError('extra data')

def unpack(x, n):
    return [(x >> (32*i)) & (2**32 - 1) for i in range(n)]

def window(name):
    r = Reader(name)
    m = r.u32()
    cols = [unpack(r.nat(), 1<<m) for _ in range(3)]
    r.end()
    return m, cols, r.sha

def rows(cols,q):
    return [col[q>>1] ^ (q&1) for col in cols]

def heads():
    for i in range(20):
        m,cols,sha = window(f'U-c{i}.ventana')
        r = Reader(f'L{i}.cab')
        n = r.u32()
        start = unpack(r.nat(), n)
        r.skip(); r.end()
        yield dict(case=i, m=m, cols=cols, start=start, sha=[sha, r.sha])

def final():
    r = Reader('U-fin.serie')
    r.u32()
    k = r.u32()
    for _ in range(7): r.skip()
    for _ in range(6):
        r.u32()
        for __ in range(r.u32()): r.u32(); r.skip(); r.skip()
    abc = [unpack(r.nat(), k) for _ in range(3)]
    r.end()
    return abc, r.sha

def reachable(start, step):
    todo = deque(start)
    seen = {}
    while todo:
        q = todo.popleft()
        if q not in seen:
            seen[q] = step(q)
            todo.extend(seen[q])
    return seen

def main():
    m, cols, sha = window('U.ventana')
    (a,b,c), shaf = final()
    print('window', m, 'k', len(a), 'resto', [q^1 for q in a])
    print('domain', b)
    print('c',c)
    groups = list(heads())
    print('starts', [x['start'] for x in groups])
    print('reach', [len(reachable(g['start'],lambda q: rows(g['cols'],q))) for g in groups])
    data = dict(heads=groups, window=m, final=[a,b,c], sha=[sha,shaf])
    start = a[50]^1
    try:
        table = reachable([start],lambda q: rows(cols,q))
    except IndexError:
        print('residual language not in window')
    else:
        print('residual reachable',len(table),'positive',sum(q%2 for q in table))
        data['table'] = table
    print('@@@DATA')
    print(json.dumps(data, separators=(',',':')))
    print('@@@END')

if __name__ == '__main__': main()
