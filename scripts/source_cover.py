#!/usr/bin/env python3
"""按来源对 20 个产品头做全长闭包，并构造短的可审计证书。X=0，Y=1。"""
from __future__ import annotations
import argparse
from collections import deque
from dataclasses import dataclass
import hashlib
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
HEADERS = ROOT / 'experiments/product-headers.txt'
LEAN_TABLES = ROOT / 'lean/SourceTables.lean'


def ensure(cond, cause):
    if not cond:
        raise ValueError(cause)


@dataclass(frozen=True, order=True)
class Pattern:
    t: str
    m: str

    def __post_init__(self):
        ensure(set(self.t) <= set('01') and set(self.m) <= set('0123') and
               len(self.t)+1 == len(self.m), (self.t, self.m))

    def reverse(self):
        return Pattern(self.t[::-1], self.m[::-1])

    def nullable(self):
        return self.t == ''

    def derive(self, b):
        if int(self.m[0]) & (1 << int(b)):
            yield self
        if self.t.startswith(b):
            yield Pattern(self.t[1:], self.m[1:])

    def matches(self, w):
        # 通过独立的正规表达式再核对代表元。
        gaps = ['', '0*', '1*', '[01]*']
        r = gaps[int(self.m[0])] + ''.join(x+gaps[int(k)] for x,k in zip(self.t, self.m[1:]))
        return re.fullmatch(r,w) is not None

    def lean(self):
        xs = ', '.join('('+ ('true' if b == '1' else 'false') + ', '+p+')'
                      for b,p in zip(self.t,self.m[1:]))
        return f'⟨{self.m[0]}, [{xs}]⟩'


DIRECT = {'XX':Pattern('00','030'), 'XY':Pattern('01','102'), 'YX':Pattern('10','201')}
MONO = {'X':Pattern('','1'), 'Y':Pattern('','2')}


def read_headers():
    ensure(hashlib.sha256(HEADERS.read_bytes()).hexdigest() ==
           '78deb5b3ff1bde26bfa9f2dffbd01d158ebb1c1d7be16a85a915de8a3cb7f011','产品头指纹不符')
    headers = {1: {}, 2: {}}
    for i, line in enumerate(HEADERS.read_text().splitlines()):
        tag, l, t, m = line.split()
        ensure(tag == 'caso' and set(t) == {'0','1'},line)
        headers[int(l)][str(i)] = Pattern(t,m)
    ensure([len(x) for x in headers.values()] == [12,8],'头数不符')
    return headers


def index_bfs(g):
    """全量的位置集合按位记录。不合并不同模式或不同前缀。"""
    pos = {name: i for i,name in enumerate(g)}
    seeds = (tuple(1 for _ in g), 0)
    reps = {seeds:''}
    todo = deque([seeds])
    private, labels, hist = {}, {}, {}
    while todo:
        s = cur, seen = todo.popleft()
        word = reps[s]
        hits = {k for k,p in g.items() if cur[pos[k]] >> len(p.t) & 1}
        ensure(hits == {k for k,p in g.items() if p.matches(word)},('正则不符',word))
        if seen == 3:
            ensure(hits, ('来源漏词',word))
            hist[len(hits)] = hist.get(len(hits),0)+1
            groups = {k.rstrip('r') for k in hits}
            if len(groups)==1:
                private.setdefault(next(iter(groups)),word)
            for k in sorted(hits):
                labels.setdefault(k,word)
        for b in '01':
            n = []
            for mask,p in zip(cur,g.values()):
                out = 0
                for i, gap in enumerate(p.m):
                    if mask & (1<<i):
                        if int(gap) & (1<<int(b)):
                            out |= 1<<i
                        if i<len(p.t) and p.t[i] == b:
                            out |= 2<<i
                n.append(out)
            key = tuple(n), seen | (1<<int(b))
            if key not in reps:
                reps[key] = word+b
                todo.append(key)
    print('源字母自动机',len(reps),'双字母状态',sum(hist.values()),'命中数分布',dict(sorted(hist.items())))
    print('各组仅被本组接受的最短双字母词',private)
    ensure(set(private) == {k.rstrip('r') for k in g},'存在冗余组')
    return private


def reduced(g):
    """相同的剩余语言可共享。反向仅保留每个后继所需的一项前驱。"""
    pats = list(dict.fromkeys((*g.values(), *MONO.values())))
    rows = [frozenset(pats)]
    succ = []
    for row in rows:
        ensure(any(p.nullable() for p in row),'空后缀遗漏')
        edges = []
        for b in '01':
            out = frozenset(q for p in row for q in p.derive(b))
            if out not in rows:
                rows.append(out)
            edges.append(rows.index(out))
        succ.append(edges)
    keep = [{min(p for p in row if p.nullable())} for row in rows]
    changed = True
    while changed:
        changed = False
        for i in reversed(range(len(rows))):
            for b,j in zip('01',succ[i]):
                for q in sorted(keep[j]):
                    if not any(q in p.derive(b) for p in keep[i]):
                        keep[i].add(min(p for p in rows[i] if q in p.derive(b)))
                        changed = True
    print('共享剩余模式后',len(rows),'行，保留',sum(map(len,keep)),'/',sum(map(len,rows)),'个模式')
    return keep,succ


def emit_lean(problems):
    out = ['import SourceLanguage', '',
           '/-! 此文件由 scripts/source_cover.py 生成。 -/',
           'namespace Audit592.SourceLanguage', '']
    for l, (h, extra, keep, succ) in problems.items():
        n = '1' + str(l)
        for name, pats in [('heads', h.values()), ('extra', extra.values())]:
            out += [f'def {name}{n} : List Pattern := [',
                    ',\n'.join('  ' + p.lean() for p in pats), ']', '']
        out += [f'def rows{n} : Array Row := #[',
                ',\n'.join('  ⟨[' + ', '.join(p.lean() for p in sorted(row)) +
                           f'], {a}, {b}⟩' for row, (a,b) in zip(keep,succ)), ']', '',
                f'theorem valid{n} : valid (heads{n} ++ extra{n} ++ [plainX, plainY]) rows{n} = true := by',
                '  decide', '',
                f'theorem cover{n} {{w : List Bool}} (x : false ∈ w) (y : true ∈ w) :',
                f'    ∃ p ∈ heads{n} ++ extra{n}, Fits p w := by',
                f'  exact both valid{n} x y', '',
                f'#print axioms cover{n}', '']
    out += ['end Audit592.SourceLanguage', '']
    return '\n'.join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    options = parser.add_mutually_exclusive_group()
    options.add_argument('--write', action='store_true')
    options.add_argument('--check', action='store_true')
    args = parser.parse_args()
    problems = {}
    for l,h in read_headers().items():
        print('端点',1,l)
        extra = {k+'r':p.reverse() for k,p in h.items()} if l==1 else DIRECT
        g = h | extra
        index_bfs(g)
        keep, succ = reduced(g)
        problems[l] = (h, extra, keep, succ)
    data = emit_lean(problems).encode('utf-8')
    if args.write:
        LEAN_TABLES.write_bytes(data)
    if args.check:
        ensure(LEAN_TABLES.read_bytes() == data, 'Lean 表与重生成不符')
    print('Lean 表 SHA-256', hashlib.sha256(data).hexdigest())


if __name__ == '__main__':
    main()
