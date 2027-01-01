#!/usr/bin/env python3
"""核对 20 个头在双向残余中的最短长度。两次搜索分别固定种子和允许任意来源。"""
from collections import deque
from itertools import product
from pathlib import Path
from argparse import ArgumentParser
from source_lift import read_headers, walk, source, shortest, seed, step, accepts, ensure

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'lean/SourceLengthData.lean'


def floor_pattern(t):
    parts = ['x' * (1 + (t[0] == '0'))]
    parts += ['x' * (1 + (a != b)) for a, b in zip(t, t[1:])]
    parts.append('x' * (1 + (t[-1] == '0')))
    return '3'.join(parts)


def unrestricted(p, z):
    # 分隔符匹配和间隔匹配分开入队，不使用 shortest 的索引或正则表达式。
    # 所有实际因子由无相邻 3、两端非 3 保障。即使放宽此条件，仍得到同一下界。
    todo = deque([(seed, 0)])
    reps = {(seed, 0): '1'}
    while todo:
        s, i = todo.popleft()
        w = reps[s, i]
        if i == len(p.t) and accepts(s, z):
            return w+str(z), len(reps)
        successors = [(1,i), (2,i)]
        if int(p.m[i]) & (1 << s[2]):
            successors.append((3,i))
        if i < len(p.t) and s[2] == int(p.t[i]):
            successors.append((3,i+1))
        for a, j in successors:
            r = step(s, a)
            if r[0] and r[1] and (r,j) not in reps:
                todo.append((r,j))
                reps[r,j] = w + str(a)
    raise ValueError(('无解', p, z))


def rows():
    seen = []
    lifts = []
    print('编号 端点 来源 几何下界 首次长度 队列状态 正向 反向 最短独占词')
    for z, heads in read_headers().items():
        for k, p in heads.items():
            t = p.t
            seen.append(int(k))
            f = floor_pattern(t)
            w = shortest(t, z)
            r, n = unrestricted(p, z)
            ensure(len(r) == len(w) and p.matches(source(r)) and walk(r) % 2 and walk(r[::-1]) % 2,
                   ('全来源最短长度不符', k, r, w))
            ensure(len(w) in (len(f),len(f)+2) and len(w) % 2, ('非预期长度', k, f, w))
            ensure(source(w) == t and {j for j,h in heads.items() if h.matches(t) or
                   (z == 1 and h.matches(t[::-1]))} == {k}, ('非独占',k))
            if len(f) != len(w):
                lifts.append((z,t))
                # 所有取等候选。固定两端后只有内侧 x 可变。
                count = 0
                for choices in product('12', repeat=f.count('x')-2):
                    it = iter(choices)
                    u = '1'+''.join(next(it) if x == 'x' else x for x in f[1:-1])+str(z)
                    ensure(source(u) == t and not walk(u) % 2 and walk(u[::-1]) % 2,
                           ('例外取等词状态异常', k, u))
                    count += 1
                print('  额外两位', k, f, count, '个取等词全部正向被拒，反向接受')
            q = walk(w[::-1])
            v = walk('11', q)
            ensure(walk(w) % 2 and q % 2 and walk('11'+w) % 2 and v % 2 and walk('11',v) == v
                   and walk('11') == walk('1111') == 3174, ('延长环错误', k, w))
            print(k, '1'+str(z), t, len(f), len(w), n, walk(w), q, w)
            yield z,p,w
    ensure(seen == list(range(20)) and lifts == [(2,'101'),(2,'0101'),(2,'1001')],(seen,lifts))


def main():
    par = ArgumentParser()
    par.add_argument('--write',action='store_true',help='写入 Lean 数据表，默认比对')
    args = par.parse_args()
    data = list(rows())
    lens = [len(w) for _,_,w in data]
    for L in range(1,max(lens)+1,2):
        print('长度',L,'必选',sum(a<=L for a in lens),'个头')
    body = ',\n'.join(f'  ⟨{z}, {p.lean()}, [{",".join(w)}]⟩' for z,p,w in data)
    text = '''import SourceLength

/-! 由 scripts/source_threshold.py 生成。序号与原始 20 头一致。 -/
namespace Audit592.SourceLanguage.Residual.Lift

def samples : List Sample := [
''' + body + '''
]

end Audit592.SourceLanguage.Residual.Lift
'''
    if args.write:
        OUT.write_text(text)
    ensure(OUT.read_text() == text,'Lean 见证表不符')
    print('SOURCE_THRESHOLD_OK')


if __name__ == '__main__':
    main()
