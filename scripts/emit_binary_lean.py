"""从独立 JSON 证书生成小型 Lean 反射证明。仅作转写，所有值由内核归约复验。"""
from pathlib import Path
import argparse
import json
from check_binary import ACTORS, ROOT, OMIT, record, witness


def shape(t):
    bands = t['bands']
    pos = iter(t['preorder'])
    def parse(l, r):
        if l == r:
            return '.leaf'
        i = next(pos)
        if not l <= i < r:
            raise ValueError('先序非法')
        return f'(.fork {bands[i]} {parse(l, i)} {parse(i+1, r)})'
    return parse(0,len(bands))


def comparisons(s):
    return str(sorted(map(tuple,s))).replace(' ', '')


def generate(limit=None):
    rows = json.loads((ROOT/'experiments/binary.json').read_text())
    lines = ['import CodePatterns', '', '/-! 由 scripts/emit_binary_lean.py 从 experiments/binary.json 生成。 -/',
             'namespace Audit592.Codes.Binary', 'open Actor', '', 'set_option maxRecDepth 4096',
             'set_option maxHeartbeats 2000000','']
    total = 0
    for row in rows:
        n = row['pattern']
        levels, full = record(n)
        lines.extend([f'def t{n} : Template := ⟨{len(levels)//2}, {levels[2:-2]}, {comparisons(full)}⟩',
                      f'def core{n} : List Comparison := {comparisons(full-OMIT[n-1])}',
                      f'def minima{n} : List (List Comparison) := [',
                      '  '+',\n  '.join(map(comparisons,row['minima']))+']',''])
        names = []
        for j, case in enumerate(row['cases'],1):
            key = f'{n}_{j}'
            names.append(key)
            retained = witness(n,case)
            trees = [shape(case['trees'][v]) for v in ACTORS]
            word = '[' + ','.join(case['turns']) + ']'
            lines.extend([f'def p{key} : Plan := ⟨', *['  '+t+',' for t in trees], '  '+word+'⟩',
                          f'def r{key} : List Comparison := {comparisons(retained)}',
                          f'theorem v{key} : p{key}.verify t{n} r{key} = true := by decide +kernel',
                          f'theorem exact{key} (lo : Nat) : Exact t{n} r{key} lo := Plan.realize v{key} lo',''])
            total += 1
            if limit == total:
                break
        lines.extend([f'def maxima{n} : List (List Comparison) := [' + ','.join('r'+k for k in names)+']',
                      f'theorem attain{n} (lo : Nat) : ∀ x ∈ maxima{n}, Exact t{n} x lo := by'])
        if names:
            lines.extend([f'  simp only [maxima{n}, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const]',
                          '  exact ⟨' + ', '.join('exact'+k+' lo' for k in names)+', trivial⟩',''])
        else:
            lines.extend([f'  simp [maxima{n}]',''])
        if limit == total:
            break
    lines.extend(['end Audit592.Codes.Binary', *[f'#print axioms Audit592.Codes.Binary.attain{m}' for m in range(1,n+1)],''])
    return '\n'.join(lines)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--limit',type=int)
    parser.add_argument('--check',action='store_true')
    args = parser.parse_args()
    output = ROOT/'lean/BinaryWitnesses.lean'
    data = generate(args.limit)
    if args.check:
        if output.read_text()!=data:
            raise SystemExit('Lean 证书与生成器不一致')
        print('LEAN_WITNESSES_CURRENT')
    else:
        output.write_text(data)
