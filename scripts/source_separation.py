"""保留头标签作确定化，验证全部可达行，并输出 Lean 证书。"""
from source_cover import ROOT, DIRECT, read_headers, ensure
from collections import Counter


def build(z, ps):
    starts = [(p,p) for p in ps]
    if z == 1:
        starts.extend((p,p.reverse()) for p in ps)
    states = {tuple(sorted(set(starts))): 0}
    queue = list(states)
    words = ['']
    rows = []
    hist = Counter()
    for i,s in enumerate(queue):
        word = words[i]
        hits = {p for p,r in s if r.nullable()}
        matches = [(p,r) for p,r in starts if r.matches(word)]
        ensure(hits == {p for p,r in matches} and len(hits) <= 1, (z,word,hits))
        if set(word) == {'0','1'}:
            ensure(hits,word)
            hist[len(matches)] += 1
        edges = []
        for b in '01':
            t = tuple(sorted({(p,q) for p,r in s for q in r.derive(b)}))
            if t not in states:
                states[t] = len(queue)
                queue.append(t)
                words.append(word+b)
            edges.append(states[t])
        xs = ', '.join(f'({p.lean()}, {r.lean()})' for p,r in s)
        rows.append(f'  ⟨[{xs}], {edges[0]}, {edges[1]}⟩')
    print('z',z,'states',len(rows),'items',sum(map(len,queue)),'mixed',dict(hist))
    entry = 'true heads11' if z == 1 else 'false (heads12 ++ extra12)'
    return f'def cells{z} : Array Cell := #[\n'+',\n'.join(rows)+f'''
]

theorem checked{z} : valid (start {entry}) cells{z} = true := by decide +kernel
#print axioms checked{z}
'''


if __name__ == '__main__':
    h = read_headers()
    out = '''import SourceSeparation

/-! 由 scripts/source_separation.py 生成。 -/
namespace Audit592.SourceLanguage.Residual.Lift.Separation
set_option maxRecDepth 32768
set_option maxHeartbeats 0

''' + build(1,list(h[1].values())) + '\n' + build(2,[*h[2].values(),*DIRECT.values()])
    (ROOT/'lean/SourceSepData.lean').write_text(out+'\nend Audit592.SourceLanguage.Residual.Lift.Separation\n')
