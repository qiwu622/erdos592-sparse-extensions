"""导出确定性的分层表和 Lean 证书。每层仅引用后两层，索引 0 表示无引用。"""
import argparse
import hashlib
import json
from check_binary import ROOT, need
from compress_scan import cover
from scan_proof import Scan, START


def compact(x):
    return json.dumps(x, separators=(',', ':'))


def build(n):
    scan = Scan(n)
    forward = scan.layers()
    cert, table = cover(scan, forward)
    layer = [[] for _ in forward]
    for state in cert:
        layer[sum(state[0])].append(state)
    while not layer[-1]:
        layer.pop()
    keys = {}
    for states in layer:
        states.sort(key=lambda x: (x[0], compact(x[1:])))
        keys.update((s, j) for j, s in enumerate(states, 1))
    need(len(layer[0]) == 1 and layer[0][0][0] == START[0], '首层异常')
    def row(s):
        refs = [0, 0]
        for t in cert[s]:
            if t is None:
                continue
            step = sum(t[0]) - sum(s[0])
            need(step in (1, 2) and refs[step - 1] in (0, keys[t]), '同一增量引用不唯一')
            refs[step-1] = keys[t]
        return [*s, *refs]
    rows = [[row(s) for s in states] for states in layer]
    print('模板', n, '正向', sum(map(len,forward)), '逆序', sum(map(len,table.values())),
          '实际引用', len(cert), '层数', len(layer), '最大层', max(map(len, layer)), flush=True)
    return dict(template=n, sufficient=scan.cs, layers=rows)


def lean_code(data, chunk=24):
    n = data['template']
    layers = data['layers']
    cs = f'sufficient{n}' if n != 4 else '[]'
    out = ['import CodeCertificate', 'import BinaryForcing', '',
           '/-! scripts/emit_scan.py 由同编号的 JSON 生成。每个分块交给内核独立归约。 -/',
           'namespace Audit592.Codes.Binary', f'namespace Cert{n}',
           'set_option maxRecDepth 8192', 'set_option maxHeartbeats 4000000', '']
    pairs = {}
    def pending(xs):
        return 'none' if xs is None else 'some '+compact(xs)
    def history(rs):
        edges = ['.AB', '.AC', '.BC']
        return '['+','.join(f'⟨{edges[e]},{i},{compact(u)}⟩' for e,i,u in rs)+']'
    for layer in layers:
        for p,c,h,a,b in layer:
            key = compact([c,h])
            if key in pairs:
                continue
            symbol = 'r'+str(len(pairs))
            pairs[key] = symbol
            out.extend([f'def {symbol} (x y z a b : Nat) : ScanRow :=',
                        '  ⟨⟨⟨x,y,z⟩,⟨'+','.join(map(pending,c))+'⟩,'+history(h)+'⟩,a,b⟩'])
    out.append('')
    def lean_row(row):
        (x,y,z),c,h,a,b = row
        return f'{pairs[compact([c,h])]} {x} {y} {z} {a} {b}'
    def name(j):
        return 'h'+str(j) if j < len(layers) else 'ScanLayer.nil'
    for j in reversed(range(len(layers))):
        rows = layers[j]
        pieces = [rows[i:i+chunk] for i in range(0, len(rows), chunk)] or [[]]
        ids = [str(j)+'_'+str(k) if len(pieces)>1 else str(j) for k in range(len(pieces))]
        for key, piece in zip(ids, pieces):
            out += [f'def l{key} : List ScanRow := [', '  '+',\n  '.join(map(lean_row,piece))+']',
                    f'theorem h{key} : ScanLayer t{n} {cs} l{key} :=',
                    f'  ScanLayer.of_check {name(j+1)} {name(j+2)} (by decide +kernel)', '']
        if len(ids)>1:
            term = 'h'+ids[0]
            for key in ids[1:]:
                term = f'(ScanLayer.append {term} h{key})'
            out += [f'def l{j} := '+' ++ '.join('l'+key for key in ids),
                    f'theorem h{j} : ScanLayer t{n} {cs} l{j} := {term}', '']
    out += [f'end Cert{n}', '', f'theorem dead{n} : Dead t{n} {cs} State.start :=',
            f'  (Cert{n}.h0.target (k := 1) (s := (Cert{n}.{lean_row(layers[0][0])}).state) rfl).weaken (by decide +kernel)',
            '', 'end Audit592.Codes.Binary',f'#print axioms Audit592.Codes.Binary.dead{n}', '']
    return '\n'.join(out)


def emit(n, check):
    data = build(n)
    for filename, body in [(f'experiments/scan{n}.json', compact(data)+'\n'),
                           (f'lean/ScanCert{n}.lean', lean_code(data))]:
        f = ROOT / filename
        if check:
            need(f.read_text() == body,filename+' 与生成器不一致')
        else:
            f.write_text(body)
        print(hashlib.sha256(body.encode()).hexdigest(), filename, flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--check', action='store_true')
    p.add_argument('templates', nargs='*', type=int)
    args = p.parse_args()
    for n in args.templates or (1,2,3,4):
        emit(n, args.check)
    print('SCAN_GENERATOR_OK')
