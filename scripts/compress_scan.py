"""逆序压缩无终点证书。Lean 检查器独立重算每条边和每次弱化。"""
from collections import defaultdict
from scan_proof import Scan, START, moves, need


def gives(s, r):
    """若 s 是真实状态，则 r 也是。两者必须有相同读头位置。"""
    return (s[0] == r[0]
            and all(x is None or (y is not None and all(k in x for k in y))
                    for x,y in zip(s[1],r[1]))
            and all(u in s[2] for u in r[2]))


def weaken(s):
    p,c,h = s
    # 先忘记所有能安全删除的历史，再逐项减弱尚未闭合的要求。
    for i in range(len(h)):
        yield p,c,h[:i]+h[i+1:]
    for i,x in enumerate(c):
        if x != ():
            yield p,c[:i]+((),)+c[i+1:],h
            if x:
                for j in range(len(x)):
                    yield p,c[:i]+(x[:j]+x[j+1:],)+c[i+1:],h


def cover(scan, layers, reduce=True):
    table = defaultdict(list)
    def available(s):
        return not moves(s[0]) or any(gives(s,r) for r in table.get(s[0],()))
    def valid(s):
        return not scan.done(s) and all(available(r) for r in scan.children(s))
    for layer in reversed(layers):
        for s in layer:
            if available(s):
                continue
            need(valid(s),f'未覆盖后继 {s}')
            if reduce:
                while (r:=next((r for r in weaken(s) if valid(r)),None)) is not None:
                    s = r
            bucket = table[s[0]]
            bucket[:] = [r for r in bucket if not gives(r,s)]
            bucket.append(s)
    need(available(START),'未覆盖初态')
    # 最后从初态重算覆盖边，去除再也不会引用的表项。
    needed={}
    def visit(s):
        if not moves(s[0]):
            return
        r=next(r for r in table[s[0]] if gives(s,r))
        if r in needed:
            return r
        needed[r]=None
        refs=tuple(visit(q) for q in scan.children(r))
        needed[r]=refs
        return r
    visit(START)
    return needed,table


if __name__ == '__main__':
    for n in range(1,5):
        scan = Scan(n)
        original = scan.layers()
        cert,table = cover(scan,original)
        print('模板',n,'状态',sum(map(len,original)),
              '压缩表项',sum(map(len,table.values())),'引用表项',len(cert),
              '不同位置',len({s[0] for s in cert}),'历史长度',max(len(s[2]) for s in cert),flush=True)

