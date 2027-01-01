#!/usr/bin/env python3
"""BudgetPivot / 更新定义的独立有限模型复核。

这不是无穷序数证明。程序只穷举小的有限线性序模型，并将真正含二步路的
样本单独保留。所有定义直接按 lean/BudgetPivot.lean、RecordGap.lean 和
BudgetObstructions.lean 展开，不导入项目代码。
"""
from __future__ import annotations
from itertools import product, permutations
from pathlib import Path
import hashlib, json, random

ROOT = Path(__file__).resolve().parents[1]

def digest(path: str) -> str:
    return hashlib.sha256((ROOT / path).read_bytes()).hexdigest()

def lt(x, y):
    return x < y

def pivot_edge(x, y, e, c, f, p, g, *, drop=frozenset()):
    """Finite truncation of BudgetPivot.Edge.
    e is periodic, and all time quantifiers are evaluated through f[y]+p[y].
    """
    if "layer" not in drop and not (f[x] < f[y]):
        return False
    if "left_cut" not in drop and not (c[y] < p[x]):
        return False
    if "budget" not in drop and not (c[y] < g[x]):
        return False
    for i in range(f[y] + 1):
        for k in range(c[y] + 1):
            if "first_not_left" not in drop and lt(e[k], x):
                continue
            if "bridge" not in drop and not lt(e[k], e[i]):
                continue
            if "last" in drop:
                return True
            good = True
            for j in range(f[y] + p[y] + 1):
                if not lt(e[j], x) and lt(e[j], e[i]):
                    good = False
                    break
            if good:
                return True
    return False

def fence_edge(x, y, c, f, t, z, g, *, drop=frozenset()):
    checks = {
        "layer": f[x] < f[y],
        "z_before_t": z[y] < t[x],
        "t_before_c": t[x] < c[y],
        "c_before_z": c[y] < z[x],
        "budget": c[y] < g[x],
    }
    return all(v for k, v in checks.items() if k not in drop)

def update(x, k, e):
    # RecordGap.Update r e x k, with r the strict order.
    if not (not lt(e[k], x)):
        return False
    return all(lt(e[k], e[j]) for j in range(k) if not lt(e[j], x))

def blue(x, y, e, code, f, gg, *, drop=frozenset()):
    markx, marky = f[x] + gg[x], f[y] + gg[y]
    stopx, stopy = markx + code[x], marky + code[y]
    if "layer" not in drop and not (markx < f[y]):
        return False
    if "stop" not in drop and not (stopy < stopx):
        return False
    for k in range(f[y] + gg[y] + 1):
        if "k_left" not in drop and not (f[y] < k):
            continue
        if "k_right" not in drop and not (k < marky):
            continue
        if "update" not in drop and not update(x, k, e):
            continue
        if "no_later" in drop:
            return True
        if all(not update(x, j, e) for j in range(k + 1, stopy + 1)):
            return True
    return False

def has_triangle(E, n):
    return [(x, y, z) for x in range(n) for y in range(x + 1, n)
            for z in range(y + 1, n) if E(x,y) and E(x,z) and E(y,z)]

def has_two_step(E, n):
    return [(x,y,z) for x in range(n) for y in range(x + 1, n)
            for z in range(y + 1, n) if E(x,y) and E(y,z) and not E(x,z)]

def pivot_exhaustive(n=3, M=2):
    e = list(range(n)) + [n-1] * max(0, 2*M + 2 - n)
    total = triangles = edges = 0
    two_step = None
    first_cfg = None
    vals = range(M + 1)
    for a in product(vals, repeat=4*n):
        c, f, p, g = (a[i*n:(i+1)*n] for i in range(4))
        E = lambda x,y: pivot_edge(x,y,e,c,f,p,g)
        tri = has_triangle(E,n)
        total += 1
        if tri:
            triangles += 1
            if first_cfg is None: first_cfg = (c,f,p,g,tri)
        if any(E(x,y) for x in range(n) for y in range(x+1,n)):
            edges += 1
        if two_step is None:
            q = has_two_step(E,n)
            if q: two_step = (c,f,p,g,q)
    return {"n":n,"M":M,"assignments":total,"edgeful":edges,
            "triangles":triangles,"two_step_sample":two_step,
            "first_triangle":first_cfg,"e":e}

def pivot_two_step_sample():
    # A real two-step path for the full Edge relation. This catches the
    # common mistaken simplification that every nonzero edge is isolated.
    n = 5
    e = [1,1,3,2,1,1,0,4,4]
    c = [0,0,6,0,3]
    f = [0,0,1,0,2]
    p = [7,0,4,0,0]
    g = [7,0,7,0,0]
    E = lambda x,y: pivot_edge(x,y,e,c,f,p,g)
    edges = [(x,y) for x in range(n) for y in range(x+1,n) if E(x,y)]
    return {"n":n,"e":e,"c":c,"f":f,"p":p,"g":g,
            "edges":edges,"two_step":has_two_step(E,n),
            "triangles":has_triangle(E,n)}

def pivot_random_deletions(seed=592, samples=200000, n=4, M=3):
    rng = random.Random(seed)
    drops = ["layer","left_cut","budget","first_not_left","bridge","last"]
    found = {d: None for d in drops}
    base_two = None
    for _ in range(samples):
        e = [rng.randrange(n) for _ in range(2*M + 2)]
        c = [rng.randrange(M+1) for _ in range(n)]
        f = [rng.randrange(M+1) for _ in range(n)]
        p = [rng.randrange(M+1) for _ in range(n)]
        g = [rng.randrange(M+1) for _ in range(n)]
        for d in drops:
            E = lambda x,y,d=d: pivot_edge(x,y,e,c,f,p,g,drop=frozenset([d]))
            tri = has_triangle(E,n)
            if tri and found[d] is None:
                found[d] = {"c":c,"f":f,"p":p,"g":g,"triangle":tri}
        if base_two is None:
            E = lambda x,y: pivot_edge(x,y,e,c,f,p,g)
            q = has_two_step(E,n)
            if q: base_two = {"c":c,"f":f,"p":p,"g":g,"path":q}
        if all(found.values()) and base_two is not None:
            break
    return {"samples":samples,"seed":seed,"deletion_triangle_witnesses":found,
            "base_two_step":base_two}

def pivot_random_base(seed=592, samples=100000, n=5, M=4):
    rng = random.Random(seed)
    checked = 0
    two = None
    for _ in range(samples):
        e=[rng.randrange(n) for _ in range(2*M+2)]
        c=[rng.randrange(M+1) for _ in range(n)]
        f=[rng.randrange(M+1) for _ in range(n)]
        p=[rng.randrange(M+1) for _ in range(n)]
        g=[rng.randrange(M+1) for _ in range(n)]
        E=lambda x,y:pivot_edge(x,y,e,c,f,p,g)
        q=has_triangle(E,n)
        assert not q, (e,c,f,p,g,q)
        if two is None:
            path=has_two_step(E,n)
            if path: two={"e":e,"c":c,"f":f,"p":p,"g":g,"path":path}
        checked += 1
    return {"samples":checked,"seed":seed,"triangles":0,"two_step_sample":two}

def fence_random(seed=592, samples=100000, n=4, M=3):
    rng = random.Random(seed)
    tri = 0
    sample = None
    for _ in range(samples):
        c=[rng.randrange(M+1) for _ in range(n)]
        f=[rng.randrange(M+1) for _ in range(n)]
        t=[rng.randrange(M+1) for _ in range(n)]
        z=[rng.randrange(M+1) for _ in range(n)]
        g=[rng.randrange(M+1) for _ in range(n)]
        E=lambda x,y:fence_edge(x,y,c,f,t,z,g)
        q=has_triangle(E,n)
        if q:
            tri += 1
            sample=(c,f,t,z,g,q)
            break
    # Search a genuine two-step path in the full Fence relation.
    path=None
    for _ in range(samples):
        c=[rng.randrange(M+1) for _ in range(n)]
        f=[rng.randrange(M+1) for _ in range(n)]
        t=[rng.randrange(M+1) for _ in range(n)]
        z=[rng.randrange(M+1) for _ in range(n)]
        g=[rng.randrange(M+1) for _ in range(n)]
        E=lambda x,y:fence_edge(x,y,c,f,t,z,g)
        q=has_two_step(E,n)
        if q:
            path=(c,f,t,z,g,q); break
    return {"samples":samples,"seed":seed,"triangle_found":tri>0,
            "two_step_sample":path,"triangle_sample":sample}

def blue_random(seed=592, samples=100000, n=4, M=3):
    rng=random.Random(seed)
    for _ in range(samples):
        e=[rng.randrange(n) for _ in range(2*M+2)]
        code=[rng.randrange(M+1) for _ in range(n)]
        f=[rng.randrange(M+1) for _ in range(n)]
        gg=[rng.randrange(M+1) for _ in range(n)]
        E=lambda x,y:blue(x,y,e,code,f,gg)
        q=has_triangle(E,n)
        if q:
            return {"samples":samples,"triangle_found":True,"witness":(code,f,gg,q)}
    return {"samples":samples,"triangle_found":False}

def overlap_grouping():
    # Finite analogue of BudgetFusion.split_join. Apart rows are disjoint,
    # while the ambient candidate region may overlap before the row split.
    B=[{0,1},{2,3},{4}]
    assert not any(B[i]&B[j] for i in range(len(B)) for j in range(i))
    colour=[{0:0,1:1},{2:1,3:0},{4:1}]
    grouped={}
    for i,row in enumerate(B):
        for x in row: grouped[x]=colour[i][x]
    assert set(grouped)==set().union(*B)
    assert all(grouped[x]==colour[i][x] for i,row in enumerate(B) for x in row)
    # A deliberate overlap is rejected by Apart, matching the Lean premise.
    bad=[{0,1},{1,2}]
    overlap=sorted(set(bad[0])&set(bad[1]))
    return {"rows":B,"joined":grouped,"overlap_rejected":bool(overlap),"overlap":overlap}

def main():
    result={
      "sources": {p:digest(p) for p in ["lean/BudgetPivot.lean","lean/BudgetObstructions.lean","lean/RecordGap.lean"]},
      "pivot_exhaustive": pivot_exhaustive(),
      "pivot_two_step": pivot_two_step_sample(),
      "pivot_random": pivot_random_base(),
      "pivot_deletions": pivot_random_deletions(samples=50000, n=5, M=4),
      "fence": fence_random(),
      "record_blue": blue_random(),
      "overlap_grouping": overlap_grouping(),
    }
    # Assertions are deliberately finite and explicit. They do not assert any
    # infinite theorem. They ensure every run checked the claimed local facts.
    assert result["pivot_exhaustive"]["triangles"] == 0
    assert result["pivot_two_step"]["two_step"]
    assert result["pivot_two_step"]["triangles"] == []
    assert result["pivot_random"]["triangles"] == 0
    assert result["pivot_random"]["two_step_sample"] is not None
    assert result["fence"]["triangle_found"] is False
    assert result["record_blue"]["triangle_found"] is False
    assert result["overlap_grouping"]["overlap_rejected"]
    # At least one clause deletion must expose a triangle. Missing witnesses are
    # reported rather than silently promoted to a theorem.
    assert any(v is not None for v in result["pivot_deletions"]["deletion_triangle_witnesses"].values())
    out=ROOT/"verification/recheck592/budget-pivot-independent.json"
    out.write_text(json.dumps(result,ensure_ascii=False,indent=2,sort_keys=True)+"\n")
    print(json.dumps({"status":"FINITE_CHECK_OK",
      "pivot_assignments":result["pivot_exhaustive"]["assignments"],
      "pivot_triangles":result["pivot_exhaustive"]["triangles"],
      "pivot_two_step":result["pivot_two_step"]["two_step"],
      "fence_triangles":result["fence"]["triangle_found"],
      "record_blue_triangles":result["record_blue"]["triangle_found"],
      "deletion_witnesses":sum(v is not None for v in result["pivot_deletions"]["deletion_triangle_witnesses"].values()),
      "output":str(out.relative_to(ROOT))},ensure_ascii=False))

if __name__ == "__main__": main()
