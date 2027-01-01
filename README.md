# Erdős Problem #592 — Independent Sparse-Coloring, Canonical Cube & Ray-Word Extensions (Lean 4)

> **Attribution & Scope**: The original classification of countable partition ordinals for triangles ($\omega^\beta \to (\omega^\beta, 3)^2$, [Erdős Problem #592](https://www.erdosproblems.com/592)) was resolved in December 2026 by Joaquín Sánchez Foschiatti et al. ([`JoaFoschiatti/erdos-592-lean`](https://github.com/JoaFoschiatti/erdos-592-lean), commit `7db54cdeccd20802a5077a1af634d0843b20b2d7`).
> This repository preserves our **independent follow-up combinatorial & formalization extensions** built during independent verification of that manuscript, together with standalone Lean 4 modules and independent Python/C++ checkers.

## Highlights / 核心独立延伸成果

1. **Exact Finite-Forward-Neighbor Threshold for Triangle-Free Bad Colorings (`lean/OrdinalFinite.lean`, `lean/OrdinalCube.lean`, `lean/OrdinalQuad.lean`)**
   - For natural numbers $n \ge 3$, there exists a triangle-free bad coloring on $\omega^n$ with **finitely many blue forward neighbors per vertex** (`ForwardBad n`) if and only if $n \ge 4$.
   - On $\omega^3$, every row-wise finite blue-forward-neighbor triangle-free coloring necessarily contains a red copy of $\omega^3$.

2. **Canonical Induced Subcoloring of $\omega^3$ & Countable Families (`lean/CubeCanonical.lean`, `lean/CubeUniversal.lean`, `lean/CubeMeet.lean`, `lean/CubeCountable.lean`)**
   - Any triangle-free coloring of $\omega^3$ is bad if and only if every full-order-type copy contains the canonical induced pattern `xxyxyy`.
   - Nonempty finite intersections of bad colorings on $\omega^3$ remain bad; countable families admit simultaneous canonicalization on a common copy.

3. **Disjoint Bad Colorings & Finite Packing (`lean/QuadPair.lean`, `lean/CubeBoundary.lean`, `lean/QuadExact.lean`, `lean/QuadBound.lean`, `lean/PackTriangle.lean`, `docs/finite-packing.md`)**
   - For $n \ge 3$, $\omega^n$ admits two disjoint bad colorings if and only if $n \ge 4$ (and on $\omega^4$, two disjoint row-wise finite bad colorings is sharp: any three must share a blue edge).
   - General finite-power packing counts and the 3-point cycle criterion (`PackTriangle.lean`) verified across widths $1\dots 7$.

4. **Delayed Record-Gap & Budget-Rank Bridges (`lean/RecordGap.lean`, `lean/RecordColour.lean`, `lean/RecordMutations.lean`, `lean/Budget*.lean`, `docs/sparse-budget.md`, `docs/unified-budget.md`)**
   - Pure Lean 4 + `Std` proofs of delayed record updates on $\omega^2$ grids, successor and limit ordinal budget-rank characterizations (`BudgetSuccessor.lean`, `BudgetLimitSplit.lean`, `BudgetLimitAll.lean`), and four 3-point mutation counterexamples.

5. **Worst-Case Ray Words & Exact Joint Action Bounds (`lean/RayWords.lean`, `lean/RayCount.lean`, `lean/RayJoint.lean`, `lean/RaySharp.lean`, `scripts/check_trio592.py`)**
   - Explicit Fibonacci-counted family `batch n` of $F_{2n+1}$ distinct length-$(141+2n)$ words with exact minimum cost $15$ and exact joint action bound $417 + 2(a+b+c)$ across triples.

## Repository Layout

- `lean/` — 478 Lean 4 source files (core `Std`-only local modules + ordinal/Mathlib extension modules; `sorry` count across all files: 0).
- `docs/` — 7 mathematical proof writeups (`ordinal.md`, `finite-packing.md`, `sparse-budget.md`, `unified-budget.md`, `cofinal-budget.md`, `compact.md`, `peak.md`).
- `scripts/` — 103 independent Python and C++ verification & certificate-generation scripts.
- `PROBLEM.md`, `PROGRESS.md` — Problem specification and chronological research log.

## Quick Local Verification (Std-only modules)

With Lean 4 (`v4.37.0-rc2` or compatible) installed:

```bash
export LEAN_PATH="$PWD/lean"
lean -j1 -DwarningAsError=true lean/RecordGap.lean
lean -j1 -DwarningAsError=true lean/PackTriangle.lean
python3 scripts/check_binary.py
python3 scripts/check_trio592.py
```

## License

MIT License.
