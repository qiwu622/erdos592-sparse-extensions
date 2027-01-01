# 序数层复验

基础环境沿用 [compact-reproduction](compact-reproduction.md)。Lean 4.34.1，Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612，研究稿 7db54cdeccd20802a5077a1af634d0843b20b2d7。工作目录均为专属 VM 上的 independent。原始对照见 verification/ordinal-source.sha256。旧的过渡稿在 verification/pre-rank 中。

上传 lean/Ordinal*.lean 和 verification/ordinal_build.py，先做分层检查，后在独立的 rank/lib 内重建。须已准备 compact_build.py、compact_stage.py 及两棵构建树的 verified.json。命令为

```bash
python3 -u cost_build.py trial OrdinalRank OrdinalProjection OrdinalMeasure OrdinalProduct OrdinalMargin OrdinalScale OrdinalTransfer OrdinalSteps OrdinalForks
python3 -u ordinal_build.py rank Sistemas Negativo Numeracion
```

序数替换在核对 559 模块基线后才进行。Normalizacion、Familias 的 Rango 改为 OrdinalProduct，Modelos 的 Ordinales 改为 OrdinalScale，Elecciones 的 Iteracion 改为 OrdinalForks。递归禁用 Rango、Ordinales、Iteracion、Propagacion。各模块只在源码、直接依赖对象和自身对象摘要均匹配时复用。

2026-12-29 01:08 UTC 的 70 模块构建新编译 34 项，rank-a1.rc 为 0。独立取回的 [回执](../verification/rank-receipt.log) 首行为退出码，后附两个 SHA-256。计划摘要 59422c806ce2e8d3624019c02b2e464a6a4ea63a0a40d15fd7378794b16ed46d，活动清单摘要 4e91404f6de26ae4599df90ca933e9dfafa57ea165abc07d325b85c424bd674d。先前仅替换三个模块的 67 项试验不计入此数。该构建止于三个指定根，尚不据此断言分类根的空环境重放成功。

## 2026-12-31 分层试编译

[ordinal_trial.py](../verification/ordinal_trial.py) 用 negative/lib 作为依赖、layers-trial 作为优先搜索路径。在专属环境用 Lean 4.34.1，-j1 -s196608 -DwarningAsError=true。按 OrdinalLayers、OrdinalBreaks、OrdinalExtension、OrdinalEndpoint、OrdinalAnchors、OrdinalLayerPattern、OrdinalDichotomy、OrdinalEdge 的顺序检查。最后一步还需要已编译的 LecturaCNF 与 Problem592Statement。原稿 Anclaje 的远端摘要见 [准备日志](../verification/edge-prep31.log)，本地用 sha256sum -c verification/ordinal-source.sha256 复查。

在项目根目录运行 python3 scripts/check_layer_logs.py。它逐项匹配源码摘要、同一次 TEST 与 TEST_OK 之间的公理输出及目标名。layers31f 与 layers31j 后段各有后来修正的失败尝试，不能整份计为成功。这个脚本只核对试编译日志，不能证明对象依赖闭包一致，亦不能替代空环境重放。

### 12 月 31 日补充

使用固定版单线程 ordinal_trial.py。OrdinalLayerPattern 与 OrdinalDichotomy 的旧版本留在 verification/pre-forward，当前版本见 forward31c。依次运行 python3 scripts/check_ordinal_windows.py、python3 scripts/cube_patterns.py、python3 -B scripts/emit_cube.py、python3 scripts/check_layer_logs.py。生成器以 sources/joa-RamseyCuatro.lean 为六元抽取模板。cube-trials31.log 按源码摘要核对 15 模块、28 项公理输出，含 quad31a、six31b、ocube31b。首次 ocube31a 有错误，未计入。window-cnf31.log 覆盖 19,584 点、78,336 区间及五类变异。枚举宽四时只考虑去公共前缀的互异标号。两种无三角交织仅为有限型实验。

OrdinalFinite 的严格试编译见 finite31a，合并回执更新为 finite-trials31.log。OrdinalQuad 注释中的后继限定以实际声明 a+1+1 为准，单后继且前驱为极限的情况不在该定理范围内。

运行 python3 -B scripts/canonical_cube.py 和 python3 -B scripts/emit_canonical.py，前者以拓扑排序和三词全排列独立核验，后者生成 CubeCanonical。运行 python3 -B scripts/cube_compatibility.py 核对四元组混合三角。专属环境 ordinal_trial.py 依次检查 CubeCanonical、CubeUniversal，保留 canon31a 和 univ31b。univ31a 的冗余 simpa 警告已修复。复核使用 python3 scripts/check_layer_logs.py。联合审计加入 8 项新目标，试编译与重放分开计数。

### 12 月 31 日有限族与可数族

执行 python3 scripts/emit_simultaneous.py 从 CubeCanonical 的规范结论与排序树生成 CubeCommon、CubeTail。先在既有严格试编译目录按顺序运行 ordinal_trial.py CubeCommon CubeMeet、ordinal_trial.py CubeTail CubeFusion、ordinal_trial.py CubeCountable。三次日志为 verification/meet31a.log、fusion31a.log、count31a.log。python3 scripts/check_layer_logs.py 校验源码、成功标记和公理行，结果见 verification/count-trials31.log。专属运行时的小型回执通过 bash verification/collect_layer.sh 取到 verification/colab/layers31，不包含对象。

### 四元路径与两个蓝色

按顺序运行 scripts/quad_prefix.py、scripts/emit_quad_pair.py、scripts/emit_eight.py、scripts/emit_quad_rows.py。生成稿中四坐标序数秩推导沿用 OrdinalQuad，八元抽取沿用 CubeSix。严格试编译依次为 QuadPair CubeBoundary、QuadEight、QuadClean、QuadRows、QuadBound、QuadExact。见 verification/apart31c.log、eight31a.log、clean31b.log、qrows31a.log、qbound31a.log、qexact31a.log。旧版 apart31a 和 apart31b 因未使用的正性假设失败，已从通用定理中去掉该条件。clean31a 未实际编译，无成功结论。
