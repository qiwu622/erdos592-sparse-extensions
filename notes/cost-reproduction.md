# 代价实验和核验

编号从零开始。大型步骤均在本工作区专属 Colab 的 independent 目录执行。固定版本见 PROGRESS.md。

1. 用 scripts/cost_inventory.py 读 506 个 .ped 文件。experiments/cost.json 的 SHA-256 为 8a2b20f2aeb95e4b40c2909ee40c551865c27b72d2687a91762238d693263435。46,879 个见证中直接域 1,968 个，最大代价 11。其余 44,911 个按头的代价上界依次为 12、10、10、12、15、15、12、14、15、13、15、13、11、13、12、13、14、14、13、14。统计上界本身不证明最优。scripts/emit_cost.py 输出逐头 Lean 证书。
2. scripts/cost_peak.cpp 的输入每行是预算和词，预算为代价加 3。默认逆扫，--all 枚举所有高度，--forward 正扫，--trace 返回动作。对 141 词预算 17 的 --planes 结果和旧 Python 五个位面逐字节一致。scripts/cost_near.py 在单字符替换、连续两字符插入或删除的邻域中过滤四头，experiments/near.tsv 的 SHA-256 为 daf62a9c50417f879370b4f0a5de91f1cdb07e528272c4f7c502690aeb524ffa。scripts/check_near.py 对 69 个命中均用全高度正反两向检查并复算动作。
3. 因子输入 ../proof/verificacion/factores.txt 的 SHA-256 为 d78230a5aaa2601ca51d299bd313dd456b3ea54a7470fa7aea85e5d168791dc4。用 python-sat 1.9.dev28 的 cadical195 运行 cost_factors.py。保留局部子句与代价至多 14 的轮廓子句，并令一个指定 15 轮廓的全部文字为假。4、5、8、10 号头分别有 13、8、66、24 项，抽象层面全部可满足。抽象模型未必能由因子词实现。
4. PYTHONPATH=solver python3 -u cost_products.py 100 1 在每列合法自动机上交入约束，最小化后挑最短词，再按违反的子句分支。达到步数限制记为截断。首轮启动后修复了负约束断言，因此首轮输出另交 scripts/check_rect.py 从原始文件重读、验全转移及全部局部和低价子句。截取首批三张表命名为 partial4.tsv、partial5.tsv、partial8.tsv，运行 python3 -u check_rect.py partial 1 4 5 8。见 verification/cost-rect-partial.log。三个头各另取一个代表用保留上次角色的 Python 全高度搜索排除更低预算。
5. 首批 36 行对应 34 个不同词。4 号代价 7、8、9 各有 3、6、3 行，5 号 8 行均为 7，8 号代价 5、7、8 各有 11、3、2 行。固定分解中的低价轮廓全部避开并不能推出真实动作代价高。截断亦不蕴含不可满足。

## 小词的内核复验

在仓库根目录设置 LEAN_NUM_THREADS=1、OMP_NUM_THREADS=1 和 LEAN_PATH="$PWD/lean"。已有 CoordPeakBudget.olean 的条件下运行

```bash
python3 scripts/emit_peak.py 12321 3 PeakFive
for n in CoordPeakCheck PeakFive PeakFiveAudit
do
  lean -j1 -s65536 -DwarningAsError=true -o lean/$n.olean lean/$n.lean || exit 1
done
```

198 行，253 条预算内边，其中 9 条用较强达标位，39 条用较低预算，两项允许重叠。剪掉 9 行，跳过 18 条超预算边。七个反向测试涉及根预算、清零引用、越界引用、降低目标达标位、提高目标行预算、合法下标错配和提高全局预算。固定版命令为 python3 -u cost_build.py trial CoordPeakCheck PeakFive PeakFiveAudit。见 verification/cost-five-remote.log。

## 固定角色表

在已有 CoordPeak、CoordBridge 对象的本地目录执行

```bash
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 LEAN_PATH="$PWD/lean:$PWD/verification/local_model"
for n in CoordRoles CoordRoleBridge
do
  lean -j1 -s65536 -DwarningAsError=true -o lean/$n.olean lean/$n.lean || exit 1
done
```

本地依赖中的 Reflejo 为轻量模型。专属环境另用固定稿本对象运行 python3 -u cost_build.py trial CoordRoles CoordRoleBridge。分次日志为 verification/cost-roles-remote.log 和 verification/cost-role-bridge-remote.log。

## 矩形搜索全批次复验

专属环境运行 `python3 -u check_rect.py rect 100 4 5 8 10`。由 verification/collect_rect.sh 取回 experiments/rect*.tsv 和 verification/rect 内的日志与返回码，十个文件均按 rect.sha256 比对。搜索与两次复验返回码均为 0。

|头|候选|截断|行|不同词|按行计的动作代价分布|
|---|---:|---:|---:|---:|---|
|4|13|1|12|11|7×3，8×6，9×3|
|5|8|0|8|7|7×8|
|8|66|37|29|29|5×20，7×6，8×3|
|10|24|2|22|22|5×10，6×11，7×1|

每行检查因子自动机、局部子句、低价轮廓排除和指定高价轮廓命中。69 个不同词均经 C++ 双向全高度求解及动作重放，并经独立 Python 全高度搜索排除更低预算。最终日志 revrectall.log 末行为 RECT_CHECK_OK 71 69 69。这里的 69 个词代价均不超过 9，与 near.tsv 中 69 个代价 15 的词分属不同实验。40 个截断均未判定。
