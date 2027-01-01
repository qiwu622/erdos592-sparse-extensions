# Erdős #592 研究进展

## 2026-12-28　固定版本的完整分类与本地独立验证

题面见 [PROBLEM.md](PROBLEM.md)。研究对象是可数序数 β 的关系 ω^β → (ω^β,3)²。最需要鉴别的情形是 β=ω^γ 且 γ 的 Cantor 正规形按系数展开恰有三项。

### 分类及来源

本目录保存了 2026-12-18 公开研究稿的[版本说明](sources/joa-README.md)及[证明正文](sources/joa-main.tex)。采用 JoaFoschiatti/erdos-592-lean 固定提交 7db54cdeccd20802a5077a1af634d0843b20b2d7。稿本标明尚待人工评议。完整序数证明依赖该版本，以下将上游复验与本目录独立的组合工作分开。

可数 β 的判据为 β=0 或 β=2，或 β=ω^γ 且 γ 的展开式长度 ≤2，或长度恰为 3 且每项是 1 或 ε 数。γ=0 的空展开覆盖 β=1。对于 γ=ω^x+ω^y+ω^z 且 x≥y≥z，每个指数都必须是 0 或满足 ω^x=x 的不动点。三项判据有两个方向，允许项相同。例如 3 通过，ω+2 不通过，可数 ε 数加 2 通过。

### 截至 08:35 UTC 的实际检查

- 专属 Colab 从固定源码用 Lean 4.34.1、Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612 编译了 537 个上游模块。1,822 项计算数据及 539 项对象清单的 SHA-256 全部一致。上游 12 项公理审计通过。
- [独立题面](lean/Problem592Statement.lean)使用严格有序端点和二值颜色，红色副本由严格递增映射给出。[桥接](lean/Problem592Bridge.lean)、[三项换算](lean/ThreeTermArithmetic.lean)、[图与边染色推论](lean/Problem592Consequences.lean)均已在该环境严格编译。[合并审计](lean/FullAudit592.lean)覆盖 26 项，未发现 propext、Classical.choice、Quot.sound 以外的公理。空环境重放另记，不能由成功编译推断。
- 本地单线程 Std 独立证明已到 [CodeSchedule](lean/CodeSchedule.lean)。任意合法二叉骨架及次数匹配的角色交错可在根标签 ω·3 的真实整数编码上实现，所有块非空，整数全局严格递增。具体分叉的优先级、两词投影和证书解释是下一步。
- [独立证书检查](scripts/check_binary.py)输出见 [日志](verification/check-binary.log)。四种模板在各自允许严格比较子集的 69,697 种选择中，抽象模型排除 3,907 种、见证 65,790 种，共 11 个极小排除集与 18 个极大可实现集。288 份损坏的见证均被拒绝。计算只研究指定的比较格，不能凭此推出序数分类。

### 文件与运行边界

- 本地只跑原生 Lean 核心库、Std 和小型 Python 检查。设置 LEAN_NUM_THREADS=1、OMP_NUM_THREADS=1、LEAN_PATH="$PWD/lean"，使用 lean -j1 -DwarningAsError=true。
- 重建、Mathlib、外部检查器均留在专属 Colab。脚本 [send_colab.sh](verification/send_colab.sh) 使用该目录的 .colab-session.json，发送到当前专属运行时。不得把大对象或导出文件带回本机。

### 09:45 UTC　比较格的构造方向与先序分离

- [优先级](lean/CodePriority.lean)、[切点分离](lean/CodeSeparation.lean)、[先序重编号](lean/CodeRanking.lean)、[动作块](lean/CodeBlocks.lean)、[游程](lean/CodeRuns.lean)、[投影](lean/CodeProjection.lean)和[模式语义](lean/CodePatterns.lean)接通了二叉骨架和三个真实整数词。具体模型的根标签为 ω·3，每个极限标签 ω·b 的第 m 项取 ω·(b−1)+m。
- [18 个极大见证](lean/BinaryWitnesses.lean)由 [emit_binary_lean.py](scripts/emit_binary_lean.py) 从 JSON 转写，全部经 Lean 内核归约检查。[比较格对偶](lean/BinaryLattice.lean)给出三个模板的 realize1、realize2、realize3。任意允许比较的列表只要不包含所列任一极小禁集，就在任意给定整数下界之上有三个真实整数词满足全部比较。极大见证本身满足精确比较集。此时蕴含的反方向仍未完成。
- [来源分离](lean/CodeOrigins.lean)从 Valid、整数递增直接推出真实词的三点性质，允许整数间有空隙。三点同父时可能同分，使用三块强制规则前需要先在两个视角上一致地细化平局。
- 上述本地结果均已用单线程 lean -j1 -DwarningAsError=true 检查。远程的上游原生重放、合并审计的 Lean4Lean 重放和 Nanoda 导出仍在运行中。

### 10:35 UTC　从三个真实词到单调扫描

- [平局处理](lean/CodeRefinement.lean)按同分时取最右整数的方式同时细化两个投影。真实树上的来源分离给出同带三点规则。[读数](lean/CodeViews.lean)和[强制关系](lean/BinaryForcing.lean)由每个极小禁集推出一组充分比较。模板一、二、三各需一次三点规则，依次为 9>5 推 9>7、9>3 推 9>5、26>22 推 26>24。这里的大于指峰值严格占优。
- [接触条件](lean/CodeContact.lean)将真实整数词投射为各边的末坐标与峰值。[读头](lean/CodeFrontier.lean)保证到达 AC、BC 的末哨兵前能同时推进恰好在最早时刻闭合的边。[上界](lean/CodeSupport.lean)证明每次闭合必有支持，同带且存在比较时还可记下另一投影上严格压过它的峰。这些 Lean 文件已严格编译。
- [正向扫描](scripts/scan_proof.py)的[计算结果](verification/scan-proof.log)为四个模板分别访问 14,158、9,072、26,954、1,220 个状态，均无成功路径。此处只是 Python 计算结果，正在检验历史冲突及全覆盖证书。远程三项重放或导出仍在运行，不能据此宣称通过。

### 12:21 UTC　证书闭合与区间模型桥接

- [扫描](lean/CodeScan.lean)、[历史冲突](lean/CodeHistory.lean)、[弱化](lean/CodeWeakening.lean)、[逆序证书](lean/CodeCertificate.lean)已与实例 ScanCert1 至 ScanCert4 接通。专属 Colab 在 Lean 4.34.1 严格编译了四份证书和[组合分类](lean/BinaryClassification.lean)。三套模板在各自允许的比较格内，存在三个真实整数词当且仅当不含任一极小禁集，也等价于落在某个极大可实现集内。第四套对任意比较列表都无三角形。这里的词使用根标签 ω·3。
- 独立的[检查程序](scripts/check_scan.py)从起点复算 10,324 个实际引用表项的 61,944 个动作，拒绝全部 36 份损坏证书，见[日志](verification/check-scan.log)。四个证书总计 10,336 个表项，12 个未被起点引用，Lean 同样检查了这些行。
- [区间接触](lean/ModelContact.lean)把固定版本的 Modelo 投影到扫描条件。[高度桥接](lean/ModelPriority.lean)在本地通过严格编译，按长度上限 2、2、3 和 0 核验四套带号与高度路径。接下来在独立构建目录用这些证书替换原来的四个排除模块，重建序数依赖链。

### 18:41 UTC　替换构建、重放与固定词逆扫

- [替换路径审计](verification/colab/replacement/path-audit.log)核对了 571 模块替换构建中的四项本地排除证书，确认负例依赖链确实引用它们。原合并审计的 [leanchecker 空环境重放](verification/colab/replay-full.log)成功，Lean4Lean 重放 562,641 个声明。Nanoda 收到 SIGKILL，原因未确定，不计入通过项。重放的对象与替换构建分开。
- [固定词见证](lean/Coord141.lean)用内核归约验证了长度 141 的词有 417 步合法方案，代价 15。[全高度逆扫](verification/coord-bound-remote.log)在预算 17 无接受、18 有接受。[最高动作实验](verification/coord-peak-remote.log)得到同一分界，旧版错误处理未参与的带，已另存无效日志。此处预算比代价多 3。
- [逆扫语义](lean/CoordScan.lean)的 valid_walk 已重新单线程严格编译，见[公理输出](verification/coord-scan.log)。它把任意合法方案送入完成状态，尚需独立核验步数上界。

### 18:57 UTC　全高度闭包与编译器依赖

- [预算](lean/CoordBudget.lean)证明合法逆扫的游程总数每步至少增加一，预算等于该总数减步数。[闭包](lean/CoordClosure.lean)按三角色、三高度逐项检查后继，证明任意合法路径在预算内必被表项覆盖。二者通过本地及远端严格编译，公理限于 propext、Classical.choice、Quot.sound。
- 短词 12321 的 [349 行闭包](lean/CoordSmall.lean)和 [20 步见证](lean/CoordSmallAudit.lean)经 Colab 内核归约验证，精确代价 4。四种受损表均被拒绝。[闭包日志](verification/coord-test-remote.log)与[短词见证日志](verification/coord-native-path-failed.log)中的 SMALL_EXACT_OK 可核对。本地整表归约为控制内存主动中止。
- 长词 141 的 [774,500 行全高度表](scripts/coord_large.py)在 Colab 上生成，含 1,123,261 条预算内转移。一次路径错误后，改为绝对路径加载。[原生检查](lean/CoordNative.lean)确认该词最长 417 步、最小代价 15。[公理输出](verification/coord-native-remote.log)含 native_decide.ax_1_1，仍依赖编译器。该表只在专属 Colab 存储。后续单独实现可归约的位列证书，不以原生检查为前提。

### 19:29 UTC　协调代价精确界与来源语言

- [双向接口](lean/CoordBridge.lean)的 realizable_iff 证明固定上游的任意合并次序和本地标准形在合法性与代价界上等价。[统一上界](lean/CoordUniform.lean)由固定版 cubre_todas 和 por_perfil 推出任意奇长三字母词的代价至多 15，见[编译日志](verification/coord-uniform-remote.log)。
- [五个位平面](scripts/coord_planes.py)使用游标 2k+met.toNat，势为 max(0,18−d)，独立于生成表中的后继和 last。边长 292，共 15,560,680 字节，SHA-256 为 15e0dd24ebf99fa7d63a55b020f48ef57b720a524b2e46ff6f54e35520e68cfc。[结果](verification/coord-planes-count.log)有 774,500 个正势状态、1,123,261 条预算内边和 13,256 条到达预算 18 的边。其中 909,670 条取等，226,847 条有余量，另排除 1,005,577 条零增长动作。
- [位列语义](lean/CoordPlanes.lean)复用 KMinBits、KMinMascaras 的通用引理。[端点](lean/CoordReverseData.lean)与[模式证书](lean/CoordReverseCheck.lean)由内核验证，108 个正增长模式用 decide +kernel，36 个零增长模式用 rfl。[生成器](scripts/emit_coord_planes.py)与[公理日志](verification/coord-rcheck-attempt3.log)可查。[路径势](lean/CoordPotential.lean)和[精确下界](lean/CoordReverseExact.lean)给出固定词最长 417 步、最小代价 15。专属 Colab 用 leanchecker --fresh --verbose CoordReverseExact 重放成功，用时 4 分 54.956 秒，消除原 native_decide 依赖。
- [统一常数](lean/CoordOptimal.lean)的 uniform_iff 和 realizable_uniform_iff 证明两种语义下统一常数 D 可行恰当 15≤D。[严格编译及重放日志](verification/coord-optimal-remote.log)中两定理仅依赖 propext、Classical.choice、Quot.sound。全流程命令已整理在[脚本](verification/check_coord_reverse.sh)，此时仅分步运行。此精确界是组合加强，序数分类还依赖固定版本的其他步骤。
- [来源语言](lean/SourceLanguage.lean)、[证书表](lean/SourceTables.lean)、[因子](lean/SourceFactors.lean)、[定义域](lean/SourceDomains.lean)及[覆盖](lean/SourceCoverage.lean)对奇长、无相邻 3、两端非 3 且 3 在奇偶位都出现的词，证明端点 11、12、21 三类来源覆盖与实际分解，12 和 21 含三个额外直接模式。[程序](scripts/source_cover.py)从[20 个头](experiments/product-headers.txt)生成共享剩余模式的 20 和 11 行证书，见[统计](verification/source-cover.log)。[本地](verification/source-coverage.log)与[远端](verification/source-upstream-check.log)已严格编译。待把这些因子接到局部自动机和序数结论。

### 20:41 UTC　联合分类、来源投影与不可删性

- [全流程](verification/check_coord_reverse.sh)已在专属 Colab 实跑通过，见[记录](verification/coord-optimal-full.log)。[产品头](lean/SourceHeadBridge.lean)把各 Caso 的局部证明接入独立因子语言，115 列、653 个组合状态及 1,959 条转移。517 条非法转移均去死状态。原始表和 20 个头由[提取器](scripts/source_extract.py)给出，见[日志](verification/source-extract.log)。
- [残余](lean/SourceResidualCheck.lean)从起点 3170 起检查三种字符后继，527 个非死节点、1,458 条活边与 123 条死边，见[生成日志](verification/source-residual.log)。[剩余覆盖](lean/SourceExhaustive.lean)用第 50 步直接覆盖、双向来源语言与 20 个局部头推出 Exhaustivo 15。[最优常数](lean/SourceOptimal.lean)以此独立替换旧产品覆盖证明，与五个位平面逆扫合并。见[严格验证](verification/source-exhaustive.log)及[公理输出](verification/source-optimal.log)。
- [联合构建](verification/rebuild_joint.py)把四个负向排除模块和正向产品覆盖同时替换，使用 [JointAudit](lean/JointAudit.lean) 接入题面。专属 Colab 共 559 个模块，526 项核对后复用、33 项编译，69 项公理检查通过。[路径审计](verification/colab/joint/paths.log)实际检查 8 个根、152 条路径。仍使用固定稿本的序数论、直接域证明和各头局部证明。此时该联合库的 leanchecker 空环境重放仍在运行，暂不计入成功项。
- [来源逆像实验](verification/source-lift-experiment.log)在正反双向上有 13 个可达来源子集。[显式编码](lean/SourceLift.lean)对任意来源串逐位代入 2132 或 1312，前添正偶数个 1，末尾添 1 或 2。正向 9 个、反向 7 个状态给出第 50 步双向残余的精确来源像。[定理](lean/SourceEssentialExact.lean) master_image 处理任意长度下界及所有端点，master_tail 由每个头的排他种子推出对任意长度下界固定的 20 头均不可删。见[编码](verification/source-lift-first.log)和[不可删性](verification/source-essential.log)公理输出。该结论限定于既定残余和既定头表。

### 20:47 UTC　逐长度必要且充分的选择判据

- [长度实验](scripts/source_threshold.py)对固定来源和任意允许来源分别做最短路，20 项相符。[结果](verification/source-threshold.log)按编号 0 至 19 依次为 7、11、13、9、11、15、15、19、17、13、15、19、11、15、13、19、25、13、15、17。唯有编号 12、13、17 的阈值比奇偶间隔下界大 2。它们取等时的 16、128、32 个端点固定词均正向拒绝、反向接受。
- [下界](lean/SourceLength.lean)覆盖含额外 3 的所有因子分解。[下界实例](lean/SourceLowerExact.lean)用固定窗口内核排除三个例外，[延长与全覆盖](lean/SourceThreshold.lean)用 [20 个见证](lean/SourceLengthData.lean)及前缀 11 延长环证明每个不低于阈值的奇数长度均有独占词。[最终实例](lean/SourceThresholdExact.lean)的 master_length、master_level、master_sharp 在专属 Colab 严格编译，仅依赖三项标准公理，见[公理输出](verification/source-threshold-exact.log)。第 50 步固定双向残余中，长度 L 的全覆盖等价于选中全部阈值不超过 L 的头（L 为奇数），偶数长度无义务。全体 20 个头都必选当且仅当 L 为奇数且 L≥25。该最小性限定在既定表中，未推出任意覆盖系统的最少条目数。

### 22:05 UTC　双向覆盖目录的精确选择与轮廓接口

- 旧专属运行时失联，无法取得联合库空环境重放的退出码，故未计其为通过。新专属环境从固定数据重建，[重生成程序](verification/renew_data.py)验证 1,822 项输入。[构建器](verification/compact_build.py)核对上次 559 个模块的计划，缓存按源码、直接输入与产物摘要复用。新构建尚在进行。
- [直接域提取](scripts/direct_probe.py)把主机可达部分保存在 [direct.json](experiments/direct.json)。1,968 个轮廓有 1,272 个不同起点。单向加入 3170 时，[搜索](verification/direct-cover.log)有 1,513 个元组、139 个接受集和 47 个单点集，删去 354、2490、2626、3094 后给出唯一包含极小覆盖。这里的 47 是带 3170 的单向问题。
- [双向实验](verification/direct-combined.log)和[选择定理](lean/DirectMinimal.lean)改用 50 个直接域和 20 个产品头。前 41 域去掉 24、28、136、168、354 得到 36 个必选项，另需在 {24,28}、{136,168}、{354,2762} 中各选至少一个，并选齐 20 头。共有 8 个包含极小目录，每个恰有 59 项。结论仅限这个候选表和给定的双向匹配语义。上界有 372 行、4,414 个状态出现和 1,116 条边。[固定窗口实例](lean/DirectWindow.lean)的 master_selection、master_minimal、master_bound、master_attains 已在专属 Colab 严格[编译](verification/compact-progress8.log)。
- [选择与覆盖桥](lean/CompactSelection.lean)选择前 41 域去掉第 3、8 项（从零编号），在所选域和头均被覆盖的条件下推出任意奇长三字母词的覆盖。词 1131132 见证 354 严格包含于 2762。[内核输出](verification/compact-selection2.log)已通过。[单列轮廓](lean/CompactProfiles.lean)利用列名和单文字子句证明任一轮廓接受就能覆盖，未导入相减批次，[内核输出](verification/compact-profiles.log)已通过。上述检查只用 propext、Classical.choice、Quot.sound 的子集。尚缺从 39 个域到这些轮廓之并的独立包含证书。

### 22:49 UTC　直接域的有限循环证明与独立复算

- [数学说明](docs/compact.md)给出对词长同时归纳的证明。专属 Colab 的[失败后缀搜索](scripts/direct_refine.cpp)闭合 39 个所选直接域，原有 21,255 行和 257,084 次右状态出现。[反向收缩](verification/compact-trim1.log)保留 18,116 行和 204,913 次右状态出现，起点出现数从 898 降为 445，共 214 个不同起点。最大宽度 39。最大域为第 33 域，3,215 行。
- [复现说明](notes/compact-reproduction.md)记录输入、布局和命令。[独立程序](scripts/check_profiles.py)直接读取主机数据与 Lean 常量，[复算](verification/compact-profile-review2.log)核对 47,597 条活边、6,751 条死边及 497,374 次来源匹配。拒绝 261 次破坏，包括 27 次内部行合法下标错配。另 12 个域宽度为一。
- [通用定理](lean/ProfileCover.lean)、[大窗口](lean/CompactWindow.lean)、[起点桥接](lean/CompactBridge.lean)均已严格编译。每域另加一行死状态，39 个单域模块共 171 个分块均在专属环境通过内核检查。最初聚合使用了不存在的 IsEmpty.forall_iff，已在[生成器](scripts/emit_profiles.py)及生成稿中换成显式空表消去。更新的 40 个生成稿已和远端重生结果逐一比对，[清单](verification/compact-generated.txt)摘要 bafa8cb58ea4959bafa3b7c335012dec075f0b492d5a2d8d818b5aa0c791364f。完整构建和空环境重放仍需另验。

## 2026-12-29

### 00:09 UTC　三带精确逆扫、来源唯一性与 4 号头最优性

- [三带证明](docs/peak.md)中 exact_walk、exact_peak、Suffix.prune 与 barrier_cost 均已通过本地及固定版 Lean 检查，见[重构与最高步](verification/cost-peak-proof.log)及[预算](verification/cost-peak-budget.log)。
- [来源分离](lean/SourceSeparation.lean)对端点 11 和 12 分别使用 29 和 18 个状态。前者 25 个混合状态中有 9 个双向同头，后者 14 个混合状态均单向唯一。[唯一性定理](lean/SourceUnique.lean)与[代价接口](lean/CostLocal.lean)不要求第 50 步残余。[第 4 号头](lean/CostFour.lean)的动作及轮廓统一常数均恰为 15，见[固定版输出](verification/cost-four.log)。
- [复现实验](notes/cost-reproduction.md)记录 46,879 个见证、邻域及矩形实验。邻域内 69 个代价 15 的词全属 4 号头，3 个长 141，66 个长 143。[首批矩形复验](verification/cost-rect-partial.log)表明固定分解的高价轮廓无法直接充当动作下界。其余三个头的最优性尚未证明。

### 00:16 UTC　三带拒绝检查器

- [逐行证明](lean/CoordPeakCheck.lean)从压缩索引表推出任意词的动作代价下界。[生成器](scripts/emit_peak.py)在 12321 上给出 [198 行](lean/PeakFive.lean)，[内核](lean/PeakFiveAudit.lean)得最长 20 步、最小代价 4，并拒绝七类破坏。三模块本地与[固定版](verification/cost-five-remote.log)均严格通过，远端退出码 0。未把这个小词的检查替代长词五个位面证书。

### 00:29 UTC　固定角色表上的规范实现

- [后缀归纳](lean/CoordRoles.lean)与[稿本接口](lean/CoordRoleBridge.lean)证明，固定目标及角色表时，可行则存在唯一逐位最大高度向量，规范化幂等并保持代价。见[推导](docs/peak.md)、[固定版核心](verification/cost-roles-remote.log)、[固定版桥接](verification/cost-role-bridge-remote.log)。尚未据此证明其他头的统一最优界。

### 01:13 UTC　序数层替换与矩形实验

- [推导](docs/ordinal.md)与[复现](notes/ordinal-reproduction.md)记录间隔投影、区间秩、加权乘积、统一良基归纳及正轮次的精确分叉边界。正长度 m 的乘积秩充分界降至 N·k+R·m。禁用 Rango、Ordinales、Iteracion、Propagacion 后，Sistemas、Negativo、Numeracion 的 70 模块闭包[通过](verification/rank-receipt.log)，34 项新编译。此处仍用固定稿本的编码和上层论证。
- [矩形实验](notes/cost-reproduction.md)共 111 个候选，40 个截断。71 行、69 个不同词均已完成双向求解、动作重放和独立 Python 低预算排除，见[日志](verification/rect/revrectall.log)。实际代价 5 至 9，尚未证明头 5、8、10 的统一最优界。

## 2026-12-31

### 06:11 UTC　分层坏染色、连续红区间的最佳长度和无向边桥接

- [推导](docs/ordinal.md)与[试编译记录](notes/ordinal-reproduction.md)给出可数非候选指数的坏染色。任意满序型副本的任意尾部中，极限指数 a 可同时保证每种长度 t<ω^a 的连续红区间。后继指数 d+1（d≥2）可保证的最佳长度为 ω^d+1。再多一个点的上界适用于每个尾部都有蓝边的任意染色。
- [独立边接口](lean/OrdinalEdge.lean)证明存在 BadAt 染色等价于题面 Ramsey 性质失败，无须可数性。edge_necessary 经分层构造直接得到可数情形的必要条件。[核对](verification/layers-trials31.log)共 8 个模块 18 项公理输出，均只涉及三项标准公理。固定稿的序数编码、模式实例和正规形换算仍在使用。本条未计入正向重建或新闭包的空环境重放。

### 06:47 UTC　逐行稀疏性与三次幂

- [证明](docs/ordinal.md)及 [Lean](lean/OrdinalCube.lean) 表明 ω³ 上无蓝三角的逐行有限蓝后邻点染色必有红 ω³。反方向 [四坐标](lean/OrdinalQuad.lean) 给出对 a≥2 的可数 ω^(a+1+1) 的有限蓝后邻点坏染色。简单商分组推广有反例。
- [同一染色](lean/OrdinalOptimal.lean) 可在任意满序型副本避开任意预给有限集并达到所有允许长度。[交织](lean/OrdinalForward.lean) 给出非候选 ω^γ 指数的有限蓝后邻点。[回执](verification/cube-trials31.log) 为 15 个模块的严格试编译。early31 的 88 模块构建已通过，未含四坐标及三次幂。联合重放另计。

### 06:50 UTC　有限指数精确分界

[finite_split](lean/OrdinalFinite.lean) 对自然数 n≥3 证明 ForwardBad n 当且仅当 n≥4。其必要方向使用逐行三次幂定理，充分方向使用四坐标构造。[严格试编译回执](verification/finite-trials31.log) 累计 16 个模块、29 个公理输出。此处对 n<3 未使用正向分类。

### 07:02 UTC　三次幂的标准诱导副本

- [规范化](lean/CubeCanonical.lean) 和 [等价判据](lean/CubeUniversal.lean) 在固定版 Lean 严格试编译通过。任意无蓝三角的 ω³ 染色坏，当且仅当每个满序型副本都含固定的 xxyxyy 诱导染色。见[推导](docs/ordinal.md)及[18 模块 34 项公理回执](verification/canonical-trials31.log)。
- [拓扑排序与穷举](scripts/canonical_cube.py) 交叉核对到宽度四。三次幂的十四型仅一型不能同型成三角。四次幂的实验限制于标号互异的尾路径，未作一般分类。

### 07:10 UTC　有限交与可数族的边界

[有限交](lean/CubeMeet.lean)和[可数同时规范化](lean/CubeCountable.lean)在固定版 Lean 严格试编译通过。[记录](verification/count-trials31.log)累计 23 个模块 45 项公理输出。对 ω³ 的非空有限个坏染色，交仍坏。可数递减交可以为空，但同一副本上各染色从预先给定的块起服从同一标准关系，见[证明](docs/ordinal.md)。联合构建仍须另验。

### 07:15 UTC　两个不交坏染色的精确分界

[四坐标第二色](lean/QuadPair.lean)与[分界](lean/CubeBoundary.lean)通过严格[试编译](verification/apart31c.log)。对自然数 n≥3，ωⁿ 上有两个不交坏染色当且仅当 n≥4。充分方向甚至给出两个每点有限蓝后邻的例子。累计 [25 模块 50 项](verification/apart-trials31.log)。[四元交织](scripts/quad_prefix.py)检查了全部共同前缀长度，49 型中 20 型左端最后，18 型有同型三角，其余两型有混合三角。见[实验](verification/quad-prefix31.log)。

### 07:21 UTC　四次幂的两个不交稀疏坏染色最优

[exact_two](lean/QuadExact.lean) 和 [forward_three](lean/QuadBound.lean) 均已通过专属 Lean 严格试编译。逐行有限时三个坏染色必有两个共享一条蓝边，两个不交的例子满足更强的每点有限蓝后邻点。[累计核对](verification/quad-exact-trials31.log) 30 个模块、60 项公理输出。上界没有推广到任意坏染色。联合构建仍在正向分支。

### 07:27 UTC　一般有限次幂的计数与三点循环判据

[纸面证明](docs/finite-packing.md)给出任意 n≥1 时两两不交坏染色的最大个数及逐行有限版本。n=4 时分别为 9、2，n=5 时为 54、18。[独立交叉检查](verification/finite-formula31.log)覆盖宽度 1 至 7。[三点循环判据](lean/PackTriangle.lean)已在本地及固定版通过，覆盖任意有限宽度，完整计数式尚未 Lean 化。正向局部构建到第 172/267 模块，尚未结束。

### 16:08 UTC　延迟上界更新与四个三点反例

[RecordGap](lean/RecordGap.lean)、[RecordColour](lean/RecordColour.lean) 仅用 Std，从 ω² 网格证明可先定晚于任给时刻的更新，再在任意截止时刻之后选点，期间不再更新。此性质给出无三角形、命中两级丰富集及有限蓝后邻点。[固定版原生检查](verification/recheck592/record-std-remote.log)通过。[三点反例](lean/RecordMutations.lean)另在本地核验。独立程序比较 9,192 个枚举序列、434,473 个截止点和 3,200 个有限图，见[日志](verification/recheck592/check-record.log)。[四个删项反例](verification/recheck592/small-mutations.log)只针对简化规则。序数应用与联合重放仍在验证，分见 [数学记录](COORD_A.md) 和 [验证记录](COORD_B.md)。

## 2027-01-01　10:39 UTC　三条异长带与显式最坏词族

[构造](lean/RayWords.lean)、[计数](lean/RayCount.lean)、[下界](lean/RayJoint.lean)和[合并定理](lean/RaySharp.lean)已通过固定版 Lean 4.34.1 的 51 模块构建。任意三条 Family 轨迹对应的最大合法动作数等于补边总长减 18。对每个自然数 n，显式子族 batch n 中恰有 F_(2n+1) 个不同的长度 141+2n 的词，F₀=0、F₁=1。每个词的最小代价为 15，双阈值共同角色表存在当且仅当预算至少 15。未断言这些词穷尽该长度所有最坏词。三批 a,b,c 中任意各取一个词，最大动作数为 417+2(a+b+c)。[独立程序](scripts/check_trio592.py)通过 [377 个词的轨迹与计数检查](verification/trio592/independent.log)，没有独立搜索最优代价。

[原生证明日志](verification/finish592/receipts/finish592/raylean06/RaySharp.log)和[构建摘要](verification/tile592/status05.log)已取回。空环境双重放完成的是旧 RayExact 42 项。新 RaySharp 的 rayfresh02 待终态回执。产品路线已验证全部 20 个底层 Chart，其中 17 个来源 Complete 已单独通过。新 [TileOrdinal](lean/TileOrdinal.lean) 未联合编译，尚缺来源头 7、8、9、汇总和证明路径审计。上轮分类仍以本文件开头固定稿本及 PhasePositive 路径为准。
