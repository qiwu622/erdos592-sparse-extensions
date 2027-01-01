# 任意逐点预算与极限指数

设 \(a\) 为可数序数，\(\alpha=\omega^a\)。给定任意函数
\(g:\alpha\to\mathbb N\)，无须单调，零集也可无限。沿用[题面定义](../lean/BudgetEdges.lean)，
\(R_g(a)\) 表示每个满足预算的二染色有红色满副本或蓝三角。
预算指每个 \(x\) 只有至多 \(g(x)\) 个比它大的蓝邻点。记
\(L_d=\{x<\alpha:g(x)\le d\}\)。称 \(S\) 达到秩 \(b\)，若它含有序型 \(\omega^b\)
的子集，形式定义是 [Alta](../lean/OrdinalRank.lean)，与序型的等价见 [ordinal_rank_iff](../lean/OrdinalCopies.lean)。

## 结论

若 \(a=\omega^\gamma\)，\(\gamma>0\)，则

\[
 R_g(a)\quad\Longleftrightarrow\quad
 P(a)\quad\lor\quad
 \forall b<a\ \exists d\in\mathbb N\quad \operatorname{otp}(L_d)\ge\omega^b .
\]

这里 \(P(a)\) 是[固定稿本分类谓词](../lean/Problem592Statement.lean)。第二项等价于
\(\sup_d\operatorname{otp}(L_d)=\omega^a\)。其否定记作
\(\operatorname{LowRank}(a,g)\)，即存在同一个 \(b<a\) 使各 \(L_d\) 都达不到秩 \(b\)。
在三项问题中，\(\gamma=\omega^x+\omega^y+\omega^z\)，\(x\ge y\ge z\)，
第一项是每个 \(t\in\{x,y,z\}\) 满足 \(t=0\) 或 \(\omega^t=t\)。

[limit_budget](../lean/BudgetCofinal.lean) 先证明一个无须正向分类的等价式。
对任意非零可数极限 \(a\)，若对每个 \(b<a\) 有 \(b+a=a\)，
则 \(\neg R_g(a)\) 等价于存在有限后邻坏染色且 \(\operatorname{LowRank}(a,g)\)。
再由 [forward_classification](../lean/RecordClassification.lean) 得出上面的公式，因为 \(a\ge\omega>3\)。
[三项入口](../lean/BudgetThree.lean) 使用这一分类。它在候选指数上的正向论证依赖固定稿本。
原问题没有指定预算，去掉预算限制后仍需原来的分类证明。

## 一、按共同秩界删边

假设 \(0<b\)、\(b+a=a\)。设 \(C\) 为任意有限后邻坏染色。删去蓝边集 \(D\)，要求
对每个 \(y<\alpha\)，\(\{x<y:xy\in D\}\) 达不到秩 \(b\)。则剩余蓝边仍构成坏染色。

任取满副本 \(U\)。利用 \(\omega^b\cdot\omega^a=\omega^{b+a}=\omega^a\)，
把副本按顺序分为 \(\omega^a\) 个型为 \(\omega^b\) 的块。可数性允许给块单射编号，
按自然数时刻逐个处理。每到一块，从中取一点，避开与所有此前所取点相邻的删边。
一个已选点的前方禁区达不到秩 \(b\)，后方禁区有限，也达不到秩 \(b\)。
有限个这类禁区的并仍达不到秩 \(b\)，由 \(\omega^b\) 的有限分割性质即得。
因此每一步都能执行。所取点按原块顺序组成满副本，内部没有 \(D\) 边。
原图的命中性给出一条保留的蓝边。删边不会增加三角形。

取单射 \(c:\alpha\to\mathbb N\)，只保留 \(c(y)<g(x)\) 的蓝边。
每列删去的左端点都在 \(L_{c(y)}\) 内，因而符合条件。
\(b=0\) 不可能见证 LowRank，因为 \(L_{g(0)}\) 含点 0。
每个左点至多保留 \(g(x)\) 个后邻点。形式化见
[split_power、rank_preserve 和 BadAt.rank_cut](../lean/BudgetRankCut.lean)，
其中可数排程只用 [BudgetFusion.transversal](../lean/BudgetFusion.lean)。

## 二、共尾次水平集强制满秩独立集

本节只要求 \(a\) 是非零可数极限，既不用 \(b+a=a\)，也不用无蓝三角。
设 \(\forall b<a\ \exists d\ \operatorname{otp}(L_d)\ge\omega^b\)。
给定下端点 \(l<\alpha\) 和目标秩 \(b<a\)，可取 \(b\le k<a\)
使 \(l<\omega^k\)，且 \(k+1<a\)。取 \(L_d\) 中按序排开的两个秩 \(k\) 块。
前块去掉 \([0,l)\) 仍有秩 \(k\)。从后块取一点 \(z\)，则 \(l<z<\alpha\)，
在 \([l,z)\cap L_d\) 中已达到秩 \(b\)。

选非降共尾序列 \(h_i<a\)，重复上述步骤得到严格分离的块，分别达到秩 \(h_i\)，
预算分别有界于 \(d_i\)。每块按 [Capped.red](../lean/OrdinalBudgetBound.lean)
取同秩独立集 \(S_i\)。具体地，块内每点的后邻数至多 \(d_i\)，有限诱导图可以从大到小用
\(d_i+1\) 色正常着色。对可数个点逐次稳定有限初段着色，即得整块的正常着色。
有限分割性质给出同秩色类。

还要一次性消去不同块之间的边。维护严格递增的无限候选块序列，固定首块 \(S_i\)。
把余下的块按它们在序列中的位置模 \(d_i+1\) 分成无限的 \(d_i+1\) 组。
对 \(S_i\) 每点，把它标为一个它完全打不到的组。这样的组存在，因为每点只有至多
\(d_i\) 个后邻点，各块又不交。保留一个仍有秩 \(h_i\) 的标号类，后面只在该标号所指的组里继续。
已保留的子块和所有以后保留的子块都没有蓝边。无限次选取后，原下标严格递增，
保留的秩仍共尾于 \(a\)，并集即有秩 \(a\)。

原生证明 [BudgetFusion.blocks](../lean/BudgetFusion.lean) 实际保证每个保留子块
与以后所选的整个原块之间都没有向前的边。序数应用在
[Capped.cofinal_red](../lean/BudgetCofinal.lean)。

## 三、量词和例子

* 取枚举 \(e:\mathbb N\to\alpha\)，令 \(g(x)\) 为首个使 \(x\le e(n)\) 的时刻。
  各次水平集只是有界初段，却共尾达到所有较小秩。满足预算的任何图都有满独立集。
  因而逐个排除满秩次水平集不足以推出有预算坏染色。
* 在不满足分类的不可分解极限指数上，可以把某个固定真初段的预算全部设为零，
  其余点用任意单射编号。初段和任意有限集的并受共同的较小幂严格控制，故仍有预算坏染色。
* 第二节的必要性对可分解极限也成立。第一节用到的吸收等式若只在部分较小指数上成立，
  仍可用任一满足该等式的共同秩界实施删边。这里未由此推出全部可分解极限的充要条件。

## 核验边界

原生模块仅用 Std。序数桥接按远端 Lean 4.34.1 的隔离环境核验。
[独立程序](../scripts/check_bridge592.py) 检查有限的分组、排程和图，没有把有限规模当成极限证明。
原始回执保存在 [bridge592](../verification/bridge592/)，各阶段以 [进度](../PROGRESS.md) 的实测记录为准。
