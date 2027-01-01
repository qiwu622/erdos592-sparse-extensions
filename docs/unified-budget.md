# 任意逐点预算的完整分界与统一见证

## 结论和依赖

固定可数序数 \(a\)，记 \(\alpha=\omega^a\)。在 \([0,\alpha)\) 上按从小到大的顺序记边。
给定任意 \(g:\alpha\to\mathbb N\)，令 \(R_g(a)\) 表示把题面限制为每点 \(x\)
至多有 \(g(x)\) 个蓝后邻点。没有单调性要求，允许 \(g^{-1}(0)\) 为无限集。
“坏”表示无蓝三角且无全红 \(\alpha\) 副本。\(F(a)\) 表示存在每点只有有限个蓝后邻点的坏图。
称 \(S\) 达到秩 \(b\) 是指 \(\operatorname{otp}(S)\ge\omega^b\)。这是一个下界。

记 \(L_m(g)=\{x<\alpha:g(x)\le m\}\)。使用下列三个条件。

* \(L(a,g)\) 表示存在 \(b<a\)，使对每个 \(m\)，\(L_m(g)\) 都达不到秩 \(b\)。
* 对 \(a=d+1\)，唯一写 \(x=\omega^d i+r\)，其中 \(i<\omega,\ r<\omega^d\)。
  称第 \(i\) 行合格，若对每个 \(b<d\)、每个 \(l<\omega^d\)，存在 \(v<\omega^d\)
  和 \(m<\omega\)，使该行满足 \(l<r<v,\ g(x)\le m\) 的点达到秩 \(b\)。
  \(W(d,g)\) 表示合格行无界。\(v,m\) 均可依赖 \(i,b,l\)。
* \(D(a,g)\) 表示 \(a\) 为非零极限且 \(L(a,g)\)，或 \(a=d+1,\ d>2\) 且 \(\neg W(d,g)\)。

[统一归约](../lean/BudgetUniform.lean)给出
\[
   \boxed{\quad \neg R_g(a)\ \longleftrightarrow\ F(a)\land D(a,g).\quad} \tag{1}
\]
特别地，\(a=0,1,2,3\) 时所有预算都给出肯定答案。若 \(a=d+1,\ d>2\)，
[后继判据](../lean/BudgetSuccessor.lean)直接给出 \(R_g(a)\leftrightarrow W(d,g)\)。
这两条均无需候选指数的正向覆盖。由 \(\neg{\rm Classified}(a)\land D(a,g)\)
构造反例也无需该覆盖，见 \(\texttt{budget_counterexample}\)。

最后才代入 [forward_classification](../lean/RecordClassification.lean)
中的 \(F(a)\leftrightarrow\neg{\rm Classified}(a)\land a\ne3\)。
因为 \(D(3,g)\) 恒假，[完整分类入口](../lean/BudgetComplete.lean)为
\[
 R_g(a)\ \longleftrightarrow\ {\rm Classified}(a)\ \lor\ \neg D(a,g).
 \tag{2}
\]
这里的 \({\rm Classified}\) 沿用[固定稿本与版本说明](../PROGRESS.md)。
对 \(a=\omega^{\omega^x+\omega^y+\omega^z}, x\ge y\ge z\)，
它要求 \(x,y,z\) 分别为零或满足 \(\omega^t=t\)。
式 (2) 在候选指数上使用了稿本正向证明。本研究没有消除原题的这项依赖。
式 (1) 的有限后邻条件在 \(a=3\) 产生真正的例外，不能直接删掉。

## 统一图定理

[universal_exists 与 universal_test](../lean/BudgetUniversal.lean)把存在量词移到所有预算和编号之前。
对每个可数 \(a\)，存在一张固定的无三角、每点只有有限个后邻点的图 \(C\)，使
\[
 \forall g\ \forall\text{单射 }t:\alpha\to\mathbb N,\quad
 C\cap\{(x,y):t(y)<g(x)\}\ \text{坏}
 \quad\longleftrightarrow\quad\neg R_g(a).
 \tag{3}
\]
若无可行坏预算，可取空图。更一般地，凡 \(\neg R_g(a)\)，
对每个保留关系 \(H\)，若
\[
  \forall y<\alpha\ \exists b_y<\omega\ \forall x<y,\quad
  g(x)>b_y\ \Longrightarrow\ H(x,y),
 \tag{4}
\]
则 \(C\cap H\) 仍然坏。式 (4) 允许删去一列内无限多条边，甚至允许各列界任意变化。
\(C\cap H\) 未必受 \(g\) 约束。式 (3) 的单射条件保证该截法确实满足预算。

以下先证明式 (1) 并在反向固定枚举与图，再证明 (3)、(4)。
序数坐标与题面无向边定义的转换见 [budget_edges_iff](../lean/BudgetEdges.lean)。

## 两个秩事实

用到 \(\omega^b\) 的有限分割性质，即一个达到秩 \(b\) 的集合分成有限类，至少一类仍达到秩 \(b\)。
若 \(s:S\to\mathbb N\) 非降且每层达不到秩 \(b>0\)，则 \(S\) 达到秩 \(b\)
当且仅当对每个 \(c<b\)，任意靠后的层也能找到达到秩 \(c\) 的一层。
必要性是先去掉有限层，再从秩 \(c+1\) 取一段秩 \(c\) 的层内块。
若每层的序型都小于 \(\omega^c\)，有限层之和小于 \(\omega^c\)，
其可数和至多 \(\omega^c\)，与秩 \(c+1\) 矛盾。
充分性是对任意 \(c<b\) 和有限 \(n\) 依次选 \(n\) 层，取序型下界的上确界。
见 [high_from_tail 与 tail_from_high](../lean/BudgetScales.lean)。

固定一份枚举 \(e:\omega\to\alpha\) 和满足 \(e(c(x))=x\) 的单射编号 \(c\)。
令 \(s(r)\) 是枚举首次落入 \([r,\omega^d)\) 的时刻。它非降，每层余数都有严格小于 \(\omega^d\)
的共同上界。用 \(s(r)\) 把每行分成格。任意满足上述两种性质的分段都可以。
若 \(d>0\)，第 \(i\) 行合格恰好意味着
\[
 \forall b<d\ \forall n\ \exists j>n\ \exists m,\quad
 \{x\in\text{第 }(i,j)\text{ 格}:g(x)\le m\}\text{ 达到秩 } b. \tag{5}
\]
一向取 \(s(l)>n\)，在有界区间只出现有限个格号，应用有限分割。
另一向选 \(j>s(l)\)，再取 \(s(v)>j\)。若只要求每层达不到秩 \(d\)，
非降性也迫使每层有界，否则该层含最终段。见 [stretch_iff](../lean/BudgetBands.lean)。

## 后继正向证明

设 \(d>2\) 且 \(W(d,g)\)。选递增行序列，在每行用 (5) 选严格递增的格序列。
取正秩 \(b_j<d\) 非降，最终不小于每个 \(b<d\)。这包括后继 \(d\) 时取常数前驱。
重编号后，第 \((i,j)\) 格有一个达到秩 \(b_j\) 且预算有界于 \(m_{ij}\) 的集合。
有限诱导图逆序贪心染色，再由有限初段稳定得到整格 \(m_{ij}+1\) 色正常着色。
取一个仍达到秩 \(b_j\) 的色类 \(A_{ij}\)。见 [Capped.red](../lean/OrdinalBudgetBound.lean)。

**行内。** 固定一行。首格后邻数界为 \(m\) 时，把余格分为 \(m+1\) 组无限格。
首格每点打不到至少一组。取同一漏组且保持秩的子集，剩下只沿这一组向下递推。
这样得到内部独立的行 \(B_i\)，有无界多个 \(j\) 仍在 \(A_{ij}\) 内保留秩 \(b_j\)。
称满足这一条件的行内子集为“大”。二分大集，总有一侧仍大。
参考 [blocks](../lean/BudgetFusion.lean) 和 [Table.extract](../lean/BudgetArray.lean)。

**可数任务。** 一个正秩 \(b\) 的副本 \(u:\omega^b\hookrightarrow S\) 给出可数个取点要求。
对每个 \(\xi<\omega^b\)，要求命中 \(\{u(\xi+k):k<\omega\}\)。
每项有任意大编号的候选。满足全部要求即在每个 \(\omega\) 块内保留无界多个点，
逐块取递增子列得到同秩副本。对一行的无界多个格合并这些任务，命中全部即保持行大。
任务可以重叠。给定任意有限组数，把“任务、组号、最低编号”三元组单射编码到自然数。
按编码依次取超过界且尚未使用的代表，分给指定组，其余点任意放置。
于是各组对每项仍有任意大编号的候选。见 [jobs](../lean/BudgetRankJobs.lean)
和 [split_available](../lean/BudgetJobs.lean)。

**同时处理所有后行。** 固定当前大源行 \(A\)，按编号逐点决定是否连向目标 \(y\)。
每一步把上一步的大子集二分，保留仍大的一侧。令 \(Z\) 为决定连向的点集。
任意两个 \(Z\) 中的点有共同的蓝前邻，取完成两个决定后的任意源点即可。
无蓝三角保证 \(Z\) 独立。对 \(Z\) 外任意有限点表，也有大源子集同时避开该表。
此处只用有限步，见 [Scheme.common](../lean/BudgetRectangle.lean)。

若已有独立集在无界多行内大，则结束。否则 \(Z\) 在足够靠后的每行都不大。
在这些后行各自删掉 \(Z\)，分别保持大，取它们的任务表并合并。
到第 \(n\) 步，先在剩余目标中选一点完成第 \(n\) 项，再取大源子集避开所有已选点。
在此子集中固定一个序号 \(j\ge n\)、仍达标的源格，设其度数界为 \(m\)。
把剩余目标分为 \(m+1\) 组，各组保留全部任务的无界供给。取源格一个仍达标的同漏组子集，
以后只沿漏组继续。所有留下的源格子集之并是一整条大源行，与全部已选目标、将选目标均无边。
每条后行的目标仍大。迭代时固定本轮源行，再把后行所得的大子集当作下一轮输入，
每条最终保留的行只在有限多轮中被缩小。见 [Scheme.rows](../lean/BudgetRows.lean)
与 [Table.fuse](../lean/BudgetArray.lean)。用两次秩事实得并集达到秩 \(d+1\)。
[后继正向入口](../lean/BudgetGridRed.lean)给出这一应用。
