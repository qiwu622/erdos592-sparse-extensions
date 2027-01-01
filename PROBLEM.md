# Erdős Problem #592（悬赏 $1,000 — 可数序数 Ramsey 分划猜想）

## 1. 精确数学问题表述
确定所有满足序数分划关系
$$\omega^\beta \to (\omega^\beta, 3)^2$$
的可数序数 $\beta$（即对 $\alpha = \omega^\beta$，将完全图 $K_\alpha$ 的边任意红蓝二染色，必存在序型为 $\alpha$ 的全红子集，或全蓝三角形 $K_3$）。

## 2. 已有核心文献归约（直接在此基础上推进，避免重复造轮子）
1. **Specker (1957)**：$\beta = 2$（即 $\omega^2$）成立；$3 \le \beta < \omega$ 均不成立。
2. **Galvin & Larson (1974)**：若 $\beta \ge 3$ 且 $\omega^\beta \to (\omega^\beta, 3)^2$，则 $\beta$ 必为加法不可分解序数，即 $\beta = \omega^\gamma$（从而 $\alpha = \omega^{\omega^\gamma}$）。
3. **René Schipperus (1999 博士论文; *Countable partition ordinals*, Annals of Pure and Applied Logic 161 (2010), 1195–1215)**：
   将指数 $\gamma > 0$ 写成 Cantor 范式 $\gamma = \omega^{\delta_1} + \omega^{\delta_2} + \dots + \omega^{\delta_m}$（$\delta_1 \ge \delta_2 \ge \dots \ge \delta_m$）：
   - 当 $m \in \{1, 2\}$ 时：**成立**（$\omega^{\omega^\gamma} \to (\omega^{\omega^\gamma}, 3)^2$）；
   - 当 $m \ge 4$ 时：**不成立**（存在无蓝 $K_3$ 且无红 $\omega^{\omega^\gamma}$ 的二染色）；
   - **唯一悬而未决的核心残局（$m = 3$）**：当 $\gamma = \omega^{\delta_1} + \omega^{\delta_2} + \omega^{\delta_3}$ 恰由 **3 个加法不可分解项**组成时，哪些 $(\delta_1, \delta_2, \delta_3)$ 成立、哪些不成立？

## 3. 攻关路线建议
1. **文献与精确边界核查**：先通过网络检索与文献核对 Schipperus (2010) 与 Jean Larson 综述中对 $m=3$ 已解决的子情形与精确未决子情形（例如 $\gamma = 3 = 1+1+1$ vs 含 $\omega$-幂或 $\varepsilon$-数项的三元组），把未决边界精确列成形式化清单。
2. **有限化/截断树染色实验（Python / Colab SAT）**：将 $\omega^{\omega^\gamma}$ 上的无蓝 $K_3$ 染色转化为 Cantor 范式向量树上的约束满足问题，对截断高度测试 Schipperus 的 4 项反例障碍在 3 项下何时失效、何时可压缩成 3 项反例。
3. **双向推进 + Lean 4 形式化**：针对最简未决 $m=3$ 情形（如最小未决三元组），一面尝试构造显式无蓝 $K_3$ 坏染色（反证方向），一面尝试推广 Schipperus 的 $m=2$ 树融合正定理（正证方向），并将关键组合引理用原生 Lean 4 形式化验证。
