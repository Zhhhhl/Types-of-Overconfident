# 基准更可信，预测一定更准确吗？

一家机构想在成绩公布前预测某人的真实相对表现。预测者原本只能看到自己的有噪评分，后来机构还提供一个反映任务难度的基准。新信息确实有用，但如果预测者误以为基准极可靠，会扣掉过多的基准波动。下面比较的两个指标，一个看逐次预测是否准确，另一个看同一难度下是否系统高报或低报。

## 1. 每个符号代表什么

| 符号 | 含义 |
| --- | --- |
| $S,m,s$ | 共同任务成分、它的总体均值和方差。$S$ 高表示本次任务比平时容易 |
| $L_i,L_j,\ell$ | 自身与对手的个体表现成分，均值为零，方差各为 $\ell$ |
| $E,e$ | 自身信号的零均值噪声及其方差 |
| $\eta,n$ | 公开基准的零均值噪声及其真实方差 |
| $\hat n$ | 预测者相信的基准噪声方差。$\hat n<n$ 表示对这条信号的精确度估计过高 |
| $T=L_i-L_j$ | 要预测的真实相对表现。比分是 $(S+L_i)-(S+L_j)$，所以共同任务因素相消 |
| $Y=S+L_i+E$, $Q=S+\eta$ | 原有的自身信号、公开的任务基准 |
| $k,b$ | 预测规则 $f=k(Y-m)-b(Q-m)$ 的两个权重。$k$ 用来吸收自身信号，$b$ 用来扣除基准 |
| $R,B$ | $R=E[(f-T)^2]$ 为总体均方误差，$B=E[(E[f-T\mid S])^2]$ 为任务条件平均误差的平方期望 |

$S,L_i,L_j,E,\eta$ 相互独立且服从高斯分布。主观模型只把第五个分量的方差改成 $\hat n$。两种政策及按主观模型挑选的规则，最终都在同一个真实模型下评价。下面的严格比较假设 $s,\ell>0$，其余方差非负。`originalLaw_projection` 证明丢开第五个坐标后，前四个坐标的联合分布就是原有的 Moore–Healy 模型。

## 2. 从实际误差到两个损失

把 $Y,Q,T$ 代回 $f-T$，同类项收集后得到

$$
f-T=(k-b)(S-m)+(k-1)L_i+L_j+kE-b\eta .
$$

先平方再取期望。任取两个不同分量，独立性把乘积期望化成两个零均值的乘积，因此交叉项都消失。五个平方项是 $(k-b)^2s$、$(k-1)^2\ell$、$\ell$、$k^2e$ 和 $b^2n$。展开 $(k-1)^2$ 后，

$$
R_n(k,b)=2\ell-2\ell k+(\ell+e)k^2+s(k-b)^2+nb^2.
$$

改为**先给定任务 $S$ 再平均**时，四个独立的零均值分量消失，只留下 $(k-b)(S-m)$。将它平方并对 $S$ 积分得到 $B(k,b)=s(k-b)^2$。例如，同一难度下的个人误差可以一正一负而互相抵消，所以 $B$ 变小并不能决定逐次预测的 MSE。

[概率代码](../../Overprecision/NoisyBenchmark/Probability.lean)对应三个步骤。误差先写成五维线性组合，由 `placementRisk_eq` 用真实积分计算平方损失；`placementError_condExp_task` 证明给定任务状态时的均值；`taskBias_eq` 代入该几乎处处等式并计算平方积分。

## 3. 两边都重新优化，阈值从哪里来

记 $A=\ell+e$，$D=A+s$。只观察 $Y$ 时令 $b=0$，$k$ 的目标为 $2\ell-2\ell k+Dk^2$。平方配成 $D(k-\ell/D)^2$，因此最优权重为 $k_0=\ell/D$，风险记作 $R_0^* = R_n(k_0,0)$。

披露后先暂时固定 $b$。展开 $s(k-b)^2$，涉及 $k$ 的部分变成 $Dk^2-2(\ell+sb)k$，于是最佳 $k$ 为

$$
k(b)=\frac{\ell+sb}{D}.
$$

代回并与 $R_0^*$ 比较，常数项抵消。剩下

$$
R_n(k(b),b)-R_0^*=(\sigma+n)b^2-2\gamma b,
\qquad
\sigma=\frac{s(\ell+e)}{D},\quad \gamma=\frac{s\ell}{D}.
$$

$\sigma$ 是用 $Y$ 线性预测 $S$ 后，任务成分仍未解释的方差。$\gamma$ 则决定扣除基准能减少分差预测误差的程度。用主观方差 $\hat n$ 把后一式再配方，最优扣除权重为 $\hat b=\gamma/(\sigma+\hat n)$。代码中的 `risk_decomposition`、`reported_optimizer_slack` 和 `raw_and_disclosed_optimal` 分别证实这两次配方和两边的实际最优性。[优化代码](../../Overprecision/NoisyBenchmark/Disclosure.lean) · [联合模型入口](../../Overprecision/NoisyBenchmark.lean)

真实风险要重新使用 $n$。因为 $\gamma=(\sigma+\hat n)\hat b$，把上式中的 $-2\gamma\hat b$ 替换，得到

$$
R_n(k(\hat b),\hat b)-R_0^*
=\hat b^2(n-2\hat n-\sigma).
$$

$\hat b>0$，所以实际 MSE **严格变差当且仅当 $n>2\hat n+\sigma$**。等于阈值时两方案的 MSE 相同。若基准噪声完全判断正确，括号就是 $-n-\sigma<0$，披露会提高预测准确性。这个公式先在 `true_risk_gap_eq` 中做代数证明，再由 `disclosure_integral_gap` 接回真实平方积分。

与此同时，新任务载荷可以通分成

$$
k(\hat b)-\hat b
=k_0\,\frac{\hat n}{\sigma+\hat n}.
$$

由于 $\sigma>0$，载荷落在 $[0,k_0)$，平方并乘以 $s$ 后，$B$ 严格变小。阈值右侧的经济解释因此是，基准扣掉的共同偏差越多，仍有可能引入更多逐次波动。两条结果一起写在 `disclosure_tradeoff`。

## 4. 预测者有多自信，真实误差有多大

保持预测规则不动，风险多项式随基准噪声变化的只有 $nb^2$。因此同一报告的**真实 MSE 减去主观 MSE**恰为

$$
(n-\hat n)\hat b^2.
$$

这与上一节的差值有不同的参照对象。上一节将含基准方案与无基准方案比较。这里将同一报告放在两条概率定律下评价，量化预测者漏算的误差。即便误判尚且不足以让信息披露输给原方案，漏算的误差也已经为正。`disclosedRisk_actual_sub_reported` 给出真实积分版本。`calibration_order_under_noise_underestimate` 还证明，主观最优 MSE 严格低于如实使用基准的最优 MSE，后者又严格低于误判规则的实际 MSE。[校准代码](../../Overprecision/NoisyBenchmark/Calibration.lean)

取 $s=2,\ell=2,e=4,n=4,\hat n=1$。可算出 $\sigma=3/2$，所以真实噪声 $4$ 超过伤害阈值 $7/2$。误判规则用 $b=1/5,k=3/10$，各指标如下。`classroom_tradeoff` 用有理数运算核验表中的 MSE，以及无基准与误判规则的任务平方偏差。

| 报告与评价模型 | MSE | 任务条件平方偏差 |
| --- | ---: | ---: |
| 无基准，真实评价 | $7/2$ | $1/8$ |
| 低估噪声后使用基准，真实评价 | $88/25$ | $1/50$ |
| 同一误判规则，按其主观模型评价 | $17/5$ | $1/50$ |
| 按准确噪声使用基准，真实评价 | $38/11$ | $8/121$ |

最后一行使用 $b=1/11$、$k=3/11$，所以 $B=2(3/11-1/11)^2=8/121$。`task_bias_falls_under_noise_underestimate` 给出一般比较。低估噪声时，任务平方偏差甚至会比**正确使用同一个基准**更小，尽管实际 MSE 更大。

这与原模型里低估**自身信号**噪声的效果不同。只有自身信号时，低估它的噪声提高了 $k$，让任务成分进入分差预测的比重增大，两个损失都上升。低估**任务基准**的噪声，则让预测者扣掉更多共同任务成分，使任务偏差下降。评估过度精确时，先问被高估的是哪一条信号的可靠程度。[原模型的 `noise_underestimate_worsens_both`](../../Overprecision/FeedbackDesign.lean)

## 5. 从方差误判到实际欠覆盖

设 $\hat R$ 为预测者自己算出的 MSE，$R$ 为同一预测规则的真实 MSE。选 $z>0$，例如把 $z$ 选为标准正态中央 90% 区间的端点。预测者以 $f$ 为中心、以 $z\sqrt{\hat R}$ 为半宽报告区间。分差落在区间内，等价于误差 $f-T$ 落在 $[-z\sqrt{\hat R},z\sqrt{\hat R}]$。

1. **先确认可用 MSE 作为方差。** 五维独立高斯变量的线性组合仍是高斯变量。中心化后误差均值为零，因此 $\mathrm{Var}(f-T)=E[(f-T)^2]$。`placementError_hasGaussianLaw`、`placementError_mean_zero`、`placementError_variance_eq_risk`。
2. **把实际区间标准化。** 在真实模型下除以 $\sqrt R$ 后，标准正态对应的半宽是 $z\sqrt{\hat R/R}$。前面的 MSE 结果给出 $\hat R<R$，所以这个半宽小于 $z$。`gaussian_centered_interval_standardize`。
3. **比较概率质量。** 标准正态在两个右端点之间有严格正的概率，因此实际覆盖率严格低于名义覆盖率。按主观模型标准化，则原区间确实回到 $[-z,z]$。`gaussian_nominal_undercoverage`、`disclosed_interval_undercoverage`。[高斯区间证明](../../Overprecision/NoisyBenchmark/Coverage.lean) · [实际预测规则的覆盖率定理](../../Overprecision/NoisyBenchmark.lean)

所以这里同时证明三件事。任务条件平均误差的平方减小，实际预测可能变差，主观声称的覆盖率也可能高于实际覆盖率。覆盖率定理在整个真实信息生成过程上取概率。下一篇覆盖率讲义进一步给定预测时观察到的两条信号。见[条件覆盖](conditional-overprecision.md)。

## 6. 文献关系与同伴基准

Healy–Moore 工作论文《Bayesian Overconfidence》§5.4.1 已经在自身有噪信号之外引入任务难度的有噪信号，并用高斯例子计算条件均值。Moore–Small（2007）的实验 2 曾向一组参与者提供历史受试者的平均成绩。这里的补充是改变对**基准噪声方差**的认知，在同一个真实概率模型下比较两边优化后的预测损失，得到可核验的阈值和反例。工作论文的双信号设定、2008 年刊文的勘误和本文的比较定理各有来源。[Healy–Moore §5.4.1](https://healy.econ.ohio-state.edu/papers/Healy_Moore-Overconfidence.pdf#page=31) · [Moore–Small 实验 2](https://faculty.wharton.upenn.edu/wp-content/uploads/2012/04/Moore-and-Small-2007.pdf#page=10) · [2008 年刊文与勘误讲解](../literature/notes/foundations_sources.md)

当均分包含直接对手时，基准误差与真实分差产生协方差。在相同样本人数下，这项协方差可能改变容易、困难任务上的平均偏差方向。见[同伴基准的比较](peer-benchmark.md)。

## 核对证明

在仓库根目录构建本篇模块，然后运行对应的公理检查。

```sh
lake build +Overprecision.NoisyBenchmark
lake env lean -DwarningAsError=true checks/NoisyBenchmarkAxioms.lean
```
