# 测量与实证文献：来源核对、证明和 Lean 对应

本文件只记录两篇文献的可形式化数学部分。实验命中率、回归系数、显著性以及“管理者实际上如何决策”属于经验事实；本项目没有把这些观察改写成无条件 Lean 定理。

## A. Soll & Klayman (2004)

**分类：** 判断与决策实验；区间过度精确的测量；偏差与噪声分离。

**发表信息：** Jack B. Soll and Joshua Klayman, *Overconfidence in Interval Estimates*, Journal of Experimental Psychology: Learning, Memory, and Cognition 30(2), 299–314. DOI [10.1037/0278-7393.30.2.299](https://doi.org/10.1037/0278-7393.30.2.299)。发表元数据及摘要由[作者所在大学 Duke 的记录](https://scholars.duke.edu/publication/799402)核对。

**实际读到的数学版本：** [作者 Jack Soll 在 ResearchGate 上传的 January 2003 预印本](https://www.researchgate.net/publication/8685888_Overconfidence_in_Interval_Estimates)。网页明确列出作者上传信息，正文首页日期为 January 2003；数学对应定位是该预印本 Appendix pp.27–28 的 Gamma Model，(A1)–(A5)。不能把这些页码当作已核对的最终刊版页码。

**本文值得学习的思路：** 区间命中率不足不能简单归因于一个固定的缩窄参数。作者将区间宽度的系统性偏差与随机波动分开，并利用宽度和命中的协方差提供额外识别信息。下面复核其协方差公式；不复制或重跑原文估计与实验。

### 数学对象和条件

- $W^*$：校准的理想区间宽度，跨题目可以变化。
- $z$：平均宽度比例；通常 $0<z<1$ 解释为系统性偏窄。
- $V$：围绕该比例的噪声，原文采用 $E[V]=0$。
- $W=W^*(z+V)$：报告宽度；作为宽度解释，还应满足 $W^*\ge0,z+V\ge0$。
- $H$：命中指标，取 0 或 1；协方差恒等式实际上对一般平方可积的 $H$ 也成立。
- 假设 $W^*$ 与联合变量 $(V,H)$ 独立。这比仅仅分别与 $V,H$ 两两独立更强，正好足以分离三重乘积的期望。
- Lean 显式要求 $W^*,V,H,W^*V$ 平方可积，防止把不存在的积分当作通常期望处理。

原文谈到 $H$ 不依赖理想宽度；形式化采用明确的概率独立性，不能仅从函数表达式中“不出现某个变量”推断独立。

### A1 到均值公式

$$
W=zW^*+W^*V.
$$

这是分配律。然后用积分线性性和独立性：

$$
E[W]=zE[W^*]+E[W^*V]
=zE[W^*]+E[W^*]E[V]
=(z+E[V])E[W^*].
$$

若 $E[V]=0$，就有 $E[W]=zE[W^*]$。对应 `reportedWidth_decomposition` 与 `reportedWidth_mean`。

### A2–A4：协方差识别公式

先从真正的中心化协方差积分推出通常恒等式：

$$
\operatorname{Cov}(W,H)=E[WH]-E[W]E[H].
$$

再展开第一项：

$$
E[WH]=zE[W^*H]+E[W^*VH].
$$

因为 $W^*$ 与 $(V,H)$ 独立，可测投影及乘积保持独立性，所以

$$
E[W^*H]=E[W^*]E[H],\qquad
E[W^*VH]=E[W^*]E[VH].
$$

将这些式子和前面的 $E[W]$ 代回：

$$
\begin{aligned}
\operatorname{Cov}(W,H)
&=zE[W^*]E[H]+E[W^*]E[VH]
 -(z+E[V])E[W^*]E[H]\\
&=E[W^*]\{E[VH]-E[V]E[H]\}\\
&=E[W^*]\operatorname{Cov}(V,H).
\end{aligned}
$$

对应 `covariance_identification`。它比原文的均值零陈述略一般：这个协方差等式本身不需要 $E[V]=0$。代码使用 Mathlib 的 `ProbabilityTheory.covariance`，不是把“协方差分解”作为模型字段。

### A5：可观测比值

再加上 $E[V]=0,z\ne0,E[W^*]\ne0$，两边除以 $E[W]=zE[W^*]$：

$$
\frac{\operatorname{Cov}(W,H)}{E[W]}
=\frac{E[W^*]\operatorname{Cov}(V,H)}{zE[W^*]}
=\frac{\operatorname{Cov}(H,V)}z.
$$

最后一步使用非零量消去及协方差对称性。对应 `normalized_covariance_identification`。

### 与本地 overprecision 的连接

这是基于论文测量思想新增的数学推论，不是原文的编号命题。令覆盖率

$$
C_X(L,U)=P(L\le X\le U).
$$

区间包含推出覆盖率不下降。如果同时将分布和区间都围绕 $\mu=E[X]$ 以正比例 $c$ 缩放，逐状态不等式等价，故

$$
C_{\mu+c(X-\mu)}\bigl(\mu+c(L-\mu),\mu+c(U-\mu)\bigr)=C_X(L,U).
$$

但实际分布保持为 $X$，只缩窄包含中心的报告区间时，真实覆盖率不增加。这把“主观分布内的概率校准”与“真实分布下的覆盖率”分开。

代码还定义真实的命中指标 $H(\omega)=\mathbf1\{L\le X(\omega)\le U\}$，并由可测指标函数积分证明 $E[H]=C_X(L,U)$。因此协方差公式中的一般 $H$ 可以实例化为实际命中变量；这种实例化仍须验证前面明确列出的独立性和矩条件。

| 对应部分 | Lean 声明 | 性质 |
|---|---|---|
| A1 | `reportedWidth`, `reportedWidth_decomposition` | 原文模型、代数展开 |
| 独立性分离 | `indep_width_noise`, `indep_width_hit`, `indep_width_noise_hit` | 明确联合独立性足以支持原文推导 |
| 均值步骤 | `reportedWidth_mean` | 原文推导的稍一般版本 |
| A4 | `covariance_identification` | 实际协方差积分恒等式 |
| A5 | `normalized_covariance_identification` | 原文识别比值 |
| 区间覆盖 | `coverage_mono`, `coverage_contraction`, `coverage_narrowed_le` | 新增桥梁推论 |
| 实际命中指标 | `hitIndicator`, `mean_hitIndicator_eq_coverage` | 指标函数期望等于覆盖概率 |

文件：`Overprecision/Literature/Measurement/SollKlayman2004.lean`。未形式化 Gamma 模型的数值反演、Monte Carlo 模拟、估计量一致性、识别唯一性、log 模型和实验统计结论。

## B. Ben-David, Graham & Harvey (2013)

**分类：** 管理者信念的实证测量；分位区间、隐含波动率与横截面标准化。

**版本：** Itzhak Ben-David, John R. Graham and Campbell R. Harvey, *Managerial Miscalibration*, Quarterly Journal of Economics 128(4), 1547–1584. [作者提供的最终发表版 PDF](https://people.duke.edu/~charvey/Research/Published_Papers/P110_Managerial_miscalibration.pdf)。实际核对 §II.B p.1553 Eq.(1)、§II.C p.1554、Appendix Table A.1 p.1578。

**本文值得学习的思路：** 让不同受访者预测同一对象，通过报告分位区间构建精确度指标，并单独衡量预期收益的乐观程度。横截面标准化后的指标是相对指标，不能只凭某人分数为正就认定其低估了真实风险。

### 原文测量定义与数值约定

设 $L=x(0.10),U=x(0.90)$，原文 Eq.(1) 定义

$$
\widehat\sigma=\frac{U-L}{z}.
$$

发表版采用 $z=2.65$。代码将这个常数精确表示为 $53/20$，但只把它当作论文的换算约定，**没有证明或宣称 2.65 是标准正态分布第90与第10百分位的精确距离**。一般定理保留任意正 $z$，可以替换成更精确的分位常数，而不改变证明。

### 位置与尺度怎样影响测量

共同平移两端：

$$
\frac{(U+a)-(L+a)}z=\frac{U-L}z.
$$

所以位置乐观与宽度精确度在这个指标上可以分开。围绕 $m$ 缩放两端：

$$
\begin{aligned}
\widehat\sigma_c
&=\frac{[m+c(U-m)]-[m+c(L-m)]}{z}\\
&=\frac{c(U-L)}z=c\widehat\sigma.
\end{aligned}
$$

若区间非退化、$z>0,0\le c<1$，则 $\widehat\sigma>0$，所以 $\widehat\sigma_c<\widehat\sigma$。这些是测量公式的严格代数推论，不是对任意主观分布的定理。

### 相对误校准分数

原文 §II.C 和附表的分数可写为

$$
M_i=\frac{\overline\sigma-\widehat\sigma_i}{s},\qquad s>0.
$$

因此

$$
M_i>M_j\iff\widehat\sigma_i<\widehat\sigma_j,
\qquad M_i>0\iff\widehat\sigma_i<\overline\sigma.
$$

这里 $\overline\sigma$ 是当日受访者的平均报告波动率，$s$ 是其横截面标准差。两者并非真实风险。对非空有限样本，若中心确实取样本均值，代码还证明 $\sum_i M_i=0$。这直接说明“相对分数”的含义：样本内有人高于中心，就必须由低于中心者平衡。

### 长期年化与已有方差模型

原文将 n 年平均收益的报告波动率乘以 $\sqrt n$ 年化。代码严格证明

$$
(\sqrt n\widehat\sigma)^2=n\widehat\sigma^2\quad(n\ge0).
$$

这里形式化的是原文采用的换算规则及其代数性质，未从一般相关时间序列推出这条年化规则。最后调用本地积分方差定理验证

$$
\operatorname{Var}(\mu+c(X-\mu))=c^2\operatorname{Var}(X).
$$

这与端点缩放的波动率公式一致；通常有限方差的解释另要求中心平方可积。它仍不证明问卷中的分位区间真实来自该仿射分布。

| 原文或推论 | Lean 对应 |
|---|---|
| Eq.(1) | `imputedVolatility`, `paperDivisor` |
| 宽度排序、平移和尺度性质 | `imputedVolatility_lt_iff`, `imputedVolatility_shift`, `imputedVolatility_rescale` |
| 严格缩窄效应 | `imputedVolatility_strict_contraction` |
| §II.C 的相对标准化 | `relativeMiscalibration`, `relativeMiscalibration_order`, `relativeMiscalibration_pos_iff` |
| 中心化的有限样本性质 | `sum_relativeMiscalibration` |
| §II.B 年化 | `annualizedVolatility`, `annualizedVariance` |
| 与本地概率模型连接 | `contraction_variance_bridge` |

文件：`Overprecision/Literature/Measurement/BenDavidGrahamHarvey2013.lean`。没有将论文中的具体覆盖频率、持续性、投资或债务回归结果当作数学定理，也没有运行原始数据复现。
