# 学习与反馈类：Merkle & Schreiber (2025)

核查日期：2026-11-17（新加坡时间）。

## 文献信息与选取范围

Christoph Merkle and Philipp Schreiber. **Learning to be overprecise**.
*Journal of Business Economics* 95, 467–497 (2025).
在线发表：2024-09-10。DOI：[10.1007/s11573-024-01203-w](https://doi.org/10.1007/s11573-024-01203-w)。
已读取期刊开放获取的 [全文 HTML](https://link.springer.com/article/10.1007/s11573-024-01203-w)。

论文用金融专业人士的预测区间研究反馈与过度精确的持续性。这里选取 **§3 的 H2 后讨论**，以及 **§4.2.1 的式 (4)**：命中后缩窄、未命中后加宽；若调整幅度对称，频繁命中会带来较多缩窄。原文还讨论 Bayesian 学习与自我归因等解释。本文件不证明其回归结果，也不把下面的固定幅度模型等同于完整 Bayesian 模型。

Lean 文件：`Overprecision/Literature/Learning/MerkleSchreiber2025.lean`。
命名空间：`Overprecision.Literature.Learning.MerkleSchreiber2025`。

## 模型身份与符号

以下是**针对原文文字机制的明确数学重构**，不是原文编号命题。固定一期及其此前信息后，假设当前区间宽度和两种调整幅度确定：

| 符号 | 含义 | 条件 |
|---|---|---|
| $P$ | 真实概率测度 | $P(\Omega)=1$ |
| $H$ | 原区间命中真实结果的事件 | 可测 |
| $q=P(H)$ | 真实命中概率 | Lean 用 `P.real H`，即有限测度的实数值 |
| $W$ | 当前区间宽度 | $W\ge a$ |
| $a$ | 命中后的缩窄幅度 | $a\ge0$，严格更新用 $a>0$ |
| $b$ | 未命中后的加宽幅度 | $b\ge0$ |
| $W'$ | 更新后区间宽度 | 命中时 $W-a$，未命中时 $W+b$ |
| $s$ | 对接回归式时使用的上一期横截面平均宽度 | 固定已知，$s>0$ |

固定幅度是额外建模限制。若真实调整量依赖状态，应以相应条件期望重新建模；不能把本文件的比率条件直接套用到所有更新规则。

## 从事件积分到平衡条件

首先在每个实际状态上定义

$$
\Delta W(\omega)=
\begin{cases}
-a,&\omega\in H,\\
b,&\omega\notin H,
\end{cases}
\qquad W'(\omega)=W+\Delta W(\omega).
$$

这分别对应 `widthChange` [MS1] 与 `nextWidth` [MS2]。
由于 $H$ 可测、$P$ 有限，两段常数可积，因此分段函数也可积：
`integrable_widthChange` [MS7]、`integrable_nextWidth` [MS8]。

将积分分为 $H$ 和 $H^c$：

$$
\begin{aligned}
E[\Delta W]
&=\int_H(-a)\,dP+\int_{H^c}b\,dP\\
&=-aP(H)+bP(H^c)\\
&=-aq+b(1-q).
\end{aligned}
$$

第一行使用可测分段积分；第二行计算常数的集合积分；第三行使用概率补集公式 $P(H^c)=1-P(H)$。Lean 中依次为 `integral_piecewise`、`setIntegral_const`、`probReal_compl_eq_one_sub`，最终 `ring` 整理。这是 `mean_widthChange` [MS9]。

由积分线性性，

$$
E[W']-W=E[\Delta W]=(1-q)b-qa.
$$

`mean_nextWidth_sub` [MS10] 把代数函数 `drift` 连接到实际随机变量的期望。

将含 $q$ 的项合并：

$$
\operatorname{drift}(q,a,b)=b-(a+b)q.
$$

若 $a+b>0$，则

$$
\operatorname{drift}(q,a,b)=0
\iff (a+b)q=b
\iff q=\frac b{a+b}.
$$

这对应 `drift_eq` [MS11]、`drift_zero_iff` [MS12]；同样的正分母条件给出

$$
\operatorname{drift}(q,a,b)<0\iff q>\frac b{a+b},
$$

对应 `drift_neg_iff` [MS13]。

## 对称调整为什么不支持90%的零漂移

设 $a=b>0$，则

$$
E[\Delta W]=(1-q)a-qa=a(1-2q).
$$

因此零漂移仅发生在 $q=1/2$，对应 [MS14]–[MS15]。
在90%命中率下：

$$
E[\Delta W]=\frac1{10}a-\frac9{10}a=-\frac45a<0.
$$

这对应 [MS16]–[MS17]。实际积分结论由 [MS19] 给出，而 [MS20]
还同时保留 $W\ge a$，证明各状态更新宽度非负，并且平均宽度严格缩小。

若希望在90%命中率处零漂移，就要使

$$
\frac1{10}b-\frac9{10}a=0
\iff b=9a.
$$

这对应 `ninety_zero_iff` [MS18]。经济解释是在这一固定加法更新规则中，未命中较少发生，因此每次未命中的扩张幅度必须更大，才能抵消频繁命中后的收缩。

## 与原文式 (4) 的直接代数对应

原文式 (4) 后明确说明：因变量是原始宽度差除以上一期横截面平均宽度。
记这一固定已知尺度为 $s>0$，并将其他控制项固定为零，则预测更新应写为

$$
\frac{\Delta W}{s}=\alpha+\beta\mathbf1_H.
$$

这里 $\alpha,\beta$ 处于标准化单位，不能直接当作原始宽度调整量。
标准化未命中扩张为 $\alpha$、命中收缩为 $-(\alpha+\beta)$，
`regression_drift` [MS21] 给出标准化漂移 $\alpha+q\beta$。
换回原始单位，需要将两种调整都乘以同一个尺度：

$$
a=-s(\alpha+\beta),\qquad b=s\alpha,
\qquad E[\Delta W]=s(\alpha+q\beta).
$$

要把这两项解释为非负的缩窄/加宽幅度，还需 $\alpha\ge0$、
$\alpha+\beta\le0$；严格方向使用相应严格不等式。
这些参数条件与原始宽度可行性 $W\ge a$ 分别承担不同作用。

`regression_drift_scaled` [MS23] 直接通过展开和整理证明这个等式。
`regression_drift_normalized` [MS24] 则在 $s\ne0$ 下合法除以 $s$，
恢复式 (4) 的标准化预测漂移：

$$
\frac{E[\Delta W]}{s}=\alpha+q\beta.
$$

这些公式是对预测更新规则的代数对应；没有证明控制变量贡献为零、
回归系数估计正确或残差具有任何条件均值性质。

两种标准化调整大小相同意味着

$$
-(\alpha+\beta)=\alpha\iff\beta=-2\alpha,
$$

对应 `regression_symmetry_iff` [MS22]。同乘正尺度 $s$ 后，原始单位的幅度对称条件也不变。

## 不能从这些定理推出什么

- 零漂移不等于随机过程收敛；未证明 $q_t\to1/2$ 或任何稳态分布。
- 区间加宽是否提高下一期覆盖率，需要中心、未来分布等条件；本文件没有默认这些条件。
- $b=9a$ 只对应固定加法规则，不能称为所有理性或 Bayesian 更新规则的必要条件。
- 实证的持续过度精确、自我归因解释及回归检验仍属于论文证据，不属于此处 Lean 证明的数学结论。

公开版构建和传递公理审计的核验入口见 [验证说明](../../VERIFICATION.md)。
