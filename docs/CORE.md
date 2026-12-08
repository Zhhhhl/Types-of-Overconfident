# 三种过度自信、随机占优与胜率

设 $P$ 为真实概率测度，$X$ 是自己的真实表现，$B$ 是对手或参照群体的真实表现。有了同一概率空间上的主观信念变量，我们可以把均值、相对均值和离散度分别比较。[概率、矩和随机序定义](../Overconfidence/Basic.lean)

| 表现形式 | 经济含义 | Lean 入口 |
| --- | --- | --- |
| Overestimation | 对自身绝对表现的主观均值过高 | `Overestimation`、[`overestimation_shift_iff`](../Overconfidence/Estimation.lean) |
| Overplacement | 对自己相对于参照对象的表现差的主观均值过高。按百分位比较的定义另见同一位置模块 | `Overplacement`、[`perceivedGap`](../Overconfidence/Placement.lean) |
| Overprecision | 在同均值且矩存在的模型中，主观方差严格较小，且两边的一阶矩及中心二阶矩有限 | `Overprecision`、[`overprecision_contraction`](../Overconfidence/Precision.lean) |

## 从分布变化到随机占优

向上平移直接给出逐状态的不等式，因此得到一阶随机占优。对保均值收缩，令 $X_c=(1-c)\mu+cX$，其中 $\mu=E_P[X]$，$0\le c\le 1$。对任意满足可积条件的凸函数 $u$，先由凸性逐状态得到 $u(X_c)\le(1-c)u(\mu)+cu(X)$，再积分并应用 Jensen 不等式 $u(\mu)\le E_P[u(X)]$，得到 $E_P[u(X_c)]\le E_P[u(X)]$。对递增凹效用取负，即得收缩后的变量对递增凹效用弱优。[平移](../Overconfidence/Estimation.lean) · [`contraction_convexLE` 与 `ssd_contraction`](../Overconfidence/Precision.lean)

本库用递增凹效用序定义 SSD。两点例子刻画了保均值收缩时两个方向的 FSD 都可能失败，以及同均值、较低方差不足以推出 SSD 的情形。此外，下偏矩 $E_P[(t-X)_+^k]$ 以指定目标值及幂次度量下方损失，代码逐项比较这些矩。[反例](../Overconfidence/Counterexamples.lean) · [下偏矩](../Overconfidence/Risk.lean)

## 组合偏差怎样改变主观胜率

令 $R=X-B$ 为真实相对表现，$\mu=E_P[R]$，$a,b$ 为自身、对手表现的主观均值平移，$d=a-b$ 为主观优势的净平移，$c$ 为双方共用的离散度比例，$t$ 为获胜所需的相对表现。依次做三步。

1. **双方信念相减。** 共同尺度下，将真实相对表现的偏离量乘以 $c$，再加净平移，得到主观相对表现 $\mu+d+c(R-\mu)$。[`relative_combined`](../Overconfidence/Combination.lean)
2. **反解获胜条件。** 严格胜出意味着 $t<\mu+d+c(R-\mu)$。当 $c>0$，减去 $\mu+d$、除以 $c$，再加回 $\mu$，得到 $R>s$，其中 $s=\mu+(t-\mu-d)/c$。将 $s$ 与 $t$ 相减，得到 $s\le t\iff d\ge(1-c)(t-\mu)$。[`combined_win_iff`、`effectiveThreshold_le_iff`](../Overconfidence/Winning.lean)
3. **比较不同门槛的概率质量。** 若 $s\le t$，新增获胜者恰好满足 $s<R\le t$。严格改善恰好要求这段区间有正概率。右端等于 $t$ 的结果原本平局，因此仍可能贡献新增概率。[`winProb_lt_combined_iff_interval_pos`](../Overconfidence/WinningIntervals.lean)

$c=1$ 时只有净平移。$c=0$ 时主观相对表现恒为 $\mu+d$，严格胜率由它是否越过 $t$ 决定。这里比较的是同一模型下的主观与真实尾概率。[端点与可运行例子](../checks/Applications.lean)
