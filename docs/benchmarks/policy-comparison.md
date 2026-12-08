# 改中心、加宽区间，还是两者同时做

一个人看到自己的成绩信号和参照均分后，既要报「我预计领先对手多少分」，也要给出一个覆盖真实分差的预测区间。我们在同一真实概率律下考核两件事：区间能否在给定这两条信号后达到名义覆盖率，以及点预测平均错了多少（平方分数）。本节是项目对既有高斯模型的补充推导。下表中的条件概率和条件期望都是几乎处处意义下的等式。

| 纠偏方案 | 预测中心 | 对称区间半宽 | 条件覆盖 | 条件点预测 MSE |
| --- | --- | --- | --- | --- |
| 只改中心 | $f^*(Z)$ | $\hat a$ | $2\Phi(\hat a/\sqrt V)-1<q$ | $V$ |
| 只加宽，恰好达标 | $\hat f(Z)$ | $a^*(d_Z)$ | $q$ | $V+d_Z^2$ |
| 同时修正 | $f^*(Z)$ | $a_0=z\sqrt V$ | $q$ | $V$ |

## 1. 预测者看见什么，要预测什么

五个原始量相互独立且服从高斯分布。共同任务成分 $S$ 的均值为 $m$、方差为 $s$。自己和对手的个人成分 $L_i,L_j$ 均值为零，方差同为 $\ell$。私人信号噪声 $E$ 和公开参照的独立噪声 $U$ 均值为零，方差分别为 $e,u$。分数越大表示表现越好。

$$
Y=S+L_i+E,\qquad Q=S+wL_j+U,\qquad T=L_i-L_j .
$$

预测时看见 $Z=(Y,Q)$，结算时才知道真实分差 $T$。$w$ 是公开参照里直接对手的权重，剔除对手时等于零。预测者知道 $w$，只把 $u$ 低估成 $\hat u$。严格比较假设 $s,\ell>0$、$w\ge 0$、$0\le\hat u<u$、$e\ge 0$。

| 符号 | 公式 | 作用 |
| --- | --- | --- |
| $D$ | $s+\ell+e$ | 自身信号 $Y$ 的方差 |
| $\sigma$ | $s(\ell+e)/D$ | 看过 $Y$ 后，任务成分尚未解释的方差 |
| $n,\hat n$ | $u+w^2\ell,\;\hat u+w^2\ell$ | 真实和主观模型中，参照里非共同任务成分的方差 |
| $\gamma$ | $s\ell/D+w\ell$ | 控制 $Y$ 后，参照意外与真实分差的负协方差的绝对值 |
| $\eta_Z$ | $(Q-m)-(s/D)(Y-m)$ | 从参照中扣去自身信号已经预示的部分 |
| $b^*,\hat b$ | $\gamma/(\sigma+n),\;\gamma/(\sigma+\hat n)$ | 真实和主观点预测对参照意外的扣分权重 |
| $f^*(Z),\hat f(Z)$ | $\ell(Y-m)/D-b^*\eta_Z,\;\ell(Y-m)/D-\hat b\eta_Z$ | 给定同一组信号时的真实条件均值和原报告中心 |
| $d_Z$ | $f^*(Z)-\hat f(Z)=(\hat b-b^*)\eta_Z$ | 原报告偏离真实中心多少分；正值表示报告偏低 |
| $V,\hat V$ | 两个模型各自在看过 $Z$ 后的剩余方差 | $V$ 决定真实残差的离散程度，$\hat V$ 决定原报告宽度 |
| $q,z,\Phi$ | $0<q<1,\ z=\Phi^{-1}((1+q)/2)$ | $q$ 为双侧名义覆盖率，$\Phi$ 为标准正态分布函数 |

因为 $\hat n<n$，主观模型对同一参照意外扣分更重。沿用此前的高斯投影，真实残差 $X=f^*(Z)-T$ 服从 $N(0,V)$，且独立于整对信号 $Z$。模型还给出 $\hat V<V$。因此即使同一组信号使两个中心偶然相等，原报告半宽 $\hat a=z\sqrt{\hat V}$ 也小于真实居中半宽 $a_0=z\sqrt V$。对应 `centerGap_eq`、`optimalError_indep_observations` 和 `modelVariance_underestimate`。[中心差与方差的本地证明](../../Overprecision/PeerBenchmark/ConditionalCoverage.lean) · [残差独立性的本地证明](../../Overprecision/PeerBenchmark/ConditionalResidual.lean) · [高斯条件期望背景，Tropp 第 21 讲](https://tropp.caltech.edu/notes/Tro24-Probability-Theory-LN.pdf#page=325)

## 2. 任意报告中心，如何算实际覆盖率

取一个用 $Z$ 算出的中心 $c(Z)$ 和非负半宽 $a(Z)$。给定信号后，把两者暂写为 $c,a$。将 $T=f^*-X$ 代入命中条件 $c-a\le T\le c+a$。右边不等式给出 $X\ge f^*-c-a$，左边不等式给出 $X\le f^*-c+a$。令 $d=f^*-c$，命中事件就变成 $d-a\le X\le d+a$。

给定 $Z$ 后 $d,a$ 都确定，且 $X$ 的分布仍为 $N(0,V)$。两端同时除以 $\sqrt V$，得到

$$
G_d(a)=\Pr(T\in[c-a,c+a]\mid Z)
=\Phi\!\left(\frac{d+a}{\sqrt V}\right)-\Phi\!\left(\frac{d-a}{\sqrt V}\right).
$$

Lean 把实际命中指示函数的条件期望写成 `conditionalPolicyHit`。`conditionalPolicyHit_eq` 对可测的中心和半宽证明条件覆盖等于 `intervalCoverage`，即居中高斯在闭区间 $[d-a,d+a]$ 上的质量。上式的 $\Phi$ 差值是这份质量的分布函数写法。`conditionalPolicyHit_report` 说明取 $c=\hat f$ 就得到上一轮的固定中心模型。[任意中心的条件覆盖](../../Overprecision/PeerBenchmark/CenterPolicy.lean)

## 3. 只改中心能达到多高的覆盖率

固定半宽 $a>0$。若向右平移区间，从中心 $t$ 再移一点，区间右端增加的密度为 $\varphi_V(t+a)$，左端失去的密度为 $\varphi_V(t-a)$。当 $t>0$ 时，

$$
(t+a)^2-(t-a)^2=4ta>0 .
$$

高斯密度与 $\exp(-x^2/(2V))$ 成正比，平方较大的位置密度较低。因此移到 $d>0$ 时，沿途失去的质量严格多于增加的质量。向左移动由对称性得到相同结论。这一步直接证明 $G_d(a)<G_0(a)$（$d\ne0$），也说明为什么居中可以改善覆盖。零半宽时高斯单点质量为零。

令 $c=f^*(Z)$，偏移归零。此时原半宽能达到的**最高**条件覆盖为

$$
G_0(\hat a)=2\Phi\!\left(z\sqrt{\hat V/V}\right)-1
           < 2\Phi(z)-1=q.
$$

最后的不等号来自 $\hat V<V$、$z>0$ 和 $\Phi$ 严格递增。任何只使用这两条信号的新中心都受同一上界约束。`intervalCoverage_lt_centered_of_ne` 对比平移中丢失和得到的密度积分；`conditionalPolicyHit_le_centered`、`center_only_best_coverage`、`center_only_undercoverage` 分别给出最大性、最大值、严格欠覆盖。[平移的严格不等式](../../Overprecision/PeerBenchmark/WidthSaving.lean) · [只改中心的覆盖上限](../../Overprecision/PeerBenchmark/CenterPolicy.lean)

## 4. 要求两种区间都达标，同时改中心能省多少

**只加宽。** 固定 $c=\hat f$。前一步的 $d$ 变为 $d_Z$，让 $a$ 从零开始增大。高斯密度处处为正，因此 $G_{d_Z}(a)$ 连续、严格递增，最终趋向 1。给定 $q$ 后有唯一解 $a^*(d_Z)$ 满足 $G_{d_Z}(a^*(d_Z))=q$。它是保留原中心时能达标的最小半宽。`adaptive_conditional_exact` 验证了这条随信号变化的策略。[只加宽的分位点](../../Overprecision/PeerBenchmark/Repair.lean)

**同时修正。** 取 $c=f^*$、$a=a_0$。此时 $d=0$，两端标准化后刚好为 $-z,z$，故覆盖率等于 $q$。任何其他允许的中心和半宽若也要达到至少 $q$，都必须有 $a\ge a_0$（几乎处处）。因为任何更短的区间即使放到密度最高的位置也装不下这份概率。对应 `joint_repair_exact` 和 `calibrated_policy_width_lower_bound`。[达标的最短对称区间](../../Overprecision/PeerBenchmark/CenterPolicy.lean)

如果恰好使用最短半宽 $a_0$，任何非零偏移又会严格损失覆盖。因此一份采用 $a_0$ 的策略能达到至少 $q$，当且仅当其中心在信号分布下几乎处处等于 $f^*$。这给出了最短达标区间的唯一性。对应 `shortest_policy_coverage_iff_center`。[最短宽度时的中心](../../Overprecision/PeerBenchmark/PolicyComparison.lean)

**比较全宽。** 区间从 $c-a$ 到 $c+a$，长度为 $2a$。同一信号实现下的精确节省为

$$
\Delta W(Z)=2a^*(d_Z)-2a_0.
$$

当 $d_Z=0$，两个达标区间重合，节省为零。当 $d_Z\ne0$，在偏移中心使用 $a_0$ 会严格欠覆盖，所以 $a^*(d_Z)>a_0$。再试 $a_0+|d_Z|$：新区间覆盖整个 $[-a_0,a_0]$，还多出一段有正质量的区间，因而超过 $q$。由宽度的严格单调性，精确半宽一定严格小于这个保守值。合起来就是

$$
0<\Delta W(Z)<2|d_Z|\qquad(d_Z\ne0).
$$

计算某一状态的具体数值时，只需在 $[a_0,a_0+|d_Z|]$ 中对 $G_{d_Z}(a)=q$ 做二分。严格低估噪声时，$d_Z$ 服从非退化高斯分布，恰为零的概率为零，所以同时修正几乎每次都能省下正的宽度。`fullWidthSaving`、`fullWidthSaving_strict_bounds`、`fullWidthSaving_eq_zero_iff` 和 `fullWidthSaving_pos_ae` 依次给出精确差值、严格界、取零条件和几乎处处的比较。[全宽节省的 Lean 证明](../../Overprecision/PeerBenchmark/WidthSaving.lean)

## 5. 点预测的 MSE 为什么只取决于中心

取一个信号可测的中心 $c$，并假设 $\mathbb E[(c(Z)-T)^2]<\infty$。这里的两个线性预测中心都满足该条件，因为其误差为高斯变量。把点预测误差写成 $c-T=X-(f^*-c)=X-d$。给定信号后 $d$ 为已知数。展开平方再取条件期望，

$$
\mathbb E[(c-T)^2\mid Z]
=\mathbb E[X^2\mid Z]-2d\,\mathbb E[X\mid Z]+d^2
=V+d^2 .
$$

第一项为 $V$，因为居中残差的二阶矩等于方差；中间一项消失，因为残差的条件均值为零。只加宽仍然在报 $\hat f$，故条件损失为 $V+d_Z^2$。两种改对中心的方案都把它降到 $V$，单次信号下节省的条件 MSE 恰为 $d_Z^2$。它是看到信号时预期节省的平方损失，单次结算仍可能碰巧更接近原预测。对应 `conditionalPointMSE_eq_variance_add_sq`、`conditionalPointMSE_reported`、`conditionalPointMSE_corrected`。[条件平方损失分解](../../Overprecision/PeerBenchmark/CenterRisk.lean)

再对所有信号取平均。$\eta_Z$ 的均值为零、方差为 $\sigma+n$，所以

$$
\begin{aligned}
\Delta R
&=\mathrm{MSE}(\hat f)-\mathrm{MSE}(f^*)
 =\mathbb E[d_Z^2]=(\hat b-b^*)^2(\sigma+n)\\
&=\frac{\gamma^2(n-\hat n)^2}{(\sigma+n)(\sigma+\hat n)^2}>0 .
\end{aligned}
$$

第二行的通分步骤是 $\hat b-b^*=\gamma(n-\hat n)/[(\sigma+\hat n)(\sigma+n)]$，平方后与外面的 $\sigma+n$ 约掉一个因子。这样，原报告的真实总体风险是 $V+\Delta R$；两种改对中心的方案的总体风险都是 $V$。对应 `centerCorrection_mse_saving`、`centerCorrection_mse_saving_formula`、`centerCorrection_mse_strict`。[真实概率积分与总体 MSE](../../Overprecision/PeerBenchmark/CenterRisk.lean)

## 6. 看信号之前，平均能节省多少宽度

因为 $d_Z\sim N(0,\Delta R)$，记它的概率分布为 $\nu_{\Delta R}$。平均全宽节省可以用一个实数积分计算，

$$
\mathbb E[\Delta W]=\int_{\mathbb R}2\bigl(a^*(t)-a_0\bigr)\,\mathrm d\nu_{\Delta R}(t).
$$

对逐信号严格界取期望，得到 $0<\mathbb E[\Delta W]<2\mathbb E|d_Z|$。又因 $\operatorname{Var}(|d_Z|)=\mathbb E[d_Z^2]-(\mathbb E|d_Z|)^2\ge0$，有

$$
0<\mathbb E[\Delta W]<2\sqrt{\Delta R}.
$$

右端给出无须反复求分位点即可获得的上界。若要精确平均值，用前面的积分。$\Delta R$ 的单位是分数的平方，开平方才与区间长度的单位相同。对应 `expectedFullWidthSaving_gaussian` 和 `expectedFullWidthSaving_bounds`。[平均全宽的积分与上界](../../Overprecision/PeerBenchmark/PolicyComparison.lean)

## 7. 用上轮 90% 例子看量级

取 $s=\ell=2,\ e=4,\ w=1/2,\ u=1,\ \hat u=1/2$。于是 $n=1.5,\ \hat n=1,\ b^*=0.5,\ \hat b=0.6$。原报告的方差为 $\hat V=2.60$，真实居中方差为 $V=2.75$，原中心在真实模型下的总体 MSE 为 $2.78$。这三个风险值在 `PrecisionGap.classroom_gaps` 中按有理数精确验证。[例子的参数与风险](../../Overprecision/PeerBenchmark/PrecisionGap.lean)

名义 90% 对应 $z\approx1.64485$，原半宽约 $2.65225$。只改到正确中心后，最高覆盖为 **89.0260%**。若把半宽也改为 $a_0\approx2.72768$，覆盖恰为 90%，全宽约 $5.45536$。下表用同一 90% 目标比较两种达标策略。

| 中心偏移绝对值（分） | 只加宽所需全宽 | 同时修正全宽 | 同时修正节省的全宽 | 只加宽的条件 MSE | 改中心后的条件 MSE |
| ---: | ---: | ---: | ---: | ---: | ---: |
| $0$ | 5.45536 | 5.45536 | 0 | 2.75 | 2.75 |
| $\sqrt{0.03}\approx0.17321$ | 5.48505 | 5.45536 | 0.02969 | 2.78 | 2.75 |
| $2\sqrt{0.03}\approx0.34641$ | 5.57331 | 5.45536 | 0.11795 | 2.87 | 2.75 |
| $1$ | 6.36325 | 5.45536 | 0.90789 | 3.75 | 2.75 |

本例 $d_Z$ 的标准差为 $\sqrt{0.03}\approx0.17321$ 分，表中最后一行约为 5.77 个标准差，是罕见信号的比较。把所有信号按其真实出现概率加权，平均全宽从约 **5.48492** 降为 **5.45536**，平均节省约 **0.02955 分**。两种改中心方案都将总体点预测 MSE 从 **2.78** 降为 **2.75**。上述覆盖百分数和分位宽为数值近似：对每个偏移用正态 CDF 和二分法求根，再对标准化偏移的正半轴 $[0,10]$ 用复合 Simpson 积分、乘二；160 与 320 个子区间所得平均节省在所示位数一致。

若考核的是每份报告的覆盖，保留旧中心也可以达标，但有些分数被用来包住偏离中心的那一侧。若机构允许重估中心，在相同覆盖约束下，这段额外长度可以省下来，点预测的预期平方误差也会降低。两种精确校准均以真实模型参数已知为基准；若机构需从历史样本估计这些参数，样本量及估计误差需另外建模。

## 核对证明

在仓库根目录构建本篇模块，然后运行对应的公理检查。

```sh
lake build +Overprecision.PeerBenchmark.PolicyComparison
lake env lean -DwarningAsError=true checks/PolicyComparisonAxioms.lean
```
