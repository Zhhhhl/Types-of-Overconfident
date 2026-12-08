# 点预测可能更准，预测区间却偏窄

本轮延续等人数参照均分的高斯模型。以前的覆盖率结果把所有任务及信号混在一起计算。现在直接给定预测时看见的两条信号，证明低估参照噪声会使实际覆盖率几乎处处低于名义覆盖率。这条结论同时适用于剔除对手与包含对手、且预测者知道样本构成的情形。

## 1. 要预测什么，哪条信息被过度信任

预测者要估计自己的真实成绩减去一位指定对手的真实成绩。预测当时看见 $Y=S+L_i+E$ 与 $Q=S+wL_j+U$，真正要预测的分差为 $T=L_i-L_j$。共同任务 $S$ 的均值是 $m$、方差是 $s$，自己的与对手的表现成分 $L_i,L_j$ 各有方差 $\ell$，自身信号噪声 $E$ 的方差是 $e$。五个原始成分独立且服从高斯分布，除了 $S$，其余均值为零。

| 符号 | 经济含义 |
| --- | --- |
| $w$ | 指定对手在参照中的已知权重。剔除时为零，$N$ 人等权纳入时为 $1/N$ |
| $u,\hat u$ | 独立参照成分 $U$ 的真实、主观方差。$\hat u<u$ 表示参与者高估参照信号的精确度 |
| $n,\hat n$ | 去掉共同任务后的参照总方差。$n=u+w^2\ell$、$\hat n=\hat u+w^2\ell$，故 $n-\hat n=u-\hat u$ |
| $D,\sigma,\gamma$ | $D=s+\ell+e$ 为自身信号的方差，$\sigma=s(\ell+e)/D$ 为使用自身信号后未解释的任务方差，$\gamma=s\ell/D+w\ell$ 衡量参照对分差预测的附加信息 |
| $f^*,\hat f$ | 同样观察 $(Y,Q)$ 后，按真实和按主观噪声方差选择的预测中心 |
| $V(n),V(\hat n)$ | 真实与主观概率模型中，使用两条信号后剩余的最优预测误差方差 |
| $z$ | 描述名义覆盖率的正态端点。$z>0$，名义覆盖率是标准正态在 $[-z,z]$ 内的概率 |

严格结果采用 $s,\ell>0$、$w\ge0$，其他方差非负。$\hat u$ 可以为零。把报告模型的覆盖率解释为恰好达到名义值时，另外要求 $V(\hat n)>0$。

## 2. 先分开方差低报与点预测的损失

上一轮把两个权重的优化写成配方。给定参照扣除权重 $b$，自身权重为 $k(b)=(\ell+sb)/D$。代回真实 MSE 后，相对于只看自身信号的最优风险 $R_0^*$，剩下 $(\sigma+n)b^2-2\gamma b$。配方得到

$$
b^*=\frac{\gamma}{\sigma+n},
\qquad
V(n)=R_0^*-\frac{\gamma^2}{\sigma+n}.
$$

预测者使用 $\hat b=\gamma/(\sigma+\hat n)$。记 $\delta=n-\hat n$、$d=\sigma+\hat n$。计算两个最优方差之差时，$R_0^*$ 抵消。通分后分子是 $\delta$，所以

$$
V(n)-V(\hat n)=\frac{\gamma^2\delta}{d(d+\delta)}.
$$

再算误判规则的实际点预测 MSE。把 $\hat b$ 代回**真实**配方。由于 $k(\hat b)$ 对这个给定的 $\hat b$ 依然最佳，自身权重的平方差为零。剩下 $(\sigma+n)(\hat b-b^*)^2$。两权重之差是 $\gamma\delta/[d(d+\delta)]$，把它平方、再乘 $\sigma+n=d+\delta$ 得

$$
R_n(\hat f)-V(n)=\frac{\gamma^2\delta^2}{d^2(d+\delta)}
=\frac{\delta}{d}\bigl[V(n)-V(\hat n)\bigr].
$$

这说明在小误判附近，报告方差的低报为一阶量，而点预测付出的额外 MSE 为二阶量。不能用点预测只差一点来推断方差预测也只差一点的同一比例。四步分别由 `optimalRisk_eq`、`variance_gap`、`loading_gap` 和 `accuracy_cost_eq_scaled_variance_gap` 核验。[平方风险和精确差值](../../Overprecision/PeerBenchmark/PrecisionGap.lean)

这个公式也给出同人数参照均分的比较。让包含和剔除设计保持相同的 $n,\hat n$，两种设计的 $d$ 和 $\delta$ 一样。纳入对手把 $\gamma$ 从 $s\ell/D$ 提高到 $s\ell/D+\ell/N$，因此在相同噪声误判下，同时放大方差低报量和点预测的额外损失。二者的比值仍是 $\delta/d$。

## 3. 为什么能从总体 MSE 转到给定信号后的区间覆盖

令 $Z=(Y,Q)$，真实最优规则的有符号残差为 $X=f^*(Z)-T$。前面两个权重的正规方程意味着 $\operatorname{Cov}(X,Y)=\operatorname{Cov}(X,Q)=0$。三个量都是五个独立高斯成分的仿射组合，因而联合高斯。对联合高斯，整个协方差块为零给出 $X$ 与信息对 $Z$ 独立。$X$ 的均值为零，方差就是 $V(n)$。因此知道 $Z$ 之后，剩余误差仍然服从同一个居中高斯律。[真实残差的高斯律与独立性](../../Overprecision/PeerBenchmark/ConditionalResidual.lean) · [高斯条件期望的标准推导](https://tropp.caltech.edu/notes/Tro24-Probability-Theory-LN.pdf#page=325)

主观报告的半宽为 $a=z\sqrt{V(\hat n)}$，报告区间为 $[\hat f(Z)-a,\hat f(Z)+a]$。将 $T=f^*(Z)-X$ 代入两条端点不等式后，命中等价于 $X\in[d_Z-a,d_Z+a]$，其中 $d_Z=f^*(Z)-\hat f(Z)$。条件在 $Z$ 上后，$d_Z$ 固定，因此可以直接用上一步的高斯律算区间质量。代码先把独立性转成恒定的条件概率核，再把命中指示函数的条件期望写成这段区间上的概率。[移动区间的条件概率](../../Overprecision/PeerBenchmark/ConditionalInterval.lean) · [特定模型中的条件覆盖公式](../../Overprecision/PeerBenchmark/ConditionalCoverage.lean)

移错中心只来自参照的额外信息。由 $k(b)=(\ell+sb)/D$ 展开两个预测中心后，共有的 $\ell(Y-m)/D$ 相消，留下

$$
d_Z=(\hat b-b^*)\left[(Q-m)-\frac{s}{D}(Y-m)\right].
$$

括号是见到自身信号后，参照仍令人意外的那一部分。它等于零时，两种规则的预测中心一致。Lean 对应 `centerGap_eq`。

## 4. 为什么不论中心误判方向，实际覆盖都偏低

先固定一个半宽 $a$。居中高斯密度关于零点对称，且离零越远越低。把区间从中心 0 向右移动 $t\ge0$，写成加入右侧的一段积分、减去左侧的一段积分。两段平移到同一个积分变量后，只需比较 $p(x+a)$ 与 $p(x-a)$，其中 $x\in[0,t]$。由于 $(x+a)^2-(x-a)^2=4xa\ge0$，加入的密度至多等于退出的密度。向左移动由对称性得到同样结论。这证明同宽区间的概率以居中区间为上界。[一维高斯区间的 Lean 证明](../../Overprecision/PeerBenchmark/ShiftedCoverage.lean) · [Anderson 的一般积分不等式](https://doi.org/10.1090/S0002-9939-1955-0069229-1)

现在把主观半宽 $a=z\sqrt{V(\hat n)}$ 放回真实高斯分布。就算中心完全正确，除以真实标准差后，也只有半宽 $z\sqrt{V(\hat n)/V(n)}<z$。两个半宽之间的开区间有正的高斯概率，所以实际概率**严格**小于名义概率。主观模型中心正确且方差为正时，标准化后的半宽恰好为 $z$，因此它认为覆盖率确实达到名义值。两步对应 `conditional_undercoverage` 和 `conditional_nominal_in_report_model`。条件覆盖按信息生成过程几乎处处理解，结论来自高斯模型和指定的报告规则。

## 5. 一组精确算例

取 $s=\ell=2,e=4,w=1/2$，两人等权包含对手。假定真实总噪声 $n=3/2$，预测者报告 $\hat n=1$。相当于他知道均分抽样方差 $\ell/N=1$，但把额外发布方差从 $1/2$ 看成了零。

| 量 | 数值 |
| --- | ---: |
| 只看自身信号的最小 MSE | $7/2=3.50$ |
| 用基准并误判噪声后的实际 MSE | $139/50=2.78$ |
| 正确使用同一基准的实际最小 MSE | $11/4=2.75$ |
| 主观报告的剩余方差 | $13/5=2.60$ |

使用基准在算例中把点预测的 MSE 从 $3.50$ 降到 $2.78$。实际 MSE 比正确使用基准只多 $0.03$，报告方差却少了 $0.15$。如果采用名义 90% 预测区间，给定两条信号后的实际覆盖依然严格低于 90%。即使中心恰好相同，真实标准化半宽也只有 $z\sqrt{52/55}$，对应的覆盖率约为 89.03%。最后一个百分数是正态分布数值近似。有理数判断可由 `classroom_gaps` 核对，覆盖率的严格方向由一般条件概率定理给出。

## 核对证明

在仓库根目录构建本篇模块，然后运行对应的公理检查。

```sh
lake build +Overprecision.PeerBenchmark.ConditionalCoverage
lake env lean -DwarningAsError=true checks/ConditionalCoverageAxioms.lean
```
