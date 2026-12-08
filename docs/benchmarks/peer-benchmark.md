# 参照均分是否包含直接对手

同样是公布 $N$ 人的均分，把正在比较的那位对手放进样本，会让基准携带关于这个对手的额外信息。它在保持基准边际方差的同时改变了基准与目标分差的协方差。这一变化可以反转容易、困难任务上的平均偏差。它对均方误差的影响则取决于预测者如何判断基准精度和样本构成。

## 1. 比谁、看见什么、哪两种设计公平可比

预测者要预测自己的真实分数减去某位指定对手的真实分数。预测发生在双方分数公布前，预测者看见自身的带噪信号，也可能看见组织者公布的参照均分。两种设计都排除预测者本人，都公布 $N$ 人等权平均数。包含方案使用该对手和 $N-1$ 名独立同伴。剔除方案用另一名同伴替代对手，样本数仍为 $N$。两种方案承担相同的额外报告噪声。为了比较信息本身，两边可以分别重新选择线性预测权重。

| 符号 | 经济意义 |
| --- | --- |
| $S,m,s$ | 共同任务成分、它的均值和方差。$S>m$ 表示任务比平时容易，$S<m$ 表示更困难 |
| $L_i,L_j,\ell$ | 本人与指定对手的个体表现，均值为零，每人的方差为 $\ell$。其他同伴服从同样的分布 |
| $E,e$ | 本人对自己成绩的观测噪声及其方差 |
| $Y=S+L_i+E$、$T=L_i-L_j$ | 已有的自身信号、事后要核对的真实分差。公共任务项从真实分差里消掉 |
| $N,w$ | 参照样本人数和对手权重。$w=1/N$ 表示包含，$w=0$ 表示剔除 |
| $U$ | 基准中其他同伴及发布噪声的合计，独立于 $S,L_i,L_j,E$ |
| $Q=S+wL_j+U$ | 公布的参照均分，对手入样时也携带他的个体表现 |
| $r,\hat r$ | 额外发布噪声的真实及主观方差。$\hat r<r$ 是本轮的精度误判 |
| $n=\ell/N+r$、$\hat n=\ell/N+\hat r$ | 基准相对于真实任务 $S$ 的总噪声方差及其主观值 |
| $k,b$ | 报告 $f=k(Y-m)-b(Q-m)$ 的自身权重和基准扣除权重 |

原始因素相互独立且服从高斯分布。假定 $N\ge 1$、$s,\ell>0$，其余方差非负。两个参照规则共享原有的任务与分差分布。代码先在有限高斯乘积上证明等权均分和对手拆分的分布，再以 $(S,L_i,L_j,E,U)$ 的五维乘积计算各规则的实际风险。[样本均分的联合律](../../Overprecision/PeerBenchmark/Sample.lean) · [五维预测模型](../../Overprecision/PeerBenchmark/Probability.lean)

## 2. 样本人数没变，为什么协方差变了

独立的 $N$ 个人各占 $1/N$ 的权重，所以其均分的个体方差为 $N(1/N)^2\ell=\ell/N$。包含对手时，把这项方差拆成对手的 $\ell/N^2$ 和其余人的 $(N-1)\ell/N^2$，两项相加仍是 $\ell/N$。最后再加独立的发布噪声方差 $r$。代码对应 `peerMean_hasLaw`、`include_mean_split`、`opponent_rest_hasLaw`、`excluded_opponent_mean_hasLaw`、`included_variance_eq`。发布噪声也在乘积测度上加入。

分差 $T$ 给对手的系数是 $-1$，基准 $Q$ 给他的系数是 $w$。其余项和 $T$ 的乘积期望都由独立性与中心化消掉。因此

$$
\operatorname{Cov}(Q,T)=-w\ell.
$$

基准越高，如果其中一部分来自对手特别出色，就应把自己的相对预测调低。与此同时，自身信号和基准仍只靠共同任务成分相关，$\operatorname{Cov}(Y,Q)=s$。这三项分别由 `benchmark_trueGap_covariance`、`signal_benchmark_covariance` 和 `benchmark_noise_variance` 验证。[协方差与方差的 Lean 证明](../../Overprecision/PeerBenchmark/Probability.lean)

## 3. 从实际误差到最佳权重

用预测减现实定义误差。在展开 $f-T$ 时，真实分差的 $-L_j$ 被减去，贡献 $+L_j$，报告扣除基准时又贡献 $-bwL_j$，所以

$$
f-T=(k-b)(S-m)+(k-1)L_i+(1-bw)L_j+kE-bU.
$$

把误差平方再求期望，独立中心化成分的所有交叉项都为零。个人对手项的平方展开为 $(1-bw)^2\ell=\ell-2bw\ell+b^2w^2\ell$。将最后一项归入基准总噪声 $n=\operatorname{Var}(U)+w^2\ell$，得到

$$
R_{n,w}(k,b)=2\ell-2\ell k+(\ell+e)k^2+s(k-b)^2+nb^2-2w\ell b.
$$

这就是 `placementRisk_eq` 的真实积分。若**先给定任务 $S$ 再平均**，四个独立零均值项都消失，条件均值为 $(k-b)(S-m)$。这是 `placementError_condExp_task` 的几乎处处等式，`reportedError_condExp_task` 把主观选择后的权重代入。

记 $A=\ell+e$、$D=A+s$。给定 $b$ 后，把含 $k$ 的项收集为 $Dk^2-2(\ell+sb)k$，配方得到最优 $k(b)=(\ell+sb)/D$。无基准就是 $b=0$，得 $k_0=\ell/D$，把它的最小 MSE 记为 $R_0^*$。

把 $k(b)$ 代回并减去 $R_0^*$，得到只含 $b$ 的二次式

$$
R_{n,w}(k(b),b)-R_0^*=(\sigma+n)b^2-2\gamma_w b,\qquad
\sigma=\frac{s(\ell+e)}{D},\quad
\gamma_w=\frac{s\ell}{D}+w\ell .
$$

$\sigma=s-s^2/D$ 是用自身信号线性预测后仍未解释的任务方差。$\gamma_w$ 是剔除自身信号已含的信息后，扣除基准的边际价值。参照中加入对手，将这个值提高 $w\ell$。若报告者相信总噪声为 $\hat n$、对手权重为 $\hat w$，对 $b$ 再配方得 $\hat b=\gamma_{\hat w}/(\sigma+\hat n)$，$\hat k=k(\hat b)$。两次配方和正平方项证明了全局最优性。[风险配方 `risk_decomposition`、`reported_optimizer_slack`](../../Overprecision/PeerBenchmark/Risk.lean)

## 4. 为什么容易和困难任务的偏差会反转

给定任务，决定方向的是任务载荷 $x=\hat k-\hat b$。把 $\hat k=(\ell+s\hat b)/D$ 代入，得到 $x=(\ell-(\ell+e)\hat b)/D$。再把 $\hat b$ 的分式代入并通分。分子中的 $\ell\sigma$ 与 $(\ell+e)s\ell/D$ 抵消，留下

$$
x=\frac{\ell[\hat n-\hat w(\ell+e)]}{D(\sigma+\hat n)}.
$$

由于分母和 $\ell$ 都为正，看方括号就能判断符号。预测者理解样本构成时，剔除对手有 $\hat w=0$，故载荷严格为正。包含对手有 $\hat w=1/N$，括号化成 $\hat r-e/N$。因此

| 对额外发布噪声的判断 | 剔除对手 | 包含对手 |
| --- | --- | --- |
| $\hat r<e/N$ | 容易时高报，困难时低报 | 容易时低报，困难时高报 |
| $\hat r=e/N$ | 容易时高报，困难时低报 | 任务条件平均误差为零 |
| $\hat r>e/N$ | 容易时高报，困难时低报 | 容易时高报，困难时低报 |

高报或低报都指报告分差相对真实分差的**条件平均误差**。容易任务乘正数 $S-m$，保持载荷的符号。困难任务乘负数，翻转符号。任务状态等于 $m$ 时，两种设计的条件平均误差都是零。判断准确时可以把 $\hat r$ 换成 $r$。即使真实噪声超过门槛，预测者只要错误地认为 $\hat r<e/N$，按其主观权重生成的报告依然会反转。相反，如果他完全忽略对手入样，即 $\hat w=0$，他的平均误差方向和剔除方案一致。[载荷与符号的证明](../../Overprecision/PeerBenchmark/Bias.lean) · [同人数条件均值与反转](../../Overprecision/PeerBenchmark.lean)

## 5. MSE 原阈值保留在哪里，改变在哪里

**预测者知道对手是否在样本里。** 取 $\hat w=w$，用主观最优条件 $\gamma_w=(\sigma+\hat n)\hat b$ 代回真实风险：

$$
R_{n,w}(\hat k,\hat b)-R_0^*
=\hat b^2(n+\sigma)-2\hat b\gamma_w
=\hat b^2(n-2\hat n-\sigma).
$$

只要权重为正，实际 MSE 超过无披露方案的充要条件仍为 $n>2\hat n+\sigma$。用额外发布噪声写就是 $r>\ell/N+2\hat r+\sigma$。阈值本身和 $w$ 无关，但纳入对手加大了 $\hat b$，所以把收益或损失都放大。精确地说，两种设计的真实 MSE 之差为

$$
R_{\mathrm{含}}-R_{\mathrm{剔}}
=(\hat b_{\mathrm{含}}^2-\hat b_{\mathrm{剔}}^2)(n-2\hat n-\sigma).
$$

前一括号严格为正。在阈值下方，包含对手的 MSE 更低，在阈值上方则更高，在阈值处相同。如果噪声判断准确，括号为 $-(n+\sigma)$，包含对手严格更准。这是 `known_covariance_gap`、`same_variance_inclusion_gap`、`equal_size_reporting_noise_harm_iff` 和 `equal_size_truthful_inclusion_improves`。

**预测者不知道对手在样本里。** 真实 $w>0$、主观 $\hat w=0$。按误认构造优化，得到权重 $\hat b_0$。此时 $\gamma_w=\gamma_0+w\ell$，把这一差代回实际风险：

$$
R_{n,w}(\hat k,\hat b_0)-R_0^*
=\hat b_0^2(n-2\hat n-\sigma)-2w\ell\hat b_0.
$$

把右侧提取 $\hat b_0^2$，可见对无披露方案的伤害阈值提高到 $n>2\hat n+\sigma+2w\ell/\hat b_0$。最后一项来自报告已经在扣除现实中的对手分量，只是预测者优化时漏算了这项收益。它是在**给定误认规则**下与无披露的比较。既正确理解样本又正确估计噪声的预测者，会按真实风险重新选最优权重。[一般误报差 `true_risk_gap`](../../Overprecision/PeerBenchmark/Risk.lean) · [真实积分版阈值](../../Overprecision/PeerBenchmark.lean)

## 6. 一组完全可核对的数值

取 $s=\ell=2$、$e=4$、$N=2$、$\hat r=0$。则 $D=8$、$\sigma=3/2$、$\hat n=1$。剔除时 $(\hat k,\hat b)=(3/10,1/5)$，载荷为 $1/10$。纳入对手时权重 $w=1/2$，$(\hat k,\hat b)=(2/5,3/5)$，载荷为 $-1/5$。若 $S-m=1$，这两个载荷正好是容易任务的平均误差。若 $S-m=-1$，两者各自换号。

| 真实发布噪声 | 无基准最优 MSE | 剔除对手 | 包含对手且知情 |
| --- | ---: | ---: | ---: |
| $r=0$ | $7/2$ | $17/5$ | $13/5$ |
| $r=3$ | $7/2$ | $88/25$ | $92/25$ |

当 $r$ 从 0 变成 3，主观模型没有变，所以两边的权重也没有变。真实伤害阈值为 $r>5/2$。在 $r=3$ 时，剔除对手使 MSE 增加 $1/50$，知情纳入则增加 $9/50$，恰好是权重平方比 $9$ 倍。若在同一 $r=3$ 情形中，预测者完全没意识到对手入样，他仍选择剔除方案的权重，实际 MSE 为 $78/25$。各个 MSE 已用 Lean 的精确有理数运算核对。[可运行算例 `classroom_risks`](../../Overprecision/PeerBenchmark/Risk.lean)

## 7. 来源与证明组织

Healy–Moore 的工作论文 §5.4.1 已在自身表现信号之外引入共同任务的另一个带噪信号。本轮保留这一出发点，改变基准的抽样构成，推导对手入样引起的协方差及其对预测的影响。这是模型内的比较静态，经验上是否发生反转还取决于人是否了解样本构成和噪声。[Healy–Moore 工作论文 §5.4.1](https://healy.econ.ohio-state.edu/papers/Healy_Moore-Overconfidence.pdf#page=31)

在 OpenAI Math 的 Gaussian Propeller 证明中，`value_merge` 先精确计算合并两个集合的目标差，`negative_inner_of_minimal` 再利用最优性和等号条件推断符号。本轮借用这个顺序。先由真实积分得到 `true_risk_gap`，再约掉正的权重平方，推出阈值、方向和临界等号。本地核验针对本项目的 Lean 定理，上游资料用于对照证明组织。[固定版本 `value_merge`](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/lean/OAI/Probability/GaussianPropeller/Dual.lean#L330) · [固定版本 `negative_inner_of_minimal`](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/lean/OAI/Probability/GaussianPropeller/Dual.lean#L375) · [上游形式化范围](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/lean/docs/096.md)

## 核对证明

在仓库根目录构建本篇模块，然后运行对应的公理检查。

```sh
lake build +Overprecision.PeerBenchmark
lake env lean -DwarningAsError=true checks/PeerBenchmarkAxioms.lean
```
