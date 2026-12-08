# 公开任务基准，还是降低自身信号权重？

源码为 [FeedbackDesign.lean](../../Overprecision/FeedbackDesign.lean)，可用 `import Overprecision.FeedbackDesign` 导入。本项目已形式化的 Moore–Healy 联合高斯模型提供真实概率测度。以下选择规则、优化目标与信息比较是本轮的补充模型。

## 谁在预测，预测什么

同一场考试中，自己和对手的成绩分别是 $X_i=S+L_i$ 与 $X_j=S+L_j$。组织者或参与者想预测真实相对分差 $T=X_i-X_j=L_i-L_j$。预测发生在对手成绩公布前。基础方案只能看到关于自己的有噪信号 $Y=X_i+E_i$。两种披露方案分别允许直接使用自己的准确成绩，或在原信号之外公开共同的任务成分。三个方案都用同一个真实分差、同一个生成过程和同一个均方损失来评价。

| 符号 | 含义 |
|---|---|
| $S,m$ | 共同任务状态及其事前均值。高 $S$ 表示任务比一般情形容易 |
| $L_i,L_j$ | 自己和对手的个人表现成分。两者均值为零、方差相同 |
| $E_i$ | 自己的信号误差 |
| $v_S,v_L,v_E$ | 任务、个人成分和信号噪声方差。四个原始随机因素相互独立 |
| $D=v_S+v_L+v_E$ | 自身信号的方差 |
| $A=v_L+v_E$ | 扣除准确任务基准后，剩余信号的方差 |
| $k$ | 预测规则中，每多一分信号对应多少分相对表现 |
| $R$ | 总体均方误差。先对每个状态平方，再求期望 |
| $B$ | 任务条件平方偏差。先按 $S$ 平均误差，再平方和求期望 |
| $b,\lambda$ | 可接受的 $B$ 上限，以及为 $B$ 赋予的损失权重 |

$R$ 和 $B$ 的单位都是分数平方，但先平均还是先平方会改变结果。在容易任务上平均高估、困难任务上平均低估时，两个方向可能在总体均值中抵消，$B$ 仍为正。这里没有把 $B$ 当作主观方差、区间覆盖率或胜率指标。

## 1. 从概率模型到两个损失

基础方案报告 $f_k=k(Y-m)$。将信号及真实分差代入，误差为

$$
f_k-T=k(S-m)+(k-1)L_i+L_j+kE_i.
$$

平方后，不同原始因素的交叉项期望为零，因为它们独立且已中心化。剩下四个方差项

$$
R(k)=k^2v_S+(k-1)^2v_L+v_L+k^2v_E
    =2v_L-2kv_L+Dk^2.
$$

代码中的 `centeredLinear_secondMoment` 将四维线性组合的二阶中心矩写成 $\sum_j a_j^2v_j$。`rawPlacementRisk_eq` 代入权重向量 $(k,k-1,1,k)$，最后用 `ring` 合并 $k$ 的项。准确自己分数和准确任务基准两种情形分别去掉第 4 项和第 1 项，对应 `exactOwnPlacementRisk_eq` 与 `benchmarkPlacementRisk_eq`。

给定任务 $S$ 后，三个零均值独立因素的条件期望都等于零。于是

$$
E[f_k-T\mid\sigma(S)]=k(S-m),\qquad B(k)=k^2v_S.
$$

`raw_error_condExp_task` 调用原模型的任务误差定理。`raw_task_bias_sq` 使用 `integral_congr_ae` 将条件期望的一个版本代入平方积分，再调用 `taskLoading_secondMoment`。条件均值等式按几乎处处理解。

## 2. 已有信号不变时，如何选权重

先配方。若 $D>0$，

$$
R(k)=\underbrace{2v_L-\frac{v_L^2}{D}}_{\text{可达到的最小风险}}
      +\underbrace{D\left(k-\frac{v_L}{D}\right)^2}_{\text{偏离最优权重的损失}}.
$$

平方项为零当且仅当 $k=v_L/D$。`risk_exact_slack` 使用正分母的非零条件清分母，然后核对多项式。`risk_minimizer` 用 `sq_nonneg` 得最优性，再从平方项为零得到唯一性。

**给定偏差惩罚。** 设决策者最小化 $R+\lambda B$，其中 $\lambda\ge0$。代入 $B=v_Sk^2$ 后，二次项的系数从 $D$ 增到 $D+\lambda v_S$，线性项不变。唯一最优权重是

$$
k_\lambda=\frac{v_L}{D+\lambda v_S}.
$$

`rawObjective_eq` 把真实积分目标改写成二次式，`raw_penalty_optimum` 复用上面的配方。较大的惩罚使决策者更不愿把自己的信号解释为相对优势。

**给定偏差预算。** 设 $v_S>0$ 且 $b\ge0$。从 $v_Sk^2\le b$ 除以正方差并开平方，得 $|k|\le\sqrt{b/v_S}$。最优解是

$$
k_b=\min\left\{\frac{v_L}{D},\sqrt{\frac{b}{v_S}}\right\}.
$$

若无约束点可行，取它。若超过上界，配方中的平方距离在上界最小。`bias_budget_iff` 转换约束，`capped_risk_minimizer` 分两种情形，`raw_budget_optimum` 接回概率积分，并证明可行、最优且唯一。若 $v_S=0$，任何权重下的 $B$ 都是零，约束不再收紧。

将 $k_b$ 代回配方，最小风险就是 $2v_L-v_L^2/D+D(k_b-v_L/D)^2$。最后一项是仅靠调整权重来达到偏差预算所付出的预测损失。如果要求 $b=0$ 且 $v_S>0$，只能使用 $k_b=0$，也就是始终预测相对分差为零。

## 3. 让预测者看见任务基准

公开准确 $S$ 后，同一个 $k$ 可用于 $k(Y-S)$。从误差中消掉 $k(S-m)$ 后，所有剩余项的任务条件均值均为零。`benchmark_error_condExp_task` 用条件期望的线性性证明这一点。`benchmarkTaskBias_eq` 给出平方偏差零。

保持权重一致，报告变化带来的节约为

$$
R_{\rm raw}(k)-R_{\rm benchmark}(k)=k^2v_S=B(k).
$$

两种风险的公式只差 $k^2v_S$，其余部分相消。`benchmark_fixed_slope_gain` 用 `rw` 代入三个真实积分的公式后整理。若 $v_S>0,k\ne0$，两个指标同时严格改善。`benchmark_strictly_improves_at_fixed_slope`。

若允许重新优化 $k$，基准方案选择 $v_L/A$。总收益可进一步拆成

$$
R_{\rm raw}(k)-R_{\rm benchmark}(v_L/A)
=\underbrace{B(k)}_{\text{先扣除任务成分}}
 +\underbrace{A(k-v_L/A)^2}_{\text{再优化权重}}.
$$

`benchmark_gain_decomposition` 加减固定权重的基准风险，第一项用刚才的精确差，第二项用配方。这让“信息本身的价值”和“改变信息后重新选择权重的价值”在同一评价下可分别核对。

只允许二选一时，再与“只使用自己的准确成绩”比较。两种预测量与真实相对分差的协方差都是 $v_L$，但它们的方差分别是 $A=v_L+v_E$ 和 $V=v_S+v_L$。两边的最优权重均允许重新选择。当 $v_L>0$，基准方案的最佳 MSE 更低当且仅当 $v_E<v_S$。`optimal_risk_difference` 先通分得到精确差 $v_L^2(V-A)/(AV)$，`benchmark_beats_exact_own_iff` 再比较符号。这个阈值比较采用同一个 MSE，披露成本尚未计入。

## 4. 信号过度精确与政策比较

若决策者仅把自身信号噪声方差低估成 $\widehat v_E<v_E$，所选权重会从 $v_L/D$ 上升为 $v_L/(v_S+v_L+\widehat v_E)$。用真实 $P$ 评价，正权重变大使 $v_Sk^2$ 增加，也让预测偏离使真实风险最小的权重。因此在 $v_L,v_S>0$ 时，两种损失都严格增加。代码 `noise_underestimate_worsens_both` 先证明分母排序，再分别用最优点的唯一性和正数平方的严格单调性。这是对信号精度的误判，与更换真实信息的实验是两种不同操作。

沿用课堂例子 $(v_S,v_L,v_E)=(2,2,4)$。公开任务基准、沿用旧权重首先节约 $1/8$，再优化权重节约 $1/24$，总计 $1/6$。

| 方案 | 权重 $k$ | 总体 MSE | 任务平方偏差 |
|---|---:|---:|---:|
| 原信号，无惩罚 | $1/4$ | $7/2$ | $1/8$ |
| 原信号，预算 $b=1/32$ | $1/8$ | $29/8$ | $1/32$ |
| 精确任务基准，沿用旧权重 | $1/4$ | $27/8$ | $0$ |
| 精确任务基准，重选权重 | $1/3$ | $10/3$ | $0$ |
| 只用自己的准确分数，重选权重 | $1/2$ | $3$ | $1/2$ |

`classroom_risks` 核对表中的 MSE 及原信号的任务平方偏差。最后一行的任务条件偏差由此前 Moore–Small 模块给出，为 $(v_L/(v_S+v_L))(S-m)$，平方后取期望得 $1/2$。例子说明，若只看 MSE，可偏好准确自评分数。若要消除按任务状态的系统偏差，任务基准直接作用于造成偏差的共同因素。

## 5. 借鉴与研究边界

实际读过 `openai/math` 固定提交 `4eaee87548250b2682affda7d05d947c05554bae`。其中 `value_merge` 先精确计算合并分区后目标改变多少，`negative_inner_of_minimal` 再用最优性与等号条件推出结构结论。本次借用相同的证明组织方式：先给出政策改变的精确差值，之后处理非负性、等号及可行候选。这里的方法是二次配方与真实积分，未导入上游代码，也没有运行上游库或 Comparator。[OpenAI Math 的 Dual.lean](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/lean/OAI/Probability/GaussianPropeller/Dual.lean) · [上游形式化范围](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/lean/docs/096.md)

最小二乘、用组别信息调整均值残差和风险约束前沿均已有先例。可保留的局部增量是，在相同的 Moore–Healy 概率模型中给出两种反馈内容的精确比较、阈值和 Lean 证明。界定的决策类是居中的线性分差预测。任务基准在本轮假设可精确观察，历史同伴均分未必满足这一假设。[Calders 等，§V](https://web.lums.edu.pk/~akarim/pub/controlling_attribute_effect_icdm2013.pdf) · [Chzhen 与 Schreuder](https://arxiv.org/abs/2007.14265)

最直接的扩展是让参照分数带噪声，例如外部样本给出 $Q=S+\eta$，决策者只扣掉 $\theta(Q-m)$。若 $\eta$ 与原始因素独立且均值零，则扣除后由任务及参照噪声贡献的方差为 $(1-\theta)^2v_S+\theta^2\operatorname{Var}(\eta)$。剩余的任务条件偏差为 $k(1-\theta)(S-m)$。这提供下一轮可形式化的比较：使两个干预获得同样的 MSE 改善，比较其条件失准是否相同。如果参照均分包含被比较的对手，独立性会丢失，需要重新计算协方差。这部分是纸面候选模型，本轮代码覆盖精确任务基准。

例如，若独立的参照样本有 $n$ 人，其个人成分方差也为 $v_L$，参照均分的噪声方差为 $v_L/n$。完整扣除使任务条件偏差归零，但在固定非零 $k$ 时，只有 $v_L/n<v_S$ 才严格降低 MSE。它把后续问题变成一个可测的选择：参照组要多大，是否值得全扣，是否应为更精确的参照支付成本。

另一个数学问题是把报告类从 $k(Y-m)$ 扩大到任意平方可积的 $f(Y)$。高斯条件均值的线性结构允许把 $f(Y)$ 分成对 $Y-m$ 的线性投影和正交残差。下一步需证明残差对两个损失贡献的都是非负平方项，才能将优化结论推广到这个更大的报告类。
