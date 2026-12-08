# Moore & Healy (2008)：联合概率模型、条件均值与任务平均误差

## 原文与本次阅读范围

Don A. Moore and Paul J. Healy. *The Trouble With Overconfidence*. Psychological Review, 115(2), 502–517 (2008). DOI: [10.1037/0033-295X.115.2.502](https://doi.org/10.1037/0033-295X.115.2.502)。阅读的是[作者提供的发表版](https://healy.econ.ohio-state.edu/papers/Moore_Healy-TroubleWithOverconfidence.pdf)，重点核对 pp.502–506 的概念和回归型估计，以及 p.510 的测量说明。

原文区分平均表现高估、相对表现高估、信念过窄，并讨论它们在测量上的混淆。p.506 的 Overprecision 段同时说明，其模型并未充分解释何时产生过度精确。因此本文件不能冠以“已证明作者完整的过度精确生成机制”。原文的样本统计和实验显著性没有被转换为公理或数值定理。

**作者勘误已纳入。** [Healy 的研究页](https://healy.econ.ohio-state.edu/research.php)明确更正 p.505 的回归系数：正确公式是 $\alpha=v_E/(v_S+v_L+v_E)$，刊印版分子误写为 $v_L+v_E$。本文件 MH12–MH16 使用更正公式，并核验它在零信号误差时恢复信号，以及随噪声方差上升而增大；没有把刊印错误直接形式化。

## 文件及声明身份

源码：[MooreHealy2008.lean](../../../Overprecision/Literature/Foundations/MooreHealy2008.lean)。原有 MH1–MH16 保留；本次扩展将“联合概率模型 → 条件期望公式 → 按任务状态计算实际平均误差”连接起来。下面分别注明原文模型、作者勘误和我们的补充证明。这里形式化的是指定正态基准中的条件均值与误差，不是论文全部结论，也不是完整后验分布。

| 编号 | 来源身份 | 数学内容 | Lean |
|---|---|---|---|
| MH1–MH5 | p.505 回归型表达式的代数部分 | 估计在先验与信号之间，误差和平方误差的分解 | `regressiveEstimate`、`estimation_error`、`below_signal_iff`、`between_prior_and_signal`、`squared_estimation_error` |
| MH6–MH8 | 基于概念区分的本地模型重构 | 均值偏差与离散度分开；纯过度精确的条件 | `separate_bias_and_dispersion`、`integrable_belief_centered_square`、`pure_overprecision_iff` |
| MH9–MH11 | 新增的标准矩分解 | 围绕固定中心的平方偏离由方差与中心偏差平方组成 | `quadraticMomentAbout`、`quadratic_moment_decomposition`、`belief_quadratic_moment` |
| MH12–MH16 | 作者勘误后的原文闭式函数及其推论 | 正确回归权重的界、零噪声恢复、权重差与严格单调性 | `correctedPriorWeight`、`corrected_weight_bounds`、`noiseless_estimate`、`corrected_weight_difference`、`corrected_weight_strictMono_noise` |

原有 MH1–MH5 的 `lam` 仍是一般代数参数。新增部分通过真实产品概率测度、联合高斯性及残差独立性，证明条件期望等于相应线性函数，再由 `self_condExp_signal` 将参数落实为作者更正后的系数。条件期望等式以几乎处处相等表达；本次没有证明完整的正态条件分布密度或后验方差公式。信号也没有被直接当作真实表现：“估计低于信号”与“实际低估”仍然分开。

公开版构建和传递公理审计的核验入口见 [验证说明](../../VERIFICATION.md)。

## 从数学步骤读 Lean

令估计 $g(m,y,\lambda)=\lambda m+(1-\lambda)y$。这里 $m$ 是先验均值，$y$ 是观察到的信号，$\lambda$ 是回归权重。Lean 标识符使用 `lam`，因为 `λ` 是语法关键字。

展开并消去 $y$，
$$
g-y=\lambda(m-y).
$$
`estimation_error` 用 `unfold` 展开定义，`ring` 核验多项式恒等式。若 $\lambda>0$，乘积负的充要条件是 $m-y<0$，所以 $g<y\iff m<y$。`below_signal_iff` 明确调用正因子的符号规则，而不靠直觉省略假设。

如果 $m\le y$ 且 $0\le\lambda\le1$，则
$$
g-m=(1-\lambda)(y-m)\ge0,\quad
y-g=\lambda(y-m)\ge0.
$$
Lean 中先用两个 `mul_nonneg` 建立乘积非负，再由 `nlinarith` 整理为区间界。

为了把位置与精确度分开，使用现有库的
$$
\widehat X=\mu+a+c(X-\mu),\quad \mu=E[X].
$$
均值为 $\mu+a$，方差为 $c^2V$，其中 $V=\operatorname{Var}(X)$。`separate_bias_and_dispersion` 分别调用已经证明的均值和方差定理；其中方差恒等式在 Lean 总定义积分下可用较弱假设，通常有限方差解释仍要求中心平方可积。`integrable_belief_centered_square` 则先减去主观均值，让 $a$ 消去，再将中心平方化为 $c^2(X-\mu)^2$，由原二阶可积性推出新二阶可积性。

在 $c\ge0,V>0$ 且相关矩有限时，本地**纯** `Overprecision` 满足
$$
\mathrm{Overprecision}(X,\widehat X)
\iff a=0\ \land\ c<1.
$$
正方向先由均值相同推出 $a=0$；再由 $c^2V<V$ 和 $V>0$ 排除 $c\ge1$。反方向逐一提供可积性、同均值和严格降方差。它没有声称“均值错误就不存在任何广义的过度精确”，只是精确表达当前库的纯定义。

最后考虑固定中心 $m$ 下的真实积分。平方展开给出
$$
(X-m)^2=(X-\mu)^2+2(\mu-m)(X-\mu)+(\mu-m)^2.
$$
`quadratic_moment_decomposition` 先证明 $E[X-\mu]=0$，再用积分线性性消去交叉项，因此
$$
E[(X-m)^2]=V+(\mu-m)^2.
$$
对 $\widehat X$ 代入、中心取真实均值 $\mu$，得到
$$
E[(\widehat X-\mu)^2]=a^2+c^2V.
$$
这说明单个平方偏离指标会把位置误差与离散程度加在一起，不能仅凭其数值识别两种偏差。这里评价的是**相对于固定中心的平方偏离**，不是 $E[(\widehat X-X)^2]$，也不是原文实证估计量的完整复刻。

作者更正后的系数进一步给出一条可直接核查的比较静态。设 $s=v_S+v_L>0$，两个误差方差为 $0\le e_1<e_2$。通分得到
$$
\frac{e_2}{s+e_2}-\frac{e_1}{s+e_1}
=\frac{(e_2-e_1)s}{(s+e_2)(s+e_1)}>0.
$$
`corrected_weight_difference` 负责通分恒等式，`corrected_weight_strictMono_noise` 分别证明分子和分母严格为正。误差信号越不可靠，就越向先验回归；这描述理性使用信息的比较静态，不是过度精确偏差的生成机制。

## 新增证明链：从一个共同的随机世界开始

下面的顺序适合第一次学习该模型的学生。先理解随机世界怎样生成，再理解参与者知道什么，最后才比较判断与实际表现。

### 1. 符号、生成过程与研究身份

令 $m=m_S$，并设
$$
S\sim N(m,v_S),\qquad L_i,L_j\sim N(0,v_L),\qquad E_i\sim N(0,v_E).
$$
这里 $N(\text{均值},\text{方差})$ 的第二个参数是方差。

| 符号 | 数学意义 | 经济或行为意义 | 对应代码 |
|---|---|---|---|
| $\Omega=\mathbb R^4$ | 四个随机因素的共同状态空间 | 同一次考试中的所有因素放在同一个世界内 | `State := Fin 4 → ℝ` |
| $\omega=(s,\ell_i,\ell_j,e)$ | 一个具体状态 | 任务环境、自己的发挥、他人的发挥与信号误差同时实现 | `coord k ω` |
| $P$ | 四个正态分布的产品概率测度 | 明确规定真实生成机制及其独立性 | `jointLaw`、`modelLaw` |
| $S=\omega_0$ | 第 0 个坐标 | 共同任务成分；越高通常表示任务越容易 | `task` |
| $L_i=\omega_1$ | 第 1 个坐标 | 自己相对于共同水平的能力、运气或发挥 | `coord 1` |
| $L_j=\omega_2$ | 第 2 个坐标 | 他人的个体成分 | `coord 2` |
| $E_i=\omega_3$ | 第 3 个坐标 | 自己对成绩的感觉误差 | `coord 3` |
| $X_i=S+L_i$ | 自己的成绩 | 真正需要预测的对象 | `selfScore` |
| $X_j=S+L_j$ | 他人的成绩 | 相对判断的比较对象 | `otherScore` |
| $Y_i=S+L_i+E_i$ | 自己的信号 | 做完考试但尚未公布成绩时的信息 | `signal` |
| $m$ | $S$ 的事前均值 | 原先预期的共同成绩水平 | `modelMeans m` |
| $v_S,v_L,v_E$ | 非负方差 | 对任务、个人表现及信号误差的不确定性 | `modelVariances vS vL vE` |
| $D=v_S+v_L+v_E$ | 信号总方差 | 用于成绩未公布阶段的回归分母 | `signal_variance` |
| $V=v_S+v_L$ | 自己成绩的方差 | 用于已知自己准确成绩时的回归分母 | `selfScore_variance` |
| $\alpha=v_E/D$ | 先验权重 | 新信号越不可靠，越依赖原来的判断 | `correctedPriorWeight` |
| $\beta=v_L/V$ | 根据自身成绩推断他人时的回归权重 | 自己的好成绩中有多少可能来自个人因素 | `other_condExp_self` 中的等价系数 |

**【原文】**成绩分解、带噪信号和正态信念是原文的说明性模型。实际考试分数有界，而此处正态模型是连续化的机制说明。

**【我们的明确化】**我们将四个因素构造成相互独立的产品分布，并采用“参与者使用的模型与真实生成机制一致”的正确指定贝叶斯基准。原文描述主观信念时，不应自动等同于已经给出了真实世界的完整概率模型；这一步是为比较实际平均误差明确补上的建模约定。若参与者的信念参数不同于真实参数，不能直接套用本节的误差公式。

联合分布具体是
$$
P=N(m,v_S)\otimes N(0,v_L)\otimes N(0,v_L)\otimes N(0,v_E).
$$
代码先定义 `Measure.pi`，再证明坐标分布和独立性；没有把这些条件写成待接受的公理。

| 已建立的事实 | 数学含义 | 声明 |
|---|---|---|
| 产品测度是概率测度 | $P(\Omega)=1$ | `jointLaw_probability`、`modelLaw_probability` |
| 坐标分布确实为所选正态分布 | 各因素的边际分布正确 | `coordinate_hasLaw` |
| 坐标均值和方差正确 | $E[\omega_k]=m_k$、$\operatorname{Var}(\omega_k)=v_k$ | `coordinate_mean`、`coordinate_variance` |
| 坐标相互独立 | 共同因素与个体、信号误差独立 | `coordinate_independent` |
| 整个向量联合高斯 | 可以使用高斯变量的线性变换与独立性结果 | `joint_gaussian` |
| 观察量的定义确实等于模型公式 | $X_i=S+L_i$ 等 | `model_observables` |

注意：独立的是 $S,L_i,L_j,E_i$，不是 $X_i,X_j$。后两者共享 $S$，所以通常相关。

### 2. 为什么 Lean 写成 $\sigma(Y_i)$，而不是直接写“$Y_i=y$”？

$\sigma(Y_i)$ 表示“只观察 $Y_i$ 所能获得的信息”。例如，知道 $Y_i$ 后，可以判断 $Y_i>6$ 是否发生；却不能据此确定 $S$ 和 $L_i$ 各是多少。

Lean 使用 `MeasurableSpace.comap signal inferInstance` 表示这组信息。后续 `taskSigma signal` 是同一个构造的简写；`taskSigma task` 表示 $\sigma(S)$。

条件期望
$$
E_P[X_i\mid\sigma(Y_i)]
$$
是一个由信号决定的随机变量。它回答：“对拥有相同信号信息的情形进行平均，真实成绩是多少？”

连续变量满足 $P(Y_i=y)=0$ 时，不能用 $P(A\cap\{Y_i=y\})/P(Y_i=y)$ 这种分式定义条件概率。Lean 采用测度论条件期望，避免这个问题。

代码中的 `f =ᵐ[P] g` 表示 $f=g$ 在 $P$-几乎所有状态成立，允许在一个概率为零的集合上不同。条件期望通常只能在这种意义下唯一。本节给出的线性函数是条件均值的一个明确版本；不应把它说成“任意版本在每个单点都相等”。按任务值 $s$ 读公式时，也是在使用这个明确版本，不是对零概率事件做除法。

### 3. 先算均值、方差和协方差

由于独立因素的交叉协方差为零，且 $L_i,L_j,E_i$ 均值为零，
$$
E[X_i]=E[X_j]=E[Y_i]=m.
$$
这对应 `selfScore_mean`、`otherScore_mean`、`signal_mean`。

计算信号方差：
$$
\begin{aligned}
\operatorname{Var}(Y_i)
&=\operatorname{Var}(S+L_i+E_i)\\
&=\operatorname{Var}(S)+\operatorname{Var}(L_i)+\operatorname{Var}(E_i)\\
&=v_S+v_L+v_E=D.
\end{aligned}
$$
第二步依赖独立性，不能对任意相关随机变量直接相加方差。

再算自身成绩与信号的协方差：
$$
\begin{aligned}
\operatorname{Cov}(X_i,Y_i)
&=\operatorname{Cov}(S+L_i,S+L_i+E_i)\\
&=\operatorname{Var}(S)+\operatorname{Var}(L_i)\\
&=v_S+v_L.
\end{aligned}
$$
为什么只剩这两项？展开后不同独立因素之间的协方差都为零，同一个因素与自身的协方差则是它的方差。

对于他人与自己的信号，只有共同任务因素重合：
$$
\operatorname{Cov}(X_j,Y_i)
=\operatorname{Cov}(S+L_j,S+L_i+E_i)=v_S.
$$
同样，
$$
\operatorname{Cov}(X_j,X_i)=v_S,\qquad
\operatorname{Var}(X_i)=v_S+v_L=V.
$$

| 公式 | Lean 声明 |
|---|---|
| $\operatorname{Cov}(X_i,Y_i)=v_S+v_L$ | `self_signal_covariance` |
| $\operatorname{Cov}(X_j,Y_i)=v_S$ | `other_signal_covariance` |
| $\operatorname{Cov}(X_j,X_i)=v_S$ | `other_self_covariance` |
| $\operatorname{Var}(Y_i)=D$ | `signal_variance` |
| $\operatorname{Var}(X_i)=V$ | `selfScore_variance` |

这些不是额外假设，而是由产品分布中的坐标矩和线性组合计算得到。共同工具是 `linearObs_mean`、`linearObs_covariance`、`linearObs_variance`。

### 4. 关键证明：把“回归公式”变成结论

设 $(U,W)$ 联合高斯，且二阶矩有限。我们要从概率性质推出 $E[U\mid\sigma(W)]$，而不是先把答案写成定义。

先选一个实数 $b$，满足
$$
\operatorname{Cov}(U,W)=b\operatorname{Var}(W).
$$
当 $\operatorname{Var}(W)>0$ 时，可以取
$$
b=\frac{\operatorname{Cov}(U,W)}{\operatorname{Var}(W)}.
$$

**步骤 A：构造残差。**令
$$
R=U-bW.
$$
它表示从 $U$ 中减去随 $W$ 线性变化的部分。

**步骤 B：证明残差与信号零协方差。**
$$
\begin{aligned}
\operatorname{Cov}(R,W)
&=\operatorname{Cov}(U-bW,W)\\
&=\operatorname{Cov}(U,W)-b\operatorname{Cov}(W,W)\\
&=\operatorname{Cov}(U,W)-b\operatorname{Var}(W)\\
&=0.
\end{aligned}
$$
代码用 `covariance_fun_sub_left`、`covariance_const_mul_left` 和 `covariance_self` 分别完成展开、提常数以及把自身协方差替换为方差。

**步骤 C：从零协方差得到独立。**
$(R,W)$ 是 $(U,W)$ 的线性变换，因此仍联合高斯。对于联合高斯变量，零协方差推出独立；一般分布不满足这个推论。

`gaussian_residual_indep` 先用连续线性映射证明联合高斯性，再调用 Mathlib 已证明的 `HasGaussianLaw.indepFun_of_covariance_eq_zero`。这一步真正用到了正态结构。

**步骤 D：观察信号不会改变独立残差的均值。**
$$
E[R\mid\sigma(W)]=E[R].
$$
这是 `condExp_indep_eq` 的内容。

**步骤 E：把已知的部分加回来。**
因为 $U=R+bW$，且 $bW$ 在观察 $W$ 后已经知道，
$$
\begin{aligned}
E[U\mid\sigma(W)]
&=E[R+bW\mid\sigma(W)]\\
&=E[R\mid\sigma(W)]+bW\\
&=E[R]+bW\\
&=E[U]-bE[W]+bW\\
&=\boxed{E[U]+b(W-E[W])}.
\end{aligned}
$$
代码 `gaussian_condExp_affine` 依次使用条件期望线性性、独立残差的条件均值，以及可测函数的条件期望等于自身。`gaussian_condExp_regression` 再把 $b$ 换成协方差与方差之比。以上等式均按条件期望的几乎处处意义理解。

**这与前一次讲解的“配方”有什么关系？**两种方法证明相同的条件均值，但路线不同。对 $U\sim N(m,v)$、$W=U+E$、$E\sim N(0,e)$，密度法在 $v,e>0$ 且 $U,E$ 独立时使用恒等式
$$
\frac{(x-m)^2}{v}+\frac{(y-x)^2}{e}
=\frac{v+e}{ve}\left(x-\frac{em+vy}{v+e}\right)^2
 +\frac{(y-m)^2}{v+e}.
$$
这个配方显示条件正态密度的中心是 $(em+vy)/(v+e)$。本次 Lean 不沿密度计算路线，而是用已证明的高斯独立性与条件期望，得到同一个中心。上述密度配方用于课堂对照，不能据此说代码已经证明完整后验分布或其密度；代码的正式结果是条件均值。残差路线也避免了在部分方差为零时直接写 $1/v$ 或 $1/e$。

### 5. 代回模型，得到三条条件均值

先看成绩尚未公布的阶段，信息都是 $\sigma(Y_i)$，且假设 $D>0$。

**自己的成绩。**代入
$E[X_i]=E[Y_i]=m$、$\operatorname{Cov}(X_i,Y_i)=v_S+v_L$、$\operatorname{Var}(Y_i)=D$，得到
$$
\begin{aligned}
E[X_i\mid\sigma(Y_i)]
&=m+\frac{v_S+v_L}{D}(Y_i-m)\\
&=\frac{v_E}{D}m+\frac{v_S+v_L}{D}Y_i\\
&=\boxed{\alpha m+(1-\alpha)Y_i}.
\end{aligned}
$$
第二步用到了 $D=v_S+v_L+v_E$，所以 $1-(v_S+v_L)/D=v_E/D$。

`self_condExp_signal` 把产品模型中算出的矩代入通用回归定理，再用 `field_simp` 和 `ring` 核验代数改写。这里的 $\alpha=v_E/D$ 与作者勘误一致，已经通过联合概率模型得出，不再只是定义一个形式相同的函数。

**他人的成绩，仍在同一个信息阶段。**
$$
\boxed{E[X_j\mid\sigma(Y_i)]=m+\frac{v_S}{D}(Y_i-m).}
$$
这是 `other_condExp_signal`。信号中自己的个体成分 $L_i$ 不能直接用来推断别人的个体成分 $L_j$，因此分子只剩共同因素方差 $v_S$。

**自己的准确成绩已知时。**若 $V>0$，只使用 $\sigma(X_i)$ 信息：
$$
\begin{aligned}
E[X_j\mid\sigma(X_i)]
&=m+\frac{v_S}{V}(X_i-m)\\
&=\boxed{\beta m+(1-\beta)X_i},\qquad \beta=\frac{v_L}{V}.
\end{aligned}
$$
这对应 `other_condExp_self`，与原文针对“已知自己的准确成绩”所讨论的回归机制一致。

**信息边界：**这里正式证明的是给定 $\sigma(X_i)$ 的条件均值，没有额外证明给定完整历史 $\sigma(X_i,Y_i)$ 或其他反馈信息时结果不变。因此使用“posterior 阶段”这个名称时，要同时说明当前信息集合是 $\sigma(X_i)$，不能把它扩张成完整动态学习史。

### 6. 按任务状态计算平均误差：先证明三个基础均值

现在研究者按共同任务因素 $S$ 来看结果。因为 $L_i,L_j,E_i$ 都与 $S$ 独立且均值为零，
$$
E[L_i\mid\sigma(S)]=E[L_j\mid\sigma(S)]=E[E_i\mid\sigma(S)]=0.
$$
于是
$$
E[X_i\mid\sigma(S)]=S,\qquad E[Y_i\mid\sigma(S)]=S.
$$
又因为
$$
X_i-X_j=(S+L_i)-(S+L_j)=L_i-L_j,
$$
所以
$$
E[X_i-X_j\mid\sigma(S)]=0.
$$
这里“平均相对优势为零”来自个体因素均值相同的对称基准，不是对现实中任意两个人的假设。

这些基础步骤对应 `condExp_task_score`、`condExp_task_signal`、`condExp_task_actual_gap`；模型坐标的可积性、零均值和独立性由 `model_coord_integrable`、`model_coord_zero_mean`、`model_coord_indep_task` 提供。

### 7. 第一条完整链：绝对估计的任务平均误差

令真正的贝叶斯估计为
$$
G_i=E[X_i\mid\sigma(Y_i)].
$$
上一节已经证明 $G_i=\alpha m+(1-\alpha)Y_i$ 几乎处处。实际误差是 $G_i-X_i$，不是 $G_i-Y_i$。

代入 $Y_i=X_i+E_i$：
$$
\begin{aligned}
G_i-X_i
&=\alpha m+(1-\alpha)(X_i+E_i)-X_i\\
&=\alpha(m-X_i)+(1-\alpha)E_i.
\end{aligned}
$$
再按任务因素取条件期望：
$$
\begin{aligned}
E[G_i-X_i\mid\sigma(S)]
&=\alpha\bigl(m-E[X_i\mid\sigma(S)]\bigr)
 +(1-\alpha)E[E_i\mid\sigma(S)]\\
&=\boxed{\alpha(m-S)}.
\end{aligned}
$$
最终声明是 `self_estimation_error_by_task`，其左侧含有真正的内层条件期望，而不是我们自行命名的估计函数：
$$
\boxed{
E\!\left[E[X_i\mid\sigma(Y_i)]-X_i\mid\sigma(S)\right]
=\alpha(m-S)\quad\text{a.e.}
}
$$
代码先调用 `self_condExp_signal`，再用 `condExp_congr_ae` 在外层条件期望中替换几乎处处相等的函数，最后接上 `task_estimation_error`。这一步把“贝叶斯公式”和“误差公式”连成了一条证明链。

若使用显式版本并写 $S=s$：

- $s>m$、$v_E>0$：平均误差为负，任务比预期容易时平均低估自己。
- $s<m$、$v_E>0$：平均误差为正，任务比预期困难时平均高估自己。
- $v_E=0$：$\alpha=0$，这项平均误差为零。

严格符号需要相应正方差条件；结论描述条件平均，不要求每个个体在每个状态都有相同符号。

### 8. 第二条完整链：同一 interim 信息下的相对判断误差

仍使用 $\sigma(Y_i)$，令
$$
G_i=E[X_i\mid\sigma(Y_i)],\qquad
G_j=E[X_j\mid\sigma(Y_i)].
$$
两条条件均值相减：
$$
\begin{aligned}
G_i-G_j
&=\left(\frac{v_S+v_L}{D}-\frac{v_S}{D}\right)(Y_i-m)\\
&=\frac{v_L}{D}(Y_i-m).
\end{aligned}
$$
这只是主观领先幅度。判断“高置”还必须减去实际领先幅度：
$$
\text{相对判断误差}=(G_i-G_j)-(X_i-X_j).
$$
因此，
$$
\begin{aligned}
E[(G_i-G_j)-(X_i-X_j)\mid\sigma(S)]
&=\frac{v_L}{D}\bigl(E[Y_i\mid\sigma(S)]-m\bigr)
 -E[X_i-X_j\mid\sigma(S)]\\
&=\frac{v_L}{D}(S-m)-0\\
&=\boxed{\frac{v_L}{D}(S-m)}.
\end{aligned}
$$
最终声明 `interim_placement_error_by_task` 的完整对象是
$$
\boxed{
E\!\left[
\bigl(E[X_i\mid\sigma(Y_i)]-E[X_j\mid\sigma(Y_i)]\bigr)
 -(X_i-X_j)\mid\sigma(S)
\right]
=\frac{v_L}{D}(S-m)\quad\text{a.e.}
}
$$
代码同时调用两条条件均值公式，先用 `filter_upwards` 在它们都成立的满概率集合上做代数运算，再用 `condExp_congr_ae` 和 `task_interim_placement_error` 完成外层平均。

若 $v_L>0$，容易任务 $s>m$ 对应正的平均相对误差，困难任务 $s<m$ 对应负的平均相对误差。这样可以在同一信息阶段精确说明“绝对估计误差与相对判断误差方向相反”。

### 9. 第三条完整链：给定自己准确成绩的相对误差

现在使用 $\sigma(X_i)$，自己的分数已知，别人仍需预测。令
$$
H_j=E[X_j\mid\sigma(X_i)]=m+\frac{v_S}{V}(X_i-m).
$$
主观领先幅度为
$$
\begin{aligned}
X_i-H_j
&=X_i-m-\frac{v_S}{V}(X_i-m)\\
&=\frac{v_L}{V}(X_i-m)\\
&=\beta(X_i-m).
\end{aligned}
$$
减去实际领先幅度后再取任务条件平均：
$$
\begin{aligned}
E[(X_i-H_j)-(X_i-X_j)\mid\sigma(S)]
&=\beta\bigl(E[X_i\mid\sigma(S)]-m\bigr)
 -E[X_i-X_j\mid\sigma(S)]\\
&=\boxed{\beta(S-m)}.
\end{aligned}
$$
最终声明 `posterior_placement_error_by_task` 是
$$
\boxed{
E\!\left[
\bigl(X_i-E[X_j\mid\sigma(X_i)]\bigr)-(X_i-X_j)
\mid\sigma(S)
\right]
=\frac{v_L}{v_S+v_L}(S-m)\quad\text{a.e.}
}
$$
这里分母是 $v_S+v_L$，上一节则是 $v_S+v_L+v_E$。两者使用不同信息，不能互换。代码通过 `other_condExp_self`、`condExp_congr_ae` 和 `task_posterior_placement_error` 连接。

### 10. 一个可以口头讲清楚的数值例子

取
$$
m=5,\qquad v_S=2,\quad v_L=2,\quad v_E=4.
$$
则
$$
D=8,\qquad \alpha=\tfrac12,\qquad \frac{v_L}{D}=\tfrac14,
\qquad \beta=\tfrac12.
$$
在成绩尚未公布的 interim 阶段，
$$
G_i=5+\tfrac12(Y_i-5),\qquad
G_j=5+\tfrac14(Y_i-5).
$$
按任务状态平均后：

| 任务状态 | 自己实际平均成绩 | 自己的平均估计 | 对别人的平均估计 | 绝对平均误差 | 相对平均误差 |
|---|---:|---:|---:|---:|---:|
| 容易：$s=8$ | 8 | 6.5 | 5.75 | -1.5 | 0.75 |
| 困难：$s=2$ | 2 | 3.5 | 4.25 | 1.5 | -0.75 |

解释容易任务这一行：你平均把自己的表现估低了，但对别人的表现估得更低，于是仍然高估自己的相对优势。这不是矛盾，两个判断使用不同的比较基准。

准确成绩已知、信息改为 $\sigma(X_i)$ 后，任务条件下的相对平均误差分别变成 $1.5$ 和 $-1.5$。这组数字只是公式的教学例子，不是论文实验数据。

### 11. 已形式化的内容与仍然不能声称的内容

| 内容 | 身份 | 对应范围 |
|---|---|---|
| 成绩由共同成分与个人成分组成，信号有噪声 | 原文说明性模型 | `modelLaw` 与 `model_observables` 给出明确概率实现 |
| 四个因素独立，主观模型与真实生成过程一致 | 我们为严谨比较明确采用的基准 | 产品测度、坐标独立性及同一个 $P$ |
| $\alpha=v_E/D$ | 作者勘误 | 原有系数核验；新增 `self_condExp_signal` 从概率模型导出 |
| 残差正交、联合高斯推出独立、从而推导条件均值 | 标准概率结果与我们的证明组织 | `gaussian_residual_indep`、`gaussian_condExp_affine` |
| 三条任务条件平均误差等式 | 对原机制的明确数学展开 | 三个 `*_error_by_task` 定理，含真正的嵌套条件期望 |
| 每个个体每次都会低估或高置 | 不属于已证结论 | 已证的是条件平均关系 |
| 完整后验分布、密度及后验方差 | 不在本次形式化覆盖范围 | 配方法仅作教学对照 |
| 给定完整历史 $\sigma(X_i,Y_i)$ 的更新 | 不在本次形式化覆盖范围 | 当前 posterior 公式明确只给定 $\sigma(X_i)$ |
| 过度精确怎样产生 | 原文也承认解释有限 | 本次正确指定的贝叶斯基准不生成这类失准机制 |
| 实验统计、估计值和显著性 | 原文实证内容 | 没有被转换为假设或被 Lean 重新验证 |

原有 $\widehat X=\mu+a+c(X-\mu)$ 的均值—方差操作化继续保留，仍属于另外一层补充模型。不能因为点估计 $G_i$ 向先验回归，就把它的系数直接当作这个主观分布的收缩参数 $c$；条件点估计、条件不确定性和失准的主观分布是不同对象。
