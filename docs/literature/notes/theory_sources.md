# 两篇理论论文：来源核对和形式化边界

核对日期：2026-11-17，新加坡时间。以下编号页码均指作者提供的正式刊印版，不使用搜索结果摘要替代原式。

## 1. Daniel, Hirshleifer & Subrahmanyam (1998)

**书目信息。** Kent Daniel, David Hirshleifer, Avanidhar Subrahmanyam. *Investor Psychology and Security Market Under- and Overreactions*. Journal of Finance 53(6), 1839–1885. DOI: [10.1111/0022-1082.00077](https://doi.org/10.1111/0022-1082.00077)。

**实际核对来源。** [作者 Kent Daniel 提供的刊印版 PDF](https://www.kentdaniel.net/papers/published/jf98.pdf)，47 页。重点为 Appendix C，印刷页 1873–1875，PDF 第 35–37 页（从 1 开始）。这个版本可读；另一所大学提供的 58 页排印稿存在字符编码问题，因此没有依赖其乱码文本确定公式。

**分类。** 行为金融理论；私人信号过度精确；确认信息引起的自归因偏差；短期收益延续。

**文件。** `Overprecision/Literature/Theory/DanielHirshleiferSubrahmanyam1998.lean`。

### 研究思路和取用范围

本文用私人信号精度高估和非对称的信心更新解释价格反应。形式化选择附录中的离散模型：真实终值为 ±1，先验等概率；私人和公共信号有真实正确率 p、q；公共信号确认私人信号时，当事人把私人正确率上调为 pC。这里 precision 是二元信号的正确率，不能直接解释成正态噪声方差的倒数。

我们完成 C17 的有限概率计算与正号证明。没有声称完成正态模型的条件期望推导、整个一般均衡、所有 Proposition 或多期自相关结论。

### 数学过程与 Lean 对照

1. **从八个状态归并出四个信号状态。** C9–C12 给出真实终值与两个信号的联合概率。把终值求和，同向信号组合 HU 或 LD 各自的概率为

   $$
   \frac{A(p,q)}2,\quad A(p,q)=pq+(1-p)(1-q),
   $$

   反向组合 HD 或 LU 各自概率为

   $$
   \frac{D(p,q)}2,\quad D(p,q)=p(1-q)+(1-p)q.
   $$

   `confirmMass`、`disconfirmMass`、`pairExpectation` 明确定义这四状态的加权和。`masses_nonneg` 从 0≤p,q≤1 证明每个权重非负；`masses_sum` 展开乘法证明 A+D=1；`expectation_const` 证明此期望保持常数。这里不是一个只假设“期望具有某性质”的逻辑结构。

2. **贝叶斯比例与价格。** C3 的第一次利好后验为

   $$
   \frac{p/2}{p/2+(1-p)/2}=p.
   $$

   `first_bayes_probability` 先证明分母为 1/2 再化简。终值为 ±1，后验上升概率为 r 时，价格期望为 r−(1−r)=2r−1。因此 C6 给出 P1=±(2p−1)。

   确认时由 C4 得到上升概率 pC q/A(pC,q)，通分得到 C7 的价格 (pC+q−1)/A(pC,q)。未确认时由 C5 得到 p(1−q)/D(p,q)，通分得到 C8 的价格 (p−q)/D(p,q)。对应 `confirm_price_from_probability`、`disconfirm_price_from_probability`。这两条是论文贝叶斯比例的代数检验，未单独建立通用的测度条件概率定理。

3. **价格和收益。** `firstPrice`、`secondPrice` 按四个信号组合定义上述价格，负向组合使用符号对称性。`secondReturn` 定义 ΔP2=P2−P1；ΔP1=P1 因为 P0=0。

4. **不能把零均值当成假设。** 对称状态有相同真实概率和相反价格。展开四项后正负抵消，得到 E[ΔP1]=E[ΔP2]=0。代码中的 `first_return_mean_zero` 和 `second_return_mean_zero` 用展开和环恒等式证明。

5. **C17 主计算。** 从协方差的实际定义出发：

   $$
   \operatorname{Cov}(\Delta P_1,\Delta P_2)
   =E[\Delta P_1\Delta P_2]-E[\Delta P_1]E[\Delta P_2].
   $$

   用上一步消去均值乘积，展开四状态期望，两个正分母通分，得到

   $$
   \operatorname{Cov}(\Delta P_1,\Delta P_2)
   =\frac{2q(2p-1)(p_C-p)(1-q)}{A(p_C,q)}.
   $$

   `return_covariance_formula` 对应这一步；`confirmMass_original_denominator` 证明 A(pC,q)=pC(2q−1)+(1−q)，与论文 C17 的分母完全相同。

6. **严格正号。** 若 1/2<p<pC≤1 且 0<q<1，则分子中的每个因子严格为正，分母也严格为正，因此协方差>0。`return_covariance_pos` 先检查可行区间和分母，再使用正数乘除法。论文以有信息的 q>1/2 讨论，这个代数结论实际只需要更弱的 0<q<1。

7. **无偏差基准。** pC=p 时分子因子 pC−p=0，得到协方差为零。对应 `return_covariance_calibrated`。

**经济含义。** 被确认后对旧私人信号更加确信，可以让后一期价格变化延续前一期方向。该结论由真实状态概率评价，而不是从主观概率计算一个自证的“利润”。它也不等于证明投资者实际获利更多。

## 2. Odean (1998)

**书目信息。** Terrance Odean. *Volume, Volatility, Price, and Profit When All Traders Are Above Average*. Journal of Finance 53(6), 1887–1934. DOI: [10.1111/0022-1082.00078](https://doi.org/10.1111/0022-1082.00078)。

**实际核对来源。** [作者 Berkeley 站点的刊印版 PDF](https://faculty.haas.berkeley.edu/odean/papers%20current%20versions/vvpp.pdf)，48 页。重点为 §III.B 印刷页 1903（PDF 第17页）的精度设定、Appendix C 印刷页 1925（PDF 第39页）的 C2/C3/C6；同时核对 p1898 关于多信号后验精度的条件。

**分类。** 行为金融理论；信息精度误判；信号权重和风险资产需求；固定价格下的局部比较静态。

**文件。** `Overprecision/Literature/Theory/Odean1998.lean`。

### 模型符号

- hv>0：真实终值先验精度，即先验方差倒数。
- he>0：真实私人信号噪声精度。
- h：当事人对先验精度的乘数，原文通常 h≤1。
- k：当事人对私人信号精度的乘数，原文通常 k≥1。
- y：观察到的私人信号。
- price：本文件局部分析中固定的价格。
- a>0：绝对风险厌恶系数。

### 论文公式与新增数学推论

1. **原文 C2/C3 的闭式函数。** 主观后验精度 T=h hv+k he，后验均值 m=(k he/T)y，后验方差 v=1/T。对应 `subjectivePrecision`、`signalWeight`、`posteriorMean`、`posteriorVariance`。我们从原文给出的闭式参数函数开始；没有把正态条件分布推导谎称为已经形式化。

2. **后验精度判断需要两个偏差共同决定。** 把 T 与真实精度 hv+he 比较：

   $$
   T>h_v+h_e
   \iff (k-1)h_e>(1-h)h_v.
   $$

   `precision_gt_calibrated_iff` 用展开和移项证明。两边精度为正时取倒数，方向反转，因此主观方差低于真实方差也与同一条件等价。对应 `posterior_variance_lt_calibrated_iff`。

3. **先验正确的特例。** h=1 时，k>1、he>0 使 (k−1)he>0，所以后验方差严格低估。对应 `posterior_variance_lt_of_signal_overprecision`。

4. **信号被过度加权是另一个条件。** 主观信号权重与真实权重之差为

   $$
   \frac{k h_e}{h h_v+k h_e}-\frac{h_e}{h_v+h_e}
   =\frac{(k-h)h_vh_e}{(h h_v+k h_e)(h_v+h_e)}.
   $$

   `signal_weight_difference` 先通分再因式分解；正分母下，k>h 保证权重更大。注意它不等价于后验总精度更高。

5. **新增反例。** hv=4、he=1、h=1/4、k=2：主观信号权重2/3>1/5，但主观后验方差1/3>1/5。严重低估先验信息可以超过高估私人信号信息的作用。`signal_overweight_without_posterior_overprecision` 直接用有理数运算核验。

6. **C6 需求和固定价格比较。** 原文需求 x=(m−price)/(a v)。代入上述 m,v 并消去 T，得到

   $$
   x=\frac{k h_e y-price(h h_v+k h_e)}a.
   $$

   `demand_expanded` 对应代入。固定其余变量，把 k 从 k1 提高至 k2，则

   $$
   x(k_2)-x(k_1)=\frac{(k_2-k_1)h_e(y-price)}a.
   $$

   `demand_difference` 是新增局部比较静态，`demand_increases_of_signal_above_price` 给出 y>price 时的严格上升。这不等于论文中价格内生、市场结构改变时的总成交量定理。

7. **新增的局部最优性解释。** 明确定义二次目标

   $$
   CE(x)=x(m-price)-\frac{a v}{2}x^2.
   $$

   不是直接假设需求最优，而是实际证明完全平方恒等式：

   $$
   CE\!\left(\frac{m-price}{av}\right)-CE(x)
   =\frac{av}{2}\left(x-\frac{m-price}{av}\right)^2.
   $$

   `certainty_equivalent_gap` 用通分和环恒等式证明；a,v>0 时右侧非负，所以对所有 x 都有全局最优性。`subjective_demand_globally_optimal` 把 C2/C3 的矩代回去，连接 C6。这只是二次均值—方差目标的证明；没有在本文件重新证明正态-CARA 指数效用积分与此目标的等价，也没有证明均衡存在。

**研究启示。** 应区分“高估私人信号精度”“对私人信号过度加权”“后验分布过窄”。在先验偏差也存在时，它们不是同一个参数条件。若后续模型同时允许先验误判与信号误判，应保留 h 和 k 两个参数，避免把全部现象压成单一收缩系数。

## 3. 与本地库及审计的衔接

这两个文件使用实数、真实的有限概率加权和、有理函数及完全平方证明。DHS 的离散信号准确率和 Odean 的信息精度属于不同建模层，不能不加说明地等同于本地 `Overconfidence.contraction` 的缩放系数 c。它们为进一步连接“信息处理偏差 → 后验分布 → 选择”提供来源可追踪的前端。

两文件均只依赖 Mathlib 的实数和代数证明工具，保持一篇一文件。文件开头记录原文、版本、页码、公式号和覆盖边界；DHS/OD 编号逐条连接上述过程。最终编译、声明数量和公理审计以主任务生成的统一验证记录为准。
