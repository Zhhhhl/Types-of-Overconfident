import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odean (1998)：信号精度、后验方差与固定价格下的需求

论文：Volume, Volatility, Price, and Profit When All Traders Are Above Average,
Journal of Finance 53(6), 1887–1934, DOI 10.1111/0022-1082.00078。
作者站正式版：https://faculty.haas.berkeley.edu/odean/papers%20current%20versions/vvpp.pdf
已核对 §III.B p1903，Appendix C p1925，式 C2/C3/C6；另核对 p1898 对多信号后验精度的条件。

覆盖：原文 C2/C3 的条件矩闭式表达式及其代数比较；C6 需求的展开和固定价格比较；
二次均值—方差目标的完全平方最优性证明。后者是对 C6 的局部数学解释，
不是声称已形式化原文 CARA 正态积分、信息购买均衡或“全市场成交量上升”。
也没有把 C2/C3 作为概率条件期望定理来证明；本文件从论文的闭式参数函数出发。

符号：hv>0 为终值先验精度，he>0 为真实信号噪声精度，
h 为主观先验精度乘数，k 为主观信号精度乘数；论文通常 h≤1,k≥1。
y 是信号实现，price 是这里固定的资产价格，a>0 是绝对风险厌恶系数。
precision 是方差的倒数，区别于 DHS 离散模型的“信号正确率”。
-/

noncomputable section
namespace Overprecision.Literature.Odean1998

/-- [OD1, C3] 主观后验总精度：先验精度与信号精度相加。 -/
def subjectivePrecision (hv he h k : ℝ) : ℝ := h*hv+k*he

/-- [OD2, C3] 主观后验方差，等于总精度的倒数。 -/
def posteriorVariance (hv he h k : ℝ) : ℝ := 1 / subjectivePrecision hv he h k

/-- [OD3, C2] 私人信号权重。先验均值取0，如原文。 -/
def signalWeight (hv he h k : ℝ) : ℝ := k*he / subjectivePrecision hv he h k

/-- [OD4, C2] 主观后验均值 = 信号权重 × 信号实现。 -/
def posteriorMean (hv he h k y : ℝ) : ℝ := signalWeight hv he h k * y

/-- [OD5, C6] 给定价格、给定信念的风险资产需求。
不把这里固定的 price 误当成已经解出的内生均衡价格。 -/
def demand (hv he h k y price a : ℝ) : ℝ :=
  (posteriorMean hv he h k y - price) / (a * posteriorVariance hv he h k)

/-- [OD6] 所有除法的经济可行性：h≥0,k>0,hv>0,he>0 ⇒ 总精度>0。 -/
theorem subjectivePrecision_pos {hv he h k : ℝ}
    (hv0 : 0 < hv) (he0 : 0 < he) (hh : 0 ≤ h) (hk : 0 < k) :
    0 < subjectivePrecision hv he h k := by
  exact add_pos_of_nonneg_of_pos (mul_nonneg hh hv0.le) (mul_pos hk he0)

/-- [OD7] 正常校准 h=k=1 时，精度恢复 hv+he。 -/
theorem calibrated_precision (hv he : ℝ) : subjectivePrecision hv he 1 1 = hv+he := by
  simp [subjectivePrecision]

/-- [OD8] 后验精度更高的充要条件。
逐项移项：h hv+k he > hv+he ↔ (k−1)he > (1−h)hv。
因此只知道 k>1，若同时严重低估先验精度，仍不能断言后验更精确。 -/
theorem precision_gt_calibrated_iff (hv he h k : ℝ) :
    hv+he < subjectivePrecision hv he h k ↔ (1-h)*hv < (k-1)*he := by
  unfold subjectivePrecision
  constructor <;> intro ht <;> nlinarith

/-- [OD9] 主观后验方差小于真实后验方差 iff 精度高估。
先利用两个正分母交叉相乘，再调用 OD8，故方向反转有明确依据。 -/
theorem posterior_variance_lt_calibrated_iff {hv he h k : ℝ}
    (hv0 : 0 < hv) (he0 : 0 < he) (hh : 0 ≤ h) (hk : 0 < k) :
    posteriorVariance hv he h k < 1/(hv+he) ↔ (1-h)*hv < (k-1)*he := by
  unfold posteriorVariance
  rw [div_lt_div_iff₀ (subjectivePrecision_pos hv0 he0 hh hk) (add_pos hv0 he0)]
  simpa only [one_mul] using precision_gt_calibrated_iff hv he h k

/-- [OD10] 当先验保持正确 (h=1)，k>1 足以严格压低后验方差。 -/
theorem posterior_variance_lt_of_signal_overprecision {hv he k : ℝ}
    (hv0 : 0 < hv) (he0 : 0 < he) (hk : 1 < k) :
    posteriorVariance hv he 1 k < 1/(hv+he) := by
  apply (posterior_variance_lt_calibrated_iff hv0 he0 (by norm_num)
    (by linarith : 0 < k)).mpr
  simpa using mul_pos (sub_pos.mpr hk) he0

/-- [OD11] 信号权重的准确差额；通分后分子为 (k−h)hv he。 -/
theorem signal_weight_difference (hv he h k : ℝ)
    (ht : subjectivePrecision hv he h k ≠ 0) (hb : hv+he ≠ 0) :
    signalWeight hv he h k - he/(hv+he) =
      (k-h)*hv*he / (subjectivePrecision hv he h k*(hv+he)) := by
  unfold signalWeight
  field_simp
  unfold subjectivePrecision
  ring

/-- [OD12] k>h 表示相对于先验过度加权私人信号。
此结果与 OD9 的“后验方差被低估”不是同一个条件。 -/
theorem signal_weight_gt_calibrated {hv he h k : ℝ}
    (hv0 : 0 < hv) (he0 : 0 < he) (hh : 0 ≤ h) (hk : h < k) :
    he/(hv+he) < signalWeight hv he h k := by
  have ht := subjectivePrecision_pos hv0 he0 hh (lt_of_le_of_lt hh hk)
  rw [← sub_pos, signal_weight_difference hv he h k (ne_of_gt ht)
    (ne_of_gt (add_pos hv0 he0))]
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr hk) hv0) he0)
    (mul_pos ht (add_pos hv0 he0))

/-- [OD13, 新增反例] k=2>1，但低估先验 (h=1/4) 导致后验方差1/3>1/5；
与此同时私人信号权重2/3>1/5。说明两种判断不等价。 -/
theorem signal_overweight_without_posterior_overprecision :
    signalWeight 4 1 (1/4) 2 > (1/5 : ℝ) ∧
      posteriorVariance 4 1 (1/4) 2 > (1/5 : ℝ) := by
  norm_num [signalWeight, posteriorVariance, subjectivePrecision]

/-- [OD14, C2/C3代入C6] 需求化简成 [k he y − price(h hv+k he)]/a。
代入后验均值和方差，然后消去非零总精度。 -/
theorem demand_expanded (hv he h k y price a : ℝ)
    (ht : subjectivePrecision hv he h k ≠ 0) (ha : a ≠ 0) :
    demand hv he h k y price a =
      (k*he*y-price*subjectivePrecision hv he h k)/a := by
  unfold demand posteriorMean signalWeight posteriorVariance
  field_simp

/-- [OD15, 新增比较静态] 固定价格、先验及信号，增加 k 的需求变化：
Δx=(k₂−k₁)he(y−price)/a。因此买入还是卖出由 y−price 决定。 -/
theorem demand_difference (hv he h k₁ k₂ y price a : ℝ)
    (ht₁ : subjectivePrecision hv he h k₁ ≠ 0)
    (ht₂ : subjectivePrecision hv he h k₂ ≠ 0) (ha : a ≠ 0) :
    demand hv he h k₂ y price a - demand hv he h k₁ y price a =
      (k₂-k₁)*he*(y-price)/a := by
  rw [demand_expanded hv he h k₂ y price a ht₂ ha,
    demand_expanded hv he h k₁ y price a ht₁ ha]
  unfold subjectivePrecision
  ring

/-- [OD16] 信号高于固定价格时，k 严格增大使需求严格上升。 -/
theorem demand_increases_of_signal_above_price {hv he h k₁ k₂ y price a : ℝ}
    (hv0 : 0 < hv) (he0 : 0 < he) (hh : 0 ≤ h) (hk₁ : 0 < k₁)
    (hk : k₁ < k₂) (hy : price < y) (ha : 0 < a) :
    demand hv he h k₁ y price a < demand hv he h k₂ y price a := by
  rw [← sub_pos, demand_difference hv he h k₁ k₂ y price a
    (ne_of_gt (subjectivePrecision_pos hv0 he0 hh hk₁))
    (ne_of_gt (subjectivePrecision_pos hv0 he0 hh (lt_trans hk₁ hk))) (ne_of_gt ha)]
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr hk) he0) (sub_pos.mpr hy)) ha

/-- [OD17, 新增局部解释] 给定均值 m、方差 v、价格和风险厌恶 a 的二次目标。
是正态-CARA 决策的均值—方差表达；本文件不证明其与指数效用积分的等价。 -/
def certaintyEquivalent (m v price a x : ℝ) : ℝ :=
  x*(m-price) - a*v/2*x^2

/-- [OD18] 完全平方：最优量 x*=(m−price)/(a v)，
CE(x*)−CE(x)=(a v/2)(x−x*)²。
先代入定义、通分，再由环恒等式证明，完全不假设“x*最优”。 -/
theorem certainty_equivalent_gap (m v price a x : ℝ) (ha : a ≠ 0) (hv : v ≠ 0) :
    certaintyEquivalent m v price a ((m-price)/(a*v)) -
      certaintyEquivalent m v price a x =
      a*v/2*(x-(m-price)/(a*v))^2 := by
  unfold certaintyEquivalent
  field_simp
  ring

/-- [OD19] a,v>0 时平方差非负，因此对每一个实数头寸 x 都有全局最优性。 -/
theorem demand_globally_optimal (m price x : ℝ) {a v : ℝ}
    (ha : 0 < a) (hv : 0 < v) :
    certaintyEquivalent m v price a x ≤
      certaintyEquivalent m v price a ((m-price)/(a*v)) := by
  rw [← sub_nonneg, certainty_equivalent_gap m v price a x (ne_of_gt ha) (ne_of_gt hv)]
  exact mul_nonneg (by positivity) (sq_nonneg _)

/-- [OD20] 将 C2/C3 的主观矩代入 OD19，证明 C6 是该二次目标的全局最优解。 -/
theorem subjective_demand_globally_optimal (hv he h k y price a x : ℝ)
    (ht : 0 < subjectivePrecision hv he h k) (ha : 0 < a) :
    certaintyEquivalent (posteriorMean hv he h k y) (posteriorVariance hv he h k)
      price a x ≤
    certaintyEquivalent (posteriorMean hv he h k y) (posteriorVariance hv he h k)
      price a (demand hv he h k y price a) := by
  exact demand_globally_optimal _ _ _ ha (one_div_pos.mpr ht)

end Overprecision.Literature.Odean1998
