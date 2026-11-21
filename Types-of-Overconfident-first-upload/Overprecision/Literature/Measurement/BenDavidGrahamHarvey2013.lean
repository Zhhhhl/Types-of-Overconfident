import Overconfidence.Precision
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

/-!
# Ben-David, Graham & Harvey (2013): Managerial Miscalibration

原文：QJE 128(4), 1547–1584；作者提供的最终发表版：
https://people.duke.edu/~charvey/Research/Published_Papers/P110_Managerial_miscalibration.pdf
对应位置：§II.B, p.1553 Eq.(1)；§II.C, p.1554；Appendix Table A.1, p.1578。

本文件形式化测量公式及其代数推论，不证明样本回归、覆盖频率或因果关系。
L、U 为报告的第10和90百分位；z 是宽度到波动率的换算除数。
原文使用 2.65；这里将其作为该文的测量约定，不当作标准正态分位距的精确值。
一般 z>0 的定理可同样使用精确分位距，避免把数值近似误写成数学恒等式。
-/

noncomputable section
open MeasureTheory Overconfidence
open scoped BigOperators

namespace Overprecision.Literature.BenDavidGrahamHarvey2013

/-- [BGH1 原文 Eq.(1)] 报告区间的宽度；端点是否合法由 L≤U 控制。 -/
def width (L U : ℝ) : ℝ := U - L

/-- [BGH2 原文 Eq.(1)] 从分位区间推算的波动率 σ̂=(U−L)/z。 -/
def imputedVolatility (z L U : ℝ) : ℝ := width L U / z

/-- [BGH3 原文数值约定] 2.65 的精确有理数表示，不是正态分位定理。 -/
def paperDivisor : ℝ := 53 / 20

/-- [BGH4] 核查论文测量除数严格为正。 -/
theorem paperDivisor_pos : 0 < paperDivisor := by
  norm_num [paperDivisor]

/-- [BGH5 推论] 有序端点和正除数保证报告波动率非负。 -/
theorem imputedVolatility_nonneg {z L U : ℝ} (hz : 0 < z) (hLU : L ≤ U) :
    0 ≤ imputedVolatility z L U := by
  exact div_nonneg (sub_nonneg.mpr hLU) hz.le

/-- [BGH6 推论] 比较波动率等价于比较区间宽度；除以同一个正数不改方向。 -/
theorem imputedVolatility_lt_iff {z L₁ U₁ L₂ U₂ : ℝ} (hz : 0 < z) :
    imputedVolatility z L₁ U₁ < imputedVolatility z L₂ U₂ ↔
      width L₁ U₁ < width L₂ U₂ := by
  exact div_lt_div_iff_of_pos_right hz

/-- [BGH7 推论] 同时平移两端不改变波动率，区分位置乐观与精确度。 -/
theorem imputedVolatility_shift (z L U a : ℝ) :
    imputedVolatility z (L + a) (U + a) = imputedVolatility z L U := by
  unfold imputedVolatility width
  congr 1
  ring

/-- [BGH8 与本地模型的桥梁] 围绕 m 将两个端点乘以同一尺度 c，
先相减消去 m，再把 c 提出分子，故 σ̂_c=c σ̂。无需假设正态。 -/
theorem imputedVolatility_rescale (z L U m c : ℝ) :
    imputedVolatility z (m + c * (L-m)) (m + c * (U-m)) =
      c * imputedVolatility z L U := by
  unfold imputedVolatility width
  ring

/-- [BGH9 推论] 非退化区间在 c<1 下给出严格较低的报告波动率。
这个代数不等式只需 c<1；将变换后端点解释为有序的有效报告区间还要求 c≥0。 -/
theorem imputedVolatility_strict_contraction {z L U c : ℝ}
    (hz : 0 < z) (hLU : L < U) (hc : c < 1) (m : ℝ) :
    imputedVolatility z (m+c*(L-m)) (m+c*(U-m)) < imputedVolatility z L U := by
  rw [imputedVolatility_rescale]
  have hp : 0 < imputedVolatility z L U := div_pos (sub_pos.mpr hLU) hz
  nlinarith

/-- [BGH10 原文 §II.C] 相对误校准分数：同一调查日平均波动率减去个人波动率，
再除以该日横截面标准差 s。需要 s>0 才有通常标准化解释。 -/
def relativeMiscalibration (average s volatility : ℝ) : ℝ :=
  (average - volatility) / s

/-- [BGH11 推论] 标准差为正时，较窄区间产生更高的相对误校准分数。 -/
theorem relativeMiscalibration_order {average s v₁ v₂ : ℝ} (hs : 0 < s) :
    relativeMiscalibration average s v₁ < relativeMiscalibration average s v₂ ↔
      v₂ < v₁ := by
  unfold relativeMiscalibration
  rw [div_lt_div_iff_of_pos_right hs]
  constructor <;> intro h <;> linarith

/-- [BGH12 推论] 正分数仅表示报告波动率低于当日平均值；
不能由该定义推断它一定低于真实风险。 -/
theorem relativeMiscalibration_pos_iff {average s v : ℝ} (hs : 0 < s) :
    0 < relativeMiscalibration average s v ↔ v < average := by
  unfold relativeMiscalibration
  exact (div_pos_iff_of_pos_right hs).trans sub_pos

/-- [BGH13 原文附表标准化的数学性质] 横截面中心取样本平均时，分数总和为0。
真实使用仍需非空样本与正标准差；此恒等式本身不依赖 s>0。 -/
theorem sum_relativeMiscalibration {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) (s : ℝ) :
    (∑ i, relativeMiscalibration ((∑ j, v j) / Fintype.card ι) s (v i)) = 0 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Fintype.card_pos : 0 < Fintype.card ι))
  simp only [relativeMiscalibration, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ hn, sub_self, zero_div]

/-- [BGH14 原文 §II.B] n年平均收益的报告波动率，按原文规则乘以 √n 年化。 -/
def annualizedVolatility (n σ : ℝ) : ℝ := Real.sqrt n * σ

/-- [BGH15 推论] 年化后方差为 n σ²：先展开平方，再用 (√n)²=n。 -/
theorem annualizedVariance {n : ℝ} (hn : 0 ≤ n) (σ : ℝ) :
    (annualizedVolatility n σ)^2 = n * σ^2 := by
  rw [annualizedVolatility, mul_pow, Real.sq_sqrt hn]

/-- [BGH16 本地桥梁，新增推论] 报告分布采用已有保均值收缩时，
实际积分定义的方差同步按 c² 缩放；不只是测量公式的符号类比。
恒等式使用 Lean 的总定义积分；通常的有限方差解释还要求中心平方可积。 -/
theorem contraction_variance_bridge {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) (c : ℝ) :
    Overconfidence.variance P (contraction P X c) = c^2 * Overconfidence.variance P X :=
  variance_contraction P hX c

end Overprecision.Literature.BenDavidGrahamHarvey2013
