import Overprecision.NoisyBenchmark.Coverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# 高斯预测区间的中心偏移与覆盖率

保持半宽不变，把区间中心移离真实均值，只会降低区间内的高斯概率。
这样可以分别控制两种误差：报告半宽太小，或者主观预测中心偏离真实条件均值。
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Overprecision.PeerBenchmark

/-- 离零更远时，居中高斯密度弱下降。先比较指数，再乘非负的归一化常数。 -/
private theorem gaussianPDFReal_le_of_sq_le (v : ℝ≥0) {x y : ℝ}
    (h : x ^ 2 ≤ y ^ 2) : gaussianPDFReal 0 v y ≤ gaussianPDFReal 0 v x := by
  simp only [gaussianPDFReal_def, sub_zero]
  apply mul_le_mul_of_nonneg_left
  · exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg h) (by positivity))
  · positivity

/-- 对向右移动的区间，把右边新增的一段和左边移除的一段对齐比较。
定向区间积分满足可加性，因此移动距离超过原区间长度时仍可用同一等式。 -/
private theorem gaussian_shifted_integral_le_of_nonneg (v : ℝ≥0) {r d : ℝ}
    (hr : 0 ≤ r) (hd : 0 ≤ d) :
    (∫ x in d-r..d+r, gaussianPDFReal 0 v x) ≤
      ∫ x in (-r)..r, gaussianPDFReal 0 v x := by
  let f := gaussianPDFReal 0 v
  have hf : Integrable f := integrable_gaussianPDFReal 0 v
  have hcont : Continuous f := by unfold f gaussianPDFReal; fun_prop
  have hrcont : Continuous (fun t : ℝ => f (t+r)) :=
    hcont.comp (continuous_id.add continuous_const)
  have hlcont : Continuous (fun t : ℝ => f (t-r)) :=
    hcont.comp (continuous_id.sub continuous_const)
  -- 同样从 t=0 走到 t=d。右边的点 r+t 离零至少和左边的点 -r+t 一样远。
  have hstrip : (∫ t in (0 : ℝ)..d, f (t+r)) ≤ ∫ t in (0 : ℝ)..d, f (t-r) := by
    apply intervalIntegral.integral_mono_on hd (hrcont.intervalIntegrable 0 d)
      (hlcont.intervalIntegrable 0 d)
    intro t ht
    apply gaussianPDFReal_le_of_sq_le v
    nlinarith [mul_nonneg ht.1 hr]
  rw [intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_sub_right,
    zero_add, zero_sub] at hstrip
  -- 两种拆分都从 -r 积到 d+r。相减后得到新旧区间的积分差。
  have hcenter := intervalIntegral.integral_add_adjacent_intervals
    (a := -r) (b := r) (c := d+r) hf.intervalIntegrable hf.intervalIntegrable
  have hshift := intervalIntegral.integral_add_adjacent_intervals
    (a := -r) (b := d-r) (c := d+r) hf.intervalIntegrable hf.intervalIntegrable
  change (∫ x in d-r..d+r, f x) ≤ ∫ x in (-r)..r, f x
  linarith

/-- 固定非负半宽时，任意偏移的闭区间的高斯质量至多等于居中区间。 -/
theorem gaussian_shifted_interval_le_centered {v : ℝ≥0} (hv : v ≠ 0) {r : ℝ}
    (hr : 0 ≤ r) (d : ℝ) :
    gaussianReal 0 v (Icc (d-r) (d+r)) ≤ gaussianReal 0 v (Icc (-r) r) := by
  -- Lebesgue 测度下端点质量为零，可将密度的集合积分改写为区间积分。
  rw [gaussianReal_apply_eq_integral 0 hv, gaussianReal_apply_eq_integral 0 hv,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show d-r ≤ d+r by linarith),
    ← intervalIntegral.integral_of_le (show -r ≤ r by linarith)]
  apply ENNReal.ofReal_le_ofReal
  by_cases hd : 0 ≤ d
  · exact gaussian_shifted_integral_le_of_nonneg v hr hd
  · -- 向左移动可反射为向右移动。居中高斯密度是偶函数。
    have hEven (x : ℝ) : gaussianPDFReal 0 v (-x) = gaussianPDFReal 0 v x := by
      simp [gaussianPDFReal]
    have hReflect := intervalIntegral.integral_comp_neg
      (a := d-r) (b := d+r) (gaussianPDFReal 0 v)
    simp_rw [hEven] at hReflect
    rw [show -(d+r) = -d-r by ring, show -(d-r) = -d+r by ring] at hReflect
    rw [hReflect]
    exact gaussian_shifted_integral_le_of_nonneg v hr (by linarith)

/-- 只要报告方差低于真实误差方差，任何中心偏移下的覆盖率都严格低于名义值。
先把偏移修正，得到实际覆盖率的上界，再与对应的标准正态名义区间比较。 -/
theorem gaussian_shifted_nominal_undercoverage {vHat vTrue : ℝ≥0} (hvar : vHat < vTrue)
    {z : ℝ} (hz : 0 < z) (d : ℝ) :
    gaussianReal 0 vTrue (Icc (d-z * Real.sqrt vHat) (d+z * Real.sqrt vHat)) <
      gaussianReal 0 1 (Icc (-z) z) := by
  have hv : vTrue ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hvar)
  exact (gaussian_shifted_interval_le_centered hv
    (mul_nonneg hz.le (Real.sqrt_nonneg _)) d).trans_lt
    (NoisyBenchmark.gaussian_nominal_undercoverage hvar hz)

end Overprecision.PeerBenchmark
