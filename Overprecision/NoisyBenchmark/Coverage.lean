import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic.Linarith

/-!
# 高斯预测区间的实际覆盖率

设实际预测误差服从均值为零、方差为 `vTrue` 的高斯分布。报告者用较小的
`vHat` 构造半宽为 `z * √vHat` 的对称预测区间。名义覆盖率是标准高斯在
`[-z,z]` 内的概率。以下直接比较实际与名义的概率质量。
-/

open MeasureTheory Set ProbabilityTheory
open scoped NNReal

namespace Overprecision.NoisyBenchmark

/-- 将实际高斯标准化。对正的标准差做除法时，两条区间端点不等式保持方向。 -/
theorem gaussian_centered_interval_standardize (v : ℝ≥0) (hv : v ≠ 0) (r : ℝ) :
    gaussianReal 0 v (Icc (-r) r) =
      gaussianReal 0 1 (Icc (-(r / Real.sqrt v)) (r / Real.sqrt v)) := by
  have hsqrt : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_of_ne_zero hv))
  -- 标准正态乘以 √v 后仍为正态。均值为零，方差变为 (√v)² = v。
  have hscale : (gaussianReal 0 1).map (Real.sqrt v * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one]
    congr 1
    exact NNReal.eq (Real.sq_sqrt v.2)
  -- 推前测度的区间质量等于原测度下该区间逆像的质量。
  rw [← hscale, Measure.map_apply (by fun_prop) measurableSet_Icc]
  congr 1
  ext x
  change (-r ≤ Real.sqrt v * x ∧ Real.sqrt v * x ≤ r) ↔
    -(r / Real.sqrt v) ≤ x ∧ x ≤ r / Real.sqrt v
  rw [← neg_div, div_le_iff₀ hsqrt, le_div_iff₀ hsqrt]
  rw [mul_comm (Real.sqrt (v : ℝ)) x]

/-- 用正确的正方差设定半径时，标准化后的半径恰为名义值 `z`。 -/
theorem gaussian_scaled_interval (v : ℝ≥0) (hv : v ≠ 0) (z : ℝ) :
    gaussianReal 0 v (Icc (-(z * Real.sqrt v)) (z * Real.sqrt v)) =
      gaussianReal 0 1 (Icc (-z) z) := by
  have hsqrt : Real.sqrt (v : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_of_ne_zero hv))).ne'
  rw [gaussian_centered_interval_standardize v hv, mul_div_cancel_right₀ _ hsqrt]

/-- 标准高斯密度处处为正。将非负半径严格加大，会在右侧增加正的概率质量。 -/
private theorem standard_gaussian_interval_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    gaussianReal 0 1 (Icc (-a) a) < gaussianReal 0 1 (Icc (-b) b) := by
  let μ : Measure ℝ := gaussianReal 0 1
  -- (a,b) 的 Lebesgue 测度为 b-a。若高斯质量为零，绝对连续性会迫使 b-a ≤ 0。
  have hmass : μ (Ioo a b) ≠ 0 := by
    intro hzero
    have hv := (gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero) hzero
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hv
    exact (sub_pos.mpr hab).not_ge hv
  -- 原区间和新增开区间不相交，其并集包含在扩大后的区间中。
  have hd : Disjoint (Icc (-a) a) (Ioo a b) :=
    Set.disjoint_left.2 fun _ hx hs => hs.1.not_ge hx.2
  have hsub : Icc (-a) a ∪ Ioo a b ⊆ Icc (-b) b := by
    apply Set.union_subset
    · exact fun _ hx => ⟨(show -b ≤ -a from by linarith).trans hx.1, hx.2.trans hab.le⟩
    · exact fun x hx => ⟨by linarith [hx.1], hx.2.le⟩
  calc
    μ (Icc (-a) a) < μ (Icc (-a) a) + μ (Ioo a b) :=
      ENNReal.lt_add_right (measure_ne_top _ _) hmass
    _ = μ (Icc (-a) a ∪ Ioo a b) := (measure_union hd measurableSet_Ioo).symm
    _ ≤ μ (Icc (-b) b) := measure_mono hsub

/-- 低报高斯误差方差严格降低预测区间的实际覆盖率。比较的名义区间为
`[-z,z]`，实际区间的半径在标准化后缩为 `z * √vHat / √vTrue`。 -/
theorem gaussian_nominal_undercoverage {vHat vTrue : ℝ≥0} (hvar : vHat < vTrue)
    {z : ℝ} (hz : 0 < z) :
    gaussianReal 0 vTrue (Icc (-(z * Real.sqrt vHat)) (z * Real.sqrt vHat)) <
      gaussianReal 0 1 (Icc (-z) z) := by
  have htrue : 0 < (vTrue : ℝ) := vHat.2.trans_lt (NNReal.coe_lt_coe.2 hvar)
  rw [gaussian_centered_interval_standardize vTrue (NNReal.coe_pos.1 htrue).ne']
  -- 两个标准差取平方根保序。乘正数 z 再除以真实标准差仍是严格不等式。
  have hsd : Real.sqrt (vHat : ℝ) < Real.sqrt (vTrue : ℝ) :=
    Real.sqrt_lt_sqrt vHat.2 (NNReal.coe_lt_coe.2 hvar)
  apply standard_gaussian_interval_lt
  · exact div_nonneg (mul_nonneg hz.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  · exact (div_lt_iff₀ (Real.sqrt_pos.2 htrue)).2 (mul_lt_mul_of_pos_left hsd hz)

/-- 对原概率空间中的居中高斯误差使用覆盖率定理。通过推前律把事件
`-z √vHat ≤ X ≤ z √vHat` 写成实际高斯分布的区间质量。 -/
theorem gaussian_residual_nominal_undercoverage {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasGaussianLaw X P)
    (hmean : ∫ ω, X ω ∂P = 0) {vHat : ℝ≥0}
    (hvar : vHat < (Var[X; P]).toNNReal) {z : ℝ} (hz : 0 < z) :
    P (X ⁻¹' Icc (-(z * Real.sqrt vHat)) (z * Real.sqrt vHat)) <
      gaussianReal 0 1 (Icc (-z) z) := by
  rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Icc,
    hX.map_eq_gaussianReal, hmean]
  exact gaussian_nominal_undercoverage hvar hz

end Overprecision.NoisyBenchmark
