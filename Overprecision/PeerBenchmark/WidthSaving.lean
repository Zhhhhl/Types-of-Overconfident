import Overprecision.PeerBenchmark.Repair

/-!
# 同时校正中心和半宽节省的区间长度

比较两份条件覆盖率相同的对称预测区间。第一份保留主观中心，使用其唯一精确半宽；
第二份把中心移回真实条件均值，使用真实居中半宽。下面先比较同宽区间的高斯概率，
再利用覆盖率关于半宽的严格单调性，求出两种方案的宽度差及其严格界。
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Overprecision.PeerBenchmark

/-- 向右平移 d>0 时，新增的密度 f(t+r) 严格小于移除的密度 f(t-r)，0<t≤d。 -/
private theorem shiftedIntegral_lt_centered {v : ℝ≥0} (hv : v ≠ 0) {r d : ℝ}
    (hr : 0 < r) (hd : 0 < d) :
    (∫ x in d-r..d+r, gaussianPDFReal 0 v x) <
      ∫ x in (-r)..r, gaussianPDFReal 0 v x := by
  let f := gaussianPDFReal 0 v
  have hf : Integrable f := integrable_gaussianPDFReal 0 v
  have hcont : Continuous f := by unfold f gaussianPDFReal; fun_prop
  -- (t+r)²−(t−r)²=4tr>0，因而右侧的正态密度严格更低。
  have hDensity (t : ℝ) (ht : 0 < t) : f (t+r) < f (t-r) := by
    simp only [f, gaussianPDFReal_def, sub_zero]
    apply mul_lt_mul_of_pos_left
    · apply Real.exp_lt_exp.mpr
      apply div_lt_div_of_pos_right _ (by positivity)
      nlinarith [mul_pos ht hr]
    · positivity
  -- 在同一段 (0,d] 上积分。连续性使严格密度差产生严格质量差。
  have hstrip : (∫ t in (0 : ℝ)..d, f (t+r)) < ∫ t in (0 : ℝ)..d, f (t-r) :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hd
      (hcont.comp (continuous_id.add continuous_const)).continuousOn
      (hcont.comp (continuous_id.sub continuous_const)).continuousOn
      (fun t ht => (hDensity t ht.1).le) ⟨d, ⟨hd.le, le_rfl⟩, hDensity d hd⟩
  rw [intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_sub_right,
    zero_add, zero_sub] at hstrip
  -- 从 −r 积到 d+r 的两种分拆给出“平移后减去原区间 = 新增质量减去移除质量”。
  have hcenter := intervalIntegral.integral_add_adjacent_intervals
    (a := -r) (b := r) (c := d+r) hf.intervalIntegrable hf.intervalIntegrable
  have hshift := intervalIntegral.integral_add_adjacent_intervals
    (a := -r) (b := d-r) (c := d+r) hf.intervalIntegrable hf.intervalIntegrable
  change (∫ x in d-r..d+r, f x) < ∫ x in (-r)..r, f x
  linarith

/-- [S1] 正半宽和正方差下，任一非零中心偏移都会严格损失覆盖率。 -/
theorem intervalCoverage_lt_centered_of_ne {v : ℝ≥0} (hv : v ≠ 0) {r d : ℝ}
    (hr : 0 < r) (hd : d ≠ 0) :
    intervalCoverage v d r < intervalCoverage v 0 r := by
  have hnonneg (s : Set ℝ) : 0 ≤ ∫ x in s, gaussianPDFReal 0 v x :=
    integral_nonneg (gaussianPDFReal_nonneg _ _)
  rw [intervalCoverage, intervalCoverage, zero_sub, zero_add, Measure.real, Measure.real,
    gaussianReal_apply_eq_integral 0 hv, gaussianReal_apply_eq_integral 0 hv,
    ENNReal.toReal_ofReal (hnonneg _), ENNReal.toReal_ofReal (hnonneg _),
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show d-r ≤ d+r by linarith),
    ← intervalIntegral.integral_of_le (show -r ≤ r by linarith)]
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · -- 若向左平移，令 x ↦ −x；高斯密度是偶函数，反射后化为向右平移。
    have hEven (x : ℝ) : gaussianPDFReal 0 v (-x) = gaussianPDFReal 0 v x := by
      simp [gaussianPDFReal]
    have hReflect := intervalIntegral.integral_comp_neg
      (a := d-r) (b := d+r) (gaussianPDFReal 0 v)
    simp_rw [hEven] at hReflect
    rw [show -(d+r) = -d-r by ring, show -(d-r) = -d+r by ring] at hReflect
    rw [hReflect]
    exact shiftedIntegral_lt_centered hv hr (neg_pos.mpr hneg)
  · exact shiftedIntegral_lt_centered hv hr hpos

/-- [S2] 写 a₀=z√V。中心偏移 d≠0 时，保留旧中心所需的额外半宽严格介于 0 与 |d|。 -/
theorem adaptive_radius_strict_bounds (m : ℝ) (s l e u uHat : ℝ≥0) (w z : ℝ)
    (hv : 0 < modelVariance m s l e u w) (hz : 0 < z) (x : ℝ × ℝ)
    (hd : centerGap m s l e u uHat w x ≠ 0) :
    reportRadius m s l e u w z < adaptiveRadius m s l e u uHat w z hv hz x ∧
      adaptiveRadius m s l e u uHat w z hv hz x <
        reportRadius m s l e u w z + |centerGap m s l e u uHat w x| := by
  let v := (modelVariance m s l e u w).toNNReal
  let d := centerGap m s l e u uHat w x
  let a₀ := reportRadius m s l e u w z
  let a := adaptiveRadius m s l e u uHat w z hv hz x
  have hvNN : v ≠ 0 := (Real.toNNReal_pos.2 hv).ne'
  have ha₀ : 0 < a₀ := mul_pos hz (Real.sqrt_pos.2 hv)
  have hNominal : intervalCoverage v 0 a₀ = nominalCoverage z := by
    have h := congrArg ENNReal.toReal (NoisyBenchmark.gaussian_scaled_interval v hvNN z)
    simpa only [a₀, reportRadius, intervalCoverage, nominalCoverage, Measure.real,
      zero_sub, zero_add, v, Real.coe_toNNReal _ hv.le] using h
  have hExact : intervalCoverage v d a = nominalCoverage z :=
    (adaptiveRadius_spec m s l e u uHat w z hv hz x).2
  have hBounds := adaptive_radius_bounds m s l e u uHat w z hv hz x
  change a₀ < a ∧ a < a₀ + |d|
  constructor
  · -- a=a₀ 会使覆盖率严格低于名义值，排除原有弱下界中的等号。
    refine lt_of_le_of_ne hBounds.1 ?_
    intro heq
    have hSmall := intervalCoverage_lt_centered_of_ne hvNN ha₀ hd
    change intervalCoverage v d a₀ < intervalCoverage v 0 a₀ at hSmall
    rw [hNominal, heq, hExact] at hSmall
    exact lt_irrefl _ hSmall
  · -- a=a₀+|d| 会使覆盖率严格高于名义值，排除原有弱上界中的等号。
    refine lt_of_le_of_ne hBounds.2 ?_
    intro heq
    have hBig : nominalCoverage z < intervalCoverage v d (a₀ + |d|) := by
      simpa only [intervalCoverage, nominalCoverage, a₀, reportRadius, v,
        Real.coe_toNNReal _ hv.le] using gaussian_safe_width_strict_if_shift hvNN hz.le hd
    rw [← heq, hExact] at hBig
    exact lt_irrefl _ hBig

/-- 全宽等于半宽的两倍。这里计量在同一信号下，两种精确校准区间的实际长度之差。
第一项保留旧中心，第二项同时校正中心和半宽。 -/
def fullWidthSaving (m : ℝ) (s l e u uHat : ℝ≥0) (w z : ℝ)
    (hv : 0 < modelVariance m s l e u w) (hz : 0 < z) (x : ℝ × ℝ) : ℝ :=
  2 * adaptiveRadius m s l e u uHat w z hv hz x - 2 * reportRadius m s l e u w z

/-- [S3] 将严格的半宽比较换算成全宽。节省的全宽严格小于中心偏移绝对值的两倍。 -/
theorem fullWidthSaving_strict_bounds (m : ℝ) (s l e u uHat : ℝ≥0) (w z : ℝ)
    (hv : 0 < modelVariance m s l e u w) (hz : 0 < z) (x : ℝ × ℝ)
    (hd : centerGap m s l e u uHat w x ≠ 0) :
    0 < fullWidthSaving m s l e u uHat w z hv hz x ∧
      fullWidthSaving m s l e u uHat w z hv hz x < 2 * |centerGap m s l e u uHat w x| := by
  obtain ⟨hLo,hHi⟩ := adaptive_radius_strict_bounds m s l e u uHat w z hv hz x hd
  unfold fullWidthSaving
  constructor <;> linarith

/-- [S4] 全宽节省恰为零的充要条件是两中心重合。此时计算宽度的两种方式给出同一半宽。 -/
theorem fullWidthSaving_eq_zero_iff (m : ℝ) (s l e u uHat : ℝ≥0) (w z : ℝ)
    (hv : 0 < modelVariance m s l e u w) (hz : 0 < z) (x : ℝ × ℝ) :
    fullWidthSaving m s l e u uHat w z hv hz x = 0 ↔ centerGap m s l e u uHat w x = 0 := by
  constructor
  · intro h
    by_contra hd
    exact (fullWidthSaving_strict_bounds m s l e u uHat w z hv hz x hd).1.ne' h
  · intro hd
    have hBounds := adaptive_radius_bounds m s l e u uHat w z hv hz x
    simp only [safeRadius, hd, abs_zero, add_zero] at hBounds
    unfold fullWidthSaving reportRadius
    rw [le_antisymm hBounds.2 hBounds.1, sub_self]

/-- [S5] 严格低估噪声时中心差具有非退化高斯分布；单点零的概率为零，
所以同时纠偏比只加宽节省正的长度，在真实信号分布下几乎处处成立。 -/
theorem fullWidthSaving_pos_ae (m : ℝ) (s l e u uHat : ℝ≥0) (w z : ℝ)
    (hs : 0 < s) (hl : 0 < l) (hw : 0 ≤ w) (hu : uHat < u)
    (hv : 0 < modelVariance m s l e u w) (hz : 0 < z) :
    ∀ᵐ ω ∂NoisyBenchmark.modelLaw m s l e u,
      0 < fullWidthSaving m s l e u uHat w z hv hz (observations w ω) := by
  have hD : 0 < NoisyBenchmark.Disclosure.ownVariance s l e := by
    unfold NoisyBenchmark.Disclosure.ownVariance
    positivity
  have hLaw := centerGap_hasLaw m s l e u uHat w hD
  have hvGap : (centerGapVariance s l e u uHat w).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.2 (centerGapVariance_pos s l e u uHat w hs hl hw hu)).ne'
  have hGap : ∀ᵐ ω ∂NoisyBenchmark.modelLaw m s l e u,
      centerGap m s l e u uHat w (observations w ω) ≠ 0 := by
    rw [ae_iff]
    change NoisyBenchmark.modelLaw m s l e u
      ((fun ω => centerGap m s l e u uHat w (observations w ω)) ⁻¹' {x : ℝ | ¬ x ≠ 0}) = 0
    simp only [not_not]
    change NoisyBenchmark.modelLaw m s l e u
      ((fun ω => centerGap m s l e u uHat w (observations w ω)) ⁻¹' ({0} : Set ℝ)) = 0
    rw [← Measure.map_apply_of_aemeasurable hLaw.aemeasurable (measurableSet_singleton _),
      hLaw.map_eq]
    exact (gaussianReal_absolutelyContinuous 0 hvGap) (measure_singleton _)
  filter_upwards [hGap] with ω hω
  exact (fullWidthSaving_strict_bounds m s l e u uHat w z hv hz (observations w ω) hω).1

end Overprecision.PeerBenchmark
