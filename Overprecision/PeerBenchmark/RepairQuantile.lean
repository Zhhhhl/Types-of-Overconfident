import Overprecision.PeerBenchmark.RepairBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 保持报告中心后的精确高斯半宽

中心偏移 d 之后，用 `intervalCoverage` 计算对称区间 [d−a,d+a] 的真实概率。
正方差下，覆盖随非负半宽连续、严格上升，因而目标覆盖率 q 决定唯一半宽。
中心只变动 δ 时，将半宽至多增加 |δ| 即可包住原区间。这给出精确半宽的
一阶 Lipschitz 界，也证明该规则可作为观察信号的可测函数。
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Overprecision.PeerBenchmark

/-- 均值零、方差 v 的真实误差落在偏移中心 d、半宽 a 的区间内的概率。 -/
def intervalCoverage (v : ℝ≥0) (d a : ℝ) : ℝ :=
  (gaussianReal 0 v).real (Icc (d-a) (d+a))

/-- 把概率写成两个端点处的原函数值之差。端点概率为零，故可用定向区间积分。 -/
private theorem intervalCoverage_eq_primitive {v : ℝ≥0} (hv : v ≠ 0) (d : ℝ) {a : ℝ}
    (ha : 0 ≤ a) :
    intervalCoverage v d a =
      (∫ x in (0 : ℝ)..(d+a), gaussianPDFReal 0 v x) -
        ∫ x in (0 : ℝ)..(d-a), gaussianPDFReal 0 v x := by
  let f := gaussianPDFReal 0 v
  have hf : Integrable f := integrable_gaussianPDFReal 0 v
  have hEnds : d-a ≤ d+a := by linarith
  have hNonneg : 0 ≤ ∫ x in Icc (d-a) (d+a), gaussianPDFReal 0 v x :=
    integral_nonneg (gaussianPDFReal_nonneg _ _)
  rw [intervalCoverage, Measure.real, gaussianReal_apply_eq_integral 0 hv,
    ENNReal.toReal_ofReal hNonneg, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hEnds]
  have hAdd := intervalIntegral.integral_add_adjacent_intervals
    (a := 0) (b := d-a) (c := d+a) hf.intervalIntegrable hf.intervalIntegrable
  exact eq_sub_of_add_eq' hAdd

/-- 积分原函数连续，代入两个连续端点后，覆盖率对非负半宽连续。 -/
theorem intervalCoverage_continuousOn {v : ℝ≥0} (hv : v ≠ 0) (d : ℝ) :
    ContinuousOn (intervalCoverage v d) (Ici 0) := by
  have hDensity : Continuous (gaussianPDFReal 0 v) := by
    unfold gaussianPDFReal
    fun_prop
  have hPrim : Continuous (fun z : ℝ => ∫ x in (0 : ℝ)..z, gaussianPDFReal 0 v x) :=
    (intervalIntegral.differentiable_integral_of_continuous hDensity).continuous
  have hRight : Continuous (fun a : ℝ => d + a) := continuous_const.add continuous_id
  have hLeft : Continuous (fun a : ℝ => d - a) := continuous_const.sub continuous_id
  refine ((hPrim.comp hRight).sub (hPrim.comp hLeft)).continuousOn.congr ?_
  exact fun a ha => intervalCoverage_eq_primitive hv d ha

/-- 半宽为零只留下一个点，正方差的高斯没有点质量。 -/
theorem intervalCoverage_zero {v : ℝ≥0} (hv : v ≠ 0) (d : ℝ) :
    intervalCoverage v d 0 = 0 := by
  rw [intervalCoverage_eq_primitive hv d le_rfl, add_zero, sub_zero, sub_self]

/-- 扩大半宽的整数序列覆盖整个实轴，因此总能找到覆盖率超过 q 的有限半宽。 -/
private theorem exists_coverage_gt {v : ℝ≥0} (d : ℝ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) : ∃ a : ℝ, 0 ≤ a ∧ q < intervalCoverage v d a := by
  let intervals : ℕ → Set ℝ := fun j => Icc (d-(j:ℝ)) (d+j)
  have hNested : Monotone intervals := by
    intro j k hjk
    have h : (j : ℝ) ≤ k := by exact_mod_cast hjk
    exact Icc_subset_Icc (by linarith) (by linarith)
  have hExhaust : ⋃ j, intervals j = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨j, hj⟩ := exists_nat_gt |x-d|
    refine ⟨j, ?_⟩
    have h := abs_lt.mp hj
    change d-(j:ℝ) ≤ x ∧ x ≤ d+j
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hSup : ⨆ j, gaussianReal 0 v (intervals j) = 1 := by
    rw [← hNested.measure_iUnion, hExhaust, measure_univ]
  have hOne : ENNReal.ofReal q < 1 :=
    (ENNReal.ofReal_lt_iff_lt_toReal hq0 ENNReal.one_ne_top).2 (by simpa using hq1)
  have hLT : ENNReal.ofReal q < ⨆ j, gaussianReal 0 v (intervals j) := by
    rw [hSup]
    exact hOne
  obtain ⟨j, hj⟩ := lt_iSup_iff.mp hLT
  exact ⟨j, by positivity, (ENNReal.ofReal_lt_iff_lt_toReal hq0 (measure_ne_top _ _)).1 hj⟩

/-- 零半宽的概率为零，某个有限半宽的概率超过 q，介值定理给出精确半宽。 -/
private theorem exists_radius (v : ℝ≥0) (q : ℝ) (hv : v ≠ 0)
    (hq0 : 0 < q) (hq1 : q < 1) (d : ℝ) :
    ∃ a : ℝ, 0 ≤ a ∧ intervalCoverage v d a = q := by
  obtain ⟨A, hA, hLarge⟩ := exists_coverage_gt (v := v) d hq0.le hq1
  have hCont : ContinuousOn (intervalCoverage v d) (Icc 0 A) :=
    (intervalCoverage_continuousOn hv d).mono (fun _ hx => hx.1)
  have hBetween : q ∈ Icc (intervalCoverage v d 0) (intervalCoverage v d A) := by
    rw [intervalCoverage_zero hv]
    exact ⟨hq0.le, hLarge.le⟩
  obtain ⟨a, ha, hqa⟩ := intermediate_value_Icc hA hCont hBetween
  exact ⟨a, ha.1, hqa⟩

/-- 精确修复用的半宽。它依赖真实误差方差、名义覆盖率和当期中心偏移。 -/
noncomputable def calibratedRadius (v : ℝ≥0) (q : ℝ) (hv : v ≠ 0)
    (hq0 : 0 < q) (hq1 : q < 1) (d : ℝ) : ℝ :=
  Classical.choose (exists_radius v q hv hq0 hq1 d)

theorem calibratedRadius_spec (v : ℝ≥0) (q : ℝ) (hv : v ≠ 0)
    (hq0 : 0 < q) (hq1 : q < 1) (d : ℝ) :
    0 ≤ calibratedRadius v q hv hq0 hq1 d ∧
      intervalCoverage v d (calibratedRadius v q hv hq0 hq1 d) = q :=
  Classical.choose_spec (exists_radius v q hv hq0 hq1 d)

/-- 非负半宽中的严格单调性，来自超过原端点的区间具有正高斯概率。 -/
theorem intervalCoverage_strictMono {v : ℝ≥0} (hv : v ≠ 0) (d : ℝ) :
    StrictMonoOn (intervalCoverage v d) (Ici 0) := by
  intro a ha b _ hab
  exact gaussian_interval_radius_strict_mono hv d ha hab

/-- 居中名义半宽 a>0 时，其覆盖目标在 (0,1) 内。 -/
theorem intervalCoverage_mem_Ioo {v : ℝ≥0} (hv : v ≠ 0) (d : ℝ) {a : ℝ} (ha : 0 < a) :
    intervalCoverage v d a ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · rw [← intervalCoverage_zero hv d]
    exact gaussian_interval_radius_strict_mono hv d (show (0 : ℝ) ≤ 0 from le_rfl) ha
  · have hLarger := gaussian_interval_radius_strict_mono hv d ha.le (lt_add_one a)
    refine hLarger.trans_le ?_
    simpa only [Measure.real, measure_univ, ENNReal.toReal_one] using
      (measureReal_mono (μ := gaussianReal 0 v)
        (s₁ := Icc (d-(a+1)) (d+(a+1))) (s₂ := univ) (subset_univ _) (measure_ne_top _ _))

/-- 精确半宽是达到至少 q 的最小非负半宽。 -/
theorem calibratedRadius_le_of_coverage (v : ℝ≥0) (q : ℝ) (hv : v ≠ 0)
    (hq0 : 0 < q) (hq1 : q < 1) (d : ℝ) {a : ℝ}
    (ha : 0 ≤ a) (hc : q ≤ intervalCoverage v d a) :
    calibratedRadius v q hv hq0 hq1 d ≤ a := by
  by_contra! h
  have hlt : intervalCoverage v d a < intervalCoverage v d (calibratedRadius v q hv hq0 hq1 d) :=
    gaussian_interval_radius_strict_mono hv d ha h
  rw [(calibratedRadius_spec v q hv hq0 hq1 d).2] at hlt
  exact (not_lt_of_ge hc) hlt

/-- 两个非负半宽若产生同一正覆盖，严格单调性迫使它们相等。 -/
theorem calibratedRadius_unique (v : ℝ≥0) (q : ℝ) (hv : v ≠ 0)
    (hq0 : 0 < q) (hq1 : q < 1) (d : ℝ) {a : ℝ}
    (ha : 0 ≤ a) (hc : intervalCoverage v d a = q) :
    calibratedRadius v q hv hq0 hq1 d = a := by
  apply (intervalCoverage_strictMono hv d).injOn
    (calibratedRadius_spec v q hv hq0 hq1 d).1 ha
  rw [(calibratedRadius_spec v q hv hq0 hq1 d).2, hc]

/-- 中心变动后，旧半宽加上中心移动距离的区间包住旧区间。
由最小性，新精确半宽至多增加这个距离。这直接给出 1-Lipschitz 性。 -/
theorem calibratedRadius_lipschitz (v : ℝ≥0) (q : ℝ) (hv : v ≠ 0)
    (hq0 : 0 < q) (hq1 : q < 1) :
    LipschitzWith 1 (calibratedRadius v q hv hq0 hq1) := by
  apply LipschitzWith.of_le_add
  intro d c
  rw [Real.dist_eq, abs_sub_comm d c]
  have hc := calibratedRadius_spec v q hv hq0 hq1 c
  apply calibratedRadius_le_of_coverage v q hv hq0 hq1 d (add_nonneg hc.1 (abs_nonneg _))
  calc
    q = intervalCoverage v c (calibratedRadius v q hv hq0 hq1 c) := hc.2.symm
    _ ≤ _ := gaussian_interval_le_widened v c d (calibratedRadius v q hv hq0 hq1 c)

theorem calibratedRadius_measurable (v : ℝ≥0) (q : ℝ) (hv : v ≠ 0)
    (hq0 : 0 < q) (hq1 : q < 1) :
    Measurable (calibratedRadius v q hv hq0 hq1) :=
  (calibratedRadius_lipschitz v q hv hq0 hq1).continuous.measurable

/-- 与准确的居中区间比较，精确半宽在 a₀ 和 a₀+|d| 之间。
下界由居中概率最大，且半宽越大概率越高给出。上界由区间包含给出。 -/
theorem calibratedRadius_bounds (v : ℝ≥0) (q : ℝ) (hv : v ≠ 0)
    (hq0 : 0 < q) (hq1 : q < 1) (d : ℝ) {a₀ : ℝ}
    (ha₀ : 0 ≤ a₀) (hNominal : intervalCoverage v 0 a₀ = q) :
    a₀ ≤ calibratedRadius v q hv hq0 hq1 d ∧
      calibratedRadius v q hv hq0 hq1 d ≤ a₀ + |d| := by
  have h0 := calibratedRadius_unique v q hv hq0 hq1 0 ha₀ hNominal
  have hd := calibratedRadius_spec v q hv hq0 hq1 d
  constructor
  · rw [← h0]
    apply calibratedRadius_le_of_coverage v q hv hq0 hq1 0 hd.1
    calc
      q = intervalCoverage v d (calibratedRadius v q hv hq0 hq1 d) := hd.2.symm
      _ ≤ _ := by
        apply ENNReal.toReal_mono (measure_ne_top _ _)
        simpa only [zero_sub, zero_add] using gaussian_shifted_interval_le_centered hv hd.1 d
  · have h := (calibratedRadius_lipschitz v q hv hq0 hq1).le_add_mul d 0
    simpa only [h0, NNReal.coe_one, one_mul, Real.dist_eq, sub_zero] using h

end Overprecision.PeerBenchmark
