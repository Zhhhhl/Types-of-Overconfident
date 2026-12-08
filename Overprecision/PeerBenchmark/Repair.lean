import Overprecision.PeerBenchmark.RepairPolicy
import Overprecision.PeerBenchmark.RepairBounds
import Overprecision.PeerBenchmark.RepairQuantile
import Overprecision.PeerBenchmark.RepairTails

/-!
# 纠正条件过度精确时，固定中心应该怎样加宽

零件分别处理有限固定宽度的尾部失效、中心偏移下的宽度界、正态命中率的唯一逆值，
以及按信号变宽时的条件概率公式。这里在同一个 Moore–Healy 参照模型里组装这些结论。
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ProbabilityTheory

namespace Overprecision.PeerBenchmark
open NoisyBenchmark (State modelLaw)
open NoisyBenchmark.Disclosure (ownVariance residualTaskVariance)

private theorem repair_positive_denominators (s l e u : ℝ≥0) (w : ℝ)
    (hs : 0 < s) (hl : 0 < l) :
    0 < ownVariance s l e ∧ 0 < residualTaskVariance s l e + totalNoise l u w := by
  have hD : 0 < ownVariance s l e := by unfold ownVariance; positivity
  have hσ : 0 < residualTaskVariance s l e := by unfold residualTaskVariance; positivity
  exact ⟨hD, by unfold totalNoise; positivity⟩

/-- [W1] 无论选多大的有限常数半宽，都有正概率遇到条件欠覆盖。
给定真实方差，中心差的大幅度尾部会把固定长度区间推向低密度区域。 -/
theorem fixed_width_fails (m : ℝ) (s l e u uHat : ℝ≥0) (w z a : ℝ)
    (hs : 0 < s) (hl : 0 < l) (hw : 0 ≤ w) (hu : uHat < u) (hz : 0 < z) :
    ∃ᵐ ω ∂modelLaw m s l e u,
      conditionalHitWidth m s l e u uHat w (fun _ => a) ω < nominalCoverage z := by
  obtain ⟨hD,hN⟩ := repair_positive_denominators s l e u w hs hl
  have h := conditionalHitWidth_eq m s l e u uHat w (fun _ => a) measurable_const hD hN
  have htail := fixedRadius_fail_frequently m s l e u uHat w hs hl hw hu
    (modelVariance m s l e u w).toNNReal a (gaussian_nominal_bounds hz).1
  exact (htail.and_eventually h).mono fun _ hω => by rw [hω.2]; exact hω.1

/-- 固定倍数只是固定宽度的特例，故也有正概率未达到条件名义覆盖。 -/
theorem fixed_multiplier_fails (m : ℝ) (s l e u uHat : ℝ≥0) (w z factor : ℝ)
    (hs : 0 < s) (hl : 0 < l) (hw : 0 ≤ w) (hu : uHat < u) (hz : 0 < z) :
    ∃ᵐ ω ∂modelLaw m s l e u,
      conditionalHitWidth m s l e u uHat w
        (fun _ => factor * reportRadius m s l e uHat w z) ω < nominalCoverage z :=
  fixed_width_fails m s l e u uHat w z _ hs hl hw hu hz

/-- 保守半宽。额外加上中心误差的绝对值，使区间包含真实中心的名义区间。 -/
def safeRadius (m : ℝ) (s l e u uHat : ℝ≥0) (w z : ℝ) (x : ℝ × ℝ) : ℝ :=
  z * Real.sqrt (modelVariance m s l e u w) + |centerGap m s l e u uHat w x|

theorem safeRadius_measurable (m : ℝ) (s l e u uHat : ℝ≥0) (w z : ℝ) :
    Measurable (safeRadius m s l e u uHat w z) := by
  unfold safeRadius centerGap
  exact measurable_const.add
    ((pointForecast_measurable _ _ _ _ _ _).sub (pointForecast_measurable _ _ _ _ _ _)).abs

/-- 精确半宽是偏移高斯下达到名义概率的唯一非负宽度。 -/
def adaptiveRadius (m : ℝ) (s l e u uHat : ℝ≥0) (w z : ℝ)
    (hv : 0 < modelVariance m s l e u w) (hz : 0 < z) (x : ℝ × ℝ) : ℝ :=
  calibratedRadius (modelVariance m s l e u w).toNNReal (nominalCoverage z)
    (Real.toNNReal_pos.2 hv).ne' (gaussian_nominal_bounds hz).1
    (gaussian_nominal_bounds hz).2 (centerGap m s l e u uHat w x)

theorem adaptiveRadius_measurable (m : ℝ) (s l e u uHat : ℝ≥0) (w z : ℝ)
    (hv : 0 < modelVariance m s l e u w) (hz : 0 < z) :
    Measurable (adaptiveRadius m s l e u uHat w z hv hz) := by
  exact (calibratedRadius_measurable _ _ _ _ _).comp
    ((pointForecast_measurable _ _ _ _ _ _).sub (pointForecast_measurable _ _ _ _ _ _))

theorem adaptiveRadius_spec (m : ℝ) (s l e u uHat : ℝ≥0) (w z : ℝ)
    (hv : 0 < modelVariance m s l e u w) (hz : 0 < z) (x : ℝ × ℝ) :
    0 ≤ adaptiveRadius m s l e u uHat w z hv hz x ∧
      intervalCoverage (modelVariance m s l e u w).toNNReal
        (centerGap m s l e u uHat w x) (adaptiveRadius m s l e u uHat w z hv hz x) =
      nominalCoverage z := by
  exact calibratedRadius_spec _ _ _ _ _ _

/-- [W2] 保守宽度恢复每个信号状态的覆盖下限。原报告中心没有参与改动。 -/
theorem safe_conditional_at_least_nominal (m : ℝ) (s l e u uHat : ℝ≥0) (w z : ℝ)
    (hs : 0 < s) (hl : 0 < l) (hv : 0 < modelVariance m s l e u w) :
    ∀ᵐ ω ∂modelLaw m s l e u,
      nominalCoverage z ≤ conditionalHitWidth m s l e u uHat w
        (safeRadius m s l e u uHat w z) ω := by
  obtain ⟨hD,hN⟩ := repair_positive_denominators s l e u w hs hl
  filter_upwards [conditionalHitWidth_eq m s l e u uHat w _ (safeRadius_measurable m s l e u uHat w z)
    hD hN] with ω hω
  rw [hω]
  have h := gaussian_safe_width (Real.toNNReal_pos.2 hv).ne' z
    (centerGap m s l e u uHat w (observations w ω))
  simpa only [nominalCoverage, safeRadius, Real.coe_toNNReal _ hv.le] using h

/-- [W3] 用信号相关的分位点选宽度时，给定 (Y,Q) 的条件覆盖恰等于名义值。 -/
theorem adaptive_conditional_exact (m : ℝ) (s l e u uHat : ℝ≥0) (w z : ℝ)
    (hs : 0 < s) (hl : 0 < l) (hv : 0 < modelVariance m s l e u w) (hz : 0 < z) :
    conditionalHitWidth m s l e u uHat w (adaptiveRadius m s l e u uHat w z hv hz)
      =ᵐ[modelLaw m s l e u] fun _ => nominalCoverage z := by
  obtain ⟨hD,hN⟩ := repair_positive_denominators s l e u w hs hl
  filter_upwards [conditionalHitWidth_eq m s l e u uHat w _
    (adaptiveRadius_measurable m s l e u uHat w z hv hz) hD hN] with ω hω
  rw [hω]
  exact (adaptiveRadius_spec m s l e u uHat w z hv hz (observations w ω)).2

/-- 精确校准的可测非负半宽，在真实信号分布下几乎处处等于所构造的半宽。
命中率随非负半宽严格增加，故不存在另一条不同的精确规则。 -/
theorem conditional_exact_iff_adaptive_width (m : ℝ) (s l e u uHat : ℝ≥0) (w z : ℝ)
    (hs : 0 < s) (hl : 0 < l) (hv : 0 < modelVariance m s l e u w) (hz : 0 < z)
    (a : (ℝ × ℝ) → ℝ) (ha : Measurable a) (ha₀ : ∀ x, 0 ≤ a x) :
    (conditionalHitWidth m s l e u uHat w a =ᵐ[modelLaw m s l e u] fun _ => nominalCoverage z) ↔
      ∀ᵐ ω ∂modelLaw m s l e u,
        a (observations w ω) = adaptiveRadius m s l e u uHat w z hv hz (observations w ω) := by
  obtain ⟨hD,hN⟩ := repair_positive_denominators s l e u w hs hl
  have hFormula := conditionalHitWidth_eq m s l e u uHat w a ha hD hN
  constructor
  · intro h
    filter_upwards [hFormula, h] with ω hω hExact
    have hCoverage : intervalCoverage (modelVariance m s l e u w).toNNReal
        (centerGap m s l e u uHat w (observations w ω)) (a (observations w ω)) =
        nominalCoverage z := hω.symm.trans hExact
    exact (calibratedRadius_unique _ _ _ _ _ _ (ha₀ _) hCoverage).symm
  · intro h
    filter_upwards [hFormula, h] with ω hω hWidth
    rw [hω]
    change intervalCoverage (modelVariance m s l e u w).toNNReal
      (centerGap m s l e u uHat w (observations w ω)) (a (observations w ω)) =
      nominalCoverage z
    rw [hWidth]
    exact (adaptiveRadius_spec m s l e u uHat w z hv hz (observations w ω)).2

/-- [W4] 精确半宽位于真实居中半宽与保守半宽之间。下界来自居中区间的最大质量，
上界来自保守区间已达目标与径向单调性。 -/
theorem adaptive_radius_bounds (m : ℝ) (s l e u uHat : ℝ≥0) (w z : ℝ)
    (hv : 0 < modelVariance m s l e u w) (hz : 0 < z) (x : ℝ × ℝ) :
    z * Real.sqrt (modelVariance m s l e u w) ≤ adaptiveRadius m s l e u uHat w z hv hz x ∧
      adaptiveRadius m s l e u uHat w z hv hz x ≤ safeRadius m s l e u uHat w z x := by
  let v := (modelVariance m s l e u w).toNNReal
  let a₀ := z * Real.sqrt (modelVariance m s l e u w)
  have hvNN : v ≠ 0 := (Real.toNNReal_pos.2 hv).ne'
  have ha₀ : 0 ≤ a₀ := mul_nonneg hz.le (Real.sqrt_nonneg _)
  have hNominal : intervalCoverage v 0 a₀ = nominalCoverage z := by
    have h := congrArg ENNReal.toReal (NoisyBenchmark.gaussian_scaled_interval v hvNN z)
    simpa only [intervalCoverage, nominalCoverage, Measure.real, zero_sub, zero_add, a₀,
      v, Real.coe_toNNReal _ hv.le] using h
  exact calibratedRadius_bounds v (nominalCoverage z) hvNN (gaussian_nominal_bounds hz).1
    (gaussian_nominal_bounds hz).2 _ ha₀ hNominal

/-- [W5] 在原来严格低报方差的模型中，精确修复对每个信号状态都只加宽。 -/
theorem adaptive_strictly_widens (m : ℝ) (s l e u uHat : ℝ≥0) (w z : ℝ)
    (hs : 0 < s) (hl : 0 < l) (hw : 0 ≤ w) (hu : uHat < u)
    (hv : 0 < modelVariance m s l e u w) (hz : 0 < z) (x : ℝ × ℝ) :
    reportRadius m s l e uHat w z < adaptiveRadius m s l e u uHat w z hv hz x := by
  have hV := modelVariance_underestimate m s l e u uHat w hs hl hw hu
  have hA := mul_lt_mul_of_pos_left
    (Real.sqrt_lt_sqrt (modelVariance_nonneg m s l e uHat w) hV) hz
  exact hA.trans_le (adaptive_radius_bounds m s l e u uHat w z hv hz x).1

/-- [W6] 纠偏可以只改宽度。低估噪声时存在可测规则，在每个信号值严格加宽，
并在真实测度下几乎处处恰好恢复条件名义覆盖。 -/
theorem widening_repairs_overprecision (m : ℝ) (s l e u uHat : ℝ≥0) (w z : ℝ)
    (hs : 0 < s) (hl : 0 < l) (hw : 0 ≤ w) (hu : uHat < u) (hz : 0 < z) :
    ∃ a : (ℝ × ℝ) → ℝ, Measurable a ∧ (∀ x, reportRadius m s l e uHat w z < a x) ∧
      (conditionalHitWidth m s l e u uHat w a =ᵐ[modelLaw m s l e u]
        fun _ => nominalCoverage z) := by
  have hv := (modelVariance_nonneg m s l e uHat w).trans_lt
    (modelVariance_underestimate m s l e u uHat w hs hl hw hu)
  exact ⟨adaptiveRadius m s l e u uHat w z hv hz,
    adaptiveRadius_measurable m s l e u uHat w z hv hz,
    adaptive_strictly_widens m s l e u uHat w z hs hl hw hu hv hz,
    adaptive_conditional_exact m s l e u uHat w z hs hl hv hz⟩

end Overprecision.PeerBenchmark
