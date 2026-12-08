import Overprecision.PeerBenchmark.PrecisionGap
import Overprecision.PeerBenchmark.ConditionalResidual
import Overprecision.PeerBenchmark.ConditionalInterval
import Overprecision.PeerBenchmark.ShiftedCoverage

/-!
# 给定自身信号和参照均分后，预测区间仍然欠覆盖

沿用前一轮的五维真实高斯模型。报告者知道对手在参照中的权重 w，
但可能低估独立基准噪声 U 的方差。条件信息是两条可见信号 Y,Q，
而不是任务状态 S。条件概率用命中指示函数的条件期望表示。
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

namespace Overprecision.PeerBenchmark
open NoisyBenchmark (State modelLaw trueGap)
open NoisyBenchmark.Disclosure (ownVariance ownSlope residualTaskVariance residualGain)

/-- 两条观察信号给定后，预测者按所相信的 n 和 w 报告条件分差。 -/
def pointForecast (m s l e n w : ℝ) (z : ℝ × ℝ) : ℝ :=
  let b := Bias.benchmarkLoading s l e n w
  ownSlope s l e b * (z.1-m) - b * (z.2-m)

/-- 固定模型参数后，预测中心是观察信号的可测仿射函数。 -/
theorem pointForecast_measurable (m s l e n w : ℝ) :
    Measurable (pointForecast m s l e n w) := by
  unfold pointForecast
  fun_prop

/-- 真实模型按其方差使用两条信号时的残差 MSE。条件残差律把它解释为预测方差。 -/
def modelVariance (m : ℝ) (s l e u : ℝ≥0) (w : ℝ) : ℝ :=
  disclosedLawRisk m s l e u w (totalNoise l u w) w

theorem modelVariance_nonneg (m : ℝ) (s l e u : ℝ≥0) (w : ℝ) :
    0 ≤ modelVariance m s l e u w := by
  unfold modelVariance disclosedLawRisk placementRisk
  exact integral_nonneg fun _ => sq_nonneg _

/-- [C1] 概率积分中的残差风险等于已求出的最优风险多项式。 -/
theorem modelVariance_eq (m : ℝ) (s l e u : ℝ≥0) (w : ℝ)
    (hD : ownVariance s l e ≠ 0)
    (hN : residualTaskVariance s l e + totalNoise l u w ≠ 0) :
    modelVariance m s l e u w = PrecisionGap.efficientVariance s l e (totalNoise l u w) w := by
  unfold modelVariance
  rw [disclosedLawRisk_eq, PrecisionGap.optimalRisk_eq hD hN]

/-- 当 s,l 为正，对手权重非负时，低估独立基准噪声会严格低估剩余预测方差。
w²·l 在真实与报告两个总噪声参数中相同，比较时消去。 -/
theorem modelVariance_underestimate (m : ℝ) (s l e u uHat : ℝ≥0) (w : ℝ)
    (hs : 0 < s) (hl : 0 < l) (hw : 0 ≤ w) (hu : uHat < u) :
    modelVariance m s l e uHat w < modelVariance m s l e u w := by
  have hD : 0 < ownVariance s l e := by unfold ownVariance; positivity
  have hσ : 0 < residualTaskVariance s l e := by unfold residualTaskVariance; positivity
  have hN (v : ℝ≥0) : 0 < residualTaskVariance s l e + totalNoise l v w := by
    unfold totalNoise
    positivity
  have hγ : 0 < Bias.benchmarkGain s l e w := by
    unfold Bias.benchmarkGain residualGain
    positivity
  have huR : (uHat : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have htotal : totalNoise l uHat w < totalNoise l u w := by
    unfold totalNoise
    linarith only [huR]
  rw [modelVariance_eq m s l e uHat w hD.ne' (hN uHat).ne',
    modelVariance_eq m s l e u w hD.ne' (hN u).ne']
  exact PrecisionGap.efficientVariance_strict_miscalibration (hN u) (hN uHat) hγ.ne' htotal

abbrev signalSigma (w : ℝ) : MeasurableSpace State :=
  MeasurableSpace.comap (observations w) inferInstance

/-- 按主观标准差和正态分位点 z 报告的预测半宽。 -/
def reportRadius (m : ℝ) (s l e uHat : ℝ≥0) (w z : ℝ) : ℝ :=
  z * Real.sqrt (modelVariance m s l e uHat w)

/-- 根据已见的两条信号，报告区间能否包含后来实现的真实分差。 -/
def forecastHits (m : ℝ) (s l e uHat : ℝ≥0) (w z : ℝ) : Set State :=
  let f := pointForecast m s l e (totalNoise l uHat w) w
  let r := reportRadius m s l e uHat w z
  {ω | trueGap ω ∈ Icc (f (observations w ω)-r) (f (observations w ω)+r)}

/-- 给定 (Y,Q) 的实际覆盖率，定义为命中指示函数的条件期望。 -/
def conditionalHit (m : ℝ) (s l e u uHat : ℝ≥0) (w z : ℝ) : State → ℝ :=
  (modelLaw m s l e u)[(forecastHits m s l e uHat w z).indicator (fun _ => (1 : ℝ)) |
    signalSigma w]

/-- 同一组已观察信号下，真实最优中心减去主观报告中心。 -/
def centerGap (m : ℝ) (s l e u uHat : ℝ≥0) (w : ℝ) (x : ℝ × ℝ) : ℝ :=
  pointForecast m s l e (totalNoise l u w) w x -
    pointForecast m s l e (totalNoise l uHat w) w x

/-- 中心误差来自报告与真实基准权重之差，乘上未被自身信号解释的基准偏离。 -/
theorem centerGap_eq (m : ℝ) (s l e u uHat : ℝ≥0) (w : ℝ) (x : ℝ × ℝ)
    (hD : ownVariance s l e ≠ 0) :
    centerGap m s l e u uHat w x =
      (Bias.benchmarkLoading s l e (totalNoise l uHat w) w -
        Bias.benchmarkLoading s l e (totalNoise l u w) w) *
        ((x.2-m) - (s : ℝ)/ownVariance s l e * (x.1-m)) := by
  -- 展开 k(b)=(l+s·b)/D 后，两边共有的 l/D 项抵消。
  unfold centerGap pointForecast ownSlope
  field_simp [hD]
  ring

/-- [C2] 条件覆盖率是居中高斯残差在偏移区间内的质量。
偏移是给定 (Y,Q) 后的中心差，条件方差来自真实模型。 -/
theorem conditionalHit_eq_shiftedGaussian (m : ℝ) (s l e u uHat : ℝ≥0) (w z : ℝ)
    (hD : 0 < ownVariance s l e)
    (hN : 0 < residualTaskVariance s l e + totalNoise l u w) :
    conditionalHit m s l e u uHat w z =ᵐ[modelLaw m s l e u] fun ω =>
      let d := centerGap m s l e u uHat w (observations w ω)
      let r := reportRadius m s l e uHat w z
      (gaussianReal 0 (modelVariance m s l e u w).toNNReal).real (Icc (d-r) (d+r)) := by
  let X := optimalError m s l e u w
  let d := centerGap m s l e u uHat w
  let r := reportRadius m s l e uHat w z
  -- 第一步：T 在以主观报告为中心的区间内，当且仅当真实残差 X 在以 d 为中心的区间内。
  have hhits : forecastHits m s l e uHat w z =
      {ω | X ω ∈ Icc (d (observations w ω)-r) (d (observations w ω)+r)} := by
    ext ω
    have hX : X ω =
        pointForecast m s l e (totalNoise l u w) w (observations w ω) - trueGap ω := rfl
    simp only [forecastHits, Set.mem_ofPred_eq, Set.mem_Icc]
    change
      (pointForecast m s l e (totalNoise l uHat w) w (observations w ω) - r ≤ trueGap ω ∧
        trueGap ω ≤ pointForecast m s l e (totalNoise l uHat w) w (observations w ω) + r) ↔
      (d (observations w ω) - r ≤ X ω ∧ X ω ≤ d (observations w ω) + r)
    rw [hX]
    dsimp only [d, centerGap]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨by linarith, by linarith⟩
  -- 第二步：应用两条信号与真实残差的独立性，把条件覆盖改为残差的边际概率。
  have hd : Measurable d := (pointForecast_measurable _ _ _ _ _ _).sub
    (pointForecast_measurable _ _ _ _ _ _)
  have hcond := condExp_interval_of_indep (optimalError_measurable m s l e u w)
    (observations_measurable w) hd (optimalError_indep_observations m s l e u w hD hN) r
  -- 第三步：真实残差的推前律是均值零、方差为真实最优风险的高斯律。
  have hmap : (modelLaw m s l e u).map (optimalError m s l e u w) =
      gaussianReal 0 (modelVariance m s l e u w).toNNReal :=
    (optimalError_hasLaw m s l e u w).map_eq
  rw [hmap] at hcond
  simpa only [conditionalHit, hhits, signalSigma, X, d, r] using hcond

/-- [C3] 基准噪声低报时，给定两条信号的实际覆盖率几乎处处严格低于名义覆盖率。
即使中心偏移为零，主观标准差给出的半宽也太短。 -/
theorem conditional_undercoverage (m : ℝ) (s l e u uHat : ℝ≥0) (w z : ℝ)
    (hs : 0 < s) (hl : 0 < l) (hw : 0 ≤ w) (hu : uHat < u) (hz : 0 < z) :
    ∀ᵐ ω ∂modelLaw m s l e u,
      conditionalHit m s l e u uHat w z ω < (gaussianReal 0 1).real (Icc (-z) z) := by
  have hD : 0 < ownVariance s l e := by unfold ownVariance; positivity
  have hσ : 0 < residualTaskVariance s l e := by unfold residualTaskVariance; positivity
  have hN : 0 < residualTaskVariance s l e + totalNoise l u w := by unfold totalNoise; positivity
  have hnn := modelVariance_nonneg m s l e uHat w
  have hv := modelVariance_underestimate m s l e u uHat w hs hl hw hu
  have hvNN := (Real.toNNReal_lt_toNNReal_iff_of_nonneg hnn).2 hv
  -- 每个信号实现的区间至多达到同宽居中区间的概率。主观半宽严格更小。
  filter_upwards [conditionalHit_eq_shiftedGaussian m s l e u uHat w z hD hN] with ω hω
  rw [hω]
  have h := gaussian_shifted_nominal_undercoverage hvNN hz
    (centerGap m s l e u uHat w (observations w ω))
  have hMass := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2 h
  simpa only [Measure.real, reportRadius, Real.coe_toNNReal _ hnn] using hMass

/-- [C4] 如果在报告者自己的概率定律下结算，并且报告方差为正，条件覆盖恰为名义值。
此时两个概率模型相同，中心没有偏移，并以正确标准差标准化。 -/
theorem conditional_nominal_in_report_model (m : ℝ) (s l e uHat : ℝ≥0) (w z : ℝ)
    (hD : 0 < ownVariance s l e)
    (hN : 0 < residualTaskVariance s l e + totalNoise l uHat w)
    (hv : 0 < modelVariance m s l e uHat w) :
    conditionalHit m s l e uHat uHat w z =ᵐ[modelLaw m s l e uHat] fun _ =>
      (gaussianReal 0 1).real (Icc (-z) z) := by
  filter_upwards [conditionalHit_eq_shiftedGaussian m s l e uHat uHat w z hD hN] with ω hω
  rw [hω]
  simp only [centerGap, sub_self, zero_sub, zero_add]
  have h := NoisyBenchmark.gaussian_scaled_interval (modelVariance m s l e uHat w).toNNReal
    (Real.toNNReal_pos.2 hv).ne' z
  have hMass := congrArg ENNReal.toReal h
  simpa only [Measure.real, reportRadius, Real.coe_toNNReal _ hv.le] using hMass

end Overprecision.PeerBenchmark
