import Overprecision.PeerBenchmark.ConditionalCoverage

/-!
# 保留报告中心的宽度干预

上轮区间中心由主观方差选择。本文件保持这个中心，把半宽改成两条已观察
信号的可测函数。群体总体覆盖率与给定两条信号的覆盖率分别定义。
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

namespace Overprecision.PeerBenchmark
open NoisyBenchmark (State modelLaw trueGap)
open NoisyBenchmark.Disclosure (ownSlope ownVariance residualTaskVariance)

/-- 双侧标准正态的目标覆盖率。z 是相应的分位点。 -/
def nominalCoverage (z : ℝ) : ℝ := (gaussianReal 0 1).real (Icc (-z) z)

/-- 半宽 a 依赖已见的信号 Z，区间中心始终是同一个主观报告。 -/
def widthHits (m : ℝ) (s l e uHat : ℝ≥0) (w : ℝ) (a : (ℝ × ℝ) → ℝ) : Set State :=
  let f := pointForecast m s l e (totalNoise l uHat w) w
  {ω | trueGap ω ∈ Icc (f (observations w ω) - a (observations w ω))
    (f (observations w ω) + a (observations w ω))}

/-- 给定 (Y,Q) 后命中指示函数的条件期望。 -/
def conditionalHitWidth (m : ℝ) (s l e u uHat : ℝ≥0) (w : ℝ)
    (a : (ℝ × ℝ) → ℝ) : State → ℝ :=
  (modelLaw m s l e u)[(widthHits m s l e uHat w a).indicator (fun _ => (1 : ℝ)) |
    signalSigma w]

/-- 常数半宽取原报告半宽时，宽度模型回到原来的条件覆盖。 -/
theorem conditionalHitWidth_original (m : ℝ) (s l e u uHat : ℝ≥0) (w z : ℝ) :
    conditionalHitWidth m s l e u uHat w (fun _ => reportRadius m s l e uHat w z) =
      conditionalHit m s l e u uHat w z := rfl

/-- [P1] 给定同一个信号状态，旧报告的中心差与政策半宽都固定。
真实条件概率是残差在相应偏移高斯区间中的概率。 -/
theorem conditionalHitWidth_eq (m : ℝ) (s l e u uHat : ℝ≥0) (w : ℝ)
    (a : (ℝ × ℝ) → ℝ) (ha : Measurable a)
    (hD : 0 < ownVariance s l e)
    (hN : 0 < residualTaskVariance s l e + totalNoise l u w) :
    conditionalHitWidth m s l e u uHat w a =ᵐ[modelLaw m s l e u] fun ω =>
      let x := observations w ω
      let d := centerGap m s l e u uHat w x
      (gaussianReal 0 (modelVariance m s l e u w).toNNReal).real (Icc (d-a x) (d+a x)) := by
  let X := optimalError m s l e u w
  let d := centerGap m s l e u uHat w
  -- 第一步：T 命中原中心两侧各 a 的区间，等价于真实残差命中以 d 为中心的区间。
  have hhits : widthHits m s l e uHat w a =
      {ω | X ω ∈ Icc (d (observations w ω)-a (observations w ω))
        (d (observations w ω)+a (observations w ω))} := by
    ext ω
    have hX : X ω =
        pointForecast m s l e (totalNoise l u w) w (observations w ω) - trueGap ω := rfl
    simp only [widthHits, Set.mem_ofPred_eq, Set.mem_Icc]
    rw [hX]
    dsimp only [d, centerGap]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨by linarith, by linarith⟩
  -- 第二步：可测半宽与可测中心由同一个 Z 决定，使用独立残差的条件积分。
  have hd : Measurable d := (pointForecast_measurable _ _ _ _ _ _).sub
    (pointForecast_measurable _ _ _ _ _ _)
  have hcond := condExp_interval_width_of_indep (optimalError_measurable m s l e u w)
    (observations_measurable w) hd ha (optimalError_indep_observations m s l e u w hD hN)
  -- 第三步：将残差的边际推前律替换为真实最优风险确定的高斯律。
  have hmap : (modelLaw m s l e u).map (optimalError m s l e u w) =
      gaussianReal 0 (modelVariance m s l e u w).toNNReal :=
    (optimalError_hasLaw m s l e u w).map_eq
  rw [hmap] at hcond
  simpa only [conditionalHitWidth, hhits, signalSigma, X, d] using hcond

/-- 原报告在真实模型中的总体 MSE。中心化高斯模型中它也等于总体误差方差。 -/
def actualReportMSE (m : ℝ) (s l e u uHat : ℝ≥0) (w : ℝ) : ℝ :=
  disclosedLawRisk m s l e u w (totalNoise l uHat w) w

/-- [P2] 若只要求总体覆盖，一个固定半宽确实足够。用实际报告误差的
总体标准差乘 z，Gaussian 标准化后正好达到总体名义概率。 -/
theorem constant_width_marginal_exact (m : ℝ) (s l e u uHat : ℝ≥0) (w z : ℝ)
    (hv : 0 < actualReportMSE m s l e u uHat w) :
    (modelLaw m s l e u).real
        (widthHits m s l e uHat w (fun _ => z * Real.sqrt (actualReportMSE m s l e u uHat w))) =
      nominalCoverage z := by
  let b := Bias.benchmarkLoading s l e (totalNoise l uHat w) w
  let k := ownSlope s l e b
  let X := placementError m w k b
  let v := actualReportMSE m s l e u uHat w
  let a := z * Real.sqrt v
  -- 总体报告误差是五维高斯向量的居中线性组合。
  have hX := placementError_hasGaussianLaw m s l e u w k b
  have hMap : (modelLaw m s l e u).map X = gaussianReal 0 v.toNNReal := by
    change (modelLaw m s l e u).map (placementError m w k b) =
      gaussianReal 0 (placementRisk m s l e u w k b).toNNReal
    rw [hX.map_eq_gaussianReal, placementError_mean_zero, placementError_variance_eq_risk]
  -- 固定宽度的命中事件是报告误差落在 [-a,a]，无需条件方差公式。
  have hhits : widthHits m s l e uHat w (fun _ => a) = X ⁻¹' Icc (-a) a := by
    ext ω
    have hx : X ω =
        pointForecast m s l e (totalNoise l uHat w) w (observations w ω) - trueGap ω := rfl
    simp only [widthHits, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc]
    rw [hx]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨by linarith, by linarith⟩
  change (modelLaw m s l e u).real (widthHits m s l e uHat w (fun _ => a)) = _
  rw [hhits, Measure.real, ← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Icc,
    hMap]
  have hv₀ : 0 ≤ v := hv.le
  have h := NoisyBenchmark.gaussian_scaled_interval v.toNNReal (Real.toNNReal_pos.2 hv).ne' z
  simpa only [nominalCoverage, Measure.real, a, Real.coe_toNNReal v hv₀] using
    congrArg ENNReal.toReal h

end Overprecision.PeerBenchmark
