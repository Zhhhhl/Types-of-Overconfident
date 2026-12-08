import Overprecision.PeerBenchmark.Repair

/-!
# 两条信号给定后，改变报告中心和半宽

同一真实概率律下比较所有使用两条已见信号的报告策略。给定信号后，真实中心
减去目标分差的残差服从同一个居中高斯律。因而可以先把区间换成残差区间，
再分别考察移动中心与改变半宽的效果。
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

namespace Overprecision.PeerBenchmark

open NoisyBenchmark (State modelLaw trueGap)
open NoisyBenchmark.Disclosure (ownVariance residualTaskVariance)

/-- 模型按噪声方差 u 选择的点预测。代入真实 u 得真实中心，代入主观 uHat 得原中心。 -/
abbrev modelCenter (m : ℝ) (s l e u : ℝ≥0) (w : ℝ) : (ℝ × ℝ) → ℝ :=
  pointForecast m s l e (totalNoise l u w) w

/-- 报告区间在事后是否覆盖真实分差。中心 c、半宽 a 都由两条已见信号决定。 -/
def policyHits (w : ℝ) (c a : (ℝ × ℝ) → ℝ) : Set State :=
  {ω | trueGap ω ∈ Icc (c (observations w ω) - a (observations w ω))
    (c (observations w ω) + a (observations w ω))}

/-- 在真实概率律下，给定两条信号后，这份报告的条件命中概率。 -/
def conditionalPolicyHit (m : ℝ) (s l e u : ℝ≥0) (w : ℝ)
    (c a : (ℝ × ℝ) → ℝ) : State → ℝ :=
  (modelLaw m s l e u)[(policyHits w c a).indicator (fun _ => (1 : ℝ)) | signalSigma w]

/-- 固定为主观中心时，通用策略与上一轮的宽度干预有完全相同的命中事件。 -/
theorem conditionalPolicyHit_report (m : ℝ) (s l e u uHat : ℝ≥0) (w : ℝ)
    (a : (ℝ × ℝ) → ℝ) :
    conditionalPolicyHit m s l e u w (modelCenter m s l e uHat w) a =
      conditionalHitWidth m s l e u uHat w a := rfl

/-- [C1] 一般中心的覆盖公式。写 X=f*−T、d=f*−c。逐点把命中改写成
d−a≤X≤d+a。条件于信号后，X 独立且服从 N(0,V)，故对这个区间取高斯质量。 -/
theorem conditionalPolicyHit_eq (m : ℝ) (s l e u : ℝ≥0) (w : ℝ)
    (c a : (ℝ × ℝ) → ℝ) (hc : Measurable c) (ha : Measurable a)
    (hD : 0 < ownVariance s l e)
    (hN : 0 < residualTaskVariance s l e + totalNoise l u w) :
    conditionalPolicyHit m s l e u w c a =ᵐ[modelLaw m s l e u] fun ω =>
      let x := observations w ω
      intervalCoverage (modelVariance m s l e u w).toNNReal
        (modelCenter m s l e u w x - c x) (a x) := by
  let d := fun x => modelCenter m s l e u w x - c x
  -- 两条端点不等式分别从 c−a≤T 与 T≤c+a 变形得到，顺序对调。
  have hevent : policyHits w c a =
      {ω | optimalError m s l e u w ω ∈ Icc (d (observations w ω) - a (observations w ω))
        (d (observations w ω) + a (observations w ω))} := by
    ext ω
    have hX : optimalError m s l e u w ω =
        modelCenter m s l e u w (observations w ω) - trueGap ω := rfl
    simp only [policyHits, Set.mem_ofPred_eq, Set.mem_Icc, hX, d]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  -- 中心和半宽都可测，所以条件积分定理适用于这两个信号函数。
  have hd : Measurable d := (pointForecast_measurable _ _ _ _ _ _).sub hc
  have hcond := condExp_interval_width_of_indep (optimalError_measurable m s l e u w)
    (observations_measurable w) hd ha (optimalError_indep_observations m s l e u w hD hN)
  have hmap : (modelLaw m s l e u).map (optimalError m s l e u w) =
      gaussianReal 0 (modelVariance m s l e u w).toNNReal :=
    (optimalError_hasLaw m s l e u w).map_eq
  rw [hmap] at hcond
  simpa only [conditionalPolicyHit, hevent, signalSigma, intervalCoverage, d] using hcond

/-- [C2] 选对中心后 d=0。用任意可测半宽时，覆盖率可以直接从居中高斯区间读出。 -/
theorem centered_policy_coverage (m : ℝ) (s l e u : ℝ≥0) (w : ℝ)
    (a : (ℝ × ℝ) → ℝ) (ha : Measurable a)
    (hD : 0 < ownVariance s l e)
    (hN : 0 < residualTaskVariance s l e + totalNoise l u w) :
    conditionalPolicyHit m s l e u w (modelCenter m s l e u w) a
      =ᵐ[modelLaw m s l e u] fun ω =>
        intervalCoverage (modelVariance m s l e u w).toNNReal 0 (a (observations w ω)) := by
  simpa only [sub_self] using conditionalPolicyHit_eq m s l e u w (modelCenter m s l e u w) a
    (pointForecast_measurable _ _ _ _ _ _) ha hD hN

/-- [C3] 给每份报告同样的非负半宽，真实中心使条件覆盖最大。
密度以零为峰且两侧对称，所以同长的偏移区间所含的概率至多等于居中区间。 -/
theorem conditionalPolicyHit_le_centered (m : ℝ) (s l e u : ℝ≥0) (w : ℝ)
    (c a : (ℝ × ℝ) → ℝ) (hc : Measurable c) (ha : Measurable a) (ha₀ : ∀ x, 0 ≤ a x)
    (hD : 0 < ownVariance s l e) (hN : 0 < residualTaskVariance s l e + totalNoise l u w)
    (hv : 0 < modelVariance m s l e u w) :
    ∀ᵐ ω ∂modelLaw m s l e u, conditionalPolicyHit m s l e u w c a ω ≤
      conditionalPolicyHit m s l e u w (modelCenter m s l e u w) a ω := by
  filter_upwards [conditionalPolicyHit_eq m s l e u w c a hc ha hD hN,
    centered_policy_coverage m s l e u w a ha hD hN] with ω hC hBest
  rw [hC, hBest]
  simp only [intervalCoverage, zero_sub, zero_add, Measure.real]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (gaussian_shifted_interval_le_centered (Real.toNNReal_pos.2 hv).ne' (ha₀ _) _)

private theorem policy_denominators (s l e u : ℝ≥0) (w : ℝ) (hs : 0 < s) (hl : 0 < l) :
    0 < ownVariance s l e ∧ 0 < residualTaskVariance s l e + totalNoise l u w := by
  have hD : 0 < ownVariance s l e := by unfold ownVariance; positivity
  have hσ : 0 < residualTaskVariance s l e := by unfold residualTaskVariance; positivity
  exact ⟨hD, by unfold totalNoise; positivity⟩

/-- [C4] 低估了参照噪声时，保留原半宽，任意可测的新中心仍严格欠覆盖。
即使令偏移为零，z√Vhat 也短于达到名义概率所需的 z√V。 -/
theorem center_only_undercoverage (m : ℝ) (s l e u uHat : ℝ≥0) (w z : ℝ)
    (hs : 0 < s) (hl : 0 < l) (hw : 0 ≤ w) (hu : uHat < u) (hz : 0 < z)
    (c : (ℝ × ℝ) → ℝ) (hc : Measurable c) :
    ∀ᵐ ω ∂modelLaw m s l e u,
      conditionalPolicyHit m s l e u w c (fun _ => reportRadius m s l e uHat w z) ω <
        nominalCoverage z := by
  obtain ⟨hD, hN⟩ := policy_denominators s l e u w hs hl
  have hnn := modelVariance_nonneg m s l e uHat w
  have hvar := (Real.toNNReal_lt_toNNReal_iff_of_nonneg hnn).2
    (modelVariance_underestimate m s l e u uHat w hs hl hw hu)
  filter_upwards [conditionalPolicyHit_eq m s l e u w c (fun _ => reportRadius m s l e uHat w z)
    hc measurable_const hD hN] with ω hω
  rw [hω]
  have h := gaussian_shifted_nominal_undercoverage hvar hz
    (modelCenter m s l e u w (observations w ω) - c (observations w ω))
  have hMass := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2 h
  simpa only [intervalCoverage, nominalCoverage, Measure.real, reportRadius,
    Real.coe_toNNReal _ hnn] using hMass

/-- 原半宽配上最佳中心时的确切覆盖。标准化后的端点是 ±z√Vhat/√V；
这个覆盖率在所有观察状态相同，且在 [C3] 的比较中可达到。 -/
theorem center_only_best_coverage (m : ℝ) (s l e u uHat : ℝ≥0) (w z : ℝ)
    (hs : 0 < s) (hl : 0 < l) (hv : 0 < modelVariance m s l e u w) :
    conditionalPolicyHit m s l e u w (modelCenter m s l e u w)
      (fun _ => reportRadius m s l e uHat w z) =ᵐ[modelLaw m s l e u] fun _ =>
        nominalCoverage (reportRadius m s l e uHat w z / Real.sqrt (modelVariance m s l e u w)) := by
  obtain ⟨hD, hN⟩ := policy_denominators s l e u w hs hl
  filter_upwards [centered_policy_coverage m s l e u w
    (fun _ => reportRadius m s l e uHat w z) measurable_const hD hN] with ω hω
  rw [hω]
  let a := reportRadius m s l e uHat w z
  let v := modelVariance m s l e u w
  -- 把原半宽 a 除以真实残差的标准差 √v，换到标准正态的尺度。
  have hScale := congrArg ENNReal.toReal (NoisyBenchmark.gaussian_centered_interval_standardize
    v.toNNReal (Real.toNNReal_pos.2 hv).ne' a)
  simpa only [intervalCoverage, nominalCoverage, Measure.real, Real.coe_toNNReal v hv.le,
    zero_add, zero_sub] using hScale

/-- [C5] 同时使用真实条件均值和真实条件标准差后，覆盖率恰为名义值。
居中后只剩零均值残差，把两个端点除以 √V 就得到标准正态区间 [−z,z]。 -/
theorem joint_repair_exact (m : ℝ) (s l e u : ℝ≥0) (w z : ℝ)
    (hs : 0 < s) (hl : 0 < l) (hv : 0 < modelVariance m s l e u w) :
    conditionalPolicyHit m s l e u w (modelCenter m s l e u w)
      (fun _ => reportRadius m s l e u w z)
      =ᵐ[modelLaw m s l e u] fun _ => nominalCoverage z := by
  obtain ⟨hD, hN⟩ := policy_denominators s l e u w hs hl
  exact conditional_nominal_in_report_model m s l e u w z hD hN hv

/-- [C6] 同时纠偏以最短的半宽达标。任何策略只要在给定信号后达到名义覆盖，
则在几乎所有这些信号下，其半宽都至少等于 z√V。 -/
theorem calibrated_policy_width_lower_bound (m : ℝ) (s l e u : ℝ≥0) (w z : ℝ)
    (hs : 0 < s) (hl : 0 < l) (hv : 0 < modelVariance m s l e u w)
    (c a : (ℝ × ℝ) → ℝ) (hc : Measurable c) (ha : Measurable a) (ha₀ : ∀ x, 0 ≤ a x)
    (hTarget : ∀ᵐ ω ∂modelLaw m s l e u, nominalCoverage z ≤
      conditionalPolicyHit m s l e u w c a ω) :
    ∀ᵐ ω ∂modelLaw m s l e u, reportRadius m s l e u w z ≤ a (observations w ω) := by
  obtain ⟨hD, hN⟩ := policy_denominators s l e u w hs hl
  filter_upwards [conditionalPolicyHit_eq m s l e u w c a hc ha hD hN, hTarget] with ω hω ht
  rw [hω] at ht
  have h := gaussian_calibrated_width_lower_bound (Real.toNNReal_pos.2 hv).ne' (ha₀ _) ht
  simpa only [reportRadius, Real.coe_toNNReal _ hv.le] using h

end Overprecision.PeerBenchmark
