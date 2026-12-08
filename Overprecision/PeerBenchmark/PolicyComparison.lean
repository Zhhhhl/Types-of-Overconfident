import Overprecision.PeerBenchmark.CenterPolicy
import Overprecision.PeerBenchmark.CenterRisk
import Overprecision.PeerBenchmark.WidthSaving

/-!
# 三种纠偏的比较

比较对象共享真实联合分布、可见信号和目标覆盖率。本入口还把逐信号的宽度差
汇总到报告前的期望，给出一个可用点预测风险衡量的上界。文中宽度均指全宽。
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ProbabilityTheory

namespace Overprecision.PeerBenchmark
open NoisyBenchmark (State modelLaw)
open NoisyBenchmark.Disclosure (ownVariance residualTaskVariance)

/-- [J1] 在最短达标半宽 a₀ 下，达到名义条件覆盖当且仅当中心等于真实条件均值
（在信号分布下几乎处处）。这使最短区间的中点也可以识别。 -/
theorem shortest_policy_coverage_iff_center (m : ℝ) (s l e u : ℝ≥0) (w z : ℝ)
    (hs : 0 < s) (hl : 0 < l) (hv : 0 < modelVariance m s l e u w) (hz : 0 < z)
    (c : (ℝ × ℝ) → ℝ) (hc : Measurable c) :
    (∀ᵐ ω ∂modelLaw m s l e u, nominalCoverage z ≤
      conditionalPolicyHit m s l e u w c (fun _ => reportRadius m s l e u w z) ω) ↔
      ∀ᵐ ω ∂modelLaw m s l e u, c (observations w ω) = modelCenter m s l e u w (observations w ω) := by
  let a₀ := reportRadius m s l e u w z
  let v := (modelVariance m s l e u w).toNNReal
  have hD : 0 < ownVariance s l e := by unfold ownVariance; positivity
  have hσ : 0 < residualTaskVariance s l e := by unfold residualTaskVariance; positivity
  have hN : 0 < residualTaskVariance s l e + totalNoise l u w := by unfold totalNoise; positivity
  have hv' : v ≠ 0 := (Real.toNNReal_pos.2 hv).ne'
  have ha : 0 < a₀ := mul_pos hz (Real.sqrt_pos.2 hv)
  have hNom : intervalCoverage v 0 a₀ = nominalCoverage z := by
    have h := congrArg ENNReal.toReal (NoisyBenchmark.gaussian_scaled_interval v hv' z)
    simpa only [intervalCoverage, nominalCoverage, Measure.real, zero_sub, zero_add,
      v, a₀, reportRadius, Real.coe_toNNReal _ hv.le] using h
  have hForm := conditionalPolicyHit_eq m s l e u w c (fun _ => a₀) hc measurable_const hD hN
  constructor
  · intro h
    filter_upwards [hForm, h] with ω hω hTarget
    rw [hω] at hTarget
    -- 未居中时，同一最短半宽所含的质量严格小于 q。
    by_contra hne
    have hShift := intervalCoverage_lt_centered_of_ne hv' ha (sub_ne_zero.mpr (Ne.symm hne))
    exact (not_lt_of_ge hTarget) (hShift.trans_eq hNom)
  · intro h
    filter_upwards [hForm, h] with ω hω hcω
    rw [hω]
    change nominalCoverage z ≤ intervalCoverage v
      (modelCenter m s l e u w (observations w ω) - c (observations w ω)) a₀
    rw [hcω, sub_self]
    exact hNom.ge

/-- 中心差是居中高斯。它的平均绝对值至多为标准差，计量单位与区间宽度相同。 -/
private theorem mean_abs_centerGap_le (m : ℝ) (s l e u uHat : ℝ≥0) (w : ℝ)
    (hD : 0 < ownVariance s l e) (hVar : 0 ≤ centerGapVariance s l e u uHat w) :
    (∫ ω, |centerGap m s l e u uHat w (observations w ω)| ∂modelLaw m s l e u) ≤
      Real.sqrt (centerGapVariance s l e u uHat w) := by
  let P := modelLaw m s l e u
  let d := fun ω => centerGap m s l e u uHat w (observations w ω)
  have hLaw := centerGap_hasLaw m s l e u uHat w hD
  have hLp : MemLp d 2 P := hLaw.hasGaussianLaw.memLp_two
  have hAbsLp : MemLp (fun ω => |d ω|) 2 P := hLp.norm
  -- 因为 E[d]=0，所以 E[d²] 就是中心差的方差。
  have hMean : P[d] = 0 := hLaw.integral_eq.trans integral_id_gaussianReal
  have hSquare : P[d ^ 2] = centerGapVariance s l e u uHat w := by
    have h := hLaw.variance_eq.trans variance_id_gaussianReal
    change Var[d; P] = _ at h
    rwa [variance_eq_sub hLp, hMean, zero_pow (by decide : (2 : ℕ) ≠ 0),
      sub_zero, Real.coe_toNNReal _ hVar] at h
  -- 对 |d| 使用 Var(|d|) ≥ 0，且 |d|²=d²，然后取平方根。
  have h := variance_nonneg (fun ω => |d ω|) P
  rw [variance_eq_sub hAbsLp] at h
  change 0 ≤ (∫ ω, |d ω| ^ 2 ∂P) - (∫ ω, |d ω| ∂P)^2 at h
  simp only [sq_abs] at h
  change (∫ ω, d ω ^ 2 ∂P) = _ at hSquare
  rw [hSquare] at h
  exact Real.le_sqrt_of_sq_le (sub_nonneg.mp h)

/-- [A1] 报告前的平均全宽节省可以用一个实数高斯积分精确计算。给定误差方差 V
和覆盖目标 q 后，信号只通过一维中心偏移 d 进入被积函数。 -/
theorem expectedFullWidthSaving_gaussian (m : ℝ) (s l e u uHat : ℝ≥0) (w z : ℝ)
    (hv : 0 < modelVariance m s l e u w) (hz : 0 < z) (hD : 0 < ownVariance s l e) :
    (∫ ω, fullWidthSaving m s l e u uHat w z hv hz (observations w ω) ∂modelLaw m s l e u) =
      ∫ d, 2 * calibratedRadius (modelVariance m s l e u w).toNNReal (nominalCoverage z)
        (Real.toNNReal_pos.2 hv).ne' (gaussian_nominal_bounds hz).1 (gaussian_nominal_bounds hz).2 d -
        2 * reportRadius m s l e u w z ∂gaussianReal 0 (centerGapVariance s l e u uHat w).toNNReal := by
  -- 用中心偏移的真实分布作换元。精确校准半宽的可测性由其 Lipschitz 性给出。
  let lengthDiff := fun d => 2 * calibratedRadius (modelVariance m s l e u w).toNNReal
    (nominalCoverage z) (Real.toNNReal_pos.2 hv).ne' (gaussian_nominal_bounds hz).1
    (gaussian_nominal_bounds hz).2 d - 2 * reportRadius m s l e u w z
  have hm : Measurable lengthDiff := (measurable_const.mul
    (calibratedRadius_measurable _ _ _ _ _)).sub measurable_const
  exact (centerGap_hasLaw m s l e u uHat w hD).integral_comp (f := lengthDiff) hm.aestronglyMeasurable

/-- [A2] 严格低估噪声时，同时改中心和宽度平均能节省正的全宽。节省量严格小于
点预测 MSE 改善量的平方根的两倍。左边单位为分数，右边取平方根后也是分数。 -/
theorem expectedFullWidthSaving_bounds (m : ℝ) (s l e u uHat : ℝ≥0) (w z : ℝ)
    (hs : 0 < s) (hl : 0 < l) (hw : 0 ≤ w) (hu : uHat < u)
    (hv : 0 < modelVariance m s l e u w) (hz : 0 < z) :
    let saving := ∫ ω, fullWidthSaving m s l e u uHat w z hv hz (observations w ω)
      ∂modelLaw m s l e u
    0 < saving ∧ saving <
      2 * Real.sqrt (actualReportMSE m s l e u uHat w - modelVariance m s l e u w) := by
  let P := modelLaw m s l e u
  let d := fun ω => centerGap m s l e u uHat w (observations w ω)
  let W := fun ω => fullWidthSaving m s l e u uHat w z hv hz (observations w ω)
  let U := fun ω => 2 * |d ω|
  change 0 < P[W] ∧ P[W] < _
  have hD : 0 < ownVariance s l e := by unfold ownVariance; positivity
  have hσ : 0 < NoisyBenchmark.Disclosure.residualTaskVariance s l e := by
    unfold NoisyBenchmark.Disclosure.residualTaskVariance; positivity
  have hN : 0 < NoisyBenchmark.Disclosure.residualTaskVariance s l e + totalNoise l u w := by
    unfold totalNoise; positivity
  have hM : actualReportMSE m s l e u uHat w - modelVariance m s l e u w =
      centerGapVariance s l e u uHat w := centerCorrection_mse_saving m s l e u uHat w hD hN
  -- 逐信号严格不等式适用于几乎所有实现，故可积分；2|d| 支配 W。
  have hp : ∀ᵐ ω ∂P, 0 < W ω := fullWidthSaving_pos_ae m s l e u uHat w z hs hl hw hu hv hz
  have hlt : ∀ᵐ ω ∂P, W ω < U ω := by
    filter_upwards [hp] with ω hω
    have hd : centerGap m s l e u uHat w (observations w ω) ≠ 0 := fun h =>
      hω.ne' ((fullWidthSaving_eq_zero_iff m s l e u uHat w z hv hz _).2 h)
    exact (fullWidthSaving_strict_bounds m s l e u uHat w z hv hz _ hd).2
  have hiU : Integrable U P := (centerGap_hasLaw m s l e u uHat w hD).hasGaussianLaw.integrable.abs.const_mul 2
  have hmW : Measurable W := ((measurable_const.mul
    (adaptiveRadius_measurable m s l e u uHat w z hv hz)).sub measurable_const).comp
    (observations_measurable w)
  have hp' := hp.mono fun _ h => h.le
  have hle := hlt.mono fun _ h => h.le
  have hiW : Integrable W P := hiU.mono_nonneg hmW.aestronglyMeasurable hp' hle
  -- 非负且几乎处处正的可积变量，其期望为正。相同论证排除上界中的等号。
  constructor
  · refine lt_of_le_of_ne (integral_nonneg_of_ae hp') ?_
    intro heq
    have he := (integral_eq_zero_iff_of_nonneg_ae hp' hiW).1 heq.symm
    obtain ⟨ω, hω, heqω⟩ := (hp.and he).exists
    exact hω.ne' heqω
  · have hStrict : P[W] < P[U] := by
      apply lt_of_le_of_ne (integral_mono_ae hiW hiU hle)
      intro heq
      have he := (integral_eq_iff_of_ae_le hiW hiU hle).1 heq
      obtain ⟨ω, hω, heqω⟩ := (hlt.and he).exists
      exact hω.ne heqω
    -- E[2|d|] ≤ 2√Var(d)，而 Var(d) 恰等于原中心多承担的平方风险。
    rw [hM]
    refine hStrict.trans_le ?_
    change (∫ ω, 2 * |d ω| ∂P) ≤ _
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (mean_abs_centerGap_le m s l e u uHat w hD
      (centerGapVariance_pos s l e u uHat w hs hl hw hu).le) (by norm_num)

end Overprecision.PeerBenchmark
