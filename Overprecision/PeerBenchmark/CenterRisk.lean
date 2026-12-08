import Overprecision.PeerBenchmark.RepairTails

/-!
# 同时给定两条信号以后，纠正点预测中心可以减少多少平方损失

真实相对表现为 T，观察到的两条信号为 Z=(Y,Q)，真实最优预测记为 f*(Z)。
评价对象是实际发生的平方误差。预测区间的半宽不进入这个损失函数。
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace Overprecision.PeerBenchmark

open NoisyBenchmark (State modelLaw trueGap)
open NoisyBenchmark.Disclosure (ownVariance ownSlope residualTaskVariance)

/-- 条件 MSE 是在真实模型下，以两条已见信号为条件的平方误差期望。 -/
def conditionalPointMSE (m : ℝ) (s l e u : ℝ≥0) (w : ℝ) (c : ℝ × ℝ → ℝ) : State → ℝ :=
  (modelLaw m s l e u)[fun ω => (c (observations w ω) - trueGap ω)^2 | signalSigma w]

/-- [M1] 对中心为零、方差为 v 的高斯残差 X，E[(X-a)²]=v+a²。 -/
private theorem gaussian_shifted_second_moment (v : ℝ≥0) (a : ℝ) :
    (∫ x : ℝ, (x - a)^2 ∂gaussianReal 0 v) = (v : ℝ) + a ^ 2 := by
  let μ := gaussianReal 0 v
  have hid : MemLp (fun x : ℝ => x) 2 μ := IsGaussian.memLp_two_id
  -- E[X²]=v，因为 E[X]=0。
  have hsq := variance_of_integral_eq_zero (μ := μ) measurable_id'.aemeasurable
    (show (∫ x : ℝ, x ∂μ) = 0 from integral_id_gaussianReal)
  have hintegral : (∫ x : ℝ, x^2 ∂μ) = (v : ℝ) :=
    hsq.symm.trans variance_fun_id_gaussianReal
  -- 展开 (X-a)²=X²-2aX+a²，线性交叉项的期望是零。
  change (∫ x : ℝ, (x - a)^2 ∂μ) = _
  simp_rw [show ∀ x : ℝ, (x-a)^2 = x^2 - (2*a)*x + a^2 by intro x; ring]
  have hcross : Integrable (fun x : ℝ => (2*a)*x) μ := (hid.integrable one_le_two).const_mul (2*a)
  have hdiff : Integrable (fun x : ℝ => x^2 - (2*a)*x) μ := hid.integrable_sq.sub hcross
  rw [integral_add hdiff (integrable_const (a^2)), integral_sub hid.integrable_sq hcross,
    integral_const_mul, hintegral]
  simp [μ]

/-- [M2] 任意可测中心 c，只要实际平方误差可积，其条件 MSE 恰好是
真实条件方差 V 加上中心与 f* 的距离平方。等式在真实概率下几乎处处成立。 -/
theorem conditionalPointMSE_eq_variance_add_sq (m : ℝ) (s l e u : ℝ≥0) (w : ℝ)
    (c : ℝ × ℝ → ℝ) (hc : Measurable c)
    (hint : Integrable (fun ω => (c (observations w ω) - trueGap ω)^2) (modelLaw m s l e u))
    (hD : 0 < ownVariance s l e) (hN : 0 < residualTaskVariance s l e + totalNoise l u w) :
    conditionalPointMSE m s l e u w c =ᵐ[modelLaw m s l e u] fun ω =>
      modelVariance m s l e u w +
        (pointForecast m s l e (totalNoise l u w) w (observations w ω) - c (observations w ω))^2 := by
  let f := pointForecast m s l e (totalNoise l u w) w
  let X := optimalError m s l e u w
  let d := fun z => f z - c z
  let L := fun p : (ℝ × ℝ) × ℝ => (p.2 - d p.1)^2
  have hd : Measurable d := (pointForecast_measurable _ _ _ _ _ _).sub hc
  have hL : Measurable L := (measurable_snd.sub (hd.comp measurable_fst)).pow_const _
  -- 因为 X=f*(Z)-T，d=f*(Z)-c(Z)，所以 c(Z)-T=X-d。
  have hfun : (fun ω => L (observations w ω, X ω)) =
      (fun ω => (c (observations w ω) - trueGap ω)^2) := by
    funext ω
    change ((f (observations w ω) - trueGap ω) - (f (observations w ω) - c (observations w ω)))^2 = _
    ring
  -- 独立性允许给定 Z 后仅对 X 的边际高斯定律做积分。
  have h := condExp_pair_of_indep (optimalError_measurable m s l e u w)
    (observations_measurable w) (optimalError_indep_observations m s l e u w hD hN)
    hL.stronglyMeasurable (hfun ▸ hint)
  rw [hfun] at h
  have hlaw : (modelLaw m s l e u).map X = gaussianReal 0 (modelVariance m s l e u w).toNNReal :=
    (optimalError_hasLaw m s l e u w).map_eq
  filter_upwards [h] with ω hω
  change _ = modelVariance m s l e u w + (d (observations w ω))^2
  rw [conditionalPointMSE, hω, hlaw]
  change (∫ x : ℝ, (x - d (observations w ω))^2 ∂gaussianReal 0 _) = _
  rw [gaussian_shifted_second_moment, Real.coe_toNNReal _ (modelVariance_nonneg _ _ _ _ _ _)]

/-- [M3] 保留主观中心时，条件 MSE 为 V+d(Z)²。只加宽区间仍使用这个点预测。 -/
theorem conditionalPointMSE_reported (m : ℝ) (s l e u uHat : ℝ≥0) (w : ℝ)
    (hD : 0 < ownVariance s l e) (hN : 0 < residualTaskVariance s l e + totalNoise l u w) :
    conditionalPointMSE m s l e u w (pointForecast m s l e (totalNoise l uHat w) w)
      =ᵐ[modelLaw m s l e u] fun ω =>
        modelVariance m s l e u w + (centerGap m s l e u uHat w (observations w ω))^2 := by
  let b := Bias.benchmarkLoading s l e (totalNoise l uHat w) w
  -- 报告误差属于高斯线性组合，故其二阶矩有限。
  exact conditionalPointMSE_eq_variance_add_sq m s l e u w _
    (pointForecast_measurable _ _ _ _ _ _)
    (placementError_hasGaussianLaw m s l e u w (ownSlope s l e b) b).memLp_two.integrable_sq hD hN

/-- [M4] 改到真实中心后 d=0，条件 MSE 处处有常数版本 V。
只改中心和同时改中心、宽度的点预测完全相同。 -/
theorem conditionalPointMSE_corrected (m : ℝ) (s l e u : ℝ≥0) (w : ℝ)
    (hD : 0 < ownVariance s l e) (hN : 0 < residualTaskVariance s l e + totalNoise l u w) :
    conditionalPointMSE m s l e u w (pointForecast m s l e (totalNoise l u w) w)
      =ᵐ[modelLaw m s l e u] fun _ => modelVariance m s l e u w := by
  simpa [centerGap] using conditionalPointMSE_reported m s l e u u w hD hN

/-- [M5] 对信号取平均后，修正中心节省的 MSE 恰为中心差的方差
(bHat-b*)²(σ+n)。左侧两种点预测在同一真实五维模型下结算。 -/
theorem centerCorrection_mse_saving (m : ℝ) (s l e u uHat : ℝ≥0) (w : ℝ)
    (hD : 0 < ownVariance s l e) (hN : 0 < residualTaskVariance s l e + totalNoise l u w) :
    disclosedLawRisk m s l e u w (totalNoise l uHat w) w - modelVariance m s l e u w =
      centerGapVariance s l e u uHat w := by
  let P := modelLaw m s l e u
  let d := fun ω => centerGap m s l e u uHat w (observations w ω)
  let v := centerGapVariance s l e u uHat w
  have hd := centerGap_hasLaw m s l e u uHat w hD
  have hv : 0 ≤ v := mul_nonneg (sq_nonneg _) hN.le
  -- 条件 MSE 在信号分布下取期望，会回到无条件 MSE（迭代期望）。
  have htot := integral_congr_ae (conditionalPointMSE_reported m s l e u uHat w hD hN)
  unfold conditionalPointMSE at htot
  rw [integral_condExp (observations_measurable w).comap_le] at htot
  change disclosedLawRisk m s l e u w (totalNoise l uHat w) w =
    ∫ ω, modelVariance m s l e u w + d ω^2 ∂P at htot
  rw [integral_add (integrable_const _) hd.hasGaussianLaw.memLp_two.integrable_sq] at htot
  -- d 本身为均值零的高斯。它的二阶矩由方差 v 给出。
  have hmoment : (∫ ω, d ω^2 ∂P) = v := by
    have hmap := hd.integral_comp (f := fun x : ℝ => x^2) (by fun_prop)
    change (∫ ω, d ω^2 ∂P) = (∫ x : ℝ, x^2 ∂gaussianReal 0 v.toNNReal) at hmap
    rw [hmap]
    simpa [Real.coe_toNNReal _ hv] using gaussian_shifted_second_moment v.toNNReal 0
  rw [hmoment] at htot
  rw [htot]
  simp [v]

/-- [M6] 噪声参数形式的总体 MSE 节省量，与噪声误判 n-nHat 的平方成比例。 -/
theorem centerCorrection_mse_saving_formula (m : ℝ) (s l e u uHat : ℝ≥0) (w : ℝ)
    (hD : 0 < ownVariance s l e) (hN : 0 < residualTaskVariance s l e + totalNoise l u w)
    (hH : 0 < residualTaskVariance s l e + totalNoise l uHat w) :
    let n := totalNoise l u w
    let nHat := totalNoise l uHat w
    let σ := residualTaskVariance s l e
    disclosedLawRisk m s l e u w nHat w - modelVariance m s l e u w =
      (Bias.benchmarkGain s l e w)^2 * (n-nHat)^2 / ((σ+n)*(σ+nHat)^2) := by
  -- 将真实模型积分替换为此前已证的风险多项式，代入权重差的分式。
  dsimp only
  rw [disclosedLawRisk_eq, modelVariance_eq m s l e u w hD.ne' hN.ne']
  exact PrecisionGap.accuracy_cost hD.ne' hN.ne' hH.ne' w

/-- [M7] 严格低估独立参照噪声时，纠正中心严格降低总体 MSE。 -/
theorem centerCorrection_mse_strict (m : ℝ) (s l e u uHat : ℝ≥0) (w : ℝ)
    (hs : 0 < s) (hl : 0 < l) (hw : 0 ≤ w) (hu : uHat < u) :
    modelVariance m s l e u w < disclosedLawRisk m s l e u w (totalNoise l uHat w) w := by
  have hD : 0 < ownVariance s l e := by unfold ownVariance; positivity
  have hσ : 0 < residualTaskVariance s l e := by unfold residualTaskVariance; positivity
  have hN : 0 < residualTaskVariance s l e + totalNoise l u w := by unfold totalNoise; positivity
  rw [← sub_pos, centerCorrection_mse_saving m s l e u uHat w hD hN]
  exact centerGapVariance_pos s l e u uHat w hs hl hw hu

end Overprecision.PeerBenchmark
