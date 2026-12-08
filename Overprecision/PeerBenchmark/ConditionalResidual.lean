import Overprecision.PeerBenchmark

/-!
# 同时给定自己信号与公开基准的高斯残差

这里的最优权重使用真实基准方差和真实对手权重。两条配方的一阶条件
分别把预测误差同两个观测信号的协方差压到零。五维模型的高斯结构
再把这两个正交条件升级成对整对信号的统计独立。
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace Overprecision.PeerBenchmark

open NoisyBenchmark (State modelLaw signal linearObs linearObs_mean linearObs_hasGaussianLaw
  linearObs_family_pair_gaussian linearObs_covariance_eq)
open Overprecision.NoisyBenchmark.Disclosure (ownSlope ownVariance residualTaskVariance residualGain)

/-- 预测时真正看见的信息对 (Y,Q)，与事后才知道的任务状态区分。 -/
def observations (w : ℝ) (ω : State) : ℝ × ℝ := (signal ω, benchmark w ω)

theorem observations_measurable (w : ℝ) : Measurable (observations w) := by
  change Measurable (fun ω : State => (ω 0 + ω 1 + ω 3, ω 0 + ω 4 + w * ω 2))
  fun_prop

/-- 按当前模型的两个最优权重形成的有符号误差 (f^*(Y,Q)-T)。 -/
def optimalError (m : ℝ) (s l e u : ℝ≥0) (w : ℝ) : State → ℝ :=
  let b := Bias.benchmarkLoading s l e (totalNoise l u w) w
  placementError m w (ownSlope s l e b) b

theorem optimalError_measurable (m : ℝ) (s l e u : ℝ≥0) (w : ℝ) :
    Measurable (optimalError m s l e u w) := by
  let b := Bias.benchmarkLoading s l e (totalNoise l u w) w
  let k := ownSlope s l e b
  change Measurable (fun ω : State => k * (ω 0 + ω 1 + ω 3 - m) -
    b * (ω 0 + ω 4 + w * ω 2 - m) - (ω 1 - ω 2))
  fun_prop

/-- 给定固定权重，预测误差是高斯线性组合减去一个常数。 -/
theorem placementError_hasGaussianLaw (m : ℝ) (s l e u : ℝ≥0) (w k b : ℝ) :
    HasGaussianLaw (placementError m w k b) (modelLaw m s l e u) := by
  let P := modelLaw m s l e u
  let X := linearObs (errorWeights w k b)
  have hX : HasGaussianLaw X P := linearObs_hasGaussianLaw m s l e u _
  have hLaw : HasLaw X (gaussianReal P[X] (Var[X; P]).toNNReal) P :=
    ⟨hX.aemeasurable, hX.map_eq_gaussianReal⟩
  rw [error_eq_centered]
  exact (gaussianReal_sub_const hLaw ((k - b) * m)).hasGaussianLaw

/-- 线性观测的期望恰是其共同任务权重乘任务均值。报告已扣去这项。 -/
theorem placementError_mean_zero (m : ℝ) (s l e u : ℝ≥0) (w k b : ℝ) :
    (∫ ω, placementError m w k b ω ∂modelLaw m s l e u) = 0 := by
  rw [error_eq_centered]
  calc
    _ = (∫ ω, linearObs (errorWeights w k b) ω ∂modelLaw m s l e u) -
        ∫ _ : State, (k - b) * m ∂modelLaw m s l e u :=
      integral_sub (linearObs_hasGaussianLaw m s l e u _).integrable (integrable_const _)
    _ = 0 := by rw [linearObs_mean]; simp [errorWeights]

/-- 高斯误差的期望为零，选择该报告的 MSE 就是其方差。 -/
theorem placementError_variance_eq_risk (m : ℝ) (s l e u : ℝ≥0) (w k b : ℝ) :
    Var[placementError m w k b; modelLaw m s l e u] = placementRisk m s l e u w k b := by
  rw [variance_eq_integral (placementError_hasGaussianLaw m s l e u w k b).aemeasurable,
    placementError_mean_zero]
  simp [placementRisk]

/-- 真实最优报告的误差律是零均值高斯，其方差是按真实模型评价的最小 MSE。 -/
theorem optimalError_hasLaw (m : ℝ) (s l e u : ℝ≥0) (w : ℝ) :
    HasLaw (optimalError m s l e u w)
      (gaussianReal 0 (disclosedLawRisk m s l e u w (totalNoise l u w) w).toNNReal)
      (modelLaw m s l e u) := by
  let b := Bias.benchmarkLoading s l e (totalNoise l u w) w
  let k := ownSlope s l e b
  have hX := placementError_hasGaussianLaw m s l e u w k b
  refine ⟨hX.aemeasurable, ?_⟩
  change (modelLaw m s l e u).map (placementError m w k b) =
    gaussianReal 0 (placementRisk m s l e u w k b).toNNReal
  rw [hX.map_eq_gaussianReal, placementError_mean_zero, placementError_variance_eq_risk]

/-- 两个配方给出的权重同时满足关于自己信号和基准的正规方程。 -/
private theorem optimal_normal_eqs (s l e u : ℝ≥0) (w : ℝ)
    (hD : 0 < ownVariance s l e) (hN : 0 < residualTaskVariance s l e + totalNoise l u w) :
    let n := totalNoise l u w
    let b := Bias.benchmarkLoading s l e n w
    let k := ownSlope s l e b
    ownVariance s l e * k = (l : ℝ) + (s : ℝ) * b ∧
      (s : ℝ) * k + w * l = ((s : ℝ) + n) * b := by
  let n := totalNoise l u w
  let b := Bias.benchmarkLoading s l e n w
  let k := ownSlope s l e b
  change ownVariance s l e * k = (l : ℝ) + (s : ℝ) * b ∧
    (s : ℝ) * k + w * l = ((s : ℝ) + n) * b
  constructor
  · -- 对 k 的配方中心是 (l+s·b)/D。
    simp only [k, ownSlope]
    field_simp [hD.ne']
  · -- 对 b 的配方中心给出 (σ+n)b=γ。展开 k 代回第二条正规方程。
    have hb : (residualTaskVariance s l e + n) * b = Bias.benchmarkGain s l e w :=
      Bias.benchmarkLoading_mul hN.ne'
    have hRewrite : (s : ℝ)*k + w*l - ((s : ℝ)+n)*b =
        Bias.benchmarkGain s l e w - (residualTaskVariance s l e + n)*b := by
      unfold k ownSlope Bias.benchmarkGain residualGain residualTaskVariance
      field_simp [hD.ne']
      unfold ownVariance
      ring
    rw [hb, sub_self] at hRewrite
    exact sub_eq_zero.mp hRewrite

/-- 真实最优残差与整对观测 (Y,Q) 独立。先逐项核对交叉协方差为零，再使用
联合而非仅边际高斯性。最后的中心化是可测仿射变换，保留独立性。 -/
theorem optimalError_indep_observations (m : ℝ) (s l e u : ℝ≥0) (w : ℝ)
    (hD : 0 < ownVariance s l e) (hN : 0 < residualTaskVariance s l e + totalNoise l u w) :
    IndepFun (optimalError m s l e u w) (observations w) (modelLaw m s l e u) := by
  let P := modelLaw m s l e u
  let n := totalNoise l u w
  let b := Bias.benchmarkLoading s l e n w
  let k := ownSlope s l e b
  let a : Unit → Fin 5 → ℝ := fun _ => errorWeights w k b
  let c : Fin 2 → Fin 5 → ℝ := ![![1, 1, 0, 1, 0], ![1, 0, w, 0, 1]]
  have hNormal : ownVariance s l e * k = (l : ℝ) + (s : ℝ) * b ∧
    (s : ℝ) * k + w * l = ((s : ℝ) + n) * b := optimal_normal_eqs s l e u w hD hN
  have hCov : ∀ (i : Unit) (j : Fin 2), cov[linearObs (a i), linearObs (c j); P] = 0 := by
    intro i j
    -- 自身信号的协方差是 Dk−l−sb，基准的协方差是 sk+w·l−(s+n)b。
    fin_cases j
    · rw [linearObs_covariance_eq]
      simp [a, c, errorWeights]
      have h := hNormal.1
      unfold ownVariance at h
      linear_combination h
    · rw [linearObs_covariance_eq]
      simp [a, c, errorWeights]
      have h := hNormal.2
      unfold n totalNoise at h
      linear_combination h
  have hBlocks := (linearObs_family_pair_gaussian m s l e u a c).indepFun_of_covariance_eval hCov
  -- 标量残差是左侧唯一坐标中心化。右侧有限向量改写成通常的有序数对。
  have h := hBlocks.comp (φ := fun x : Unit → ℝ => x () - (k - b) * m)
    (ψ := fun x : Fin 2 → ℝ => (x 0, x 1)) (by fun_prop) (by fun_prop)
  have hError : (fun x : Unit → ℝ => x () - (k - b)*m) ∘
      (fun ω i => linearObs (a i) ω) = placementError m w k b := by
    exact (error_eq_centered m w k b).symm
  have hObs : (fun x : Fin 2 → ℝ => (x 0, x 1)) ∘
      (fun ω j => linearObs (c j) ω) = observations w := by
    unfold observations
    rw [signal_eq_linearObs, benchmark_eq_linearObs]
    simp [c, Function.comp_def]
  rw [hError, hObs] at h
  exact h

end Overprecision.PeerBenchmark
