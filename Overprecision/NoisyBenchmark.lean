import Overprecision.NoisyBenchmark.Probability
import Overprecision.NoisyBenchmark.Disclosure
import Overprecision.NoisyBenchmark.Calibration
import Overprecision.NoisyBenchmark.Coverage

/-!
# 同一高斯模型下的带噪基准披露

这个入口把真实概率积分、平方风险优化和误报方差接起来。决策者按主观方差
选择权重，两个方案则统一放回真实测度评价。可导入本文件直接使用最后的政策比较。
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Overprecision.NoisyBenchmark

/-- 将真实概率积分改写成披露决策使用的风险多项式。 -/
theorem placementRisk_eq_disclosure (m : ℝ) (s l e n : ℝ≥0) (k b : ℝ) :
    placementRisk m s l e n k b = Disclosure.risk s l e n k b := by
  rw [placementRisk_eq]
  unfold Disclosure.risk
  ring

/-- 从任务条件期望得到的平方偏差恰为 s(k−b)²。 -/
theorem taskBias_eq_disclosure (m : ℝ) (s l e n : ℝ≥0) (k b : ℝ) :
    taskBias m s l e n k b = Disclosure.taskBias s k b :=
  taskBias_eq m s l e n k b

/-- 两种配方使用的是同一个风险。展开 (k−1)² 后，两种多项式完全一致。 -/
theorem disclosure_risk_eq_calibration (s l e n k b : ℝ) :
    Disclosure.risk s l e n k b = Calibration.riskWithLoadings s l e n k b := by
  unfold Disclosure.risk Calibration.riskWithLoadings
  ring

/-- 两个优化顺序给出的权重相同。用第一种的最小性和第二种的等号唯一性，避免重复通分。 -/
theorem optimal_loadings_agree {s l e n : ℝ} (hs : 0 < s) (hl : 0 < l)
    (he : 0 ≤ e) (hn : 0 ≤ n) :
    Disclosure.ownSlope s l e (Disclosure.reportLoading s l e n) =
        Calibration.signalLoading s l e n ∧
      Disclosure.reportLoading s l e n = Calibration.benchmarkLoading s l e n := by
  have hD : 0 < Disclosure.ownVariance s l e := by unfold Disclosure.ownVariance; positivity
  have hσ : 0 < Disclosure.residualTaskVariance s l e := by
    unfold Disclosure.residualTaskVariance
    positivity
  have hsn := add_pos_of_pos_of_nonneg hs hn
  have hCal := Calibration.residualSignalVariance_pos hs hl he hn
  have hUnique := Calibration.minimum_le_risk_and_eq_iff hsn hCal
    (Disclosure.ownSlope s l e (Disclosure.reportLoading s l e n))
    (Disclosure.reportLoading s l e n)
  apply hUnique.2.mp
  apply le_antisymm _ hUnique.1
  calc
    _ = Disclosure.risk s l e n _ _ := (disclosure_risk_eq_calibration _ _ _ _ _ _).symm
    _ ≤ Disclosure.risk s l e n (Calibration.signalLoading s l e n)
          (Calibration.benchmarkLoading s l e n) :=
      Disclosure.reported_optimizer hD (add_pos_of_pos_of_nonneg hσ hn) _ _
    _ = Calibration.riskWithLoadings s l e n _ _ := disclosure_risk_eq_calibration _ _ _ _ _ _
    _ = _ := Calibration.optimal_loadings_risk_eq_minimum hsn.ne' hCal.ne'

/-- 原方案只看自己的信号。这里在真实分布下评价它的最优线性报告。 -/
def rawRisk (m : ℝ) (s l e n : ℝ≥0) : ℝ :=
  placementRisk m s l e n (Disclosure.rawSlope s l e) 0

/-- 同一真实分布下，评价按 nReport 选择权重的基准披露报告。 -/
def disclosedRisk (m : ℝ) (s l e nTrue nReport : ℝ≥0) : ℝ :=
  let b := Disclosure.reportLoading s l e nReport
  placementRisk m s l e nTrue (Disclosure.ownSlope s l e b) b

/-- 按任务状态计算误差均值、平方再积分。权重仍按 nReport 选择。 -/
def disclosedBias (m : ℝ) (s l e nTrue nReport : ℝ≥0) : ℝ :=
  let b := Disclosure.reportLoading s l e nReport
  taskBias m s l e nTrue (Disclosure.ownSlope s l e b) b

/-- 原始规则与披露规则都优化其允许使用的系数。
原始规则没有基准项。披露规则在主观噪声模型下最小化 MSE。 -/
theorem raw_and_disclosed_optimal (m : ℝ) (s l e nTrue nReport : ℝ≥0)
    (hs : 0 < s) (hl : 0 < l) (k b : ℝ) :
    rawRisk m s l e nTrue ≤ placementRisk m s l e nTrue k 0 ∧
      disclosedRisk m s l e nReport nReport ≤ placementRisk m s l e nReport k b := by
  have hD : 0 < Disclosure.ownVariance s l e := by
    unfold Disclosure.ownVariance
    positivity
  have hσ : 0 < Disclosure.residualTaskVariance s l e := by
    unfold Disclosure.residualTaskVariance
    positivity
  simp only [rawRisk, disclosedRisk, placementRisk_eq_disclosure]
  exact ⟨Disclosure.rawSlope_minimizes hD _ _,
    Disclosure.reported_optimizer hD (add_pos_of_pos_of_nonneg hσ nReport.coe_nonneg) _ _⟩

/-- 真正的平方积分之差等于 b̂²(nTrue−2·nReport−σ)。
因而阈值下方和上方可用同一等式分析。 -/
theorem disclosure_integral_gap (m : ℝ) (s l e nTrue nReport : ℝ≥0)
    (hs : 0 < s) (hl : 0 < l) :
    disclosedRisk m s l e nTrue nReport - rawRisk m s l e nTrue =
      (Disclosure.reportLoading s l e nReport)^2 *
        ((nTrue : ℝ) - 2*(nReport : ℝ) - Disclosure.residualTaskVariance s l e) := by
  have hD : 0 < Disclosure.ownVariance s l e := by unfold Disclosure.ownVariance; positivity
  have hσ : 0 < Disclosure.residualTaskVariance s l e := by
    unfold Disclosure.residualTaskVariance
    positivity
  simp only [disclosedRisk, rawRisk, placementRisk_eq_disclosure]
  exact Disclosure.true_risk_gap_eq hD.ne'
    (add_pos_of_pos_of_nonneg hσ nReport.coe_nonneg).ne' _

/-- 任务平均偏差严格降低。真实 MSE 是否反而变大由误报噪声阈值决定。
两个比较都回到同一个真实概率模型和同一个真实目标分差。 -/
theorem disclosure_tradeoff (m : ℝ) (s l e nTrue nReport : ℝ≥0)
    (hs : 0 < s) (hl : 0 < l) :
    (rawRisk m s l e nTrue < disclosedRisk m s l e nTrue nReport ↔
      2*(nReport : ℝ) + Disclosure.residualTaskVariance s l e < (nTrue : ℝ)) ∧
    disclosedBias m s l e nTrue nReport <
      taskBias m s l e nTrue (Disclosure.rawSlope s l e) 0 := by
  -- 第一步：把两个真实积分各自改写成已证明的多项式。
  simp only [rawRisk, disclosedRisk, disclosedBias, placementRisk_eq_disclosure,
    taskBias_eq_disclosure]
  -- 第二步：正权重平方给出精确阈值，按任务平均误差的比较单独成立。
  exact ⟨Disclosure.true_risk_harm_iff (by exact_mod_cast hs) (by exact_mod_cast hl)
      e.coe_nonneg nReport.coe_nonneg nTrue,
    Disclosure.reported_task_bias_strictly_lower (by exact_mod_cast hs) (by exact_mod_cast hl)
      e.coe_nonneg nReport.coe_nonneg⟩

/-- 评价同一报告规则时，主观模型漏掉的 MSE 是噪声方差缺口乘实际基准权重的平方。 -/
theorem disclosedRisk_actual_sub_reported (m : ℝ) (s l e nTrue nReport : ℝ≥0) :
    disclosedRisk m s l e nTrue nReport - disclosedRisk m s l e nReport nReport =
      ((nTrue : ℝ) - (nReport : ℝ)) * (Disclosure.reportLoading s l e nReport)^2 := by
  simp only [disclosedRisk, placementRisk_eq_disclosure, disclosure_risk_eq_calibration]
  exact Calibration.risk_noise_difference _ _ _ _ _ _ _

/-- 对基准噪声的过度精确使主观 MSE 过低，同一组权重的真实 MSE 却更高。
中间项是允许披露且知道准确噪声时所能达到的真正最小 MSE。 -/
theorem calibration_order_under_noise_underestimate (m : ℝ) (s l e nTrue nReport : ℝ≥0)
    (hs : 0 < s) (hl : 0 < l) (hn : nReport < nTrue) :
    disclosedRisk m s l e nReport nReport < disclosedRisk m s l e nTrue nTrue ∧
    disclosedRisk m s l e nTrue nTrue < disclosedRisk m s l e nTrue nReport := by
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hlR : 0 < (l : ℝ) := by exact_mod_cast hl
  have hPolicy n := optimal_loadings_agree hsR hlR e.coe_nonneg
    (NNReal.coe_nonneg n)
  have hBest n := Calibration.optimal_loadings_risk_eq_minimum
    (add_pos_of_pos_of_nonneg hsR (NNReal.coe_nonneg n)).ne'
    (Calibration.residualSignalVariance_pos hsR hlR e.coe_nonneg (NNReal.coe_nonneg n)).ne'
  simp only [disclosedRisk, placementRisk_eq_disclosure, disclosure_risk_eq_calibration]
  rw [(hPolicy nTrue).1, (hPolicy nTrue).2, (hPolicy nReport).1, (hPolicy nReport).2,
    hBest nTrue, hBest nReport]
  exact Calibration.report_and_actual_risk_order_of_noise_underestimate hsR hlR e.coe_nonneg
    nReport.coe_nonneg (by exact_mod_cast hn)

/-- 与正确使用同一个基准相比，低估噪声会使任务偏差指标进一步变小。 -/
theorem task_bias_falls_under_noise_underestimate (m : ℝ) (s l e nTrue nReport : ℝ≥0)
    (hs : 0 < s) (hl : 0 < l) (hn : nReport < nTrue) :
    disclosedBias m s l e nTrue nReport < disclosedBias m s l e nTrue nTrue := by
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hlR : 0 < (l : ℝ) := by exact_mod_cast hl
  have hPolicy n := optimal_loadings_agree hsR hlR e.coe_nonneg (NNReal.coe_nonneg n)
  simp only [disclosedBias, taskBias_eq_disclosure]
  rw [(hPolicy nTrue).1, (hPolicy nTrue).2, (hPolicy nReport).1, (hPolicy nReport).2]
  exact Calibration.optimal_task_bias_lt_of_noise_lt hsR hlR e.coe_nonneg
    nReport.coe_nonneg (by exact_mod_cast hn)

/-- 对手的独立个体成分始终进入误差。只要其方差 l 为正，总风险也为正。 -/
theorem disclosedRisk_pos (m : ℝ) (s l e nTrue nReport : ℝ≥0) (hl : 0 < l) :
    0 < disclosedRisk m s l e nTrue nReport := by
  have hlR : 0 < (l : ℝ) := by exact_mod_cast hl
  simp only [disclosedRisk, placementRisk_eq_disclosure, disclosure_risk_eq_calibration]
  unfold Calibration.riskWithLoadings
  positivity

/-- 用主观标准差构造的对称区间，在主观概率下达到名义覆盖率，
但在真实概率下严格欠覆盖。两边衡量的是同一个预测规则、同一个区间事件。 -/
theorem disclosed_interval_undercoverage (m : ℝ) (s l e nTrue nReport : ℝ≥0)
    (hs : 0 < s) (hl : 0 < l) (hn : nReport < nTrue) {z : ℝ} (hz : 0 < z) :
    let b := Disclosure.reportLoading s l e nReport
    let k := Disclosure.ownSlope s l e b
    let r := z * Real.sqrt (disclosedRisk m s l e nReport nReport)
    let hits := placementError m k b ⁻¹' Set.Icc (-r) r
    modelLaw m s l e nTrue hits < gaussianReal 0 1 (Set.Icc (-z) z) ∧
    modelLaw m s l e nReport hits = gaussianReal 0 1 (Set.Icc (-z) z) := by
  let b := Disclosure.reportLoading s l e nReport
  let k := Disclosure.ownSlope s l e b
  let vHat := disclosedRisk m s l e nReport nReport
  let r := z * Real.sqrt vHat
  -- 1. 两条概率定律之下，误差均值均为零，MSE 即方差。
  have hvHat : 0 < vHat := disclosedRisk_pos m s l e nReport nReport hl
  have hvTrue : vHat < disclosedRisk m s l e nTrue nReport := by
    have h := calibration_order_under_noise_underestimate m s l e nTrue nReport hs hl hn
    exact h.1.trans h.2
  have hvar : vHat.toNNReal < (Var[placementError m k b; modelLaw m s l e nTrue]).toNNReal := by
    rw [placementError_variance_eq_risk]
    exact (Real.toNNReal_lt_toNNReal_iff_of_nonneg hvHat.le).2 hvTrue
  change modelLaw m s l e nTrue (placementError m k b ⁻¹' Set.Icc (-r) r) <
      gaussianReal 0 1 (Set.Icc (-z) z) ∧
    modelLaw m s l e nReport (placementError m k b ⁻¹' Set.Icc (-r) r) =
      gaussianReal 0 1 (Set.Icc (-z) z)
  constructor
  · -- 2. 真实标准差更大，标准化后区间半径严格变小。
    have h := gaussian_residual_nominal_undercoverage
      (placementError_hasGaussianLaw m s l e nTrue k b)
      (placementError_mean_zero m s l e nTrue k b) hvar hz
    simpa only [Real.coe_toNNReal vHat hvHat.le, r] using h
  · -- 3. 用主观标准差标准化同一区间，半径恰回到宣称的 z。
    have hMeas := (placementError_hasGaussianLaw m s l e nReport k b).aemeasurable
    rw [← Measure.map_apply_of_aemeasurable hMeas measurableSet_Icc,
      placementError_map_gaussianReal]
    change gaussianReal 0 vHat.toNNReal (Set.Icc (-r) r) = _
    have h := gaussian_scaled_interval vHat.toNNReal (Real.toNNReal_pos.2 hvHat).ne' z
    simpa only [Real.coe_toNNReal vHat hvHat.le, r] using h

end Overprecision.NoisyBenchmark
