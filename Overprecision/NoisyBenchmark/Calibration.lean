import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 带噪任务基准与预测不确定性

令 s、l、e、n 分别表示共同任务、每人独有表现、自身成绩信号噪声、
公开任务基准噪声的方差。中心化的自身信号为 Y−m，中心化的任务基准
为 Q−m，真实相对表现为自己的个人因素减去同伴的个人因素。
线性预测使用 k(Y−m)−b(Q−m)，其中 k 是自身信号权重，b 是扣除
任务基准的权重。这个文件比较同一规则在真实与误报噪声下的二次风险。
-/

noncomputable section

namespace Overprecision.NoisyBenchmark.Calibration

/-- [NC1] 将预测误差按独立来源分解。任务项的权重是 k−b，两个个人因素
的权重是 k−1 与 1，自身噪声权重是 k，基准的噪声权重是 −b。
平方后各交叉项的期望为零，所以五个方差项直接相加。 -/
def riskWithLoadings (s l e n k b : ℝ) : ℝ :=
  (k - b)^2 * s + (k - 1)^2 * l + l + k^2 * e + b^2 * n

/-- [NC2] 对自身信号扣除基准之后，共同任务和基准噪声合计留下的最小方差。 -/
def residualTaskVariance (s n : ℝ) : ℝ := s * n / (s + n)

/-- [NC3] 剩余任务噪声加上个人表现和自身信号噪声，得到残差信号方差 D。 -/
def residualSignalVariance (s l e n : ℝ) : ℝ := l + e + residualTaskVariance s n

/-- [NC4] 基准的任务含量相对于基准的总方差，决定最佳扣除比例。 -/
def benchmarkShare (s n : ℝ) : ℝ := s / (s + n)

/-- [NC5] 自身信号的最优权重。分子是残差信号与真实分差的协方差 l。 -/
def signalLoading (s l e n : ℝ) : ℝ := l / residualSignalVariance s l e n

/-- [NC6] 基准的最优扣除权重 b。它等于自身信号权重乘最佳扣除比例。 -/
def benchmarkLoading (s l e n : ℝ) : ℝ := signalLoading s l e n * benchmarkShare s n

/-- [NC7] 纯线性风险最小值。2l 是预测前的分差方差，l²/D 是信号带来的方差减少。 -/
def minimumRisk (s l e n : ℝ) : ℝ := 2 * l - l^2 / residualSignalVariance s l e n

/-- [NC8] 先对 b 配方。固定 k 时，偏离 k·s/(s+n) 的损失是一个平方项。 -/
theorem risk_eq_residual_add_benchmark_slack {s l e n : ℝ}
    (hsn : s + n ≠ 0) (k b : ℝ) :
    riskWithLoadings s l e n k b =
      2 * l - 2 * k * l + residualSignalVariance s l e n * k^2 +
        (s + n) * (b - k * benchmarkShare s n)^2 := by
  -- 清分母后展开。与 b 有关的原始项是 (k−b)²s+b²n。
  unfold riskWithLoadings residualSignalVariance residualTaskVariance benchmarkShare
  field_simp [hsn]
  ring

/-- [NC9] 再对 k 配方。真实最优风险与任意选择的差精确分成两项平方。 -/
theorem risk_eq_minimum_add_slack {s l e n : ℝ}
    (hsn : s + n ≠ 0) (hD : residualSignalVariance s l e n ≠ 0) (k b : ℝ) :
    riskWithLoadings s l e n k b =
      minimumRisk s l e n + residualSignalVariance s l e n * (k - signalLoading s l e n)^2 +
        (s + n) * (b - k * benchmarkShare s n)^2 := by
  rw [risk_eq_residual_add_benchmark_slack hsn]
  -- 只改写前半部分。平方展开恰好补回后面减去的 l²/D。
  unfold minimumRisk signalLoading
  field_simp [hD]
  ring

/-- [NC10] 代入两个最优权重时，两项平方偏差同时为零。 -/
theorem optimal_loadings_risk_eq_minimum {s l e n : ℝ}
    (hsn : s + n ≠ 0) (hD : residualSignalVariance s l e n ≠ 0) :
    riskWithLoadings s l e n (signalLoading s l e n) (benchmarkLoading s l e n) =
      minimumRisk s l e n := by
  rw [risk_eq_minimum_add_slack hsn hD]
  simp [benchmarkLoading]

/-- [NC11] 两个平方项均非负。正方差下，最优风险的等号要求两个偏差都为零。 -/
theorem minimum_le_risk_and_eq_iff {s l e n : ℝ}
    (hsn : 0 < s + n) (hD : 0 < residualSignalVariance s l e n) (k b : ℝ) :
    minimumRisk s l e n ≤ riskWithLoadings s l e n k b ∧
      (riskWithLoadings s l e n k b = minimumRisk s l e n ↔
        k = signalLoading s l e n ∧ b = benchmarkLoading s l e n) := by
  rw [risk_eq_minimum_add_slack hsn.ne' hD.ne']
  have hk := mul_nonneg hD.le (sq_nonneg (k - signalLoading s l e n))
  have hb := mul_nonneg hsn.le (sq_nonneg (b - k * benchmarkShare s n))
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h
    have hk0 : residualSignalVariance s l e n * (k - signalLoading s l e n)^2 = 0 :=
      by linarith
    have hb0 : (s + n) * (b - k * benchmarkShare s n)^2 = 0 := by linarith
    have hkEq := (mul_eq_zero.mp hk0).resolve_left hD.ne'
    have hbEq := (mul_eq_zero.mp hb0).resolve_left hsn.ne'
    have hk' : k = signalLoading s l e n := by nlinarith
    have hb' : b = k * benchmarkShare s n := by nlinarith
    exact ⟨hk', hb'.trans (by rw [hk']; rfl)⟩
  · rintro ⟨rfl, rfl⟩
    simp [benchmarkLoading]

/-- [NC12] 评价同一条预测规则时，误报与真实计算之间，只有基准噪声项不同。
所以实际 MSE 与模型内报告的 MSE 之差，等于低估的噪声乘基准权重的平方。 -/
theorem risk_noise_difference (s l e actual reported k b : ℝ) :
    riskWithLoadings s l e actual k b - riskWithLoadings s l e reported k b =
      (actual - reported) * b^2 := by
  unfold riskWithLoadings
  ring

/-- 方差非负且个人表现有变动时，残差信号的方差严格为正。 -/
theorem residualSignalVariance_pos {s l e n : ℝ}
    (hs : 0 < s) (hl : 0 < l) (he : 0 ≤ e) (hn : 0 ≤ n) :
    0 < residualSignalVariance s l e n := by
  have hsn := add_pos_of_pos_of_nonneg hs hn
  unfold residualSignalVariance residualTaskVariance
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hl he)
    (div_nonneg (mul_nonneg hs.le hn) hsn.le)

/-- [NC13] 基准越嘈杂，扣除基准还会留下越多任务噪声。交叉相乘后，
两个分数的排序由 s²(n₂−n₁)>0 决定。 -/
theorem residualSignalVariance_lt_of_noise_lt {s l e n₁ n₂ : ℝ}
    (hs : 0 < s) (hn₁ : 0 ≤ n₁) (hn : n₁ < n₂) :
    residualSignalVariance s l e n₁ < residualSignalVariance s l e n₂ := by
  unfold residualSignalVariance residualTaskVariance
  apply add_lt_add_right
  apply (div_lt_div_iff₀ (add_pos_of_pos_of_nonneg hs hn₁)
    (add_pos_of_pos_of_nonneg hs (le_trans hn₁ hn.le))).2
  nlinarith only [mul_pos (sq_pos_of_pos hs) (sub_pos.mpr hn)]

/-- [NC13a] 对基准噪声估得越小，越重视自己的残差信号，也扣除越多基准。
扣除权重等于两个正因素的乘积。残差信号方差更小，令 k 更大。
基准总方差更小，令 s/(s+n) 更大。 -/
theorem benchmarkLoading_gt_of_noise_lt {s l e n₁ n₂ : ℝ}
    (hs : 0 < s) (hl : 0 < l) (he : 0 ≤ e) (hn₁ : 0 ≤ n₁) (hn : n₁ < n₂) :
    benchmarkLoading s l e n₂ < benchmarkLoading s l e n₁ := by
  have hn₂ := hn₁.trans hn.le
  have hsn₁ := add_pos_of_pos_of_nonneg hs hn₁
  have hD₁ := residualSignalVariance_pos hs hl he hn₁
  have hShare₂ : 0 < benchmarkShare s n₂ :=
    div_pos hs (add_pos_of_pos_of_nonneg hs hn₂)
  have hShare : benchmarkShare s n₂ < benchmarkShare s n₁ :=
    div_lt_div_of_pos_left hs hsn₁ (add_lt_add_right hn s)
  have hD := residualSignalVariance_lt_of_noise_lt (l := l) (e := e) hs hn₁ hn
  have hK : signalLoading s l e n₂ < signalLoading s l e n₁ :=
    div_lt_div_of_pos_left hl hD₁ hD
  have hK₁ : 0 < signalLoading s l e n₁ := div_pos hl hD₁
  unfold benchmarkLoading
  exact (mul_lt_mul_of_pos_right hK hShare₂).trans
    (mul_lt_mul_of_pos_left hShare hK₁)

/-- [NC14] 低估基准噪声时，模型给出的最小残差风险低于正确模型的最小风险。
由 NC13，低报的 D 更小，l²/D 因而更大。从固定的 2l 扣除它后，不等号反向。 -/
theorem minimumRisk_lt_of_noise_lt {s l e n₁ n₂ : ℝ}
    (hs : 0 < s) (hl : 0 < l) (he : 0 ≤ e) (hn₁ : 0 ≤ n₁) (hn : n₁ < n₂) :
    minimumRisk s l e n₁ < minimumRisk s l e n₂ := by
  have hD := residualSignalVariance_lt_of_noise_lt (l := l) (e := e) hs hn₁ hn
  have hD₁ := residualSignalVariance_pos hs hl he hn₁
  unfold minimumRisk
  exact sub_lt_sub_left (div_lt_div_of_pos_left (sq_pos_of_pos hl) hD₁ hD) _

/-- [NC15] 按误报噪声重新优化两个权重后，主观预测风险仍恰好低报
(真实噪声−误报噪声)·b̂²。误报下的最小风险是同一组权重的模型内风险。 -/
theorem optimized_report_gap {s l e actual reported : ℝ}
    (hsn : s + reported ≠ 0) (hD : residualSignalVariance s l e reported ≠ 0) :
    riskWithLoadings s l e actual (signalLoading s l e reported)
        (benchmarkLoading s l e reported) - minimumRisk s l e reported =
      (actual - reported) * (benchmarkLoading s l e reported)^2 := by
  rw [← optimal_loadings_risk_eq_minimum hsn hD]
  exact risk_noise_difference s l e actual reported _ _

/-- [NC16] 低报噪声既制造了表面上的确定性，也降低了客观预测质量。
由 NC13 与 l>0，误报预测使用更大的 k。NC9 的 k 偏差平方严格为正，
所以用真实噪声重新评价时，误报规则的实际 MSE 超过正确规则。 -/
theorem report_and_actual_risk_order_of_noise_underestimate {s l e actual reported : ℝ}
    (hs : 0 < s) (hl : 0 < l) (he : 0 ≤ e)
    (hReported : 0 ≤ reported) (hNoise : reported < actual) :
    minimumRisk s l e reported < minimumRisk s l e actual ∧
      minimumRisk s l e actual <
        riskWithLoadings s l e actual (signalLoading s l e reported)
          (benchmarkLoading s l e reported) := by
  refine ⟨minimumRisk_lt_of_noise_lt hs hl he hReported hNoise, ?_⟩
  have hActual : 0 ≤ actual := hReported.trans hNoise.le
  have hDRep := residualSignalVariance_pos hs hl he hReported
  have hDAct := residualSignalVariance_pos hs hl he hActual
  have hsn := add_pos_of_pos_of_nonneg hs hActual
  have hOrder := residualSignalVariance_lt_of_noise_lt (l := l) (e := e) hs hReported hNoise
  have hK : signalLoading s l e actual < signalLoading s l e reported :=
    div_lt_div_of_pos_left hl hDRep hOrder
  rw [risk_eq_minimum_add_slack hsn.ne' hDAct.ne']
  have hk := mul_pos hDAct (sq_pos_of_pos (sub_pos.mpr hK))
  have hb := mul_nonneg hsn.le
    (sq_nonneg (benchmarkLoading s l e reported -
      signalLoading s l e reported * benchmarkShare s actual))
  linarith

/-- [NC17] 任务条件均值沿 S−m 的系数为 k−b，因而任务平均误差的平方期望
为 s(k−b)²。只度量随任务状态改变的平均误差，用于和总体 MSE 区分。 -/
def taskBiasWithLoadings (s k b : ℝ) : ℝ := s * (k - b)^2

/-- [NC18] 模型最优任务系数。将 k(1−s/(s+n)) 中的分母通分，
得到 l·n/[s(l+e)+(s+l+e)n]。 -/
theorem optimal_task_exposure_eq {s l e n : ℝ}
    (hsn : s + n ≠ 0) (hD : residualSignalVariance s l e n ≠ 0) :
    signalLoading s l e n - benchmarkLoading s l e n =
      l * n / (s * (l + e) + (s + l + e) * n) := by
  have hden :
      s * (l + e) + (s + l + e) * n = (s + n) * residualSignalVariance s l e n := by
    unfold residualSignalVariance residualTaskVariance
    field_simp [hsn]
    ring
  rw [hden]
  unfold benchmarkLoading signalLoading benchmarkShare
  field_simp [hsn, hD]
  ring

/-- [NC19] 误报的基准噪声更小时，最优规则的任务系数也更小。
交叉相乘后，严格差为 l·s(l+e)·(n₂−n₁)，两个任务系数都非负。 -/
theorem optimal_task_bias_lt_of_noise_lt {s l e n₁ n₂ : ℝ}
    (hs : 0 < s) (hl : 0 < l) (he : 0 ≤ e) (hn₁ : 0 ≤ n₁) (hn : n₁ < n₂) :
    taskBiasWithLoadings s (signalLoading s l e n₁) (benchmarkLoading s l e n₁) <
      taskBiasWithLoadings s (signalLoading s l e n₂) (benchmarkLoading s l e n₂) := by
  have hn₂ := hn₁.trans hn.le
  have hsn₁ := add_pos_of_pos_of_nonneg hs hn₁
  have hsn₂ := add_pos_of_pos_of_nonneg hs hn₂
  have hD₁ := residualSignalVariance_pos hs hl he hn₁
  have hD₂ := residualSignalVariance_pos hs hl he hn₂
  have hA := add_pos_of_pos_of_nonneg hl he
  have hBase := mul_pos hs hA
  have hSlope := add_pos_of_pos_of_nonneg (add_pos hs hl) he
  have hden₁ := add_pos_of_pos_of_nonneg hBase (mul_nonneg hSlope.le hn₁)
  have hden₂ := add_pos_of_pos_of_nonneg hBase (mul_nonneg hSlope.le hn₂)
  unfold taskBiasWithLoadings
  rw [optimal_task_exposure_eq hsn₁.ne' hD₁.ne', optimal_task_exposure_eq hsn₂.ne' hD₂.ne']
  apply mul_lt_mul_of_pos_left _ hs
  apply (sq_lt_sq₀ (div_nonneg (mul_nonneg hl.le hn₁) hden₁.le)
    (div_nonneg (mul_nonneg hl.le hn₂) hden₂.le)).2
  apply (div_lt_div_iff₀ hden₁ hden₂).2
  nlinarith only [mul_pos (mul_pos hl hBase) (sub_pos.mpr hn)]

end Overprecision.NoisyBenchmark.Calibration
