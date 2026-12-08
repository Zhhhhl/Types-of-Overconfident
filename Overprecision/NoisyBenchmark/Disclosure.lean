import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 过度信任带噪任务基准，何时会适得其反？

`s,l,e,n` 分别为共同任务、个人表现、自身观测噪声、基准观测噪声的方差。
决策者报告 `k(Y−m)−b(Q−m)`，使用真实相对表现作为平方损失的结算对象。
`k` 是自己信号的权重，`b` 是从自己信号中扣掉公开基准的权重。
原始方案只能用 `Y`，可以优化自己的权重。披露后两个权重都可以重新优化。
比较时只有新信号的方差可能误报，其他方差正确。
-/

noncomputable section

namespace Overprecision.NoisyBenchmark.Disclosure

/-- 自身信号的真实方差 D = S + L + E。 -/
def ownVariance (s l e : ℝ) : ℝ := s + l + e

/-- 利用自身信号做线性预测后，共同任务中尚未被该信号解释的方差。 -/
def residualTaskVariance (s l e : ℝ) : ℝ := s * (l + e) / ownVariance s l e

/-- 将基准在自身信号上的线性投影移除后，剩余基准与目标分差的协方差为 −γ。
此处 `residualGain` 存正号的 γ，预测公式因而扣掉基准。 -/
def residualGain (s l e : ℝ) : ℝ := s * l / ownVariance s l e

/-- 报告 k(Y−m)−b(Q−m) 的平方风险多项式。
公共成分的误差权重是 k−b，独立基准噪声的误差权重是 −b。 -/
def risk (s l e n k b : ℝ) : ℝ :=
  2*l - 2*l*k + (l+e)*k^2 + s*(k-b)^2 + n*b^2

/-- 只观察自己信号时的最优权重。 -/
def rawSlope (s l e : ℝ) : ℝ := l / ownVariance s l e

/-- 给定基准扣除权重 b，重新优化后的自身信号权重。 -/
def ownSlope (s l e b : ℝ) : ℝ := (l + s*b) / ownVariance s l e

/-- 若认为基准噪声方差为 nReport，最优基准权重为 γ/(σ+nReport)。 -/
def reportLoading (s l e nReport : ℝ) : ℝ :=
  residualGain s l e / (residualTaskVariance s l e + nReport)

/-- 先给定 b，对 k 配方。最后两项是重新选择 k 后，扣除基准的净风险变化。
令 b=0 可同时读出无基准的最优方案和等号条件。 -/
theorem risk_decomposition {s l e : ℝ} (hD : ownVariance s l e ≠ 0) (n k b : ℝ) :
    risk s l e n k b =
      risk s l e n (rawSlope s l e) 0 +
        ownVariance s l e * (k - ownSlope s l e b)^2 +
        (residualTaskVariance s l e + n)*b^2 - 2*residualGain s l e*b := by
  -- 将 k 的系数收集为 D·k²−2(L+S·b)·k；清分母核对展开式。
  unfold risk rawSlope ownSlope residualTaskVariance residualGain
  field_simp [hD]
  unfold ownVariance
  ring

/-- 原始方案只选 k。基准权重为零时，唯一剩下的风险差是 D·(k−k₀)²。 -/
theorem rawSlope_minimizes {s l e : ℝ} (hD : 0 < ownVariance s l e) (n k : ℝ) :
    risk s l e n (rawSlope s l e) 0 ≤ risk s l e n k 0 := by
  rw [risk_decomposition hD.ne' n k 0]
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero, sub_zero]
  exact le_add_of_nonneg_right (mul_nonneg hD.le (sq_nonneg _))

/-- 分母乘回去，报告基准扣除权重消掉一阶项。 -/
theorem reportLoading_mul {s l e nReport : ℝ}
    (hN : residualTaskVariance s l e + nReport ≠ 0) :
    (residualTaskVariance s l e + nReport) * reportLoading s l e nReport =
      residualGain s l e := by
  rw [reportLoading]
  field_simp [hN]

/-- 第二次配方。按所相信的方差 n 评价时，偏离两个最优权重分别产生两个平方损失。 -/
theorem reported_optimizer_slack {s l e n : ℝ} (hD : ownVariance s l e ≠ 0)
    (hN : residualTaskVariance s l e + n ≠ 0) (k b : ℝ) :
    risk s l e n k b =
      risk s l e n (ownSlope s l e (reportLoading s l e n)) (reportLoading s l e n) +
        ownVariance s l e * (k - ownSlope s l e b)^2 +
        (residualTaskVariance s l e + n) * (b - reportLoading s l e n)^2 := by
  -- 展开两个风险。用 γ=(σ+n)·b* 匹配第二个二次式的线性项。
  rw [risk_decomposition hD n k b,
    risk_decomposition hD n (ownSlope s l e (reportLoading s l e n)) (reportLoading s l e n)]
  simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
  rw [← reportLoading_mul hN]
  ring

/-- 两个二次系数为正时，报告模型下的选择在所有实数 (k,b) 中达到全局最小值。 -/
theorem reported_optimizer {s l e n : ℝ} (hD : 0 < ownVariance s l e)
    (hN : 0 < residualTaskVariance s l e + n) (k b : ℝ) :
    risk s l e n (ownSlope s l e (reportLoading s l e n)) (reportLoading s l e n) ≤
      risk s l e n k b := by
  rw [reported_optimizer_slack hD.ne' hN.ne' k b]
  exact le_add_of_nonneg_right (mul_nonneg hD.le (sq_nonneg _)) |>.trans
    (le_add_of_nonneg_right (mul_nonneg hN.le (sq_nonneg _)))

/-- 真实风险与无基准最优方案的精确差。
在真实评估中，把被低估的基准噪声方差重新放回。 -/
theorem true_risk_gap_eq {s l e nReport : ℝ} (hD : ownVariance s l e ≠ 0)
    (hN : residualTaskVariance s l e + nReport ≠ 0) (nTrue : ℝ) :
    risk s l e nTrue (ownSlope s l e (reportLoading s l e nReport))
        (reportLoading s l e nReport) - risk s l e nTrue (rawSlope s l e) 0 =
      (reportLoading s l e nReport)^2 * (nTrue - 2*nReport - residualTaskVariance s l e) := by
  -- 第一步：报告下已最优调整自身权重，所以第一个平方差为零。
  rw [risk_decomposition hD nTrue (ownSlope s l e (reportLoading s l e nReport))
    (reportLoading s l e nReport)]
  simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
  -- 第二步：代回 γ=(σ+nReport)·b。真实 nTrue 只在罚项里出现。
  rw [← reportLoading_mul hN]
  ring

/-- 当 S,L 为正、其他方差非负时，误信基准使真实 MSE 超过原方案的充要条件。 -/
theorem true_risk_harm_iff {s l e nReport : ℝ} (hs : 0 < s) (hl : 0 < l)
    (he : 0 ≤ e) (hnReport : 0 ≤ nReport) (nTrue : ℝ) :
    risk s l e nTrue (rawSlope s l e) 0 <
        risk s l e nTrue (ownSlope s l e (reportLoading s l e nReport))
          (reportLoading s l e nReport) ↔
      2*nReport + residualTaskVariance s l e < nTrue := by
  have hD : 0 < ownVariance s l e := by unfold ownVariance; positivity
  have hS : 0 < residualTaskVariance s l e := by unfold residualTaskVariance; positivity
  have hN : 0 < residualTaskVariance s l e + nReport := add_pos_of_pos_of_nonneg hS hnReport
  have hb : 0 < reportLoading s l e nReport := by unfold reportLoading residualGain; positivity
  -- 正的 b² 只改变差值的大小，风险差的正负完全由括号决定。
  rw [← sub_pos,
    true_risk_gap_eq hD.ne' hN.ne', mul_pos_iff_of_pos_left (sq_pos_of_pos hb)]
  constructor <;> intro h <;> linarith

/-- 任务载荷 x=k−b 满足 (σ+nReport)·x=k₀·nReport。
这条等式还涵盖 nReport=0，此时报告完全消除按任务的平均偏差。 -/
theorem reported_task_loading_eq {s l e nReport : ℝ}
    (hD : ownVariance s l e ≠ 0) (hN : residualTaskVariance s l e + nReport ≠ 0) :
    ownSlope s l e (reportLoading s l e nReport) - reportLoading s l e nReport =
      rawSlope s l e * nReport / (residualTaskVariance s l e + nReport) := by
  -- 同一分母下消掉对共同任务的重复估计，保留与主观噪声成比例的部分。
  unfold ownSlope rawSlope reportLoading residualGain
  field_simp [hD, hN]
  unfold residualTaskVariance
  field_simp [hD]
  unfold ownVariance
  ring

/-- 按任务平均后的误差平方为 S(k−b)²。该指标以真实任务方差 S 计量。 -/
def taskBias (s k b : ℝ) : ℝ := s * (k-b)^2

/-- 只要基准的主观噪声方差有限且非负，按任务平均的平方偏差就严格下降。 -/
theorem reported_task_bias_strictly_lower {s l e nReport : ℝ} (hs : 0 < s) (hl : 0 < l)
    (he : 0 ≤ e) (hnReport : 0 ≤ nReport) :
    taskBias s (ownSlope s l e (reportLoading s l e nReport)) (reportLoading s l e nReport) <
      taskBias s (rawSlope s l e) 0 := by
  have hD : 0 < ownVariance s l e := by unfold ownVariance; positivity
  have hS : 0 < residualTaskVariance s l e := by unfold residualTaskVariance; positivity
  have hN : 0 < residualTaskVariance s l e + nReport := add_pos_of_pos_of_nonneg hS hnReport
  have hk : 0 < rawSlope s l e := by unfold rawSlope; positivity
  unfold taskBias
  rw [reported_task_loading_eq hD.ne' hN.ne', sub_zero]
  -- 1. 披露后的任务载荷在 [0,k₀) 内，其分母比主观噪声严格多出 σ>0。
  have hx0 : 0 ≤ rawSlope s l e * nReport / (residualTaskVariance s l e + nReport) :=
    div_nonneg (mul_nonneg hk.le hnReport) hN.le
  have hxk : rawSlope s l e * nReport / (residualTaskVariance s l e + nReport) <
      rawSlope s l e := by
    apply (div_lt_iff₀ hN).mpr
    exact mul_lt_mul_of_pos_left (lt_add_of_pos_left nReport hS) hk
  -- 2. 对两个非负载荷平方，再乘真实的正任务方差。
  exact mul_lt_mul_of_pos_left ((sq_lt_sq₀ hx0 hk.le).2 hxk) hs

/-- 课堂例子。基准真实噪声为 4、报告为 1，表面上任务偏差改善，总体损失反而增加。
同一个真实基准若按准确噪声使用，确实可以降低总体损失。 -/
theorem classroom_tradeoff :
    risk 2 2 4 4 (rawSlope 2 2 4) 0 = 7/2 ∧
    risk 2 2 4 4 (ownSlope 2 2 4 (reportLoading 2 2 4 1)) (reportLoading 2 2 4 1) = 88/25 ∧
    risk 2 2 4 1 (ownSlope 2 2 4 (reportLoading 2 2 4 1)) (reportLoading 2 2 4 1) = 17/5 ∧
    risk 2 2 4 4 (ownSlope 2 2 4 (reportLoading 2 2 4 4)) (reportLoading 2 2 4 4) = 38/11 ∧
    taskBias 2 (rawSlope 2 2 4) 0 = 1/8 ∧
    taskBias 2 (ownSlope 2 2 4 (reportLoading 2 2 4 1)) (reportLoading 2 2 4 1) = 1/50 := by
  -- 代数参数准确取有理值，交给 norm_num 核对，无数值近似。
  norm_num [risk, taskBias, rawSlope, ownSlope, reportLoading, residualGain,
    residualTaskVariance, ownVariance]

end Overprecision.NoisyBenchmark.Disclosure
