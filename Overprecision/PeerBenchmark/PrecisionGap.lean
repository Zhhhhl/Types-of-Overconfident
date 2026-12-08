import Overprecision.PeerBenchmark.Risk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# 噪声低估怎样分别改变预测准确性和区间宽度

样本构成 w 已知，真实与主观参照总噪声方差分别为 n 和 nHat。
把最优二次风险写作 V(n)。认为噪声更小的人会报告更小的 V(nHat)，
但其点预测只承担一个由权重偏离产生的平方损失。本文件量化二者的区别。
-/

noncomputable section

namespace Overprecision.PeerBenchmark.PrecisionGap

open Overprecision.NoisyBenchmark.Disclosure (ownVariance ownSlope residualTaskVariance residualGain)
open Overprecision.PeerBenchmark.Bias (benchmarkGain benchmarkLoading)

/-- `V(n)=R₀*−γ²/(σ+n)`。在报告模型中，这是正确优化后剩下的平方风险。 -/
def efficientVariance (s l e n w : ℝ) : ℝ :=
  Risk.rawRisk s l e - (benchmarkGain s l e w)^2 / (residualTaskVariance s l e + n)

/-- [G1] 把准确选择的基准权重代回旧风险差。平方权重乘 (σ+n) 简化成 γ²/(σ+n)。 -/
theorem optimalRisk_eq {s l e n : ℝ} (hD : ownVariance s l e ≠ 0)
    (hN : residualTaskVariance s l e + n ≠ 0) (w : ℝ) :
    Risk.disclosedRisk s l e n w n w = efficientVariance s l e n w := by
  have hgap := Risk.known_covariance_gap hD hN n w
  calc
    _ = Risk.rawRisk s l e -
        (benchmarkLoading s l e n w)^2 * (residualTaskVariance s l e + n) := by
      linarith only [hgap]
    _ = _ := by
      unfold efficientVariance benchmarkLoading
      field_simp [hN]

/-- [G2] 主观方差低估量。保留两条模型中的最优预测，各自的风险差通分后
等于噪声误差的一次项乘同一正系数。 -/
theorem variance_gap {s l e n nHat : ℝ}
    (hN : residualTaskVariance s l e + n ≠ 0)
    (hH : residualTaskVariance s l e + nHat ≠ 0) (w : ℝ) :
    efficientVariance s l e n w - efficientVariance s l e nHat w =
      (benchmarkGain s l e w)^2 * (n - nHat) /
        ((residualTaskVariance s l e + n) * (residualTaskVariance s l e + nHat)) := by
  unfold efficientVariance
  field_simp [hN, hH]
  ring

/-- 总噪声低报时，只要公开信号提供了额外线性信息，报告方差严格偏小。 -/
theorem efficientVariance_strict_miscalibration {s l e n nHat w : ℝ}
    (hN : 0 < residualTaskVariance s l e + n)
    (hH : 0 < residualTaskVariance s l e + nHat)
    (hγ : benchmarkGain s l e w ≠ 0) (h : nHat < n) :
    efficientVariance s l e nHat w < efficientVariance s l e n w := by
  rw [← sub_pos, variance_gap hN.ne' hH.ne']
  exact div_pos (mul_pos (sq_pos_of_ne_zero hγ) (sub_pos.mpr h)) (mul_pos hN hH)

/-- [G3] 真权重和报告权重之差。对两个分式通分，分子留下噪声差乘 γ。 -/
theorem loading_gap {s l e n nHat : ℝ}
    (hN : residualTaskVariance s l e + n ≠ 0)
    (hH : residualTaskVariance s l e + nHat ≠ 0) (w : ℝ) :
    benchmarkLoading s l e nHat w - benchmarkLoading s l e n w =
      benchmarkGain s l e w * (n - nHat) /
        ((residualTaskVariance s l e + n) * (residualTaskVariance s l e + nHat)) := by
  unfold benchmarkLoading
  field_simp [hN, hH]
  ring

/-- [G4] 点预测的真实 MSE 代价。固定报告选择的基准权重后，自身权重依然最佳，
因为 `ownSlope` 的公式不依赖 n。只剩第二个配方项，即基准系数偏离的平方。 -/
theorem accuracy_cost {s l e n nHat : ℝ} (hD : ownVariance s l e ≠ 0)
    (hN : residualTaskVariance s l e + n ≠ 0)
    (hH : residualTaskVariance s l e + nHat ≠ 0) (w : ℝ) :
    Risk.disclosedRisk s l e n w nHat w - efficientVariance s l e n w =
      (benchmarkGain s l e w)^2 * (n-nHat)^2 /
        ((residualTaskVariance s l e + n) * (residualTaskVariance s l e + nHat)^2) := by
  -- 先对真实评价配方，然后代入报告权重，使第一项偏离恰好为零。
  have h := Risk.reported_optimizer_slack hD hN w
    (ownSlope s l e (benchmarkLoading s l e nHat w)) (benchmarkLoading s l e nHat w)
  have h' : Risk.disclosedRisk s l e n w nHat w =
      efficientVariance s l e n w + (residualTaskVariance s l e + n) *
        (benchmarkLoading s l e nHat w - benchmarkLoading s l e n w)^2 := by
    simpa only [Risk.disclosedRisk, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
      mul_zero, add_zero, ← optimalRisk_eq hD hN w] using h
  -- 把权重差的分式代入，约掉一个 σ+n。
  rw [h', add_sub_cancel_left, loading_gap hN hH]
  field_simp [hN, hH]

/-- [G5] 两类误差的比例是 δ/(σ+nHat)。在小误判附近，实际 MSE 多付的是二次项。 -/
theorem accuracy_cost_eq_scaled_variance_gap {s l e n nHat : ℝ}
    (hD : ownVariance s l e ≠ 0) (hN : residualTaskVariance s l e + n ≠ 0)
    (hH : residualTaskVariance s l e + nHat ≠ 0) (w : ℝ) :
    Risk.disclosedRisk s l e n w nHat w - efficientVariance s l e n w =
      ((n-nHat) / (residualTaskVariance s l e + nHat)) *
        (efficientVariance s l e n w - efficientVariance s l e nHat w) := by
  rw [accuracy_cost hD hN hH, variance_gap hN hH]
  field_simp [hN, hH]

/-- 含两人对手均分例。真实总噪声为 3/2，却按 1 选择权重。
主观方差低报 3/20，点预测比正确信念多损失 3/100，但仍优于不看基准。 -/
theorem classroom_gaps :
    efficientVariance 2 2 4 1 (1/2) = 13/5 ∧
    efficientVariance 2 2 4 (3/2) (1/2) = 11/4 ∧
    Risk.disclosedRisk 2 2 4 (3/2) (1/2) 1 (1/2) = 139/50 ∧
    Risk.disclosedRisk 2 2 4 (3/2) (1/2) 1 (1/2) < Risk.rawRisk 2 2 4 := by
  norm_num [efficientVariance, Risk.disclosedRisk, Risk.rawRisk, Risk.risk,
    Overprecision.NoisyBenchmark.Disclosure.risk, Overprecision.NoisyBenchmark.Disclosure.rawSlope,
    benchmarkLoading, benchmarkGain, ownSlope, ownVariance, residualTaskVariance, residualGain]

end Overprecision.PeerBenchmark.PrecisionGap
