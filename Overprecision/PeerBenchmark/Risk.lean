import Overprecision.PeerBenchmark.Bias
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# 参照均分包含对手时的平方风险阈值

`n` 是基准扣除共同任务后的总噪声方差，包括对手成分。用 `w` 表示对手在
均分里的权重，则目标分差与基准的协方差为 −w·l，其中 l 是个人表现方差。
这在原来的独立基准风险中增加了线性项 −2·w·l·b。真实与主观方差及对手
权重可以不同；主观权重记作 wReport，正确理解抽样时 wReport=wTrue。
-/

noncomputable section

namespace Overprecision.PeerBenchmark.Risk
open Overprecision.NoisyBenchmark.Disclosure
open Overprecision.PeerBenchmark.Bias (benchmarkGain benchmarkLoading benchmarkLoading_mul)

/-- [R1] 原风险加上对手协方差项。n 已包含对手成分的方差，在线性项之外不再重复计入。 -/
def risk (s l e n w k b : ℝ) : ℝ :=
  Overprecision.NoisyBenchmark.Disclosure.risk s l e n k b - 2*w*l*b

/-- 不披露基准时使用自己信号的最优斜率；此时基准的方差、协方差都不进入损失。 -/
def rawRisk (s l e : ℝ) : ℝ :=
  Overprecision.NoisyBenchmark.Disclosure.risk s l e 0 (rawSlope s l e) 0

/-- [R2] 按报告模型选择两个权重，再用真参数计算实际风险。 -/
def disclosedRisk (s l e nTrue wTrue nReport wReport : ℝ) : ℝ :=
  let b := benchmarkLoading s l e nReport wReport
  risk s l e nTrue wTrue (ownSlope s l e b) b

/-- [R3] 给定 b，再优化 k。复用旧风险配方。新增协方差只改变 b 的一次项，
其系数从 −2γ₀ 变为 −2(γ₀+w·l)。 -/
theorem risk_decomposition {s l e : ℝ} (hD : ownVariance s l e ≠ 0)
    (n w k b : ℝ) :
    risk s l e n w k b =
      rawRisk s l e + ownVariance s l e * (k - ownSlope s l e b)^2 +
        (residualTaskVariance s l e + n)*b^2 - 2*benchmarkGain s l e w*b := by
  unfold risk rawRisk benchmarkGain
  rw [Overprecision.NoisyBenchmark.Disclosure.risk_decomposition hD n k b]
  unfold Overprecision.NoisyBenchmark.Disclosure.risk
  ring

/-- [R4] 将报告模型下的损失配成两个平方。报告模型所选的 (k̂,b̂) 同时消去两项。 -/
theorem reported_optimizer_slack {s l e n : ℝ} (hD : ownVariance s l e ≠ 0)
    (hN : residualTaskVariance s l e + n ≠ 0) (w k b : ℝ) :
    risk s l e n w k b =
      disclosedRisk s l e n w n w + ownVariance s l e * (k - ownSlope s l e b)^2 +
        (residualTaskVariance s l e + n) * (b - benchmarkLoading s l e n w)^2 := by
  -- 第一步，两边按 R3 改写，报告最优点的自身斜率偏离项是零。
  unfold disclosedRisk
  rw [risk_decomposition hD n w k b,
    risk_decomposition hD n w (ownSlope s l e (benchmarkLoading s l e n w))
      (benchmarkLoading s l e n w)]
  simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
  -- 第二步，代入 γ=(σ+n)b̂；展开第二个平方。
  rw [← benchmarkLoading_mul (w := w) hN]
  ring

/-- [R5] 报告规则最小化主观 MSE。正系数与平方非负性给出全局比较。 -/
theorem reported_optimizer {s l e n : ℝ} (hD : 0 < ownVariance s l e)
    (hN : 0 < residualTaskVariance s l e + n) (w k b : ℝ) :
    disclosedRisk s l e n w n w ≤ risk s l e n w k b := by
  rw [reported_optimizer_slack hD.ne' hN.ne' w k b]
  have hk := mul_nonneg hD.le (sq_nonneg (k - ownSlope s l e b))
  have hb := mul_nonneg hN.le (sq_nonneg (b - benchmarkLoading s l e n w))
  exact (le_add_of_nonneg_right hk).trans (le_add_of_nonneg_right hb)

/-- [R6] 任意协方差与方差误报的精确 MSE 差。
主观最优的自身权重消去 k 的平方项，只剩实际 b 的二次罚项与两种误报。 -/
theorem true_risk_gap {s l e nReport : ℝ} (hD : ownVariance s l e ≠ 0)
    (hN : residualTaskVariance s l e + nReport ≠ 0) (nTrue wTrue wReport : ℝ) :
    disclosedRisk s l e nTrue wTrue nReport wReport - rawRisk s l e =
      (benchmarkLoading s l e nReport wReport)^2 *
        (nTrue - 2*nReport - residualTaskVariance s l e) -
        2*l*(wTrue-wReport)*benchmarkLoading s l e nReport wReport := by
  unfold disclosedRisk
  rw [risk_decomposition hD nTrue wTrue]
  simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
  -- 正确理解协方差时，这个一次项差为零。忽略对手时则保留一项风险节约。
  have hg : benchmarkGain s l e wTrue =
      (residualTaskVariance s l e + nReport) * benchmarkLoading s l e nReport wReport +
        l*(wTrue-wReport) := by
    rw [benchmarkLoading_mul (w := wReport) hN]
    unfold benchmarkGain
    ring
  rw [hg]
  ring

/-- [R7] 正确理解协方差时，回到一个平方乘共同阈值因子。 -/
theorem known_covariance_gap {s l e nReport : ℝ} (hD : ownVariance s l e ≠ 0)
    (hN : residualTaskVariance s l e + nReport ≠ 0) (nTrue w : ℝ) :
    disclosedRisk s l e nTrue w nReport w - rawRisk s l e =
      (benchmarkLoading s l e nReport w)^2 *
        (nTrue - 2*nReport - residualTaskVariance s l e) := by
  simpa only [sub_self, mul_zero, zero_mul, sub_zero] using true_risk_gap hD hN nTrue w w

/-- [R8] 对手权重已知且报告基准载荷为正时，MSE 伤害阈值保留原来的形式。 -/
theorem known_covariance_harm_iff {s l e nTrue nReport w : ℝ} (hD : ownVariance s l e ≠ 0)
    (hN : residualTaskVariance s l e + nReport ≠ 0)
    (hb : 0 < benchmarkLoading s l e nReport w) :
    rawRisk s l e < disclosedRisk s l e nTrue w nReport w ↔
      2*nReport + residualTaskVariance s l e < nTrue := by
  -- b̂²>0，不改变风险差的符号。
  rw [← sub_pos, known_covariance_gap hD hN, mul_pos_iff_of_pos_left (sq_pos_of_pos hb)]
  constructor <;> intro h <;> linarith

/-- [R9] 在真实与报告方差逐项相同的两个设计间，差别是平方权重乘同一因子。
两边使用各自的对手权重并分别优化。 -/
theorem same_variance_inclusion_gap {s l e nReport : ℝ} (hD : ownVariance s l e ≠ 0)
    (hN : residualTaskVariance s l e + nReport ≠ 0) (nTrue w : ℝ) :
    disclosedRisk s l e nTrue w nReport w - disclosedRisk s l e nTrue 0 nReport 0 =
      ((benchmarkLoading s l e nReport w)^2 - (benchmarkLoading s l e nReport 0)^2) *
        (nTrue - 2*nReport - residualTaskVariance s l e) := by
  -- 先分别减同一个无基准风险。相减时无基准项抵消。
  calc
    _ = (disclosedRisk s l e nTrue w nReport w - rawRisk s l e) -
          (disclosedRisk s l e nTrue 0 nReport 0 - rawRisk s l e) := by ring
    _ = _ := by rw [known_covariance_gap hD hN, known_covariance_gap hD hN]; ring

/-- [R10] 同方差、对手权重为正时，纳入增加最优载荷，平方差严格为正。 -/
theorem inclusion_loading_sq_gt {s l e nReport w : ℝ} (hs : 0 < s) (hl : 0 < l)
    (hD : 0 < ownVariance s l e) (hN : 0 < residualTaskVariance s l e + nReport)
    (hw : 0 < w) :
    (benchmarkLoading s l e nReport 0)^2 < (benchmarkLoading s l e nReport w)^2 := by
  have hbase : 0 < residualGain s l e := div_pos (mul_pos hs hl) hD
  unfold benchmarkLoading benchmarkGain
  have hleft : 0 ≤ (residualGain s l e + 0*l) / (residualTaskVariance s l e + nReport) := by
    simp only [zero_mul, add_zero]
    exact div_nonneg hbase.le hN.le
  have hlt : (residualGain s l e + 0*l) / (residualTaskVariance s l e + nReport) <
      (residualGain s l e + w*l) / (residualTaskVariance s l e + nReport) := by
    simp only [zero_mul, add_zero]
    exact div_lt_div_of_pos_right (lt_add_of_pos_right _ (mul_pos hw hl)) hN
  exact (sq_lt_sq₀ hleft (hleft.trans hlt.le)).2 hlt

/-- [R11] 含对手相对剔除对手的实际 MSE 高低，都由同一阈值决定。 -/
theorem inclusion_harm_iff {s l e nTrue nReport w : ℝ} (hs : 0 < s) (hl : 0 < l)
    (hD : 0 < ownVariance s l e) (hN : 0 < residualTaskVariance s l e + nReport)
    (hw : 0 < w) :
    disclosedRisk s l e nTrue 0 nReport 0 < disclosedRisk s l e nTrue w nReport w ↔
      2*nReport + residualTaskVariance s l e < nTrue := by
  have hpos := sub_pos.mpr (inclusion_loading_sq_gt hs hl hD hN hw)
  rw [← sub_pos, same_variance_inclusion_gap hD.ne' hN.ne', mul_pos_iff_of_pos_left hpos]
  constructor <;> intro h <;> linarith

/-- [R12] 若有对手却按无对手选权重，阈值额外提高 2·l·w/b₀。
这是给定错误信息模型后的实际风险比较，b₀ 仍按该模型优化。 -/
theorem ignored_covariance_harm_iff {s l e nTrue nReport w : ℝ}
    (hD : ownVariance s l e ≠ 0) (hN : residualTaskVariance s l e + nReport ≠ 0)
    (hb : 0 < benchmarkLoading s l e nReport 0) :
    rawRisk s l e < disclosedRisk s l e nTrue w nReport 0 ↔
      2*nReport + residualTaskVariance s l e + 2*l*w / benchmarkLoading s l e nReport 0 <
        nTrue := by
  -- 把 −2·l·w·b₀ 写成 b₀²·(−2·l·w/b₀)，再约去共同严格正的平方。
  rw [← sub_pos, true_risk_gap hD hN, sub_zero]
  have hf :
      (benchmarkLoading s l e nReport 0)^2 * (nTrue - 2*nReport - residualTaskVariance s l e) -
          2*l*w*benchmarkLoading s l e nReport 0 =
        (benchmarkLoading s l e nReport 0)^2 *
          (nTrue - 2*nReport - residualTaskVariance s l e -
            2*l*w / benchmarkLoading s l e nReport 0) := by
    field_simp [hb.ne']
  rw [hf, mul_pos_iff_of_pos_left (sq_pos_of_pos hb)]
  constructor <;> intro h <;> linarith

/-- 两人等权样本的可重复算例。首个案例无额外报告噪声，第二个案例把额外噪声 3
漏报，此时两规则都在主观方差 1 下选择权重。 -/
theorem classroom_risks :
    rawRisk 2 2 4 = 7/2 ∧
    disclosedRisk 2 2 4 1 0 1 0 = 17/5 ∧
    disclosedRisk 2 2 4 1 (1/2) 1 (1/2) = 13/5 ∧
    disclosedRisk 2 2 4 4 0 1 0 = 88/25 ∧
    disclosedRisk 2 2 4 4 (1/2) 1 (1/2) = 92/25 ∧
    disclosedRisk 2 2 4 4 (1/2) 1 0 = 78/25 := by
  norm_num [rawRisk, disclosedRisk, risk, Overprecision.NoisyBenchmark.Disclosure.risk,
    benchmarkLoading, benchmarkGain, rawSlope, ownSlope, residualGain, residualTaskVariance,
    ownVariance]

end Overprecision.PeerBenchmark.Risk
