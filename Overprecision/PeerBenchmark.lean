import Overprecision.PeerBenchmark.Probability
import Overprecision.PeerBenchmark.Risk
import Overprecision.PeerBenchmark.Sample

/-!
# 相同人数的参照均分，包含还是剔除直接对手

两个设计都排除预测者本人。样本数均为 K+1。含对手样本由直接对手加 K 个
独立同伴组成。剔除对手时，用另一个独立同伴替代他。基准还可带共同的报告噪声，
其真实和报告方差分别是 rTrue 和 rReport。报告者在主观模型下分别优化权重。
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace Overprecision.PeerBenchmark

open NoisyBenchmark (State modelLaw task)
open Overprecision.Literature.MooreHealy2008 (taskSigma)
open Overprecision.NoisyBenchmark.Disclosure (ownVariance ownSlope rawSlope residualTaskVariance)

/-- 与任务无关的基准总噪声方差，含对手的部分与其余样本成分相互独立。 -/
def totalNoise (l u : ℝ≥0) (w : ℝ) : ℝ := (u : ℝ) + w^2*l

/-- [I1] 概率积分与代数优化使用同一个风险。 -/
theorem placementRisk_eq_risk (m : ℝ) (s l e u : ℝ≥0) (w k b : ℝ) :
    placementRisk m s l e u w k b = Risk.risk s l e (totalNoise l u w) w k b := by
  rw [placementRisk_eq]
  rfl

/-- 无基准规则的实际风险与参照样本构成及其噪声均无关。 -/
theorem no_reference_risk_eq (m : ℝ) (s l e u : ℝ≥0) (w : ℝ) :
    placementRisk m s l e u w (rawSlope s l e) 0 = Risk.rawRisk s l e := by
  rw [placementRisk_eq_risk]
  simp [Risk.risk, Risk.rawRisk, NoisyBenchmark.Disclosure.risk]

/-- [I2] 真实参数为 u,w，报告的总噪声和对手权重为 nReport,wReport。
按报告模型选权重后，仍在真实测度下计算 MSE。 -/
def disclosedLawRisk (m : ℝ) (s l e u : ℝ≥0) (w nReport wReport : ℝ) : ℝ :=
  let b := Bias.benchmarkLoading s l e nReport wReport
  placementRisk m s l e u w (ownSlope s l e b) b

/-- 将报告后实现的 MSE 接到同一组参数的解析公式。 -/
theorem disclosedLawRisk_eq (m : ℝ) (s l e u : ℝ≥0) (w nReport wReport : ℝ) :
    disclosedLawRisk m s l e u w nReport wReport =
      Risk.disclosedRisk s l e (totalNoise l u w) w nReport wReport := by
  unfold disclosedLawRisk Risk.disclosedRisk
  rw [placementRisk_eq_risk]

/-- [I3] 同一个任务条件公式适用于主观选择的权重。
真实 w 影响误差的方差，给定任务后的平均误差则由报告权重决定。 -/
theorem reportedError_condExp_task (m : ℝ) (s l e u : ℝ≥0) (w nReport wReport : ℝ) :
    let b := Bias.benchmarkLoading s l e nReport wReport
    (modelLaw m s l e u)[placementError m w (ownSlope s l e b) b |
      taskSigma task] =ᵐ[modelLaw m s l e u]
        fun ω => Bias.conditionalMeanError s l e nReport wReport m (task ω) := by
  -- 将 k−b 直接改写成所选规则的任务载荷。
  exact placementError_condExp_task m s l e u w _ _

/-- 包含对手时，对手方差与其余 K 名同伴的贡献相加，得到 (K+1) 人样本均分方差。
最后加上任一设计都承担的额外独立报告噪声。 -/
theorem included_totalNoise (K : ℕ) (l r : ℝ≥0) :
    totalNoise l (Sample.restVar K l + r) (Sample.weight (K+1)) =
      Bias.peerMeanVariance l (K+1) r := by
  calc
    _ = (((Sample.weight (K+1))^2*l + Sample.restVar K l + r : ℝ≥0) : ℝ) := by
      unfold totalNoise
      push_cast
      ring
    _ = ((Sample.meanVar (K+1) l + r : ℝ≥0) : ℝ) := by rw [Sample.included_variance_eq]
    _ = _ := by simp [Sample.meanVar, Bias.peerMeanVariance]

/-- 剔除对手时，K+1 个独立同伴的均分贡献全部计入 U。 -/
theorem excluded_totalNoise (K : ℕ) (l r : ℝ≥0) :
    totalNoise l (Sample.meanVar (K+1) l + r) 0 = Bias.peerMeanVariance l (K+1) r := by
  simp [totalNoise, Sample.meanVar, Bias.peerMeanVariance]

/-- 纳入对手的实际风险，报告者知道对手权重，但可以误判额外报告噪声。 -/
def includedRisk (m : ℝ) (s l e rTrue rReport : ℝ≥0) (K : ℕ) : ℝ :=
  disclosedLawRisk m s l e (Sample.restVar K l + rTrue) (Sample.weight (K+1))
    (Bias.peerMeanVariance l (K+1) rReport) (Sample.weight (K+1))

/-- 剔除对手的实际风险，改用另一个独立同伴，并保留同样的样本人数和报告噪声。 -/
def excludedRisk (m : ℝ) (s l e rTrue rReport : ℝ≥0) (K : ℕ) : ℝ :=
  disclosedLawRisk m s l e (Sample.meanVar (K+1) l + rTrue) 0
    (Bias.peerMeanVariance l (K+1) rReport) 0

/-- [I4] 同样人数、同样噪声预测下，纳入与剔除的真实平方积分之差。
两边方差相同，只有各自重新优化得到的基准权重不同。 -/
theorem equal_size_risk_gap (m : ℝ) (s l e rTrue rReport : ℝ≥0) (K : ℕ)
    (hs : 0 < s) (hl : 0 < l) :
    includedRisk m s l e rTrue rReport K - excludedRisk m s l e rTrue rReport K =
      let w := (Sample.weight (K+1) : ℝ)
      let n := Bias.peerMeanVariance l (K+1) rTrue
      let nHat := Bias.peerMeanVariance l (K+1) rReport
      ((Bias.benchmarkLoading s l e nHat w)^2 - (Bias.benchmarkLoading s l e nHat 0)^2) *
        (n - 2*nHat - residualTaskVariance s l e) := by
  have hD : 0 < ownVariance s l e := by unfold ownVariance; positivity
  have hσ : 0 < residualTaskVariance s l e := by unfold residualTaskVariance; positivity
  have hN : 0 < residualTaskVariance s l e + Bias.peerMeanVariance l (K+1) rReport := by
    unfold Bias.peerMeanVariance
    positivity
  simp only [includedRisk, excludedRisk, disclosedLawRisk_eq, included_totalNoise,
    excluded_totalNoise]
  exact Risk.same_variance_inclusion_gap hD.ne' hN.ne' _ _

/-- [I5] 包含对手的实际 MSE 更高，恰在共同伤害阈值的右边。
这个比较使用两个设计的真实积分，并让两边各自选择最佳主观报告。 -/
theorem equal_size_inclusion_harm_iff (m : ℝ) (s l e rTrue rReport : ℝ≥0) (K : ℕ)
    (hs : 0 < s) (hl : 0 < l) :
    excludedRisk m s l e rTrue rReport K < includedRisk m s l e rTrue rReport K ↔
      2*Bias.peerMeanVariance l (K+1) rReport + residualTaskVariance s l e <
        Bias.peerMeanVariance l (K+1) rTrue := by
  have hD : 0 < ownVariance s l e := by unfold ownVariance; positivity
  have hσ : 0 < residualTaskVariance s l e := by unfold residualTaskVariance; positivity
  have hN : 0 < residualTaskVariance s l e + Bias.peerMeanVariance l (K+1) rReport := by
    unfold Bias.peerMeanVariance
    positivity
  have hw : 0 < (Sample.weight (K+1) : ℝ) := by unfold Sample.weight; push_cast; positivity
  simp only [includedRisk, excludedRisk, disclosedLawRisk_eq, included_totalNoise,
    excluded_totalNoise]
  exact Risk.inclusion_harm_iff (by exact_mod_cast hs) (by exact_mod_cast hl) hD hN hw

/-- 用额外报告噪声写出阈值。两边都知道样本人数和个人方差，所以主观和真实
总噪声里各有一项相同的 l/(K+1)。 -/
theorem equal_size_reporting_noise_harm_iff (m : ℝ) (s l e rTrue rReport : ℝ≥0) (K : ℕ)
    (hs : 0 < s) (hl : 0 < l) :
    excludedRisk m s l e rTrue rReport K < includedRisk m s l e rTrue rReport K ↔
      (l : ℝ)/(K+1 : ℕ) + 2*(rReport : ℝ) + residualTaskVariance s l e < (rTrue : ℝ) := by
  rw [equal_size_inclusion_harm_iff m s l e rTrue rReport K hs hl]
  unfold Bias.peerMeanVariance
  constructor <;> intro h <;> linarith

/-- 同方差、方差判断准确时，包含对手进一步降低实际 MSE。
此时共同阈值因子是 −(n+σ)，而载荷平方差严格为正。 -/
theorem equal_size_truthful_inclusion_improves (m : ℝ) (s l e r : ℝ≥0) (K : ℕ)
    (hs : 0 < s) (hl : 0 < l) :
    includedRisk m s l e r r K < excludedRisk m s l e r r K := by
  let w := (Sample.weight (K+1) : ℝ)
  let n := Bias.peerMeanVariance l (K+1) r
  have hD : 0 < ownVariance s l e := by unfold ownVariance; positivity
  have hσ : 0 < residualTaskVariance s l e := by unfold residualTaskVariance; positivity
  have hn : 0 ≤ n := by unfold n Bias.peerMeanVariance; positivity
  have hN : 0 < residualTaskVariance s l e + n := by positivity
  have hw : 0 < w := by unfold w Sample.weight; push_cast; positivity
  have hb := Risk.inclusion_loading_sq_gt (by exact_mod_cast hs) (by exact_mod_cast hl) hD hN hw
  have hfactor : n - 2*n - residualTaskVariance s l e < 0 := by linarith
  have hgap := equal_size_risk_gap m s l e r r K hs hl
  exact sub_neg.mp (hgap.trans_lt (mul_neg_of_pos_of_neg (sub_pos.mpr hb) hfactor))

/-- [I6] 同一个真实参照下，若错误相信基准中没有对手，则实际积分伤害的阈值提高。
此处按 nReport 与 wReport=0 优化，再用真实 u,w 评价。 -/
theorem actual_ignored_covariance_harm_iff (m : ℝ) (s l e u : ℝ≥0) (w nReport : ℝ)
    (hs : 0 < s) (hl : 0 < l) (hn : 0 ≤ nReport) :
    placementRisk m s l e u w (rawSlope s l e) 0 < disclosedLawRisk m s l e u w nReport 0 ↔
      2*nReport + residualTaskVariance s l e +
          2*(l : ℝ)*w / Bias.benchmarkLoading s l e nReport 0 < totalNoise l u w := by
  have hD : 0 < ownVariance s l e := by unfold ownVariance; positivity
  have hσ : 0 < residualTaskVariance s l e := by unfold residualTaskVariance; positivity
  have hN := add_pos_of_pos_of_nonneg hσ hn
  have hb : 0 < Bias.benchmarkLoading s l e nReport 0 := by
    rw [Bias.benchmarkLoading_zero]
    unfold NoisyBenchmark.Disclosure.reportLoading NoisyBenchmark.Disclosure.residualGain
    positivity
  rw [no_reference_risk_eq, disclosedLawRisk_eq]
  exact Risk.ignored_covariance_harm_iff hD.ne' hN.ne' hb

/-- [I7] 对任一固定容易或困难任务，两个真实模型的条件均值版本给出反向偏差，
充要条件是报告的额外噪声方差小于自身信号噪声方差除以人数。
这些是由 I3 提供的条件期望版本。条件期望本身按几乎处处解释。 -/
theorem equal_size_easy_difficult_reversal (s l e rReport : ℝ≥0) (K : ℕ)
    {m easy difficult : ℝ} (hs : 0 < s) (hl : 0 < l) (heasy : m < easy)
    (hdifficult : difficult < m) :
    let nHat := Bias.peerMeanVariance l (K+1) rReport
    let w := (Sample.weight (K+1) : ℝ)
    (0 < Bias.conditionalMeanError s l e nHat 0 m easy ∧
      Bias.conditionalMeanError s l e nHat w m easy < 0 ∧
      Bias.conditionalMeanError s l e nHat 0 m difficult < 0 ∧
      0 < Bias.conditionalMeanError s l e nHat w m difficult) ↔
      (rReport : ℝ) < (e : ℝ)/(K+1 : ℕ) := by
  have hWeight : (Sample.weight (K+1) : ℝ) = 1 / ((K+1 : ℕ) : ℝ) := by
    unfold Sample.weight
    push_cast
    rfl
  simp only [hWeight]
  exact Bias.peerMean_easy_difficult_reversal (by exact_mod_cast hs) (by exact_mod_cast hl)
    e.coe_nonneg (Nat.succ_pos K) rReport.coe_nonneg heasy hdifficult

end Overprecision.PeerBenchmark
