import Overconfidence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp

/-!
# Mannes & Moore (2013)：非对称奖励和行为过度精确指标

文献：A Behavioral Demonstration of Overconfidence in Judgment,
Psychological Science 24(7), 1190–1197, doi:10.1177/0956797612470700。
来源：https://learnmoore.org/papers/Mannes%20Moore%202013.pdf

第1191页和表1：令误差 e=预测−结果。对称条件在 −h≤e≤h 时给5张彩票。
奖励高报条件在 0≤e≤h 时给5张，e>h 时给2张，e<0 时给0张。
奖励低报条件对称反射。精确猜中给5张。实验1a使用 h=6，后两实验使用 h=4。
第1192页：行为指标是 1−观察调整/规范调整；论文的规范调整由试验误差和网格
计算。这里证明票数期望和指标的数学性质，未把样本网格运算或实验效应写成定理。
-/

noncomputable section
open MeasureTheory Set

namespace Overprecision.Literature.Measurement.MannesMoore2013

variable {Ω : Type*} [MeasurableSpace Ω]

/-- 实际预测误差分布下的奖励。区间内获得5张，指定的单侧尾部获得2张。 -/
def ticketPayoff (H T : Set Ω) : Ω → ℝ := by
  classical
  exact H.indicator (fun _ => 5) + T.indicator (fun _ => 2)

/-- 两个指示函数的积分相加，得到 5×近侧命中概率+2×尾部概率。 -/
theorem mean_ticketPayoff (P : Measure Ω) [IsProbabilityMeasure P]
    {H T : Set Ω} (hH : MeasurableSet H) (hT : MeasurableSet T) :
    Overconfidence.mean P (ticketPayoff H T) = 5 * P.real H + 2 * P.real T := by
  unfold Overconfidence.mean ticketPayoff
  rw [integral_add' ((integrable_const _).indicator hH) ((integrable_const _).indicator hT),
    integral_indicator hH, integral_indicator hT, setIntegral_const, setIntegral_const]
  simp only [smul_eq_mul]
  ring

/-- 表1的三种奖励窗口：对称、奖励高报、奖励低报。`r-X` 是有符号误差。 -/
theorem mean_payoff_table (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (r h : ℝ) :
    Overconfidence.mean P (ticketPayoff {ω | r - X ω ∈ Icc (-h) h} ∅) =
      5 * P.real {ω | r - X ω ∈ Icc (-h) h} ∧
    Overconfidence.mean P (ticketPayoff {ω | r - X ω ∈ Icc 0 h} {ω | h < r - X ω}) =
      5 * P.real {ω | r - X ω ∈ Icc 0 h} + 2 * P.real {ω | h < r - X ω} ∧
    Overconfidence.mean P (ticketPayoff {ω | r - X ω ∈ Icc (-h) 0} {ω | r - X ω < -h}) =
      5 * P.real {ω | r - X ω ∈ Icc (-h) 0} + 2 * P.real {ω | r - X ω < -h} := by
  have hm : Measurable (fun ω => r - X ω) := measurable_const.sub hX
  have hI (a b : ℝ) : MeasurableSet {ω | r - X ω ∈ Icc a b} :=
    hm measurableSet_Icc
  refine ⟨?_, ?_, ?_⟩
  · simpa using mean_ticketPayoff P (hI (-h) h) MeasurableSet.empty
  · exact mean_ticketPayoff P (hI 0 h) (measurableSet_lt measurable_const hm)
  · exact mean_ticketPayoff P (hI (-h) 0) (measurableSet_lt hm measurable_const)

/-- 按方向对齐后，u是实际调整幅度，n是论文所用的规范调整幅度。 -/
def behavioralIndex (u n : ℝ) : ℝ := 1 - u / n

/-- n>0 时，行为指数为正恰好是实际调整小于规范幅度。 -/
theorem behavioralIndex_pos_iff (u : ℝ) {n : ℝ} (hn : 0 < n) :
    0 < behavioralIndex u n ↔ u < n := by
  rw [behavioralIndex, sub_pos, div_lt_one hn]

/-- 若规范幅度保持固定且为正，提高实际调整使行为过度精确指标下降。
指标下降与另行询问的区间覆盖之间还需要额外的行为条件。 -/
theorem behavioralIndex_falls (u₁ u₂ : ℝ) {n : ℝ} (hn : 0 < n) (hu : u₁ < u₂) :
    behavioralIndex u₂ n < behavioralIndex u₁ n := by
  unfold behavioralIndex
  linarith [div_lt_div_of_pos_right hu hn]

end Overprecision.Literature.Measurement.MannesMoore2013
