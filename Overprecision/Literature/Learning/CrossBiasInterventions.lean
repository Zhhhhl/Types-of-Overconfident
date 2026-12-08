import Overconfidence.Combination
import Overprecision.Literature.Foundations.MooreHealy2008

/-!
# 同一校准操作对绝对估计、相对判断和离散程度的影响

本文件是补充模型，不是受试者行为定律或任何论文实证结果的复现。
沿用本地仿射信念模型：P 为真实概率测度，X 为自己的表现，B 为参照表现，
a、b 分别为自己及参照对象的均值偏差，c 为两者共同的离散缩放系数。
均值偏差可正可负；比较偏差大小时用绝对值。方差缺口使用真实方差减主观方差。
-/

noncomputable section
open MeasureTheory
open Overconfidence

namespace Overprecision.Literature.Learning.CrossBiasInterventions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- 自己的报告均值下调 δ。绝对误差变成 a−δ，相对均值误差变成 a−b−δ。
固定 c 时方差缺口不变，即使初始均值有偏。 -/
theorem own_shift_effects (P : Measure Ω) [IsProbabilityMeasure P]
    {X B : Ω → ℝ} (hX : Integrable X P) (hB : Integrable B P)
    (a b c δ : ℝ) :
    mean P (combined P X (a - δ) c) - mean P X = a - δ ∧
    mean P (relative (combined P X (a - δ) c) (combined P B b c)) -
      mean P (relative X B) = a - b - δ ∧
    variance P (combined P X (a - δ) c) = variance P (combined P X a c) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mean_combined P hX]
    ring
  · rw [relative_combined P hX hB, mean_combinedRelative P hX hB]
    ring
  · rw [variance_combined P hX, variance_combined P hX]

/-- 自己和参照组都下调 δ 时，相对均值误差不变，因为 (a−δ)−(b−δ)=a−b。 -/
theorem common_shift_preserves_gap_mean (P : Measure Ω) [IsProbabilityMeasure P]
    {X B : Ω → ℝ} (hX : Integrable X P) (hB : Integrable B P)
    (a b c δ : ℝ) :
    mean P (relative (combined P X (a - δ) c) (combined P B (b - δ) c)) =
      mean P (relative (combined P X a c) (combined P B b c)) := by
  rw [relative_combined P hX hB, relative_combined P hX hB,
    mean_combinedRelative P hX hB, mean_combinedRelative P hX hB]
  ring

/-- 比较绝对误差等价于比较平方。平方差是 δ(2x−δ)，其符号给出两个界限。 -/
theorem shift_threshold {x δ : ℝ} (hδ : 0 < δ) :
    (|x - δ| < |x| ↔ δ < 2 * x) ∧ (|x| < |x - δ| ↔ 2 * x < δ) := by
  have heq : x ^ 2 - (x - δ) ^ 2 = δ * (2 * x - δ) := by ring
  constructor
  · rw [← sq_lt_sq, ← sub_pos, heq, mul_pos_iff_of_pos_left hδ, sub_pos]
  · rw [← sq_lt_sq, ← sub_neg, heq, mul_neg_iff, sub_neg]
    simp [hδ, not_lt_of_ge hδ.le]

/-- 同样的下调改善绝对误差、恶化相对误差的精确充要条件。
控制对象为自己的均值，参照信念和离散程度保持给定。 -/
theorem own_shift_tradeoff_iff {a b δ : ℝ} (hδ : 0 < δ) :
    |a - δ| < |a| ∧ |a - b| < |a - b - δ| ↔ 2 * (a - b) < δ ∧ δ < 2 * a := by
  rw [(shift_threshold (x := a) hδ).1, (shift_threshold (x := a - b) hδ).2, and_comm]

/-- 当 δ=a>0 完全校正自评，新的相对误差是 −b。若 b>a/2，相对误差绝对值增大。 -/
theorem full_own_correction_worsens_gap_iff {a b : ℝ} (ha : 0 < a) :
    |a - b| < |-b| ↔ a / 2 < b := by
  have h := (shift_threshold (x := a - b) ha).2
  have heq : a - b - a = -b := by ring
  rw [heq] at h
  rw [h]
  constructor <;> intro hx <;> linarith

/-- 单修正均值后，`pure` 的同均值条件成为真，低方差仍由 c<1 决定。
这说明本地纯过度精确谓词成为真可以是偏差分离，而非方差恶化。 -/
theorem centered_belief_pure_overprecision_iff (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P)
    (hV : Integrable (fun ω => (X ω - mean P X) ^ 2) P)
    (hpos : 0 < variance P X) {c : ℝ} (hc : 0 ≤ c) :
    Overprecision P X (combined P X 0 c) ↔ c < 1 := by
  simpa using MooreHealy2008.pure_overprecision_iff P hX hV hpos 0 hc

/-- 仅把尺度从 c 增至 d（仍至多为 1）。两个均值误差固定，主观方差提高但至多
为真实方差。这里 V>0 且中心平方可积，方差比较具有通常的概率含义。 -/
theorem scale_correction_effects (P : Measure Ω) [IsProbabilityMeasure P]
    {X B : Ω → ℝ} (hX : Integrable X P) (hB : Integrable B P)
    (hV : Integrable (fun ω => (X ω - mean P X) ^ 2) P)
    (hpos : 0 < variance P X) (a b : ℝ) {c d : ℝ}
    (hc : 0 ≤ c) (hcd : c < d) (hd : d ≤ 1) :
    mean P (combined P X a c) = mean P (combined P X a d) ∧
    mean P (combinedRelative P X B a b c) = mean P (combinedRelative P X B a b d) ∧
    variance P (combined P X a c) < variance P (combined P X a d) ∧
    variance P (combined P X a d) ≤ variance P X := by
  have _ : Integrable (fun ω => (combined P X a d ω - mean P (combined P X a d)) ^ 2) P :=
    MooreHealy2008.integrable_belief_centered_square P hX hV a d
  have hd0 : 0 ≤ d := hc.trans hcd.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mean_combined P hX, mean_combined P hX]
  · rw [mean_combinedRelative P hX hB, mean_combinedRelative P hX hB]
  · rw [variance_combined P hX, variance_combined P hX]
    exact mul_lt_mul_of_pos_right ((sq_lt_sq₀ hc hd0).mpr hcd) hpos
  · rw [variance_combined P hX]
    have hd2 : d ^ 2 ≤ 1 := by nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hd)]
    simpa using mul_le_mul_of_nonneg_right hd2 hpos.le

end Overprecision.Literature.Learning.CrossBiasInterventions
