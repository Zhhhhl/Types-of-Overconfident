import Overprecision.Applications

open MeasureTheory Overconfidence

-- Invert the positive-scale threshold at the subjective mean. The numerator
-- vanishes, so this tail is the actual tail evaluated at the actual mean.
-- 中文：比较各自均值处的严格尾概率，主观门槛和真实门槛相差 d。
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (R : Ω → ℝ) (d : ℝ) {c : ℝ} (hc : 0 < c) :
    winProb P (combined P R d c) (mean P R + d) = winProb P R (mean P R) := by
  rw [winProb_combined P R d _ hc]
  simp [effectiveThreshold]

section
variable {Ω : Type*} [MeasurableSpace Ω]
variable (P : Measure Ω) [IsProbabilityMeasure P]

-- At zero scale a strict tie at the subjective center has zero probability.
example (R : Ω → ℝ) (d : ℝ) :
    winProb P (combined P R d 0) (mean P R + d) = 0 := by
  simp [winProb_combined_zero]

-- Above the original tail, strict improvement is precisely added interval mass.
example {R : Ω → ℝ} (hR : Measurable R) (d t : ℝ) {c : ℝ} (hc : 0 < c)
    (hd : (1 - c) * (t - mean P R) ≤ d) :
    winProb P R t < winProb P (combined P R d c) t ↔
      0 < P {ω | effectiveThreshold P R d c t < R ω ∧ R ω ≤ t} :=
  winProb_lt_combined_iff_interval_pos P hR d t hc hd

-- The combined application entry also exposes comparisons of downside losses.
example {X : Ω → ℝ} (hX : Integrable X P) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (k : ℕ) (t : ℝ) (hC : Integrable (fun ω => downside k t (contraction P X c ω)) P)
    (hL : Integrable (fun ω => downside k t (X ω)) P) :
    lowerPartialMoment P (contraction P X c) k t ≤ lowerPartialMoment P X k t :=
  contraction_lowerPartialMoment P hX hc0 hc1 k t hC hL
end

-- The actual two-point example includes a case in which the right endpoint matters.
#check WinningExamples.right_endpoint_creates_winners
#check WinningExamples.strict_parameter_margin_equal_win_probability
