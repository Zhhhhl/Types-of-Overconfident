import Overconfidence.Combination

/-!
# Strict wins and the effective threshold

Write `R` for the actual outcome or performance gap, `μ = E[R]` for its center,
`d` for mean bias, and `c` for the scale. A win is the event `R > t`.
The subjective outcome is `μ + d + c (R - μ)`. For positive `c`, solve this
inequality for `R` and compare the effective threshold with `t`.

The algebra and measure monotonicity apply to general measures and functions.
The probability interpretation uses a probability measure and measurable
events, or an almost everywhere measurable variable interpreted through its
law. The expectation interpretation of the center uses integrability.
For `0 ≤ c < 1` the model shrinks deviations, while the threshold inversion
applies to any positive scale. The zero-scale case is handled separately.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Overconfidence
variable {Ω : Type*} [MeasurableSpace Ω]

/-- [W1] Measure the strict upper event {R > t} in the extended nonnegative reals.
胜出事件使用严格门槛，等于门槛的结果不计入。 -/
def winProb (P : Measure Ω) (R : Ω → ℝ) (t : ℝ) : ℝ≥0∞ :=
  P {ω | t < R ω}

/-- [W2] Define the threshold s = μ + (t − μ − d)/c. The inversion uses c > 0. -/
def effectiveThreshold (P : Measure Ω) (R : Ω → ℝ) (d c t : ℝ) : ℝ :=
  mean P R + (t - mean P R - d) / c

/-- [W3] The win event is contained in the whole probability space, so its mass is at most one. -/
theorem winProb_le_one (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Ω → ℝ) (t : ℝ) : winProb P R t ≤ 1 := by
  exact prob_le_one

/-- [W4] A higher threshold gives a smaller win event and hence weakly lower mass. -/
theorem winProb_antitone (P : Measure Ω) (R : Ω → ℝ) :
    Antitone (winProb P R) := by
  intro s t hst
  exact measure_mono (fun _ h => lt_of_le_of_lt hst h)

/-- [W5] Solve the strict win inequality for R by dividing by the positive scale c.
除以正比例系数后，不等号方向保持，主观事件化为真实表现越过有效门槛。 -/
theorem combined_win_iff (P : Measure Ω) (R : Ω → ℝ)
    (d t : ℝ) {c : ℝ} (hc : 0 < c) (ω : Ω) :
    t < combined P R d c ω ↔ effectiveThreshold P R d c t < R ω := by
  unfold combined effectiveThreshold
  constructor
  · intro h
    have hmul : t - mean P R - d < (R ω - mean P R) * c := by
      nlinarith
    have hdiv := (div_lt_iff₀ hc).mpr hmul
    linarith
  · intro h
    have hdiv : (t - mean P R - d) / c < R ω - mean P R := by
      linarith
    have hmul := (div_lt_iff₀ hc).mp hdiv
    nlinarith

/-- [W6] Apply the pointwise win equivalence to identify the two events by extensionality. -/
theorem combined_win_event (P : Measure Ω) (R : Ω → ℝ)
    (d t : ℝ) {c : ℝ} (hc : 0 < c) :
    {ω | t < combined P R d c ω} =
      {ω | effectiveThreshold P R d c t < R ω} := by
  ext ω
  exact combined_win_iff P R d t hc ω

/-- [W7] Take the measure of the identified event to obtain the exact subjective tail mass. -/
theorem winProb_combined (P : Measure Ω) (R : Ω → ℝ)
    (d t : ℝ) {c : ℝ} (hc : 0 < c) :
    winProb P (combined P R d c) t =
      winProb P R (effectiveThreshold P R d c t) := by
  unfold winProb
  rw [combined_win_event P R d t hc]

/-- [W8] Subtract the actual threshold from s and combine the terms over denominator c. -/
theorem effectiveThreshold_sub (P : Measure Ω) (R : Ω → ℝ)
    (d c t : ℝ) (hc : c ≠ 0) :
    effectiveThreshold P R d c t - t =
      ((1 - c) * (t - mean P R) - d) / c := by
  unfold effectiveThreshold
  field_simp
  ring

/-- [W9] With c > 0, multiply the threshold comparison s ≤ t by c. This gives
the exact bias condition for the threshold ordering and a sufficient condition
for the corresponding weak probability ordering. -/
theorem effectiveThreshold_le_iff (P : Measure Ω) (R : Ω → ℝ)
    (d t : ℝ) {c : ℝ} (hc : 0 < c) :
    effectiveThreshold P R d c t ≤ t ↔
      (1 - c) * (t - mean P R) ≤ d := by
  unfold effectiveThreshold
  have heq : mean P R + (t - mean P R - d) / c ≤ t ↔
      (t - mean P R - d) / c ≤ t - mean P R := by
    constructor <;> intro h <;> linarith
  rw [heq, div_le_iff₀ hc]
  constructor <;> intro h <;> nlinarith

/-- [W10] Reverse the threshold comparison to obtain t ≤ s exactly when d ≤ (1 − c)(t − μ). -/
theorem le_effectiveThreshold_iff (P : Measure Ω) (R : Ω → ℝ)
    (d t : ℝ) {c : ℝ} (hc : 0 < c) :
    t ≤ effectiveThreshold P R d c t ↔
      d ≤ (1 - c) * (t - mean P R) := by
  unfold effectiveThreshold
  have heq : t ≤ mean P R + (t - mean P R - d) / c ↔
      t - mean P R ≤ (t - mean P R - d) / c := by
    constructor <;> intro h <;> linarith
  rw [heq, le_div_iff₀ hc]
  constructor <;> intro h <;> nlinarith

/-- [W11] Combine the two threshold comparisons to characterize s = t. -/
theorem effectiveThreshold_eq_iff (P : Measure Ω) (R : Ω → ℝ)
    (d t : ℝ) {c : ℝ} (hc : 0 < c) :
    effectiveThreshold P R d c t = t ↔
      d = (1 - c) * (t - mean P R) := by
  constructor
  · intro h
    exact le_antisymm ((le_effectiveThreshold_iff P R d t hc).mp h.ge)
      ((effectiveThreshold_le_iff P R d t hc).mp h.le)
  · intro h
    exact le_antisymm ((effectiveThreshold_le_iff P R d t hc).mpr h.ge)
      ((le_effectiveThreshold_iff P R d t hc).mpr h.le)

/-- [W12] Under the stated bias inequality, the effective threshold is lower or equal,
so the subjective win mass is weakly higher by event inclusion. -/
theorem winProb_le_combined_of_bias (P : Measure Ω) (R : Ω → ℝ)
    (d t : ℝ) {c : ℝ} (hc : 0 < c)
    (hd : (1 - c) * (t - mean P R) ≤ d) :
    winProb P R t ≤ winProb P (combined P R d c) t := by
  rw [winProb_combined P R d t hc]
  exact winProb_antitone P R ((effectiveThreshold_le_iff P R d t hc).mpr hd)

/-- [W13] Under the reverse bias inequality, the effective threshold is higher or equal,
so the subjective win mass is weakly lower by event inclusion. -/
theorem winProb_combined_le_of_bias (P : Measure Ω) (R : Ω → ℝ)
    (d t : ℝ) {c : ℝ} (hc : 0 < c)
    (hd : d ≤ (1 - c) * (t - mean P R)) :
    winProb P (combined P R d c) t ≤ winProb P R t := by
  rw [winProb_combined P R d t hc]
  exact winProb_antitone P R ((le_effectiveThreshold_iff P R d t hc).mpr hd)

/-- [W14] On the bias boundary s = t, the win events and their masses agree, including at atoms. -/
theorem winProb_combined_eq_of_bias (P : Measure Ω) (R : Ω → ℝ)
    (d t : ℝ) {c : ℝ} (hc : 0 < c)
    (hd : d = (1 - c) * (t - mean P R)) :
    winProb P (combined P R d c) t = winProb P R t := by
  rw [winProb_combined P R d t hc,
    (effectiveThreshold_eq_iff P R d t hc).mpr hd]

/-- [W15] Use the common-scale gap representation with relative bias a − b in the tail formula. -/
theorem winProb_combinedRelative (P : Measure Ω) (X B : Ω → ℝ)
    (a b t : ℝ) {c : ℝ} (hc : 0 < c) :
    winProb P (combinedRelative P X B a b c) t =
      winProb P (relative X B)
        (mean P (relative X B) + (t - mean P (relative X B) - (a - b)) / c) := by
  exact winProb_combined P (relative X B) (a - b) t hc

/-- [W16] A relative bias a − b ≥ (1 − c)(t − E[X − B]) gives a weakly higher subjective win mass. -/
theorem winProb_le_combinedRelative (P : Measure Ω) (X B : Ω → ℝ)
    (a b t : ℝ) {c : ℝ} (hc : 0 < c)
    (hab : (1 - c) * (t - mean P (relative X B)) ≤ a - b) :
    winProb P (relative X B) t ≤ winProb P (combinedRelative P X B a b c) t := by
  exact winProb_le_combined_of_bias P (relative X B) (a - b) t hc hab

/-- [W17] A relative bias a − b ≤ (1 − c)(t − E[X − B]) gives a weakly lower subjective win mass. -/
theorem winProb_combinedRelative_le (P : Measure Ω) (X B : Ω → ℝ)
    (a b t : ℝ) {c : ℝ} (hc : 0 < c)
    (hab : a - b ≤ (1 - c) * (t - mean P (relative X B))) :
    winProb P (combinedRelative P X B a b c) t ≤ winProb P (relative X B) t := by
  exact winProb_combined_le_of_bias P (relative X B) (a - b) t hc hab

/-- [W18] For zero bias and 0 < c ≤ 1, a threshold at or below the mean gives
a weak increase in win mass under contraction. -/
theorem winProb_le_precision_of_mean_ge (P : Measure Ω) (R : Ω → ℝ)
    (t : ℝ) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hμ : t ≤ mean P R) :
    winProb P R t ≤ winProb P (combined P R 0 c) t := by
  apply winProb_le_combined_of_bias P R 0 t hc
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc1) (sub_nonpos.mpr hμ)

/-- [W19] For zero bias and 0 < c ≤ 1, a threshold at or above the mean gives
a weak decrease in win mass under contraction. -/
theorem winProb_precision_le_of_mean_le (P : Measure Ω) (R : Ω → ℝ)
    (t : ℝ) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hμ : mean P R ≤ t) :
    winProb P (combined P R 0 c) t ≤ winProb P R t := by
  apply winProb_combined_le_of_bias P R 0 t hc
  exact mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hμ)

/-- [W20] With zero bias and a positive scale, a threshold equal to the mean is fixed by the inversion. -/
theorem winProb_precision_at_mean (P : Measure Ω) (R : Ω → ℝ)
    {c : ℝ} (hc : 0 < c) :
    winProb P (combined P R 0 c) (mean P R) = winProb P R (mean P R) := by
  apply winProb_combined_eq_of_bias P R 0 (mean P R) hc
  simp

/-- [W21] With unit scale, shift the win threshold by −d. -/
theorem winProb_combined_one (P : Measure Ω) (R : Ω → ℝ) (d t : ℝ) :
    winProb P (combined P R d 1) t = winProb P R (t - d) := by
  rw [winProb_combined P R d t (by norm_num : (0 : ℝ) < 1)]
  congr 1
  unfold effectiveThreshold
  simp
  ring

/-- [W22] With zero scale, test whether the constant μ + d strictly exceeds t. The event
has mass one if it does and zero otherwise under a probability measure.
零比例时主观分布退化，中心等于门槛时胜率为零。 -/
theorem winProb_combined_zero (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Ω → ℝ) (d t : ℝ) :
    winProb P (combined P R d 0) t = if t < mean P R + d then 1 else 0 := by
  by_cases h : t < mean P R + d
  · simp [winProb, combined, h]
  · simp [winProb, combined, h]

/-- [W23] A larger bias raises the transformed outcome pointwise for any fixed real scale. -/
theorem winProb_combined_mono_bias (P : Measure Ω) (R : Ω → ℝ)
    (c t : ℝ) {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂) :
    winProb P (combined P R d₁ c) t ≤ winProb P (combined P R d₂ c) t := by
  apply measure_mono
  intro ω hω
  change t < mean P R + d₁ + c * (R ω - mean P R) at hω
  change t < mean P R + d₂ + c * (R ω - mean P R)
  linarith

/-- [W24] If μ + d ≤ t, the numerator t − μ − d is nonnegative, so increasing the
positive scale weakly lowers the effective threshold. -/
theorem effectiveThreshold_antitone_scale_of_mean_le
    (P : Measure Ω) (R : Ω → ℝ) (d t : ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) (hμ : mean P R + d ≤ t) :
    effectiveThreshold P R d c₂ t ≤ effectiveThreshold P R d c₁ t := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc
  unfold effectiveThreshold
  apply add_le_add le_rfl
  apply (div_le_div_iff₀ hc₂ hc₁).mpr
  have hprod := mul_nonneg (show 0 ≤ t - mean P R - d by linarith)
    (sub_nonneg.mpr hc)
  nlinarith

/-- [W25] If t ≤ μ + d, the numerator t − μ − d is nonpositive, so increasing the
positive scale weakly raises the effective threshold. -/
theorem effectiveThreshold_monotone_scale_of_mean_ge
    (P : Measure Ω) (R : Ω → ℝ) (d t : ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) (hμ : t ≤ mean P R + d) :
    effectiveThreshold P R d c₁ t ≤ effectiveThreshold P R d c₂ t := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc
  unfold effectiveThreshold
  apply add_le_add le_rfl
  apply (div_le_div_iff₀ hc₁ hc₂).mpr
  have hprod := mul_nonpos_of_nonpos_of_nonneg
    (show t - mean P R - d ≤ 0 by linarith) (sub_nonneg.mpr hc)
  nlinarith

/-- [W26] At a threshold at or above the subjective center, a larger positive scale weakly
lowers the effective threshold and weakly increases the win mass. -/
theorem winProb_combined_monotone_scale_of_mean_le
    (P : Measure Ω) (R : Ω → ℝ) (d t : ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) (hμ : mean P R + d ≤ t) :
    winProb P (combined P R d c₁) t ≤ winProb P (combined P R d c₂) t := by
  rw [winProb_combined P R d t hc₁,
    winProb_combined P R d t (lt_of_lt_of_le hc₁ hc)]
  exact winProb_antitone P R
    (effectiveThreshold_antitone_scale_of_mean_le P R d t hc₁ hc hμ)

/-- [W27] At a threshold at or below the subjective center, a larger positive scale weakly
raises the effective threshold and weakly decreases the win mass. -/
theorem winProb_combined_antitone_scale_of_mean_ge
    (P : Measure Ω) (R : Ω → ℝ) (d t : ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) (hμ : t ≤ mean P R + d) :
    winProb P (combined P R d c₂) t ≤ winProb P (combined P R d c₁) t := by
  rw [winProb_combined P R d t hc₁,
    winProb_combined P R d t (lt_of_lt_of_le hc₁ hc)]
  exact winProb_antitone P R
    (effectiveThreshold_monotone_scale_of_mean_ge P R d t hc₁ hc hμ)

/-- [W28] Increasing the own bias raises a − b and therefore weakly increases the subjective win mass. -/
theorem winProb_combinedRelative_monotone_self_bias
    (P : Measure Ω) (X B : Ω → ℝ) (b c t : ℝ)
    {a₁ a₂ : ℝ} (ha : a₁ ≤ a₂) :
    winProb P (combinedRelative P X B a₁ b c) t ≤
      winProb P (combinedRelative P X B a₂ b c) t := by
  exact winProb_combined_mono_bias P (relative X B) c t (sub_le_sub_right ha b)

/-- [W29] Increasing the reference bias lowers a − b and therefore weakly decreases the subjective win mass. -/
theorem winProb_combinedRelative_antitone_other_bias
    (P : Measure Ω) (X B : Ω → ℝ) (a c t : ℝ)
    {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) :
    winProb P (combinedRelative P X B a b₂ c) t ≤
      winProb P (combinedRelative P X B a b₁ c) t := by
  exact winProb_combined_mono_bias P (relative X B) c t (sub_le_sub_left hb a)

/-- [W30] Solve the weak lower-event inequality to obtain the exact CDF transform F_R̂(t) = F_R(s).
An atom at s is included by both weak inequalities. -/
theorem cdf_combined (P : Measure Ω) (R : Ω → ℝ)
    (d t : ℝ) {c : ℝ} (hc : 0 < c) :
    cdf P (combined P R d c) t = cdf P R (effectiveThreshold P R d c t) := by
  unfold cdf
  congr 1
  ext ω
  change combined P R d c ω ≤ t ↔ R ω ≤ effectiveThreshold P R d c t
  simpa only [not_lt] using not_congr (combined_win_iff P R d t hc ω)

end Overconfidence
