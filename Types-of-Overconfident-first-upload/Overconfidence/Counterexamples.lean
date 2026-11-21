import Overconfidence.Basic

/-!
# Counterexamples for moment and stochastic-order comparisons

All examples use the two-point probability measure `P = (1/4) δ₀ + (3/4) δ₁`.
Direct computation expresses the integrals and threshold masses as weighted
sums. The examples exhibit crossing CDFs under a mean-preserving contraction,
and failure of increasing-concave dominance in both directions under equal
means and unequal variances.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Overconfidence.Counterexamples

/-- [C0] Put mass `1/4` at zero and `3/4` at one using scaled Dirac measures. -/
def P : Measure ℝ := (1 / 4 : ℝ≥0∞) • Measure.dirac 0 +
  (3 / 4 : ℝ≥0∞) • Measure.dirac 1

/-- Normalize the two weights in the extended nonnegative reals. -/
private theorem weights_sum : (1 / 4 : ℝ≥0∞) + 3 / 4 = 1 := by
  calc
    (1 / 4 : ℝ≥0∞) + 3 / 4 = (1 + 3) / 4 := ENNReal.div_add_div_same
    _ = 4 / 4 := by norm_num
    _ = 1 := ENNReal.div_self (by norm_num) (by norm_num)

/-- Record the same normalization in reciprocal form for simplification. -/
private theorem weights_sum_normalized : (4 : ℝ≥0∞)⁻¹ + 3 / 4 = 1 := by
  simpa only [one_div] using weights_sum

/-- Evaluate the total mass using the unit mass of each Dirac measure. -/
instance : IsProbabilityMeasure P := by
  constructor
  simpa [P, Measure.add_apply, Measure.smul_apply] using weights_sum

/-- Every real-valued function is integrable under this two-point measure.
Integrability under each Dirac measure survives finite scaling and addition. -/
theorem integrable_P (f : ℝ → ℝ) : Integrable f P := by
  apply Integrable.add_measure
  · exact (integrable_dirac (by simp)).smul_measure
      (ENNReal.div_ne_top (by norm_num) (by norm_num))
  · exact (integrable_dirac (by simp)).smul_measure
      (ENNReal.div_ne_top (by norm_num) (by norm_num))

/-- [C1] Integrate against each scaled Dirac measure and add the resulting
weighted evaluations `f(0)/4 + 3 f(1)/4`. -/
theorem integral_P (f : ℝ → ℝ) :
    (∫ ω, f ω ∂P) = (1 / 4 : ℝ) * f 0 + (3 / 4 : ℝ) * f 1 := by
  rw [P, integral_add_measure]
  · simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
    norm_num
  · exact (integrable_dirac (by simp)).smul_measure
      (ENNReal.div_ne_top (by norm_num) (by norm_num))
  · exact (integrable_dirac (by simp)).smul_measure
      (ENNReal.div_ne_top (by norm_num) (by norm_num))

/-- [C2] The CDF is the weighted sum of the two lower-threshold indicators.
Split on the two possible atom memberships in the closed event. -/
theorem cdf_P (X : ℝ → ℝ) (t : ℝ) :
    cdf P X t = (1 / 4 : ℝ≥0∞) * (if X 0 ≤ t then 1 else 0) +
      (3 / 4 : ℝ≥0∞) * (if X 1 ≤ t then 1 else 0) := by
  by_cases h0 : X 0 ≤ t <;> by_cases h1 : X 1 ≤ t <;>
    simp [cdf, P, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply,
      Set.indicator, h0, h1]

/-- [C3] The capped utility `u_t(x) = min(x, t)` is increasing and concave.
Its monotonicity comes from the minimum with a constant, and its concavity
from the pointwise infimum of two concave functions. -/
theorem capped_utility (t : ℝ) :
    Monotone (fun x : ℝ => min x t) ∧
      ConcaveOn ℝ univ (fun x : ℝ => min x t) := by
  constructor
  · intro a b hab
    exact min_le_min_right t hab
  · exact (concaveOn_id convex_univ).inf (concaveOn_const t convex_univ)

/-- Constant zero serves as the benchmark. -/
def zero : ℝ → ℝ := fun _ => 0

/-- [C4] This belief takes the values `-1` and `1` with respective
probabilities `1/4` and `3/4`. -/
def optimistic : ℝ → ℝ := fun ω => 2 * ω - 1

/-- Compute the optimistic mean by the weighted evaluation formula. -/
theorem optimistic_mean : mean P optimistic = 1 / 2 := by
  rw [mean, integral_P]
  norm_num [optimistic]

/-- Both atom evaluations of the zero benchmark vanish. -/
theorem zero_mean : mean P zero = 0 := by
  rw [mean, integral_P]
  norm_num [zero]

/-- [C5] The belief mean `1/2` exceeds the benchmark mean `0`.
Together with two-point integrability, this gives mean overestimation. -/
theorem optimistic_overestimation : Overestimation P zero optimistic := by
  refine ⟨integrable_P _, integrable_P _, ?_⟩
  rw [zero_mean, optimistic_mean]
  norm_num

/-- [C6] At threshold `-1/2`, the belief CDF is `1/4` and the benchmark
CDF is `0`. This violates the required ordering for belief dominance. -/
theorem optimistic_not_fsd : ¬ FSD P zero optimistic := by
  intro h
  have h' := h (-1 / 2)
  norm_num [cdf_P, optimistic, zero, weights_sum_normalized] at h'

/-- [C7] At threshold `1/2`, the benchmark CDF is `1` and the belief
CDF is `1/4`. This refutes dominance in the reverse direction. -/
theorem optimistic_not_fsd_reverse : ¬ FSD P optimistic zero := by
  intro h
  have h' := h (1 / 2)
  norm_num [cdf_P, optimistic, zero, weights_sum_normalized] at h'

/-- [C8] The increasing-concave test `u(x) = min(x, 0)` gives expected
utility `0` for the benchmark and `-1/4` for the belief. Thus the belief
with higher mean fails to dominate the benchmark in SSD. -/
theorem optimistic_not_ssd : ¬ SSD P zero optimistic := by
  intro h
  have h' := h (fun x => min x 0) (capped_utility 0) (integrable_P _) (integrable_P _)
  rw [integral_P, integral_P] at h'
  norm_num [optimistic, zero] at h'

/-- [C9] The identity is an eligible increasing-concave test. Its expectation
is larger for the belief, which refutes dominance by the benchmark. -/
theorem optimistic_not_ssd_reverse : ¬ SSD P optimistic zero := by
  intro h
  have h' := h id ⟨monotone_id, concaveOn_id convex_univ⟩
    (integrable_P _) (integrable_P _)
  rw [integral_P, integral_P] at h'
  norm_num [optimistic, zero] at h'

/-- [C10] The dispersed benchmark takes the values `-3` and `1` at the
two atoms. Its mean is `0` and its variance is `3`. -/
def dispersed : ℝ → ℝ := fun ω => 4 * ω - 3

/-- The weighted atom values `-3` and `1` cancel. -/
theorem dispersed_mean : mean P dispersed = 0 := by
  rw [mean, integral_P]
  norm_num [dispersed]

/-- Square the atom values around mean zero and apply the weighted sum formula. -/
theorem dispersed_variance : variance P dispersed = 3 := by
  rw [variance, dispersed_mean, integral_P]
  norm_num [dispersed]

/-- Collapsing the dispersed benchmark to its mean reduces the variance
from `3` to `0`. The finite two-point calculation verifies `Overprecision`. -/
theorem contraction_overprecision : Overprecision P dispersed zero := by
  refine ⟨integrable_P _, integrable_P _, integrable_P _, integrable_P _, ?_, ?_⟩
  · rw [zero_mean, dispersed_mean]
  · rw [dispersed_variance, variance, zero_mean, integral_P]
    norm_num [zero]

/-- [C11] At threshold `0`, the closed CDF of the contraction is `1`,
above the original CDF `1/4`. This refutes dominance by the contraction.

中文：收缩后集中于均值 `0`。由于 CDF 包含阈值，收缩后的 CDF 在 `0` 处为 `1`，
大于原变量在该点的 CDF。 -/
theorem contraction_not_fsd : ¬ FSD P dispersed zero := by
  intro h
  have h' := h 0
  norm_num [cdf_P, dispersed, zero, weights_sum_normalized] at h'

/-- [C12] At threshold `-1`, the original CDF is `1/4`, above the
contraction's CDF `0`. This refutes dominance by the original variable. -/
theorem contraction_not_fsd_reverse : ¬ FSD P zero dispersed := by
  intro h
  have h' := h (-1)
  norm_num [cdf_P, dispersed, zero, weights_sum_normalized] at h'

/-- [C13] This belief takes the values `2` and `-2/3` with probabilities
`1/4` and `3/4`. The centered value at the first atom changes from
`-3` to `2`. Nonnegative rescaling preserves the weak sign of a deviation. -/
def lowerVariance : ℝ → ℝ := fun ω => 2 - (8 / 3) * ω

/-- The weighted atom values `2` and `-2/3` give mean zero. -/
theorem lowerVariance_mean : mean P lowerVariance = 0 := by
  rw [mean, integral_P]
  norm_num [lowerVariance]

/-- The weighted squares around mean zero give variance `4/3`. -/
theorem lowerVariance_variance : variance P lowerVariance = 4 / 3 := by
  rw [variance, lowerVariance_mean, integral_P]
  norm_num [lowerVariance]

/-- [C14] Use two-point integrability, equal means, and the strict variance
inequality `4/3 < 3` to verify `Overprecision` for this belief. -/
theorem lowerVariance_overprecision : Overprecision P dispersed lowerVariance := by
  refine ⟨integrable_P _, integrable_P _, integrable_P _, integrable_P _, ?_, ?_⟩
  · rw [lowerVariance_mean, dispersed_mean]
  · rw [lowerVariance_variance, dispersed_variance]
    norm_num

/-- [C15] The test `u(x) = min(x, 1)` gives expected utility `0` for
the benchmark and `-1/4` for the lower-variance belief. This refutes SSD
by the belief despite equality of means and strictly smaller variance.

中文：同均值、严格较小方差仍不足以保证信念分布的递增凹效用占优。
此处反例使用的截顶凹效用为 `min(x, 1)`。 -/
theorem lowerVariance_not_ssd : ¬ SSD P dispersed lowerVariance := by
  intro h
  have h' := h (fun x => min x 1) (capped_utility 1) (integrable_P _) (integrable_P _)
  rw [integral_P, integral_P] at h'
  norm_num [dispersed, lowerVariance] at h'

/-- [C16] The test `u(x) = min(x, -1)` gives expected utility `-1` for
the belief and `-3/2` for the benchmark. This refutes SSD in the reverse
direction using the same two distributions. -/
theorem lowerVariance_not_ssd_reverse : ¬ SSD P lowerVariance dispersed := by
  intro h
  have h' := h (fun x => min x (-1)) (capped_utility (-1))
    (integrable_P _) (integrable_P _)
  rw [integral_P, integral_P] at h'
  norm_num [dispersed, lowerVariance] at h'

end Overconfidence.Counterexamples
