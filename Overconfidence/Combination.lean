import Overconfidence.Estimation
import Overconfidence.Placement
import Overconfidence.Precision

/-!
# Combining a mean bias with a change in dispersion

The subjective outcome is `E[X] + a + c (X - E[X])`. The parameter `a` shifts
the mean and `c` scales centered deviations. With a common `c` for own and
reference outcomes, the subjective gap inherits the same scale and mean bias
`a - b`. The common scale is a model assumption.
组合相对模型假设双方使用同一收缩系数；相对均值偏差为 `a - b`。
-/
noncomputable section
open MeasureTheory Set Filter
namespace Overconfidence
variable {Ω : Type*} [MeasurableSpace Ω]

/-- [M1] Shift the center by a and multiply each centered deviation by c. -/
def combined (P : Measure Ω) (X : Ω → ℝ) (a c : ℝ) : Ω → ℝ :=
  fun ω => mean P X + a + c * (X ω - mean P X)

/-- [M2] Apply the combined transformation to the actual gap with bias a − b. -/
def combinedRelative (P : Measure Ω) (X B : Ω → ℝ) (a b c : ℝ) : Ω → ℝ :=
  combined P (relative X B) (a - b) c

/-- [M3] Rewrite the combined outcome as the mean-preserving transformation followed by a shift. -/
theorem combined_eq_shift_contraction (P : Measure Ω) (X : Ω → ℝ) (a c : ℝ) :
    combined P X a c = shift (contraction P X c) a := by
  funext ω
  simp only [combined, shift, contraction]
  ring

/-- [M4] At c = 1 the centered-deviation formula simplifies to X + a. -/
theorem combined_one (P : Measure Ω) (X : Ω → ℝ) (a : ℝ) :
    combined P X a 1 = shift X a := by
  funext ω
  simp only [combined, shift, one_mul]
  ring

/-- [M5] At c = 0 the subjective outcome is the constant E[X] + a. -/
theorem combined_zero (P : Measure Ω) (X : Ω → ℝ) (a : ℝ) :
    combined P X a 0 = fun _ => mean P X + a := by
  funext ω
  simp [combined]

/-- [M6] Apply integrability preservation first to the affine rescaling, then to the shift. -/
theorem integrable_combined (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (a c : ℝ) :
    Integrable (combined P X a c) P := by
  rw [combined_eq_shift_contraction]
  exact integrable_shift P (integrable_contraction P hX c) a

/-- [M7] Combine preservation of the original mean with the additive shift formula. -/
theorem mean_combined (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (a c : ℝ) :
    mean P (combined P X a c) = mean P X + a := by
  rw [combined_eq_shift_contraction, mean_shift P (integrable_contraction P hX c),
    mean_contraction P hX]

/-- [M8] Centering removes a and squares the scale c, giving Var(X̂) = c² Var(X).
The probabilistic interpretation uses finite centered second moments. -/
theorem variance_combined (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (a c : ℝ) :
    variance P (combined P X a c) = c ^ 2 * variance P X := by
  rw [combined_eq_shift_contraction, variance_shift P (integrable_contraction P hX c),
    variance_contraction P hX]

/-- [M9] The mean difference equals a for any c, giving overestimation exactly when a > 0. -/
theorem overestimation_combined_iff (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (a c : ℝ) :
    Overestimation P X (combined P X a c) ↔ 0 < a := by
  unfold Overestimation
  rw [mean_combined P hX]
  constructor
  · rintro ⟨_, _, h⟩
    linarith
  · intro h
    exact ⟨hX, integrable_combined P hX a c, by linarith⟩

/-- [M10] Use integral subtraction for integrable own and reference outcomes, allowing dependence. -/
theorem mean_relative (P : Measure Ω) {X B : Ω → ℝ}
    (hX : Integrable X P) (hB : Integrable B P) :
    mean P (relative X B) = mean P X - mean P B := by
  simpa only [mean, relative, Pi.sub_apply] using integral_sub hX hB

/-- [M11] With a common scale c, subtract the two transformed outcomes and use
E[X − B] = E[X] − E[B] to obtain the combined relative transformation.
共同的 c 使两个中心化项可以合并为相对表现的中心化项。 -/
theorem relative_combined (P : Measure Ω) {X B : Ω → ℝ}
    (hX : Integrable X P) (hB : Integrable B P) (a b c : ℝ) :
    relative (combined P X a c) (combined P B b c) =
      combinedRelative P X B a b c := by
  funext ω
  change combined P X a c ω - combined P B b c ω =
    mean P (relative X B) + (a - b) +
      c * (relative X B ω - mean P (relative X B))
  rw [mean_relative P hX hB]
  simp only [combined, relative]
  ring

/-- [M12] Apply the combined mean formula to the integrable gap and bias a − b. -/
theorem mean_combinedRelative (P : Measure Ω) [IsProbabilityMeasure P]
    {X B : Ω → ℝ} (hX : Integrable X P) (hB : Integrable B P) (a b c : ℝ) :
    mean P (combinedRelative P X B a b c) = mean P (relative X B) + (a - b) :=
  mean_combined P (hX.sub hB) (a - b) c

/-- [M13] Apply the centered-square identity to the gap under a common c. The variance
interpretation uses a finite centered second moment of the gap and permits dependence. -/
theorem variance_combinedRelative (P : Measure Ω) [IsProbabilityMeasure P]
    {X B : Ω → ℝ} (hX : Integrable X P) (hB : Integrable B P) (a b c : ℝ) :
    variance P (combinedRelative P X B a b c) = c ^ 2 * variance P (relative X B) :=
  variance_combined P (hX.sub hB) (a - b) c

/-- [M14] Subtract the actual mean gap from the subjective mean gap to obtain the criterion a > b. -/
theorem overplacement_combined_iff (P : Measure Ω) [IsProbabilityMeasure P]
    {X B : Ω → ℝ} (hX : Integrable X P) (hB : Integrable B P) (a b c : ℝ) :
    Overplacement P X B (combined P X a c) (combined P B b c) ↔ b < a := by
  unfold Overplacement
  rw [relative_combined P hX hB]
  change Overestimation P (relative X B) (combined P (relative X B) (a-b) c) ↔ b<a
  rw [overestimation_combined_iff P (X := relative X B) (hX.sub hB)]
  exact sub_pos

/-- [M15] For a ≥ 0 and 0 ≤ c ≤ 1, compare increasing concave utilities using concavity
along the segment from the mean to X, monotonicity under the upward shift, and
concave Jensen at the mean. -/
theorem combined_ssd (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) {a c : ℝ}
    (ha : 0 ≤ a) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    SSD P X (combined P X a c) := by
  intro u hu huX huY
  have hJ : (∫ ω, u (X ω) ∂P) ≤ u (mean P X) :=
    hu.2.le_map_integral (hu.2.continuousOn isOpen_univ) isClosed_univ
      (Filter.Eventually.of_forall (fun _ => mem_univ _)) hX huX
  have hp : ∀ ω, (1-c)*u (mean P X)+c*u (X ω) ≤ u (combined P X a c ω) := by
    intro ω
    have hconc := hu.2.2 (mem_univ (mean P X)) (mem_univ (X ω))
      (sub_nonneg.mpr hc1) hc0 (by ring : 1-c+c=1)
    simp only [smul_eq_mul] at hconc
    apply le_trans hconc
    apply hu.1
    dsimp [combined]
    nlinarith
  have hi := integral_mono
    ((integrable_const ((1-c)*u (mean P X))).add (huX.const_mul c)) huY hp
  change (∫ ω, (1-c)*u (mean P X)+c*u (X ω) ∂P) ≤
    ∫ ω, u (combined P X a c ω) ∂P at hi
  rw [integral_add (f := fun _ : Ω => (1-c)*u (mean P X))
    (g := fun ω => c*u (X ω)) (integrable_const _) (huX.const_mul c)] at hi
  simp only [integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hi
  have hw := mul_le_mul_of_nonneg_left hJ (sub_nonneg.mpr hc1)
  linarith

/-- [M16] Specialize the SSD comparison to the gap and nonnegative relative bias a − b. -/
theorem combinedRelative_ssd (P : Measure Ω) [IsProbabilityMeasure P]
    {X B : Ω → ℝ} (hX : Integrable X P) (hB : Integrable B P) {a b c : ℝ}
    (hab : b ≤ a) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    SSD P (relative X B) (combinedRelative P X B a b c) :=
  combined_ssd P (hX.sub hB) (sub_nonneg.mpr hab) hc0 hc1

/-- [M17] For c ≤ 1, an almost-sure upper bound h and a ≥ (1 − c)(h − μ) imply
that the subjective outcome is at least the actual outcome almost surely, giving FSD. -/
theorem combined_fsd_of_upper_bound (P : Measure Ω) (X : Ω → ℝ) {a c h : ℝ}
    (hc1 : c ≤ 1) (hX : ∀ᵐ ω ∂P, X ω ≤ h)
    (ha : (1-c)*(h-mean P X) ≤ a) : FSD P X (combined P X a c) := by
  apply fsd_of_ae_le
  filter_upwards [hX] with ω hω
  have hm := mul_le_mul_of_nonneg_left (sub_le_sub_right hω (mean P X))
    (sub_nonneg.mpr hc1)
  dsimp [combined]
  nlinarith

end Overconfidence
