import Overconfidence.Basic

/-!
# Overestimation by a location shift

The mean-based predicate is satisfied by a positive shift. For dominance, the proof
uses the stronger location model to order the two outcomes state by state.
The shift leaves all centered deviations unchanged.
-/
noncomputable section
open MeasureTheory Set Filter
namespace Overconfidence
variable {Ω : Type*} [MeasurableSpace Ω]

/-- [E1] The location model adds the same constant `a` to every realized outcome. -/
def shift (X : Ω → ℝ) (a : ℝ) : Ω → ℝ := fun ω => X ω + a

/-- [E2] The sum of an integrable variable and an integrable constant is integrable. -/
theorem integrable_shift (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (a : ℝ) : Integrable (shift X a) P :=
  hX.add (integrable_const a)

/-- [E3] Linearity of expectation gives E[X + a] = E[X] + a under a probability measure. -/
theorem mean_shift (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (a : ℝ) :
    mean P (shift X a) = mean P X + a := by
  simp only [mean, shift, integral_add hX (integrable_const a), integral_const,
    probReal_univ, smul_eq_mul, one_mul]

/-- [E4] The shift meets the mean-based overestimation predicate exactly when a > 0. -/
theorem overestimation_shift_iff (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (a : ℝ) :
    Overestimation P X (shift X a) ↔ 0 < a := by
  simp only [Overestimation, mean_shift P hX a]
  constructor
  · rintro ⟨_, _, h⟩
    linarith
  · intro h
    exact ⟨hX, integrable_shift P hX a, by linarith⟩

/-- [E5] Centering cancels the common shift, so the centered-square integral is unchanged.
With an integrable centered square this is invariance of finite variance. -/
theorem variance_shift (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (a : ℝ) :
    variance P (shift X a) = variance P X := by
  unfold variance
  rw [mean_shift P hX a]
  congr 1
  funext ω
  simp only [shift]
  congr 1
  ring

/-- [E6] Translate the event X + a ≤ t to X ≤ t − a to obtain the CDF identity. -/
theorem cdf_shift (P : Measure Ω) (X : Ω → ℝ) (a t : ℝ) :
    cdf P (shift X a) t = cdf P X (t - a) := by
  unfold cdf
  congr 1
  ext ω
  simp only [mem_preimage, mem_Iic, shift]
  constructor <;> intro h <;> linarith

/-- [E7] For a ≥ 0 the pointwise order X ≤ X + a gives weak first-order dominance. -/
theorem shift_fsd (P : Measure Ω) (X : Ω → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    FSD P X (shift X a) := by
  apply fsd_of_ae_le
  exact Filter.Eventually.of_forall (fun ω => by dsimp [shift]; linarith)

/-- [E8] Apply each increasing utility to the pointwise order and integrate. -/
theorem shift_utilityLE (P : Measure Ω) (X : Ω → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    UtilityLE P Monotone X (shift X a) := by
  apply utilityLE_of_ae_le
  exact Filter.Eventually.of_forall (fun ω => by dsimp [shift]; linarith)

/-- [E9] Increasing concave utilities are among the increasing utilities tested by the shift. -/
theorem shift_ssd (P : Measure Ω) (X : Ω → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    SSD P X (shift X a) := by
  apply ssd_of_ae_le
  exact Filter.Eventually.of_forall (fun ω => by dsimp [shift]; linarith)

/-- [E10] An almost surely nonnegative random increment also yields FSD by ordered coupling.
The comparison permits dependence between the increment and the outcome. -/
theorem nonnegative_bias_fsd (P : Measure Ω) (X D : Ω → ℝ)
    (hD : 0 ≤ᵐ[P] D) : FSD P X (fun ω => X ω + D ω) := by
  apply fsd_of_ae_le
  filter_upwards [hD] with ω hω
  exact le_add_of_nonneg_right hω

/-- [E11] Order the two shifts pointwise by the inequality a ≤ b. -/
theorem shift_fsd_mono (P : Measure Ω) (X : Ω → ℝ) {a b : ℝ} (hab : a ≤ b) :
    FSD P (shift X a) (shift X b) := by
  apply fsd_of_ae_le
  exact Filter.Eventually.of_forall (fun ω => by dsimp [shift]; linarith)

end Overconfidence
