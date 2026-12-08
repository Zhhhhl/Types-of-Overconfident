import Overconfidence.Basic

/-!
# Overplacement in the performance gap and in the reference percentile

For outcomes `X` and `B` on the same space, the additive biases `a` and `b`
move the relative gap by `a - b`. Dependence between the outcomes is allowed.
The percentile model compares scores computed from a reference CDF. The closed
reference event `B ≤ t` includes ties. Each dominance statement compares two gaps
or two percentiles of the same type.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Overconfidence

variable {Ω : Type*}

/-- [L1] The perceived gap subtracts the shifted reference outcome from the shifted own outcome. -/
def perceivedGap (X B : Ω → ℝ) (a b : ℝ) : Ω → ℝ :=
  relative (fun ω => X ω + a) (fun ω => B ω + b)

/-- [L2] Rearrange (X + a) − (B + b) as (X − B) + (a − b) state by state. -/
theorem perceivedGap_eq (X B : Ω → ℝ) (a b : ℝ) :
    perceivedGap X B a b = fun ω => relative X B ω + (a - b) := by
  funext ω
  simp only [perceivedGap, relative]
  ring

/-- [L3] Equal biases cancel in the perceived gap in every state. -/
theorem perceivedGap_same_shift (X B : Ω → ℝ) (a : ℝ) :
    perceivedGap X B a a = relative X B := by
  rw [perceivedGap_eq]
  simp

variable [MeasurableSpace Ω]

/-- [L4] Integrate the gap identity to obtain E[R̂] = E[R] + a − b. -/
theorem mean_perceivedGap (P : Measure Ω) [IsProbabilityMeasure P]
    {X B : Ω → ℝ} (hX : Integrable X P) (hB : Integrable B P) (a b : ℝ) :
    mean P (perceivedGap X B a b) = mean P (relative X B) + (a - b) := by
  rw [perceivedGap_eq]
  simpa only [mean, relative, Pi.sub_apply, integral_const, probReal_univ,
    smul_eq_mul, one_mul] using integral_add (hX.sub hB) (integrable_const (a - b))

/-- [L5] The mean-based overplacement predicate in the additive model is equivalent to a > b. -/
theorem overplacement_iff (P : Measure Ω) [IsProbabilityMeasure P]
    {X B : Ω → ℝ} (hX : Integrable X P) (hB : Integrable B P) (a b : ℝ) :
    Overplacement P X B (fun ω => X ω + a) (fun ω => B ω + b) ↔ b < a := by
  have hR : Integrable (relative X B) P := hX.sub hB
  have hG : Integrable (perceivedGap X B a b) P := by
    rw [perceivedGap_eq]
    exact hR.add (integrable_const (a - b))
  change (Integrable (relative X B) P ∧ Integrable (perceivedGap X B a b) P ∧
    mean P (relative X B) < mean P (perceivedGap X B a b)) ↔ b < a
  rw [mean_perceivedGap P hX hB a b]
  constructor
  · intro h
    linarith [h.2.2]
  · intro h
    exact ⟨hR, hG, by linarith⟩

/-- [L6] Recenter the threshold by a − b to obtain F_R̂(t) = F_R(t − (a − b)). -/
theorem cdf_perceivedGap (P : Measure Ω) (X B : Ω → ℝ) (a b t : ℝ) :
    cdf P (perceivedGap X B a b) t = cdf P (relative X B) (t - (a - b)) := by
  rw [perceivedGap_eq]
  unfold cdf
  congr 1
  ext ω
  simp only [mem_preimage, mem_Iic]
  constructor <;> intro h <;> linarith

/-- [L7] When a ≥ b, the perceived gap is pointwise at least the actual gap, giving FSD. -/
theorem placement_fsd (P : Measure Ω) (X B : Ω → ℝ) {a b : ℝ} (hab : b ≤ a) :
    FSD P (relative X B) (perceivedGap X B a b) := by
  apply fsd_of_ae_le
  rw [perceivedGap_eq]
  exact Filter.Eventually.of_forall (fun ω => by dsimp; linarith)

/-- [L8] The same pointwise inequality implies the increasing-concave utility comparison. -/
theorem placement_ssd (P : Measure Ω) (X B : Ω → ℝ) {a b : ℝ} (hab : b ≤ a) :
    SSD P (relative X B) (perceivedGap X B a b) := by
  apply ssd_of_ae_le
  rw [perceivedGap_eq]
  exact Filter.Eventually.of_forall (fun ω => by dsimp; linarith)

/-- [L9] When a ≤ b, the actual gap is pointwise at least the perceived gap, giving reverse FSD. -/
theorem placement_fsd_reverse (P : Measure Ω) (X B : Ω → ℝ)
    {a b : ℝ} (hab : a ≤ b) :
    FSD P (perceivedGap X B a b) (relative X B) := by
  apply fsd_of_ae_le
  rw [perceivedGap_eq]
  exact Filter.Eventually.of_forall (fun ω => by dsimp; linarith)

/-- [L10] When a ≤ b, increasing concave utility also ranks the actual gap weakly higher. -/
theorem placement_ssd_reverse (P : Measure Ω) (X B : Ω → ℝ)
    {a b : ℝ} (hab : a ≤ b) :
    SSD P (perceivedGap X B a b) (relative X B) := by
  apply ssd_of_ae_le
  rw [perceivedGap_eq]
  exact Filter.Eventually.of_forall (fun ω => by dsimp; linarith)

/-- [L11] Compose the outcome with a reference score H. For a reference CDF this gives a percentile. -/
def percentile (H : ℝ → ℝ) (X : Ω → ℝ) : Ω → ℝ := H ∘ X

/-- [L12] A monotone reference score preserves the pointwise order when a ≥ 0, giving FSD. -/
theorem percentile_fsd (P : Measure Ω) (H : ℝ → ℝ) (hH : Monotone H)
    (X : Ω → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    FSD P (percentile H X) (percentile H (fun ω => X ω + a)) := by
  apply fsd_of_ae_le
  exact Filter.Eventually.of_forall (fun ω => hH (by linarith))

/-- [L13] Apply increasing concave utility to the ordered reference scores and integrate. -/
theorem percentile_ssd (P : Measure Ω) (H : ℝ → ℝ) (hH : Monotone H)
    (X : Ω → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    SSD P (percentile H X) (percentile H (fun ω => X ω + a)) := by
  apply ssd_of_ae_le
  exact Filter.Eventually.of_forall (fun ω => hH (by linarith))

variable {Λ : Type*} [MeasurableSpace Λ]

/-- [L14] Evaluate the reference measure on {B ≤ t} and convert its mass to a real number. -/
def referenceCDF (Q : Measure Λ) (B : Λ → ℝ) (t : ℝ) : ℝ :=
  (cdf Q B t).toReal

/-- [L15] Nested threshold events have ordered masses, giving a monotone real-valued reference CDF. -/
theorem referenceCDF_monotone (Q : Measure Λ) [IsProbabilityMeasure Q]
    (B : Λ → ℝ) : Monotone (referenceCDF Q B) := by
  intro s t hst
  apply ENNReal.toReal_mono (measure_ne_top Q _)
  apply measure_mono
  exact fun _ hω => le_trans hω hst

/-- [L16] Probability normalization puts the reference score in the unit interval. -/
theorem referenceCDF_mem_unitInterval (Q : Measure Λ) [IsProbabilityMeasure Q]
    (B : Λ → ℝ) (t : ℝ) : referenceCDF Q B t ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact ENNReal.toReal_nonneg
  · have h : cdf Q B t ≤ 1 := by
      calc
        cdf Q B t ≤ Q univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
    simpa [referenceCDF] using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) h

/-- [L17] Use the monotonicity of the probability-based reference CDF in the percentile comparison. -/
theorem percentile_reference_fsd (P : Measure Ω) (Q : Measure Λ)
    [IsProbabilityMeasure Q] (B : Λ → ℝ) (X : Ω → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    FSD P (percentile (referenceCDF Q B) X)
      (percentile (referenceCDF Q B) (fun ω => X ω + a)) :=
  percentile_fsd P _ (referenceCDF_monotone Q B) X ha

/-- [L18] The events B + b ≤ t + a and B ≤ t + a − b are equal, giving the reference-CDF shift. -/
theorem referenceCDF_shift (Q : Measure Λ) (B : Λ → ℝ) (a b t : ℝ) :
    referenceCDF Q (fun ω => B ω + b) (t + a) =
      referenceCDF Q B (t + (a - b)) := by
  unfold referenceCDF cdf
  congr 2
  ext ω
  simp only [mem_preimage, mem_Iic]
  constructor <;> intro h <;> linarith

/-- [L19] When a ≥ b, the shifted reference percentile is pointwise at least the actual percentile, giving FSD. -/
theorem percentile_placement_fsd (P : Measure Ω) (Q : Measure Λ)
    [IsProbabilityMeasure Q] (B : Λ → ℝ) (X : Ω → ℝ)
    {a b : ℝ} (hab : b ≤ a) :
    FSD P (percentile (referenceCDF Q B) X)
      (percentile (referenceCDF Q (fun ω => B ω + b)) (fun ω => X ω + a)) := by
  apply fsd_of_ae_le
  apply Filter.Eventually.of_forall
  intro ω
  change referenceCDF Q B (X ω) ≤ referenceCDF Q (fun ω => B ω + b) (X ω + a)
  rw [referenceCDF_shift]
  exact referenceCDF_monotone Q B (by linarith)

/-- [L20] Use the percentile coupling to compare expectations of increasing concave utilities. -/
theorem percentile_placement_ssd (P : Measure Ω) (Q : Measure Λ)
    [IsProbabilityMeasure Q] (B : Λ → ℝ) (X : Ω → ℝ)
    {a b : ℝ} (hab : b ≤ a) :
    SSD P (percentile (referenceCDF Q B) X)
      (percentile (referenceCDF Q (fun ω => B ω + b)) (fun ω => X ω + a)) := by
  apply ssd_of_ae_le
  apply Filter.Eventually.of_forall
  intro ω
  change referenceCDF Q B (X ω) ≤ referenceCDF Q (fun ω => B ω + b) (X ω + a)
  rw [referenceCDF_shift]
  exact referenceCDF_monotone Q B (by linarith)

/-- [L21] For an almost everywhere measurable reference variable, the reference CDF equals
the real-valued lower-interval mass of its pushforward law. -/
theorem referenceCDF_eq_law (Q : ProbabilityMeasure Λ) (B : Λ → ℝ)
    (hB : AEMeasurable B (Q : Measure Λ)) (t : ℝ) :
    referenceCDF (Q : Measure Λ) B t = ((law Q B hB : Measure ℝ) (Iic t)).toReal := by
  rw [law_cdf]
  rfl

/-- [L22] Compose the measurable outcome with the measurable monotone reference CDF. -/
theorem percentile_reference_measurable (Q : Measure Λ) [IsProbabilityMeasure Q]
    (B : Λ → ℝ) {X : Ω → ℝ} (hX : Measurable X) :
    Measurable (percentile (referenceCDF Q B) X) :=
  (referenceCDF_monotone Q B).measurable.comp hX

end Overconfidence
