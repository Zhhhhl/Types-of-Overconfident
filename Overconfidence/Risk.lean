import Overconfidence.Estimation
import Overconfidence.Placement
import Overconfidence.Precision
import Mathlib.Analysis.Convex.Mul

/-!
# Lower partial moments of downside losses

`L_k(X; t)` is the expectation of the k-th power of the positive shortfall
below threshold `t`. For `k = 1` it is the expected positive shortfall from this fixed
threshold. For `k = 2` it is the squared shortfall. The proofs compare these
losses directly using monotonicity or convexity. A repeated-CDF-integral
representation and general higher-order dominance characterizations are outside
the formal results in this module.
-/
noncomputable section
open MeasureTheory Set Filter
namespace Overconfidence
variable {Ω : Type*} [MeasurableSpace Ω]

/-- [H1] Take the positive part of the shortfall t − x, then raise it to power k. -/
def downside (k : ℕ) (t x : ℝ) : ℝ := max (t - x) 0 ^ k

/-- [H2] Integrate the downside loss. Each comparison supplies integrability for both losses. -/
def lowerPartialMoment (P : Measure Ω) (X : Ω → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ ω, downside k t (X ω) ∂P

/-- [H3] The positive part of an affine function is convex and nonnegative. Compose it
with the convex, nondecreasing power function on the nonnegative reals. At k = 0
the loss is constant. -/
theorem convex_downside (k : ℕ) (t : ℝ) :
    ConvexOn ℝ univ (downside k t) := by
  have ha : ConvexOn ℝ univ (fun x : ℝ => t - x) := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    have ht : (a + b) * t = t := by rw [hab]; ring
    nlinarith [ht]
  have hm : ConvexOn ℝ univ (fun x : ℝ => max (t - x) 0) :=
    ha.sup (convexOn_const 0 convex_univ)
  exact hm.pow (fun _ _ => le_max_right _ _) k

/-- [H4] Increasing x weakly reduces the nonnegative shortfall and thus its k-th power. -/
theorem antitone_downside (k : ℕ) (t : ℝ) : Antitone (downside k t) := by
  intro x y hxy
  apply pow_le_pow_left₀ (le_max_right _ _)
  exact max_le_max (sub_le_sub_left hxy t) le_rfl

/-- [H5] Apply antitonicity to the almost-sure order, then integrate the loss inequality. -/
theorem lowerPartialMoment_le_of_ae_le (P : Measure Ω) {X Y : Ω → ℝ}
    (hXY : X ≤ᵐ[P] Y) (k : ℕ) (t : ℝ)
    (hX : Integrable (fun ω => downside k t (X ω)) P)
    (hY : Integrable (fun ω => downside k t (Y ω)) P) :
    lowerPartialMoment P Y k t ≤ lowerPartialMoment P X k t := by
  apply integral_mono_ae hY hX
  filter_upwards [hXY] with ω hω
  exact antitone_downside k t hω

/-- [H6] The ordered coupling for a nonnegative location shift reduces lower partial moments. -/
theorem shift_lowerPartialMoment (P : Measure Ω) (X : Ω → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (k : ℕ) (t : ℝ)
    (hX : Integrable (fun ω => downside k t (X ω)) P)
    (hY : Integrable (fun ω => downside k t (shift X a ω)) P) :
    lowerPartialMoment P (shift X a) k t ≤ lowerPartialMoment P X k t := by
  apply lowerPartialMoment_le_of_ae_le P _ k t hX hY
  exact Filter.Eventually.of_forall (fun ω => by dsimp [shift]; linarith)

/-- [H6b] A nonnegative relative shift a − b orders the gaps and reduces lower partial moments. -/
theorem placement_lowerPartialMoment (P : Measure Ω) (X B : Ω → ℝ)
    {a b : ℝ} (hab : b ≤ a) (k : ℕ) (t : ℝ)
    (hR : Integrable (fun ω => downside k t (relative X B ω)) P)
    (hG : Integrable (fun ω => downside k t (perceivedGap X B a b ω)) P) :
    lowerPartialMoment P (perceivedGap X B a b) k t ≤
      lowerPartialMoment P (relative X B) k t := by
  apply lowerPartialMoment_le_of_ae_le P _ k t hR hG
  rw [perceivedGap_eq]
  exact Filter.Eventually.of_forall (fun ω => by dsimp; linarith)

/-- [H7] A mean-preserving contraction reduces each integrable lower partial moment by convex order.
保均值收缩通过凸序降低各阶可积下偏矩，比较时需验证两边损失的可积性。 -/
theorem contraction_lowerPartialMoment (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (k : ℕ) (t : ℝ)
    (hCX : Integrable (fun ω => downside k t (contraction P X c ω)) P)
    (hXX : Integrable (fun ω => downside k t (X ω)) P) :
    lowerPartialMoment P (contraction P X c) k t ≤ lowerPartialMoment P X k t := by
  exact contraction_convexLE P hX hc0 hc1 (downside k t) (convex_downside k t) hCX hXX

end Overconfidence
