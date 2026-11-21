import Overconfidence.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Continuous

/-!
# Overprecision through mean-preserving contraction

Write `μ = mean P X` and `X_c = μ + c (X - μ)`. When `P` is a probability
measure, `X` is integrable, and `0 ≤ c ≤ 1`, this construction preserves the
mean and contracts the distribution in convex order. With positive finite
variance and `c < 1`, it satisfies the strict variance-based definition of
overprecision.

The proofs use threshold-event inclusion for CDF comparisons, linearity for
moments, and Mathlib's integral Jensen inequality for convex order. For
nonconstant outcomes, the lower and upper tails can move in opposite directions.
-/
noncomputable section
open MeasureTheory Set Filter
namespace Overconfidence

variable {Ω : Type*} [MeasurableSpace Ω]

/-- [P1] Affine rescaling around `μ = mean P X`. For `0 ≤ c ≤ 1`, each
rescaled value lies on the line segment between the center and the original value.

中文：以 `μ` 为中心，将每个状态的偏离量 `X − μ` 乘以 `c`。当
`0 ≤ c ≤ 1` 时，这个变换将取值向中心收缩。 -/
def contraction (P : Measure Ω) (X : Ω → ℝ) (c : ℝ) : Ω → ℝ :=
  fun ω => mean P X + c * (X ω - mean P X)

/-- [P1a] At `c = 0`, the map is constant at the center. Simplify the
affine expression at each state and apply function extensionality. -/
theorem contraction_zero (P : Measure Ω) (X : Ω → ℝ) :
    contraction P X 0 = fun _ => mean P X := by
  funext ω
  simp [contraction]

/-- [P1b] At `c = 1`, the affine expression reduces pointwise to the original
variable. -/
theorem contraction_one (P : Measure Ω) (X : Ω → ℝ) : contraction P X 1 = X := by
  funext ω
  simp [contraction]

/-- [P1c] For positive `c`, the closed lower-threshold event for `X_c` at
`t` equals the event for `X` at `μ + (t - μ) / c`. Divide by positive
`c` to preserve the inequality, then take the mass of the same event. -/
theorem cdf_contraction (P : Measure Ω) (X : Ω → ℝ) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    cdf P (contraction P X c) t = cdf P X (mean P X + (t - mean P X) / c) := by
  unfold cdf
  congr 1
  ext ω
  simp only [mem_preimage, mem_Iic, contraction]
  constructor
  · intro h
    have hz : X ω - mean P X ≤ (t - mean P X) / c :=
      (le_div_iff₀ hc).2 (by nlinarith)
    linarith
  · intro h
    have hz : (X ω - mean P X) * c ≤ t - mean P X :=
      (le_div_iff₀ hc).1 (by linarith)
    nlinarith

/-- [P1d] Under a probability measure, the constant at the center has CDF
`0` below the center and `1` at and above it. The closed event is empty or
the whole space according to the threshold. -/
theorem cdf_contraction_zero (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (t : ℝ) :
    cdf P (contraction P X 0) t = if mean P X ≤ t then 1 else 0 := by
  rw [contraction_zero]
  by_cases h : mean P X ≤ t <;> simp [cdf, Set.preimage, h]

/-- [P1e] For `0 < c ≤ 1` and `t ≤ μ`, the inverse threshold is at
most `t`. Its lower event is contained in the original lower event, so
`F_Xc(t) ≤ F_X(t)`. -/
theorem cdf_contraction_below_mean (P : Measure Ω) (X : Ω → ℝ)
    {c t : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (ht : t ≤ mean P X) :
    cdf P (contraction P X c) t ≤ cdf P X t := by
  rw [cdf_contraction P X hc0 t]
  apply measure_mono
  intro ω hω
  have hquot : (t - mean P X) / c ≤ t - mean P X :=
    (div_le_iff₀ hc0).2 (by nlinarith)
  change X ω ≤ mean P X + (t - mean P X) / c at hω
  change X ω ≤ t
  linarith

/-- [P1f] For `0 < c ≤ 1` and `μ ≤ t`, the inverse threshold is at least
`t`. The reversed inclusion of lower events gives `F_X(t) ≤ F_Xc(t)`.

中文：正收缩系数下，均值两侧的 CDF 弱不等式方向相反，在均值处相等。
常数收缩 `c = 0` 的均值处跳跃由 `cdf_contraction_zero` 单独处理。 -/
theorem cdf_contraction_above_mean (P : Measure Ω) (X : Ω → ℝ)
    {c t : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (ht : mean P X ≤ t) :
    cdf P X t ≤ cdf P (contraction P X c) t := by
  rw [cdf_contraction P X hc0 t]
  apply measure_mono
  intro ω hω
  have hquot : t - mean P X ≤ (t - mean P X) / c :=
    (le_div_iff₀ hc0).2 (by nlinarith)
  change X ω ≤ t at hω
  change X ω ≤ mean P X + (t - mean P X) / c
  linarith

/-- [P2] An affine transform of an integrable variable remains integrable under
a probability measure, by integrability of constants, sums, and scalar multiples. -/
theorem integrable_contraction (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (c : ℝ) :
    Integrable (contraction P X c) P :=
  (integrable_const _).add ((hX.sub (integrable_const _)).const_mul c)

/-- [P3] Under a probability measure, integrate the affine expression and
use the vanishing mean of `X - μ`. The mean identity holds for every real
scale `c`. -/
theorem mean_contraction (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (c : ℝ) :
    mean P (contraction P X c) = mean P X := by
  unfold mean contraction
  rw [integral_add (f := fun _ : Ω => mean P X)
    (g := fun ω => c * (X ω - mean P X))
    (integrable_const _) ((hX.sub (integrable_const _)).const_mul c)]
  rw [integral_const_mul,
    integral_sub (f := X) (g := fun _ : Ω => mean P X) hX (integrable_const _)]
  simp [mean]

/-- [P4] Rewrite the transformed mean using `mean_contraction`, then expand the
square to obtain the pointwise scaling factor `c²`. -/
theorem contraction_centered_sq (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (c : ℝ) (ω : Ω) :
    (contraction P X c ω - mean P (contraction P X c)) ^ 2 =
      c ^ 2 * (X ω - mean P X) ^ 2 := by
  rw [mean_contraction P hX c]
  unfold contraction
  ring

/-- [P5] Integrability of the original squared deviation is preserved since
the transformed squared deviation is a constant multiple of it. -/
theorem integrable_contraction_centered_sq (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P)
    (hV : Integrable (fun ω => (X ω - mean P X) ^ 2) P) (c : ℝ) :
    Integrable (fun ω => (contraction P X c ω - mean P (contraction P X c)) ^ 2) P := by
  simpa only [contraction_centered_sq P hX c] using hV.const_mul (c ^ 2)

/-- [P6] Integrate the squared-deviation identity and pull the factor `c²` out
of the Bochner integral. With an integrable original squared deviation, this
gives the variance scaling identity for two finite variances.

中文：等式对 Lean 的总定义积分成立。用于有限方差解释时，原变量的中心平方须可积，
变换后的中心平方可积性由 `integrable_contraction_centered_sq` 保证。 -/
theorem variance_contraction (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (c : ℝ) :
    variance P (contraction P X c) = c ^ 2 * variance P X := by
  simp only [variance, contraction_centered_sq P hX c, integral_const_mul]

/-- [P7] Package integrability of both variables and their squared deviations
together with the preserved mean. Positive variance and `0 ≤ c < 1` give
`c² Var(X) < Var(X)`, the strict inequality in `Overprecision`.

中文：原变量方差有限且为正时，`0 ≤ c < 1` 给出此处所需的严格降方差结论。 -/
theorem overprecision_contraction (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P)
    (hV : Integrable (fun ω => (X ω - mean P X) ^ 2) P)
    (hVar : 0 < variance P X) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Overprecision P X (contraction P X c) := by
  refine ⟨hX, integrable_contraction P hX c,
    hV, integrable_contraction_centered_sq P hX hV c,
    mean_contraction P hX c, ?_⟩
  rw [variance_contraction P hX c]
  have hc : c ^ 2 < 1 := by nlinarith
  nlinarith

/-- [P8] Mean-preserving contraction decreases expected convex tests. For a
convex test `u`, bound `u(X_c)` pointwise by `(1 - c) u(μ) + c u(X)`.
Integrate and apply Jensen's inequality to `u(μ)`. This uses the first moment
of `X` and integrability of each tested composition.

中文：先用逐点凸性控制 `u(X_c)`，再积分并用 Jensen 不等式控制 `u(μ)`。
两端效用复合函数须可积。此证明无须额外的二阶矩条件。 -/
theorem contraction_convexLE (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ConvexLE P (contraction P X c) X := by
  intro u hu huC huX
  have hJ : u (mean P X) ≤ ∫ ω, u (X ω) ∂P := by
    exact hu.map_integral_le (hu.continuousOn isOpen_univ) isClosed_univ
      (Filter.Eventually.of_forall (fun _ => mem_univ _)) hX huX
  have hp : ∀ ω, u (contraction P X c ω) ≤
      (1 - c) * u (mean P X) + c * u (X ω) := by
    intro ω
    have h := hu.2 (mem_univ (mean P X)) (mem_univ (X ω))
      (sub_nonneg.mpr hc1) hc0 (by ring : 1 - c + c = 1)
    simp only [smul_eq_mul] at h
    calc
      u (contraction P X c ω) = u ((1 - c) * mean P X + c * X ω) := by
        congr 1
        unfold contraction
        ring
      _ ≤ (1 - c) * u (mean P X) + c * u (X ω) := h
  have hi := integral_mono huC
    ((integrable_const ((1 - c) * u (mean P X))).add (huX.const_mul c)) hp
  change (∫ ω, u (contraction P X c ω) ∂P) ≤
    ∫ ω, (1 - c) * u (mean P X) + c * u (X ω) ∂P at hi
  rw [integral_add (f := fun _ : Ω => (1 - c) * u (mean P X))
    (g := fun ω => c * u (X ω)) (integrable_const _) (huX.const_mul c),
    integral_const_mul] at hi
  simp only [integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hi
  have hw := mul_le_mul_of_nonneg_left hJ (sub_nonneg.mpr hc1)
  linarith

/-- [P9] A convex-order comparison `Y ≤cx X` yields the reverse
increasing-concave utility comparison `X ≤icv Y`. Apply convex order to
the negative of each concave test and use linearity of integration. -/
theorem ssd_of_reverse_convexLE (P : Measure Ω) {X Y : Ω → ℝ}
    (h : ConvexLE P Y X) : SSD P X Y := by
  intro u hu huX huY
  have hn := h (fun x => -u x) hu.2.neg huY.neg huX.neg
  simp only [integral_neg] at hn
  linarith

/-- [P10] The contracted variable dominates the original in the
increasing-concave utility formulation of second-order stochastic dominance.
Apply `ssd_of_reverse_convexLE` to `contraction_convexLE`.

中文：凸序写为 `ConvexLE P X_c X`，递增凹效用序写为 `SSD P X X_c`。
第二个结论比较的是指定效用类下的期望。 -/
theorem ssd_contraction (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : SSD P X (contraction P X c) :=
  ssd_of_reverse_convexLE P (contraction_convexLE P hX hc0 hc1)

end Overconfidence
