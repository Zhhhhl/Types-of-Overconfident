import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Probability and stochastic orders

Larger values represent better outcomes. The arguments of `FSD P X Y` and `SSD P X Y`
run from the dominated variable `X` to the dominating variable `Y`.
`ConvexLE P X Y` orders expectations of convex test functions.

The definitions use Mathlib's Bochner integral and measure. Interpret a Bochner integral
as a finite expectation when the integrand is integrable and the measure is a probability
measure. The event-mass definitions allow arbitrary measures and functions. With a
probability measure and an almost-everywhere measurable variable, `law_cdf` identifies
the event mass with the CDF of its pushforward law.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Overconfidence

variable {Ω : Type*} [MeasurableSpace Ω]

/-- [D1] The Bochner integral of `X` under `P`. For a probability measure,
integrability of `X` gives the usual finite mean. -/
def mean (P : Measure Ω) (X : Ω → ℝ) : ℝ := ∫ ω, X ω ∂P

/-- [D2] The Bochner integral of the squared deviation from `mean P X`.
Its interpretation as finite variance requires a probability measure, an integrable
`X`, and an integrable squared deviation. -/
def variance (P : Measure Ω) (X : Ω → ℝ) : ℝ :=
  ∫ ω, (X ω - mean P X) ^ 2 ∂P

/-- [D3] Mean overestimation requires two integrable variables and a strictly
larger mean for the belief variable. -/
def Overestimation (P : Measure Ω) (X belief : Ω → ℝ) : Prop :=
  Integrable X P ∧ Integrable belief P ∧ mean P X < mean P belief

/-- [D4] Relative performance is the statewise difference `X - B` from a benchmark.
The two variables may be dependent. -/
def relative (X B : Ω → ℝ) : Ω → ℝ := fun ω => X ω - B ω

/-- [D5] Gap-based overplacement applies mean overestimation to the actual and
perceived performance gaps. Percentile-based comparisons use a separate definition
in `Overconfidence.Placement`. -/
def Overplacement (P : Measure Ω) (X B selfBelief otherBelief : Ω → ℝ) : Prop :=
  Overestimation P (relative X B) (relative selfBelief otherBelief)

/-- [D6] Pure overprecision in the variance-based model. The actual and belief
variables have integrable values and squared deviations, equal means, and strictly
smaller variance for the belief variable. The predicate specifies these moments.

中文：在概率测度下，两个变量的一阶矩和中心二阶矩都有限，且均值相同、信念方差严格更小。
此处的定义基于分布的矩。仿射收缩是满足它的一种构造。 -/
def Overprecision (P : Measure Ω) (X belief : Ω → ℝ) : Prop :=
  Integrable X P ∧ Integrable belief P ∧
  Integrable (fun ω => (X ω - mean P X) ^ 2) P ∧
  Integrable (fun ω => (belief ω - mean P belief) ^ 2) P ∧
  mean P belief = mean P X ∧ variance P belief < variance P X

/-- [O1] Mass of the closed lower-threshold event `{X ≤ t}` in `ℝ≥0∞`.
For an almost-everywhere measurable `X` under a probability measure, this is its CDF. -/
def cdf (P : Measure Ω) (X : Ω → ℝ) (t : ℝ) : ℝ≥0∞ :=
  P (X ⁻¹' Iic t)

/-- [O2] First-order stochastic dominance via closed lower-threshold events.
`FSD P X Y` places the dominating variable `Y` on the right, with
`cdf P Y t ≤ cdf P X t` for every `t`. -/
def FSD (P : Measure Ω) (X Y : Ω → ℝ) : Prop :=
  ∀ t, cdf P Y t ≤ cdf P X t

/-- [O3] Compare expected utilities for every test in the specified class whose
compositions with both variables are integrable. -/
def UtilityLE (P : Measure Ω) (tests : (ℝ → ℝ) → Prop) (X Y : Ω → ℝ) : Prop :=
  ∀ u, tests u → Integrable (u ∘ X) P → Integrable (u ∘ Y) P →
    (∫ ω, u (X ω) ∂P) ≤ ∫ ω, u (Y ω) ∂P

/-- [O4] Second-order stochastic dominance in the increasing-concave utility
formulation. In `SSD P X Y`, `Y` has weakly higher expected utility for every
eligible increasing-concave test. -/
def SSD (P : Measure Ω) (X Y : Ω → ℝ) : Prop :=
  UtilityLE P (fun u => Monotone u ∧ ConcaveOn ℝ univ u) X Y

/-- [O5] Convex order. In `ConvexLE P X Y`, the expected convex test is weakly
larger for `Y`. For integrable variables this is an order by dispersion with equal
means, since both the identity and its negative are affine tests.

中文：`ConvexLE P X Y` 比较的是凸检验函数的期望。两变量可积时，对恒等函数及其相反数
分别应用该关系即可得到同均值。 -/
def ConvexLE (P : Measure Ω) (X Y : Ω → ℝ) : Prop :=
  UtilityLE P (fun u => ConvexOn ℝ univ u) X Y

/-- [T1] An almost-everywhere ordered coupling gives first-order dominance.
For each threshold, `Y ≤ t` implies `X ≤ t` almost everywhere. Apply
measure monotonicity to that event inclusion. -/
theorem fsd_of_ae_le (P : Measure Ω) {X Y : Ω → ℝ} (h : X ≤ᵐ[P] Y) :
    FSD P X Y := by
  intro t
  apply measure_mono_ae
  filter_upwards [h] with ω hω
  exact fun hy => le_trans hω hy

/-- [T2] Compose the almost-everywhere comparison with an increasing utility and
integrate the resulting inequality using integrability on both sides. -/
theorem utilityLE_of_ae_le (P : Measure Ω) {X Y : Ω → ℝ} (h : X ≤ᵐ[P] Y) :
    UtilityLE P Monotone X Y := by
  intro u hu hX hY
  apply integral_mono_ae hX hY
  filter_upwards [h] with ω hω
  exact hu hω

/-- [T3] Restrict the ordered-coupling utility comparison to increasing-concave
tests to obtain the utility formulation of second-order dominance. -/
theorem ssd_of_ae_le (P : Measure Ω) {X Y : Ω → ℝ} (h : X ≤ᵐ[P] Y) :
    SSD P X Y := by
  intro u hu hX hY
  exact utilityLE_of_ae_le P h u hu.1 hX hY

/-- [T4] Push a probability measure forward along an almost-everywhere measurable
variable to construct its probability law on the reals. -/
def law (P : ProbabilityMeasure Ω) (X : Ω → ℝ)
    (hX : AEMeasurable X (P : Measure Ω)) : ProbabilityMeasure ℝ := P.map hX

/-- [T5] Evaluate the pushforward law on the measurable interval `(-∞, t]`.
Mathlib's pushforward formula gives the mass of its preimage. -/
theorem law_cdf (P : ProbabilityMeasure Ω) (X : Ω → ℝ)
    (hX : AEMeasurable X (P : Measure Ω)) (t : ℝ) :
    (law P X hX : Measure ℝ) (Iic t) = cdf (P : Measure Ω) X t := by
  exact Measure.map_apply_of_aemeasurable hX measurableSet_Iic

/-- [T6] Rewrite both lower-threshold masses as evaluations of the actual
pushforward laws. The resulting first-order comparison depends on the two laws. -/
theorem fsd_iff_law_cdf (P : ProbabilityMeasure Ω) (X Y : Ω → ℝ)
    (hX : AEMeasurable X (P : Measure Ω)) (hY : AEMeasurable Y (P : Measure Ω)) :
    FSD (P : Measure Ω) X Y ↔
      ∀ t, (law P Y hY : Measure ℝ) (Iic t) ≤ (law P X hX : Measure ℝ) (Iic t) := by
  simp only [law_cdf, FSD]

end Overconfidence
