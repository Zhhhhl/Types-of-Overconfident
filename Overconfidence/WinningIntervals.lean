import Overconfidence.Counterexamples
import Overconfidence.Winning

/-!
# Exact tail differences and strictness

When a strict win threshold falls from `t` to `s ≤ t`, the new winners have
`s < R ≤ t`. These outcomes are disjoint from the original winners.
The event decomposition is set-theoretic. Additivity uses measurability, and
the strict and equality criteria use finiteness of the measure.
严格胜率变化取决于半开区间内的概率质量；右端点原先是平局。
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Overconfidence

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
/-- [I1] Partition {R > s} into the original winners {R > t} and new winners {s < R ≤ t}. -/
theorem tail_event_decomposition (R : Ω → ℝ) {s t : ℝ} (hst : s ≤ t) :
    {ω | s < R ω} = {ω | t < R ω} ∪ {ω | s < R ω ∧ R ω ≤ t} := by
  ext ω
  constructor
  · intro hs
    by_cases ht : t < R ω
    · exact Or.inl ht
    · exact Or.inr ⟨hs, le_of_not_gt ht⟩
  · intro h
    rcases h with ht | hinterval
    · exact lt_of_le_of_lt hst ht
    · exact hinterval.1

/-- [I2] Use disjoint-union additivity to obtain the exact tail increment. The measurable
interval preimage is enough for additivity, even without probability normalization. -/
theorem tail_eq_tail_add_interval (P : Measure Ω) {R : Ω → ℝ}
    (hR : Measurable R) {s t : ℝ} (hst : s ≤ t) :
    P {ω | s < R ω} = P {ω | t < R ω} + P {ω | s < R ω ∧ R ω ≤ t} := by
  rw [tail_event_decomposition R hst]
  apply measure_union
  · rw [Set.disjoint_left]
    intro ω ht hs
    exact (not_lt_of_ge hs.2) ht
  · exact (measurableSet_lt measurable_const hR).inter
      (measurableSet_le hR measurable_const)

/-- [I3] Under a finite measure, adding the interval mass increases the tail strictly
exactly when the mass is positive.
门槛严格降低时，新增区间仍可能没有概率质量。 -/
theorem tail_lt_tail_iff_interval_pos (P : Measure Ω) [IsFiniteMeasure P]
    {R : Ω → ℝ} (hR : Measurable R) {s t : ℝ} (hst : s ≤ t) :
    P {ω | t < R ω} < P {ω | s < R ω} ↔
      0 < P {ω | s < R ω ∧ R ω ≤ t} := by
  rw [tail_eq_tail_add_interval P hR hst]
  constructor
  · intro h
    by_contra hn
    have hz : P {ω | s < R ω ∧ R ω ≤ t} = 0 :=
      le_antisymm (le_of_not_gt hn) zero_le
    simp only [hz, add_zero, lt_self_iff_false] at h
  · intro h
    exact ENNReal.lt_add_right (measure_ne_top P _) (ne_of_gt h)

/-- [I4] Cancel the finite original tail mass to characterize equality by zero interval mass. -/
theorem tail_eq_tail_iff_interval_zero (P : Measure Ω) [IsFiniteMeasure P]
    {R : Ω → ℝ} (hR : Measurable R) {s t : ℝ} (hst : s ≤ t) :
    P {ω | s < R ω} = P {ω | t < R ω} ↔
      P {ω | s < R ω ∧ R ω ≤ t} = 0 := by
  rw [tail_eq_tail_add_interval P hR hst]
  constructor
  · intro h
    have h' : P {ω | t < R ω} + P {ω | s < R ω ∧ R ω ≤ t} =
        P {ω | t < R ω} + 0 := by simpa using h
    exact (ENNReal.add_right_inj (measure_ne_top P _)).mp h'
  · intro hz
    simp only [hz, add_zero]

/-- [I5] Convert the finite masses to real numbers and subtract the original tail. -/
theorem tail_real_difference_eq_interval (P : Measure Ω) [IsFiniteMeasure P]
    {R : Ω → ℝ} (hR : Measurable R) {s t : ℝ} (hst : s ≤ t) :
    (P {ω | s < R ω}).toReal - (P {ω | t < R ω}).toReal =
      (P {ω | s < R ω ∧ R ω ≤ t}).toReal := by
  rw [tail_eq_tail_add_interval P hR hst,
    ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)]
  ring

namespace WinningExamples

/-- [I6] Evaluate the strict tail of the two-point law by adding the two weighted indicators. -/
theorem tail_two_point (t : ℝ) :
    Counterexamples.P {ω : ℝ | t < ω} =
      (1 / 4 : ℝ≥0∞) * (if t < 0 then 1 else 0) +
      (3 / 4 : ℝ≥0∞) * (if t < 1 then 1 else 0) := by
  by_cases h0 : t < 0 <;> by_cases h1 : t < 1 <;>
    simp [Counterexamples.P, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply, Set.indicator, h0, h1]

/-- [I7] The thresholds 1/4 and 1/2 both yield mass 3/4 because (1/4, 1/2] contains no atom. -/
theorem strict_threshold_gap_equal_probability :
    (1 / 4 : ℝ) < 1 / 2 ∧
      Counterexamples.P {ω : ℝ | (1 / 4 : ℝ) < ω} = 3 / 4 ∧
      Counterexamples.P {ω : ℝ | (1 / 2 : ℝ) < ω} = 3 / 4 := by
  norm_num [tail_two_point]

/-- [I8] Lowering the threshold from 1 to 1/2 makes the atom at the original threshold a win.
The strict tail rises from zero to 3/4. -/
theorem right_endpoint_creates_winners :
    Counterexamples.P {ω : ℝ | (1 : ℝ) < ω} = 0 ∧
      Counterexamples.P {ω : ℝ | (1 / 2 : ℝ) < ω} = 3 / 4 ∧
      0 < Counterexamples.P {ω : ℝ | (1 / 2 : ℝ) < ω ∧ ω ≤ 1} := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [tail_two_point]
  · norm_num [tail_two_point]
  · apply (tail_lt_tail_iff_interval_pos Counterexamples.P
      measurable_id (s := (1 / 2 : ℝ)) (t := 1) (by norm_num)).mp
    norm_num [tail_two_point]

/-- [I9] Evaluate the expectation under the two-point law to obtain the center 3/4. -/
theorem two_point_mean : mean Counterexamples.P (fun ω : ℝ => ω) = 3 / 4 := by
  rw [mean, Counterexamples.integral_P]
  norm_num

/-- [I10] For center 3/4, zero bias, scale 1/2, and threshold 1/2, the parameter
inequality is strict, yet the effective threshold 1/4 gives the same win mass.
参数条件严格成立，但两门槛之间没有概率质量，因此胜率相同。 -/
theorem strict_parameter_margin_equal_win_probability :
    (1 - (1 / 2 : ℝ)) * ((1 / 2 : ℝ) - 3 / 4) < 0 ∧
      Counterexamples.P {ω : ℝ | (1 / 2 : ℝ) <
        (3 / 4 : ℝ) + 0 + (1 / 2 : ℝ) * (ω - 3 / 4)} =
      Counterexamples.P {ω : ℝ | (1 / 2 : ℝ) < ω} := by
  constructor
  · norm_num
  · have hevent : {ω : ℝ | (1 / 2 : ℝ) <
        (3 / 4 : ℝ) + 0 + (1 / 2 : ℝ) * (ω - 3 / 4)} =
        {ω : ℝ | (1 / 4 : ℝ) < ω} := by
      ext ω
      change (1 / 2 : ℝ) < (3 / 4 : ℝ) + 0 +
        (1 / 2 : ℝ) * (ω - 3 / 4) ↔ (1 / 4 : ℝ) < ω
      constructor <;> intro h <;> linarith
    rw [hevent]
    norm_num [tail_two_point]

end WinningExamples

/-- [I11] When the effective threshold s is at most t, add the mass of (s, t] to the actual tail. -/
theorem winProb_combined_eq_add_interval_of_bias (P : Measure Ω)
    {R : Ω → ℝ} (hR : Measurable R) (d t : ℝ) {c : ℝ} (hc : 0 < c)
    (hd : (1 - c) * (t - mean P R) ≤ d) :
    winProb P (combined P R d c) t = winProb P R t +
      P {ω | effectiveThreshold P R d c t < R ω ∧ R ω ≤ t} := by
  rw [winProb_combined P R d t hc]
  exact tail_eq_tail_add_interval P hR
    ((effectiveThreshold_le_iff P R d t hc).mpr hd)

/-- [I12] When t is at most the effective threshold s, add the mass of (t, s] to the subjective tail. -/
theorem winProb_eq_combined_add_interval_of_bias (P : Measure Ω)
    {R : Ω → ℝ} (hR : Measurable R) (d t : ℝ) {c : ℝ} (hc : 0 < c)
    (hd : d ≤ (1 - c) * (t - mean P R)) :
    winProb P R t = winProb P (combined P R d c) t +
      P {ω | t < R ω ∧ R ω ≤ effectiveThreshold P R d c t} := by
  rw [winProb_combined P R d t hc]
  exact tail_eq_tail_add_interval P hR
    ((le_effectiveThreshold_iff P R d t hc).mpr hd)

/-- [I13] Under the bias condition for s ≤ t, a strictly higher subjective win mass
is equivalent to positive mass in (s, t]. Finiteness permits strict addition. -/
theorem winProb_lt_combined_iff_interval_pos (P : Measure Ω) [IsFiniteMeasure P]
    {R : Ω → ℝ} (hR : Measurable R) (d t : ℝ) {c : ℝ} (hc : 0 < c)
    (hd : (1 - c) * (t - mean P R) ≤ d) :
    winProb P R t < winProb P (combined P R d c) t ↔
      0 < P {ω | effectiveThreshold P R d c t < R ω ∧ R ω ≤ t} := by
  rw [winProb_combined P R d t hc]
  exact tail_lt_tail_iff_interval_pos P hR
    ((effectiveThreshold_le_iff P R d t hc).mpr hd)

/-- [I14] Under the bias condition for t ≤ s, a strictly lower subjective win mass
is equivalent to positive mass in (t, s]. -/
theorem winProb_combined_lt_iff_interval_pos (P : Measure Ω) [IsFiniteMeasure P]
    {R : Ω → ℝ} (hR : Measurable R) (d t : ℝ) {c : ℝ} (hc : 0 < c)
    (hd : d ≤ (1 - c) * (t - mean P R)) :
    winProb P (combined P R d c) t < winProb P R t ↔
      0 < P {ω | t < R ω ∧ R ω ≤ effectiveThreshold P R d c t} := by
  rw [winProb_combined P R d t hc]
  exact tail_lt_tail_iff_interval_pos P hR
    ((le_effectiveThreshold_iff P R d t hc).mpr hd)

/-- [I15] When s ≤ t, equality of actual and subjective win masses is equivalent to zero mass in (s, t]. -/
theorem winProb_combined_eq_iff_interval_zero_of_bias_ge
    (P : Measure Ω) [IsFiniteMeasure P]
    {R : Ω → ℝ} (hR : Measurable R) (d t : ℝ) {c : ℝ} (hc : 0 < c)
    (hd : (1 - c) * (t - mean P R) ≤ d) :
    winProb P (combined P R d c) t = winProb P R t ↔
      P {ω | effectiveThreshold P R d c t < R ω ∧ R ω ≤ t} = 0 := by
  rw [winProb_combined P R d t hc]
  exact tail_eq_tail_iff_interval_zero P hR
    ((effectiveThreshold_le_iff P R d t hc).mpr hd)

/-- [I16] When t ≤ s, equality of actual and subjective win masses is equivalent to zero mass in (t, s]. -/
theorem winProb_combined_eq_iff_interval_zero_of_bias_le
    (P : Measure Ω) [IsFiniteMeasure P]
    {R : Ω → ℝ} (hR : Measurable R) (d t : ℝ) {c : ℝ} (hc : 0 < c)
    (hd : d ≤ (1 - c) * (t - mean P R)) :
    winProb P (combined P R d c) t = winProb P R t ↔
      P {ω | t < R ω ∧ R ω ≤ effectiveThreshold P R d c t} = 0 := by
  rw [winProb_combined P R d t hc, eq_comm]
  exact tail_eq_tail_iff_interval_zero P hR
    ((le_effectiveThreshold_iff P R d t hc).mpr hd)

end Overconfidence
