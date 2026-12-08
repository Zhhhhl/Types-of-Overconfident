import Overprecision

open MeasureTheory Overconfidence

section
variable {Ω : Type*} [MeasurableSpace Ω]
variable (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}

-- Read the mathematical conclusions from the core import.
example (hX : Integrable X P)
    (hV : Integrable (fun ω => (X ω - mean P X) ^ 2) P)
    (hVar : 0 < variance P X) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Overprecision P X (contraction P X c) ∧
      ConvexLE P (contraction P X c) X ∧ SSD P X (contraction P X c) :=
  ⟨overprecision_contraction P hX hV hVar hc0 hc1,
    contraction_convexLE P hX hc0 hc1.le, ssd_contraction P hX hc0 hc1.le⟩

-- At positive scale, the lower-tail CDF is fixed at the mean, including atoms.
example {c : ℝ} (hc : 0 < c) :
    cdf P (contraction P X c) (mean P X) = cdf P X (mean P X) := by
  rw [cdf_contraction P X hc]
  simp

-- At zero scale, the mean itself is included in the degenerate CDF.
example : cdf P (contraction P X 0) (mean P X) = 1 := by
  simp [cdf_contraction_zero]

end

open Overconfidence.Counterexamples

-- The two-point variance predicate is compatible with SSD failure in both directions.
example : Overprecision P dispersed lowerVariance ∧
    ¬ SSD P dispersed lowerVariance ∧ ¬ SSD P lowerVariance dispersed :=
  ⟨lowerVariance_overprecision, lowerVariance_not_ssd, lowerVariance_not_ssd_reverse⟩

-- An actual contraction can also fail both directions of FSD.
example : ¬ FSD P dispersed (contraction P dispersed 0) ∧
    ¬ FSD P (contraction P dispersed 0) dispersed := by
  rw [contraction_zero, dispersed_mean]
  exact ⟨contraction_not_fsd, contraction_not_fsd_reverse⟩
