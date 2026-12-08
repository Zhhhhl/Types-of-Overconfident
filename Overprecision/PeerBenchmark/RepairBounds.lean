import Overprecision.PeerBenchmark.ShiftedCoverage

/-!
# 不改中心时的区间半宽界

固定正的真实高斯方差。名义水平对应的居中半宽是 z√v。
把中心偏移的绝对值加到这个半宽，能够保证至少获得名义覆盖。
相反，任何比 z√v 更短的半宽，即使中心正确也无法达到目标。
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Overprecision.PeerBenchmark

/-- 正方差高斯分布在任何非空开区间上有正质量。若质量为零，
Lebesgue 测度关于高斯的绝对连续性就会迫使该区间长度为零。 -/
private theorem gaussian_repair_Ioo_ne_zero {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ}
    (h : a < b) : gaussianReal 0 v (Ioo a b) ≠ 0 := by
  intro hzero
  have hVol := (gaussianReal_absolutelyContinuous' 0 hv) hzero
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hVol
  exact (sub_pos.mpr h).not_ge hVol

/-- 固定中心时，严格扩宽半宽会严格增加覆盖。
扩宽后的区间包含原区间，以及原右端点与新右端点之间的一整段正质量。 -/
theorem gaussian_interval_radius_strict_mono {v : ℝ≥0} (hv : v ≠ 0) (d : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (gaussianReal 0 v).real (Icc (d-a) (d+a)) <
      (gaussianReal 0 v).real (Icc (d-b) (d+b)) := by
  let μ := gaussianReal 0 v
  let small := Icc (d-a) (d+a)
  let strip := Ioo (d+a) (d+b)
  let large := Icc (d-b) (d+b)
  have hMass : μ strip ≠ 0 :=
    gaussian_repair_Ioo_ne_zero hv (show d+a < d+b by linarith)
  have hDisjoint : Disjoint small strip :=
    Set.disjoint_left.2 fun _ hx hs => hs.1.not_ge hx.2
  have hSubset : small ∪ strip ⊆ large := by
    apply Set.union_subset
    · exact fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · exact fun x hx => ⟨by linarith [hx.1], hx.2.le⟩
  -- 高斯是概率测度，可以把扩展非负实数上的严格比较传给实数覆盖率。
  change (μ small).toReal < (μ large).toReal
  apply (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2
  calc
    μ small < μ small + μ strip := ENNReal.lt_add_right (measure_ne_top _ _) hMass
    _ = μ (small ∪ strip) := (measure_union hDisjoint measurableSet_Ioo).symm
    _ ≤ μ large := measure_mono hSubset

/-- 移动中心时，只要把半宽增加两个中心的距离，新区间就包含原区间。
两条端点不等式分别来自 −|c−d| ≤ c−d 与 c−d ≤ |c−d|。 -/
theorem gaussian_interval_le_widened (v : ℝ≥0) (c d a : ℝ) :
    (gaussianReal 0 v).real (Icc (c-a) (c+a)) ≤
      (gaussianReal 0 v).real (Icc (d-(a+|c-d|)) (d+(a+|c-d|))) := by
  apply measureReal_mono
  · exact Icc_subset_Icc (by linarith only [neg_abs_le (c-d)])
      (by linarith only [le_abs_self (c-d)])
  · exact measure_ne_top _ _

/-- 名义区间具有严格介于 0 和 1 之间的质量。
区间内的开区间保证正质量，右端点之外的一段开区间保证质量不等于 1。 -/
theorem gaussian_nominal_bounds {z : ℝ} (hz : 0 < z) :
    0 < (gaussianReal 0 1).real (Icc (-z) z) ∧
      (gaussianReal 0 1).real (Icc (-z) z) < 1 := by
  let μ := gaussianReal 0 1
  let core := Icc (-z) z
  let tail := Ioo z (z+1)
  have hInner := gaussian_repair_Ioo_ne_zero (v := 1) one_ne_zero
    (show -z < z by linarith)
  have hPositive : 0 < μ core :=
    (pos_iff_ne_zero.mpr hInner).trans_le (measure_mono Ioo_subset_Icc_self)
  have hTail : μ tail ≠ 0 :=
    gaussian_repair_Ioo_ne_zero one_ne_zero (show z < z+1 by linarith)
  have hApart : Disjoint core tail :=
    Set.disjoint_left.2 fun _ ha hb => hb.1.not_ge ha.2
  constructor
  · exact ENNReal.toReal_pos hPositive.ne' (measure_ne_top _ _)
  · change (μ core).toReal < 1
    rw [← ENNReal.toReal_one]
    apply (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2
    calc
      μ core < μ core + μ tail := ENNReal.lt_add_right (measure_ne_top _ _) hTail
      _ = μ (core ∪ tail) := (measure_union hApart measurableSet_Ioo).symm
      _ ≤ μ univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ

/-- 在给定信号后的真实残差尺度上，取 z√v+|d| 的半宽。
即使报告中心偏离 d，区间仍包含达到名义覆盖的居中区间。 -/
theorem gaussian_safe_width {v : ℝ≥0} (hv : v ≠ 0) (z d : ℝ) :
    (gaussianReal 0 1).real (Icc (-z) z) ≤
      (gaussianReal 0 v).real (Icc (d-(z * Real.sqrt v+|d|)) (d+(z * Real.sqrt v+|d|))) := by
  unfold Measure.real
  rw [← NoisyBenchmark.gaussian_scaled_interval v hv z]
  simpa only [Measure.real, zero_sub, zero_add, abs_neg] using
    gaussian_interval_le_widened v 0 d (z * Real.sqrt v)

/-- 达到名义覆盖率的任何非负半宽都至少为 z√v。
如果小于该值，先把区间移回零点仍只能得到比名义覆盖更小的概率。 -/
theorem gaussian_calibrated_width_lower_bound {v : ℝ≥0} (hv : v ≠ 0) {z a d : ℝ}
    (ha : 0 ≤ a)
    (hc : (gaussianReal 0 1).real (Icc (-z) z) ≤ (gaussianReal 0 v).real (Icc (d-a) (d+a))) :
    z * Real.sqrt v ≤ a := by
  by_contra! hlt
  have hMoved : (gaussianReal 0 v).real (Icc (d-a) (d+a)) ≤
      (gaussianReal 0 v).real (Icc (-a) a) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (gaussian_shifted_interval_le_centered hv ha d)
  have hShort := gaussian_interval_radius_strict_mono hv 0 ha hlt
  simp only [zero_sub, zero_add, Measure.real, NoisyBenchmark.gaussian_scaled_interval v hv] at hShort
  exact (not_lt_of_ge hc) (hMoved.trans_lt hShort)

/-- 如果已知信号只能使中心偏移至多 M，那么固定半宽 z√v+M 对这些信号足够。
要点是固定上界需要限制偏移的大小。 -/
theorem gaussian_safe_width_of_bounded_shift {v : ℝ≥0} (hv : v ≠ 0) (z : ℝ) {d M : ℝ}
    (hd : |d| ≤ M) :
    (gaussianReal 0 1).real (Icc (-z) z) ≤
      (gaussianReal 0 v).real (Icc (d-(z * Real.sqrt v+M)) (d+(z * Real.sqrt v+M))) := by
  refine (gaussian_safe_width hv z d).trans (measureReal_mono ?_ (measure_ne_top _ _))
  exact Icc_subset_Icc (by linarith only [hd]) (by linarith only [hd])

/-- 并入一段与原集合不相交的开区间，能严格提高高斯质量。 -/
private theorem gaussian_real_lt_of_extra_strip {v : ℝ≥0} (hv : v ≠ 0)
    {s t : Set ℝ} {a b : ℝ} (hab : a < b) (hApart : Disjoint s (Ioo a b))
    (hSubset : s ∪ Ioo a b ⊆ t) :
    (gaussianReal 0 v).real s < (gaussianReal 0 v).real t := by
  let μ := gaussianReal 0 v
  change (μ s).toReal < (μ t).toReal
  apply (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2
  calc
    μ s < μ s + μ (Ioo a b) :=
      ENNReal.lt_add_right (measure_ne_top _ _) (gaussian_repair_Ioo_ne_zero hv hab)
    _ = μ (s ∪ Ioo a b) := (measure_union hApart measurableSet_Ioo).symm
    _ ≤ μ t := measure_mono hSubset

/-- 中心确实偏移时，简单的 z√v+|d| 规则覆盖严格超过名义值。
它把居中区间的一端保留下来，另一端多纳入了一段严格正质量。 -/
theorem gaussian_safe_width_strict_if_shift {v : ℝ≥0} (hv : v ≠ 0) {z d : ℝ}
    (hz : 0 ≤ z) (hd : d ≠ 0) :
    (gaussianReal 0 1).real (Icc (-z) z) <
      (gaussianReal 0 v).real (Icc (d-(z * Real.sqrt v+|d|)) (d+(z * Real.sqrt v+|d|))) := by
  let r := z * Real.sqrt v
  have hr : 0 ≤ r := mul_nonneg hz (Real.sqrt_nonneg _)
  have hNom : (gaussianReal 0 v).real (Icc (-r) r) = (gaussianReal 0 1).real (Icc (-z) z) :=
    congrArg ENNReal.toReal (NoisyBenchmark.gaussian_scaled_interval v hv z)
  rw [← hNom]
  have hCore : Icc (-r) r ⊆ Icc (d-(r+|d|)) (d+(r+|d|)) :=
    Icc_subset_Icc (by linarith only [le_abs_self d]) (by linarith only [neg_abs_le d])
  rcases lt_or_gt_of_ne hd with hLeft | hRight
  · -- d<0 时，右端点等于 r，左端点额外向左延伸。
    apply gaussian_real_lt_of_extra_strip hv
      (a := d-(r+|d|)) (b := -r)
    · rw [abs_of_neg hLeft]
      linarith
    · exact Set.disjoint_left.2 fun _ ha hb => hb.2.not_ge ha.1
    · refine Set.union_subset hCore ?_
      intro x hx
      exact ⟨hx.1.le, by linarith only [hx.2, hr, neg_abs_le d]⟩
  · -- d>0 时，左端点等于 -r，右端点额外向右延伸。
    apply gaussian_real_lt_of_extra_strip hv
      (a := r) (b := d+(r+|d|))
    · rw [abs_of_pos hRight]
      linarith
    · exact Set.disjoint_left.2 fun _ ha hb => hb.1.not_ge ha.2
    · refine Set.union_subset hCore ?_
      intro x hx
      exact ⟨by linarith only [hx.1, hr, le_abs_self d], hx.2.le⟩

end Overprecision.PeerBenchmark
