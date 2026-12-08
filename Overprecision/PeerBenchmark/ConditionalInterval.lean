import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.CondDistrib

/-!
# 信号独立残差的条件区间概率

给定观察量 Z，独立残差 X 的分布不随信号变化。区间中心却可以是 Z 的函数。
这里从联合推前测度和正规条件分布得出条件命中概率，允许每个信号值使用不同区间。
-/

open MeasureTheory ProbabilityTheory Set Filter

namespace Overprecision.PeerBenchmark

/-- 独立使联合律分解为边际律的乘积。这个积可由一个恒定的条件概率核得到，
故真实的正规条件分布与恒定核在观察量的分布下几乎处处相同。 -/
theorem condDistrib_eq_const_of_indep {Ω β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace γ]
    [StandardBorelSpace γ] [Nonempty γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → γ} {Z : Ω → β}
    (hX : Measurable X) (hZ : Measurable Z) (hindep : IndepFun X Z P) :
    condDistrib X Z P =ᵐ[P.map Z] Kernel.const β (P.map X) := by
  apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hZ hX
  rw [Measure.compProd_const]
  exact hindep.symm.map_prod_eq_prod_map_map hZ.aemeasurable hX.aemeasurable

/-- 对任意可积的信号—残差函数，给定信号后只需用残差的边际律对第二个坐标积分。 -/
theorem condExp_pair_of_indep {Ω β γ F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace γ]
    [StandardBorelSpace γ] [Nonempty γ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → γ} {Z : Ω → β}
    {f : β × γ → F}
    (hX : Measurable X) (hZ : Measurable Z) (hindep : IndepFun X Z P)
    (hf : StronglyMeasurable f) (hint : Integrable (fun ω => f (Z ω, X ω)) P) :
    P[fun ω => f (Z ω, X ω) | MeasurableSpace.comap Z ‹MeasurableSpace β›] =ᵐ[P]
      fun ω => ∫ x, f (Z ω, x) ∂(P.map X) := by
  -- 先用条件分布表示条件期望，再把核的几乎处处等式拉回原概率空间。
  have hcond := condExp_prod_ae_eq_integral_condDistrib hZ hX.aemeasurable hf hint
  have hconst := ae_of_ae_map hZ.aemeasurable (condDistrib_eq_const_of_indep hX hZ hindep)
  filter_upwards [hcond, hconst] with ω hω hk
  rw [hω, hk, Kernel.const_apply]

/-- 给定信号后，中心与半宽都可以随信号调整。条件命中率仍是独立残差在该区间中的
边际概率。等式按真实概率几乎处处理解。 -/
theorem condExp_interval_width_of_indep {Ω β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {Z : Ω → β} {c a : β → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hc : Measurable c) (ha : Measurable a)
    (hindep : IndepFun X Z P) :
    P[(Set.indicator {ω | X ω ∈ Set.Icc (c (Z ω)-a (Z ω)) (c (Z ω)+a (Z ω))}
        (fun _ => (1 : ℝ))) | MeasurableSpace.comap Z ‹MeasurableSpace β›] =ᵐ[P]
      fun ω => (P.map X).real (Set.Icc (c (Z ω)-a (Z ω)) (c (Z ω)+a (Z ω))) := by
  -- 在信号×残差空间把命中写成两条可测的端点不等式。
  let hits : Set (β × ℝ) := {z | z.2 ∈ Icc (c z.1 - a z.1) (c z.1 + a z.1)}
  have hhits : MeasurableSet hits := by
    exact (measurableSet_le ((hc.sub ha).comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd ((hc.add ha).comp measurable_fst))
  let f : β × ℝ → ℝ := hits.indicator fun _ => 1
  have hf : StronglyMeasurable f := stronglyMeasurable_const.indicator hhits
  have hind : (fun ω => f (Z ω, X ω)) =
      (Set.indicator {ω | X ω ∈ Icc (c (Z ω)-a (Z ω)) (c (Z ω)+a (Z ω))}
        (fun _ => (1 : ℝ))) := by
    ext ω
    simp [f, hits, Set.indicator_apply]
  have hint : Integrable (fun ω => f (Z ω, X ω)) P := by
    rw [hind]
    have hpair : Measurable (fun ω => (Z ω, X ω)) := hZ.prodMk hX
    exact (integrable_const _).indicator (hpair hhits)
  -- 应用独立残差的条件积分公式。固定信号后，积分仅是该区间指示函数的期望。
  have h := condExp_pair_of_indep hX hZ hindep hf hint
  rw [hind] at h
  filter_upwards [h] with ω hω
  have hslice : (fun x => f (Z ω, x)) =
      (Icc (c (Z ω)-a (Z ω)) (c (Z ω)+a (Z ω))).indicator (fun _ => (1 : ℝ)) := by
    ext x
    simp [f, hits, Set.indicator_apply]
  rw [hω, hslice]
  exact integral_indicator_one measurableSet_Icc

/-- 固定半宽是信号可测区间的常数特例。 -/
theorem condExp_interval_of_indep {Ω β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {Z : Ω → β} {c : β → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hc : Measurable c)
    (hindep : IndepFun X Z P) (r : ℝ) :
    P[(Set.indicator {ω | X ω ∈ Set.Icc (c (Z ω)-r) (c (Z ω)+r)}
        (fun _ => (1 : ℝ))) | MeasurableSpace.comap Z ‹MeasurableSpace β›] =ᵐ[P]
      fun ω => (P.map X).real (Set.Icc (c (Z ω)-r) (c (Z ω)+r)) :=
  condExp_interval_width_of_indep (a := fun _ : β => r) hX hZ hc measurable_const hindep

end Overprecision.PeerBenchmark
