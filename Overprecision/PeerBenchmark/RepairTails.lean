import Overprecision.PeerBenchmark.ConditionalCoverage

/-!
# 固定加宽的限制：报告中心的误差有无界支持

报告中心仍用低估的参照噪声方差。真实中心与报告中心的差等于基准权重误差
乘上参照的意外部分。这是一个非退化高斯变量。因此无论固定半宽多大，
都会遇到正概率的信号状态，在这些状态下实际条件覆盖率低于目标。
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal BigOperators ProbabilityTheory Topology

namespace Overprecision.PeerBenchmark
open NoisyBenchmark (State modelLaw linearObs linearObs_hasGaussianLaw linearObs_mean
  linearObs_covariance_eq)
open NoisyBenchmark.Disclosure (ownVariance residualTaskVariance residualGain)

/-- 主观与真实的参照扣除权重之差。 -/
def centerLoadingGap (s l e u uHat : ℝ≥0) (w : ℝ) : ℝ :=
  Bias.benchmarkLoading s l e (totalNoise l uHat w) w -
    Bias.benchmarkLoading s l e (totalNoise l u w) w

/-- 真中心减报告中心的方差，由权重差的平方乘以基准意外的真实方差。 -/
def centerGapVariance (s l e u uHat : ℝ≥0) (w : ℝ) : ℝ :=
  (centerLoadingGap s l e u uHat w)^2 * (residualTaskVariance s l e + totalNoise l u w)

private def gapWeights (t w b : ℝ) : Fin 5 → ℝ :=
  ![b*(1-t), -b*t, b*w, -b*t, b]

/-- [T1] 真实和主观点预测的差是均值零的高斯变量。利用前一节的中心差恒等式，
先将它写为五个独立成分的中心化线性组合，再计算方差。 -/
theorem centerGap_hasLaw (m : ℝ) (s l e u uHat : ℝ≥0) (w : ℝ)
    (hD : 0 < ownVariance s l e) :
    HasLaw (fun ω => centerGap m s l e u uHat w (observations w ω))
      (gaussianReal 0 (centerGapVariance s l e u uHat w).toNNReal) (modelLaw m s l e u) := by
  let t := (s : ℝ) / ownVariance s l e
  let b := centerLoadingGap s l e u uHat w
  let a := gapWeights t w b
  -- 五个系数依次对应任务、自己、对手、私人噪声和公共噪声。
  have heq : (fun ω => centerGap m s l e u uHat w (observations w ω)) =
      fun ω => linearObs a ω - a 0*m := by
    funext ω
    rw [centerGap_eq m s l e u uHat w (observations w ω) hD.ne']
    change b * ((ω 0 + ω 4 + w * ω 2 - m) -
      t * (ω 0 + ω 1 + ω 3 - m)) = (∑ j : Fin 5, a j * ω j) - a 0*m
    simp [a, gapWeights, Fin.sum_univ_succ]
    ring
  let P := modelLaw m s l e u
  have hG := linearObs_hasGaussianLaw m s l e u a
  have hvar : Var[linearObs a; P] = centerGapVariance s l e u uHat w := by
    -- 逐项以系数平方乘原始方差，再将任务和私人噪声项合并成 σ。
    rw [← covariance_self hG.aemeasurable, linearObs_covariance_eq]
    unfold centerGapVariance totalNoise residualTaskVariance
    change b*(1-t)*(b*(1-t))*(s : ℝ) + (-b*t)*(-b*t)*l + (b*w)*(b*w)*l +
        (-b*t)*(-b*t)*e + b*b*u =
      b^2 * ((s : ℝ) * (l+e)/ownVariance s l e + ((u : ℝ) + w^2*l))
    dsimp only [t]
    field_simp [hD.ne']
    unfold ownVariance
    ring
  have hL : HasLaw (linearObs a)
      (gaussianReal (a 0*m) (centerGapVariance s l e u uHat w).toNNReal) P := by
    refine ⟨hG.aemeasurable, ?_⟩
    rw [hG.map_eq_gaussianReal, hvar]
    have hmean := linearObs_mean m s l e u a
    rw [hmean]
  rw [heq]
  simpa only [sub_self] using gaussianReal_sub_const hL (a 0*m)

/-- [T2] 低估噪声时，参照得分被过重扣除。这给出严格正的权重差，以及非退化的中心误差。 -/
theorem centerGapVariance_pos (s l e u uHat : ℝ≥0) (w : ℝ)
    (hs : 0 < s) (hl : 0 < l) (hw : 0 ≤ w) (hu : uHat < u) :
    0 < centerGapVariance s l e u uHat w := by
  have hD : 0 < ownVariance s l e := by unfold ownVariance; positivity
  have hσ : 0 < residualTaskVariance s l e := by unfold residualTaskVariance; positivity
  have hden (v : ℝ≥0) : 0 < residualTaskVariance s l e + totalNoise l v w := by
    unfold totalNoise
    positivity
  have hγ : 0 < Bias.benchmarkGain s l e w := by
    unfold Bias.benchmarkGain residualGain
    positivity
  have huR : (uHat : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have htot : totalNoise l uHat w < totalNoise l u w := by
    unfold totalNoise
    linarith only [huR]
  have hb : 0 < centerLoadingGap s l e u uHat w := by
    unfold centerLoadingGap
    rw [PrecisionGap.loading_gap (hden u).ne' (hden uHat).ne']
    exact div_pos (mul_pos hγ (sub_pos.mpr htot)) (mul_pos (hden u) (hden uHat))
  unfold centerGapVariance
  exact mul_pos (sq_pos_of_pos hb) (hden u)

/-- [T3] 再大的正向中心误差也有严格正的概率。非退化高斯的密度在整条实线上为正。 -/
theorem centerGap_Ioi_pos (m : ℝ) (s l e u uHat : ℝ≥0) (w : ℝ)
    (hs : 0 < s) (hl : 0 < l) (hw : 0 ≤ w) (hu : uHat < u) (A : ℝ) :
    0 < modelLaw m s l e u {ω | A < centerGap m s l e u uHat w (observations w ω)} := by
  have hD : 0 < ownVariance s l e := by unfold ownVariance; positivity
  let v := (centerGapVariance s l e u uHat w).toNNReal
  have hv : v ≠ 0 := (Real.toNNReal_pos.2 (centerGapVariance_pos s l e u uHat w hs hl hw hu)).ne'
  have h := centerGap_hasLaw m s l e u uHat w hD
  change 0 < modelLaw m s l e u
      ((fun ω => centerGap m s l e u uHat w (observations w ω)) ⁻¹' Ioi A)
  rw [← Measure.map_apply_of_aemeasurable h.aemeasurable measurableSet_Ioi, h.map_eq]
  -- 右尾若为零，反向绝对连续性会迫使实数的整条右半线 Lebesgue 测度也为零。
  apply bot_lt_iff_ne_bot.mpr
  intro hzero
  have hvol := (gaussianReal_absolutelyContinuous' 0 hv) hzero
  rw [Real.volume_Ioi] at hvol
  exact ENNReal.top_ne_zero hvol

/-- [T4] 半宽固定时，将区间不断向右平移，区间概率最终小于任意正的 q。
先让整个右尾的质量小于 q，再选取偏移门槛，使固定半宽区间完全落入该右尾。 -/
theorem fixedRadius_eventually_below (v : ℝ≥0) (a : ℝ) {q : ℝ} (hq : 0 < q) :
    ∃ A : ℝ, ∀ d > A, (gaussianReal 0 v).real (Icc (d-a) (d+a)) < q := by
  let μ := gaussianReal 0 v
  let tails : ℕ → Set ℝ := fun j => Ioi (j : ℝ)
  have hinter : (⋂ j, tails j) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨j, hj⟩ := exists_nat_gt x
    exact (not_lt_of_ge hj.le) ((mem_iInter.mp hx) j)
  have hmono : Antitone tails := by
    intro i j hij x hx
    exact (show (i : ℝ) ≤ (j : ℝ) by exact_mod_cast hij).trans_lt hx
  have ht : Tendsto (fun j => μ (tails j)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μ)
      (s := tails) (fun _ => measurableSet_Ioi.nullMeasurableSet) hmono
      ⟨0, measure_ne_top _ _⟩
    simpa only [hinter, measure_empty, Function.comp_def] using h
  have hq' : 0 < ENNReal.ofReal q := ENNReal.ofReal_pos.mpr hq
  have he : ∀ᶠ j in (atTop : Filter ℕ), μ (tails j) < ENNReal.ofReal q :=
    ht.eventually (gt_mem_nhds hq')
  obtain ⟨j,hj⟩ := he.exists
  have hj' : μ.real (tails j) < q := by
    have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hj
    simpa only [Measure.real, ENNReal.toReal_ofReal hq.le] using h
  refine ⟨(j : ℝ)+a, fun d hd => ?_⟩
  have hsub : Icc (d-a) (d+a) ⊆ tails j := by
    intro x hx
    exact ((lt_sub_iff_add_lt).2 hd).trans_le hx.1
  exact (measureReal_mono hsub).trans_lt hj'

/-- [T5] 固定半宽时，在真实信号分布下有正概率低于目标覆盖率。
把 T4 的右尾门槛代入 T3，即得到一组正概率的失败信号。 -/
theorem fixedRadius_fail_frequently (m : ℝ) (s l e u uHat : ℝ≥0) (w : ℝ)
    (hs : 0 < s) (hl : 0 < l) (hw : 0 ≤ w) (hu : uHat < u)
    (v : ℝ≥0) (a : ℝ) {q : ℝ} (hq : 0 < q) :
    ∃ᵐ ω ∂modelLaw m s l e u,
      let d := centerGap m s l e u uHat w (observations w ω)
      (gaussianReal 0 v).real (Icc (d-a) (d+a)) < q := by
  obtain ⟨A,hA⟩ := fixedRadius_eventually_below v a hq
  have hbig : ∃ᵐ ω ∂modelLaw m s l e u,
      A < centerGap m s l e u uHat w (observations w ω) :=
    frequently_ae_iff.mpr (centerGap_Ioi_pos m s l e u uHat w hs hl hw hu A).ne'
  exact hbig.mono fun _ hω => hA _ hω

end Overprecision.PeerBenchmark
