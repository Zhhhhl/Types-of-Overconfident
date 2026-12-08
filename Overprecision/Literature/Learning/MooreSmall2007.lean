import Overprecision.Literature.Foundations.MooreHealy2008

/-!
# Moore and Small (2007): differential information about own and peer performance

Source: D. A. Moore and D. A. Small, *Error and Bias in Comparative Judgment: On Being
Both Better and Worse Than We Think We Are*, JPSP 92(6), 972–989, DOI
10.1037/0022-3514.92.6.972. Experiment 2, pp. 981–983, Table 3 and Figure 5.
https://faculty.wharton.upenn.edu/wp-content/uploads/2012/04/Moore-and-Small-2007.pdf

【原文实证】难度 × 无反馈／本人分数／同伴平均分。直接比较的难度对齐指标在自己反馈组
高于对照，在他人反馈组低于对照。该指标概括比较判断的难度效应；这里另用扣除实际差的
条件平均分数差作数学指标。实验2的判断指标包括直接比较、点估计和下注。

【补充推导】沿用本地 Moore–Healy 模块的同一个联合高斯模型，比较仅观察带噪自我信号
σ(Yᵢ) 与仅观察准确本人分数 σ(Xᵢ) 两个信息情景。真实表现及其联合概率保持同一个模型。
在原文第981页的两名学生类比中，同伴的基准是一个对称同伴的准确分数 Xⱼ。模型也纳入
两份准确分数的联合揭示。实验2的同伴信息取历史同伴平均分，有别于类比中的单一同伴成绩。
本文的严格比较适用于任务条件平均误差的绝对值，无实验系数拟合。
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Overprecision.Literature.MooreSmall2007

open MooreHealy2008 MooreHealy2008.MHJoint

/-- 【MS07-1】准确自身分数下，对真实自身分数的条件期望等于分数本身。 -/
theorem exact_self_condExp (m : ℝ) (vS vL vE : ℝ≥0) :
    (modelLaw m vS vL vE)[selfScore | taskSigma selfScore] = selfScore :=
  condExp_task_self (modelLaw m vS vL vE) (linearObs_measurable _)
    (linearObs_gaussian _ _ _).integrable

/-- 真正用来比较干预的绝对误差：先按自身准确分数估计，再按任务状态平均。 -/
def exactSelfEstimationBias (m : ℝ) (vS vL vE : ℝ≥0) : State → ℝ :=
  (modelLaw m vS vL vE)[
    (fun ω => ((modelLaw m vS vL vE)[selfScore | taskSigma selfScore]) ω - selfScore ω) |
    taskSigma task]

/-- 【MS07-2】知道自身准确分数后，绝对估计误差及其任务条件平均均为零。 -/
theorem exact_self_estimation_bias_zero (m : ℝ) (vS vL vE : ℝ≥0) :
    exactSelfEstimationBias m vS vL vE = 0 := by
  unfold exactSelfEstimationBias
  rw [exact_self_condExp]
  simp [← Pi.zero_def]

/-- 已知自身准确分数时的相对误差，预测差减去真实分数差。 -/
def exactSelfPlacementBias (m : ℝ) (vS vL vE : ℝ≥0) : State → ℝ :=
  (modelLaw m vS vL vE)[
    (fun ω => selfScore ω - ((modelLaw m vS vL vE)[otherScore | taskSigma selfScore]) ω -
      (selfScore ω - otherScore ω)) | taskSigma task]

/-- 【MS07-3】在已知本人成绩的基准下，平均相对误差系数为 vL/(vS+vL)。
这个系数来自既有联合高斯的真正嵌套条件期望，而不是实验回归系数。 -/
theorem exact_self_placement_bias (m : ℝ) (vS vL vE : ℝ≥0)
    (hV : 0 < (vS : ℝ) + vL) :
    exactSelfPlacementBias m vS vL vE =ᵐ[modelLaw m vS vL vE]
      fun ω => (vL : ℝ) / ((vS : ℝ) + vL) * (task ω - m) :=
  posterior_placement_error_by_task m vS vL vE hV

/-- 【MS07-4】同一模型下的干预取舍。对 S≠m，给出准确自我分数严格减少绝对估计
误差幅度，却严格增加相对判断误差幅度。幅度是条件平均后取绝对值，即 |E[误差|S]|。
困难任务的相对误差为负；幅度增加在该区域意味着低置加深。 -/
theorem exact_self_feedback_tradeoff (m : ℝ) (vS vL vE : ℝ≥0)
    (hL : 0 < (vL : ℝ)) (hE : 0 < (vE : ℝ)) :
    ∀ᵐ ω ∂modelLaw m vS vL vE, task ω ≠ m →
      |exactSelfEstimationBias m vS vL vE ω| < |taskEstimationBias m vS vL vE ω| ∧
      |taskInterimPlacementBias m vS vL vE ω| < |exactSelfPlacementBias m vS vL vE ω| := by
  have hV : 0 < (vS : ℝ) + vL := add_pos_of_nonneg_of_pos vS.coe_nonneg hL
  have hD : 0 < (vS : ℝ) + vL + vE := add_pos hV hE
  have hα : 0 < correctedPriorWeight vS vL vE := div_pos hE hD
  have hinterim : (vL : ℝ) / ((vS : ℝ) + vL + vE) < (vL : ℝ) / ((vS : ℝ) + vL) :=
    div_lt_div_of_pos_left hL hV (lt_add_of_pos_right _ hE)
  have hp' : taskInterimPlacementBias m vS vL vE =ᵐ[modelLaw m vS vL vE]
      fun ω => (vL : ℝ) / ((vS : ℝ) + vL + vE) * (task ω - m) :=
    interim_placement_error_by_task m vS vL vE hD
  have he' : taskEstimationBias m vS vL vE =ᵐ[modelLaw m vS vL vE]
      fun ω => correctedPriorWeight vS vL vE * (m - task ω) :=
    self_estimation_error_by_task m vS vL vE hD
  filter_upwards [he', hp', exact_self_placement_bias m vS vL vE hV] with ω he hp hpost htask
  rw [exact_self_estimation_bias_zero, he, hp, hpost]
  constructor
  · simpa using (abs_pos.mpr (mul_ne_zero hα.ne' (sub_ne_zero.mpr htask.symm)))
  · rw [abs_mul, abs_mul, abs_of_pos (div_pos hL hD), abs_of_pos (div_pos hL hV)]
    exact mul_lt_mul_of_pos_right hinterim (abs_pos.mpr (sub_ne_zero.mpr htask))

/-- 信息集由两份共同可见的准确成绩生成。 -/
abbrev bothScoresInfo : MeasurableSpace State :=
  MeasurableSpace.comap (fun ω => (selfScore ω, otherScore ω)) inferInstance

/-- 【MS07-5】同时揭示两份准确成绩时，两人的条件预测均等于实际成绩。
这里使用可测投影。给出同一个比较对象的精确成绩，是补充模型中的对称信息基准。 -/
theorem exact_both_condExp (m : ℝ) (vS vL vE : ℝ≥0) :
    (modelLaw m vS vL vE)[selfScore | bothScoresInfo] = selfScore ∧
    (modelLaw m vS vL vE)[otherScore | bothScoresInfo] = otherScore := by
  have hself : Measurable selfScore := linearObs_measurable _
  have hother : Measurable otherScore := linearObs_measurable _
  have hPair : Measurable (fun ω => (selfScore ω, otherScore ω)) :=
    hself.prodMk hother
  have hle : bothScoresInfo ≤ (inferInstance : MeasurableSpace State) := hPair.comap_le
  have hp : Measurable[bothScoresInfo] (fun ω => (selfScore ω, otherScore ω)) :=
    measurable_iff_comap_le.mpr le_rfl
  constructor
  · exact condExp_of_stronglyMeasurable hle (measurable_fst.comp hp).stronglyMeasurable
      (linearObs_gaussian _ _ _).integrable
  · exact condExp_of_stronglyMeasurable hle (measurable_snd.comp hp).stronglyMeasurable
      (linearObs_gaussian _ _ _).integrable

/-- 【MS07-6】对称精确反馈消去真实相对分数差的误差，也消去任务条件平均误差。 -/
theorem exact_both_placement_bias_zero (m : ℝ) (vS vL vE : ℝ≥0) :
    (modelLaw m vS vL vE)[
      (fun ω => ((modelLaw m vS vL vE)[selfScore | bothScoresInfo]) ω -
        ((modelLaw m vS vL vE)[otherScore | bothScoresInfo]) ω -
        (selfScore ω - otherScore ω)) | taskSigma task] = 0 := by
  obtain ⟨hs, ho⟩ := exact_both_condExp m vS vL vE
  rw [hs, ho]
  simp [← Pi.zero_def]

/-- 【MS07-7】原文第981页的两名学生类比：只知准确的同伴分数时，自己的成绩反而回归先验。
在对称高斯模型里，交换观察对象后，斜率仍为 vS/(vS+vL)。 -/
theorem self_condExp_exact_peer (m : ℝ) (vS vL vE : ℝ≥0)
    (hV : 0 < (vS : ℝ) + vL) :
    (modelLaw m vS vL vE)[selfScore | taskSigma otherScore] =ᵐ[modelLaw m vS vL vE]
      fun ω => m + (vS : ℝ) / ((vS : ℝ) + vL) * (otherScore ω - m) := by
  have hg := linearObs_pair_gaussian (modelMeans m) (modelVariances vS vL vE)
    ![1, 1, 0, 0] ![1, 0, 1, 0]
  have hCov : covariance selfScore otherScore (modelLaw m vS vL vE) = vS := by
    rw [covariance_comm, other_self_covariance]
  have hVar : ProbabilityTheory.variance otherScore (modelLaw m vS vL vE) =
      (vS : ℝ) + vL := by
    change ProbabilityTheory.variance (linearObs _) (jointLaw _ _) = _
    rw [linearObs_variance]
    simp [modelVariances, Fin.sum_univ_succ]
  have h := MHRegression.gaussian_condExp_regression (X := selfScore) (Y := otherScore)
    (P := modelLaw m vS vL vE) hg (linearObs_measurable _) (linearObs_measurable _)
    (by rw [hVar]; exact hV.ne')
  simpa only [hCov, hVar, selfScore_mean, otherScore_mean] using h

/-- 【MS07-8】只知准确的同伴分数时的任务条件平均相对误差等于
−(vL/(vS+vL))(S−m)，与只知道准确自身分数时的方向相反。证明先消去预测差与实际差中
共同包含的已知同伴分数，再用“同一任务下两人的平均分均为 S”。 -/
theorem exact_peer_placement_bias (m : ℝ) (vS vL vE : ℝ≥0)
    (hV : 0 < (vS : ℝ) + vL) :
    (modelLaw m vS vL vE)[
      (fun ω => ((modelLaw m vS vL vE)[selfScore | taskSigma otherScore]) ω - otherScore ω -
        (selfScore ω - otherScore ω)) | taskSigma task] =ᵐ[modelLaw m vS vL vE]
      fun ω => -((vL : ℝ) / ((vS : ℝ) + vL) * (task ω - m)) := by
  let P := modelLaw m vS vL vE
  let b : ℝ := (vS : ℝ) / ((vS : ℝ) + vL)
  have hxi : P[selfScore | taskSigma task] =ᵐ[P] task := by
    rw [task_eq_coord, selfScore_eq_coords]
    exact condExp_task_score P (coordinate_measurable 0) (coordinate_measurable 1)
      (model_coord_indep_task m vS vL vE 1 (by decide))
      (model_coord_zero_mean m vS vL vE 1 (by decide))
      (model_coord_integrable m vS vL vE 0) (model_coord_integrable m vS vL vE 1)
  have hxj : P[otherScore | taskSigma task] =ᵐ[P] task := by
    rw [task_eq_coord, otherScore_eq_coords]
    exact condExp_task_score P (coordinate_measurable 0) (coordinate_measurable 2)
      (model_coord_indep_task m vS vL vE 2 (by decide))
      (model_coord_zero_mean m vS vL vE 2 (by decide))
      (model_coord_integrable m vS vL vE 0) (model_coord_integrable m vS vL vE 2)
  have hchange :
      (fun ω => (P[selfScore | taskSigma otherScore]) ω - otherScore ω -
        (selfScore ω - otherScore ω)) =ᵐ[P]
      (fun ω => m - b * m + b * otherScore ω) - selfScore := by
    filter_upwards [self_condExp_exact_peer m vS vL vE hV] with ω h
    simp only [Pi.sub_apply, h, b, P]
    ring
  have hX : Integrable selfScore P := (linearObs_gaussian _ _ _).integrable
  have hJ : Integrable otherScore P := (linearObs_gaussian _ _ _).integrable
  have hM : Measurable task := linearObs_measurable _
  have ha := condExp_task_affine P hM hJ (m - b * m) b
  have hd : P[((fun ω => m - b * m + b * otherScore ω) - selfScore) | taskSigma task] =ᵐ[P]
      fun ω => (P[(fun ω => m - b * m + b * otherScore ω) | taskSigma task]) ω -
        (P[selfScore | taskSigma task]) ω :=
    condExp_sub (μ := P) ((integrable_const (m - b * m)).add (hJ.const_mul b)) hX
      (taskSigma task)
  apply (condExp_congr_ae (m := taskSigma task) hchange).trans
  filter_upwards [ha, hd, hxi, hxj] with ω ha' hd' hi' hj'
  rw [hd', ha', hi', hj']
  dsimp [b]
  field_simp [hV.ne']
  ring

end Overprecision.Literature.MooreSmall2007
