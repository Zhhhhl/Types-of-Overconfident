import Overprecision.Literature.Foundations.MooreHealy2008
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

/-!
# 任务基准披露与相对表现预测

补充研究模型。沿用 Moore–Healy 模型中的真实联合测度 P，不改变真实相对表现
T=X_i−X_j=L_i−L_j。决策者选择线性预测权重 k。基础信息只有自身信号 Y，
报告 k(Y−m)；如果准确公开共同任务因素 S，允许报告 k(Y−S)。若另一个信息方案
只使用自己准确成绩 X_i，报告 k(X_i−m)。这些是明确给定的报告类与信息比较。

总体平方预测损失 R=E[(报告−T)²]，任务条件平方偏差 B=E[(E[报告−T|σ(S)])²]。
B 衡量共同任务层面的系统偏差，单位与 MSE 相同，不是方差型过度精确或区间欠覆盖。
vS、vL、vE 为任务、个体和信号噪声方差。所有方案用同一 P、同一 T 结算。

证明顺序：真实风险积分 → 任务条件偏差积分 → 配方与等号条件 →
预算与惩罚下的最优权重 → 比较两种信息内容 → 固定真实分布下的噪声误报。
原始模型与作者更正见 MooreHealy2008.lean。新增规则、目标和比较均为补充推导。
证明组织参考 OpenAI Math GaussianPropeller/Dual.lean 的 value_merge 与
negative_inner_of_minimal。这里用本地概率对象、配方及可行候选独立完成证明。
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Overprecision.FeedbackDesign
open Overprecision.Literature.MooreHealy2008
open Overprecision.Literature.MooreHealy2008.MHJoint

/-! ## 同一概率下的平方损失 -/


/-- [RM1] 线性组合的中心二阶矩，用四个分量各自的方差计算。
第 0 个坐标 S 的均值为 m，其余三个坐标的均值为零，因此线性组合均值为 a₀m。 -/
theorem centeredLinear_secondMoment (m : ℝ) (vS vL vE : ℝ≥0) (a : Fin 4 → ℝ) :
    (∫ ω, (linearObs a ω - a 0 * m) ^ 2 ∂modelLaw m vS vL vE) =
      (a 0)^2 * (vS : ℝ) + (a 1)^2 * vL + (a 2)^2 * vL + (a 3)^2 * vE := by
  -- 1. 对线性观察量取期望，只有共同任务 S 的项留下。
  have hm : (∫ ω, linearObs a ω ∂modelLaw m vS vL vE) = a 0 * m := by
    change (∫ ω, linearObs a ω ∂jointLaw _ _) = _
    rw [linearObs_mean]
    simp [modelMeans, Fin.sum_univ_succ]
  -- 2. 积分减去的 a₀m 是准确均值，因而左边是 Mathlib 的方差。
  rw [← hm, ← ProbabilityTheory.variance_eq_integral (linearObs_measurable a).aemeasurable]
  -- 3. 坐标独立使混合项为零。四项对角方差相加后改写为平方形式。
  change ProbabilityTheory.variance (linearObs a) (jointLaw _ _) = _
  rw [linearObs_variance]
  simp [modelVariances, Fin.sum_univ_succ, pow_two, add_assoc]

/-- 从自身信号预测真实分差。误差定义为预测减实际，保留其有符号含义。 -/
def rawPlacementError (m k : ℝ) : State → ℝ :=
  fun ω => k * (signal ω - m) - (selfScore ω - otherScore ω)

/-- 公开自身信号时的实际 MSE。 -/
def rawPlacementRisk (m : ℝ) (vS vL vE : ℝ≥0) (k : ℝ) : ℝ :=
  ∫ ω, rawPlacementError m k ω ^ 2 ∂modelLaw m vS vL vE

/-- 公开自身准确成绩时的实际 MSE。 -/
def exactOwnPlacementRisk (m : ℝ) (vS vL vE : ℝ≥0) (k : ℝ) : ℝ :=
  ∫ ω, (k * (selfScore ω - m) - (selfScore ω - otherScore ω)) ^ 2 ∂modelLaw m vS vL vE

/-- 公开任务状态后，预测利用从原信号减去任务成分的 Y−S。
保持同一个真实总体与同一个真实分差作损失基准。 -/
def benchmarkPlacementRisk (m : ℝ) (vS vL vE : ℝ≥0) (k : ℝ) : ℝ :=
  ∫ ω, (k * (signal ω - task ω) - (selfScore ω - otherScore ω)) ^ 2 ∂modelLaw m vS vL vE

/-- [RM2] 原信号预测误差是 k(S−m)+(k−1)Lᵢ+Lⱼ+kE。
先写成中心化线性组合，再应用 RM1，最后展开 (k−1)²。 -/
theorem rawPlacementRisk_eq (m : ℝ) (vS vL vE : ℝ≥0) (k : ℝ) :
    rawPlacementRisk m vS vL vE k =
      2 * (vL : ℝ) - 2 * k * vL + k ^ 2 * ((vS : ℝ) + vL + vE) := by
  have he : rawPlacementError m k = fun ω => linearObs ![k, k-1, 1, k] ω - k*m := by
    funext ω
    simp [rawPlacementError, selfScore_eq_coords, otherScore_eq_coords, signal_eq_coords,
      linearObs, coord, Fin.sum_univ_succ]
    all_goals ring
  unfold rawPlacementRisk
  rw [he]
  -- 插入四维权重 (k,k−1,1,k)。
  have h := centeredLinear_secondMoment m vS vL vE ![k, k-1, 1, k]
  simp at h
  rw [h]
  ring

/-- [RM3] 精确自身成绩的预报仍含共同任务 S，但误差不再包含 E。
用权重 (k,k−1,1,0) 代入 RM1。 -/
theorem exactOwnPlacementRisk_eq (m : ℝ) (vS vL vE : ℝ≥0) (k : ℝ) :
    exactOwnPlacementRisk m vS vL vE k =
      2 * (vL : ℝ) - 2 * k * vL + k ^ 2 * ((vS : ℝ) + vL) := by
  have he : (fun ω => k * (selfScore ω - m) - (selfScore ω - otherScore ω)) =
      fun ω => linearObs ![k, k-1, 1, 0] ω - k*m := by
    funext ω
    simp [selfScore_eq_coords, otherScore_eq_coords, linearObs, coord, Fin.sum_univ_succ]
    all_goals ring
  unfold exactOwnPlacementRisk
  simp_rw [congrFun he]
  have h := centeredLinear_secondMoment m vS vL vE ![k, k-1, 1, 0]
  simp at h
  rw [h]
  ring

/-- [RM4] 知道 S 时用 Y−S，误差中的任务项消失，权重是 (0,k−1,1,k)。
这使风险中的 k²vS 项消失。 -/
theorem benchmarkPlacementRisk_eq (m : ℝ) (vS vL vE : ℝ≥0) (k : ℝ) :
    benchmarkPlacementRisk m vS vL vE k =
      2 * (vL : ℝ) - 2 * k * vL + k ^ 2 * ((vL : ℝ) + vE) := by
  have he : (fun ω => k * (signal ω - task ω) - (selfScore ω - otherScore ω)) =
      fun ω => linearObs ![0, k-1, 1, k] ω := by
    funext ω
    simp [signal_eq_coords, task_eq_coord, selfScore_eq_coords, otherScore_eq_coords,
      linearObs, coord, Fin.sum_univ_succ]
    all_goals ring
  unfold benchmarkPlacementRisk
  simp_rw [congrFun he]
  have h := centeredLinear_secondMoment m vS vL vE ![0, k-1, 1, k]
  simp at h
  rw [h]
  ring

/-- [RM5] 任务平均误差函数 k(S−m) 的无条件二阶矩。
取权重 (k,0,0,0) 并按真实任务分布计算。 -/
theorem taskLoading_secondMoment (m : ℝ) (vS vL vE : ℝ≥0) (k : ℝ) :
    (∫ ω, (k * (task ω - m)) ^ 2 ∂modelLaw m vS vL vE) = k ^ 2 * (vS : ℝ) := by
  have he : (fun ω => k * (task ω - m)) = fun ω => linearObs ![k, 0, 0, 0] ω - k*m := by
    funext ω
    simp [task_eq_coord, linearObs, coord, Fin.sum_univ_succ]
    all_goals ring
  have h := centeredLinear_secondMoment m vS vL vE ![k, 0, 0, 0]
  simp at h
  simp_rw [congrFun he]
  exact h

/-! ## 按任务状态比较系统误差 -/

/-- 自己的信号相对先验均值的偏离乘斜率 k，再减去真实分差。
按任务状态平均后，个人分量和噪声平均为零，只保留 k(S−m)。 -/
theorem raw_error_condExp_task (m k : ℝ) (vS vL vE : ℝ≥0) :
    (modelLaw m vS vL vE)[
      (fun ω => k * (signal ω - m) - (selfScore ω - otherScore ω)) | taskSigma task] =ᵐ[
        modelLaw m vS vL vE] fun ω => k * (task ω - m) := by
  -- 第一步：把 S、Y、Xi、Xj 改写为联合概率空间上的坐标和。
  rw [task_eq_coord, signal_eq_coords, selfScore_eq_coords, otherScore_eq_coords]
  -- 第二步：真实分差是 (S+Li)−(S+Lj)=Li−Lj，共同任务成分抵消。
  have hgap : (fun ω => coord 0 ω + coord 1 ω - (coord 0 ω + coord 2 ω)) =
      fun ω => coord 1 ω - coord 2 ω := by
    funext ω
    ring
  have herr : (fun ω => k * (coord 0 ω + coord 1 ω + coord 3 ω - m) -
      (coord 0 ω + coord 1 ω - (coord 0 ω + coord 2 ω))) =
      fun ω => k * (coord 0 ω + coord 1 ω + coord 3 ω - m) - (coord 1 ω - coord 2 ω) :=
    congrArg (fun f => fun ω => k * (coord 0 ω + coord 1 ω + coord 3 ω - m) - f ω) hgap
  rw [herr]
  -- 第三步：应用本地已证的任务条件误差公式，逐项给出独立性、零均值和可积性。
  exact task_interim_placement_error (modelLaw m vS vL vE)
    (coordinate_measurable 0) (coordinate_measurable 1) (coordinate_measurable 2)
    (coordinate_measurable 3)
    (model_coord_indep_task m vS vL vE 1 (by decide))
    (model_coord_indep_task m vS vL vE 2 (by decide))
    (model_coord_indep_task m vS vL vE 3 (by decide))
    (model_coord_zero_mean m vS vL vE 1 (by decide))
    (model_coord_zero_mean m vS vL vE 2 (by decide))
    (model_coord_zero_mean m vS vL vE 3 (by decide))
    (model_coord_integrable m vS vL vE 0) (model_coord_integrable m vS vL vE 1)
    (model_coord_integrable m vS vL vE 2) (model_coord_integrable m vS vL vE 3) m k

/-- 把各任务平均误差平方后再跨任务平均，得到 k²vS。 -/
theorem raw_task_bias_sq (m k : ℝ) (vS vL vE : ℝ≥0) :
    (∫ ω, (((modelLaw m vS vL vE)[
      (fun η => k * (signal η - m) - (selfScore η - otherScore η)) |
        taskSigma task]) ω) ^ 2 ∂modelLaw m vS vL vE) = k ^ 2 * (vS : ℝ) := by
  -- 第一步：将条件期望中的几乎处处等式传入实际平方积分。
  calc
    _ = ∫ ω, (k * (task ω - m)) ^ 2 ∂modelLaw m vS vL vE := by
      apply integral_congr_ae
      filter_upwards [raw_error_condExp_task m k vS vL vE] with ω hω
      rw [hω]
    -- 第二步：复用同一概率模型下的任务成分中心二阶矩。
    _ = k ^ 2 * (vS : ℝ) := taskLoading_secondMoment m vS vL vE k

/-- 如果另知道确切的任务基准 S，改用 k(Y−S)；对任意斜率，各任务条件平均误差为零。 -/
theorem benchmark_error_condExp_task (m k : ℝ) (vS vL vE : ℝ≥0) :
    (modelLaw m vS vL vE)[
      (fun ω => k * (signal ω - task ω) - (selfScore ω - otherScore ω)) |
      taskSigma task] =ᵐ[modelLaw m vS vL vE] fun _ => 0 := by
  let P := modelLaw m vS vL vE
  let A : State → ℝ := fun ω => k * (signal ω - m) - (selfScore ω - otherScore ω)
  let C : State → ℝ := fun ω => k * (task ω - m)
  -- 第一步：基准扣除将原误差 A 减去可由任务状态确定的共同部分 C。
  have hsplit : (fun ω => k * (signal ω - task ω) - (selfScore ω - otherScore ω)) = A - C := by
    funext ω
    simp only [Pi.sub_def, A, C]
    ring
  have hY : Integrable signal P := (linearObs_gaussian _ _ _).integrable
  have hXi : Integrable selfScore P := (linearObs_gaussian _ _ _).integrable
  have hXj : Integrable otherScore P := (linearObs_gaussian _ _ _).integrable
  have hS : Integrable task P := (linearObs_gaussian _ _ _).integrable
  have hA : Integrable A P :=
    ((hY.sub (integrable_const m)).const_mul k).sub (hXi.sub hXj)
  have hC : Integrable C P := (hS.sub (integrable_const m)).const_mul k
  -- 第二步：C 是 S 的可测函数，故给定 S 后的条件期望仍等于 C。
  have hm : Measurable task := linearObs_measurable _
  have hCm : Measurable[taskSigma task] C := by
    have hs : Measurable[taskSigma task] task := measurable_iff_comap_le.mpr le_rfl
    exact (hs.sub measurable_const).const_mul k
  have hc : P[C | taskSigma task] = C :=
    condExp_of_stronglyMeasurable hm.comap_le hCm.stronglyMeasurable hC
  -- 第三步：条件期望的线性性给 E[A−C|S]=C−C=0。
  have ha : P[A | taskSigma task] =ᵐ[P] C := raw_error_condExp_task m k vS vL vE
  have hsub := condExp_sub (μ := P) hA hC (taskSigma task)
  rw [hsplit]
  filter_upwards [hsub, ha] with ω hω haω
  simpa only [Pi.sub_def, haω, hc, sub_self] using hω

/-- 基准扣除后，先按任务平均、再平方和积分的误差恰为零。 -/
theorem benchmark_task_bias_sq (m k : ℝ) (vS vL vE : ℝ≥0) :
    (∫ ω, (((modelLaw m vS vL vE)[
      (fun η => k * (signal η - task η) - (selfScore η - otherScore η)) |
        taskSigma task]) ω) ^ 2 ∂modelLaw m vS vL vE) = 0 := by
  -- 用按任务均值几乎处处为零，替换平方积分中的函数。
  calc
    _ = ∫ _ω, (0 : ℝ) ∂modelLaw m vS vL vE := by
      apply integral_congr_ae
      filter_upwards [benchmark_error_condExp_task m k vS vL vE] with ω hω
      simp only [hω, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    _ = 0 := integral_zero _ _

/-! ## 先求出精确风险差，再以等号条件证明最优 -/

/-- 平方风险的代数形式。L 是个人因素方差，D 是用于预测的信号方差。 -/
def riskPolynomial (L D k : ℝ) : ℝ := 2 * L - 2 * k * L + k^2 * D

/-- [FD1] 配方。先清分母，再把两边展开成相同多项式。
这里 L/D 是候选权重，D(k−L/D)² 是偏离候选值带来的损失。 -/
theorem risk_exact_slack {L D : ℝ} (hD : D ≠ 0) (k : ℝ) :
    riskPolynomial L D k = 2 * L - L^2 / D + D * (k - L / D)^2 := by
  unfold riskPolynomial
  field_simp [hD]
  ring

/-- [FD2] 先算出候选点偏差为零，再用平方项的非负性和等号条件证明唯一性。 -/
theorem risk_minimizer {L D : ℝ} (hD : 0 < D) (k : ℝ) :
    riskPolynomial L D (L / D) ≤ riskPolynomial L D k ∧
      (riskPolynomial L D (L / D) = riskPolynomial L D k ↔ k = L / D) := by
  rw [risk_exact_slack hD.ne' (L / D), risk_exact_slack hD.ne' k]
  simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
  refine ⟨le_add_of_nonneg_right (mul_nonneg hD.le (sq_nonneg _)), ?_⟩
  constructor
  · intro heq
    have hz : D * (k - L / D)^2 = 0 := by linarith
    have hs := (mul_eq_zero.mp hz).resolve_left hD.ne'
    nlinarith [sq_nonneg (k - L / D), hs]
  · rintro rfl
    simp

/-- [FD3] 加入 lam·S·k² 相当于增加二次项曲率，保持线性项不变。这里 S 是任务方差。 -/
theorem penalized_risk_eq (L D S lam k : ℝ) :
    riskPolynomial L D k + lam * (S * k^2) = riskPolynomial L (D + lam * S) k := by
  unfold riskPolynomial
  ring

/-- [FD4] 允许的任务偏差平方预算 B 转换成允许的区间 |k|≤√(B/S)。
正任务方差支持除法，非负预算支持实数平方根。 -/
theorem bias_budget_iff {S B : ℝ} (hS : 0 < S) (hB : 0 ≤ B) (k : ℝ) :
    S * k^2 ≤ B ↔ |k| ≤ Real.sqrt (B / S) := by
  -- sqrt(B/S)^2=B/S，乘回正的 S 后得到 B。
  have hsq : S * (Real.sqrt (B / S))^2 = B := by
    rw [Real.sq_sqrt (div_nonneg hB hS.le)]
    field_simp [hS.ne']
  calc
    S * k^2 ≤ B ↔ S * k^2 ≤ S * (Real.sqrt (B / S))^2 := by rw [hsq]
    _ ↔ k^2 ≤ (Real.sqrt (B / S))^2 := mul_le_mul_iff_of_pos_left hS
    -- 先把 k 换为 |k|，再比较两个非负量的平方。
    _ ↔ |k| ≤ Real.sqrt (B / S) := by
      rw [← sq_abs k, sq_le_sq₀ (abs_nonneg k) (Real.sqrt_nonneg _)]

/-- [FD5] 把非负无约束最优点 L/D 截断至 [−r,r]。同时证明可行、最优且唯一。
若 L/D 已可行，直接复用配方。若它超出上限，r 是所有可行点中离它最近的。 -/
theorem capped_risk_minimizer {L D r : ℝ}
    (hL : 0 ≤ L) (hD : 0 < D) (hr : 0 ≤ r) :
    let kStar := min (L / D) r
    |kStar| ≤ r ∧ ∀ k, |k| ≤ r →
      riskPolynomial L D kStar ≤ riskPolynomial L D k ∧
      (riskPolynomial L D kStar = riskPolynomial L D k ↔ k = kStar) := by
  have ht : 0 ≤ L / D := div_nonneg hL hD.le
  dsimp only
  by_cases h : L / D ≤ r
  · rw [min_eq_left h, abs_of_nonneg ht]
    exact ⟨h, fun k _ => risk_minimizer hD k⟩
  · have htr : r < L / D := lt_of_not_ge h
    rw [min_eq_right htr.le, abs_of_nonneg hr]
    refine ⟨le_rfl, fun k hk => ?_⟩
    have hkr : k ≤ r := (le_abs_self _).trans hk
    have hdist : 0 ≤ L / D - r := sub_nonneg.mpr htr.le
    -- r≤L/D，k≤r，因此偏离距离的平方比较也保持向右的方向。
    have hdiff : (r - L / D)^2 ≤ (k - L / D)^2 := by
      rw [show (r - L / D)^2 = (L / D - r)^2 by ring,
          show (k - L / D)^2 = (L / D - k)^2 by ring]
      exact (sq_le_sq₀ hdist (sub_nonneg.mpr (hkr.trans htr.le))).2 (by linarith)
    rw [risk_exact_slack hD.ne' r, risk_exact_slack hD.ne' k]
    refine ⟨add_le_add_right (mul_le_mul_of_nonneg_left hdiff hD.le) _, ?_⟩
    constructor
    · intro heq
      by_contra hne
      have hlt : k < r := lt_of_le_of_ne hkr hne
      have hsq : (r - L / D)^2 < (k - L / D)^2 := by
        rw [show (r - L / D)^2 = (L / D - r)^2 by ring,
            show (k - L / D)^2 = (L / D - k)^2 by ring]
        exact (sq_lt_sq₀ hdist (sub_nonneg.mpr (hkr.trans htr.le))).2 (by linarith)
      have hm := mul_lt_mul_of_pos_left hsq hD
      linarith
    · rintro rfl
      rfl

/-- [FD6] 比较两个最优风险的精确差值。把各自的平方偏差清零，通分后分子为
L²(D−A)。只要 L>0 且 A<D，较小信号方差 A 的最优风险严格更小。 -/
theorem optimal_risk_difference {L D A : ℝ} (hD : D ≠ 0) (hA : A ≠ 0) :
    riskPolynomial L D (L / D) - riskPolynomial L A (L / A) =
      L^2 * (D - A) / (A * D) := by
  rw [risk_exact_slack hD (L / D), risk_exact_slack hA (L / A)]
  simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
  field_simp [hD, hA]
  ring

/-- [FD7] 当预测对象与协方差相同且非零，两个最优风险的排序恰由信号方差决定。 -/
theorem optimal_risk_lt_iff {L D A : ℝ} (hL : 0 < L) (hD : 0 < D) (hA : 0 < A) :
    riskPolynomial L A (L / A) < riskPolynomial L D (L / D) ↔ A < D := by
  -- 将不等式变成差值为正，再消去正分母和正因子 L²。
  rw [← sub_pos, optimal_risk_difference hD.ne' hA.ne',
    div_pos_iff_of_pos_right (mul_pos hA hD), mul_pos_iff_of_pos_left (sq_pos_of_pos hL), sub_pos]

/-! ## 把风险与偏差积分接入信息选择 -/

/-- 对只用原始信号的预测，先条件于任务 S 求平均，再平方后跨任务平均。 -/
def rawTaskBias (m : ℝ) (vS vL vE : ℝ≥0) (k : ℝ) : ℝ :=
  ∫ ω, (((modelLaw m vS vL vE)[rawPlacementError m k | taskSigma task]) ω)^2
    ∂modelLaw m vS vL vE

/-- 基准扣除规则使用相同的任务条件平方偏差标准。 -/
def benchmarkTaskBias (m : ℝ) (vS vL vE : ℝ≥0) (k : ℝ) : ℝ :=
  ∫ ω, (((modelLaw m vS vL vE)[
    (fun η => k * (signal η - task η) - (selfScore η - otherScore η)) |
      taskSigma task]) ω)^2 ∂modelLaw m vS vL vE

/-- [FD8] 将真正的条件期望积分识别为任务方差乘权重平方。 -/
theorem rawTaskBias_eq (m : ℝ) (vS vL vE : ℝ≥0) (k : ℝ) :
    rawTaskBias m vS vL vE k = (vS : ℝ) * k^2 := by
  -- 条件期望先求值为 k(S−m)，交换乘积顺序以便下一步配方。
  unfold rawTaskBias
  rw [mul_comm (vS : ℝ) (k^2)]
  exact raw_task_bias_sq m k vS vL vE

/-- [FD9] 基准扣除消去任务条件偏差。 -/
theorem benchmarkTaskBias_eq (m : ℝ) (vS vL vE : ℝ≥0) (k : ℝ) :
    benchmarkTaskBias m vS vL vE k = 0 :=
  benchmark_task_bias_sq m k vS vL vE

/-- 决策者对总体 MSE 加上 lam 倍任务条件平方偏差。lam 为两种损失的相对价值。 -/
def rawObjective (m : ℝ) (vS vL vE : ℝ≥0) (lam k : ℝ) : ℝ :=
  rawPlacementRisk m vS vL vE k + lam * rawTaskBias m vS vL vE k

/-- [FD10] 把两个概率积分改写成带新曲率 D+λvS 的二次函数。 -/
theorem rawObjective_eq (m : ℝ) (vS vL vE : ℝ≥0) (lam k : ℝ) :
    rawObjective m vS vL vE lam k =
      riskPolynomial (vL : ℝ) ((vS : ℝ) + vL + vE + lam * vS) k := by
  rw [rawObjective, rawPlacementRisk_eq, rawTaskBias_eq]
  exact penalized_risk_eq vL ((vS : ℝ) + vL + vE) vS lam k

/-- [FD11] 软约束的最优政策和唯一性。所有候选 k 使用同一个真实概率模型。 -/
theorem raw_penalty_optimum (m : ℝ) (vS vL vE : ℝ≥0) {lam : ℝ}
    (hLam : 0 ≤ lam) (hD : 0 < (vS : ℝ) + vL + vE) (k : ℝ) :
    let kStar := (vL : ℝ) / ((vS : ℝ) + vL + vE + lam * vS)
    rawObjective m vS vL vE lam kStar ≤ rawObjective m vS vL vE lam k ∧
      (rawObjective m vS vL vE lam kStar = rawObjective m vS vL vE lam k ↔ k = kStar) := by
  -- 偏差惩罚非负，故配方中的曲率严格为正。
  have h := add_pos_of_pos_of_nonneg hD (mul_nonneg hLam vS.coe_nonneg)
  dsimp only
  simp only [rawObjective_eq]
  exact risk_minimizer h k

/-- [FD12] 硬约束的最优政策：把无约束权重截断到可承受的误差上限。
同时输出预算可行性、实际积分目标的最优性以及唯一性。 -/
theorem raw_budget_optimum (m : ℝ) (vS vL vE : ℝ≥0) {B : ℝ}
    (hS : 0 < (vS : ℝ)) (hB : 0 ≤ B) :
    let kStar := min ((vL : ℝ) / ((vS : ℝ) + vL + vE)) (Real.sqrt (B / vS))
    rawTaskBias m vS vL vE kStar ≤ B ∧ ∀ k, rawTaskBias m vS vL vE k ≤ B →
      rawPlacementRisk m vS vL vE kStar ≤ rawPlacementRisk m vS vL vE k ∧
      (rawPlacementRisk m vS vL vE kStar = rawPlacementRisk m vS vL vE k ↔ k = kStar) := by
  have hD : 0 < (vS : ℝ) + vL + vE :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hS vL.coe_nonneg) vE.coe_nonneg
  -- 首先将偏差预算化成对权重的约束，再把目标改写成风险多项式。
  dsimp only
  simp only [rawTaskBias_eq, bias_budget_iff hS hB, rawPlacementRisk_eq]
  exact capped_risk_minimizer vL.coe_nonneg hD (Real.sqrt_nonneg (B / (vS : ℝ)))

/-- [FD13] 不改权重，扣除精确任务基准的 MSE 节约恰等于原有任务平方偏差。
等式两边使用同一个 P。额外获得的信息只有 S，比较目标始终为 X_i−X_j。 -/
theorem benchmark_fixed_slope_gain (m : ℝ) (vS vL vE : ℝ≥0) (k : ℝ) :
    rawPlacementRisk m vS vL vE k - benchmarkPlacementRisk m vS vL vE k =
      rawTaskBias m vS vL vE k := by
  -- 展开三个已完成的概率积分，消去基准前后相同的个人成分项。
  rw [rawPlacementRisk_eq, benchmarkPlacementRisk_eq, rawTaskBias_eq]
  ring

/-- [FD14] 基准披露的两部分收益。先固定旧权重扣掉任务成分，再调整权重。
第一项是精确校准收益，第二项是依新信息重选权重带来的额外 MSE 收益。 -/
theorem benchmark_gain_decomposition (m : ℝ) (vS vL vE : ℝ≥0) (k : ℝ)
    (hA : 0 < (vL : ℝ) + vE) :
    rawPlacementRisk m vS vL vE k -
        benchmarkPlacementRisk m vS vL vE ((vL : ℝ) / (vL + vE)) =
      rawTaskBias m vS vL vE k + ((vL : ℝ) + vE) * (k - (vL : ℝ) / (vL + vE))^2 := by
  -- 加减同一权重下的基准风险，将总收益分成两个可核对的差值。
  have hFixed := benchmark_fixed_slope_gain m vS vL vE k
  have hOpt : benchmarkPlacementRisk m vS vL vE k -
      benchmarkPlacementRisk m vS vL vE ((vL : ℝ) / (vL + vE)) =
      ((vL : ℝ) + vE) * (k - (vL : ℝ) / (vL + vE))^2 := by
    simp only [benchmarkPlacementRisk_eq]
    change riskPolynomial (vL : ℝ) ((vL : ℝ) + vE) k -
      riskPolynomial (vL : ℝ) ((vL : ℝ) + vE) ((vL : ℝ) / (vL + vE)) = _
    rw [risk_exact_slack hA.ne' k, risk_exact_slack hA.ne' ((vL : ℝ) / (vL + vE))]
    simp
  linarith

/-- [FD15] 若只能选一项披露，任务基准的最优 MSE 严格小于准确自评分数的最优 MSE，
当且仅当自身信号噪声 vE 小于共同任务方差 vS。两个备选都重新优化自己的权重。 -/
theorem benchmark_beats_exact_own_iff (m : ℝ) (vS vL vE : ℝ≥0) (hL : 0 < (vL : ℝ)) :
    benchmarkPlacementRisk m vS vL vE ((vL : ℝ) / (vL + vE)) <
      exactOwnPlacementRisk m vS vL vE ((vL : ℝ) / ((vS : ℝ) + vL)) ↔
      vE < vS := by
  have hA : 0 < (vL : ℝ) + vE := add_pos_of_pos_of_nonneg hL vE.coe_nonneg
  have hV : 0 < (vS : ℝ) + vL := add_pos_of_nonneg_of_pos vS.coe_nonneg hL
  -- 两套信息的共同协方差为 vL。先比较信号方差，再消去共同的 vL。
  simp only [benchmarkPlacementRisk_eq, exactOwnPlacementRisk_eq]
  change riskPolynomial (vL : ℝ) ((vL : ℝ) + vE) ((vL : ℝ) / (vL + vE)) <
    riskPolynomial (vL : ℝ) ((vS : ℝ) + vL) ((vL : ℝ) / ((vS : ℝ) + vL)) ↔ _
  rw [optimal_risk_lt_iff hL hV hA]
  change (vL : ℝ) + vE < (vS : ℝ) + vL ↔ (vE : ℝ) < (vS : ℝ)
  rw [add_comm (vS : ℝ) (vL : ℝ), add_lt_add_iff_left]

/-- 两种披露的权重各自达到实际 MSE 的最小值。精确任务基准和自己准确分数
使用不同的信号方差，但复用同一配方定理。 -/
theorem alternative_risk_minimizers (m : ℝ) (vS vL vE : ℝ≥0) (hL : 0 < (vL : ℝ)) (k : ℝ) :
    benchmarkPlacementRisk m vS vL vE ((vL : ℝ) / (vL + vE)) ≤
      benchmarkPlacementRisk m vS vL vE k ∧
    exactOwnPlacementRisk m vS vL vE ((vL : ℝ) / ((vS : ℝ) + vL)) ≤
      exactOwnPlacementRisk m vS vL vE k := by
  -- 先代入真实积分，再分别使用 A>0 与 V>0 的配方结论。
  have hA : 0 < (vL : ℝ) + vE := add_pos_of_pos_of_nonneg hL vE.coe_nonneg
  have hV : 0 < (vS : ℝ) + vL := add_pos_of_nonneg_of_pos vS.coe_nonneg hL
  simp only [benchmarkPlacementRisk_eq, exactOwnPlacementRisk_eq]
  exact ⟨(risk_minimizer hA k).1, (risk_minimizer hV k).1⟩

/-- [FD16] 任务方差为正且使用自身信号时，即使权重不变，精确基准披露也严格同时
改善两种损失。平方偏差的减少和 MSE 的减少是同一个正量。 -/
theorem benchmark_strictly_improves_at_fixed_slope (m : ℝ) (vS vL vE : ℝ≥0) {k : ℝ}
    (hS : 0 < (vS : ℝ)) (hk : k ≠ 0) :
    benchmarkPlacementRisk m vS vL vE k < rawPlacementRisk m vS vL vE k ∧
      benchmarkTaskBias m vS vL vE k < rawTaskBias m vS vL vE k := by
  -- 首先由正方差与非零权重得到 k²vS>0，再调用固定权重的精确恒等式。
  have hGain : 0 < rawTaskBias m vS vL vE k := by
    rw [rawTaskBias_eq]
    exact mul_pos hS (sq_pos_of_ne_zero hk)
  refine ⟨?_, ?_⟩
  · rw [← sub_pos, benchmark_fixed_slope_gain]
    exact hGain
  · rw [benchmarkTaskBias_eq]
    exact hGain

/-- [FD17] 只低估自身信号噪声（其它参数准确），会选择过大的权重。
两种损失都按同一个真实 vE 计算。于是原始信号上总体 MSE 与任务平方偏差都严格增加。
这里的过度精确是信号噪声的误判，和主观预测区间的覆盖率分别建模。 -/
theorem noise_underestimate_worsens_both (m : ℝ) (vS vL vE vReport : ℝ≥0)
    (hS : 0 < (vS : ℝ)) (hL : 0 < (vL : ℝ)) (hReport : vReport < vE) :
    let trueSlope := (vL : ℝ) / ((vS : ℝ) + vL + vE)
    let reportSlope := (vL : ℝ) / ((vS : ℝ) + vL + vReport)
    rawPlacementRisk m vS vL vE trueSlope < rawPlacementRisk m vS vL vE reportSlope ∧
      rawTaskBias m vS vL vE trueSlope < rawTaskBias m vS vL vE reportSlope := by
  let D : ℝ := (vS : ℝ) + vL + vE
  let DReport : ℝ := (vS : ℝ) + vL + vReport
  have hV : 0 < (vS : ℝ) + vL := add_pos hS hL
  have hD : 0 < D := add_pos_of_pos_of_nonneg hV vE.coe_nonneg
  have hDR : 0 < DReport := add_pos_of_pos_of_nonneg hV vReport.coe_nonneg
  -- 小报噪声导致较小分母，从而斜率上升。两个斜率均为正。
  have hOrder : DReport < D := by
    dsimp [DReport, D]
    linarith [show (vReport : ℝ) < vE from hReport]
  have hSlope : (vL : ℝ) / D < (vL : ℝ) / DReport := div_lt_div_of_pos_left hL hDR hOrder
  change rawPlacementRisk m vS vL vE ((vL : ℝ) / D) <
    rawPlacementRisk m vS vL vE ((vL : ℝ) / DReport) ∧
    rawTaskBias m vS vL vE ((vL : ℝ) / D) < rawTaskBias m vS vL vE ((vL : ℝ) / DReport)
  constructor
  · simp only [rawPlacementRisk_eq]
    -- 严格性来自配方证明的唯一性，并且正确与误报斜率不同。
    have hMin := risk_minimizer (L := (vL : ℝ)) hD ((vL : ℝ) / DReport)
    exact lt_of_le_of_ne hMin.1 (fun he => hSlope.ne' (hMin.2.mp he))
  · simp only [rawTaskBias_eq]
    -- 正斜率的平方保持严格排序，正任务方差保留该排序。
    exact mul_lt_mul_of_pos_left ((sq_lt_sq₀ (div_nonneg hL.le hD.le)
      (div_nonneg hL.le hDR.le)).2 hSlope) hS

/-- 在 (vS,vL,vE)=(2,2,4) 的模型中比较实际损失。基准披露沿用旧权重节约 1/8，
重新选权重再节约 1/24。只知自己准确分数的最优 MSE 在本例更低。 -/
theorem classroom_risks (m : ℝ) :
    rawPlacementRisk m 2 2 4 (1 / 4) = 7 / 2 ∧
    rawTaskBias m 2 2 4 (1 / 4) = 1 / 8 ∧
    benchmarkPlacementRisk m 2 2 4 (1 / 4) = 27 / 8 ∧
    benchmarkPlacementRisk m 2 2 4 (1 / 3) = 10 / 3 ∧
    exactOwnPlacementRisk m 2 2 4 (1 / 2) = 3 ∧
    rawPlacementRisk m 2 2 4 (1 / 8) = 29 / 8 ∧
    rawTaskBias m 2 2 4 (1 / 8) = 1 / 32 := by
  -- 将真实概率积分替换成已证明的闭式，再逐条计算正有理数。
  norm_num [rawPlacementRisk_eq, rawTaskBias_eq, benchmarkPlacementRisk_eq, exactOwnPlacementRisk_eq]

end Overprecision.FeedbackDesign
