import Overprecision.Literature.Foundations.MooreHealy2008

/-!
# 带噪任务基准的联合概率模型

沿用 Moore–Healy 的任务 S、个人表现 Lᵢ 与 Lⱼ、自身信号噪声 E，
加入均值为零且独立于原有四项的基准噪声 η。五个坐标位于同一个乘积概率空间。
比较的结果是 T = Lᵢ − Lⱼ，参与者看到 Y = S + Lᵢ + E 与 Q = S + η。
线性报告是 k(Y−m)−b(Q−m)。k 是自身信号的权重，b 是基准的扣除权重。
所有风险都使用真实生成过程，依次证明实际 MSE、按任务条件化的有符号误差、
以及条件误差的平方积分。以下是本项目补充模型。
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ProbabilityTheory

namespace Overprecision.NoisyBenchmark

open Overprecision.Literature.MooreHealy2008 (taskSigma condExp_task_affine)
open Overprecision.Literature.MooreHealy2008.MHRegression (gaussian_condExp_affine)

/-- 五个坐标依次表示 S、Lᵢ、Lⱼ、E、η。 -/
abbrev State := Fin 5 → ℝ

private def means (m : ℝ) : Fin 5 → ℝ := ![m, 0, 0, 0, 0]
private def variances (vS vL vE vEta : ℝ≥0) : Fin 5 → ℝ≥0 := ![vS, vL, vL, vE, vEta]

/-- [NB1] 取五个高斯律的乘积，同时确定边际分布和原始变量的联合独立性。 -/
def modelLaw (m : ℝ) (vS vL vE vEta : ℝ≥0) : Measure State :=
  Measure.pi fun j => gaussianReal (means m j) (variances vS vL vE vEta j)

instance modelLaw_probability (m : ℝ) (vS vL vE vEta : ℝ≥0) :
    IsProbabilityMeasure (modelLaw m vS vL vE vEta) := by
  unfold modelLaw
  infer_instance

/-- [NB1a] 忽略新增噪声 η 后，前四个坐标的联合分布正是原 Moore–Healy 模型。 -/
theorem originalLaw_projection (m : ℝ) (vS vL vE vEta : ℝ≥0) :
    MeasurePreserving (fun (ω : State) (j : Fin 4) => ω j.castSucc) (modelLaw m vS vL vE vEta)
      (Overprecision.Literature.MooreHealy2008.modelLaw m vS vL vE) := by
  let μ : Fin 5 → Measure ℝ := fun j => gaussianReal (means m j) (variances vS vL vE vEta j)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 5 => ℝ) (Fin.last 4)
  -- 先把 η 单独取出，写为它与其余四维联合变量的乘积测度。
  have he : MeasurePreserving e (modelLaw m vS vL vE vEta)
      ((μ (Fin.last 4)).prod (Measure.pi fun j => μ ((Fin.last 4).succAbove j))) :=
    measurePreserving_piFinSuccAbove μ (Fin.last 4)
  have : IsProbabilityMeasure (μ (Fin.last 4)) := by
    dsimp [μ]
    infer_instance
  -- 第一项的总质量是 1，所以取第二项的边际正好留下原模型。
  have hproj := (measurePreserving_snd (μ := μ (Fin.last 4))
    (ν := Measure.pi fun j => μ ((Fin.last 4).succAbove j))).comp he
  have hμ : (fun j => μ ((Fin.last 4).succAbove j)) =
      fun j => gaussianReal (Overprecision.Literature.MooreHealy2008.modelMeans m j)
        (Overprecision.Literature.MooreHealy2008.modelVariances vS vL vE j) := by
    funext j
    fin_cases j <;> rfl
  rw [hμ] at hproj
  have hfun : Prod.snd ∘ e = (fun (ω : State) (j : Fin 4) => ω j.castSucc) := by
    funext ω j
    change ω ((Fin.last 4).succAbove j) = ω j.castSucc
    rw [Fin.succAbove_last]
  rw [hfun] at hproj
  exact hproj

private def coord (j : Fin 5) (ω : State) : ℝ := ω j

private theorem coord_measurable (j : Fin 5) : Measurable (coord j) :=
  measurable_pi_apply j

private theorem coord_hasLaw (m : ℝ) (vS vL vE vEta : ℝ≥0) (j : Fin 5) :
    HasLaw (coord j) (gaussianReal (means m j) (variances vS vL vE vEta j))
      (modelLaw m vS vL vE vEta) :=
  (measurePreserving_eval (fun i => gaussianReal (means m i) (variances vS vL vE vEta i)) j).hasLaw

private theorem coord_gaussian (m : ℝ) (vS vL vE vEta : ℝ≥0) (j : Fin 5) :
    HasGaussianLaw (coord j) (modelLaw m vS vL vE vEta) :=
  (coord_hasLaw m vS vL vE vEta j).hasGaussianLaw

private theorem coords_indep (m : ℝ) (vS vL vE vEta : ℝ≥0) :
    iIndepFun coord (modelLaw m vS vL vE vEta) :=
  iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)

private theorem coord_covariance (m : ℝ) (vS vL vE vEta : ℝ≥0) (i j : Fin 5) :
    cov[coord i, coord j; modelLaw m vS vL vE vEta] =
      if i = j then (variances vS vL vE vEta i : ℝ) else 0 := by
  by_cases hij : i = j
  · subst j
    -- 同一个坐标的协方差等于它的边际方差。
    rw [if_pos rfl, covariance_self (coord_measurable i).aemeasurable,
      (coord_hasLaw m vS vL vE vEta i).variance_eq, variance_id_gaussianReal]
  · -- 两个不同坐标独立，因此交叉协方差为零。
    rw [if_neg hij]
    exact ((coords_indep m vS vL vE vEta).indepFun hij).covariance_eq_zero
      (coord_gaussian m vS vL vE vEta i).memLp_two (coord_gaussian m vS vL vE vEta j).memLp_two

/-- 五个原始分量的线性组合。可用不同的权重构造自身信号、基准和预测误差。 -/
def linearObs (a : Fin 5 → ℝ) (ω : State) : ℝ := ∑ j, a j * coord j ω

private def linearMap (a : Fin 5 → ℝ) : State →L[ℝ] ℝ :=
  ∑ j, a j • ContinuousLinearMap.proj j

private theorem linearObs_eq_map (a : Fin 5 → ℝ) : linearObs a = linearMap a := by
  funext ω
  simp [linearObs, linearMap, coord]

private theorem linearObs_measurable (a : Fin 5 → ℝ) : Measurable (linearObs a) := by
  rw [linearObs_eq_map]
  exact (linearMap a).measurable

private theorem jointGaussianLaw (m : ℝ) (vS vL vE vEta : ℝ≥0) :
    HasGaussianLaw id (modelLaw m vS vL vE vEta) :=
  iIndepFun.hasGaussianLaw (coord_gaussian m vS vL vE vEta) (coords_indep m vS vL vE vEta)

private theorem linearObs_pair_gaussian (m : ℝ) (vS vL vE vEta : ℝ≥0) (a b : Fin 5 → ℝ) :
    HasGaussianLaw (fun ω => (linearObs a ω, linearObs b ω)) (modelLaw m vS vL vE vEta) := by
  -- 独立高斯组成联合高斯，任意两组线性和是它的连续线性变换。
  simpa only [Function.comp_def, id_eq, ContinuousLinearMap.prod_apply, ← linearObs_eq_map] using
    (jointGaussianLaw m vS vL vE vEta).map ((linearMap a).prod (linearMap b))

/-- 一个标量线性观测是联合高斯向量的连续线性像。 -/
theorem linearObs_hasGaussianLaw (m : ℝ) (vS vL vE vEta : ℝ≥0) (a : Fin 5 → ℝ) :
    HasGaussianLaw (linearObs a) (modelLaw m vS vL vE vEta) := by
  simpa only [Function.comp_def, id_eq, ← linearObs_eq_map] using
    (jointGaussianLaw m vS vL vE vEta).map (linearMap a)

/-- 对同一五维高斯向量同时计算两组线性统计量，所得两个向量联合高斯。 -/
theorem linearObs_family_pair_gaussian {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : ℝ) (vS vL vE vEta : ℝ≥0) (a : ι → Fin 5 → ℝ) (b : κ → Fin 5 → ℝ) :
    HasGaussianLaw (fun ω => (fun i => linearObs (a i) ω, fun j => linearObs (b j) ω))
      (modelLaw m vS vL vE vEta) := by
  -- 每一组统计量是逐坐标组成的连续线性映射。积映射保留联合高斯性。
  let L : State →L[ℝ] ((ι → ℝ) × (κ → ℝ)) :=
    (ContinuousLinearMap.pi fun i => linearMap (a i)).prod
      (ContinuousLinearMap.pi fun j => linearMap (b j))
  have hEq : L ∘ id =
      (fun ω => (fun i => linearObs (a i) ω, fun j => linearObs (b j) ω)) := by
    funext ω
    apply Prod.ext
    · funext i
      change linearMap (a i) ω = linearObs (a i) ω
      rw [linearObs_eq_map]
    · funext j
      change linearMap (b j) ω = linearObs (b j) ω
      rw [linearObs_eq_map]
  rw [← hEq]
  exact (jointGaussianLaw m vS vL vE vEta).map_of_measurable L L.measurable

/-- 共同任务成分是唯一均值可能非零的坐标。 -/
theorem linearObs_mean (m : ℝ) (vS vL vE vEta : ℝ≥0) (a : Fin 5 → ℝ) :
    (∫ ω, linearObs a ω ∂modelLaw m vS vL vE vEta) = a 0 * m := by
  -- 积分与有限求和交换，只有 S 的均值 m 留下来。
  have hcoord j : (∫ ω, coord j ω ∂modelLaw m vS vL vE vEta) = means m j := by
    rw [(coord_hasLaw m vS vL vE vEta j).integral_eq, integral_id_gaussianReal]
  unfold linearObs
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, hcoord]
    simp [means, Fin.sum_univ_succ]
  · intro j _
    exact (coord_gaussian m vS vL vE vEta j).integrable.const_mul _

private theorem linearObs_covariance (m : ℝ) (vS vL vE vEta : ℝ≥0) (a b : Fin 5 → ℝ) :
    cov[linearObs a, linearObs b; modelLaw m vS vL vE vEta] =
      ∑ j, a j * b j * (variances vS vL vE vEta j : ℝ) := by
  -- 协方差对两边线性展开，求和只保留同坐标系数乘积乘方差。
  unfold linearObs
  rw [covariance_fun_sum_fun_sum
    (fun j => (coord_gaussian m vS vL vE vEta j).memLp_two.const_mul (a j))
    (fun j => (coord_gaussian m vS vL vE vEta j).memLp_two.const_mul (b j))]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, coord_covariance]
  apply Finset.sum_congr rfl
  intro j _
  simp [mul_ite, mul_assoc]

/-- 两组线性观测的协方差只保留作用于同一原始分量的系数乘积。 -/
theorem linearObs_covariance_eq (m : ℝ) (vS vL vE vEta : ℝ≥0) (a b : Fin 5 → ℝ) :
    cov[linearObs a, linearObs b; modelLaw m vS vL vE vEta] =
      a 0 * b 0 * (vS : ℝ) + a 1 * b 1 * vL + a 2 * b 2 * vL +
        a 3 * b 3 * vE + a 4 * b 4 * vEta := by
  rw [linearObs_covariance]
  simp [variances, Fin.sum_univ_succ, add_assoc]

/-- 中心化线性观测的平方积分为各独立分量的方差乘相应系数平方之和。 -/
theorem centeredSecondMoment (m : ℝ) (vS vL vE vEta : ℝ≥0) (a : Fin 5 → ℝ) :
    (∫ ω, (linearObs a ω - a 0 * m) ^ 2 ∂modelLaw m vS vL vE vEta) =
      (a 0)^2 * (vS : ℝ) + (a 1)^2 * vL + (a 2)^2 * vL +
        (a 3)^2 * vE + (a 4)^2 * vEta := by
  -- 中心二阶矩是自身协方差。展开五项并将 aⱼaⱼ 写为 aⱼ²。
  rw [← linearObs_mean m vS vL vE vEta a,
    ← ProbabilityTheory.variance_eq_integral (linearObs_measurable a).aemeasurable,
    ← covariance_self (linearObs_measurable a).aemeasurable, linearObs_covariance]
  simp [variances, Fin.sum_univ_succ, pow_two, add_assoc]

/-- 共同任务因素 S。 -/
def task (ω : State) : ℝ := coord 0 ω

/-- 自身原有信号 Y = S + Lᵢ + E。 -/
def signal (ω : State) : ℝ := coord 0 ω + coord 1 ω + coord 3 ω

/-- 对共同任务的带噪基准 Q = S + η。 -/
def benchmark (ω : State) : ℝ := coord 0 ω + coord 4 ω

/-- 真实分差 (S + Lᵢ) − (S + Lⱼ) = Lᵢ − Lⱼ。 -/
def trueGap (ω : State) : ℝ := coord 1 ω - coord 2 ω

/-- 报告减实际，保留误差的符号。 -/
def placementError (m k b : ℝ) (ω : State) : ℝ :=
  k * (signal ω - m) - b * (benchmark ω - m) - trueGap ω

/-- 在真实五维概率测度下计算平方误差的期望。 -/
def placementRisk (m : ℝ) (vS vL vE vEta : ℝ≥0) (k b : ℝ) : ℝ :=
  ∫ ω, placementError m k b ω ^ 2 ∂modelLaw m vS vL vE vEta

private def taskWeights : Fin 5 → ℝ := ![1, 0, 0, 0, 0]

private theorem task_eq_obs : task = linearObs taskWeights := by
  funext ω
  simp [task, taskWeights, linearObs, Fin.sum_univ_succ]

private def errorWeights (k b : ℝ) : Fin 5 → ℝ :=
  ![k - b, k - 1, 1, k, -b]

/-- [NB2] 先展开误差并按五个坐标收集系数，再减去共同任务项的均值。 -/
private theorem error_eq_centered (m k b : ℝ) :
    placementError m k b =
      fun ω => linearObs (errorWeights k b) ω - (k - b) * m := by
  funext ω
  simp [placementError, signal, benchmark, trueGap, linearObs, errorWeights, Fin.sum_univ_succ]
  ring

/-- [NB2a] 未中心化误差的线性组合是高斯变量。 -/
private theorem uncenteredError_gaussian (m : ℝ) (vS vL vE vEta : ℝ≥0) (k b : ℝ) :
    HasGaussianLaw (linearObs (errorWeights k b)) (modelLaw m vS vL vE vEta) :=
  (linearObs_pair_gaussian m vS vL vE vEta (errorWeights k b) taskWeights).fst

/-- 从线性组合减去均值常数后，误差的高斯性保留。 -/
theorem placementError_hasGaussianLaw (m : ℝ) (vS vL vE vEta : ℝ≥0) (k b : ℝ) :
    HasGaussianLaw (placementError m k b) (modelLaw m vS vL vE vEta) := by
  let P := modelLaw m vS vL vE vEta
  let X := linearObs (errorWeights k b)
  have hx : HasGaussianLaw X P := uncenteredError_gaussian m vS vL vE vEta k b
  have hlaw : HasLaw X (gaussianReal P[X] Var[X; P].toNNReal) P :=
    ⟨hx.aemeasurable, hx.map_eq_gaussianReal⟩
  rw [error_eq_centered]
  exact (gaussianReal_sub_const hlaw ((k - b) * m)).hasGaussianLaw

/-- 无条件误差平均为零，因为事前任务均值项已扣除。 -/
theorem placementError_mean_zero (m : ℝ) (vS vL vE vEta : ℝ≥0) (k b : ℝ) :
    (∫ ω, placementError m k b ω ∂modelLaw m vS vL vE vEta) = 0 := by
  rw [error_eq_centered]
  calc
    _ = (∫ ω, linearObs (errorWeights k b) ω ∂modelLaw m vS vL vE vEta) -
          ∫ _ : State, (k - b) * m ∂modelLaw m vS vL vE vEta :=
      integral_sub (uncenteredError_gaussian m vS vL vE vEta k b).integrable (integrable_const _)
    _ = 0 := by
      -- 两个被积分项的均值都等于 (k−b)m。
      rw [linearObs_mean]
      simp [errorWeights]

/-- 无条件均值为零，所以实际误差的方差等于其 MSE。 -/
theorem placementError_variance_eq_risk (m : ℝ) (vS vL vE vEta : ℝ≥0) (k b : ℝ) :
    Var[placementError m k b; modelLaw m vS vL vE vEta] = placementRisk m vS vL vE vEta k b := by
  rw [ProbabilityTheory.variance_eq_integral
    (placementError_hasGaussianLaw m vS vL vE vEta k b).aemeasurable,
    placementError_mean_zero]
  simp [placementRisk]

/-- 误差的真实一维高斯分布，其中心为零、方差为实际 MSE。 -/
theorem placementError_map_gaussianReal (m : ℝ) (vS vL vE vEta : ℝ≥0) (k b : ℝ) :
    (modelLaw m vS vL vE vEta).map (placementError m k b) =
      gaussianReal 0 (placementRisk m vS vL vE vEta k b).toNNReal := by
  -- 高斯律由均值和方差刻画，将刚求出的两个参数代回。
  rw [(placementError_hasGaussianLaw m vS vL vE vEta k b).map_eq_gaussianReal,
    placementError_mean_zero, placementError_variance_eq_risk]

/-- [NB3] 实际 MSE。最后两项分别是残余任务波动和引入的基准噪声。 -/
theorem placementRisk_eq (m : ℝ) (vS vL vE vEta : ℝ≥0) (k b : ℝ) :
    placementRisk m vS vL vE vEta k b =
      2 * (vL : ℝ) - 2 * k * vL + ((vL : ℝ) + vE) * k ^ 2 +
        (vS : ℝ) * (k - b) ^ 2 + (vEta : ℝ) * b ^ 2 := by
  -- 误差的五个系数依次为 k−b、k−1、1、k、−b。
  unfold placementRisk
  rw [error_eq_centered]
  calc
    _ = (k - b)^2 * (vS : ℝ) + (k - 1)^2 * vL + vL + k^2 * vE + b^2 * vEta := by
      simpa [errorWeights] using centeredSecondMoment m vS vL vE vEta (errorWeights k b)
    -- 展开 (k−1)² vL 并合并 k² 项。
    _ = _ := by ring

/-- 给定任务 S，任意中心化线性组合的条件均值只保留任务分量。
这个公式也适用于含对手表现的基准，不必再为每组误差系数重复高斯回归证明。 -/
theorem centeredLinearObs_condExp_task (m : ℝ) (vS vL vE vEta : ℝ≥0) (a : Fin 5 → ℝ) :
    (modelLaw m vS vL vE vEta)[(fun ω => linearObs a ω - a 0 * m) | taskSigma task] =ᵐ[
      modelLaw m vS vL vE vEta] fun ω => a 0 * (task ω - m) := by
  let P := modelLaw m vS vL vE vEta
  let A := linearObs a
  let ell := a 0
  -- 与 S 的协方差只有第 0 项，为 a₀·vS。
  have hSvariance : Var[task; P] = vS := by
    rw [task_eq_obs, ← covariance_self (linearObs_measurable taskWeights).aemeasurable]
    simp [P, linearObs_covariance, taskWeights, variances, Fin.sum_univ_succ]
  have hcov : cov[A, task; P] = ell * Var[task; P] := by
    rw [hSvariance, task_eq_obs]
    simp [A, P, ell, linearObs_covariance, taskWeights, variances, Fin.sum_univ_succ]
  have hAS : HasGaussianLaw (fun ω => (A ω, task ω)) P := by
    rw [task_eq_obs]
    exact linearObs_pair_gaussian m vS vL vE vEta _ _
  have hSmeas : Measurable task := coord_measurable 0
  -- 复用已证高斯回归，用 Cov(A,S)=a₀ Var(S)，这一写法不需要除以 vS。
  have hreg := gaussian_condExp_affine hAS (linearObs_measurable _) hSmeas ell hcov
  have hAmean : (∫ ω, A ω ∂P) = ell * m := by
    simp [A, P, ell, linearObs_mean]
  have hSmean : (∫ ω, task ω ∂P) = m := by
    rw [task_eq_obs]
    simp [P, linearObs_mean, taskWeights]
  -- 从未中心化观测扣回常数 a₀·m，再用条件期望的仿射性。
  have hEq : (fun ω => A ω - ell*m) = fun ω => -(ell*m) + 1 * A ω := by
    funext ω
    ring
  change P[(fun ω => A ω - ell*m) | taskSigma task] =ᵐ[P] _
  rw [hEq]
  have hshift := condExp_task_affine P hSmeas hAS.fst.integrable (-(ell*m)) 1
  filter_upwards [hshift, hreg] with ω hw hregw
  rw [hw]
  change P[A | taskSigma task] ω = P[A] - ell * P[task] + ell * task ω at hregw
  rw [hregw, hAmean, hSmean]
  change -(ell*m) + 1 * (ell*m - ell*m + ell * task ω) = ell * (task ω - m)
  ring

/-- [NB4] 给定 S，个人成分和两种噪声均在条件均值中消失。
误差的任务载荷为 k−b。条件期望等式按几乎处处理解。 -/
theorem placementError_condExp_task (m : ℝ) (vS vL vE vEta : ℝ≥0) (k b : ℝ) :
    (modelLaw m vS vL vE vEta)[(placementError m k b) | taskSigma task] =ᵐ[
      modelLaw m vS vL vE vEta] fun ω => (k - b) * (task ω - m) := by
  rw [error_eq_centered]
  simpa [errorWeights] using centeredLinearObs_condExp_task m vS vL vE vEta (errorWeights k b)

/-- 按任务先平均误差，再对各任务的平均误差平方并积分。 -/
def taskBias (m : ℝ) (vS vL vE vEta : ℝ≥0) (k b : ℝ) : ℝ :=
  ∫ ω, (((modelLaw m vS vL vE vEta)[(placementError m k b) | taskSigma task]) ω) ^ 2
    ∂modelLaw m vS vL vE vEta

/-- [NB5] 任务条件平方偏差是任务载荷的平方乘 vS，η 的方差不直接进入此项。 -/
theorem taskBias_eq (m : ℝ) (vS vL vE vEta : ℝ≥0) (k b : ℝ) :
    taskBias m vS vL vE vEta k b = (vS : ℝ) * (k - b)^2 := by
  let ell := k - b
  -- 先在平方积分内用几乎处处成立的条件期望公式替换被积函数。
  calc
    _ = ∫ ω, (ell * (task ω - m)) ^ 2 ∂modelLaw m vS vL vE vEta := by
      unfold taskBias
      apply integral_congr_ae
      filter_upwards [placementError_condExp_task m vS vL vE vEta k b] with ω hw
      rw [hw]
    _ = _ := by
      -- 只有任务坐标在此剩下，代入权重 (k−b,0,0,0,0)。
      have h := centeredSecondMoment m vS vL vE vEta ![ell, 0, 0, 0, 0]
      have hlin : linearObs ![ell, 0, 0, 0, 0] = fun ω => ell * task ω := by
        funext ω
        simp [linearObs, task, Fin.sum_univ_succ]
      rw [hlin] at h
      simp at h
      calc
        _ = ∫ ω, (ell * task ω - ell*m)^2 ∂modelLaw m vS vL vE vEta := by
          apply integral_congr_ae
          filter_upwards with ω
          congr 1
          ring
        _ = ell^2 * (vS : ℝ) := h
        _ = _ := by dsimp [ell]; ring

end Overprecision.NoisyBenchmark
