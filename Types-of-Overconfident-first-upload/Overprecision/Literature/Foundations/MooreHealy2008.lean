import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic
import Overconfidence.Combination
import Mathlib.Tactic.FieldSimp

/-!
# Moore & Healy (2008): separating location error and overprecision

来源：The Trouble With Overconfidence, Psychological Review 115(2), 502–517.
DOI: 10.1037/0033-295X.115.2.502.
作者原文 https://healy.econ.ohio-state.edu/papers/Moore_Healy-TroubleWithOverconfidence.pdf
定位：pp.502–505 三类定义与测量混淆；p.505 回归型估计；p.506 Overprecision 段。

【范围】这篇论文没有给出完整的过度精确生成机制，p.506 明确说明这一限制。
MH1–MH5 形式化回归型估计的代数性质，不冒称已证明高斯条件分布定理。
MH12–MH16 核验作者勘误后的回归系数，不照抄刊印误式；更正见作者研究页。
新增 MH-J/MH-G/MH-B/MH-T/MH-C：真实独立高斯乘积模型 → 条件期望 → 按任务状态的平均实际误差。
新增结果使用正确指定的贝叶斯基准：同一高斯模型同时作为参与者信念和真实生成过程。
条件期望结论是 =ᵐ[P]（几乎处处），不是对每个零概率取值事件作普通除法；
没有声称完整的条件分布核或过度精确的内生生成机制已经形式化。
MH6–MH11 是根据三类概念所作的数学操作化与新增分解，复用本地组合模型；
不是原文编号命题，不能把作者的实验结论当成下列定理。

符号：P 真实概率，X 真实表现，μ=E[X]，a 均值偏差，c 离散比例。
主观变量为 μ+a+c(X−μ)。m 是评价中心，lam 是向先验均值回归的权重。
quadraticMomentAbout 是围绕固定中心的平方偏离，不等于逐状态预测误差 E[(X̂−X)²]。
-/

noncomputable section
open MeasureTheory Set

namespace Overprecision.Literature.MooreHealy2008

open Overconfidence
variable {Ω : Type*} [MeasurableSpace Ω]

/-- [MH1] p.505 回归型估计：先验 m、信号 y 的加权平均。
这里只参数化权重，不把某个未经证明的贝叶斯系数作为结论。 -/
def regressiveEstimate (m y lam : ℝ) : ℝ := lam * m + (1 - lam) * y

/-- [MH2] 估计减去信号 = lam(m−y)。数学步骤是展开括号并消去 y。 -/
theorem estimation_error (m y lam : ℝ) :
    regressiveEstimate m y lam - y = lam * (m - y) := by
  unfold regressiveEstimate
  ring

/-- [MH3] 正回归权重下，高于先验的信号被向下修正；不把信号直接等同真实表现。 -/
theorem below_signal_iff {m y lam : ℝ} (hlam : 0 < lam) :
    regressiveEstimate m y lam < y ↔ m < y := by
  rw [← sub_neg, estimation_error]
  constructor
  · intro h
    by_contra hn
    have hp := mul_nonneg hlam.le (sub_nonneg.mpr (le_of_not_gt hn))
    linarith
  · intro h
    exact mul_neg_of_pos_of_neg hlam (sub_neg.mpr h)

/-- [MH4] 0≤lam≤1 时，估计落在先验与信号之间。由两个非负乘积得到界。 -/
theorem between_prior_and_signal {m y lam : ℝ}
    (hmy : m ≤ y) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    m ≤ regressiveEstimate m y lam ∧ regressiveEstimate m y lam ≤ y := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hlam1) (sub_nonneg.mpr hmy)
  have h₂ := mul_nonneg hlam0 (sub_nonneg.mpr hmy)
  dsimp [regressiveEstimate]
  constructor <;> nlinarith

/-- [MH5] 回归误差的平方 = lam²(m−y)²。距离先验相同，绝对权重越大误差幅度越大。 -/
theorem squared_estimation_error (m y lam : ℝ) :
    (regressiveEstimate m y lam - y) ^ 2 = lam ^ 2 * (m - y) ^ 2 := by
  rw [estimation_error]
  ring

/-- [MH6] 概念操作化：均值偏差 a 与方差比例 c² 是两个可分的坐标。
步骤1复用组合模型均值；步骤2复用中心化后的方差缩放。
恒等式使用总定义积分；通常的有限方差解释还需 MH7 中的中心平方可积性。 -/
theorem separate_bias_and_dispersion (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (a c : ℝ) :
    mean P (combined P X a c) - mean P X = a ∧
    variance P (combined P X a c) = c ^ 2 * variance P X := by
  constructor
  · rw [mean_combined P hX]
    ring
  · exact variance_combined P hX a c

/-- [MH7] 加上均值偏差不会破坏中心二阶可积性，因为中心化会消去 a。 -/
theorem integrable_belief_centered_square (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P)
    (hV : Integrable (fun ω => (X ω - mean P X) ^ 2) P) (a c : ℝ) :
    Integrable (fun ω => (combined P X a c ω - mean P (combined P X a c)) ^ 2) P := by
  have heq : (fun ω => (combined P X a c ω - mean P (combined P X a c)) ^ 2) =
      fun ω => c ^ 2 * (X ω - mean P X) ^ 2 := by
    funext ω
    rw [mean_combined P hX]
    dsimp [combined]
    ring
  rw [heq]
  exact hV.const_mul (c ^ 2)

/-- [MH8] 现有纯 Overprecision 定义要求均值正确。
在 c≥0、正有限原方差下，组合模型满足此定义 iff a=0 且 c<1。
这避免把均值偏差和方差收缩混成一个条件。 -/
theorem pure_overprecision_iff (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P)
    (hV : Integrable (fun ω => (X ω - mean P X) ^ 2) P)
    (hVar : 0 < variance P X) (a : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Overprecision P X (combined P X a c) ↔ a = 0 ∧ c < 1 := by
  constructor
  · rintro ⟨_, _, _, _, hm, hv⟩
    rw [mean_combined P hX] at hm
    rw [variance_combined P hX] at hv
    have ha : a = 0 := by linarith
    refine ⟨ha, ?_⟩
    by_contra hn
    have hc1 : 1 ≤ c := le_of_not_gt hn
    have hs : 1 ≤ c ^ 2 := by nlinarith
    have hp := mul_le_mul_of_nonneg_right hs hVar.le
    nlinarith
  · rintro ⟨ha, hc1⟩
    refine ⟨hX, integrable_combined P hX a c, hV,
      integrable_belief_centered_square P hX hV a c, ?_, ?_⟩
    · rw [mean_combined P hX, ha, add_zero]
    · rw [variance_combined P hX]
      have hs : c ^ 2 < 1 := by nlinarith
      nlinarith [mul_lt_mul_of_pos_right hs hVar]

/-- [MH9] 新增测量分解所用的实际积分：相对于固定中心 m 的二阶偏离。 -/
def quadraticMomentAbout (P : Measure Ω) (X : Ω → ℝ) (m : ℝ) : ℝ :=
  ∫ ω, (X ω - m) ^ 2 ∂P

/-- [MH10] 实际概率积分下的偏差-方差分解。
① X−m=(X−μ)+(μ−m)；②平方展开；③ E[X−μ]=0 消去交叉项；④常数积分为自身。
这是为分离三类概念补充的标准数学结果，不是论文声称的实验发现。 -/
theorem quadratic_moment_decomposition (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P)
    (hV : Integrable (fun ω => (X ω - mean P X) ^ 2) P) (m : ℝ) :
    quadraticMomentAbout P X m = variance P X + (mean P X - m) ^ 2 := by
  have hZ : Integrable (fun ω => X ω - mean P X) P := hX.sub (integrable_const _)
  have hz : (∫ ω, X ω - mean P X ∂P) = 0 := by
    rw [integral_sub hX (integrable_const _)]
    simp [mean]
  have heq : (fun ω => (X ω - m) ^ 2) =
      fun ω => (X ω - mean P X) ^ 2 +
        (2 * (mean P X - m)) * (X ω - mean P X) + (mean P X - m) ^ 2 := by
    funext ω
    ring
  unfold quadraticMomentAbout
  rw [heq, integral_add
    (f := fun ω => (X ω - mean P X) ^ 2 +
      (2 * (mean P X - m)) * (X ω - mean P X))
    (g := fun _ => (mean P X - m) ^ 2)
    (hV.add (hZ.const_mul _)) (integrable_const _),
    integral_add (f := fun ω => (X ω - mean P X) ^ 2)
      (g := fun ω => (2 * (mean P X - m)) * (X ω - mean P X))
      hV (hZ.const_mul _), integral_const_mul, hz]
  simp [variance]

/-- [MH11] 用单个平方指标会把 a² 与 c²Var(X) 加在一起。
先对主观变量应用MH10，再代入其均值和方差；两种偏差必须分别报告。 -/
theorem belief_quadratic_moment (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P)
    (hV : Integrable (fun ω => (X ω - mean P X) ^ 2) P) (a c : ℝ) :
    quadraticMomentAbout P (combined P X a c) (mean P X) =
      a ^ 2 + c ^ 2 * variance P X := by
  rw [quadratic_moment_decomposition P (integrable_combined P hX a c)
    (integrable_belief_centered_square P hX hV a c),
    mean_combined P hX, variance_combined P hX]
  ring

/-- [MH12 作者勘误] p.505 正确回归权重为 vE/(vS+vL+vE)，
刊印误式在分子多写了 vL。来源 https://healy.econ.ohio-state.edu/research.php 。
vS/vL 是共同/个体表现方差，vE 是信号误差方差。这是原文闭式函数的核验，
本定义本身不是条件期望证明；后文 self_condExp_signal 从联合高斯模型证明该联系。 -/
def correctedPriorWeight (vS vL vE : ℝ) : ℝ := vE / (vS + vL + vE)

/-- [MH13] 方差非负、表现总方差正时，正确回归权重属于 [0,1)。 -/
theorem corrected_weight_bounds {vS vL vE : ℝ}
    (hbase : 0 < vS + vL) (hE : 0 ≤ vE) :
    0 ≤ correctedPriorWeight vS vL vE ∧ correctedPriorWeight vS vL vE < 1 := by
  have ht : 0 < vS + vL + vE := add_pos_of_pos_of_nonneg hbase hE
  constructor
  · exact div_nonneg hE ht.le
  · unfold correctedPriorWeight
    apply (div_lt_one ht).mpr
    linarith

/-- [MH14] 零信号误差使权重为0，估计精确恢复信号 y，符合原文p.506的极限解释。 -/
theorem noiseless_estimate (vS vL m y : ℝ) :
    regressiveEstimate m y (correctedPriorWeight vS vL 0) = y := by
  simp [regressiveEstimate, correctedPriorWeight]

/-- [MH15] 两个噪声方差的回归权重差。通分后分子等于 (e₂−e₁)(vS+vL)。 -/
theorem corrected_weight_difference (vS vL e₁ e₂ : ℝ)
    (h₁ : vS + vL + e₁ ≠ 0) (h₂ : vS + vL + e₂ ≠ 0) :
    correctedPriorWeight vS vL e₂ - correctedPriorWeight vS vL e₁ =
      (e₂ - e₁) * (vS + vL) / ((vS + vL + e₂) * (vS + vL + e₁)) := by
  unfold correctedPriorWeight
  field_simp
  ring

/-- [MH16] 更大的真实噪声带来更强回归；正分母和正分子保证严格性。
这是精度/不确定性比较，不是“过度精确会自动形成”的生成定理。 -/
theorem corrected_weight_strictMono_noise {vS vL e₁ e₂ : ℝ}
    (hbase : 0 < vS + vL) (he₁ : 0 ≤ e₁) (he : e₁ < e₂) :
    correctedPriorWeight vS vL e₁ < correctedPriorWeight vS vL e₂ := by
  have ht₁ := add_pos_of_pos_of_nonneg hbase he₁
  have ht₂ := add_pos_of_pos_of_nonneg hbase (le_trans he₁ he.le)
  rw [← sub_pos, corrected_weight_difference vS vL e₁ e₂ (ne_of_gt ht₁) (ne_of_gt ht₂)]
  exact div_pos (mul_pos (sub_pos.mpr he) hbase) (mul_pos ht₂ ht₁)

end Overprecision.Literature.MooreHealy2008


/-! ===== JointModel: integrated probability proof ===== -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace Overprecision.Literature.MooreHealy2008.MHJoint

/- [MH-J1 联合状态] 四个坐标依次代表 S、L_i、L_j、E_i；所有随机量使用同一个状态。 -/
abbrev State := Fin 4 → ℝ

/- [MH-J2 概率构造] 各坐标高斯测度的真实乘积，非把独立性或后验公式写成假设字段。 -/
def jointLaw (m : Fin 4 → ℝ) (v : Fin 4 → ℝ≥0) : Measure State :=
  Measure.pi (fun k => gaussianReal (m k) (v k))

def coord (k : Fin 4) (ω : State) : ℝ := ω k

instance jointLaw_probability (m : Fin 4 → ℝ) (v : Fin 4 → ℝ≥0) :
    IsProbabilityMeasure (jointLaw m v) := by
  unfold jointLaw
  infer_instance

lemma coordinate_measurable (k : Fin 4) : Measurable (coord k) :=
  measurable_pi_apply k

/- [MH-J3 边际] 投影的推前测度正好是指定的 gaussianReal；由乘积测度保持映射证明。 -/
lemma coordinate_hasLaw (m : Fin 4 → ℝ) (v : Fin 4 → ℝ≥0) (k : Fin 4) :
    HasLaw (coord k) (gaussianReal (m k) (v k)) (jointLaw m v) :=
  (measurePreserving_eval (fun k => gaussianReal (m k) (v k)) k).hasLaw

lemma coordinate_gaussian (m : Fin 4 → ℝ) (v : Fin 4 → ℝ≥0) (k : Fin 4) :
    HasGaussianLaw (coord k) (jointLaw m v) :=
  (coordinate_hasLaw m v k).hasGaussianLaw

lemma coordinate_mean (m : Fin 4 → ℝ) (v : Fin 4 → ℝ≥0) (k : Fin 4) :
    ∫ ω, coord k ω ∂jointLaw m v = m k := by
  rw [(coordinate_hasLaw m v k).integral_eq, integral_id_gaussianReal]

lemma coordinate_variance (m : Fin 4 → ℝ) (v : Fin 4 → ℝ≥0) (k : Fin 4) :
    Var[coord k; jointLaw m v] = (v k : ℝ) := by
  rw [(coordinate_hasLaw m v k).variance_eq, variance_id_gaussianReal]

/- [MH-J4 独立性] 由乘积测度证明四个坐标共同独立，比两两独立更强。 -/
lemma coordinate_independent (m : Fin 4 → ℝ) (v : Fin 4 → ℝ≥0) :
    iIndepFun coord (jointLaw m v) :=
  iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)

/- [MH-J5 联合高斯] 独立高斯坐标组成联合高斯向量，为残差独立提供必要前提。 -/
lemma joint_gaussian (m : Fin 4 → ℝ) (v : Fin 4 → ℝ≥0) :
    HasGaussianLaw id (jointLaw m v) := by
  exact iIndepFun.hasGaussianLaw (coordinate_gaussian m v) (coordinate_independent m v)

/- [MH-J6 协方差] 同坐标为指定方差，异坐标由独立性得到零协方差。 -/
lemma coordinate_covariance (m : Fin 4 → ℝ) (v : Fin 4 → ℝ≥0) (i j : Fin 4) :
    cov[coord i, coord j; jointLaw m v] = if i = j then (v i : ℝ) else 0 := by
  by_cases hij : i = j
  · subst j
    rw [covariance_self (coordinate_measurable i).aemeasurable, coordinate_variance]
    simp
  · rw [if_neg hij]
    exact ((coordinate_independent m v).indepFun hij).covariance_eq_zero
      (coordinate_gaussian m v i).memLp_two (coordinate_gaussian m v j).memLp_two

end Overprecision.Literature.MooreHealy2008.MHJoint


/-! ===== LinearStats: integrated probability proof ===== -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
namespace Overprecision.Literature.MooreHealy2008.MHJoint

/- [MH-J7 线性观察量] 有限加权和；自身成绩、他人成绩和信号都由同一向量构造。 -/
def linearObs (a : Fin 4 → ℝ) (ω : State) : ℝ := ∑ k, a k * coord k ω

def linearMap (a : Fin 4 → ℝ) : State →L[ℝ] ℝ :=
  ∑ k, a k • ContinuousLinearMap.proj k

theorem linearObs_eq_map (a : Fin 4 → ℝ) : linearObs a = linearMap a := by
  funext ω
  simp [linearObs, linearMap, coord]

theorem linearObs_measurable (a : Fin 4 → ℝ) : Measurable (linearObs a) := by
  rw [linearObs_eq_map]
  exact (linearMap a).measurable

theorem linearObs_gaussian (m : Fin 4 → ℝ) (v : Fin 4 → ℝ≥0) (a : Fin 4 → ℝ) :
    HasGaussianLaw (linearObs a) (jointLaw m v) := by
  simpa only [Function.comp_def, id_eq, ← linearObs_eq_map] using
    (joint_gaussian m v).map (linearMap a)

theorem linearObs_pair_gaussian (m : Fin 4 → ℝ) (v : Fin 4 → ℝ≥0)
    (a b : Fin 4 → ℝ) :
    HasGaussianLaw (fun ω => (linearObs a ω, linearObs b ω)) (jointLaw m v) := by
  simpa only [Function.comp_def, id_eq, ContinuousLinearMap.prod_apply,
    ← linearObs_eq_map] using (joint_gaussian m v).map ((linearMap a).prod (linearMap b))

/- [MH-J8 均值] 有限和与积分交换，再提取每个确定系数。 -/
theorem linearObs_mean (m : Fin 4 → ℝ) (v : Fin 4 → ℝ≥0) (a : Fin 4 → ℝ) :
    ∫ ω, linearObs a ω ∂jointLaw m v = ∑ k, a k * m k := by
  unfold linearObs
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, coordinate_mean]
  · intro k _
    exact (coordinate_gaussian m v k).integrable.const_mul _

/- [MH-J9 协方差] 双线性展开为双重和，独立坐标消去非对角项，只保留 Σ a_k b_k v_k。 -/
theorem linearObs_covariance (m : Fin 4 → ℝ) (v : Fin 4 → ℝ≥0)
    (a b : Fin 4 → ℝ) :
    covariance (linearObs a) (linearObs b) (jointLaw m v) =
      ∑ k, a k * b k * (v k : ℝ) := by
  unfold linearObs
  rw [covariance_fun_sum_fun_sum
    (fun k => (coordinate_gaussian m v k).memLp_two.const_mul (a k))
    (fun k => (coordinate_gaussian m v k).memLp_two.const_mul (b k))]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, coordinate_covariance]
  apply Finset.sum_congr rfl
  intro k _
  simp [mul_ite, mul_assoc]

theorem linearObs_variance (m : Fin 4 → ℝ) (v : Fin 4 → ℝ≥0)
    (a : Fin 4 → ℝ) :
    ProbabilityTheory.variance (linearObs a) (jointLaw m v) =
      ∑ k, a k * a k * (v k : ℝ) := by
  rw [← covariance_self (linearObs_measurable a).aemeasurable, linearObs_covariance]

end Overprecision.Literature.MooreHealy2008.MHJoint


/-! ===== GaussianRegression: integrated probability proof ===== -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory
namespace Overprecision.Literature.MooreHealy2008.MHRegression
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Orthogonality of a Gaussian residual implies independence from the signal. -/
/- [MH-G1 补全概率证明] R=X−bY，Cov(R,Y)=Cov(X,Y)−b Var(Y)=0。
联合高斯经连续线性映射仍联合高斯；再用高斯零协方差推出独立。一般非高斯不能这样推。 -/
theorem gaussian_residual_indep {X Y : Ω → ℝ}
    (hXY : HasGaussianLaw (fun ω => (X ω, Y ω)) P)
    (b : ℝ) (hcov : cov[X, Y; P] = b * Var[Y; P]) :
    IndepFun (fun ω => X ω - b * Y ω) Y P := by
  have : IsProbabilityMeasure P := hXY.isProbabilityMeasure
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ) - b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hRY : HasGaussianLaw (fun ω => (X ω - b * Y ω, Y ω)) P := by
    simpa [L, Function.comp_def] using hXY.map L
  apply hRY.indepFun_of_covariance_eq_zero
  rw [covariance_fun_sub_left hXY.fst.memLp_two (hXY.snd.memLp_two.const_mul b)
    hXY.snd.memLp_two, covariance_const_mul_left, covariance_self hXY.snd.aemeasurable, hcov, sub_self]

/-- Conditional mean from the independent Gaussian residual. -/
/- [MH-G2 条件均值] X=R+bY。独立性给 E[R|σ(Y)]=E[R]；
可测性给 E[bY|σ(Y)]=bY；条件期望线性性恢复 E[X]−bE[Y]+bY。R本身未必零均值。 -/
theorem gaussian_condExp_affine {X Y : Ω → ℝ}
    (hXY : HasGaussianLaw (fun ω => (X ω, Y ω)) P)
    (hXm : Measurable X) (hYm : Measurable Y)
    (b : ℝ) (hcov : cov[X, Y; P] = b * Var[Y; P]) :
    P[X | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω => P[X] - b * P[Y] + b * Y ω := by
  have : IsProbabilityMeasure P := hXY.isProbabilityMeasure
  let R : Ω → ℝ := fun ω => X ω - b * Y ω
  have hmY : (MeasurableSpace.comap Y inferInstance) ≤ mΩ := hYm.comap_le
  have hRm : Measurable R := hXm.sub (hYm.const_mul b)
  have hRi : Integrable R P := hXY.fst.integrable.sub (hXY.snd.integrable.const_mul b)
  have hRY : IndepFun R Y P := gaussian_residual_indep hXY b hcov
  have hRce : P[R | (MeasurableSpace.comap Y inferInstance)] =ᵐ[P] fun _ => P[R] :=
    condExp_indep_eq hRm.comap_le hmY
      (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable hRY
  have hYme : StronglyMeasurable[(MeasurableSpace.comap Y inferInstance)] (fun ω => b * Y ω) :=
    ((measurable_iff_comap_le.mpr le_rfl : Measurable[(MeasurableSpace.comap Y inferInstance)] Y).const_mul b).stronglyMeasurable
  have hYce : P[(fun ω => b * Y ω) | (MeasurableSpace.comap Y inferInstance)] = (fun ω => b * Y ω) :=
    condExp_of_stronglyMeasurable hmY hYme (hXY.snd.integrable.const_mul b)
  have heq : X = fun ω => R ω + b * Y ω := by
    funext ω
    dsimp [R]
    ring
  have hsum := condExp_add hRi (hXY.snd.integrable.const_mul b) (MeasurableSpace.comap Y inferInstance)
  conv_lhs => rw [heq]
  filter_upwards [hsum, hRce] with ω hω hRω
  change P[(fun ω => R ω + b * Y ω) | MeasurableSpace.comap Y inferInstance] ω =
    P[R | MeasurableSpace.comap Y inferInstance] ω +
    P[(fun ω => b * Y ω) | MeasurableSpace.comap Y inferInstance] ω at hω
  rw [hω, hRω, hYce]
  dsimp [R]
  rw [integral_sub hXY.fst.integrable (hXY.snd.integrable.const_mul b), integral_const_mul]

/-- Standard covariance/variance regression, derived rather than assumed. -/
/- [MH-G3 标准回归式] 在 Var(Y)≠0 时取 b=Cov(X,Y)/Var(Y)。
这是从联合高斯证明出的条件期望，不是预设回归公式。 -/
theorem gaussian_condExp_regression {X Y : Ω → ℝ}
    (hXY : HasGaussianLaw (fun ω => (X ω, Y ω)) P)
    (hXm : Measurable X) (hYm : Measurable Y)
    (hVar : Var[Y; P] ≠ 0) :
    P[X | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω => P[X] + (cov[X, Y; P] / Var[Y; P]) * (Y ω - P[Y]) := by
  have h := gaussian_condExp_affine hXY hXm hYm
    (cov[X, Y; P] / Var[Y; P]) (div_mul_cancel₀ _ hVar).symm
  filter_upwards [h] with ω hω
  rw [hω]
  ring

/-- Independence means that observing Y leaves the conditional mean of X unchanged. -/
theorem indepFun_condExp_eq [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hXm : Measurable X) (hYm : Measurable Y) (hind : IndepFun X Y P) :
    P[X | MeasurableSpace.comap Y inferInstance] =ᵐ[P] fun _ => P[X] :=
  condExp_indep_eq hXm.comap_le hYm.comap_le
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable hind

end Overprecision.Literature.MooreHealy2008.MHRegression


/-! ===== TaskErrors: integrated probability proof ===== -/

/-!
【补充推导：按共同任务状态计算平均误差】
此处使用真正的条件期望 P[· | σ(S)]，不是把回归结论放进结构字段。
独立且零均值的个体项与信号噪声在给定任务信息时条件均值为零；
条件期望的线性性随后给出平均成绩、平均信号与实际估计误差。
这些平均关系本身不需要正态性；正态性用于上游贝叶斯估计公式。
等号均为几乎处处等号；没有把连续变量 S=s 当成正概率事件直接相除。
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace Overprecision.Literature.MooreHealy2008
variable {Ω : Type*} [MeasurableSpace Ω]

/- [MH-T1 信息] σ(S)=Borel.comap S，表示知道共同任务状态时可以区分的事件。 -/
abbrev taskSigma (S : Ω → ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap S inferInstance

theorem condExp_indep_zero (P : Measure Ω) [IsProbabilityMeasure P]
    {S Z : Ω → ℝ} (hS : Measurable S) (hZ : Measurable Z)
    (hi : IndepFun Z S P) (hz : ∫ ω, Z ω ∂P = 0) :
    P[Z | taskSigma S] =ᵐ[P] fun _ => 0 := by
  have hmZ : StronglyMeasurable[taskSigma Z] Z :=
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  have h := condExp_indep_eq hZ.comap_le hS.comap_le hmZ
    ((IndepFun_iff_Indep Z S P).mp hi)
  simpa [hz, taskSigma] using h

theorem condExp_task_self (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → ℝ} (hS : Measurable S) (hSint : Integrable S P) :
    P[S | taskSigma S] = S := by
  exact condExp_of_stronglyMeasurable hS.comap_le
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable hSint

theorem condExp_affine_of_indep_zero (P : Measure Ω) [IsProbabilityMeasure P]
    {S Z : Ω → ℝ} (hS : Measurable S) (hZ : Measurable Z)
    (hi : IndepFun Z S P) (hz : ∫ ω, Z ω ∂P = 0)
    (hSint : Integrable S P) (hZint : Integrable Z P) (a b : ℝ) :
    P[(fun ω => a + b * S ω + Z ω) | taskSigma S] =ᵐ[P]
      fun ω => a + b * S ω := by
  have hs := condExp_task_self P hS hSint
  have hz' := condExp_indep_zero P hS hZ hi hz
  have hb : P[(fun ω => b * S ω) | taskSigma S] =ᵐ[P]
      fun ω => b * (P[S | taskSigma S]) ω := by
    simpa only [Pi.smul_def, smul_eq_mul] using condExp_smul (μ := P) b S (taskSigma S)
  have ha := condExp_add (μ := P) (integrable_const a) (hSint.const_mul b)
    (taskSigma S)
  have hc := condExp_add (μ := P) ((integrable_const a).add (hSint.const_mul b)) hZint
    (taskSigma S)
  have hk : P[(fun _ : Ω => a) | taskSigma S] = fun _ => a :=
    condExp_const hS.comap_le a
  filter_upwards [hb, ha, hc, hz'] with ω hbω haω hcω hzω
  simp only [Pi.add_def] at haω hcω
  rw [haω, hbω, hk, hs, hzω] at hcω
  simpa only [add_zero] using hcω


/-- Conditional expectation preserves affine transformations under the task information. -/
theorem condExp_task_affine (P : Measure Ω) [IsProbabilityMeasure P]
    {S Z : Ω → ℝ} (hS : Measurable S) (hZint : Integrable Z P) (a b : ℝ) :
    P[(fun ω => a + b * Z ω) | taskSigma S] =ᵐ[P]
      fun ω => a + b * (P[Z | taskSigma S]) ω := by
  have hb : P[(fun ω => b * Z ω) | taskSigma S] =ᵐ[P]
      fun ω => b * (P[Z | taskSigma S]) ω := by
    simpa only [Pi.smul_def, smul_eq_mul] using condExp_smul (μ := P) b Z (taskSigma S)
  have ha := condExp_add (μ := P) (integrable_const a) (hZint.const_mul b)
    (taskSigma S)
  have hk : P[(fun _ : Ω => a) | taskSigma S] = fun _ => a :=
    condExp_const hS.comap_le a
  filter_upwards [hb, ha] with ω hbω haω
  simpa only [Pi.add_def, Pi.smul_def, smul_eq_mul, hk, hbω] using haω

/-- S is the conditional average score: an independent mean-zero personal component washes out. -/
/- [MH-T2 任务平均] E[S+L|σ(S)]=S：S已知，独立零均值个人项的条件均值为零。 -/
theorem condExp_task_score (P : Measure Ω) [IsProbabilityMeasure P]
    {S L : Ω → ℝ} (hS : Measurable S) (hL : Measurable L)
    (hi : IndepFun L S P) (hz : ∫ ω, L ω ∂P = 0)
    (hSint : Integrable S P) (hLint : Integrable L P) :
    P[(fun ω => S ω + L ω) | taskSigma S] =ᵐ[P] S := by
  simpa using condExp_affine_of_indep_zero P hS hL hi hz hSint hLint 0 1

/-- S is also the conditional mean of the noisy score signal. No Gaussian assumption is needed. -/
/- [MH-T3 任务平均] E[S+L+E|σ(S)]=S：再消去独立零均值信号噪声。 -/
theorem condExp_task_signal (P : Measure Ω) [IsProbabilityMeasure P]
    {S L E : Ω → ℝ} (hS : Measurable S) (hL : Measurable L) (hE : Measurable E)
    (hiL : IndepFun L S P) (hiE : IndepFun E S P)
    (hzL : ∫ ω, L ω ∂P = 0) (hzE : ∫ ω, E ω ∂P = 0)
    (hSint : Integrable S P) (hLint : Integrable L P) (hEint : Integrable E P) :
    P[(fun ω => S ω + L ω + E ω) | taskSigma S] =ᵐ[P] S := by
  have hc := condExp_task_score P hS hL hiL hzL hSint hLint
  have he := condExp_indep_zero P hS hE hiE hzE
  have ha := condExp_add (μ := P) (hSint.add hLint) hEint (taskSigma S)
  filter_upwards [hc, he, ha] with ω hcω heω haω
  simpa only [Pi.add_def, hcω, heω, add_zero] using haω

/-- Actual relative scores have zero task-conditional mean in the symmetric benchmark. -/
/- [MH-T4 真实相对表现] 共同项在 Xi−Xj=Li−Lj 中消去，条件平均相对表现为零。 -/
theorem condExp_task_actual_gap (P : Measure Ω) [IsProbabilityMeasure P]
    {S L J : Ω → ℝ} (hS : Measurable S) (hL : Measurable L) (hJ : Measurable J)
    (hiL : IndepFun L S P) (hiJ : IndepFun J S P)
    (hzL : ∫ ω, L ω ∂P = 0) (hzJ : ∫ ω, J ω ∂P = 0)
    (hLint : Integrable L P) (hJint : Integrable J P) :
    P[(fun ω => L ω - J ω) | taskSigma S] =ᵐ[P] fun _ => 0 := by
  have hl := condExp_indep_zero P hS hL hiL hzL
  have hj := condExp_indep_zero P hS hJ hiJ hzJ
  have hs := condExp_sub (μ := P) hLint hJint (taskSigma S)
  filter_upwards [hl, hj, hs] with ω hlω hjω hsω
  simpa only [Pi.sub_def, hlω, hjω, sub_self] using hsω

/-- E[g(Y)-X | S] = alpha*(m-S): task-conditional estimation error, not signal error. -/
/- [MH-T5 平均实际误差] 对 αm+(1−α)Y−X 作真正条件期望，
分别代入 E[Y|S]=S 与 E[X|S]=S，整理为 α(m−S)。这里α仍是一般参数，MH-C再接合贝叶斯系数。 -/
theorem task_estimation_error (P : Measure Ω) [IsProbabilityMeasure P]
    {S L E : Ω → ℝ} (hS : Measurable S) (hL : Measurable L) (hE : Measurable E)
    (hiL : IndepFun L S P) (hiE : IndepFun E S P)
    (hzL : ∫ ω, L ω ∂P = 0) (hzE : ∫ ω, E ω ∂P = 0)
    (hSint : Integrable S P) (hLint : Integrable L P) (hEint : Integrable E P)
    (m alpha : ℝ) :
    P[(fun ω => alpha * m + (1 - alpha) * (S ω + L ω + E ω) - (S ω + L ω)) |
      taskSigma S] =ᵐ[P] fun ω => alpha * (m - S ω) := by
  have hx := condExp_task_score P hS hL hiL hzL hSint hLint
  have hy := condExp_task_signal P hS hL hE hiL hiE hzL hzE hSint hLint hEint
  have hg := condExp_task_affine P hS ((hSint.add hLint).add hEint) (alpha * m) (1-alpha)
  have hs := condExp_sub (μ := P)
    ((integrable_const (alpha*m)).add (((hSint.add hLint).add hEint).const_mul (1-alpha)))
    (hSint.add hLint) (taskSigma S)
  filter_upwards [hx, hy, hg, hs] with ω hxω hyω hgω hsω
  simp only [Pi.sub_def, Pi.add_def] at hsω hgω hyω hxω
  rw [hgω, hyω, hxω] at hsω
  calc
    _ = alpha * m + (1 - alpha) * S ω - S ω := hsω
    _ = alpha * (m - S ω) := by ring


/-- Affine relative-score bias from a conditionally unbiased observation Z of task state S.
The premise about Z is discharged by condExp_task_signal or condExp_task_score below. -/
theorem task_relative_error_from_observation (P : Measure Ω) [IsProbabilityMeasure P]
    {S L J Z : Ω → ℝ} (hS : Measurable S) (hL : Measurable L) (hJ : Measurable J)
    (hiL : IndepFun L S P) (hiJ : IndepFun J S P)
    (hzL : ∫ ω, L ω ∂P = 0) (hzJ : ∫ ω, J ω ∂P = 0)
    (hLint : Integrable L P) (hJint : Integrable J P) (hZint : Integrable Z P)
    (hZcond : P[Z | taskSigma S] =ᵐ[P] S) (m k : ℝ) :
    P[(fun ω => k * (Z ω - m) - (L ω - J ω)) | taskSigma S] =ᵐ[P]
      fun ω => k * (S ω - m) := by
  have hg := condExp_task_affine P hS hZint (-k*m) k
  have hg' : P[(fun ω => k * (Z ω - m)) | taskSigma S] =ᵐ[P]
      fun ω => k * (S ω - m) := by
    have heq : (fun ω => k * (Z ω - m)) = fun ω => -k*m + k*Z ω := by
      funext ω
      ring
    rw [heq]
    filter_upwards [hg, hZcond] with ω hgω hzω
    rw [hgω, hzω]
    ring
  have ha := condExp_task_actual_gap P hS hL hJ hiL hiJ hzL hzJ hLint hJint
  have hs := condExp_sub (μ := P) ((hZint.sub (integrable_const m)).const_mul k)
    (hLint.sub hJint) (taskSigma S)
  filter_upwards [hg', ha, hs] with ω hgω haω hsω
  simpa only [Pi.sub_def, hgω, haω, sub_zero] using hsω

/-- Interim placement error: compare perceived relative score k*(Y-m) to actual L-J. -/
/- [MH-T6 同一考后信息阶段] 平均相对误差=k(S−m)，观察量是 Y；
明确减去实际相对成绩 Li−Lj，不能把自认为领先直接叫作高置。 -/
theorem task_interim_placement_error (P : Measure Ω) [IsProbabilityMeasure P]
    {S L J E : Ω → ℝ}
    (hS : Measurable S) (hL : Measurable L) (hJ : Measurable J) (hE : Measurable E)
    (hiL : IndepFun L S P) (hiJ : IndepFun J S P) (hiE : IndepFun E S P)
    (hzL : ∫ ω, L ω ∂P = 0) (hzJ : ∫ ω, J ω ∂P = 0) (hzE : ∫ ω, E ω ∂P = 0)
    (hSint : Integrable S P) (hLint : Integrable L P)
    (hJint : Integrable J P) (hEint : Integrable E P) (m k : ℝ) :
    P[(fun ω => k * (S ω + L ω + E ω - m) - (L ω - J ω)) | taskSigma S] =ᵐ[P]
      fun ω => k * (S ω - m) := by
  exact task_relative_error_from_observation P hS hL hJ hiL hiJ hzL hzJ hLint hJint
    ((hSint.add hLint).add hEint)
    (condExp_task_signal P hS hL hE hiL hiE hzL hzE hSint hLint hEint) m k

/-- Posterior placement error uses the revealed own score X=S+L, rather than the signal Y. -/
/- [MH-T7 已知自身成绩阶段] 观察量换成 X=S+L；仍明确减去实际相对成绩。 -/
theorem task_posterior_placement_error (P : Measure Ω) [IsProbabilityMeasure P]
    {S L J : Ω → ℝ} (hS : Measurable S) (hL : Measurable L) (hJ : Measurable J)
    (hiL : IndepFun L S P) (hiJ : IndepFun J S P)
    (hzL : ∫ ω, L ω ∂P = 0) (hzJ : ∫ ω, J ω ∂P = 0)
    (hSint : Integrable S P) (hLint : Integrable L P) (hJint : Integrable J P) (m k : ℝ) :
    P[(fun ω => k * (S ω + L ω - m) - (L ω - J ω)) | taskSigma S] =ᵐ[P]
      fun ω => k * (S ω - m) := by
  exact task_relative_error_from_observation P hS hL hJ hiL hiJ hzL hzJ hLint hJint
    (hSint.add hLint) (condExp_task_score P hS hL hiL hzL hSint hLint) m k

end Overprecision.Literature.MooreHealy2008




/-! ===== Applications: integrated probability proof ===== -/

noncomputable section
open MeasureTheory ProbabilityTheory Overprecision.Literature.MooreHealy2008.MHJoint Overprecision.Literature.MooreHealy2008.MHRegression
open scoped NNReal
namespace Overprecision.Literature.MooreHealy2008

/- [MH-B1 原文正态说明模型] 坐标均值为(m,0,0,0)；m是事前共同表现预期。 -/
def modelMeans (m : ℝ) : Fin 4 → ℝ := ![m, 0, 0, 0]
/- [MH-B2 方差参数] 坐标方差为(vS,vL,vL,vE)；ℝ≥0允许退化零方差。
共同任务不确定性、个体差异、信号误差分别由vS、vL、vE描述。 -/
def modelVariances (vS vL vE : ℝ≥0) : Fin 4 → ℝ≥0 := ![vS, vL, vL, vE]
/- [MH-B3 正确指定基准] P=N(m,vS)⊗N(0,vL)⊗N(0,vL)⊗N(0,vE)。
把原文主观高斯模型同时用作真实生成过程是此处明确采用的基准假设。 -/
def modelLaw (m : ℝ) (vS vL vE : ℝ≥0) : Measure MHJoint.State :=
  jointLaw (modelMeans m) (modelVariances vS vL vE)

instance modelLaw_probability (m : ℝ) (vS vL vE : ℝ≥0) :
    IsProbabilityMeasure (modelLaw m vS vL vE) := inferInstanceAs
      (IsProbabilityMeasure (jointLaw (modelMeans m) (modelVariances vS vL vE)))

def task : MHJoint.State → ℝ := linearObs ![1, 0, 0, 0]
def selfScore : MHJoint.State → ℝ := linearObs ![1, 1, 0, 0]
def otherScore : MHJoint.State → ℝ := linearObs ![1, 0, 1, 0]
def signal : MHJoint.State → ℝ := linearObs ![1, 1, 0, 1]

/- [MH-B4 原文关系] S=ω0，Xi=S+Li，Xj=S+Lj，Yi=Xi+Ei。Xi与Xj共享S，所以通常相关。 -/
theorem model_observables (ω : MHJoint.State) :
    task ω = ω 0 ∧ selfScore ω = ω 0 + ω 1 ∧
      otherScore ω = ω 0 + ω 2 ∧ signal ω = selfScore ω + ω 3 := by
  simp [task, selfScore, otherScore, signal, linearObs, coord, Fin.sum_univ_succ, add_assoc]

theorem selfScore_mean (m : ℝ) (vS vL vE : ℝ≥0) :
    ∫ ω, selfScore ω ∂modelLaw m vS vL vE = m := by
  change ∫ ω, linearObs _ ω ∂jointLaw _ _ = _
  rw [linearObs_mean]
  simp [modelMeans, Fin.sum_univ_succ]

theorem otherScore_mean (m : ℝ) (vS vL vE : ℝ≥0) :
    ∫ ω, otherScore ω ∂modelLaw m vS vL vE = m := by
  change ∫ ω, linearObs _ ω ∂jointLaw _ _ = _
  rw [linearObs_mean]
  simp [modelMeans, Fin.sum_univ_succ]

theorem signal_mean (m : ℝ) (vS vL vE : ℝ≥0) :
    ∫ ω, signal ω ∂modelLaw m vS vL vE = m := by
  change ∫ ω, linearObs _ ω ∂jointLaw _ _ = _
  rw [linearObs_mean]
  simp [modelMeans, Fin.sum_univ_succ]

theorem self_signal_covariance (m : ℝ) (vS vL vE : ℝ≥0) :
    covariance selfScore signal (modelLaw m vS vL vE) = (vS : ℝ) + vL := by
  change covariance (linearObs _) (linearObs _) (jointLaw _ _) = _
  rw [linearObs_covariance]
  simp [modelVariances, Fin.sum_univ_succ]

theorem other_signal_covariance (m : ℝ) (vS vL vE : ℝ≥0) :
    covariance otherScore signal (modelLaw m vS vL vE) = (vS : ℝ) := by
  change covariance (linearObs _) (linearObs _) (jointLaw _ _) = _
  rw [linearObs_covariance]
  simp [modelVariances, Fin.sum_univ_succ]

theorem other_self_covariance (m : ℝ) (vS vL vE : ℝ≥0) :
    covariance otherScore selfScore (modelLaw m vS vL vE) = (vS : ℝ) := by
  change covariance (linearObs _) (linearObs _) (jointLaw _ _) = _
  rw [linearObs_covariance]
  simp [modelVariances, Fin.sum_univ_succ]

theorem signal_variance (m : ℝ) (vS vL vE : ℝ≥0) :
    ProbabilityTheory.variance signal (modelLaw m vS vL vE) =
      (vS : ℝ) + vL + vE := by
  change ProbabilityTheory.variance (linearObs _) (jointLaw _ _) = _
  rw [linearObs_variance]
  simp [modelVariances, Fin.sum_univ_succ, add_assoc]

theorem selfScore_variance (m : ℝ) (vS vL vE : ℝ≥0) :
    ProbabilityTheory.variance selfScore (modelLaw m vS vL vE) =
      (vS : ℝ) + vL := by
  change ProbabilityTheory.variance (linearObs _) (jointLaw _ _) = _
  rw [linearObs_variance]
  simp [modelVariances, Fin.sum_univ_succ]

/- [MH-B5 原模型＋作者勘误] D=vS+vL+vE>0，Cov(Xi,Yi)=vS+vL，Var(Yi)=D。
代入已证高斯回归，得到 E[Xi|σ(Yi)]=αm+(1−α)Yi，α=vE/D。
步骤：由线性映射给出联合高斯 → 计算协方差比例 → 通用条件期望 → 通分为更正公式。 -/
theorem self_condExp_signal (m : ℝ) (vS vL vE : ℝ≥0)
    (hD : 0 < (vS : ℝ) + vL + vE) :
    (modelLaw m vS vL vE)[selfScore | MeasurableSpace.comap signal inferInstance] =ᵐ[
      modelLaw m vS vL vE] fun ω =>
        regressiveEstimate m (signal ω) (correctedPriorWeight vS vL vE) := by
  have hg := linearObs_pair_gaussian (modelMeans m) (modelVariances vS vL vE)
    ![1, 1, 0, 0] ![1, 1, 0, 1]
  have hc : covariance selfScore signal (modelLaw m vS vL vE) =
      (((vS : ℝ) + vL) / ((vS : ℝ) + vL + vE)) *
        ProbabilityTheory.variance signal (modelLaw m vS vL vE) := by
    rw [self_signal_covariance, signal_variance]
    exact (div_mul_cancel₀ _ (ne_of_gt hD)).symm
  have h := gaussian_condExp_affine (X := selfScore) (Y := signal)
    (P := modelLaw m vS vL vE) hg (linearObs_measurable _) (linearObs_measurable _)
    (((vS : ℝ) + vL) / ((vS : ℝ) + vL + vE)) hc
  change (modelLaw m vS vL vE)[selfScore | MeasurableSpace.comap signal inferInstance]
    =ᵐ[modelLaw m vS vL vE] _ at h
  simp only [selfScore_mean, signal_mean] at h
  filter_upwards [h] with ω hω
  rw [hω]
  unfold regressiveEstimate correctedPriorWeight
  field_simp [ne_of_gt hD]
  ring

/- [MH-B6 同时点补充推导] Cov(Xj,Yi)=vS，只共享任务因素。
因此 E[Xj|σ(Yi)]=m+(vS/D)(Yi−m)。不把不同信息阶段的系数混用。 -/
theorem other_condExp_signal (m : ℝ) (vS vL vE : ℝ≥0)
    (hD : 0 < (vS : ℝ) + vL + vE) :
    (modelLaw m vS vL vE)[otherScore | MeasurableSpace.comap signal inferInstance] =ᵐ[
      modelLaw m vS vL vE] fun ω =>
        m + (vS : ℝ) / ((vS : ℝ) + vL + vE) * (signal ω - m) := by
  have hg := linearObs_pair_gaussian (modelMeans m) (modelVariances vS vL vE)
    ![1, 0, 1, 0] ![1, 1, 0, 1]
  have hc : covariance otherScore signal (modelLaw m vS vL vE) =
      ((vS : ℝ) / ((vS : ℝ) + vL + vE)) *
        ProbabilityTheory.variance signal (modelLaw m vS vL vE) := by
    rw [other_signal_covariance, signal_variance]
    exact (div_mul_cancel₀ _ (ne_of_gt hD)).symm
  have h := gaussian_condExp_affine (X := otherScore) (Y := signal)
    (P := modelLaw m vS vL vE) hg (linearObs_measurable _) (linearObs_measurable _)
    ((vS : ℝ) / ((vS : ℝ) + vL + vE)) hc
  change (modelLaw m vS vL vE)[otherScore | MeasurableSpace.comap signal inferInstance]
    =ᵐ[modelLaw m vS vL vE] _ at h
  simp only [otherScore_mean, signal_mean] at h
  filter_upwards [h] with ω hω
  rw [hω]
  ring

/- [MH-B7 原文后验阶段均值] 条件信息为σ(Xi)，
E[Xj|σ(Xi)]=m+vS/(vS+vL)(Xi−m)。不宣称此处已验证完整历史σ(Xi,Yi)的条件分布核。 -/
theorem other_condExp_self (m : ℝ) (vS vL vE : ℝ≥0)
    (hV : 0 < (vS : ℝ) + vL) :
    (modelLaw m vS vL vE)[otherScore | MeasurableSpace.comap selfScore inferInstance] =ᵐ[
      modelLaw m vS vL vE] fun ω =>
        m + (vS : ℝ) / ((vS : ℝ) + vL) * (selfScore ω - m) := by
  have hg := linearObs_pair_gaussian (modelMeans m) (modelVariances vS vL vE)
    ![1, 0, 1, 0] ![1, 1, 0, 0]
  have hc : covariance otherScore selfScore (modelLaw m vS vL vE) =
      ((vS : ℝ) / ((vS : ℝ) + vL)) *
        ProbabilityTheory.variance selfScore (modelLaw m vS vL vE) := by
    rw [other_self_covariance, selfScore_variance]
    exact (div_mul_cancel₀ _ (ne_of_gt hV)).symm
  have h := gaussian_condExp_affine (X := otherScore) (Y := selfScore)
    (P := modelLaw m vS vL vE) hg (linearObs_measurable _) (linearObs_measurable _)
    ((vS : ℝ) / ((vS : ℝ) + vL)) hc
  change (modelLaw m vS vL vE)[otherScore | MeasurableSpace.comap selfScore inferInstance]
    =ᵐ[modelLaw m vS vL vE] _ at h
  simp only [otherScore_mean, selfScore_mean] at h
  filter_upwards [h] with ω hω
  rw [hω]
  ring

end Overprecision.Literature.MooreHealy2008


/-! ===== CanonicalTaskErrors: integrated probability proof ===== -/

/-!
【补充推导，连接原文模型与作者勘误】
这部分把通用任务平均引理实例化到四个独立 Gaussian 坐标组成的实际联合概率空间。
self_estimation_error_by_task 的被平均对象是真正的 E[X_i|Y_i]-X_i；
interim_placement_error_by_task 同时使用 E[X_i|Y_i] 和 E[X_j|Y_i]；
posterior_placement_error_by_task 在 X_i 已揭晓后使用 E[X_j|X_i]。
三者均减去实际表现或实际相对差；“自认为领先”本身没有被直接定义为高置。
task_error_signs 说明何时得到严格的容易/困难任务符号，结论仍是条件平均而非逐人误差。
-/
noncomputable section
open MeasureTheory ProbabilityTheory Overprecision.Literature.MooreHealy2008.MHJoint
open scoped NNReal
namespace Overprecision.Literature.MooreHealy2008

theorem task_eq_coord : task = coord 0 := by
  funext ω
  exact (model_observables ω).1

theorem selfScore_eq_coords : selfScore = fun ω => coord 0 ω + coord 1 ω := by
  funext ω
  exact (model_observables ω).2.1

theorem otherScore_eq_coords : otherScore = fun ω => coord 0 ω + coord 2 ω := by
  funext ω
  exact (model_observables ω).2.2.1

theorem signal_eq_coords : signal = fun ω => coord 0 ω + coord 1 ω + coord 3 ω := by
  funext ω
  rw [(model_observables ω).2.2.2, selfScore_eq_coords]
  rfl

theorem model_coord_zero_mean (m : ℝ) (vS vL vE : ℝ≥0) (k : Fin 4) (hk : k ≠ 0) :
    ∫ ω, coord k ω ∂modelLaw m vS vL vE = 0 := by
  change ∫ ω, coord k ω ∂jointLaw _ _ = _
  rw [coordinate_mean]
  fin_cases k <;> simp_all [modelMeans]

theorem model_coord_integrable (m : ℝ) (vS vL vE : ℝ≥0) (k : Fin 4) :
    Integrable (coord k) (modelLaw m vS vL vE) :=
  (coordinate_gaussian (modelMeans m) (modelVariances vS vL vE) k).integrable

theorem model_coord_indep_task (m : ℝ) (vS vL vE : ℝ≥0) (k : Fin 4) (hk : k ≠ 0) :
    IndepFun (coord k) (coord 0) (modelLaw m vS vL vE) :=
  (coordinate_independent (modelMeans m) (modelVariances vS vL vE)).indepFun hk

/-- Full chain: the genuine Bayesian estimator, then its task-conditional actual error. -/
/- [MH-C1 完整证明链] 内层使用真正的 E[Xi|σ(Yi)]，外层按σ(S)平均实际误差。
先由MH-B5替换内层条件期望，再用condExp_congr_ae把替换传入外层，最后应用MH-T5。 -/
theorem self_estimation_error_by_task (m : ℝ) (vS vL vE : ℝ≥0)
    (hD : 0 < (vS : ℝ) + vL + vE) :
    (modelLaw m vS vL vE)[
      (fun ω => ((modelLaw m vS vL vE)[selfScore | taskSigma signal]) ω - selfScore ω) |
      taskSigma task] =ᵐ[modelLaw m vS vL vE]
      fun ω => correctedPriorWeight vS vL vE * (m - task ω) := by
  have hCE := self_condExp_signal m vS vL vE hD
  have hreplace := condExp_congr_ae (m := taskSigma task)
    (hCE.sub (Filter.EventuallyEq.rfl (f := selfScore)))
  have htask := task_estimation_error (modelLaw m vS vL vE)
    (coordinate_measurable 0) (coordinate_measurable 1) (coordinate_measurable 3)
    (model_coord_indep_task m vS vL vE 1 (by decide))
    (model_coord_indep_task m vS vL vE 3 (by decide))
    (model_coord_zero_mean m vS vL vE 1 (by decide))
    (model_coord_zero_mean m vS vL vE 3 (by decide))
    (model_coord_integrable m vS vL vE 0)
    (model_coord_integrable m vS vL vE 1)
    (model_coord_integrable m vS vL vE 3) m (correctedPriorWeight vS vL vE)
  simp only [Pi.sub_def, regressiveEstimate, task_eq_coord, selfScore_eq_coords,
    signal_eq_coords] at hreplace ⊢
  exact hreplace.trans htask


/-- Same interim information for both assessments; subtract the actual relative performance. -/
/- [MH-C2 完整相对证明链] 两个内层预测都条件于同一个σ(Yi)。
主观差减实际差；用MH-B5/B6并通分得到(vL/D)(Yi−m)−(Li−Lj)，再按任务平均。 -/
theorem interim_placement_error_by_task (m : ℝ) (vS vL vE : ℝ≥0)
    (hD : 0 < (vS : ℝ) + vL + vE) :
    (modelLaw m vS vL vE)[
      (fun ω => ((modelLaw m vS vL vE)[selfScore | taskSigma signal]) ω -
        ((modelLaw m vS vL vE)[otherScore | taskSigma signal]) ω -
        (selfScore ω - otherScore ω)) | taskSigma task] =ᵐ[modelLaw m vS vL vE]
      fun ω => (vL : ℝ) / ((vS : ℝ) + vL + vE) * (task ω - m) := by
  have hself := self_condExp_signal m vS vL vE hD
  have hother := other_condExp_signal m vS vL vE hD
  have hdiff :
      (fun ω => ((modelLaw m vS vL vE)[selfScore | taskSigma signal]) ω -
        ((modelLaw m vS vL vE)[otherScore | taskSigma signal]) ω -
        (selfScore ω - otherScore ω)) =ᵐ[modelLaw m vS vL vE]
      fun ω => (vL : ℝ) / ((vS : ℝ) + vL + vE) *
        (coord 0 ω + coord 1 ω + coord 3 ω - m) - (coord 1 ω - coord 2 ω) := by
    filter_upwards [hself, hother] with ω hs ho
    rw [hs, ho]
    simp only [regressiveEstimate, correctedPriorWeight, signal_eq_coords,
      selfScore_eq_coords, otherScore_eq_coords]
    field_simp [ne_of_gt hD]
    ring
  have htask := task_interim_placement_error (modelLaw m vS vL vE)
    (coordinate_measurable 0) (coordinate_measurable 1)
    (coordinate_measurable 2) (coordinate_measurable 3)
    (model_coord_indep_task m vS vL vE 1 (by decide))
    (model_coord_indep_task m vS vL vE 2 (by decide))
    (model_coord_indep_task m vS vL vE 3 (by decide))
    (model_coord_zero_mean m vS vL vE 1 (by decide))
    (model_coord_zero_mean m vS vL vE 2 (by decide))
    (model_coord_zero_mean m vS vL vE 3 (by decide))
    (model_coord_integrable m vS vL vE 0)
    (model_coord_integrable m vS vL vE 1)
    (model_coord_integrable m vS vL vE 2)
    (model_coord_integrable m vS vL vE 3)
    m ((vL : ℝ) / ((vS : ℝ) + vL + vE))
  rw [task_eq_coord]
  exact (condExp_congr_ae hdiff).trans htask

/-- Posterior-stage relative error: the own score is now known exactly. -/
/- [MH-C3 已知自身成绩] 自己用已知Xi，他人用 E[Xj|σ(Xi)]；
减去真实Xi−Xj后，任务平均误差为[vL/(vS+vL)](S−m)。 -/
theorem posterior_placement_error_by_task (m : ℝ) (vS vL vE : ℝ≥0)
    (hV : 0 < (vS : ℝ) + vL) :
    (modelLaw m vS vL vE)[
      (fun ω => selfScore ω - ((modelLaw m vS vL vE)[otherScore | taskSigma selfScore]) ω -
        (selfScore ω - otherScore ω)) | taskSigma task] =ᵐ[modelLaw m vS vL vE]
      fun ω => (vL : ℝ) / ((vS : ℝ) + vL) * (task ω - m) := by
  have hother := other_condExp_self m vS vL vE hV
  have hdiff :
      (fun ω => selfScore ω - ((modelLaw m vS vL vE)[otherScore | taskSigma selfScore]) ω -
        (selfScore ω - otherScore ω)) =ᵐ[modelLaw m vS vL vE]
      fun ω => (vL : ℝ) / ((vS : ℝ) + vL) *
        (coord 0 ω + coord 1 ω - m) - (coord 1 ω - coord 2 ω) := by
    filter_upwards [hother] with ω ho
    rw [ho]
    simp only [selfScore_eq_coords, otherScore_eq_coords]
    field_simp [ne_of_gt hV]
    ring
  have htask := task_posterior_placement_error (modelLaw m vS vL vE)
    (coordinate_measurable 0) (coordinate_measurable 1) (coordinate_measurable 2)
    (model_coord_indep_task m vS vL vE 1 (by decide))
    (model_coord_indep_task m vS vL vE 2 (by decide))
    (model_coord_zero_mean m vS vL vE 1 (by decide))
    (model_coord_zero_mean m vS vL vE 2 (by decide))
    (model_coord_integrable m vS vL vE 0)
    (model_coord_integrable m vS vL vE 1)
    (model_coord_integrable m vS vL vE 2) m ((vL : ℝ) / ((vS : ℝ) + vL))
  rw [task_eq_coord]
  exact (condExp_congr_ae hdiff).trans htask


/-- The task-conditional average of the genuine Bayesian own-score estimation error. -/
def taskEstimationBias (m : ℝ) (vS vL vE : ℝ≥0) : State → ℝ :=
  (modelLaw m vS vL vE)[
    (fun ω => ((modelLaw m vS vL vE)[selfScore | taskSigma signal]) ω - selfScore ω) |
    taskSigma task]

/-- The task-conditional average relative error, with both predictions made at interim. -/
def taskInterimPlacementBias (m : ℝ) (vS vL vE : ℝ≥0) : State → ℝ :=
  (modelLaw m vS vL vE)[
    (fun ω => ((modelLaw m vS vL vE)[selfScore | taskSigma signal]) ω -
      ((modelLaw m vS vL vE)[otherScore | taskSigma signal]) ω -
      (selfScore ω - otherScore ω)) | taskSigma task]

/-- Strict hard/easy signs require positive signal noise and positive idiosyncratic dispersion.
The signs concern conditional average errors, not each participant's realized error. -/
/- [MH-C4 严格难易符号] vE>0使α>0，vL>0使相对系数>0。
在共同任务比预期容易(S>m)时：条件平均绝对误差负、相对误差正；困难时反向。
结论几乎处处，针对条件平均，绝非每个人逐状态误差的必然符号。 -/
theorem task_error_signs (m : ℝ) (vS vL vE : ℝ≥0)
    (hE : 0 < (vE : ℝ)) (hL : 0 < (vL : ℝ)) :
    ∀ᵐ ω ∂modelLaw m vS vL vE,
      (m < task ω → taskEstimationBias m vS vL vE ω < 0 ∧
        0 < taskInterimPlacementBias m vS vL vE ω) ∧
      (task ω < m → 0 < taskEstimationBias m vS vL vE ω ∧
        taskInterimPlacementBias m vS vL vE ω < 0) := by
  have hD : 0 < (vS : ℝ) + vL + vE :=
    add_pos_of_nonneg_of_pos (add_nonneg vS.coe_nonneg vL.coe_nonneg) hE
  have ha : 0 < correctedPriorWeight vS vL vE := div_pos hE hD
  have hk : 0 < (vL : ℝ) / ((vS : ℝ) + vL + vE) := div_pos hL hD
  filter_upwards [self_estimation_error_by_task m vS vL vE hD,
    interim_placement_error_by_task m vS vL vE hD] with ω he hp
  dsimp only [taskEstimationBias, taskInterimPlacementBias]
  rw [he, hp]
  constructor
  · intro hs
    exact ⟨mul_neg_of_pos_of_neg ha (sub_neg.mpr hs), mul_pos hk (sub_pos.mpr hs)⟩
  · intro hs
    exact ⟨mul_pos ha (sub_pos.mpr hs), mul_neg_of_pos_of_neg hk (sub_neg.mpr hs)⟩

end Overprecision.Literature.MooreHealy2008


