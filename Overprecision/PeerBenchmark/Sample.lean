import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# 同样本人数的参照均分

每位同伴的成绩是共同任务成分加个人成分。这里剥离共同成分，只建模
各人的零均值个人成分。样本人数决定每人的权重和均分的噪声方差。
第 0 个坐标可代表对手，其他坐标与该坐标独立。
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ProbabilityTheory

namespace Overprecision.PeerBenchmark.Sample

/-- 样本状态记录每个入选同伴的个人表现。 -/
abbrev Scores (N : ℕ) := Fin N → ℝ

/-- 每位同伴的个人表现服从均值零、方差 `l` 的高斯分布，样本联合律取乘积。 -/
def peerLaw (N : ℕ) (l : ℝ≥0) : Measure (Scores N) :=
  Measure.pi (fun _ : Fin N => gaussianReal 0 l)

instance peerLaw_probability (N : ℕ) (l : ℝ≥0) :
    IsProbabilityMeasure (peerLaw N l) := by
  unfold peerLaw
  infer_instance

/-- 每个同伴在等权均分中的系数。用于均分的定理要求样本人数大于零。 -/
def weight (N : ℕ) : ℝ≥0 := 1 / N

/-- 均分的个人成分噪声方差。 -/
def meanVar (N : ℕ) (l : ℝ≥0) : ℝ≥0 := l / N

/-- 每人权重为 `c` 的个人成分加总。 -/
def scaledSum (N : ℕ) (c : ℝ≥0) (ω : Scores N) : ℝ :=
  (c : ℝ) * ∑ j, ω j

/-- `N` 个同伴中个人成分的等权平均。 -/
def peerMean (N : ℕ) : Scores N → ℝ := scaledSum N (weight N)

/-- 对手以外的 `K` 人对 `K+1` 人均分贡献的噪声方差。 -/
def restVar (K : ℕ) (l : ℝ≥0) : ℝ≥0 := (K : ℝ≥0) * weight (K + 1) ^ 2 * l

private theorem coordinate_hasLaw (N : ℕ) (l : ℝ≥0) (j : Fin N) :
    HasLaw (fun ω : Scores N => ω j) (gaussianReal 0 l) (peerLaw N l) :=
  (measurePreserving_eval (fun _ : Fin N => gaussianReal 0 l) j).hasLaw

private theorem coordinates_independent (N : ℕ) (l : ℝ≥0) :
    iIndepFun (fun (j : Fin N) (ω : Scores N) => ω j) (peerLaw N l) :=
  iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)

private def sumMap (N : ℕ) (c : ℝ≥0) : Scores N →L[ℝ] ℝ :=
  (c : ℝ) • ∑ j : Fin N, ContinuousLinearMap.proj j

private theorem sumMap_eq (N : ℕ) (c : ℝ≥0) :
    (sumMap N c : Scores N → ℝ) = scaledSum N c := by
  funext ω
  simp [sumMap, scaledSum]

private theorem scaledSum_gaussian (N : ℕ) (c l : ℝ≥0) :
    HasGaussianLaw (scaledSum N c) (peerLaw N l) := by
  -- 独立高斯坐标构成联合高斯，带权加总是连续线性变换。
  have hj : HasGaussianLaw id (peerLaw N l) :=
    iIndepFun.hasGaussianLaw (fun j => (coordinate_hasLaw N l j).hasGaussianLaw)
      (coordinates_independent N l)
  simpa only [Function.comp_def, id_eq, sumMap_eq] using hj.map (sumMap N c)

private theorem scaledSum_measurable (N : ℕ) (c : ℝ≥0) :
    Measurable (scaledSum N c) := by
  rw [← sumMap_eq]
  exact (sumMap N c).measurable

private theorem scaledSum_mean (N : ℕ) (c l : ℝ≥0) :
    ∫ ω, scaledSum N c ω ∂peerLaw N l = 0 := by
  -- 有限和与积分交换，每位同伴的个人成分均值为零。
  have hmean (j : Fin N) : ∫ ω : Scores N, ω j ∂peerLaw N l = 0 := by
    rw [(coordinate_hasLaw N l j).integral_eq, integral_id_gaussianReal]
  unfold scaledSum
  rw [integral_const_mul, integral_finsetSum]
  · simp [hmean]
  · intro j _
    exact (coordinate_hasLaw N l j).hasGaussianLaw.integrable

private theorem scaledSum_variance (N : ℕ) (c l : ℝ≥0) :
    Var[scaledSum N c; peerLaw N l] = ((N : ℝ≥0) * c ^ 2 * l : ℝ≥0) := by
  let X (j : Fin N) (ω : Scores N) := ω j
  have hvar (j : Fin N) : Var[X j; peerLaw N l] = l := by
    rw [(coordinate_hasLaw N l j).variance_eq, variance_id_gaussianReal]
  -- 独立性使交叉项为零。未缩放的方差是 N*l，再乘缩放系数的平方。
  have hsum : Var[∑ j, X j; peerLaw N l] = ∑ _ : Fin N, (l : ℝ) := by
    rw [IndepFun.variance_sum]
    · simp_rw [hvar]
    · intro j _
      exact (coordinate_hasLaw N l j).hasGaussianLaw.memLp_two
    · intro i _ j _ hij
      exact (coordinates_independent N l).indepFun hij
  have hscale : scaledSum N c = fun ω => (c : ℝ) * (∑ j, X j) ω := by
    funext ω
    simp [scaledSum, X, Finset.sum_apply]
  have hcount : (∑ _ : Fin N, (l : ℝ)) = (N : ℝ) * (l : ℝ) := by
    simp [nsmul_eq_mul]
  rw [hscale, variance_const_mul, hsum, hcount]
  simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast]
  ring

/-- 带权加总的推前分布。给出真实概率律以及高斯律的两个参数。 -/
theorem scaledSum_hasLaw (N : ℕ) (c l : ℝ≥0) :
    HasLaw (scaledSum N c) (gaussianReal 0 ((N : ℝ≥0) * c ^ 2 * l)) (peerLaw N l) := by
  refine ⟨(scaledSum_measurable N c).aemeasurable, ?_⟩
  rw [(scaledSum_gaussian N c l).map_eq_gaussianReal, scaledSum_mean, scaledSum_variance,
    Real.toNNReal_coe]

private theorem scaledVariance_eq_meanVar (N : ℕ) (l : ℝ≥0) (hN : N ≠ 0) :
    (N : ℝ≥0) * weight N ^ 2 * l = meanVar N l := by
  apply NNReal.eq
  simp only [weight, meanVar, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_div,
    NNReal.coe_natCast, NNReal.coe_one]
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  field_simp [hNr]

/-- 等权均分从 `N` 个独立同伴得到，其方差是 `l/N`。 -/
theorem peerMean_hasLaw (N : ℕ) (l : ℝ≥0) (hN : N ≠ 0) :
    HasLaw (peerMean N) (gaussianReal 0 (meanVar N l)) (peerLaw N l) := by
  rw [peerMean, ← scaledVariance_eq_meanVar N l hN]
  exact scaledSum_hasLaw N (weight N) l

/-- 对手权重仍是 `1/(K+1)`，其余 `K` 人也各保留这同一个权重。 -/
theorem include_mean_split (K : ℕ) (ω : Scores (K + 1)) :
    peerMean (K + 1) ω =
      (weight (K + 1) : ℝ) * ω 0 + scaledSum K (weight (K + 1)) (fun j => ω j.succ) := by
  -- 把总和中的第 0 项取出，再按乘法分配律拆成两块。
  simp only [peerMean, scaledSum, Fin.sum_univ_succ, mul_add]

/-- 把对手从等权均分中拆出，剩余项与它独立。联合律是两个高斯律的乘积。 -/
theorem opponent_rest_hasLaw (K : ℕ) (l : ℝ≥0) :
    HasLaw (fun ω : Scores (K + 1) =>
      (ω 0, scaledSum K (weight (K + 1)) (fun i => ω i.succ)))
      ((gaussianReal 0 l).prod (gaussianReal 0 (restVar K l))) (peerLaw (K + 1) l) := by
  -- 先把第 0 坐标和其余 K 维分开，重新排列后测度仍为乘积。
  let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => ℝ) 0
  have hsplit : MeasurePreserving split (peerLaw (K + 1) l) ((gaussianReal 0 l).prod (peerLaw K l)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (K + 1) => gaussianReal 0 l) 0
  -- 再对右侧坐标做带权加总。它的方差是 K*l/(K+1)^2。
  have htail : MeasurePreserving (scaledSum K (weight (K + 1))) (peerLaw K l)
      (gaussianReal 0 (restVar K l)) :=
    ⟨scaledSum_measurable K _, (scaledSum_hasLaw K (weight (K + 1)) l).map_eq⟩
  exact ((MeasurePreserving.id (gaussianReal 0 l)).prod htail |>.comp hsplit).hasLaw

/-- 剔除时另取 `N` 个同伴，仍保留目标对手为独立坐标以评价真实相对表现。 -/
theorem excluded_opponent_mean_hasLaw (N : ℕ) (l : ℝ≥0) (hN : N ≠ 0) :
    HasLaw (fun ω : ℝ × Scores N => (ω.1, peerMean N ω.2))
      ((gaussianReal 0 l).prod (gaussianReal 0 (meanVar N l)))
      ((gaussianReal 0 l).prod (peerLaw N l)) := by
  have havg : MeasurePreserving (peerMean N) (peerLaw N l) (gaussianReal 0 (meanVar N l)) :=
    ⟨scaledSum_measurable N _, (peerMean_hasLaw N l hN).map_eq⟩
  exact ((MeasurePreserving.id (gaussianReal 0 l)).prod havg).hasLaw

/-- 对手项方差和其他 `K` 人的方差之和恰是 `K+1` 人均分的方差。 -/
theorem included_variance_eq (K : ℕ) (l : ℝ≥0) :
    weight (K + 1) ^ 2 * l + restVar K l = meanVar (K + 1) l := by
  rw [← scaledVariance_eq_meanVar (K + 1) l (Nat.succ_ne_zero K)]
  apply NNReal.eq
  simp only [restVar, Nat.cast_add, Nat.cast_one, NNReal.coe_add, NNReal.coe_mul,
    NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_one]
  ring

/-- 可选的、与样本独立的发布噪声在真实联合概率律中加入。 -/
theorem scaledSum_with_reporting_noise_hasLaw (N : ℕ) (c l r : ℝ≥0) :
    HasLaw (fun ω : Scores N × ℝ => scaledSum N c ω.1 + ω.2)
      (gaussianReal 0 ((N : ℝ≥0) * c ^ 2 * l + r))
      ((peerLaw N l).prod (gaussianReal 0 r)) := by
  -- 两个投影来自乘积概率空间，所以加在均分上的发布噪声独立。
  have hs := (scaledSum_hasLaw N c l).fun_comp
    (measurePreserving_fst (μ := peerLaw N l) (ν := gaussianReal 0 r)).hasLaw
  have hr := (measurePreserving_snd (μ := peerLaw N l) (ν := gaussianReal 0 r)).hasLaw
  have hi : IndepFun (fun ω : Scores N × ℝ => scaledSum N c ω.1) Prod.snd
      ((peerLaw N l).prod (gaussianReal 0 r)) :=
    indepFun_prod (scaledSum_measurable N c) measurable_id
  refine ⟨hs.aemeasurable.add hr.aemeasurable, ?_⟩
  -- 两项都是零均值高斯，方差相加。
  have hadd : (fun ω : Scores N × ℝ => scaledSum N c ω.1 + ω.2) =
      (fun ω : Scores N × ℝ => scaledSum N c ω.1) + Prod.snd := by
    funext ω
    rw [Pi.add_apply]
  rw [hadd]
  simpa only [zero_add] using
    gaussianReal_add_gaussianReal_of_indepFun hi hs.map_eq hr.map_eq

/-- 独立参照样本的均分加发布噪声，合计方差为 `l/N + r`。 -/
theorem peerMean_with_reporting_noise_hasLaw (N : ℕ) (l r : ℝ≥0) (hN : N ≠ 0) :
    HasLaw (fun ω : Scores N × ℝ => peerMean N ω.1 + ω.2)
      (gaussianReal 0 (meanVar N l + r)) ((peerLaw N l).prod (gaussianReal 0 r)) := by
  rw [peerMean, ← scaledVariance_eq_meanVar N l hN]
  exact scaledSum_with_reporting_noise_hasLaw N (weight N) l r

/-- 包含对手时，其他人的加总及发布噪声合计方差为 `restVar K l + r`。 -/
theorem remainder_with_reporting_noise_hasLaw (K : ℕ) (l r : ℝ≥0) :
    HasLaw (fun ω : Scores K × ℝ => scaledSum K (weight (K + 1)) ω.1 + ω.2)
      (gaussianReal 0 (restVar K l + r)) ((peerLaw K l).prod (gaussianReal 0 r)) :=
  scaledSum_with_reporting_noise_hasLaw K (weight (K + 1)) l r

end Overprecision.PeerBenchmark.Sample
