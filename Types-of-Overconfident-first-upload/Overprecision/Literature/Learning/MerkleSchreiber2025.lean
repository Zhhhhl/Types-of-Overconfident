import Overconfidence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp

/-!
# Merkle & Schreiber (2025): 命中/未命中反馈与区间宽度漂移

文献：Christoph Merkle and Philipp Schreiber, “Learning to be overprecise”,
Journal of Business Economics 95, 467–497 (2025), online 2024-09-10.
DOI: 10.1007/s11573-024-01203-w.
原文位置：§3, Hypothesis H2 后关于对称调整不能支持90%校准的讨论，
以及 §4.2.1, Eq. (4) 对命中收缩和未命中扩张的解释。
来源：https://link.springer.com/article/10.1007/s11573-024-01203-w

【范围】以下为对原文文字机制的数学重构，不是原文编号定理，也不声称
形式化完整 Bayesian learning、回归估计、样本结论或随机动态收敛。
假设在给定一期、给定信息后，当前宽度 W 为常数；H 是命中事件，
命中时宽度减 a，未命中时增 b。固定调整幅度是本重构的明确假设。
P 是真实概率，q=P(H)；a,b 为非负宽度调整量，正值表示严格调整。
保留 W≥a 以确保命中后的宽度不会为负。不使用宽度为负的路径解释。

证明路线：实际可测事件积分 → E[ΔW]=(1-q)b-qa → 零漂移条件
q=b/(a+b) → 对称调整仅在q=1/2有零漂移，90%目标需b=9a。
“零漂移”只是一期期望条件，不是已证明稳定性、收敛性或总体校准。
-/

noncomputable section
open MeasureTheory Set

namespace Overprecision.Literature.Learning.MerkleSchreiber2025

variable {Ω : Type*}

/-- [MS1] 实际状态上的宽度变化：命中 H 则减 a，否则增 b。 -/
def widthChange (H : Set Ω) (a b : ℝ) : Ω → ℝ := by
  classical
  exact H.piecewise (fun _ => -a) (fun _ => b)

/-- [MS2] 更新后的宽度 W'=W+ΔW；W 是给定本期信息后的确定宽度。 -/
def nextWidth (H : Set Ω) (W a b : ℝ) : Ω → ℝ :=
  fun ω => W + widthChange H a b ω

/-- [MS3] 漂移的代数表达；下方通过真实概率积分连接到这个函数。 -/
def drift (q a b : ℝ) : ℝ := (1-q)*b-q*a

/-- [MS4] 命中时，更新后宽度恰为 W-a。 -/
theorem nextWidth_of_hit {H : Set Ω} {ω : Ω} (hω : ω ∈ H) (W a b : ℝ) :
    nextWidth H W a b ω = W-a := by
  classical
  simp [nextWidth, widthChange, Set.piecewise, hω, sub_eq_add_neg]

/-- [MS5] 未命中时，更新后宽度恰为 W+b。 -/
theorem nextWidth_of_miss {H : Set Ω} {ω : Ω} (hω : ω ∉ H) (W a b : ℝ) :
    nextWidth H W a b ω = W+b := by
  classical
  simp [nextWidth, widthChange, Set.piecewise, hω]

/-- [MS6] 宽度可行性：a,b≥0 且 W≥a，更新后所有状态的宽度非负。
数学步骤：命中时 W-a≥0；未命中时 W+b≥a≥0。 -/
theorem nextWidth_nonneg (H : Set Ω) {W a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hW : a ≤ W) (ω : Ω) :
    0 ≤ nextWidth H W a b ω := by
  classical
  by_cases hω : ω ∈ H
  · rw [nextWidth_of_hit hω]
    linarith
  · rw [nextWidth_of_miss hω]
    linarith

variable [MeasurableSpace Ω]

/-- [MS7] 有限测度下，可测命中事件的两值更新量可积。
数学步骤：两个常数在有限测度下可积，再按可测 H 分段。 -/
theorem integrable_widthChange (P : Measure Ω) [IsFiniteMeasure P]
    {H : Set Ω} (hH : MeasurableSet H) (a b : ℝ) :
    Integrable (widthChange H a b) P := by
  classical
  exact Integrable.piecewise hH (integrable_const (-a)).integrableOn
    (integrable_const b).integrableOn

/-- [MS8] 更新后宽度也可积，因此下方均值具有通常的期望含义。 -/
theorem integrable_nextWidth (P : Measure Ω) [IsFiniteMeasure P]
    {H : Set Ω} (hH : MeasurableSet H) (W a b : ℝ) :
    Integrable (nextWidth H W a b) P :=
  (integrable_const W).add (integrable_widthChange P hH a b)

/-- [MS9] E[ΔW]=P(H)(-a)+P(Hᶜ)b=(1-q)b-qa。
Lean步骤：分段函数积分；常数的集合积分；概率补集公式；ring整理。
P.real H 是实际事件概率 (P H).toReal，不是任意假设的概率数。 -/
theorem mean_widthChange (P : Measure Ω) [IsProbabilityMeasure P]
    {H : Set Ω} (hH : MeasurableSet H) (a b : ℝ) :
    Overconfidence.mean P (widthChange H a b) = drift (P.real H) a b := by
  classical
  unfold Overconfidence.mean widthChange
  rw [integral_piecewise hH (integrable_const (-a)).integrableOn
    (integrable_const b).integrableOn]
  rw [setIntegral_const, setIntegral_const, probReal_compl_eq_one_sub hH]
  simp only [smul_eq_mul]
  unfold drift
  ring

/-- [MS10] E[W']-W=(1-q)b-qa；把实际更新宽度与漂移连接。
先对 W+ΔW 使用积分可加性，再用概率空间上常数的期望等于常数。 -/
theorem mean_nextWidth_sub (P : Measure Ω) [IsProbabilityMeasure P]
    {H : Set Ω} (hH : MeasurableSet H) (W a b : ℝ) :
    Overconfidence.mean P (nextWidth H W a b) - W = drift (P.real H) a b := by
  unfold Overconfidence.mean nextWidth
  rw [integral_add (integrable_const W) (integrable_widthChange P hH a b)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  change W + Overconfidence.mean P (widthChange H a b) - W = _
  rw [mean_widthChange P hH]
  ring

/-- [MS11] 展开并合并 q 项，漂移=b-(a+b)q。 -/
theorem drift_eq (q a b : ℝ) : drift q a b = b-(a+b)*q := by
  unfold drift
  ring

/-- [MS12] a+b>0 时，一期零漂移等价于 q=b/(a+b)。
数学步骤：0=b-(a+b)q ⇔ q(a+b)=b，再除以非零调整总量。 -/
theorem drift_zero_iff {q a b : ℝ} (hab : 0 < a+b) :
    drift q a b = 0 ↔ q = b/(a+b) := by
  rw [drift_eq, eq_div_iff (ne_of_gt hab)]
  constructor <;> intro h <;> nlinarith

/-- [MS13] 若命中率高于零漂移目标，则平均宽度缩小。
该符号结果没有声称下一期命中率一定改变或路径必然收敛。 -/
theorem drift_neg_iff {q a b : ℝ} (hab : 0 < a+b) :
    drift q a b < 0 ↔ b/(a+b) < q := by
  rw [drift_eq, div_lt_iff₀ hab]
  constructor <;> intro h <;> nlinarith

/-- [MS14] 对称调整 a=b 时，漂移=a(1-2q)。 -/
theorem symmetric_drift (q a : ℝ) : drift q a a = a*(1-2*q) := by
  unfold drift
  ring

/-- [MS15] a>0 的对称调整在且仅在 50% 命中率时为零漂移。 -/
theorem symmetric_zero_iff {q a : ℝ} (ha : 0 < a) :
    drift q a a = 0 ↔ q = 1/2 := by
  rw [symmetric_drift, mul_eq_zero, or_iff_right (ne_of_gt ha)]
  constructor <;> intro h <;> linarith

/-- [MS16] 在90%命中率处，对称调整的平均变化为 -(4/5)a。
这是计算得出的负漂移；不是以数据结论作为证明前提。 -/
theorem symmetric_drift_at_ninety (a : ℝ) :
    drift (9/10) a a = -(4/5)*a := by
  unfold drift
  ring

/-- [MS17] a>0 时，90%命中率处对称调整严格缩小平均宽度。 -/
theorem symmetric_drift_at_ninety_neg {a : ℝ} (ha : 0 < a) :
    drift (9/10) a a < 0 := by
  rw [symmetric_drift_at_ninety]
  nlinarith

/-- [MS18] 目标90%下零漂移的精确幅度条件：b=9a。
这只是固定加法更新规则下的平衡条件，不是所有Bayesian规则的必要条件。 -/
theorem ninety_zero_iff (a b : ℝ) : drift (9/10) a b = 0 ↔ b=9*a := by
  unfold drift
  constructor <;> intro h <;> linarith

/-- [MS19] 把负漂移带回真实概率空间：若本期实际命中概率为90%，
对称正调整将严格降低下一期宽度的期望。 -/
theorem mean_nextWidth_lt_at_ninety (P : Measure Ω) [IsProbabilityMeasure P]
    {H : Set Ω} (hH : MeasurableSet H) {W a : ℝ} (ha : 0 < a)
    (hq : P.real H = 9/10) :
    Overconfidence.mean P (nextWidth H W a a) < W := by
  have h := mean_nextWidth_sub P hH W a a
  rw [hq] at h
  have hn := symmetric_drift_at_ninety_neg ha
  linarith

/-- [MS20] 同时保留经济可行性和负漂移：W≥a 的可行区间更新仍然
在90%命中率处平均收缩。没有以负区间宽度制造反例。 -/
theorem feasible_symmetric_update_at_ninety
    (P : Measure Ω) [IsProbabilityMeasure P]
    {H : Set Ω} (hH : MeasurableSet H) {W a : ℝ} (ha : 0 < a)
    (hW : a ≤ W) (hq : P.real H = 9/10) :
    (∀ ω, 0 ≤ nextWidth H W a a ω) ∧
      Overconfidence.mean P (nextWidth H W a a) < W := by
  exact ⟨nextWidth_nonneg H ha.le ha.le hW,
    mean_nextWidth_lt_at_ninety P hH ha hq⟩

/-- [MS21] 原文 Eq.(4) 的因变量是宽度差除以上一期横截面平均宽度 s。
本式中的 α、β 和调整幅度均处于这种标准化单位；其他控制项暂固定为零。
标准化未命中扩张为 α、命中收缩为 -(α+β)，漂移为 α+qβ。
原始宽度单位必须乘以固定已知的 s>0，见 MS23–MS24。
此为回归预测更新的代数对应，不证明控制项、估计系数或残差性质。 -/
theorem regression_drift (q α β : ℝ) :
    drift q (-(α+β)) α = α+q*β := by
  unfold drift
  ring

/-- [MS22] 原文 Eq.(4) 所说的标准化幅度对称条件 β=-2α：
命中时 α+β=-α，与未命中时 +α 大小相同、方向相反。
换回原始单位时两者都乘以相同的 s>0，因此对称条件不变。 -/
theorem regression_symmetry_iff (α β : ℝ) :
    -(α+β)=α ↔ β = -2*α := by
  constructor <;> intro h <;> linarith

/-- [MS23] 原始宽度单位的精确对应：s 是固定已知的尺度，经济解释取 s>0。
代入 a=-s(α+β)、b=sα 后，漂移为 s(α+qβ)。
等式是代数恒等式，因此证明本身对所有实数 s 成立。 -/
theorem regression_drift_scaled (q s α β : ℝ) :
    drift q (-(s*(α+β))) (s*α) = s*(α+q*β) := by
  unfold drift
  ring

/-- [MS24] 原始漂移除以非零尺度 s 后恢复式 (4) 的标准化预测漂移。
先应用 MS23，再合法消去 s。实际尺度为正时自然满足 s≠0。 -/
theorem regression_drift_normalized (q s α β : ℝ) (hs : s ≠ 0) :
    drift q (-(s*(α+β))) (s*α) / s = α+q*β := by
  rw [regression_drift_scaled]
  field_simp

end Overprecision.Literature.Learning.MerkleSchreiber2025
