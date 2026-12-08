import Overprecision.Literature.Measurement.SollKlayman2004
import Overconfidence.Counterexamples
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp

/-!
# Haran, Moore & Morewedge (2010): SPIES 与区间校准

原文：《A simple remedy for overprecision in judgment》，Judgment and
Decision Making 5(7), 467–476，DOI 10.1017/S1930297500001637。
https://pmc.ncbi.nlm.nih.gov/articles/PMC5386407/
§2.1–2.2：对互不重叠且穷尽结果的箱报告概率，总和为1；从最高概率箱开始，
向相邻箱扩大，最后按部分箱的比例计算名义90%区间。§§2.2、3.3、4.2 报告样本覆盖率。
本文件形式化箱概率的测度分解及最后一步比例的代数。相邻箱搜索算法与行为实验属于原文范围。

【补充模型】使用本地 SK 的闭区间覆盖率。给定预测信息后固定真实测度 P、结果 X、
旧/新区间端点与名义目标 q。区间包含是下列扩大定理的显式条件。实验中平均宽度上升
本身不足以验证逐个区间的包含。校准误差用 |q−实际覆盖率|；均值误差与区间覆盖分别比较。
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace Overprecision.Literature.HaranMooreMorewedge2010

open Overprecision.Literature.SollKlayman2004 (coverage coverage_mono)

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- [HMM1 原文概率箱的数学表示] 对选中互斥的可测箱，真实或主观测度
下的所选箱总质量，等于逐箱质量求和。两种测度可分别应用此式。 -/
theorem selected_bin_mass (P : Measure Ω) (A : Finset ι) (bin : ι → Set Ω)
    (hd : Set.PairwiseDisjoint (↑A : Set ι) bin)
    (hm : ∀ i ∈ A, MeasurableSet (bin i)) :
    P (⋃ i ∈ A, bin i) = ∑ i ∈ A, P (bin i) :=
  measure_biUnion_finset hd hm

/-- [HMM2 原文总质量约束] 所有箱穷尽结果时，逐箱概率之和为1。 -/
theorem exhaustive_bin_mass (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Finset ι) (bin : ι → Set Ω) (hd : Set.PairwiseDisjoint (↑A : Set ι) bin)
    (hm : ∀ i ∈ A, MeasurableSet (bin i)) (hu : (⋃ i ∈ A, bin i) = univ) :
    (∑ i ∈ A, P (bin i)) = 1 := by
  rw [← selected_bin_mass P A bin hd hm, hu, measure_univ]

/-- [HMM3 原文 §2.2 部分箱步骤] s为已选箱的主观质量，p>0为相邻箱的质量。
在线性插补下，当目标q位于[s,s+p]，比例t=(q−s)/p可行且恰达到q。
这里的线性质量插补是显式规则，真实概率由实际分布决定。 -/
theorem fractional_bin_target {s p q : ℝ} (hp : 0 < p)
    (hsq : s ≤ q) (hqp : q ≤ s + p) :
    let t := (q - s) / p
    0 ≤ t ∧ t ≤ 1 ∧ s + t * p = q := by
  dsimp
  refine ⟨div_nonneg (sub_nonneg.mpr hsq) hp.le, (div_le_one hp).mpr (by linarith), ?_⟩
  rw [div_mul_cancel₀ _ hp.ne']
  ring

/-- [HMM4 补充测量] 复用 SK 的真实概率覆盖率，并转成普通实数。 -/
def coverageReal (P : Measure Ω) (X : Ω → ℝ) (l u : ℝ) : ℝ :=
  (coverage P X l u).toReal

/-- [HMM5 补充推导] 在同一个真实分布下，逐个报告区间的包含保证覆盖率不降。 -/
theorem coverageReal_mono (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ)
    {l₀ u₀ l₁ u₁ : ℝ} (hl : l₁ ≤ l₀) (hu : u₀ ≤ u₁) :
    coverageReal P X l₀ u₀ ≤ coverageReal P X l₁ u₁ := by
  unfold coverageReal
  apply ENNReal.toReal_mono
  · exact measure_ne_top P _
  · exact coverage_mono P X hl hu

/-- [HMM6 补充推导] 扩大区间带来的实际覆盖率变化，恰是新覆盖区域的概率。
数学步骤：新事件包含旧事件；拆成旧事件与互斥的新增区域；使用有限测度可加性。
差集写法精确保留有原子的端点，不需要连续性或正态假设。 -/
theorem coverageReal_gain (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {l₀ u₀ l₁ u₁ : ℝ}
    (hl : l₁ ≤ l₀) (hu : u₀ ≤ u₁) :
    coverageReal P X l₁ u₁ - coverageReal P X l₀ u₀ =
      P.real ({ω | l₁ ≤ X ω ∧ X ω ≤ u₁} \ {ω | l₀ ≤ X ω ∧ X ω ≤ u₀}) := by
  let A : Set Ω := {ω | l₀ ≤ X ω ∧ X ω ≤ u₀}
  let B : Set Ω := {ω | l₁ ≤ X ω ∧ X ω ≤ u₁}
  have hA : MeasurableSet A :=
    (measurableSet_le measurable_const hX).inter (measurableSet_le hX measurable_const)
  have hAB : A ⊆ B := fun _ hω => ⟨hl.trans hω.1, hω.2.trans hu⟩
  have hmass := measureReal_inter_add_sdiff (μ := P) (s := B) hA
  rw [inter_eq_right.mpr hAB] at hmass
  change P.real B - P.real A = P.real (B \ A)
  linarith

/-- [HMM7 补充推导] 扩大区间严格提高覆盖率，当且仅当新纳入区域有正概率。 -/
theorem coverageReal_strict_iff (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {l₀ u₀ l₁ u₁ : ℝ}
    (hl : l₁ ≤ l₀) (hu : u₀ ≤ u₁) :
    coverageReal P X l₀ u₀ < coverageReal P X l₁ u₁ ↔
      0 < P.real ({ω | l₁ ≤ X ω ∧ X ω ≤ u₁} \ {ω | l₀ ≤ X ω ∧ X ω ≤ u₀}) := by
  rw [← coverageReal_gain P hX hl hu, sub_pos]

/-- [HMM8 补充推导] 旧覆盖率c₀不超过名义目标q。
绝对校准误差严格下降 ⇔ c₀<c₁<2q−c₀；中点边界精确刻画扩大过量。
证明把 |q−c₁|<q−c₀ 换成两条线性不等式。 -/
theorem abs_gap_improves_iff {q c₀ c₁ : ℝ} (h₀ : c₀ ≤ q) :
    |q - c₁| < |q - c₀| ↔ c₀ < c₁ ∧ c₁ < 2 * q - c₀ := by
  rw [abs_of_nonneg (sub_nonneg.mpr h₀), abs_lt]
  constructor
  · rintro ⟨hl, hu⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl, hu⟩
    exact ⟨by linarith, by linarith⟩

/-- [HMM9 补充推导] 超过2q−c₀时，宽区间的绝对校准误差比旧区间更大。 -/
theorem abs_gap_worsens_of_overshoot {q c₀ c₁ : ℝ} (h₀ : c₀ ≤ q)
    (h₁ : 2 * q - c₀ < c₁) : |q - c₀| < |q - c₁| := by
  rw [abs_of_nonneg (sub_nonneg.mpr h₀), abs_of_neg (by linarith : q - c₁ < 0)]
  linarith

/-- [HMM10 补充推导] 用已有两点分布准确计算任意闭区间的覆盖率。 -/
theorem twoPoint_coverage (X : ℝ → ℝ) (l u : ℝ) :
    coverageReal Overconfidence.Counterexamples.P X l u =
      (1 / 4 : ℝ) * (if l ≤ X 0 ∧ X 0 ≤ u then 1 else 0) +
      (3 / 4 : ℝ) * (if l ≤ X 1 ∧ X 1 ≤ u then 1 else 0) := by
  by_cases h₀ : l ≤ X 0 ∧ X 0 ≤ u <;> by_cases h₁ : l ≤ X 1 ∧ X 1 ≤ u <;>
    simp [coverageReal, coverage, Overconfidence.Counterexamples.P, Measure.add_apply,
      Measure.smul_apply, Measure.dirac_apply, Set.indicator, h₀, h₁]
  all_goals norm_num
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

/-- [HMM11 补充反例] 真实结果以1/4概率取0，以3/4概率取4，真实均值为3。
将同宽区间[3.5,4.5]的中心4下调到真实均值3，点中心的高估消失，覆盖却从75%降至0。
符号：X是同一真实结果，q=.9是同一名义目标，两个绝对误差以实际覆盖计算。 -/
theorem recentering_fixes_point_mean_but_worsens_coverage :
    let P := Overconfidence.Counterexamples.P
    let X : ℝ → ℝ := fun x => 4 * x
    let q : ℝ := 9 / 10
    Overconfidence.mean P X = 3 ∧
    coverageReal P X (7/2) (9/2) = 3/4 ∧
    coverageReal P X (5/2) (7/2) = 0 ∧
    |q - coverageReal P X (7/2) (9/2)| <
      |q - coverageReal P X (5/2) (7/2)| := by
  dsimp
  have hm : Overconfidence.mean Overconfidence.Counterexamples.P (fun x : ℝ => 4*x) = 3 := by
    rw [Overconfidence.mean, Overconfidence.Counterexamples.integral_P]
    norm_num
  rw [hm]
  simp only [twoPoint_coverage]
  norm_num

/-- [HMM12 补充反例] 名义目标80%时，把原区间[3.5,4.5]包含地扩大到[0,4.5]，
实际覆盖由75%增至100%，绝对校准误差由5个百分点增至20个百分点。 -/
theorem widening_can_overshoot_target :
    let P := Overconfidence.Counterexamples.P
    let X : ℝ → ℝ := fun x => 4 * x
    let q : ℝ := 4 / 5
    coverageReal P X (7/2) (9/2) = 3/4 ∧
    coverageReal P X 0 (9/2) = 1 ∧
    |q - coverageReal P X (7/2) (9/2)| < |q - coverageReal P X 0 (9/2)| := by
  dsimp
  simp only [twoPoint_coverage]
  norm_num

end Overprecision.Literature.HaranMooreMorewedge2010
