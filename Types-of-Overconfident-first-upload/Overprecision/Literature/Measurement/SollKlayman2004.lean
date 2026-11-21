import Overconfidence.Precision
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp

/-!
# Soll & Klayman (2004): Overconfidence in Interval Estimates

发表信息：JEP: Learning, Memory, and Cognition 30(2), 299–314,
DOI 10.1037/0278-7393.30.2.299。
已实际核读的数学版本：作者 Jack Soll 上传的 January 2003 预印本，
Appendix pp.27–28, Gamma Model, (A1)–(A5)：
https://www.researchgate.net/publication/8685888_Overconfidence_in_Interval_Estimates
版本说明：下面的 A 编号来自该作者预印本，不能当作已核对的最终刊版页码。

主模型：W = W* (z + V)，W*为理想区间宽度，z为平均宽度比，V为均值零的宽度噪声，
H为命中指标。形式化显式假设 W* 与联合变量(V,H)独立，而不是由“不直接依赖”
推断概率独立。Cov(W,H)=E[W*] Cov(V,H) 是附录的核心识别关系。
实证频率、模型估计、Gamma拟合以及独立性在数据中是否成立，不属于证明范围。
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open Overconfidence (mean contraction)
open scoped ENNReal

namespace Overprecision.Literature.SollKlayman2004

variable {Ω : Type*} [MeasurableSpace Ω]

/-- [SK1 原文 A1] W=W*(z+V)。z 是平均宽度比；0<z<1 表示平均宽度偏窄。 -/
def reportedWidth (W V : Ω → ℝ) (z : ℝ) : Ω → ℝ :=
  fun ω => W ω * (z + V ω)

omit [MeasurableSpace Ω] in
/-- [SK2 原文 A1 的代数步骤] 展开实际宽度为固定比例部分与噪声部分。 -/
theorem reportedWidth_decomposition (W V : Ω → ℝ) (z : ℝ) :
    reportedWidth W V z = (fun ω => z * W ω) + (fun ω => W ω * V ω) := by
  funext ω
  simp only [reportedWidth, Pi.add_apply]
  ring

/-- [SK3 辅助] W* 与 (V,H) 独立，故与其第一坐标 V 独立。
这一步应用可测函数保持独立性，不将期望可分解当作假设。 -/
theorem indep_width_noise (P : Measure Ω) {W V H : Ω → ℝ}
    (h : IndepFun W (fun ω => (V ω, H ω)) P) : IndepFun W V P := by
  simpa only [Function.comp_def, id_eq] using h.comp measurable_id measurable_fst

/-- [SK4 辅助] 同理得到 W* 与 H 独立。 -/
theorem indep_width_hit (P : Measure Ω) {W V H : Ω → ℝ}
    (h : IndepFun W (fun ω => (V ω, H ω)) P) : IndepFun W H P := by
  simpa only [Function.comp_def, id_eq] using h.comp measurable_id measurable_snd

/-- [SK5 辅助] 联合独立性还保证 W* 与乘积 VH 独立；仅两两独立不足以代替。 -/
theorem indep_width_noise_hit (P : Measure Ω) {W V H : Ω → ℝ}
    (h : IndepFun W (fun ω => (V ω, H ω)) P) :
    IndepFun W (fun ω => V ω * H ω) P := by
  simpa only [Function.comp_def, id_eq, Pi.mul_apply] using
    h.comp measurable_id (measurable_fst.mul measurable_snd)

/-- [SK6 原文 A1→A5 中的均值步骤]
E[W*(z+V)] = z E[W*] + E[W*V] = (z+E[V])E[W*]。
先积分线性展开，再使用独立性分离 E[W*V]。
平方可积条件确保实际宽度及所需乘积积分具有通常概率含义。 -/
theorem reportedWidth_mean (P : Measure Ω) [IsProbabilityMeasure P]
    {W V H : Ω → ℝ} (hW : MemLp W 2 P) (hV : MemLp V 2 P)
    (h : IndepFun W (fun ω => (V ω, H ω)) P) (z : ℝ) :
    mean P (reportedWidth W V z) = (z + mean P V) * mean P W := by
  rw [reportedWidth_decomposition]
  unfold mean
  simp only [Pi.add_apply]
  rw [integral_add (f := fun ω => z * W ω) (g := fun ω => W ω * V ω)
    ((hW.integrable (by norm_num)).const_mul z) (hW.integrable_mul hV)]
  rw [integral_const_mul]
  rw [(indep_width_noise P h).integral_fun_mul_eq_mul_integral
    hW.aestronglyMeasurable hV.aestronglyMeasurable]
  ring

/-- [SK7 原文 A4，推广为任意均值噪声]
Cov(W*(z+V),H)=E[W*] Cov(V,H)。
步骤：协方差写成 E[WH]−E[W]E[H]；展开乘积；以联合独立性分离积分；
消去 z E[W*]E[H]。原文取 E[V]=0，本等式本身不需要该限制。
乘积 W*V 的平方可积性在这里显式列出，不隐含假定高阶矩存在。 -/
theorem covariance_identification (P : Measure Ω) [IsProbabilityMeasure P]
    {W V H : Ω → ℝ} (hW : MemLp W 2 P) (hV : MemLp V 2 P)
    (hH : MemLp H 2 P) (hWV : MemLp (fun ω => W ω * V ω) 2 P)
    (h : IndepFun W (fun ω => (V ω, H ω)) P) (z : ℝ) :
    covariance (reportedWidth W V z) H P = mean P W * covariance V H P := by
  have hreported : MemLp (reportedWidth W V z) 2 P := by
    rw [reportedWidth_decomposition]
    exact (hW.const_mul z).add hWV
  rw [covariance_eq_sub hreported hH, covariance_eq_sub hV hH]
  have hmean := reportedWidth_mean P hW hV h z
  unfold mean at hmean ⊢
  rw [hmean]
  have hprod : (reportedWidth W V z) * H =
      (fun ω => z * (W ω * H ω)) + (fun ω => W ω * (V ω * H ω)) := by
    funext ω
    simp only [reportedWidth, Pi.mul_apply, Pi.add_apply]
    ring
  rw [hprod]
  have htriple : Integrable (fun ω => W ω * (V ω * H ω)) P := by
    have ht : Integrable (fun ω => (W ω * V ω) * H ω) P := hWV.integrable_mul hH
    simpa only [mul_assoc] using ht
  simp only [Pi.add_apply]
  rw [integral_add (f := fun ω => z * (W ω * H ω))
    (g := fun ω => W ω * (V ω * H ω))
    ((hW.integrable_mul hH).const_mul z) htriple, integral_const_mul]
  rw [(indep_width_hit P h).integral_fun_mul_eq_mul_integral
    hW.aestronglyMeasurable hH.aestronglyMeasurable]
  rw [(indep_width_noise_hit P h).integral_fun_mul_eq_mul_integral
    hW.aestronglyMeasurable (hV.aestronglyMeasurable.mul hH.aestronglyMeasurable)]
  change z * ((∫ ω, W ω ∂P) * ∫ ω, H ω ∂P) +
    (∫ ω, W ω ∂P) * (∫ ω, V ω * H ω ∂P) -
    ((z + ∫ ω, V ω ∂P) * ∫ ω, W ω ∂P) * (∫ ω, H ω ∂P) =
    (∫ ω, W ω ∂P) * ((∫ ω, V ω * H ω ∂P) -
      (∫ ω, V ω ∂P) * ∫ ω, H ω ∂P)
  ring

/-- [SK8 原文 A5] 当噪声均值为零、平均理想宽度与 z 非零时，
将 A4 除以 E[W]=z E[W*]，消去同一非零 E[W*]，得到可观测比值。
通常经济解释进一步要求 z>0 与理想宽度正；等式只需非零。
注意原文写 Cov(H,V)，由协方差对称性与这里的 Cov(V,H) 相同。 -/
theorem normalized_covariance_identification (P : Measure Ω) [IsProbabilityMeasure P]
    {W V H : Ω → ℝ} (hW : MemLp W 2 P) (hV : MemLp V 2 P)
    (hH : MemLp H 2 P) (hWV : MemLp (fun ω => W ω * V ω) 2 P)
    (h : IndepFun W (fun ω => (V ω, H ω)) P) (z : ℝ)
    (hvzero : mean P V = 0) (hz : z ≠ 0) (hmean : mean P W ≠ 0) :
    covariance (reportedWidth W V z) H P / mean P (reportedWidth W V z) =
      covariance H V P / z := by
  rw [covariance_identification P hW hV hH hWV h z,
    reportedWidth_mean P hW hV h z, hvzero, add_zero,
    covariance_comm H V]
  field_simp

/-- [SK9 测量定义的数学重构] 命中事件及其真实覆盖率；取闭区间以保留原子端点。 -/
def coverage (P : Measure Ω) (X : Ω → ℝ) (L U : ℝ) : ℝ≥0∞ :=
  P {ω | L ≤ X ω ∧ X ω ≤ U}

/-- [SK10 新增测量推论] 区间包含导致覆盖率单调；不需要正态分布。 -/
theorem coverage_mono (P : Measure Ω) (X : Ω → ℝ) {L₁ U₁ L₂ U₂ : ℝ}
    (hL : L₂ ≤ L₁) (hU : U₁ ≤ U₂) :
    coverage P X L₁ U₁ ≤ coverage P X L₂ U₂ := by
  apply measure_mono
  intro ω hω
  exact ⟨hL.trans hω.1, hω.2.trans hU⟩

/-- [SK11 与本地收缩的桥梁] 把主观分布和区间同时以同一均值正比例缩放，
覆盖事件不变。此处证明实际事件等价，不把校准成功放入假设。 -/
theorem coverage_contraction (P : Measure Ω) (X : Ω → ℝ)
    (L U : ℝ) {c : ℝ} (hc : 0 < c) :
    coverage P (contraction P X c)
      (mean P X + c * (L-mean P X)) (mean P X + c * (U-mean P X)) =
      coverage P X L U := by
  unfold coverage
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, contraction]
  constructor
  · rintro ⟨hL, hU⟩
    constructor <;> nlinarith
  · rintro ⟨hL, hU⟩
    constructor <;> nlinarith

/-- [SK12 新增测量推论] 如果中心 m 在区间内，0≤c≤1 缩窄报告区间后，
对同一个真实 X 的覆盖率不增加。与 SK11 区分：这里真实分布保持不变。 -/
theorem coverage_narrowed_le (P : Measure Ω) (X : Ω → ℝ)
    {L U m c : ℝ} (hLm : L ≤ m) (hmU : m ≤ U)
    (_hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    coverage P X (m+c*(L-m)) (m+c*(U-m)) ≤ coverage P X L U := by
  apply coverage_mono
  · have h := mul_le_mul_of_nonneg_right hc1 (sub_nonneg.mpr hLm)
    nlinarith
  · have h := mul_le_mul_of_nonneg_right hc1 (sub_nonneg.mpr hmU)
    nlinarith

/-- [SK13 原文命中变量的具体实现] H=1 当且仅当真实结果落入报告的闭区间。
此定义把前面协方差中的一般实值 H 连接到可实际使用的命中指标。 -/
def hitIndicator (X : Ω → ℝ) (L U : ℝ) : Ω → ℝ :=
  {ω | L ≤ X ω ∧ X ω ≤ U}.indicator (fun _ => 1)

/-- [SK14 测量恒等式] 对可测 X，命中指标的期望恰好等于真实覆盖概率。
证明步骤：由 X 可测得到区间事件可测，再用指标函数的积分公式。
有限测度条件确保 `.toReal` 的通常实数概率解释。 -/
theorem mean_hitIndicator_eq_coverage (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (L U : ℝ) :
    mean P (hitIndicator X L U) = (coverage P X L U).toReal := by
  exact integral_indicator_one
    ((measurableSet_le measurable_const hX).inter (measurableSet_le hX measurable_const))

end Overprecision.Literature.SollKlayman2004
