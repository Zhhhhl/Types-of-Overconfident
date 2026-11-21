import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Daniel–Hirshleifer–Subrahmanyam (1998)：离散自归因模型的收益延续

论文：Investor Psychology and Security Market Under- and Overreactions,
Journal of Finance 53(6), 1839–1885, DOI 10.1111/0022-1082.00077。
核对作者站正式版 https://www.kentdaniel.net/papers/published/jf98.pdf
Appendix C，印刷页 1873–1875，式 C3–C17（PDF 第35–37页，1-based）。

覆盖：八个“价值×信号×信号”状态按价值求和后的四状态概率；C6–C8 价格；
收益均值为零；C17 协方差的实际有限概率和及严格正号。
不声称完成整篇的正态条件期望、全部市场均衡或多期结果。
四状态期望在下方明确写成非负且归一化权重的有限和，不把所需协方差作为假设。

经济符号：真实终值为 ±1，等概率；p 是私人信号正确率，q 是公共信号正确率；
pC 是收到确认信号后主观夸大的私人信号正确率。论文称其 precision，
这里是离散信号准确率，不是连续正态方差的倒数。
true/false 表示利好/利空；P0=0；ΔP1=P1，ΔP2=P2−P1。
-/

noncomputable section
namespace Overprecision.Literature.DanielHirshleiferSubrahmanyam1998

/-- [DHS1, C9–C12] 两个信号同向的总概率；每种同向组合占一半。 -/
def confirmMass (p q : ℝ) : ℝ := p*q+(1-p)*(1-q)

/-- [DHS2, C9–C12] 两个信号反向的总概率。 -/
def disconfirmMass (p q : ℝ) : ℝ := p*(1-q)+(1-p)*q

/-- [DHS3] 四种信号组合的真实期望，已把未观察到的真实终值求和。
顺序为 HU、HD、LU、LD，权重为 C9+C10 或 C11+C12。 -/
def pairExpectation (p q : ℝ) (f : Bool → Bool → ℝ) : ℝ :=
  confirmMass p q / 2 * f true true +
  disconfirmMass p q / 2 * f true false +
  disconfirmMass p q / 2 * f false true +
  confirmMass p q / 2 * f false false

/-- [DHS4] 非负性：每个权重是两个非负乘积之和，再除以2。 -/
theorem masses_nonneg {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ confirmMass p q ∧ 0 ≤ disconfirmMass p q := by
  constructor
  · exact add_nonneg (mul_nonneg hp0 hq0)
      (mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hq1))
  · exact add_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hq1))
      (mul_nonneg (sub_nonneg.mpr hp1) hq0)

/-- [DHS5] 归一化：p q + (1−p)(1−q) + p(1−q)+(1−p)q = 1。 -/
theorem masses_sum (p q : ℝ) : confirmMass p q + disconfirmMass p q = 1 := by
  unfold confirmMass disconfirmMass
  ring

/-- [DHS6] 真实有限期望保持常数，验证权重之和确实为1。 -/
theorem expectation_const (p q z : ℝ) : pairExpectation p q (fun _ _ => z) = z := by
  unfold pairExpectation confirmMass disconfirmMass
  ring

/-- [DHS7] 同向概率分母严格为正：q>0,p>0 已使第一项严格为正。 -/
theorem confirmMass_pos {p q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) : 0 < confirmMass p q := by
  exact add_pos_of_pos_of_nonneg (mul_pos hp0 hq0)
    (mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hq1))

/-- [DHS8] 反向概率分母严格为正。 -/
theorem disconfirmMass_pos {p q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q < 1) : 0 < disconfirmMass p q := by
  exact add_pos_of_pos_of_nonneg (mul_pos hp0 (sub_pos.mpr hq1))
    (mul_nonneg (sub_nonneg.mpr hp1) hq0)

/-- [DHS9, C3] 初次私人利好后的上升概率。
真实终值的先验概率为1/2，分母为 P(H)=p/2+(1−p)/2=1/2。 -/
theorem first_bayes_probability (p : ℝ) :
    (p/2) / (p/2+(1-p)/2) = p := by
  have h : p/2+(1-p)/2 = 1/2 := by ring
  rw [h]
  ring

/-- [DHS10, C4/C7] 确认后的价格 = 2×主观终值为+1的概率−1。
pc q / [pc q+(1−pc)(1−q)] 经通分给出 C7。 -/
theorem confirm_price_from_probability (pC q : ℝ) (h : confirmMass pC q ≠ 0) :
    2 * (pC*q / confirmMass pC q) - 1 =
      (pC+q-1) / confirmMass pC q := by
  field_simp
  unfold confirmMass
  ring

/-- [DHS11, C5/C8] 未确认时仍使用真实私人准确率 p；同样换算终值期望。 -/
theorem disconfirm_price_from_probability (p q : ℝ) (h : disconfirmMass p q ≠ 0) :
    2 * (p*(1-q) / disconfirmMass p q) - 1 =
      (p-q) / disconfirmMass p q := by
  field_simp
  unfold disconfirmMass
  ring

/-- [DHS12, C6] 首期价格 P1；先验价格 P0=0。 -/
def firstPrice (p : ℝ) (first : Bool) : ℝ := if first then 2*p-1 else -(2*p-1)

/-- [DHS13, C7/C8] 第二期价格：确认才把 p 换成 pC；利空状态按对称性取负。 -/
def secondPrice (p pC q : ℝ) (first second : Bool) : ℝ :=
  if first then
    if second then (pC+q-1)/confirmMass pC q else (p-q)/disconfirmMass p q
  else
    if second then -((p-q)/disconfirmMass p q) else -((pC+q-1)/confirmMass pC q)

/-- [DHS14] ΔP2=P2−P1，逐状态的真实价格变化。 -/
def secondReturn (p pC q : ℝ) (first second : Bool) : ℝ :=
  secondPrice p pC q first second - firstPrice p first

/-- [DHS15] 协方差按照 E[AB]−E[A]E[B] 定义，两个期望均使用真实权重。 -/
def returnCovariance (p pC q : ℝ) : ℝ :=
  pairExpectation p q (fun a b => firstPrice p a * secondReturn p pC q a b) -
    pairExpectation p q (fun a _ => firstPrice p a) *
      pairExpectation p q (secondReturn p pC q)

/-- [DHS16] 对称正负状态相抵，E[ΔP1]=0。 -/
theorem first_return_mean_zero (p q : ℝ) :
    pairExpectation p q (fun a _ => firstPrice p a) = 0 := by
  simp only [pairExpectation, firstPrice, Bool.false_eq_true, ↓reduceIte]
  ring

/-- [DHS17] 同样 E[ΔP2]=0；均值为零并非新增假设。 -/
theorem second_return_mean_zero (p pC q : ℝ) :
    pairExpectation p q (secondReturn p pC q) = 0 := by
  simp only [pairExpectation, secondReturn, firstPrice, secondPrice,
    Bool.false_eq_true, ↓reduceIte]
  ring

/-- [DHS18, C17] 直接计算协方差：
cov(ΔP1,ΔP2)=2q(2p−1)(pC−p)(1−q)/[pC(2q−1)+(1−q)]。
证明步骤：先消去均值乘积，再展开四状态和、通分、因式分解。
分母 confirmMass pC q 与原文 pC(2q−1)+(1−q) 是同一多项式。 -/
theorem return_covariance_formula (p pC q : ℝ)
    (hc : confirmMass pC q ≠ 0) (hd : disconfirmMass p q ≠ 0) :
    returnCovariance p pC q =
      2*q*(2*p-1)*(pC-p)*(1-q) / confirmMass pC q := by
  unfold returnCovariance
  rw [first_return_mean_zero]
  simp only [zero_mul, sub_zero, pairExpectation, firstPrice, secondPrice,
    secondReturn, Bool.false_eq_true, ↓reduceIte]
  field_simp
  unfold confirmMass disconfirmMass
  ring

/-- [DHS19] 将数学分母明确对应到论文 C17 的写法。 -/
theorem confirmMass_original_denominator (pC q : ℝ) :
    confirmMass pC q = pC*(2*q-1)+(1-q) := by
  unfold confirmMass
  ring

/-- [DHS20, C17严格正号] 私人信息有用 (p>1/2)、确认后过度精确 (pC>p)、
公共信号非退化 (0<q<1)，则两个相邻收益正协方差。
论文常取 q>1/2；这里只用到更弱的 0<q<1。 -/
theorem return_covariance_pos {p pC q : ℝ}
    (hp : 1/2 < p) (hpc : p < pC) (hpc1 : pC ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) : 0 < returnCovariance p pC q := by
  have hp0 : 0 < p := by linarith
  have hp1 : p ≤ 1 := le_trans hpc.le hpc1
  have hc := confirmMass_pos (lt_trans hp0 hpc) hpc1 hq0 hq1.le
  have hd := disconfirmMass_pos hp0 hp1 hq0.le hq1
  rw [return_covariance_formula p pC q (ne_of_gt hc) (ne_of_gt hd)]
  exact div_pos
    (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hq0)
      (by linarith)) (sub_pos.mpr hpc)) (sub_pos.mpr hq1)) hc

/-- [DHS21] 无自归因偏差 pC=p 时，C17 因子 pC−p=0，协方差为零。 -/
theorem return_covariance_calibrated {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    returnCovariance p p q = 0 := by
  rw [return_covariance_formula p p q
    (ne_of_gt (confirmMass_pos hp0 hp1 hq0 hq1.le))
    (ne_of_gt (disconfirmMass_pos hp0 hp1 hq0.le hq1))]
  simp

end Overprecision.Literature.DanielHirshleiferSubrahmanyam1998
