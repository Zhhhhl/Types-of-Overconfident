import Overprecision.NoisyBenchmark.Probability

/-!
# 包含对手的参照基准的联合概率模型

取原有的五维乘积高斯模型。前四个坐标仍是共同任务 S、本人表现 Lᵢ、对手表现 Lⱼ
和自身信号噪声 E。第五个坐标 U 是基准中与对手无关的部分，独立于前四项。
参与者继续观察 Y=S+Lᵢ+E，现以 Q=S+wLⱼ+U 为参照。w 是对手在均分中的份额，
其余样本参与者由 U 聚合。w=0 对应剔除对手。在同一个真实概率空间比较
线性报告 k(Y−m)−b(Q−m) 和真实分差 Lᵢ−Lⱼ。
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ProbabilityTheory

namespace Overprecision.PeerBenchmark

open NoisyBenchmark (State modelLaw task signal trueGap linearObs linearObs_covariance_eq
  centeredSecondMoment centeredLinearObs_condExp_task)
open Overprecision.Literature.MooreHealy2008 (taskSigma)

/-- 参照得分 Q = S + wLⱼ + U。w 量化对手给参照均分带来的直接信息。 -/
def benchmark (w : ℝ) (ω : State) : ℝ :=
  NoisyBenchmark.benchmark ω + w * ω 2

@[simp] theorem benchmark_zero (ω : State) : benchmark 0 ω = NoisyBenchmark.benchmark ω := by
  simp [benchmark]

/-- 参照分数在五个原始分量上的线性系数。 -/
theorem benchmark_eq_linearObs (w : ℝ) :
    benchmark w = linearObs ![1, 0, w, 0, 1] := by
  funext ω
  change ω 0 + ω 4 + w * ω 2 = ∑ j : Fin 5, (![1, 0, w, 0, 1] : Fin 5 → ℝ) j * ω j
  simp [Fin.sum_univ_succ]
  ring

/-- 自身信号在五个原始分量上的线性系数。 -/
theorem signal_eq_linearObs : signal = linearObs ![1, 1, 0, 1, 0] := by
  funext ω
  change ω 0 + ω 1 + ω 3 = ∑ j : Fin 5, (![1, 1, 0, 1, 0] : Fin 5 → ℝ) j * ω j
  simp [Fin.sum_univ_succ, add_assoc]

private theorem trueGap_eq_linearObs : trueGap = linearObs ![0, 1, -1, 0, 0] := by
  funext ω
  change ω 1 - ω 2 = ∑ j : Fin 5, (![0, 1, -1, 0, 0] : Fin 5 → ℝ) j * ω j
  simp [Fin.sum_univ_succ, sub_eq_add_neg]

/-- [PB1] Q 与真实分差 T 的协方差只有对手表现这一项。
T 里的 Lⱼ 系数为 −1，因此交叉项为 −w·l。 -/
theorem benchmark_trueGap_covariance (m : ℝ) (s l e u : ℝ≥0) (w : ℝ) :
    cov[benchmark w, trueGap; modelLaw m s l e u] = -w * (l : ℝ) := by
  rw [benchmark_eq_linearObs, trueGap_eq_linearObs, linearObs_covariance_eq]
  simp

/-- [PB2] 自身信号 Y 与基准 Q 仍只通过共同任务状态 S 相关。
对手入样新增的信息指向目标分差，而不改变 Y 与 Q 的协方差。 -/
theorem signal_benchmark_covariance (m : ℝ) (s l e u : ℝ≥0) (w : ℝ) :
    cov[signal, benchmark w; modelLaw m s l e u] = (s : ℝ) := by
  rw [signal_eq_linearObs, benchmark_eq_linearObs, linearObs_covariance_eq]
  simp

/-- 基准的总噪声是扣除共同任务以后的 wLⱼ+U，方差为 w²l+u。 -/
theorem benchmark_noise_variance (m : ℝ) (s l e u : ℝ≥0) (w : ℝ) :
    Var[fun ω => benchmark w ω - task ω; modelLaw m s l e u] = (u : ℝ) + w^2 * l := by
  have hMeas : Measurable (fun ω => benchmark w ω - task ω) := by
    change Measurable (fun ω : State => ω 0 + ω 4 + w * ω 2 - ω 0)
    fun_prop
  have hNoise : (fun ω => benchmark w ω - task ω) = linearObs ![0, 0, w, 0, 1] := by
    funext ω
    change ω 0 + ω 4 + w * ω 2 - ω 0 =
      ∑ j : Fin 5, (![0, 0, w, 0, 1] : Fin 5 → ℝ) j * ω j
    simp [Fin.sum_univ_succ]
    ring
  -- 两个原始分量独立；用自协方差直接读出两项方差。
  rw [← covariance_self hMeas.aemeasurable, hNoise, linearObs_covariance_eq]
  simp [pow_two, add_comm]

/-- 预测误差以「报告减真实分差」定义。正号表示相对表现被高估。 -/
def placementError (m w k b : ℝ) (ω : State) : ℝ :=
  k * (signal ω - m) - b * (benchmark w ω - m) - trueGap ω

/-- MSE 是同一真实生成过程下的平方误差积分。 -/
def placementRisk (m : ℝ) (s l e u : ℝ≥0) (w k b : ℝ) : ℝ :=
  ∫ ω, (placementError m w k b ω)^2 ∂modelLaw m s l e u

/-- 预测残差在五个高斯原始分量上的线性系数。 -/
def errorWeights (w k b : ℝ) : Fin 5 → ℝ :=
  ![k - b, k - 1, 1 - w * b, k, -b]

/-- [PB3] 逐项展开。真实分差中对手前有负号，报告减去分差时它贡献 +Lⱼ；
扣除基准同时贡献 −wbLⱼ，故对手表现的误差权重为 1−wb。 -/
theorem error_eq_centered (m w k b : ℝ) :
    placementError m w k b = fun ω =>
      linearObs (errorWeights w k b) ω - (k - b) * m := by
  funext ω
  change k * (ω 0 + ω 1 + ω 3 - m) - b * (ω 0 + ω 4 + w * ω 2 - m) -
    (ω 1 - ω 2) = (∑ j, errorWeights w k b j * ω j) - (k - b) * m
  simp [errorWeights, Fin.sum_univ_succ]
  ring

/-- [PB4] 先用独立性求五个方差平方项，再展开 (1−wb)²。
u+w²l 是基准噪声的总方差，−2wlb 是对手入样新增的协方差贡献。 -/
theorem placementRisk_eq (m : ℝ) (s l e u : ℝ≥0) (w k b : ℝ) :
    placementRisk m s l e u w k b =
      2 * (l : ℝ) - 2 * l * k + ((l : ℝ) + e) * k^2 + (s : ℝ) * (k - b)^2 +
        ((u : ℝ) + w^2 * l) * b^2 - 2 * w * l * b := by
  unfold placementRisk
  rw [error_eq_centered]
  calc
    _ = (k - b)^2 * (s : ℝ) + (k - 1)^2 * l + (1 - w * b)^2 * l +
          k^2 * e + b^2 * u := by
      simpa [errorWeights] using centeredSecondMoment m s l e u (errorWeights w k b)
    _ = _ := by ring

/-- 将 w 设为零恰得到原来的独立基准风险。 -/
theorem placementRisk_zero_weight (m : ℝ) (s l e u : ℝ≥0) (k b : ℝ) :
    placementRisk m s l e u 0 k b = NoisyBenchmark.placementRisk m s l e u k b := by
  simp only [placementRisk, placementError, benchmark_zero, NoisyBenchmark.placementRisk,
    NoisyBenchmark.placementError]

/-- [PB5] 给定任务后，独立于 S 的四项条件平均为零。
对手入样不直接改变给定权重的任务载荷 k−b，但会通过最优权重改变其符号。
条件期望公式按几乎处处解释。 -/
theorem placementError_condExp_task (m : ℝ) (s l e u : ℝ≥0) (w k b : ℝ) :
    (modelLaw m s l e u)[placementError m w k b | taskSigma task] =ᵐ[
      modelLaw m s l e u] fun ω => (k - b) * (task ω - m) := by
  rw [error_eq_centered]
  simpa [errorWeights] using centeredLinearObs_condExp_task m s l e u (errorWeights w k b)

/-- 先按任务平均，再将各任务的有符号偏差平方并跨任务积分。 -/
def taskBias (m : ℝ) (s l e u : ℝ≥0) (w k b : ℝ) : ℝ :=
  ∫ ω, (((modelLaw m s l e u)[placementError m w k b | taskSigma task]) ω)^2
    ∂modelLaw m s l e u

/-- [PB6] 任务条件平方偏差仍是任务方差乘任务载荷平方。
原模型中选择权重 (k−b,0) 得到同一个条件平均误差，可直接复用其平方积分。 -/
theorem taskBias_eq (m : ℝ) (s l e u : ℝ≥0) (w k b : ℝ) :
    taskBias m s l e u w k b = (s : ℝ) * (k - b)^2 := by
  calc
    _ = NoisyBenchmark.taskBias m s l e u (k - b) 0 := by
      unfold taskBias NoisyBenchmark.taskBias
      apply integral_congr_ae
      filter_upwards [placementError_condExp_task m s l e u w k b,
        NoisyBenchmark.placementError_condExp_task m s l e u (k - b) 0] with ω h₁ h₂
      rw [h₁, h₂, sub_zero]
    _ = _ := by simpa using (NoisyBenchmark.taskBias_eq m s l e u (k - b) 0)

end Overprecision.PeerBenchmark
