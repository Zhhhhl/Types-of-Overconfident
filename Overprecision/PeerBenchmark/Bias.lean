import Overprecision.NoisyBenchmark.Disclosure

/-!
# 参照均分包含对手时的任务条件偏差

`s,l,e` 分别是共同任务、个体表现、自身信号噪声的方差。
参照信号为 Q=S+wLⱼ+U。`w` 是对手的权重，`n` 是 Q 中任务以外成分的总方差，
因此对手造成 Cov(T,Q)=-w·l。给定任务 S 以后，报告误差的条件均值为
(k-b)(S-m)，其概率形式由同一项目的高斯模型给出。本文件计算最优报告所对应的
k-b，并用相同人数的两种样本比较容易和困难任务上的误差方向。
-/

noncomputable section

namespace Overprecision.PeerBenchmark.Bias

open Overprecision.NoisyBenchmark.Disclosure

/-- 将 Q 对自身信号 Y 做线性投影后，Q 的残差与分差 T 的协方差为
−(s·l/D+w·l)。这里存其相反数，以便用正权重扣除 Q。 -/
def benchmarkGain (s l e w : ℝ) : ℝ := residualGain s l e + w*l

/-- 按所相信的基准总噪声方差 n 优化后，报告对基准的扣除权重。 -/
def benchmarkLoading (s l e n w : ℝ) : ℝ :=
  benchmarkGain s l e w / (residualTaskVariance s l e + n)

/-- 用正分母乘回去，消去基准权重在一阶条件中的除法。 -/
theorem benchmarkLoading_mul {s l e n w : ℝ}
    (hN : residualTaskVariance s l e + n ≠ 0) :
    (residualTaskVariance s l e + n) * benchmarkLoading s l e n w =
      benchmarkGain s l e w := by
  unfold benchmarkLoading
  field_simp [hN]

/-- 参照样本剔除对手，即 w=0 时，回到上一轮独立基准的最优权重。 -/
theorem benchmarkLoading_zero (s l e n : ℝ) :
    benchmarkLoading s l e n 0 = reportLoading s l e n := by
  simp [benchmarkLoading, benchmarkGain, reportLoading]

/-- 报告 (k(Y-m)-b(Q-m)) 中，共同任务成分在净误差中的系数是 (k-b)。 -/
def taskLoading (s l e n w : ℝ) : ℝ :=
  ownSlope s l e (benchmarkLoading s l e n w) - benchmarkLoading s l e n w

/-- 给定任务状态 x 时的平均报告误差。正值是相对高报，负值是相对低报。 -/
def conditionalMeanError (s l e n w m x : ℝ) : ℝ :=
  taskLoading s l e n w * (x - m)

/-- 最优任务载荷的分子是 l·[n−w(l+e)]。若分母为正，只有这个括号能改变符号。 -/
theorem taskLoading_eq {s l e n w : ℝ} (hD : ownVariance s l e ≠ 0)
    (hN : residualTaskVariance s l e + n ≠ 0) :
    taskLoading s l e n w =
      l * (n - w * (l + e)) / (ownVariance s l e * (residualTaskVariance s l e + n)) := by
  -- 先将 k−b 改写成 [l−(l+e)b]/D，使任务方差 s 在系数中相消。
  calc
    taskLoading s l e n w =
        (l - (l + e) * benchmarkLoading s l e n w) / ownVariance s l e := by
      unfold taskLoading ownSlope
      field_simp [hD]
      unfold ownVariance
      ring
    -- 再通分。分子里的 l·σ 与 (l+e)·s·l/D 大小相等、符号相反。
    _ = _ := by
      unfold benchmarkLoading benchmarkGain residualGain
      field_simp [hD, hN]
      unfold residualTaskVariance
      field_simp [hD]
      ring

/-- 正分母和正的 l 保持严格正号。 -/
theorem taskLoading_pos_iff {s l e n w : ℝ} (hD : 0 < ownVariance s l e)
    (hN : 0 < residualTaskVariance s l e + n) (hl : 0 < l) :
    0 < taskLoading s l e n w ↔ w * (l + e) < n := by
  rw [taskLoading_eq hD.ne' hN.ne', lt_div_iff₀ (mul_pos hD hN), zero_mul,
    mul_pos_iff_of_pos_left hl, sub_pos]

/-- 正分母和正的 l 保持严格负号。 -/
theorem taskLoading_neg_iff {s l e n w : ℝ} (hD : 0 < ownVariance s l e)
    (hN : 0 < residualTaskVariance s l e + n) (hl : 0 < l) :
    taskLoading s l e n w < 0 ↔ n < w * (l + e) := by
  rw [taskLoading_eq hD.ne' hN.ne', div_lt_iff₀ (mul_pos hD hN), zero_mul]
  constructor
  · intro hm
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg hl.le (sub_nonneg.mpr hn))) hm
  · intro hn
    exact mul_neg_of_pos_of_neg hl (sub_neg.mpr hn)

/-- 临界方差使任务载荷恰为零，故所有任务状态的平均误差都为零。 -/
theorem taskLoading_zero_iff {s l e n w : ℝ} (hD : 0 < ownVariance s l e)
    (hN : 0 < residualTaskVariance s l e + n) (hl : 0 < l) :
    taskLoading s l e n w = 0 ↔ n = w * (l + e) := by
  rw [taskLoading_eq hD.ne' hN.ne', div_eq_iff (mul_pos hD hN).ne', zero_mul,
    mul_eq_zero, or_iff_right hl.ne', sub_eq_zero]

/-- N 名独立、同方差同伴的等权均分，其个体波动方差为 l/N。
`r` 是两种均分都承担的额外独立报告噪声方差。 -/
def peerMeanVariance (l : ℝ) (N : ℕ) (r : ℝ) : ℝ := l / (N : ℝ) + r

/-- 同样人数、同样额外噪声时，剔除对手使用 w=0，包含对手使用 w=1/N。
前者的任务载荷严格为正；后者的符号由 r 与 e/N 的比较决定。 -/
theorem peerMean_signs {s l e r : ℝ} {N : ℕ}
    (hs : 0 < s) (hl : 0 < l) (he : 0 ≤ e) (hN : 0 < N) (hr : 0 ≤ r) :
    0 < taskLoading s l e (peerMeanVariance l N r) 0 ∧
      (taskLoading s l e (peerMeanVariance l N r) (1 / (N : ℝ)) < 0 ↔
        r < e / (N : ℝ)) ∧
      (taskLoading s l e (peerMeanVariance l N r) (1 / (N : ℝ)) = 0 ↔
        r = e / (N : ℝ)) ∧
      (0 < taskLoading s l e (peerMeanVariance l N r) (1 / (N : ℝ)) ↔
        e / (N : ℝ) < r) := by
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hD : 0 < ownVariance s l e := by unfold ownVariance; positivity
  have hσ : 0 < residualTaskVariance s l e := by unfold residualTaskVariance; positivity
  have hn : 0 < peerMeanVariance l N r := by unfold peerMeanVariance; positivity
  have hTotal : 0 < residualTaskVariance s l e + peerMeanVariance l N r := by positivity
  -- 对手进入均分后，w(l+e)=l/N+e/N。两边同时消去相同的个体方差 l/N。
  have hWeight : (1 / (N : ℝ)) * (l + e) = l / (N : ℝ) + e / (N : ℝ) := by
    simp only [div_eq_mul_inv, one_mul]
    ring
  refine ⟨(taskLoading_pos_iff hD hTotal hl).2 (by simpa only [zero_mul] using hn), ?_, ?_, ?_⟩
  · rw [taskLoading_neg_iff hD hTotal hl, hWeight, peerMeanVariance, add_lt_add_iff_left]
  · rw [taskLoading_zero_iff hD hTotal hl, hWeight, peerMeanVariance, add_left_cancel_iff]
  · rw [taskLoading_pos_iff hD hTotal hl, hWeight, peerMeanVariance, add_lt_add_iff_left]

/-- 容易任务的偏差由正转负、困难任务的偏差由负转正，当且仅当 r<e/N。
任务难度用共同表现项 x 相对于总体均值 m 的大小衡量，x 越高表示任务越容易。 -/
theorem peerMean_easy_difficult_reversal {s l e r m easy difficult : ℝ} {N : ℕ}
    (hs : 0 < s) (hl : 0 < l) (he : 0 ≤ e) (hN : 0 < N) (hr : 0 ≤ r)
    (heasy : m < easy) (hdifficult : difficult < m) :
    (0 < conditionalMeanError s l e (peerMeanVariance l N r) 0 m easy ∧
      conditionalMeanError s l e (peerMeanVariance l N r) (1 / (N : ℝ)) m easy < 0 ∧
      conditionalMeanError s l e (peerMeanVariance l N r) 0 m difficult < 0 ∧
      0 < conditionalMeanError s l e (peerMeanVariance l N r) (1 / (N : ℝ)) m difficult) ↔
      r < e / (N : ℝ) := by
  have hSigns := peerMean_signs hs hl he hN hr
  have hE := sub_pos.mpr heasy
  have hD := sub_neg.mpr hdifficult
  -- 同一载荷，乘正的 easy−m 保持符号，乘负的 difficult−m 改变符号。
  unfold conditionalMeanError
  constructor
  · rintro ⟨_, hInclEasy, _, _⟩
    apply hSigns.2.1.1
    by_contra! hNonneg
    exact (not_lt_of_ge (mul_nonneg hNonneg hE.le)) hInclEasy
  · intro hNoise
    have hIncluded := hSigns.2.1.2 hNoise
    exact ⟨mul_pos hSigns.1 hE, mul_neg_of_neg_of_pos hIncluded hE,
      mul_neg_of_pos_of_neg hSigns.1 hD, mul_pos_of_neg_of_neg hIncluded hD⟩

end Overprecision.PeerBenchmark.Bias
