# Noisy benchmarks and prediction intervals · 带噪基准与预测区间

How does a benchmark change a prediction of the score difference between two people? The model separates the common task component $S$ from the individual components $L_i,L_j$. The target is $L_i-L_j$. The forecaster sees an own-score signal and a published benchmark. These Gaussian model extensions build on the [Moore–Healy formalization](../../Overprecision/Literature/Foundations/MooreHealy2008.lean).

两人参加同一任务，共同的难度在真实分差中抵消。预测者只能看到自己的带噪评分和一个公开基准。下面五个入口依次讨论基准是否改善点预测、同伴均分该包括谁，以及如何使预测区间达到给定的覆盖率。结论都在指定的高斯模型下成立。

| Question · 问题 | What Lean proves | Source |
| --- | --- | --- |
| Does disclosure help? 披露基准有何代价？ | For positive task and individual variances, disclosure reduces the expected squared task-conditional mean error. Actual mean squared error (MSE) increases exactly when the true benchmark-noise variance exceeds twice the believed variance plus the residual task variance after observing the own signal. | [NoisyBenchmark · `disclosure_tradeoff`](../../Overprecision/NoisyBenchmark.lean) |
| Whose scores enter the benchmark? 同伴均分是否包含对手？ | Compare two groups of the same size, replacing the opponent with an independent peer in one group. Given accurate noise variance and positive task and individual variances, including the opponent strictly lowers MSE. With misjudged reporting noise, `equal_size_reporting_noise_harm_iff` gives the exact threshold for higher MSE. | [PeerBenchmark · `equal_size_truthful_inclusion_improves`](../../Overprecision/PeerBenchmark.lean) |
| After both signals are observed, is coverage still too low? 看见两条信号后，区间还会欠覆盖吗？ | With positive task and individual variances, known nonnegative opponent weight, strictly underestimated independent benchmark-noise variance, and a positive nominal Gaussian cutoff, true conditional coverage falls strictly below target almost surely. | [ConditionalCoverage · `conditional_undercoverage`](../../Overprecision/PeerBenchmark/ConditionalCoverage.lean) |
| Can width alone restore coverage? 保留原中心能否修复区间？ | Under those same assumptions, any finite constant half-width misses the conditional target for a positive-probability set of signals. A measurable, signal-dependent half-width constructed with the true parameters restores exact conditional coverage almost surely. | [Repair · `fixed_width_fails` and `widening_repairs_overprecision`](../../Overprecision/PeerBenchmark/Repair.lean) |
| How much width can correcting the center save? 同时纠正中心能节省多少宽度？ | With positive true conditional residual variance, at the shortest calibrated half-width, coverage reaches target exactly when the center equals the true conditional mean almost surely. Under strict noise underestimation and the positivity assumptions above, correcting the center saves positive expected **full width** relative to the exact width-only repair. The saving is strictly below twice the square root of the reduction in point-prediction MSE. | [PolicyComparison · `shortest_policy_coverage_iff_center` and `expectedFullWidthSaving_bounds`](../../Overprecision/PeerBenchmark/PolicyComparison.lean) |

## 中文推导与源码对照

1. [带噪基准与均方误差](noisy-benchmark.md)
2. [参照均分是否包含对手](peer-benchmark.md)
3. [给定两条信号后的覆盖率](conditional-overprecision.md)
4. [保留原中心时怎样加宽](conditional-width-repair.md)
5. [改中心与加宽的代价](policy-comparison.md)

## One example · 一个例子

Set the task variance to 2, each individual's variance to 2, and the own-signal noise variance to 4. The published benchmark has noise variance 4, but the forecaster uses 1. The following values compare the two rules under the same true distribution. [Lean proof · `classroom_tradeoff`](../../Overprecision/NoisyBenchmark/Disclosure.lean)

| Point forecast · 点预测 | Actual MSE · 真实均方误差 | Expected squared task-conditional mean error · 任务条件平均误差的平方期望 |
| --- | ---: | ---: |
| Own signal only · 只看自身信号 | $7/2$ | $1/8$ |
| Own signal and benchmark · 加入基准且低估其噪声 | $88/25$ | $1/50$ |

加入基准后，同一任务下的平均误差更接近零，而逐次预测的均方误差从 3.50 升至 3.52。表中的第二个指标先在同一任务状态下平均预测误差，再平方并对任务状态求期望。后面三个区间模块改为给定已经看见的两条信号，计算区间包含真实分差的条件概率。

## Check the declarations · 核对定理

Run these commands from the package directory containing `lakefile.toml`. 在含有 `lakefile.toml` 的目录运行以下命令。

```sh
lake exe cache get
lake build +Overprecision.NoisyBenchmark +Overprecision.PeerBenchmark +Overprecision.PeerBenchmark.PolicyComparison
```

In a Lean file in that package, the following imports expose the example and the full-width comparison.

```lean
import Overprecision.NoisyBenchmark
import Overprecision.PeerBenchmark.PolicyComparison

#check Overprecision.NoisyBenchmark.Disclosure.classroom_tradeoff
#check Overprecision.PeerBenchmark.expectedFullWidthSaving_bounds
```
