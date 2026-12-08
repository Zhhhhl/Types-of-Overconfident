# Types of Overconfidence in Lean 4

This Lean 4 library formalizes three forms of overconfidence in beliefs about performance. It uses Mathlib to connect models of bias with stochastic dominance, strict winning probabilities, and predictions of relative performance.

本库用 Lean 4 形式化三类过度自信。既可以从基础定义和两点反例入手，也可以按论文查找模型、假设和证明。

| 概念 | 模型里的含义 |
| --- | --- |
| Overestimation · 高估自身表现 | 对自己绝对表现的主观均值偏高 |
| Overplacement · 高估相对表现 | 对自己相对参照对象的表现差的主观均值偏高 |
| Overprecision · 过度精确 | 在本库的方差模型中，主观分布与真实分布均值相同，且主观方差严格较小 |

## 从一条定理开始 · A first theorem

设 `X` 是真实结果，`μ` 是其期望。把每个状态下的偏离 `X − μ` 乘以 `c ∈ [0, 1]`，得到保均值收缩 `μ + c (X − μ)`。下面的定理用 Jensen 不等式证明，收缩后的变量在凸序上弱低于原变量。源码也给出了递增凹效用意义下的二阶随机占优，以及仅比较方差时二阶随机占优可能失败的两点反例。[收缩证明](Overconfidence/Precision.lean) · [两点反例](Overconfidence/Counterexamples.lean)

```lean
import Overprecision

open MeasureTheory Overconfidence

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ConvexLE P (contraction P X c) X :=
  contraction_convexLE P hX hc0 hc1
```

## 带噪基准与预测区间 · Noisy benchmarks and prediction intervals

一位预测者看到自己的评分和公开基准，需要预测自己领先对手多少分。在一个有精确 Lean 证明的高斯算例里，预测者低估了基准噪声。与只使用自身信号相比，加入基准后，任务条件平均误差的平方期望从 $1/8$ 降到 $1/50$，逐次预测的均方误差却从 $7/2$ 升到 $88/25$。[算例证明](Overprecision/NoisyBenchmark/Disclosure.lean)

后续模块比较同伴均分是否包含对手，证明给定两条观测信号后何时发生欠覆盖，并比较只加宽区间与同时调整中心的代价。[五篇推导与 Lean 源码](docs/benchmarks/README.md)

## 构建与核验 · Build and verify

安装 Elan 后，从 GitHub 克隆仓库，在 `lakefile.toml` 所在的仓库根目录运行构建。Mathlib 及其依赖由锁文件固定，Lean 工具链为 4.33.1。[Elan](https://github.com/leanprover/elan) · [依赖锁文件](lake-manifest.json)

```sh
git clone https://github.com/Zhhhhl/Types-of-Overconfident.git
cd Types-of-Overconfident
lake exe cache get
lake build
sh checks/verify.sh
```

## 模块与阅读路线 · Modules and reading guide

| 导入 | 内容 |
| --- | --- |
| `Overconfidence` | 三类偏差的定义、下偏矩、组合信念和严格胜率。[核心证明指南](docs/CORE.md) |
| `Overprecision` | 保均值收缩、凸序、二阶随机占优及反例。[Lean 入口](Overprecision.lean) |
| `Overprecision.Applications` | 下偏矩、组合偏差与胜率的应用。[Lean 入口](Overprecision/Applications.lean) |
| `Overprecision.Literature` | 九篇论文中选定的数学命题，以及跨偏差干预模型。[文献索引与出处](docs/literature/README.md) |
| `Overprecision.FeedbackDesign` | 比较准确披露自身成绩与披露共同任务基准对点预测的影响。[反馈设计讲义](docs/feedback-design/README.md) |
| `Overprecision.NoisyBenchmark` | 基准噪声的误判如何改变真实均方误差。[带噪基准](docs/benchmarks/noisy-benchmark.md) |
| `Overprecision.PeerBenchmark` | 相同样本人数下，包含或剔除直接对手的影响。[同伴均分](docs/benchmarks/peer-benchmark.md) |
| `Overprecision.PeerBenchmark.ConditionalCoverage` | 给定两条可见信号后，实际覆盖率低于目标的条件。[条件覆盖](docs/benchmarks/conditional-overprecision.md) |
| `Overprecision.PeerBenchmark.Repair` | 保留预测中心，通过随信号变化的半宽恢复覆盖率。[区间纠偏](docs/benchmarks/conditional-width-repair.md) |
| `Overprecision.PeerBenchmark.PolicyComparison` | 在相同目标覆盖率下，改中心能节省多少区间宽度和点预测误差。[策略比较](docs/benchmarks/policy-comparison.md) |

文献索引标明原文结论、作者勘误、据原式导出的结果和本库的模型扩展。[Moore–Healy 模型与勘误](docs/literature/notes/foundations_sources.md) · [干预研究与测量说明](docs/literature/notes/interventions.md)

还可以单独阅读最初的 `OverconfidenceResearch.lean`。新练习和下游项目可以导入上表的模块。[历史单文件](OverconfidenceResearch.lean) · [核验范围](docs/VERIFICATION.md)
