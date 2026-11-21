# Types of Overconfidence in Lean 4

Lean 4 formalizations of three forms of overconfidence and their effects on beliefs about performance, relative performance, and uncertainty. The examples use Mathlib probability measures and integrals.

| Start here | Content |
| --- | --- |
| [Core models and proof guide](docs/CORE.md) | Overestimation, overplacement, overprecision, stochastic dominance, and the exact threshold comparison for strict wins |
| [Literature map](docs/literature/README.md) | Selected mathematical claims from nine papers, with one Lean file per paper and source notes |
| [Moore & Healy (2008)](docs/literature/notes/foundations_sources.md) | The joint Gaussian model, the author's correction, and the derivation of task-conditional mean errors |
| [Intervention evidence and formal models](docs/literature/notes/interventions.md) | Which outcomes each study measured and what the accompanying mathematical models establish |
| [Feedback design](docs/feedback-design/README.md) | A model extension comparing accurate own-score feedback with disclosure of a common task benchmark |

## Build and verify

Install [Elan](https://github.com/leanprover/elan), then run these commands at the repository root.

```sh
lake exe cache get
lake build
sh checks/verify.sh
```

The toolchain is Lean 4.33.1. Mathlib and its dependencies are pinned in [lake-manifest.json](lake-manifest.json). The first command downloads prebuilt Mathlib artifacts when available. [Verification and audit scope](docs/VERIFICATION.md)

## Choose an import

| Lean import | Public entry point |
| --- | --- |
| `Overconfidence` | All core definitions, stochastic orders, and winning comparisons |
| `Overprecision` | Mean-preserving contraction and counterexamples |
| `Overprecision.Applications` | Lower partial moments, combined beliefs, and winning probabilities |
| `Overprecision.Literature` | The nine paper modules and the cross-bias synthesis |
| `Overprecision.FeedbackDesign` | The task-benchmark comparison |

[OverconfidenceResearch.lean](OverconfidenceResearch.lean) is the original single-file version. It can be opened on its own in the matching Mathlib environment. Its declarations overlap with the current modules, which are the entry points for new work.

## 中文阅读路线

先读[定义、随机占优与胜率](docs/CORE.md)，再沿[联合概率模型、条件期望与任务平均误差](docs/literature/notes/foundations_sources.md)理解三个指标如何分开。文献索引标明原文结论、作者勘误、据原式补出的推论和独立建模。实验结果及其测量口径列在[干预研究笔记](docs/literature/notes/interventions.md)，Lean 核验覆盖表中列明的数学命题。
