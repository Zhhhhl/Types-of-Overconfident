# Verification

The build fixes Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The lockfile also records the exact revisions of Mathlib's dependencies.

```sh
lake exe cache get
lake build
sh checks/verify.sh
```

| Check | Coverage |
| --- | --- |
| [Core](../checks/Core.lean), [Applications](../checks/Applications.lean) | Client examples for affine contraction, stochastic orders, and winning thresholds |
| [Core and applications audit](../checks/Axioms.lean) | Declarations owned by the public core and application modules |
| [Literature audit](../checks/LiteratureAxioms.lean) | Declarations owned by the paper modules and cross-bias synthesis |
| [Feedback design audit](../checks/FeedbackDesignAxioms.lean) | Declarations owned by the task-benchmark module |
| [带噪基准与均方误差](../checks/NoisyBenchmarkAxioms.lean) | `Overprecision.NoisyBenchmark` and its supporting declarations listed in this audit |
| [参照均分是否包含对手](../checks/PeerBenchmarkAxioms.lean) | `Overprecision.PeerBenchmark` and its supporting declarations listed in this audit |
| [给定两条信号后的覆盖率](../checks/ConditionalCoverageAxioms.lean) | `Overprecision.PeerBenchmark.ConditionalCoverage` and its supporting declarations listed in this audit |
| [保留原中心时怎样加宽](../checks/WidthRepairAxioms.lean) | `Overprecision.PeerBenchmark.Repair` and its supporting declarations listed in this audit |
| [改中心与加宽的代价](../checks/PolicyComparisonAxioms.lean) | `Overprecision.PeerBenchmark.PolicyComparison` and its supporting declarations listed in this audit |

The audits examine the transitive kernel axioms of locally owned declarations, including generated and private declarations. The allowlist is `propext`, `Classical.choice`, and `Quot.sound`. The checks reject library-defined axioms, unexpected dependencies such as `sorryAx`, and unsafe or partial library declarations. Empirical tables in the reading notes come from the cited studies. The CI workflow runs the build and checks after a push to the default branch or on a pull request.

## Local verification on 2026-12-08

The update was applied to the public `main` commit `ba2a0b6` in a checkout with an empty project build directory. Lean 4.33.1 rebuilt all 48 library modules using cached dependencies. The tracked Lean sources and Lake configuration files in those caches matched the nine dependency revisions in the lockfile. The original single-file version also passed a separate Lean check with warnings treated as errors.

Both example files and all eight axiom audits passed. The five benchmark audits cover 490 distinct declarations across the 24 added modules, counting shared modules once. Together with the 547 declarations in the core, literature and feedback audits, this gives 1,037 declarations checked under the allowlist above.
