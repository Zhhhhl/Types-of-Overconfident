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

The audits examine the transitive kernel axioms of locally owned declarations, including generated and private declarations. The allowlist is `propext`, `Classical.choice`, and `Quot.sound`. The checks reject library-defined axioms, unexpected dependencies such as `sorryAx`, and unsafe or partial library declarations. Empirical tables in the reading notes come from the cited studies. The CI workflow runs the build and checks after a push to the default branch or on a pull request.
