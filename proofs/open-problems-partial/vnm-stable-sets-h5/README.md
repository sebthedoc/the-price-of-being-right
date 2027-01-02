# Five-player and six-player stable sets (results 3 and 5 of problem 303)

Lean 4.36.0 with Mathlib (revision fc4f59e577fe). Partial results; the main question stays open. The entry is in [problem 303](../../open-problems-solved/vnm-stable-sets-two-partial-results/README.md).

`StatementH5.lean` states results 3 and 5 with all definitions of stability written out; `Narrow6.lean` and `StatementNarrow.lean` give the case with three-player values between 0.48 and 0.52. `StatementNarrow.lean` is the root: it imports `StatementH5` and `Narrow6`. Each module imports others of this folder by name. `SHA256SUMS` lists the files.

These files are not compiled by the automatic check of this repository. They were rebuilt from clean sources on a separate machine, each module also passing leanchecker, with only the standard axioms. The proofs and checks were produced by AI agents; no person has reviewed them. Comments in the Lean files point to working files that are not published.
