# Release notes: v53.201

> Priority note added in v53.242 (Problem 266). Earlier work: A. Holm, https://zenodo.org/records/25369114 (18 December 2026), proves Conjecture 4.1 and the revised Gaussian minima conjecture for n <= 3 zones in every dimension, so the n = 2 statements here are not first. For coplanar configurations with any n we found no earlier answer.

Date: 29 December 2026

New open problem 266 (solved in part): Dmitriy Kunisky (2026), arXiv:2605.02023 [math.PR], Conjecture 3.1 (`conj:main`) and Conjecture 4.1 (`conj:volumetric-zone`).

- Theorem A (coplanar optimality): proves Conjecture 4.1 for all coplanar configurations (all d >= 2, n >= 1, alpha in [0, pi/2]), settling Conjecture 4.1 for d = 2 (all n, alpha), alpha >= pi/(2n) (all d, n), and n = 2 (all d >= 2, alpha in [0, pi/2], with exact three-regime equality cases). Via Theorem 4.2, this settles Conjecture 3.1 for n = 2 and all rank-at-most-2 correlation matrices (all n >= 1, t >= 0). Also records the closed-form formula for d = 4 and 0 <= alpha <= pi/(2n).
- Theorem B (pointwise small-alpha second-order optimality): for all d >= 3 and n >= 2, every configuration not orthogonally equivalent (up to individual sign flips) to the equally spaced coplanar configuration has strictly smaller union measure for all sufficiently small alpha > 0, with exact second-order overlap constant ((d - 2)/pi) sum_P sum_r cot(delta_{P,r}/2). The analogous Gaussian small-t expansion holds for Conjecture 3.1 for all d = n >= 3 (with the 1-digit typo -3.073812 for -4(1 + sqrt(2))/pi corrected to -3.073872 in PROOF.md).
- Verification: analytic proofs independently audited line by line in `.rct-incoming/gate-m5-kunisky-volumetric/GATE.md` (verdict PASS, 29 December 2026) and recorded in `verification/ledger/` as `V-11312`. No Lean 4 formalisation yet. General Conjectures 3.1 and 4.1 remain open (uniformity of alpha_0 and intermediate alpha in (0, pi/(2n)) with d >= 3, n >= 3).
- Counts: 252 solved open problems (191 in full, 61 in part).

Links:
- [Problem 266 page](https://sebthedoc.github.io/the-price-of-being-right/solved/kunisky-volumetric-zone-gaussian-minima.html)
- [PROOF.md](../proofs/open-problems-solved/kunisky-volumetric-zone-gaussian-minima/PROOF.md)
- [README.md](../proofs/open-problems-solved/kunisky-volumetric-zone-gaussian-minima/README.md)
