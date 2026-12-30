> Priority note (30 December 2026). Earlier work: A. Holm, https://zenodo.org/records/25369114 (18 December 2026), proves Conjecture 4.1 and the revised Gaussian minima conjecture for n <= 3 zones in every dimension, so the n = 2 statements here are not first. For coplanar configurations with any n we found no earlier answer.

# Kunisky Volumetric Zone and Gaussian Minima Conjectures (Partial Proof)

Problem 266 in *The Price of Being Right* (Edition v53.201, status: `part`).

Source: Dmitriy Kunisky, "A revision of Litvak's conjecture on Gaussian minima and a volumetric zone conjecture", arXiv:2605.02023 (3 May 2026), Conjecture 3.1 (`conj:main`) and Conjecture 4.1 (`conj:volumetric-zone`).

## Summary

We prove two partial results unconditionally on Kunisky's volumetric zone conjecture (Conjecture 4.1) and Gaussian minima conjecture (Conjecture 3.1):

- Theorem A (Coplanar optimality): For all `d >= 2`, `n >= 1`, and `alpha` in `[0, pi/2]`, the equally spaced coplanar configuration `v_1, ..., v_n` maximizes the normalized surface measure of the union of spherical zones `Z(u_j, alpha)` over all coplanar unit vector tuples `u_1, ..., u_n` in `S^{d-1}`. This settles Conjecture 4.1 for `d = 2` (all `n, alpha`), `alpha >= pi/(2n)` (all `d, n`), and `n = 2` (all `d >= 2, alpha in [0, pi/2]`, with exact equality cases in all three regimes), and settles Conjecture 3.1 for `n = 2` and all rank-at-most-2 correlation matrices.
- Theorem B (Pointwise small-alpha second-order optimality): For all `d >= 3` and `n >= 2`, every configuration `u = (u_1, ..., u_n)` not orthogonally equivalent (up to individual sign flips) to `v` has strictly smaller union measure than `v` for all sufficiently small `alpha > 0` (with an explicit second-order overlap constant). The analogous small-`t` expansion holds for Conjecture 3.1 for all `d = n >= 3`.

## Files

- [`PROOF.md`](PROOF.md): complete proofs of Theorems A and B, corollaries, the Gaussian small-`t` remark (with the 1-digit typo `-3.073812` corrected to `-3.073872`), and scope notes.

## Verification Status

Analytic proofs independently audited line by line in `.rct-incoming/gate-m5-kunisky-volumetric/GATE.md` (verdict PASS, 29 December 2026). No Lean 4 formalisation yet. Both general conjectures (uniformity of `alpha_0` and global optimality for intermediate `alpha` in `(0, pi/(2n))` with `d >= 3, n >= 4`) remain open. The proofs and gate check were performed by AI agents; no human expert has reviewed this result.
