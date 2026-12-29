# Acevedo et al. (2026): Conjecture 3.24 (GTZ / Nesterenko singular value bound) (Problem 279)

Status: solved in part (`part`), independently audited in `swarm6/gate/acevedo-gtz/GATE.md` (verdict `PARTIAL`, 29 December 2026). No Lean 4 formalisation yet.

Source: Acevedo, Blekherman, Debus, Lee, and Riener, "Eigenvalues of locally positive semidefinite matrices: Frames, Grassmannians, Graphs, and the GTZ Conjecture", `arXiv:2612.26932v1` (`math.OC` / `math.NA`, 16 Dec 2026), Section 3.2, Conjecture 3.24, p. 20.

## What is proved

1. Theorem 1 (rank-1 coupled subspaces, all `1 <= k < n`): Conjecture 3.24 holds for every `k`-dimensional subspace `U` of `R^n` satisfying `dim(U intersect E_S) >= k - 1` for some `k`-element coordinate subset `S`. When `A_S` is singular, a 3-line block-diagonal argument using `(k, k - 1)` and `(n - k, 1)` finishes the proof; when `A_S` is invertible, `A_S^{-1} A = [I_k, u v^T]` and either `u = 0` or `v = 0` (`J = S`), `||v||_2^2 <= n - 1` (`J = S`), or a single swap reduces `B' B'^T` to a `2 x 2` matrix `M` with `det((n - 1) I_2 - M) = (n - p)(n - s) - (n - 1) p q >= n(n - p - s) >= 0`. This family includes the exact two-block tight extremizers for every `1 <= k < n`.
2. Proposition 2 (one-step whitening bounds for `(8, 3)` and `(8, 4)`): applying one-step column-deletion whitening gives `sigma_min(A_J) >= sqrt(5/56) approx 0.298807` (`+19.52%` over classical max-volume `1/4 = 0.250000`) for `(8, 3)` and `sigma_min(A_J) >= 1/sqrt(14) approx 0.267261` (`+10.19%` over classical max-volume `1/sqrt(17) approx 0.242536`) for `(8, 4)`. Any counterexample for `(8, 3)` or `(8, 4)` must satisfy `1/8 < ||a_j||_2^2 < 7/8` for all `j = 1, ..., 8` (for `(8, 3)`, the upper bound uses `(7, 2)` from `[SP26]` alongside Theorem 3.31).

## What remains open

Full Conjecture 3.24 remains open. The smallest open cases are `(8, 3)` (dual `(8, 5)`) and `(8, 4)`.

## Gate cleanups applied

All three minor cleanups from `swarm6/gate/acevedo-gtz/GATE.md` Section 5 are applied in [`PROOF.md`](PROOF.md): (a) replaced the singular-case parenthetical equivalence with the 3-line block-diagonal argument and recorded the `R^6` counterexample `U = span{e_1 - e_3, e_2 - e_3, e_4 + e_5}`; (b) dispatched the rank-0 case `u = 0` or `v = 0` before normalizing `||u||_2 = 1`; (c) cited `[SP26]` for `(7, 2)` alongside Theorem 3.31 in Proposition 2's upper bound for `(8, 3)`.
