# Release notes: v53.215

Date: 29 December 2026

New open problem 279 (solved in part; `math.OC` / `math.NA`, Sig 5/5): Acevedo, Blekherman, Debus, Lee, and Riener (2026), in arXiv:2612.26932v1 (16 Dec 2026), Section 3.2, Conjecture 3.24, p. 20.

- Theorem 1 (rank-1 coupled subspaces, all `1 <= k < n`): Conjecture 3.24 holds for every `k`-dimensional subspace `U` of `R^n` with `dim(U intersect E_S) >= k - 1` for some `k`-element coordinate subset `S`. When `A_S` is singular, a 3-line block-diagonal argument using `(k, k - 1)` and `(n - k, 1)` finishes the proof (replacing the parenthetical equivalence with `[I_k, u v^T]`, which fails on `U = span{e_1 - e_3, e_2 - e_3, e_4 + e_5}` in `R^6`); when `A_S` is invertible, `u = 0` or `v = 0` is dispatched immediately (`J = S`) and the remaining cases follow from `J = S` or a single swap reducing `B' B'^T` to a `2 x 2` matrix `M` with `det((n - 1)I_2 - M) = (n - p)(n - s) - (n - 1)pq >= n(n - p - s) >= 0`.
- Proposition 2 (one-step whitening bounds): gives `sigma_min(A_J) >= sqrt(5/56) approx 0.298807` (`+19.52%` over classical max-volume `1/4 = 0.250000`) for `(8, 3)` and `sigma_min(A_J) >= 1/sqrt(14) approx 0.267261` (`+10.19%` over classical max-volume `1/sqrt(17) approx 0.242536`) for `(8, 4)`, plus `1/8 < ||a_j||_2^2 < 7/8` for all `j = 1, ..., 8` (for `(8, 3)`, the upper bound cites `(7, 2)` from `[SP26]` alongside Theorem 3.31).
- What remains open: full Conjecture 3.24; the smallest open cases are `(8, 3)` (dual `(8, 5)`) and `(8, 4)`.
- Verification: independently audited in `swarm6/gate/acevedo-gtz/GATE.md` (verdict `PARTIAL`, 29 December 2026) and recorded in `verification/ledger/` as `V-11326`. All three minor cleanups from `GATE.md` Section 5 are applied in `PROOF.md`. No Lean 4 formalisation yet.
- Counts: 265 solved open problems (192 in full, 73 in part).

Links:
- [Problem 279 page](https://sebthedoc.github.io/the-price-of-being-right/solved/acevedo-gtz-nesterenko-singular-value.html)
- [PROOF.md](../proofs/open-problems-solved/acevedo-gtz-nesterenko-singular-value/PROOF.md)
- [README.md](../proofs/open-problems-solved/acevedo-gtz-nesterenko-singular-value/README.md)
