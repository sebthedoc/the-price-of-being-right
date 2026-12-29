# Acevedo et al. (2026), Conjecture 3.24 (GTZ): Rank-1 Coupled Partial Proof and One-Step Whitening Bounds for (8, 3) and (8, 4)

Problem 279 (status: part, `math.OC` / `math.NA`, Sig 5/5).
Source: Acevedo, Blekherman, Debus, Lee, and Riener, "Eigenvalues of locally positive semidefinite matrices: Frames, Grassmannians, Graphs, and the GTZ Conjecture", `arXiv:2612.26932v1` (16 December 2026), Section 3.2, Conjecture 3.24, p. 20.
Gate review: `swarm6/gate/acevedo-gtz/GATE.md` (verdict `PARTIAL`, 29 December 2026). All three minor cleanups from Section 5 of `GATE.md` are applied in this file.
Lean 4 formalisation: none yet.

## 1. Exact statement and known cases

Conjecture 3.24 ([Nes23], Formulations 2, 3), p. 20 of `arXiv:2612.26932v1`:

Let `1 <= k < n`. If `A` is an arbitrary `k x n` matrix with orthonormal rows, then there is a `k x k` submatrix of `A` whose `k`-th singular value is at least `1/sqrt(n)`. Equivalently, if `U` is a `k`-dimensional subspace of `R^n`, then there is a `k`-dimensional coordinate plane `E` such that the largest principal angle between `U` and `E` is at most `arccos(1/sqrt(n))`.

Known cases (Table 2, p. 23 of `arXiv:2612.26932v1`):
- `(n, 1)` and `(n, n - 1)`: elementary averaging.
- `(4, 2)`: Nesterenko [Nes23], also Remark 3.25.
- `(n, 2)` and `(n, n - 2)`: [SP26] (`arXiv:2611.34506v2`, updated 23 December 2026).
- `(6, 3)`: Theorem 3.30 (194 `S_6` symmetry orbits; 192 linear certificates, 2 nonlinear).
- `(7, 3)` and `(7, 4)`: Theorem 3.31 (604 `S_7` symmetry classes; 602 linear/polynomial certificates, 2 families subdivided into 4,230,801 subdomains).

The smallest open cases are `(n, k) = (8, 3)` (dual `(8, 5)`) and `(n, k) = (8, 4)`. Neither Theorem 1 nor Proposition 2 below is stated or proved in `arXiv:2612.26932v1`.

Equivalent formulation: for `A` in `R^{k x n}` with `A A^T = I_k`, set `P = A^T A`. The condition `sigma_min(A_J) >= 1/sqrt(n)` is equivalent to `lambda_min(A_J A_J^T) >= 1/n`, or `P_J - (1/n) I_k` positive semidefinite. When `A_J` is invertible and `B_J = A_J^{-1} A_{J^c}`, we have `A_J^{-1} (A A^T) A_J^{-T} = I_k + B_J B_J^T`, so `lambda_min(A_J A_J^T) = 1 / (1 + sigma_max(B_J)^2)`, and Conjecture 3.24 asks for a `k`-element subset `J` with `sigma_max(B_J)^2 <= n - 1`.

## 2. Theorem 1: rank-1 coupled subspaces (all `1 <= k < n`)

Theorem 1. Let `1 <= k < n`, and let `U` be a `k`-dimensional subspace of `R^n` such that `dim(U intersect E_S) >= k - 1` for some `k`-element coordinate subset `S` (where `E_S` is the `k`-dimensional coordinate plane supported on `S`). Then Conjecture 3.24 holds for `U`: there exists a `k`-element subset `J` of `[n]` such that `sigma_min(A_J) >= 1/sqrt(n)`.

Note on the invertible case vs. the singular case (Gate cleanup (a)):
When `A_S` is invertible, left multiplication by `A_S^{-1}` puts a basis of `U` in the form `[I_k, B]` with `B = A_S^{-1} A_T` (`T = [n] \ S`). A vector `x^T [I_k, B]` lies in `E_S` if and only if `x^T B = 0`, so `dim(U intersect E_S) = k - rank(B)`. Thus, when `A_S` is invertible, `dim(U intersect E_S) >= k - 1` holds if and only if `rank(B) <= 1`, i.e., `B = u v^T` for some `u in R^k` and `v in R^{n - k}`.

When `A_S` is singular, this equivalence with `[I_k, u v^T]` is false, even allowing a change of coordinate subset `S`. Counterexample for `(n, k) = (6, 3)`:
`U = span{e_1 - e_3, e_2 - e_3, e_4 + e_5}` in `R^6`.
Here `dim(U intersect E_{1,2,3}) = 2 = k - 1` (the `T = {4, 5, 6}` block has rank 1). By exhaustive check over all 20 subsets of size 3 in `{1, ..., 6}`, exactly 6 subsets are invertible: `{1,2,4}`, `{1,2,5}`, `{1,3,4}`, `{1,3,5}`, `{2,3,4}`, `{2,3,5}` (0-indexed `(0,1,3)`, `(0,1,4)`, `(0,2,3)`, `(0,2,4)`, `(1,2,3)`, `(1,2,4)`). Every one of them gives `rank(A_{S'}^{-1} A_{T'}) = 2`, not `<= 1`. The conclusion of Theorem 1 still holds for this subspace (with best `lambda_min(A_J A_J^T) = 1/3 >= 1/6`), and for every singular `A_S`, by the 3-line block-diagonal argument below.

Proof of Theorem 1. Let `S` be a `k`-element subset with `dim(U intersect E_S) >= k - 1`, and let `T = [n] \ S`. After a column permutation, assume `S = {1, ..., k}` and `T = {k + 1, ..., n}`.

First, suppose `A_S` is singular. Because `dim(U intersect E_S) >= k - 1`, we cannot have `dim(U intersect E_S) = k` (that would force `A_S` to be invertible), so `dim(U intersect E_S) = k - 1` and `rank(A_S) = k - 1`. Write `U = W + span{w}` with `W = U intersect E_S`. The `S`-projection of `w` must lie in `W` (otherwise `rank(A_S)` would be `k`). Subtracting that `S`-projection replaces `w` by a unit vector `w'` supported in `E_T`, so `U = W orthogonal-direct-sum span{w'}`. By the `(k, k - 1)` case applied to `W` there exists `i* in S` with `lambda_min(A_{W, S \ {i*}} A_{W, S \ {i*}}^T) >= 1/k >= 1/n`, and by the `(n - k, 1)` case (choosing `j* in T` maximizing `|w'_j|`) we have `(w'_{j*})^2 >= 1/(n - k) >= 1/n`. For `J = (S \ {i*}) union {j*}`, `A_J A_J^T` is block-diagonal with those two blocks, so `lambda_min(A_J A_J^T) >= min(1/k, 1/(n - k)) >= 1/n`.

Now suppose `A_S` is invertible. Then `A_S^{-1} A = [I_k, B]` with `rank(B) <= 1`, so `B = u v^T` for some `u in R^k` and `v in R^{n - k}`.

Rank-0 case (Gate cleanup (b)): if `u = 0` or `v = 0`, then `B = 0` and choosing `J = S` gives `lambda_min(A_S A_S^T) = 1 / (1 + 0) = 1 >= 1/n` immediately.

Otherwise `u != 0` and `v != 0`. Scaling `(u, v) -> (u / ||u||_2, ||u||_2 v)` preserves `u v^T`, and sign flips on coordinates in `S` and `T` are orthogonal and preserve all submatrix singular values. Thus assume `||u||_2 = 1` with `u >= 0`, and `v >= 0` with `alpha^2 = ||v||_2^2 > 0`.

Case 1: `alpha^2 <= n - 1`. For `J = S`, the off-block is `B = u v^T`, so `sigma_max(B)^2 = ||u||_2^2 ||v||_2^2 = alpha^2 <= n - 1`. Hence `lambda_min(A_S A_S^T) = 1 / (1 + alpha^2) >= 1/n`.

Case 2: `alpha^2 > n - 1`. Choose `i* in S` maximizing `u_i` and `j* in T` maximizing `v_j`, and set `a = u_{i*}` and `b = v_{j*}`. By averaging, `1 = sum u_i^2 <= k a^2` gives `p = 1/a^2 in [1, k]`, and `alpha^2 = sum v_j^2 <= (n - k) b^2` with `alpha^2 > n - 1 >= 1` gives `b^2 > 0` and `s = alpha^2 / b^2 = alpha^2 q in [1, n - k]`, where `q = 1/b^2`. In particular, `q = s / alpha^2 <= s / (n - 1)`.

Consider the single-swap subset `J = (S \ {i*}) union {j*}`. Let `X = [I_k, u v^T]`. The inverse `X_J^{-1}` maps `e_r` to `e_r` for `r != i*`, maps `u` to `(1/b) e_{i*}`, and maps `e_{i*}` to
`w = (1/(a b)) e_{i*} - sum_{r != i*} (u_r / a) e_r`.
The remaining columns `j in T \ {j*}` map to `(v_j / b) e_{i*}`. Also `X_J^{-1} X_{J^c} = A_J^{-1} A_S A_S^{-1} A_{J^c} = A_J^{-1} A_{J^c}`. Letting `y = (u - a e_{i*}) / sqrt(1 - a^2)` when `a < 1` (and `y = 0` when `a = 1`), the matrix `B' = X_J^{-1} X_{J^c}` maps into `span{e_{i*}, y}`, and the nonzero eigenvalues of `B' B'^T` are the eigenvalues of the `2 x 2` symmetric matrix

```
M = [ s - 1 + p q,         -sqrt((p - 1) p q) ]
    [ -sqrt((p - 1) p q),   p - 1             ].
```

(When `p = 1`, `M` is diagonal with entries `s - 1 + q` and `0`, and the same inequalities apply.) We check that `(n - 1) I_2 - M` is positive semidefinite:
1. Its `(2, 2)` entry is `n - 1 - (p - 1) = n - p >= n - k > 0` (since `k < n`).
2. Its determinant is
   `D = (n - s - p q)(n - p) - (p - 1) p q = (n - p)(n - s) - (n - 1) p q`.
   Substituting `(n - 1) p q <= p s` yields
   `D >= (n - p)(n - s) - p s = n^2 - n(p + s) = n(n - p - s) >= 0`,
   since `p <= k` and `s <= n - k`.
3. Because `D >= 0`, `(p - 1) p q >= 0`, and `n - p > 0`, the `(1, 1)` entry `n - s - p q` is also nonnegative.

By Sylvester's criterion, `(n - 1) I_2 - M` is positive semidefinite, so `sigma_max(B')^2 = lambda_max(M) <= n - 1` and hence `lambda_min(A_J A_J^T) = 1 / (1 + sigma_max(B')^2) >= 1/n`. End of proof.

Remark on duality: `dim(U intersect E_S) >= k - 1` holds if and only if `dim(U^perp intersect E_T) >= (n - k) - 1`, so the family is closed under `(n, k) <-> (n, n - k)`.

### Exact two-block tight construction

For every `1 <= k < n`, partition `[n] = S union T` with `|S| = k` and `|T| = n - k`. Define `U(S, T)` as the span of `1_S^perp` in `R^S` (dimension `k - 1`) together with the unit vector `sqrt(1/n) * (1_S / sqrt(k)) + sqrt(1 - 1/n) * (1_T / sqrt(n - k))`. In the representation `A_S^{-1} A = [I_k, B]`, `B = sqrt((n - 1) / (k (n - k))) * 1_k 1_{n - k}^T`. Here `lambda_min(A_S A_S^T) = 1/n`, every single-swap subset `J = (S \ {i}) union {j}` attains `lambda_min(A_J A_J^T) = 1/n` (active set size `1 + k(n - k) = 1 + dim Gr(k, n)`), and every `J` with `|J intersect T| >= 2` is singular.

## 3. Proposition 2: one-step whitening bounds for `(8, 3)` and `(8, 4)`

Proposition 2. Suppose Conjecture 3.24 holds for `(n - 1, k)` with `1 <= k < n - 1`. Let `A in R^{k x n}` satisfy `A A^T = I_k` with columns `a_1, ..., a_n`.
1. If there exists `j in [n]` with `||a_j||_2^2 <= 1/n`, then there exists `J in C([n] \ {j}, k)` with `sigma_min(A_J) >= 1/sqrt(n)`. Consequently, if Conjecture 3.24 holds for both `(n - 1, k)` and `(n - 1, k - 1)`, any counterexample for `(n, k)` must satisfy `1/n < ||a_j||_2^2 < (n - 1)/n` for all `j in [n]`.
2. Unconditionally, there exists `J in C([n], k)` with `lambda_min(A_J A_J^T) >= (n - k) / (n (n - 1))`, i.e., `sigma_min(A_J) >= sqrt((n - k) / (n (n - 1)))`.

Proof. Delete column `j` from `A` to obtain `B in R^{k x (n - 1)}`. Then `B B^T = I_k - a_j a_j^T >= (1 - ||a_j||_2^2) I_k` by Cauchy-Schwarz. In part 1, `||a_j||_2^2 <= 1/n < 1`; in part 2, `min_j ||a_j||_2^2 <= k/n < 1` (since `k < n`). Hence `B B^T` is invertible and `C = (B B^T)^{-1/2} B in R^{k x (n - 1)}` satisfies `C C^T = I_k`. By hypothesis for `(n - 1, k)`, there exists `J in C([n] \ {j}, k)` with `lambda_min(C_J C_J^T) >= 1/(n - 1)`. For any unit vector `x in R^k`,
```
x^T A_J A_J^T x = x^T B_J B_J^T x
                = x^T (B B^T)^{1/2} C_J C_J^T (B B^T)^{1/2} x
                >= (1/(n - 1)) x^T (B B^T) x
                >= (1 - ||a_j||_2^2) / (n - 1).
```
If `||a_j||_2^2 <= 1/n`, this gives `lambda_min(A_J A_J^T) >= 1/n`. The upper bound `||a_j||_2^2 < (n - 1)/n` follows by applying the same argument to `A_perp` representing `U^perp` (parameters `(n, n - k)`, whose column `j` has squared norm `1 - ||a_j||_2^2`) using `(n - 1, n - k - 1)`, which is dual to `(n - 1, k - 1)`. For part 2, since `sum_{j=1}^n ||a_j||_2^2 = tr(A A^T) = k`, choosing `j` minimizing `||a_j||_2^2` gives `||a_j||_2^2 <= k/n`, so `(1 - ||a_j||_2^2)/(n - 1) >= (n - k)/(n (n - 1))`. End of proof.

Application to `(8, 3)` and `(8, 4)` (Gate cleanup (c)):
- For `(8, 3)`: using Theorem 3.31 of `arXiv:2612.26932v1` for `(7, 3)`, Proposition 2 yields `sigma_min(A_J) >= sqrt(5/56) approx 0.298807` (`||A_J^{-1}||_2 <= sqrt(56/5) approx 3.3466`). This improves on the classical max-volume bound `1/sqrt(3 * 5 + 1) = 1/4 = 0.250000` (`||A_J^{-1}||_2 <= 4.0`) by `+19.52%`. The lower bound `||a_j||_2^2 > 1/8` uses `(7, 3)` (Theorem 3.31); the upper bound `||a_j||_2^2 < 7/8` uses `(7, 2)` from `[SP26]` (`arXiv:2611.34506v2`, cited in Table 2, p. 23 of `arXiv:2612.26932v1`), dual to `(7, 5)`.
- For `(8, 4)`: using Theorem 3.31 of `arXiv:2612.26932v1` for `(7, 4)`, Proposition 2 yields `sigma_min(A_J) >= 1/sqrt(14) approx 0.267261` (`||A_J^{-1}||_2 <= sqrt(14) approx 3.7417`). This improves on the classical max-volume bound `1/sqrt(4 * 4 + 1) = 1/sqrt(17) approx 0.242536` (`||A_J^{-1}||_2 <= 4.1231`) by `+10.19%`. Both `1/8 < ||a_j||_2^2` and `||a_j||_2^2 < 7/8` follow from Theorem 3.31 (`(7, 4)` and `(7, 3)`).

## 4. Supporting numerical and independent gate checks

In `swarm6/acevedo-gtz/REPORT.md` (not re-run inside Gate except where noted below):
- Two-stage Grassmannian minimax optimizer (smooth log-sum-exp homotopy + active-set SLP) found 0 counterexamples across 1,000 restarts for `(8, 3)`, 1,000 restarts for `(8, 4)`, 400 restarts for `(9, 3)`, and 200 restarts for `(10, 4)`; all runs converged to `1/n` (ratio `1.000000000`).
- Structured families (Hadamard `H_8 / sqrt(8)`, 200 random equal-norm tight frames per pair, and real DFT frames) produced 0 counterexamples.
- Theorem 1 tested across 20,000 random, sparse, and near-tight instances (`n in [3, 15]`, `1 <= k < n`) with minimum ratio `1.0000398` (0 violations).

Independently checked in `swarm6/gate/acevedo-gtz/GATE.md`:
- Source text `arXiv:2612.26932v1` (Section 3.2 p. 20, Theorems 3.30 and 3.31 pp. 22-23, Table 2 p. 23) verified verbatim; overlap search over 2,292 extracted lines confirmed neither Theorem 1 nor Proposition 2 appears in the paper.
- Exact rational arithmetic (`fractions.Fraction`) on tight cases `p = k, s = n - k, q = (n - k)/(n - 1)`: `(4, 2)` (`n-1-M_11 = 2/3, n-1-M_22 = 2, D = 0`), `(6, 3)` (`6/5, 3, 0`), `(7, 3)` (`1, 4, 0`), `(8, 3)` (`6/7, 5, 0`), `(8, 4)` (`12/7, 4, 0`), `(9, 3)` (`3/4, 6, 0`), `(10, 4)` (`4/3, 6, 0`).
- 500 random swap-branch instances (`n in [3, 11]`, `1 <= k < n`): max `|lambda_max(B' B'^T) - lambda_max(M)| = 2.220e-15`, max `|det((n-1)I_2 - M) - ((n-p)(n-s) - (n-1)pq)| = 7.105e-14`, 0 violations.
- Edge cases `k = 1` and `k = n - 1` (`n in {3, 5, 8}`): all passed with `D >= 0`.
- Singular `A_S` counterexample `U = span{e_1 - e_3, e_2 - e_3, e_4 + e_5}` in `R^6`: verified `dim(U intersect E_{1,2,3}) = 2`, all 6 invertible 3-subsets give `rank(A_{S'}^{-1} A_{T'}) = 2`, and best `lambda_min(A_J A_J^T) = 1/3 >= 1/6`.

## 5. What remains open

Conjecture 3.24 itself remains open in full. The smallest open cases are `(8, 3)` (dual `(8, 5)`) and `(8, 4)`. Closing the gap from `sqrt(5/56) approx 0.298807` to `1/sqrt(8) approx 0.353553` for `(8, 3)` (and from `1/sqrt(14) approx 0.267261` to `1/sqrt(8)` for `(8, 4)`) remains an open problem.
