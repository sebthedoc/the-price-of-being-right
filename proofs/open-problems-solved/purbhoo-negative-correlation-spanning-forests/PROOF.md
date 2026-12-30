> Priority note (30 December 2026). Answered earlier by others: J. Leake and A. Li, arXiv:2611.05228v1 (3 November 2026), Theorem 27, prove the constant 4/3 for random forests of any finite graph with any positive edge weights (Theorem 7 is the uniform case), which covers our bound, and I. Bolívar Centeno, doi:10.5281/zenodo.25341014 (17 December 2026), proves the smaller constant 76/75 for all edge weights and any two distinct edges. Our result (29 December 2026) came later and is weaker than the latter. It is not counted as solved here.

# Negative correlation bound Theta = 4/3 for uniform random spanning forests

Problem 283 (`part`, `math.PR` / `math.CO`, Sig 5/5).

Source: Kevin Purbhoo, "Negative correlation for spanning forests", `arXiv:2612.21051v1` (`math.PR`, `math.CO`, submitted 13 December 2026), Conjecture 1.1, p. 1.

Status: answered earlier by others, not counted as solved. Proves an unconditional `Theta = 4/3` correlation bound for all finite graphs (loops and parallel edges allowed), every pair of distinct edges, and all non-negative edge weights. Conjecture 1.1 itself (`Theta = 1` for all non-adjacent edge pairs) remains open. The companion repository has a partial Lean formalisation (the finite certificates and the last inequality step, not the theorem for graphs).

## 1. Original conjecture

Let `G` be a finite graph (loops and parallel edges allowed), and let

`F_0(G; y) = sum_{K in F_0(G)} prod_{e in E(K)} y_e`

be its spanning forest generating polynomial in edge variables `y = (y_e)_{e in E(G)}`. For distinct edges `e, f in E(G)`, define

`Delta_{ef} F_0(G; y) := partial_{y_e} F_0(G; y) * partial_{y_f} F_0(G; y) - F_0(G; y) * partial_{y_e} partial_{y_f} F_0(G; y)`.

Conjecture 1.1 (`arXiv:2612.21051v1`, p. 1) asserts that `Delta_{ef} F_0(G; y) >= 0` for all `y >= 0`.

Prior proved bounds:
- Branden and Huh (2020): `Theta = 2`, i.e., `2 * partial_{y_e} F_0 * partial_{y_f} F_0 >= F_0 * partial_{y_e} partial_{y_f} F_0`.
- Purbhoo (`arXiv:2612.21051v1`, Theorem 1.2): exact `Theta = 1` for adjacent (and parallel) edges `e, f`.
- Purbhoo (`arXiv:2612.21051v1`, Theorem 1.3 / Example 8.1): `Theta` approx `1.6952` for non-adjacent edges.

## 2. Main theorem

For every finite graph `G` (loops and parallel edges allowed), every pair of distinct edges `e, f in E(G)`, and all `y >= 0`:

`(4/3) * partial_{y_e} F_0(G; y) * partial_{y_f} F_0(G; y) >= F_0(G; y) * partial_{y_e} partial_{y_f} F_0(G; y)`.

In particular, for a uniform random spanning forest `K` of `G` (taking all `y_g = 1`),

`P[e in K and f in K] <= (4/3) * P[e in K] * P[f in K]`.

## 3. Proof via Purbhoo's framework

Edge cases:
- If either `e` or `f` is a loop, it appears in no spanning forest, so `partial_{y_e} F_0 = 0` or `partial_{y_f} F_0 = 0`, and the inequality reduces to `0 >= 0`.
- If `e` and `f` are adjacent or parallel, Purbhoo's Theorem 1.2 (`thm:adjacent`) gives `Theta = 1 <= 4/3`.

Now suppose `e = {1, 2}` and `f = {3, 4}` are non-adjacent edges on the vertex subset `S = {1, 2, 3, 4}`, and let `Hbar = G \ {e, f}` be obtained by deleting `e` and `f`.

By Purbhoo's Theorem 4.2 (`thm:matrix-forest`), for any `4 x 4` matrix `A(z)`,

`F_{02}(Hbar; A(z); y) = sum_pi det(I + A(z)[pi]) * F_pi(Hbar; y)`,

where the sum runs over all 15 set partitions `pi` of `S = {1, 2, 3, 4}`, and `A[pi]_{alpha, beta} = sum_{a in alpha} sum_{b in beta} A_{ab}`.

By Form (5.1) (`eq:Aform`) and Lemma 5.1 (`lem:forest-stable`), whenever `A(z) = sum_{i=1}^m z_i B_i` with each `B_i` rank-one positive-semidefinite Hermitian, the polynomial `F_{02}(Hbar; A(z); y)` is multiaffine, stable in `z`, and has non-negative real coefficients for all `y >= 0`.

By Lemma 6.1 (`lem:strategy`) and Lemma 8.1 (`lem:approximate`), if `Psi` preserves stability on `R^{MA}[z] intersect R_{>=0}[z] intersect R[z]_{<=4}` into `R[y_e, y_f]` (condition (II)) and there exists `theta = (theta_{ef}, theta_e, theta_f, theta_{empty}) in R_+^4` with `theta_{ef}, theta_{empty} <= 1` and `theta_e, theta_f >= 1` such that

`Psi det(I + A(z)[pi]) <=_{ef} theta * F_0(H/pi; y_e, y_f)`

for all 15 set partitions `pi` (condition (I')), meaning `a >= theta_{ef} a'`, `b <= theta_e b'`, `c <= theta_f c'`, `d >= theta_{empty} d'` for coefficients `(a, b, c, d)` of `(y_e y_f, y_e, y_f, 1)`, then

`Theta * partial_{y_e} F_0(G; y) * partial_{y_f} F_0(G; y) >= F_0(G; y) * partial_{y_e} partial_{y_f} F_0(G; y)`

with `Theta = (theta_e * theta_f) / (theta_{ef} * theta_{empty})`.

We give two independent exact rational certificates satisfying Form (5.1), condition (II), and condition (I'), both giving `Theta = 4/3`.

### Certificate 1 (zero auxiliary variables, `theta = (3/4, 1, 1, 1)`)

Take `m = 0` auxiliary variables, `b_e = b_f = 1/2`, and

`A(z_e, z_f) = z_e B_1 + z_f B_2`,

where
- `B_1 = (1/2) (e_1 - e_2)(e_1 - e_2)^T`,
- `B_2 = (1/2) (e_3 - e_4)(e_3 - e_4)^T`,

and let `Psi : R[z_e, z_f] -> R[y_e, y_f]` be the identity (variable renaming `z_e -> y_e, z_f -> y_f`).

1. Form (5.1): Both `B_1` and `B_2` are real symmetric, rank-one, positive-semidefinite matrices (and trace-1, corresponding to unit vectors `v_1 = (1/sqrt(2), -1/sqrt(2), 0, 0)^T` and `v_2 = (0, 0, 1/sqrt(2), -1/sqrt(2))^T`).
2. Condition (II): Variable renaming preserves stability trivially on all of `C[z_e, z_f]`.
3. Condition (I'): For any set partition `pi` of `S`, let `u_pi = P_pi(e_1 - e_2)` and `v_pi = P_pi(e_3 - e_4)`, where `P_pi` sums coordinates within each block of `pi`. Then

   `det(I + A[pi]) = 1 + (||u_pi||^2 / 2) y_e + (||v_pi||^2 / 2) y_f + ((||u_pi||^2 ||v_pi||^2 - (u_pi^T v_pi)^2) / 4) y_e y_f`.

   - Constant term: `1`, matching `F_0(H/pi)` on all 15 partitions.
   - Coefficient of `y_e`: `||u_pi||^2 / 2` is `0` when `1 ~_pi 2` and `1` otherwise, matching `F_0(H/pi)` on all 15 partitions.
   - Coefficient of `y_f`: `||v_pi||^2 / 2` is `0` when `3 ~_pi 4` and `1` otherwise, matching `F_0(H/pi)` on all 15 partitions.
   - Coefficient of `y_e y_f`: when `1 !~_pi 2` and `3 !~_pi 4`, `||u_pi||^2 = ||v_pi||^2 = 2` and `|u_pi^T v_pi|` is `0`, `1`, or `2` depending on whether `{b(1), b(2)}` and `{b(3), b(4)}` share `0`, `1`, or `2` blocks, giving `y_e y_f` coefficient `1`, `3/4`, or `0`, respectively.

   Thus Certificate 1 agrees identically with `F_0(H/pi; y_e, y_f)` on 11 of the 15 partitions (`{1234}`, `{12,34}`, `{12,3,4}`, `{123,4}`, `{124,3}`, `{1,2,34}`, `{1,234}`, `{134,2}`, `{13,24}`, `{14,23}`, `{1,2,3,4}`), and on the remaining 4 single-shared-block partitions (`{1,23,4}`, `{1,24,3}`, `{13,2,4}`, `{14,2,3}`) gives `1 + y_e + y_f + (3/4) y_e y_f` versus `1 + y_e + y_f + y_e y_f`.

   Therefore `det(I + A[pi]) <=_{ef} (3/4, 1, 1, 1) * F_0(H/pi; y_e, y_f)` for all 15 partitions, and Lemma 8.1 gives

   `Theta = (1 * 1) / ((3/4) * 1) = 4/3`.

### Certificate 2 (two auxiliary variables, `theta = (1, 1, 1, 3/4)`)

For `t in [0, 1]`, define

`A(z_e, z_f, z_1, z_2, z_3) = z_e B_e + z_f B_f + z_1 v_1 v_1^T + z_2 (t e_2 e_2^T) + z_3 ((1 - t) e_3 e_3^T)`,

with `B_e = (e_1 - e_2)(e_1 - e_2)^T`, `B_f = (e_3 - e_4)(e_3 - e_4)^T`, `v_1 = (0, 1, 1, 0)^T`, and define

`Psi(P) = (1/4) * (partial_{z_1} P)|_{z_e = y_e, z_f = y_f, z_2 = 1, z_3 = 1}`.

All active coefficient matrices are real symmetric, rank-one, and positive-semidefinite (omitting `z_2` at `t = 0` and `z_3` at `t = 1`). Partial differentiation with respect to `z_1`, evaluation at non-negative real constants `z_2 = z_3 = 1`, positive scaling by `1/4`, and variable renaming all preserve stability, so condition (II) holds unconditionally. Exact rational verification in `verify_four_thirds.py` confirms condition (I') with `theta = (1, 1, 1, 3/4)` for `t = 0` and `t = 1/2` (and `t = 1` follows by `e <-> f` symmetry), giving `Theta = (1 * 1) / (1 * (3/4)) = 4/3`.

## 4. Why Purbhoo obtained 1.6952 instead of 4/3

In Section 8, Example 8.1 (`ex:m2`, lines 2070-2131 of `ForestStable.tex`), Purbhoo fixed `b_e = b_f = 1` with `m = 2` auxiliary unit vectors and optimized a degree-4 Lorentzian symbol for `psi`. He did not test the zero-auxiliary-variable case (`m = 0`, `Psi = id`, `b_e = b_f = 1/2`), which directly yields `Theta = 4/3`.

## 5. What remains open

Conjecture 1.1 (`Theta = 1` negative correlation for all non-adjacent edge pairs and all `y >= 0`) remains open. In experiments, pure partial-derivative-and-evaluation maps with rank-one-plus-PSD-constant matrices hit a barrier at `Theta = 4/3`.

## 6. Verification

- `verify_four_thirds.py`: exact rational (`fractions.Fraction`) check of Certificate 1 and Certificate 2 (`t = 0` and `t = 1/2`) on all 15 set partitions of `{1, 2, 3, 4}`, confirming condition (I'), `bc >= ad`, and `Theta = 4/3`. Exits 0.
- Independently audited in `swarm6/gate/purbhoo-forests/GATE.md` (verdict `PASS`, 29 December 2026) and recorded in `verification/ledger/` as `V-11330`:
  - Verbatim audit of `ForestStable.tex` (Theorem 4.2, Form 5.1, Lemma 5.1, Proposition 5.2, Corollary 5.3, Lemma 6.1, Theorem 1.2, Lemma 8.1, Example 8.1).
  - Independent exact matrix-determinant `Phi_{Hbar}` cross-check of Theorem 4.2 on `C_4`, extreme-weighted `C_4`, `K_4`, weighted `K_4` with parallel edges and loops, bridge/parallel copy graph, `P_4`, heavy 2-edge cut, `K_{2,4}`, `K_{3,3}`, and `K_5`.
  - Independent brute-force spanning forest enumeration on all 10 named graphs and 500 random weighted graphs (4 to 6 vertices, loops and parallel edges allowed, weights spanning 6 orders of magnitude).
- The companion repository has a partial Lean formalisation (the finite certificates and the last inequality step, not the theorem for graphs). Certificate 1 is directly suited for Lean 4 formalisation once Theorem 4.2 and Lemma 5.1 are formalized.
