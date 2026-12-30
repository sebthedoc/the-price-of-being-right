> Priority note (30 December 2026). Answered earlier by others: The full Conjecture 6.6 has an earlier Lean proof in an unmerged pull request, https://github.com/the-omega-institute/trureturing/pull/46298 (opened 21 December 2026; still open on 30 December), and a public repository, https://github.com/mihai14feb/mira-albanes-remark-6-7, also states a Lean proof of it (added 24 December 2026). We compiled neither. Our partial families (29 December 2026) came later.

# Mira-Albanes (2026): Real-rootedness of the tanh matching polynomial (Problem 277)

Status: solved in part (`part`), independently audited in `swarm6/gate/mira-albanes/GATE.md` (verdict `PARTIAL`, 29 December 2026; ledger `V-11324`). No Lean 4 formalisation yet.

Source: Jhon Jader Mira-Albanes, "On matching polynomials and matching matrices of graphs", `arXiv:2612.29742v1` (`math.CO`, submitted 17 Dec 2026), Section 6, Conjecture 6.6, p. 24.

## What is proved

1. Family 1 (graphs where every even cycle has a private edge, including all unicyclic graphs and all cacti): explicit unit-modulus Hermitian matrix `H` with `det(x I_n - H) = A_bar(G; x, -1)`. Since `H` is Hermitian, all roots are real.
2. Family 2 (all complete graphs `K_n`): exponential generating function `e^{xt} cos(t)` gives `A_bar(K_n; x, -1) = Re((x + i)^n)` with all `n` distinct real roots `cot((2j - 1) pi / (2n))`, `j = 1, ..., n`.
3. Family 3 (all complete bipartite graphs `K_{a,b}`): bivariate EGF `e^{x(u+v)} cos^2(sqrt(uv))` expresses `A_bar(K_{a,b}; x, -1) = x^{b-a} q(x^2)` by applying the `LP^+` multiplier sequence from `cosh^2(sqrt(z))` to the reversed Laguerre polynomial; Polya-Schur and Descartes' rule show all roots are real for all `a, b >= 0`.
4. `C_4` Branden sum-of-squares identities for `Delta_{12} P` and `Delta_{13} P`, plus the `C_4` observation on the multivariate version of Remark 6.7 (no real skew-symmetric matrix with uniform edge magnitudes reproduces the multivariate vertex-weighted polynomial).

Supporting computational evidence (not independently re-run in the gate audit): 0 counterexamples across 58 named graphs and 10,856 random connected graphs on 8 to 11 vertices (plus structured families and L-BFGS-B adversarial stability checks).

## Note on gate audit

The minor odd-cycle phrasing note from `GATE.md` (writing `(-1)^{invo_lambda(C)} (i^k + (-i)^k) = 0`) is applied cleanly in [`PROOF.md`](PROOF.md).
