# Release notes: v53.210

Date: 29 December 2026

New open problem 274 (solved in part; `math.OC`, Sig 5/5): David Krieg (2026), in arXiv:2611.37642v1 (submitted 27 Nov 2026), Section 1, Conjecture 1.4, p. 3.

- Theorem 1 (Gaussian two-point lower bound for `l_p` balls under `Lambda^{all}`): replaces Krieg's uniform-times-scale prior (which stalls at `1/n`) with an isotropic Gaussian pair `P_1 = N(0, alpha^2 I_d)`, `P_2 = N(0, alpha^2 (1+delta)^2 I_d)` at `delta = 1/(2 sqrt(n))`. Proves uniform `e_n^{ran}(||.||_p, B_p^d, Lambda^{all}) >= c / sqrt(n)` for `1 <= p <= 2, n >= n_0, d >= 4n`, explicit `1/(600 sqrt(n))` for `p = 2, n >= 20, d >= 2n`, and `c_p / sqrt(n)` for every fixed `p > 2, n >= n_0(p), d >= 4n`.
- Corollary 2 (optimization of `S` via Lemma 2.5): any convex symmetric class `F` containing a `lambda`-scaled `8n`-dim `l_p`-ball (or `4n`-dim Euclidean ball for `p = 2, n >= 10`) satisfies the matching `n^{-1/2}` lower bound (`lambda / (1200 sqrt(2n))` for `p = 2`).
- Still open: general Conjecture 1.4 for arbitrary convex symmetric classes via Bernstein widths (and uniform constants as `p -> inf`, noting the `B_inf^d` Dvoretzky-dimension obstruction).
- Context: classical linear sketching and statistical testing lower bounds already establish `Omega(n^{-1/2})` error bounds for `l_2` and `l_p` norm estimation; this result is a verified specialization contrasting Krieg's uniform-times-scale prior against the isotropic Gaussian pair.
- Verification: independently audited in `swarm6/gate/krieg-bernstein/GATE.md` (verdict `PARTIAL`, 29 December 2026) and recorded in `verification/ledger/` as `V-11321`. Four minor non-fatal notation/algebra fixes from `GATE.md` (`a_y / alpha` and `W_y`, exact KL derivative `-t^2(5 + 6t + 2t^2)/(1+t)^3 <= 0`, retaining `(1 + delta)` in Case 1 `alpha`, and one-sided `(X - EX)_+` for `C_0 = 2`) are applied cleanly in `PROOF.md`. No Lean 4 formalisation yet.
- Counts: 260 solved open problems (191 in full, 69 in part).

Links:
- [Problem 274 page](https://sebthedoc.github.io/the-price-of-being-right/solved/krieg-bernstein-width-randomized-opt.html)
- [PROOF.md](../proofs/open-problems-solved/krieg-bernstein-width-randomized-opt/PROOF.md)
- [README.md](../proofs/open-problems-solved/krieg-bernstein-width-randomized-opt/README.md)
