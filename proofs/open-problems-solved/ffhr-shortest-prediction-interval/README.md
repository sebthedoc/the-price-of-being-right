# Problem 296: Fissler-Frongillo-Hlavinova-Rudloff shortest prediction interval (exhaustive and expected-C^2 selective non-elicitability)

- Status: solved in part (`part`, `q-fin.RM / math.ST`, Sig 4/5)
- Source: T. Fissler, R. Frongillo, J. Hlavinova, and B. Rudloff, "Forecast evaluation of quantiles, prediction intervals, and other set-valued functionals", Electron. J. Statist. 15(1), 1034-1084 (2021), `doi:10.1214/21-EJS1808`, `arXiv:1910.07912v2` (Section 4.4, Remark 4.17, p. 27)
- Edition: `v53.232`
- Verification: independently audited in `swarm6/gate/ffhr-shortest-interval/GATE.md` (verdict `PASS`, 30 December 2026; ledger `V-11343`). No Lean 4 formalisation yet.

## Files

- `PROOF.md`: complete statement of Remark 4.17 and literature audit through 30 December 2026 (including Brehmer and Gneiting 2021, `arXiv:2007.05709v2`), structural properties of `M_{alpha,inc}` (Propositions 1 and 2), unconditional exhaustive non-elicitability (Theorem 1), expected-`C^2` selective non-elicitability (Theorem 2), auxiliary positive subclass and fiber-wise elicitability results (Propositions 3 and 4), and pure-stdlib numerical and exact rational verification summary.

## Summary

Remark 4.17 of Fissler, Frongillo, Hlavinova, and Rudloff (2021) asks whether the shortest `alpha`-prediction interval functional `SI_alpha` is elicitable on `M_{alpha,inc}` (and compares with Brehmer and Gneiting 2021, who leave open elicitability on classes of distributions with strictly positive Lebesgue densities). For all `alpha in (0, 1)`, let `M_+^{C^infty}` be the convex class of Borel probability distributions on `R` with strictly positive, bounded, `C^infty` Lebesgue density and all moments finite, so `M_+^{C^infty} subset M_{inc,cont} subset M_{alpha,inc}`.

- Theorem 1 (unconditional exhaustive non-elicitability): for every `alpha in (0, 1)`, `SI_alpha` is not exhaustively elicitable (with `M`-finite scores) on `M_+^{C^infty}`, `M_{inc,cont}`, or `M_{alpha,inc}`. The proof combines the `C^infty` flat-topped symmetric density `f(x) = c exp(-h(|x| - R))` (with `h(t) = t exp(-1/t) 1{t > 0}`, `R = I_tail (1 + alpha) / (1 - alpha)`, and `SI_alpha(F) = {[a, a + L] : a in [-R, R - L]}`), a matched Gaussian witness `G = N(0, sigma^2)` with `SI_alpha(G) = {[-L/2, L/2]} proper-subset SI_alpha(F)`, selective `CxLS*` on `M_{cont}` (Proposition 2(a); Brehmer and Gneiting 2021, Proposition 3.4(ii), p. 1999), and Theorem 3.5 of Fissler et al. (2021).
- Theorem 2 (expected-`C^2` selective non-elicitability): for every `alpha in (0, 1)`, there is no expected-`C^2` strictly `M`-consistent selective scoring function for `SI_alpha` on `M_+^{C^infty}`, `M_{inc,cont}`, or `M_{alpha,inc}` (requiring only that expected score `(a, b) -> S_bar(a, b; F)` is `C^2` on `U_o = {(a, b) : a < b}`, not pointwise differentiability of `S(a, b; y)`). The proof establishes `C^2` regularity of the directional derivative `L(a, b)[h]`, local invariance of `SI_alpha(F_t) = {(a_0, b_0)}` under smooth perturbations in `V_0`, `C^1` regularity via an invertible `2 x 2` test-function matrix `M(a, b)`, Clairaut cancellation over the five linearly independent functionals `(int_a^b h, h(a), h(b), h'(a), h'(b))`, and a strict consistency contradiction.
- Propositions 1 and 2 show that `M_{1/2,inc}` is not convex (exact rational counterexample), that the `F_0` in Theorem 4.16(i) violates (4.1) for every `alpha in (0, 1)`, and that `len(SI_alpha(F_lambda))` is right-continuous at `lambda = 0+` on `M_{alpha,inc} cap M_{cont}`.
- Propositions 3 and 4 record the symmetric strictly unimodal positive subclass `M_{sym,uni}` (with strict unimodality necessity via the flat-topped symmetric density `F` of Theorem 1 and exact Winkler score gap `(1 - alpha)/(8 c) = I_tail/2 = 0.844681995193463 > 0`) and fiber-wise elicitability of `b = Gamma_alpha(F)(a)` for fixed `a in R` (already proved in Proposition A.1(ii) and Remark A.2 of Fissler et al. 2021, p. 36).

Unrestricted selective non-elicitability of `SI_alpha` on `M_{alpha,inc}` and `M_+^{C^infty}` for arbitrary measurable (non-expected-`C^2`) scoring functions remains open.
