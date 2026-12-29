# Release notes: v53.232

Date: 29 December 2026, 23:48 UTC

Problem 296 (`part`, `q-fin.RM / math.ST`, Sig 4/5): `ffhr-shortest-prediction-interval`.
Source: T. Fissler, R. Frongillo, J. Hlavinova, and B. Rudloff, "Forecast evaluation of quantiles, prediction intervals, and other set-valued functionals", Electron. J. Statist. 15(1), 1034-1084 (2021), `doi:10.1214/21-EJS1808`, `arXiv:1910.07912v2` (Section 4.4, Remark 4.17, p. 27).

- Theorem 1 (unconditional exhaustive non-elicitability): for every `alpha in (0, 1)`, the shortest `alpha`-prediction interval functional `SI_alpha` is not exhaustively elicitable (with `M`-finite scores) on `M_+^{C^infty}` (strictly positive, bounded, `C^infty` Lebesgue densities with all moments finite), `M_{inc,cont}`, or `M_{alpha,inc}`. The proof pairs a `C^infty` flat-topped symmetric density `f(x) = c exp(-h(|x| - R))` with a matched Gaussian witness `G = N(0, sigma^2)` having `SI_alpha(G) = {[-L/2, L/2]} proper-subset SI_alpha(F) = {[a, a + L] : a in [-R, R - L]}`, and applies selective `CxLS*` on `M_{cont}` (Proposition 2(a); Brehmer and Gneiting 2021, Proposition 3.4(ii), p. 1999) with Theorem 3.5 of Fissler et al. (2021).
- Theorem 2 (expected-`C^2` selective non-elicitability): for every `alpha in (0, 1)`, there is no expected-`C^2` strictly `M`-consistent selective scoring function for `SI_alpha` on `M_+^{C^infty}`, `M_{inc,cont}`, or `M_{alpha,inc}`. This assumes only that the expected score `(a, b) -> S_bar(a, b; F)` is `C^2` on `U_o = {(a, b) : a < b}` (not pointwise differentiability of `S(a, b; y)`), proved via `C^2` regularity of the directional derivative `L(a, b)[h]`, local invariance of `SI_alpha(F_t) = {(a_0, b_0)}`, `C^1` regularity from an invertible `2 x 2` smooth matrix `M(a, b)`, Clairaut cancellation over `(int_a^b h, h(a), h(b), h'(a), h'(b))`, and a strict consistency contradiction.
- Propositions 1 and 2: `M_{1/2,inc}` is not closed under convex combinations (exact rational counterexample), the `F_0` in Theorem 4.16(i) violates (4.1) for every `alpha in (0, 1)`, and `len(SI_alpha(F_lambda))` is right-continuous at `lambda = 0+` on `M_{alpha,inc} cap M_{cont}`.
- Propositions 3 and 4: records the symmetric strictly unimodal positive subclass `M_{sym,uni}` with necessity of strict unimodality demonstrated by the exact Winkler score gap `(1 - alpha)/(8 c) = I_tail/2 = 0.844681995193463 > 0`, and fiber-wise elicitability of `b = Gamma_alpha(F)(a)` for fixed `a in R` without moment assumptions (credited to Fissler et al. 2021, Appendix A, Proposition A.1(ii) and Remark A.2, p. 36).
- Open remainder: unrestricted selective non-elicitability of `SI_alpha` on `M_{alpha,inc}` and `M_+^{C^infty}` for arbitrary measurable (non-expected-`C^2`) scoring functions remains open.
- Verification: independently audited in `swarm6/gate/ffhr-shortest-interval/GATE.md` (verdict `PASS`, 30 December 2026) and recorded in `verification/ledger/` as `V-11343`. No Lean 4 formalisation yet.
- Counts: 285 entries = 282 solved open problems (194 in full, 88 in part) + 2 earlier + 1 withdrawn; 28 disagreements unchanged.

Links:
- [Problem 296 page](https://sebthedoc.github.io/the-price-of-being-right/solved/ffhr-shortest-prediction-interval.html)
- [PROOF.md](../proofs/open-problems-solved/ffhr-shortest-prediction-interval/PROOF.md)
- [README.md](../proofs/open-problems-solved/ffhr-shortest-prediction-interval/README.md)
