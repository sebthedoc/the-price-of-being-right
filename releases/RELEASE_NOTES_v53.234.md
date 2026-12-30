# Release notes: v53.234

Date: 30 December 2026, 00:08 UTC

## Summary

Edition v53.234 adds Problem 298 (`b-conjecture-hereditary-convexity`, status `part`, `math.PR / math.MG`, Sig 5/5): a disproof of hereditary convexity for even `C^2` log-concave measures (Question 15, label `q:ce`, of Cordero-Erausquin and Eskenazis, `arXiv:2506.16941v1`, p. 24; cited as Question 16 in Armeniakos and Ulivelli, `arXiv:2602.23350v2`, p. 3), even modulo `GL_n(R)`.

- Theorem 1 (Ball's 1-body obstruction): For `n >= 2`, if an even log-concave probability measure `mu` on `R^n` with `C^2` density `f(x) = exp(-W(x))` is hereditarily convex (Definition 8, eq. (59) of `arXiv:2506.16941v1`), then Ball's 1-body `K_1(f) = {u in R^n : int_0^inf exp(-W(t u)) dt >= 1}` must be a Euclidean ball centered at the origin. Modulo `GL_n(R)`, `K_1(f)` must be an origin-centered ellipsoid.
- Corollary 2 (explicit disproof even modulo `GL_2(R)`): `W(x, y) = (eps/2)(x^2 + y^2) + x^p + y^p` fails hereditary convexity for every even `p >= 4`, every `eps >= 0`, and every `S in GL_2(R)`, including the restricted conditioned-measure version `d eta = mu(K)^(-1) 1_K d mu` on compact origin-symmetric `C^inf_+` convex bodies `K`.
- Exact rational line-limit witnesses (`eps = 0`, `m = 1/2`, `psi(x, y) = 2 y^2 - x y`): for `p = 6`, `LHS = 254/13`, `RHS = 3364/169`, `RHS - LHS = 62/169 > 0`; for `p = 8`, `LHS = 5102/257`, `RHS = 1331716/66049`, `RHS - LHS = 20502/66049 > 0`.
- Smooth, full-support, strictly log-concave witness: `W(x, y) = (1/200)(x^2 + y^2) + x^6 + y^6`, `Psi(x, y) = 5000(y - x/2)^2 + (1/200)(x^2 + y^2)`, `psi(x, y) = 2 y^2 - x y` gives `LHS = 19.53448039240312`, `RHS = 19.79244098949548`, `RHS - LHS = +0.25796059709236 > 0` on 64x48 `[0, 3.0] x [-11, 11]` (converged 96x72 and 120x96 value `+0.2579605970924689958... > 0`).
- Compact `C^inf_+` ellipse witness: `K = {(x/50)^2 + ((y - x/2)/0.005)^2 <= 1}` gives `RHS - LHS = +0.261158786514765 > 0`.
- Scope note: this disproves hereditary convexity and does not disprove the original `(B)`-conjecture itself (listed as open in dimensions `n >= 3` in the report; the independent gate audit notes OpenAI's 23 September 2026 preprint and Lean 4 formalization Family 091, `github.com/openai/math`, deriving the scalar-dilation `(B)`-conjecture via Saroglou's transfer theorem without touching hereditary convexity).

## Verification and Counts

- Independent gate audit: `swarm6/gate/b-conjecture-2004/GATE.md` (verdict `PASS`, ledger `V-11345`).
- Updated counts: 287 entries = 284 solved (194 whole, 90 part) + 2 earlier + 1 withdrawn; 28 disagreements unchanged.

## Links

- [Problem 298 page](https://sebthedoc.github.io/the-price-of-being-right/solved/b-conjecture-hereditary-convexity.html)
- [PROOF.md](../proofs/open-problems-solved/b-conjecture-hereditary-convexity/PROOF.md)
- [README.md](../proofs/open-problems-solved/b-conjecture-hereditary-convexity/README.md)

Correction (30 December 2026): Question 15 was answered earlier by Zhen Wang (doi:10.5281/zenodo.25739671).
