# b-conjecture-hereditary-convexity

> Correction, 30 December 2026. Question 15 was answered earlier by others: Zhen Wang, "A smooth counterexample to hereditary convexity of even log-concave measures", Zenodo, doi:10.5281/zenodo.25739671, 29 December 2026, posted about 19 hours before our release. Further results here, for which the gate found no earlier source: the necessary condition through Ball's 1-body, the failure for every linear image, and the violation by conditioned measures on convex sets. That search (arXiv, Zenodo, DataCite, GitHub, web) did not cover MathSciNet, zbMATH, journal sites or citation databases.

Disproof of hereditary convexity for even C^2 log-concave measures (Question 15, label `q:ce`, of Cordero-Erausquin and Eskenazis, arXiv:2506.16941v1; cited as Question 16 in Armeniakos and Ulivelli, arXiv:2602.23350v2), even modulo GL_n(R), via Ball's 1-body ellipsoid obstruction.

- Problem number: 298 (`part`, `math.PR / math.MG`, Sig 5/5)
- Edition: `v53.234` (30 December 2026, 00:08 UTC)
- Audit: `swarm6/gate/b-conjecture-2004/GATE.md` (verdict `PASS`, ledger `V-11345`)
- Formalization status: analytic proof audited line by line, exact Python `fractions.Fraction` identities, and 60-digit `mpmath` Gauss-Legendre quadrature cross-check; Lean 4 formalisation in `BConj.lean`, statements in `STATEMENT.md`.

Lean 4 with Mathlib v4.36.0 checks the following. Let n >= 2 and let W be an even convex C^2 potential on R^n with exp(-W) integrable and first and second derivatives polynomially bounded. If the probability measure proportional to exp(-W) is hereditarily convex in the sense of Definition 8 of arXiv:2506.16941v1 (it is enough to test smooth positive densities, or only the measure conditioned on origin-centred ellipsoids), then Ball's 1-body of exp(-W) is a Euclidean ball. Consequently, for every even p >= 4, eps >= 0, n >= 2 and S in GL_n(R), the image under S of the measure proportional to exp(-eps|x|^2/2 - sum x_i^p) is not hereditarily convex. This gives a further negative answer to Question 15 of that paper; the first we know of is Zhen Wang's preprint of 29 December 2026 (doi:10.5281/zenodo.25739671).

Not formalised: the slab version of the conditioned-measure argument, that the ellipsoids are smooth convex bodies, all numerical and rational witnesses, that any measure is hereditarily convex, and the comparison with the (B)-conjecture and dimensional Brunn-Minkowski. Nothing is said about the (B)-conjecture.

## Result

- Theorem 1 (necessary condition): For `n >= 2`, if an even log-concave probability measure `mu` on `R^n` with `C^2` density `f(x) = exp(-W(x))` is hereditarily convex in the sense of Definition 8, eq. (59) of arXiv:2506.16941v1 (eq. (4) of arXiv:2602.23350v2), then Ball's 1-body `K_1(f) = {u in R^n : int_0^inf exp(-W(t u)) dt >= 1}` must be a Euclidean ball centered at the origin. Consequently, `S_# mu` is hereditarily convex for some `S in GL_n(R)` only if `K_1(f)` is an origin-centered ellipsoid.
- Corollary 2 (explicit disproof even modulo `GL_2(R)`): For every even integer `p >= 4` and every `eps >= 0`, the `D_4`-symmetric even `C^inf` strictly log-concave potential `W(x, y) = (eps/2)(x^2 + y^2) + x^p + y^p` fails hereditary convexity for every `S in GL_2(R)`. The same limit argument (PROOF.md has the slab paragraph; the ellipsoid proof is in the companion repository and in `BConj.lean`) also refutes the restricted conditioned-measure version `d eta = mu(K)^(-1) 1_K d mu` on compact origin-symmetric `C^inf_+` convex bodies `K` noted in arXiv:2602.23350v2.
- Exact rational witnesses (degenerate line limit `eps = 0`, `m = 1/2`, `psi(x, y) = 2 y^2 - x y`): for `p = 6`, `LHS = 254/13`, `RHS = 3364/169`, `RHS - LHS = 62/169 > 0`; for `p = 8`, `LHS = 5102/257`, `RHS = 1331716/66049`, `RHS - LHS = 20502/66049 > 0`.
- Smooth, full-support, strictly log-concave witness: for `W(x, y) = (1/200)(x^2 + y^2) + x^6 + y^6`, `Psi(x, y) = 5000(y - x/2)^2 + (1/200)(x^2 + y^2)`, and `psi(x, y) = 2 y^2 - x y`, independent 60-digit `mpmath` quadrature gives `LHS = 19.53448039240312`, `RHS = 19.79244098949548`, and `RHS - LHS = +0.25796059709236 > 0` on 64x48 `[0, 3.0] x [-11, 11]` (converged 96x72 and 120x96 value `+0.2579605970924689958... > 0`).
- Compact `C^inf_+` ellipse witness: `d eta = mu(K)^(-1) 1_K d mu` on `K = {(x/50)^2 + ((y - x/2)/0.005)^2 <= 1}` gives `RHS - LHS = +0.261158786514765 > 0`.

## Scope and Prior Work

- Question 15 was answered earlier by others: Zhen Wang, "A smooth counterexample to hereditary convexity of even log-concave measures", Zenodo, doi:10.5281/zenodo.25739671, 29 December 2026, posted about 19 hours before our release. It is listed here as answered earlier by others.
- Further results here, for which the gate found no earlier source: the necessary condition through Ball's 1-body, the failure for every linear image, and the violation by conditioned measures on convex sets. That search (arXiv, Zenodo, DataCite, GitHub, web) did not cover MathSciNet, zbMATH, journal sites or citation databases.
- The original `(B)`-conjecture itself is not refuted by this result and remains distinct from hereditary convexity (note that the report treats the original `(B)`-conjecture as open in dimensions `n >= 3`, while the independent gate audit notes OpenAI's 23 September 2026 preprint and Lean 4 formalization "The logarithmic Brunn-Minkowski conjecture", `github.com/openai/math`, Family 091, `LogBrunnMinkowski.lean`, mentioned on p. 5 of arXiv:2611.08283v1 and extended in arXiv:2610.10152v2, which derives the scalar-dilation `(B)`-conjecture via Saroglou's transfer theorem without touching hereditary convexity).

## What Remains Open

- The strong dimensional Brunn-Minkowski condition (eq. (3) of arXiv:2602.23350v2) for general even log-concave measures in `n >= 3`.
- Whether a gauge-adapted weakening of hereditary convexity holds for general even log-concave measures.

## Files

- `PROOF.md`: public copy of the audited report (sanitized of temporary workspace path and annotated with the gate's citation-numbering and September 2026 literature context notes; audited source `.rct-incoming/hunter-m5-b-conjecture-2004/REPORT.md`, SHA-256 `9fdc3bf3a46819905019ba631476e0311e3c497ec70448b78c77b5b02e918b87`).

Companion package: [github.com/sebthedoc/b-conjecture-hereditary-convexity](https://github.com/sebthedoc/b-conjecture-hereditary-convexity) (Zenodo DOI [10.5281/zenodo.25773304](https://doi.org/10.5281/zenodo.25773304)).
