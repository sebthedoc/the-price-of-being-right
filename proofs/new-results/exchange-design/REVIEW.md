# Independent review: Rostek and Yoon (2021), Theorem 2, three-asset counterexample

**Verdict: PASS** (nonexistence stands, and more widely than first claimed). One diagnosis in an earlier draft was wrong (section 4).

Date: 28 December 2026.

## 1. The claim as gated
Σ = [[3,2,1],[2,2,2],[1,2,4]] (leading minors 3, 2, 2, positive definite), one asset per exchange, equal risk aversion α > 0, independent endowments with private variance σpv > 0 and common variance σcv ≥ 0. For every I from 3 to 8 there is no symmetric linear equilibrium with strictly downward-sloping demand in every exchange. The earlier draft claimed I = 3 to 6 (private values) and only three common-value ratios at I = 4.

## 2. Own derivation (from Definition 2 and pointwise optimisation)
With b_k the endowment loadings in exchange k, c_k > 0 the slope, λ_k = 1/((I−1)c_k), R_kl = b_l·b_k / b_k·b_k:
- price coefficient: α Σ_l Σ_kl R_kl = (I−2) λ_k;
- endowment coefficients: ((1−σ0) αΣ + (1+(I−2)σ0) Λ) B = αΣ, σ0 = (σcv + σpv/I)/(σcv + σpv).
This agrees with the paper's eqs. (14) to (16). With d = κλ/α, κ = (1+(I−2)σ0)/(1−σ0) ≥ 2, M = (Σ+diag d)^{-1}Σ: d_k (MM')_kk = τ (ΣMM')_kk, τ = κ/(I−2). For I ≤ 8, τ ≥ 1/3. A polynomial certificate (multipliers of degree 3, found by linear programming, checked exactly) shows no solution with d ≥ 0, τ ≥ 1/3.

A case the reduction could miss, b_k = 0 (deterministic price, slope equation not needed): the endowment equations force B invertible, so it cannot occur.

## 3. Hypotheses checked (paper: published version, author's free copy; supplement: Econometric Society site, free)
| Hypothesis | Finding |
|---|---|
| Traders | I ≥ 3. Theorem 2 is stated under equal risk aversion. Met. |
| Covariance | Only positive semi-definite is required (p. 2893). Ours is positive definite. No equal-variance, sign or redundancy condition found. |
| Common component | Allowed, not required (footnote 14). Covered for every σcv ≥ 0, so requiring σcv > 0 (footnote 18, large-market limit) does not help. |
| Endowment variances | Same across assets and independent (footnote 15). Met. |
| Schedules | "strictly downward-sloping" (p. 2894); eq. (12) and (S85) take slopes in R+; Theorem 1 uses C^{-1}. |
| Note 16 | Says "negative semi-definite. This rules out trivial equilibria with no trade." The two halves do not fit: semi-definiteness admits zero slope. See section 5. |
| Symmetry | Theorem 2 asserts a *symmetric linear* equilibrium. Asymmetric and nonlinear ones are not addressed here. |
| Correction | None found: Crossref record for 10.3982/ECTA16537 lists no update; two web searches found no corrigendum or comment. The Wiley article page was not opened. Not exhaustive. |

## 4. Where the proof fails (supplement, pp. 10 to 11)
Correction to the earlier draft: (S24) *does* follow from (S23). (Σ − (I−2)Λ/α)M is symmetric for every diagonal Λ, so the sandwich equals L(Λ̄) exactly (checked in exact rationals). The draft's "two sides differ" is not right.

The actual failures:
1. **The sign step (S24) → (S27).** It reads A X A ≤ 0 with X = Σ − N[Σ]_N negative semi-definite. A is not symmetric, so this is not a congruence. Exact counterexample: Σ = [[1,2,2],[2,12,10],[2,10,9]] (positive definite), I = 4, private values: the first diagonal entry of L(Λ̄) is 373/152881 > 0 (α = 1).
2. **Brouwer.** Signs of L at the two corners Λ = 0 and Λ̄ do not show that Λ + L(Λ) maps the box into itself. In our Σ (I = 4) both corner signs hold, but on each upper face L_kk takes positive values (grid check: up to 0.17, 0.25, 0.17), and there is no zero.

## 5. Closed exchanges
If all others submit zero demand in an exchange, a lone trader cannot trade there, so zero demand is a best reply. If note 16 is read to admit this, all exchanges closed is always an equilibrium: existence becomes empty, and the K = 2 uniqueness statement fails wherever a trading equilibrium also exists. In our Σ, closing any one exchange leaves a two-asset market with a solution with positive slopes (numerical). So the claim must say "strictly downward-sloping in every exchange". The theorem's own objects (finite diagonal Λ, the box in its proof) exclude closed exchanges.

## 6. Lean certificate (`Exchange.lean`)
Lean 4 v4.36.0 with Mathlib. Compiles with exit 0, no `sorry`, no `native_decide`. `#print axioms` for `no_equilibrium`, `Sig_posDef`, `equilibrium_identity`: `propext`, `Classical.choice`, `Quot.sound` only. Style warnings remain. About 2 minutes, about 6.5 GB peak memory.

Run, inside a Lean project with Mathlib: `lake env lean -j3 Exchange.lean`

- **Encoded:** the first-order condition of each exchange at every own endowment and every price in the support, with market-clearing price impact and expected trades written through the Gaussian regression coefficient; strict slopes c_k > 0; 3 ≤ I ≤ 8, α > 0, σcv ≥ 0, σpv > 0, any δ and mean endowment. Conclusion: no coefficients a, c, b satisfy it.
- **Not encoded:** that an equilibrium must satisfy these conditions (paper's Proposition 2 and Lemma S2), and the Gaussian projection formula. Second-order conditions are not needed for nonexistence.
- **Vacuity check:** the same conditions are satisfiable for independent assets (`equilibrium_identity`, Σ = identity).

## 7. Numerical cross-checks (not proofs)
- Raw first-order conditions built from Gaussian conditioning, without the reduction, least squares from random starts, same Σ: I = 4 gives slopes (0.218, −0.052, 0.161); I = 4 with σcv/σpv = 0.5 gives (0.225, −0.071, 0.164); I = 8 gives (0.261, −0.0033, 0.198); I = 9 gives (0.263, 0.0081, 0.201). So for this Σ and private values an equilibrium appears at I = 9 and the range 3 to 8 cannot be extended.

## 8. Not checked
Note 28 multiplicity (outside this gate). Asymmetric equilibria. Whether Theorem 2 holds for every two-asset market. Which later results can be re-proved without Theorem 2 (Proposition 3's proof picks a multi-exchange design and takes its equilibrium as given). Novelty beyond the searches above.
