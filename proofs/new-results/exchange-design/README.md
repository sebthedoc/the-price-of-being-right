# Rostek and Yoon, Theorem 2: no symmetric linear equilibrium with three assets and uncontingent schedules

Status: Counterexample; the nonexistence of a solution to the first-order conditions is Lean-checked, the step from equilibrium to those conditions is not formalised. Checked by an independent AI reviewer; not refereed.

Source: M. Rostek and J. H. Yoon, "Exchange Design and Efficiency", Econometrica 89(6), 2021, Theorem 2.

Rostek and Yoon, "Exchange Design and Efficiency" (Econometrica 89(6), 2021), Theorem 2, states that a symmetric linear Bayesian Nash equilibrium exists. With uncontingent schedules this does not hold as stated for three assets. Take one asset per exchange, payoff covariance [[3,2,1],[2,2,2],[1,2,4]], equal risk aversion, and endowments with private variance σpv > 0 and common variance σcv ≥ 0, independent across assets. For any number of traders from 3 to 8 there is no symmetric linear equilibrium in which demand is strictly downward-sloping in every exchange.

The existence argument in the supplement has two gaps: the inequality after (S24) does not follow, because the product there is not a congruence; and the signs of the map at two corner points do not license Brouwer's theorem.

This example by itself does not contradict the paper's other conclusions. A separate result, added below, shows that Corollary 2 does not hold as stated.

## What goes with the claim

- Computer-checked (Lean 4, standard axioms): that the first-order conditions of such an equilibrium have no solution. The step from "equilibrium" to those conditions is the paper's own (Proposition 2) and was re-derived by hand, not formalised.
- "Strictly downward-sloping" is essential. If an exchange may be closed (zero demand by all), such profiles are equilibria; then existence is trivial and two-asset uniqueness fails wherever trade is also an equilibrium. Note 16 of the paper is ambiguous on this.
- The example by itself contradicts none of the other conclusions, and Theorem 1's equilibrium conditions agree with an independent derivation. It does not mean every later result was re-proved. Proposition 3, for general K ≥ 3, takes existence in some multi-exchange design as given; it is not refuted here and was not re-audited.

## Addition: Corollary 2

Corollary 2 of the paper does not hold as stated, in either direction between its statements (ii) and (iii): with separate exchanges, equilibrium is said to be ex post exactly when every pair of imperfectly correlated assets shares an exchange. Setting: at least three traders with equal risk aversion and the same linear strategy, strictly downward-sloping demand, endowments independent across assets with equal variances.

Sharing an exchange is not enough. Take three assets with unit variances and all correlations equal to the same number between -1/2 and -1/3, and one exchange for each pair. There is no ex post equilibrium and none with symmetric price impacts. Whether there is an equilibrium with non-symmetric price impacts that is not ex post is open.

Sharing is not needed. With correlations r, r and r squared (0 < |r| < 1) and exchanges for assets {1,2} and {2,3}, assets 1 and 3 share no exchange, yet there is an ex post equilibrium with the allocation of one joint auction.

The corrected condition, for any market structure: an ex post equilibrium exists exactly when the inverse of the covariance matrix is a sum of positive definite blocks, one for each exchange, and it then has the joint auction's allocation. So the market of the paper's Example 4 need not reproduce joint clearing, and two assets per exchange do not suffice for every covariance matrix.

Lean checks these statements from the traders' first-order conditions (standard axioms only). Not formalised: that equilibrium is equivalent to those conditions, the price impact formula, the conditional mean, that equal allocation and prices give equal payoffs, and statement (i) of the corollary (argued on paper only). Checked by a second AI reviewer; not refereed. The related matrix class for two-asset blocks is known (factor width at most two, Boman, Chen, Parekh and Toledo, 2005). About 31 citing works were found and 17 of them were not opened; we found no earlier statement of this.

Still open: Whether the three-pair market above has an equilibrium with non-symmetric price impacts.

## Files

- [`Exchange.lean`](Exchange.lean): the Lean certificate (Lean 4 v4.36.0 with Mathlib; about 2 minutes, about 6.5 GB peak memory).
- [`REVIEW.md`](REVIEW.md): the independent review.
- [`COROLLARY2.md`](COROLLARY2.md): the proofs for Corollary 2.
- [`Corollary2.lean`](Corollary2.lean), [`Corollary2-NOTES.md`](Corollary2-NOTES.md), [`Corollary2-axioms.txt`](Corollary2-axioms.txt): the Lean file, notes and axiom print.
