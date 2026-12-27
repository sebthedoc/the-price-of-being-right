# Rostek and Yoon, Theorem 2: no symmetric linear equilibrium with three assets and uncontingent schedules

Status: Counterexample; the nonexistence of a solution to the first-order conditions is Lean-checked, the step from equilibrium to those conditions is not formalised. Checked by an independent AI reviewer; not refereed.

Source: M. Rostek and J. H. Yoon, "Exchange Design and Efficiency", Econometrica 89(6), 2021, Theorem 2.

Rostek and Yoon, "Exchange Design and Efficiency" (Econometrica 89(6), 2021), Theorem 2, states that a symmetric linear Bayesian Nash equilibrium exists. With uncontingent schedules this does not hold as stated for three assets. Take one asset per exchange, payoff covariance [[3,2,1],[2,2,2],[1,2,4]], equal risk aversion, and endowments with private variance σpv > 0 and common variance σcv ≥ 0, independent across assets. For any number of traders from 3 to 8 there is no symmetric linear equilibrium in which demand is strictly downward-sloping in every exchange.

The existence argument in the supplement has two gaps: the inequality after (S24) does not follow, because the product there is not a congruence; and the signs of the map at two corner points do not license Brouwer's theorem.

The paper's main conclusions are unchanged by this example.

## What goes with the claim

- Computer-checked (Lean 4, standard axioms): that the first-order conditions of such an equilibrium have no solution. The step from "equilibrium" to those conditions is the paper's own (Proposition 2) and was re-derived by hand, not formalised.
- "Strictly downward-sloping" is essential. If an exchange may be closed (zero demand by all), such profiles are equilibria; then existence is trivial and two-asset uniqueness fails wherever trade is also an equilibrium. Note 16 of the paper is ambiguous on this.
- "Main conclusions unchanged" means: the example contradicts none of them, and Theorem 1's equilibrium conditions agree with an independent derivation. It does not mean every later result was re-proved. Proposition 3, for general K ≥ 3, takes existence in some multi-exchange design as given; it is not refuted here and was not re-audited.

## Files

- [`Exchange.lean`](Exchange.lean): the Lean certificate (Lean 4 v4.36.0 with Mathlib; about 2 minutes, about 6.5 GB peak memory).
- [`REVIEW.md`](REVIEW.md): the independent review.
