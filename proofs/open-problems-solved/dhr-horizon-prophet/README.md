# Problem 216: Prophet inequality with a random horizon: no constant factor on decreasing hazard rate horizons

**Source:** Giambartolomei, Mallmann-Trenn and Saona, arXiv:2407.11752v4, Sections 1.3 and 4.2.

**Status:** Whole. Edition v53.83.

## Answer

Yes, the printed conjecture holds: for every c > 0 there are a horizon with decreasing hazard rate and finite mean, and a value law, such that every single-threshold rule earns less than c times what the prophet earns. Our extension, which the paper does not claim: the same holds for every stopping rule, adaptive or randomised.

## The printed claim

Section 4.2 of arXiv:2407.11752v4 conjectures that no constant approximation is possible on the class of decreasing hazard rate (DHR) horizons; in context, and in Section 1.3 explicitly, for single-threshold rules. `DHRProphet.no_constant_single_threshold_on_DHR` proves it, including randomised tie-breaking.

## Our extension

`DHRAll.no_constant_stopping_rule_on_DHR`: no stopping rule that sees only past and present values, adaptive or randomised, is a constant approximation either. The paper does not claim this.

## Credit

The idea of separating scales is from Alijani, Banerjee, Gollapudi, Munagala and Wang (arXiv:2001.06779, App. A.1), who showed unboundedness against all policies for general horizons. Their horizon does not have a decreasing hazard rate, so it does not give this case.

## Limits

We read arXiv version 4. The ICALP 2025 proceedings text was not read for the check. The value laws in the proofs are discrete. That every randomised stopping time can be written as acceptance probabilities is argued, not formalised.


## Files

- [`Main.lean`](Main.lean)
- [`AllRules.lean`](AllRules.lean)

The statement check and the search for an earlier answer were made by AI. No human referee has examined the work.
