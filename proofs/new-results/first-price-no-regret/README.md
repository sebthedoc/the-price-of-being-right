# First-price auctions: when no-regret play must be the equilibrium

This result is now part of [problem 243](../../open-problems-solved/ahunbay-bichler-2024-first-price-learnability/README.md), listed as solved in part since edition v53.132. The text below is kept as published. Edition v53.131.

In a first-price auction the highest bidder wins and pays that bid. Ahunbay and Bichler asked under which conditions bidders using no-regret learning reach the equilibrium.

We give a sufficient condition for a related static statement, without assuming that bidders use the same strategy. Bidders are alike, values independent with a finite mean, and F(x)/x, where F is the distribution of values starting at zero, never increases. Then in any play coordinated by a signal unrelated to values, if at almost no value a bidder would gain by one fixed bid instead, all bids are equilibrium bids. Strategies need not be symmetric, increasing or differentiable, and any tie rule is allowed. Checked in Lean.

For F(x) = x^a on the unit interval the condition is exact. With ties split evenly and at least two bidders, every such play is the equilibrium if and only if a is at most one; when a is larger than one there is another play without regret, coordinated by a signal with two values. Checked in Lean. Ahunbay and Bichler's Example 4.11 is the case of two bidders and a = 2, which they checked numerically.

Ahunbay and Bichler proved uniqueness when strategies are symmetric, normalised, differentiable and increasing and F is strictly concave (Theorem 4.9), and for sets of symmetric strictly increasing strategies without a condition on F (Theorem 4.5).

This is a partial answer to their question at most: it does not show that any learning algorithm converges, gives no speed, and does not cover reserve prices or unlike bidders. Outside the two cases above (the condition, and the power laws) it says nothing about which distributions give uniqueness. The extra plays are not claimed to be correlated equilibria or to be reached by learners.

Checked by a second AI agent; not refereed.

Source: M. S. Ahunbay and M. Bichler, arXiv:2401.01185.

## Files

- [FpaNoRegret.lean](FpaNoRegret.lean): `B73.bids_eq_beta`, `B73.bids_eq_beta_of_deviations`, `B73.uniform_nonvacuous`, `B73.control_common_value`, `B73.unique_iff_le_one`, `B73.unique_iff_le_one_usual`, `B73.second_equilibrium` (standard axioms only).
