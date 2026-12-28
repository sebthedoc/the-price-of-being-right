# First-price auctions: when no-regret play must be the equilibrium

Research result; not a solved open problem and not counted as one. Edition v53.130.

In a first-price auction the highest bidder wins and pays that bid. Ahunbay and Bichler asked under which conditions bidders using no-regret learning reach the equilibrium.

We give a sufficient condition for a related static statement, without assuming that bidders use the same strategy. Bidders are alike, values independent with a finite mean, and F(x)/x, where F is the distribution of values starting at zero, never increases. Then in any play coordinated by a signal unrelated to values, if at almost no value a bidder would gain by one fixed bid instead, all bids are equilibrium bids. Strategies need not be symmetric, increasing or differentiable, and any tie rule is allowed. Checked in Lean.

Ahunbay and Bichler proved uniqueness when strategies are symmetric, normalised, differentiable and increasing and F is strictly concave (Theorem 4.9), and for sets of symmetric strictly increasing strategies without a condition on F (Theorem 4.5).

This is a partial answer to their question at most: it does not show that any learning algorithm converges, gives no speed, and does not cover reserve prices or unlike bidders. For other value distributions it says nothing; some condition is needed (with all values equal to 1 and three bidders, bids 1, 1, 0 give no regret; in Lean).

Checked by a second AI agent; not refereed.

Source: M. S. Ahunbay and M. Bichler, arXiv:2401.01185.

## Files

- [FpaNoRegret.lean](FpaNoRegret.lean): `B73.bids_eq_beta`, `B73.bids_eq_beta_of_deviations`, `B73.uniform_nonvacuous`, `B73.control_common_value` (standard axioms only).
