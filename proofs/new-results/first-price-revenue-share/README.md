# A first-price auction with bidders who have no regret at every own value earns a share of the second highest value

New result; not an entry of the list of solved open problems. Edition v53.127.

In a first-price auction with N bidders whose values are independent draws from one law, suppose that no bidder, at any own value, would have gained by a fixed other bid, and that what the others bid does not depend on the bidder's own value. Then expected revenue is at least (sqrt N - 1)/(sqrt N + 1) times the expected second highest value, for every law with finite mean. The share is 0.17 for two bidders and tends to 1.

This answers no question printed by others. The others' bids must be independent of the own value (common signals are covered). The expected highest bid is assumed finite. The constant is probably not sharp. Zhang (arXiv:2610.24901, Theorem 4) already bounds revenue from below for symmetric private values over a larger set of equilibria; that bound is better for concentrated laws but is not a share of the second value. For strictly concave value laws, Ahunbay and Bichler (arXiv:2401.01185) show that the symmetric coarse equilibrium is the ordinary one, which gives much more there. With an average regret of eps the bound loses N (sqrt N - 1) eps. Checked in Lean. Lean checks the bound, its version with average regret and a non-vacuity example. Checked by a second AI agent; not refereed. No earlier statement of this bound found (arXiv, Zenodo, hexagonmath, web search, 28 December 2026).

Related work: L. Zhang, arXiv:2610.24901, Theorem 4; M. S. Ahunbay and M. Bichler, arXiv:2401.01185.

## Files

- [PROOF.md](PROOF.md): the paper proof.
- [RevenueShare.lean](RevenueShare.lean): `B65.revenue_share`, `B65.revenue_share_value_by_value`, `B65.revenue_share_regret`, `B65.uniform_isEq` (standard axioms only).
