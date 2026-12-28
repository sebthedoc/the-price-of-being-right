# Uniqueness of recursive utility when the state is unbounded

Research result; not a solved open problem and not counted as one. Edition v53.129.

Long-run risk models define lifetime utility by a recursion. On compact state spaces and under standard regularity conditions, it has at most one solution (Stachurski, Wilms and Zhang). Christensen noted that no such result existed for unbounded states and the preferences these models use.

We give a sufficient condition for uniqueness (theta < 0), checked in Lean. In the Gaussian model with one state variable and constant volatility there is exactly one solution if a number Lambda is below one and none otherwise (also in Lean). In a model where the variance follows an autoregressive gamma process, a proof on paper gives the same while risk is moderate; when risk is large a solution always exists, but we have not proved uniqueness there, and the boundary case is not covered.

Unboundedness matters: in an economy (constructed, not calibrated) where consumption stays flat in a slump and on recovery is multiplied by G^n, n the length of the slump and G = 0.9^(-1/9), consumption growth is stationary and the recursion has a continuum of solutions (Lean).

This does not show that calibrated values are correct or that numerical methods converge. Solutions that depend on past history are not covered (whenever a solution exists there are many, proof on paper). No formally posed open problem is settled.

Checked by a second AI agent; not refereed. Searched on 28 December 2026 (Zenodo, hexagonmath, arXiv): we have not seen this elsewhere. The paper proofs mentioned above are not published with this card.

Sources: J. Stachurski, O. Wilms and J. Zhang, arXiv:2212.00275 (compact state spaces); T. M. Christensen, arXiv:2008.00963.

## Files

- [Uniqueness.lean](Uniqueness.lean): `EZ.unique_of_bounded`, `EZ.unique_of_minorised`, `EZ.gaussian_exactly_one`, `EZ.reset_continuum`, `EZ.reset_stationary` (standard axioms only).
