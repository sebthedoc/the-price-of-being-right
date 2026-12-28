# Problem 243: Do learning bidders find the equilibrium of a first-price auction?

**Source:** M. S. Ahunbay and M. Bichler, arXiv:2401.01185v4.

**Status:** Part. Edition v53.133.

*The question.* Ahunbay and Bichler ask (p. 1): "Under which conditions is the unique equilibrium of this auction learnable?" They also write (p. 6): "our numerical experiments suggest that strict concavity can be weakened to weak concavity" And (p. 63): "we currently only possess experimental results for the setting of a fixed number of competing buyers learning to bid in the auction by repeated play while using no-regret learning algorithms. The sole barrier here is the symmetry assumption"

*The answer.* In part. In a first-price auction the highest bidder wins and pays that bid. Bidders are alike, values independent with a finite mean, and F(x)/x, where F is the distribution of values starting at zero, never increases. This covers every concave F without an atom at zero, the uniform law included.

1. In any play coordinated by a signal unrelated to values, if at almost no value a bidder would gain by one fixed bid instead, all bids are equilibrium bids. Strategies need not be symmetric, increasing or differentiable, and any tie rule is allowed. This confirms the authors' suggestion that weak concavity is enough for uniqueness.
2. Learners: in the repeated auction, where each bidder sees only the cell of the current value, if the regret in every cell grows more slowly than the number of rounds, then for fine enough value cells and bid grids the average distance of the bids from equilibrium bids is eventually as small as wished. This needs no symmetry. With exponential weights in every cell, using the payoff of every bid, no regret assumption is needed.
3. For F(x) = x^a on [0,1] with ties split evenly, every such play is the equilibrium if and only if a is at most one. For values uniform on [a,b] the same holds if and only if a = 0.

*What Lean checks vs. what stays on paper.* Lean checks statement 1 (B73.bids_eq_beta), statement 2 as one theorem on the repeated auction (B73R.learning_limsup), its version for exponential weights with full information (B73R.learning_hedge), and statement 3 (B73.unique_iff_le_one, B73.uniform_unique_iff); standard axioms only. The repeated auction in Lean: values drawn afresh and independently each round, bids drawn independently across bidders from a finite grid as a function of the public past and the own value cell, a highest bidder winning by a tie rule that does not use the exact value. In the exponential-weights theorem the learning rate is chosen for the accuracy wanted, so the average regret is small, not shown to tend to zero, and each bidder needs the payoff every bid would have earned. For learners who see only their own payoff, such as Exp3, the regret bound is cited (Bubeck and Cesa-Bianchi, arXiv 1204.5721, Theorem 3.1), not proved in Lean. Files: [repeated/Main.lean](repeated/Main.lean) (statements 1 and 2) and [uniform/Main.lean](uniform/Main.lean) (statement 3).

*What it does not say.* No speed of learning and no distance bound, so the authors' wish for bounds is not met. No reserve price, unlike bidders or all-pay auction. For other distributions the question is largely open. The extra plays in statement 3 are not claimed to be correlated equilibria or to be reached by learners. Averages over rounds, not the bids of each single round. Bids that are correlated across bidders through hidden randomness carried over the rounds are not covered.

*What was known before.* Ahunbay and Bichler: uniqueness for symmetric, normalised, differentiable, increasing strategies with strictly concave F (Theorem 4.9) and for sets of symmetric strictly increasing strategies without a condition on F (Theorem 4.5); bounds for deterministic self-play on grids (Theorem 5.7); Example 4.11 (two bidders, a = 2, checked numerically). Feng, Guruganesh, Liaw, Mehta and Sethi (arXiv 2009.06136) show convergence round by round for two bidders, uniform values and mean-based learners, stronger in that respect than ours.

*How we searched.* On 28 December 2026: web, arXiv, Zenodo, hexagonmath and citing works in Semantic Scholar; six citing works were not opened. We found no earlier proof. Not refereed by a human.

## Files

- [`repeated/Main.lean`](repeated/Main.lean)
- [`learners/Main.lean`](learners/Main.lean) (earlier version, contained in repeated/Main.lean)
- [`uniform/Main.lean`](uniform/Main.lean)
- [`axioms.txt`](axioms.txt)
