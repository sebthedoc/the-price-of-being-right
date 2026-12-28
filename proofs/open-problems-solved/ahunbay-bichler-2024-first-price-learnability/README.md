# Problem 243: Do learning bidders find the equilibrium of a first-price auction?

**Source:** M. S. Ahunbay and M. Bichler, arXiv:2401.01185v4.

**Status:** Part. Edition v53.132.

*The question.* Ahunbay and Bichler ask (p. 1): "Under which conditions is the unique equilibrium of this auction learnable?" They also write (p. 6): "our numerical experiments suggest that strict concavity can be weakened to weak concavity" And (p. 63): "we currently only possess experimental results for the setting of a fixed number of competing buyers learning to bid in the auction by repeated play while using no-regret learning algorithms. The sole barrier here is the symmetry assumption"

*The answer.* In part. In a first-price auction the highest bidder wins and pays that bid. Bidders are alike, values independent with a finite mean, and F(x)/x, where F is the distribution of values starting at zero, never increases. This covers every concave F without an atom at zero, the uniform law included.

1. In any play coordinated by a signal unrelated to values, if at almost no value a bidder would gain by one fixed bid instead, all bids are equilibrium bids. Strategies need not be symmetric, increasing or differentiable, and any tie rule is allowed. This confirms the authors' suggestion that weak concavity is enough for uniqueness.
2. Learners: if the regret of each bidder at each value vanishes and values and bid grids become finer, bids come on average close to equilibrium bids. This needs no symmetry.
3. For F(x) = x^a on [0,1] with ties split evenly, every such play is the equilibrium if and only if a is at most one. For values uniform on [a,b] the same holds if and only if a = 0.

*What Lean checks vs. what stays on paper.* Lean checks statement 1 (B73.bids_eq_beta), the limit theorem (B73L.theorem_L), that the average of T rounds satisfies its hypothesis (B73L.learners), and statement 3 (B73.unique_iff_le_one, B73.uniform_unique_iff); standard axioms only. The model of the learning rounds is a hypothesis in Lean: the past is the common signal, values are drawn afresh each round and bids are independent given the past. That an algorithm such as Exp3 has vanishing regret is cited (Bubeck and Cesa-Bianchi, arXiv 1204.5721, Theorem 3.1), not proved. Putting these together for learners is done on paper. Files: [learners/Main.lean](learners/Main.lean) (statement 1 and the limit theorem) and [uniform/Main.lean](uniform/Main.lean) (statement 3; contains the earlier files).

*What it does not say.* No speed of learning and no distance bound, so the authors' wish for bounds is not met. No reserve price, unlike bidders or all-pay auction. For other distributions the question is largely open. The extra plays in statement 3 are not claimed to be correlated equilibria or to be reached by learners. Averages over rounds, not the bids of each single round.

*What was known before.* Ahunbay and Bichler: uniqueness for symmetric, normalised, differentiable, increasing strategies with strictly concave F (Theorem 4.9) and for sets of symmetric strictly increasing strategies without a condition on F (Theorem 4.5); bounds for deterministic self-play on grids (Theorem 5.7); Example 4.11 (two bidders, a = 2, checked numerically). Feng, Guruganesh, Liaw, Mehta and Sethi (arXiv 2009.06136) show convergence round by round for two bidders, uniform values and mean-based learners, stronger in that respect than ours.

*How we searched.* On 28 December 2026: web, arXiv, Zenodo, hexagonmath and citing works in Semantic Scholar; six citing works were not opened. We found no earlier proof. Not refereed by a human.

## Files

- [`learners/Main.lean`](learners/Main.lean)
- [`uniform/Main.lean`](uniform/Main.lean)
- [`axioms.txt`](axioms.txt)
