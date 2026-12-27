# Problem 232: Risk-taking contests: the lower bound conjectured by Nutz and Zhang on the optimal number of prizes is false as stated

**Source:** Nutz and Zhang, arXiv:2102.03417v2, Remark 3.13(b) (SIAM Journal on Financial Mathematics 13(1), 129-146).

**Status:** Whole. Edition v53.90.

## Question

A designer splits a reward into equal prizes for the best j of n players and wants the performance at the target rank k to be high. With positive drift, does the optimal cut-off j satisfy k <= j <= k*, where k* is the bound that the authors define? They conjecture that it does.

## Answer

False as stated: at target rank k = 2 with four or more players, when the drift is close enough to the largest that the model allows, one prize does better than two, so k <= j fails. The lower bound k <= j does hold for every k >= 3, and for k = 2 with three players. The result is modest to fair and rests on the equilibrium and the objective as the paper gives them (Proposition 2.3 and Lemma 3.9(ii)).

## What Lean checks

`Contest.counterexample`: for every n of at least 4 and k = 2, one prize beats two when the drift is close enough to its upper limit. `Contest.lower_bound`: for every k >= 3 below n, each cut-off below k is strictly worse than the cut-off at k. `Contest.three_players`: the case k = 2, n = 3. `Contest.winner_takes_all_optimal`: in one game with n = 4, k = 2, x0 = sigma = 1 and drift 7/50, winner-takes-all beats every other normalised reward. Standard axioms only.

## Not formalised

Taken from the paper: existence, uniqueness and form of the equilibrium (Proposition 2.3), and the formula for the expected performance (Lemma 3.9(ii)), which is the objective in Lean. Their Proposition 3.12 (j <= k*) is used only to say that winner-takes-all is the optimum for five or more players, not for the refutation. That every normalised monotone reward with last prize zero is a mixture of cut-offs is elementary and not formalised.

## Limits

Nothing is claimed about where the drift starts to make one prize better than two: it is not proved that two prizes win below any particular value. The remark that both inequalities may be strict is not otherwise treated. The search for an earlier answer was not exhaustive.

## Files

- [`Main.lean`](Main.lean)

The statement check and the search for an earlier answer were made by AI. No human referee has examined the work.
