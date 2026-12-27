# Problem 217: Honest symmetric tournaments: Conjecture 4.2 of Hegarty, Martinsson and Wedin is false at four players

**Source:** Hegarty, Martinsson and Wedin, arXiv:1803.00823v1, Section 4, Conjecture 4.2.

**Status:** Whole. Edition v53.83.

## Answer

No. At n = 4 there is a symmetric, honest tournament with strictly doubly monotonic win probabilities in which the best player wins with probability below 1/4, so Conjecture 4.2 is false. This also answers, at n = 4, the paper's question about the smallest winning probability of the best player.

## What Lean checks

`HonestTournament.conjecture_4_2_false` and `HonestTournament.best_player_below_quarter`, with the standard axioms only.

## Limits

Only n = 4 is treated, and the set A`4` is not determined. The tournament is given by a table found by computer, without a structural explanation. The source is a preprint; no journal version was found.


## Files

- [`Main.lean`](Main.lean)

The statement check and the search for an earlier answer were made by AI. No human referee has examined the work.
