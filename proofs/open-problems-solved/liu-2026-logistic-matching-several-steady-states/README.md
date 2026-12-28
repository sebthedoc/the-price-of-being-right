# Problem 249: Can a matching market with logistic shocks have several steady states?

**Status:** Solved. Edition v53.162.

**Source:** D. Liu, "When Is the Steady State of a Search-and-Matching Market Unique?", preprint, version 2.0.0, December 2026, Section 7 ([repository of the author](https://github.com/Guuuu233/search-matching-steady-state-uniqueness)): "Two questions remain open: the exact value of the critical ratio [...] and whether the logistic model always has a unique steady state."

*The question.* In the standard model of search and matching with transfers, people meet at random, each pair draws a random quality, and they stay together if the match is good enough for both. D. Liu, "When Is the Steady State of a Search-and-Matching Market Unique?" (preprint, version 2.0.0, December 2026), proves that the long-run state of the market is unique under conditions on the random part, and lists as open "whether the logistic model always has a unique steady state".

*The answer.* No. In the model with logistic shocks of a common scale, quadratic meetings and equal bargaining power, for any meeting rate, separation rate and discount rate one can choose match outputs and a small enough shock scale so that there are at least three steady states. The market has two kinds of people on each side, in equal numbers, who produce more with their own kind. In one steady state almost every pair that meets stays together, in another almost only like pairs do, and a third lies in between.

*What it does not say.* - The shock has to be small compared with the match output. The preprint proves uniqueness when the largest output is at most about 3.47 times the shock scale (no discounting). The two-kind example used here has several states only from about 74 times (no discounting; a numerical search, not a proof), and the single numerical case checked in Lean uses 400 times. Where several steady states first become possible is not known. Nothing here says that this happens at the shock sizes used in calibrated or estimated models.
- The step from the preprint is short. Proposition 2 of the preprint builds three steady states from symmetric types for shocks with a sharp change in the hazard rate, and its two-type equation holds for any shock. With a small logistic shock the same equation already gives examples. The preprint does not take this step and says it does not know.
- Several steady states in two-type markets without random shocks have long been known; the preprint credits Sattinger (1995) and Burdett and Coles (1997, 1999). The result shows that a small logistic shock does not remove them.
- The preprint's other open question, the exact critical ratio of hazard rates, is not touched.

The project rates this a minor result, 2 on its own scale of 5 (its own AI rating, not an outside assessment).

*Lean.* The theorem (at least three steady states, for all meeting, separation and discount rates) is proved in Lean 4 with Mathlib, without sorry, using only the standard axioms. The remarks on the size of the shock are numerical or quoted from the preprint and are not checked in Lean. The file is [Main.lean](Main.lean); the proof in words is in [PROOF.md](PROOF.md), and the numerical search for the two-type threshold is [threshold_two_types.py](threshold_two_types.py).

## Files

- [`PROOF.md`](PROOF.md)
- [`Main.lean`](Main.lean)
- [`axioms.txt`](axioms.txt)
- [`threshold_two_types.py`](threshold_two_types.py), [`threshold_two_types.out`](threshold_two_types.out)
