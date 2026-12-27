# Problem 222: Collecting processes: the sequence of Conjecture 2.5 of Doumas is decreasing

**Source:** Doumas, arXiv:2202.03713v1, Conjecture 2.5 (Statistics and Probability Letters 185, 2022).

**Status:** Whole. Edition v53.84.

## Answer

Yes, strictly. This is a modest result, and only the monotonicity is new: arXiv:2603.11129 proves that a_p is positive by the same variance identity and calls the monotonicity open.

## What Lean checks

`CollectingConj.a_strictAnti`, with the standard axioms only.

## Credit

A. V. Doumas, `arXiv:2603.11129`, proves positivity by the identity that writes a_p as a variance.

## Limits

The published journal version was not read.


## Files

- [`Main.lean`](Main.lean)

The statement check and the search for an earlier answer were made by AI. No human referee has examined the work.
