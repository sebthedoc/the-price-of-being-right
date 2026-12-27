# Problem 220: A monotonicity conjecture of the 2020 working paper of Brooks and Du is false

**Source:** Brooks and Du, working paper "A Strong Minimax Theorem for Informationally-Robust Auction Design", 12 October 2020, Section 5.4.

**Status:** Whole. Edition v53.84.

## Answer

No. With two bidders and k = 2 neither program has a monotone optimal solution. The conjecture is stated in the 2020 working paper only: the published article (Econometrica 92(5), 2024) does not state it.

## What Lean checks

`BrooksDu.monotonicity_conjecture_false`: an optimum exists in both programs and no optimum is monotone, with the standard axioms only.

## Limits

The proof covers two bidders and k = 2. A version for all large k is not disproved. The conjecture is in the working paper, not a claim of the published article. The search of citing papers screened titles only.


## Files

- [`Main.lean`](Main.lean)

The statement check and the search for an earlier answer were made by AI. No human referee has examined the work.
