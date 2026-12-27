# Problem 228: Sequential machine scheduling: Conjecture 3 of the arXiv version of Chen and others, on two machines, is false

**Source:** Chen, Giessler, Mamageishvili, Mihalák and Penna, arXiv:1611.04159v4, Section 5, Conjecture 3.

**Status:** Whole. Edition v53.84.

## Answer

No, for the conjecture as printed in arXiv version 4: there are six jobs on two unrelated machines for which every order gives a makespan of at least 187 while the optimum is 180, so the sequential price of stability is at least 187/180. The 2024 journal version of the article was not read and may differ.

## What Lean checks

`Spos.conjecture_false`, with the standard axioms only. No player is ever indifferent, so the result does not depend on a tie-breaking rule.

## Limits

The journal version (Journal of Scheduling 27(4), 2024) was not read. It is known to differ from arXiv version 4: its indexed abstract no longer mentions the linear upper bounds of the part that holds the conjecture. Whether the conjecture is still there, or what became of it, we do not know. Identical and related machines, adaptive orders and the size of the price of stability are not covered.


## Files

- [`Main.lean`](Main.lean)

The statement check and the search for an earlier answer were made by AI. No human referee has examined the work.
