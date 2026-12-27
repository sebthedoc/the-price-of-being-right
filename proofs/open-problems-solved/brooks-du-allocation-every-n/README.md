# Problem 219: Informationally robust auctions: the allocation that Brooks and Du asked for exists for every number of bidders

**Source:** Brooks and Du, Econometrica 92(5), 2024, pages 1426 to 1427.

**Status:** Whole. Edition v53.84.

## Answer

Yes. For every number of bidders there is an explicit feasible allocation whose sum tends to 1/N as the grid parameter k grows. The article had simulations for three bidders. The further step to transfers, which the authors describe as straightforward, is not formalised.

## What Lean checks

`BrooksDu.brooks_du`, with the standard axioms only. The symbol ~ of the printed text is read as the limit in k, as in the authors' analysis of two bidders.

## Limits

The extension to transfers is the authors' own step and is not formalised. The result adds no economic conclusion beyond what the authors said would follow. The search of citing papers screened titles only.


## Files

- [`Main.lean`](Main.lean)

The statement check and the search for an earlier answer were made by AI. No human referee has examined the work.
