# Problem 226: Sequential proportional approval voting keeps a linear proportionality degree for all committee sizes

**Source:** Skowron, arXiv:1810.08799v2, page 14.

**Status:** Part. Edition v53.84.

## Answer

In part: answered up to a constant factor. For all 1 ≤ l ≤ k the degree is at least l/(4 ln 2) - 1, so it has exact order l. The accurate constant stays open: numerical work suggests about 0.69, and 0.36 is proved. The bound says nothing for l ≤ 2.

## What Lean checks

The lower bound, with the standard axioms only. The upper bound l - 1 for every rule is due to Aziz and others and is not formalised.

## Limits

Only the arXiv version 2 was read. The papers citing the source were mostly not read. No human has reviewed the result.


## Files

- [`Main.lean`](Main.lean)

The statement check and the search for an earlier answer were made by AI. No human referee has examined the work.
