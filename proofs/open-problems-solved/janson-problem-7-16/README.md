# Problem 224: Sequential proportional approval voting: alpha(n) is not o(n), against Janson's conjecture

**Source:** Janson, arXiv:1810.06377v1, page 38, Problem 7.16.

**Status:** Whole. Edition v53.84.

## Answer

No: alpha(n) is at least n/12 for every n, so it is of exact order n. The exact constant is open.

## What Lean checks

`Janson716.problem_7_16` and the bound, also over real vote numbers, with the standard axioms only.

## A better constant

The proof for `Problem 226` gives alpha(n) ≥ n/(4 ln 2).

## Limits

The papers citing the source were only partly read. No human expert has reviewed the result.


## Files

- [`Main.lean`](Main.lean)

The statement check and the search for an earlier answer were made by AI. No human referee has examined the work.
