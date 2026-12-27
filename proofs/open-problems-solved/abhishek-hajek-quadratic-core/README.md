# Problem 221: Core-selecting auctions: under the quadratic payment rule a winner's price can rise faster than the bid

**Source:** Abhishek and Hajek, arXiv:1209.2131v1.

**Status:** Whole. Edition v53.84.

## Answer

No. There is a family of auctions in which the price rises k/2 times as fast as the bid; the smallest case has a ratio of 3/2, with 10 winners and 12 losing buyers. The statement is about the quadratic rule with Vickrey reference prices only.

## What Lean checks

The three theorems in `Main.lean`, with the standard axioms only. `Second.lean` is a second, independent instance with ratio 6/5, kept as corroboration.

## Limits

Not refuted: the minimum-revenue core variant, the paper's theorem for star networks and its lower bound. The instance is constructed, not an auction seen in practice. The 2012 conference version and a 2015 thesis of Yu Su were not read, so novelty is not certain.


## Files

- [`Main.lean`](Main.lean)
- [`Second.lean`](Second.lean)

The statement check and the search for an earlier answer were made by AI. No human referee has examined the work.
