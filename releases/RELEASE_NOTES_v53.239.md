# Release notes: v53.239

Date: 30 December 2026, 13:33 UTC

## Summary

Correction: Question 15 on hereditary convexity was answered earlier by Zhen Wang (Zenodo, 29 December 2026), about 19 hours before our release. Problem 298 moves to "answered earlier by others" and leaves the flagship list; our further results (Ball's 1-body condition, all linear images, ellipsoids) stay, now checked in Lean. Puccetti-Wang (Problem 291): Lean checks part of the result, assuming the Wang-Wang theorem, and does not solve the open problem; an unproved sentence, a wrong table entry and an incomplete reason are corrected.

Lean 4 with Mathlib (standard axioms only) checks that for every δ > 0 there is a finite undirected Shapley network design game (players with their own terminal pairs, equal cost sharing, positive edge costs) whose price of stability is at least 8,220,618,327/3,430,544,777 − δ; so the worst-case price of stability of these games is at least 2.396. The formalisation is adapted from TruthMines by tomato414941 (github.com/tomato414941/truth-mines, commit 1ff5b838c9bf, MIT licence), which proved 39,745,444/17,025,863 (about 2.334) by the same method; new here are the five-chord gadget, its finite certificate and the resulting bound. Checked by AI; no human referee. Corrections to the text of Problem 297: the unsupported earlier bound and the unpublished optimality certificate are removed, ratios are stated as lower bounds, and a printed guard 5/24 is corrected to 1/6 (bounds unaffected).

Checks were made by AI agents and a proof assistant. No person has reviewed them.

## Links

- [Problem 298](https://sebthedoc.github.io/the-price-of-being-right/solved/b-conjecture-hereditary-convexity.html)
- [Problem 297](https://sebthedoc.github.io/the-price-of-being-right/solved/anshelevich-shapley-pos.html)
- [Problem 291](https://sebthedoc.github.io/the-price-of-being-right/solved/puccetti-wang-bounded-unimodal-cm.html)
