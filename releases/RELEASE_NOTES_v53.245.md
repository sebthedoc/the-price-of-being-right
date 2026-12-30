# Release notes: v53.245

Date: 30 December 2026, 16:13 UTC

## Summary

New problem 302 (math.PR, Sig 3/5, novelty 3/5): Conjecture 5.1 of Su, Guan, Zou and Hu on the separation of weak n-convex orders (arXiv:2610.37025v2) is false for every n of at least 4, and Conjecture 5.2 fails with it at m = n-2. Lean in part: n = 4 is checked in Lean; general n is a written proof.

Conjecture 5.1 of Su, Guan, Zou and Hu (arXiv:2610.37025v2) is false for every n ≥ 4: there are X, Y ∈ L^(n−1), with Y unbounded below and X ≤_(n-wcx) Y, for which no Z ∈ L^(n−1) satisfies X ≤_((n−1)-cx) Z ≤_(n-cx) Y. Conjecture 5.2 fails with it at m = n−2. The case n = 4 is checked in Lean; general n is a written proof.

Files: `proofs/open-problems-solved/su-guan-zou-hu-weak-n-convex-separation/`. Companion repository: https://github.com/sebthedoc/su-guan-zou-hu-weak-n-convex-separation

Lean in part: SepOrder.lean checks n = 4. Every n ≥ 5 is a written proof. The work and the checks were done by AI; no human referee has examined them.
