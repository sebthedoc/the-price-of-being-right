# Su, Guan, Zou and Hu (2026): separation of weak n-convex orders (Problem 302)

Status: solved in full (`whole`, disproof), Lean in part (n = 4). Significance 3 of 5, novelty 3 of 5 by the judgement of an AI audit.

Source: C. Su, Y. Guan, Z. Zou and T. Hu, "Explicit Separation Theorems for Weak 3-Convex and Increasing Convex Orders", arXiv:2610.37025v2 (10 December 2026), Section 5, Conjectures 5.1 and 5.2.

Conjecture 5.1 of Su, Guan, Zou and Hu (arXiv:2610.37025v2) is false for every n ≥ 4: there are X, Y ∈ L^(n−1), with Y unbounded below and X ≤_(n-wcx) Y, for which no Z ∈ L^(n−1) satisfies X ≤_((n−1)-cx) Z ≤_(n-cx) Y. Conjecture 5.2 fails with it at m = n−2. The case n = 4 is checked in Lean; general n is a written proof.

Files:
- `PROOF.md`: the proof for every n >= 4.
- `SepOrder.lean`: Lean 4 with Mathlib, n = 4 (`X_le_Y`, `no_Z`, `X'_le_Y'`, `Y'_unbounded`, `no_Z'`).
- `check_exact_n4_to_n8.py`: finite bounded examples for n = 4 to 8 (needs numpy and scipy; positivity tested on a grid only).

Lean in part: SepOrder.lean checks n = 4. Every n ≥ 5 is a written proof. The work and the checks were done by AI; no human referee has examined them.

Companion repository: https://github.com/sebthedoc/su-guan-zou-hu-weak-n-convex-separation
