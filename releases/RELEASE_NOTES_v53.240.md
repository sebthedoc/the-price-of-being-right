# Release notes: v53.240

Date: 30 December 2026, 13:55 UTC

## Summary

Problem 299 (list edge-colouring, the family G_p): now checked in Lean 4, except the Pfaffian-sign step of the written reduction. Correction: p = 3 and p = 5 were already covered by Schauz's computation (arXiv:1705.00484), so the earlier statement that G_p is outside all previously known families for p >= 5 was too strong; the first case not covered by it is p = 7. An earlier draft of the written reduction is replaced by the correct version.

Lean 4 with Mathlib v4.36.0 checks that for every odd prime p the graph G_p = (C_p ⊔ C_p) ∪ (K_{p,p} − M_0) is (p+1)-regular on 2p vertices and satisfies AT(L(G_p)) = χ'_P(G_p) = χ'_l(G_p) = χ'(G_p) = p+1, and that W(1,b) = 0 for 2 ≤ b ≤ p−2, W(1,p−1) = W(1,1) = Ω_p and Ω_p ≡ (p−1)/2 (mod p); the proof uses only the axioms propext, Classical.choice and Quot.sound. For the colouring result Lean uses its own vertex-sign argument and does not check the paper's Pfaffian-sign identity S(G_p) ≡ −2Ω_p (mod p). The cases p = 3 and p = 5 were already covered by Schauz's computation on graphs with at most 10 vertices; the general List Edge-Coloring Conjecture is not settled.

Checks were made by AI agents and a proof assistant. No person has reviewed them.

## Links

- [Problem 299](https://sebthedoc.github.io/the-price-of-being-right/solved/list-edge-coloring-conjecture.html)
