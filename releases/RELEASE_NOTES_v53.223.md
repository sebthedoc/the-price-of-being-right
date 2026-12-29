# Release notes: v53.223

Date: 29 December 2026, 19:40 UTC

Problem 287 (`part`, `math.CO`, Sig 5/5): `bourneuf-hereditary-clique-aggregation`.
Source: Romain Bourneuf, Alex Crane, Dylan McKellips, Blair D. Sullivan, and Stephan Thomasse (2026), in `arXiv:2612.27179v1` (`math.CO`, 16 December 2026), Conjecture 1.

- Theorem 1: proves that for all integers `1 <= a <= b` and every `epsilon in (0, 1)`, every `n`-vertex `(K_a + K_b)`-free graph admits an `epsilon`-aggregator of size and construction time `n^{O_{a,b}(epsilon^{-(a+1)})}`.
- Theorem 2: proves that for every integer `b >= 1` and every `epsilon in (0, 1)`, every `n`-vertex `(K_1 + K_b)`-free graph admits a uniformly strong `epsilon`-aggregator (and hence polynomial snaring) of size and construction time `n^{O(b/epsilon^2)}`.
- Proof uses a Kovari-Sos-Turan bound on non-edges between disjoint `M`-cliques together with a greedy maximal disjoint packing of `M`-cliques and a case split on the packing size `s`.
- Whenever `max(a, b) >= 3`, `(K_a + K_b)`-free graphs contain all triangle-free graphs and sit outside every framework in `arXiv:2612.27179v1` (bounded VC-dimension, DEH/SEH/balanced-separator, comparability graphs, and co-comparability graphs). In particular, `(K_1 + K_3)`-free (co-claw-free) graphs are polynomially uniformly strongly aggregating.
- Minor prose typo noted from audit: the original internal report `.rct-incoming/hunter-m5-bourneuf-clique/REPORT.md` (kept unaltered) wrote `x < a` in the Lemma parenthetical where continuity and convexity on `R` require `x < a - 1`; `PROOF.md` uses the corrected domain with all inequalities unaffected.
- Remains open: Conjecture 1 itself remains open for general strict hereditary graph classes; `r K_t`-free graphs for `r >= 3` are a natural next target.
- Verification: independently audited in `swarm6/gate/bourneuf-clique/GATE.md` (verdict `PASS`, 29 December 2026) and recorded in `verification/ledger/` as `V-11334`. No Lean 4 formalisation yet.
- Counts: 276 entries = 273 solved open problems (193 in full, 80 in part) + 2 earlier + 1 withdrawn; 28 disagreements unchanged.

Links:
- [Problem 287 page](https://sebthedoc.github.io/the-price-of-being-right/solved/bourneuf-hereditary-clique-aggregation.html)
- [PROOF.md](../proofs/open-problems-solved/bourneuf-hereditary-clique-aggregation/PROOF.md)
- [README.md](../proofs/open-problems-solved/bourneuf-hereditary-clique-aggregation/README.md)
