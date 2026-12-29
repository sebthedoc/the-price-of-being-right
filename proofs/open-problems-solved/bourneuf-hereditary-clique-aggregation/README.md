# bourneuf-hereditary-clique-aggregation (Problem 287, part)

Source: Romain Bourneuf, Alex Crane, Dylan McKellips, Blair D. Sullivan, and Stephan Thomasse, "Clique Aggregation in Hereditary Graph Classes", `arXiv:2612.27179v1` (`math.CO`, 16 December 2026), Conjecture 1.

Status: solved in part (`math.CO`, Sig 5/5, Edition `v53.223`). Independently audited in `swarm6/gate/bourneuf-clique/GATE.md` (verdict `PASS`, 29 December 2026) and recorded in `verification/ledger/` as `V-11334`. No Lean 4 formalisation yet.

Summary:
- Theorem 1: for all integers `1 <= a <= b` and every `epsilon in (0, 1)`, every `n`-vertex `(K_a + K_b)`-free graph admits an `epsilon`-aggregator of size and construction time `n^{O_{a,b}(epsilon^{-(a+1)})}`.
- Theorem 2: for every integer `b >= 1` and every `epsilon in (0, 1)`, every `n`-vertex `(K_1 + K_b)`-free graph admits a uniformly strong `epsilon`-aggregator (and hence polynomial snaring) of size and construction time `n^{O(b/epsilon^2)}`.
- Proof method: Kovari-Sos-Turan bound on non-edges between disjoint `M`-cliques (Lemma), combined with a greedy maximal disjoint packing of `M`-cliques and a case split on the packing size `s` (`s <= 8/epsilon` vs `s > 8/epsilon` for Theorem 1; `s <= 4/epsilon` vs `s > 4/epsilon` for Theorem 2).
- Exclusion from paper frameworks: whenever `max(a, b) >= 3`, `(K_a + K_b)`-free graphs contain all triangle-free graphs and lie outside bounded VC-dimension, DEH (hence also SEH and the balanced-separator condition), comparability graphs, and co-comparability graphs. In particular, `(K_1 + K_3)`-free (co-claw-free) graphs sit outside all frameworks in `arXiv:2612.27179v1`.
- Minor prose typo flagged by Gate: in the original report `.rct-incoming/hunter-m5-bourneuf-clique/REPORT.md` (kept unaltered), the Lemma parenthetical writes `x < a` where continuity and convexity on `R` require `x < a - 1`; corrected in `PROOF.md`, with all inequalities unaffected.
- Remains open: Conjecture 1 itself remains open for general strict hereditary graph classes; `r K_t`-free graphs for `r >= 3` are a natural next target.

Files:
- `PROOF.md`: complete proofs of the Lemma, Theorem 1, and Theorem 2, source verification, and editorial note on the minor parenthetical typo.
