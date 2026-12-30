> Priority note (30 December 2026). No claim of novelty is made for this bound: discharging results for sparse graphs are old and the journal literature has not been searched. The nearest earlier result we found is one degree lower: according to its abstract, Chang, Jing, Wang and Wu (Acta Math. Appl. Sin. Engl. Ser. 37 (2021), 738-746, [doi 10.1007/s10255-021-1039-3](https://doi.org/10.1007/s10255-021-1039-3); article not opened) prove that every graph G with maximum degree 6 and mad(G) < 23/5 admits an 8-total-colouring.

# Problem 294: Total Coloring Conjecture (discharging bound for 7 <= Delta <= 12)

- Status: solved in part (`part`, `math.CO`, Sig 5/5)
- Source: M. Behzad (Ph.D. thesis, Michigan State University, 1965); V. G. Vizing (Russian Math. Surveys 23 (1968), no. 6, 125-141); recent reference analyzed: E. Zhu, R. Su, and C. Liu, "Packing maximal matchings in regular graphs and the degree-six case of the Total Coloring Conjecture", `arXiv:2612.22113v2` (28 Dec 2026)
- Edition: `v53.230`
- Verification: independently audited in `swarm6/gate/total-coloring-1965/GATE.md` (verdict `PASS`, 30 December 2026; ledger `V-11341`). No Lean 4 formalisation yet.

## Files

- `PROOF.md`: literature audit through 29 December 2026 (including verbatim analysis of `arXiv:2612.22113v2` for `Delta = 7` and December 2026 preprints by Wu and Peng and by Chen, Folz, and Shan), self-contained discharging proof for `7 <= D <= 12` (Lemma A, Lemma B, discharging rules R1 and R2, and sharpness witness at `D = 7`), and open next steps.

## Summary

The Total Coloring Conjecture (Behzad 1965; Vizing 1968) asserts that every finite simple graph `G` satisfies `chi''(G) <= Delta(G) + 2`. As of 29 December 2026, the conjecture is settled for `Delta <= 6` (Wu and Peng, Hexagon `2612.00547v2`; Zhu, Su, and Liu, `arXiv:2612.22113v2`) and for sufficiently large `Delta >= Delta_0` (Chen, Folz, and Shan, `arXiv:2612.22204v2`), as well as for all planar graphs. The general case at `Delta = 7` and bounded intermediate degrees `7 <= Delta < Delta_0` remains open.

Section 3 proves an elementary, computer-free discharging bound scoped to the six finite degrees `7 <= D <= 12`: for every finite simple graph `G` with `Delta(G) <= D`, if

    mad(G) < min(5, (6D - 6) / (D + 1)),

then `chi''(G) <= D + 2`. In particular, for `D = 7`, `Delta(G) <= 7` and `mad(G) < 9/2 = 4.5` imply `chi''(G) <= 9` (compared to the classical threshold `sqrt(14) = 3.7417`). For `D = 8, 9, 10, 11, 12`, the threshold is `14/3`, `24/5`, `54/11`, `5`, and `5`, respectively (versus `sqrt(2D) = 4.0000, 4.2426, 4.4721, 4.6904, 4.8990`).

For all `D >= 13`, the bound is strictly superseded by O. V. Borodin, A. V. Kostochka, and D. R. Woodall (J. Combin. Theory Ser. B 71 (1997), 184-204) and D. R. Woodall (Discrete Math. 310 (2010), 1167-1171), who prove that every loopless multigraph with `Delta(G) <= D` (`D >= 3`, `D != 5`) and `mad(G) <= sqrt(2D)` satisfies the stronger list-total bound `chi''(G) <= ch''(G) <= D + 1 < D + 2` (with `sqrt(2D) >= sqrt(26) = 5.0990 > 5` for `D >= 13`). Moreover, `mad(G) < 5` implies 4-degeneracy, and S. Isobe, X. Zhou, and T. Nishizeki (Combinatorica 27 (2007), 167-182) prove `chi''(G) = Delta(G) + 1` for 4-degenerate graphs whenever `Delta(G) >= 19`.

For `D = 7`, the class `{G : Delta(G) <= 7, mad(G) < 9/2}` strictly contains `{G : Delta(G) <= 7, mad(G) < 4}` and is incomparable with the class of 3-degenerate graphs of maximum degree at most 7 (witnessed by `K_5` in one direction, since `mad(K_5) = 4 < 9/2` and `delta(K_5) = 4 > 3`, and by an 11-vertex, 27-edge 3-degenerate graph `G_11` with `Delta(G_11) = 7` and `mad(G_11) = 54/11 > 9/2` in the other). It contains graphs of arbitrary genus, arbitrarily many triangles and `K_4` subgraphs, and copies of `K_5`.

The unrestricted Total Coloring Conjecture remains open for general simple graphs at `Delta = 7` (and bounded intermediate degrees `7 <= Delta < Delta_0`).
