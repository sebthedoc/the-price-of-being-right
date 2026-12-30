# Release notes: v53.230

> Priority note added in v53.242 (Problem 294). No claim of novelty is made for this bound: discharging results for sparse graphs are old and the journal literature has not been searched.

Date: 29 December 2026, 23:15 UTC

Problem 294 (`part`, `math.CO`, Sig 5/5): `total-coloring-conjecture`.
Source: M. Behzad (Ph.D. thesis, Michigan State University, 1965); V. G. Vizing (Russian Math. Surveys 23 (1968), no. 6, 125-141); recent reference analyzed: E. Zhu, R. Su, and C. Liu, "Packing maximal matchings in regular graphs and the degree-six case of the Total Coloring Conjecture", `arXiv:2612.22113v2` (28 Dec 2026).

- Section 3 Theorem (discharging bound for `7 <= D <= 12`): for every integer `7 <= D <= 12` and every finite simple graph `G` with `Delta(G) <= D`, `mad(G) < min(5, (6D - 6) / (D + 1))` implies `chi''(G) <= D + 2`. In particular, for `D = 7`, `Delta(G) <= 7` and `mad(G) < 9/2 = 4.5` imply `chi''(G) <= 9` (compared to the classical threshold `sqrt(14) = 3.7417`). For `D = 8, 9, 10, 11, 12`, the thresholds are `14/3`, `24/5`, `54/11`, `5`, and `5` (versus `sqrt(2D) = 4.0000, 4.2426, 4.4721, 4.6904, 4.8990`).
- Scope and classical supersession for `D >= 13`: for all `D >= 13`, the bound is strictly superseded by O. V. Borodin, A. V. Kostochka, and D. R. Woodall (J. Combin. Theory Ser. B 71 (1997), 184-204) and D. R. Woodall (Discrete Math. 310 (2010), 1167-1171), who prove the stronger list-total bound `chi''(G) <= ch''(G) <= D + 1 < D + 2` for loopless multigraphs with `mad(G) <= sqrt(2D)` (with `sqrt(26) = 5.0990 > 5` at `D = 13`), and by S. Isobe, X. Zhou, and T. Nishizeki (Combinatorica 27 (2007), 167-182), who prove `chi''(G) = Delta(G) + 1` for 4-degenerate graphs whenever `Delta(G) >= 19`.
- Class comparison at `D = 7`: `{G : Delta(G) <= 7, mad(G) < 9/2}` strictly contains `{G : Delta(G) <= 7, mad(G) < 4}` and is incomparable with the class of 3-degenerate graphs with `Delta(G) <= 7` (witnessed by `K_5` in one direction and an 11-vertex, 27-edge 3-degenerate graph `G_11` with `mad(G_11) = 54/11 > 9/2` in the other).
- Additional analysis: verbatim analysis of `arXiv:2612.22113v2` for `r = 7` (Section 2), exact discharging identity `t_3 - t_4 = m / 12 > 0`, 16-vertex `D = 7` sharpness witness (`mad(G) = 9/2`), and structural forcing observation at `n_3(v) = 5` (Section 4.3).
- Verification: independently audited in `swarm6/gate/total-coloring-1965/GATE.md` (verdict `PASS`, 30 December 2026) and recorded in `verification/ledger/` as `V-11341`. No Lean 4 formalisation yet.
- Counts: 283 entries = 280 solved open problems (194 in full, 86 in part) + 2 earlier + 1 withdrawn; 28 disagreements unchanged.

Links:
- [Problem 294 page](https://sebthedoc.github.io/the-price-of-being-right/solved/total-coloring-conjecture.html)
- [PROOF.md](../proofs/open-problems-solved/total-coloring-conjecture/PROOF.md)
- [README.md](../proofs/open-problems-solved/total-coloring-conjecture/README.md)
