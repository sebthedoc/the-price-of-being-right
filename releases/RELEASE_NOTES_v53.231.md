# Release notes: v53.231

Date: 29 December 2026, 23:32 UTC

Problem 295 (`part`, `math.CO`, Sig 5/5): `erdos-gyarfas-conjecture`.
Source: P. Erdos (Discrete Math. 165-166 (1997), 227-231; posed with A. Gyarfas in 1995); recent reference extended: F. Ma, "The Erdos-Gyarfas Conjecture for Graphs of Large Girth", `arXiv:2612.42014v1` (25 Dec 2026).

- Section 3 Theorem, part (a) (linear degree-deficit regime `Z(G) <= n / 200`): there exists an absolute integer `n_0` such that for every finite simple graph `G` of order `n >= n_0`, girth `g >= 720 log log n`, and `Z(G) = sum_v (3 - d_G(v))_+ <= n / 200`, setting `t = log |V(H)|` for a minimum-order nonempty induced subgraph `H` with `Z(H) <= |V(H)| (0.005 + 0.001 / log(e |V(H)|))` gives `3g / 10 <= t <= log n` and a simple cycle of length `2^j` with `200 w^2 <= 2^j < 400 w^2`, where `w = ceil(1.2 * 10^5 t^3) + 2`. This tightens Ma's `5000 log log n` threshold by a factor of `5000 / 720 = 125 / 18 = 6.944...`, valid uniformly for `log t >= 1365`.
- Short-cycle edge-transversal corollary (tightening Ma Corollary 6.1): in any `n`-vertex counterexample with `delta(G) >= 3` and `n >= n_0`, every edge set meeting all cycles of length `< 720 log log n` has size `> n / 400`.
- Parts (b) and (c): `g >= 1010 log log n` gives `[t^7, t^8] intersect 2Z subseteq L(G)` (using `w = ceil(1.2 * 10^5 t^3) + 2` and `(r_1, r_2, R_0) = (ceil(67.7 log t), ceil(57.5 log t), ceil(251 log t))`, valid uniformly for `log t >= 30`), and `g >= 1300 log log n` gives `[t^9, t^10] intersect 2Z subseteq L(G)` (tightening Ma's `5000 log log n` for `[t^9, t^10]` by `50 / 13 = 3.846...`, valid uniformly for `log t >= 18`).
- Regime distinction and December 2026 literature: for `delta(G) >= 3` (`Z(G) = 0`) or sublinear defect, RA fangtang (`hexagon:2612.07229v1`, Zenodo `10.5281/zenodo.25596411`, 24 Dec 2026; minimal core girth `>= 487` with 12-module, 11,652-line zero-`sorry` Lean 4 + Mathlib proof) and Ma Theorem 1.4(i) establish constant-girth bounds independent of `n`; neither applies in the linear degree-deficit regime `Z(G) <= n / 200` (Lemma 2.1(d) of `hexagon:2612.07229v1` multiplies initial defect by `2^201`). Also cites `hexagon:2612.04340v1` (treewidth `<= 4` sharp bounds 16 and 32, no girth-deficit theorem), J. Klaise (`10.5281/zenodo.25327729`, cubic planar), M. Devine (`10.5281/zenodo.25637305`, `n <= 71`), A. Voskresenskii (`10.5281/zenodo.25640356`, `f(5) <= 378`, `f(6) <= 8980`), and C. Kwok (`10.5281/zenodo.25749060`, modular cubic Cayley graphs).
- Exact C search (Section 4): 36,675 structured and random cubic and cubic bipartite graphs tested at `n = 24..100`; zero counterexamples found (every tested graph contained a cycle of length 4, 8, or 16).
- Verification: independently audited in `swarm6/gate/erdos-gyarfas-1995/GATE.md` (verdict `PASS`, 30 December 2026) and recorded in `verification/ledger/` as `V-11342`. No Lean 4 formalisation yet.
- Counts: 284 entries = 281 solved open problems (194 in full, 87 in part) + 2 earlier + 1 withdrawn; 28 disagreements unchanged.

Links:
- [Problem 295 page](https://sebthedoc.github.io/the-price-of-being-right/solved/erdos-gyarfas-conjecture.html)
- [PROOF.md](../proofs/open-problems-solved/erdos-gyarfas-conjecture/PROOF.md)
- [README.md](../proofs/open-problems-solved/erdos-gyarfas-conjecture/README.md)
