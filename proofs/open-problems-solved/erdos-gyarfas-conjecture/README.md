# Problem 295: Erdos-Gyarfas conjecture (tightened logarithmic girth bound under linear degree deficit)

- Status: solved in part (`part`, `math.CO`, Sig 5/5)
- Source: P. Erdos (Discrete Math. 165-166 (1997), 227-231; posed with A. Gyarfas in 1995); recent reference extended: F. Ma, "The Erdos-Gyarfas Conjecture for Graphs of Large Girth", `arXiv:2612.42014v1` (25 Dec 2026)
- Edition: `v53.231`
- Verification: independently audited in `swarm6/gate/erdos-gyarfas-1995/GATE.md` (verdict `PASS`, 30 December 2026; ledger `V-11342`). No Lean 4 formalisation yet.

## Files

- `PROOF.md`: literature audit through 30 December 2026 (including F. Ma `arXiv:2612.42014v1`, D. Garcia `arXiv:2609.04686v1`, J. Tranquilli `arXiv:2608.02675v1`, RA fangtang `hexagon:2612.04340v1` and `hexagon:2612.07229v1`, J. Klaise `10.5281/zenodo.25327729`, M. Devine `10.5281/zenodo.25637305`, A. Voskresenskii `10.5281/zenodo.25640356`, and C. Kwok `10.5281/zenodo.25749060`), self-contained proof tightening Theorem 1.4(ii) of `arXiv:2612.42014v1`, and exact C search over 36,675 structured and random cubic and cubic bipartite graphs at order `n = 24..100`.

## Summary

The Erdos-Gyarfas conjecture (1995/1997) asks whether every finite simple graph of minimum degree at least 3 contains a simple cycle of length `2^k` for some integer `k >= 2`. In December 2026, two works established constant-girth theorems at `Z(G) = 0` or under sublinear degree deficit: RA fangtang (`hexagon:2612.07229v1`, Zenodo `10.5281/zenodo.25596411`, 24 Dec 2026; minimal core girth at least 487 under sublinear defect `b(W) <= |W| / (100 log_2(2|W|))`, with a 12-module, 11,652-line zero-`sorry` Lean 4 + Mathlib proof) and F. Ma (`arXiv:2612.42014v1`, Theorem 1.4(i), 25 Dec 2026; sublinear defect `Z(G) <= n / (100 (1 + log log(en)))`). For small orders and `f(k)`, December 2026 Zenodo deposits record M. Devine (`10.5281/zenodo.25637305`, 25 Dec 2026, updating `10.5281/zenodo.25376671`, order `n <= 71`), A. Voskresenskii (`10.5281/zenodo.25640356`, 25 Dec 2026, `f(5) <= 378` and `f(6) <= 8980`), and C. Kwok (`10.5281/zenodo.25749060`, 29 Dec 2026, Lean 4 formalization and certificates for modular cubic Cayley graphs).

Section 3 works strictly in the linear degree-deficit regime `Z(G) = sum_v (3 - d_G(v))_+ <= n / 200` of Ma's Theorem 1.4(ii), where constant-girth sublinear-defect theorems do not apply (Lemma 2.1(d) of `hexagon:2612.07229v1` multiplies initial defect by `2^201`). Under the identical linear deficit bound `Z(G) <= n / 200` and `f(m) = 0.005 + 0.001 / log(em)`, there exists an absolute integer `n_0` such that for every finite simple graph `G` of order `n >= n_0` and girth at least `g`, setting `t = log |V(H)|` for a minimum-order nonempty induced subgraph `H` with `Z(H) <= |V(H)| f(|V(H)|)` gives `3g / 10 <= t <= log n` and:

- (a) if `g >= 720 log log n`, then `G` contains a simple cycle of length `2^j` with `200 w^2 <= 2^j < 400 w^2`, where `w = ceil(1.2 * 10^5 t^3) + 2` (tightening Ma's `5000 log log n` by a factor of `5000 / 720 = 125 / 18 = 6.944...`, valid uniformly for `log t >= 1365`);
- (b) if `g >= 1010 log log n`, then `[t^7, t^8] intersect 2Z` is contained in `L(G)` (using `(r_1, r_2, R_0) = (ceil(67.7 log t), ceil(57.5 log t), ceil(251 log t))` and `w = ceil(1.2 * 10^5 t^3) + 2`, valid uniformly for `log t >= 30`);
- (c) if `g >= 1300 log log n`, then `[t^9, t^10] intersect 2Z` is contained in `L(G)` (tightening Ma's `5000 log log n` for `[t^9, t^10]` by a factor of `50 / 13 = 3.846...`, using `(r_1, r_2, R_0) = (ceil(83.3 log t), ceil(78.4 log t), ceil(324 log t))`, valid uniformly for `log t >= 18`).

As a direct corollary (tightening Ma's Corollary 6.1), in any `n`-vertex counterexample to the Erdos-Gyarfas conjecture with `delta(G) >= 3` and `n >= n_0`, every edge set meeting all cycles of length `< 720 log log n` has size `> n / 400`.

The unrestricted Erdos-Gyarfas conjecture remains open.
