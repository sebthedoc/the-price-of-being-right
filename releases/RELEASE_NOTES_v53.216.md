# Release notes: v53.216

Date: 29 December 2026

New open problem 280 (solved in part; `math.CO`, Sig 5/5): Eshal Adnan and Runze Wang (2026), in arXiv:2612.15484v1 (9 Dec 2026), Conjecture 1.1, p. 2.

- Partial theorem (`min(Delta_A, Delta_B) <= 3`, all `theta >= 9`): closes `theta in {9, 10, 11}` and all `theta >= 12` by deleting `B_big = {v in B : d_G(v) >= t + 1}` where `k = floor(theta^2 / 4)` and `t = floor(k / 3)`, applying Huang, Yu, and Zhou (2017, arXiv:1806.07017, *Discrete Math.* 340(5):1143-1149) Theorem 1.5 to the induced subgraph `H = G - B_big`, and reinserting edges incident to `B_big` greedily via `c(a, b, theta) = (a - 1)(theta - a) + (b - 1)(theta - b)` (max 19 <= 19 at `theta = 9`, 8 <= 24 at `theta = 10`, and `B_big` empty for `theta >= 11`). Together with prior bounds (`theta <= 4` Lemma 3.1; `theta = 5` Wu and Lin 2008; `theta = 6` Nakprasit and Nakprasit 2015) and Lucas Daniel Flowers' self-contained Lean 4 / Mathlib formalization `PALOMAR-2026-12-19-000048` (`theta in {7, 8}`), this completes `min(Delta_A, Delta_B) <= 3` for all `theta >= 0`.
- Balanced `C_8` blow-up extremal family: attains `chi'_s = chi'_{s,f} = floor(theta^2 / 4)` for all `theta >= 4` (verified in Python for `theta = 4..49`), containing induced `S_{1,1,3}` for all `theta >= 5`.
- Computational search: over 130,000 bipartite graphs tested with 0 counterexamples.
- What remains open: general Conjecture 1.1 for `min(Delta_A, Delta_B) >= 4` (`theta >= 7`).
- Verification: independently audited in `swarm6/gate/adnan-wang/GATE.md` (verdict `PASS`, 29 December 2026) and recorded in `verification/ledger/` as `V-11327`. Unlike Flowers' assumption-free Lean 4 proof for `theta in {7, 8}`, the `theta >= 9` proof relies on Huang, Yu, and Zhou (2017) Theorem 1.5. No Lean 4 formalisation yet.
- Counts: 266 solved open problems (192 in full, 74 in part).

Links:
- [Problem 280 page](https://sebthedoc.github.io/the-price-of-being-right/solved/adnan-wang-bipartite-ore-strong-edge-coloring.html)
- [PROOF.md](../proofs/open-problems-solved/adnan-wang-bipartite-ore-strong-edge-coloring/PROOF.md)
- [README.md](../proofs/open-problems-solved/adnan-wang-bipartite-ore-strong-edge-coloring/README.md)
