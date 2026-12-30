> Priority note (30 December 2026). Answered earlier by others: I-Wei Tseng, https://zenodo.org/records/25090395 (11 December 2026), proves Conjecture 1.1 when one side has maximum degree at most 2, and when it has maximum degree 3 and theta >= 9, which is the range proved here (we read the paper and did not check it). Our result (29 December 2026) came later. The extremal family here, a blow-up of C_8, is not in that paper.

# adnan-wang-bipartite-ore-strong-edge-coloring (Problem 280, part)

Source: Eshal Adnan and Runze Wang, "Strong edge coloring of bipartite graphs with restricted Ore-degree", `arXiv:2612.15484v1` (`math.CO`, 9 Dec 2026), Conjecture 1.1, p. 2.

Status: solved in part (`math.CO`, Sig 5/5, Edition `v53.216`). Independently audited in `swarm6/gate/adnan-wang/GATE.md` (verdict `PASS`, 29 December 2026) and recorded in `verification/ledger/` as `V-11327`. No Lean 4 formalisation yet.

Summary:
- Proves Conjecture 1.1 (`chi'_s(G) <= floor(theta(G)^2 / 4)`) for all finite simple bipartite graphs with `min(Delta_A, Delta_B) <= 3` and Ore-degree `theta >= 9`, via induced deletion of `B_big = {v in B : d_G(v) >= floor(floor(theta^2 / 4) / 3) + 1}`, Theorem 1.5 of Huang, Yu, and Zhou (2017, `arXiv:1806.07017`, *Discrete Math.* 340(5):1143-1149), and greedy reinsertion using `c(a, b, theta) = (a - 1)(theta - a) + (b - 1)(theta - b)`.
- Combined with prior bounds (`theta <= 4` Lemma 3.1; `theta = 5` Wu and Lin 2008; `theta = 6` Nakprasit and Nakprasit 2015) and Lucas Daniel Flowers' self-contained Lean 4 / Mathlib formalization `PALOMAR-2026-12-19-000048` (`theta in {7, 8}`), this completes `min(Delta_A, Delta_B) <= 3` for all `theta >= 0`.
- Exhibits a balanced `C_8` blow-up extremal family attaining `chi'_s = chi'_{s,f} = floor(theta^2 / 4)` for all `theta >= 4` (verified for `theta` in `4..49`), containing induced `S_{1,1,3}` for all `theta >= 5`.
- Reports over 130,000 bipartite graphs tested with 0 counterexamples.
- What remains open: general Conjecture 1.1 for `min(Delta_A, Delta_B) >= 4` (`theta >= 7`).

Files:
- `PROOF.md`: complete proof, extremal family, computational summary, and remaining open regime.
