> Priority note (30 December 2026). Answered earlier by others: J. Leake and A. Li, arXiv:2611.05228v1 (3 November 2026), Theorem 27, prove the constant 4/3 for random forests of any finite graph with any positive edge weights (Theorem 7 is the uniform case), which covers our bound, and I. Bolívar Centeno, doi:10.5281/zenodo.25341014 (17 December 2026), proves the smaller constant 76/75 for all edge weights and any two distinct edges. Our result (29 December 2026) came later and is weaker than the latter. It is not counted as solved here.

# purbhoo-negative-correlation-spanning-forests (Problem 283, part)

Source: Kevin Purbhoo, "Negative correlation for spanning forests", `arXiv:2612.21051v1` (`math.PR`, `math.CO`, 13 Dec 2026), Conjecture 1.1, p. 1.

Status: answered earlier by others, not counted as solved. (`math.PR`, `math.CO`, Sig 5/5, Edition `v53.219`). Independently audited in `swarm6/gate/purbhoo-forests/GATE.md` (verdict `PASS`, 29 December 2026) and recorded in `verification/ledger/` as `V-11330`. The companion repository has a partial Lean formalisation (the finite certificates and the last inequality step, not the theorem for graphs).

Summary:
- Proves `(4/3) * partial_{y_e} F_0(G; y) * partial_{y_f} F_0(G; y) >= F_0(G; y) * partial_{y_e} partial_{y_f} F_0(G; y)` for every finite graph `G` (loops and parallel edges allowed), any pair of distinct edges `e, f`, and all `y >= 0`.
- In particular, `P[e in K and f in K] <= (4/3) * P[e in K] * P[f in K]` for a uniform random spanning forest `K` of `G`.
- Gives two exact rational certificates checked on all 15 set partitions of `{1, 2, 3, 4}`: Certificate 1 with zero auxiliary variables (`m = 0`, `Psi = id`, `b_e = b_f = 1/2`, `theta = (3/4, 1, 1, 1)`) and Certificate 2 with two auxiliary variables (`theta = (1, 1, 1, 3/4)`).
- Explains why Purbhoo missed `4/3`: Example 8.1 fixed `b_e = b_f = 1` with `m = 2` auxiliary vectors instead of testing the degenerate zero-auxiliary-variable case `m = 0`, `b_e = b_f = 1/2`.
- What remains open: Conjecture 1.1 itself (`Theta = 1` negative correlation for all non-adjacent edge pairs and all `y >= 0`).

Files:
- `PROOF.md`: complete proof write-up for both certificates and audit against `arXiv:2612.21051v1`.
- `verify_four_thirds.py`: standalone exact rational verifier (`fractions.Fraction`, standard library only, exit 0).

Companion package: [github.com/sebthedoc/purbhoo-four-thirds](https://github.com/sebthedoc/purbhoo-four-thirds) (Zenodo DOI [10.5281/zenodo.25801369](https://doi.org/10.5281/zenodo.25801369)).
