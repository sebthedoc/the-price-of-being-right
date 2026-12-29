# Release notes: v53.233

Date: 29 December 2026, 23:57 UTC

## Summary

Edition v53.233 adds Problem 297 (`anshelevich-shapley-pos`, status `part`, `cs.GT / econ.TH`, Sig 5/5): an improved constant lower bound on the Price of Stability (PoS) of general multi-source undirected Shapley network design games using the 10-vertex, 14-edge alternating-coverage 5-chord gadget `p5_34543` (`m = 9`, `p = 5`, chords `(0,3), (1,5), (2,7), (4,8), (6,9)` of lengths `(3, 4, 5, 4, 3)`, unconditional external threshold `H = 3`, series parameter `k = 6`).

- Asymptotic supremum lower bound: `sup PoS >= 8,220,618,327 / 3,430,544,777 = 2.396301130396235...` (exact 14-multiplier rational Farkas dual LP optimality certificate over `D_0 = 4,545,338,014`).
- Strict interior rational witness (`D_1 = 10,000`): asymptotic ratio `18,061 / 7,552 = 2.391551906780...`.
- Finite-depth instances at `epsilon = 1`, `k = 6`: `PoS(G(3, 1)) >= 9,262,256,431 / 3,906,250,000 = 2.371137646336` and `PoS(G(5, 1)) >= 3,647,351,899,074,529 / 1,525,878,906,250,000 = 2.390328540577...`.
- Prior bounds exceeded: Bilo, Caragiannis, Fanelli, and Monaco (2010/2013, `348/155 = 2.245161`; re-confirmed in Mamageishvili `arXiv:2612.09624v1`), Tanaka (`hexagon:2612.03959v1`) and `tomato414941/truth-mines` (`39,745,444/17,025,863 = 2.334416`), and prior 4-chord gadget `p4_3443` (`9,005,268,423/3,817,609,580 = 2.358876`).
- Audit note: for `p = 5, k = 6`, the exact `chord_confined_step` guard is `y_r / (6 * alpha) < 5/30 = 1/6` (sharper than the looser `5/24` printed in `PROOF.md` Section 4 and `certify_34543.py`); both certified endpoints satisfy `< 1/6` strictly (`0.126311` and `0.126225`).
- What remains open: the general `O(1)` upper bound conjecture and a Lean 4 port of `p5_34543`.

## Verification and Counts

- Independent gate audit: `swarm6/gate/anshelevich-pos-v2/GATE.md` (verdict `PASS`, ledger `V-11344`).
- Exact zero-float certificate script included: `proofs/open-problems-solved/anshelevich-shapley-pos/certify_34543.py`.
- Updated counts: 286 entries = 283 solved (194 whole, 89 part) + 2 earlier + 1 withdrawn; 28 disagreements unchanged.

## Links

- [Problem 297 page](https://sebthedoc.github.io/the-price-of-being-right/solved/anshelevich-shapley-pos.html)
- [PROOF.md](../proofs/open-problems-solved/anshelevich-shapley-pos/PROOF.md)
- [certify_34543.py](../proofs/open-problems-solved/anshelevich-shapley-pos/certify_34543.py)
