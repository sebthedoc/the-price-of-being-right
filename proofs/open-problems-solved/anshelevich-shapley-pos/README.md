# anshelevich-shapley-pos

Undirected Shapley network design games: improved Price of Stability lower bound via a 5-chord recursive gadget.

- Problem number: 297 (`part`, `cs.GT / econ.TH`, Sig 5/5)
- Edition: `v53.233` (29 December 2026, 23:57 UTC)
- Audit: `swarm6/gate/anshelevich-pos-v2/GATE.md` (verdict `PASS`, ledger `V-11344`)
- Formalization status: zero-float Python `fractions.Fraction` verification (`certify_34543.py`) and independent 2520-scaled integer plus Farkas dual verification; no Lean 4 Mathlib build in this folder yet.

## Result

On the 10-vertex, 14-edge macro-gadget `p5_34543` with `m = 9` floor segments, `p = 5` chords `(0,3), (1,5), (2,7), (4,8), (6,9)` of lengths `(3, 4, 5, 4, 3)`, unconditional external threshold `H = 3`, and series parameter `k = 6`:

- Asymptotic supremum lower bound: `sup PoS >= 8,220,618,327 / 3,430,544,777 = 2.396301130396235...` (exact Farkas dual LP optimality certificate over common denominator `D_0 = 4,545,338,014`).
- Strict interior rational witness (`D_1 = 10,000`): asymptotic ratio `18,061 / 7,552 = 2.391551906780...`.
- Finite-depth instances at `epsilon = 1`, `k = 6`: `PoS(G(3, 1)) >= 9,262,256,431 / 3,906,250,000 = 2.371137646336` and `PoS(G(5, 1)) >= 3,647,351,899,074,529 / 1,525,878,906,250,000 = 2.390328540577...`.

Audit note on the chord-confinement guard: in `chord_confined_step` for `p = 5` and `k = 6`, bounding `|Ext_{q_1}| <= p = 5` across the `k - 1 = 5` other series gadgets yields the exact sufficient requirement `y_r / (6 * alpha) < 5 / 30 = 1 / 6 = 0.166666...` (equivalently `y_r < alpha`), sharper than the `p = 4` constant `5 / 24` printed in `PROOF.md` Section 4 and `certify_34543.py`. Both certified rational endpoints satisfy `< 1 / 6` strictly (`0.126311` at `x_0` and `0.126225` at `x_1`).

## Prior Work and Credits

- Bilo, Caragiannis, Fanelli, and Monaco (2010/2013): prior peer-reviewed constant lower bound `348 / 155 = 2.245161290323...`.
- Mamageishvili (`arXiv:2612.09624v1`, 6 Dec 2026): re-confirmed the `348 / 155` published baseline.
- Tanaka (`hexagon:2612.03959v1`, Dec 2026) and `tomato414941/truth-mines` (`TruthMines/Results/ShapleyNetworkDesignPoS`, commit `1ff5b838c9bf`, 29 Dec 2026): Lean 4 formalized lower bound `39,745,444 / 17,025,863 = 2.334415823738...` and finite game `posGame 8 1 > 7/3`.
- Prior internal 4-chord gadget `p4_3443`: `9,005,268,423 / 3,817,609,580 = 2.358876211485...`.

## What Remains Open

The general `O(1)` upper bound conjecture for undirected Shapley network design games remains open. Porting `p5_34543` into Lean 4 (`TruthMines/Results/ShapleyNetworkDesignPoS`) also remains open.

## Files

- `PROOF.md`: full report (public copy sanitized of local home-directory paths, `SHA-256 121927cfd45c55c34f821d0454e82661a4b0753a7da8ee4ffa2f4b3923d6e252`; audited source `SHA-256 1bba7e0b5e9392c5bce6c57fba2659553d1685685d8a53931c9d38e73014e97b`).
- `certify_34543.py`: exact zero-float Python `fractions.Fraction` certificate script (public copy sanitized of local `sys.path` home directory, `SHA-256 47b011af3a17b55e295ca4c926221f3a44a7429ff002d36c422ce77a24f843c3`; audited source `SHA-256 34706b314625f58c86a4051ee472830060804d0c477fb9fedac61687becb340a`).

Companion package: [github.com/sebthedoc/anshelevich-shapley-pos](https://github.com/sebthedoc/anshelevich-shapley-pos) (Zenodo DOI [10.5281/zenodo.25773153](https://doi.org/10.5281/zenodo.25773153)).
