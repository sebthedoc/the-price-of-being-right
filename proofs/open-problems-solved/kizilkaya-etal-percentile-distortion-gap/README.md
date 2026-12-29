# Kizilkaya, Kalayci, Kempe, and Micha (2026): Percentile distortion gaps (Problem 275)

Status: solved in part (`part`), independently audited in `swarm6/gate/kizilkaya-dist/GATE.md` (verdict `PASS`, 29 December 2026; ledger `V-11322`). No Lean 4 formalisation yet.

Source: Fatih Erdem Kizilkaya, Yusuf Hakan Kalayci, David Kempe, and Evi Micha, "The Percentile Distortion of Asymmetric Maximal Lotteries and the Surprising Equivalence to the Caccetta-Haggkvist Conjecture", `arXiv:2612.20914v1` (submitted 13 Dec 2026, `cs.GT` / `cs.DM`, 45 pp.), Section 8, p. 24.

## Summary of proved results

- Result A (Self-Bonus ABC game `V_self(G)`): retaining `cost_d^alpha(j) = 1` gives an unconditionally valid LP upper bound `V_self(G) = min_{a in Delta_{U(G)}} max_{j in V} [3 + 2 sum_{(j,i) in E} a_i - 2 a_j]` for all `n`, all `alpha in [1/2, 1)`, and all ties (under the same zero-cost metric scaling convention as Theorem 1 of `arXiv:2612.20914v1`). A 3-line proof shows `max V_self = 3` for `m = 3`, closing the `m = 3` median gap `[3, 11/3]` exactly to `3` (upper bound unconditionally for every `n`; lower bound `3` in the worst-case sense over `n`). Exhaustive LP checks give `max V_self = 10/3` on all 729 labeled `m = 4` oriented digraphs, `max V_self = 7/2` on all 1,024 `m = 5` tournaments, and (extended during the gate audit) `max V_self = 7/2` on all 59,049 `m = 5` oriented digraphs with ties.
- Result B (`Clone(T_k)`, `Clone(C_s)`, dual bound): `V_self(Clone(T_k)) >= 4 - 2/m` algebraically, with exact LP equality `V_self = V_ABC = 4 - 2/m` for `k = 3, 5, 7, 9, 11` and `V_self = V_ABC = 3 + 2/s` for `Clone(C_s)` at `s = 3, 4, 5, 6`. When Bob's minimax strategy `b` is supported on `U(G)`, `V_self(G) <= 4 - 3 sum_k b_k^2 <= 4 - 3/m`.
- Result C (`p_6` lottery on `E_{3^t}`): for all `t >= 2` and all `alpha in [1/2, 2/3)`, the 6-candidate lottery `p_6` achieves distortion `<= 11/3`, strictly below both `5 - 2*(3/5) = 3.8` and Theorem 8's weighted-tournament lower bound `4 - 3/3^t -> 4`. On `E_9` (`t = 2`), exact MILP verification gives maximum distortion `10/3`, strictly below Theorem 8's `11/3`.
- Result D (cyclic metric tightness): Theorem 7's Fig. 3 metric matches Lemmas 10 and 11 simultaneously on all candidates of the cyclic election for `m = 3..7` and `alpha in {1/2, 3/5, 2/3, 3/4}`.

## What remains open

- General conjecture `V_self(G) <= 4 - 2/m` for all `m`.
- Asymptotic gap `[5 - 2 alpha, 3 + 2 / floor(1 / (1 - alpha))]`.
- Median (`alpha = 1/2`) finite-`m` gap `[4 - 4/m, 4 - 1/m]` (even `m`) and `[4 - 3/m, 4 - 1/m]` (odd `m`) for `m >= 6`.
- Lean 4 formalisation.

See [`PROOF.md`](PROOF.md) for the full proof.
