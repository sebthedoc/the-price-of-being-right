# Release notes: v53.211

Date: 29 December 2026

New open problem 275 (solved in part; `cs.GT`, Sig 4/5): Fatih Erdem Kizilkaya, Yusuf Hakan Kalayci, David Kempe, and Evi Micha (2026), in arXiv:2612.20914v1 (submitted 13 Dec 2026), Section 8, p. 24.

- Result A (Self-Bonus ABC game `V_self`): retaining `cost_d^alpha(j) = 1` gives an unconditionally valid LP upper bound for all `n`, all `alpha in [1/2, 1)`, and all ties (under Theorem 1's zero-cost metric scaling convention). Closes the `m = 3` median distortion gap `[3, 11/3]` exactly to `3` with a 3-line proof (upper bound unconditionally for every `n`; lower bound `3` in the worst-case sense over `n`). Exhaustive LP checks give `max V_self = 10/3` on all 729 labeled `m = 4` oriented digraphs and `max V_self = 7/2` on all 1,024 `m = 5` tournaments (extended by the gate audit to all 59,049 `m = 5` oriented digraphs with ties).
- Result B (`Clone(T_k)`, `Clone(C_s)`, dual bound): `V_self(Clone(T_k)) >= 4 - 2/m` algebraically, with exact LP equality `4 - 2/m` for `k = 3, 5, 7, 9, 11` and `3 + 2/s` for `Clone(C_s)` at `s = 3, 4, 5, 6`. When Bob's minimax strategy `b` is supported on `U(G)`, `V_self(G) <= 4 - 3 sum_k b_k^2 <= 4 - 3/m`.
- Result C (`p_6` lottery on `E_{3^t}`): for all `t >= 2` and all `alpha in [1/2, 2/3)`, the 6-candidate lottery `p_6` achieves distortion `<= 11/3`, strictly below both `5 - 2*(3/5) = 3.8` and Theorem 8's weighted-tournament lower bound `4 - 3/3^t -> 4`. On `E_9` (`t = 2`), exact MILP verification gives maximum distortion `10/3`, strictly below Theorem 8's `11/3`.
- Still open: general `V_self <= 4 - 2/m`, the asymptotic gap `[5 - 2 alpha, 3 + 2 / floor(1 / (1 - alpha))]`, and the median finite-`m` gap `[4 - 4/m, 4 - 1/m]` (even `m`) / `[4 - 3/m, 4 - 1/m]` (odd `m`) for `m >= 6`.
- Verification: independently audited in `swarm6/gate/kizilkaya-dist/GATE.md` (verdict `PASS`, 29 December 2026) and recorded in `verification/ledger/` as `V-11322`. No Lean 4 formalisation yet.
- Counts: 261 solved open problems (191 in full, 70 in part).

Links:
- [Problem 275 page](https://sebthedoc.github.io/the-price-of-being-right/solved/kizilkaya-etal-percentile-distortion-gap.html)
- [PROOF.md](../proofs/open-problems-solved/kizilkaya-etal-percentile-distortion-gap/PROOF.md)
- [README.md](../proofs/open-problems-solved/kizilkaya-etal-percentile-distortion-gap/README.md)
