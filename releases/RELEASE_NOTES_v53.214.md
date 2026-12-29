# Release notes: v53.214

Date: 29 December 2026

New open problem 278 (solved in part; `math.CO` / `math.NT`, Sig 5/5): Guo-Niu Han (2026), in arXiv:2612.26228v3 (updated 21 Dec 2026; internal date line December 19, 2026), Section 5.1, Conjectures 5.1 and 5.2, p. 16.

- Sufficiency direction of Conjecture 5.2 proved for all `a >= 0` (`l = 2^a`): block-linearity identity `s(m * 2^a + r) = s(2^a - r) * s(m) + s(r) * s(m + 1)` and explicit null vector `v_0 = -2, v_l = -1, v_{2l} = 1, v_{3l} = 1` prove `det(s(i + j + 2^a))_{0 <= i, j <= 3 * 2^a} = 0` for all `a >= 0`.
- Extended Berlekamp-Massey verification (cross-checked against Gaussian elimination mod `p` for `p in {3, 5, 7, 10^9 + 7}`, `n <= 60`): Conjecture 5.1 holds up to `n = 6,000` mod `10^9 + 7` and `10^9 + 9` with unique zero `n = 4`; Conjecture 5.2 for `a = 1..4` holds up to `n = 1,500` mod both primes with unique zeros `7, 13, 25, 49` (extending Han's check from `n <= 1,000`).
- Exact 2-adic valuation profile `d(n) = v_2(H_n(G)) - (n - 2)` reproduced over `Z/2^512Z` for `k = 1..65` (`n = 4..261`). Conditional Schur-complement interpretation verified in exact rationals for `k = 1..12` (minor prose fix from `GATE.md` applied cleanly in `PROOF.md`: `d0 = 2` alone implies `d1 >= 2`, and `d1 >= 3` when `b` is odd).
- What remains open: necessity ("only if") directions of Conjectures 5.1 and 5.2 for `n = 0, 1 (mod 4)`.
- Verification: independently audited in `swarm6/gate/han-stern/GATE.md` (verdict `PARTIAL`, 29 December 2026) and recorded in `verification/ledger/` as `V-11325`. No Lean 4 formalisation yet.
- Counts: 264 solved open problems (192 in full, 72 in part).

Links:
- [Problem 278 page](https://sebthedoc.github.io/the-price-of-being-right/solved/han-stern-shifted-hankel-nonvanishing.html)
- [PROOF.md](../proofs/open-problems-solved/han-stern-shifted-hankel-nonvanishing/PROOF.md)
- [README.md](../proofs/open-problems-solved/han-stern-shifted-hankel-nonvanishing/README.md)
