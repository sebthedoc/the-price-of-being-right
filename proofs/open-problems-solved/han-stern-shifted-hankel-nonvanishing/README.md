# Han (2026): Shifted Hankel determinants of Stern's diatomic sequence (Problem 278)

Status: solved in part (`part`), independently audited in `swarm6/gate/han-stern/GATE.md` (verdict `PARTIAL`, 29 December 2026; ledger `V-11325`). No Lean 4 formalisation yet.

Source: Guo-Niu Han, "Nonvanishing of the Hankel determinants of Stern's diatomic sequence", `arXiv:2612.26228v3` (`math.NT`, updated 21 Dec 2026; internal date line December 19, 2026), Section 5.1, Conjectures 5.1 and 5.2, p. 16.

## What is proved

1. Sufficiency direction of Conjecture 5.2 for all `a >= 0` (`l = 2^a`): via the block-linearity lemma `s(m * 2^a + r) = s(2^a - r) * s(m) + s(r) * s(m + 1)` and the explicit nonzero null vector `v_0 = -2, v_l = -1, v_{2l} = 1, v_{3l} = 1` (all other entries 0), the shifted Hankel matrix `M_a = (s(i + j + 2^a))_{0 <= i, j <= 3 * 2^a}` satisfies `M_a * v = 0`, so `det(M_a) = 0` for all `a >= 0`.
2. Independent Berlekamp-Massey verification (cross-checked against Gaussian elimination mod `p` for `p in {3, 5, 7, 1000000007}`, `n <= 60`): Conjecture 5.1 holds up to `n = 6,000` mod `10^9 + 7` and `10^9 + 9` with unique zero `n = 4`; Conjecture 5.2 for `a = 1..4` holds up to `n = 1,500` mod `10^9 + 7` and `10^9 + 9` with unique zeros `7, 13, 25, 49` (extending Han's check from `n <= 1,000`).
3. Exact 2-adic valuation profile `d(n) = v_2(H_n(G)) - (n - 2)` reproduced over `Z/2^512Z` for `k = 1..65` (`n = 4..261`).

## What remains open

The necessity ("only if") directions of Conjecture 5.1 (`H_n(G) != 0` for all `n == 0, 1 (mod 4)` with `n >= 5`) and Conjecture 5.2 (for all `a >= 0`) remain open.

## Note on gate audit

The minor precision note from `GATE.md` in Section 3.3 is applied cleanly in [`PROOF.md`](PROOF.md): `d0 = 2` alone implies `d1 >= 2`, and `d1 >= 3` when `b` is also odd; integrality of `T = S/2` over `Z_2` is verified in exact rationals for `k = 1..12` and not proved for all `k`.
