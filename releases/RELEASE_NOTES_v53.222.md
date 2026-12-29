# Release notes: v53.222

Date: 29 December 2026, 19:36 UTC

Problem 286 (`part`, `math.CO`, Sig 4/5): `kotsireas-liu-winterhof-ternary-legendre-pairs`.
Source: Ilias S. Kotsireas, Huaning Liu, and Arne Winterhof (2026), in `arXiv:2611.31067v1` (`math.CO`, 23 November 2026), Conjecture 10, p. 13.

- Constructs and verifies an explicit ternary Legendre pair (TLP) of length `l = 38`, found in `164.29 s` on one M4 core using a Galois-canonicalized 2-compression meet-in-the-middle solver (`mitm_u19_v2.c`, seed 777).
- Exact compositions `(12, 13, 13)` over `{0, 1, 2}` (sums `-1`), exact difference counts `(N_0(s), N_1(s), N_2(s)) = (24, 26, 26)`, and `PAF(A, s) + PAF(B, s) = -2` identically in `Z[xi_3]` for all `s = 1..37`.
- Explicit Butson-Hadamard matrix `BH(6, 78)` via Theorem 5 Part I and Corollary 6 satisfying `H H* = 78 I_78` exactly across all 6,084 entries in `Z[xi_6]`.
- Pure Lean 4 kernel-verified proof `Tlp38.lean` (sha256 `e90d0407a87a8fecc3922395cdf93f401ab49377a85df5a4a67ea1148f2c921d`, exit 0 in `4.965 s`, zero `sorry`, zero `native_decide`, zero extra axioms).
- Prior literature credit: Zenodo `24526883` (E.-J. Moreno-Mejia and H. Jimenez-Hernandez, 25 November 2026) resolves `l = 35, 41, 44`; length `38` was open.
- Remains open: general Conjecture 10 for all admissible lengths `l == -1 (mod 3)`, starting with `l = 47` and `l = 50`.
- Verification: independently audited in `swarm6/gate/kotsireas-tlp/GATE.md` (verdict `PASS`, 29 December 2026) and recorded in `verification/ledger/` as `V-11333`.
- Counts: 272 solved open problems (193 in full, 79 in part).

Links:
- [Problem 286 page](https://sebthedoc.github.io/the-price-of-being-right/solved/kotsireas-liu-winterhof-ternary-legendre-pairs.html)
- [PROOF.md](../proofs/open-problems-solved/kotsireas-liu-winterhof-ternary-legendre-pairs/PROOF.md)
- [Tlp38.lean](../proofs/open-problems-solved/kotsireas-liu-winterhof-ternary-legendre-pairs/Tlp38.lean)
- [README.md](../proofs/open-problems-solved/kotsireas-liu-winterhof-ternary-legendre-pairs/README.md)
