# Release notes: v53.217

Date: 29 December 2026 (19:09 UTC)

Problem 281 (`part`, `math.CO`, Sig 5/5): `feng-et-al-torsion-multiplier-conjecture`.
Source: Tao Feng, Lihong Kang, Lukas Kölsch, Bernhard Schmidt, and Qing Xiang (2026), in `arXiv:2612.09665v2` (updated 11 Dec 2026), Conjecture 7.1, p. 12.

- Theorem A (decomposition-group and self-conjugacy criterion, without assuming `gcd(v, n) = 1`): if every prime `q != p` dividing `n` satisfies either `q^j = -1 (mod e_q)` or `p = q^j (mod e_q)` for some `j >= 0` (where `e_q` is the `q`-free part of `exp(G)`), then `p` is a torsion multiplier of `D`. Corollary: if `n` is self-conjugate modulo `exp(G)`, every prime `p | n` with `p` not dividing `v` is a torsion multiplier of `D`.
- Application to `McFc(q=5, d=1, m=2)`: proves unconditionally that `p = 29` is a torsion multiplier of every `(147350, 121945, 100920)` difference set in any abelian group of exponent `29470` (`e_5 = 5894`, `5^105 = -1 mod 5894`), even though `p = 29` is not a classical multiplier and `n_1 = 841 <= lambda = 100920`.
- Coverage benchmark (`v <= 5000`, `k <= v/2`, `gcd(v, n) > 1`, `p | n`, `p` not dividing `v`): Theorem A covers `459/1047` quadruples (43.8%) even at worst-case exponent `e = v`, including `434` (41.5%) outside the Second Multiplier Theorem. Mutually exclusive counts across all 459: `90` only (i), `207` only (ii), `147` both, `15` genuinely mixed.
- Minimal classical-multiplier counterexample `(765, 192, 48)` in `Z_3^2 x Z_85` (`n = 144`, `p = 2`): directly constructed and verified (intersection sizes `{32, 48, 64, 80}`, `U` coefficients in `{-1/9, 0, 1/9, 2/9}`, `U^5 = 1`).
- What remains open: general Conjecture 7.1.
- Verification: independently audited in `swarm6/gate/feng-multiplier/GATE.md` (verdict `PASS`, 29 December 2026) and recorded in `verification/ledger/` as `V-11328`. Both minor non-substantive errata from `GATE.md` are applied cleanly in `PROOF.md`. No Lean 4 formalisation yet.
- Counts: 267 solved open problems (192 in full, 75 in part).

Links:
- [Problem 281 page](https://sebthedoc.github.io/the-price-of-being-right/solved/feng-et-al-torsion-multiplier-conjecture.html)
- [PROOF.md](../proofs/open-problems-solved/feng-et-al-torsion-multiplier-conjecture/PROOF.md)
- [README.md](../proofs/open-problems-solved/feng-et-al-torsion-multiplier-conjecture/README.md)
