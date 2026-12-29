# feng-et-al-torsion-multiplier-conjecture (Problem 281, part)

Source: Tao Feng, Lihong Kang, Lukas Kölsch, Bernhard Schmidt, and Qing Xiang, "Counterexamples to the multiplier conjecture for abelian difference sets", `arXiv:2612.09665v2` (`math.CO`, updated 11 Dec 2026), Conjecture 7.1, p. 12.

Status: solved in part (`math.CO`, Sig 5/5, Edition `v53.217`). Independently audited in `swarm6/gate/feng-multiplier/GATE.md` (verdict `PASS`, 29 December 2026) and recorded in `verification/ledger/` as `V-11328`. No Lean 4 formalisation yet.

Summary:
- Proves Theorem A (decomposition-group and self-conjugacy criterion for torsion multipliers) without assuming `gcd(v, n) = 1`, together with the self-conjugate corollary: if every prime `q != p` dividing `n` satisfies either `q^j = -1 (mod e_q)` or `p = q^j (mod e_q)` for some `j >= 0` (where `e_q` is the `q`-free part of `exp(G)`), then `p` is a torsion multiplier of `D`.
- Applies Theorem A unconditionally to the non-classical counterexample family `McFc(q=5, d=1, m=2)` with `(v, k, lambda) = (147350, 121945, 100920)` in `G = Z_5^2 x Z_5894` (`n = 21025 = 5^2 * 29^2`, `p = 29`, `e_5 = 5894`, `5^105 = -1 mod 5894`, `n_1 = 841 <= lambda`).
- Covers `459/1047` feasible parameter quadruples (43.8%) for `v <= 5000`, `k <= v/2`, `gcd(v, n) > 1`, `p | n`, `p` not dividing `v`, including `434` (41.5%) where the Second Multiplier Theorem does not apply. Mutually exclusive counts over all 459: `90` only (i), `207` only (ii), `147` both, `15` genuinely mixed.
- Reports direct construction and verification of the minimal classical-multiplier counterexample `(765, 192, 48)` in `G = Z_3^2 x Z_85` (`n = 144`, `p = 2`, intersection sizes `{32, 48, 64, 80}`, `9U in Z[G]` with coefficients in `{-1, 0, 1, 2}`, `U^5 = 1`).
- What remains open: general Conjecture 7.1.

Files:
- `PROOF.md`: complete proof of Theorem A and Corollary, `McFc` application, benchmark breakdown, `(765, 192, 48)` verification, and remaining open problem.
