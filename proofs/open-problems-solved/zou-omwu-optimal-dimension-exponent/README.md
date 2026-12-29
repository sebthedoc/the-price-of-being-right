# Zou: Optimal Dimension-Dependent Exponent for OMWU (Partial Result)

Problem 273 in *The Price of Being Right* (Edition v53.209, status: `part`, `cs.GT`, Sig 4/5).

Source: Zhen Zou, "Dimension-Dependent Best-Iterate Convergence of Optimistic Multiplicative Weights", arXiv:2612.26146v2 (cs.GT, submitted 16 Dec 2026, updated 17 Dec 2026), Section 6, p. 13 (`sections/sec_blocks_upper.tex`).

## Summary

The open question asks for the optimal dimension-dependent best-iterate convergence exponents `p_d^{all}` and `p_d^{int}` of optimistic multiplicative weights update (OMWU) in `d x d` zero-sum games from repeated uniform initialization.

While the optimal exponents remain open, Theorem A sharply tightens the explicit general-dimension lower bound of Theorem 3 in arXiv:2612.26146v2 without changing the clean-scale mechanism or prefactor order `(D/eta)^{O(1)}`:

- Theorem A proves `min_{1 <= t <= T} G(p_t, q_t) <= (D/eta)^{O(1)} T^{-3 * 57^{-k(m,n)}}`, where `k(m, n)` is the least positive integer satisfying `binom(k(2D+1) + s, s) * (2 + k + k log_2(H_0)) < 2^k` with `D = m + n` and exact formal variable count `s = mn + 1`.
- Three tightenings combine: shortening the clean-scale length from `L = R^{20}` to `L = R^{19}` (with `N = R^{16}`), replacing the skipped-scale schedule with the alternating schedule `L_i = R_i^{19}, R_{i+1} = L_i^3 = R_i^{57}`, and using the exact binomial monomial count in `s = mn + 1` variables together with the horizon cutoff `L_{k-1} <= T`.
- This reduces `log_2(1 / p_d^{all})` by 16.2x at `d = 3`, 18.9x at `d = 4`, and 28.4x at `d = 50`, and cuts the asymptotic constant in front of `d^2 log_2 d` from `32 log_2(400) = 276.603` down to `log_2(57) = 5.833` (a 47.4x improvement; and `log_2(38) = 5.248` as `beta -> 2^+` with an `eps`-dependent threshold).
- Still open: tightening `1/28 <= p_3^{all} <= p_3^{int} <= 1/3` and closing the asymptotic gap `2^{-O(d^2 log d)}` vs `2^{-Omega(d)}` for `d >= 4`.

## Files

- [`PROOF.md`](PROOF.md): complete technical write-up with verbatim open question, Theorem A, line-by-line proof incorporating all three minor editorial notes from `GATE.md`, numerical comparison table, and open gaps.

## Verification Status

Independently audited in `swarm6/gate/zou-omwu/GATE.md` (verdict `PASS`, 29 December 2026: Theorem A is mathematically valid, genuinely absent from arXiv:2612.26146v2, and numerically verified to every reported digit; the underlying open problem remains open) and recorded in `verification/ledger/` as `V-11320`. No Lean 4 formalisation yet. The report and independent gate check were performed by AI agents; no human expert has reviewed this result.
