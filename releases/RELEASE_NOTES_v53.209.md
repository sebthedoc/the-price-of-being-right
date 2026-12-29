# Release notes: v53.209

Date: 29 December 2026

New open problem 273 (solved in part; `cs.GT`, Sig 4/5): Zhen Zou (2026), in arXiv:2612.26146v2 (updated 17 Dec 2026), Section 6, p. 13 (`sections/sec_blocks_upper.tex`).

- Theorem A (sharpened general-dimension exponent): proves `min_{1 <= t <= T} G(p_t, q_t) <= (D/eta)^{O(1)} T^{-3 * 57^{-k(m,n)}}` where `D = m + n`, `s = mn + 1`, `H_0 = max(2(D+1)(D!)^2, D^4 D! D^{6D})`, and `k(m, n)` is the least positive integer satisfying `binom(k(2D+1) + s, s) * (2 + k + k log_2(H_0)) < 2^k`.
- Key tightenings of Appendix C: shortened clean-scale length `L = R^{19}` (with `N = R^{16}`), alternating schedule `L_i = R_i^{19}`, `R_{i+1} = L_i^3 = R_i^{57}`, exact formal variable count `s = mn + 1` with binomial monomial count `binom(k(2D+1) + s, s)`, and horizon cutoff at `L_{k-1} <= T`.
- Numerical impact: cuts `log_2(1 / p_d^{all})` by 16.2x at `d = 3` (`8929.1` to `552.5`), 18.9x at `d = 4` (`17702.6` to `937.5`), and 28.4x at `d = 50` (`5285795.9` to `186400.1`), and reduces the asymptotic constant in front of `d^2 log_2 d` from `32 log_2(400) = 276.6` down to `log_2(57) = 5.833` (47.4x improvement; `log_2(38) = 5.248` as `beta -> 2^+`).
- Still open: tightening `p_3^{all}, p_3^{int}` in `[1/28, 1/3]` and closing the asymptotic gap `2^{-O(d^2 log d)}` vs `2^{-Omega(d)}` for `d >= 4`.
- Verification: independently audited in `swarm6/gate/zou-omwu/GATE.md` (verdict `PASS`, 29 December 2026) and recorded in `verification/ledger/` as `V-11320`. Three minor non-blocking editorial notes from `GATE.md` (Appendix C lemma numbering, consistent 0-based indexing for `rho_i`, and even-integer rounding in the `beta -> 2^+` remark) are applied cleanly in `PROOF.md`. No Lean 4 formalisation yet.
- Counts: 259 solved open problems (191 in full, 68 in part).

Links:
- [Problem 273 page](https://sebthedoc.github.io/the-price-of-being-right/solved/zou-omwu-optimal-dimension-exponent.html)
- [PROOF.md](../proofs/open-problems-solved/zou-omwu-optimal-dimension-exponent/PROOF.md)
- [README.md](../proofs/open-problems-solved/zou-omwu-optimal-dimension-exponent/README.md)
