# Release notes: v53.208

Date: 29 December 2026

New open problem 272 (solved in part; `math.PR`, Sig 4/5): Viet Hung Hoang and Kilian Raschel (2026), in arXiv:2612.30979v1 (submitted 18 Dec 2026), Section 1, p. 3, eq. (3).

- Theorem A (product orthants `(0, inf)^d`, arbitrary `d >= 1`, no small-step restriction): proves Conjecture (3) for independent integer-valued coordinates via Wiener-Hopf factorization and the exact Dirichlet integral identity `kappa_{d,d} c_d^2 = 2^d`.
- Theorem B (Weyl chambers `A_{n-1}, B_n, D_n`, all `n >= 2`, synchronous `{-1, +1}^n` walks): derives the vanishing-drift survival asymptotic matching Conjecture (3) with exact constants `kappa_{n,p} c_W^2` via determinantal martingale formulas and Mehta/Laguerre-Selberg integrals. Prior-art context: the underlying exact alternating-sum survival formula is a known instance of Lecouvey, Lesigne, and Peigne (2012, *Proc. Lond. Math. Soc.* 104(2):323-358, Cor. 7.4.3), and conditioned transition probabilities as drift vanishes are studied in Despax (2018, *Markov Process. Relat. Fields* 24(5):733-758).
- Numerical verification: independent Python checks confirm all 11 `kappa_{d,p}` entries, the four infinite-family identities, and discrete harmonicity, boundary vanishing, and convergence for `n = 2, 3, 4`, including 80-digit `mpmath` checks at `t = 0.001` for `B_3` (`0.99104484`), `B_4` (`0.98708990`), and `D_4` (`0.98827675`).
- Still open: general normal convex cones, correlated covariances, and non-product step distributions.
- Verification: independently audited in `swarm6/gate/hoang-raschel/GATE.md` (verdict `PARTIAL`, 29 December 2026) and recorded in `verification/ledger/` as `V-11319`. No Lean 4 formalisation yet.
- Counts: 258 solved open problems (191 in full, 67 in part).

Links:
- [Problem 272 page](https://sebthedoc.github.io/the-price-of-being-right/solved/hoang-raschel-cone-vanishing-drift.html)
- [PROOF.md](../proofs/open-problems-solved/hoang-raschel-cone-vanishing-drift/PROOF.md)
- [README.md](../proofs/open-problems-solved/hoang-raschel-cone-vanishing-drift/README.md)
