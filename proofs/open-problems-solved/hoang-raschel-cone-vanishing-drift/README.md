# Hoang and Raschel: Vanishing-Drift Cone Survival Conjecture (Partial Result)

Problem 272 in *The Price of Being Right* (Edition v53.208, status: `part`, `math.PR`, Sig 4/5).

Source: Viet Hung Hoang and Kilian Raschel, "Survival probabilities for random walks in cones: the vanishing-drift regime", arXiv:2612.30979v1 (submitted 18 Dec 2026, PDF dated 21 Dec 2026, 33 pp.), Section 1, p. 3, eq. (3).

## Summary

Conjecture (3) proposes that for a family of random walks in an open normal convex cone `C subset R^d` (`d >= 2`) with vanishing drift `d(t) = t m + o(t)` (`m` in the interior of `C`), the infinite survival probability satisfies `P_x(tau = inf) ~ kappa_{d,p} |d|^p V(x) h(d / |d|)` with `kappa_{d,p} = 2^{1-p} pi^{d/2} / Gamma(p + d/2)`.

While the general conjecture remains open, two elementary partial theorems hold in arbitrary dimension:

- Theorem A (product orthants `(0, inf)^d`, arbitrary `d >= 1`, no small-step restriction): for independent integer-valued coordinates with vanishing drift and limiting centered variance `sigma_i^2`, Wiener-Hopf factorization combined with the exact Dirichlet integral identity `kappa_{d,d} c_d^2 = 2^d` proves Conjecture (3) without any small-step assumption.
- Theorem B (Weyl chambers `A_{n-1}, B_n, D_n`, all `n >= 2`, synchronous `{-1, +1}^n` walks): exact determinantal martingale formulas and Mehta/Laguerre-Selberg integrals prove Conjecture (3) with exact constants `kappa_{n,p} c_W^2` (`1 / prod_{k=1}^{n-1} k!`, `2^n / prod_{k=0}^{n-1} (2k+1)!`, and `2^{n-1} / prod_{k=0}^{n-1} (2k)!`). The underlying exact alternating-sum survival formula is a known instance of Lecouvey, Lesigne, and Peigne (2012, *Proc. Lond. Math. Soc.* 104(2):323-358, Cor. 7.4.3), and conditioned transition probabilities as drift vanishes are studied in Despax (2018, *Markov Process. Relat. Fields* 24(5):733-758); Theorem B derives the vanishing-drift survival asymptotic matching Conjecture (3) with the exact Brownian constant `kappa_{n,p}` for all `n >= 2`.
- Still open: general normal convex cones, correlated covariances, and non-product step distributions.

## Files

- [`PROOF.md`](PROOF.md): complete technical write-up with verbatim Conjecture (3), exact constants table, proofs of Theorems A and B, prior-art attribution, and numerical verification summary including 80-digit `mpmath` checks.

## Verification Status

Independently audited in `swarm6/gate/hoang-raschel/GATE.md` (verdict `PARTIAL`, 29 December 2026: Theorems A and B pass with zero mathematical errors while the general conjecture remains open as reported) and recorded in `verification/ledger/` as `V-11319`. Independent Python checks verified all 11 `kappa_{d,p}` entries, the four infinite-family constant identities, and discrete harmonicity, boundary vanishing, and asymptotic convergence for `A_{n-1}, B_n, D_n` (`n = 2, 3, 4`), including 80-digit `mpmath` checks at `t = 0.001` for `B_3` (`0.99104484`), `B_4` (`0.98708990`), and `D_4` (`0.98827675`). No Lean 4 formalisation yet. The report and independent gate check were performed by AI agents; no human expert has reviewed this result.
