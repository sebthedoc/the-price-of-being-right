# Release Notes: Edition v53.193

Date: 29 December 2026, 17:01 UTC

## Summary

New problem 261 (part-solved; Grimmer, Shu, and Wang 2026, arXiv:2612.42935v1, Theorem 1.2): using a generalized unequal-block 2-outcome composition lemma, exact Python `fractions.Fraction` interval arithmetic (`verify_1290.py`, zero rounding error) certifies randomized s-composable gradient descent schedules with exponent `beta = 129/100 = 1.290` for all `K >= 1` (`N = K - 1 >= 0`, `c = 97/100`), beating Grimmer, Shu, and Wang's `log_3(118/29) ≈ 1.277420` by `+0.012580`. `RandGD.lean` formalizes in Lean 4 (exit 0, strictly standard axioms) the generalized algebraic identities over any real inner product space `E`, exact rational certificates for `W_2 = 408/169`, `W_3 = 50883/12500`, and `W_5 = 6659/845`, `gsw_lt_beta5`, `beta3_lt_beta5`, `beta5_gt_1_282` (`log_5(6659/845) ≈ 1.282676`), and `schedLen_eq`. The `K >= 1` `beta = 1.290` induction and probability/gradient-descent semantics are not yet in Lean 4, and the optimal exponent remains open. Counts: 247 solved, 189 in full and 58 in part.

- [Problem 261](../proofs/open-problems-solved/grimmer-shu-wang-randomized-gd-exponent/README.md)
- [Lean proof](../proofs/open-problems-solved/grimmer-shu-wang-randomized-gd-exponent/RandGD.lean)
- [Exact rational certificate](../proofs/open-problems-solved/grimmer-shu-wang-randomized-gd-exponent/verify_1290.py)
