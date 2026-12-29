# Problem 261: Randomized Gradient Descent Exponent Beyond log_3(118/29)

Status: part-solved (`part`). Edition v53.193.

Source: Benjamin Grimmer, Kevin Shu, and Alex L. Wang, "Randomized Stepsizes Accelerate Gradient Descent Beyond the Silver Rate", arXiv:2612.42935v1 (26 December 2026).

Question: Can randomized s-composable stepsize schedules for gradient descent on L-smooth convex functions achieve a convergence exponent strictly larger than Grimmer, Shu, and Wang's beta = log_3(118/29) ≈ 1.277420, and what is the optimal exponent?

Answer (in part): Yes, strictly larger. Using a generalized unequal-block 2-outcome composition lemma, we prove that beta = 129/100 = 1.290 holds for all K >= 1 (iteration count N = K - 1 >= 0) with deterministic weight W_1 = 1 and W_K = (97/100) * K^(129/100) for all K >= 2, beating log_3(118/29) ≈ 1.277420 by +0.012580. The optimal exponent itself remains open.

Files in this directory:
- [`RandGD.lean`](RandGD.lean): Lean 4 formalization of the generalized unequal-block 2-outcome algebraic identities over any real inner product space E, exact rational certificates for W_2 = 408/169, W_3 = 50883/12500, and W_5 = 6659/845, the exponent comparisons `gsw_lt_beta5`, `beta3_lt_beta5`, and `beta5_gt_1_282` (log_5(6659/845) ≈ 1.282676), and `schedLen_eq`. Compiles with exit code 0 using strictly standard axioms (see [`axioms.txt`](axioms.txt)).
- [`verify_1290.py`](verify_1290.py): exact Python `fractions.Fraction` interval-arithmetic certificate (zero rounding error) for the full strong induction beta = 129/100 = 1.290 across all K >= 1 (K = 1, K = 2, 3 <= K <= 17, 18 <= K <= 999, and 352 exact boxes covering all K >= 1000).
- [`PROOF.md`](PROOF.md): self-contained proof summary, verification scope, and limitations.
- [`axioms.txt`](axioms.txt): `#print axioms` output for all 20 checked declarations in `RandGD.lean`.

What is not yet in Lean 4: the K >= 1 beta = 1.290 strong-induction certificate (verified in exact Python `Fraction` arithmetic in `verify_1290.py`) and the full probability-space and gradient-descent semantics. The optimal exponent remains open.

Literature check (29 December 2026): searches found only Maxim Divilkovskiy, "Adaptive Gradient Descent Breaks the Silver Rate" (arXiv:2612.38130, December 2026), which achieves exponent 51/40 = 1.275, strictly below both log_3(118/29) ≈ 1.277420 and 1.290. No human expert has reviewed this result.
