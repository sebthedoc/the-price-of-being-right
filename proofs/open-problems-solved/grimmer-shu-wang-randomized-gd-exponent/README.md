> Priority note (30 December 2026). Answered earlier by others: the source itself, Grimmer, Shu and Wang, arXiv:2612.42935v1 (26 December 2026), p. 4, states without proof that they found an exponent of at least 1.32, which is larger than the 1.29 proved here. Our result is dated 29 December 2026. The Lean file proves the weaker bound 1.29.

# Problem 261: Randomized Gradient Descent Exponent Beyond log_3(118/29)

Status: part-solved (`part`). Edition v53.195 (originally added in v53.193; Lean 4 strong-induction certificate `RandGD1290.lean` added in v53.195).

Source: Benjamin Grimmer, Kevin Shu, and Alex L. Wang, "Randomized Stepsizes Accelerate Gradient Descent Beyond the Silver Rate", arXiv:2612.42935v1 (26 December 2026).

Question: Can randomized s-composable stepsize schedules for gradient descent on L-smooth convex functions achieve a convergence exponent strictly larger than Grimmer, Shu, and Wang's beta = log_3(118/29) ≈ 1.277420, and what is the optimal exponent?

Answer (in part): Yes, strictly larger. Using a generalized unequal-block 2-outcome composition lemma, we prove that beta = 129/100 = 1.290 holds for all K >= 1 (iteration count N = K - 1 >= 0) with deterministic weight W_1 = 1 and W_K = (97/100) * K^(129/100) for all K >= 2, beating log_3(118/29) ≈ 1.277420 by +0.012580. The optimal exponent itself remains open.

Files in this directory:
- [`RandGD.lean`](RandGD.lean): Lean 4 formalization of the generalized unequal-block 2-outcome algebraic identities over any real inner product space E, exact rational certificates for W_2 = 408/169, W_3 = 50883/12500, and W_5 = 6659/845, the exponent comparisons `gsw_lt_beta5`, `beta3_lt_beta5`, and `beta5_gt_1_282` (log_5(6659/845) ≈ 1.282676), and `schedLen_eq`. Compiles with exit code 0 using strictly standard axioms (see [`axioms.txt`](axioms.txt)).
- [`RandGD1290.lean`](RandGD1290.lean): Lean 4 + Mathlib formalization of the full strong-induction certificate for beta = 129/100 = 1.290 across ALL K >= 1 (`base_K1`, `base_K2`, `checkValidQ_sound`, `certificate_1290_step`, `certificate_1290_all`). Compiles with exit code 0 (1m50s) using strictly `[propext, Classical.choice, Quot.sound]` (see [`axioms.txt`](axioms.txt)).
- [`verify_1290.py`](verify_1290.py): exact Python `fractions.Fraction` interval-arithmetic certificate (zero rounding error) for the full strong induction beta = 129/100 = 1.290 across all K >= 1 (K = 1, K = 2, 3 <= K <= 17, 18 <= K <= 999, and 352 exact boxes covering all K >= 1000).
- [`PROOF.md`](PROOF.md): self-contained proof summary, verification scope, and limitations.
- [`axioms.txt`](axioms.txt): `#print axioms` output for all 20 checked declarations in `RandGD.lean` and all 5 checked declarations in `RandGD1290.lean`.

What is not yet in Lean 4: the full probability-space and gradient-descent semantics (including Theorem 3.1 of arXiv:2612.42935v1), which remain analytic. The optimal exponent itself remains open.

Literature check (29 December 2026): searches found only Maxim Divilkovskiy, "Adaptive Gradient Descent Breaks the Silver Rate" (arXiv:2612.38130, December 2026), which achieves exponent 51/40 = 1.275, strictly below both log_3(118/29) ≈ 1.277420 and 1.290. No human expert has reviewed this result.
