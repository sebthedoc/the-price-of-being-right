# Release notes: v53.244

Date: 30 December 2026, 14:30 UTC

## Summary

Priority corrections from the second sweep: Problems 255, 277, 280 and 286 were answered earlier by others and are no longer counted (for 277 the earlier full proof is an unmerged Lean pull request and a separate public repository). Problem 285 is narrowed and cites the earlier work. The co-author in the Problem 283 notes is corrected to A. (Anqi) Li, whose paper with Leake covers that bound completely.

- Problem 255. An anonymous preprint, "Projection tests fail for three centred Gaussian components", https://zenodo.org/records/23284191 (10 October 2026), gives a centred planar Gaussian and a mixture of three, also with positive definite covariances, that satisfy (1.7) but are not ordered in convex order, so (1.5) and (1.6) both fail (we read the paper and did not check it). Our result (29 December 2026) came later. The Lean file here formalises a different example.
- Problem 280. I-Wei Tseng, https://zenodo.org/records/25090395 (11 December 2026), proves Conjecture 1.1 when one side has maximum degree at most 2, and when it has maximum degree 3 and theta >= 9, which is the range proved here (we read the paper and did not check it). Our result (29 December 2026) came later. The extremal family here, a blow-up of C_8, is not in that paper.
- Problem 286. Michael Hamor, https://github.com/michaelhamor/ternary-legendre-pair-38 (27 November 2026; https://doi.org/10.5281/zenodo.24593589), gives a ternary Legendre pair of length 38 with independent verifications and a census of five inequivalent pairs. Our result (29 December 2026) came later. The Lean file here checks our pair. The conjecture for every admissible length is not settled by either.
- Problem 277. The full Conjecture 6.6 has an earlier Lean proof in an unmerged pull request, https://github.com/the-omega-institute/trureturing/pull/46298 (opened 21 December 2026; still open on 30 December), and a public repository, https://github.com/mihai14feb/mira-albanes-remark-6-7, also states a Lean proof of it (added 24 December 2026). We compiled neither. Our partial families (29 December 2026) came later.
- Problem 285. I-Wei Tseng, https://zenodo.org/records/25175446 (14 December 2026), proves lambda_3 = (T - R)/2 when T + S - 2P <= 2(T - R) (we read the record). The second conjecture, on the Nash threshold, was proved in Lean on 4 December 2026, https://github.com/incrediblecrab/armchair-mathematics (results/prisoners-dilemma-state-cost-threshold), so it is not open. What remains ours: the bound lambda <= (T - R)/n for every non-defection semi-perfect equilibrium, and with it lambda_3 = (T - R)/2 in the rest of the regular regime, T + S - 2P > 2(T - R), for which we found no earlier proof.

The searches and source checks were made by AI and did not cover MathSciNet, zbMATH or journal sites. No person has reviewed them.
