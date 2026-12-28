# Problem 250: Which of two forecasters is better, when forecasts look several steps ahead?

**Status:** Part. Edition v53.163.

**Source:** Y. J. Choe and A. Ramdas, "Comparing Sequential Forecasters", [arXiv:2110.00115](https://arxiv.org/abs/2110.00115), version 6, section 6: "Constructing a more powerful e-process and also a CS for the lagged weak null remains a challenging problem."

*The question.* Two forecasters each say today what will happen in, say, five days. We want to follow the difference of their scores and stop whenever we like, without being fooled by chance. Forecasts made less than five days apart overlap, which makes this harder than for one-day forecasts. The hypothesis to be tested is that the first forecaster has, on average over all days so far, not been expected to do better. The authors asked for a more powerful test of this kind and for a running confidence interval.

*The answer.* In part. For bounded score differences we give a test and a running confidence interval that use all forecasts together, where a usual way divides them into as many separate groups as there are steps. The comparison is with a pooled version of the grouping, and both tests are tuned to the difference to be found. When that difference is small and the score differences of overlapping forecasts are uncorrelated or negatively correlated, evidence builds up faster than with the groups. When they are clearly positively correlated (for two-day forecasts, a correlation above 0.35) it builds up more slowly. The average of the two tests is also valid, and its value is at every time at least half of that of the better one.

*What it does not say.* The new test is not the best in every case, and overlapping forecasts may well have positively correlated score differences. In short samples the interval can be wider than the one from groups. With one fixed setting it does not narrow to zero however long one watches. It is not shown to be tight. We have tried it on simulated forecasts only.

*Lean.* Lean checks that the test and the grouped test are valid, the confidence interval, the average, and that evidence builds up faster than with the pooled groups when a stated condition on the variances holds, including the case of independent scores with a small difference. That the condition holds for negative correlations, that the grouped test is faster for clearly positive correlations, and the statements about short samples and simulations are not checked in Lean. The file is [Main.lean](Main.lean); the proofs in words are in [PROOF.md](PROOF.md).

*What was known before.* An anonymous, unrefereed note, "Anytime comparison of overlapping forecasts" (Zenodo 25215361, 14 December 2026), reported that the test printed for this hypothesis in the appendix of the paper can fail, and gave the first valid test and confidence interval for it that we know of. It also states that its interval has the best possible width in the worst case, which we have not checked. Our gain is on particular kinds of data, not in the worst case. Dividing into groups is due to earlier authors, among them Arnold, Henzi and Ziegel, and Choe and Ramdas. The mathematical identity behind the new test is a known square-root factorisation (Henzinger and Upadhyay, arXiv:2412.02840).

## Files

- [`PROOF.md`](PROOF.md)
- [`Main.lean`](Main.lean)
- [`axioms.txt`](axioms.txt)
