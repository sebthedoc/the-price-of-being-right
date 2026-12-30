# Edition v53.195

> Priority note added in v53.242 (Problem 261). Answered earlier by others: the source itself, Grimmer, Shu and Wang, arXiv:2612.42935v1 (26 December 2026), p. 4, states without proof that they found an exponent of at least 1.32, which is larger than the 1.29 proved here. Our result is dated 29 December 2026. The Lean file proves the weaker bound 1.29.

Date: 29 December 2026, 17:17 UTC.

## Summary

Problem 261 (Grimmer, Shu, and Wang 2026, arXiv:2612.42935v1, Theorem 1.2; status remains `part`): added `RandGD1290.lean` (sha256 `463e22ef14a1f72c509225c037633de97dff4c50f3944913b9415571337f40f6`, 12287 lines), which formally verifies the full `beta = 129/100 = 1.290` strong-induction certificate for every integer `K >= 1` directly in Lean 4 + Mathlib (`certificate_1290_all`).

Compilation via `wave216-open-problem/lean_slot.sh` exited 0 in 1m50s with zero forbidden keywords (`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern`) in executable code. All five `#print axioms` checks (`RandGD1290.base_K1`, `RandGD1290.base_K2`, `RandGD1290.checkValidQ_sound`, `RandGD1290.certificate_1290_step`, `RandGD1290.certificate_1290_all`) depend strictly on `[propext, Classical.choice, Quot.sound]`.

Existing `RandGD.lean` and `verify_1290.py` are kept unchanged as companion artifacts. Probability-space and gradient-descent semantics (including Theorem 3.1 of arXiv:2612.42935v1) remain analytic, and the optimal convergence exponent itself remains open.

Counts: 248 solved (190 in full and 58 in part).

## Links

- [Problem 261 page](https://sebthedoc.github.io/the-price-of-being-right/solved/grimmer-shu-wang-randomized-gd-exponent.html)
- [RandGD1290.lean](../proofs/open-problems-solved/grimmer-shu-wang-randomized-gd-exponent/RandGD1290.lean)
- [RandGD.lean](../proofs/open-problems-solved/grimmer-shu-wang-randomized-gd-exponent/RandGD.lean)
- [verify_1290.py](../proofs/open-problems-solved/grimmer-shu-wang-randomized-gd-exponent/verify_1290.py)
- [axioms.txt](../proofs/open-problems-solved/grimmer-shu-wang-randomized-gd-exponent/axioms.txt)
- [PROOF.md](../proofs/open-problems-solved/grimmer-shu-wang-randomized-gd-exponent/PROOF.md)
