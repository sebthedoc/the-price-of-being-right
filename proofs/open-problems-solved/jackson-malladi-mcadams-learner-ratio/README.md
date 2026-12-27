# Problem 234: Learning by word of mouth: the 4/3 bound conjectured by Jackson, Malladi and McAdams

**Source:** Jackson, Malladi and McAdams, arXiv:2608.18283, footnote 19 (Proposition 2); also arXiv:1812.03354, Proposition 4.

**Status:** Whole. Edition v53.103.

## Question

A message passes along one chain of people and may be dropped or changed on the way. A Bayesian learner is compared with three limited learners who follow simple rules (survival, content, naive). The authors prove that the Bayesian is right at most 3/2 times as often as the best of the three when the chain is longer than one step, and write in a footnote: "We conjecture that the bound is 4/3 for any t > 1."

## Answer

Yes, the conjecture is true. In the single-chain setting of Proposition 2 of Jackson, Malladi and McAdams (arXiv:2608.18283; also Proposition 4 of arXiv:1812.03354), for every chain length t >= 1 the Bayesian learner's probability of a correct guess is at most 4/3 times that of the best of the three limited learners (survival, content, naive). The constant 4/3 is the best possible at every t (a supremum, approached as the prior tends to 1/2 from above). We are not aware of an earlier proof.

## What Lean checks

`LearnerRatio.four_thirds`: the bound, also for asymmetric mutation with mu01 + mu10 <= 1. `LearnerRatio.sharp`: for every t >= 1 there are parameters with ratio exactly 2/(1+theta), so 4/3 cannot be lowered. `LearnerRatio.naive_needed`: without the naive learner the bound is false. No sorry; standard axioms only.

## Not formalised

That the ratio 4/3 is never attained is checked by hand and is not machine-checked.

## Limits

One chain only, as in Proposition 2. Nothing is claimed about several chains or the thresholds for multiple sources. The naive learner must be among the three.

## Files

- [`LearnerRatio.lean`](LearnerRatio.lean): the theorems and the model.
- [`RESULT.md`](RESULT.md): the proof in words.
- [`check.py`](check.py): exact finite checks.

The proof and the Lean file were made by AI and read by a second AI agent. No human referee has examined the work. The search for an earlier proof was limited: journal versions behind paywalls and citing papers were not checked systematically. The authors have not been contacted.
