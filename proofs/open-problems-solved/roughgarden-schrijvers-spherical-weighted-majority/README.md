# Problem 230: Selfish experts: under the spherical scoring rule the constant of deterministic weighted majority is 2 + √2

**Source:** Roughgarden and Schrijvers, arXiv:1702.03615, Theorem 12, Lemma 20 and Section 7.

**Status:** Whole. Edition v53.85.

## Answer

It is exactly 2 + √2: a different family of instances shows that the upper bound of Theorem 12 cannot be improved. The bound is tight only as the number of experts grows, with a learning rate that stays fixed over the horizon.

## What Lean checks

`SelfishExperts.spherical_lower` and `SelfishExperts.spherical_upper`, with the standard axioms only.

## The best symmetric rule

For deterministic weighted majority with multiplicative updates, take the class of symmetric proper scoring rules, normalised to penalty 0 at loss 0 and 1 at loss 1, and a fixed learning rate. Let k = 1 - m/2, where the numbers a and m solve m log(2a) = -(1 + log(1 - a)) and -log(1 - a) - a + m(1 - a) = 1. Lower bound (`SelfishExperts.lower_general`): for every rule of the class, every learning rate in (0,1), every factor below 1/k and every additive constant, there are experts and outcomes on which the number of mistakes exceeds that factor times the loss of one expert plus the constant. Upper bound (second half of `SelfishExperts.exact_constant`): one strictly proper rule makes, at learning rate eta below 1/2, at most (-log(1 - eta)/eta) times the loss of the best expert divided by k, plus log n / (eta k). This factor tends to 1/k as eta tends to zero. Lean also shows 3.18 < 1/k < 3.21; the value 3.1916 is a numerical evaluation of 1/k.

## Limits

For the spherical rule: tight only as the number of experts grows: it is a supremum over the number of experts, not the constant for each number. The Lean statement keeps the learning rate fixed over the horizon. Randomised algorithms are not covered. The new result is for symmetric proper rules only. The lower bound needs many experts and is for a fixed learning rate. 1/k is approached as the learning rate tends to zero; it is not shown to be attained at any fixed rate, and the constant of a given rule at a given rate is not determined. Asymmetric rules, time-varying learning rates, randomised algorithms and updates that are not multiplicative are not covered, so the question of the paper about all truthful rules is only partly answered. The search for earlier work was not exhaustive.


## Files

- [`SelfishExperts.lean`](SelfishExperts.lean)
- [`ExactConstant.lean`](ExactConstant.lean): the best constant over symmetric proper rules.

The statement check and the search for an earlier answer were made by AI. No human referee has examined the work.
