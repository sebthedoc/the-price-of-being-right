# Problem 230: Selfish experts: under the spherical scoring rule the constant of deterministic weighted majority is 2 + √2

**Source:** Roughgarden and Schrijvers, arXiv:1702.03615, Theorem 12, Lemma 20 and Section 7.

**Status:** Whole. Edition v53.85.

## Answer

It is exactly 2 + √2: a different family of instances shows that the upper bound of Theorem 12 cannot be improved. The bound is tight only as the number of experts grows, with a learning rate that stays fixed over the horizon.

## What Lean checks

`SelfishExperts.spherical_lower` and `SelfishExperts.spherical_upper`, with the standard axioms only.

## A better rule

`SelfishExperts.better_rule` gives a strictly proper scoring rule whose constant is at most 16/5, below 2 + √2, as the learning rate tends to zero. The value 3.1916 is numerical only, and the rule is not proved to be the best one.

## Limits

Tight only as the number of experts grows: it is a supremum over the number of experts, not the constant for each number. The Lean statement keeps the learning rate fixed over the horizon. Randomised algorithms are not covered. The search for earlier work was not exhaustive.


## Files

- [`SelfishExperts.lean`](SelfishExperts.lean)

The statement check and the search for an earlier answer were made by AI. No human referee has examined the work.
