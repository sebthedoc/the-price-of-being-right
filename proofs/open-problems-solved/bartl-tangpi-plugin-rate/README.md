# Problem 227: Plug-in estimation of risk measures: the rate of Proposition 2.5 of Bartl and Tangpi cannot be improved to N^(-1/(2q))

**Source:** Bartl and Tangpi, arXiv:2003.10479v2, after Proposition 2.5 (Mathematics of Operations Research 48(4), 2023).

**Status:** Whole. Edition v53.84; the matching lower bound was added in v53.88.

## Answer

No. With no hedging, G = {0}, and bounded F, the plug-in error of a q-regular law-invariant convex risk measure is at most a constant times N^(-min(1/q, 1/2)), and for every q > 1 some q-regular risk measure attains this exponent. The authors pose this as an open question. It is a modest result with a short, elementary proof.

## What Lean checks

`RiskRate.plugin_rate`, the upper bound; `RiskRate.not_half_rate`, the negative answer; and `RiskRate.rate_sharp`, the matching lower bound for every N of at least 2, with the standard axioms only. The exponent is optimal for the class of q-regular risk measures, not for each of them.

## Not formalised

The transfer from the interval [0,1) to a general atomless space is not formalised. Neither are the lower bound at N = 1 and for a general function F with two values, nor the regularity of the example for Pareto variables of other scales.

## Limits

Only G = {0} is treated. The hedged functional of Theorem 2.2 and its deviation inequality are not treated. The search for an earlier answer was not exhaustive.


## Files

- [`Main.lean`](Main.lean)

The statement check and the search for an earlier answer were made by AI. No human referee has examined the work.
