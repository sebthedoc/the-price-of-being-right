# Problem 227: Plug-in estimation of risk measures: the rate of Proposition 2.5 of Bartl and Tangpi cannot be improved to N^(-1/(2q))

**Source:** Bartl and Tangpi, arXiv:2003.10479v2, after Proposition 2.5 (Mathematics of Operations Research 48(4), 2023).

**Status:** Whole. Edition v53.84.

## Answer

No. For every q-regular law-invariant convex risk measure and bounded F the plug-in error is at most a constant times N^(-min(1/q, 1/2)). The authors pose this as an open question. It is a modest result with a short, elementary proof.

## What Lean checks

`RiskRate.plugin_rate`, the upper bound, and `RiskRate.not_half_rate`, the negative answer, with the standard axioms only.

## On paper only

The matching lower bound, which shows that the exponent min(1/q, 1/2) is optimal, is an argument by hand and is not in Lean. The transfer from the interval [0,1) to a general atomless space is not formalised.

## Limits

Only the case without hedging, G = {0}, is treated; the hedged functional stays unsettled. The search of citing papers was not exhaustive.


## Files

- [`Main.lean`](Main.lean)

The statement check and the search for an earlier answer were made by AI. No human referee has examined the work.
