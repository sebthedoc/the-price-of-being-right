# Release Notes: Edition v53.88

**Date:** 27 December 2026, 14:52 UTC

## Summary

Problem 227, more: the rate is now settled in the case without hedging, G = {0}. For bounded F the plug-in error of a q-regular risk measure is at most a constant times N^(-min(1/q, 1/2)), and Lean now also checks that for every q > 1 some q-regular risk measure attains this exponent, which earlier editions gave as an argument on paper. The result is modest and the proof is short and elementary. The hedged functional of Theorem 2.2 is not treated.

- [Problem 227](../docs/solved/bartl-tangpi-plugin-rate.html)
- [Lean file](../proofs/open-problems-solved/bartl-tangpi-plugin-rate/Main.lean)

All checks of statement and novelty were made by AI. No human referee has examined the results.
