# Release Notes: Edition v53.91

**Date:** 27 December 2026, 15:21 UTC

## Summary

Problem 211, more: with equal risk tolerances there can be more than one equilibrium for seven or more agents with at least four states, and for five or more agents with at least five states; nine or more agents were open before. Lean checks an equilibrium with a negative Jacobian determinant; the step to a second equilibrium uses the degree theorem, and the description of equilibrium by equations is a theorem of Anthropelos and Kardaras; both are cited and not formalised. The new Lean file goes beyond release v1.3.0 of the companion repository. Section 5.8 of the monograph is brought up to date.

- [Problem 211](../docs/solved/ak-4agent-disproof.html)
- [Lean file](../proofs/open-problems-solved/ak-4agent-disproof/AKEqualAll.lean)
- [Chapter 5, Section 5.8](../monograph/going-wrong/README.md)

All checks of statement and novelty were made by AI. No human referee has examined the results.
