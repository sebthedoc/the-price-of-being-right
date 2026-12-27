# Release Notes: Edition v53.86

**Date:** 27 December 2026, 12:12 UTC

## Summary

Problem 211, more: equal risk tolerances do not force uniqueness. With five to eight agents and enough states (five agents and at least six states, six and at least five, seven or eight and at least four) there are beliefs with at least two equilibria. Lean checks an equilibrium with a negative Jacobian determinant; the step to a second equilibrium uses the degree theorem cited in the paper and is not formalised. Nine or more agents and the smaller cases are open. The companion repository is cited at release v1.3.0.

- [Problem 211](../docs/solved/ak-4agent-disproof.html)
- [Companion release v1.3.0](https://github.com/sebthedoc/risk-sharing-nonuniqueness/releases/tag/v1.3.0), [Zenodo DOI 10.5281/zenodo.25686140](https://doi.org/10.5281/zenodo.25686140)

All checks of statement and novelty were made by AI. No human referee has examined the results.
