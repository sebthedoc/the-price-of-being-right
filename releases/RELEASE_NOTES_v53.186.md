# Release Notes: Edition v53.186

**Date:** 29 December 2026, 15:39 UTC

## Summary

New problem 255 (Jourdain and Pagès, Gaussian mixture example): in dimension 2 with three equal-weight components, the directional square-root condition (1.7) holds for all epsilon >= 0, the Gaussian coupling condition (1.5) holds if and only if epsilon >= 1/24, and the shifted convex order condition (1.6) fails for 0 <= epsilon <= 1/3600 (with all matrices strictly positive definite for 0 < epsilon <= 1/3600). All 11 theorems are Lean-verified in MIXEX.lean on M4; Section 6 (the unshifted convex order) is paper-only. Comparison is against arXiv:2410.07958v1 only; the published JMVA 209 (2025) 105448 PDF has not yet been read. Counts: 241 solved, 188 in full and 53 in part.

- [Problem 255](../proofs/open-problems-solved/jourdain-pages-2024-gaussian-mixture-example/README.md)
