# Release Notes: Edition v53.192

Date: 29 December 2026, 16:47 UTC

## Summary

New problem 260 (part-solved; Jin and Tao 2025, arXiv:2507.18251v2, Section 5): in the identical-goods subclass of personalized bi-valued valuations, `JinTaoIdent.lean` unconditionally proves monotone EFX + PO existence for `n = 2` agents and all real ratios `r_1 >= r_2 > 1`, a universal PO cap sufficiency condition (all `n`, real ratios), universal Lemmas A, B (pointwise normalized-utility inequalities), and C (all `n`, integer ratios), and termination of the strict-priority local-repair rule `R1 > R2 > R3(0,1) > R3(1,0)` for `n = 2` and integer ratios, using strictly `[propext, Classical.choice, Quot.sound]`. General `n >= 3` and non-identical goods remain open. Counts: 246 solved, 189 in full and 57 in part.

- [Problem 260](../proofs/open-problems-solved/jin-tao-personalized-bivalued-efx-po/README.md)
- [Lean proof](../proofs/open-problems-solved/jin-tao-personalized-bivalued-efx-po/JinTaoIdent.lean)
