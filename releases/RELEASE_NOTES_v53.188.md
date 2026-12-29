# Release Notes: Edition v53.188

Date: 29 December 2026, 16:15 UTC

## Summary

New problem 256 (Cardaliaguet and Delarue, travelling waves and selection in two-state potential games): under Assumption G(T) and for every cost split beta >= 0, the whole sequence of finite two-state Markov-feedback potential games converges in L^1(0,1), uniformly in t in [0,T], to a limit with finitely many fronts moving at the unique travelling wave speed spd = p_l S of a scalar lattice equation. Three Lean 4 modules (Waves.lean, WavesExist.lean, WavesComplete.lean) formally verify section 6.2 Lemmas 3 and 4, the section 3 speed identity, and the comparison principle on Z on M4 with exit code 0 and strictly [propext, Classical.choice, Quot.sound]. Theorems 1 to 5, corollaries (a) to (g), one-fold corollary, Lemmas 1, 2, 5, 6, and 7, the finite-interval comparison principle, and sections 7 to 8 are paper-only and blind-audited with zero serious errors found. Livesay (2018) was read and cleared with zero overlap; Hou and LeFloch (1994) background PDF was not opened. Counts: 242 solved, 189 in full and 53 in part.

- [Problem 256](../proofs/open-problems-solved/cardaliaguet-delarue-2022-travelling-waves/README.md)
