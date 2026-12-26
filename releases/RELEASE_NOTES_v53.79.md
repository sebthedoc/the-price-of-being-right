# Release Notes: Edition v53.79

**Date:** 26 December 2026, 17:26:00 UTC  
**Parent:** `v53.78` (`0b08286`)

## Summary

Edition **v53.79** upgrades **Problem 211** (Anthropelos and Kardaras 2017, *Finance and Stochastics* 21(3):815-865, `arXiv:1412.4208v3`, Section 3.4, p. 27, Propositions 3.5-3.6) from **Part** to **Whole**.

- **Totals:** 204 entries = **202 solved (147 whole, 55 part)** + 2 answered earlier.
- **New Lean file:** [`proofs/open-problems-solved/ak-4agent-disproof/AKDisproofFull.lean`](../proofs/open-problems-solved/ak-4agent-disproof/AKDisproofFull.lean) (commit `6adaa5125`, 2,805 lines, 197,699 bytes, SHA-256 `60d788fbb55a5e54c4b0e26516112f655df5f69555d827062785233da1a2adee`, Lean 4.36.0 + Mathlib, exit 0 in 2m8s, 0 errors, 0 warnings, 0 forbidden tokens, 10/10 checked theorems strictly `[propext, Classical.choice, Quot.sound]`).
- **Companion file retained:** [`proofs/open-problems-solved/ak-4agent-disproof/Main.lean`](../proofs/open-problems-solved/ak-4agent-disproof/Main.lean) (`AKUniq.lean`, `det(J_r) < 0` at `z^(1) = 0`).
- **What is proved:** `AKDisproofFull.ak_4agent_3state_nonuniqueness` establishes three pairwise distinct Nash risk-sharing equilibria (`z2 0 < 0 = z1 0 < z3 0`) satisfying every printed equation of Propositions 3.5-3.6 for an explicit exact-rational, `Z_2`-symmetric 4-agent, 3-state CARA game with zero numerical gap and no reliance on degree theory or external scripts.
- **Gates:** Independent statement audit Scoped Upgrade Re-Check (`STATEMENT_CHECK.md`: `VERDICT: YES | SCOPE: whole`) and prior-answer check (`SECOND_SEARCH.md`: `VERDICT: YES`, 18/18 S2 and 23/23 OpenCitations citing works screened).
- **Honest scope note:** Theorem 3.2 equates Definition 3.1 Nash equilibria with Propositions 3.5-3.6; the Arrow-Debreu zero-budget condition holds up to the trivial constant translation `z -> z + E^{Q*}[C*]` inside `Delta_4`; and the narrower refined sub-case `n = 3, |Omega| >= 3` remains open.

## Key links

- [Problem 211 page](https://sebthedoc.github.io/the-price-of-being-right/solved/ak-4agent-disproof.html)
- [Open problems solved](https://sebthedoc.github.io/the-price-of-being-right/solved-problems.html)
- [Releases changelog](https://sebthedoc.github.io/the-price-of-being-right/history.html)
