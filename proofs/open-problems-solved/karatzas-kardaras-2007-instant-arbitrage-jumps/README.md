# Problem 200 (Part): Karatzas and Kardaras (2007), Remark 4.17: Instant Arbitrage in the Presence of Jumps

**Paper:** Ioannis Karatzas and Constantinos Kardaras, *The numeraire portfolio in semimartingale financial models*, *Finance and Stochastics* 11(4), 447-493 (2007), `arXiv:0803.1877`, Remark 4.17, p. 475 (Remark 3.17, pp. 26-27, in arXiv 0803.1877), `10.1007/s00780-007-0047-3`.

**Status:** Part only (partial negative answer on paper for a restricted 1D class; continuous-`ℝ` Mathlib formalization of the survival cone, singular `L^1` Gronwall uniqueness, and `s^{-1/2}` drift specialization in Lean).

## Further results

Further results, proved on paper and not checked in Lean. The answer is not always. There is a market whose price only jumps, in which the candidate for the growth-optimal strategy cannot be integrated from time 0 and yet there is no instant arbitrage. In a family of such markets, where the upward jumps are not identically zero and the tail of the log gain falls by no more than a fixed factor when its argument is doubled, instant arbitrage exists exactly when the logarithm of the gain has a finite mean and the mean gain exceeds the mean loss. Without that regularity the rule fails. Version v53.123 also said that instant arbitrage exists in every market in which the gains of the candidate strategy at jumps are bounded. That claim is withdrawn: its proof has a gap. A repair, which restricts the bet to times where the growth rate of the candidate stays below a level, is under check. The examples are for the filtration of the jumps and use jumps whose intensity is unbounded near time 0. The book of the authors from 2021 was not opened. Statements and proofs: [PROOF-GENERAL.md](PROOF-GENERAL.md).

## What is proved on paper vs. what Lean checks (`Main.lean`, upgraded in v53.73)

- **On paper (1D quasi-left-continuous semimartingale sub-class):** For a 1-dimensional quasi-left-continuous semimartingale `X` on `[0, ε]` with Lebesgue-dominated characteristics and uniform two-sided jump-support lower bounds `K_t((-∞, -c_-]) > 0` and `K_t([c_+, ∞)) > 0` (`c_-, c_+ > 0` fixed), Remark 3.17 has a negative answer: a predictable survival-cone bound forces `π_t = φ_t Y_{t-}` with bounded predictable `φ`, and Doleans-Dade uniqueness gives `Y = W - 1 ≡ 0` a.s.
- **In Lean (`Main.lean`, upgraded from Round-1 discrete `Int`/`Nat` file to `Main_r2.lean`, commit `3131305d3`, 28 KB, Lean 4.36 + Mathlib, exit 0, zero errors/warnings, zero `sorry`/`admit`/`native_decide`/custom axioms; 14/14 theorems strictly `[propext, Classical.choice, Quot.sound]`):** proves over continuous `ℝ`:
  - Continuous-`ℝ` jump survival cone, proportional bound `|π| ≤ max(1/c_neg, 1/c_pos) * Y`, zero-cushion collapse, sharp two-sided iff, and unbounded-jump corollary (`jump_survival_cone`, `jump_survival_abs_bound`, `zero_cushion_forces_zero_pi`, `sharp_two_sided_iff`, `unbounded_two_sided_kills_any_cushion`).
  - Singular `L^1` continuous Gronwall uniqueness (`gronwall_singular_no_instant_arbitrage`) via uniform continuity of `A(t) = ∫_0^t K(s) ds` on compact `[0, T]`, handling unbounded integrable kernels `K ≥ 0`.
  - Combined deterministic continuous-time theorem (`no_instant_arbitrage_singular_drift_two_sided_jumps`), quantitative exponential Gronwall bound (`gronwall_continuous_exp_bound`), singular `s^{-1/2}` drift specialization (`intervalIntegrable_inv_sqrt`, `no_ia_drift_inv_sqrt`), and four nonvacuous real witnesses (`*_real`).

## What remains open

`Main.lean` proves the deterministic continuous pre-jump `L^1`-drift inequality (`ContinuousOn` path `Y` satisfying `Y t ≤ ∫_0^t pi s * b s ds`); it does not formalize probability spaces, filtrations, Brownian motion, cadlag jump paths, stochastic integrals `π · X`, predictable compensators, or Doleans-Dade uniqueness. The full Remark 3.17 also remains open for non-quasi-left-continuous semimartingales with predictable jumps or singular characteristics, vanishing jump sizes `c_±(t, ω) -> 0` near `t = 0`, and multidimensional markets (`d > 1`).
