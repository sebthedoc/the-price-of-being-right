# Problem 200 (Part): Karatzas and Kardaras (2007), Remark 3.17 — Instant Arbitrage in the Presence of Jumps

**Paper:** Ioannis Karatzas and Constantinos Kardaras, *The numeraire portfolio in semimartingale financial models*, *Finance and Stochastics* 11(4), 447-493 (2007), `arXiv:0803.1877`, Remark 3.17 (pp. 26-27), `10.1007/s00780-007-0047-3`.

**Status:** Part only (partial negative answer on paper for a restricted 1D class; discrete algebraic core in Lean).

## What is proved on paper vs. what Lean checks (`Main.lean`)

- **On paper (1D quasi-left-continuous semimartingale sub-class):** For a 1-dimensional quasi-left-continuous semimartingale `X` on `[0, ε]` with Lebesgue-dominated characteristics and uniform two-sided jump-support lower bounds `K_t((-∞, -c_-]) > 0` and `K_t([c_+, ∞)) > 0` (`c_-, c_+ > 0` fixed), Remark 3.17 has a negative answer: a predictable survival-cone bound forces `π_t = φ_t Y_{t-}` with bounded predictable `φ`, and Doleans-Dade uniqueness gives `Y = W - 1 ≡ 0` a.s.
- **In Lean (`Main.lean`, 391 lines, pure Lean 4.36, zero Mathlib, exit 0, zero errors/warnings, zero `sorry`/`admit`/`native_decide`/custom axioms; standard axioms only):** formalizes the discrete `Int`/`Nat` algebraic skeleton: `jump_survival_cone`, `zero_cushion_forces_zero_pi`, `sharp_two_sided_iff`, `no_instant_arbitrage_two_sided`, `one_step_gronwall_bound`, `discrete_gronwall_envelope`, `gronwall_zero_cushion_corollary`, `unbounded_two_sided_kills_any_cushion`, and four nonvacuous concrete witnesses.

## What remains open

`Main.lean` does not formalize continuous time, probability, filtrations, semimartingales, stochastic integrals, compensators, or Doleans-Dade uniqueness. The full Remark 3.17 also remains open for non-quasi-left-continuous semimartingales with predictable jumps or singular characteristics, vanishing jump sizes `c_±(t, ω) -> 0` near `t = 0`, and multidimensional markets (`d > 1`).
