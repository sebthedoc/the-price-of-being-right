# Problem 211 (Part): Anthropelos and Kardaras (2017), `n = 4, |Omega| = 3` disproof of Nash risk-sharing uniqueness

- **Paper:** Michail Anthropelos and Constantinos Kardaras, *Equilibrium in Risk-Sharing Games*, *Finance and Stochastics* 21(3):815-865 (2017), DOI `10.1007/s00780-017-0323-9`, `arXiv:1412.4208v3` (8 Jul 2016), Section 3.4, p. 27 (Propositions 3.5-3.6).
- **Status:** Part (cleared both independent gates in `wave219-gates/`: `STATEMENT_CHECK = PARTIAL | part`, `SECOND_SEARCH = YES`).
- **Edition:** `v53.77` (26 December 2026).

## Main file

- [`Main.lean`](Main.lean) (from `AKUniq.lean`, commit `bbbc37296`, 133 lines, 5,100 bytes, Lean 4.36 + Mathlib, exit 0, 0 errors, 0 warnings, 0 `sorry`, 13/13 declarations strictly `[propext, Classical.choice, Quot.sound]`):
  Certifies an exact rational, `Z_2`-symmetric 4-agent, 3-state feasible Nash risk-sharing equilibrium `(delta, q, C)` with `delta = (1/100, 1/100, 97/100, 1/100)` and `q = (8499/25000, 16501/50000, 16501/50000)`:
  - `AKUniq.delta_pos`, `AKUniq.delta_sum`, `AKUniq.q_pos`, `AKUniq.q_sum`
  - `AKUniq.feasible_pos` (strict interior feasibility `C i w + deltaNeg i > 0`)
  - `AKUniq.market_clearing` (`sum_i C i w = 0`) and `AKUniq.zero_mean_eq` (`sum_w q w * C i w = 0`)
  - `AKUniq.S_pos`, `AKUniq.z2_symmetry`, `AKUniq.jacobian_col_sum`
  - `AKUniq.det_Jr_exact`, `AKUniq.det_Jr_neg`, and `AKUniq.ak_4agent_3state_counterexample_jac_neg` (`det(J_r) ~ -14.730849398077888 < 0`).

## Independent verification summary

- Exact rational `fractions.Fraction` and 100-digit `mpmath` audit confirmed every printed hypothesis of Anthropelos and Kardaras (2017): strictly positive risk tolerances, strictly positive mutually equivalent heterogeneous beliefs on a finite space, bounded zero-mean endowments, strict interior feasibility, market clearing, and exact equilibrium FOCs/SOCs.
- Three distinct strictly interior Nash equilibria `z^(1), z^(2), z^(3) in Delta_4` were verified to 100 digits (`max |F_i| <= 1.06e-99` at `z^(1) = 0`, `<= 2.50e-101` at `z^(2)`, `<= 2.86e-101` at `z^(3)`), with Poincare-Hopf indices `(-1) + (+1) + (+1) = +1`.

## Honest caveats

- `Main.lean` certifies the exact rational equilibrium properties and negative algebraic Jacobian determinant `det(J_r) < 0` at `z^(1) = 0`. Propositions 3.5-3.6, the Fréchet derivative identification `J = DF(0)`, the existence of `z^(2)` and `z^(3)`, the degree `+1` argument, and the implicit-function-theorem extension to all `n >= 4, |Omega| >= 3` are not formalized in Lean.
- The `n = 3, |Omega| >= 3` case of the paper's "three or more agents" open question remains open.
