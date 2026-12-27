# Problem 211: Nash risk-sharing equilibrium: unique for three agents, not always unique for four or more

- **Paper:** Michail Anthropelos and Constantinos Kardaras, *Equilibrium in Risk-Sharing Games*, *Finance and Stochastics* 21(3):815-865 (2017), DOI `10.1007/s00780-017-0323-9`, `arXiv:1412.4208v3` (8 Jul 2016), Section 3.4, p. 27 (Propositions 3.5-3.6).
- **Status:** Whole (upgraded from `part` to `whole` in Edition `v53.79`; cleared both independent gates in `wave219-gates/ak-4agent-disproof/`: `STATEMENT_CHECK = YES | SCOPE: whole` on `AKDisproofFull.lean`, `SECOND_SEARCH = YES`).
- **Edition:** `v53.77` (initial `part` release), upgraded to `whole` in `v53.79` (26 December 2026).

## Main file

- [`AKDisproofFull.lean`](AKDisproofFull.lean) (commit `6adaa5125`, 2,805 lines, 197,699 bytes, SHA-256 `60d788fbb55a5e54c4b0e26516112f655df5f69555d827062785233da1a2adee`, Lean 4.36.0 + Mathlib, exit 0 in 2m8s, 0 errors, 0 warnings, 0 forbidden tokens, 10/10 checked theorems strictly `[propext, Classical.choice, Quot.sound]`):
  Proves from first principles, with zero numerical gap and no reliance on degree theory, Poincare-Hopf, or external scripts, the existence of three pairwise distinct Nash risk-sharing equilibria for the explicit exact-rational, `Z_2`-symmetric 4-agent, 3-state CARA game `(delta, Cstar, Qstar)` with `delta = (1/100, 1/100, 97/100, 1/100)`:
  - `AKDisproofFull.ak_4agent_3state_nonuniqueness`: `∃ z1 z2 z3 : Fin 4 → ℝ, z1 ≠ z2 ∧ z2 ≠ z3 ∧ z1 ≠ z3 ∧ IsNashEq z1 ∧ IsNashEq z2 ∧ IsNashEq z3`
  - `IsNashEq z` directly encodes the printed Propositions 3.5-3.6 equations: `z ∈ Δ_4`, strict interior feasibility `C i w > -deltaNeg i`, market clearing `∑_i C i w = 0`, valid pricing measure `q w > 0`, `∑_w q w = 1`, eq. (3.17), normalized eq. (3.19), and `E^{Q(z)}[C_i(z)] = 0`.
  - Pairwise distinctness `z2 0 < 0 = z1 0 < z3 0` is proved via certified intermediate value theorem brackets on disjoint rational intervals `[21/25, 43/50]`, `{16501/16998}`, and `[3327/1000, 8319/2500]`, with all `Real.log` bounds proved from first principles using the elementary `arctanh` series remainder inequality (`log_ratio_lower`, `log_ratio_upper`).
  - Also checked on standard axioms only: `isNashEq_z1`, `exists_continuous_root_antitone`, `exists_continuous_root_mono`, `isNashEq_of_z2_root`, `exists_nashEq_on_bracket'`, `exists_nashEq_z2`, and `exists_nashEq_z3`.

## Companion file

- [`Main.lean`](Main.lean) (from `AKUniq.lean`, commit `bbbc37296`, 133 lines, 5,100 bytes, Lean 4.36 + Mathlib, exit 0, 0 errors, 0 warnings, 0 `sorry`, 13/13 declarations strictly `[propext, Classical.choice, Quot.sound]`):
  Certifies the exact rational equilibrium `(delta, q, C)` at `z^(1) = 0` with `q = (8499/25000, 16501/50000, 16501/50000)`, zero Jacobian column sums, and exact negative restricted Jacobian determinant `det(J_r) ~ -14.730849398077888 < 0`.

## Notes on hypotheses

- Theorem 3.2 of Anthropelos and Kardaras (2017) is cited to equate Definition 3.1 Nash equilibria with the printed Propositions 3.5-3.6 equations encoded in `IsNashEq`.
- The Arrow-Debreu zero-budget condition `E^{Q*}[C*_i] = 0` holds after the trivial constant translation `z ↦ z + E^{Q*}[C*]` inside `Δ_4` (leaving all equations and distinctness unchanged), and the game admits a pure strictly positive heterogeneous-beliefs realization on 3 states (extreme ratios down to `4.13e-120`, strictly positive mathematically).
- Uniqueness for all `n >= 3` fails: the four-agent game is a counterexample for particular risk tolerances and beliefs, not for all of them.

## Where the equilibrium is unique (Edition v53.84)

For three agents, with any risk tolerances and on any probability space, the equilibrium is unique. With four or more agents and at least three states it need not be: for some risk tolerances and beliefs there are three equilibria. With four agents whose risk tolerances are equal it is unique on any probability space. Equal risk tolerances do not force uniqueness in general: with equal tolerances there are beliefs with at least two equilibria for five or six agents and at least five states, and for seven or more agents and at least four. With three states and five or more agents, and with five or six agents and four states, it is open. For these cases Lean checks an exact equilibrium with a negative Jacobian determinant; that this gives a second equilibrium follows from the degree theorem, and that the equations describe equilibrium is a theorem of Anthropelos and Kardaras; both are cited and not formalised. The proofs for five agents with five states, and for nine or more agents, are in `AKEqualAll.lean`, part of release v1.4.0 of the companion repository (Zenodo DOI 10.5281/zenodo.25693270). Lean now also checks, with the degree theorem as a hypothesis (it is not formalised), that with equal tolerances, in the same cases (seven or more agents and at least four states, five or more agents and at least five), a non-empty open set of beliefs has at least three equilibria, and that for every number of agents from four on, with at least three states, there are risk tolerances with such a set. The file is `AKThreeEquilibria.lean`. It is not shown for the beliefs of the examples that Lean checks. That the equations describe equilibrium is again cited and not formalised. [The argument](THREE_EQUILIBRIA.md).

Existence is the result of Anthropelos and Kardaras, not ours. That the equations (N1) to (N3) of their Theorem 3.2 (Theorem 4.2 in the published article) are the same as Nash equilibrium is cited from the paper and not formalised. No human has reviewed the results.

- [`AKN3General.lean`](AKN3General.lean): three agents, any probability space.
- [`AKEqualFour.lean`](AKEqualFour.lean): four agents with equal risk tolerances, any probability space.
- [`AKN3Uniqueness.lean`](AKN3Uniqueness.lean): the earlier result for three agents on a finite state space.
- [`AKEqualMulti.lean`](AKEqualMulti.lean): five to eight agents with equal risk tolerances (and a four-agent, three-state game with all tolerances below 0.5046): an equilibrium with a negative Jacobian determinant. On its own it does not take the step to a second equilibrium.
- [`AKAllN4.lean`](AKAllN4.lean): the construction for four or more agents from the companion repository, which `AKEqualMulti.lean` imports.
- [`AKEqualAll.lean`](AKEqualAll.lean): five or more agents with equal risk tolerances (seven or more with four states, five or more with five): an equilibrium with a negative Jacobian determinant. Also in companion release v1.4.0.
- [`AKThreeEquilibria.lean`](AKThreeEquilibria.lean): at least three equilibria on an open set of beliefs, with the degree theorem as a hypothesis (not formalised). Also in companion release v1.4.0.
- [`THREE_EQUILIBRIA.md`](THREE_EQUILIBRIA.md): the argument for equal tolerances in words.
