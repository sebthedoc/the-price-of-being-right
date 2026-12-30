# Problem 253: Is failure of selection in finite potential games restricted to isolated potentials?

Status: Solved. Edition v53.184.

Source: Pierre Cardaliaguet and François Delarue, Selected topics in mean field games, Proceedings of the International Congress of Mathematicians 2022 (DOI 10.4171/ICM2022/17), section 4.3, page 3691. They ask whether solutions selected by the large-N finite game minimise the control problem, writing "The answer is yes." for two states and "The same result remains open when |E| >= 3." This entry is a companion to Problem 252 and keeps the mean-zero representative of the gradient.

*The question.* Problem 252 gave a single potential cost (for each number of states d >= 2) where finite games avoid every minimiser of the control problem. Is that failure tied to one special potential?

*The answer.* No, on our reading of the finite game. For every number of states d >= 2 and every steep enough parameter A >= exp(300 d), there is a C^1-open set O of potentials (the mean-zero gradient stays within 1/200 of a smooth base cost's gradient on the simplex) and a single threshold N0(d, A) such that for every potential in O and every N >= N0: the game has a unique Markov perfect equilibrium up to null sets of times; from any initial state with at least N (ln A)/A players in each target state, the final share of state 0 is below M/(2AN) < 1/(2A) with probability at least 1 - 2 exp(-14 d M/A), while the player value differences satisfy V_state0 - V_statej >= 1.9 at the start; every minimising flow of the control problem from mu_0 >= 1/2 ends with mu_0(T) >= 0.34 mu_0 >= 0.17; and for mu_0 >= 0.55 the finite-difference and (under a C^2 second-derivative bound) differential value differences stay below 0.87 and 0.9. Consequently, no limit point of the empirical flows is a minimiser. For d >= 3 the set O contains potentials such as Phi0 + b mu_1 mu_2 (0 < b < 1/200) that do not depend on mu_0 alone, and polynomials are C^1-dense in O.

*Two states.* Read as a statement about every potential two-state game, the survey's "yes" is contradicted by Problem 252 and by Theorem O with d = 2. The finite-state theorems the survey cites (Cecchin, Dai Pra, Fischer and Pelino, arXiv:1810.05492; Bayraktar and Zhang, arXiv:1908.06207) treat particular linear symmetric costs and are not contradicted.

*What it does not say.* The parameter A >= exp(300 d) is very large and the base cost is very steep and flat near mu_0 = 0; the costs of Problem 252 are not covered. Nothing is claimed about diffusions, open-loop games, common noise, priority, or running costs. Starts with share of state 0 below 1/2 or below (ln A)/A in some target are excluded, and the final-share bound does not cover intermediate times. No explicit threshold N0 is stated beyond the paper-only conditions in O4 and O6.

*Lean.* In [OPENMAIN.lean](OPENMAIN.lean) (Lean 4.36.0, Mathlib), namespace OPEN, four theorems are verified: `OPEN.theoremO`, `OPEN.theoremO_consequence`, `OPEN.hypotheses_met`, and `OPEN.pot_mul`. All 15 modules compile with exit code 0 and depend only on the three standard axioms `[propext, Classical.choice, Quot.sound]` (no sorry, no admit, no native_decide, no added axiom). On paper only: equivalence between Markov perfect equilibria and solutions of the Nash system, that the forward-equation solution is the law of the players' states, that no limit point of the empirical flows is a minimiser, existence of admissible starting states, openness of O and of the second-derivative condition, existence of smooth base costs g, and explicit N0. Differences in hypotheses (nonincreasing Lipschitz g instead of smooth, C^1/C^2 extensions to R^d, D^2 psi[w,w] <= 1 without absolute value, square-integrable planner rates, existence of M0) are listed in section O7 of [PROOF.md](PROOF.md). The work was done and checked by AI agents and a proof assistant. No human expert has reviewed it.

*What was known before.* To our knowledge (literature search of 29 December 2026), no earlier work proves, for any number of states, that closed-loop finite games stay away from the planner's minimiser for every potential in an open set. For a single three-state potential, Ji Ho Bae, manuscript of 10 October 2026 ([github.com/jbaelaw/finite-state-mfg-nonminimizing-selection](https://github.com/jbaelaw/finite-state-mfg-nonminimizing-selection)) had already shown that the finite games need not reach the minimiser; it states no result for an open set of potentials. Related works cited in section O9 of [PROOF.md](PROOF.md) include Cecchin, Dai Pra, Fischer and Pelino (arXiv:1810.05492), Bayraktar and Zhang (arXiv:1908.06207), Cecchin and Delarue (arXiv:2005.12153), Daudin, Jackson and Seeger (arXiv:2612.15559), Cecchin and Dianetti (arXiv:2602.14842), Delarue and Tchuendom (arXiv:1808.09137), Hajek and Livesay (arXiv:1903.05788), Pelino's 2019 thesis, and Gomes, Velho and Wolfram (arXiv:1403.4217, 1409.6220). The search was made for the claims of earlier drafts and was not aimed at open sets as such; its citation lists were incomplete, and a 2018 thesis of M. Livesay on two-state games could not be read and was not checked. If you know an earlier answer, please tell us with the exact reference.

## Files

- [`PROOF.md`](PROOF.md)
- [`OPENMAIN.lean`](OPENMAIN.lean)
- [`OPENJOIN.lean`](OPENJOIN.lean)
- [`OPENBRIDGE.lean`](OPENBRIDGE.lean)
- [`OPENC.lean`](OPENC.lean)
- [`OPENCTRL.lean`](OPENCTRL.lean)
- [`OPENT.lean`](OPENT.lean)
- [`OPENB.lean`](OPENB.lean)
- [`OPENA.lean`](OPENA.lean)
- [`OPENP.lean`](OPENP.lean)
- [`COUNT.lean`](COUNT.lean)
- [`EXIT.lean`](EXIT.lean)
- [`EXITD.lean`](EXITD.lean)
- [`GENG.lean`](GENG.lean)
- [`MZ.lean`](MZ.lean)
- [`MZPLAN.lean`](MZPLAN.lean)
- [`axioms.txt`](axioms.txt)
