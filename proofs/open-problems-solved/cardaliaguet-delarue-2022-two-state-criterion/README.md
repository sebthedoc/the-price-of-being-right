# Problem 254: When do finite two-state potential games follow the planner?

Status: Solved. Edition v53.187.

Source: Pierre Cardaliaguet and François Delarue, Selected topics in mean field games, Proceedings of the International Congress of Mathematicians 2022 (DOI 10.4171/ICM2022/17), section 4.3, page 3691. They ask whether solutions selected by taking the large-N limit in the finite game are minimisers of the control problem, writing "The answer is yes." for two states and "The same result remains open when |E| >= 3." This entry is a companion to Problems 252 and 253 and studies two-state potential games with a positive, nonincreasing cost difference g and cost split beta.

*The question.* For two-state potential games with a positive, nonincreasing, C^1 cost difference g and a split beta >= 0 of the cost between the two states, when do the finite games' value differences p_N converge in L^1((0,T) x (0,1)) to the planner's value derivative z?

*The answer.* Under the theorem's hypotheses, p_N converges to z in L^1((0,T) x (0,1)) if and only if z has no jump there (Theorem 1). When beta = 0 or beta >= 1/2, this holds for every positive, nonincreasing C^1 cost difference g. When 0 < beta < 1/2, the failure direction is proved for g in C^3 with beta outside an explicit set E_g in (0, 1/2) (which is empty for constant g, finite for real analytic g, and can contain an interval for C^infinity g). For g(y) = exp(-4y) with mean-zero split beta = 1/2, the planner's solution is smooth up to T = exp(3/2) and jumps beyond it at share 27/32; for every horizon T > exp(3/2) the finite games fail to converge to the planner, and along every subsequence the deterministic mean field equilibrium paths they select fail to minimise the planner's cost on a set of horizons and initial shares of positive measure (Theorem 4). If g is allowed to change sign, the equivalence fails (Propositions R and S).

*What Lean checks.* In this folder, 19 Lean 4 modules (EX23, EXIT, EXITD, FIN, GENG, JOIN23, L12, L12B, LIM, LIMD, LIMF, MZ, MZPLAN, PLAN, PLAN2, PLAN3, PLANU, SEC58, SHARP3) compile on M4 with exit code 0, zero forbidden tokens (no sorry, admit, native_decide, unsafe, implemented_by, extern, or added axiom), and depend only on the three standard axioms `[propext, Classical.choice, Quot.sound]` (see [`axioms.txt`](axioms.txt)). End-to-end Lean-verified theorems include `JOIN.no_convergence` and `JOIN.no_convergence_game` (Theorem 1 (b) for `beta = 0` or `beta > 1/2`), `EX.two_minimisers`, `EX.no_convergence_0T`, `EX.ge_data`, `EX.ge_two_minimisers`, and `EX.ge_no_convergence` (the `g(y) = exp(-4y)` counterexample for `T > exp(3/2)` and `beta = 0` or `beta > 1/2`), `FIN.exists_sys` through `FIN.nash_reduced`, `PLAN.value_formula`, `PLAN.lemma6` through `PLAN.birth_window`, `L12.lemma12i`, `L12.lemma12i_p`, `L12.P_eq_zval`, `L12.lemma12ii` (Lemma 12), `LIMF.D_ii'`, `LIMF.D_iii'`, `LIMF.theoremF` (Theorem F), `SHARP.lemma13`, `SHARP.no_convergence`, and `SEC58.moving_window_bound` / `SEC58.caseA_no_convergence` / `SEC58.caseB_no_convergence` (conditional on explicit finite-side hypotheses).

*Paper-only.* Theorem 1 (a), Theorem 1 (b) at `beta = 1/2`, distributional failure in Theorem 1 (b), `E_g` finiteness for real analytic g and the C^infinity interval example, the d-state corollary, Theorem 2 (one-sided bound), Theorem 3 (empirical share path non-convergence), Proposition R (sign-changing g, beta <= 0), Proposition S (antisymmetric sign-changing g, beta = 1/2) and its RK4 numerics, Theorem 4 (selection of deterministic mean field equilibrium paths), Proposition P, and all section 6 numerics are proved or computed on paper only. They were read by an AI referee with no serious mathematical errors found, and no human expert has reviewed them.

*What it does not say.* Nothing is claimed about diffusions, open-loop equilibria, common noise, running costs, potentials of several variables, or non-monotone positive cost differences. The exclusion of E_g for 0 < beta < 1/2 is sufficient for the direct proof and is not claimed to be necessary for a single g. No claim is made for each horizon separately in Theorem 3 or Theorem 4 (ii).

*What was known before.* To our knowledge (literature search of 29 December 2026), earlier proofs that finite Markov-feedback games select the planner's minimiser in two-state models treat linear, symmetric costs with a standing discontinuity (Cecchin, Dai Pra, Fischer and Pelino, arXiv:1810.05492; Bayraktar and Zhang, arXiv:1908.06207). Related work cited in [`PROOF.md`](PROOF.md) includes Cecchin and Delarue (arXiv:2005.12153), Daudin, Jackson and Seeger (arXiv:2612.15559), Cecchin and Dianetti (arXiv:2602.14842), Delarue and Foguen Tchuendom (arXiv:1808.09137), Hajek and Livesay (arXiv:1903.05788), and Gomes, Velho and Wolfram (arXiv:1403.4217, arXiv:1409.6220). M. Livesay's 2018 Illinois M.S. thesis could not be read due to HTTP 403 on the repository pages and was not checked. That the finite games can fail to select the minimiser was shown earlier: Ji Ho Bae, manuscript of 10 October 2026 ([github.com/jbaelaw/finite-state-mfg-nonminimizing-selection](https://github.com/jbaelaw/finite-state-mfg-nonminimizing-selection)) gives a three-state potential game where they converge to another equilibrium. It gives no criterion and does not treat positive nonincreasing cost differences or the mean-zero split. If you know an earlier answer, please tell us with the exact reference.

## Files

- [`PROOF.md`](PROOF.md)
- [`JOIN23.lean`](JOIN23.lean)
- [`EX23.lean`](EX23.lean)
- [`FIN.lean`](FIN.lean)
- [`PLAN.lean`](PLAN.lean)
- [`PLAN2.lean`](PLAN2.lean)
- [`PLAN3.lean`](PLAN3.lean)
- [`PLANU.lean`](PLANU.lean)
- [`SHARP3.lean`](SHARP3.lean)
- [`SEC58.lean`](SEC58.lean)
- [`LIM.lean`](LIM.lean)
- [`LIMD.lean`](LIMD.lean)
- [`LIMF.lean`](LIMF.lean)
- [`L12.lean`](L12.lean)
- [`L12B.lean`](L12B.lean)
- [`EXIT.lean`](EXIT.lean)
- [`EXITD.lean`](EXITD.lean)
- [`GENG.lean`](GENG.lean)
- [`MZ.lean`](MZ.lean)
- [`MZPLAN.lean`](MZPLAN.lean)
- [`axioms.txt`](axioms.txt)
