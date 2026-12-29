# Problem 256: Which equilibrium do finite two-state potential games select after a shock?

Status: Solved. Edition v53.188.

Source: Pierre Cardaliaguet and François Delarue, Selected topics in mean field games, Proceedings of the International Congress of Mathematicians 2022 (DOI 10.4171/ICM2022/17), section 4.3, page 3691. They ask which equilibria of a potential finite-state mean field game the game with finitely many players selects, writing "The answer is yes. The same result remains open when |E| >= 3." This entry is a companion to Problems 252, 253, and 254, and determines which mean field equilibrium finite two-state Markov-feedback potential games select after characteristics of the planner have folded.

*The question.* For two-state potential games with a positive, nonincreasing C^2 cost difference g satisfying Assumption G(T) and a split beta >= 0 of the cost between the two states, which equilibrium does the sequence of finite games select after the planner's characteristics have folded, and how fast do the resulting fronts move?

*The answer.* For every beta >= 0 the whole sequence of finite games converges in L^1(0,1), uniformly in t in [0,T], to pi(t,x) = P(t, y(t,x)) (Theorem 1). The limit has finitely many fronts, born at folds, merging when they meet, and leaving at x = 1. Between event times each front obeys x' = x spd(P(t,yL), P(t,yR), k(t,yL,yR)), where spd = p_l S is the unique speed of a travelling wave for the scalar lattice equation (T) and k(t,yL,yR) = beta (1 + t g(yL)/2)(1 + t g(yR)/2). The limit equals the planner's solution exactly when k = 1/2 on every jump of the planner between event times (Theorem 2). For real analytic one-hump costs continuing to the half line, no value of beta produces k = 1/2 identically (Theorem 3); for C^infinity costs with 0 < beta < 1/2, an explicit exception exists with k = 1/2 along the entire life of the jump (Theorem 4).

*What Lean checks.* In this folder, three Lean 4 modules (`Waves.lean`, `WavesExist.lean`, and `WavesComplete.lean`) compile on M4 with exit code 0, zero forbidden tokens in code (no sorry, admit, native_decide, axiom, unsafe, implemented_by, or extern), and depend strictly on the three standard axioms `[propext, Classical.choice, Quot.sound]` (see [`axioms.txt`](axioms.txt)). Together they formally verify:
- Section 6.2 Lemma 3 (existence of travelling waves): `FamaWavesComplete.exists_wave` (plus supporting lemmas `muOfS_continuousOn`, `wave_at_neg_infty_uniform`, `step_exists`, `global_continuation`, `continuous_dep_compact`, and the `WavesExist.lean` building blocks).
- Section 6.2 Lemma 4 (uniqueness and dependence on states): `FamaWaves.IsWave.speed_unique`, `FamaWavesComplete.speed_mono_general`, `FamaWaves.IsWave.homog`, `FamaWavesComplete.speed_lipschitz_states`, `FamaWaves.IsWave.speed_bound_k`, `FamaWaves.IsWave.speed_gt_pr`, and `FamaWavesComplete.speed_lt_pl`.
- Section 3 wave speed identity: `FamaWaves.IsWave.speed_identity` and `FamaWaves.IsWave.speed_sub_mean_sign`.
- Section 6.2 comparison operator and comparison principle on Z: `FamaWaves.psi_monotone_left`, `FamaWaves.psi_eq_lattice`, `FamaWaves.psi_not_monotone_without_floor`, `FamaWaves.comparison_int`, and `FamaWaves.comparison_psi`.

*Paper-only.* Theorems 1 to 5, consequences (a) to (g), Assumption F, the corollary for one fold, Lemmas 1, 2, 5, 6, and 7, the finite-interval variant of the comparison principle (i0 < i <= i1), section 2 (Facts 1 to 11 from the companion Problem 254), section 7 (examples and numerics), and section 8 (affine profile monotonicity) are proved or computed on paper only. They were blind-audited by an AI referee with zero serious errors found (eight minor exposition gaps and implicit steps noted). No human expert has reviewed the split text or the post-MAIN9 changes.

*What it does not say.* Nothing is claimed about diffusions, open-loop equilibria, common noise, running costs, potentials of several variables, or cost differences that change sign or are not monotone. The earlier linear symmetric sign-changing cases cited by Cardaliaguet and Delarue (Cecchin, Dai Pra, Fischer and Pelino, arXiv:1810.05492; Bayraktar and Zhang, arXiv:1908.06207) are not covered and are not contradicted. No claim is made about values or paths at a front itself.

*What was known before.* To our knowledge (literature search of 29 December 2026), no earlier theorem gives the limit of finite Markov-feedback games after a shock by a front speed depending on both end shares. For k = 0 with a fixed left state on a half line, travelling waves, the logarithmic mean speed, and uniform attraction were proved by Polterovich and Henkin (Matekon, Fall 1989; Russian original 1988). Castro, LeFloch, Muñoz-Ruiz and Parés (J. Comput. Phys. 227, 2008) study extra measures on shocks in limits of nonconservative schemes. M. Livesay's 2018 Illinois M.S. thesis ("Analysis of non-unique solutions in mean field games") has been read in full and cleared with zero overlap with Problems 252, 253, 254, and 256. The background paper T. Hou and P. LeFloch, "Why nonconservative schemes converge to wrong solutions: error analysis", Math. Comp. 62 (1994) 497-530, was not opened. If you know an earlier answer, please tell us with the exact reference.

## Files

- [`PROOF.md`](PROOF.md)
- [`WavesComplete.lean`](WavesComplete.lean)
- [`Waves.lean`](Waves.lean)
- [`WavesExist.lean`](WavesExist.lean)
- [`axioms.txt`](axioms.txt)
