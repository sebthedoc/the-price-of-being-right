# Problem 254: When do finite two-state potential games follow the planner?

Status: Solved. Edition v53.185, revised in v53.238.

Source: Pierre Cardaliaguet and François Delarue, Selected topics in mean field games, Proceedings of the International Congress of Mathematicians 2022 (DOI 10.4171/ICM2022/17), section 4.3, page 3691. They ask whether solutions selected by taking the large-N limit in the finite game are minimisers of the control problem, writing "The answer is yes." for two states and "The same result remains open when |E| >= 3." This entry is a companion to Problems 252 and 253 and studies two-state potential games with a positive, nonincreasing cost difference g and cost split beta.

*The question.* Let the two states have final costs (1-beta) g(mu) and -beta g(mu), where mu is the share of the other players in the first state and g is positive, nonincreasing and C^1, and let switching cost half the squared rate. Do the value differences of the finite games converge, in L^1 of time and share, to the planner's value derivative, and when?

*The answer.* The value differences of the finite games converge, in L^1 of time and share, to the planner's value derivative if and only if the latter has no jump, for beta = 0 and beta >= 1/2, and for 0 < beta < 1/2 if g is C^3 and beta avoids an explicit set (checked in Lean). For g(y) = exp(-4y) and the mean-zero split beta = 1/2 convergence fails for every horizon range (0,T) with T > exp(3/2). Along subsequences the finite games then select deterministic mean field equilibrium paths which fail to minimise the planner's cost on a set of horizons and initial shares of positive measure (proved on paper only).

*The survey's sentence.* Cardaliaguet and Delarue (ICM 2022, section 4.3) say of two-state mean field games that the solutions selected by the large-N limit of the finite game minimise the associated control problem. Read as a statement about every two-state potential game, with Markov feedback in the finite game (our reading; the survey does not write that game out), this is not correct. That the sentence fails was shown before: by Ji Ho Bae, manuscript of 10 October 2026 ([github.com/jbaelaw/finite-state-mfg-nonminimizing-selection](https://github.com/jbaelaw/finite-state-mfg-nonminimizing-selection)), for three states, by an argument which also works for two (our observation, not a statement of the manuscript), and Problem 252 of this collection is listed as answered earlier by it. What is new here is the criterion for positive nonincreasing g. To our knowledge, after a limited search, the criterion is new.

*What it does not say.* The results for linear antisymmetric costs which the survey cites are not contradicted. Nothing is claimed about open-loop play, diffusions or common noise. For more than two states only the failure of convergence of the value differences is claimed, not the statement about selected paths.

*What Lean checks.* The main file FINAL23.lean proves Theorem 1 in L^1 (FINAL23.theorem1a_game, FINAL23.theorem1_iff for g in C^3 with beta outside the explicit set, FINAL23.theorem1_iff_C1 for g in C^1 with beta = 0 or beta >= 1/2), the negative statement on paths (FINAL23.no_final, FINAL23.no_final_C1), the test for a jump (PLAN.test_if, PLAN.test_only_if) and the example for every beta >= 0 other than 2/9 (SHARP4.ge_theorem1b). The files use only propext, Classical.choice and Quot.sound, with no sorry, native_decide or added axiom. In Lean the planner's derivative is the formula at the least minimiser of a one-variable problem; that it is the derivative of the planner's value, and that the Nash system gives the Markov perfect equilibria, are proved on paper. Also on paper only: the selection of equilibrium paths (Theorem 4 and Proposition P), failure in the sense of distributions, Theorem 2, Proposition S, part of Proposition R, the reduction of the many-state game, and all numerics. LIMF.lean, PLANU.lean and SEC58.lean are kept from the earlier edition.

Significance 3 of 5 and novelty 3 of 5 by the judgement of an independent AI reading. The work was done and checked by AI agents and a proof assistant. No person has reviewed it. If you know an earlier answer, please tell us with the exact reference.

## Files

- [`PROOF.md`](PROOF.md): the article (the companion on fronts and speeds is [Problem 256](../cardaliaguet-delarue-2022-travelling-waves/))
- [`FINAL23.lean`](FINAL23.lean)
- [`COORD.lean`](COORD.lean)
- [`COUNT.lean`](COUNT.lean)
- [`EX23.lean`](EX23.lean)
- [`EXIT.lean`](EXIT.lean)
- [`EXITD.lean`](EXITD.lean)
- [`FIN.lean`](FIN.lean)
- [`GENG.lean`](GENG.lean)
- [`HALF.lean`](HALF.lean)
- [`HALFJ.lean`](HALFJ.lean)
- [`JOIN23.lean`](JOIN23.lean)
- [`L12.lean`](L12.lean)
- [`L12B.lean`](L12B.lean)
- [`LIM.lean`](LIM.lean)
- [`LIMD.lean`](LIMD.lean)
- [`LIMF.lean`](LIMF.lean)
- [`MZ.lean`](MZ.lean)
- [`MZPLAN.lean`](MZPLAN.lean)
- [`PATH.lean`](PATH.lean)
- [`PLAN.lean`](PLAN.lean)
- [`PLAN2.lean`](PLAN2.lean)
- [`PLAN3.lean`](PLAN3.lean)
- [`PLANU.lean`](PLANU.lean)
- [`SEC58.lean`](SEC58.lean)
- [`SHARP3.lean`](SHARP3.lean)
- [`SHARP4.lean`](SHARP4.lean)
- [`SHARP4J.lean`](SHARP4J.lean)
- [`THM1.lean`](THM1.lean)
- [`axioms.txt`](axioms.txt)
