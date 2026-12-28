# Problem 247: Against a mean-based learner with three actions the two forms of Conjecture 11 give the optimal value

**Status:** Part. Edition v53.152.

**Source:** Yuan Deng, Jon Schneider and Balasubramanian Sivan, Strategizing against No-regret Learners, NeurIPS 2019 and arXiv:1909.13861. It is Conjecture 11 in arXiv version 2 and Conjecture 10 in version 1 and in NeurIPS 2019.

*The question.* *"The value $U^*$ is achieved by either: 1. The average utility of a policy starting at the origin and consisting of at most $N$ steps (in distinct regions). 2. The average utility of a path of at most $N$ steps (in distinct regions) which starts at some point $P$ and returns to $\lambda P$ for some $\lambda \ge 1$."*

Here an optimizer plays a repeated game against a mean-based no-regret learner with $N$ actions, and $U^*$ is the best average payoff of the optimizer in the control problem to which the authors reduce the game.

*The answer.* In part. For a learner with three actions, the optimizer's value against a mean-based learner equals the supremum over the two forms of Conjecture 11: at most three steps from the origin, or from $P$ to $\lambda P$ with $\lambda \ge 1$, in the paper's reduced coordinates. With four actions the value need not be attained by any finite path of either form. Open: the supremum form for four or more learner actions, and attainment with three.

*What it does not say.* The conjecture is neither solved nor disproved. The four-action example only shows that "achieved" cannot be read literally: that game satisfies the supremum form. With three actions it is neither proved nor disproved that the value is attained. The result is stated in the paper's reduced coordinates, where states that differ by a common constant are the same; on a reading in the unreduced coordinates the three-action statement is not proved.

*Lean.* Lean checks that any number bounding the average of every path of the two forms also bounds the average of every policy from the origin (`Conj11Three.conjecture11_three_actions`). The other inequality, that each form is a lower bound for the value, is the paper's argument and is not in Lean; a second AI session checked it on paper. For the four-action example Lean checks the standing assumptions, that the value is 1 and is approached by three steps from $P$ to $\lambda P$, and that no finite path of either form attains it, with any number of steps (`Conj11.sup_from_origin`, `Conj11.sup_three_steps`, `Conj11.not_attained_origin`, `Conj11.not_attained_scaled`, `Conj11.gain_le_time`). Lean 4 with Mathlib, no sorry, standard axioms. The file is [Main.lean](Main.lean).

*What was known before.* The NeurIPS paper and the 2025 revision (version 2) both leave the statement open. Assos, Dagan and Daskalakis (arXiv:2407.04889) still call it a conjecture and prove hardness results for many actions; we found there no proof or disproof. We searched the text of arXiv 2503.04202, 2610.36261, 2608.18067 and 2607.23049 and made three web searches, and found no earlier proof. The list of citing works could not be walked, so the search is limited. 28 December 2026. Not refereed by a human.

## Files

- [`Main.lean`](Main.lean)
- [`axioms.txt`](axioms.txt)
