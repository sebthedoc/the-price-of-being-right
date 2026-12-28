# When traders who trust their own information keep trading

When do traders who trust their own information more than that of others keep trading?

*Who asked.* Albert S. Kyle, Anna A. Obizhaeva and Yajun Wang, Smooth Trading with Overconfidence and Market Power, *Review of Economic Studies* 85(1), 2018, pages 611 to 662. The problem is Conjecture 1 on page 625:

"Extensive numerical calculations lead us to conjecture that the existence condition for the continuous-time model is exactly the same as the existence condition for the one-period model: Conjecture 1. (Existence Condition). A steady-state, Bayesian-perfect equilibrium with symmetric, linear flow-strategies exists if and only if" the following holds, which is formula (38) there:

$$
\Delta_H:=\frac{\tau_H^{1/2}}{\tau_L^{1/2}}-2-\frac{2}{N-2}\gt 0
$$

*The answer.* The conjecture is right. Whenever $\Delta_H\gt 0$ there is an equilibrium with trade. Without it there is none whose value function is twice continuously differentiable and solves the Bellman equation (A38) of the paper.

*What it means for prices and markets.* In this market nobody trades for reasons from outside. All $N$ traders know the same model, and each gets news of their own about the value. They differ in one thing only: everybody thinks that their own news is more exact than the others think it is. That alone can keep a market going. Each trader is large enough to move the price, so each one trades slowly, to keep down what the own trading does to the price. The answer says how much people must trust themselves for trade to be worth it all the same. The line does not depend on how patient the traders are, how much they fear risk, or how fast the value changes.

*An example with invented figures.* Let $\tau_H$ be how exact a trader takes their own news to be, and $\tau_L$ how exact they take the news of each other trader to be. With three traders $\tau_H$ must be more than $16$ times $\tau_L$, with four more than $9$ times, with ten more than $5.06$ times, and with very many a little more than $4$ times. So if each takes their own news to be $10$ times as exact, three traders do not trade and four do.

*The exact theorem.* Let $N\ge 3$ and let all other parameters be above zero. The paper brings the question down to six equations, (A57) to (A62), in six unknowns: $\gamma_P$, $\psi_{SS}$, $\psi_{Sn}$, $\psi_{nn}$, $\psi_{nx}$ and $\psi_{xx}$. Here $\gamma_P$ belongs to the effect of trading on the price, and $\gamma_S=(N-1)\gamma_P\psi_{SS}/(rA)$ is the speed at which a trader moves towards the holding they want, with $r$ for impatience and $A$ for the fear of risk. The six equations have a solution with

$$
\gamma_P\gt 0,\qquad \gamma_S\gt 0,\qquad \psi_{nn}x^2+2\psi_{nx}xz+\psi_{xx}z^2\le 0
$$

(the last for all numbers $x$ and $z$) if and only if $\Delta_H\gt 0$. At such a solution no plan that keeps to the budget rule (A20) of the paper is better for a trader than the plan of the paper.

*The third condition.* It is ours. Theorem 3 of the paper asks only for the first two. They are not enough: for $N=3$ with $\tau_H=\tau_L=\tau_0=1$, $r=A=\alpha_D=\sigma_D=1$, $\alpha_G=9/8$ and $\sigma_G=5/2$ the six equations have an exact solution with $\gamma_P\gt 0$ and $\gamma_S\gt 0$, although $\Delta_H=-3$. It is no equilibrium, since there are states in which a trader would do better by never trading again. The paper assumes $\tau_H\gt\tau_L$; an example of that kind, with $\Delta_H=-5/2$, was checked by exact arithmetic.

*What it does not say.* Equilibrium means one with trade, since the paper itself notes that not trading at all is always an equilibrium. A competing plan has to keep only to the budget rule (A20) of the paper's definition. Under a narrower rule, by which each competing plan must also meet the limit condition (A64), a trader would not be free to stop, and the statement would change. The paper also allows $\tau_L=0$, where the fraction in (38) has no value.

*The later model with crowding.* The same condition holds in the authors' later model in Trading in Crowded Markets (version of 17 February 2025), in which a trader believes a share theta of the others to be as well informed as they are and the noise in the signals has correlation rho, with 0 <= rho < 1. The authors report that numerical calculations suggest the continuous-time existence condition equals the one-period condition (13). It does, with the same third condition as above: the six equations (A-31) to (A-36) have a solution with gamma_P > 0, gamma_S > 0 and psi_nn x^2 + 2 psi_nx x z + psi_xx z^2 <= 0 for all x and z if and only if (13) holds, and at such a solution no plan that keeps to the budget rule (A20) of the 2018 paper is better than the plan of the paper. When (13) fails there is no equilibrium with trade whose value function is twice continuously differentiable and solves the Bellman equation (A-23). As before, the two sign conditions of the paper's Theorem 2 are not enough by themselves. This extension is proved on paper; Lean has checked only the case rho = theta = 0 of the 2018 paper's equations. The journal version was not read. The proof is in [CROWDED.md](CROWDED.md).

*Lean.* The files are [Main.lean](Main.lean), with the theorems `KOW.Market.existence_condition`, `KOW.Par.value_form` and `KOW.Market.signs_alone_do_not_suffice`, and [Comparison.lean](Comparison.lean), with the theorem `KOWV.plan_of_paper_is_best`. Lean checks that the paper's equations have a solution of the needed kind exactly under the stated condition, and that at such a solution no other plan does better. For the second step it takes as given the paper's filtering and Bellman equation and standard facts of stochastic calculus about the model's own processes (Girsanov's theorem and linear stochastic equations); these, and that the paper's plan keeps the budget rule, are proved or cited on paper. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/kow-existence/Main.lean`. The same command with the other name runs the second file.

*Known before.* The model, the six equations and the conjecture are the work of the authors. They proved the same condition for the model with one period. In 2025, in Trading in Crowded Markets (*Journal of Financial and Quantitative Analysis*), they still write that extensive numerical calculations suggest the condition.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the works that cite the paper (75 records in OpenCitations and 73 in Semantic Scholar, most of them by title only), at the drafts of the paper from 2013 to 2016, at later papers of the authors, at theses from Maryland, and at the web by title, authors and topic. We found no earlier solution. Google Scholar, which counts 163 citing works, could not be searched to the end, and OpenAlex and SSRN were not used.

*The proof.* It is written out for people in two parts: [PROOF.md](PROOF.md) for the equations, and [VERIFICATION.md](VERIFICATION.md) for the step from the equations to the market. AI sessions that had no part in the solution held the formal statements against the printed words and followed the second part step by step. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
