# Problem 244: How fast does the chance of a wrong choice fall when people learn from each other with Gaussian signals?

**Status:** Whole. Edition v53.144.

*Who asked.* Wade Hann-Caruthers, Vadim V. Martynov and Omer Tamuz, The speed of sequential asymptotic learning, arXiv:1707.02689v3, Sections 3.4 and 4 (published in Journal of Economic Theory 173, 2018). Quote exactly: "For the Gaussian case, while we cannot estimate p_t precisely, Theorem 5 immediately implies a lower bound: p_t is at least k/t^{1+ε}, for every ε > 0 and k that depends on ε." and "For the Gaussian case we also provide a lower bound for the probability of mistake. Finding a matching upper bound seems beyond our reach at the moment, and provides a compelling open problem for further research."

*The setting.* The state is +1 or -1, each with probability one half. Agent t gets a private signal, normal with mean equal to the state and variance σ², sees all earlier actions, and takes the action that matches the more likely state. p_t is the probability that agent t is wrong.

*The answer.* The exact order of p_t is exp(-(2√2/σ) √(log t)): there are positive constants C1 and C2, depending on σ, with C1 exp(-(2√2/σ) √(log t)) ≤ p_t ≤ C2 exp(-(2√2/σ) √(log t)) for all large t. So t^r p_t tends to infinity for every r > 0. The authors' lower bound is true but far from the truth, and no upper bound of the form k/t^{1+ε}, or of any negative power of t, exists.

*What it means.* When people see only what others did, the chance of being wrong falls more slowly than any power of the number of people who have gone before.

*What it does not say.* The constants C1 and C2 are not computed, and whether p_t divided by the exponential has a limit is not shown. Equal prior odds and Gaussian signals only; the time until learning is not treated.

*Lean.* [Main.lean](Main.lean): SocialLearning.mistake_order (the bounds), SocialLearning.no_polynomial_bound, SocialLearning.pub_is_bayes (the public ratio used in the proof is the Bayesian one). It starts from independent Gaussian signals and Bayesian actions; standard axioms only. The written proof is in [PROOF.md](PROOF.md).

*How we searched.* 28 December 2026, by the solver and by a second AI session: web, citing works, later papers on the speed of social learning, theses of Martynov and Huang. No earlier answer found. The paginated journal text was not read; the copy on Omer Tamuz's page (tamuz.caltech.edu/papers/cascades.pdf, November 2017) still states the problem as open. Not refereed by a human.

## Files

- [`PROOF.md`](PROOF.md)
- [`Main.lean`](Main.lean)
- [`axioms.txt`](axioms.txt)
