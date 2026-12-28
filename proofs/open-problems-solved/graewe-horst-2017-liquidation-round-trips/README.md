# Problem 246: Round trips can be optimal when liquidating with instantaneous and persistent price impact

**Status:** Whole. Edition v53.147.

**Source:** P. Graewe and U. Horst, Optimal Trade Execution with Instantaneous Price Impact and Stochastic Resilience, arXiv:1611.03435v4, Section 6.

*The question.* Graewe and Horst (arXiv:1611.03435v4, Section 6): "Several open problems remain. First, we cannot guarantee non-negativity of the trading rate. Intuitively, price-triggered round trips should not be beneficial if y = 0. Based on our analysis, they can not be ruled out, though."

*The answer.* They cannot be ruled out. A trader must sell one share by time $T$, paying the cost $E\int_0^T (\eta\xi^2/2 + \xi Y + \lambda X^2/2)\,dt$ with $dY = (-\rho Y + \gamma\xi)\,dt$, $Y_0 = 0$. There are coefficients satisfying the paper's Assumption 2.1 for which the unique optimal strategy sells and, during part of the period, buys.

*The exact theorem.* Let $0 < a < T$, $\rho = 0$ and $\lambda = L$ on $(0,a]$, and $\lambda \le M$ on $(a,T]$. Let $R = \int_a^T (1 - e^{-\int_0^t \rho})\,dt$. If
$$\eta + \gamma (R + T - a) + M (T-a)^2/2 < \gamma R \cosh(a \sqrt{L/\eta}),$$
then the unique optimal strategy buys on a set of times of positive length. Hence, for any bounded $\rho, \lambda$ after $a$ with $\rho$ not zero there, a large enough $L$ forces a round trip. Example: $\eta = 0.1$, $\gamma = 20$, $T = 1$, $(\lambda,\rho) = (10,0)$ before $t = 1/2$ and $(0,10)$ after. Coefficients may also be taken infinitely differentiable and strictly positive.

*What it does not say.* It does not say when the trading rate is non-negative. The examples use time-dependent coefficients; for constant ones Chen, Horst and Tran (arXiv:1912.06426) state that the rate is positive, and they remark, without proof that we found, that this need not hold for stochastic parameters. A talk by Horst (2016) says that random round trips cannot be ruled out. Our coefficients are deterministic. We quote arXiv v4; we have not read the journal text (SIAM J. Control Optim. 55, 2017). We found no earlier proof in a search that was not exhaustive.

*Lean.* `RoundTrip.hasRoundTrip_of`, `RoundTrip.large_penalty`, `RoundTrip.example1_round_trip`, `RoundTrip.smooth_round_trip`, `RoundTrip.random_controls` (random strategies do not help). Lean 4 with Mathlib, no sorry, standard axioms. Existence, uniqueness and optimality are proved in the file. 28 December 2026. The file is [Main.lean](Main.lean). The written proof is in [PROOF.md](PROOF.md).

## Files

- [`PROOF.md`](PROOF.md)
- [`Main.lean`](Main.lean)
- [`axioms.txt`](axioms.txt)
