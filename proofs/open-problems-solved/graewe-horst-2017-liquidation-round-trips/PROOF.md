# Round trips can be optimal when liquidating with instantaneous and persistent price impact

## The exact theorem

Let $0 < a < T$, $\rho = 0$ and $\lambda = L$ on $(0,a]$, and $\lambda \le M$ on $(a,T]$. Let $R = \int_a^T (1 - e^{-\int_0^t \rho})\,dt$. If
$$\eta + \gamma (R + T - a) + M (T-a)^2/2 < \gamma R \cosh(a \sqrt{L/\eta}),$$
then the unique optimal strategy buys on a set of times of positive length. Hence, for any bounded $\rho, \lambda$ after $a$ with $\rho$ not zero there, a large enough $L$ forces a round trip. Example: $\eta = 0.1$, $\gamma = 20$, $T = 1$, $(\lambda,\rho) = (10,0)$ before $t = 1/2$ and $(0,10)$ after. Coefficients may also be taken infinitely differentiable and strictly positive.

## Proof

Deterministic coefficients make the cost a strictly convex functional of the path, so there is one optimal strategy and it satisfies $\eta\xi + \gamma Z + \int_0^t \lambda X = c$, where $Z(t) = \int_0^T e^{-|P(t)-P(s)|}\xi(s)\,ds$ and $P(t) = \int_0^t \rho$. If $\xi \ge 0$, then on $(0,a]$, where $Z$ is constant, $X'' = (L/\eta) X$, so $X(a) \le 1/\cosh(a\sqrt{L/\eta})$. Comparing the first order condition at $t > a$ with $t = a$ and integrating over $(a,T]$ gives $\gamma R \le X(a)\,(\eta + \gamma(R+T-a) + M(T-a)^2/2)$, against the assumption. Smooth coefficients: the optimal strategy depends continuously in $L^2$ on $(\rho,\lambda)$, so a round trip survives a small perturbation.
