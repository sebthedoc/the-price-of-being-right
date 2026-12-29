# Hoang and Raschel (2026): Vanishing-drift cone survival conjecture

Problem 272 in *The Price of Being Right* (Edition v53.208, status: `part`, `math.PR`, Sig 4/5).
Source: Viet Hung Hoang and Kilian Raschel, "Survival probabilities for random walks in cones: the vanishing-drift regime", arXiv:2612.30979v1 (`math.PR`, `math.CO`), submitted 18 Dec 2026 (PDF dated 21 Dec 2026, 33 pp.), Section 1, p. 3, eq. (3).
Audit: `swarm6/gate/hoang-raschel/GATE.md` (verdict `PARTIAL`, 29 Dec 2026; ledger `V-11319`).

## 1. Exact conjecture statement and current status

Verbatim conjecture from Section 1, p. 3 of arXiv:2612.30979v1:

> Conjecture. Denote $\kappa_{d,p} = 2^{1-p} \pi^{d/2} / \Gamma(p + d/2)$. Under the above assumptions, for every fixed $x \in C \cap \mathbb{Z}^d$, we have
> $$\mathbb{P}_x(\tau = \infty) \sim \kappa_{d,p} |\vec{d}|^p V(x) h\left(\frac{\vec{d}}{|\vec{d}|}\right). \qquad (3)$$

Assumptions in Section 1 (p. 3) and normalization in Section 2.5 (pp. 11-13):

- $C \subset \mathbb{R}^d$ ($d \ge 2$) is an open convex cone with sufficiently regular boundary (normal in the sense of Garbit and Raschel 2014).
- A family of random walks on $\mathbb{Z}^d$ indexed by $t \in [0, t_0]$ converges as $t \to 0$ to a centered walk with positive-definite covariance matrix $\Sigma$. Transition probabilities are twice right-differentiable at $t = 0$, with drift $\vec{d}(t) = tm + o(t)$ ($m$ fixed in the interior of $C$) and covariance $\Sigma_t = \Sigma + O(t)$.
- Walks are irreducible when killed upon leaving $C$ and have uniformly bounded polynomial moments of sufficiently high order.
- Choose $A$ with $A\Sigma A^\top = I_d$. On $\Theta = (AC) \cap S^{d-1}$, let $\lambda_1, \varphi_1 > 0$ be the principal Dirichlet eigenvalue and eigenfunction of $-\Delta_{S^{d-1}}$ normalized by $\int_\Theta \varphi_1(\omega)^2 \, d\omega = 1$. Set
  $$p = \sqrt{\lambda_1 + \left(\frac{d}{2} - 1\right)^2} - \left(\frac{d}{2} - 1\right), \qquad u(x) = |x|^p \varphi_1\left(\frac{x}{|x|}\right), \qquad h = u \circ A.$$
- $V$ is the unique positive harmonic function of the limiting centered walk killed on $C^c$, normalized by $V(\lfloor rx \rfloor) \sim h(rx) = r^p h(x)$ as $r \to \infty$ along fixed interior directions $x \in C$.

Known results verified against arXiv:2612.30979v1:

- Brownian setting (Proposition 15, Section 5, p. 26, eq. (29)): proved in full generality using Garbit and Raschel (2014, Thm. C and Lem. 7), giving $\mathbb{P}_x^{\vec{d}}(\tau_C = \infty) \sim \kappa_{d,p} t^p u(x) u(m)$ with $\kappa_{d,p} = 2^{1-p} \pi^{d/2} / \Gamma(p + d/2)$.
- Discrete setting (Theorem 1, Section 1, p. 4): proved for small-step random walks in the quarter plane ($d = 2$, $C = (0, \infty)^2$) satisfying Assumptions 1-3 (non-degeneracy, non-diagonality, interior drift direction) via complex analysis, conformal gluing, and degenerating elliptic curves.
- Explicit quarter-plane illustrations in Section 4: simple random walk ($p = 2$), tandem walk ($p = 3$), non-homogeneous five-step walk ($p = 3$), and Gouyou-Beauchamps walk ($p = 4$, type $B_2$).
- Status check (29 Dec 2026): arXiv:2612.30979v1 is the only version on arXiv; no resolution, counterexample, or follow-up was found as of 29 Dec 2026.

## 2. Exact values of $\kappa_{d,p}$ and normalized constants

| Cone | $d$ | $p$ | $\kappa_{d,p}$ | Numerical value |
|---|---:|---:|---|---:|
| Half-line $(0, \infty)$ | 1 | 1 | $2$ | $2.0000000000$ |
| Quadrant $(0, \infty)^2$ | 2 | 2 | $\pi/4$ | $0.7853981634$ |
| Wedge $\pi/3$ ($A_2$ planar) | 2 | 3 | $\pi/24$ | $0.1308996939$ |
| Wedge $\pi/4$ ($B_2$ planar) | 2 | 4 | $\pi/192$ | $0.0163624617$ |
| Wedge $\pi/6$ ($G_2$ planar) | 2 | 6 | $\pi/23040$ | $0.0001363538$ |
| Slit plane ($2\pi$) | 2 | $1/2$ | $2\sqrt{2\pi}$ | $5.0132565493$ |
| Orthant $(0, \infty)^3$ | 3 | 3 | $2^{-2}\pi^{3/2}/\Gamma(9/2)$ | $0.1196797201$ |
| Weyl $A_2$ ($x_1 < x_2 < x_3$) | 3 | 3 | $2^{-2}\pi^{3/2}/\Gamma(9/2)$ | $0.1196797201$ |
| Weyl $A_3$ ($x_1 < x_2 < x_3 < x_4$) | 4 | 6 | $2^{-5}\pi^2/\Gamma(8)$ | $0.0000611955$ |
| Weyl $B_3$ ($0 < x_1 < x_2 < x_3$) | 3 | 9 | $2^{-8}\pi^{3/2}/\Gamma(21/2)$ | $0.0000000192$ |
| Orthant $(0, \infty)^4$ | 4 | 4 | $2^{-3}\pi^2/\Gamma(6)$ | $0.0102808379$ |

For a cone whose harmonic polynomial is $P_C(x)$ (homogeneous of degree $p$), writing $u(x) = c_C P_C(x)$ with $c_C = (\int_{C \cap S^{d-1}} P_C(\omega)^2 \, d\omega)^{-1/2}$, the combined constant appearing in the survival asymptotic $\kappa_{d,p} c_C^2$ simplifies to exact rational constants for every classical infinite family:

1. Positive orthant $(0, \infty)^d$ ($p = d$, $P(x) = \prod_{i=1}^d x_i$):
   $$\int_{(0,\infty)^d \cap S^{d-1}} (\omega_1 \cdots \omega_d)^2 \, d\omega = \frac{1}{2^{d-1}} \frac{\Gamma(3/2)^d}{\Gamma(3d/2)} = \frac{\pi^{d/2}}{2^{2d-1} \Gamma(3d/2)},$$
   hence $c_d^2 = 2^{2d-1} \Gamma(3d/2) \pi^{-d/2}$ and $\kappa_{d,d} c_d^2 = 2^d$.

2. Weyl chamber $A_{n-1} = \{x_1 < x_2 < \dots < x_n\} \subset \mathbb{R}^n$ ($d = n$, $p = n(n-1)/2$, $\Delta_{A_{n-1}}(x) = \prod_{1 \le i < j \le n} (x_j - x_i)$):
   By the Mehta integral $\int_{\mathbb{R}^n} \Delta_{A_{n-1}}(x)^2 e^{-|x|^2/2} \, dx = (2\pi)^{n/2} \prod_{k=1}^n k!$, dividing by $|S_n| = n!$ and the radial factor $2^{p+n/2-1} \Gamma(p+n/2)$ gives
   $$c_{A_{n-1}}^2 = \frac{2^{p-1} \Gamma(p+n/2)}{\pi^{n/2} \prod_{k=1}^{n-1} k!}, \qquad \kappa_{n,p} c_{A_{n-1}}^2 = \frac{1}{\prod_{k=1}^{n-1} k!}.$$

3. Weyl chamber $B_n = \{0 < x_1 < x_2 < \dots < x_n\} \subset \mathbb{R}^n$ ($d = n$, $p = n^2$, $\Delta_{B_n}(x) = (\prod_{i=1}^n x_i) \prod_{1 \le i < j \le n} (x_j^2 - x_i^2)$):
   By the Laguerre-Selberg integral (substituting $y_i = x_i^2/2$ with weight $\prod y_i^{a-1/2} e^{-y_i}$ at $a = 1, c = 1$; equivalently $a = 3/2$ under the convention $\prod y_i^{a-1} e^{-y_i}$) and Legendre duplication, dividing by $|B_n| = 2^n n!$ yields
   $$\frac{I_{B_n}}{|B_n|} = 2^{-n/2} \pi^{n/2} \prod_{k=0}^{n-1} (2k+1)!, \qquad c_{B_n}^2 = \frac{2^{p+n-1} \Gamma(p+n/2)}{\pi^{n/2} \prod_{k=0}^{n-1} (2k+1)!}, \qquad \kappa_{n,p} c_{B_n}^2 = \frac{2^n}{\prod_{k=0}^{n-1} (2k+1)!}.$$

4. Weyl chamber $D_n = \{|x_1| < x_2 < \dots < x_n\} \subset \mathbb{R}^n$ ($d = n$, $p = n(n-1)$, $\Delta_{D_n}(x) = \prod_{1 \le i < j \le n} (x_j^2 - x_i^2)$):
   Similarly (with weight $\prod y_i^{a-1/2} e^{-y_i}$ at $a = 0, c = 1$; equivalently $a = 1/2$ under $\prod y_i^{a-1} e^{-y_i}$) and dividing by $|D_n| = 2^{n-1} n!$,
   $$\frac{I_{D_n}}{|D_n|} = 2^{1-n/2} \pi^{n/2} \prod_{k=0}^{n-1} (2k)!, \qquad c_{D_n}^2 = \frac{2^{p+n-2} \Gamma(p+n/2)}{\pi^{n/2} \prod_{k=0}^{n-1} (2k)!}, \qquad \kappa_{n,p} c_{D_n}^2 = \frac{2^{n-1}}{\prod_{k=0}^{n-1} (2k)!}.$$

For $n = 2$ in type $B_2$, this gives $\kappa_{2,4} c_{B_2}^2 = 4 / (1! \cdot 3!) = 2/3$, matching the Gouyou-Beauchamps planar wedge constant $16/24 = 2/3$ from Section 5 of arXiv:2612.30979v1.

## 3. Partial theorems proved in all dimensions

The general conjecture remains open. Two elementary, rigorous partial theorems hold in arbitrary dimension (complementing Theorem 1 of arXiv:2612.30979v1, which covers general small-step walks in the quarter plane $d = 2$).

### Theorem A (Product orthants in arbitrary dimension $d \ge 1$, non-skip-free increments)

Let $C = (0, \infty)^d$ ($d \ge 1$). Consider a family of random walks $S_k = (S_k^{(1)}, \dots, S_k^{(d)})$ on $\mathbb{Z}^d$ with independent integer-valued coordinates such that for each $i = 1, \dots, d$:
- $\mathbb{E}_t[\xi^{(i)}] = d_i(t) = t m_i + o(t)$ with $m_i > 0$,
- $\operatorname{Var}_t(\xi^{(i)}) = \sigma_i^2 + O(t)$ with $\sigma_i^2 > 0$,
- the limiting centered coordinate walk is irreducible on $\mathbb{Z}$ and $\mathbb{E}_t[S_{\tau_+^{(i)}}^{(i)}] \to \mathbb{E}_0[S_{\tau_+^{(i)}}^{(i)}]$ as $t \downarrow 0$ (where $\tau_+^{(i)}$ is the first strict ascending ladder epoch).

Then for every fixed $x = (x_1, \dots, x_d) \in \mathbb{N}^d$,
$$\mathbb{P}_x^{(t)}(\tau_C = \infty) \sim \kappa_{d,d} |\vec{d}(t)|^d V(x) h\left(\frac{\vec{d}(t)}{|\vec{d}(t)|}\right),$$
where $h(x) = c_d \prod_{i=1}^d (x_i / \sigma_i)$, $V(x) = c_d \prod_{i=1}^d (V_i(x_i) / \sigma_i)$, and $V_i(x_i) = \mathbb{E}_0[H_0^{(i),s}] U_0^{(i),s}(x_i)$ is the unique positive harmonic function of the $i$-th centered coordinate walk killed on $(-\infty, 0]$, normalized by $V_i(x_i) \sim x_i$ as $x_i \to \infty$.

Proof: By independence, $\mathbb{P}_x^{(t)}(\tau_C = \infty) = \prod_{i=1}^d \mathbb{P}_{x_i}^{(i,t)}(\tau_{(0,\infty)} = \infty)$. In each coordinate, the all-time negative infimum $M_- = -\inf_{k \ge 0} S_k$ is a compound geometric sum of strict descending ladder heights $H_r^s \in \mathbb{N}$, so $\mathbb{P}_{x_i}(\tau_{(0,\infty)} = \infty) = (1 - \mathbb{P}_t(\tau_-^s < \infty)) U_t^s(x_i)$. Because $H_r^s \ge 1$ a.s., for fixed $x_i \in \mathbb{N}$ the renewal function $U_t^s(x_i) = \sum_{r=0}^{x_i - 1} \mathbb{P}_t(\tau_-^s < \infty)^r \mathbb{P}_t(H_1^s + \dots + H_r^s < x_i)$ is a finite sum; by Fatou's lemma and $\mathbb{P}_0(\tau_-^s < \infty) = 1$, $q_t = \mathbb{P}_t(\tau_-^s < \infty) \to 1$ and each point mass $\mathbb{P}_t(\tau_-^s < \infty, -S_{\tau_-^s} = h) \to \mathbb{P}_0(-S_{\tau_-^s} = h)$, so $U_t^s(x_i) \to U_0^s(x_i)$ as $t \downarrow 0$.

From the Wiener-Hopf factorization
$$1 - \mathbb{E}_t[e^{i\theta X}] = (1 - \mathbb{E}_t[e^{i\theta S_{\tau_+}}])(1 - p_0(t))(1 - \mathbb{E}_t[e^{i\theta S_{\tau_-^s}} \mathbf{1}_{\{\tau_-^s < \infty\}}]),$$
where $p_0(t) = \mathbb{P}_t(\tau_-^w < \infty, S_{\tau_-^w} = 0)$, differentiating once at $\theta = 0$ for $t > 0$ gives $d_i(t) = \mathbb{E}_t[S_{\tau_+}] (1 - p_0(t)) (1 - q_t)$, and differentiating twice at $\theta = 0$ for $t = 0$ gives $\sigma_i^2 / 2 = \mathbb{E}_0[S_{\tau_+}] (1 - p_0(0)) \mathbb{E}_0[-S_{\tau_-^s}]$. Since $p_0(t) \to p_0(0) < 1$ (by Fatou and $\mathbb{P}_0(\tau_-^w < \infty) = 1$) and $\mathbb{E}_t[S_{\tau_+}] \to \mathbb{E}_0[S_{\tau_+}]$, dividing yields $1 - q_t \sim (2 d_i(t) / \sigma_i^2) \mathbb{E}_0[H_0^s]$. Taking the product over $i = 1, \dots, d$ gives $\prod_{i=1}^d (2 d_i(t) V_i(x_i) / \sigma_i^2)$. Because $A = \operatorname{diag}(1/\sigma_1, \dots, 1/\sigma_d)$ satisfies $A\Sigma A^\top = I_d$ and $AC = C$, and $\kappa_{d,d} c_d^2 = 2^d$, this equals $\kappa_{d,d} |\vec{d}(t)|^d V(x) h(\vec{d}(t)/|\vec{d}(t)|)$. No small-step restriction is needed. (The hypothesis $\mathbb{E}_t[S_{\tau_+}] \to \mathbb{E}_0[S_{\tau_+}]$ holds automatically under uniformly bounded support or uniformly bounded $2+\delta$ moments.)

### Theorem B (Weyl chambers $A_{n-1}, B_n, D_n$ in arbitrary dimension $n \ge 2$)

Prior-art context: for synchronous walks in Weyl chambers, the underlying exact alternating-sum formula for infinite survival probabilities is a known instance of Lecouvey, Lesigne, and Peigne (2012, *Proc. Lond. Math. Soc.* 104(2):323-358, Cor. 7.4.3), and the convergence of conditioned transition probabilities as drift vanishes is studied in Despax (2018, *Markov Process. Relat. Fields* 24(5):733-758); both papers are cited in arXiv:2612.30979v1. Neither arXiv:2612.30979v1 nor those references explicitly extract the vanishing-drift survival asymptotic matching Conjecture (3) with the exact Brownian constant $\kappa_{n,p}$ for all $n \ge 2$ in types $A_{n-1}, B_n, D_n$.

Let $W$ be the open Weyl chamber of type $A_{n-1}$ ($n \ge 2$), $B_n$ ($n \ge 2$), or $D_n$ ($n \ge 2$) in $\mathbb{R}^n$, with homogeneity exponent $p = n(n-1)/2$, $n^2$, or $n(n-1)$, respectively. Consider the synchronous random walk $S_k = (S_k^{(1)}, \dots, S_k^{(n)})$ with independent increments $\xi_k^{(i)} \in \{-1, +1\}$ having $\mathbb{P}_t(\xi_k^{(i)} = +1) = (1 + d_i(t))/2$, where $\vec{d}(t) = tm + o(t)$ with $m \in W$ (so $\Sigma_t = \operatorname{diag}(1 - d_i(t)^2) = I_n + O(t^2)$). Set $\theta_i(t) = \operatorname{artanh}(d_i(t)) = t m_i + o(t)$, so that $\mathbb{P}_t(\xi_k^{(i)} = \pm 1) = e^{\pm \theta_i} / (2 \cosh \theta_i)$.

For every fixed $x \in W \cap \mathbb{Z}^n$ whose coordinates all share the same parity ($x_1 \equiv \dots \equiv x_n \pmod 2$), the exact infinite survival probability is:
- Type $A_{n-1}$: $\mathbb{P}_x^{(t)}(\tau_W = \infty) = e^{-\langle \theta, x \rangle} \det[e^{\theta_j x_i}]_{i,j=1}^n$.
- Type $B_n$: $\mathbb{P}_x^{(t)}(\tau_W = \infty) = 2^n e^{-\langle \theta, x \rangle} \det[\sinh(\theta_j x_i)]_{i,j=1}^n$.
- Type $D_n$: $\mathbb{P}_x^{(t)}(\tau_W = \infty) = 2^{n-1} e^{-\langle \theta, x \rangle} (\det[\cosh(\theta_j x_i)]_{i,j=1}^n + \det[\sinh(\theta_j x_i)]_{i,j=1}^n)$.

Consequently, as $t \downarrow 0$,
$$\mathbb{P}_x^{(t)}(\tau_W = \infty) \sim \kappa_{n,p} |\vec{d}(t)|^p V(x) h\left(\frac{\vec{d}(t)}{|\vec{d}(t)|}\right),$$
where $V = h = c_W \Delta_W$ (the discrete and Brownian harmonic functions coincide on the lattice).

Proof: Write $F_\theta^W(x) = e^{-\langle \theta, x \rangle} \sum_{w \in W_G} \operatorname{sgn}(w) e^{\langle w(\theta), x \rangle}$, where $W_G$ is the corresponding Weyl group ($S_n$, $\{\pm 1\}^n \rtimes S_n$, or its even-sign subgroup). Taking one synchronous step multiplies the $w$-term by $\prod_{i=1}^n \cosh((w(\theta))_i) / \cosh(\theta_i) = 1$ (since $\cosh$ is even and $w$ permutes coordinates), so $F_\theta^W$ is exact discrete harmonic for the tilted walk. It vanishes identically on every boundary hyperplane of $W$ because the reflection across that hyperplane reverses the sign of the sum. Because all coordinates share the same parity at time $0$ and step by $\pm 1$ simultaneously, all $S_k^{(j)} \pm S_k^{(i)}$ are always even and change by $\{-2, 0, +2\}$ per step (and each $S_k^{(i)}$ changes by $\pm 1$); hence the walk cannot leave $W$ without hitting a boundary hyperplane, so $F_\theta^W(S_{\tau_W}) = 0$ on $\{\tau_W < \infty\}$. For all $\theta, x \in W$ (including the $D_n$ case $\theta_1 < 0 < x_1$, since flipping $\theta_1$ requires also flipping some $\theta_j$ with $j \ge 2$ and $|\theta_1| < \theta_j$, $x_1 < x_j$), $\langle w(\theta) - \theta, x \rangle < 0$ for every $w \neq \mathrm{id}$, so $|F_\theta^W| \le |W_G|$ on $W$. On $\{\tau_W = \infty\}$, the strong law gives $\langle w(\theta) - \theta, S_k \rangle \to -\infty$ a.s. for all $w \neq \mathrm{id}$, hence $F_\theta^W(S_k) \to 1$ a.s. Optional stopping and dominated convergence yield $\mathbb{P}_x^{(t)}(\tau_W = \infty) = F_\theta^W(x)$.

Expanding the determinants by multilinearity (Cauchy-Binet) in powers of $\theta = tm + o(t)$ isolates the unique lowest-degree term:
- Type $A_{n-1}$: $\det[e^{\theta_j x_i}] \sim \Delta_{A_{n-1}}(x)\Delta_{A_{n-1}}(\theta) / \prod_{k=0}^{n-1} k!$.
- Type $B_n$: $2^n \det[\sinh(\theta_j x_i)] \sim 2^n \Delta_{B_n}(x)\Delta_{B_n}(\theta) / \prod_{k=0}^{n-1} (2k+1)!$.
- Type $D_n$: $2^{n-1} (\det[\cosh(\theta_j x_i)] + \det[\sinh(\theta_j x_i)]) \sim 2^{n-1} \Delta_{D_n}(x)\Delta_{D_n}(\theta) / \prod_{k=0}^{n-1} (2k)!$ (the $\sinh$ determinant has degree $n^2 > n(n-1)$ and is negligible).

Comparing with the exact Mehta/Selberg constants $\kappa_{n,p} c_W^2$ in Section 2 gives exact agreement in every case. Taking the order-$t^p$ coefficient of the harmonicity identity $\mathbb{E}_t[F_\theta^W(x + \xi)] = F_\theta^W(x)$ as $t \downarrow 0$ shows $\Delta_W$ is discrete harmonic for the centered walk, so $V = h = c_W \Delta_W$.

Irreducibility note: the synchronous $\{-1, +1\}^n$ walk stays on one parity class at each step (just as the planar simple random walk is bipartite), so it is irreducible on the parity-constrained sublattice containing $x$ rather than on all of $W \cap \mathbb{Z}^n$.

## 4. Independent verification (including 80-digit mpmath)

Independently audited in `swarm6/gate/hoang-raschel/GATE.md` (verdict `PARTIAL`, 29 Dec 2026):

- All 11 entries in the $\kappa_{d,p}$ table match $2^{1-p}\pi^{d/2}/\Gamma(p+d/2)$ to machine precision (max error $1.78 \times 10^{-15}$).
- All four infinite-family identities verified analytically and numerically: $(0, \infty)^d$ for $d = 1, \dots, 5$, and $A_{n-1}, B_n, D_n$ for $n = 2, 3, 4$ (max relative error $\le 1.92 \times 10^{-16}$).
- Non-skip-free 1D walk with jumps $\{-2, -1, 1, 2\}$ ($p_{\pm 2} = 1/6 \pm t/6$, $p_{\pm 1} = 1/3 \pm t/6$, $\sigma^2 = 2$, drift $t$): exact harmonicity error $< 10^{-12}$, ratio $\mathbb{P}_x(\tau = \infty)/(2t V(x)/\sigma^2)$ at $x = 1, \dots, 6$ converged to $[0.999939, \dots, 0.999690]$ at $t = 10^{-4}$.
- Weyl chambers $n = 2, 3, 4$ discrete harmonicity, boundary vanishing, and convergence of $F_\theta^W(x)/(\kappa_{n,p} t^p V(x) h(m))$ to $1$:
  - $A_1$ ($n=2$): harmonicity err $1.11 \times 10^{-16}$, boundary err $0$, ratio $0.95365$ ($t=0.1$), $0.99015$ ($t=0.02$).
  - $A_2$ ($n=3$): harmonicity err $7.29 \times 10^{-17}$, boundary err $0$, ratio $0.83018$ ($t=0.1$), $0.96135$ ($t=0.02$).
  - $A_3$ ($n=4$): harmonicity err $3.66 \times 10^{-19}$, boundary err $0$, ratio $0.62096$ ($t=0.1$), $0.90148$ ($t=0.02$).
  - $B_2$ ($n=2$): harmonicity err $1.95 \times 10^{-18}$, boundary err $4.31 \times 10^{-18}$, ratio $0.73356$ ($t=0.1$), $0.93840$ ($t=0.02$).
  - $B_3$ ($n=3$): harmonicity err $3.78 \times 10^{-19}$, boundary err $0$, ratio $0.42417$ ($t=0.1$), $0.83676$ ($t=0.02$); 80-digit `mpmath` at $t=0.001$: $0.99104484$.
  - $B_4$ ($n=4$): harmonicity err $2.54 \times 10^{-23}$, boundary err $5.46 \times 10^{-28}$, ratio $0.28808$ ($t=0.1$), $0.77283$ ($t=0.02$); 80-digit `mpmath` at $t=0.001$: $0.98708990$.
  - $D_2$ ($n=2$): harmonicity err $1.39 \times 10^{-17}$, boundary err $2.43 \times 10^{-18}$, ratio $0.87379$ ($t=0.1$), $0.97259$ ($t=0.02$).
  - $D_3$ ($n=3$): harmonicity err $4.38 \times 10^{-17}$, boundary err $0$ (both $x_1 = x_2$ and $x_1 = -x_2$), ratio $0.56811$ ($t=0.1$), $0.88821$ ($t=0.02$).
  - $D_4$ ($n=4$): harmonicity err $2.75 \times 10^{-19}$, boundary err $0$, ratio $0.32967$ ($t=0.1$), $0.79213$ ($t=0.02$); 80-digit `mpmath` at $t=0.001$: $0.98827675$.

## 5. What remains open

The general conjecture remains open for:
- arbitrary normal convex cones $C \subset \mathbb{R}^d$ ($d \ge 2$),
- non-symmetric or correlated covariance matrices $\Sigma$,
- general non-product increment distributions (beyond small-step planar walks covered by Theorem 1 of arXiv:2612.30979v1 and the product/Weyl families covered by Theorems A and B).

No Lean 4 formalisation exists yet.
