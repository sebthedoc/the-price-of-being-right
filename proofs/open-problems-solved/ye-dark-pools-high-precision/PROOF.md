# Asymptotic Analysis of Ye (arXiv:1612.08486v1, Remark 1, p. 28)

**Scope note:** The published 2024 *Journal of Financial Markets* article (`10.1016/j.finmar.2023.100882`) is closed/paywalled and unread. Every reference and claim below pertains strictly to **arXiv:1612.08486v1** (27 Dec 2016; PDF header *"This version: October, 2016"*).

## 1. Summary of Results

Consider Ye's equilibrium system (eqs. (1)–(4), (19)–(20), (22)–(25), (27)–(28)) in terms of the dimensionless precision $\sigma := \sigma_v / \sigma_e > 0$ and liquidity-to-informed ratio $\rho := \mu_z / \mu > 0$, in the **deterministic-liquidity benchmark** $Z^+ = Z^- = \mu_z / 2$ with a delay-cost CDF $G \in C^2([0, \bar{d}])$ satisfying $1 < \bar{d} < \infty$ (so $c := 1 - G(1) \in (0, 1)$) and $G'(x) + x G''(x) \ge 0$ on $[0, 1]$.

Let $\varepsilon := \Phi(-\sigma) = \frac{1}{\sigma\sqrt{2\pi}} e^{-\sigma^2/2}(1 + O(\sigma^{-2}))$ as $\sigma \to +\infty$ ($\sigma_e \to 0^+$).

1. **Exact finite-$\sigma$ identities (all $\sigma > 0$, all equilibria $0 < s_0 < s_1$):**
   With $d_0 := 2B(s_0) - 1 = \tanh(\sigma^2 s_0/\sigma_v) \in (0, 1)$ and $a := A/\sigma_v \in (0, 1)$, deterministic liquidity gives $\bar{R} = 1$, and (19)–(20) yield:
   $$d_0 = \frac{1 - \underline{R}}{1 + \underline{R}}, \qquad \bar{R} - \underline{R} = 1 - \underline{R} = \frac{2d_0}{1 + d_0}, \qquad \frac{2d_0}{1 + d_0} = \frac{a}{B(s_1)}.$$

2. **Asymptotic limit as $\sigma \to +\infty$ ($\sigma_e \to 0^+$):**
   Under the rescaling $t_0 := s_0/\sigma_e = \operatorname{atanh}(d_0)/\sigma$ and $u_1 := (s_1 - \sigma_v)/\sigma_e$, we have $1 - d_1, 1 - b_1, \underline{\gamma}_e = O(e^{-2\sigma^2}) = o(\varepsilon)$. Any limit point $(d_0^*, u_1^*) \in (0, 1) \times \mathbb{R}$ solves:
   $$d_0^* = \frac{\Phi(u_1^*)}{\Phi(u_1^*) + \rho\bigl(G(1) - G(d_0^*)\bigr)}, \qquad \frac{2d_0^*}{1 + d_0^*} = \frac{1 - \Phi(u_1^*)}{1 - \Phi(u_1^*) + \rho c}. \tag{L}$$
   The leading-order perturbations satisfy $\Phi(t_0 - \sigma) = \kappa(d_0^*)\varepsilon + o(\varepsilon)$ and $\underline{\gamma}_d = \kappa(d_0^*)^{-1}\varepsilon + o(\varepsilon)$, where $\kappa(d) := \sqrt{(1+d)/(1-d)}$.

3. **First-order comparative statics coefficients:**
   Define at $(d_0^*, u_1^*)$:
   $$D := \rho\!\left[\frac{G(1) - G(d_0^*)}{1 - d_0^*} - d_0^* G'(d_0^*)\right], \qquad M := \frac{2\bigl(1 - \Phi(u_1^*) + \rho c\bigr)^2}{(1 + d_0^*)^2 \rho c} > 0.$$
   Linearizing (19)–(20) around $(d_0^*, u_1^*)$ gives, whenever $D + (1 - d_0^*) M \ne 0$:
   $$\bar{R} - \underline{R} = (\bar{R} - \underline{R})^* + C_{\mathrm{adv}}\,\varepsilon + o(\varepsilon), \qquad \gamma_d - \underline{\gamma}_d = (\gamma_d - \underline{\gamma}_d)^* + C_{\mathrm{ngd}}\,\varepsilon + o(\varepsilon),$$
   with
   $$C_{\mathrm{adv}} = -\frac{4\sqrt{1 - (d_0^*)^2}}{(1 + d_0^*)^2\bigl(D + (1 - d_0^*) M\bigr)}, \qquad C_{\mathrm{ngd}} = \frac{2}{\sqrt{1 - (d_0^*)^2}} \cdot \frac{d_0^*(1 - d_0^*) M - D}{D + (1 - d_0^*) M}.$$
   Since $\varepsilon = \Phi(-\sigma)$ is strictly **decreasing** in precision ($\sigma$), a coefficient $C > 0$ means the quantity **decreases** with information precision for all sufficiently small $\sigma_e$, while $C < 0$ means it **increases** with information precision for all sufficiently small $\sigma_e$.

   In particular, whenever $D + (1 - d_0^*) M > 0$ (e.g., for every power law $G(d) = (d/\bar{d})^p$ with $\bar{d} > 1$, $p \ge 1$, since $(1 - d_0^p)/(1 - d_0) > p d_0^p$ on $(0, 1)$):
   - **$C_{\mathrm{adv}} < 0$ always**: dark-pool adverse selection $\bar{R} - \underline{R}$ is **strictly increasing with precision** for all sufficiently small $\sigma_e$ (it approaches its positive limit from below).
   - **$C_{\mathrm{ngd}}$ can have either sign**:
     - $C_{\mathrm{ngd}} > 0 \iff d_0^*(1 - d_0^*) M > D$ (decreases with precision as $\sigma_e \to 0^+$),
     - $C_{\mathrm{ngd}} < 0 \iff d_0^*(1 - d_0^*) M < D$ (increases with precision as $\sigma_e \to 0^+$).

## 2. Derivation of $C_{\mathrm{adv}}$ and $C_{\mathrm{ngd}}$

Write (19) as $F_1 := d_0(g + \underline{g} + 2h) - (g - \underline{g}) = 0$, where $g := \gamma_d$, $\underline{g} := \underline{\gamma}_d$, $h := \frac{\rho}{2}\alpha_d$.
At fixed $(d_0, u_1) = (d_0^*, u_1^*)$, the $\varepsilon$-order shifts are $\delta_{\mathrm{exp}} g = -\kappa\varepsilon$ and $\delta_{\mathrm{exp}} \underline{g} = +\kappa^{-1}\varepsilon$, giving
$$\delta_{\mathrm{exp}} F_1 = \bigl[(1 + d_0^*)\kappa^{-1} + (1 - d_0^*)\kappa\bigr]\varepsilon = 2\sqrt{1 - (d_0^*)^2}\,\varepsilon.$$
Using $g^* = \frac{2d_0^*}{1-d_0^*} h^*$ at the limit (from (L)), the partial derivatives of $F_1$ at $(d_0^*, u_1^*)$ are
$$\frac{\partial F_1}{\partial d_0} = \frac{g^*}{d_0^*} - \rho d_0^* G'(d_0^*) = D, \qquad \frac{\partial F_1}{\partial u_1} = -(1 - d_0^*)\varphi(u_1^*).$$
Since (20) reads $\frac{2d_0}{1+d_0} = \psi(u_1) + o(\varepsilon)$ with $\psi(u) := \frac{1-\Phi(u)}{1-\Phi(u)+\rho c}$ and $\psi'(u) = -\frac{\rho c\,\varphi(u)}{(1-\Phi(u)+\rho c)^2}$, we obtain
$$\varphi(u_1^*)\,\delta u_1 = -M\,\delta d_0 + o(\varepsilon).$$
Substituting into $\delta F_1 = 0$ yields
$$\bigl(D + (1 - d_0^*) M\bigr)\delta d_0 = -2\sqrt{1 - (d_0^*)^2}\,\varepsilon + o(\varepsilon).$$
Finally:
- $\delta(\bar{R} - \underline{R}) = \frac{2}{(1 + d_0^*)^2}\delta d_0 = C_{\mathrm{adv}}\varepsilon + o(\varepsilon)$.
- Since $\gamma_d - \underline{\gamma}_d = \Phi(u_1) - (\kappa + \kappa^{-1})\varepsilon + o(\varepsilon)$ and $\kappa + \kappa^{-1} = \frac{2}{\sqrt{1-(d_0^*)^2}}$:
  $$\delta(\gamma_d - \underline{\gamma}_d) = -M\,\delta d_0 - \frac{2}{\sqrt{1 - (d_0^*)^2}}\varepsilon + o(\varepsilon) = \frac{2}{\sqrt{1 - (d_0^*)^2}} \cdot \frac{d_0^*(1 - d_0^*) M - D}{D + (1 - d_0^*) M}\varepsilon + o(\varepsilon).$$

## 3. Exact Closed-Form Family: $G(d) = d/2$ on $[0, 2]$ ($\bar{d} = 2$, $c = 1/2$)

Let $r := \rho/2 > 0$. This $G$ satisfies $G \in C^2([0, 2])$, $1 \le \bar{d} = 2 < \infty$, and $G'(x) + x G''(x) = \frac{1}{2} \ge 0$ on $[0, 1]$.

From (L), the first equation simplifies to $g^* = r d_0^*$ (since $1 - d_0^* > 0$), and the second becomes
$$r(d_0^*)^2 - (1 + 3r) d_0^* + 1 = 0,$$
which has a **unique** root $d_0^*(r) = \frac{1 + 3r - \sqrt{(1+3r)^2 - 4r}}{2r} \in (0, 1)$ (also $g^* = r d_0^* \in (0, 1)$).
From (L), $\frac{1 - r d_0^* + r}{1 + d_0^*} = \frac{r}{1 - d_0^*}$, so $M = \frac{2r}{(1 - d_0^*)^2}$, $D = r(1 - d_0^*) > 0$, $D + (1 - d_0^*) M = \frac{r(2 + (1 - d_0^*)^2)}{1 - d_0^*} > 0$, and:
$$C_{\mathrm{adv}} = -\frac{4(1 - d_0^*)\sqrt{1 - (d_0^*)^2}}{r(1 + d_0^*)^2\bigl(2 + (1 - d_0^*)^2\bigr)} < 0 \qquad (\forall \rho > 0),$$
$$C_{\mathrm{ngd}} = \frac{2}{\sqrt{1 - (d_0^*)^2}} \cdot \frac{-(d_0^*)^2 + 4 d_0^* - 1}{2 + (1 - d_0^*)^2}.$$
The quadratic $-(d_0^*)^2 + 4 d_0^* - 1$ vanishes uniquely in $(0, 1)$ at $d_0^* = 2 - \sqrt{3}$, corresponding to $r = 1$ ($\rho = 2$):
- **$0 < \rho < 2$**: $d_0^* \in (2 - \sqrt{3}, 1)$, so $C_{\mathrm{adv}} < 0$ and **$C_{\mathrm{ngd}} > 0$** (e.g., $\rho = 1/5$: $d_0^* \approx 0.8211$, $C_{\mathrm{adv}} \approx -0.6062$, $C_{\mathrm{ngd}} \approx +2.7765$).
- **$\rho = 2$**: $d_0^* = 2 - \sqrt{3}$, so $C_{\mathrm{adv}} < 0$ and **$C_{\mathrm{ngd}} = 0$**.
- **$\rho > 2$**: $d_0^* \in (0, 2 - \sqrt{3})$, so $C_{\mathrm{adv}} < 0$ and **$C_{\mathrm{ngd}} < 0$** (e.g., $\rho = 10$: $d_0^* \approx 0.06377$, $C_{\mathrm{adv}} \approx -0.2296$, $C_{\mathrm{ngd}} \approx -0.5218$).

## 4. Numerical Checks (including Footnote 31's Gamma Example)

50-digit `mpmath.iv` interval checks confirm all signs of $C_{\mathrm{adv}}$ and $C_{\mathrm{ngd}}$ above, and 40-digit `mpmath` finite-$\sigma$ equilibrium solves match the theoretical coefficients at $\sigma = 8$:

| Case | $d_0^*$ | $C_{\mathrm{adv}}$ (theory / $\sigma=8$) | $C_{\mathrm{ngd}}$ (theory / $\sigma=8$) |
|---|---:|---:|---:|
| $G(d)=(d/3)^3$ on $[0,3]$, $\rho=2$, det $Z$ | $0.20303$ | $-0.5497$ / $-0.5495$ | $+0.3696$ / $+0.3682$ |
| $G(d)=d/2$ on $[0,2]$, $\rho=1/5$, det $Z$ | $0.82109$ | $-0.6062$ / $-0.6000$ | $+2.7765$ / $+2.6982$ |
| $G(d)=d/2$ on $[0,2]$, $\rho=2$, det $Z$ | $0.26795$ | $-0.6920$ / $-0.6916$ | $0.0000$ / $-0.0023$ |
| $G(d)=d/2$ on $[0,2]$, $\rho=10$, det $Z$ | $0.06377$ | $-0.2296$ / $-0.2296$ | $-0.5218$ / $-0.5219$ |

For **Footnote 31's stochastic example** ($\mu = 30$, $\mu_z = 60$, $Z^\pm \sim \mathrm{Gamma}(30, 1)$, $G(d) = (d/3)^3$ on $[0, 3]$, 40-point Gauss-Legendre quadrature on quantiles):
- $\gamma_d - \underline{\gamma}_d$ peaks near $\sigma = 3$ ($\approx 0.019583$) and **decreases** toward its limit $\approx 0.0193520$ as $\sigma \to \infty$ ($\sigma=4$: $0.0193634$; $\sigma=5$: $0.0193521$; $\sigma \ge 8$: $0.0193520$).
- $\bar{R} - \underline{R}$ peaks near $\sigma = 2$ ($\approx 0.41840$), drops to $\approx 0.3359175$ at $\sigma = 4$, and then **increases** slightly toward its limit $\approx 0.3359293$ as $\sigma \to \infty$ ($\sigma=5$: $0.3359292$; $\sigma \ge 8$: $0.3359293$).

## 5. Complete Proof of Existence, Uniqueness, $o(\varepsilon)$ Remainder, and Strict Monotonicity on $(0, s)$

For full rigor, we write out every step for the limiting case of a constant demand, which the paper's assumption of continuously distributed demand does not include (see REPAIR.md for an instance within the assumptions):
$\sigma_v = 1$, $\mu = 1$, $\mu_z = 10$ ($\rho = 10$, $r = \rho/2 = 5$), deterministic $Z^+ = Z^- = 5$, and $G(d) = \min(\max(d, 0)/2, 1)$ on $[0, 2]$ (so $\bar{d} = 2$, $G \in C^2([0, 2])$, $G'(x) + x G''(x) = 1/2 \ge 0$ on $[0, 1]$). Write $\sigma := 1/\sigma_e \to +\infty$, $\varphi(x) := (2\pi)^{-1/2} e^{-x^2/2}$, $\Phi(x) := \int_{-\infty}^x \varphi(t)\,dt$, and $\varepsilon := \Phi(-\sigma)$.

**Mills' ratio (M).** For every $x > 0$,
$$\frac{x}{x^2 + 1}\,\varphi(x) < \Phi(-x) < \frac{1}{x}\,\varphi(x),$$
since $\frac{d}{dx}\bigl(\Phi(-x) - \frac{1}{x}\varphi(x)\bigr) = \frac{1}{x^2}\varphi(x) > 0$, $\frac{d}{dx}\bigl(\Phi(-x) - \frac{x}{x^2+1}\varphi(x)\bigr) = -\frac{2}{(x^2+1)^2}\varphi(x) < 0$, and both vanish as $x \to +\infty$.

**Step 5.1 (Global localization of every equilibrium pair).**
Let $(s_0, s_1)$ be *any* equilibrium pair ($0 < s_0 < s_1$) for $\sigma > 0$, with $d_0 := \tanh(\sigma^2 s_0) \in (0, 1)$, $d_1 := \tanh(\sigma^2 s_1) \in (d_0, 1)$, $b_1 := (1 + d_1)/2 \in (\frac{1}{2}, 1)$, $u_1 := (s_1 - 1)\sigma$.
- Since $d_1 \le 1$, $\alpha_e = 1 - d_1/2 \ge \frac{1}{2}$ and $\gamma_e - \underline{\gamma}_e \le 1$, so $a \le \frac{1}{1 + \rho/2} = \frac{1}{6}$ always. By (20), $1 - \underline{R} = a/b_1 < \frac{1}{3}$, so by (19), $d_0 = \frac{1-\underline{R}}{1+\underline{R}} < \frac{1}{5}$ always (hence $s_0 < \operatorname{atanh}(1/5)/\sigma^2$).
- Suppose $s_1 \le \frac{1}{2}$. Then $\gamma_e \ge 1 - \Phi(-\sigma/2)$, $\underline{\gamma}_e \le \Phi(-\sigma)$, and $\alpha_e \le 1$, so $a \ge \frac{1}{12}$ and $1 - \underline{R} = a/b_1 \ge \frac{1}{12}$ for large $\sigma$. Meanwhile $\gamma_d \le \Phi(-\sigma/2)$ and $\underline{\gamma}_d \le \Phi(-\sigma)$.
  - If $d_1 \ge \frac{1}{2}$, then $\alpha_d = (d_1 - d_0)/2 \ge \frac{3}{20}$, so $1 - \underline{R} \le \frac{\Phi(-\sigma/2)}{r \cdot 3/20} \to 0$, contradiction.
  - If $d_1 < \frac{1}{2}$, then by the Mean Value Theorem on $\Phi(t - \sigma)$ and $\tanh(\sigma^2 s)$, for some $\xi, \eta \in (s_0, s_1) \subset (0, \frac{1}{2})$, $\operatorname{sech}^2(\sigma^2 \eta) = 1 - \tanh^2(\sigma^2\eta) \ge 1 - d_1^2 > \frac{3}{4}$ and $\varphi(\sigma(\xi - 1)) \le \varphi(\sigma/2)$, so
    $$\frac{\gamma_d}{\alpha_d} = \frac{\sigma\varphi(\sigma(\xi - 1))}{\frac{1}{2}\sigma^2\operatorname{sech}^2(\sigma^2\eta)} \le \frac{8\,\varphi(\sigma/2)}{3\sigma} \to 0,$$
    again giving $1 - \underline{R} \le \gamma_d/(r\alpha_d) \to 0$, contradiction.
- Therefore **every** equilibrium satisfies $s_1 > \frac{1}{2}$ for all sufficiently large $\sigma$. Hence $0 < 1 - b_1 \le e^{-\sigma^2}$, $0 < 1 - d_1 \le 2e^{-\sigma^2}$, and $0 < \underline{\gamma}_e = \Phi(-t_1 - \sigma) \le e^{-\sigma^2}$.
- Consequently $a \le \frac{1}{6} + o(1)$, $1 - \underline{R} = a/b_1 \le \frac{1}{6} + o(1)$, and **$d_0 = \frac{1-\underline{R}}{1+\underline{R}} \le \frac{1}{11} + o(1) < \frac{1}{10}$**.
- If $d_0 < \frac{1}{30}$, then from (19), $\gamma_d \le \frac{d_0(2r\alpha_d + \underline{\gamma}_d) + \underline{\gamma}_d}{1-d_0} \le \frac{\frac{1}{30}(5) + o(1)}{29/30} = \frac{5}{29} + o(1) < \frac{1}{5}$, so $\gamma_e > \frac{3}{4}$, $a \ge \frac{3/4}{3/4 + 5} - o(1) > \frac{1}{8}$, and $d_0 = \frac{a}{2b_1 - a} \ge \frac{1}{15}$, contradiction.
- Hence **$d_0 \in [\frac{1}{30}, \frac{1}{10}]$** for every equilibrium when $\sigma$ is large. Since $\alpha_d = \frac{1-d_0}{2} + O(e^{-\sigma^2}) \in [\frac{9}{20} - o(1), \frac{1}{2}]$, (19) gives $\gamma_d \in [2rd_0\alpha_d, \frac{d_0(2r\alpha_d+\underline{\gamma}_d)+\underline{\gamma}_d}{1-d_0}] \subset [\frac{1}{10}, \frac{2}{3}]$, hence $\Phi(u_1) = \gamma_d + O(\varepsilon) \in [\frac{1}{12}, \frac{3}{4}]$ and **$u_1 \in [-2, 1]$**.

**Step 5.2 (Uniform tail bounds on $K := [\frac{1}{30}, \frac{1}{10}] \times [-2, 1]$).**
Define $a(d_0) := \operatorname{atanh}(d_0)$, $\kappa(d_0) := e^{a(d_0)} = \sqrt{(1+d_0)/(1-d_0)}$, and
$$\tau_-(d_0, \sigma) := \Phi\!\Bigl(\frac{a(d_0)}{\sigma} - \sigma\Bigr), \qquad \tau_+(d_0, \sigma) := \Phi\!\Bigl(-\frac{a(d_0)}{\sigma} - \sigma\Bigr).$$
On $K$, $0 < a(d_0) \le A := \operatorname{atanh}(\frac{1}{10})$. For $\sigma > \sqrt{2A} + 4$:
1. Since $\varphi(\sigma \mp a/\sigma) = \varphi(\sigma) e^{\pm a - a^2/(2\sigma^2)}$, Mills' ratio (M) gives uniformly on $K$:
   $$\tau_-(d_0, \sigma) = \kappa(d_0)\,\varepsilon\,\bigl(1 + O(\sigma^{-2})\bigr), \qquad \tau_+(d_0, \sigma) = \kappa(d_0)^{-1}\,\varepsilon\,\bigl(1 + O(\sigma^{-2})\bigr).$$
2. Differentiating directly:
   $$\frac{\partial \tau_-}{\partial \sigma} = -\Bigl(1 + \frac{a}{\sigma^2}\Bigr)\varphi\!\Bigl(\sigma - \frac{a}{\sigma}\Bigr) = -\kappa(d_0)\,\varphi(\sigma)\bigl(1 + O(\sigma^{-2})\bigr),$$
   $$\frac{\partial \tau_+}{\partial \sigma} = -\Bigl(1 - \frac{a}{\sigma^2}\Bigr)\varphi\!\Bigl(\sigma + \frac{a}{\sigma}\Bigr) = -\kappa(d_0)^{-1}\,\varphi(\sigma)\bigl(1 + O(\sigma^{-2})\bigr),$$
   $$\frac{\partial \tau_\pm}{\partial d_0} = \mp\frac{1}{\sigma(1 - d_0^2)}\varphi\!\Bigl(\sigma \pm \frac{a}{\sigma}\Bigr) = O(\varepsilon).$$
3. On $K$, $t_1 = \sigma + u_1 \ge \sigma - 2 \ge \frac{1}{2}\sigma$, so $1 - b_1$, $1 - d_1$, $\underline{\gamma}_e$, and $\Phi(-t_1 - \sigma)$, together with their first derivatives in $(d_0, u_1, \sigma)$, are all $O(\sigma e^{-\sigma^2}) = o(\varphi(\sigma))$ and $o(\varepsilon)$ uniformly on $K$.

**Step 5.3 (Existence, uniqueness, and $C^1$ regularity via the Implicit Function Theorem).**
Define $F(d_0, u_1, \sigma) := (F_1, F_2)$ on $K$ by
$$F_1 := d_0(\gamma_d + \underline{\gamma}_d + 2r\alpha_d) - (\gamma_d - \underline{\gamma}_d), \qquad F_2 := b_1\,\frac{2d_0}{1 + d_0} - a.$$
By Step 5.2, as $\sigma \to \infty$, $F(\cdot, \cdot, \sigma) \to F^*$ in $C^1(K)$, where
$$F_1^*(d_0, u_1) = d_0\bigl(\Phi(u_1) + r(1 - d_0)\bigr) - \Phi(u_1), \qquad F_2^*(d_0, u_1) = \frac{2d_0}{1 + d_0} - \frac{1 - \Phi(u_1)}{1 - \Phi(u_1) + r}.$$
In $K$, $F^* = 0$ has the unique solution $(d_0^*, u_1^*)$ with $d_0^* = (16 - \sqrt{236})/10 \approx 0.06377$ and $\Phi(u_1^*) = 5d_0^*$. At $(d_0^*, u_1^*)$, the Jacobian is invertible:
$$\det DF^*(d_0^*, u_1^*) = \frac{\partial F_1^*}{\partial d_0}\frac{\partial F_2^*}{\partial u_1} - \frac{\partial F_1^*}{\partial u_1}\frac{\partial F_2^*}{\partial d_0} = \varphi(u_1^*)\,\frac{r(2 + (1-d_0^*)^2)}{1 - d_0^*} \cdot \frac{r}{(1 - \Phi(u_1^*) + r)^2} > 0.$$
By compactness of $K$ and uniform convergence $F(\cdot, \cdot, \sigma) \to F^*$, every zero of $F(\cdot, \cdot, \sigma)$ in $K$ lies in an arbitrarily small ball $B_\delta(d_0^*, u_1^*)$ for large $\sigma$. By the Implicit Function Theorem (uniformly in $\sigma$, since $DF \to DF^*$ uniformly on $B_\delta$), there exists $\sigma_0 > 0$ such that for every $\sigma > \sigma_0$, $F(\cdot, \cdot, \sigma) = 0$ has a **unique** solution $(d_0(\sigma), u_1(\sigma))$ in $K$ (and hence by Step 5.1, a **unique** equilibrium pair $(s_0(\sigma_e), s_1(\sigma_e))$ for all $\sigma_e \in (0, 1/\sigma_0)$), which is $C^1$ in $\sigma$ and converges to $(d_0^*, u_1^*)$ as $\sigma \to \infty$.

**Step 5.4 (Explicit derivative sign, strict monotonicity on $(0, s)$, and $o(\varepsilon)$ remainder).**
Differentiating $F(d_0(\sigma), u_1(\sigma), \sigma) = 0$ gives $DF\,(d_0', u_1')^T = -\partial_\sigma F$. By Step 5.2,
$$\partial_\sigma F_1 = \bigl[(1 + d_0)\kappa^{-1} + (1 - d_0)\kappa\bigr]\bigl(-\varphi(\sigma)(1 + O(\sigma^{-2}))\bigr) + O(\sigma e^{-\sigma^2}) = -2\sqrt{1 - d_0^2}\,\varphi(\sigma)\,(1 + o(1)),$$
$$\partial_\sigma F_2 = O(\sigma e^{-\sigma^2}) = o(\varphi(\sigma)).$$
Solving the $2\times 2$ system (using $DF \to DF^*$) gives:
$$d_0'(\sigma) = \frac{2\sqrt{1 - (d_0^*)^2}}{D + (1 - d_0^*) M}\,\varphi(\sigma)\,(1 + o(1)), \qquad \varphi(u_1(\sigma))\,u_1'(\sigma) = -M\,d_0'(\sigma) + o(\varphi(\sigma)),$$
where $D = r(1 - d_0^*) > 0$ and $M = 2r/(1 - d_0^*)^2 > 0$. Therefore:
$$\frac{d}{d\sigma}(\bar{R} - \underline{R}) = \frac{2}{(1 + d_0(\sigma))^2}\,d_0'(\sigma) = -C_{\mathrm{adv}}\,\varphi(\sigma)\,(1 + o(1)),$$
$$\frac{d}{d\sigma}(\gamma_d - \underline{\gamma}_d) = \varphi(u_1(\sigma))\,u_1'(\sigma) - \Bigl(\frac{\partial\tau_-}{\partial\sigma} + \frac{\partial\tau_+}{\partial\sigma}\Bigr) - \Bigl(\frac{\partial\tau_-}{\partial d_0} + \frac{\partial\tau_+}{\partial d_0}\Bigr) d_0'(\sigma) = -C_{\mathrm{ngd}}\,\varphi(\sigma)\,(1 + o(1)).$$
For $r = 5$ ($\rho = 10$), $C_{\mathrm{adv}} \approx -0.2296 < 0$ and $C_{\mathrm{ngd}} \approx -0.5218 < 0$, so both $\sigma$-derivatives are strictly positive for all $\sigma > \sigma_1$ (for some $\sigma_1 \ge \sigma_0$). Setting $s := 1/\sigma_1 > 0$, both $\bar{R} - \underline{R}$ and $\gamma_d - \underline{\gamma}_d$ are **strictly decreasing functions of $\sigma_e$** on $(0, s)$ for the unique (hence every) equilibrium pair there. Finally, integrating from $\sigma$ to $+\infty$ and using $\int_\sigma^\infty \varphi(t)\,dt = \Phi(-\sigma) = \varepsilon$ yields the exact $o(\varepsilon)$ expansions:
$$(\bar{R} - \underline{R})^* - (\bar{R} - \underline{R})(\sigma) = \int_\sigma^\infty \bigl(-C_{\mathrm{adv}} + o(1)\bigr)\varphi(t)\,dt = -C_{\mathrm{adv}}\,\varepsilon + o(\varepsilon),$$
and identically $\gamma_d - \underline{\gamma}_d = (\gamma_d - \underline{\gamma}_d)^* + C_{\mathrm{ngd}}\,\varepsilon + o(\varepsilon)$.

## 6. What Remains Open (Full Stochastic Case and $\bar{d} = 1$)

- This proof settles the full small-$\sigma_e$ existence, uniqueness, $o(\varepsilon)$ remainder, and strict monotonicity for the concrete deterministic-$Z$ instance $G(d) = d/2$ on $[0, 2]$, $\rho = 10$ (and analogously for any deterministic-$Z$, $G(1) < 1$ case with $D + (1 - d_0^*) M \ne 0$).
- The full **continuous-$Z^\pm$** case (including rigorous error bounds on the expectations $\bar{R}, \underline{R}$) and the **boundary case $\bar{d} = 1$ ($G(1) = 1$)** remain open here.
- Lean formalization status: see WALL.md.
