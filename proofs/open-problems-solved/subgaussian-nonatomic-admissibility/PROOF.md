> Priority note (30 December 2026). For independent and identically distributed observations without atoms, admissibility was proved before us, according to the Lean library [LMLExplore](https://github.com/LeanMachineLearning/LMLExplore/blob/main/LMLExplore/EValues/SubGaussian/AdmissibleEProcess.lean) (15 November 2026; we have not compiled it). Our statement is for the conditional reading. We have not checked whether either result implies the other.

# Complete Proof: Admissibility of the 1-subGaussian Exponential Supermartingale over Nonatomic Laws

## Problem Statement

Aaditya Ramdas, Johannes Ruf, Martin Larsson, and Wouter Koolen, *"Admissible anytime-valid sequential inference must rely on nonnegative martingales"*, arXiv:2009.03167v3 (5 November 2022), end of Section 9:

> "Despite the substantial progress made above, it remains unclear to us whether (23) is admissible for the class of all nonatomic 1-subGaussian distributions, that is continuous distributions which may or may not have densities with respect to the Lebesgue measure. (...) We do conjecture that admissibility continues to hold, but a formal proof evades us at the present moment."

Here $f(x) := e^{x - 1/2}$ and $e_t := \prod_{i=1}^t f(X_i) = \exp\!\left(\sum_{i=1}^t X_i - t/2\right)$ for $t \in \mathbb{N}_0$.

Let $\mathcal{Q}_{\mathrm{na}}$ be the class of probability laws $Q$ on $(X_1, X_2, \dots)$ such that for every $t \ge 1$, the regular conditional distribution of $X_t$ given $\mathcal{F}_{t-1}$ is:
1. **nonatomic** (assigns probability $0$ to every singleton $\{x\}$),
2. **centered** ($\mathbb{E}_Q[X_t \mid \mathcal{F}_{t-1}] = 0$), and
3. **1-subGaussian** ($\mathbb{E}_Q[e^{\lambda X_t} \mid \mathcal{F}_{t-1}] \le e^{\lambda^2 / 2}$ for all $\lambda \in \mathbb{R}$).

## Answer

The conjecture is true in this conditional reading of "nonatomic". The exponential supermartingale $(e_t)$ is admissible for $\mathcal{Q}_{\mathrm{na}}$ (both without randomization and with an independent randomization device $U$).

---

## Proof

### Why the Lemma 38 perturbation of the paper does not apply directly

In the proof of Theorem 35 (all 1-subGaussian laws), Ramdas–Ruf–Larsson–Koolen perturb a standard Gaussian $\mathcal{N}(0, 1)$ by collapsing an $\varepsilon$-length interval $(a, b)$ around $\bar{x}$ to an **atom** at $\bar{x}$. That atom violates the nonatomic requirement of $\mathcal{Q}_{\mathrm{na}}$.

### Our perturbation: a slightly shrunk Gaussian replaced by a nonatomic measure

Instead of replacing $\mathcal{N}(0, 1)$ on $(a, b)$ by an atom at $\bar{x}$, we start from a slightly shrunk Gaussian $Q_\sigma = \mathcal{N}(0, \sigma^2)$ with $\sigma^2 = 1 - e^{M^2} \varepsilon^3$, and replace its mass on a mean-matched interval $(a, b) \subset [-M, M]$ of length $\varepsilon$ around a two-sided support point $\bar{x}$ by a **nonatomic** probability measure $\nu$ supported on $S_\delta \cap (a, b)$ with mean $\bar{x}$.

The slight variance shrinkage $1 - \sigma^2 = e^{M^2} \varepsilon^3$ simultaneously dominates the MGF discrepancy $p \cdot (\mathbb{E}_\nu[e^{\lambda X}] - \mathbb{E}_{Q_\sigma}[e^{\lambda X} \mid X \in (a, b)])$ for **all** $\lambda \in \mathbb{R}$, while incurring only $O(\varepsilon^3)$ loss in $\mathbb{E}[f(X)]$ against the $\Omega(\delta \varepsilon)$ gain on $S_\delta$.

---

### Lemma 1 (Two-sided support of a nonatomic measure)

Let $\mu$ be a Borel measure on $\mathbb{R}$ with no atoms ($\mu(\{x\}) = 0$ for all $x \in \mathbb{R}$). Define
$$G(\mu) := \{x \in \mathbb{R} : \forall r > 0,\; \mu((x - r, x)) > 0 \text{ and } \mu((x, x + r)) > 0\}.$$
Then $\mu(\mathbb{R} \setminus G(\mu)) = 0$.

*Proof.* Write $\mathbb{R} \setminus G(\mu) = L \cup R$, where $L = \{x : \exists r > 0,\; \mu((x-r, x)) = 0\}$ and $R = \{x : \exists r > 0,\; \mu((x, x+r)) = 0\}$. For each $x \in L$, choose $q \in \mathbb{Q}$ with $x - r < q < x$, so $x \in L_q := \{y > q : \mu((q, y)) = 0\}$.
- If $L_q = \emptyset$, $\mu(L_q) = 0$.
- If $L_q$ is nonempty and bounded above, let $s = \sup L_q$. Choose a sequence $u_n \in L_q$ with $u_n \to s$. Then $(q, s) \subseteq \bigcup_n (q, u_n)$, so $\mu((q, s)) = 0$ by countable subadditivity. Since $L_q \subseteq (q, s) \cup \{s\}$ and $\mu(\{s\}) = 0$, we get $\mu(L_q) = 0$.
- If $L_q$ is unbounded above, $L_q \subseteq \bigcup_{n \in \mathbb{N}} (q, q + n)$, and for each $n$ there exists $y \in L_q$ with $y > q + n$, so $\mu((q, q + n)) \le \mu((q, y)) = 0$, giving $\mu(L_q) = 0$.

Thus $\mu(L) \le \sum_{q \in \mathbb{Q}} \mu(L_q) = 0$. By symmetry, $\mu(R) = 0$, so $\mu(\mathbb{R} \setminus G(\mu)) = 0$. $\square$

---

### Lemma 2 (Nonatomic probability measure on $(a, b)$ with prescribed mean)

Let $\mu$ be a finite nonatomic Borel measure on $\mathbb{R}$, let $a < \bar{x} < b$, and suppose $\mu((a, \bar{x})) > 0$ and $\mu((\bar{x}, b)) > 0$. Then there exists a nonatomic probability measure $\nu$ such that $\nu((a, b)^c) = 0$, $\nu \ll \mu$, and $\int x \, d\nu(x) = \bar{x}$.

*Proof.* Set $\nu_L := \mu((a, \bar{x}))^{-1} \mu(\cdot \cap (a, \bar{x}))$ and $\nu_R := \mu((\bar{x}, b))^{-1} \mu(\cdot \cap (\bar{x}, b))$. Both are nonatomic probability measures supported on $(a, b)$ and absolutely continuous with respect to $\mu$. Because $x < \bar{x}$ on $(a, \bar{x})$ and $x > \bar{x}$ on $(\bar{x}, b)$, their means satisfy $m_L < \bar{x} < m_R$. Setting $\theta := (m_R - \bar{x}) / (m_R - m_L) \in (0, 1)$, the convex combination $\nu := \theta \nu_L + (1 - \theta) \nu_R$ satisfies all claimed properties. $\square$

---

### Lemma 3 (Truncated Gaussian mean matching)

For any $\sigma > 0$, $\bar{x} \in \mathbb{R}$, and $\varepsilon > 0$, there exists $a \in (\bar{x} - \varepsilon, \bar{x})$ such that for $Q_\sigma = \mathcal{N}(0, \sigma^2)$,
$$\int_{(a, a+\varepsilon)} x \, dQ_\sigma(x) = \bar{x} \, Q_\sigma((a, a+\varepsilon)).$$

*Proof.* The function $g(a) := \int_{(a, a+\varepsilon)} (x - \bar{x}) \, dQ_\sigma(x) = \int_a^{a+\varepsilon} (x - \bar{x}) \phi_\sigma(x) \, dx$ is continuous on $\mathbb{R}$. Since $\phi_\sigma > 0$ everywhere, $g(\bar{x} - \varepsilon) < 0 < g(\bar{x})$. By the intermediate value theorem, there exists $a \in (\bar{x} - \varepsilon, \bar{x})$ with $g(a) = 0$. $\square$

---

### Lemma 4 (Elementary exponential Taylor bound)

For all $u \in \mathbb{R}$,
$$e^u - 1 - u \le \frac{u^2}{2} e^{\max(0, u)}.$$
Consequently, for all $\lambda \in \mathbb{R}$, $M \ge 0$, $\varepsilon \ge 0$, and $x, \bar{x} \in [-M, M]$ with $|x - \bar{x}| \le \varepsilon$,
$$e^{\lambda x} - e^{\lambda \bar{x}} - \lambda e^{\lambda \bar{x}}(x - \bar{x}) \le \frac{\lambda^2}{2} e^{|\lambda| M} \varepsilon^2.$$

*Proof.* For $u \ge 0$, let $h(u) = \frac{u^2}{2} e^u - (e^u - 1 - u)$. Then $h(0) = h'(0) = 0$ and $h''(u) = e^u(\frac{u^2}{2} + 2u) \ge 0$ on $[0, \infty)$, so $h(u) \ge 0$. For $u < 0$, write $t = -u > 0$; the function $k(t) = \frac{t^2}{2} - (e^{-t} - 1 + t)$ has $k(0) = 0$ and $k'(t) = t + e^{-t} - 1 \ge 0$, so $e^u - 1 - u \le \frac{u^2}{2} = \frac{u^2}{2} e^{\max(0, u)}$. Substituting $u = \lambda(x - \bar{x})$, multiplying by $e^{\lambda \bar{x}}$, and noting $\lambda \bar{x} + \max(0, \lambda(x - \bar{x})) = \max(\lambda \bar{x}, \lambda x) \le |\lambda| M$ yields the second inequality. $\square$

---

### Lemma 5 (Perturbed Gaussian is nonatomic, centered, and 1-subGaussian)

Let $R \ge 0$, $M = R + 1$, $\bar{x} \in [-R, R]$, $\varepsilon \in (0, 1]$ with $e^{M^2} \varepsilon^3 \le \frac{1}{2}$, and $\sigma^2 := 1 - e^{M^2} \varepsilon^3 \in [\frac{1}{2}, 1)$. Let $A := (a, a+\varepsilon)$ with $a \in (\bar{x} - \varepsilon, \bar{x})$ satisfy $\int_A x \, dQ_\sigma = \bar{x} \, Q_\sigma(A)$, and let $\nu$ be any nonatomic probability measure supported on $A$ with mean $\bar{x}$. Define
$$Q^*(B) := Q_\sigma(B \cap A^c) + Q_\sigma(A) \, \nu(B).$$
Then $Q^*$ is a nonatomic, centered, 1-subGaussian probability measure, and $p := Q_\sigma(A)$ satisfies
$$\frac{e^{-M^2}}{\sqrt{2\pi}} \varepsilon \le p \le \varepsilon.$$

*Proof.*
- **Bounds on $p$:** Since $\sigma \in [1/\sqrt{2}, 1)$, for all $x \in \mathbb{R}$, $\phi_\sigma(x) \le (\sigma \sqrt{2\pi})^{-1} \le 1$, giving $p \le \varepsilon$. For $x \in A \subset [-M, M]$, $x^2 / (2\sigma^2) \le x^2 \le M^2$ and $\sigma \le 1$, giving $\phi_\sigma(x) \ge e^{-M^2} / \sqrt{2\pi}$ and hence $p \ge \frac{e^{-M^2}}{\sqrt{2\pi}} \varepsilon$.
- **Probability, nonatomic, mean zero:** $Q^*(\mathbb{R}) = Q_\sigma(A^c) + Q_\sigma(A) = 1$; $Q^*(\{x\}) = Q_\sigma(\{x\} \cap A^c) + p \nu(\{x\}) = 0$; and $\int x \, dQ^* = \int_{A^c} x \, dQ_\sigma + p \bar{x} = \int_{A^c} x \, dQ_\sigma + \int_A x \, dQ_\sigma = \int x \, dQ_\sigma = 0$.
- **1-subGaussian MGF bound:** Fix $\lambda \in \mathbb{R}$. By Jensen's inequality on $Q_\sigma(\cdot \mid A)$, $\int_A e^{\lambda x} \, dQ_\sigma \ge p e^{\lambda \bar{x}}$. By Lemma 4 integrated against $\nu$ (using $\int (x - \bar{x}) \, d\nu = 0$), $\int e^{\lambda x} \, d\nu \le e^{\lambda \bar{x}} + \frac{\lambda^2}{2} e^{|\lambda| M} \varepsilon^2$. Therefore:
  $$\int e^{\lambda x} \, dQ^* - e^{\lambda^2 \sigma^2 / 2} = p \int e^{\lambda x} \, d\nu - \int_A e^{\lambda x} \, dQ_\sigma \le p \cdot \frac{\lambda^2}{2} e^{|\lambda| M} \varepsilon^2.$$
  Using $p \le \varepsilon$, the AM-GM inequality $|\lambda| M \le \frac{\lambda^2}{4} + M^2 \le \frac{\lambda^2 \sigma^2}{2} + M^2$ (since $\sigma^2 \ge \frac{1}{2}$), and $1 + u \le e^u$:
  $$p \cdot \frac{\lambda^2}{2} e^{|\lambda| M} \varepsilon^2 \le \frac{\lambda^2}{2} (e^{M^2} \varepsilon^3) e^{\lambda^2 \sigma^2 / 2} = \frac{\lambda^2(1 - \sigma^2)}{2} e^{\lambda^2 \sigma^2 / 2} \le (e^{\lambda^2(1-\sigma^2)/2} - 1) e^{\lambda^2 \sigma^2 / 2} = e^{\lambda^2 / 2} - e^{\lambda^2 \sigma^2 / 2}.$$
  Rearranging gives $\int e^{\lambda x} \, dQ^* \le e^{\lambda^2 / 2}$. $\square$

---

### Lemma 6 (Quantitative one-step expectation lower bound)

Under the hypotheses of Lemma 5, let $c \ge 0$, $\delta \ge 0$, and let $h : \mathbb{R} \to \mathbb{R}$ be $Q^*$-integrable with $h(x) \ge c f(x)$ for all $x \in \mathbb{R}$ and $h(x) \ge c f(x) + \delta$ for all $x \in S$, where $\nu(S^c) = 0$. Setting $c_1(R) := e^{-M^2}/\sqrt{2\pi}$ and $c_2(R) := (e^{M^2} + e^{R + 1/2})/2$, we have
$$\int h \, dQ^* \ge c + c_1(R) \delta \varepsilon - c \cdot c_2(R) \varepsilon^3.$$

*Proof.* Splitting $\int h \, dQ^* = \int_{A^c} h \, dQ_\sigma + p \int h \, d\nu \ge c \int_{A^c} f \, dQ_\sigma + p(c \int f \, d\nu + \delta)$, we bound:
1. $\int f \, dQ_\sigma = e^{(\sigma^2 - 1)/2} = e^{-e^{M^2} \varepsilon^3 / 2} \ge 1 - \frac{1}{2} e^{M^2} \varepsilon^3$.
2. By Jensen's inequality on $\nu$, $\int f \, d\nu \ge f(\bar{x})$.
3. By Lemma 4 with $\lambda = 1$ multiplied by $e^{-1/2}$ and integrated on $A$ (using $\int_A (x - \bar{x}) \, dQ_\sigma = 0$), $\int_A f \, dQ_\sigma \le p \bigl(f(\bar{x}) + \frac{1}{2} e^{R + 1/2} \varepsilon^2\bigr)$.

Combining (1)–(3) with $c_1(R) \varepsilon \le p \le \varepsilon$ gives the stated bound. $\square$

---

### Theorem 1 (One-step admissibility, non-randomized and randomized)

For any measurable $g \ge 0$ with $\mathbb{E}_Q[g(X_1)] \le 1$ and $Q(g(X_1) \ge f(X_1)) = 1$ for all $Q \in \mathcal{Q}_{\mathrm{na}}$, we have $Q_1(g(X_1) > f(X_1)) = 0$ for all $Q_1 \in \mathcal{Q}_{\mathrm{na}}$.

*Proof.* Suppose for contradiction that $Q_1(g(X_1) > f(X_1)) > 0$. By countable subadditivity, choose $\delta = 1/(n+1) > 0$ and $R \in \mathbb{N}$ such that $S := \{x : g(x) \ge f(x) + \delta\} \cap [-R, R]$ has $Q_1(S) > 0$. Set $\mu := Q_1(\cdot \cap S)$. By Lemma 1, $G(\mu) \cap S$ has full $\mu$-measure and is therefore nonempty; pick $\bar{x} \in G(\mu) \cap S$. Choose $\varepsilon \in (0, 1]$ small enough that $e^{M^2} \varepsilon^3 \le \frac{1}{2}$ and $c_2(R) \varepsilon^2 < c_1(R) \delta$. Apply Lemmas 3, 2, 5, and 6 (with $c = 1$ and $h = \max(g, f)$, which equals $g$ $Q^*$-a.s.) to obtain $Q^* \in \mathcal{Q}_{\mathrm{na}}$ with
$$\mathbb{E}_{Q^*}[g(X_1)] \ge 1 + c_1(R) \delta \varepsilon - c_2(R) \varepsilon^3 > 1,$$
contradicting validity of $g$.

If $g(X_1, U)$ depends on an independent randomization variable $U \sim \rho$, define $\tilde{g}(x) := \int g(x, u) \, d\rho(u)$. By Fubini–Tonelli, $\tilde{g}$ satisfies the same validity and domination hypotheses, so $Q_1(\tilde{g}(X_1) > f(X_1)) = 0$. Consequently $\mathbb{E}_{Q_1}[g(X_1, U) - f(X_1)] = \mathbb{E}_{Q_1}[\tilde{g}(X_1) - f(X_1)] = 0$, and since $g(X_1, U) - f(X_1) \ge 0$ $Q_1 \otimes \rho$-a.s., we conclude $(Q_1 \otimes \rho)(g(X_1, U) > f(X_1)) = 0$. $\square$

---

### Theorem 2 (General horizon $t \in \mathbb{N}_0$, backward induction via mixture kernels)

Suppose $e'_t = g(X_1, \dots, X_t)$ (after integrating out any independent initial randomization $U$ as in Theorem 1) satisfies $Q(e'_t \ge e_t) = 1$ and $\mathbb{E}_Q[e'_t] \le 1$ for all $Q \in \mathcal{Q}_{\mathrm{na}}$. Suppose for contradiction that $Q_1(e'_t > e_t) > 0$ for some $Q_1 \in \mathcal{Q}_{\mathrm{na}}$.

1. Choose $\delta > 0$ and $R > 0$ so that $B_t := \{(x_1, \dots, x_t) \in [-R, R]^t : g(x_1, \dots, x_t) - \prod_{i=1}^t f(x_i) \ge \delta\}$ satisfies $Q_1(B_t) > 0$. Set $M := R + 1$.
2. Define recursively for $k = t, t-1, \dots, 1$: given $B_k \subseteq [-R, R]^k$ with $Q_1(B_k) > 0$, let $\mu_k^y(E) := Q_1(X_k \in E \cap B_k(y) \mid X_1, \dots, X_{k-1} = y)$ be the disintegrated section measure, and let $B_{k-1} := \{y \in [-R, R]^{k-1} : \mu_k^y(\mathbb{R}) > 0\}$. By the tower rule, $Q_1(B_{k-1}) > 0$.
3. Fix $\varepsilon \in (0, 1]$ with $e^{M^2} \varepsilon^3 \le \frac{1}{2}$ and set $\varepsilon_k := \varepsilon^{2^{t-k}}$ for $k = 0, \dots, t$. Notice $\varepsilon_k \le \varepsilon$ and $\varepsilon_k^3 \le \varepsilon_k^2 = \varepsilon_{k-1}$.
4. Define the conditional law of $X_k^*$ given $(X_1, \dots, X_{k-1}) = y$:
   - If $y \notin B_{k-1}$, let $X_k^* \sim \mathcal{N}(0, 1)$.
   - If $y \in B_{k-1}$, let $\hat{\mu}_k^y := \mu_k^y / \mu_k^y(\mathbb{R})$. For each $\bar{x} \in G(\mu_k^y)$ (a set of $\hat{\mu}_k^y$-measure $1$), let $Q_{\bar{x}, \varepsilon_k}^{*, y}$ be the perturbed Gaussian from Lemma 5 constructed from $\mu_k^y$, $\bar{x}$, and $\varepsilon_k$ (note $a(\bar{x})$ is the unique continuous solution to $\int_a^{a+\varepsilon_k} (x - \bar{x}) \phi_\sigma(x) \, dx = 0$, since the conditional mean of a Gaussian on a shifting interval is strictly increasing). Define the mixture measure
     $$Q_k^{*, y}(E) := \int_{G(\mu_k^y)} Q_{\bar{x}, \varepsilon_k}^{*, y}(E) \, \hat{\mu}_k^y(d\bar{x}).$$
     As a probability mixture of nonatomic, centered, 1-subGaussian laws, $Q_k^{*, y}$ is itself nonatomic, centered, and 1-subGaussian. After time $t$, take i.i.d. $\mathcal{N}(0, 1)$. Thus $Q^* \in \mathcal{Q}_{\mathrm{na}}$.
5. By backward induction on $k = t, t-1, \dots, 0$, there exist constants $a_k > 0$ and $b_k \ge 0$ (depending only on $R, t, k$, independent of $\varepsilon$ and $\delta$) such that for all $y \in B_k$:
   $$\mathbb{E}_{Q^*}[e'_t \mid (X_1, \dots, X_k) = y] \ge \left(\prod_{i=1}^k f(y_i)\right) + a_k \delta \varepsilon^{2^{t-k} - 1} - b_k \varepsilon^{2^{t-k}}.$$
   - Base case $k = t$: holds with $a_t = 1$, $b_t = 0$.
   - Step $k \to k-1$: for $y \in B_{k-1}$, let $c = \prod_{i=1}^{k-1} f(y_i) \le e^{Mt}$ and $\gamma = \max(0, a_k \delta \varepsilon^{2^{t-k}-1} - b_k \varepsilon^{2^{t-k}})$. Applying Lemma 6 pointwise for each $\bar{x} \in G(\mu_k^y)$ and integrating over $\hat{\mu}_k^y$ yields
     $$\mathbb{E}_{Q^*}[e'_t \mid y] \ge c + c_1(R) a_k \delta \varepsilon^{2^{t-(k-1)} - 1} - (b_k + e^{Mt} c_2(R)) \varepsilon^{2^{t-(k-1)}},$$
     closing the induction with $a_{k-1} = c_1(R) a_k$ and $b_{k-1} = b_k + e^{Mt} c_2(R)$.
6. At $k = 0$: $\mathbb{E}_{Q^*}[e'_t] \ge 1 + \varepsilon^{2^t - 1}(a_0 \delta - b_0 \varepsilon) > 1$ for sufficiently small $\varepsilon > 0$, contradicting validity of $(e'_t)$. $\square$

## What Lean proves

Theorem 1, with and without randomization, and Theorem 2 without randomization. For all times with a randomized rival, the averaging over $U$ is on paper.
