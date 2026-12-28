# A blockless e-process and confidence sequence for the lagged weak null

Written by AI agents; two further AI readings found no error. Section 9 is a simulation that was not independently rechecked.

## 1. Setting and question

(G_s), s >= 0, is the game filtration. Forecast i = 1, 2, ... is made at time i-1 and scored at time i+h-1. X_i is its score difference (their hat-delta_i), G_{i+h-1}-measurable, and delta_i = E[X_i | G_{i-1}]. Throughout |X_i| <= v. X_i = 0 for i <= 0.

In Choe and Ramdas, arXiv:2110.00115v6, appendix E:

- (67): Delta_t^(h) = (1/(t-h+1)) sum_{i<=t-h+1} delta_i, for t >= h.
- (68), the lag-h weak null: Delta_t^(h) <= 0 for all t >= h.

So the weak null says that every partial sum delta_1 + ... + delta_n is <= 0. The filtration is part of the law.

The sentence addressed here closes the paragraph "Comparing forecasts of lag h > 1" in section 6 of arXiv:2110.00115v6 (9 November 2023):

> "Constructing a more powerful e-process and also a CS for the lagged weak null remains a challenging problem."

Appendix E also calls a tight CS for Delta_t^(h) an open problem. The journal version (Operations Research) was not read.

An **e-process** is a nonnegative process F, computed from what is observed, such that for every null law some nonnegative supermartingale N with N_0 <= 1 satisfies N >= F. Then E F_tau <= 1 at every stopping time tau.

**Summary.** There is an e-process and a confidence sequence, without blocks, whose growth rate for small edges is mu^2/(2 G E Z^2), against mu^2/(2 h E X^2) for stream splitting. Here G grows like (log h)/pi. It is faster when all correlations below lag h are zero or negative, and slower for many positively correlated differences. The e-process and CS are not the first ones for this null (section 8).

## 2. The identity

Let a_0, a_1, ... = 1, 1/2, 3/8, ... be the Taylor coefficients of (1-z)^{-1/2}, G = a_0^2 + ... + a_{h-1}^2, and A = a_0 + ... + a_{h-1}. (h = 2: G = 5/4, A = 3/2.)

The convolution of (a_k) with itself is identically 1. In matrix form, the lower triangular all-ones matrix is C C with C the lower triangular Toeplitz matrix of the a_k. This square-root factorisation is known; it is used in differentially private continual counting (Henzinger and Upadhyay, arXiv:2412.02840, section 3.1, which credits Fichtenberger, Henzinger and Upadhyay, ICML 2023). Below it is truncated at lag h.

Let gamma_i be any G_{i-1}-measurable centring (gamma_i = 0 is allowed; gamma_i = 0 for i <= 0), Y_i = X_i - gamma_i, |Y_i| <= w, and Z_tau = sum_{m<h} a_m Y_{tau-m}. The **revision** at time t is

Delta_t = sum_{j<h} (E[X_{t-j} | G_t] - E[X_{t-j} | G_{t-1}]),

and for j < h put r_j = E[Z_{t-j} | G_t] - E[Z_{t-j} | G_{t-1}] (the index t is suppressed).

**Lemma 1.** Delta_t = sum_{j<h} a_j r_j pointwise. Hence Delta_t^2 <= G sum_{j<h} r_j^2.

*Proof.* sum_{j<h} a_j Z_{t-j} = sum_k c_k Y_{t-k} with c_k = sum_{j+m=k; j,m<h} a_j a_m. For k < h, c_k = 1. For k >= h, Y_{t-k} is G_{t-1}-measurable (X_{t-k} is G_{t-k+h-1}-measurable), so its revision at t is zero. For k < h the revision of Y_{t-k} is that of X_{t-k}, because gamma_{t-k} is G_{t-1}-measurable. Taking revisions on both sides gives the identity; then Cauchy and Schwarz. ∎

**Corollary 1** (square-function inequality). For u >= 0, L >= 1: E[(sum_{t=u+1}^{u+L} Delta_t)^2 | G_u] <= G sum_{tau=u-h+2}^{u+L} E[Z_tau^2 | G_u].

*Proof.* The Delta_t are orthogonal martingale differences. Apply Lemma 1 to each. For fixed tau the revisions of Z_tau at times t = tau, ..., tau+h-1 that lie after u are orthogonal increments of one martingale, so their conditional second moments add to at most E[Z_tau^2 | G_u]. ∎

With h in place of G the bound is what splitting into h streams gives; G < h for h >= 2. The exact maximum of the ratio over all X on small binary trees is G (1.250000 for h = 2, 1.390625 for h = 3).

## 3. The e-process

For lambda > 0, eta > 0, kappa = G(1+eta), define g(y) = (-log(1-y) - y)/y^2 for y in (0,1) and

y_0 = 2 lambda A v (A + lambda kappa h A w).

**Condition (C'):** y_0 < 1 and (1 + lambda kappa sqrt(h) A w / sqrt G)^2 g(y_0) <= (1+eta)/2.

**Admissible lambda exist.** For fixed eta > 0, as lambda -> 0: y_0 -> 0, g(y_0) -> 1/2, and the left side tends to 1/2 < (1+eta)/2. Both factors increase with lambda, so the admissible lambda form an interval (0, lambda_max(eta)]. Conversely, for a given small lambda one may take the smallest admissible eta, which tends to 0 with lambda.

**Lemma 2** (Fan's inequality). If y >= -y_0 with y_0 in (0,1), then exp(y - y^2 g(y_0)) <= 1 + y.

*Proof.* (y - log(1+y))/y^2 = integral_0^1 s/(1+sy) ds for y > -1, which does not increase with y. At y = -y_0 it equals g(y_0). Hence y - log(1+y) <= y^2 g(y_0). ∎

**Theorem 1.** Assume (C'). Put M_t = Delta_1 + ... + Delta_t, V_t = sum_{tau<=t} E[Z_tau | G_t]^2 and

N_t = exp(lambda M_t - lambda^2 kappa V_t / 2).

Then N is a supermartingale with N_0 = 1, for every law with |X| <= v, |X - gamma| <= w.

*Proof.* Let z_j = E[Z_{t-j} | G_{t-1}]. Terms of V with tau <= t-h are settled and do not change. So V_t - V_{t-1} = sum_{j<h} (z_j + r_j)^2 - sum_{1<=j<h} z_j^2 = z_0^2 + sum_{j<h} (2 z_j r_j + r_j^2). By Lemma 1 the increment of log N is therefore at most

y - (lambda^2 kappa/2) |r|^2, where y = sum_{j<h} q_j r_j and q_j = lambda a_j - lambda^2 kappa z_j.

q_j is G_{t-1}-measurable and E[r_j | G_{t-1}] = 0, so E[y | G_{t-1}] = 0. Since |z_j| <= A w and |r_j| <= 2 A v (r_j is also the revision of sum a_m X), |y| <= 2 A v sum_j |q_j| <= y_0. Also |q| <= lambda sqrt G + lambda^2 kappa sqrt(h) A w, so y^2 <= |q|^2 |r|^2 and, by (C'), y^2 g(y_0) <= lambda^2 kappa |r|^2 / 2. Lemma 2 gives N_t/N_{t-1} <= exp(y - y^2 g(y_0)) <= 1 + y, whose conditional mean is 1. ∎

**Theorem 2** (e-process). For t >= 0 let n = max(t-h+1, 0), S_n = X_1 + ... + X_n, W_n = Z_1^2 + ... + Z_n^2, and

**F_t = exp( lambda S_n - lambda (h-1) v - (lambda^2 kappa / 2) (W_n + (h-1) A^2 w^2) ).**

F is an e-process for the lag-h weak null.

*Proof.* M_t = sum_{i<=t} (E[X_i | G_t] - delta_i) = S_n + sum_{n<i<=t} E[X_i | G_t] - sum_{i<=t} delta_i. Under the null the last sum is <= 0 (this is where the null is used, at index t). There are at most h-1 open terms, each >= -v, so M_t >= S_n - (h-1) v. In V_t the terms tau <= n are settled and the at most h-1 others are each at most A^2 w^2. Hence F_t <= N_t, and Theorem 1 applies. ∎

There are no blocks. The boundary terms are lambda (h-1) v and lambda^2 kappa (h-1) A^2 w^2 / 2.

## 4. Rate, and when splitting is better

**Corollary 2.** Under a law with S_n/n -> mu > 0 and W_n/n -> s^2 in probability, log F_{n+h-1}/n -> lambda mu - lambda^2 kappa s^2 / 2. So for every eta > 0, if mu <= kappa s^2 lambda_max(eta), the choice lambda = mu/(kappa s^2) gives the rate mu^2/(2 (1+eta) G s^2). As mu -> 0 one may let eta -> 0.

With gamma = 0, s^2 is the long-run mean of E Z^2, mean included (for iid scores, G sigma^2 + A^2 mu^2). So the small-edge rate is **mu^2 / (2 G E Z^2)**. Choosing lambda needs a guess of mu/s^2, or a mixture (section 6).

**The comparison process.** It is used in section 5 and gives the rate **mu^2 / (2 h E X^2)** for small mu: by the formula there, log F^split/n -> (lambda mu - g(lambda v) lambda^2 E X^2)/h, with g(lambda v) -> 1/2.

So splitting is faster exactly when G E Z^2 > h E X^2. The ratio G E Z^2 / (h E X^2) for stationary, small-mean differences with the stated correlations (above 1: splitting wins):

| h | uncorrelated | moving average of h shocks | corr 0.5^k | corr (-0.5)^k | constant level |
|---|---|---|---|---|---|
| 2 | 0.781 | 1.094 | 1.094 | 0.469 | 1.406 |
| 3 | 0.645 | 1.185 | 1.050 | 0.413 | 1.630 |
| 5 | 0.489 | 1.318 | 0.912 | 0.285 | 1.893 |
| 10 | 0.321 | 1.510 | 0.665 | 0.174 | 2.225 |
| 20 | 0.203 | 1.703 | 0.446 | 0.105 | 2.535 |

For h = 2, E Z^2 = sigma^2 (5/4 + rho_1) and the ratio is (5/8)(5/4 + rho_1). **Splitting wins exactly when the lag-1 correlation rho_1 exceeds 0.35.** A moving average over the horizon is a common model for errors of h-step forecasts; whether score differences follow it depends on the forecasters. In that case the new process is the slower one.

## 5. The average with splitting

**The pooled splitting process.** Take 0 < lambda < 1/v (its lambda need not be that of F), c = g(lambda v) lambda^2, and ell_i = exp(lambda (X_i - delta_i) - c X_i^2). Forecasts fall into h streams by i mod h. For stream k let N^k_t = product over its forecasts i <= t of E[ell_i | G_t], and Nbar = (N^1 + ... + N^h)/h. Define

**F^split_t = (1 - lambda v)^{(h-1)/h} exp( (lambda S_n - c (X_1^2 + ... + X_n^2)) / h ).**

**Proposition 1.** F^split is an e-process for the lag-h weak null.

This is a variant of the pooled process of Zenodo 25215361 (Theorem 2 there), which builds on the stream averaging of Arnold, Henzi and Ziegel and of Choe and Ramdas.

*Proof.* (i) Lemma 2 with y = lambda x >= -lambda v gives exp(lambda x - c x^2) <= 1 + lambda x. Hence E[ell_i | G_{i-1}] <= e^{-lambda delta_i} (1 + lambda delta_i) <= 1. (ii) Each N^k is a supermartingale. Within a stream, at most one forecast lies in (t-h, t], and all earlier ones are settled. If that forecast was made before t, going from t-1 to t only refines its conditional expectation. If it is forecast t, its predecessor t-h was already settled at t-1, and the new factor has E[ell_t | G_{t-1}] <= 1. So Nbar is a supermartingale with Nbar_0 = 1. (iii) For an open forecast, min over |x| <= v of (lambda x - c x^2) is log(1 - lambda v), so E[ell_i | G_t] >= (1 - lambda v) e^{-lambda delta_i}. (iv) By the inequality of arithmetic and geometric means,

Nbar_t >= exp{ (1/h) [ sum_{i<=n} (lambda (X_i - delta_i) - c X_i^2) + sum_{n<i<=t} (log(1 - lambda v) - lambda delta_i) ] }.

Now sum_{i<=t} delta_i <= 0, and there are at most h-1 open terms. So Nbar >= F^split. ∎

**Corollary 3.** (F + F^split)/2 is an e-process, with supermartingale (N + Nbar)/2. Its logarithm is at least max(log F, log F^split) - log 2. So it has the larger of the two rates, at a cost of log 2. It does not dominate either one: at a given time it can be smaller than the better of the two by up to that amount.

## 6. Confidence sequence

This holds for every law with |X| <= v and |X - gamma| <= w; no null is assumed. In general one may take w = 2v (any predictable gamma_i in [-v, v]); with gamma = 0, w = v. Write Delta_t = Delta_t^(h), n = t-h+1, and

B_t(lambda) = 2 (h-1) v + (lambda kappa / 2) (W_n + (h-1) A^2 w^2).

**Theorem 5.** Under (C'), with probability at least 1 - alpha, simultaneously for all t >= h,

**| S_n/n - Delta_t^(h) | <= [ B_t(lambda) + log(2/alpha)/lambda ] / n.**

*Proof.* M_t = S_n - n Delta_t + sum_{n<i<=t} (E[X_i | G_t] - delta_i), and each of the h-1 open terms lies in [-2v, 2v]. So lambda M_t - lambda^2 kappa V_t/2 >= lambda (S_n - n Delta_t) - lambda B_t(lambda). Ville's inequality gives sup N < 2/alpha with probability at least 1 - alpha/2. This is one side. Apply the same to -X and -gamma (W_n and kappa do not change) with alpha/2 for the other. ∎

**Mixture.** Take a finite set of admissible lambda (each with its own kappa) and weights p_lambda adding to 1. sum p N^(lambda) is a supermartingale. So the lower confidence limit at level alpha/2 is the smallest m with

sum_lambda p_lambda exp( lambda (S_n - n m) - lambda B_t(lambda) ) < 2/alpha,

found by solving a monotone equation; the upper limit is symmetric. Its half-width is at most [B_t(lambda) + log(2/(alpha p_lambda))/lambda]/n for every lambda in the set. No sharper width claim is made. The set must be fixed in advance.

**Splitting limit for comparison.** Step (iv) of Proposition 1 is pointwise. It gives, two sided at level alpha, half-width [h log(2/alpha) + c (X_1^2+...+X_n^2) + (h-1)(-log(1-lambda v) + lambda v)]/(lambda n).

**Half-widths** for alpha = 0.05, |X| <= 1, variance 1, mean 0, uncorrelated, gamma = 0, W_n replaced by n G, lambda tuned at the listed n. "Pooled" is the bound just stated; "Gaussian split" is the idealised value sqrt(2 h log 40 / n) + (h-1)/n, not a proven bound for bounded scores.

| h | n | Theorem 5 | pooled | Gaussian split |
|---|---|---|---|---|
| 2 | 10^4 | 0.0371 | 0.0391 | 0.0385 |
| 5 | 10^3 | 0.246 | 0.213 | 0.196 |
| 5 | 10^4 | 0.052 | 0.063 | 0.061 |
| 5 | 10^5 | 0.0143 | 0.0194 | 0.0192 |
| 10 | 10^4 | 0.071 | 0.090 | 0.087 |
| 10 | 10^5 | 0.0174 | 0.0276 | 0.0273 |
| 20 | 10^3 | 0.815 | 0.476 | 0.403 |
| 20 | 10^4 | 0.106 | 0.130 | 0.123 |
| 20 | 10^5 | 0.022 | 0.039 | 0.039 |

At n = 10^3 splitting is narrower. The table above uses the proven term. For positively correlated differences the comparison changes as in section 4. In a coverage run (h = 10, n = 2000, 2000 repetitions) there was no miss, so the bound is conservative there.

## 7. Ceilings

Left out of this version.

## 8. What is not proved; prior work and credit

**Not proved.**
- Optimality over dependent alternatives, or for any one exactly iid bounded law.
- Anything sharp for non-small mu or moderate n. lambda_max is of order 1/h (0.065, 0.023, 0.0107, 0.0051 for h = 2, 5, 10, 20, v = w = 1), and near it eta is not small.
- Any gain from centring or from a self-normalised bound in place of the worst-case y_0.
- Nothing has been tried on real forecasts.

**Credit.**
- The counterexample to the weak-null p-process and e-process of appendix E (their (94), (95)), and the first valid e-process and confidence sequence for this null known to us, belong to the anonymous, unrefereed note "Anytime comparison of overlapping forecasts: valid monitoring when forecasts are scored days after they are made", Zenodo 25215361 (14 December 2026). Its Theorem 7 states that on the iterated-logarithm scale the sharp worst-case width over all dependence is governed by the sum over the h streams of the square roots of their variance processes; splitting or suitably weighted pooling attains it, equal-weight pooling only when the streams are balanced. Our gain is on particular laws, not in that worst case. We checked its Theorem 2 and proof, not its other results.
- Z. He, "An anytime confidence sequence from the observed delay schedule" (Zenodo 25363172/3), was removed from Zenodo on 18 December 2026 and could not be read. We cite the title only and make no statement about its contents.
- The blockless construction, its pointwise identity and the two-line proof of the square-function inequality were found by an AI agent while it was checking an earlier block construction.
- Stream splitting: Arnold, Henzi and Ziegel; Choe and Ramdas. The factorisation: section 2. Fan's inequality is used in the self-contained form of Lemma 2.
- The search for prior work was partial (no full-text access to the journal version; incomplete citation indexes).

## 9. One simulation

Simulated 10-step forecasts, h = 10, |X| <= 1, true mean difference mu = 0.03 (so the weak null is false).

- **Uncorrelated:** X_i = +1 or -1 independently, P(+1) = (1+mu)/2, revealed at i+9.
- **Moving average:** X_i = mu + (1-mu) (e_i + ... + e_{i+9})/10 with iid signs e.

All processes are mixtures with equal weights over lambda = 2^-k, fixed before seeing data: k = 7..12 for F (the admissible ones), k = 1..12 for F^split; gamma = 0. "Reject" means the process reached 20 at some time up to n (level 0.05). n counts scored forecasts; calendar time is n+9. Standard errors in brackets.

| case | n (runs) | process | mean log e at n | rejection rate by n | median calendar time of rejection |
|---|---|---|---|---|---|
| uncorrelated | 10^4 (1000) | new | 0.47 (0.01) | 0.000 | none |
| | | splitting | -0.15 (0.004) | 0.000 | none |
| | | average | 0.21 (0.01) | 0.000 | none |
| uncorrelated | 10^5 (400) | new | 7.10 (0.07) | 1.000 | 48094 |
| | | splitting | 2.42 (0.04) | 0.233 (0.021) | none |
| | | average | 6.42 (0.07) | 1.000 | 56091 |
| moving average | 10^4 (1000) | new | 0.79 (0.01) | 0.000 | none |
| | | splitting | 2.16 (0.05) | 0.337 (0.015) | none |
| | | average | 1.79 (0.05) | 0.213 (0.013) | none |
| moving average | 10^5 (400) | new | 13.90 (0.13) | 1.000 | 27860 |
| | | splitting | 36.2 (0.4) | 1.000 | 12390 |
| | | average | 35.5 (0.4) | 1.000 | 14041 |

(Rates of exactly 0 or 1 are observed frequencies; their plug-in standard error is 0.) The new process wins clearly in the uncorrelated case and **loses clearly in the moving-average case**, as section 4 predicts (ratios about 0.33 and 1.5). The average stays within log 2 of the better one. The finite-sample gain is well below the asymptotic ratio: in the uncorrelated case the small-mu formula gives about 14 nats at n = 10^5, but the best lambda for that formula is close to lambda_max, where eta is large (eta = 0.73 at lambda = 2^-7, 0.24 at 2^-8), and the mixture costs up to log 6.
