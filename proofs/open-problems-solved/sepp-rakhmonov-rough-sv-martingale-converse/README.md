> Priority note (30 December 2026). Answered earlier by others: Huayang Wu and Wei Wang, https://github.com/HYwooo/rough-logsv-conjecture45 (commits from 27 November 2026), prove the same conjecture for H in (0, 1/2], with a Lean formalisation. Our result is dated 29 December 2026.

# Strict local martingality in rough log-normal stochastic volatility with quadratic drift

Source: Artur Sepp and Parviz Rakhmonov, "Rough log-normal stochastic volatility with quadratic drift: second-moment stability and the martingale property under positive correlation", arXiv:2611.32791v1 [q-fin.MF] (24 November 2026), Section 4.2, Conjecture 4.5 (p. 12).

Status: solved in full (Edition v53.194). Analytic stochastic-analysis proof independently verified line by line in the gate review (no Lean 4 formalization yet).

## The question

Under the fractional kernel K(t) = t^(H - 1/2) / Gamma(H + 1/2) with 0 < H < 1/2 and the admissible parameters of model (1) (sigma_0 > 0, theta > 0, kappa_1 >= 0, kappa_2 >= 0, beta in R, epsilon > 0), if beta > kappa_2, does the discounted asset price satisfy E^Q[S_T] < S_0 for every T > 0?

## The answer (in full)

Yes. Conjecture 4.5 is true for every H in (0, 1/2), every T > 0, and every admissible parameter vector with beta > kappa_2. Together with Theorem 4.3 of arXiv:2611.32791v1 (which proves martingality when kappa_2 >= beta), this gives the exact necessary and sufficient condition kappa_2 >= beta for S to be a true Q-martingale on [0, T] for all T > 0.

## Proof outline

1. Assuming E^Q[S_T] = S_0 for some T > 0, S is a true Q-martingale on [0, T], so the share measure Q_hat defined by dQ_hat/dQ = S_T / S_0 is equivalent to Q on F_T and adds +beta sigma^2 to the volatility drift, leaving quadratic coefficient q = beta - kappa_2 > 0. A deterministic Girsanov shift removes any negative linear drift.
2. Applying the first-kind Riemann-Liouville resolvent L(ds) = s^(-alpha) ds / Gamma(1 - alpha) (alpha = H + 1/2 in (1/2, 1)) via stopping times tau_n for integers n > sigma_0 and Veraar's stochastic Fubini theorem inverts the fractional Volterra equation simultaneously on [0, T].
3. Representing the local martingale part via a Dambis-Dubins-Schwarz Brownian motion W_v (Revuz and Yor, Theorem V.1.6), integrating in time, and applying Cauchy-Schwarz yields a fractional integral inequality relating sqrt(V_u) and int_0^u (q V_t + vartheta W_{V_t}) dt.
4. On an explicit positive-probability event E_1 cap E_2 defined purely in terms of W, the integrated variance V is forced to cross a threshold v_* by T/2 and satisfy a Riccati differential inequality F'(u) >= A (B + F(u))^2 on [3T/4, T] with A B (T/4) > 1, contradicting F(T) < infinity.

## Scope notes and verification

- Analytic stochastic-analysis proof independently verified line by line in the gate review (verdict PASS, 29 December 2026).
- No Lean 4 formalization yet (stochastic Fubini, Girsanov, and Dambis-Dubins-Schwarz are beyond current Mathlib).
- Prior-work search (through 29 December 2026) found no published follow-up resolving Conjecture 4.5.
- Does not depend on Conjecture 2.3 (strict positivity of sigma_t), which remains separate.

See [PROOF.md](PROOF.md) for the complete proof.
No human expert has reviewed this result.
