# Edition v53.194

> Priority note added in v53.242 (Problem 262). Answered earlier by others: Huayang Wu and Wei Wang, https://github.com/HYwooo/rough-logsv-conjecture45 (commits from 27 November 2026), prove the same conjecture for H in (0, 1/2], with a Lean formalisation. Our result is dated 29 December 2026.

Date: 29 December 2026, 17:12 UTC.

## Summary

New problem 262 (solved in full; Sepp and Rakhmonov 2026, arXiv:2611.32791v1, Section 4.2, Conjecture 4.5): in the rough log-normal stochastic volatility model with quadratic drift and fractional kernel K(t) = t^(H - 1/2) / Gamma(H + 1/2) for 0 < H < 1/2, if beta > kappa_2 then E^Q[S_T] < S_0 for every T > 0. Together with Theorem 4.3, this gives the exact necessary and sufficient condition kappa_2 >= beta for true Q-martingality.

This is an analytic stochastic-analysis proof independently verified line by line in the gate review (no Lean 4 formalization yet). The minor indexing note from the gate review (restricting stopping times in Step 2 to integers n > sigma_0) is applied in `PROOF.md`.

Counts: 248 solved (190 in full and 58 in part).

## Links

- [Problem 262 page](https://sebthedoc.github.io/the-price-of-being-right/solved/sepp-rakhmonov-rough-sv-martingale-converse.html)
- [PROOF.md](../proofs/open-problems-solved/sepp-rakhmonov-rough-sv-martingale-converse/PROOF.md)
- [README.md](../proofs/open-problems-solved/sepp-rakhmonov-rough-sv-martingale-converse/README.md)
