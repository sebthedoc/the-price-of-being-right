# giles-reisinger-2012-conjecture-2-1

Giles and Reisinger, Conjecture 2.1: the second-order strong error fails at the absorbing boundary. Problem 301, edition `v53.237`. Written proof only, not checked in Lean.

No, for every correlation 0 < rho < 1. For 0 < rho < 1 the strong error estimate O(h^2) of Conjecture 2.1 is false. With g = pi/(2 arccos(-rho)) in (1/2, 1), every square-integrable approximation built from the increments of M on the time grid has root mean square error at least c h^(g+1/2), both in the grid norm and in L2(0, infinity). The boundary exponent used here is not new: S. Ledger (arXiv:1303.6894) has it, proved sharp, through the same two-particle wedge argument. The new step is that it bounds from below the error of any method that uses only the increments of the market noise on the time grid. The statement concerns the error right at the boundary (within O(h) of x = 0) and the constant is very small. Nothing is claimed about payoffs, the weak error, the complexity bound, the error away from the boundary or the true order of the scheme.

Source: M. B. Giles and C. Reisinger, SIAM J. Financial Math. 3 (2012), 572-592, DOI 10.1137/110841916; arXiv:1204.1442.

- [`PROOF.md`](PROOF.md): statement, proof, limits, search for earlier answers.
- [`check.py`](check.py): numerical check of the exponent (numpy, scipy). Numerics, not proof.

Significance 3 of 5 and novelty 2 of 5 by the judgement of an independent AI reading; no human referee.
