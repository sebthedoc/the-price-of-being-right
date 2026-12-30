# Problem 291: Complete mixability of bounded unimodal distributions (n = 3)

- Status: solved in part (`part`, `q-fin`/`math.PR`, Sig 5/5)
- Source: Giovanni Puccetti and Ruodu Wang, "Extremal Dependence Concepts", Statistical Science 30(4), 2015, pp. 485-517, `arXiv:1512.03232`, Section 5, Open Question (i) (PDF p. 32)
- Edition: `v53.227`
- Verification: independently audited in `swarm6/gate/puccetti-wang-cm/GATE.md` (verdict `PASS`, 29 December 2026; ledger `V-11338`). The companion repository has a partial Lean formalisation (Lemma 1 and the counterexample values, not the main statement).

## Files

- `PROOF.md`: complete proof of Lemma 1 (universal three-variable dual witness `Phi_{a,b,L}`), Corollary 1, exact rational non-3-CM certificates `F_1, F_2, f_3`, comparison table, Theorem 2 (exact iff characterization for `(1 - p) U([0, 1]) + p delta_m`), and Proposition 3 (constructive logarithmic sufficient condition for `(1 - p) U([0, 1]) + p U([s, t])`).
- `verify_exact.py`: exact rational arithmetic verification script (`fractions.Fraction` checks for `F_1`, `F_2`, `E_{U([0,1])}[Phi]`, and the `w -> 0^+` limit check; numerical trapezoid check for `E_{tri}[Phi]`). Run with `python3 verify_exact.py` (exits 0).

## Summary

Puccetti and Wang (2015, Section 5(i)) ask for necessary and sufficient conditions for complete mixability of homogeneous bounded unimodal distributions. On `[0, 1]`, the mean inequality `1/n <= mu <= 1 - 1/n` (Proposition 3.4) is necessary but not sufficient.

At `n = 3`, we establish three self-contained analytic results:

- Lemma 1 and Corollary 1: for all `0 < a <= b` and `L > 0`, the continuous piecewise-linear function `Phi_{a,b,L} : R -> [-1, 2]` satisfies `Phi_{a,b,L}(v_1) + Phi_{a,b,L}(v_2) + Phi_{a,b,L}(v_3) >= 0` whenever `v_1 + v_2 + v_3 = 0`. Thus every 3-CM random variable `X` with finite mean `mu` satisfies `E[Phi_{a,b,L}(X - mu)] >= 0` and `E[Phi_{a,b,L}(mu - X)] >= 0`.
- Exact interior-mean counterexamples: `F_1 = (1/2) U([0, 1]) + (1/2) U([13/20, 3/4])` (`mu = 3/5`), `F_2 = (3/5) U([0, 1]) + (2/5) U([13/20, 3/4])` (`mu = 29/50`), and the strictly positive continuous piecewise-linear unimodal density `f_3(x) = 1/2 + (1/2) tri(x; 7/10, 1/10)` (`mu = 3/5`). All three have interior means in `(1/3, 2/3)` and satisfy Wang's (2015) shifted norm inequalities `N_3` (verified for `F_3` via 24 strictly positive degree-3 Bernstein coefficients `>= 1/200`), and each is certified non-3-CM by exact rational dual witnesses (`-6467/28000`, `-33/160`, `-451/9000`, `-19/120`).
- Theorem 2 and Proposition 3: the mixed uniform-plus-atom unimodal law `F_{p,m} = (1 - p) U([0, 1]) + p delta_m` is 3-CM if and only if `m = 1/2`, `p <= 1/3`, or `p = 1`. For `(1 - p) U([0, 1]) + p U([s, t])` with `p in (0, 1/3)`, `3 mu - t > 0`, and `3 mu - s <= 1`, the condition `2p ln((3 mu - s)/(3 mu - t)) <= (1 - p)(t - s)` is sufficient for 3-CM.

Full necessary and sufficient conditions for general bounded unimodal distributions remain open.

Companion package: [github.com/sebthedoc/puccetti-wang-cm](https://github.com/sebthedoc/puccetti-wang-cm) (Zenodo DOI [10.5281/zenodo.25771014](https://doi.org/10.5281/zenodo.25771014)).
