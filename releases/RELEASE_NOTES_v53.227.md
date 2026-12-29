# Release notes: v53.227

Date: 29 December 2026, 21:23 UTC

Problem 291 (`part`, `q-fin`/`math.PR`, Sig 5/5): `puccetti-wang-bounded-unimodal-cm`.
Source: Giovanni Puccetti and Ruodu Wang, "Extremal Dependence Concepts", Statistical Science 30(4), 2015, pp. 485-517, `arXiv:1512.03232`, Section 5, Open Question (i) (PDF p. 32).

- Lemma 1 and Corollary 1: for all `0 < a <= b` and `L > 0`, the continuous piecewise-linear witness `Phi_{a,b,L} : R -> [-1, 2]` satisfies `Phi_{a,b,L}(v_1) + Phi_{a,b,L}(v_2) + Phi_{a,b,L}(v_3) >= 0` on `{v_1 + v_2 + v_3 = 0}`, yielding the necessary conditions `E[Phi_{a,b,L}(X - mu)] >= 0` and `E[Phi_{a,b,L}(mu - X)] >= 0` for any 3-CM random variable `X` with finite mean `mu`.
- Exact interior-mean non-3-CM counterexamples: `F_1 = (1/2) U([0, 1]) + (1/2) U([13/20, 3/4])` (`mu = 3/5`), `F_2 = (3/5) U([0, 1]) + (2/5) U([13/20, 3/4])` (`mu = 29/50`), and the strictly positive continuous piecewise-linear unimodal density `f_3(x) = 1/2 + (1/2) tri(x; 7/10, 1/10)` (`mu = 3/5`), all satisfying Wang's (2015) shifted norm inequalities `N_3` (verified for `F_3` via 24 strictly positive degree-3 Bernstein coefficients `>= 1/200`) and certified non-3-CM in exact rational arithmetic (`-6467/28000`, `-33/160`, `-451/9000`, `-19/120`).
- Theorem 2: exact characterization showing `F_{p,m} = (1 - p) U([0, 1]) + p delta_m` is 3-CM if and only if `m = 1/2`, `p <= 1/3`, or `p = 1`, with Corollary 1 tight at `p = 1/3`.
- Proposition 3: constructive sufficient condition `2p ln((3 mu - s)/(3 mu - t)) <= (1 - p)(t - s)` for 3-CM of `(1 - p) U([0, 1]) + p U([s, t])` when `p in (0, 1/3)`, `3 mu - t > 0`, and `3 mu - s <= 1`.
- What remains open: full necessary and sufficient conditions for general bounded unimodal distributions, closing the gap between Corollary 1 and Proposition 3, and generalizing Lemma 1 to `n >= 4`.
- Verification: independently audited in `swarm6/gate/puccetti-wang-cm/GATE.md` (verdict `PASS`, 29 December 2026) and recorded in `verification/ledger/` as `V-11338`. Exact rational verification script copied alongside `PROOF.md` as `verify_exact.py`. No Lean 4 formalisation yet.
- Counts: 280 entries = 277 solved open problems (194 in full, 83 in part) + 2 earlier + 1 withdrawn; 28 disagreements unchanged.

Links:
- [Problem 291 page](https://sebthedoc.github.io/the-price-of-being-right/solved/puccetti-wang-bounded-unimodal-cm.html)
- [PROOF.md](../proofs/open-problems-solved/puccetti-wang-bounded-unimodal-cm/PROOF.md)
- [verify_exact.py](../proofs/open-problems-solved/puccetti-wang-bounded-unimodal-cm/verify_exact.py)
- [README.md](../proofs/open-problems-solved/puccetti-wang-bounded-unimodal-cm/README.md)
