# Release notes: v53.205

Date: 29 December 2026

New open problem 270 (solved in part; `math.MG` / `math.OC`, Sig 4/5): Alexey Gordeev (2026), in arXiv:2611.03403 (November 2026), Section 4, Question 4.1, p. 6. Prior best bound: `36 sqrt(6) approx 88.1816` in arXiv:2603.22010 (March 2026), Theorem 1.9(a) with `t = 1`.

- Theorem 1 (fully proved, elementary analytic proof): `S_3^{HC} <= 144 sqrt(2) / pi approx 64.8228`, a 26.5% reduction from `36 sqrt(6) approx 88.1816`, obtained by intersecting the 3-fold open-ball packing `B_{|e|/sqrt(8)}(m_e)` of an `S_2`-minimal Hamiltonian cycle directly with `[0, 1]^3`.
- Minor rounding erratum fixed in `PROOF.md`: Theorem 1.9(b) at `k = 3` equals `2e(3+1) * 3^{3/2} = 112.997` (corrected from `113.004`).
- Numerical note (not yet formally proved): intersecting the same packing with the enlarged cube `[-c, 1+c]^3` gives `56.4233` at `c = 0.12` numerically, pending a formal Case 1 minimality proof on `d_1^2 + d_2^2 <= 1`.
- Still open: Question 4.1 itself (`S_3^{HC} = 2^{7/2} approx 11.3137?`).
- Verification: independently audited in `swarm6/gate/gordeev-tsp/GATE.md` (verdict `PARTIAL`, 29 December 2026: Theorem 1 passed with zero errors, enlarged-cube bound remains numerical, Question 4.1 remains open) and recorded in `verification/ledger/` as `V-11316`. No Lean 4 formalisation yet.
- Counts: 256 solved open problems (191 in full, 65 in part).

Links:
- [Problem 270 page](https://sebthedoc.github.io/the-price-of-being-right/solved/gordeev-bollobas-meir-3d-tsp.html)
- [PROOF.md](../proofs/open-problems-solved/gordeev-bollobas-meir-3d-tsp/PROOF.md)
- [README.md](../proofs/open-problems-solved/gordeev-bollobas-meir-3d-tsp/README.md)
