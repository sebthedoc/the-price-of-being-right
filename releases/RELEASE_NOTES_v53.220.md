# Release notes: v53.220

> Priority note added in v53.241. Answered earlier by others: B. Hashemi and Hyun, "When Finite Free Curves Split", arXiv:2609.10367v1 (9 September 2026), Theorem A.1, prove the conjecture and the remark on paper, in a more general form (unequal Hermite scales). Our result (29 December 2026) came later; the Lean file here is a formalisation of this known result. It is not counted as solved here.

Date: 29 December 2026 (19:28 UTC)

Problem 284 (`whole`, `math.PR`, Sig 5/5): `hashemi-finite-free-stam-spectrum`.
Source: Baran Hashemi (2026), in `arXiv:2604.11922v2` (`math.PR`, 15 May 2026), Conjecture 4.1 and Remark 4.2, p. 8.

- Full proof of both Conjecture 4.1 and Remark 4.2 for all integers `n >= 2` (in particular all `n >= 3`).
- Proves that the Jacobian `E_n` of the finite free additive convolution root map at the normalized probabilists' Hermite roots is symmetric positive definite, with explicit orthonormal eigenbasis `(e_k)_i = sqrt(n!/m!) He_m(h_i) / He_n'(h_i)` (`m = n - 1 - k`, `e_0 = (1/sqrt(n)) 1`) and eigenvalues `2^{-k/2}` for `k = 0, 1, ..., n-1`.
- On `W = 1^perp = Span{e_1, ..., e_{n-1}}`, both eigenvalues and singular values of `E_n|_W` are exactly `{2^{-k/2} : k = 1, ..., n-1}`, independent of `n`.
- Proof ingredients: scale invariance to monic probabilists' Hermite polynomials `He_n`, `(f boxplus_n He_n)(x) = exp(-D^2/2) f(x)`, `exp(-D^2/2) He_m(x) = 2^{m/2} He_m(x/sqrt(2))`, implicit differentiation with Lagrange interpolation, and exact `n`-point Gauss-Hermite quadrature.
- Unconditionally establishes Corollaries 4.4 (full SVD of `J_{boxplus_n}|_V`), 4.5 (local stability constant `1/2`), and 4.8 (linearized finite free CLT rate `1/sqrt(2)`).
- Separate open problems: the subcritical `p`-Stam conjectures for `p in (1, 2)` (Conjectures 5.1, 5.2, and 6.2).
- Verification: independently audited in `swarm6/gate/hashemi-stam/GATE.md` (verdict `PASS`, 29 December 2026) and recorded in `verification/ledger/` as `V-11331`. Exact `fractions.Fraction` polynomial identities and 130-digit `mpmath` matrix checks verified for `n = 2..10` to `10^{-130}`. No Lean 4 formalisation yet.
- Counts: 270 solved open problems (193 in full, 77 in part).

Links:
- [Problem 284 page](https://sebthedoc.github.io/the-price-of-being-right/solved/hashemi-finite-free-stam-spectrum.html)
- [PROOF.md](../proofs/open-problems-solved/hashemi-finite-free-stam-spectrum/PROOF.md)
- [README.md](../proofs/open-problems-solved/hashemi-finite-free-stam-spectrum/README.md)
