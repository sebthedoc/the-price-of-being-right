# hashemi-finite-free-stam-spectrum (Problem 284, whole)

Source: Baran Hashemi, "Spectral Structure in Finite Free Information Inequalities and p-Stam Phase Transitions", `arXiv:2604.11922v2` (`math.PR`, 15 May 2026), Conjecture 4.1 and Remark 4.2, p. 8.

Status: solved in full (`math.PR`, Sig 5/5, Edition `v53.220`). Independently audited in `swarm6/gate/hashemi-stam/GATE.md` (verdict `PASS`, 29 December 2026) and recorded in `verification/ledger/` as `V-11331`. No Lean 4 formalisation yet.

Summary:
- Proves Conjecture 4.1 and Remark 4.2 for all integers `n >= 2` (in particular all `n >= 3`): the Jacobian `E_n` of the finite free additive convolution root map at the normalized probabilists' Hermite roots is symmetric positive definite, with orthonormal eigenbasis `(e_k)_i = sqrt(n!/m!) He_m(h_i) / He_n'(h_i)` (`m = n - 1 - k`, `e_0 = (1/sqrt(n)) 1`) and exact eigenvalues `2^{-k/2}` for `k = 0, 1, ..., n-1`.
- On `W = 1^perp = Span{e_1, ..., e_{n-1}}`, both the eigenvalues and the singular values of `E_n|_W` are exactly `{2^{-k/2} : k = 1, ..., n-1}`, independent of `n`.
- Proof steps: scale invariance to monic probabilists' Hermite polynomials `He_n`, differential operator identity `(f boxplus_n He_n)(x) = exp(-D^2/2) f(x)`, generating-function identity `exp(-D^2/2) He_m(x) = 2^{m/2} He_m(x/sqrt(2))`, implicit differentiation with Lagrange interpolation, and exact `n`-point Gauss-Hermite quadrature.
- Unconditionally establishes Corollaries 4.4 (full SVD of `J_{boxplus_n}|_V`), 4.5 (local stability constant `1/2`), and 4.8 (linearized finite free CLT rate `1/sqrt(2)`).
- Independently verified to `10^{-130}` in 130-digit `mpmath` (plus exact `fractions.Fraction` polynomial identities) for `n = 2..10`.
- Separate open problems: the subcritical `p`-Stam conjectures for `p in (1, 2)` (Conjectures 5.1, 5.2, and 6.2).

Files:
- `PROOF.md`: complete elementary proof of Conjecture 4.1 and Remark 4.2 and audit against `arXiv:2604.11922v2`.

Companion package: [github.com/sebthedoc/hashemi-stam-spectrum](https://github.com/sebthedoc/hashemi-stam-spectrum) (Zenodo DOI [10.5281/zenodo.25767738](https://doi.org/10.5281/zenodo.25767738)).
