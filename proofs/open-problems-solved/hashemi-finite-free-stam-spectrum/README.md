> Priority note (30 December 2026). Answered earlier by others: B. Hashemi and Hyun, "When Finite Free Curves Split", arXiv:2609.10367v1 (9 September 2026), Theorem A.1, prove the conjecture and the remark on paper, in a more general form (unequal Hermite scales). Our result (29 December 2026) came later; the Lean file here is a formalisation of this known result. It is not counted as solved here.

# hashemi-finite-free-stam-spectrum (Problem 284, whole)

Source: Baran Hashemi, "Spectral Structure in Finite Free Information Inequalities and p-Stam Phase Transitions", `arXiv:2604.11922v2` (`math.PR`, 15 May 2026), Conjecture 4.1 and Remark 4.2, p. 8.

Status: answered earlier by others, not counted as solved (`math.PR`, Sig 5/5, Edition `v53.220`, Lean 4 added 30 December 2026). Conjecture 4.1 and Remark 4.2 (symmetry of E_n) of arXiv:2604.11922v2 are formally proved in Lean 4 / Mathlib v4.36.0 for every n >= 2, with the convolution defined by the coefficient formula (4) and E_n by equation (15); the proof uses only the axioms propext, Classical.choice and Quot.sound. Gate verdict: PASS with repairs to `STATEMENT.md` wording only (30 December 2026); `Hashemi.lean` accepted unchanged. Paper proof audited earlier in `swarm6/gate/hashemi-stam/GATE.md` (verdict `PASS`, 29 December 2026; ledger `V-11331`).

Summary:
- Proves Conjecture 4.1 and Remark 4.2 for all integers `n >= 2` (in particular all `n >= 3`): the Jacobian `E_n` of the finite free additive convolution root map at the normalized probabilists' Hermite roots is symmetric positive definite, with orthonormal eigenbasis `(e_k)_i = sqrt(n!/m!) He_m(h_i) / He_n'(h_i)` (`m = n - 1 - k`, `e_0 = (1/sqrt(n)) 1`) and exact eigenvalues `2^{-k/2}` for `k = 0, 1, ..., n-1`.
- On `W = 1^perp = Span{e_1, ..., e_{n-1}}`, both the eigenvalues and the singular values of `E_n|_W` are exactly `{2^{-k/2} : k = 1, ..., n-1}`, independent of `n`.
- Proof steps: scale invariance to monic probabilists' Hermite polynomials `He_n`, differential operator identity `(f boxplus_n He_n)(x) = exp(-D^2/2) f(x)`, generating-function identity `exp(-D^2/2) He_m(x) = 2^{m/2} He_m(x/sqrt(2))`, implicit differentiation with Lagrange interpolation, and exact `n`-point Gauss-Hermite quadrature.
- Corollaries 4.4 (full SVD of `J_{boxplus_n}|_V`), 4.5 (local stability constant `1/2`), and 4.8 (linearized finite free CLT rate `1/sqrt(2)`) rest on the paper argument, not on the Lean proof.
- Not formalised in Lean: definition (3) and its equivalence with (4), nonnegativity of the entries of `E_n`, the trace limit `sqrt(2) + 1` after Remark 4.2, Remarks 4.3, 4.6, 4.9, equation (16), Corollaries 4.4, 4.5, 4.8, and anything in Sections 5 and 6.
- Independently verified to `10^{-130}` in 130-digit `mpmath` (plus exact `fractions.Fraction` polynomial identities) for `n = 2..10`.
- Separate open problems: the subcritical `p`-Stam conjectures for `p in (1, 2)` (Conjectures 5.1, 5.2, and 6.2).

Files:
- `Hashemi.lean`: Lean 4 / Mathlib v4.36.0 formalisation of Conjecture 4.1 and Remark 4.2 (`Hashemi.hashemi_conj41_rem42`; sha256 `92adefefb1bb1ca2d2bce80b1a3a03ec7212800273163755b12fcf45374225eb`).
- `STATEMENT.md`: verbatim Lean definitions, headline theorem, mapping to the paper, and what is not formalised (with the two gate wording repairs applied).
- `PROOF.md`: complete elementary proof of Conjecture 4.1 and Remark 4.2 and audit against `arXiv:2604.11922v2`.

Companion package: [github.com/sebthedoc/hashemi-stam-spectrum](https://github.com/sebthedoc/hashemi-stam-spectrum) (Zenodo DOI [10.5281/zenodo.25800869](https://doi.org/10.5281/zenodo.25800869)).
