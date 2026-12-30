> Priority note (30 December 2026). Answered earlier by others: B. Hashemi and Hyun, "When Finite Free Curves Split", arXiv:2609.10367v1 (9 September 2026), Theorem A.1, prove the conjecture and the remark on paper, in a more general form (unequal Hermite scales). Our result (29 December 2026) came later; the Lean file here is a formalisation of this known result. It is not counted as solved here.

# Proof of Conjecture 4.1 and Remark 4.2 in Hashemi (arXiv:2604.11922v2)

Date: 29 December 2026
Source paper: Baran Hashemi, "Spectral Structure in Finite Free Information Inequalities and p-Stam Phase Transitions", `arXiv:2604.11922v2` (submitted 13 April 2026, updated 15 May 2026), category `math.PR`.

## Verdict

Conjecture 4.1 and Remark 4.2 are both true for all integers n >= 2 (in particular all n >= 3). The proof below is elementary, exact, and self-contained. It explicitly constructs an orthonormal eigenbasis of E_n in R^n consisting of scaled probabilists' Hermite polynomials evaluated at the Hermite roots and divided by He_n', with exact eigenvalues 2^{-k/2} for k = 0, 1, ..., n-1. As a consequence, E_n is symmetric and positive definite, its restriction to W = 1^perp has both eigenvalues and singular values {2^{-k/2} : k = 1, ..., n-1}, and Corollaries 4.4, 4.5, and 4.8 of the paper hold unconditionally.

The related subcritical p-Stam conjectures for p in (1, 2) (Conjectures 5.1, 5.2, and 6.2) are separate open problems and were not proved here.

## Status Check (through 29 December 2026)

Web searches for `2604.11922`, `Spectral Structure in Finite Free Information Inequalities`, `Geometric spectrum of E_n`, and `finite free p-Stam` returned only `arXiv:2604.11922v2` (updated 15 May 2026), with no published proof, counterexample, or follow-up resolving Conjecture 4.1. Section 4.1 and Appendix A.1 of `arXiv:2604.11922v2` contain only numerical evidence for n in {10, 20, ..., 90}.

## Verbatim Statement and Definitions

From Section 4.1, p. 8 of `arXiv:2604.11922v2`:

> Conjecture 4.1 (Geometric spectrum of E_n). Let n >= 3 and let E_n be defined by (15). The singular values of E_n on W = 1^\perp are
> spec(E_n | W) = { 2^{-k/2} : k = 1, . . . , n - 1 },
> independent of n, with singular value 1 on Span(1).

> Remark 4.2 (Symmetry of E_n). Numerically, E_n appears to be symmetric, meaning its eigenvalues coincide with its singular values. The argument via equation (16) establishes only that \partial_\alpha \Omega = \partial_\beta \Omega at the diagonal, which implies that both first-order partial Jacobians agree, but does not by itself imply that E_n is a symmetric matrix. We therefore conjecture symmetry as a separate numerical observation: across all audited degrees, ||E_n - E_n^T||_F / ||E_n||_F < 10^{-10}.

From Section 1.1 (p. 2), Section 2.2 (p. 4), and Section 4.1 (p. 7):

- For monic degree-n polynomials f(x) = sum_{k=0}^n (-1)^k a_k x^{n-k} and g(x) = sum_{k=0}^n (-1)^k b_k x^{n-k} with a_0 = b_0 = 1, the finite free additive convolution is (f \boxplus_n g)(x) = sum_{k=0}^n (-1)^k c_k x^{n-k} where
  c_k = sum_{i+j=k} ((n-i)!(n-j)! / (n!(n-k)!)) a_i b_j,  k = 0, ..., n.
- Let h^{(n)} in R^n be the sorted roots of the degree-n monic probabilists' Hermite polynomial He_n(x), normalized to mean 0 and variance 1.
- The root map \Omega_{\boxplus_n} : (\alpha, \beta) |-> \gamma sends the sorted root vectors of f_\alpha(x) = prod_{j=1}^n (x - \alpha_j) and g_\beta(x) = prod_{j=1}^n (x - \beta_j) to the sorted root vector of f_\alpha \boxplus_n g_\beta.
- Equation (15) defines E_n := (\partial \Omega_{\boxplus_n}(\cdot, h) / \partial \alpha)|_{\alpha = h} in R^{n \times n}.
- W := 1^\perp = { u in R^n : u^T 1 = 0 }.

## Proof

Theorem. Let n >= 2, and let h_1 < ... < h_n be the simple real roots of the monic probabilists' Hermite polynomial He_n(x). Let E_n be defined by (15). Define, for k = 0, 1, ..., n-1 and m = n - 1 - k, the vectors e_k in R^n with coordinates

  (e_k)_i = sqrt(n! / m!) * He_m(h_i) / He_n'(h_i),    i = 1, ..., n.

Then:
1. {e_0, e_1, ..., e_{n-1}} is an orthonormal basis of R^n, with e_0 = (1/sqrt(n)) 1.
2. E_n e_k = 2^{-k/2} e_k for every k = 0, 1, ..., n-1.
3. Consequently, E_n is symmetric positive definite with spectral decomposition
   (E_n)_{ij} = sum_{m=0}^{n-1} 2^{-(n-1-m)/2} * (n! / m!) * (He_m(h_i) He_m(h_j)) / (He_n'(h_i) He_n'(h_j)).
4. On W = 1^\perp = Span{e_1, ..., e_{n-1}}, the eigenvalues and singular values of E_n|_W are both exactly {2^{-k/2} : k = 1, ..., n-1}, independent of n.

Proof of (1) to (4).

Step 1: Scale invariance.
By the coefficient formula for \boxplus_n, if c > 0 then (f_{c\alpha} \boxplus_n g_{c\beta})(x) = c^n (f_\alpha \boxplus_n g_\beta)(x/c), so \Omega_{\boxplus_n}(c\alpha, c\beta) = c \Omega_{\boxplus_n}(\alpha, \beta). Differentiating with respect to \alpha at (c h, c h) cancels the factor c. Hence E_n is independent of the variance normalization of the Hermite roots (and He_n already has mean 0 for all n >= 2 since its x^{n-1} coefficient is 0), and we may take h = (h_1, ..., h_n)^T to be the roots of the standard monic probabilists' Hermite polynomial

  He_n(x) = sum_{s=0}^{floor(n/2)} (n! / (s! (n - 2s)!)) (-1/2)^s x^{n - 2s}.

Since the polynomials {He_m}_{m >= 0} are orthogonal on R with respect to the standard Gaussian density d\mu(x) = (2\pi)^{-1/2} e^{-x^2/2} dx with squared norms int He_m(x) He_\ell(x) d\mu(x) = m! \delta_{m\ell}, the roots h_1 < ... < h_n of He_n are real and simple, so He_n'(h_i) != 0 for all i.

Step 2: Differential operator form of convolution with He_n.
Write f(x) = sum_{i=0}^n (-1)^i a_i x^{n-i} and He_n(x) = sum_{j=0}^n (-1)^j b_j x^{n-j}. Reindexing the coefficient formula by j = k - i gives

  (f \boxplus_n He_n)(x) = sum_{j=0}^n (-1)^j ((n-j)! / n!) b_j sum_{i=0}^{n-j} (-1)^i a_i ((n-i)! / (n-i-j)!) x^{n-i-j}
                         = sum_{j=0}^n (-1)^j ((n-j)! / n!) b_j f^{(j)}(x).

Because the formula is linear in (a_0, ..., a_n), it holds for all polynomials f of degree at most n (including non-monic polynomials of degree at most n-1, which is used in Step 4). For He_n, b_{2s+1} = 0 and b_{2s} = (n! / (s! (n-2s)!)) (-1/2)^s. Substituting gives, for every polynomial f of degree at most n,

  (f \boxplus_n He_n)(x) = sum_{s=0}^{floor(n/2)} ((-1/2)^s / s!) f^{(2s)}(x) = (exp(-D^2 / 2) f)(x),

where D = d/dx and exp(-D^2 / 2) denotes the finite differential operator truncated at order n (which is exact on all polynomials of degree at most n).

Step 3: Action of exp(-D^2 / 2) on Hermite polynomials.
From the exponential generating function exp(xt - t^2/2) = sum_{m >= 0} He_m(x) t^m / m!, applying exp(-D^2 / 2) with respect to x multiplies exp(xt) by exp(-t^2/2), yielding

  exp(-D^2 / 2) exp(xt - t^2/2) = exp(xt - t^2) = exp((x / sqrt(2))(sqrt(2) t) - (sqrt(2) t)^2 / 2)
                                = sum_{m >= 0} 2^{m/2} He_m(x / sqrt(2)) t^m / m!.

Comparing coefficients of t^m / m! gives, for every integer m >= 0,

  (exp(-D^2 / 2) He_m)(x) = 2^{m/2} He_m(x / sqrt(2)).

(As a finite polynomial identity, this holds because D^{2s} He_m = 0 for 2s > m.)

In particular, setting m = n shows that P(x) := (He_n \boxplus_n He_n)(x) = 2^{n/2} He_n(x / sqrt(2)), so the roots of P are \gamma_i = sqrt(2) h_i (order preserved since sqrt(2) > 0) and

  P'(\gamma_i) = 2^{(n-1)/2} He_n'(h_i) != 0,    i = 1, ..., n.

Step 4: Implicit differentiation and eigenrelation.
Define F(\alpha, x) := (f_\alpha \boxplus_n He_n)(x) = (exp(-D^2 / 2) f_\alpha)(x). Differentiating the identity F(\alpha, \gamma_i(\alpha)) = 0 in a direction u in R^n at \alpha = h gives

  P'(\gamma_i) (E_n u)_i + (D_\alpha F(h, \gamma_i))[u] = 0.

Because exp(-D^2 / 2) is linear in the polynomial coefficients and independent of \alpha, it commutes with D_\alpha. Differentiating f_\alpha(x) = prod_{j=1}^n (x - \alpha_j) at \alpha = h in direction u yields

  (D_\alpha f_\alpha(x))|_{\alpha = h}[u] = - sum_{j=1}^n u_j prod_{\ell != j} (x - h_\ell) = - He_n(x) sum_{j=1}^n u_j / (x - h_j).

Now take u = v^{(m)} with v^{(m)}_j := He_m(h_j) / He_n'(h_j) for any m in {0, 1, ..., n-1}. Since deg(He_m) = m <= n-1, Lagrange interpolation at the n distinct roots h_1, ..., h_n of He_n gives

  He_m(x) = sum_{j=1}^n He_m(h_j) (He_n(x) / (He_n'(h_j)(x - h_j))) = He_n(x) sum_{j=1}^n v^{(m)}_j / (x - h_j).

Hence (D_\alpha f_\alpha(x))|_{\alpha = h}[v^{(m)}] = -He_m(x). Applying Step 3 gives

  (D_\alpha F(h, x))[v^{(m)}] = - (exp(-D^2 / 2) He_m)(x) = - 2^{m/2} He_m(x / sqrt(2)).

Evaluating at x = \gamma_i = sqrt(2) h_i and dividing by P'(\gamma_i) = 2^{(n-1)/2} He_n'(h_i) yields

  (E_n v^{(m)})_i = 2^{m/2} He_m(h_i) / (2^{(n-1)/2} He_n'(h_i)) = 2^{-(n-1-m)/2} v^{(m)}_i.

Setting k = n - 1 - m gives E_n e_k = 2^{-k/2} e_k for every k = 0, 1, ..., n-1.

Step 5: Orthonormality, symmetry, and spectrum.
The Gauss-Hermite quadrature weights at the roots h_1, ..., h_n of the monic orthogonal polynomial He_n satisfy

  w_i = ||He_{n-1}||^2 / (He_n'(h_i) He_{n-1}(h_i)) = (n-1)! / (n He_{n-1}(h_i)^2) = n! / (He_n'(h_i))^2,

using the Appell identity He_n'(x) = n He_{n-1}(x). For any m, \ell in {0, 1, ..., n-1}, the product He_m(x) He_\ell(x) has degree at most 2n - 2 <= 2n - 1, so Gauss-Hermite quadrature is exact:

  (v^{(m)})^T v^{(\ell)} = sum_{i=1}^n (He_m(h_i) He_\ell(h_i)) / (He_n'(h_i))^2
                         = (1 / n!) sum_{i=1}^n w_i He_m(h_i) He_\ell(h_i)
                         = (1 / n!) int He_m(x) He_\ell(x) d\mu(x)
                         = (m! / n!) \delta_{m\ell}.

Rescaling by sqrt(n! / m!) shows that {e_0, e_1, ..., e_{n-1}} is an orthonormal basis of R^n. For k = 0 (m = n-1), using He_n'(h_i) = n He_{n-1}(h_i) gives

  (e_0)_i = sqrt(n) * He_{n-1}(h_i) / (n He_{n-1}(h_i)) = 1 / sqrt(n),

so e_0 = (1/sqrt(n)) 1 and W = 1^\perp = Span{e_1, ..., e_{n-1}}. Since E_n is diagonal in an orthonormal basis with strictly positive eigenvalues 2^{-k/2} (k = 0, ..., n-1), E_n is symmetric positive definite, its spectral decomposition is the formula in (3), and on W = 1^\perp both its eigenvalues and its singular values are {2^{-k/2} : k = 1, ..., n-1}. QED.

## Additional Consistency Checks and Consequences

1. Independent computational verification: During gate audit, an independent Python script using `fractions.Fraction` and 130-digit `mpmath` (`mp.mp.dps = 130`) constructed E_n directly from the coefficient formula (4) and implicit differentiation (without using exp(-D^2/2) to build E_n). For all n = 2..10:
   - Exact rational polynomial identities (`x^d \boxplus_n He_n = exp(-D^2 / 2) x^d` for d = 0..n and `exp(-D^2 / 2) He_m(x) = 2^{m/2} He_m(x/sqrt(2))` for m = 0..n): PASS.
   - `max|Q^T Q - I| = 2.93e-130`
   - `max|E_n - E_n^T| = 1.92e-130`
   - `max|Q^T E_n Q - diag(2^{-k/2})| = 2.70e-130`
   - `max|e_0 - (1/sqrt(n)) 1| = 1.01e-130`
2. Score vector check: Using He_n'' - x He_n' + n He_n = 0, the score vector satisfies s_n(h)_i = He_n''(h_i) / (2 He_n'(h_i)) = h_i / 2. By the three-term recurrence He_n(x) = x He_{n-1}(x) - (n-1) He_{n-2}(x), at any root h_i we have He_{n-2}(h_i) / He_n'(h_i) = h_i / (n(n-1)), so e_1 is proportional to h and s_n(h) lies in Span{e_1}. Thus E_n s_n(h) = 2^{-1/2} s_n(h) = s_n(sqrt(2) h), matching Proposition 5.5 of the paper.
3. Unconditional corollaries: With Conjecture 4.1 and Remark 4.2 proved, Corollaries 4.4 (full SVD of J_{\boxplus_n}|_V), 4.5 (uniform local stability constant 1/2 on the orthogonal complement of the scaling mode), and 4.8 (linearized finite free CLT rate 1/sqrt(2)) all hold unconditionally for all n >= 2.

## What Remains Open

- The subcritical p-Stam conjectures for p in (1, 2) (Conjectures 5.1, 5.2, and 6.2) are separate open problems.
- Formalization of the proof above in Lean 4 (all ingredients are standard: polynomial derivatives, generating function of Hermite polynomials, Lagrange interpolation, and Gauss-Hermite quadrature).
