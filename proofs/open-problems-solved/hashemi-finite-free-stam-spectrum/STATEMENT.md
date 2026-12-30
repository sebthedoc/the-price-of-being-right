# hashemi-stam-spectrum: what is formalised in Lean 4

File: `Hashemi.lean` (only `import Mathlib`; Lean/Mathlib v4.36.0). Headline theorem: `Hashemi.hashemi_conj41_rem42`.

**Coverage.** The whole claim is formalised: Conjecture 4.1 and Remark 4.2 of arXiv:2604.11922v2 for all n >= 2,
including the existence of the smooth root branch, the Jacobian (15), the Hermite eigenbasis and the singular values.
No error was found in the proof or in the claim. Compared with the arXiv v2 PDF by an independent gate, no difference in the conjecture, the remark or (4), (15).

## Definitions (verbatim)

```lean
/-- Monic probabilists' Hermite polynomial `He_n` over `ℝ`. -/
def he (n : ℕ) : ℝ[X] := (hermite n).map (Int.castRingHom ℝ)

/-- `a_i` in `f(x) = ∑ (-1)^i a_i x^(n-i)`. -/
def aCoef (n : ℕ) (f : ℝ[X]) (i : ℕ) : ℝ := (-1) ^ i * f.coeff (n - i)

/-- `c_k = ∑_{i+j=k} (n-i)!(n-j)!/(n!(n-k)!) a_i b_j`. -/
def cCoef (n : ℕ) (f g : ℝ[X]) (k : ℕ) : ℝ :=
  ∑ i ∈ range (k + 1),
    (((n - i)! : ℝ) * ((n - (k - i))! : ℝ)) / ((n ! : ℝ) * ((n - k)! : ℝ))
      * aCoef n f i * aCoef n g (k - i)

/-- The finite free additive convolution `f ⊞_n g = ∑ (-1)^k c_k x^(n-k)`. -/
def conv (n : ℕ) (f g : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ range (n + 1), C ((-1) ^ k * cCoef n f g k) * X ^ (n - k)

/-- `f_α(x) = ∏ (x - α_j)`. -/
def fpoly {n : ℕ} (α : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (α i))

/-- `Ω` is a root map of `⊞_n` near `p0`: for all `(α,β)` near `p0`, `Ω (α,β)` is the strictly
increasing list of the roots of `f_α ⊞_n f_β`. -/
def IsRootMapNear {n : ℕ} (Ω : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ))
    (p0 : (Fin n → ℝ) × (Fin n → ℝ)) : Prop :=
  ∀ᶠ p in 𝓝 p0, StrictMono (Ω p) ∧ conv n (fpoly p.1) (fpoly p.2) = fpoly (Ω p)

/-- Equation (15): the Jacobian matrix `∂Ω(·, h)/∂α` at `α = h`. -/
def jacobianE {n : ℕ} (Ω : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ)) (h : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (fun α => Ω (α, h)) h).toLinearMap

/-- `(e_k)_i = sqrt(n!/m!) He_m(h_i) / He_n'(h_i)` with `m = n-1-k`. -/
def evec (n : ℕ) (h : Fin n → ℝ) (k : Fin n) : Fin n → ℝ := fun i =>
  Real.sqrt ((n ! : ℝ) / ((n - 1 - (k : ℕ))! : ℝ)) * (he (n - 1 - (k : ℕ))).eval (h i)
    / (derivative (he n)).eval (h i)

/-- The eigenvalue `2^(-k/2)`. -/
def lam (k : ℕ) : ℝ := (2 : ℝ) ^ (-(k : ℝ) / 2)

/-- The matrix with columns `e_k`. -/
def Umat (n : ℕ) (h : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k => evec n h k i

/-- The closed form `∑ 2^(-k/2) e_k e_kᵀ`. -/
def Emat (n : ℕ) (h : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Umat n h * diagonal (fun k : Fin n => lam k) * (Umat n h)ᵀ

/-- `1^⊥` inside Euclidean `ℝ^n`. -/
def Wsp (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (ℝ ∙ (WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ))))ᗮ
```

## Headline theorem (verbatim)

```lean
/-- **Conjecture 4.1 and Remark 4.2** of arXiv:2604.11922v2, all `n ≥ 2`. -/
theorem hashemi_conj41_rem42 (n : ℕ) (hn : 2 ≤ n) :
    ∃ h : Fin n → ℝ,
      -- `h` is the sorted root vector of `He_n`
      StrictMono h ∧ he n = fpoly h ∧
      -- its variance-one normalisation
      (∑ i, (Real.sqrt ((n : ℝ) - 1))⁻¹ * h i = 0 ∧
        (∑ i, ((Real.sqrt ((n : ℝ) - 1))⁻¹ * h i) ^ 2) / n = 1) ∧
      -- eq. (15), for every positive normalisation `c`
      (∀ c : ℝ, 0 < c →
        (∃ Ω : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ),
          ContDiffAt ℝ ∞ Ω (c • h, c • h) ∧ IsRootMapNear Ω (c • h, c • h)) ∧
        ∀ Ω : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ), IsRootMapNear Ω (c • h, c • h) →
          DifferentiableAt ℝ (fun α => Ω (α, c • h)) (c • h) ∧
            jacobianE Ω (c • h) = Emat n h) ∧
      -- Remark 4.2
      (Emat n h).IsSymm ∧ (Emat n h).PosDef ∧
      -- the explicit Hermite eigenbasis
      (∀ k l : Fin n, evec n h k ⬝ᵥ evec n h l = if k = l then 1 else 0) ∧
      (∀ i, evec n h ⟨0, by omega⟩ i = 1 / Real.sqrt n) ∧
      (∀ k : Fin n, Emat n h *ᵥ evec n h k = (2 : ℝ) ^ (-(k : ℝ) / 2) • evec n h k) ∧
      -- value 1 on span(1)
      Emat n h *ᵥ (fun _ => 1) = (fun _ => 1) ∧
      -- Conjecture 4.1: singular values on 1^⊥
      (∃ hW : ∀ u ∈ Wsp n, Matrix.toEuclideanLin (Emat n h) u ∈ Wsp n,
        (∀ i < n - 1, ((Matrix.toEuclideanLin (Emat n h)).restrict hW).singularValues i
            = (2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ) / 2)) ∧
        (∀ i, n - 1 ≤ i →
          ((Matrix.toEuclideanLin (Emat n h)).restrict hW).singularValues i = 0))
```

## Mapping to the claim

| Claim | Lean |
|---|---|
| finite free additive convolution, coefficient formula (4) | `aCoef`, `cCoef`, `conv` |
| h = sorted roots of He_n (He_n = Mathlib `Polynomial.hermite n` over ℝ) | `StrictMono h ∧ he n = fpoly h` |
| normalised to mean 0, variance 1 | the two equations for `(√(n-1))⁻¹ * h i`; the Jacobian clause holds for every `c > 0`, so in particular for this `c` |
| root map Ω on sorted root vectors | `IsRootMapNear`; existence of a C^∞ one near (ch,ch) is proved (implicit function theorem) |
| eq. (15), E_n = ∂Ω(·,h)/∂α at h | `jacobianE Ω (c • h) = Emat n h`, for **every** `Ω` that is a root map near (ch,ch), with differentiability proved |
| Remark 4.2, E_n symmetric (and positive definite) | `(Emat n h).IsSymm`, `(Emat n h).PosDef` |
| eigenbasis (e_k)_i = sqrt(n!/m!) He_m(h_i)/He_n'(h_i), m = n-1-k | `evec`; orthonormality, `e_0 = 1/√n`, `E e_k = 2^(-k/2) e_k` |
| singular value 1 on span(1) | `Emat n h *ᵥ 1 = 1` |
| Conj. 4.1: singular values on 1^⊥ are 2^(-k/2), k=1..n-1 | `W` is invariant; Mathlib `LinearMap.singularValues` of the restriction: index i < n-1 gives 2^(-(i+1)/2), all later indices 0 |

Note: `h` in `evec` and `Emat` is the unnormalised He_n root vector (as in PROOF.md). `E_n` itself does not depend on
the normalisation, which is what the `∀ c > 0` clause says.

Also proved: `singular_values_on_W` (orthonormal basis of `W` made of e_1..e_(n-1), eigenvalue `lam k` = 2^(-k/2)),
`Emat_apply` (entrywise spectral decomposition), `conv_he` (f ⊞ He_n = exp(-D²/2) f), `eval_Top_he`.

Non-vacuity: `exists_roots` and `exists_rootMap` show all hypotheses are satisfiable for every n. Two `example`s at
n = 2 give the roots (-1, 1) and the explicit non-scalar matrix `Emat 2 ![-1,1]`.

## Where the Lean proof differs from PROOF.md

- Real, simple roots of He_n: proved from the symmetric tridiagonal (Jacobi) matrix (`exists_roots`).
- Orthonormality: Christoffel–Darboux identity instead of Gauss–Hermite quadrature.
- f ⊞ He_n = exp(-D²/2) f: coefficients written as He_j(0)/j!; the action on He_m is proved by the three-term recurrence
  instead of the generating function.
- The derivative is computed along lines t ↦ h + t v.

## Not formalised

- The permutation-average definition (3) and its equivalence with (4) (the Lean convolution is (4)).
- Nonnegativity of the entries of E_n (row and column sums 1 follow from E 1 = 1 and symmetry; nonnegativity is not proved).
- The trace limit sqrt(2) + 1 after Remark 4.2, and Remarks 4.3, 4.6, 4.9.
- Corollaries 4.4, 4.5, 4.8 of the paper (these rest on the paper argument, not on this Lean proof), and equation (16) (derivative in β).
- Proposition 5.5 / the score-vector consistency check of PROOF.md.
- Conjectures 5.1, 5.2, 6.2 (open; not claimed by the package).
- `verify_spectrum.py` (numerical check, not part of the proof).
