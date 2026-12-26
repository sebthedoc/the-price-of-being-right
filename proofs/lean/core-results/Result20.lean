import Mathlib

/-!
# Result 20: Two causes, each too weak to keep a price wrong, can do it together

Upgraded formalization for Lean 4.36 / Mathlib (self-contained single file).

NOTE: Upgraded on M1PRO16 without a local Lean installation.
Awaits compilation and verification via `M4 lean_slot.sh`.

Source:
  * `result-20-two-causes-harmless-apart.txt` / `.html`
  * Theorem 4.1 (`h:thm:turns`), eqs. (`h:eq:F`), (`h:eq:V`), (`h:eq:char`),
    (`h:eq:least`), (`h:eq:average`), Proposition (`h:prop:q`)

Mathematical summary:
  For the linear delay-differential system
    `F' = -a * F + b * e`,  `V' = κ * e(t - ℓ) - ω * V`,  `e = F - V`
  with `a, ω, κ > 0`, `b ≥ 0`, `n = b / a`, `r = κ / ω`:
  the characteristic equation is
    `D(s, ℓ) = (s + a - b) * (s + ω) + κ * (s + a) * exp (-(s * ℓ)) = 0`.

  What is proved completely inside this file (no axioms beyond Lean/Mathlib):
  1. Exact equivalence between the exponential-mode system, `D(s, ℓ) = 0`,
     and the divided form `1 - n*a/(s+a) = -κ*exp(-s*ℓ)/(s+ω)`.
  2. Part (a) (global delay-independent stability): if `n + r ≤ 1`, then for
     every delay `ℓ ≥ 0` and every `s : ℂ` with `0 ≤ s.re`, `D(s, ℓ) ≠ 0`
     (hence every characteristic root satisfies `s.re < 0`).
  3. Zero-delay prompt-supply stability: if `b < a + ω + κ` (automatic when
     `n < 1`) and `n < 1 + r`, then every root at `ℓ = 0` has `s.re < 0`.
  4. Imaginary-axis crossing equation: `D(I * ν, ℓ) = 0` implies
     `P(ν^2) = 0` where `P(y) = y^2 + c1 * y + c0` with
     `c1 = (a - b)^2 + ω^2 - κ^2` and `c0 = a^2 * ω^2 * ((1 - n)^2 - r^2)`.
  5. Unique positive root and strict slope: whenever `1 < n + r` and
     `n < 1 + r`, `c0 < 0`, so `P` has a unique positive root
     `y = crossRoot p > 0`, and `P'(y) > 0`.
  6. Exact transversality algebra: at any characteristic root `s = I * ν`
     with `ν > 0`, the implicit-differentiation quotient
     `-(∂D/∂s) / (∂D/∂ℓ)` equals
     `1/(s*(s+a)) - 1/(s*(s+a-b)) - 1/(s*(s+ω)) - ℓ/s`,
     whose real part is `P'(ν^2) / ((ν^2 + (a-b)^2)*(ν^2 + ω^2)) > 0`.
  7. Phase equation (`h:eq:least`), conjugate symmetry, and existence of the
     LEAST positive critical delay `ℓ* > 0` such that
     `D(I * sqrt(crossRoot p), ℓ*) = 0` and `ℓ* ≤ ℓ'` for every `ℓ' > 0` and
     every `ν' : ℝ` with `D(I * ν', ℓ') = 0` (and `0 ≤ ℓ'` under `n < 1`).
  8. Algebraic extensions from Sections 1, 2, 6 (adaptive expectations
     equivalence `n = χ / (η + χ) < 1`, supply-elasticity asymmetry,
     value-trader rescaling) and concrete nonvacuous witnesses instantiating
     both Part (a) and Part (b) (including the paper's highlighted row
     `n = 0.9, r = 0.5` and row 2 `n = 0.7, r = 0.5` with exact `ν = 0.4`,
     now also instantiating `exists_unique_pos_crossRoot` and
     `harmless_apart_package`).

  External analytic input (not formalized in this deterministic/algebraic core):
  * Relating absence/presence of roots of `D(s, ℓ) = 0` with `s.re ≥ 0` to
    exponential decay/growth of general solutions of the linear DDE
    (classical Laplace-transform / spectral-abscissa theorem for retarded DDEs),
    and the global continuity / Hopf-branch tracking of roots as `ℓ` varies
    from `0` to `∞` (implicit function theorem + Rouché's theorem).
-/

namespace Result20

open Complex Real

/-! ## 1. Parameters and Characteristic Function -/

/-- Parameters of the linearized two-cause market delay system:
    `F' = -a F + b e`, `V' = κ e(t - ℓ) - ω V`, `e = F - V`. -/
structure Params where
  a : ℝ
  b : ℝ
  ω : ℝ
  κ : ℝ
  ha : 0 < a
  hb : 0 ≤ b
  hω : 0 < ω
  hκ : 0 < κ

namespace Params

/-- Successors per believer: `n = b / a`. -/
noncomputable def n (p : Params) : ℝ := p.b / p.a

/-- Long-run supply-to-demand elasticity ratio: `r = κ / ω`. -/
noncomputable def r (p : Params) : ℝ := p.κ / p.ω

lemma n_nonneg (p : Params) : 0 ≤ p.n :=
  div_nonneg p.hb p.ha.le

lemma r_pos (p : Params) : 0 < p.r :=
  div_pos p.hκ p.hω

lemma b_eq_n_mul_a (p : Params) : p.b = p.n * p.a := by
  unfold n
  exact (div_mul_cancel₀ p.b p.ha.ne').symm

lemma κ_eq_r_mul_ω (p : Params) : p.κ = p.r * p.ω := by
  unfold r
  exact (div_mul_cancel₀ p.κ p.hω.ne').symm

/-- Characteristic function `D(s, ℓ) = (s + a - b)(s + ω) + κ(s + a) e^{-sℓ}`. -/
noncomputable def charFun (p : Params) (ℓ : ℝ) (s : ℂ) : ℂ :=
  (s + ((p.a - p.b : ℝ) : ℂ)) * (s + (p.ω : ℂ)) +
    (p.κ : ℂ) * (s + (p.a : ℂ)) * Complex.exp (-(s * (ℓ : ℂ)))

/-- Predicate: `s` is a characteristic root at delivery delay `ℓ`. -/
def isCharRoot (p : Params) (ℓ : ℝ) (s : ℂ) : Prop :=
  p.charFun ℓ s = 0

/-- Exact equivalence between the exponential-mode equation
    `1 - (b/(s+a) - κ e^{-sℓ}/(s+ω)) = 0` and `charFun ℓ s = 0`. -/
theorem charFun_eq_from_mode (p : Params) (ℓ : ℝ) (s : ℂ)
    (ha_ne : s + (p.a : ℂ) ≠ 0) (hω_ne : s + (p.ω : ℂ) ≠ 0) :
    (1 - ((p.b : ℂ) / (s + (p.a : ℂ)) -
        (p.κ : ℂ) * Complex.exp (-(s * (ℓ : ℂ))) / (s + (p.ω : ℂ)))) *
      (s + (p.a : ℂ)) * (s + (p.ω : ℂ)) = p.charFun ℓ s := by
  unfold charFun
  push_cast
  field_simp [ha_ne, hω_ne]
  ring

/-- Divided form of the characteristic equation using `b = n * a`. -/
theorem charFun_divided (p : Params) (ℓ : ℝ) (s : ℂ)
    (ha_ne : s + (p.a : ℂ) ≠ 0) (hω_ne : s + (p.ω : ℂ) ≠ 0) :
    p.isCharRoot ℓ s ↔
      1 - ((p.n : ℂ) * (p.a : ℂ)) / (s + (p.a : ℂ)) =
        -((p.κ : ℂ) * Complex.exp (-(s * (ℓ : ℂ))) / (s + (p.ω : ℂ))) := by
  unfold isCharRoot charFun
  have hb_eq : (p.b : ℂ) = (p.n : ℂ) * (p.a : ℂ) := by
    exact_mod_cast p.b_eq_n_mul_a
  have hprod : (s + (p.a : ℂ)) * (s + (p.ω : ℂ)) ≠ 0 := mul_ne_zero ha_ne hω_ne
  constructor
  · intro h
    have h' : (1 - ((p.n : ℂ) * (p.a : ℂ)) / (s + (p.a : ℂ)) +
        ((p.κ : ℂ) * Complex.exp (-(s * (ℓ : ℂ))) / (s + (p.ω : ℂ)))) *
        ((s + (p.a : ℂ)) * (s + (p.ω : ℂ))) = 0 := by
      have : (1 - ((p.n : ℂ) * (p.a : ℂ)) / (s + (p.a : ℂ)) +
          ((p.κ : ℂ) * Complex.exp (-(s * (ℓ : ℂ))) / (s + (p.ω : ℂ)))) *
          ((s + (p.a : ℂ)) * (s + (p.ω : ℂ))) =
          (s + (((p.a - p.n * p.a : ℝ) : ℂ))) * (s + (p.ω : ℂ)) +
          (p.κ : ℂ) * (s + (p.a : ℂ)) * Complex.exp (-(s * (ℓ : ℂ))) := by
        push_cast
        field_simp [ha_ne, hω_ne]
        ring
      rw [this]
      simpa [p.b_eq_n_mul_a] using h
    have hzero : 1 - ((p.n : ℂ) * (p.a : ℂ)) / (s + (p.a : ℂ)) +
        ((p.κ : ℂ) * Complex.exp (-(s * (ℓ : ℂ))) / (s + (p.ω : ℂ))) = 0 :=
      (mul_eq_zero.mp h').resolve_right hprod
    linear_combination hzero
  · intro h
    have hzero : 1 - ((p.n : ℂ) * (p.a : ℂ)) / (s + (p.a : ℂ)) +
        ((p.κ : ℂ) * Complex.exp (-(s * (ℓ : ℂ))) / (s + (p.ω : ℂ))) = 0 := by
      linear_combination h
    have : (1 - ((p.n : ℂ) * (p.a : ℂ)) / (s + (p.a : ℂ)) +
        ((p.κ : ℂ) * Complex.exp (-(s * (ℓ : ℂ))) / (s + (p.ω : ℂ)))) *
        ((s + (p.a : ℂ)) * (s + (p.ω : ℂ))) = 0 := by
      rw [hzero, zero_mul]
    have hrew : (s + ((p.a - p.b : ℝ) : ℂ)) * (s + (p.ω : ℂ)) +
        (p.κ : ℂ) * (s + (p.a : ℂ)) * Complex.exp (-(s * (ℓ : ℂ))) =
        (1 - ((p.n : ℂ) * (p.a : ℂ)) / (s + (p.a : ℂ)) +
        ((p.κ : ℂ) * Complex.exp (-(s * (ℓ : ℂ))) / (s + (p.ω : ℂ)))) *
        ((s + (p.a : ℂ)) * (s + (p.ω : ℂ))) := by
      push_cast
      rw [hb_eq]
      field_simp [ha_ne, hω_ne]
      ring
    rw [hrew, this]

end Params

/-! ## 2. Elementary Complex Modulus Lemmas -/

private lemma add_real_ne_zero_of_re_nonneg {s : ℂ} {c : ℝ} (hc : 0 < c) (hs : 0 ≤ s.re) :
    s + (c : ℂ) ≠ 0 := by
  intro h
  have hre : (s + (c : ℂ)).re = 0 := by rw [h]; simp
  simp at hre
  linarith

private lemma real_le_norm_add_of_re_nonneg {s : ℂ} {c : ℝ} (hc : 0 < c) (hs : 0 ≤ s.re) :
    c ≤ ‖s + (c : ℂ)‖ := by
  rw [Complex.norm_def]
  apply Real.le_sqrt_of_sq_le
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
  nlinarith

private lemma real_lt_norm_add_of_re_nonneg_ne_zero {s : ℂ} {c : ℝ}
    (hc : 0 < c) (hs : 0 ≤ s.re) (hne : s ≠ 0) :
    c < ‖s + (c : ℂ)‖ := by
  rw [Complex.norm_def]
  apply Real.lt_sqrt_of_sq_lt
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
  have hre_or_im : 0 < s.re ∨ s.im ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    apply Complex.ext
    · simp only [Complex.zero_re]; linarith
    · simp only [Complex.zero_im]; exact h.2
  rcases hre_or_im with hre | him
  · nlinarith
  · have hpos : 0 < s.im * s.im := mul_self_pos.mpr him
    nlinarith

private lemma norm_exp_neg_mul_le_one {s : ℂ} {ℓ : ℝ} (hs : 0 ≤ s.re) (hℓ : 0 ≤ ℓ) :
    ‖Complex.exp (-(s * (ℓ : ℂ)))‖ ≤ 1 := by
  rw [Complex.norm_exp]
  apply Real.exp_le_one_iff.mpr
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]
  nlinarith

/-! ## 3. Part (a): Global Delay-Independent Stability (`n + r ≤ 1`) -/

/-- Value of the characteristic function at `s = 0`:
    `D(0, ℓ) = a ω (1 - n + r)`. -/
theorem charFun_at_zero (p : Params) (ℓ : ℝ) :
    p.charFun ℓ 0 = ((p.a * p.ω * (1 - p.n + p.r) : ℝ) : ℂ) := by
  unfold Params.charFun
  simp only [zero_add, zero_mul, neg_zero, Complex.exp_zero, mul_one]
  rw [p.b_eq_n_mul_a, p.κ_eq_r_mul_ω]
  push_cast
  ring

/-- `s = 0` is never a characteristic root when `n < 1 + r`. -/
theorem no_zero_root_of_n_lt_one_add_r (p : Params) (hdiff : p.n < 1 + p.r) (ℓ : ℝ) :
    ¬ p.isCharRoot ℓ 0 := by
  unfold Params.isCharRoot
  rw [charFun_at_zero]
  intro h
  have hreal : p.a * p.ω * (1 - p.n + p.r) = 0 := by
    exact_mod_cast h
  have hpos : 0 < p.a * p.ω * (1 - p.n + p.r) := by
    have : 0 < 1 - p.n + p.r := by linarith
    positivity [p.ha, p.hω]
  linarith

/-- **Result 20, Part (a) (Delay-independent stability).**
    If `n + r ≤ 1`, then for every delivery delay `ℓ ≥ 0`, no complex number `s`
    with `0 ≤ s.re` satisfies the characteristic equation `D(s, ℓ) = 0`. -/
theorem no_unstable_root_of_sum_le_one (p : Params) (hsum : p.n + p.r ≤ 1)
    (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (s : ℂ) (hs : 0 ≤ s.re) :
    ¬ p.isCharRoot ℓ s := by
  by_cases hs0 : s = 0
  · subst hs0
    have hdiff : p.n < 1 + p.r := by linarith [p.r_pos]
    exact no_zero_root_of_n_lt_one_add_r p hdiff ℓ
  · intro hroot
    have ha_ne : s + (p.a : ℂ) ≠ 0 := add_real_ne_zero_of_re_nonneg p.ha hs
    have hω_ne : s + (p.ω : ℂ) ≠ 0 := add_real_ne_zero_of_re_nonneg p.hω hs
    have hdiv := (p.charFun_divided ℓ s ha_ne hω_ne).mp hroot
    have hnorm_eq : ‖1 - ((p.n : ℂ) * (p.a : ℂ)) / (s + (p.a : ℂ))‖ =
        ‖-((p.κ : ℂ) * Complex.exp (-(s * (ℓ : ℂ))) / (s + (p.ω : ℂ)))‖ :=
      congr_arg norm hdiv
    -- Lower bound on LHS: 1 - n ≤ ‖1 - n*a/(s+a)‖
    have ha_le : p.a ≤ ‖s + (p.a : ℂ)‖ := real_le_norm_add_of_re_nonneg p.ha hs
    have hna_le : ‖((p.n : ℂ) * (p.a : ℂ)) / (s + (p.a : ℂ))‖ ≤ p.n := by
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg p.n_nonneg, Real.norm_of_nonneg p.ha.le]
      have hpos : 0 < ‖s + (p.a : ℂ)‖ := lt_of_lt_of_le p.ha ha_le
      rw [div_le_iff₀ hpos]
      exact mul_le_mul_of_nonneg_left ha_le p.n_nonneg
    have hlhs : 1 - p.n ≤ ‖1 - ((p.n : ℂ) * (p.a : ℂ)) / (s + (p.a : ℂ))‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (((p.n : ℂ) * (p.a : ℂ)) / (s + (p.a : ℂ)))
      simp only [norm_one] at htri
      linarith
    -- Strict upper bound on RHS: ‖-κ*exp(-sℓ)/(s+ω)‖ < r
    have hω_lt : p.ω < ‖s + (p.ω : ℂ)‖ := real_lt_norm_add_of_re_nonneg_ne_zero p.hω hs hs0
    have hexp_le : ‖Complex.exp (-(s * (ℓ : ℂ)))‖ ≤ 1 := norm_exp_neg_mul_le_one hs hℓ
    have hrhs : ‖-((p.κ : ℂ) * Complex.exp (-(s * (ℓ : ℂ))) / (s + (p.ω : ℂ)))‖ < p.r := by
      rw [norm_neg, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg p.hκ.le]
      unfold Params.r
      have hpos_norm : 0 < ‖s + (p.ω : ℂ)‖ := lt_trans p.hω hω_lt
      have hstep1 : p.κ * ‖Complex.exp (-(s * (ℓ : ℂ)))‖ / ‖s + (p.ω : ℂ)‖ ≤
          p.κ / ‖s + (p.ω : ℂ)‖ := by
        apply div_le_div_of_nonneg_right _ hpos_norm.le
        nlinarith [p.hκ]
      have hstep2 : p.κ / ‖s + (p.ω : ℂ)‖ < p.κ / p.ω := by
        exact div_lt_div_of_pos_left p.hκ p.hω hω_lt
      exact lt_of_le_of_lt hstep1 hstep2
    linarith

/-- Corollary: when `n + r ≤ 1`, every characteristic root for any `ℓ ≥ 0`
    has strictly negative real part. -/
theorem part_a_roots_strictly_stable (p : Params) (hsum : p.n + p.r ≤ 1)
    (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (s : ℂ) (hs : p.isCharRoot ℓ s) :
    s.re < 0 := by
  by_contra h
  push Not at h
  exact no_unstable_root_of_sum_le_one p hsum ℓ hℓ s h hs

/-! ## 4. Prompt-Supply Stability at Zero Delay (`ℓ = 0`) -/

/-- Exact quadratic expansion of `D(s, 0)`. -/
theorem charFun_zero_delay (p : Params) (s : ℂ) :
    p.charFun 0 s =
      s ^ 2 + ((p.a + p.ω + p.κ - p.b : ℝ) : ℂ) * s +
        ((p.a * p.ω * (1 - p.n + p.r) : ℝ) : ℂ) := by
  unfold Params.charFun
  simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one]
  rw [p.b_eq_n_mul_a, p.κ_eq_r_mul_ω]
  push_cast
  ring

/-- Prompt-supply trace condition `b < a + ω + κ` is automatic when `n < 1`. -/
theorem prompt_supply_of_n_lt_one (p : Params) (hn : p.n < 1) :
    p.b < p.a + p.ω + p.κ := by
  have hb_lt : p.b < p.a := by
    rw [p.b_eq_n_mul_a]
    nlinarith [p.ha]
  linarith [p.hω, p.hκ]

/-- At `ℓ = 0`, positive trace (`b < a + ω + κ`) and positive determinant
    (`n < 1 + r`) imply every characteristic root has `s.re < 0`. -/
theorem zero_delay_roots_stable (p : Params)
    (h_trace : p.b < p.a + p.ω + p.κ) (h_det : p.n < 1 + p.r)
    (s : ℂ) (hs : p.isCharRoot 0 s) :
    s.re < 0 := by
  unfold Params.isCharRoot at hs
  rw [charFun_zero_delay] at hs
  set c₁ : ℝ := p.a + p.ω + p.κ - p.b
  set c₀ : ℝ := p.a * p.ω * (1 - p.n + p.r)
  have hc₁ : 0 < c₁ := by simp only [c₁]; linarith
  have hc₀ : 0 < c₀ := by
    simp only [c₀]
    have : 0 < 1 - p.n + p.r := by linarith
    positivity [p.ha, p.hω]
  have hre : s.re * s.re - s.im * s.im + c₁ * s.re + c₀ = 0 := by
    have := congr_arg Complex.re hs
    simp only [Complex.add_re, sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re] at this
    linarith
  have him : (2 * s.re + c₁) * s.im = 0 := by
    have := congr_arg Complex.im hs
    simp only [Complex.add_im, sq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.zero_im] at this
    linarith
  by_contra h
  push Not at h
  have hpos_factor : 0 < 2 * s.re + c₁ := by linarith
  have him_zero : s.im = 0 := (mul_eq_zero.mp him).resolve_left hpos_factor.ne'
  rw [him_zero] at hre
  nlinarith

/-! ## 5. Part (b): Imaginary-Axis Crossing Polynomial, Unique Root, and Slope -/

/-- Linear coefficient `c₁ = (a - b)² + ω² - κ²` of the crossing polynomial `P(y)`. -/
def Params.c1 (p : Params) : ℝ := (p.a - p.b) ^ 2 + p.ω ^ 2 - p.κ ^ 2

/-- Constant coefficient `c₀ = a² ω² ((1 - n)² - r²)` of the crossing polynomial `P(y)`. -/
noncomputable def Params.c0 (p : Params) : ℝ := p.a ^ 2 * p.ω ^ 2 * ((1 - p.n) ^ 2 - p.r ^ 2)

/-- Monic quadratic crossing polynomial `P(y) = y² + c₁ y + c₀`. -/
noncomputable def Params.crossPoly (p : Params) (y : ℝ) : ℝ := y ^ 2 + p.c1 * y + p.c0

/-- Derivative `P'(y) = 2 y + c₁` of the crossing polynomial. -/
def Params.crossPolyDeriv (p : Params) (y : ℝ) : ℝ := 2 * y + p.c1

/-- Exact factored form: `P(y) = (y + (a - b)²)(y + ω²) - κ² (y + a²)`. -/
theorem crossPoly_eq_factor (p : Params) (y : ℝ) :
    p.crossPoly y = (y + (p.a - p.b) ^ 2) * (y + p.ω ^ 2) - p.κ ^ 2 * (y + p.a ^ 2) := by
  unfold Params.crossPoly Params.c1 Params.c0
  rw [p.b_eq_n_mul_a, p.κ_eq_r_mul_ω]
  ring

/-- Any imaginary-axis characteristic root `s = I * ν` satisfies `P(ν²) = 0`. -/
theorem normSq_imaginary_crossing (p : Params) (ℓ ν : ℝ)
    (h : p.isCharRoot ℓ (Complex.I * (ν : ℂ))) :
    p.crossPoly (ν ^ 2) = 0 := by
  unfold Params.isCharRoot Params.charFun at h
  have heq : (Complex.I * (ν : ℂ) + ((p.a - p.b : ℝ) : ℂ)) * (Complex.I * (ν : ℂ) + (p.ω : ℂ)) =
      -((p.κ : ℂ) * (Complex.I * (ν : ℂ) + (p.a : ℂ)) *
        Complex.exp (-(Complex.I * (ν : ℂ) * (ℓ : ℂ)))) := by
    linear_combination h
  have hns : Complex.normSq
      ((Complex.I * (ν : ℂ) + ((p.a - p.b : ℝ) : ℂ)) * (Complex.I * (ν : ℂ) + (p.ω : ℂ))) =
      Complex.normSq (-((p.κ : ℂ) * (Complex.I * (ν : ℂ) + (p.a : ℂ)) *
        Complex.exp (-(Complex.I * (ν : ℂ) * (ℓ : ℂ))))) :=
    congr_arg Complex.normSq heq
  have hexp_ns : Complex.normSq (Complex.exp (-(Complex.I * (ν : ℂ) * (ℓ : ℂ)))) = 1 := by
    rw [← Complex.sq_norm, Complex.norm_exp]
    simp only [Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    norm_num
  simp only [Complex.normSq_neg, Complex.normSq_mul, hexp_ns, mul_one,
    Complex.normSq_ofReal] at hns
  have hn1 : Complex.normSq (Complex.I * (ν : ℂ) + ((p.a - p.b : ℝ) : ℂ)) =
      ν ^ 2 + (p.a - p.b) ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im]
    ring
  have hn2 : Complex.normSq (Complex.I * (ν : ℂ) + (p.ω : ℂ)) = ν ^ 2 + p.ω ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im]
    ring
  have hn3 : Complex.normSq (Complex.I * (ν : ℂ) + (p.a : ℂ)) = ν ^ 2 + p.a ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im]
    ring
  rw [hn1, hn2, hn3] at hns
  rw [crossPoly_eq_factor]
  linarith

/-- Under `1 < n + r` and `n < 1 + r`, the constant term `c₀` is strictly negative. -/
theorem c0_neg_of_threshold (p : Params) (hsum : 1 < p.n + p.r) (hdiff : p.n < 1 + p.r) :
    p.c0 < 0 := by
  unfold Params.c0
  have h1 : 1 - p.n - p.r < 0 := by linarith
  have h2 : 0 < 1 - p.n + p.r := by linarith
  have hfac : (1 - p.n) ^ 2 - p.r ^ 2 < 0 := by
    have : (1 - p.n) ^ 2 - p.r ^ 2 = (1 - p.n - p.r) * (1 - p.n + p.r) := by ring
    rw [this]
    exact mul_neg_of_neg_of_pos h1 h2
  have haω_pos : 0 < p.a ^ 2 * p.ω ^ 2 := by positivity [p.ha, p.hω]
  exact mul_neg_of_pos_of_neg haω_pos hfac

/-- The unique positive root `y₊ = (-c₁ + √(c₁² - 4c₀)) / 2` of `P(y)`. -/
noncomputable def Params.crossRoot (p : Params) : ℝ :=
  (-p.c1 + Real.sqrt (p.c1 ^ 2 - 4 * p.c0)) / 2

lemma disc_pos_of_threshold (p : Params) (hsum : 1 < p.n + p.r) (hdiff : p.n < 1 + p.r) :
    0 < p.c1 ^ 2 - 4 * p.c0 := by
  have hc0 := c0_neg_of_threshold p hsum hdiff
  nlinarith

theorem crossRoot_pos (p : Params) (hsum : 1 < p.n + p.r) (hdiff : p.n < 1 + p.r) :
    0 < p.crossRoot := by
  unfold Params.crossRoot
  have hc0 := c0_neg_of_threshold p hsum hdiff
  have hlt : p.c1 ^ 2 < p.c1 ^ 2 - 4 * p.c0 := by linarith
  have hsqrt_gt : |p.c1| < Real.sqrt (p.c1 ^ 2 - 4 * p.c0) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  have : p.c1 < Real.sqrt (p.c1 ^ 2 - 4 * p.c0) := lt_of_le_of_lt (le_abs_self p.c1) hsqrt_gt
  linarith

theorem crossPoly_crossRoot (p : Params) (hsum : 1 < p.n + p.r) (hdiff : p.n < 1 + p.r) :
    p.crossPoly p.crossRoot = 0 := by
  unfold Params.crossPoly Params.crossRoot
  have hdisc : 0 ≤ p.c1 ^ 2 - 4 * p.c0 := (disc_pos_of_threshold p hsum hdiff).le
  have hsq : Real.sqrt (p.c1 ^ 2 - 4 * p.c0) ^ 2 = p.c1 ^ 2 - 4 * p.c0 :=
    Real.sq_sqrt hdisc
  nlinarith [hsq]

/-- **Unique positive root of `P(y)`** under `1 < n + r` and `n < 1 + r`. -/
theorem exists_unique_pos_crossRoot (p : Params)
    (hsum : 1 < p.n + p.r) (hdiff : p.n < 1 + p.r) :
    ∃! y : ℝ, 0 < y ∧ p.crossPoly y = 0 := by
  refine ⟨p.crossRoot, ⟨crossRoot_pos p hsum hdiff, crossPoly_crossRoot p hsum hdiff⟩, ?_⟩
  rintro y ⟨hy_pos, hy_root⟩
  have hroot := crossPoly_crossRoot p hsum hdiff
  have hc0 := c0_neg_of_threshold p hsum hdiff
  have hr_pos := crossRoot_pos p hsum hdiff
  have hdiff_eq : (y - p.crossRoot) * (y + p.crossRoot + p.c1) = 0 := by
    unfold Params.crossPoly at hy_root hroot
    linarith
  rcases mul_eq_zero.mp hdiff_eq with h1 | h2
  · linarith
  · exfalso
    have hprod_eq : y * p.crossRoot = p.c0 := by
      unfold Params.crossPoly at hy_root hroot
      nlinarith
    have hprod_pos : 0 < y * p.crossRoot := mul_pos hy_pos hr_pos
    linarith

/-- Strict positivity of the slope `P'(y₊) = √(c₁² - 4 c₀) > 0`. -/
theorem crossPolyDeriv_crossRoot_pos (p : Params)
    (hsum : 1 < p.n + p.r) (hdiff : p.n < 1 + p.r) :
    0 < p.crossPolyDeriv p.crossRoot := by
  unfold Params.crossPolyDeriv Params.crossRoot
  have hdisc := disc_pos_of_threshold p hsum hdiff
  have : 0 < Real.sqrt (p.c1 ^ 2 - 4 * p.c0) := Real.sqrt_pos.mpr hdisc
  linarith

/-! ## 6. Exact Transversality Algebra (`Re((ds/dℓ)⁻¹) > 0`) -/

/-- Real algebraic transversality identity at any nonnegative root `y` of `P(y) = 0`:
    `1/(y+(a-b)²) + 1/(y+ω²) - 1/(y+a²) = P'(y) / ((y+(a-b)²)(y+ω²))`. -/
theorem transversality_re_inv_eq (p : Params) (y : ℝ) (hy : 0 ≤ y) (hP : p.crossPoly y = 0) :
    1 / (y + (p.a - p.b) ^ 2) + 1 / (y + p.ω ^ 2) - 1 / (y + p.a ^ 2) =
      p.crossPolyDeriv y / ((y + (p.a - p.b) ^ 2) * (y + p.ω ^ 2)) := by
  have hfac : (y + (p.a - p.b) ^ 2) * (y + p.ω ^ 2) = p.κ ^ 2 * (y + p.a ^ 2) := by
    rw [crossPoly_eq_factor] at hP
    linarith
  have hd1 : 0 < y + (p.a - p.b) ^ 2 := by
    have : 0 < p.κ ^ 2 * (y + p.a ^ 2) := by positivity [p.hκ, p.ha, hy]
    by_contra h
    push Not at h
    have : (y + (p.a - p.b) ^ 2) * (y + p.ω ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h (by positivity [p.hω, hy])
    linarith
  have hd2 : 0 < y + p.ω ^ 2 := by positivity [p.hω, hy]
  have hd3 : 0 < y + p.a ^ 2 := by positivity [p.ha, hy]
  have hderiv : p.crossPolyDeriv y = (y + p.ω ^ 2) + (y + (p.a - p.b) ^ 2) - p.κ ^ 2 := by
    unfold Params.crossPolyDeriv Params.c1
    ring
  rw [hderiv]
  field_simp [hd1.ne', hd2.ne', hd3.ne']
  nlinarith [hfac]

/-- Strict positivity of `Re((ds/dℓ)⁻¹)` at the unique crossing root `y₊`. -/
theorem transversality_re_inv_pos (p : Params) (hsum : 1 < p.n + p.r) (hdiff : p.n < 1 + p.r) :
    0 < 1 / (p.crossRoot + (p.a - p.b) ^ 2) +
        1 / (p.crossRoot + p.ω ^ 2) -
        1 / (p.crossRoot + p.a ^ 2) := by
  have hy := crossRoot_pos p hsum hdiff
  have hP := crossPoly_crossRoot p hsum hdiff
  rw [transversality_re_inv_eq p p.crossRoot hy.le hP]
  have hderiv := crossPolyDeriv_crossRoot_pos p hsum hdiff
  have hd1 : 0 < p.crossRoot + (p.a - p.b) ^ 2 := by
    have hfac : (p.crossRoot + (p.a - p.b) ^ 2) * (p.crossRoot + p.ω ^ 2) =
        p.κ ^ 2 * (p.crossRoot + p.a ^ 2) := by
      rw [crossPoly_eq_factor] at hP
      linarith
    have hpos : 0 < p.κ ^ 2 * (p.crossRoot + p.a ^ 2) := by positivity [p.hκ, p.ha, hy]
    by_contra h
    push Not at h
    have : (p.crossRoot + (p.a - p.b) ^ 2) * (p.crossRoot + p.ω ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h (by positivity [p.hω, hy])
    linarith
  have hd2 : 0 < p.crossRoot + p.ω ^ 2 := by positivity [p.hω, hy]
  exact div_pos hderiv (mul_pos hd1 hd2)

/-- Exact implicit-differentiation quotient `(ds/dℓ)⁻¹ = -(∂D/∂s) / (∂D/∂ℓ)`
    at any characteristic root `s ≠ 0` avoiding `-a`, `-ω`, `-(a - b)`. -/
theorem inv_ds_dell_eq (p : Params) (ℓ : ℝ) (s : ℂ)
    (hs : s ≠ 0) (ha : s + (p.a : ℂ) ≠ 0) (hω : s + (p.ω : ℂ) ≠ 0)
    (hab : s + ((p.a - p.b : ℝ) : ℂ) ≠ 0) (hroot : p.isCharRoot ℓ s) :
    -(2 * s + ((p.a - p.b : ℝ) : ℂ) + (p.ω : ℂ) +
        (p.κ : ℂ) * (1 - (ℓ : ℂ) * (s + (p.a : ℂ))) * Complex.exp (-(s * (ℓ : ℂ)))) /
      (-s * (p.κ : ℂ) * (s + (p.a : ℂ)) * Complex.exp (-(s * (ℓ : ℂ)))) =
      1 / (s * (s + (p.a : ℂ))) -
        1 / (s * (s + ((p.a - p.b : ℝ) : ℂ))) -
        1 / (s * (s + (p.ω : ℂ))) -
        (ℓ : ℂ) / s := by
  unfold Params.isCharRoot Params.charFun at hroot
  have hsub : (p.κ : ℂ) * (s + (p.a : ℂ)) * Complex.exp (-(s * (ℓ : ℂ))) =
      -((s + ((p.a - p.b : ℝ) : ℂ)) * (s + (p.ω : ℂ))) := by
    linear_combination hroot
  have hκ_exp : (p.κ : ℂ) * Complex.exp (-(s * (ℓ : ℂ))) =
      -((s + ((p.a - p.b : ℝ) : ℂ)) * (s + (p.ω : ℂ))) / (s + (p.a : ℂ)) := by
    apply (eq_div_iff ha).mpr
    linear_combination hsub
  have hnum : -(2 * s + ((p.a - p.b : ℝ) : ℂ) + (p.ω : ℂ) +
      (p.κ : ℂ) * (1 - (ℓ : ℂ) * (s + (p.a : ℂ))) * Complex.exp (-(s * (ℓ : ℂ)))) =
      -(2 * s + ((p.a - p.b : ℝ) : ℂ) + (p.ω : ℂ) +
        (p.κ : ℂ) * Complex.exp (-(s * (ℓ : ℂ))) -
        (ℓ : ℂ) * ((p.κ : ℂ) * (s + (p.a : ℂ)) * Complex.exp (-(s * (ℓ : ℂ))))) := by
    ring
  have hden_eq : -s * (p.κ : ℂ) * (s + (p.a : ℂ)) * Complex.exp (-(s * (ℓ : ℂ))) =
      s * ((s + ((p.a - p.b : ℝ) : ℂ)) * (s + (p.ω : ℂ))) := by
    linear_combination -s * hsub
  rw [hnum, hsub, hκ_exp, hden_eq]
  field_simp [hs, ha, hω, hab]
  ring

private lemma re_inv_imag_mul_imag_add (ν c : ℝ) (hν : ν ≠ 0) :
    (1 / ((Complex.I * (ν : ℂ)) * (Complex.I * (ν : ℂ) + (c : ℂ)))).re =
      -1 / (ν ^ 2 + c ^ 2) := by
  have hd_pos : 0 < ν ^ 2 + c ^ 2 := by
    have : 0 < ν ^ 2 := sq_pos_of_ne_zero hν
    linarith [sq_nonneg c]
  have hz : (Complex.I * (ν : ℂ)) * (Complex.I * (ν : ℂ) + (c : ℂ)) =
      (-(ν ^ 2) : ℝ) + (ν * c : ℝ) * Complex.I := by
    push_cast
    linear_combination (ν : ℂ) ^ 2 * Complex.I_sq
  rw [hz, one_div, Complex.inv_def]
  simp only [Complex.mul_re, Complex.conj_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero]
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_add]
  have hsq : (-ν ^ 2) * (-ν ^ 2) + ν * c * (ν * c) = ν ^ 2 * (ν ^ 2 + c ^ 2) := by ring
  rw [hsq]
  field_simp [hν, hd_pos.ne']

/-- Exact real part of `(ds/dℓ)⁻¹` on the imaginary axis `s = I * ν` (`ν > 0`):
    equals `P'(ν²) / ((ν² + (a - b)²)(ν² + ω²))`. -/
theorem re_inv_ds_dell_eq_at_imag (p : Params) (ℓ ν : ℝ) (hν : 0 < ν)
    (hroot : p.isCharRoot ℓ (Complex.I * (ν : ℂ))) :
    (1 / ((Complex.I * (ν : ℂ)) * (Complex.I * (ν : ℂ) + (p.a : ℂ))) -
      1 / ((Complex.I * (ν : ℂ)) * (Complex.I * (ν : ℂ) + ((p.a - p.b : ℝ) : ℂ))) -
      1 / ((Complex.I * (ν : ℂ)) * (Complex.I * (ν : ℂ) + (p.ω : ℂ))) -
      (ℓ : ℂ) / (Complex.I * (ν : ℂ))).re =
      p.crossPolyDeriv (ν ^ 2) / ((ν ^ 2 + (p.a - p.b) ^ 2) * (ν ^ 2 + p.ω ^ 2)) := by
  have hP : p.crossPoly (ν ^ 2) = 0 := normSq_imaginary_crossing p ℓ ν hroot
  have hre_ell : ((ℓ : ℂ) / (Complex.I * (ν : ℂ))).re = 0 := by
    have : (ℓ : ℂ) / (Complex.I * (ν : ℂ)) = -(Complex.I * ((ℓ / ν : ℝ) : ℂ)) := by
      field_simp [Complex.I_ne_zero, (Complex.ofReal_ne_zero.mpr hν.ne')]
      rw [Complex.I_sq]
      push_cast
      field_simp [hν.ne']
    rw [this]
    simp
  simp only [Complex.sub_re]
  rw [re_inv_imag_mul_imag_add ν p.a hν.ne',
    re_inv_imag_mul_imag_add ν (p.a - p.b) hν.ne',
    re_inv_imag_mul_imag_add ν p.ω hν.ne',
    hre_ell]
  have h := transversality_re_inv_eq p (ν ^ 2) (sq_nonneg ν) hP
  simp only [neg_div]
  linarith

/-! ## 7. Phase Equation (`h:eq:least`) and Least Critical Delay `ℓ* > 0` -/

/-- Unique positive crossing frequency `ν = √y₊`. -/
noncomputable def Params.crossFreq (p : Params) : ℝ := Real.sqrt p.crossRoot

/-- Right-hand side of the phase equation (`h:eq:least`). -/
noncomputable def Params.phaseRHS (p : Params) (ν : ℝ) : ℂ :=
  -(((Complex.I * (ν : ℂ) + ((p.a - p.b : ℝ) : ℂ)) * (Complex.I * (ν : ℂ) + (p.ω : ℂ))) /
    ((p.κ : ℂ) * (Complex.I * (ν : ℂ) + (p.a : ℂ))))

theorem crossFreq_pos (p : Params) (hsum : 1 < p.n + p.r) (hdiff : p.n < 1 + p.r) :
    0 < p.crossFreq :=
  Real.sqrt_pos.mpr (crossRoot_pos p hsum hdiff)

theorem crossFreq_sq (p : Params) (hsum : 1 < p.n + p.r) (hdiff : p.n < 1 + p.r) :
    p.crossFreq ^ 2 = p.crossRoot :=
  Real.sq_sqrt (crossRoot_pos p hsum hdiff).le

/-- Conjugate symmetry of `D(s, ℓ)` since all model parameters and `ℓ` are real. -/
theorem charFun_conj (p : Params) (ℓ : ℝ) (s : ℂ) :
    p.charFun ℓ (starRingEnd ℂ s) = starRingEnd ℂ (p.charFun ℓ s) := by
  unfold Params.charFun
  simp [map_add, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]

/-- Imaginary-axis roots occur in conjugate pairs `± I * ν`. -/
theorem isCharRoot_neg_imag (p : Params) (ℓ ν : ℝ)
    (h : p.isCharRoot ℓ (Complex.I * (ν : ℂ))) :
    p.isCharRoot ℓ (Complex.I * ((-ν : ℝ) : ℂ)) := by
  unfold Params.isCharRoot at h ⊢
  have hconj : starRingEnd ℂ (Complex.I * (ν : ℂ)) = Complex.I * ((-ν : ℝ) : ℂ) := by
    simp [Complex.conj_I, Complex.conj_ofReal]
  rw [← hconj, charFun_conj, h, map_zero]

/-- Exact equivalence between `D(I * ν, ℓ) = 0` and the phase equation (`h:eq:least`). -/
theorem isCharRoot_iff_phase (p : Params) (ℓ ν : ℝ) :
    p.isCharRoot ℓ (Complex.I * (ν : ℂ)) ↔
      Complex.exp (-(Complex.I * (ν : ℂ) * (ℓ : ℂ))) = p.phaseRHS ν := by
  unfold Params.isCharRoot Params.charFun Params.phaseRHS
  have hden : (p.κ : ℂ) * (Complex.I * (ν : ℂ) + (p.a : ℂ)) ≠ 0 := by
    apply mul_ne_zero (Complex.ofReal_ne_zero.mpr p.hκ.ne')
    intro h
    have hre := congr_arg Complex.re h
    simp at hre
    linarith [p.ha]
  constructor
  · intro h
    rw [← neg_div]
    apply (eq_div_iff hden).mpr
    linear_combination h
  · intro h
    rw [← neg_div] at h
    have hmul := (eq_div_iff hden).mp h
    linear_combination hmul

/-- On the crossing frequency `ν = crossFreq p`, `phaseRHS ν` lies on the unit circle. -/
theorem norm_phaseRHS_eq_one (p : Params) (hsum : 1 < p.n + p.r) (hdiff : p.n < 1 + p.r) :
    ‖p.phaseRHS p.crossFreq‖ = 1 := by
  unfold Params.phaseRHS
  have hP := crossPoly_crossRoot p hsum hdiff
  have hsq_eq : p.crossFreq ^ 2 = p.crossRoot := crossFreq_sq p hsum hdiff
  have hfac : (p.crossRoot + (p.a - p.b) ^ 2) * (p.crossRoot + p.ω ^ 2) =
      p.κ ^ 2 * (p.crossRoot + p.a ^ 2) := by
    rw [crossPoly_eq_factor] at hP
    linarith
  have hden_pos : 0 < p.κ ^ 2 * (p.crossRoot + p.a ^ 2) := by
    positivity [p.hκ, p.ha, crossRoot_pos p hsum hdiff]
  have hns : Complex.normSq
      (-(((Complex.I * (p.crossFreq : ℂ) + ((p.a - p.b : ℝ) : ℂ)) *
          (Complex.I * (p.crossFreq : ℂ) + (p.ω : ℂ))) /
        ((p.κ : ℂ) * (Complex.I * (p.crossFreq : ℂ) + (p.a : ℂ))))) = 1 := by
    simp only [Complex.normSq_neg, Complex.normSq_div, Complex.normSq_mul, Complex.normSq_ofReal]
    have hn1 : Complex.normSq (Complex.I * (p.crossFreq : ℂ) + ((p.a - p.b : ℝ) : ℂ)) =
        p.crossRoot + (p.a - p.b) ^ 2 := by
      rw [Complex.normSq_apply]
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im]
      nlinarith [hsq_eq]
    have hn2 : Complex.normSq (Complex.I * (p.crossFreq : ℂ) + (p.ω : ℂ)) =
        p.crossRoot + p.ω ^ 2 := by
      rw [Complex.normSq_apply]
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im]
      nlinarith [hsq_eq]
    have hn3 : Complex.normSq (Complex.I * (p.crossFreq : ℂ) + (p.a : ℂ)) =
        p.crossRoot + p.a ^ 2 := by
      rw [Complex.normSq_apply]
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im]
      nlinarith [hsq_eq]
    rw [hn1, hn2, hn3]
    have hkk : p.κ * p.κ = p.κ ^ 2 := by ring
    rw [hkk, hfac, div_self hden_pos.ne']
  rw [Complex.norm_def, hns, Real.sqrt_one]

/-- **Result 20, Part (b) (Least positive critical delay `ℓ*`).**
    Under `1 < n + r` and `n < 1 + r`, there exists a positive delivery delay
    `ℓ* > 0` such that:
    1. `s = I * crossFreq p` is a characteristic root at delay `ℓ*`;
    2. `ℓ*` is minimal among ALL positive delays `ℓ' > 0` having any
       imaginary-axis characteristic root `s = I * ν'` (`ν' : ℝ`). -/
theorem exists_least_critical_delay (p : Params) (hsum : 1 < p.n + p.r) (hdiff : p.n < 1 + p.r) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ p.isCharRoot ℓ (Complex.I * (p.crossFreq : ℂ)) ∧
      ∀ ℓ' : ℝ, 0 < ℓ' → ∀ ν' : ℝ, p.isCharRoot ℓ' (Complex.I * (ν' : ℂ)) → ℓ ≤ ℓ' := by
  set z : ℂ := p.phaseRHS p.crossFreq
  have hz_norm : ‖z‖ = 1 := norm_phaseRHS_eq_one p hsum hdiff
  have hz_exp : Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    simpa [hz_norm] using h
  set θ : ℝ := z.arg
  set φ : ℝ := if θ < 0 then -θ else 2 * Real.pi - θ
  have hφ_pos : 0 < φ := by
    by_cases hθ : θ < 0
    · simp only [φ, ite_eq_left hθ]; linarith
    · simp only [φ, ite_eq_right hθ]
      have hle : θ ≤ Real.pi := Complex.arg_le_pi z
      linarith [Real.pi_pos]
  have hφ_le : φ ≤ 2 * Real.pi := by
    by_cases hθ : θ < 0
    · simp only [φ, ite_eq_left hθ]
      have hgt : -Real.pi < θ := Complex.neg_pi_lt_arg z
      linarith [Real.pi_pos]
    · simp only [φ, ite_eq_right hθ]
      linarith
  have hexp_φ : Complex.exp (-(Complex.I * (φ : ℂ))) = z := by
    by_cases hθ : θ < 0
    · simp only [φ, ite_eq_left hθ]
      push_cast
      have : -(Complex.I * -(θ : ℂ)) = (θ : ℂ) * Complex.I := by ring
      rw [this, hz_exp]
    · simp only [φ, ite_eq_right hθ]
      push_cast
      have : -(Complex.I * (2 * (Real.pi : ℂ) - (θ : ℂ))) =
          (θ : ℂ) * Complex.I - (2 * (Real.pi : ℂ) * Complex.I) := by ring
      rw [this, Complex.exp_sub, hz_exp, Complex.exp_two_pi_mul_I, div_one]
  have hν_pos : 0 < p.crossFreq := crossFreq_pos p hsum hdiff
  have hmin_pos : ∀ ℓ' : ℝ, 0 < ℓ' → ∀ ν' : ℝ, 0 < ν' →
      p.isCharRoot ℓ' (Complex.I * (ν' : ℂ)) → φ / p.crossFreq ≤ ℓ' := by
    intro ℓ' hℓ' ν' hν' hroot'
    have hP' : p.crossPoly (ν' ^ 2) = 0 := normSq_imaginary_crossing p ℓ' ν' hroot'
    obtain ⟨y₀, _, hy₀_uniq⟩ := exists_unique_pos_crossRoot p hsum hdiff
    have hy_eq : ν' ^ 2 = p.crossRoot := by
      rw [hy₀_uniq (ν' ^ 2) ⟨sq_pos_of_pos hν', hP'⟩,
        hy₀_uniq p.crossRoot
          ⟨crossRoot_pos p hsum hdiff, crossPoly_crossRoot p hsum hdiff⟩]
    have hν_eq : ν' = p.crossFreq := by
      rw [← Real.sqrt_sq hν'.le, hy_eq]
      rfl
    rw [hν_eq] at hroot'
    have hphase' : Complex.exp (-(Complex.I * (p.crossFreq : ℂ) * (ℓ' : ℂ))) = z :=
      (isCharRoot_iff_phase p ℓ' p.crossFreq).mp hroot'
    have hexp_eq :
        Complex.exp (Complex.I * ((p.crossFreq * ℓ' - φ : ℝ) : ℂ)) = 1 := by
      have hmul :
          Complex.exp (Complex.I * ((p.crossFreq * ℓ' - φ : ℝ) : ℂ)) *
            Complex.exp (-(Complex.I * (p.crossFreq : ℂ) * (ℓ' : ℂ))) =
          Complex.exp (-(Complex.I * (φ : ℂ))) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hphase', hexp_φ] at hmul
      have hz_ne : z ≠ 0 := by
        intro hz0
        rw [hz0, norm_zero] at hz_norm
        norm_num at hz_norm
      exact mul_right_cancel₀ hz_ne (hmul.trans (one_mul z).symm)
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_eq
    have hreal_eq : p.crossFreq * ℓ' - φ = (k : ℝ) * (2 * Real.pi) := by
      have hI : Complex.I * ((p.crossFreq * ℓ' - φ : ℝ) : ℂ) =
          Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
        calc Complex.I * ((p.crossFreq * ℓ' - φ : ℝ) : ℂ)
            = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
          _ = Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
                push_cast
                ring
      have hcancel := mul_left_cancel₀ Complex.I_ne_zero hI
      exact_mod_cast hcancel
    have hk_nonneg : 0 ≤ k := by
      by_contra hneg
      push Not at hneg
      have hk_le : k ≤ -1 := by omega
      have hk_le_real : (k : ℝ) ≤ -1 := by exact_mod_cast hk_le
      have hprod_pos : 0 < p.crossFreq * ℓ' := mul_pos hν_pos hℓ'
      nlinarith [Real.pi_pos, hφ_le]
    have hk_real_nonneg : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_nonneg
    have hle_mul : φ ≤ p.crossFreq * ℓ' := by nlinarith [Real.pi_pos]
    exact (div_le_iff₀ hν_pos).mpr (by linarith)
  refine ⟨φ / p.crossFreq, div_pos hφ_pos hν_pos, ?_, ?_⟩
  · rw [isCharRoot_iff_phase]
    have hcancel : (p.crossFreq : ℂ) * ((φ / p.crossFreq : ℝ) : ℂ) = (φ : ℂ) := by
      push_cast
      exact mul_div_cancel₀ (φ : ℂ) (Complex.ofReal_ne_zero.mpr hν_pos.ne')
    rw [mul_assoc, hcancel]
    exact hexp_φ
  · intro ℓ' hℓ' ν' hroot'
    rcases lt_trichotomy ν' 0 with hlt | heq | hgt
    · have hroot_pos : p.isCharRoot ℓ' (Complex.I * ((-ν' : ℝ) : ℂ)) :=
        isCharRoot_neg_imag p ℓ' ν' hroot'
      exact hmin_pos ℓ' hℓ' (-ν') (neg_pos.mpr hlt) hroot_pos
    · exfalso
      rw [heq] at hroot'
      simp only [Complex.ofReal_zero, mul_zero] at hroot'
      exact no_zero_root_of_n_lt_one_add_r p hdiff ℓ' hroot'
    · exact hmin_pos ℓ' hℓ' ν' hgt hroot'

/-- **Result 20, Part (b) (Existence of a positive critical delay).**
    Under `1 < n + r` and `n < 1 + r`, there exists a positive delivery delay
    `ℓ > 0` such that `s = I * crossFreq p` is a characteristic root at delay `ℓ`. -/
theorem exists_critical_delay (p : Params) (hsum : 1 < p.n + p.r) (hdiff : p.n < 1 + p.r) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ p.isCharRoot ℓ (Complex.I * (p.crossFreq : ℂ)) := by
  obtain ⟨ℓ, hℓ, hroot, _⟩ := exists_least_critical_delay p hsum hdiff
  exact ⟨ℓ, hℓ, hroot⟩

/-- Stronger form of `harmless_apart_package` without the unused hypothesis `hr : p.r < 1`.
    Only `n < 1` and `1 < n + r` are needed (since `r > 0` already yields `n < 1 + r`). -/
theorem harmless_apart_package_of_n_lt_one (p : Params)
    (hn : p.n < 1) (hsum : 1 < p.n + p.r) :
    (∀ s : ℂ, p.isCharRoot 0 s → s.re < 0) ∧
    (∀ ℓ : ℝ, ¬ p.isCharRoot ℓ 0) ∧
    (∃! y : ℝ, 0 < y ∧ p.crossPoly y = 0) ∧
    (0 < 1 / (p.crossRoot + (p.a - p.b) ^ 2) +
        1 / (p.crossRoot + p.ω ^ 2) -
        1 / (p.crossRoot + p.a ^ 2)) ∧
    (∃ ℓ : ℝ, 0 < ℓ ∧ p.isCharRoot ℓ (Complex.I * (p.crossFreq : ℂ))) := by
  have hdiff : p.n < 1 + p.r := by linarith [p.r_pos]
  have htrace : p.b < p.a + p.ω + p.κ := prompt_supply_of_n_lt_one p hn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact zero_delay_roots_stable p htrace hdiff
  · exact fun ℓ => no_zero_root_of_n_lt_one_add_r p hdiff ℓ
  · exact exists_unique_pos_crossRoot p hsum hdiff
  · exact transversality_re_inv_pos p hsum hdiff
  · exact exists_critical_delay p hsum hdiff

/-- **Combined Result 20, Part (b) (Harmless-apart package).**
    For any parameter set with `n < 1`, `r < 1`, and `1 < n + r`:
    1. prompt-supply stability holds automatically at `ℓ = 0` (all roots have `s.re < 0`);
    2. `s = 0` is never a root for any delay `ℓ`;
    3. there is a unique positive crossing frequency `ν = crossFreq p`;
    4. the transversality real part `Re((ds/dℓ)⁻¹)` is strictly positive at `ν`;
    5. there exists a positive critical delay `ℓ > 0` with `D(I * ν, ℓ) = 0`.
    Note: `_hr` is retained for signature compatibility with the HTML statement;
    `harmless_apart_package_of_n_lt_one` drops it. -/
theorem harmless_apart_package (p : Params)
    (hn : p.n < 1) (_hr : p.r < 1) (hsum : 1 < p.n + p.r) :
    (∀ s : ℂ, p.isCharRoot 0 s → s.re < 0) ∧
    (∀ ℓ : ℝ, ¬ p.isCharRoot ℓ 0) ∧
    (∃! y : ℝ, 0 < y ∧ p.crossPoly y = 0) ∧
    (0 < 1 / (p.crossRoot + (p.a - p.b) ^ 2) +
        1 / (p.crossRoot + p.ω ^ 2) -
        1 / (p.crossRoot + p.a ^ 2)) ∧
    (∃ ℓ : ℝ, 0 < ℓ ∧ p.isCharRoot ℓ (Complex.I * (p.crossFreq : ℂ))) :=
  harmless_apart_package_of_n_lt_one p hn hsum

/-- **Strengthened Result 20, Part (b) (with least critical delay `ℓ*` over all `ℓ' ≥ 0`).**
    Same as `harmless_apart_package_of_n_lt_one`, with conjunct 5 strengthened to
    assert minimality of `ℓ* > 0` among all nonnegative delays `ℓ' ≥ 0` having any
    imaginary-axis characteristic root `I * ν'` (`ν' : ℝ`). -/
theorem harmless_apart_least_package (p : Params)
    (hn : p.n < 1) (hsum : 1 < p.n + p.r) :
    (∀ s : ℂ, p.isCharRoot 0 s → s.re < 0) ∧
    (∀ ℓ : ℝ, ¬ p.isCharRoot ℓ 0) ∧
    (∃! y : ℝ, 0 < y ∧ p.crossPoly y = 0) ∧
    (0 < 1 / (p.crossRoot + (p.a - p.b) ^ 2) +
        1 / (p.crossRoot + p.ω ^ 2) -
        1 / (p.crossRoot + p.a ^ 2)) ∧
    (∃ ℓ : ℝ, 0 < ℓ ∧ p.isCharRoot ℓ (Complex.I * (p.crossFreq : ℂ)) ∧
      ∀ ℓ' : ℝ, 0 ≤ ℓ' → ∀ ν' : ℝ, p.isCharRoot ℓ' (Complex.I * (ν' : ℂ)) → ℓ ≤ ℓ') := by
  have hdiff : p.n < 1 + p.r := by linarith [p.r_pos]
  have htrace : p.b < p.a + p.ω + p.κ := prompt_supply_of_n_lt_one p hn
  obtain ⟨ℓ, hℓ, hroot, hmin⟩ := exists_least_critical_delay p hsum hdiff
  refine ⟨zero_delay_roots_stable p htrace hdiff,
    fun ℓ₀ => no_zero_root_of_n_lt_one_add_r p hdiff ℓ₀,
    exists_unique_pos_crossRoot p hsum hdiff,
    transversality_re_inv_pos p hsum hdiff,
    ⟨ℓ, hℓ, hroot, ?_⟩⟩
  intro ℓ' hℓ' ν' hroot'
  rcases hℓ'.eq_or_lt with rfl | hpos
  · exfalso
    have hre := zero_delay_roots_stable p htrace hdiff (Complex.I * (ν' : ℂ)) hroot'
    simp at hre
  · exact hmin ℓ' hpos ν' hroot'

/-! ## 8. Extensions from Sections 1, 2, and 6 -/

/-- Adaptive expectations equivalence (`h:eq:average`):
    buyers with price memory give `n = χ / (η + χ) ∈ [0, 1)`. -/
theorem adaptive_expectations_n_lt_one {χ η : ℝ} (hχ : 0 ≤ χ) (hη : 0 < η) :
    0 ≤ χ / (η + χ) ∧ χ / (η + χ) < 1 := by
  have hden : 0 < η + χ := by linarith
  exact ⟨div_nonneg hχ hden.le, (div_lt_one hden).mpr (by linarith)⟩

/-- Supply elasticity cuts both ways:
    `r > 0` raises the one-sided threshold `1 + r` while lowering the swing threshold `1 - r`. -/
theorem supply_elasticity_asymmetry {r : ℝ} (hr : 0 < r) :
    1 - r < 1 ∧ 1 < 1 + r :=
  ⟨by linarith, by linarith⟩

/-- Value-trader attenuation: removing a share `1 - p_share` turns `n + r ≤ 1` into
    `p_share * (n + r) ≤ 1`. -/
theorem value_traders_threshold {p_share n r : ℝ} (hp : 0 < p_share) :
    p_share * (n + r) ≤ 1 ↔ n + r ≤ 1 / p_share := by
  rw [le_div_iff₀ hp]
  ring_nf

/-- The harmless-apart triangle `{0 ≤ n < 1, 0 < r < 1, 1 < n + r}` is nonempty. -/
theorem harmless_apart_triangle_nonempty :
    ∃ n r : ℝ, 0 ≤ n ∧ n < 1 ∧ 0 < r ∧ r < 1 ∧ 1 < n + r :=
  ⟨9 / 10, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## 9. Concrete Nonvacuous Witnesses Instantiating the Main Theorems -/

/-- Boundary stability witness: `a = 1, b = 2/5, ω = 1, κ = 3/5` (`n = 0.4, r = 0.6, n + r = 1`). -/
noncomputable def witnessStable : Params where
  a := 1
  b := 2 / 5
  ω := 1
  κ := 3 / 5
  ha := by norm_num
  hb := by norm_num
  hω := by norm_num
  hκ := by norm_num

theorem witnessStable_n_add_r : witnessStable.n + witnessStable.r = 1 := by
  unfold Params.n Params.r witnessStable
  norm_num

/-- Nonvacuous instantiation of Part (a): `witnessStable` has no root with `0 ≤ s.re`
    for ANY delay `ℓ ≥ 0`. -/
theorem witnessStable_delay_independent (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (s : ℂ) (hs : 0 ≤ s.re) :
    ¬ witnessStable.isCharRoot ℓ s :=
  no_unstable_root_of_sum_le_one witnessStable witnessStable_n_add_r.le ℓ hℓ s hs

/-- Highlighted table witness (row 3):
    `a = 1, b = 9/10, ω = 1, κ = 1/2` (`n = 0.9, r = 0.5, n + r = 1.4`). -/
noncomputable def witnessHarmlessApart : Params where
  a := 1
  b := 9 / 10
  ω := 1
  κ := 1 / 2
  ha := by norm_num
  hb := by norm_num
  hω := by norm_num
  hκ := by norm_num

theorem witnessHarmlessApart_params :
    witnessHarmlessApart.n = 9 / 10 ∧
    witnessHarmlessApart.r = 1 / 2 ∧
    witnessHarmlessApart.n < 1 ∧
    witnessHarmlessApart.r < 1 ∧
    1 < witnessHarmlessApart.n + witnessHarmlessApart.r := by
  unfold Params.n Params.r witnessHarmlessApart
  norm_num

/-- Nonvacuous instantiation of Part (b) on the paper's highlighted row `(n = 0.9, r = 0.5)`. -/
theorem witnessHarmlessApart_instantiated :
    (∀ s : ℂ, witnessHarmlessApart.isCharRoot 0 s → s.re < 0) ∧
    (∀ ℓ : ℝ, ¬ witnessHarmlessApart.isCharRoot ℓ 0) ∧
    (∃! y : ℝ, 0 < y ∧ witnessHarmlessApart.crossPoly y = 0) ∧
    (0 < 1 / (witnessHarmlessApart.crossRoot +
          (witnessHarmlessApart.a - witnessHarmlessApart.b) ^ 2) +
        1 / (witnessHarmlessApart.crossRoot + witnessHarmlessApart.ω ^ 2) -
        1 / (witnessHarmlessApart.crossRoot + witnessHarmlessApart.a ^ 2)) ∧
    (∃ ℓ : ℝ, 0 < ℓ ∧
      witnessHarmlessApart.isCharRoot ℓ (Complex.I * (witnessHarmlessApart.crossFreq : ℂ))) := by
  have hp := witnessHarmlessApart_params
  exact harmless_apart_package witnessHarmlessApart hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2

/-- Nonvacuous instantiation of the least critical delay `ℓ*` on `(n = 0.9, r = 0.5)`. -/
theorem witnessHarmlessApart_least_delay :
    ∃ ℓ : ℝ, 0 < ℓ ∧
      witnessHarmlessApart.isCharRoot ℓ (Complex.I * (witnessHarmlessApart.crossFreq : ℂ)) ∧
      ∀ ℓ' : ℝ, 0 ≤ ℓ' → ∀ ν' : ℝ,
        witnessHarmlessApart.isCharRoot ℓ' (Complex.I * (ν' : ℂ)) → ℓ ≤ ℓ' := by
  have hp := witnessHarmlessApart_params
  exact (harmless_apart_least_package witnessHarmlessApart hp.2.2.1 hp.2.2.2.2).2.2.2.2

/-- Exact closed-form row 2 witness:
    `a = 1, b = 7/10, ω = 1, κ = 1/2` (`n = 0.7, r = 0.5, y₊ = 0.16, ν = 0.4`). -/
noncomputable def witnessRow2 : Params where
  a := 1
  b := 7 / 10
  ω := 1
  κ := 1 / 2
  ha := by norm_num
  hb := by norm_num
  hω := by norm_num
  hκ := by norm_num

theorem witnessRow2_exact_crossing :
    witnessRow2.crossPoly (4 / 25) = 0 ∧
    witnessRow2.crossPolyDeriv (4 / 25) = 29 / 25 := by
  unfold Params.crossPoly Params.crossPolyDeriv Params.c1 Params.c0
    Params.n Params.r witnessRow2
  norm_num

theorem witnessRow2_params :
    witnessRow2.n = 7 / 10 ∧
    witnessRow2.r = 1 / 2 ∧
    witnessRow2.n < 1 ∧
    witnessRow2.r < 1 ∧
    1 < witnessRow2.n + witnessRow2.r := by
  unfold Params.n Params.r witnessRow2
  norm_num

/-- Instantiates `exists_unique_pos_crossRoot` on row 2 to identify `crossRoot = 4 / 25`. -/
theorem witnessRow2_crossRoot_eq : witnessRow2.crossRoot = 4 / 25 := by
  have hp := witnessRow2_params
  have hdiff : witnessRow2.n < 1 + witnessRow2.r := by linarith [hp.2.2.1, witnessRow2.r_pos]
  obtain ⟨y₀, _, hy₀_uniq⟩ := exists_unique_pos_crossRoot witnessRow2 hp.2.2.2.2 hdiff
  rw [hy₀_uniq witnessRow2.crossRoot
        ⟨crossRoot_pos witnessRow2 hp.2.2.2.2 hdiff,
         crossPoly_crossRoot witnessRow2 hp.2.2.2.2 hdiff⟩,
      hy₀_uniq (4 / 25) ⟨by norm_num, witnessRow2_exact_crossing.1⟩]

/-- Nonvacuous instantiation of Part (b) (`harmless_apart_package`) on row 2 `(n = 0.7, r = 0.5)`. -/
theorem witnessRow2_instantiated :
    (∀ s : ℂ, witnessRow2.isCharRoot 0 s → s.re < 0) ∧
    (∀ ℓ : ℝ, ¬ witnessRow2.isCharRoot ℓ 0) ∧
    (∃! y : ℝ, 0 < y ∧ witnessRow2.crossPoly y = 0) ∧
    (0 < 1 / (witnessRow2.crossRoot + (witnessRow2.a - witnessRow2.b) ^ 2) +
        1 / (witnessRow2.crossRoot + witnessRow2.ω ^ 2) -
        1 / (witnessRow2.crossRoot + witnessRow2.a ^ 2)) ∧
    (∃ ℓ : ℝ, 0 < ℓ ∧
      witnessRow2.isCharRoot ℓ (Complex.I * (witnessRow2.crossFreq : ℂ))) := by
  have hp := witnessRow2_params
  exact harmless_apart_package witnessRow2 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2

end Result20

/-! ## 10. Axiom Audit on Every Theorem and Public Lemma -/

#print axioms Result20.Params.n_nonneg
#print axioms Result20.Params.r_pos
#print axioms Result20.Params.b_eq_n_mul_a
#print axioms Result20.Params.κ_eq_r_mul_ω
#print axioms Result20.Params.charFun_eq_from_mode
#print axioms Result20.Params.charFun_divided
#print axioms Result20.charFun_at_zero
#print axioms Result20.no_zero_root_of_n_lt_one_add_r
#print axioms Result20.no_unstable_root_of_sum_le_one
#print axioms Result20.part_a_roots_strictly_stable
#print axioms Result20.charFun_zero_delay
#print axioms Result20.prompt_supply_of_n_lt_one
#print axioms Result20.zero_delay_roots_stable
#print axioms Result20.crossPoly_eq_factor
#print axioms Result20.normSq_imaginary_crossing
#print axioms Result20.c0_neg_of_threshold
#print axioms Result20.disc_pos_of_threshold
#print axioms Result20.crossRoot_pos
#print axioms Result20.crossPoly_crossRoot
#print axioms Result20.exists_unique_pos_crossRoot
#print axioms Result20.crossPolyDeriv_crossRoot_pos
#print axioms Result20.transversality_re_inv_eq
#print axioms Result20.transversality_re_inv_pos
#print axioms Result20.inv_ds_dell_eq
#print axioms Result20.re_inv_ds_dell_eq_at_imag
#print axioms Result20.crossFreq_pos
#print axioms Result20.crossFreq_sq
#print axioms Result20.charFun_conj
#print axioms Result20.isCharRoot_neg_imag
#print axioms Result20.isCharRoot_iff_phase
#print axioms Result20.norm_phaseRHS_eq_one
#print axioms Result20.exists_least_critical_delay
#print axioms Result20.exists_critical_delay
#print axioms Result20.harmless_apart_package_of_n_lt_one
#print axioms Result20.harmless_apart_package
#print axioms Result20.harmless_apart_least_package
#print axioms Result20.adaptive_expectations_n_lt_one
#print axioms Result20.supply_elasticity_asymmetry
#print axioms Result20.value_traders_threshold
#print axioms Result20.harmless_apart_triangle_nonempty
#print axioms Result20.witnessStable_n_add_r
#print axioms Result20.witnessStable_delay_independent
#print axioms Result20.witnessHarmlessApart_params
#print axioms Result20.witnessHarmlessApart_instantiated
#print axioms Result20.witnessHarmlessApart_least_delay
#print axioms Result20.witnessRow2_exact_crossing
#print axioms Result20.witnessRow2_params
#print axioms Result20.witnessRow2_crossRoot_eq
#print axioms Result20.witnessRow2_instantiated
