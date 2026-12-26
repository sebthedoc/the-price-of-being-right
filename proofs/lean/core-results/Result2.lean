import Mathlib

/-!
# Result 2: Hard to beat and still wrong

Formalization of the algebraic, equilibrium-curve, uniqueness/existence (IVT),
closed-form cubic, rent-capacity balance, small-rent `2/3` power law, `m → 1`
recovery of Result 1, and concrete numerical witness for Result 2 from
`s4_law.tex`:

* **Theorem 4.1 (`pa:thm:law`)** — the law for knowledge in parts:
  (i) uniqueness & existence of equilibrium parameter `y ∈ (1, ∞)` for every
      rent `0 < 2k < V₀ / m`, and non-existence for `2k ≥ V₀ / m`;
  (ii) exact parametric curve `(v, ζ, V/V₀, 2k/V₀)` and free-entry identity
       `V = Vᵢ + 2k` with `Vᵢ = θ v V₀`;
  (iii) small-rent asymptotic scaling
        `V / (((m - 1) * 2k)^(2/3) * V₀^(1/3)) → 3 / 2^(4/3)` as `k → 0⁺`,
        equivalently `V³ / ((m - 1)² * k² * V₀) → 27 / 4`.
* **Lemma 4.2 (`pa:lem:eq`)** — algebraic core of the equilibrium equation
  (`g (η + g) = κ²`, `v = η / (η + g)`, `V = Vᵢ + 2k`).
* **Lemma 4.3 (`pa:lem:rent`)** — rent-capacity balance
  `2k / V₀ = 2 ζ √(1 - V / V₀)` with `ζ = √θ a / (m κ)`.
* **Theorem 4.6 (`pa:thm:closed`)** — exact closed form: unique `y > 1` with
  `κ² / a² = (y - 1)(y + 1)² / 4`, formulas for `η, g, v`, reality of `J(iω)`
  on the imaginary axis, cubic reduction `s² = a² + E²(E - η)/(E + g)` with
  double root at `e₀ = a √y`, and uniqueness of the positive root `E > 0` for
  every `s > a`.

Note: Continuous-time filtering (Wiener formula in Lemma 4.2, innovation
process and stationary variance balance in Lemma 4.3) and complex-analytic
fixed-point / Liouville steps (Lemmas 4.4–4.5, Schwarz reflection and global
outer-function uniqueness in Theorem 4.6) are external inputs documented
separately in `PROOF_MAP.md` and `STATEMENT_CHECK.md`.
In this file, `free_entry_rent_identity` is a definitional rearrangement of
`zOf`, `zOf_eq_rent_balance` is an algebraic consistency check for the solved
curve `VOverV0`, and `rent_capacity_balance_iff` strengthens both into a
non-definitional uniqueness characterization of the balance system.
Similarly, `result1_exact_at_m_eq_one` is a pointwise algebraic check at
`m = 1` (not an instantiation of `yOfRent`, which requires `m > 1`).
This file is completely self-contained with zero `sorry`, zero `admit`, and
zero `native_decide`.
-/

noncomputable section

namespace Result2

open Real Filter Topology Set

/-! ## Section 1: Effective number of parts (`pa:eq:m`) -/

/-- Inverse effective number of parts `1 / m = (1 + (n - 1) ρ_W) / n`. -/
def invM (n ρ : ℝ) : ℝ := (1 + (n - 1) * ρ) / n

/-- Unforecastable share `θ = 1 - 1 / m`. -/
def theta (m : ℝ) : ℝ := 1 - 1 / m

lemma theta_pos {m : ℝ} (hm : 1 < m) : 0 < theta m := by
  unfold theta
  have hm_pos : 0 < m := by linarith
  have : 1 / m < 1 := (div_lt_one hm_pos).mpr hm
  linarith

lemma theta_lt_one {m : ℝ} (hm : 0 < m) : theta m < 1 := by
  unfold theta
  have : 0 < 1 / m := by positivity
  linarith

lemma theta_mul_m {m : ℝ} (hm : m ≠ 0) : theta m * m = m - 1 := by
  unfold theta
  field_simp [hm]

lemma theta_one : theta 1 = 0 := by
  unfold theta
  norm_num

lemma invM_bounds {n ρ : ℝ} (hn : 1 < n) (hρ_lo : -1 / (n - 1) < ρ) (hρ_hi : ρ < 1) :
    0 < invM n ρ ∧ invM n ρ < 1 := by
  have hn_pos : 0 < n := by linarith
  have hn1_pos : 0 < n - 1 := by linarith
  unfold invM
  constructor
  · apply div_pos _ hn_pos
    have hmul : -1 < (n - 1) * ρ := by
      have := mul_lt_mul_of_pos_left hρ_lo hn1_pos
      have hcalc : (n - 1) * (-1 / (n - 1)) = -1 := by field_simp [ne_of_gt hn1_pos]
      linarith
    linarith
  · rw [div_lt_one hn_pos]
    nlinarith

/-! ## Section 2: Closed-form parameters of Theorem 4.6 (`pa:thm:closed`) -/

/-- `κ² / a² = (y - 1)(y + 1)² / 4` (`pa:eq:y`). -/
def kappaSqOverASq (y : ℝ) : ℝ := (y - 1) * (y + 1) ^ 2 / 4

/-- `κ / a = (y + 1) √(y - 1) / 2`. -/
def kappaOverA (y : ℝ) : ℝ := (y + 1) * √(y - 1) / 2

/-- `e₀ = E(0) = a √y`. -/
def e0Of (a y : ℝ) : ℝ := a * √y

/-- `η = E(a) = a (3y + 1) / (2 √y)` (`pa:eq:Ng`). -/
def etaOf (a y : ℝ) : ℝ := a * (3 * y + 1) / (2 * √y)

/-- `g = a √y (y - 1) / 2` (`pa:eq:Ng`). -/
def gOf (a y : ℝ) : ℝ := a * √y * (y - 1) / 2

/-- `ς = a (y - 1) / (2 √y)` (`pa:eq:double`). -/
def varsigmaOf (a y : ℝ) : ℝ := a * (y - 1) / (2 * √y)

/-- `v = (3y + 1) / (y + 1)²` (`pa:eq:Ng`, `pa:eq:curve`). -/
def vOf (y : ℝ) : ℝ := (3 * y + 1) / (y + 1) ^ 2

lemma kappaOverA_pos {y : ℝ} (hy : 1 < y) : 0 < kappaOverA y := by
  unfold kappaOverA
  have h1 : 0 < y + 1 := by linarith
  have h2 : 0 < √(y - 1) := Real.sqrt_pos.mpr (by linarith)
  positivity

lemma kappaSqOverASq_pos {y : ℝ} (hy : 1 < y) : 0 < kappaSqOverASq y := by
  unfold kappaSqOverASq
  have h1 : 0 < y - 1 := by linarith
  have h2 : 0 < y + 1 := by linarith
  positivity

lemma kappaOverA_sq {y : ℝ} (hy : 1 ≤ y) : (kappaOverA y) ^ 2 = kappaSqOverASq y := by
  unfold kappaOverA kappaSqOverASq
  have hsq : (√(y - 1)) ^ 2 = y - 1 := Real.sq_sqrt (by linarith)
  nlinarith [hsq]

lemma eta_pos {a y : ℝ} (ha : 0 < a) (hy : 1 < y) : 0 < etaOf a y := by
  unfold etaOf
  have hy_pos : 0 < y := by linarith
  positivity

lemma g_pos {a y : ℝ} (ha : 0 < a) (hy : 1 < y) : 0 < gOf a y := by
  unfold gOf
  have h1 : 0 < y - 1 := by linarith
  have hy_pos : 0 < y := by linarith
  positivity

lemma varsigma_pos {a y : ℝ} (ha : 0 < a) (hy : 1 < y) : 0 < varsigmaOf a y := by
  unfold varsigmaOf
  have h1 : 0 < y - 1 := by linarith
  have hy_pos : 0 < y := by linarith
  positivity

lemma e0_pos {a y : ℝ} (ha : 0 < a) (hy : 1 < y) : 0 < e0Of a y := by
  unfold e0Of
  have hy_pos : 0 < y := by linarith
  positivity

lemma eta_add_g {a y : ℝ} (hy : 0 < y) :
    etaOf a y + gOf a y = a * (y + 1) ^ 2 / (2 * √y) := by
  unfold etaOf gOf
  have hsr : √y ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hy)
  have hsq : (√y) ^ 2 = y := Real.sq_sqrt (le_of_lt hy)
  field_simp [hsr]
  rw [hsq]
  ring

lemma g_mul_eta_add_g {a y : ℝ} (hy : 0 < y) :
    gOf a y * (etaOf a y + gOf a y) = a ^ 2 * kappaSqOverASq y := by
  rw [eta_add_g hy]
  unfold gOf kappaSqOverASq
  have hsr : √y ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hy)
  field_simp [hsr]
  ring

lemma v_eq_eta_div_eta_add_g {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    etaOf a y / (etaOf a y + gOf a y) = vOf y := by
  rw [eta_add_g hy]
  unfold etaOf vOf
  have hsr : √y ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hy)
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hy1 : (y + 1) ^ 2 ≠ 0 := by positivity
  field_simp [hsr, ha0, hy1]

lemma one_sub_v_eq_kappa_sq_div {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    1 - vOf y = (a ^ 2 * kappaSqOverASq y) / (etaOf a y + gOf a y) ^ 2 := by
  rw [← v_eq_eta_div_eta_add_g ha hy, ← g_mul_eta_add_g hy]
  have hpos : etaOf a y + gOf a y ≠ 0 := by
    rw [eta_add_g hy]
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hsr : √y ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hy)
    have hy1 : (y + 1) ^ 2 ≠ 0 := by positivity
    positivity
  field_simp [hpos]
  ring

lemma v_pos {y : ℝ} (hy : 1 < y) : 0 < vOf y := by
  unfold vOf
  have : 0 < 3 * y + 1 := by linarith
  have : 0 < y + 1 := by linarith
  positivity

lemma v_lt_one {y : ℝ} (hy : 1 < y) : vOf y < 1 := by
  unfold vOf
  rw [div_lt_one (by positivity)]
  nlinarith

lemma v_strictAntiOn : StrictAntiOn vOf (Ioi 1) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have h1 : 1 < y₁ := hy₁
  have h2 : 1 < y₂ := hy₂
  unfold vOf
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  set u := y₁ - 1
  set d := y₂ - y₁
  have hu : 0 < u := by dsimp [u]; linarith
  have hd : 0 < d := by dsimp [d]; linarith
  have hdiff : (3 * y₁ + 1) * (y₂ + 1) ^ 2 - (3 * y₂ + 1) * (y₁ + 1) ^ 2 =
      d * (3 * d * u + 4 * d + 3 * u ^ 2 + 8 * u + 4) := by
    dsimp [u, d]; ring
  have hpos : 0 < d * (3 * d * u + 4 * d + 3 * u ^ 2 + 8 * u + 4) := by positivity
  linarith

lemma eta_from_e0 {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    etaOf a y = (3 * (e0Of a y) ^ 2 + a ^ 2) / (2 * e0Of a y) := by
  unfold etaOf e0Of
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hsr : √y ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hy)
  have hsq : (√y) ^ 2 = y := Real.sq_sqrt (le_of_lt hy)
  field_simp [ha0, hsr]
  nlinarith [hsq]

lemma g_from_e0 {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    gOf a y = e0Of a y * ((e0Of a y) ^ 2 - a ^ 2) / (2 * a ^ 2) := by
  unfold gOf e0Of
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hsq : (√y) ^ 2 = y := Real.sq_sqrt (le_of_lt hy)
  field_simp [ha0]
  nlinarith [hsq]

lemma varsigma_lt_g {a y : ℝ} (ha : 0 < a) (hy : 1 < y) :
    varsigmaOf a y < gOf a y := by
  unfold varsigmaOf gOf
  have hy_pos : 0 < y := by linarith
  have hsr : 0 < √y := Real.sqrt_pos.mpr hy_pos
  have hsq : (√y) ^ 2 = y := Real.sq_sqrt (le_of_lt hy_pos)
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  have hRHS : a * √y * (y - 1) * (2 * √y) = 2 * a * y * (y - 1) := by
    calc a * √y * (y - 1) * (2 * √y) = 2 * a * (y - 1) * (√y) ^ 2 := by ring
      _ = 2 * a * (y - 1) * y := by rw [hsq]
      _ = 2 * a * y * (y - 1) := by ring
  rw [hRHS]
  have ha_y1 : 0 < 2 * a * (y - 1) := by
    have : 0 < y - 1 := by linarith
    positivity
  calc a * (y - 1) * 2 = 2 * a * (y - 1) * 1 := by ring
    _ < 2 * a * (y - 1) * y := mul_lt_mul_of_pos_left hy ha_y1
    _ = 2 * a * y * (y - 1) := by ring

lemma a_lt_e0 {a y : ℝ} (ha : 0 < a) (hy : 1 < y) : a < e0Of a y := by
  unfold e0Of
  have h1 : 1 < √y := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) hy
  nlinarith

lemma e0_lt_eta {a y : ℝ} (ha : 0 < a) (hy : 1 < y) : e0Of a y < etaOf a y := by
  unfold e0Of etaOf
  have hy_pos : 0 < y := by linarith
  have hsr : 0 < √y := Real.sqrt_pos.mpr hy_pos
  have hsq : (√y) ^ 2 = y := Real.sq_sqrt (le_of_lt hy_pos)
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [hsq]

/-! ### Cubic polynomial, double root, and auxiliary function `J` -/

/-- The cubic `P(E) = E³ - η E² + a² E + a² g` from Theorem 4.6. -/
def cubicPoly (a η g E : ℝ) : ℝ := E ^ 3 - η * E ^ 2 + a ^ 2 * E + a ^ 2 * g

/-- Exact double-root factorization `P(E) = (E - e₀)² (E + ς)` (`pa:eq:double`). -/
theorem cubic_factor {a y E : ℝ} (hy : 0 < y) :
    cubicPoly a (etaOf a y) (gOf a y) E =
      (E - e0Of a y) ^ 2 * (E + varsigmaOf a y) := by
  unfold cubicPoly etaOf gOf e0Of varsigmaOf
  have hsr : √y ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hy)
  have hsq : (√y) ^ 2 = y := Real.sq_sqrt (le_of_lt hy)
  have hcube : (√y) ^ 3 = y * √y := by
    calc (√y) ^ 3 = (√y) ^ 2 * √y := by ring
      _ = y * √y := by rw [hsq]
  field_simp [hsr]
  ring_nf
  rw [hcube, hsq]
  ring

/-- `e₀ = a √y` is a double root of `P(E)` (`P(e₀) = 0` and `P'(e₀) = 0`). -/
theorem cubic_double_root {a y : ℝ} (hy : 0 < y) :
    cubicPoly a (etaOf a y) (gOf a y) (e0Of a y) = 0 ∧
      3 * (e0Of a y) ^ 2 - 2 * etaOf a y * e0Of a y + a ^ 2 = 0 := by
  constructor
  · rw [cubic_factor hy]
    ring
  · unfold e0Of etaOf
    have hsr : √y ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hy)
    have hsq : (√y) ^ 2 = y := Real.sq_sqrt (le_of_lt hy)
    field_simp [hsr]
    nlinarith [hsq]

/-- `J(a) = η` for the auxiliary function of Theorem 4.6. -/
theorem J_at_a {a η g κ : ℝ} (hη : η ≠ 0) (hg : η + g ≠ 0) (hκ : g * (η + g) = κ ^ 2) :
    η + (a ^ 2 - a ^ 2) / η + κ ^ 2 / (η + g) - g = η := by
  rw [← hκ]
  field_simp [hη, hg]
  ring

/-- Algebraic equivalence between `J(s) = η` and the cubic equation `pa:eq:cubic`. -/
theorem J_eq_eta_iff_cubic {a η g κ s E : ℝ}
    (hE : E ≠ 0) (hW : E + g ≠ 0) (hκ : g * (η + g) = κ ^ 2) :
    E + (a ^ 2 - s ^ 2) / E + κ ^ 2 / (E + g) - g = η ↔
      s ^ 2 = a ^ 2 + E ^ 2 * (E - η) / (E + g) := by
  rw [← hκ]
  constructor
  · intro h
    have h1 : E * (E + g) * (E + (a ^ 2 - s ^ 2) / E + g * (η + g) / (E + g) - g) =
        E * (E + g) * η := by rw [h]
    have h2 : (a ^ 2 - s ^ 2) * (E + g) + E ^ 2 * (E - η) = 0 := by
      field_simp [hE, hW] at h1
      linarith
    have h3 : (s ^ 2 - a ^ 2) * (E + g) = E ^ 2 * (E - η) := by linarith
    field_simp [hW]
    linarith
  · intro h
    have h1 : (s ^ 2 - a ^ 2) * (E + g) = E ^ 2 * (E - η) := by
      have := congrArg (fun t => t * (E + g)) h
      field_simp [hW] at this
      linarith
    field_simp [hE, hW]
    linarith

/-- On the imaginary axis where `|E|² (1 - κ² / |W|²) = A` and `W = E + g`,
    `J(iω) = E + A / E + κ² / W - g` is purely real and equals
    `2 Re(E) + κ² g / |W|² - g` (key reality identity in Theorem 4.6). -/
theorem J_imag_axis_real (E : ℂ) (g κ A : ℝ)
    (hE : E ≠ 0) (hW : E + (g : ℂ) ≠ 0)
    (hA : Complex.normSq E * (1 - κ ^ 2 / Complex.normSq (E + (g : ℂ))) = A) :
    E + (A : ℂ) / E + (κ ^ 2 : ℂ) / (E + (g : ℂ)) - (g : ℂ) =
      ((2 * E.re + κ ^ 2 * g / Complex.normSq (E + (g : ℂ)) - g : ℝ) : ℂ) := by
  set W : ℂ := E + (g : ℂ)
  have hE_ns : (Complex.normSq E : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Complex.normSq_pos.mpr hE)
  have hW_ns : (Complex.normSq W : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Complex.normSq_pos.mpr hW)
  have hE_mul : E * starRingEnd ℂ E = (Complex.normSq E : ℂ) := Complex.mul_conj E
  have hW_mul : W * starRingEnd ℂ W = (Complex.normSq W : ℂ) := Complex.mul_conj W
  have hA_div : (A : ℂ) / E = starRingEnd ℂ E * (1 - (κ ^ 2 : ℂ) / (Complex.normSq W : ℂ)) := by
    rw [div_eq_iff hE]
    have hAc : (A : ℂ) = (Complex.normSq E : ℂ) * (1 - (κ ^ 2 : ℂ) / (Complex.normSq W : ℂ)) := by
      exact_mod_cast hA.symm
    rw [hAc, ← hE_mul]
    ring
  have hK_div : (κ ^ 2 : ℂ) / W = (κ ^ 2 : ℂ) * starRingEnd ℂ W / (Complex.normSq W : ℂ) := by
    rw [div_eq_div_iff hW hW_ns, ← hW_mul]
    ring
  have hre : E + starRingEnd ℂ E = ((2 * E.re : ℝ) : ℂ) := Complex.add_conj E
  have hsub : starRingEnd ℂ W - starRingEnd ℂ E = (g : ℂ) := by
    dsimp [W]
    simp
  rw [hA_div, hK_div]
  calc E + starRingEnd ℂ E * (1 - (κ ^ 2 : ℂ) / (Complex.normSq W : ℂ)) +
          (κ ^ 2 : ℂ) * starRingEnd ℂ W / (Complex.normSq W : ℂ) - (g : ℂ)
      = (E + starRingEnd ℂ E) +
          (κ ^ 2 : ℂ) * (starRingEnd ℂ W - starRingEnd ℂ E) / (Complex.normSq W : ℂ) - (g : ℂ) := by
        ring
    _ = ((2 * E.re : ℝ) : ℂ) + (κ ^ 2 : ℂ) * (g : ℂ) / (Complex.normSq W : ℂ) - (g : ℂ) := by
        rw [hre, hsub]
    _ = ((2 * E.re + κ ^ 2 * g / Complex.normSq W - g : ℝ) : ℂ) := by
        push_cast
        ring

/-- Factored right-hand side of `pa:eq:double`: `r(E) = (E - e₀)² (E + ς) / (E + g)`. -/
def cubicRHS (a y E : ℝ) : ℝ :=
  (E - e0Of a y) ^ 2 * (E + varsigmaOf a y) / (E + gOf a y)

lemma cubicRHS_eq_cubic {a y E : ℝ} (hy : 0 < y) (hW : E + gOf a y ≠ 0) :
    a ^ 2 + E ^ 2 * (E - etaOf a y) / (E + gOf a y) = cubicRHS a y E := by
  unfold cubicRHS
  rw [← cubic_factor hy]
  unfold cubicPoly
  field_simp [hW]
  ring

lemma cubicRHS_strictMonoOn {a y : ℝ} (ha : 0 < a) (hy : 1 < y) :
    StrictMonoOn (cubicRHS a y) (Ioi (e0Of a y)) := by
  intro E₁ hE₁ E₂ hE₂ hlt
  have h1 : e0Of a y < E₁ := hE₁
  have h2 : e0Of a y < E₂ := hE₂
  have he0_pos : 0 < e0Of a y := e0_pos ha hy
  have hsig_pos : 0 < varsigmaOf a y := varsigma_pos ha hy
  have hg_pos : 0 < gOf a y := g_pos ha hy
  have hsg : varsigmaOf a y < gOf a y := varsigma_lt_g ha hy
  unfold cubicRHS
  have hsq_lt : (E₁ - e0Of a y) ^ 2 < (E₂ - e0Of a y) ^ 2 := by nlinarith
  have hsq_pos : 0 < (E₁ - e0Of a y) ^ 2 := by positivity
  have hE1g_pos : 0 < E₁ + gOf a y := by linarith
  have hE2g_pos : 0 < E₂ + gOf a y := by linarith
  have hrat_lt : (E₁ + varsigmaOf a y) / (E₁ + gOf a y) <
      (E₂ + varsigmaOf a y) / (E₂ + gOf a y) := by
    rw [div_lt_div_iff₀ hE1g_pos hE2g_pos]
    nlinarith
  have hrat_pos : 0 < (E₁ + varsigmaOf a y) / (E₁ + gOf a y) := by
    exact div_pos (by linarith) hE1g_pos
  calc (E₁ - e0Of a y) ^ 2 * (E₁ + varsigmaOf a y) / (E₁ + gOf a y)
      = (E₁ - e0Of a y) ^ 2 * ((E₁ + varsigmaOf a y) / (E₁ + gOf a y)) := by ring
    _ < (E₂ - e0Of a y) ^ 2 * ((E₂ + varsigmaOf a y) / (E₂ + gOf a y)) := by
        nlinarith
    _ = (E₂ - e0Of a y) ^ 2 * (E₂ + varsigmaOf a y) / (E₂ + gOf a y) := by ring

/-- For every `s > a`, the closed-form cubic `pa:eq:cubic` has a unique positive root `E > 0`. -/
theorem cubic_unique_pos_root {a y s : ℝ} (ha : 0 < a) (hy : 1 < y) (hs : a < s) :
    ∃! E : ℝ, 0 < E ∧ s ^ 2 = a ^ 2 + E ^ 2 * (E - etaOf a y) / (E + gOf a y) := by
  have hy_pos : 0 < y := by linarith
  have he0_lt : e0Of a y < etaOf a y := e0_lt_eta ha hy
  have heta_pos : 0 < etaOf a y := eta_pos ha hy
  have hg_pos : 0 < gOf a y := g_pos ha hy
  have hs2_gt : a ^ 2 < s ^ 2 := by nlinarith
  -- Upper bracket B where f(B) ≥ s²
  set f : ℝ → ℝ := fun E => a ^ 2 + E ^ 2 * (E - etaOf a y) / (E + gOf a y)
  set B : ℝ := etaOf a y + gOf a y + s ^ 2 + 2
  have hB_ge : etaOf a y ≤ B := by dsimp [B]; linarith [sq_nonneg s]
  have hf_eta : f (etaOf a y) = a ^ 2 := by
    dsimp [f]
    ring
  have hf_B : s ^ 2 ≤ f B := by
    dsimp [f]
    have hBg : 0 < B + gOf a y := by dsimp [B]; positivity
    have hnum : s ^ 2 * (B + gOf a y) ≤ B ^ 2 * (B - etaOf a y) := by
      have h1 : s ^ 2 ≤ B - etaOf a y := by dsimp [B]; linarith
      have h2 : B + gOf a y ≤ 2 * B := by dsimp [B]; linarith [sq_nonneg s]
      have h3 : 2 ≤ B := by dsimp [B]; linarith [sq_nonneg s]
      have h4 : B + gOf a y ≤ B ^ 2 := by
        calc B + gOf a y ≤ 2 * B := h2
          _ ≤ B * B := by nlinarith
          _ = B ^ 2 := by ring
      calc s ^ 2 * (B + gOf a y)
          ≤ (B - etaOf a y) * (B + gOf a y) :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt hBg)
        _ ≤ (B - etaOf a y) * B ^ 2 :=
            mul_le_mul_of_nonneg_left h4 (by linarith)
        _ = B ^ 2 * (B - etaOf a y) := by ring
    have hdiv : s ^ 2 ≤ B ^ 2 * (B - etaOf a y) / (B + gOf a y) :=
      (le_div_iff₀ hBg).mpr hnum
    linarith [sq_nonneg a]
  have hcont : ContinuousOn f (Icc (etaOf a y) B) := by
    refine continuousOn_const.add ?_
    refine ContinuousOn.div ?_ ?_ ?_
    · exact (continuousOn_pow 2).mul (continuousOn_id.sub continuousOn_const)
    · exact continuousOn_id.add continuousOn_const
    · intro x hx
      have : etaOf a y ≤ x := hx.1
      change x + gOf a y ≠ 0
      linarith
  have hivt : s ^ 2 ∈ Icc (f (etaOf a y)) (f B) := by
    rw [hf_eta]
    exact ⟨le_of_lt hs2_gt, hf_B⟩
  obtain ⟨E, hE_mem, hE_eq⟩ := intermediate_value_Icc hB_ge hcont hivt
  refine ⟨E, ⟨lt_of_lt_of_le heta_pos hE_mem.1, hE_eq.symm⟩, ?_⟩
  rintro E' ⟨hE'_pos, hE'_eq⟩
  have hE_gt_eta : etaOf a y < E := by
    by_contra hle
    push Not at hle
    have hEq : E = etaOf a y := le_antisymm hle hE_mem.1
    rw [hEq, hf_eta] at hE_eq
    linarith
  have hE'_gt_eta : etaOf a y < E' := by
    by_contra hle
    push Not at hle
    have hneg : E' ^ 2 * (E' - etaOf a y) / (E' + gOf a y) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg
      · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg E') (by linarith)
      · linarith
    linarith
  have hr_eq : cubicRHS a y E' = cubicRHS a y E := by
    rw [← cubicRHS_eq_cubic hy_pos (by linarith), ← cubicRHS_eq_cubic hy_pos (by linarith)]
    linarith
  exact (cubicRHS_strictMonoOn ha hy).injOn
    (lt_trans he0_lt hE'_gt_eta) (lt_trans he0_lt hE_gt_eta) hr_eq

/-! ### Uniqueness and existence of `y > 1` from capacity `κ` (`pa:eq:y`) -/

lemma kappaSqOverASq_strictMonoOn : StrictMonoOn kappaSqOverASq (Ici 1) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have h1 : 1 ≤ y₁ := hy₁
  unfold kappaSqOverASq
  set u := y₁ - 1
  set d := y₂ - y₁
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hd : 0 < d := by dsimp [d]; linarith
  have hdiff : (y₂ - 1) * (y₂ + 1) ^ 2 - (y₁ - 1) * (y₁ + 1) ^ 2 =
      d * (d ^ 2 + 3 * d * u + 4 * d + 3 * u ^ 2 + 8 * u + 4) := by
    dsimp [u, d]; ring
  have hpos : 0 < d * (d ^ 2 + 3 * d * u + 4 * d + 3 * u ^ 2 + 8 * u + 4) := by positivity
  linarith

/-- For every `a > 0` and `κ > 0`, there is a unique `y > 1` satisfying `pa:eq:y`. -/
theorem existsUnique_y_of_kappa {a κ : ℝ} (ha : 0 < a) (hκ : 0 < κ) :
    ∃! y : ℝ, 1 < y ∧ κ ^ 2 / a ^ 2 = kappaSqOverASq y := by
  set t : ℝ := κ ^ 2 / a ^ 2
  have ht_pos : 0 < t := by dsimp [t]; positivity
  set B : ℝ := 1 + 4 * t
  have hB_ge : (1 : ℝ) ≤ B := by dsimp [B]; linarith
  have hf_1 : kappaSqOverASq 1 = 0 := by unfold kappaSqOverASq; norm_num
  have hf_B : t ≤ kappaSqOverASq B := by
    unfold kappaSqOverASq
    dsimp [B]
    nlinarith [sq_nonneg t]
  have hcont : ContinuousOn kappaSqOverASq (Icc 1 B) := by
    unfold kappaSqOverASq
    exact (((continuousOn_id.sub continuousOn_const).mul
      ((continuousOn_id.add continuousOn_const).pow 2)).div_const 4)
  have hivt : t ∈ Icc (kappaSqOverASq 1) (kappaSqOverASq B) := by
    rw [hf_1]; exact ⟨le_of_lt ht_pos, hf_B⟩
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc hB_ge hcont hivt
  have hy_gt : 1 < y := by
    by_contra hle
    push Not at hle
    have : y = 1 := le_antisymm hle hy_mem.1
    rw [this, hf_1] at hy_eq
    linarith
  refine ⟨y, ⟨hy_gt, hy_eq.symm⟩, ?_⟩
  rintro y' ⟨hy'_gt, hy'_eq⟩
  exact kappaSqOverASq_strictMonoOn.injOn (le_of_lt hy'_gt) (le_of_lt hy_gt) (by linarith)

/-- The quadratic `g (η + g) = κ²` (`pa:eq:E`) has a unique positive root `g > 0`. -/
theorem quadratic_g_unique_pos {η κ : ℝ} (hη : 0 < η) (hκ : 0 < κ) :
    ∃! g : ℝ, 0 < g ∧ g * (η + g) = κ ^ 2 := by
  set g0 : ℝ := (√(η ^ 2 + 4 * κ ^ 2) - η) / 2
  have hdisc : η ^ 2 < η ^ 2 + 4 * κ ^ 2 := by nlinarith
  have hsr_gt : η < √(η ^ 2 + 4 * κ ^ 2) := by
    calc η = √(η ^ 2) := (Real.sqrt_sq (le_of_lt hη)).symm
      _ < √(η ^ 2 + 4 * κ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg η) hdisc
  have hg0_pos : 0 < g0 := by dsimp [g0]; linarith
  have hsq : (√(η ^ 2 + 4 * κ ^ 2)) ^ 2 = η ^ 2 + 4 * κ ^ 2 := Real.sq_sqrt (by positivity)
  have hg0_eq : g0 * (η + g0) = κ ^ 2 := by
    dsimp [g0]
    nlinarith [hsq]
  refine ⟨g0, ⟨hg0_pos, hg0_eq⟩, ?_⟩
  rintro g ⟨hg_pos, hg_eq⟩
  nlinarith

/-! ## Section 3: Rent-capacity balance (`pa:lem:rent`) and curve (`pa:thm:law`) -/

/-- `ζ = 2 √θ / (m (y + 1) √(y - 1))` (`pa:eq:curve`). -/
def zetaOf (m y : ℝ) : ℝ := 2 * √(theta m) / (m * (y + 1) * √(y - 1))

/-- `V / V₀ = 1 - (√(ζ² + 1 - θ v) - ζ)²` (`pa:eq:curve`). -/
def VOverV0 (m y : ℝ) : ℝ :=
  1 - (√((zetaOf m y) ^ 2 + 1 - theta m * vOf y) - zetaOf m y) ^ 2

/-- Normalized rent `z = 2k / V₀ = V / V₀ - θ v` (`pa:eq:curve`). -/
def zOf (m y : ℝ) : ℝ := VOverV0 m y - theta m * vOf y

lemma zetaOf_pos {m y : ℝ} (hm : 1 < m) (hy : 1 < y) : 0 < zetaOf m y := by
  unfold zetaOf
  have hth : 0 < theta m := theta_pos hm
  have h1 : 0 < m := by linarith
  have h2 : 0 < y + 1 := by linarith
  have h3 : 0 < y - 1 := by linarith
  positivity

/-- Equivalence between `ζ` in Lemma 4.3 and `ζ` in Theorem 4.1 (`pa:eq:curve`). -/
lemma zetaOf_eq_rent {a m y : ℝ} (ha : 0 < a) (hy : 1 < y) :
    zetaOf m y = √(theta m) * a / (m * (a * kappaOverA y)) := by
  unfold zetaOf kappaOverA
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hsr : √(y - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  have hy1 : y + 1 ≠ 0 := by linarith
  field_simp [ha0, hsr, hy1]

lemma one_sub_theta_v_pos {m y : ℝ} (hm : 1 < m) (hy : 1 < y) :
    0 < 1 - theta m * vOf y := by
  have hth_pos : 0 < theta m := theta_pos hm
  have hth_lt : theta m < 1 := theta_lt_one (by linarith)
  have hv_pos : 0 < vOf y := v_pos hy
  have hv_lt : vOf y < 1 := v_lt_one hy
  nlinarith

lemma sqrt_one_sub_VOverV0 {m y : ℝ} (hm : 1 < m) (hy : 1 < y) :
    √(1 - VOverV0 m y) = √((zetaOf m y) ^ 2 + 1 - theta m * vOf y) - zetaOf m y := by
  have hpos : 0 < 1 - theta m * vOf y := one_sub_theta_v_pos hm hy
  have hu_pos : 0 < √((zetaOf m y) ^ 2 + 1 - theta m * vOf y) - zetaOf m y := by
    have hlt : (zetaOf m y) ^ 2 < (zetaOf m y) ^ 2 + 1 - theta m * vOf y := by linarith
    have hsr : zetaOf m y < √((zetaOf m y) ^ 2 + 1 - theta m * vOf y) := by
      have hz_pos : 0 < zetaOf m y := zetaOf_pos hm hy
      calc zetaOf m y = √((zetaOf m y) ^ 2) := (Real.sqrt_sq (le_of_lt hz_pos)).symm
        _ < √((zetaOf m y) ^ 2 + 1 - theta m * vOf y) :=
          Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    linarith
  unfold VOverV0
  rw [show 1 - (1 - (√((zetaOf m y) ^ 2 + 1 - theta m * vOf y) - zetaOf m y) ^ 2) =
      (√((zetaOf m y) ^ 2 + 1 - theta m * vOf y) - zetaOf m y) ^ 2 by ring]
  exact Real.sqrt_sq (le_of_lt hu_pos)

/-- Rent-capacity balance consistency check (algebraic core of Lemma 4.3 `pa:lem:rent`):
    the solved parametric curve satisfies `z = 2 ζ √(1 - V / V₀)`.
    (Does not derive the balance from the innovation process or stationary variance balance.) -/
theorem zOf_eq_rent_balance {m y : ℝ} (hm : 1 < m) (hy : 1 < y) :
    zOf m y = 2 * zetaOf m y * √(1 - VOverV0 m y) := by
  rw [sqrt_one_sub_VOverV0 hm hy]
  unfold zOf VOverV0
  have hpos : 0 ≤ (zetaOf m y) ^ 2 + 1 - theta m * vOf y := by
    linarith [sq_nonneg (zetaOf m y), one_sub_theta_v_pos hm hy]
  have hsq : (√((zetaOf m y) ^ 2 + 1 - theta m * vOf y)) ^ 2 =
      (zetaOf m y) ^ 2 + 1 - theta m * vOf y := Real.sq_sqrt hpos
  nlinarith [hsq]

lemma zOf_pos {m y : ℝ} (hm : 1 < m) (hy : 1 < y) : 0 < zOf m y := by
  rw [zOf_eq_rent_balance hm hy, sqrt_one_sub_VOverV0 hm hy]
  have hz_pos : 0 < zetaOf m y := zetaOf_pos hm hy
  have hpos : 0 < 1 - theta m * vOf y := one_sub_theta_v_pos hm hy
  have hu_pos : 0 < √((zetaOf m y) ^ 2 + 1 - theta m * vOf y) - zetaOf m y := by
    have hlt : (zetaOf m y) ^ 2 < (zetaOf m y) ^ 2 + 1 - theta m * vOf y := by linarith
    have hsr : zetaOf m y < √((zetaOf m y) ^ 2 + 1 - theta m * vOf y) := by
      calc zetaOf m y = √((zetaOf m y) ^ 2) := (Real.sqrt_sq (le_of_lt hz_pos)).symm
        _ < √((zetaOf m y) ^ 2 + 1 - theta m * vOf y) :=
          Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    linarith
  positivity

lemma VOverV0_eq_theta_v_add_z (m y : ℝ) :
    VOverV0 m y = theta m * vOf y + zOf m y := by
  unfold zOf; ring

lemma VOverV0_lt_one {m y : ℝ} (hm : 1 < m) (hy : 1 < y) : VOverV0 m y < 1 := by
  have hz := zOf_pos hm hy
  rw [zOf_eq_rent_balance hm hy] at hz
  have hzeta := zetaOf_pos hm hy
  have hsr : 0 < √(1 - VOverV0 m y) := by nlinarith
  have := Real.sqrt_pos.mp hsr
  linarith

/-- Free-entry rent identity (definitional rearrangement of `zOf`, Lemma 4.2 `pa:lem:eq`):
    `V = Vᵢ + 2k`. (Does not derive best-reply optimality or zero profit from primitives.) -/
theorem free_entry_rent_identity (m y V0 : ℝ) :
    VOverV0 m y * V0 = theta m * vOf y * V0 + zOf m y * V0 := by
  rw [VOverV0_eq_theta_v_add_z m y]
  ring

/-- Non-definitional uniqueness characterization of the Lemma 4.2 / Lemma 4.3
    free-entry and rent-capacity balance system: for any `m > 1` and `y > 1`,
    a pair `(V_ratio, z)` with `V_ratio ≤ 1` and `z ≥ 0` satisfies both
    `V_ratio = θ(m) v(y) + z` and `z = 2 ζ(m, y) √(1 - V_ratio)` if and only if
    it equals the solved parametric curve `(VOverV0 m y, zOf m y)`. -/
theorem rent_capacity_balance_iff {m y V_ratio z : ℝ} (hm : 1 < m) (hy : 1 < y)
    (hV_le : V_ratio ≤ 1) (hz_nn : 0 ≤ z) :
    (V_ratio = theta m * vOf y + z ∧ z = 2 * zetaOf m y * √(1 - V_ratio)) ↔
      (V_ratio = VOverV0 m y ∧ z = zOf m y) := by
  constructor
  · rintro ⟨h_free, h_bal⟩
    set u : ℝ := √(1 - V_ratio)
    set ζ : ℝ := zetaOf m y
    set S : ℝ := ζ ^ 2 + 1 - theta m * vOf y
    have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
    have hu_sq : u ^ 2 = 1 - V_ratio := Real.sq_sqrt (by linarith)
    have hζ_pos : 0 < ζ := zetaOf_pos hm hy
    have hquad : (u + ζ) ^ 2 = S := by
      dsimp [S]
      nlinarith [hu_sq, h_free, h_bal]
    have hu_add_nn : 0 ≤ u + ζ := by linarith
    have hsum_eq : u + ζ = √S := by
      rw [← hquad, Real.sqrt_sq hu_add_nn]
    have hu_eq : u = √S - ζ := by linarith
    have hV_eq : V_ratio = VOverV0 m y := by
      unfold VOverV0
      have : 1 - V_ratio = (√S - ζ) ^ 2 := by rw [← hu_eq, hu_sq]
      linarith
    have hz_eq : z = zOf m y := by
      rw [hV_eq] at h_free
      unfold zOf
      linarith
    exact ⟨hV_eq, hz_eq⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨VOverV0_eq_theta_v_add_z m y, zOf_eq_rent_balance hm hy⟩

/-- Exact identity `1 - v(y) = y (y - 1) / (y + 1)²` on the parametric curve. -/
lemma one_sub_vOf {y : ℝ} (hy : -1 < y) :
    1 - vOf y = y * (y - 1) / (y + 1) ^ 2 := by
  unfold vOf
  have hy1 : y + 1 ≠ 0 := by linarith
  field_simp [hy1]
  ring

/-- Exact two-sided parametric-curve bounds on `v(y) = (3y + 1)/(y + 1)²` for `y > 1`:
    `2/(y + 1) < v(y) < 3/(y + 1) < 3/y`. -/
theorem vOf_curve_bounds {y : ℝ} (hy : 1 < y) :
    2 / (y + 1) < vOf y ∧ vOf y < 3 / (y + 1) ∧ 3 / (y + 1) < 3 / y := by
  have hy_pos : 0 < y := by linarith
  have hy1_pos : 0 < y + 1 := by linarith
  unfold vOf
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ hy1_pos (by positivity)]; nlinarith
  · rw [div_lt_div_iff₀ (by positivity) hy1_pos]; nlinarith
  · rw [div_lt_div_iff₀ hy1_pos hy_pos]; nlinarith

/-- Exact error identity and `O(1/y)` bound for `y * v(y) → 3`:
    for all `y > 0`, `3 - y * v(y) = (5y + 3)/(y + 1)²` and `0 < 3 - y * v(y) < 5/y`. -/
theorem mul_vOf_error_bound {y : ℝ} (hy : 0 < y) :
    3 - y * vOf y = (5 * y + 3) / (y + 1) ^ 2 ∧
      0 < 3 - y * vOf y ∧ 3 - y * vOf y < 5 / y := by
  have hy1_pos : 0 < y + 1 := by linarith
  have hident : 3 - y * vOf y = (5 * y + 3) / (y + 1) ^ 2 := by
    unfold vOf
    have hy1 : (y + 1) ^ 2 ≠ 0 := by positivity
    field_simp [hy1]
    ring
  refine ⟨hident, ?_, ?_⟩
  · rw [hident]; positivity
  · rw [hident, div_lt_div_iff₀ (by positivity) hy]; nlinarith

/-- Exact upper bound on normalized rent along the curve: `z(m, y) < 2 ζ(m, y)`. -/
theorem zOf_lt_two_zetaOf {m y : ℝ} (hm : 1 < m) (hy : 1 < y) :
    zOf m y < 2 * zetaOf m y := by
  rw [zOf_eq_rent_balance hm hy]
  have hζ_pos : 0 < zetaOf m y := zetaOf_pos hm hy
  have hV_pos : 0 < VOverV0 m y := by
    rw [VOverV0_eq_theta_v_add_z m y]
    have := mul_pos (theta_pos hm) (v_pos hy)
    have := zOf_pos hm hy
    linarith
  have hsr_lt : √(1 - VOverV0 m y) < 1 := by
    calc √(1 - VOverV0 m y) < √1 :=
          Real.sqrt_lt_sqrt (by linarith [VOverV0_lt_one hm hy]) (by linarith)
      _ = 1 := Real.sqrt_one
  nlinarith

/-- Equation `pa:eq:one` from the proof of Theorem 4.1. -/
theorem eq_one_identity {a m y : ℝ} (ha : 0 < a) (hm : 1 < m) (hy : 1 < y) :
    m ^ 2 * (zOf m y) ^ 2 / (4 * theta m * a ^ 2) -
        (1 / (a ^ 2 * kappaSqOverASq y)) * (1 / m - zOf m y) =
      4 * theta m * y / (a ^ 2 * (y + 1) ^ 4) := by
  have hrent := zOf_eq_rent_balance hm hy
  have hV := VOverV0_lt_one hm hy
  have hsq : (zOf m y) ^ 2 = 4 * (zetaOf m y) ^ 2 * (1 - VOverV0 m y) := by
    rw [hrent]
    have h := Real.sq_sqrt (le_of_lt (sub_pos.mpr hV))
    nlinarith [h]
  have hth_pos : 0 < theta m := theta_pos hm
  have hzeta_sq : (zetaOf m y) ^ 2 =
      4 * theta m / (m ^ 2 * (y + 1) ^ 2 * (y - 1)) := by
    unfold zetaOf
    have hsr_th : (√(theta m)) ^ 2 = theta m := Real.sq_sqrt (le_of_lt hth_pos)
    have hsr_y : (√(y - 1)) ^ 2 = y - 1 := Real.sq_sqrt (by linarith)
    have hden : m * (y + 1) * √(y - 1) ≠ 0 := by
      have : 0 < m := by linarith
      have : 0 < y + 1 := by linarith
      have : 0 < √(y - 1) := Real.sqrt_pos.mpr (by linarith)
      positivity
    field_simp [hden]
    nlinarith [hsr_th, hsr_y]
  have hkap_eq : a ^ 2 * kappaSqOverASq y = a ^ 2 * (y - 1) * (y + 1) ^ 2 / 4 := by
    unfold kappaSqOverASq; ring
  have h1m : 1 - VOverV0 m y = (1 / m - zOf m y) + theta m * (1 - vOf y) := by
    unfold zOf theta; ring
  have h1mv : 1 - vOf y = y * (y - 1) / (y + 1) ^ 2 := by
    unfold vOf
    have hy1 : (y + 1) ^ 2 ≠ 0 := by positivity
    field_simp [hy1]
    ring
  rw [hsq, hzeta_sq, h1m, h1mv, hkap_eq]
  have hm0 : m ≠ 0 := by linarith
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hth0 : theta m ≠ 0 := ne_of_gt hth_pos
  have hy1 : y + 1 ≠ 0 := by linarith
  have hym1 : y - 1 ≠ 0 := by linarith
  field_simp [hm0, ha0, hth0, hy1, hym1]
  ring

/-- Helper bound `4 y / (y + 1)⁴ < 1 / 4` for `y > 1`. -/
lemma h_lt_quarter {y : ℝ} (hy : 1 < y) : 4 * y / (y + 1) ^ 4 < 1 / 4 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  set t := y - 1
  have ht : 0 < t := by dsimp [t]; linarith
  have hdiff : (y + 1) ^ 4 - 16 * y = t ^ 4 + 8 * t ^ 3 + 24 * t ^ 2 + 16 * t := by
    dsimp [t]; ring
  have hpos : 0 < t ^ 4 + 8 * t ^ 3 + 24 * t ^ 2 + 16 * t := by positivity
  linarith

/-- Helper strict monotonicity: `y ↦ 4 y / (y + 1)⁴` is strictly decreasing on `(1, ∞)`. -/
lemma h_strictAntiOn : StrictAntiOn (fun y : ℝ => 4 * y / (y + 1) ^ 4) (Ioi 1) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have h1 : 1 < y₁ := hy₁
  have h2 : 1 < y₂ := hy₂
  dsimp only
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  set u := y₁ - 1
  set d := y₂ - y₁
  have hu : 0 < u := by dsimp [u]; linarith
  have hd : 0 < d := by dsimp [d]; linarith
  have hdiff : y₁ * (y₂ + 1) ^ 4 - y₂ * (y₁ + 1) ^ 4 =
      d * (d ^ 3 * u + d ^ 3 + 4 * d ^ 2 * u ^ 2 + 12 * d ^ 2 * u + 8 * d ^ 2 +
        6 * d * u ^ 3 + 30 * d * u ^ 2 + 48 * d * u + 24 * d +
        3 * u ^ 4 + 20 * u ^ 3 + 48 * u ^ 2 + 48 * u + 16) := by
    dsimp [u, d]; ring
  have hpos : 0 < d * (d ^ 3 * u + d ^ 3 + 4 * d ^ 2 * u ^ 2 + 12 * d ^ 2 * u + 8 * d ^ 2 +
        6 * d * u ^ 3 + 30 * d * u ^ 2 + 48 * d * u + 24 * d +
        3 * u ^ 4 + 20 * u ^ 3 + 48 * u ^ 2 + 48 * u + 16) := by positivity
  linarith

/-- Every equilibrium satisfies `2k / V₀ < 1 / m` (no equilibrium for `2k ≥ V₀ / m`). -/
theorem zOf_lt_inv_m {m y : ℝ} (hm : 1 < m) (hy : 1 < y) : zOf m y < 1 / m := by
  by_contra hge
  push Not at hge
  have heq := eq_one_identity (a := 1) (by norm_num) hm hy
  have hth_pos : 0 < theta m := theta_pos hm
  have hth_lt : theta m < 1 := theta_lt_one (by linarith)
  have hkap_pos : 0 < kappaSqOverASq y := kappaSqOverASq_pos hy
  have hm_pos : 0 < m := by linarith
  -- LHS ≥ m² (1/m)² / (4 θ) = 1 / (4 θ)
  have hlhs_ge : 1 / (4 * theta m) ≤
      m ^ 2 * (zOf m y) ^ 2 / (4 * theta m * 1 ^ 2) -
        (1 / (1 ^ 2 * kappaSqOverASq y)) * (1 / m - zOf m y) := by
    have h1 : 0 ≤ (1 / (1 ^ 2 * kappaSqOverASq y)) * (zOf m y - 1 / m) := by
      apply mul_nonneg (by positivity) (by linarith)
    have h2 : (1 / m) ^ 2 ≤ (zOf m y) ^ 2 := by
      have : 0 < 1 / m := by positivity
      nlinarith
    have h3 : m ^ 2 * (1 / m) ^ 2 = 1 := by field_simp [ne_of_gt hm_pos]
    have h4 : 1 / (4 * theta m) ≤ m ^ 2 * (zOf m y) ^ 2 / (4 * theta m * 1 ^ 2) := by
      rw [show (4 * theta m * 1 ^ 2 : ℝ) = 4 * theta m by ring]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [h2, h3]
    linarith
  -- RHS < θ / 4 < 1 / (4 θ)
  have hrhs_lt : 4 * theta m * y / (1 ^ 2 * (y + 1) ^ 4) < 1 / (4 * theta m) := by
    have hh := h_lt_quarter hy
    have hstep1 : theta m * (4 * y / (y + 1) ^ 4) < theta m * (1 / 4) :=
      mul_lt_mul_of_pos_left hh hth_pos
    have hstep2 : theta m * (1 / 4) < 1 / (4 * theta m) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    have heq_r : 4 * theta m * y / (1 ^ 2 * (y + 1) ^ 4) =
        theta m * (4 * y / (y + 1) ^ 4) := by ring
    linarith
  linarith

/-- Non-existence of equilibrium for `2k ≥ V₀ / m` (Theorem 4.1 (i)). -/
theorem no_equilibrium_of_large_rent {m V0 k y : ℝ} (hm : 1 < m) (hV0 : 0 < V0)
    (hk : V0 / m ≤ 2 * k) (hy : 1 < y) : zOf m y ≠ 2 * k / V0 := by
  intro heq
  have hlt := zOf_lt_inv_m hm hy
  rw [heq] at hlt
  have : 1 / m ≤ 2 * k / V0 := by
    rw [div_le_div_iff₀ (by linarith) hV0]
    have hmul := (div_le_iff₀ (show 0 < m by linarith)).mp hk
    linarith
  linarith

/-- `z(y) = 2k / V₀` is strictly decreasing on `(1, ∞)`. -/
theorem zOf_strictAntiOn {m : ℝ} (hm : 1 < m) : StrictAntiOn (zOf m) (Ioi 1) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have h1 : 1 < y₁ := hy₁
  have h2 : 1 < y₂ := hy₂
  by_contra hge
  push Not at hge
  have heq₁ := eq_one_identity (a := 1) (by norm_num) hm h1
  have heq₂ := eq_one_identity (a := 1) (by norm_num) hm h2
  have hth_pos : 0 < theta m := theta_pos hm
  have hz₁_pos : 0 < zOf m y₁ := zOf_pos hm h1
  have hz₂_lt : zOf m y₂ < 1 / m := zOf_lt_inv_m hm h2
  have hkap₁_pos : 0 < kappaSqOverASq y₁ := kappaSqOverASq_pos h1
  have hkap_lt : kappaSqOverASq y₁ < kappaSqOverASq y₂ :=
    kappaSqOverASq_strictMonoOn (le_of_lt h1) (le_of_lt h2) hlt
  have hterm1 : m ^ 2 * (zOf m y₁) ^ 2 / (4 * theta m * 1 ^ 2) ≤
      m ^ 2 * (zOf m y₂) ^ 2 / (4 * theta m * 1 ^ 2) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : (zOf m y₁) ^ 2 ≤ (zOf m y₂) ^ 2 := by nlinarith
    nlinarith
  have hterm2 : (1 / (1 ^ 2 * kappaSqOverASq y₂)) * (1 / m - zOf m y₂) <
      (1 / (1 ^ 2 * kappaSqOverASq y₁)) * (1 / m - zOf m y₁) := by
    have hinv_lt : 1 / (1 ^ 2 * kappaSqOverASq y₂) < 1 / (1 ^ 2 * kappaSqOverASq y₁) := by
      apply one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hinv_pos : 0 < 1 / (1 ^ 2 * kappaSqOverASq y₁) := by positivity
    have hsub_pos : 0 < 1 / m - zOf m y₂ := by linarith
    have hsub_le : 1 / m - zOf m y₂ ≤ 1 / m - zOf m y₁ := by linarith
    calc (1 / (1 ^ 2 * kappaSqOverASq y₂)) * (1 / m - zOf m y₂)
        < (1 / (1 ^ 2 * kappaSqOverASq y₁)) * (1 / m - zOf m y₂) :=
          mul_lt_mul_of_pos_right hinv_lt hsub_pos
      _ ≤ (1 / (1 ^ 2 * kappaSqOverASq y₁)) * (1 / m - zOf m y₁) :=
          mul_le_mul_of_nonneg_left hsub_le (le_of_lt hinv_pos)
  have hrhs_lt : 4 * theta m * y₂ / (1 ^ 2 * (y₂ + 1) ^ 4) <
      4 * theta m * y₁ / (1 ^ 2 * (y₁ + 1) ^ 4) := by
    have hh := h_strictAntiOn h1 h2 hlt
    have := mul_lt_mul_of_pos_left hh hth_pos
    have hL : 4 * theta m * y₂ / (1 ^ 2 * (y₂ + 1) ^ 4) =
        theta m * (4 * y₂ / (y₂ + 1) ^ 4) := by ring
    have hR : 4 * theta m * y₁ / (1 ^ 2 * (y₁ + 1) ^ 4) =
        theta m * (4 * y₁ / (y₁ + 1) ^ 4) := by ring
    linarith
  linarith

/-! ### Continuity and boundary limits of `zOf m` -/

lemma continuousOn_zetaOf_pos {m : ℝ} (hm : 1 < m) : ContinuousOn (zetaOf m) (Ioi 1) := by
  unfold zetaOf
  refine continuousOn_const.div ?_ ?_
  · exact ((continuousOn_const.mul (continuousOn_id.add continuousOn_const)).mul
      ((continuousOn_id.sub continuousOn_const).sqrt))
  · intro y hy
    have h1 : 1 < y := hy
    have hm_pos : 0 < m := by linarith
    have hy1_pos : 0 < y + 1 := by linarith
    have hsr_pos : 0 < √(y - 1) := Real.sqrt_pos.mpr (by linarith)
    exact ne_of_gt (mul_pos (mul_pos hm_pos hy1_pos) hsr_pos)

lemma continuousOn_vOf : ContinuousOn vOf (Ioi 1) := by
  unfold vOf
  refine ((continuousOn_const.mul continuousOn_id).add continuousOn_const).div
    ((continuousOn_id.add continuousOn_const).pow 2) ?_
  intro y hy
  have h1 : 1 < y := hy
  exact ne_of_gt (sq_pos_of_pos (show 0 < y + 1 by linarith))

lemma continuousOn_VOverV0 {m : ℝ} (hm : 1 < m) : ContinuousOn (VOverV0 m) (Ioi 1) := by
  unfold VOverV0
  refine continuousOn_const.sub ?_
  refine ContinuousOn.pow ?_ 2
  refine ContinuousOn.sub ?_ (continuousOn_zetaOf_pos hm)
  exact ((((continuousOn_zetaOf_pos hm).pow 2).add continuousOn_const).sub
    (continuousOn_const.mul continuousOn_vOf)).sqrt

lemma continuousOn_zOf {m : ℝ} (hm : 1 < m) : ContinuousOn (zOf m) (Ioi 1) := by
  unfold zOf
  exact (continuousOn_VOverV0 hm).sub (continuousOn_const.mul continuousOn_vOf)

/-- As `y → ∞`, `v(y) → 0`. -/
lemma tendsto_vOf_atTop : Tendsto vOf atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => (3 * y + 1) / (y + 1) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun y : ℝ => 4 / y) atTop (𝓝 0) by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (4 : ℝ))).mul tendsto_inv_atTop_zero) ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with y hy
      positivity
    · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with y hy
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith
  exact h1

/-- As `y → ∞`, `y * v(y) → 3`. -/
lemma tendsto_mul_vOf_atTop : Tendsto (fun y : ℝ => y * vOf y) atTop (𝓝 3) := by
  have heq : ∀ᶠ y : ℝ in atTop, y * vOf y = (3 + 1 / y) / (1 + 1 / y) ^ 2 := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with y hy
    unfold vOf
    have hy0 : y ≠ 0 := ne_of_gt hy
    field_simp [hy0]
  refine (tendsto_congr' heq).mpr ?_
  have hinv : Tendsto (fun y : ℝ => 1 / y) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  have hnum : Tendsto (fun y : ℝ => 3 + 1 / y) atTop (𝓝 (3 + 0)) :=
    tendsto_const_nhds.add hinv
  have hden : Tendsto (fun y : ℝ => (1 + 1 / y) ^ 2) atTop (𝓝 ((1 + 0) ^ 2)) :=
    (tendsto_const_nhds.add hinv).pow 2
  have hdiv := hnum.div hden (by norm_num)
  simpa [Pi.div_def] using hdiv

/-- As `y → ∞`, `y^(3/2) * ζ(y) → 2 √θ / m`. -/
lemma tendsto_rpow_zetaOf_atTop {m : ℝ} (hm : 1 < m) :
    Tendsto (fun y : ℝ => y ^ ((3 : ℝ) / 2) * zetaOf m y) atTop
      (𝓝 (2 * √(theta m) / m)) := by
  have heq : ∀ᶠ y : ℝ in atTop,
      y ^ ((3 : ℝ) / 2) * zetaOf m y =
        (2 * √(theta m) / m) / ((1 + 1 / y) * √(1 - 1 / y)) := by
    filter_upwards [Filter.eventually_gt_atTop 1] with y hy
    have hy_pos : 0 < y := by linarith
    have hy0 : y ≠ 0 := ne_of_gt hy_pos
    have hm0 : m ≠ 0 := by linarith
    have hrpow : y ^ ((3 : ℝ) / 2) = y * √y := by
      rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hy_pos,
        Real.rpow_one, Real.sqrt_eq_rpow]
    have hsr : √(y - 1) = √y * √(1 - 1 / y) := by
      rw [← Real.sqrt_mul (le_of_lt hy_pos)]
      congr 1
      field_simp [hy0]
    unfold zetaOf
    rw [hrpow, hsr]
    have hsry : √y ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hy_pos)
    have hsr1 : √(1 - 1 / y) ≠ 0 := by
      refine ne_of_gt (Real.sqrt_pos.mpr ?_)
      have : 1 / y < 1 := (div_lt_one hy_pos).mpr hy
      linarith
    have hy1 : 1 + 1 / y ≠ 0 := by positivity
    field_simp [hy0, hm0, hsry, hsr1, hy1]
  refine (tendsto_congr' heq).mpr ?_
  have hinv : Tendsto (fun y : ℝ => 1 / y) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  have hden : Tendsto (fun y : ℝ => (1 + 1 / y) * √(1 - 1 / y)) atTop
      (𝓝 ((1 + 0) * √(1 - 0))) :=
    (tendsto_const_nhds.add hinv).mul ((tendsto_const_nhds.sub hinv).sqrt)
  have hdiv := (tendsto_const_nhds (x := 2 * √(theta m) / m)).div hden (by norm_num)
  simpa [Pi.div_def] using hdiv

/-- As `y → ∞`, `ζ(y) → 0`. -/
lemma tendsto_zetaOf_atTop {m : ℝ} (hm : 1 < m) : Tendsto (zetaOf m) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun y : ℝ => (2 * √(theta m) / m) / y) atTop (𝓝 0) by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := 2 * √(theta m) / m)).mul tendsto_inv_atTop_zero) ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with y hy
    exact le_of_lt (zetaOf_pos hm hy)
  · filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with y hy
    unfold zetaOf
    have hm_pos : 0 < m := by linarith
    have hth_pos : 0 < theta m := theta_pos hm
    have hsr_ge : 1 ≤ √(y - 1) := by
      calc (1 : ℝ) = √1 := by simp
        _ ≤ √(y - 1) := Real.sqrt_le_sqrt (by linarith)
    have hnum_nonneg : 0 ≤ 2 * √(theta m) := by positivity
    calc 2 * √(theta m) / (m * (y + 1) * √(y - 1))
        ≤ 2 * √(theta m) / (m * y * 1) := by
          apply div_le_div_of_nonneg_left hnum_nonneg (by positivity)
          have h1 : m * y ≤ m * (y + 1) := by nlinarith
          have h2 : m * y * 1 ≤ m * (y + 1) * √(y - 1) := by
            calc m * y * 1 = m * y := by ring
              _ ≤ m * (y + 1) := h1
              _ = m * (y + 1) * 1 := by ring
              _ ≤ m * (y + 1) * √(y - 1) :=
                mul_le_mul_of_nonneg_left hsr_ge (by positivity)
          exact h2
      _ = (2 * √(theta m) / m) / y := by ring

/-- As `y → ∞`, `V(y) / V₀ → 0`. -/
lemma tendsto_VOverV0_atTop {m : ℝ} (hm : 1 < m) : Tendsto (VOverV0 m) atTop (𝓝 0) := by
  unfold VOverV0
  have hz := tendsto_zetaOf_atTop hm
  have hv := tendsto_vOf_atTop
  have hinner : Tendsto (fun y => (zetaOf m y) ^ 2 + 1 - theta m * vOf y) atTop
      (𝓝 (0 ^ 2 + 1 - theta m * 0)) :=
    ((hz.pow 2).add tendsto_const_nhds).sub (tendsto_const_nhds.mul hv)
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ((hinner.sqrt.sub hz).pow 2)
  simpa using h

/-- As `y → ∞`, `z(y) = 2k / V₀ → 0`. -/
theorem tendsto_zOf_atTop {m : ℝ} (hm : 1 < m) : Tendsto (zOf m) atTop (𝓝 0) := by
  unfold zOf
  have h := (tendsto_VOverV0_atTop hm).sub
    ((tendsto_const_nhds (x := theta m)).mul tendsto_vOf_atTop)
  simpa using h

/-- As `y → 1⁺`, `v(y) → 1`. -/
lemma tendsto_vOf_one : Tendsto vOf (𝓝[>] 1) (𝓝 1) := by
  have hcont : ContinuousAt vOf 1 := by
    unfold vOf
    refine ((continuousAt_const.mul continuousAt_id).add continuousAt_const).div
      ((continuousAt_id.add continuousAt_const).pow 2) (by norm_num : ((1 : ℝ) + 1) ^ 2 ≠ 0)
  have hval : vOf 1 = 1 := by unfold vOf; norm_num
  simpa [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- As `y → 1⁺`, `z(y) = 2k / V₀ → 1 / m`. -/
theorem tendsto_zOf_one {m : ℝ} (hm : 1 < m) : Tendsto (zOf m) (𝓝[>] 1) (𝓝 (1 / m)) := by
  -- Use `u = √(ζ² + c) - ζ = c / (√(ζ² + c) + ζ) → 0` as `ζ → ∞`
  have hzeta_top : Tendsto (zetaOf m) (𝓝[>] 1) atTop := by
    rw [tendsto_atTop]
    intro M
    by_cases hM : M ≤ 0
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact le_trans hM (le_of_lt (zetaOf_pos hm hy))
    · push Not at hM
      have hth_pos : 0 < theta m := theta_pos hm
      have hm_pos : 0 < m := by linarith
      set δ : ℝ := (2 * √(theta m) / (3 * m * M)) ^ 2
      have hδ_pos : 0 < δ := by positivity
      filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < min 2 (1 + δ) by
        exact lt_min (by norm_num) (by linarith))] with y hy
      have hy_gt : 1 < y := hy.1
      have hy_lt2 : y < 2 := lt_of_lt_of_le hy.2 (min_le_left _ _)
      have hy_ltδ : y < 1 + δ := lt_of_lt_of_le hy.2 (min_le_right _ _)
      have hsr_le : √(y - 1) ≤ 2 * √(theta m) / (3 * m * M) := by
        calc √(y - 1) ≤ √δ := Real.sqrt_le_sqrt (by linarith)
          _ = 2 * √(theta m) / (3 * m * M) := Real.sqrt_sq (by positivity)
      unfold zetaOf
      rw [le_div_iff₀ (by
        have : 0 < √(y - 1) := Real.sqrt_pos.mpr (by linarith)
        positivity)]
      have hmul : m * (y + 1) * √(y - 1) ≤ m * 3 * (2 * √(theta m) / (3 * m * M)) := by
        have hsr_nn : 0 ≤ √(y - 1) := Real.sqrt_nonneg _
        have h1 : m * (y + 1) ≤ m * 3 := by nlinarith
        exact mul_le_mul h1 hsr_le hsr_nn (by positivity)
      calc M * (m * (y + 1) * √(y - 1))
          ≤ M * (m * 3 * (2 * √(theta m) / (3 * m * M))) := by nlinarith
        _ = 2 * √(theta m) := by field_simp [ne_of_gt hm_pos, ne_of_gt hM]
  have hV_one : Tendsto (VOverV0 m) (𝓝[>] 1) (𝓝 1) := by
    have hupper : ∀ᶠ y in 𝓝[>] 1,
        0 ≤ √((zetaOf m y) ^ 2 + 1 - theta m * vOf y) - zetaOf m y ∧
        √((zetaOf m y) ^ 2 + 1 - theta m * vOf y) - zetaOf m y ≤ 1 / zetaOf m y := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hz_pos : 0 < zetaOf m y := zetaOf_pos hm hy
      have hc_pos : 0 < 1 - theta m * vOf y := one_sub_theta_v_pos hm hy
      have hc_lt : 1 - theta m * vOf y < 1 := by
        have : 0 < theta m * vOf y := mul_pos (theta_pos hm) (v_pos hy)
        linarith
      have hsr_gt : zetaOf m y < √((zetaOf m y) ^ 2 + 1 - theta m * vOf y) := by
        calc zetaOf m y = √((zetaOf m y) ^ 2) := (Real.sqrt_sq (le_of_lt hz_pos)).symm
          _ < √((zetaOf m y) ^ 2 + 1 - theta m * vOf y) :=
            Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      constructor
      · linarith
      · have hsq : (√((zetaOf m y) ^ 2 + 1 - theta m * vOf y)) ^ 2 =
            (zetaOf m y) ^ 2 + 1 - theta m * vOf y := Real.sq_sqrt (by nlinarith)
        have hrat : (√((zetaOf m y) ^ 2 + 1 - theta m * vOf y) - zetaOf m y) *
            (√((zetaOf m y) ^ 2 + 1 - theta m * vOf y) + zetaOf m y) =
            1 - theta m * vOf y := by nlinarith [hsq]
        rw [le_div_iff₀ hz_pos]
        nlinarith [hrat, hsr_gt, hc_lt]
    have hu_zero : Tendsto (fun y => √((zetaOf m y) ^ 2 + 1 - theta m * vOf y) - zetaOf m y)
        (𝓝[>] 1) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by
          have hc : Tendsto (fun y => (zetaOf m y)⁻¹) (𝓝[>] 1) (𝓝 0) :=
            tendsto_inv_atTop_zero.comp hzeta_top
          simpa [one_div] using hc)
        (hupper.mono (fun _ h => h.1))
        (hupper.mono (fun _ h => h.2))
    unfold VOverV0
    simpa using tendsto_const_nhds.sub (hu_zero.pow 2)
  unfold zOf
  have h := hV_one.sub ((tendsto_const_nhds (x := theta m)).mul tendsto_vOf_one)
  have hlim : 1 - theta m * 1 = 1 / m := by unfold theta; ring
  rw [hlim] at h
  exact h

/-- **Theorem 4.1 (i)–(ii) (`pa:thm:law`)**: For every `m > 1`, `V₀ > 0`, and rent
    with `0 < 2k < V₀ / m`, there exists a unique equilibrium parameter `y > 1`
    such that `zOf m y = 2k / V₀`. -/
theorem existsUnique_y_of_rent {m V0 k : ℝ} (hm : 1 < m) (hV0 : 0 < V0)
    (hk_pos : 0 < 2 * k) (hk_lt : 2 * k < V0 / m) :
    ∃! y : ℝ, 1 < y ∧ zOf m y = 2 * k / V0 := by
  set zt : ℝ := 2 * k / V0
  have hzt_pos : 0 < zt := by dsimp [zt]; positivity
  have hzt_lt : zt < 1 / m := by
    dsimp [zt]
    rw [div_lt_div_iff₀ hV0 (by linarith)]
    have hmul := (lt_div_iff₀ (show 0 < m by linarith)).mp hk_lt
    linarith
  -- Find a ∈ (1, ∞) with zt < zOf m a
  have hnear1 : ∀ᶠ y in 𝓝[>] 1, zt < zOf m y :=
    (tendsto_zOf_one hm).eventually (Ioi_mem_nhds hzt_lt)
  obtain ⟨y₁, hy₁_val, hy₁_gt⟩ := (hnear1.and self_mem_nhdsWithin).exists
  -- Find b ∈ (y₁, ∞) with zOf m b < zt
  have hfar : ∀ᶠ y in atTop, zOf m y < zt :=
    (tendsto_zOf_atTop hm).eventually (Iio_mem_nhds hzt_pos)
  obtain ⟨y₂, hy₂_val, hy₂_gt⟩ := (hfar.and (Filter.eventually_gt_atTop y₁)).exists
  -- Apply IVT to `-zOf m` on `[y₁, y₂]`
  have hcont : ContinuousOn (fun y => -zOf m y) (Icc y₁ y₂) :=
    ((continuousOn_zOf hm).mono (fun y hy => by
      have : y₁ ≤ y := hy.1
      exact lt_of_lt_of_le hy₁_gt this)).neg
  have hivt : -zt ∈ Icc (-zOf m y₁) (-zOf m y₂) := ⟨by linarith, by linarith⟩
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc (le_of_lt hy₂_gt) hcont hivt
  have hy_gt : 1 < y := lt_of_lt_of_le hy₁_gt hy_mem.1
  have hz_eq : zOf m y = zt := by linarith
  refine ⟨y, ⟨hy_gt, hz_eq⟩, ?_⟩
  rintro y' ⟨hy'_gt, hy'_eq⟩
  exact (zOf_strictAntiOn hm).injOn hy'_gt hy_gt (by linarith)

/-- Equilibrium parameter `y(k)` selected uniquely by `existsUnique_y_of_rent`. -/
def yOfRent (m V0 k : ℝ) : ℝ :=
  if h : 1 < m ∧ 0 < V0 ∧ 0 < 2 * k ∧ 2 * k < V0 / m then
    (existsUnique_y_of_rent h.1 h.2.1 h.2.2.1 h.2.2.2).choose
  else 2

lemma yOfRent_spec {m V0 k : ℝ} (hm : 1 < m) (hV0 : 0 < V0)
    (hk_pos : 0 < 2 * k) (hk_lt : 2 * k < V0 / m) :
    1 < yOfRent m V0 k ∧ zOf m (yOfRent m V0 k) = 2 * k / V0 := by
  unfold yOfRent
  rw [dite_eq_left ⟨hm, hV0, hk_pos, hk_lt⟩]
  exact (existsUnique_y_of_rent hm hV0 hk_pos hk_lt).choose_spec.1

/-- As `k → 0⁺`, the unique equilibrium parameter `yOfRent m V0 k → +∞`. -/
lemma tendsto_yOfRent_atTop {m V0 : ℝ} (hm : 1 < m) (hV0 : 0 < V0) :
    Tendsto (yOfRent m V0) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro M
  set M' : ℝ := max M 2
  have hM'_gt : 1 < M' := lt_of_lt_of_le (by norm_num) (le_max_right M 2)
  have hzM_pos : 0 < zOf m M' := zOf_pos hm hM'_gt
  set δ : ℝ := min (V0 / (2 * m)) (zOf m M' * V0 / 2)
  have hδ_pos : 0 < δ := by
    have : 0 < m := by linarith
    positivity
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with k hk
  have hk_pos : 0 < k := hk.1
  have hk_lt_half : k < V0 / (2 * m) := lt_of_lt_of_le hk.2 (min_le_left _ _)
  have hk_lt_z : k < zOf m M' * V0 / 2 := lt_of_lt_of_le hk.2 (min_le_right _ _)
  have h2k_lt : 2 * k < V0 / m := by
    have : 2 * (V0 / (2 * m)) = V0 / m := by field_simp [show m ≠ 0 by linarith]
    linarith
  obtain ⟨hy_gt, hz_eq⟩ := yOfRent_spec hm hV0 (by linarith) h2k_lt
  have hzy_lt : zOf m (yOfRent m V0 k) < zOf m M' := by
    rw [hz_eq, div_lt_iff₀ hV0]
    linarith
  have hM'_lt : M' < yOfRent m V0 k := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with h | h
    · rw [h] at hzy_lt; exact lt_irrefl _ hzy_lt
    · exact absurd hzy_lt (not_lt.mpr (le_of_lt (zOf_strictAntiOn hm hy_gt hM'_gt h)))
  exact le_trans (le_max_left M 2) (le_of_lt hM'_lt)

/-! ## Section 4: Small-rent asymptotic scaling (`pa:thm:law` (iii), `pa:eq:third`) -/

/-- The asymptotic constant `3 / 2^(4/3) ≈ 1.19055`. -/
def asymConst : ℝ := 3 / (2 : ℝ) ^ ((4 : ℝ) / 3)

/-- Exact cubed constant identity: `4 * (3 / 2^(4/3))³ = 27 / 4`. -/
theorem asymConst_cube : 4 * asymConst ^ 3 = 27 / 4 := by
  unfold asymConst
  have hpow : ((2 : ℝ) ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) = 16 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [div_pow, hpow]
  norm_num

/-- Key limit: `y^(3/2) * z(y) → 4 √θ / m` as `y → ∞`. -/
lemma tendsto_rpow_zOf_atTop {m : ℝ} (hm : 1 < m) :
    Tendsto (fun y : ℝ => y ^ ((3 : ℝ) / 2) * zOf m y) atTop
      (𝓝 (4 * √(theta m) / m)) := by
  have heq : ∀ᶠ y : ℝ in atTop,
      y ^ ((3 : ℝ) / 2) * zOf m y =
        2 * (y ^ ((3 : ℝ) / 2) * zetaOf m y) * √(1 - VOverV0 m y) := by
    filter_upwards [Filter.eventually_gt_atTop 1] with y hy
    rw [zOf_eq_rent_balance hm hy]
    ring
  refine (tendsto_congr' heq).mpr ?_
  have h1 := tendsto_rpow_zetaOf_atTop hm
  have h2 : Tendsto (fun y => √(1 - VOverV0 m y)) atTop (𝓝 √(1 - 0)) :=
    (tendsto_const_nhds.sub (tendsto_VOverV0_atTop hm)).sqrt
  have h := ((tendsto_const_nhds (x := (2 : ℝ))).mul h1).mul h2
  convert h using 1
  norm_num
  ring

/-- **Theorem 4.1 (iii) along `y → ∞`**:
    `(V / V₀) / ((m - 1) z)^(2/3) → 3 / 2^(4/3)`. -/
theorem tendsto_small_rent_y {m : ℝ} (hm : 1 < m) :
    Tendsto (fun y : ℝ => VOverV0 m y / ((m - 1) * zOf m y) ^ ((2 : ℝ) / 3))
      atTop (𝓝 asymConst) := by
  have hm_pos : 0 < m := by linarith
  have hth_pos : 0 < theta m := theta_pos hm
  have hpart1 : Tendsto (fun y : ℝ =>
      theta m * (y * vOf y) / ((m - 1) * (y ^ ((3 : ℝ) / 2) * zOf m y)) ^ ((2 : ℝ) / 3))
      atTop (𝓝 asymConst) := by
    have hnum : Tendsto (fun y : ℝ => theta m * (y * vOf y)) atTop (𝓝 (theta m * 3)) :=
      tendsto_const_nhds.mul tendsto_mul_vOf_atTop
    have hbase : Tendsto (fun y : ℝ => (m - 1) * (y ^ ((3 : ℝ) / 2) * zOf m y)) atTop
        (𝓝 ((m - 1) * (4 * √(theta m) / m))) :=
      tendsto_const_nhds.mul (tendsto_rpow_zOf_atTop hm)
    have hlim_pos : 0 < (m - 1) * (4 * √(theta m) / m) := by
      have : 0 < m - 1 := by linarith
      positivity
    have hden : Tendsto (fun y : ℝ =>
        ((m - 1) * (y ^ ((3 : ℝ) / 2) * zOf m y)) ^ ((2 : ℝ) / 3))
        atTop (𝓝 (((m - 1) * (4 * √(theta m) / m)) ^ ((2 : ℝ) / 3))) :=
      hbase.rpow_const (Or.inl (ne_of_gt hlim_pos))
    have hdiv := hnum.div hden (ne_of_gt (Real.rpow_pos_of_pos hlim_pos _))
    convert hdiv using 1
    -- Algebraic simplification: 3 θ / ((m - 1) * 4 √θ / m)^(2/3) = 3 / 2^(4/3)
    have hbase_eq : (m - 1) * (4 * √(theta m) / m) = 4 * (theta m) ^ ((3 : ℝ) / 2) := by
      rw [← theta_mul_m (ne_of_gt hm_pos)]
      have hsr : (theta m) ^ ((3 : ℝ) / 2) = theta m * √(theta m) := by
        rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hth_pos,
          Real.rpow_one, Real.sqrt_eq_rpow]
      rw [hsr]
      field_simp [ne_of_gt hm_pos]
    rw [hbase_eq, Real.mul_rpow (by norm_num) (Real.rpow_nonneg (le_of_lt hth_pos) _),
      ← Real.rpow_mul (le_of_lt hth_pos)]
    have h4 : (4 : ℝ) ^ ((2 : ℝ) / 3) = (2 : ℝ) ^ ((4 : ℝ) / 3) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hth_exp : ((3 : ℝ) / 2) * ((2 : ℝ) / 3) = 1 := by norm_num
    rw [h4, hth_exp, Real.rpow_one]
    unfold asymConst
    field_simp [ne_of_gt hth_pos]
  have hpart2 : Tendsto (fun y : ℝ =>
      zOf m y / ((m - 1) * zOf m y) ^ ((2 : ℝ) / 3)) atTop (𝓝 0) := by
    have heq2 : ∀ᶠ y : ℝ in atTop,
        zOf m y / ((m - 1) * zOf m y) ^ ((2 : ℝ) / 3) =
          (zOf m y) ^ ((1 : ℝ) / 3) / (m - 1) ^ ((2 : ℝ) / 3) := by
      filter_upwards [Filter.eventually_gt_atTop 1] with y hy
      have hz_pos : 0 < zOf m y := zOf_pos hm hy
      have hm1_pos : 0 < m - 1 := by linarith
      rw [Real.mul_rpow (le_of_lt hm1_pos) (le_of_lt hz_pos)]
      have hz_split : zOf m y = (zOf m y) ^ ((1 : ℝ) / 3) * (zOf m y) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_add hz_pos]
        norm_num
      have hz23 : (zOf m y) ^ ((2 : ℝ) / 3) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hz_pos _)
      calc zOf m y / ((m - 1) ^ ((2 : ℝ) / 3) * (zOf m y) ^ ((2 : ℝ) / 3))
          = ((zOf m y) ^ ((1 : ℝ) / 3) * (zOf m y) ^ ((2 : ℝ) / 3)) /
              ((m - 1) ^ ((2 : ℝ) / 3) * (zOf m y) ^ ((2 : ℝ) / 3)) := by
            rw [← hz_split]
        _ = (zOf m y) ^ ((1 : ℝ) / 3) / (m - 1) ^ ((2 : ℝ) / 3) :=
            mul_div_mul_right _ _ hz23
    refine (tendsto_congr' heq2).mpr ?_
    have hz13 : Tendsto (fun y : ℝ => (zOf m y) ^ ((1 : ℝ) / 3)) atTop (𝓝 ((0 : ℝ) ^ ((1 : ℝ) / 3))) :=
      (tendsto_zOf_atTop hm).rpow_const (Or.inr (by norm_num))
    simpa [Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)] using
      hz13.div_const ((m - 1) ^ ((2 : ℝ) / 3))
  have hsum : Tendsto (fun y : ℝ =>
      theta m * (y * vOf y) / ((m - 1) * (y ^ ((3 : ℝ) / 2) * zOf m y)) ^ ((2 : ℝ) / 3) +
      zOf m y / ((m - 1) * zOf m y) ^ ((2 : ℝ) / 3)) atTop (𝓝 asymConst) := by
    simpa using hpart1.add hpart2
  refine (tendsto_congr' ?_).mpr hsum
  filter_upwards [Filter.eventually_gt_atTop 1] with y hy
  have hy_pos : 0 < y := by linarith
  have hm1_pos : 0 < m - 1 := by linarith
  have hz_pos : 0 < zOf m y := zOf_pos hm hy
  have hpow : ((m - 1) * (y ^ ((3 : ℝ) / 2) * zOf m y)) ^ ((2 : ℝ) / 3) =
      y * ((m - 1) * zOf m y) ^ ((2 : ℝ) / 3) := by
    rw [show (m - 1) * (y ^ ((3 : ℝ) / 2) * zOf m y) =
        y ^ ((3 : ℝ) / 2) * ((m - 1) * zOf m y) by ring,
      Real.mul_rpow (Real.rpow_nonneg (le_of_lt hy_pos) _) (by positivity),
      ← Real.rpow_mul (le_of_lt hy_pos)]
    norm_num
  rw [hpow, VOverV0_eq_theta_v_add_z m y]
  have hy0 : y ≠ 0 := ne_of_gt hy_pos
  have hd0 : ((m - 1) * zOf m y) ^ ((2 : ℝ) / 3) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos (mul_pos hm1_pos hz_pos) _)
  field_simp [hy0, hd0]

/-- **Theorem 4.1 (iii) as `k → 0⁺` (`pa:eq:third`)**:
    `V(k) / (((m - 1) * 2k)^(2/3) * V₀^(1/3)) → 3 / 2^(4/3)`. -/
theorem tendsto_small_rent_k {m V0 : ℝ} (hm : 1 < m) (hV0 : 0 < V0) :
    Tendsto (fun k : ℝ =>
        (VOverV0 m (yOfRent m V0 k) * V0) /
          (((m - 1) * (2 * k)) ^ ((2 : ℝ) / 3) * V0 ^ ((1 : ℝ) / 3)))
      (𝓝[>] 0) (𝓝 asymConst) := by
  have hcomp := (tendsto_small_rent_y hm).comp (tendsto_yOfRent_atTop hm hV0)
  refine (tendsto_congr' ?_).mpr hcomp
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < V0 / (2 * m) by
    have : 0 < m := by linarith
    positivity)] with k hk
  have hk_pos : 0 < k := hk.1
  have h2k_lt : 2 * k < V0 / m := by
    have : 2 * (V0 / (2 * m)) = V0 / m := by field_simp [show m ≠ 0 by linarith]
    linarith [hk.2]
  have hz_eq := (yOfRent_spec hm hV0 (by linarith) h2k_lt).2
  dsimp only [Function.comp_apply]
  rw [hz_eq]
  have hm1_pos : 0 < m - 1 := by linarith
  have h2k_pos : 0 < 2 * k := by linarith
  have hsplit : ((m - 1) * (2 * k / V0)) ^ ((2 : ℝ) / 3) =
      ((m - 1) * (2 * k)) ^ ((2 : ℝ) / 3) / V0 ^ ((2 : ℝ) / 3) := by
    rw [show (m - 1) * (2 * k / V0) = ((m - 1) * (2 * k)) / V0 by ring,
      Real.div_rpow (by positivity) (le_of_lt hV0)]
  rw [hsplit]
  have hV0_split : V0 = V0 ^ ((2 : ℝ) / 3) * V0 ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_add hV0]; norm_num
  have hv23 : V0 ^ ((2 : ℝ) / 3) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hV0 _)
  have hv13 : V0 ^ ((1 : ℝ) / 3) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hV0 _)
  have hd0 : ((m - 1) * (2 * k)) ^ ((2 : ℝ) / 3) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos (mul_pos hm1_pos h2k_pos) _)
  field_simp [hv23, hv13, hd0]
  rw [mul_assoc, mul_comm (V0 ^ ((1 : ℝ) / 3)) (V0 ^ ((2 : ℝ) / 3)), ← hV0_split]

/-- Cubed form of Theorem 4.1 (iii): `V³ / ((m - 1)² k² V₀) → 27 / 4` as `k → 0⁺`. -/
theorem tendsto_small_rent_k_cubed {m V0 : ℝ} (hm : 1 < m) (hV0 : 0 < V0) :
    Tendsto (fun k : ℝ =>
        (VOverV0 m (yOfRent m V0 k) * V0) ^ 3 / ((m - 1) ^ 2 * k ^ 2 * V0))
      (𝓝[>] 0) (𝓝 (27 / 4)) := by
  have h := (tendsto_small_rent_k hm hV0).pow 3
  have h4 := (tendsto_const_nhds (x := (4 : ℝ))).mul h
  rw [asymConst_cube] at h4
  refine (tendsto_congr' ?_).mpr h4
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk_pos : 0 < k := hk
  have hm1_pos : 0 < m - 1 := by linarith
  have hp1 : (((m - 1) * (2 * k)) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = (m - 1) ^ 2 * (2 * k) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    ring
  have hp2 : (V0 ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = V0 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hV0)]
    norm_num
  rw [div_pow, mul_pow, mul_pow, hp1, hp2]
  have hm10 : m - 1 ≠ 0 := ne_of_gt hm1_pos
  have hk0 : k ≠ 0 := ne_of_gt hk_pos
  have hV00 : V0 ≠ 0 := ne_of_gt hV0
  field_simp [hm10, hk0, hV00]
  ring

/-! ## Section 5: Recovery of Result 1 as `m → 1⁺` -/

/-- Uniform bound on individual information error: `0 ≤ V - 2k ≤ (1 - 1/m) V₀`. -/
theorem V_sub_two_k_bounds {m y V0 : ℝ} (hm : 1 < m) (hy : 1 < y) (hV0 : 0 < V0) :
    0 ≤ VOverV0 m y * V0 - zOf m y * V0 ∧
      VOverV0 m y * V0 - zOf m y * V0 ≤ (1 - 1 / m) * V0 := by
  have heq : VOverV0 m y * V0 - zOf m y * V0 = theta m * vOf y * V0 := by
    rw [VOverV0_eq_theta_v_add_z m y]; ring
  rw [heq]
  have hth_pos : 0 < theta m := theta_pos hm
  have hv_pos : 0 < vOf y := v_pos hy
  have hv_lt : vOf y < 1 := v_lt_one hy
  constructor
  · positivity
  · unfold theta at *
    have : (1 - 1 / m) * vOf y ≤ 1 - 1 / m := by nlinarith
    exact mul_le_mul_of_nonneg_right this (le_of_lt hV0)

/-- Strict two-sided error bound on individual information error:
    `0 < V - 2k < (1 - 1/m) V₀` for all `m > 1, y > 1, V₀ > 0`. -/
theorem V_sub_two_k_strict_bounds {m y V0 : ℝ} (hm : 1 < m) (hy : 1 < y) (hV0 : 0 < V0) :
    0 < VOverV0 m y * V0 - zOf m y * V0 ∧
      VOverV0 m y * V0 - zOf m y * V0 < (1 - 1 / m) * V0 := by
  have heq : VOverV0 m y * V0 - zOf m y * V0 = theta m * vOf y * V0 := by
    rw [VOverV0_eq_theta_v_add_z m y]; ring
  rw [heq]
  have hth_pos : 0 < theta m := theta_pos hm
  have hv_pos : 0 < vOf y := v_pos hy
  have hv_lt : vOf y < 1 := v_lt_one hy
  constructor
  · positivity
  · unfold theta at *
    have : (1 - 1 / m) * vOf y < 1 - 1 / m := by nlinarith
    exact mul_lt_mul_of_pos_right this hV0

/-- Sharper curve-dependent bound on `V - 2k`:
    `0 < V - 2k < 3 * (m - 1) * V₀ / (m * (y + 1))`. -/
theorem V_sub_two_k_curve_bound {m y V0 : ℝ} (hm : 1 < m) (hy : 1 < y) (hV0 : 0 < V0) :
    0 < VOverV0 m y * V0 - zOf m y * V0 ∧
      VOverV0 m y * V0 - zOf m y * V0 < 3 * (m - 1) * V0 / (m * (y + 1)) := by
  have heq : VOverV0 m y * V0 - zOf m y * V0 = theta m * vOf y * V0 := by
    rw [VOverV0_eq_theta_v_add_z m y]; ring
  rw [heq]
  have hth_pos : 0 < theta m := theta_pos hm
  have hv_pos : 0 < vOf y := v_pos hy
  have hv_lt : vOf y < 3 / (y + 1) := (vOf_curve_bounds hy).2.1
  have hm_pos : 0 < m := by linarith
  have hth_eq : theta m = (m - 1) / m := by
    unfold theta
    field_simp [ne_of_gt hm_pos]
  constructor
  · positivity
  · calc theta m * vOf y * V0
        < theta m * (3 / (y + 1)) * V0 :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hv_lt hth_pos) hV0
      _ = 3 * (m - 1) * V0 / (m * (y + 1)) := by
          rw [hth_eq]
          field_simp [ne_of_gt hm_pos, show y + 1 ≠ 0 by linarith]

/-- Quantitative `m → 1⁺` recovery error bound: for every `m > 1`, `V₀ > 0`, and
    `0 < 2k < V₀ / m`, the equilibrium error satisfies
    `0 < V(m) - 2k < ((m - 1) / m) * V₀ < (m - 1) * V₀`,
    hence `|V(m) - 2k| < (m - 1) * V₀` (explicit `O(m - 1)` rate). -/
theorem result1_recovery_error_bound {m V0 k : ℝ} (hm : 1 < m) (hV0 : 0 < V0)
    (hk_pos : 0 < 2 * k) (hk_lt : 2 * k < V0 / m) :
    0 < VOverV0 m (yOfRent m V0 k) * V0 - 2 * k ∧
      VOverV0 m (yOfRent m V0 k) * V0 - 2 * k < ((m - 1) / m) * V0 ∧
      |VOverV0 m (yOfRent m V0 k) * V0 - 2 * k| < (m - 1) * V0 := by
  obtain ⟨hy_gt, hz_eq⟩ := yOfRent_spec hm hV0 hk_pos hk_lt
  have hbd := V_sub_two_k_strict_bounds hm hy_gt hV0
  rw [hz_eq, div_mul_cancel₀ _ (ne_of_gt hV0)] at hbd
  have hm_pos : 0 < m := by linarith
  have hfrac : 1 - 1 / m = (m - 1) / m := by field_simp [ne_of_gt hm_pos]
  have hlt_m1 : (m - 1) / m < m - 1 := by
    rw [div_lt_iff₀ hm_pos]
    nlinarith
  have hupper : ((m - 1) / m) * V0 < (m - 1) * V0 :=
    mul_lt_mul_of_pos_right hlt_m1 hV0
  rw [hfrac] at hbd
  refine ⟨hbd.1, hbd.2, ?_⟩
  rw [abs_of_pos hbd.1]
  exact lt_trans hbd.2 hupper

/-- As `m → 1⁺`, for fixed `0 < 2k < V₀`, the equilibrium price error converges to `2k`
    (recovering Result 1). -/
theorem tendsto_result1_recovery {V0 k : ℝ} (hV0 : 0 < V0)
    (hk_pos : 0 < 2 * k) (hk_lt : 2 * k < V0) :
    Tendsto (fun m : ℝ => VOverV0 m (yOfRent m V0 k) * V0) (𝓝[>] 1) (𝓝 (2 * k)) := by
  have hupper : Tendsto (fun m : ℝ => 2 * k + (1 - 1 / m) * V0) (𝓝[>] 1) (𝓝 (2 * k)) := by
    have h1 : Tendsto (fun m : ℝ => 1 / m) (𝓝[>] 1) (𝓝 1) := by
      have hc : ContinuousAt (fun m : ℝ => 1 / m) 1 :=
        continuousAt_const.div continuousAt_id (by norm_num)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h := (tendsto_const_nhds (x := 2 * k)).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).mul (tendsto_const_nhds (x := V0)))
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < V0 / (2 * k) by
      rw [lt_div_iff₀ hk_pos]; linarith)] with m hm
    have h2k_lt : 2 * k < V0 / m := by
      rw [lt_div_iff₀ (by linarith [hm.1])]
      have := (lt_div_iff₀ hk_pos).mp hm.2
      linarith
    obtain ⟨hy_gt, hz_eq⟩ := yOfRent_spec hm.1 hV0 hk_pos h2k_lt
    have hbd := (V_sub_two_k_bounds hm.1 hy_gt hV0).1
    rw [hz_eq, div_mul_cancel₀ _ (ne_of_gt hV0)] at hbd
    linarith
  · filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < V0 / (2 * k) by
      rw [lt_div_iff₀ hk_pos]; linarith)] with m hm
    have h2k_lt : 2 * k < V0 / m := by
      rw [lt_div_iff₀ (by linarith [hm.1])]
      have := (lt_div_iff₀ hk_pos).mp hm.2
      linarith
    obtain ⟨hy_gt, hz_eq⟩ := yOfRent_spec hm.1 hV0 hk_pos h2k_lt
    have hbd := (V_sub_two_k_bounds hm.1 hy_gt hV0).2
    rw [hz_eq, div_mul_cancel₀ _ (ne_of_gt hV0)] at hbd
    linarith

/-- Pointwise algebraic check at `m = 1` (everybody knows the whole value):
    `θ(1) = 0` and `Vᵢ = 0`, so `θ(1) v(y) V₀ + 2k = 2k`.
    (Not an instantiation of `yOfRent`, which requires `m > 1`.) -/
theorem result1_exact_at_m_eq_one (y V0 k : ℝ) :
    theta 1 = 0 ∧ theta 1 * vOf y * V0 = 0 ∧ theta 1 * vOf y * V0 + 2 * k = 2 * k := by
  rw [theta_one]
  exact ⟨rfl, by ring, by ring⟩

/-! ## Section 6: Concrete nonvacuous witness (`V₀ = 0.09, m = 10, y = 99`) -/

/-- Exact rational values in the worked example of `s4_law.tex` (`y = 99, m = 10, V₀ = 0.09`).
    Note: `κ² / a² = 98 · 100² / 4 = 245000` (so `κ / a = √245000 ≈ 494.975`, rounded to `495`
    in the prose display) and `v = 298 / 10000 = 149 / 5000 = 0.0298`. -/
theorem witness_exact_values :
    theta 10 = 9 / 10 ∧
      kappaSqOverASq 99 = 245000 ∧
      vOf 99 = 149 / 5000 ∧
      theta 10 * vOf 99 * (9 / 100 : ℝ) = 12069 / 5000000 := by
  unfold theta kappaSqOverASq vOf
  norm_num

/-- Nonvacuous equilibrium witness at `V₀ = 9 / 100, m = 10, y = 99`. -/
theorem witness_equilibrium :
    0 < zOf 10 99 ∧
      zOf 10 99 < 1 / 10 ∧
      zOf 10 99 = 2 * zetaOf 10 99 * √(1 - VOverV0 10 99) ∧
      VOverV0 10 99 * (9 / 100 : ℝ) =
        (12069 / 5000000 : ℝ) + zOf 10 99 * (9 / 100 : ℝ) := by
  have hm : (1 : ℝ) < 10 := by norm_num
  have hy : (1 : ℝ) < 99 := by norm_num
  refine ⟨zOf_pos hm hy, zOf_lt_inv_m hm hy, zOf_eq_rent_balance hm hy, ?_⟩
  rw [free_entry_rent_identity 10 99 (9 / 100)]
  have hVi := witness_exact_values.2.2.2
  linarith

/-- Direct witness instantiation of all four uniqueness theorems
    (`existsUnique_y_of_rent`, `existsUnique_y_of_kappa`,
    `cubic_unique_pos_root`, and `quadratic_g_unique_pos`)
    at `(a = 1, m = 10, y = 99, V₀ = 9 / 100)`. -/
theorem witness_instantiates_uniqueness :
    (let k : ℝ := zOf 10 99 * (9 / 100) / 2
     yOfRent 10 (9 / 100) k = 99 ∧
       ∀ y' : ℝ, (1 < y' ∧ zOf 10 y' = 2 * k / (9 / 100)) → y' = 99) ∧
    (∀ y' : ℝ, (1 < y' ∧ (kappaOverA 99) ^ 2 / (1 : ℝ) ^ 2 = kappaSqOverASq y') → y' = 99) ∧
    (∃! E : ℝ, 0 < E ∧
      (2 : ℝ) ^ 2 = (1 : ℝ) ^ 2 + E ^ 2 * (E - etaOf 1 99) / (E + gOf 1 99)) ∧
    (∀ g' : ℝ, (0 < g' ∧ g' * (etaOf 1 99 + g') = (kappaOverA 99) ^ 2) → g' = gOf 1 99) := by
  have ha : (0 : ℝ) < 1 := by norm_num
  have hm : (1 : ℝ) < 10 := by norm_num
  have hy : (1 : ℝ) < 99 := by norm_num
  have hV0 : (0 : ℝ) < 9 / 100 := by norm_num
  have hκ_pos : 0 < kappaOverA 99 := kappaOverA_pos hy
  refine ⟨?_, ?_, cubic_unique_pos_root ha hy (by norm_num : (1 : ℝ) < 2), ?_⟩
  · dsimp only
    set k : ℝ := zOf 10 99 * (9 / 100) / 2
    have hz_pos : 0 < zOf 10 99 := zOf_pos hm hy
    have hz_lt : zOf 10 99 < 1 / 10 := zOf_lt_inv_m hm hy
    have hk_pos : 0 < 2 * k := by dsimp [k]; linarith
    have hk_lt : 2 * k < (9 / 100 : ℝ) / 10 := by dsimp [k]; linarith
    have hz_eq : zOf 10 99 = 2 * k / (9 / 100 : ℝ) := by dsimp [k]; ring
    obtain ⟨y0, _, hy0_uniq⟩ := existsUnique_y_of_rent hm hV0 hk_pos hk_lt
    have h99 : (99 : ℝ) = y0 := hy0_uniq 99 ⟨hy, hz_eq⟩
    refine ⟨?_, ?_⟩
    · have hspec := hy0_uniq (yOfRent 10 (9 / 100) k) (yOfRent_spec hm hV0 hk_pos hk_lt)
      linarith
    · intro y' hy'
      have := hy0_uniq y' hy'
      linarith
  · intro y' hy'
    obtain ⟨y0, _, hy0_uniq⟩ := existsUnique_y_of_kappa ha hκ_pos
    have hκ_sq : (kappaOverA 99) ^ 2 / (1 : ℝ) ^ 2 = kappaSqOverASq 99 := by
      simp [kappaOverA_sq (le_of_lt hy)]
    have h99 : (99 : ℝ) = y0 := hy0_uniq 99 ⟨hy, hκ_sq⟩
    have := hy0_uniq y' hy'
    linarith
  · intro g' hg'
    have hη : 0 < etaOf 1 99 := eta_pos ha hy
    have hg_pos : 0 < gOf 1 99 := g_pos ha hy
    have hg_eq : gOf 1 99 * (etaOf 1 99 + gOf 1 99) = (kappaOverA 99) ^ 2 := by
      rw [g_mul_eta_add_g (by norm_num : (0 : ℝ) < 99), kappaOverA_sq (le_of_lt hy)]
      ring
    obtain ⟨g0, _, hg0_uniq⟩ := quadratic_g_unique_pos hη hκ_pos
    have h99 : gOf 1 99 = g0 := hg0_uniq (gOf 1 99) ⟨hg_pos, hg_eq⟩
    have := hg0_uniq g' hg'
    linarith

end Result2

/-! ## Section 7: Axiom audit -/

#print axioms Result2.cubic_factor
#print axioms Result2.cubic_double_root
#print axioms Result2.J_imag_axis_real
#print axioms Result2.cubic_unique_pos_root
#print axioms Result2.existsUnique_y_of_kappa
#print axioms Result2.quadratic_g_unique_pos
#print axioms Result2.zOf_eq_rent_balance
#print axioms Result2.free_entry_rent_identity
#print axioms Result2.eq_one_identity
#print axioms Result2.zOf_lt_inv_m
#print axioms Result2.zOf_strictAntiOn
#print axioms Result2.existsUnique_y_of_rent
#print axioms Result2.no_equilibrium_of_large_rent
#print axioms Result2.asymConst_cube
#print axioms Result2.tendsto_small_rent_y
#print axioms Result2.tendsto_small_rent_k
#print axioms Result2.tendsto_small_rent_k_cubed
#print axioms Result2.tendsto_result1_recovery
#print axioms Result2.witness_exact_values
#print axioms Result2.witness_equilibrium
#print axioms Result2.rent_capacity_balance_iff
#print axioms Result2.vOf_curve_bounds
#print axioms Result2.mul_vOf_error_bound
#print axioms Result2.zOf_lt_two_zetaOf
#print axioms Result2.V_sub_two_k_strict_bounds
#print axioms Result2.V_sub_two_k_curve_bound
#print axioms Result2.result1_recovery_error_bound
#print axioms Result2.witness_instantiates_uniqueness
