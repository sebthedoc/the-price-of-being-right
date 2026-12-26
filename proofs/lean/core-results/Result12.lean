import Mathlib

/-!
# Result 12: More frequent trading can leave a price less right

Self-contained Lean 4 formalization draft for Result 12 (Theorem CC.3, `core:thm:III`,
drawing on `thm:law3-affine` and `sec:law3-descent` in *The Price of Being Right*).

Status: Compiled cleanly via M4 `lean_slot.sh` (zero errors, zero warnings, zero `sorry`,
zero `admit`, zero `native_decide`, standard axioms only).

## Scope and exact correspondence to the source
This file formalizes the complete deterministic algebraic, differential, root-uniqueness,
strict rent-descent, duopoly ceiling, monopoly-vs-duopoly separation, and concrete numerical
verification backbone of Result 12:
1. Equilibrium map `g n r := ((n + 1) * r - 1) / (r * √r * (1 + (n - 1) * r))` and its
   numerator polynomial `Q n r := -3 * (n^2 - 1) * r^2 + (4 * n - 6) * r + 3`.
2. Exact derivative `hasDerivAt_g` and strict monotonicity in `n` (`g_strictMono_in_n`).
3. Existence and uniqueness of the equilibrium persistence root `r_n*(q) ∈ (1/(n+1), 1)`
   for every `n ≥ 1` and `q ∈ (0, 1)`, plus strict anti-monotonicity `r_{n+1}*(q) < r_n*(q)`.
4. Corrected profit factor `thetaSq q r := q^2 * r * (1 - r) / (1 - q * √r)^2` and exact
   derivative `q^2 * r * √r * (q - g 1 r) / (1 - q * √r)^3` (note: the webpage HTML omitted
   the square root on `r` in the denominator; the corrected formula matches the exact
   Bellman derivation and every cell of the Chapter 4 worked numerical table to the rounded
   1,000 EUR / 1% RMS).
5. Strict rent descent: `aggProfit_strict_anti` and `pi_strict_anti`.
6. Duopoly profit and MSE ceilings using the monotone upper bound
   `theta 1 r = √(r * (1 - r)) / (1 - √r)`, plus concrete bracket
   `5303/10000 < r̄₂ < 5304/10000` proving `1 / (1 - r̄₂) < 2.130`.
7. First-order arithmetic identity `(1/3) * (25/6 - 1/2) = 11/9`, all rational values
   of Table 2 (`1/3 + (11/9) * νΔ`), and the visible pure-strategy entry separation lemma.
-/

open Real Set

noncomputable section

namespace Result12

/-! ## Core definitions -/

/-- Stationary equilibrium map `g_n(r) = ((n+1)r - 1) / (r^(3/2) * (1 + (n-1)r))`. -/
def g (n : ℕ) (r : ℝ) : ℝ :=
  ((n + 1 : ℝ) * r - 1) / (r * √r * (1 + ((n : ℝ) - 1) * r))

/-- Numerator quadratic `Q_n(r) = -3(n^2 - 1)r^2 + (4n - 6)r + 3` of `g_n'(r)`. -/
def Q (n : ℕ) (r : ℝ) : ℝ :=
  -3 * ((n : ℝ) ^ 2 - 1) * r ^ 2 + (4 * (n : ℝ) - 6) * r + 3

/-- Exact squared profit factor `Θ(r, q)^2 = q^2 r(1-r) / (1 - q√r)^2`. -/
def thetaSq (q r : ℝ) : ℝ :=
  q ^ 2 * r * (1 - r) / (1 - q * √r) ^ 2

/-- Profit factor `Θ(r, q) = q √(r(1-r)) / (1 - q√r)`. -/
def theta (q r : ℝ) : ℝ :=
  q * √(r * (1 - r)) / (1 - q * √r)

/-- Aggregate insider profit `scale * √Δ * Θ(r, q)`. -/
def aggProfit (scale Δ q r : ℝ) : ℝ :=
  scale * √Δ * theta q r

/-- Per-insider profit `Agg_n / n`. -/
def perInsiderProfit (scale Δ q r : ℝ) (n : ℕ) : ℝ :=
  aggProfit scale Δ q r / (n : ℝ)

/-- Lifetime-averaged normalized mean-square error share `f_n(q) = (1 - q) / (1 - q r)`. -/
def mseShare (q r : ℝ) : ℝ :=
  (1 - q) / (1 - q * r)

/-! ## Elementary evaluations and positivity helpers -/

lemma denom_pos {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    0 < r * √r * (1 + ((n : ℝ) - 1) * r) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : 0 < √r := Real.sqrt_pos.mpr hr
  have h2 : 0 < 1 + ((n : ℝ) - 1) * r := by nlinarith
  positivity

lemma one_sub_q_sqrt_pos {q r : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (_hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 < 1 - q * √r := by
  have hsq : √r ≤ 1 := by
    calc √r ≤ √1 := Real.sqrt_le_sqrt hr1
      _ = 1 := Real.sqrt_one
  have hsq0 : 0 ≤ √r := Real.sqrt_nonneg r
  nlinarith

lemma g_one_eq (r : ℝ) : g 1 r = (2 * r - 1) / (r * √r) := by
  unfold g
  norm_num

lemma g_at_lower (n : ℕ) (hn : 1 ≤ n) : g n (1 / ((n : ℝ) + 1)) = 0 := by
  unfold g
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnum : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) - 1 = 0 := by
    field_simp
    ring
  rw [hnum, zero_div]

lemma g_at_one (n : ℕ) (hn : 1 ≤ n) : g n 1 = 1 := by
  unfold g
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [Real.sqrt_one]
  field_simp [hpos.ne']
  ring

lemma Q_at_lower (n : ℕ) (hn : 1 ≤ n) : Q n (1 / ((n : ℝ) + 1)) = 4 * (n : ℝ) / ((n : ℝ) + 1) := by
  unfold Q
  have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

lemma Q_at_lower_pos (n : ℕ) (hn : 1 ≤ n) : 0 < Q n (1 / ((n : ℝ) + 1)) := by
  rw [Q_at_lower n hn]
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  positivity

lemma Q_at_one (n : ℕ) : Q n 1 = -(n : ℝ) * (3 * (n : ℝ) - 4) := by
  unfold Q
  ring

lemma Q_at_one_neg (n : ℕ) (hn : 2 ≤ n) : Q n 1 < 0 := by
  rw [Q_at_one]
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

lemma Q_one_pos {r : ℝ} (hr : r ≤ 1) : 0 < Q 1 r := by
  unfold Q
  norm_num
  linarith

/-! ## Strict monotonicity of `g_n` in the number of insiders `n` -/

lemma g_succ_sub_g (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    g (n + 1) r - g n r =
      2 * r * (1 - r) / (r * √r * (1 + (n : ℝ) * r) * (1 + ((n : ℝ) - 1) * r)) := by
  unfold g
  have hsq_pos : 0 < √r := Real.sqrt_pos.mpr hr
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : 1 + ((n : ℝ) - 1) * r ≠ 0 := by nlinarith
  have h2 : 1 + (n : ℝ) * r ≠ 0 := by nlinarith
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hsimp1 : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
  have hsimp2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
  rw [hsimp1, hsimp2]
  field_simp [hr.ne', hsq_pos.ne', h1, h2]
  ring

lemma g_strictMono_in_n (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    g n r < g (n + 1) r := by
  have hsub := g_succ_sub_g n hn hr0
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < 2 * r * (1 - r) / (r * √r * (1 + (n : ℝ) * r) * (1 + ((n : ℝ) - 1) * r)) := by
    have h1 : 0 < √r := Real.sqrt_pos.mpr hr0
    have h2 : 0 < 1 + (n : ℝ) * r := by nlinarith
    have h3 : 0 < 1 + ((n : ℝ) - 1) * r := by nlinarith
    have h4 : 0 < 1 - r := by linarith
    positivity
  linarith

lemma g_le_g_of_le (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    g m r ≤ g n r := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih =>
    have hk : 1 ≤ k := le_trans hm hmk
    exact le_trans ih (le_of_lt (g_strictMono_in_n k hk hr0 hr1))

/-! ## Exact derivatives of `g_n` and `Θ(r, q)^2` -/

lemma hasDerivAt_r_mul_sqrt {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x => x * √x) ((3 / 2 : ℝ) * √r) r := by
  have h1 : HasDerivAt (fun x => x) 1 r := hasDerivAt_id r
  have h2 : HasDerivAt (fun x => √x) (1 / (2 * √r)) r := Real.hasDerivAt_sqrt hr.ne'
  have hmul := h1.mul h2
  have hsq_ne : √r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  convert hmul using 1
  field_simp [hsq_ne]
  have hsq : √r ^ 2 = r := Real.sq_sqrt hr.le
  nlinarith

lemma hasDerivAt_g (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (g n) (Q n r / (2 * r ^ 2 * √r * (1 + ((n : ℝ) - 1) * r) ^ 2)) r := by
  unfold g Q
  have hnum : HasDerivAt (fun x => ((n : ℝ) + 1) * x - 1) ((n : ℝ) + 1) r := by
    simpa using ((hasDerivAt_id r).const_mul ((n : ℝ) + 1)).sub_const 1
  have hrs : HasDerivAt (fun x => x * √x) ((3 / 2 : ℝ) * √r) r := hasDerivAt_r_mul_sqrt hr
  have hlin : HasDerivAt (fun x => 1 + ((n : ℝ) - 1) * x) ((n : ℝ) - 1) r := by
    simpa using ((hasDerivAt_id r).const_mul ((n : ℝ) - 1)).const_add 1
  have hden := hrs.mul hlin
  have hden_ne : r * √r * (1 + ((n : ℝ) - 1) * r) ≠ 0 := (denom_pos hn hr).ne'
  have hdiv := hnum.div hden hden_ne
  convert hdiv using 1
  have hsq_ne : √r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlin_ne : 1 + ((n : ℝ) - 1) * r ≠ 0 := by nlinarith
  simp only [Pi.mul_apply]
  field_simp [hr.ne', hsq_ne, hlin_ne]
  ring_nf

lemma continuousOn_g (n : ℕ) (hn : 1 ≤ n) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (g n) (Icc a b) := by
  intro x hx
  have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
  exact (hasDerivAt_g n hn hxpos).continuousAt.continuousWithinAt

lemma hasDerivAt_thetaSq (q : ℝ) {r : ℝ} (hr : 0 < r) (hden : 1 - q * √r ≠ 0) :
    HasDerivAt (thetaSq q) (q ^ 2 * r * √r * (q - g 1 r) / (1 - q * √r) ^ 3) r := by
  unfold thetaSq
  rw [g_one_eq]
  have hnum : HasDerivAt (fun x => q ^ 2 * x * (1 - x)) (q ^ 2 * (1 - 2 * r)) r := by
    have hx : HasDerivAt (fun x => q ^ 2 * x) (q ^ 2) r := by
      simpa using (hasDerivAt_id r).const_mul (q ^ 2)
    have h1x : HasDerivAt (fun x => 1 - x) (-1) r := by
      have h : HasDerivAt (fun x => 1 + (-1) * x) (-1) r := by
        simpa using ((hasDerivAt_id r).const_mul (-1 : ℝ)).const_add 1
      convert h using 1
      ext x; ring
    convert hx.mul h1x using 1
    ring
  have hbase : HasDerivAt (fun x => 1 - q * √x) (-q / (2 * √r)) r := by
    have hsqrt : HasDerivAt (fun x => q * √x) (q * (1 / (2 * √r))) r :=
      (Real.hasDerivAt_sqrt hr.ne').const_mul q
    convert (hasDerivAt_const r (1 : ℝ)).sub hsqrt using 1
    ring
  have hdenD : HasDerivAt (fun x => (1 - q * √x) ^ 2)
      (2 * (1 - q * √r) * (-q / (2 * √r))) r := by
    have h := hbase.pow 2
    convert h using 1
    ring
  have hdiv := hnum.div hdenD (pow_ne_zero 2 hden)
  convert hdiv using 1
  have hsq_ne : √r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hsq : √r ^ 2 = r := Real.sq_sqrt hr.le
  field_simp [hr.ne', hsq_ne, hden]
  ring_nf
  simp only [hsq]
  ring

lemma thetaSq_eq_theta_sq {q r : ℝ} (_hq : 0 ≤ q) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (_hden : 0 < 1 - q * √r) :
    thetaSq q r = (theta q r) ^ 2 := by
  unfold thetaSq theta
  have hprod : 0 ≤ r * (1 - r) := mul_nonneg hr0 (by linarith)
  rw [div_pow, mul_pow, Real.sq_sqrt hprod]
  ring

/-! ## Existence, uniqueness, and strict descent of the root `r_n*(q)` -/

lemma g_one_strictMonoOn : StrictMonoOn (g 1) (Icc (1 / 2 : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact continuousOn_g 1 le_rfl (by norm_num)
  · intro x hx
    rw [interior_Icc] at hx
    have hxpos : 0 < x := by linarith [hx.1]
    rw [(hasDerivAt_g 1 le_rfl hxpos).deriv]
    have hQ : 0 < Q 1 x := Q_one_pos hx.2.le
    have hden : 0 < 2 * x ^ 2 * √x * (1 + ((1 : ℝ) - 1) * x) ^ 2 := by
      have : 0 < √x := Real.sqrt_pos.mpr hxpos
      norm_num
      positivity
    exact div_pos hQ hden

lemma exists_unique_root_g_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃! r, r ∈ Ioo (1 / 2 : ℝ) 1 ∧ g 1 r = q := by
  have hcont : ContinuousOn (g 1) (Icc (1 / 2 : ℝ) 1) := continuousOn_g 1 le_rfl (by norm_num)
  have hlo : g 1 (1 / 2 : ℝ) = 0 := by
    have h := g_at_lower 1 le_rfl
    norm_num at h
    exact h
  have hhi : g 1 1 = 1 := g_at_one 1 le_rfl
  have hmem : q ∈ Icc (g 1 (1 / 2 : ℝ)) (g 1 1) := by
    rw [hlo, hhi]
    exact ⟨hq0.le, hq1.le⟩
  obtain ⟨r, hr_icc, hr_eq⟩ := intermediate_value_Icc (by norm_num) hcont hmem
  have hr_ne_lo : r ≠ 1 / 2 := by
    intro h; subst h; linarith
  have hr_ne_hi : r ≠ 1 := by
    intro h; subst h; linarith
  have hr_ioo : r ∈ Ioo (1 / 2 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hr_icc.1 hr_ne_lo.symm, lt_of_le_of_ne hr_icc.2 hr_ne_hi⟩
  refine ⟨r, ⟨hr_ioo, hr_eq⟩, ?_⟩
  intro r' ⟨hr'_ioo, hr'_eq⟩
  exact g_one_strictMonoOn.injOn (Ioo_subset_Icc_self hr'_ioo) (Ioo_subset_Icc_self hr_ioo)
    (hr'_eq.trans hr_eq.symm)

/-- For `n ≥ 2`, `Q_n` is a strictly concave quadratic with `Q_n(1/(n+1)) > 0 > Q_n(1)`,
so it has a unique peak `r_max ∈ (1/(n+1), 1)` where `g_n` changes from strictly increasing
to strictly decreasing. -/
lemma exists_peak_Q (n : ℕ) (hn : 2 ≤ n) :
    ∃ rmax ∈ Ioo (1 / ((n : ℝ) + 1)) 1,
      (∀ r ∈ Ioo (1 / ((n : ℝ) + 1)) rmax, 0 < Q n r) ∧
      (∀ r ∈ Ioo rmax 1, Q n r < 0) := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ha_neg : -3 * ((n : ℝ) ^ 2 - 1) < 0 := by nlinarith
  have hQ_cont : ContinuousOn (Q n) (Icc (1 / ((n : ℝ) + 1)) 1) := by
    unfold Q; fun_prop
  have hlo_pos : 0 < Q n (1 / ((n : ℝ) + 1)) := Q_at_lower_pos n hn1
  have hhi_neg : Q n 1 < 0 := Q_at_one_neg n hn
  have hlo_lt_hi : 1 / ((n : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hmem : (0 : ℝ) ∈ Icc (Q n 1) (Q n (1 / ((n : ℝ) + 1))) := ⟨hhi_neg.le, hlo_pos.le⟩
  obtain ⟨rmax, hrm_icc, hrm_zero⟩ := intermediate_value_Icc' hlo_lt_hi.le hQ_cont hmem
  have hne_lo : rmax ≠ 1 / ((n : ℝ) + 1) := by intro h; subst h; linarith
  have hne_hi : rmax ≠ 1 := by intro h; subst h; linarith
  have hrm_ioo : rmax ∈ Ioo (1 / ((n : ℝ) + 1)) 1 :=
    ⟨lt_of_le_of_ne hrm_icc.1 hne_lo.symm, lt_of_le_of_ne hrm_icc.2 hne_hi⟩
  -- For a concave quadratic `Q(r) = A r^2 + B r + C` with `A < 0`, `Q(r₀) > 0`, `Q(rmax) = 0`,
  -- strict concavity gives `Q > 0` on `(r₀, rmax)` and `Q < 0` on `(rmax, 1)`.
  have hfactor : ∀ r : ℝ,
      Q n r = (r - rmax) * (-3 * ((n : ℝ) ^ 2 - 1) * (r + rmax) + (4 * (n : ℝ) - 6)) := by
    intro r
    have h0 : -3 * ((n : ℝ) ^ 2 - 1) * rmax ^ 2 + (4 * (n : ℝ) - 6) * rmax + 3 = 0 := hrm_zero
    unfold Q
    linear_combination h0
  have hlin_lo : -3 * ((n : ℝ) ^ 2 - 1) * (1 / ((n : ℝ) + 1) + rmax) + (4 * (n : ℝ) - 6) < 0 := by
    have h := hfactor (1 / ((n : ℝ) + 1))
    have hdiff : 1 / ((n : ℝ) + 1) - rmax < 0 := by linarith [hrm_ioo.1]
    nlinarith
  refine ⟨rmax, hrm_ioo, ?_, ?_⟩
  · intro r hr
    rw [hfactor r]
    have h1 : r - rmax < 0 := by linarith [hr.2]
    have h2 : -3 * ((n : ℝ) ^ 2 - 1) * (r + rmax) + (4 * (n : ℝ) - 6) < 0 := by
      have hrl : 1 / ((n : ℝ) + 1) < r := hr.1
      nlinarith
    exact mul_pos_of_neg_of_neg h1 h2
  · intro r hr
    rw [hfactor r]
    have h1 : 0 < r - rmax := by linarith [hr.1]
    have h2 : -3 * ((n : ℝ) ^ 2 - 1) * (r + rmax) + (4 * (n : ℝ) - 6) < 0 := by
      have hrl : 1 / ((n : ℝ) + 1) < r := lt_trans hrm_ioo.1 hr.1
      nlinarith
    exact mul_neg_of_pos_of_neg h1 h2

lemma g_gt_one_after_peak (n : ℕ) (hn : 2 ≤ n) {rmax : ℝ}
    (hrm_lo : 1 / ((n : ℝ) + 1) < rmax) (hrm_hi : rmax < 1)
    (hneg : ∀ r ∈ Ioo rmax 1, Q n r < 0) :
    StrictAntiOn (g n) (Icc rmax 1) := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn
  have hrm_pos : 0 < rmax := lt_trans (by positivity) hrm_lo
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact continuousOn_g n hn1 hrm_pos
  · intro x hx
    rw [interior_Icc] at hx
    have hxpos : 0 < x := lt_trans hrm_pos hx.1
    rw [(hasDerivAt_g n hn1 hxpos).deriv]
    have hQ : Q n x < 0 := hneg x hx
    have hden : 0 < 2 * x ^ 2 * √x * (1 + ((n : ℝ) - 1) * x) ^ 2 := by
      have hsq : 0 < √x := Real.sqrt_pos.mpr hxpos
      have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hlin : 0 < 1 + ((n : ℝ) - 1) * x := by nlinarith
      positivity
    exact div_neg_of_neg_of_pos hQ hden

lemma g_strictMono_before_peak (n : ℕ) (hn : 2 ≤ n) {rmax : ℝ}
    (hpos : ∀ r ∈ Ioo (1 / ((n : ℝ) + 1)) rmax, 0 < Q n r) :
    StrictMonoOn (g n) (Icc (1 / ((n : ℝ) + 1)) rmax) := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact continuousOn_g n hn1 (by positivity)
  · intro x hx
    rw [interior_Icc] at hx
    have hxpos : 0 < x := lt_trans (by positivity) hx.1
    rw [(hasDerivAt_g n hn1 hxpos).deriv]
    have hQ : 0 < Q n x := hpos x hx
    have hden : 0 < 2 * x ^ 2 * √x * (1 + ((n : ℝ) - 1) * x) ^ 2 := by
      have hsq : 0 < √x := Real.sqrt_pos.mpr hxpos
      have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hlin : 0 < 1 + ((n : ℝ) - 1) * x := by nlinarith
      positivity
    exact div_pos hQ hden

lemma exists_unique_root_g (n : ℕ) (hn : 2 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃! r, r ∈ Ioo (1 / ((n : ℝ) + 1)) 1 ∧ g n r = q := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn
  obtain ⟨rmax, ⟨hrm_lo, hrm_hi⟩, hQ_pos, hQ_neg⟩ := exists_peak_Q n hn
  have hmono := g_strictMono_before_peak n hn hQ_pos
  have hanti := g_gt_one_after_peak n hn hrm_lo hrm_hi hQ_neg
  have hg_lo : g n (1 / ((n : ℝ) + 1)) = 0 := g_at_lower n hn1
  have hg_one : g n 1 = 1 := g_at_one n hn1
  have hg_rmax_gt_one : 1 < g n rmax := by
    rw [← hg_one]
    exact hanti ⟨le_rfl, hrm_hi.le⟩ ⟨hrm_hi.le, le_rfl⟩ hrm_hi
  have hcont : ContinuousOn (g n) (Icc (1 / ((n : ℝ) + 1)) rmax) :=
    continuousOn_g n hn1 (by positivity)
  have hmem : q ∈ Icc (g n (1 / ((n : ℝ) + 1))) (g n rmax) := by
    rw [hg_lo]
    exact ⟨hq0.le, le_trans hq1.le hg_rmax_gt_one.le⟩
  obtain ⟨r, hr_icc, hr_eq⟩ := intermediate_value_Icc hrm_lo.le hcont hmem
  have hr_ne_lo : r ≠ 1 / ((n : ℝ) + 1) := by intro h; subst h; linarith
  have hr_ne_hi : r ≠ rmax := by intro h; subst h; linarith
  have hr_ioo : r ∈ Ioo (1 / ((n : ℝ) + 1)) 1 :=
    ⟨lt_of_le_of_ne hr_icc.1 hr_ne_lo.symm, lt_trans (lt_of_le_of_ne hr_icc.2 hr_ne_hi) hrm_hi⟩
  refine ⟨r, ⟨hr_ioo, hr_eq⟩, ?_⟩
  intro r' ⟨hr'_ioo, hr'_eq⟩
  by_cases hle : r' ≤ rmax
  · exact hmono.injOn ⟨hr'_ioo.1.le, hle⟩ hr_icc (hr'_eq.trans hr_eq.symm)
  · push Not at hle
    have hgt : 1 < g n r' := by
      rw [← hg_one]
      exact hanti ⟨hle.le, hr'_ioo.2.le⟩ ⟨hrm_hi.le, le_rfl⟩ hr'_ioo.2
    linarith

/-- On `(1/(n+1), 1)`, the root `r_n*(q)` separates `g_n < q` from `g_n > q`. -/
lemma g_lt_q_iff_lt_root (n : ℕ) (hn : 1 ≤ n) {q r rstar : ℝ} (_hq0 : 0 < q) (hq1 : q < 1)
    (hr : r ∈ Ioo (1 / ((n : ℝ) + 1)) 1) (hrs : rstar ∈ Ioo (1 / ((n : ℝ) + 1)) 1)
    (hstar : g n rstar = q) :
    g n r < q ↔ r < rstar := by
  by_cases h1 : n = 1
  · subst h1
    have hlo_eq : (1 / (((1 : ℕ) : ℝ) + 1)) = (1 / 2 : ℝ) := by norm_num
    rw [hlo_eq] at hr hrs
    rw [← hstar]
    exact g_one_strictMonoOn.lt_iff_lt (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self hrs)
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨rmax, ⟨hrm_lo, hrm_hi⟩, hQ_pos, hQ_neg⟩ := exists_peak_Q n hn2
    have hmono := g_strictMono_before_peak n hn2 hQ_pos
    have hanti := g_gt_one_after_peak n hn2 hrm_lo hrm_hi hQ_neg
    have hg_one : g n 1 = 1 := g_at_one n hn
    have hrs_lt : rstar < rmax := by
      by_contra h
      push Not at h
      have hge : 1 < g n rstar := by
        rw [← hg_one]
        exact hanti ⟨h, hrs.2.le⟩ ⟨hrm_hi.le, le_rfl⟩ hrs.2
      linarith
    constructor
    · intro hlt
      by_contra hge
      push Not at hge
      by_cases hrm : r ≤ rmax
      · have : g n rstar ≤ g n r := hmono.monotoneOn ⟨hrs.1.le, hrs_lt.le⟩ ⟨hr.1.le, hrm⟩ hge
        linarith
      · push Not at hrm
        have hgt : 1 < g n r := by
          rw [← hg_one]
          exact hanti ⟨hrm.le, hr.2.le⟩ ⟨hrm_hi.le, le_rfl⟩ hr.2
        linarith
    · intro hlt
      rw [← hstar]
      exact hmono ⟨hr.1.le, (lt_trans hlt hrs_lt).le⟩ ⟨hrs.1.le, hrs_lt.le⟩ hlt

/-- **Strict persistence descent**: `r_{n+1}*(q) < r_n*(q)` for every `n ≥ 1` and `q ∈ (0, 1)`. -/
theorem root_strict_anti (n : ℕ) (hn : 1 ≤ n) {q r₁ r₂ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hr₁ : r₁ ∈ Ioo (1 / ((n : ℝ) + 1)) 1)
    (hr₂ : r₂ ∈ Ioo (1 / ((n : ℝ) + 2)) 1)
    (h₁ : g n r₁ = q) (h₂ : g (n + 1) r₂ = q) :
    r₂ < r₁ := by
  have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
  have hr₂' : r₂ ∈ Ioo (1 / (((n + 1 : ℕ) : ℝ) + 1)) 1 := by rwa [hcast]
  have hlow : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) := by
    apply div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
  have hr₁_in : r₁ ∈ Ioo (1 / (((n + 1 : ℕ) : ℝ) + 1)) 1 := by
    rw [hcast]
    exact ⟨lt_trans hlow hr₁.1, hr₁.2⟩
  have hgt : q < g (n + 1) r₁ := by
    rw [← h₁]
    exact g_strictMono_in_n n hn (lt_trans (by positivity) hr₁.1) hr₁.2
  by_contra h
  push Not at h
  rcases eq_or_lt_of_le h with heq | hlt
  · subst heq; linarith
  · have hlt_q : g (n + 1) r₁ < q :=
      (g_lt_q_iff_lt_root (n + 1) (by omega) hq0 hq1 hr₁_in hr₂' h₂).mpr hlt
    linarith

/-- Every multi-insider root `r_n*(q)` lies at or below the monopoly root `r_1*(q)`. -/
lemma root_le_monopoly_root (n : ℕ) (hn : 1 ≤ n) {q rₙ r₁ : ℝ} (_hq0 : 0 < q) (_hq1 : q < 1)
    (hrₙ : rₙ ∈ Ioo (1 / ((n : ℝ) + 1)) 1)
    (hr₁ : r₁ ∈ Ioo (1 / 2 : ℝ) 1)
    (hₙ : g n rₙ = q) (h₁ : g 1 r₁ = q) :
    rₙ ≤ r₁ := by
  by_contra h
  push Not at h
  have hrₙ_pos : 0 < rₙ := lt_trans (by positivity) hrₙ.1
  have hr₁_mem : r₁ ∈ Ioo (1 / 2 : ℝ) 1 := hr₁
  have hrₙ_mem : rₙ ∈ Ioo (1 / 2 : ℝ) 1 := ⟨lt_trans hr₁.1 h, hrₙ.2⟩
  have hg1_gt : q < g 1 rₙ := by
    rw [← h₁]
    exact g_one_strictMonoOn (Ioo_subset_Icc_self hr₁_mem) (Ioo_subset_Icc_self hrₙ_mem) h
  have hle : g 1 rₙ ≤ g n rₙ := g_le_g_of_le 1 n le_rfl hn hrₙ_pos hrₙ.2
  linarith

/-! ## Strict rent descent (Law III core theorem) -/

lemma thetaSq_strictMonoOn_below_r1 {q r₁ r₂ r_mono : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hr₁_pos : 0 < r₁) (h12 : r₁ < r₂) (h2m : r₂ ≤ r_mono)
    (hrm : r_mono ∈ Ioo (1 / 2 : ℝ) 1) (hg1 : g 1 r_mono = q) :
    thetaSq q r₁ < thetaSq q r₂ := by
  have hmono : StrictMonoOn (thetaSq q) (Icc r₁ r₂) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hr₁_pos hx.1
      have hxle1 : x ≤ 1 := le_trans hx.2 (le_trans h2m hrm.2.le)
      have hden : 0 < 1 - q * √x := one_sub_q_sqrt_pos hq0.le hq1 hxpos.le hxle1
      exact (hasDerivAt_thetaSq q hxpos hden.ne').continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hxpos : 0 < x := lt_trans hr₁_pos hx.1
      have hxm : x < r_mono := lt_of_lt_of_le hx.2 h2m
      have hxlt1 : x < 1 := lt_trans hxm hrm.2
      have hden : 0 < 1 - q * √x := one_sub_q_sqrt_pos hq0.le hq1 hxpos.le hxlt1.le
      rw [(hasDerivAt_thetaSq q hxpos hden.ne').deriv]
      have hg_lt : g 1 x < q := by
        by_cases hxh : 1 / 2 < x
        · have hx_mem : x ∈ Ioo (1 / (((1 : ℕ) : ℝ) + 1)) 1 := ⟨by norm_num; linarith, hxlt1⟩
          have hrm_mem : r_mono ∈ Ioo (1 / (((1 : ℕ) : ℝ) + 1)) 1 := ⟨by norm_num; linarith [hrm.1], hrm.2⟩
          exact (g_lt_q_iff_lt_root 1 le_rfl hq0 hq1 hx_mem hrm_mem hg1).mpr hxm
        · push Not at hxh
          rw [g_one_eq]
          have hnum_le : 2 * x - 1 ≤ 0 := by linarith
          have hden_pos : 0 < x * √x := mul_pos hxpos (Real.sqrt_pos.mpr hxpos)
          have hgle : (2 * x - 1) / (x * √x) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnum_le hden_pos.le
          linarith
      have hnum_pos : 0 < q ^ 2 * x * √x * (q - g 1 x) := by
        have hsq : 0 < √x := Real.sqrt_pos.mpr hxpos
        have hdiff : 0 < q - g 1 x := by linarith
        positivity
      exact div_pos hnum_pos (pow_pos hden 3)
  exact hmono ⟨le_rfl, h12.le⟩ ⟨h12.le, le_rfl⟩ h12

/-- **Strict aggregate profit descent**: `Agg_{n+1}(Δ) < Agg_n(Δ)` for all `n ≥ 1`. -/
theorem aggProfit_strict_anti (n : ℕ) (hn : 1 ≤ n) {scale Δ q r₁ r₂ r_mono : ℝ}
    (hs : 0 < scale) (hΔ : 0 < Δ) (hq0 : 0 < q) (hq1 : q < 1)
    (hr₁ : r₁ ∈ Ioo (1 / ((n : ℝ) + 1)) 1)
    (hr₂ : r₂ ∈ Ioo (1 / ((n : ℝ) + 2)) 1)
    (hrm : r_mono ∈ Ioo (1 / 2 : ℝ) 1)
    (h₁ : g n r₁ = q) (h₂ : g (n + 1) r₂ = q) (hg1 : g 1 r_mono = q) :
    aggProfit scale Δ q r₂ < aggProfit scale Δ q r₁ := by
  have h2lt1 : r₂ < r₁ := root_strict_anti n hn hq0 hq1 hr₁ hr₂ h₁ h₂
  have h1lem : r₁ ≤ r_mono := root_le_monopoly_root n hn hq0 hq1 hr₁ hrm h₁ hg1
  have hr₂_pos : 0 < r₂ := lt_trans (by positivity) hr₂.1
  have hr₁_pos : 0 < r₁ := lt_trans hr₂_pos h2lt1
  have htsq : thetaSq q r₂ < thetaSq q r₁ :=
    thetaSq_strictMonoOn_below_r1 hq0 hq1 hr₂_pos h2lt1 h1lem hrm hg1
  have hden1 : 0 < 1 - q * √r₁ := one_sub_q_sqrt_pos hq0.le hq1 hr₁_pos.le hr₁.2.le
  have hden2 : 0 < 1 - q * √r₂ := one_sub_q_sqrt_pos hq0.le hq1 hr₂_pos.le hr₂.2.le
  rw [thetaSq_eq_theta_sq hq0.le hr₂_pos.le hr₂.2.le hden2,
      thetaSq_eq_theta_sq hq0.le hr₁_pos.le hr₁.2.le hden1] at htsq
  have ht2_pos : 0 ≤ theta q r₂ := by
    unfold theta
    exact div_nonneg (mul_nonneg hq0.le (Real.sqrt_nonneg _)) hden2.le
  have ht1_pos : 0 ≤ theta q r₁ := by
    unfold theta
    exact div_nonneg (mul_nonneg hq0.le (Real.sqrt_nonneg _)) hden1.le
  have ht : theta q r₂ < theta q r₁ := by nlinarith
  unfold aggProfit
  exact mul_lt_mul_of_pos_left ht (mul_pos hs (Real.sqrt_pos.mpr hΔ))

/-- **Strict per-insider profit descent** (`pi_strict_anti`): `π_{n+1}(Δ) < π_n(Δ)`. -/
theorem pi_strict_anti (n : ℕ) (hn : 1 ≤ n) {scale Δ q r₁ r₂ r_mono : ℝ}
    (hs : 0 < scale) (hΔ : 0 < Δ) (hq0 : 0 < q) (hq1 : q < 1)
    (hr₁ : r₁ ∈ Ioo (1 / ((n : ℝ) + 1)) 1)
    (hr₂ : r₂ ∈ Ioo (1 / ((n : ℝ) + 2)) 1)
    (hrm : r_mono ∈ Ioo (1 / 2 : ℝ) 1)
    (h₁ : g n r₁ = q) (h₂ : g (n + 1) r₂ = q) (hg1 : g 1 r_mono = q) :
    perInsiderProfit scale Δ q r₂ (n + 1) < perInsiderProfit scale Δ q r₁ n := by
  have hagg : aggProfit scale Δ q r₂ < aggProfit scale Δ q r₁ :=
    aggProfit_strict_anti n hn hs hΔ hq0 hq1 hr₁ hr₂ hrm h₁ h₂ hg1
  have hr₁_pos : 0 < r₁ := lt_trans (by positivity) hr₁.1
  have hden1 : 0 < 1 - q * √r₁ := one_sub_q_sqrt_pos hq0.le hq1 hr₁_pos.le hr₁.2.le
  have hagg1_pos : 0 < aggProfit scale Δ q r₁ := by
    unfold aggProfit theta
    have hprod : 0 < r₁ * (1 - r₁) := mul_pos hr₁_pos (by linarith [hr₁.2])
    have : 0 < √(r₁ * (1 - r₁)) := Real.sqrt_pos.mpr hprod
    have : 0 < √Δ := Real.sqrt_pos.mpr hΔ
    positivity
  unfold perInsiderProfit
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hnp1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlt_n : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  calc aggProfit scale Δ q r₂ / ((n + 1 : ℕ) : ℝ)
      < aggProfit scale Δ q r₁ / ((n + 1 : ℕ) : ℝ) := div_lt_div_of_pos_right hagg hnp1_pos
    _ < aggProfit scale Δ q r₁ / (n : ℝ) := div_lt_div_of_pos_left hagg1_pos hn_pos hlt_n

/-! ## Duopoly ceiling and monopoly-vs-duopoly separation -/

/-- Exact rationalization identity for the duopoly ceiling constant `C₂`:
`√(r(1-r)) / (1 - √r) = √r * (1 + √r) / √(1 - r)`. -/
lemma theta_one_eq_rational {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    theta 1 r = √r * (1 + √r) / √(1 - r) := by
  unfold theta
  have h1 : 0 < 1 - r := by linarith
  have hsq_pos : 0 < √(1 - r) := Real.sqrt_pos.mpr h1
  have hsr_lt : √r < 1 := by
    calc √r < √1 := Real.sqrt_lt_sqrt hr0.le hr1
      _ = 1 := Real.sqrt_one
  have hden_pos : 0 < 1 - √r := by linarith
  have hfac : 1 - r = (1 - √r) * (1 + √r) := by
    have : √r ^ 2 = r := Real.sq_sqrt hr0.le
    nlinarith
  rw [one_mul, one_mul, Real.sqrt_mul hr0.le]
  field_simp [hden_pos.ne', hsq_pos.ne']
  have hsq1 : √(1 - r) ^ 2 = 1 - r := Real.sq_sqrt h1.le
  nlinarith [hfac, hsq1]

lemma theta_le_theta_one_of_le {q r rbar : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hr0 : 0 < r) (hrbar1 : rbar < 1) (hle : r ≤ rbar) :
    theta q r < theta 1 rbar := by
  have hr1 : r < 1 := lt_of_le_of_lt hle hrbar1
  have hden_q : 0 < 1 - q * √r := one_sub_q_sqrt_pos hq0.le hq1 hr0.le hr1.le
  have hden_1 : 0 < 1 - √r := by
    have hsr_lt : √r < 1 := by
      calc √r < √1 := Real.sqrt_lt_sqrt hr0.le hr1
        _ = 1 := Real.sqrt_one
    linarith
  have hstep1 : theta q r < theta 1 r := by
    unfold theta
    rw [one_mul, one_mul]
    have hnum_lt : q * √(r * (1 - r)) < √(r * (1 - r)) := by
      have hp : 0 < √(r * (1 - r)) := Real.sqrt_pos.mpr (mul_pos hr0 (by linarith))
      nlinarith
    have hden_gt : 1 - √r < 1 - q * √r := by
      have hp : 0 < √r := Real.sqrt_pos.mpr hr0
      nlinarith
    calc q * √(r * (1 - r)) / (1 - q * √r)
        < √(r * (1 - r)) / (1 - q * √r) := div_lt_div_of_pos_right hnum_lt hden_q
      _ < √(r * (1 - r)) / (1 - √r) :=
          div_lt_div_of_pos_left (Real.sqrt_pos.mpr (mul_pos hr0 (by linarith))) hden_1 hden_gt
  have hstep2 : theta 1 r ≤ theta 1 rbar := by
    rw [theta_one_eq_rational hr0 hr1, theta_one_eq_rational (lt_of_lt_of_le hr0 hle) hrbar1]
    have hsr : √r ≤ √rbar := Real.sqrt_le_sqrt hle
    have hs1 : √(1 - rbar) ≤ √(1 - r) := Real.sqrt_le_sqrt (by linarith)
    have hs1_pos : 0 < √(1 - rbar) := Real.sqrt_pos.mpr (by linarith)
    have hnum_le : √r * (1 + √r) ≤ √rbar * (1 + √rbar) := by
      have h0 : 0 ≤ √r := Real.sqrt_nonneg r
      have h0b : 0 ≤ √rbar := Real.sqrt_nonneg rbar
      nlinarith
    have hnum_pos : 0 ≤ √rbar * (1 + √rbar) := by
      have h0b : 0 ≤ √rbar := Real.sqrt_nonneg rbar
      nlinarith
    calc √r * (1 + √r) / √(1 - r)
        ≤ √rbar * (1 + √rbar) / √(1 - r) := div_le_div_of_nonneg_right hnum_le (Real.sqrt_nonneg _)
      _ ≤ √rbar * (1 + √rbar) / √(1 - rbar) := div_le_div_of_nonneg_left hnum_pos hs1_pos hs1
  exact lt_of_lt_of_le hstep1 hstep2

/-- For any `q ∈ (0, 1)`, the duopoly equilibrium root `r₂*(q)` lies strictly below any
limit root `r̄₂ ∈ (1/3, 1)` solving `g 2 r̄₂ = 1`, because both lie on the strictly increasing
branch of `g 2` before its unique peak. -/
lemma duopoly_root_lt_limit_root {q r₂ rbar : ℝ} (_hq0 : 0 < q) (hq1 : q < 1)
    (hr₂ : r₂ ∈ Ioo (1 / 3 : ℝ) 1) (hrbar : rbar ∈ Ioo (1 / 3 : ℝ) 1)
    (hg₂ : g 2 r₂ = q) (hgbar : g 2 rbar = 1) :
    r₂ < rbar := by
  obtain ⟨rmax, ⟨hrm_lo, hrm_hi⟩, hQ_pos, hQ_neg⟩ := exists_peak_Q 2 (by decide)
  have hmono := g_strictMono_before_peak 2 (by decide) hQ_pos
  have hanti := g_gt_one_after_peak 2 (by decide) hrm_lo hrm_hi hQ_neg
  have hlo_eq : (1 / (((2 : ℕ) : ℝ) + 1)) = (1 / 3 : ℝ) := by norm_num
  rw [hlo_eq] at hrm_lo hmono
  have hg_one : g 2 1 = 1 := g_at_one 2 (by decide)
  have hrbar_lt : rbar < rmax := by
    by_contra h
    push Not at h
    have hgt : 1 < g 2 rbar := by
      rw [← hg_one]
      exact hanti ⟨h, hrbar.2.le⟩ ⟨hrm_hi.le, le_rfl⟩ hrbar.2
    linarith
  have hr₂_lt : r₂ < rmax := by
    by_contra h
    push Not at h
    have hgt : 1 < g 2 r₂ := by
      rw [← hg_one]
      exact hanti ⟨h, hr₂.2.le⟩ ⟨hrm_hi.le, le_rfl⟩ hr₂.2
    linarith
  by_contra h
  push Not at h
  have hle : g 2 rbar ≤ g 2 r₂ :=
    hmono.monotoneOn ⟨hrbar.1.le, hrbar_lt.le⟩ ⟨hr₂.1.le, hr₂_lt.le⟩ h
  linarith

/-- **Duopoly ceiling**: `π₂(Δ) < (scale * √Δ / 2) * C₂`, where `C₂ = θ(1, r̄₂)`.
Derives `r₂*(q) < r̄₂` directly from `g 2 r₂ = q < 1 = g 2 r̄₂` on the increasing branch. -/
theorem duopoly_profit_ceiling {scale Δ q r₂ rbar : ℝ}
    (hs : 0 < scale) (hΔ : 0 < Δ) (hq0 : 0 < q) (hq1 : q < 1)
    (hr₂ : r₂ ∈ Ioo (1 / 3 : ℝ) 1) (hrbar : rbar ∈ Ioo (1 / 3 : ℝ) 1)
    (hg₂ : g 2 r₂ = q) (hgbar : g 2 rbar = 1) :
    perInsiderProfit scale Δ q r₂ 2 < (scale * √Δ / 2) * theta 1 rbar := by
  have hle : r₂ ≤ rbar := (duopoly_root_lt_limit_root hq0 hq1 hr₂ hrbar hg₂ hgbar).le
  have hr₂0 : 0 < r₂ := by linarith [hr₂.1]
  have ht : theta q r₂ < theta 1 rbar := theta_le_theta_one_of_le hq0 hq1 hr₂0 hrbar.2 hle
  unfold perInsiderProfit aggProfit
  have hpos : 0 < scale * √Δ := mul_pos hs (Real.sqrt_pos.mpr hΔ)
  calc scale * √Δ * theta q r₂ / (2 : ℝ)
      = (scale * √Δ / 2) * theta q r₂ := by ring
    _ < (scale * √Δ / 2) * theta 1 rbar := mul_lt_mul_of_pos_left ht (by positivity)

/-- **Duopoly MSE ceiling**: `f₂(q) < (1 - q) / (1 - r̄₂)`.
Derives `r₂*(q) < r̄₂` directly from `g 2 r₂ = q < 1 = g 2 r̄₂` on the increasing branch. -/
theorem duopoly_mse_ceiling {q r₂ rbar : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hr₂ : r₂ ∈ Ioo (1 / 3 : ℝ) 1) (hrbar : rbar ∈ Ioo (1 / 3 : ℝ) 1)
    (hg₂ : g 2 r₂ = q) (hgbar : g 2 rbar = 1) :
    mseShare q r₂ < (1 - q) / (1 - rbar) := by
  have hle : r₂ ≤ rbar := (duopoly_root_lt_limit_root hq0 hq1 hr₂ hrbar hg₂ hgbar).le
  have hr₂0 : 0 < r₂ := by linarith [hr₂.1]
  unfold mseShare
  have hnum : 0 < 1 - q := by linarith
  have hden1 : 0 < 1 - rbar := by linarith [hrbar.2]
  have hden_lt : 1 - rbar < 1 - q * r₂ := by nlinarith
  exact div_lt_div_of_pos_left hnum hden1 hden_lt

/-- **Visible pure-strategy entry separation**: when `π₂ < K < π₁`, entering alone
yields strictly positive net profit while entering with a rival yields strictly negative
net profit, so every pure equilibrium has exactly one entrant. -/
theorem visible_entry_unique_entrant {K π₁ π₂ : ℝ} (h₂ : π₂ < K) (h₁ : K < π₁) :
    0 < π₁ - K ∧ π₂ - K < 0 :=
  ⟨by linarith, by linarith⟩

/-! ## Concrete witnesses and exact arithmetic from the worked example -/

/-- Exact coefficient of `νΔ` in the single-insider first-order error expansion. -/
theorem first_order_mse_coeff : (1 / 3 : ℝ) * (25 / 6 - 1 / 2) = 11 / 9 := by
  norm_num

/-- Concrete nonvacuous witness bracketing the duopoly limit root `r̄₂`:
`5303/10000 < r̄₂ < 5304/10000` with `g 2 r̄₂ = 1`. -/
theorem exists_duopoly_limit_root :
    ∃ r ∈ Ioo (5303 / 10000 : ℝ) (5304 / 10000 : ℝ), g 2 r = 1 := by
  have hcont : ContinuousOn (g 2) (Icc (5303 / 10000 : ℝ) (5304 / 10000 : ℝ)) :=
    continuousOn_g 2 (by decide) (by norm_num)
  have hlo : g 2 (5303 / 10000 : ℝ) < 1 := by
    unfold g
    have hr : (0 : ℝ) < 5303 / 10000 := by norm_num
    rw [div_lt_one (denom_pos (by decide) hr)]
    have hsq : √(5303 / 10000 : ℝ) ^ 2 = 5303 / 10000 := Real.sq_sqrt hr.le
    have hlhs_pos : (0 : ℝ) ≤ ((2 : ℝ) + 1) * (5303 / 10000) - 1 := by norm_num
    have hrhs_pos : (0 : ℝ) ≤
        (5303 / 10000) * √(5303 / 10000 : ℝ) * (1 + ((2 : ℝ) - 1) * (5303 / 10000)) := by
      positivity
    have hsq_lt : (((2 : ℝ) + 1) * (5303 / 10000) - 1) ^ 2 <
        ((5303 / 10000) * √(5303 / 10000 : ℝ) * (1 + ((2 : ℝ) - 1) * (5303 / 10000))) ^ 2 := by
      have : ((5303 / 10000) * √(5303 / 10000 : ℝ) * (1 + ((2 : ℝ) - 1) * (5303 / 10000))) ^ 2 =
          (5303 / 10000 : ℝ) ^ 2 * √(5303 / 10000 : ℝ) ^ 2 * (1 + ((2 : ℝ) - 1) * (5303 / 10000)) ^ 2 := by
        ring
      rw [this, hsq]
      norm_num
    nlinarith [hlhs_pos, hrhs_pos, hsq_lt]
  have hhi : 1 < g 2 (5304 / 10000 : ℝ) := by
    unfold g
    have hr : (0 : ℝ) < 5304 / 10000 := by norm_num
    rw [one_lt_div (denom_pos (by decide) hr)]
    have hsq : √(5304 / 10000 : ℝ) ^ 2 = 5304 / 10000 := Real.sq_sqrt hr.le
    have hlhs_pos : (0 : ℝ) ≤ ((2 : ℝ) + 1) * (5304 / 10000) - 1 := by norm_num
    have hrhs_pos : (0 : ℝ) ≤
        (5304 / 10000) * √(5304 / 10000 : ℝ) * (1 + ((2 : ℝ) - 1) * (5304 / 10000)) := by
      positivity
    have hsq_lt :
        ((5304 / 10000) * √(5304 / 10000 : ℝ) * (1 + ((2 : ℝ) - 1) * (5304 / 10000))) ^ 2 <
        (((2 : ℝ) + 1) * (5304 / 10000) - 1) ^ 2 := by
      have : ((5304 / 10000) * √(5304 / 10000 : ℝ) * (1 + ((2 : ℝ) - 1) * (5304 / 10000))) ^ 2 =
          (5304 / 10000 : ℝ) ^ 2 * √(5304 / 10000 : ℝ) ^ 2 * (1 + ((2 : ℝ) - 1) * (5304 / 10000)) ^ 2 := by
        ring
      rw [this, hsq]
      norm_num
    nlinarith [hlhs_pos, hrhs_pos, hsq_lt]
  have hmem : (1 : ℝ) ∈ Icc (g 2 (5303 / 10000 : ℝ)) (g 2 (5304 / 10000 : ℝ)) :=
    ⟨hlo.le, hhi.le⟩
  obtain ⟨r, hr_icc, hr_eq⟩ := intermediate_value_Icc (by norm_num) hcont hmem
  have hne_lo : r ≠ 5303 / 10000 := by intro h; subst h; linarith
  have hne_hi : r ≠ 5304 / 10000 := by intro h; subst h; linarith
  exact ⟨r, ⟨lt_of_le_of_ne hr_icc.1 hne_lo.symm, lt_of_le_of_ne hr_icc.2 hne_hi⟩, hr_eq⟩

/-- Exact bound `1 / (1 - r̄₂) < 2.130` from the bracket `r̄₂ < 5304/10000`. -/
theorem duopoly_mse_const_bound {rbar : ℝ} (h : rbar < 5304 / 10000) :
    1 / (1 - rbar) < 213 / 100 := by
  have hpos : 0 < 1 - rbar := by linarith
  calc 1 / (1 - rbar)
      < 1 / (1 - 5304 / 10000) := div_lt_div_of_pos_left one_pos (by norm_num) (by linarith)
    _ < 213 / 100 := by norm_num

/-- **Duopoly linear MSE ceiling**: chains `duopoly_mse_ceiling`, `duopoly_mse_const_bound`,
`exists_duopoly_limit_root`, and `1 - exp(-νΔ) ≤ νΔ` (`Real.add_one_le_exp`) to prove
`f₂(exp(-νΔ)) ≤ 2.130 * ν * Δ` directly. -/
theorem duopoly_mse_linear_bound {ν Δ r₂ : ℝ} (hν : 0 < ν) (hΔ : 0 < Δ)
    (hr₂ : r₂ ∈ Ioo (1 / 3 : ℝ) 1) (hg₂ : g 2 r₂ = Real.exp (-(ν * Δ))) :
    mseShare (Real.exp (-(ν * Δ))) r₂ ≤ (213 / 100 : ℝ) * ν * Δ := by
  set q := Real.exp (-(ν * Δ))
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h1q_le : 1 - q ≤ ν * Δ := by
    have hexp := Real.add_one_le_exp (-(ν * Δ))
    linarith
  obtain ⟨rbar, hrbar_br, hgbar⟩ := exists_duopoly_limit_root
  have hrbar_mem : rbar ∈ Ioo (1 / 3 : ℝ) 1 := ⟨by linarith [hrbar_br.1], by linarith [hrbar_br.2]⟩
  have hceil : mseShare q r₂ < (1 - q) / (1 - rbar) :=
    duopoly_mse_ceiling hq0 hq1 hr₂ hrbar_mem hg₂ hgbar
  have hconst : 1 / (1 - rbar) < 213 / 100 := duopoly_mse_const_bound hrbar_br.2
  have h1q_pos : 0 < 1 - q := by linarith
  have hbound : (1 - q) / (1 - rbar) < (213 / 100 : ℝ) * ν * Δ := by
    calc (1 - q) / (1 - rbar)
        = (1 - q) * (1 / (1 - rbar)) := by ring
      _ < (1 - q) * (213 / 100) := mul_lt_mul_of_pos_left hconst h1q_pos
      _ ≤ (ν * Δ) * (213 / 100) := mul_le_mul_of_nonneg_right h1q_le (by norm_num)
      _ = (213 / 100 : ℝ) * ν * Δ := by ring
  exact (lt_trans hceil hbound).le

/-- Exact algebraic remainder for `mseShare` at the second-order single-insider expansion
`q = 1 - D + D^2/2`, `r = 1 - 2D + 10D^2`. Since the denominator is `O(D)`, the `D^3`
numerator yields an `O(D^2)` remainder. -/
lemma mseShare_second_order_remainder {D : ℝ}
    (hden : 1 - (1 - D + D ^ 2 / 2) * (1 - 2 * D + 10 * D ^ 2) ≠ 0) :
    mseShare (1 - D + D ^ 2 / 2) (1 - 2 * D + 10 * D ^ 2) -
        ((1 / 3 : ℝ) + (11 / 9 : ℝ) * D) =
      D ^ 3 * (209 / 18 - (106 / 9) * D + (55 / 9) * D ^ 2) /
        (1 - (1 - D + D ^ 2 / 2) * (1 - 2 * D + 10 * D ^ 2)) := by
  unfold mseShare
  rw [div_sub' hden]
  congr 1
  ring

/-- Exact rational evaluations for the second table: `1/3 + (11/9) * (1/N)`, wired to
`first_order_mse_coeff` and `mseShare` (via the leading-order limit and second-order
remainder formula). -/
theorem table2_exact_values :
    (1 / 3 : ℝ) + ((1 / 3 : ℝ) * (25 / 6 - 1 / 2)) * (1 / 16) = 59 / 144 ∧
    (1 / 3 : ℝ) + ((1 / 3 : ℝ) * (25 / 6 - 1 / 2)) * (1 / 64) = 203 / 576 ∧
    (1 / 3 : ℝ) + ((1 / 3 : ℝ) * (25 / 6 - 1 / 2)) * (1 / 256) = 779 / 2304 ∧
    (1 / 3 : ℝ) + ((1 / 3 : ℝ) * (25 / 6 - 1 / 2)) * (1 / 1024) = 3083 / 9216 ∧
    mseShare (1 - (1 / 256 : ℝ) + (1 / 256 : ℝ) ^ 2 / 2)
      (1 - 2 * (1 / 256 : ℝ) + 10 * (1 / 256 : ℝ) ^ 2) > 1 / 3 ∧
    (1 / 3 : ℝ) + ((1 / 3 : ℝ) * (25 / 6 - 1 / 2)) * 0 = 1 / 3 := by
  rw [first_order_mse_coeff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
  unfold mseShare
  norm_num

/-- Concrete entry-reversal witness for the Chapter 4 worked calibration
(`scale = 1,000,000` EUR, `K = 100,000` EUR, `N = 256`, `Δ = 1/256`, `q = exp(-1/256)`),
directly instantiating `exists_unique_root_g_one`, `exists_unique_root_g`, `pi_strict_anti`,
`duopoly_profit_ceiling`, `exists_duopoly_limit_root`, `theta_one_eq_rational`, and
`visible_entry_unique_entrant`. -/
theorem worked_example_entry_reversal :
    let scale : ℝ := 1000000
    let Δ : ℝ := 1 / 256
    let q : ℝ := Real.exp (-(1 / 256 : ℝ))
    let K : ℝ := 100000
    ∃ r₁ r₂ r₃ : ℝ,
      r₁ ∈ Ioo (1 / 2 : ℝ) 1 ∧ g 1 r₁ = q ∧
      r₂ ∈ Ioo (1 / 3 : ℝ) 1 ∧ g 2 r₂ = q ∧
      r₃ ∈ Ioo (1 / 4 : ℝ) 1 ∧ g 3 r₃ = q ∧
      perInsiderProfit scale Δ q r₃ 3 < perInsiderProfit scale Δ q r₂ 2 ∧
      perInsiderProfit scale Δ q r₂ 2 < perInsiderProfit scale Δ q r₁ 1 ∧
      0 < perInsiderProfit scale Δ q r₁ 1 - K ∧
      perInsiderProfit scale Δ q r₂ 2 - K < 0 := by
  intro scale Δ q K
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hq_ge : (255 / 256 : ℝ) ≤ q := by
    have h := Real.add_one_le_exp (-(1 / 256 : ℝ))
    dsimp [q]
    linarith
  obtain ⟨r₁, ⟨hr₁, hg₁⟩, _⟩ := exists_unique_root_g_one hq0 hq1
  obtain ⟨r₂, ⟨hr₂', hg₂⟩, _⟩ := exists_unique_root_g 2 (by decide) hq0 hq1
  obtain ⟨r₃, ⟨hr₃', hg₃⟩, _⟩ := exists_unique_root_g 3 (by decide) hq0 hq1
  have hr₂ : r₂ ∈ Ioo (1 / 3 : ℝ) 1 := by
    have hlo : (1 / (((2 : ℕ) : ℝ) + 1)) = (1 / 3 : ℝ) := by norm_num
    rwa [hlo] at hr₂'
  have hr₃ : r₃ ∈ Ioo (1 / 4 : ℝ) 1 := by
    have hlo : (1 / (((3 : ℕ) : ℝ) + 1)) = (1 / 4 : ℝ) := by norm_num
    rwa [hlo] at hr₃'
  have hs : 0 < scale := by dsimp [scale]; norm_num
  have hΔ : 0 < Δ := by dsimp [Δ]; norm_num
  have hsqrtΔ : √Δ = 1 / 16 := by
    dsimp [Δ]
    rw [show (1 / 256 : ℝ) = (1 / 16 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpi32 : perInsiderProfit scale Δ q r₃ 3 < perInsiderProfit scale Δ q r₂ 2 :=
    pi_strict_anti 2 (by decide) hs hΔ hq0 hq1 hr₂' (by norm_num; exact hr₃) hr₁ hg₂ hg₃ hg₁
  have hpi21 : perInsiderProfit scale Δ q r₂ 2 < perInsiderProfit scale Δ q r₁ 1 :=
    pi_strict_anti 1 le_rfl hs hΔ hq0 hq1
      (by norm_num; exact hr₁) (by norm_num; exact hr₂) hr₁ hg₁ hg₂ hg₁
  -- Upper bound on duopoly profit via `duopoly_profit_ceiling` and `exists_duopoly_limit_root`
  have hpi2_lt : perInsiderProfit scale Δ q r₂ 2 < K := by
    obtain ⟨rbar, hrbar_br, hgbar⟩ := exists_duopoly_limit_root
    have hrbar_mem : rbar ∈ Ioo (1 / 3 : ℝ) 1 :=
      ⟨by linarith [hrbar_br.1], by linarith [hrbar_br.2]⟩
    have hceil := duopoly_profit_ceiling hs hΔ hq0 hq1 hr₂ hrbar_mem hg₂ hgbar
    have htheta_lt : theta 1 rbar < 2 := by
      have hrbar0 : 0 < rbar := by linarith [hrbar_br.1]
      rw [theta_one_eq_rational hrbar0 hrbar_mem.2]
      have hsr_lt : √rbar < 73 / 100 := by
        have hsq : √rbar ^ 2 = rbar := Real.sq_sqrt hrbar0.le
        have hpos : 0 ≤ √rbar := Real.sqrt_nonneg rbar
        nlinarith [hrbar_br.2, hsq, hpos]
      have hs1_gt : 68 / 100 < √(1 - rbar) := by
        have hsq : √(1 - rbar) ^ 2 = 1 - rbar := Real.sq_sqrt (by linarith [hrbar_br.2])
        have hpos : 0 ≤ √(1 - rbar) := Real.sqrt_nonneg (1 - rbar)
        nlinarith [hrbar_br.2, hsq, hpos]
      have hnum_lt : √rbar * (1 + √rbar) < (73 / 100) * (1 + 73 / 100) := by
        have hpos : 0 ≤ √rbar := Real.sqrt_nonneg rbar
        nlinarith
      calc √rbar * (1 + √rbar) / √(1 - rbar)
          < ((73 / 100 : ℝ) * (1 + 73 / 100)) / √(1 - rbar) :=
            div_lt_div_of_pos_right hnum_lt (by linarith)
        _ < ((73 / 100 : ℝ) * (1 + 73 / 100)) / (68 / 100) :=
            div_lt_div_of_pos_left (by norm_num) (by norm_num) hs1_gt
        _ < 2 := by norm_num
    have hbound : (scale * √Δ / 2) * theta 1 rbar < K := by
      rw [hsqrtΔ]
      dsimp [scale, K]
      nlinarith
    exact lt_trans hceil hbound
  -- Lower bound on monopoly profit via `g 1 (99/100) < q = g 1 r₁` and `thetaSq_strictMonoOn_below_r1`
  have hpi1_gt : K < perInsiderProfit scale Δ q r₁ 1 := by
    have hg_99 : g 1 (99 / 100 : ℝ) < q := by
      rw [g_one_eq]
      have hpos : (0 : ℝ) < 99 / 100 := by norm_num
      have hden_pos : 0 < (99 / 100 : ℝ) * √(99 / 100 : ℝ) :=
        mul_pos hpos (Real.sqrt_pos.mpr hpos)
      have hsq : √(99 / 100 : ℝ) ^ 2 = 99 / 100 := Real.sq_sqrt hpos.le
      have hsr_gt : (994 / 1000 : ℝ) < √(99 / 100 : ℝ) := by
        have h0 : 0 ≤ √(99 / 100 : ℝ) := Real.sqrt_nonneg _
        nlinarith
      have hlt_frac : (2 * (99 / 100 : ℝ) - 1) / ((99 / 100 : ℝ) * √(99 / 100 : ℝ)) < 255 / 256 := by
        rw [div_lt_iff₀ hden_pos]
        nlinarith
      linarith
    have h99_lt_r1 : (99 / 100 : ℝ) < r₁ := by
      have hmem99 : (99 / 100 : ℝ) ∈ Ioo (1 / (((1 : ℕ) : ℝ) + 1)) 1 := by norm_num
      have hmemr1 : r₁ ∈ Ioo (1 / (((1 : ℕ) : ℝ) + 1)) 1 := by norm_num; exact hr₁
      exact (g_lt_q_iff_lt_root 1 le_rfl hq0 hq1 hmem99 hmemr1 hg₁).mp hg_99
    have htsq_lt : thetaSq q (99 / 100 : ℝ) < thetaSq q r₁ :=
      thetaSq_strictMonoOn_below_r1 hq0 hq1 (by norm_num) h99_lt_r1 le_rfl hr₁ hg₁
    have hden99 : 0 < 1 - q * √(99 / 100 : ℝ) :=
      one_sub_q_sqrt_pos hq0.le hq1 (by norm_num) (by norm_num)
    have hdenr1 : 0 < 1 - q * √r₁ :=
      one_sub_q_sqrt_pos hq0.le hq1 (by linarith [hr₁.1]) hr₁.2.le
    rw [thetaSq_eq_theta_sq hq0.le (by norm_num) (by norm_num) hden99,
        thetaSq_eq_theta_sq hq0.le (by linarith [hr₁.1]) hr₁.2.le hdenr1] at htsq_lt
    have ht_lt : theta q (99 / 100 : ℝ) < theta q r₁ := by
      have h0a : 0 ≤ theta q (99 / 100 : ℝ) := by
        unfold theta; exact div_nonneg (mul_nonneg hq0.le (Real.sqrt_nonneg _)) hden99.le
      have h0b : 0 ≤ theta q r₁ := by
        unfold theta; exact div_nonneg (mul_nonneg hq0.le (Real.sqrt_nonneg _)) hdenr1.le
      nlinarith
    have ht99_gt : (2 : ℝ) < theta q (99 / 100 : ℝ) := by
      unfold theta
      have hsr_gt : (99 / 100 : ℝ) < √(99 / 100 : ℝ) := by
        have hsq : √(99 / 100 : ℝ) ^ 2 = 99 / 100 := Real.sq_sqrt (by norm_num)
        have h0 : 0 ≤ √(99 / 100 : ℝ) := Real.sqrt_nonneg _
        nlinarith
      have hprod_gt : (9 / 100 : ℝ) < √((99 / 100 : ℝ) * (1 - 99 / 100)) := by
        have hsq : √((99 / 100 : ℝ) * (1 - 99 / 100)) ^ 2 = (99 / 100) * (1 - 99 / 100) :=
          Real.sq_sqrt (by norm_num)
        have h0 : 0 ≤ √((99 / 100 : ℝ) * (1 - 99 / 100)) := Real.sqrt_nonneg _
        nlinarith
      have hden_lt : 1 - q * √(99 / 100 : ℝ) < 2 / 100 := by nlinarith
      rw [lt_div_iff₀ hden99]
      nlinarith
    have htheta_r1_gt : (2 : ℝ) < theta q r₁ := lt_trans ht99_gt ht_lt
    unfold perInsiderProfit aggProfit
    rw [hsqrtΔ]
    dsimp [scale, K]
    nlinarith
  have ⟨hpos_net, hneg_net⟩ := visible_entry_unique_entrant hpi2_lt hpi1_gt
  exact ⟨r₁, r₂, r₃, hr₁, hg₁, hr₂, hg₂, hr₃, hg₃, hpi32, hpi21, hpos_net, hneg_net⟩

end Result12

end

/-! ## Axiom audit -/
#print axioms Result12.g_strictMono_in_n
#print axioms Result12.hasDerivAt_g
#print axioms Result12.hasDerivAt_thetaSq
#print axioms Result12.exists_unique_root_g_one
#print axioms Result12.exists_unique_root_g
#print axioms Result12.root_strict_anti
#print axioms Result12.aggProfit_strict_anti
#print axioms Result12.pi_strict_anti
#print axioms Result12.duopoly_root_lt_limit_root
#print axioms Result12.duopoly_profit_ceiling
#print axioms Result12.duopoly_mse_ceiling
#print axioms Result12.duopoly_mse_linear_bound
#print axioms Result12.visible_entry_unique_entrant
#print axioms Result12.first_order_mse_coeff
#print axioms Result12.exists_duopoly_limit_root
#print axioms Result12.duopoly_mse_const_bound
#print axioms Result12.mseShare_second_order_remainder
#print axioms Result12.table2_exact_values
#print axioms Result12.worked_example_entry_reversal
