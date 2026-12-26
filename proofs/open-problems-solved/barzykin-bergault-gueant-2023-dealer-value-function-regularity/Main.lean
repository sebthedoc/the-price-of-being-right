import Mathlib

/-!
# BBG (2023) Dealer Value-Function Regularity — Continuous `ℝ` Formal Proofs (Lean 4.36 + Mathlib)

Formal continuous-variable (`ℝ`) proofs for Barzykin–Bergault–Guéant (2023),
*Mathematical Finance* 33(1), 41–79 (`arXiv:2106.06974v6`), equation `(HJ)`.

Main theorems (zero `sorry`, zero `native_decide`, standard axioms only):
1. `not_semiConvex_scaled_three_halves`: For every `a > 0` and every `C : ℝ`,
   `q ↦ -a * |q|^(3/2) + C * q^2` is NOT convex on `[-1, 1]`.
2. `not_semiConvex_uThreeHalves`: Special case `a = 1`: `u(q) = -|q|^(3/2)` is NOT
   semi-convex on `[-1, 1]`.
3. `not_semiConvex_uBarrier`: Special case `a = 2/3`: the exact stationary HJ barrier
   `u(q) = -(2/3) * |q|^(3/2)` is NOT semi-convex on `[-1, 1]`.
4. `stationary_hj_eq_uBarrier`: For ALL `q : ℝ`, `uBarrier q = -(2/3) * |q|^(3/2)`
   satisfies `(deriv uBarrier q)^2 - |q| = 0` (the exact stationary HJ equation
   for `L(v) = v^2 / 4`, `η = 1/2`, `ψ(q) = |q|`, `c = 1`).
5. `not_semiConcave_uAbs`: For every `c > 0` and every `C : ℝ`,
   `q ↦ c * |q| - C * q^2` is NOT concave on `[-1, 1]` (so `u(q) = c * |q|` is NOT
   semi-concave on `[-1, 1]`).
6. `not_differentiableAt_zero_uAbs`: For every `c > 0`, `q ↦ c * |q|` is NOT
   differentiable at `0`.
7. `not_contDiffAt_one_zero_uAbs` / `not_contDiff_one_uAbs`: For every `c > 0`,
   `q ↦ c * |q|` is NOT `C^1` at `0` (hence not `C^1` on `ℝ`).
8. `bbg_regularity_failures_real`: Combined summary theorem.
-/

namespace BBG2023

/-- Model non-semi-convex function `u(q) = -|q|^(3/2)`. -/
noncomputable def uThreeHalves (q : ℝ) : ℝ := -(|q| ^ ((3 : ℝ) / 2))

/-- Exact stationary HJ barrier `u(q) = -(2/3) * |q|^(3/2)` for `η = 1/2, c = 1`. -/
noncomputable def uBarrier (q : ℝ) : ℝ := -((2 : ℝ) / 3) * (|q| ^ ((3 : ℝ) / 2))

/-- Model non-semi-concave / non-`C¹` function `u(q) = c * |q|`. -/
noncomputable def uAbs (c : ℝ) (q : ℝ) : ℝ := c * |q|

/-- Helper: `((1/m)^2)^(3/2) = (1/m)^3` for `m > 0`. -/
private lemma inv_sq_rpow_three_halves (m : ℝ) (hm : 0 < m) :
    ((1 / m) ^ (2 : ℕ)) ^ ((3 : ℝ) / 2) = (1 / m) ^ (3 : ℕ) := by
  have hpos : (0 : ℝ) ≤ 1 / m := by positivity
  rw [← Real.rpow_natCast (1 / m) 2, ← Real.rpow_mul hpos]
  norm_num

/-- Generalized non-semi-convexity on `[-1, 1]` for `u(q) = -a * |q|^(3/2)` with `a > 0`.
    No constant `C : ℝ` makes `q ↦ -a * |q|^(3/2) + C * q^2` convex on `[-1, 1]`. -/
theorem not_semiConvex_scaled_three_halves (a : ℝ) (ha : 0 < a) (C : ℝ) :
    ¬ ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (fun q => -a * |q| ^ ((3 : ℝ) / 2) + C * q ^ 2) := by
  intro hconv
  -- Choose natural number `m ≥ 1` such that `a * m > C`.
  obtain ⟨n, hn⟩ := exists_nat_gt (max C 0 / a)
  let m : ℝ := (n + 1 : ℕ)
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ge1 : (1 : ℝ) ≤ m := by
    dsimp [m]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have ham_gt_C : C < a * m := by
    have hn_lt_m : (n : ℝ) < m := by
      dsimp [m]
      push_cast
      linarith
    have h1 : max C 0 / a < m := lt_trans hn hn_lt_m
    have h2 : max C 0 < a * m := by
      rwa [div_lt_iff₀ ha, mul_comm] at h1
    exact lt_of_le_of_lt (le_max_left C 0) h2
  -- Set `q = (1 / m)^2 ∈ [0, 1]`, so `q, -q ∈ [-1, 1]`.
  let q : ℝ := (1 / m) ^ (2 : ℕ)
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_le1 : q ≤ 1 := by
    dsimp [q]
    have hinv_nn : 0 ≤ 1 / m := by positivity
    have hinv_le1 : 1 / m ≤ 1 := by
      rw [div_le_one hm_pos]
      exact hm_ge1
    nlinarith
  have hq_mem : q ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hq_le1⟩
  have hnq_mem : -q ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  -- Apply midpoint convexity at `q` and `-q`.
  have hmid := hconv.2 hq_mem hnq_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hzero_arg : (1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (-q) = 0 := by
    simp [smul_eq_mul]
  rw [hzero_arg] at hmid
  dsimp only at hmid
  have h0 : -a * |(0 : ℝ)| ^ ((3 : ℝ) / 2) + C * (0 : ℝ) ^ 2 = 0 := by
    simp [Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0)]
  rw [h0] at hmid
  simp only [smul_eq_mul, abs_neg, abs_of_nonneg hq_nonneg, neg_sq] at hmid
  have hineq : a * q ^ ((3 : ℝ) / 2) ≤ C * q ^ 2 := by linarith
  -- Evaluate `q^(3/2) = (1/m)^3` and `q^2 = (1/m)^4`.
  have hq32 : q ^ ((3 : ℝ) / 2) = (1 / m) ^ (3 : ℕ) := inv_sq_rpow_three_halves m hm_pos
  have hq2 : q ^ (2 : ℕ) = (1 / m) ^ (4 : ℕ) := by
    dsimp [q]
    ring
  rw [hq32, hq2] at hineq
  -- Multiply by `m^4 > 0` to get `a * m ≤ C`, contradicting `C < a * m`.
  have hm4_pos : 0 < m ^ (4 : ℕ) := by positivity
  have hmul : a * (1 / m) ^ (3 : ℕ) * m ^ (4 : ℕ) ≤ C * (1 / m) ^ (4 : ℕ) * m ^ (4 : ℕ) :=
    mul_le_mul_of_nonneg_right hineq (le_of_lt hm4_pos)
  have hLHS : a * (1 / m) ^ (3 : ℕ) * m ^ (4 : ℕ) = a * m := by
    field_simp [ne_of_gt hm_pos]
  have hRHS : C * (1 / m) ^ (4 : ℕ) * m ^ (4 : ℕ) = C := by
    field_simp [ne_of_gt hm_pos]
  rw [hLHS, hRHS] at hmul
  linarith

/-- `u(q) = -|q|^(3/2)` is NOT semi-convex on `[-1, 1]`. -/
theorem not_semiConvex_uThreeHalves (C : ℝ) :
    ¬ ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (fun q => uThreeHalves q + C * q ^ 2) := by
  have hf : (fun q : ℝ => uThreeHalves q + C * q ^ 2) =
      (fun q : ℝ => -(1 : ℝ) * |q| ^ ((3 : ℝ) / 2) + C * q ^ 2) := by
    ext q
    simp [uThreeHalves]
  rw [hf]
  exact not_semiConvex_scaled_three_halves 1 (by norm_num) C

/-- The exact stationary HJ barrier `u(q) = -(2/3) * |q|^(3/2)` is NOT semi-convex on `[-1, 1]`. -/
theorem not_semiConvex_uBarrier (C : ℝ) :
    ¬ ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (fun q => uBarrier q + C * q ^ 2) := by
  exact not_semiConvex_scaled_three_halves ((2 : ℝ) / 3) (by norm_num) C

/-- For `q > 0`, `uBarrier` has derivative `-√q`. -/
theorem hasDerivAt_uBarrier_pos {q : ℝ} (hq : 0 < q) :
    HasDerivAt uBarrier (-(Real.sqrt q)) q := by
  have hd : HasDerivAt (fun x : ℝ => x ^ ((3 : ℝ) / 2))
      (((3 : ℝ) / 2) * q ^ (((3 : ℝ) / 2) - 1)) q :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hq))
  have hd2 : HasDerivAt (fun x : ℝ => -((2 : ℝ) / 3) * (x ^ ((3 : ℝ) / 2)))
      (-((2 : ℝ) / 3) * (((3 : ℝ) / 2) * q ^ (((3 : ℝ) / 2) - 1))) q :=
    hd.const_mul (-((2 : ℝ) / 3))
  have hval : -((2 : ℝ) / 3) * (((3 : ℝ) / 2) * q ^ (((3 : ℝ) / 2) - 1)) = -(Real.sqrt q) := by
    have hexp : ((3 : ℝ) / 2) - 1 = (1 : ℝ) / 2 := by norm_num
    rw [hexp, ← Real.sqrt_eq_rpow]
    ring
  rw [hval] at hd2
  refine hd2.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hq] with x hx
  simp [uBarrier, abs_of_pos (Set.mem_Ioi.mp hx)]

/-- For `q < 0`, `uBarrier` has derivative `√(-q)`. -/
theorem hasDerivAt_uBarrier_neg {q : ℝ} (hq : q < 0) :
    HasDerivAt uBarrier (Real.sqrt (-q)) q := by
  have hpos : 0 < -q := by linarith
  have h1 : HasDerivAt (fun x : ℝ => -x) (-1) q := (hasDerivAt_id q).neg
  have h2 : HasDerivAt (fun x : ℝ => x ^ ((3 : ℝ) / 2))
      (((3 : ℝ) / 2) * (-q) ^ (((3 : ℝ) / 2) - 1)) (-q) :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hpos))
  have h3 := (h2.comp q h1).const_mul (-((2 : ℝ) / 3))
  have hval : -((2 : ℝ) / 3) * ((((3 : ℝ) / 2) * (-q) ^ (((3 : ℝ) / 2) - 1)) * (-1)) =
      Real.sqrt (-q) := by
    have hexp : ((3 : ℝ) / 2) - 1 = (1 : ℝ) / 2 := by norm_num
    rw [hexp, ← Real.sqrt_eq_rpow]
    ring
  rw [hval] at h3
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hq] with x hx
  simp [uBarrier, abs_of_neg (Set.mem_Iio.mp hx)]

/-- At `q = 0`, `uBarrier` has derivative `0` (so `uBarrier` is differentiable everywhere!). -/
theorem hasDerivAt_uBarrier_zero : HasDerivAt uBarrier 0 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have h0 : uBarrier 0 = 0 := by
    simp [uBarrier, Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0)]
  simp only [zero_add, h0, sub_zero, smul_eq_mul, mul_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hdelta_pos : 0 < (3 / 2 * c) ^ (2 : ℕ) := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hdelta_pos] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  rw [Real.norm_eq_abs, Real.norm_eq_abs, uBarrier, abs_mul, abs_neg]
  have hcoef : |(2 : ℝ) / 3| = (2 : ℝ) / 3 := by norm_num
  rw [hcoef]
  have habs_nn : 0 ≤ |h| := abs_nonneg h
  have hsplit : |h| ^ ((3 : ℝ) / 2) = |h| * Real.sqrt |h| := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' habs_nn (by norm_num)]
    norm_num
  rw [abs_of_nonneg (Real.rpow_nonneg habs_nn _), hsplit]
  have hsqrt : Real.sqrt |h| ≤ (3 / 2) * c := by
    have hlt : |h| ≤ ((3 / 2) * c) ^ (2 : ℕ) := le_of_lt hh
    calc Real.sqrt |h| ≤ Real.sqrt (((3 / 2) * c) ^ (2 : ℕ)) := Real.sqrt_le_sqrt hlt
      _ = (3 / 2) * c := Real.sqrt_sq (by positivity)
  nlinarith

/-- Exact continuous stationary Hamilton–Jacobi equation on all of `ℝ`:
    for `L(v) = v^2 / 4` (`η = 1/2`), `H(p) = p^2`, and `ψ(q) = |q|` (`c = 1`),
    `uBarrier(q) = -(2/3) * |q|^(3/2)` satisfies `H(u'(q)) - ψ(q) = 0` everywhere on `ℝ`. -/
theorem stationary_hj_eq_uBarrier (q : ℝ) :
    (deriv uBarrier q) ^ 2 - |q| = 0 := by
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · rw [(hasDerivAt_uBarrier_neg hq).deriv]
    rw [Real.sq_sqrt (by linarith), abs_of_neg hq]
    ring
  · rw [hasDerivAt_uBarrier_zero.deriv]
    simp
  · rw [(hasDerivAt_uBarrier_pos hq).deriv]
    rw [neg_sq, Real.sq_sqrt (le_of_lt hq), abs_of_pos hq]
    ring

/-- Non-semi-concavity of `u(q) = c * |q|` (`c > 0`) on `[-1, 1]`:
    no constant `C : ℝ` makes `q ↦ c * |q| - C * q^2` concave on `[-1, 1]`. -/
theorem not_semiConcave_uAbs (c : ℝ) (hc : 0 < c) (C : ℝ) :
    ¬ ConcaveOn ℝ (Set.Icc (-1 : ℝ) 1) (fun q => uAbs c q - C * q ^ 2) := by
  intro hconc
  obtain ⟨n, hn⟩ := exists_nat_gt (max C 0 / c)
  let m : ℝ := (n + 1 : ℕ)
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ge1 : (1 : ℝ) ≤ m := by
    dsimp [m]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hcm_gt_C : C < c * m := by
    have hn_lt_m : (n : ℝ) < m := by
      dsimp [m]
      push_cast
      linarith
    have h1 : max C 0 / c < m := lt_trans hn hn_lt_m
    have h2 : max C 0 < c * m := by
      rwa [div_lt_iff₀ hc, mul_comm] at h1
    exact lt_of_le_of_lt (le_max_left C 0) h2
  let h : ℝ := 1 / m
  have hh_pos : 0 < h := by positivity
  have hh_le1 : h ≤ 1 := by
    dsimp [h]
    rw [div_le_one hm_pos]
    exact hm_ge1
  have hh_mem : h ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hh_le1⟩
  have hnh_mem : -h ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hmid := hconc.2 hh_mem hnh_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hzero_arg : (1 / 2 : ℝ) • h + (1 / 2 : ℝ) • (-h) = 0 := by
    simp [smul_eq_mul]
  rw [hzero_arg] at hmid
  simp only [uAbs, smul_eq_mul, abs_zero, mul_zero, abs_neg, abs_of_pos hh_pos, neg_sq] at hmid
  have hineq : c * h ≤ C * h ^ 2 := by linarith
  have hmul : c * h * m ^ (2 : ℕ) ≤ C * h ^ 2 * m ^ (2 : ℕ) :=
    mul_le_mul_of_nonneg_right hineq (by positivity)
  have hLHS : c * h * m ^ (2 : ℕ) = c * m := by
    dsimp [h]
    field_simp [ne_of_gt hm_pos]
  have hRHS : C * h ^ 2 * m ^ (2 : ℕ) = C := by
    dsimp [h]
    field_simp [ne_of_gt hm_pos]
  rw [hLHS, hRHS] at hmul
  linarith

/-- For every `c > 0`, `u(q) = c * |q|` is NOT differentiable at `0`. -/
theorem not_differentiableAt_zero_uAbs (c : ℝ) (hc : 0 < c) :
    ¬ DifferentiableAt ℝ (uAbs c) 0 := by
  intro hd
  have hpos : HasDerivWithinAt (uAbs c) c (Set.Ici 0) 0 := by
    have hlin : HasDerivWithinAt (fun q : ℝ => c * q) c (Set.Ici 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).hasDerivWithinAt
    exact hlin.congr (fun q hq => by simp [uAbs, abs_of_nonneg (Set.mem_Ici.mp hq)]) (by simp [uAbs])
  have hneg : HasDerivWithinAt (uAbs c) (-c) (Set.Iic 0) 0 := by
    have hlin : HasDerivWithinAt (fun q : ℝ => -c * q) (-c) (Set.Iic 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-c)).hasDerivWithinAt
    exact hlin.congr (fun q hq => by simp [uAbs, abs_of_nonpos (Set.mem_Iic.mp hq)]) (by simp [uAbs])
  have hd_pos : deriv (uAbs c) 0 = c := by
    have h1 := hd.hasDerivAt.hasDerivWithinAt (s := Set.Ici 0)
    rw [← h1.derivWithin (uniqueDiffWithinAt_Ici 0), hpos.derivWithin (uniqueDiffWithinAt_Ici 0)]
  have hd_neg : deriv (uAbs c) 0 = -c := by
    have h1 := hd.hasDerivAt.hasDerivWithinAt (s := Set.Iic 0)
    rw [← h1.derivWithin (uniqueDiffWithinAt_Iic 0), hneg.derivWithin (uniqueDiffWithinAt_Iic 0)]
  linarith

/-- For every `c > 0`, `u(q) = c * |q|` is NOT `C¹` at `0`. -/
theorem not_contDiffAt_one_zero_uAbs (c : ℝ) (hc : 0 < c) :
    ¬ ContDiffAt ℝ 1 (uAbs c) 0 := by
  intro hcd
  exact not_differentiableAt_zero_uAbs c hc (hcd.differentiableAt (by norm_num))

/-- For every `c > 0`, `u(q) = c * |q|` is NOT `C¹` on `ℝ`. -/
theorem not_contDiff_one_uAbs (c : ℝ) (hc : 0 < c) :
    ¬ ContDiff ℝ 1 (uAbs c) := by
  intro hcd
  exact not_contDiffAt_one_zero_uAbs c hc hcd.contDiffAt

/-- Combined summary theorem over continuous `ℝ` in Mathlib:
    all four regularity properties fail for elementary witnesses in the BBG (2023)
    Section 2.2 assumption class. -/
theorem bbg_regularity_failures_real (c : ℝ) (hc : 0 < c) :
    (∀ C : ℝ, ¬ ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (fun q => uThreeHalves q + C * q ^ 2)) ∧
    (∀ C : ℝ, ¬ ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (fun q => uBarrier q + C * q ^ 2)) ∧
    (∀ q : ℝ, (deriv uBarrier q) ^ 2 - |q| = 0) ∧
    (∀ C : ℝ, ¬ ConcaveOn ℝ (Set.Icc (-1 : ℝ) 1) (fun q => uAbs c q - C * q ^ 2)) ∧
    ¬ DifferentiableAt ℝ (uAbs c) 0 ∧
    ¬ ContDiff ℝ 1 (uAbs c) :=
  ⟨not_semiConvex_uThreeHalves,
   not_semiConvex_uBarrier,
   stationary_hj_eq_uBarrier,
   not_semiConcave_uAbs c hc,
   not_differentiableAt_zero_uAbs c hc,
   not_contDiff_one_uAbs c hc⟩

#print axioms BBG2023.not_semiConvex_scaled_three_halves
#print axioms BBG2023.not_semiConvex_uThreeHalves
#print axioms BBG2023.not_semiConvex_uBarrier
#print axioms BBG2023.stationary_hj_eq_uBarrier
#print axioms BBG2023.not_semiConcave_uAbs
#print axioms BBG2023.not_differentiableAt_zero_uAbs
#print axioms BBG2023.not_contDiff_one_uAbs
#print axioms BBG2023.bbg_regularity_failures_real

end BBG2023
