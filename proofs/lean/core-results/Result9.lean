import Mathlib

/-!
# Result 9: When correctors pay, and not only how much, decides how wrong the price stays

Self-contained Lean 4 formalization of the deterministic, algebraic, variational,
and calculus core of Result 9 from *The Price of Being Right*
(source: `result-9-when-correctors-pay.txt`, Chapter 7, Section 7.3.7;
`s3_contracts.tex`: Theorem 3.1 `gl:thm:entry`, Proposition 3.4 `gl:prop:level`,
Theorem 3.6 `gl:thm:gibbs`, Corollary 3.7 `gl:cor:band`, Theorem 3.8 `gl:thm:mix`).

Continuous-time stochastic inputs (Girsanov total-variation convergence, monotone
convergence over truncation, predictable-process approximation to the pointwise
ceiling `ψ*(e_t) ≤ k`, 1D diffusion time reversal, and reflected Brownian motion
local time) enter cleanly as explicit hypotheses rather than axioms.

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
Upgraded from `Result9.lean` to close the concrete fixable items identified in
`STATEMENT_CHECK.md`:
- Explicit variational `IsGreatest` / `sSup` characterizations of `psiStarQuad`
  and `psiStarTruncQuad`, plus pointwise convergence `ψ*_m(z) → ψ*(z)` as `m → ∞`.
- Limiting `x = 0` `IsGLB` companion to `min_capacity_cost_isLeast`.
- Non-vacuity (`Nonempty ι` and `V₀ > 2k` entry condition) companions to
  `advance_hire_eq_two_k`.
- Direct links from `uniformBandVar` and `onDemandRWVar` to the integral
  theorem `uniformBand_second_moment`.
- Additional nonvacuous witnesses for `advance_hire_eq_two_k_nonvacuous`,
  `gibbs_unique_capacity`, and `result9_core_comparison`.
-/

open scoped BigOperators
open Set

namespace Result9

noncomputable section

/-! ## 1. Quadratic trading cost, Legendre–Fenchel conjugate, and truncation -/

/-- Quadratic flow trading cost `ψ(x) = x² / 2` per unit of capacity. -/
def psiQuad (x : ℝ) : ℝ := x ^ 2 / 2

/-- Legendre–Fenchel conjugate `ψ*(z) = z² / 2` of `psiQuad`. -/
def psiStarQuad (z : ℝ) : ℝ := z ^ 2 / 2

/-- Truncated conjugate `ψ*_m(z) = sup_{|x| ≤ m} {x z - x² / 2}`. -/
def psiStarTruncQuad (z m : ℝ) : ℝ :=
  if |z| ≤ m then z ^ 2 / 2 else m * |z| - m ^ 2 / 2

lemma psiQuad_even (x : ℝ) : psiQuad (-x) = psiQuad x := by
  simp [psiQuad]

lemma psiQuad_nonneg (x : ℝ) : 0 ≤ psiQuad x := by
  unfold psiQuad
  positivity

lemma psiQuad_zero : psiQuad 0 = 0 := by
  simp [psiQuad]

lemma psiStarQuad_nonneg (z : ℝ) : 0 ≤ psiStarQuad z := by
  unfold psiStarQuad
  positivity

/-- Fenchel–Young inequality for quadratic cost: `x z - ψ(x) ≤ ψ*(z)`. -/
theorem fenchel_young_quad (x z : ℝ) :
    x * z - psiQuad x ≤ psiStarQuad z := by
  unfold psiQuad psiStarQuad
  nlinarith [sq_nonneg (x - z)]

/-- Equality in Fenchel–Young for quadratic cost holds iff `x = z`. -/
theorem fenchel_young_quad_eq_iff (x z : ℝ) :
    x * z - psiQuad x = psiStarQuad z ↔ x = z := by
  unfold psiQuad psiStarQuad
  constructor
  · intro h
    have hs : (x - z) ^ 2 = 0 := by nlinarith
    have hx : x - z = 0 := eq_zero_of_pow_eq_zero hs
    linarith
  · intro h
    subst h
    ring

/-- Variational optimality of `psiStarQuad`: `z² / 2` is the greatest value of
    `x * z - psiQuad x` over all `x : ℝ`. -/
theorem psiStarQuad_isGreatest (z : ℝ) :
    IsGreatest ((fun x : ℝ => x * z - psiQuad x) '' univ) (psiStarQuad z) := by
  refine ⟨⟨z, mem_univ z, ?_⟩, ?_⟩
  · exact (fenchel_young_quad_eq_iff z z).mpr rfl
  · rintro _ ⟨x, -, rfl⟩
    exact fenchel_young_quad x z

/-- `psiStarQuad z` equals the explicit Legendre–Fenchel supremum
    `sup_{x : ℝ} {x z - ψ(x)}`. -/
theorem psiStarQuad_eq_sSup (z : ℝ) :
    psiStarQuad z = sSup ((fun x : ℝ => x * z - psiQuad x) '' univ) :=
  (psiStarQuad_isGreatest z).csSup_eq.symm

/-- Scaled capacity profit bound: `x e - T ψ(x / T) ≤ T ψ*(e)` for `T > 0`. -/
theorem scaled_profit_le_quad {T : ℝ} (hT : 0 < T) (x e : ℝ) :
    x * e - T * psiQuad (x / T) ≤ T * psiStarQuad e := by
  unfold psiQuad psiStarQuad
  have hT_ne : T ≠ 0 := ne_of_gt hT
  have hsq : 0 ≤ (x - T * e) ^ 2 := sq_nonneg (x - T * e)
  have : T * ((x / T) ^ 2 / 2) = x ^ 2 / (2 * T) := by
    field_simp [hT_ne]
  rw [this]
  have hdiff : T * (e ^ 2 / 2) - (x * e - x ^ 2 / (2 * T)) = (x - T * e) ^ 2 / (2 * T) := by
    field_simp [hT_ne]
    ring
  have hpos : 0 ≤ (x - T * e) ^ 2 / (2 * T) := by positivity
  linarith

/-- Scaled capacity profit achieves `T ψ*(e)` iff the trader acts as a price taker `x = T e`. -/
theorem scaled_profit_eq_iff_quad {T : ℝ} (hT : 0 < T) (x e : ℝ) :
    x * e - T * psiQuad (x / T) = T * psiStarQuad e ↔ x = T * e := by
  unfold psiQuad psiStarQuad
  have hT_ne : T ≠ 0 := ne_of_gt hT
  have : T * ((x / T) ^ 2 / 2) = x ^ 2 / (2 * T) := by
    field_simp [hT_ne]
  rw [this]
  constructor
  · intro h
    have hdiff : (x - T * e) ^ 2 / (2 * T) = 0 := by
      have hid : T * (e ^ 2 / 2) - (x * e - x ^ 2 / (2 * T)) = (x - T * e) ^ 2 / (2 * T) := by
        field_simp [hT_ne]
        ring
      linarith
    have hs : (x - T * e) ^ 2 = 0 := by
      have h2T : (2 * T : ℝ) ≠ 0 := by positivity
      exact (div_eq_zero_iff.mp hdiff).resolve_right h2T
    linarith [eq_zero_of_pow_eq_zero hs]
  · intro h
    subst h
    field_simp [hT_ne]
    ring

lemma psiStarTruncQuad_nonneg (z : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    0 ≤ psiStarTruncQuad z m := by
  unfold psiStarTruncQuad
  split_ifs with h
  · positivity
  · nlinarith [abs_nonneg z]

lemma psiStarTruncQuad_le_mul_abs (z : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    psiStarTruncQuad z m ≤ m * |z| := by
  unfold psiStarTruncQuad
  split_ifs with h
  · have hz2 : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
    rw [hz2]
    nlinarith [abs_nonneg z]
  · nlinarith

lemma psiStarTruncQuad_le_psiStarQuad (z m : ℝ) :
    psiStarTruncQuad z m ≤ psiStarQuad z := by
  unfold psiStarTruncQuad psiStarQuad
  split_ifs with h
  · linarith
  · have hz2 : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
    rw [hz2]
    nlinarith [sq_nonneg (|z| - m)]

lemma psiStarTruncQuad_mono (z : ℝ) {m₁ m₂ : ℝ} (hm : m₁ ≤ m₂) :
    psiStarTruncQuad z m₁ ≤ psiStarTruncQuad z m₂ := by
  unfold psiStarTruncQuad
  have hz2 : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
  split_ifs with h₁ h₂ h₂
  · linarith
  · linarith
  · rw [hz2]
    nlinarith [sq_nonneg (|z| - m₁)]
  · nlinarith

/-- Variational optimality of `psiStarTruncQuad`: for `m ≥ 0`, the piecewise formula
    is the greatest value of `x * z - psiQuad x` over `{x : ℝ | |x| ≤ m}`. -/
theorem psiStarTruncQuad_isGreatest (z : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    IsGreatest ((fun x : ℝ => x * z - psiQuad x) '' {x : ℝ | |x| ≤ m})
      (psiStarTruncQuad z m) := by
  unfold psiStarTruncQuad
  split_ifs with h
  · refine ⟨⟨z, h, ?_⟩, ?_⟩
    · exact (fenchel_young_quad_eq_iff z z).mpr rfl
    · rintro _ ⟨x, -, rfl⟩
      exact fenchel_young_quad x z
  · have hlt : m < |z| := lt_of_not_ge h
    constructor
    · by_cases hz : 0 ≤ z
      · refine ⟨m, by show |m| ≤ m; rw [abs_of_nonneg hm], ?_⟩
        unfold psiQuad
        rw [abs_of_nonneg hz]
      · have hz' : z ≤ 0 := le_of_not_ge hz
        refine ⟨-m, by show |-m| ≤ m; rw [abs_neg, abs_of_nonneg hm], ?_⟩
        unfold psiQuad
        rw [abs_of_nonpos hz']
        ring
    · rintro _ ⟨x, hx, rfl⟩
      have hax : |x| ≤ m := hx
      unfold psiQuad
      have hxz : x * z ≤ |x| * |z| := by
        calc x * z ≤ |x * z| := le_abs_self (x * z)
          _ = |x| * |z| := abs_mul x z
      have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      dsimp only
      rw [hx2]
      have hprod : 0 ≤ (m - |x|) * (2 * |z| - m - |x|) :=
        mul_nonneg (by linarith) (by linarith)
      have hexp : 2 * (m * |z| - m ^ 2 / 2 - (|x| * |z| - |x| ^ 2 / 2)) =
          (m - |x|) * (2 * |z| - m - |x|) := by ring
      linarith

/-- `psiStarTruncQuad z m` equals the explicit truncated Legendre–Fenchel supremum
    `sup_{|x| ≤ m} {x z - ψ(x)}` for `m ≥ 0`. -/
theorem psiStarTruncQuad_eq_sSup (z : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    psiStarTruncQuad z m =
      sSup ((fun x : ℝ => x * z - psiQuad x) '' {x : ℝ | |x| ≤ m}) :=
  (psiStarTruncQuad_isGreatest z hm).csSup_eq.symm

/-- Exact attainment of the untruncated conjugate once `m ≥ |z|`. -/
lemma psiStarTruncQuad_eq_psiStarQuad_of_abs_le (z : ℝ) {m : ℝ} (hm : |z| ≤ m) :
    psiStarTruncQuad z m = psiStarQuad z := by
  unfold psiStarTruncQuad psiStarQuad
  simp [hm]

/-- Pointwise convergence of the truncated conjugate: `ψ*_m(z) → ψ*(z)` as `m → ∞`. -/
theorem psiStarTruncQuad_tendsto_psiStarQuad (z : ℝ) :
    Filter.Tendsto (fun m : ℝ => psiStarTruncQuad z m) Filter.atTop (nhds (psiStarQuad z)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop |z|] with m hm
  exact (psiStarTruncQuad_eq_psiStarQuad_of_abs_le z hm).symm

/-! ## 2. Band half-width duality (Theorem 3.1 / Proposition 3.4 core) -/

/-- General weak duality: if `x z - ψ(x) ≤ k` for some `x > 0`, then `z ≤ (k + ψ(x)) / x`. -/
theorem band_halfwidth_weak_duality (ψ : ℝ → ℝ) {k z x : ℝ}
    (hx : 0 < x) (h : x * z - ψ x ≤ k) :
    z ≤ (k + ψ x) / x := by
  rw [le_div_iff₀ hx]
  linarith

/-- Quadratic ceiling equivalence: `ψ*(z) ≤ k ↔ |z| ≤ √(2k)` for `k ≥ 0`. -/
theorem psiStarQuad_le_iff_abs_le_sqrt {k : ℝ} (hk : 0 ≤ k) (z : ℝ) :
    psiStarQuad z ≤ k ↔ |z| ≤ Real.sqrt (2 * k) := by
  unfold psiStarQuad
  have h2k : 0 ≤ 2 * k := by linarith
  have hsq : Real.sqrt (2 * k) ^ 2 = 2 * k := Real.sq_sqrt h2k
  constructor
  · intro h
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    linarith
  · intro h
    have hsq_le : |z| ^ 2 ≤ Real.sqrt (2 * k) ^ 2 := by
      nlinarith [abs_nonneg z, Real.sqrt_nonneg (2 * k)]
    rw [sq_abs, hsq] at hsq_le
    linarith

/-- For quadratic cost, `√(2k)` is the greatest element of `{z | ψ*(z) ≤ k}`. -/
theorem band_halfwidth_isGreatest_quad {k : ℝ} (hk : 0 ≤ k) :
    IsGreatest {z : ℝ | psiStarQuad z ≤ k} (Real.sqrt (2 * k)) := by
  constructor
  · change psiStarQuad (Real.sqrt (2 * k)) ≤ k
    rw [psiStarQuad_le_iff_abs_le_sqrt hk, abs_of_nonneg (Real.sqrt_nonneg _)]
  · intro z hz
    have h := (psiStarQuad_le_iff_abs_le_sqrt hk z).mp hz
    exact (le_abs_self z).trans h

/-- For quadratic cost with `k > 0`, `√(2k)` is the least value of `(k + ψ(x)) / x` over `x > 0`. -/
theorem band_halfwidth_isLeast_quad {k : ℝ} (hk : 0 < k) :
    IsLeast ((fun x : ℝ => (k + psiQuad x) / x) '' Ioi 0) (Real.sqrt (2 * k)) := by
  have h2k : 0 < 2 * k := by linarith
  have hκ_pos : 0 < Real.sqrt (2 * k) := Real.sqrt_pos.mpr h2k
  have hsq : Real.sqrt (2 * k) ^ 2 = 2 * k := Real.sq_sqrt (le_of_lt h2k)
  constructor
  · refine ⟨Real.sqrt (2 * k), hκ_pos, ?_⟩
    unfold psiQuad
    have hκ_ne : Real.sqrt (2 * k) ≠ 0 := ne_of_gt hκ_pos
    field_simp [hκ_ne]
    rw [show k * 2 = 2 * k by ring, hsq]
    ring
  · rintro _ ⟨x, hx, rfl⟩
    unfold psiQuad
    have hx_pos : 0 < x := hx
    rw [le_div_iff₀ hx_pos]
    nlinarith [sq_nonneg (x - Real.sqrt (2 * k)), hsq]

/-! ## 3. On-demand variational cost limit (Corollary 3.7 cost core) -/

/-- AM–GM lower bound: `√(2k) |x| ≤ x² / (2T) + k T` for `k > 0, T > 0`. -/
theorem min_capacity_cost_le {k T : ℝ} (hk : 0 < k) (hT : 0 < T) (x : ℝ) :
    Real.sqrt (2 * k) * |x| ≤ x ^ 2 / (2 * T) + k * T := by
  have h2k : 0 ≤ 2 * k := by linarith
  have hsq : Real.sqrt (2 * k) ^ 2 = 2 * k := Real.sq_sqrt h2k
  have hT_ne : T ≠ 0 := ne_of_gt hT
  have hdiff : x ^ 2 / (2 * T) + k * T - Real.sqrt (2 * k) * |x| =
      (|x| - Real.sqrt (2 * k) * T) ^ 2 / (2 * T) := by
    have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    rw [hx2]
    field_simp [hT_ne]
    nlinarith [hsq]
  have hpos : 0 ≤ (|x| - Real.sqrt (2 * k) * T) ^ 2 / (2 * T) := by positivity
  linarith

/-- Attainment at `T* = |x| / √(2k)` for `k > 0, x ≠ 0`. -/
theorem min_capacity_cost_eq {k : ℝ} (hk : 0 < k) {x : ℝ} (hx : x ≠ 0) :
    let T_star := |x| / Real.sqrt (2 * k)
    x ^ 2 / (2 * T_star) + k * T_star = Real.sqrt (2 * k) * |x| := by
  intro T_star
  have h2k : 0 < 2 * k := by linarith
  have hκ_pos : 0 < Real.sqrt (2 * k) := Real.sqrt_pos.mpr h2k
  have hκ_ne : Real.sqrt (2 * k) ≠ 0 := ne_of_gt hκ_pos
  have hax_ne : |x| ≠ 0 := abs_ne_zero.mpr hx
  have hsq : Real.sqrt (2 * k) ^ 2 = 2 * k := Real.sq_sqrt (le_of_lt h2k)
  have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  dsimp only [T_star]
  rw [hx2]
  field_simp [hκ_ne, hax_ne]
  nlinarith [hsq]

/-- Exact variational limit: `min_{T > 0} (x² / (2T) + k T) = √(2k) |x|` for `k > 0, x ≠ 0`. -/
theorem min_capacity_cost_isLeast {k : ℝ} (hk : 0 < k) {x : ℝ} (hx : x ≠ 0) :
    IsLeast ((fun T : ℝ => x ^ 2 / (2 * T) + k * T) '' Ioi 0) (Real.sqrt (2 * k) * |x|) := by
  have h2k : 0 < 2 * k := by linarith
  have hκ_pos : 0 < Real.sqrt (2 * k) := Real.sqrt_pos.mpr h2k
  have hax_pos : 0 < |x| := abs_pos.mpr hx
  constructor
  · exact ⟨|x| / Real.sqrt (2 * k), div_pos hax_pos hκ_pos, min_capacity_cost_eq hk hx⟩
  · rintro _ ⟨T, hT, rfl⟩
    exact min_capacity_cost_le hk hT x

/-- Limiting case `x = 0` for `min_capacity_cost`: the infimum over `T > 0` is `0`,
    approached as `T ↓ 0`. -/
theorem min_capacity_cost_isGLB_zero {k : ℝ} (hk : 0 < k) :
    IsGLB ((fun T : ℝ => (0 : ℝ) ^ 2 / (2 * T) + k * T) '' Ioi 0) 0 := by
  constructor
  · rintro _ ⟨T, hT, rfl⟩
    have hT_pos : 0 < T := hT
    positivity
  · intro y hy
    by_contra h
    have hy_pos : 0 < y := lt_of_not_ge h
    have hT_pos : 0 < y / (2 * k) := div_pos hy_pos (by linarith)
    have hmem : (0 : ℝ) ^ 2 / (2 * (y / (2 * k))) + k * (y / (2 * k)) ∈
        (fun T : ℝ => (0 : ℝ) ^ 2 / (2 * T) + k * T) '' Ioi 0 :=
      ⟨y / (2 * k), hT_pos, rfl⟩
    have hle : y ≤ (0 : ℝ) ^ 2 / (2 * (y / (2 * k))) + k * (y / (2 * k)) := hy hmem
    have hk_ne : k ≠ 0 := ne_of_gt hk
    have hval : (0 : ℝ) ^ 2 / (2 * (y / (2 * k))) + k * (y / (2 * k)) = y / 2 := by
      have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
      rw [h0, zero_div, zero_add]
      field_simp [hk_ne]
    linarith

/-! ## 4. Free-entry inequality to zero-net-profit equality (Proposition 3.4) -/

/-- If every active trader `i` satisfies `profit i ≤ bound i ≤ 0` and they do not
    lose together (`0 ≤ ∑ i, profit i`), then every trader earns zero net and
    every free-entry upper bound holds with equality. -/
theorem zero_net_profit_of_free_entry {ι : Type*} [Fintype ι]
    (profit bound : ι → ℝ)
    (h_le : ∀ i, profit i ≤ bound i)
    (h_entry : ∀ i, bound i ≤ 0)
    (h_no_loss : 0 ≤ ∑ i : ι, profit i) :
    (∀ i, profit i = 0) ∧ (∀ i, bound i = 0) := by
  have h_nonpos : ∀ i, profit i ≤ 0 := fun i => (h_le i).trans (h_entry i)
  have h_sum_le : ∑ i : ι, profit i ≤ 0 :=
    Finset.sum_nonpos (fun i _ => h_nonpos i)
  have h_sum_eq : ∑ i : ι, profit i = 0 := le_antisymm h_sum_le h_no_loss
  have hp : ∀ i, profit i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => h_nonpos j)).mp h_sum_eq i (Finset.mem_univ i)
  have hb : ∀ i, bound i = 0 := fun i =>
    le_antisymm (h_entry i) (by linarith [hp i, h_le i])
  exact ⟨hp, hb⟩

/-- Specializing `zero_net_profit_of_free_entry` to active quadratic-cost advance
    contracts: `E[ψ*(e)] ≤ k` becomes `V = 2k` on every active contract. -/
theorem advance_hire_eq_two_k {ι : Type*} [Fintype ι]
    (k : ℝ) (T profit V : ι → ℝ)
    (hT : ∀ i, 0 < T i)
    (h_le : ∀ i, profit i ≤ T i * (V i / 2 - k))
    (h_entry : ∀ i, V i / 2 ≤ k)
    (h_no_loss : 0 ≤ ∑ i : ι, profit i) :
    ∀ i, V i = 2 * k := by
  have hbound : ∀ i, T i * (V i / 2 - k) ≤ 0 := fun i =>
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hT i)) (by linarith [h_entry i])
  have ⟨_, hb⟩ := zero_net_profit_of_free_entry profit (fun i => T i * (V i / 2 - k))
    h_le hbound h_no_loss
  intro i
  have hTi_ne : T i ≠ 0 := ne_of_gt (hT i)
  have hzero : V i / 2 - k = 0 := (mul_eq_zero.mp (hb i)).resolve_left hTi_ne
  linarith

/-- Non-vacuous companion to `advance_hire_eq_two_k`: assuming `Nonempty ι` (at least one
    active advance contract), every active contract satisfies `V i = 2 * k` and there
    exists a concrete contract witnessing `profit i = 0` and `V i = 2 * k`. -/
theorem advance_hire_eq_two_k_nonvacuous {ι : Type*} [Fintype ι] [Nonempty ι]
    (k : ℝ) (T profit V : ι → ℝ)
    (hT : ∀ i, 0 < T i)
    (h_le : ∀ i, profit i ≤ T i * (V i / 2 - k))
    (h_entry : ∀ i, V i / 2 ≤ k)
    (h_no_loss : 0 ≤ ∑ i : ι, profit i) :
    (∀ i, V i = 2 * k) ∧ ∃ i : ι, profit i = 0 ∧ V i = 2 * k := by
  have hbound : ∀ i, T i * (V i / 2 - k) ≤ 0 := fun i =>
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hT i)) (by linarith [h_entry i])
  have ⟨hp, hb⟩ := zero_net_profit_of_free_entry profit (fun i => T i * (V i / 2 - k))
    h_le hbound h_no_loss
  have hV : ∀ i, V i = 2 * k := fun i => by
    have hTi_ne : T i ≠ 0 := ne_of_gt (hT i)
    have hzero : V i / 2 - k = 0 := (mul_eq_zero.mp (hb i)).resolve_left hTi_ne
    linarith
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨hV, i₀, hp i₀, hV i₀⟩

/-- Entry-condition companion (`V₀ > 2k`): if the no-trade variance `V₀` strictly exceeds
    `2k` and an empty contract set would force `V₀ ≤ 2k`, then `ι` is nonempty, every
    active contract achieves `V i = 2k`, and a concrete active contract witnesses zero
    net profit with `V i = 2k`. -/
theorem advance_hire_active_of_entry_condition {ι : Type*} [Fintype ι]
    (k V₀ : ℝ) (T profit V : ι → ℝ)
    (h_V0 : 2 * k < V₀)
    (h_empty_bound : IsEmpty ι → V₀ ≤ 2 * k)
    (hT : ∀ i, 0 < T i)
    (h_le : ∀ i, profit i ≤ T i * (V i / 2 - k))
    (h_entry : ∀ i, V i / 2 ≤ k)
    (h_no_loss : 0 ≤ ∑ i : ι, profit i) :
    Nonempty ι ∧ (∀ i, V i = 2 * k) ∧ ∃ i : ι, profit i = 0 ∧ V i = 2 * k := by
  have hne : Nonempty ι := by
    by_contra h
    have he : IsEmpty ι := not_nonempty_iff.mp h
    linarith [h_empty_bound he]
  have : Nonempty ι := hne
  have hres := advance_hire_eq_two_k_nonvacuous k T profit V hT h_le h_entry h_no_loss
  exact ⟨hne, hres.1, hres.2⟩

/-! ## 5. Uniform band variance and core Result 9 vs. Result 1 comparison -/

/-- The uniform probability density `1 / (2b)` on `[-b, b]` integrates to `1`. -/
theorem uniformBand_density_integral {b : ℝ} (hb : 0 < b) :
    ∫ _z in (-b)..b, (1 / (2 * b)) = 1 := by
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have hb_ne : b ≠ 0 := ne_of_gt hb
  field_simp [hb_ne]
  ring

/-- The variance (second moment) of `Uniform[-b, b]` is `b² / 3`. -/
theorem uniformBand_second_moment {b : ℝ} (hb : 0 < b) :
    (1 / (2 * b)) * ∫ z in (-b)..b, z ^ 2 = b ^ 2 / 3 := by
  rw [integral_pow]
  have hb_ne : b ≠ 0 := ne_of_gt hb
  field_simp [hb_ne]
  ring

/-- Advance-hire mean-square error (Result 1): `V = 2k`. -/
def advanceVar (k : ℝ) : ℝ := 2 * k

/-- Variance of a uniform band on `[-b, b]`. -/
def uniformBandVar (b : ℝ) : ℝ := b ^ 2 / 3

/-- Direct link between `uniformBandVar` and the integral second moment of `Uniform[-b, b]`. -/
theorem uniformBandVar_eq_second_moment {b : ℝ} (hb : 0 < b) :
    uniformBandVar b = (1 / (2 * b)) * ∫ z in (-b)..b, z ^ 2 := by
  unfold uniformBandVar
  exact (uniformBand_second_moment hb).symm

/-- On-demand random-walk mean-square error (Result 9): `Uniform[-√(2k), √(2k)]`. -/
def onDemandRWVar (k : ℝ) : ℝ := uniformBandVar (Real.sqrt (2 * k))

/-- Direct integral expression for `onDemandRWVar k` when `k > 0`. -/
theorem onDemandRWVar_eq_second_moment {k : ℝ} (hk : 0 < k) :
    onDemandRWVar k =
      (1 / (2 * Real.sqrt (2 * k))) *
        ∫ z in (-Real.sqrt (2 * k))..Real.sqrt (2 * k), z ^ 2 := by
  unfold onDemandRWVar
  exact uniformBandVar_eq_second_moment (Real.sqrt_pos.mpr (by linarith))

theorem onDemandRWVar_eq {k : ℝ} (hk : 0 ≤ k) :
    onDemandRWVar k = 2 * k / 3 := by
  unfold onDemandRWVar uniformBandVar
  rw [Real.sq_sqrt (by linarith)]

/-- Proportional charge `κ = √(2k)` yields the same variance `κ² / 3 = 2k / 3`. -/
theorem proportionalCharge_var_eq {k : ℝ} (hk : 0 ≤ k) :
    uniformBandVar (Real.sqrt (2 * k)) = 2 * k / 3 :=
  onDemandRWVar_eq hk

/-- Exact factor-of-3 variance ratio between Result 1 and Result 9 (random walk). -/
theorem advanceVar_div_onDemandRWVar {k : ℝ} (hk : 0 < k) :
    advanceVar k / onDemandRWVar k = 3 := by
  rw [onDemandRWVar_eq (le_of_lt hk)]
  unfold advanceVar
  have hk_ne : k ≠ 0 := ne_of_gt hk
  field_simp [hk_ne]

/-- Strict variance reduction: `2k / 3 < 2k` for all `k > 0`. -/
theorem onDemandRWVar_lt_advanceVar {k : ℝ} (hk : 0 < k) :
    onDemandRWVar k < advanceVar k := by
  rw [onDemandRWVar_eq (le_of_lt hk)]
  unfold advanceVar
  linarith

/-- Exact factor-of-`√3` RMS ratio between advance hire and on-demand random walk. -/
theorem rms_advance_div_onDemandRW {k : ℝ} (hk : 0 < k) :
    Real.sqrt (advanceVar k) / Real.sqrt (onDemandRWVar k) = Real.sqrt 3 := by
  have h_od_pos : 0 < onDemandRWVar k := by
    rw [onDemandRWVar_eq (le_of_lt hk)]
    linarith
  have h_adv_nonneg : 0 ≤ advanceVar k := by
    unfold advanceVar
    linarith
  rw [← Real.sqrt_div h_adv_nonneg (onDemandRWVar k), advanceVar_div_onDemandRWVar hk]

/-- Strict RMS reduction: `√(2k / 3) < √(2k)` for all `k > 0`. -/
theorem rms_onDemandRW_lt_advance {k : ℝ} (hk : 0 < k) :
    Real.sqrt (onDemandRWVar k) < Real.sqrt (advanceVar k) := by
  have h_od_nonneg : 0 ≤ onDemandRWVar k := by
    rw [onDemandRWVar_eq (le_of_lt hk)]
    linarith
  exact Real.sqrt_lt_sqrt h_od_nonneg (onDemandRWVar_lt_advanceVar hk)

/-- Core Result 9 theorem packaging advance hire (`V = 2k`), on-demand ceiling
    (`|e| ≤ √(2k)`), on-demand random-walk variance (`V = 2k / 3`), variance ratio `3`,
    and RMS ratio `√3`. -/
theorem result9_core_comparison {k : ℝ} (hk : 0 < k) :
    advanceVar k = 2 * k ∧
    (∀ e : ℝ, psiStarQuad e ≤ k ↔ |e| ≤ Real.sqrt (2 * k)) ∧
    onDemandRWVar k = 2 * k / 3 ∧
    advanceVar k / onDemandRWVar k = 3 ∧
    Real.sqrt (advanceVar k) / Real.sqrt (onDemandRWVar k) = Real.sqrt 3 := by
  refine ⟨rfl, fun e => psiStarQuad_le_iff_abs_le_sqrt (le_of_lt hk) e,
    onDemandRWVar_eq (le_of_lt hk),
    advanceVar_div_onDemandRWVar hk,
    rms_advance_div_onDemandRW hk⟩

/-! ## 6. Two-level value separation (revealing the true level) -/

/-- If two levels `μ₀ < μ₁` are separated by more than `2 √(2k)`, the ceiling bands
    `[μ₀ - √(2k), μ₀ + √(2k)]` and `[μ₁ - √(2k), μ₁ + √(2k)]` are strictly disjoint. -/
theorem two_level_bands_disjoint {k μ₀ μ₁ : ℝ}
    (hsep : μ₁ - μ₀ > 2 * Real.sqrt (2 * k)) :
    μ₀ + Real.sqrt (2 * k) < μ₁ - Real.sqrt (2 * k) := by
  linarith

/-- Any observed price `p` within `√(2k)` of a true level `μ ∈ {μ₀, μ₁}` uniquely
    identifies which level is true when `μ₁ - μ₀ > 2 √(2k)`. -/
theorem two_level_identifies_value {k μ₀ μ₁ μ μ' p : ℝ}
    (hsep : μ₁ - μ₀ > 2 * Real.sqrt (2 * k))
    (hμ : μ = μ₀ ∨ μ = μ₁) (hμ' : μ' = μ₀ ∨ μ' = μ₁)
    (hp : |μ - p| ≤ Real.sqrt (2 * k))
    (hp' : |μ' - p| ≤ Real.sqrt (2 * k)) :
    μ = μ' := by
  rw [abs_le] at hp hp'
  rcases hμ with rfl | rfl <;> rcases hμ' with rfl | rfl
  · rfl
  · linarith
  · linarith
  · rfl

/-! ## 7. Mixed contracts (Theorem 3.8, `gl:thm:mix`) -/

/-- Equilibrium variance when advance rent `k` and on-demand price `k'` are both offered
    on a random walk: `V = min(2k, 2k'/3)`. -/
def mixedVar (k k' : ℝ) : ℝ := min (2 * k) (2 * k' / 3)

theorem mixedVar_le_advance (k k' : ℝ) : mixedVar k k' ≤ 2 * k :=
  min_le_left _ _

theorem mixedVar_le_onDemand (k k' : ℝ) : mixedVar k k' ≤ 2 * k' / 3 :=
  min_le_right _ _

theorem mixedVar_eq_advance_iff (k k' : ℝ) :
    mixedVar k k' = 2 * k ↔ k ≤ k' / 3 := by
  unfold mixedVar
  rw [min_eq_left_iff]
  constructor <;> intro h <;> linarith

theorem advance_strictly_better_iff (k k' : ℝ) :
    2 * k < 2 * k' / 3 ↔ k < k' / 3 := by
  constructor <;> intro h <;> linarith

theorem onDemand_strictly_better_iff (k k' : ℝ) :
    2 * k' / 3 < 2 * k ↔ k' < 3 * k := by
  constructor <;> intro h <;> linarith

theorem mixedVar_mono {k₁ k₂ k₁' k₂' : ℝ} (hk : k₁ ≤ k₂) (hk' : k₁' ≤ k₂') :
    mixedVar k₁ k₁' ≤ mixedVar k₂ k₂' := by
  unfold mixedVar
  exact min_le_min (by linarith) (by linarith)

/-! ## 8. Gaussian Gibbs equilibrium derivative & volume balance (Thm. 3.6, Cor. 3.7) -/

/-- For quadratic cost, `E[ψ*(e)] = ς / (2T)` under the stationary Gibbs Gaussian `N(0, ς / T)`. -/
def gibbsEPsiStar (varsigma T : ℝ) : ℝ := varsigma / (2 * T)

/-- For quadratic cost, `Var(ψ*(e)) = ς² / (2T²)` under `N(0, ς / T)`. -/
def gibbsVarPsiStar (varsigma T : ℝ) : ℝ := varsigma ^ 2 / (2 * T ^ 2)

/-- Exact Gibbs monotonicity identity: `d/dT E[ψ*(e)] = -Var(ψ*(e)) / ς`. -/
theorem gibbsEPsiStar_hasDerivAt {varsigma T : ℝ} (hvs : varsigma ≠ 0) (hT : T ≠ 0) :
    HasDerivAt (gibbsEPsiStar varsigma) (-gibbsVarPsiStar varsigma T / varsigma) T := by
  have hfun : gibbsEPsiStar varsigma = fun t : ℝ => (varsigma / 2) * t⁻¹ := by
    funext t
    unfold gibbsEPsiStar
    ring
  rw [hfun]
  have hd : HasDerivAt (fun t : ℝ => (varsigma / 2) * t⁻¹) ((varsigma / 2) * -(T ^ 2)⁻¹) T :=
    (hasDerivAt_inv hT).const_mul (varsigma / 2)
  have hval : (varsigma / 2) * -(T ^ 2)⁻¹ = -gibbsVarPsiStar varsigma T / varsigma := by
    unfold gibbsVarPsiStar
    field_simp [hvs, hT]
  rwa [hval] at hd

theorem gibbsEPsiStar_deriv_neg {varsigma T : ℝ} (hvs : 0 < varsigma) (hT : 0 < T) :
    -gibbsVarPsiStar varsigma T / varsigma < 0 := by
  unfold gibbsVarPsiStar
  rw [neg_div]
  have hpos : 0 < varsigma ^ 2 / (2 * T ^ 2) / varsigma := by positivity
  linarith

/-- Unique capacity `T* = ς / (2k)` solves `E[ψ*(e)] = k` and yields variance `V = ς / T* = 2k`. -/
theorem gibbs_unique_capacity {varsigma k : ℝ} (hvs : 0 < varsigma) (hk : 0 < k) :
    let T_star := varsigma / (2 * k)
    gibbsEPsiStar varsigma T_star = k ∧
    varsigma / T_star = 2 * k ∧
    ∀ T : ℝ, 0 < T → gibbsEPsiStar varsigma T = k → T = T_star := by
  intro T_star
  have hvs_ne : varsigma ≠ 0 := ne_of_gt hvs
  have hk_ne : k ≠ 0 := ne_of_gt hk
  refine ⟨?_, ?_, ?_⟩
  · unfold gibbsEPsiStar
    dsimp only [T_star]
    field_simp [hvs_ne, hk_ne]
  · dsimp only [T_star]
    field_simp [hvs_ne, hk_ne]
  · intro T hT heq
    unfold gibbsEPsiStar at heq
    dsimp only [T_star]
    have hT_ne : T ≠ 0 := ne_of_gt hT
    field_simp [hT_ne, hk_ne] at heq ⊢
    linarith

/-- On-demand revenue balance: trading volume `ς / κ` at charge `κ` spends `ς`. -/
theorem onDemand_revenue_balance {kappa varsigma : ℝ} (hκ : 0 < kappa) :
    kappa * (varsigma / kappa) = varsigma := by
  field_simp [ne_of_gt hκ]

/-! ## 9. Concrete nonvacuous witnesses from the worked numerical table (`k = 0.00045`) -/

/-- Worked example capacity cost `k = 0.00045 = 9 / 20000`. -/
def k0 : ℝ := 9 / 20000

lemma k0_pos : 0 < k0 := by
  unfold k0
  norm_num

/-- Exact worked table values at `k = 0.00045`:
    `V_adv = 0.0009`, `√(2k) = 3%`, `V_od_rw = 0.0003`, ratio = `3`. -/
theorem witness_worked_table :
    advanceVar k0 = 9 / 10000 ∧
    Real.sqrt (2 * k0) = 3 / 100 ∧
    onDemandRWVar k0 = 3 / 10000 ∧
    advanceVar k0 / onDemandRWVar k0 = 3 ∧
    onDemandRWVar k0 < advanceVar k0 := by
  have hk : 0 < k0 := k0_pos
  refine ⟨?_, ?_, ?_, advanceVar_div_onDemandRWVar hk, onDemandRWVar_lt_advanceVar hk⟩
  · unfold advanceVar k0; norm_num
  · rw [Real.sqrt_eq_iff_eq_sq (by unfold k0; norm_num) (by norm_num)]
    unfold k0; norm_num
  · rw [onDemandRWVar_eq (le_of_lt hk)]
    unfold k0; norm_num

/-- Displayed rounding check: on-demand random-walk RMS is in `(1.73%, 1.74%)`. -/
theorem witness_rms_onDemand_bounds :
    (173 / 10000 : ℝ) < Real.sqrt (onDemandRWVar k0) ∧
    Real.sqrt (onDemandRWVar k0) < (174 / 10000 : ℝ) := by
  rw [onDemandRWVar_eq (le_of_lt k0_pos)]
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    unfold k0; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    unfold k0; norm_num

/-- Worked mixed-contract cases at `k = 0.00045`:
    `k' = 4k` → advance (`0.0009`), `k' = 3k` → tie (`0.0009`), `k' = 2k` → on-demand (`0.0006`). -/
theorem witness_mixed_contracts :
    mixedVar k0 (4 * k0) = 9 / 10000 ∧
    mixedVar k0 (3 * k0) = 9 / 10000 ∧
    mixedVar k0 (2 * k0) = 3 / 5000 := by
  unfold mixedVar k0
  norm_num

/-- Displayed rounding check: mixed `k' = 2k` RMS is in `(2.44%, 2.45%)`. -/
theorem witness_rms_mixed2k_bounds :
    (244 / 10000 : ℝ) < Real.sqrt (mixedVar k0 (2 * k0)) ∧
    Real.sqrt (mixedVar k0 (2 * k0)) < (245 / 10000 : ℝ) := by
  have hv : mixedVar k0 (2 * k0) = 3 / 5000 := witness_mixed_contracts.2.2
  rw [hv]
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Nonvacuous two-level separation witness: `μ₀ = 0`, `μ₁ = 6.1% > 6%` at `k = 0.00045`. -/
theorem witness_two_level_separation :
    (0 : ℝ) + Real.sqrt (2 * k0) < (61 / 1000 : ℝ) - Real.sqrt (2 * k0) := by
  apply two_level_bands_disjoint
  have hsqrt : Real.sqrt (2 * k0) = 3 / 100 := witness_worked_table.2.1
  rw [hsqrt]
  norm_num

/-- Nonvacuous variational cost limit witness: at `k = 0.00045` and `x = 3%`,
    optimal capacity is `T* = 1` with minimum cost `9 / 10000`. -/
theorem witness_variational_limit :
    IsLeast ((fun T : ℝ => (3 / 100 : ℝ) ^ 2 / (2 * T) + k0 * T) '' Ioi 0) (9 / 10000) := by
  have h := min_capacity_cost_isLeast k0_pos (show (3 / 100 : ℝ) ≠ 0 by norm_num)
  have hsqrt : Real.sqrt (2 * k0) = 3 / 100 := witness_worked_table.2.1
  have hval : (3 / 100 : ℝ) * |(3 / 100 : ℝ)| = 9 / 10000 := by norm_num
  rwa [hsqrt, hval] at h

/-- Nonvacuous witness instantiating `advance_hire_eq_two_k_nonvacuous` at `k = k0`. -/
theorem witness_advance_hire_nonvacuous :
    (∀ i : Fin 1, (fun _ : Fin 1 => 2 * k0) i = 2 * k0) ∧
    ∃ i : Fin 1, (fun _ : Fin 1 => (0 : ℝ)) i = 0 ∧ (fun _ : Fin 1 => 2 * k0) i = 2 * k0 := by
  exact advance_hire_eq_two_k_nonvacuous k0 (fun _ => 1) (fun _ => 0) (fun _ => 2 * k0)
    (fun _ => by norm_num)
    (fun _ => by linarith)
    (fun _ => by linarith)
    (by simp)

/-- Nonvacuous witness instantiating `gibbs_unique_capacity` at `varsigma = 9 / 10000`, `k = k0`. -/
theorem witness_gibbs_unique_capacity :
    gibbsEPsiStar (9 / 10000) 1 = k0 ∧
    (9 / 10000 : ℝ) / 1 = 2 * k0 ∧
    ∀ T : ℝ, 0 < T → gibbsEPsiStar (9 / 10000) T = k0 → T = 1 := by
  have h := gibbs_unique_capacity (show (0 : ℝ) < 9 / 10000 by norm_num) k0_pos
  have hT : (9 / 10000 : ℝ) / (2 * k0) = 1 := by unfold k0; norm_num
  simpa [hT] using h

/-- Nonvacuous witness directly instantiating `result9_core_comparison` at `k = k0`. -/
theorem witness_result9_core_comparison :
    advanceVar k0 = 2 * k0 ∧
    (∀ e : ℝ, psiStarQuad e ≤ k0 ↔ |e| ≤ Real.sqrt (2 * k0)) ∧
    onDemandRWVar k0 = 2 * k0 / 3 ∧
    advanceVar k0 / onDemandRWVar k0 = 3 ∧
    Real.sqrt (advanceVar k0) / Real.sqrt (onDemandRWVar k0) = Real.sqrt 3 :=
  result9_core_comparison k0_pos

end

end Result9

/-! ## Axiom checks for all main theorems (original and upgraded) -/

#print axioms Result9.fenchel_young_quad
#print axioms Result9.fenchel_young_quad_eq_iff
#print axioms Result9.psiStarQuad_isGreatest
#print axioms Result9.psiStarQuad_eq_sSup
#print axioms Result9.scaled_profit_le_quad
#print axioms Result9.scaled_profit_eq_iff_quad
#print axioms Result9.psiStarTruncQuad_isGreatest
#print axioms Result9.psiStarTruncQuad_eq_sSup
#print axioms Result9.psiStarTruncQuad_eq_psiStarQuad_of_abs_le
#print axioms Result9.psiStarTruncQuad_tendsto_psiStarQuad
#print axioms Result9.band_halfwidth_weak_duality
#print axioms Result9.psiStarQuad_le_iff_abs_le_sqrt
#print axioms Result9.band_halfwidth_isGreatest_quad
#print axioms Result9.band_halfwidth_isLeast_quad
#print axioms Result9.min_capacity_cost_isLeast
#print axioms Result9.min_capacity_cost_isGLB_zero
#print axioms Result9.zero_net_profit_of_free_entry
#print axioms Result9.advance_hire_eq_two_k
#print axioms Result9.advance_hire_eq_two_k_nonvacuous
#print axioms Result9.advance_hire_active_of_entry_condition
#print axioms Result9.uniformBand_density_integral
#print axioms Result9.uniformBand_second_moment
#print axioms Result9.uniformBandVar_eq_second_moment
#print axioms Result9.onDemandRWVar_eq_second_moment
#print axioms Result9.advanceVar_div_onDemandRWVar
#print axioms Result9.rms_advance_div_onDemandRW
#print axioms Result9.result9_core_comparison
#print axioms Result9.two_level_bands_disjoint
#print axioms Result9.two_level_identifies_value
#print axioms Result9.mixedVar_eq_advance_iff
#print axioms Result9.gibbsEPsiStar_hasDerivAt
#print axioms Result9.gibbs_unique_capacity
#print axioms Result9.onDemand_revenue_balance
#print axioms Result9.witness_worked_table
#print axioms Result9.witness_rms_onDemand_bounds
#print axioms Result9.witness_mixed_contracts
#print axioms Result9.witness_rms_mixed2k_bounds
#print axioms Result9.witness_two_level_separation
#print axioms Result9.witness_variational_limit
#print axioms Result9.witness_advance_hire_nonvacuous
#print axioms Result9.witness_gibbs_unique_capacity
#print axioms Result9.witness_result9_core_comparison
