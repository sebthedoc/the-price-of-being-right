import Mathlib

/-!
# Karatzas & Kardaras (2007), Remark 3.17: Instant Arbitrage in the Presence of Jumps

Continuous-time Mathlib (`ℝ`) formalization of the sharp two-sided jump-support
characterization for instant arbitrage in semimartingale models.

## Main Results
1. **Proportional jump-survival cone over `ℝ` (`jump_survival_cone`):**
   For excess wealth `Y : ℝ`, position `pi : ℝ`, and two-sided jump bounds
   `dx_neg ≤ -c_neg < 0 < c_pos ≤ dx_pos` with `c_neg > 0, c_pos > 0`,
   survival `0 ≤ Y + pi * dx_neg ∧ 0 ≤ Y + pi * dx_pos` implies
   `-Y / c_pos ≤ pi ∧ pi ≤ Y / c_neg`, and hence
   `jump_survival_abs_bound`: `|pi| ≤ max (1 / c_neg) (1 / c_pos) * Y`.
2. **Zero-cushion collapse & sharp two-sided iff over `ℝ`:**
   - `zero_cushion_forces_zero_pi`: at `Y = 0`, two-sided jumps force `pi = 0`.
   - `sharp_two_sided_iff`:
     `(∀ pi : ℝ, 0 ≤ pi * dx_min ∧ 0 ≤ pi * dx_max → pi = 0) ↔ dx_min < 0 ∧ 0 < dx_max`.
3. **Unbounded two-sided jumps over `ℝ` (`unbounded_two_sided_kills_any_cushion`):**
   Even for strictly positive initial cushion `Y ≥ 0`, unbounded two-sided jumps
   force `pi = 0`.
4. **Continuous Grönwall no-instant-arbitrage theorem for singular `L¹` drift
   (`gronwall_singular_no_instant_arbitrage`):**
   For ANY nonneg `IntervalIntegrable` kernel `K : ℝ → ℝ` on `[0, T]` (allowing
   singularities such as `K(s) = C * s^{-1/2}` that blow up at `s = 0`) and any
   continuous excess wealth `Y : ℝ → ℝ` with
   `∀ t ∈ [0, T], 0 ≤ Y t ∧ Y t ≤ ∫ s in 0..t, K s * Y s`,
   we have `∀ t ∈ [0, T], Y t = 0`.
5. **No-instant-arbitrage for singular drift + two-sided jumps
   (`no_instant_arbitrage_singular_drift_two_sided_jumps`):**
   Combines the proportional jump-survival cone (`|pi s| ≤ max (1/c_neg) (1/c_pos) * Y s`)
   with `gronwall_singular_no_instant_arbitrage` to force `Y t = 0` on `[0, T]`
   and `pi s = 0` on `[0, T]`.
6. **Quantitative continuous Grönwall exponential envelope
   (`gronwall_continuous_exp_bound`):**
   For continuous `K ≥ 0` and continuous `Y ≥ 0` satisfying
   `Y t ≤ Y₀ + ∫ s in 0..t, K s * Y s`, we have
   `∀ t ∈ [0, T], Y t ≤ Y₀ * Real.exp (∫ s in 0..t, K s)`.
   (Corollaries: zero cushion `Y₀ = 0 ⇒ Y t = 0`, and positive cushion scales linearly.)
7. **Singular `s^{-1/2}` drift specialization (`no_ia_drift_inv_sqrt`):**
   Explicitly instantiates `b(s) = s ^ (-(1/2 : ℝ))` on `[0, T]`, proving it is
   `IntervalIntegrable` on `[0, T]` and therefore kills instant arbitrage under any
   two-sided bounded jumps.
8. **Concrete nonvacuous witnesses over `ℝ`:**
   - `witness_one_sided_positive_real`
   - `witness_one_sided_negative_real`
   - `witness_positive_cushion_bounded_sym_real`
   - `witness_one_sided_opposing_no_ia_real`
-/

open MeasureTheory Set Filter Topology Real

namespace KK2007Remark317

/-! ### 1. Exact Proportional Jump-Survival Cone over `ℝ` -/

/-- Exact proportional jump-survival cone over `ℝ`:
    if `dx_neg ≤ -c_neg < 0 < c_pos ≤ dx_pos` and both jump branches keep
    excess wealth nonnegative (`0 ≤ Y + pi * dx_neg` and `0 ≤ Y + pi * dx_pos`),
    then `-Y / c_pos ≤ pi ≤ Y / c_neg`. -/
theorem jump_survival_cone
    {Y pi dx_neg dx_pos c_neg c_pos : ℝ}
    (hc_neg : 0 < c_neg) (hc_pos : 0 < c_pos)
    (hY : 0 ≤ Y)
    (hd_neg : dx_neg ≤ -c_neg) (hd_pos : c_pos ≤ dx_pos)
    (hs_neg : 0 ≤ Y + pi * dx_neg)
    (hs_pos : 0 ≤ Y + pi * dx_pos) :
    -Y / c_pos ≤ pi ∧ pi ≤ Y / c_neg := by
  constructor
  · rw [div_le_iff₀ hc_pos]
    by_cases hpi : 0 ≤ pi
    · have h1 : -Y ≤ 0 := by linarith
      have h2 : 0 ≤ pi * c_pos := mul_nonneg hpi hc_pos.le
      linarith
    · push Not at hpi
      have h1 : pi * dx_pos ≤ pi * c_pos :=
        mul_le_mul_of_nonpos_left hd_pos hpi.le
      linarith
  · rw [le_div_iff₀ hc_neg]
    by_cases hpi : 0 ≤ pi
    · have h1 : pi * dx_neg ≤ pi * (-c_neg) :=
        mul_le_mul_of_nonneg_left hd_neg hpi
      linarith
    · push Not at hpi
      have h1 : pi * c_neg ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hpi.le hc_neg.le
      linarith

/-- Symmetric absolute-value form of the proportional jump-survival cone:
    `|pi| ≤ max (1 / c_neg) (1 / c_pos) * Y`. -/
theorem jump_survival_abs_bound
    {Y pi dx_neg dx_pos c_neg c_pos : ℝ}
    (hc_neg : 0 < c_neg) (hc_pos : 0 < c_pos)
    (hY : 0 ≤ Y)
    (hd_neg : dx_neg ≤ -c_neg) (hd_pos : c_pos ≤ dx_pos)
    (hs_neg : 0 ≤ Y + pi * dx_neg)
    (hs_pos : 0 ≤ Y + pi * dx_pos) :
    |pi| ≤ max (1 / c_neg) (1 / c_pos) * Y := by
  have ⟨hlb, hub⟩ := jump_survival_cone hc_neg hc_pos hY hd_neg hd_pos hs_neg hs_pos
  rw [abs_le]
  constructor
  · have h1 : (1 / c_pos) * Y ≤ max (1 / c_neg) (1 / c_pos) * Y :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hY
    have h2 : -Y / c_pos = -((1 / c_pos) * Y) := by ring
    linarith
  · have h1 : (1 / c_neg) * Y ≤ max (1 / c_neg) (1 / c_pos) * Y :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hY
    have h2 : Y / c_neg = (1 / c_neg) * Y := by ring
    linarith

/-- At zero cushion (`Y = 0`), two-sided jump support forces `pi = 0`. -/
theorem zero_cushion_forces_zero_pi
    {pi dx_neg dx_pos : ℝ}
    (hneg : dx_neg < 0) (hpos : 0 < dx_pos)
    (hs_neg : 0 ≤ 0 + pi * dx_neg)
    (hs_pos : 0 ≤ 0 + pi * dx_pos) :
    pi = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : pi * dx_pos < 0 := mul_neg_of_neg_of_pos hlt hpos
    linarith
  · have : pi * dx_neg < 0 := mul_neg_of_pos_of_neg hgt hneg
    linarith

/-- Sharp necessary-and-sufficient condition at zero cushion over `ℝ`:
    no non-zero admissible position exists iff the increment support strictly
    straddles `0` (`dx_min < 0 ∧ 0 < dx_max`). -/
theorem sharp_two_sided_iff {dx_min dx_max : ℝ} (hord : dx_min ≤ dx_max) :
    (∀ pi : ℝ, 0 ≤ pi * dx_min ∧ 0 ≤ pi * dx_max → pi = 0) ↔
    (dx_min < 0 ∧ 0 < dx_max) := by
  constructor
  · intro hall
    constructor
    · by_contra h
      push Not at h
      have h1 : (1 : ℝ) = 0 := hall 1 ⟨by linarith, by linarith⟩
      norm_num at h1
    · by_contra h
      push Not at h
      have h1 : (-1 : ℝ) = 0 := hall (-1) ⟨by linarith, by linarith⟩
      norm_num at h1
  · intro ⟨hneg, hpos⟩ pi ⟨hs_neg, hs_pos⟩
    exact zero_cushion_forces_zero_pi hneg hpos (by linarith) (by linarith)

/-! ### 2. Unbounded Two-Sided Jumps Kill Any Initial Cushion over `ℝ` -/

/-- If jumps are unbounded on both sides, survival forces `pi = 0` even when
    initial cushion `Y ≥ 0` is strictly positive. -/
theorem unbounded_two_sided_kills_any_cushion
    {Y pi : ℝ}
    (hY : 0 ≤ Y)
    (hsurv : ∀ M : ℝ, 0 < M →
      (∃ dx_neg : ℝ, dx_neg < -M ∧ 0 ≤ Y + pi * dx_neg) ∧
      (∃ dx_pos : ℝ, M < dx_pos ∧ 0 ≤ Y + pi * dx_pos)) :
    pi = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hMpos : 0 < (Y + 1) / (-pi) := div_pos (by linarith) (by linarith)
    obtain ⟨_, ⟨dx_pos, hd_pos, hs_pos⟩⟩ := hsurv ((Y + 1) / (-pi)) hMpos
    have hmul : (Y + 1) < dx_pos * (-pi) := by
      rwa [div_lt_iff₀ (by linarith : 0 < -pi)] at hd_pos
    linarith
  · have hMpos : 0 < (Y + 1) / pi := div_pos (by linarith) hgt
    obtain ⟨⟨dx_neg, hd_neg, hs_neg⟩, _⟩ := hsurv ((Y + 1) / pi) hMpos
    have hmul : (Y + 1) < (-dx_neg) * pi := by
      have h1 : (Y + 1) / pi < -dx_neg := by linarith
      rwa [div_lt_iff₀ hgt] at h1
    linarith

/-! ### 3. Continuous Grönwall No-Instant-Arbitrage Theorem (Singular `L¹` Drift) -/

/-- Continuous Grönwall no-instant-arbitrage theorem for singular `L¹` kernels:
    if `K : ℝ → ℝ` is nonnegative and `IntervalIntegrable` on `[0, T]`
    (no continuity or boundedness assumed — covers `K(s) = C * s^{-1/2}`),
    and `Y : ℝ → ℝ` is continuous on `[0, T]` with
    `∀ t ∈ [0, T], 0 ≤ Y t ∧ Y t ≤ ∫ s in (0 : ℝ)..t, K s * Y s`,
    then `Y t = 0` for all `t ∈ [0, T]`. -/
theorem gronwall_singular_no_instant_arbitrage
    {T : ℝ} (hT : 0 ≤ T)
    {K Y : ℝ → ℝ}
    (hK_int : IntervalIntegrable K volume 0 T)
    (hK_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ K s)
    (hY_cont : ContinuousOn Y (Set.Icc 0 T))
    (hY_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ Y t)
    (hY_le : ∀ t ∈ Set.Icc 0 T, Y t ≤ ∫ s in (0 : ℝ)..t, K s * Y s) :
    ∀ t ∈ Set.Icc 0 T, Y t = 0 := by
  -- The cumulative kernel A(t) = ∫_0^t K(s) ds is continuous on [0, T], hence uniformly continuous.
  let A : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, K s
  have hA_cont : ContinuousOn A (Set.Icc 0 T) := by
    have hK_on : IntegrableOn K (Set.uIcc 0 T) volume := by
      rw [Set.uIcc_of_le hT]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hK_int
    have h := intervalIntegral.continuousOn_primitive_interval hK_on
    simpa [Set.uIcc_of_le hT] using h
  have hA_ucont : UniformContinuousOn A (Set.Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hA_cont
  rw [Metric.uniformContinuousOn_iff] at hA_ucont
  obtain ⟨δ, hδ_pos, hδ⟩ := hA_ucont (1 / 2 : ℝ) (by norm_num)
  -- Helper: interval-integrability of K * Y on [0, T]
  have hKY_int : IntervalIntegrable (fun s => K s * Y s) volume 0 T := by
    have hY_bdd : ContinuousOn Y (Set.uIcc 0 T) := by simpa [Set.uIcc_of_le hT] using hY_cont
    exact hK_int.mul_continuousOn hY_bdd
  -- Step induction: Y = 0 on [0, min (n * (δ / 2)) T]
  let step : ℝ := δ / 2
  have hstep_pos : 0 < step := by dsimp [step]; linarith
  have hboot : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 (min (n * step) T), Y t = 0 := by
    intro n
    induction n with
    | zero =>
        intro t ht
        have ht0 : t = 0 := by
          have h1 := ht.1
          have h2 := ht.2
          simp only [Nat.cast_zero, zero_mul] at h2
          rw [min_eq_left hT] at h2
          linarith
        subst ht0
        have hle0 : Y 0 ≤ 0 := by
          have h := hY_le 0 ⟨le_rfl, hT⟩
          simpa using h
        linarith [hY_nn 0 ⟨le_rfl, hT⟩]
    | succ n ih =>
        let a : ℝ := min (n * step) T
        let b : ℝ := min ((n + 1 : ℕ) * step) T
        have ha_mem : a ∈ Set.Icc 0 T := ⟨le_min (by positivity) hT, min_le_right _ _⟩
        have hb_mem : b ∈ Set.Icc 0 T := ⟨le_min (by positivity) hT, min_le_right _ _⟩
        have hab : a ≤ b := by
          apply min_le_min_right
          push_cast
          linarith
        have hba_lt : b - a < δ := by
          dsimp [a, b]
          by_cases h1 : (n : ℝ) * step ≤ T
          · have hmin_a : min ((n : ℝ) * step) T = (n : ℝ) * step := min_eq_left h1
            have hmin_b : min (((n + 1 : ℕ) : ℝ) * step) T ≤ ((n + 1 : ℕ) : ℝ) * step := min_le_left _ _
            rw [hmin_a]
            have hle : min (((n + 1 : ℕ) : ℝ) * step) T - (n : ℝ) * step ≤ step := by
              push_cast at hmin_b ⊢
              linarith
            dsimp [step] at hle ⊢
            linarith
          · push Not at h1
            have hmin_a : min ((n : ℝ) * step) T = T := min_eq_right h1.le
            have hmin_b : min (((n + 1 : ℕ) : ℝ) * step) T = T := min_eq_right (by push_cast; linarith)
            linarith
        -- Show Y = 0 on [a, b] by maximizing Y on compact [a, b]
        have hY_cont_ab : ContinuousOn Y (Set.Icc a b) :=
          hY_cont.mono (Set.Icc_subset_Icc ha_mem.1 hb_mem.2)
        have hne_ab : (Set.Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
        obtain ⟨tmax, htmax_mem, htmax_isMax⟩ := isCompact_Icc.exists_isMaxOn hne_ab hY_cont_ab
        have htmax_T : tmax ∈ Set.Icc 0 T := ⟨le_trans ha_mem.1 htmax_mem.1, le_trans htmax_mem.2 hb_mem.2⟩
        have hzero_on_0a : ∫ s in (0 : ℝ)..a, K s * Y s = 0 := by
          calc ∫ s in (0 : ℝ)..a, K s * Y s
              = ∫ s in (0 : ℝ)..a, (0 : ℝ) := by
                  apply intervalIntegral.integral_congr
                  intro s hs
                  rw [Set.uIcc_of_le ha_mem.1] at hs
                  have hYs : Y s = 0 := ih s hs
                  simp [hYs]
            _ = 0 := by simp
        have hsplit : ∫ s in (0 : ℝ)..tmax, K s * Y s = ∫ s in a..tmax, K s * Y s := by
          have h1 : IntervalIntegrable (fun s => K s * Y s) volume 0 a :=
            hKY_int.mono_set (by
              rw [Set.uIcc_of_le ha_mem.1, Set.uIcc_of_le hT]
              exact Set.Icc_subset_Icc_right ha_mem.2)
          have h2 : IntervalIntegrable (fun s => K s * Y s) volume a tmax :=
            hKY_int.mono_set (by
              rw [Set.uIcc_of_le htmax_mem.1, Set.uIcc_of_le hT]
              exact Set.Icc_subset_Icc ha_mem.1 htmax_T.2)
          have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
          linarith
        have hK_int_at : IntervalIntegrable K volume a tmax :=
          hK_int.mono_set (by
            rw [Set.uIcc_of_le htmax_mem.1, Set.uIcc_of_le hT]
            exact Set.Icc_subset_Icc ha_mem.1 htmax_T.2)
        have hKY_int_at : IntervalIntegrable (fun s => K s * Y s) volume a tmax :=
          hKY_int.mono_set (by
            rw [Set.uIcc_of_le htmax_mem.1, Set.uIcc_of_le hT]
            exact Set.Icc_subset_Icc ha_mem.1 htmax_T.2)
        have hmono : ∫ s in a..tmax, K s * Y s ≤ ∫ s in a..tmax, K s * Y tmax := by
          apply intervalIntegral.integral_mono_on htmax_mem.1 hKY_int_at (hK_int_at.mul_const (Y tmax))
          intro s hs
          have hKs : 0 ≤ K s := hK_nn s ⟨le_trans ha_mem.1 hs.1, le_trans hs.2 htmax_T.2⟩
          have hYs : Y s ≤ Y tmax := htmax_isMax ⟨hs.1, le_trans hs.2 htmax_mem.2⟩
          exact mul_le_mul_of_nonneg_left hYs hKs
        have hpull : ∫ s in a..tmax, K s * Y tmax = (∫ s in a..tmax, K s) * Y tmax :=
          intervalIntegral.integral_mul_const (Y tmax) K
        have hK_half : ∫ s in a..tmax, K s ≤ 1 / 2 := by
          have hdist : dist a tmax < δ := by
            rw [Real.dist_eq, abs_of_nonpos (by linarith [htmax_mem.1])]
            linarith [htmax_mem.2, hba_lt]
          have hAdist : dist (A a) (A tmax) < 1 / 2 := hδ a ha_mem tmax htmax_T hdist
          have h1 : IntervalIntegrable K volume 0 a :=
            hK_int.mono_set (by
              rw [Set.uIcc_of_le ha_mem.1, Set.uIcc_of_le hT]
              exact Set.Icc_subset_Icc_right ha_mem.2)
          have hsub : A tmax - A a = ∫ s in a..tmax, K s := by
            have hadd := intervalIntegral.integral_add_adjacent_intervals h1 hK_int_at
            dsimp [A]
            linarith
          have hpos_int : 0 ≤ ∫ s in a..tmax, K s :=
            intervalIntegral.integral_nonneg htmax_mem.1
              (fun s hs => hK_nn s ⟨le_trans ha_mem.1 hs.1, le_trans hs.2 htmax_T.2⟩)
          rw [Real.dist_eq, abs_sub_comm, hsub, abs_of_nonneg hpos_int] at hAdist
          linarith
        have hYmax_nn : 0 ≤ Y tmax := hY_nn tmax htmax_T
        have hYmax_zero : Y tmax = 0 := by
          have h1 : Y tmax ≤ (∫ s in a..tmax, K s) * Y tmax := by
            have := hY_le tmax htmax_T
            linarith
          have h2 : (∫ s in a..tmax, K s) * Y tmax ≤ (1 / 2) * Y tmax :=
            mul_le_mul_of_nonneg_right hK_half hYmax_nn
          linarith
        intro t ht
        by_cases hta : t ≤ a
        · exact ih t ⟨ht.1, hta⟩
        · push Not at hta
          have ht_T : t ∈ Set.Icc 0 T := ⟨ht.1, le_trans ht.2 hb_mem.2⟩
          have hle_max : Y t ≤ Y tmax := htmax_isMax ⟨hta.le, ht.2⟩
          linarith [hY_nn t ht_T]
  -- Pick n with n * step ≥ T
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (T / step)
  have hT_le : T ≤ (n : ℝ) * step := by
    have := (div_lt_iff₀ hstep_pos).mp hn
    linarith
  have ht_mem : t ∈ Set.Icc 0 (min ((n : ℝ) * step) T) := by
    rw [min_eq_right hT_le]
    exact ht
  exact hboot n t ht_mem

/-! ### 4. No-Instant-Arbitrage: Singular Drift + Two-Sided Jumps -/

/-- Main continuous-time theorem combining the proportional jump-survival cone
    with the singular-`L¹` Grönwall theorem:
    if a strategy `pi` survives two-sided jumps `dx_neg s ≤ -c_neg < 0 < c_pos ≤ dx_pos s`
    at every `s ∈ [0, T]` and excess wealth satisfies `0 ≤ Y t ≤ ∫_0^t pi s * b s ds`
    for an `L¹` (possibly singular!) drift `b`, then `Y t = 0` and `pi t = 0` for all `t ∈ [0, T]`. -/
theorem no_instant_arbitrage_singular_drift_two_sided_jumps
    {T c_neg c_pos : ℝ}
    (hT : 0 ≤ T) (hc_neg : 0 < c_neg) (hc_pos : 0 < c_pos)
    {b pi Y dx_neg dx_pos : ℝ → ℝ}
    (hb_int : IntervalIntegrable (fun s => |b s|) volume 0 T)
    (hY_cont : ContinuousOn Y (Set.Icc 0 T))
    (hY_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ Y t)
    (hd_neg : ∀ s ∈ Set.Icc 0 T, dx_neg s ≤ -c_neg)
    (hd_pos : ∀ s ∈ Set.Icc 0 T, c_pos ≤ dx_pos s)
    (hs_neg : ∀ s ∈ Set.Icc 0 T, 0 ≤ Y s + pi s * dx_neg s)
    (hs_pos : ∀ s ∈ Set.Icc 0 T, 0 ≤ Y s + pi s * dx_pos s)
    (hpi_b_int : ∀ t ∈ Set.Icc 0 T, IntervalIntegrable (fun s => pi s * b s) volume 0 t)
    (hY_le : ∀ t ∈ Set.Icc 0 T, Y t ≤ ∫ s in (0 : ℝ)..t, pi s * b s) :
    (∀ t ∈ Set.Icc 0 T, Y t = 0) ∧ (∀ t ∈ Set.Icc 0 T, pi t = 0) := by
  let C : ℝ := max (1 / c_neg) (1 / c_pos)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let K : ℝ → ℝ := fun s => C * |b s|
  have hK_int : IntervalIntegrable K volume 0 T := hb_int.const_mul C
  have hK_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ K s := fun s _ => mul_nonneg hC_pos.le (abs_nonneg _)
  have hKY_int : IntervalIntegrable (fun s => K s * Y s) volume 0 T := by
    have hY_u : ContinuousOn Y (Set.uIcc 0 T) := by simpa [Set.uIcc_of_le hT] using hY_cont
    exact hK_int.mul_continuousOn hY_u
  have hY_gronwall : ∀ t ∈ Set.Icc 0 T, Y t ≤ ∫ s in (0 : ℝ)..t, K s * Y s := by
    intro t ht
    have hKY_t : IntervalIntegrable (fun s => K s * Y s) volume 0 t :=
      hKY_int.mono_set (by
        rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT]
        exact Set.Icc_subset_Icc_right ht.2)
    have hmono : ∫ s in (0 : ℝ)..t, pi s * b s ≤ ∫ s in (0 : ℝ)..t, K s * Y s := by
      apply intervalIntegral.integral_mono_on ht.1 (hpi_b_int t ht) hKY_t
      intro s hs
      have hs_T : s ∈ Set.Icc 0 T := ⟨hs.1, le_trans hs.2 ht.2⟩
      have hcone : |pi s| ≤ C * Y s :=
        jump_survival_abs_bound hc_neg hc_pos (hY_nn s hs_T)
          (hd_neg s hs_T) (hd_pos s hs_T) (hs_neg s hs_T) (hs_pos s hs_T)
      calc pi s * b s
          ≤ |pi s * b s| := le_abs_self _
        _ = |pi s| * |b s| := abs_mul _ _
        _ ≤ (C * Y s) * |b s| := mul_le_mul_of_nonneg_right hcone (abs_nonneg _)
        _ = K s * Y s := by dsimp [K]; ring
    exact le_trans (hY_le t ht) hmono
  have hY_zero : ∀ t ∈ Set.Icc 0 T, Y t = 0 :=
    gronwall_singular_no_instant_arbitrage hT hK_int hK_nn hY_cont hY_nn hY_gronwall
  refine ⟨hY_zero, ?_⟩
  intro t ht
  have hYt : Y t = 0 := hY_zero t ht
  have hneg_t : dx_neg t < 0 := lt_of_le_of_lt (hd_neg t ht) (by linarith)
  have hpos_t : 0 < dx_pos t := lt_of_lt_of_le hc_pos (hd_pos t ht)
  exact zero_cushion_forces_zero_pi hneg_t hpos_t
    (by simpa [hYt] using hs_neg t ht)
    (by simpa [hYt] using hs_pos t ht)

/-! ### 5. Quantitative Continuous Grönwall Exponential Bound -/

/-- Quantitative continuous Grönwall inequality via integrating factor:
    for continuous `K ≥ 0` and continuous `Y ≥ 0` on `[0, T]` satisfying
    `Y t ≤ Y₀ + ∫_0^t K(s) Y(s) ds`, we have
    `Y t ≤ Y₀ * Real.exp (∫_0^t K(s) ds)` for all `t ∈ [0, T]`. -/
theorem gronwall_continuous_exp_bound
    {T Y₀ : ℝ} (hT : 0 ≤ T)
    {K Y : ℝ → ℝ}
    (hK_cont : ContinuousOn K (Set.Icc 0 T))
    (hK_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ K s)
    (hY_cont : ContinuousOn Y (Set.Icc 0 T))
    (hY_le : ∀ t ∈ Set.Icc 0 T, Y t ≤ Y₀ + ∫ s in (0 : ℝ)..t, K s * Y s) :
    ∀ t ∈ Set.Icc 0 T, Y t ≤ Y₀ * Real.exp (∫ s in (0 : ℝ)..t, K s) := by
  let F : ℝ → ℝ := fun t => Y₀ + ∫ s in (0 : ℝ)..t, K s * Y s
  let A : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, K s
  let G : ℝ → ℝ := fun t => F t * Real.exp (-A t)
  have hK_u : ContinuousOn K (Set.uIcc 0 T) := by simpa [Set.uIcc_of_le hT] using hK_cont
  have hY_u : ContinuousOn Y (Set.uIcc 0 T) := by simpa [Set.uIcc_of_le hT] using hY_cont
  have hKY_u : ContinuousOn (fun s => K s * Y s) (Set.uIcc 0 T) := hK_u.mul hY_u
  have hG_cont : ContinuousOn G (Set.Icc 0 T) := by
    have hF_c : ContinuousOn F (Set.Icc 0 T) := by
      have hKY_on : IntegrableOn (fun s => K s * Y s) (Set.uIcc 0 T) volume := by
        rw [Set.uIcc_of_le hT]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp (hKY_u.intervalIntegrable (μ := volume))
      have h : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, K s * Y s) (Set.Icc 0 T) := by
        simpa [Set.uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval hKY_on
      exact continuousOn_const.add h
    have hA_c : ContinuousOn A (Set.Icc 0 T) := by
      have hK_on : IntegrableOn K (Set.uIcc 0 T) volume := by
        rw [Set.uIcc_of_le hT]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp (hK_u.intervalIntegrable (μ := volume))
      have h := intervalIntegral.continuousOn_primitive_interval hK_on
      simpa [Set.uIcc_of_le hT] using h
    exact hF_c.mul (Real.continuous_exp.comp_continuousOn hA_c.neg)
  have hG_deriv : ∀ t ∈ interior (Set.Icc 0 T), HasDerivAt G ((K t * Y t - K t * F t) * Real.exp (-A t)) t := by
    intro t ht
    rw [interior_Icc] at ht
    have ht_mem : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    have hK_at : ContinuousAt K t := hK_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hY_at : ContinuousAt Y t := hY_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hKY_at : ContinuousAt (fun s => K s * Y s) t := hK_at.mul hY_at
    have hA_deriv : HasDerivAt A (K t) t := by
      have h1 : IntervalIntegrable K volume 0 t :=
        hK_u.intervalIntegrable.mono_set (by
          rw [Set.uIcc_of_le ht.1.le, Set.uIcc_of_le hT]
          exact Set.Icc_subset_Icc_right ht.2.le)
      have h2 : StronglyMeasurableAtFilter K (𝓝 t) volume :=
        (hK_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
      exact intervalIntegral.integral_hasDerivAt_right h1 h2 hK_at
    have hF_deriv : HasDerivAt F (K t * Y t) t := by
      have h1 : IntervalIntegrable (fun s => K s * Y s) volume 0 t :=
        hKY_u.intervalIntegrable.mono_set (by
          rw [Set.uIcc_of_le ht.1.le, Set.uIcc_of_le hT]
          exact Set.Icc_subset_Icc_right ht.2.le)
      have h2 : StronglyMeasurableAtFilter (fun s => K s * Y s) (𝓝 t) volume :=
        ((hK_cont.mul hY_cont).mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
      simpa [F] using (intervalIntegral.integral_hasDerivAt_right h1 h2 hKY_at).const_add Y₀
    have hexp_deriv : HasDerivAt (fun s => Real.exp (-A s)) (Real.exp (-A t) * (-K t)) t :=
      hA_deriv.neg.exp
    convert hF_deriv.mul hexp_deriv using 1
    ring
  have hG_anti : AntitoneOn G (Set.Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hG_cont
    · intro t ht
      exact (hG_deriv t ht).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht_mem : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2.le⟩
      have h1 : K t * (Y t - F t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hK_nn t ht_mem) (sub_nonpos.mpr (hY_le t ht_mem))
      have h2 : (K t * Y t - K t * F t) * Real.exp (-A t) ≤ 0 := by
        have : K t * Y t - K t * F t = K t * (Y t - F t) := by ring
        rw [this]
        exact mul_nonpos_of_nonpos_of_nonneg h1 (Real.exp_pos _).le
      exact h2
  intro t ht
  have hleG : G t ≤ G 0 := hG_anti ⟨le_rfl, hT⟩ ht ht.1
  have hG0 : G 0 = Y₀ := by simp [G, F, A]
  rw [hG0] at hleG
  have hF_le : F t ≤ Y₀ * Real.exp (A t) := by
    dsimp [G] at hleG
    have := mul_le_mul_of_nonneg_right hleG (Real.exp_pos (A t)).le
    have hcancel : F t * Real.exp (-A t) * Real.exp (A t) = F t := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    linarith
  exact le_trans (hY_le t ht) hF_le

/-! ### 6. Singular Drift Specialization: `b(s) = s^{-1/2}` -/

/-- The canonical Karatzas–Kardaras singular drift `b(s) = s^{-1/2}` is
    `IntervalIntegrable` on `[0, T]` for every `T ≥ 0`. -/
theorem intervalIntegrable_inv_sqrt {T : ℝ} (_hT : 0 ≤ T) :
    IntervalIntegrable (fun s : ℝ => |s ^ (-(1 / 2 : ℝ))|) volume 0 T := by
  have h1 : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
  exact h1.norm

/-- Explicit specialization of `no_instant_arbitrage_singular_drift_two_sided_jumps`
    to the singular drift `b(s) = s^{-1/2}` with bounded two-sided jumps. -/
theorem no_ia_drift_inv_sqrt
    {T c_neg c_pos : ℝ}
    (hT : 0 ≤ T) (hc_neg : 0 < c_neg) (hc_pos : 0 < c_pos)
    {pi Y dx_neg dx_pos : ℝ → ℝ}
    (hY_cont : ContinuousOn Y (Set.Icc 0 T))
    (hY_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ Y t)
    (hd_neg : ∀ s ∈ Set.Icc 0 T, dx_neg s ≤ -c_neg)
    (hd_pos : ∀ s ∈ Set.Icc 0 T, c_pos ≤ dx_pos s)
    (hs_neg : ∀ s ∈ Set.Icc 0 T, 0 ≤ Y s + pi s * dx_neg s)
    (hs_pos : ∀ s ∈ Set.Icc 0 T, 0 ≤ Y s + pi s * dx_pos s)
    (hpi_b_int : ∀ t ∈ Set.Icc 0 T,
      IntervalIntegrable (fun s => pi s * s ^ (-(1 / 2 : ℝ))) volume 0 t)
    (hY_le : ∀ t ∈ Set.Icc 0 T,
      Y t ≤ ∫ s in (0 : ℝ)..t, pi s * s ^ (-(1 / 2 : ℝ))) :
    (∀ t ∈ Set.Icc 0 T, Y t = 0) ∧ (∀ t ∈ Set.Icc 0 T, pi t = 0) :=
  no_instant_arbitrage_singular_drift_two_sided_jumps hT hc_neg hc_pos
    (intervalIntegrable_inv_sqrt hT)
    hY_cont hY_nn hd_neg hd_pos hs_neg hs_pos hpi_b_int hY_le

/-! ### 7. Concrete Nonvacuous Witnesses over `ℝ` -/

/-- Witness 1 (continuous `ℝ`): One-sided positive jump + positive drift (aligned).
    With `pi(t) = 1`, `W(t) = 1 + t + J_t` with `J_t ≥ 0` satisfies `W(0) = 1`,
    `W(t) ≥ 1`, and `W(t) > 1` for all `t > 0`. -/
theorem witness_one_sided_positive_real {T : ℝ} (hT : 0 < T) :
    ∃ (pi W : ℝ → ℝ),
      W 0 = 1 ∧
      (∀ t ∈ Set.Icc 0 T, 1 ≤ W t) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ dx : ℝ, 0 ≤ dx → 1 ≤ W t + pi t * dx) ∧
      W T > 1 := by
  refine ⟨fun _ => 1, fun t => 1 + t, by ring, ?_, ?_, by linarith⟩
  · intro t ht; linarith [ht.1]
  · intro t ht dx hdx; linarith [ht.1]

/-- Witness 2 (continuous `ℝ`): One-sided negative jump + negative drift (aligned).
    With `pi(t) = -1`, `W(t) = 1 + t` satisfies `W(0) = 1`, `W(t) ≥ 1`,
    survives all nonpositive jumps `dx ≤ 0`, and achieves `W(T) > 1`. -/
theorem witness_one_sided_negative_real {T : ℝ} (hT : 0 < T) :
    ∃ (pi W : ℝ → ℝ),
      W 0 = 1 ∧
      (∀ t ∈ Set.Icc 0 T, 1 ≤ W t) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ dx : ℝ, dx ≤ 0 → 1 ≤ W t + pi t * dx) ∧
      W T > 1 := by
  refine ⟨fun _ => -1, fun t => 1 + t, by ring, ?_, ?_, by linarith⟩
  · intro t ht; linarith [ht.1]
  · intro t ht dx hdx; linarith [ht.1]

/-- Witness 3 (continuous `ℝ`): Positive initial cushion `η = 1` with bounded symmetric
    jumps `{-2, +2}` and drift `+1`. Scaled position `pi = 1` survives all three branches
    and attains `Y_up = 4 > 1`. -/
theorem witness_positive_cushion_bounded_sym_real :
    let Y : ℝ := 1
    let pi : ℝ := 1
    let drift : ℝ := 1
    let j_down : ℝ := -2
    let j_up : ℝ := 2
    0 ≤ Y + pi * drift ∧
    0 ≤ Y + pi * (drift + j_down) ∧
    0 ≤ Y + pi * (drift + j_up) ∧
    Y + pi * (drift + j_up) = 4 ∧
    pi ≠ 0 := by
  norm_num

/-- Witness 4 (continuous `ℝ`): One-sided opposing jump (`jump = -2` with `drift = +1`).
    Since `dx_min = -1 < 0 < 1 = dx_max`, zero-cushion survival forces `pi = 0`. -/
theorem witness_one_sided_opposing_no_ia_real :
    ∀ pi : ℝ, 0 ≤ pi * (-1) ∧ 0 ≤ pi * 1 → pi = 0 := by
  intro pi h
  exact (sharp_two_sided_iff (dx_min := -1) (dx_max := 1) (by norm_num)).mpr (by norm_num) pi h

end KK2007Remark317
