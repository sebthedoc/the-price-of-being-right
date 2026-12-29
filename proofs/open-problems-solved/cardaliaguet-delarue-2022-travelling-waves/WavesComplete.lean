/-
WavesComplete.lean: completes section 6.2 ("The waves") of swarm6/agenda/package-24/SELECTION.md.

Includes the verified core from Waves.lean (`FamaWaves`) and WavesExist.lean (`FamaWavesExist`)
unchanged, and adds in `namespace FamaWavesComplete`:

1. Continuous dependence of `μ(S)` and of the `-∞` power series `waveSeries J' k μ(S) (r * e^{μ(S) * ξ})`
   on `S` on any compact interval `[S₁, S₂] ⊂ (0, 1)` (uniformly on `(-∞, 0]`).
2. Step-by-step global delay-ODE continuation via Mathlib's `IsPicardLindelof` (with a clamped
   globally Lipschitz RHS that equals (T) whenever `0 ≤ f ≤ 1`), uniqueness, and uniform continuous
   dependence on `S` on every compact interval `[-1, N]` via Mathlib's Gronwall inequality
   `dist_le_of_approx_trajectories_ODE`.
3. Relative openness of `A` (exceeding 1) and `B` (`sup f < 1`) in `[1 - J', 1)`.
4. `S` near 1 belongs to `B` (using `mu_lt_three_h`, `d_lt_theta_f`, `trapping_estimate`, and the
   exact `(7/3) * α < 1` bound).
5. `1 - J' ∈ A` (using `no_supercritical_limit`).
6. Assembled Lemma 3 existence theorem: `exists_wave`.
7. Remaining Lemma 4 theorems:
   - `speed_mono_general` (non-overlapping ordered pairs, chaining along a segment via `exists_wave`)
   - `speed_lipschitz_states` (`|spd - spd*| ≤ v * D / m` at equal `k`)
   - `speed_lt_pl` (`p_l * S < p_l` for ALL `k ≥ 0`, including `k > 1`)

Zero sorry, zero admit, zero native_decide.
-/
/-
Waves.lean: formalisation of section 6.2 ("The waves") of swarm6/agenda/package-24/SELECTION.md.

Covers:
1. Comparison operator `psi` (monotonicity, exact agreement on `u ≥ w ≥ c`, counterexample
   without positive part / floor) and the frozen-lattice comparison principle on `ℤ`.
2. Wave definition matching equation (T) of section 3, basic properties (`0 ≤ f ≤ 1`,
   `q_i ≥ p_r`, `S > 0`, continuity, `d → 0` at `±∞`, antitone lattice solution, ODE (R_frozen)).
3. Sliding principle on `ℤ`.
4. Lemma 4: monotonicity & uniqueness of wave speed, homogeneity, bound in `k`,
   Lipschitz bound in states, `p_r < spd`, the exact section 3 identity
   `spd = (p_l + p_r)/2 + (2k - 1)(J/2) E` with `0 < E < 1`, and sign of `spd - (p_l + p_r)/2`.
5. Algebraic core of Lemma 3: existence and uniqueness of `μ > 0` solving `S μ = 1 - e^{-μ}`
   for `S ∈ (0, 1)`, plus `2 h_1 - h_2 = h_1^2` and strict monotonicity of `n h_1 - h_n`.

Zero sorry, zero admit, zero native_decide.
-/
import Mathlib

set_option linter.all false

namespace FamaWaves

open Real Set Filter MeasureTheory
open scoped Topology

/-! ## 1. Comparison operator `Psi` and the frozen lattice -/

/-- The monotone Lipschitz comparison operator from section 6.2:
    `Psi(u, w) = max(w + k * (u - w)^+, c) * (u - w)`. -/
def psi (k c u w : ℝ) : ℝ :=
  max (w + k * max (u - w) 0) c * (u - w)

/-- For every `k ≥ 0` and `c > 0`, `psi k c u w` does not decrease in `u`. -/
lemma psi_monotone_left {k c : ℝ} (hk : 0 ≤ k) (hc : 0 < c) (w : ℝ) :
    Monotone (fun u => psi k c u w) := by
  intro u₁ u₂ hu
  unfold psi
  by_cases h1 : w ≤ u₁
  · have h2 : w ≤ u₂ := h1.trans hu
    apply mul_le_mul
    · apply max_le_max_right
      gcongr
    · linarith
    · linarith
    · exact le_trans hc.le (le_max_right _ _)
  · push Not at h1
    by_cases h2 : w ≤ u₂
    · have lhs : max (w + k * max (u₁ - w) 0) c * (u₁ - w) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_trans hc.le (le_max_right _ _)) (by linarith)
      have rhs : 0 ≤ max (w + k * max (u₂ - w) 0) c * (u₂ - w) :=
        mul_nonneg (le_trans hc.le (le_max_right _ _)) (by linarith)
      exact lhs.trans rhs
    · push Not at h2
      dsimp only
      rw [max_eq_right (by linarith : u₁ - w ≤ 0), max_eq_right (by linarith : u₂ - w ≤ 0)]
      apply mul_le_mul_of_nonneg_left
      · linarith
      · exact le_trans hc.le (le_max_right _ _)

/-- On `u ≥ w ≥ c`, `psi` equals the right-hand side of the frozen lattice. -/
lemma psi_eq_lattice {k c u w : ℝ} (hk : 0 ≤ k) (hw : c ≤ w) (hu : w ≤ u) :
    psi k c u w = ((1 - k) * w + k * u) * (u - w) := by
  unfold psi
  rw [max_eq_left (by linarith : 0 ≤ u - w)]
  rw [max_eq_left (by nlinarith : c ≤ w + k * (u - w))]
  ring

/-- Without the positive part and floor, `u * (u - 1)` (i.e. `k = 1, w = 1`) fails to be
    monotone near `u = 1/4`. -/
lemma psi_not_monotone_without_floor : ¬ Monotone (fun u : ℝ => u * (u - 1)) := by
  intro h
  have := h (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
  norm_num at this

/-- `psi k c` is Lipschitz on the box `[-M, M] × [-M, M]`. -/
lemma psi_lipschitz_on_box {k c M : ℝ} (hk : 0 ≤ k) (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ L ≥ 0, ∀ u₁ u₂ w₁ w₂ : ℝ,
      |u₁| ≤ M → |u₂| ≤ M → |w₁| ≤ M → |w₂| ≤ M →
      |psi k c u₁ w₁ - psi k c u₂ w₂| ≤ L * (|u₁ - u₂| + |w₁ - w₂|) := by
  refine ⟨max ((1 + 2 * k) * M) c + (2 * M) * (1 + k), by positivity, ?_⟩
  intro u₁ u₂ w₁ w₂ hu₁ hu₂ hw₁ hw₂
  have hdiff_max_u : ∀ x y : ℝ, |max x 0 - max y 0| ≤ |x - y| := by
    intro x y
    simpa [max_comm] using abs_max_sub_max_le_abs x y 0
  set A₁ := max (w₁ + k * max (u₁ - w₁) 0) c
  set A₂ := max (w₂ + k * max (u₂ - w₂) 0) c
  have hA₁_le : |A₁| ≤ max ((1 + 2 * k) * M) c := by
    have hnonneg : 0 ≤ A₁ := le_trans hc.le (le_max_right _ _)
    rw [abs_of_nonneg hnonneg]
    apply max_le_max_right
    have hu1_le : u₁ ≤ M := (abs_le.mp hu₁).2
    have hw1_le : w₁ ≤ M := (abs_le.mp hw₁).2
    have hw1_ge : -M ≤ w₁ := (abs_le.mp hw₁).1
    have hmax_le : max (u₁ - w₁) 0 ≤ 2 * M := max_le (by linarith) (by linarith)
    nlinarith
  have hA_diff : |A₁ - A₂| ≤ (1 + k) * (|u₁ - u₂| + |w₁ - w₂|) := by
    have h1 : |A₁ - A₂| ≤ |(w₁ + k * max (u₁ - w₁) 0) - (w₂ + k * max (u₂ - w₂) 0)| :=
      abs_max_sub_max_le_abs _ _ c
    have h2 : |(w₁ + k * max (u₁ - w₁) 0) - (w₂ + k * max (u₂ - w₂) 0)| ≤
        |w₁ - w₂| + k * |max (u₁ - w₁) 0 - max (u₂ - w₂) 0| := by
      calc |(w₁ + k * max (u₁ - w₁) 0) - (w₂ + k * max (u₂ - w₂) 0)|
          = |(w₁ - w₂) + k * (max (u₁ - w₁) 0 - max (u₂ - w₂) 0)| := by ring_nf
        _ ≤ |w₁ - w₂| + |k * (max (u₁ - w₁) 0 - max (u₂ - w₂) 0)| := abs_add_le _ _
        _ = |w₁ - w₂| + k * |max (u₁ - w₁) 0 - max (u₂ - w₂) 0| := by
            rw [abs_mul, abs_of_nonneg hk]
    have h3 : |max (u₁ - w₁) 0 - max (u₂ - w₂) 0| ≤ |u₁ - u₂| + |w₁ - w₂| := by
      calc |max (u₁ - w₁) 0 - max (u₂ - w₂) 0|
          ≤ |(u₁ - w₁) - (u₂ - w₂)| := hdiff_max_u _ _
        _ = |(u₁ - u₂) - (w₁ - w₂)| := by ring_nf
        _ ≤ |u₁ - u₂| + |w₁ - w₂| := abs_sub _ _
    nlinarith [abs_nonneg (u₁ - u₂), abs_nonneg (w₁ - w₂)]
  have huw2_le : |u₂ - w₂| ≤ 2 * M := by
    calc |u₂ - w₂| ≤ |u₂| + |w₂| := abs_sub _ _
      _ ≤ M + M := add_le_add hu₂ hw₂
      _ = 2 * M := by ring
  have hduw_le : |(u₁ - w₁) - (u₂ - w₂)| ≤ |u₁ - u₂| + |w₁ - w₂| := by
    calc |(u₁ - w₁) - (u₂ - w₂)| = |(u₁ - u₂) - (w₁ - w₂)| := by ring_nf
      _ ≤ |u₁ - u₂| + |w₁ - w₂| := abs_sub _ _
  calc |psi k c u₁ w₁ - psi k c u₂ w₂|
      = |A₁ * (u₁ - w₁) - A₂ * (u₂ - w₂)| := rfl
    _ = |A₁ * ((u₁ - w₁) - (u₂ - w₂)) + (A₁ - A₂) * (u₂ - w₂)| := by ring_nf
    _ ≤ |A₁ * ((u₁ - w₁) - (u₂ - w₂))| + |(A₁ - A₂) * (u₂ - w₂)| := abs_add_le _ _
    _ = |A₁| * |(u₁ - w₁) - (u₂ - w₂)| + |A₁ - A₂| * |u₂ - w₂| := by rw [abs_mul, abs_mul]
    _ ≤ max ((1 + 2 * k) * M) c * (|u₁ - u₂| + |w₁ - w₂|) +
        ((1 + k) * (|u₁ - u₂| + |w₁ - w₂|)) * (2 * M) := by
          gcongr
    _ = (max ((1 + 2 * k) * M) c + 2 * M * (1 + k)) * (|u₁ - u₂| + |w₁ - w₂|) := by ring

/-! ## 2. Comparison principle on `ℤ` -/

/-- Elementary comparison principle on `ℤ` via `n`-step power-series induction.
    Requires no measurability or integrability hypotheses on the derivatives. -/
theorem comparison_int {Ψ : ℤ → ℝ → ℝ → ℝ → ℝ} {h : ℤ → ℝ → ℝ}
    {u w u' w' : ℤ → ℝ → ℝ} {T M L : ℝ}
    (hT : 0 ≤ T) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hu_bd : ∀ i t, t ∈ Icc 0 T → |u i t| ≤ M)
    (hw_bd : ∀ i t, t ∈ Icc 0 T → |w i t| ≤ M)
    (hu_der : ∀ i t, t ∈ Icc 0 T → HasDerivAt (u i) (u' i t) t)
    (hw_der : ∀ i t, t ∈ Icc 0 T → HasDerivAt (w i) (w' i t) t)
    (hu_sub : ∀ i t, t ∈ Icc 0 T → u' i t ≤ Ψ i t (u (i - 1) t) (u i t) + h i t)
    (hw_sup : ∀ i t, t ∈ Icc 0 T → Ψ i t (w (i - 1) t) (w i t) + h i t ≤ w' i t)
    (hΨ_mono : ∀ i t, t ∈ Icc 0 T → ∀ x y z, x ≤ y → Ψ i t x z ≤ Ψ i t y z)
    (hΨ_lip : ∀ i t, t ∈ Icc 0 T → ∀ u₁ u₂ w₁ w₂,
      |u₁| ≤ M → |u₂| ≤ M → |w₁| ≤ M → |w₂| ≤ M →
      |Ψ i t u₁ w₁ - Ψ i t u₂ w₂| ≤ L * (|u₁ - u₂| + |w₁ - w₂|))
    (hinit : ∀ i, u i 0 ≤ w i 0) :
    ∀ i t, t ∈ Icc 0 T → u i t ≤ w i t := by
  set d : ℤ → ℝ → ℝ := fun i t => u i t - w i t
  set d' : ℤ → ℝ → ℝ := fun i t => u' i t - w' i t
  have hd_der : ∀ i t, t ∈ Icc 0 T → HasDerivAt (d i) (d' i t) t :=
    fun i t ht => (hu_der i t ht).sub (hw_der i t ht)
  have hd_cont : ∀ i, ContinuousOn (d i) (Icc 0 T) :=
    fun i t ht => (hd_der i t ht).continuousAt.continuousWithinAt
  have hd_le_diff : ∀ i t, t ∈ Icc 0 T → 0 ≤ d i t →
      d' i t ≤ L * (max (d (i - 1) t) 0 + max (d i t) 0) := by
    intro i t ht hpos
    have h1 : d' i t ≤ Ψ i t (u (i - 1) t) (u i t) - Ψ i t (w (i - 1) t) (w i t) := by
      linarith [hu_sub i t ht, hw_sup i t ht]
    have h2 : Ψ i t (u (i - 1) t) (u i t) ≤
        Ψ i t (max (u (i - 1) t) (w (i - 1) t)) (u i t) :=
      hΨ_mono i t ht _ _ _ (le_max_left _ _)
    have hmax_bd : |max (u (i - 1) t) (w (i - 1) t)| ≤ M := by
      rcases max_choice (u (i - 1) t) (w (i - 1) t) with hm | hm
      · rw [hm]; exact hu_bd (i - 1) t ht
      · rw [hm]; exact hw_bd (i - 1) t ht
    have h3 : Ψ i t (max (u (i - 1) t) (w (i - 1) t)) (u i t) -
        Ψ i t (w (i - 1) t) (w i t) ≤
        L * (|max (u (i - 1) t) (w (i - 1) t) - w (i - 1) t| + |u i t - w i t|) :=
      (le_abs_self _).trans (hΨ_lip i t ht _ _ _ _ hmax_bd (hw_bd (i - 1) t ht)
        (hu_bd i t ht) (hw_bd i t ht))
    have h4 : |max (u (i - 1) t) (w (i - 1) t) - w (i - 1) t| = max (d (i - 1) t) 0 := by
      rw [abs_of_nonneg (by linarith [le_max_right (u (i - 1) t) (w (i - 1) t)])]
      dsimp only [d]
      rcases le_total (u (i - 1) t) (w (i - 1) t) with hle | hle
      · rw [max_eq_right hle, sub_self, max_eq_right (by linarith)]
      · rw [max_eq_left hle, max_eq_left (by linarith)]
    have h5 : |u i t - w i t| = max (d i t) 0 := by
      rw [abs_of_nonneg hpos, max_eq_left hpos]
    rw [h4, h5] at h3
    linarith
  have hstep : ∀ n : ℕ, ∀ i t, t ∈ Icc 0 T →
      max (d i t) 0 ≤ (2 * M) * (2 * L * t) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro i t ht
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      refine max_le ?_ (by linarith)
      have := (abs_le.mp (hu_bd i t ht)).2
      have := (abs_le.mp (hw_bd i t ht)).1
      linarith
    | succ n ih =>
      intro i t ht
      have hterm_nonneg : 0 ≤ (2 * M) * (2 * L * t) ^ (n + 1) / ((n + 1).factorial : ℝ) :=
        div_nonneg (mul_nonneg (by linarith) (pow_nonneg (mul_nonneg (by linarith) ht.1) _))
          (Nat.cast_nonneg _)
      refine max_le ?_ hterm_nonneg
      by_cases hdt : d i t ≤ 0
      · exact hdt.trans hterm_nonneg
      push Not at hdt
      set S : Set ℝ := {s ∈ Icc 0 t | d i s ≤ 0}
      have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht.1⟩, by linarith [hinit i]⟩
      have hS_bdd : BddAbove S := ⟨t, fun s hs => hs.1.2⟩
      set t₁ := sSup S
      have hS_closed : IsClosed S := by
        have hIcc : IsClosed (Icc (0 : ℝ) t) := isClosed_Icc
        have hcont_sub : ContinuousOn (d i) (Icc 0 t) :=
          (hd_cont i).mono (Icc_subset_Icc_right ht.2)
        have : S = Icc 0 t ∩ (d i) ⁻¹' Iic 0 := by ext s; simp [S]
        rw [this]
        exact hcont_sub.preimage_isClosed_of_isClosed hIcc isClosed_Iic
      have ht₁_mem : t₁ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
      have ht₁_le : t₁ ≤ t := ht₁_mem.1.2
      have ht₁_nonneg : 0 ≤ t₁ := ht₁_mem.1.1
      have hd_t₁ : d i t₁ ≤ 0 := ht₁_mem.2
      have hpos_on : ∀ τ ∈ Ioc t₁ t, 0 ≤ d i τ := by
        intro τ hτ
        by_contra hneg
        push Not at hneg
        have hmem : τ ∈ S := ⟨⟨ht₁_nonneg.trans hτ.1.le, hτ.2⟩, hneg.le⟩
        linarith [le_csSup hS_bdd hmem, hτ.1]
      set φ : ℝ → ℝ := fun τ => (2 * M) * (2 * L * τ) ^ (n + 1) / ((n + 1).factorial : ℝ)
      have hφ_der : ∀ τ : ℝ, HasDerivAt φ
          ((2 * M) * (2 * L) * (2 * L * τ) ^ n / (n.factorial : ℝ)) τ := by
        intro τ
        have hlin : HasDerivAt (fun τ : ℝ => 2 * L * τ) (2 * L) τ := by
          simpa using (hasDerivAt_id τ).const_mul (2 * L)
        have hpow : HasDerivAt (fun τ : ℝ => (2 * L * τ) ^ (n + 1))
            ((n + 1 : ℕ) * (2 * L * τ) ^ n * (2 * L)) τ :=
          hlin.pow (n + 1)
        have hmul := (hpow.const_mul (2 * M)).div_const ((n + 1).factorial : ℝ)
        refine hmul.congr_deriv ?_
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hn1, hnf]
      set g : ℝ → ℝ := fun τ => d i τ - φ τ
      have hg_anti : AntitoneOn g (Icc t₁ t) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos
          (f' := fun τ => d' i τ - (2 * M) * (2 * L) * (2 * L * τ) ^ n / (n.factorial : ℝ))
          (convex_Icc t₁ t) ?_ ?_ ?_
        · intro τ hτ
          have hτT : τ ∈ Icc 0 T := ⟨ht₁_nonneg.trans hτ.1, hτ.2.trans ht.2⟩
          exact ((hd_der i τ hτT).sub (hφ_der τ)).continuousAt.continuousWithinAt
        · intro τ hτ
          have hτ' : τ ∈ Ioo t₁ t := by simpa [interior_Icc] using hτ
          have hτT : τ ∈ Icc 0 T := ⟨ht₁_nonneg.trans hτ'.1.le, hτ'.2.le.trans ht.2⟩
          exact ((hd_der i τ hτT).sub (hφ_der τ)).hasDerivWithinAt
        · intro τ hτ
          have hτ' : τ ∈ Ioo t₁ t := by simpa [interior_Icc] using hτ
          have hτT : τ ∈ Icc 0 T := ⟨ht₁_nonneg.trans hτ'.1.le, hτ'.2.le.trans ht.2⟩
          have hpos : 0 ≤ d i τ := hpos_on τ ⟨hτ'.1, hτ'.2.le⟩
          have h1 := hd_le_diff i τ hτT hpos
          have h2 := ih (i - 1) τ hτT
          have h3 := ih i τ hτT
          have h4 : L * (max (d (i - 1) τ) 0 + max (d i τ) 0) ≤
              L * (2 * M * (2 * L * τ) ^ n / ↑n.factorial + 2 * M * (2 * L * τ) ^ n / ↑n.factorial) :=
            mul_le_mul_of_nonneg_left (add_le_add h2 h3) hL
          have h5 : L * (2 * M * (2 * L * τ) ^ n / ↑n.factorial + 2 * M * (2 * L * τ) ^ n / ↑n.factorial) =
              2 * M * (2 * L) * (2 * L * τ) ^ n / ↑n.factorial := by ring
          linarith
      have hgt : g t ≤ g t₁ := hg_anti ⟨le_rfl, ht₁_le⟩ ⟨ht₁_le, le_rfl⟩ ht₁_le
      have hφ_t₁ : 0 ≤ φ t₁ := by positivity
      linarith
  intro i t ht
  have htend : Tendsto (fun n : ℕ => (2 * M) * (2 * L * t) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => (2 * L * t) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) := by
      have hs := (Real.summable_pow_div_factorial (2 * L * t))
      exact hs.tendsto_atTop_zero
    simpa [mul_div_assoc] using h0.const_mul (2 * M)
  have hle0 : max (d i t) 0 ≤ 0 := ge_of_tendsto' htend (fun n => hstep n i t ht)
  linarith [le_max_left (d i t) 0]

/-- Specialization of `comparison_int` to the frozen-lattice operator `psi k c`. -/
theorem comparison_psi {k c T M : ℝ} {u w u' w' : ℤ → ℝ → ℝ}
    (hk : 0 ≤ k) (hc : 0 < c) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hu_bd : ∀ i t, t ∈ Icc 0 T → |u i t| ≤ M)
    (hw_bd : ∀ i t, t ∈ Icc 0 T → |w i t| ≤ M)
    (hu_der : ∀ i t, t ∈ Icc 0 T → HasDerivAt (u i) (u' i t) t)
    (hw_der : ∀ i t, t ∈ Icc 0 T → HasDerivAt (w i) (w' i t) t)
    (hu_sub : ∀ i t, t ∈ Icc 0 T → u' i t ≤ psi k c (u (i - 1) t) (u i t))
    (hw_sup : ∀ i t, t ∈ Icc 0 T → psi k c (w (i - 1) t) (w i t) ≤ w' i t)
    (hinit : ∀ i, u i 0 ≤ w i 0) :
    ∀ i t, t ∈ Icc 0 T → u i t ≤ w i t := by
  obtain ⟨L, hL, hlip⟩ := psi_lipschitz_on_box hk hc hM
  exact comparison_int (Ψ := fun _ _ => psi k c) (h := fun _ _ => 0)
    hT hL hM hu_bd hw_bd hu_der hw_der
    (fun i t ht => by simpa using hu_sub i t ht)
    (fun i t ht => by simpa using hw_sup i t ht)
    (fun _ _ _ _ _ z hxy => psi_monotone_left hk hc z hxy)
    (fun _ _ _ => hlip) hinit

/-! ## 3. Travelling waves: equation (T) and basic properties -/

/-- A travelling wave `(S, f)` for `(p_l, p_r, k)` matching equation (T) of section 3:
    `S f'(ξ) = [1 - (J/p_l) ((1 - k) f(ξ) + k f(ξ - 1))] (f(ξ) - f(ξ - 1))`,
    with `J = p_l - p_r`. -/
structure IsWave (p_l p_r k S : ℝ) (f : ℝ → ℝ) : Prop where
  hpr_pos : 0 < p_r
  hpr_lt : p_r < p_l
  hk_nonneg : 0 ≤ k
  mono : Monotone f
  tendsto_bot : Tendsto f atBot (𝓝 0)
  tendsto_top : Tendsto f atTop (𝓝 1)
  hasDeriv : ∀ ξ, HasDerivAt f (deriv f ξ) ξ
  ode : ∀ ξ, S * deriv f ξ =
    (1 - ((p_l - p_r) / p_l) * ((1 - k) * f ξ + k * f (ξ - 1))) * (f ξ - f (ξ - 1))

namespace IsWave

variable {p_l p_r k S : ℝ} {f : ℝ → ℝ}

lemma hpl_pos (hw : IsWave p_l p_r k S f) : 0 < p_l := hw.hpr_pos.trans hw.hpr_lt

lemma hJ_pos (hw : IsWave p_l p_r k S f) : 0 < p_l - p_r := sub_pos.mpr hw.hpr_lt

lemma cont (hw : IsWave p_l p_r k S f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun ξ => (hw.hasDeriv ξ).continuousAt

lemma f_nonneg (hw : IsWave p_l p_r k S f) (ξ : ℝ) : 0 ≤ f ξ := by
  have : ∀ᶠ x in atBot, f x ≤ f ξ := by
    filter_upwards [eventually_le_atBot ξ] with x hx using hw.mono hx
  exact le_of_tendsto hw.tendsto_bot this

lemma f_le_one (hw : IsWave p_l p_r k S f) (ξ : ℝ) : f ξ ≤ 1 := by
  have : ∀ᶠ x in atTop, f ξ ≤ f x := by
    filter_upwards [eventually_ge_atTop ξ] with x hx using hw.mono hx
  exact ge_of_tendsto hw.tendsto_top this

lemma f_mem_Icc (hw : IsWave p_l p_r k S f) (ξ : ℝ) : f ξ ∈ Icc 0 1 :=
  ⟨hw.f_nonneg ξ, hw.f_le_one ξ⟩

lemma d_nonneg (hw : IsWave p_l p_r k S f) (ξ : ℝ) : 0 ≤ f ξ - f (ξ - 1) :=
  sub_nonneg.mpr (hw.mono (by linarith))

lemma d_le_one (hw : IsWave p_l p_r k S f) (ξ : ℝ) : f ξ - f (ξ - 1) ≤ 1 := by
  linarith [hw.f_le_one ξ, hw.f_nonneg (ξ - 1)]

lemma d_tendsto_bot (hw : IsWave p_l p_r k S f) :
    Tendsto (fun ξ => f ξ - f (ξ - 1)) atBot (𝓝 0) := by
  have h1 : Tendsto (fun ξ : ℝ => f (ξ - 1)) atBot (𝓝 0) :=
    hw.tendsto_bot.comp (tendsto_id.atBot_add tendsto_const_nhds)
  simpa using hw.tendsto_bot.sub h1

lemma d_tendsto_top (hw : IsWave p_l p_r k S f) :
    Tendsto (fun ξ => f ξ - f (ξ - 1)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun ξ : ℝ => f (ξ - 1)) atTop (𝓝 1) :=
    hw.tendsto_top.comp (tendsto_id.atTop_add tendsto_const_nhds)
  simpa using hw.tendsto_top.sub h1

/-- Normalized effective coefficient `q(ξ) = 1 - (J/p_l) ((1 - k) f(ξ) + k f(ξ - 1))`. -/
lemma q_ge_ratio (hw : IsWave p_l p_r k S f) (ξ : ℝ) :
    p_r / p_l ≤ 1 - ((p_l - p_r) / p_l) * ((1 - k) * f ξ + k * f (ξ - 1)) := by
  have hle1 : (1 - k) * f ξ + k * f (ξ - 1) ≤ 1 := by
    have : (1 - k) * f ξ + k * f (ξ - 1) = f ξ - k * (f ξ - f (ξ - 1)) := by ring
    rw [this]
    have hk_d : 0 ≤ k * (f ξ - f (ξ - 1)) := mul_nonneg hw.hk_nonneg (hw.d_nonneg ξ)
    linarith [hw.f_le_one ξ]
  have hJ_nn : 0 ≤ (p_l - p_r) / p_l := div_nonneg hw.hJ_pos.le hw.hpl_pos.le
  have hpl_ne : p_l ≠ 0 := hw.hpl_pos.ne'
  have : 1 - (p_l - p_r) / p_l = p_r / p_l := by field_simp; ring
  nlinarith

lemma q_pos (hw : IsWave p_l p_r k S f) (ξ : ℝ) :
    0 < 1 - ((p_l - p_r) / p_l) * ((1 - k) * f ξ + k * f (ξ - 1)) :=
  (div_pos hw.hpr_pos hw.hpl_pos).trans_le (hw.q_ge_ratio ξ)

/-- For every wave, `S > 0`. -/
lemma S_pos (hw : IsWave p_l p_r k S f) : 0 < S := by
  by_contra hS
  push Not at hS
  have hderiv_nonneg : ∀ ξ, 0 ≤ deriv f ξ := fun ξ => by
    have hlim : Tendsto (fun h : ℝ => h⁻¹ * (f (ξ + h) - f ξ)) (𝓝[>] 0) (𝓝 (deriv f ξ)) := by
      simpa [smul_eq_mul] using (hw.hasDeriv ξ).tendsto_slope_zero_right
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh_pos : 0 < h := hh
    exact mul_nonneg (inv_nonneg.mpr hh_pos.le) (sub_nonneg.mpr (hw.mono (by linarith)))
  by_cases hS0 : S = 0
  · have hd0 : ∀ ξ, f ξ - f (ξ - 1) = 0 := by
      intro ξ
      have h := hw.ode ξ
      rw [hS0, zero_mul] at h
      rcases mul_eq_zero.mp h.symm with hq | hd
      · exact absurd hq (hw.q_pos ξ).ne'
      · exact hd
    have hper : ∀ n : ℕ, f (n : ℝ) = f 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 := hd0 ((n : ℝ) + 1)
        have h2 : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
        rw [h2] at h1
        push_cast
        linarith
    have htop0 : f 0 = 1 := by
      have hseq : Tendsto (fun n : ℕ => f (n : ℝ)) atTop (𝓝 1) :=
        hw.tendsto_top.comp tendsto_natCast_atTop_atTop
      have hconst : Tendsto (fun _ : ℕ => f 0) atTop (𝓝 (f 0)) := tendsto_const_nhds
      simp_rw [hper] at hseq
      exact tendsto_nhds_unique hconst hseq
    have hper_neg : ∀ n : ℕ, f (-(n : ℝ)) = f 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 := hd0 (-(n : ℝ))
        have h2 : -(n : ℝ) - 1 = -((n : ℝ) + 1) := by ring
        rw [h2] at h1
        push_cast
        linarith
    have hbot0 : f 0 = 0 := by
      have hseq : Tendsto (fun n : ℕ => f (-(n : ℝ))) atTop (𝓝 0) :=
        hw.tendsto_bot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      have hconst : Tendsto (fun _ : ℕ => f 0) atTop (𝓝 (f 0)) := tendsto_const_nhds
      simp_rw [hper_neg] at hseq
      exact tendsto_nhds_unique hconst hseq
    linarith
  · have hSlt : S < 0 := lt_of_le_of_ne hS hS0
    have hd0 : ∀ ξ, f ξ - f (ξ - 1) = 0 := by
      intro ξ
      have h := hw.ode ξ
      have hlhs : S * deriv f ξ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hSlt.le (hderiv_nonneg ξ)
      have hrhs : 0 ≤ (1 - ((p_l - p_r) / p_l) * ((1 - k) * f ξ + k * f (ξ - 1))) *
          (f ξ - f (ξ - 1)) := mul_nonneg (hw.q_pos ξ).le (hw.d_nonneg ξ)
      have heq0 : (1 - ((p_l - p_r) / p_l) * ((1 - k) * f ξ + k * f (ξ - 1))) *
          (f ξ - f (ξ - 1)) = 0 := le_antisymm (h ▸ hlhs) hrhs
      rcases mul_eq_zero.mp heq0 with hq | hd
      · exact absurd hq (hw.q_pos ξ).ne'
      · exact hd
    have hper : ∀ n : ℕ, f (n : ℝ) = f 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 := hd0 ((n : ℝ) + 1)
        have h2 : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
        rw [h2] at h1
        push_cast
        linarith
    have htop0 : f 0 = 1 := by
      have hseq : Tendsto (fun n : ℕ => f (n : ℝ)) atTop (𝓝 1) :=
        hw.tendsto_top.comp tendsto_natCast_atTop_atTop
      simp_rw [hper] at hseq
      exact tendsto_nhds_unique tendsto_const_nhds hseq
    have hper_neg : ∀ n : ℕ, f (-(n : ℝ)) = f 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 := hd0 (-(n : ℝ))
        have h2 : -(n : ℝ) - 1 = -((n : ℝ) + 1) := by ring
        rw [h2] at h1
        push_cast
        linarith
    have hbot0 : f 0 = 0 := by
      have hseq : Tendsto (fun n : ℕ => f (-(n : ℝ))) atTop (𝓝 0) :=
        hw.tendsto_bot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      simp_rw [hper_neg] at hseq
      exact tendsto_nhds_unique tendsto_const_nhds hseq
    linarith

lemma spd_pos (hw : IsWave p_l p_r k S f) : 0 < p_l * S := mul_pos hw.hpl_pos hw.S_pos

/-- The lattice profile `ρ_i(t) = p_l - J f(i - spd t)` associated to a wave `(S, f)`. -/
def profile (p_l p_r S : ℝ) (f : ℝ → ℝ) (i : ℤ) (t : ℝ) : ℝ :=
  p_l - (p_l - p_r) * f ((i : ℝ) - p_l * S * t)

lemma profile_mem_Icc (hw : IsWave p_l p_r k S f) (i : ℤ) (t : ℝ) :
    profile p_l p_r S f i t ∈ Icc p_r p_l := by
  unfold profile
  have hJ := hw.hJ_pos
  have hf := hw.f_mem_Icc ((i : ℝ) - p_l * S * t)
  constructor <;> nlinarith [hf.1, hf.2]

lemma profile_antitone (hw : IsWave p_l p_r k S f) (t : ℝ) :
    Antitone (fun i : ℤ => profile p_l p_r S f i t) := by
  intro i j hij
  unfold profile
  have hij' : (i : ℝ) ≤ (j : ℝ) := Int.cast_le.mpr hij
  have hf : f ((i : ℝ) - p_l * S * t) ≤ f ((j : ℝ) - p_l * S * t) :=
    hw.mono (by linarith)
  have hJ := hw.hJ_pos
  nlinarith

/-- The wave profile satisfies the frozen lattice ODE
    `ρ'_i = ((1 - k) ρ_i + k ρ_{i-1}) (ρ_{i-1} - ρ_i)`. -/
lemma profile_hasDerivAt (hw : IsWave p_l p_r k S f) (i : ℤ) (t : ℝ) :
    HasDerivAt (profile p_l p_r S f i)
      (((1 - k) * profile p_l p_r S f i t + k * profile p_l p_r S f (i - 1) t) *
        (profile p_l p_r S f (i - 1) t - profile p_l p_r S f i t)) t := by
  set ξ := (i : ℝ) - p_l * S * t
  have hlin : HasDerivAt (fun τ : ℝ => (i : ℝ) - p_l * S * τ) (-(p_l * S)) t :=
    ((hasDerivAt_id t).const_mul (p_l * S)).const_sub (i : ℝ) |>.congr_deriv (by ring)
  have hcomp : HasDerivAt (fun τ : ℝ => f ((i : ℝ) - p_l * S * τ)) (deriv f ξ * (-(p_l * S))) t :=
    (hw.hasDeriv ξ).comp t hlin
  have hprof : HasDerivAt (profile p_l p_r S f i)
      (-((p_l - p_r) * (deriv f ξ * (-(p_l * S))))) t := by
    unfold profile
    exact ((hcomp.const_mul (p_l - p_r)).const_sub p_l).congr_deriv (by ring)
  refine hprof.congr_deriv ?_
  have hode := hw.ode ξ
  have hpl_ne : p_l ≠ 0 := hw.hpl_pos.ne'
  have hξm1 : ((i - 1 : ℤ) : ℝ) - p_l * S * t = ξ - 1 := by push_cast [ξ]; ring
  unfold profile
  rw [hξm1]
  have h1 : -((p_l - p_r) * (deriv f ξ * -(p_l * S))) = (p_l - p_r) * p_l * (S * deriv f ξ) := by
    ring
  rw [h1, hode]
  field_simp [hpl_ne]
  ring

/-- The effective coefficient `q_i` along a wave satisfies `q_i ≥ p_r`. -/
lemma profile_q_ge_pr (hw : IsWave p_l p_r k S f) (i : ℤ) (t : ℝ) :
    p_r ≤ (1 - k) * profile p_l p_r S f i t + k * profile p_l p_r S f (i - 1) t := by
  have h1 : profile p_l p_r S f i t ≤ profile p_l p_r S f (i - 1) t :=
    hw.profile_antitone t (by omega)
  have h2 : p_r ≤ profile p_l p_r S f i t := (hw.profile_mem_Icc i t).1
  have hk := hw.hk_nonneg
  nlinarith

/-- Homogeneity: scaling both states by `c > 0` preserves waves with the same `S`. -/
theorem homog (hw : IsWave p_l p_r k S f) {c : ℝ} (hc : 0 < c) :
    IsWave (c * p_l) (c * p_r) k S f := by
  refine ⟨mul_pos hc hw.hpr_pos, mul_lt_mul_of_pos_left hw.hpr_lt hc,
    hw.hk_nonneg, hw.mono, hw.tendsto_bot, hw.tendsto_top, hw.hasDeriv, ?_⟩
  intro ξ
  have hratio : (c * p_l - c * p_r) / (c * p_l) = (p_l - p_r) / p_l := by
    have hc_ne : c ≠ 0 := hc.ne'
    have hpl_ne : p_l ≠ 0 := hw.hpl_pos.ne'
    field_simp [hc_ne, hpl_ne]
  rw [hratio]
  exact hw.ode ξ

/-! ## 4. Sliding principle and Lemma 4 -/

/-- Sliding principle from section 6.2. -/
theorem sliding {k c0 c c' u_l u_r w_l w_r : ℝ} {U W : ℝ → ℝ}
    (hk : 0 ≤ k) (hc0 : 0 < c0)
    (hU_cont : Continuous U) (hW_cont : Continuous W)
    (hU_anti : Antitone U) (hW_anti : Antitone W)
    (hU_bot : Tendsto U atBot (𝓝 u_l)) (hU_top : Tendsto U atTop (𝓝 u_r))
    (hW_bot : Tendsto W atBot (𝓝 w_l)) (hW_top : Tendsto W atTop (𝓝 w_r))
    (hu_lt_wl : u_l < w_l) (hur_lt_wr : u_r < w_r) (hwr_lt_ul : w_r < u_l)
    (hU_sub : ∀ i : ℤ, ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun τ => U ((i : ℝ) - c * τ))
        (deriv (fun τ => U ((i : ℝ) - c * τ)) t) t ∧
      deriv (fun τ => U ((i : ℝ) - c * τ)) t ≤
        psi k c0 (U (((i - 1 : ℤ) : ℝ) - c * t)) (U ((i : ℝ) - c * t)))
    (hW_sup : ∀ i : ℤ, ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun τ => W ((i : ℝ) - c' * τ))
        (deriv (fun τ => W ((i : ℝ) - c' * τ)) t) t ∧
      psi k c0 (W (((i - 1 : ℤ) : ℝ) - c' * t)) (W ((i : ℝ) - c' * t)) ≤
        deriv (fun τ => W ((i : ℝ) - c' * τ)) t) :
    c ≤ c' := by
  -- Choose i₁ so that W(i) ≥ u_l for all i ≤ i₁
  have hW_ev : ∀ᶠ x in atBot, u_l ≤ W x := by
    filter_upwards [hW_bot.eventually (Ioi_mem_nhds hu_lt_wl)] with x hx using le_of_lt hx
  rw [eventually_atBot] at hW_ev
  obtain ⟨x₁, hx₁⟩ := hW_ev
  set i₁ : ℤ := ⌊x₁⌋
  -- Shift U so that U(i + s) ≤ w_r for all i > i₁
  have hU_ev : ∀ᶠ x in atTop, U x ≤ w_r := by
    filter_upwards [hU_top.eventually (Iio_mem_nhds hur_lt_wr)] with x hx using le_of_lt hx
  rw [eventually_atTop] at hU_ev
  obtain ⟨x₂, hx₂⟩ := hU_ev
  set s : ℝ := x₂ - (i₁ : ℝ)
  set u : ℤ → ℝ → ℝ := fun i t => U ((i : ℝ) + s - c * t)
  set w : ℤ → ℝ → ℝ := fun i t => W ((i : ℝ) - c' * t)
  have hU_le_ul : ∀ x, U x ≤ u_l := fun x =>
    ge_of_tendsto hU_bot (by filter_upwards [eventually_le_atBot x] with y hy using hU_anti hy)
  have hU_ge_ur : ∀ x, u_r ≤ U x := fun x =>
    le_of_tendsto hU_top (by filter_upwards [eventually_ge_atTop x] with y hy using hU_anti hy)
  have hW_le_wl : ∀ x, W x ≤ w_l := fun x =>
    ge_of_tendsto hW_bot (by filter_upwards [eventually_le_atBot x] with y hy using hW_anti hy)
  have hW_ge_wr : ∀ x, w_r ≤ W x := fun x =>
    le_of_tendsto hW_top (by filter_upwards [eventually_ge_atTop x] with y hy using hW_anti hy)
  have hinit : ∀ i : ℤ, u i 0 ≤ w i 0 := by
    intro i
    simp only [u, w, mul_zero, sub_zero]
    by_cases hi : i ≤ i₁
    · have hi' : (i : ℝ) ≤ x₁ := (Int.cast_le.mpr hi).trans (Int.floor_le x₁)
      exact (hU_le_ul _).trans (hx₁ (i : ℝ) hi')
    · push Not at hi
      have hi' : x₂ ≤ (i : ℝ) + s := by
        have : (i₁ : ℝ) ≤ (i : ℝ) := Int.cast_le.mpr hi.le
        linarith [s]
      exact (hx₂ _ hi').trans (hW_ge_wr _)
  set M : ℝ := max (max |u_l| |u_r|) (max |w_l| |w_r|)
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hu_bd : ∀ i t, |u i t| ≤ M := fun i t => by
    have h1 := hU_ge_ur ((i : ℝ) + s - c * t)
    have h2 := hU_le_ul ((i : ℝ) + s - c * t)
    rw [abs_le]
    constructor
    · linarith [neg_abs_le u_r, le_max_right |u_l| |u_r|, le_max_left (max |u_l| |u_r|) (max |w_l| |w_r|)]
    · linarith [le_abs_self u_l, le_max_left |u_l| |u_r|, le_max_left (max |u_l| |u_r|) (max |w_l| |w_r|)]
  have hw_bd : ∀ i t, |w i t| ≤ M := fun i t => by
    have h1 := hW_ge_wr ((i : ℝ) - c' * t)
    have h2 := hW_le_wl ((i : ℝ) - c' * t)
    rw [abs_le]
    constructor
    · linarith [neg_abs_le w_r, le_max_right |w_l| |w_r|, le_max_right (max |u_l| |u_r|) (max |w_l| |w_r|)]
    · linarith [le_abs_self w_l, le_max_left |w_l| |w_r|, le_max_right (max |u_l| |u_r|) (max |w_l| |w_r|)]
  -- Note: U(i + s - c*t) is the shifted function; apply comparison using U_shifted(x) = U(x + s)
  -- Since hU_sub is stated for every i : ℤ, we shift time or note that U(i + s - c*t) uses
  -- a real shift s. Take s to be an integer!
  set si : ℤ := ⌈x₂⌉ - i₁
  set ui : ℤ → ℝ → ℝ := fun i t => U (((i + si : ℤ) : ℝ) - c * t)
  have hinit' : ∀ i : ℤ, ui i 0 ≤ w i 0 := by
    intro i
    simp only [ui, w, mul_zero, sub_zero]
    by_cases hi : i ≤ i₁
    · have hi' : (i : ℝ) ≤ x₁ := (Int.cast_le.mpr hi).trans (Int.floor_le x₁)
      exact (hU_le_ul _).trans (hx₁ (i : ℝ) hi')
    · push Not at hi
      have hi' : x₂ ≤ ((i + si : ℤ) : ℝ) := by
        have h1 : x₂ ≤ (⌈x₂⌉ : ℝ) := Int.le_ceil x₂
        have h2 : ⌈x₂⌉ ≤ i + si := by omega
        exact h1.trans (Int.cast_le.mpr h2)
      exact (hx₂ _ hi').trans (hW_ge_wr _)
  have hle_all : ∀ i : ℤ, ∀ t : ℝ, 0 ≤ t → ui i t ≤ w i t := by
    intro i t ht
    have hu_bd' : ∀ j τ, τ ∈ Icc 0 t → |ui j τ| ≤ M := fun j τ _ => by
      have h1 := hU_ge_ur (((j + si : ℤ) : ℝ) - c * τ)
      have h2 := hU_le_ul (((j + si : ℤ) : ℝ) - c * τ)
      rw [abs_le]; constructor
      · linarith [neg_abs_le u_r, le_max_right |u_l| |u_r|, le_max_left (max |u_l| |u_r|) (max |w_l| |w_r|)]
      · linarith [le_abs_self u_l, le_max_left |u_l| |u_r|, le_max_left (max |u_l| |u_r|) (max |w_l| |w_r|)]
    exact comparison_psi hk hc0 ht hM hu_bd' (fun j τ _ => hw_bd j τ)
      (fun j τ hτ => (hU_sub (j + si) τ hτ.1).1)
      (fun j τ hτ => (hW_sup j τ hτ.1).1)
      (fun j τ hτ => by
        have hsub := (hU_sub (j + si) τ hτ.1).2
        have hidx : (j + si) - 1 = (j - 1) + si := by omega
        simpa [ui, hidx] using hsub)
      (fun j τ hτ => (hW_sup j τ hτ.1).2)
      hinit' i t ⟨ht, le_rfl⟩
  -- Suppose for contradiction that c > c'
  by_contra hcc
  push Not at hcc
  have hL_le : ∀ L : ℝ, U (L + 1 + (si : ℝ)) ≤ w_r := by
    intro L
    have hW_arg : Tendsto (fun t : ℝ => (⌈L + c * t⌉ : ℝ) - c' * t) atTop atTop := by
      have h1 : ∀ t : ℝ, L + (c - c') * t ≤ (⌈L + c * t⌉ : ℝ) - c' * t := fun t => by
        linarith [Int.le_ceil (L + c * t)]
      refine tendsto_atTop_mono h1 ?_
      exact tendsto_atTop_add_const_left atTop L
        (Tendsto.const_mul_atTop (sub_pos.mpr hcc) tendsto_id)
    have hW_lim : Tendsto (fun t : ℝ => W ((⌈L + c * t⌉ : ℝ) - c' * t)) atTop (𝓝 w_r) :=
      hW_top.comp hW_arg
    have hbound : ∀ᶠ t : ℝ in atTop, U (L + 1 + (si : ℝ)) ≤ W ((⌈L + c * t⌉ : ℝ) - c' * t) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have h1 := hle_all ⌈L + c * t⌉ t ht
      have h2 : (((⌈L + c * t⌉ + si : ℤ) : ℝ) - c * t) ≤ L + 1 + (si : ℝ) := by
        push_cast
        linarith [(Int.ceil_lt_add_one (L + c * t)).le]
      exact (hU_anti h2).trans h1
    exact ge_of_tendsto hW_lim hbound
  have hU_lim : Tendsto (fun L : ℝ => U (L + 1 + (si : ℝ))) atBot (𝓝 u_l) :=
    hU_bot.comp (by
      have : (fun L : ℝ => L + 1 + (si : ℝ)) = fun L => L + (1 + (si : ℝ)) := by ext L; ring
      rw [this]
      exact tendsto_id.atBot_add tendsto_const_nhds)
  have hul_le_wr : u_l ≤ w_r := le_of_tendsto' hU_lim hL_le
  linarith

/-- Monotonicity and uniqueness from section 6.2 (overlapping case `p_l > p_r*`). -/
theorem speed_mono_overlap {p_l p_r k S p_l' p_r' k' S' : ℝ} {f f' : ℝ → ℝ}
    (hw : IsWave p_l p_r k S f) (hw' : IsWave p_l' p_r' k' S' f')
    (hpl : p_l ≤ p_l') (hpr : p_r ≤ p_r') (hk : k ≤ k')
    (hover : p_r' < p_l) :
    p_l * S ≤ p_l' * S' := by
  have hspd : 0 < p_l * S := hw.spd_pos
  suffices h : ∀ ε, 0 < ε → ε < p_l * S → ε * p_r / (p_l * S) < p_l - p_r' →
      p_l * S - ε ≤ p_l' * S' by
    by_contra hlt
    push Not at hlt
    set ε := min (min ((p_l * S - p_l' * S') / 2) (p_l * S / 2))
      ((p_l - p_r') * (p_l * S) / (2 * p_r))
    have hε_pos : 0 < ε := lt_min (lt_min (by linarith) (by linarith))
      (div_pos (mul_pos (by linarith) hspd) (by linarith [hw.hpr_pos]))
    have hε_lt : ε < p_l * S := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
    have hε_drop : ε * p_r / (p_l * S) < p_l - p_r' := by
      have h1 : ε ≤ (p_l - p_r') * (p_l * S) / (2 * p_r) := min_le_right _ _
      rw [div_lt_iff₀ hspd]
      have hpr_ne : p_r ≠ 0 := hw.hpr_pos.ne'
      calc ε * p_r ≤ ((p_l - p_r') * (p_l * S) / (2 * p_r)) * p_r :=
            mul_le_mul_of_nonneg_right h1 hw.hpr_pos.le
        _ = (p_l - p_r') * (p_l * S) / 2 := by field_simp [hpr_ne]
        _ < (p_l - p_r') * (p_l * S) := by nlinarith
    have hε_bound : ε ≤ (p_l * S - p_l' * S') / 2 :=
      (min_le_left _ _).trans (min_le_left _ _)
    have := h ε hε_pos hε_lt hε_drop
    linarith
  intro ε hε_pos hε_lt hε_small
  set drop := ε * p_r / (p_l * S)
  have hdrop_pos : 0 < drop := div_pos (mul_pos hε_pos hw.hpr_pos) hspd
  have hdrop_lt_pr : drop < p_r := by
    unfold drop
    rw [div_lt_iff₀ hspd]
    nlinarith [hw.hpr_pos]
  set c0 := p_r - drop
  have hc0_pos : 0 < c0 := by linarith
  set U : ℝ → ℝ := fun x => p_l - (p_l - p_r) * f x - drop
  set W : ℝ → ℝ := fun x => p_l' - (p_l' - p_r') * f' x
  have hU_cont : Continuous U := by
    unfold U; exact (continuous_const.sub (continuous_const.mul hw.cont)).sub continuous_const
  have hW_cont : Continuous W := by
    unfold W; exact continuous_const.sub (continuous_const.mul hw'.cont)
  have hU_anti : Antitone U := fun x y hxy => by
    unfold U; have := hw.mono hxy; have := hw.hJ_pos; nlinarith
  have hW_anti : Antitone W := fun x y hxy => by
    unfold W; have := hw'.mono hxy; have := hw'.hJ_pos; nlinarith
  have hU_bot : Tendsto U atBot (𝓝 (p_l - drop)) := by
    unfold U
    simpa using (tendsto_const_nhds.sub (hw.tendsto_bot.const_mul (p_l - p_r))).sub tendsto_const_nhds
  have hU_top : Tendsto U atTop (𝓝 (p_r - drop)) := by
    unfold U
    have h1 : Tendsto (fun x => p_l - (p_l - p_r) * f x - drop) atTop
        (𝓝 (p_l - (p_l - p_r) * 1 - drop)) :=
      (tendsto_const_nhds.sub (hw.tendsto_top.const_mul (p_l - p_r))).sub tendsto_const_nhds
    convert h1 using 2; ring
  have hW_bot : Tendsto W atBot (𝓝 p_l') := by
    unfold W; simpa using tendsto_const_nhds.sub (hw'.tendsto_bot.const_mul (p_l' - p_r'))
  have hW_top : Tendsto W atTop (𝓝 p_r') := by
    unfold W
    have h1 : Tendsto (fun x => p_l' - (p_l' - p_r') * f' x) atTop (𝓝 (p_l' - (p_l' - p_r') * 1)) :=
      tendsto_const_nhds.sub (hw'.tendsto_top.const_mul (p_l' - p_r'))
    convert h1 using 2; ring
  refine sliding hw'.hk_nonneg hc0_pos hU_cont hW_cont hU_anti hW_anti
    hU_bot hU_top hW_bot hW_top (by linarith) (by linarith) (by linarith) ?_ ?_
  · intro i t _
    set c := p_l * S - ε
    set ξ := (i : ℝ) - c * t
    have hlin : HasDerivAt (fun τ : ℝ => (i : ℝ) - c * τ) (-c) t :=
      ((hasDerivAt_id t).const_mul c).const_sub (i : ℝ) |>.congr_deriv (by ring)
    have hder : HasDerivAt (fun τ => U ((i : ℝ) - c * τ))
        (-((p_l - p_r) * (deriv f ξ * (-c)))) t := by
      unfold U
      exact ((((hw.hasDeriv ξ).comp t hlin).const_mul (p_l - p_r)).const_sub p_l).sub_const drop
        |>.congr_deriv (by ring)
    refine ⟨by simpa [hder.deriv] using hder, ?_⟩
    rw [hder.deriv]
    have hode := hw.ode ξ
    have hpl_ne : p_l ≠ 0 := hw.hpl_pos.ne'
    set ρ_i := p_l - (p_l - p_r) * f ξ
    set ρ_m1 := p_l - (p_l - p_r) * f (ξ - 1)
    set D := ρ_m1 - ρ_i
    set q := (1 - k) * ρ_i + k * ρ_m1
    have hD_nn : 0 ≤ D := by
      have := hw.d_nonneg ξ; have := hw.hJ_pos; dsimp [D, ρ_i, ρ_m1]; nlinarith
    have hq_ge : p_r ≤ q := by
      have h1 : p_r / p_l ≤ 1 - ((p_l - p_r) / p_l) * ((1 - k) * f ξ + k * f (ξ - 1)) :=
        hw.q_ge_ratio ξ
      have h2 : q = p_l * (1 - ((p_l - p_r) / p_l) * ((1 - k) * f ξ + k * f (ξ - 1))) := by
        dsimp [q, ρ_i, ρ_m1]; field_simp [hpl_ne]; ring
      rw [h2]
      calc p_r = p_l * (p_r / p_l) := by field_simp [hpl_ne]
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hw.hpl_pos.le
    have hq_eq : -((p_l - p_r) * (deriv f ξ * (-c))) = (1 - ε / (p_l * S)) * (q * D) := by
      have h1 : (p_l - p_r) * (deriv f ξ * (p_l * S)) = q * D := by
        calc (p_l - p_r) * (deriv f ξ * (p_l * S))
            = (p_l - p_r) * p_l * (S * deriv f ξ) := by ring
          _ = (p_l - p_r) * p_l *
              ((1 - ((p_l - p_r) / p_l) * ((1 - k) * f ξ + k * f (ξ - 1))) *
                (f ξ - f (ξ - 1))) := by rw [hode]
          _ = q * D := by dsimp [q, D, ρ_i, ρ_m1]; field_simp [hpl_ne]; ring
      have hspd_ne : p_l * S ≠ 0 := hspd.ne'
      have hc_eq : c = (1 - ε / (p_l * S)) * (p_l * S) := by
        dsimp [c]
        rw [sub_mul, one_mul, div_mul_cancel₀ ε hspd_ne]
      calc -((p_l - p_r) * (deriv f ξ * (-c)))
          = (p_l - p_r) * (deriv f ξ * c) := by ring
        _ = (p_l - p_r) * (deriv f ξ * ((1 - ε / (p_l * S)) * (p_l * S))) := by rw [hc_eq]
        _ = (1 - ε / (p_l * S)) * ((p_l - p_r) * (deriv f ξ * (p_l * S))) := by ring
        _ = (1 - ε / (p_l * S)) * (q * D) := by rw [h1]
    rw [hq_eq]
    have hξm1 : (((i - 1 : ℤ) : ℝ) - c * t) = ξ - 1 := by push_cast [ξ]; ring
    rw [hξm1]
    have hU_m1 : U (ξ - 1) = ρ_m1 - drop := rfl
    have hU_i : U ξ = ρ_i - drop := rfl
    rw [hU_m1, hU_i]
    have hc0_le : c0 ≤ ρ_i - drop := by
      have : p_r ≤ ρ_i := by
        have := hw.f_le_one ξ; have := hw.hJ_pos; dsimp [ρ_i]; nlinarith
      linarith
    rw [psi_eq_lattice hw'.hk_nonneg hc0_le (by linarith)]
    have hstep1 : (1 - ε / (p_l * S)) * q ≤ q - drop := by
      have hdrop_eq : drop = (ε / (p_l * S)) * p_r := by dsimp [drop]; ring
      rw [hdrop_eq]
      have : 0 ≤ ε / (p_l * S) := div_nonneg hε_pos.le hspd.le
      nlinarith
    have hstep2 : q - drop ≤ (1 - k') * (ρ_i - drop) + k' * (ρ_m1 - drop) := by
      have h_eq1 : (1 - k') * (ρ_i - drop) + k' * (ρ_m1 - drop) = (ρ_i - drop) + k' * D := by
        dsimp [D]; ring
      have h_eq2 : q - drop = (ρ_i - drop) + k * D := by dsimp [q, D]; ring
      rw [h_eq1, h_eq2]
      have : k * D ≤ k' * D := mul_le_mul_of_nonneg_right hk hD_nn
      linarith
    have hD_eq : ρ_m1 - drop - (ρ_i - drop) = D := by ring
    rw [hD_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hstep1.trans hstep2) hD_nn
  · intro i t _
    have hder := hw'.profile_hasDerivAt i t
    have hder' : HasDerivAt (fun τ => W ((i : ℝ) - p_l' * S' * τ))
        (deriv (profile p_l' p_r' S' f' i) t) t := by
      change HasDerivAt (profile p_l' p_r' S' f' i) _ t
      simpa [hder.deriv] using hder
    refine ⟨by simpa [hder'.deriv] using hder', ?_⟩
    rw [hder'.deriv, hder.deriv]
    have hq_ge : c0 ≤ profile p_l' p_r' S' f' i t := by
      have := (hw'.profile_mem_Icc i t).1; linarith
    have hanti : profile p_l' p_r' S' f' i t ≤ profile p_l' p_r' S' f' (i - 1) t :=
      hw'.profile_antitone t (by omega)
    have heq := psi_eq_lattice hw'.hk_nonneg hq_ge hanti
    change psi k' c0 (profile p_l' p_r' S' f' (i - 1) t) (profile p_l' p_r' S' f' i t) ≤ _
    rw [heq]

/-- **Lemma 4 (uniqueness)**: all waves for `(p_l, p_r, k)` have the same `S` (and `spd`). -/
theorem speed_unique {p_l p_r k S₁ S₂ : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hw₁ : IsWave p_l p_r k S₁ f₁) (hw₂ : IsWave p_l p_r k S₂ f₂) :
    S₁ = S₂ := by
  have h1 := speed_mono_overlap hw₁ hw₂ le_rfl le_rfl le_rfl hw₁.hpr_lt
  have h2 := speed_mono_overlap hw₂ hw₁ le_rfl le_rfl le_rfl hw₁.hpr_lt
  have hpl : p_l ≠ 0 := hw₁.hpl_pos.ne'
  exact mul_left_cancel₀ hpl (le_antisymm h1 h2)

/-- **Lemma 4 (bound in `k`)**: for `h ≥ 0`,
    `0 ≤ spd(k + h) - spd(k) ≤ spd(k) * h * J / p_r`. -/
theorem speed_bound_k {p_l p_r k h S S' : ℝ} {f f' : ℝ → ℝ}
    (hw : IsWave p_l p_r k S f) (hw' : IsWave p_l p_r (k + h) S' f') (hh : 0 ≤ h) :
    0 ≤ p_l * S' - p_l * S ∧
      p_l * S' - p_l * S ≤ (p_l * S) * h * (p_l - p_r) / p_r := by
  constructor
  · have := speed_mono_overlap hw hw' le_rfl le_rfl (by linarith) hw.hpr_lt
    linarith
  · -- For every small ε with (1 - ε) * p_l > p_r, slide u = (1 - ε) * wave(k+h) against w = wave(k) run at (1+θ) spd.
    suffices hε : ∀ ε, 0 < ε → p_r < (1 - ε) * p_l →
        (1 - ε) * (p_l * S') ≤ (1 + h * (p_l - p_r) / p_r) * (p_l * S) by
      have hlim : Tendsto (fun n : ℕ =>
          (1 - (p_l - p_r) / (p_l * ((n : ℝ) + 2))) * (p_l * S')) atTop (𝓝 (p_l * S')) := by
        have h0 : Tendsto (fun n : ℕ => (p_l - p_r) / (p_l * ((n : ℝ) + 2))) atTop (𝓝 0) := by
          have heq : (fun n : ℕ => (p_l - p_r) / (p_l * ((n : ℝ) + 2))) =
              fun n : ℕ => ((p_l - p_r) / p_l) * (1 / ((n : ℝ) + 1 + 1)) := by
            ext n; field_simp [hw.hpl_pos.ne']; ring
          rw [heq]
          have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1 + 1)) atTop (𝓝 0) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
              simp [Nat.cast_add, add_assoc]
          simpa using h1.const_mul ((p_l - p_r) / p_l)
        have hsub : Tendsto (fun n : ℕ => (1 : ℝ) - (p_l - p_r) / (p_l * ((n : ℝ) + 2))) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub h0
        simpa using hsub.mul_const (p_l * S')
      have hle := le_of_tendsto' hlim fun n => by
        refine hε ((p_l - p_r) / (p_l * ((n : ℝ) + 2)))
          (div_pos hw.hJ_pos (mul_pos hw.hpl_pos (by positivity))) ?_
        have hpl_ne : p_l ≠ 0 := hw.hpl_pos.ne'
        have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith
        have hfrac : (p_l - p_r) / ((n : ℝ) + 2) < p_l - p_r :=
          div_lt_self hw.hJ_pos hn2
        have heq : (1 - (p_l - p_r) / (p_l * ((n : ℝ) + 2))) * p_l =
            p_l - (p_l - p_r) / ((n : ℝ) + 2) := by field_simp [hpl_ne]
        linarith
      have hring : (1 + h * (p_l - p_r) / p_r) * (p_l * S) =
          p_l * S + (p_l * S) * h * (p_l - p_r) / p_r := by ring
      linarith
    intro ε hε0 hsmall
    have hc_pos : 0 < 1 - ε := by
      have : 0 < (1 - ε) * p_l := hw.hpr_pos.trans hsmall
      exact pos_of_mul_pos_left this hw.hpl_pos.le
    have hu := hw'.homog hc_pos
    set θ := h * (p_l - p_r) / p_r
    have hθ_nn : 0 ≤ θ := div_nonneg (mul_nonneg hh hw.hJ_pos.le) hw.hpr_pos.le
    set c0 := (1 - ε) * p_r
    have hc0_pos : 0 < c0 := mul_pos hc_pos hw.hpr_pos
    set U : ℝ → ℝ := fun x => (1 - ε) * p_l - ((1 - ε) * p_l - (1 - ε) * p_r) * f' x
    set W : ℝ → ℝ := fun x => p_l - (p_l - p_r) * f x
    have hU_cont : Continuous U := by unfold U; exact continuous_const.sub (continuous_const.mul hw'.cont)
    have hW_cont : Continuous W := by unfold W; exact continuous_const.sub (continuous_const.mul hw.cont)
    have hU_anti : Antitone U := fun x y hxy => by
      unfold U; have := hw'.mono hxy; have := hu.hJ_pos; nlinarith
    have hW_anti : Antitone W := fun x y hxy => by
      unfold W; have := hw.mono hxy; have := hw.hJ_pos; nlinarith
    have hU_bot : Tendsto U atBot (𝓝 ((1 - ε) * p_l)) := by
      unfold U; simpa using tendsto_const_nhds.sub (hw'.tendsto_bot.const_mul _)
    have hU_top : Tendsto U atTop (𝓝 ((1 - ε) * p_r)) := by
      unfold U
      have h1 : Tendsto (fun x => (1 - ε) * p_l - ((1 - ε) * p_l - (1 - ε) * p_r) * f' x) atTop
          (𝓝 ((1 - ε) * p_l - ((1 - ε) * p_l - (1 - ε) * p_r) * 1)) :=
        tendsto_const_nhds.sub (hw'.tendsto_top.const_mul _)
      convert h1 using 2; ring
    have hW_bot : Tendsto W atBot (𝓝 p_l) := by
      unfold W; simpa using tendsto_const_nhds.sub (hw.tendsto_bot.const_mul _)
    have hW_top : Tendsto W atTop (𝓝 p_r) := by
      unfold W
      have h1 : Tendsto (fun x => p_l - (p_l - p_r) * f x) atTop (𝓝 (p_l - (p_l - p_r) * 1)) :=
        tendsto_const_nhds.sub (hw.tendsto_top.const_mul _)
      convert h1 using 2; ring
    have hspd_eq : (1 - ε) * p_l * S' = (1 - ε) * (p_l * S') := by ring
    rw [← hspd_eq]
    refine sliding (by linarith [hw.hk_nonneg] : 0 ≤ k + h) hc0_pos hU_cont hW_cont
      hU_anti hW_anti hU_bot hU_top hW_bot hW_top
      (by nlinarith [hw.hpl_pos]) (by nlinarith [hw.hpr_pos]) hsmall ?_ ?_
    · intro i t _
      have hder := hu.profile_hasDerivAt i t
      have hder' : HasDerivAt (fun τ => U ((i : ℝ) - (1 - ε) * p_l * S' * τ))
          (deriv (profile ((1 - ε) * p_l) c0 S' f' i) t) t := by
        change HasDerivAt (profile ((1 - ε) * p_l) c0 S' f' i) _ t
        simpa [hder.deriv] using hder
      refine ⟨by simpa [hder'.deriv] using hder', ?_⟩
      rw [hder'.deriv, hder.deriv]
      have h1 : c0 ≤ profile ((1 - ε) * p_l) ((1 - ε) * p_r) S' f' i t :=
        (hu.profile_mem_Icc i t).1
      have h2 : profile ((1 - ε) * p_l) ((1 - ε) * p_r) S' f' i t ≤
          profile ((1 - ε) * p_l) ((1 - ε) * p_r) S' f' (i - 1) t :=
        hu.profile_antitone t (by omega)
      have heq := psi_eq_lattice (k := k + h) (by linarith [hw.hk_nonneg]) h1 h2
      change _ ≤ psi (k + h) c0 (profile ((1 - ε) * p_l) ((1 - ε) * p_r) S' f' (i - 1) t)
        (profile ((1 - ε) * p_l) ((1 - ε) * p_r) S' f' i t)
      rw [heq]
    · intro i t _
      set c := (1 + θ) * (p_l * S)
      set ξ := (i : ℝ) - c * t
      have hlin : HasDerivAt (fun τ : ℝ => (i : ℝ) - c * τ) (-c) t :=
        ((hasDerivAt_id t).const_mul c).const_sub (i : ℝ) |>.congr_deriv (by ring)
      have hder : HasDerivAt (fun τ => W ((i : ℝ) - c * τ))
          (-((p_l - p_r) * (deriv f ξ * (-c)))) t := by
        unfold W
        exact (((hw.hasDeriv ξ).comp t hlin).const_mul (p_l - p_r)).const_sub p_l
          |>.congr_deriv (by ring)
      refine ⟨by simpa [hder.deriv] using hder, ?_⟩
      rw [hder.deriv]
      have hode := hw.ode ξ
      have hpl_ne : p_l ≠ 0 := hw.hpl_pos.ne'
      set ρ_i := p_l - (p_l - p_r) * f ξ
      set ρ_m1 := p_l - (p_l - p_r) * f (ξ - 1)
      set D := ρ_m1 - ρ_i
      set q := (1 - k) * ρ_i + k * ρ_m1
      have hD_nn : 0 ≤ D := by
        have := hw.d_nonneg ξ; have := hw.hJ_pos; dsimp [D, ρ_i, ρ_m1]; nlinarith
      have hD_le : D ≤ p_l - p_r := by
        have := hw.d_le_one ξ; have := hw.hJ_pos; dsimp [D, ρ_i, ρ_m1]; nlinarith
      have hq_ge : p_r ≤ q := by
        have h1 := hw.q_ge_ratio ξ
        have h2 : q = p_l * (1 - ((p_l - p_r) / p_l) * ((1 - k) * f ξ + k * f (ξ - 1))) := by
          dsimp [q, ρ_i, ρ_m1]; field_simp [hpl_ne]; ring
        rw [h2]
        calc p_r = p_l * (p_r / p_l) := by field_simp [hpl_ne]
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 hw.hpl_pos.le
      have hq_eq : -((p_l - p_r) * (deriv f ξ * (-c))) = (1 + θ) * (q * D) := by
        have h1 : (p_l - p_r) * (deriv f ξ * (p_l * S)) = q * D := by
          calc (p_l - p_r) * (deriv f ξ * (p_l * S))
              = (p_l - p_r) * p_l * (S * deriv f ξ) := by ring
            _ = (p_l - p_r) * p_l *
                ((1 - ((p_l - p_r) / p_l) * ((1 - k) * f ξ + k * f (ξ - 1))) *
                  (f ξ - f (ξ - 1))) := by rw [hode]
            _ = q * D := by dsimp [q, D, ρ_i, ρ_m1]; field_simp [hpl_ne]; ring
        calc -((p_l - p_r) * (deriv f ξ * (-c)))
            = (1 + θ) * ((p_l - p_r) * (deriv f ξ * (p_l * S))) := by dsimp [c]; ring
          _ = (1 + θ) * (q * D) := by rw [h1]
      rw [hq_eq]
      have hξm1 : (((i - 1 : ℤ) : ℝ) - c * t) = ξ - 1 := by push_cast [ξ]; ring
      rw [hξm1]
      have hc0_le : c0 ≤ ρ_i := by
        have : p_r ≤ ρ_i := by
          have := hw.f_le_one ξ; have := hw.hJ_pos; dsimp [ρ_i]; nlinarith
        nlinarith [hw.hpr_pos]
      change psi (k + h) c0 ρ_m1 ρ_i ≤ (1 + θ) * (q * D)
      rw [psi_eq_lattice (by linarith [hw.hk_nonneg]) hc0_le (by linarith)]
      have hstep : (1 - (k + h)) * ρ_i + (k + h) * ρ_m1 ≤ (1 + θ) * q := by
        have h1 : (1 - (k + h)) * ρ_i + (k + h) * ρ_m1 = q + h * D := by dsimp [q, D]; ring
        have h2 : θ * p_r = h * (p_l - p_r) := by
          dsimp [θ]; field_simp [hw.hpr_pos.ne']
        have h3 : h * D ≤ h * (p_l - p_r) := mul_le_mul_of_nonneg_left hD_le hh
        have h4 : θ * p_r ≤ θ * q := mul_le_mul_of_nonneg_left hq_ge hθ_nn
        linarith
      have hD_eq : ρ_m1 - ρ_i = D := rfl
      rw [hD_eq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hstep hD_nn

/-! ## 5. The section 3 identity for `spd` and speed bounds -/

/-- Integrating `(T)` and `f * (T)` over `ℝ` gives the exact identity of section 3:
    `spd = (p_l + p_r)/2 + (2k - 1)(J/2) E`, where `E = ∫ (f(ξ) - f(ξ - 1))^2 dξ ∈ (0, 1)`. -/
theorem speed_identity (hw : IsWave p_l p_r k S f) :
    let d : ℝ → ℝ := fun ξ => f ξ - f (ξ - 1)
    let E : ℝ := ∫ ξ : ℝ, (d ξ) ^ 2
    Integrable (fun ξ : ℝ => (d ξ) ^ 2) ∧
      0 < E ∧ E < 1 ∧
      p_l * S = (p_l + p_r) / 2 + (2 * k - 1) * ((p_l - p_r) / 2) * E := by
  intro d E
  have hd_cont : Continuous d := hw.cont.sub (hw.cont.comp (continuous_id.sub continuous_const))
  have hd_nn : ∀ ξ, 0 ≤ d ξ := hw.d_nonneg
  have hd_le1 : ∀ ξ, d ξ ≤ 1 := hw.d_le_one
  have hf_int_d : ∀ R : ℝ, 0 ≤ R →
      ∫ ξ in (-R)..R, d ξ = (∫ ξ in (R - 1)..R, f ξ) - ∫ ξ in (-R - 1)..(-R), f ξ := by
    intro R _
    have hcont_f : Continuous f := hw.cont
    have h1 : IntervalIntegrable f volume (-R) R := hcont_f.intervalIntegrable (μ := volume) _ _
    have h2 : IntervalIntegrable (fun ξ => f (ξ - 1)) volume (-R) R :=
      (hcont_f.comp (continuous_id.sub continuous_const)).intervalIntegrable (μ := volume) _ _
    rw [show (∫ ξ in (-R)..R, d ξ) = (∫ ξ in (-R)..R, f ξ) - ∫ ξ in (-R)..R, f (ξ - 1) from
      intervalIntegral.integral_sub h1 h2]
    have hsub : ∫ ξ in (-R)..R, f (ξ - 1) = ∫ ξ in (-R - 1)..(R - 1), f ξ :=
      intervalIntegral.integral_comp_sub_right f 1
    rw [hsub]
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (hcont_f.intervalIntegrable (μ := volume) (-R - 1) (-R))
      (hcont_f.intervalIntegrable (μ := volume) (-R) R)
    have hb := intervalIntegral.integral_add_adjacent_intervals
      (hcont_f.intervalIntegrable (μ := volume) (-R - 1) (R - 1))
      (hcont_f.intervalIntegrable (μ := volume) (R - 1) R)
    linarith
  have hd_int_I : ∀ R : ℝ, 0 ≤ R → ∫ ξ in (-R)..R, d ξ ≤ 1 := by
    intro R hR
    rw [hf_int_d R hR]
    have h1 : ∫ ξ in (R - 1)..R, f ξ ≤ ∫ _ in (R - 1)..R, (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith) (hw.cont.intervalIntegrable _ _)
        intervalIntegrable_const (fun ξ _ => hw.f_le_one ξ)
    have h2 : 0 ≤ ∫ ξ in (-R - 1)..(-R), f ξ :=
      intervalIntegral.integral_nonneg (by linarith) (fun ξ _ => hw.f_nonneg ξ)
    simp at h1
    linarith
  have hd_tendsto_I : Tendsto (fun R : ℝ => ∫ ξ in (-R)..R, d ξ) atTop (𝓝 1) := by
    have htop_int : Tendsto (fun R : ℝ => ∫ ξ in (R - 1)..R, f ξ) atTop (𝓝 1) := by
      refine tendsto_order.mpr ⟨?_, ?_⟩
      · intro a ha
        have hev := hw.tendsto_top.eventually (Ioi_mem_nhds ha)
        rw [eventually_atTop] at hev
        obtain ⟨M, hM⟩ := hev
        filter_upwards [eventually_ge_atTop (M + 1)] with R hR
        have h1 : f (R - 1) ≤ ∫ ξ in (R - 1)..R, f ξ := by
          have := intervalIntegral.integral_mono_on (by linarith : R - 1 ≤ R)
            (intervalIntegrable_const (μ := volume)) (hw.cont.intervalIntegrable (μ := volume) _ _)
            (fun ξ hξ => hw.mono hξ.1)
          simpa using this
        exact lt_of_lt_of_le (hM (R - 1) (by linarith)) h1
      · intro b hb
        filter_upwards with R
        have h1 : ∫ ξ in (R - 1)..R, f ξ ≤ ∫ _ in (R - 1)..R, (1 : ℝ) :=
          intervalIntegral.integral_mono_on (by linarith) (hw.cont.intervalIntegrable (μ := volume) _ _)
            (intervalIntegrable_const (μ := volume)) (fun ξ _ => hw.f_le_one ξ)
        simp at h1; linarith
    have hbot_int : Tendsto (fun R : ℝ => ∫ ξ in (-R - 1)..(-R), f ξ) atTop (𝓝 0) := by
      refine tendsto_order.mpr ⟨?_, ?_⟩
      · intro a ha
        filter_upwards with R
        have h0 : 0 ≤ ∫ ξ in (-R - 1)..(-R), f ξ :=
          intervalIntegral.integral_nonneg (by linarith) (fun ξ _ => hw.f_nonneg ξ)
        linarith
      · intro b hb
        have hev := hw.tendsto_bot.eventually (Iio_mem_nhds hb)
        rw [eventually_atBot] at hev
        obtain ⟨M, hM⟩ := hev
        filter_upwards [eventually_ge_atTop (-M)] with R hR
        have h1 : ∫ ξ in (-R - 1)..(-R), f ξ ≤ f (-R) := by
          have := intervalIntegral.integral_mono_on (by linarith : -R - 1 ≤ -R)
            (hw.cont.intervalIntegrable (μ := volume) _ _) (intervalIntegrable_const (μ := volume))
            (fun ξ hξ => hw.mono hξ.2)
          simpa using this
        exact lt_of_le_of_lt h1 (hM (-R) (by linarith))
    have hsub := htop_int.sub hbot_int
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact (hf_int_d R hR).symm
  -- Integrability of d on ℝ
  have hd_int : Integrable d volume := by
    refine integrable_of_intervalIntegral_norm_bounded (f := d) (μ := volume) 1
      (a := fun R : ℝ => -R) (b := fun R : ℝ => R)
      (fun R => hd_cont.integrableOn_Ioc) tendsto_neg_atTop_atBot tendsto_id ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    calc ∫ ξ in (-R)..R, ‖d ξ‖ = ∫ ξ in (-R)..R, d ξ :=
          intervalIntegral.integral_congr fun ξ _ => Real.norm_of_nonneg (hd_nn ξ)
      _ ≤ 1 := hd_int_I R hR
  have hI_d : ∫ ξ : ℝ, d ξ = 1 := by
    have hlim := MeasureTheory.intervalIntegral_tendsto_integral hd_int tendsto_neg_atTop_atBot tendsto_id
    exact tendsto_nhds_unique hlim hd_tendsto_I
  have hd2_int : Integrable (fun ξ : ℝ => (d ξ) ^ 2) volume := by
    refine hd_int.mono' (hd_cont.pow 2).aestronglyMeasurable ?_
    filter_upwards with ξ
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    nlinarith [hd_nn ξ, hd_le1 ξ]
  have hfd_int : Integrable (fun ξ : ℝ => f ξ * d ξ) volume := by
    refine hd_int.mono' (hw.cont.mul hd_cont).aestronglyMeasurable ?_
    filter_upwards with ξ
    rw [Real.norm_of_nonneg (mul_nonneg (hw.f_nonneg ξ) (hd_nn ξ))]
    nlinarith [hw.f_le_one ξ, hd_nn ξ]
  have hfm1d_int : Integrable (fun ξ : ℝ => f (ξ - 1) * d ξ) volume := by
    refine hd_int.mono' ((hw.cont.comp (continuous_id.sub continuous_const)).mul hd_cont).aestronglyMeasurable ?_
    filter_upwards with ξ
    rw [Real.norm_of_nonneg (mul_nonneg (hw.f_nonneg (ξ - 1)) (hd_nn ξ))]
    nlinarith [hw.f_le_one (ξ - 1), hd_nn ξ]
  -- Compute I1 + I2 = ∫ (f(ξ) + f(ξ - 1)) d(ξ) = 1
  have hI_sum : (∫ ξ : ℝ, f ξ * d ξ) + ∫ ξ : ℝ, f (ξ - 1) * d ξ = 1 := by
    have hadd : ∫ ξ : ℝ, (f ξ * d ξ + f (ξ - 1) * d ξ) =
        (∫ ξ : ℝ, f ξ * d ξ) + ∫ ξ : ℝ, f (ξ - 1) * d ξ :=
      integral_add hfd_int hfm1d_int
    rw [← hadd]
    have hfun : (fun ξ : ℝ => f ξ * d ξ + f (ξ - 1) * d ξ) =
        fun ξ => (f ξ) ^ 2 - (f (ξ - 1)) ^ 2 := by ext ξ; dsimp [d]; ring
    rw [hfun]
    have hf2_cont : Continuous (fun ξ : ℝ => (f ξ) ^ 2) := hw.cont.pow 2
    have hlim_I : Tendsto (fun R : ℝ => ∫ ξ in (-R)..R, ((f ξ) ^ 2 - (f (ξ - 1)) ^ 2)) atTop (𝓝 1) := by
      have htop_f2 : Tendsto (fun R : ℝ => ∫ ξ in (R - 1)..R, (f ξ) ^ 2) atTop (𝓝 1) := by
        have hsq_top : Tendsto (fun ξ : ℝ => (f ξ) ^ 2) atTop (𝓝 1) := by
          simpa using hw.tendsto_top.pow 2
        refine tendsto_order.mpr ⟨?_, ?_⟩
        · intro a ha
          have hev := hsq_top.eventually (Ioi_mem_nhds ha)
          rw [eventually_atTop] at hev
          obtain ⟨M, hM⟩ := hev
          filter_upwards [eventually_ge_atTop (M + 1)] with R hR
          have h1 : (f (R - 1)) ^ 2 ≤ ∫ ξ in (R - 1)..R, (f ξ) ^ 2 := by
            have := intervalIntegral.integral_mono_on (by linarith : R - 1 ≤ R)
              (intervalIntegrable_const (μ := volume)) (hf2_cont.intervalIntegrable (μ := volume) _ _)
              (fun ξ hξ => by
                have hf_le : f (R - 1) ≤ f ξ := hw.mono hξ.1
                have hf_nn : 0 ≤ f (R - 1) := hw.f_nonneg (R - 1)
                exact pow_le_pow_left₀ hf_nn hf_le 2)
            simpa using this
          exact lt_of_lt_of_le (hM (R - 1) (by linarith)) h1
        · intro b hb
          filter_upwards with R
          have h1 : ∫ ξ in (R - 1)..R, (f ξ) ^ 2 ≤ ∫ _ in (R - 1)..R, (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith) (hf2_cont.intervalIntegrable _ _)
              intervalIntegrable_const (fun ξ _ => by nlinarith [hw.f_nonneg ξ, hw.f_le_one ξ])
          simp at h1; linarith
      have hbot_f2 : Tendsto (fun R : ℝ => ∫ ξ in (-R - 1)..(-R), (f ξ) ^ 2) atTop (𝓝 0) := by
        have hsq_bot : Tendsto (fun ξ : ℝ => (f ξ) ^ 2) atBot (𝓝 0) := by
          simpa using hw.tendsto_bot.pow 2
        refine tendsto_order.mpr ⟨?_, ?_⟩
        · intro a ha
          filter_upwards with R
          have h0 : 0 ≤ ∫ ξ in (-R - 1)..(-R), (f ξ) ^ 2 :=
            intervalIntegral.integral_nonneg (by linarith) (fun ξ _ => sq_nonneg _)
          linarith
        · intro b hb
          have hev := hsq_bot.eventually (Iio_mem_nhds hb)
          rw [eventually_atBot] at hev
          obtain ⟨M, hM⟩ := hev
          filter_upwards [eventually_ge_atTop (-M)] with R hR
          have h1 : ∫ ξ in (-R - 1)..(-R), (f ξ) ^ 2 ≤ (f (-R)) ^ 2 := by
            have := intervalIntegral.integral_mono_on (by linarith : -R - 1 ≤ -R)
              (hf2_cont.intervalIntegrable (μ := volume) _ _) (intervalIntegrable_const (μ := volume))
              (fun ξ hξ => by
                have hf_le : f ξ ≤ f (-R) := hw.mono hξ.2
                have hf_nn : 0 ≤ f ξ := hw.f_nonneg ξ
                exact pow_le_pow_left₀ hf_nn hf_le 2)
            simpa using this
          exact lt_of_le_of_lt h1 (hM (-R) (by linarith))
      have hsub := htop_f2.sub hbot_f2
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards with R
      have h1 := hf2_cont.intervalIntegrable (μ := volume) (-R) R
      have h2 : IntervalIntegrable (fun ξ => (f (ξ - 1)) ^ 2) volume (-R) R :=
        (hf2_cont.comp (continuous_id.sub continuous_const)).intervalIntegrable (μ := volume) (-R) R
      rw [intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_comp_sub_right (fun ξ => (f ξ) ^ 2) 1]
      have ha := intervalIntegral.integral_add_adjacent_intervals
        (hf2_cont.intervalIntegrable (μ := volume) (-R - 1) (-R))
        (hf2_cont.intervalIntegrable (μ := volume) (-R) R)
      have hb := intervalIntegral.integral_add_adjacent_intervals
        (hf2_cont.intervalIntegrable (μ := volume) (-R - 1) (R - 1))
        (hf2_cont.intervalIntegrable (μ := volume) (R - 1) R)
      linarith
    have hlim_int : Tendsto (fun R : ℝ => ∫ ξ in (-R)..R, ((f ξ) ^ 2 - (f (ξ - 1)) ^ 2)) atTop
        (𝓝 (∫ ξ : ℝ, ((f ξ) ^ 2 - (f (ξ - 1)) ^ 2))) := by
      have hint : Integrable (fun ξ : ℝ => (f ξ) ^ 2 - (f (ξ - 1)) ^ 2) volume := by
        rw [← hfun]; exact hfd_int.add hfm1d_int
      exact MeasureTheory.intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
    exact tendsto_nhds_unique hlim_int hlim_I
  -- Compute I1 - I2 = E
  have hI_diff : (∫ ξ : ℝ, f ξ * d ξ) - ∫ ξ : ℝ, f (ξ - 1) * d ξ = E := by
    rw [← integral_sub hfd_int hfm1d_int]
    congr 1; ext ξ; dsimp [d]; ring
  -- Integrate (T): S = ∫ (1 - J' ((1-k) f + k f(.-1))) d
  have hS_int : S = 1 - ((p_l - p_r) / p_l) *
      ((1 - k) * (∫ ξ : ℝ, f ξ * d ξ) + k * (∫ ξ : ℝ, f (ξ - 1) * d ξ)) := by
    have hderiv_cont : Continuous (deriv f) := by
      have hS_ne : S ≠ 0 := hw.S_pos.ne'
      have hfun : deriv f = fun ξ =>
          ((1 - ((p_l - p_r) / p_l) * ((1 - k) * f ξ + k * f (ξ - 1))) * d ξ) / S := by
        ext ξ; rw [eq_div_iff hS_ne, mul_comm]; exact hw.ode ξ
      rw [hfun]
      exact ((continuous_const.sub (continuous_const.mul
        ((continuous_const.mul hw.cont).add
          (continuous_const.mul (hw.cont.comp (continuous_id.sub continuous_const)))))).mul hd_cont).div_const S
    have hrhs_int : Integrable (fun ξ : ℝ =>
        (1 - ((p_l - p_r) / p_l) * ((1 - k) * f ξ + k * f (ξ - 1))) * d ξ) volume := by
      have : (fun ξ : ℝ => (1 - ((p_l - p_r) / p_l) * ((1 - k) * f ξ + k * f (ξ - 1))) * d ξ) =
          fun ξ => d ξ - ((p_l - p_r) / p_l) * ((1 - k) * (f ξ * d ξ) + k * (f (ξ - 1) * d ξ)) := by
        ext ξ; ring
      rw [this]
      exact hd_int.sub (((hfd_int.const_mul (1 - k)).add (hfm1d_int.const_mul k)).const_mul _)
    have hS_deriv_int : Integrable (fun ξ : ℝ => S * deriv f ξ) volume := by
      convert hrhs_int using 1; ext ξ; exact hw.ode ξ
    have hI_S : ∫ ξ : ℝ, S * deriv f ξ = S := by
      have hlim_int := MeasureTheory.intervalIntegral_tendsto_integral hS_deriv_int
        tendsto_neg_atTop_atBot tendsto_id
      have hlim_ftc : Tendsto (fun R : ℝ => ∫ ξ in (-R)..R, S * deriv f ξ) atTop (𝓝 S) := by
        have hftc : ∀ R : ℝ, ∫ ξ in (-R)..R, S * deriv f ξ = S * (f R - f (-R)) := fun R => by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ => hw.hasDeriv ξ)
              (hderiv_cont.intervalIntegrable _ _)]
        simp_rw [hftc]
        have := hw.tendsto_top.sub (hw.tendsto_bot.comp tendsto_neg_atTop_atBot)
        simpa using this.const_mul S
      exact tendsto_nhds_unique hlim_int hlim_ftc
    have hI_rhs : ∫ ξ : ℝ, (1 - ((p_l - p_r) / p_l) * ((1 - k) * f ξ + k * f (ξ - 1))) * d ξ =
        1 - ((p_l - p_r) / p_l) *
          ((1 - k) * (∫ ξ : ℝ, f ξ * d ξ) + k * (∫ ξ : ℝ, f (ξ - 1) * d ξ)) := by
      have : (fun ξ : ℝ => (1 - ((p_l - p_r) / p_l) * ((1 - k) * f ξ + k * f (ξ - 1))) * d ξ) =
          fun ξ => d ξ - ((p_l - p_r) / p_l) * ((1 - k) * (f ξ * d ξ) + k * (f (ξ - 1) * d ξ)) := by
        ext ξ; ring
      have hterm1_int : Integrable (fun ξ : ℝ => (1 - k) * (f ξ * d ξ)) volume := hfd_int.const_mul (1 - k)
      have hterm2_int : Integrable (fun ξ : ℝ => k * (f (ξ - 1) * d ξ)) volume := hfm1d_int.const_mul k
      have hsum_int : Integrable (fun ξ : ℝ => (1 - k) * (f ξ * d ξ) + k * (f (ξ - 1) * d ξ)) volume :=
        hterm1_int.add hterm2_int
      have hmul_int : Integrable (fun ξ : ℝ => ((p_l - p_r) / p_l) *
          ((1 - k) * (f ξ * d ξ) + k * (f (ξ - 1) * d ξ))) volume := hsum_int.const_mul _
      rw [this, integral_sub hd_int hmul_int, hI_d, integral_const_mul,
        integral_add hterm1_int hterm2_int, integral_const_mul, integral_const_mul]
    rw [← hI_S, ← hI_rhs]
    congr 1; ext ξ; exact hw.ode ξ
  -- 0 < E < 1
  have hE_pos : 0 < E := by
    have hne : ∃ ξ, d ξ ≠ 0 := by
      by_contra hall
      push Not at hall
      have : ∫ ξ : ℝ, d ξ = 0 := by simp [hall]
      linarith
    obtain ⟨ξ₀, hξ₀⟩ := hne
    have hpos₀ : 0 < (d ξ₀) ^ 2 := sq_pos_of_ne_zero hξ₀
    exact (integral_pos_iff_support_of_nonneg (fun ξ => sq_nonneg (d ξ)) hd2_int).mpr
      (by
        have hopen : IsOpen (Function.support (fun ξ : ℝ => (d ξ) ^ 2)) :=
          isOpen_compl_singleton.preimage (hd_cont.pow 2)
        have hne_s : (Function.support (fun ξ : ℝ => (d ξ) ^ 2)).Nonempty := ⟨ξ₀, hpos₀.ne'⟩
        exact hopen.measure_pos volume hne_s)
  have hE_lt1 : E < 1 := by
    have hdiff_nn : ∀ ξ, 0 ≤ d ξ - (d ξ) ^ 2 := fun ξ => by
      nlinarith [hd_nn ξ, hd_le1 ξ]
    have hdiff_int : Integrable (fun ξ : ℝ => d ξ - (d ξ) ^ 2) volume := hd_int.sub hd2_int
    have hne : ∃ ξ, d ξ < 1 := by
      have hev := hw.d_tendsto_top.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
      exact hev.exists
    have hne0 : ∃ ξ, 0 < d ξ := by
      by_contra hall; push Not at hall
      have : ∫ ξ : ℝ, d ξ = 0 := by
        have h0 : ∀ ξ, d ξ = 0 := fun ξ => le_antisymm (hall ξ) (hd_nn ξ)
        simp [h0]
      linarith
    -- By IVT, since d is continuous, takes a value > 0 and tends to 0 at +∞,
    -- there is a point where 0 < d ξ < 1.
    obtain ⟨ξ₁, hξ₁⟩ := hne0
    have hm_pos : 0 < min (d ξ₁) 1 := lt_min hξ₁ (by norm_num : (0 : ℝ) < 1)
    have hlt_ev := hw.d_tendsto_top.eventually (Iio_mem_nhds (by linarith : min (d ξ₁) 1 / 2 < min (d ξ₁) 1 |> fun _ => 0 < min (d ξ₁) 1 / 2))
    rw [eventually_atTop] at hlt_ev
    obtain ⟨M, hM⟩ := hlt_ev
    set ξ₂ := max ξ₁ M
    have hξ₂_lt : d ξ₂ < min (d ξ₁) 1 / 2 := hM ξ₂ (le_max_right _ _)
    have hmid_mem : min (d ξ₁) 1 / 2 ∈ Icc (d ξ₂) (d ξ₁) := by
      constructor
      · linarith
      · linarith [min_le_left (d ξ₁) 1]
    obtain ⟨ξ₀, _, hξ₀⟩ := intermediate_value_Icc' (le_max_left ξ₁ M) hd_cont.continuousOn hmid_mem
    have hpos₀ : 0 < d ξ₀ - (d ξ₀) ^ 2 := by
      rw [hξ₀]
      have h1 : 0 < min (d ξ₁) 1 / 2 := by positivity [lt_min hξ₁ (by norm_num : (0 : ℝ) < 1)]
      have h2 : min (d ξ₁) 1 / 2 < 1 := by linarith [min_le_right (d ξ₁) 1]
      nlinarith
    have hpos_int : 0 < ∫ ξ : ℝ, (d ξ - (d ξ) ^ 2) :=
      (integral_pos_iff_support_of_nonneg hdiff_nn hdiff_int).mpr
        ((isOpen_compl_singleton.preimage (hd_cont.sub (hd_cont.pow 2))).measure_pos volume
          ⟨ξ₀, hpos₀.ne'⟩)
    rw [integral_sub hd_int hd2_int, hI_d] at hpos_int
    linarith
  refine ⟨hd2_int, hE_pos, hE_lt1, ?_⟩
  have hpl_ne : p_l ≠ 0 := hw.hpl_pos.ne'
  set I1 := ∫ ξ : ℝ, f ξ * d ξ
  set I2 := ∫ ξ : ℝ, f (ξ - 1) * d ξ
  have hI1 : I1 = (1 + E) / 2 := by linarith
  have hI2 : I2 = (1 - E) / 2 := by linarith
  have hS_int' : S = 1 - ((p_l - p_r) / p_l) * ((1 - k) * I1 + k * I2) := hS_int
  calc p_l * S
      = p_l * (1 - ((p_l - p_r) / p_l) * ((1 - k) * I1 + k * I2)) := by rw [hS_int']
    _ = p_l * (1 - ((p_l - p_r) / p_l) * ((1 - k) * ((1 + E) / 2) + k * ((1 - E) / 2))) := by
        rw [hI1, hI2]
    _ = (p_l + p_r) / 2 + (2 * k - 1) * ((p_l - p_r) / 2) * E := by
        field_simp [hpl_ne]; ring

/-- Sign corollary from section 3: `spd - (p_l + p_r)/2` has the exact sign of `k - 1/2`. -/
theorem speed_sub_mean_sign (hw : IsWave p_l p_r k S f) :
    (k > 1 / 2 → p_l * S > (p_l + p_r) / 2) ∧
    (k = 1 / 2 → p_l * S = (p_l + p_r) / 2) ∧
    (k < 1 / 2 → p_l * S < (p_l + p_r) / 2) := by
  obtain ⟨_, hE_pos, _, hid⟩ := hw.speed_identity
  have hJ := hw.hJ_pos
  refine ⟨fun hk => by rw [hid]; nlinarith [mul_pos (sub_pos.mpr hk) hJ],
    fun hk => by rw [hk] at hid; linarith,
    fun hk => by rw [hid]; nlinarith [mul_pos (sub_pos.mpr hk) hJ]⟩

/-- For every wave, `p_r < spd` (equivalently `1 - J' < S`). -/
theorem speed_gt_pr (hw : IsWave p_l p_r k S f) : p_r < p_l * S := by
  obtain ⟨_, hE_pos, hE_lt1, hid⟩ := hw.speed_identity
  have hJ := hw.hJ_pos
  have hk := hw.hk_nonneg
  rw [hid]
  have h1 : -((p_l - p_r) / 2) < (2 * k - 1) * ((p_l - p_r) / 2) * ∫ ξ : ℝ, (f ξ - f (ξ - 1)) ^ 2 := by
    have : -(1 : ℝ) * ((p_l - p_r) / 2) * (∫ ξ : ℝ, (f ξ - f (ξ - 1)) ^ 2) ≤
        (2 * k - 1) * ((p_l - p_r) / 2) * ∫ ξ : ℝ, (f ξ - f (ξ - 1)) ^ 2 := by
      gcongr; linarith
    nlinarith
  linarith

/-- For every wave with `k ≤ 1`, `spd < p_l` directly from the identity. -/
theorem speed_lt_pl_of_k_le_one (hw : IsWave p_l p_r k S f) (hk : k ≤ 1) :
    p_l * S < p_l := by
  obtain ⟨_, hE_pos, hE_lt1, hid⟩ := hw.speed_identity
  have hJ := hw.hJ_pos
  rw [hid]
  have h1 : (2 * k - 1) * ((p_l - p_r) / 2) * ∫ ξ : ℝ, (f ξ - f (ξ - 1)) ^ 2 < (p_l - p_r) / 2 := by
    have : (2 * k - 1) * ((p_l - p_r) / 2) * ∫ ξ : ℝ, (f ξ - f (ξ - 1)) ^ 2 ≤
        1 * ((p_l - p_r) / 2) * ∫ ξ : ℝ, (f ξ - f (ξ - 1)) ^ 2 := by
      gcongr; linarith
    nlinarith
  linarith

end IsWave

/-! ## 6. Algebraic core of Lemma 3 (existence setup) -/

/-- For every `S ∈ (0, 1)`, there is a unique `μ > 0` such that `S μ = 1 - e^{-μ}`. -/
theorem exists_unique_mu {S : ℝ} (hS0 : 0 < S) (hS1 : S < 1) :
    ∃! μ : ℝ, 0 < μ ∧ S * μ = 1 - Real.exp (-μ) := by
  set φ : ℝ → ℝ := fun μ => 1 - Real.exp (-μ) - S * μ
  have hφ_cont : Continuous φ := by
    unfold φ; exact (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).sub
      (continuous_const.mul continuous_id)
  have hφ_der : ∀ μ : ℝ, HasDerivAt φ (Real.exp (-μ) - S) μ := fun μ => by
    unfold φ
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-μ) * (-1)) μ :=
      (Real.hasDerivAt_exp (-μ)).comp μ (hasDerivAt_neg μ)
    have h2 : HasDerivAt (fun x : ℝ => S * x) S μ := by
      simpa using (hasDerivAt_id μ).const_mul S
    exact ((hasDerivAt_const μ (1 : ℝ)).sub h1).sub h2 |>.congr_deriv (by ring)
  -- Existence: φ(μ₁) > 0 for small μ₁ > 0, and φ(μ₂) < 0 for large μ₂ = 2 / S
  set μ₂ : ℝ := 2 / S
  have hμ₂_pos : 0 < μ₂ := div_pos (by norm_num) hS0
  have hφ_μ₂ : φ μ₂ < 0 := by
    unfold φ
    have : S * μ₂ = 2 := by dsimp [μ₂]; field_simp [hS0.ne']
    rw [this]; linarith [Real.exp_pos (-μ₂)]
  -- Pick μ₁ > 0 so small that e^{-μ₁} > S, hence φ is strictly increasing on [0, μ₁]
  set μ₁ : ℝ := min (-Real.log S) (μ₂ / 2)
  have hlog_neg : 0 < -Real.log S := neg_pos.mpr (Real.log_neg hS0 hS1)
  have hμ₁_pos : 0 < μ₁ := lt_min hlog_neg (by linarith)
  have hφ_0 : φ 0 = 0 := by simp [φ]
  have hφ_mono : StrictMonoOn φ (Icc 0 μ₁) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 μ₁) hφ_cont.continuousOn
      (fun μ _ => (hφ_der μ).hasDerivWithinAt) ?_
    intro μ hμ
    have hμ' : μ ∈ Ioo 0 μ₁ := by simpa [interior_Icc] using hμ
    have hlt : μ < -Real.log S := hμ'.2.trans_le (min_le_left _ _)
    have hexp : S < Real.exp (-μ) := by
      rw [← Real.exp_log hS0]
      exact Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hφ_μ₁ : 0 < φ μ₁ := by
    rw [← hφ_0]
    exact hφ_mono ⟨le_rfl, hμ₁_pos.le⟩ ⟨hμ₁_pos.le, le_rfl⟩ hμ₁_pos
  have hμ₁_le : μ₁ ≤ μ₂ := (min_le_right _ _).trans (by linarith)
  obtain ⟨μ, hμ_mem, hμ_zero⟩ := intermediate_value_Icc' hμ₁_le hφ_cont.continuousOn
    (⟨hφ_μ₂.le, hφ_μ₁.le⟩ : (0 : ℝ) ∈ Icc (φ μ₂) (φ μ₁))
  have hμ_pos : 0 < μ := hμ₁_pos.trans_le hμ_mem.1
  have hμ_eq : S * μ = 1 - Real.exp (-μ) := by unfold φ at hμ_zero; linarith
  refine ⟨μ, ⟨hμ_pos, hμ_eq⟩, ?_⟩
  -- Uniqueness: φ is strictly concave on ℝ (φ'' = -e^{-μ} < 0)
  rintro ν ⟨hν_pos, hν_eq⟩
  have hν_zero : φ ν = 0 := by unfold φ; linarith
  have hφ_strict_anti : ∀ a b, 0 < a → a < b → φ a = 0 → φ b < 0 := by
    intro a b ha hab ha0
    -- By Rolle/MVT, since φ' is strictly decreasing, φ(0)=0=φ(a) forces φ'(a) < 0,
    -- hence φ'(x) < 0 for all x ≥ a.
    have hd_anti : StrictAnti (fun x => Real.exp (-x) - S) := fun x y hxy => by
      have := Real.exp_lt_exp.mpr (neg_lt_neg hxy); linarith
    obtain ⟨ξ, hξ, hξ0⟩ := exists_hasDerivAt_eq_slope φ (fun x => Real.exp (-x) - S) ha
      hφ_cont.continuousOn (fun x _ => hφ_der x)
    rw [ha0, hφ_0, sub_self, zero_div] at hξ0
    have hda : Real.exp (-a) - S < 0 := by rw [← hξ0]; exact hd_anti hξ.2
    have hanti_on : StrictAntiOn φ (Icc a b) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc a b) hφ_cont.continuousOn
        (fun x _ => (hφ_der x).hasDerivWithinAt) ?_
      intro x hx
      have hx' : x ∈ Ioo a b := by simpa [interior_Icc] using hx
      exact (hd_anti hx'.1).trans hda
    rw [← ha0]
    exact hanti_on ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  rcases lt_trichotomy ν μ with hlt | heq | hgt
  · linarith [hφ_strict_anti ν μ hν_pos hlt hν_zero]
  · exact heq
  · linarith [hφ_strict_anti μ ν hμ_pos hgt hμ_zero]

/-- In Lemma 3, with `h_n = 1 - e^{-n μ}`, we have `2 h_1 - h_2 = h_1^2`,
    and `n ↦ n h_1 - h_n` is strictly increasing for `n ≥ 1`. -/
lemma nh1_sub_hn_facts {μ : ℝ} (hμ : 0 < μ) :
    let h : ℕ → ℝ := fun n => 1 - Real.exp (-(n : ℝ) * μ)
    2 * h 1 - h 2 = (h 1) ^ 2 ∧
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) * h 1 - h n < ((n + 1 : ℕ) : ℝ) * h 1 - h (n + 1) := by
  intro h
  constructor
  · dsimp [h]
    have heq : Real.exp (-2 * μ) = (Real.exp (-((1 : ℕ) : ℝ) * μ)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [heq]; ring
  · intro n hn
    dsimp [h]
    have hdiff : ((n + 1 : ℕ) : ℝ) * (1 - Real.exp (-((1 : ℕ) : ℝ) * μ)) -
        (1 - Real.exp (-((n + 1 : ℕ) : ℝ) * μ)) -
        ((n : ℝ) * (1 - Real.exp (-((1 : ℕ) : ℝ) * μ)) -
          (1 - Real.exp (-(n : ℝ) * μ))) =
        (1 - Real.exp (-μ)) * (1 - Real.exp (-(n : ℝ) * μ)) := by
      have he1 : Real.exp (-((1 : ℕ) : ℝ) * μ) = Real.exp (-μ) := by simp
      have he2 : Real.exp (-((n + 1 : ℕ) : ℝ) * μ) = Real.exp (-(n : ℝ) * μ) * Real.exp (-μ) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [he1, he2]; push_cast; ring
    have hpos : 0 < (1 - Real.exp (-μ)) * (1 - Real.exp (-(n : ℝ) * μ)) := by
      apply mul_pos
      · linarith [Real.exp_lt_one_iff.mpr (by linarith : -μ < 0)]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        linarith [Real.exp_lt_one_iff.mpr (by nlinarith : -(n : ℝ) * μ < 0)]
    linarith

end FamaWaves

-- Axiom checks

/-
WavesExist.lean: formalisation of Lemma 3 (existence of travelling waves) from section 6.2
of swarm6/agenda/package-24/SELECTION.md.

Covers:
1. Auxiliary sequence `h_seq μ n = 1 - e^{-n μ}`, recurrence `b_coeff J' k μ n`,
   Catalan majorant `B_seq C n = C^{n-1} * catalan (n-1) ≤ (4C)^{n-1}`, and exact bound
   `|b_n| ≤ (4C)^{n-1}` with `C = J'(1 + k) / η^2`.
2. Convergence of the power series `F(z) = ∑' n, b_n z^n` and its derivative
   `F'(z) = ∑' n, n b_n z^{n-1}` on `|z| ≤ 1/(8C)`, positivity of `F` and `F'` for small
   positive `z`, and the exact Cauchy-product delay ODE identity:
   `f(ξ) = F(r e^{μ ξ})` satisfies (T) on `(-∞, 0]` with `f > 0`, `f' > 0`, `f → 0` at `-∞`.
3. Delay-ODE continuation & qualitative lemmas of Lemma 3:
   - `no_first_zero_d`: `d(ξ) = f(ξ) - f(ξ - 1) > 0` and `f'(ξ) > 0` while `f < 1`.
   - `no_supercritical_limit`: if `f < 1` everywhere and `d → 0`, then `1 - J' * L < S`
     (rules out `1 - J' ∈ B ∪ C` and proves `1 - J' * L < S` for `S ∈ B`).
   - `trapping_estimate`: `D ≤ lam * (D + η₁) → D ≤ lam * η₁ / (1 - lam)`.
   - `connectedness_step`: nonempty `C = [1 - J', 1) \ (A ∪ B)` not containing `1 - J'`.
   - `mu_upper_bound_near_one`: quantitative bound `μ < 3h` and `S μ < 4h` for small `h = 1 - S`.
   - `d_lt_theta_f`: the barrier argument `d(ξ) < θ f(ξ)` everywhere for `θ = 4h` and small `h`.

Zero sorry, zero admit, zero native_decide.
-/


namespace FamaWavesExist

open Real Set Filter MeasureTheory
open scoped Topology BigOperators

/-! ## 1. Recurrence coefficients and Catalan majorant -/

/-- `h_n = 1 - e^{-n μ}` from Lemma 3. -/
noncomputable def hSeq (μ : ℝ) (n : ℕ) : ℝ :=
  1 - Real.exp (-(n : ℝ) * μ)

lemma hSeq_zero (μ : ℝ) : hSeq μ 0 = 0 := by simp [hSeq]

lemma hSeq_pos {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) : 0 < hSeq μ n := by
  unfold hSeq
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  linarith [Real.exp_lt_one_iff.mpr (by nlinarith : -(n : ℝ) * μ < 0)]

lemma hSeq_lt_one (μ : ℝ) (n : ℕ) : hSeq μ n < 1 := by
  unfold hSeq
  linarith [Real.exp_pos (-(n : ℝ) * μ)]

lemma hSeq_nonneg {μ : ℝ} (hμ : 0 < μ) (n : ℕ) : 0 ≤ hSeq μ n := by
  cases n with
  | zero => simp [hSeq]
  | succ n => exact (hSeq_pos hμ (Nat.succ_pos n)).le

lemma hSeq_two_denom {μ : ℝ} :
    2 * hSeq μ 1 - hSeq μ 2 = (hSeq μ 1) ^ 2 := by
  unfold hSeq
  have heq : Real.exp (-((2 : ℕ) : ℝ) * μ) = (Real.exp (-((1 : ℕ) : ℝ) * μ)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [heq]; ring

lemma hSeq_denom_step {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * hSeq μ 1 - hSeq μ n < ((n + 1 : ℕ) : ℝ) * hSeq μ 1 - hSeq μ (n + 1) := by
  unfold hSeq
  have hdiff : ((n + 1 : ℕ) : ℝ) * (1 - Real.exp (-((1 : ℕ) : ℝ) * μ)) -
      (1 - Real.exp (-((n + 1 : ℕ) : ℝ) * μ)) -
      ((n : ℝ) * (1 - Real.exp (-((1 : ℕ) : ℝ) * μ)) -
        (1 - Real.exp (-(n : ℝ) * μ))) =
      (1 - Real.exp (-μ)) * (1 - Real.exp (-(n : ℝ) * μ)) := by
    have he1 : Real.exp (-((1 : ℕ) : ℝ) * μ) = Real.exp (-μ) := by simp
    have he2 : Real.exp (-((n + 1 : ℕ) : ℝ) * μ) = Real.exp (-(n : ℝ) * μ) * Real.exp (-μ) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [he1, he2]; push_cast; ring
  have hpos : 0 < (1 - Real.exp (-μ)) * (1 - Real.exp (-(n : ℝ) * μ)) := by
    apply mul_pos
    · linarith [Real.exp_lt_one_iff.mpr (by linarith : -μ < 0)]
    · have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      linarith [Real.exp_lt_one_iff.mpr (by nlinarith : -(n : ℝ) * μ < 0)]
  linarith

lemma hSeq_denom_ge_sq {μ : ℝ} (hμ : 0 < μ) :
    ∀ n : ℕ, 2 ≤ n → (hSeq μ 1) ^ 2 ≤ (n : ℝ) * hSeq μ 1 - hSeq μ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h2 : n + 1 = 2
    · rw [h2]; exact hSeq_two_denom.symm.le
    · have hn2 : 2 ≤ n := by omega
      exact (ih hn2).trans (hSeq_denom_step hμ (by omega)).le

lemma hSeq_denom_pos {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 2 ≤ n) :
    0 < (n : ℝ) * hSeq μ 1 - hSeq μ n :=
  (sq_pos_of_pos (hSeq_pos hμ (by omega))).trans_le (hSeq_denom_ge_sq hμ n hn)

/-- Key algebraic relation for the Cauchy product:
    if `S * μ = h_1`, then `S * (n * μ) - h_n = n * h_1 - h_n`. -/
lemma S_mul_n_mu_sub {S μ : ℝ} (hμ : S * μ = hSeq μ 1) (n : ℕ) :
    S * ((n : ℝ) * μ) - hSeq μ n = (n : ℝ) * hSeq μ 1 - hSeq μ n := by
  rw [← hμ]; ring

/-- Power-series coefficients `b_n` of `F(z) = ∑ b_n z^n` from Lemma 3:
    `b_0 = 0`, `b_1 = 1`, and for `n ≥ 2`:
    `(n h_1 - h_n) b_n = J' ∑_{a + c = n, a, c ≥ 1} (k h_a - 1) b_a b_c h_c`. -/
noncomputable def bCoeff (J' k μ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    (J' / (((n + 2 : ℕ) : ℝ) * hSeq μ 1 - hSeq μ (n + 2))) *
      ∑ a ∈ (Finset.Ico 1 (n + 2)).attach,
        (k * hSeq μ a.1 - 1) * bCoeff J' k μ a.1 * bCoeff J' k μ (n + 2 - a.1) * hSeq μ (n + 2 - a.1)
termination_by n => n
decreasing_by
  · have := (Finset.mem_Ico.mp a.2).2; omega
  · have := (Finset.mem_Ico.mp a.2).1; omega

@[simp] lemma bCoeff_zero (J' k μ : ℝ) : bCoeff J' k μ 0 = 0 := by unfold bCoeff; rfl
@[simp] lemma bCoeff_one (J' k μ : ℝ) : bCoeff J' k μ 1 = 1 := by unfold bCoeff; rfl

lemma bCoeff_succ_succ (J' k μ : ℝ) (n : ℕ) :
    bCoeff J' k μ (n + 2) =
      (J' / (((n + 2 : ℕ) : ℝ) * hSeq μ 1 - hSeq μ (n + 2))) *
        ∑ a ∈ Finset.Ico 1 (n + 2),
          (k * hSeq μ a - 1) * bCoeff J' k μ a * bCoeff J' k μ (n + 2 - a) * hSeq μ (n + 2 - a) := by
  rw [bCoeff]
  congr 1
  exact Finset.sum_attach (Finset.Ico 1 (n + 2)) fun a =>
    (k * hSeq μ a - 1) * bCoeff J' k μ a * bCoeff J' k μ (n + 2 - a) * hSeq μ (n + 2 - a)

/-- Catalan majorant sequence: `B_0 = 0`, `B_1 = 1`, `B_n = C ∑_{a=1}^{n-1} B_a B_{n-a}`. -/
noncomputable def BSeq (C : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => C * ∑ a ∈ (Finset.Ico 1 (n + 2)).attach, BSeq C a.1 * BSeq C (n + 2 - a.1)
termination_by n => n
decreasing_by
  · have := (Finset.mem_Ico.mp a.2).2; omega
  · have := (Finset.mem_Ico.mp a.2).1; omega

@[simp] lemma BSeq_zero (C : ℝ) : BSeq C 0 = 0 := by unfold BSeq; rfl
@[simp] lemma BSeq_one (C : ℝ) : BSeq C 1 = 1 := by unfold BSeq; rfl

lemma BSeq_succ_succ (C : ℝ) (n : ℕ) :
    BSeq C (n + 2) = C * ∑ a ∈ Finset.Ico 1 (n + 2), BSeq C a * BSeq C (n + 2 - a) := by
  rw [BSeq]
  congr 1
  exact Finset.sum_attach (Finset.Ico 1 (n + 2)) fun a => BSeq C a * BSeq C (n + 2 - a)

/-- Closed form: `B_n = C^{n-1} * catalan (n-1)` for all `n ≥ 1`. -/
lemma BSeq_eq_catalan (C : ℝ) :
    ∀ n : ℕ, 1 ≤ n → BSeq C n = C ^ (n - 1) * (catalan (n - 1) : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 => simp
    | m + 2 =>
      rw [BSeq_succ_succ]
      have hsum : ∑ a ∈ Finset.Ico 1 (m + 2), BSeq C a * BSeq C (m + 2 - a) =
          C ^ m * ∑ a ∈ Finset.Ico 1 (m + 2), (catalan (a - 1) : ℝ) * (catalan (m + 1 - a) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro a ha
        have ha1 : 1 ≤ a := (Finset.mem_Ico.mp ha).1
        have ha2 : a < m + 2 := (Finset.mem_Ico.mp ha).2
        rw [ih a (by omega) ha1, ih (m + 2 - a) (by omega) (by omega)]
        have hsub : m + 2 - a - 1 = m + 1 - a := by omega
        rw [hsub]
        have hpow : C ^ (a - 1) * C ^ (m + 1 - a) = C ^ m := by
          rw [← pow_add]; congr 1; omega
        calc C ^ (a - 1) * (catalan (a - 1) : ℝ) * (C ^ (m + 1 - a) * (catalan (m + 1 - a) : ℝ))
            = (C ^ (a - 1) * C ^ (m + 1 - a)) * ((catalan (a - 1) : ℝ) * (catalan (m + 1 - a) : ℝ)) := by
              ring
          _ = C ^ m * ((catalan (a - 1) : ℝ) * (catalan (m + 1 - a) : ℝ)) := by rw [hpow]
      rw [hsum]
      have hcat : (∑ a ∈ Finset.Ico 1 (m + 2), (catalan (a - 1) : ℝ) * (catalan (m + 1 - a) : ℝ)) =
          (catalan (m + 1) : ℝ) := by
        have hnat := catalan_succ m
        have hsum_nat : (∑ a ∈ Finset.Ico 1 (m + 2), catalan (a - 1) * catalan (m + 1 - a)) =
            ∑ i : Fin (m + 1), catalan i * catalan (m - i) := by
          refine Finset.sum_nbij'
            (fun a => if h : a - 1 < m + 1 then ⟨a - 1, h⟩ else ⟨0, Nat.succ_pos m⟩)
            (fun i => i.1 + 1) ?_ ?_ ?_ ?_ ?_
          · intro a _; exact Finset.mem_univ _
          · intro i _; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          · intro a ha
            have ha1 := (Finset.mem_Ico.mp ha).1
            have ha2 := (Finset.mem_Ico.mp ha).2
            rw [dif_pos (by omega)]; dsimp; omega
          · intro i _; simp [Nat.add_sub_cancel, i.isLt]
          · intro a ha
            have ha1 := (Finset.mem_Ico.mp ha).1
            have ha2 := (Finset.mem_Ico.mp ha).2
            rw [dif_pos (by omega)]; dsimp; congr 2; omega
        have hcast : ((∑ a ∈ Finset.Ico 1 (m + 2), catalan (a - 1) * catalan (m + 1 - a) : ℕ) : ℝ) =
            (catalan (m + 1) : ℝ) := by
          rw [hsum_nat, ← hnat]
        simpa [Nat.cast_sum, Nat.cast_mul] using hcast
      rw [hcat]
      have : m + 2 - 1 = m + 1 := by omega
      rw [this, pow_succ']
      ring

/-- Elementary bound: `catalan m ≤ 4^m`. -/
lemma catalan_le_four_pow (m : ℕ) : catalan m ≤ 4 ^ m := by
  have h1 : catalan m ≤ Nat.centralBinom m := by
    rw [catalan_eq_centralBinom_div]
    exact Nat.div_le_self _ _
  exact h1.trans (Nat.centralBinom_le_four_pow m)

lemma BSeq_nonneg {C : ℝ} (hC : 0 ≤ C) (n : ℕ) : 0 ≤ BSeq C n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [BSeq_eq_catalan C (n + 1) (Nat.succ_pos n)]
    positivity

lemma BSeq_le_four_C_pow {C : ℝ} (hC : 0 ≤ C) {n : ℕ} (hn : 1 ≤ n) :
    BSeq C n ≤ (4 * C) ^ (n - 1) := by
  rw [BSeq_eq_catalan C n hn, mul_pow]
  rw [mul_comm (4 ^ (n - 1))]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast catalan_le_four_pow (n - 1)) (pow_nonneg hC _)

/-- Majorant bound from Lemma 3: `|b_n| ≤ B_n` for all `n ≥ 1`, where `C = J'(1 + k) / η^2`. -/
theorem abs_bCoeff_le_BSeq {J' k μ η : ℝ}
    (hJ' : 0 ≤ J') (hk : 0 ≤ k) (hμ : 0 < μ) (hη : 0 < η) (hη_le : η ≤ hSeq μ 1) :
    ∀ n : ℕ, 1 ≤ n → |bCoeff J' k μ n| ≤ BSeq (J' * (1 + k) / η ^ 2) n := by
  set C := J' * (1 + k) / η ^ 2
  have hC : 0 ≤ C := by positivity
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 => simp
    | m + 2 =>
      rw [bCoeff_succ_succ, BSeq_succ_succ]
      have hdenom_ge : η ^ 2 ≤ ((m + 2 : ℕ) : ℝ) * hSeq μ 1 - hSeq μ (m + 2) :=
        (pow_le_pow_left₀ hη.le hη_le 2).trans (hSeq_denom_ge_sq hμ (m + 2) (by omega))
      have hdenom_pos : 0 < ((m + 2 : ℕ) : ℝ) * hSeq μ 1 - hSeq μ (m + 2) :=
        (sq_pos_of_pos hη).trans_le hdenom_ge
      have hcoef : J' / (((m + 2 : ℕ) : ℝ) * hSeq μ 1 - hSeq μ (m + 2)) ≤ J' / η ^ 2 :=
        div_le_div_of_nonneg_left hJ' (sq_pos_of_pos hη) hdenom_ge
      rw [abs_mul, abs_of_nonneg (div_nonneg hJ' hdenom_pos.le)]
      calc (J' / (((m + 2 : ℕ) : ℝ) * hSeq μ 1 - hSeq μ (m + 2))) *
            |∑ a ∈ Finset.Ico 1 (m + 2),
              (k * hSeq μ a - 1) * bCoeff J' k μ a * bCoeff J' k μ (m + 2 - a) * hSeq μ (m + 2 - a)|
          ≤ (J' / η ^ 2) *
            ∑ a ∈ Finset.Ico 1 (m + 2),
              |(k * hSeq μ a - 1) * bCoeff J' k μ a * bCoeff J' k μ (m + 2 - a) * hSeq μ (m + 2 - a)| := by
            apply mul_le_mul hcoef (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) (by positivity)
        _ ≤ (J' / η ^ 2) *
            ∑ a ∈ Finset.Ico 1 (m + 2), (1 + k) * (BSeq C a * BSeq C (m + 2 - a)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine Finset.sum_le_sum ?_
            intro a ha
            have ha1 : 1 ≤ a := (Finset.mem_Ico.mp ha).1
            have ha2 : a < m + 2 := (Finset.mem_Ico.mp ha).2
            have hkh : |k * hSeq μ a - 1| ≤ 1 + k := by
              have hha0 : 0 ≤ hSeq μ a := hSeq_nonneg hμ a
              have hha1 : hSeq μ a ≤ 1 := (hSeq_lt_one μ a).le
              rw [abs_le]; constructor <;> nlinarith
            have hhc : |hSeq μ (m + 2 - a)| ≤ 1 := by
              rw [abs_of_nonneg (hSeq_nonneg hμ _)]
              exact (hSeq_lt_one μ _).le
            have hba := ih a (by omega) ha1
            have hbc := ih (m + 2 - a) (by omega) (by omega)
            rw [abs_mul, abs_mul, abs_mul]
            calc |k * hSeq μ a - 1| * |bCoeff J' k μ a| * |bCoeff J' k μ (m + 2 - a)| * |hSeq μ (m + 2 - a)|
                ≤ (1 + k) * BSeq C a * BSeq C (m + 2 - a) * 1 := by
                  have := BSeq_nonneg hC a
                  have := BSeq_nonneg hC (m + 2 - a)
                  gcongr
              _ = (1 + k) * (BSeq C a * BSeq C (m + 2 - a)) := by ring
        _ = C * ∑ a ∈ Finset.Ico 1 (m + 2), BSeq C a * BSeq C (m + 2 - a) := by
            rw [← Finset.mul_sum]; dsimp [C]; ring

theorem abs_bCoeff_le_pow {J' k μ η : ℝ}
    (hJ' : 0 ≤ J') (hk : 0 ≤ k) (hμ : 0 < μ) (hη : 0 < η) (hη_le : η ≤ hSeq μ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    |bCoeff J' k μ n| ≤ (4 * (J' * (1 + k) / η ^ 2)) ^ (n - 1) :=
  (abs_bCoeff_le_BSeq hJ' hk hμ hη hη_le n hn).trans
    (BSeq_le_four_C_pow (by positivity) hn)

/-! ## 2. Analytic wave at `-∞`: convergence, positivity, and equation (T) -/

/-- The generating function `F(z) = ∑' n, b_n z^n`. -/
noncomputable def waveSeries (J' k μ z : ℝ) : ℝ :=
  ∑' n : ℕ, bCoeff J' k μ n * z ^ n

/-- Termwise derivative `F'(z) = ∑' n, n b_n z^{n-1}`. -/
noncomputable def waveSeriesDeriv (J' k μ z : ℝ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * bCoeff J' k μ n * z ^ (n - 1)

lemma summable_waveSeries {J' k μ η z : ℝ}
    (hJ' : 0 ≤ J') (hk : 0 ≤ k) (hμ : 0 < μ) (hη : 0 < η) (hη_le : η ≤ hSeq μ 1)
    (hz : |z| ≤ 1 / (8 * (J' * (1 + k) / η ^ 2))) :
    Summable (fun n : ℕ => bCoeff J' k μ n * z ^ n) := by
  set C := J' * (1 + k) / η ^ 2
  have hgeom : Summable (fun n : ℕ => |z| * ((1 / 2 : ℝ) ^ (n - 1))) := by
    have h0 : Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine (h0.mul_left (2 * |z|)).of_nonneg_of_le (fun n => by positivity) ?_
    intro n
    cases n with
    | zero => simp; linarith [abs_nonneg z]
    | succ n => simp [pow_succ]; ring_nf; exact le_rfl
  refine hgeom.of_norm_bounded ?_
  intro n
  cases n with
  | zero => simp
  | succ n =>
    have hbn : |bCoeff J' k μ (n + 1)| ≤ (4 * C) ^ n := by
      simpa [C] using abs_bCoeff_le_pow hJ' hk hμ hη hη_le (Nat.succ_pos n)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_succ']
    have h4Cz : 4 * C * |z| ≤ 1 / 2 := by
      have hC_pos : 0 ≤ C := by positivity
      calc 4 * C * |z| ≤ 4 * C * (1 / (8 * C)) := by gcongr
        _ ≤ 1 / 2 := by
          by_cases hC0 : C = 0
          · simp [hC0]
          · have hC' : 0 < C := lt_of_le_of_ne hC_pos (Ne.symm hC0)
            field_simp [hC'.ne']; norm_num
    calc |bCoeff J' k μ (n + 1)| * (|z| * |z| ^ n)
        ≤ (4 * C) ^ n * (|z| * |z| ^ n) := by gcongr
      _ = |z| * (4 * C * |z|) ^ n := by rw [mul_pow]; ring
      _ ≤ |z| * (1 / 2) ^ n := by
          gcongr

set_option maxHeartbeats 800000 in
/-- **Exact wave at `-∞` from Lemma 3**: for `S ∈ (0, 1)`, `J' ∈ (0, 1)`, `k ≥ 0`,
    and `μ > 0` solving `S μ = 1 - e^{-μ}`, there exists `r > 0` such that
    `f(ξ) = waveSeries J' k μ (r e^{μ ξ})` satisfies on `(-∞, 0]`:
    - `0 < f ξ` and `0 < deriv f ξ`
    - `Tendsto f atBot (𝓝 0)`
    - `HasDerivAt f (deriv f ξ) ξ`
    - exact delay ODE (T):
      `S * deriv f ξ = (1 - J' * ((1 - k) * f ξ + k * f (ξ - 1))) * (f ξ - f (ξ - 1))`. -/
theorem wave_at_neg_infty {J' k S μ : ℝ}
    (hJ'0 : 0 < J') (hk : 0 ≤ k) (hS0 : 0 < S) (hμ_pos : 0 < μ)
    (hμ_eq : S * μ = hSeq μ 1) :
    ∃ r : ℝ, 0 < r ∧
      let f : ℝ → ℝ := fun ξ => waveSeries J' k μ (r * Real.exp (μ * ξ))
      (∀ ξ ≤ 0, 0 < f ξ) ∧
      (∀ ξ ≤ 0, 0 < deriv f ξ) ∧
      Tendsto f atBot (𝓝 0) ∧
      (∀ ξ ≤ 0, HasDerivAt f (deriv f ξ) ξ) ∧
      (∀ ξ ≤ 0, S * deriv f ξ =
        (1 - J' * ((1 - k) * f ξ + k * f (ξ - 1))) * (f ξ - f (ξ - 1))) := by
  set η := hSeq μ 1
  have hη : 0 < η := hSeq_pos hμ_pos (by omega)
  set C := J' * (1 + k) / η ^ 2
  have hC : 0 < C := by positivity
  -- Pick r small enough so that 4 * C * r ≤ 1 / 4 (gives both convergence and positivity of F, F')
  set r : ℝ := 1 / (16 * C)
  have hr_pos : 0 < r := by positivity
  have h4Cr : 4 * C * r = 1 / 4 := by dsimp [r]; field_simp [hC.ne']; norm_num
  have hzr_le : ∀ ξ ≤ 0, |r * Real.exp (μ * ξ)| ≤ r := fun ξ hξ => by
    rw [abs_of_pos (mul_pos hr_pos (Real.exp_pos _))]
    have hexp_le : Real.exp (μ * ξ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  have hr_le_r0 : r ≤ 1 / (8 * C) := by
    dsimp [r]; apply div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hsum_F : ∀ z : ℝ, |z| ≤ r → Summable (fun n : ℕ => bCoeff J' k μ n * z ^ n) :=
    fun z hz => summable_waveSeries hJ'0.le hk hμ_pos hη le_rfl (hz.trans hr_le_r0)
  have hsum_F' : ∀ z : ℝ, |z| ≤ r → Summable (fun n : ℕ => (n : ℝ) * bCoeff J' k μ n * z ^ (n - 1)) := by
    intro z hz
    have hgeom : Summable (fun n : ℕ => ((n : ℝ) * (1 / 4 : ℝ) ^ (n - 1))) := by
      have h0 : Summable (fun n : ℕ => ((n + 1 : ℝ) * (1 / 4 : ℝ) ^ n)) := by
        have h1 : Summable (fun n : ℕ => (n : ℝ) * (1 / 4 : ℝ) ^ n) :=
          summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)
            |>.congr fun n => by simp
        have h2 : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        exact (h1.add h2).congr fun n => by ring
      exact (summable_nat_add_iff 1).mp (h0.congr fun n => by simp [Nat.cast_add])
    refine hgeom.of_norm_bounded ?_
    intro n
    cases n with
    | zero => simp
    | succ n =>
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
      have hbn : |bCoeff J' k μ (n + 1)| ≤ (4 * C) ^ n := by
        simpa [C] using abs_bCoeff_le_pow hJ'0.le hk hμ_pos hη le_rfl (Nat.succ_pos n)
      have h4Cz : 4 * C * |z| ≤ 1 / 4 := by
        calc 4 * C * |z| ≤ 4 * C * r := by gcongr
          _ = 1 / 4 := h4Cr
      calc ((n + 1 : ℕ) : ℝ) * |bCoeff J' k μ (n + 1)| * |z| ^ n
          ≤ ((n + 1 : ℕ) : ℝ) * (4 * C) ^ n * |z| ^ n := by gcongr
        _ = ((n + 1 : ℕ) : ℝ) * (4 * C * |z|) ^ n := by rw [mul_pow]; ring
        _ ≤ ((n + 1 : ℕ) : ℝ) * (1 / 4) ^ n := by gcongr
  -- HasDerivAt for F(z) on (-r0, r0) with r0 = 1/(8C)
  have hF_der : ∀ z : ℝ, |z| < 1 / (8 * C) →
      HasDerivAt (waveSeries J' k μ) (waveSeriesDeriv J' k μ z) z := by
    intro z hz
    set ρ := (|z| + 1 / (8 * C)) / 2
    have hρ_lt : ρ < 1 / (8 * C) := by dsimp [ρ]; linarith
    have hz_lt_ρ : |z| < ρ := by dsimp [ρ]; linarith
    have hρ_pos : 0 < ρ := (abs_nonneg z).trans_lt hz_lt_ρ
    have h4Cρ_lt : 4 * C * ρ < 1 := by
      have : 4 * C * ρ < 4 * C * (1 / (8 * C)) := by gcongr
      have h1 : 4 * C * (1 / (8 * C)) = 1 / 2 := by field_simp [hC.ne']; norm_num
      linarith
    have hu_sum : Summable (fun n : ℕ => (n : ℝ) * (4 * C) ^ (n - 1) * ρ ^ (n - 1)) := by
      have h1 : Summable (fun n : ℕ => (n : ℝ) * (4 * C * ρ) ^ n) :=
        (summable_pow_mul_geometric_of_norm_lt_one (r := 4 * C * ρ) 1
          (by rw [Real.norm_of_nonneg (by positivity)]; exact h4Cρ_lt)).congr fun n => by simp
      have h2 : Summable (fun n : ℕ => (4 * C * ρ) ^ n) :=
        summable_geometric_of_lt_one (by positivity) h4Cρ_lt
      exact (summable_nat_add_iff 1).mp ((h1.add h2).congr fun n => by
        rw [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right, mul_pow]; ring)
    exact hasDerivAt_tsum_of_isPreconnected
      (g := fun n x => bCoeff J' k μ n * x ^ n)
      (g' := fun n x => (n : ℝ) * bCoeff J' k μ n * x ^ (n - 1))
      (t := Metric.ball (0 : ℝ) ρ) (y₀ := 0) (y := z)
      hu_sum Metric.isOpen_ball (convex_ball 0 ρ).isPreconnected
      (fun n x _ => ((hasDerivAt_pow n x).const_mul (bCoeff J' k μ n)).congr_deriv (by ring))
      (fun n x hx => by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
        cases n with
        | zero => simp
        | succ n =>
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
          have hbn : |bCoeff J' k μ (n + 1)| ≤ (4 * C) ^ n := by
            simpa [C] using abs_bCoeff_le_pow hJ'0.le hk hμ_pos hη le_rfl (Nat.succ_pos n)
          calc ((n + 1 : ℕ) : ℝ) * |bCoeff J' k μ (n + 1)| * |x| ^ n
              ≤ ((n + 1 : ℕ) : ℝ) * (4 * C) ^ n * ρ ^ n := by gcongr
            _ = ((n + 1 : ℕ) : ℝ) * (4 * C) ^ n * ρ ^ n := rfl)
      (by rw [Metric.mem_ball, dist_zero_right]; exact hρ_pos)
      (summable_waveSeries hJ'0.le hk hμ_pos hη le_rfl (by simp; positivity))
      (by rwa [Metric.mem_ball, dist_zero_right])
  -- Bound |F(z) - z| ≤ (1/3) z for 0 < z ≤ r
  have hF_pos : ∀ z : ℝ, 0 < z → z ≤ r → 0 < waveSeries J' k μ z := by
    intro z hz0 hzr
    have hs := hsum_F z (by rwa [abs_of_pos hz0])
    have hsplit : waveSeries J' k μ z = z + ∑' n : ℕ, bCoeff J' k μ (n + 2) * z ^ (n + 2) := by
      unfold waveSeries
      rw [hs.tsum_eq_zero_add]
      have hs1 := (summable_nat_add_iff 1).mpr hs
      rw [hs1.tsum_eq_zero_add]
      simp [add_assoc]
    rw [hsplit]
    have htail_sum : Summable (fun n : ℕ => z * (1 / 4 : ℝ) ^ (n + 1)) :=
      ((summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (z * (1 / 4))).congr fun n => by rw [pow_succ']; ring
    have htail_val : ∑' n : ℕ, z * (1 / 4 : ℝ) ^ (n + 1) = z / 3 := by
      have : (fun n : ℕ => z * (1 / 4 : ℝ) ^ (n + 1)) = fun n => (z / 4) * (1 / 4 : ℝ) ^ n := by
        ext n; rw [pow_succ']; ring
      rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    have htail_term : ∀ n : ℕ,
        ‖bCoeff J' k μ (n + 2) * z ^ (n + 2)‖ ≤ z * (1 / 4 : ℝ) ^ (n + 1) := by
      intro n
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0]
      have hbn : |bCoeff J' k μ (n + 2)| ≤ (4 * C) ^ (n + 1) := by
        simpa [C] using abs_bCoeff_le_pow hJ'0.le hk hμ_pos hη le_rfl (by omega : 1 ≤ n + 2)
      have h4Cz : 4 * C * z ≤ 1 / 4 := by nlinarith
      calc |bCoeff J' k μ (n + 2)| * z ^ (n + 2)
          ≤ (4 * C) ^ (n + 1) * z ^ (n + 2) := by gcongr
        _ = z * (4 * C * z) ^ (n + 1) := by rw [mul_pow, pow_succ']; ring
        _ ≤ z * (1 / 4) ^ (n + 1) := by gcongr
    have htail_le : |∑' n : ℕ, bCoeff J' k μ (n + 2) * z ^ (n + 2)| ≤ z / 3 := by
      rw [← htail_val]
      have h1 : ‖∑' n : ℕ, bCoeff J' k μ (n + 2) * z ^ (n + 2)‖ ≤
          ∑' n : ℕ, ‖bCoeff J' k μ (n + 2) * z ^ (n + 2)‖ :=
        norm_tsum_le_tsum_norm (htail_sum.of_norm_bounded htail_term).norm
      have h2 := Summable.tsum_le_tsum htail_term
        ((summable_nat_add_iff 2).mpr hs).norm htail_sum
      exact h1.trans h2
    linarith [neg_abs_le (∑' n : ℕ, bCoeff J' k μ (n + 2) * z ^ (n + 2))]
  -- Bound |F'(z) - 1| ≤ 8/9 for 0 < z ≤ r, hence F'(z) > 0
  have hF'_pos : ∀ z : ℝ, 0 < z → z ≤ r → 0 < waveSeriesDeriv J' k μ z := by
    intro z hz0 hzr
    have hs := hsum_F' z (by rwa [abs_of_pos hz0])
    have hsplit : waveSeriesDeriv J' k μ z =
        1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * bCoeff J' k μ (n + 2) * z ^ (n + 1) := by
      unfold waveSeriesDeriv
      rw [hs.tsum_eq_zero_add]
      have hs1 := (summable_nat_add_iff 1).mpr hs
      rw [hs1.tsum_eq_zero_add]
      simp [add_assoc]
    rw [hsplit]
    have htail_sum : Summable (fun n : ℕ => ((n + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (n + 1)) := by
      have h1 : Summable (fun n : ℕ => (n : ℝ) * (1 / 4 : ℝ) ^ n) :=
        (summable_pow_mul_geometric_of_norm_lt_one (r := (1 / 4 : ℝ)) 1
          (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)).congr fun n => by simp
      have h2 : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      exact ((h1.mul_left (1 / 4)).add (h2.mul_left (1 / 2))).congr fun n => by
        push_cast; rw [pow_succ']; ring
    have htail_val : ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (n + 1) = 7 / 9 := by
      have hgeom : ∑' n : ℕ, (1 / 4 : ℝ) ^ n = 4 / 3 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      have hsum_n : ∑' n : ℕ, (n : ℝ) * (1 / 4 : ℝ) ^ n = 4 / 9 := by
        have h := tsum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)
        norm_num at h
        exact h
      have h1 : Summable (fun n : ℕ => (n : ℝ) * (1 / 4 : ℝ) ^ n) :=
        (summable_pow_mul_geometric_of_norm_lt_one (r := (1 / 4 : ℝ)) 1
          (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)).congr fun n => by simp
      have h2 : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have hrew : (fun n : ℕ => ((n + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (n + 1)) =
          fun n : ℕ => (1 / 4) * ((n : ℝ) * (1 / 4 : ℝ) ^ n) + (1 / 2) * (1 / 4 : ℝ) ^ n := by
        ext n; push_cast; rw [pow_succ']; ring
      rw [hrew, Summable.tsum_add (h1.mul_left _) (h2.mul_left _), tsum_mul_left, tsum_mul_left, hsum_n, hgeom]
      norm_num
    have hterm_le : ∀ n : ℕ,
        ‖((n + 2 : ℕ) : ℝ) * bCoeff J' k μ (n + 2) * z ^ (n + 1)‖ ≤
          ((n + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (n + 1) := by
      intro n
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos hz0, abs_of_nonneg (Nat.cast_nonneg _)]
      have hbn : |bCoeff J' k μ (n + 2)| ≤ (4 * C) ^ (n + 1) := by
        simpa [C] using abs_bCoeff_le_pow hJ'0.le hk hμ_pos hη le_rfl (by omega : 1 ≤ n + 2)
      have h4Cz : 4 * C * z ≤ 1 / 4 := by nlinarith
      calc ((n + 2 : ℕ) : ℝ) * |bCoeff J' k μ (n + 2)| * z ^ (n + 1)
          ≤ ((n + 2 : ℕ) : ℝ) * (4 * C) ^ (n + 1) * z ^ (n + 1) := by gcongr
        _ = ((n + 2 : ℕ) : ℝ) * (4 * C * z) ^ (n + 1) := by rw [mul_pow]; ring
        _ ≤ ((n + 2 : ℕ) : ℝ) * (1 / 4) ^ (n + 1) := by gcongr
    have htail_le : |∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * bCoeff J' k μ (n + 2) * z ^ (n + 1)| ≤ 7 / 9 := by
      rw [← htail_val]
      have h1 : ‖∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * bCoeff J' k μ (n + 2) * z ^ (n + 1)‖ ≤
          ∑' n : ℕ, ‖((n + 2 : ℕ) : ℝ) * bCoeff J' k μ (n + 2) * z ^ (n + 1)‖ :=
        norm_tsum_le_tsum_norm (htail_sum.of_norm_bounded hterm_le).norm
      have h2 := Summable.tsum_le_tsum hterm_le
        ((summable_nat_add_iff 2).mpr hs).norm htail_sum
      exact h1.trans h2
    linarith [neg_abs_le (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * bCoeff J' k μ (n + 2) * z ^ (n + 1))]
  -- Now prove the exact package for f(ξ) = waveSeries J' k μ (r * exp (μ * ξ))
  refine ⟨r, hr_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ hξ
    exact hF_pos _ (mul_pos hr_pos (Real.exp_pos _)) (by
      have := hzr_le ξ hξ; rwa [abs_of_pos (mul_pos hr_pos (Real.exp_pos _))] at this)
  · intro ξ hξ
    set z := r * Real.exp (μ * ξ)
    have hz_pos : 0 < z := mul_pos hr_pos (Real.exp_pos _)
    have hz_le : z ≤ r := by have := hzr_le ξ hξ; rwa [abs_of_pos hz_pos] at this
    have hz_lt : |z| < 1 / (8 * C) := by
      rw [abs_of_pos hz_pos]
      have : r < 1 / (8 * C) := by dsimp [r]; apply div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
      linarith
    have hlin : HasDerivAt (fun x : ℝ => r * Real.exp (μ * x)) (μ * z) ξ :=
      (((hasDerivAt_id ξ).const_mul μ).exp.const_mul r).congr_deriv (by dsimp [z]; ring)
    have hcomp := (hF_der z hz_lt).comp ξ hlin
    have hder_eq : deriv (fun x => waveSeries J' k μ (r * Real.exp (μ * x))) ξ =
        waveSeriesDeriv J' k μ z * (μ * z) := hcomp.deriv
    rw [hder_eq]
    exact mul_pos (hF'_pos z hz_pos hz_le) (mul_pos hμ_pos hz_pos)
  · -- f(ξ) → 0 as ξ → -∞ since |F(z)| ≤ 2 z
    have hF_bd : ∀ z : ℝ, 0 < z → z ≤ r → |waveSeries J' k μ z| ≤ 2 * z := by
      intro z hz0 hzr
      have hs := hsum_F z (by rwa [abs_of_pos hz0])
      have hgeom : Summable (fun n : ℕ => z * (1 / 2 : ℝ) ^ n) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left z
      have hval : ∑' n : ℕ, z * (1 / 2 : ℝ) ^ n = 2 * z := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
      rw [← hval]
      unfold waveSeries
      rw [hs.tsum_eq_zero_add]; simp only [bCoeff_zero, zero_mul, zero_add]
      have hterm : ∀ n : ℕ, ‖bCoeff J' k μ (n + 1) * z ^ (n + 1)‖ ≤ z * (1 / 2 : ℝ) ^ n := by
        intro n
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0, pow_succ']
        have hbn : |bCoeff J' k μ (n + 1)| ≤ (4 * C) ^ n := by
          simpa [C] using abs_bCoeff_le_pow hJ'0.le hk hμ_pos hη le_rfl (Nat.succ_pos n)
        have h4Cz : 4 * C * z ≤ 1 / 2 := by nlinarith
        calc |bCoeff J' k μ (n + 1)| * (z * z ^ n)
            ≤ (4 * C) ^ n * (z * z ^ n) := by gcongr
          _ = z * (4 * C * z) ^ n := by rw [mul_pow]; ring
          _ ≤ z * (1 / 2) ^ n := by gcongr
      have h1 : ‖∑' n : ℕ, bCoeff J' k μ (n + 1) * z ^ (n + 1)‖ ≤
          ∑' n : ℕ, ‖bCoeff J' k μ (n + 1) * z ^ (n + 1)‖ :=
        norm_tsum_le_tsum_norm (hgeom.of_norm_bounded hterm).norm
      have h2 := Summable.tsum_le_tsum hterm ((summable_nat_add_iff 1).mpr hs).norm hgeom
      exact h1.trans h2
    have hz_bot : Tendsto (fun ξ : ℝ => 2 * (r * Real.exp (μ * ξ))) atBot (𝓝 0) := by
      have hmul : Tendsto (fun ξ : ℝ => μ * ξ) atBot atBot :=
        Tendsto.const_mul_atBot hμ_pos tendsto_id
      have h1 := (Real.tendsto_exp_atBot.comp hmul).const_mul (2 * r)
      simpa [Function.comp] using h1.congr fun ξ => by dsimp [Function.comp]; ring
    refine squeeze_zero_norm' ?_ hz_bot
    filter_upwards [eventually_le_atBot (0 : ℝ)] with ξ hξ
    have hz_pos : 0 < r * Real.exp (μ * ξ) := mul_pos hr_pos (Real.exp_pos _)
    have hz_le : r * Real.exp (μ * ξ) ≤ r := by
      have := hzr_le ξ hξ; rwa [abs_of_pos hz_pos] at this
    exact hF_bd _ hz_pos hz_le
  · intro ξ hξ
    set z := r * Real.exp (μ * ξ)
    have hz_pos : 0 < z := mul_pos hr_pos (Real.exp_pos _)
    have hz_lt : |z| < 1 / (8 * C) := by
      rw [abs_of_pos hz_pos]
      have hz_le : z ≤ r := by have := hzr_le ξ hξ; rwa [abs_of_pos hz_pos] at this
      have : r < 1 / (8 * C) := by dsimp [r]; apply div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
      linarith
    have hlin : HasDerivAt (fun x : ℝ => r * Real.exp (μ * x)) (μ * z) ξ :=
      (((hasDerivAt_id ξ).const_mul μ).exp.const_mul r).congr_deriv (by dsimp [z]; ring)
    have hcomp : HasDerivAt (fun x : ℝ => waveSeries J' k μ (r * Real.exp (μ * x)))
        (waveSeriesDeriv J' k μ z * (μ * z)) ξ :=
      HasDerivAt.comp (h₂ := waveSeries J' k μ) (h := fun x : ℝ => r * Real.exp (μ * x))
        ξ (hF_der z hz_lt) hlin
    exact hcomp.deriv ▸ hcomp
  · -- Exact Cauchy-product verification of equation (T)
    intro ξ hξ
    set z := r * Real.exp (μ * ξ)
    have hz_pos : 0 < z := mul_pos hr_pos (Real.exp_pos _)
    have hz_le : z ≤ r := by have := hzr_le ξ hξ; rwa [abs_of_pos hz_pos] at this
    have hz_lt : |z| < 1 / (8 * C) := by
      rw [abs_of_pos hz_pos]
      have : r < 1 / (8 * C) := by dsimp [r]; apply div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
      linarith
    have hlin : HasDerivAt (fun x : ℝ => r * Real.exp (μ * x)) (μ * z) ξ :=
      (((hasDerivAt_id ξ).const_mul μ).exp.const_mul r).congr_deriv (by dsimp [z]; ring)
    have hcomp : HasDerivAt (fun x : ℝ => waveSeries J' k μ (r * Real.exp (μ * x)))
        (waveSeriesDeriv J' k μ z * (μ * z)) ξ :=
      HasDerivAt.comp (h₂ := waveSeries J' k μ) (h := fun x : ℝ => r * Real.exp (μ * x))
        ξ (hF_der z hz_lt) hlin
    have hder_eq : deriv (fun x : ℝ => waveSeries J' k μ (r * Real.exp (μ * x))) ξ =
        waveSeriesDeriv J' k μ z * (μ * z) := hcomp.deriv
    rw [hder_eq]
    -- Write f(ξ - 1) = ∑' n, b_n e^{-n μ} z^n
    have hz_m1 : r * Real.exp (μ * (ξ - 1)) = Real.exp (-μ) * z := by
      dsimp [z]; rw [show μ * (ξ - 1) = -μ + μ * ξ by ring, Real.exp_add]; ring
    have hs_f := hsum_F z (by rwa [abs_of_pos hz_pos])
    have hs_fm1 : Summable (fun n : ℕ => bCoeff J' k μ n * (Real.exp (-μ) * z) ^ n) :=
      hsum_F (Real.exp (-μ) * z) (by
        rw [abs_of_pos (mul_pos (Real.exp_pos _) hz_pos)]
        have h1 : Real.exp (-μ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith : -μ ≤ 0)
        calc Real.exp (-μ) * z ≤ 1 * z := mul_le_mul_of_nonneg_right h1 hz_pos.le
          _ = z := one_mul z
          _ ≤ r := hz_le)
    have hs_d : Summable (fun n : ℕ => bCoeff J' k μ n * hSeq μ n * z ^ n) := by
      refine (hs_f.sub hs_fm1).congr fun n => ?_
      have he : Real.exp (-μ) ^ n = Real.exp (-(n : ℝ) * μ) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      unfold hSeq
      rw [mul_pow (Real.exp (-μ)) z n, he]
      ring
    have hs_q : Summable (fun n : ℕ => bCoeff J' k μ n * (1 - k * hSeq μ n) * z ^ n) := by
      refine (hs_f.sub (hs_d.mul_left k)).congr fun n => by ring
    have hs_f_norm : Summable (fun n : ℕ => ‖bCoeff J' k μ n * z ^ n‖) := hs_f.norm
    have hs_d_norm : Summable (fun n : ℕ => ‖bCoeff J' k μ n * hSeq μ n * z ^ n‖) := hs_d.norm
    have hs_q_norm : Summable (fun n : ℕ => ‖bCoeff J' k μ n * (1 - k * hSeq μ n) * z ^ n‖) := hs_q.norm
    have hq_eq : (1 - k) * waveSeries J' k μ z + k * waveSeries J' k μ (r * Real.exp (μ * (ξ - 1))) =
        ∑' n : ℕ, bCoeff J' k μ n * (1 - k * hSeq μ n) * z ^ n := by
      rw [hz_m1]; unfold waveSeries
      rw [← tsum_mul_left, ← tsum_mul_left,
        ← Summable.tsum_add (hs_f.mul_left (1 - k)) (hs_fm1.mul_left k)]
      congr 1; ext n
      have he : Real.exp (-μ) ^ n = Real.exp (-(n : ℝ) * μ) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      unfold hSeq; rw [mul_pow (Real.exp (-μ)) z n, he]; ring
    have hd_eq : waveSeries J' k μ z - waveSeries J' k μ (r * Real.exp (μ * (ξ - 1))) =
        ∑' n : ℕ, bCoeff J' k μ n * hSeq μ n * z ^ n := by
      rw [hz_m1]; unfold waveSeries
      rw [← Summable.tsum_sub hs_f hs_fm1]
      congr 1; ext n
      have he : Real.exp (-μ) ^ n = Real.exp (-(n : ℝ) * μ) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      unfold hSeq; rw [mul_pow (Real.exp (-μ)) z n, he]; ring
    -- Cauchy product of q and d
    have hcauchy : (∑' n : ℕ, bCoeff J' k μ n * (1 - k * hSeq μ n) * z ^ n) *
        (∑' n : ℕ, bCoeff J' k μ n * hSeq μ n * z ^ n) =
        ∑' n : ℕ, (∑ a ∈ Finset.range (n + 1),
          bCoeff J' k μ a * (1 - k * hSeq μ a) * bCoeff J' k μ (n - a) * hSeq μ (n - a)) * z ^ n := by
      rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hs_q_norm hs_d_norm]
      congr 1; ext n
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro a ha
      have ha_le : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hpow : z ^ a * z ^ (n - a) = z ^ n := by rw [← pow_add]; congr 1; omega
      calc bCoeff J' k μ a * (1 - k * hSeq μ a) * z ^ a *
            (bCoeff J' k μ (n - a) * hSeq μ (n - a) * z ^ (n - a))
          = bCoeff J' k μ a * (1 - k * hSeq μ a) * bCoeff J' k μ (n - a) * hSeq μ (n - a) *
            (z ^ a * z ^ (n - a)) := by ring
        _ = _ := by rw [hpow]
    -- LHS = ∑' n, S * n * μ * b_n * z^n
    have hlhs_eq : S * (waveSeriesDeriv J' k μ z * (μ * z)) =
        ∑' n : ℕ, (S * ((n : ℝ) * μ) * bCoeff J' k μ n) * z ^ n := by
      unfold waveSeriesDeriv
      rw [mul_comm (∑' n : ℕ, (n : ℝ) * bCoeff J' k μ n * z ^ (n - 1)) _, ← mul_assoc]
      rw [← tsum_mul_left]
      congr 1; ext n
      cases n with
      | zero => simp
      | succ n => simp [pow_succ']; ring
    have hs_lhs : Summable (fun n : ℕ => (S * ((n : ℝ) * μ) * bCoeff J' k μ n) * z ^ n) := by
      refine ((hsum_F' z (by rwa [abs_of_pos hz_pos])).mul_left (S * μ * z)).congr fun n => ?_
      cases n with
      | zero => simp
      | succ n => simp [pow_succ']; ring
    have hs_prod : Summable (fun n : ℕ => (∑ a ∈ Finset.range (n + 1),
        bCoeff J' k μ a * (1 - k * hSeq μ a) * bCoeff J' k μ (n - a) * hSeq μ (n - a)) * z ^ n) := by
      have hgeom : Summable (fun n : ℕ => ((1 + k) * (n + 1 : ℝ) * (1 / 4 : ℝ) ^ (n - 2)) * z ^ 2) := by
        have h1 : Summable (fun n : ℕ => (n : ℝ) * (1 / 4 : ℝ) ^ n) :=
          (summable_pow_mul_geometric_of_norm_lt_one (r := (1 / 4 : ℝ)) 1
            (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)).congr fun n => by simp
        have h2 : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        refine (summable_nat_add_iff 2).mp ?_
        exact (((h1.add (h2.mul_left 3)).mul_left ((1 + k) * z ^ 2))).congr fun n => by
          push_cast; simp; ring
      refine hgeom.of_norm_bounded ?_
      intro n
      cases n with
      | zero => simp; positivity
      | succ n =>
        cases n with
        | zero => simp [Finset.sum_range_succ]; positivity
        | succ m =>
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz_pos]
          have hsum_le : |∑ a ∈ Finset.range (m + 3),
              bCoeff J' k μ a * (1 - k * hSeq μ a) * bCoeff J' k μ (m + 2 - a) * hSeq μ (m + 2 - a)| ≤
              (1 + k) * (m + 3 : ℝ) * (4 * C) ^ m := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ a ∈ Finset.range (m + 3),
                  |bCoeff J' k μ a * (1 - k * hSeq μ a) * bCoeff J' k μ (m + 2 - a) * hSeq μ (m + 2 - a)|
                ≤ ∑ _a ∈ Finset.range (m + 3), (1 + k) * (4 * C) ^ m := by
                  refine Finset.sum_le_sum fun a ha => ?_
                  have ha_le : a ≤ m + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
                  by_cases ha0 : a = 0
                  · subst ha0; simp; positivity
                  · by_cases ham : a = m + 2
                    · subst ham; simp [hSeq_zero]; positivity
                    · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
                      have hc1 : 1 ≤ m + 2 - a := by omega
                      have hba : |bCoeff J' k μ a| ≤ (4 * C) ^ (a - 1) := by
                        simpa [C] using abs_bCoeff_le_pow hJ'0.le hk hμ_pos hη le_rfl ha1
                      have hbc : |bCoeff J' k μ (m + 2 - a)| ≤ (4 * C) ^ (m + 2 - a - 1) := by
                        simpa [C] using abs_bCoeff_le_pow hJ'0.le hk hμ_pos hη le_rfl hc1
                      have hkh : |1 - k * hSeq μ a| ≤ 1 + k := by
                        have h0 := hSeq_nonneg hμ_pos a
                        have h1 := (hSeq_lt_one μ a).le
                        rw [abs_le]; constructor <;> nlinarith
                      have hhc : |hSeq μ (m + 2 - a)| ≤ 1 := by
                        rw [abs_of_nonneg (hSeq_nonneg hμ_pos _)]; exact (hSeq_lt_one μ _).le
                      rw [abs_mul, abs_mul, abs_mul]
                      have hpow : (4 * C) ^ (a - 1) * (4 * C) ^ (m + 2 - a - 1) = (4 * C) ^ m := by
                        rw [← pow_add]; congr 1; omega
                      calc |bCoeff J' k μ a| * |1 - k * hSeq μ a| *
                            |bCoeff J' k μ (m + 2 - a)| * |hSeq μ (m + 2 - a)|
                          ≤ (4 * C) ^ (a - 1) * (1 + k) * (4 * C) ^ (m + 2 - a - 1) * 1 := by gcongr
                        _ = (1 + k) * ((4 * C) ^ (a - 1) * (4 * C) ^ (m + 2 - a - 1)) := by ring
                        _ = (1 + k) * (4 * C) ^ m := by rw [hpow]
              _ = (1 + k) * (m + 3 : ℝ) * (4 * C) ^ m := by
                  simp [Finset.sum_const, Finset.card_range]; push_cast; ring
          have h4Cz : 4 * C * z ≤ 1 / 4 := by nlinarith
          calc |∑ a ∈ Finset.range (m + 3),
                bCoeff J' k μ a * (1 - k * hSeq μ a) * bCoeff J' k μ (m + 2 - a) * hSeq μ (m + 2 - a)| *
                z ^ (m + 2)
              ≤ (1 + k) * (m + 3 : ℝ) * (4 * C) ^ m * z ^ (m + 2) := by gcongr
            _ = (1 + k) * (m + 3 : ℝ) * (4 * C * z) ^ m * z ^ 2 := by
                rw [mul_pow, show z ^ (m + 2) = z ^ m * z ^ 2 by rw [← pow_add]]; ring
            _ ≤ (1 + k) * (m + 3 : ℝ) * (1 / 4) ^ m * z ^ 2 := by gcongr
            _ = (1 + k) * (((m + 2 : ℕ) : ℝ) + 1) * (1 / 4 : ℝ) ^ (m + 2 - 2) * z ^ 2 := by
                have hsub : m + 2 - 2 = m := by omega
                rw [hsub]; push_cast; ring
    rw [hq_eq, hd_eq, hlhs_eq]
    have hrhs_eq : (1 - J' * ∑' n : ℕ, bCoeff J' k μ n * (1 - k * hSeq μ n) * z ^ n) *
        ∑' n : ℕ, bCoeff J' k μ n * hSeq μ n * z ^ n =
        ∑' n : ℕ, (bCoeff J' k μ n * hSeq μ n - J' * ∑ a ∈ Finset.range (n + 1),
          bCoeff J' k μ a * (1 - k * hSeq μ a) * bCoeff J' k μ (n - a) * hSeq μ (n - a)) * z ^ n := by
      rw [sub_mul, one_mul, mul_assoc, hcauchy, ← tsum_mul_left,
        ← Summable.tsum_sub hs_d (hs_prod.mul_left J')]
      congr 1; ext n; ring
    rw [hrhs_eq]
    -- Term-by-term equality using the recurrence for bCoeff!
    congr 1; ext n
    congr 1
    match n with
    | 0 => simp
    | 1 =>
      simp only [Nat.cast_one, one_mul, bCoeff_one, mul_one, Finset.sum_range_succ,
        Finset.sum_range_zero, bCoeff_zero, zero_mul, hSeq_zero, mul_zero, add_zero, zero_add,
        Nat.sub_self, hμ_eq]
      ring
    | m + 2 =>
      have hsub_eq : S * (((m + 2 : ℕ) : ℝ) * μ) * bCoeff J' k μ (m + 2) -
          bCoeff J' k μ (m + 2) * hSeq μ (m + 2) =
          (((m + 2 : ℕ) : ℝ) * hSeq μ 1 - hSeq μ (m + 2)) * bCoeff J' k μ (m + 2) := by
        rw [← S_mul_n_mu_sub hμ_eq (m + 2)]; ring
      have hrec := bCoeff_succ_succ J' k μ m
      have hden_ne : ((m + 2 : ℕ) : ℝ) * hSeq μ 1 - hSeq μ (m + 2) ≠ 0 :=
        (hSeq_denom_pos hμ_pos (by omega)).ne'
      have hmul : (((m + 2 : ℕ) : ℝ) * hSeq μ 1 - hSeq μ (m + 2)) * bCoeff J' k μ (m + 2) =
          J' * ∑ a ∈ Finset.Ico 1 (m + 2),
            (k * hSeq μ a - 1) * bCoeff J' k μ a * bCoeff J' k μ (m + 2 - a) * hSeq μ (m + 2 - a) := by
        rw [hrec]; field_simp [hden_ne]
      have hsum_eq : (∑ a ∈ Finset.range (m + 2 + 1),
          bCoeff J' k μ a * (1 - k * hSeq μ a) * bCoeff J' k μ (m + 2 - a) * hSeq μ (m + 2 - a)) =
          ∑ a ∈ Finset.Ico 1 (m + 2),
            bCoeff J' k μ a * (1 - k * hSeq μ a) * bCoeff J' k μ (m + 2 - a) * hSeq μ (m + 2 - a) := by
        rw [Finset.sum_range_succ, Nat.sub_self, hSeq_zero, mul_zero, add_zero]
        rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < m + 2)]
        simp
      rw [hsum_eq]
      have hneg : -(∑ a ∈ Finset.Ico 1 (m + 2),
          bCoeff J' k μ a * (1 - k * hSeq μ a) * bCoeff J' k μ (m + 2 - a) * hSeq μ (m + 2 - a)) =
          ∑ a ∈ Finset.Ico 1 (m + 2),
            (k * hSeq μ a - 1) * bCoeff J' k μ a * bCoeff J' k μ (m + 2 - a) * hSeq μ (m + 2 - a) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [← hneg] at hmul
      linarith

/-! ## 3. Continuation & qualitative arguments of Lemma 3 -/

/-- No first zero of `d(ξ) = f(ξ) - f(ξ - 1)` while `f < 1`. -/
theorem no_first_zero_d {J' k S T : ℝ} {f : ℝ → ℝ}
    (hJ'0 : 0 < J') (hJ'1 : J' < 1) (hk : 0 ≤ k) (hS : 0 < S)
    (hcont : ContinuousOn f (Iic T))
    (hder : ∀ ξ ≤ T, HasDerivAt f (deriv f ξ) ξ)
    (hode : ∀ ξ ≤ T, S * deriv f ξ =
      (1 - J' * ((1 - k) * f ξ + k * f (ξ - 1))) * (f ξ - f (ξ - 1)))
    (hf_lt1 : ∀ ξ ≤ T, f ξ < 1)
    (hf_pos : ∀ ξ ≤ 0, 0 < f ξ)
    (hd_pos_init : ∀ ξ ≤ 0, 0 < f ξ - f (ξ - 1)) :
    ∀ ξ ≤ T, 0 < f ξ - f (ξ - 1) ∧ 0 < deriv f ξ := by
  set d : ℝ → ℝ := fun ξ => f ξ - f (ξ - 1)
  have hstep : ∀ ξ ≤ T, 0 < d ξ := by
    by_contra h
    push Not at h
    set Z : Set ℝ := {ξ ∈ Icc 0 T | d ξ ≤ 0}
    have hZ_ne : Z.Nonempty := by
      obtain ⟨ξ, hξT, hξd⟩ := h
      have hξ0 : 0 ≤ ξ := by
        by_contra hlt; push Not at hlt; linarith [hd_pos_init ξ hlt.le]
      exact ⟨ξ, ⟨hξ0, hξT⟩, hξd⟩
    have hZ_bdd : BddBelow Z := ⟨0, fun ξ hξ => hξ.1.1⟩
    have hd_cont : ContinuousOn d (Icc 0 T) := by
      refine (hcont.mono (fun x (hx : x ∈ Icc 0 T) => hx.2)).sub ?_
      exact hcont.comp (continuous_id.sub (continuous_const (y := (1 : ℝ)))).continuousOn
        (fun x (hx : x ∈ Icc 0 T) => show x - 1 ≤ T by linarith [hx.2])
    have hZ_closed : IsClosed Z := by
      have : Z = Icc 0 T ∩ d ⁻¹' Iic 0 := by ext x; simp [Z]
      rw [this]
      exact hd_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    set ξ₀ := sInf Z
    have hξ₀_mem : ξ₀ ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
    have hξ₀_pos : 0 < ξ₀ := by
      by_contra hle; push Not at hle
      have : ξ₀ = 0 := le_antisymm hle hξ₀_mem.1.1
      rw [this] at hξ₀_mem
      linarith [hd_pos_init 0 le_rfl, hξ₀_mem.2]
    have hd_pos_before : ∀ τ < ξ₀, 0 < d τ := by
      intro τ hτ
      by_cases hτ0 : τ ≤ 0
      · exact hd_pos_init τ hτ0
      · push Not at hτ0
        by_contra hle; push Not at hle
        have hmem : τ ∈ Z := ⟨⟨hτ0.le, hτ.le.trans hξ₀_mem.1.2⟩, hle⟩
        linarith [csInf_le hZ_bdd hmem]
    have hf'_pos_before : ∀ τ < ξ₀, 0 < deriv f τ := by
      intro τ hτ
      have hτT : τ ≤ T := hτ.le.trans hξ₀_mem.1.2
      have hq : 0 < 1 - J' * ((1 - k) * f τ + k * f (τ - 1)) := by
        have h1 : (1 - k) * f τ + k * f (τ - 1) = f τ - k * d τ := by dsimp [d]; ring
        rw [h1]
        have hkd : 0 ≤ k * d τ := mul_nonneg hk (hd_pos_before τ hτ).le
        have := hf_lt1 τ hτT
        nlinarith
      have h := hode τ hτT
      have hprod : 0 < S * deriv f τ := by rw [h]; exact mul_pos hq (hd_pos_before τ hτ)
      exact pos_of_mul_pos_right hprod hS.le
    -- By strict monotonicity on [ξ₀ - 1, ξ₀], f(ξ₀ - 1) < f(ξ₀), contradicting d(ξ₀) ≤ 0!
    have hstrict : StrictMonoOn f (Icc (ξ₀ - 1) ξ₀) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (f' := deriv f)
        (convex_Icc (ξ₀ - 1) ξ₀) (hcont.mono (fun x hx => hx.2.trans hξ₀_mem.1.2))
        (fun x hx => (hder x ((interior_subset hx).2.trans hξ₀_mem.1.2)).hasDerivWithinAt)
        (fun x hx => hf'_pos_before x (by
          have hx' : x ∈ Ioo (ξ₀ - 1) ξ₀ := by simpa [interior_Icc] using hx
          exact hx'.2))
    have hlt : f (ξ₀ - 1) < f ξ₀ := hstrict ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    linarith [hξ₀_mem.2]
  intro ξ hξ
  refine ⟨hstep ξ hξ, ?_⟩
  have hq : 0 < 1 - J' * ((1 - k) * f ξ + k * f (ξ - 1)) := by
    have h1 : (1 - k) * f ξ + k * f (ξ - 1) = f ξ - k * d ξ := by dsimp [d]; ring
    rw [h1]
    have hkd : 0 ≤ k * d ξ := mul_nonneg hk (hstep ξ hξ).le
    have := hf_lt1 ξ hξ
    nlinarith
  have hprod : 0 < S * deriv f ξ := by rw [hode ξ hξ]; exact mul_pos hq (hstep ξ hξ)
  exact pos_of_mul_pos_right hprod hS.le

/-- Key contradiction from Lemma 3 (used both for `B` open and `1 - J' ∈ A`):
    if `f` solves (T) on `ℝ` with `f < L`, `d > 0`, `d → 0`, then `1 - J' * L < S`. -/
theorem no_supercritical_limit {J' k S L : ℝ} {f : ℝ → ℝ}
    (hJ'0 : 0 < J') (hk : 0 ≤ k) (hS : 0 < S)
    (hder : ∀ ξ, HasDerivAt f (deriv f ξ) ξ)
    (hode : ∀ ξ, S * deriv f ξ =
      (1 - J' * ((1 - k) * f ξ + k * f (ξ - 1))) * (f ξ - f (ξ - 1)))
    (hf_lt_L : ∀ ξ, f ξ < L)
    (hd_pos : ∀ ξ, 0 < f ξ - f (ξ - 1))
    (hd_top : Tendsto (fun ξ => f ξ - f (ξ - 1)) atTop (𝓝 0)) :
    1 - J' * L < S := by
  by_contra hge
  push Not at hge
  set d : ℝ → ℝ := fun ξ => f ξ - f (ξ - 1)
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun ξ => (hder ξ).continuousAt
  have hd_cont : Continuous d := hf_cont.sub (hf_cont.comp (continuous_id.sub continuous_const))
  have hderiv_cont : Continuous (deriv f) := by
    have hfun : deriv f = fun ξ =>
        ((1 - J' * ((1 - k) * f ξ + k * f (ξ - 1))) * d ξ) / S := by
      ext ξ; rw [eq_div_iff hS.ne', mul_comm]; exact hode ξ
    rw [hfun]
    exact ((continuous_const.sub (continuous_const.mul
      ((continuous_const.mul hf_cont).add
        (continuous_const.mul (hf_cont.comp (continuous_id.sub continuous_const)))))).mul hd_cont).div_const S
  -- q / S > 1 everywhere
  have hqS_gt1 : ∀ ξ, 1 < (1 - J' * ((1 - k) * f ξ + k * f (ξ - 1))) / S := by
    intro ξ
    rw [one_lt_div hS]
    have h1 : (1 - k) * f ξ + k * f (ξ - 1) = f ξ - k * d ξ := by dsimp [d]; ring
    rw [h1]
    have hkd : 0 ≤ k * d ξ := mul_nonneg hk (hd_pos ξ).le
    have := hf_lt_L ξ
    nlinarith
  -- m = min of d on [0, 1] is > 0
  obtain ⟨ξm, hξm_mem, hξm_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hd_cont.continuousOn
  set m := d ξm
  have hm_pos : 0 < m := hd_pos ξm
  -- Claim: d(ξ) > m / 2 for all ξ ≥ 0
  have hd_ge_half : ∀ ξ, 0 ≤ ξ → m / 2 < d ξ := by
    by_contra h
    push Not at h
    set Z : Set ℝ := {ξ | 1 ≤ ξ ∧ d ξ ≤ m / 2}
    have hZ_ne : Z.Nonempty := by
      obtain ⟨ξ, hξ0, hξle⟩ := h
      have hξ1 : 1 ≤ ξ := by
        by_contra hlt; push Not at hlt
        have hmin : m ≤ d ξ := hξm_min ⟨hξ0, hlt.le⟩
        linarith
      exact ⟨ξ, hξ1, hξle⟩
    have hZ_bdd : BddBelow Z := ⟨1, fun ξ hξ => hξ.1⟩
    have hZ_closed : IsClosed Z := isClosed_Ici.inter (isClosed_Iic.preimage hd_cont)
    set ξ₁ := sInf Z
    have hξ₁_mem : ξ₁ ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
    have hξ₁_gt1 : 1 < ξ₁ := by
      by_contra hle; push Not at hle
      have : ξ₁ = 1 := le_antisymm hle hξ₁_mem.1
      rw [this] at hξ₁_mem
      have hmin : m ≤ d 1 := hξm_min ⟨by norm_num, le_rfl⟩
      linarith [hξ₁_mem.2]
    have hd_gt_before : ∀ τ, 0 ≤ τ → τ < ξ₁ → m / 2 < d τ := by
      intro τ hτ0 hτ1
      by_cases h1 : τ ≤ 1
      · have hmin : m ≤ d τ := hξm_min ⟨hτ0, h1⟩
        linarith
      · push Not at h1
        by_contra hle; push Not at hle
        linarith [csInf_le hZ_bdd ⟨h1.le, hle⟩]
    -- d(ξ₁) = ∫_{ξ₁ - 1}^{ξ₁} (q / S) d > ∫_{ξ₁ - 1}^{ξ₁} (m / 2) = m / 2
    have hftc : d ξ₁ = ∫ τ in (ξ₁ - 1)..ξ₁, deriv f τ := by
      symm
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hder τ)
        (hderiv_cont.intervalIntegrable (μ := volume) _ _)
    have hd_ge_half_eq : d ξ₁ = m / 2 := by
      refine le_antisymm hξ₁_mem.2 ?_
      have hseq : Tendsto (fun n : ℕ => d (ξ₁ - 1 / ((n : ℝ) + 2))) atTop (𝓝 (d ξ₁)) := by
        have harg : Tendsto (fun n : ℕ => ξ₁ - 1 / ((n : ℝ) + 2)) atTop (𝓝 ξ₁) := by
          have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
              simp [Nat.cast_add, add_assoc]; norm_num
          simpa using tendsto_const_nhds.sub h0
        exact hd_cont.continuousAt.tendsto.comp harg
      exact ge_of_tendsto' hseq fun n => by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        have hle : 1 / ((n : ℝ) + 2) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        exact (hd_gt_before _ (by linarith) (by linarith)).le
    have hgt : m / 2 < ∫ τ in (ξ₁ - 1)..ξ₁, deriv f τ := by
      have h1 : m / 2 = ∫ _ in (ξ₁ - 1)..ξ₁, (m / 2) := by simp
      rw [h1]
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (by linarith : ξ₁ - 1 < ξ₁) continuousOn_const hderiv_cont.continuousOn ?_ ?_
      · intro τ hτ
        have hderiv_eq : deriv f τ = ((1 - J' * ((1 - k) * f τ + k * f (τ - 1))) / S) * d τ := by
          have := hode τ; rw [div_mul_eq_mul_div, eq_div_iff hS.ne']; linarith
        rw [hderiv_eq]
        have hge_d : m / 2 ≤ d τ := by
          by_cases heq : τ = ξ₁
          · rw [heq, hd_ge_half_eq]
          · exact (hd_gt_before τ (by linarith [hτ.1]) (lt_of_le_of_ne hτ.2 heq)).le
        have := (hqS_gt1 τ).le
        nlinarith
      · refine ⟨ξ₁ - 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
        have hderiv_eq : deriv f (ξ₁ - 1 / 2) =
            ((1 - J' * ((1 - k) * f (ξ₁ - 1 / 2) + k * f (ξ₁ - 1 / 2 - 1))) / S) *
              d (ξ₁ - 1 / 2) := by
          have := hode (ξ₁ - 1 / 2)
          rw [div_mul_eq_mul_div, eq_div_iff hS.ne']
          linarith
        rw [hderiv_eq]
        have hd_in : m / 2 < d (ξ₁ - 1 / 2) := hd_gt_before _ (by linarith) (by linarith)
        nlinarith [hqS_gt1 (ξ₁ - 1 / 2)]
    linarith [hξ₁_mem.2]
  have hlim_ge : m / 2 ≤ 0 := ge_of_tendsto hd_top (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with ξ hξ using (hd_ge_half ξ hξ).le)
  linarith

/-- Trapping estimate from Lemma 3:
    if `D ≤ lam * (D + η₁)` with `0 ≤ lam < 1`, then `D ≤ lam * η₁ / (1 - lam)`. -/
lemma trapping_estimate {D lam η₁ : ℝ} (hlam : lam < 1) (h : D ≤ lam * (D + η₁)) :
    D ≤ lam * η₁ / (1 - lam) := by
  rw [le_div_iff₀ (by linarith : 0 < 1 - lam)]
  linarith

/-- Connectedness step from Lemma 3:
    if `A` and `B` are disjoint, nonempty, relatively open subsets of `[a, b)`,
    with `a ∈ A`, then `[a, b) \ (A ∪ B)` is nonempty and does not contain `a`. -/
theorem connectedness_step {a b : ℝ} {A B : Set ℝ}
    (hA_sub : A ⊆ Ico a b) (hB_sub : B ⊆ Ico a b)
    (hdisj : Disjoint A B)
    (hA_open : IsOpen (Subtype.val ⁻¹' A : Set (Ico a b)))
    (hB_open : IsOpen (Subtype.val ⁻¹' B : Set (Ico a b)))
    (ha_mem : a ∈ A) (hB_ne : B.Nonempty) :
    ∃ S ∈ Ico a b, S ∉ A ∧ S ∉ B ∧ S ≠ a := by
  by_contra hall
  push Not at hall
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hA_open
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp hB_open
  have hcov : Ico a b ⊆ U ∪ V := by
    intro x hx
    by_cases hA : x ∈ A
    · left
      have : (⟨x, hx⟩ : Ico a b) ∈ Subtype.val ⁻¹' U := by rwa [hU_eq]
      exact this
    · by_cases hB : x ∈ B
      · right
        have : (⟨x, hx⟩ : Ico a b) ∈ Subtype.val ⁻¹' V := by rwa [hV_eq]
        exact this
      · exfalso; exact hA (hall x hx hA hB ▸ ha_mem)
  have hconn : IsConnected (Ico a b) := isConnected_Ico (by
    obtain ⟨x, hx⟩ := hB_ne; exact (hB_sub hx).1.trans_lt (hB_sub hx).2)
  have hAU : (Ico a b ∩ U).Nonempty := ⟨a, hA_sub ha_mem, by
    have : (⟨a, hA_sub ha_mem⟩ : Ico a b) ∈ Subtype.val ⁻¹' U := by rwa [hU_eq]
    exact this⟩
  have hBV : (Ico a b ∩ V).Nonempty := by
    obtain ⟨y, hy⟩ := hB_ne
    refine ⟨y, hB_sub hy, ?_⟩
    have : (⟨y, hB_sub hy⟩ : Ico a b) ∈ Subtype.val ⁻¹' V := by rwa [hV_eq]
    exact this
  obtain ⟨x, hx, hxU, hxV⟩ := hconn.isPreconnected U V hU_open hV_open hcov hAU hBV
  have hxA : x ∈ A := by
    have : (⟨x, hx⟩ : Ico a b) ∈ Subtype.val ⁻¹' A := by rw [← hU_eq]; exact hxU
    exact this
  have hxB : x ∈ B := by
    have : (⟨x, hx⟩ : Ico a b) ∈ Subtype.val ⁻¹' B := by rw [← hV_eq]; exact hxV
    exact this
  exact Set.disjoint_left.mp hdisj hxA hxB

/-- Quantitative upper bound on `μ` near `S = 1`:
    for `h = 1 - S ∈ (0, 1/4)`, if `S * μ = 1 - e^{-μ}` with `μ > 0`, then `μ < 3 * h`
    and `S * μ < 4 * h`. -/
lemma mu_lt_three_h {S μ : ℝ} (hS0 : 0 < S) (hμ_pos : 0 < μ)
    (hh_pos : 0 < 1 - S) (hh_lt : 1 - S < 1 / 4) (hμ_eq : S * μ = 1 - Real.exp (-μ)) :
    μ < 3 * (1 - S) := by
  set h := 1 - S
  have hS_eq : S = 1 - h := by dsimp [h]; ring
  -- Lower bound: e^{-x} ≤ 1 - x + x^2/2 for x ≥ 0 (so 1 - e^{-x} ≥ x - x^2/2)
  -- At x = 3h: 1 - e^{-3h} ≤ ? Wait, we want φ(3h) = 1 - e^{-3h} - S*(3h) < 0!
  -- Using e^{-x} ≥ 1 - x + x^2/2 - x^3/6 for x ≥ 0!
  have hexp_ge : ∀ x : ℝ, 0 ≤ x → 1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
    intro x hx
    set ψ : ℝ → ℝ := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
    have hψ_der : ∀ t : ℝ, HasDerivAt ψ (-Real.exp (-t) + 1 - t + t ^ 2 / 2) t := fun t => by
      unfold ψ
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-t) * (-1)) t :=
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      have h2 : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2 - t ^ 3 / 6) (-1 + t - t ^ 2 / 2) t := by
        have hp2 := ((hasDerivAt_pow 2 t).div_const 2)
        have hp3 := ((hasDerivAt_pow 3 t).div_const 6)
        exact (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add hp2).sub hp3
          |>.congr_deriv (by ring)
      exact (h1.sub h2).congr_deriv (by ring)
    have hψ1_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ -Real.exp (-t) + 1 - t + t ^ 2 / 2 := by
      intro t ht
      set ψ1 : ℝ → ℝ := fun s => -Real.exp (-s) + 1 - s + s ^ 2 / 2
      have hψ1_der : ∀ s : ℝ, HasDerivAt ψ1 (Real.exp (-s) - 1 + s) s := fun s => by
        unfold ψ1
        have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-s) * (-1)) s :=
          (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
        have hp2 := (hasDerivAt_pow 2 s).div_const 2
        exact (((h1.neg.add_const 1).sub (hasDerivAt_id s)).add hp2).congr_deriv (by ring)
      have hmono : MonotoneOn ψ1 (Ici 0) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => Real.exp (-s) - 1 + s)
          (convex_Ici 0)
          (fun s _ => (hψ1_der s).continuousAt.continuousWithinAt)
          (fun s _ => (hψ1_der s).hasDerivWithinAt)
          (fun s _ => by linarith [Real.add_one_le_exp (-s)])
      have h0 : ψ1 0 = 0 := by simp [ψ1]
      exact h0 ▸ hmono (by simp : (0 : ℝ) ∈ Ici 0) ht ht
    have hmono : MonotoneOn ψ (Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => -Real.exp (-t) + 1 - t + t ^ 2 / 2)
        (convex_Ici 0)
        (fun t _ => (hψ_der t).continuousAt.continuousWithinAt)
        (fun t _ => (hψ_der t).hasDerivWithinAt)
        (fun t ht => hψ1_nn t (le_of_lt (by simpa [interior_Ici] using ht)))
    have h0 : ψ 0 = 0 := by simp [ψ]
    have := h0 ▸ hmono (by simp : (0 : ℝ) ∈ Ici 0) hx hx
    unfold ψ at this; linarith
  -- At x = 3h: S*(3h) = 3h - 3h^2, while 1 - e^{-3h} ≤ 3h - 9h^2/2 + 9h^3/2 < 3h - 3h^2 (since h < 1/3)
  have h3h_neg : 1 - Real.exp (-(3 * h)) < S * (3 * h) := by
    have := hexp_ge (3 * h) (by linarith)
    rw [hS_eq]
    nlinarith [sq_pos_of_pos hh_pos]
  -- If μ ≥ 3h, by strict concavity of φ(x) = 1 - e^{-x} - S*x with φ(0)=0 and φ(3h)<0, we get φ(μ)<0
  by_contra hge
  push Not at hge
  set φ : ℝ → ℝ := fun x => 1 - Real.exp (-x) - S * x
  have hφ_der : ∀ x : ℝ, HasDerivAt φ (Real.exp (-x) - S) x := fun x => by
    unfold φ
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    exact ((h1.const_sub 1).sub ((hasDerivAt_id x).const_mul S)).congr_deriv (by ring)
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hφ_der x).continuousAt
  have hd_anti : StrictAnti (fun x => Real.exp (-x) - S) := fun x y hxy => by
    linarith [Real.exp_lt_exp.mpr (neg_lt_neg hxy)]
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope φ (fun x => Real.exp (-x) - S)
    (by linarith : (0 : ℝ) < 3 * h) hφ_cont.continuousOn (fun x _ => hφ_der x)
  have hφ_0 : φ 0 = 0 := by simp [φ]
  have hφ_3h : φ (3 * h) < 0 := by unfold φ; linarith
  have hslope_neg : Real.exp (-ξ) - S < 0 := by
    rw [hξ_eq, hφ_0, sub_zero, sub_zero]
    exact div_neg_of_neg_of_pos hφ_3h (by linarith)
  have hd_3h_neg : Real.exp (-(3 * h)) - S < 0 := (hd_anti hξ.2).trans hslope_neg
  have hanti : AntitoneOn φ (Ici (3 * h)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => Real.exp (-x) - S)
      (convex_Ici (3 * h))
      (fun x _ => (hφ_der x).continuousAt.continuousWithinAt)
      (fun x _ => (hφ_der x).hasDerivWithinAt)
      (fun x hx => ((hd_anti (by simpa [interior_Ici] using hx)).trans hd_3h_neg).le)
  have hφ_μ : φ μ ≤ φ (3 * h) := hanti (by simp : 3 * h ∈ Ici (3 * h)) hge hge
  have hφ_μ0 : φ μ = 0 := by unfold φ; linarith
  linarith

/-- Barrier argument from Lemma 3 ("S near 1 is in B"):
    with `h = 1 - S ∈ (0, 1/8)` and `θ = 4 * h`, if `k * θ ≤ 1/2` and `f` solves (T)
    with `d/f → S μ < θ` at `-∞`, then `d(ξ) < θ * f(ξ)` everywhere! -/
theorem d_lt_theta_f {J' k S μ : ℝ} {f : ℝ → ℝ}
    (hJ'0 : 0 < J') (hk : 0 ≤ k) (hS0 : 0 < S) (hμ_pos : 0 < μ)
    (hh_pos : 0 < 1 - S) (hh_lt : 1 - S < 1 / 8)
    (hkθ : k * (4 * (1 - S)) ≤ 1 / 2)
    (hμ_eq : S * μ = hSeq μ 1)
    (hder : ∀ ξ, HasDerivAt f (deriv f ξ) ξ)
    (hode : ∀ ξ, S * deriv f ξ =
      (1 - J' * ((1 - k) * f ξ + k * f (ξ - 1))) * (f ξ - f (ξ - 1)))
    (hf_pos : ∀ ξ, 0 < f ξ)
    (hd_pos : ∀ ξ, 0 < f ξ - f (ξ - 1))
    (hinit : ∃ ξ₀, ∀ ξ ≤ ξ₀, f ξ - f (ξ - 1) < 4 * (1 - S) * f ξ) :
    ∀ ξ, f ξ - f (ξ - 1) < 4 * (1 - S) * f ξ := by
  set h := 1 - S
  set θ := 4 * h
  have hS_eq : S = 1 - h := by dsimp [h]; ring
  set d : ℝ → ℝ := fun ξ => f ξ - f (ξ - 1)
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun ξ => (hder ξ).continuousAt
  have hd_cont : Continuous d := hf_cont.sub (hf_cont.comp (continuous_id.sub continuous_const))
  -- Key inequality: 1 - exp(-θ/S) < θ for 0 < h < 1/8
  have hbarrier_ineq : 1 - Real.exp (-θ / S) < θ := by
    have hθ_pos : 0 < θ := by dsimp [θ]; linarith
    -- Suffices to show -θ/S > log(1 - θ), or equivalently exp(-θ/S) > 1 - θ
    -- Using exp(-x) ≥ 1 - x + x^2/2 - x^3/6 at x = θ/S = 4h/(1-h):
    -- 1 - θ/S + (θ/S)^2/2 - (θ/S)^3/6 > 1 - θ  <=>  θ - θ/S + θ^2/(2S^2) - θ^3/(6S^3) > 0
    -- Multiply by 6S^3: θ * (6 S^3 - 6 S^2 + 3 S θ - θ^2) > 0
    -- With S = 1 - h, θ = 4h: 6 S^2 (S - 1) + 3 S (4h) - 16 h^2 = h * (-6(1-h)^2 + 12(1-h) - 16h)
    -- = h * (6 - 16h - 6h^2) > 0 for h < 1/8!
    have hx_nn : 0 ≤ θ / S := div_nonneg hθ_pos.le hS0.le
    have hexp_ge : 1 - (θ / S) + (θ / S) ^ 2 / 2 - (θ / S) ^ 3 / 6 ≤ Real.exp (-(θ / S)) := by
      set x := θ / S
      set ψ : ℝ → ℝ := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
      have hψ_der : ∀ t : ℝ, HasDerivAt ψ (-Real.exp (-t) + 1 - t + t ^ 2 / 2) t := fun t => by
        unfold ψ
        have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-t) * (-1)) t :=
          (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
        have hp2 := (hasDerivAt_pow 2 t).div_const 2
        have hp3 := (hasDerivAt_pow 3 t).div_const 6
        have h2 : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2 - t ^ 3 / 6) (-1 + t - t ^ 2 / 2) t :=
          (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add hp2).sub hp3
            |>.congr_deriv (by ring)
        exact (h1.sub h2).congr_deriv (by ring)
      have hψ1_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ -Real.exp (-t) + 1 - t + t ^ 2 / 2 := by
        intro t ht
        set ψ1 : ℝ → ℝ := fun s => -Real.exp (-s) + 1 - s + s ^ 2 / 2
        have hψ1_der : ∀ s : ℝ, HasDerivAt ψ1 (Real.exp (-s) - 1 + s) s := fun s => by
          unfold ψ1
          have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-s) * (-1)) s :=
            (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
          have hp2 := (hasDerivAt_pow 2 s).div_const 2
          exact (((h1.neg.add_const 1).sub (hasDerivAt_id s)).add hp2).congr_deriv (by ring)
        have hmono : MonotoneOn ψ1 (Ici 0) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => Real.exp (-s) - 1 + s)
            (convex_Ici 0)
            (fun s _ => (hψ1_der s).continuousAt.continuousWithinAt)
            (fun s _ => (hψ1_der s).hasDerivWithinAt)
            (fun s _ => by linarith [Real.add_one_le_exp (-s)])
        have h0 : ψ1 0 = 0 := by simp [ψ1]
        exact h0 ▸ hmono (by simp : (0 : ℝ) ∈ Ici 0) ht ht
      have hmono : MonotoneOn ψ (Ici 0) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => -Real.exp (-t) + 1 - t + t ^ 2 / 2)
          (convex_Ici 0)
          (fun t _ => (hψ_der t).continuousAt.continuousWithinAt)
          (fun t _ => (hψ_der t).hasDerivWithinAt)
          (fun t ht => hψ1_nn t (le_of_lt (by simpa [interior_Ici] using ht)))
      have h0 : ψ 0 = 0 := by simp [ψ]
      have := h0 ▸ hmono (by simp : (0 : ℝ) ∈ Ici 0) hx_nn hx_nn
      unfold ψ at this; linarith
    have hpoly : 1 - θ < 1 - (θ / S) + (θ / S) ^ 2 / 2 - (θ / S) ^ 3 / 6 := by
      have hS_ne : S ≠ 0 := hS0.ne'
      have hdiff : (1 - (θ / S) + (θ / S) ^ 2 / 2 - (θ / S) ^ 3 / 6) - (1 - θ) =
          θ * h * (6 - 16 * h - 6 * h ^ 2) / (6 * S ^ 3) := by
        rw [hS_eq]; dsimp [θ]; field_simp [show (1 - h : ℝ) ≠ 0 by linarith]; ring
      have hpos : 0 < θ * h * (6 - 16 * h - 6 * h ^ 2) / (6 * S ^ 3) := by
        apply div_pos
        · apply mul_pos (mul_pos hθ_pos hh_pos)
          nlinarith [sq_nonneg h]
        · positivity
      linarith
    rw [neg_div]; linarith
  -- Now prove d(ξ) < θ * f(ξ) for all ξ by contradiction at first crossing ξ₁
  obtain ⟨ξ₀, hξ₀⟩ := hinit
  by_contra hbad
  push Not at hbad
  set Z : Set ℝ := {ξ | ξ₀ ≤ ξ ∧ θ * f ξ ≤ d ξ}
  have hZ_ne : Z.Nonempty := by
    obtain ⟨ξ, hξ⟩ := hbad
    have hge : ξ₀ ≤ ξ := by
      by_contra hlt; push Not at hlt; linarith [hξ₀ ξ hlt.le]
    exact ⟨ξ, hge, hξ⟩
  have hZ_bdd : BddBelow Z := ⟨ξ₀, fun ξ hξ => hξ.1⟩
  have hZ_closed : IsClosed Z :=
    isClosed_Ici.inter (isClosed_le (continuous_const.mul hf_cont) hd_cont)
  set ξ₁ := sInf Z
  have hξ₁_mem : ξ₁ ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
  have hlt_before : ∀ τ < ξ₁, d τ < θ * f τ := by
    intro τ hτ
    by_cases h0 : τ ≤ ξ₀
    · exact hξ₀ τ h0
    · push Not at h0
      by_contra hge; push Not at hge
      linarith [csInf_le hZ_bdd ⟨h0.le, hge⟩]
  -- On [ξ₁ - 1, ξ₁], (log f)' = f' / f ≤ θ / S, so f(ξ₁ - 1) ≥ f(ξ₁) * exp(-θ / S)
  set g : ℝ → ℝ := fun τ => Real.log (f τ) - (θ / S) * τ
  have hg_der : ∀ τ : ℝ, HasDerivAt g (deriv f τ / f τ - θ / S) τ := fun τ => by
    unfold g
    exact ((hder τ).log (hf_pos τ).ne').sub
      (((hasDerivAt_id τ).const_mul (θ / S)).congr_deriv (by ring))
  have hg_anti : AntitoneOn g (Icc (ξ₁ - 1) ξ₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun τ => deriv f τ / f τ - θ / S)
      (convex_Icc (ξ₁ - 1) ξ₁)
      (fun τ _ => (hg_der τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hg_der τ).hasDerivWithinAt) ?_
    intro τ hτ
    have hτ_lt : τ < ξ₁ := (by simpa [interior_Icc] using hτ : τ ∈ Ioo (ξ₁ - 1) ξ₁).2
    have hd_lt : d τ < θ * f τ := hlt_before τ hτ_lt
    have hq_le1 : 1 - J' * ((1 - k) * f τ + k * f (τ - 1)) ≤ 1 := by
      have h1 : (1 - k) * f τ + k * f (τ - 1) = f τ - k * d τ := by dsimp [d]; ring
      rw [h1]
      have h2 : k * d τ ≤ (1 / 2) * f τ := by
        have := mul_le_mul_of_nonneg_left hd_lt.le hk
        nlinarith [hf_pos τ]
      nlinarith [hf_pos τ]
    have hode_τ := hode τ
    have hderiv_le : deriv f τ ≤ (θ / S) * f τ := by
      have h1 : S * deriv f τ ≤ d τ := by
        rw [hode_τ]
        exact mul_le_of_le_one_left (hd_pos τ).le hq_le1
      rw [div_mul_eq_mul_div, le_div_iff₀ hS0]
      linarith
    have := (div_le_iff₀ (hf_pos τ)).mpr hderiv_le
    linarith
  have hlog_le : g ξ₁ ≤ g (ξ₁ - 1) := hg_anti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hratio : Real.exp (-(θ / S)) ≤ f (ξ₁ - 1) / f ξ₁ := by
    have h1 : Real.log (f ξ₁) - Real.log (f (ξ₁ - 1)) ≤ θ / S := by
      unfold g at hlog_le; linarith
    have h2 : -(θ / S) ≤ Real.log (f (ξ₁ - 1) / f ξ₁) := by
      rw [Real.log_div (hf_pos _).ne' (hf_pos _).ne']; linarith
    calc Real.exp (-(θ / S)) ≤ Real.exp (Real.log (f (ξ₁ - 1) / f ξ₁)) := Real.exp_le_exp.mpr h2
      _ = f (ξ₁ - 1) / f ξ₁ := Real.exp_log (div_pos (hf_pos _) (hf_pos _))
  have hd_lt : d ξ₁ < θ * f ξ₁ := by
    have h1 : f ξ₁ * Real.exp (-(θ / S)) ≤ f (ξ₁ - 1) := by
      have := (le_div_iff₀ (hf_pos ξ₁)).mp hratio; linarith
    have h2 : d ξ₁ ≤ f ξ₁ * (1 - Real.exp (-(θ / S))) := by dsimp [d]; linarith
    have h3 : f ξ₁ * (1 - Real.exp (-(θ / S))) < θ * f ξ₁ := by
      have := mul_lt_mul_of_pos_left (by rwa [neg_div] at hbarrier_ineq) (hf_pos ξ₁)
      linarith
    linarith
  linarith [hξ₁_mem.2]

end FamaWavesExist

-- Axiom checks

namespace FamaWavesComplete

open Real Set Filter MeasureTheory FamaWaves FamaWavesExist
open scoped Topology BigOperators NNReal

/-! ## 1. Continuous dependence of `μ(S)` and the `-∞` wave on `S` -/

/-- The unique positive root `μ` of `S * μ = 1 - e^{-μ}` for `S ∈ (0, 1)`. -/
noncomputable def muOfS (S : ℝ) : ℝ :=
  if h : 0 < S ∧ S < 1 then Classical.choose (exists_unique_mu h.1 h.2) else 0

lemma muOfS_spec {S : ℝ} (hS0 : 0 < S) (hS1 : S < 1) :
    0 < muOfS S ∧ S * muOfS S = 1 - Real.exp (-muOfS S) := by
  have h : 0 < S ∧ S < 1 := ⟨hS0, hS1⟩
  simp only [muOfS, dif_pos h]
  exact (Classical.choose_spec (exists_unique_mu hS0 hS1)).1

lemma muOfS_eq_of {S μ : ℝ} (hS0 : 0 < S) (hS1 : S < 1)
    (hμ0 : 0 < μ) (hμ : S * μ = 1 - Real.exp (-μ)) : muOfS S = μ := by
  have h : 0 < S ∧ S < 1 := ⟨hS0, hS1⟩
  simp only [muOfS, dif_pos h]
  exact ((Classical.choose_spec (exists_unique_mu hS0 hS1)).2 μ ⟨hμ0, hμ⟩).symm

/-- `φ(μ) = (1 - e^{-μ}) / μ` is strictly decreasing on `(0, ∞)`. -/
private lemma phi_strictAntiOn :
    StrictAntiOn (fun μ : ℝ => (1 - Real.exp (-μ)) / μ) (Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha
  have hb0 : 0 < b := hb
  -- Derivative is (e^{-x} (1 + x) - 1) / x^2 < 0 for x > 0 since e^x > 1 + x
  have hder : ∀ x : ℝ, x ∈ Ioi 0 →
      HasDerivAt (fun t : ℝ => (1 - Real.exp (-t)) / t)
        ((Real.exp (-x) * (1 + x) - 1) / x ^ 2) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    have hnum : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) (Real.exp (-x)) x := by
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
        (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      exact (h1.const_sub 1).congr_deriv (by ring)
    exact (hnum.div (hasDerivAt_id x) hx0).congr_deriv (by simp only [id_eq]; field_simp [hx0]; ring)
  have hanti : StrictAntiOn (fun μ : ℝ => (1 - Real.exp (-μ)) / μ) (Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
      (fun x hx => by
        have hx0 : 0 < x := by simpa [interior_Ioi] using hx
        rw [(hder x hx0).deriv]
        apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hx0)
        have hgt : 1 + x < Real.exp x := by
          have := Real.add_one_lt_exp (ne_of_gt hx0)
          linarith
        have hmul : Real.exp (-x) * (1 + x) < Real.exp (-x) * Real.exp x :=
          mul_lt_mul_of_pos_left hgt (Real.exp_pos (-x))
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
        linarith)
  exact hanti ha hb hab

lemma muOfS_strictAntiOn : StrictAntiOn muOfS (Ioo 0 1) := by
  intro S₁ hS₁ S₂ hS₂ hlt
  have h1 := muOfS_spec hS₁.1 hS₁.2
  have h2 := muOfS_spec hS₂.1 hS₂.2
  by_contra hle
  push Not at hle
  have hφ : (1 - Real.exp (-muOfS S₂)) / muOfS S₂ ≤ (1 - Real.exp (-muOfS S₁)) / muOfS S₁ :=
    phi_strictAntiOn.antitoneOn h1.1 h2.1 hle
  have heq1 : (1 - Real.exp (-muOfS S₁)) / muOfS S₁ = S₁ := by
    rw [← h1.2, mul_div_cancel_right₀ _ h1.1.ne']
  have heq2 : (1 - Real.exp (-muOfS S₂)) / muOfS S₂ = S₂ := by
    rw [← h2.2, mul_div_cancel_right₀ _ h2.1.ne']
  linarith

lemma muOfS_continuousOn : ContinuousOn muOfS (Ioo 0 1) := by
  rw [Metric.continuousOn_iff]
  intro S hS ε hε
  obtain ⟨hμ0, hμeq⟩ := muOfS_spec hS.1 hS.2
  set μ := muOfS S
  set μ_lo := max (μ / 2) (μ - ε / 2)
  set μ_hi := μ + ε / 2
  have hμlo_pos : 0 < μ_lo := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hμlo_lt : μ_lo < μ := max_lt (by linarith) (by linarith)
  have hμhi_pos : 0 < μ_hi := by dsimp [μ_hi]; linarith
  have hμ_lt_hi : μ < μ_hi := by dsimp [μ_hi]; linarith
  set φ : ℝ → ℝ := fun x => (1 - Real.exp (-x)) / x
  have hφ_S : φ μ = S := by dsimp [φ]; rw [← hμeq, mul_div_cancel_right₀ _ hμ0.ne']
  have hS_lo_lt : φ μ_hi < S := by rw [← hφ_S]; exact phi_strictAntiOn hμ0 hμhi_pos hμ_lt_hi
  have hS_lt_hi : S < φ μ_lo := by rw [← hφ_S]; exact phi_strictAntiOn hμlo_pos hμ0 hμlo_lt
  have hS_lo_pos : 0 < φ μ_hi := by
    dsimp [φ]
    exact div_pos (by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hμhi_pos)]) hμhi_pos
  have hS_hi_lt1 : φ μ_lo < 1 := by
    dsimp [φ]
    rw [div_lt_one hμlo_pos]
    have := Real.add_one_lt_exp (neg_ne_zero.mpr hμlo_pos.ne')
    linarith
  have hmu_lo_eq : muOfS (φ μ_hi) = μ_hi :=
    muOfS_eq_of hS_lo_pos (hS_lo_lt.trans hS.2) hμhi_pos (by
      dsimp [φ]; rw [div_mul_cancel₀ _ hμhi_pos.ne'])
  have hmu_hi_eq : muOfS (φ μ_lo) = μ_lo :=
    muOfS_eq_of (hS.1.trans hS_lt_hi) hS_hi_lt1 hμlo_pos (by
      dsimp [φ]; rw [div_mul_cancel₀ _ hμlo_pos.ne'])
  refine ⟨min (S - φ μ_hi) (φ μ_lo - S), lt_min (by linarith) (by linarith), ?_⟩
  intro S' hS' hdist
  rw [Real.dist_eq] at hdist ⊢
  have h1 : φ μ_hi < S' := by linarith [(abs_lt.mp hdist).1, min_le_left (S - φ μ_hi) (φ μ_lo - S)]
  have h2 : S' < φ μ_lo := by linarith [(abs_lt.mp hdist).2, min_le_right (S - φ μ_hi) (φ μ_lo - S)]
  have hup : muOfS S' < μ_hi := by
    rw [← hmu_lo_eq]
    exact muOfS_strictAntiOn ⟨hS_lo_pos, hS_lo_lt.trans hS.2⟩ hS' h1
  have hdn : μ_lo < muOfS S' := by
    rw [← hmu_hi_eq]
    exact muOfS_strictAntiOn hS' ⟨hS.1.trans hS_lt_hi, hS_hi_lt1⟩ h2
  have hlo_ge : μ - ε / 2 ≤ μ_lo := le_max_right _ _
  rw [abs_lt]
  constructor
  · linarith
  · dsimp [μ_hi] at hup; linarith

lemma bCoeff_continuousOn_mu (J' k : ℝ) :
    ∀ n : ℕ, ContinuousOn (fun μ => bCoeff J' k μ n) (Ioi 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simpa [bCoeff] using (continuousOn_const (c := (0 : ℝ)))
    | 1 =>
      simpa [bCoeff] using (continuousOn_const (c := (1 : ℝ)))
    | n + 2 =>
      have heq : (fun μ => bCoeff J' k μ (n + 2)) = fun μ =>
          (J' / (((n + 2 : ℕ) : ℝ) * hSeq μ 1 - hSeq μ (n + 2))) *
          ∑ a ∈ Finset.Icc 1 (n + 1),
            (k * hSeq μ a - 1) * bCoeff J' k μ a * bCoeff J' k μ (n + 2 - a) *
              hSeq μ (n + 2 - a) := by
        ext μ; exact bCoeff_succ_succ J' k μ n
      rw [heq]
      have hseq_cont : ∀ m : ℕ, ContinuousOn (fun μ => hSeq μ m) (Ioi 0) := fun m => by
        unfold hSeq
        exact (continuous_const.sub (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).continuousOn
      refine ContinuousOn.mul ?_ ?_
      · exact continuousOn_const.div
          ((continuousOn_const.mul (hseq_cont 1)).sub (hseq_cont (n + 2)))
          (fun μ hμ => (hSeq_denom_pos hμ (by omega : 2 ≤ n + 2)).ne')
      · have hsum_cont : ∀ s : Finset ℕ, (∀ a ∈ s, 1 ≤ a ∧ a ≤ n + 1) →
            ContinuousOn (fun μ => ∑ a ∈ s,
              (k * hSeq μ a - 1) * bCoeff J' k μ a * bCoeff J' k μ (n + 2 - a) *
                hSeq μ (n + 2 - a)) (Ioi 0) := by
          intro s
          induction s using Finset.cons_induction with
          | empty => intro _; simpa using (continuousOn_const (c := (0 : ℝ)))
          | cons a s ha ihs =>
            intro hmem
            have ⟨ha1, ha2⟩ := hmem a (Finset.mem_cons_self a s)
            have hterm : ContinuousOn (fun μ =>
                (k * hSeq μ a - 1) * bCoeff J' k μ a * bCoeff J' k μ (n + 2 - a) *
                  hSeq μ (n + 2 - a)) (Ioi 0) :=
              (((((continuousOn_const.mul (hseq_cont a)).sub continuousOn_const).mul
                (ih a (by omega))).mul (ih (n + 2 - a) (by omega))).mul (hseq_cont (n + 2 - a)))
            have hrest := ihs fun b hb => hmem b (Finset.mem_cons_of_mem hb)
            exact (hterm.add hrest).congr fun μ _ =>
              Finset.sum_cons (f := fun x =>
                (k * hSeq μ x - 1) * bCoeff J' k μ x * bCoeff J' k μ (n + 2 - x) *
                  hSeq μ (n + 2 - x)) ha
        exact hsum_cont (Finset.Icc 1 (n + 1)) fun a ha => Finset.mem_Icc.mp ha

set_option maxHeartbeats 800000 in
/-- Uniform version of `wave_at_neg_infty` on a compact interval `[S₁, S₂] ⊂ (0, 1)`:
    fixes a single `r > 0` working for all `S ∈ [S₁, S₂]`, gives `0 < f < 1`, `f' > 0`,
    exact ODE (T), `f → 0`, `d/f → S * muOfS S`, AND uniform continuity in `S` on `(-∞, 0]`. -/
theorem wave_at_neg_infty_uniform {J' k S₁ S₂ r_max : ℝ}
    (hJ'0 : 0 < J') (hk : 0 ≤ k) (hS₁ : 0 < S₁) (hS₁₂ : S₁ ≤ S₂) (hS₂ : S₂ < 1)
    (hr_max : 0 < r_max) :
    ∃ r : ℝ, 0 < r ∧ r ≤ r_max ∧
      let f : ℝ → ℝ → ℝ := fun S ξ => waveSeries J' k (muOfS S) (r * Real.exp (muOfS S * ξ))
      (∀ S ∈ Icc S₁ S₂, ∀ ξ ≤ 0, 0 < f S ξ ∧ f S ξ ≤ (4 / 3) * r ∧ f S ξ < 1) ∧
      (∀ S ∈ Icc S₁ S₂, ∀ ξ ≤ 0, 0 < deriv (f S) ξ) ∧
      (∀ S ∈ Icc S₁ S₂, Tendsto (f S) atBot (𝓝 0)) ∧
      (∀ S ∈ Icc S₁ S₂,
        Tendsto (fun ξ => (f S ξ - f S (ξ - 1)) / f S ξ) atBot (𝓝 (S * muOfS S))) ∧
      (∀ S ∈ Icc S₁ S₂, ∀ ξ ≤ 0, HasDerivAt (f S) (deriv (f S) ξ) ξ) ∧
      (∀ S ∈ Icc S₁ S₂, ∀ ξ ≤ 0, S * deriv (f S) ξ =
        (1 - J' * ((1 - k) * f S ξ + k * f S (ξ - 1))) * (f S ξ - f S (ξ - 1))) ∧
      (∀ S ∈ Icc S₁ S₂, ∀ ε > 0, ∃ δ > 0, ∀ S' ∈ Icc S₁ S₂, |S' - S| < δ →
        ∀ ξ ≤ 0, |f S' ξ - f S ξ| < ε) := by
  have hS₂_pos : 0 < S₂ := hS₁.trans_le hS₁₂
  set μ_min := muOfS S₂
  set μ_max := muOfS S₁
  have hμ_min_pos : 0 < μ_min := (muOfS_spec hS₂_pos hS₂).1
  have hμ_le : ∀ S ∈ Icc S₁ S₂, μ_min ≤ muOfS S ∧ muOfS S ≤ μ_max := fun S hS =>
    ⟨muOfS_strictAntiOn.antitoneOn ⟨hS₁.trans_le hS.1, hS.2.trans_lt hS₂⟩ ⟨hS₂_pos, hS₂⟩ hS.2,
     muOfS_strictAntiOn.antitoneOn ⟨hS₁, hS₁₂.trans_lt hS₂⟩ ⟨hS₁.trans_le hS.1, hS.2.trans_lt hS₂⟩ hS.1⟩
  set η := hSeq μ_min 1
  have hη_pos : 0 < η := hSeq_pos hμ_min_pos (by omega)
  have hη_le : ∀ S ∈ Icc S₁ S₂, η ≤ hSeq (muOfS S) 1 := fun S hS => by
    change hSeq μ_min 1 ≤ hSeq (muOfS S) 1
    have hμge : μ_min ≤ muOfS S := (hμ_le S hS).1
    have hexp : Real.exp (-(1 : ℝ) * muOfS S) ≤ Real.exp (-(1 : ℝ) * μ_min) :=
      Real.exp_le_exp.mpr (by linarith)
    unfold hSeq
    simp only [Nat.cast_one]
    linarith
  set C := J' * (1 + k) / η ^ 2
  have hC_pos : 0 < C := by positivity
  set r : ℝ := min (min (1 / (16 * C)) (1 / 2)) r_max
  have hr_pos : 0 < r := lt_min (lt_min (by positivity) (by norm_num)) hr_max
  have hr_le_rmax : r ≤ r_max := min_le_right _ _
  have h4Cr_le : 4 * C * r ≤ 1 / 4 := by
    have : r ≤ 1 / (16 * C) := (min_le_left _ _).trans (min_le_left _ _)
    have h1 : 4 * C * (1 / (16 * C)) = 1 / 4 := by field_simp [hC_pos.ne']; norm_num
    nlinarith
  have hr_le_r0 : r ≤ 1 / (8 * C) := by
    have : r ≤ 1 / (16 * C) := (min_le_left _ _).trans (min_le_left _ _)
    have : 1 / (16 * C) ≤ 1 / (8 * C) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  have hr_le_half : r ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hzr_le : ∀ S ∈ Icc S₁ S₂, ∀ ξ ≤ 0,
      0 < r * Real.exp (muOfS S * ξ) ∧ r * Real.exp (muOfS S * ξ) ≤ r := fun S hS ξ hξ => by
    refine ⟨mul_pos hr_pos (Real.exp_pos _), ?_⟩
    have hμ0 : 0 < muOfS S := (muOfS_spec (hS₁.trans_le hS.1) (hS.2.trans_lt hS₂)).1
    have : Real.exp (muOfS S * ξ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  -- Uniform bound |F_S(z) - z| ≤ z / 3 for all S ∈ [S₁, S₂], 0 < z ≤ r
  have hF_sub_z : ∀ S ∈ Icc S₁ S₂, ∀ z : ℝ, 0 < z → z ≤ r →
      |waveSeries J' k (muOfS S) z - z| ≤ z / 3 := by
    intro S hS z hz0 hzr
    have hμ0 : 0 < muOfS S := (muOfS_spec (hS₁.trans_le hS.1) (hS.2.trans_lt hS₂)).1
    have hs : Summable (fun n : ℕ => bCoeff J' k (muOfS S) n * z ^ n) :=
      summable_waveSeries hJ'0.le hk hμ0 hη_pos (hη_le S hS) (by rw [abs_of_pos hz0]; linarith)
    have hsplit : waveSeries J' k (muOfS S) z =
        z + ∑' n : ℕ, bCoeff J' k (muOfS S) (n + 2) * z ^ (n + 2) := by
      unfold waveSeries
      rw [hs.tsum_eq_zero_add]
      have hs1 := (summable_nat_add_iff 1).mpr hs
      rw [hs1.tsum_eq_zero_add]
      simp [add_assoc]
    have htail_sum : Summable (fun n : ℕ => z * (1 / 4 : ℝ) ^ (n + 1)) :=
      ((summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (z * (1 / 4))).congr fun n => by rw [pow_succ']; ring
    have htail_val : ∑' n : ℕ, z * (1 / 4 : ℝ) ^ (n + 1) = z / 3 := by
      have : (fun n : ℕ => z * (1 / 4 : ℝ) ^ (n + 1)) = fun n => (z / 4) * (1 / 4 : ℝ) ^ n := by
        ext n; rw [pow_succ']; ring
      rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    have htail_term : ∀ n : ℕ,
        ‖bCoeff J' k (muOfS S) (n + 2) * z ^ (n + 2)‖ ≤ z * (1 / 4 : ℝ) ^ (n + 1) := by
      intro n
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0]
      have hbn : |bCoeff J' k (muOfS S) (n + 2)| ≤ (4 * C) ^ (n + 1) := by
        simpa [C] using abs_bCoeff_le_pow hJ'0.le hk hμ0 hη_pos (hη_le S hS) (by omega : 1 ≤ n + 2)
      have h4Cz : 4 * C * z ≤ 1 / 4 := by nlinarith
      calc |bCoeff J' k (muOfS S) (n + 2)| * z ^ (n + 2)
          ≤ (4 * C) ^ (n + 1) * z ^ (n + 2) := by gcongr
        _ = z * (4 * C * z) ^ (n + 1) := by rw [mul_pow, pow_succ']; ring
        _ ≤ z * (1 / 4) ^ (n + 1) := by gcongr
    rw [hsplit, add_sub_cancel_left, ← htail_val]
    have h1 := norm_tsum_le_tsum_norm (htail_sum.of_norm_bounded htail_term).norm
    have h2 := Summable.tsum_le_tsum htail_term
      ((summable_nat_add_iff 2).mpr hs).norm htail_sum
    exact h1.trans h2
  -- Summability of F' on |z| ≤ r
  have hsum_F' : ∀ S ∈ Icc S₁ S₂, ∀ z : ℝ, |z| ≤ r →
      Summable (fun n : ℕ => (n : ℝ) * bCoeff J' k (muOfS S) n * z ^ (n - 1)) := by
    intro S hS z hz
    have hμ0 : 0 < muOfS S := (muOfS_spec (hS₁.trans_le hS.1) (hS.2.trans_lt hS₂)).1
    have hgeom : Summable (fun n : ℕ => ((n : ℝ) * (1 / 4 : ℝ) ^ (n - 1))) := by
      have h0 : Summable (fun n : ℕ => ((n + 1 : ℝ) * (1 / 4 : ℝ) ^ n)) := by
        have h1 : Summable (fun n : ℕ => (n : ℝ) * (1 / 4 : ℝ) ^ n) :=
          (summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)).congr
            fun n => by simp
        have h2 : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        exact (h1.add h2).congr fun n => by ring
      exact (summable_nat_add_iff 1).mp (h0.congr fun n => by simp [Nat.cast_add])
    refine hgeom.of_norm_bounded fun n => ?_
    cases n with
    | zero => simp
    | succ n =>
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
      have hbn : |bCoeff J' k (muOfS S) (n + 1)| ≤ (4 * C) ^ n := by
        simpa [C] using abs_bCoeff_le_pow hJ'0.le hk hμ0 hη_pos (hη_le S hS) (Nat.succ_pos n)
      have h4Cz : 4 * C * |z| ≤ 1 / 4 := by nlinarith
      calc ((n + 1 : ℕ) : ℝ) * |bCoeff J' k (muOfS S) (n + 1)| * |z| ^ n
          ≤ ((n + 1 : ℕ) : ℝ) * (4 * C) ^ n * |z| ^ n := by gcongr
        _ = ((n + 1 : ℕ) : ℝ) * (4 * C * |z|) ^ n := by rw [mul_pow]; ring
        _ ≤ ((n + 1 : ℕ) : ℝ) * (1 / 4) ^ n := by gcongr
  -- HasDerivAt for F_S on (-1/(8C), 1/(8C))
  have hF_der : ∀ S ∈ Icc S₁ S₂, ∀ z : ℝ, |z| < 1 / (8 * C) →
      HasDerivAt (waveSeries J' k (muOfS S)) (waveSeriesDeriv J' k (muOfS S) z) z := by
    intro S hS z hz
    have hμ0 : 0 < muOfS S := (muOfS_spec (hS₁.trans_le hS.1) (hS.2.trans_lt hS₂)).1
    set ρ := (|z| + 1 / (8 * C)) / 2
    have hρ_lt : ρ < 1 / (8 * C) := by dsimp [ρ]; linarith
    have hz_lt_ρ : |z| < ρ := by dsimp [ρ]; linarith
    have hρ_pos : 0 < ρ := (abs_nonneg z).trans_lt hz_lt_ρ
    have h4Cρ_lt : 4 * C * ρ < 1 := by
      have h1 : 4 * C * (1 / (8 * C)) = 1 / 2 := by field_simp [hC_pos.ne']; norm_num
      nlinarith
    have hu_sum : Summable (fun n : ℕ => (n : ℝ) * (4 * C) ^ (n - 1) * ρ ^ (n - 1)) := by
      have h1 : Summable (fun n : ℕ => (n : ℝ) * (4 * C * ρ) ^ n) :=
        (summable_pow_mul_geometric_of_norm_lt_one (r := 4 * C * ρ) 1
          (by rw [Real.norm_of_nonneg (by positivity)]; exact h4Cρ_lt)).congr fun n => by simp
      have h2 : Summable (fun n : ℕ => (4 * C * ρ) ^ n) :=
        summable_geometric_of_lt_one (by positivity) h4Cρ_lt
      exact (summable_nat_add_iff 1).mp ((h1.add h2).congr fun n => by
        rw [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right, mul_pow]; ring)
    exact hasDerivAt_tsum_of_isPreconnected
      (g := fun n x => bCoeff J' k (muOfS S) n * x ^ n)
      (g' := fun n x => (n : ℝ) * bCoeff J' k (muOfS S) n * x ^ (n - 1))
      (t := Metric.ball (0 : ℝ) ρ) (y₀ := 0) (y := z)
      hu_sum Metric.isOpen_ball (convex_ball 0 ρ).isPreconnected
      (fun n x _ => ((hasDerivAt_pow n x).const_mul (bCoeff J' k (muOfS S) n)).congr_deriv (by ring))
      (fun n x hx => by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
        cases n with
        | zero => simp
        | succ n =>
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
          have hbn : |bCoeff J' k (muOfS S) (n + 1)| ≤ (4 * C) ^ n := by
            simpa [C] using abs_bCoeff_le_pow hJ'0.le hk hμ0 hη_pos (hη_le S hS) (Nat.succ_pos n)
          calc ((n + 1 : ℕ) : ℝ) * |bCoeff J' k (muOfS S) (n + 1)| * |x| ^ n
              ≤ ((n + 1 : ℕ) : ℝ) * (4 * C) ^ n * ρ ^ n := by gcongr
            _ = ((n + 1 : ℕ) : ℝ) * (4 * C) ^ n * ρ ^ n := rfl)
      (by rw [Metric.mem_ball, dist_zero_right]; exact hρ_pos)
      (summable_waveSeries hJ'0.le hk hμ0 hη_pos (hη_le S hS) (by simp; positivity))
      (by rwa [Metric.mem_ball, dist_zero_right])
  -- Positivity of F_S'(z) on (0, r]
  have hF'_pos : ∀ S ∈ Icc S₁ S₂, ∀ z : ℝ, 0 < z → z ≤ r →
      0 < waveSeriesDeriv J' k (muOfS S) z := by
    intro S hS z hz0 hzr
    have hμ0 : 0 < muOfS S := (muOfS_spec (hS₁.trans_le hS.1) (hS.2.trans_lt hS₂)).1
    have hs := hsum_F' S hS z (by rwa [abs_of_pos hz0])
    have hsplit : waveSeriesDeriv J' k (muOfS S) z =
        1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * bCoeff J' k (muOfS S) (n + 2) * z ^ (n + 1) := by
      unfold waveSeriesDeriv
      rw [hs.tsum_eq_zero_add]
      have hs1 := (summable_nat_add_iff 1).mpr hs
      rw [hs1.tsum_eq_zero_add]
      simp [add_assoc]
    rw [hsplit]
    have htail_sum : Summable (fun n : ℕ => ((n + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (n + 1)) := by
      have h1 : Summable (fun n : ℕ => (n : ℝ) * (1 / 4 : ℝ) ^ n) :=
        (summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)).congr
          fun n => by simp
      have h2 : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      exact ((h1.add (h2.mul_left 2)).mul_left (1 / 4)).congr fun n => by
        push_cast; rw [pow_succ']; ring
    have htail_val : ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (n + 1) = 7 / 9 := by
      have hgeom : ∑' n : ℕ, (1 / 4 : ℝ) ^ n = 4 / 3 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      have hsum_n : ∑' n : ℕ, (n : ℝ) * (1 / 4 : ℝ) ^ n = 4 / 9 := by
        have h1 := tsum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)
        exact h1.trans (by norm_num)
      have h1s : Summable (fun n : ℕ => (n : ℝ) * (1 / 4 : ℝ) ^ n) :=
        (summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)).congr
          fun n => by simp
      have h2s : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have hshift : (fun n : ℕ => ((n + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (n + 1)) =
          fun n : ℕ => (1 / 4 : ℝ) * ((n : ℝ) * (1 / 4 : ℝ) ^ n + 2 * (1 / 4 : ℝ) ^ n) := by
        ext n; push_cast; rw [pow_succ']; ring
      rw [hshift, tsum_mul_left, h1s.tsum_add (h2s.mul_left 2), tsum_mul_left, hsum_n, hgeom]
      norm_num
    have htail_term : ∀ n : ℕ,
        ‖((n + 2 : ℕ) : ℝ) * bCoeff J' k (muOfS S) (n + 2) * z ^ (n + 1)‖ ≤
          ((n + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (n + 1) := by
      intro n
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_pos hz0]
      have hbn : |bCoeff J' k (muOfS S) (n + 2)| ≤ (4 * C) ^ (n + 1) := by
        simpa [C] using abs_bCoeff_le_pow hJ'0.le hk hμ0 hη_pos (hη_le S hS) (by omega : 1 ≤ n + 2)
      have h4Cz : 4 * C * z ≤ 1 / 4 := by nlinarith
      calc ((n + 2 : ℕ) : ℝ) * |bCoeff J' k (muOfS S) (n + 2)| * z ^ (n + 1)
          ≤ ((n + 2 : ℕ) : ℝ) * (4 * C) ^ (n + 1) * z ^ (n + 1) := by gcongr
        _ = ((n + 2 : ℕ) : ℝ) * (4 * C * z) ^ (n + 1) := by rw [mul_pow]; ring
        _ ≤ ((n + 2 : ℕ) : ℝ) * (1 / 4) ^ (n + 1) := by gcongr
    have htail_le : |∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * bCoeff J' k (muOfS S) (n + 2) * z ^ (n + 1)| ≤
        7 / 9 := by
      rw [← htail_val]
      have h1 := norm_tsum_le_tsum_norm (htail_sum.of_norm_bounded htail_term).norm
      have h2 := Summable.tsum_le_tsum htail_term
        ((summable_nat_add_iff 2).mpr hs).norm htail_sum
      exact h1.trans h2
    linarith [neg_abs_le (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * bCoeff J' k (muOfS S) (n + 2) * z ^ (n + 1))]
  -- HasDerivAt for f S ξ on ξ ≤ 0
  have hf_der : ∀ S ∈ Icc S₁ S₂, ∀ ξ ≤ 0,
      HasDerivAt (fun x => waveSeries J' k (muOfS S) (r * Real.exp (muOfS S * x)))
        (waveSeriesDeriv J' k (muOfS S) (r * Real.exp (muOfS S * ξ)) *
          (muOfS S * (r * Real.exp (muOfS S * ξ)))) ξ := by
    intro S hS ξ hξ
    have hz := hzr_le S hS ξ hξ
    have hz_lt : |r * Real.exp (muOfS S * ξ)| < 1 / (8 * C) := by
      rw [abs_of_pos hz.1]
      calc r * Real.exp (muOfS S * ξ) ≤ r := hz.2
        _ ≤ 1 / (16 * C) := (min_le_left _ _).trans (min_le_left _ _)
        _ < 1 / (8 * C) := div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    have h1 := hF_der S hS _ hz_lt
    have h2 : HasDerivAt (fun x : ℝ => r * Real.exp (muOfS S * x))
        (muOfS S * (r * Real.exp (muOfS S * ξ))) ξ :=
      (((Real.hasDerivAt_exp (muOfS S * ξ)).comp ξ
        ((hasDerivAt_id ξ).const_mul (muOfS S))).const_mul r).congr_deriv (by ring)
    exact h1.comp ξ h2
  -- Assemble all parts!
  refine ⟨r, hr_pos, hr_le_rmax, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 0 < f S ξ ∧ f S ξ ≤ (4 / 3) * r ∧ f S ξ < 1
    intro S hS ξ hξ
    have hz := hzr_le S hS ξ hξ
    have hbd := hF_sub_z S hS _ hz.1 hz.2
    have h1 := (abs_le.mp hbd).1
    have h2 := (abs_le.mp hbd).2
    exact ⟨by linarith, by linarith [hz.2], by linarith [hz.2, hr_le_half]⟩
  · -- 0 < deriv (f S) ξ
    intro S hS ξ hξ
    have hμ0 : 0 < muOfS S := (muOfS_spec (hS₁.trans_le hS.1) (hS.2.trans_lt hS₂)).1
    have hz := hzr_le S hS ξ hξ
    rw [(hf_der S hS ξ hξ).deriv]
    exact mul_pos (hF'_pos S hS _ hz.1 hz.2) (mul_pos hμ0 hz.1)
  · -- Tendsto (f S) atBot (𝓝 0)
    intro S hS
    have hμ0 : 0 < muOfS S := (muOfS_spec (hS₁.trans_le hS.1) (hS.2.trans_lt hS₂)).1
    have hz0 : Tendsto (fun ξ => r * Real.exp (muOfS S * ξ)) atBot (𝓝 0) := by
      have hm : Tendsto (fun ξ : ℝ => muOfS S * ξ) atBot atBot :=
        Tendsto.const_mul_atBot hμ0 tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp hm).const_mul r
    refine squeeze_zero' ?_ ?_ (by simpa using hz0.const_mul (4 / 3 : ℝ))
    · filter_upwards [eventually_le_atBot (0 : ℝ)] with ξ hξ
      have hz := hzr_le S hS ξ hξ
      linarith [(abs_le.mp (hF_sub_z S hS _ hz.1 hz.2)).1]
    · filter_upwards [eventually_le_atBot (0 : ℝ)] with ξ hξ
      have hz := hzr_le S hS ξ hξ
      linarith [(abs_le.mp (hF_sub_z S hS _ hz.1 hz.2)).2]
  · -- Tendsto (d / f) atBot (𝓝 (S * muOfS S))
    intro S hS
    have hS0 : 0 < S := hS₁.trans_le hS.1
    have hS1 : S < 1 := hS.2.trans_lt hS₂
    obtain ⟨hμ0, hμeq⟩ := muOfS_spec hS0 hS1
    have hz0 : Tendsto (fun ξ => r * Real.exp (muOfS S * ξ)) atBot (𝓝 0) := by
      have hm : Tendsto (fun ξ : ℝ => muOfS S * ξ) atBot atBot :=
        Tendsto.const_mul_atBot hμ0 tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp hm).const_mul r
    have hratio_one : Tendsto (fun ξ =>
        waveSeries J' k (muOfS S) (r * Real.exp (muOfS S * ξ)) /
          (r * Real.exp (muOfS S * ξ))) atBot (𝓝 1) := by
      have hbd : ∀ z : ℝ, 0 < z → z ≤ r →
          |waveSeries J' k (muOfS S) z / z - 1| ≤ (16 * C / 3) * z := by
        intro z hz0 hzr
        have hs : Summable (fun n : ℕ => bCoeff J' k (muOfS S) n * z ^ n) :=
          summable_waveSeries hJ'0.le hk hμ0 hη_pos (hη_le S hS) (by rw [abs_of_pos hz0]; linarith)
        have hsplit : waveSeries J' k (muOfS S) z =
            z + ∑' n : ℕ, bCoeff J' k (muOfS S) (n + 2) * z ^ (n + 2) := by
          unfold waveSeries
          rw [hs.tsum_eq_zero_add]
          have hs1 := (summable_nat_add_iff 1).mpr hs
          rw [hs1.tsum_eq_zero_add]
          simp [add_assoc]
        have htail_sum : Summable (fun n : ℕ => (4 * C * z) * (1 / 4 : ℝ) ^ n) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (4 * C * z)
        have htail_val : ∑' n : ℕ, (4 * C * z) * (1 / 4 : ℝ) ^ n = (16 * C / 3) * z := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
        have hdiv : waveSeries J' k (muOfS S) z / z - 1 =
            ∑' n : ℕ, bCoeff J' k (muOfS S) (n + 2) * z ^ (n + 1) := by
          rw [hsplit, add_div, div_self hz0.ne', add_sub_cancel_left, ← tsum_div_const]
          congr 1; ext n; rw [pow_succ, mul_div_assoc, mul_div_cancel_right₀ _ hz0.ne']
        have hterm : ∀ n : ℕ,
            ‖bCoeff J' k (muOfS S) (n + 2) * z ^ (n + 1)‖ ≤ (4 * C * z) * (1 / 4 : ℝ) ^ n := by
          intro n
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz0]
          have hbn : |bCoeff J' k (muOfS S) (n + 2)| ≤ (4 * C) ^ (n + 1) := by
            simpa [C] using abs_bCoeff_le_pow hJ'0.le hk hμ0 hη_pos (hη_le S hS) (by omega : 1 ≤ n + 2)
          have h4Cz : 4 * C * z ≤ 1 / 4 := by nlinarith
          calc |bCoeff J' k (muOfS S) (n + 2)| * z ^ (n + 1)
              ≤ (4 * C) ^ (n + 1) * z ^ (n + 1) := by gcongr
            _ = (4 * C * z) * (4 * C * z) ^ n := by rw [← mul_pow, pow_succ']
            _ ≤ (4 * C * z) * (1 / 4) ^ n := by gcongr
        rw [hdiv, ← htail_val]
        have hs_d : Summable (fun n : ℕ => bCoeff J' k (muOfS S) (n + 2) * z ^ (n + 1)) :=
          htail_sum.of_norm_bounded hterm
        exact (norm_tsum_le_tsum_norm hs_d.norm).trans
          (Summable.tsum_le_tsum hterm hs_d.norm htail_sum)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun ξ => 1 - (16 * C / 3) * (r * Real.exp (muOfS S * ξ)))
        (h := fun ξ => 1 + (16 * C / 3) * (r * Real.exp (muOfS S * ξ)))
        (by simpa using tendsto_const_nhds.sub (hz0.const_mul (16 * C / 3)))
        (by simpa using tendsto_const_nhds.add (hz0.const_mul (16 * C / 3)))
        ?_ ?_
      · filter_upwards [eventually_le_atBot (0 : ℝ)] with ξ hξ
        have hz := hzr_le S hS ξ hξ
        linarith [(abs_le.mp (hbd _ hz.1 hz.2)).1]
      · filter_upwards [eventually_le_atBot (0 : ℝ)] with ξ hξ
        have hz := hzr_le S hS ξ hξ
        linarith [(abs_le.mp (hbd _ hz.1 hz.2)).2]
    have hshift : Tendsto (fun ξ =>
        waveSeries J' k (muOfS S) (r * Real.exp (muOfS S * (ξ - 1))) /
          (r * Real.exp (muOfS S * (ξ - 1)))) atBot (𝓝 1) :=
      hratio_one.comp (tendsto_id.atBot_add tendsto_const_nhds)
    have hquot : Tendsto (fun ξ =>
        waveSeries J' k (muOfS S) (r * Real.exp (muOfS S * (ξ - 1))) /
          waveSeries J' k (muOfS S) (r * Real.exp (muOfS S * ξ))) atBot
        (𝓝 (Real.exp (-muOfS S))) := by
      have heq : (fun ξ =>
          waveSeries J' k (muOfS S) (r * Real.exp (muOfS S * (ξ - 1))) /
            waveSeries J' k (muOfS S) (r * Real.exp (muOfS S * ξ))) =ᶠ[atBot]
          fun ξ =>
            (waveSeries J' k (muOfS S) (r * Real.exp (muOfS S * (ξ - 1))) /
              (r * Real.exp (muOfS S * (ξ - 1)))) /
            (waveSeries J' k (muOfS S) (r * Real.exp (muOfS S * ξ)) /
              (r * Real.exp (muOfS S * ξ))) * Real.exp (-muOfS S) := by
        filter_upwards [eventually_le_atBot (0 : ℝ)] with ξ hξ
        have hz := hzr_le S hS ξ hξ
        have hzm := hzr_le S hS (ξ - 1) (by linarith)
        have hfpos : 0 < waveSeries J' k (muOfS S) (r * Real.exp (muOfS S * ξ)) := by
          linarith [(abs_le.mp (hF_sub_z S hS _ hz.1 hz.2)).1, hz.1]
        have hratio_z : r * Real.exp (muOfS S * (ξ - 1)) / (r * Real.exp (muOfS S * ξ)) =
            Real.exp (-muOfS S) := by
          rw [mul_div_mul_left _ _ hr_pos.ne', ← Real.exp_sub]
          congr 1; ring
        rw [← hratio_z]
        field_simp [hz.1.ne', hzm.1.ne', hfpos.ne']
      exact Tendsto.congr' heq.symm
        (by simpa using (hshift.div hratio_one (by norm_num)).mul_const (Real.exp (-muOfS S)))
    have hfinal : (fun ξ =>
        (waveSeries J' k (muOfS S) (r * Real.exp (muOfS S * ξ)) -
          waveSeries J' k (muOfS S) (r * Real.exp (muOfS S * (ξ - 1)))) /
        waveSeries J' k (muOfS S) (r * Real.exp (muOfS S * ξ))) =ᶠ[atBot]
        fun ξ => 1 - waveSeries J' k (muOfS S) (r * Real.exp (muOfS S * (ξ - 1))) /
          waveSeries J' k (muOfS S) (r * Real.exp (muOfS S * ξ)) := by
      filter_upwards [eventually_le_atBot (0 : ℝ)] with ξ hξ
      have hz := hzr_le S hS ξ hξ
      have hfpos : 0 < waveSeries J' k (muOfS S) (r * Real.exp (muOfS S * ξ)) := by
        linarith [(abs_le.mp (hF_sub_z S hS _ hz.1 hz.2)).1, hz.1]
      rw [sub_div, div_self hfpos.ne']
    exact Tendsto.congr' hfinal.symm (by simpa [hμeq] using tendsto_const_nhds.sub hquot)
  · -- HasDerivAt f (deriv f ξ) ξ
    intro S hS ξ hξ
    have h := hf_der S hS ξ hξ
    rwa [h.deriv]
  · -- Exact ODE (T) on ξ ≤ 0
    intro S hS ξ hξ
    have hS0 : 0 < S := hS₁.trans_le hS.1
    have hS1 : S < 1 := hS.2.trans_lt hS₂
    obtain ⟨hμ0, hμeq⟩ := muOfS_spec hS0 hS1
    set μ := muOfS S
    set z := r * Real.exp (μ * ξ)
    have hz := hzr_le S hS ξ hξ
    have hzm : r * Real.exp (μ * (ξ - 1)) = Real.exp (-μ) * z := by
      dsimp [z]; rw [mul_sub, mul_one, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]; ring
    have hsum_z : Summable (fun n : ℕ => bCoeff J' k μ n * z ^ n) :=
      summable_waveSeries hJ'0.le hk hμ0 hη_pos (hη_le S hS)
        (by rw [abs_of_pos hz.1]; linarith [hz.2])
    have hsum_zm : Summable (fun n : ℕ => bCoeff J' k μ n * (Real.exp (-μ) * z) ^ n) :=
      summable_waveSeries hJ'0.le hk hμ0 hη_pos (hη_le S hS) (by
        rw [abs_of_pos (mul_pos (Real.exp_pos _) hz.1)]
        have : Real.exp (-μ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        nlinarith [hz.1, hz.2])
    have hsum_z' : Summable (fun n : ℕ => (n : ℝ) * bCoeff J' k μ n * z ^ (n - 1)) :=
      hsum_F' S hS z (by rw [abs_of_pos hz.1]; exact hz.2)
    have hnorm_sum : Summable (fun n : ℕ => ‖bCoeff J' k μ n * z ^ n‖) := by
      have hgeom : Summable (fun n : ℕ => 4 * z * (1 / 4 : ℝ) ^ n) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (4 * z)
      refine hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
      cases n with
      | zero => simp [bCoeff]; linarith [hz.1]
      | succ n =>
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz.1]
        have hbn : |bCoeff J' k μ (n + 1)| ≤ (4 * C) ^ n := by
          simpa [C] using abs_bCoeff_le_pow hJ'0.le hk hμ0 hη_pos (hη_le S hS) (Nat.succ_pos n)
        have h4Cz : 4 * C * z ≤ 1 / 4 := by nlinarith [hz.2, h4Cr_le]
        calc |bCoeff J' k μ (n + 1)| * z ^ (n + 1)
            ≤ (4 * C) ^ n * z ^ (n + 1) := by gcongr
          _ = z * (4 * C * z) ^ n := by rw [mul_pow, pow_succ']; ring
          _ ≤ z * (1 / 4) ^ n := by gcongr
          _ = 4 * z * (1 / 4) ^ (n + 1) := by rw [pow_succ]; ring
    have hnorm_hsum : Summable (fun n : ℕ => ‖bCoeff J' k μ n * hSeq μ n * z ^ n‖) :=
      hnorm_sum.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (hSeq_nonneg hμ0 n)]
        have hle : hSeq μ n ≤ 1 := (hSeq_lt_one μ n).le
        calc |bCoeff J' k μ n| * hSeq μ n * |z ^ n|
            ≤ |bCoeff J' k μ n| * 1 * |z ^ n| := by gcongr
          _ = |bCoeff J' k μ n| * |z ^ n| := by ring
    have hnorm_ksum : Summable (fun n : ℕ => ‖(k * hSeq μ n - 1) * bCoeff J' k μ n * z ^ n‖) :=
      (hnorm_sum.mul_left (k + 1)).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
        have hbd : |k * hSeq μ n - 1| ≤ k + 1 := by
          rw [abs_le]
          have h0 := hSeq_nonneg hμ0 n
          have h1 := (hSeq_lt_one μ n).le
          constructor <;> nlinarith
        calc |k * hSeq μ n - 1| * |bCoeff J' k μ n| * |z ^ n|
            ≤ (k + 1) * |bCoeff J' k μ n| * |z ^ n| := by gcongr
          _ = (k + 1) * (|bCoeff J' k μ n| * |z ^ n|) := by ring
    have hd_eq : waveSeries J' k μ z - waveSeries J' k μ (Real.exp (-μ) * z) =
        ∑' n : ℕ, bCoeff J' k μ n * hSeq μ n * z ^ n := by
      unfold waveSeries
      rw [← hsum_z.tsum_sub hsum_zm]
      congr 1; ext n; rw [mul_pow (Real.exp (-μ)) z n, ← Real.exp_nat_mul]
      simp only [hSeq]
      rw [show (n : ℝ) * -μ = -(n : ℝ) * μ by ring]
      ring
    have hlhs_eq : S * deriv (fun x => waveSeries J' k μ (r * Real.exp (μ * x))) ξ =
        ∑' n : ℕ, (n : ℝ) * hSeq μ 1 * bCoeff J' k μ n * z ^ n := by
      rw [(hf_der S hS ξ hξ).deriv]
      unfold waveSeriesDeriv
      have : S * ((∑' n : ℕ, (n : ℝ) * bCoeff J' k μ n * z ^ (n - 1)) * (μ * z)) =
          ∑' n : ℕ, (S * μ) * ((n : ℝ) * bCoeff J' k μ n * z ^ (n - 1) * z) := by
        rw [show S * ((∑' n : ℕ, (n : ℝ) * bCoeff J' k μ n * z ^ (n - 1)) * (μ * z)) =
            (S * μ) * ((∑' n : ℕ, (n : ℝ) * bCoeff J' k μ n * z ^ (n - 1)) * z) by ring,
          ← tsum_mul_right, ← tsum_mul_left]
      rw [this]
      congr 1; ext n
      cases n with
      | zero => simp
      | succ n =>
        rw [show hSeq μ 1 = S * μ by simpa [hSeq] using hμeq.symm]
        simp only [Nat.add_sub_cancel, pow_succ]; ring
    have hq_eq : 1 - J' * ((1 - k) * waveSeries J' k μ z +
          k * waveSeries J' k μ (Real.exp (-μ) * z)) =
        1 + J' * ∑' n : ℕ, (k * hSeq μ n - 1) * bCoeff J' k μ n * z ^ n := by
      have hlin : (1 - k) * waveSeries J' k μ z + k * waveSeries J' k μ (Real.exp (-μ) * z) =
          -(∑' n : ℕ, (k * hSeq μ n - 1) * bCoeff J' k μ n * z ^ n) := by
        unfold waveSeries
        rw [← tsum_mul_left, ← tsum_mul_left,
          ← (hsum_z.mul_left (1 - k)).tsum_add (hsum_zm.mul_left k), ← tsum_neg]
        congr 1; ext n; rw [mul_pow (Real.exp (-μ)) z n, ← Real.exp_nat_mul]
        simp only [hSeq]
        rw [show (n : ℝ) * -μ = -(n : ℝ) * μ by ring]
        ring
      rw [hlin]; ring
    have hprod_eq : (∑' n : ℕ, (k * hSeq μ n - 1) * bCoeff J' k μ n * z ^ n) *
          (∑' n : ℕ, bCoeff J' k μ n * hSeq μ n * z ^ n) =
        ∑' n : ℕ, ∑ a ∈ Finset.range (n + 1),
          ((k * hSeq μ a - 1) * bCoeff J' k μ a * z ^ a) *
          (bCoeff J' k μ (n - a) * hSeq μ (n - a) * z ^ (n - a)) :=
      tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hnorm_ksum hnorm_hsum
    have hsum_prod : Summable (fun n : ℕ => J' * ∑ a ∈ Finset.range (n + 1),
        ((k * hSeq μ a - 1) * bCoeff J' k μ a * z ^ a) *
        (bCoeff J' k μ (n - a) * hSeq μ (n - a) * z ^ (n - a))) := by
      refine Summable.mul_left J' ?_
      have hs_norm : Summable (fun n : ℕ => ∑ a ∈ Finset.range (n + 1),
          ‖((k * hSeq μ a - 1) * bCoeff J' k μ a * z ^ a) *
           (bCoeff J' k μ (n - a) * hSeq μ (n - a) * z ^ (n - a))‖) := by
        refine summable_of_sum_range_le
          (c := (∑' n, ‖(k * hSeq μ n - 1) * bCoeff J' k μ n * z ^ n‖) *
                (∑' n, ‖bCoeff J' k μ n * hSeq μ n * z ^ n‖))
          (fun n => Finset.sum_nonneg fun _ _ => norm_nonneg _) fun N => ?_
        have hsub : (Finset.range N).biUnion (fun n => (Finset.range (n + 1)).image
            (fun a => (a, n - a))) ⊆ Finset.range N ×ˢ Finset.range N := by
          intro p hp
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_product] at hp ⊢
          obtain ⟨n, hn, a, ha, rfl⟩ := hp; omega
        calc ∑ n ∈ Finset.range N, ∑ a ∈ Finset.range (n + 1),
              ‖((k * hSeq μ a - 1) * bCoeff J' k μ a * z ^ a) *
               (bCoeff J' k μ (n - a) * hSeq μ (n - a) * z ^ (n - a))‖
            = ∑ n ∈ Finset.range N, ∑ a ∈ Finset.range (n + 1),
                ‖(k * hSeq μ a - 1) * bCoeff J' k μ a * z ^ a‖ *
                ‖bCoeff J' k μ (n - a) * hSeq μ (n - a) * z ^ (n - a)‖ := by
              congr 1; ext n; congr 1; ext a; exact norm_mul _ _
          _ ≤ ∑ p ∈ Finset.range N ×ˢ Finset.range N,
                ‖(k * hSeq μ p.1 - 1) * bCoeff J' k μ p.1 * z ^ p.1‖ *
                ‖bCoeff J' k μ p.2 * hSeq μ p.2 * z ^ p.2‖ := by
              rw [show (∑ n ∈ Finset.range N, ∑ a ∈ Finset.range (n + 1),
                  ‖(k * hSeq μ a - 1) * bCoeff J' k μ a * z ^ a‖ *
                  ‖bCoeff J' k μ (n - a) * hSeq μ (n - a) * z ^ (n - a)‖) =
                  ∑ p ∈ (Finset.range N).biUnion (fun n => (Finset.range (n + 1)).image
                    (fun a => (a, n - a))),
                  ‖(k * hSeq μ p.1 - 1) * bCoeff J' k μ p.1 * z ^ p.1‖ *
                  ‖bCoeff J' k μ p.2 * hSeq μ p.2 * z ^ p.2‖ by
                rw [Finset.sum_biUnion]
                · congr 1; ext n
                  rw [Finset.sum_image]
                  intro a ha b hb hab
                  have := congrArg Prod.fst hab; exact this
                · intro n₁ _ n₂ _ hne
                  refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
                  simp only [Finset.mem_image, Finset.mem_range] at hp1 hp2
                  obtain ⟨a₁, ha₁, rfl⟩ := hp1
                  obtain ⟨a₂, ha₂, heq⟩ := hp2
                  have h1 : a₁ = a₂ := (congrArg Prod.fst heq).symm
                  have h2 : n₁ - a₁ = n₂ - a₂ := (congrArg Prod.snd heq).symm
                  omega]
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
                mul_nonneg (norm_nonneg _) (norm_nonneg _)
          _ = (∑ a ∈ Finset.range N, ‖(k * hSeq μ a - 1) * bCoeff J' k μ a * z ^ a‖) *
              (∑ b ∈ Finset.range N, ‖bCoeff J' k μ b * hSeq μ b * z ^ b‖) := by
              rw [Finset.sum_mul_sum, ← Finset.sum_product']
          _ ≤ (∑' n, ‖(k * hSeq μ n - 1) * bCoeff J' k μ n * z ^ n‖) *
              (∑' n, ‖bCoeff J' k μ n * hSeq μ n * z ^ n‖) :=
              mul_le_mul (hnorm_ksum.sum_le_tsum _ fun _ _ => norm_nonneg _)
                (hnorm_hsum.sum_le_tsum _ fun _ _ => norm_nonneg _)
                (Finset.sum_nonneg fun _ _ => norm_nonneg _)
                (tsum_nonneg fun _ => norm_nonneg _)
      exact hs_norm.of_norm_bounded fun n => by
        rw [Real.norm_eq_abs]; exact Finset.abs_sum_le_sum_abs _ _
    have hsum_h : Summable (fun n : ℕ => bCoeff J' k μ n * hSeq μ n * z ^ n) :=
      hnorm_hsum.of_norm
    have hterm_zero : (∑ a ∈ Finset.range 1,
        ((k * hSeq μ a - 1) * bCoeff J' k μ a * z ^ a) *
        (bCoeff J' k μ (0 - a) * hSeq μ (0 - a) * z ^ (0 - a))) = 0 := by simp [bCoeff, hSeq]
    dsimp only []
    rw [hzm, hlhs_eq, hq_eq, hd_eq, add_mul, one_mul, mul_assoc, hprod_eq,
      ← tsum_mul_left, ← hsum_h.tsum_add hsum_prod]
    congr 1; ext n
    match n with
    | 0 => simp [bCoeff, hSeq]
    | 1 => simp [bCoeff, hSeq, Finset.sum_range_succ]
    | n + 2 =>
      have hterm : (∑ a ∈ Finset.range (n + 3),
          ((k * hSeq μ a - 1) * bCoeff J' k μ a * z ^ a) *
          (bCoeff J' k μ (n + 2 - a) * hSeq μ (n + 2 - a) * z ^ (n + 2 - a))) =
          (∑ a ∈ Finset.Icc 1 (n + 1),
            (k * hSeq μ a - 1) * bCoeff J' k μ a * bCoeff J' k μ (n + 2 - a) *
              hSeq μ (n + 2 - a)) * z ^ (n + 2) := by
        rw [Finset.sum_mul]
        have hsub : Finset.Icc 1 (n + 1) ⊆ Finset.range (n + 3) := by
          intro a ha; simp only [Finset.mem_Icc, Finset.mem_range] at ha ⊢; omega
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun a ha => ?_
          have hle : a ≤ n + 2 := by have := (Finset.mem_Icc.mp ha).2; omega
          have hpow : z ^ a * z ^ (n + 2 - a) = z ^ (n + 2) := by
            rw [← pow_add, Nat.add_sub_cancel' hle]
          calc ((k * hSeq μ a - 1) * bCoeff J' k μ a * z ^ a) *
                (bCoeff J' k μ (n + 2 - a) * hSeq μ (n + 2 - a) * z ^ (n + 2 - a))
              = (k * hSeq μ a - 1) * bCoeff J' k μ a * bCoeff J' k μ (n + 2 - a) *
                hSeq μ (n + 2 - a) * (z ^ a * z ^ (n + 2 - a)) := by ring
            _ = _ := by rw [hpow]
        · intro a ha hnot
          simp only [Finset.mem_range, Finset.mem_Icc, not_and_or, not_le] at ha hnot
          rcases hnot with h0 | hhi
          · have ha0 : a = 0 := by omega
            subst ha0; simp [bCoeff]
          · have ha_eq : a = n + 2 := by omega
            subst ha_eq; simp [bCoeff]
      rw [hterm]
      have hden_ne : ((n + 2 : ℕ) : ℝ) * hSeq μ 1 - hSeq μ (n + 2) ≠ 0 :=
        (hSeq_denom_pos hμ0 (by omega)).ne'
      have hrec := bCoeff_succ_succ J' k μ n
      have hmul : (((n + 2 : ℕ) : ℝ) * hSeq μ 1 - hSeq μ (n + 2)) * bCoeff J' k μ (n + 2) =
          J' * ∑ a ∈ Finset.Icc 1 (n + 1),
            (k * hSeq μ a - 1) * bCoeff J' k μ a * bCoeff J' k μ (n + 2 - a) *
              hSeq μ (n + 2 - a) := by
        rw [hrec]
        have hico : Finset.Ico 1 (n + 2) = Finset.Icc 1 (n + 1) := by ext x; simp; omega
        rw [hico]; field_simp [hden_ne]
      have hrhs_eq : (bCoeff J' k μ (n + 2) * hSeq μ (n + 2) +
              J' * ∑ a ∈ Finset.Icc 1 (n + 1),
                (k * hSeq μ a - 1) * bCoeff J' k μ a * bCoeff J' k μ (n + 2 - a) *
                  hSeq μ (n + 2 - a)) * z ^ (n + 2) =
          bCoeff J' k μ (n + 2) * hSeq μ (n + 2) * z ^ (n + 2) +
          J' * ((∑ a ∈ Finset.Icc 1 (n + 1),
                (k * hSeq μ a - 1) * bCoeff J' k μ a * bCoeff J' k μ (n + 2 - a) *
                  hSeq μ (n + 2 - a)) * z ^ (n + 2)) := by ring
      rw [← hrhs_eq]
      calc ((n + 2 : ℕ) : ℝ) * hSeq μ 1 * bCoeff J' k μ (n + 2) * z ^ (n + 2)
          = (bCoeff J' k μ (n + 2) * hSeq μ (n + 2) +
              (((n + 2 : ℕ) : ℝ) * hSeq μ 1 - hSeq μ (n + 2)) * bCoeff J' k μ (n + 2)) *
              z ^ (n + 2) := by ring
        _ = (bCoeff J' k μ (n + 2) * hSeq μ (n + 2) +
              J' * ∑ a ∈ Finset.Icc 1 (n + 1),
                (k * hSeq μ a - 1) * bCoeff J' k μ a * bCoeff J' k μ (n + 2 - a) *
                  hSeq μ (n + 2 - a)) * z ^ (n + 2) := by rw [hmul]
  · -- Uniform continuity in S on (-∞, 0]
    intro S hS ε hε
    -- Pick N so that ∑_{n ≥ N} r * (1/4)^n < ε / 4
    have hgeom_sum : Summable (fun n : ℕ => 4 * r * (1 / 4 : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (4 * r)
    have htail_tend : Tendsto (fun N : ℕ => ∑' n : ℕ, 4 * r * (1 / 4 : ℝ) ^ (n + N)) atTop (𝓝 0) := by
      have : (fun N : ℕ => ∑' n : ℕ, 4 * r * (1 / 4 : ℝ) ^ (n + N)) =
          fun N => (16 / 3 * r) * (1 / 4 : ℝ) ^ N := by
        ext N
        have heq : (fun n : ℕ => 4 * r * (1 / 4 : ℝ) ^ (n + N)) =
            fun n => (4 * r * (1 / 4 : ℝ) ^ N) * (1 / 4 : ℝ) ^ n := by
          ext n; rw [pow_add]; ring
        rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring
      rw [this]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num)).const_mul (16 / 3 * r)
    obtain ⟨N, hN⟩ := (htail_tend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 4))).exists
    -- For each n < N, S' ↦ bCoeff J' k (muOfS S') n is continuous at S
    have hb_cont : ∀ n : ℕ, ContinuousOn (fun S' => bCoeff J' k (muOfS S') n) (Icc S₁ S₂) := by
      intro n
      refine (bCoeff_continuousOn_mu J' k n).comp ?_ ?_
      · exact muOfS_continuousOn.mono fun S' hS' => ⟨hS₁.trans_le hS'.1, hS'.2.trans_lt hS₂⟩
      · intro S' hS'; exact (muOfS_spec (hS₁.trans_le hS'.1) (hS'.2.trans_lt hS₂)).1
    have hfin_cont : ∀ n : ℕ, ∃ δn > 0, ∀ S' ∈ Icc S₁ S₂, |S' - S| < δn →
        ∀ ξ ≤ 0, |bCoeff J' k (muOfS S') n * (r * Real.exp (muOfS S' * ξ)) ^ n -
                  bCoeff J' k (muOfS S) n * (r * Real.exp (muOfS S * ξ)) ^ n| <
          ε / (2 * ((N : ℝ) + 1)) := by
      intro n
      set target := ε / (2 * ((N : ℝ) + 1))
      have htarget_pos : 0 < target := by positivity
      -- Triangle inequality: |b' * z'^n - b * z^n| ≤ |b' - b| * r^n + (4C)^{n-1} * |z'^n - z^n|
      -- And |exp(n μ' ξ) - exp(n μ ξ)| ≤ n * |μ' - μ| / μ_min for all ξ ≤ 0!
      have hexp_diff : ∀ μ' μ : ℝ, μ_min ≤ μ' → μ_min ≤ μ → ∀ ξ ≤ 0,
          |Real.exp ((n : ℝ) * μ' * ξ) - Real.exp ((n : ℝ) * μ * ξ)| ≤
            ((n : ℝ) / μ_min) * |μ' - μ| := by
        intro μ' μ hμ' hμ ξ hξ
        cases n with
        | zero => simp
        | succ m =>
          have hmv : ∃ c, |Real.exp (((m + 1 : ℕ) : ℝ) * μ' * ξ) -
              Real.exp (((m + 1 : ℕ) : ℝ) * μ * ξ)| =
              |Real.exp c| * |((m + 1 : ℕ) : ℝ) * (μ' - μ) * ξ| ∧ c ≤ ((m + 1 : ℕ) : ℝ) * μ_min * ξ := by
            by_cases heq : μ' = μ
            · exact ⟨((m + 1 : ℕ) : ℝ) * μ_min * ξ, by subst heq; simp, le_rfl⟩
            · have hlt_or : μ' < μ ∨ μ < μ' := lt_or_gt_of_ne heq
              rcases hlt_or with hlt | hlt
              · have hmv1 := exists_hasDerivAt_eq_slope (fun t : ℝ => Real.exp (((m + 1 : ℕ) : ℝ) * t * ξ))
                  (fun t : ℝ => Real.exp (((m + 1 : ℕ) : ℝ) * t * ξ) * (((m + 1 : ℕ) : ℝ) * ξ))
                  hlt
                  (by fun_prop)
                  (fun t _ => ((Real.hasDerivAt_exp _).comp t
                    (((hasDerivAt_id t).const_mul ((m + 1 : ℕ) : ℝ)).mul_const ξ)).congr_deriv
                      (by simp only [id_eq]; ring))
                obtain ⟨t, ht, hteq⟩ := hmv1
                refine ⟨((m + 1 : ℕ) : ℝ) * t * ξ, ?_, ?_⟩
                · have hne : μ - μ' ≠ 0 := by linarith
                  have hsub : Real.exp (((m + 1 : ℕ) : ℝ) * μ * ξ) -
                      Real.exp (((m + 1 : ℕ) : ℝ) * μ' * ξ) =
                      Real.exp (((m + 1 : ℕ) : ℝ) * t * ξ) * (((m + 1 : ℕ) : ℝ) * ξ) * (μ - μ') := by
                    have h := (eq_div_iff hne).mp hteq
                    linarith
                  rw [abs_sub_comm, hsub, abs_mul, abs_mul, mul_assoc]
                  congr 1; rw [show (μ - μ') = -(μ' - μ) by ring]
                  simp only [abs_mul, abs_neg]; ring
                · have htge : μ_min ≤ t := hμ'.trans ht.1.le
                  have hpos : 0 ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg (m + 1)
                  have hm1 : ((m + 1 : ℕ) : ℝ) * μ_min ≤ ((m + 1 : ℕ) : ℝ) * t :=
                    mul_le_mul_of_nonneg_left htge hpos
                  exact mul_le_mul_of_nonpos_right hm1 hξ
              · have hmv2 := exists_hasDerivAt_eq_slope (fun t : ℝ => Real.exp (((m + 1 : ℕ) : ℝ) * t * ξ))
                  (fun t : ℝ => Real.exp (((m + 1 : ℕ) : ℝ) * t * ξ) * (((m + 1 : ℕ) : ℝ) * ξ))
                  hlt
                  (by fun_prop)
                  (fun t _ => ((Real.hasDerivAt_exp _).comp t
                    (((hasDerivAt_id t).const_mul ((m + 1 : ℕ) : ℝ)).mul_const ξ)).congr_deriv
                      (by simp only [id_eq]; ring))
                obtain ⟨t, ht, hteq⟩ := hmv2
                refine ⟨((m + 1 : ℕ) : ℝ) * t * ξ, ?_, ?_⟩
                · have hne : μ' - μ ≠ 0 := by linarith
                  have hsub : Real.exp (((m + 1 : ℕ) : ℝ) * μ' * ξ) -
                      Real.exp (((m + 1 : ℕ) : ℝ) * μ * ξ) =
                      Real.exp (((m + 1 : ℕ) : ℝ) * t * ξ) * (((m + 1 : ℕ) : ℝ) * ξ) * (μ' - μ) := by
                    have h := (eq_div_iff hne).mp hteq
                    linarith
                  rw [hsub, abs_mul, abs_mul, mul_assoc]
                  congr 1; simp only [abs_mul]; ring
                · have htge : μ_min ≤ t := hμ.trans ht.1.le
                  have hpos : 0 ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg (m + 1)
                  have hm1 : ((m + 1 : ℕ) : ℝ) * μ_min ≤ ((m + 1 : ℕ) : ℝ) * t :=
                    mul_le_mul_of_nonneg_left htge hpos
                  exact mul_le_mul_of_nonpos_right hm1 hξ
          obtain ⟨c, hceq, hcle⟩ := hmv
          rw [hceq, abs_of_pos (Real.exp_pos c), abs_mul, abs_mul,
            abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonpos hξ]
          have hbound : Real.exp c * (((m + 1 : ℕ) : ℝ) * (-ξ)) ≤ ((m + 1 : ℕ) : ℝ) / μ_min := by
            have h1 : Real.exp c ≤ Real.exp (((m + 1 : ℕ) : ℝ) * μ_min * ξ) := Real.exp_le_exp.mpr hcle
            have h2 : ((m + 1 : ℕ) : ℝ) * μ_min * (-ξ) + 1 ≤
                Real.exp (((m + 1 : ℕ) : ℝ) * μ_min * (-ξ)) := Real.add_one_le_exp _
            have h3 : (((m + 1 : ℕ) : ℝ) * μ_min * (-ξ)) *
                Real.exp (((m + 1 : ℕ) : ℝ) * μ_min * ξ) ≤ 1 := by
              have hpos : 0 < Real.exp (((m + 1 : ℕ) : ℝ) * μ_min * (-ξ)) := Real.exp_pos _
              have hmul : (((m + 1 : ℕ) : ℝ) * μ_min * (-ξ)) *
                  Real.exp (((m + 1 : ℕ) : ℝ) * μ_min * ξ) ≤
                  Real.exp (((m + 1 : ℕ) : ℝ) * μ_min * (-ξ)) *
                  Real.exp (((m + 1 : ℕ) : ℝ) * μ_min * ξ) :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
              rw [← Real.exp_add] at hmul
              have : ((m + 1 : ℕ) : ℝ) * μ_min * (-ξ) + ((m + 1 : ℕ) : ℝ) * μ_min * ξ = 0 := by ring
              rw [this, Real.exp_zero] at hmul
              exact hmul
            have h4 : Real.exp c * (((m + 1 : ℕ) : ℝ) * (-ξ)) ≤
                Real.exp (((m + 1 : ℕ) : ℝ) * μ_min * ξ) * (((m + 1 : ℕ) : ℝ) * (-ξ)) :=
              mul_le_mul_of_nonneg_right h1 (mul_nonneg (Nat.cast_nonneg _) (by linarith))
            have h5 : Real.exp (((m + 1 : ℕ) : ℝ) * μ_min * ξ) * (((m + 1 : ℕ) : ℝ) * (-ξ)) ≤
                1 / μ_min := by
              rw [le_div_iff₀ hμ_min_pos]; linarith
            calc Real.exp c * (((m + 1 : ℕ) : ℝ) * (-ξ))
                ≤ 1 / μ_min := h4.trans h5
              _ ≤ ((m + 1 : ℕ) : ℝ) / μ_min :=
                  div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_pos m) hμ_min_pos.le
          calc Real.exp c * (((m + 1 : ℕ) : ℝ) * |μ' - μ| * (-ξ))
              = (Real.exp c * (((m + 1 : ℕ) : ℝ) * (-ξ))) * |μ' - μ| := by ring
            _ ≤ (((m + 1 : ℕ) : ℝ) / μ_min) * |μ' - μ| :=
                mul_le_mul_of_nonneg_right hbound (abs_nonneg _)
      have hbc := Metric.continuousOn_iff.mp (hb_cont n) S hS
        (target / (2 * (r ^ n + 1))) (by positivity)
      obtain ⟨δb, hδb_pos, hδb⟩ := hbc
      set B_n := (4 * C) ^ (n - 1) * r ^ n * ((n : ℝ) / μ_min) + 1
      have hB_pos : 0 < B_n := by positivity
      have hμc := Metric.continuousOn_iff.mp
        (muOfS_continuousOn.mono (fun (S' : ℝ) (hS' : S' ∈ Icc S₁ S₂) =>
          ⟨hS₁.trans_le hS'.1, hS'.2.trans_lt hS₂⟩))
        S hS (target / (2 * B_n)) (by positivity)
      obtain ⟨δμ, hδμ_pos, hδμ⟩ := hμc
      refine ⟨min δb δμ, lt_min hδb_pos hδμ_pos, fun S' hS' hdist ξ hξ => ?_⟩
      have hb_d : |bCoeff J' k (muOfS S') n - bCoeff J' k (muOfS S) n| <
          target / (2 * (r ^ n + 1)) := by
        simpa [Real.dist_eq] using hδb S' hS' (by
          rw [Real.dist_eq]; exact hdist.trans_le (min_le_left _ _))
      have hμ_d : |muOfS S' - muOfS S| < target / (2 * B_n) := by
        simpa [Real.dist_eq] using hδμ S' hS' (by
          rw [Real.dist_eq]; exact hdist.trans_le (min_le_right _ _))
      have hμ0_S : 0 < muOfS S := (muOfS_spec (hS₁.trans_le hS.1) (hS.2.trans_lt hS₂)).1
      have h1 : (r * Real.exp (muOfS S' * ξ)) ^ n = r ^ n * Real.exp ((n : ℝ) * muOfS S' * ξ) := by
        rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
      have h2 : (r * Real.exp (muOfS S * ξ)) ^ n = r ^ n * Real.exp ((n : ℝ) * muOfS S * ξ) := by
        rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
      rw [h1, h2]
      have hterm1 : |(bCoeff J' k (muOfS S') n - bCoeff J' k (muOfS S) n) *
          (r ^ n * Real.exp ((n : ℝ) * muOfS S' * ξ))| < target / 2 := by
        have hμ0' : 0 < muOfS S' := (muOfS_spec (hS₁.trans_le hS'.1) (hS'.2.trans_lt hS₂)).1
        have hexp1 : Real.exp ((n : ℝ) * muOfS S' * ξ) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (Nat.cast_nonneg n) hμ0'.le) hξ)
        rw [abs_mul, abs_of_pos (mul_pos (pow_pos hr_pos n) (Real.exp_pos _))]
        calc |bCoeff J' k (muOfS S') n - bCoeff J' k (muOfS S) n| *
              (r ^ n * Real.exp ((n : ℝ) * muOfS S' * ξ))
            ≤ |bCoeff J' k (muOfS S') n - bCoeff J' k (muOfS S) n| * r ^ n :=
              mul_le_mul_of_nonneg_left
                (mul_le_of_le_one_right (pow_nonneg hr_pos.le n) hexp1) (abs_nonneg _)
          _ ≤ |bCoeff J' k (muOfS S') n - bCoeff J' k (muOfS S) n| * (r ^ n + 1) := by
              gcongr; linarith
          _ < (target / (2 * (r ^ n + 1))) * (r ^ n + 1) := by gcongr
          _ = target / 2 := by field_simp [show (r ^ n + 1 : ℝ) ≠ 0 by positivity]
      have hterm2 : |bCoeff J' k (muOfS S) n *
          (r ^ n * (Real.exp ((n : ℝ) * muOfS S' * ξ) - Real.exp ((n : ℝ) * muOfS S * ξ)))| <
          target / 2 := by
        cases n with
        | zero => simp [bCoeff]; linarith
        | succ m =>
          have hbn : |bCoeff J' k (muOfS S) (m + 1)| ≤ (4 * C) ^ m := by
            simpa [C] using abs_bCoeff_le_pow hJ'0.le hk hμ0_S hη_pos (hη_le S hS) (Nat.succ_pos m)
          have hed := hexp_diff (muOfS S') (muOfS S) (hμ_le S' hS').1 (hμ_le S hS).1 ξ hξ
          rw [abs_mul, abs_mul, abs_of_pos (pow_pos hr_pos (m + 1))]
          calc |bCoeff J' k (muOfS S) (m + 1)| *
                (r ^ (m + 1) * |Real.exp (((m + 1 : ℕ) : ℝ) * muOfS S' * ξ) -
                  Real.exp (((m + 1 : ℕ) : ℝ) * muOfS S * ξ)|)
              ≤ (4 * C) ^ m * (r ^ (m + 1) * (((m + 1 : ℕ) : ℝ) / μ_min * |muOfS S' - muOfS S|)) := by
                gcongr
            _ = ((4 * C) ^ m * r ^ (m + 1) * (((m + 1 : ℕ) : ℝ) / μ_min)) * |muOfS S' - muOfS S| := by ring
            _ ≤ B_n * |muOfS S' - muOfS S| := by
                apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
                dsimp [B_n]; linarith
            _ < B_n * (target / (2 * B_n)) := by gcongr
            _ = target / 2 := by field_simp [hB_pos.ne']
      have htri : bCoeff J' k (muOfS S') n * (r ^ n * Real.exp ((n : ℝ) * muOfS S' * ξ)) -
            bCoeff J' k (muOfS S) n * (r ^ n * Real.exp ((n : ℝ) * muOfS S * ξ)) =
          (bCoeff J' k (muOfS S') n - bCoeff J' k (muOfS S) n) *
            (r ^ n * Real.exp ((n : ℝ) * muOfS S' * ξ)) +
          bCoeff J' k (muOfS S) n *
            (r ^ n * (Real.exp ((n : ℝ) * muOfS S' * ξ) - Real.exp ((n : ℝ) * muOfS S * ξ))) := by
        ring
      rw [htri]
      calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
        _ < target / 2 + target / 2 := add_lt_add hterm1 hterm2
        _ = target := by ring
    choose δf hδf_pos hδf using hfin_cont
    set δ := if hN0 : N = 0 then (1 : ℝ) else
      (Finset.range N).inf' (Finset.nonempty_range_iff.mpr hN0) δf
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      split_ifs with hN0
      · norm_num
      · exact (Finset.lt_inf'_iff _).mpr fun n _ => hδf_pos n
    refine ⟨δ, hδ_pos, fun S' hS' hdist ξ hξ => ?_⟩
    have hμ0_S : 0 < muOfS S := (muOfS_spec (hS₁.trans_le hS.1) (hS.2.trans_lt hS₂)).1
    have hμ0' : 0 < muOfS S' := (muOfS_spec (hS₁.trans_le hS'.1) (hS'.2.trans_lt hS₂)).1
    have hz_S := hzr_le S hS ξ hξ
    have hz_S' := hzr_le S' hS' ξ hξ
    have hs_S := summable_waveSeries hJ'0.le hk hμ0_S hη_pos (hη_le S hS)
      (by rw [abs_of_pos hz_S.1]; linarith [hz_S.2])
    have hs_S' := summable_waveSeries hJ'0.le hk hμ0' hη_pos (hη_le S' hS')
      (by rw [abs_of_pos hz_S'.1]; linarith [hz_S'.2])
    have htail_bd : ∀ T ∈ Icc S₁ S₂,
        |∑' n : ℕ, bCoeff J' k (muOfS T) (n + N) * (r * Real.exp (muOfS T * ξ)) ^ (n + N)| <
          ε / 4 := by
      intro T hT
      have hμT := (muOfS_spec (hS₁.trans_le hT.1) (hT.2.trans_lt hS₂)).1
      have hzT := hzr_le T hT ξ hξ
      have hts : Summable (fun n : ℕ => 4 * r * (1 / 4 : ℝ) ^ (n + N)) :=
        (summable_nat_add_iff N).mpr hgeom_sum
      have htm : ∀ n : ℕ,
          ‖bCoeff J' k (muOfS T) (n + N) * (r * Real.exp (muOfS T * ξ)) ^ (n + N)‖ ≤
            4 * r * (1 / 4 : ℝ) ^ (n + N) := by
        intro n
        cases hcase : n + N with
        | zero => simp [bCoeff]; positivity
        | succ m =>
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hzT.1]
          have hbn : |bCoeff J' k (muOfS T) (m + 1)| ≤ (4 * C) ^ m := by
            simpa [C] using abs_bCoeff_le_pow hJ'0.le hk hμT hη_pos (hη_le T hT) (Nat.succ_pos m)
          calc |bCoeff J' k (muOfS T) (m + 1)| * (r * Real.exp (muOfS T * ξ)) ^ (m + 1)
              ≤ (4 * C) ^ m * r ^ (m + 1) := by gcongr; exact hzT.2
            _ = r * (4 * C * r) ^ m := by rw [mul_pow, pow_succ']; ring
            _ ≤ r * (1 / 4) ^ m := by gcongr
            _ = 4 * r * (1 / 4) ^ (m + 1) := by rw [pow_succ]; ring
      have hsn : Summable (fun n : ℕ =>
          bCoeff J' k (muOfS T) (n + N) * (r * Real.exp (muOfS T * ξ)) ^ (n + N)) :=
        hts.of_norm_bounded htm
      calc |∑' n : ℕ, bCoeff J' k (muOfS T) (n + N) * (r * Real.exp (muOfS T * ξ)) ^ (n + N)|
          ≤ ∑' n : ℕ, ‖bCoeff J' k (muOfS T) (n + N) * (r * Real.exp (muOfS T * ξ)) ^ (n + N)‖ :=
            norm_tsum_le_tsum_norm hsn.norm
        _ ≤ ∑' n : ℕ, 4 * r * (1 / 4 : ℝ) ^ (n + N) :=
            Summable.tsum_le_tsum htm hsn.norm hts
        _ < ε / 4 := hN
    have hsum_split : ∀ T ∈ Icc S₁ S₂,
        waveSeries J' k (muOfS T) (r * Real.exp (muOfS T * ξ)) =
          (∑ n ∈ Finset.range N, bCoeff J' k (muOfS T) n * (r * Real.exp (muOfS T * ξ)) ^ n) +
          ∑' n : ℕ, bCoeff J' k (muOfS T) (n + N) * (r * Real.exp (muOfS T * ξ)) ^ (n + N) := by
      intro T hT
      have hμT := (muOfS_spec (hS₁.trans_le hT.1) (hT.2.trans_lt hS₂)).1
      have hzT := hzr_le T hT ξ hξ
      have hsT := summable_waveSeries hJ'0.le hk hμT hη_pos (hη_le T hT)
        (by rw [abs_of_pos hzT.1]; linarith [hzT.2])
      exact (hsT.sum_add_tsum_nat_add N).symm
    dsimp only []
    rw [hsum_split S' hS', hsum_split S hS]
    have hfin_lt : |∑ n ∈ Finset.range N,
          (bCoeff J' k (muOfS S') n * (r * Real.exp (muOfS S' * ξ)) ^ n -
           bCoeff J' k (muOfS S) n * (r * Real.exp (muOfS S * ξ)) ^ n)| ≤ ε / 2 := by
      calc |∑ n ∈ Finset.range N, _|
          ≤ ∑ n ∈ Finset.range N, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.range N, (ε / (2 * ((N : ℝ) + 1))) := by
            refine Finset.sum_le_sum fun n hn => (hδf n S' hS' ?_ ξ hξ).le
            have hN0 : N ≠ 0 := by intro h0; subst h0; simp at hn
            refine hdist.trans_le ?_
            simp only [δ, dif_neg hN0]
            exact Finset.inf'_le _ hn
        _ = (N : ℝ) * (ε / (2 * ((N : ℝ) + 1))) := by simp
        _ ≤ ε / 2 := by
            have hle : (N : ℝ) ≤ (N : ℝ) + 1 := by linarith
            rw [show (N : ℝ) * (ε / (2 * ((N : ℝ) + 1))) =
                (ε / 2) * ((N : ℝ) / ((N : ℝ) + 1)) by field_simp]
            exact mul_le_of_le_one_right (by linarith) ((div_le_one (by positivity)).mpr hle)
    rw [show (∑ n ∈ Finset.range N, bCoeff J' k (muOfS S') n * (r * Real.exp (muOfS S' * ξ)) ^ n) +
          (∑' n : ℕ, bCoeff J' k (muOfS S') (n + N) * (r * Real.exp (muOfS S' * ξ)) ^ (n + N)) -
          ((∑ n ∈ Finset.range N, bCoeff J' k (muOfS S) n * (r * Real.exp (muOfS S * ξ)) ^ n) +
           ∑' n : ℕ, bCoeff J' k (muOfS S) (n + N) * (r * Real.exp (muOfS S * ξ)) ^ (n + N)) =
        (∑ n ∈ Finset.range N,
          (bCoeff J' k (muOfS S') n * (r * Real.exp (muOfS S' * ξ)) ^ n -
           bCoeff J' k (muOfS S) n * (r * Real.exp (muOfS S * ξ)) ^ n)) +
        ((∑' n : ℕ, bCoeff J' k (muOfS S') (n + N) * (r * Real.exp (muOfS S' * ξ)) ^ (n + N)) -
         ∑' n : ℕ, bCoeff J' k (muOfS S) (n + N) * (r * Real.exp (muOfS S * ξ)) ^ (n + N)) by
      rw [Finset.sum_sub_distrib]; ring]
    have h1 := abs_add_le
      (∑ n ∈ Finset.range N,
        (bCoeff J' k (muOfS S') n * (r * Real.exp (muOfS S' * ξ)) ^ n -
         bCoeff J' k (muOfS S) n * (r * Real.exp (muOfS S * ξ)) ^ n))
      ((∑' n : ℕ, bCoeff J' k (muOfS S') (n + N) * (r * Real.exp (muOfS S' * ξ)) ^ (n + N)) -
       ∑' n : ℕ, bCoeff J' k (muOfS S) (n + N) * (r * Real.exp (muOfS S * ξ)) ^ (n + N))
    have h2 := abs_sub
      (∑' n : ℕ, bCoeff J' k (muOfS S') (n + N) * (r * Real.exp (muOfS S' * ξ)) ^ (n + N))
      (∑' n : ℕ, bCoeff J' k (muOfS S) (n + N) * (r * Real.exp (muOfS S * ξ)) ^ (n + N))
    linarith [htail_bd S' hS', htail_bd S hS]

/-! ## 2. Clamped delay ODE, global continuation, and continuous dependence on `S` -/

/-- Clamp a real number to `[0, 2]`. -/
def clamp02 (y : ℝ) : ℝ := max 0 (min 2 y)

lemma clamp02_mem_Icc (y : ℝ) : clamp02 y ∈ Icc 0 2 := by
  unfold clamp02
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

lemma clamp02_eq_self {y : ℝ} (hy0 : 0 ≤ y) (hy2 : y ≤ 2) : clamp02 y = y := by
  unfold clamp02
  rw [min_eq_right hy2, max_eq_right hy0]

lemma clamp02_lipschitz : LipschitzWith 1 clamp02 := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, clamp02]
  have hmin : |min 2 x - min 2 y| ≤ |x - y| := by
    have := (LipschitzWith.id.const_min (2 : ℝ)).dist_le_mul x y
    simpa [Real.dist_eq] using this
  have hmax : |max 0 (min 2 x) - max 0 (min 2 y)| ≤ |min 2 x - min 2 y| := by
    have := (LipschitzWith.id.const_max (0 : ℝ)).dist_le_mul (min 2 x) (min 2 y)
    simpa [Real.dist_eq] using this
  exact hmax.trans hmin

/-- Globally bounded and globally Lipschitz version of the delay ODE RHS.
    Equals the exact RHS of (T) whenever `y, p ∈ [0, 1]`. -/
noncomputable def clampedRHS (J' k S p y : ℝ) : ℝ :=
  (1 - J' * ((1 - k) * clamp02 y + k * clamp02 p)) * (clamp02 y - clamp02 p) / S

lemma clampedRHS_eq_exact {J' k S p y : ℝ}
    (hp : p ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    clampedRHS J' k S p y =
      (1 - J' * ((1 - k) * y + k * p)) * (y - p) / S := by
  unfold clampedRHS
  rw [clamp02_eq_self hy.1 (by linarith [hy.2]),
      clamp02_eq_self hp.1 (by linarith [hp.2])]

lemma clampedRHS_norm_le {J' k S p y : ℝ} (hJ'0 : 0 ≤ J') (hk : 0 ≤ k) (hS : 0 < S) :
    |clampedRHS J' k S p y| ≤ (1 + 2 * J' * (1 + k)) * 2 / S := by
  unfold clampedRHS
  set cy := clamp02 y
  set cp := clamp02 p
  have hcy := clamp02_mem_Icc y
  have hcp := clamp02_mem_Icc p
  have hdiff : |cy - cp| ≤ 2 := abs_le.mpr ⟨by linarith [hcy.1, hcp.2], by linarith [hcy.2, hcp.1]⟩
  have hq : |1 - J' * ((1 - k) * cy + k * cp)| ≤ 1 + 2 * J' * (1 + k) := by
    have hlin : |(1 - k) * cy + k * cp| ≤ 2 * (1 + k) := by
      rw [abs_le]
      constructor <;> nlinarith [hcy.1, hcy.2, hcp.1, hcp.2]
    calc |1 - J' * ((1 - k) * cy + k * cp)|
        ≤ 1 + |J' * ((1 - k) * cy + k * cp)| := abs_sub _ _
      _ = 1 + J' * |(1 - k) * cy + k * cp| := by rw [abs_mul, abs_of_nonneg hJ'0]
      _ ≤ 1 + J' * (2 * (1 + k)) := by gcongr
      _ = 1 + 2 * J' * (1 + k) := by ring
  rw [abs_div, abs_of_pos hS, abs_mul]
  exact div_le_div_of_nonneg_right
    (mul_le_mul hq hdiff (abs_nonneg _) (by positivity)) hS.le

lemma clampedRHS_lipschitz_y {J' k S p : ℝ} (hJ'0 : 0 ≤ J') (hk : 0 ≤ k) (hS : 0 < S) :
    LipschitzWith ⟨(1 + 4 * J' * (1 + k)) / S, by positivity⟩ (clampedRHS J' k S p) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ => ?_
  simp only [NNReal.coe_mk, Real.dist_eq]
  unfold clampedRHS
  set cy₁ := clamp02 y₁
  set cy₂ := clamp02 y₂
  set cp := clamp02 p
  have hcy₁ := clamp02_mem_Icc y₁
  have hcy₂ := clamp02_mem_Icc y₂
  have hcp := clamp02_mem_Icc p
  have hc_lip : |cy₁ - cy₂| ≤ |y₁ - y₂| := by
    have := clamp02_lipschitz.dist_le_mul y₁ y₂
    simpa [Real.dist_eq] using this
  have hsub : (1 - J' * ((1 - k) * cy₁ + k * cp)) * (cy₁ - cp) -
              (1 - J' * ((1 - k) * cy₂ + k * cp)) * (cy₂ - cp) =
      ((1 - J' * ((1 - k) * cy₁ + k * cp)) - J' * (1 - k) * (cy₂ - cp)) * (cy₁ - cy₂) := by
    ring
  rw [← sub_div, abs_div, abs_of_pos hS, hsub, abs_mul]
  have hfac : |(1 - J' * ((1 - k) * cy₁ + k * cp)) - J' * (1 - k) * (cy₂ - cp)| ≤
      1 + 4 * J' * (1 + k) := by
    have h1 : |(1 - k) * cy₁ + k * cp| ≤ 2 * (1 + k) := by
      rw [abs_le]; constructor <;> nlinarith [hcy₁.1, hcy₁.2, hcp.1, hcp.2]
    have h2 : |1 - k| ≤ 1 + k := by rw [abs_le]; constructor <;> linarith
    have h3 : |cy₂ - cp| ≤ 2 := abs_le.mpr ⟨by linarith [hcy₂.1, hcp.2], by linarith [hcy₂.2, hcp.1]⟩
    calc |(1 - J' * ((1 - k) * cy₁ + k * cp)) - J' * (1 - k) * (cy₂ - cp)|
        ≤ |1 - J' * ((1 - k) * cy₁ + k * cp)| + |J' * (1 - k) * (cy₂ - cp)| := abs_sub _ _
      _ ≤ (1 + J' * |(1 - k) * cy₁ + k * cp|) + J' * |1 - k| * |cy₂ - cp| := by
          gcongr
          · calc |1 - J' * ((1 - k) * cy₁ + k * cp)|
                ≤ 1 + |J' * ((1 - k) * cy₁ + k * cp)| := abs_sub _ _
              _ = 1 + J' * |(1 - k) * cy₁ + k * cp| := by rw [abs_mul, abs_of_nonneg hJ'0]
          · rw [abs_mul, abs_mul, abs_of_nonneg hJ'0]
      _ ≤ (1 + J' * (2 * (1 + k))) + J' * (1 + k) * 2 := by gcongr
      _ = 1 + 4 * J' * (1 + k) := by ring
  calc |(1 - J' * ((1 - k) * cy₁ + k * cp)) - J' * (1 - k) * (cy₂ - cp)| * |cy₁ - cy₂| / S
      ≤ (1 + 4 * J' * (1 + k)) * |y₁ - y₂| / S :=
        div_le_div_of_nonneg_right
          (mul_le_mul hfac hc_lip (abs_nonneg _) (by positivity)) hS.le
    _ = (1 + 4 * J' * (1 + k)) / S * |y₁ - y₂| := by ring

lemma clampedRHS_lipschitz_p {J' k S y : ℝ} (hJ'0 : 0 ≤ J') (hk : 0 ≤ k) (hS : 0 < S) :
    LipschitzWith ⟨(1 + 4 * J' * (1 + k)) / S, by positivity⟩ (fun p => clampedRHS J' k S p y) := by
  refine LipschitzWith.of_dist_le_mul fun p₁ p₂ => ?_
  simp only [NNReal.coe_mk, Real.dist_eq]
  unfold clampedRHS
  set cy := clamp02 y
  set cp₁ := clamp02 p₁
  set cp₂ := clamp02 p₂
  have hcy := clamp02_mem_Icc y
  have hcp₁ := clamp02_mem_Icc p₁
  have hcp₂ := clamp02_mem_Icc p₂
  have hc_lip : |cp₁ - cp₂| ≤ |p₁ - p₂| := by
    have := clamp02_lipschitz.dist_le_mul p₁ p₂
    simpa [Real.dist_eq] using this
  have hsub : (1 - J' * ((1 - k) * cy + k * cp₁)) * (cy - cp₁) -
              (1 - J' * ((1 - k) * cy + k * cp₂)) * (cy - cp₂) =
      (-(1 - J' * ((1 - k) * cy + k * cp₁)) - J' * k * (cy - cp₂)) * (cp₁ - cp₂) := by
    ring
  rw [← sub_div, abs_div, abs_of_pos hS, hsub, abs_mul]
  have hfac : |-(1 - J' * ((1 - k) * cy + k * cp₁)) - J' * k * (cy - cp₂)| ≤
      1 + 4 * J' * (1 + k) := by
    have h1 : |(1 - k) * cy + k * cp₁| ≤ 2 * (1 + k) := by
      rw [abs_le]; constructor <;> nlinarith [hcy.1, hcy.2, hcp₁.1, hcp₁.2]
    have h3 : |cy - cp₂| ≤ 2 := abs_le.mpr ⟨by linarith [hcy.1, hcp₂.2], by linarith [hcy.2, hcp₂.1]⟩
    calc |-(1 - J' * ((1 - k) * cy + k * cp₁)) - J' * k * (cy - cp₂)|
        ≤ |1 - J' * ((1 - k) * cy + k * cp₁)| + |J' * k * (cy - cp₂)| := by
          have := abs_sub (-(1 - J' * ((1 - k) * cy + k * cp₁))) (J' * k * (cy - cp₂))
          rwa [abs_neg] at this
      _ ≤ (1 + J' * |(1 - k) * cy + k * cp₁|) + J' * k * |cy - cp₂| := by
          gcongr
          · calc |1 - J' * ((1 - k) * cy + k * cp₁)|
                ≤ 1 + |J' * ((1 - k) * cy + k * cp₁)| := abs_sub _ _
              _ = 1 + J' * |(1 - k) * cy + k * cp₁| := by rw [abs_mul, abs_of_nonneg hJ'0]
          · rw [abs_mul, abs_mul, abs_of_nonneg hJ'0, abs_of_nonneg hk]
      _ ≤ (1 + J' * (2 * (1 + k))) + J' * k * 2 := by gcongr
      _ ≤ 1 + 4 * J' * (1 + k) := by nlinarith
  calc |-(1 - J' * ((1 - k) * cy + k * cp₁)) - J' * k * (cy - cp₂)| * |cp₁ - cp₂| / S
      ≤ (1 + 4 * J' * (1 + k)) * |p₁ - p₂| / S :=
        div_le_div_of_nonneg_right
          (mul_le_mul hfac hc_lip (abs_nonneg _) (by positivity)) hS.le
    _ = (1 + 4 * J' * (1 + k)) / S * |p₁ - p₂| := by ring

lemma clampedRHS_lipschitz_S {J' k S₁ S S' p y : ℝ}
    (hJ'0 : 0 ≤ J') (hk : 0 ≤ k) (hS₁ : 0 < S₁) (hS : S₁ ≤ S) (hS' : S₁ ≤ S') :
    |clampedRHS J' k S p y - clampedRHS J' k S' p y| ≤
      (1 + 2 * J' * (1 + k)) * 2 / S₁ ^ 2 * |S - S'| := by
  have hS0 : 0 < S := hS₁.trans_le hS
  have hS'0 : 0 < S' := hS₁.trans_le hS'
  unfold clampedRHS
  set num := (1 - J' * ((1 - k) * clamp02 y + k * clamp02 p)) * (clamp02 y - clamp02 p)
  have hnum_le : |num| ≤ (1 + 2 * J' * (1 + k)) * 2 := by
    have := clampedRHS_norm_le hJ'0 hk (by norm_num : (0 : ℝ) < 1) (p := p) (y := y)
    unfold clampedRHS at this
    simpa [num] using this
  have hdiff : num / S - num / S' = num * (S' - S) / (S * S') := by
    field_simp [hS0.ne', hS'0.ne']
  rw [hdiff, abs_div, abs_mul, abs_sub_comm S' S, abs_of_pos (mul_pos hS0 hS'0)]
  have hSS' : S₁ ^ 2 ≤ S * S' := by nlinarith
  calc |num| * |S - S'| / (S * S')
      ≤ ((1 + 2 * J' * (1 + k)) * 2) * |S - S'| / (S₁ ^ 2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hnum_le (abs_nonneg _))
          (sq_pos_of_pos hS₁) hSS'
    _ = (1 + 2 * J' * (1 + k)) * 2 / S₁ ^ 2 * |S - S'| := by ring

/-- One-step existence on `[n, n+1]` for the clamped delay ODE via Mathlib's `IsPicardLindelof`. -/
lemma step_exists {J' k S : ℝ} {n : ℕ} {p : ℝ → ℝ}
    (hJ'0 : 0 ≤ J') (hk : 0 ≤ k) (hS : 0 < S)
    (hp_cont : ContinuousOn p (Icc (n : ℝ) (n + 1))) (x₀ : ℝ) :
    ∃ α : ℝ → ℝ,
      α (n : ℝ) = x₀ ∧
      ContinuousOn α (Icc (n : ℝ) (n + 1)) ∧
      ∀ t ∈ Icc (n : ℝ) (n + 1),
        HasDerivWithinAt α (clampedRHS J' k S (p t) (α t)) (Icc (n : ℝ) (n + 1)) t := by
  set M : ℝ≥0 := ⟨(1 + 2 * J' * (1 + k)) * 2 / S, by positivity⟩
  set K : ℝ≥0 := ⟨(1 + 4 * J' * (1 + k)) / S, by positivity⟩
  set v : ℝ → ℝ → ℝ := fun t y => clampedRHS J' k S (p t) y
  have hPL : IsPicardLindelof v ⟨(n : ℝ), le_rfl, show (n : ℝ) ≤ (n : ℝ) + 1 by linarith⟩ x₀ M 0 M K :=
    { lipschitzOnWith := fun t _ => (clampedRHS_lipschitz_y hJ'0 hk hS).lipschitzOnWith
      continuousOn := fun y _ => by
        dsimp [v, clampedRHS]
        have hc : ContinuousOn (fun t => clamp02 (p t)) (Icc (n : ℝ) (n + 1)) :=
          clamp02_lipschitz.continuous.comp_continuousOn hp_cont
        exact ((continuousOn_const.sub (continuousOn_const.mul
          (continuousOn_const.add (continuousOn_const.mul hc)))).mul
          (continuousOn_const.sub hc)).div_const S
      norm_le := fun t _ y _ => by
        rw [Real.norm_eq_abs]; exact clampedRHS_norm_le hJ'0 hk hS
      mul_max_le := by
        change (M : ℝ) * max ((n : ℝ) + 1 - (n : ℝ)) ((n : ℝ) - (n : ℝ)) ≤ (M : ℝ) - 0
        have h1 : (n : ℝ) + 1 - (n : ℝ) = 1 := by ring
        rw [h1, sub_self, max_eq_left (by norm_num : (0 : ℝ) ≤ 1), mul_one, sub_zero] }
  obtain ⟨α, hα_fix⟩ := ODE.FunSpace.exists_isFixedPt_next hPL (Metric.mem_closedBall_self (by positivity))
  have hα_eq : ∀ t : ℝ, t ∈ Icc (n : ℝ) (n + 1) →
      α.compProj t = ODE.picard v (n : ℝ) x₀ α.compProj t := fun t ht => by
    have hfix := (ODE.FunSpace.isFixedPt_next_iff hPL
      (Metric.mem_closedBall_self (by positivity))).mp hα_fix ⟨t, ht⟩
    rw [ODE.FunSpace.compProj_of_mem ht]
    exact hfix
  have hα_cont : Continuous α.compProj := ODE.FunSpace.continuous_compProj α
  have hv_cont : ContinuousOn (Function.uncurry v) (Icc (n : ℝ) (n + 1) ×ˢ univ) := by
    have hcp : ContinuousOn (fun q : ℝ × ℝ => clamp02 (p q.1))
        (Icc (n : ℝ) (n + 1) ×ˢ univ) :=
      clamp02_lipschitz.continuous.comp_continuousOn
        (hp_cont.comp continuous_fst.continuousOn fun q hq => hq.1)
    have hcy : ContinuousOn (fun q : ℝ × ℝ => clamp02 q.2)
        (Icc (n : ℝ) (n + 1) ×ˢ univ) :=
      (clamp02_lipschitz.continuous.comp continuous_snd).continuousOn
    exact ((continuousOn_const.sub (continuousOn_const.mul
      ((continuousOn_const.mul hcy).add (continuousOn_const.mul hcp)))).mul
      (hcy.sub hcp)).div_const S
  refine ⟨α.compProj, ?_, hα_cont.continuousOn, fun t ht => ?_⟩
  · simpa [ODE.picard_apply₀] using hα_eq (n : ℝ) ⟨le_rfl, by linarith⟩
  · have hpic : HasDerivWithinAt (ODE.picard v (n : ℝ) x₀ α.compProj)
        (v t (α.compProj t)) (Icc (n : ℝ) (n + 1)) t :=
      ODE.hasDerivWithinAt_picard_Icc (u := univ) ⟨le_rfl, by linarith⟩
        hv_cont hα_cont.continuousOn (fun _ _ => mem_univ _) x₀ ht
    exact hpic.congr (fun s hs => hα_eq s hs) (hα_eq t ht)

/-- Global `C¹` continuation of a `-∞` solution `f0` on `(-∞, 0]` to all of `ℝ`
    solving the clamped delay ODE everywhere. -/
lemma global_continuation {J' k S : ℝ} {f0 : ℝ → ℝ}
    (hJ'0 : 0 ≤ J') (hk : 0 ≤ k) (hS : 0 < S)
    (hf0_mem : ∀ ξ ≤ 0, f0 ξ ∈ Icc 0 1)
    (hf0_der : ∀ ξ ≤ 0, HasDerivAt f0 (deriv f0 ξ) ξ)
    (hf0_ode : ∀ ξ ≤ 0, S * deriv f0 ξ =
      (1 - J' * ((1 - k) * f0 ξ + k * f0 (ξ - 1))) * (f0 ξ - f0 (ξ - 1))) :
    ∃ f : ℝ → ℝ,
      (∀ ξ ≤ 0, f ξ = f0 ξ) ∧
      (∀ ξ, HasDerivAt f (deriv f ξ) ξ) ∧
      (∀ ξ, deriv f ξ = clampedRHS J' k S (f (ξ - 1)) (f ξ)) := by
  have hf0_clamped : ∀ ξ ≤ 0, deriv f0 ξ = clampedRHS J' k S (f0 (ξ - 1)) (f0 ξ) := by
    intro ξ hξ
    rw [clampedRHS_eq_exact (hf0_mem (ξ - 1) (by linarith)) (hf0_mem ξ hξ),
        eq_div_iff hS.ne', mul_comm]
    exact hf0_ode ξ hξ
  have hrec : ∀ n : ℕ, ∃ g : ℝ → ℝ,
      (∀ ξ ≤ 0, g ξ = f0 ξ) ∧
      ContinuousOn g (Iic (n : ℝ)) ∧
      (∀ ξ ≤ (n : ℝ), HasDerivWithinAt g (clampedRHS J' k S (g (ξ - 1)) (g ξ)) (Iic (n : ℝ)) ξ) ∧
      (∀ ξ < (n : ℝ), HasDerivAt g (clampedRHS J' k S (g (ξ - 1)) (g ξ)) ξ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨f0, fun _ _ => rfl,
        (fun ξ hξ => (hf0_der ξ (by simpa using hξ)).continuousAt.continuousWithinAt),
        fun ξ hξ => ?_, fun ξ hξ => ?_⟩
      · have hξ0 : ξ ≤ 0 := by simpa using hξ
        have hd := hf0_der ξ hξ0
        rw [hf0_clamped ξ hξ0] at hd
        exact hd.hasDerivWithinAt
      · have hξ0 : ξ ≤ 0 := le_of_lt (by simpa using hξ)
        have hd := hf0_der ξ hξ0
        rwa [hf0_clamped ξ hξ0] at hd
    | succ n ih =>
      obtain ⟨g, hg0, hg_cont, hg_dwithin, hg_dat⟩ := ih
      have hp_cont : ContinuousOn (fun t => g (t - 1)) (Icc (n : ℝ) ((n : ℝ) + 1)) := by
        refine hg_cont.comp (continuous_id.sub continuous_const).continuousOn ?_
        intro t ht
        change t - 1 ≤ (n : ℝ)
        linarith [ht.2]
      obtain ⟨α, hα0, hα_cont, hα_der⟩ := step_exists hJ'0 hk hS hp_cont (g n)
      have hα_cont' : ContinuousOn α (Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
        rwa [Nat.cast_succ]
      have hα_der' : ∀ t ∈ Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
          HasDerivWithinAt α (clampedRHS J' k S (g (t - 1)) (α t))
            (Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) t := by
        intro t ht; rw [Nat.cast_succ] at ht ⊢; exact hα_der t ht
      set g' : ℝ → ℝ := fun t => if t ≤ (n : ℝ) then g t else α t
      have hg'_left : ∀ t ≤ (n : ℝ), g' t = g t := fun t ht => if_pos ht
      have hg'_right : ∀ t ∈ Icc (n : ℝ) ((n + 1 : ℕ) : ℝ), g' t = α t := by
        intro t ht
        by_cases hle : t ≤ (n : ℝ)
        · have heq : t = (n : ℝ) := le_antisymm hle ht.1
          subst heq; simp [g', hα0]
        · simp [g', hle]
      have hg'_shift : ∀ t ≤ ((n + 1 : ℕ) : ℝ), g' (t - 1) = g (t - 1) := by
        intro t ht
        exact hg'_left (t - 1) (by have hns : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n; linarith)
      have hg'_cont : ContinuousOn g' (Iic ((n + 1 : ℕ) : ℝ)) := by
        have h1 : Iic ((n + 1 : ℕ) : ℝ) = Iic (n : ℝ) ∪ Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
          ext t; simp only [mem_Iic, mem_union, mem_Icc]
          have hns : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
          constructor
          · intro ht; by_cases h : t ≤ (n : ℝ)
            · exact Or.inl h
            · exact Or.inr ⟨le_of_not_ge h, ht⟩
          · rintro (h | ⟨_, h⟩) <;> linarith
        rw [h1]
        refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Icc
        · exact hg_cont.congr fun t ht => hg'_left t ht
        · exact hα_cont'.congr fun t ht => hg'_right t ht
      have hg'_dw : ∀ ξ ≤ ((n + 1 : ℕ) : ℝ),
          HasDerivWithinAt g' (clampedRHS J' k S (g' (ξ - 1)) (g' ξ))
            (Iic ((n + 1 : ℕ) : ℝ)) ξ := by
        intro ξ hξ
        rw [hg'_shift ξ hξ]
        by_cases hlt : ξ < (n : ℝ)
        · have hd := hg_dat ξ hlt
          rw [hg'_left ξ hlt.le]
          have hev : g' =ᶠ[𝓝 ξ] g := by
            filter_upwards [Iio_mem_nhds hlt] with t ht using hg'_left t ht.le
          exact (hd.congr_of_eventuallyEq hev).hasDerivWithinAt
        · push Not at hlt
          by_cases heq : ξ = (n : ℝ)
          · subst heq
            rw [hg'_left (n : ℝ) le_rfl]
            have hL : HasDerivWithinAt g' (clampedRHS J' k S (g ((n : ℝ) - 1)) (g (n : ℝ)))
                (Iic (n : ℝ)) (n : ℝ) :=
              (hg_dwithin (n : ℝ) le_rfl).congr (fun t ht => hg'_left t ht) (hg'_left (n : ℝ) le_rfl)
            have hR1 : HasDerivWithinAt α (clampedRHS J' k S (g ((n : ℝ) - 1)) (α (n : ℝ)))
                (Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) (n : ℝ) :=
              hα_der' (n : ℝ) ⟨le_rfl, by exact_mod_cast Nat.le_succ n⟩
            have hR : HasDerivWithinAt g' (clampedRHS J' k S (g ((n : ℝ) - 1)) (g (n : ℝ)))
                (Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) (n : ℝ) := by
              rw [hα0] at hR1
              exact hR1.congr (fun t ht => hg'_right t ht)
                (hg'_right (n : ℝ) ⟨le_rfl, by exact_mod_cast Nat.le_succ n⟩)
            have hunion : Iic (n : ℝ) ∪ Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) =
                Iic ((n + 1 : ℕ) : ℝ) := by
              ext t; simp only [mem_Iic, mem_union, mem_Icc]
              have hns : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
              constructor
              · rintro (h | ⟨_, h⟩) <;> linarith
              · intro ht; by_cases h : t ≤ (n : ℝ)
                · exact Or.inl h
                · exact Or.inr ⟨le_of_not_ge h, ht⟩
            rw [← hunion]
            exact hL.union hR
          · have hgt : (n : ℝ) < ξ := lt_of_le_of_ne hlt (Ne.symm heq)
            have hmem : ξ ∈ Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) := ⟨hgt.le, hξ⟩
            rw [hg'_right ξ hmem]
            have hsub : Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) ∈ 𝓝[Iic ((n + 1 : ℕ) : ℝ)] ξ := by
              refine mem_nhdsWithin.mpr ⟨Ioi (n : ℝ), isOpen_Ioi, hgt, ?_⟩
              intro t ht; exact ⟨ht.1.le, ht.2⟩
            exact ((hα_der' ξ hmem).congr (fun t ht => hg'_right t ht) (hg'_right ξ hmem)).mono_of_mem_nhdsWithin hsub
      refine ⟨g', fun ξ hξ => (hg'_left ξ (hξ.trans (Nat.cast_nonneg n))).trans (hg0 ξ hξ),
        hg'_cont, hg'_dw, fun ξ hξ => ?_⟩
      exact (hg'_dw ξ hξ.le).hasDerivAt (Iic_mem_nhds hξ)
  have huniq : ∀ {n : ℕ} {g₁ g₂ : ℝ → ℝ},
      (∀ ξ ≤ 0, g₁ ξ = g₂ ξ) →
      ContinuousOn g₁ (Iic (n : ℝ)) → ContinuousOn g₂ (Iic (n : ℝ)) →
      (∀ ξ < (n : ℝ), HasDerivAt g₁ (clampedRHS J' k S (g₁ (ξ - 1)) (g₁ ξ)) ξ) →
      (∀ ξ < (n : ℝ), HasDerivAt g₂ (clampedRHS J' k S (g₂ (ξ - 1)) (g₂ ξ)) ξ) →
      ∀ ξ ≤ (n : ℝ), g₁ ξ = g₂ ξ := by
    intro n
    induction n with
    | zero => intro g₁ g₂ h0 _ _ _ _ ξ hξ; exact h0 ξ (by simpa using hξ)
    | succ n ih =>
      intro g₁ g₂ h0 hc1 hc2 hd1 hd2 ξ hξ
      have hprev : ∀ t ≤ (n : ℝ), g₁ t = g₂ t :=
        ih h0 (hc1.mono (Iic_subset_Iic.mpr (by exact_mod_cast Nat.le_succ n)))
          (hc2.mono (Iic_subset_Iic.mpr (by exact_mod_cast Nat.le_succ n)))
          (fun t ht => hd1 t (ht.trans (by exact_mod_cast Nat.lt_succ_self n)))
          (fun t ht => hd2 t (ht.trans (by exact_mod_cast Nat.lt_succ_self n)))
      by_cases hle : ξ ≤ (n : ℝ)
      · exact hprev ξ hle
      · push Not at hle
        set K : ℝ≥0 := ⟨(1 + 4 * J' * (1 + k)) / S, by positivity⟩
        have hgron := dist_le_of_approx_trajectories_ODE
          (v := fun t y => clampedRHS J' k S (g₁ (t - 1)) y)
          (K := K) (a := (n : ℝ)) (b := ((n + 1 : ℕ) : ℝ)) (δ := 0) (εf := 0) (εg := 0)
          (fun t => clampedRHS_lipschitz_y hJ'0 hk hS)
          (hc1.mono fun t ht => ht.2)
          (fun t ht => (hd1 t ht.2).hasDerivWithinAt)
          (fun t _ => by simp)
          (hc2.mono fun t ht => ht.2)
          (fun t ht => (hd2 t ht.2).hasDerivWithinAt)
          (fun t ht => by
            have hshift : g₂ (t - 1) = g₁ (t - 1) :=
              (hprev (t - 1) (by
                have hns : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
                linarith [ht.2])).symm
            rw [hshift]; simp)
          (by rw [hprev n le_rfl]; simp)
          ξ ⟨hle.le, hξ⟩
        simpa [add_zero, gronwallBound_ε0_δ0] using hgron
  choose sol hsol0 hsol_cont hsol_dw hsol_dat using hrec
  have hagree : ∀ {m n : ℕ}, m ≤ n → ∀ ξ ≤ (m : ℝ), sol m ξ = sol n ξ := by
    intro m n hmn
    exact huniq (fun ξ hξ => (hsol0 m ξ hξ).trans (hsol0 n ξ hξ).symm)
      (hsol_cont m)
      ((hsol_cont n).mono (Iic_subset_Iic.mpr (by exact_mod_cast hmn)))
      (hsol_dat m)
      (fun ξ hξ => hsol_dat n ξ (hξ.trans_le (by exact_mod_cast hmn)))
  set f : ℝ → ℝ := fun ξ => sol (Nat.ceil (max ξ 0) + 1) ξ
  have hf_eq_sol : ∀ {n : ℕ} {ξ : ℝ}, ξ < (n : ℝ) → f ξ = sol n ξ := by
    intro n ξ hξ
    dsimp [f]
    set m := Nat.ceil (max ξ 0) + 1
    by_cases hmn : m ≤ n
    · exact hagree hmn ξ (by
        have h1 : ξ ≤ max ξ 0 := le_max_left _ _
        have h2 : max ξ 0 ≤ (Nat.ceil (max ξ 0) : ℝ) := Nat.le_ceil _
        have h3 : (m : ℝ) = (Nat.ceil (max ξ 0) : ℝ) + 1 := by push_cast [m]; ring
        linarith)
    · push Not at hmn
      exact (hagree hmn.le ξ hξ.le).symm
  have hf_der : ∀ ξ, HasDerivAt f (clampedRHS J' k S (f (ξ - 1)) (f ξ)) ξ := by
    intro ξ
    set n := Nat.ceil (max ξ 0) + 2
    have hξ_lt : ξ < (n : ℝ) := by
      have h1 : ξ ≤ max ξ 0 := le_max_left _ _
      have h2 : max ξ 0 ≤ Nat.ceil (max ξ 0) := Nat.le_ceil _
      have : (n : ℝ) = (Nat.ceil (max ξ 0) : ℝ) + 2 := by push_cast [n]; ring
      linarith
    have hξm_lt : ξ - 1 < (n : ℝ) := by linarith
    have hev : f =ᶠ[𝓝 ξ] sol n := by
      filter_upwards [Iio_mem_nhds hξ_lt] with t ht using hf_eq_sol ht
    rw [hf_eq_sol hξ_lt, hf_eq_sol hξm_lt]
    exact (hsol_dat n ξ hξ_lt).congr_of_eventuallyEq hev
  refine ⟨f, ?_, ?_, ?_⟩
  · intro ξ hξ
    exact (hf_eq_sol (n := 1) (by push_cast; linarith)).trans (hsol0 1 ξ hξ)
  · intro ξ; have := hf_der ξ; rwa [this.deriv]
  · intro ξ; exact (hf_der ξ).deriv

/-- Uniform continuous dependence of solutions of the clamped delay ODE on `S`
    over any compact interval `[-1, N]`, given uniform continuity on `[-1, 0]`. -/
lemma continuous_dep_compact {J' k S₁ S₂ : ℝ} {f : ℝ → ℝ → ℝ}
    (hJ'0 : 0 ≤ J') (hk : 0 ≤ k) (hS₁ : 0 < S₁) (hS₁₂ : S₁ ≤ S₂)
    (hder : ∀ S ∈ Icc S₁ S₂, ∀ ξ, HasDerivAt (f S) (clampedRHS J' k S (f S (ξ - 1)) (f S ξ)) ξ)
    (hinit_cont : ∀ S ∈ Icc S₁ S₂, ∀ ε > 0, ∃ δ > 0, ∀ S' ∈ Icc S₁ S₂, |S' - S| < δ →
      ∀ ξ ∈ Icc (-1 : ℝ) 0, |f S' ξ - f S ξ| < ε) :
    ∀ N : ℕ, ∀ S ∈ Icc S₁ S₂, ∀ ε > 0, ∃ δ > 0, ∀ S' ∈ Icc S₁ S₂, |S' - S| < δ →
      ∀ ξ ∈ Icc (-1 : ℝ) (N : ℝ), |f S' ξ - f S ξ| < ε := by
  intro N
  induction N with
  | zero => simpa using hinit_cont
  | succ n ih =>
    intro S hS ε hε
    set K_y : ℝ := (1 + 4 * J' * (1 + k)) / S₁
    set K_p : ℝ := (1 + 4 * J' * (1 + k)) / S₁
    set K_S : ℝ := (1 + 2 * J' * (1 + k)) * 2 / S₁ ^ 2
    have hKy_pos : 0 < K_y := by positivity
    have hKp_pos : 0 < K_p := by positivity
    have hKS_pos : 0 < K_S := by positivity
    set E := Real.exp K_y
    have hE_pos : 0 < E := Real.exp_pos K_y
    set δ₀ := min (ε / 2) (ε / (4 * E * (1 + K_p)))
    have hδ₀_pos : 0 < δ₀ := lt_min (by linarith) (by positivity)
    set δS := ε / (4 * E * K_S)
    have hδS_pos : 0 < δS := by positivity
    obtain ⟨δn, hδn_pos, hδn⟩ := ih S hS δ₀ hδ₀_pos
    refine ⟨min δn δS, lt_min hδn_pos hδS_pos, fun S' hS' hdist ξ hξ => ?_⟩
    have hprev : ∀ t ∈ Icc (-1 : ℝ) (n : ℝ), |f S' t - f S t| < δ₀ :=
      hδn S' hS' (hdist.trans_le (min_le_left _ _))
    by_cases hle : ξ ≤ (n : ℝ)
    · exact (hprev ξ ⟨hξ.1, hle⟩).trans_le ((min_le_left _ _).trans (by linarith))
    · push Not at hle
      have hS0 : 0 < S := hS₁.trans_le hS.1
      have hlip_y : ∀ t, LipschitzWith ⟨K_y, hKy_pos.le⟩
          (fun y => clampedRHS J' k S (f S (t - 1)) y) := fun t => by
        refine (clampedRHS_lipschitz_y hJ'0 hk hS0).weaken ?_
        exact div_le_div_of_nonneg_left (by positivity) hS₁ hS.1
      have hcont_S' : ContinuousOn (f S') (Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
        fun t _ => (hder S' hS' t).continuousAt.continuousWithinAt
      have hcont_S : ContinuousOn (f S) (Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
        fun t _ => (hder S hS t).continuousAt.continuousWithinAt
      set defect := K_p * δ₀ + K_S * |S' - S|
      have hgron := dist_le_of_approx_trajectories_ODE
        (v := fun t y => clampedRHS J' k S (f S (t - 1)) y)
        (K := ⟨K_y, hKy_pos.le⟩) (a := (n : ℝ)) (b := ((n + 1 : ℕ) : ℝ))
        (δ := δ₀) (εf := defect) (εg := 0)
        hlip_y
        hcont_S'
        (fun t _ => (hder S' hS' t).hasDerivWithinAt)
        (fun t ht => by
          rw [Real.dist_eq]
          have h1 : |clampedRHS J' k S' (f S' (t - 1)) (f S' t) -
                clampedRHS J' k S (f S' (t - 1)) (f S' t)| ≤ K_S * |S' - S| :=
            clampedRHS_lipschitz_S hJ'0 hk hS₁ hS'.1 hS.1
          have h2 : |clampedRHS J' k S (f S' (t - 1)) (f S' t) -
                clampedRHS J' k S (f S (t - 1)) (f S' t)| ≤ K_p * |f S' (t - 1) - f S (t - 1)| := by
            have hlp := (clampedRHS_lipschitz_p hJ'0 hk hS0 (y := f S' t)).dist_le_mul
              (f S' (t - 1)) (f S (t - 1))
            simp only [NNReal.coe_mk, Real.dist_eq] at hlp
            exact hlp.trans (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left (by positivity) hS₁ hS.1) (abs_nonneg _))
          have h3 : |f S' (t - 1) - f S (t - 1)| < δ₀ := by
            apply hprev (t - 1)
            have hns : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
            exact ⟨by linarith [ht.1, Nat.cast_nonneg (α := ℝ) n], by linarith [ht.2]⟩
          have htri := abs_sub_le (clampedRHS J' k S' (f S' (t - 1)) (f S' t))
            (clampedRHS J' k S (f S' (t - 1)) (f S' t))
            (clampedRHS J' k S (f S (t - 1)) (f S' t))
          dsimp [defect]; nlinarith)
        hcont_S
        (fun t _ => (hder S hS t).hasDerivWithinAt)
        (fun t _ => by simp)
        (by rw [Real.dist_eq]; exact (hprev n ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], le_rfl⟩).le)
        ξ ⟨hle.le, hξ.2⟩
      simp only [Real.dist_eq, add_zero] at hgron
      have hdt : 0 ≤ ξ - (n : ℝ) ∧ ξ - (n : ℝ) ≤ 1 :=
        ⟨by linarith, by have hns : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n; linarith [hξ.2]⟩
      have hgb : gronwallBound δ₀ K_y defect (ξ - (n : ℝ)) ≤ E * (δ₀ + defect) := by
        rw [gronwallBound_of_K_ne_0 hKy_pos.ne']
        have h1 : Real.exp (K_y * (ξ - (n : ℝ))) ≤ E :=
          Real.exp_le_exp.mpr (by nlinarith [hdt.2, hKy_pos])
        have h2 : (Real.exp (K_y * (ξ - (n : ℝ))) - 1) / K_y ≤ E * (ξ - (n : ℝ)) := by
          rw [div_le_iff₀ hKy_pos]
          have hmvt : Real.exp (K_y * (ξ - (n : ℝ))) - 1 ≤
              Real.exp (K_y * (ξ - (n : ℝ))) * (K_y * (ξ - (n : ℝ))) := by
            have hexp1 := Real.add_one_le_exp (-(K_y * (ξ - (n : ℝ))))
            have hmul := mul_le_mul_of_nonneg_left hexp1 (Real.exp_pos (K_y * (ξ - (n : ℝ)))).le
            rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
            linarith
          have hmul : Real.exp (K_y * (ξ - (n : ℝ))) * (K_y * (ξ - (n : ℝ))) ≤
              E * (K_y * (ξ - (n : ℝ))) :=
            mul_le_mul_of_nonneg_right h1 (mul_nonneg hKy_pos.le hdt.1)
          linarith
        have h3 : defect * ((Real.exp (K_y * (ξ - (n : ℝ))) - 1) / K_y) ≤ defect * E := by
          have hd_nn : 0 ≤ defect := by dsimp [defect]; positivity
          have h2' : (Real.exp (K_y * (ξ - (n : ℝ))) - 1) / K_y ≤ E :=
            h2.trans (mul_le_of_le_one_right hE_pos.le hdt.2)
          exact mul_le_mul_of_nonneg_left h2' hd_nn
        have h4 : δ₀ * Real.exp (K_y * (ξ - (n : ℝ))) ≤ δ₀ * E :=
          mul_le_mul_of_nonneg_left h1 hδ₀_pos.le
        dsimp only []
        rw [show defect / K_y * (Real.exp (K_y * (ξ - (n : ℝ))) - 1) =
            defect * ((Real.exp (K_y * (ξ - (n : ℝ))) - 1) / K_y) by ring]
        linarith
      have hS_lt : |S' - S| < δS := hdist.trans_le (min_le_right _ _)
      have hbound : E * (δ₀ + defect) < ε := by
        have h1 : E * ((1 + K_p) * δ₀) ≤ ε / 4 := by
          have : δ₀ ≤ ε / (4 * E * (1 + K_p)) := min_le_right _ _
          have hpos : 0 < 4 * E * (1 + K_p) := by positivity
          calc E * ((1 + K_p) * δ₀)
              ≤ E * ((1 + K_p) * (ε / (4 * E * (1 + K_p)))) := by gcongr
            _ = ε / 4 := by field_simp [hE_pos.ne', show (1 + K_p : ℝ) ≠ 0 by positivity]
        have h2 : E * (K_S * |S' - S|) < ε / 4 := by
          calc E * (K_S * |S' - S|)
              < E * (K_S * (ε / (4 * E * K_S))) := by gcongr
            _ = ε / 4 := by field_simp [hE_pos.ne', hKS_pos.ne']
        dsimp [defect]; linarith
      exact (hgron.trans hgb).trans_lt hbound

/-! ## 3. Lemma 3: exactness/positivity, barrier on `(-∞, T]`, openness of A & B, and `exists_wave` -/

/-- For continuous monotone `f`, `∫_a^b (f(t) - f(t-1)) dt ≤ f(b) - f(a-1)`. -/
private lemma integral_d_le_sub {f : ℝ → ℝ} {a b : ℝ}
    (hcont : Continuous f) (hmono : MonotoneOn f (Icc (a - 1) b)) (hab : a ≤ b) :
    (∫ t in a..b, (f t - f (t - 1))) ≤ f b - f (a - 1) := by
  have hi1 : IntervalIntegrable f volume a b := hcont.intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun t => f (t - 1)) volume a b :=
    (hcont.comp (continuous_id.sub continuous_const)).intervalIntegrable a b
  rw [intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_comp_sub_right f 1]
  have hsplit1 : (∫ t in a..b, f t) = (∫ t in a..(b - 1), f t) + ∫ t in (b - 1)..b, f t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable a (b - 1)) (hcont.intervalIntegrable (b - 1) b)).symm
  have hsplit2 : (∫ t in (a - 1)..(b - 1), f t) =
      (∫ t in (a - 1)..a, f t) + ∫ t in a..(b - 1), f t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (a - 1) a) (hcont.intervalIntegrable a (b - 1))).symm
  rw [hsplit1, hsplit2]
  have htop : (∫ t in (b - 1)..b, f t) ≤ f b := by
    calc (∫ t in (b - 1)..b, f t)
        ≤ ∫ _ in (b - 1)..b, f b := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (hcont.intervalIntegrable (b - 1) b) intervalIntegrable_const fun t ht => ?_
          exact hmono ⟨by linarith [ht.1], ht.2⟩ ⟨by linarith, le_rfl⟩ ht.2
      _ = f b := by simp
  have hbot : f (a - 1) ≤ ∫ t in (a - 1)..a, f t := by
    calc f (a - 1) = ∫ _ in (a - 1)..a, f (a - 1) := by simp
      _ ≤ ∫ t in (a - 1)..a, f t := by
          refine intervalIntegral.integral_mono_on (by linarith)
            intervalIntegrable_const (hcont.intervalIntegrable (a - 1) a) fun t ht => ?_
          exact hmono ⟨le_rfl, by linarith⟩ ⟨ht.1, by linarith [ht.2]⟩ ht.1
  linarith

/-- Simultaneous positivity of `d` and `f` and exactness of the clamped ODE on `(-∞, T]`
    whenever `f < 1` on `(-∞, T]` (works for ALL `k ≥ 0`, including `k > 1`). -/
private lemma clamped_exact_and_pos {J' k S T : ℝ} {f : ℝ → ℝ}
    (hJ'0 : 0 < J') (hJ'1 : J' < 1) (hk : 0 ≤ k) (hS : 0 < S)
    (hder : ∀ ξ, HasDerivAt f (clampedRHS J' k S (f (ξ - 1)) (f ξ)) ξ)
    (hf_pos_init : ∀ ξ ≤ 0, 0 < f ξ)
    (hd_pos_init : ∀ ξ ≤ 0, 0 < f ξ - f (ξ - 1))
    (hf_lt1 : ∀ ξ ≤ T, f ξ < 1) :
    (∀ ξ ≤ T, 0 < f ξ ∧ f ξ < 1) ∧
    (∀ ξ ≤ T, S * deriv f ξ =
      (1 - J' * ((1 - k) * f ξ + k * f (ξ - 1))) * (f ξ - f (ξ - 1))) ∧
    (∀ ξ ≤ T, 0 < f ξ - f (ξ - 1) ∧ 0 < deriv f ξ) := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun ξ => (hder ξ).continuousAt
  set d : ℝ → ℝ := fun ξ => f ξ - f (ξ - 1)
  have hd_cont : Continuous d := hf_cont.sub (hf_cont.comp (continuous_id.sub continuous_const))
  -- Single first-zero contradiction for `d` (which simultaneously gives `f > 0` before `ξ₀`!)
  have hstep_d : ∀ ξ ≤ T, 0 < d ξ := by
    by_contra hbad; push Not at hbad
    set Z : Set ℝ := {ξ ∈ Icc 0 T | d ξ ≤ 0}
    have hZ_ne : Z.Nonempty := by
      obtain ⟨ξ, hξT, hξd⟩ := hbad
      have hge : 0 ≤ ξ := by by_contra hlt; push Not at hlt; linarith [hd_pos_init ξ hlt.le]
      exact ⟨ξ, ⟨hge, hξT⟩, hξd⟩
    have hZ_bdd : BddBelow Z := ⟨0, fun ξ hξ => hξ.1.1⟩
    have hZ_closed : IsClosed Z := isClosed_Icc.inter (isClosed_le hd_cont continuous_const)
    set ξ₀ := sInf Z
    have hξ₀_mem : ξ₀ ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
    have hξ₀_pos : 0 < ξ₀ := by
      by_contra hle; push Not at hle
      have : ξ₀ = 0 := le_antisymm hle hξ₀_mem.1.1
      rw [this] at hξ₀_mem; linarith [hd_pos_init 0 le_rfl, hξ₀_mem.2]
    have hd_before : ∀ τ < ξ₀, 0 < d τ := fun τ hτ => by
      by_cases h0 : τ ≤ 0
      · exact hd_pos_init τ h0
      · push Not at h0; by_contra hle; push Not at hle
        linarith [csInf_le hZ_bdd ⟨⟨h0.le, hτ.le.trans hξ₀_mem.1.2⟩, hle⟩]
    have hf_pos_before : ∀ τ < ξ₀, 0 < f τ := by
      intro τ hτ
      by_cases h0 : τ ≤ 0
      · exact hf_pos_init τ h0
      · push Not at h0
        -- Walk backwards in unit steps until landing in (-∞, 0]!
        have hwalk : ∀ m : ℕ, ∀ x < ξ₀, x ≤ (m : ℝ) → 0 < f x := by
          intro m
          induction m with
          | zero => intro x _ hx; exact hf_pos_init x (by simpa using hx)
          | succ m ih =>
            intro x hx hxm
            by_cases hle0 : x ≤ 0
            · exact hf_pos_init x hle0
            · have hprev : 0 < f (x - 1) :=
                ih (x - 1) (by linarith) (by have hms : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_succ m; linarith)
              have hd := hd_before x hx
              dsimp [d] at hd; linarith
        exact hwalk (Nat.ceil τ) τ hτ (Nat.le_ceil τ)
    have hf'_pos_before : ∀ τ < ξ₀, 0 < deriv f τ := by
      intro τ hτ
      have hτT : τ ≤ T := hτ.le.trans hξ₀_mem.1.2
      have hf1 : 0 < f τ ∧ f τ < 1 := ⟨hf_pos_before τ hτ, hf_lt1 τ hτT⟩
      have hfp : 0 < f (τ - 1) ∧ f (τ - 1) < 1 :=
        ⟨hf_pos_before (τ - 1) (by linarith), hf_lt1 (τ - 1) (by linarith)⟩
      rw [(hder τ).deriv, clampedRHS_eq_exact ⟨hfp.1.le, hfp.2.le⟩ ⟨hf1.1.le, hf1.2.le⟩]
      apply div_pos _ hS
      apply mul_pos _ (hd_before τ hτ)
      have hlin : (1 - k) * f τ + k * f (τ - 1) = f τ - k * d τ := by dsimp [d]; ring
      rw [hlin]
      have hkd : 0 ≤ k * d τ := mul_nonneg hk (hd_before τ hτ).le
      nlinarith
    have hstrict : StrictMonoOn f (Icc (ξ₀ - 1) ξ₀) :=
      strictMonoOn_of_hasDerivWithinAt_pos (f' := deriv f) (convex_Icc (ξ₀ - 1) ξ₀)
        hf_cont.continuousOn
        (fun x _ => (by have hx := hder x; rw [← hx.deriv] at hx; exact hx : HasDerivAt f (deriv f x) x).hasDerivWithinAt)
        (fun x hx => hf'_pos_before x (by simpa [interior_Icc] using hx : x ∈ Ioo (ξ₀ - 1) ξ₀).2)
    have hlt := hstrict ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    have : d ξ₀ = f ξ₀ - f (ξ₀ - 1) := rfl
    linarith [hξ₀_mem.2]
  have hf_pos : ∀ ξ ≤ T, 0 < f ξ := by
    have hwalk : ∀ m : ℕ, ∀ x ≤ T, x ≤ (m : ℝ) → 0 < f x := by
      intro m
      induction m with
      | zero => intro x _ hx; exact hf_pos_init x (by simpa using hx)
      | succ m ih =>
        intro x hx hxm
        by_cases hle0 : x ≤ 0
        · exact hf_pos_init x hle0
        · have hprev := ih (x - 1) (by linarith)
            (by have hms : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_succ m; linarith)
          have hd := hstep_d x hx
          dsimp [d] at hd; linarith
    exact fun ξ hξ => hwalk (Nat.ceil ξ) ξ hξ (Nat.le_ceil ξ)
  have hode : ∀ ξ ≤ T, S * deriv f ξ =
      (1 - J' * ((1 - k) * f ξ + k * f (ξ - 1))) * (f ξ - f (ξ - 1)) := by
    intro ξ hξ
    rw [(hder ξ).deriv, clampedRHS_eq_exact
      ⟨(hf_pos (ξ - 1) (by linarith)).le, (hf_lt1 (ξ - 1) (by linarith)).le⟩
      ⟨(hf_pos ξ hξ).le, (hf_lt1 ξ hξ).le⟩]
    field_simp [hS.ne']
  have hd_pos := no_first_zero_d hJ'0 hJ'1 hk hS hf_cont.continuousOn
    (fun ξ _ => by have := hder ξ; rwa [this.deriv]) hode hf_lt1 hf_pos_init hd_pos_init
  exact ⟨fun ξ hξ => ⟨hf_pos ξ hξ, hf_lt1 ξ hξ⟩, hode, hd_pos⟩

/-- Barrier inequality on a half-line `(-∞, T]`: identical proof to `FamaWavesExist.d_lt_theta_f`,
    restricted to `(-∞, T]` so we can rule out `f` ever reaching `1` for `S` near `1`. -/
private lemma d_lt_theta_f_on {J' k S T : ℝ} {f : ℝ → ℝ}
    (hJ'0 : 0 < J') (hk : 0 ≤ k) (hS0 : 0 < S)
    (hh_pos : 0 < 1 - S) (hh_lt : 1 - S < 1 / 8)
    (hkθ : k * (4 * (1 - S)) ≤ 1 / 2)
    (hder : ∀ ξ, HasDerivAt f (deriv f ξ) ξ)
    (hode : ∀ ξ ≤ T, S * deriv f ξ =
      (1 - J' * ((1 - k) * f ξ + k * f (ξ - 1))) * (f ξ - f (ξ - 1)))
    (hf_pos : ∀ ξ ≤ T, 0 < f ξ)
    (hd_pos : ∀ ξ ≤ T, 0 < f ξ - f (ξ - 1))
    (hinit : ∃ ξ₀ ≤ T, ∀ ξ ≤ ξ₀, f ξ - f (ξ - 1) < 4 * (1 - S) * f ξ) :
    ∀ ξ ≤ T, f ξ - f (ξ - 1) < 4 * (1 - S) * f ξ := by
  set h := 1 - S
  set θ := 4 * h
  have hS_eq : S = 1 - h := by dsimp [h]; ring
  set d : ℝ → ℝ := fun ξ => f ξ - f (ξ - 1)
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun ξ => (hder ξ).continuousAt
  have hd_cont : Continuous d := hf_cont.sub (hf_cont.comp (continuous_id.sub continuous_const))
  have hbarrier_ineq : 1 - Real.exp (-(θ / S)) < θ := by
    have hθ_pos : 0 < θ := by dsimp [θ]; linarith
    have hx_nn : 0 ≤ θ / S := div_nonneg hθ_pos.le hS0.le
    have hexp_ge : 1 - (θ / S) + (θ / S) ^ 2 / 2 - (θ / S) ^ 3 / 6 ≤ Real.exp (-(θ / S)) := by
      set ψ : ℝ → ℝ := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
      have hψ_der : ∀ t : ℝ, HasDerivAt ψ (-Real.exp (-t) + 1 - t + t ^ 2 / 2) t := fun t => by
        unfold ψ
        have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-t) * (-1)) t :=
          (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
        have h2 : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2 - t ^ 3 / 6) (-1 + t - t ^ 2 / 2) t :=
          ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
            ((hasDerivAt_pow 2 t).div_const 2)).sub
            ((hasDerivAt_pow 3 t).div_const 6)).congr_deriv (by ring)
        exact (h1.sub h2).congr_deriv (by ring)
      have hψ1_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ -Real.exp (-t) + 1 - t + t ^ 2 / 2 := by
        intro t ht
        set ψ1 : ℝ → ℝ := fun s => -Real.exp (-s) + 1 - s + s ^ 2 / 2
        have hψ1_der : ∀ s : ℝ, HasDerivAt ψ1 (Real.exp (-s) - 1 + s) s := fun s => by
          unfold ψ1
          have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-s) * (-1)) s :=
            (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
          exact (((h1.neg.add_const 1).sub (hasDerivAt_id s)).add
            ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv (by ring)
        have hmono : MonotoneOn ψ1 (Ici 0) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => Real.exp (-s) - 1 + s)
            (convex_Ici 0)
            (fun s _ => (hψ1_der s).continuousAt.continuousWithinAt)
            (fun s _ => (hψ1_der s).hasDerivWithinAt)
            (fun s _ => by linarith [Real.add_one_le_exp (-s)])
        have h0 : ψ1 0 = 0 := by simp [ψ1]
        exact h0 ▸ hmono (by simp : (0 : ℝ) ∈ Ici 0) ht ht
      have hmono : MonotoneOn ψ (Ici 0) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => -Real.exp (-t) + 1 - t + t ^ 2 / 2)
          (convex_Ici 0)
          (fun t _ => (hψ_der t).continuousAt.continuousWithinAt)
          (fun t _ => (hψ_der t).hasDerivWithinAt)
          (fun t ht => hψ1_nn t (le_of_lt (by simpa [interior_Ici] using ht)))
      have h0 : ψ 0 = 0 := by simp [ψ]
      have := h0 ▸ hmono (by simp : (0 : ℝ) ∈ Ici 0) hx_nn hx_nn
      unfold ψ at this; linarith
    have hpoly : 1 - θ < 1 - (θ / S) + (θ / S) ^ 2 / 2 - (θ / S) ^ 3 / 6 := by
      have hdiff : (1 - (θ / S) + (θ / S) ^ 2 / 2 - (θ / S) ^ 3 / 6) - (1 - θ) =
          θ * h * (6 - 16 * h - 6 * h ^ 2) / (6 * S ^ 3) := by
        rw [hS_eq]; dsimp [θ]; field_simp [show (1 - h : ℝ) ≠ 0 by linarith]; ring
      have hpos : 0 < θ * h * (6 - 16 * h - 6 * h ^ 2) / (6 * S ^ 3) := by
        apply div_pos
        · apply mul_pos (mul_pos hθ_pos hh_pos)
          nlinarith [sq_nonneg h]
        · positivity
      linarith
    linarith
  obtain ⟨ξ₀, _, hξ₀⟩ := hinit
  by_contra hbad; push Not at hbad
  obtain ⟨ξb, hξbT, hξb_ge⟩ := hbad
  set Z : Set ℝ := {ξ ∈ Icc ξ₀ T | θ * f ξ ≤ d ξ}
  have hZ_ne : Z.Nonempty := by
    have hge : ξ₀ ≤ ξb := by by_contra hlt; push Not at hlt; linarith [hξ₀ ξb hlt.le]
    exact ⟨ξb, ⟨hge, hξbT⟩, hξb_ge⟩
  have hZ_bdd : BddBelow Z := ⟨ξ₀, fun ξ hξ => hξ.1.1⟩
  have hZ_closed : IsClosed Z := isClosed_Icc.inter (isClosed_le (continuous_const.mul hf_cont) hd_cont)
  set ξ₁ := sInf Z
  have hξ₁_mem : ξ₁ ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
  have hlt_before : ∀ τ < ξ₁, d τ < θ * f τ := fun τ hτ => by
    by_cases h0 : τ ≤ ξ₀
    · exact hξ₀ τ h0
    · push Not at h0; by_contra hge; push Not at hge
      linarith [csInf_le hZ_bdd ⟨⟨h0.le, hτ.le.trans hξ₁_mem.1.2⟩, hge⟩]
  set g : ℝ → ℝ := fun τ => Real.log (f τ) - (θ / S) * τ
  have hg_der : ∀ τ ≤ T, HasDerivAt g (deriv f τ / f τ - θ / S) τ := fun τ hτ => by
    unfold g
    exact ((hder τ).log (hf_pos τ hτ).ne').sub
      (((hasDerivAt_id τ).const_mul (θ / S)).congr_deriv (by ring))
  have hg_anti : AntitoneOn g (Icc (ξ₁ - 1) ξ₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun τ => deriv f τ / f τ - θ / S)
      (convex_Icc (ξ₁ - 1) ξ₁)
      (fun τ hτ => (hg_der τ (hτ.2.trans hξ₁_mem.1.2)).continuousAt.continuousWithinAt)
      (fun τ hτ => (hg_der τ ((interior_subset hτ).2.trans hξ₁_mem.1.2)).hasDerivWithinAt) ?_
    intro τ hτ
    have hτ_lt : τ < ξ₁ := (by simpa [interior_Icc] using hτ : τ ∈ Ioo (ξ₁ - 1) ξ₁).2
    have hτT : τ ≤ T := hτ_lt.le.trans hξ₁_mem.1.2
    have hd_lt : d τ < θ * f τ := hlt_before τ hτ_lt
    have hq_le1 : 1 - J' * ((1 - k) * f τ + k * f (τ - 1)) ≤ 1 := by
      have h1 : (1 - k) * f τ + k * f (τ - 1) = f τ - k * d τ := by dsimp [d]; ring
      rw [h1]
      have h2 : k * d τ ≤ (1 / 2) * f τ := by
        have := mul_le_mul_of_nonneg_left hd_lt.le hk
        nlinarith [hf_pos τ hτT]
      nlinarith [hf_pos τ hτT]
    have hderiv_le : deriv f τ ≤ (θ / S) * f τ := by
      have h1 : S * deriv f τ ≤ d τ := by
        rw [hode τ hτT]; exact mul_le_of_le_one_left (hd_pos τ hτT).le hq_le1
      rw [div_mul_eq_mul_div, le_div_iff₀ hS0]
      linarith
    have := (div_le_iff₀ (hf_pos τ hτT)).mpr hderiv_le
    linarith
  have hlog_le : g ξ₁ ≤ g (ξ₁ - 1) :=
    hg_anti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hratio : Real.exp (-(θ / S)) ≤ f (ξ₁ - 1) / f ξ₁ := by
    have h1 : Real.log (f ξ₁) - Real.log (f (ξ₁ - 1)) ≤ θ / S := by
      unfold g at hlog_le; linarith
    have h2 : -(θ / S) ≤ Real.log (f (ξ₁ - 1) / f ξ₁) := by
      rw [Real.log_div (hf_pos _ (by linarith [hξ₁_mem.1.2])).ne' (hf_pos _ hξ₁_mem.1.2).ne']
      linarith
    calc Real.exp (-(θ / S)) ≤ Real.exp (Real.log (f (ξ₁ - 1) / f ξ₁)) := Real.exp_le_exp.mpr h2
      _ = f (ξ₁ - 1) / f ξ₁ := Real.exp_log (div_pos (hf_pos _ (by linarith [hξ₁_mem.1.2]))
          (hf_pos _ hξ₁_mem.1.2))
  have hd_lt : d ξ₁ < θ * f ξ₁ := by
    have h1 : f ξ₁ * Real.exp (-(θ / S)) ≤ f (ξ₁ - 1) := by
      have := (le_div_iff₀ (hf_pos ξ₁ hξ₁_mem.1.2)).mp hratio; linarith
    have h2 : d ξ₁ ≤ f ξ₁ * (1 - Real.exp (-(θ / S))) := by dsimp [d]; linarith
    have h3 : f ξ₁ * (1 - Real.exp (-(θ / S))) < θ * f ξ₁ := by
      have := mul_lt_mul_of_pos_left hbarrier_ineq (hf_pos ξ₁ hξ₁_mem.1.2)
      linarith
    linarith
  linarith [hξ₁_mem.2]

private lemma tendsto_sub_div_add_two (a b : ℝ) :
    Tendsto (fun n : ℕ => a - b / ((n : ℝ) + 2)) atTop (𝓝 a) := by
  have h0 : Tendsto (fun n : ℕ => b / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  simpa using tendsto_const_nhds.sub h0

set_option maxHeartbeats 1600000 in
/-- **LEMMA 3 (Existence)** from section 6.2 of SELECTION.md:
    For every `p_l > p_r > 0` and `k ≥ 0`, there exists `S ∈ (p_r / p_l, 1)` and `f : ℝ → ℝ`
    satisfying `IsWave p_l p_r k S f`. -/
theorem exists_wave {p_l p_r k : ℝ} (hpr_pos : 0 < p_r) (hpr_lt : p_r < p_l) (hk : 0 ≤ k) :
    ∃ S ∈ Ioo (p_r / p_l) 1, ∃ f : ℝ → ℝ, IsWave p_l p_r k S f := by
  have hpl_pos : 0 < p_l := hpr_pos.trans hpr_lt
  set J' := (p_l - p_r) / p_l
  have hJ'0 : 0 < J' := div_pos (sub_pos.mpr hpr_lt) hpl_pos
  have hJ'1 : J' < 1 := by dsimp [J']; rw [div_lt_one hpl_pos]; linarith
  have h1J' : 1 - J' = p_r / p_l := by dsimp [J']; field_simp [hpl_pos.ne']; ring
  set h_near := min (min (1 / 16 : ℝ) (J' / 40)) (1 / (16 * (k + 1)))
  have hh_near_pos : 0 < h_near := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  set S_near := 1 - h_near
  set S_hi := 1 - h_near / 2
  have hS_near_gt : 1 - J' < S_near := by
    have : h_near ≤ J' / 40 := (min_le_left _ _).trans (min_le_right _ _)
    dsimp [S_near]; linarith
  have hS_near_lt_hi : S_near < S_hi := by dsimp [S_near, S_hi]; linarith
  have hS_hi_lt1 : S_hi < 1 := by dsimp [S_hi]; linarith
  have hS₁_pos : 0 < 1 - J' := by linarith
  set α_near := 8 * (1 - S_near) / J'
  have hα_near_pos : 0 < α_near := by
    have : 0 < 1 - S_near := by dsimp [S_near]; linarith
    positivity
  -- Uniform -∞ series on [1 - J', S_hi], with r ≤ α_near / 2 so f0 ≤ (2/3) * α_near < α_near on (-∞, 0]!
  obtain ⟨r, hr_pos, hr_le_α, hinit_mem, hinit_dpos, hinit_bot, hinit_ratio, hinit_der, hinit_ode,
      hinit_cont⟩ := wave_at_neg_infty_uniform hJ'0 hk hS₁_pos (hS_near_gt.trans hS_near_lt_hi).le
        hS_hi_lt1 (show 0 < α_near / 2 by linarith)
  set f0 : ℝ → ℝ → ℝ := fun S ξ => waveSeries J' k (muOfS S) (r * Real.exp (muOfS S * ξ))
  have hglob_ex : ∀ S : ℝ, S ∈ Icc (1 - J') S_hi →
      ∃ f : ℝ → ℝ,
        (∀ ξ ≤ 0, f ξ = f0 S ξ) ∧
        (∀ ξ, HasDerivAt f (clampedRHS J' k S (f (ξ - 1)) (f ξ)) ξ) := by
    intro S hS
    have hS0 : 0 < S := hS₁_pos.trans_le hS.1
    obtain ⟨f, hfeq, hfder, hfode⟩ := global_continuation hJ'0.le hk hS0
      (fun ξ hξ => ⟨(hinit_mem S hS ξ hξ).1.le, (hinit_mem S hS ξ hξ).2.2.le⟩)
      (hinit_der S hS) (hinit_ode S hS)
    exact ⟨f, hfeq, fun ξ => by have h := hfder ξ; rw [← hfode ξ]; exact h⟩
  classical
  let fFam : ℝ → ℝ → ℝ := fun S =>
    if h : S ∈ Icc (1 - J') S_hi then Classical.choose (hglob_ex S h) else 0
  have hfFam_init : ∀ S ∈ Icc (1 - J') S_hi, ∀ ξ ≤ 0, fFam S ξ = f0 S ξ := fun S hS ξ hξ => by
    simp only [fFam, dif_pos hS]; exact (Classical.choose_spec (hglob_ex S hS)).1 ξ hξ
  have hfFam_der : ∀ S ∈ Icc (1 - J') S_hi, ∀ ξ,
      HasDerivAt (fFam S) (clampedRHS J' k S (fFam S (ξ - 1)) (fFam S ξ)) ξ := fun S hS ξ => by
    simp only [fFam, dif_pos hS]; exact (Classical.choose_spec (hglob_ex S hS)).2 ξ
  have hfFam_cont : ∀ S ∈ Icc (1 - J') S_hi, Continuous (fFam S) := fun S hS =>
    continuous_iff_continuousAt.mpr fun ξ => (hfFam_der S hS ξ).continuousAt
  have hfFam_hd_init : ∀ S ∈ Icc (1 - J') S_hi, ∀ ξ ≤ 0,
      0 < fFam S ξ - fFam S (ξ - 1) := by
    intro S hS ξ hξ
    rw [hfFam_init S hS ξ hξ, hfFam_init S hS (ξ - 1) (by linarith)]
    have hstrict : StrictMonoOn (f0 S) (Icc (ξ - 1) ξ) :=
      strictMonoOn_of_hasDerivWithinAt_pos (f' := deriv (f0 S)) (convex_Icc (ξ - 1) ξ)
        (fun x hx => (hinit_der S hS x (hx.2.trans hξ)).continuousAt.continuousWithinAt)
        (fun x hx => (hinit_der S hS x ((interior_subset hx).2.trans hξ)).hasDerivWithinAt)
        (fun x hx => hinit_dpos S hS x ((interior_subset hx).2.trans hξ))
    linarith [hstrict ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)]
  have hfFam_unif : ∀ N : ℕ, ∀ S ∈ Icc (1 - J') S_hi, ∀ ε > 0, ∃ δ > 0,
      ∀ S' ∈ Icc (1 - J') S_hi, |S' - S| < δ →
      ∀ ξ ∈ Icc (-1 : ℝ) (N : ℝ), |fFam S' ξ - fFam S ξ| < ε :=
    continuous_dep_compact hJ'0.le hk hS₁_pos (hS_near_gt.trans hS_near_lt_hi).le hfFam_der
      (fun S hS ε hε => by
        obtain ⟨δ, hδ_pos, hδ⟩ := hinit_cont S hS ε hε
        refine ⟨δ, hδ_pos, fun S' hS' hdist ξ hξ => ?_⟩
        rw [hfFam_init S' hS' ξ hξ.2, hfFam_init S hS ξ hξ.2]
        exact hδ S' hS' hdist ξ hξ.2)
  -- Sets A and B in Ico (1 - J') S_hi
  set A : Set ℝ := {S ∈ Ico (1 - J') S_hi | ∃ ξ > 0, 1 < fFam S ξ}
  set B : Set ℝ := {S ∈ Ico (1 - J') S_hi | ∃ L < 1, ∀ ξ, fFam S ξ ≤ L}
  have hA_sub : A ⊆ Ico (1 - J') S_hi := fun _ h => h.1
  have hB_sub : B ⊆ Ico (1 - J') S_hi := fun _ h => h.1
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun S hA hB => by
    obtain ⟨ξ, _, hgt⟩ := hA.2
    obtain ⟨L, hL1, hle⟩ := hB.2
    linarith [hle ξ]
  -- If S ∉ A then fFam S ξ < 1 for ALL ξ
  have hnotA_lt1 : ∀ S ∈ Icc (1 - J') S_hi, (¬ ∃ ξ > 0, 1 < fFam S ξ) →
      ∀ ξ, fFam S ξ < 1 := by
    intro S hS hnotA ξ
    by_contra hge; push Not at hge
    set Z : Set ℝ := {x | 0 ≤ x ∧ 1 ≤ fFam S x}
    have hZ_ne : Z.Nonempty := by
      have hpos : 0 ≤ ξ := by
        by_contra hlt; push Not at hlt
        have := (hinit_mem S hS ξ hlt.le).2.2
        rw [← hfFam_init S hS ξ hlt.le] at this; linarith
      exact ⟨ξ, hpos, hge⟩
    have hZ_bdd : BddBelow Z := ⟨0, fun x hx => hx.1⟩
    have hZ_closed : IsClosed Z := isClosed_Ici.inter (isClosed_le continuous_const (hfFam_cont S hS))
    set ξ₀ := sInf Z
    have hξ₀_mem : ξ₀ ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
    have hξ₀_pos : 0 < ξ₀ := by
      by_contra hle; push Not at hle
      have : ξ₀ = 0 := le_antisymm hle hξ₀_mem.1
      rw [this] at hξ₀_mem
      have := (hinit_mem S hS 0 le_rfl).2.2
      rw [← hfFam_init S hS 0 le_rfl] at this; linarith [hξ₀_mem.2]
    have hlt_before : ∀ τ < ξ₀, fFam S τ < 1 := fun τ hτ => by
      by_cases h0 : τ ≤ 0
      · rw [hfFam_init S hS τ h0]; exact (hinit_mem S hS τ h0).2.2
      · push Not at h0; by_contra hge'; push Not at hge'
        linarith [csInf_le hZ_bdd ⟨h0.le, hge'⟩]
    have hξ₀_eq1 : fFam S ξ₀ = 1 := by
      refine le_antisymm ?_ hξ₀_mem.2
      by_contra hgt; push Not at hgt
      exact hnotA ⟨ξ₀, hξ₀_pos, hgt⟩
    have hS0 : 0 < S := hS₁_pos.trans_le hS.1
    have hprev_lt1 : fFam S (ξ₀ - 1) < 1 := hlt_before (ξ₀ - 1) (by linarith)
    have hprev_nn : 0 ≤ fFam S (ξ₀ - 1) := by
      by_cases h0 : ξ₀ - 1 ≤ 0
      · rw [hfFam_init S hS (ξ₀ - 1) h0]; exact (hinit_mem S hS (ξ₀ - 1) h0).1.le
      · have := clamped_exact_and_pos hJ'0 hJ'1 hk hS0 (hfFam_der S hS)
          (fun τ hτ => by rw [hfFam_init S hS τ hτ]; exact (hinit_mem S hS τ hτ).1)
          (hfFam_hd_init S hS) (fun τ hτ => hlt_before τ (by linarith)) (T := ξ₀ - 1)
        exact (this.1 (ξ₀ - 1) le_rfl).1.le
    have hder_pos : 0 < deriv (fFam S) ξ₀ := by
      rw [(hfFam_der S hS ξ₀).deriv,
          clampedRHS_eq_exact ⟨hprev_nn, hprev_lt1.le⟩ ⟨by linarith, by linarith⟩, hξ₀_eq1]
      apply div_pos _ hS0
      apply mul_pos _ (by linarith)
      have : (1 - k) * 1 + k * fFam S (ξ₀ - 1) = 1 - k * (1 - fFam S (ξ₀ - 1)) := by ring
      rw [this]
      have hk_nn : 0 ≤ k * (1 - fFam S (ξ₀ - 1)) := mul_nonneg hk (by linarith)
      nlinarith
    have hlim : Tendsto (fun t : ℝ => (fFam S t - fFam S ξ₀) / (t - ξ₀)) (𝓝[>] ξ₀)
        (𝓝 (deriv (fFam S) ξ₀)) := by
      have hd := hfFam_der S hS ξ₀
      rw [← hd.deriv] at hd
      have hne : ∀ t : ℝ, t ∈ Ioi ξ₀ → t ≠ ξ₀ := fun _ ht => ne_of_gt ht
      have hs := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono _ hne)
      refine hs.congr fun t => ?_
      simp [slope, smul_eq_mul, div_eq_inv_mul]
    obtain ⟨t, ht_pos, ht_gt⟩ :=
      ((hlim.eventually (lt_mem_nhds hder_pos)).and self_mem_nhdsWithin).exists
    have hsub : 0 < t - ξ₀ := sub_pos.mpr ht_gt
    have : 0 < fFam S t - fFam S ξ₀ := (div_pos_iff_of_pos_right hsub).mp (by linarith)
    exact hnotA ⟨t, by linarith, by linarith⟩
  -- A is relatively open
  have hA_open : IsOpen (Subtype.val ⁻¹' A : Set (Ico (1 - J') S_hi)) := by
    rw [Metric.isOpen_iff]
    rintro ⟨S, hS⟩ hSA
    obtain ⟨ξ, hξ0, hgt⟩ := hSA.2
    set N := Nat.ceil ξ + 1
    have hξN : ξ ≤ (N : ℝ) := by have := Nat.le_ceil ξ; push_cast [N]; linarith
    obtain ⟨δ, hδ_pos, hδ⟩ := hfFam_unif N S ⟨hS.1, hS.2.le⟩ (fFam S ξ - 1) (by linarith)
    refine ⟨δ, hδ_pos, fun ⟨S', hS'⟩ hdist => ⟨hS', ξ, hξ0, ?_⟩⟩
    have := hδ S' ⟨hS'.1, hS'.2.le⟩ (by simpa [Subtype.dist_eq, Real.dist_eq] using hdist)
      ξ ⟨by linarith, hξN⟩
    linarith [(abs_lt.mp this).1]
  -- B is relatively open
  have hB_open : IsOpen (Subtype.val ⁻¹' B : Set (Ico (1 - J') S_hi)) := by
    rw [Metric.isOpen_iff]
    rintro ⟨S, hS⟩ hSB
    have hS_icc : S ∈ Icc (1 - J') S_hi := ⟨hS.1, hS.2.le⟩
    have hS0 : 0 < S := hS₁_pos.trans_le hS.1
    obtain ⟨L₀, hL₀_lt1, hL₀_le⟩ := hSB.2
    have hlt1 : ∀ ξ, fFam S ξ < 1 := fun ξ => (hL₀_le ξ).trans_lt hL₀_lt1
    have hexact := fun T => clamped_exact_and_pos hJ'0 hJ'1 hk hS0 (hfFam_der S hS_icc)
      (fun τ hτ => by rw [hfFam_init S hS_icc τ hτ]; exact (hinit_mem S hS_icc τ hτ).1)
      (hfFam_hd_init S hS_icc) (fun τ _ => hlt1 τ) (T := T)
    have hf_ode : ∀ ξ, S * deriv (fFam S) ξ =
        (1 - J' * ((1 - k) * fFam S ξ + k * fFam S (ξ - 1))) * (fFam S ξ - fFam S (ξ - 1)) :=
      fun ξ => (hexact ξ).2.1 ξ le_rfl
    have hf_dpos : ∀ ξ, 0 < fFam S ξ - fFam S (ξ - 1) := fun ξ => ((hexact ξ).2.2 ξ le_rfl).1
    have hf_f'pos : ∀ ξ, 0 < deriv (fFam S) ξ := fun ξ => ((hexact ξ).2.2 ξ le_rfl).2
    have hf_mono : Monotone (fFam S) :=
      monotone_of_deriv_nonneg (fun ξ => (hfFam_der S hS_icc ξ).differentiableAt)
        fun ξ => (hf_f'pos ξ).le
    have hf_bdd : BddAbove (range (fFam S)) := ⟨L₀, by rintro _ ⟨ξ, rfl⟩; exact hL₀_le ξ⟩
    set L := sSup (range (fFam S))
    have hL_lt1 : L < 1 := (ciSup_le hL₀_le).trans_lt hL₀_lt1
    have hf_lt_L : ∀ ξ, fFam S ξ < L := fun ξ => by
      have h1 : fFam S ξ < fFam S (ξ + 1) := by have := hf_dpos (ξ + 1); simpa using sub_pos.mp this
      exact h1.trans_le (le_ciSup hf_bdd (ξ + 1))
    have hf_top : Tendsto (fFam S) atTop (𝓝 L) := tendsto_atTop_ciSup hf_mono hf_bdd
    have hd_top : Tendsto (fun ξ => fFam S ξ - fFam S (ξ - 1)) atTop (𝓝 0) := by
      have h := hf_top.sub (hf_top.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))))
      simpa [sub_eq_add_neg] using h
    have hcrit : 1 - J' * L < S := no_supercritical_limit hJ'0 hk hS0
      (fun ξ => by have := hfFam_der S hS_icc ξ; rwa [this.deriv]) hf_ode hf_lt_L hf_dpos hd_top
    set L' := (L + 1) / 2
    have hL_lt_L' : L < L' := by dsimp [L']; linarith
    have hL'_lt1 : L' < 1 := by dsimp [L']; linarith
    set lam := ((1 - J' * L) / S + 1) / 2
    have hlam_lt1 : lam < 1 := by dsimp [lam]; have := (div_lt_one hS0).mpr hcrit; linarith
    have hlam_gt : (1 - J' * L) / S < lam := by dsimp [lam]; have := (div_lt_one hS0).mpr hcrit; linarith
    have hlam_pos : 0 < lam := by
      have hL_pos : 0 < L := by
        have h0 := (hfFam_init S hS_icc 0 le_rfl) ▸ (hinit_mem S hS_icc 0 le_rfl).1
        linarith [hf_lt_L 0]
      have : 0 < (1 - J' * L) / S := div_pos (by nlinarith) hS0
      linarith
    set gap := lam * S - (1 - J' * L)
    have hgap_pos : 0 < gap := by dsimp [gap]; have := (div_lt_iff₀ hS0).mp hlam_gt; linarith
    set δ₁ := min (S / 2) (gap / (3 * lam))
    have hδ₁_pos : 0 < δ₁ := lt_min (by linarith) (by positivity)
    set sig := gap / (3 * J')
    have hsig_pos : 0 < sig := by positivity
    set η := gap / (3 * J' * (k + 1))
    have hη_pos : 0 < η := by positivity
    have hq_lam : ∀ S' f d : ℝ, |S' - S| ≤ δ₁ → L - sig ≤ f → 0 ≤ d → d ≤ η →
        (1 - J' * (f - k * d)) / S' ≤ lam := by
      intro S' f d hSd hfl hd0 hdη
      have hS'_lo : S - δ₁ ≤ S' := by linarith [(abs_le.mp hSd).1]
      have hS'_pos : 0 < S' := by linarith [min_le_left (S / 2) (gap / (3 * lam))]
      rw [div_le_iff₀ hS'_pos]
      have h1 : lam * δ₁ ≤ gap / 3 := by
        have hle : δ₁ ≤ gap / (3 * lam) := min_le_right _ _
        calc lam * δ₁ ≤ lam * (gap / (3 * lam)) := by gcongr
          _ = gap / 3 := by field_simp [hlam_pos.ne']
      have h2 : J' * sig = gap / 3 := by dsimp [sig]; field_simp [hJ'0.ne']
      have h3 : J' * k * η ≤ gap / 3 := by
        dsimp [η]
        have : k / (k + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        calc J' * k * (gap / (3 * J' * (k + 1)))
            = (gap / 3) * (k / (k + 1)) := by field_simp [hJ'0.ne', show (k + 1 : ℝ) ≠ 0 by positivity]
          _ ≤ (gap / 3) * 1 := by gcongr
          _ = gap / 3 := by ring
      have hgap_eq : gap = lam * S - 1 + J' * L := by dsimp [gap]; ring
      have hmul_lo : lam * (S - δ₁) ≤ lam * S' := mul_le_mul_of_nonneg_left hS'_lo hlam_pos.le
      have hmul_f : J' * (L - sig) ≤ J' * f := mul_le_mul_of_nonneg_left hfl hJ'0.le
      have hmul_d : J' * k * d ≤ J' * k * η := mul_le_mul_of_nonneg_left hdη (by positivity)
      linarith
    set η₁ := min (η / 2) ((1 - lam) * (L' - L) / (4 * lam))
    have hη₁_pos : 0 < η₁ := lt_min (by positivity) (by positivity)
    obtain ⟨ξa, hξa⟩ := (hf_top.eventually (lt_mem_nhds (by linarith : L - sig / 2 < L))).exists_forall_of_atTop
    obtain ⟨ξb, hξb⟩ := (hd_top.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η₁ / 2))).exists_forall_of_atTop
    set ξ₁ := max (max ξa ξb) 0 + 1
    have hξ₁_ge1 : 1 ≤ ξ₁ := by linarith [le_max_right (max ξa ξb) 0]
    have hξ₁_f : L - sig / 2 < fFam S (ξ₁ - 1) := hξa (ξ₁ - 1) (by
      linarith [le_max_left ξa ξb, le_max_left (max ξa ξb) 0])
    have hξ₁_d : ∀ τ ∈ Icc (ξ₁ - 1) ξ₁, fFam S τ - fFam S (τ - 1) < η₁ / 2 := fun τ hτ =>
      hξb τ (by linarith [hτ.1, le_max_right ξa ξb, le_max_left (max ξa ξb) 0])
    set N := Nat.ceil ξ₁ + 1
    have hξ₁_N : ξ₁ ≤ (N : ℝ) := by have := Nat.le_ceil ξ₁; push_cast [N]; linarith
    set εu := min (min ((L' - L) / 2) (sig / 2)) (η₁ / 4)
    have hεu_pos : 0 < εu := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
    obtain ⟨δu, hδu_pos, hδu⟩ := hfFam_unif N S hS_icc εu hεu_pos
    refine ⟨min δu δ₁, lt_min hδu_pos hδ₁_pos, fun ⟨S', hS'⟩ hdist => ?_⟩
    have hS'_icc : S' ∈ Icc (1 - J') S_hi := ⟨hS'.1, hS'.2.le⟩
    have hS'0 : 0 < S' := hS₁_pos.trans_le hS'.1
    have hdist' : |S' - S| < min δu δ₁ := by simpa [Subtype.dist_eq, Real.dist_eq] using hdist
    have hclose : ∀ τ ∈ Icc (-1 : ℝ) (N : ℝ), |fFam S' τ - fFam S τ| < εu :=
      hδu S' hS'_icc (hdist'.trans_le (min_le_left _ _))
    have hSd_le : |S' - S| ≤ δ₁ := (hdist'.trans_le (min_le_right _ _)).le
    have hinit_L' : ∀ τ ≤ ξ₁, fFam S' τ < L' := by
      intro τ hτ
      by_cases h0 : τ ≤ 0
      · have hmono0 : fFam S' τ ≤ fFam S' 0 := by
          have hs := strictMonoOn_of_hasDerivWithinAt_pos (f' := deriv (f0 S')) (convex_Iic 0)
            (fun x hx => (hinit_der S' hS'_icc x hx).continuousAt.continuousWithinAt)
            (fun x hx => (hinit_der S' hS'_icc x (interior_subset hx)).hasDerivWithinAt)
            (fun x hx => hinit_dpos S' hS'_icc x (interior_subset hx))
          rw [hfFam_init S' hS'_icc τ h0, hfFam_init S' hS'_icc 0 le_rfl]
          exact hs.monotoneOn (mem_Iic.mpr h0) (mem_Iic.mpr le_rfl) h0
        have hc0 := hclose 0 ⟨by norm_num, by linarith [Nat.cast_nonneg (α := ℝ) N]⟩
        have hε_le : εu ≤ (L' - L) / 2 := (min_le_left _ _).trans (min_le_left _ _)
        linarith [(abs_lt.mp hc0).2, hf_lt_L 0]
      · push Not at h0
        have hc := hclose τ ⟨by linarith, hτ.trans hξ₁_N⟩
        have hε_le : εu ≤ (L' - L) / 2 := (min_le_left _ _).trans (min_le_left _ _)
        linarith [(abs_lt.mp hc).2, hf_lt_L τ]
    have hξ₁_f' : L - sig < fFam S' (ξ₁ - 1) := by
      have hc := hclose (ξ₁ - 1) ⟨by linarith, by linarith⟩
      have hε_le : εu ≤ sig / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith [(abs_lt.mp hc).1]
    have hξ₁_d' : ∀ τ ∈ Icc (ξ₁ - 1) ξ₁, fFam S' τ - fFam S' (τ - 1) < η₁ := by
      intro τ hτ
      have hc1 := hclose τ ⟨by linarith [hτ.1], hτ.2.trans hξ₁_N⟩
      have hc2 := hclose (τ - 1) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hε_le : εu ≤ η₁ / 4 := min_le_right _ _
      linarith [(abs_lt.mp hc1).2, (abs_lt.mp hc2).1, hξ₁_d τ hτ]
    have htrap : ∀ ξ ≥ ξ₁, fFam S' ξ < L' ∧ fFam S' ξ - fFam S' (ξ - 1) < η := by
      by_contra hbad; push Not at hbad
      set Z : Set ℝ := {x | ξ₁ ≤ x ∧ (L' ≤ fFam S' x ∨ η ≤ fFam S' x - fFam S' (x - 1))}
      have hZ_ne : Z.Nonempty := by
        obtain ⟨x, hx1, hxb⟩ := hbad
        exact ⟨x, hx1, by by_cases h : L' ≤ fFam S' x; exact Or.inl h; exact Or.inr (hxb (lt_of_not_ge h))⟩
      have hZ_bdd : BddBelow Z := ⟨ξ₁, fun x hx => hx.1⟩
      have hZ_closed : IsClosed Z := isClosed_Ici.inter
        ((isClosed_le continuous_const (hfFam_cont S' hS'_icc)).union
         (isClosed_le continuous_const ((hfFam_cont S' hS'_icc).sub
           ((hfFam_cont S' hS'_icc).comp (continuous_id.sub continuous_const)))))
      set Ξ := sInf Z
      have hΞ_mem : Ξ ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
      have hΞ_gt : ξ₁ < Ξ := by
        by_contra hle; push Not at hle
        have : Ξ = ξ₁ := le_antisymm hle hΞ_mem.1
        rw [this] at hΞ_mem
        rcases hΞ_mem.2 with hL | hd
        · linarith [hinit_L' ξ₁ le_rfl]
        · linarith [hξ₁_d' ξ₁ ⟨by linarith, le_rfl⟩, min_le_left (η / 2) ((1 - lam) * (L' - L) / (4 * lam))]
      have hlt_all : ∀ τ < Ξ, fFam S' τ < L' := fun τ hτ => by
        by_cases h1 : τ ≤ ξ₁
        · exact hinit_L' τ h1
        · push Not at h1; by_contra hge; push Not at hge
          linarith [csInf_le hZ_bdd ⟨h1.le, Or.inl hge⟩]
      have hd_all : ∀ τ ∈ Icc (ξ₁ - 1) Ξ, fFam S' τ - fFam S' (τ - 1) ≤ η := by
        intro τ hτ
        by_cases h1 : τ ≤ ξ₁
        · linarith [hξ₁_d' τ ⟨hτ.1, h1⟩, min_le_left (η / 2) ((1 - lam) * (L' - L) / (4 * lam))]
        · push Not at h1
          by_cases heq : τ = Ξ
          · subst heq
            have hseq : Tendsto (fun n : ℕ =>
                fFam S' (Ξ - (Ξ - ξ₁) / ((n : ℝ) + 2)) -
                fFam S' (Ξ - (Ξ - ξ₁) / ((n : ℝ) + 2) - 1)) atTop
                (𝓝 (fFam S' Ξ - fFam S' (Ξ - 1))) := by
              have harg := tendsto_sub_div_add_two Ξ (Ξ - ξ₁)
              exact ((hfFam_cont S' hS'_icc).continuousAt.tendsto.comp harg).sub
                ((hfFam_cont S' hS'_icc).continuousAt.tendsto.comp (harg.sub tendsto_const_nhds))
            exact le_of_tendsto' hseq fun n => by
              have hpos : 0 < (Ξ - ξ₁) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
              have hle1 : (Ξ - ξ₁) / ((n : ℝ) + 2) ≤ Ξ - ξ₁ := div_le_self (by linarith) (by linarith)
              by_contra hgt; push Not at hgt
              linarith [csInf_le hZ_bdd ⟨by linarith, Or.inr hgt.le⟩]
          · by_contra hgt; push Not at hgt
            have hlt : τ < Ξ := lt_of_le_of_ne hτ.2 heq
            linarith [csInf_le hZ_bdd ⟨h1.le, Or.inr hgt.le⟩]
      have hΞ_lt1 : fFam S' Ξ < 1 := by
        have hseq : Tendsto (fun n : ℕ => fFam S' (Ξ - (Ξ - ξ₁) / ((n : ℝ) + 2))) atTop (𝓝 (fFam S' Ξ)) :=
          (hfFam_cont S' hS'_icc).continuousAt.tendsto.comp (tendsto_sub_div_add_two Ξ (Ξ - ξ₁))
        exact (le_of_tendsto' hseq fun n => (hlt_all _ (by
          have : 0 < (Ξ - ξ₁) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity); linarith)).le).trans_lt hL'_lt1
      have hex' := clamped_exact_and_pos hJ'0 hJ'1 hk hS'0 (hfFam_der S' hS'_icc)
        (fun τ hτ => by rw [hfFam_init S' hS'_icc τ hτ]; exact (hinit_mem S' hS'_icc τ hτ).1)
        (hfFam_hd_init S' hS'_icc)
        (fun τ hτ => if h : τ = Ξ then h ▸ hΞ_lt1 else (hlt_all τ (lt_of_le_of_ne hτ h)).trans hL'_lt1)
        (T := Ξ)
      have hmono' : MonotoneOn (fFam S') (Iic Ξ) :=
        monotoneOn_of_deriv_nonneg (convex_Iic Ξ)
          (hfFam_cont S' hS'_icc).continuousOn
          (fun τ _ => (hfFam_der S' hS'_icc τ).differentiableAt.differentiableWithinAt)
          (fun τ hτ => (hex'.2.2 τ (interior_subset hτ)).2.le)
      have hderiv_le : ∀ τ ∈ Icc (ξ₁ - 1) Ξ,
          deriv (fFam S') τ ≤ lam * (fFam S' τ - fFam S' (τ - 1)) := by
        intro τ hτ
        have hodeτ := hex'.2.1 τ hτ.2
        have hfge : L - sig ≤ fFam S' τ :=
          hξ₁_f'.le.trans (hmono' (by linarith : ξ₁ - 1 ≤ Ξ) hτ.2 hτ.1)
        have hd0 : 0 ≤ fFam S' τ - fFam S' (τ - 1) := (hex'.2.2 τ hτ.2).1.le
        have hq := hq_lam S' (fFam S' τ) (fFam S' τ - fFam S' (τ - 1)) hSd_le hfge hd0 (hd_all τ hτ)
        have hderiv_eq : deriv (fFam S') τ =
            ((1 - J' * (fFam S' τ - k * (fFam S' τ - fFam S' (τ - 1)))) / S') *
              (fFam S' τ - fFam S' (τ - 1)) := by
          have : (1 - k) * fFam S' τ + k * fFam S' (τ - 1) =
              fFam S' τ - k * (fFam S' τ - fFam S' (τ - 1)) := by ring
          rw [this] at hodeτ
          rw [div_mul_eq_mul_div, eq_div_iff hS'0.ne']; linarith
        rw [hderiv_eq]; exact mul_le_mul_of_nonneg_right hq hd0
      have hder_cont : Continuous (deriv (fFam S')) := by
        have hfun : deriv (fFam S') = fun τ => clampedRHS J' k S' (fFam S' (τ - 1)) (fFam S' τ) := by
          ext τ; exact (hfFam_der S' hS'_icc τ).deriv
        rw [hfun]
        have hc := hfFam_cont S' hS'_icc
        have hc1 := clamp02_lipschitz.continuous.comp hc
        have hc2 := clamp02_lipschitz.continuous.comp
          (hc.comp (continuous_id.sub (continuous_const (y := (1 : ℝ)))))
        exact ((continuous_const.sub (continuous_const.mul
          ((continuous_const.mul hc1).add (continuous_const.mul hc2)))).mul
          (hc1.sub hc2)).div_const S'
      have hcd : Continuous (fun τ => fFam S' τ - fFam S' (τ - 1)) :=
        (hfFam_cont S' hS'_icc).sub ((hfFam_cont S' hS'_icc).comp (continuous_id.sub continuous_const))
      have hd_Ξ_lt : fFam S' Ξ - fFam S' (Ξ - 1) < η := by
        have hftc : fFam S' Ξ - fFam S' (Ξ - 1) = ∫ τ in (Ξ - 1)..Ξ, deriv (fFam S') τ :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun τ _ => by have := hfFam_der S' hS'_icc τ; rwa [this.deriv])
            (hder_cont.intervalIntegrable _ _)).symm
        rw [hftc]
        have h1 : (∫ τ in (Ξ - 1)..Ξ, deriv (fFam S') τ) ≤
            ∫ τ in (Ξ - 1)..Ξ, (lam * (fFam S' τ - fFam S' (τ - 1))) :=
          intervalIntegral.integral_mono_on (by linarith) (hder_cont.intervalIntegrable _ _)
            ((hcd.const_mul lam).intervalIntegrable _ _) fun τ hτ =>
              hderiv_le τ ⟨by linarith [hτ.1], hτ.2⟩
        have h2 : (∫ τ in (Ξ - 1)..Ξ, (lam * (fFam S' τ - fFam S' (τ - 1)))) ≤
            ∫ _ in (Ξ - 1)..Ξ, (lam * η) :=
          intervalIntegral.integral_mono_on (by linarith)
            ((hcd.const_mul lam).intervalIntegrable _ _) intervalIntegrable_const fun τ hτ =>
              mul_le_mul_of_nonneg_left (hd_all τ ⟨by linarith [hτ.1], hτ.2⟩) hlam_pos.le
        have h3 : (∫ _ in (Ξ - 1)..Ξ, (lam * η)) = lam * η := by simp
        nlinarith
      have hf_Ξ_lt : fFam S' Ξ < L' := by
        set D := fFam S' Ξ - fFam S' ξ₁
        have hftc : D = ∫ τ in ξ₁..Ξ, deriv (fFam S') τ :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun τ _ => by have := hfFam_der S' hS'_icc τ; rwa [this.deriv])
            (hder_cont.intervalIntegrable _ _)).symm
        have h1 : D ≤ lam * ∫ τ in ξ₁..Ξ, (fFam S' τ - fFam S' (τ - 1)) := by
          rw [hftc, ← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_mono_on hΞ_gt.le (hder_cont.intervalIntegrable _ _)
            ((hcd.const_mul lam).intervalIntegrable _ _) fun τ hτ =>
              hderiv_le τ ⟨by linarith [hτ.1], hτ.2⟩
        have h2 : (∫ τ in ξ₁..Ξ, (fFam S' τ - fFam S' (τ - 1))) ≤ D + η₁ := by
          have := integral_d_le_sub (hfFam_cont S' hS'_icc) (hmono'.mono fun x hx => hx.2) hΞ_gt.le
          have hd1 := hξ₁_d' ξ₁ ⟨by linarith, le_rfl⟩
          dsimp [D]; linarith
        have hD_le := trapping_estimate hlam_lt1 (h1.trans (mul_le_mul_of_nonneg_left h2 hlam_pos.le))
        have hD_lt : D < (L' - L) / 2 := by
          have hη1_le : η₁ ≤ (1 - lam) * (L' - L) / (4 * lam) := min_le_right _ _
          have hcalc : lam * η₁ / (1 - lam) ≤ (L' - L) / 4 := by
            rw [div_le_iff₀ (by linarith : 0 < 1 - lam)]
            calc lam * η₁ ≤ lam * ((1 - lam) * (L' - L) / (4 * lam)) := by gcongr
              _ = (L' - L) / 4 * (1 - lam) := by field_simp [hlam_pos.ne']
          linarith
        have hξ₁_lt : fFam S' ξ₁ < (L + L') / 2 := by
          have hc := hclose ξ₁ ⟨by linarith, hξ₁_N⟩
          have hε_le : εu ≤ (L' - L) / 2 := (min_le_left _ _).trans (min_le_left _ _)
          linarith [(abs_lt.mp hc).2, hf_lt_L ξ₁]
        dsimp [D] at hD_lt; linarith
      rcases hΞ_mem.2 with hL | hd <;> linarith
    refine ⟨hS', L', hL'_lt1, fun ξ => ?_⟩
    by_cases h1 : ξ ≤ ξ₁
    · exact (hinit_L' ξ h1).le
    · push Not at h1; exact (htrap ξ h1.le).1.le
  -- 1 - J' ∈ A
  have h1J'_mem_A : 1 - J' ∈ A := by
    refine ⟨⟨le_rfl, hS_near_gt.trans hS_near_lt_hi⟩, ?_⟩
    by_contra hnotA
    have hS_icc : 1 - J' ∈ Icc (1 - J') S_hi := ⟨le_rfl, (hS_near_gt.trans hS_near_lt_hi).le⟩
    have hlt1 : ∀ ξ, fFam (1 - J') ξ < 1 := hnotA_lt1 (1 - J') hS_icc hnotA
    have hex := fun T => clamped_exact_and_pos hJ'0 hJ'1 hk hS₁_pos (hfFam_der (1 - J') hS_icc)
      (fun τ hτ => by rw [hfFam_init (1 - J') hS_icc τ hτ]; exact (hinit_mem (1 - J') hS_icc τ hτ).1)
      (hfFam_hd_init (1 - J') hS_icc) (fun τ _ => hlt1 τ) (T := T)
    have hf_ode : ∀ ξ, (1 - J') * deriv (fFam (1 - J')) ξ =
        (1 - J' * ((1 - k) * fFam (1 - J') ξ + k * fFam (1 - J') (ξ - 1))) *
          (fFam (1 - J') ξ - fFam (1 - J') (ξ - 1)) := fun ξ => (hex ξ).2.1 ξ le_rfl
    have hf_dpos : ∀ ξ, 0 < fFam (1 - J') ξ - fFam (1 - J') (ξ - 1) :=
      fun ξ => ((hex ξ).2.2 ξ le_rfl).1
    have hf_mono : Monotone (fFam (1 - J')) :=
      monotone_of_deriv_nonneg (fun ξ => (hfFam_der (1 - J') hS_icc ξ).differentiableAt)
        fun ξ => ((hex ξ).2.2 ξ le_rfl).2.le
    have hf_bdd : BddAbove (range (fFam (1 - J'))) := ⟨1, by rintro _ ⟨ξ, rfl⟩; exact (hlt1 ξ).le⟩
    have hf_top : Tendsto (fFam (1 - J')) atTop (𝓝 (sSup (range (fFam (1 - J'))))) :=
      tendsto_atTop_ciSup hf_mono hf_bdd
    have hd_top : Tendsto (fun ξ => fFam (1 - J') ξ - fFam (1 - J') (ξ - 1)) atTop (𝓝 0) := by
      have h := hf_top.sub (hf_top.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))))
      simpa [sub_eq_add_neg] using h
    have hcrit := no_supercritical_limit hJ'0 hk hS₁_pos
      (fun ξ => by have := hfFam_der (1 - J') hS_icc ξ; rwa [this.deriv])
      hf_ode hlt1 hf_dpos hd_top
    linarith
  -- S_near ∈ B (hence B is nonempty!)
  have hS_near_in_B : S_near ∈ B := by
    have hS_icc : S_near ∈ Icc (1 - J') S_hi := ⟨hS_near_gt.le, hS_near_lt_hi.le⟩
    have hS0 : 0 < S_near := hS₁_pos.trans hS_near_gt
    have hh_pos : 0 < 1 - S_near := by dsimp [S_near]; linarith
    have hh_lt8 : 1 - S_near < 1 / 8 := by
      have : h_near ≤ 1 / 16 := (min_le_left _ _).trans (min_le_left _ _)
      dsimp [S_near]; linarith
    have hkθ : k * (4 * (1 - S_near)) ≤ 1 / 2 := by
      have hle : h_near ≤ 1 / (16 * (k + 1)) := min_le_right _ _
      have h1 : k * (4 * (1 - S_near)) = 4 * k * h_near := by dsimp [S_near]; ring
      rw [h1]
      have h2 : 4 * k * h_near ≤ 4 * k * (1 / (16 * (k + 1))) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      have h3 : 4 * k * (1 / (16 * (k + 1))) ≤ 1 / 2 := by
        have hpos : (0 : ℝ) < 4 * (k + 1) := by positivity
        rw [show 4 * k * (1 / (16 * (k + 1))) = k / (4 * (k + 1)) by field_simp [hpos.ne']; ring,
            div_le_iff₀ hpos]
        linarith
      exact h2.trans h3
    set L_bd := (7 / 3 : ℝ) * α_near
    have h73α_lt1 : L_bd < 1 := by
      have : h_near ≤ J' / 40 := (min_le_left _ _).trans (min_le_right _ _)
      dsimp [L_bd, α_near, S_near]
      rw [show (7 / 3 : ℝ) * (8 * (1 - (1 - h_near)) / J') = (56 / 3) * (h_near / J') by ring]
      have : h_near / J' ≤ 1 / 40 := (div_le_iff₀ hJ'0).mpr (by linarith)
      linarith
    have hμ_spec := muOfS_spec hS0 (hS_near_lt_hi.trans hS_hi_lt1)
    have hμ_lt : muOfS S_near < 3 * (1 - S_near) :=
      mu_lt_three_h hS0 hμ_spec.1 hh_pos (by linarith) hμ_spec.2
    have hSμ_lt : S_near * muOfS S_near < 4 * (1 - S_near) := by
      have : S_near < 1 := hS_near_lt_hi.trans hS_hi_lt1
      nlinarith
    have hratio : Tendsto (fun ξ => (fFam S_near ξ - fFam S_near (ξ - 1)) / fFam S_near ξ)
        atBot (𝓝 (S_near * muOfS S_near)) := by
      refine (hinit_ratio S_near hS_icc).congr' ?_
      filter_upwards [eventually_le_atBot (0 : ℝ)] with ξ hξ
      rw [hfFam_init S_near hS_icc ξ hξ, hfFam_init S_near hS_icc (ξ - 1) (by linarith)]
    obtain ⟨ξ₀, hξ₀⟩ := (hratio.eventually (gt_mem_nhds hSμ_lt)).exists_forall_of_atBot
    have hinit_bar : ∀ ξ ≤ min ξ₀ 0,
        fFam S_near ξ - fFam S_near (ξ - 1) < 4 * (1 - S_near) * fFam S_near ξ := by
      intro ξ hξ
      have hfpos : 0 < fFam S_near ξ := by
        rw [hfFam_init S_near hS_icc ξ (hξ.trans (min_le_right _ _))]
        exact (hinit_mem S_near hS_icc ξ (hξ.trans (min_le_right _ _))).1
      exact (div_lt_iff₀ hfpos).mp (hξ₀ ξ (hξ.trans (min_le_left _ _)))
    have hinit_lt_α : ∀ ξ ≤ 0, fFam S_near ξ < α_near := by
      intro ξ hξ
      rw [hfFam_init S_near hS_icc ξ hξ]
      have := (hinit_mem S_near hS_icc ξ hξ).2.1
      linarith
    -- Helper: if f < 1 on (-∞, T] then f ≤ L_bd on (-∞, T]
    have hbound_on : ∀ T : ℝ, (∀ τ ≤ T, fFam S_near τ < 1) → ∀ ξ ≤ T, fFam S_near ξ ≤ L_bd := by
      intro T hTlt1 ξ hξT
      have hex := clamped_exact_and_pos hJ'0 hJ'1 hk hS0 (hfFam_der S_near hS_icc)
        (fun τ hτ => by rw [hfFam_init S_near hS_icc τ hτ]; exact (hinit_mem S_near hS_icc τ hτ).1)
        (hfFam_hd_init S_near hS_icc) hTlt1
      have hbar := d_lt_theta_f_on hJ'0 hk hS0 hh_pos hh_lt8 hkθ
        (fun τ => by have := hfFam_der S_near hS_icc τ; rwa [this.deriv])
        hex.2.1 (fun τ hτ => (hex.1 τ hτ).1) (fun τ hτ => (hex.2.2 τ hτ).1)
        ⟨min (min ξ₀ 0) T, min_le_right _ _, fun τ hτ =>
          hinit_bar τ (hτ.trans (min_le_left _ _))⟩
      -- Simpler: pick ξ₀' := min (min ξ₀ 0) T!
      -- Wait: if ξ₀' < T, we have hinit_bar on (-∞, ξ₀'].
      by_cases hreach : ∃ x ≤ T, α_near ≤ fFam S_near x
      · set Z : Set ℝ := {x ∈ Icc 0 T | α_near ≤ fFam S_near x}
        have hZ_ne : Z.Nonempty := by
          obtain ⟨x, hxT, hxα⟩ := hreach
          have hx0 : 0 ≤ x := by by_contra hlt; push Not at hlt; linarith [hinit_lt_α x hlt.le]
          exact ⟨x, ⟨hx0, hxT⟩, hxα⟩
        have hZ_bdd : BddBelow Z := ⟨0, fun x hx => hx.1.1⟩
        have hZ_closed : IsClosed Z := isClosed_Icc.inter (isClosed_le continuous_const (hfFam_cont S_near hS_icc))
        set ξ₁ := sInf Z
        have hξ₁_mem : ξ₁ ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
        have hξ₁_pos : 0 < ξ₁ := by
          by_contra hle; push Not at hle
          have : ξ₁ = 0 := le_antisymm hle hξ₁_mem.1.1
          rw [this] at hξ₁_mem; linarith [hinit_lt_α 0 le_rfl, hξ₁_mem.2]
        have hξ₁_eq : fFam S_near ξ₁ = α_near := by
          refine le_antisymm ?_ hξ₁_mem.2
          have hseq : Tendsto (fun n : ℕ => fFam S_near (ξ₁ - ξ₁ / ((n : ℝ) + 2))) atTop (𝓝 (fFam S_near ξ₁)) :=
            (hfFam_cont S_near hS_icc).continuousAt.tendsto.comp (tendsto_sub_div_add_two ξ₁ ξ₁)
          exact le_of_tendsto' hseq fun n => by
            have hpos : 0 < ξ₁ / ((n : ℝ) + 2) := div_pos hξ₁_pos (by positivity)
            have hle1 : ξ₁ / ((n : ℝ) + 2) ≤ ξ₁ := div_le_self hξ₁_pos.le (by linarith)
            by_contra hgt; push Not at hgt
            linarith [csInf_le hZ_bdd ⟨⟨by linarith, by linarith [hξ₁_mem.1.2]⟩, hgt.le⟩]
        have hmonoT : MonotoneOn (fFam S_near) (Iic T) :=
          monotoneOn_of_deriv_nonneg (convex_Iic T)
            (hfFam_cont S_near hS_icc).continuousOn
            (fun τ _ => (hfFam_der S_near hS_icc τ).differentiableAt.differentiableWithinAt)
            (fun τ hτ => (hex.2.2 τ (interior_subset hτ)).2.le)
        by_cases hle : ξ ≤ ξ₁
        · have := hmonoT (hξ₁_mem.1.2 |> fun _ => hξT) hξ₁_mem.1.2 hle
          dsimp [L_bd]; linarith [hξ₁_eq]
        · push Not at hle
          set D := fFam S_near ξ - fFam S_near ξ₁
          set lam := 1 - 3 * (1 - S_near) / S_near
          have hlam_lt1 : lam < 1 := by
            dsimp [lam]; have : 0 < 3 * (1 - S_near) / S_near := div_pos (by linarith) hS0; linarith
          have hlam_nn : 0 ≤ lam := by
            dsimp [lam]; rw [sub_nonneg, div_le_one hS0]; dsimp [S_near] at hh_lt8 ⊢; linarith
          have hder_cont : Continuous (deriv (fFam S_near)) := by
            have hfun : deriv (fFam S_near) = fun τ =>
                clampedRHS J' k S_near (fFam S_near (τ - 1)) (fFam S_near τ) := by
              ext τ; exact (hfFam_der S_near hS_icc τ).deriv
            rw [hfun]
            have hc := hfFam_cont S_near hS_icc
            have hc1 := clamp02_lipschitz.continuous.comp hc
            have hc2 := clamp02_lipschitz.continuous.comp
              (hc.comp (continuous_id.sub (continuous_const (y := (1 : ℝ)))))
            exact ((continuous_const.sub (continuous_const.mul
              ((continuous_const.mul hc1).add (continuous_const.mul hc2)))).mul
              (hc1.sub hc2)).div_const S_near
          have hcd : Continuous (fun τ => fFam S_near τ - fFam S_near (τ - 1)) :=
            (hfFam_cont S_near hS_icc).sub ((hfFam_cont S_near hS_icc).comp (continuous_id.sub continuous_const))
          have h1 : D ≤ lam * ∫ τ in ξ₁..ξ, (fFam S_near τ - fFam S_near (τ - 1)) := by
            have hftc : D = ∫ τ in ξ₁..ξ, deriv (fFam S_near) τ :=
              (intervalIntegral.integral_eq_sub_of_hasDerivAt
                (fun τ _ => by have := hfFam_der S_near hS_icc τ; rwa [this.deriv])
                (hder_cont.intervalIntegrable _ _)).symm
            rw [hftc, ← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_mono_on hle.le (hder_cont.intervalIntegrable _ _)
              ((hcd.const_mul lam).intervalIntegrable _ _) fun τ hτ => ?_
            have hτT : τ ≤ T := hτ.2.trans hξT
            have hodeτ := hex.2.1 τ hτT
            have hbarτ := hbar τ hτT
            have hq : 1 - J' * ((1 - k) * fFam S_near τ + k * fFam S_near (τ - 1)) ≤
                1 - 4 * (1 - S_near) := by
              have hlin : (1 - k) * fFam S_near τ + k * fFam S_near (τ - 1) =
                  fFam S_near τ - k * (fFam S_near τ - fFam S_near (τ - 1)) := by ring
              rw [hlin]
              have hkd : k * (fFam S_near τ - fFam S_near (τ - 1)) ≤ (1 / 2) * fFam S_near τ := by
                have := mul_le_mul_of_nonneg_left hbarτ.le hk
                nlinarith [(hex.1 τ hτT).1]
              have hfge : α_near ≤ fFam S_near τ :=
                hξ₁_mem.2.trans (hmonoT hξ₁_mem.1.2 hτT hτ.1)
              have hJα : J' * α_near = 8 * (1 - S_near) := by
                dsimp [α_near]; field_simp [hJ'0.ne']
              nlinarith [(hex.1 τ hτT).1]
            have hqS : (1 - J' * ((1 - k) * fFam S_near τ + k * fFam S_near (τ - 1))) / S_near ≤ lam := by
              dsimp [lam]; rw [div_le_iff₀ hS0]
              have : (1 - 3 * (1 - S_near) / S_near) * S_near = S_near - 3 * (1 - S_near) := by
                field_simp [hS0.ne']
              rw [this]; linarith
            have hdτ : 0 ≤ fFam S_near τ - fFam S_near (τ - 1) := (hex.2.2 τ hτT).1.le
            have hdeq : deriv (fFam S_near) τ =
                ((1 - J' * ((1 - k) * fFam S_near τ + k * fFam S_near (τ - 1))) / S_near) *
                  (fFam S_near τ - fFam S_near (τ - 1)) := by
              rw [div_mul_eq_mul_div, eq_div_iff hS0.ne']; linarith
            rw [hdeq]; exact mul_le_mul_of_nonneg_right hqS hdτ
          have h2 : (∫ τ in ξ₁..ξ, (fFam S_near τ - fFam S_near (τ - 1))) ≤
              D + 4 * (1 - S_near) * α_near := by
            have := integral_d_le_sub (hfFam_cont S_near hS_icc)
              (hmonoT.mono fun x hx => hx.2.trans hξT) hle.le
            have hd1 := hbar ξ₁ hξ₁_mem.1.2
            rw [hξ₁_eq] at hd1
            dsimp [D]; linarith
          have hD_le := trapping_estimate hlam_lt1 (h1.trans (mul_le_mul_of_nonneg_left h2 hlam_nn))
          have hD_bd : D ≤ (4 / 3 : ℝ) * α_near := by
            have hden : 1 - lam = 3 * (1 - S_near) / S_near := by dsimp [lam]; ring
            rw [hden] at hD_le
            have hcalc : lam * (4 * (1 - S_near) * α_near) / (3 * (1 - S_near) / S_near) =
                lam * S_near * ((4 / 3 : ℝ) * α_near) := by
              field_simp [hS0.ne', hh_pos.ne']
            rw [hcalc] at hD_le
            have : lam * S_near ≤ 1 := by nlinarith
            nlinarith
          dsimp [D, L_bd] at hD_bd ⊢; linarith [hξ₁_eq]
      · push Not at hreach
        dsimp [L_bd]; linarith [hreach ξ hξT]
    -- Show fFam S_near ξ ≤ L_bd < 1 everywhere (no first crossing of (L_bd + 1)/2!)
    refine ⟨⟨hS_near_gt.le, hS_near_lt_hi⟩, L_bd, h73α_lt1, fun ξ => ?_⟩
    set L_mid := (L_bd + 1) / 2
    have hL_mid_gt : L_bd < L_mid := by dsimp [L_mid]; linarith
    have hL_mid_lt1 : L_mid < 1 := by dsimp [L_mid]; linarith
    by_contra hgt; push Not at hgt
    have hξ_pos : 0 ≤ ξ := by
      by_contra hlt; push Not at hlt; dsimp [L_bd] at hgt; linarith [hinit_lt_α ξ hlt.le]
    have hlt_mid : ∀ τ, fFam S_near τ < L_mid := by
      by_contra hbad; push Not at hbad
      obtain ⟨xb, hxb⟩ := hbad
      have hxb_pos : 0 ≤ xb := by
        by_contra hlt; push Not at hlt; dsimp [L_bd] at hL_mid_gt; linarith [hinit_lt_α xb hlt.le]
      set Z : Set ℝ := {x | 0 ≤ x ∧ L_mid ≤ fFam S_near x}
      have hZ_ne : Z.Nonempty := ⟨xb, hxb_pos, hxb⟩
      have hZ_bdd : BddBelow Z := ⟨0, fun x hx => hx.1⟩
      have hZ_closed : IsClosed Z := isClosed_Ici.inter (isClosed_le continuous_const (hfFam_cont S_near hS_icc))
      set Ξ := sInf Z
      have hΞ_mem : Ξ ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
      have hΞ_pos : 0 < Ξ := by
        by_contra hle; push Not at hle
        have : Ξ = 0 := le_antisymm hle hΞ_mem.1
        rw [this] at hΞ_mem; dsimp [L_bd] at hL_mid_gt; linarith [hinit_lt_α 0 le_rfl, hΞ_mem.2]
      have hΞ_eq : fFam S_near Ξ = L_mid := by
        refine le_antisymm ?_ hΞ_mem.2
        have hseq : Tendsto (fun n : ℕ => fFam S_near (Ξ - Ξ / ((n : ℝ) + 2))) atTop (𝓝 (fFam S_near Ξ)) :=
          (hfFam_cont S_near hS_icc).continuousAt.tendsto.comp (tendsto_sub_div_add_two Ξ Ξ)
        exact le_of_tendsto' hseq fun n => by
          have hpos : 0 < Ξ / ((n : ℝ) + 2) := div_pos hΞ_pos (by positivity)
          have hle1 : Ξ / ((n : ℝ) + 2) ≤ Ξ := div_le_self hΞ_pos.le (by linarith)
          by_contra hge; push Not at hge
          linarith [csInf_le hZ_bdd ⟨by linarith, hge.le⟩]
      have hTlt1 : ∀ τ ≤ Ξ, fFam S_near τ < 1 := fun τ hτ => by
        by_cases h0 : τ ≤ 0
        · rw [hfFam_init S_near hS_icc τ h0]; exact (hinit_mem S_near hS_icc τ h0).2.2
        · by_cases heq : τ = Ξ
          · rw [heq, hΞ_eq]; exact hL_mid_lt1
          · push Not at h0
            have hlt : τ < Ξ := lt_of_le_of_ne hτ heq
            by_contra hge; push Not at hge
            linarith [csInf_le hZ_bdd ⟨h0.le, hL_mid_lt1.le.trans hge⟩]
      linarith [hbound_on Ξ hTlt1 Ξ le_rfl]
    linarith [hbound_on ξ (fun τ _ => (hlt_mid τ).trans hL_mid_lt1) ξ le_rfl]
  -- Connectedness step gives S ∈ (1 - J', S_hi) \ (A ∪ B)
  obtain ⟨S, hS_ico, hS_notA, hS_notB, hS_ne⟩ :=
    connectedness_step hA_sub hB_sub hdisj hA_open hB_open h1J'_mem_A ⟨S_near, hS_near_in_B⟩
  have hS_icc : S ∈ Icc (1 - J') S_hi := ⟨hS_ico.1, hS_ico.2.le⟩
  have hS_gt : 1 - J' < S := lt_of_le_of_ne hS_ico.1 (Ne.symm hS_ne)
  have hS_lt1 : S < 1 := hS_ico.2.trans hS_hi_lt1
  have hS0 : 0 < S := hS₁_pos.trans hS_gt
  have hlt1 : ∀ ξ, fFam S ξ < 1 := hnotA_lt1 S hS_icc (fun h => hS_notA ⟨hS_ico, h⟩)
  have hex := fun T => clamped_exact_and_pos hJ'0 hJ'1 hk hS0 (hfFam_der S hS_icc)
    (fun τ hτ => by rw [hfFam_init S hS_icc τ hτ]; exact (hinit_mem S hS_icc τ hτ).1)
    (hfFam_hd_init S hS_icc) (fun τ _ => hlt1 τ) (T := T)
  have hf_mono : Monotone (fFam S) :=
    monotone_of_deriv_nonneg (fun ξ => (hfFam_der S hS_icc ξ).differentiableAt)
      fun ξ => ((hex ξ).2.2 ξ le_rfl).2.le
  have hf_bdd : BddAbove (range (fFam S)) := ⟨1, by rintro _ ⟨ξ, rfl⟩; exact (hlt1 ξ).le⟩
  have hsup_eq1 : sSup (range (fFam S)) = 1 := by
    refine le_antisymm (ciSup_le fun ξ => (hlt1 ξ).le) ?_
    by_contra hlt; push Not at hlt
    exact hS_notB ⟨hS_ico, sSup (range (fFam S)), hlt, fun ξ => le_ciSup hf_bdd ξ⟩
  refine ⟨S, ⟨by rwa [← h1J'], hS_lt1⟩, fFam S, ?_⟩
  exact
    { hpr_pos := hpr_pos
      hpr_lt := hpr_lt
      hk_nonneg := hk
      mono := hf_mono
      tendsto_bot := (hinit_bot S hS_icc).congr' (by
        filter_upwards [eventually_le_atBot (0 : ℝ)] with ξ hξ
        exact (hfFam_init S hS_icc ξ hξ).symm)
      tendsto_top := hsup_eq1 ▸ tendsto_atTop_ciSup hf_mono hf_bdd
      hasDeriv := fun ξ => by have := hfFam_der S hS_icc ξ; rwa [this.deriv]
      ode := fun ξ => (hex ξ).2.1 ξ le_rfl }

/-! ## 4. Remaining Lemma 4 theorems -/

/-- **Lemma 4 (upper bound for all `k ≥ 0`)**: `p_l * S < p_l` for every wave,
    including `k > 1`, by Lemma 3 existence and speed uniqueness. -/
theorem speed_lt_pl {p_l p_r k S : ℝ} {f : ℝ → ℝ}
    (hw : IsWave p_l p_r k S f) : p_l * S < p_l := by
  obtain ⟨S', hS', f', hw'⟩ := exists_wave hw.hpr_pos hw.hpr_lt hw.hk_nonneg
  rw [hw.speed_unique hw']
  exact mul_lt_of_lt_one_right hw.hpl_pos hS'.2

/-- **Lemma 4 (general monotonicity for non-overlapping ordered pairs)**:
    chaining along the segment joining `(p_l, p_r)` to `(p_l', p_r')` via `exists_wave`
    and `speed_mono_overlap`. -/
theorem speed_mono_general {p_l p_r k S p_l' p_r' k' S' : ℝ} {f f' : ℝ → ℝ}
    (hw : IsWave p_l p_r k S f) (hw' : IsWave p_l' p_r' k' S' f')
    (hpl : p_l ≤ p_l') (hpr : p_r ≤ p_r') (hk : k ≤ k') :
    p_l * S ≤ p_l' * S' := by
  set δ := min (p_l - p_r) (p_l' - p_r')
  have hδ_pos : 0 < δ := lt_min hw.hJ_pos hw'.hJ_pos
  set N : ℕ := Nat.ceil ((p_r' - p_r) / δ) + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hstep_lt : (p_r' - p_r) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_pos]
    have h1 : (p_r' - p_r) / δ ≤ Nat.ceil ((p_r' - p_r) / δ) := Nat.le_ceil _
    have h2 : (p_r' - p_r) / δ < (N : ℝ) := by push_cast [N]; linarith
    have := (div_lt_iff₀ hδ_pos).mp h2
    linarith
  let plAt : ℕ → ℝ := fun j => p_l + ((j : ℝ) / (N : ℝ)) * (p_l' - p_l)
  let prAt : ℕ → ℝ := fun j => p_r + ((j : ℝ) / (N : ℝ)) * (p_r' - p_r)
  have hgap : ∀ j ≤ N, prAt j < plAt j ∧ δ ≤ plAt j - prAt j := by
    intro j hj
    have ht0 : 0 ≤ (j : ℝ) / (N : ℝ) := by positivity
    have ht1 : (j : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hj)
    have hdiff : plAt j - prAt j =
        (1 - (j : ℝ) / (N : ℝ)) * (p_l - p_r) + ((j : ℝ) / (N : ℝ)) * (p_l' - p_r') := by
      dsimp [plAt, prAt]; ring
    have hge : δ ≤ plAt j - prAt j := by
      rw [hdiff]
      nlinarith [min_le_left (p_l - p_r) (p_l' - p_r'), min_le_right (p_l - p_r) (p_l' - p_r')]
    exact ⟨by linarith, hge⟩
  have hpr_pos_at : ∀ j ≤ N, 0 < prAt j := fun j _ => by
    dsimp [prAt]; nlinarith [hw.hpr_pos, div_nonneg (Nat.cast_nonneg (α := ℝ) j) hN_pos.le]
  have hchain : ∀ j ≤ N, ∃ Sj fj, IsWave (plAt j) (prAt j) k Sj fj ∧ p_l * S ≤ plAt j * Sj := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨S, f, ?_, by simp [plAt]⟩
      simpa [plAt, prAt] using hw
    | succ j ih =>
      obtain ⟨Sj, fj, hwj, hlej⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨Sj1, _, fj1, hwj1⟩ := exists_wave (hpr_pos_at (j + 1) hj) (hgap (j + 1) hj).1 hw.hk_nonneg
      have hover : prAt (j + 1) < plAt j := by
        have hstep : prAt (j + 1) - prAt j = (p_r' - p_r) / (N : ℝ) := by
          dsimp [prAt]; push_cast; ring
        linarith [(hgap j (Nat.le_of_succ_le hj)).2]
      have hmono_step : plAt j * Sj ≤ plAt (j + 1) * Sj1 :=
        hwj.speed_mono_overlap hwj1
          (by dsimp [plAt]; push_cast
              have hnn : 0 ≤ (p_l' - p_l) / (N : ℝ) := div_nonneg (by linarith) hN_pos.le
              have : ((j : ℝ) + 1) / (N : ℝ) * (p_l' - p_l) - (j : ℝ) / (N : ℝ) * (p_l' - p_l) =
                (p_l' - p_l) / (N : ℝ) := by ring
              linarith)
          (by dsimp [prAt]; push_cast
              have hnn : 0 ≤ (p_r' - p_r) / (N : ℝ) := div_nonneg (by linarith) hN_pos.le
              have : ((j : ℝ) + 1) / (N : ℝ) * (p_r' - p_r) - (j : ℝ) / (N : ℝ) * (p_r' - p_r) =
                (p_r' - p_r) / (N : ℝ) := by ring
              linarith)
          le_rfl hover
      exact ⟨Sj1, fj1, hwj1, hlej.trans hmono_step⟩
  obtain ⟨SN, fN, hwN, hleN⟩ := hchain N le_rfl
  have hplN : plAt N = p_l' := by dsimp [plAt]; field_simp [hN_pos.ne']; ring
  have hprN : prAt N = p_r' := by dsimp [prAt]; field_simp [hN_pos.ne']; ring
  rw [hplN, hprN] at hwN
  rw [hplN] at hleN
  exact hleN.trans (hwN.speed_mono_overlap hw' le_rfl le_rfl hk hw'.hpr_lt)

/-- **Lemma 4 (Lipschitz bound in states at equal `k`)**:
    if `p_l, p_l' ≤ v`, `0 < m ≤ p_r, p_r'`, `|p_l - p_l'| ≤ D`, `|p_r - p_r'| ≤ D`,
    then `|spd - spd'| ≤ v * D / m`. -/
theorem speed_lipschitz_states {p_l p_r p_l' p_r' k S S' v m D : ℝ} {f f' : ℝ → ℝ}
    (hw : IsWave p_l p_r k S f) (hw' : IsWave p_l' p_r' k S' f')
    (hpl_v : p_l ≤ v) (hpl'_v : p_l' ≤ v)
    (hm_pos : 0 < m) (hpr_m : m ≤ p_r) (hpr'_m : m ≤ p_r')
    (hD_l : |p_l - p_l'| ≤ D) (hD_r : |p_r - p_r'| ≤ D) :
    |p_l * S - p_l' * S'| ≤ v * D / m := by
  have hD_nn : 0 ≤ D := (abs_nonneg _).trans hD_l
  set c := 1 + D / m
  have hc_pos : 0 < c := by positivity
  have hone_side : ∀ {a b a' b' Sa Sa' : ℝ} {fa fa' : ℝ → ℝ},
      IsWave a b k Sa fa → IsWave a' b' k Sa' fa' →
      a ≤ v → m ≤ b → |a - a'| ≤ D → |b - b'| ≤ D →
      a' * Sa' - a * Sa ≤ v * D / m := by
    intro a b a' b' Sa Sa' fa fa' hwa hwa' hav hbm hDa hDb
    have hwa_c : IsWave (c * a) (c * b) k Sa fa := hwa.homog hc_pos
    have ha' : a' ≤ c * a := by
      have : a' - a ≤ D := by linarith [(abs_le.mp hDa).1]
      dsimp [c]; nlinarith [div_mul_cancel₀ D hm_pos.ne', hwa.hpr_lt]
    have hb' : b' ≤ c * b := by
      have : b' - b ≤ D := by linarith [(abs_le.mp hDb).1]
      dsimp [c]; nlinarith [div_mul_cancel₀ D hm_pos.ne']
    have hmono := speed_mono_general hwa' hwa_c ha' hb' le_rfl
    have hspd_lt : a * Sa ≤ v := (speed_lt_pl hwa).le.trans hav
    dsimp [c] at hmono
    have : D / m * (a * Sa) ≤ v * D / m := by
      rw [show v * D / m = (D / m) * v by ring]
      exact mul_le_mul_of_nonneg_left hspd_lt (by positivity)
    linarith
  rw [abs_le]
  constructor
  · have h := hone_side hw hw' hpl_v hpr_m hD_l hD_r
    linarith
  · exact hone_side hw' hw hpl'_v hpr'_m (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])

end FamaWavesComplete

-- Axiom checks for the new theorems
#print axioms FamaWavesComplete.muOfS_continuousOn
#print axioms FamaWavesComplete.wave_at_neg_infty_uniform
#print axioms FamaWavesComplete.step_exists
#print axioms FamaWavesComplete.global_continuation
#print axioms FamaWavesComplete.continuous_dep_compact
#print axioms FamaWavesComplete.exists_wave
#print axioms FamaWavesComplete.speed_lt_pl
#print axioms FamaWavesComplete.speed_mono_general
#print axioms FamaWavesComplete.speed_lipschitz_states
