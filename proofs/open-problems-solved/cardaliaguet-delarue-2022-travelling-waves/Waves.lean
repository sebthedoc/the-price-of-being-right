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
#print axioms FamaWaves.psi_monotone_left
#print axioms FamaWaves.psi_eq_lattice
#print axioms FamaWaves.psi_not_monotone_without_floor
#print axioms FamaWaves.comparison_int
#print axioms FamaWaves.comparison_psi
#print axioms FamaWaves.IsWave.q_ge_ratio
#print axioms FamaWaves.IsWave.S_pos
#print axioms FamaWaves.IsWave.profile_hasDerivAt
#print axioms FamaWaves.IsWave.homog
#print axioms FamaWaves.IsWave.sliding
#print axioms FamaWaves.IsWave.speed_mono_overlap
#print axioms FamaWaves.IsWave.speed_unique
#print axioms FamaWaves.IsWave.speed_bound_k
#print axioms FamaWaves.IsWave.speed_identity
#print axioms FamaWaves.IsWave.speed_sub_mean_sign
#print axioms FamaWaves.IsWave.speed_gt_pr
#print axioms FamaWaves.IsWave.speed_lt_pl_of_k_le_one
#print axioms FamaWaves.exists_unique_mu
#print axioms FamaWaves.nh1_sub_hn_facts
