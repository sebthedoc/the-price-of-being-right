/-
One law with a strictly decreasing density on `[0, 1]` that defeats every `n ≥ 2`, every
non-uniform `λ` and every non-permutation `Λ` at once; and the total variation bound.
-/
import Classification

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology

namespace QuantileClassification

variable {n : ℕ}

/-! ### Separation for general scale vectors -/

/-- `a` has a strictly larger maximum than `b`: the marginals `G n ε ε` separate the two
aggregation sets for all small `ε > 0`. -/
theorem separation_general (hn : 2 ≤ n) (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (j : Fin n) (hmax : ∀ i, b i < a j) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ¬ D (fun i => (G n ε ε).map (fun u => a i * u))
      ⊆ D (fun i => (G n ε ε).map (fun u => b i * u)) := by
  have hn1 : 1 ≤ n := by omega
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  obtain ⟨i0, _, hi0⟩ := Finset.exists_max_image Finset.univ b ⟨j, Finset.mem_univ j⟩
  set B := b i0 with hB
  have hbB : ∀ i, b i ≤ B := fun i => hi0 i (Finset.mem_univ i)
  have hB0 : 0 < B := hb i0
  set A := ∑ i, b i with hA
  have hA0 : 0 < A := lt_of_lt_of_le hB0 (Finset.single_le_sum (fun k _ => (hb k).le)
    (Finset.mem_univ i0))
  have hbA : ∀ i, b i ≤ A := fun i =>
    Finset.single_le_sum (fun k _ => (hb k).le) (Finset.mem_univ i)
  set g : ℝ := (1 / n) * (1 - B / a j) with hg
  have hg0 : 0 < g := by
    have : B / a j < 1 := (div_lt_one (ha j)).2 (hmax i0)
    exact mul_pos (by positivity) (by linarith)
  set K : ℝ := ∑ i, 1 / a i with hK
  set L : ℝ := ∑ i, (A - b i) / b i with hL
  -- eventual side conditions
  have small : ∀ c : ℝ, ∀ t : ℝ, 0 < t → ∀ᶠ ε in 𝓝[>] (0:ℝ), c * ε < t := by
    intro c t ht
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    have : Tendsto (fun ε : ℝ => c * ε) (𝓝 0) (𝓝 (c * 0)) := tendsto_id.const_mul c
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds ht)
  have hgap : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      1 - ε + ε / n * L + 2 * n * ε < (1 - ε) * (1 - A * ε / n * K + g) := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    have h1 : Tendsto (fun ε : ℝ => 1 - ε + ε / n * L + 2 * n * ε) (𝓝 0) (𝓝 1) := by
      have : Continuous (fun ε : ℝ => 1 - ε + ε / n * L + 2 * n * ε) := by fun_prop
      simpa using this.tendsto 0
    have h2 : Tendsto (fun ε : ℝ => (1 - ε) * (1 - A * ε / n * K + g)) (𝓝 0) (𝓝 (1 + g)) := by
      have : Continuous (fun ε : ℝ => (1 - ε) * (1 - A * ε / n * K + g)) := by fun_prop
      simpa using this.tendsto 0
    have h3 := h2.sub h1
    have h4 : (0:ℝ) < 1 + g - 1 := by linarith
    filter_upwards [h3.eventually (lt_mem_nhds h4)] with ε h
    linarith
  have hsmall_i : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, (A / b i) * ε < 1 :=
    eventually_all.2 fun i => small (A / b i) 1 one_pos
  filter_upwards [self_mem_nhdsWithin, small A B hB0, small 1 1 one_pos, hgap, hsmall_i]
    with ε hε0 hAB hε1 hgap hsm
  replace hε0 : 0 < ε := hε0
  rw [one_mul] at hε1
  intro hsub
  have := G_prob hn1 hε0 hε0.le hε1.le
  have := gcoupling_prob hn1 a hε0 hε0.le hε1.le
  have hS : Measurable fun x : Fin n → ℝ => ∑ i, x i := by fun_prop
  obtain ⟨π, hπ, hmarg, hlaw⟩ := hsub ⟨gcoupling a ε ε, this,
    gcoupling_marginal hn1 a hε0, rfl⟩
  have law : ∀ t : ℝ, π.real {x | t < ∑ i, x i} = (gcoupling a ε ε).real {x | t < ∑ i, x i} := by
    intro t
    have := congrArg (fun μ : Measure ℝ => μ.real (Ioi t)) hlaw
    rw [map_measureReal_apply hS measurableSet_Ioi,
      map_measureReal_apply hS measurableSet_Ioi] at this
    exact this
  have up := upper (G n ε ε) hb hA.symm hAB π hmarg
  have := F_prob hn1 hε0
  have := H_prob
  have hG : ∀ s : Set ℝ, (G n ε ε).real s = (1 - ε) * (F n ε).real s + ε * H.real s :=
    fun s => mix_real _ _ (by linarith) hε0.le s
  have hGle : ∀ (s : Set ℝ) (c : ℝ), (F n ε).real s ≤ c → (G n ε ε).real s ≤ c + ε := by
    intro s c h
    rw [hG]
    have h1 : (1 - ε) * (F n ε).real s ≤ (F n ε).real s :=
      mul_le_of_le_one_left measureReal_nonneg (by linarith)
    have h2 : ε * H.real s ≤ ε := mul_le_of_le_one_right hε0.le measureReal_le_one
    linarith
  have hF : ∀ u : ℝ, ε ≤ u → u ≤ 1 → (F n ε).real (Ioi u) = (1 / n) * (1 - u) := by
    intro u h1 h2
    have hU : (U ε).real (Ioi u) = 0 := by
      have : Ioi u ∩ Icc 0 ε = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_empty_iff_false, iff_false]
        rintro ⟨c, _, e⟩; linarith
      rw [Measure.real, U, smul_apply, Measure.restrict_apply measurableSet_Ioi, this]
      simp
    rw [F_real hn1 hε0, hU, U_real_Ioi one_pos (by linarith) h2]
    ring
  have t1 : (G n ε ε).real (Ioi ε) ≤ 1 / n * (1 - ε) + ε := hGle _ _ (hF ε le_rfl hε1.le).le
  have t2 : ∀ i, (G n ε ε).real (Ioi ((B - ε * (A - b i)) / b i))
      ≤ ε / n * ((A - b i) / b i) + ε := by
    intro i
    set u : ℝ := 1 - ε * ((A - b i) / b i) with hu
    have hr0 : 0 ≤ (A - b i) / b i := div_nonneg (by linarith [hbA i]) (hb i).le
    have hu1 : u ≤ 1 := by rw [hu]; nlinarith
    have huε : ε ≤ u := by
      have e : ε * ((A - b i) / b i) = A / b i * ε - ε := by
        have := (hb i).ne'; field_simp
      rw [hu, e]; linarith [hsm i]
    have hle : u ≤ (B - ε * (A - b i)) / b i := by
      have e : u * b i = b i - ε * (A - b i) := by
        have := (hb i).ne'; rw [hu]; field_simp
      rw [le_div_iff₀ (hb i), e]; linarith [hbB i]
    have hFu : (F n ε).real (Ioi u) ≤ ε / n * ((A - b i) / b i) := by
      rw [hF u huε hu1, hu]; exact le_of_eq (by ring)
    exact le_trans (measureReal_mono (Ioi_subset_Ioi hle)) (hGle _ _ hFu)
  have up' : π.real {x | A * ε < ∑ i, x i} + π.real {x | B < ∑ i, x i}
      ≤ 1 - ε + ε / n * L + 2 * n * ε := by
    refine le_trans up ?_
    have s1 := Finset.sum_le_sum (s := Finset.univ) fun (_ : Fin n) _ => t1
    have s2 := Finset.sum_le_sum (s := Finset.univ) fun i _ => t2 i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hL] at s2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s1 s2 ⊢
    have : (n:ℝ) * (1 / n * (1 - ε) + ε) = 1 - ε + n * ε := by field_simp
    linarith
  rw [law, law] at up'
  have low1 : 1 - A * ε / n * K ≤ (coupling a ε).real {x | A * ε < ∑ i, x i} := by
    rw [coupling_real a hε0]
    have e : 1 - A * ε / n * K = ∑ k, (1 / (n:ℝ)) * (1 - A * ε / a k) := by
      have : ∀ k, (1 / (n:ℝ)) * (1 - A * ε / a k) = 1 / n - A * ε / n * (1 / a k) := by
        intro k; have := (ha k).ne'; field_simp
      simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hK]
      field_simp
    rw [e]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (comp_lower a ha hε0 k (by positivity)) (by positivity)
  have low2 : g ≤ (coupling a ε).real {x | B < ∑ i, x i} := by
    rw [coupling_real a hε0]
    refine le_trans ?_ (Finset.single_le_sum
      (fun k _ => mul_nonneg (by positivity) measureReal_nonneg) (Finset.mem_univ j))
    exact mul_le_mul_of_nonneg_left (comp_lower a ha hε0 j hB0.le) (by positivity)
  have l1 := gcoupling_lower hn1 a hε0 hε1.le {x | A * ε < ∑ i, x i}
  have l2 := gcoupling_lower hn1 a hε0 hε1.le {x | B < ∑ i, x i}
  have m1 := mul_le_mul_of_nonneg_left (add_le_add low1 low2) (show 0 ≤ 1 - ε by linarith)
  linarith

/-! ### Localisation -/

lemma ofReal_sum_le (f : Fin n → ℝ) : ENNReal.ofReal (∑ i, f i) ≤ ∑ i, ENNReal.ofReal (f i) := by
  classical
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact le_trans ENNReal.ofReal_add_le (add_le_add le_rfl ih)

/-- If `ζ`, moved to `[c, c + h]`, is the part of `μ` on that interval, then the inclusion for `μ`
with scales `a`, `b` of equal sum implies the inclusion for `ζ`. -/
theorem localisation (hn : 1 ≤ n) (μ ζ μ1 μ3 : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ζ] [NullSingletonClass μ] (c h : ℝ) (hh : 0 < h) (κ : ℝ≥0∞) (hκ0 : κ ≠ 0)
    (hdec : μ = μ1 + κ • ζ.map (fun u => c + h * u) + μ3)
    (h1 : ∀ᵐ t ∂μ1, t < c) (h3 : ∀ᵐ t ∂μ3, c + h < t) (hz : ∀ᵐ u ∂ζ, u ∈ Icc (0:ℝ) 1)
    (hfr : ∫⁻ t, ENNReal.ofReal (t - (c + h)) ∂μ ≠ ∞)
    (hfl : ∫⁻ t, ENNReal.ofReal (c - t) ∂μ ≠ ∞)
    (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hsum : ∑ i, a i = ∑ i, b i)
    (hinc : D (fun i => μ.map (fun u => a i * u)) ⊆ D (fun i => μ.map (fun u => b i * u))) :
    D (fun i => ζ.map (fun u => a i * u)) ⊆ D (fun i => ζ.map (fun u => b i * u)) := by
  rintro ν ⟨πz, hπz, hmz, rfl⟩
  set A := ∑ i, b i with hA
  set r := c + h with hr
  have hA0 : 0 < A := Finset.sum_pos (fun i _ => hb i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have haff : Measurable fun u : ℝ => c + h * u := by fun_prop
  have hS : Measurable fun x : Fin n → ℝ => ∑ i, x i := by fun_prop
  -- the atoms
  have hκtop : κ ≠ ∞ := by
    intro htop
    have h' : (κ • ζ.map (fun u => c + h * u)) univ ≤ μ univ := by
      rw [hdec, add_apply, add_apply]
      exact le_trans le_add_self le_self_add
    rw [smul_apply, Measure.map_apply haff MeasurableSet.univ, preimage_univ, measure_univ,
      smul_eq_mul, mul_one, measure_univ, htop] at h'
    exact ENNReal.one_ne_top (top_le_iff.1 h')
  have hzatom : ∀ v : ℝ, ζ {u | c + h * u = v} = 0 := by
    intro v
    have h' : (κ • ζ.map (fun u => c + h * u)) {v} ≤ μ {v} := by
      rw [hdec, add_apply, add_apply]
      exact le_trans le_add_self le_self_add
    have e := measure_singleton (μ := μ) v
    rw [e, nonpos_iff_eq_zero, smul_apply, Measure.map_apply haff
      (measurableSet_singleton v), smul_eq_mul, mul_eq_zero] at h'
    exact h'.resolve_left hκ0
  have hzo : ∀ᵐ u ∂ζ, u ∈ Ioo (0:ℝ) 1 := by
    have e0 : ∀ᵐ u ∂ζ, ¬ (c + h * u = c) := measure_eq_zero_iff_ae_notMem.1 (hzatom c)
    have e1 : ∀ᵐ u ∂ζ, ¬ (c + h * u = r) := measure_eq_zero_iff_ae_notMem.1 (hzatom r)
    filter_upwards [hz, e0, e1] with u hu h0 h1'
    refine ⟨lt_of_le_of_ne hu.1 fun e => h0 (by rw [← e]; ring),
      lt_of_le_of_ne hu.2 fun e => h1' (by rw [e, mul_one])⟩
  -- integrals against `μ`
  have split : ∀ f : ℝ → ℝ≥0∞, Measurable f → ∫⁻ t, f t ∂μ
      = ∫⁻ t, f t ∂μ1 + κ * ∫⁻ u, f (c + h * u) ∂ζ + ∫⁻ t, f t ∂μ3 := by
    intro f hf
    conv_lhs => rw [hdec]
    rw [lintegral_add_measure, lintegral_add_measure, lintegral_smul_measure, lintegral_map hf haff,
      smul_eq_mul]
  -- the glued coupling
  have hdiag : ∀ s : Fin n → ℝ, Measurable fun (t : ℝ) i => s i * t := fun s => by fun_prop
  have hmid : ∀ s : Fin n → ℝ, Measurable fun (y : Fin n → ℝ) i => s i * c + h * y i :=
    fun s => by fun_prop
  set π : Measure (Fin n → ℝ) := μ1.map (fun t i => a i * t)
    + κ • πz.map (fun y i => a i * c + h * y i) + μ3.map (fun t i => a i * t) with hπdef
  have hπm : ∀ i, π.map (fun x => x i) = μ.map (fun u => a i * u) := by
    intro i
    have hx : Measurable fun x : Fin n → ℝ => x i := measurable_pi_apply i
    have hai : Measurable fun u : ℝ => a i * u := by fun_prop
    have hai' : Measurable fun u : ℝ => a i * c + h * u := by fun_prop
    have d1 : ∀ ρ : Measure ℝ, (ρ.map (fun t i => a i * t)).map (fun x => x i)
        = ρ.map (fun u => a i * u) := fun ρ => by rw [Measure.map_map hx (hdiag a)]; rfl
    have d2 : (πz.map (fun y i => a i * c + h * y i)).map (fun x => x i)
        = (ζ.map (fun u => c + h * u)).map (fun u => a i * u) := by
      have e : (fun x : Fin n → ℝ => x i) ∘ (fun y i => a i * c + h * y i)
          = (fun u => a i * c + h * u) ∘ (fun x : Fin n → ℝ => x i) := rfl
      rw [Measure.map_map hx (hmid a), e, ← Measure.map_map hai' hx, hmz i,
        Measure.map_map hai' hai, Measure.map_map hai haff]
      congr 1
      funext u
      simp only [Function.comp]
      ring
    conv_rhs => rw [hdec]
    rw [hπdef, Measure.map_add _ _ hx, Measure.map_add _ _ hx, Measure.map_smul, d1, d1, d2,
      Measure.map_add _ _ hai, Measure.map_add _ _ hai, Measure.map_smul]
    all_goals first | exact hai.aemeasurable | exact hx.aemeasurable
  have hπp : IsProbabilityMeasure π := by
    have i0 : Fin n := ⟨0, hn⟩
    have hai : Measurable fun u : ℝ => a i0 * u := by fun_prop
    constructor
    have := congrArg (fun m : Measure ℝ => m univ) (hπm i0)
    simpa only [Measure.map_apply (measurable_pi_apply i0) MeasurableSet.univ,
      Measure.map_apply hai MeasurableSet.univ, preimage_univ, measure_univ] using this
  obtain ⟨σ, hσ, hmσ, hlaw⟩ := hinc ⟨π, hπp, hπm, rfl⟩
  -- coordinates of the glued coupling
  have hyb : ∀ᵐ y ∂πz, ∀ i, 0 < y i ∧ y i < a i := by
    rw [ae_all_iff]
    intro i
    have hai : Measurable fun u : ℝ => a i * u := by fun_prop
    have : ∀ᵐ v ∂(πz.map (fun x => x i)), 0 < v ∧ v < a i := by
      rw [hmz i, ae_map_iff hai.aemeasurable
        (p := fun v => 0 < v ∧ v < a i) (measurableSet_Ioo (a := (0:ℝ)) (b := a i))]
      filter_upwards [hzo] with u hu
      exact ⟨mul_pos (ha i) hu.1, mul_lt_of_lt_one_right (ha i) hu.2⟩
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable this
  have hsa : ∑ i, a i = A := hsum
  have sum_diag : ∀ t : ℝ, ∑ i, a i * t = A * t := fun t => by rw [← Finset.sum_mul, hsa]
  have sum_mid : ∀ y : Fin n → ℝ, ∑ i, (a i * c + h * y i) = A * c + h * ∑ i, y i := by
    intro y
    rw [Finset.sum_add_distrib, sum_diag, ← Finset.mul_sum]
  have hysum : ∀ᵐ y ∂πz, A * c ≤ A * c + h * ∑ i, y i ∧ A * c + h * ∑ i, y i ≤ A * r := by
    filter_upwards [hyb] with y hy
    have s0 : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ => (hy i).1.le
    have s1 : ∑ i, y i ≤ A := hsa ▸ Finset.sum_le_sum fun i _ => (hy i).2.le
    constructor
    · nlinarith
    · rw [hr]; nlinarith
  have splitπ : ∀ f : (Fin n → ℝ) → ℝ≥0∞, Measurable f → ∫⁻ x, f x ∂π
      = ∫⁻ t, f (fun i => a i * t) ∂μ1 + κ * ∫⁻ y, f (fun i => a i * c + h * y i) ∂πz
        + ∫⁻ t, f (fun i => a i * t) ∂μ3 := by
    intro f hf
    rw [hπdef, lintegral_add_measure, lintegral_add_measure, lintegral_smul_measure,
      lintegral_map hf (hdiag a), lintegral_map hf (hdiag a), lintegral_map hf (hmid a),
      smul_eq_mul]
  have transfer : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ x, f (∑ i, x i) ∂σ = ∫⁻ x, f (∑ i, x i) ∂π := by
    intro f hf
    rw [← lintegral_map hf hS, ← lintegral_map hf hS, hlaw]
  -- the two stop-loss identities force the competing coupling to respect the intervals
  have stop : ∀ (p q : ℝ → ℝ≥0∞), Measurable p → Measurable q →
      (∫⁻ x, p (∑ i, x i) ∂σ = ENNReal.ofReal A * ∫⁻ t, q t ∂μ) →
      (∫⁻ t, q t ∂μ ≠ ∞) →
      (∀ (i : Fin n) (v : ℝ), Measurable fun x : Fin n → ℝ => q (x i / b i)) →
      (∀ x : Fin n → ℝ, p (∑ i, x i) ≤ ∑ i, ENNReal.ofReal (b i) * q (x i / b i)) →
      ∀ᵐ x ∂σ, p (∑ i, x i) = ∑ i, ENNReal.ofReal (b i) * q (x i / b i) := by
    intro p q hp hq hI hfin hqm hle
    have hR : ∫⁻ x, ∑ i, ENNReal.ofReal (b i) * q (x i / b i) ∂σ
        = ENNReal.ofReal A * ∫⁻ t, q t ∂μ := by
      rw [lintegral_finsetSum _ (fun i _ => (hqm i 0).const_mul _)]
      have : ∀ i, ∫⁻ x, ENNReal.ofReal (b i) * q (x i / b i) ∂σ
          = ENNReal.ofReal (b i) * ∫⁻ t, q t ∂μ := by
        intro i
        have hbi : Measurable fun u : ℝ => b i * u := by fun_prop
        have hq' : Measurable fun v : ℝ => q (v / b i) := hq.comp (by fun_prop)
        rw [lintegral_const_mul _ (hqm i 0),
          ← lintegral_map (μ := σ) hq' (measurable_pi_apply i), hmσ i, lintegral_map hq' hbi]
        simp only [mul_div_cancel_left₀ _ (hb i).ne']
      simp only [this]
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => (hb i).le)]
    refine ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ hle) ?_
      (Finset.measurable_sum _ fun i _ => (hqm i 0).const_mul _).aemeasurable ?_
    · rw [hI]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
    · rw [hR, hI]
  have pos_part : ∀ (w : Fin n → ℝ),
      ENNReal.ofReal (∑ i, w i) = ∑ i, ENNReal.ofReal (w i) → (∃ i, 0 < w i) → ∀ i, 0 ≤ w i := by
    intro w he ⟨i, hi⟩ k
    by_contra hk
    push Not at hk
    have hp : ∑ i, ENNReal.ofReal (w i) = ENNReal.ofReal (∑ i, max (w i) 0) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_right _ _)]
      exact Finset.sum_congr rfl fun i _ => by simp
    have hlt : ∑ i, w i < ∑ i, max (w i) 0 :=
      Finset.sum_lt_sum (fun _ _ => le_max_left _ _)
        ⟨k, Finset.mem_univ k, lt_max_of_lt_right hk⟩
    have h0 : 0 < ∑ i, max (w i) 0 :=
      Finset.sum_pos' (fun _ _ => le_max_right _ _) ⟨i, Finset.mem_univ i, lt_max_of_lt_left hi⟩
    rw [hp] at he
    exact absurd he (ne_of_lt ((ENNReal.ofReal_lt_ofReal_iff h0).2 hlt))
  have ofReal_scale : ∀ s v : ℝ, 0 ≤ s → ENNReal.ofReal (s * v)
      = ENNReal.ofReal s * ENNReal.ofReal v := fun s v hs => ENNReal.ofReal_mul hs
  -- right tail
  have hR1 : ∫⁻ x, ENNReal.ofReal (∑ i, x i - A * r) ∂σ
      = ENNReal.ofReal A * ∫⁻ t, ENNReal.ofReal (t - r) ∂μ := by
    have m : Measurable fun s : ℝ => ENNReal.ofReal (s - A * r) := by fun_prop
    have mr : Measurable fun t : ℝ => ENNReal.ofReal (t - r) := by fun_prop
    rw [transfer _ m, splitπ (fun x => ENNReal.ofReal (∑ i, x i - A * r)) (m.comp hS), split _ mr]
    have z1 : ∫⁻ t, ENNReal.ofReal (∑ i, a i * t - A * r) ∂μ1 = 0 := by
      rw [lintegral_eq_zero_iff (by fun_prop)]
      filter_upwards [h1] with t ht
      rw [sum_diag]
      exact ENNReal.ofReal_of_nonpos (by rw [hr]; nlinarith)
    have z2 : ∫⁻ y, ENNReal.ofReal (∑ i, (a i * c + h * y i) - A * r) ∂πz = 0 := by
      rw [lintegral_eq_zero_iff (by fun_prop)]
      filter_upwards [hysum] with y hy
      rw [sum_mid]
      exact ENNReal.ofReal_of_nonpos (by linarith [hy.2])
    have z3 : ∫⁻ t, ENNReal.ofReal (t - r) ∂μ1 = 0 := by
      rw [lintegral_eq_zero_iff mr]
      filter_upwards [h1] with t ht
      exact ENNReal.ofReal_of_nonpos (by rw [hr]; linarith)
    have z4 : ∫⁻ u, ENNReal.ofReal (c + h * u - r) ∂ζ = 0 := by
      rw [lintegral_eq_zero_iff (by fun_prop)]
      filter_upwards [hz] with u hu
      exact ENNReal.ofReal_of_nonpos (by rw [hr]; nlinarith [hu.2])
    rw [z1, z2, z3, z4, mul_zero, zero_add, zero_add, zero_add,
      ← lintegral_const_mul _ mr]
    refine lintegral_congr fun t => ?_
    rw [sum_diag, ← mul_sub, ofReal_scale _ _ hA0.le]
  -- left tail
  have hL1 : ∫⁻ x, ENNReal.ofReal (A * c - ∑ i, x i) ∂σ
      = ENNReal.ofReal A * ∫⁻ t, ENNReal.ofReal (c - t) ∂μ := by
    have m : Measurable fun s : ℝ => ENNReal.ofReal (A * c - s) := by fun_prop
    have mr : Measurable fun t : ℝ => ENNReal.ofReal (c - t) := by fun_prop
    rw [transfer _ m, splitπ (fun x => ENNReal.ofReal (A * c - ∑ i, x i)) (m.comp hS), split _ mr]
    have z1 : ∫⁻ t, ENNReal.ofReal (A * c - ∑ i, a i * t) ∂μ3 = 0 := by
      rw [lintegral_eq_zero_iff (by fun_prop)]
      filter_upwards [h3] with t ht
      rw [sum_diag]
      exact ENNReal.ofReal_of_nonpos (by rw [hr] at ht; nlinarith)
    have z2 : ∫⁻ y, ENNReal.ofReal (A * c - ∑ i, (a i * c + h * y i)) ∂πz = 0 := by
      rw [lintegral_eq_zero_iff (by fun_prop)]
      filter_upwards [hysum] with y hy
      rw [sum_mid]
      exact ENNReal.ofReal_of_nonpos (by linarith [hy.1])
    have z3 : ∫⁻ t, ENNReal.ofReal (c - t) ∂μ3 = 0 := by
      rw [lintegral_eq_zero_iff mr]
      filter_upwards [h3] with t ht
      exact ENNReal.ofReal_of_nonpos (by rw [hr] at ht; linarith)
    have z4 : ∫⁻ u, ENNReal.ofReal (c - (c + h * u)) ∂ζ = 0 := by
      rw [lintegral_eq_zero_iff (by fun_prop)]
      filter_upwards [hz] with u hu
      exact ENNReal.ofReal_of_nonpos (by nlinarith [hu.1])
    rw [z1, z2, z3, z4, mul_zero, add_zero, add_zero, add_zero, add_zero,
      ← lintegral_const_mul _ mr]
    refine lintegral_congr fun t => ?_
    rw [sum_diag, ← mul_sub, ofReal_scale _ _ hA0.le]
  have eR : ∀ (x : Fin n → ℝ) i, b i * (x i / b i - r) = x i - b i * r := fun x i => by
    have := (hb i).ne'; field_simp
  have eL : ∀ (x : Fin n → ℝ) i, b i * (c - x i / b i) = b i * c - x i := fun x i => by
    have := (hb i).ne'; field_simp
  have sR : ∀ x : Fin n → ℝ, ∑ i, x i - A * r = ∑ i, (x i - b i * r) := fun x => by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  have sL : ∀ x : Fin n → ℝ, A * c - ∑ i, x i = ∑ i, (b i * c - x i) := fun x => by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  have aeR : ∀ᵐ x ∂σ, ENNReal.ofReal (∑ i, (x i - b i * r))
      = ∑ i, ENNReal.ofReal (x i - b i * r) := by
    have e : ∀ x : Fin n → ℝ, ∑ i, ENNReal.ofReal (b i) * ENNReal.ofReal (x i / b i - r)
        = ∑ i, ENNReal.ofReal (x i - b i * r) := fun x =>
      Finset.sum_congr rfl fun i _ => by rw [← ofReal_scale _ _ (hb i).le, eR]
    have := stop (fun s => ENNReal.ofReal (s - A * r)) (fun t => ENNReal.ofReal (t - r))
      (by fun_prop) (by fun_prop) hR1 hfr (fun i _ => by fun_prop)
      (fun x => by rw [e, sR]; exact ofReal_sum_le _)
    filter_upwards [this] with x hx
    rwa [e, sR] at hx
  have aeL : ∀ᵐ x ∂σ, ENNReal.ofReal (∑ i, (b i * c - x i))
      = ∑ i, ENNReal.ofReal (b i * c - x i) := by
    have e : ∀ x : Fin n → ℝ, ∑ i, ENNReal.ofReal (b i) * ENNReal.ofReal (c - x i / b i)
        = ∑ i, ENNReal.ofReal (b i * c - x i) := fun x =>
      Finset.sum_congr rfl fun i _ => by rw [← ofReal_scale _ _ (hb i).le, eL]
    have := stop (fun s => ENNReal.ofReal (A * c - s)) (fun t => ENNReal.ofReal (c - t))
      (by fun_prop) (by fun_prop) hL1 hfl (fun i _ => by fun_prop)
      (fun x => by rw [e, sL]; exact ofReal_sum_le _)
    filter_upwards [this] with x hx
    rwa [e, sL] at hx
  have aeatom : ∀ᵐ x ∂σ, ∀ i, x i ≠ b i * c ∧ x i ≠ b i * r := by
    rw [ae_all_iff]
    intro i
    have hbi : Measurable fun u : ℝ => b i * u := by fun_prop
    have : ∀ v : ℝ, ∀ᵐ x ∂σ, x i ≠ b i * v := by
      intro v
      have h0 : σ ((fun x => x i) ⁻¹' {b i * v}) = 0 := by
        rw [← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton _), hmσ i,
          Measure.map_apply hbi (measurableSet_singleton _)]
        have : (fun u => b i * u) ⁻¹' {b i * v} = {v} := by
          ext u; simp [mul_right_inj' (hb i).ne']
        rw [this, measure_singleton]
      exact measure_eq_zero_iff_ae_notMem.1 h0
    exact (this c).and (this r)
  -- the middle event
  set M : Set (Fin n → ℝ) := {x | A * c ≤ ∑ i, x i ∧ ∑ i, x i ≤ A * r} with hM
  have hMeq : ∀ᵐ x ∂σ, x ∈ M ↔ ∀ i, x i ∈ Ioo (b i * c) (b i * r) := by
    filter_upwards [aeR, aeL, aeatom] with x hR hL hat
    have sumc : ∑ i, b i * c = A * c := by rw [← Finset.sum_mul]
    have sumr : ∑ i, b i * r = A * r := by rw [← Finset.sum_mul]
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    constructor
    · rintro ⟨m1, m2⟩ i
      constructor
      · refine lt_of_le_of_ne ?_ (hat i).1.symm
        by_contra hlt
        push Not at hlt
        have := pos_part _ hL ⟨i, by linarith⟩
        have : ∑ k, x k < ∑ k, b k * c := Finset.sum_lt_sum
          (fun k _ => by linarith [this k]) ⟨i, Finset.mem_univ i, hlt⟩
        linarith
      · refine lt_of_le_of_ne ?_ (hat i).2
        by_contra hlt
        push Not at hlt
        have := pos_part _ hR ⟨i, by linarith⟩
        have : ∑ k, b k * r < ∑ k, x k := Finset.sum_lt_sum
          (fun k _ => by linarith [this k]) ⟨i, Finset.mem_univ i, hlt⟩
        linarith
    · intro hx
      constructor
      · rw [← sumc]; exact Finset.sum_le_sum fun i _ => (hx i).1.le
      · rw [← sumr]; exact Finset.sum_le_sum fun i _ => (hx i).2.le
  have hMm : MeasurableSet M :=
    (measurableSet_le measurable_const hS).inter (measurableSet_le hS measurable_const)
  set back : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => (x i - b i * c) / h with hback
  have hbm : Measurable back := by
    refine measurable_pi_iff.2 fun i => ?_
    exact ((measurable_pi_apply i).sub_const _).div_const _
  set τ : Measure (Fin n → ℝ) := κ⁻¹ • (σ.restrict M).map back with hτ
  have hτm : ∀ i, τ.map (fun x => x i) = ζ.map (fun u => b i * u) := by
    intro i
    have hbi : Measurable fun u : ℝ => b i * u := by fun_prop
    have hb' : Measurable fun v : ℝ => (v - b i * c) / h := by fun_prop
    have e : (fun x : Fin n → ℝ => x i) ∘ back = (fun v => (v - b i * c) / h) ∘ (fun x => x i) :=
      rfl
    have mid : (σ.restrict M).map (fun x => x i)
        = κ • ζ.map (fun u => b i * (c + h * u)) := by
      have hbc : Measurable fun u : ℝ => b i * (c + h * u) := by fun_prop
      refine Measure.ext fun s hs => ?_
      set T : Set ℝ := s ∩ Ioo (b i * c) (b i * r) with hT
      have hTm : MeasurableSet T := hs.inter measurableSet_Ioo
      have e1 : σ ((fun x => x i) ⁻¹' s ∩ M) = σ ((fun x => x i) ⁻¹' T) := by
        refine measure_congr ?_
        refine Filter.eventuallyEqSet_iff.2 ?_
        filter_upwards [hMeq, aeR, aeL, aeatom] with x hx hR hL hat
        constructor
        · rintro ⟨h1', h2'⟩
          exact ⟨h1', (hx.1 h2') i⟩
        · rintro ⟨h1', h2'⟩
          refine ⟨h1', hx.2 fun k => ?_⟩
          constructor
          · refine lt_of_le_of_ne ?_ (hat k).1.symm
            by_contra hlt
            push Not at hlt
            have := pos_part _ hL ⟨k, by linarith⟩ i
            linarith [h2'.1]
          · refine lt_of_le_of_ne ?_ (hat k).2
            by_contra hlt
            push Not at hlt
            have := pos_part _ hR ⟨k, by linarith⟩ i
            linarith [h2'.2]
      have pre : ∀ t : ℝ, b i * t ∈ Ioo (b i * c) (b i * r) → c < t ∧ t < r := fun t ht =>
        ⟨lt_of_mul_lt_mul_left ht.1 (hb i).le, lt_of_mul_lt_mul_left ht.2 (hb i).le⟩
      have e2 : μ ((fun u => b i * u) ⁻¹' T)
          = κ * ζ ((fun u => c + h * u) ⁻¹' ((fun u => b i * u) ⁻¹' T)) := by
        have z1 : μ1 ((fun u => b i * u) ⁻¹' T) = 0 := by
          refine measure_eq_zero_iff_ae_notMem.2 ?_
          filter_upwards [h1] with t ht hm
          exact absurd (pre t hm.2).1 (not_lt.2 ht.le)
        have z3 : μ3 ((fun u => b i * u) ⁻¹' T) = 0 := by
          refine measure_eq_zero_iff_ae_notMem.2 ?_
          filter_upwards [h3] with t ht hm
          exact absurd (pre t hm.2).2 (not_lt.2 ht.le)
        conv_lhs => rw [hdec]
        rw [add_apply, add_apply, z1, z3, zero_add, add_zero, smul_apply,
          Measure.map_apply haff (hbi hTm), smul_eq_mul]
      have e3 : ζ ((fun u => c + h * u) ⁻¹' ((fun u => b i * u) ⁻¹' T))
          = ζ ((fun u => b i * (c + h * u)) ⁻¹' s) := by
        refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
        filter_upwards [hzo] with u hu
        have hu1 : c < c + h * u := by nlinarith [hu.1]
        have hu2 : c + h * u < r := by rw [hr]; nlinarith [hu.2]
        exact ⟨fun hm => hm.1, fun hm => ⟨hm, mul_lt_mul_of_pos_left hu1 (hb i),
          mul_lt_mul_of_pos_left hu2 (hb i)⟩⟩
      rw [Measure.map_apply (measurable_pi_apply i) hs,
        Measure.restrict_apply (measurable_pi_apply i hs), e1,
        ← Measure.map_apply (measurable_pi_apply i) hTm, hmσ i, Measure.map_apply hbi hTm, e2, e3,
        smul_apply, Measure.map_apply hbc hs, smul_eq_mul]
    have hbc : Measurable fun u : ℝ => b i * (c + h * u) := by fun_prop
    rw [hτ, Measure.map_smul, Measure.map_map (measurable_pi_apply i) hbm, e,
      ← Measure.map_map hb' (measurable_pi_apply i), mid, Measure.map_smul, smul_smul,
      ENNReal.inv_mul_cancel hκ0 hκtop, one_smul, Measure.map_map hb' hbc]
    · congr 1
      funext u
      simp only [Function.comp]
      have := hh.ne'
      field_simp
      ring
    all_goals first | exact hb'.aemeasurable | exact (measurable_pi_apply i).aemeasurable
  have hτp : IsProbabilityMeasure τ := by
    have i0 : Fin n := ⟨0, hn⟩
    have hbi : Measurable fun u : ℝ => b i0 * u := by fun_prop
    constructor
    have := congrArg (fun m : Measure ℝ => m univ) (hτm i0)
    simpa only [Measure.map_apply (measurable_pi_apply i0) MeasurableSet.univ,
      Measure.map_apply hbi MeasurableSet.univ, preimage_univ, measure_univ] using this
  refine ⟨τ, hτp, hτm, ?_⟩
  have hbs : Measurable fun s : ℝ => (s - A * c) / h := by fun_prop
  have e1 : (fun x : Fin n → ℝ => ∑ i, x i) ∘ back
      = (fun s => (s - A * c) / h) ∘ (fun x => ∑ i, x i) := by
    funext x
    simp only [Function.comp, hback, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← hA]
  have e2 : (σ.restrict M).map (fun x => ∑ i, x i)
      = κ • (πz.map (fun y i => a i * c + h * y i)).map (fun x => ∑ i, x i) := by
    have hres : ∀ ρ : Measure (Fin n → ℝ), (ρ.restrict M).map (fun x => ∑ i, x i)
        = (ρ.map (fun x => ∑ i, x i)).restrict (Icc (A * c) (A * r)) := fun ρ =>
      (Measure.restrict_map hS measurableSet_Icc).symm
    rw [hres, hlaw, ← hres]
    have r1 : (μ1.map (fun t i => a i * t)).restrict M = 0 := by
      refine Measure.restrict_eq_zero.2 (measure_eq_zero_iff_ae_notMem.2 ?_)
      rw [ae_map_iff (hdiag a).aemeasurable (p := fun x => x ∉ M) hMm.compl]
      filter_upwards [h1] with t ht hm
      have := hm.1
      rw [sum_diag] at this
      nlinarith
    have r3 : (μ3.map (fun t i => a i * t)).restrict M = 0 := by
      refine Measure.restrict_eq_zero.2 (measure_eq_zero_iff_ae_notMem.2 ?_)
      rw [ae_map_iff (hdiag a).aemeasurable (p := fun x => x ∉ M) hMm.compl]
      filter_upwards [h3] with t ht hm
      have := hm.2
      rw [sum_diag] at this
      rw [hr] at ht this
      nlinarith
    have r2 : (πz.map (fun y i => a i * c + h * y i)).restrict M
        = πz.map (fun y i => a i * c + h * y i) := by
      refine Measure.restrict_eq_self_of_ae_mem ?_
      rw [ae_map_iff (hmid a).aemeasurable (p := fun x => x ∈ M) hMm]
      filter_upwards [hysum] with y hy
      show A * c ≤ ∑ i, (a i * c + h * y i) ∧ ∑ i, (a i * c + h * y i) ≤ A * r
      rw [sum_mid]; exact hy
    rw [hπdef, Measure.restrict_add, Measure.restrict_add, Measure.restrict_smul, r1, r2, r3,
      zero_add, add_zero, Measure.map_smul]
    exact hS.aemeasurable
  rw [hτ, Measure.map_smul, Measure.map_map hS hbm, e1, ← Measure.map_map hbs hS, e2,
    Measure.map_smul, smul_smul, ENNReal.inv_mul_cancel hκ0 hκtop, one_smul,
    Measure.map_map hS (hmid a), Measure.map_map hbs (hS.comp (hmid a))]
  · congr 1
    funext y
    simp only [Function.comp, sum_mid]
    have := hh.ne'
    field_simp
    ring
  all_goals first | exact hbs.aemeasurable | exact hS.aemeasurable

/-! ### The universal marginal: one block on each dyadic interval -/

noncomputable def cpt (m : ℕ) : ℝ := 1 - (1 / 2) ^ m
noncomputable def len (m : ℕ) : ℝ := (1 / 2) ^ (m + 1)
def num (m : ℕ) : ℕ := (Nat.unpair m).1 + 2
noncomputable def par (m : ℕ) : ℝ := 1 / ((Nat.unpair m).2 + 2)
noncomputable def lo (m : ℕ) : ℝ := (1 - par m) * (1 / num m)
noncomputable def hi (m : ℕ) : ℝ := (1 - par m) * ((1 - 1 / num m) / par m + 1 / num m) + par m * 2

noncomputable def wt : ℕ → ℝ
  | 0 => 1
  | m + 1 => wt m * lo m / (2 * hi (m + 1))

noncomputable def block (m : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (wt m) * gdens (num m) (par m) (par m) ((x - cpt m) / len m)

noncomputable def raw (x : ℝ) : ℝ≥0∞ := ∑' m, (Ico (cpt m) (cpt (m + 1))).indicator (block m) x

lemma cpt_succ (m : ℕ) : cpt (m + 1) = cpt m + len m := by
  simp only [cpt, len, pow_succ]; ring

lemma len_pos (m : ℕ) : 0 < len m := by unfold len; positivity

lemma cpt_mono : StrictMono cpt :=
  strictMono_nat_of_lt_succ fun m => by rw [cpt_succ]; linarith [len_pos m]

lemma cpt_nonneg (m : ℕ) : 0 ≤ cpt m := by
  unfold cpt
  have : ((1:ℝ) / 2) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

lemma cpt_lt_one (m : ℕ) : cpt m < 1 := by
  unfold cpt
  have : (0:ℝ) < (1 / 2) ^ m := by positivity
  linarith

lemma exists_block {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : ∃ m, x ∈ Ico (cpt m) (cpt (m + 1)) := by
  classical
  have hex : ∃ m, x < cpt (m + 1) := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1 - x by linarith)
      (show (1:ℝ) / 2 < 1 by norm_num)
    refine ⟨m, lt_trans ?_ (cpt_mono (Nat.lt_succ_self m))⟩
    unfold cpt; linarith
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h]; simpa [cpt] using h0
  · have := Nat.find_min hex (Nat.sub_lt h one_pos)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
    exact not_lt.1 this

lemma raw_eq {m : ℕ} {x : ℝ} (hx : x ∈ Ico (cpt m) (cpt (m + 1))) : raw x = block m x := by
  unfold raw
  rw [tsum_eq_single m, indicator_of_mem hx]
  intro k hk
  refine indicator_of_notMem (fun h => ?_) _
  rcases lt_or_gt_of_ne hk with hlt | hlt
  · exact absurd (lt_of_lt_of_le h.2 (cpt_mono.monotone hlt)) (not_lt.2 hx.1)
  · exact absurd (lt_of_lt_of_le hx.2 (cpt_mono.monotone hlt)) (not_lt.2 h.1)

lemma raw_zero {x : ℝ} (hx : x ∉ Ico (0:ℝ) 1) : raw x = 0 := by
  unfold raw
  refine tsum_eq_zero_iff.2 fun m => indicator_of_notMem (fun h => hx ?_) _
  exact ⟨le_trans (cpt_nonneg m) h.1, lt_trans h.2 (cpt_lt_one _)⟩

lemma num_two (m : ℕ) : 2 ≤ num m := by unfold num; omega

lemma par_pos (m : ℕ) : 0 < par m := by unfold par; positivity

lemma par_le (m : ℕ) : par m ≤ 1 / 2 := by
  unfold par
  refine div_le_div_of_nonneg_left zero_le_one two_pos ?_
  have : (0:ℝ) ≤ (Nat.unpair m).2 := Nat.cast_nonneg _
  linarith

lemma lo_pos (m : ℕ) : 0 < lo m := by
  have : (2:ℝ) ≤ num m := by exact_mod_cast num_two m
  have := par_le m
  exact mul_pos (by linarith) (by positivity)

lemma lo_le_hi (m : ℕ) : lo m ≤ hi m := by
  have hn : (2:ℝ) ≤ num m := by exact_mod_cast num_two m
  have h1 := par_le m
  have h0 := par_pos m
  have h2 : 1 / (num m : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h3 : 0 ≤ (1 - 1 / (num m:ℝ)) / par m := div_nonneg (by linarith) h0.le
  unfold lo hi
  have := mul_le_mul_of_nonneg_left (show 1 / (num m:ℝ)
    ≤ (1 - 1 / num m) / par m + 1 / num m by linarith) (show 0 ≤ 1 - par m by linarith)
  linarith

lemma hi_pos (m : ℕ) : 0 < hi m := lt_of_lt_of_le (lo_pos m) (lo_le_hi m)

lemma wt_pos (m : ℕ) : 0 < wt m := by
  induction m with
  | zero => simp [wt]
  | succ m ih => exact div_pos (mul_pos ih (lo_pos m)) (mul_pos two_pos (hi_pos _))

lemma wt_step (m : ℕ) : wt (m + 1) * hi (m + 1) = wt m * lo m / 2 := by
  have := (hi_pos (m + 1)).ne'
  rw [wt]; field_simp

lemma wt_chain {m k : ℕ} (h : m < k) : wt k * hi k < wt m * lo m := by
  induction k, (Nat.succ_le_of_lt h) using Nat.le_induction with
  | base =>
    rw [Nat.succ_eq_add_one, wt_step]
    exact half_lt_self (mul_pos (wt_pos m) (lo_pos m))
  | succ k hk ih =>
    have h1 : wt k * lo k ≤ wt k * hi k := mul_le_mul_of_nonneg_left (lo_le_hi k) (wt_pos k).le
    have h2 := mul_pos (wt_pos k) (lo_pos k)
    rw [wt_step]
    linarith [ih (Nat.lt_of_succ_le hk)]

lemma gdens_bounds (m : ℕ) {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) :
    ENNReal.ofReal (lo m) ≤ gdens (num m) (par m) (par m) u ∧
      gdens (num m) (par m) (par m) u ≤ ENNReal.ofReal (hi m) := by
  have hn : (2:ℝ) ≤ num m := by exact_mod_cast num_two m
  have h1 := par_le m
  have h0 := par_pos m
  have h2 : 1 / (num m : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h3 : 0 ≤ (1 - 1 / (num m:ℝ)) / par m := div_nonneg (by linarith) h0.le
  have h4 : 0 ≤ 1 / (num m:ℝ) := by positivity
  have mem : u ∈ Icc (0:ℝ) 1 := ⟨hu.1, hu.2.le⟩
  constructor
  · rw [lo, ENNReal.ofReal_mul (by linarith), gdens]
    refine le_trans (mul_le_mul_right ?_ _) le_self_add
    unfold fdens
    rw [indicator_of_mem (s := Icc (0:ℝ) 1) mem]
    exact le_add_self
  · have f : fdens (num m) (par m) u
        ≤ ENNReal.ofReal ((1 - 1 / num m) / par m + 1 / num m) := by
      rw [ENNReal.ofReal_add h3 h4, ENNReal.ofReal_div_of_pos h0, ENNReal.div_eq_inv_mul,
        mul_comm (ENNReal.ofReal (par m))⁻¹]
      unfold fdens
      exact add_le_add (indicator_le_self _ _ _) (indicator_le_self _ _ _)
    have g : hdens u ≤ ENNReal.ofReal 2 := by
      rw [hdens, indicator_of_mem mem]
      exact ENNReal.ofReal_le_ofReal (by linarith [hu.1])
    rw [gdens, hi, ENNReal.ofReal_add (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg h0.le zero_le_two), ENNReal.ofReal_mul (by linarith),
      ENNReal.ofReal_mul h0.le]
    exact add_le_add (mul_le_mul_right f _) (mul_le_mul_right g _)

lemma local_coord {m : ℕ} {x : ℝ} (hx : x ∈ Ico (cpt m) (cpt (m + 1))) :
    (x - cpt m) / len m ∈ Ico (0:ℝ) 1 := by
  have := len_pos m
  rw [cpt_succ] at hx
  refine ⟨div_nonneg (by linarith [hx.1]) this.le, ?_⟩
  rw [div_lt_one this]; linarith [hx.2]

lemma block_bounds {m : ℕ} {x : ℝ} (hx : x ∈ Ico (cpt m) (cpt (m + 1))) :
    ENNReal.ofReal (wt m * lo m) ≤ block m x ∧ block m x ≤ ENNReal.ofReal (wt m * hi m) := by
  have h := gdens_bounds m (local_coord hx)
  rw [ENNReal.ofReal_mul (wt_pos m).le, ENNReal.ofReal_mul (wt_pos m).le]
  exact ⟨mul_le_mul_right h.1 _, mul_le_mul_right h.2 _⟩

lemma raw_le (x : ℝ) : raw x ≤ (Ico (0:ℝ) 1).indicator (fun _ => ENNReal.ofReal (hi 0)) x := by
  by_cases hx : x ∈ Ico (0:ℝ) 1
  swap
  · rw [raw_zero hx]; exact zero_le
  obtain ⟨m, hm⟩ := exists_block hx.1 hx.2
  rw [indicator_of_mem hx, raw_eq hm]
  refine le_trans (block_bounds hm).2 (ENNReal.ofReal_le_ofReal ?_)
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp [wt]
  · have h1 := wt_chain h
    have h2 := lo_le_hi 0
    simp only [wt, one_mul] at h1 ⊢
    linarith

lemma raw_pos {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : 0 < raw x := by
  obtain ⟨m, hm⟩ := exists_block hx.1 hx.2
  rw [raw_eq hm]
  exact lt_of_lt_of_le (by simpa using mul_pos (wt_pos m) (lo_pos m)) (block_bounds hm).1

lemma raw_strictAnti : StrictAntiOn raw (Ico 0 1) := by
  intro x hx y hy hxy
  obtain ⟨m, hm⟩ := exists_block hx.1 hx.2
  obtain ⟨k, hk⟩ := exists_block hy.1 hy.2
  have hmk : m ≤ k := by
    by_contra h
    push Not at h
    have := lt_of_lt_of_le hk.2 (cpt_mono.monotone h)
    linarith [hm.1]
  rw [raw_eq hm, raw_eq hk]
  rcases eq_or_lt_of_le hmk with e | e
  · subst e
    have um := local_coord hm
    have uk := local_coord hk
    have huv : (x - cpt m) / len m < (y - cpt m) / len m :=
      div_lt_div_of_pos_right (by linarith) (len_pos m)
    have hsd := (show ∀ u v : ℝ, u ∈ Icc (0:ℝ) 1 → v ∈ Icc (0:ℝ) 1 → u < v →
        gdens (num m) (par m) (par m) v < gdens (num m) (par m) (par m) u from
      fun u v hu hv huv => by
        have hf : fdens (num m) (par m) v ≤ fdens (num m) (par m) u := by
          unfold fdens
          refine add_le_add ?_ ?_
          · by_cases h : v ∈ Icc 0 (par m)
            · have : u ∈ Icc 0 (par m) := ⟨hu.1, le_trans huv.le h.2⟩
              rw [indicator_of_mem h, indicator_of_mem this]
            · rw [indicator_of_notMem h]; exact zero_le
          · rw [indicator_of_mem hu, indicator_of_mem hv]
        have hfin : ENNReal.ofReal (1 - par m) * fdens (num m) (par m) v ≠ ∞ := by
          refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
          unfold fdens
          refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
          · refine ne_top_of_le_ne_top ?_ (indicator_le_self _ _ _)
            exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              (ENNReal.inv_ne_top.2 (by simpa using par_pos m))
          · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (indicator_le_self _ _ _)
        have hh : ENNReal.ofReal (par m) * hdens v < ENNReal.ofReal (par m) * hdens u := by
          refine ENNReal.mul_lt_mul_right (by simpa using par_pos m) ENNReal.ofReal_ne_top ?_
          rw [hdens, indicator_of_mem hu, indicator_of_mem hv]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hv.2])).2 (by linarith)
        exact ENNReal.add_lt_add_of_le_of_lt hfin (mul_le_mul_right hf _) hh)
      _ _ ⟨um.1, um.2.le⟩ ⟨uk.1, uk.2.le⟩ huv
    exact ENNReal.mul_lt_mul_right (by simpa using wt_pos m) ENNReal.ofReal_ne_top hsd
  · refine lt_of_le_of_lt (block_bounds hk).2 (lt_of_lt_of_le ?_ (block_bounds hm).1)
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (wt_pos m) (lo_pos m))).2 (wt_chain e)

lemma measurable_block (m : ℕ) : Measurable (block m) := by
  unfold block gdens
  have h : Measurable fun x : ℝ => (x - cpt m) / len m := by fun_prop
  exact (((measurable_fdens _).comp h).const_mul _ |>.add
    ((measurable_hdens.comp h).const_mul _)).const_mul _

lemma measurable_raw : Measurable raw :=
  Measurable.tsum fun m => (measurable_block m).indicator measurableSet_Ico

noncomputable def mass : ℝ≥0∞ := ∫⁻ x, raw x

lemma mass_ne_top : mass ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (lintegral_mono raw_le)
  rw [lintegral_indicator_const measurableSet_Ico]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)

lemma mass_ne_zero : mass ≠ 0 := by
  intro h
  rw [mass, lintegral_eq_zero_iff measurable_raw] at h
  have h0 : volume (Ico (0:ℝ) 1) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h] with x hx hm
    exact (raw_pos hm).ne' hx
  simp at h0

noncomputable def udens (x : ℝ) : ℝ≥0∞ := mass⁻¹ * raw x

/-- The universal marginal. -/
noncomputable def univF : Measure ℝ := volume.withDensity udens

instance : IsProbabilityMeasure univF := by
  constructor
  unfold univF udens
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_const_mul _ measurable_raw]
  exact ENNReal.inv_mul_cancel mass_ne_zero mass_ne_top

lemma udens_zero {x : ℝ} (hx : x ∉ Ico (0:ℝ) 1) : udens x = 0 := by
  rw [udens, raw_zero hx, mul_zero]

lemma univF_strictDec : StrictDecDensity univF := by
  refine ⟨0, 1, one_pos, udens, measurable_raw.const_mul _, rfl, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx' : x ∈ Ico (0:ℝ) 1 := ⟨hx.1, lt_of_lt_of_le hxy hy.2⟩
    have hi0 : mass⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 mass_ne_top
    have hit : mass⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 mass_ne_zero
    rcases eq_or_lt_of_le hy.2 with e | e
    · rw [udens_zero (x := y) (by rw [e]; simp)]
      exact ENNReal.mul_pos hi0 (raw_pos hx').ne'
    · exact ENNReal.mul_lt_mul_right hi0 hit (raw_strictAnti hx' ⟨hy.1, e⟩ hxy)
  · intro x hx
    exact udens_zero fun h => hx ⟨h.1, h.2.le⟩

lemma affine_withDensity {f : ℝ → ℝ≥0∞} (hf : Measurable f) (c : ℝ) {h : ℝ} (hh : 0 < h) :
    (volume.withDensity f).map (fun u => c + h * u)
      = volume.withDensity (fun x => ENNReal.ofReal h⁻¹ * f ((x - c) / h)) := by
  have hm : Measurable fun u : ℝ => h * u := by fun_prop
  have ht : Measurable fun u : ℝ => c + u := by fun_prop
  have e : (fun u : ℝ => c + h * u) = (fun u => c + u) ∘ (fun u => h * u) := rfl
  rw [e, ← Measure.map_map ht hm, scale_withDensity hf hh]
  set g := fun x => ENNReal.ofReal h⁻¹ * f (x / h) with hg
  have hgm : Measurable g := (hf.comp (by fun_prop)).const_mul _
  have e2 : (fun x => ENNReal.ofReal h⁻¹ * f ((x - c) / h)) = fun x => g (x - c) := rfl
  have hgc : Measurable fun x => g (x - c) := hgm.comp (by fun_prop)
  rw [e2]
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply ht hs, withDensity_apply _ (ht hs), withDensity_apply _ hs]
  have mp : MeasurePreserving (fun u : ℝ => c + u) volume volume :=
    measurePreserving_add_left volume c
  have := mp.setLIntegral_comp_preimage hs hgc
  simpa only [add_sub_cancel_left] using this

/-- Each dyadic block of `univF` is an affine copy of one of the marginals `G n ε ε`. -/
lemma univF_block (m : ℕ) :
    univF.restrict (Icc (cpt m) (cpt (m + 1)))
      = (mass⁻¹ * ENNReal.ofReal (wt m) * ENNReal.ofReal (len m))
        • (G (num m) (par m) (par m)).map (fun u => cpt m + len m * u) := by
  have hn1 : 1 ≤ num m := le_trans one_le_two (num_two m)
  have hε := par_pos m
  have hε1 : par m ≤ 1 := le_trans (par_le m) (by norm_num)
  have hl := len_pos m
  have hgm : Measurable (gdens (num m) (par m) (par m)) :=
    ((measurable_fdens _).const_mul _).add (measurable_hdens.const_mul _)
  have hG : G (num m) (par m) (par m) = volume.withDensity (gdens (num m) (par m) (par m)) := by
    have e : gdens (num m) (par m) (par m)
        = ENNReal.ofReal (1 - par m) • fdens (num m) (par m)
          + ENNReal.ofReal (par m) • hdens := rfl
    rw [e, withDensity_add_left ((measurable_fdens _).const_smul _),
      withDensity_smul _ (measurable_fdens _), withDensity_smul _ measurable_hdens,
      ← F_eq_withDensity, G, H]
  have hgm' : Measurable fun x =>
      ENNReal.ofReal (len m)⁻¹ * gdens (num m) (par m) (par m) ((x - cpt m) / len m) :=
    (hgm.comp (by fun_prop)).const_mul _
  have hac : univF ≪ volume := withDensity_absolutelyContinuous _ _
  have : NullSingletonClass univF := ⟨fun x => hac (measure_singleton x)⟩
  rw [Measure.restrict_congr_set (Ico_ae_eq_Icc (μ := univF)).symm, hG,
    affine_withDensity hgm _ hl, ← withDensity_smul _ hgm', univF,
    restrict_withDensity measurableSet_Ico, ← withDensity_indicator measurableSet_Ico]
  refine withDensity_congr_ae ?_
  have h1 : ∀ᵐ x : ℝ ∂volume, x ≠ cpt (m + 1) :=
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton (cpt (m + 1)))
  filter_upwards [h1] with x hx
  simp only [Pi.smul_apply, smul_eq_mul]
  have cancel : ENNReal.ofReal (len m) * ENNReal.ofReal (len m)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hl.le, mul_inv_cancel₀ hl.ne', ENNReal.ofReal_one]
  have e : mass⁻¹ * ENNReal.ofReal (wt m) * ENNReal.ofReal (len m)
      * (ENNReal.ofReal (len m)⁻¹ * gdens (num m) (par m) (par m) ((x - cpt m) / len m))
      = mass⁻¹ * block m x := by
    rw [block, mul_assoc (mass⁻¹ * _), ← mul_assoc (ENNReal.ofReal (len m)), cancel, one_mul,
      mul_assoc]
  rw [e]
  by_cases hm : x ∈ Ico (cpt m) (cpt (m + 1))
  · rw [indicator_of_mem hm, udens, raw_eq hm]
  · rw [indicator_of_notMem hm]
    have : (x - cpt m) / len m ∉ Icc (0:ℝ) 1 := by
      intro h
      have h0 := (div_nonneg_iff.1 h.1)
      have h2 := (div_le_one hl).1 h.2
      have h3 : cpt m ≤ x := by
        rcases h0 with ⟨h0, _⟩ | ⟨_, h0⟩
        · linarith
        · linarith
      have h4 : x ≤ cpt (m + 1) := by rw [cpt_succ]; linarith
      exact hm ⟨h3, lt_of_le_of_ne h4 hx⟩
    have h1' : (x - cpt m) / len m ∉ Icc 0 (par m) := fun h => this ⟨h.1, le_trans h.2 hε1⟩
    simp [block, gdens, fdens, hdens, indicator_of_notMem this, indicator_of_notMem h1']

/-- **Universal witness.** One law with a strictly decreasing density on `[0, 1]` such that for
every `n ≥ 2` and all positive scale vectors of equal sum with `max b < max a`, the aggregation set
of `(F^{a₁}, …)` is not contained in that of `(F^{b₁}, …)`. -/
theorem universal_witness (hn : 2 ≤ n) (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hsum : ∑ i, a i = ∑ i, b i) (j : Fin n) (hmax : ∀ i, b i < a j) :
    ¬ D (fun i => univF.map (fun u => a i * u)) ⊆ D (fun i => univF.map (fun u => b i * u)) := by
  intro hinc
  have hn1 : 1 ≤ n := by omega
  -- a block whose parameter is small enough
  have hsep := separation_general hn a b ha hb j hmax
  have hseq : Tendsto (fun k : ℕ => 1 / ((k:ℝ) + 2)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun k => ?_
      simp only [Function.comp, Nat.cast_add, Nat.cast_one]
      ring
    · show (0:ℝ) < 1 / ((k:ℝ) + 2)
      positivity
  obtain ⟨k, hk⟩ := (hseq.eventually hsep).exists
  set m := Nat.pair (n - 2) k with hm
  have hnum : num m = n := by rw [num, hm, Nat.unpair_pair]; simp; omega
  have hpar : par m = 1 / ((k:ℝ) + 2) := by rw [par, hm, Nat.unpair_pair]
  have hε := par_pos m
  have hε1 : par m ≤ 1 := le_trans (par_le m) (by norm_num)
  have hl := len_pos m
  have hac : univF ≪ volume := withDensity_absolutelyContinuous _ _
  have : NullSingletonClass univF := ⟨fun x => hac (measure_singleton x)⟩
  have hGp : IsProbabilityMeasure (G n (par m) (par m)) := G_prob hn1 hε hε.le hε1
  have hblock := univF_block m
  rw [hnum] at hblock
  refine hk (hpar ▸ ?_)
  refine localisation hn1 univF (G n (par m) (par m)) (univF.restrict (Iio (cpt m)))
    (univF.restrict (Ioi (cpt (m + 1)))) (cpt m) (len m) hl
    (mass⁻¹ * ENNReal.ofReal (wt m) * ENNReal.ofReal (len m)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    a b ha hb hsum hinc
  · refine mul_ne_zero (mul_ne_zero (ENNReal.inv_ne_zero.2 mass_ne_top) ?_) ?_
    · simpa using wt_pos m
    · simpa using hl
  · have hlt : cpt m ≤ cpt (m + 1) := (cpt_mono (Nat.lt_succ_self m)).le
    rw [← hblock]
    have h1 : Disjoint (Iio (cpt m)) (Icc (cpt m) (cpt (m + 1))) :=
      Set.disjoint_left.2 fun x hx h => not_lt.2 h.1 hx
    have h2 : Disjoint (Iio (cpt m) ∪ Icc (cpt m) (cpt (m + 1))) (Ioi (cpt (m + 1))) := by
      refine Set.disjoint_left.2 fun x hx h => ?_
      rcases hx with hx | hx
      · exact absurd (lt_trans (lt_of_lt_of_le hx hlt) h) (lt_irrefl _)
      · exact not_lt.2 hx.2 h
    rw [← Measure.restrict_union h1 measurableSet_Icc,
      ← Measure.restrict_union h2 measurableSet_Ioi]
    have : Iio (cpt m) ∪ Icc (cpt m) (cpt (m + 1)) ∪ Ioi (cpt (m + 1)) = univ := by
      rw [Iio_union_Icc_eq_Iic hlt, Iic_union_Ioi]
    rw [this, Measure.restrict_univ]
  · exact ae_restrict_mem measurableSet_Iio
  · rw [← cpt_succ]; exact ae_restrict_mem measurableSet_Ioi
  · have h0 : ∀ᵐ u ∂(volume.withDensity (gdens n (par m) (par m))), u ∈ Icc (0:ℝ) 1 := by
      have hgm : Measurable (gdens n (par m) (par m)) :=
        ((measurable_fdens _).const_mul _).add (measurable_hdens.const_mul _)
      rw [ae_withDensity_iff hgm]
      refine ae_of_all _ fun u hu => ?_
      by_contra h
      have h' : u ∉ Icc 0 (par m) := fun h'' => h ⟨h''.1, le_trans h''.2 hε1⟩
      simp [gdens, fdens, hdens, indicator_of_notMem h, indicator_of_notMem h'] at hu
    have hG : G n (par m) (par m) = volume.withDensity (gdens n (par m) (par m)) := by
      have e : gdens n (par m) (par m) = ENNReal.ofReal (1 - par m) • fdens n (par m)
          + ENNReal.ofReal (par m) • hdens := rfl
      rw [e, withDensity_add_left ((measurable_fdens _).const_smul _),
        withDensity_smul _ (measurable_fdens _), withDensity_smul _ measurable_hdens,
        ← F_eq_withDensity, G, H]
    rw [hG]; exact h0
  all_goals
    have hmem : ∀ᵐ t ∂univF, t ∈ Icc (0:ℝ) 1 := by
      rw [univF, ae_withDensity_iff (show Measurable udens from measurable_raw.const_mul _)]
      refine ae_of_all _ fun t ht => ?_
      by_contra h
      exact ht (udens_zero fun h' => h ⟨h'.1, h'.2.le⟩)
    have h1 := cpt_nonneg m
    have h2 := cpt_lt_one (m + 1)
    rw [cpt_succ] at h2
    refine ne_top_of_le_ne_top (ENNReal.one_ne_top) ?_
    refine le_trans (lintegral_mono_ae (g := fun _ => 1) ?_) (by simp)
    filter_upwards [hmem] with t ht
    exact ENNReal.ofReal_le_one.2 (by linarith [ht.1, ht.2])

/-- The universal marginal refutes form (iii) for every `n ≥ 2` and every non-uniform `λ`. -/
theorem universal_form_iii (hn : 2 ≤ n) (lam : Fin n → ℝ) (hpos : ∀ i, 0 < lam i)
    (hsum : ∑ i, lam i = 1) (hne : ∃ i, lam i ≠ 1 / n) :
    ¬ D (fun i => univF.map (fun u => (n * lam i) * u)) ⊆ D (fun _ : Fin n => univF) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  have has : ∑ i, (n:ℝ) * lam i = n := by simp [← Finset.mul_sum, hsum]
  have : ∃ M, 1 < (n:ℝ) * lam M := by
    by_contra h
    push Not at h
    obtain ⟨i, hi⟩ := hne
    have h1 : (n:ℝ) * lam i < 1 := by
      refine lt_of_le_of_ne (h i) fun e => hi ?_
      rw [eq_div_iff hn0, mul_comm]; exact e
    have := Finset.sum_lt_sum (s := Finset.univ) (f := fun i => (n:ℝ) * lam i)
      (g := fun _ => (1:ℝ)) (fun j _ => h j) ⟨i, Finset.mem_univ i, h1⟩
    simp [has] at this
  obtain ⟨M, hM⟩ := this
  have h := universal_witness hn (fun i => n * lam i) (fun _ => 1)
    (fun i => mul_pos (by linarith) (hpos i)) (fun _ => one_pos) (by simp [has]) M (fun _ => hM)
  simpa only [one_mul, Measure.map_id'] using h

/-- The same law refutes the inclusion for every non-permutation doubly stochastic matrix. -/
theorem universal_matrix (hn : 2 ≤ n) (Λ : Matrix (Fin n) (Fin n) ℝ)
    (hΛ : Λ ∈ doublyStochastic ℝ (Fin n)) (hnp : ∀ σ : Equiv.Perm (Fin n), Λ ≠ σ.permMatrix ℝ) :
    ∃ a : Fin n → ℝ, (∀ i, 0 < a i) ∧ ¬ D (fun i => univF.map (fun u => a i * u))
      ⊆ D (quantileMix Λ (fun i => univF.map (fun u => a i * u))) := by
  obtain ⟨j, hj⟩ := exists_column_lt_one Λ hΛ hnp
  set a : Fin n → ℝ := 1 + Pi.single j 1 with hadef
  have ha : ∀ i, 0 < a i := by
    intro i
    simp only [hadef, Pi.add_apply, Pi.one_apply, Pi.single_apply]
    split_ifs <;> norm_num
  have hb : ∀ i, (Λ *ᵥ a) i = 1 + Λ i j := by
    intro i
    rw [hadef, mulVec_add, mulVec_one_of_mem_doublyStochastic hΛ, mulVec_single_one]
    rfl
  refine ⟨a, ha, ?_⟩
  rw [quantileMix_scale _ _ _ ha]
  refine universal_witness hn a (Λ *ᵥ a) ha (fun i => ?_)
    (sum_mulVec_of_mem_doublyStochastic hΛ).symm j (fun i => ?_)
  · rw [hb]; linarith [nonneg_of_mem_doublyStochastic hΛ (i := i) (j := j)]
  · have : a j = 2 := by simp [hadef]; norm_num
    rw [hb, this]; linarith [hj i]

/-- The mirrored law has a strictly increasing density and is a universal witness too. -/
theorem universal_increasing :
    StrictIncDensity (refl univF) ∧ ∀ (n : ℕ), 2 ≤ n → ∀ a b : Fin n → ℝ, (∀ i, 0 < a i) →
      (∀ i, 0 < b i) → ∑ i, a i = ∑ i, b i → ∀ j, (∀ i, b i < a j) →
      ¬ D (fun i => (refl univF).map (fun u => a i * u))
        ⊆ D (fun i => (refl univF).map (fun u => b i * u)) :=
  ⟨refl_strictInc univF_strictDec, fun _ hn a b ha hb hsum j hmax h =>
    universal_witness hn a b ha hb hsum j hmax (D_reflect univF hsum h)⟩

/-! ### Non-vacuity -/

example : ¬ D (fun i : Fin 2 => univF.map (fun u => (2 * (![3/4, 1/4] : Fin 2 → ℝ) i) * u))
    ⊆ D (fun _ : Fin 2 => univF) := by
  refine universal_form_iii (n := 2) le_rfl _ (fun i => ?_) (by simp [Fin.sum_univ_two]; norm_num)
    ⟨0, by norm_num⟩
  fin_cases i <;> norm_num

example : ∃ a : Fin 2 → ℝ, (∀ i, 0 < a i) ∧ ¬ D (fun i => univF.map (fun u => a i * u))
    ⊆ D (quantileMix half (fun i => univF.map (fun u => a i * u))) :=
  universal_matrix le_rfl half half_ds half_not_perm

end QuantileClassification

#print axioms QuantileClassification.localisation
#print axioms QuantileClassification.universal_witness
#print axioms QuantileClassification.universal_form_iii
#print axioms QuantileClassification.universal_matrix
#print axioms QuantileClassification.universal_increasing
#print axioms QuantileClassification.univF_strictDec
