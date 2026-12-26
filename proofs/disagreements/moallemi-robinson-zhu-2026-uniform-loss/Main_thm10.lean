import Mathlib

/-!
# Counterexample to Theorem 10 of Moallemi, Robinson, Zhu (2026), arXiv:2607.17428v2

"Uniform-Loss Automated Market Making for Prediction Markets"

We prove that Theorem 10 is **false** as stated, even for the paper's own canonical
logistic / CPMM eigenpair:
  - `G p = p * (1 - p)` (satisfies Assumption 3(i)-(iii))
  - `β = 1 / 4`
  - `V_star p = 2 * Real.sqrt (p * (1 - p))` (solves Definition 9: `G(p)^2 * V_star''(p) + β * V_star(p) = 0`)
  - `V p = Real.sqrt (Real.sqrt (p * (1 - p)))` (i.e., `(p * (1 - p))^(1/4)`)

Then `V ∈ C([0,1]) ∩ C^2((0,1))`, `V 0 = 0`, `V 1 = 0`, `V p > 0` for all `p ∈ (0,1)`,
and in fact `V'' p < 0` strictly on `(0,1)` (so `V` is strictly concave), yet for all `p ∈ (0,1)`:
  `-V''(p) * G(p)^2 / V(p) = (3 - 4 * p * (1 - p)) / 16 < 3 / 16 < 1 / 4 = β`,
so
  `sSup { r | ∃ p ∈ Ioo 0 1, r = -deriv (deriv V) p * G p ^ 2 / V p } ≤ 3 / 16 < 1 / 4 = β`.

We also formalize the failure of the integration-by-parts boundary term in Proof B.6 for
the eigenfunction `V_star`: `V_star(p) * V_star'(p) = 2 * (1 - 2 * p)`, so
`[-V_star(p) * V_star'(p)]_ε^{1-ε} = 4 * (1 - 2 * ε) → 4 ≠ 0` as `ε → 0⁺`.
-/

namespace Thm10Counterexample

noncomputable def G (p : ℝ) : ℝ := p * (1 - p)

noncomputable def β : ℝ := 1 / 4

noncomputable def V_star (p : ℝ) : ℝ := 2 * Real.sqrt (p * (1 - p))

noncomputable def V (p : ℝ) : ℝ := Real.sqrt (Real.sqrt (p * (1 - p)))

lemma u_pos {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) : 0 < p * (1 - p) :=
  mul_pos hp.1 (sub_pos.mpr hp.2)

lemma u_le_quarter (p : ℝ) : p * (1 - p) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (p - 1 / 2)]

lemma hasDerivAt_u (p : ℝ) : HasDerivAt (fun x : ℝ => x * (1 - x)) (1 - 2 * p) p := by
  have h1 : HasDerivAt (fun x : ℝ => x) 1 p := hasDerivAt_id p
  have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
    simpa [sub_eq_add_neg] using ((hasDerivAt_id p).neg).const_add (1 : ℝ)
  convert h1.mul h2 using 1
  ring

/-! ## Assumption 3(i)-(iii) for `G p = p * (1 - p)` -/

lemma G_continuous : Continuous G := by
  unfold G; fun_prop

lemma G_zero : G 0 = 0 := by unfold G; ring

lemma G_one : G 1 = 0 := by unfold G; ring

lemma G_pos {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) : 0 < G p :=
  u_pos hp

lemma G_locallyLipschitzOn : LocallyLipschitzOn (Set.Ioo (0 : ℝ) 1) G := by
  have h : ContDiff ℝ 1 G := by unfold G; fun_prop
  exact (h.locallyLipschitz).locallyLipschitzOn

lemma G_tendsto_zero_ratio :
    Filter.Tendsto (fun p : ℝ => G p / p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h_eq : Set.EqOn (fun p : ℝ => G p / p) (fun p : ℝ => 1 - p) (Set.Ioi 0) := by
    intro p hp
    unfold G
    have hp0 : p ≠ 0 := ne_of_gt hp
    field_simp [hp0]
  have h_cont : Filter.Tendsto (fun p : ℝ => 1 - p) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - 0)) :=
    ((continuous_const.sub continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [sub_zero] at h_cont
  exact h_cont.congr' (Filter.eventually_of_mem self_mem_nhdsWithin (fun p hp => (h_eq hp).symm))

lemma G_tendsto_one_ratio :
    Filter.Tendsto (fun p : ℝ => G p / (1 - p)) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
  have h_eq : Set.EqOn (fun p : ℝ => G p / (1 - p)) (fun p : ℝ => p) (Set.Iio 1) := by
    intro p hp
    unfold G
    have hp1 : 1 - p ≠ 0 := ne_of_gt (sub_pos.mpr hp)
    field_simp [hp1]
  have h_cont : Filter.Tendsto (fun p : ℝ => p) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
    continuous_id.tendsto 1 |>.mono_left nhdsWithin_le_nhds
  exact h_cont.congr' (Filter.eventually_of_mem self_mem_nhdsWithin (fun p hp => (h_eq hp).symm))

/-! ## Definition 9: `(β, V_star)` solves the Uniformity BVP -/

lemma V_star_continuous : Continuous V_star := by
  unfold V_star; fun_prop

lemma V_star_zero : V_star 0 = 0 := by
  unfold V_star; simp

lemma V_star_one : V_star 1 = 0 := by
  unfold V_star; simp

lemma V_star_pos {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) : 0 < V_star p := by
  unfold V_star
  exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (u_pos hp))

lemma hasDerivAt_V_star {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt V_star ((1 - 2 * p) / Real.sqrt (p * (1 - p))) p := by
  unfold V_star
  have hu : 0 < p * (1 - p) := u_pos hp
  have hs : Real.sqrt (p * (1 - p)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu)
  have h := (hasDerivAt_u p).sqrt (ne_of_gt hu)
  convert h.const_mul 2 using 1
  field_simp [hs]

lemma hasDerivAt_V_star_deriv {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => (1 - 2 * x) / Real.sqrt (x * (1 - x)))
      (-1 / (2 * Real.sqrt (p * (1 - p)) ^ 3)) p := by
  have hu : 0 < p * (1 - p) := u_pos hp
  have hs_pos : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr hu
  have hs : Real.sqrt (p * (1 - p)) ≠ 0 := ne_of_gt hs_pos
  have hnum : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) p := by
    have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 p := by
      simpa using (hasDerivAt_id p).const_mul (2 : ℝ)
    simpa [sub_eq_add_neg] using h2.neg.const_add (1 : ℝ)
  have hden : HasDerivAt (fun x : ℝ => Real.sqrt (x * (1 - x)))
      ((1 - 2 * p) / (2 * Real.sqrt (p * (1 - p)))) p :=
    (hasDerivAt_u p).sqrt (ne_of_gt hu)
  convert hnum.div hden hs using 1
  have hsq : Real.sqrt (p * (1 - p)) ^ 2 = p * (1 - p) := Real.sq_sqrt (le_of_lt hu)
  field_simp [hs]
  nlinarith [hsq]

lemma V_star_solves_bvp {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    G p ^ 2 * deriv (deriv V_star) p + β * V_star p = 0 := by
  have hu : 0 < p * (1 - p) := u_pos hp
  have hs_pos : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr hu
  have hs : Real.sqrt (p * (1 - p)) ≠ 0 := ne_of_gt hs_pos
  have h_eq : Set.EqOn (deriv V_star) (fun x => (1 - 2 * x) / Real.sqrt (x * (1 - x)))
      (Set.Ioo (0 : ℝ) 1) := fun x hx => (hasDerivAt_V_star hx).deriv
  have hd2 : deriv (deriv V_star) p = -1 / (2 * Real.sqrt (p * (1 - p)) ^ 3) := by
    have hev : deriv V_star =ᶠ[nhds p] (fun x => (1 - 2 * x) / Real.sqrt (x * (1 - x))) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hp) (fun x hx => h_eq hx)
    exact (hev.hasDerivAt_iff.mpr (hasDerivAt_V_star_deriv hp)).deriv
  rw [hd2]
  unfold G β V_star
  have hsq : Real.sqrt (p * (1 - p)) ^ 2 = p * (1 - p) := Real.sq_sqrt (le_of_lt hu)
  field_simp [hs]
  nlinarith [hsq]

/-! ## Proof B.6 boundary-term failure for `V_star` -/

lemma V_star_mul_deriv {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    V_star p * deriv V_star p = 2 * (1 - 2 * p) := by
  have hu : 0 < p * (1 - p) := u_pos hp
  have hs : Real.sqrt (p * (1 - p)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu)
  rw [(hasDerivAt_V_star hp).deriv]
  unfold V_star
  field_simp [hs]

lemma proof_b6_boundary_term_ne_zero {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (-V_star (1 - ε) * deriv V_star (1 - ε)) - (-V_star ε * deriv V_star ε) = 4 * (1 - 2 * ε) := by
  have h1 : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε0, by linarith⟩
  have h2 : 1 - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have a1 := V_star_mul_deriv h1
  have a2 := V_star_mul_deriv h2
  linarith

/-! ## Counterexample `V p = (p * (1 - p))^(1/4)` -/

lemma V_continuous : Continuous V := by
  unfold V; fun_prop

lemma V_zero : V 0 = 0 := by
  unfold V; simp

lemma V_one : V 1 = 0 := by
  unfold V; simp

lemma V_pos {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) : 0 < V p := by
  unfold V
  exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (u_pos hp))

lemma V_sq (p : ℝ) : V p ^ 2 = Real.sqrt (p * (1 - p)) := by
  unfold V
  exact Real.sq_sqrt (Real.sqrt_nonneg _)

lemma V_pow4 {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) : V p ^ 4 = p * (1 - p) := by
  have h := V_sq p
  calc V p ^ 4 = (V p ^ 2) ^ 2 := by ring
    _ = Real.sqrt (p * (1 - p)) ^ 2 := by rw [h]
    _ = p * (1 - p) := Real.sq_sqrt (le_of_lt (u_pos hp))

lemma V_contDiffOn : ContDiffOn ℝ 2 V (Set.Ioo (0 : ℝ) 1) := by
  unfold V
  have hu : ContDiffOn ℝ 2 (fun x : ℝ => x * (1 - x)) (Set.Ioo (0 : ℝ) 1) := by
    have h : ContDiff ℝ 2 (fun x : ℝ => x * (1 - x)) := by fun_prop
    exact h.contDiffOn
  have hs : ContDiffOn ℝ 2 (fun x : ℝ => Real.sqrt (x * (1 - x))) (Set.Ioo (0 : ℝ) 1) :=
    hu.sqrt (fun x hx => ne_of_gt (u_pos hx))
  exact hs.sqrt (fun x hx => ne_of_gt (Real.sqrt_pos.mpr (u_pos hx)))

lemma hasDerivAt_V {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt V ((1 - 2 * p) / (4 * V p ^ 3)) p := by
  unfold V
  have hu : 0 < p * (1 - p) := u_pos hp
  have hs_pos : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr hu
  have hV_pos : 0 < Real.sqrt (Real.sqrt (p * (1 - p))) := Real.sqrt_pos.mpr hs_pos
  have h1 := (hasDerivAt_u p).sqrt (ne_of_gt hu)
  have h2 := h1.sqrt (ne_of_gt hs_pos)
  convert h2 using 1
  have hsq : Real.sqrt (Real.sqrt (p * (1 - p))) ^ 2 = Real.sqrt (p * (1 - p)) :=
    Real.sq_sqrt (le_of_lt hs_pos)
  have hs_ne : Real.sqrt (p * (1 - p)) ≠ 0 := ne_of_gt hs_pos
  have hV_ne : Real.sqrt (Real.sqrt (p * (1 - p))) ≠ 0 := ne_of_gt hV_pos
  field_simp [hs_ne, hV_ne]
  rw [hsq]
  ring

lemma hasDerivAt_V_deriv {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => (1 - 2 * x) / (4 * V x ^ 3))
      ((4 * (p * (1 - p)) - 3) / (16 * V p ^ 7)) p := by
  have hV_pos : 0 < V p := V_pos hp
  have hV_ne : V p ≠ 0 := ne_of_gt hV_pos
  have hnum : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) p := by
    have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 p := by
      simpa using (hasDerivAt_id p).const_mul (2 : ℝ)
    simpa [sub_eq_add_neg] using h2.neg.const_add (1 : ℝ)
  have hV3 : HasDerivAt (fun x : ℝ => V x ^ 3)
      (3 * V p ^ 2 * ((1 - 2 * p) / (4 * V p ^ 3))) p :=
    (hasDerivAt_V hp).pow 3
  have hden : HasDerivAt (fun x : ℝ => 4 * V x ^ 3)
      (4 * (3 * V p ^ 2 * ((1 - 2 * p) / (4 * V p ^ 3)))) p :=
    hV3.const_mul 4
  have hden_ne : 4 * V p ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hV_ne)
  convert hnum.div hden hden_ne using 1
  have h4 : V p ^ 4 = p * (1 - p) := V_pow4 hp
  field_simp [hV_ne]
  nlinarith [h4]

lemma V_second_deriv {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (deriv V) p = (4 * (p * (1 - p)) - 3) / (16 * V p ^ 7) := by
  have h_eq : Set.EqOn (deriv V) (fun x => (1 - 2 * x) / (4 * V x ^ 3)) (Set.Ioo (0 : ℝ) 1) :=
    fun x hx => (hasDerivAt_V hx).deriv
  have hev : deriv V =ᶠ[nhds p] (fun x => (1 - 2 * x) / (4 * V x ^ 3)) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hp) (fun x hx => h_eq hx)
  exact (hev.hasDerivAt_iff.mpr (hasDerivAt_V_deriv hp)).deriv

lemma V_strictly_concave_second_deriv {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (deriv V) p < 0 := by
  rw [V_second_deriv hp]
  apply div_neg_of_neg_of_pos
  · linarith [u_le_quarter p]
  · exact mul_pos (by norm_num) (pow_pos (V_pos hp) 7)

lemma V_ratio_eq {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    -deriv (deriv V) p * G p ^ 2 / V p = (3 - 4 * (p * (1 - p))) / 16 := by
  rw [V_second_deriv hp]
  unfold G
  have hV_ne : V p ≠ 0 := ne_of_gt (V_pos hp)
  have h4 : V p ^ 4 = p * (1 - p) := V_pow4 hp
  have h8 : V p ^ 8 = (p * (1 - p)) ^ 2 := by
    calc V p ^ 8 = (V p ^ 4) ^ 2 := by ring
      _ = (p * (1 - p)) ^ 2 := by rw [h4]
  field_simp [hV_ne]
  nlinarith [h8]

lemma V_ratio_lt_beta {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    -deriv (deriv V) p * G p ^ 2 / V p < 3 / 16 := by
  rw [V_ratio_eq hp]
  linarith [u_pos hp]

/-- Main counterexample: Theorem 10 is false as stated for `G(p) = p(1-p)`, `β = 1/4`,
`V*(p) = 2√(p(1-p))`, using the strictly concave admissible function `V(p) = (p(1-p))^(1/4)`. -/
theorem thm10_false :
    ∃ (G V_star V : ℝ → ℝ) (β : ℝ),
      Continuous G ∧ G 0 = 0 ∧ G 1 = 0 ∧ (∀ p ∈ Set.Ioo (0 : ℝ) 1, 0 < G p) ∧
      LocallyLipschitzOn (Set.Ioo (0 : ℝ) 1) G ∧
      Filter.Tendsto (fun p : ℝ => G p / p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
      Filter.Tendsto (fun p : ℝ => G p / (1 - p)) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) ∧
      0 < β ∧
      Continuous V_star ∧ V_star 0 = 0 ∧ V_star 1 = 0 ∧
      (∀ p ∈ Set.Ioo (0 : ℝ) 1, 0 < V_star p) ∧
      (∀ p ∈ Set.Ioo (0 : ℝ) 1, G p ^ 2 * deriv (deriv V_star) p + β * V_star p = 0) ∧
      Continuous V ∧ ContDiffOn ℝ 2 V (Set.Ioo (0 : ℝ) 1) ∧
      V 0 = 0 ∧ V 1 = 0 ∧
      (∀ p ∈ Set.Ioo (0 : ℝ) 1, 0 < V p) ∧
      (∀ p ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv V) p < 0) ∧
      sSup { r : ℝ | ∃ p ∈ Set.Ioo (0 : ℝ) 1, r = -deriv (deriv V) p * G p ^ 2 / V p } < β := by
  refine ⟨G, V_star, V, β,
    G_continuous, G_zero, G_one, fun _ hp => G_pos hp, G_locallyLipschitzOn,
    G_tendsto_zero_ratio, G_tendsto_one_ratio,
    by unfold β; norm_num,
    V_star_continuous, V_star_zero, V_star_one, fun _ hp => V_star_pos hp,
    fun _ hp => V_star_solves_bvp hp,
    V_continuous, V_contDiffOn, V_zero, V_one, fun _ hp => V_pos hp,
    fun _ hp => V_strictly_concave_second_deriv hp,
    ?_⟩
  have hne : { r : ℝ | ∃ p ∈ Set.Ioo (0 : ℝ) 1, r = -deriv (deriv V) p * G p ^ 2 / V p }.Nonempty := by
    refine ⟨_, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hle : sSup { r : ℝ | ∃ p ∈ Set.Ioo (0 : ℝ) 1, r = -deriv (deriv V) p * G p ^ 2 / V p } ≤ 3 / 16 := by
    apply csSup_le hne
    rintro r ⟨p, hp, rfl⟩
    exact le_of_lt (V_ratio_lt_beta hp)
  unfold β
  linarith

#print axioms thm10_false

end Thm10Counterexample
