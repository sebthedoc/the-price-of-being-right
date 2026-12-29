import Mathlib

/-!
Jiang and Guntuboyina, "A Nonparametric Maximum Likelihood Approach to Mixture of Regression",
arXiv 2108.09816v2, p.4: "We do not know if Ĝ will be unique if X is of full column rank."
(Again in section 5.2.)

It need not be unique: design rows e1, e1, e2, e2, responses -3, 3, -3, 3, noise variance 1.
The likelihood depends on the mixing distribution only through its two marginals.

The same holds with four pairwise distinct rows: (1,0), (-1,0), (0,1), (0,-1) and all four
responses equal to 3. The normal density is even, so the likelihood of every G is unchanged.
The rows x and -x are linearly dependent; designs in general position are treated in MIXGEN.lean.
-/

set_option autoImplicit false
noncomputable section

namespace MIXREG

open MeasureTheory ProbabilityTheory Set

/-! ## The paper's definitions, here with p = 2 and σ = 1 -/

/- Standard normal density. -/
def φ (z : ℝ) : ℝ := gaussianPDFReal 0 1 z

/- Equation (8): f^G_{x_i}(y_i) = ∫ (1/σ) φ((y_i - x_i^T β)/σ) dG(β). -/
def dens (x : ℝ × ℝ) (y : ℝ) (G : Measure (ℝ × ℝ)) : ℝ :=
  ∫ β, φ (y - (x.1 * β.1 + x.2 * β.2)) ∂G

/- The log likelihood of (9). -/
def loglik {n : ℕ} (x : Fin n → ℝ × ℝ) (y : Fin n → ℝ) (G : Measure (ℝ × ℝ)) : ℝ :=
  ∑ i, Real.log (dens (x i) (y i) G)

/- Equation (9): "Ĝ ∈ argmax { Σ log f^G_{x_i}(y_i) : G is a probability supported on K }". -/
structure IsNPMLE {n : ℕ} (x : Fin n → ℝ × ℝ) (y : Fin n → ℝ) (K : Set (ℝ × ℝ))
    (G : Measure (ℝ × ℝ)) : Prop where
  prob : IsProbabilityMeasure G
  supp : G Kᶜ = 0
  max : ∀ H : Measure (ℝ × ℝ), IsProbabilityMeasure H → H Kᶜ = 0 → loglik x y H ≤ loglik x y G

/- The n × 2 design matrix has full column rank. -/
def FullColumnRank {n : ℕ} (x : Fin n → ℝ × ℝ) : Prop :=
  ∀ v : ℝ × ℝ, (∀ i, (x i).1 * v.1 + (x i).2 * v.2 = 0) → v = 0

/-! ## The example -/

def X4 : Fin 4 → ℝ × ℝ := ![(1, 0), (1, 0), (0, 1), (0, 1)]
def y4 : Fin 4 → ℝ := ![-3, 3, -3, 3]
def square : Set (ℝ × ℝ) := Icc (-5) 5 ×ˢ Icc (-5) 5

lemma fullRank : FullColumnRank X4 := by
  intro v h
  have h0 := h 0
  have h2 := h 2
  simp [X4] at h0 h2
  exact Prod.ext h0 h2

/-! ### The one-dimensional problem -/

lemma φ_pos (z : ℝ) : 0 < φ z := gaussianPDFReal_pos 0 1 z one_ne_zero

lemma φ_eq (z : ℝ) : φ z = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) := by
  simp [φ, gaussianPDFReal]

lemma φ_cont : Continuous φ := by
  have : φ = fun z => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) := funext φ_eq
  rw [this]; fun_prop

lemma φ_sub_cont (c : ℝ) : Continuous (fun b => φ (c - b)) := by
  have := φ_cont
  fun_prop

lemma φ_le (z : ℝ) : φ z ≤ φ 0 := by
  rw [φ_eq, φ_eq]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have := sq_nonneg z
  linarith

lemma φ_mono {a b : ℝ} (h : |a| ≤ |b|) : φ b ≤ φ a := by
  rw [φ_eq, φ_eq]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have := sq_le_sq.2 h
  linarith

lemma φ_int (m : Measure ℝ) [IsFiniteMeasure m] (c : ℝ) : Integrable (fun b => φ (c - b)) m :=
  Integrable.of_bound (φ_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable (φ 0)
    (ae_of_all _ fun b => by rw [Real.norm_of_nonneg (φ_pos _).le]; exact φ_le _)

def I (c : ℝ) (m : Measure ℝ) : ℝ := ∫ b, φ (c - b) ∂m

lemma I_pos (m : Measure ℝ) [IsProbabilityMeasure m] (c : ℝ) : 0 < I c m := by
  refine (integral_pos_iff_support_of_nonneg (fun b => (φ_pos _).le) (φ_int m c)).2 ?_
  have : Function.support (fun b => φ (c - b)) = univ := by
    ext b; simp [(φ_pos (c - b)).ne']
  simp [this]

/- The likelihood of one coordinate: responses -3 and 3. -/
def A (m : Measure ℝ) : ℝ := I (-3) m * I 3 m

lemma A_pos (m : Measure ℝ) [IsProbabilityMeasure m] : 0 < A m := mul_pos (I_pos m _) (I_pos m _)

/- Clamping to [-3,3] does not decrease the likelihood. -/
def clamp (b : ℝ) : ℝ := max (-3) (min b 3)

lemma clamp_cont : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)

lemma clamp_mem (b : ℝ) : clamp b ∈ Icc (-5 : ℝ) 5 := by
  have h1 : -3 ≤ clamp b := le_max_left _ _
  have h2 : clamp b ≤ 3 := max_le (by norm_num) (min_le_right _ _)
  exact ⟨by linarith, by linarith⟩

lemma abs_clamp {c : ℝ} (hc : c = -3 ∨ c = 3) (b : ℝ) : |c - clamp b| ≤ |c - b| := by
  unfold clamp
  rcases le_total b (-3) with h | h
  · rw [min_eq_left (by linarith), max_eq_left h]
    rcases hc with rfl | rfl
    · simp
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  rcases le_total b 3 with h' | h'
  · rw [min_eq_left h', max_eq_right h]
  · rw [min_eq_right h', max_eq_right (by norm_num : (-3 : ℝ) ≤ 3)]
    rcases hc with rfl | rfl
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · simp

lemma I_clamp (m : Measure ℝ) [IsProbabilityMeasure m] {c : ℝ} (hc : c = -3 ∨ c = 3) :
    I c m ≤ I c (m.map clamp) := by
  have : IsProbabilityMeasure (m.map clamp) :=
    inferInstance
  have e : I c (m.map clamp) = ∫ b, φ (c - clamp b) ∂m :=
    integral_map clamp_cont.aemeasurable (φ_int _ c).aestronglyMeasurable
  rw [e]
  refine integral_mono (φ_int m c) ?_ fun b => φ_mono (abs_clamp hc b)
  exact Integrable.of_bound
    (φ_cont.comp (continuous_const.sub clamp_cont)).aestronglyMeasurable (φ 0)
    (ae_of_all _ fun b => by rw [Real.norm_of_nonneg (φ_pos _).le]; exact φ_le _)

/- There is a probability measure on [-5,5] that maximises A among all probability measures on
the line. -/
lemma exists_max : ∃ m : Measure ℝ, IsProbabilityMeasure m ∧ m (Icc (-5) 5)ᶜ = 0 ∧
    ∀ m' : Measure ℝ, IsProbabilityMeasure m' → A m' ≤ A m := by
  let T := Icc (-5 : ℝ) 5
  have : CompactSpace T := isCompact_iff_compactSpace.1 isCompact_Icc
  have : Nonempty T := ⟨⟨0, by norm_num, by norm_num⟩⟩
  have : Nonempty (ProbabilityMeasure T) :=
    ⟨⟨Measure.dirac (Classical.arbitrary T), inferInstance⟩⟩
  let f : ℝ → BoundedContinuousFunction T ℝ := fun c =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun b => φ (c - b.1), φ_cont.comp (continuous_const.sub continuous_subtype_val)⟩
  let F : ProbabilityMeasure T → ℝ := fun ν =>
    (∫ b, f (-3) b ∂(ν : Measure T)) * ∫ b, f 3 b ∂(ν : Measure T)
  have Fc : Continuous F :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (f (-3))).mul
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (f 3))
  obtain ⟨ν, -, hν⟩ := isCompact_univ.exists_isMaxOn univ_nonempty Fc.continuousOn
  have push : ∀ ρ : Measure T, A (ρ.map Subtype.val) =
      (∫ b, f (-3) b ∂ρ) * ∫ b, f 3 b ∂ρ := by
    intro ρ
    have e : ∀ c, I c (ρ.map Subtype.val) = ∫ b, f c b ∂ρ := fun c =>
      integral_map measurable_subtype_coe.aemeasurable
        (φ_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    rw [A, e, e]
  have mT : MeasurableSet T := measurableSet_Icc
  refine ⟨(ν : Measure T).map Subtype.val,
    inferInstance, ?_, fun m' hm' => ?_⟩
  · rw [Measure.map_apply measurable_subtype_coe mT.compl]
    have : Subtype.val ⁻¹' Tᶜ = (∅ : Set T) := by
      ext b; simp
    rw [this, measure_empty]
  · set m2 := m'.map clamp with hm2
    have : IsProbabilityMeasure m2 := inferInstance
    have step1 : A m' ≤ A m2 :=
      mul_le_mul (I_clamp m' (Or.inl rfl)) (I_clamp m' (Or.inr rfl)) (I_pos m' _).le
        (I_pos m2 _).le
    -- m2 lives on T
    have supp : ∀ᵐ b ∂m2, b ∈ T :=
      (ae_map_iff clamp_cont.aemeasurable mT).2 (ae_of_all _ clamp_mem)
    have emb : MeasurableEmbedding (Subtype.val : T → ℝ) := MeasurableEmbedding.subtype_coe mT
    set ρ := m2.comap (Subtype.val : T → ℝ) with hρ
    have back : ρ.map Subtype.val = m2 := by
      rw [hρ, emb.map_comap, Subtype.range_coe]
      exact Measure.restrict_eq_self_of_ae_mem supp
    have : IsProbabilityMeasure ρ := by
      refine ⟨?_⟩
      have : (ρ.map Subtype.val) univ = 1 := by rw [back]; exact measure_univ
      rwa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ] at this
    have step2 : F ⟨ρ, inferInstance⟩ ≤ F ν := hν (mem_univ _)
    calc A m' ≤ A m2 := step1
      _ = A (ρ.map Subtype.val) := by rw [back]
      _ = F ⟨ρ, inferInstance⟩ := push ρ
      _ ≤ F ν := step2
      _ = A ((ν : Measure T).map Subtype.val) := (push _).symm

/- A maximiser is not a point mass: (δ_3 + δ_{-3})/2 does better than any point. -/
lemma not_dirac (m : Measure ℝ) (hmax : ∀ m' : Measure ℝ, IsProbabilityMeasure m' → A m' ≤ A m)
    (t : ℝ) : m ≠ Measure.dirac t := by
  intro h
  set m2 : Measure ℝ := (2 : ENNReal)⁻¹ • Measure.dirac 3 + (2 : ENNReal)⁻¹ • Measure.dirac (-3)
    with hm2
  have p2 : IsProbabilityMeasure m2 := by
    refine ⟨?_⟩
    simp [hm2, ENNReal.inv_two_add_inv_two]
  have I2 : ∀ c, I c m2 = (φ (c - 3) + φ (c - -3)) / 2 := by
    intro c
    have i : ∀ a : ℝ, Integrable (fun b => φ (c - b)) ((2 : ENNReal)⁻¹ • Measure.dirac a) :=
      fun a => (φ_int _ c).smul_measure (by simp)
    rw [I, hm2, integral_add_measure (i _) (i _), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul,
      smul_eq_mul]
    ring
  have le := hmax m2 p2
  have Ad : A m = φ (-3 - t) * φ (3 - t) := by
    rw [h, A, I, I, integral_dirac, integral_dirac]
  have big : φ 0 * φ 0 / 4 ≤ A m2 := by
    have a : φ 0 / 2 ≤ I (-3) m2 := by
      rw [I2, show (-3 : ℝ) - -3 = 0 by ring]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (φ_pos _).le) zero_le_two
    have b : φ 0 / 2 ≤ I 3 m2 := by
      rw [I2, sub_self]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (φ_pos _).le) zero_le_two
    have := mul_le_mul a b (by have := φ_pos 0; positivity) (I_pos m2 _).le
    unfold A
    linarith
  have small : φ (-3 - t) * φ (3 - t) ≤ φ 0 * φ 0 * Real.exp (-9) := by
    rw [φ_eq, φ_eq, φ_eq]
    set k := (Real.sqrt (2 * Real.pi))⁻¹
    have e0 : Real.exp (-(0:ℝ) ^ 2 / 2) = 1 := by norm_num
    rw [e0, mul_one, mul_mul_mul_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_self_nonneg k)
    have := sq_nonneg t
    nlinarith
  have e9 : Real.exp (-9) < 1 / 4 := by
    have h1 : (10 : ℝ) ≤ Real.exp 9 := by
      have := Real.add_one_le_exp (9 : ℝ)
      linarith
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) (by linarith)
  have pos : 0 < φ 0 * φ 0 := mul_pos (φ_pos 0) (φ_pos 0)
  have := mul_lt_mul_of_pos_left e9 pos
  linarith

/-! ### The likelihood depends only on the marginals -/

lemma dens_fst (G : Measure (ℝ × ℝ)) (c : ℝ) : dens (1, 0) c G = I c (G.map Prod.fst) := by
  rw [I, integral_map measurable_fst.aemeasurable (φ_sub_cont c).aestronglyMeasurable]
  simp [dens]

lemma dens_snd (G : Measure (ℝ × ℝ)) (c : ℝ) : dens (0, 1) c G = I c (G.map Prod.snd) := by
  rw [I, integral_map measurable_snd.aemeasurable (φ_sub_cont c).aestronglyMeasurable]
  simp [dens]

lemma loglik_marginals (G : Measure (ℝ × ℝ)) [IsProbabilityMeasure G] :
    loglik X4 y4 G = Real.log (A (G.map Prod.fst)) + Real.log (A (G.map Prod.snd)) := by
  have : IsProbabilityMeasure (G.map Prod.fst) :=
    inferInstance
  have : IsProbabilityMeasure (G.map Prod.snd) :=
    inferInstance
  rw [A, A, Real.log_mul (I_pos _ _).ne' (I_pos _ _).ne', Real.log_mul (I_pos _ _).ne'
    (I_pos _ _).ne', loglik, Fin.sum_univ_four]
  simp only [X4, y4, Matrix.cons_val, dens_fst, dens_snd]
  ring

/-! ## Non-uniqueness -/

/- Two different maximisers, on the square [-5,5]² and also among all probability measures on the
plane (K = ℝ²). -/
theorem two_maximisers : ∃ G₁ G₂ : Measure (ℝ × ℝ), G₁ ≠ G₂ ∧
    IsNPMLE X4 y4 square G₁ ∧ IsNPMLE X4 y4 square G₂ ∧
    IsNPMLE X4 y4 univ G₁ ∧ IsNPMLE X4 y4 univ G₂ := by
  obtain ⟨m, hm, supp, hmax⟩ := exists_max
  have dm : Measurable (fun t : ℝ => (t, t)) := measurable_id.prodMk measurable_id
  set G₁ := m.prod m with h1
  set G₂ := m.map (fun t => (t, t)) with h2
  have p1 : IsProbabilityMeasure G₁ := by rw [h1]; infer_instance
  have p2 : IsProbabilityMeasure G₂ := inferInstance
  have f1 : G₁.map Prod.fst = m := by rw [h1, Measure.map_fst_prod, measure_univ, one_smul]
  have s1 : G₁.map Prod.snd = m := by rw [h1, Measure.map_snd_prod, measure_univ, one_smul]
  have f2 : G₂.map Prod.fst = m := by
    rw [h2, Measure.map_map measurable_fst dm]; exact Measure.map_id
  have s2 : G₂.map Prod.snd = m := by
    rw [h2, Measure.map_map measurable_snd dm]; exact Measure.map_id
  have msq : MeasurableSet square := measurableSet_Icc.prod measurableSet_Icc
  have mI : ∀ᵐ t ∂m, t ∈ Icc (-5 : ℝ) 5 := mem_ae_iff.2 supp
  have supp1 : G₁ squareᶜ = 0 := by
    have a : ∀ᵐ p ∂G₁, p.1 ∈ Icc (-5 : ℝ) 5 := Measure.quasiMeasurePreserving_fst.ae mI
    have b : ∀ᵐ p ∂G₁, p.2 ∈ Icc (-5 : ℝ) 5 := Measure.quasiMeasurePreserving_snd.ae mI
    exact mem_ae_iff.1 (a.and b)
  have supp2 : G₂ squareᶜ = 0 :=
    mem_ae_iff.1 ((ae_map_iff dm.aemeasurable msq).2 (mI.mono fun t h => ⟨h, h⟩))
  have isMax : ∀ G : Measure (ℝ × ℝ), IsProbabilityMeasure G → G.map Prod.fst = m →
      G.map Prod.snd = m → ∀ H : Measure (ℝ × ℝ), IsProbabilityMeasure H →
      loglik X4 y4 H ≤ loglik X4 y4 G := by
    intro G _ hf hs H _
    have : IsProbabilityMeasure (H.map Prod.fst) :=
      inferInstance
    have : IsProbabilityMeasure (H.map Prod.snd) :=
      inferInstance
    rw [loglik_marginals, loglik_marginals, hf, hs]
    exact add_le_add (Real.log_le_log (A_pos _) (hmax _ inferInstance))
      (Real.log_le_log (A_pos _) (hmax _ inferInstance))
  have ne : G₁ ≠ G₂ := by
    intro h
    have diag : ∀ᵐ p ∂G₂, p.1 = p.2 :=
      (ae_map_iff dm.aemeasurable (measurableSet_eq_fun measurable_fst measurable_snd)).2
        (ae_of_all _ fun t => rfl)
    rw [← h, h1] at diag
    obtain ⟨x, hx⟩ := (Measure.ae_ae_of_ae_prod diag).exists
    refine not_dirac m hmax x ?_
    have : m.map id = m.map (fun _ => x) :=
      Measure.map_congr (hx.mono fun y hy => hy.symm)
    rwa [Measure.map_id, Measure.map_const, measure_univ, one_smul] at this
  have un : ∀ G : Measure (ℝ × ℝ), G (univ : Set (ℝ × ℝ))ᶜ = 0 := by simp
  exact ⟨G₁, G₂, ne,
    ⟨p1, supp1, fun H hH _ => isMax G₁ p1 f1 s1 H hH⟩,
    ⟨p2, supp2, fun H hH _ => isMax G₂ p2 f2 s2 H hH⟩,
    ⟨p1, un _, fun H hH _ => isMax G₁ p1 f1 s1 H hH⟩,
    ⟨p2, un _, fun H hH _ => isMax G₂ p2 f2 s2 H hH⟩⟩

/- Full column rank does not give uniqueness, neither on a compact K nor on the plane. -/
theorem full_rank_not_unique (K : Set (ℝ × ℝ)) (hK : K = square ∨ K = univ) :
    ¬ ∀ (n : ℕ) (x : Fin n → ℝ × ℝ) (y : Fin n → ℝ), FullColumnRank x →
      ∀ G G', IsNPMLE x y K G → IsNPMLE x y K G' → G = G' := by
  intro h
  obtain ⟨G₁, G₂, ne, a, b, c, d⟩ := two_maximisers
  rcases hK with rfl | rfl
  · exact ne (h 4 X4 y4 fullRank G₁ G₂ a b)
  · exact ne (h 4 X4 y4 fullRank G₁ G₂ c d)

/-! ## The same example with four pairwise distinct rows -/

def X4' : Fin 4 → ℝ × ℝ := ![(1, 0), (-1, 0), (0, 1), (0, -1)]
def y4' : Fin 4 → ℝ := ![3, 3, 3, 3]

lemma distinct_rows : Function.Injective X4' := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [X4', Prod.ext_iff] at h ⊢ <;> norm_num at h

lemma fullRank' : FullColumnRank X4' := by
  intro v h
  have h0 := h 0
  have h2 := h 2
  simp [X4'] at h0 h2
  exact Prod.ext h0 h2

lemma φ_neg (z : ℝ) : φ (-z) = φ z := by rw [φ_eq, φ_eq, neg_sq]

/- φ(3 - (-b)) = φ(-3 - b): a row -x with response 3 is the row x with response -3. -/
lemma dens_neg (x : ℝ × ℝ) (y : ℝ) (G : Measure (ℝ × ℝ)) : dens (-x) y G = dens x (-y) G := by
  unfold dens
  congr 1
  funext β
  rw [← φ_neg]
  congr 1
  rw [Prod.fst_neg, Prod.snd_neg]
  ring

/- The two designs give every mixing distribution the same log likelihood. -/
theorem loglik_eq (G : Measure (ℝ × ℝ)) : loglik X4' y4' G = loglik X4 y4 G := by
  have a : dens (-1, 0) 3 G = dens (1, 0) (-3) G := by
    rw [← dens_neg]; congr 1
  have b : dens (0, -1) 3 G = dens (0, 1) (-3) G := by
    rw [← dens_neg]; congr 1
  simp only [loglik, Fin.sum_univ_four, X4, y4, X4', y4', Matrix.cons_val, a, b]
  ring

lemma isNPMLE_iff (K : Set (ℝ × ℝ)) (G : Measure (ℝ × ℝ)) :
    IsNPMLE X4' y4' K G ↔ IsNPMLE X4 y4 K G := by
  constructor
  · intro h
    exact ⟨h.prob, h.supp, fun H p s => by simpa only [loglik_eq] using h.max H p s⟩
  · intro h
    exact ⟨h.prob, h.supp, fun H p s => by simpa only [loglik_eq] using h.max H p s⟩

theorem two_maximisers_distinct_rows : ∃ G₁ G₂ : Measure (ℝ × ℝ), G₁ ≠ G₂ ∧
    IsNPMLE X4' y4' square G₁ ∧ IsNPMLE X4' y4' square G₂ ∧
    IsNPMLE X4' y4' univ G₁ ∧ IsNPMLE X4' y4' univ G₂ := by
  simpa only [isNPMLE_iff] using two_maximisers

/- Full column rank and pairwise distinct rows do not give uniqueness. -/
theorem full_rank_distinct_rows_not_unique (K : Set (ℝ × ℝ)) (hK : K = square ∨ K = univ) :
    ¬ ∀ (n : ℕ) (x : Fin n → ℝ × ℝ) (y : Fin n → ℝ), Function.Injective x → FullColumnRank x →
      ∀ G G', IsNPMLE x y K G → IsNPMLE x y K G' → G = G' := by
  intro h
  obtain ⟨G₁, G₂, ne, a, b, c, d⟩ := two_maximisers_distinct_rows
  rcases hK with rfl | rfl
  · exact ne (h 4 X4' y4' distinct_rows fullRank' G₁ G₂ a b)
  · exact ne (h 4 X4' y4' distinct_rows fullRank' G₁ G₂ c d)

end MIXREG

#print axioms MIXREG.fullRank
#print axioms MIXREG.two_maximisers
#print axioms MIXREG.full_rank_not_unique
#print axioms MIXREG.distinct_rows
#print axioms MIXREG.fullRank'
#print axioms MIXREG.loglik_eq
#print axioms MIXREG.two_maximisers_distinct_rows
#print axioms MIXREG.full_rank_distinct_rows_not_unique
