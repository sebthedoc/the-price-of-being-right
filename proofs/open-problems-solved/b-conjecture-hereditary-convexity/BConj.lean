import Mathlib

/-!
# Hereditary convexity: the Ball-body obstruction and the disproof of Question 15

Source definition: Cordero-Erausquin and Eskenazis, arXiv:2506.16941v1, Definition "curvature",
inequality (eq:x2); Question `q:ce`.
-/

noncomputable section

open MeasureTheory Filter Topology Real

namespace BConj

/-! ## Definitions -/

variable {n : ℕ}

abbrev Vec (n : ℕ) := Fin n → ℝ

/-- Euclidean scalar product. -/
def dot (a x : Vec n) : ℝ := ∑ i, a i * x i

/-- `i`-th partial derivative. -/
def pd (i : Fin n) (f : Vec n → ℝ) (x : Vec n) : ℝ := fderiv ℝ f x (Pi.single i 1)

/-- `L_μ ψ = Δψ - ⟨∇W, ∇ψ⟩`. -/
def Lop (W ψ : Vec n → ℝ) (x : Vec n) : ℝ := ∑ i, (pd i (pd i ψ) x - pd i W x * pd i ψ x)

/-- `‖Hess ψ‖²_HS + ⟨Hess W ∇ψ, ∇ψ⟩`. -/
def gam (W ψ : Vec n → ℝ) (x : Vec n) : ℝ :=
  (∑ i, ∑ j, (pd i (pd j ψ) x) ^ 2) + ∑ i, ∑ j, pd i (pd j W) x * pd i ψ x * pd j ψ x

/-- `|x|²/2`. -/
def halfSq (x : Vec n) : ℝ := (∑ i, x i ^ 2) / 2

/-- The probability measure with density proportional to `exp (-W)`. -/
def muW (W : Vec n → ℝ) : Measure (Vec n) :=
  volume.withDensity fun x => ENNReal.ofReal (rexp (-W x) / ∫ y, rexp (-W y))

/-- Log-concave nonnegative function. -/
def LogConcaveFn (g : Vec n → ℝ) : Prop :=
  (∀ x, 0 ≤ g x) ∧ ∀ x y : Vec n, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    g x ^ a * g y ^ b ≤ g (a • x + b • y)

/-- The measure `ν` with `dν = ρ dμ`. -/
def nuOf (W ρ : Vec n → ℝ) : Measure (Vec n) :=
  (muW W).withDensity fun x => ENNReal.ofReal (ρ x)

/-- `ρ` is the density, with respect to `μ`, of an even probability measure that is log-concave
with respect to `μ`. -/
structure Admissible (W ρ : Vec n → ℝ) : Prop where
  meas : Measurable ρ
  logConcave : LogConcaveFn ρ
  even : ∀ x, ρ (-x) = ρ x
  prob : IsProbabilityMeasure (nuOf W ρ)

/-- The inequality (eq:x2) for one `ν` and one `ψ`. The left side of (eq:x2) is `+∞` when
`gam W ψ` is not `ν`-integrable (it is nonnegative for convex `W`), so nothing is asked then.
Division by zero is zero, as in the source's convention for a vanishing denominator. -/
def Ineq (W ψ : Vec n → ℝ) (ν : Measure (Vec n)) : Prop :=
  Integrable (gam W ψ) ν →
    (∫ x, Lop W ψ x ∂ν) ^ 2 / (∫ x, Lop W halfSq x ∂ν) ≤ ∫ x, gam W ψ x ∂ν

/-- (eq:x2) for the measure `dν = ρ dμ` and all even smooth `ψ` with `L_μ ψ ∈ L²(ν)`. -/
def HoldsFor (W ρ : Vec n → ℝ) : Prop :=
  ∀ ψ : Vec n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → (∀ x, ψ (-x) = ψ x) →
    MemLp (Lop W ψ) 2 (nuOf W ρ) → Ineq W ψ (nuOf W ρ)

/-- Hereditary convexity of the measure with density proportional to `exp (-W)`. -/
def HereditarilyConvex (W : Vec n → ℝ) : Prop := ∀ ρ, Admissible W ρ → HoldsFor W ρ

/-- The weaker property: only smooth, everywhere positive densities `dν/dμ`. -/
def HereditarilyConvexSmooth (W : Vec n → ℝ) : Prop :=
  ∀ ρ, Admissible W ρ → ContDiff ℝ (⊤ : ℕ∞) ρ → (∀ x, 0 < ρ x) → HoldsFor W ρ

/-- An origin-centred (solid) ellipsoid. -/
def ellipsoid (N : Vec n ≃ₗ[ℝ] Vec n) : Set (Vec n) := {x | ∑ i, (N x i) ^ 2 ≤ 1}

/-- The weaker property: only `ν = μ` conditioned on an origin-centred ellipsoid. -/
def HereditarilyConvexEllipsoids (W : Vec n → ℝ) : Prop :=
  ∀ N : Vec n ≃ₗ[ℝ] Vec n,
    HoldsFor W ((ellipsoid N).indicator fun _ => ((muW W).real (ellipsoid N))⁻¹)

/-- `Z(u) = ∫ exp (-W (t u)) dt`. -/
def Zfun (W : Vec n → ℝ) (u : Vec n) : ℝ := ∫ t : ℝ, rexp (-W (t • u))

/-- Ball's 1-body of `exp (-W)`. -/
def K1 (W : Vec n → ℝ) : Set (Vec n) :=
  {x | 1 ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (rexp (-W (t • x)))}

/-- The standing hypotheses of Theorem 1. -/
structure GoodPotential (W : Vec n → ℝ) : Prop where
  smooth : ContDiff ℝ 2 W
  convex : ConvexOn ℝ Set.univ W
  even : ∀ x, W (-x) = W x
  integrable : Integrable fun x => rexp (-W x)
  growth : ∃ C : ℝ, ∃ k : ℕ, ∀ x i,
    |pd i W x| ≤ C * (1 + ‖x‖) ^ k ∧ ∀ j, |pd i (pd j W) x| ≤ C * (1 + ‖x‖) ^ k

/-! ## Polynomially bounded functions -/

def PolyBdd (F : Vec n → ℝ) : Prop := ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ x, |F x| ≤ C * (1 + ‖x‖) ^ k

lemma PolyBdd.const (c : ℝ) : PolyBdd (fun _ : Vec n => c) :=
  ⟨|c|, 0, abs_nonneg _, fun _ => by simp⟩

lemma PolyBdd.add {F G : Vec n → ℝ} (hF : PolyBdd F) (hG : PolyBdd G) :
    PolyBdd (fun x => F x + G x) := by
  obtain ⟨C, k, hC, h⟩ := hF
  obtain ⟨D, l, hD, h'⟩ := hG
  refine ⟨C + D, k + l, add_nonneg hC hD, fun x => ?_⟩
  have h1 : (1:ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  calc |F x + G x| ≤ |F x| + |G x| := abs_add_le _ _
    _ ≤ C * (1 + ‖x‖) ^ (k + l) + D * (1 + ‖x‖) ^ (k + l) := by
        refine add_le_add ((h x).trans ?_) ((h' x).trans ?_)
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) hC
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) hD
    _ = (C + D) * (1 + ‖x‖) ^ (k + l) := by ring

lemma PolyBdd.mul {F G : Vec n → ℝ} (hF : PolyBdd F) (hG : PolyBdd G) :
    PolyBdd (fun x => F x * G x) := by
  obtain ⟨C, k, hC, h⟩ := hF
  obtain ⟨D, l, hD, h'⟩ := hG
  refine ⟨C * D, k + l, mul_nonneg hC hD, fun x => ?_⟩
  rw [abs_mul, pow_add]
  calc |F x| * |G x| ≤ (C * (1 + ‖x‖) ^ k) * (D * (1 + ‖x‖) ^ l) :=
        mul_le_mul (h x) (h' x) (abs_nonneg _) ((abs_nonneg _).trans (h x))
    _ = C * D * ((1 + ‖x‖) ^ k * (1 + ‖x‖) ^ l) := by ring

lemma PolyBdd.sub {F G : Vec n → ℝ} (hF : PolyBdd F) (hG : PolyBdd G) :
    PolyBdd (fun x => F x - G x) := by
  have := hF.add ((PolyBdd.const (-1)).mul hG)
  simpa [sub_eq_add_neg] using this

lemma PolyBdd.sum {ι : Type*} (s : Finset ι) {F : ι → Vec n → ℝ} (h : ∀ i ∈ s, PolyBdd (F i)) :
    PolyBdd (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using PolyBdd.const (n := n) 0
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self _ _)).add
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma PolyBdd.coord (i : Fin n) : PolyBdd (fun x : Vec n => x i) := by
  refine ⟨1, 1, zero_le_one, fun x => ?_⟩
  have := norm_le_pi_norm x i
  rw [Real.norm_eq_abs] at this
  simp; linarith

lemma PolyBdd.dot (a : Vec n) : PolyBdd (BConj.dot a) :=
  PolyBdd.sum _ fun i _ => (PolyBdd.const (a i)).mul (PolyBdd.coord i)

/-! ## Calculus of partial derivatives -/

lemma dot_add_single (a x : Vec n) (i : Fin n) (s : ℝ) :
    dot a (x + s • Pi.single i 1) = dot a x + s * a i := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

lemma dot_smul_right (a x : Vec n) (t : ℝ) : dot a (t • x) = t * dot a x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma contDiff_dot (a : Vec n) {m : WithTop ℕ∞} : ContDiff ℝ m (dot a) := by
  unfold dot; fun_prop

lemma pd_eq_of_line {f : Vec n → ℝ} {x : Vec n} {i : Fin n} {d : ℝ}
    (hf : DifferentiableAt ℝ f x) (h : HasDerivAt (fun s : ℝ => f (x + s • Pi.single i 1)) d 0) :
    pd i f x = d := by
  have h2 : HasDerivAt (fun s : ℝ => x + s • (Pi.single i 1 : Vec n)) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (Pi.single i 1 : Vec n)).const_add x
  have h3 : HasFDerivAt f (fderiv ℝ f x) (x + (0:ℝ) • (Pi.single i 1 : Vec n)) := by
    simpa using hf.hasFDerivAt
  exact (h3.comp_hasDerivAt 0 h2).unique h

lemma fderiv_apply_eq_sum (f : Vec n → ℝ) (x v : Vec n) :
    fderiv ℝ f x v = ∑ i, v i * pd i f x := by
  have hv : v = ∑ i, v i • (Pi.single i 1 : Vec n) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Pi.single_smul]; simp
  conv_lhs => rw [hv]
  simp [pd, map_sum, map_smul]

lemma contDiff_pd {f : Vec n → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin n) : ContDiff ℝ 1 (pd i f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma continuous_pd {f : Vec n → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin n) : Continuous (pd i f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-! ## Linear lower bound from convexity and integrability -/

lemma linear_lower_bound {W : Vec n → ℝ} (hc : Continuous W) (hconv : ConvexOn ℝ Set.univ W)
    (heven : ∀ x, W (-x) = W x) (hint : Integrable fun x => rexp (-W x)) :
    ∃ a b : ℝ, 0 < a ∧ ∀ x, a * ‖x‖ - b ≤ W x := by
  have hmin : ∀ x, W 0 ≤ W x := by
    intro x
    have := hconv.2 (Set.mem_univ x) (Set.mem_univ (-x))
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have h0 : (1/2 : ℝ) • x + (1/2 : ℝ) • (-x) = 0 := by module
    rw [h0, heven] at this
    simp only [smul_eq_mul] at this
    linarith
  -- some sphere lies above `W 0 + 1`
  have key : ∃ R : ℝ, 0 < R ∧ ∀ x : Vec n, ‖x‖ = R → W 0 + 1 ≤ W x := by
    by_contra h
    push Not at h
    have hx : ∀ j : ℕ, ∃ x : Vec n, ‖x‖ = 2 * ((j:ℝ) + 1) ∧ W x < W 0 + 1 :=
      fun j => h _ (by positivity)
    choose X hXn hXW using hx
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec n) 1).bddAbove_image hc.continuousOn
    set C := (M + (W 0 + 1)) / 2 with hC
    let B : ℕ → Set (Vec n) := fun j => Metric.ball ((1/2 : ℝ) • X j) (1/2)
    have hBW : ∀ j, ∀ y ∈ B j, W y ≤ C := by
      intro j y hy
      set z : Vec n := (2:ℝ) • (y - (1/2 : ℝ) • X j) with hz
      have hzn : z ∈ Metric.closedBall (0 : Vec n) 1 := by
        rw [mem_closedBall_zero_iff, hz, norm_smul]
        have : ‖y - (1/2 : ℝ) • X j‖ < 1/2 := by
          simpa [B, Metric.mem_ball, dist_eq_norm] using hy
        rw [Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        linarith
      have hyz : y = (1/2 : ℝ) • z + (1/2 : ℝ) • X j := by rw [hz]; module
      have := hconv.2 (Set.mem_univ z) (Set.mem_univ (X j))
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      rw [← hyz] at this
      simp only [smul_eq_mul] at this
      have h1 : W z ≤ M := hM ⟨z, hzn, rfl⟩
      have h2 := (hXW j).le
      rw [hC]; linarith
    have hdisj : Pairwise (Function.onFun Disjoint B) := by
      intro i j hij
      apply Metric.ball_disjoint_ball
      have hn : ∀ k, ‖(1/2 : ℝ) • X k‖ = (k:ℝ) + 1 := by
        intro k
        rw [norm_smul, hXn, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]; ring
      have h1 := abs_norm_sub_norm_le ((1/2 : ℝ) • X i) ((1/2 : ℝ) • X j)
      rw [hn, hn, ← dist_eq_norm] at h1
      have h2 : (1:ℝ) ≤ |((i:ℝ) + 1) - ((j:ℝ) + 1)| := by
        rcases lt_or_gt_of_ne hij with h | h
        · have : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        · have : (j:ℝ) + 1 ≤ i := by exact_mod_cast h
          rw [abs_of_nonneg (by linarith)]; linarith
      linarith
    set f : Vec n → ENNReal := fun x => ENNReal.ofReal (rexp (-W x)) with hf
    have hfin : ∫⁻ x, f x ≠ ⊤ := by
      have := hint.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (exp_pos _).le)] at this
      exact this.ne
    have hvol : ∀ j, volume (B j) = volume (Metric.ball (0 : Vec n) (1/2)) := by
      intro j; exact Measure.addHaar_ball_center volume _ _
    have hge : ∑' _ : ℕ, ENNReal.ofReal (rexp (-C)) * volume (Metric.ball (0 : Vec n) (1/2))
        ≤ ∫⁻ x, f x := by
      calc ∑' _ : ℕ, ENNReal.ofReal (rexp (-C)) * volume (Metric.ball (0 : Vec n) (1/2))
          ≤ ∑' j, ∫⁻ x in B j, f x := by
            refine ENNReal.summable.tsum_le_tsum (fun j => ?_) ENNReal.summable
            rw [← hvol j, ← setLIntegral_const]
            refine setLIntegral_mono' measurableSet_ball fun x hx => ?_
            exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (neg_le_neg (hBW j x hx)))
        _ = ∫⁻ x in ⋃ j, B j, f x := (lintegral_iUnion (fun _ => measurableSet_ball) hdisj _).symm
        _ ≤ ∫⁻ x, f x := setLIntegral_le_lintegral _ _
    rw [ENNReal.tsum_const_eq_top_of_ne_zero] at hge
    · exact hfin (top_le_iff.1 hge)
    · refine mul_ne_zero ?_ (Metric.measure_ball_pos volume _ (by norm_num)).ne'
      simpa using exp_pos _
  obtain ⟨R, hR, hS⟩ := key
  refine ⟨1 / R, 1 - W 0, by positivity, fun x => ?_⟩
  rcases le_or_gt ‖x‖ R with h | h
  · have : 1 / R * ‖x‖ ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one hR]; exact h
    have := hmin x
    linarith
  · have hx0 : 0 < ‖x‖ := hR.trans h
    set l := R / ‖x‖ with hl
    have hl0 : 0 < l := by positivity
    have hl1 : l ≤ 1 := by rw [hl, div_le_one hx0]; exact h.le
    have hn : ‖l • x‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg hl0.le, hl]; field_simp
    have h1 := hS _ hn
    have h2 := hconv.2 (Set.mem_univ x) (Set.mem_univ 0) hl0.le
      (sub_nonneg.2 hl1) (add_sub_cancel l 1)
    simp only [smul_zero, add_zero, smul_eq_mul] at h2
    have h3 : 1 ≤ l * (W x - W 0) := by nlinarith
    have h4 : 1 / l ≤ W x - W 0 := by
      rw [div_le_iff₀ hl0]; linarith
    have h5 : 1 / l = 1 / R * ‖x‖ := by rw [hl]; field_simp
    linarith

/-! ## One-dimensional integrability -/

lemma integrable_poly_exp (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable fun t : ℝ => (1 + |t|) ^ k * rexp (-a * |t|) := by
  have hbase : Integrable fun t : ℝ => rexp (-(a/2) * |t|) := by
    have h1 : IntegrableOn (fun t : ℝ => rexp (-(a/2) * |t|)) (Set.Ioi 0) := by
      refine (integrableOn_exp_mul_Ioi (a := -(a/2)) (by linarith) 0).congr_fun
        (fun t ht => ?_) measurableSet_Ioi
      simp only [abs_of_pos (Set.mem_Ioi.1 ht)]
    have h2 : IntegrableOn (fun t : ℝ => rexp (-(a/2) * |t|)) (Set.Iic 0) := by
      refine (integrableOn_exp_mul_Iic (a := a/2) (by linarith) 0).congr_fun
        (fun t ht => ?_) measurableSet_Iic
      simp only [abs_of_nonpos (Set.mem_Iic.1 ht)]; ring_nf
    have := h2.union h1
    rwa [Set.Iic_union_Ioi, integrableOn_univ] at this
  refine (hbase.const_mul ((k.factorial : ℝ) * (2/a) ^ k * rexp (a/2))).mono'
    (by fun_prop) (ae_of_all _ fun t => ?_)
  have h0 : (0:ℝ) ≤ 1 + |t| := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg h0 _) (exp_pos _).le)]
  have h1 := Real.pow_div_factorial_le_exp (x := a/2 * (1 + |t|)) (by positivity) k
  have h2 : (1 + |t|) ^ k ≤ (k.factorial : ℝ) * (2/a) ^ k * rexp (a/2 * (1 + |t|)) := by
    have h3 : (a/2 * (1 + |t|)) ^ k ≤ rexp (a/2 * (1 + |t|)) * (k.factorial : ℝ) :=
      (div_le_iff₀ (by positivity)).1 h1
    have h4 : (1 + |t|) ^ k = (2/a) ^ k * (a/2 * (1 + |t|)) ^ k := by
      rw [← mul_pow]; congr 1; field_simp
    rw [h4]
    calc (2/a) ^ k * (a/2 * (1 + |t|)) ^ k
        ≤ (2/a) ^ k * (rexp (a/2 * (1 + |t|)) * (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  calc (1 + |t|) ^ k * rexp (-a * |t|)
      ≤ ((k.factorial : ℝ) * (2/a) ^ k * rexp (a/2 * (1 + |t|))) * rexp (-a * |t|) :=
        mul_le_mul_of_nonneg_right h2 (exp_pos _).le
    _ = (k.factorial : ℝ) * (2/a) ^ k * rexp (a/2) * rexp (-(a/2) * |t|) := by
        rw [mul_assoc, mul_assoc ((k.factorial : ℝ) * (2/a) ^ k), ← exp_add, ← exp_add]
        congr 2; ring

/-! ## Integrals along a line -/

lemma abs_le_one_of_unit {u : Vec n} (hu : dot u u = 1) (i : Fin n) : |u i| ≤ 1 := by
  have : u i * u i ≤ ∑ j, u j * u j :=
    Finset.single_le_sum (f := fun j => u j * u j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [show (∑ j, u j * u j) = 1 from hu] at this
  exact abs_le_one_iff_mul_self_le_one.2 this

lemma norm_le_one_of_unit {u : Vec n} (hu : dot u u = 1) : ‖u‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => abs_le_one_of_unit hu i

lemma abs_dot_le {u x : Vec n} (hu : dot u u = 1) : |dot u x| ≤ n * ‖x‖ := by
  calc |dot u x| ≤ ∑ i, |u i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ‖x‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        have h1 := norm_le_pi_norm x i
        rw [Real.norm_eq_abs] at h1
        calc |u i| * |x i| ≤ 1 * ‖x‖ :=
              mul_le_mul (abs_le_one_of_unit hu i) h1 (abs_nonneg _) zero_le_one
          _ = ‖x‖ := one_mul _
    _ = n * ‖x‖ := by simp

lemma line_bound {W : Vec n → ℝ} {a b : ℝ} (ha : 0 < a) (hlow : ∀ x, a * ‖x‖ - b ≤ W x)
    (hn : 0 < n) {u x : Vec n} (hu : dot u u = 1) : a / n * |dot u x| - b ≤ W x := by
  have h1 := abs_dot_le (x := x) hu
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h2 : a / n * |dot u x| ≤ a * ‖x‖ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn']
    calc a * |dot u x| ≤ a * (n * ‖x‖) := mul_le_mul_of_nonneg_left h1 ha.le
      _ = a * ‖x‖ * n := by ring
  linarith [hlow x]

lemma integrable_line {W : Vec n → ℝ} (hW : Continuous W) {a b : ℝ} (ha : 0 < a)
    (hlow : ∀ x, a * ‖x‖ - b ≤ W x) (hn : 0 < n) {u : Vec n} (hu : dot u u = 1)
    {F : ℝ → ℝ} (hF : Continuous F) {C : ℝ} {k : ℕ} (hb : ∀ t, |F t| ≤ C * (1 + |t|) ^ k) :
    Integrable fun t : ℝ => F t * rexp (-W (t • u)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine ((integrable_poly_exp k (div_pos ha hn')).const_mul (C * rexp b)).mono'
    (by fun_prop) (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  have h1 := line_bound ha hlow hn (x := t • u) hu
  rw [dot_smul_right, hu, mul_one] at h1
  have h2 : rexp (-W (t • u)) ≤ rexp b * rexp (-(a/n) * |t|) := by
    rw [← exp_add]; apply exp_le_exp.2; linarith
  calc |F t| * rexp (-W (t • u)) ≤ (C * (1 + |t|) ^ k) * (rexp b * rexp (-(a/n) * |t|)) :=
        mul_le_mul (hb t) h2 (exp_pos _).le ((abs_nonneg _).trans (hb t))
    _ = _ := by ring

lemma polyBdd_line {F : Vec n → ℝ} (hF : PolyBdd F) {u : Vec n} (hu : dot u u = 1) :
    ∃ C : ℝ, ∃ k : ℕ, ∀ t : ℝ, |F (t • u)| ≤ C * (1 + |t|) ^ k := by
  obtain ⟨C, k, hC, h⟩ := hF
  refine ⟨C, k, fun t => (h _).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  refine pow_le_pow_left₀ (by positivity) ?_ k
  rw [norm_smul, Real.norm_eq_abs]
  have := mul_le_mul_of_nonneg_left (norm_le_one_of_unit hu) (abs_nonneg t)
  linarith

lemma integrable_line_vec {W : Vec n → ℝ} (hW : Continuous W) {a b : ℝ} (ha : 0 < a)
    (hlow : ∀ x, a * ‖x‖ - b ≤ W x) (hn : 0 < n) {u : Vec n} (hu : dot u u = 1)
    {F : Vec n → ℝ} (hFc : Continuous F) (hF : PolyBdd F) :
    Integrable fun t : ℝ => F (t • u) * rexp (-W (t • u)) := by
  obtain ⟨C, k, h⟩ := polyBdd_line hF hu
  exact integrable_line hW ha hlow hn hu (F := fun t => F (t • u)) (by fun_prop) h

lemma Zfun_pos {W : Vec n → ℝ} (hW : Continuous W) {a b : ℝ} (ha : 0 < a)
    (hlow : ∀ x, a * ‖x‖ - b ≤ W x) (hn : 0 < n) {u : Vec n} (hu : dot u u = 1) :
    0 < Zfun W u := by
  have hi : Integrable fun t : ℝ => rexp (-W (t • u)) := by
    simpa using integrable_line_vec hW ha hlow hn hu (F := fun _ => (1:ℝ)) continuous_const
      (PolyBdd.const 1)
  exact integral_exp_pos hi

/-! ## The concentration of measures onto a line -/

section Line

variable {m : ℕ}

/-- A linear isometry taking the first basis vector to `u` (identity or a reflection). -/
lemma exists_rotation (u : Vec (m+1)) (hu : dot u u = 1) :
    ∃ R : Vec (m+1) ≃ₗ[ℝ] Vec (m+1), (∀ x y, dot (R x) (R y) = dot x y) ∧
      R (Pi.single 0 1) = u := by
  set e : Vec (m+1) := Pi.single 0 1 with he
  set v : Vec (m+1) := e - u with hv
  clear_value v e
  have hsubr : ∀ a b c : Vec (m+1), dot a (b - c) = dot a b - dot a c := by
    intro a b c; simp [dot, mul_sub, Finset.sum_sub_distrib]
  have hde : ∀ a : Vec (m+1), dot a e = a 0 := by
    intro a
    have := dot_add_single a 0 0 1
    simpa [dot, he] using this
  have hcomm : ∀ a b : Vec (m+1), dot a b = dot b a := fun a b =>
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hsub : ∀ a b c : Vec (m+1), dot (a - b) c = dot a c - dot b c := by
    intro a b c; simp [dot, sub_mul, Finset.sum_sub_distrib]
  have hsmul : ∀ (s : ℝ) (a c : Vec (m+1)), dot (s • a) c = s * dot a c := by
    intro s a c
    rw [hcomm, dot_smul_right, hcomm]
  by_cases h0 : v = 0
  · refine ⟨LinearEquiv.refl ℝ _, fun _ _ => rfl, ?_⟩
    simpa [hv, sub_eq_zero] using h0
  have hvv : dot v v ≠ 0 := by
    intro h
    apply h0
    funext i
    have h' := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ Finset.univ) => mul_self_nonneg (v j))).1 h i (Finset.mem_univ i)
    exact mul_self_eq_zero.1 h'
  let f : Vec (m+1) →ₗ[ℝ] Vec (m+1) :=
    { toFun := fun x => x - (2 * dot v x / dot v v) • v
      map_add' := by
        intro x y
        have : dot v (x + y) = dot v x + dot v y := by
          simp [dot, mul_add, Finset.sum_add_distrib]
        rw [this]
        module
      map_smul' := by
        intro s x
        rw [dot_smul_right, RingHom.id_apply,
          show 2 * (s * dot v x) / dot v v = s * (2 * dot v x / dot v v) by ring,
          ← smul_smul, ← smul_sub] }
  have hf : ∀ x, f x = x - (2 * dot v x / dot v v) • v := fun _ => rfl
  have hdot : ∀ x y, dot (f x) (f y) = dot x y := by
    intro x y
    have expand : ∀ (s t : ℝ), dot (x - s • v) (y - t • v)
        = dot x y - t * dot v x - s * dot v y + s * t * dot v v := by
      intro s t
      simp only [dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hf, hf, expand]
    field_simp
    ring
  have hinv : ∀ x, f (f x) = x := by
    intro x
    have h1 : dot v (f x) = - dot v x := by
      rw [hf, hsubr, dot_smul_right]
      field_simp
      ring
    rw [hf (f x), h1, hf x]
    have : (2 * -dot v x / dot v v) = -(2 * dot v x / dot v v) := by ring
    rw [this]; module
  refine ⟨LinearEquiv.ofInvolutive f hinv, hdot, ?_⟩
  change f e = u
  have h1 : 2 * dot v e / dot v v = 1 := by
    rw [div_eq_one_iff_eq hvv]
    have hee : dot e e = 1 := by rw [hde]; simp [he]
    have hve : dot v e = 1 - u 0 := by rw [hde]; simp [hv, he]
    have hvu : dot v u = u 0 - 1 := by
      rw [hv, hsub, hu, hcomm, hde]
    have h2 : dot v v = dot v e - dot v u := by
      rw [← hsubr, ← hv]
    rw [h2, hve, hvu]; ring
  rw [hf, h1, one_smul, hv]; abel

/-- `(y₀, y') ↦ (y₀, δ y')`. -/
def dil (δ : ℝ) : Vec (m+1) →ₗ[ℝ] Vec (m+1) :=
  LinearMap.pi fun i => (if i = 0 then (1:ℝ) else δ) • LinearMap.proj i

lemma dil_apply (δ : ℝ) (y : Vec (m+1)) (i : Fin (m+1)) :
    dil δ y i = (if i = 0 then (1:ℝ) else δ) * y i := rfl

def dilEquiv (δ : ℝ) (hδ : δ ≠ 0) : Vec (m+1) ≃ₗ[ℝ] Vec (m+1) :=
  LinearEquiv.ofLinearMap (dil δ) (dil δ⁻¹)
    (by
      ext y i
      simp only [LinearMap.comp_apply, LinearMap.id_apply, dil_apply]
      split <;> simp [hδ])
    (by
      ext y i
      simp only [LinearMap.comp_apply, LinearMap.id_apply, dil_apply]
      split <;> simp [hδ])

lemma dot_dil (δ : ℝ) (y : Vec (m+1)) :
    dot (dil δ y) (dil δ y) = y 0 ^ 2 + δ ^ 2 * ∑ i : Fin m, y i.succ ^ 2 := by
  unfold dot
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  congr 1
  · simp [dil_apply, sq]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [dil_apply, Fin.succ_ne_zero]; ring

lemma norm_dil_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (y : Vec (m+1)) : ‖dil δ y‖ ≤ ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  rw [dil_apply, norm_mul]
  refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) (norm_le_pi_norm y i)
  split
  · simp
  · rw [Real.norm_of_nonneg h0]; exact h1

/-- A linear change of variables multiplies Lebesgue integrals by a positive constant. -/
lemma exists_cov {d : ℕ} (M : Vec d ≃ₗ[ℝ] Vec d) :
    ∃ c : ℝ, 0 < c ∧ ∀ g : Vec d → ℝ, ∫ x, g x = c * ∫ y, g (M y) := by
  have hdet : LinearMap.det (M : Vec d →ₗ[ℝ] Vec d) ≠ 0 := (LinearEquiv.isUnit_det' M).ne_zero
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (Vec d)) hdet
  set r : ℝ := |(LinearMap.det (M : Vec d →ₗ[ℝ] Vec d))⁻¹| with hr
  have hr0 : 0 < r := abs_pos.2 (inv_ne_zero hdet)
  refine ⟨r⁻¹, inv_pos.2 hr0, fun g => ?_⟩
  let e := M.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have h1 : ∫ x, g x ∂(Measure.map e volume) = ∫ y, g (e y) := integral_map_equiv e g
  have h2 : Measure.map e volume = ENNReal.ofReal r • volume := hmap
  rw [h2, integral_smul_measure, ENNReal.toReal_ofReal hr0.le, smul_eq_mul] at h1
  have h3 : (∫ y, g (e y)) = ∫ y, g (M y) := rfl
  rw [← h3, ← h1]
  field_simp

/-- Concentration lemma: integrals against `exp (-W) · k_j` concentrate on the line `ℝ u`. -/
lemma tendsto_line {W : Vec (m+1) → ℝ} (hW : Continuous W) {a b : ℝ} (ha : 0 < a)
    (hlow : ∀ x, a * ‖x‖ - b ≤ W x)
    {u : Vec (m+1)} (hu : dot u u = 1)
    (R : Vec (m+1) ≃ₗ[ℝ] Vec (m+1)) (hR : ∀ x y, dot (R x) (R y) = dot x y)
    (hRu : R (Pi.single 0 1) = u)
    (δ : ℕ → ℝ) (hδ0 : ∀ j, 0 < δ j) (hδ1 : ∀ j, δ j ≤ 1) (hδ : Tendsto δ atTop (𝓝 0))
    (k : ℕ → Vec (m+1) → ℝ) (hkm : ∀ j, Measurable (k j)) (hk0 : ∀ j x, 0 ≤ k j x)
    (h : Vec m → ℝ)
    (hkb : ∀ j y, k j (R (dil (δ j) y)) ≤ rexp (2 * m) * ∏ i : Fin m, rexp (-2 * |y i.succ|))
    (hklim : ∀ᵐ y : Vec (m+1), Tendsto (fun j => k j (R (dil (δ j) y))) atTop
      (𝓝 (h (fun i => y i.succ))))
    {F : Vec (m+1) → ℝ} (hFc : Continuous F) (hF : PolyBdd F) :
    (∀ j, Integrable fun y => F (R (dil (δ j) y)) *
        (rexp (-W (R (dil (δ j) y))) * k j (R (dil (δ j) y)))) ∧
    Tendsto (fun j => ∫ y, F (R (dil (δ j) y)) *
        (rexp (-W (R (dil (δ j) y))) * k j (R (dil (δ j) y)))) atTop
      (𝓝 ((∫ t : ℝ, F (t • u) * rexp (-W (t • u))) * ∫ z, h z)) := by
  obtain ⟨CF, p, hCF, hFb⟩ := hF
  obtain ⟨K, hK0, hK⟩ := (R.toContinuousLinearEquiv : Vec (m+1) →L[ℝ] Vec (m+1)).bound
  set a' : ℝ := a / ((m:ℝ) + 1) with ha'
  have ha'0 : 0 < a' := by positivity
  let g : Fin (m+1) → ℝ → ℝ := fun i t =>
    (1 + |t|) ^ p * rexp (-(if i = 0 then a' else 2) * |t|)
  have hg : ∀ i, Integrable (g i) := by
    intro i
    refine integrable_poly_exp p ?_
    split
    · exact ha'0
    · norm_num
  set A : ℝ := CF * (1 + K) ^ p * rexp b * rexp (2 * m) with hA
  have hbound : Integrable fun y : Vec (m+1) => A * ∏ i, g i (y i) :=
    (Integrable.fintype_prod (f := g) (μ := fun _ => volume) hg).const_mul A
  -- the pointwise bound
  have hdom : ∀ j y, ‖F (R (dil (δ j) y)) *
      (rexp (-W (R (dil (δ j) y))) * k j (R (dil (δ j) y)))‖ ≤ A * ∏ i, g i (y i) := by
    intro j y
    set x := R (dil (δ j) y) with hx
    have hux : dot u x = y 0 := by
      rw [← hRu, hx, hR]
      have h1 : dot (Pi.single 0 1) (dil (δ j) y) = dil (δ j) y 0 := by
        have := dot_add_single (dil (δ j) y) 0 0 1
        have hc : dot (Pi.single 0 1) (dil (δ j) y) = dot (dil (δ j) y) (Pi.single 0 1) :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hc]
        simpa [dot] using this
      rw [h1, dil_apply]; simp
    have hxn : ‖x‖ ≤ K * ‖y‖ := by
      refine (hK (dil (δ j) y)).trans ?_
      exact mul_le_mul_of_nonneg_left (norm_dil_le (hδ0 j).le (hδ1 j) y) hK0.le
    have hyprod : 1 + ‖y‖ ≤ ∏ i, (1 + |y i|) := by
      have h1 : ∀ i, |y i| ≤ (∏ i, (1 + |y i|)) - 1 := by
        intro i
        have hle : 1 + |y i| ≤ ∏ i, (1 + |y i|) := by
          rw [← Finset.mul_prod_erase Finset.univ (fun i => 1 + |y i|) (Finset.mem_univ i)]
          refine le_mul_of_one_le_right (by positivity) ?_
          exact Finset.prod_induction _ (fun r : ℝ => 1 ≤ r)
            (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
            (fun j _ => by linarith [abs_nonneg (y j)])
        linarith
      have h2 : ‖y‖ ≤ (∏ i, (1 + |y i|)) - 1 :=
        (pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _) (h1 0))).2 fun i => h1 i
      linarith
    have hF1 : |F x| ≤ CF * (1 + K) ^ p * ∏ i, (1 + |y i|) ^ p := by
      have h1 : 1 + ‖x‖ ≤ (1 + K) * ∏ i, (1 + |y i|) := by
        have h2 : 1 + ‖x‖ ≤ (1 + K) * (1 + ‖y‖) := by
          nlinarith [norm_nonneg y]
        exact h2.trans (mul_le_mul_of_nonneg_left hyprod (by linarith))
      rw [Finset.prod_pow, mul_assoc, ← mul_pow]
      exact (hFb x).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h1 p) hCF)
    have hW1 : rexp (-W x) ≤ rexp b * rexp (-a' * |y 0|) := by
      rw [← exp_add]; apply exp_le_exp.2
      have := line_bound ha hlow (Nat.succ_pos m) (x := x) hu
      rw [hux, Nat.cast_succ] at this
      rw [ha']; linarith
    have hprod : ∏ i, g i (y i) = (∏ i, (1 + |y i|) ^ p) *
        (rexp (-a' * |y 0|) * ∏ i : Fin m, rexp (-2 * |y i.succ|)) := by
      simp only [g, Finset.prod_mul_distrib]
      congr 1
      rw [Fin.prod_univ_succ]
      simp [Fin.succ_ne_zero]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg (hk0 _ _), hprod]
    calc |F x| * (rexp (-W x) * k j x)
        ≤ (CF * (1 + K) ^ p * ∏ i, (1 + |y i|) ^ p) *
            ((rexp b * rexp (-a' * |y 0|)) *
              (rexp (2 * m) * ∏ i : Fin m, rexp (-2 * |y i.succ|))) := by
          refine mul_le_mul hF1 (mul_le_mul hW1 (hkb j y) (hk0 _ _) (by positivity)) ?_ ?_
          · exact mul_nonneg (exp_pos _).le (hk0 _ _)
          · exact (abs_nonneg _).trans hF1
      _ = _ := by rw [hA]; ring
  have hmeas : ∀ j, AEStronglyMeasurable (fun y => F (R (dil (δ j) y)) *
      (rexp (-W (R (dil (δ j) y))) * k j (R (dil (δ j) y)))) volume := by
    intro j
    have hc : Continuous fun y => R (dil (δ j) y) :=
      (LinearMap.continuous_of_finiteDimensional R.toLinearMap).comp
        (LinearMap.continuous_of_finiteDimensional (dil (δ j)))
    exact ((hFc.comp hc).measurable.mul
      ((Real.continuous_exp.comp (hW.comp hc).neg).measurable.mul
        ((hkm j).comp hc.measurable))).aestronglyMeasurable
  refine ⟨fun j => hbound.mono' (hmeas j) (ae_of_all _ (hdom j)), ?_⟩
  have hlim : Tendsto (fun j => ∫ y, F (R (dil (δ j) y)) *
        (rexp (-W (R (dil (δ j) y))) * k j (R (dil (δ j) y)))) atTop
      (𝓝 (∫ y : Vec (m+1), (F (y 0 • u) * rexp (-W (y 0 • u))) * h (fun i => y i.succ))) := by
    refine tendsto_integral_of_dominated_convergence _ hmeas hbound
      (fun j => ae_of_all _ (hdom j)) ?_
    filter_upwards [hklim] with y hy
    have hpt : Tendsto (fun j => R (dil (δ j) y)) atTop (𝓝 (y 0 • u)) := by
      have h1 : Tendsto (fun j => dil (δ j) y) atTop (𝓝 (y 0 • (Pi.single 0 1 : Vec (m+1)))) := by
        refine tendsto_pi_nhds.2 fun i => ?_
        simp only [dil_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hi : i = 0
        · subst hi; simp
        · simp only [hi, if_false, Pi.single_eq_of_ne hi, mul_zero]
          simpa using hδ.mul_const (y i)
      have h2 := ((LinearMap.continuous_of_finiteDimensional R.toLinearMap).tendsto _).comp h1
      simpa [Function.comp_def, hRu] using h2
    have h3 := (hFc.tendsto _).comp hpt
    have h4 := (Real.continuous_exp.tendsto _).comp ((hW.tendsto _).comp hpt).neg
    have := h3.mul (h4.mul hy)
    rw [mul_assoc]
    exact this
  have hfac : (∫ y : Vec (m+1), (F (y 0 • u) * rexp (-W (y 0 • u))) * h (fun i => y i.succ))
      = (∫ t : ℝ, F (t • u) * rexp (-W (t • u))) * ∫ z, h z := by
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0
    have h1 := hmp.integral_comp' (g := fun p : ℝ × Vec m =>
      (F (p.1 • u) * rexp (-W (p.1 • u))) * h p.2)
    have h2 := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Vec m)))
      (fun t => F (t • u) * rexp (-W (t • u))) h
    rw [← h2]
    exact h1
  rwa [hfac] at hlim

end Line

/-! ## Measures -/

lemma integral_muW_pos {W : Vec n → ℝ} (hi : Integrable fun x => rexp (-W x)) :
    0 < ∫ y, rexp (-W y) := integral_exp_pos hi

lemma integral_muW {W : Vec n → ℝ} (hW : Continuous W) (g : Vec n → ℝ) :
    ∫ x, g x ∂(muW W) = (∫ x, g x * rexp (-W x)) / ∫ y, rexp (-W y) := by
  unfold muW
  have hZ : 0 ≤ ∫ y, rexp (-W y) := integral_nonneg fun _ => (exp_pos _).le
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (div_nonneg (exp_pos _).le hZ), smul_eq_mul]
  ring

lemma integral_nuOf {W ρ : Vec n → ℝ} (hW : Continuous W) (hρm : Measurable ρ) (hρ : ∀ x, 0 ≤ ρ x)
    (g : Vec n → ℝ) :
    ∫ x, g x ∂(nuOf W ρ) = (∫ x, g x * (rexp (-W x) * ρ x)) / ∫ y, rexp (-W y) := by
  unfold nuOf
  rw [integral_withDensity_eq_integral_toReal_smul hρm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), integral_muW hW]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (hρ x), smul_eq_mul]
  ring

lemma integrable_nuOf {W ρ : Vec n → ℝ} (hW : Continuous W) (hρm : Measurable ρ)
    (hρ : ∀ x, 0 ≤ ρ x) (hZ : 0 < ∫ y, rexp (-W y)) {g : Vec n → ℝ}
    (hg : Integrable fun x => g x * (rexp (-W x) * ρ x)) : Integrable g (nuOf W ρ) := by
  unfold nuOf muW
  rw [integrable_withDensity_iff hρm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integrable_withDensity_iff (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine (hg.div_const (∫ y, rexp (-W y))).congr (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (hρ x),
    ENNReal.toReal_ofReal (div_nonneg (exp_pos _).le hZ.le)]
  ring

/-! ## The test function -/

def psiT (u q : Vec n) (e : ℝ) (x : Vec n) : ℝ :=
  (dot x x - dot u x ^ 2) / 2 + e / 2 * (dot u x * dot q x)

def gradT (u q : Vec n) (e : ℝ) (i : Fin n) (x : Vec n) : ℝ :=
  x i - dot u x * u i + e / 2 * (dot q x * u i + dot u x * q i)

lemma contDiff_psiT (u q : Vec n) (e : ℝ) {k : WithTop ℕ∞} : ContDiff ℝ k (psiT u q e) := by
  unfold psiT dot; fun_prop

lemma contDiff_gradT (u q : Vec n) (e : ℝ) (i : Fin n) {k : WithTop ℕ∞} :
    ContDiff ℝ k (gradT u q e i) := by
  unfold gradT dot; fun_prop

lemma psiT_even (u q : Vec n) (e : ℝ) (x : Vec n) : psiT u q e (-x) = psiT u q e x := by
  simp [psiT, dot]

lemma hasDerivAt_dot_line (a x : Vec n) (i : Fin n) :
    HasDerivAt (fun s : ℝ => dot a (x + s • Pi.single i 1)) (a i) 0 := by
  simp only [dot_add_single]
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const (a i)).const_add (dot a x)

lemma hasDerivAt_self_line (x : Vec n) (i : Fin n) :
    HasDerivAt (fun s : ℝ => dot (x + s • Pi.single i 1) (x + s • Pi.single i 1)) (2 * x i) 0 := by
  have h : ∀ s : ℝ, dot (x + s • Pi.single i 1) (x + s • Pi.single i 1)
      = dot x x + 2 * s * x i + s ^ 2 := by
    intro s
    have hc : ∀ a b : Vec n, dot a b = dot b a := fun a b =>
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [dot_add_single, hc (x + _), dot_add_single]
    simp [Pi.add_apply]; ring
  simp only [h]
  have h1 := ((((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const (x i)).const_add (dot x x)).add
    (hasDerivAt_pow 2 (0:ℝ))
  simpa [Pi.add_def] using h1

lemma pd_psiT (u q : Vec n) (e : ℝ) (i : Fin n) : pd i (psiT u q e) = gradT u q e i := by
  funext x
  refine pd_eq_of_line ((contDiff_psiT u q e (k := 1)).differentiable one_ne_zero x) ?_
  have hu := hasDerivAt_dot_line u x i
  have hq := hasDerivAt_dot_line q x i
  have h := (((hasDerivAt_self_line x i).sub (hu.pow 2)).div_const 2).add
    ((hu.mul hq).const_mul (e/2))
  refine h.congr_deriv ?_
  simp [gradT]; ring

lemma pd_gradT (u q : Vec n) (e : ℝ) (i j : Fin n) (x : Vec n) :
    pd i (gradT u q e j) x
      = (if i = j then 1 else 0) - u i * u j + e / 2 * (q i * u j + u i * q j) := by
  refine pd_eq_of_line ((contDiff_gradT u q e j (k := 1)).differentiable one_ne_zero x) ?_
  have hu := hasDerivAt_dot_line u x i
  have hq := hasDerivAt_dot_line q x i
  have hx : HasDerivAt (fun s : ℝ => (x + s • (Pi.single i 1 : Vec n)) j)
      (if i = j then 1 else 0) 0 := by
    have h1 := ((hasDerivAt_id (0:ℝ)).mul_const ((Pi.single i 1 : Vec n) j)).const_add (x j)
    refine h1.congr_deriv ?_
    by_cases h : i = j
    · subst h; simp
    · simp [h, Pi.single_eq_of_ne (Ne.symm h)]
  have h := (hx.sub (hu.mul_const (u j))).add
    (((hq.mul_const (u j)).add (hu.mul_const (q j))).const_mul (e/2))
  exact h

/-- `L_μ ψ` for the test function. -/
def LT (W : Vec n → ℝ) (u q : Vec n) (e : ℝ) (x : Vec n) : ℝ :=
  ∑ i, (((1:ℝ) - u i * u i + e / 2 * (q i * u i + u i * q i)) - pd i W x * gradT u q e i x)

def gamT (W : Vec n → ℝ) (u q : Vec n) (e : ℝ) (x : Vec n) : ℝ :=
  (∑ i, ∑ j, ((if i = j then (1:ℝ) else 0) - u i * u j + e / 2 * (q i * u j + u i * q j)) ^ 2)
  + ∑ i, ∑ j, pd i (pd j W) x * gradT u q e i x * gradT u q e j x

lemma Lop_psiT (W : Vec n → ℝ) (u q : Vec n) (e : ℝ) : Lop W (psiT u q e) = LT W u q e := by
  funext x
  simp only [Lop, LT, pd_psiT, pd_gradT, if_true]

lemma gam_psiT (W : Vec n → ℝ) (u q : Vec n) (e : ℝ) : gam W (psiT u q e) = gamT W u q e := by
  funext x
  simp only [gam, gamT, pd_psiT, pd_gradT]

/-- `L_μ (|x|²/2) = n - ⟨∇W, x⟩`. -/
def LH (W : Vec n → ℝ) (x : Vec n) : ℝ := ∑ i, (1 - pd i W x * x i)

lemma Lop_halfSq (W : Vec n → ℝ) : Lop W halfSq = LH W := by
  have h0 : (halfSq : Vec n → ℝ) = psiT 0 0 0 := by
    funext x; simp [halfSq, psiT, dot, sq]
  funext x
  rw [h0, Lop_psiT]
  simp [LT, LH, gradT, dot]

lemma continuous_LT {W : Vec n → ℝ} (hW : ContDiff ℝ 2 W) (u q : Vec n) (e : ℝ) :
    Continuous (LT W u q e) := by
  refine continuous_finsetSum _ fun i _ => continuous_const.sub ?_
  exact (continuous_pd (hW.of_le (by norm_num)) i).mul
    (contDiff_gradT u q e i (k := 0)).continuous

lemma continuous_gamT {W : Vec n → ℝ} (hW : ContDiff ℝ 2 W) (u q : Vec n) (e : ℝ) :
    Continuous (gamT W u q e) := by
  have h1 : ∀ i j, Continuous (pd i (pd j W)) := fun i j => continuous_pd (contDiff_pd hW j) i
  have h2 : ∀ i, Continuous (gradT u q e i) := fun i =>
    (contDiff_gradT u q e i (k := 0)).continuous
  unfold gamT
  fun_prop

lemma continuous_LH {W : Vec n → ℝ} (hW : ContDiff ℝ 2 W) : Continuous (LH W) := by
  refine continuous_finsetSum _ fun i _ => continuous_const.sub ?_
  exact (continuous_pd (hW.of_le (by norm_num)) i).mul (continuous_apply i)

section Growth
variable {W : Vec n → ℝ} (hW : GoodPotential W)
include hW

lemma polyBdd_pd (i : Fin n) : PolyBdd (pd i W) := by
  obtain ⟨C, k, h⟩ := hW.growth
  refine ⟨max C 0, k, le_max_right _ _, fun x => (h x i).1.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

lemma polyBdd_pd2 (i j : Fin n) : PolyBdd (pd i (pd j W)) := by
  obtain ⟨C, k, h⟩ := hW.growth
  refine ⟨max C 0, k, le_max_right _ _, fun x => ((h x i).2 j).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

omit hW in
lemma polyBdd_gradT (u q : Vec n) (e : ℝ) (i : Fin n) : PolyBdd (gradT u q e i) :=
  ((PolyBdd.coord i).sub ((PolyBdd.dot u).mul (PolyBdd.const _))).add
    ((PolyBdd.const _).mul (((PolyBdd.dot q).mul (PolyBdd.const _)).add
      ((PolyBdd.dot u).mul (PolyBdd.const _))))

lemma polyBdd_LT (u q : Vec n) (e : ℝ) : PolyBdd (LT W u q e) :=
  PolyBdd.sum _ fun i _ => (PolyBdd.const _).sub ((polyBdd_pd hW i).mul (polyBdd_gradT u q e i))

lemma polyBdd_gamT (u q : Vec n) (e : ℝ) : PolyBdd (gamT W u q e) :=
  (PolyBdd.const _).add (PolyBdd.sum _ fun i _ => PolyBdd.sum _ fun j _ =>
    ((polyBdd_pd2 hW i j).mul (polyBdd_gradT u q e i)).mul (polyBdd_gradT u q e j))

lemma polyBdd_LH : PolyBdd (LH W) :=
  PolyBdd.sum _ fun i _ => (PolyBdd.const _).sub ((polyBdd_pd hW i).mul (PolyBdd.coord i))

end Growth

/-! ## The first variation along the line -/

/-- `∫ t ⟨∇W(tu), v⟩ exp (-W(tu)) dt`. -/
def Gam (W : Vec n → ℝ) (u v : Vec n) : ℝ :=
  ∫ t : ℝ, (t * ∑ i, v i * pd i W (t • u)) * rexp (-W (t • u))

section Variation
variable {W : Vec n → ℝ} (hW : GoodPotential W)
include hW

lemma continuous_W : Continuous W := hW.smooth.continuous

lemma integrable_Gam {a b : ℝ} (ha : 0 < a) (hlow : ∀ x, a * ‖x‖ - b ≤ W x) (hn : 0 < n)
    {u : Vec n} (hu : dot u u = 1) (v : Vec n) :
    Integrable fun t : ℝ => (t * ∑ i, v i * pd i W (t • u)) * rexp (-W (t • u)) := by
  have hF : PolyBdd fun x => dot u x * ∑ i, v i * pd i W x :=
    (PolyBdd.dot u).mul (PolyBdd.sum _ fun i _ => (PolyBdd.const _).mul (polyBdd_pd hW i))
  have hFc : Continuous fun x => dot u x * ∑ i, v i * pd i W x :=
    (contDiff_dot u (m := 0)).continuous.mul (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_pd (hW.smooth.of_le (by norm_num)) i))
  have := integrable_line_vec (continuous_W hW) ha hlow hn hu hFc hF
  simpa only [dot_smul_right, hu, mul_one] using this

/-- `⟨u, g(u)⟩ = 1`, by integration by parts on the line. -/
lemma Gam_self {a b : ℝ} (ha : 0 < a) (hlow : ∀ x, a * ‖x‖ - b ≤ W x) (hn : 0 < n)
    {u : Vec n} (hu : dot u u = 1) : Gam W u u = Zfun W u := by
  have hWd : Differentiable ℝ W := hW.smooth.differentiable (by norm_num)
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t * rexp (-W (t • u)))
      (rexp (-W (t • u)) - (t * ∑ i, u i * pd i W (t • u)) * rexp (-W (t • u))) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => W (t • u)) (∑ i, u i * pd i W (t • u)) t := by
      have h2 : HasDerivAt (fun t : ℝ => t • u) u t := by
        simpa using (hasDerivAt_id t).smul_const u
      rw [← fderiv_apply_eq_sum]
      exact (hWd (t • u)).hasFDerivAt.comp_hasDerivAt t h2
    exact ((hasDerivAt_id t).mul h1.neg.exp).congr_deriv (by simp only [id, Pi.neg_apply]; ring)
  have hi1 : Integrable fun t : ℝ => rexp (-W (t • u)) := by
    simpa using integrable_line_vec (continuous_W hW) ha hlow hn hu (F := fun _ => (1:ℝ))
      continuous_const (PolyBdd.const 1)
  have hi2 := integrable_Gam hW ha hlow hn hu u
  have hi3 : Integrable fun t : ℝ => t * rexp (-W (t • u)) := by
    refine integrable_line (continuous_W hW) ha hlow hn hu (F := fun t => t) continuous_id
      (C := 1) (k := 1) fun t => ?_
    simp
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv (hi1.sub hi2) hi3
  rw [integral_sub hi1 hi2] at h0
  unfold Gam Zfun
  linarith

end Variation

/-! ## Core argument -/

/-- A sequence of admissible densities whose measures concentrate on the line `ℝ u`. -/
def Concentrates (W : Vec n → ℝ) (u : Vec n) (ρ : ℕ → Vec n → ℝ) : Prop :=
  ∀ F : Vec n → ℝ, Continuous F → PolyBdd F →
    (∀ j, Integrable F (nuOf W (ρ j))) ∧
    Tendsto (fun j => ∫ x, F x ∂(nuOf W (ρ j))) atTop
      (𝓝 ((∫ t : ℝ, F (t • u) * rexp (-W (t • u))) / Zfun W u))

lemma core {m : ℕ} (hm : 0 < m) {W : Vec (m+1) → ℝ} (hW : GoodPotential W)
    {a b : ℝ} (ha : 0 < a) (hlow : ∀ x, a * ‖x‖ - b ≤ W x)
    {u q : Vec (m+1)} (hu : dot u u = 1) (hq : dot q q = 1) (huq : dot u q = 0)
    (ρ : ℕ → Vec (m+1) → ℝ) (hconc : Concentrates W u ρ) (hH : ∀ j, HoldsFor W (ρ j)) :
    Gam W u q = 0 := by
  have hn : 0 < m + 1 := Nat.succ_pos m
  have hWc := continuous_W hW
  have hZ := Zfun_pos hWc ha hlow hn hu
  set Z := Zfun W u with hZdef
  have hiZ : Integrable fun t : ℝ => rexp (-W (t • u)) := by
    simpa using integrable_line_vec hWc ha hlow hn hu (F := fun _ => (1:ℝ)) continuous_const
      (PolyBdd.const 1)
  have hqu : dot q u = 0 := by
    rw [← huq]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  -- values of the test functions on the line
  have hgrad : ∀ (e t : ℝ) (i), gradT u q e i (t • u) = e / 2 * t * q i := by
    intro e t i
    simp only [gradT, dot_smul_right, hu, hqu, Pi.smul_apply, smul_eq_mul]
    ring
  have hsumu : ∑ i, u i * u i = 1 := hu
  have hsumq : ∑ i, q i * q i = 1 := hq
  have hsumuq : ∑ i, u i * q i = 0 := huq
  have htr : ∀ e : ℝ, ∑ i : Fin (m+1), ((1:ℝ) - u i * u i + e / 2 * (q i * u i + u i * q i))
      = m := by
    intro e
    have h1 : ∀ i, (1:ℝ) - u i * u i + e / 2 * (q i * u i + u i * q i)
        = 1 - u i * u i + e * (u i * q i) := fun i => by ring
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumu, hsumuq]
    simp
  have hLT : ∀ e t : ℝ, LT W u q e (t • u)
      = m - e / 2 * (t * ∑ i, q i * pd i W (t • u)) := by
    intro e t
    unfold LT
    rw [Finset.sum_sub_distrib, htr]
    simp only [hgrad, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hLH : ∀ t : ℝ, LH W (t • u)
      = ((m:ℝ) + 1) - t * ∑ i, u i * pd i W (t • u) := by
    intro t
    unfold LH
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun i _ => by simp [Pi.smul_apply]; ring
  have hHS : ∀ e : ℝ, (∑ i : Fin (m+1), ∑ j : Fin (m+1), ((if i = j then (1:ℝ) else 0)
      - u i * u j + e / 2 * (q i * u j + u i * q j)) ^ 2) = m + e ^ 2 / 2 := by
    intro e
    have hsq : ∀ i j : Fin (m+1), ((if i = j then (1:ℝ) else 0) - u i * u j
          + e / 2 * (q i * u j + u i * q j)) ^ 2
        = (if i = j then 1 - 2 * (u i * u i) + e * (2 * (u i * q i)) else 0)
          + ((u i * u i) * (u j * u j)
            - e * ((u i * q i) * (u j * u j) + (u i * u i) * (u j * q j))
            + e ^ 2 / 4 * ((q i * q i) * (u j * u j) + 2 * ((u i * q i) * (u j * q j))
              + (u i * u i) * (q j * q j))) := by
      intro i j
      by_cases h : i = j
      · subst h; simp; ring
      · simp [h]; ring
    simp only [hsq, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsumu, hsumq, hsumuq]
    simp; ring
  set H : ℝ := ∫ t : ℝ, (t ^ 2 * ∑ i, ∑ j, pd i (pd j W) (t • u) * q i * q j)
      * rexp (-W (t • u)) with hHdef
  have hHi : Integrable fun t : ℝ => (t ^ 2 * ∑ i, ∑ j, pd i (pd j W) (t • u) * q i * q j)
      * rexp (-W (t • u)) := by
    have hF : PolyBdd fun x => (dot u x * dot u x) * ∑ i, ∑ j, pd i (pd j W) x * q i * q j :=
      ((PolyBdd.dot u).mul (PolyBdd.dot u)).mul (PolyBdd.sum _ fun i _ => PolyBdd.sum _ fun j _ =>
        ((polyBdd_pd2 hW i j).mul (PolyBdd.const _)).mul (PolyBdd.const _))
    have hFc : Continuous fun x =>
        (dot u x * dot u x) * ∑ i, ∑ j, pd i (pd j W) x * q i * q j :=
      ((contDiff_dot u (m := 0)).continuous.mul (contDiff_dot u (m := 0)).continuous).mul
        (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          ((continuous_pd (contDiff_pd hW.smooth j) i).mul continuous_const).mul continuous_const)
    have := integrable_line_vec hWc ha hlow hn hu hFc hF
    simpa only [dot_smul_right, hu, mul_one, ← sq] using this
  have hgam : ∀ e t : ℝ, gamT W u q e (t • u) = (m + e ^ 2 / 2)
      + e ^ 2 / 4 * (t ^ 2 * ∑ i, ∑ j, pd i (pd j W) (t • u) * q i * q j) := by
    intro e t
    unfold gamT
    rw [hHS]
    congr 1
    simp only [hgrad, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  -- limits of the three integrals
  have intL : ∀ e : ℝ, (∫ t : ℝ, LT W u q e (t • u) * rexp (-W (t • u)))
      = m * Z - e / 2 * Gam W u q := by
    intro e
    simp only [hLT, sub_mul, mul_assoc (e/2)]
    rw [integral_sub (hiZ.const_mul _) ((integrable_Gam hW ha hlow hn hu q).const_mul _),
      integral_const_mul, integral_const_mul]
    rfl
  have intH : (∫ t : ℝ, LH W (t • u) * rexp (-W (t • u))) = m * Z := by
    simp only [hLH, sub_mul]
    rw [integral_sub (hiZ.const_mul _) (integrable_Gam hW ha hlow hn hu u), integral_const_mul]
    have := Gam_self hW ha hlow hn hu
    unfold Gam at this
    rw [this, hZdef]
    unfold Zfun
    ring
  have intG : ∀ e : ℝ, (∫ t : ℝ, gamT W u q e (t • u) * rexp (-W (t • u)))
      = (m + e ^ 2 / 2) * Z + e ^ 2 / 4 * H := by
    intro e
    simp only [hgam, add_mul (m + e ^ 2 / 2 : ℝ), mul_assoc (e^2/4)]
    rw [integral_add (hiZ.const_mul _) (hHi.const_mul _), integral_const_mul, integral_const_mul]
    rfl
  -- the limiting inequality
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hineq : ∀ e : ℝ, ((m * Z - e / 2 * Gam W u q) / Z) ^ 2 / (m * Z / Z)
      ≤ ((m + e ^ 2 / 2) * Z + e ^ 2 / 4 * H) / Z := by
    intro e
    have hL := hconc _ (continuous_LT hW.smooth u q e) (polyBdd_LT hW u q e)
    have hG := hconc _ (continuous_gamT hW.smooth u q e) (polyBdd_gamT hW u q e)
    have hD := hconc _ (continuous_LH hW.smooth) (polyBdd_LH hW)
    have hL2 := hconc (fun x => LT W u q e x ^ 2) ((continuous_LT hW.smooth u q e).pow 2)
      (by simpa only [sq] using (polyBdd_LT hW u q e).mul (polyBdd_LT hW u q e))
    have hstep : ∀ j, (∫ x, LT W u q e x ∂(nuOf W (ρ j))) ^ 2
          / (∫ x, LH W x ∂(nuOf W (ρ j)))
        ≤ ∫ x, gamT W u q e x ∂(nuOf W (ρ j)) := by
      intro j
      have hmem : MemLp (LT W u q e) 2 (nuOf W (ρ j)) :=
        (memLp_two_iff_integrable_sq (continuous_LT hW.smooth u q e).aestronglyMeasurable).2
          (hL2.1 j)
      have h1 := hH j (psiT u q e) (contDiff_psiT u q e) (psiT_even u q e)
        (by rwa [Lop_psiT])
      unfold Ineq at h1
      rw [Lop_psiT, gam_psiT, Lop_halfSq] at h1
      exact h1 (hG.1 j)
    have hlimL := hL.2
    have hlimD := hD.2
    have hlimG := hG.2
    rw [intL] at hlimL
    rw [intH] at hlimD
    rw [intG] at hlimG
    refine le_of_tendsto_of_tendsto' ((hlimL.pow 2).div hlimD ?_) hlimG hstep
    rw [mul_div_assoc, div_self hZ.ne', mul_one]
    exact hm'.ne'
  -- first order condition
  set c := Gam W u q / Z with hc
  set d := H / Z with hd
  have hineq' : ∀ e : ℝ, ((m:ℝ) - e / 2 * c) ^ 2 / m ≤ m + e ^ 2 / 2 + e ^ 2 / 4 * d := by
    intro e
    have h := hineq e
    have h1 : (m * Z - e / 2 * Gam W u q) / Z = m - e / 2 * c := by
      rw [hc]; field_simp
    have h2 : (m:ℝ) * Z / Z = m := by field_simp
    have h3 : ((m + e ^ 2 / 2) * Z + e ^ 2 / 4 * H) / Z = m + e ^ 2 / 2 + e ^ 2 / 4 * d := by
      rw [hd]; field_simp
    rwa [h1, h2, h3] at h
  have hquad : ∀ e : ℝ, -(e * c) ≤ e ^ 2 * (1 / 2 + d / 4) := by
    intro e
    have h := (div_le_iff₀ hm').1 (hineq' e)
    have h1 : (m:ℝ) * (-(e * c)) ≤ m * (e ^ 2 * (1 / 2 + d / 4)) := by
      nlinarith [sq_nonneg (e / 2 * c)]
    exact le_of_mul_le_mul_left h1 hm'
  have hc0 : c = 0 := by
    by_contra h
    set K := |1 / 2 + d / 4| + 1 with hK
    have hK0 : 0 < K := by positivity
    have h1 := hquad (-c / (2 * K))
    have h2 : (-c / (2 * K)) ^ 2 * (1 / 2 + d / 4) ≤ (-c / (2 * K)) ^ 2 * K :=
      mul_le_mul_of_nonneg_left (by rw [hK]; linarith [le_abs_self (1 / 2 + d / 4)])
        (sq_nonneg _)
    have h3 : -(-c / (2 * K) * c) = c ^ 2 / (2 * K) := by ring
    have h4 : (-c / (2 * K)) ^ 2 * K = c ^ 2 / (4 * K) := by field_simp; ring
    have h5 : c ^ 2 / (2 * K) ≤ c ^ 2 / (4 * K) := by
      rw [← h3, ← h4]; exact h1.trans h2
    have h6 : 0 < c ^ 2 / (4 * K) := by
      have : 0 < c ^ 2 := by positivity
      positivity
    have h7 : c ^ 2 / (2 * K) = 2 * (c ^ 2 / (4 * K)) := by ring
    linarith
  rw [hc, div_eq_zero_iff] at hc0
  exact hc0.resolve_right hZ.ne'

/-! ## From the vanishing first variation to the ball -/

lemma Zfun_even (W : Vec n → ℝ) (u : Vec n) : Zfun W (-u) = Zfun W u := by
  unfold Zfun
  rw [← integral_neg_eq_self (fun t : ℝ => rexp (-W (t • u)))]
  simp [smul_neg, neg_smul]

lemma Zfun_const {W : Vec n → ℝ} (hW : GoodPotential W) (hn : 2 ≤ n)
    (hG : ∀ u q : Vec n, dot u u = 1 → dot q q = 1 → dot u q = 0 → Gam W u q = 0)
    (u v : Vec n) (hu : dot u u = 1) (hv : dot v v = 1) : Zfun W u = Zfun W v := by
  have hn0 : 0 < n := by omega
  have hWc := continuous_W hW
  have hWd : Differentiable ℝ W := hW.smooth.differentiable (by norm_num)
  obtain ⟨a, b, ha, hlow⟩ := linear_lower_bound hWc hW.convex hW.even hW.integrable
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  -- expansion of scalar products of combinations
  have hcomb : ∀ (x y : Vec n) (s t s' t' : ℝ), dot (s • x + t • y) (s' • x + t' • y)
      = s * s' * dot x x + (s * t' + t * s') * dot x y + t * t' * dot y y := by
    intro x y s t s' t'
    simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  -- rotation invariance along a great circle
  have circle : ∀ q : Vec n, dot q q = 1 → dot u q = 0 → ∀ θ : ℝ,
      Zfun W (cos θ • u + sin θ • q) = Zfun W u := by
    intro q hq huq θ₀
    set c : ℝ → Vec n := fun θ => cos θ • u + sin θ • q with hc
    set c' : ℝ → Vec n := fun θ => (-sin θ) • u + cos θ • q with hc'
    have hcu : ∀ θ, dot (c θ) (c θ) = 1 := by
      intro θ; rw [hc]; simp only; rw [hcomb, hu, hq, huq]
      linear_combination Real.sin_sq_add_cos_sq θ
    have hc'u : ∀ θ, dot (c' θ) (c' θ) = 1 := by
      intro θ; rw [hc']; simp only; rw [hcomb, hu, hq, huq]
      linear_combination Real.sin_sq_add_cos_sq θ
    have horth : ∀ θ, dot (c θ) (c' θ) = 0 := by
      intro θ; rw [hc, hc']; simp only; rw [hcomb, hu, hq, huq]; ring
    have hcd : ∀ θ, HasDerivAt c (c' θ) θ := fun θ =>
      ((hasDerivAt_cos θ).smul_const u).add ((hasDerivAt_sin θ).smul_const q)
    have hcc : Continuous c := by rw [hc]; fun_prop
    have hc'c : Continuous c' := by rw [hc']; fun_prop
    obtain ⟨C, k, hgr⟩ := hW.growth
    have hC : 0 ≤ max C 0 := le_max_right _ _
    set bound : ℝ → ℝ := fun t =>
      (n * max C 0 * rexp b) * ((1 + |t|) ^ (k+1) * rexp (-(a/n) * |t|)) with hbd
    have hbi : Integrable bound := (integrable_poly_exp (k+1) (div_pos ha hn')).const_mul _
    have hder : ∀ θ, HasDerivAt (fun θ => Zfun W (c θ)) 0 θ := by
      intro θ
      set F' : ℝ → ℝ → ℝ := fun θ t =>
        rexp (-W (t • c θ)) * -(∑ i, (t * c' θ i) * pd i W (t • c θ)) with hF'
      have hFm : ∀ θ, Continuous fun t : ℝ => rexp (-W (t • c θ)) := fun θ => by fun_prop
      have hpd : ∀ i, Continuous (pd i W) :=
        continuous_pd (hW.smooth.of_le (by norm_num))
      have hF'm : Continuous (F' θ) := by
        have := hFm θ
        simp only [hF']
        fun_prop
      have hint : ∀ θ, Integrable fun t : ℝ => rexp (-W (t • c θ)) := fun θ => by
        simpa using integrable_line_vec hWc ha hlow hn0 (hcu θ) (F := fun _ => (1:ℝ))
          continuous_const (PolyBdd.const 1)
      have hbound : ∀ θ t, ‖F' θ t‖ ≤ bound t := by
        intro θ t
        have hW1 : rexp (-W (t • c θ)) ≤ rexp b * rexp (-(a/n) * |t|) := by
          have h1 := line_bound ha hlow hn0 (x := t • c θ) (hcu θ)
          rw [dot_smul_right, hcu, mul_one] at h1
          rw [← exp_add]; apply exp_le_exp.2; linarith
        have hS : |∑ i, (t * c' θ i) * pd i W (t • c θ)|
            ≤ n * max C 0 * (1 + |t|) ^ (k+1) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have : ∀ i : Fin n, |(t * c' θ i) * pd i W (t • c θ)|
              ≤ max C 0 * (1 + |t|) ^ (k+1) := by
            intro i
            have h1 : |t * c' θ i| ≤ 1 + |t| := by
              rw [abs_mul]
              have := mul_le_mul_of_nonneg_left (abs_le_one_of_unit (hc'u θ) i) (abs_nonneg t)
              linarith
            have h2 : |pd i W (t • c θ)| ≤ max C 0 * (1 + |t|) ^ k := by
              refine (hgr _ i).1.trans ?_
              have h3 : ‖t • c θ‖ ≤ |t| := by
                rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_of_le_one_right (abs_nonneg _) (norm_le_one_of_unit (hcu θ))
              exact mul_le_mul (le_max_left _ _)
                (pow_le_pow_left₀ (by positivity) (by linarith) k) (by positivity) hC
            rw [abs_mul, pow_succ]
            calc |t * c' θ i| * |pd i W (t • c θ)|
                ≤ (1 + |t|) * (max C 0 * (1 + |t|) ^ k) :=
                  mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
              _ = max C 0 * ((1 + |t|) ^ k * (1 + |t|)) := by ring
          refine (Finset.sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
          simp; ring
        rw [hF', Real.norm_eq_abs]
        simp only
        rw [abs_mul, abs_neg, abs_of_pos (exp_pos _)]
        calc rexp (-W (t • c θ)) * |∑ i, (t * c' θ i) * pd i W (t • c θ)|
            ≤ (rexp b * rexp (-(a/n) * |t|)) * (n * max C 0 * (1 + |t|) ^ (k+1)) :=
              mul_le_mul hW1 hS (abs_nonneg _) (by positivity)
          _ = bound t := by rw [hbd]; ring
      have hdiff : ∀ θ t, HasDerivAt (fun θ => rexp (-W (t • c θ))) (F' θ t) θ := by
        intro θ t
        have h1 : HasDerivAt (fun θ => W (t • c θ))
            (∑ i, (t * c' θ i) * pd i W (t • c θ)) θ := by
          have h2 := (hWd (t • c θ)).hasFDerivAt.comp_hasDerivAt θ ((hcd θ).const_smul t)
          rw [fderiv_apply_eq_sum] at h2
          simpa only [Pi.smul_apply, smul_eq_mul, Function.comp_def, Pi.smul_def] using h2
        exact h1.neg.exp
      have main := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun θ t => rexp (-W (t • c θ))) (F' := F') (x₀ := θ) (bound := bound)
        (s := Set.univ) univ_mem (Eventually.of_forall fun θ => (hFm θ).aestronglyMeasurable)
        (hint θ) hF'm.aestronglyMeasurable
        (ae_of_all _ fun t θ _ => hbound θ t) hbi (ae_of_all _ fun t θ _ => hdiff θ t)
      have hz : (∫ t, F' θ t) = 0 := by
        have h1 : ∀ t, F' θ t = -((t * ∑ i, c' θ i * pd i W (t • c θ))
            * rexp (-W (t • c θ))) := by
          intro t
          rw [hF']
          simp only
          rw [Finset.mul_sum]
          have : (∑ i, t * c' θ i * pd i W (t • c θ))
              = ∑ i, t * (c' θ i * pd i W (t • c θ)) :=
            Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
          rw [this]; ring
        simp only [h1, integral_neg, neg_eq_zero]
        exact hG (c θ) (c' θ) (hcu θ) (hc'u θ) (horth θ)
      rw [hz] at main
      exact main.2
    have := is_const_of_deriv_eq_zero (fun θ => (hder θ).differentiableAt)
      (fun θ => (hder θ).deriv) θ₀ 0
    simpa [hc] using this
  -- decompose v
  set s := dot u v with hs
  set w : Vec n := (1:ℝ) • v + (-s) • u with hw
  have hwu : dot w u = 0 := by
    have h := hcomb v u 1 (-s) 0 1
    have h0 : (0:ℝ) • v + (1:ℝ) • u = u := by module
    have hcomm : dot v u = s := Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h0, ← hw] at h
    rw [h, hcomm, hu]; ring
  have huv : dot v u = s := Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hww : dot w w = 1 - s ^ 2 := by
    rw [hw, hcomb, hv, hu, huv]; ring
  have hww0 : 0 ≤ dot w w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  by_cases h0 : dot w w = 0
  · have hw0 : w = 0 := by
      funext i
      exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
        (fun j (_ : j ∈ Finset.univ) => mul_self_nonneg (w j))).1 h0 i (Finset.mem_univ i))
    have hvs : v = s • u := by
      have : (1:ℝ) • v + (-s) • u = 0 := by rw [← hw]; exact hw0
      rw [one_smul, neg_smul, ← sub_eq_add_neg, sub_eq_zero] at this
      exact this
    have hs2 : s ^ 2 = 1 := by linarith [hww ▸ h0]
    rcases sq_eq_one_iff.1 hs2 with h | h
    · rw [hvs, h, one_smul]
    · rw [hvs, h, neg_one_smul, Zfun_even]
  · have hwpos : 0 < dot w w := lt_of_le_of_ne hww0 (Ne.symm h0)
    set r := Real.sqrt (dot w w) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 hwpos
    have hr2 : r ^ 2 = 1 - s ^ 2 := by rw [hr, Real.sq_sqrt hww0, hww]
    set q : Vec n := r⁻¹ • w with hq
    have hq1 : dot q q = 1 := by
      have : dot q q = r⁻¹ * r⁻¹ * dot w w := by
        have h := hcomb w w r⁻¹ 0 r⁻¹ 0
        simpa [← hq] using h
      rw [this, hww, ← hr2]; field_simp
    have huq : dot u q = 0 := by
      have h : dot u w = 0 := by
        rw [← hwu]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hq, dot_smul_right, h, mul_zero]
    have hs1 : s ^ 2 ≤ 1 := by nlinarith [sq_nonneg r]
    have habs := abs_le.1 ((sq_le_one_iff_abs_le_one s).1 hs1)
    have hsin : sin (arccos s) = r := by
      rw [sin_arccos, ← hr2, Real.sqrt_sq hr0.le]
    have hcos : cos (arccos s) = s := cos_arccos habs.1 habs.2
    have hv' : cos (arccos s) • u + sin (arccos s) • q = v := by
      rw [hcos, hsin, hq, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, hw]
      module
    have := circle q hq1 huq (arccos s)
    rw [hv'] at this
    exact this.symm

/-! ## The two families of test measures -/

section Families
variable {m : ℕ}

/-- Normalised density built from a weight `k`. -/
def rhoOf (W k : Vec n → ℝ) (x : Vec n) : ℝ :=
  k x * ((∫ y, rexp (-W y)) / ∫ y, rexp (-W y) * k y)

/-- Data of a concentrating family of weights: everything `tendsto_line` needs. -/
lemma concentrates_of {W : Vec (m+1) → ℝ} (hW : Continuous W) {a b : ℝ} (ha : 0 < a)
    (hlow : ∀ x, a * ‖x‖ - b ≤ W x) (hZW : 0 < ∫ y, rexp (-W y))
    {u : Vec (m+1)} (hu : dot u u = 1)
    (R : Vec (m+1) ≃ₗ[ℝ] Vec (m+1)) (hR : ∀ x y, dot (R x) (R y) = dot x y)
    (hRu : R (Pi.single 0 1) = u)
    (δ : ℕ → ℝ) (hδ0 : ∀ j, 0 < δ j) (hδ1 : ∀ j, δ j ≤ 1) (hδ : Tendsto δ atTop (𝓝 0))
    (k : ℕ → Vec (m+1) → ℝ) (hkm : ∀ j, Measurable (k j)) (hk0 : ∀ j x, 0 ≤ k j x)
    (h : Vec m → ℝ) (hh : 0 < ∫ z, h z)
    (hkb : ∀ j y, k j (R (dil (δ j) y)) ≤ rexp (2 * m) * ∏ i : Fin m, rexp (-2 * |y i.succ|))
    (hklim : ∀ᵐ y : Vec (m+1), Tendsto (fun j => k j (R (dil (δ j) y))) atTop
      (𝓝 (h (fun i => y i.succ))))
    (hpos : ∀ j, 0 < ∫ y, rexp (-W y) * k j y) :
    Concentrates W u (fun j => rhoOf W (k j)) := by
  have hZu := Zfun_pos hW ha hlow (Nat.succ_pos m) hu
  have hne : ∀ j, δ j ≠ 0 := fun j => (hδ0 j).ne'
  have hcov : ∀ j, ∃ c : ℝ, 0 < c ∧ ∀ g : Vec (m+1) → ℝ,
      ∫ x, g x = c * ∫ y, g (R (dil (δ j) y)) := fun j =>
    exists_cov ((dilEquiv (δ j) (hne j)).trans R)
  choose c hc0 hc using hcov
  have hrho0 : ∀ j x, 0 ≤ rhoOf W (k j) x := fun j x =>
    mul_nonneg (hk0 j x) (div_nonneg hZW.le (hpos j).le)
  have hrhom : ∀ j, Measurable (rhoOf W (k j)) := fun j => (hkm j).mul_const _
  have tl := fun (F : Vec (m+1) → ℝ) (hFc : Continuous F) (hF : PolyBdd F) =>
    tendsto_line hW ha hlow hu R hR hRu δ hδ0 hδ1 hδ k hkm hk0 h hkb hklim hFc hF
  intro F hFc hF
  have hint : ∀ j, Integrable fun x => F x * (rexp (-W x) * k j x) := by
    intro j
    have h1 := (tl F hFc hF).1 j
    set M := (dilEquiv (δ j) (hne j)).trans R with hM
    have hdet : LinearMap.det (M : Vec (m+1) →ₗ[ℝ] Vec (m+1)) ≠ 0 :=
      (LinearEquiv.isUnit_det' M).ne_zero
    have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
      (volume : Measure (Vec (m+1))) hdet
    let e := M.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
    have h2 : Integrable (fun x => F x * (rexp (-W x) * k j x)) (Measure.map e volume) :=
      (integrable_map_equiv e _).2 h1
    have h3 : Measure.map e volume = ENNReal.ofReal
        |(LinearMap.det (M : Vec (m+1) →ₗ[ℝ] Vec (m+1)))⁻¹| • volume := hmap
    rw [h3] at h2
    refine (integrable_smul_measure ?_ ENNReal.ofReal_ne_top).1 h2
    exact (ENNReal.ofReal_pos.2 (abs_pos.2 (inv_ne_zero hdet))).ne'
  refine ⟨fun j => ?_, ?_⟩
  · refine integrable_nuOf hW (hrhom j) (hrho0 j) hZW ?_
    refine ((hint j).mul_const ((∫ y, rexp (-W y)) / ∫ y, rexp (-W y) * k j y)).congr
      (ae_of_all _ fun x => ?_)
    simp only [rhoOf]; ring
  · have hval : ∀ j, ∫ x, F x ∂(nuOf W (rhoOf W (k j)))
        = (∫ y, F (R (dil (δ j) y)) *
              (rexp (-W (R (dil (δ j) y))) * k j (R (dil (δ j) y)))) /
          (∫ y, (1:ℝ) * (rexp (-W (R (dil (δ j) y))) * k j (R (dil (δ j) y)))) := by
      intro j
      rw [integral_nuOf hW (hrhom j) (hrho0 j)]
      have h1 : (∫ x, F x * (rexp (-W x) * rhoOf W (k j) x))
          = (∫ x, F x * (rexp (-W x) * k j x))
            * ((∫ y, rexp (-W y)) / ∫ y, rexp (-W y) * k j y) := by
        rw [← integral_mul_const]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [rhoOf]; ring
      have h2 := hc j (fun x => F x * (rexp (-W x) * k j x))
      have h3 := hc j (fun x => rexp (-W x) * k j x)
      have h4 := hpos j
      rw [h3] at h4
      have h5 := (pos_of_mul_pos_right h4 (hc0 j).le)
      rw [h1, h2, h3]
      simp only [one_mul]
      have := hZW.ne'
      have := h5.ne'
      have := (hc0 j).ne'
      field_simp
    have hN := (tl F hFc hF).2
    have hD := (tl (fun _ => (1:ℝ)) continuous_const (PolyBdd.const 1)).2
    simp only [one_mul] at hD hval
    have hZ' : (∫ t : ℝ, rexp (-W (t • u))) = Zfun W u := rfl
    rw [hZ'] at hD
    have := hN.div hD (mul_ne_zero hZu.ne' hh.ne')
    have e1 : (∫ t : ℝ, F (t • u) * rexp (-W (t • u))) * (∫ z, h z) / (Zfun W u * ∫ z, h z)
        = (∫ t : ℝ, F (t • u) * rexp (-W (t • u))) / Zfun W u :=
      mul_div_mul_right _ _ hh.ne'
    rw [e1] at this
    exact this.congr fun j => (hval j).symm

/-- A density `rhoOf W k` with `k` even, log-concave is admissible. -/
lemma admissible_rhoOf {W k : Vec n → ℝ} (hW : Continuous W) (hZW : 0 < ∫ y, rexp (-W y))
    (hkm : Measurable k) (hk : LogConcaveFn k) (hke : ∀ x, k (-x) = k x)
    (hpos : 0 < ∫ y, rexp (-W y) * k y)
    (hint : Integrable (fun _ => (1:ℝ)) (nuOf W (rhoOf W k))) : Admissible W (rhoOf W k) := by
  set c := (∫ y, rexp (-W y)) / ∫ y, rexp (-W y) * k y with hc
  have hc0 : 0 < c := div_pos hZW hpos
  have hr0 : ∀ x, 0 ≤ rhoOf W k x := fun x => mul_nonneg (hk.1 x) hc0.le
  have hrm : Measurable (rhoOf W k) := hkm.mul_const _
  refine ⟨hrm, ⟨hr0, ?_⟩, fun x => by simp only [rhoOf, hke], ?_⟩
  · intro x y a b ha hb hab
    have h1 : rhoOf W k x ^ a * rhoOf W k y ^ b = (k x ^ a * k y ^ b) * c := by
      unfold rhoOf
      rw [← hc, Real.mul_rpow (hk.1 x) hc0.le, Real.mul_rpow (hk.1 y) hc0.le]
      have : c ^ a * c ^ b = c := by
        rw [← Real.rpow_add hc0, hab, Real.rpow_one]
      linear_combination (k x ^ a * k y ^ b) * this
    rw [h1]
    exact mul_le_mul_of_nonneg_right (hk.2 x y a b ha hb hab) hc0.le
  · have hfin : IsFiniteMeasure (nuOf W (rhoOf W k)) := by
      rcases integrable_const_iff.1 hint with h | h
      · exact absurd h one_ne_zero
      · exact h
    have h1 : (nuOf W (rhoOf W k)).real Set.univ = 1 := by
      have h2 := integral_nuOf hW hrm hr0 (fun _ => (1:ℝ))
      rw [integral_const, smul_eq_mul, mul_one] at h2
      rw [h2]
      have h3 : (∫ x, (1:ℝ) * (rexp (-W x) * rhoOf W k x))
          = (∫ x, rexp (-W x) * k x) * c := by
        rw [← integral_mul_const]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [rhoOf, ← hc]; ring
      rw [h3, hc]
      have := hpos.ne'
      have := hZW.ne'
      field_simp
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    change ENNReal.ofReal ((nuOf W (rhoOf W k)).real Set.univ) = 1
    rw [h1, ENNReal.ofReal_one]

/-- `δ_j = 1/(j+1)`. -/
def dlt (j : ℕ) : ℝ := 1 / ((j:ℝ) + 1)

lemma dlt_pos (j : ℕ) : 0 < dlt j := by unfold dlt; positivity

lemma dlt_le (j : ℕ) : dlt j ≤ 1 := by
  unfold dlt; rw [div_le_one (by positivity)]; simp

lemma dlt_lim : Tendsto dlt atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- The Gaussian weight `exp (-(|x|² - ⟨u,x⟩²)/(2δ²))`. -/
def kGauss (u : Vec n) (δ : ℝ) (x : Vec n) : ℝ := rexp (-(dot x x - dot u x ^ 2) / (2 * δ ^ 2))

lemma dot_u_rot {u : Vec (m+1)} (R : Vec (m+1) ≃ₗ[ℝ] Vec (m+1))
    (hR : ∀ x y, dot (R x) (R y) = dot x y) (hRu : R (Pi.single 0 1) = u)
    (δ : ℝ) (y : Vec (m+1)) : dot u (R (dil δ y)) = y 0 := by
  rw [← hRu, hR]
  have h1 := dot_add_single (dil δ y) 0 0 1
  have hc : dot (Pi.single 0 1) (dil δ y) = dot (dil δ y) (Pi.single 0 1) :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hc]
  have h2 : dot (dil δ y) (Pi.single 0 1) = dil δ y 0 := by simpa [dot] using h1
  rw [h2, dil_apply]; simp

lemma quad_rot {u : Vec (m+1)} (R : Vec (m+1) ≃ₗ[ℝ] Vec (m+1))
    (hR : ∀ x y, dot (R x) (R y) = dot x y) (hRu : R (Pi.single 0 1) = u)
    (δ : ℝ) (y : Vec (m+1)) :
    dot (R (dil δ y)) (R (dil δ y)) - dot u (R (dil δ y)) ^ 2
      = δ ^ 2 * ∑ i : Fin m, y i.succ ^ 2 := by
  rw [dot_u_rot R hR hRu, hR, dot_dil]; ring

lemma contDiff_kGauss (u : Vec n) (δ : ℝ) {k : WithTop ℕ∞} : ContDiff ℝ k (kGauss u δ) := by
  unfold kGauss dot; fun_prop

lemma logConcave_kGauss {u : Vec n} (hu : dot u u = 1) {δ : ℝ} (hδ : 0 < δ) :
    LogConcaveFn (kGauss u δ) := by
  refine ⟨fun x => (exp_pos _).le, fun x y a b ha hb hab => ?_⟩
  unfold kGauss
  rw [← exp_mul, ← exp_mul, ← exp_add]
  apply exp_le_exp.2
  -- the quadratic form is convex: it is the squared norm of the orthogonal projection
  set P : Vec n → Vec n := fun z i => z i - dot u z * u i with hP
  have hQ : ∀ z, dot z z - dot u z ^ 2 = ∑ i, P z i ^ 2 := by
    intro z
    have h1 : ∀ i, P z i ^ 2 = z i * z i - (2 * dot u z) * (u i * z i)
        + dot u z ^ 2 * (u i * u i) := fun i => by simp only [hP]; ring
    have h2 : ∑ i, P z i ^ 2 = dot z z - (2 * dot u z) * dot u z + dot u z ^ 2 * dot u u := by
      simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    rw [h2, hu]; ring
  have hdotlin : dot u (a • x + b • y) = a * dot u x + b * dot u y := by
    simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hconv : (∑ i, P (a • x + b • y) i ^ 2)
      ≤ a * (∑ i, P x i ^ 2) + b * ∑ i, P y i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : P (a • x + b • y) i = a * P x i + b * P y i := by
      simp only [hP, hdotlin, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hb' : b = 1 - a := by linarith
    rw [h1, hb']
    have : 0 ≤ a * (1 - a) * (P x i - P y i) ^ 2 :=
      mul_nonneg (mul_nonneg ha (by linarith)) (sq_nonneg _)
    nlinarith
  rw [hQ, hQ, hQ]
  have h2 : (0:ℝ) < 2 * δ ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ h2.le
  linarith

lemma kGauss_even (u : Vec n) (δ : ℝ) (x : Vec n) : kGauss u δ (-x) = kGauss u δ x := by
  simp [kGauss, dot]

lemma exp_neg_prod (y : Vec (m+1)) (c : ℝ) :
    rexp (2 * m) * ∏ i : Fin m, rexp (-2 * |y i.succ| + c * 0)
      = rexp (∑ i : Fin m, (2 - 2 * |y i.succ|)) := by
  rw [← exp_sum, ← exp_add]
  congr 1
  simp [Finset.sum_sub_distrib, Finset.mul_sum, mul_comm]
  ring

lemma gauss_family {W : Vec (m+1) → ℝ} (hW : Continuous W) {a b : ℝ} (ha : 0 < a)
    (hlow : ∀ x, a * ‖x‖ - b ≤ W x) (hi : Integrable fun x => rexp (-W x))
    {u : Vec (m+1)} (hu : dot u u = 1) :
    ∃ ρ : ℕ → Vec (m+1) → ℝ, Concentrates W u ρ ∧
      ∀ j, Admissible W (ρ j) ∧ ContDiff ℝ (⊤ : ℕ∞) (ρ j) ∧ ∀ x, 0 < ρ j x := by
  have hZW := integral_muW_pos hi
  obtain ⟨R, hR, hRu⟩ := exists_rotation u hu
  set k : ℕ → Vec (m+1) → ℝ := fun j => kGauss u (dlt j) with hk
  set h : Vec m → ℝ := fun z => rexp (-(∑ i, z i ^ 2) / 2) with hh
  have hkval : ∀ j y, k j (R (dil (dlt j) y)) = h (fun i => y i.succ) := by
    intro j y
    simp only [hk, hh, kGauss]
    rw [neg_div, neg_div, quad_rot R hR hRu]
    have := (dlt_pos j).ne'
    congr 1; field_simp
  have hbnd : ∀ y : Vec (m+1), h (fun i => y i.succ)
      ≤ rexp (2 * m) * ∏ i : Fin m, rexp (-2 * |y i.succ|) := by
    intro y
    have h1 := exp_neg_prod y 0
    simp only [mul_zero, add_zero] at h1
    rw [h1, hh]
    apply exp_le_exp.2
    simp only
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    nlinarith [sq_nonneg (|y i.succ| - 2), sq_abs (y i.succ)]
  have hhint : Integrable h := by
    have h1 : h = fun z : Vec m => ∏ i, rexp (-(1/2) * z i ^ 2) := by
      funext z
      simp only [hh]
      rw [← exp_sum]
      congr 1
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    exact Integrable.fintype_prod (f := fun _ t => rexp (-(1/2) * t ^ 2)) (μ := fun _ => volume)
      fun _ => integrable_exp_neg_mul_sq (by norm_num)
  have hhpos : 0 < ∫ z, h z := integral_exp_pos hhint
  have hkm : ∀ j, Measurable (k j) := fun j =>
    (contDiff_kGauss u (dlt j) (k := 0)).continuous.measurable
  have hkpos : ∀ j x, 0 < k j x := fun j x => exp_pos _
  have hkle : ∀ j x, k j x ≤ 1 := by
    intro j x
    refine exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ?_) (by positivity))
    -- Cauchy–Schwarz
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u x
    have h2 : (∑ i, u i ^ 2) = 1 := by simpa [dot, sq] using hu
    rw [h2, one_mul] at this
    have h3 : dot x x = ∑ i, x i ^ 2 := by simp [dot, sq]
    rw [h3]; exact sub_nonneg.2 this
  have hpos : ∀ j, 0 < ∫ y, rexp (-W y) * k j y := by
    intro j
    have hint : Integrable fun y => rexp (-W y) * k j y := by
      refine hi.mono' (by
        have := hkm j
        exact (Real.continuous_exp.comp hW.neg).aestronglyMeasurable.mul
          this.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (hkpos j x).le)]
      exact mul_le_of_le_one_right (exp_pos _).le (hkle j x)
    have h1 : (fun y => rexp (-W y) * k j y) = fun y => rexp (-W y +
        (-(dot y y - dot u y ^ 2) / (2 * dlt j ^ 2))) := by
      funext y; rw [exp_add]; rfl
    rw [h1] at hint ⊢
    exact integral_exp_pos hint
  have hconc : Concentrates W u (fun j => rhoOf W (k j)) := by
    refine concentrates_of hW ha hlow hZW hu R hR hRu dlt dlt_pos dlt_le dlt_lim k hkm
      (fun j x => (hkpos j x).le) h hhpos (fun j y => ?_) (ae_of_all _ fun y => ?_) hpos
    · rw [hkval]; exact hbnd y
    · simp only [hkval]; exact tendsto_const_nhds
  refine ⟨_, hconc, fun j => ?_⟩
  refine ⟨admissible_rhoOf hW hZW (hkm j) (logConcave_kGauss hu (dlt_pos j))
    (kGauss_even u _) (hpos j)
    ((hconc (fun _ => (1:ℝ)) continuous_const (PolyBdd.const 1)).1 j), ?_, fun x => ?_⟩
  · exact (contDiff_kGauss u (dlt j)).mul contDiff_const
  · exact mul_pos (hkpos j x) (div_pos hZW (hpos j))

/-- The linear map whose unit ball is the ellipsoid `(|x|² - ⟨u,x⟩²)/δ² + δ² ⟨u,x⟩² ≤ 1`. -/
lemma ellipsoid_family {W : Vec (m+1) → ℝ} (hW : Continuous W) {a b : ℝ} (ha : 0 < a)
    (hlow : ∀ x, a * ‖x‖ - b ≤ W x) (hi : Integrable fun x => rexp (-W x))
    {u : Vec (m+1)} (hu : dot u u = 1) :
    ∃ N : ℕ → Vec (m+1) ≃ₗ[ℝ] Vec (m+1),
      Concentrates W u (fun j => (ellipsoid (N j)).indicator
        fun _ => ((muW W).real (ellipsoid (N j)))⁻¹) := by
  have hZW := integral_muW_pos hi
  obtain ⟨R, hR, hRu⟩ := exists_rotation u hu
  -- N = (δ y₀, y') ∘ (rotation ∘ dilation)⁻¹
  have hdne : ∀ j, dlt j ≠ 0 := fun j => (dlt_pos j).ne'
  let first : ℕ → Vec (m+1) ≃ₗ[ℝ] Vec (m+1) := fun j =>
    (dilEquiv (dlt j)⁻¹ (inv_ne_zero (hdne j))).trans
      (LinearEquiv.smulOfNeZero ℝ (Vec (m+1)) (dlt j) (hdne j))
  set N : ℕ → Vec (m+1) ≃ₗ[ℝ] Vec (m+1) := fun j =>
    ((dilEquiv (dlt j) (hdne j)).trans R).symm.trans (first j) with hN
  have hfirst : ∀ j y, (∑ i, (first j y i) ^ 2)
      = dlt j ^ 2 * y 0 ^ 2 + ∑ i : Fin m, y i.succ ^ 2 := by
    intro j y
    have h1 : ∀ i, first j y i = (if i = 0 then dlt j else 1) * y i := by
      intro i
      change dlt j * (dil (dlt j)⁻¹ y i) = _
      rw [dil_apply]
      have := hdne j
      split <;> simp [this]
    simp only [h1]
    rw [Fin.sum_univ_succ]
    simp [Fin.succ_ne_zero, mul_pow]
  have hNval : ∀ j y, N j (R (dil (dlt j) y)) = first j y := by
    intro j y
    have h1 : ((dilEquiv (dlt j) (hdne j)).trans R) y = R (dil (dlt j) y) := rfl
    simp only [hN, LinearEquiv.trans_apply]
    congr 1
    rw [← h1]
    exact LinearEquiv.symm_apply_apply _ _
  set k : ℕ → Vec (m+1) → ℝ := fun j => (ellipsoid (N j)).indicator 1 with hk
  set h : Vec m → ℝ := {z : Vec m | ∑ i, z i ^ 2 < 1}.indicator 1 with hh
  have hkval : ∀ j y, k j (R (dil (dlt j) y))
      = if dlt j ^ 2 * y 0 ^ 2 + ∑ i : Fin m, y i.succ ^ 2 ≤ 1 then 1 else 0 := by
    intro j y
    simp only [hk, Set.indicator_apply, ellipsoid, Set.mem_setOf_eq, hNval, hfirst,
      Pi.one_apply]
  have hcontE : ∀ j, Continuous fun x => ∑ i, (N j x i) ^ 2 := by
    intro j
    have := LinearMap.continuous_of_finiteDimensional (N j).toLinearMap
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp this).pow 2
  have hEm : ∀ j, MeasurableSet (ellipsoid (N j)) := fun j =>
    (isClosed_le (hcontE j) continuous_const).measurableSet
  have hkm : ∀ j, Measurable (k j) := fun j => measurable_const.indicator (hEm j)
  have hk0 : ∀ j x, 0 ≤ k j x := fun j x => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hbnd : ∀ j y, k j (R (dil (dlt j) y))
      ≤ rexp (2 * m) * ∏ i : Fin m, rexp (-2 * |y i.succ|) := by
    intro j y
    have h1 := exp_neg_prod y 0
    simp only [mul_zero, add_zero] at h1
    rw [h1, hkval]
    split
    next hle =>
      refine one_le_exp (Finset.sum_nonneg fun i _ => ?_)
      have h2 : y i.succ ^ 2 ≤ ∑ i : Fin m, y i.succ ^ 2 :=
        Finset.single_le_sum (f := fun i : Fin m => y i.succ ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ i)
      have h3 : y i.succ ^ 2 ≤ 1 := h2.trans (le_trans
        (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _))) hle)
      have := (sq_le_one_iff_abs_le_one _).1 h3
      linarith
    next => exact (exp_pos _).le
  -- the limit weight
  have hsm : MeasurableSet {z : Vec m | ∑ i, z i ^ 2 < 1} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hhint : Integrable h := by
    refine (integrable_indicator_iff hsm).2 ?_
    refine (integrableOn_const (C := (1:ℝ)) ?_)
    refine (Bornology.IsBounded.measure_lt_top ?_).ne
    refine (Metric.isBounded_closedBall (x := (0 : Vec m)) (r := 1)).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    exact (Finset.single_le_sum (f := fun i => z i ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans (le_of_lt hz)
  have hhpos : 0 < ∫ z, h z := by
    have h1 : (∫ z, h z) = volume.real {z : Vec m | ∑ i, z i ^ 2 < 1} :=
      integral_indicator_one hsm
    rw [h1]
    refine ENNReal.toReal_pos ?_ ?_
    · refine ((isOpen_lt (by fun_prop) continuous_const).measure_pos volume ⟨0, ?_⟩).ne'
      simp
    · have := (integrable_indicator_iff hsm).1 hhint
      rcases (integrableOn_const_iff (C := (1:ℝ))).1 this with h | h
      · exact absurd h one_ne_zero
      · exact h.ne
  have hlim : ∀ᵐ y : Vec (m+1), Tendsto (fun j => k j (R (dil (dlt j) y))) atTop
      (𝓝 (h (fun i => y i.succ))) := by
    have h0 : ∀ᵐ y : Vec (m+1), y 0 ≠ 0 := by
      have h1 : volume {y : Vec (m+1) | y 0 = 0} = 0 := by
        have h2 : {y : Vec (m+1) | y 0 = 0}
            = Set.pi Set.univ (fun i : Fin (m+1) => if i = 0 then {0} else Set.univ) := by
          ext y
          simp only [Set.mem_setOf_eq, Set.mem_univ_pi]
          refine ⟨fun h i => ?_, fun h => by simpa using h 0⟩
          split
          next hi => simpa [hi] using h
          next => trivial
        rw [h2, volume_pi_pi]
        exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp)
      rw [ae_iff]; simpa using h1
    filter_upwards [h0] with y hy
    simp only [hkval]
    set S := ∑ i : Fin m, y i.succ ^ 2 with hS
    have ht : Tendsto (fun j => dlt j ^ 2 * y 0 ^ 2 + S) atTop (𝓝 S) := by
      have := ((dlt_lim.pow 2).mul_const (y 0 ^ 2)).add_const S
      simpa using this
    have hhS : h (fun i => y i.succ) = if S < 1 then 1 else 0 := by
      simp only [hh, Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply, hS]
    rw [hhS]
    refine tendsto_const_nhds.congr' ?_
    rcases lt_or_ge S 1 with h1 | h1
    · filter_upwards [ht.eventually_lt_const h1] with j hj
      rw [if_pos h1, if_pos hj.le]
    · refine Eventually.of_forall fun j => ?_
      have h2 : 0 < dlt j ^ 2 * y 0 ^ 2 := by
        have h3 : 0 < dlt j := dlt_pos j
        have h4 : 0 < y 0 ^ 2 := by positivity
        positivity
      have h5 : ¬ (dlt j ^ 2 * y 0 ^ 2 + S ≤ 1) := by linarith
      simp [if_neg (not_lt.2 h1), if_neg h5]
  have hkprod : ∀ j, (fun y => rexp (-W y) * k j y)
      = (ellipsoid (N j)).indicator (fun y => rexp (-W y)) := by
    intro j; funext y
    simp only [hk]
    by_cases hy : y ∈ ellipsoid (N j) <;> simp [hy]
  have hpos : ∀ j, 0 < ∫ y, rexp (-W y) * k j y := by
    intro j
    rw [hkprod, integral_indicator (hEm j)]
    have hvol : 0 < volume (ellipsoid (N j)) := by
      refine lt_of_lt_of_le ((isOpen_lt (hcontE j) continuous_const).measure_pos volume
        ⟨0, ?_⟩) (measure_mono fun x (hx : _ < (1:ℝ)) => le_of_lt hx)
      simp
      try exact zero_lt_one
    have : NeZero (volume.restrict (ellipsoid (N j))) :=
      ⟨fun h => hvol.ne' (Measure.restrict_eq_zero.1 h)⟩
    exact integral_exp_pos hi.integrableOn
  have hrho : ∀ j, (ellipsoid (N j)).indicator
      (fun _ => ((muW W).real (ellipsoid (N j)))⁻¹) = rhoOf W (k j) := by
    intro j
    have h1 : (muW W).real (ellipsoid (N j))
        = (∫ y, rexp (-W y) * k j y) / ∫ y, rexp (-W y) := by
      rw [← integral_indicator_one (hEm j), integral_muW hW]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [hk]; ring
    funext x
    rw [rhoOf, h1, inv_div]
    simp only [hk]
    by_cases hx : x ∈ ellipsoid (N j) <;> simp [hx]
  have hconc : Concentrates W u (fun j => rhoOf W (k j)) :=
    concentrates_of hW ha hlow hZW hu R hR hRu dlt dlt_pos dlt_le dlt_lim k hkm hk0 h hhpos
      hbnd hlim hpos
  exact ⟨N, by simpa only [hrho] using hconc⟩

end Families

/-! ## Theorem 1 -/

/-- Homogeneity: `Z(c x) = Z(x)/|c|`. -/
lemma Zfun_smul (W : Vec n → ℝ) (c : ℝ) (x : Vec n) : Zfun W (c • x) = |c⁻¹| * Zfun W x := by
  unfold Zfun
  have h := Measure.integral_comp_mul_right (fun t : ℝ => rexp (-W (t • x))) c
  simp only [smul_eq_mul] at h
  simpa only [smul_smul] using h

lemma dot_self_nonneg (x : Vec n) : 0 ≤ dot x x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

lemma dot_self_pos {x : Vec n} (hx : x ≠ 0) : 0 < dot x x := by
  refine lt_of_le_of_ne (dot_self_nonneg x) fun h => hx ?_
  funext i
  exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ Finset.univ) => mul_self_nonneg (x j))).1 h.symm i (Finset.mem_univ i))

lemma ball_of_const {W : Vec n → ℝ} (hW : GoodPotential W) (hn : 2 ≤ n)
    (hG : ∀ u q : Vec n, dot u u = 1 → dot q q = 1 → dot u q = 0 → Gam W u q = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Vec n, x ≠ 0 → Zfun W x = c / √(dot x x) := by
  have hn0 : 0 < n := by omega
  obtain ⟨a, b, ha, hlow⟩ := linear_lower_bound (continuous_W hW) hW.convex hW.even hW.integrable
  set e : Vec n := Pi.single ⟨0, hn0⟩ 1 with he
  have hee : dot e e = 1 := by
    have h1 : dot e e = e ⟨0, hn0⟩ := by
      have := dot_add_single e 0 ⟨0, hn0⟩ 1
      simpa [dot, ← he] using this
    rw [h1]; simp [he]
  refine ⟨Zfun W e, Zfun_pos (continuous_W hW) ha hlow hn0 hee, fun x hx => ?_⟩
  set r := √(dot x x) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (dot_self_pos hx)
  have hr2 : r ^ 2 = dot x x := Real.sq_sqrt (dot_self_nonneg x)
  have hxu : dot (r⁻¹ • x) (r⁻¹ • x) = 1 := by
    have h1 : dot (r⁻¹ • x) (r⁻¹ • x) = r⁻¹ * r⁻¹ * dot x x := by
      simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, ← hr2]; field_simp
  have h1 := Zfun_const hW hn hG _ _ hxu hee
  rw [Zfun_smul, inv_inv, abs_of_pos hr0] at h1
  rw [eq_div_iff hr0.ne', mul_comm]; exact h1

/-- **Theorem 1, restricted to smooth positive densities.** -/
theorem theorem1_smooth {n : ℕ} (hn : 2 ≤ n) {W : Vec n → ℝ} (hW : GoodPotential W)
    (hH : HereditarilyConvexSmooth W) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Vec n, x ≠ 0 → Zfun W x = c / √(dot x x) := by
  refine ball_of_const hW hn fun u q hu hq huq => ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 0 < m := by omega
  obtain ⟨a, b, ha, hlow⟩ := linear_lower_bound (continuous_W hW) hW.convex hW.even hW.integrable
  obtain ⟨ρ, hconc, hρ⟩ := gauss_family (continuous_W hW) ha hlow hW.integrable hu
  exact core hm hW ha hlow hu hq huq ρ hconc
    fun j => hH _ (hρ j).1 (hρ j).2.1 (hρ j).2.2

/-- **Theorem 1, restricted to conditioned measures on origin-centred ellipsoids.** -/
theorem theorem1_ellipsoids {n : ℕ} (hn : 2 ≤ n) {W : Vec n → ℝ} (hW : GoodPotential W)
    (hH : HereditarilyConvexEllipsoids W) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Vec n, x ≠ 0 → Zfun W x = c / √(dot x x) := by
  refine ball_of_const hW hn fun u q hu hq huq => ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 0 < m := by omega
  obtain ⟨a, b, ha, hlow⟩ := linear_lower_bound (continuous_W hW) hW.convex hW.even hW.integrable
  obtain ⟨N, hconc⟩ := ellipsoid_family (continuous_W hW) ha hlow hW.integrable hu
  exact core hm hW ha hlow hu hq huq _ hconc fun j => hH (N j)

lemma HereditarilyConvex.smooth {W : Vec n → ℝ} (h : HereditarilyConvex W) :
    HereditarilyConvexSmooth W := fun ρ hρ _ _ => h ρ hρ

/-- **Theorem 1.** If `μ ∝ exp (-W)` is hereditarily convex then `Z(x) = c/|x|`. -/
theorem theorem1 {n : ℕ} (hn : 2 ≤ n) {W : Vec n → ℝ} (hW : GoodPotential W)
    (hH : HereditarilyConvex W) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Vec n, x ≠ 0 → Zfun W x = c / √(dot x x) :=
  theorem1_smooth hn hW hH.smooth

lemma K1_eq_of_Zfun {W : Vec n → ℝ} (hW : GoodPotential W) (hn : 0 < n)
    (S : Vec n ≃ₗ[ℝ] Vec n) {c : ℝ} (hc : 0 < c)
    (hZ : ∀ x : Vec n, x ≠ 0 → Zfun W x = c / √(dot (S x) (S x))) :
    K1 W = {x | dot (S x) (S x) ≤ (c / 2) ^ 2} := by
  obtain ⟨a, b, ha, hlow⟩ := linear_lower_bound (continuous_W hW) hW.convex hW.even hW.integrable
  ext x
  by_cases hx : x = 0
  · subst hx
    have h1 : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (rexp (-W (t • (0 : Vec n))))) = ⊤ := by
      simp only [smul_zero, setLIntegral_const, Real.volume_Ioi]
      rw [ENNReal.mul_top]
      simpa using exp_pos (-W 0)
    simp only [K1, Set.mem_setOf_eq, h1, le_top, map_zero, true_iff]
    have h2 : dot (0 : Vec n) 0 = 0 := by simp [dot]
    rw [h2]; positivity
  -- integrability on the line through x
  have hr0 : 0 < √(dot x x) := Real.sqrt_pos.2 (dot_self_pos hx)
  set r := √(dot x x) with hr
  have hr2 : r ^ 2 = dot x x := Real.sq_sqrt (dot_self_nonneg x)
  have hxu : dot (r⁻¹ • x) (r⁻¹ • x) = 1 := by
    have h1 : dot (r⁻¹ • x) (r⁻¹ • x) = r⁻¹ * r⁻¹ * dot x x := by
      simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, ← hr2]; field_simp
  have hi : Integrable fun t : ℝ => rexp (-W (t • x)) := by
    have h1 : Integrable fun t : ℝ => rexp (-W (t • (r⁻¹ • x))) := by
      simpa using integrable_line_vec (continuous_W hW) ha hlow hn hxu (F := fun _ => (1:ℝ))
        continuous_const (PolyBdd.const 1)
    have h2 := h1.comp_mul_right' (R := r) hr0.ne'
    refine h2.congr (ae_of_all _ fun t => ?_)
    simp only [smul_smul]
    rw [mul_assoc, mul_inv_cancel₀ hr0.ne', mul_one]
  have hhalf : Zfun W x = 2 * ∫ t in Set.Ioi (0 : ℝ), rexp (-W (t • x)) := by
    have h1 : (fun t : ℝ => rexp (-W (|t| • x))) = fun t : ℝ => rexp (-W (t • x)) := by
      funext t
      rcases le_or_gt 0 t with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, neg_smul, hW.even]
    have h2 := integral_comp_abs (f := fun t : ℝ => rexp (-W (t • x)))
    rw [h1] at h2
    exact h2
  have hS0 : 0 < dot (S x) (S x) := dot_self_pos (by simpa using hx)
  have hsq : 0 < √(dot (S x) (S x)) := Real.sqrt_pos.2 hS0
  simp only [K1, Set.mem_setOf_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ fun t => (exp_pos _).le),
    ENNReal.one_le_ofReal]
  have h3 : (∫ t in Set.Ioi (0 : ℝ), rexp (-W (t • x))) = c / 2 / √(dot (S x) (S x)) := by
    have := hZ x hx
    rw [hhalf] at this
    have e1 : c / 2 / √(dot (S x) (S x)) = c / √(dot (S x) (S x)) / 2 := by ring
    rw [e1, ← this]; ring
  rw [h3, one_le_div hsq, Real.sqrt_le_left (by positivity)]

/-- **Theorem 1, geometric form:** `K₁` is a Euclidean ball centred at the origin. -/
theorem theorem1_ball {n : ℕ} (hn : 2 ≤ n) {W : Vec n → ℝ} (hW : GoodPotential W)
    (hH : HereditarilyConvex W) :
    ∃ r : ℝ, 0 < r ∧ K1 W = {x | ∑ i, x i ^ 2 ≤ r ^ 2} := by
  obtain ⟨c, hc, h⟩ := theorem1 hn hW hH
  refine ⟨c / 2, by positivity, ?_⟩
  have h1 := K1_eq_of_Zfun hW (by omega) (LinearEquiv.refl ℝ (Vec n)) hc (by simpa using h)
  simpa [dot, sq] using h1

/-! ## Linear images -/

lemma map_muW {W : Vec n → ℝ} (hW : Continuous W) (S : Vec n ≃ₗ[ℝ] Vec n) :
    (muW W).map S = muW (fun y => W (S.symm y)) := by
  have hScont : Continuous S := LinearMap.continuous_of_finiteDimensional S.toLinearMap
  have hSi : Continuous S.symm := LinearMap.continuous_of_finiteDimensional S.symm.toLinearMap
  obtain ⟨c, hc, hcov⟩ := exists_cov S
  have hZ : (∫ y, rexp (-W (S.symm y))) = c * ∫ y, rexp (-W y) := by
    rw [hcov]; simp
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hScont.measurable hs]
  unfold muW
  rw [withDensity_apply _ (hs.preimage hScont.measurable), withDensity_apply _ hs, hZ]
  -- change variables in the lower integral
  have hdet : LinearMap.det (S.symm : Vec n →ₗ[ℝ] Vec n) ≠ 0 :=
    (LinearEquiv.isUnit_det' S.symm).ne_zero
  have hdet' : LinearMap.det (S : Vec n →ₗ[ℝ] Vec n) ≠ 0 := (LinearEquiv.isUnit_det' S).ne_zero
  have hmap : Measure.map S volume = ENNReal.ofReal
      |(LinearMap.det (S : Vec n →ₗ[ℝ] Vec n))⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Vec n)) hdet'
  set r : ℝ := |(LinearMap.det (S : Vec n →ₗ[ℝ] Vec n))⁻¹| with hr
  have hr0 : 0 < r := abs_pos.2 (inv_ne_zero hdet')
  have hcr : c * r = 1 := by
    let e := S.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
    have h1 : ∀ g : Vec n → ℝ, ∫ y, g (S y) = r * ∫ x, g x := by
      intro g
      have h2 : ∫ x, g x ∂(Measure.map e volume) = ∫ y, g (e y) := integral_map_equiv e g
      have h3 : Measure.map e volume = ENNReal.ofReal r • volume := hmap
      rw [h3, integral_smul_measure, ENNReal.toReal_ofReal hr0.le, smul_eq_mul] at h2
      exact h2.symm
    have h4 := hcov (fun x => rexp (-∑ i, (S.symm x i) ^ 2))
    have h5 := h1 (fun x => rexp (-∑ i, (S.symm x i) ^ 2))
    simp only [LinearEquiv.symm_apply_apply] at h4 h5
    have hpos : 0 < ∫ x : Vec n, rexp (-∑ i, (S.symm x i) ^ 2) := by
      have hi : Integrable fun y : Vec n => rexp (-∑ i, (y i) ^ 2) := by
        have h6 : (fun y : Vec n => rexp (-∑ i, (y i) ^ 2))
            = fun y => ∏ i, rexp (-1 * (y i) ^ 2) := by
          funext y; rw [← exp_sum, ← Finset.sum_neg_distrib]; simp
        rw [h6]
        exact Integrable.fintype_prod (f := fun _ t => rexp (-1 * t ^ 2)) (μ := fun _ => volume)
          fun _ => integrable_exp_neg_mul_sq one_pos
      have h7 : 0 < ∫ y : Vec n, rexp (-∑ i, (y i) ^ 2) := integral_exp_pos hi
      have h8 := h1 (fun x => rexp (-∑ i, (S.symm x i) ^ 2))
      simp only [LinearEquiv.symm_apply_apply] at h8
      rw [h8] at h7
      exact pos_of_mul_pos_right h7 hr0.le
    rw [h5] at h4
    have h9 : (c * r - 1) * ∫ x : Vec n, rexp (-∑ i, (S.symm x i) ^ 2) = 0 := by
      linear_combination -h4
    have := (mul_eq_zero.1 h9).resolve_right hpos.ne'
    linarith
  set Z := ∫ y, rexp (-W y)
  set f : Vec n → ENNReal := fun y => ENNReal.ofReal (rexp (-W (S.symm y)) / (c * Z)) with hf
  have hfm : Measurable f := by
    have : Continuous fun y => W (S.symm y) := hW.comp hSi
    exact ((Real.continuous_exp.comp this.neg).measurable.div_const _).ennreal_ofReal
  have h1 : ∫⁻ y in s, f y ∂(Measure.map S volume) = ∫⁻ x in S ⁻¹' s, f (S x) :=
    setLIntegral_map hs hfm hScont.measurable
  rw [hmap, Measure.restrict_smul, lintegral_smul_measure] at h1
  have h2 : (∫⁻ x in S ⁻¹' s, ENNReal.ofReal (rexp (-W x) / Z))
      = ENNReal.ofReal c * ∫⁻ x in S ⁻¹' s, f (S x) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    simp only [hf, LinearEquiv.symm_apply_apply]
    rw [← ENNReal.ofReal_mul hc.le]
    congr 1
    field_simp
  rw [h2, ← h1, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hc.le, hcr, ENNReal.ofReal_one,
    one_mul]

lemma pd_comp_linear {f : Vec n → ℝ} (hf : Differentiable ℝ f) (L : Vec n →L[ℝ] Vec n)
    (i : Fin n) (y : Vec n) :
    pd i (fun y => f (L y)) y = ∑ k, L (Pi.single i 1) k * pd k f (L y) := by
  have h : HasFDerivAt (fun y => f (L y)) ((fderiv ℝ f (L y)).comp L) y :=
    (hf (L y)).hasFDerivAt.comp y L.hasFDerivAt
  unfold pd
  rw [h.fderiv]
  exact fderiv_apply_eq_sum f (L y) _

lemma GoodPotential.comp_linear {W : Vec n → ℝ} (hW : GoodPotential W)
    (S : Vec n ≃ₗ[ℝ] Vec n) : GoodPotential (fun y => W (S.symm y)) := by
  set L : Vec n →L[ℝ] Vec n := (S.symm.toContinuousLinearEquiv : Vec n →L[ℝ] Vec n) with hL
  have hfun : (fun y => W (S.symm y)) = fun y => W (L y) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hfun]; exact hW.smooth.comp L.contDiff
  · have := hW.convex.comp_linearMap S.symm.toLinearMap
    exact this
  · intro x; simp only [map_neg, hW.even]
  · obtain ⟨c, hc, hcov⟩ := exists_cov S.symm
    have h1 : Integrable fun x => rexp (-W x) := hW.integrable
    let e := S.symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
    have hdet : LinearMap.det (S.symm : Vec n →ₗ[ℝ] Vec n) ≠ 0 :=
      (LinearEquiv.isUnit_det' S.symm).ne_zero
    have hmap : Measure.map e volume = ENNReal.ofReal
        |(LinearMap.det (S.symm : Vec n →ₗ[ℝ] Vec n))⁻¹| • volume :=
      Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Vec n)) hdet
    have h2 : Integrable (fun x => rexp (-W x)) (Measure.map e volume) := by
      rw [hmap]; exact h1.smul_measure ENNReal.ofReal_ne_top
    exact (integrable_map_equiv e _).1 h2
  · obtain ⟨C, k, hgr⟩ := hW.growth
    obtain ⟨K, hK0, hK⟩ := L.bound
    have hWd : Differentiable ℝ W := hW.smooth.differentiable (by norm_num)
    have hpdd : ∀ j, Differentiable ℝ (pd j W) := fun j =>
      (contDiff_pd hW.smooth j).differentiable one_ne_zero
    have hC : 0 ≤ max C 0 := le_max_right _ _
    set A : ℝ := ∑ i : Fin n, ∑ l : Fin n, |L (Pi.single i 1) l| with hA
    have hA0 : 0 ≤ A :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hrow : ∀ i, ∑ l, |L (Pi.single i 1) l| ≤ A := fun i =>
      Finset.single_le_sum (f := fun i : Fin n => ∑ l, |L (Pi.single i 1) l|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    set B : ℝ := max C 0 * (1 + K) ^ k with hB
    have hB0 : 0 ≤ B := by positivity
    have hbase : ∀ y : Vec n, max C 0 * (1 + ‖L y‖) ^ k ≤ B * (1 + ‖y‖) ^ k := by
      intro y
      rw [hB, mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) hC
      nlinarith [hK y, norm_nonneg y]
    have hsum : ∀ (i : Fin n) (y : Vec n) (g : Fin n → ℝ) (M : ℝ), 0 ≤ M →
        (∀ l, |g l| ≤ M) → |∑ l, L (Pi.single i 1) l * g l| ≤ A * M := by
      intro i y g M hM hg
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ l, |L (Pi.single i 1) l * g l| ≤ ∑ l, |L (Pi.single i 1) l| * M :=
            Finset.sum_le_sum fun l _ => by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg l) (abs_nonneg _)
        _ = (∑ l, |L (Pi.single i 1) l|) * M := by rw [Finset.sum_mul]
        _ ≤ A * M := mul_le_mul_of_nonneg_right (hrow i) hM
    refine ⟨A * B + A * (A * B), k, fun y i => ?_⟩
    have hP : (0:ℝ) ≤ (1 + ‖y‖) ^ k := by positivity
    have h1 : ∀ (i : Fin n) (y : Vec n), pd i (fun y => W (S.symm y)) y
        = ∑ l, L (Pi.single i 1) l * pd l W (L y) := fun i y => pd_comp_linear hWd L i y
    have hW1 : ∀ l, |pd l W (L y)| ≤ B * (1 + ‖y‖) ^ k := fun l =>
      ((hgr (L y) l).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))).trans
        (hbase y)
    have hW2 : ∀ l l', |pd l (pd l' W) (L y)| ≤ B * (1 + ‖y‖) ^ k := fun l l' =>
      (((hgr (L y) l).2 l').trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))).trans (hbase y)
    have e1 : 0 ≤ A * B * (1 + ‖y‖) ^ k := mul_nonneg (mul_nonneg hA0 hB0) hP
    have e2 : 0 ≤ A * (A * B) * (1 + ‖y‖) ^ k :=
      mul_nonneg (mul_nonneg hA0 (mul_nonneg hA0 hB0)) hP
    constructor
    · rw [h1]
      refine (hsum i y _ _ (mul_nonneg hB0 hP) hW1).trans ?_
      nlinarith
    · intro j
      have h2 : pd j (fun y => W (S.symm y))
          = fun y => ∑ l, L (Pi.single j 1) l * pd l W (L y) := funext fun y => h1 j y
      rw [h2]
      have h3 : pd i (fun y => ∑ l, L (Pi.single j 1) l * pd l W (L y)) y
          = ∑ l, L (Pi.single j 1) l * ∑ l', L (Pi.single i 1) l' * pd l' (pd l W) (L y) := by
        have h4 : ∀ l, HasFDerivAt (fun y => pd l W (L y))
            ((fderiv ℝ (pd l W) (L y)).comp L) y := fun l =>
          (hpdd l (L y)).hasFDerivAt.comp y L.hasFDerivAt
        have h5 := HasFDerivAt.fun_sum (u := Finset.univ)
          (fun l _ => (h4 l).const_mul (L (Pi.single j 1) l))
        unfold pd at h5 ⊢
        rw [h5.fderiv]
        simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.comp_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        exact fderiv_apply_eq_sum _ _ _
      rw [h3]
      have h6 : ∀ l, |∑ l', L (Pi.single i 1) l' * pd l' (pd l W) (L y)|
          ≤ A * (B * (1 + ‖y‖) ^ k) := fun l =>
        hsum i y _ _ (mul_nonneg hB0 hP) fun l' => hW2 l' l
      refine (hsum j y _ _ (mul_nonneg hA0 (mul_nonneg hB0 hP)) h6).trans ?_
      nlinarith

/-- **Theorem 1, second part:** if a linear image of `μ` is hereditarily convex, then `K₁` is an
ellipsoid centred at the origin. -/
theorem theorem1_linear {n : ℕ} (hn : 2 ≤ n) {W : Vec n → ℝ} (hW : GoodPotential W)
    (S : Vec n ≃ₗ[ℝ] Vec n) (hH : HereditarilyConvex (fun y => W (S.symm y))) :
    (muW W).map S = muW (fun y => W (S.symm y)) ∧
    ∃ r : ℝ, 0 < r ∧ K1 W = {x | ∑ i, (S x i) ^ 2 ≤ r ^ 2} := by
  refine ⟨map_muW (continuous_W hW) S, ?_⟩
  obtain ⟨c, hc, h⟩ := theorem1 hn (hW.comp_linear S) hH
  have hZ : ∀ x : Vec n, x ≠ 0 → Zfun W x = c / √(dot (S x) (S x)) := by
    intro x hx
    have h1 := h (S x) (by simpa using hx)
    have h2 : Zfun (fun y => W (S.symm y)) (S x) = Zfun W x := by
      unfold Zfun
      simp
    rwa [h2] at h1
  refine ⟨c / 2, by positivity, ?_⟩
  have h3 := K1_eq_of_Zfun hW (by omega) S hc hZ
  simpa [dot, sq] using h3

/-! ## Corollary 2 -/

/-- `W(x) = (ε/2)|x|² + Σ xᵢ^p`. -/
def Wp (n p : ℕ) (ε : ℝ) (x : Vec n) : ℝ := ε / 2 * (∑ i, x i ^ 2) + ∑ i, x i ^ p

lemma pd_Wp (n p : ℕ) (ε : ℝ) (i : Fin n) :
    pd i (Wp n p ε) = fun x => ε * x i + p * x i ^ (p - 1) := by
  funext x
  have hd : DifferentiableAt ℝ (Wp n p ε) x := by
    unfold Wp; fun_prop
  refine pd_eq_of_line hd ?_
  have hx : ∀ j : Fin n, HasDerivAt (fun s : ℝ => (x + s • (Pi.single i 1 : Vec n)) j)
      ((Pi.single i 1 : Vec n) j) 0 := by
    intro j
    have h1 := ((hasDerivAt_id (0:ℝ)).mul_const ((Pi.single i 1 : Vec n) j)).const_add (x j)
    exact h1.congr_deriv (one_mul _)
  have h := ((HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hx j).pow 2).const_mul
    (ε/2)).add (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hx j).pow p)
  refine h.congr_deriv ?_
  have h1 : ∀ (F : Fin n → ℝ), ∑ j, F j * (Pi.single i 1 : Vec n) j = F i := by
    intro F
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  rw [h1, h1]
  simp; ring

lemma pd_pd_Wp (n p : ℕ) (ε : ℝ) (i j : Fin n) (x : Vec n) :
    pd i (pd j (Wp n p ε)) x
      = if i = j then ε + p * ((p - 1 : ℕ) * x j ^ (p - 1 - 1)) else 0 := by
  rw [pd_Wp]
  have hd : DifferentiableAt ℝ (fun x : Vec n => ε * x j + p * x j ^ (p - 1)) x := by fun_prop
  refine pd_eq_of_line hd ?_
  have hx : HasDerivAt (fun s : ℝ => (x + s • (Pi.single i 1 : Vec n)) j)
      ((Pi.single i 1 : Vec n) j) 0 := by
    have h1 := ((hasDerivAt_id (0:ℝ)).mul_const ((Pi.single i 1 : Vec n) j)).const_add (x j)
    exact h1.congr_deriv (one_mul _)
  have h := (hx.const_mul ε).add ((hx.pow (p-1)).const_mul (p:ℝ))
  refine h.congr_deriv ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Pi.single_eq_of_ne (Ne.symm hij)]

/-- The potentials of Corollary 2 satisfy the hypotheses of Theorem 1. -/
lemma good_Wp (n p : ℕ) (ε : ℝ) (hp : Even p) (hp4 : 4 ≤ p) (hε : 0 ≤ ε) :
    GoodPotential (Wp n p ε) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Wp; fun_prop
  · have hconv : ∀ (i : Fin n) (k : ℕ), Even k →
        ConvexOn ℝ Set.univ (fun x : Vec n => x i ^ k) := by
      intro i k hk
      have := (hk.convexOn_pow (𝕜 := ℝ)).comp_linearMap (LinearMap.proj (R := ℝ)
        (φ := fun _ : Fin n => ℝ) i)
      exact this
    have hsum : ∀ (k : ℕ), Even k → ConvexOn ℝ Set.univ (fun x : Vec n => ∑ i, x i ^ k) := by
      intro k hk
      have h : ∀ s : Finset (Fin n),
          ConvexOn ℝ Set.univ (fun x : Vec n => ∑ i ∈ s, x i ^ k) := by
        intro s
        induction s using Finset.induction with
        | empty => simpa using convexOn_const (0:ℝ) convex_univ
        | insert a s ha ih =>
            simp only [Finset.sum_insert ha]
            exact (hconv a k hk).add ih
      exact h Finset.univ
    exact ((hsum 2 even_two).smul (by positivity : (0:ℝ) ≤ ε/2)).add (hsum p hp)
  · intro x
    simp only [Wp, Pi.neg_apply, neg_sq, hp.neg_pow]
  · have hle : ∀ x : Vec n, rexp (-Wp n p ε x) ≤ ∏ i, rexp (1 - x i ^ 2) := by
      intro x
      rw [← exp_sum]
      apply exp_le_exp.2
      have h1 : ∀ i : Fin n, x i ^ 2 - 1 ≤ x i ^ p := by
        intro i
        obtain ⟨m, hm⟩ := hp
        have h2 : x i ^ p = (x i ^ 2) ^ m := by rw [← pow_mul]; congr 1; omega
        rw [h2]
        rcases le_or_gt (x i ^ 2) 1 with h | h
        · have := pow_nonneg (sq_nonneg (x i)) m
          linarith
        · have := le_self_pow₀ h.le (show m ≠ 0 by omega)
          linarith
      have h3 : ∑ i : Fin n, (x i ^ 2 - 1) ≤ ∑ i, x i ^ p := Finset.sum_le_sum fun i _ => h1 i
      have h4 : (0:ℝ) ≤ ε / 2 * ∑ i, x i ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h5 : ∑ i : Fin n, (1 - x i ^ 2) = -∑ i : Fin n, (x i ^ 2 - 1) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      unfold Wp
      linarith
    have hi : Integrable fun x : Vec n => ∏ i, rexp (1 - x i ^ 2) := by
      refine Integrable.fintype_prod (f := fun _ t => rexp (1 - t ^ 2)) (μ := fun _ => volume)
        fun _ => ?_
      have h1 : (fun t : ℝ => rexp (1 - t ^ 2)) = fun t => rexp 1 * rexp (-1 * t ^ 2) := by
        funext t; rw [← exp_add]; congr 1; ring
      rw [h1]; exact (integrable_exp_neg_mul_sq one_pos).const_mul _
    refine hi.mono' ?_ (ae_of_all _ fun x => ?_)
    · have : Continuous (Wp n p ε) := by unfold Wp; fun_prop
      exact (Real.continuous_exp.comp this.neg).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (exp_pos _).le]; exact hle x
  · refine ⟨ε + p * (p - 1 : ℕ) + p, p, fun x i => ?_⟩
    have h1 : (1:ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    have hxi : |x i| ≤ 1 + ‖x‖ := by
      have := norm_le_pi_norm x i
      rw [Real.norm_eq_abs] at this
      linarith
    have hpow : ∀ k ≤ p, |x i| ^ k ≤ (1 + ‖x‖) ^ p := fun k hk =>
      (pow_le_pow_left₀ (abs_nonneg _) hxi k).trans (pow_le_pow_right₀ h1 hk)
    have hx1 : |x i| ≤ (1 + ‖x‖) ^ p := by simpa using hpow 1 (by omega)
    have h0 : (1:ℝ) ≤ (1 + ‖x‖) ^ p := one_le_pow₀ h1
    have hc : (0:ℝ) ≤ (p:ℝ) * (p - 1 : ℕ) := by positivity
    refine ⟨?_, fun j => ?_⟩
    · rw [pd_Wp]
      simp only
      have h2 : |ε * x i + p * x i ^ (p - 1)| ≤ ε * |x i| + p * |x i| ^ (p - 1) := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hε, Nat.abs_cast]
      refine h2.trans ?_
      have h3 := mul_le_mul_of_nonneg_left hx1 hε
      have h4 := mul_le_mul_of_nonneg_left (hpow (p-1) (by omega)) (Nat.cast_nonneg (α := ℝ) p)
      nlinarith [mul_nonneg hc (zero_le_one.trans h0)]
    · rw [pd_pd_Wp]
      split
      next hij =>
        subst hij
        have h2 : |ε + p * ((p - 1 : ℕ) * x i ^ (p - 1 - 1))|
            = ε + p * ((p - 1 : ℕ) * |x i| ^ (p - 1 - 1)) := by
          have he : Even (p - 1 - 1) := by
            obtain ⟨m, hm⟩ := hp
            exact ⟨m - 1, by omega⟩
          rw [he.pow_abs, abs_of_nonneg]
          have := he.pow_nonneg (x i)
          positivity
        rw [h2]
        have h4 := mul_le_mul_of_nonneg_left (hpow (p-1-1) (by omega)) hc
        have h5 := mul_le_mul_of_nonneg_left h0 hε
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (zero_le_one.trans h0)]
      next =>
        rw [abs_zero]
        have : 0 ≤ ε + p * (p - 1 : ℕ) + p := by positivity
        positivity

/-- For the potentials of Corollary 2, `K₁` is not an ellipsoid. -/
lemma not_ellipsoid_Wp (n p : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hp : Even p) (hp4 : 4 ≤ p) (hε : 0 ≤ ε)
    (S : Vec n ≃ₗ[ℝ] Vec n) (c : ℝ) (hc : 0 < c)
    (hZ : ∀ x : Vec n, x ≠ 0 → Zfun (Wp n p ε) x = c / √(dot (S x) (S x))) : False := by
  have hG := good_Wp n p ε hp hp4 hε
  obtain ⟨a, b, ha, hlow⟩ := linear_lower_bound (continuous_W hG) hG.convex hG.even hG.integrable
  have hn0 : 0 < n := by omega
  set i₀ : Fin n := ⟨0, by omega⟩ with hi₀
  set i₁ : Fin n := ⟨1, by omega⟩ with hi₁
  have h01 : i₀ ≠ i₁ := by simp [hi₀, hi₁, Fin.ext_iff]
  set e₀ : Vec n := Pi.single i₀ 1 with he₀
  set e₁ : Vec n := Pi.single i₁ 1 with he₁
  set d : Vec n := e₀ + e₁ with hd
  set d' : Vec n := e₀ - e₁ with hd'
  have hne : ∀ x : Vec n, x i₀ = 1 → x ≠ 0 := fun x h h0 => by
    rw [h0] at h; exact zero_ne_one h
  have h0 : e₀ i₀ = 1 := by simp [he₀]
  have h1 : e₁ i₁ = 1 := by simp [he₁]
  have h10 : e₁ i₀ = 0 := by simp [he₁, Pi.single_eq_of_ne h01]
  have he₀0 : e₀ ≠ 0 := hne _ h0
  have he₁0 : e₁ ≠ 0 := fun h => by rw [h] at h1; exact zero_ne_one h1
  have hd0 : d ≠ 0 := hne _ (by simp [hd, h0, h10])
  have hd'0 : d' ≠ 0 := hne _ (by simp [hd', h0, h10])
  -- sums over coordinates
  have hsum : ∀ (x : Vec n) (k : ℕ), k ≠ 0 → (∀ i, i ≠ i₀ → i ≠ i₁ → x i = 0) →
      ∑ i, x i ^ k = x i₀ ^ k + x i₁ ^ k := by
    intro x k hk hx
    rw [← Finset.sum_pair (f := fun i => x i ^ k) h01]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [hx i hi.1 hi.2, zero_pow hk]
  have hWval : ∀ (x : Vec n), (∀ i, i ≠ i₀ → i ≠ i₁ → x i = 0) → ∀ t : ℝ,
      Wp n p ε (t • x) = ε / 2 * (t ^ 2 * (x i₀ ^ 2 + x i₁ ^ 2))
        + t ^ p * (x i₀ ^ p + x i₁ ^ p) := by
    intro x hx t
    unfold Wp
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [hsum x 2 two_ne_zero hx, hsum x p (by omega) hx]
  have z0 : ∀ i, i ≠ i₀ → i ≠ i₁ → e₀ i = 0 := fun i h _ => Pi.single_eq_of_ne h _
  have z1 : ∀ i, i ≠ i₀ → i ≠ i₁ → e₁ i = 0 := fun i _ h => Pi.single_eq_of_ne h _
  have zd : ∀ i, i ≠ i₀ → i ≠ i₁ → d i = 0 := fun i h h' => by
    simp [hd, z0 i h h', z1 i h h']
  have zd' : ∀ i, i ≠ i₀ → i ≠ i₁ → d' i = 0 := fun i h h' => by
    simp [hd', z0 i h h', z1 i h h']
  have h01' : e₀ i₁ = 0 := by simp [he₀, Pi.single_eq_of_ne h01.symm]
  have W0 : ∀ t, Wp n p ε (t • e₀) = ε / 2 * t ^ 2 + t ^ p := by
    intro t
    rw [hWval e₀ z0, h0, h01', zero_pow (show p ≠ 0 by omega)]
    ring
  have W1 : ∀ t, Wp n p ε (t • e₁) = ε / 2 * t ^ 2 + t ^ p := by
    intro t
    rw [hWval e₁ z1, h10, h1, zero_pow (show p ≠ 0 by omega)]
    ring
  have Wd : ∀ t, Wp n p ε (t • d) = ε / 2 * (2 * t ^ 2) + 2 * t ^ p := by
    intro t
    rw [hWval d zd]
    have a0 : d i₀ = 1 := by simp [hd, h0, h10]
    have a1 : d i₁ = 1 := by simp [hd, h01', h1]
    rw [a0, a1, one_pow, one_pow]; ring
  have Wd' : ∀ t, Wp n p ε (t • d') = ε / 2 * (2 * t ^ 2) + 2 * t ^ p := by
    intro t
    rw [hWval d' zd']
    have a0 : d' i₀ = 1 := by simp [hd', h0, h10]
    have a1 : d' i₁ = -1 := by simp [hd', h01', h1]
    rw [a0, a1, hp.neg_pow, neg_one_sq, one_pow, one_pow]; ring
  have Ze : Zfun (Wp n p ε) e₁ = Zfun (Wp n p ε) e₀ := by
    unfold Zfun; simp only [W0, W1]
  have Zd : Zfun (Wp n p ε) d' = Zfun (Wp n p ε) d := by
    unfold Zfun; simp only [Wd, Wd']
  -- K₁ is strictly larger in the diagonal direction
  set r : ℝ := (√2)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hr2 : r ^ 2 = 1 / 2 := by
    rw [hr, inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), one_div]
  have hrp : 2 * r ^ p < 1 := by
    have h1 : r < 1 := by
      have h2 : r ^ 2 < 1 := by rw [hr2]; norm_num
      exact (sq_lt_one_iff₀ hr0.le).1 h2
    have h3 : r ^ p < r ^ 2 := pow_lt_pow_right_of_lt_one₀ hr0 h1 (by omega)
    rw [hr2] at h3; linarith
  have hint : ∀ x : Vec n, x ≠ 0 → Integrable fun t : ℝ => rexp (-Wp n p ε (t • x)) := by
    intro x hx
    set s := √(dot x x) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 (dot_self_pos hx)
    have hxu : dot (s⁻¹ • x) (s⁻¹ • x) = 1 := by
      have h1 : dot (s⁻¹ • x) (s⁻¹ • x) = s⁻¹ * s⁻¹ * dot x x := by
        simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      have h2 : s ^ 2 = dot x x := Real.sq_sqrt (dot_self_nonneg x)
      rw [h1, ← h2]; field_simp
    have h1 : Integrable fun t : ℝ => rexp (-Wp n p ε (t • (s⁻¹ • x))) := by
      simpa using integrable_line_vec (continuous_W hG) ha hlow hn0 hxu (F := fun _ => (1:ℝ))
        continuous_const (PolyBdd.const 1)
    refine (h1.comp_mul_right' (R := s) hs0.ne').congr (ae_of_all _ fun t => ?_)
    simp only [smul_smul]
    rw [mul_assoc, mul_inv_cancel₀ hs0.ne', mul_one]
  have hlt : Zfun (Wp n p ε) e₀ < Zfun (Wp n p ε) (r • d) := by
    have hrd0 : r • d ≠ 0 := smul_ne_zero hr0.ne' hd0
    have hle : ∀ t : ℝ, t ≠ 0 → Wp n p ε (t • (r • d)) < Wp n p ε (t • e₀) := by
      intro t ht
      rw [smul_smul, Wd, W0, mul_pow, mul_pow, hr2]
      have htp : 0 < t ^ p := hp.pow_pos ht
      have h3 : 2 * (t ^ p * r ^ p) < t ^ p := by
        calc 2 * (t ^ p * r ^ p) = t ^ p * (2 * r ^ p) := by ring
          _ < t ^ p * 1 := mul_lt_mul_of_pos_left hrp htp
          _ = t ^ p := mul_one _
      have h4 : ε / 2 * (2 * (t ^ 2 * (1 / 2))) = ε / 2 * t ^ 2 := by ring
      rw [h4]; linarith
    have hi1 := hint e₀ he₀0
    have hi2 := hint (r • d) hrd0
    have hpos : 0 < ∫ t : ℝ, (rexp (-Wp n p ε (t • (r • d))) - rexp (-Wp n p ε (t • e₀))) := by
      have hnn : ∀ t : ℝ, 0 ≤ rexp (-Wp n p ε (t • (r • d))) - rexp (-Wp n p ε (t • e₀)) := by
        intro t
        rcases eq_or_ne t 0 with h | h
        · simp [h]
        · exact sub_nonneg.2 (exp_le_exp.2 (neg_le_neg (hle t h).le))
      refine (integral_pos_iff_support_of_nonneg hnn (hi2.sub hi1)).2 ?_
      refine lt_of_lt_of_le (b := volume (Set.Ioi (0:ℝ))) (by simp) (measure_mono fun t ht => ?_)
      have h := exp_lt_exp.2 (neg_lt_neg (hle t (ne_of_gt ht)))
      exact (sub_pos.2 h).ne'
    rw [integral_sub hi2 hi1] at hpos
    unfold Zfun
    linarith
  -- but an ellipsoid would force equality (parallelogram law)
  have hZpos : ∀ x : Vec n, x ≠ 0 → 0 < Zfun (Wp n p ε) x := by
    intro x hx
    rw [hZ x hx]
    exact div_pos hc (Real.sqrt_pos.2 (dot_self_pos (by simpa using hx)))
  have hQ : ∀ x : Vec n, x ≠ 0 → dot (S x) (S x) = c ^ 2 / Zfun (Wp n p ε) x ^ 2 := by
    intro x hx
    have hq : 0 < dot (S x) (S x) := dot_self_pos (by simpa using hx)
    have h2 : √(dot (S x) (S x)) ^ 2 = dot (S x) (S x) := Real.sq_sqrt hq.le
    have h3 : 0 < √(dot (S x) (S x)) := Real.sqrt_pos.2 hq
    rw [hZ x hx, div_pow, h2]
    field_simp
  have hpar : dot (S d) (S d) + dot (S d') (S d')
      = 2 * dot (S e₀) (S e₀) + 2 * dot (S e₁) (S e₁) := by
    simp only [hd, hd', map_add, map_sub, dot, Pi.add_apply, Pi.sub_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hQ d hd0, hQ d' hd'0, hQ e₀ he₀0, hQ e₁ he₁0, Zd, Ze] at hpar
  have hZd0 := hZpos d hd0
  have hZe0 := hZpos e₀ he₀0
  have heq : Zfun (Wp n p ε) d ^ 2 * 2 = Zfun (Wp n p ε) e₀ ^ 2 := by
    have hc2 : (0:ℝ) < c ^ 2 := by positivity
    field_simp at hpar
    linarith
  have hrd : Zfun (Wp n p ε) (r • d) = √2 * Zfun (Wp n p ε) d := by
    rw [Zfun_smul, hr, inv_inv, abs_of_nonneg (Real.sqrt_nonneg 2)]
  have h2 : √2 * Zfun (Wp n p ε) d = Zfun (Wp n p ε) e₀ := by
    have h3 : (√2 * Zfun (Wp n p ε) d) ^ 2 = Zfun (Wp n p ε) e₀ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), mul_comm]; exact heq
    exact (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hZd0.le) hZe0.le).1 h3
  rw [hrd, h2] at hlt
  exact lt_irrefl _ hlt

/-- **Corollary 2, smooth positive densities.** -/
theorem corollary2_smooth {n p : ℕ} (hn : 2 ≤ n) (hp : Even p) (hp4 : 4 ≤ p) {ε : ℝ} (hε : 0 ≤ ε)
    (S : Vec n ≃ₗ[ℝ] Vec n) : ¬ HereditarilyConvexSmooth (fun y => Wp n p ε (S.symm y)) := by
  intro h
  have hG := good_Wp n p ε hp hp4 hε
  obtain ⟨c, hc, h1⟩ := theorem1_smooth hn (hG.comp_linear S) h
  refine not_ellipsoid_Wp n p hn ε hp hp4 hε S c hc fun x hx => ?_
  have h2 := h1 (S x) (by simpa using hx)
  have h3 : Zfun (fun y => Wp n p ε (S.symm y)) (S x) = Zfun (Wp n p ε) x := by
    unfold Zfun; simp
  rwa [h3] at h2

/-- **Corollary 2, conditioned measures on ellipsoids.** -/
theorem corollary2_ellipsoids {n p : ℕ} (hn : 2 ≤ n) (hp : Even p) (hp4 : 4 ≤ p) {ε : ℝ}
    (hε : 0 ≤ ε) (S : Vec n ≃ₗ[ℝ] Vec n) :
    ¬ HereditarilyConvexEllipsoids (fun y => Wp n p ε (S.symm y)) := by
  intro h
  have hG := good_Wp n p ε hp hp4 hε
  obtain ⟨c, hc, h1⟩ := theorem1_ellipsoids hn (hG.comp_linear S) h
  refine not_ellipsoid_Wp n p hn ε hp hp4 hε S c hc fun x hx => ?_
  have h2 := h1 (S x) (by simpa using hx)
  have h3 : Zfun (fun y => Wp n p ε (S.symm y)) (S x) = Zfun (Wp n p ε) x := by
    unfold Zfun; simp
  rwa [h3] at h2

/-- **Corollary 2.** For every `n ≥ 2`, even `p ≥ 4`, `ε ≥ 0` and `S ∈ GL_n(ℝ)`, the pushforward
by `S` of the measure with density proportional to `exp (-(ε/2)|x|² - Σ xᵢ^p)` has density
proportional to `exp (-W ∘ S⁻¹)` and is not hereditarily convex. -/
theorem corollary2 {n p : ℕ} (hn : 2 ≤ n) (hp : Even p) (hp4 : 4 ≤ p) {ε : ℝ} (hε : 0 ≤ ε)
    (S : Vec n ≃ₗ[ℝ] Vec n) :
    (muW (Wp n p ε)).map S = muW (fun y => Wp n p ε (S.symm y)) ∧
      ¬ HereditarilyConvex (fun y => Wp n p ε (S.symm y)) :=
  ⟨map_muW (continuous_W (good_Wp n p ε hp hp4 hε)) S,
    fun h => corollary2_smooth hn hp hp4 hε S h.smooth⟩

/-- **Question `q:ce` / Question 15 has a negative answer.** -/
theorem question15_false : ¬ ∀ (n : ℕ) (W : Vec n → ℝ), 2 ≤ n → GoodPotential W →
    HereditarilyConvex W := by
  intro h
  have hG := good_Wp 2 4 1 (by decide) le_rfl zero_le_one
  have := h 2 _ le_rfl (hG.comp_linear (LinearEquiv.refl ℝ _))
  exact (corollary2 le_rfl (by decide) le_rfl zero_le_one (LinearEquiv.refl ℝ _)).2 this

/-! ## The restricted classes really are restrictions, and explicit witnesses -/

/-- `ν = μ` conditioned on any origin-centred ellipsoid is an admissible test measure. -/
lemma admissible_ellipsoid {W : Vec n → ℝ} (hW : Continuous W)
    (hi : Integrable fun x => rexp (-W x)) (N : Vec n ≃ₗ[ℝ] Vec n) :
    Admissible W ((ellipsoid N).indicator fun _ => ((muW W).real (ellipsoid N))⁻¹) := by
  have hZW := integral_muW_pos hi
  set k : Vec n → ℝ := (ellipsoid N).indicator 1 with hk
  have hcont : Continuous fun x => ∑ i, (N x i) ^ 2 := by
    have := LinearMap.continuous_of_finiteDimensional N.toLinearMap
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp this).pow 2
  have hEm : MeasurableSet (ellipsoid N) := (isClosed_le hcont continuous_const).measurableSet
  have hkm : Measurable k := measurable_const.indicator hEm
  have hk0 : ∀ x, 0 ≤ k x := fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hkprod : (fun y => rexp (-W y) * k y) = (ellipsoid N).indicator (fun y => rexp (-W y)) := by
    funext y
    by_cases hy : y ∈ ellipsoid N <;> simp [hk, hy]
  have hpos : 0 < ∫ y, rexp (-W y) * k y := by
    rw [hkprod, integral_indicator hEm]
    have hvol : 0 < volume (ellipsoid N) := by
      refine lt_of_lt_of_le ((isOpen_lt hcont continuous_const).measure_pos volume
        ⟨0, ?_⟩) (measure_mono fun x (hx : _ < (1:ℝ)) => le_of_lt hx)
      simp
      try exact zero_lt_one
    have : NeZero (volume.restrict (ellipsoid N)) :=
      ⟨fun h => hvol.ne' (Measure.restrict_eq_zero.1 h)⟩
    exact integral_exp_pos hi.integrableOn
  have hrho : ((ellipsoid N).indicator fun _ => ((muW W).real (ellipsoid N))⁻¹) = rhoOf W k := by
    have h1 : (muW W).real (ellipsoid N) = (∫ y, rexp (-W y) * k y) / ∫ y, rexp (-W y) := by
      rw [← integral_indicator_one hEm, integral_muW hW]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [hk]; ring
    funext x
    rw [rhoOf, h1, inv_div]
    by_cases hx : x ∈ ellipsoid N <;> simp [hk, hx]
  have hlc : LogConcaveFn k := by
    refine ⟨hk0, fun x y a b ha hb hab => ?_⟩
    by_cases hx : x ∈ ellipsoid N
    · by_cases hy : y ∈ ellipsoid N
      · have hz : a • x + b • y ∈ ellipsoid N := by
          have h1 : (∑ i, (N (a • x + b • y) i) ^ 2)
              ≤ a * (∑ i, (N x i) ^ 2) + b * ∑ i, (N y i) ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun i _ => ?_
            rw [map_add, map_smul, map_smul]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have hb' : b = 1 - a := by linarith
            rw [hb']
            have : 0 ≤ a * (1 - a) * (N x i - N y i) ^ 2 :=
              mul_nonneg (mul_nonneg ha (by linarith)) (sq_nonneg _)
            nlinarith
          have h2 := mul_le_mul_of_nonneg_left (show (∑ i, (N x i) ^ 2) ≤ 1 from hx) ha
          have h3 := mul_le_mul_of_nonneg_left (show (∑ i, (N y i) ^ 2) ≤ 1 from hy) hb
          change (∑ i, (N (a • x + b • y) i) ^ 2) ≤ 1
          linarith
        simp [hk, hx, hy, hz]
      · rcases eq_or_ne b 0 with h | h
        · have : a = 1 := by linarith
          subst h this
          simp
        · have : k y = 0 := by simp [hk, hy]
          rw [this, zero_rpow h, mul_zero]; exact hk0 _
    · rcases eq_or_ne a 0 with h | h
      · have : b = 1 := by linarith
        subst h this
        simp
      · have : k x = 0 := by simp [hk, hx]
        rw [this, zero_rpow h, zero_mul]; exact hk0 _
  have heven : ∀ x, k (-x) = k x := by
    intro x
    have h1 : (-x ∈ ellipsoid N) ↔ (x ∈ ellipsoid N) := by simp [ellipsoid]
    by_cases hx : x ∈ ellipsoid N
    · simp [hk, hx, h1.2 hx]
    · simp [hk, hx, mt h1.1 hx]
  rw [hrho]
  refine admissible_rhoOf hW hZW hkm hlc heven hpos ?_
  refine integrable_nuOf hW (hkm.mul_const _) (fun x => mul_nonneg (hk0 x)
    (div_nonneg hZW.le hpos.le)) hZW ?_
  have h1 : Integrable fun x => rexp (-W x) * k x := by
    rw [hkprod]; exact hi.indicator hEm
  refine (h1.mul_const ((∫ y, rexp (-W y)) / ∫ y, rexp (-W y) * k y)).congr
    (ae_of_all _ fun x => ?_)
  simp only [rhoOf]; ring

lemma HereditarilyConvex.ellipsoids {W : Vec n → ℝ} (hW : Continuous W)
    (hi : Integrable fun x => rexp (-W x)) (h : HereditarilyConvex W) :
    HereditarilyConvexEllipsoids W := fun N => h _ (admissible_ellipsoid hW hi N)

/-- For convex `C²` `W` the left integrand of (eq:x2) is nonnegative. -/
lemma gam_nonneg {W : Vec n → ℝ} (hW : ContDiff ℝ 2 W) (hc : ConvexOn ℝ Set.univ W)
    (ψ : Vec n → ℝ) (x : Vec n) : 0 ≤ gam W ψ x := by
  refine add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
  set v : Vec n := fun i => pd i ψ x with hv
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  have hWd : Differentiable ℝ W := hW.differentiable (by norm_num)
  have h1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => W (x + s • v))
      (∑ j, v j * pd j W (x + s • v)) s := by
    intro s
    rw [← fderiv_apply_eq_sum]
    exact (hWd _).hasFDerivAt.comp_hasDerivAt s (hline s)
  have hconv : ConvexOn ℝ Set.univ (fun s : ℝ => W (x + s • v)) := by
    have := (hc.translate_right x).comp_linearMap (LinearMap.toSpanSingleton ℝ (Vec n) v)
    exact this
  have hmono : Monotone (deriv fun s : ℝ => W (x + s • v)) := by
    have := hconv.monotoneOn_deriv (fun s _ => (h1 s).differentiableAt)
    exact monotoneOn_univ.1 this
  have hd : deriv (fun s : ℝ => W (x + s • v)) = fun s => ∑ j, v j * pd j W (x + s • v) :=
    funext fun s => (h1 s).deriv
  have h2 : HasDerivAt (fun s : ℝ => ∑ j, v j * pd j W (x + s • v))
      (∑ j, v j * ∑ i, v i * pd i (pd j W) x) 0 := by
    refine HasDerivAt.fun_sum fun j _ => HasDerivAt.const_mul _ ?_
    rw [← fderiv_apply_eq_sum]
    have h3 : HasFDerivAt (pd j W) (fderiv ℝ (pd j W) x) (x + (0:ℝ) • v) := by
      simpa using ((contDiff_pd hW j).differentiable one_ne_zero x).hasFDerivAt
    exact h3.comp_hasDerivAt 0 (hline 0)
  have h4 := hmono.deriv_nonneg (x := 0)
  rw [hd, h2.deriv] at h4
  refine h4.trans_eq ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    simp only [hv]; ring

/-- A violation of (eq:x2) in which every integral is finite and the denominator is positive. -/
structure Violation (W ρ ψ : Vec n → ℝ) : Prop where
  admissible : Admissible W ρ
  smooth : ContDiff ℝ (⊤ : ℕ∞) ψ
  even : ∀ x, ψ (-x) = ψ x
  memLp : MemLp (Lop W ψ) 2 (nuOf W ρ)
  intLop : Integrable (Lop W ψ) (nuOf W ρ)
  intGam : Integrable (gam W ψ) (nuOf W ρ)
  intDen : Integrable (Lop W halfSq) (nuOf W ρ)
  denPos : 0 < ∫ x, Lop W halfSq x ∂(nuOf W ρ)
  violates : (∫ x, gam W ψ x ∂(nuOf W ρ))
    < (∫ x, Lop W ψ x ∂(nuOf W ρ)) ^ 2 / (∫ x, Lop W halfSq x ∂(nuOf W ρ))

lemma violation_of_not_holds {W ρ : Vec n → ℝ} (hW : ContDiff ℝ 2 W)
    (hc : ConvexOn ℝ Set.univ W) (hρ : Admissible W ρ) (h : ¬ HoldsFor W ρ) :
    ∃ ψ, Violation W ρ ψ := by
  unfold HoldsFor at h
  push Not at h
  obtain ⟨ψ, hs, he, hm, hI⟩ := h
  unfold Ineq at hI
  push Not at hI
  obtain ⟨hg, hlt⟩ := hI
  have := hρ.prob
  have h0 : 0 ≤ ∫ x, gam W ψ x ∂(nuOf W ρ) := integral_nonneg fun x => gam_nonneg hW hc ψ x
  have hden : 0 < ∫ x, Lop W halfSq x ∂(nuOf W ρ) := by
    by_contra hd
    have := div_nonpos_of_nonneg_of_nonpos
      (sq_nonneg (∫ x, Lop W ψ x ∂(nuOf W ρ))) (not_lt.1 hd)
    linarith
  refine ⟨ψ, hρ, hs, he, hm, hm.integrable one_le_two, hg, ?_, hden, hlt⟩
  by_contra hn
  rw [integral_undef hn] at hden
  exact lt_irrefl _ hden

/-- **Corollary 2, explicit form, with a smooth, positive, log-concave `dν/dμ`.** -/
theorem corollary2_witness {n p : ℕ} (hn : 2 ≤ n) (hp : Even p) (hp4 : 4 ≤ p) {ε : ℝ}
    (hε : 0 ≤ ε) (S : Vec n ≃ₗ[ℝ] Vec n) :
    ∃ ρ ψ : Vec n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ ∧ (∀ x, 0 < ρ x) ∧
      Violation (fun y => Wp n p ε (S.symm y)) ρ ψ := by
  have hG := (good_Wp n p ε hp hp4 hε).comp_linear S
  have h := corollary2_smooth hn hp hp4 hε S
  unfold HereditarilyConvexSmooth at h
  push Not at h
  obtain ⟨ρ, hρ, hs, hpos, hf⟩ := h
  obtain ⟨ψ, hv⟩ := violation_of_not_holds hG.smooth hG.convex hρ hf
  exact ⟨ρ, ψ, hs, hpos, hv⟩

/-- **Corollary 2, explicit form, with `ν = μ` conditioned on an ellipsoid.** -/
theorem corollary2_witness_ellipsoid {n p : ℕ} (hn : 2 ≤ n) (hp : Even p) (hp4 : 4 ≤ p) {ε : ℝ}
    (hε : 0 ≤ ε) (S : Vec n ≃ₗ[ℝ] Vec n) :
    ∃ (N : Vec n ≃ₗ[ℝ] Vec n) (ψ : Vec n → ℝ),
      Violation (fun y => Wp n p ε (S.symm y))
        ((ellipsoid N).indicator fun _ =>
          ((muW (fun y => Wp n p ε (S.symm y))).real (ellipsoid N))⁻¹) ψ := by
  have hG := (good_Wp n p ε hp hp4 hε).comp_linear S
  have h := corollary2_ellipsoids hn hp hp4 hε S
  unfold HereditarilyConvexEllipsoids at h
  push Not at h
  obtain ⟨N, hf⟩ := h
  obtain ⟨ψ, hv⟩ := violation_of_not_holds hG.smooth hG.convex
    (admissible_ellipsoid (continuous_W hG) hG.integrable N) hf
  exact ⟨N, ψ, hv⟩

/-! ## Non-vacuity -/

/-- The hypotheses on the potential are satisfiable (`n = 2`, `p = 6`, `ε = 1/100`). -/
example : GoodPotential (Wp 2 6 (1/100)) :=
  good_Wp 2 6 (1/100) (by decide) (by norm_num) (by norm_num)

/-- The class of test measures is not empty: a smooth, positive, admissible density exists. -/
example : ∃ ρ : Vec 2 → ℝ, Admissible (Wp 2 6 (1/100)) ρ ∧ ContDiff ℝ (⊤ : ℕ∞) ρ ∧
    ∀ x, 0 < ρ x := by
  have hG := good_Wp 2 6 (1/100) (by decide) (by norm_num) (by norm_num)
  obtain ⟨a, b, ha, hlow⟩ := linear_lower_bound (continuous_W hG) hG.convex hG.even hG.integrable
  have hu : dot (![1, 0] : Vec 2) ![1, 0] = 1 := by simp [dot, Fin.sum_univ_two]
  obtain ⟨ρ, -, h⟩ := gauss_family (m := 1) (continuous_W hG) ha hlow hG.integrable hu
  exact ⟨ρ 0, h 0⟩

end BConj

#print axioms BConj.theorem1
#print axioms BConj.theorem1_ball
#print axioms BConj.theorem1_linear
#print axioms BConj.theorem1_smooth
#print axioms BConj.theorem1_ellipsoids
#print axioms BConj.corollary2
#print axioms BConj.corollary2_smooth
#print axioms BConj.corollary2_ellipsoids
#print axioms BConj.question15_false
#print axioms BConj.corollary2_witness
#print axioms BConj.corollary2_witness_ellipsoid
#print axioms BConj.HereditarilyConvex.ellipsoids
