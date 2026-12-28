import Mathlib

/-!
# A disproof of the Cetin-Waelbroeck conjecture on competing insiders

Statements to read are at the end of the file (`namespace OrderBook`):
`Conjecture733`, `conjecture_false`, `pareto_equilibrium`, `no_equilibrium_competition`,
and the definition `IsEquilibrium` (near the start of the model section).

Source: U. Cetin and H. Waelbroeck, "Power laws in market microstructure",
Frontiers of Mathematical Finance 2(1), 2023 (arXiv 2003.04425).

Parts: (1) Brouwer's fixed point theorem, not found in this Mathlib version;
(2) the model, the fixed point for one insider; (3) the equilibrium;
(4) no equilibrium with competition; (5) the statements.

Written by an AI agent and checked by a second AI agent. Not refereed; no human referee.
-/

section
open MeasureTheory Set Metric Filter Topology
open scoped NNReal RealInnerProductSpace

namespace Brouwer

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The integral of `det (1 + s • A x)` is a polynomial in `s`. -/
lemma integral_det_poly (A : E → (E →L[ℝ] E)) (B : Set E) (hB : IsCompact B)
    (hA : ContinuousOn A B) :
    ∃ P : Polynomial ℝ, ∀ s : ℝ,
      ∫ x in B, (ContinuousLinearMap.id ℝ E + s • A x).det = P.eval s := by
  classical
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let M : E → Matrix (Fin n) (Fin n) ℝ := fun x => LinearMap.toMatrix b b (A x).toLinearMap
  let Q : E → Polynomial ℝ := fun x =>
    Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • (M x).map Polynomial.C)
  have hQ : ∀ x s, (ContinuousLinearMap.id ℝ E + s • A x).det = (Q x).eval s := by
    intro x s
    have h1 : (ContinuousLinearMap.id ℝ E + s • A x).det
        = Matrix.det (1 + s • M x) := by
      unfold ContinuousLinearMap.det
      rw [← LinearMap.det_toMatrix b]
      congr 1
      simp [M, map_add, map_smul, LinearMap.toMatrix_id]
    rw [h1]
    have h2 := (Polynomial.evalRingHom s).map_det
      (1 + (Polynomial.X : Polynomial ℝ) • (M x).map Polynomial.C)
    simp only [Polynomial.coe_evalRingHom] at h2
    rw [show (Q x).eval s = _ from h2]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij] <;> ring
  have hdeg : ∀ x, (Q x).natDegree < n + 1 := by
    intro x
    have := Polynomial.natDegree_det_X_add_C_le (M x) (1 : Matrix (Fin n) (Fin n) ℝ)
    simp only [Fintype.card_fin, Matrix.map_one _ Polynomial.C_0 Polynomial.C_1] at this
    exact Nat.lt_succ_of_le (by rw [add_comm] at this; exact this)
  have hMc : ContinuousOn M B := by
    have : Continuous fun T : E →L[ℝ] E => LinearMap.toMatrix b b T.toLinearMap :=
      LinearMap.continuous_of_finiteDimensional
        ((LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ))
    exact this.comp_continuousOn hA
  have hco : ∀ k, ContinuousOn (fun x => (Q x).coeff k) B := by
    intro k
    let R : Matrix (Fin n) (Fin n) ℝ → Polynomial ℝ := fun N =>
      Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • N.map Polynomial.C)
    have hR : Continuous fun N => (R N).coeff k := by
      have : ∀ N, (R N).coeff k = ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (∏ i, (Polynomial.C ((1 : Matrix (Fin n) (Fin n) ℝ) (σ i) i)
              + Polynomial.C (N (σ i) i) * Polynomial.X)).coeff k := by
        intro N
        simp only [R, Matrix.det_apply', Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul]
        congr 2
        refine congrArg (fun p : Polynomial ℝ => p.coeff) (Finset.prod_congr rfl fun i _ => ?_)
        by_cases h : σ i = i
        · rw [h]; simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
            Matrix.map_apply, smul_eq_mul, map_one]; ring
        · simp only [Matrix.add_apply, Matrix.one_apply_ne h, Matrix.smul_apply,
            Matrix.map_apply, smul_eq_mul, map_zero]; ring
      simp only [this]
      refine continuous_finsetSum _ fun σ _ => continuous_const.mul ?_
      have key : ∀ (s : Finset (Fin n)) (k : ℕ), Continuous fun N : Matrix (Fin n) (Fin n) ℝ =>
          (∏ i ∈ s, (Polynomial.C ((1 : Matrix (Fin n) (Fin n) ℝ) (σ i) i)
              + Polynomial.C (N (σ i) i) * Polynomial.X)).coeff k := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro k; simp only [Finset.prod_empty]; exact continuous_const
        | insert a s ha ih =>
          intro k
          simp only [Finset.prod_insert ha, Polynomial.coeff_mul]
          refine continuous_finsetSum _ fun p _ => Continuous.mul ?_ (ih _)
          show Continuous fun N : Matrix (Fin n) (Fin n) ℝ => (Polynomial.C ((1 : Matrix (Fin n) (Fin n) ℝ) (σ a) a) + Polynomial.C (N (σ a) a) * Polynomial.X).coeff p.1
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul]
          exact continuous_const.add
            ((continuous_id.matrix_elem _ _).mul continuous_const)
      exact key _ _
    exact hR.comp_continuousOn hMc
  refine ⟨∑ k ∈ Finset.range (n + 1), Polynomial.C (∫ x in B, (Q x).coeff k) * Polynomial.X ^ k,
    fun s => ?_⟩
  simp only [hQ, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  have : ∀ x, (Q x).eval s = ∑ k ∈ Finset.range (n + 1), (Q x).coeff k * s ^ k :=
    fun x => Polynomial.eval_eq_sum_range' (hdeg x) s
  simp only [this]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun k _ => integral_mul_const _ _
  · intro k _
    exact ((hco k).integrableOn_compact hB).mul_const _

/-- Radial projection onto the closed unit ball. -/
noncomputable def proj (x : E) : E := (max 1 ‖x‖)⁻¹ • x

lemma proj_mem (x : E) : proj x ∈ closedBall (0 : E) 1 := by
  have h : (0:ℝ) < max 1 ‖x‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [mem_closedBall_zero_iff, proj, norm_smul, norm_inv, Real.norm_of_nonneg h.le,
    inv_mul_le_one₀ h]
  exact le_max_right _ _

lemma proj_of_mem {x : E} (hx : ‖x‖ ≤ 1) : proj x = x := by
  simp [proj, max_eq_left hx]

lemma proj_norm_of_gt {x : E} (hx : 1 < ‖x‖) : ‖proj x‖ = 1 := by
  rw [proj, max_eq_right hx.le, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
  linarith

lemma proj_lip : LipschitzWith 2 (proj : E → E) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [dist_eq_norm, proj]
  set a := max 1 ‖x‖ with ha
  set b := max 1 ‖y‖ with hb
  have a1 : 1 ≤ a := le_max_left _ _
  have b1 : 1 ≤ b := le_max_left _ _
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  have hab : |a - b| ≤ ‖x - y‖ := by
    refine le_trans ?_ (abs_norm_sub_norm_le x y)
    exact (abs_max_sub_max_le_max _ _ _ _).trans (by simp)
  have : a⁻¹ • x - b⁻¹ • y = a⁻¹ • (x - y) + (a⁻¹ - b⁻¹) • y := by
    rw [smul_sub, sub_smul]; abel
  rw [this]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg a0.le, Real.norm_eq_abs]
  have h1 : a⁻¹ * ‖x - y‖ ≤ ‖x - y‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ a1)
  have h2 : |a⁻¹ - b⁻¹| * ‖y‖ ≤ ‖x - y‖ := by
    have e : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by field_simp
    rw [e, abs_div, abs_of_pos (mul_pos a0 b0), abs_sub_comm, div_mul_eq_mul_div,
      div_le_iff₀ (mul_pos a0 b0)]
    have yb : ‖y‖ ≤ a * b :=
      (le_max_right 1 ‖y‖).trans (le_mul_of_one_le_left b0.le a1)
    exact mul_le_mul hab yb (norm_nonneg _) (norm_nonneg _)
  push_cast
  linarith

/-- No `C¹` self-map of the closed unit ball into the open ball is without fixed points. -/
lemma smooth_fixed (p : E → E) (hp : ContDiff ℝ 1 p)
    (hmaps : ∀ x ∈ closedBall (0 : E) 1, ‖p x‖ < 1) :
    ∃ x ∈ closedBall (0 : E) 1, p x = x := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact ⟨0, by simp, Subsingleton.elim _ _⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra hne
  push Not at hne
  set B := closedBall (0 : E) 1 with hBdef
  have hBc : IsCompact B := isCompact_closedBall _ _
  have hBx : ∀ x, x ∈ B ↔ ‖x‖ ≤ 1 := fun x => mem_closedBall_zero_iff
  let u : E → E := fun x => x - p x
  let D : E → ℝ := fun x => ⟪x, u x⟫ ^ 2 + (1 - ‖x‖ ^ 2) * ‖u x‖ ^ 2
  let t : E → ℝ := fun x => (-⟪x, u x⟫ + Real.sqrt (D x)) / ‖u x‖ ^ 2
  let w : E → E := fun x => t x • u x
  have hu0 : ∀ x ∈ B, 0 < ‖u x‖ ^ 2 := by
    intro x hx
    have : u x ≠ 0 := sub_ne_zero.2 (Ne.symm (hne x hx))
    have := norm_pos_iff.2 this
    positivity
  have hsph : ∀ x, ‖x‖ = 1 → 0 < ⟪x, u x⟫ := by
    intro x hx
    have hxB : x ∈ B := (hBx x).2 hx.le
    have h1 : ⟪x, p x⟫ < 1 :=
      lt_of_le_of_lt (real_inner_le_norm _ _) (by rw [hx, one_mul]; exact hmaps x hxB)
    simp only [u, inner_sub_right, real_inner_self_eq_norm_sq, hx]
    linarith
  have hD : ∀ x ∈ B, 0 < D x := by
    intro x hx
    rcases lt_or_eq_of_le ((hBx x).1 hx) with h | h
    · have : 0 < 1 - ‖x‖ ^ 2 := by
        have := norm_nonneg x
        nlinarith
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos this (hu0 x hx))
    · have := hsph x h
      simp only [D, h]
      nlinarith
  have htsph : ∀ x, ‖x‖ = 1 → t x = 0 := by
    intro x hx
    have := hsph x hx
    have e : D x = ⟪x, u x⟫ ^ 2 := by simp [D, hx]
    simp [t, e, Real.sqrt_sq this.le]
  have htnn : ∀ x ∈ B, 0 ≤ t x := by
    intro x hx
    refine div_nonneg ?_ (sq_nonneg _)
    have h1 : |⟪x, u x⟫| ≤ Real.sqrt (D x) := by
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg ?_ (sq_nonneg _)))
      have := (hBx x).1 hx
      have := norm_nonneg x
      nlinarith
    linarith [le_abs_self ⟪x, u x⟫]
  have hgs : ∀ x ∈ B, ‖x + w x‖ = 1 := by
    intro x hx
    have h0 := hu0 x hx
    have key : ‖x + w x‖ ^ 2 = 1 := by
      have e1 : t x * ‖u x‖ ^ 2 + ⟪x, u x⟫ = Real.sqrt (D x) := by
        simp only [t]; rw [div_mul_cancel₀ _ h0.ne']; ring
      have e2 : (t x * ‖u x‖ ^ 2 + ⟪x, u x⟫) ^ 2 = D x := by
        rw [e1, Real.sq_sqrt (hD x hx).le]
      have e3 : ‖x + w x‖ ^ 2 = ‖x‖ ^ 2 + 2 * t x * ⟪x, u x⟫ + t x ^ 2 * ‖u x‖ ^ 2 := by
        rw [norm_add_sq_real]
        simp only [w, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        ring
      rw [e3]
      have : ‖u x‖ ^ 2 * (‖x‖ ^ 2 + 2 * t x * ⟪x, u x⟫ + t x ^ 2 * ‖u x‖ ^ 2)
          = ‖u x‖ ^ 2 * 1 := by
        have : D x = ⟪x, u x⟫ ^ 2 + (1 - ‖x‖ ^ 2) * ‖u x‖ ^ 2 := rfl
        linear_combination e2 + this
      exact mul_left_cancel₀ h0.ne' this
    have := norm_nonneg (x + w x)
    nlinarith
  have huC : ContDiff ℝ 1 u := contDiff_id.sub hp
  have hDC : ContDiff ℝ 1 D :=
    ((contDiff_id.inner ℝ huC).pow 2).add
      ((contDiff_const.sub (contDiff_id.norm_sq ℝ)).mul (huC.norm_sq ℝ))
  have hwC : ∀ x ∈ B, ContDiffAt ℝ 1 w x := by
    intro x hx
    show ContDiffAt ℝ 1 (fun x => t x • u x) x
    refine ContDiffAt.smul (f := t) (g := u) ?_ huC.contDiffAt
    refine ContDiffAt.div ?_ (huC.norm_sq ℝ).contDiffAt (hu0 x hx).ne'
    exact ((contDiff_id.inner ℝ huC).contDiffAt.neg).add
      (hDC.contDiffAt.sqrt (hD x hx).ne')
  obtain ⟨K, hK⟩ : ∃ K, LipschitzOnWith K w B := by
    refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hBc fun x hx => ?_
    obtain ⟨K, U, hU, hL⟩ := (hwC x hx).exists_lipschitzOnWith
    exact ⟨K, U, mem_nhdsWithin_of_mem_nhds hU, hL⟩
  let W : E → E := fun x => w (proj x)
  have hW : LipschitzWith (K * 2) W := by
    have := hK.comp (proj_lip (n := n)).lipschitzOnWith (fun x (_ : x ∈ univ) => proj_mem x)
    exact lipschitzOnWith_univ.1 this
  have hWin : ∀ x ∈ B, W x = w x := fun x hx => by simp only [W, proj_of_mem ((hBx x).1 hx)]
  have hWout : ∀ x, 1 < ‖x‖ → W x = 0 := fun x hx => by
    simp only [W, w, htsph _ (proj_norm_of_gt hx), zero_smul]
  have hwd : ∀ x ∈ B, HasFDerivAt w (fderiv ℝ w x) x := fun x hx =>
    ((hwC x hx).differentiableAt one_ne_zero).hasFDerivAt
  have hdc : ContinuousOn (fderiv ℝ w) B := fun x hx =>
    ((hwC x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨P, hP⟩ := integral_det_poly (fderiv ℝ w) B hBc hdc
  -- small `s`: `x ↦ x + s • w x` is a bijection of the ball
  obtain ⟨M, hM⟩ := hBc.exists_bound_of_continuousOn hdc
  have hdet : ∀ᶠ s in 𝓝 (0:ℝ), ∀ x ∈ B,
      0 < (ContinuousLinearMap.id ℝ E + s • fderiv ℝ w x).det := by
    have hcpt : IsCompact (fderiv ℝ w '' B) := hBc.image_of_continuousOn hdc
    have : ∀ᶠ s in 𝓝 (0:ℝ), ∀ A ∈ fderiv ℝ w '' B,
        0 < (ContinuousLinearMap.id ℝ E + s • A).det := by
      refine hcpt.eventually_forall_of_forall_eventually fun A _ => ?_
      have hc : Continuous fun z : ℝ × (E →L[ℝ] E) =>
          (ContinuousLinearMap.id ℝ E + z.1 • z.2).det :=
        ContinuousLinearMap.continuous_det.comp
          (continuous_const.add (continuous_fst.smul continuous_snd))
      have h1 : (0:ℝ) < (ContinuousLinearMap.id ℝ E + (0:ℝ) • A).det := by
        simp [ContinuousLinearMap.det]
      exact hc.continuousAt.eventually (lt_mem_nhds h1)
    exact this.mono fun s hs x hx => hs _ ⟨x, hx, rfl⟩
  have hsmall : ∀ᶠ s in 𝓝[>] (0:ℝ), P.eval s = volume.real B := by
    have h1 : ∀ᶠ s in 𝓝 (0:ℝ), |s| * ((K * 2 : ℝ≥0) : ℝ) < 1 := by
      have : Continuous fun s : ℝ => |s| * (((K * 2 : ℝ≥0) : ℝ) : ℝ) :=
        continuous_abs.mul continuous_const
      exact this.continuousAt.eventually (gt_mem_nhds (by simp))
    have h2 : ∀ᶠ s in 𝓝 (0:ℝ), s < 1 := gt_mem_nhds one_pos
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2,
      nhdsWithin_le_nhds hdet, self_mem_nhdsWithin] with s hs1 hs2 hsd hs0
    have hs0 : 0 < s := hs0
    let f : E → E := fun x => x + s • w x
    have hf' : ∀ x ∈ B, HasFDerivWithinAt f
        (ContinuousLinearMap.id ℝ E + s • fderiv ℝ w x) B x := fun x hx =>
      ((hasFDerivAt_id x).add ((hwd x hx).const_smul s)).hasFDerivWithinAt
    have hinj : InjOn f B := by
      intro x hx y hy hxy
      have e : x - y = s • (w y - w x) := by
        rw [smul_sub]; simp only [f] at hxy
        rw [sub_eq_sub_iff_add_eq_add, hxy, add_comm]
      have h3 : ‖x - y‖ ≤ (|s| * ((K * 2 : ℝ≥0) : ℝ)) * ‖x - y‖ := by
        conv_lhs => rw [e, ← hWin x hx, ← hWin y hy, norm_smul, Real.norm_eq_abs]
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [norm_sub_rev x y]; exact hW.norm_sub_le y x
      have : ‖x - y‖ = 0 := by
        have := norm_nonneg (x - y)
        nlinarith
      exact sub_eq_zero.1 (norm_eq_zero.1 this)
    have himg : f '' B = B := by
      apply Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        have h1 : x + w x ∈ B := (hBx _).2 (hgs x hx).le
        have := (convex_closedBall (0:E) 1).add_smul_sub_mem hx h1 ⟨hs0.le, hs2.le⟩
        have e : x + s • (x + w x - x) = f x := by simp [f]
        rw [e] at this
        exact this
      · intro y hy
        have hc : ContractingWith (Real.toNNReal (|s| * ((K * 2 : ℝ≥0) : ℝ)))
            (fun x => y - s • W x) := by
          refine ⟨by rw [Real.toNNReal_lt_one]; exact hs1, ?_⟩
          refine LipschitzWith.of_dist_le_mul fun a b => ?_
          rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm,
            sub_sub_sub_cancel_left, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc,
            norm_sub_rev a b]
          exact mul_le_mul_of_nonneg_left (hW.norm_sub_le b a) (abs_nonneg _)
        set x := hc.fixedPoint (fun x => y - s • W x) with hx
        have hfx : y - s • W x = x := hc.fixedPoint_isFixedPt
        have hxB : x ∈ B := by
          rw [hBx]
          by_contra h
          rw [hWout x (not_le.1 h), smul_zero, sub_zero] at hfx
          exact h (hfx ▸ (hBx y).1 hy)
        refine ⟨x, hxB, ?_⟩
        simp only [f]
        rw [← hWin x hxB]
        conv_rhs => rw [← sub_add_cancel y (s • W x), hfx]
    have hcv := integral_image_eq_integral_abs_det_fderiv_smul volume
      hBc.measurableSet hf' hinj (fun _ => (1:ℝ))
    rw [himg] at hcv
    simp only [smul_eq_mul, mul_one, setIntegral_const] at hcv
    rw [← hP s, hcv]
    exact setIntegral_congr_fun hBc.measurableSet fun x hx => (abs_of_pos (hsd x hx)).symm
  have hPconst : P = Polynomial.C (volume.real B) := by
    apply Polynomial.eq_of_infinite_eval_eq
    obtain ⟨c, hc0, hc⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hsmall
    exact (Ioo_infinite hc0).mono fun s hs => by simpa using hc hs
  have hzero : P.eval 1 = 0 := by
    rw [← hP 1]
    have : ∀ x ∈ ball (0:E) 1,
        (ContinuousLinearMap.id ℝ E + (1:ℝ) • fderiv ℝ w x).det = 0 := by
      intro x hx
      have hxB : x ∈ B := ball_subset_closedBall hx
      set A := ContinuousLinearMap.id ℝ E + (1:ℝ) • fderiv ℝ w x with hA
      have hg : HasFDerivAt (fun z => z + w z) A x := by
        rw [hA, one_smul]; exact (hasFDerivAt_id x).add (hwd x hxB)
      have hc : (fun z => ‖z + w z‖ ^ 2) =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
        filter_upwards [isOpen_ball.mem_nhds hx] with z hz
        rw [hgs z (ball_subset_closedBall hz), one_pow]
      have h0 := hg.norm_sq.unique ((hasFDerivAt_const (1:ℝ) x).congr_of_eventuallyEq hc)
      by_contra hd
      have hsurj : Function.Surjective A := by
        have : IsUnit (A : E →ₗ[ℝ] E) :=
          (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd)
        exact ((Module.End.isUnit_iff _).1 this).2
      obtain ⟨v, hv⟩ := hsurj (x + w x)
      have := congrArg (fun L : E →L[ℝ] ℝ => L v) h0
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, hv, real_inner_self_eq_norm_sq, hgs x hxB,
        ContinuousLinearMap.zero_apply] at this
      norm_num at this
    have hae : (ball (0:E) 1 : Set E) =ᵐ[volume] B :=
      ae_eq_of_subset_of_measure_ge ball_subset_closedBall
        (by rw [hBdef, Measure.addHaar_closedBall_eq_addHaar_ball])
        measurableSet_ball.nullMeasurableSet hBc.measure_lt_top.ne
    rw [← setIntegral_congr_set hae]
    exact setIntegral_eq_zero_of_forall_eq_zero this
  rw [hPconst, Polynomial.eval_C] at hzero
  have : 0 < volume.real B := by
    refine ENNReal.toReal_pos ?_ hBc.measure_lt_top.ne
    exact (measure_closedBall_pos volume (0:E) one_pos).ne'
  linarith

/-- **Brouwer** for the closed unit ball. -/
theorem unit_ball (f : E → E) (hf : Continuous f)
    (hmaps : ∀ x ∈ closedBall (0 : E) 1, ‖f x‖ ≤ 1) :
    ∃ x ∈ closedBall (0 : E) 1, f x = x := by
  by_contra hne
  push Not at hne
  set B := closedBall (0 : E) 1 with hBdef
  have hBc : IsCompact B := isCompact_closedBall _ _
  have hBne : B.Nonempty := ⟨0, by simp [hBdef]⟩
  obtain ⟨x0, hx0, hmin⟩ := hBc.exists_isMinOn hBne
    ((hf.sub continuous_id).norm.continuousOn)
  set d := ‖f x0 - x0‖ with hd
  have hd0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 (hne x0 hx0))
  -- smooth approximation by polynomials in the coordinates
  haveI : CompactSpace B := isCompact_iff_compactSpace.1 hBc
  let coord : Fin n → C(B, ℝ) := fun i =>
    ⟨fun x => (x : E) i, (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val⟩
  let A : Subalgebra ℝ C(B, ℝ) := Algebra.adjoin ℝ (range coord)
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have : ∃ i, (x : E) i ≠ (y : E) i := by
      by_contra h
      push Not at h
      exact hxy (Subtype.ext (PiLp.ext h))
    obtain ⟨i, hi⟩ := this
    exact ⟨coord i, ⟨coord i, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩, hi⟩
  have hsmooth : ∀ g ∈ A, ∃ G : E → ℝ, ContDiff ℝ 1 G ∧ ∀ x : B, G x = g x := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem g hg =>
      obtain ⟨i, rfl⟩ := hg
      exact ⟨fun x => x i, (contDiff_piLp_apply 2), fun _ => rfl⟩
    | algebraMap r => exact ⟨fun _ => r, contDiff_const, fun _ => rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨F, hF, eF⟩ := ha
      obtain ⟨G, hG, eG⟩ := hb
      exact ⟨fun x => F x + G x, hF.add hG, fun x => by simp [eF, eG]⟩
    | mul a b _ _ ha hb =>
      obtain ⟨F, hF, eF⟩ := ha
      obtain ⟨G, hG, eG⟩ := hb
      exact ⟨fun x => F x * G x, hF.mul hG, fun x => by simp [eF, eG]⟩
  set ε := d / (4 * (n + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have happ : ∀ i : Fin n, ∃ G : E → ℝ, ContDiff ℝ 1 G ∧ ∀ x ∈ B, |G x - f x i| < ε := by
    intro i
    obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      A hsep (fun x : B => f x i)
      ((PiLp.continuous_apply 2 _ i).comp (hf.comp continuous_subtype_val)) ε hε0
    obtain ⟨G, hG, eG⟩ := hsmooth g g.2
    refine ⟨G, hG, fun x hx => ?_⟩
    have := hg ⟨x, hx⟩
    rw [← Real.norm_eq_abs, eG ⟨x, hx⟩]
    exact this
  choose G hG hGa using happ
  let q : E → E := fun x => WithLp.toLp 2 fun i => G i x
  have hqC : ContDiff ℝ 1 q := contDiff_piLp' 2 hG
  have hq : ∀ x ∈ B, ‖q x - f x‖ ≤ d / 4 := by
    intro x hx
    have h1 : ‖q x - f x‖ ≤ ∑ i : Fin n, ε := by
      have e : q x - f x = ∑ i, EuclideanSpace.single i ((q x - f x) i) := by
        conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (q x - f x)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
        ext j
        simp [Pi.single_apply]
      rw [e]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [PiLp.norm_single, Real.norm_eq_abs]
      exact (hGa i x hx).le
    refine h1.trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hε,
      mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- shrink into the open ball
  set c := 1 + d / 2 with hc
  have hc1 : 1 < c := by rw [hc]; linarith
  let p : E → E := fun x => c⁻¹ • q x
  have hpq : ∀ x ∈ B, ‖q x‖ ≤ 1 + d / 4 := by
    intro x hx
    have := norm_le_norm_add_norm_sub' (q x) (f x)
    linarith [hmaps x hx, hq x hx]
  have hp1 : ∀ x ∈ B, ‖p x‖ < 1 := by
    intro x hx
    simp only [p]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by linarith : (0:ℝ) ≤ c),
      inv_mul_lt_iff₀ (by linarith), mul_one]
    exact lt_of_le_of_lt (hpq x hx) (by rw [hc]; linarith)
  obtain ⟨x, hx, hpx⟩ := smooth_fixed p (hqC.const_smul _) hp1
  have h2 : q x = c • x := by
    have e : c⁻¹ • q x = x := hpx
    calc q x = c • (c⁻¹ • q x) := (smul_inv_smul₀ (by linarith) _).symm
      _ = c • x := by rw [e]
  have h3 : ‖q x - x‖ ≤ d / 2 := by
    rw [h2, hc, add_smul, one_smul, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_right (by linarith) (mem_closedBall_zero_iff.1 hx)
  have h4 : d ≤ ‖f x - x‖ := hmin hx
  have h5 := norm_sub_le_norm_sub_add_norm_sub (f x) (q x) x
  rw [norm_sub_rev (f x) (q x)] at h5
  linarith [hq x hx]

/-- **Brouwer** for a continuous self-map of `ℝⁿ` with bounded range. -/
theorem of_bounded (g : (Fin n → ℝ) → (Fin n → ℝ)) (hg : Continuous g)
    (R : ℝ) (hR : ∀ v i, |g v i| ≤ R) : ∃ v, g v = v := by
  set M : ℝ := (n + 1) * (|R| + 1) with hM
  have hM0 : 0 < M := by positivity
  let f : E → E := fun x => M⁻¹ • WithLp.toLp 2 (g (M • x.ofLp))
  have h1 : Continuous fun x : E => g (M • x.ofLp) :=
    hg.comp ((PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).const_smul M)
  have h2 : Continuous fun x : E => (WithLp.toLp 2 (g (M • x.ofLp)) : E) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp h1
  have hf : Continuous f := h2.const_smul (M⁻¹)
  have hb : ∀ x ∈ closedBall (0 : E) 1, ‖f x‖ ≤ 1 := by
    intro x _
    simp only [f]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hM0.le, inv_mul_le_one₀ hM0,
      EuclideanSpace.norm_eq]
    rw [Real.sqrt_le_left hM0.le]
    have h1 : ∀ i, ‖g (M • x.ofLp) i‖ ^ 2 ≤ (|R| + 1) ^ 2 := by
      intro i
      rw [Real.norm_eq_abs]
      have : |g (M • x.ofLp) i| ≤ |R| + 1 := (hR _ i).trans (by linarith [le_abs_self R])
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hM, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  obtain ⟨x, _, hx⟩ := unit_ball f hf hb
  refine ⟨M • x.ofLp, ?_⟩
  have := congrArg (fun z : E => M • z.ofLp) hx
  simpa [f, smul_inv_smul₀ hM0.ne'] using this

end Brouwer

end

section
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal

namespace OrderBook

/-! ## The model of Çetin and Waelbroeck -/

/-- Expected cost `E ∫₀ᵗ h(Z+y) dy` of an aggregate informed order `t`; `ν` is the law of `Z`. -/
noncomputable def cost (ν : Measure ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ z, (∫ y in (0:ℝ)..t, h (z + y)) ∂ν

/-- Expected profit of an insider with value `v` who orders `d` while the other insiders order
`U` in total.  At `U + d = 0` the average price is its limit `E h(Z)`. -/
noncomputable def profit (ν : Measure ℝ) (h : ℝ → ℝ) (v U d : ℝ) : ℝ :=
  v * d - (if U + d = 0 then d * ∫ z, h z ∂ν else d / (U + d) * cost ν h (U + d))

/-- Symmetric equilibrium (Definition 2.1 of the source): `μ` is the law of the value `V`,
`ν` that of the noise `Z`, `N` the number of insiders, `h` the order book and `x v` the order
of each insider who knows `V = v`.  The total demand is `Y = N * x V + Z`. -/
structure IsEquilibrium (μ ν : Measure ℝ) (N : ℕ) (h x : ℝ → ℝ) : Prop where
  monotone : Monotone h
  nonconstant : ∃ a b, h a ≠ h b
  measurable_order : Measurable x
  integrable_cost : ∀ t, Integrable (fun z => ∫ y in (0:ℝ)..t, h (z + y)) ν
  ask : ∀ y, 0 < y → h y =
    (∫ p in {p : ℝ × ℝ | y ≤ N * x p.1 + p.2}, p.1 ∂(μ.prod ν))
      / (μ.prod ν).real {p : ℝ × ℝ | y ≤ N * x p.1 + p.2}
  bid : ∀ y, y < 0 → h y =
    (∫ p in {p : ℝ × ℝ | N * x p.1 + p.2 ≤ y}, p.1 ∂(μ.prod ν))
      / (μ.prod ν).real {p : ℝ × ℝ | N * x p.1 + p.2 ≤ y}
  optimal : ∀ᵐ v ∂μ, ∀ d, profit ν h v ((N - 1) * x v) d ≤ profit ν h v ((N - 1) * x v) (x v)

/-- Standard Gaussian law. -/
noncomputable abbrev γ : Measure ℝ := gaussianReal 0 1

/-- Law of the noise with standard deviation `σ`. -/
noncomputable def noise (σ : ℝ) : Measure ℝ := gaussianReal 0 (σ ^ 2).toNNReal

lemma noise_eq_map (σ : ℝ) : noise σ = γ.map (σ * ·) := by
  rw [noise, gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact NNReal.eq (by simp [sq_nonneg])

instance (σ : ℝ) : IsProbabilityMeasure (noise σ) := by unfold noise; infer_instance

/-! ## Change of the unit of the order size -/

lemma IsEquilibrium.scale {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] {N : ℕ} {h x : ℝ → ℝ}
    (e : IsEquilibrium μ ν N h x) {σ : ℝ} (hσ : 0 < σ) :
    IsEquilibrium μ (ν.map (σ * ·)) N (fun y => h (y / σ)) (fun v => σ * x v) := by
  have hm : MeasurableEmbedding (σ * · : ℝ → ℝ) :=
    (Homeomorph.mulLeft₀ σ hσ.ne').measurableEmbedding
  have hinner : ∀ w t, (∫ y in (0:ℝ)..t, h ((σ * w + y) / σ))
      = σ * ∫ s in (0:ℝ)..t / σ, h (w + s) := by
    intro w t
    have h1 : ∀ y, h ((σ * w + y) / σ) = h (w + y / σ) := fun y => by
      congr 1; field_simp
    simp only [h1]
    rw [intervalIntegral.integral_comp_div (fun s => h (w + s)) hσ.ne', zero_div, smul_eq_mul]
  have hcost : ∀ t, cost (ν.map (σ * ·)) (fun y => h (y / σ)) t = σ * cost ν h (t / σ) := by
    intro t
    unfold cost
    rw [hm.integral_map]
    simp only [hinner]
    exact integral_const_mul _ _
  have h0 : (∫ z, h (z / σ) ∂(ν.map (σ * ·))) = ∫ z, h z ∂ν := by
    rw [hm.integral_map]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp [mul_div_cancel_left₀ _ hσ.ne']
  have hprof : ∀ v U d, profit (ν.map (σ * ·)) (fun y => h (y / σ)) v (σ * U) d
      = σ * profit ν h v U (d / σ) := by
    intro v U d
    obtain ⟨d, rfl⟩ : ∃ d', d = σ * d' := ⟨d / σ, (mul_div_cancel₀ _ hσ.ne').symm⟩
    have e1 : (σ * U + σ * d = 0) ↔ (U + d = 0) := by
      rw [← mul_add, mul_eq_zero, or_iff_right hσ.ne']
    simp only [profit, e1, mul_div_cancel_left₀ _ hσ.ne', h0, hcost]
    split_ifs
    · ring
    · rw [← mul_add, mul_div_cancel_left₀ _ hσ.ne', mul_div_mul_left _ _ hσ.ne']; ring
  have hprod : μ.prod (ν.map (σ * ·)) = (μ.prod ν).map (Prod.map id (σ * ·)) := by
    rw [← Measure.map_prod_map μ ν measurable_id (measurable_const_mul σ), Measure.map_id]
  have hme : MeasurableEmbedding (Prod.map id (σ * ·) : ℝ × ℝ → ℝ × ℝ) :=
    MeasurableEmbedding.id.prodMap hm
  have hset : ∀ (s : Set (ℝ × ℝ)),
      (∫ p in s, p.1 ∂(μ.prod (ν.map (σ * ·)))) / (μ.prod (ν.map (σ * ·))).real s
        = (∫ p in (Prod.map id (σ * ·)) ⁻¹' s, p.1 ∂(μ.prod ν))
          / (μ.prod ν).real ((Prod.map id (σ * ·)) ⁻¹' s) := by
    intro s
    rw [hprod, hme.setIntegral_map, measureReal_def, hme.map_apply, ← measureReal_def]
    rfl
  refine ⟨?_, ?_, e.measurable_order.const_mul σ, ?_, ?_, ?_, ?_⟩
  · exact fun a b hab => e.monotone (div_le_div_of_nonneg_right hab hσ.le)
  · obtain ⟨a, b, hab⟩ := e.nonconstant
    exact ⟨σ * a, σ * b, by simpa [mul_div_cancel_left₀ _ hσ.ne'] using hab⟩
  · intro t
    rw [hm.integrable_map_iff]
    refine ((e.integrable_cost (t / σ)).const_mul σ).congr (Eventually.of_forall fun w => ?_)
    exact (hinner w t).symm
  · intro y hy
    rw [hset]
    have : (Prod.map id (σ * ·)) ⁻¹' {p : ℝ × ℝ | y ≤ N * (σ * x p.1) + p.2}
        = {p : ℝ × ℝ | y / σ ≤ N * x p.1 + p.2} := by
      ext p
      simp only [mem_preimage, Prod.map_fst, Prod.map_snd, id_eq, mem_ofPred_eq]
      rw [div_le_iff₀ hσ]
      constructor <;> intro h <;> linarith
    rw [this]
    exact e.ask _ (div_pos hy hσ)
  · intro y hy
    rw [hset]
    have : (Prod.map id (σ * ·)) ⁻¹' {p : ℝ × ℝ | N * (σ * x p.1) + p.2 ≤ y}
        = {p : ℝ × ℝ | N * x p.1 + p.2 ≤ y / σ} := by
      ext p
      simp only [mem_preimage, Prod.map_fst, Prod.map_snd, id_eq, mem_ofPred_eq]
      rw [le_div_iff₀ hσ]
      constructor <;> intro h <;> linarith
    rw [this]
    exact e.bid _ (div_neg_of_neg_of_pos hy hσ)
  · filter_upwards [e.optimal] with v hv
    intro d
    have e1 : ((N:ℝ) - 1) * (σ * x v) = σ * (((N:ℝ) - 1) * x v) := by ring
    rw [e1, hprof, hprof, mul_div_cancel_left₀ _ hσ.ne']
    exact mul_le_mul_of_nonneg_left (hv _) hσ.le

/-! ## Gaussian facts -/

lemma integrable_exp (t : ℝ) : Integrable (fun w => exp (t * w)) γ :=
  integrable_exp_mul_gaussianReal t

lemma integral_exp (t : ℝ) : ∫ w, exp (t * w) ∂γ = exp (t ^ 2 / 2) := by
  have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  simpa [mgf] using this

lemma tilt (f : ℝ → ℝ) (y : ℝ) :
    ∫ w, f (y + w) ∂γ = ∫ u, exp (y * u - y ^ 2 / 2) * f u ∂γ := by
  have h1 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [integral_gaussianReal_eq_integral_smul h1, integral_gaussianReal_eq_integral_smul h1]
  rw [← integral_add_left_eq_self
    (fun u => gaussianPDFReal 0 1 u • (exp (y * u - y ^ 2 / 2) * f u)) y]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have : gaussianPDFReal 0 1 w = gaussianPDFReal 0 1 (y + w) * exp (y * (y + w) - y ^ 2 / 2) := by
    simp only [gaussianPDFReal, sub_zero]
    rw [mul_assoc (√_)⁻¹, ← Real.exp_add]
    congr 2
    push_cast; ring
  simp only [smul_eq_mul]
  rw [this]; ring

lemma map_neg_γ : γ.map (fun x => -x) = γ := by
  rw [gaussianReal_map_neg, neg_zero]

lemma integral_neg_γ (f : ℝ → ℝ) : ∫ z, f (-z) ∂γ = ∫ z, f z ∂γ := by
  have h := (MeasurableEquiv.neg ℝ).measurableEmbedding.integral_map (μ := γ) f
  have e : γ.map (MeasurableEquiv.neg ℝ) = γ := map_neg_γ
  rw [e] at h
  exact h.symm

lemma gamma_Ioi_zero : γ.real (Ioi 0) = 1 / 2 := by
  have := noAtoms_gaussianReal (μ := (0:ℝ)) (one_ne_zero (α := ℝ≥0))
  have h1 : γ (Iio 0) = γ (Ioi 0) := by
    conv_lhs => rw [← map_neg_γ]
    rw [Measure.map_apply measurable_neg measurableSet_Iio]
    congr 1; ext z; simp
  have h2 : γ.real (Iic (0:ℝ)) + γ.real (Ioi 0) = 1 := by
    have h := measureReal_add_measureReal_compl (μ := γ) (measurableSet_Iic (a := (0:ℝ)))
    rwa [compl_Iic, probReal_univ] at h
  have h3 : γ.real (Iic (0:ℝ)) = γ.real (Ioi 0) := by
    rw [measureReal_def, measureReal_def, ← measure_congr Iio_ae_eq_Iic, h1]
  linarith

lemma gamma_pos {s : Set ℝ} (hs : IsOpen s) (hne : s.Nonempty) : 0 < γ.real s := by
  refine ENNReal.toReal_pos (fun h => ?_) (measure_ne_top _ _)
  have := (gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := ℝ≥0))) h
  exact hs.measure_pos volume hne |>.ne' this

lemma integral_pos_γ (f : ℝ → ℝ) (hf : ∀ x, 0 < f x) (hi : Integrable f γ) :
    0 < ∫ x, f x ∂γ := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (hf x).le) hi]
  have : Function.support f = univ := eq_univ_of_forall fun x => (hf x).ne'
  simp [this]

/-- Monotone likelihood ratio: tilting towards larger points raises the mean of `r`. -/
lemma mlr (f g r : ℝ → ℝ) (hf : Integrable f γ) (hg : Integrable g γ)
    (hrf : Integrable (fun u => r u * f u) γ) (hrg : Integrable (fun u => r u * g u) γ)
    (hr : Monotone r) (hlr : ∀ a b, a ≤ b → f b * g a ≤ f a * g b) :
    (∫ u, r u * f u ∂γ) * (∫ u, g u ∂γ) ≤ (∫ u, r u * g u ∂γ) * (∫ u, f u ∂γ) := by
  have key : ∀ p : ℝ × ℝ, 0 ≤ (r p.1 * g p.1) * f p.2 - (r p.1 * f p.1) * g p.2
      + ((r p.2 * g p.2) * f p.1 - (r p.2 * f p.2) * g p.1) := by
    rintro ⟨a, b⟩
    have e : (r a * g a) * f b - (r a * f a) * g b + ((r b * g b) * f a - (r b * f b) * g a)
        = (r b - r a) * (f a * g b - f b * g a) := by ring
    simp only [e]
    rcases le_total a b with h | h
    · exact mul_nonneg (sub_nonneg.2 (hr h)) (sub_nonneg.2 (hlr a b h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hr h)) (sub_nonpos.2 (hlr b a h))
  have i1 : Integrable (fun p : ℝ × ℝ => (r p.1 * g p.1) * f p.2) (γ.prod γ) := hrg.mul_prod hf
  have i2 : Integrable (fun p : ℝ × ℝ => (r p.1 * f p.1) * g p.2) (γ.prod γ) := hrf.mul_prod hg
  have i3 : Integrable (fun p : ℝ × ℝ => (r p.2 * g p.2) * f p.1) (γ.prod γ) :=
    (hf.mul_prod hrg).congr (Eventually.of_forall fun p => mul_comm _ _)
  have i4 : Integrable (fun p : ℝ × ℝ => (r p.2 * f p.2) * g p.1) (γ.prod γ) :=
    (hg.mul_prod hrf).congr (Eventually.of_forall fun p => mul_comm _ _)
  have h0 := integral_nonneg (μ := γ.prod γ) key
  have i12 : Integrable (fun p : ℝ × ℝ =>
      (r p.1 * g p.1) * f p.2 - (r p.1 * f p.1) * g p.2) (γ.prod γ) := i1.sub i2
  have i34 : Integrable (fun p : ℝ × ℝ =>
      (r p.2 * g p.2) * f p.1 - (r p.2 * f p.2) * g p.1) (γ.prod γ) := i3.sub i4
  have e3 : ∫ p : ℝ × ℝ, (r p.2 * g p.2) * f p.1 ∂(γ.prod γ)
      = (∫ u, r u * g u ∂γ) * (∫ u, f u ∂γ) := by
    rw [mul_comm (∫ u, r u * g u ∂γ), ← integral_prod_mul]
    exact integral_congr_ae (Eventually.of_forall fun p => mul_comm _ _)
  have e4 : ∫ p : ℝ × ℝ, (r p.2 * f p.2) * g p.1 ∂(γ.prod γ)
      = (∫ u, r u * f u ∂γ) * (∫ u, g u ∂γ) := by
    rw [mul_comm (∫ u, r u * f u ∂γ), ← integral_prod_mul]
    exact integral_congr_ae (Eventually.of_forall fun p => mul_comm _ _)
  rw [integral_add i12 i34, integral_sub i1 i2, integral_sub i3 i4,
    integral_prod_mul (fun u => r u * g u) f, integral_prod_mul (fun u => r u * f u) g,
    e3, e4] at h0
  linarith

/-! ## Pareto values -/

/-- Law of a Pareto(`α`) value on `[1,∞)`. -/
noncomputable abbrev μP (α : ℝ) : Measure ℝ := paretoMeasure 1 α

variable {α : ℝ}

/-- `E V = α/(α-1)`. -/
noncomputable def ρ (α : ℝ) : ℝ := α / (α - 1)

lemma one_lt_ρ (hα : 1 < α) : 1 < ρ α := by
  rw [ρ, one_lt_div (by linarith)]; linarith

lemma prob (hα : 1 < α) : IsProbabilityMeasure (μP α) :=
  isProbabilityMeasure_paretoMeasure one_pos (by linarith)

lemma noAtoms_μ (α : ℝ) : NullSingletonClass (μP α) := by
  unfold μP paretoMeasure; infer_instance

lemma setIntegral_μ (hα : 0 < α) (f : ℝ → ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ u in s, f u ∂(μP α) = ∫ u in s ∩ Ici 1, α * u ^ (-(α + 1)) * f u := by
  unfold μP paretoMeasure
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (f := paretoPDF 1 α) (by exact (measurable_paretoPDFReal 1 α).ennreal_ofReal)
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top) f hs]
  rw [← setIntegral_indicator measurableSet_Ici]
  refine setIntegral_congr_fun hs fun u _ => ?_
  by_cases h : (1:ℝ) ≤ u
  · simp only [indicator_of_mem (mem_Ici.2 h), paretoPDF, paretoPDFReal, if_pos h, smul_eq_mul,
      one_rpow, mul_one]
    rw [ENNReal.toReal_ofReal (mul_nonneg hα.le (rpow_nonneg (by linarith) _))]
  · simp [indicator_of_notMem (show u ∉ Ici (1:ℝ) from h), paretoPDF, paretoPDFReal, if_neg h]

lemma ae_one_lt (hα : 0 < α) : ∀ᵐ v ∂(μP α), 1 < v := by
  haveI := noAtoms_μ α
  have h1 : μP α (Iio 1) = 0 := by
    unfold μP paretoMeasure
    rw [withDensity_apply _ measurableSet_Iio]
    exact lintegral_paretoPDF_of_le le_rfl
  have h2 : μP α (Iic 1) = 0 := by rw [← measure_congr Iio_ae_eq_Iic]; exact h1
  rw [ae_iff]
  simp only [not_lt]
  exact h2

lemma mass_Ioi (hα : 1 < α) {v : ℝ} (hv : 1 ≤ v) : (μP α).real (Ioi v) = v ^ (-α) := by
  have h := setIntegral_μ (α := α) (by linarith) (fun _ => (1:ℝ)) (measurableSet_Ioi (a := v))
  rw [setIntegral_const, smul_eq_mul, mul_one] at h
  rw [h, inter_eq_left.2 (show Ioi v ⊆ Ici (1:ℝ) from
    fun _ hu => le_of_lt (lt_of_le_of_lt hv hu))]
  simp only [mul_one]
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by linarith),
    show -(α + 1) + 1 = -α by ring]
  have : α ≠ 0 := by linarith
  field_simp

lemma tail_Ioi (hα : 1 < α) {v : ℝ} (hv : 1 ≤ v) :
    ∫ u in Ioi v, u ∂(μP α) = ρ α * v ^ (1 - α) := by
  rw [setIntegral_μ (α := α) (by linarith) (fun u => u) measurableSet_Ioi,
    inter_eq_left.2 (show Ioi v ⊆ Ici (1:ℝ) from
    fun _ hu => le_of_lt (lt_of_le_of_lt hv hu))]
  have : ∫ u in Ioi v, α * u ^ (-(α + 1)) * u = ∫ u in Ioi v, α * u ^ (-α) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : v < u) => ?_
    have hu0 : 0 < u := by linarith
    have : u ^ (-α) = u ^ (-(α + 1)) * u := by
      rw [← rpow_add_one hu0.ne']; ring_nf
    simp only [this]; ring
  rw [this, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by linarith), ρ,
    show -α + 1 = 1 - α by ring]
  have h1 : α - 1 ≠ 0 := by linarith
  have h2 : 1 - α ≠ 0 := by linarith
  field_simp
  ring

lemma integrable_id (hα : 1 < α) : Integrable (fun u : ℝ => u) (μP α) := by
  haveI := prob hα
  have h := tail_Ioi hα (v := 1) le_rfl
  have hne : ∫ u in Ioi 1, u ∂(μP α) ≠ 0 := by
    rw [h, one_rpow, mul_one]; exact (zero_lt_one.trans (one_lt_ρ hα)).ne'
  have h1 : IntegrableOn (fun u : ℝ => u) (Ioi 1) (μP α) := by
    by_contra hc
    exact hne (integral_undef hc)
  have : (μP α).restrict (Ioi 1) = μP α :=
    Measure.restrict_eq_self_of_ae_mem (ae_one_lt (by linarith))
  rwa [IntegrableOn, this] at h1

lemma integral_id_μ (hα : 1 < α) : ∫ u, u ∂(μP α) = ρ α := by
  have : (μP α).restrict (Ioi 1) = μP α :=
    Measure.restrict_eq_self_of_ae_mem (ae_one_lt (by linarith))
  conv_lhs => rw [← this]
  rw [tail_Ioi hα le_rfl, one_rpow, mul_one]

/-! Upper and lower tail masses and tail first moments, as functions of the threshold. -/

noncomputable def Pp (α v : ℝ) : ℝ := v ^ (-α)
noncomputable def Ap (α v : ℝ) : ℝ := ρ α * v ^ (1 - α)
noncomputable def Pm (α v : ℝ) : ℝ := 1 - v ^ (-α)
noncomputable def Am (α v : ℝ) : ℝ := ρ α - ρ α * v ^ (1 - α)

lemma mass_Iic (hα : 1 < α) {v : ℝ} (hv : 1 ≤ v) : (μP α).real (Iic v) = Pm α v := by
  haveI := prob hα
  have h := measureReal_add_measureReal_compl (μ := μP α) (measurableSet_Iic (a := v))
  rw [compl_Iic, probReal_univ, mass_Ioi hα hv] at h
  unfold Pm; linarith

lemma tail_Iic (hα : 1 < α) {v : ℝ} (hv : 1 ≤ v) : ∫ u in Iic v, u ∂(μP α) = Am α v := by
  have h := integral_add_compl (measurableSet_Iic (a := v)) (integrable_id hα)
  rw [compl_Iic, tail_Ioi hα hv, integral_id_μ hα] at h
  unfold Am; linarith

lemma Pm_le_Am (hα : 1 < α) {v : ℝ} (hv : 1 ≤ v) : Pm α v ≤ Am α v := by
  haveI := prob hα
  rw [← mass_Iic hα hv, ← tail_Iic hα hv]
  have h := setIntegral_mono_ae_restrict (μ := μP α) (s := Iic v) (f := fun _ => (1:ℝ))
    (integrableOn_const (measure_ne_top _ _)) (integrable_id hα).integrableOn
    (ae_restrict_of_ae ((ae_one_lt (by linarith)).mono fun u hu => hu.le))
  rwa [setIntegral_const, smul_eq_mul, mul_one] at h

lemma Ap_eq (hα : 1 < α) {v : ℝ} (hv : 0 < v) : Ap α v = ρ α * v * Pp α v := by
  unfold Ap Pp
  rw [sub_eq_add_neg, rpow_add hv, rpow_one]; ring

lemma Pp_pos {v : ℝ} (hv : 0 < v) : 0 < Pp α v := rpow_pos_of_pos hv _

lemma Pm_pos (hα : 1 < α) {v : ℝ} (hv : 1 < v) : 0 < Pm α v :=
  sub_pos.2 (rpow_lt_one_of_one_lt_of_neg hv (by linarith))

lemma Pm_le_one {v : ℝ} (hv : 0 < v) : Pm α v ≤ 1 :=
  sub_le_self _ (rpow_nonneg hv.le _)

lemma Am_mono (hα : 1 < α) {v w : ℝ} (hv : 1 < v) (hvw : v ≤ w) :
    Am α v / Pm α v ≤ Am α w / Pm α w := by
  have hw : 1 < w := lt_of_lt_of_le hv hvw
  haveI := prob hα
  rw [div_le_div_iff₀ (Pm_pos hα hv) (Pm_pos hα hw)]
  have hi := integrable_id hα
  have hU : Iic w = Iic v ∪ Ioc v w := (Iic_union_Ioc_eq_Iic hvw).symm
  have hd : Disjoint (Iic v) (Ioc v w) := Iic_disjoint_Ioc le_rfl
  have hA : Am α w = Am α v + ∫ u in Ioc v w, u ∂(μP α) := by
    rw [← tail_Iic hα hw.le, ← tail_Iic hα hv.le, hU,
      setIntegral_union hd measurableSet_Ioc hi.integrableOn hi.integrableOn]
  have hP : Pm α w = Pm α v + (μP α).real (Ioc v w) := by
    rw [← mass_Iic hα hw.le, ← mass_Iic hα hv.le, hU,
      measureReal_union hd measurableSet_Ioc]
  have h1 : v * (μP α).real (Ioc v w) ≤ ∫ u in Ioc v w, u ∂(μP α) := by
    have := setIntegral_ge_of_const_le_real (c := v) measurableSet_Ioc
      (measure_ne_top (μP α) (Ioc v w)) (fun u hu => hu.1.le) hi.integrableOn
    exact this
  have h2 : Am α v ≤ v * Pm α v := by
    rw [← tail_Iic hα hv.le, ← mass_Iic hα hv.le]
    have : ∫ u in Iic v, u ∂(μP α) ≤ ∫ _ in Iic v, v ∂(μP α) :=
      setIntegral_mono_on hi.integrableOn (integrableOn_const (measure_ne_top _ _))
        measurableSet_Iic (fun u hu => hu)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at this
    exact this
  rw [hA, hP]
  have h3 : 0 ≤ (μP α).real (Ioc v w) := measureReal_nonneg
  have h4 := (Pm_pos hα hv).le
  nlinarith [mul_le_mul_of_nonneg_right h1 h4, mul_le_mul_of_nonneg_right h2 h3]

lemma Am_lt (hα : 1 < α) {v : ℝ} (hv : 1 < v) : Am α v < v * Pm α v := by
  haveI := prob hα
  have hi := integrable_id hα
  have hf : IntegrableOn (fun u => v - u) (Iic v) (μP α) :=
    ((integrable_const v).sub hi).integrableOn
  have : 0 < ∫ u in Iic v, (v - u) ∂(μP α) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae ?_ hf]
    · set m := (1 + v) / 2 with hm
      have hm1 : 1 < m := by rw [hm]; linarith
      have hmv : m < v := by rw [hm]; linarith
      have hsub : Iic m ⊆ Function.support (fun u => v - u) ∩ Iic v := by
        intro u (hu : u ≤ m)
        exact ⟨(sub_pos.2 (lt_of_le_of_lt hu hmv)).ne', le_of_lt (lt_of_le_of_lt hu hmv)⟩
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      have h := Pm_pos hα hm1
      rw [← mass_Iic hα hm1.le] at h
      exact (ENNReal.toReal_pos_iff.1 h).1
    · rw [EventuallyLE, ae_restrict_iff' measurableSet_Iic]
      exact Eventually.of_forall fun u hu => sub_nonneg.2 hu
  rw [integral_sub (integrableOn_const (measure_ne_top _ _)) hi.integrableOn,
    setIntegral_const, smul_eq_mul, mass_Iic hα hv.le, tail_Iic hα hv.le, mul_comm] at this
  linarith

/-! ## The barrier -/

noncomputable def cc (α : ℝ) : ℝ := sqrt (2 * log (8 * ρ α) / (α - 1))
noncomputable def S (α x : ℝ) : ℝ := 2 * ρ α * exp (cc α * max (x + α * cc α) 0)
noncomputable def ell (α x : ℝ) : ℝ := 1 + (ρ α - 1) * γ.real (Ioi (-x))

lemma cc_pos (hα : 1 < α) : 0 < cc α := by
  have := one_lt_ρ hα
  exact sqrt_pos.2 (div_pos (mul_pos two_pos (log_pos (by linarith))) (by linarith))

lemma cc_small (hα : 1 < α) : 4 * ρ α * exp (-(α - 1) * cc α ^ 2 / 2) = 1 / 2 := by
  have h := one_lt_ρ hα
  have h1 : α - 1 ≠ 0 := by linarith
  have e : -(α - 1) * cc α ^ 2 / 2 = -log (8 * ρ α) := by
    rw [cc, sq_sqrt (div_nonneg (mul_nonneg two_pos.le (log_nonneg (by linarith)))
      (by linarith))]
    field_simp
  rw [e, exp_neg, exp_log (by linarith)]
  have : ρ α ≠ 0 := by linarith
  field_simp
  ring

lemma S_ge (hα : 1 < α) (x : ℝ) : 2 * ρ α ≤ S α x := by
  have := one_lt_ρ hα
  exact le_mul_of_one_le_right (by linarith)
    (one_le_exp (mul_nonneg (cc_pos hα).le (le_max_right _ _)))

lemma S_pos (hα : 1 < α) (x : ℝ) : 0 < S α x := by
  have := one_lt_ρ hα
  linarith [S_ge hα x]

lemma S_mono (hα : 1 < α) : Monotone (S α) := by
  intro a b hab
  have := one_lt_ρ hα
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by linarith)
  exact mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) (cc_pos hα).le

lemma S_cont (α : ℝ) : Continuous (S α) := by unfold S; fun_prop

lemma S_le (hα : 1 < α) (x w : ℝ) :
    S α (x + w) ≤ 2 * ρ α * (1 + exp (cc α * max (x + α * cc α) 0) * exp (cc α * w)) := by
  have h := one_lt_ρ hα
  have hc := cc_pos hα
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  rcases le_total (x + w + α * cc α) 0 with h1 | h1
  · rw [max_eq_right h1, mul_zero, exp_zero]
    exact le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (exp_pos _).le)
  · rw [max_eq_left h1, ← exp_add]
    refine le_add_of_nonneg_of_le zero_le_one (exp_le_exp.2 ?_)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    linarith [le_max_left (x + α * cc α) 0]

lemma S_integrable (hα : 1 < α) (x : ℝ) : Integrable (fun w => S α (x + w)) γ := by
  refine Integrable.mono' (g := fun w =>
    2 * ρ α * (1 + exp (cc α * max (x + α * cc α) 0) * exp (cc α * w))) ?_ ?_ ?_
  · exact ((integrable_const 1).add ((integrable_exp _).const_mul _)).const_mul _
  · exact ((S_cont α).comp (continuous_const.add continuous_id)).aestronglyMeasurable
  · refine Eventually.of_forall fun w => ?_
    rw [Real.norm_of_nonneg (S_pos hα _).le]
    exact S_le hα x w

lemma S_integral (hα : 1 < α) (x : ℝ) :
    ∫ w, S α (x + w) ∂γ ≤ (exp (cc α ^ 2 / 2) + 1) * S α x := by
  have h := one_lt_ρ hα
  set e := exp (cc α * max (x + α * cc α) 0) with he
  have he1 : 1 ≤ e := one_le_exp (mul_nonneg (cc_pos hα).le (le_max_right _ _))
  have h1 : ∫ w, S α (x + w) ∂γ ≤ ∫ w, 2 * ρ α * (1 + e * exp (cc α * w)) ∂γ :=
    integral_mono (S_integrable hα x)
      (((integrable_const 1).add ((integrable_exp _).const_mul _)).const_mul _) (S_le hα x)
  rw [integral_const_mul, integral_add (integrable_const 1) ((integrable_exp _).const_mul _),
    integral_const_mul, integral_exp, integral_const, probReal_univ, one_smul] at h1
  refine h1.trans ?_
  have : S α x = 2 * ρ α * e := rfl
  rw [this]
  have hk := (exp_pos (cc α ^ 2 / 2)).le
  have : 1 + e * exp (cc α ^ 2 / 2) ≤ (exp (cc α ^ 2 / 2) + 1) * e := by nlinarith
  calc 2 * ρ α * (1 + e * exp (cc α ^ 2 / 2))
      ≤ 2 * ρ α * ((exp (cc α ^ 2 / 2) + 1) * e) := mul_le_mul_of_nonneg_left this (by linarith)
    _ = _ := by ring

lemma ell_le_ρ (hα : 1 < α) (x : ℝ) : ell α x ≤ ρ α := by
  have := one_lt_ρ hα
  have h : γ.real (Ioi (-x)) ≤ 1 := measureReal_le_one
  unfold ell; nlinarith

lemma one_lt_ell (hα : 1 < α) (x : ℝ) : 1 < ell α x := by
  have := one_lt_ρ hα
  have h : 0 < γ.real (Ioi (-x)) := gamma_pos isOpen_Ioi nonempty_Ioi
  have : 0 < (ρ α - 1) * γ.real (Ioi (-x)) := mul_pos (by linarith) h
  unfold ell; linarith

lemma ell_le_S (hα : 1 < α) (x : ℝ) : ell α x ≤ S α x := by
  have := one_lt_ρ hα
  linarith [ell_le_ρ hα x, S_ge hα x]

lemma ell_mono (hα : 1 < α) : Monotone (ell α) := by
  intro a b hab
  have := one_lt_ρ hα
  have h : γ.real (Ioi (-a)) ≤ γ.real (Ioi (-b)) :=
    measureReal_mono (Ioi_subset_Ioi (by linarith)) (measure_ne_top _ _)
  unfold ell
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ ρ α - 1 by linarith)
  linarith

/-! ## The operator -/

/-- The class of marginal cost functions on which the fixed point is sought. -/
structure Adm (α : ℝ) (F : ℝ → ℝ) : Prop where
  mono : Monotone F
  lower : ∀ x, ell α x ≤ F x
  upper : ∀ x, F x ≤ S α x

lemma Adm.one_lt (hα : 1 < α) {F : ℝ → ℝ} (hF : Adm α F) (x : ℝ) : 1 < F x :=
  lt_of_lt_of_le (one_lt_ell hα x) (hF.lower x)

lemma Adm.pos (hα : 1 < α) {F : ℝ → ℝ} (hF : Adm α F) (x : ℝ) : 0 < F x :=
  lt_trans one_pos (hF.one_lt hα x)

/-- What the estimates on a single marginal cost function need. -/
structure Reg (F : ℝ → ℝ) : Prop where
  mono : Monotone F
  one_lt : ∀ x, 1 < F x

lemma Reg.pos {F : ℝ → ℝ} (hF : Reg F) (x : ℝ) : 0 < F x := lt_trans one_pos (hF.one_lt x)

lemma Adm.reg (hα : 1 < α) {F : ℝ → ℝ} (hF : Adm α F) : Reg F := ⟨hF.mono, hF.one_lt hα⟩

noncomputable def E (φ : ℝ → ℝ) (F : ℝ → ℝ) (y : ℝ) : ℝ := ∫ w, φ (F (y + w)) ∂γ

/-- The order book quoted when the insiders' marginal cost is `F`. -/
noncomputable def book (α : ℝ) (F : ℝ → ℝ) (y : ℝ) : ℝ :=
  if 0 < y then E (Ap α) F y / E (Pp α) F y
  else if y < 0 then E (Am α) F y / E (Pm α) F y
  else ρ α

noncomputable def T (α : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ := ∫ w, book α F (x + w) ∂γ

lemma meas_F {F : ℝ → ℝ} (hF : Monotone F) (y : ℝ) : Measurable fun w => F (y + w) :=
  hF.measurable.comp (measurable_const_add y)

lemma integrable_of_bound {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ x, ‖f x‖ ≤ C) :
    Integrable f γ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall h)

lemma bounds (hα : 1 < α) {v : ℝ} (hv : 1 < v) :
    ‖Pp α v‖ ≤ 1 ∧ ‖Ap α v‖ ≤ ρ α ∧ ‖Pm α v‖ ≤ 1 ∧ ‖Am α v‖ ≤ ρ α := by
  have hρ := one_lt_ρ hα
  have h0 : 0 < v := by linarith
  have a1 : v ^ (-α) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hv.le (by linarith)
  have a2 : v ^ (1 - α) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hv.le (by linarith)
  have b1 : 0 ≤ v ^ (-α) := rpow_nonneg h0.le _
  have b2 : 0 ≤ v ^ (1 - α) := rpow_nonneg h0.le _
  unfold Pp Ap Pm Am
  simp only [Real.norm_eq_abs, abs_le]
  refine ⟨⟨by linarith, a1⟩, ⟨?_, ?_⟩, ⟨by linarith, by linarith⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

lemma meas_Pp (α : ℝ) : Measurable (Pp α) := by unfold Pp; fun_prop
lemma meas_Ap (α : ℝ) : Measurable (Ap α) := by unfold Ap; fun_prop
lemma meas_Pm (α : ℝ) : Measurable (Pm α) := by unfold Pm; fun_prop
lemma meas_Am (α : ℝ) : Measurable (Am α) := by unfold Am; fun_prop

lemma int_comp (hα : 1 < α) {F : ℝ → ℝ} (hF : Reg F) (y : ℝ) :
    Integrable (fun w => Pp α (F (y + w))) γ ∧ Integrable (fun w => Ap α (F (y + w))) γ ∧
    Integrable (fun w => Pm α (F (y + w))) γ ∧ Integrable (fun w => Am α (F (y + w))) γ :=
  ⟨integrable_of_bound ((meas_Pp α).comp (meas_F hF.mono y)) 1
      fun _ => (bounds hα (hF.one_lt _)).1,
   integrable_of_bound ((meas_Ap α).comp (meas_F hF.mono y)) (ρ α)
      fun _ => (bounds hα (hF.one_lt _)).2.1,
   integrable_of_bound ((meas_Pm α).comp (meas_F hF.mono y)) 1
      fun _ => (bounds hα (hF.one_lt _)).2.2.1,
   integrable_of_bound ((meas_Am α).comp (meas_F hF.mono y)) (ρ α)
      fun _ => (bounds hα (hF.one_lt _)).2.2.2⟩

lemma EPp_pos (hα : 1 < α) {F : ℝ → ℝ} (hF : Reg F) (y : ℝ) : 0 < E (Pp α) F y :=
  integral_pos_γ _ (fun _ => Pp_pos (hF.pos _)) (int_comp hα hF y).1

lemma EPm_pos (hα : 1 < α) {F : ℝ → ℝ} (hF : Reg F) (y : ℝ) : 0 < E (Pm α) F y :=
  integral_pos_γ _ (fun _ => Pm_pos hα (hF.one_lt _)) (int_comp hα hF y).2.2.1

lemma ask_ge (hα : 1 < α) {F : ℝ → ℝ} (hF : Reg F) (y : ℝ) :
    ρ α ≤ E (Ap α) F y / E (Pp α) F y := by
  have hρ := one_lt_ρ hα
  rw [le_div_iff₀ (EPp_pos hα hF y), E, E, ← integral_const_mul]
  refine integral_mono ((int_comp hα hF y).1.const_mul _) (int_comp hα hF y).2.1 fun w => ?_
  have h1 := hF.one_lt (y + w)
  simp only [Ap_eq hα (hF.pos _)]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) h1.le)
    (Pp_pos (hF.pos _)).le

lemma bid_le (hα : 1 < α) {F : ℝ → ℝ} (hF : Reg F) (y : ℝ) :
    E (Am α) F y / E (Pm α) F y ≤ ρ α := by
  rw [div_le_iff₀ (EPm_pos hα hF y), E, E, ← integral_const_mul]
  refine integral_mono (int_comp hα hF y).2.2.2 ((int_comp hα hF y).2.2.1.const_mul _)
    fun w => ?_
  have h1 := hF.one_lt (y + w)
  have h2 := Ap_eq hα (hF.pos (y + w))
  have hρ := one_lt_ρ hα
  have h3 : ρ α * Pp α (F (y + w)) ≤ Ap α (F (y + w)) := by
    rw [h2]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) h1.le)
      (Pp_pos (hF.pos _)).le
  simp only [Am, Pm, Ap, Pp] at h3 ⊢
  linarith

lemma ratio_nonneg (hα : 1 < α) {F : ℝ → ℝ} (hF : Adm α F) (y : ℝ) :
    0 ≤ E (Am α) F y / E (Pm α) F y := by
  refine div_nonneg (integral_nonneg fun w => ?_) (EPm_pos hα (hF.reg hα) y).le
  have h1 := hF.one_lt hα (y + w)
  have hρ := one_lt_ρ hα
  exact sub_nonneg.2 (mul_le_of_le_one_right (by linarith)
    (rpow_le_one_of_one_le_of_nonpos h1.le (by linarith)))

/-- Jensen bound and barrier: for `y > 0` the ask price is below the barrier. -/
lemma ask_le (hα : 1 < α) {F : ℝ → ℝ} (hF : Adm α F) {y : ℝ} (hy : 0 < y) :
    E (Ap α) F y / E (Pp α) F y ≤ 2 * ρ α * exp (-α * cc α ^ 2 / 2) * S α y := by
  have hρ := one_lt_ρ hα
  have hc := cc_pos hα
  have hα0 : (0:ℝ) < α := by linarith
  set m := E (Pp α) F y with hm
  have hm0 : 0 < m := EPp_pos hα (hF.reg hα) y
  have hS : S α y = 2 * ρ α * exp (cc α * (y + α * cc α)) := by
    rw [S, max_eq_left]
    have := mul_pos hα0 hc
    linarith
  -- Jensen
  have hJ : E (Ap α) F y ≤ ρ α * m ^ ((α - 1) / α) := by
    have hr0 : (0:ℝ) ≤ (α - 1) / α := div_nonneg (by linarith) hα0.le
    have hr1 : (α - 1) / α ≤ 1 := by rw [div_le_one hα0]; linarith
    have hpow : ∀ w, (Pp α (F (y + w))) ^ ((α - 1) / α) = F (y + w) ^ (1 - α) := by
      intro w
      rw [Pp, ← rpow_mul (hF.pos hα _).le]
      congr 1; field_simp; ring
    have hi : Integrable (fun w => (Pp α (F (y + w))) ^ ((α - 1) / α)) γ := by
      simp only [hpow]
      refine integrable_of_bound ((meas_F hF.mono y).pow_const _) 1 fun w => ?_
      rw [Real.norm_of_nonneg (rpow_nonneg (hF.pos hα _).le _)]
      exact rpow_le_one_of_one_le_of_nonpos (hF.one_lt hα _).le (by linarith)
    have := ConcaveOn.le_map_integral (μ := γ) (f := fun w => Pp α (F (y + w)))
      (Real.concaveOn_rpow hr0 hr1)
      (continuousOn_id.rpow_const fun _ _ => Or.inr hr0) isClosed_Ici
      (Eventually.of_forall fun w => (Pp_pos (hF.pos hα _)).le) (int_comp hα (hF.reg hα) y).1 hi
    simp only [hpow] at this
    calc E (Ap α) F y = ρ α * ∫ w, F (y + w) ^ (1 - α) ∂γ := integral_const_mul _ _
      _ ≤ ρ α * m ^ ((α - 1) / α) := mul_le_mul_of_nonneg_left this (by linarith)
  -- lower bound for the mass
  have hlow : (S α y) ^ (-α) * exp (α ^ 2 * cc α ^ 2 / 2) / 2 ≤ m := by
    set t := -(α * cc α) with ht
    have hb : ∀ w, (Ioi (-(y + α * cc α))).indicator
        (fun w => (2 * ρ α) ^ (-α) * exp (t * (y + α * cc α)) * exp (t * w)) w
          ≤ Pp α (F (y + w)) := by
      intro w
      by_cases hw : w ∈ Ioi (-(y + α * cc α))
      · rw [indicator_of_mem hw]
        have hw' : -(y + α * cc α) < w := hw
        have hSw : S α (y + w) = 2 * ρ α * exp (cc α * (y + α * cc α + w)) := by
          rw [S, max_eq_left (by linarith), show y + w + α * cc α = y + α * cc α + w by ring]
        have h1 : (S α (y + w)) ^ (-α) ≤ Pp α (F (y + w)) :=
          rpow_le_rpow_of_nonpos (hF.pos hα _) (hF.upper _) (by linarith)
        refine le_trans (le_of_eq ?_) h1
        rw [hSw, mul_rpow (by linarith) (exp_pos _).le, ← exp_mul, mul_assoc, ← exp_add]
        congr 2
        rw [ht]; ring
      · rw [indicator_of_notMem hw]
        exact (Pp_pos (hF.pos hα _)).le
    have h1 := integral_mono (μ := γ)
      (((integrable_exp t).const_mul _).indicator measurableSet_Ioi) (int_comp hα (hF.reg hα) y).1 hb
    refine le_trans ?_ h1
    have h2 : ∫ w, (Ioi (-(y + α * cc α))).indicator
        (fun w => (2 * ρ α) ^ (-α) * exp (t * (y + α * cc α)) * exp (t * w)) w ∂γ
        = (2 * ρ α) ^ (-α) * exp (t * (y + α * cc α)) *
          (exp (t ^ 2 / 2) * γ.real (Ioi (-y))) := by
      have e1 : ∀ w, (Ioi (-(y + α * cc α))).indicator
          (fun w => (2 * ρ α) ^ (-α) * exp (t * (y + α * cc α)) * exp (t * w)) w
          = (2 * ρ α) ^ (-α) * exp (t * (y + α * cc α)) *
            (exp (t * w - t ^ 2 / 2) * ((Ioi (-(y + α * cc α))).indicator 1 w)
              * exp (t ^ 2 / 2)) := by
        intro w
        by_cases hw : w ∈ Ioi (-(y + α * cc α))
        · rw [indicator_of_mem hw, indicator_of_mem hw, Pi.one_apply, mul_one, ← exp_add,
            sub_add_cancel]
        · rw [indicator_of_notMem hw, indicator_of_notMem hw]; ring
      simp only [e1]
      rw [integral_const_mul, integral_mul_const, ← tilt]
      have e2 : (fun w => (Ioi (-(y + α * cc α))).indicator (1 : ℝ → ℝ) (t + w))
          = (Ioi (-y)).indicator 1 := by
        funext w
        have : t + w ∈ Ioi (-(y + α * cc α)) ↔ w ∈ Ioi (-y) := by
          simp only [mem_Ioi, ht]
          constructor <;> intro h <;> linarith
        by_cases hw : w ∈ Ioi (-y)
        · rw [indicator_of_mem hw, indicator_of_mem (this.2 hw)]; rfl
        · rw [indicator_of_notMem hw, indicator_of_notMem (mt this.1 hw)]
      rw [e2, integral_indicator_one measurableSet_Ioi]
      ring
    rw [h2]
    have h3 : 1 / 2 ≤ γ.real (Ioi (-y)) := by
      rw [← gamma_Ioi_zero]
      exact measureReal_mono (Ioi_subset_Ioi (by linarith)) (measure_ne_top _ _)
    have h4 : (S α y) ^ (-α) * exp (α ^ 2 * cc α ^ 2 / 2)
        = (2 * ρ α) ^ (-α) * exp (t * (y + α * cc α)) * exp (t ^ 2 / 2) := by
      rw [hS, mul_rpow (by linarith) (exp_pos _).le, ← exp_mul]
      congr 3
      · rw [ht]; ring
      · rw [ht]; ring
    rw [h4]
    have h5 : 0 ≤ (2 * ρ α) ^ (-α) * exp (t * (y + α * cc α)) * exp (t ^ 2 / 2) :=
      mul_nonneg (mul_nonneg (rpow_nonneg (by linarith) _) (exp_pos _).le) (exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_left h3 h5]
  -- combine
  have hk : (S α y * exp (-α * cc α ^ 2 / 2)) ^ (-α) / 2 ≤ m := by
    refine le_trans (le_of_eq ?_) hlow
    rw [mul_rpow (S_pos hα y).le (exp_pos _).le, ← exp_mul]
    congr 3; ring
  set K := S α y * exp (-α * cc α ^ 2 / 2) with hK
  have hK0 : 0 < K := mul_pos (S_pos hα y) (exp_pos _)
  have h6 : m ^ (-(1 / α)) ≤ 2 * K := by
    have h7 : K ^ (-α) / 2 > 0 := div_pos (rpow_pos_of_pos hK0 _) two_pos
    have h8 := rpow_le_rpow_of_nonpos h7 hk (neg_nonpos.2 (one_div_nonneg.2 hα0.le))
    refine h8.trans ?_
    have h9 : (K ^ (-α) / 2) ^ (-(1 / α)) = K * 2 ^ (1 / α) := by
      rw [div_rpow (rpow_nonneg hK0.le _) two_pos.le, ← rpow_mul hK0.le,
        rpow_neg two_pos.le, div_inv_eq_mul,
        show -α * -(1 / α) = 1 by field_simp, rpow_one]
    rw [h9, mul_comm 2 K]
    refine mul_le_mul_of_nonneg_left ?_ hK0.le
    calc (2:ℝ) ^ (1 / α) ≤ 2 ^ (1:ℝ) :=
          rpow_le_rpow_of_exponent_le one_le_two (by rw [div_le_one hα0]; linarith)
      _ = 2 := rpow_one 2
  have h10 : E (Ap α) F y / m ≤ ρ α * m ^ (-(1 / α)) := by
    rw [div_le_iff₀ hm0, mul_assoc]
    refine hJ.trans (le_of_eq ?_)
    conv_rhs => arg 2; arg 2; rw [← rpow_one m]
    rw [← rpow_add hm0]
    congr 2; field_simp; ring
  calc E (Ap α) F y / m ≤ ρ α * m ^ (-(1 / α)) := h10
    _ ≤ ρ α * (2 * K) := mul_le_mul_of_nonneg_left h6 (by linarith)
    _ = _ := by rw [hK]; ring

lemma book_nonneg (hα : 1 < α) {F : ℝ → ℝ} (hF : Adm α F) (y : ℝ) : 0 ≤ book α F y := by
  have hρ := one_lt_ρ hα
  unfold book
  split_ifs
  · linarith [ask_ge hα (hF.reg hα) y]
  · exact ratio_nonneg hα hF y
  · linarith

lemma book_le (hα : 1 < α) {F : ℝ → ℝ} (hF : Adm α F) (y : ℝ) :
    book α F y ≤ ρ α + 2 * ρ α * exp (-α * cc α ^ 2 / 2) * S α y := by
  have hρ := one_lt_ρ hα
  have h0 : 0 ≤ 2 * ρ α * exp (-α * cc α ^ 2 / 2) * S α y :=
    mul_nonneg (mul_nonneg (by linarith) (exp_pos _).le) (S_pos hα y).le
  unfold book
  split_ifs with h1 h2
  · linarith [ask_le hα hF h1]
  · linarith [bid_le hα (hF.reg hα) y]
  · linarith

lemma small_le (hα : 1 < α) : 2 * ρ α * exp (-α * cc α ^ 2 / 2) ≤ 1 := by
  have hρ := one_lt_ρ hα
  have h := cc_small hα
  have : exp (-α * cc α ^ 2 / 2) ≤ exp (-(α - 1) * cc α ^ 2 / 2) :=
    exp_le_exp.2 (by nlinarith [sq_nonneg (cc α)])
  nlinarith [exp_pos (-α * cc α ^ 2 / 2)]

/-- A crude envelope for all order books of admissible `F`. -/
lemma book_le' (hα : 1 < α) {F : ℝ → ℝ} (hF : Adm α F) (y : ℝ) :
    book α F y ≤ ρ α + S α y :=
  (book_le hα hF y).trans <| add_le_add le_rfl <|
    mul_le_of_le_one_left (S_pos hα y).le (small_le hα)

lemma ask_eq (α : ℝ) (F : ℝ → ℝ) (φ : ℝ → ℝ) (y : ℝ) :
    E φ F y = exp (-(y ^ 2 / 2)) * ∫ u, exp (y * u) * φ (F u) ∂γ := by
  unfold E
  rw [tilt (fun u => φ (F u)) y, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [sub_eq_neg_add, exp_add]; ring

lemma ratio_mono (hα : 1 < α) {F : ℝ → ℝ} (hF : Reg F) (A P r : ℝ → ℝ)
    (hA : Measurable A) (hP : Measurable P) (C : ℝ)
    (hAb : ∀ v, 1 < v → ‖A v‖ ≤ C) (hPb : ∀ v, 1 < v → ‖P v‖ ≤ C)
    (hPp : ∀ v, 1 < v → 0 < P v) (hr : ∀ v, 1 < v → r v = A v / P v)
    (hrm : ∀ v w, 1 < v → v ≤ w → r v ≤ r w) {y z : ℝ} (hyz : y ≤ z) :
    E A F y / E P F y ≤ E A F z / E P F z := by
  have hI : ∀ (φ : ℝ → ℝ), Measurable φ → (∀ v, 1 < v → ‖φ v‖ ≤ C) → ∀ t : ℝ,
      Integrable (fun u => exp (t * u) * φ (F u)) γ := by
    intro φ hφ hb t
    refine Integrable.mul_bdd (c := C) (integrable_exp t)
      (hφ.comp hF.mono.measurable).aestronglyMeasurable
      (Eventually.of_forall fun u => hb _ (hF.one_lt u))
  have hrA : ∀ (t : ℝ), (fun u => r (F u) * (exp (t * u) * P (F u)))
      = fun u => exp (t * u) * A (F u) := by
    intro t; funext u
    have h1 := hF.one_lt u
    rw [hr _ h1]
    have := (hPp _ h1).ne'
    field_simp
  have hPpos : ∀ t : ℝ, 0 < ∫ u, exp (t * u) * P (F u) ∂γ := fun t =>
    integral_pos_γ _ (fun u => mul_pos (exp_pos _) (hPp _ (hF.one_lt u))) (hI P hP hPb t)
  have key := mlr (fun u => exp (y * u) * P (F u)) (fun u => exp (z * u) * P (F u))
    (fun u => r (F u)) (hI P hP hPb y) (hI P hP hPb z)
    (by rw [hrA]; exact hI A hA hAb y) (by rw [hrA]; exact hI A hA hAb z)
    (fun a b hab => hrm _ _ (hF.one_lt a) (hF.mono hab))
    (fun a b hab => by
      have h1 : exp (y * b) * exp (z * a) ≤ exp (y * a) * exp (z * b) := by
        rw [← exp_add, ← exp_add, exp_le_exp]
        nlinarith [mul_nonneg (sub_nonneg.2 hyz) (sub_nonneg.2 hab)]
      have h2 : 0 ≤ P (F a) * P (F b) :=
        mul_nonneg (hPp _ (hF.one_lt a)).le (hPp _ (hF.one_lt b)).le
      have := mul_le_mul_of_nonneg_right h1 h2
      nlinarith [this])
  rw [hrA, hrA] at key
  rw [ask_eq α, ask_eq α, ask_eq α, ask_eq α, mul_div_mul_left _ _ (exp_pos _).ne',
    mul_div_mul_left _ _ (exp_pos _).ne', div_le_div_iff₀ (hPpos y) (hPpos z)]
  exact key

lemma book_mono (hα : 1 < α) {F : ℝ → ℝ} (hF : Adm α F) : Monotone (book α F) := by
  have hρ := one_lt_ρ hα
  intro y z hyz
  have hask : 0 < y → E (Ap α) F y / E (Pp α) F y ≤ E (Ap α) F z / E (Pp α) F z := by
    intro _
    refine ratio_mono hα (hF.reg hα) (Ap α) (Pp α) (fun v => ρ α * v) (meas_Ap α) (meas_Pp α) (ρ α)
      (fun v hv => (bounds hα hv).2.1) (fun v hv => (bounds hα hv).1.trans hρ.le)
      (fun v hv => Pp_pos (by linarith)) (fun v hv => ?_)
      (fun v w _ h => mul_le_mul_of_nonneg_left h (by linarith)) hyz
    rw [Ap_eq hα (by linarith), mul_div_assoc, div_self (Pp_pos (by linarith)).ne', mul_one]
  have hbid : E (Am α) F y / E (Pm α) F y ≤ E (Am α) F z / E (Pm α) F z :=
    ratio_mono hα (hF.reg hα) (Am α) (Pm α) (fun v => Am α v / Pm α v) (meas_Am α) (meas_Pm α) (ρ α)
      (fun v hv => (bounds hα hv).2.2.2) (fun v hv => (bounds hα hv).2.2.1.trans hρ.le)
      (fun v hv => Pm_pos hα hv) (fun _ _ => rfl) (fun v w hv h => Am_mono hα hv h) hyz
  unfold book
  rcases lt_trichotomy y 0 with hy | hy | hy
  · rw [if_neg (not_lt.2 hy.le), if_pos hy]
    rcases lt_trichotomy z 0 with hz | hz | hz
    · rw [if_neg (not_lt.2 hz.le), if_pos hz]; exact hbid
    · rw [hz, if_neg (lt_irrefl _), if_neg (lt_irrefl _)]; exact bid_le hα (hF.reg hα) y
    · rw [if_pos hz]; exact (bid_le hα (hF.reg hα) y).trans (ask_ge hα (hF.reg hα) z)
  · rw [hy, if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
    rcases eq_or_lt_of_le (hy ▸ hyz) with hz | hz
    · rw [← hz, if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
    · rw [if_pos hz]; exact ask_ge hα (hF.reg hα) z
  · rw [if_pos hy, if_pos (lt_of_lt_of_le hy hyz)]; exact hask hy

lemma book_int (hα : 1 < α) {F : ℝ → ℝ} (hF : Adm α F) (x : ℝ) :
    Integrable (fun w => book α F (x + w)) γ := by
  refine Integrable.mono' (g := fun w => ρ α + S α (x + w))
    ((integrable_const _).add (S_integrable hα x))
    (meas_F (book_mono hα hF) x).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (book_nonneg hα hF _)]
  exact book_le' hα hF _

lemma T_adm (hα : 1 < α) {F : ℝ → ℝ} (hF : Adm α F) : Adm α (T α F) := by
  have hρ := one_lt_ρ hα
  refine ⟨fun a b hab => ?_, fun x => ?_, fun x => ?_⟩
  · exact integral_mono (book_int hα hF a) (book_int hα hF b)
      fun w => book_mono hα hF (by linarith)
  · have hb : ∀ w, 1 + (Ioi (-x)).indicator (fun _ => ρ α - 1) w ≤ book α F (x + w) := by
      intro w
      by_cases hw : w ∈ Ioi (-x)
      · rw [indicator_of_mem hw]
        have hw' : -x < w := hw
        rw [book, if_pos (by linarith)]
        linarith [ask_ge hα (hF.reg hα) (x + w)]
      · rw [indicator_of_notMem hw, add_zero]
        unfold book
        split_ifs
        · linarith [ask_ge hα (hF.reg hα) (x + w)]
        · rw [le_div_iff₀ (EPm_pos hα (hF.reg hα) _), one_mul]
          refine integral_mono (int_comp hα (hF.reg hα) _).2.2.1 (int_comp hα (hF.reg hα) _).2.2.2 fun u => ?_
          exact Pm_le_Am hα (hF.one_lt hα _).le
        · linarith
    have h := integral_mono (μ := γ)
      ((integrable_const 1).add ((integrable_const _).indicator measurableSet_Ioi))
      (book_int hα hF x) hb
    rw [integral_add' (integrable_const 1) ((integrable_const _).indicator measurableSet_Ioi),
      integral_const, probReal_univ, one_smul, integral_indicator_const _ measurableSet_Ioi,
      smul_eq_mul, mul_comm] at h
    exact h
  · set k := 2 * ρ α * exp (-α * cc α ^ 2 / 2) with hk
    have hk0 : 0 ≤ k := mul_nonneg (by linarith) (exp_pos _).le
    have hb : ∀ w, book α F (x + w) ≤ ρ α + k * S α (x + w) := fun w => book_le hα hF _
    have h := integral_mono (book_int hα hF x)
      ((integrable_const (ρ α)).add ((S_integrable hα x).const_mul k)) hb
    rw [integral_add' (integrable_const _) ((S_integrable hα x).const_mul k), integral_const,
      probReal_univ, one_smul, integral_const_mul] at h
    refine h.trans ?_
    have h1 := S_integral hα x
    have h2 := mul_le_mul_of_nonneg_left h1 hk0
    have h3 : k * (exp (cc α ^ 2 / 2) + 1) ≤ 1 / 2 := by
      rw [← cc_small hα]
      have e1 : exp (-α * cc α ^ 2 / 2) * exp (cc α ^ 2 / 2)
          = exp (-(α - 1) * cc α ^ 2 / 2) := by
        rw [← exp_add]; congr 1; ring
      have e2 : exp (-α * cc α ^ 2 / 2) ≤ exp (-(α - 1) * cc α ^ 2 / 2) :=
        exp_le_exp.2 (by nlinarith [sq_nonneg (cc α)])
      calc k * (exp (cc α ^ 2 / 2) + 1)
          = 2 * ρ α * (exp (-α * cc α ^ 2 / 2) * exp (cc α ^ 2 / 2)
              + exp (-α * cc α ^ 2 / 2)) := by rw [hk]; ring
        _ ≤ 2 * ρ α * (exp (-(α - 1) * cc α ^ 2 / 2) + exp (-(α - 1) * cc α ^ 2 / 2)) := by
            rw [e1]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = _ := by ring
    have h4 := mul_le_mul_of_nonneg_right h3 (S_pos hα x).le
    have h5 := S_ge hα x
    nlinarith

/-! ## Continuity of the operator -/

lemma tendsto_E {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {F : ι → ℝ → ℝ}
    {φ : ℝ → ℝ} (hφm : Measurable φ) (C : ℝ) {y : ℝ} {g : ℝ → ℝ}
    (hF : ∀ᶠ i in l, Monotone (F i) ∧ ∀ w, ‖φ (F i (y + w))‖ ≤ C)
    (hlim : ∀ w, Tendsto (fun i => φ (F i (y + w))) l (𝓝 (g w))) :
    Tendsto (fun i => E φ (F i) y) l (𝓝 (∫ w, g w ∂γ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
    (integrable_const _) (Eventually.of_forall hlim)
  · exact hF.mono fun i hi => (hφm.comp (meas_F hi.1 y)).aestronglyMeasurable
  · exact hF.mono fun i hi => Eventually.of_forall hi.2

lemma cont_at (hα : 1 < α) {v : ℝ} (hv : 1 < v) :
    ContinuousAt (Pp α) v ∧ ContinuousAt (Ap α) v ∧
    ContinuousAt (Pm α) v ∧ ContinuousAt (Am α) v := by
  have h0 : v ≠ 0 := by linarith
  have h1 : ContinuousAt (fun u : ℝ => u ^ (-α)) v := continuousAt_rpow_const _ _ (Or.inl h0)
  have h2 : ContinuousAt (fun u : ℝ => u ^ (1 - α)) v := continuousAt_rpow_const _ _ (Or.inl h0)
  exact ⟨h1, continuousAt_const.mul h2, continuousAt_const.sub h1,
    continuousAt_const.sub (continuousAt_const.mul h2)⟩

lemma tendsto_book {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] (hα : 1 < α)
    {F : ι → ℝ → ℝ} {G : ℝ → ℝ} (hF : ∀ i, Adm α (F i)) (hG : Adm α G)
    (hlim : ∀ x, Tendsto (fun i => F i x) l (𝓝 (G x))) (y : ℝ) :
    Tendsto (fun i => book α (F i) y) l (𝓝 (book α G y)) := by
  have key : ∀ (φ : ℝ → ℝ) (C : ℝ), Measurable φ → (∀ v, 1 < v → ‖φ v‖ ≤ C) →
      (∀ v, 1 < v → ContinuousAt φ v) →
      Tendsto (fun i => E φ (F i) y) l (𝓝 (E φ G y)) := by
    intro φ C hm hb hc
    exact tendsto_E hm C
      (Eventually.of_forall fun i => ⟨(hF i).mono, fun w => hb _ ((hF i).one_lt hα _)⟩)
      fun w => (hc _ (hG.one_lt hα _)).tendsto.comp (hlim _)
  unfold book
  split_ifs
  · exact (key _ _ (meas_Ap α) (fun v hv => (bounds hα hv).2.1)
      (fun v hv => (cont_at hα hv).2.1)).div
      (key _ _ (meas_Pp α) (fun v hv => (bounds hα hv).1) (fun v hv => (cont_at hα hv).1))
      (EPp_pos hα (hG.reg hα) y).ne'
  · exact (key _ _ (meas_Am α) (fun v hv => (bounds hα hv).2.2.2)
      (fun v hv => (cont_at hα hv).2.2.2)).div
      (key _ _ (meas_Pm α) (fun v hv => (bounds hα hv).2.2.1)
        (fun v hv => (cont_at hα hv).2.2.1))
      (EPm_pos hα (hG.reg hα) y).ne'
  · exact tendsto_const_nhds

lemma tendsto_T {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] (hα : 1 < α)
    {F : ι → ℝ → ℝ} {G : ℝ → ℝ} (hF : ∀ i, Adm α (F i)) (hG : Adm α G)
    (hlim : ∀ x, Tendsto (fun i => F i x) l (𝓝 (G x))) (x : ℝ) :
    Tendsto (fun i => T α (F i) x) l (𝓝 (T α G x)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun w => ρ α + S α (x + w))
    (Eventually.of_forall fun i => (meas_F (book_mono hα (hF i)) x).aestronglyMeasurable)
    (Eventually.of_forall fun i => Eventually.of_forall fun w => ?_)
    ((integrable_const _).add (S_integrable hα x))
    (Eventually.of_forall fun w => tendsto_book hα hF hG hlim _)
  rw [Real.norm_of_nonneg (book_nonneg hα (hF i) _)]
  exact book_le' hα (hF i) _

/-! Modulus of continuity common to all `T α F`. -/

noncomputable def kern (x u : ℝ) : ℝ := exp (x * u - x ^ 2 / 2)

noncomputable def ω (α a b : ℝ) : ℝ := ∫ u, (ρ α + S α u) * |kern a u - kern b u| ∂γ

lemma kern_le {x M u : ℝ} (hx : |x| ≤ M) : kern x u ≤ exp (M * u) + exp (-M * u) := by
  have h1 : x * u - x ^ 2 / 2 ≤ |M * u| := by
    have : x * u ≤ |x| * |u| := by rw [← abs_mul]; exact le_abs_self _
    have h2 : |x| * |u| ≤ |M * u| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hx.trans (le_abs_self M)) (abs_nonneg _)
    nlinarith [sq_nonneg x]
  refine (exp_le_exp.2 h1).trans ?_
  rcases abs_cases (M * u) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; exact le_add_of_nonneg_right (exp_pos _).le
  · rw [h, neg_mul]; exact le_add_of_nonneg_left (exp_pos _).le

lemma S_exp_int (hα : 1 < α) (M : ℝ) : Integrable (fun u => (ρ α + S α u) * exp (M * u)) γ := by
  refine Integrable.mono' (g := fun u => ρ α * exp (M * u)
    + 2 * ρ α * (exp (M * u) + exp (cc α * max (0 + α * cc α) 0) * exp ((cc α + M) * u))) ?_ ?_ ?_
  · exact ((integrable_exp M).const_mul _).add
      (((integrable_exp M).add ((integrable_exp _).const_mul _)).const_mul _)
  · exact ((continuous_const.add (S_cont α)).mul (by fun_prop)).aestronglyMeasurable
  · refine Eventually.of_forall fun u => ?_
    have hρ := one_lt_ρ hα
    have h := S_le hα 0 u
    rw [zero_add u] at h
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith [S_pos hα u]) (exp_pos _).le), add_mul]
    refine add_le_add le_rfl ?_
    refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans (le_of_eq ?_)
    rw [add_mul (cc α), exp_add]; ring

lemma ω_int (hα : 1 < α) (a b : ℝ) :
    Integrable (fun u => (ρ α + S α u) * |kern a u - kern b u|) γ := by
  have h : ∀ x, Integrable (fun u => (ρ α + S α u) * kern x u) γ := by
    intro x
    refine ((S_exp_int hα x).mul_const (exp (-(x ^ 2 / 2)))).congr
      (Eventually.of_forall fun u => ?_)
    simp only [kern, sub_eq_add_neg, exp_add]; ring
  have hρ := one_lt_ρ hα
  refine ((h a).sub (h b)).abs.congr (Eventually.of_forall fun u => ?_)
  simp only [Pi.sub_apply]
  rw [← mul_sub, abs_mul, abs_of_pos (by linarith [S_pos hα u] : 0 < ρ α + S α u)]

lemma T_modulus (hα : 1 < α) {F : ℝ → ℝ} (hF : Adm α F) (a b : ℝ) :
    |T α F a - T α F b| ≤ ω α a b := by
  have hρ := one_lt_ρ hα
  have e : ∀ x, T α F x = ∫ u, kern x u * book α F u ∂γ := fun x => tilt (book α F) x
  have i : ∀ x, Integrable (fun u => kern x u * book α F u) γ := by
    intro x
    refine Integrable.mono' (g := fun u => (ρ α + S α u) * exp (x * u) * exp (-(x ^ 2 / 2)))
      ((S_exp_int hα x).mul_const _)
      (((by unfold kern; fun_prop : Continuous (kern x)).measurable.mul
        (book_mono hα hF).measurable).aestronglyMeasurable) (Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (show 0 ≤ kern x u from (exp_pos _).le)
      (book_nonneg hα hF _))]
    have h1 : kern x u = exp (x * u) * exp (-(x ^ 2 / 2)) := by
      rw [kern, sub_eq_add_neg, exp_add]
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left (book_le' hα hF u)
      (mul_pos (exp_pos (x * u)) (exp_pos (-(x ^ 2 / 2)))).le
    exact h2.trans (le_of_eq (by ring))
  rw [e, e, ← integral_sub (i a) (i b), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (ω_int hα a b) (Eventually.of_forall fun u => ?_))
  rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (book_nonneg hα hF u), mul_comm]
  exact mul_le_mul_of_nonneg_right (book_le' hα hF u) (abs_nonneg _)

lemma ω_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] (hα : 1 < α)
    {a b : ι → ℝ} {x : ℝ} (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 x)) :
    Tendsto (fun i => ω α (a i) (b i)) l (𝓝 0) := by
  have hρ := one_lt_ρ hα
  set M := |x| + 1 with hM
  have hbd : ∀ {c : ι → ℝ}, Tendsto c l (𝓝 x) → ∀ᶠ i in l, |c i| ≤ M := by
    intro c hc
    exact (hc.abs.eventually (gt_mem_nhds (lt_add_one |x|))).mono fun i h => h.le
  have h0 : (∫ _ : ℝ, (0:ℝ) ∂γ) = 0 := integral_zero _ _
  rw [← h0]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => (ρ α + S α u) * (2 * (exp (M * u) + exp (-M * u))))
    (Eventually.of_forall fun i => (ω_int hα _ _).aestronglyMeasurable) ?_ ?_
    (Eventually.of_forall fun u => ?_)
  · filter_upwards [hbd ha, hbd hb] with i h1 h2
    refine Eventually.of_forall fun u => ?_
    have hw : 0 ≤ ρ α + S α u := by linarith [S_pos hα u]
    rw [Real.norm_of_nonneg (mul_nonneg hw (abs_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ hw
    have k1 := kern_le (u := u) h1
    have k2 := kern_le (u := u) h2
    have p1 : 0 < kern (a i) u := exp_pos _
    have p2 : 0 < kern (b i) u := exp_pos _
    rw [abs_le]; constructor <;> linarith
  · refine (((S_exp_int hα M).add (S_exp_int hα (-M))).const_mul 2).congr
      (Eventually.of_forall fun u => ?_)
    simp only [Pi.add_apply]; ring
  · have hk : Continuous fun t => kern t u := by unfold kern; fun_prop
    have h := (((hk.tendsto x).comp ha).sub ((hk.tendsto x).comp hb)).abs.const_mul (ρ α + S α u)
    simpa using h

/-! ## The fixed point -/

/-- Nondecreasing interpolation of grid values on `[-n, n]` with mesh `1/n`. -/
noncomputable def node (n j : ℕ) : ℝ := -(n:ℝ) + j / n

noncomputable def ramp (n j : ℕ) (x : ℝ) : ℝ := max 0 (min 1 ((x - node n j) * n))

noncomputable def ext (n : ℕ) (v : Fin (2 * n ^ 2 + 1) → ℝ) (j : ℕ) : ℝ :=
  v ⟨min j (2 * n ^ 2), Nat.lt_succ_of_le (min_le_right _ _)⟩

noncomputable def interp (n : ℕ) (v : Fin (2 * n ^ 2 + 1) → ℝ) (x : ℝ) : ℝ :=
  ext n v 0 + ∑ j ∈ Finset.range (2 * n ^ 2), max (ext n v (j + 1) - ext n v j) 0 * ramp n j x

noncomputable def clip (α : ℝ) (n : ℕ) (v : Fin (2 * n ^ 2 + 1) → ℝ) (x : ℝ) : ℝ :=
  max (ell α x) (min (interp n v x) (S α x))

lemma clip_adm (hα : 1 < α) (n : ℕ) (v : Fin (2 * n ^ 2 + 1) → ℝ) : Adm α (clip α n v) := by
  have hi : Monotone (interp n v) := by
    intro a b hab
    refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
    refine max_le_max le_rfl (min_le_min le_rfl ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  refine ⟨fun a b hab => ?_, fun x => le_max_left _ _, fun x => ?_⟩
  · exact max_le_max (ell_mono hα hab) (min_le_min (hi hab) (S_mono hα hab))
  · exact max_le (ell_le_S hα x) (min_le_right _ _)

lemma clip_cont (α : ℝ) (n : ℕ) (x : ℝ) : Continuous fun v => clip α n v x := by
  unfold clip interp ext
  fun_prop

lemma interp_node {n : ℕ} (hn : 0 < n) (v : Fin (2 * n ^ 2 + 1) → ℝ) (hv : Monotone (ext n v))
    {i : ℕ} (hi : i ≤ 2 * n ^ 2) : interp n v (node n i) = ext n v i := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.2 hn
  have hr : ∀ j, ramp n j (node n i) = if j < i then 1 else 0 := by
    intro j
    have e : (node n i - node n j) * n = (i:ℝ) - j := by
      unfold node; field_simp; ring
    unfold ramp; rw [e]
    split_ifs with h
    · have : (j:ℝ) + 1 ≤ i := by exact_mod_cast h
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    · have : (i:ℝ) ≤ j := by exact_mod_cast not_lt.1 h
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  unfold interp
  have : ∑ j ∈ Finset.range (2 * n ^ 2), max (ext n v (j + 1) - ext n v j) 0 * ramp n j (node n i)
      = ∑ j ∈ Finset.range i, (ext n v (j + 1) - ext n v j) := by
    rw [← Finset.sum_subset (Finset.range_mono hi)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [hr, if_pos (Finset.mem_range.1 hj), mul_one,
        max_eq_left (sub_nonneg.2 (hv (Nat.le_succ j)))]
    · intro j _ hj
      rw [hr, if_neg (fun h => hj (Finset.mem_range.2 h)), mul_zero]
  rw [this, Finset.sum_range_sub]
  ring

lemma approx_fixed (hα : 1 < α) {n : ℕ} (hn : 0 < n) :
    ∃ v, ∀ i ≤ 2 * n ^ 2, clip α n v (node n i) = T α (clip α n v) (node n i) := by
  let G : (Fin (2 * n ^ 2 + 1) → ℝ) → (Fin (2 * n ^ 2 + 1) → ℝ) :=
    fun v i => T α (clip α n v) (node n i)
  have hG : Continuous G := by
    refine continuous_pi fun i => continuous_iff_continuousAt.2 fun v => ?_
    exact tendsto_T hα (fun w => clip_adm hα n w) (clip_adm hα n v)
      (fun x => (clip_cont α n x).tendsto v) _
  have hb : ∀ v i, |G v i| ≤ S α (node n (2 * n ^ 2)) := by
    intro v i
    have h := T_adm hα (clip_adm hα n v)
    have h1 : 0 ≤ G v i := (lt_trans one_pos (h.one_lt hα _)).le
    rw [abs_of_nonneg h1]
    refine (h.upper _).trans (S_mono hα ?_)
    have : (i:ℕ) ≤ 2 * n ^ 2 := Nat.le_of_lt_succ i.2
    unfold node
    have hc : ((i:ℕ):ℝ) ≤ ((2 * n ^ 2 : ℕ) : ℝ) := by exact_mod_cast this
    have := div_le_div_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) n)
    linarith
  obtain ⟨v, hv⟩ := Brouwer.of_bounded G hG _ hb
  refine ⟨v, fun i hi => ?_⟩
  have hT := T_adm hα (clip_adm hα n v)
  have hvi : ∀ j, ext n v j = T α (clip α n v) (node n (min j (2 * n ^ 2))) :=
    fun j => (congrFun hv _).symm
  have hmono : Monotone (ext n v) := by
    intro a b hab
    rw [hvi, hvi]
    refine hT.mono ?_
    unfold node
    have hc : ((min a (2 * n ^ 2) : ℕ) : ℝ) ≤ ((min b (2 * n ^ 2) : ℕ) : ℝ) := by
      exact_mod_cast min_le_min hab le_rfl
    have := div_le_div_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have h1 : interp n v (node n i) = T α (clip α n v) (node n i) := by
    rw [interp_node hn v hmono hi, hvi, min_eq_left hi]
  set F := clip α n v with hF
  rw [show F (node n i) = max (ell α (node n i)) (min (interp n v (node n i)) (S α (node n i)))
    from rfl, h1, min_eq_left (hT.upper _), max_eq_right (hT.lower _)]

theorem exists_fixed (hα : 1 < α) : ∃ F, Adm α F ∧ ∀ x, T α F x = F x := by
  have hex : ∀ m : ℕ, ∃ v : Fin (2 * (m+1) ^ 2 + 1) → ℝ, ∀ i ≤ 2 * (m+1) ^ 2,
      clip α (m+1) v (node (m+1) i) = T α (clip α (m+1) v) (node (m+1) i) :=
    fun m => approx_fixed hα m.succ_pos
  choose v hv using hex
  set F : ℕ → ℝ → ℝ := fun m => clip α (m+1) (v m) with hFdef
  have hF : ∀ m, Adm α (F m) := fun m => clip_adm hα _ _
  set H : ℕ → ℝ → ℝ := fun m => T α (F m) with hHdef
  have hH : ∀ m, Adm α (H m) := fun m => T_adm hα (hF m)
  -- subsequence converging at the rationals
  have hK : IsCompact (Set.pi univ fun q : ℚ => Icc (ell α q) (S α q)) :=
    isCompact_univ_pi fun q => isCompact_Icc
  obtain ⟨g, _, φ, hφ, hg⟩ := hK.tendsto_subseq (x := fun m (q : ℚ) => H m q)
    (fun m q _ => ⟨(hH m).lower _, (hH m).upper _⟩)
  have hgq : ∀ q : ℚ, Tendsto (fun k => H (φ k) q) atTop (𝓝 (g q)) := fun q =>
    (tendsto_pi_nhds.1 hg) q
  -- hence everywhere
  have hcau : ∀ x, CauchySeq fun k => H (φ k) x := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hq : ∃ q : ℚ, ω α x q < ε / 3 := by
      obtain ⟨u, hu⟩ : ∃ u : ℕ → ℚ, Tendsto (fun n => (u n : ℝ)) atTop (𝓝 x) := by
        obtain ⟨u, _, _, hu⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto
          (Rat.cast_mono (K := ℝ)) x
        exact ⟨u, hu⟩
      obtain ⟨n, hn⟩ := ((ω_tendsto hα tendsto_const_nhds hu).eventually
        (gt_mem_nhds (by linarith : (0:ℝ) < ε / 3))).exists
      exact ⟨u n, hn⟩
    obtain ⟨q, hq⟩ := hq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hgq q).cauchySeq (ε / 3) (by linarith)
    refine ⟨N, fun a ha b hb => ?_⟩
    have h1 := T_modulus hα (hF (φ a)) x q
    have h2 := T_modulus hα (hF (φ b)) x q
    have h3 := hN a ha b hb
    rw [Real.dist_eq] at h3 ⊢
    have h4 := abs_sub_le (H (φ a) x) (H (φ a) q) (H (φ b) x)
    have h5 := abs_sub_le (H (φ a) q) (H (φ b) q) (H (φ b) x)
    rw [abs_sub_comm (H (φ b) q) (H (φ b) x)] at h5
    simp only [hHdef] at h3 h4 h5 ⊢
    linarith
  choose G hG using fun x => cauchySeq_tendsto_of_complete (hcau x)
  have hGadm : Adm α G :=
    ⟨fun a b hab => le_of_tendsto_of_tendsto' (hG a) (hG b) fun k => (hH _).mono hab,
     fun x => ge_of_tendsto' (hG x) fun k => (hH _).lower _,
     fun x => le_of_tendsto' (hG x) fun k => (hH _).upper _⟩
  -- the interpolants have the same limit
  have hFG : ∀ x, Tendsto (fun k => F (φ k) x) atTop (𝓝 (G x)) := by
    intro x
    set n : ℕ → ℕ := fun k => φ k + 1 with hn
    have hnt : Tendsto (fun k => (n k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
    set i : ℕ → ℕ := fun k => ⌊(x + n k) * n k⌋₊ with hi
    set a : ℕ → ℝ := fun k => node (n k) (i k) with ha
    set b : ℕ → ℝ := fun k => node (n k) (i k + 1) with hb
    have hgood : ∀ᶠ k in atTop, a k ≤ x ∧ x ≤ b k ∧ i k + 1 ≤ 2 * (n k) ^ 2
        ∧ x - 1 / n k ≤ a k ∧ b k ≤ x + 1 / n k := by
      filter_upwards [hnt.eventually_ge_atTop (|x| + 1)] with k hk
      have hn0 : (0:ℝ) < n k := by
        have := abs_nonneg x; linarith
      have hx1 := neg_abs_le x
      have hx2 := le_abs_self x
      have hpos : 0 ≤ (x + n k) * n k := mul_nonneg (by linarith) hn0.le
      have f1 : (i k : ℝ) ≤ (x + n k) * n k := Nat.floor_le hpos
      have f2 : (x + n k) * n k < (i k : ℝ) + 1 := Nat.lt_floor_add_one _
      have d1 : (i k : ℝ) / n k ≤ x + n k := (div_le_iff₀ hn0).2 f1
      have d2 : x + n k ≤ ((i k : ℝ) + 1) / n k := (le_div_iff₀ hn0).2 f2.le
      have d3 : ((i k : ℝ) + 1) / n k = (i k : ℝ) / n k + 1 / n k := add_div _ _ _
      have e1 : a k = -(n k : ℝ) + (i k : ℝ) / n k := rfl
      have e2 : b k = -(n k : ℝ) + ((i k : ℝ) + 1) / n k := by
        simp only [hb, node]; push_cast; rfl
      refine ⟨by linarith, by linarith, ?_, by linarith, by linarith⟩
      have : (i k : ℝ) + 1 ≤ 2 * (n k : ℝ) ^ 2 := by
        have h1 : (x + n k) * n k ≤ (2 * n k - 1) * n k :=
          mul_le_mul_of_nonneg_right (by linarith) hn0.le
        have h2 : (1:ℝ) ≤ n k := by
          have := abs_nonneg x; linarith
        nlinarith
      exact_mod_cast this
    have h1n : Tendsto (fun k => 1 / (n k : ℝ)) atTop (𝓝 0) := by
      simp only [one_div]; exact hnt.inv_tendsto_atTop
    have hat : Tendsto a atTop (𝓝 x) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa using tendsto_const_nhds.sub h1n : Tendsto (fun k => x - 1 / (n k:ℝ)) atTop (𝓝 x))
        tendsto_const_nhds (hgood.mono fun k h => h.2.2.2.1) (hgood.mono fun k h => h.1)
    have hbt : Tendsto b atTop (𝓝 x) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add h1n : Tendsto (fun k => x + 1 / (n k:ℝ)) atTop (𝓝 x))
        (hgood.mono fun k h => h.2.1) (hgood.mono fun k h => h.2.2.2.2)
    have hdiff : Tendsto (fun k => F (φ k) x - H (φ k) x) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (ω_tendsto hα hbt hat)
      filter_upwards [hgood] with k ⟨h1, h2, h3, _, _⟩
      have ea : F (φ k) (a k) = H (φ k) (a k) := hv (φ k) (i k) (by simp only [hn] at h3; omega)
      have eb : F (φ k) (b k) = H (φ k) (b k) := hv (φ k) (i k + 1) h3
      have m1 := (hF (φ k)).mono h1
      have m2 := (hF (φ k)).mono h2
      have m3 := (hH (φ k)).mono h1
      have m4 := (hH (φ k)).mono h2
      have m5 := (le_abs_self _).trans (T_modulus hα (hF (φ k)) (b k) (a k))
      simp only [hHdef] at ea eb m3 m4 m5 ⊢
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have := hdiff.add (hG x)
    simpa using this
  refine ⟨G, hGadm, fun x => ?_⟩
  exact tendsto_nhds_unique (tendsto_T hα (fun k => hF (φ k)) hGadm hFG x) (hG x)

end OrderBook

end

section
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal

namespace OrderBook

variable {α : ℝ}

section Fixed

variable (hα : 1 < α) {F : ℝ → ℝ} (hF : Adm α F) (hfix : ∀ x, T α F x = F x)
include hα hF hfix

lemma F_cont : Continuous F := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h := ω_tendsto (l := 𝓝 x) (a := id) (b := fun _ => x) hα tendsto_id tendsto_const_nhds
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) h
  rw [Real.norm_eq_abs, ← hfix, ← hfix]
  exact T_modulus hα hF _ _

lemma F_strictMono : StrictMono F := by
  intro a b hab
  rw [← hfix a, ← hfix b]
  unfold T
  have hρ := one_lt_ρ hα
  have hm := book_mono hα hF
  have hd : Integrable (fun w => book α F (b + w) - book α F (a + w)) γ :=
    (book_int hα hF b).sub (book_int hα hF a)
  have h0 : ∀ w, 0 ≤ book α F (b + w) - book α F (a + w) := fun w =>
    sub_nonneg.2 (hm (by linarith))
  -- the book jumps from below `ρ` to above `ρ`, strictly somewhere
  have hlt : ∀ y < (0:ℝ), book α F y < ρ α := by
    intro y hy
    rw [book, if_neg (not_lt.2 hy.le), if_pos hy, div_lt_iff₀ (EPm_pos hα (hF.reg hα) y)]
    have hpt : ∀ w, 0 < ρ α * Pm α (F (y + w)) - Am α (F (y + w)) := by
      intro w
      have h1 := hF.one_lt hα (y + w)
      have h2 : F (y + w) ^ (-α) < F (y + w) ^ (1 - α) :=
        rpow_lt_rpow_of_exponent_lt h1 (by linarith)
      simp only [Am, Pm]
      nlinarith
    have i1 := (int_comp hα (hF.reg hα) y).2.2.1.const_mul (ρ α)
    have i2 := (int_comp hα (hF.reg hα) y).2.2.2
    have h := integral_pos_γ _ hpt (i1.sub i2)
    rw [integral_sub i1 i2, integral_const_mul] at h
    exact sub_pos.1 h
  have hpos : 0 < ∫ w, (book α F (b + w) - book α F (a + w)) ∂γ := by
    rw [integral_pos_iff_support_of_nonneg h0 hd]
    have hsub : Ioo (-b) (-a) ⊆ Function.support
        (fun w => book α F (b + w) - book α F (a + w)) := by
      intro w hw
      have h1 : 0 < b + w := by linarith [hw.1]
      have h2 : a + w < 0 := by linarith [hw.2]
      have h3 : ρ α ≤ book α F (b + w) := by
        rw [book, if_pos h1]; exact ask_ge hα (hF.reg hα) _
      exact (sub_pos.2 (lt_of_lt_of_le (hlt _ h2) h3)).ne'
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    exact (ENNReal.toReal_pos_iff.1
      (gamma_pos isOpen_Ioo (nonempty_Ioo.2 (by linarith)))).1
  rw [integral_sub (book_int hα hF b) (book_int hα hF a)] at hpos
  linarith

/-- Limits of `T α F` are limits of the order book. -/
lemma T_lim {l : Filter ℝ} [l.IsCountablyGenerated] {c C : ℝ}
    (hb : ∀ w, Tendsto (fun x => book α F (x + w)) l (𝓝 c))
    (g : ℝ → ℝ) (hg : Integrable g γ)
    (hC : ∀ᶠ x in l, ∀ w, book α F (x + w) ≤ g w) (hC' : C = c) :
    Tendsto F l (𝓝 C) := by
  have h : Tendsto (T α F) l (𝓝 (∫ _ : ℝ, c ∂γ)) := by
    refine tendsto_integral_filter_of_dominated_convergence g
      (Eventually.of_forall fun x => (meas_F (book_mono hα hF) x).aestronglyMeasurable)
      (hC.mono fun x hx => Eventually.of_forall fun w => ?_) hg (Eventually.of_forall hb)
    rw [Real.norm_of_nonneg (book_nonneg hα hF _)]
    exact hx w
  rw [integral_const, probReal_univ, one_smul] at h
  rw [hC']
  exact h.congr hfix

lemma F_atBot : Tendsto F atBot (𝓝 1) := by
  have hbdd : BddBelow (range F) := ⟨1, by
    rintro _ ⟨x, rfl⟩; exact (hF.one_lt hα x).le⟩
  set l := ⨅ x, F x with hl
  have hFl : Tendsto F atBot (𝓝 l) := tendsto_atBot_ciInf hF.mono hbdd
  have hl1 : 1 ≤ l := le_ciInf fun x => (hF.one_lt hα x).le
  rcases eq_or_lt_of_le hl1 with h | h
  · rwa [← h] at hFl
  exfalso
  have hFge : ∀ x, l ≤ F x := fun x => ciInf_le hbdd x
  have hFw : ∀ w : ℝ, Tendsto (fun y => F (y + w)) atBot (𝓝 l) := fun w =>
    hFl.comp (tendsto_atBot_add_const_right _ w tendsto_id)
  have hb : Tendsto (book α F) atBot (𝓝 (Am α l / Pm α l)) := by
    have key : ∀ (φ : ℝ → ℝ), Measurable φ → (∀ v, 1 < v → ‖φ v‖ ≤ ρ α) → ContinuousAt φ l →
        Tendsto (fun y => E φ F y) atBot (𝓝 (φ l)) := by
      intro φ hm hbd hc
      have : Tendsto (fun y => E φ F y) atBot (𝓝 (∫ _ : ℝ, φ l ∂γ)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun _ => ρ α)
          (Eventually.of_forall fun y => (hm.comp (meas_F hF.mono y)).aestronglyMeasurable)
          (Eventually.of_forall fun y => Eventually.of_forall fun w => hbd _ (hF.one_lt hα _))
          (integrable_const _) (Eventually.of_forall fun w => hc.tendsto.comp (hFw w))
      rwa [integral_const, probReal_univ, one_smul] at this
    have h1 := key (Am α) (meas_Am α) (fun v hv => (bounds hα hv).2.2.2) (cont_at hα h).2.2.2
    have h2 := key (Pm α) (meas_Pm α)
      (fun v hv => (bounds hα hv).2.2.1.trans (one_lt_ρ hα).le) (cont_at hα h).2.2.1
    refine (h1.div h2 (Pm_pos hα h).ne').congr' ?_
    filter_upwards [eventually_lt_atBot (0:ℝ)] with y hy
    simp only [Pi.div_apply, book, if_neg (not_lt.2 hy.le), if_pos hy]
  have hT : Tendsto F atBot (𝓝 (Am α l / Pm α l)) := by
    refine T_lim hα hF hfix (c := Am α l / Pm α l) (fun w => ?_)
      (fun w => ρ α + S α (0 + w)) ((integrable_const _).add (S_integrable hα 0)) ?_ rfl
    · exact hb.comp (tendsto_atBot_add_const_right _ w tendsto_id)
    · filter_upwards [eventually_le_atBot (0:ℝ)] with x hx w
      exact (book_le' hα hF _).trans (add_le_add le_rfl (S_mono hα (by linarith)))
  have h1 := tendsto_nhds_unique hFl hT
  have h2 : Am α l / Pm α l < l := by
    rw [div_lt_iff₀ (Pm_pos hα h)]
    exact Am_lt hα h
  linarith

lemma F_atTop : Tendsto F atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone' hF.mono fun hbdd => ?_
  set l := ⨆ x, F x with hl
  have hFl : Tendsto F atTop (𝓝 l) := tendsto_atTop_ciSup hF.mono hbdd
  have hFle : ∀ x, F x ≤ l := fun x => le_ciSup hbdd x
  have h : 1 < l := lt_of_lt_of_le (hF.one_lt hα 0) (hFle 0)
  have hFw : ∀ w : ℝ, Tendsto (fun y => F (y + w)) atTop (𝓝 l) := fun w =>
    hFl.comp (tendsto_atTop_add_const_right _ w tendsto_id)
  have hb : Tendsto (book α F) atTop (𝓝 (Ap α l / Pp α l)) := by
    have key : ∀ (φ : ℝ → ℝ), Measurable φ → (∀ v, 1 < v → ‖φ v‖ ≤ ρ α) → ContinuousAt φ l →
        Tendsto (fun y => E φ F y) atTop (𝓝 (φ l)) := by
      intro φ hm hbd hc
      have : Tendsto (fun y => E φ F y) atTop (𝓝 (∫ _ : ℝ, φ l ∂γ)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun _ => ρ α)
          (Eventually.of_forall fun y => (hm.comp (meas_F hF.mono y)).aestronglyMeasurable)
          (Eventually.of_forall fun y => Eventually.of_forall fun w => hbd _ (hF.one_lt hα _))
          (integrable_const _) (Eventually.of_forall fun w => hc.tendsto.comp (hFw w))
      rwa [integral_const, probReal_univ, one_smul] at this
    have h1 := key (Ap α) (meas_Ap α) (fun v hv => (bounds hα hv).2.1) (cont_at hα h).2.1
    have h2 := key (Pp α) (meas_Pp α)
      (fun v hv => (bounds hα hv).1.trans (one_lt_ρ hα).le) (cont_at hα h).1
    refine (h1.div h2 (Pp_pos (by linarith)).ne').congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    simp only [Pi.div_apply, book, if_pos hy]
  have e : Ap α l / Pp α l = ρ α * l := by
    rw [Ap_eq hα (by linarith), mul_div_assoc, div_self (Pp_pos (by linarith)).ne', mul_one]
  have hT : Tendsto F atTop (𝓝 (Ap α l / Pp α l)) := by
    refine T_lim hα hF hfix (c := Ap α l / Pp α l) (fun w => ?_)
      (fun _ => Ap α l / Pp α l) (integrable_const _) (Eventually.of_forall fun x w => ?_) rfl
    · exact hb.comp (tendsto_atTop_add_const_right _ w tendsto_id)
    · exact (book_mono hα hF).ge_of_tendsto hb _
  have h1 := tendsto_nhds_unique hFl hT
  rw [e] at h1
  have := one_lt_ρ hα
  nlinarith

/-- Every value `v > 1` has exactly one optimal order. -/
lemma F_surj {v : ℝ} (hv : 1 < v) : ∃ x, F x = v := by
  obtain ⟨a, ha⟩ := ((F_atBot hα hF hfix).eventually (gt_mem_nhds hv)).exists
  obtain ⟨b, hb⟩ := ((F_atTop hα hF hfix).eventually_ge_atTop v).exists
  exact mem_range_of_exists_le_of_exists_ge (F_cont hα hF hfix) ⟨a, ha.le⟩ ⟨b, hb⟩

/-- A fixed point gives an equilibrium with one insider and standard noise. -/
theorem equilibrium_of_fixed :
    ∃ x : ℝ → ℝ, IsEquilibrium (μP α) γ 1 (book α F) x ∧ ∀ v, 1 < v → F (x v) = v := by
  classical
  have := prob hα
  have := noAtoms_μ α
  have hsm := F_strictMono hα hF hfix
  let f : ℝ → Ioi (1:ℝ) := fun x => ⟨F x, hF.one_lt hα x⟩
  have hf : StrictMono f := fun a b h => hsm h
  have hfs : Function.Surjective f := fun ⟨v, hv⟩ => by
    obtain ⟨x, hx⟩ := F_surj hα hF hfix hv
    exact ⟨x, Subtype.ext hx⟩
  let e : ℝ ≃o Ioi (1:ℝ) := hf.orderIsoOfSurjective f hfs
  let x : ℝ → ℝ := fun v => if h : v ∈ Ioi (1:ℝ) then e.symm ⟨v, h⟩ else 0
  have hFx : ∀ v, 1 < v → F (x v) = v := by
    intro v hv
    simp only [x, dif_pos (mem_Ioi.2 hv)]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)
  have hxm : Measurable x :=
    Measurable.dite (s := Ioi (1:ℝ)) e.symm.toHomeomorph.continuous.measurable
      measurable_const measurableSet_Ioi
  have hbm := book_mono hα hF
  -- integrability of the book along translates and intervals
  have hbi : ∀ z, Integrable (fun w => book α F (z + w)) γ := book_int hα hF
  have hprod : ∀ t : ℝ, Integrable (fun p : ℝ × ℝ => book α F (p.1 + p.2))
      (γ.prod (volume.restrict (uIoc 0 t))) := by
    intro t
    have : IsFiniteMeasure (volume.restrict (uIoc (0:ℝ) t)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    refine Integrable.mono' (g := fun p : ℝ × ℝ => ρ α + S α (|t| + p.1)) ?_
      (hbm.measurable.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable ?_
    · have h := (((integrable_const (ρ α)).add (S_integrable hα |t|)) :
        Integrable (fun w => ρ α + S α (|t| + w)) γ).mul_prod
          (integrable_const (1:ℝ) (μ := volume.restrict (uIoc (0:ℝ) t)))
      simpa only [Pi.add_apply, mul_one] using h
    · have hm : ∀ᵐ p ∂(γ.prod (volume.restrict (uIoc 0 t))), p.2 ∈ uIoc 0 t :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_uIoc)
      refine hm.mono fun p hp => ?_
      rw [Real.norm_of_nonneg (book_nonneg hα hF _)]
      have h1 : p.2 ≤ |t| := hp.2.trans (max_le (abs_nonneg _) (le_abs_self _))
      exact (book_le' hα hF _).trans (add_le_add le_rfl (S_mono hα (by linarith)))
  have hswap : ∀ t, cost γ (book α F) t = ∫ y in (0:ℝ)..t, F y := by
    intro t
    have : IsFiniteMeasure (volume.restrict (uIoc (0:ℝ) t)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    unfold cost
    rw [← intervalIntegral_integral_swap (f := fun y z => book α F (z + y))]
    · refine intervalIntegral.integral_congr fun y _ => ?_
      rw [← hfix y]; unfold T
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [add_comm]
    · exact (hprod t).swap
  have hFi : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b =>
    hF.mono.intervalIntegrable
  refine ⟨x, ?_, hFx⟩
  have hae : ∀ᵐ p ∂((μP α).prod γ), 1 < p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_one_lt (by linarith))
  refine
    { monotone := hbm
      nonconstant := ?_
      measurable_order := hxm
      integrable_cost := ?_
      ask := ?_
      bid := ?_
      optimal := ?_ }
  · refine ⟨-1, 1, fun h => ?_⟩
    have h1 : ρ α ≤ book α F 1 := by
      rw [book, if_pos one_pos]; exact ask_ge hα (hF.reg hα) _
    have h2 : book α F (-1) < ρ α := by
      have := F_strictMono hα hF hfix
      rw [book, if_neg (by norm_num), if_pos (by norm_num), div_lt_iff₀ (EPm_pos hα (hF.reg hα) _)]
      have hpt : ∀ w, 0 < ρ α * Pm α (F (-1 + w)) - Am α (F (-1 + w)) := by
        intro w
        have h1 := hF.one_lt hα (-1 + w)
        have h2 : F (-1 + w) ^ (-α) < F (-1 + w) ^ (1 - α) :=
          rpow_lt_rpow_of_exponent_lt h1 (by linarith)
        have := one_lt_ρ hα
        simp only [Am, Pm]
        nlinarith
      have i1 := (int_comp hα (hF.reg hα) (-1)).2.2.1.const_mul (ρ α)
      have i2 := (int_comp hα (hF.reg hα) (-1)).2.2.2
      have h := integral_pos_γ _ hpt (i1.sub i2)
      rw [integral_sub i1 i2, integral_const_mul] at h
      exact sub_pos.1 h
    linarith
  · intro t
    have h := (hprod t).integral_prod_left
    refine (h.const_mul (if 0 ≤ t then 1 else -1)).congr (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, smul_eq_mul]
  · intro y hy
    have hs : MeasurableSet {p : ℝ × ℝ | y ≤ ((1:ℕ):ℝ) * x p.1 + p.2} :=
      measurableSet_le measurable_const
        (((hxm.comp measurable_fst).const_mul _).add measurable_snd)
    have h' : ∀ G : ℝ → ℝ, (∫ z, G (F (y - z)) ∂γ) = E G F y := by
      intro G
      unfold E
      rw [← integral_neg_γ (fun z => G (F (y + z)))]
      simp only [← sub_eq_add_neg]
    have hA : ∀ z, ∫ u in Ici (F (y - z)), u ∂(μP α) = Ap α (F (y - z)) := by
      intro z
      rw [integral_Ici_eq_integral_Ioi, tail_Ioi hα (hF.one_lt hα _).le]; rfl
    have hP : ∀ z, (μP α).real (Ici (F (y - z))) = Pp α (F (y - z)) := by
      intro z
      rw [measureReal_congr Ioi_ae_eq_Ici.symm, mass_Ioi hα (hF.one_lt hα _).le]; rfl
    have key : (∫ p in {p : ℝ × ℝ | y ≤ ((1:ℕ):ℝ) * x p.1 + p.2}, p.1 ∂((μP α).prod γ)
          = E (Ap α) F y) ∧
        ((μP α).prod γ).real {p : ℝ × ℝ | y ≤ ((1:ℕ):ℝ) * x p.1 + p.2} = E (Pp α) F y := by
      have hsec : ∀ (g : ℝ → ℝ), Integrable g (μP α) →
          ∫ p in {p : ℝ × ℝ | y ≤ ((1:ℕ):ℝ) * x p.1 + p.2}, g p.1 ∂((μP α).prod γ)
            = ∫ z, ∫ u in Ici (F (y - z)), g u ∂(μP α) ∂γ := by
        intro g hg
        rw [← integral_indicator hs, integral_prod_symm _ ((hg.comp_fst γ).indicator hs)]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [← integral_indicator measurableSet_Ici]
        refine integral_congr_ae ((ae_one_lt (α := α) (by linarith)).mono fun v hv => ?_)
        have hiff : (v, z) ∈ {p : ℝ × ℝ | y ≤ ((1:ℕ):ℝ) * x p.1 + p.2}
            ↔ v ∈ Ici (F (y - z)) := by
          simp only [mem_ofPred_eq, Nat.cast_one, one_mul, mem_Ici]
          conv_rhs => rw [← hFx v hv]
          rw [hsm.le_iff_le, sub_le_iff_le_add]
        by_cases h : (v, z) ∈ {p : ℝ × ℝ | y ≤ ((1:ℕ):ℝ) * x p.1 + p.2}
        · simp only [indicator_of_mem h, indicator_of_mem (hiff.1 h)]
        · simp only [indicator_of_notMem h, indicator_of_notMem (mt hiff.2 h)]
      constructor
      · rw [hsec _ (integrable_id hα)]
        simp only [hA]; exact h' _
      · have h := hsec (fun _ => (1:ℝ)) (integrable_const _)
        simp only [setIntegral_const, smul_eq_mul, mul_one, hP] at h
        rw [h]; exact h' _
    rw [key.1, key.2, book, if_pos hy]
  · intro y hy
    have hs : MeasurableSet {p : ℝ × ℝ | ((1:ℕ):ℝ) * x p.1 + p.2 ≤ y} :=
      measurableSet_le (((hxm.comp measurable_fst).const_mul _).add measurable_snd)
        measurable_const
    have h' : ∀ G : ℝ → ℝ, (∫ z, G (F (y - z)) ∂γ) = E G F y := by
      intro G
      unfold E
      rw [← integral_neg_γ (fun z => G (F (y + z)))]
      simp only [← sub_eq_add_neg]
    have hsec : ∀ (g : ℝ → ℝ), Integrable g (μP α) →
        ∫ p in {p : ℝ × ℝ | ((1:ℕ):ℝ) * x p.1 + p.2 ≤ y}, g p.1 ∂((μP α).prod γ)
          = ∫ z, ∫ u in Iic (F (y - z)), g u ∂(μP α) ∂γ := by
      intro g hg
      rw [← integral_indicator hs, integral_prod_symm _ ((hg.comp_fst γ).indicator hs)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [← integral_indicator measurableSet_Iic]
      refine integral_congr_ae ((ae_one_lt (α := α) (by linarith)).mono fun v hv => ?_)
      have hiff : (v, z) ∈ {p : ℝ × ℝ | ((1:ℕ):ℝ) * x p.1 + p.2 ≤ y}
          ↔ v ∈ Iic (F (y - z)) := by
        simp only [mem_ofPred_eq, Nat.cast_one, one_mul, mem_Iic]
        conv_rhs => rw [← hFx v hv]
        rw [hsm.le_iff_le, le_sub_iff_add_le]
      by_cases h : (v, z) ∈ {p : ℝ × ℝ | ((1:ℕ):ℝ) * x p.1 + p.2 ≤ y}
      · simp only [indicator_of_mem h, indicator_of_mem (hiff.1 h)]
      · simp only [indicator_of_notMem h, indicator_of_notMem (mt hiff.2 h)]
    have h1 := hsec _ (integrable_id hα)
    simp only [tail_Iic hα (hF.one_lt hα _).le] at h1
    have h2 := hsec (fun _ => (1:ℝ)) (integrable_const _)
    simp only [setIntegral_const, smul_eq_mul, mul_one,
      mass_Iic hα (hF.one_lt hα _).le] at h2
    rw [h1, h2, h', h', book, if_neg (not_lt.2 hy.le), if_pos hy]
  · refine (ae_one_lt (α := α) (by linarith)).mono fun v hv d => ?_
    have hp : ∀ x0 t, profit γ (book α F) v ((((1:ℕ):ℝ) - 1) * x0) t
        = v * t - ∫ y in (0:ℝ)..t, F y := by
      intro x0 t
      simp only [profit, Nat.cast_one, sub_self, zero_mul, zero_add, hswap]
      split_ifs with h
      · simp [h]
      · rw [div_self h, one_mul]
    rw [hp, hp]
    have hxv := hFx v hv
    have h1 : ∫ y in (0:ℝ)..d, F y = (∫ y in (0:ℝ)..x v, F y) + ∫ y in x v..d, F y :=
      (intervalIntegral.integral_add_adjacent_intervals (hFi _ _) (hFi _ _)).symm
    have h2 : v * (d - x v) ≤ ∫ y in x v..d, F y := by
      have hc : ∀ a b : ℝ, ∫ _ in a..b, v = (b - a) * v := fun a b => by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rcases le_total (x v) d with h | h
      · have := intervalIntegral.integral_mono_on (μ := volume) h intervalIntegrable_const
          (hFi _ _) (fun y hy => show v ≤ F y from hxv ▸ hF.mono hy.1)
        rw [hc] at this; linarith
      · have := intervalIntegral.integral_mono_on (μ := volume) h (hFi _ _)
          intervalIntegrable_const (fun y hy => show F y ≤ v from hxv ▸ hF.mono hy.2)
        rw [hc] at this
        rw [intervalIntegral.integral_symm]; linarith
    rw [h1]; nlinarith

end Fixed

end OrderBook

end

section
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal

namespace OrderBook

variable {α : ℝ}

/-! ## No equilibrium with competition when the tail is very heavy -/

lemma prob_lower : 0.156 ≤ γ.real (Iio (-1)) := by
  have : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
  have h1 : γ.real (Icc (-1) 0) ≤ (√(2 * π))⁻¹ * (1 - 1 / 6 + 1 / 40) := by
    have e : γ.real (Icc (-1) 0) = ∫ u in (-1:ℝ)..0, gaussianPDFReal 0 1 u := by
      rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
        ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _),
        integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num)]
    have hpoly : ∫ u in (-1:ℝ)..0, (1 - u ^ 2 / 2 + u ^ 4 / 8) = 1 - 1 / 6 + 1 / 40 := by
      rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
        intervalIntegral.integral_div, intervalIntegral.integral_div, integral_pow, integral_pow,
        intervalIntegral.integral_const]
      · norm_num
      all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
    rw [e, ← hpoly, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (Continuous.intervalIntegrable (by unfold gaussianPDFReal; fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu => ?_
    have hexp : exp (-(u ^ 2 / 2)) ≤ 1 - u ^ 2 / 2 + u ^ 4 / 8 := by
      have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
      have ht : |-(u ^ 2 / 2)| ≤ 1 := by
        rw [abs_neg, abs_of_nonneg (by positivity)]; linarith
      have h := Real.exp_bound ht (n := 4) (by norm_num)
      rw [abs_le] at h
      have h2 := h.2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg] at h2
      rw [abs_of_nonneg (show (0:ℝ) ≤ u ^ 2 / 2 by positivity)] at h2
      norm_num [Nat.factorial] at h2
      have h6 : u ^ 8 ≤ u ^ 6 := by
        have := mul_le_mul_of_nonneg_left hu2 (show 0 ≤ u ^ 6 by positivity)
        nlinarith
      have h7 : 0 ≤ u ^ 6 := by positivity
      nlinarith
    have : gaussianPDFReal 0 1 u = (√(2 * π))⁻¹ * exp (-(u ^ 2 / 2)) := by
      simp [gaussianPDFReal, neg_div]
    rw [this]
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have h2 : (√(2 * π))⁻¹ ≤ 0.39895 := by
    have h3 : (2.5066:ℝ) ≤ √(2 * π) := by
      refine le_sqrt_of_sq_le ?_
      nlinarith [pi_gt_d6]
    refine (inv_anti₀ (by norm_num) h3).trans (by norm_num)
  have h4 : γ.real (Iic 0) = 1 / 2 := by
    have h := measureReal_add_measureReal_compl (μ := γ) (measurableSet_Iic (a := (0:ℝ)))
    rw [compl_Iic, probReal_univ, gamma_Ioi_zero] at h
    linarith
  have h5 : γ.real (Iio (-1)) + γ.real (Icc (-1) 0) = γ.real (Iic 0) := by
    rw [← measureReal_union _ measurableSet_Icc]
    · congr 1
      exact Iio_union_Icc_eq_Iic (by norm_num)
    · exact Set.disjoint_left.2 fun a (ha : a < -1) hb => not_le.2 ha hb.1
  nlinarith

lemma sq_moment : Integrable (fun w : ℝ => 1 + w ^ 2) γ ∧ ∫ w, (1 + w ^ 2) ∂γ = 2 := by
  have h2 : MemLp (id : ℝ → ℝ) 2 γ := memLp_id_gaussianReal 2
  have hi : Integrable (fun w : ℝ => w ^ 2) γ := h2.integrable_sq
  have hv : ∫ w : ℝ, w ^ 2 ∂γ = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_of_integral_eq_zero aemeasurable_id (by simpa using integral_id_gaussianReal)] at h
    simpa using h
  refine ⟨(integrable_const 1).add hi, ?_⟩
  rw [integral_add (integrable_const 1) hi, hv, integral_const, probReal_univ, one_smul]
  norm_num

noncomputable def KK (α : ℝ) : ℝ :=
  ρ α * (1 / 2 + √(2 * π * α / (α - 1)) * exp (2 / (α * (α - 1)) + 2 / α))

lemma half_le_KK (hα : 1 < α) : 1 / 2 ≤ KK α := by
  have hρ := one_lt_ρ hα
  have h : 0 ≤ √(2 * π * α / (α - 1)) * exp (2 / (α * (α - 1)) + 2 / α) :=
    mul_nonneg (sqrt_nonneg _) (exp_pos _).le
  unfold KK; nlinarith

lemma two_KK_rpow (hα : 1 < α) (h2 : α ≤ 1.0002) : (2 * KK α) ^ (α - 1) ≤ 7.47 := by
  set δ := α - 1 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδ1 : δ ≤ 0.0002 := by rw [hδ]; norm_num at h2 ⊢; linarith
  have hα0 : 0 < α := by linarith
  have hK0 : 0 < 2 * KK α := by linarith [half_le_KK hα]
  set R := √(2 * π * α / δ) with hR
  set M := exp (2 / (α * δ) + 2 / α) with hM
  have hR1 : 1 ≤ R := by
    rw [hR, one_le_sqrt, le_div_iff₀ hδ0]
    nlinarith [pi_gt_three]
  have hM1 : 1 ≤ M := one_le_exp (by positivity)
  have hb : 2 * KK α ≤ 8 * δ⁻¹ * δ⁻¹ * M := by
    have e : 2 * KK α = α / δ * (1 + 2 * (R * M)) := by
      rw [KK, ρ, ← hδ]; ring
    have h1 : 1 + 2 * (R * M) ≤ 3 * R * M := by nlinarith [mul_le_mul hR1 hM1 zero_le_one (by linarith)]
    have h3 : 3 * α * R ≤ 8 * δ⁻¹ := by
      have hRb : R ≤ 2.6 * δ⁻¹ := by
        rw [hR, sqrt_le_left (by positivity), mul_pow, inv_pow, ← div_eq_mul_inv,
          div_le_div_iff₀ hδ0 (by positivity)]
        have hπ := pi_lt_d2
        have : 2 * π * α ≤ 6.31 := by norm_num at h2 ⊢; nlinarith
        have h4 : 2 * π * α * δ ^ 2 ≤ 6.31 * δ * δ := by nlinarith [mul_pos hδ0 hδ0]
        nlinarith [mul_le_mul_of_nonneg_left hδ1 hδ0.le]
      have : 3 * α ≤ 3.001 := by norm_num at h2 ⊢; linarith
      have hi : 0 < δ⁻¹ := inv_pos.2 hδ0
      nlinarith [mul_le_mul this hRb (by linarith) (by norm_num)]
    rw [e, div_eq_mul_inv]
    have hi : 0 < δ⁻¹ := inv_pos.2 hδ0
    calc α * δ⁻¹ * (1 + 2 * (R * M)) ≤ α * δ⁻¹ * (3 * R * M) :=
          mul_le_mul_of_nonneg_left h1 (mul_pos hα0 hi).le
      _ = (3 * α * R) * δ⁻¹ * M := by ring
      _ ≤ (8 * δ⁻¹) * δ⁻¹ * M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hi.le) (by positivity)
  have hlog : log (2 * KK α) * δ ≤ 2.01 := by
    have h1 := log_le_log hK0 hb
    have hi : δ⁻¹ ≠ 0 := (inv_pos.2 hδ0).ne'
    rw [log_mul (mul_ne_zero (mul_ne_zero (by norm_num) hi) hi) (by positivity),
      log_mul (mul_ne_zero (by norm_num) hi) hi, log_mul (by norm_num) hi, log_inv, hM,
      log_exp] at h1
    have h8 : log 8 ≤ 3 := by
      rw [log_le_iff_le_exp (by norm_num),
        show (3:ℝ) = (3:ℕ) * (1:ℝ) by norm_num, exp_nat_mul]
      have := exp_one_gt_d9
      have h27 : (2:ℝ) ^ 3 ≤ exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      norm_num at h27 ⊢; linarith
    have h5000 : log 5000 ≤ 9 := by
      rw [log_le_iff_le_exp (by norm_num),
        show (9:ℝ) = (9:ℕ) * (1:ℝ) by norm_num, exp_nat_mul]
      have := exp_one_gt_d9
      have h27 : (2.718:ℝ) ^ 9 ≤ exp 1 ^ 9 :=
        pow_le_pow_left₀ (by norm_num) (by norm_num at this ⊢; linarith) 9
      refine le_trans ?_ h27
      norm_num
    -- `-δ log δ` is small
    have hld : -log δ * δ ≤ 9 * 0.0002 := by
      have h := log_le_sub_one_of_pos (x := 1 / (5000 * δ)) (by positivity)
      rw [one_div, log_inv, log_mul (by norm_num) hδ0.ne'] at h
      have h' := mul_le_mul_of_nonneg_right h hδ0.le
      have e : ((5000 * δ)⁻¹ - 1) * δ = 1 / 5000 - δ := by field_simp
      rw [e] at h'
      nlinarith [mul_le_mul_of_nonneg_right h5000 hδ0.le]
    have h9 := mul_le_mul_of_nonneg_right h1 hδ0.le
    have e : (log 8 + -log δ + -log δ + (2 / (α * δ) + 2 / α)) * δ
        = log 8 * δ + 2 * (-log δ * δ) + 2 * (1 + δ) / α := by
      field_simp; ring
    have e2 : 2 * (1 + δ) / α = 2 := by
      rw [hδ, show (1:ℝ) + (α - 1) = α by ring]; field_simp
    rw [e, e2] at h9
    nlinarith [mul_le_mul_of_nonneg_right h8 hδ0.le]
  rw [rpow_def_of_pos hK0]
  refine (exp_le_exp.2 hlog).trans ?_
  rw [show (2.01:ℝ) = (2:ℕ) * (1:ℝ) + 0.01 by norm_num, exp_add, exp_nat_mul]
  have h1 := exp_one_lt_d9
  have h2' : exp 0.01 ≤ 1 / (1 - 0.01) :=
    exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  have h3 : exp 1 ^ 2 ≤ 2.7182818286 ^ 2 := pow_le_pow_left₀ (exp_pos _).le h1.le 2
  refine (mul_le_mul h3 h2' (exp_pos _).le (by positivity)).trans ?_
  norm_num

lemma jensen (hα : 1 < α) {F : ℝ → ℝ} (hF : Reg F) (y : ℝ) :
    E (Ap α) F y / E (Pp α) F y ≤ ρ α * (E (Pp α) F y) ^ (-(1 / α)) := by
  have hρ := one_lt_ρ hα
  have hα0 : (0:ℝ) < α := by linarith
  set m := E (Pp α) F y with hm
  have hm0 : 0 < m := EPp_pos hα hF y
  have hJ : E (Ap α) F y ≤ ρ α * m ^ ((α - 1) / α) := by
    have hr0 : (0:ℝ) ≤ (α - 1) / α := div_nonneg (by linarith) hα0.le
    have hr1 : (α - 1) / α ≤ 1 := by rw [div_le_one hα0]; linarith
    have hpow : ∀ w, (Pp α (F (y + w))) ^ ((α - 1) / α) = F (y + w) ^ (1 - α) := by
      intro w
      rw [Pp, ← rpow_mul (hF.pos _).le]
      congr 1; field_simp; ring
    have hi : Integrable (fun w => (Pp α (F (y + w))) ^ ((α - 1) / α)) γ := by
      simp only [hpow]
      refine integrable_of_bound ((meas_F hF.mono y).pow_const _) 1 fun w => ?_
      rw [Real.norm_of_nonneg (rpow_nonneg (hF.pos _).le _)]
      exact rpow_le_one_of_one_le_of_nonpos (hF.one_lt _).le (by linarith)
    have := ConcaveOn.le_map_integral (μ := γ) (f := fun w => Pp α (F (y + w)))
      (Real.concaveOn_rpow hr0 hr1)
      (continuousOn_id.rpow_const fun _ _ => Or.inr hr0) isClosed_Ici
      (Eventually.of_forall fun w => (Pp_pos (hF.pos _)).le) (int_comp hα hF y).1 hi
    simp only [hpow] at this
    calc E (Ap α) F y = ρ α * ∫ w, F (y + w) ^ (1 - α) ∂γ := integral_const_mul _ _
      _ ≤ ρ α * m ^ ((α - 1) / α) := mul_le_mul_of_nonneg_left this (by linarith)
  rw [div_le_iff₀ hm0, mul_assoc]
  refine hJ.trans (le_of_eq ?_)
  conv_rhs => arg 2; arg 2; rw [← rpow_one m]
  rw [← rpow_add hm0]
  congr 2; field_simp; ring

set_option maxHeartbeats 2000000 in
/-- With standard noise there is no equilibrium. -/
theorem no_equilibrium_std (hα : 1 < α) (h2 : α ≤ 1.0002) {N : ℕ} (hN : 2 ≤ N)
    {h x : ℝ → ℝ} (e : IsEquilibrium (μP α) γ N h x) : False := by
  have hα0 : 0 < α := by linarith
  have hρ := one_lt_ρ hα
  have := prob hα
  have := noAtoms_μ α
  have : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have hNne : (N:ℝ) ≠ 0 := hN0.ne'
  have hhm := e.monotone
  -- the insiders' total order and the order book
  have hXm : Measurable fun v => (N:ℝ) * x v := e.measurable_order.const_mul _
  -- integrability of the book along translates
  have hcI := e.integrable_cost
  have hii : ∀ a b : ℝ, IntervalIntegrable h volume a b := fun a b => hhm.intervalIntegrable
  have hsh : ∀ z a b : ℝ, IntervalIntegrable (fun y => h (z + y)) volume a b := fun z a b =>
    (hhm.comp (fun _ _ hab => add_le_add le_rfl hab : Monotone (z + ·))).intervalIntegrable
  have hbi : ∀ y, Integrable (fun z => h (y + z)) γ := by
    intro y
    have hlo : Integrable (fun z => (∫ s in (0:ℝ)..y, h (z + s))
        - ∫ s in (0:ℝ)..(y - 1), h (z + s)) γ := (hcI y).sub (hcI (y - 1))
    have hhi : Integrable (fun z => (∫ s in (0:ℝ)..(y + 1), h (z + s))
        - ∫ s in (0:ℝ)..y, h (z + s)) γ := (hcI (y + 1)).sub (hcI y)
    refine Integrable.mono' (hlo.abs.add hhi.abs)
      (hhm.measurable.comp (measurable_const_add y)).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    have l : (∫ s in (0:ℝ)..y, h (z + s)) - (∫ s in (0:ℝ)..(y - 1), h (z + s)) ≤ h (y + z) := by
      rw [intervalIntegral.integral_interval_sub_left (hsh _ _ _) (hsh _ _ _)]
      have := intervalIntegral.integral_mono_on (μ := volume) (by linarith : y - 1 ≤ y)
        (hsh z _ _) intervalIntegrable_const
        (fun s hs => show h (z + s) ≤ h (y + z) from hhm (by linarith [hs.2]))
      rwa [intervalIntegral.integral_const, smul_eq_mul, show y - (y - 1) = 1 by ring,
        one_mul] at this
    have u : h (y + z) ≤ (∫ s in (0:ℝ)..(y + 1), h (z + s)) - ∫ s in (0:ℝ)..y, h (z + s) := by
      rw [intervalIntegral.integral_interval_sub_left (hsh _ _ _) (hsh _ _ _)]
      have := intervalIntegral.integral_mono_on (μ := volume) (by linarith : y ≤ y + 1)
        intervalIntegrable_const (hsh z _ _)
        (fun s hs => show h (y + z) ≤ h (z + s) from hhm (by linarith [hs.1]))
      rwa [intervalIntegral.integral_const, smul_eq_mul, show y + 1 - y = 1 by ring,
        one_mul] at this
    rw [Real.norm_eq_abs, abs_le, Pi.add_apply]
    have a1 := neg_abs_le ((∫ s in (0:ℝ)..y, h (z + s)) - ∫ s in (0:ℝ)..(y - 1), h (z + s))
    have a2 := le_abs_self ((∫ s in (0:ℝ)..(y + 1), h (z + s)) - ∫ s in (0:ℝ)..y, h (z + s))
    have a3 := abs_nonneg ((∫ s in (0:ℝ)..y, h (z + s)) - ∫ s in (0:ℝ)..(y - 1), h (z + s))
    have a4 := abs_nonneg ((∫ s in (0:ℝ)..(y + 1), h (z + s)) - ∫ s in (0:ℝ)..y, h (z + s))
    constructor <;> linarith
  set g : ℝ → ℝ := fun y => ∫ z, h (y + z) ∂γ with hg
  have hgm : Monotone g := fun a b hab =>
    integral_mono (hbi a) (hbi b) fun z => hhm (by linarith)
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.2 fun y0 => ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => |h (y0 - 1 + z)| + |h (y0 + 1 + z)|)
      (Eventually.of_forall fun y => (hbi y).aestronglyMeasurable) ?_
      ((hbi _).abs.add (hbi _).abs) ?_
    · filter_upwards [Ioo_mem_nhds (sub_one_lt y0) (lt_add_one y0)] with y hy
      refine Eventually.of_forall fun z => ?_
      have l : h (y0 - 1 + z) ≤ h (y + z) := hhm (by linarith [hy.1])
      have u : h (y + z) ≤ h (y0 + 1 + z) := hhm (by linarith [hy.2])
      rw [Real.norm_eq_abs, abs_le]
      have a1 := neg_abs_le (h (y0 - 1 + z))
      have a2 := le_abs_self (h (y0 + 1 + z))
      have a3 := abs_nonneg (h (y0 - 1 + z))
      have a4 := abs_nonneg (h (y0 + 1 + z))
      constructor <;> linarith
    · have hd : ∀ᵐ z ∂γ, ContinuousAt h (y0 + z) := by
        have hc : {z | ¬ContinuousAt h (y0 + z)}.Countable :=
          hhm.countable_not_continuousAt.preimage (add_right_injective y0)
        exact hc.ae_notMem γ |>.mono fun z hz => not_not.1 hz
      refine hd.mono fun z hz => ?_
      exact hz.tendsto.comp ((continuous_id.add continuous_const).tendsto y0)
  -- strict monotonicity of `g`
  have hgs : StrictMono g := by
    intro a b hab
    refine lt_of_le_of_ne (hgm hab.le) fun heq => ?_
    have h0 : ∫ z, (h (b + z) - h (a + z)) ∂γ = 0 := by
      rw [integral_sub (hbi b) (hbi a)]; exact sub_eq_zero.2 heq.symm
    have hz := (integral_eq_zero_iff_of_nonneg
      (fun z => sub_nonneg.2 (hhm (show a + z ≤ b + z by linarith))) ((hbi b).sub (hbi a))).1 h0
    have hz' : ∀ᵐ z ∂volume, h (b + z) - h (a + z) = 0 :=
      (gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := ℝ≥0))).ae_le hz
    set d := b - a with hd
    have hd0 : 0 < d := sub_pos.2 hab
    have hper : ∀ᵐ u ∂volume, ∀ k : ℤ, h (u + k * d + d) = h (u + k * d) := by
      rw [ae_all_iff]
      intro k
      have := (measurePreserving_add_right volume (k * d - a)).quasiMeasurePreserving.ae hz'
      refine this.mono fun u hu => ?_
      have e1 : b + (u + (k * d - a)) = u + k * d + d := by rw [hd]; ring
      have e2 : a + (u + (k * d - a)) = u + k * d := by ring
      rw [e1, e2] at hu
      exact sub_eq_zero.1 hu
    obtain ⟨u, hu⟩ := hper.exists
    have hk : ∀ n : ℕ, h (u + n * d) = h u ∧ h (u - n * d) = h u := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        constructor
        · have := hu n
          push_cast at this ⊢
          rw [← ih.1, ← this]; congr 1; ring
        · have := hu (-(n+1 : ℤ))
          push_cast at this ⊢
          have e1 : u + -((n:ℝ) + 1) * d + d = u - n * d := by ring
          have e2 : u + -((n:ℝ) + 1) * d = u - ((n:ℝ) + 1) * d := by ring
          rw [e1, e2] at this
          rw [← this, ih.2]
    have hconst : ∀ t, h t = h u := by
      intro t
      obtain ⟨n, hn⟩ := exists_nat_ge (|t - u| / d)
      rw [div_le_iff₀ hd0] at hn
      have := le_abs_self (t - u)
      have := neg_abs_le (t - u)
      apply le_antisymm
      · rw [← (hk n).1]; exact hhm (by linarith)
      · rw [← (hk n).2]; exact hhm (by linarith)
    obtain ⟨p, q, hpq⟩ := e.nonconstant
    exact hpq (by rw [hconst p, hconst q])
  have hgi : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b =>
    hgm.intervalIntegrable
  -- expected cost is the integral of `g`
  have hcost : ∀ t, cost γ h t = ∫ y in (0:ℝ)..t, g y := by
    intro t
    have : IsFiniteMeasure (volume.restrict (uIoc (0:ℝ) t)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    unfold cost
    rw [← intervalIntegral_integral_swap (f := fun y z => h (z + y))]
    · refine intervalIntegral.integral_congr fun y _ => ?_
      simp only [hg, add_comm]
    · refine Integrable.mono' (g := fun p : ℝ × ℝ => |h (-|t| + p.2)| + |h (|t| + p.2)|) ?_
        (hhm.measurable.comp (measurable_snd.add measurable_fst)).aestronglyMeasurable ?_
      · have h1 := ((hbi (-|t|)).abs.add (hbi |t|).abs :
          Integrable (fun z => |h (-|t| + z)| + |h (|t| + z)|) γ)
        have := (integrable_const (1:ℝ) (μ := volume.restrict (uIoc (0:ℝ) t))).mul_prod h1
        simpa only [Pi.add_apply, one_mul] using this
      · have hm : ∀ᵐ p ∂((volume.restrict (uIoc 0 t)).prod γ), p.1 ∈ uIoc 0 t :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_uIoc)
        refine hm.mono fun p hp => ?_
        have h1 : p.1 ≤ |t| := hp.2.trans (max_le (abs_nonneg _) (le_abs_self _))
        have h3 : -|t| ≤ p.1 := (le_min (neg_nonpos.2 (abs_nonneg _)) (neg_abs_le _)).trans hp.1.le
        have l : h (-|t| + p.2) ≤ h (p.2 + p.1) := hhm (by linarith)
        have u : h (p.2 + p.1) ≤ h (|t| + p.2) := hhm (by linarith)
        show ‖h (p.2 + p.1)‖ ≤ |h (-|t| + p.2)| + |h (|t| + p.2)|
        rw [Real.norm_eq_abs, abs_le]
        have a1 := neg_abs_le (h (-|t| + p.2))
        have a2 := le_abs_self (h (|t| + p.2))
        have a3 := abs_nonneg (h (-|t| + p.2))
        have a4 := abs_nonneg (h (|t| + p.2))
        constructor <;> linarith
  -- marginal cost of the source, equation (2.4)
  set av : ℝ → ℝ := fun X => if X = 0 then g 0 else (∫ y in (0:ℝ)..X, g y) / X with hav
  set F : ℝ → ℝ := fun X => g X / N + (1 - 1 / N) * av X with hF
  have hN1 : (0:ℝ) < 1 - 1 / N := by
    rw [sub_pos, div_lt_one hN0]; linarith
  have hNh : (1:ℝ) / 2 ≤ 1 - 1 / N := by
    have : (1:ℝ) / N ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hN2
    linarith
  -- the average of `g` is nondecreasing
  have havrep : ∀ X, av X = ∫ s in (0:ℝ)..1, g (X * s) := by
    intro X
    by_cases hX : X = 0
    · simp [hav, hX]
    · simp only [hav, if_neg hX]
      rw [intervalIntegral.integral_comp_mul_left g hX, mul_zero, mul_one, smul_eq_mul,
        inv_mul_eq_div]
  have hsc : ∀ X : ℝ, IntervalIntegrable (fun s => g (X * s)) volume 0 1 := fun X =>
    (hgc.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have havm : Monotone av := by
    intro a b hab
    rw [havrep, havrep]
    exact intervalIntegral.integral_mono_on zero_le_one (hsc a) (hsc b)
      fun s hs => hgm (mul_le_mul_of_nonneg_right hab hs.1)
  have hFs : StrictMono F := by
    intro a b hab
    exact add_lt_add_of_lt_of_le (div_lt_div_of_pos_right (hgs hab) hN0)
      (mul_le_mul_of_nonneg_left (havm hab.le) hN1.le)
  have hF0 : F 0 = g 0 := by
    simp only [hF, hav, if_true]; field_simp; ring
  -- first order condition
  have hfoc : ∀ᵐ v ∂(μP α), F (N * x v) = v := by
    refine e.optimal.mono fun v hv => ?_
    set x0 := x v with hx0
    set U := ((N:ℝ) - 1) * x0 with hU
    have hUx : U + x0 = N * x0 := by rw [hU]; ring
    have hmax : IsLocalMax (profit γ h v U) x0 := Eventually.of_forall hv
    have hG : ∀ X, HasDerivAt (fun t => ∫ y in (0:ℝ)..t, g y) (g X) X := fun X =>
      intervalIntegral.integral_hasDerivAt_right (hgi _ _)
        (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt
    have hderiv : HasDerivAt (profit γ h v U) (v - F (N * x0)) x0 := by
      by_cases hX : (N:ℝ) * x0 = 0
      · have hx00 : x0 = 0 := (mul_eq_zero.1 hX).resolve_left hNne
        have hU0 : U = 0 := by rw [hU, hx00, mul_zero]
        have hp : profit γ h v U = fun d => v * d - ∫ y in (0:ℝ)..d, g y := by
          funext d
          simp only [profit, hU0, zero_add, hcost]
          split_ifs with hd
          · simp [hd]
          · rw [div_self hd, one_mul]
        rw [hp, hX, hF0, hx00]
        have h5 := ((hasDerivAt_id (0:ℝ)).const_mul v).sub (hG 0)
        rw [mul_one] at h5
        exact h5
      · have hne : U + x0 ≠ 0 := by rwa [hUx]
        have hd1 : HasDerivAt (fun d => U + d) 1 x0 := by
          simpa using (hasDerivAt_id x0).const_add U
        have hq : HasDerivAt (fun d => d / (U + d) * ∫ y in (0:ℝ)..(U + d), g y)
            ((1 * (U + x0) - x0 * 1) / (U + x0) ^ 2 * (∫ y in (0:ℝ)..(U + x0), g y)
              + x0 / (U + x0) * g (U + x0)) x0 := by
          have h3 := (hG (U + x0)).comp x0 hd1
          rw [mul_one] at h3
          exact ((hasDerivAt_id x0).div hd1 hne).mul h3
        have hp : profit γ h v U =ᶠ[𝓝 x0] fun d =>
            v * d - d / (U + d) * ∫ y in (0:ℝ)..(U + d), g y := by
          have : ∀ᶠ d in 𝓝 x0, U + d ≠ 0 :=
            (continuous_const.add continuous_id).continuousAt.eventually_ne hne
          refine this.mono fun d hd => ?_
          simp only [profit, if_neg hd, hcost]
        have h4 := (((hasDerivAt_id x0).const_mul v).sub hq).congr_of_eventuallyEq hp
        refine h4.congr_deriv ?_
        have hx00 : x0 ≠ 0 := fun h => hX (by rw [h, mul_zero])
        simp only [hF, hav, if_neg hX, hUx]
        field_simp
        ring
    have := hmax.hasDerivAt_eq_zero hderiv
    linarith
  -- the order book quotes at least 1
  have hae1 : ∀ᵐ p ∂((μP α).prod γ), 1 < p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_one_lt hα0)
  have hquote : ∀ s : Set (ℝ × ℝ), 0 < ((μP α).prod γ).real s →
      1 ≤ (∫ p in s, p.1 ∂((μP α).prod γ)) / ((μP α).prod γ).real s := by
    intro s hs
    rw [le_div_iff₀ hs, one_mul]
    have h := setIntegral_mono_ae_restrict (μ := (μP α).prod γ) (s := s)
      (f := fun _ => (1:ℝ)) (g := fun p => p.1)
      (integrableOn_const (measure_ne_top _ _))
      ((integrable_id hα).comp_fst γ).integrableOn
      (ae_restrict_of_ae (hae1.mono fun p hp => hp.le))
    rwa [setIntegral_const, smul_eq_mul, mul_one] at h
  have hpos : ∀ s : Set (ℝ × ℝ), (∀ v, ∃ a b : ℝ, a < b ∧ ∀ z ∈ Ioo a b, (v, z) ∈ s) →
      MeasurableSet s → 0 < ((μP α).prod γ).real s := by
    intro s hs hm
    refine ENNReal.toReal_pos (fun h0 => ?_) (measure_ne_top _ _)
    rw [Measure.measure_prod_null hm] at h0
    obtain ⟨v, hv⟩ := h0.exists
    obtain ⟨a, b, hab, hsub⟩ := hs v
    have h1 := (ENNReal.toReal_pos_iff.1 (gamma_pos isOpen_Ioo (nonempty_Ioo.2 hab))).1
    have h3 : γ (Ioo a b) ≤ γ (Prod.mk v ⁻¹' s) := measure_mono fun z hz => hsub z hz
    exact (lt_of_lt_of_le h1 h3).ne' hv
  have hh1 : ∀ y, 1 ≤ h y := by
    intro y
    have hy : min y 0 - 1 < 0 := by linarith [min_le_right y 0]
    refine le_trans ?_ (hhm (show min y 0 - 1 ≤ y by linarith [min_le_left y 0]))
    rw [e.bid _ hy]
    refine hquote _ (hpos _ (fun v => ?_) (measurableSet_le
      (((hXm.comp measurable_fst)).add measurable_snd) measurable_const))
    refine ⟨min y 0 - 1 - N * x v - 1, min y 0 - 1 - N * x v, by linarith, fun z hz => ?_⟩
    show N * x v + z ≤ min y 0 - 1
    linarith [hz.2]
  have hg1 : ∀ y, 1 ≤ g y := by
    intro y
    have := integral_mono (integrable_const (1:ℝ)) (hbi y) fun z => hh1 _
    simpa using this
  have hav1 : ∀ X, 1 ≤ av X := by
    intro X
    rw [havrep]
    have := intervalIntegral.integral_mono_on (μ := volume) zero_le_one intervalIntegrable_const
      (hsc X) (fun s _ => hg1 (X * s))
    simpa using this
  have hF1 : ∀ X, 1 ≤ F X := by
    intro X
    have h1 : 1 / (N:ℝ) ≤ g X / N := div_le_div_of_nonneg_right (hg1 X) hN0.le
    have h3 := mul_le_mul_of_nonneg_left (hav1 X) hN1.le
    show 1 ≤ g X / N + (1 - 1 / N) * av X
    linarith
  have hR : Reg F :=
    ⟨hFs.monotone, fun t => lt_of_le_of_lt (hF1 (t - 1)) (hFs (sub_one_lt t))⟩
  -- the ask side of the book in terms of `F`
  have hask : ∀ y, 0 < y → h y = E (Ap α) F y / E (Pp α) F y := by
    intro y hy
    set s : Set (ℝ × ℝ) := {p | y ≤ N * x p.1 + p.2} with hsdef
    have hs : MeasurableSet s :=
      measurableSet_le measurable_const ((hXm.comp measurable_fst).add measurable_snd)
    have hsec : ∀ (φ : ℝ → ℝ), Integrable φ (μP α) →
        ∫ p in s, φ p.1 ∂((μP α).prod γ) = ∫ z, ∫ u in Ici (F (y - z)), φ u ∂(μP α) ∂γ := by
      intro φ hφ
      rw [← integral_indicator hs, integral_prod_symm _ ((hφ.comp_fst γ).indicator hs)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [← integral_indicator measurableSet_Ici]
      refine integral_congr_ae (hfoc.mono fun v hv => ?_)
      have hiff : (v, z) ∈ s ↔ v ∈ Ici (F (y - z)) := by
        simp only [hsdef, mem_ofPred_eq, mem_Ici]
        conv_rhs => rw [← hv]
        rw [hFs.le_iff_le, sub_le_iff_le_add]
      by_cases h : (v, z) ∈ s
      · simp only [indicator_of_mem h, indicator_of_mem (hiff.1 h)]
      · simp only [indicator_of_notMem h, indicator_of_notMem (mt hiff.2 h)]
    have h' : ∀ G : ℝ → ℝ, (∫ z, G (F (y - z)) ∂γ) = E G F y := by
      intro G
      unfold E
      rw [← integral_neg_γ (fun z => G (F (y + z)))]
      simp only [← sub_eq_add_neg]
    have h1 := hsec _ (integrable_id hα)
    have hA : ∀ z, ∫ u in Ici (F (y - z)), u ∂(μP α) = Ap α (F (y - z)) := by
      intro z
      rw [integral_Ici_eq_integral_Ioi, tail_Ioi hα (hR.one_lt _).le]; rfl
    have hP : ∀ z, (μP α).real (Ici (F (y - z))) = Pp α (F (y - z)) := by
      intro z
      rw [measureReal_congr Ioi_ae_eq_Ici.symm, mass_Ioi hα (hR.one_lt _).le]; rfl
    simp only [hA] at h1
    have h3 := hsec (fun _ => (1:ℝ)) (integrable_const _)
    simp only [setIntegral_const, smul_eq_mul, mul_one, hP] at h3
    rw [e.ask y hy, ← hsdef, h1, h3, h', h']
  -- the estimates
  set G := F 0 with hGdef
  set D := F (-1) with hDdef
  set K := KK α with hK
  set δ := α - 1 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hKh : 1 / 2 ≤ K := half_le_KK hα
  have hK0 : 0 < K := by linarith
  have hG0 : 0 < G := hR.pos 0
  have hD1 : 1 < D := hR.one_lt _
  -- step 1: `G ≤ K * D`
  have hstep1 : G ≤ K * D := by
    set C := (2 * π) ^ (1 / (2 * α)) with hC
    set q : ℝ → ℝ := gaussianPDFReal 0 1 with hq
    have hqpos : ∀ t, 0 < q t := fun t => gaussianPDFReal_pos _ _ _ one_ne_zero
    have hbook : ∀ y, 0 < y → h y ≤ ρ α * D * q (y + 2) ^ (-(1 / α)) := by
      intro y hy
      rw [hask y hy]
      refine (jensen hα hR y).trans ?_
      have hmass : D ^ (-α) * q (y + 2) ≤ E (Pp α) F y := by
        set I : Set ℝ := Icc (-(y + 2)) (-(y + 1)) with hI
        have hb : ∀ w, I.indicator (fun _ => D ^ (-α)) w ≤ Pp α (F (y + w)) := by
          intro w
          by_cases hw : w ∈ I
          · rw [indicator_of_mem hw]
            exact rpow_le_rpow_of_nonpos (hR.pos _) (hR.mono (by linarith [hw.2]))
              (by linarith)
          · rw [indicator_of_notMem hw]; exact (Pp_pos (hR.pos _)).le
        have h1 := integral_mono (μ := γ) ((integrable_const _).indicator measurableSet_Icc)
          (int_comp hα hR y).1 hb
        rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_comm] at h1
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (rpow_nonneg (hR.pos _).le _)) h1
        have e1 : γ.real I = ∫ u in I, q u := by
          rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
            ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _)]
        have h2 := setIntegral_ge_of_const_le_real (μ := volume) (s := I) (c := q (y + 2))
          (f := q) measurableSet_Icc measure_Icc_lt_top.ne (fun u hu => ?_)
          (integrable_gaussianPDFReal 0 1).integrableOn
        · rw [e1]
          refine le_trans (le_of_eq ?_) h2
          rw [hI, Real.volume_real_Icc_of_le (by linarith),
            show -(y + 1) - -(y + 2) = 1 by ring, mul_one]
        · simp only [hq, gaussianPDFReal, sub_zero]
          refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
          refine div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity)
          nlinarith [hu.1, hu.2]
      have h3 : 0 < D ^ (-α) * q (y + 2) := mul_pos (rpow_pos_of_pos (hR.pos _) _) (hqpos _)
      have h4 := rpow_le_rpow_of_nonpos h3 hmass (neg_nonpos.2 (one_div_nonneg.2 hα0.le))
      have h5 : (D ^ (-α) * q (y + 2)) ^ (-(1 / α)) = D * q (y + 2) ^ (-(1 / α)) := by
        rw [mul_rpow (rpow_nonneg (hR.pos _).le _) (hqpos _).le, ← rpow_mul (hR.pos _).le,
          show -α * -(1 / α) = 1 by field_simp, rpow_one]
      rw [h5] at h4
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h4 (by linarith)
    -- the Gaussian integral
    set a := δ / α with ha
    have ha0 : 0 < a := div_pos hδ0 hα0
    set b := 2 / α with hb
    set J : ℝ → ℝ := fun z => exp (-(a / 2) * (z - b / a) ^ 2) * exp (2 / (α * δ) + 2 / α)
    have hJi : Integrable J volume :=
      ((integrable_exp_neg_mul_sq (half_pos ha0)).comp_sub_right (b / a)).mul_const _
    have hJ : ∫ z, J z = √(2 * π * α / δ) * exp (2 / (α * δ) + 2 / α) := by
      rw [integral_mul_const, integral_sub_right_eq_self
        (fun z => exp (-(a / 2) * z ^ 2)) (b / a), integral_gaussian]
      congr 2
      rw [ha]; field_simp
    have hC1 : C * (√(2 * π))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (sqrt_pos.2 (by positivity)), sqrt_eq_rpow, hC]
      refine rpow_le_rpow_of_exponent_le (by linarith [pi_gt_three]) ?_
      exact one_div_le_one_div_of_le two_pos (by linarith)
    set W : ℝ → ℝ := fun z => (Ioi (0:ℝ)).indicator (fun z => q (z + 2) ^ (-(1 / α))) z with hW
    have hptw : ∀ z, q z * q (z + 2) ^ (-(1 / α)) ≤ J z := by
      intro z
      have hqv : ∀ t, q t = (√(2 * π))⁻¹ * exp (-(t ^ 2 / 2)) := fun t => by
        simp [hq, gaussianPDFReal, neg_div]
      have h1 : q (z + 2) ^ (-(1 / α)) = (√(2 * π)) ^ (1 / α) * exp ((z + 2) ^ 2 / (2 * α)) := by
        rw [hqv, mul_rpow (by positivity) (exp_pos _).le, inv_rpow (sqrt_nonneg _),
          rpow_neg (sqrt_nonneg _), inv_inv, ← exp_mul]
        congr 2; field_simp
      have h3 : (√(2 * π)) ^ (1 / α) = C := by
        rw [hC, sqrt_eq_rpow, ← rpow_mul (by positivity)]
        congr 1; field_simp
      have h4 : exp (-(z ^ 2 / 2)) * exp ((z + 2) ^ 2 / (2 * α)) = J z := by
        simp only [J]
        rw [← exp_add, ← exp_add]
        congr 1
        rw [ha, hb]
        have : α = δ + 1 := by rw [hδ]; ring
        have hδne : δ ≠ 0 := hδ0.ne'
        have hαne : α ≠ 0 := hα0.ne'
        field_simp
        rw [this]; ring
      rw [h1, h3, hqv z]
      calc (√(2 * π))⁻¹ * exp (-(z ^ 2 / 2)) * (C * exp ((z + 2) ^ 2 / (2 * α)))
          = (C * (√(2 * π))⁻¹) * (exp (-(z ^ 2 / 2)) * exp ((z + 2) ^ 2 / (2 * α))) := by ring
        _ ≤ 1 * J z := by
            rw [h4]; exact mul_le_mul_of_nonneg_right hC1 (by positivity)
        _ = J z := one_mul _
    have hWm : Measurable W :=
      (((measurable_gaussianPDFReal 0 1).comp (measurable_add_const 2)).pow_const _).indicator
        measurableSet_Ioi
    have hW0 : ∀ z, 0 ≤ W z := fun z =>
      indicator_nonneg (fun _ _ => rpow_nonneg (hqpos _).le _) _
    have hqW : ∀ z, q z * W z ≤ J z := by
      intro z
      by_cases hz : z ∈ Ioi (0:ℝ)
      · simp only [hW, indicator_of_mem hz]; exact hptw z
      · simp only [hW, indicator_of_notMem hz, mul_zero]; positivity
    have hqWi : Integrable (fun z => q z * W z) volume := by
      refine Integrable.mono' hJi
        ((measurable_gaussianPDFReal 0 1).mul hWm).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hqpos _).le (hW0 _))]
      exact hqW z
    have hWi : Integrable W γ := by
      rw [show γ = volume.withDensity (gaussianPDF 0 1) from
        gaussianReal_of_var_ne_zero 0 one_ne_zero]
      rw [integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine hqWi.congr (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), mul_comm]
    have hWint : ∫ z, W z ∂γ ≤ √(2 * π * α / δ) * exp (2 / (α * δ) + 2 / α) := by
      rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← hJ]
      exact integral_mono hqWi hJi hqW
    have hfin : G ≤ ∫ z, ((Iic (0:ℝ)).indicator (fun _ => ρ α * D) z + ρ α * D * W z) ∂γ := by
      have hGg : G = ∫ z, h z ∂γ := by
        rw [hF0]
        simp only [hg, zero_add]
      rw [hGg]
      have hhi : Integrable h γ := by simpa only [zero_add] using hbi 0
      refine integral_mono_ae hhi
        (((integrable_const _).indicator measurableSet_Iic).add (hWi.const_mul _)) ?_
      have hne : ∀ᵐ z ∂γ, z ≠ (0:ℝ) :=
        (countable_singleton (0:ℝ)).ae_notMem γ
      refine hne.mono fun z hz => ?_
      dsimp only
      rcases lt_or_gt_of_ne hz with hz | hz
      · have h1 : h z ≤ ρ α := by
          have h2 := e.bid z hz
          -- the bid quote never exceeds the mean
          have h3 := hhm (show z ≤ 0 by linarith)
          exact le_of_not_gt fun hc => by
            have hmean : (∫ p in {p : ℝ × ℝ | N * x p.1 + p.2 ≤ z}, p.1 ∂((μP α).prod γ))
                / ((μP α).prod γ).real {p : ℝ × ℝ | N * x p.1 + p.2 ≤ z} ≤ ρ α := by
              set s : Set (ℝ × ℝ) := {p | N * x p.1 + p.2 ≤ z} with hsdef
              have hs : MeasurableSet s :=
                measurableSet_le ((hXm.comp measurable_fst).add measurable_snd) measurable_const
              have hsec : ∀ (φ : ℝ → ℝ), Integrable φ (μP α) →
                  ∫ p in s, φ p.1 ∂((μP α).prod γ)
                    = ∫ w, ∫ u in Iic (F (z - w)), φ u ∂(μP α) ∂γ := by
                intro φ hφ
                rw [← integral_indicator hs, integral_prod_symm _ ((hφ.comp_fst γ).indicator hs)]
                refine integral_congr_ae (Eventually.of_forall fun w => ?_)
                dsimp only
                rw [← integral_indicator measurableSet_Iic]
                refine integral_congr_ae (hfoc.mono fun v hv => ?_)
                have hiff : (v, w) ∈ s ↔ v ∈ Iic (F (z - w)) := by
                  simp only [hsdef, mem_ofPred_eq, mem_Iic]
                  conv_rhs => rw [← hv]
                  rw [hFs.le_iff_le, le_sub_iff_add_le]
                by_cases h : (v, w) ∈ s
                · simp only [indicator_of_mem h, indicator_of_mem (hiff.1 h)]
                · simp only [indicator_of_notMem h, indicator_of_notMem (mt hiff.2 h)]
              have h' : ∀ φ : ℝ → ℝ, (∫ w, φ (F (z - w)) ∂γ) = E φ F z := by
                intro φ
                unfold E
                rw [← integral_neg_γ (fun w => φ (F (z + w)))]
                simp only [← sub_eq_add_neg]
              have h1 := hsec _ (integrable_id hα)
              simp only [tail_Iic hα (hR.one_lt _).le] at h1
              have h4 := hsec (fun _ => (1:ℝ)) (integrable_const _)
              simp only [setIntegral_const, smul_eq_mul, mul_one,
                mass_Iic hα (hR.one_lt _).le] at h4
              rw [h1, h4, h', h']
              exact bid_le hα hR z
            rw [← h2] at hmean
            linarith
        have h2 : ρ α ≤ ρ α * D := le_mul_of_one_le_right (by linarith) hD1.le
        have h3 : 0 ≤ ρ α * D * W z :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) (hW0 _)
        rw [indicator_of_mem (mem_Iic.2 hz.le)]
        linarith
      · rw [indicator_of_notMem (show z ∉ Iic (0:ℝ) from not_le.2 hz), zero_add]
        simp only [hW, indicator_of_mem (mem_Ioi.2 hz)]
        exact hbook z hz
    have hhalf : γ.real (Iic 0) = 1 / 2 := by
      have h := measureReal_add_measureReal_compl (μ := γ) (measurableSet_Iic (a := (0:ℝ)))
      rw [compl_Iic, probReal_univ, gamma_Ioi_zero] at h
      linarith
    rw [integral_add ((integrable_const _).indicator measurableSet_Iic) (hWi.const_mul _),
      integral_indicator_const _ measurableSet_Iic, hhalf, smul_eq_mul, integral_const_mul] at hfin
    have h5 := mul_le_mul_of_nonneg_left hWint
      (show 0 ≤ ρ α * D from mul_nonneg (by linarith) (by linarith))
    have h6 : K * D = 1 / 2 * (ρ α * D)
        + ρ α * D * (√(2 * π * α / δ) * exp (2 / (α * δ) + 2 / α)) := by
      rw [hK, KK, ← hδ]; ring
    linarith
  -- step 2: `F` is not small on the left
  set L := G / (2 * K) with hL
  have hL0 : 0 < L := div_pos hG0 (by linarith)
  have hLG : L ≤ G := by
    rw [hL, div_le_iff₀ (by linarith)]
    exact le_mul_of_one_le_right hG0.le (by linarith)
  have havneg : ∀ X : ℝ, X < 0 → av X = (∫ y in X..0, g y) / (-X) := by
    intro X hX
    simp only [hav, if_neg hX.ne]
    rw [intervalIntegral.integral_symm, neg_div, ← div_neg]
  set A := ∫ y in (-1:ℝ)..0, g y with hA
  have hDA : D ≤ A := by
    have h1 : g (-1) ≤ A := by
      have := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1:ℝ) ≤ 0)
        intervalIntegrable_const (hgi _ _) (fun y hy => hgm hy.1)
      simpa using this
    have h3 : av (-1) = A := by rw [havneg _ (by norm_num), neg_neg, div_one]
    have h4 : D = g (-1) / N + (1 - 1 / N) * A := by rw [← h3]
    rw [h4]
    have h5 := div_le_div_of_nonneg_right h1 hN0.le
    have e1 : A / N + (1 - 1 / N) * A = A := by field_simp; ring
    linarith
  have hGD : G / K ≤ D := by rw [div_le_iff₀ hK0, mul_comm]; exact hstep1
  have hFavg : ∀ X, (1 - 1 / N) * av X ≤ F X := fun X =>
    le_add_of_nonneg_left (div_nonneg (le_trans zero_le_one (hg1 X)) hN0.le)
  have hstep2 : ∀ u, L / max 1 |u| ≤ F u := by
    intro u
    have hm1 : (1:ℝ) ≤ max 1 |u| := le_max_left _ _
    have hle : L / max 1 |u| ≤ L := div_le_self hL0.le hm1
    rcases le_total 0 u with hu | hu
    · exact hle.trans (hLG.trans (hR.mono hu))
    rcases le_total (-1) u with hu1 | hu1
    · refine hle.trans (le_trans ?_ (hR.mono hu1))
      refine le_trans ?_ hGD
      exact div_le_div_of_nonneg_left hG0.le hK0 (by linarith)
    · have hau : |u| = -u := abs_of_nonpos hu
      have h1u : 1 ≤ -u := by linarith
      rw [hau, max_eq_right h1u]
      refine le_trans ?_ (hFavg u)
      rw [havneg u (by linarith)]
      have h1 : A ≤ ∫ y in u..0, g y := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hgi u (-1)) (hgi (-1) 0)]
        refine le_add_of_nonneg_left (intervalIntegral.integral_nonneg hu1 fun y _ => ?_)
        exact le_trans zero_le_one (hg1 y)
      have h3 : L ≤ (1 - 1 / N) * A := by
        have e1 : L = 1 / 2 * (G / K) := by rw [hL]; ring
        rw [e1]
        exact mul_le_mul hNh (hGD.trans hDA) (div_pos hG0 hK0).le hN1.le
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (h3.trans (mul_le_mul_of_nonneg_left h1 hN1.le)) (by linarith)
  -- moments of `M / F(W)`
  set P := E (Pp α) F 0 with hP
  set Q := E (Ap α) F 0 with hQ
  have hP0 : 0 < P := EPp_pos hα hR 0
  set H := Q / P with hH
  have hHρ : ρ α ≤ H := ask_ge hα hR 0
  have hH0 : 0 < H := by linarith
  have hPint : ∀ M, 0 < M → ∫ w, (M / F w) ^ α ∂γ = M ^ α * P := by
    intro M hM
    rw [hP, E, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [Pp, zero_add]
    rw [div_rpow hM.le (hR.pos _).le, rpow_neg (hR.pos _).le, div_eq_mul_inv]
  have hQint : ∀ M, 0 < M → ρ α * ∫ w, (M / F w) ^ δ ∂γ = M ^ δ * Q := by
    intro M hM
    rw [hQ, E, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [Ap, zero_add]
    rw [div_rpow hM.le (hR.pos _).le, show (1:ℝ) - α = -δ by rw [hδ]; ring,
      rpow_neg (hR.pos _).le, div_eq_mul_inv]
    ring
  have hinta : ∀ (M r : ℝ), 0 ≤ M → 0 ≤ r → Integrable (fun w => (M / F w) ^ r) γ := by
    intro M r hM hr
    refine integrable_of_bound ((measurable_const.div hR.mono.measurable).pow_const _)
      (M ^ r) fun w => ?_
    rw [Real.norm_of_nonneg (rpow_nonneg (div_nonneg hM (hR.pos _).le) _)]
    exact rpow_le_rpow (div_nonneg hM (hR.pos _).le) (div_le_self hM (hR.one_lt _).le) hr
  set t := (2 * K) ^ (-δ) with ht
  have htpos : 0 < t := rpow_pos_of_pos (by linarith) _
  -- lower bound for the `δ` moment
  have hlow : ∀ M, L ≤ M → t / 2 ≤ ∫ w, (M / F w) ^ δ ∂γ := by
    intro M hM
    have hM0 : 0 < M := lt_of_lt_of_le hL0 hM
    have hb : ∀ w, (Iic (0:ℝ)).indicator (fun _ => t) w ≤ (M / F w) ^ δ := by
      intro w
      by_cases hw : w ∈ Iic (0:ℝ)
      · rw [indicator_of_mem hw]
        have h1 : (2 * K)⁻¹ ≤ M / F w := by
          rw [le_div_iff₀ (hR.pos _), inv_mul_eq_div]
          refine le_trans ?_ hM
          rw [hL]
          exact div_le_div_of_nonneg_right (hR.mono hw) (by linarith)
        rw [ht, rpow_neg (by linarith), ← inv_rpow (by linarith)]
        exact rpow_le_rpow (inv_nonneg.2 (by linarith)) h1 hδ0.le
      · rw [indicator_of_notMem hw]
        exact rpow_nonneg (div_nonneg hM0.le (hR.pos _).le) _
    have h1 := integral_mono (μ := γ) ((integrable_const t).indicator measurableSet_Iic)
      (hinta M δ hM0.le hδ0.le) hb
    have hhalf : γ.real (Iic 0) = 1 / 2 := by
      have h := measureReal_add_measureReal_compl (μ := γ) (measurableSet_Iic (a := (0:ℝ)))
      rw [compl_Iic, probReal_univ, gamma_Ioi_zero] at h
      linarith
    rw [integral_indicator_const _ measurableSet_Iic, hhalf, smul_eq_mul] at h1
    linarith
  -- upper bound for the `α` moment
  have hup : ∀ M k, 0 ≤ M → 1 ≤ k → (∀ w, M / F w ≤ k * max 1 |w|) →
      ∫ w, (M / F w) ^ α ∂γ ≤ 2 * k ^ 2 := by
    intro M k hM hk hle
    have hα2 : α ≤ 2 := by norm_num at h2; linarith
    have hb : ∀ w, (M / F w) ^ α ≤ k ^ 2 * (1 + w ^ 2) := by
      intro w
      have hm1 : (1:ℝ) ≤ max 1 |w| := le_max_left _ _
      have h1 : 1 ≤ k * max 1 |w| := one_le_mul_of_one_le_of_one_le hk hm1
      calc (M / F w) ^ α ≤ (k * max 1 |w|) ^ α :=
            rpow_le_rpow (div_nonneg hM (hR.pos _).le) (hle w) hα0.le
        _ ≤ (k * max 1 |w|) ^ (2:ℝ) := rpow_le_rpow_of_exponent_le h1 hα2
        _ = k ^ 2 * (max 1 |w|) ^ 2 := by rw [rpow_two, mul_pow]
        _ ≤ k ^ 2 * (1 + w ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rcases max_cases (1:ℝ) |w| with ⟨h, _⟩ | ⟨h, _⟩
          · rw [h]; nlinarith [sq_nonneg w]
          · rw [h, sq_abs]; linarith
    have h1 := integral_mono (hinta M α hM hα0.le) (sq_moment.1.const_mul (k ^ 2)) hb
    rw [integral_const_mul, sq_moment.2] at h1
    linarith
  -- the size of `ρ (2K)^(-δ)`
  have hbig : 657.6 < ρ α * t := by
    have h1 := two_KK_rpow hα h2
    rw [← hK, ← hδ] at h1
    have h3 : (0:ℝ) < (2 * K) ^ δ := rpow_pos_of_pos (by linarith) _
    have h4 : 1 / 7.47 ≤ t := by
      rw [ht, rpow_neg (by linarith), one_div]
      exact inv_anti₀ h3 h1
    have h5 : 5001 ≤ ρ α := by
      rw [ρ, ← hδ, le_div_iff₀ hδ0, hδ]
      norm_num at h2 ⊢; linarith
    have := mul_le_mul h5 h4 (by norm_num) (by linarith)
    refine lt_of_lt_of_le ?_ this
    norm_num
  -- step 3: `L ≤ H`
  have hstep3 : L ≤ H := by
    have hle : ∀ w, L / F w ≤ 1 * max 1 |w| := by
      intro w
      rw [one_mul, div_le_iff₀ (hR.pos _)]
      have := hstep2 w
      rw [div_le_iff₀ (lt_of_lt_of_le one_pos (le_max_left _ _))] at this
      linarith
    have h1 := hup L 1 hL0.le le_rfl hle
    rw [hPint L hL0] at h1
    have h3 := mul_le_mul_of_nonneg_left (hlow L le_rfl) (show 0 ≤ ρ α by linarith)
    rw [hQint L hL0] at h3
    have eQ : Q = H * P := by rw [hH, div_mul_cancel₀ _ hP0.ne']
    have eα : L ^ α = L ^ δ * L := by
      rw [← rpow_add_one hL0.ne']; congr 1; rw [hδ]; ring
    rw [eα] at h1
    have h4 : ρ α * (t / 2) ≤ H * (L ^ δ * P) := by
      refine h3.trans (le_of_eq ?_); rw [eQ]; ring
    have h5 := mul_le_mul_of_nonneg_right h4 hL0.le
    have h6 := mul_le_mul_of_nonneg_left h1 hH0.le
    have h7 : 2 * L ≤ ρ α * (t / 2) * L :=
      mul_le_mul_of_nonneg_right (by linarith) hL0.le
    nlinarith
  -- step 4: contradiction
  have hHh : ∀ y, 0 < y → H ≤ h y := by
    intro y hy
    rw [hask y hy]
    exact ratio_mono hα hR (Ap α) (Pp α) (fun v => ρ α * v) (meas_Ap α) (meas_Pp α) (ρ α)
      (fun v hv => (bounds hα hv).2.1) (fun v hv => (bounds hα hv).1.trans hρ.le)
      (fun v hv => Pp_pos (by linarith)) (fun v hv => by
        rw [Ap_eq hα (by linarith), mul_div_assoc, div_self (Pp_pos (by linarith)).ne', mul_one])
      (fun v w _ h => mul_le_mul_of_nonneg_left h (by linarith)) hy.le
  set p := γ.real (Iio (-1)) with hp
  have hp1 : 0.156 ≤ p := prob_lower
  have hp2 : p ≤ 1 := measureReal_le_one
  have hgH : ∀ u, H * γ.real (Iio u) ≤ g u := by
    intro u
    have hsym : γ.real (Iio u) = γ.real (Ioi (-u)) := by
      have e1 : γ (Iio u) = γ (Ioi (-u)) := by
        conv_lhs => rw [← map_neg_γ]
        rw [Measure.map_apply measurable_neg measurableSet_Iio]
        congr 1; ext z; simp [neg_lt]
      rw [measureReal_def, measureReal_def, e1]
    have hb : ∀ z, (Ioi (-u)).indicator (fun _ => H) z ≤ h (u + z) := by
      intro z
      by_cases hz : z ∈ Ioi (-u)
      · rw [indicator_of_mem hz]
        have hz' : -u < z := hz
        exact hHh _ (by linarith)
      · rw [indicator_of_notMem hz]; exact le_trans zero_le_one (hh1 _)
    have h1 := integral_mono (μ := γ) ((integrable_const H).indicator measurableSet_Ioi)
      (hbi u) hb
    rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_comm] at h1
    rw [hsym]; exact h1
  set c := p / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have hcH : 0 < c * H := mul_pos hc0 hH0
  have hGH : H / 2 ≤ G := by
    have h0 : γ.real (Iio (0:ℝ)) = 1 / 2 := by
      have h := measureReal_add_measureReal_compl (μ := γ) (measurableSet_Iio (a := (0:ℝ)))
      rw [compl_Iio, probReal_univ, measureReal_congr Ioi_ae_eq_Ici.symm, gamma_Ioi_zero] at h
      linarith
    have := hgH 0
    rw [h0, ← hF0] at this
    linarith
  have hstep4 : ∀ u, c * H / max 1 |u| ≤ F u := by
    intro u
    have hm1 : (1:ℝ) ≤ max 1 |u| := le_max_left _ _
    rcases le_or_gt 0 u with hu | hu
    · refine (div_le_self hcH.le hm1).trans (le_trans ?_ (hR.mono hu))
      refine le_trans ?_ hGH
      have := mul_le_mul_of_nonneg_right (show c ≤ 1 / 2 by rw [hc]; linarith) hH0.le
      linarith
    · refine le_trans ?_ (hFavg u)
      rw [havneg u hu]
      have hau : |u| = -u := abs_of_neg hu
      have hHp : 0 < H * p := mul_pos hH0 (by linarith)
      have hint : H * p * (-u / max 1 (-u)) ≤ ∫ y in u..0, g y := by
        have hseg : ∀ a : ℝ, -1 ≤ a → a ≤ 0 → H * p * (-a) ≤ ∫ y in a..0, g y := by
          intro a ha ha0
          have := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => H * p)
            ha0 intervalIntegrable_const (hgi _ _) (fun y hy => by
              refine le_trans (mul_le_mul_of_nonneg_left ?_ hH0.le) (hgH y)
              exact measureReal_mono (Iio_subset_Iio (ha.trans hy.1)) (measure_ne_top _ _))
          rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub, mul_comm] at this
          exact this
        rcases le_total (-1) u with h1 | h1
        · rw [max_eq_left (by linarith), div_one]
          exact hseg u h1 hu.le
        · rw [max_eq_right (by linarith), div_self (by linarith), mul_one]
          have h3 := hseg (-1) le_rfl (by norm_num)
          rw [neg_neg, mul_one] at h3
          refine h3.trans ?_
          rw [← intervalIntegral.integral_add_adjacent_intervals (hgi u (-1)) (hgi (-1) 0)]
          exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg h1
            fun y _ => le_trans zero_le_one (hg1 y))
      have h2 : H * p / max 1 (-u) ≤ (∫ y in u..0, g y) / (-u) := by
        rw [le_div_iff₀ (by linarith)]
        refine le_trans (le_of_eq ?_) hint
        ring
      rw [hau]
      have h3 := mul_le_mul hNh h2 (div_nonneg hHp.le (le_trans zero_le_one (le_max_left _ _)))
        hN1.le
      refine le_trans (le_of_eq ?_) h3
      rw [hc]; ring
  have hle : ∀ w, H / F w ≤ c⁻¹ * max 1 |w| := by
    intro w
    have hm : (0:ℝ) < max 1 |w| := lt_of_lt_of_le one_pos (le_max_left _ _)
    have := hstep4 w
    rw [div_le_iff₀ hm] at this
    rw [div_le_iff₀ (hR.pos _), inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hc0]
    linarith
  have hk : 1 ≤ c⁻¹ := (one_le_inv₀ hc0).2 (by rw [hc]; linarith)
  have h1 := hup H c⁻¹ hH0.le hk hle
  rw [hPint H hH0] at h1
  have h3 := mul_le_mul_of_nonneg_left (hlow H hstep3) (show 0 ≤ ρ α by linarith)
  rw [hQint H hH0] at h3
  have eQ : Q = H * P := by rw [hH, div_mul_cancel₀ _ hP0.ne']
  have eα : H ^ α = H ^ δ * H := by
    rw [← rpow_add_one hH0.ne']; congr 1; rw [hδ]; ring
  have h4 : ρ α * (t / 2) ≤ 2 * c⁻¹ ^ 2 := by
    refine h3.trans (le_trans (le_of_eq ?_) h1)
    rw [eQ, eα]; ring
  have h5 : c⁻¹ ≤ 0.078⁻¹ := inv_anti₀ (by norm_num) (by rw [hc]; linarith)
  have h6 := pow_le_pow_left₀ (inv_nonneg.2 hc0.le) h5 2
  norm_num at h6
  rw [inv_pow] at h4
  linarith

end OrderBook

end

section
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal

namespace OrderBook

/-! ## The statements to compare with the source -/

/-- `Ψ⁺(a) = E[V | V > a]`. -/
noncomputable def Ψp (μ : Measure ℝ) (a : ℝ) : ℝ := (∫ u in Ioi a, u ∂μ) / μ.real (Ioi a)

/-- `Ψ⁻(a) = E[V | V ≤ a]`. -/
noncomputable def Ψm (μ : Measure ℝ) (a : ℝ) : ℝ := (∫ u in Iic a, u ∂μ) / μ.real (Iic a)

/-- Assumption 5.1 of the source for values with support `[m, ∞)`, apart from the existence of
`lim Ψ⁺'`, which is a separate hypothesis below. -/
structure Assumption51 (μ : Measure ℝ) (m : ℝ) : Prop where
  tail_deriv : ∃ d : ℝ → ℝ, ContinuousOn d (Ioi m) ∧
    ∀ a, m < a → HasDerivAt (fun t => μ.real (Ioi t)) (d a) a
  lower_end : ∃ l ≠ (0:ℝ), Tendsto (deriv (Ψm μ)) (𝓝[>] m) (𝓝 l)

/-- The conjecture (equation (7.33) of the published version): for unbounded values, an
equilibrium can exist only if `N > lim Ψ⁺'`, unless that limit is `1`. -/
def Conjecture733 : Prop :=
  ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (m s σ : ℝ) (N : ℕ),
    Integrable (fun u => u) μ → (∀ a, 0 < μ.real (Ioi a)) → Assumption51 μ m →
    Tendsto (deriv (Ψp μ)) atTop (𝓝 s) → s ≠ 1 → 1 ≤ N → 0 < σ →
    (∃ h x, IsEquilibrium μ (noise σ) N h x) → s < N

variable {α : ℝ}

/-- One insider, Pareto(`α`) value, any `α > 1`, any noise volume: an equilibrium exists. -/
theorem pareto_equilibrium (hα : 1 < α) {σ : ℝ} (hσ : 0 < σ) :
    ∃ h x, IsEquilibrium (μP α) (noise σ) 1 h x := by
  have := prob hα
  obtain ⟨F, hF, hfix⟩ := exists_fixed hα
  obtain ⟨x, e, _⟩ := equilibrium_of_fixed hα hF hfix
  have e' := e.scale hσ
  rw [← noise_eq_map] at e'
  exact ⟨_, _, e'⟩

/-- Competing insiders and a very heavy tail: no equilibrium. -/
theorem no_equilibrium_competition (hα : 1 < α) (h2 : α ≤ 1.0002) {N : ℕ} (hN : 2 ≤ N)
    {σ : ℝ} (hσ : 0 < σ) : ¬ ∃ h x, IsEquilibrium (μP α) (noise σ) N h x := by
  rintro ⟨h, x, e⟩
  have := prob hα
  have e' := e.scale (inv_pos.2 hσ)
  have : (noise σ).map (σ⁻¹ * ·) = γ := by
    rw [noise_eq_map, Measure.map_map (measurable_const_mul _) (measurable_const_mul _)]
    have : (σ⁻¹ * ·) ∘ (σ * ·) = (id : ℝ → ℝ) := by
      funext z; simp [hσ.ne']
    rw [this, Measure.map_id]
  rw [this] at e'
  exact no_equilibrium_std hα h2 hN e'

/-! Pareto values satisfy every hypothesis of the conjecture. -/

lemma unbounded (hα : 1 < α) (a : ℝ) : 0 < (μP α).real (Ioi a) := by
  have := prob hα
  refine lt_of_lt_of_le ?_ (measureReal_mono (Ioi_subset_Ioi (le_max_left a 1))
    (measure_ne_top _ _))
  rw [mass_Ioi hα (le_max_right _ _)]
  exact rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) _

lemma Ψp_pareto (hα : 1 < α) {a : ℝ} (ha : 1 ≤ a) : Ψp (μP α) a = ρ α * a := by
  have h0 : 0 < a := by linarith
  rw [Ψp, tail_Ioi hα ha, mass_Ioi hα ha, sub_eq_add_neg, rpow_add h0, rpow_one,
    ← mul_assoc, mul_div_assoc, div_self (rpow_pos_of_pos h0 _).ne', mul_one]

lemma slope_pareto (hα : 1 < α) : Tendsto (deriv (Ψp (μP α))) atTop (𝓝 (ρ α)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with a ha
  have h : Ψp (μP α) =ᶠ[𝓝 a] fun t => ρ α * t :=
    (eventually_gt_nhds ha).mono fun t ht => Ψp_pareto hα ht.le
  rw [h.deriv_eq]
  simp

lemma assumption_pareto (hα : 1 < α) : Assumption51 (μP α) 1 := by
  have hα0 : 0 < α := by linarith
  refine ⟨⟨fun a => -α * a ^ (-α - 1), ?_, fun a ha => ?_⟩, 1 / 2, by norm_num, ?_⟩
  · exact continuousOn_const.mul (continuousOn_id.rpow_const fun a (ha : 1 < a) =>
      Or.inl (by simp only [id_eq]; linarith))
  · have h : (fun t => (μP α).real (Ioi t)) =ᶠ[𝓝 a] fun t => t ^ (-α) :=
      (eventually_gt_nhds ha).mono fun t ht => mass_Ioi hα ht.le
    exact (hasDerivAt_rpow_const (Or.inl (by linarith))).congr_of_eventuallyEq h
  -- the lower end: `Ψ⁻'(1+) = 1/2`, by l'Hôpital twice
  have hp : ∀ (p a : ℝ), 0 < a → HasDerivAt (fun t : ℝ => t ^ p) (p * a ^ (p - 1)) a :=
    fun p a ha => hasDerivAt_rpow_const (Or.inl ha.ne')
  have hr : ∀ p : ℝ, Tendsto (fun t : ℝ => t ^ p) (𝓝[>] 1) (𝓝 1) := by
    intro p
    have := (continuousAt_rpow_const (1:ℝ) p (Or.inl one_ne_zero)).tendsto
    rw [one_rpow] at this
    exact this.mono_left nhdsWithin_le_nhds
  set N : ℝ → ℝ := fun a => α - 1 + a ^ (-α) - α * a ^ (-1 : ℝ) with hN
  set D : ℝ → ℝ := fun a => (1 - a ^ (-α)) ^ 2 with hD
  set N1 : ℝ → ℝ := fun a => a ^ (α - 1) - 1 with hN1
  set D1 : ℝ → ℝ := fun a => 2 * (1 - a ^ (-α)) with hD1
  have hlt : ∀ a : ℝ, 1 < a → 0 < 1 - a ^ (-α) := fun a ha => Pm_pos hα ha
  have h1 : Tendsto (fun a => N1 a / D1 a) (𝓝[>] 1) (𝓝 ((α - 1) / (2 * α))) := by
    refine HasDerivAt.lhopital_zero_nhdsGT (f' := fun a => (α - 1) * a ^ (α - 1 - 1))
      (g' := fun a => 2 * (α * a ^ (-α - 1))) ?_ ?_ ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with a (ha : 1 < a)
      exact (hp _ a (by linarith)).sub_const 1
    · filter_upwards [self_mem_nhdsWithin] with a (ha : 1 < a)
      have h := ((hp (-α) a (by linarith)).const_sub 1).const_mul 2
      refine h.congr_deriv ?_
      ring
    · filter_upwards [self_mem_nhdsWithin] with a (ha : 1 < a)
      exact (mul_pos two_pos (mul_pos hα0 (rpow_pos_of_pos (by linarith) _))).ne'
    · have := (hr (α - 1)).sub_const 1
      rwa [sub_self] at this
    · have := ((hr (-α)).const_sub 1).const_mul 2
      rwa [sub_self, mul_zero] at this
    · have := ((hr (α - 1 - 1)).const_mul (α - 1)).div
        (((hr (-α - 1)).const_mul α).const_mul 2)
        (by rw [mul_one]; positivity)
      simpa only [mul_one, Pi.div_def] using this
  have h2 : Tendsto (fun a => N a / D a) (𝓝[>] 1) (𝓝 ((α - 1) / (2 * α))) := by
    refine HasDerivAt.lhopital_zero_nhdsGT
      (f' := fun a => -α * a ^ (-α - 1) - α * (-1 * a ^ (-1 - 1 : ℝ)))
      (g' := fun a => 2 * (1 - a ^ (-α)) * (α * a ^ (-α - 1))) ?_ ?_ ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with a (ha : 1 < a)
      exact ((hp (-α) a (by linarith)).const_add (α - 1)).sub
        ((hp (-1) a (by linarith)).const_mul α)
    · filter_upwards [self_mem_nhdsWithin] with a (ha : 1 < a)
      have h := ((hp (-α) a (by linarith)).const_sub 1).pow 2
      refine h.congr_deriv ?_
      push_cast; ring
    · filter_upwards [self_mem_nhdsWithin] with a (ha : 1 < a)
      exact (mul_pos (mul_pos two_pos (hlt a ha))
        (mul_pos hα0 (rpow_pos_of_pos (by linarith) _))).ne'
    · have := ((hr (-α)).const_add (α - 1)).sub ((hr (-1)).const_mul α)
      have e : α - 1 + 1 - α * 1 = 0 := by ring
      rwa [e] at this
    · have := ((hr (-α)).const_sub 1).pow 2
      rwa [sub_self, zero_pow two_ne_zero] at this
    · refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with a (ha : 1 < a)
      have ha0 : 0 < a := by linarith
      have e1 : a ^ (α - 1) = a ^ (-1 - 1 : ℝ) / a ^ (-α - 1) := by
        rw [← rpow_sub ha0]; congr 1; ring
      have hA := (rpow_pos_of_pos ha0 (-α - 1)).ne'
      have hB := (hlt a ha).ne'
      simp only [hN1, hD1]
      rw [e1]
      field_simp
      ring
  have h3 : Tendsto (fun a => ρ α * a ^ (-α) * (N a / D a)) (𝓝[>] 1) (𝓝 (1 / 2)) := by
    have := ((hr (-α)).const_mul (ρ α)).mul h2
    have e : ρ α * 1 * ((α - 1) / (2 * α)) = 1 / 2 := by
      have : α - 1 ≠ 0 := by linarith
      rw [ρ]; field_simp
    rwa [e] at this
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 1 < a)
  have ha0 : 0 < a := by linarith
  have h : Ψm (μP α) =ᶠ[𝓝 a] fun t => ρ α * ((1 - t ^ (1 - α)) / (1 - t ^ (-α))) := by
    refine (eventually_gt_nhds ha).mono fun t ht => ?_
    rw [Ψm, tail_Iic hα ht.le, mass_Iic hα ht.le, Am, Pm]
    ring
  have hd := (((hp (1 - α) a ha0).const_sub 1).div ((hp (-α) a ha0).const_sub 1)
    (hlt a ha).ne').const_mul (ρ α)
  rw [h.deriv_eq]
  refine Eq.trans ?_ (hd.deriv).symm
  have e1 : a ^ (1 - α - 1) = a ^ (-α) := by congr 1; ring
  have e2 : a ^ (1 - α) = a ^ (-α) * a := by
    rw [← rpow_add_one ha0.ne']; congr 1; ring
  have e3 : a ^ (-α - 1) = a ^ (-α) / a := by rw [rpow_sub_one ha0.ne']
  have e4 : a ^ (-1 : ℝ) = a⁻¹ := rpow_neg_one a
  have hB := (hlt a ha).ne'
  simp only [hN, hD]
  rw [e1, e2, e3, e4]
  field_simp
  ring

/-- **The conjecture is false.** -/
theorem conjecture_false : ¬ Conjecture733 := by
  intro hc
  have hα : (1:ℝ) < 3 := by norm_num
  have := prob hα
  have hρ : ρ 3 = 3 / 2 := by norm_num [ρ]
  have h := hc (μP 3) 1 (ρ 3) 1 1 (integrable_id hα) (unbounded hα) (assumption_pareto hα)
    (slope_pareto hα) (by rw [hρ]; norm_num) le_rfl one_pos (pareto_equilibrium hα one_pos)
  rw [hρ] at h
  norm_num at h

end OrderBook

end

#print axioms OrderBook.conjecture_false
#print axioms OrderBook.pareto_equilibrium
#print axioms OrderBook.no_equilibrium_competition
