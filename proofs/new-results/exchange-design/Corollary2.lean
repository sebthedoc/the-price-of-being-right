/-
Rostek and Yoon, "Exchange Design and Efficiency", Econometrica 89(6), 2021, Corollary 2.
Separate exchanges, joint clearing and the inverse covariance matrix.

NOT ENCODED (prose): that a Bayesian Nash equilibrium in this linear class is a profile satisfying
`FOC` (article, pointwise optimisation and eq. (31), p. 2922), and conversely; that price impact is
`Lam` (eq. (30)); the Gaussian projection behind `FOC`; that "ex post" (footnote 17) is `ExPost`.
-/
import Mathlib

namespace ExchangeInv

open Matrix

variable {J ι : Type*} [Fintype J] [DecidableEq J] [Fintype ι]
variable {n : ι → Type*} [∀ e, Fintype (n e)] [∀ e, DecidableEq (n e)]

/-! ### Model

`J` assets, `ι` exchanges, exchange `e` clears the `n e` payoffs `(F e)ᵀ r`. A symmetric-across-traders
linear profile is `q e = a e - B e *ᵥ q0 - A e *ᵥ p e`. `I` traders, risk aversion `α`, payoff
covariance `S`, expected payoffs `δ`. `qbar` is the mean endowment. -/

variable (F : ∀ e, Matrix J (n e) ℝ) (I : ℕ) (α : ℝ) (S : Matrix J J ℝ) (δ m : J → ℝ)
variable (a : ∀ e, n e → ℝ) (B : ∀ e, Matrix (n e) J ℝ) (A : ∀ e, Matrix (n e) (n e) ℝ)

/-- Every exchange trades non-redundant claims and every asset is traded somewhere. -/
def Market : Prop :=
  (∀ e, Function.Injective (F e).mulVec) ∧ ∀ v : J → ℝ, (∀ e, (F e)ᵀ *ᵥ v = 0) → v = 0

/-- Downward sloping: invertible slope matrix with positive semidefinite symmetric part. -/
def Downward {k : Type*} [Fintype k] [DecidableEq k] (M : Matrix k k ℝ) : Prop :=
  M.det ≠ 0 ∧ (M + Mᵀ).PosSemidef

/-- Price impact: transpose of the Jacobian of inverse residual supply. -/
noncomputable def Lam (e : ι) : Matrix (n e) (n e) ℝ := (((I : ℝ) - 1) • (A e)ᵀ)⁻¹

/-- Market clearing price of exchange `e`. -/
noncomputable def price (e : ι) (qbar : J → ℝ) : n e → ℝ := (A e)⁻¹ *ᵥ (a e - B e *ᵥ qbar)

/-- Total trade is `D *ᵥ (qbar - q0)`. -/
def D : Matrix J J ℝ := ∑ e, F e * B e

/-- First-order conditions when, in exchange `e`, the trader expects the mean endowment to be
`Eq e q0 qbar`. -/
def Cond (Eq : ι → (J → ℝ) → (J → ℝ) → (J → ℝ)) : Prop :=
  ∀ (e : ι) (q0 qbar : J → ℝ),
    (F e)ᵀ *ᵥ (δ - (α • S) *ᵥ (q0 + D F B *ᵥ (Eq e q0 qbar - q0)))
      = price a B A e qbar + Lam I A e *ᵥ (B e *ᵥ (qbar - q0))

/-- `P` is the orthogonal projector on the row space of `M`. -/
def RowProj {k : Type*} [Fintype k] (M : Matrix k J ℝ) (P : Matrix J J ℝ) : Prop :=
  Pᵀ = P ∧ P * P = P ∧ M * P = M ∧ ∃ X : Matrix k J ℝ, P = Mᵀ * X

/-- Weight of the own endowment in the expected mean endowment. -/
noncomputable def σ0 (σcv σpv : ℝ) : ℝ := (σcv + σpv / I) / (σcv + σpv)

/-- Conditional mean of `qbar` given own endowment `q0` and the price of exchange `e`. -/
noncomputable def Ehat (σ : ℝ) (P : ι → Matrix J J ℝ) (e : ι) (q0 qbar : J → ℝ) : J → ℝ :=
  (m + σ • (q0 - m)) + P e *ᵥ (qbar - (m + σ • (q0 - m)))

/-- Uncontingent first-order conditions (Bayesian). -/
def FOC (σ : ℝ) : Prop :=
  ∃ P : ι → Matrix J J ℝ, (∀ e, RowProj (B e) (P e)) ∧ Cond F I α S δ a B A (Ehat m σ P)

/-- Ex post: the conditions hold with the realised trades. -/
def ExPost : Prop := Cond F I α S δ a B A (fun _ _ qbar => qbar)

/-- The allocation of one auction for all assets. -/
def Joint : Prop := D F B = (((I : ℝ) - 2) / ((I : ℝ) - 1)) • (1 : Matrix J J ℝ)

/-- The inverse covariance is a sum of positive definite blocks, one for each exchange. -/
def Splits : Prop :=
  ∃ C : ∀ e, Matrix (n e) (n e) ℝ, (∀ e, (C e).PosDef) ∧ ∑ e, F e * C e * (F e)ᵀ = (α • S)⁻¹

/-! ### Small lemmas -/

lemma mat_ext {k l : Type*} [Fintype l] [DecidableEq l] {M N : Matrix k l ℝ}
    (h : ∀ x : l → ℝ, M *ᵥ x = N *ᵥ x) : M = N := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [mulVec_single_one] using this

/-- `Fᵀ T` has a right inverse, so it can be cancelled on the right. -/
lemma cancel_FT {k : Type*} [Fintype k] [DecidableEq k] {G : Matrix J k ℝ} {T : Matrix J J ℝ}
    (hG : Function.Injective G.mulVec) (hT : T.det ≠ 0) {l : Type*} {M N : Matrix l k ℝ}
    (h : M * (Gᵀ * T) = N * (Gᵀ * T)) : M = N := by
  have hU : IsUnit (Gᵀ * G).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.2 h0
    have h1 : (G *ᵥ v) ⬝ᵥ (G *ᵥ v) = 0 := by
      have : v ⬝ᵥ ((Gᵀ * G) *ᵥ v) = 0 := by rw [hv0, dotProduct_zero]
      rwa [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at this
    exact hv (hG (by rw [dotProduct_self_eq_zero.1 h1, mulVec_zero]))
  have hR : (Gᵀ * T) * (T⁻¹ * G * (Gᵀ * G)⁻¹) = 1 := by
    simp only [Matrix.mul_assoc]
    rw [mul_nonsing_inv_cancel_left T _ (isUnit_iff_ne_zero.2 hT), ← Matrix.mul_assoc Gᵀ G,
      mul_nonsing_inv _ hU]
  have := congrArg (· * (T⁻¹ * G * (Gᵀ * G)⁻¹)) h
  simpa only [Matrix.mul_assoc M, Matrix.mul_assoc N, hR, Matrix.mul_one] using this

lemma Lam_eq {I : ℕ} (hI : 3 ≤ I) {A : ∀ e, Matrix (n e) (n e) ℝ} (e : ι) (h : (A e).det ≠ 0) :
    Lam I A e = ((I : ℝ) - 1)⁻¹ • ((A e)ᵀ)⁻¹ := by
  have h3 : (3 : ℝ) ≤ I := by exact_mod_cast hI
  have h1 : ((I : ℝ) - 1) ≠ 0 := by intro h0; linarith
  unfold Lam
  apply inv_eq_right_inv
  rw [smul_mul_smul_comm, mul_inv_cancel₀ h1,
    mul_nonsing_inv _ (by rwa [det_transpose, isUnit_iff_ne_zero]), one_smul]

lemma symm_of_posDef {T : Matrix J J ℝ} (h : T.PosDef) : Tᵀ = T := by
  have := h.isHermitian
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this

/-- Coefficients of `qbar` and of `q0` in first-order conditions with affine expectations. -/
lemma coeffs {F : ∀ e, Matrix J (n e) ℝ} {I : ℕ} {α : ℝ} {S : Matrix J J ℝ} {δ : J → ℝ}
    {a : ∀ e, n e → ℝ} {B : ∀ e, Matrix (n e) J ℝ} {A : ∀ e, Matrix (n e) (n e) ℝ}
    {Eq : ι → (J → ℝ) → (J → ℝ) → (J → ℝ)} (h : Cond F I α S δ a B A Eq)
    (e : ι) (c : J → ℝ) (U V : Matrix J J ℝ) (hE : ∀ q0 qbar, Eq e q0 qbar = c + U *ᵥ q0 + V *ᵥ qbar) :
    (F e)ᵀ * (α • S) * (D F B * V) = (A e)⁻¹ * B e - Lam I A e * B e ∧
    (F e)ᵀ * (α • S) * (1 + D F B * (U - 1)) = Lam I A e * B e := by
  have h00 := h e 0 0
  simp only [hE, price] at h00
  constructor
  · refine mat_ext fun x => ?_
    have hx := h e 0 x
    simp only [hE, price] at hx
    simp only [sub_mulVec, ← mulVec_mulVec]
    simp only [mulVec_sub, mulVec_add, mulVec_zero, add_zero, zero_add, sub_zero]
      at h00 hx ⊢
    linear_combination (norm := module) h00 - hx
  · refine mat_ext fun x => ?_
    have hx := h e x 0
    simp only [hE, price] at hx
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, add_mulVec, sub_mulVec,
      ← mulVec_mulVec]
    simp only [mulVec_sub, mulVec_add, mulVec_zero, mulVec_neg, add_zero, zero_add, sub_zero,
      zero_sub] at h00 hx ⊢
    linear_combination (norm := module) h00 - hx

/-- Common end of the proofs: `B = A Fᵀ T` and joint allocation give symmetric slopes and the
decomposition. -/
lemma conclude {F : ∀ e, Matrix J (n e) ℝ} {I : ℕ} (hI : 3 ≤ I) {α : ℝ} {S : Matrix J J ℝ}
    (hT : (α • S).PosDef) {B : ∀ e, Matrix (n e) J ℝ} {A : ∀ e, Matrix (n e) (n e) ℝ}
    (hA : ∀ e, Downward (A e)) (hB : ∀ e, B e = A e * ((F e)ᵀ * (α • S))) (hD : Joint F I B)
    (hs : ∀ e, (A e)ᵀ = A e) : Splits F α S := by
  have h3 : (3 : ℝ) ≤ I := by exact_mod_cast hI
  set κ : ℝ := ((I : ℝ) - 2) / ((I : ℝ) - 1) with hκ
  have hκ0 : 0 < κ := div_pos (by linarith) (by linarith)
  have hTd : (α • S).det ≠ 0 := hT.det_pos.ne'
  have hQ : (∑ e, F e * A e * (F e)ᵀ) * (α • S) = D F B := by
    rw [D, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun e _ => by rw [hB e]; simp only [Matrix.mul_assoc]
  have hQ' : ∑ e, F e * A e * (F e)ᵀ = κ • (α • S)⁻¹ := by
    have := congrArg (· * (α • S)⁻¹) (hQ.trans hD)
    simpa only [mul_nonsing_inv_cancel_right (α • S) _ (isUnit_iff_ne_zero.2 hTd), Matrix.smul_mul,
      Matrix.one_mul, ← hκ] using this
  refine ⟨fun e => κ⁻¹ • A e, fun e => ?_, ?_⟩
  · have h2 : (A e + (A e)ᵀ) = (2 : ℝ) • A e := by rw [hs e, two_smul]
    have hp : (A e).PosSemidef := by
      have := (hA e).2.smul (show (0:ℝ) ≤ 1/2 by norm_num)
      rwa [h2, smul_smul, show (1/2 : ℝ) * 2 = 1 by norm_num, one_smul] at this
    exact (hp.posDef_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 (hA e).1))).smul (inv_pos.2 hκ0)
  · simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [← Finset.smul_sum, hQ', smul_smul, inv_mul_cancel₀ hκ0.ne', one_smul]

/-! ### Theorem 2: an ex post equilibrium forces the decomposition (no symmetry of `A` assumed) -/

theorem splits_of_expost (hI : 3 ≤ I) (hS : S.PosDef) (hα : 0 < α) (hM : Market F)
    (hA : ∀ e, Downward (A e)) (h : ExPost F I α S δ a B A) :
    Joint F I B ∧ (∀ e, (A e)ᵀ = A e) ∧ Splits F α S := by
  have h3 : (3 : ℝ) ≤ I := by exact_mod_cast hI
  have hT : (α • S).PosDef := hS.smul hα
  have hTd : (α • S).det ≠ 0 := hT.det_pos.ne'
  have hTs : (α • S)ᵀ = α • S := symm_of_posDef hT
  set c : ℝ := ((I : ℝ) - 1)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 (by linarith)
  have hc1 : c < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hκ : ((I : ℝ) - 2) / ((I : ℝ) - 1) = 1 - c := by
    have : (I : ℝ) - 1 ≠ 0 := by intro h0; linarith
    rw [hc]; field_simp; ring
  set N : ∀ e, Matrix (n e) (n e) ℝ := fun e => ((A e)ᵀ)⁻¹ * A e with hN
  have key : ∀ e, B e = A e * ((F e)ᵀ * (α • S)) ∧
      (F e)ᵀ * (α • S) * (1 - D F B) = c • (N e * ((F e)ᵀ * (α • S))) := by
    intro e
    obtain ⟨h1, h2⟩ := coeffs h e 0 0 1 (by simp)
    rw [Matrix.mul_one] at h1
    rw [zero_sub, Matrix.mul_neg, Matrix.mul_one, ← sub_eq_add_neg] at h2
    have h4 : (F e)ᵀ * (α • S) = (A e)⁻¹ * B e := by
      rw [Matrix.mul_sub, Matrix.mul_one, h1] at h2
      have := eq_add_of_sub_eq h2
      rw [this]; abel
    have h5 : B e = A e * ((F e)ᵀ * (α • S)) := by
      rw [h4, mul_nonsing_inv_cancel_left (A e) _ (isUnit_iff_ne_zero.2 (hA e).1)]
    refine ⟨h5, ?_⟩
    rw [h2, Lam_eq hI e (hA e).1, ← hc, Matrix.smul_mul, hN]
    conv_lhs => rw [h5]
    simp only [Matrix.mul_assoc]
  set Q : Matrix J J ℝ := ∑ e, F e * A e * (F e)ᵀ with hQdef
  have hQD : D F B = Q * (α • S) := by
    rw [D, hQdef, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun e _ => by
      conv_lhs => rw [(key e).1]
      simp only [Matrix.mul_assoc]
  have hstep : ∀ e, (A e)ᵀ * ((F e)ᵀ * ((α • S) * Q)) = (A e)ᵀ * (F e)ᵀ - c • (A e * (F e)ᵀ) := by
    intro e
    have h1 : ((F e)ᵀ - (F e)ᵀ * (α • S) * Q) * (α • S) = (c • (N e * (F e)ᵀ)) * (α • S) := by
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc (N e), ← (key e).2, hQD, Matrix.mul_sub,
        Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    have h2 : (F e)ᵀ - (F e)ᵀ * (α • S) * Q = c • (N e * (F e)ᵀ) := by
      have := congrArg (· * (α • S)⁻¹) h1
      simpa only [mul_nonsing_inv_cancel_right (α • S) _ (isUnit_iff_ne_zero.2 hTd)] using this
    have h6 : (A e)ᵀ * N e = A e := by
      rw [hN]
      exact mul_nonsing_inv_cancel_left _ _ (by
        rw [det_transpose, isUnit_iff_ne_zero]; exact (hA e).1)
    have h7 := congrArg ((A e)ᵀ * ·) h2
    rw [Matrix.mul_sub, Matrix.mul_smul (A e)ᵀ c, ← Matrix.mul_assoc (A e)ᵀ (N e), h6] at h7
    rw [← h7, ← Matrix.mul_assoc (F e)ᵀ (α • S) Q]
    abel
  have hsum : Qᵀ * ((α • S) * Q) = Qᵀ - c • Q := by
    have hQt : Qᵀ = ∑ e, F e * (A e)ᵀ * (F e)ᵀ := by
      rw [hQdef, transpose_sum]
      exact Finset.sum_congr rfl fun e _ => by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    conv_lhs => rw [hQt, Matrix.sum_mul]
    rw [hQt, hQdef, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← hQdef, Matrix.mul_assoc, Matrix.mul_assoc, hstep e, Matrix.mul_sub, Matrix.mul_smul,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have hQs : Qᵀ = Q := by
    have h1 : (Qᵀ * ((α • S) * Q))ᵀ = Qᵀ * ((α • S) * Q) := by
      simp only [transpose_mul, transpose_transpose, hTs, Matrix.mul_assoc]
    rw [hsum, transpose_sub, transpose_smul, transpose_transpose] at h1
    have h2 : (1 + c) • (Qᵀ - Q) = 0 := by
      linear_combination (norm := module) -h1
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left (by linarith))
  have hQinj : ∀ v, Q *ᵥ v = 0 → v = 0 := by
    intro v hv
    refine hM.2 v fun e => ?_
    set x := (F e)ᵀ *ᵥ v with hx
    have h1 : (A e)ᵀ *ᵥ x = c • (A e *ᵥ x) := by
      have := congrArg (· *ᵥ v) (hstep e)
      simp only [sub_mulVec, smul_mulVec, ← mulVec_mulVec, hv, mulVec_zero, ← hx] at this
      exact sub_eq_zero.1 this.symm
    have h2 : x ⬝ᵥ (A e *ᵥ x) = 0 := by
      have h3' : x ⬝ᵥ ((A e)ᵀ *ᵥ x) = x ⬝ᵥ (A e *ᵥ x) := by
        rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
      rw [h1, dotProduct_smul, smul_eq_mul] at h3'
      have : (1 - c) * (x ⬝ᵥ (A e *ᵥ x)) = 0 := by linear_combination -h3'
      exact (mul_eq_zero.1 this).resolve_left (by linarith)
    have h4 : (A e + (A e)ᵀ) *ᵥ x = 0 := by
      refine (hA e).2.dotProduct_mulVec_zero_iff.1 ?_
      rw [star_trivial, add_mulVec, dotProduct_add, h1, dotProduct_smul, h2, smul_zero, add_zero]
    have h5 : (1 + c) • (A e *ᵥ x) = 0 := by
      rw [add_mulVec, h1] at h4
      rw [add_smul, one_smul]; exact h4
    have h6 : A e *ᵥ x = 0 := (smul_eq_zero.1 h5).resolve_left (by linarith)
    exact eq_zero_of_mulVec_eq_zero (hA e).1 h6
  have hQd : Q.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.2 h0
    exact hv (hQinj v hv0)
  have hTQ : (α • S) * Q = (1 - c) • (1 : Matrix J J ℝ) := by
    have h1 : Q * ((α • S) * Q) = Q * ((1 - c) • (1 : Matrix J J ℝ)) := by
      rw [hQs] at hsum
      rw [hsum, Matrix.mul_smul, Matrix.mul_one, sub_smul, one_smul]
    have := congrArg (Q⁻¹ * ·) h1
    simpa only [nonsing_inv_mul_cancel_left Q _ (isUnit_iff_ne_zero.2 hQd)] using this
  have hJ : Joint F I B := by
    unfold Joint
    rw [hκ, hQD]
    have h1 : Q * (α • S) = ((α • S) * Q)ᵀ := by rw [transpose_mul, hQs, hTs]
    rw [h1, hTQ, transpose_smul, transpose_one]
  have hAs : ∀ e, (A e)ᵀ = A e := by
    intro e
    have h1 : (1 : Matrix (n e) (n e) ℝ) * ((F e)ᵀ * (α • S)) = N e * ((F e)ᵀ * (α • S)) := by
      have h2 := (key e).2
      rw [show D F B = (1 - c) • (1 : Matrix J J ℝ) by rw [← hκ]; exact hJ] at h2
      have h3' : (1 : Matrix J J ℝ) - (1 - c) • 1 = c • 1 := by
        rw [sub_smul, one_smul]; abel
      rw [h3', Matrix.mul_smul, Matrix.mul_one] at h2
      rw [Matrix.one_mul]
      exact smul_right_injective _ hc0.ne' h2
    have h4 : N e = 1 := (cancel_FT (hM.1 e) hTd h1).symm
    have h5 := congrArg ((A e)ᵀ * ·) h4
    rw [hN] at h5
    simp only [Matrix.mul_one] at h5
    rw [mul_nonsing_inv_cancel_left _ _ (by
      rw [det_transpose, isUnit_iff_ne_zero]; exact (hA e).1)] at h5
    exact h5.symm
  exact ⟨hJ, hAs, conclude hI hT hA (fun e => (key e).1) hJ hAs⟩

/-! ### Theorem 3: the decomposition gives an equilibrium with the joint allocation -/

lemma exists_rowProj {k : Type*} [Fintype k] [DecidableEq k] (M : Matrix k J ℝ) :
    ∃ P : Matrix J J ℝ, RowProj M P := by
  set L : EuclideanSpace ℝ k →ₗ[ℝ] EuclideanSpace ℝ J := toEuclideanLin Mᵀ with hL
  set V := LinearMap.range L with hV
  set P : Matrix J J ℝ := toEuclideanLin.symm (V.starProjection : _ →ₗ[ℝ] _) with hP
  have hPL : toEuclideanLin P = (V.starProjection : _ →ₗ[ℝ] _) := by rw [hP]; simp
  have happ : ∀ x : J → ℝ, P *ᵥ x = (V.starProjection (WithLp.toLp 2 x)).ofLp := by
    intro x
    have := congrArg (fun f => (f (WithLp.toLp 2 x)).ofLp) hPL
    simpa [toLpLin_apply] using this
  have hsym : Pᵀ = P := by
    have h1 : (toEuclideanLin P).IsSymmetric := by
      rw [hPL]; exact V.starProjection_isSymmetric
    have h2 := isSymmetric_toEuclideanLin_iff.1 h1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h2
  have hidem : P * P = P := by
    refine mat_ext fun x => ?_
    rw [← mulVec_mulVec, happ, happ, WithLp.toLp_ofLp,
      V.starProjection_eq_self_iff.2 (V.starProjection_apply_mem _)]
  have hcol : ∀ j, ∃ y : k → ℝ, Mᵀ *ᵥ y = P *ᵥ Pi.single j 1 := by
    intro j
    obtain ⟨y, hy⟩ := V.starProjection_apply_mem (WithLp.toLp 2 (Pi.single j (1:ℝ)))
    refine ⟨y.ofLp, ?_⟩
    rw [happ, ← hy, hL, toLpLin_apply]
  choose y hy using hcol
  have hrange : P = Mᵀ * (Matrix.of fun i j => y j i) := by
    ext i j
    have := congrFun (hy j) i
    rw [mulVec_single_one] at this
    rw [show P i j = P.col j i from rfl, ← this]
    rfl
  have hfix : P * Mᵀ = Mᵀ := by
    refine mat_ext fun x => ?_
    have hm : WithLp.toLp 2 (Mᵀ *ᵥ x) ∈ V := ⟨WithLp.toLp 2 x, by rw [hL, toLpLin_apply]⟩
    rw [← mulVec_mulVec, happ, V.starProjection_eq_self_iff.2 hm]
  refine ⟨P, hsym, hidem, ?_, _, hrange⟩
  have := congrArg transpose hfix
  rwa [transpose_mul, transpose_transpose, hsym] at this

theorem exists_of_splits (hI : 3 ≤ I) (hS : S.PosDef) (hα : 0 < α) (h : Splits F α S) :
    ∃ (a : ∀ e, n e → ℝ) (B : ∀ e, Matrix (n e) J ℝ) (A : ∀ e, Matrix (n e) (n e) ℝ),
      (∀ e, Downward (A e)) ∧ (∀ e, (A e)ᵀ = A e) ∧ Joint F I B ∧ ExPost F I α S δ a B A ∧
      ∀ (σ : ℝ) (m : J → ℝ), FOC F I α S δ m a B A σ := by
  have h3 : (3 : ℝ) ≤ I := by exact_mod_cast hI
  have hT : (α • S).PosDef := hS.smul hα
  have hTd : (α • S).det ≠ 0 := hT.det_pos.ne'
  obtain ⟨C, hC, hsum⟩ := h
  set κ : ℝ := ((I : ℝ) - 2) / ((I : ℝ) - 1) with hκ
  have hκ0 : 0 < κ := div_pos (by linarith) (by linarith)
  set A : ∀ e, Matrix (n e) (n e) ℝ := fun e => κ • C e with hAd
  have hApd : ∀ e, (A e).PosDef := fun e => (hC e).smul hκ0
  have hAs : ∀ e, (A e)ᵀ = A e := fun e => symm_of_posDef (hApd e)
  have hAd0 : ∀ e, (A e).det ≠ 0 := fun e => (hApd e).det_pos.ne'
  have hdown : ∀ e, Downward (A e) := fun e => ⟨hAd0 e, by
    rw [hAs e]; exact (hApd e).posSemidef.add (hApd e).posSemidef⟩
  set B : ∀ e, Matrix (n e) J ℝ := fun e => A e * ((F e)ᵀ * (α • S)) with hBd
  set a : ∀ e, n e → ℝ := fun e => A e *ᵥ ((F e)ᵀ *ᵥ δ) with had
  have hJ : Joint F I B := by
    unfold Joint D
    have : ∑ e, F e * B e = κ • ((∑ e, F e * C e * (F e)ᵀ) * (α • S)) := by
      rw [Matrix.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [hBd, hAd, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      exact smul_comm _ _ _
    rw [this, hsum, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hTd), ← hκ]
  have hex : ExPost F I α S δ a B A := by
    intro e q0 qbar
    have hp : price a B A e qbar = (F e)ᵀ *ᵥ δ - ((F e)ᵀ * (α • S)) *ᵥ qbar := by
      simp only [price, had, hBd, ← mulVec_mulVec (M := A e), ← mulVec_sub]
      rw [mulVec_mulVec _ (A e)⁻¹, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hAd0 e)), one_mulVec]
    have hL : Lam I A e * B e = ((I : ℝ) - 1)⁻¹ • ((F e)ᵀ * (α • S)) := by
      rw [Lam_eq hI e (hAd0 e), hAs e, Matrix.smul_mul, hBd]
      simp only
      rw [nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 (hAd0 e))]
    rw [hp, mulVec_mulVec _ (Lam I A e), hL]
    rw [show D F B = κ • (1 : Matrix J J ℝ) from hJ]
    have hk : κ = 1 - ((I : ℝ) - 1)⁻¹ := by
      have : (I : ℝ) - 1 ≠ 0 := by intro h0; linarith
      rw [hκ]; field_simp; ring
    simp only [smul_mulVec, one_mulVec, mulVec_sub, mulVec_add, mulVec_smul, ← mulVec_mulVec, hk]
    module
  refine ⟨a, B, A, hdown, hAs, hJ, hex, fun σ m => ?_⟩
  choose P hP using fun e => exists_rowProj (B e)
  refine ⟨P, hP, fun e q0 qbar => ?_⟩
  have hFP : (F e)ᵀ * (α • S) * P e = (F e)ᵀ * (α • S) := by
    have h1 := (hP e).2.2.1
    have := congrArg ((A e)⁻¹ * ·) h1
    simp only [hBd, Matrix.mul_assoc] at this
    simpa only [nonsing_inv_mul_cancel_left (A e) _ (isUnit_iff_ne_zero.2 (hAd0 e)),
      Matrix.mul_assoc] using this
  have e1 : Ehat m σ P e q0 qbar - q0
      = (qbar - q0) - (1 - P e) *ᵥ (qbar - (m + σ • (q0 - m))) := by
    simp only [Ehat, sub_mulVec, one_mulVec]; abel
  have e2 : (F e)ᵀ * (α • S) * (1 - P e) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hFP, sub_self]
  have e3 : ∀ v : J → ℝ, (F e)ᵀ *ᵥ ((α • S) *ᵥ ((1 - P e) *ᵥ v)) = 0 := by
    intro v; rw [mulVec_mulVec, mulVec_mulVec, e2, zero_mulVec]
  have key : (F e)ᵀ *ᵥ ((α • S) *ᵥ (Ehat m σ P e q0 qbar - q0))
      = (F e)ᵀ *ᵥ ((α • S) *ᵥ (qbar - q0)) := by
    rw [e1, mulVec_sub (α • S), mulVec_sub (F e)ᵀ, e3, sub_zero]
  rw [← hex e q0 qbar]
  rw [show D F B = κ • (1 : Matrix J J ℝ) from hJ]
  simp only [smul_mulVec (b := κ), one_mulVec]
  rw [mulVec_sub (F e)ᵀ, mulVec_sub (F e)ᵀ, mulVec_add (α • S), mulVec_add (α • S),
    mulVec_smul (α • S), mulVec_smul (α • S), mulVec_add (F e)ᵀ, mulVec_add (F e)ᵀ,
    mulVec_smul (F e)ᵀ, mulVec_smul (F e)ᵀ, key]

/-! ### Theorem 1: an equilibrium with the joint allocation forces the decomposition -/

lemma sigma0_range (I : ℕ) (hI : 3 ≤ I) (σcv σpv : ℝ) (hcv : 0 ≤ σcv) (hpv : 0 < σpv) :
    0 ≤ σ0 I σcv σpv ∧ σ0 I σcv σpv < 1 := by
  have h3 : (3 : ℝ) ≤ I := by exact_mod_cast hI
  have h1 : σpv / I < σpv := div_lt_self hpv (by linarith)
  refine ⟨div_nonneg (add_nonneg hcv (div_nonneg hpv.le (by linarith))) (by linarith), ?_⟩
  unfold σ0
  rw [div_lt_one (by linarith)]
  linarith

/-- The first-order conditions (α) and (β) for uncontingent schedules. -/
lemma foc_coeffs {F : ∀ e, Matrix J (n e) ℝ} {I : ℕ} {α : ℝ} {S : Matrix J J ℝ} {δ m : J → ℝ}
    {a : ∀ e, n e → ℝ} {B : ∀ e, Matrix (n e) J ℝ} {A : ∀ e, Matrix (n e) (n e) ℝ} {σ : ℝ}
    {P : ι → Matrix J J ℝ} (h : Cond F I α S δ a B A (Ehat m σ P)) (e : ι) :
    (F e)ᵀ * (α • S) * (D F B * P e) = (A e)⁻¹ * B e - Lam I A e * B e ∧
    (F e)ᵀ * (α • S) * (1 + D F B * (σ • (1 - P e) - 1)) = Lam I A e * B e := by
  have := coeffs h e ((1 - σ) • m - P e *ᵥ ((1 - σ) • m)) (σ • (1 - P e)) (P e) (by
    intro q0 qbar
    simp only [Ehat, smul_mulVec, sub_mulVec, one_mulVec, mulVec_sub, mulVec_add, mulVec_smul]
    module)
  exact this

theorem splits_of_joint (hI : 3 ≤ I) (hS : S.PosDef) (hα : 0 < α) (hM : Market F)
    (hA : ∀ e, Downward (A e)) (σ : ℝ) (hσ0 : 0 ≤ σ) (h : FOC F I α S δ m a B A σ)
    (hJ : Joint F I B) : (∀ e, (A e)ᵀ = A e) ∧ Splits F α S := by
  have h3 : (3 : ℝ) ≤ I := by exact_mod_cast hI
  have hT : (α • S).PosDef := hS.smul hα
  have hTd : (α • S).det ≠ 0 := hT.det_pos.ne'
  set c : ℝ := ((I : ℝ) - 1)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 (by linarith)
  have hc1 : c < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hκ : ((I : ℝ) - 2) / ((I : ℝ) - 1) = 1 - c := by
    have : (I : ℝ) - 1 ≠ 0 := by intro h0; linarith
    rw [hc]; field_simp; ring
  have hD : D F B = (1 - c) • (1 : Matrix J J ℝ) := by rw [← hκ]; exact hJ
  obtain ⟨P, hP, hC⟩ := h
  have key : ∀ e, B e = A e * ((F e)ᵀ * (α • S)) ∧ (A e)ᵀ = A e := by
    intro e
    obtain ⟨h1, h2⟩ := foc_coeffs hC e
    obtain ⟨-, hPP, hBP, -⟩ := hP e
    set G := (F e)ᵀ * (α • S) with hG
    have h2' : G * (c • 1 + ((1 - c) * σ) • (1 - P e)) = Lam I A e * B e := by
      rw [← h2, hD]
      congr 1
      simp only [Matrix.smul_mul, Matrix.one_mul]
      module
    have hQP : (1 - P e) * P e = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
    have hBQ : B e * (1 - P e) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hBP, sub_self]
    have h4 : c • (G * P e) = Lam I A e * B e := by
      have := congrArg (· * P e) h2'
      simpa only [Matrix.mul_assoc, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, hQP,
        smul_zero, add_zero, Matrix.mul_smul, hBP] using this
    have hPQ : P e * (1 - P e) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
    have hQQ : (1 - P e) * (1 - P e) = 1 - P e := by
      rw [Matrix.sub_mul, Matrix.one_mul, hPQ, sub_zero]
    have h5 : G * (1 - P e) = 0 := by
      have h6 := congrArg (· * (1 - P e)) h2'
      simp only [Matrix.mul_assoc, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, hQQ, hBQ,
        Matrix.mul_zero, ← add_smul, Matrix.mul_smul] at h6
      exact (smul_eq_zero.1 h6).resolve_left (by
        have : 0 ≤ (1 - c) * σ := mul_nonneg (by linarith) hσ0
        linarith)
    have h7 : G * P e = G := by
      rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h5
      exact h5.symm
    have h8 : (A e)⁻¹ * B e = G := by
      rw [hD, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, h7, ← h4, h7] at h1
      have := eq_add_of_sub_eq h1.symm
      rw [this, ← add_smul, sub_add_cancel, one_smul]
    have h9 : B e = A e * G := by
      rw [← h8, mul_nonsing_inv_cancel_left (A e) _ (isUnit_iff_ne_zero.2 (hA e).1)]
    refine ⟨h9, ?_⟩
    have h10 : (1 : Matrix (n e) (n e) ℝ) * G = (((A e)ᵀ)⁻¹ * A e) * G := by
      rw [h7, Lam_eq hI e (hA e).1, ← hc, Matrix.smul_mul] at h4
      have := smul_right_injective _ hc0.ne' h4
      conv_rhs at this => rw [h9]
      rw [Matrix.one_mul, Matrix.mul_assoc]; exact this
    have h11 := congrArg ((A e)ᵀ * ·) (cancel_FT (hM.1 e) hTd h10)
    simp only [Matrix.mul_one] at h11
    rwa [mul_nonsing_inv_cancel_left _ _ (by
      rw [det_transpose, isUnit_iff_ne_zero]; exact (hA e).1)] at h11
  exact ⟨fun e => (key e).2, conclude hI hT hA (fun e => (key e).1) hJ (fun e => (key e).2)⟩

/-! ### Theorem 4: every pair of assets shares an exchange, symmetric price impacts -/

/-- Every pair of assets (also `k = l`) is listed together, as assets, in some exchange. -/
def Covers : Prop :=
  ∀ k l : J, ∃ (e : ι) (i j : n e), F e *ᵥ Pi.single i 1 = Pi.single k 1 ∧
    F e *ᵥ Pi.single j 1 = Pi.single l 1

theorem joint_of_pairs (hI : 3 ≤ I) (hS : S.PosDef) (hα : 0 < α) (hcov : Covers F)
    (hA : ∀ e, Downward (A e)) (hs : ∀ e, (A e)ᵀ = A e) (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (h : FOC F I α S δ m a B A σ) : Joint F I B := by
  have h3 : (3 : ℝ) ≤ I := by exact_mod_cast hI
  have hT : (α • S).PosDef := hS.smul hα
  have hTd : (α • S).det ≠ 0 := hT.det_pos.ne'
  have hTs : (α • S)ᵀ = α • S := symm_of_posDef hT
  set c : ℝ := ((I : ℝ) - 1)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 (by linarith)
  have hc1 : c < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hκ : ((I : ℝ) - 2) / ((I : ℝ) - 1) = 1 - c := by
    have : (I : ℝ) - 1 ≠ 0 := by intro h0; linarith
    rw [hc]; field_simp; ring
  set κ : ℝ := 1 - c with hκdef
  set μ : ℝ := 1 - (1 - σ) * κ with hμ
  have hμ0 : 0 < μ := by
    have : (1 - σ) * κ < 1 := by
      have h1 : (1 - σ) * κ ≤ 1 * κ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    linarith
  set E : Matrix J J ℝ := D F B - κ • 1 with hE
  set W : Matrix J J ℝ := 1 - (1 - σ) • D F B with hW
  set Q : Matrix J J ℝ := ∑ e, F e * A e * (F e)ᵀ with hQ
  obtain ⟨P, hP, hC⟩ := h
  have key : ∀ e, B e = μ⁻¹ • (A e * ((F e)ᵀ * (α • S) * W)) ∧
      (F e)ᵀ * (α • S) * E * (B e)ᵀ = 0 := by
    intro e
    obtain ⟨h1, h2⟩ := foc_coeffs hC e
    obtain ⟨hPt, hPP, hBP, -⟩ := hP e
    set G := (F e)ᵀ * (α • S) with hG
    have hPQ : P e * (1 - P e) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
    have hQP : (1 - P e) * P e = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
    have hQQ : (1 - P e) * (1 - P e) = 1 - P e := by
      rw [Matrix.sub_mul, Matrix.one_mul, hPQ, sub_zero]
    have hBQ : B e * (1 - P e) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hBP, sub_self]
    have hL : Lam I A e * B e = c • ((A e)⁻¹ * B e) := by
      rw [Lam_eq hI e (hA e).1, hs e, Matrix.smul_mul]
    have h4 : G * ((1 - D F B) * P e) = Lam I A e * B e := by
      have := congrArg (· * P e) h2
      have e1 : (1 + D F B * (σ • (1 - P e) - 1)) * P e = (1 - D F B) * P e := by
        simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, hPP, sub_self, smul_zero,
          Matrix.mul_zero]
        abel
      simpa only [Matrix.mul_assoc G, e1, Matrix.mul_assoc (Lam I A e), hBP] using this
    have h5 : G * (W * (1 - P e)) = 0 := by
      have := congrArg (· * (1 - P e)) h2
      have e1 : (1 + D F B * (σ • (1 - P e) - 1)) * (1 - P e) = W * (1 - P e) := by
        rw [hW, Matrix.add_mul, Matrix.sub_mul 1 ((1 - σ) • D F B), Matrix.mul_assoc,
          Matrix.sub_mul (σ • (1 - P e)), Matrix.smul_mul, Matrix.smul_mul, hQQ, Matrix.one_mul,
          Matrix.mul_sub (D F B), Matrix.mul_smul, sub_smul, one_smul]
        abel
      simpa only [Matrix.mul_assoc G, e1, Matrix.mul_assoc (Lam I A e), hBQ, Matrix.mul_zero]
        using this
    have h6 : G * P e = (A e)⁻¹ * B e := by
      have e1 : (1 - D F B) * P e + D F B * P e = P e := by
        rw [← Matrix.add_mul, sub_add_cancel, Matrix.one_mul]
      conv_lhs => rw [← e1, Matrix.mul_add, h4, h1]
      abel
    have h7 : G * (E * P e) = 0 := by
      have e1 : E * P e = c • P e - (1 - D F B) * P e := by
        rw [hE, hκdef, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
          sub_smul, one_smul]
        abel
      rw [e1, Matrix.mul_sub, Matrix.mul_smul, h4, hL, h6, sub_self]
    have hWE : W = μ • 1 - (1 - σ) • E := by
      rw [hW, hE, hμ]; module
    have h8 : G * (W * P e) = μ • (G * P e) := by
      rw [hWE, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_smul, h7, smul_zero, sub_zero]
    have h9 : G * W = μ • (G * P e) := by
      have e1 : W = W * P e + W * (1 - P e) := by
        rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
      conv_lhs => rw [e1, Matrix.mul_add, h8, h5, add_zero]
    refine ⟨?_, ?_⟩
    · rw [h9, h6, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hμ0.ne', one_smul,
        mul_nonsing_inv_cancel_left (A e) _ (isUnit_iff_ne_zero.2 (hA e).1)]
    · have e1 : (B e)ᵀ = P e * (B e)ᵀ := by
        conv_lhs => rw [← hBP, transpose_mul, hPt]
      rw [e1, ← Matrix.mul_assoc, Matrix.mul_assoc G E, h7, Matrix.zero_mul]
  have hDW : μ • D F B = Q * (α • S) * W := by
    rw [D, Finset.smul_sum, hQ, Matrix.sum_mul, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    conv_lhs => rw [(key e).1]
    rw [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hμ0.ne', one_smul]
    simp only [Matrix.mul_assoc]
  have hEM : E = (Q * (α • S) - κ • 1) * W := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, ← hDW, hE, hW, hμ]
    module
  have hblock : ∀ e, (F e)ᵀ * ((α • S) * E * Wᵀ * (α • S)) * F e = 0 := by
    intro e
    have h1 := (key e).2
    have e1 : (B e)ᵀ = μ⁻¹ • (Wᵀ * (α • S) * F e * A e) := by
      conv_lhs => rw [(key e).1]
      simp only [transpose_smul, transpose_mul, transpose_transpose, hTs, hs e, Matrix.mul_assoc]
    rw [e1, Matrix.mul_smul] at h1
    have h2 := (smul_eq_zero.1 h1).resolve_left (inv_ne_zero hμ0.ne')
    have h4 := congrArg (· * (A e)⁻¹) h2
    simp only [Matrix.zero_mul] at h4
    have e2 : (F e)ᵀ * (α • S) * E * (Wᵀ * (α • S) * F e * A e)
        = (F e)ᵀ * ((α • S) * E * Wᵀ * (α • S)) * F e * A e := by
      simp only [Matrix.mul_assoc]
    rw [e2, mul_nonsing_inv_cancel_right (A e) _ (isUnit_iff_ne_zero.2 (hA e).1)] at h4
    exact h4
  have hZ : (α • S) * E * Wᵀ * (α • S) = 0 := by
    ext k l
    obtain ⟨e, i, j, hi, hj⟩ := hcov k l
    have entry : ∀ M : Matrix J J ℝ,
        (Pi.single i 1 : n e → ℝ) ⬝ᵥ (((F e)ᵀ * M * F e) *ᵥ Pi.single j 1) = M k l := by
      intro M
      rw [← mulVec_mulVec, ← mulVec_mulVec, hj, dotProduct_mulVec, vecMul_transpose, hi,
        single_dotProduct, one_mul, mulVec_single_one]
      rfl
    rw [← entry ((α • S) * E * Wᵀ * (α • S)), hblock e, zero_mulVec, dotProduct_zero,
      Matrix.zero_apply]
  have hEW : E * Wᵀ = 0 := by
    have h1 := congrArg (fun M => (α • S)⁻¹ * M * (α • S)⁻¹) hZ
    simp only [Matrix.mul_zero, Matrix.zero_mul] at h1
    have e2 : (α • S) * E * Wᵀ * (α • S) = (α • S) * (E * Wᵀ * (α • S)) := by
      simp only [Matrix.mul_assoc]
    rwa [e2, nonsing_inv_mul_cancel_left (α • S) _ (isUnit_iff_ne_zero.2 hTd),
      mul_nonsing_inv_cancel_right (α • S) _ (isUnit_iff_ne_zero.2 hTd)] at h1
  have hEE : E * Eᵀ = 0 := by
    have : Eᵀ = Wᵀ * (Q * (α • S) - κ • 1)ᵀ := by conv_lhs => rw [hEM, transpose_mul]
    rw [this, ← Matrix.mul_assoc, hEW, Matrix.zero_mul]
  have hE0 : E = 0 := by
    apply self_mul_conjTranspose_eq_zero.1
    rwa [conjTranspose_eq_transpose_of_trivial]
  unfold Joint
  rw [hκ]
  exact sub_eq_zero.1 hE0

/-! ### The two examples -/

/-- Selection matrix: exchange with the assets `f 0`, `f 1`. -/
def sel (f : Fin 2 → Fin 3) : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun k i => if k = f i then 1 else 0

lemma sel_inj (f : Fin 2 → Fin 3) (hf : Function.Injective f) :
    Function.Injective (sel f).mulVec := by
  have h : ∀ (x : Fin 2 → ℝ) i, (sel f *ᵥ x) (f i) = x i := by
    intro x i
    simp [sel, mulVec, dotProduct, hf.eq_iff]
  intro x y hxy
  funext i
  rw [← h x i, ← h y i, hxy]

lemma sel_single (f : Fin 2 → Fin 3) (i : Fin 2) : sel f *ᵥ Pi.single i 1 = Pi.single (f i) 1 := by
  funext k
  rw [mulVec_single_one]
  simp [sel, col, Pi.single_apply]

lemma posDef_two (a b d : ℝ) (ha : 0 < a) (h : 0 < a * d - b ^ 2) : (!![a, b; b, d]).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · have e : star x ⬝ᵥ (!![a, b; b, d] *ᵥ x)
        = a * (x 0 + b / a * x 1) ^ 2 + (a * d - b ^ 2) / a * x 1 ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two]
      field_simp; ring
    rw [e]
    have h2 : 0 < (a * d - b ^ 2) / a := div_pos h ha
    rcases eq_or_ne (x 1) 0 with h1 | h1
    · have h0 : x 0 ≠ 0 := fun h0 => hx (by funext i; fin_cases i <;> assumption)
      rw [h1]
      simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_pos ha (by positivity)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sq_nonneg _)) (mul_pos h2 (by positivity))

/-- Exchanges `{1,2}`, `{2,3}`, `{1,3}`. -/
def pairs : Fin 3 → Fin 2 → Fin 3 := ![![0, 1], ![1, 2], ![0, 2]]
/-- Exchanges `{1,2}`, `{2,3}`. -/
def chain : Fin 2 → Fin 2 → Fin 3 := ![![0, 1], ![1, 2]]

def Seq (r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, r, r; r, 1, r; r, r, 1]
def Sch (r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, r, r ^ 2; r, 1, r; r ^ 2, r, 1]

lemma posDef_of_squares {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : Mᵀ = M) (s t p q u : ℝ)
    (hp : 0 < p) (hq : 0 < q)
    (h : ∀ x : Fin 3 → ℝ, x ⬝ᵥ (M *ᵥ x)
      = (x 0 + s * x 1 + t * x 2) ^ 2 + p * (x 1 + u * x 2) ^ 2 + q * x 2 ^ 2) : M.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hM]
  · rw [star_trivial, h]
    by_contra hc
    push Not at hc
    have n1 := sq_nonneg (x 0 + s * x 1 + t * x 2)
    have n2 := mul_nonneg hp.le (sq_nonneg (x 1 + u * x 2))
    have n3 := mul_nonneg hq.le (sq_nonneg (x 2))
    have h2 : x 2 = 0 := by
      have : q * x 2 ^ 2 = 0 := by linarith
      simpa [hq.ne'] using this
    have h1 : x 1 = 0 := by
      have : p * (x 1 + u * x 2) ^ 2 = 0 := by linarith
      simpa [hp.ne', h2] using this
    have h0 : x 0 = 0 := by
      have : (x 0 + s * x 1 + t * x 2) ^ 2 = 0 := by linarith
      simpa [h1, h2] using this
    exact hx (by funext i; fin_cases i <;> assumption)

lemma Seq_posDef (r : ℝ) (h1 : -(1/2) < r) (h2 : r < -(1/3)) : (Seq r).PosDef := by
  have a1 : 0 < 1 - r ^ 2 := by nlinarith
  have a2 : 0 < 1 + r := by linarith
  refine posDef_of_squares ?_ r r (1 - r ^ 2) ((1 - r) * (1 + 2 * r) / (1 + r)) (r / (1 + r)) a1
    (div_pos (mul_pos (by linarith) (by linarith)) a2) fun x => ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Seq]
  · simp [Seq, dotProduct, mulVec, Fin.sum_univ_three]
    field_simp; ring

lemma Sch_posDef (r : ℝ) (h : |r| < 1) : (Sch r).PosDef := by
  have a1 : 0 < 1 - r ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one r).2 h; linarith
  refine posDef_of_squares ?_ r (r ^ 2) (1 - r ^ 2) (1 - r ^ 2) r a1 a1 fun x => ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Sch]
  · simp [Sch, dotProduct, mulVec, Fin.sum_univ_three]
    ring

lemma market_of (f : ι → Fin 2 → Fin 3) (hf : ∀ e, Function.Injective (f e))
    (hcov : ∀ k, ∃ e i, f e i = k) : Market (fun e => sel (f e)) := by
  refine ⟨fun e => sel_inj _ (hf e), fun v hv => funext fun k => ?_⟩
  obtain ⟨e, i, hk⟩ := hcov k
  have := congrFun (hv e) i
  simpa [sel, mulVec, dotProduct, transpose_apply, hk] using this

lemma pairs_inj (e : Fin 3) : Function.Injective (pairs e) := by
  fin_cases e <;> decide

lemma chain_inj (e : Fin 2) : Function.Injective (chain e) := by
  fin_cases e <;> decide

/-! ### Theorem 5: three pair exchanges, correlation in `(-1/2, -1/3)` -/

theorem no_splits_pairs (r α : ℝ) (h1 : -(1/2) < r) (h2 : r < -(1/3)) (hα : 0 < α) :
    ¬ Splits (fun e => sel (pairs e)) α (Seq r) := by
  rintro ⟨C, hC, hsum⟩
  have hTd : (α • Seq r).det ≠ 0 := ((Seq_posDef r h1 h2).smul hα).det_pos.ne'
  set Y : Matrix (Fin 3) (Fin 3) ℝ := !![1, -1, -1; -1, 1, -1; -1, -1, 1] with hY
  have hnonneg : 0 ≤ trace (Y * ∑ e, sel (pairs e) * C e * (sel (pairs e))ᵀ) := by
    rw [Matrix.mul_sum, trace_sum]
    refine Finset.sum_nonneg fun e _ => ?_
    have hF : (sel (pairs e))ᵀ * Y * sel (pairs e) = !![1, -1; -1, 1] := by
      ext i j
      fin_cases e <;> fin_cases i <;> fin_cases j <;>
        simp [hY, sel, pairs, Matrix.mul_apply, Fin.sum_univ_three]
    have e1 : trace (Y * (sel (pairs e) * C e * (sel (pairs e))ᵀ))
        = (![1, -1] : Fin 2 → ℝ) ⬝ᵥ (C e *ᵥ ![1, -1]) := by
      rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hF]
      simp [trace, Fin.sum_univ_two, dotProduct, mulVec, vecMul]
      ring
    rw [e1]
    have := (hC e).posSemidef.dotProduct_mulVec_nonneg (![1, -1] : Fin 2 → ℝ)
    rwa [star_trivial] at this
  rw [hsum] at hnonneg
  have hden : 0 < α * ((1 - r) * (1 + 2 * r)) :=
    mul_pos hα (mul_pos (by linarith) (by linarith))
  have hinv : (α • Seq r)⁻¹ = (α * ((1 - r) * (1 + 2 * r)))⁻¹ •
      !![1 + r, -r, -r; -r, 1 + r, -r; -r, -r, 1 + r] := by
    apply inv_eq_right_inv
    have hprod : Seq r * !![1 + r, -r, -r; -r, 1 + r, -r; -r, -r, 1 + r]
        = ((1 - r) * (1 + 2 * r)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Seq, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> ring
    rw [smul_mul_smul_comm, hprod, smul_smul,
      show α * (α * ((1 - r) * (1 + 2 * r)))⁻¹ * ((1 - r) * (1 + 2 * r)) = 1 by
        have a : (1 - r) ≠ 0 := by intro h; linarith
        have b : (1 + 2 * r) ≠ 0 := by intro h; linarith
        field_simp
        exact div_self (by intro h; linarith), one_smul]
  have htr : trace (Y * !![1 + r, -r, -r; -r, 1 + r, -r; -r, -r, 1 + r]) = 3 + 9 * r := by
    simp [hY, trace, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  rw [hinv, Matrix.mul_smul, trace_smul, htr, smul_eq_mul] at hnonneg
  have : (α * ((1 - r) * (1 + 2 * r)))⁻¹ * (3 + 9 * r) < 0 :=
    mul_neg_of_pos_of_neg (inv_pos.2 hden) (by linarith)
  linarith

/-! ### Theorem 6: the chain -/

theorem chain_splits (r α : ℝ) (h : |r| < 1) (hα : 0 < α) :
    Splits (fun e => sel (chain e)) α (Sch r) := by
  have a1 : 0 < 1 - r ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one r).2 h; linarith
  set w : ℝ := (α * (1 - r ^ 2))⁻¹ with hw
  have hw0 : 0 < w := inv_pos.2 (mul_pos hα a1)
  set C : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![w • !![1, -r; -r, (1 + r ^ 2) / 2], w • !![(1 + r ^ 2) / 2, -r; -r, 1]] with hC
  refine ⟨C, fun e => ?_, ?_⟩
  · fin_cases e
    · exact (posDef_two _ _ _ one_pos (by nlinarith)).smul hw0
    · exact (posDef_two _ _ _ (by positivity) (by nlinarith)).smul hw0
  · symm
    apply inv_eq_right_inv
    have hsum : ∑ e, sel (chain e) * C e * (sel (chain e))ᵀ
        = w • !![1, -r, 0; -r, 1 + r ^ 2, -r; 0, -r, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hC, sel, chain, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply] <;> ring
    have hprod : Sch r * !![1, -r, 0; -r, 1 + r ^ 2, -r; 0, -r, 1]
        = (1 - r ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Sch, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> ring
    rw [hsum, smul_mul_smul_comm, hprod, smul_smul,
      show α * w * (1 - r ^ 2) = 1 by rw [hw]; field_simp, one_smul]

/-! ### The two failures of Corollary 2 -/

/-- Condition (iii): every imperfectly correlated pair of assets shares an exchange.
(Unit variances in both examples, so `S k l` is the correlation.) -/
def CondIII (f : ι → Fin 2 → Fin 3) (S : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ k l, k ≠ l → 0 < |S k l| → |S k l| < 1 → ∃ e, (∃ i, f e i = k) ∧ (∃ j, f e j = l)

/-- Condition (ii): there is an ex post equilibrium (linear, identical across traders). -/
def CondII (f : ι → Fin 2 → Fin 3) (I : ℕ) (α : ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (δ : Fin 3 → ℝ) : Prop :=
  ∃ (a : ι → Fin 2 → ℝ) (B : ι → Matrix (Fin 2) (Fin 3) ℝ) (A : ι → Matrix (Fin 2) (Fin 2) ℝ),
    (∀ e, Downward (A e)) ∧ ExPost (fun e => sel (f e)) I α S δ a B A

/-- The hypothesis of Corollary 2 and more: positive definite, unit variances, every pair
imperfectly correlated. -/
def Imperfect (S : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  S.PosDef ∧ (∀ k, S k k = 1) ∧ ∀ k l, k ≠ l → 0 < |S k l| ∧ |S k l| < 1

/-- **(iii) does not imply (ii).** -/
theorem corollary2_iii_not_imp_ii (r α : ℝ) (h1 : -(1/2) < r) (h2 : r < -(1/3)) (hα : 0 < α)
    (I : ℕ) (hI : 3 ≤ I) (δ : Fin 3 → ℝ) :
    Imperfect (Seq r) ∧ CondIII pairs (Seq r) ∧ ¬ CondII pairs I α (Seq r) δ := by
  have hr : 0 < |r| ∧ |r| < 1 :=
    ⟨abs_pos.2 (by intro h; linarith), abs_lt.2 ⟨by linarith, by linarith⟩⟩
  refine ⟨⟨Seq_posDef r h1 h2, fun k => by fin_cases k <;> simp [Seq], fun k l hkl => ?_⟩, ?_, ?_⟩
  · have : Seq r k l = r := by
      fin_cases k <;> fin_cases l <;> simp [Seq] at hkl ⊢
    rw [this]; exact hr
  · intro k l hkl _ _
    have : ∀ k l : Fin 3, k ≠ l → ∃ e, (∃ i, pairs e i = k) ∧ ∃ j, pairs e j = l := by
      unfold pairs; decide
    exact this k l hkl
  · rintro ⟨a, B, A, hA, hex⟩
    have hM : Market (fun e => sel (pairs e)) :=
      market_of pairs pairs_inj (by unfold pairs; decide)
    exact no_splits_pairs r α h1 h2 hα
      (splits_of_expost _ I α (Seq r) δ a B A hI (Seq_posDef r h1 h2) hα hM hA hex).2.2

/-- **In the same market there is no Bayesian equilibrium with symmetric price impacts.** -/
theorem no_symmetric_equilibrium_pairs (r α : ℝ) (h1 : -(1/2) < r) (h2 : r < -(1/3)) (hα : 0 < α)
    (I : ℕ) (hI : 3 ≤ I) (δ m : Fin 3 → ℝ) (σcv σpv : ℝ) (hcv : 0 ≤ σcv) (hpv : 0 < σpv) :
    ¬ ∃ (a : Fin 3 → Fin 2 → ℝ) (B : Fin 3 → Matrix (Fin 2) (Fin 3) ℝ)
      (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ), (∀ e, Downward (A e)) ∧ (∀ e, (A e)ᵀ = A e) ∧
      FOC (fun e => sel (pairs e)) I α (Seq r) δ m a B A (σ0 I σcv σpv) := by
  rintro ⟨a, B, A, hA, hs, h⟩
  obtain ⟨s0, s1⟩ := sigma0_range I hI σcv σpv hcv hpv
  have hM : Market (fun e => sel (pairs e)) := market_of pairs pairs_inj (by unfold pairs; decide)
  have hS := Seq_posDef r h1 h2
  have hcov : Covers (fun e => sel (pairs e)) := by
    intro k l
    have : ∀ k l : Fin 3, ∃ e i j, pairs e i = k ∧ pairs e j = l := by unfold pairs; decide
    obtain ⟨e, i, j, hi, hj⟩ := this k l
    exact ⟨e, i, j, by rw [sel_single, hi], by rw [sel_single, hj]⟩
  have hJ := joint_of_pairs _ I α (Seq r) δ m a B A hI hS hα hcov hA hs _ s0 s1 h
  exact no_splits_pairs r α h1 h2 hα
    (splits_of_joint _ I α (Seq r) δ m a B A hI hS hα hM hA _ s0 h hJ).2

/-- **(ii) does not imply (iii).** The ex post profile also has the joint clearing allocation and
satisfies the Bayesian first-order conditions. -/
theorem corollary2_ii_not_imp_iii (r α : ℝ) (h0 : r ≠ 0) (h : |r| < 1) (hα : 0 < α)
    (I : ℕ) (hI : 3 ≤ I) (δ : Fin 3 → ℝ) :
    Imperfect (Sch r) ∧ CondII chain I α (Sch r) δ ∧ ¬ CondIII chain (Sch r) ∧
    ∃ (a : Fin 2 → Fin 2 → ℝ) (B : Fin 2 → Matrix (Fin 2) (Fin 3) ℝ)
      (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ), (∀ e, Downward (A e)) ∧ (∀ e, (A e)ᵀ = A e) ∧
      Joint (fun e => sel (chain e)) I B ∧
      ∀ (σ : ℝ) (m : Fin 3 → ℝ), FOC (fun e => sel (chain e)) I α (Sch r) δ m a B A σ := by
  have hr : 0 < |r| := abs_pos.2 h0
  have hr2 : 0 < |r ^ 2| ∧ |r ^ 2| < 1 := by
    rw [abs_pow]
    exact ⟨by positivity, pow_lt_one₀ (abs_nonneg r) h two_ne_zero⟩
  have hS := Sch_posDef r h
  obtain ⟨a, B, A, hA, hs, hJ, hex, hfoc⟩ :=
    exists_of_splits _ I α (Sch r) δ hI hS hα (chain_splits r α h hα)
  refine ⟨⟨hS, fun k => by fin_cases k <;> simp [Sch], fun k l hkl => ?_⟩, ⟨a, B, A, hA, hex⟩,
    fun h3 => ?_, a, B, A, hA, hs, hJ, hfoc⟩
  · have : Sch r k l = r ∨ Sch r k l = r ^ 2 := by
      fin_cases k <;> fin_cases l <;> simp [Sch] at hkl ⊢
    rcases this with e | e <;> rw [e]
    · exact ⟨hr, h⟩
    · exact hr2
  · have h02 : Sch r 0 2 = r ^ 2 := by simp [Sch]
    obtain ⟨e, ⟨i, hi⟩, ⟨j, hj⟩⟩ := h3 0 2 (by decide) (h02 ▸ hr2.1) (h02 ▸ hr2.2)
    have : ∀ e : Fin 2, ∀ i j, ¬ (chain e i = 0 ∧ chain e j = 2) := by unfold chain; decide
    exact this e i j ⟨hi, hj⟩

end ExchangeInv

#print axioms ExchangeInv.splits_of_expost
#print axioms ExchangeInv.splits_of_joint
#print axioms ExchangeInv.exists_of_splits
#print axioms ExchangeInv.joint_of_pairs
#print axioms ExchangeInv.no_splits_pairs
#print axioms ExchangeInv.chain_splits
#print axioms ExchangeInv.corollary2_iii_not_imp_ii
#print axioms ExchangeInv.no_symmetric_equilibrium_pairs
#print axioms ExchangeInv.corollary2_ii_not_imp_iii
