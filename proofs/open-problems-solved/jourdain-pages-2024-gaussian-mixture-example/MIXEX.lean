import Mathlib

/-!
A three-component example for the conditions (1.5), (1.6), (1.7) of
Jourdain and Pagès, "Convex comparison of Gaussian mixtures" (arXiv 2410.07958v1, p. 3).

Dimension 2, weights 1/3, `S_i = u_i u_iᵀ + ε I` with `u_i` three unit vectors at 120 degrees,
target `S = (1/3 + ε) I`.

* (1.7) holds for every `ε ≥ 0`                        (`cond17`)
* (1.5) holds for `t • I` iff `t ≤ (√(1+ε)+√ε)²/4`     (`cond15_iff`)
* so (1.5) holds for `S` iff `ε ≥ 1/24`                (`cond15_target_iff`)
* (1.6) fails for `0 ≤ ε ≤ 1/3600`                     (`not_cond16`)
-/

noncomputable section

namespace MIXEX

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder NNReal

/-- Three unit vectors at angles 0, 120, 240 degrees. -/
def u : Fin 3 → Fin 2 → ℝ := ![![1, 0], ![-1/2, √3/2], ![-1/2, -(√3/2)]]

/-- `nrm i` is `u i` turned by 90 degrees. -/
def nrm : Fin 3 → Fin 2 → ℝ := ![![0, 1], ![-(√3/2), -1/2], ![√3/2, -1/2]]

/-- The component covariances `u_i u_iᵀ + ε I`. -/
def Scov (ε : ℝ) (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ := vecMulVec (u i) (u i) + ε • 1

/-- The isotropic target `t I`. -/
def Starg (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := t • 1

/-- The block row `(p_1 I, p_2 I, p_3 I)` with `p_i = 1/3`. -/
def Amat : Matrix (Fin 2) (Fin 3 × Fin 2) ℝ := Matrix.of fun a q => if q.2 = a then 1/3 else 0

/-- Condition (1.5) with `n = 3`, `d = 2`, `p_i = 1/3`. -/
def Cond15 (S : Matrix (Fin 2) (Fin 2) ℝ) (M : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ Γ : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ, Γ.PosSemidef ∧
    (∀ i a b, Γ (i, a) (i, b) = M i a b) ∧ (Amat * Γ * Amatᵀ - S).PosSemidef

/-- Condition (1.7) with `n = 3`, `d = 2`, `p_i = 1/3`. -/
def Cond17 (S : Matrix (Fin 2) (Fin 2) ℝ) (M : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ v : Fin 2 → ℝ, √(v ⬝ᵥ S *ᵥ v) ≤ ∑ i, (1/3 : ℝ) * √(v ⬝ᵥ M i *ᵥ v)

abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Condition (1.6) with `n = 3`, `d = 2`, `p_i = 1/3`: the convex order, over all centred shifts. -/
def Cond16 (S : Matrix (Fin 2) (Fin 2) ℝ) (M : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ x : Fin 3 → E2, ∑ i, (1/3 : ℝ) • x i = 0 →
    ∀ f : E2 → ℝ, ConvexOn ℝ Set.univ f → Integrable f (multivariateGaussian 0 S) →
      (∀ i, Integrable f (multivariateGaussian (x i) (M i))) →
      ∫ z, f z ∂(multivariateGaussian 0 S) ≤
        ∑ i, (1/3 : ℝ) * ∫ z, f z ∂(multivariateGaussian (x i) (M i))

lemma sqrt3_sq : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)

/-! ### (1.7) -/

lemma quad_Scov (ε : ℝ) (i : Fin 3) (v : Fin 2 → ℝ) :
    v ⬝ᵥ Scov ε i *ᵥ v = (u i 0 * v 0 + u i 1 * v 1) ^ 2 + ε * (v 0 ^ 2 + v 1 ^ 2) := by
  simp [Scov, dotProduct, mulVec, Fin.sum_univ_two, vecMulVec_apply]
  ring

lemma quad_Starg (t : ℝ) (v : Fin 2 → ℝ) : v ⬝ᵥ Starg t *ᵥ v = t * (v 0 ^ 2 + v 1 ^ 2) := by
  simp [Starg, dotProduct, mulVec, Fin.sum_univ_two]
  ring

theorem cond17 (ε : ℝ) (hε : 0 ≤ ε) : Cond17 (Starg (1/3 + ε)) (Scov ε) := by
  intro v
  set N : ℝ := v 0 ^ 2 + v 1 ^ 2 with hN
  have hN0 : 0 ≤ N := by positivity
  set a : Fin 3 → ℝ := fun i => u i 0 * v 0 + u i 1 * v 1 with ha
  have h0 : a 0 + a 1 + a 2 = 0 := by simp [ha, u]; ring
  have h2 : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 3 / 2 * N := by
    simp [ha, u, hN]
    linear_combination (v 1 ^ 2 / 2) * sqrt3_sq
  have habs : 3 * N ≤ (|a 0| + |a 1| + |a 2|) ^ 2 := by
    have h3 : |a 0 * a 1 + a 0 * a 2 + a 1 * a 2|
        ≤ |a 0| * |a 1| + |a 0| * |a 2| + |a 1| * |a 2| := by
      simp only [← abs_mul]
      exact abs_add_three _ _ _
    have h4 : a 0 * a 1 + a 0 * a 2 + a 1 * a 2 = -(3 / 4 * N) := by
      have : (a 0 + a 1 + a 2) ^ 2 = 0 := by rw [h0]; ring
      nlinarith
    rw [h4, abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ 3 / 4 * N)] at h3
    nlinarith [sq_abs (a 0), sq_abs (a 1), sq_abs (a 2)]
  set w : Fin 3 → ℂ := fun i => ⟨|a i|, √(ε * N)⟩ with hw
  have hwn : ∀ i, ‖w i‖ = √(a i ^ 2 + ε * N) := by
    intro i
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [hw]
    rw [Real.mul_self_sqrt (by positivity), ← sq, sq_abs]
  have htri : ‖w 0 + w 1 + w 2‖ ≤ ‖w 0‖ + ‖w 1‖ + ‖w 2‖ := norm_add₃_le
  have hsum : √(9 * ((1/3 + ε) * N)) ≤ ‖w 0 + w 1 + w 2‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]
    apply Real.sqrt_le_sqrt
    simp only [hw, Complex.add_re, Complex.add_im]
    nlinarith [Real.mul_self_sqrt (by positivity : 0 ≤ ε * N)]
  have h9 : √(9 * ((1/3 + ε) * N)) = 3 * √((1/3 + ε) * N) := by
    rw [Real.sqrt_mul (by norm_num), show (9:ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [quad_Starg]
  simp only [quad_Scov, Fin.sum_univ_three, ← hN]
  have e : ∀ i, u i 0 * v 0 + u i 1 * v 1 = a i := fun i => rfl
  simp only [e]
  rw [← hwn 0, ← hwn 1, ← hwn 2]
  linarith

/-! ### (1.5) -/

/-- The pointwise inequality behind the trace bound. -/
lemma key (τ : ℝ) (hτ : 0 < τ) (z : Fin 3 → Fin 2 → ℝ) :
    (∑ i, z i 0) ^ 2 + (∑ i, z i 1) ^ 2 ≤
      (1 + τ) * (3/2) * ∑ i, (u i 0 * z i 0 + u i 1 * z i 1) ^ 2 +
      (1 + 1/τ) * (3/2) * ∑ i, (nrm i 0 * z i 0 + nrm i 1 * z i 1) ^ 2 := by
  set a : Fin 3 → ℝ := fun i => u i 0 * z i 0 + u i 1 * z i 1 with ha
  set b : Fin 3 → ℝ := fun i => nrm i 0 * z i 0 + nrm i 1 * z i 1 with hb
  have hdec0 : ∀ i, z i 0 = a i * u i 0 + b i * nrm i 0 := by
    intro i
    fin_cases i <;> simp [ha, hb, u, nrm]
    · linear_combination (-(z 1 0) / 4) * sqrt3_sq
    · linear_combination (-(z 2 0) / 4) * sqrt3_sq
  have hdec1 : ∀ i, z i 1 = a i * u i 1 + b i * nrm i 1 := by
    intro i
    fin_cases i <;> simp [ha, hb, u, nrm]
    · linear_combination (-(z 1 1) / 4) * sqrt3_sq
    · linear_combination (-(z 2 1) / 4) * sqrt3_sq
  have split : ∀ p q : ℝ, (p + q) ^ 2 ≤ (1 + τ) * p ^ 2 + (1 + 1/τ) * q ^ 2 := by
    intro p q
    have : (1 + τ) * p ^ 2 + (1 + 1/τ) * q ^ 2 - (p + q) ^ 2 = (τ * p - q) ^ 2 / τ := by
      field_simp
      ring
    have : 0 ≤ (τ * p - q) ^ 2 / τ := by positivity
    linarith
  have s0 : ∑ i, z i 0 = (∑ i, a i * u i 0) + ∑ i, b i * nrm i 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => hdec0 i
  have s1 : ∑ i, z i 1 = (∑ i, a i * u i 1) + ∑ i, b i * nrm i 1 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => hdec1 i
  have hA : (∑ i, a i * u i 0) ^ 2 + (∑ i, a i * u i 1) ^ 2 ≤ 3/2 * ∑ i, a i ^ 2 := by
    have : (∑ i, a i * u i 0) ^ 2 + (∑ i, a i * u i 1) ^ 2
        = 3/2 * ∑ i, a i ^ 2 - (a 0 + a 1 + a 2) ^ 2 / 2 := by
      simp [Fin.sum_univ_three, u]
      linear_combination ((a 1 - a 2) ^ 2 / 4) * sqrt3_sq
    nlinarith [sq_nonneg (a 0 + a 1 + a 2)]
  have hB : (∑ i, b i * nrm i 0) ^ 2 + (∑ i, b i * nrm i 1) ^ 2 ≤ 3/2 * ∑ i, b i ^ 2 := by
    have : (∑ i, b i * nrm i 0) ^ 2 + (∑ i, b i * nrm i 1) ^ 2
        = 3/2 * ∑ i, b i ^ 2 - (b 0 + b 1 + b 2) ^ 2 / 2 := by
      simp [Fin.sum_univ_three, nrm]
      linear_combination ((b 1 - b 2) ^ 2 / 4) * sqrt3_sq
    nlinarith [sq_nonneg (b 0 + b 1 + b 2)]
  rw [s0, s1]
  have h0 := split (∑ i, a i * u i 0) (∑ i, b i * nrm i 0)
  have h1 := split (∑ i, a i * u i 1) (∑ i, b i * nrm i 1)
  have t1 : 0 ≤ 1 + τ := by positivity
  have t2 : 0 ≤ 1 + 1/τ := by positivity
  have h2 := mul_le_mul_of_nonneg_left hA t1
  have h3 := mul_le_mul_of_nonneg_left hB t2
  linarith

lemma Amat_apply (Γ : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ) (a b : Fin 2) :
    (Amat * Γ * Amatᵀ) a b = 1/9 * ∑ i, ∑ j, Γ (i, a) (j, b) := by
  have h1 : ∀ q, (Amat * Γ) a q = ∑ i, 1/3 * Γ (i, a) q := by
    intro q
    simp [Matrix.mul_apply, Amat, Fintype.sum_prod_type, ite_mul]
  rw [Matrix.mul_apply]
  simp only [h1, transpose_apply]
  simp only [Amat, of_apply, Fintype.sum_prod_type, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp only [Fin.sum_univ_three]
  ring

/-- Trace bound for every coupling, for every `τ > 0`. -/
lemma trace_bound_tau (ε τ : ℝ) (hτ : 0 < τ)
    (Γ : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ) (hΓ : Γ.PosSemidef)
    (hb : ∀ i a b, Γ (i, a) (i, b) = Scov ε i a b) :
    (Amat * Γ * Amatᵀ).trace ≤ 1/2 * ((1 + τ) * (1 + ε) + (1 + 1/τ) * ε) := by
  set B := CFC.sqrt Γ with hB
  have hBB : B * B = Γ := CFC.sqrt_mul_sqrt_self Γ hΓ.nonneg
  have hsym : ∀ p q, B p q = B q p := by
    intro p q
    have h : B.IsHermitian := (CFC.sqrt_nonneg Γ).isSelfAdjoint
    simpa using h.apply q p
  have hG : ∀ p q, Γ p q = ∑ r, B r p * B r q := by
    intro p q
    rw [← hBB, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun r _ => by rw [hsym p r]
  have hquad : ∀ (i : Fin 3) (w : Fin 2 → ℝ),
      ∑ r, (w 0 * B r (i, 0) + w 1 * B r (i, 1)) ^ 2 = w ⬝ᵥ Scov ε i *ᵥ w := by
    intro i w
    simp only [dotProduct, mulVec, Fin.sum_univ_two, ← hb, hG]
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hu : ∀ i, ∑ r, (u i 0 * B r (i, 0) + u i 1 * B r (i, 1)) ^ 2 = 1 + ε := by
    intro i
    rw [hquad i (u i), quad_Scov]
    have h1 : u i 0 ^ 2 + u i 1 ^ 2 = 1 := by
      fin_cases i <;> simp [u, div_pow] <;> norm_num
    rw [← sq, ← sq, h1]; ring
  have hn : ∀ i, ∑ r, (nrm i 0 * B r (i, 0) + nrm i 1 * B r (i, 1)) ^ 2 = ε := by
    intro i
    rw [hquad i (nrm i), quad_Scov]
    have h1 : nrm i 0 ^ 2 + nrm i 1 ^ 2 = 1 := by
      fin_cases i <;> simp [nrm, div_pow] <;> norm_num
    have h2 : u i 0 * nrm i 0 + u i 1 * nrm i 1 = 0 := by
      fin_cases i <;> simp [u, nrm] <;> ring
    rw [h1, h2]; ring
  have htr : (Amat * Γ * Amatᵀ).trace
      = 1/9 * ∑ r, ((∑ i, B r (i, 0)) ^ 2 + (∑ i, B r (i, 1)) ^ 2) := by
    have h : ∀ a : Fin 2, ∑ i, ∑ j, Γ (i, a) (j, a) = ∑ r, (∑ i, B r (i, a)) ^ 2 := by
      intro a
      simp only [hG, sq, Finset.sum_mul_sum]
      rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
      symm
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans (Finset.sum_comm)
      rw [Finset.sum_comm]
    simp only [trace, diag_apply, Fin.sum_univ_two, Amat_apply, h]
    rw [Finset.sum_add_distrib]; ring
  rw [htr]
  have hk := Finset.sum_le_sum (s := Finset.univ) fun r (_ : r ∈ Finset.univ) =>
    key τ hτ (fun i a => B r (i, a))
  rw [Finset.sum_add_distrib (f := fun r => (1 + τ) * (3/2) * _), ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_comm] at hk
  rw [Finset.sum_comm (f := fun r i => (nrm i 0 * B r (i, 0) + nrm i 1 * B r (i, 1)) ^ 2)] at hk
  simp only [hu, hn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hk
  push_cast at hk
  linarith

/-- The sharp trace bound. -/
theorem trace_bound (ε : ℝ) (hε : 0 ≤ ε)
    (Γ : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ) (hΓ : Γ.PosSemidef)
    (hb : ∀ i a b, Γ (i, a) (i, b) = Scov ε i a b) :
    (Amat * Γ * Amatᵀ).trace ≤ (√(1 + ε) + √ε) ^ 2 / 2 := by
  have hs : √(1 + ε) * √(1 + ε) = 1 + ε := Real.mul_self_sqrt (by linarith)
  have hr : √ε * √ε = ε := Real.mul_self_sqrt hε
  have hs0 : 0 < √(1 + ε) := Real.sqrt_pos.2 (by linarith)
  rcases hε.eq_or_lt with h | h
  · subst h
    simp only [add_zero, Real.sqrt_one, Real.sqrt_zero]
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have := trace_bound_tau 0 (2 * δ) (by linarith) Γ hΓ hb
    linarith
  · have hr0 : 0 < √ε := Real.sqrt_pos.2 h
    have := trace_bound_tau ε (√ε / √(1 + ε)) (by positivity) Γ hΓ hb
    refine this.trans (le_of_eq ?_)
    have e1 : (1 + √ε / √(1 + ε)) * (1 + ε) = (1 + ε) + √ε * √(1 + ε) := by
      field_simp
      linear_combination (-√ε) * hs
    have e2 : (1 + 1 / (√ε / √(1 + ε))) * ε = ε + √ε * √(1 + ε) := by
      field_simp
      linear_combination (-√(1 + ε)) * hr
    rw [e1, e2]
    linear_combination (-(1:ℝ)/2) * hs - (1/2) * hr

/-- The square root of `Scov ε i`. -/
def Rm (ε : ℝ) (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  √(1 + ε) • vecMulVec (u i) (u i) + √ε • vecMulVec (nrm i) (nrm i)

lemma Rm_symm (ε : ℝ) (i : Fin 3) (a b : Fin 2) : Rm ε i a b = Rm ε i b a := by
  simp [Rm, vecMulVec_apply, mul_comm]

lemma Rm_sq (ε : ℝ) (hε : 0 ≤ ε) (i : Fin 3) : Rm ε i * Rm ε i = Scov ε i := by
  have hs : √(1 + ε) ^ 2 = 1 + ε := Real.sq_sqrt (by linarith)
  have hr : √ε ^ 2 = ε := Real.sq_sqrt hε
  have h3 : √3 ^ 2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  have h4 : √3 ^ 4 = (9:ℝ) := by
    rw [show √3 ^ 4 = (√3 ^ 2) ^ 2 by ring, h3]; norm_num
  have h5 : √3 ^ 3 = 3 * √3 := by rw [pow_succ, h3]
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [Rm, Scov, u, nrm, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec_apply] <;>
    ring_nf <;> (try simp only [h3, h4, h5, hs, hr]) <;> ring

lemma Rm_sum (ε : ℝ) : ∑ i, Rm ε i = (3/2 * (√(1 + ε) + √ε)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h3 : √3 ^ 2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  ext a b
  rw [Matrix.sum_apply]
  fin_cases a <;> fin_cases b <;>
    simp [Rm, u, nrm, Fin.sum_univ_three, vecMulVec_apply] <;>
    ring_nf <;> (try simp only [h3]) <;> ring

/-- Condition (1.5) for an isotropic target: the exact range. -/
theorem cond15_iff (ε : ℝ) (hε : 0 ≤ ε) (t : ℝ) :
    Cond15 (Starg t) (Scov ε) ↔ t ≤ (√(1 + ε) + √ε) ^ 2 / 4 := by
  constructor
  · rintro ⟨Γ, hΓ, hb, hD⟩
    have h1 := trace_bound ε hε Γ hΓ hb
    have h2 := hD.trace_nonneg
    rw [trace_sub] at h2
    have h3 : (Starg t).trace = 2 * t := by simp [Starg, trace_smul, mul_comm]
    linarith
  · intro ht
    set B : Matrix (Fin 2) (Fin 3 × Fin 2) ℝ := Matrix.of fun c q => Rm ε q.1 c q.2 with hB
    have hG : ∀ i j a b, (Bᴴ * B) (i, a) (j, b) = (Rm ε i * Rm ε j) a b := by
      intro i j a b
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun c _ => by
        simp only [conjTranspose_apply, star_trivial, hB, of_apply]
        rw [Rm_symm ε i c a]
    refine ⟨Bᴴ * B, posSemidef_conjTranspose_mul_self B, ?_, ?_⟩
    · intro i a b
      rw [hG, Rm_sq ε hε]
    · have h : Amat * (Bᴴ * B) * Amatᵀ = ((√(1 + ε) + √ε) ^ 2 / 4) • 1 := by
        ext a b
        have h1 : ∑ i, ∑ j, (Bᴴ * B) (i, a) (j, b) = ((∑ i, Rm ε i) * (∑ j, Rm ε j)) a b := by
          simp only [hG, Finset.sum_mul_sum, Matrix.sum_apply]
        rw [Amat_apply, h1, Rm_sum]
        simp [smul_smul]
        ring
      rw [h, Starg, ← sub_smul]
      exact PosSemidef.one.smul (by linarith)

/-- For the target of the example, (1.5) holds exactly when `ε ≥ 1/24`. -/
theorem cond15_target_iff (ε : ℝ) (hε : 0 ≤ ε) :
    Cond15 (Starg (1/3 + ε)) (Scov ε) ↔ 1/24 ≤ ε := by
  rw [cond15_iff ε hε]
  have hs : √(1 + ε) ^ 2 = 1 + ε := Real.sq_sqrt (by linarith)
  have hr : √ε ^ 2 = ε := Real.sq_sqrt hε
  have hp : (√(1 + ε) * √ε) ^ 2 = (1 + ε) * ε := by rw [mul_pow, hs, hr]
  have hp0 : 0 ≤ √(1 + ε) * √ε := by positivity
  have e : (√(1 + ε) + √ε) ^ 2 = 1 + 2 * ε + 2 * (√(1 + ε) * √ε) := by
    linear_combination hs + hr
  rw [e]
  constructor
  · intro h
    have h1 : 1/6 + ε ≤ √(1 + ε) * √ε := by linarith
    have h2 := pow_le_pow_left₀ (by linarith) h1 2
    rw [hp] at h2
    nlinarith
  · intro h
    have h1 : (1/6 + ε) ^ 2 ≤ (√(1 + ε) * √ε) ^ 2 := by rw [hp]; nlinarith
    have h2 := (sq_le_sq₀ (by linarith) hp0).1 h1
    linarith

/-- Item 2 as a statement on block matrices, at `ε = 0`: the trace bound `1/2 < 2/3`. -/
theorem trace_bound_zero (Γ : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ) (hΓ : Γ.PosSemidef)
    (hb : ∀ i a b, Γ (i, a) (i, b) = vecMulVec (u i) (u i) a b) :
    (Amat * Γ * Amatᵀ).trace ≤ 1/2 ∧ (Starg (1/3)).trace = 2/3 := by
  constructor
  · have h := trace_bound 0 le_rfl Γ hΓ (by simpa [Scov] using hb)
    norm_num at h ⊢
    exact h
  · simp [Starg, trace_smul]; norm_num

theorem not_cond15 : ¬ Cond15 (Starg (1/3)) (fun i => vecMulVec (u i) (u i)) := by
  have h : (fun i => vecMulVec (u i) (u i)) = Scov 0 := by
    funext i; simp [Scov]
  rw [h]
  have := (cond15_target_iff 0 le_rfl).not.2 (by norm_num)
  simpa using this

/-- Item 2 with random vectors: any square integrable triple with these covariances, on any
probability space (a jointly Gaussian triple in particular), has a weighted mean whose covariance
does not dominate `S`. -/
theorem not_cov_ge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε < 1/24) (Z : Fin 3 → Fin 2 → Ω → ℝ)
    (hZ : ∀ i a, MemLp (Z i a) 2 P) (hcov : ∀ i a b, cov[Z i a, Z i b; P] = Scov ε i a b) :
    ¬ (Matrix.of (fun a b => cov[fun ω => ∑ i, 1/3 * Z i a ω, fun ω => ∑ i, 1/3 * Z i b ω; P])
        - Starg (1/3 + ε)).PosSemidef := by
  intro hD
  set Γ : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ :=
    Matrix.of (fun p q => cov[Z p.1 p.2, Z q.1 q.2; P]) with hΓdef
  have hΓ : Γ.PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun x => ?_⟩
    · ext p q
      simp [hΓdef, covariance_comm]
    · have hm : ∀ p : Fin 3 × Fin 2, MemLp (fun ω => x p * Z p.1 p.2 ω) 2 P :=
        fun p => (hZ p.1 p.2).const_mul _
      have h : star x ⬝ᵥ Γ *ᵥ x = cov[fun ω => ∑ p, x p * Z p.1 p.2 ω,
          fun ω => ∑ p, x p * Z p.1 p.2 ω; P] := by
        rw [covariance_fun_sum_fun_sum hm hm]
        simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum, covariance_const_mul_left,
          covariance_const_mul_right, hΓdef, of_apply]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      rw [h, covariance_self]
      · exact variance_nonneg _ _
      · exact (memLp_finsetSum _ fun p _ => hm p).aestronglyMeasurable.aemeasurable
  have hW : Amat * Γ * Amatᵀ =
      Matrix.of (fun a b => cov[fun ω => ∑ i, 1/3 * Z i a ω, fun ω => ∑ i, 1/3 * Z i b ω; P]) := by
    ext a b
    rw [Amat_apply, of_apply,
      covariance_fun_sum_fun_sum (fun i => (hZ i a).const_mul _) (fun i => (hZ i b).const_mul _)]
    simp only [covariance_const_mul_left, covariance_const_mul_right, hΓdef, of_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have h15 : Cond15 (Starg (1/3 + ε)) (Scov ε) :=
    ⟨Γ, hΓ, fun i a b => hcov i a b, by rw [hW]; exact hD⟩
  have := (cond15_target_iff ε hε).1 h15
  linarith

/-! ### (1.6) -/

/-- The linear forms `z ↦ u_k · z`. -/
def L (k : Fin 3) (z : E2) : ℝ := u k 0 * z 0 + u k 1 * z 1

/-- The test function: the gauge of a triangle. -/
def f (z : E2) : ℝ := max (L 0 z) (max (L 1 z) (L 2 z))

/-- `u_i` as a point of the Euclidean plane. -/
def uE (i : Fin 3) : E2 := WithLp.toLp 2 (u i)

def nE (i : Fin 3) : E2 := WithLp.toLp 2 (nrm i)

lemma continuous_L (k : Fin 3) : Continuous (L k) := by unfold L; fun_prop

lemma continuous_f : Continuous f :=
  (continuous_L 0).max ((continuous_L 1).max (continuous_L 2))

lemma convex_f : ConvexOn ℝ Set.univ f := by
  have h : ∀ k, ConvexOn ℝ Set.univ (L k) := by
    intro k
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ => le_of_eq ?_⟩
    simp [L]; ring
  exact (h 0).sup ((h 1).sup (h 2))

lemma abs_L_le (k : Fin 3) (z : E2) : |L k z| ≤ ‖z‖ := by
  have h1 : u k 0 ^ 2 + u k 1 ^ 2 = 1 := by
    fin_cases k <;> simp [u, div_pow] <;> norm_num
  have h2 : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  have h3 : L k z ^ 2 + (u k 0 * z 1 - u k 1 * z 0) ^ 2
      = (u k 0 ^ 2 + u k 1 ^ 2) * (z 0 ^ 2 + z 1 ^ 2) := by unfold L; ring
  rw [h1, one_mul] at h3
  nlinarith [sq_nonneg (u k 0 * z 1 - u k 1 * z 0)]

lemma abs_f_le (z : E2) : |f z| ≤ ‖z‖ := by
  have h0 := abs_le.1 (abs_L_le 0 z)
  have h1 := abs_le.1 (abs_L_le 1 z)
  have h2 := abs_le.1 (abs_L_le 2 z)
  rw [abs_le]
  exact ⟨le_max_of_le_left h0.1, max_le h0.2 (max_le h1.2 h2.2)⟩

lemma integrable_f (μ : Measure E2) [IsGaussian μ] : Integrable f μ :=
  (IsGaussian.integrable_id (μ := μ)).norm.mono' continuous_f.aestronglyMeasurable
    (ae_of_all _ fun z => by simpa using abs_f_le z)

/-- The first absolute moment of the standard Gaussian. -/
def m1 : ℝ := ∫ x, |x| ∂(gaussianReal 0 1)

lemma integrable_id1 : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal' 1 ENNReal.one_ne_top).integrable le_rfl

lemma integrable_abs1 : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) := integrable_id1.abs

lemma m1_nonneg : 0 ≤ m1 := integral_nonneg fun _ => abs_nonneg _

lemma m1_le_one : m1 ≤ 1 := by
  have h2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  have e : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have h := variance_of_integral_eq_zero (μ := gaussianReal 0 1) (X := fun x => x)
      aemeasurable_id' integral_id_gaussianReal
    rw [← h]
    exact variance_fun_id_gaussianReal.trans (by simp)
  have : m1 ≤ ∫ x, (1 + x ^ 2) / 2 ∂(gaussianReal 0 1) := by
    refine integral_mono integrable_abs1 (((integrable_const 1).add h2).div_const 2) fun x => ?_
    have := sq_nonneg (|x| - 1)
    rw [sub_sq, sq_abs] at this
    simp only
    linarith
  rw [integral_div, integral_add (integrable_const 1) h2, e] at this
  simp at this
  linarith

/-- A linear form of a standard Gaussian vector. -/
lemma map_lin (a b c : ℝ) (h : a ^ 2 + b ^ 2 = c ^ 2) (hc : 0 ≤ c) :
    (stdGaussian E2).map (fun y => a * y 0 + b * y 1)
      = (gaussianReal 0 1).map (fun x => c * x) := by
  set w : E2 := WithLp.toLp 2 ![a, b] with hw
  set ℓ : StrongDual ℝ E2 := innerSL ℝ w with hℓ
  have e : (fun y : E2 => a * y 0 + b * y 1) = ℓ := by
    funext y
    simp [hℓ, hw, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have hn : ‖ℓ‖ = c := by
    rw [hℓ, innerSL_apply_norm]
    have : ‖w‖ ^ 2 = c ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simpa [hw, Fin.sum_univ_two] using h
    exact (sq_eq_sq₀ (norm_nonneg _) hc).1 this
  rw [e, IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, hn, gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext; simp [sq_nonneg]

lemma integral_lin (a b c : ℝ) (h : a ^ 2 + b ^ 2 = c ^ 2) (hc : 0 ≤ c)
    (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ y : E2, g (a * y 0 + b * y 1) ∂(stdGaussian E2) = ∫ x, g (c * x) ∂(gaussianReal 0 1) := by
  rw [← integral_map (φ := fun y : E2 => a * y 0 + b * y 1) (by fun_prop)
      hg.aestronglyMeasurable, map_lin a b c h hc,
    integral_map (by fun_prop) hg.aestronglyMeasurable]

lemma integrable_lin (a b : ℝ) :
    Integrable (fun y : E2 => |a * y 0 + b * y 1|) (stdGaussian E2) := by
  have hi : ∀ i : Fin 2, Integrable (fun y : E2 => y i) (stdGaussian E2) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (IsGaussian.integrable_id)
  exact (((hi 0).const_mul a).add ((hi 1).const_mul b)).abs

lemma integral_abs_lin (a b c : ℝ) (h : a ^ 2 + b ^ 2 = c ^ 2) (hc : 0 ≤ c) :
    ∫ y : E2, |a * y 0 + b * y 1| ∂(stdGaussian E2) = c * m1 := by
  rw [integral_lin a b c h hc (fun x => |x|) continuous_abs]
  simp only [abs_mul, abs_of_nonneg hc]
  rw [integral_const_mul, m1]

/-- The Gaussian side for the standard Gaussian. -/
lemma integral_f_std : ∫ y, f y ∂(stdGaussian E2) = 3 * √3 / 4 * m1 := by
  have hneg : ∫ y, f (-y) ∂(stdGaussian E2) = ∫ y, f y ∂(stdGaussian E2) := by
    have h := stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := E2))
    conv_rhs => rw [← h]
    rw [integral_map (by fun_prop) continuous_f.aestronglyMeasurable]
    rfl
  have hfn : Integrable (fun y => f (-y)) (stdGaussian E2) :=
    (IsGaussian.integrable_id (μ := stdGaussian E2)).norm.mono'
      (continuous_f.comp continuous_neg).aestronglyMeasurable
      (ae_of_all _ fun z => by simpa using abs_f_le (-z))
  have hid : ∀ y : E2, f y + f (-y) =
      (|(3/2) * y 0 + (-(√3/2)) * y 1| + |(3/2) * y 0 + (√3/2) * y 1|
        + |0 * y 0 + √3 * y 1|) / 2 := by
    intro y
    have hmm : ∀ p q r : ℝ, max p (max q r) + max (-p) (max (-q) (-r))
        = (|p - q| + |p - r| + |q - r|) / 2 := by
      intro p q r
      rw [max_neg_neg, max_neg_neg]
      rcases le_total p q with h1 | h1 <;> rcases le_total p r with h2 | h2 <;>
        rcases le_total q r with h3 | h3 <;>
        simp only [max_def, min_def, abs_eq_max_neg] <;> split_ifs <;> linarith
    have hL : ∀ k, L k (-y) = -(L k y) := fun k => by simp [L]; ring
    simp only [f, hL, hmm]
    have e1 : L 0 y - L 1 y = (3/2) * y 0 + (-(√3/2)) * y 1 := by simp [L, u]; ring
    have e2 : L 0 y - L 2 y = (3/2) * y 0 + (√3/2) * y 1 := by simp [L, u]; ring
    have e3 : L 1 y - L 2 y = 0 * y 0 + √3 * y 1 := by simp [L, u]; ring
    rw [e1, e2, e3]
  have h3 : (0:ℝ) ≤ √3 := Real.sqrt_nonneg _
  have hsq : √3 ^ 2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  have i1 := integral_abs_lin (3/2) (-(√3/2)) √3 (by ring_nf; rw [hsq]; norm_num) h3
  have i2 := integral_abs_lin (3/2) (√3/2) √3 (by ring_nf; rw [hsq]; norm_num) h3
  have i3 := integral_abs_lin 0 √3 √3 (by ring) h3
  have j1 := integrable_lin (3/2) (-(√3/2))
  have j2 := integrable_lin (3/2) (√3/2)
  have j3 := integrable_lin 0 √3
  have key : ∫ y, (f y + f (-y)) ∂(stdGaussian E2) = 3 * √3 / 2 * m1 := by
    simp_rw [hid]
    rw [integral_div, integral_add, integral_add j1 j2, i1, i2, i3]
    · ring
    · exact j1.add j2
    · exact j3
  rw [integral_add (integrable_f _) hfn, hneg] at key
  linarith

/-- `E |g - t| ≤ E |g| + t P(|g| < t)`, with the density bounded by `2/5`. -/
lemma integral_abs_sub_le (t : ℝ) (ht : 0 ≤ t) :
    ∫ x, |x - t| ∂(gaussianReal 0 1) ≤ m1 + 4/5 * t ^ 2 := by
  have hi1 : Integrable (fun x : ℝ => |x - t|) (gaussianReal 0 1) :=
    (integrable_id1.sub (integrable_const t)).abs
  have hi2 : Integrable (fun x : ℝ => |x + t|) (gaussianReal 0 1) :=
    (integrable_id1.add (integrable_const t)).abs
  have hsym : ∫ x, |x + t| ∂(gaussianReal 0 1) = ∫ x, |x - t| ∂(gaussianReal 0 1) := by
    have h : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
      rw [gaussianReal_map_neg, neg_zero]
    conv_lhs => rw [← h]
    rw [integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [show -x + t = -(x - t) by ring, abs_neg]
  have hind : Integrable ((Set.Ioo (-t) t).indicator (fun _ => (2:ℝ) * t)) (gaussianReal 0 1) :=
    (integrable_const _).indicator measurableSet_Ioo
  have hpt : ∀ x : ℝ, |x - t| + |x + t| ≤ 2 * |x| + (Set.Ioo (-t) t).indicator (fun _ => 2 * t) x := by
    intro x
    by_cases hx : x ∈ Set.Ioo (-t) t
    · rw [Set.indicator_of_mem hx]
      have h1 := hx.1
      have h2 := hx.2
      rw [abs_of_nonpos (by linarith : x - t ≤ 0), abs_of_nonneg (by linarith : 0 ≤ x + t)]
      linarith [abs_nonneg x]
    · rw [Set.indicator_of_notMem hx, add_zero]
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx
      rcases hx with h | h
      · rw [abs_of_nonpos (by linarith : x - t ≤ 0), abs_of_nonpos (by linarith : x + t ≤ 0),
          abs_of_nonpos (by linarith : x ≤ 0)]
        linarith
      · rw [abs_of_nonneg (by linarith : 0 ≤ x - t), abs_of_nonneg (by linarith : 0 ≤ x + t),
          abs_of_nonneg (by linarith : 0 ≤ x)]
        linarith
  have hprob : (gaussianReal 0 1).real (Set.Ioo (-t) t) ≤ 4/5 * t := by
    have hd : ∀ x, gaussianPDFReal 0 1 x ≤ 2/5 := by
      intro x
      have h1 : (5/2 : ℝ) ≤ √(2 * Real.pi * ((1:ℝ≥0) : ℝ)) := by
        apply Real.le_sqrt_of_sq_le
        simp
        nlinarith [Real.pi_gt_d2]
      have h2 : (√(2 * Real.pi * ((1:ℝ≥0) : ℝ)))⁻¹ ≤ 2/5 := by
        have := inv_anti₀ (by norm_num) h1
        simpa using this
      have h3 : Real.exp (-(x - 0) ^ 2 / (2 * ((1:ℝ≥0) : ℝ))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
      rw [gaussianPDFReal]
      exact (mul_le_mul h2 h3 (Real.exp_nonneg _) (by norm_num)).trans_eq (mul_one _)
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg _ _ x)]
    have h := setIntegral_mono_on (μ := volume) (s := Set.Ioo (-t) t)
      (integrable_gaussianPDFReal 0 1).integrableOn (integrableOn_const (C := (2/5:ℝ)) (by simp))
      measurableSet_Ioo (fun x _ => hd x)
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith)] at h
    simp at h
    linarith
  have h2m : Integrable (fun x : ℝ => 2 * |x|) (gaussianReal 0 1) := integrable_abs1.const_mul 2
  have h := integral_mono (μ := gaussianReal 0 1) (hi1.add hi2) (h2m.add hind) hpt
  simp only [Pi.add_apply] at h
  rw [integral_add hi1 hi2, integral_add h2m hind, hsym, integral_const_mul,
    integral_indicator_const _ measurableSet_Ioo, smul_eq_mul, ← m1] at h
  have := mul_le_mul_of_nonneg_right hprob (by linarith : 0 ≤ 2 * t)
  nlinarith

lemma sqrt_Starg (t : ℝ) (ht : 0 ≤ t) : CFC.sqrt (Starg t) = √t • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine CFC.sqrt_unique ?_ ?_
  · rw [Starg, smul_mul_smul_comm, one_mul, Real.mul_self_sqrt ht]
  · exact (PosSemidef.one.smul (Real.sqrt_nonneg t)).nonneg

lemma sqrt_Scov (ε : ℝ) (hε : 0 ≤ ε) (i : Fin 3) : CFC.sqrt (Scov ε i) = Rm ε i := by
  refine CFC.sqrt_unique (Rm_sq ε hε i) ?_
  refine (PosSemidef.add ?_ ?_).nonneg
  · exact PosSemidef.smul (by simpa using posSemidef_vecMulVec_self_star (u i)) (Real.sqrt_nonneg _)
  · exact PosSemidef.smul (by simpa using posSemidef_vecMulVec_self_star (nrm i)) (Real.sqrt_nonneg _)

/-- The action of `Rm` on a vector. -/
lemma Rm_act (ε : ℝ) (i : Fin 3) (y : E2) :
    toEuclideanCLM (𝕜 := ℝ) (Rm ε i) y =
      (√(1 + ε) * (u i 0 * y 0 + u i 1 * y 1)) • uE i
        + (√ε * (nrm i 0 * y 0 + nrm i 1 * y 1)) • nE i := by
  ext a
  simp [Rm, uE, nE, mulVec, dotProduct, Fin.sum_univ_two, vecMulVec_apply]
  ring

/-- Upper bound for one component of the mixture side, with shift `-u_i/4`. -/
lemma component_le (ε : ℝ) (hε : 0 ≤ ε) (i : Fin 3) :
    ∫ z, f z ∂(multivariateGaussian (-(1/4 : ℝ) • uE i) (Scov ε i))
      ≤ 3/4 * m1 - 1/40 + (√(1 + ε) - 1 + √ε) * m1 := by
  have hs : 1 ≤ √(1 + ε) := Real.one_le_sqrt.2 (by linarith)
  have hr : 0 ≤ √ε := Real.sqrt_nonneg _
  rw [multivariateGaussian, sqrt_Scov ε hε,
    integral_map (by fun_prop) continuous_f.aestronglyMeasurable]
  set g : E2 → ℝ := fun y => u i 0 * y 0 + u i 1 * y 1 with hg
  set h : E2 → ℝ := fun y => nrm i 0 * y 0 + nrm i 1 * y 1 with hh
  set H : ℝ → ℝ := fun a => a / 4 + 3/4 * |a| with hH
  have hu1 : u i 0 ^ 2 + u i 1 ^ 2 = 1 ^ 2 := by
    fin_cases i <;> simp [u, div_pow] <;> norm_num
  have hn1 : nrm i 0 ^ 2 + nrm i 1 ^ 2 = 1 ^ 2 := by
    fin_cases i <;> simp [nrm, div_pow] <;> norm_num
  have hpt : ∀ y : E2, f (-(1/4 : ℝ) • uE i + toEuclideanCLM (𝕜 := ℝ) (Rm ε i) y)
      ≤ H (g y - 1/4) + (√(1 + ε) - 1) * |g y| + √ε * |h y| := by
    intro y
    rw [Rm_act]
    have hk : ∀ k, L k (-(1/4 : ℝ) • uE i + ((√(1 + ε) * g y) • uE i + (√ε * h y) • nE i))
        = (√(1 + ε) * g y - 1/4) * L k (uE i) + (√ε * h y) * L k (nE i) := by
      intro k
      simp [L, uE, nE]
      ring
    have hnorm_u : ‖uE i‖ = 1 := by
      have : ‖uE i‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simpa [uE, Fin.sum_univ_two] using hu1
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa using this)
    have hnorm_n : ‖nE i‖ = 1 := by
      have : ‖nE i‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simpa [nE, Fin.sum_univ_two] using hn1
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa using this)
    have hH1 : ∀ k, (g y - 1/4) * L k (uE i) ≤ H (g y - 1/4) := by
      intro k
      have h1 : L k (uE i) = 1 ∨ L k (uE i) = -(1/2) := by
        have h3 := sqrt3_sq
        fin_cases k <;> fin_cases i <;> simp [L, uE, u] <;> ring_nf <;>
          simp [Real.sq_sqrt] <;> norm_num
      have h2 := le_abs_self (g y - 1/4)
      have h3 := neg_abs_le (g y - 1/4)
      rcases h1 with e | e <;> rw [e] <;> simp only [hH] <;> linarith
    have hbound : ∀ k, L k (-(1/4 : ℝ) • uE i + ((√(1 + ε) * g y) • uE i + (√ε * h y) • nE i))
        ≤ H (g y - 1/4) + (√(1 + ε) - 1) * |g y| + √ε * |h y| := by
      intro k
      rw [hk]
      have h1 : |L k (uE i)| ≤ 1 := hnorm_u ▸ abs_L_le k (uE i)
      have h2 : |L k (nE i)| ≤ 1 := hnorm_n ▸ abs_L_le k (nE i)
      have h3 : ((√(1 + ε) - 1) * g y) * L k (uE i) ≤ (√(1 + ε) - 1) * |g y| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ √(1 + ε) - 1)]
        exact mul_le_of_le_one_right (mul_nonneg (by linarith) (abs_nonneg _)) h1
      have h4 : (√ε * h y) * L k (nE i) ≤ √ε * |h y| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hr]
        exact mul_le_of_le_one_right (mul_nonneg hr (abs_nonneg _)) h2
      have h5 := hH1 k
      have e : (√(1 + ε) * g y - 1/4) * L k (uE i)
          = (g y - 1/4) * L k (uE i) + ((√(1 + ε) - 1) * g y) * L k (uE i) := by ring
      rw [e]
      linarith
    exact max_le (hbound 0) (max_le (hbound 1) (hbound 2))
  have hig : Integrable (fun y => |g y|) (stdGaussian E2) := integrable_lin _ _
  have hih : Integrable (fun y => |h y|) (stdGaussian E2) := integrable_lin _ _
  have hig0 : Integrable g (stdGaussian E2) :=
    (integrable_norm_iff (by fun_prop)).1 (by simpa [Real.norm_eq_abs] using hig)
  have hiH : Integrable (fun y => H (g y - 1/4)) (stdGaussian E2) := by
    have h1 : Integrable (fun y => g y - 1/4) (stdGaussian E2) := hig0.sub (integrable_const _)
    exact (h1.div_const 4).add (h1.abs.const_mul _)
  have hil : Integrable (fun y => f (-(1/4 : ℝ) • uE i + toEuclideanCLM (𝕜 := ℝ) (Rm ε i) y))
      (stdGaussian E2) := by
    refine (integrable_map_measure continuous_f.aestronglyMeasurable (by fun_prop)).1 ?_
    have := integrable_f (multivariateGaussian (-(1/4 : ℝ) • uE i) (Scov ε i))
    rwa [multivariateGaussian, sqrt_Scov ε hε] at this
  have hi2 : Integrable (fun y => (√(1 + ε) - 1) * |g y|) (stdGaussian E2) := hig.const_mul _
  have hi3 : Integrable (fun y => √ε * |h y|) (stdGaussian E2) := hih.const_mul _
  have hi12 : Integrable (fun y => H (g y - 1/4) + (√(1 + ε) - 1) * |g y|) (stdGaussian E2) :=
    hiH.add hi2
  have hmono := integral_mono hil (hi12.add hi3) hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_add hi12 hi3, integral_add hiH hi2, integral_const_mul, integral_const_mul] at hmono
  have eg : ∫ y, |g y| ∂(stdGaussian E2) = m1 := by
    rw [hg, integral_abs_lin _ _ 1 hu1 zero_le_one, one_mul]
  have eh : ∫ y, |h y| ∂(stdGaussian E2) = m1 := by
    rw [hh, integral_abs_lin _ _ 1 hn1 zero_le_one, one_mul]
  have eH : ∫ y, H (g y - 1/4) ∂(stdGaussian E2) ≤ 3/4 * m1 - 1/40 := by
    have hHc : Continuous (fun x => H (x - 1/4)) := by simp only [hH]; fun_prop
    rw [hg, integral_lin _ _ 1 hu1 zero_le_one (fun x => H (x - 1/4)) hHc]
    simp only [one_mul, hH]
    have h1 : Integrable (fun x : ℝ => x - 1/4) (gaussianReal 0 1) :=
      integrable_id1.sub (integrable_const _)
    have h1a : Integrable (fun x : ℝ => (x - 1/4) / 4) (gaussianReal 0 1) := h1.div_const 4
    have h1b : Integrable (fun x : ℝ => 3/4 * |x - 1/4|) (gaussianReal 0 1) := h1.abs.const_mul _
    rw [integral_add h1a h1b, integral_div, integral_const_mul,
      integral_sub integrable_id1 (integrable_const _), integral_id_gaussianReal]
    have := integral_abs_sub_le (1/4) (by norm_num)
    simp
    linarith
  rw [eg, eh] at hmono
  linarith

/-- (1.6) fails: the triangle gauge with shifts `-u_i/4`. -/
theorem not_cond16 (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1/3600) :
    ¬ Cond16 (Starg (1/3 + ε)) (Scov ε) := by
  intro hC
  have hx : ∑ i : Fin 3, (1/3 : ℝ) • (-(1/4 : ℝ) • uE i) = 0 := by
    ext a
    fin_cases a <;> simp [Fin.sum_univ_three, uE, u] <;> ring
  have h := hC (fun i => -(1/4 : ℝ) • uE i) hx f convex_f (integrable_f _)
    (fun i => integrable_f _)
  have hG : 3/4 * m1 ≤ ∫ z, f z ∂(multivariateGaussian 0 (Starg (1/3 + ε))) := by
    have ht : (0:ℝ) ≤ 1/3 + ε := by linarith
    have hfs : ∀ y : E2, f (0 + toEuclideanCLM (𝕜 := ℝ) (√(1/3 + ε) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) y)
        = √(1/3 + ε) * f y := by
      intro y
      have hc : 0 ≤ √(1/3 + ε) := Real.sqrt_nonneg _
      have hL : ∀ k, L k (√(1/3 + ε) • y) = √(1/3 + ε) * L k y := fun k => by simp [L]; ring
      rw [zero_add, map_smul, map_one]
      simp only [_root_.smul_apply, one_apply_eq_self, f, hL]
      rw [mul_max_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc]
    rw [multivariateGaussian, sqrt_Starg _ ht,
      integral_map (by fun_prop) continuous_f.aestronglyMeasurable]
    simp_rw [hfs]
    rw [integral_const_mul, integral_f_std]
    have h1 : 1 ≤ √3 * √(1/3 + ε) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.one_le_sqrt.2 (by linarith)
    have := mul_le_mul_of_nonneg_right h1 m1_nonneg
    nlinarith
  have hs : √(1 + ε) ≤ 1 + ε / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg ε]
  have hr : √ε ≤ 1/60 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
    linarith
  have hsmall : (√(1 + ε) - 1 + √ε) * m1 ≤ 1/50 := by
    have h1 : 0 ≤ √(1 + ε) - 1 + √ε := by
      have : 1 ≤ √(1 + ε) := Real.one_le_sqrt.2 (by linarith)
      have := Real.sqrt_nonneg ε
      linarith
    have h2 := mul_le_mul_of_nonneg_left m1_le_one h1
    linarith
  simp only [Fin.sum_univ_three] at h
  have c0 := component_le ε hε 0
  have c1 := component_le ε hε 1
  have c2 := component_le ε hε 2
  linarith

/-- Item 4 at `ε = 0`, with `S_i = u_i u_iᵀ` and `S = I/3`. -/
theorem not_cond16_zero : ¬ Cond16 (Starg (1/3)) (fun i => vecMulVec (u i) (u i)) := by
  have h : (fun i => vecMulVec (u i) (u i)) = Scov 0 := by
    funext i; simp [Scov]
  rw [h]
  simpa using not_cond16 0 le_rfl (by norm_num)

/-- Item 1 at `ε = 0`. -/
theorem cond17_zero : Cond17 (Starg (1/3)) (fun i => vecMulVec (u i) (u i)) := by
  have h : (fun i => vecMulVec (u i) (u i)) = Scov 0 := by
    funext i; simp [Scov]
  rw [h]
  simpa using cond17 0 le_rfl

/-- The nondegenerate example: all covariances are positive definite, (1.7) holds,
(1.5) and (1.6) fail. -/
theorem nondegenerate (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1/3600) :
    (∀ i, (Scov ε i).PosDef) ∧ (Starg (1/3 + ε)).PosDef ∧
      Cond17 (Starg (1/3 + ε)) (Scov ε) ∧ ¬ Cond15 (Starg (1/3 + ε)) (Scov ε) ∧
      ¬ Cond16 (Starg (1/3 + ε)) (Scov ε) := by
  refine ⟨fun i => ?_, PosDef.one.smul (by linarith), cond17 ε hε.le, ?_, not_cond16 ε hε.le hε'⟩
  · refine PosDef.posSemidef_add ?_ (PosDef.one.smul hε)
    simpa using posSemidef_vecMulVec_self_star (u i)
  · rw [cond15_target_iff ε hε.le]
    linarith

end MIXEX

#print axioms MIXEX.cond17
#print axioms MIXEX.cond17_zero
#print axioms MIXEX.trace_bound
#print axioms MIXEX.trace_bound_zero
#print axioms MIXEX.cond15_iff
#print axioms MIXEX.cond15_target_iff
#print axioms MIXEX.not_cond15
#print axioms MIXEX.not_cov_ge
#print axioms MIXEX.not_cond16
#print axioms MIXEX.not_cond16_zero
#print axioms MIXEX.nondegenerate
