import Mathlib

/-!
# Conjecture 4.1 and Remark 4.2 of arXiv:2604.11922v2 (finite free additive convolution)
-/

open Polynomial Finset Matrix
open scoped Nat Topology ContDiff

noncomputable section

namespace Hashemi

/-! ## Definitions -/

/-- Monic probabilists' Hermite polynomial `He_n` over `ℝ`. -/
def he (n : ℕ) : ℝ[X] := (hermite n).map (Int.castRingHom ℝ)

/-- `a_i` in `f(x) = ∑ (-1)^i a_i x^(n-i)`. -/
def aCoef (n : ℕ) (f : ℝ[X]) (i : ℕ) : ℝ := (-1) ^ i * f.coeff (n - i)

/-- `c_k = ∑_{i+j=k} (n-i)!(n-j)!/(n!(n-k)!) a_i b_j`. -/
def cCoef (n : ℕ) (f g : ℝ[X]) (k : ℕ) : ℝ :=
  ∑ i ∈ range (k + 1),
    (((n - i)! : ℝ) * ((n - (k - i))! : ℝ)) / ((n ! : ℝ) * ((n - k)! : ℝ))
      * aCoef n f i * aCoef n g (k - i)

/-- The finite free additive convolution `f ⊞_n g = ∑ (-1)^k c_k x^(n-k)`. -/
def conv (n : ℕ) (f g : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ range (n + 1), C ((-1) ^ k * cCoef n f g k) * X ^ (n - k)

/-- `f_α(x) = ∏ (x - α_j)`. -/
def fpoly {n : ℕ} (α : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (α i))

/-- `Ω` is a root map of `⊞_n` near `p0`: for all `(α,β)` near `p0`, `Ω (α,β)` is the strictly
increasing list of the roots of `f_α ⊞_n f_β`. -/
def IsRootMapNear {n : ℕ} (Ω : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ))
    (p0 : (Fin n → ℝ) × (Fin n → ℝ)) : Prop :=
  ∀ᶠ p in 𝓝 p0, StrictMono (Ω p) ∧ conv n (fpoly p.1) (fpoly p.2) = fpoly (Ω p)

/-- Equation (15): the Jacobian matrix `∂Ω(·, h)/∂α` at `α = h`. -/
def jacobianE {n : ℕ} (Ω : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ)) (h : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (fun α => Ω (α, h)) h).toLinearMap

/-- `(e_k)_i = sqrt(n!/m!) He_m(h_i) / He_n'(h_i)` with `m = n-1-k`. -/
def evec (n : ℕ) (h : Fin n → ℝ) (k : Fin n) : Fin n → ℝ := fun i =>
  Real.sqrt ((n ! : ℝ) / ((n - 1 - (k : ℕ))! : ℝ)) * (he (n - 1 - (k : ℕ))).eval (h i)
    / (derivative (he n)).eval (h i)

/-- The eigenvalue `2^(-k/2)`. -/
def lam (k : ℕ) : ℝ := (2 : ℝ) ^ (-(k : ℝ) / 2)

/-- The matrix with columns `e_k`. -/
def Umat (n : ℕ) (h : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k => evec n h k i

/-- The closed form `∑ 2^(-k/2) e_k e_kᵀ`. -/
def Emat (n : ℕ) (h : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Umat n h * diagonal (fun k : Fin n => lam k) * (Umat n h)ᵀ

/-! ## Hermite polynomials -/

lemma he_zero : he 0 = 1 := by simp [he]

lemma he_one : he 1 = X := by simp [he]

lemma he_succ (n : ℕ) : he (n + 1) = X * he n - derivative (he n) := by
  simp only [he, hermite_succ, Polynomial.map_sub, Polynomial.map_mul, map_X, derivative_map]

lemma derivative_he (n : ℕ) : derivative (he (n + 1)) = C ((n : ℝ) + 1) * he n := by
  induction n with
  | zero => simp [he_one, he_zero]
  | succ n ih =>
    have h1 : derivative (he (n + 1 + 1))
        = he (n + 1) + C ((n : ℝ) + 1) * (X * he n - derivative (he n)) := by
      rw [he_succ (n + 1), derivative_sub, derivative_mul, derivative_X, ih, derivative_C_mul]
      ring
    rw [h1, ← he_succ n]
    push_cast
    simp only [map_add, map_one]
    ring

lemma he_add_two (n : ℕ) : he (n + 2) = X * he (n + 1) - C ((n : ℝ) + 1) * he n := by
  rw [he_succ (n + 1), derivative_he]

lemma he_monic (n : ℕ) : (he n).Monic := (hermite_monic n).map _

lemma he_natDegree (n : ℕ) : (he n).natDegree = n := by
  rw [he, (hermite_monic n).natDegree_map, natDegree_hermite]

lemma iterate_derivative_he (n k : ℕ) (hk : k ≤ n) :
    derivative^[k] (he n) = C ((n.descFactorial k : ℕ) : ℝ) * he (n - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega), derivative_C_mul]
    obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
    have hm' : n - (k + 1) = m := by omega
    rw [hm, hm', derivative_he, ← mul_assoc, ← map_mul, Nat.descFactorial_succ, hm]
    congr 2
    push_cast
    ring

/-! ## The operator `exp(-D²/2)` -/

/-- Taylor coefficients of `exp(-t²/2)`, written as `He_j(0)/j!`. -/
def cc (j : ℕ) : ℝ := (he j).eval 0 / (j ! : ℝ)

lemma cc_zero : cc 0 = 1 := by simp [cc, he_zero]

lemma cc_one : cc 1 = 0 := by simp [cc, he_one]

lemma cc_rec (j : ℕ) : cc (j + 2) * ((j : ℝ) + 2) = -cc j := by
  have e : (he (j + 2)).eval 0 = -(((j : ℝ) + 1) * (he j).eval 0) := by
    rw [he_add_two]; simp
  have f : ((j + 2)! : ℝ) = ((j : ℝ) + 2) * (((j : ℝ) + 1) * (j ! : ℝ)) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have : (j ! : ℝ) ≠ 0 := by positivity
  have : (j : ℝ) + 1 ≠ 0 := by positivity
  have : (j : ℝ) + 2 ≠ 0 := by positivity
  unfold cc
  rw [e, f]
  field_simp

def Top (N : ℕ) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  ∑ j ∈ range (N + 1), cc j • ((derivative : ℝ[X] →ₗ[ℝ] ℝ[X]) ^ j)

lemma Top_apply (N : ℕ) (p : ℝ[X]) : Top N p = ∑ j ∈ range (N + 1), cc j • derivative^[j] p := by
  simp [Top, LinearMap.sum_apply, Module.End.pow_apply]

lemma iterate_derivative_X_mul' (p : ℝ[X]) (j : ℕ) :
    derivative^[j + 1] (X * p)
      = X * derivative^[j + 1] p + C ((j : ℝ) + 1) * derivative^[j] p := by
  induction j with
  | zero => simp [derivative_mul, add_comm]
  | succ j ih =>
    rw [Function.iterate_succ_apply' derivative (j + 1), ih, derivative_add, derivative_mul,
      derivative_C_mul, derivative_X,
      ← Function.iterate_succ_apply' derivative (j + 1),
      ← Function.iterate_succ_apply' derivative j]
    push_cast
    simp only [map_add, map_one, Nat.succ_eq_add_one]
    ring

lemma Top_X_mul (N : ℕ) (p : ℝ[X]) (hp : p.natDegree < N) :
    Top N (X * p) = X * Top N p - Top N (derivative p) := by
  have hN : derivative^[N] p = 0 := iterate_derivative_eq_zero hp
  have hN1 : derivative^[N + 1] p = 0 := iterate_derivative_eq_zero (by omega)
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have A : Top (M + 1) (X * p) = X * Top (M + 1) p
      + ∑ j ∈ range (M + 1), (cc (j + 1) * ((j : ℝ) + 1)) • derivative^[j] p := by
    rw [Top_apply, Top_apply, sum_range_succ' _ (M + 1), sum_range_succ' _ (M + 1), mul_add,
      mul_sum, add_right_comm, ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun j _ => ?_
      rw [iterate_derivative_X_mul']
      simp only [smul_eq_C_mul, map_mul]
      ring
    · simp [mul_smul_comm]
  have B : ∑ j ∈ range (M + 1), (cc (j + 1) * ((j : ℝ) + 1)) • derivative^[j] p
      = - Top (M + 1) (derivative p) := by
    rw [Top_apply, sum_range_succ' _ M, cc_one]
    simp only [zero_mul, zero_smul, add_zero, ← Function.iterate_succ_apply,
      Nat.succ_eq_add_one]
    rw [sum_range_succ _ (M + 1), sum_range_succ _ M, hN, hN1]
    simp only [smul_zero, add_zero]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := cc_rec i
    have e : cc (i + 1 + 1) * (((i + 1 : ℕ) : ℝ) + 1) = -cc i := by
      rw [← this]; push_cast; ring
    rw [e, neg_smul]
  rw [A, B, sub_eq_add_neg]

/-- `(exp(-D²/2) He_m)(x) = 2^(m/2) He_m(x/√2)`. -/
lemma eval_Top_he (N m : ℕ) (hm : m ≤ N) (x : ℝ) :
    (Top N (he m)).eval x = Real.sqrt 2 ^ m * (he m).eval (x / Real.sqrt 2) := by
  have s2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have s0 : Real.sqrt 2 ≠ 0 := by positivity
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 =>
      have : Top N 1 = 1 := by
        rw [Top_apply, sum_range_succ', sum_eq_zero, cc_zero]
        · simp
        · intro j _
          rw [iterate_derivative_eq_zero (by simp), smul_zero]
      simp [he_zero, this]
    | 1 =>
      have : Top N X = X := by
        obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
        rw [Top_apply, sum_range_succ', sum_range_succ', sum_eq_zero, cc_zero, cc_one]
        · simp
        · intro j _
          rw [iterate_derivative_eq_zero (by simp), smul_zero]
      rw [he_one, this]; simp; field_simp
    | m + 2 =>
      have rec' : Top N (he (m + 2))
          = X * Top N (he (m + 1)) - C (2 * ((m : ℝ) + 1)) * Top N (he m) := by
        rw [he_add_two, map_sub, Top_X_mul N _ (by rw [he_natDegree]; omega), derivative_he,
          ← smul_eq_C_mul (a := (m : ℝ) + 1), map_smul, smul_eq_C_mul]
        simp only [map_mul, map_ofNat]
        ring
      rw [rec', eval_sub, eval_mul, eval_mul, eval_X, eval_C, ih (m + 1) (by omega) (by omega),
        ih m (by omega) (by omega), he_add_two]
      simp only [eval_sub, eval_mul, eval_X, eval_C, pow_succ]
      set a := (he (m + 1)).eval (x / Real.sqrt 2)
      set b := (he m).eval (x / Real.sqrt 2)
      set s := Real.sqrt 2
      have hx : x / s * s = x := div_mul_cancel₀ x s0
      linear_combination (-(s ^ m * s * a)) * hx + ((m : ℝ) + 1) * s ^ m * b * s2

/-! ## The convolution as a differential operator -/

lemma coeff_conv (n : ℕ) (f g : ℝ[X]) (d : ℕ) :
    (conv n f g).coeff d = if d ≤ n then (-1) ^ (n - d) * cCoef n f g (n - d) else 0 := by
  unfold conv
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with hd
  · rw [sum_eq_single (n - d)]
    · rw [if_pos (by omega)]
    · intro k hk hne
      rw [mem_range] at hk
      rw [if_neg (by omega)]
    · intro h
      exact absurd (mem_range.2 (by omega)) h
  · refine sum_eq_zero fun k _ => ?_
    rw [if_neg (by omega)]

lemma conv_eq (n : ℕ) (f g : ℝ[X]) (hf : f.natDegree ≤ n) :
    conv n f g = ∑ j ∈ range (n + 1),
      C (((n - j)! : ℝ) * g.coeff (n - j) / (n ! : ℝ)) * derivative^[j] f := by
  ext d
  rw [coeff_conv, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_iterate_derivative, nsmul_eq_mul]
  have hz : ∀ j, n < d + j → f.coeff (d + j) = 0 := fun j hj =>
    coeff_eq_zero_of_natDegree_lt (by omega)
  split_ifs with hd
  · set k := n - d with hk
    rw [← sum_subset (range_mono (show k + 1 ≤ n + 1 by omega)) (fun j _ hj => by
      rw [mem_range] at hj
      rw [hz j (by omega), mul_zero, mul_zero])]
    unfold cCoef
    rw [mul_sum, ← sum_range_reflect (fun j => ((n - j)! : ℝ) * g.coeff (n - j) / (n ! : ℝ)
        * (((d + j).descFactorial j : ℝ) * f.coeff (d + j)))]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have e1 : d + (k + 1 - 1 - i) = n - i := by omega
    have e2 : k + 1 - 1 - i = k - i := by omega
    have e3 : n - k = d := by omega
    rw [e1, e2, e3]
    have e4 : (((n - i).descFactorial (k - i) : ℕ) : ℝ) = ((n - i)! : ℝ) / (d ! : ℝ) := by
      have := Nat.factorial_mul_descFactorial (show k - i ≤ n - i by omega)
      have e5 : n - i - (k - i) = d := by omega
      rw [e5] at this
      rw [eq_div_iff (by positivity)]
      exact_mod_cast (mul_comm _ _).trans this
    rw [e4]
    unfold aCoef
    have sgn : (-1 : ℝ) ^ k * ((-1) ^ i * (-1) ^ (k - i)) = 1 := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega), ← mul_pow]
      norm_num
    have : (n ! : ℝ) ≠ 0 := by positivity
    have : (d ! : ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination (f.coeff (n - i) * g.coeff (n - (k - i))) * sgn
  · symm
    exact sum_eq_zero fun j _ => by rw [hz j (by omega), mul_zero, mul_zero]

lemma conv_he (n : ℕ) (f : ℝ[X]) (hf : f.natDegree ≤ n) : conv n f (he n) = Top n f := by
  rw [conv_eq n f _ hf, Top_apply]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [smul_eq_C_mul]
  congr 2
  have h1 := congrArg (fun p : ℝ[X] => p.coeff 0) (iterate_derivative_he n (n - j) (by omega))
  have e : n - (n - j) = j := by omega
  simp only [coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul,
    coeff_C_mul, e] at h1
  have h2 := Nat.factorial_mul_descFactorial (show n - j ≤ n by omega)
  rw [e] at h2
  unfold cc
  rw [← coeff_zero_eq_eval_zero, h1, ← h2]
  have : (j ! : ℝ) ≠ 0 := by positivity
  have : ((n.descFactorial (n - j) : ℕ) : ℝ) ≠ 0 := by
    have : n.descFactorial (n - j) ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
    exact_mod_cast this
  push_cast
  field_simp

/-! ## Products of linear factors -/

lemma fpoly_monic {n : ℕ} (α : Fin n → ℝ) : (fpoly α).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

lemma fpoly_natDegree {n : ℕ} (α : Fin n → ℝ) : (fpoly α).natDegree = n := by
  rw [fpoly, natDegree_finsetProd_X_sub_C_eq_card, card_univ, Fintype.card_fin]

lemma eval_fpoly_self {n : ℕ} (α : Fin n → ℝ) (i : Fin n) : (fpoly α).eval (α i) = 0 := by
  rw [fpoly, eval_prod]
  exact prod_eq_zero (mem_univ i) (by simp)

lemma fpoly_inj {n : ℕ} {α β : Fin n → ℝ} (ha : StrictMono α) (hb : StrictMono β)
    (h : fpoly α = fpoly β) : α = β := by
  have key : ∀ γ : Fin n → ℝ, (fpoly γ).roots = univ.val.map γ := by
    intro γ
    have : fpoly γ = ((univ.val.map γ).map (fun a => X - C a)).prod := by
      rw [Multiset.map_map]; rfl
    rw [this, roots_multiset_prod_X_sub_C]
  have hm : univ.val.map α = univ.val.map β := by rw [← key, ← key, h]
  refine (ha.range_inj hb).1 ?_
  ext x
  have := congrArg (fun s : Multiset ℝ => x ∈ s) hm
  simpa [Multiset.mem_map] using this

lemma eq_fpoly_of_roots {n : ℕ} (p : ℝ[X]) (hp : p.Monic) (hd : p.natDegree = n)
    (r : Fin n → ℝ) (hr : Function.Injective r) (h0 : ∀ i, p.eval (r i) = 0) : p = fpoly r := by
  rw [← sub_eq_zero]
  by_contra hne
  have hdeg : (p - fpoly r).degree < p.degree := by
    refine degree_sub_lt_left ?_ hp.ne_zero ?_
    · rw [degree_eq_natDegree hp.ne_zero, degree_eq_natDegree (fpoly_monic r).ne_zero,
        hd, fpoly_natDegree]
    · rw [hp.leadingCoeff, (fpoly_monic r).leadingCoeff]
  have : (p - fpoly r).natDegree < Fintype.card (Fin n) := by
    have := natDegree_lt_natDegree hne hdeg
    rw [hd] at this
    rwa [Fintype.card_fin]
  exact hne (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hr
    (fun i => by rw [eval_sub, h0, eval_fpoly_self, sub_zero]) this)

/-! ## The Hermite polynomial has `n` distinct real roots -/

def Jmat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
  if (j : ℕ) = (i : ℕ) + 1 then Real.sqrt (j : ℕ)
  else if (i : ℕ) = (j : ℕ) + 1 then Real.sqrt (i : ℕ) else 0

lemma Jmat_herm (n : ℕ) : (Jmat n).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, Jmat, of_apply, star_trivial]
  split_ifs <;> first | rfl | omega

lemma Jmat_row (n : ℕ) (V : ℕ → ℝ) (hV : V n = 0) (k : ℕ) (hk : k < n) :
    ∑ j : Fin n, Jmat n ⟨k, hk⟩ j * V j
      = Real.sqrt (k + 1 : ℕ) * V (k + 1) + Real.sqrt (k : ℕ) * V (k - 1) := by
  have : ∀ j : Fin n, Jmat n ⟨k, hk⟩ j * V j
      = (fun m : ℕ => (if m = k + 1 then Real.sqrt (m : ℕ) * V m else 0)
          + (if k = m + 1 then Real.sqrt (k : ℕ) * V m else 0)) j := by
    intro j
    simp only [Jmat, of_apply]
    split_ifs <;> first | omega | ring
  rw [sum_congr rfl fun j _ => this j, Fin.sum_univ_eq_sum_range
    (fun m : ℕ => (if m = k + 1 then Real.sqrt (m : ℕ) * V m else 0)
          + (if k = m + 1 then Real.sqrt (k : ℕ) * V m else 0)), sum_add_distrib]
  congr 1
  · rw [sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [mem_range] at h
      have : k + 1 = n := by omega
      rw [this, hV, mul_zero]
  · cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_right_cancel_iff, sum_ite_eq, Nat.add_sub_cancel]
      rw [if_pos (mem_range.2 (by omega))]

lemma Jmat_eigen (n : ℕ) (lm : ℝ) (v : Fin n → ℝ) (hv : Jmat n *ᵥ v = lm • v) (hne : v ≠ 0) :
    (he n).eval lm = 0 ∧ ∃ a : ℝ, a ≠ 0 ∧
      ∀ i : Fin n, v i = a * ((he i).eval lm / Real.sqrt ((i : ℕ)! : ℝ)) := by
  set V : ℕ → ℝ := fun k => if h : k < n then v ⟨k, h⟩ else 0 with hVdef
  have hVn : V n = 0 := by simp [hVdef]
  have hVi : ∀ i : Fin n, V i = v i := fun i => by simp [hVdef, i.isLt]
  set W : ℕ → ℝ := fun k => Real.sqrt (k ! : ℝ) * V k with hWdef
  have rec' : ∀ k < n, W (k + 1) + (k : ℝ) * W (k - 1) = lm * W k := by
    intro k hk
    have h1 := congrFun hv ⟨k, hk⟩
    have h2 : (Jmat n *ᵥ v) ⟨k, hk⟩ = ∑ j : Fin n, Jmat n ⟨k, hk⟩ j * V j :=
      by simp only [mulVec, dotProduct, hVi]
    rw [h2, Jmat_row n V hVn k hk, Pi.smul_apply, smul_eq_mul, ← hVi] at h1
    have a : Real.sqrt ((k + 1)! : ℝ) = Real.sqrt (k ! : ℝ) * Real.sqrt (k + 1 : ℕ) := by
      rw [Nat.factorial_succ, mul_comm, Nat.cast_mul, Real.sqrt_mul (by positivity)]
    have b : (k : ℝ) * (Real.sqrt ((k - 1)! : ℝ) * V (k - 1))
        = Real.sqrt (k ! : ℝ) * (Real.sqrt (k : ℕ) * V (k - 1)) := by
      cases k with
      | zero => simp
      | succ m =>
        have s : Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) :=
          Real.mul_self_sqrt (by positivity)
        have f : Real.sqrt ((m + 1)! : ℝ)
            = Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt (m ! : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
        rw [Nat.add_sub_cancel, f]
        linear_combination (-(Real.sqrt (m ! : ℝ) * V m)) * s
    simp only [hWdef]
    rw [a, b]
    linear_combination (Real.sqrt (k ! : ℝ)) * h1
  have sol : ∀ k ≤ n, W k = W 0 * (he k).eval lm := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      match k with
      | 0 => simp [he_zero]
      | 1 =>
        have := rec' 0 (by omega)
        simp only [zero_add, Nat.cast_zero, zero_mul, add_zero] at this
        rw [this, he_one, eval_X, mul_comm]
      | k + 2 =>
        have := rec' (k + 1) (by omega)
        rw [Nat.add_sub_cancel, ih (k + 1) (by omega) (by omega),
          ih k (by omega) (by omega)] at this
        rw [he_add_two]
        simp only [eval_sub, eval_mul, eval_X, eval_C]
        push_cast at this
        linear_combination this
  have hW0 : W 0 ≠ 0 := by
    intro h0
    apply hne
    funext i
    have := sol i (le_of_lt i.isLt)
    rw [h0, zero_mul] at this
    have s : Real.sqrt ((i : ℕ)! : ℝ) ≠ 0 := by positivity
    rw [← hVi i]
    exact (mul_eq_zero.1 this).resolve_left s
  refine ⟨?_, W 0, hW0, fun i => ?_⟩
  · have := sol n le_rfl
    have hWn : W n = 0 := by simp only [hWdef, hVn, mul_zero]
    rw [hWn] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hW0
  · have := sol i (le_of_lt i.isLt)
    have s : Real.sqrt ((i : ℕ)! : ℝ) ≠ 0 := by positivity
    rw [← hVi i, mul_div_assoc', eq_div_iff s, mul_comm]
    exact this

/-- `He_n` has `n` simple real roots. -/
theorem exists_roots (n : ℕ) : ∃ h : Fin n → ℝ, StrictMono h ∧ he n = fpoly h := by
  have hJ := Jmat_herm n
  set b := hJ.eigenvectorBasis
  set l := hJ.eigenvalues
  have hb : ∀ i, (b i : Fin n → ℝ) ≠ 0 := by
    intro i h
    have : b i = 0 := by ext j; exact congrFun h j
    exact b.orthonormal.ne_zero i this
  have E := fun i => Jmat_eigen n (l i) (b i) (hJ.mulVec_eigenvectorBasis i) (hb i)
  have inj : Function.Injective l := by
    intro i j hij
    by_contra hne
    obtain ⟨-, a, ha, hai⟩ := E i
    obtain ⟨-, c, hc, hcj⟩ := E j
    have : b j = (c / a) • b i := by
      ext k
      rw [PiLp.smul_apply, hcj k, hai k, ← hij, smul_eq_mul]
      field_simp
    have o := b.orthonormal.inner_eq_zero hne
    rw [this, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one] at o
    simp [ha, hc] at o
  set s := univ.image l with hs
  have hcard : s.card = n := by
    rw [hs, card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  refine ⟨s.orderEmbOfFin hcard, (s.orderEmbOfFin hcard).strictMono, ?_⟩
  refine eq_fpoly_of_roots _ (he_monic n) (he_natDegree n) _
    (s.orderEmbOfFin hcard).injective fun i => ?_
  obtain ⟨j, -, hj⟩ := mem_image.1 (s.orderEmbOfFin_mem hcard i)
  rw [← hj]
  exact (E j).1

/-! ## Christoffel–Darboux and orthonormality of the `e_k` -/

lemma cd_off (x y : ℝ) (m : ℕ) :
    (x - y) * ∑ k ∈ range (m + 1), (he k).eval x * (he k).eval y / (k ! : ℝ)
      = ((he (m + 1)).eval x * (he m).eval y - (he m).eval x * (he (m + 1)).eval y)
          / (m ! : ℝ) := by
  induction m with
  | zero => simp [he_zero, he_one]
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih, he_add_two m]
    simp only [eval_sub, eval_mul, eval_X, eval_C]
    have f : (((m + 1)! : ℕ) : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have : (m ! : ℝ) ≠ 0 := by positivity
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [f]
    field_simp
    ring

lemma cd_diag (x : ℝ) (m : ℕ) :
    ∑ k ∈ range (m + 1), (he k).eval x * (he k).eval x / (k ! : ℝ)
      = (((m : ℝ) + 1) * (he m).eval x ^ 2
          - (he (m + 1)).eval x * (derivative (he m)).eval x) / (m ! : ℝ) := by
  induction m with
  | zero => simp [he_zero]
  | succ m ih =>
    have r : (he (m + 1)).eval x = x * (he m).eval x - (derivative (he m)).eval x := by
      rw [he_succ]; simp
    rw [sum_range_succ, ih, he_add_two m, derivative_he]
    simp only [eval_sub, eval_mul, eval_X, eval_C]
    have f : (((m + 1)! : ℕ) : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have : (m ! : ℝ) ≠ 0 := by positivity
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [f]
    field_simp
    push_cast
    linear_combination (-(((m : ℝ) + 1) * (he (m + 1)).eval x)) * r

section Roots

variable {n : ℕ} {h : Fin n → ℝ} (hh : StrictMono h) (hr : he n = fpoly h)
include hh hr

omit hh in
lemma root_eval (i : Fin n) : (he n).eval (h i) = 0 := by rw [hr]; exact eval_fpoly_self h i

lemma deriv_eval_ne (i : Fin n) : (derivative (he n)).eval (h i) ≠ 0 := by
  have : fpoly h = Lagrange.nodal univ h := (Lagrange.nodal_eq _ _).symm
  rw [hr, this, Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ i), Lagrange.eval_nodal]
  refine prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 fun e => ?_
  exact (mem_erase.1 hj).1 (hh.injective e.symm)

lemma Umat_mul_transpose : Umat n h * (Umat n h)ᵀ = 1 := by
  ext i j
  have hn : 0 < n := i.pos
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have di := deriv_eval_ne hh hr i
  have dj := deriv_eval_ne hh hr j
  have step : (Umat n h * (Umat n h)ᵀ) i j
      = (n ! : ℝ) / ((derivative (he n)).eval (h i) * (derivative (he n)).eval (h j))
        * ∑ k ∈ range n, (he k).eval (h i) * (he k).eval (h j) / (k ! : ℝ) := by
    rw [Matrix.mul_apply, ← sum_range_reflect
      (fun k => (he k).eval (h i) * (he k).eval (h j) / (k ! : ℝ)), mul_sum]
    rw [← Fin.sum_univ_eq_sum_range (fun k => (n ! : ℝ)
        / ((derivative (he n)).eval (h i) * (derivative (he n)).eval (h j))
        * ((he (n - 1 - k)).eval (h i) * (he (n - 1 - k)).eval (h j) / ((n - 1 - k)! : ℝ)))]
    refine sum_congr rfl fun k _ => ?_
    simp only [Umat, transpose_apply, of_apply, evec]
    have s := Real.mul_self_sqrt (show (0 : ℝ) ≤ (n ! : ℝ) / ((n - 1 - (k : ℕ))! : ℝ) by positivity)
    set q := Real.sqrt ((n ! : ℝ) / ((n - 1 - (k : ℕ))! : ℝ))
    have f : ((n - 1 - (k : ℕ))! : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff f] at s
    field_simp
    linear_combination ((he (n - 1 - (k : ℕ))).eval (h i) * (he (n - 1 - (k : ℕ))).eval (h j)) * s
  rw [step, Matrix.one_apply]
  have d1 : ∀ x : ℝ, (derivative (he (m + 1))).eval x = ((m : ℝ) + 1) * (he m).eval x := by
    intro x; rw [derivative_he]; simp
  have zi : (he (m + 1)).eval (h i) = 0 := hm ▸ root_eval hr i
  have zj : (he (m + 1)).eval (h j) = 0 := hm ▸ root_eval hr j
  have rg : range n = range (m + 1) := by rw [hm]
  split_ifs with hij
  · subst hij
    rw [rg, cd_diag, zi, zero_mul, sub_zero]
    have e1 : (derivative (he n)).eval (h i) = ((m : ℝ) + 1) * (he m).eval (h i) := by
      rw [← d1, ← hm]
    have e2 : (n ! : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
      rw [hm, Nat.factorial_succ]; push_cast; ring
    have : (he m).eval (h i) ≠ 0 := by
      rw [e1] at di; exact right_ne_zero_of_mul di
    have : (m ! : ℝ) ≠ 0 := by positivity
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [e1, e2]
    field_simp
  · have c := cd_off (h i) (h j) m
    rw [zi, zj] at c
    simp only [zero_mul, mul_zero, sub_zero, zero_div] at c
    have : h i - h j ≠ 0 := sub_ne_zero.2 (hh.injective.ne hij)
    rw [rg, (mul_eq_zero.1 c).resolve_left this, mul_zero]

lemma Umat_transpose_mul : (Umat n h)ᵀ * Umat n h = 1 :=
  mul_eq_one_comm.1 (Umat_mul_transpose hh hr)

/-- The `e_k` are orthonormal. -/
theorem evec_orthonormal (k l : Fin n) : evec n h k ⬝ᵥ evec n h l = if k = l then 1 else 0 := by
  have := congrFun (congrFun (Umat_transpose_mul hh hr) k) l
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  exact this

theorem Emat_evec (k : Fin n) : Emat n h *ᵥ evec n h k = lam k • evec n h k := by
  have e : evec n h k = Umat n h *ᵥ Pi.single k 1 := by
    funext i; simp [Umat]
  have : Emat n h * Umat n h = Umat n h * diagonal (fun k : Fin n => lam k) := by
    rw [Emat, mul_assoc, Umat_transpose_mul hh hr, mul_one]
  conv_lhs => rw [e, mulVec_mulVec, this, ← mulVec_mulVec]
  have : diagonal (fun k : Fin n => lam k) *ᵥ Pi.single k 1 = lam k • Pi.single k (1 : ℝ) := by
    funext i
    rw [mulVec_diagonal]
    by_cases hi : i = k
    · subst hi; simp
    · simp [hi]
  rw [this, mulVec_smul, ← e]

/-- `e_0 = 1/√n`. -/
theorem evec_zero (hn : 0 < n) (i : Fin n) : evec n h ⟨0, hn⟩ i = 1 / Real.sqrt n := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have di := deriv_eval_ne hh hr i
  have d1 : (derivative (he n)).eval (h i) = (n : ℝ) * (he (n - 1)).eval (h i) := by
    have : derivative (he n) = C (n : ℝ) * he (n - 1) := by
      have := derivative_he m
      rw [show m = n - 1 by omega] at this
      rw [show n - 1 + 1 = n by omega] at this
      rw [this]
      congr 2
      have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [this]; ring
    rw [this]; simp
  have f : (n ! : ℝ) / ((n - 1)! : ℝ) = n := by
    rw [div_eq_iff (by positivity)]
    exact_mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
  have nz : (he (n - 1)).eval (h i) ≠ 0 := by
    rw [d1] at di; exact right_ne_zero_of_mul di
  have s : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by positivity)
  have s0 : Real.sqrt n ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have n0 : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  simp only [evec, Nat.sub_zero]
  rw [f, d1]
  field_simp
  linear_combination s

omit hh hr in
lemma lam_pos (k : ℕ) : 0 < lam k := Real.rpow_pos_of_pos (by norm_num) _

omit hh hr in
lemma lam_zero : lam 0 = 1 := by simp [lam]

omit hh hr in
lemma lam_eq (k : ℕ) : lam k = (Real.sqrt 2)⁻¹ ^ k := by
  rw [lam, Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

/-- `E_n 1 = 1`. -/
theorem Emat_one (hn : 0 < n) : Emat n h *ᵥ (fun _ => 1) = fun _ => 1 := by
  have s0 : Real.sqrt n ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have e : (fun _ : Fin n => (1 : ℝ)) = Real.sqrt n • evec n h ⟨0, hn⟩ := by
    funext i
    rw [Pi.smul_apply, evec_zero hh hr hn, smul_eq_mul]
    field_simp
  conv_lhs => rw [e, mulVec_smul, Emat_evec hh hr]
  rw [lam_zero, one_smul, ← e]

omit hh hr in
theorem Emat_isSymm : (Emat n h).IsSymm := by
  unfold Matrix.IsSymm Emat
  rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, mul_assoc]

theorem Emat_posDef : (Emat n h).PosDef := by
  have d : (diagonal (fun k : Fin n => lam k)).PosDef := PosDef.diagonal fun k => lam_pos _
  have inj : Function.Injective (Umat n h).vecMul := by
    intro x y hxy
    have := congrArg (fun v => v ᵥ* (Umat n h)ᵀ) hxy
    simpa [vecMul_vecMul, Umat_mul_transpose hh hr] using this
  have := d.mul_mul_conjTranspose_same inj
  rwa [conjTranspose_eq_transpose_of_trivial] at this

omit hh hr in
/-- The entries of `E_n` (spectral decomposition of PROOF.md). -/
theorem Emat_apply (i j : Fin n) :
    Emat n h i j = ∑ k : Fin n, lam k * evec n h k i * evec n h k j := by
  unfold Emat
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_diagonal]
  simp only [Umat, transpose_apply, of_apply]
  ring

end Roots

/-! ## Variance-one normalisation -/

theorem roots_normalised {n : ℕ} (hn : 2 ≤ n) {h : Fin n → ℝ} (hh : StrictMono h)
    (hr : he n = fpoly h) :
    ∑ i, (Real.sqrt ((n : ℝ) - 1))⁻¹ * h i = 0 ∧
      (∑ i, ((Real.sqrt ((n : ℝ) - 1))⁻¹ * h i) ^ 2) / n = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have v : evec (m + 2) h ⟨1, by omega⟩
      = fun i => (Real.sqrt (((m + 2)! : ℝ) / (m ! : ℝ)) / (((m : ℝ) + 2) * ((m : ℝ) + 1))) * h i := by
    funext i
    have di := deriv_eval_ne hh hr i
    have zi := root_eval hr i
    have d1 : (derivative (he (m + 2))).eval (h i) = ((m : ℝ) + 2) * (he (m + 1)).eval (h i) := by
      rw [derivative_he, eval_mul, eval_C]; push_cast; ring
    rw [he_add_two] at zi
    simp only [eval_sub, eval_mul, eval_X, eval_C] at zi
    rw [d1] at di
    have nz : (he (m + 1)).eval (h i) ≠ 0 := right_ne_zero_of_mul di
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    have : (m : ℝ) + 2 ≠ 0 := by positivity
    simp only [evec]
    rw [show m + 2 - 1 - 1 = m by omega, d1]
    field_simp
    linear_combination (-1 : ℝ) * zi
  have s := Real.mul_self_sqrt (show (0 : ℝ) ≤ ((m + 2)! : ℝ) / (m ! : ℝ) by positivity)
  have f : ((m + 2)! : ℝ) / (m ! : ℝ) = ((m : ℝ) + 2) * ((m : ℝ) + 1) := by
    rw [div_eq_iff (by positivity), Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  set q := Real.sqrt (((m + 2)! : ℝ) / (m ! : ℝ))
  have q0 : q ≠ 0 := by positivity
  set p : ℝ := ((m : ℝ) + 2) * ((m : ℝ) + 1) with hp
  have p0 : p ≠ 0 := by positivity
  rw [f] at s
  have S1 : ∑ i, h i = 0 := by
    have o := evec_orthonormal hh hr ⟨0, by omega⟩ ⟨1, by omega⟩
    rw [if_neg (by simp [Fin.ext_iff]), v] at o
    simp only [dotProduct, evec_zero hh hr (by omega)] at o
    rw [← mul_sum, ← mul_sum] at o
    have : (1 : ℝ) / Real.sqrt ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    exact (mul_eq_zero.1 ((mul_eq_zero.1 o).resolve_left this)).resolve_left (div_ne_zero q0 p0)
  have S2 : ∑ i, h i ^ 2 = p := by
    have o := evec_orthonormal hh hr ⟨1, by omega⟩ ⟨1, by omega⟩
    rw [if_pos rfl, v] at o
    simp only [dotProduct] at o
    have : ∀ i, q / p * h i * (q / p * h i) = p⁻¹ * h i ^ 2 := by
      intro i
      field_simp
      linear_combination (h i ^ 2) * s
    rw [sum_congr rfl fun i _ => this i, ← mul_sum] at o
    field_simp at o
    linear_combination o
  have e : ((m + 2 : ℕ) : ℝ) - 1 = (m : ℝ) + 1 := by push_cast; ring
  rw [e]
  refine ⟨by rw [← mul_sum, S1, mul_zero], ?_⟩
  have t : (Real.sqrt ((m : ℝ) + 1))⁻¹ ^ 2 = ((m : ℝ) + 1)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  simp only [mul_pow, t]
  rw [← mul_sum, S2, hp]
  have : (m : ℝ) + 1 ≠ 0 := by positivity
  have : (m : ℝ) + 2 ≠ 0 := by positivity
  push_cast
  field_simp

/-! ## Scale invariance -/

def scaleP (n : ℕ) (c : ℝ) (p : ℝ[X]) : ℝ[X] := C (c ^ n) * p.comp (C c⁻¹ * X)

lemma coeff_scaleP (n : ℕ) (c : ℝ) (p : ℝ[X]) (d : ℕ) :
    (scaleP n c p).coeff d = c ^ n * (p.coeff d * c⁻¹ ^ d) := by
  rw [scaleP, coeff_C_mul, comp_C_mul_X_coeff]

lemma fpoly_smul {n : ℕ} (c : ℝ) (hc : c ≠ 0) (α : Fin n → ℝ) :
    fpoly (c • α) = scaleP n c (fpoly α) := by
  unfold fpoly scaleP
  rw [Polynomial.prod_comp]
  have : ∀ i : Fin n, (X - C ((c • α) i) : ℝ[X])
      = C c * ((X - C (α i)).comp (C c⁻¹ * X)) := by
    intro i
    have e : C c * C c⁻¹ = (1 : ℝ[X]) := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    rw [sub_comp, X_comp, C_comp, mul_sub, ← mul_assoc, e, one_mul, Pi.smul_apply, smul_eq_mul,
      map_mul]
  rw [prod_congr rfl fun i _ => this i, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    map_pow]

lemma pow_scale (c : ℝ) (hc : c ≠ 0) (n i : ℕ) (hi : i ≤ n) : c ^ n * c⁻¹ ^ (n - i) = c ^ i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_sub_cancel_left, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hc, one_pow, mul_one]

lemma conv_scale (n : ℕ) (c : ℝ) (hc : c ≠ 0) (f g : ℝ[X]) :
    conv n (scaleP n c f) (scaleP n c g) = scaleP n c (conv n f g) := by
  have a : ∀ p : ℝ[X], ∀ i ≤ n, aCoef n (scaleP n c p) i = c ^ i * aCoef n p i := by
    intro p i hi
    unfold aCoef
    rw [coeff_scaleP, ← pow_scale c hc n i hi]
    ring
  ext d
  rw [coeff_scaleP, coeff_conv, coeff_conv]
  split_ifs with hd
  · have key : cCoef n (scaleP n c f) (scaleP n c g) (n - d)
        = c ^ (n - d) * cCoef n f g (n - d) := by
      unfold cCoef
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      have e : c ^ (n - d) = c ^ i * c ^ (n - d - i) := by
        rw [← pow_add]; congr 1; omega
      rw [a f i (by omega), a g _ (by omega), e]
      ring
    have e := pow_scale c hc n (n - d) (by omega)
    rw [show n - (n - d) = d by omega] at e
    rw [key, ← e]
    ring
  · simp

lemma conv_smul {n : ℕ} (c : ℝ) (hc : c ≠ 0) (α β γ : Fin n → ℝ)
    (hg : conv n (fpoly α) (fpoly β) = fpoly γ) :
    conv n (fpoly (c • α)) (fpoly (c • β)) = fpoly (c • γ) := by
  rw [fpoly_smul c hc, fpoly_smul c hc, fpoly_smul c hc, conv_scale n c hc, hg]

lemma IsRootMapNear.rescale {n : ℕ} {Ω : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ)}
    {p0 : (Fin n → ℝ) × (Fin n → ℝ)} (c : ℝ) (hc : 0 < c) (H : IsRootMapNear Ω p0) :
    IsRootMapNear (fun p => c • Ω (c⁻¹ • p)) (c • p0) := by
  have t : Filter.Tendsto (fun p : (Fin n → ℝ) × (Fin n → ℝ) => c⁻¹ • p) (𝓝 (c • p0)) (𝓝 p0) := by
    have := (continuous_const_smul (T := (Fin n → ℝ) × (Fin n → ℝ)) c⁻¹).tendsto (c • p0)
    rwa [inv_smul_smul₀ hc.ne'] at this
  refine (t.eventually H).mono fun p hp => ⟨?_, ?_⟩
  · intro i j hij
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_lt_mul_of_pos_left (hp.1 hij) hc
  · have := conv_smul c hc.ne' _ _ _ hp.2
    simpa only [Prod.smul_fst, Prod.smul_snd, smul_inv_smul₀ hc.ne'] using this

/-! ## Existence of the smooth root branch -/

lemma contDiff_coeff_prod {n : ℕ} (s : Finset (Fin n)) (k : ℕ) :
    ContDiff ℝ ∞ (fun α : Fin n → ℝ => (∏ i ∈ s, (X - C (α i))).coeff k) := by
  induction s using Finset.induction_on generalizing k with
  | empty => simp only [prod_empty]; exact contDiff_const
  | insert a s ha ih =>
    simp only [prod_insert ha, coeff_mul]
    refine ContDiff.sum fun x _ => ContDiff.mul ?_ (ih _)
    simp only [coeff_sub, coeff_C]
    refine contDiff_const.sub ?_
    split_ifs
    · exact contDiff_apply ℝ (fun _ : Fin n => ℝ) a
    · exact contDiff_const

lemma contDiff_coeff_fpoly {n : ℕ} (k : ℕ) :
    ContDiff ℝ ∞ (fun α : Fin n → ℝ => (fpoly α).coeff k) := contDiff_coeff_prod univ k

lemma natDegree_iterate_le (p : ℝ[X]) (j n : ℕ) (hp : p.natDegree ≤ n) :
    (derivative^[j] p).natDegree ≤ n :=
  (natDegree_iterate_derivative p j).trans (by omega)

lemma contDiff_eval_conv (n : ℕ) :
    ContDiff ℝ ∞ (fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ =>
      (conv n (fpoly q.1.1) (fpoly q.1.2)).eval q.2) := by
  have e : (fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ =>
      (conv n (fpoly q.1.1) (fpoly q.1.2)).eval q.2)
      = fun q => ∑ j ∈ range (n + 1), (((n - j)! : ℝ) * (fpoly q.1.2).coeff (n - j) / (n ! : ℝ))
        * ∑ d ∈ range (n + 1),
          ((d + j).descFactorial j : ℝ) * (fpoly q.1.1).coeff (d + j) * q.2 ^ d := by
    funext q
    rw [conv_eq n _ _ (fpoly_natDegree _).le, eval_finsetSum]
    refine sum_congr rfl fun j _ => ?_
    rw [eval_mul, eval_C, eval_eq_sum_range' (n := n + 1)
      (Nat.lt_succ_of_le (natDegree_iterate_le _ j n (fpoly_natDegree _).le))]
    congr 1
    refine sum_congr rfl fun d _ => ?_
    rw [coeff_iterate_derivative, nsmul_eq_mul]
  rw [e]
  refine ContDiff.sum fun j _ => ContDiff.mul ?_ (ContDiff.sum fun d _ => ?_)
  · have := (contDiff_coeff_fpoly (n := n) (n - j)).comp
      (contDiff_snd.comp (contDiff_fst (𝕜 := ℝ) (E := (Fin n → ℝ) × (Fin n → ℝ)) (F := ℝ)))
    exact (contDiff_const.mul this).div_const _
  · have := (contDiff_coeff_fpoly (n := n) (d + j)).comp
      (contDiff_fst.comp (contDiff_fst (𝕜 := ℝ) (E := (Fin n → ℝ) × (Fin n → ℝ)) (F := ℝ)))
    exact (contDiff_const.mul this).mul (contDiff_snd.pow d)

/-- A smooth root branch through a point with simple root `x0`. -/
lemma root_branch (n : ℕ) (p0 : (Fin n → ℝ) × (Fin n → ℝ)) (x0 : ℝ)
    (h0 : (conv n (fpoly p0.1) (fpoly p0.2)).eval x0 = 0)
    (h1 : (derivative (conv n (fpoly p0.1) (fpoly p0.2))).eval x0 ≠ 0) :
    ∃ ψ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ, ψ p0 = x0 ∧ ContDiffAt ℝ ∞ ψ p0 ∧
      ∀ᶠ p in 𝓝 p0, (conv n (fpoly p.1) (fpoly p.2)).eval (ψ p) = 0 := by
  set F := fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ =>
    (conv n (fpoly q.1.1) (fpoly q.1.2)).eval q.2 with hF
  have cdf : ContDiffAt ℝ ∞ F (p0, x0) := (contDiff_eval_conv n).contDiffAt
  have hd : HasFDerivAt F (fderiv ℝ F (p0, x0)) (p0, x0) :=
    (cdf.differentiableAt (by simp)).hasFDerivAt
  have inr : HasFDerivAt (fun x : ℝ => (p0, x))
      (ContinuousLinearMap.inr ℝ ((Fin n → ℝ) × (Fin n → ℝ)) ℝ) x0 := hasFDerivAt_prodMk_right p0 x0
  have c1 := (hd.comp x0 inr).hasDerivAt
  have c2 : HasDerivAt (F ∘ fun x : ℝ => (p0, x))
      ((derivative (conv n (fpoly p0.1) (fpoly p0.2))).eval x0) x0 :=
    (conv n (fpoly p0.1) (fpoly p0.2)).hasDerivAt x0
  have u := c1.unique c2
  have inv : (fderiv ℝ F (p0, x0) ∘L
      .inr ℝ ((Fin n → ℝ) × (Fin n → ℝ)) ℝ).IsInvertible := by
    set L := fderiv ℝ F (p0, x0) ∘L .inr ℝ ((Fin n → ℝ) × (Fin n → ℝ)) ℝ
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ h1), ?_⟩
    refine ContinuousLinearMap.ext_ring ?_
    change (1 : ℝ) * (derivative (conv n (fpoly p0.1) (fpoly p0.2))).eval x0 = L 1
    rw [one_mul, u]
  have n0 : (∞ : ℕ∞ω) ≠ 0 := by simp
  refine ⟨cdf.implicitFunction n0 inv, cdf.implicitFunction_apply_self n0 inv,
    cdf.contDiffAt_implicitFunction n0 inv, ?_⟩
  refine (cdf.eventually_apply_implicitFunction n0 inv).mono fun p hp => ?_
  have : F (p0, x0) = 0 := h0
  rw [this] at hp
  exact hp

section Branch

variable {n : ℕ} {h : Fin n → ℝ} (hh : StrictMono h) (hr : he n = fpoly h)
include hh hr

omit hh in
lemma conv_self_eq : conv n (fpoly h) (fpoly h) = fpoly (Real.sqrt 2 • h) := by
  have s0 : Real.sqrt 2 ≠ 0 := by positivity
  rw [← hr, conv_he n _ (he_natDegree n).le, fpoly_smul _ s0, ← hr]
  refine Polynomial.funext fun x => ?_
  rw [eval_Top_he n n le_rfl, scaleP, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X,
    inv_mul_eq_div]

omit hr in
lemma strictMono_sqrt_two : StrictMono (Real.sqrt 2 • h) := by
  intro i j hij
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_lt_mul_of_pos_left (hh hij) (by positivity)

/-- The sorted-root map exists and is `C^∞` near `(h,h)`. -/
theorem exists_rootMap : ∃ Ω : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ),
    ContDiffAt ℝ ∞ Ω (h, h) ∧ IsRootMapNear Ω (h, h) := by
  have s0 : Real.sqrt 2 ≠ 0 := by positivity
  have br : ∀ i : Fin n, ∃ ψ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ, ψ (h, h) = (Real.sqrt 2 • h) i ∧
      ContDiffAt ℝ ∞ ψ (h, h) ∧
      ∀ᶠ p in 𝓝 (h, h), (conv n (fpoly p.1) (fpoly p.2)).eval (ψ p) = 0 := by
    intro i
    refine root_branch n (h, h) _ ?_ ?_
    · rw [conv_self_eq hr]; exact eval_fpoly_self _ i
    · rw [conv_self_eq hr]
      have : fpoly (Real.sqrt 2 • h) = Lagrange.nodal univ (Real.sqrt 2 • h) :=
        (Lagrange.nodal_eq _ _).symm
      rw [this, Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ i), Lagrange.eval_nodal]
      refine prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 fun e => ?_
      exact (mem_erase.1 hj).1 ((strictMono_sqrt_two hh).injective e.symm)
  choose ψ hψ0 hψd hψz using br
  refine ⟨fun p i => ψ i p, contDiffAt_pi.2 hψd, ?_⟩
  have mono : ∀ᶠ p in 𝓝 (h, h), StrictMono (fun i => ψ i p) := by
    have : ∀ᶠ p in 𝓝 (h, h), ∀ i j : Fin n, i < j → ψ i p < ψ j p := by
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      intro j
      by_cases hij : i < j
      · have lt : ψ i (h, h) < ψ j (h, h) := by
          rw [hψ0, hψ0]; exact strictMono_sqrt_two hh hij
        exact ((hψd i).continuousAt.eventually_lt (hψd j).continuousAt lt).mono fun _ hp _ => hp
      · exact Filter.Eventually.of_forall fun _ h' => absurd h' hij
    exact this.mono fun p hp i j hij => hp i j hij
  have zeros : ∀ᶠ p in 𝓝 (h, h), ∀ i, (conv n (fpoly p.1) (fpoly p.2)).eval (ψ i p) = 0 :=
    Filter.eventually_all.2 hψz
  refine (mono.and zeros).mono fun p hp => ⟨hp.1, ?_⟩
  refine eq_fpoly_of_roots _ ?_ ?_ _ hp.1.injective hp.2
  all_goals
    have c1 : (conv n (fpoly p.1) (fpoly p.2)).coeff n = 1 := by
      have a : ∀ q : Fin n → ℝ, (fpoly q).coeff n = 1 := by
        intro q
        have := (fpoly_monic q).coeff_natDegree
        rwa [fpoly_natDegree] at this
      rw [coeff_conv, if_pos le_rfl, Nat.sub_self]
      have : (n ! : ℝ) ≠ 0 := by positivity
      simp [cCoef, aCoef, a, this]
    have c2 : (conv n (fpoly p.1) (fpoly p.2)).natDegree ≤ n :=
      natDegree_le_iff_coeff_eq_zero.2 fun d hd => by
        rw [coeff_conv, if_neg (by omega)]
  · exact monic_of_natDegree_le_of_coeff_eq_one n c2 c1
  · exact natDegree_eq_of_le_of_coeff_ne_zero c2 (by rw [c1]; exact one_ne_zero)

end Branch

/-! ## The derivative -/

def CoeffDeriv (p : ℝ → ℝ[X]) (q : ℝ[X]) (t0 : ℝ) : Prop :=
  ∀ k, HasDerivAt (fun t => (p t).coeff k) (q.coeff k) t0

lemma CoeffDeriv.mul {p p' : ℝ → ℝ[X]} {q q' : ℝ[X]} {t0 : ℝ} (a : CoeffDeriv p q t0)
    (b : CoeffDeriv p' q' t0) : CoeffDeriv (fun t => p t * p' t) (q * p' t0 + p t0 * q') t0 := by
  intro k
  simp only [coeff_mul, coeff_add]
  rw [← sum_add_distrib]
  exact HasDerivAt.fun_sum fun x _ => (a x.1).mul (b x.2)

lemma coeffDeriv_linear (a u : ℝ) :
    CoeffDeriv (fun t => X - C (a + t * u)) (-C u) 0 := by
  intro k
  simp only [coeff_sub, coeff_C, coeff_neg]
  split_ifs
  · have : HasDerivAt (fun t : ℝ => a + t * u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u).const_add a
    exact this.const_sub _
  · simpa using hasDerivAt_const (0 : ℝ) ((X : ℝ[X]).coeff k - 0)

lemma coeffDeriv_prod {n : ℕ} (a u : Fin n → ℝ) (s : Finset (Fin n)) :
    CoeffDeriv (fun t => ∏ i ∈ s, (X - C (a i + t * u i)))
      (-∑ j ∈ s, C (u j) * ∏ l ∈ s.erase j, (X - C (a l))) 0 := by
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simpa using hasDerivAt_const (0 : ℝ) ((1 : ℝ[X]).coeff k)
  | insert i s hi ih =>
    have := (coeffDeriv_linear (a i) (u i)).mul ih
    simp only [zero_mul, add_zero] at this
    have e : -C (u i) * (∏ l ∈ s, (X - C (a l)))
          + (X - C (a i)) * (-∑ j ∈ s, C (u j) * ∏ l ∈ s.erase j, (X - C (a l)))
        = -∑ j ∈ insert i s, C (u j) * ∏ l ∈ (insert i s).erase j, (X - C (a l)) := by
      rw [sum_insert hi, erase_insert hi]
      have : ∀ j ∈ s, C (u j) * ∏ l ∈ (insert i s).erase j, (X - C (a l))
          = (X - C (a i)) * (C (u j) * ∏ l ∈ s.erase j, (X - C (a l))) := by
        intro j hj
        have ne : i ≠ j := fun e => hi (e ▸ hj)
        rw [erase_insert_of_ne ne, prod_insert (fun m => hi (mem_of_mem_erase m))]
        ring
      rw [sum_congr rfl this, ← mul_sum]
      ring
    rw [e] at this
    intro k
    simpa only [prod_insert hi] using this k

lemma hasDerivAt_eval_family (n : ℕ) (p : ℝ → ℝ[X]) (q : ℝ[X]) (t0 γ' : ℝ) (γ : ℝ → ℝ)
    (hp : ∀ t, (p t).natDegree ≤ n) (hq : q.natDegree ≤ n) (a : CoeffDeriv p q t0)
    (b : HasDerivAt γ γ' t0) :
    HasDerivAt (fun t => (p t).eval (γ t))
      (q.eval (γ t0) + (derivative (p t0)).eval (γ t0) * γ') t0 := by
  have e : (fun t => (p t).eval (γ t))
      = fun t => ∑ k ∈ range (n + 1), (p t).coeff k * γ t ^ k := by
    funext t
    exact eval_eq_sum_range' (Nat.lt_succ_of_le (hp t)) _
  have e' : q.eval (γ t0) + (derivative (p t0)).eval (γ t0) * γ'
      = ∑ k ∈ range (n + 1), (q.coeff k * γ t0 ^ k
          + (p t0).coeff k * ((k : ℝ) * γ t0 ^ (k - 1) * γ')) := by
    rw [sum_add_distrib, eval_eq_sum_range' (Nat.lt_succ_of_le hq), derivative_eval,
      sum_over_range' _ (fun _ => by simp) (n + 1) (Nat.lt_succ_of_le (hp t0)), sum_mul]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    ring
  rw [e, e']
  exact HasDerivAt.fun_sum fun k _ => (a k).mul (b.pow k)

lemma CoeffDeriv.Top {p : ℝ → ℝ[X]} {q : ℝ[X]} {t0 : ℝ} (N : ℕ) (a : CoeffDeriv p q t0) :
    CoeffDeriv (fun t => Hashemi.Top N (p t)) (Hashemi.Top N q) t0 := by
  intro k
  simp only [Top_apply, finsetSum_coeff, Polynomial.coeff_smul, coeff_iterate_derivative, nsmul_eq_mul,
    smul_eq_mul]
  exact HasDerivAt.fun_sum fun j _ => ((a (k + j)).const_mul _).const_mul _

lemma natDegree_Top_le (N : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ N) : (Top N p).natDegree ≤ N := by
  rw [Top_apply]
  exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_smul_le _ _).trans (natDegree_iterate_le p j N hp)

section Deriv

variable {n : ℕ} {h : Fin n → ℝ} (hh : StrictMono h) (hr : he n = fpoly h)
include hh hr

lemma lagrange_he (m : ℕ) (hm : m < n) :
    ∑ j, C ((he m).eval (h j) / (derivative (he n)).eval (h j))
      * ∏ l ∈ univ.erase j, (X - C (h l)) = he m := by
  rw [← sub_eq_zero]
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hh.injective (fun i => ?_) ?_
  · rw [eval_sub, eval_finsetSum, sum_eq_single i, sub_eq_zero]
    · rw [eval_mul, eval_C]
      have d : (derivative (he n)).eval (h i) = (∏ l ∈ univ.erase i, (X - C (h l))).eval (h i) := by
        have : fpoly h = Lagrange.nodal univ h := (Lagrange.nodal_eq _ _).symm
        rw [hr, this, Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ i),
          Lagrange.nodal_eq]
      rw [← d, div_mul_cancel₀ _ (deriv_eval_ne hh hr i)]
    · intro j _ hj
      rw [eval_mul, eval_prod, prod_eq_zero (mem_erase.2 ⟨Ne.symm hj, mem_univ i⟩), mul_zero]
      simp
    · intro hi; exact absurd (mem_univ i) hi
  · rw [Fintype.card_fin]
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ (by rw [he_natDegree]; exact hm))
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := n - 1) _ _ fun j _ => ?_) (by omega)
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_finsetProd_X_sub_C_eq_card, card_erase_of_mem (mem_univ j), card_univ,
      Fintype.card_fin]

/-- `E_n v = 2^(-(n-1-m)/2) v` for `v_j = He_m(h_j)/He_n'(h_j)`. -/
lemma fderiv_eigen {Ω : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ)}
    (hΩ : IsRootMapNear Ω (h, h)) (hd : DifferentiableAt ℝ (fun α => Ω (α, h)) h)
    (m : ℕ) (hm : m < n) :
    fderiv ℝ (fun α => Ω (α, h)) h (fun j => (he m).eval (h j) / (derivative (he n)).eval (h j))
      = lam (n - 1 - m) •
        fun j => (he m).eval (h j) / (derivative (he n)).eval (h j) := by
  set v : Fin n → ℝ := fun j => (he m).eval (h j) / (derivative (he n)).eval (h j) with hv
  set ψ := fun α => Ω (α, h) with hψ
  funext i
  have s0 : Real.sqrt 2 ≠ 0 := by positivity
  have line : HasDerivAt (fun t : ℝ => h + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add h
  have hd' : HasFDerivAt ψ (fderiv ℝ ψ h) (h + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]; exact hd.hasFDerivAt
  have gam : HasDerivAt (fun t : ℝ => ψ (h + t • v) i) (fderiv ℝ ψ h v i) 0 :=
    hasDerivAt_pi.1 (hd'.comp_hasDerivAt 0 line) i
  -- the root equation along the line
  have near : ∀ᶠ α in 𝓝 h, StrictMono (ψ α) ∧ conv n (fpoly α) (fpoly h) = fpoly (ψ α) := by
    have : Filter.Tendsto (fun α : Fin n → ℝ => (α, h)) (𝓝 h) (𝓝 (h, h)) :=
      (Continuous.prodMk_left h).tendsto h
    exact this.eventually hΩ
  have val : ψ h = Real.sqrt 2 • h := by
    have := near.self_of_nhds
    exact fpoly_inj this.1 (strictMono_sqrt_two hh) (this.2.symm.trans (conv_self_eq hr))
  have zero : ∀ᶠ t in 𝓝 (0 : ℝ), (Top n (fpoly (h + t • v))).eval (ψ (h + t • v) i) = 0 := by
    have : Filter.Tendsto (fun t : ℝ => h + t • v) (𝓝 0) (𝓝 h) := by
      have := line.continuousAt.tendsto
      simpa using this
    refine (this.eventually near).mono fun t ht => ?_
    rw [← conv_he n _ (fpoly_natDegree _).le, hr, ht.2]
    exact eval_fpoly_self _ i
  have cdA : CoeffDeriv (fun t : ℝ => fpoly (h + t • v)) (-he m) 0 := by
    have := coeffDeriv_prod h v univ
    rw [lagrange_he hh hr m hm] at this
    exact this
  have D := hasDerivAt_eval_family n (fun t => Top n (fpoly (h + t • v))) (Top n (-he m)) 0
    (fderiv ℝ ψ h v i) (fun t => ψ (h + t • v) i)
    (fun t => natDegree_Top_le n _ (fpoly_natDegree _).le)
    (natDegree_Top_le n _ (by rw [natDegree_neg, he_natDegree]; omega))
    (cdA.Top n) gam
  have D0 : HasDerivAt (fun t : ℝ => (Top n (fpoly (h + t • v))).eval (ψ (h + t • v) i)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq zero
  have key := D.unique D0
  simp only [zero_smul, add_zero, val, Pi.smul_apply, smul_eq_mul, map_neg, eval_neg] at key
  -- evaluate both terms
  have P : Top n (fpoly h) = scaleP n (Real.sqrt 2) (he n) := by
    refine Polynomial.funext fun x => ?_
    rw [← hr, eval_Top_he n n le_rfl, scaleP, eval_mul, eval_C, eval_comp, eval_mul, eval_C,
      eval_X, inv_mul_eq_div]
  have P' : (derivative (Top n (fpoly h))).eval (Real.sqrt 2 * h i)
      = Real.sqrt 2 ^ n * (Real.sqrt 2)⁻¹ * (derivative (he n)).eval (h i) := by
    rw [P, scaleP, derivative_C_mul, derivative_comp, derivative_C_mul, derivative_X, mul_one,
      eval_mul, eval_C, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X,
      inv_mul_cancel_left₀ s0]
    ring
  rw [P', eval_Top_he n m (by omega), mul_div_cancel_left₀ _ s0] at key
  rw [Pi.smul_apply, smul_eq_mul, lam_eq]
  have pw : Real.sqrt 2 ^ n = Real.sqrt 2 * (Real.sqrt 2 ^ m * Real.sqrt 2 ^ (n - 1 - m)) := by
    rw [← pow_add, ← pow_succ']; congr 1; omega
  have di := deriv_eval_ne hh hr i
  have t1 : Real.sqrt 2 ^ m ≠ 0 := pow_ne_zero _ s0
  have t2 : Real.sqrt 2 ^ (n - 1 - m) ≠ 0 := pow_ne_zero _ s0
  rw [inv_pow]
  simp only [hv]
  rw [eq_comm, ← sub_eq_zero]
  rw [pw] at key
  set a := (he m).eval (h i)
  set d := (derivative (he n)).eval (h i)
  set w := fderiv ℝ ψ h v i
  set s := Real.sqrt 2
  have : d * s ^ (n - 1 - m) * w = a := by
    have k2 : s ^ m * (d * s ^ (n - 1 - m) * w - a) = 0 := by
      have : s * (s ^ m * s ^ (n - 1 - m)) * s⁻¹ = s ^ m * s ^ (n - 1 - m) := by
        field_simp
      rw [this] at key
      linear_combination key
    exact sub_eq_zero.1 ((mul_eq_zero.1 k2).resolve_left t1)
  rw [← this]
  field_simp
  ring

/-- Equation (15) for every root map which is differentiable at `h`. -/
lemma jacobian_eq_of_diff {Ω : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ)}
    (hΩ : IsRootMapNear Ω (h, h)) (hd : DifferentiableAt ℝ (fun α => Ω (α, h)) h) :
    HasFDerivAt (fun α => Ω (α, h)) (Matrix.toLin' (Emat n h)).toContinuousLinearMap h := by
  have eig : ∀ k : Fin n, fderiv ℝ (fun α => Ω (α, h)) h (evec n h k)
      = Emat n h *ᵥ evec n h k := by
    intro k
    have hk := k.isLt
    have e : evec n h k = Real.sqrt ((n ! : ℝ) / ((n - 1 - (k : ℕ))! : ℝ)) •
        fun j => (he (n - 1 - (k : ℕ))).eval (h j) / (derivative (he n)).eval (h j) := by
      funext j; simp only [evec, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
    rw [Emat_evec hh hr, e, map_smul, fderiv_eigen hh hr hΩ hd _ (by omega),
      show n - 1 - (n - 1 - (k : ℕ)) = (k : ℕ) by omega, smul_comm]
  have : (fderiv ℝ (fun α => Ω (α, h)) h).toLinearMap = Matrix.toLin' (Emat n h) := by
    have mat : LinearMap.toMatrix' (fderiv ℝ (fun α => Ω (α, h)) h).toLinearMap * Umat n h
        = Emat n h * Umat n h := by
      ext i k
      have a := congrFun (eig k) i
      have b := congrFun (LinearMap.toMatrix'_mulVec
        (fderiv ℝ (fun α => Ω (α, h)) h).toLinearMap (evec n h k)) i
      exact b.trans a
    have := congrArg (fun M => M * (Umat n h)ᵀ) mat
    simp only [mul_assoc, Umat_mul_transpose hh hr, mul_one] at this
    have := congrArg Matrix.toLin' this
    rwa [Matrix.toLin'_toMatrix'] at this
  have e : fderiv ℝ (fun α => Ω (α, h)) h = (Matrix.toLin' (Emat n h)).toContinuousLinearMap := by
    ext1 x
    exact LinearMap.congr_fun this x
  rw [← e]
  exact hd.hasFDerivAt

/-- Equation (15): every root map near `(h,h)` is differentiable in `α` with derivative `E_n`. -/
theorem hasFDerivAt_rootMap {Ω : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ)}
    (hΩ : IsRootMapNear Ω (h, h)) :
    HasFDerivAt (fun α => Ω (α, h)) (Matrix.toLin' (Emat n h)).toContinuousLinearMap h := by
  obtain ⟨Ω0, hc, h0⟩ := exists_rootMap hh hr
  have t : Filter.Tendsto (fun α : Fin n → ℝ => (α, h)) (𝓝 h) (𝓝 (h, h)) :=
    (Continuous.prodMk_left h).tendsto h
  have d0 : DifferentiableAt ℝ (fun α => Ω0 (α, h)) h :=
    DifferentiableAt.comp h (f := fun α : Fin n → ℝ => (α, h)) (hc.differentiableAt (by simp))
      (differentiableAt_id.prodMk (differentiableAt_const h))
  have same : (fun α => Ω (α, h)) =ᶠ[𝓝 h] fun α => Ω0 (α, h) := by
    refine ((t.eventually hΩ).and (t.eventually h0)).mono fun α hα => ?_
    exact fpoly_inj hα.1.1 hα.2.1 (hα.1.2.symm.trans hα.2.2)
  exact (jacobian_eq_of_diff hh hr h0 d0).congr_of_eventuallyEq same

end Deriv

/-! ## Headline theorems -/

section Main

variable {n : ℕ} {h : Fin n → ℝ} (hh : StrictMono h) (hr : he n = fpoly h)
include hh hr

/-- For every variance normalisation `c > 0` of the roots, the sorted-root map exists and is
smooth near `(c h, c h)`, and every root map there has Jacobian `E_n = Emat n h`. -/
theorem root_map_and_jacobian (c : ℝ) (hc : 0 < c) :
    (∃ Ω : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ),
        ContDiffAt ℝ ∞ Ω (c • h, c • h) ∧ IsRootMapNear Ω (c • h, c • h)) ∧
    ∀ Ω : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ), IsRootMapNear Ω (c • h, c • h) →
      DifferentiableAt ℝ (fun α => Ω (α, c • h)) (c • h) ∧ jacobianE Ω (c • h) = Emat n h := by
  have c0 : c ≠ 0 := hc.ne'
  refine ⟨?_, fun Ω hΩ => ?_⟩
  · obtain ⟨Ω0, hd, h0⟩ := exists_rootMap hh hr
    refine ⟨fun p => c • Ω0 (c⁻¹ • p), ?_, h0.rescale c hc⟩
    have e : c⁻¹ • ((c • h, c • h) : (Fin n → ℝ) × (Fin n → ℝ)) = (h, h) := by
      rw [Prod.smul_mk, inv_smul_smul₀ c0]
    rw [← e] at hd
    exact (hd.comp (c • h, c • h) ((contDiff_const_smul c⁻¹).contDiffAt)).const_smul c
  · have h1 := hΩ.rescale c⁻¹ (inv_pos.2 hc)
    rw [show c⁻¹ • ((c • h, c • h) : (Fin n → ℝ) × (Fin n → ℝ)) = (h, h) by
      rw [Prod.smul_mk, inv_smul_smul₀ c0]] at h1
    simp only [inv_inv] at h1
    have D := hasFDerivAt_rootMap hh hr h1
    have m : HasFDerivAt (fun α : Fin n → ℝ => c⁻¹ • α)
        (c⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℝ)) (c • h) :=
      (hasFDerivAt_id (𝕜 := ℝ) (c • h)).const_smul c⁻¹
    have D' : HasFDerivAt (fun α => c⁻¹ • Ω (c • (α, h)))
        (Matrix.toLin' (Emat n h)).toContinuousLinearMap (c⁻¹ • (c • h)) := by
      rwa [inv_smul_smul₀ c0]
    have F := (D'.comp (c • h) m).fun_const_smul c
    have e : (fun α => c • ((fun β => c⁻¹ • Ω (c • (β, h))) ∘ fun α => c⁻¹ • α) α)
        = fun α => Ω (α, c • h) := by
      funext α
      simp only [Function.comp, smul_inv_smul₀ c0, Prod.smul_mk]
    rw [e] at F
    have e' : c • ((Matrix.toLin' (Emat n h)).toContinuousLinearMap.comp
        (c⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℝ)))
        = (Matrix.toLin' (Emat n h)).toContinuousLinearMap := by
      rw [ContinuousLinearMap.comp_smul, smul_inv_smul₀ c0, ContinuousLinearMap.comp_id]
    rw [e'] at F
    refine ⟨F.differentiableAt, ?_⟩
    have l : (fderiv ℝ (fun α => Ω (α, c • h)) (c • h)).toLinearMap = Matrix.toLin' (Emat n h) := by
      rw [F.fderiv]; rfl
    rw [jacobianE, l, LinearMap.toMatrix'_toLin']

end Main

/-! ## Singular values on `1^⊥` -/

lemma antitone_eq_of_multiset_eq {m : ℕ} (f g : Fin m → ℝ) (hf : Antitone f) (hg : Antitone g)
    (h : univ.val.map f = univ.val.map g) : f = g := by
  rw [Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_eq_coe] at h
  exact List.ofFn_injective (h.eq_of_pairwise' hf.sortedGE_ofFn.pairwise hg.sortedGE_ofFn.pairwise)

lemma singularValues_of_diag {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (T : V →ₗ[ℝ] V)
    (μ : Fin m → ℝ) (hμ : ∀ i, 0 ≤ μ i) (ha : Antitone μ) (hT : ∀ i, T (b i) = μ i • b i)
    (i : Fin m) : T.singularValues i = μ i := by
  have hm : Module.finrank ℝ V = m := by
    rw [Module.finrank_eq_card_basis b.toBasis, Fintype.card_fin]
  have sym : T.IsSymmetric := by
    have : ∀ j k, inner ℝ (T (b j)) (b k) = inner ℝ (b j) (T (b k)) := by
      intro j k
      rw [hT, hT, real_inner_smul_left, real_inner_smul_right, b.inner_eq_ite]
      split_ifs with h
      · rw [h]
      · simp
    intro x y
    have : (innerₗ V).comp T = (innerₗ V).compl₂ T := by
      refine LinearMap.ext_basis b.toBasis b.toBasis fun j k => ?_
      simpa using this j k
    exact LinearMap.congr_fun₂ this x y
  have adj : LinearMap.adjoint T = T := by
    rw [← LinearMap.star_eq_adjoint]
    exact ((LinearMap.isSymmetric_iff_isSelfAdjoint T).1 sym).star_eq
  set S := LinearMap.adjoint T ∘ₗ T with hS
  have hSb : ∀ j, S (b j) = (μ j ^ 2) • b j := by
    intro j
    rw [hS, adj, LinearMap.comp_apply, hT, map_smul, hT, smul_smul, sq]
  have mat : LinearMap.toMatrix b.toBasis b.toBasis S = diagonal (fun j => μ j ^ 2) := by
    ext j k
    rw [LinearMap.toMatrix_apply, b.coe_toBasis, hSb, ← b.coe_toBasis, map_smul,
      b.toBasis.repr_self, diagonal_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases h : k = j
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
  have cp : S.charpoly = ∏ j, (X - C (μ j ^ 2)) := by
    rw [← LinearMap.charpoly_toMatrix S b.toBasis, mat, charpoly_diagonal]
  have sS : S.IsSymmetric := T.isSymmetric_adjoint_comp_self
  have r : S.charpoly.roots = univ.val.map (fun j => sS.eigenvalues hm j) :=
    sS.roots_charpoly_eq_eigenvalues hm
  rw [cp] at r
  have r' : (∏ j, (X - C (μ j ^ 2))).roots = univ.val.map (fun j => μ j ^ 2) := by
    have : (∏ j, (X - C (μ j ^ 2))) = ((univ.val.map (fun j => μ j ^ 2)).map
        (fun a => X - C a)).prod := by
      rw [Multiset.map_map]; rfl
    rw [this, roots_multiset_prod_X_sub_C]
  rw [r'] at r
  have eq : (fun j => μ j ^ 2) = sS.eigenvalues hm :=
    antitone_eq_of_multiset_eq _ _ (fun a c hac => pow_le_pow_left₀ (hμ c) (ha hac) 2)
      (sS.eigenvalues_antitone hm) r
  have e2 : sS.eigenvalues hm i = μ i ^ 2 := (congrFun eq i).symm
  rw [T.singularValues_fin hm]
  exact (congrArg Real.sqrt e2).trans (Real.sqrt_sq (hμ i))

/-- `1^⊥` inside Euclidean `ℝ^n`. -/
def Wsp (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (ℝ ∙ (WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ))))ᗮ

section Sing

variable {n : ℕ} {h : Fin n → ℝ} (hh : StrictMono h) (hr : he n = fpoly h)
include hh hr

/-- `E_n` preserves `1^⊥`, has there an orthonormal eigenbasis with eigenvalues `2^(-k/2)`,
`k = 1..n-1`, and these are its singular values. -/
theorem singular_values_on_W (hn : 2 ≤ n) :
    ∃ hW : ∀ u ∈ Wsp n, Matrix.toEuclideanLin (Emat n h) u ∈ Wsp n,
      (∃ b : OrthonormalBasis (Fin (n - 1)) ℝ (Wsp n),
        (∀ i : Fin (n - 1), (b i : EuclideanSpace ℝ (Fin n))
            = WithLp.toLp 2 (evec n h ⟨i + 1, by omega⟩)) ∧
        ∀ i : Fin (n - 1),
          (Matrix.toEuclideanLin (Emat n h)).restrict hW (b i) = lam (i + 1) • b i) ∧
      (∀ i < n - 1,
        ((Matrix.toEuclideanLin (Emat n h)).restrict hW).singularValues i = lam (i + 1)) ∧
      (∀ i, n - 1 ≤ i →
        ((Matrix.toEuclideanLin (Emat n h)).restrict hW).singularValues i = 0) := by
  have hn0 : 0 < n := by omega
  set one : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ)) with hone
  have memW : ∀ u : EuclideanSpace ℝ (Fin n), u ∈ Wsp n ↔ ∑ i, u i = 0 := by
    intro u
    rw [Wsp, Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply]
    simp
  have sym := Emat_isSymm (n := n) (h := h)
  have hW : ∀ u ∈ Wsp n, Matrix.toEuclideanLin (Emat n h) u ∈ Wsp n := by
    intro u hu
    rw [memW] at hu ⊢
    have : ∑ i, (Matrix.toEuclideanLin (Emat n h) u) i
        = (fun _ : Fin n => (1 : ℝ)) ⬝ᵥ (Emat n h *ᵥ u.ofLp) := by
      simp [dotProduct, Matrix.toLpLin_apply]
    rw [this, dotProduct_mulVec, ← mulVec_transpose, sym.eq, Emat_one hh hr hn0]
    simpa [dotProduct] using hu
  refine ⟨hW, ?_⟩
  set T := (Matrix.toEuclideanLin (Emat n h)).restrict hW with hT
  have inW : ∀ i : Fin (n - 1), WithLp.toLp 2 (evec n h ⟨i + 1, by omega⟩) ∈ Wsp n := by
    intro i
    rw [memW]
    have o := evec_orthonormal hh hr ⟨0, hn0⟩ ⟨i + 1, by omega⟩
    rw [if_neg (by simp [Fin.ext_iff])] at o
    simp only [dotProduct, evec_zero hh hr hn0] at o
    rw [← mul_sum] at o
    have : (1 : ℝ) / Real.sqrt n ≠ 0 := by
      have : (0 : ℝ) < n := by exact_mod_cast hn0
      positivity
    exact (mul_eq_zero.1 o).resolve_left this
  set w : Fin (n - 1) → Wsp n := fun i => ⟨_, inW i⟩ with hw
  have on : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    change inner ℝ (WithLp.toLp 2 (evec n h ⟨i + 1, by omega⟩))
      (WithLp.toLp 2 (evec n h ⟨j + 1, by omega⟩)) = _
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial, evec_orthonormal hh hr]
    simp [Fin.ext_iff, eq_comm]
  have fr : Module.finrank ℝ (Wsp n) = n - 1 := by
    have one0 : one ≠ 0 := by
      intro e
      have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v ⟨0, hn0⟩) e
      simp [hone] at this
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = (n - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    exact Submodule.finrank_orthogonal_span_singleton one0
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  set b0 := basisOfOrthonormalOfCardEqFinrank on (by rw [Fintype.card_fin, fr]) with hb0
  have b0c : ⇑b0 = w := coe_basisOfOrthonormalOfCardEqFinrank _ _
  set b := b0.toOrthonormalBasis (by rw [b0c]; exact on) with hb
  have bc : ∀ i, b i = w i := by
    intro i
    rw [hb, Module.Basis.coe_toOrthonormalBasis, b0c]
  have eig : ∀ i : Fin (n - 1), T (b i) = lam (i + 1) • b i := by
    intro i
    rw [bc]
    apply Subtype.ext
    change Matrix.toEuclideanLin (Emat n h) (WithLp.toLp 2 (evec n h ⟨i + 1, by omega⟩))
      = lam (i + 1) • WithLp.toLp 2 (evec n h ⟨i + 1, by omega⟩)
    rw [Matrix.toLpLin_toLp]
    change WithLp.toLp 2 (Emat n h *ᵥ evec n h ⟨i + 1, by omega⟩) = _
    rw [Emat_evec hh hr]
    rfl
  have anti : Antitone (fun i : Fin (n - 1) => lam (i + 1)) := by
    intro i j hij
    simp only [lam_eq]
    refine pow_le_pow_of_le_one (by positivity) ?_ (by simpa using hij)
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))
  refine ⟨⟨b, fun i => by rw [bc], eig⟩, fun i hi => ?_, fun i hi => ?_⟩
  · exact singularValues_of_diag b T (fun i => lam (i + 1)) (fun i => (lam_pos _).le) anti eig
      ⟨i, hi⟩
  · exact T.singularValues_of_finrank_le (by rw [fr]; exact hi)

end Sing

/-- **Conjecture 4.1 and Remark 4.2** of arXiv:2604.11922v2, all `n ≥ 2`. -/
theorem hashemi_conj41_rem42 (n : ℕ) (hn : 2 ≤ n) :
    ∃ h : Fin n → ℝ,
      -- `h` is the sorted root vector of `He_n`
      StrictMono h ∧ he n = fpoly h ∧
      -- its variance-one normalisation
      (∑ i, (Real.sqrt ((n : ℝ) - 1))⁻¹ * h i = 0 ∧
        (∑ i, ((Real.sqrt ((n : ℝ) - 1))⁻¹ * h i) ^ 2) / n = 1) ∧
      -- eq. (15), for every positive normalisation `c`
      (∀ c : ℝ, 0 < c →
        (∃ Ω : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ),
          ContDiffAt ℝ ∞ Ω (c • h, c • h) ∧ IsRootMapNear Ω (c • h, c • h)) ∧
        ∀ Ω : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ), IsRootMapNear Ω (c • h, c • h) →
          DifferentiableAt ℝ (fun α => Ω (α, c • h)) (c • h) ∧
            jacobianE Ω (c • h) = Emat n h) ∧
      -- Remark 4.2
      (Emat n h).IsSymm ∧ (Emat n h).PosDef ∧
      -- the explicit Hermite eigenbasis
      (∀ k l : Fin n, evec n h k ⬝ᵥ evec n h l = if k = l then 1 else 0) ∧
      (∀ i, evec n h ⟨0, by omega⟩ i = 1 / Real.sqrt n) ∧
      (∀ k : Fin n, Emat n h *ᵥ evec n h k = (2 : ℝ) ^ (-(k : ℝ) / 2) • evec n h k) ∧
      -- value 1 on span(1)
      Emat n h *ᵥ (fun _ => 1) = (fun _ => 1) ∧
      -- Conjecture 4.1: singular values on 1^⊥
      (∃ hW : ∀ u ∈ Wsp n, Matrix.toEuclideanLin (Emat n h) u ∈ Wsp n,
        (∀ i < n - 1, ((Matrix.toEuclideanLin (Emat n h)).restrict hW).singularValues i
            = (2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ) / 2)) ∧
        (∀ i, n - 1 ≤ i →
          ((Matrix.toEuclideanLin (Emat n h)).restrict hW).singularValues i = 0)) := by
  obtain ⟨h, hh, hr⟩ := exists_roots n
  obtain ⟨hW, -, s1, s2⟩ := singular_values_on_W hh hr hn
  exact ⟨h, hh, hr, roots_normalised hn hh hr, fun c hc => root_map_and_jacobian hh hr c hc,
    Emat_isSymm, Emat_posDef hh hr, evec_orthonormal hh hr,
    evec_zero hh hr (by omega), fun k => Emat_evec hh hr k, Emat_one hh hr (by omega),
    hW, s1, s2⟩

/-! ## Non-vacuity: `n = 2` -/

example : StrictMono ![(-1 : ℝ), 1] ∧ he 2 = fpoly ![(-1 : ℝ), 1] := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · have : he 2 = X * X - 1 := by
      rw [show (2 : ℕ) = 0 + 2 from rfl, he_add_two, zero_add, he_one, he_zero]; simp
    rw [this, fpoly, Fin.prod_univ_two]
    simp; ring

/-- At `n = 2` the Jacobian is explicit and is not the identity or a scalar matrix. -/
example : Emat 2 ![(-1 : ℝ), 1]
    = !![(1 + lam 1) / 2, (1 - lam 1) / 2; (1 - lam 1) / 2, (1 + lam 1) / 2] := by
  have d : derivative (he 2) = C 2 * X := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, derivative_he, he_one]; norm_num
  have s : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have l0 : lam 0 = 1 := by simp [lam]
  ext i j
  rw [Emat_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [evec, d, he_zero, he_one, l0] <;> ring_nf <;> rw [Real.sq_sqrt (by norm_num)] <;> ring

end Hashemi

#print axioms Hashemi.exists_roots
#print axioms Hashemi.exists_rootMap
#print axioms Hashemi.hasFDerivAt_rootMap
#print axioms Hashemi.root_map_and_jacobian
#print axioms Hashemi.roots_normalised
#print axioms Hashemi.evec_orthonormal
#print axioms Hashemi.Emat_evec
#print axioms Hashemi.Emat_posDef
#print axioms Hashemi.singular_values_on_W
#print axioms Hashemi.hashemi_conj41_rem42
