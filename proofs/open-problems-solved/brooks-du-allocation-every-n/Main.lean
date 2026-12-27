import Mathlib

/-! Brooks–Du: for every number of bidders `N = m+1` there is an allocation on the lattice with
`∑ ρ(x) min_i ∇_i⁺ q(x) → 1/N`. -/

namespace BrooksDu
open MeasureTheory Matrix Filter Real
open scoped ENNReal Topology

/-! ### Series lemmas -/

lemma tsum_pi_prod : ∀ (n : ℕ) (h : Fin n → ℕ → ℝ≥0∞),
    ∑' z : Fin n → ℕ, ∏ i, h i (z i) = ∏ i, ∑' k, h i k
  | 0, h => by simp
  | n+1, h => by
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)).tsum_eq, ENNReal.tsum_prod', Fin.prod_univ_succ]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, tsum_pi_prod n (fun i => h i.succ)]

lemma coeff_le (c d : ℕ → ℝ≥0∞)
    (hf : ∀ x : ℝ≥0∞, x < 1 → ∑' n, d n * x ^ n ≠ ∞)
    (he : ∀ x : ℝ≥0∞, x < 1 → ∑' n, c n * x ^ n = ∑' n, d n * x ^ n)
    (n : ℕ) (ih : ∀ m < n, c m = d m) : c n ≤ d n := by
  set h : ℝ≥0∞ := 2⁻¹ with hh
  have h1 : h < 1 := by rw [hh]; exact ENNReal.inv_lt_one.mpr (by norm_num)
  have h0 : h ≠ 0 := by rw [hh]; simp
  have htop : h ≠ ∞ := ne_top_of_lt h1
  have split : ∀ (a : ℕ → ℝ≥0∞) (x : ℝ≥0∞), ∑' m, a m * x ^ m
      = ∑ m ∈ Finset.range n, a m * x ^ m + x ^ n * ∑' k, a (k + n) * x ^ k := by
    intro a x
    have h := Summable.sum_add_tsum_nat_add' (f := fun j => a j * x ^ j) (k := n) ENNReal.summable
    have e : (fun k => a (k + n) * x ^ (k + n)) = fun k => x ^ n * (a (k + n) * x ^ k) := by
      funext k; rw [pow_add]; ring
    rw [e, ENNReal.tsum_mul_left] at h
    exact h.symm
  have hdf : ∑' k, d (k + n) * h ^ k ≠ ∞ := by
    intro hc
    have := hf h h1
    rw [split d h, hc, ENNReal.mul_top (pow_ne_zero _ h0)] at this
    simp at this
  set C := ∑' k, d (k + 1 + n) * h ^ k with hC
  have hCf : C ≠ ∞ := by
    intro hc
    apply hdf
    rw [tsum_eq_zero_add' ENNReal.summable]
    have : ∑' k, d (k + 1 + n) * h ^ (k + 1) = ∞ := by
      have e : (fun k => d (k + 1 + n) * h ^ (k + 1)) = fun k => h * (d (k + 1 + n) * h ^ k) := by
        funext k; rw [pow_succ]; ring
      rw [e, ENNReal.tsum_mul_left, ← hC, hc, ENNReal.mul_top h0]
    rw [this]; simp
  have key : ∀ x : ℝ≥0∞, 0 < x → x ≤ h → c n ≤ d n + x * C := by
    intro x hx hxh
    have hx1 : x < 1 := lt_of_le_of_lt hxh h1
    have e := he x hx1
    rw [split c x, split d x] at e
    have esum : ∑ m ∈ Finset.range n, c m * x ^ m = ∑ m ∈ Finset.range n, d m * x ^ m :=
      Finset.sum_congr rfl fun m hm => by rw [ih m (Finset.mem_range.mp hm)]
    have fin : ∑ m ∈ Finset.range n, d m * x ^ m ≠ ∞ := by
      intro hc
      have := hf x hx1
      rw [split d x, hc] at this
      simp at this
    rw [esum, ENNReal.add_right_inj fin,
      ENNReal.mul_right_inj (pow_ne_zero _ hx.ne') (ENNReal.pow_ne_top (ne_top_of_lt hx1))] at e
    calc c n ≤ ∑' k, c (k + n) * x ^ k := by
          refine le_trans ?_ (ENNReal.le_tsum 0); simp
      _ = ∑' k, d (k + n) * x ^ k := e
      _ = d n + ∑' k, d (k + 1 + n) * x ^ (k + 1) := by
          rw [tsum_eq_zero_add' ENNReal.summable]; simp
      _ ≤ d n + x * C := by
          rw [hC, ← ENNReal.tsum_mul_left]
          refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun k => ?_)
          have : x ^ k ≤ h ^ k := pow_le_pow_left' hxh k
          calc d (k + 1 + n) * x ^ (k + 1) = x * (d (k + 1 + n) * x ^ k) := by rw [pow_succ]; ring
            _ ≤ x * (d (k + 1 + n) * h ^ k) := by gcongr
  have hlim : Tendsto (fun x : ℝ≥0∞ => d n + x * C) (𝓝[>] 0) (𝓝 (d n + 0 * C)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact tendsto_const_nhds.add (ENNReal.Tendsto.mul_const tendsto_id (Or.inr hCf))
  rw [zero_mul, add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ≥0∞) < h from pos_iff_ne_zero.mpr h0)] with x hx
  exact key x hx.1 hx.2.le

lemma coeff_unique (c d : ℕ → ℝ≥0∞)
    (hf : ∀ x : ℝ≥0∞, x < 1 → ∑' n, d n * x ^ n ≠ ∞)
    (he : ∀ x : ℝ≥0∞, x < 1 → ∑' n, c n * x ^ n = ∑' n, d n * x ^ n) : c = d := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hf' : ∀ x : ℝ≥0∞, x < 1 → ∑' n, c n * x ^ n ≠ ∞ := fun x hx => by rw [he x hx]; exact hf x hx
    exact le_antisymm (coeff_le c d hf he n ih)
      (coeff_le d c hf' (fun x hx => (he x hx).symm) n (fun m hm => (ih m hm).symm))

lemma coeff_unique_pi : ∀ (n : ℕ) (a b : (Fin n → ℕ) → ℝ≥0∞),
    (∀ u : Fin n → ℝ≥0∞, (∀ i, u i < 1) → ∑' z, b z * ∏ i, u i ^ z i ≠ ∞) →
    (∀ u : Fin n → ℝ≥0∞, (∀ i, u i < 1) → ∑' z, a z * ∏ i, u i ^ z i = ∑' z, b z * ∏ i, u i ^ z i) →
    a = b
  | 0, a, b, _, h => by
    funext z
    have := h Fin.elim0 (fun i => i.elim0)
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, tsum_fintype, Fintype.sum_unique] at this
    convert this using 2 <;> exact Subsingleton.elim _ _
  | n+1, a, b, hf, h => by
    have split : ∀ (c : (Fin (n+1) → ℕ) → ℝ≥0∞) (x : ℝ≥0∞) (u : Fin n → ℝ≥0∞),
        ∑' z, c z * ∏ i, (Fin.cons x u : Fin (n+1) → ℝ≥0∞) i ^ z i
          = ∑' k, (∑' z, c (Fin.cons k z) * ∏ i, u i ^ z i) * x ^ k := by
      intro c x u
      rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)).tsum_eq, ENNReal.tsum_prod']
      congr 1; funext k
      rw [← ENNReal.tsum_mul_right]; congr 1; funext z
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
    have hu : ∀ (x : ℝ≥0∞) (u : Fin n → ℝ≥0∞), x < 1 → (∀ i, u i < 1) →
        ∀ i, (Fin.cons x u : Fin (n+1) → ℝ≥0∞) i < 1 := by
      intro x u hx hu i
      induction i using Fin.cases with
      | zero => simpa using hx
      | succ i => simpa using hu i
    have inner : ∀ u : Fin n → ℝ≥0∞, (∀ i, u i < 1) →
        (fun k => ∑' z, a (Fin.cons k z) * ∏ i, u i ^ z i)
          = fun k => ∑' z, b (Fin.cons k z) * ∏ i, u i ^ z i := by
      intro u hu1
      refine coeff_unique _ _ (fun x hx => ?_) (fun x hx => ?_)
      · rw [← split b x u]; exact hf _ (hu x u hx hu1)
      · rw [← split a x u, ← split b x u]; exact h _ (hu x u hx hu1)
    have step : ∀ k, (fun z => a (Fin.cons k z)) = fun z => b (Fin.cons k z) := by
      intro k
      refine coeff_unique_pi n _ _ (fun u hu1 => ?_) (fun u hu1 => congrFun (inner u hu1) k)
      have h2 : (2⁻¹ : ℝ≥0∞) < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
      have := hf _ (hu 2⁻¹ u h2 hu1)
      rw [split b] at this
      intro hc
      apply this
      apply ENNReal.tsum_eq_top_of_eq_top
      exact ⟨k, by rw [hc, ENNReal.top_mul (pow_ne_zero _ (by simp))]⟩
    funext z
    have := congrFun (step (z 0)) (Fin.tail z)
    simpa only [Fin.cons_self_tail] using this

/-! ### The Gaussian representation -/

variable (m : ℕ)

/-- `N = m+1` linear forms on `ℝ^m`: the coordinates and their sum. -/
def w (x : Fin m → ℝ) : Fin (m+1) → ℝ := Fin.snoc x (∑ i, x i)

/-- `e_{N-1}(s)` for positive `s`. -/
noncomputable def esym (s : Fin (m+1) → ℝ) : ℝ := (∏ i, s i) * ∑ i, (s i)⁻¹

lemma esym_pos (s : Fin (m+1) → ℝ) (hs : ∀ i, 0 < s i) : 0 < esym m s :=
  mul_pos (Finset.prod_pos fun i _ => hs i)
    (Finset.sum_pos (fun i _ => inv_pos.mpr (hs i)) Finset.univ_nonempty)

noncomputable def Mat (s : Fin (m+1) → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  diagonal (fun i => s i.castSucc) + s (Fin.last m) • Matrix.of (fun _ _ => (1:ℝ))

lemma quad (s : Fin (m+1) → ℝ) (x : Fin m → ℝ) :
    x ⬝ᵥ (Mat m s *ᵥ x) = ∑ i, s i * w m x i ^ 2 := by
  rw [Fin.sum_univ_castSucc]
  simp only [w, Fin.snoc_castSucc, Fin.snoc_last, Mat, add_mulVec, dotProduct_add]
  congr 1
  · simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  · have : (Matrix.of fun _ _ : Fin m => (1:ℝ)) *ᵥ x = fun _ => ∑ i, x i := by
      funext j; simp [mulVec, dotProduct]
    rw [smul_mulVec, this]
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_mul]; ring

lemma det_Mat (s : Fin (m+1) → ℝ) (hs : ∀ i, 0 < s i) : (Mat m s).det = esym m s := by
  have e : Mat m s = diagonal (fun i => s i.castSucc) *
      (1 + replicateCol (Fin 1) (fun i : Fin m => s (Fin.last m) / s i.castSucc)
        * replicateRow (Fin 1) (fun _ : Fin m => (1:ℝ))) := by
    ext i j
    rw [diagonal_mul]
    have := (hs i.castSucc).ne'
    simp only [Mat, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
      Matrix.mul_apply (M := replicateCol _ _), Fin.sum_univ_one, replicateCol_apply, replicateRow_apply,
      Matrix.one_apply, diagonal_apply]
    split <;> field_simp <;> ring
  rw [e, det_mul, det_diagonal, det_one_add_mul_comm, det_fin_one, esym,
    Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, replicateCol_apply, replicateRow_apply]
  have h1 := (hs (Fin.last m)).ne'
  simp only [one_mul, div_eq_mul_inv, ← Finset.mul_sum]
  field_simp
  ring

lemma gauss_std : ∫⁻ y : Fin m → ℝ, ENNReal.ofReal (rexp (-(y ⬝ᵥ y))) = ENNReal.ofReal (√π ^ m) := by
  have e : (fun y : Fin m → ℝ => rexp (-(y ⬝ᵥ y))) = fun y => ∏ i, rexp (-1 * y i ^ 2) := by
    funext y
    rw [← Real.exp_sum]; congr 1
    simp only [dotProduct, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hv : ∫ y : Fin m → ℝ, rexp (-(y ⬝ᵥ y)) = √π ^ m := by
    rw [e, integral_fintype_prod_volume_eq_pow (ι := Fin m) (fun t : ℝ => rexp (-1 * t ^ 2)),
      integral_gaussian]
    simp
  rw [← hv, ofReal_integral_eq_lintegral_ofReal]
  · by_contra h
    rw [integral_undef h] at hv
    exact (pow_ne_zero m (Real.sqrt_ne_zero'.mpr pi_pos)) hv.symm
  · exact Filter.Eventually.of_forall fun y => (Real.exp_pos _).le

lemma gauss (s : Fin (m+1) → ℝ) (hs : ∀ i, 0 < s i) :
    ∫⁻ x : Fin m → ℝ, ENNReal.ofReal (rexp (-(∑ i, s i * w m x i ^ 2)))
      = ENNReal.ofReal (√π ^ m / √(esym m s)) := by
  have hpsd : (Mat m s).PosSemidef := by
    refine (PosSemidef.diagonal fun i => (hs _).le).add (PosSemidef.smul ?_ (hs _).le)
    have := posSemidef_vecMulVec_self_star (fun _ : Fin m => (1:ℝ))
    convert this using 1
    ext i j; simp [vecMulVec]
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin m) (Fin m) ℝ, Mat m s = Bᵀ * B := by
    open scoped MatrixOrder in
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hpsd.nonneg
    exact ⟨B, by rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hB⟩
  have hdet : B.det ^ 2 = esym m s := by
    rw [← det_Mat m s hs, hB, det_mul, det_transpose, sq]
  have hB0 : B.det ≠ 0 := by
    intro h; rw [h] at hdet
    exact (esym_pos m s hs).ne' (by simpa using hdet.symm)
  have e : ∀ x : Fin m → ℝ, ∑ i, s i * w m x i ^ 2 = (toLin' B x) ⬝ᵥ (toLin' B x) := by
    intro x
    rw [← quad, hB, toLin'_apply, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hmeas : Measurable fun y : Fin m → ℝ => ENNReal.ofReal (rexp (-(y ⬝ᵥ y))) := by
    unfold dotProduct; fun_prop
  have hL : Measurable (toLin' B) := (LinearMap.continuous_of_finiteDimensional _).measurable
  simp_rw [e]
  rw [← lintegral_map hmeas hL, Real.map_matrix_volume_pi_eq_smul_volume_pi hB0,
    lintegral_smul_measure, gauss_std, smul_eq_mul, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [← hdet, Real.sqrt_sq_eq_abs, abs_inv]; ring

/-! ### Coefficients -/

noncomputable def gterm (z : Fin (m+1) → ℕ) (x : Fin m → ℝ) : ℝ :=
  rexp (-(∑ i, w m x i ^ 2)) * ∏ i, (w m x i ^ 2) ^ z i / (z i).factorial

noncomputable def g (z : Fin (m+1) → ℕ) : ℝ≥0∞ :=
  (∫⁻ x, ENNReal.ofReal (gterm m z x)) / ENNReal.ofReal (√π ^ m)

noncomputable def mon (u : Fin (m+1) → ℝ) (z : Fin (m+1) → ℕ) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal (u i) ^ z i

lemma measurable_w (i : Fin (m+1)) : Measurable fun x => w m x i := by
  induction i using Fin.lastCases with
  | last => simp only [w, Fin.snoc_last]; fun_prop
  | cast i => simp only [w, Fin.snoc_castSucc]; fun_prop

lemma measurable_gterm (z : Fin (m+1) → ℕ) : Measurable fun x => ENNReal.ofReal (gterm m z x) := by
  have := measurable_w m
  unfold gterm; fun_prop

lemma gen_g (u : Fin (m+1) → ℝ) (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i < 1) :
    ∑' z, g m z * mon m u z = ENNReal.ofReal (1 / √(esym m fun i => 1 - u i)) := by
  have pt : ∀ x : Fin m → ℝ, ∑' z, ENNReal.ofReal (gterm m z x) * mon m u z
      = ENNReal.ofReal (rexp (-(∑ i, (1 - u i) * w m x i ^ 2))) := by
    intro x
    have hterm : ∀ z : Fin (m+1) → ℕ, ENNReal.ofReal (gterm m z x) * mon m u z
        = ENNReal.ofReal (rexp (-(∑ i, w m x i ^ 2)))
          * ∏ i, ENNReal.ofReal ((u i * w m x i ^ 2) ^ z i / (z i).factorial) := by
      intro z
      rw [gterm, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc,
        ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity), mon, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← ENNReal.ofReal_pow (h0 i), ← ENNReal.ofReal_mul (by positivity), mul_pow]
      congr 1; ring
    have hexp : ∀ t : ℝ, 0 ≤ t → ∑' k : ℕ, ENNReal.ofReal (t ^ k / k.factorial)
        = ENNReal.ofReal (rexp t) := by
      intro t ht
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (Real.summable_pow_div_factorial t),
        Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left, tsum_pi_prod (m+1)
      (fun i k => ENNReal.ofReal ((u i * w m x i ^ 2) ^ k / k.factorial))]
    simp_rw [fun i => hexp (u i * w m x i ^ 2) (mul_nonneg (h0 i) (sq_nonneg _))]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_sum, ← Real.exp_add]
    congr 2
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hs : ∀ i, 0 < 1 - u i := fun i => by linarith [h1 i]
  have hp : (0:ℝ) < √π ^ m := pow_pos (Real.sqrt_pos.mpr pi_pos) m
  have swap : ∑' z, g m z * mon m u z
      = (∫⁻ x, ∑' z, ENNReal.ofReal (gterm m z x) * mon m u z) / ENNReal.ofReal (√π ^ m) := by
    rw [lintegral_tsum (fun z => ((measurable_gterm m z).mul_const _).aemeasurable),
      div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    congr 1; funext z
    rw [g, lintegral_mul_const _ (measurable_gterm m z), div_eq_mul_inv]; ring
  rw [swap]
  simp_rw [pt]
  rw [gauss m _ hs, ← ENNReal.ofReal_div_of_pos hp]
  congr 1
  field_simp

noncomputable def f (z : Fin (m+1) → ℕ) : ℝ≥0∞ := ∑ a ∈ Finset.Iic z, g m a * g m (z - a)

lemma mon_add (u : Fin (m+1) → ℝ) (a b : Fin (m+1) → ℕ) : mon m u (a + b) = mon m u a * mon m u b := by
  simp only [mon, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

lemma cauchy (a b : (Fin (m+1) → ℕ) → ℝ≥0∞) (u : Fin (m+1) → ℝ) :
    ∑' z, (∑ x ∈ Finset.Iic z, a x * b (z - x)) * mon m u z
      = (∑' x, a x * mon m u x) * ∑' y, b y * mon m u y := by
  set F : (Fin (m+1) → ℕ) → (Fin (m+1) → ℕ) → ℝ≥0∞ :=
    fun z x => if x ≤ z then a x * b (z - x) * mon m u z else 0 with hF
  have h1 : ∀ z, (∑ x ∈ Finset.Iic z, a x * b (z - x)) * mon m u z = ∑' x, F z x := by
    intro z
    rw [Finset.sum_mul, tsum_eq_sum (s := Finset.Iic z)]
    · exact Finset.sum_congr rfl fun x hx => by simp [F, Finset.mem_Iic.mp hx]
    · intro x hx; simp only [F]; rw [if_neg (fun h => hx (Finset.mem_Iic.mpr h))]
  have h2 : ∀ x, ∑' z, F z x = a x * mon m u x * ∑' y, b y * mon m u y := by
    intro x
    have hinj : Function.Injective (fun y : Fin (m+1) → ℕ => x + y) := add_right_injective x
    rw [← hinj.tsum_eq (f := fun z => F z x), ← ENNReal.tsum_mul_left]
    · congr 1; funext y
      have : x ≤ x + y := le_self_add
      simp only [F, if_pos this, add_tsub_cancel_left, mon_add]; ring
    · intro z hz
      simp only [Function.mem_support, F, ne_eq, ite_eq_right_iff, Classical.not_imp] at hz
      exact ⟨z - x, add_tsub_cancel_of_le hz.1⟩
  simp_rw [h1]
  rw [ENNReal.tsum_comm]
  simp_rw [h2]
  rw [ENNReal.tsum_mul_right]

lemma gen_f (u : Fin (m+1) → ℝ) (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i < 1) :
    ∑' z, f m z * mon m u z = ENNReal.ofReal (1 / esym m fun i => 1 - u i) := by
  unfold f
  rw [cauchy, gen_g m u h0 h1, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have := esym_pos m (fun i => 1 - u i) (fun i => by linarith [h1 i])
  rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt this.le]

/-! ### The allocation -/

noncomputable def qE (z : Fin (m+1) → ℕ) (i : Fin (m+1)) : ℝ≥0∞ :=
  ∑ t ∈ Finset.range (z i), f m (Function.update z i t)

lemma gen_q (u : Fin (m+1) → ℝ) (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i < 1) (i : Fin (m+1)) :
    ∑' z, qE m z i * mon m u z
      = (∑' y, f m y * mon m u y) * ENNReal.ofReal (u i / (1 - u i)) := by
  set F : (Fin (m+1) → ℕ) × ℕ → ℝ≥0∞ :=
    fun p => if p.2 < p.1 i then f m (Function.update p.1 i p.2) * mon m u p.1 else 0 with hF
  have e1 : ∑' z, qE m z i * mon m u z = ∑' p, F p := by
    rw [ENNReal.tsum_prod']
    congr 1; funext z
    rw [qE, Finset.sum_mul, tsum_eq_sum (s := Finset.range (z i))]
    · exact Finset.sum_congr rfl fun t ht => by simp [F, Finset.mem_range.mp ht]
    · intro t ht; simp only [F]; rw [if_neg (fun h => ht (Finset.mem_range.mpr h))]
  set e : (Fin (m+1) → ℕ) × ℕ → (Fin (m+1) → ℕ) × ℕ :=
    fun p => (Function.update p.1 i (p.1 i + p.2 + 1), p.1 i) with he
  have hinj : Function.Injective e := by
    rintro ⟨y, d⟩ ⟨y', d'⟩ h
    simp only [e, Prod.mk.injEq] at h
    obtain ⟨h1', h2'⟩ := h
    have hy : y = y' := by
      funext j
      by_cases hj : j = i
      · subst hj; exact h2'
      · have := congrFun h1' j; simpa [Function.update_of_ne hj] using this
    have := congrFun h1' i
    simp only [Function.update_self] at this
    simp only [Prod.mk.injEq]; exact ⟨hy, by omega⟩
  have hsup : Function.support F ⊆ Set.range e := by
    rintro ⟨z, t⟩ hz
    simp only [Function.mem_support, F, ne_eq, ite_eq_right_iff, Classical.not_imp] at hz
    refine ⟨(Function.update z i t, z i - t - 1), ?_⟩
    have ht : t < z i := hz.1
    simp only [e, Function.update_self, Function.update_idem, Prod.mk.injEq, and_true]
    have : t + (z i - t - 1) + 1 = z i := by omega
    rw [this, Function.update_eq_self]
  have hv : ∀ p, F (e p) = (f m p.1 * mon m u p.1) * ENNReal.ofReal (u i) ^ (p.2 + 1) := by
    rintro ⟨y, d⟩
    have hlt : y i < y i + d + 1 := by omega
    simp only [F, e, Function.update_self, if_pos hlt, Function.update_idem, Function.update_eq_self]
    rw [mul_assoc]; congr 1
    have : Function.update y i (y i + d + 1) = y + Pi.single i (d+1) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Function.update_of_ne hj, hj]
    rw [this, mon_add]; congr 1
    rw [mon, Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  rw [e1, ← hinj.tsum_eq hsup]
  simp_rw [hv]
  rw [ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]
  congr 1
  simp_rw [pow_succ']
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (h0 i), ← ENNReal.ofReal_inv_of_pos (by linarith [h1 i]),
    ← ENNReal.ofReal_mul (h0 i), div_eq_mul_inv]

lemma feasible (z : Fin (m+1) → ℕ) : (∑ i, qE m z i) + (m+1 : ℕ) * f m z = 1 := by
  have key : (fun z => (∑ i, qE m z i) + (m+1 : ℕ) * f m z) = fun _ => 1 := by
    have gen : ∀ U : Fin (m+1) → ℝ≥0∞, (∀ i, U i < 1) →
        ∑' z : Fin (m+1) → ℕ, (1:ℝ≥0∞) * ∏ i, U i ^ z i = ∏ i, (1 - U i)⁻¹ := by
      intro U _
      simp_rw [one_mul]
      rw [tsum_pi_prod (m+1) (fun i k => U i ^ k)]
      simp_rw [ENNReal.tsum_geometric]
    refine coeff_unique_pi _ _ _ (fun U hU => ?_) (fun U hU => ?_)
    · rw [gen U hU]
      refine ENNReal.prod_ne_top fun i _ => ENNReal.inv_ne_top.mpr ?_
      exact (tsub_pos_of_lt (hU i)).ne'
    · rw [gen U hU]
      set u : Fin (m+1) → ℝ := fun i => (U i).toReal with hu
      have h0 : ∀ i, 0 ≤ u i := fun i => ENNReal.toReal_nonneg
      have h1 : ∀ i, u i < 1 := fun i => by
        have := (ENNReal.toReal_lt_toReal (ne_top_of_lt (hU i)) ENNReal.one_ne_top).mpr (hU i)
        simpa using this
      have hs : ∀ i, 0 < 1 - u i := fun i => by linarith [h1 i]
      have hU' : ∀ i, U i = ENNReal.ofReal (u i) := fun i =>
        (ENNReal.ofReal_toReal (ne_top_of_lt (hU i))).symm
      have hmon : ∀ z : Fin (m+1) → ℕ, ∏ i, U i ^ z i = mon m u z := fun z => by simp only [mon, ← hU']
      simp_rw [hmon, add_mul, Finset.sum_mul, mul_assoc]
      rw [ENNReal.tsum_add, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable),
        ENNReal.tsum_mul_left]
      simp_rw [gen_q m u h0 h1]
      rw [gen_f m u h0 h1, ← Finset.mul_sum, mul_comm ((m+1 : ℕ) : ℝ≥0∞), ← mul_add,
        ← ENNReal.ofReal_natCast (m+1), ← ENNReal.ofReal_sum_of_nonneg
          (fun i _ => div_nonneg (h0 i) (hs i).le),
        ← ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => div_nonneg (h0 i) (hs i).le)
          (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (one_div_nonneg.mpr (esym_pos m _ hs).le)]
      have hsum : ∑ i, u i / (1 - u i) + ((m+1 : ℕ) : ℝ) = ∑ i, (1 - u i)⁻¹ := by
        have : ((m+1 : ℕ) : ℝ) = ∑ _i : Fin (m+1), (1:ℝ) := by simp
        rw [this, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := (hs i).ne'
        field_simp; ring
      have hR : ∏ i, (1 - U i)⁻¹ = ENNReal.ofReal (∏ i, (1 - u i)⁻¹) := by
        rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => inv_nonneg.mpr (hs i).le)]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_inv_of_pos (hs i), ENNReal.ofReal_sub _ (h0 i), ENNReal.ofReal_one, hU' i]
      rw [hsum, hR]
      congr 1
      have hS : (∑ i, (1 - u i)⁻¹) ≠ 0 :=
        (Finset.sum_pos (fun i _ => inv_pos.mpr (hs i)) Finset.univ_nonempty).ne'
      rw [esym, Finset.prod_inv_distrib, one_div, mul_inv, mul_assoc, inv_mul_cancel₀ hS, mul_one]
  exact congrFun key z

lemma f_ne_top (z : Fin (m+1) → ℕ) : f m z ≠ ∞ := by
  have h := feasible m z
  intro hc
  rw [hc, ENNReal.mul_top (by positivity), add_top] at h
  exact ENNReal.top_ne_one h

lemma qE_ne_top (z : Fin (m+1) → ℕ) (i : Fin (m+1)) : qE m z i ≠ ∞ :=
  ENNReal.sum_ne_top.mpr fun _ _ => f_ne_top m _

/-- The allocation: `q_i(z) = ∑_{t < z_i} f(z_{-i}, t)`, `f` the coefficients of `1/e_{N-1}(1-u)`. -/
noncomputable def q (z : Fin (m+1) → ℕ) (i : Fin (m+1)) : ℝ := (qE m z i).toReal

noncomputable def fr (z : Fin (m+1) → ℕ) : ℝ := (f m z).toReal

lemma q_nonneg (z i) : 0 ≤ q m z i := ENNReal.toReal_nonneg

lemma q_sum_le (z) : ∑ i, q m z i ≤ 1 := by
  have h : ∑ i, qE m z i ≤ 1 := by
    rw [← feasible m z]; exact le_self_add
  have := ENNReal.toReal_mono ENNReal.one_ne_top h
  rwa [ENNReal.toReal_sum (fun i _ => qE_ne_top m z i), ENNReal.toReal_one] at this

lemma q_zero (z i) (h : z i = 0) : q m z i = 0 := by simp [q, qE, h]

lemma q_step (z : Fin (m+1) → ℕ) (i : Fin (m+1)) :
    q m (Function.update z i (z i + 1)) i - q m z i = fr m z := by
  have h : qE m (Function.update z i (z i + 1)) i = qE m z i + f m z := by
    rw [qE, qE, Function.update_self, Finset.sum_range_succ]
    simp only [Function.update_idem, Function.update_eq_self]
  rw [q, q, h, ENNReal.toReal_add (qE_ne_top m z i) (f_ne_top m z), fr]; ring

/-! ### The limit -/

/-- Censored geometric weight on `{0, 1/k, …, k}`, indexed by `l = k x`. -/
noncomputable def rho (k : ℕ) (z : Fin (m+1) → ℕ) : ℝ :=
  ∏ i, (1 - 1/(k:ℝ)) ^ z i * (if z i < k^2 then 1/(k:ℝ) else 1)

/-- The discrete upward derivative `∇_i⁺ q_i` of the paper. -/
noncomputable def grad (k : ℕ) (z : Fin (m+1) → ℕ) (i : Fin (m+1)) : ℝ :=
  if z i < k^2 then ((k:ℝ) - 1) * (q m (Function.update z i (z i + 1)) i - q m z i) else 0

noncomputable def value (k : ℕ) : ℝ :=
  ∑ z ∈ Fintype.piFinset (fun _ : Fin (m+1) => Finset.range (k^2+1)),
    rho m k z * ⨅ i, grad m k z i

lemma value_eq (k : ℕ) (hk : 2 ≤ k) : value m k = ((k:ℝ) - 1) * (1/(k:ℝ))^(m+1) *
    ∑ z ∈ Fintype.piFinset (fun _ : Fin (m+1) => Finset.range (k^2)),
      fr m z * ∏ i, (1 - 1/(k:ℝ)) ^ z i := by
  have hk1 : (0:ℝ) ≤ (k:ℝ) - 1 := by
    have : (2:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [value, Finset.mul_sum]
  symm
  refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
  · intro z hz
    rw [Fintype.mem_piFinset] at hz ⊢
    intro i
    exact Finset.range_mono (Nat.le_succ _) (hz i)
  · intro z hz
    rw [Finset.mem_sdiff, Fintype.mem_piFinset, Fintype.mem_piFinset] at hz
    obtain ⟨_, h2⟩ := hz
    push Not at h2
    obtain ⟨j, hj⟩ := h2
    have hj' : ¬ z j < k^2 := by simpa using hj
    have h0 : ∀ i, 0 ≤ grad m k z i := by
      intro i; unfold grad; split
      · rw [q_step]; exact mul_nonneg hk1 ENNReal.toReal_nonneg
      · exact le_rfl
    have : ⨅ i, grad m k z i = 0 := by
      refine le_antisymm ?_ (le_ciInf h0)
      refine (ciInf_le (Set.finite_range _).bddBelow j).trans ?_
      simp [grad, hj']
    rw [this, mul_zero]
  · intro z hz
    rw [Fintype.mem_piFinset] at hz
    have hz' : ∀ i, z i < k^2 := fun i => Finset.mem_range.mp (hz i)
    have hg : ∀ i, grad m k z i = ((k:ℝ) - 1) * fr m z := fun i => by
      rw [grad, if_pos (hz' i), q_step]
    have hif : ∀ i, (if z i < k^2 then (1/(k:ℝ)) else 1) = 1/k := fun i => if_pos (hz' i)
    simp only [hg, ciInf_const, rho, hif, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    ring

lemma hasSum_fr (u : Fin (m+1) → ℝ) (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i < 1) :
    HasSum (fun z => fr m z * ∏ i, u i ^ z i) (1 / esym m fun i => 1 - u i) := by
  have hmon : ∀ z, (f m z * mon m u z).toReal = fr m z * ∏ i, u i ^ z i := by
    intro z
    rw [ENNReal.toReal_mul, mon, ENNReal.toReal_prod, fr]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (h0 i)]
  have hg := gen_f m u h0 h1
  have hfin : ∑' z, f m z * mon m u z ≠ ∞ := by rw [hg]; exact ENNReal.ofReal_ne_top
  have := (ENNReal.summable_toReal hfin).hasSum
  rw [← ENNReal.tsum_toReal_eq (fun z => ENNReal.ne_top_of_tsum_ne_top hfin z), hg,
    ENNReal.toReal_ofReal (one_div_nonneg.mpr (esym_pos m _ fun i => by linarith [h1 i]).le)] at this
  simpa only [hmon] using this

lemma bounds (k : ℕ) (hk : 2 ≤ k) :
    (1 - 1/(k:ℝ)) * (1/(m+1) - (m+1) * rexp (-(k:ℝ)/2)) ≤ value m k
      ∧ value m k ≤ (1 - 1/(k:ℝ)) * (1/(m+1)) := by
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  set p : ℝ := 1/(k:ℝ) with hp
  have hp0 : 0 < p := by positivity
  have hp2 : p ≤ 1/2 := by rw [hp]; exact one_div_le_one_div_of_le (by norm_num) hk2
  set r : ℝ := 1 - p with hr
  have hr0 : 0 < r := by linarith
  set B := Fintype.piFinset (fun _ : Fin (m+1) => Finset.range (k^2)) with hB
  set T : (Fin (m+1) → ℕ) → ℝ := fun z => fr m z * ∏ i, r ^ z i with hT
  have hT0 : ∀ z, 0 ≤ T z := fun z =>
    mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg hr0.le _)
  have hH : HasSum T (1 / ((m+1) * p^m)) := by
    have := hasSum_fr m (fun _ => r) (fun _ => hr0.le) (fun _ => by linarith)
    have e : (esym m fun _ => 1 - r) = (m+1) * p^m := by
      have : 1 - r = p := by rw [hr]; ring
      simp only [this, esym, Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast; rw [pow_succ]; field_simp
    rwa [e] at this
  have hval : value m k = ((k:ℝ) - 1) * p^(m+1) * ∑ z ∈ B, T z := value_eq m k hk
  have hc : ((k:ℝ) - 1) * p^(m+1) * (1 / p^m) = r := by
    rw [hr, hp, pow_succ]; field_simp
  have hc0 : 0 ≤ ((k:ℝ) - 1) * p^(m+1) := mul_nonneg (by linarith) (pow_nonneg hp0.le _)
  have upper : ∑ z ∈ B, T z ≤ 1 / ((m+1) * p^m) := sum_le_hasSum B (fun z _ => hT0 z) hH
  set δ := rexp (-(k:ℝ)/2) with hδ
  have lower : 1 / ((m+1) * p^m) - (m+1) * (δ / p^m) ≤ ∑ z ∈ B, T z := by
    have tail : ∀ i : Fin (m+1), ∃ t, HasSum (fun z => if k^2 ≤ z i then T z else 0) t ∧ t ≤ δ / p^m := by
      intro i
      set u : Fin (m+1) → ℝ := Function.update (fun _ => r) i (1 - p/2) with hu
      have hu0 : ∀ j, 0 ≤ u j := fun j => by
        rw [hu, Function.update_apply]; split <;> linarith
      have hu1 : ∀ j, u j < 1 := fun j => by
        rw [hu, Function.update_apply]; split <;> linarith
      have hs := hasSum_fr m u hu0 hu1
      set θ := r / (1 - p/2) with hθ
      have hb : (0:ℝ) < 1 - p/2 := by linarith
      have hθ0 : 0 ≤ θ := div_nonneg hr0.le hb.le
      have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hb]; linarith
      have hθK : θ ^ (k^2) ≤ δ := by
        have h1 : θ ≤ rexp (-(p/2)) := by
          refine le_trans ?_ (Real.add_one_le_exp _)
          rw [hθ, div_le_iff₀ hb]; nlinarith
        refine (pow_le_pow_left₀ hθ0 h1 _).trans (le_of_eq ?_)
        rw [← Real.exp_nat_mul, hδ, hp]; congr 1; push_cast; field_simp
      have hle : ∀ z, (if k^2 ≤ z i then T z else 0) ≤ δ * (fr m z * ∏ j, u j ^ z j) := by
        intro z
        have hfr : 0 ≤ fr m z := ENNReal.toReal_nonneg
        have hpos : 0 ≤ fr m z * ∏ j, u j ^ z j :=
          mul_nonneg hfr (Finset.prod_nonneg fun j _ => pow_nonneg (hu0 j) _)
        split
        · rename_i h
          have e : ∏ j, r ^ z j = θ ^ z i * ∏ j, u j ^ z j := by
            have : ∀ j, r ^ z j = (if j = i then θ ^ z i else 1) * u j ^ z j := by
              intro j
              by_cases hj : j = i
              · subst hj
                rw [if_pos rfl, hu, Function.update_self, ← mul_pow, hθ, div_mul_cancel₀ _ hb.ne']
              · rw [if_neg hj, one_mul, hu, Function.update_of_ne hj]
            rw [Finset.prod_congr rfl (fun j _ => this j), Finset.prod_mul_distrib,
              Finset.prod_ite_eq' Finset.univ i, if_pos (Finset.mem_univ _)]
          have : θ ^ z i ≤ δ := (pow_le_pow_of_le_one hθ0 hθ1 h).trans hθK
          calc T z = θ ^ z i * (fr m z * ∏ j, u j ^ z j) := by simp only [T]; rw [e]; ring
            _ ≤ δ * (fr m z * ∏ j, u j ^ z j) := mul_le_mul_of_nonneg_right this hpos
        · exact mul_nonneg (Real.exp_pos _).le hpos
      have hsum : Summable fun z => if k^2 ≤ z i then T z else 0 :=
        Summable.of_nonneg_of_le (fun z => by split; exacts [hT0 z, le_rfl]) hle
          (hs.summable.mul_left δ)
      refine ⟨_, hsum.hasSum, ?_⟩
      refine (hasSum_le hle hsum.hasSum (hs.mul_left δ)).trans ?_
      have hes : p^m ≤ esym m fun j => 1 - u j := by
        have hpos : ∀ j, 0 < 1 - u j := fun j => by linarith [hu1 j]
        have hge : ∀ j ∈ (Finset.univ.erase i), p ≤ 1 - u j := by
          intro j hj
          rw [hu, Function.update_of_ne (Finset.ne_of_mem_erase hj), hr]; linarith
        have h1 : p^m ≤ ∏ j ∈ Finset.univ.erase i, (1 - u j) := by
          have := Finset.prod_le_prod₀ (fun _ _ => hp0.le) hge
          simpa using this
        refine h1.trans ?_
        unfold esym
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm (1 - u i), mul_assoc]
        refine le_mul_of_one_le_right (Finset.prod_nonneg fun j _ => (hpos j).le) ?_
        have := Finset.single_le_sum (f := fun j => (1 - u j)⁻¹)
          (fun j _ => inv_nonneg.mpr (hpos j).le) (Finset.mem_univ i)
        have h2 := mul_le_mul_of_nonneg_left this (hpos i).le
        rwa [mul_inv_cancel₀ (hpos i).ne'] at h2
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le (pow_pos hp0 m) hes
    choose t ht htle using tail
    have hall : HasSum (fun z => (if z ∈ B then T z else 0) + ∑ i, if k^2 ≤ z i then T z else 0)
        ((∑ z ∈ B, T z) + ∑ i, t i) := by
      refine HasSum.add ?_ (hasSum_sum fun i _ => ht i)
      have h : HasSum (fun z => if z ∈ B then T z else 0) (∑ z ∈ B, if z ∈ B then T z else 0) :=
        hasSum_sum_of_ne_finset_zero (fun z hz => if_neg hz)
      rwa [Finset.sum_congr rfl (fun z hz => if_pos hz)] at h
    have hcmp : ∀ z, T z ≤ (if z ∈ B then T z else 0) + ∑ i, if k^2 ≤ z i then T z else 0 := by
      intro z
      have hnn : ∀ i ∈ Finset.univ, 0 ≤ (if k^2 ≤ z i then T z else 0) := fun i _ => by
        split; exacts [hT0 z, le_rfl]
      by_cases hz : z ∈ B
      · rw [if_pos hz]; exact le_add_of_nonneg_right (Finset.sum_nonneg hnn)
      · rw [if_neg hz, zero_add]
        rw [hB, Fintype.mem_piFinset] at hz
        push Not at hz
        obtain ⟨j, hj⟩ := hz
        have hj' : k^2 ≤ z j := by simpa using hj
        have := Finset.single_le_sum hnn (Finset.mem_univ j)
        rwa [if_pos hj'] at this
    have h1 := hasSum_le hcmp hH hall
    have h2 : ∑ i, t i ≤ (m+1) * (δ / p^m) := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => htle i)
      simpa using this
    linarith
  have hm : (0:ℝ) < m+1 := by positivity
  have hpm : p^m ≠ 0 := pow_ne_zero _ hp0.ne'
  constructor
  · rw [hval]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left lower hc0)
    rw [← hc]; field_simp
  · rw [hval]
    refine (mul_le_mul_of_nonneg_left upper hc0).trans (le_of_eq ?_)
    rw [← hc]; field_simp

/-- **Main theorem.** For every number `N = m+1` of bidders the allocation `q` is feasible and
`∑_{x ∈ X(k)} ρ(x) min_i ∇_i⁺ q(x) → 1/N`. -/
theorem brooks_du (m : ℕ) :
    ∃ q' : (Fin (m+1) → ℕ) → Fin (m+1) → ℝ,
      (∀ z i, 0 ≤ q' z i) ∧ (∀ z, ∑ i, q' z i ≤ 1) ∧ (∀ z i, z i = 0 → q' z i = 0) ∧
      Tendsto (fun k : ℕ => ∑ z ∈ Fintype.piFinset (fun _ : Fin (m+1) => Finset.range (k^2+1)),
          rho m k z * ⨅ i, (if z i < k^2 then
            ((k:ℝ) - 1) * (q' (Function.update z i (z i + 1)) i - q' z i) else 0))
        atTop (𝓝 (1/(m+1))) := by
  refine ⟨q m, q_nonneg m, q_sum_le m, q_zero m, ?_⟩
  change Tendsto (value m) atTop (𝓝 (1/(m+1)))
  have h1 : Tendsto (fun k : ℕ => 1 - 1/(k:ℝ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
  rw [sub_zero] at h1
  have h2 : Tendsto (fun k : ℕ => rexp (-(k:ℝ)/2)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have : Tendsto (fun k : ℕ => (k:ℝ)/2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
    exact (tendsto_neg_atTop_atBot.comp this).congr fun k => by simp [neg_div]
  have low := h1.mul ((tendsto_const_nhds (x := (1:ℝ)/(m+1))).sub (h2.const_mul ((m:ℝ)+1)))
  have up := h1.mul_const ((1:ℝ)/(m+1))
  simp only [mul_zero, sub_zero, one_mul] at low up
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low up ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with k hk using (bounds m k hk).1
  · filter_upwards [eventually_ge_atTop 2] with k hk using (bounds m k hk).2

end BrooksDu

#print axioms BrooksDu.brooks_du
