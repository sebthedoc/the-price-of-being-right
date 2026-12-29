import Mathlib

/-!
Theorem 8(a), 8(d), 8(c) on preferred habitat with very risk-averse arbitrageurs, as statements in
a Hilbert space (PROOF.md, section 6, with Lemmas 1 to 5). α0 = 1 throughout. Quotations below are
from that section.
-/

set_option autoImplicit false
noncomputable section

namespace HAB

open MeasureTheory Set Filter Polynomial
open scoped Topology ENNReal RealInnerProductSpace

/-! ## Setting

"Setting. δ > 0. H = L²((0,∞), e^(-δτ)dτ). λ_0 = 0 and λ_1..λ_K distinct positive reals,
e_i(τ) = e^(-λ_i τ), V = span(e_0..e_K) ..., Π the orthogonal projection on V, τ the identity
function, P = Π_{i=1}^K λ_i/(δ+λ_i)." -/

def μ (δ : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun τ => ENNReal.ofReal (Real.exp (-(δ * τ)))

abbrev H (δ : ℝ) := Lp ℝ 2 (μ δ)

structure Rates (K : ℕ) where
  lam : Fin K → ℝ
  pos : ∀ i, 0 < lam i
  inj : Function.Injective lam

variable {δ : ℝ} {K : ℕ}

/- λ_0 = 0, λ_1, ..., λ_K. -/
def Rates.Λ (r : Rates K) : Fin (K + 1) → ℝ := Fin.cons 0 r.lam

@[simp] lemma Λ_zero (r : Rates K) : r.Λ 0 = 0 := rfl
@[simp] lemma Λ_succ (r : Rates K) (i : Fin K) : r.Λ i.succ = r.lam i := by
  simp [Rates.Λ]

lemma Λ_nonneg (r : Rates K) (i : Fin (K + 1)) : 0 ≤ r.Λ i := by
  cases i using Fin.cases
  · simp
  · rw [Λ_succ]; exact (r.pos _).le

lemma Λ_injective (r : Rates K) : Function.Injective r.Λ :=
  Fin.cons_injective_iff.2
    ⟨by rintro ⟨i, hi⟩; exact (r.pos i).ne' hi, r.inj⟩

/-! ### The measure -/

lemma measurable_dens (δ : ℝ) : Measurable fun τ => ENNReal.ofReal (Real.exp (-(δ * τ))) := by
  fun_prop

lemma integral_μ (δ : ℝ) (g : ℝ → ℝ) :
    ∫ τ, g τ ∂μ δ = ∫ τ in Ioi 0, Real.exp (-(δ * τ)) * g τ := by
  unfold μ
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_dens δ)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]

lemma integrable_μ (δ : ℝ) (g : ℝ → ℝ) :
    Integrable g (μ δ) ↔ IntegrableOn (fun τ => Real.exp (-(δ * τ)) * g τ) (Ioi 0) := by
  unfold μ
  rw [integrable_withDensity_iff_integrable_smul' (measurable_dens δ)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, IntegrableOn]

lemma ae_μ_iff (δ : ℝ) {p : ℝ → Prop} :
    (∀ᵐ τ ∂μ δ, p τ) ↔ ∀ᵐ τ ∂volume.restrict (Ioi (0:ℝ)), p τ := by
  have h1 : μ δ ≪ volume.restrict (Ioi 0) := withDensity_absolutelyContinuous _ _
  have h2 : volume.restrict (Ioi 0) ≪ μ δ :=
    withDensity_absolutelyContinuous' (measurable_dens δ).aemeasurable
      (ae_of_all _ fun τ => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
  exact ⟨fun h => h2.ae_le h, fun h => h1.ae_le h⟩

lemma ae_pos (δ : ℝ) : ∀ᵐ τ ∂μ δ, (0:ℝ) < τ :=
  (ae_μ_iff δ).2 (ae_restrict_mem measurableSet_Ioi)

/- ∫0^∞ τ^n e^(-aτ) dτ = n!/a^(n+1). -/
lemma integrableOn_mom (n : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun τ : ℝ => τ ^ n * Real.exp (-(a * τ))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := n) (b := a)
    (by have : (0:ℝ) ≤ n := n.cast_nonneg; linarith) one_pos ha
  refine h.congr_fun (fun τ _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_natCast, Real.rpow_one, neg_mul]

lemma integral_mom (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ τ in Ioi (0:ℝ), τ ^ n * Real.exp (-(a * τ)) = n.factorial / a ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := n + 1) (r := a)
    (by positivity) ha
  rw [Real.Gamma_nat_eq_factorial, show ((n:ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast] at h
  rw [show (n.factorial : ℝ) / a ^ (n + 1) = (1 / a) ^ (n + 1) * n.factorial by
    rw [div_pow, one_pow]; ring, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast]

variable [hδ : Fact (0 < δ)]

instance : IsFiniteMeasure (μ δ) := by
  refine ⟨?_⟩
  unfold μ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h := integrableOn_mom 0 hδ.out
  simp only [pow_zero, one_mul] at h
  exact h.lintegral_lt_top

/-! ### The elements e^(-aτ) and τ of H -/

lemma memLp_exp {a : ℝ} (ha : 0 ≤ a) : MemLp (fun τ => Real.exp (-(a * τ))) 2 (μ δ) := by
  refine MemLp.of_bound (by fun_prop) 1 ?_
  filter_upwards [ae_pos δ] with τ hτ
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg ha hτ.le

lemma memLp_id : MemLp (fun τ : ℝ => τ) 2 (μ δ) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop), integrable_μ]
  exact (integrableOn_mom 2 hδ.out).congr_fun (fun τ _ => mul_comm _ _) measurableSet_Ioi

lemma inner_toLp {f g : ℝ → ℝ} (hf : MemLp f 2 (μ δ)) (hg : MemLp g 2 (μ δ)) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ τ, f τ * g τ ∂μ δ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with τ h1 h2
  rw [h1, h2]
  exact mul_comm _ _

variable (δ) in
def tid : H δ := (memLp_id (δ := δ)).toLp _

variable (δ) in
def e (r : Rates K) (i : Fin (K + 1)) : H δ := (memLp_exp (δ := δ) (Λ_nonneg r i)).toLp _

lemma inner_e_e (r : Rates K) (i j : Fin (K + 1)) :
    ⟪e δ r i, e δ r j⟫ = 1 / (δ + r.Λ i + r.Λ j) := by
  unfold e
  rw [inner_toLp, integral_μ]
  have h := integral_mom 0 (a := δ + r.Λ i + r.Λ j)
    (by have := hδ.out; have := Λ_nonneg r i; have := Λ_nonneg r j; linarith)
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
  show Real.exp (-(δ * τ)) * (Real.exp (-(r.Λ i * τ)) * Real.exp (-(r.Λ j * τ))) = _
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1; ring

lemma inner_tid_e (r : Rates K) (i : Fin (K + 1)) :
    ⟪tid δ, e δ r i⟫ = 1 / (δ + r.Λ i) ^ 2 := by
  unfold e tid
  rw [inner_toLp, integral_μ]
  have h := integral_mom 1 (a := δ + r.Λ i)
    (by have := hδ.out; have := Λ_nonneg r i; linarith)
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, show 1 + 1 = 2 from rfl] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
  show Real.exp (-(δ * τ)) * (τ * Real.exp (-(r.Λ i * τ))) = τ * Real.exp (-((δ + r.Λ i) * τ))
  rw [mul_left_comm, ← Real.exp_add]
  congr 2; ring

lemma inner_tid_tid : ⟪tid δ, tid δ⟫ = 2 / δ ^ 3 := by
  unfold tid
  rw [inner_toLp, integral_μ]
  have h := integral_mom 2 hδ.out
  simp only [Nat.factorial_two, Nat.cast_ofNat, show 2 + 1 = 3 from rfl] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
  ring

/-! ### Independence, V, and the value at zero -/

lemma coe_sum_e (r : Rates K) (c : Fin (K + 1) → ℝ) :
    ⇑(∑ i, c i • e δ r i) =ᵐ[μ δ] fun τ => ∑ i, c i * Real.exp (-(r.Λ i * τ)) := by
  have h : ∀ i, ⇑(c i • e δ r i) =ᵐ[μ δ] fun τ => c i * Real.exp (-(r.Λ i * τ)) := by
    intro i
    filter_upwards [Lp.coeFn_smul (c i) (e δ r i),
      (memLp_exp (δ := δ) (Λ_nonneg r i)).coeFn_toLp] with τ h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul]
    unfold e
    rw [h2]
  have hs : ∀ s : Finset (Fin (K + 1)), ⇑(∑ i ∈ s, c i • e δ r i)
      =ᵐ[μ δ] fun τ => ∑ i ∈ s, c i * Real.exp (-(r.Λ i * τ)) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℝ 2 (μ δ)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (c a • e δ r a) (∑ i ∈ s, c i • e δ r i), h a, ih]
        with τ h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert ha]
  exact hs _

/- "V = span(e_0..e_K) (independent, so "value at 0" is well defined on V)". -/
lemma linearIndependent_e (r : Rates K) : LinearIndependent ℝ (e δ r) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 : (fun τ => ∑ i, c i * Real.exp (-(r.Λ i * τ)))
      =ᵐ[volume.restrict (Ioi (0:ℝ))] fun _ => (0:ℝ) := by
    refine (ae_μ_iff δ).1 ?_
    filter_upwards [coe_sum_e (δ := δ) r c, Lp.coeFn_zero ℝ 2 (μ δ)] with τ h1 h2
    rw [← h1, hc, h2]; rfl
  have h1 := Measure.eqOn_open_of_ae_eq h0 isOpen_Ioi (by fun_prop) continuousOn_const
  set x : Fin (K + 1) → ℝ := fun i => Real.exp (-(r.Λ i)) with hx
  have hxi : Function.Injective x := fun i j hij =>
    Λ_injective r (neg_injective (Real.exp_injective hij))
  have hpow : ∀ (i : Fin (K + 1)) (n : ℕ),
      Real.exp (-(r.Λ i * ((n:ℝ) + 1))) = x i ^ (n + 1) := by
    intro i n
    rw [hx, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hv : (fun i => c i * x i) = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hxi fun j => ?_
    have := h1 (show ((j:ℕ):ℝ) + 1 ∈ Ioi (0:ℝ) from mem_Ioi.2 (by positivity))
    simp only [hpow] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by ring
  intro i
  have := congrFun hv i
  exact (mul_eq_zero.1 this).resolve_right (Real.exp_pos _).ne'

variable (δ) in
def V (r : Rates K) : Submodule ℝ (H δ) := Submodule.span ℝ (range (e δ r))

instance (r : Rates K) : FiniteDimensional ℝ (V δ r) :=
  FiniteDimensional.span_of_finite ℝ (finite_range _)

lemma e_mem (r : Rates K) (i : Fin (K + 1)) : e δ r i ∈ V δ r :=
  Submodule.subset_span (mem_range_self i)

variable (δ) in
def basis (r : Rates K) : Module.Basis (Fin (K + 1)) ℝ (V δ r) :=
  Module.Basis.span (linearIndependent_e r)

lemma basis_coe (r : Rates K) (i : Fin (K + 1)) : (basis δ r i : H δ) = e δ r i :=
  Module.Basis.coe_span_apply _ _

/- The coefficients of v ∈ V, and its value at zero Σ c_i (each e_i is 1 at 0). -/
variable (δ) in
def coeff (r : Rates K) : V δ r →ₗ[ℝ] (Fin (K + 1) → ℝ) := (basis δ r).equivFun.toLinearMap

variable (δ) in
def val0 (r : Rates K) : V δ r →ₗ[ℝ] ℝ := ∑ i, (LinearMap.proj i).comp (coeff δ r)

lemma val0_apply (r : Rates K) (v : V δ r) : val0 δ r v = ∑ i, coeff δ r v i := by
  simp [val0]

lemma sum_coeff (r : Rates K) (v : V δ r) : ∑ i, coeff δ r v i • e δ r i = (v : H δ) := by
  have h := congrArg (Subtype.val) ((basis δ r).sum_equivFun v)
  simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, basis_coe] at h
  exact h

/- The continuous representative of v ∈ V. -/
def rep (r : Rates K) (v : V δ r) (τ : ℝ) : ℝ :=
  ∑ i, coeff δ r v i * Real.exp (-(r.Λ i * τ))

lemma coe_ae_rep (r : Rates K) (v : V δ r) : ⇑(v : H δ) =ᵐ[μ δ] rep r v := by
  have h := coe_sum_e (δ := δ) r (coeff δ r v)
  rwa [sum_coeff] at h

lemma continuous_rep (r : Rates K) (v : V δ r) : Continuous (rep r v) := by
  unfold rep; fun_prop

/- "Value at 0" is that of any representative that is continuous on [0, ∞). -/
theorem val0_well_defined (r : Rates K) (v : V δ r) (f : ℝ → ℝ) (hf : ContinuousOn f (Ici 0))
    (hfv : f =ᵐ[μ δ] ⇑(v : H δ)) : f 0 = val0 δ r v := by
  have h : f =ᵐ[volume.restrict (Ioi (0:ℝ))] rep r v :=
    (ae_μ_iff δ).1 (hfv.trans (coe_ae_rep r v))
  have h1 := Measure.eqOn_open_of_ae_eq h isOpen_Ioi (hf.mono Ioi_subset_Ici_self)
    (continuous_rep r v).continuousOn
  have h2 : EqOn f (rep r v) (Ici 0) :=
    h1.of_subset_closure hf (continuous_rep r v).continuousOn Ioi_subset_Ici_self
      (closure_Ioi (0:ℝ)).ge
  rw [h2 self_mem_Ici, val0_apply]
  simp [rep]

/-! ## Lemmas 1 and 2: one rational function -/

/- A polynomial of degree ≤ n + 1 with n + 1 distinct roots. -/
lemma eq_C_mul_prod {n : ℕ} (p : ℝ[X]) (x : Fin (n + 1) → ℝ) (hx : Function.Injective x)
    (hd : p.natDegree ≤ n + 1) (hr : ∀ j, p.eval (x j) = 0) :
    p = C (p.coeff (n + 1)) * ∏ j, (X - C (x j)) := by
  set q := ∏ j, (X - C (x j)) with hq
  have qm : q.Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have qd : q.natDegree = n + 1 := by
    rw [hq, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
  have h : p - C (p.coeff (n + 1)) * q = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx (fun j => ?_) ?_
    · rw [eval_sub, eval_mul, hr, hq, eval_prod,
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp), mul_zero, sub_zero]
    · rw [Fintype.card_fin]
      have le : (p - C (p.coeff (n + 1)) * q).natDegree ≤ n + 1 :=
        (natDegree_sub_le _ _).trans (max_le hd ((natDegree_C_mul_le _ _).trans qd.le))
      have top : (p - C (p.coeff (n + 1)) * q).coeff (n + 1) = 0 := by
        rw [coeff_sub, coeff_C_mul, ← qd, qm.coeff_natDegree, mul_one, sub_self]
      refine lt_of_le_of_ne le fun heq => ?_
      have : (p - C (p.coeff (n + 1)) * q).leadingCoeff = 0 := by
        rw [leadingCoeff, heq]; exact top
      rw [leadingCoeff_eq_zero] at this
      rw [this, natDegree_zero] at heq
      omega
  exact sub_eq_zero.1 h

/- M(X) = Σ k_i Π_{j ≠ i} (X + λ_j), the numerator of Σ k_i/(s + λ_i). -/
def Mp (r : Rates K) (k : Fin (K + 1) → ℝ) : ℝ[X] :=
  ∑ i, C (k i) * ∏ j ∈ Finset.univ.erase i, (X + C (r.Λ j))

lemma card_erase_fin (i : Fin (K + 1)) : (Finset.univ.erase i).card = K := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rfl

lemma prod_erase_monic (r : Rates K) (i : Fin (K + 1)) :
    (∏ j ∈ Finset.univ.erase i, (X + C (r.Λ j))).Monic ∧
      (∏ j ∈ Finset.univ.erase i, (X + C (r.Λ j))).natDegree = K := by
  refine ⟨monic_prod_of_monic _ _ fun j _ => monic_X_add_C _, ?_⟩
  rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_add_C _]
  simp only [natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one, card_erase_fin]

lemma Mp_natDegree (r : Rates K) (k : Fin (K + 1) → ℝ) : (Mp r k).natDegree ≤ K :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_le _ _).trans (prod_erase_monic r i).2.le

lemma Mp_coeff (r : Rates K) (k : Fin (K + 1) → ℝ) : (Mp r k).coeff K = ∑ i, k i := by
  unfold Mp
  rw [finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨m, d⟩ := prod_erase_monic r i
  have := m.coeff_natDegree
  rw [d] at this
  rw [coeff_C_mul, this, mul_one]

lemma Mp_eval (r : Rates K) (k : Fin (K + 1) → ℝ) {s : ℝ} (hs : ∀ j, s + r.Λ j ≠ 0) :
    (Mp r k).eval s = (∏ j, (s + r.Λ j)) * ∑ i, k i / (s + r.Λ i) := by
  unfold Mp
  rw [eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, eval_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [eval_add, eval_X, eval_C]
  have := hs i
  field_simp

lemma pos_add (r : Rates K) {s : ℝ} (hs : 0 < s) (j : Fin (K + 1)) : 0 < s + r.Λ j := by
  have := Λ_nonneg r j; linarith

variable (δ) in
def P (r : Rates K) : ℝ := ∏ i, r.lam i / (δ + r.lam i)

lemma P_pos (r : Rates K) : 0 < P δ r :=
  Finset.prod_pos fun i _ => div_pos (r.pos i) (add_pos hδ.out (r.pos i))

/- "Let c_i be the coefficients of Πτ, r = τ - Σ c_i e_i". -/
variable (δ) in
def πt (r : Rates K) : V δ r := (V δ r).orthogonalProjectionOnto (tid δ)

variable (δ) in
def res (r : Rates K) : H δ := tid δ - (πt δ r : H δ)

lemma res_orth (r : Rates K) (w : H δ) (hw : w ∈ V δ r) : ⟪res δ r, w⟫ = 0 :=
  Submodule.starProjection_inner_eq_zero (K := V δ r) (tid δ) w hw

/- Φ(s) = 1/s² - Σ c_i/(s + λ_i). "Orthogonality r ⊥ V says Φ(δ+λ_j) = 0 for j = 0..K". -/
def Φ (r : Rates K) (c : Fin (K + 1) → ℝ) (s : ℝ) : ℝ := 1 / s ^ 2 - ∑ i, c i / (s + r.Λ i)

lemma inner_res_e (r : Rates K) (j : Fin (K + 1)) :
    ⟪res δ r, e δ r j⟫ = Φ r (coeff δ r (πt δ r)) (δ + r.Λ j) := by
  unfold res Φ
  rw [inner_sub_left, inner_tid_e, ← sum_coeff r (πt δ r), sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, inner_e_e, mul_one_div]
  congr 1; ring

/- N(s) = Φ(s) s² Π_{i≥1}(s + λ_i). -/
def Np (r : Rates K) (c : Fin (K + 1) → ℝ) : ℝ[X] := (∏ i, (X + C (r.lam i))) - X * Mp r c

lemma Np_eval (r : Rates K) (c : Fin (K + 1) → ℝ) {s : ℝ} (hs : 0 < s) :
    (Np r c).eval s = Φ r c s * (s ^ 2 * ∏ i, (s + r.lam i)) := by
  have h : ∏ j, (s + r.Λ j) = s * ∏ i, (s + r.lam i) := by
    rw [Fin.prod_univ_succ]; simp
  unfold Np Φ
  rw [eval_sub, eval_mul, eval_X, Mp_eval r c fun j => (pos_add r hs j).ne', h, eval_prod]
  simp only [eval_add, eval_X, eval_C]
  field_simp

lemma Np_eq (r : Rates K) :
    Np r (coeff δ r (πt δ r))
      = C (-∑ i, coeff δ r (πt δ r) i) * ∏ j, (X - C (δ + r.Λ j)) := by
  set c := coeff δ r (πt δ r) with hc
  have mon : (∏ i, (X + C (r.lam i))).Monic := monic_prod_of_monic _ _ fun j _ => monic_X_add_C _
  have deg : (∏ i, (X + C (r.lam i))).natDegree = K := by
    rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_add_C _]
    simp only [natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
      Fintype.card_fin]
  have d : (Np r c).natDegree ≤ K + 1 := by
    refine (natDegree_sub_le _ _).trans (max_le (by omega) ?_)
    refine natDegree_mul_le.trans ?_
    have := Mp_natDegree r c
    rw [natDegree_X]; omega
  have top : (Np r c).coeff (K + 1) = -∑ i, c i := by
    unfold Np
    rw [coeff_sub, coeff_X_mul, Mp_coeff,
      coeff_eq_zero_of_natDegree_lt (by omega), zero_sub]
  rw [← top]
  refine eq_C_mul_prod (Np r c) (fun j => δ + r.Λ j)
    (fun i j h => Λ_injective r (add_left_cancel h)) d fun j => ?_
  have hs : 0 < δ + r.Λ j := pos_add r hδ.out j
  rw [Np_eval r c hs, ← inner_res_e, res_orth r _ (e_mem r j), zero_mul]

/-- Lemma 2: "(Πτ)(0) = -κ = (-1)^K P/δ". -/
theorem val0_πt (r : Rates K) : val0 δ r (πt δ r) = (-1) ^ K * P δ r / δ := by
  have d0 := hδ.out
  have h := congrArg (fun p : ℝ[X] => p.eval 0) (Np_eq (δ := δ) r)
  simp only [Np, eval_sub, eval_mul, eval_X, zero_mul, sub_zero, eval_prod, eval_add, eval_C,
    zero_add, zero_sub] at h
  rw [val0_apply]
  have e1 : ∏ j, (-(δ + r.Λ j)) = (-1) ^ (K + 1) * (δ * ∏ i, (δ + r.lam i)) := by
    rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, Fin.prod_univ_succ]
    simp
  rw [e1] at h
  have hq : (∏ i, (δ + r.lam i)) ≠ 0 :=
    (Finset.prod_pos fun i _ => add_pos d0 (r.pos i)).ne'
  have hP : P δ r = (∏ i, r.lam i) / ∏ i, (δ + r.lam i) := Finset.prod_div_distrib _ _
  have sq : ((-1:ℝ) ^ K) * (-1) ^ K = 1 := by rw [← mul_pow]; norm_num
  rw [hP, h, pow_succ]
  field_simp
  linear_combination (-∑ i, coeff δ r (πt δ r) i) * sq

/-- Lemma 2: "||r||² = <r,τ> = ... = -Φ'(δ) = P²/δ³". -/
theorem norm_res_sq (r : Rates K) : ‖res δ r‖ ^ 2 = P δ r ^ 2 / δ ^ 3 := by
  have d0 := hδ.out
  set c := coeff δ r (πt δ r) with hc
  have h1 : ‖res δ r‖ ^ 2 = 2 / δ ^ 3 - ∑ i, c i / (δ + r.Λ i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    have : ⟪res δ r, res δ r⟫ = ⟪res δ r, tid δ⟫ := by
      conv_lhs => arg 3; rw [res]
      rw [inner_sub_right, res_orth r _ (πt δ r).2, sub_zero]
    rw [this, res, inner_sub_left, inner_tid_tid, ← sum_coeff r (πt δ r), sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, real_inner_comm, inner_tid_e, mul_one_div]
  have hΦ : HasDerivAt (Φ r c) (-2 / δ ^ 3 + ∑ i, c i / (δ + r.Λ i) ^ 2) δ := by
    have a : HasDerivAt (fun s : ℝ => 1 / s ^ 2) (-2 / δ ^ 3) δ := by
      have := (hasDerivAt_const δ (1:ℝ)).div (hasDerivAt_pow 2 δ) (pow_ne_zero 2 d0.ne')
      refine this.congr_deriv ?_
      field_simp
      ring
    have b : HasDerivAt (fun s => ∑ i, c i / (s + r.Λ i))
        (∑ i, -(c i / (δ + r.Λ i) ^ 2)) δ := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      have := (hasDerivAt_const δ (c i)).div ((hasDerivAt_id δ).add_const (r.Λ i))
        (pos_add r d0 i).ne'
      refine this.congr_deriv ?_
      simp only [id]
      ring
    refine (a.sub b).congr_deriv ?_
    rw [Finset.sum_neg_distrib, sub_neg_eq_add]
  set den : ℝ → ℝ := fun s => s ^ 2 * ∏ i, (s + r.lam i) with hden
  have dpos : 0 < den δ :=
    mul_pos (pow_pos d0 2) (Finset.prod_pos fun i _ => add_pos d0 (r.pos i))
  have dd : DifferentiableAt ℝ den δ := by
    have : DifferentiableAt ℝ (fun s : ℝ => ∏ i, (s + r.lam i)) δ :=
      (HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun i s => s + r.lam i)
        (f' := fun _ => (1:ℝ)) fun i _ => (hasDerivAt_id δ).add_const _).differentiableAt
    exact (differentiableAt_id.pow 2).mul this
  have N0 : (Np r c).eval δ = 0 := by
    rw [hc, Np_eq, eval_mul, eval_prod,
      Finset.prod_eq_zero (Finset.mem_univ 0) (by simp), mul_zero]
  have N1 : (Np r c).derivative.eval δ = (-∑ i, c i) * ∏ i, (-r.lam i) := by
    have z : (X - C (δ + r.Λ 0)).eval δ = 0 := by simp
    rw [hc, Np_eq, Fin.prod_univ_succ, derivative_C_mul, eval_mul, eval_C, derivative_mul,
      eval_add, eval_mul, eval_mul, z, zero_mul, add_zero, derivative_X_sub_C, eval_one, one_mul,
      eval_prod]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by simp
  have hq : HasDerivAt (fun s => (Np r c).eval s / den s)
      ((Np r c).derivative.eval δ / den δ) δ := by
    have := ((Np r c).hasDerivAt δ).div dd.hasDerivAt dpos.ne'
    refine this.congr_deriv ?_
    rw [N0, zero_mul, sub_zero, sq, mul_div_mul_right _ _ dpos.ne']
  have hΦ' : HasDerivAt (Φ r c) ((Np r c).derivative.eval δ / den δ) δ := by
    refine hq.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds d0] with s hs
    have : 0 < den s :=
      mul_pos (pow_pos hs 2) (Finset.prod_pos fun i _ => add_pos hs (r.pos i))
    rw [Np_eval r c hs, mul_div_cancel_right₀ _ this.ne']
  have key := hΦ.unique hΦ'
  have s0 : ∑ i, c i = (-1) ^ K * P δ r / δ := by
    rw [hc, ← val0_apply, val0_πt]
  have hQ : (∏ i, (δ + r.lam i)) ≠ 0 :=
    (Finset.prod_pos fun i _ => add_pos d0 (r.pos i)).ne'
  have hP : P δ r = (∏ i, r.lam i) / ∏ i, (δ + r.lam i) := Finset.prod_div_distrib _ _
  have hn : ∏ i, (-r.lam i) = (-1) ^ K * ∏ i, r.lam i := by
    rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  have sq1 : ((-1:ℝ) ^ K) * (-1) ^ K = 1 := by rw [← mul_pow]; norm_num
  have rhs : (Np r c).derivative.eval δ / den δ = -(P δ r ^ 2 / δ ^ 3) := by
    rw [N1, s0, hn, hden, hP]
    have s2 : (-1:ℝ) ^ (K * 2) = 1 := by rw [mul_comm, pow_mul]; norm_num
    field_simp
    ring_nf
    rw [s2]
    ring
  rw [rhs] at key
  rw [h1]
  linear_combination (-1 : ℝ) * key

/-! ## Lemma 3 and Theorem 8(a) -/

lemma norm_res (r : Rates K) : ‖res δ r‖ = P δ r / (δ * Real.sqrt δ) := by
  have d0 := hδ.out
  have h : (P δ r / (δ * Real.sqrt δ)) ^ 2 = P δ r ^ 2 / δ ^ 3 := by
    rw [div_pow, mul_pow, Real.sq_sqrt d0.le]; ring
  rw [← Real.sqrt_sq (norm_nonneg _), norm_res_sq, ← h, Real.sqrt_sq]
  exact div_nonneg (P_pos r).le (mul_nonneg d0.le (Real.sqrt_nonneg _))

lemma val0_πt_ne (r : Rates K) : val0 δ r (πt δ r) ≠ 0 := by
  rw [val0_πt]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (P_pos r).ne') hδ.out.ne'

lemma abs_val0_πt (r : Rates K) : |val0 δ r (πt δ r)| = P δ r / δ := by
  rw [val0_πt, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (P_pos r), abs_of_pos hδ.out]

/- "Put p = g(0)/(Πτ)(0) and u = g + pr". The value at zero of Πh. -/
variable (δ) in
def πval (r : Rates K) : H δ →L[ℝ] ℝ :=
  (val0 δ r).toContinuousLinearMap.comp (V δ r).orthogonalProjectionOnto

lemma πval_apply (r : Rates K) (h : H δ) :
    πval δ r h = val0 δ r ((V δ r).orthogonalProjectionOnto h) := rfl

/- "Write Th = u; T is a bounded linear map of H." -/
variable (δ) in
def T (r : Rates K) : H δ →L[ℝ] H δ :=
  (V δ r).starProjection
    + (πval δ r).smulRight ((val0 δ r (πt δ r))⁻¹ • res δ r)

/- "u = g + (g(0)/(Πτ)(0)) r" -/
theorem T_apply (r : Rates K) (h : H δ) :
    T δ r h = (V δ r).starProjection h
      + (πval δ r h / val0 δ r (πt δ r)) • res δ r := by
  simp only [T, ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply, smul_smul,
    div_eq_mul_inv]

/-- "||u - g|| = |g(0)|/sqrt(δ)". -/
theorem norm_T_sub_proj (r : Rates K) (h : H δ) :
    ‖T δ r h - (V δ r).starProjection h‖ = |πval δ r h| / Real.sqrt δ := by
  have d0 := hδ.out
  have s0 : 0 < Real.sqrt δ := Real.sqrt_pos.2 d0
  have p := P_pos (δ := δ) r
  rw [T_apply, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div, abs_val0_πt, norm_res]
  field_simp

/- Iv(τ) = ∫0^τ v, the paper's primitive, computed from any representative of v ∈ H. -/
def prim (v : H δ) (τ : ℝ) : ℝ := ∫ s in (0:ℝ)..τ, v s

/- The primitive of v ∈ V as an element of H: c_0 τ + Σ_{i≥1} c_i (1 - e_i)/λ_i. -/
variable (δ) in
def w0 (r : Rates K) (v : V δ r) : H δ :=
  ∑ i : Fin K, (coeff δ r v i.succ / r.lam i) • (e δ r 0 - e δ r i.succ)

variable (δ) in
def primH (r : Rates K) (v : V δ r) : H δ := coeff δ r v 0 • tid δ + w0 δ r v

lemma w0_mem (r : Rates K) (v : V δ r) : w0 δ r v ∈ V δ r :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.sub_mem _ (e_mem r 0) (e_mem r i.succ))

/- Σ a_j (e_0 - e_j) in the basis e_0, ..., e_K. -/
lemma sum_cons_smul (r : Rates K) (a : Fin K → ℝ) :
    ∑ i, (Fin.cons (∑ j, a j) (fun j => -a j) : Fin (K + 1) → ℝ) i • e δ r i
      = ∑ j, a j • (e δ r 0 - e δ r j.succ) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, neg_smul, Finset.sum_neg_distrib, Finset.sum_smul,
    ← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← smul_sub]

def primF (r : Rates K) (v : V δ r) (τ : ℝ) : ℝ :=
  coeff δ r v 0 * τ
    + ∑ i : Fin K, coeff δ r v i.succ / r.lam i * (1 - Real.exp (-(r.lam i * τ)))

lemma hasDerivAt_primF (r : Rates K) (v : V δ r) (τ : ℝ) :
    HasDerivAt (primF r v) (rep r v τ) τ := by
  have a : HasDerivAt (fun τ => coeff δ r v 0 * τ) (coeff δ r v 0) τ := by
    simpa using (hasDerivAt_id τ).const_mul (coeff δ r v 0)
  have b : HasDerivAt (fun τ => ∑ i : Fin K,
        coeff δ r v i.succ / r.lam i * (1 - Real.exp (-(r.lam i * τ))))
      (∑ i : Fin K, coeff δ r v i.succ * Real.exp (-(r.lam i * τ))) τ := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have := ((((hasDerivAt_id τ).const_mul (r.lam i)).fun_neg).exp.const_sub 1).const_mul
      (coeff δ r v i.succ / r.lam i)
    refine this.congr_deriv ?_
    have := (r.pos i).ne'
    simp only [id]
    field_simp
  refine (a.add b).congr_deriv ?_
  unfold rep
  rw [Fin.sum_univ_succ]
  simp

lemma primF_zero (r : Rates K) (v : V δ r) : primF r v 0 = 0 := by simp [primF]

lemma primH_ae (r : Rates K) (v : V δ r) : ⇑(primH δ r v) =ᵐ[μ δ] primF r v := by
  have hw : w0 δ r v = ∑ i, (Fin.cons (∑ i : Fin K, coeff δ r v i.succ / r.lam i)
      (fun i => -(coeff δ r v i.succ / r.lam i)) : Fin (K + 1) → ℝ) i • e δ r i :=
    (sum_cons_smul r _).symm
  have h1 := coe_sum_e (δ := δ) r (Fin.cons (∑ i : Fin K, coeff δ r v i.succ / r.lam i)
      (fun i => -(coeff δ r v i.succ / r.lam i)))
  rw [← hw] at h1
  filter_upwards [h1, Lp.coeFn_add (coeff δ r v 0 • tid δ) (w0 δ r v),
    Lp.coeFn_smul (coeff δ r v 0) (tid δ), (memLp_id (δ := δ)).coeFn_toLp] with τ a b c d
  unfold primH primF
  rw [b, Pi.add_apply, c, Pi.smul_apply, a, smul_eq_mul]
  unfold tid
  rw [d, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Λ_zero, Λ_succ, zero_mul, neg_zero, Real.exp_zero,
    mul_one, mul_sub, Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib]
  ring

lemma prim_eq (r : Rates K) (v : V δ r) {τ : ℝ} (hτ : 0 ≤ τ) :
    prim (v : H δ) τ = primF r v τ := by
  have h : ∀ᵐ s ∂volume, s ∈ uIoc 0 τ → (v : H δ) s = rep r v s := by
    have := (ae_μ_iff δ).1 (coe_ae_rep (δ := δ) r v)
    rw [ae_restrict_iff' measurableSet_Ioi] at this
    filter_upwards [this] with s hs h
    rw [uIoc_of_le hτ] at h
    exact hs h.1
  unfold prim
  rw [intervalIntegral.integral_congr_ae h,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_primF r v s)
      ((continuous_rep r v).intervalIntegrable _ _), primF_zero, sub_zero]

lemma prim_ae (r : Rates K) (v : V δ r) : prim (v : H δ) =ᵐ[μ δ] ⇑(primH δ r v) := by
  filter_upwards [primH_ae r v, ae_pos δ] with τ a b
  rw [a, prim_eq r v b.le]

/- The equation "<Iv - h, w> = 0 for all w in V" in H. -/
lemma integral_eq_inner (r : Rates K) (v : V δ r) (h w : H δ) :
    ∫ τ, (prim (v : H δ) τ - h τ) * w τ ∂μ δ = ⟪primH δ r v - h, w⟫ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [prim_ae r v, Lp.coeFn_sub (primH δ r v) h] with τ a b
  rw [a, b, Pi.sub_apply]
  exact mul_comm _ _

lemma val0_e (r : Rates K) (i : Fin (K + 1)) : val0 δ r ⟨e δ r i, e_mem r i⟩ = 1 := by
  have : (⟨e δ r i, e_mem r i⟩ : V δ r) = basis δ r i := Subtype.ext (basis_coe r i).symm
  rw [val0_apply, this]
  simp only [coeff, LinearEquiv.coe_coe, Module.Basis.equivFun_apply, Module.Basis.repr_self]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; exact Finsupp.single_eq_of_ne hj
  · simp

lemma val0_w0 (r : Rates K) (v : V δ r) : val0 δ r ⟨w0 δ r v, w0_mem r v⟩ = 0 := by
  have : (⟨w0 δ r v, w0_mem r v⟩ : V δ r)
      = ∑ i : Fin K, (coeff δ r v i.succ / r.lam i) •
          (⟨e δ r 0, e_mem r 0⟩ - ⟨e δ r i.succ, e_mem r i.succ⟩) := by
    apply Subtype.ext
    simp [w0]
  rw [this, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, map_sub, val0_e, val0_e, sub_self, smul_zero]

/- Existence: v with Iv = (g - pΠτ) + pτ. -/
lemma exists_primH (r : Rates K) (h : H δ) : ∃ v : V δ r, primH δ r v = T δ r h := by
  set g := (V δ r).orthogonalProjectionOnto h with hg
  set p := val0 δ r g / val0 δ r (πt δ r) with hp
  set w := g - p • πt δ r with hw
  have vw : val0 δ r w = 0 := by
    rw [hw, map_sub, map_smul, smul_eq_mul, hp, div_mul_cancel₀ _ (val0_πt_ne r), sub_self]
  set k : Fin (K + 1) → ℝ := Fin.cons p (fun i => -(r.lam i * coeff δ r w i.succ)) with hk
  refine ⟨(basis δ r).equivFun.symm k, ?_⟩
  have ck : coeff δ r ((basis δ r).equivFun.symm k) = k := (basis δ r).equivFun.apply_symm_apply k
  have h0 : w0 δ r ((basis δ r).equivFun.symm k) = (w : H δ) := by
    unfold w0
    rw [ck, ← sum_coeff r w, Fin.sum_univ_succ (fun i => coeff δ r w i • e δ r i)]
    have z : coeff δ r w 0 = -∑ i : Fin K, coeff δ r w i.succ := by
      rw [val0_apply, Fin.sum_univ_succ] at vw
      linarith
    have t : ∀ i : Fin K, (k i.succ / r.lam i) • (e δ r 0 - e δ r i.succ)
        = coeff δ r w i.succ • e δ r i.succ - coeff δ r w i.succ • e δ r 0 := by
      intro i
      have : k i.succ / r.lam i = -coeff δ r w i.succ := by
        rw [hk, Fin.cons_succ, neg_div, mul_div_cancel_left₀ _ (r.pos i).ne']
      rw [this, neg_smul, smul_sub, neg_sub]
    rw [Finset.sum_congr rfl fun i _ => t i, Finset.sum_sub_distrib, z, neg_smul,
      Finset.sum_smul, sub_eq_neg_add]
  unfold primH
  rw [h0, ck, hk, Fin.cons_zero, T_apply, πval_apply, ← hg, ← hp, hw, res,
    Submodule.starProjection_apply, ← hg, Submodule.coe_sub, Submodule.coe_smul, smul_sub]
  abel

lemma primH_sub (r : Rates K) (v v' : V δ r) :
    primH δ r (v - v') = primH δ r v - primH δ r v' := by
  simp only [primH, w0, map_sub, Pi.sub_apply, sub_div, sub_smul, Finset.sum_sub_distrib]
  abel

/- Uniqueness: "if u = w0 + aτ ... is orthogonal to V, then 0 = Πu = w0 + aΠτ; at 0 this gives
a = 0; then w0 = 0." -/
lemma eq_zero_of_orth (r : Rates K) (d : V δ r) (h : ∀ w ∈ V δ r, ⟪primH δ r d, w⟫ = 0) :
    d = 0 := by
  have proj : (V δ r).orthogonalProjectionOnto (primH δ r d) = 0 :=
    Submodule.orthogonalProjectionOnto_eq_zero_iff.2
      ((V δ r).mem_orthogonal' _ |>.2 h)
  have split : (V δ r).orthogonalProjectionOnto (primH δ r d)
      = coeff δ r d 0 • πt δ r + ⟨w0 δ r d, w0_mem r d⟩ := by
    rw [primH, map_add, map_smul, πt]
    congr 1
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨w0 δ r d, w0_mem r d⟩
  rw [proj] at split
  have a0 : coeff δ r d 0 = 0 := by
    have := congrArg (val0 δ r) split
    rw [map_zero, map_add, map_smul, val0_w0, add_zero, smul_eq_mul] at this
    exact (mul_eq_zero.1 this.symm).resolve_right (val0_πt_ne r)
  rw [a0, zero_smul, zero_add] at split
  have w00 : w0 δ r d = 0 := (congrArg Subtype.val split).symm
  have all : ∀ i, coeff δ r d i = 0 := by
    intro i
    cases i using Fin.cases with
    | zero => exact a0
    | succ i =>
      have expand : ∑ j, (Fin.cons (∑ j : Fin K, coeff δ r d j.succ / r.lam j)
          (fun j => -(coeff δ r d j.succ / r.lam j)) : Fin (K + 1) → ℝ) j • e δ r j = 0 := by
        rw [sum_cons_smul]; exact w00
      have := Fintype.linearIndependent_iff.1 (linearIndependent_e (δ := δ) r) _ expand i.succ
      rw [Fin.cons_succ, neg_eq_zero, div_eq_zero_iff] at this
      exact this.resolve_right (r.pos i).ne'
  apply (basis δ r).equivFun.injective
  rw [map_zero]
  exact funext all

/-- Theorem 8(a), existence and uniqueness: "There is exactly one v in V with <Iv - h, w> = 0 for
all w in V." -/
theorem eight_a (r : Rates K) (h : H δ) :
    ∃! v : H δ, v ∈ V δ r ∧ MemLp (prim v) 2 (μ δ) ∧
      ∀ w ∈ V δ r, ∫ τ, (prim v τ - h τ) * w τ ∂μ δ = 0 := by
  have mem : ∀ v : V δ r, MemLp (prim (v : H δ)) 2 (μ δ) := fun v =>
    (Lp.memLp (primH δ r v)).ae_eq (prim_ae r v).symm
  have solves : ∀ v : V δ r, primH δ r v = T δ r h →
      ∀ w ∈ V δ r, ⟪primH δ r v - h, w⟫ = 0 := by
    intro v hv w hw
    rw [hv, T_apply, add_sub_right_comm, inner_add_left, real_inner_smul_left,
      res_orth r w hw, mul_zero, add_zero, ← neg_sub, inner_neg_left,
      Submodule.starProjection_inner_eq_zero h w hw, neg_zero]
  obtain ⟨v, hv⟩ := exists_primH r h
  refine ⟨v, ⟨v.2, mem v, fun w hw => ?_⟩, ?_⟩
  · rw [integral_eq_inner]; exact solves v hv w hw
  rintro v' ⟨hv', _, orth⟩
  have : (⟨v', hv'⟩ : V δ r) - v = 0 := by
    refine eq_zero_of_orth r _ fun w hw => ?_
    have a := orth w hw
    rw [integral_eq_inner r ⟨v', hv'⟩] at a
    rw [primH_sub, show primH δ r ⟨v', hv'⟩ - primH δ r v
        = (primH δ r ⟨v', hv'⟩ - h) - (primH δ r v - h) by abel,
      inner_sub_left, a, solves v hv w hw, sub_zero]
  exact congrArg Subtype.val (sub_eq_zero.1 this)

/-- Theorem 8(a), the formula: the primitive of that v is Th = Πh + ((Πh)(0)/(Πτ)(0)) (τ - Πτ). -/
theorem eight_a_formula (r : Rates K) (h v : H δ) (hv : v ∈ V δ r)
    (orth : ∀ w ∈ V δ r, ∫ τ, (prim v τ - h τ) * w τ ∂μ δ = 0) :
    prim v =ᵐ[μ δ] ⇑(T δ r h) := by
  have mem : MemLp (prim v) 2 (μ δ) :=
    (Lp.memLp (primH δ r ⟨v, hv⟩)).ae_eq (prim_ae r ⟨v, hv⟩).symm
  obtain ⟨v1, hv1⟩ := exists_primH r h
  have solves : ∀ w ∈ V δ r, ∫ τ, (prim (v1 : H δ) τ - h τ) * w τ ∂μ δ = 0 := by
    intro w hw
    rw [integral_eq_inner, hv1, T_apply, add_sub_right_comm, inner_add_left,
      real_inner_smul_left, res_orth r w hw, mul_zero, add_zero, ← neg_sub, inner_neg_left,
      Submodule.starProjection_inner_eq_zero h w hw, neg_zero]
  have mem1 : MemLp (prim (v1 : H δ)) 2 (μ δ) :=
    (Lp.memLp (primH δ r v1)).ae_eq (prim_ae r v1).symm
  have : v = v1 := (eight_a r h).unique ⟨hv, mem, orth⟩ ⟨v1.2, mem1, solves⟩
  rw [this, ← hv1]
  exact prim_ae r v1

/-- The consequence stated in section 3:
"| ||u_K(h) - h|| - sqrt(α0/δ) |(Πh)(0)| | ≤ ||h - Πh||" (α0 = 1). -/
theorem eight_a_bound (r : Rates K) (h : H δ) :
    |‖T δ r h - h‖ - |πval δ r h| / Real.sqrt δ| ≤ ‖h - (V δ r).starProjection h‖ := by
  rw [← norm_T_sub_proj, norm_sub_rev h]
  refine (abs_norm_sub_norm_le _ _).trans_eq ?_
  congr 1; abel

/-! ## Lemma 4 and Theorem 8(d) -/

/- "Let K0 in V with <K0,w> = w(0) on V". -/
lemma exists_kernel (r : Rates K) :
    ∃ k : V δ r, ∀ w : V δ r, ⟪(k : H δ), (w : H δ)⟫ = val0 δ r w := by
  refine ⟨(InnerProductSpace.toDual ℝ (V δ r)).symm (val0 δ r).toContinuousLinearMap, fun w => ?_⟩
  rw [← Submodule.coe_inner, InnerProductSpace.toDual_symm_apply]
  rfl

/- "K0(0) = Σ k_i = Σ_{i=0}^K (δ+2λ_i) ≥ (K+1)δ". -/
lemma kernel_value (r : Rates K) (k : V δ r)
    (hk : ∀ w : V δ r, ⟪(k : H δ), (w : H δ)⟫ = val0 δ r w) :
    val0 δ r k = ∑ i, (δ + 2 * r.Λ i) := by
  have d0 := hδ.out
  set c := coeff δ r k with hc
  have F : ∀ j, ∑ i, c i / (δ + r.Λ j + r.Λ i) = 1 := by
    intro j
    have h := hk ⟨e δ r j, e_mem r j⟩
    rw [val0_e] at h
    rw [← h]
    show _ = ⟪(k : H δ), e δ r j⟫
    rw [← sum_coeff r k, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, inner_e_e, mul_one_div, ← hc]
    congr 1; ring
  set Q : ℝ[X] := ∏ i, (X + C (r.Λ i)) with hQ
  have Qm : Q.Monic := monic_prod_of_monic _ _ fun j _ => monic_X_add_C _
  have Qd : Q.natDegree = K + 1 := by
    rw [hQ, natDegree_prod_of_monic _ _ fun j _ => monic_X_add_C _]
    simp only [natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
      Fintype.card_fin]
  have Md := Mp_natDegree r c
  have top : (Q - Mp r c).coeff (K + 1) = 1 := by
    rw [coeff_sub, ← Qd, Qm.coeff_natDegree, coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
  have eq : Q - Mp r c = ∏ j, (X - C (δ + r.Λ j)) := by
    have := eq_C_mul_prod (Q - Mp r c) (fun j => δ + r.Λ j)
      (fun i j h => Λ_injective r (add_left_cancel h))
      ((natDegree_sub_le _ _).trans (max_le Qd.le (by omega))) fun j => by
        have hs : 0 < δ + r.Λ j := pos_add r d0 j
        rw [eval_sub, hQ, eval_prod, Mp_eval r c fun i => (pos_add r hs i).ne', F j, mul_one]
        simp
    rwa [top, C_1, one_mul] at this
  have h := congrArg (fun p : ℝ[X] => p.coeff K) eq
  simp only [coeff_sub, Mp_coeff] at h
  have a : Q.coeff K = ∑ i, r.Λ i := by
    have := Finset.prod_X_add_C_coeff Finset.univ r.Λ (k := K) (by simp)
    rw [← hQ] at this
    rw [this, Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel_left,
      Finset.powersetCard_one]
    simp
  have b : (∏ j, (X - C (δ + r.Λ j))).coeff K = -∑ i, (δ + r.Λ i) := by
    have := prod_X_sub_C_coeff_card_pred Finset.univ (fun j => δ + r.Λ j) (by simp)
    rwa [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at this
  rw [a, b] at h
  have e2 : ∑ i, (δ + 2 * r.Λ i) = (∑ i, r.Λ i) + ∑ i, (δ + r.Λ i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [val0_apply, ← hc, e2]
  linarith

/- "||T K0|| ≥ K0(0)/sqrt(δ) - ||K0||, so ||T|| ≥ sqrt(K0(0)/δ) - 1". -/
lemma le_opNorm_T (r : Rates K) : Real.sqrt (K + 1) - 1 ≤ ‖T δ r‖ := by
  have d0 := hδ.out
  have s0 : 0 < Real.sqrt δ := Real.sqrt_pos.2 d0
  obtain ⟨k, hk⟩ := exists_kernel (δ := δ) r
  have big : ((K:ℝ) + 1) * δ ≤ val0 δ r k := by
    rw [kernel_value r k hk]
    have : ∑ _i : Fin (K + 1), δ ≤ ∑ i, (δ + 2 * r.Λ i) :=
      Finset.sum_le_sum fun i _ => by linarith [Λ_nonneg r i]
    simpa using this
  have v0 : 0 < val0 δ r k := lt_of_lt_of_le (by positivity) big
  have nk : ‖(k : H δ)‖ ^ 2 = val0 δ r k := by rw [← real_inner_self_eq_norm_sq, hk]
  set x := ‖(k : H δ)‖ with hx
  have x0 : 0 < x := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    rw [← hx] at *
    rw [← h] at nk
    rw [← nk] at v0
    simp at v0
  have proj : (V δ r).starProjection (k : H δ) = k :=
    Submodule.starProjection_eq_self_iff.2 k.2
  have pv : πval δ r (k : H δ) = val0 δ r k := by
    rw [πval_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have low : x ^ 2 / Real.sqrt δ - x ≤ ‖T δ r k‖ := by
    have h := norm_T_sub_proj r (k : H δ)
    rw [proj, pv, abs_of_pos v0, ← nk] at h
    have := norm_sub_le (T δ r k) (k : H δ)
    rw [h, ← hx] at this
    linarith
  have up := (T δ r).le_opNorm (k : H δ)
  rw [← hx] at up
  have main : x / Real.sqrt δ - 1 ≤ ‖T δ r‖ := by
    have : (x / Real.sqrt δ - 1) * x ≤ ‖T δ r‖ * x := by
      refine le_trans (le_of_eq ?_) (low.trans up)
      ring
    exact le_of_mul_le_mul_right this x0
  refine le_trans (sub_le_sub_right ?_ 1) main
  rw [le_div_iff₀ s0, ← Real.sqrt_mul (by positivity)]
  rw [Real.sqrt_le_left x0.le, nk]
  exact big

/-- Theorem 8(d): "Take for each K such a set of K rates. There is h in H with
sup_K ||T_K h|| = ∞." -/
theorem eight_d (r : ∀ K, Rates K) :
    ∃ h : H δ, ¬ BddAbove (range fun K => ‖T δ (r K) h‖) := by
  by_contra hc
  push Not at hc
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun K => T δ (r K)) fun h => by
    obtain ⟨b, hb⟩ := hc h
    exact ⟨b, fun K => hb (mem_range_self K)⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((C + 1) ^ 2)
  have a := (le_opNorm_T (δ := δ) (r n)).trans (hC n)
  have : C + 1 < Real.sqrt (n + 1) := by
    refine lt_of_le_of_lt (le_abs_self _) ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  linarith

/-! ## Lemma 5 and Theorem 8(c) -/

/- h is differentiable on (0,∞) with derivative h', continuous at 0 from the right, and h, h' are
in H. Every C¹ function on [0,∞) with h, h' in H is of this kind. -/
structure Smooth (δ : ℝ) (h h' : ℝ → ℝ) : Prop where
  cont : ContinuousWithinAt h (Ici 0) 0
  deriv : ∀ τ, 0 < τ → HasDerivAt h (h' τ) τ
  mem : MemLp h 2 (μ δ)
  mem' : MemLp h' 2 (μ δ)

def Smooth.toH {h h' : ℝ → ℝ} (s : Smooth δ h h') : H δ := s.mem.toLp h
def Smooth.toH' {h h' : ℝ → ℝ} (s : Smooth δ h h') : H δ := s.mem'.toLp h'

/- "<f,g'> = <δf - f', g> (integrate (f g e^(-δτ))'; the product is integrable with integrable
derivative, so it tends to 0)". -/
lemma parts {f f' g g' : ℝ → ℝ} (sf : Smooth δ f f') (sg : Smooth δ g g') (h0 : f 0 * g 0 = 0) :
    ⟪sf.toH, sg.toH'⟫ = δ * ⟪sf.toH, sg.toH⟫ - ⟪sf.toH', sg.toH⟫ := by
  set F : ℝ → ℝ := fun τ => Real.exp (-(δ * τ)) * (f τ * g τ) with hF
  set G : ℝ → ℝ := fun τ => f' τ * g τ + f τ * g' τ - δ * (f τ * g τ) with hG
  have i1 : Integrable (fun τ => f' τ * g τ) (μ δ) := sf.mem'.integrable_mul sg.mem
  have i2 : Integrable (fun τ => f τ * g' τ) (μ δ) := sf.mem.integrable_mul sg.mem'
  have i3 : Integrable (fun τ => f τ * g τ) (μ δ) := sf.mem.integrable_mul sg.mem
  have iG : Integrable G (μ δ) := (i1.add i2).sub (i3.const_mul δ)
  have der : ∀ τ ∈ Ioi (0:ℝ), HasDerivAt F (Real.exp (-(δ * τ)) * G τ) τ := by
    intro τ hτ
    have a : HasDerivAt (fun τ => Real.exp (-(δ * τ))) (Real.exp (-(δ * τ)) * -δ) τ := by
      have := (((hasDerivAt_id τ).const_mul δ).fun_neg).exp
      simpa using this
    have b := (sf.deriv τ hτ).mul (sg.deriv τ hτ)
    refine (a.mul b).congr_deriv ?_
    simp only [hG, Pi.mul_apply]
    ring
  have intF : IntegrableOn F (Ioi 0) := (integrable_μ δ _).1 i3
  have intF' : IntegrableOn (fun τ => Real.exp (-(δ * τ)) * G τ) (Ioi 0) := (integrable_μ δ _).1 iG
  have lim : Tendsto F atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi der intF' intF
  have c0 : ContinuousWithinAt F (Ici 0) 0 := by
    have a : ContinuousWithinAt (fun τ => Real.exp (-(δ * τ))) (Ici 0) 0 := by
      exact (by fun_prop : Continuous fun τ => Real.exp (-(δ * τ))).continuousWithinAt
    exact a.mul (sf.cont.mul sg.cont)
  have ftc := integral_Ioi_of_hasDerivAt_of_tendsto c0 der intF' lim
  have F0 : F 0 = 0 := by simp [hF, h0]
  rw [F0, sub_zero, ← integral_μ] at ftc
  have i12 : ∫ τ, f' τ * g τ + f τ * g' τ ∂μ δ
      = (∫ τ, f' τ * g τ ∂μ δ) + ∫ τ, f τ * g' τ ∂μ δ := integral_add i1 i2
  have e1 : ∫ τ, G τ ∂μ δ = (∫ τ, f' τ * g τ ∂μ δ) + (∫ τ, f τ * g' τ ∂μ δ)
      - δ * ∫ τ, f τ * g τ ∂μ δ := by
    rw [← i12, ← integral_const_mul]
    exact integral_sub (i1.add i2) (i3.const_mul δ)
  rw [e1] at ftc
  unfold Smooth.toH Smooth.toH'
  rw [inner_toLp, inner_toLp, inner_toLp]
  linarith

/- "With f = g and g(0) = 0: δ||g||²/2 = <g,g'>, so ||g|| ≤ (2/δ)||g'||." -/
lemma self_parts {g g' : ℝ → ℝ} (sg : Smooth δ g g') (h0 : g 0 = 0) :
    δ * ‖sg.toH‖ ^ 2 = 2 * ⟪sg.toH, sg.toH'⟫ := by
  have h := parts sg sg (by rw [h0, mul_zero])
  rw [real_inner_self_eq_norm_sq, real_inner_comm sg.toH sg.toH'] at h
  linarith

lemma le_of_self_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (h : c * a ^ 2 ≤ b * a) : a ≤ b / c := by
  rw [le_div_iff₀ hc]
  rcases eq_or_lt_of_le ha with h0 | h0
  · rw [← h0, zero_mul]; exact hb
  have : (a * c) * a ≤ b * a := by
    refine le_trans (le_of_eq ?_) h; ring
  exact le_of_mul_le_mul_right this h0

lemma poincare {g g' : ℝ → ℝ} (sg : Smooth δ g g') (h0 : g 0 = 0) :
    ‖sg.toH‖ ≤ 2 * ‖sg.toH'‖ / δ := by
  refine le_of_self_bound (norm_nonneg _) (by positivity) hδ.out ?_
  rw [self_parts sg h0, mul_assoc, mul_comm ‖sg.toH'‖]
  exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) two_pos.le

/- The primitive of v ∈ V is a function of this kind. -/
lemma smooth_primF (r : Rates K) (v : V δ r) : Smooth δ (primF r v) (rep r v) where
  cont := (hasDerivAt_primF r v 0).continuousAt.continuousWithinAt
  deriv τ _ := hasDerivAt_primF r v τ
  mem := (Lp.memLp (primH δ r v)).ae_eq (primH_ae r v)
  mem' := (Lp.memLp (v : H δ)).ae_eq (coe_ae_rep r v)

lemma toH_primF (r : Rates K) (v : V δ r) : (smooth_primF r v).toH = primH δ r v :=
  Lp.ext ((smooth_primF r v).mem.coeFn_toLp.trans (primH_ae r v).symm)

lemma toH'_primF (r : Rates K) (v : V δ r) : (smooth_primF r v).toH' = (v : H δ) :=
  Lp.ext ((smooth_primF r v).mem'.coeFn_toLp.trans (coe_ae_rep r v).symm)

lemma Smooth.sub {f f' g g' : ℝ → ℝ} (sf : Smooth δ f f') (sg : Smooth δ g g') :
    Smooth δ (f - g) (f' - g') where
  cont := sf.cont.sub sg.cont
  deriv τ hτ := (sf.deriv τ hτ).sub (sg.deriv τ hτ)
  mem := sf.mem.sub sg.mem
  mem' := sf.mem'.sub sg.mem'

lemma Smooth.toH_sub {f f' g g' : ℝ → ℝ} (sf : Smooth δ f f') (sg : Smooth δ g g') :
    (sf.sub sg).toH = sf.toH - sg.toH := MemLp.toLp_sub sf.mem sg.mem

lemma Smooth.toH'_sub {f f' g g' : ℝ → ℝ} (sf : Smooth δ f f') (sg : Smooth δ g g') :
    (sf.sub sg).toH' = sf.toH' - sg.toH' := MemLp.toLp_sub sf.mem' sg.mem'

/-- Theorem 8(c), the bound: "If h is C¹ with h, h' in H and h(0) = 0, then
||Th - h|| ≤ (8/δ)||h' - v*|| for all v* in V." -/
theorem eight_c_bound (r : Rates K) {h h' : ℝ → ℝ} (s : Smooth δ h h') (h0 : h 0 = 0)
    (vs : H δ) (hvs : vs ∈ V δ r) :
    ‖T δ r s.toH - s.toH‖ ≤ 8 / δ * ‖s.toH' - vs‖ := by
  have d0 := hδ.out
  set v : V δ r := ⟨vs, hvs⟩ with hv
  obtain ⟨u, hu⟩ := exists_primH r s.toH
  have sf := s.sub (smooth_primF r v)
  have se := (smooth_primF r u).sub (smooth_primF r v)
  have f0 : (h - primF r v) 0 = 0 := by simp [h0, primF_zero]
  have e0 : (primF r u - primF r v) 0 = 0 := by simp [primF_zero]
  have Hf : sf.toH = s.toH - primH δ r v := by
    rw [← toH_primF r v]; exact Smooth.toH_sub _ _
  have Hf' : sf.toH' = s.toH' - vs := by
    rw [show vs = (smooth_primF (δ := δ) r v).toH' from (toH'_primF r v).symm]
    exact Smooth.toH'_sub _ _
  have He : se.toH = T δ r s.toH - primH δ r v := by
    rw [← hu, ← toH_primF r u, ← toH_primF r v]; exact Smooth.toH_sub _ _
  have He' : se.toH' = (u : H δ) - (v : H δ) := by
    rw [← toH'_primF r u, ← toH'_primF r v]; exact Smooth.toH'_sub _ _
  have mem' : se.toH' ∈ V δ r := by rw [He']; exact Submodule.sub_mem _ u.2 v.2
  /- "Since e' is in V: <Th,e'> = <h,e'>" -/
  have key : ⟪se.toH, se.toH'⟫ = ⟪sf.toH, se.toH'⟫ := by
    have z : ⟪T δ r s.toH - s.toH, se.toH'⟫ = 0 := by
      rw [T_apply, add_sub_right_comm, inner_add_left, real_inner_smul_left,
        res_orth r _ mem', mul_zero, add_zero, ← neg_sub, inner_neg_left,
        Submodule.starProjection_inner_eq_zero _ _ mem', neg_zero]
    rw [He, Hf]
    rw [inner_sub_left] at z
    rw [inner_sub_left, inner_sub_left, sub_eq_zero.1 z]
  have pf := poincare sf f0
  have ibp := parts sf se (by rw [f0, zero_mul])
  have cs : ⟪sf.toH, se.toH'⟫ ≤ (δ * ‖sf.toH‖ + ‖sf.toH'‖) * ‖se.toH‖ := by
    rw [ibp]
    have a := real_inner_le_norm sf.toH se.toH
    have b := (abs_le.1 (abs_real_inner_le_norm sf.toH' se.toH)).1
    have := mul_le_mul_of_nonneg_left a d0.le
    nlinarith
  have dpf : δ * ‖sf.toH‖ ≤ 2 * ‖sf.toH'‖ := by
    have := mul_le_mul_of_nonneg_left pf d0.le
    rwa [mul_div_cancel₀ _ d0.ne'] at this
  have ne : ‖se.toH‖ ≤ 6 * ‖sf.toH'‖ / δ := by
    refine le_of_self_bound (norm_nonneg _) (by positivity) d0 ?_
    rw [self_parts se e0, key]
    have : (δ * ‖sf.toH‖ + ‖sf.toH'‖) * ‖se.toH‖ ≤ (3 * ‖sf.toH'‖) * ‖se.toH‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  have split : T δ r s.toH - s.toH = se.toH - sf.toH := by rw [He, Hf]; abel
  rw [split, ← Hf']
  have pf' : ‖sf.toH‖ ≤ 2 * ‖sf.toH'‖ / δ := pf
  refine (norm_sub_le _ _).trans ((add_le_add ne pf').trans_eq ?_)
  ring

/- "In general h = (h - h(0)) + h(0), and the constant is in V, so by 8(a)
||T h(0) - h(0)|| = |h(0)|/sqrt(δ)". -/
lemma norm_T_const (r : Rates K) (a : ℝ) :
    ‖T δ r (a • e δ r 0) - a • e δ r 0‖ = |a| / Real.sqrt δ := by
  have mem : a • e δ r 0 ∈ V δ r := Submodule.smul_mem _ _ (e_mem r 0)
  have proj : (V δ r).starProjection (a • e δ r 0) = a • e δ r 0 :=
    Submodule.starProjection_eq_self_iff.2 mem
  have pv : πval δ r (a • e δ r 0) = a := by
    rw [map_smul, πval_apply,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨e δ r 0, e_mem r 0⟩, val0_e,
      smul_eq_mul, mul_one]
  have h := norm_T_sub_proj r (a • e δ r 0)
  rwa [proj, pv] at h

/-- Theorem 8(c), the limit: "If the V_K increase with dense union, then for every C¹ h with h, h'
in H, ||T_K h - h|| → |h(0)|/sqrt(δ)." -/
theorem eight_c_limit (r : ∀ K, Rates K) (mono : Monotone fun K => V δ (r K))
    (dense : (⨆ K, V δ (r K)).topologicalClosure = ⊤) {h h' : ℝ → ℝ} (s : Smooth δ h h') :
    Tendsto (fun K => ‖T δ (r K) s.toH - s.toH‖) atTop (𝓝 (|h 0| / Real.sqrt δ)) := by
  have d0 := hδ.out
  have sc : Smooth δ (fun _ => h 0) (fun _ => 0) :=
    ⟨continuousWithinAt_const, fun τ _ => hasDerivAt_const τ _, memLp_const _, memLp_const _⟩
  have s1 := s.sub sc
  have z0 : (h - fun _ => h 0 : ℝ → ℝ) 0 = 0 := by simp
  have d1 : s1.toH' = s.toH' := by
    refine Lp.ext (s1.mem'.coeFn_toLp.trans ?_)
    refine EventuallyEq.trans ?_ s.mem'.coeFn_toLp.symm
    exact Eventually.of_forall fun τ => by simp
  have h1 : s1.toH = s.toH - sc.toH := by
    rw [show s1.toH = (s.sub sc).toH from rfl, Smooth.toH_sub]
  have hc : ∀ K, sc.toH = h 0 • e δ (r K) 0 := by
    intro K
    refine Lp.ext (sc.mem.coeFn_toLp.trans ?_)
    filter_upwards [Lp.coeFn_smul (h 0) (e δ (r K) 0),
      (memLp_exp (δ := δ) (Λ_nonneg (r K) 0)).coeFn_toLp] with τ a b
    rw [a, Pi.smul_apply]
    unfold e
    rw [b]
    simp
  have small : Tendsto (fun K => ‖T δ (r K) s1.toH - s1.toH‖) atTop (𝓝 0) := by
    have pr := Submodule.starProjection_tendsto_self (fun K => V δ (r K)) mono s.toH' dense.ge
    have : Tendsto (fun K => 8 / δ * ‖s.toH' - (V δ (r K)).starProjection s.toH'‖) atTop (𝓝 0) := by
      have := ((tendsto_const_nhds (x := s.toH')).sub pr).norm.const_mul (8 / δ)
      simpa using this
    refine squeeze_zero (fun K => norm_nonneg _) (fun K => ?_) this
    have := eight_c_bound (r K) s1 z0 ((V δ (r K)).starProjection s.toH')
      (Submodule.starProjection_apply_mem _ _)
    rwa [d1] at this
  have close : ∀ K, |‖T δ (r K) s.toH - s.toH‖ - |h 0| / Real.sqrt δ|
      ≤ ‖T δ (r K) s1.toH - s1.toH‖ := by
    intro K
    rw [← norm_T_const (r K) (h 0), ← hc K]
    refine (abs_norm_sub_norm_le _ _).trans_eq ?_
    congr 1
    rw [h1, map_sub]
    abel
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun K => norm_nonneg _) (fun K => by
    rw [Real.norm_eq_abs]; exact close K) small

/-! ### Density for λ_j = j c, by Weierstrass -/

def geom (c : ℝ) (hc : 0 < c) (K : ℕ) : Rates K where
  lam j := ((j:ℕ) + 1) * c
  pos j := mul_pos (by positivity) hc
  inj i j h := by
    have := mul_right_cancel₀ hc.ne' h
    exact Fin.ext (by exact_mod_cast add_right_cancel this)

lemma geom_Λ {c : ℝ} (hc : 0 < c) (K : ℕ) (i : Fin (K + 1)) : (geom c hc K).Λ i = (i:ℕ) * c := by
  cases i using Fin.cases with
  | zero => simp
  | succ i => simp [geom]

lemma e_geom_mem {c : ℝ} (hc : 0 < c) {K L : ℕ} (i : Fin (K + 1)) (h : (i:ℕ) ≤ L) :
    e δ (geom c hc K) i ∈ V δ (geom c hc L) := by
  have : e δ (geom c hc K) i = e δ (geom c hc L) ⟨i, by omega⟩ := by
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun τ => ?_)
    rw [geom_Λ, geom_Λ]
  rw [this]
  exact e_mem _ _

lemma monotone_geom {c : ℝ} (hc : 0 < c) : Monotone fun K => V δ (geom c hc K) := by
  intro K L h
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  exact e_geom_mem hc i (by omega)

/- p(e^(-cτ)) lies in some V_K. -/
lemma memLp_poly {c : ℝ} (hc : 0 < c) (p : ℝ[X]) :
    ∃ m : MemLp (fun τ => p.eval (Real.exp (-(c * τ)))) 2 (μ δ),
      m.toLp _ ∈ ⨆ K, V δ (geom c hc K) := by
  have mono : ∀ n : ℕ, MemLp (fun τ => Real.exp (-(c * τ)) ^ n) 2 (μ δ) ∧
      ∀ m : MemLp (fun τ => Real.exp (-(c * τ)) ^ n) 2 (μ δ),
        m.toLp _ ∈ ⨆ K, V δ (geom c hc K) := by
    intro n
    have eq : (fun τ => Real.exp (-(c * τ)) ^ n)
        = fun τ => Real.exp (-((geom c hc n).Λ (Fin.last n) * τ)) := by
      funext τ
      rw [← Real.exp_nat_mul, geom_Λ, Fin.val_last]
      congr 1; ring
    have m0 := memLp_exp (δ := δ) (Λ_nonneg (geom c hc n) (Fin.last n))
    refine ⟨eq ▸ m0, fun m => ?_⟩
    have : m.toLp _ = e δ (geom c hc n) (Fin.last n) :=
      MemLp.toLp_congr _ _ (Eventually.of_forall fun τ => congrFun eq τ)
    rw [this]
    exact Submodule.mem_iSup_of_mem n (e_mem _ _)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨mp, hp⟩ := hp
    obtain ⟨mq, hq⟩ := hq
    have m : MemLp (fun τ => (p + q).eval (Real.exp (-(c * τ)))) 2 (μ δ) := by
      simp only [eval_add]; exact mp.add mq
    refine ⟨m, ?_⟩
    have : m.toLp _ = mp.toLp _ + mq.toLp _ := by
      rw [← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall fun τ => eval_add)
    rw [this]
    exact Submodule.add_mem _ hp hq
  | monomial n a =>
    have m : MemLp (fun τ => (monomial n a).eval (Real.exp (-(c * τ)))) 2 (μ δ) := by
      simp only [eval_monomial]; exact (mono n).1.const_mul a
    refine ⟨m, ?_⟩
    have : m.toLp _ = a • (mono n).1.toLp _ := by
      rw [← MemLp.toLp_const_smul]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall fun τ => by
        simp [eval_monomial])
    rw [this]
    exact Submodule.smul_mem _ _ ((mono n).2 _)

/-- "for λ_j = j c by Weierstrass": the union of the V_K is dense. -/
theorem dense_geom {c : ℝ} (hc : 0 < c) :
    (⨆ K, V δ (geom c hc K)).topologicalClosure = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro h
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  /- a continuous compactly supported φ close to h -/
  obtain ⟨φ, φs, φh, φc, φm⟩ := (Lp.memLp h).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ε := ENNReal.ofReal (ε / 4)) (by simpa using by linarith)
  have d1 : dist h (φm.toLp φ) ≤ ε / 4 := by
    conv_lhs => rw [← Lp.toLp_coeFn h (Lp.memLp h)]
    rw [dist_edist, Lp.edist_toLp_toLp]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) φh
  /- φ(τ) = ψ(e^(-cτ)) with ψ continuous on [0,1] -/
  set ψ : ℝ → ℝ := fun x => if x = 0 then 0 else φ (-Real.log x / c) with hψ
  have ψc : ContinuousOn ψ (Icc 0 1) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h0 | h0
    · subst h0
      obtain ⟨R, hR⟩ := φs.isCompact.isBounded.subset_closedBall 0
      have z : ∀ᶠ y in 𝓝[Icc 0 1] (0:ℝ), ψ y = 0 := by
        have : ∀ᶠ y in 𝓝 (0:ℝ), y < Real.exp (-(c * R)) := Iio_mem_nhds (Real.exp_pos _)
        filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with y hy hy1
        simp only [hψ]
        split_ifs with h
        · rfl
        have y0 : 0 < y := lt_of_le_of_ne hy1.1 (Ne.symm h)
        refine image_eq_zero_of_notMem_tsupport fun hm => ?_
        have a := hR hm
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at a
        have l : Real.log y < -(c * R) := (Real.log_lt_iff_lt_exp y0).2 hy
        have : R < -Real.log y / c := by rw [lt_div_iff₀ hc]; linarith
        linarith [le_abs_self (-Real.log y / c)]
      have at0 : ψ 0 = 0 := by simp [hψ]
      refine (continuousWithinAt_const (b := (0:ℝ))).congr_of_eventuallyEq z at0
    · have : ContinuousAt (fun y => φ (-Real.log y / c)) x :=
        φc.continuousAt.comp ((Real.continuousAt_log h0.ne').neg.div_const c)
      refine (this.congr ?_).continuousWithinAt
      filter_upwards [isOpen_ne.mem_nhds h0.ne'] with y hy
      simp [hψ, hy]
  /- Weierstrass on [0,1] -/
  set m : ℝ := (μ δ).real univ with hm
  have m0 : 0 ≤ m := measureReal_nonneg
  set η : ℝ := ε / (4 * (Real.sqrt m + 1)) with hη
  have η0 : 0 < η := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 ψ ψc η η0
  obtain ⟨mp, hmem⟩ := memLp_poly (δ := δ) hc p
  refine ⟨mp.toLp _, hmem, ?_⟩
  have d2 : dist (φm.toLp φ) (mp.toLp _) ≤ ε / 4 := by
    rw [dist_eq_norm, ← MemLp.toLp_sub]
    have b : ∀ᵐ τ ∂μ δ,
        ‖(φm.sub mp).toLp _ τ‖ ≤ η := by
      filter_upwards [(φm.sub mp).coeFn_toLp, ae_pos δ] with τ a t0
      rw [a, Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
      have x1 : Real.exp (-(c * τ)) ∈ Icc (0:ℝ) 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by
          have := mul_pos hc t0; linarith)⟩
      have v : ψ (Real.exp (-(c * τ))) = φ τ := by
        simp only [hψ, ite_eq_right (Real.exp_pos _).ne', Real.log_exp]
        rw [neg_neg, mul_div_cancel_left₀ _ hc.ne']
      rw [← v]
      exact (hp _ x1).le
    have := Lp.norm_le_of_ae_bound (p := 2) η0.le b
    refine this.trans ?_
    have e2 : ((measureUnivNNReal (μ δ) : ℝ) ^ (2:ℝ≥0∞).toReal⁻¹) = Real.sqrt m := by
      rw [Real.sqrt_eq_rpow]
      simp only [measureUnivNNReal, hm, Measure.real, ENNReal.coe_toNNReal_eq_toReal,
        ENNReal.toReal_ofNat, one_div]
    rw [e2, hη]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg m]
  calc dist h (mp.toLp _) ≤ dist h (φm.toLp φ) + dist (φm.toLp φ) (mp.toLp _) := dist_triangle _ _ _
    _ ≤ ε / 4 + ε / 4 := add_le_add d1 d2
    _ < ε := by linarith

/-- Theorem 8(c) for λ_j = j c, with no density hypothesis. -/
theorem eight_c_geom {c : ℝ} (hc : 0 < c) {h h' : ℝ → ℝ} (s : Smooth δ h h') :
    Tendsto (fun K => ‖T δ (geom c hc K) s.toH - s.toH‖) atTop (𝓝 (|h 0| / Real.sqrt δ)) :=
  eight_c_limit (geom c hc) (monotone_geom hc) (dense_geom hc) s

/-! ## The limit system (L), Theorem 4(b): B = f is a solution

"Limit system (L). Find c in R^K and a K×K matrix Q such that B solving B' = c + QB, B(0) = 0
satisfies B_k = P_V f_k, where V = span{1, B_1..B_K} and P_V is the projection in L²(α)."
"(b) ... α = α0 e^(-δτ), λ_1..λ_K distinct ..., and f_1..f_K a basis of
{g in span(1, e^(-λ_j τ)) : g(0) = 0}. Then B = f solves (L)". -/

structure SolvesL (δ : ℝ) [Fact (0 < δ)] {K : ℕ} (f : Fin K → ℝ → ℝ) (c : Fin K → ℝ)
    (Q : Matrix (Fin K) (Fin K) ℝ) (B : Fin K → ℝ → ℝ) : Prop where
  start : ∀ k, B k 0 = 0
  ode : ∀ k τ, HasDerivAt (B k) (c k + ∑ j, Q k j * B j τ) τ
  memB : ∀ k, MemLp (B k) 2 (μ δ)
  memf : ∀ k, MemLp (f k) 2 (μ δ)
  proj : ∀ k, ∀ U : Submodule ℝ (H δ), ∀ [U.HasOrthogonalProjection],
    U = Submodule.span ℝ (insert ((memLp_const (1:ℝ)).toLp _)
      (range fun j => (memB j).toLp _)) →
    (memB k).toLp _ = U.starProjection ((memf k).toLp _)

/- A basis of {g ∈ V : g(0) = 0} is f_k = Σ_j C_kj (1 - e^(-λ_j τ)) with C invertible. -/
def shape (r : Rates K) (C : Matrix (Fin K) (Fin K) ℝ) (k : Fin K) (τ : ℝ) : ℝ :=
  ∑ j, C k j * (1 - Real.exp (-(r.lam j * τ)))

/-- Theorem 4(b), the solution: B = f solves (L), with c = Cλ and Q = -C diag(λ) C⁻¹; and the
space span{1, B} of (L) is the V of Theorem 8. -/
theorem solvesL_exponential (r : Rates K) (C : Matrix (Fin K) (Fin K) ℝ) (hC : IsUnit C.det) :
    SolvesL δ (shape r C) (C.mulVec r.lam) (-(C * Matrix.diagonal r.lam * C⁻¹)) (shape r C) ∧
      ∃ m : ∀ k, MemLp (shape r C k) 2 (μ δ),
        Submodule.span ℝ (insert ((memLp_const (1:ℝ)).toLp _)
          (range fun j => (m j).toLp (shape r C j))) = V δ r := by
  set E : Fin K → H δ := fun j => e δ r 0 - e δ r j.succ with hE
  have ae : ∀ k, ⇑(∑ j, C k j • E j) =ᵐ[μ δ] shape r C k := by
    intro k
    have eq : ∑ j, C k j • E j = ∑ i, (Fin.cons (∑ j, C k j) (fun j => -C k j)
        : Fin (K + 1) → ℝ) i • e δ r i := (sum_cons_smul r _).symm
    rw [eq]
    refine (coe_sum_e r _).trans (Eventually.of_forall fun τ => ?_)
    simp only [shape, Fin.sum_univ_succ (n := K), Fin.cons_zero, Fin.cons_succ, Λ_zero, Λ_succ,
      zero_mul, neg_zero, Real.exp_zero, mul_one, mul_sub, Finset.sum_sub_distrib, neg_mul,
      Finset.sum_neg_distrib]
    ring
  have m : ∀ k, MemLp (shape r C k) 2 (μ δ) := fun k => (Lp.memLp _).ae_eq (ae k)
  have toE : ∀ k, (m k).toLp (shape r C k) = ∑ j, C k j • E j := fun k =>
    Lp.ext ((m k).coeFn_toLp.trans (ae k).symm)
  have one : (memLp_const (1:ℝ) : MemLp (fun _ => (1:ℝ)) 2 (μ δ)).toLp _ = e δ r 0 := by
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun τ => ?_)
    simp
  have sp : Submodule.span ℝ (insert ((memLp_const (1:ℝ)).toLp _)
      (range fun j => (m j).toLp (shape r C j))) = V δ r := by
    set S := Submodule.span ℝ (insert ((memLp_const (1:ℝ) : MemLp (fun _ => (1:ℝ)) 2 (μ δ)).toLp _)
      (range fun j => (m j).toLp (shape r C j))) with hS
    have e0S : e δ r 0 ∈ S := by
      rw [← one]; exact Submodule.subset_span (mem_insert _ _)
    have fS : ∀ k, ∑ j, C k j • E j ∈ S := fun k => by
      rw [← toE]; exact Submodule.subset_span (mem_insert_of_mem _ (mem_range_self k))
    have ES : ∀ i, E i ∈ S := by
      intro i
      have inv : ∑ k, C⁻¹ i k • (∑ j, C k j • E j) = E i := by
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul C hC,
          Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true]
      rw [← inv]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (fS k)
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro x (rfl | ⟨k, rfl⟩)
      · rw [one]; exact e_mem r 0
      · show (m k).toLp (shape r C k) ∈ V δ r
        rw [toE]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
          (Submodule.sub_mem _ (e_mem r 0) (e_mem r j.succ))
    · rintro _ ⟨i, rfl⟩
      cases i using Fin.cases with
      | zero => exact e0S
      | succ i =>
        have : e δ r i.succ = e δ r 0 - E i := by simp [hE]
        rw [SetLike.mem_coe, this]
        exact Submodule.sub_mem _ e0S (ES i)
  refine ⟨⟨fun k => by simp [shape], fun k τ => ?_, m, m, fun k U _ hU => ?_⟩, m, sp⟩
  · have d : HasDerivAt (shape r C k)
        (∑ j, C k j * (r.lam j * Real.exp (-(r.lam j * τ)))) τ := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have := (((hasDerivAt_id τ).const_mul (r.lam j)).fun_neg).exp.const_sub 1
      refine (this.const_mul (C k j)).congr_deriv ?_
      simp only [id]
      ring
    refine d.congr_deriv ?_
    have q : ∑ j, (-(C * Matrix.diagonal r.lam * C⁻¹)) k j * shape r C j τ
        = -∑ j, C k j * (r.lam j * (1 - Real.exp (-(r.lam j * τ)))) := by
      set w : Fin K → ℝ := fun j => 1 - Real.exp (-(r.lam j * τ)) with hw
      have sh : (fun j => shape r C j τ) = C.mulVec w := rfl
      have : (-(C * Matrix.diagonal r.lam * C⁻¹)).mulVec (C.mulVec w)
          = -(C.mulVec ((Matrix.diagonal r.lam).mulVec w)) := by
        rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul C hC, Matrix.mul_one, ← Matrix.mulVec_mulVec]
      have := congrFun this k
      rw [← sh] at this
      simp only [Matrix.mulVec, dotProduct, Pi.neg_apply] at this
      simp only [Matrix.neg_apply] at this ⊢
      rw [this]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [Finset.sum_eq_single j]
      · rw [Matrix.diagonal_apply_eq]
      · intro i _ hi; rw [Matrix.diagonal_apply_ne _ hi.symm, zero_mul]
      · simp
    rw [q]
    simp only [Matrix.mulVec, dotProduct, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  · refine (Submodule.starProjection_eq_self_iff.2 ?_).symm
    rw [hU]
    exact Submodule.subset_span (mem_insert_of_mem _ (mem_range_self k))

end HAB

#print axioms HAB.val0_well_defined
#print axioms HAB.val0_πt
#print axioms HAB.norm_res_sq
#print axioms HAB.eight_a
#print axioms HAB.eight_a_formula
#print axioms HAB.T_apply
#print axioms HAB.norm_T_sub_proj
#print axioms HAB.eight_a_bound
#print axioms HAB.kernel_value
#print axioms HAB.eight_d
#print axioms HAB.eight_c_bound
#print axioms HAB.eight_c_limit
#print axioms HAB.dense_geom
#print axioms HAB.eight_c_geom
#print axioms HAB.solvesL_exponential
