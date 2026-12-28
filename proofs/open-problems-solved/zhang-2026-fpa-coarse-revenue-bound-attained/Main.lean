import Mathlib

/-!
# Revenue guarantee of a first-price auction with learning bidders

Zhang, arXiv 2610.24901v1: Definition 2 (Bayes coarse correlated equilibrium), Theorem 4.
For every exchangeable prior on `[0,V]^N` the infimum of revenue over equilibria is `R(K)`,
where `R` is the revenue function of the law of the average value and `E max v - N K = R(K)`.

Main results:
* `B59.lower_bound`: every prior, every equilibrium earns at least `R(K)`.
* `B59.revenue_guarantee`: every exchangeable prior, the guarantee equals `R(K)`.
* `B59.attained_only_if_common`: common atomless marginal, Zhang's bound is attained only if all
  values are equal.
* `B59.example_two_bidders`: the guarantee is `1 - 2/e` for two bidders with value 1.
-/

set_option linter.all false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace B59

/-! ## The auction -/

section Auction

open Finset

variable {N : ℕ} [NeZero N]

/-- The highest entry. -/
def top (a : Fin N → ℝ) : ℝ := univ.sup' univ_nonempty a

/-- Probability that `i` wins with the bids `a`: the highest bid wins, ties are split equally. -/
def share (a : Fin N → ℝ) (i : Fin N) : ℝ :=
  if a i = top a then ((univ.filter fun j => a j = top a).card : ℝ)⁻¹ else 0

/-- Payoff of `i` with values `v` and bids `a`: the winner pays the own bid. -/
def pay (i : Fin N) (v a : Fin N → ℝ) : ℝ := share a i * (v i - a i)

/-- Bayes coarse correlated equilibrium (Definition 2): a law `σ` of (values, bids) with value law
`π`, bids in `[0,V]`, in which no bidder gains by one fixed bid `d`. -/
structure IsBCCE (V : ℝ) (π : Measure (Fin N → ℝ))
    (σ : Measure ((Fin N → ℝ) × (Fin N → ℝ))) : Prop where
  prob : IsProbabilityMeasure σ
  values : σ.map Prod.fst = π
  bids : ∀ᵐ z ∂σ, ∀ i, z.2 i ∈ Icc 0 V
  obey : ∀ i, ∀ d ∈ Icc 0 V,
    ∫ z, pay i z.1 (Function.update z.2 i d) ∂σ ≤ ∫ z, pay i z.1 z.2 ∂σ

/-- Expected highest bid. -/
def revenue (σ : Measure ((Fin N → ℝ) × (Fin N → ℝ))) : ℝ := ∫ z, top z.2 ∂σ

/-- The revenue guarantee: the infimum of revenue over all equilibria. -/
def guarantee (V : ℝ) (π : Measure (Fin N → ℝ)) : ℝ :=
  sInf (revenue '' {σ | IsBCCE V π σ})

/-- The average value. -/
def avg (v : Fin N → ℝ) : ℝ := (∑ i, v i) / N

/-- The expected highest value. -/
def mN (π : Measure (Fin N → ℝ)) : ℝ := ∫ v, top v ∂π

lemma le_top (a : Fin N → ℝ) (i : Fin N) : a i ≤ top a := le_sup' a (mem_univ i)

lemma top_le {a : Fin N → ℝ} {c : ℝ} (h : ∀ i, a i ≤ c) : top a ≤ c :=
  sup'_le _ _ fun i _ => h i

lemma exists_top (a : Fin N → ℝ) : ∃ i, a i = top a := by
  obtain ⟨i, -, h⟩ := exists_mem_eq_sup' univ_nonempty a
  exact ⟨i, h.symm⟩

lemma card_top_pos (a : Fin N → ℝ) : 0 < (univ.filter fun j => a j = top a).card := by
  obtain ⟨i, h⟩ := exists_top a
  exact Finset.card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, h⟩⟩

lemma share_nonneg (a : Fin N → ℝ) (i : Fin N) : 0 ≤ share a i := by
  unfold share; split
  · positivity
  · exact le_rfl

lemma sum_share (a : Fin N → ℝ) : ∑ i, share a i = 1 := by
  unfold share
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (card_top_pos a).ne')]

lemma share_le_one (a : Fin N → ℝ) (i : Fin N) : share a i ≤ 1 :=
  (single_le_sum (fun j _ => share_nonneg a j) (mem_univ i)).trans (sum_share a).le

lemma measurable_top : Measurable (top : (Fin N → ℝ) → ℝ) := by
  have : (top : (Fin N → ℝ) → ℝ) = univ.sup' univ_nonempty (fun i (a : Fin N → ℝ) => a i) := by
    funext a
    rw [Finset.sup'_apply]
    rfl
  rw [this]
  exact Finset.measurable_sup' _ fun i _ => measurable_pi_apply i

lemma measurable_share (i : Fin N) : Measurable fun a : Fin N → ℝ => share a i := by
  unfold share
  refine Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_top) ?_
    measurable_const
  have h : Measurable fun a : Fin N → ℝ => ((univ.filter fun j => a j = top a).card : ℝ) := by
    have e : (fun a : Fin N → ℝ => ((univ.filter fun j => a j = top a).card : ℝ))
        = fun a => ∑ j, if a j = top a then (1:ℝ) else 0 := by
      funext a
      rw [sum_boole]
    rw [e]
    exact measurable_sum _ fun j _ => Measurable.ite
      (measurableSet_eq_fun (measurable_pi_apply j) measurable_top) measurable_const
      measurable_const
  exact h.inv

lemma measurable_avg : Measurable (avg : (Fin N → ℝ) → ℝ) := by unfold avg; fun_prop

/-- Payoffs add up to the value of the winner minus the highest bid. -/
lemma sum_pay (v a : Fin N → ℝ) : ∑ i, pay i v a = (∑ i, share a i * v i) - top a := by
  have h : ∀ i, pay i v a = share a i * v i - share a i * top a := by
    intro i
    unfold pay share
    split
    · rename_i h; rw [h]; ring
    · ring
  rw [sum_congr rfl fun i _ => h i, sum_sub_distrib, ← sum_mul, sum_share, one_mul]

variable {V : ℝ} {v : Fin N → ℝ}

lemma top_mem (h : ∀ i, v i ∈ Icc 0 V) : top v ∈ Icc 0 V := by
  obtain ⟨i, hi⟩ := exists_top v
  exact hi ▸ h i

lemma avg_mem (h : ∀ i, v i ∈ Icc 0 V) : avg v ∈ Icc 0 V := by
  have hN : (0:ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  refine ⟨div_nonneg (sum_nonneg fun i _ => (h i).1) hN.le, ?_⟩
  rw [avg, div_le_iff₀ hN]
  refine (sum_le_sum fun i _ => (h i).2).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

lemma top_le_mul_avg (h : ∀ i, 0 ≤ v i) : top v ≤ N * avg v := by
  have hN : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [avg, mul_div_cancel₀ _ hN]
  obtain ⟨i, hi⟩ := exists_top v
  rw [← hi]
  exact single_le_sum (fun j _ => h j) (mem_univ i)

lemma avg_le_top : avg v ≤ top v := by
  have hN : (0:ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [avg, div_le_iff₀ hN]
  refine (sum_le_sum fun i _ => le_top v i).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

end Auction

/-! ## Quantile function and revenue function of a law on `[0,V]` -/

section Quantile

variable (ν : Measure ℝ) [IsProbabilityMeasure ν] (V : ℝ)

/-- Quantile function. -/
def qf (s : ℝ) : ℝ := sInf (insert V {z | z ∈ Icc 0 V ∧ s ≤ cdf ν z})

/-- `Phi(q) = int_0^q x`. -/
def Phi (q : ℝ) : ℝ := ∫ s in (0:ℝ)..q, qf ν V s

/-- Price quantile function `max(Phi(q) - k, 0) / q`. -/
def Qp (k q : ℝ) : ℝ := max (Phi ν V q - k) 0 / q

/-- Revenue function. -/
def Rf (k : ℝ) : ℝ := ∫ q in (0:ℝ)..1, Qp ν V k q

def mean : ℝ := ∫ z, z ∂ν

variable {ν V}

lemma bdd_q (s : ℝ) (hV : 0 ≤ V) :
    BddBelow (insert V {z | z ∈ Icc 0 V ∧ s ≤ cdf ν z}) :=
  ⟨0, fun z hz => by
    rcases hz with rfl | hz
    · exact hV
    · exact hz.1.1⟩

lemma qf_mem (hV : 0 ≤ V) (s : ℝ) : qf ν V s ∈ Icc 0 V := by
  refine ⟨le_csInf (insert_nonempty _ _) fun z hz => ?_,
    csInf_le (bdd_q s hV) (mem_insert _ _)⟩
  rcases hz with rfl | hz
  · exact hV
  · exact hz.1.1

lemma qf_mono (hV : 0 ≤ V) : Monotone (qf ν V) := fun s t h =>
  csInf_le_csInf (bdd_q s hV) (insert_nonempty _ _)
    (insert_subset_insert fun z hz => ⟨hz.1, h.trans hz.2⟩)

lemma qf_int (hV : 0 ≤ V) (a b : ℝ) : IntervalIntegrable (qf ν V) volume a b :=
  (qf_mono hV).intervalIntegrable

variable (hsupp : ∀ᵐ z ∂ν, z ∈ Icc 0 V)
include hsupp

lemma cdf_V : cdf ν V = 1 := by
  rw [cdf_eq_real, measureReal_def]
  have : ν (Iic V) = 1 := by
    refine (prob_compl_eq_zero_iff measurableSet_Iic).1 ?_
    exact measure_mono_null (t := {z | ¬ z ∈ Icc 0 V}) (fun z hz h => hz h.2) (ae_iff.1 hsupp)
  rw [this, ENNReal.toReal_one]

lemma V_nonneg : 0 ≤ V := by
  obtain ⟨z, hz⟩ := hsupp.exists
  exact hz.1.trans hz.2

lemma qf_le_iff {s z : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (hz : z ∈ Icc 0 V) :
    qf ν V s ≤ z ↔ s ≤ cdf ν z := by
  have hV := V_nonneg hsupp
  constructor
  · intro h
    have key : ∀ z' > z, s ≤ cdf ν z' := by
      intro z' hz'
      obtain ⟨w, hw, hwz⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) (h.trans_lt hz')
      rcases hw with rfl | hw
      · exact hs.2.trans ((cdf_V hsupp).symm.le.trans (monotone_cdf ν hwz.le))
      · exact hw.2.trans (monotone_cdf ν hwz.le)
    have h1 : Tendsto (cdf ν) (𝓝[>] z) (𝓝 (cdf ν z)) :=
      ((cdf ν).right_continuous z).mono Ioi_subset_Ici_self
    exact ge_of_tendsto h1 (eventually_nhdsWithin_of_forall key)
  · intro h
    exact csInf_le (bdd_q s hV) (mem_insert_of_mem _ ⟨hz, h⟩)

/-- The quantile transform. -/
lemma map_qf : (volume.restrict (Ioc (0:ℝ) 1)).map (qf ν V) = ν := by
  have hV := V_nonneg hsupp
  have hm : Measurable (qf ν V) := (qf_mono hV).measurable
  haveI : IsProbabilityMeasure (volume.restrict (Ioc (0:ℝ) 1)) := ⟨by simp⟩
  haveI : IsProbabilityMeasure ((volume.restrict (Ioc (0:ℝ) 1)).map (qf ν V)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ]; simp⟩
  refine Measure.ext_of_Iic _ _ fun z => ?_
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply (hm measurableSet_Iic)]
  rcases lt_or_ge z 0 with hz | hz
  · have h1 : qf ν V ⁻¹' Iic z = ∅ := by
      ext s
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact hz.trans_le (qf_mem hV s).1
    have h2 : ν (Iic z) = 0 :=
      measure_mono_null (t := {w | ¬ w ∈ Icc 0 V})
        (fun w hw h => absurd (h.1.trans hw) (not_le.2 hz)) (ae_iff.1 hsupp)
    rw [h1, empty_inter, measure_empty, h2]
  rcases le_or_gt V z with hz' | hz'
  · have h1 : qf ν V ⁻¹' Iic z = univ := by
      ext s
      simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      exact (qf_mem hV s).2.trans hz'
    have h2 : ν (Iic z) = 1 := by
      refine (prob_compl_eq_zero_iff measurableSet_Iic).1 ?_
      exact measure_mono_null (t := {w | ¬ w ∈ Icc 0 V}) (fun w hw h => hw (h.2.trans hz'))
        (ae_iff.1 hsupp)
    rw [h1, univ_inter, h2]
    simp
  · have h1 : qf ν V ⁻¹' Iic z ∩ Ioc 0 1 = Ioc 0 (cdf ν z) := by
      ext s
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨h, h0, h1⟩
        exact ⟨h0, (qf_le_iff hsupp ⟨h0, h1⟩ ⟨hz, hz'.le⟩).1 h⟩
      · rintro ⟨h0, h⟩
        have h1 := h.trans (cdf_le_one ν z)
        exact ⟨(qf_le_iff hsupp ⟨h0, h1⟩ ⟨hz, hz'.le⟩).2 h, h0, h1⟩
    rw [h1, Real.volume_Ioc, sub_zero, cdf_eq_real, ofReal_measureReal]

lemma Phi_one : Phi ν V 1 = mean ν := by
  have hV := V_nonneg hsupp
  unfold Phi mean
  rw [intervalIntegral.integral_of_le zero_le_one]
  conv_rhs => rw [← map_qf hsupp]
  rw [integral_map (qf_mono hV).measurable.aemeasurable]
  exact aestronglyMeasurable_id

omit hsupp

lemma Phi_cont (hV : 0 ≤ V) : Continuous (Phi ν V) :=
  intervalIntegral.continuous_primitive (qf_int hV) 0

lemma Phi_sub (hV : 0 ≤ V) (a b : ℝ) : Phi ν V b - Phi ν V a = ∫ s in a..b, qf ν V s :=
  intervalIntegral.integral_interval_sub_left (qf_int hV _ _) (qf_int hV _ _)

lemma Phi_mono (hV : 0 ≤ V) : Monotone (Phi ν V) := fun a b h => by
  have h1 := Phi_sub (ν := ν) hV a b
  have h2 : 0 ≤ ∫ s in a..b, qf ν V s :=
    intervalIntegral.integral_nonneg h fun s _ => (qf_mem hV s).1
  linarith

@[simp] lemma Phi_zero : Phi ν V 0 = 0 := by simp [Phi]

lemma Phi_le_mul_qf (hV : 0 ≤ V) {q : ℝ} (hq : 0 ≤ q) : Phi ν V q ≤ q * qf ν V q := by
  have h := intervalIntegral.integral_mono_on hq (qf_int (ν := ν) hV 0 q)
    (intervalIntegrable_const (c := qf ν V q)) fun s hs => qf_mono hV hs.2
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  exact h

include hsupp in
lemma Phi_le_mul_mean {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) : Phi ν V q ≤ q * mean ν := by
  have hV := V_nonneg hsupp
  have h1 := Phi_le_mul_qf (ν := ν) hV hq.1
  have h2 := Phi_sub (ν := ν) hV q 1
  have h3 : (1 - q) * qf ν V q ≤ ∫ s in q..1, qf ν V s := by
    have h := intervalIntegral.integral_mono_on hq.2
      (intervalIntegrable_const (c := qf ν V q)) (qf_int (ν := ν) hV q 1) fun s hs => qf_mono hV hs.1
    rwa [intervalIntegral.integral_const, smul_eq_mul] at h
  rw [Phi_one hsupp] at h2
  have h4 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hq.2)
  have h5 := mul_le_mul_of_nonneg_left h3 hq.1
  rw [← h2] at h5
  linear_combination h4 + h5

lemma Qp_nonneg {k q : ℝ} (hq : 0 ≤ q) : 0 ≤ Qp ν V k q :=
  div_nonneg (le_max_right _ _) hq

lemma mean_nonneg (hsupp : ∀ᵐ z ∂ν, z ∈ Icc 0 V) : 0 ≤ mean ν :=
  integral_nonneg_of_ae (by filter_upwards [hsupp] with z hz using hz.1)

include hsupp in
lemma mean_le_V : mean ν ≤ V := by
  have hi : Integrable (fun z : ℝ => z) ν := by
    refine Integrable.of_bound aestronglyMeasurable_id V ?_
    filter_upwards [hsupp] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg hz.1]; exact hz.2
  have := integral_mono_ae hi (integrable_const V) (by filter_upwards [hsupp] with z hz using hz.2)
  simpa [mean] using this

include hsupp in
lemma Qp_le {k q : ℝ} (hk : 0 ≤ k) (hq : q ∈ Icc (0:ℝ) 1) : Qp ν V k q ≤ mean ν := by
  have h0 := mean_nonneg (ν := ν) hsupp
  rcases hq.1.eq_or_lt with h | h
  · simp [Qp, ← h, h0]
  rw [Qp, div_le_iff₀ h]
  have := Phi_le_mul_mean hsupp hq
  exact max_le (by linarith) (mul_nonneg h0 h.le)

lemma Qp_meas (hV : 0 ≤ V) (k : ℝ) : Measurable (Qp ν V k) :=
  (((Phi_cont hV).measurable.sub_const k).max measurable_const).div measurable_id

include hsupp in
lemma Qp_int {k a b : ℝ} (hk : 0 ≤ k) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (Qp ν V k) volume a b := by
  refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := mean ν))
    (Qp_meas (V_nonneg hsupp) k).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun q hq => ?_)
  have h : q ∈ Icc (0:ℝ) 1 := Set.uIcc_subset_Icc ha hb (Set.uIoc_subset_uIcc hq)
  show ‖Qp ν V k q‖ ≤ mean ν
  rw [Real.norm_eq_abs, abs_of_nonneg (Qp_nonneg h.1)]
  exact Qp_le hsupp hk h

end Quantile

/-! ## The revenue function -/

section Revenue

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {V : ℝ} (hsupp : ∀ᵐ z ∂ν, z ∈ Icc 0 V)
include hsupp

local notation "m" => mean ν
local notation "Φ" => Phi ν V
local notation "R" => Rf ν V

lemma Rf_nonneg (k : ℝ) : 0 ≤ R k :=
  intervalIntegral.integral_nonneg zero_le_one fun q hq => Qp_nonneg hq.1

lemma Rf_anti {k k' : ℝ} (hk : 0 ≤ k) (h : k ≤ k') : R k' ≤ R k := by
  refine intervalIntegral.integral_mono_on zero_le_one
    (Qp_int hsupp (hk.trans h) (by simp) (by simp)) (Qp_int hsupp hk (by simp) (by simp))
    fun q hq => ?_
  exact div_le_div_of_nonneg_right (max_le_max (by linarith) le_rfl) hq.1

lemma Rf_zero_le : R 0 ≤ m := by
  have h := intervalIntegral.integral_mono_on zero_le_one
    (Qp_int hsupp le_rfl (by simp) (by simp)) (intervalIntegrable_const (c := m))
    fun q hq => Qp_le hsupp le_rfl hq
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at h
  exact h

lemma Rf_of_mean_le {k : ℝ} (h : m ≤ k) : R k = 0 := by
  have : ∀ q ∈ uIcc (0:ℝ) 1, Qp ν V k q = 0 := by
    intro q hq
    rw [Set.uIcc_of_le zero_le_one] at hq
    have h1 := Phi_le_mul_mean hsupp hq
    have h2 := mul_le_of_le_one_left (mean_nonneg (ν := ν) hsupp) hq.2
    rw [Qp, max_eq_right (by linarith), zero_div]
  rw [Rf, intervalIntegral.integral_congr this, intervalIntegral.integral_zero]

lemma Rf_convex : ConvexOn ℝ (Ici 0) R := by
  refine ⟨convex_Ici 0, fun k hk k' hk' a b ha hb hab => ?_⟩
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have hk0 : 0 ≤ a • k + b • k' := convex_Ici 0 hk hk' ha hb hab
  simp only [Rf, smul_eq_mul]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((Qp_int hsupp hk h01 h11).const_mul _)
      ((Qp_int hsupp hk' h01 h11).const_mul _)]
  refine intervalIntegral.integral_mono_on zero_le_one (Qp_int hsupp hk0 h01 h11)
    (((Qp_int hsupp hk h01 h11).const_mul _).add ((Qp_int hsupp hk' h01 h11).const_mul _))
    fun q hq => ?_
  unfold Qp
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hq.1
  refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
    (mul_nonneg hb (le_max_right _ _)))
  have e : a * Φ q + b * Φ q = Φ q := by rw [← add_mul, hab, one_mul]
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (Φ q - k) 0) ha
  have h2 := mul_le_mul_of_nonneg_left (le_max_left (Φ q - k') 0) hb
  linarith

lemma int_inv {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) : ∫ q in a..1, q⁻¹ = -Real.log a := by
  rw [integral_inv_of_pos ha one_pos, one_div, Real.log_inv]

lemma inv_int {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun q : ℝ => q⁻¹) volume a b := by
  refine intervalIntegral.intervalIntegrable_inv (fun q hq => ?_) continuousOn_id
  rw [Set.uIcc_of_le hab] at hq
  exact (ha.trans_le hq.1).ne'

/-- Lipschitz bound on `[k1, ∞)`. -/
lemma Rf_lip {k1 k k' : ℝ} (hk1 : 0 < k1) (h1 : k1 ≤ m) (h : k1 ≤ k) (h' : k1 ≤ k') :
    |R k - R k'| ≤ (-Real.log (k1 / m)) * |k - k'| := by
  have hm : 0 < m := hk1.trans_le h1
  set a := k1 / m with ha
  have ha0 : 0 < a := div_pos hk1 hm
  have ha1 : a ≤ 1 := (div_le_one hm).2 h1
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have haI : a ∈ Icc (0:ℝ) 1 := ⟨ha0.le, ha1⟩
  have hk0 : 0 ≤ k := hk1.le.trans h
  have hk0' : 0 ≤ k' := hk1.le.trans h'
  have hz : ∀ x, k1 ≤ x → ∫ q in (0:ℝ)..a, Qp ν V x q = 0 := by
    intro x hx
    have : ∀ q ∈ uIcc (0:ℝ) a, Qp ν V x q = 0 := by
      intro q hq
      rw [Set.uIcc_of_le ha0.le] at hq
      have h2 := Phi_le_mul_mean hsupp ⟨hq.1, hq.2.trans ha1⟩
      have h3 := mul_le_mul_of_nonneg_right hq.2 hm.le
      rw [ha, div_mul_cancel₀ _ hm.ne'] at h3
      rw [Qp, max_eq_right (by linarith), zero_div]
    rw [intervalIntegral.integral_congr this, intervalIntegral.integral_zero]
  have hsplit : ∀ x, k1 ≤ x → R x = ∫ q in a..1, Qp ν V x q := by
    intro x hx
    have hx0 : 0 ≤ x := hk1.le.trans hx
    rw [Rf, ← intervalIntegral.integral_add_adjacent_intervals
      (Qp_int hsupp hx0 h01 haI) (Qp_int hsupp hx0 haI h11), hz x hx, zero_add]
  rw [hsplit k h, hsplit k' h', ← intervalIntegral.integral_sub (Qp_int hsupp hk0 haI h11)
    (Qp_int hsupp hk0' haI h11), ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun q => q⁻¹ * |k - k'|) ha1
    (ae_of_all _ fun q hq => ?_) ((inv_int hsupp ha0 ha1).mul_const _)).trans (le_of_eq ?_)
  · have hq0 : 0 < q := ha0.trans hq.1
    rw [Real.norm_eq_abs, Qp, Qp, ← sub_div, abs_div, abs_of_pos hq0, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hq0.le)
    refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
    rw [abs_sub_comm k k']; congr 1; ring
  · rw [intervalIntegral.integral_mul_const, int_inv hsupp ha0 ha1]

/-- A lower point with positive slack below every positive level. -/
lemma slack_point {M n K : ℝ} (hn : 0 < n) (hm : 0 < m) (hmM : m ≤ M) (hK : 0 < K) :
    ∃ k1, 0 < k1 ∧ k1 < K ∧ 0 < M - n * k1 - R k1 := by
  have hV := V_nonneg hsupp
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  obtain ⟨j, hj1, hj2⟩ : ∃ j : ℝ, n + 1 ≤ j ∧ Real.exp (-j) * m < K := by
    have h : Tendsto (fun j : ℝ => Real.exp (-j) * m) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const m
    obtain ⟨j, hj⟩ := ((h.eventually_lt_const hK).and (eventually_ge_atTop (n+1))).exists
    exact ⟨j, hj.2, hj.1⟩
  set a := Real.exp (-j) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have haI : a ∈ Icc (0:ℝ) 1 := ⟨ha0.le, ha1⟩
  have hR0 := Rf_zero_le hsupp
  rcases lt_or_ge 0 (Φ a) with hpos | hzero
  · set k1 := Φ a with hk1
    refine ⟨k1, hpos, (Phi_le_mul_mean hsupp haI).trans_lt hj2, ?_⟩
    have hR : R k1 ≤ R 0 - j * k1 := by
      have e1 : R k1 = (∫ q in (0:ℝ)..a, Qp ν V k1 q) + ∫ q in a..1, Qp ν V k1 q :=
        (intervalIntegral.integral_add_adjacent_intervals (Qp_int hsupp hpos.le h01 haI)
          (Qp_int hsupp hpos.le haI h11)).symm
      have e0 : R 0 = (∫ q in (0:ℝ)..a, Qp ν V 0 q) + ∫ q in a..1, Qp ν V 0 q :=
        (intervalIntegral.integral_add_adjacent_intervals (Qp_int hsupp le_rfl h01 haI)
          (Qp_int hsupp le_rfl haI h11)).symm
      have l1 : ∫ q in (0:ℝ)..a, Qp ν V k1 q ≤ ∫ q in (0:ℝ)..a, Qp ν V 0 q :=
        intervalIntegral.integral_mono_on ha0.le (Qp_int hsupp hpos.le h01 haI)
          (Qp_int hsupp le_rfl h01 haI) fun q hq =>
            div_le_div_of_nonneg_right (max_le_max (by linarith) le_rfl) hq.1
      have l2 : ∫ q in a..1, Qp ν V k1 q = (∫ q in a..1, Qp ν V 0 q) - ∫ q in a..1, k1 * q⁻¹ := by
        rw [← intervalIntegral.integral_sub (Qp_int hsupp le_rfl haI h11)
          ((inv_int hsupp ha0 ha1).const_mul _)]
        refine intervalIntegral.integral_congr fun q hq => ?_
        rw [Set.uIcc_of_le ha1] at hq
        have h2 : k1 ≤ Φ q := Phi_mono hV hq.1
        simp only [Qp]
        rw [max_eq_left (by linarith), max_eq_left (by linarith), sub_zero, sub_div,
          div_eq_mul_inv k1]
      rw [intervalIntegral.integral_const_mul, int_inv hsupp ha0 ha1, ha, Real.log_exp,
        neg_neg] at l2
      rw [e1, e0]; linarith
    have := mul_le_mul_of_nonneg_right hj1 hpos.le
    linarith
  · have hΦ : Φ a = 0 := le_antisymm hzero (by simpa using Phi_mono (ν := ν) hV ha0.le)
    have h1 : R 0 ≤ (1 - a) * m := by
      have hz : ∫ q in (0:ℝ)..a, Qp ν V 0 q = 0 := by
        have : ∀ q ∈ uIcc (0:ℝ) a, Qp ν V 0 q = 0 := by
          intro q hq
          rw [Set.uIcc_of_le ha0.le] at hq
          have h2 : Φ q ≤ 0 := hΦ ▸ Phi_mono hV hq.2
          rw [Qp, max_eq_right (by linarith), zero_div]
        rw [intervalIntegral.integral_congr this, intervalIntegral.integral_zero]
      have h2 := intervalIntegral.integral_mono_on ha1 (Qp_int hsupp le_rfl haI h11)
        (intervalIntegrable_const (c := m)) fun q hq =>
          Qp_le hsupp le_rfl ⟨ha0.le.trans hq.1, hq.2⟩
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2
      rw [Rf, ← intervalIntegral.integral_add_adjacent_intervals (Qp_int hsupp le_rfl h01 haI)
        (Qp_int hsupp le_rfl haI h11), hz, zero_add]
      exact h2
    have h2 : 0 < M - R 0 := by
      have := mul_pos ha0 hm
      nlinarith
    set k1 := min (K / 2) ((M - R 0) / (2 * n)) with hk1
    have hk0 : 0 < k1 := lt_min (by linarith) (div_pos h2 (by linarith))
    refine ⟨k1, hk0, lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
    have h3 := Rf_anti hsupp le_rfl hk0.le
    have h4 : n * k1 ≤ (M - R 0) / 2 := by
      have := mul_le_mul_of_nonneg_left (min_le_right (K/2) ((M - R 0) / (2 * n))) hn.le
      rw [← hk1] at this
      refine this.trans (le_of_eq ?_)
      field_simp
    linarith

/-- Existence of a positive root. -/
lemma root_exists {M n : ℝ} (hn : 0 < n) (hm : 0 < m) (hmM : m ≤ M) (hMn : M ≤ n * m) :
    ∃ K, 0 < K ∧ M - n * K = R K := by
  obtain ⟨k1, hk0, -, hg⟩ := slack_point hsupp hn hm hmM one_pos
  have hk1m : k1 < m := by
    by_contra h
    rw [Rf_of_mean_le hsupp (not_lt.1 h), sub_zero] at hg
    have := mul_le_mul_of_nonneg_left (not_lt.1 h) hn.le
    linarith
  have hc : ContinuousOn (fun k => M - n * k - R k) (Icc k1 m) := by
    refine (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).sub ?_
    have : LipschitzOnWith (-Real.log (k1 / m)).toNNReal R (Icc k1 m) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [Real.dist_eq, Real.dist_eq]
      refine (Rf_lip hsupp hk0 hk1m.le hx.1 hy.1).trans ?_
      exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _)
    exact this.continuousOn
  have hgm : M - n * m - R m ≤ 0 := by
    rw [Rf_of_mean_le hsupp le_rfl]; linarith
  obtain ⟨K, hK, he⟩ := intermediate_value_Icc' hk1m.le hc ⟨hgm, hg.le⟩
  exact ⟨K, hk0.trans_le hK.1, sub_eq_zero.1 he⟩

/-- Positive slack just below a positive root. -/
lemma slack_near {M n K : ℝ} (hn : 0 < n) (hm : 0 < m) (hmM : m ≤ M) (hK : 0 < K)
    (hroot : M - n * K = R K) :
    ∃ k1, 0 < k1 ∧ k1 < K ∧ ∀ k, k1 ≤ k → k < K → 0 < M - n * k - R k := by
  obtain ⟨k1, hk0, hkK, hg⟩ := slack_point hsupp hn hm hmM hK
  refine ⟨k1, hk0, hkK, fun k h1 h2 => ?_⟩
  set t := (K - k) / (K - k1) with ht
  have hd : 0 < K - k1 := by linarith
  have ht0 : 0 < t := div_pos (by linarith) hd
  have ht1 : t ≤ 1 := (div_le_one hd).2 (by linarith)
  have hk : t • k1 + (1 - t) • K = k := by
    have : t * (K - k1) = K - k := div_mul_cancel₀ _ hd.ne'
    simp only [smul_eq_mul]
    linear_combination -this
  have h := (Rf_convex hsupp).2 (mem_Ici.2 hk0.le) (mem_Ici.2 hK.le) ht0.le
    (sub_nonneg.2 ht1) (by ring)
  rw [hk] at h
  simp only [smul_eq_mul] at h hk
  have := mul_pos ht0 hg
  nlinarith

end Revenue

/-! ## The price function above the threshold -/

section Price

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {V : ℝ} (hsupp : ∀ᵐ z ∂ν, z ∈ Icc 0 V)
include hsupp

local notation "m" => mean ν
local notation "Φ" => Phi ν V
local notation "x" => qf ν V

/-- The threshold `q0 = sup {q : Phi q <= k}`. -/
lemma threshold {k : ℝ} (hk : 0 < k) (hkm : k < m) :
    ∃ q0, 0 < q0 ∧ q0 < 1 ∧ Φ q0 = k ∧ (∀ q ≤ q0, Φ q ≤ k) ∧ (∀ q, q0 < q → k < Φ q) := by
  have hV := V_nonneg hsupp
  set S := {q | q ∈ Icc (0:ℝ) 1 ∧ Φ q ≤ k} with hS
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_le (Phi_cont hV) continuous_const)
  have hbdd : BddAbove S := ⟨1, fun q hq => hq.1.2⟩
  have h0 : (0:ℝ) ∈ S := ⟨by simp, by simpa using hk.le⟩
  set q0 := sSup S with hq0
  have hmem : q0 ∈ S := hSc.csSup_mem ⟨0, h0⟩ hbdd
  have h1 : Φ 1 = m := Phi_one hsupp
  have hq1 : q0 < 1 := lt_of_le_of_ne hmem.1.2 fun h => by
    have h2 := hmem.2
    rw [h, h1] at h2
    linarith
  have hgt : ∀ q, q0 < q → k < Φ q := by
    intro q hq
    rcases le_or_gt q 1 with h | h
    · by_contra hc
      exact absurd (le_csSup hbdd ⟨⟨hmem.1.1.trans hq.le, h⟩, not_lt.1 hc⟩) (not_le.2 hq)
    · exact hkm.trans_le (h1 ▸ Phi_mono hV h.le)
  have heq : Φ q0 = k := by
    refine le_antisymm hmem.2 ?_
    exact ge_of_tendsto ((Phi_cont hV).continuousWithinAt (s := Ioi q0))
      (eventually_nhdsWithin_of_forall fun q hq => (hgt q hq).le)
  refine ⟨q0, lt_of_le_of_ne hmem.1.1 fun h => ?_, hq1, heq, fun q hq => heq ▸ Phi_mono hV hq, hgt⟩
  rw [← h, Phi_zero] at heq
  linarith

variable {k q0 : ℝ} (hk : 0 < k) (h0 : 0 < q0) (heq : Phi ν V q0 = k) (hle : ∀ q ≤ q0, Phi ν V q ≤ k)
  (hgt : ∀ q, q0 < q → k < Phi ν V q)
include hk h0 heq hle hgt

lemma Qp_above {q : ℝ} (hq : q0 ≤ q) : Qp ν V k q = (Φ q - k) / q := by
  have : k ≤ Φ q := heq ▸ Phi_mono (V_nonneg hsupp) hq
  rw [Qp, max_eq_left (by linarith)]

lemma Qp_below {q : ℝ} (hq : q ≤ q0) : Qp ν V k q = 0 := by
  have := hle q hq
  rw [Qp, max_eq_right (by linarith), zero_div]

lemma Qp_cont : ContinuousOn (Qp ν V k) (Ici q0) :=
  ((((Phi_cont (V_nonneg hsupp)).sub continuous_const).max continuous_const).continuousOn).div
    continuousOn_id fun q hq => (h0.trans_le hq).ne'

/-- `Q' = (x - Q)/q`, in integrated form. -/
lemma Qp_ftc {s t : ℝ} (hs : q0 ≤ s) (hst : s ≤ t) :
    Qp ν V k t - Qp ν V k s = ∫ u in s..t, (x u - Qp ν V k u) / u ∧
      IntervalIntegrable (fun u => (x u - Qp ν V k u) / u) volume s t := by
  have hV := V_nonneg hsupp
  have hs0 : 0 < s := h0.trans_le hs
  have hint : IntervalIntegrable (fun u => (x u - Qp ν V k u) / u) volume s t := by
    have h1 : IntervalIntegrable (fun u => x u - Qp ν V k u) volume s t :=
      (qf_int hV s t).sub (ContinuousOn.intervalIntegrable
        ((Qp_cont hsupp hk h0 heq hle hgt).mono fun u hu => by
          rw [Set.uIcc_of_le hst] at hu
          exact hs.trans hu.1))
    have h2 := h1.mul_continuousOn (g := fun u : ℝ => u⁻¹) (continuousOn_inv₀.mono fun u hu => by
      rw [Set.uIcc_of_le hst] at hu
      exact (hs0.trans_le hu.1).ne')
    simpa only [div_eq_mul_inv] using h2
  refine ⟨?_, hint⟩
  rw [intervalIntegral.integral_of_le hst]
  have hcount : {u | ¬ ContinuousAt x u}.Countable := (qf_mono hV).countable_not_continuousAt
  have h := integral_eq_of_hasDerivAt_off_countable_of_le (Qp ν V k)
    (fun u => (x u - Qp ν V k u) / u) hst hcount
    ((Qp_cont hsupp hk h0 heq hle hgt).mono fun u hu => hs.trans hu.1) (fun u hu => ?_) hint
  · rw [← intervalIntegral.integral_of_le hst, h]
  have hu0 : 0 < u := hs0.trans hu.1.1
  have hc : ContinuousAt x u := by
    by_contra h
    exact hu.2 h
  have hΦ : HasDerivAt Φ (x u) u :=
    intervalIntegral.integral_hasDerivAt_right (qf_int hV 0 u)
      (qf_mono hV).measurable.stronglyMeasurable.stronglyMeasurableAtFilter hc
  have h1 := (hΦ.sub_const k).div (hasDerivAt_id u) hu0.ne'
  have h2 : HasDerivAt (Qp ν V k) ((x u * id u - (Φ u - k) * 1) / id u ^ 2) u := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (lt_of_le_of_lt hs hu.1.1)] with w hw
    exact Qp_above hsupp hk h0 heq hle hgt (le_of_lt hw)
  have e : (x u - Qp ν V k u) / u = (x u * id u - (Φ u - k) * 1) / id u ^ 2 := by
    rw [Qp_above hsupp hk h0 heq hle hgt (hs.trans hu.1.1.le)]
    simp only [id]
    field_simp
  exact e ▸ h2

/-- The price rises at rate at least `k`. -/
lemma Qp_growth {s t : ℝ} (hs : q0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    k * (t - s) ≤ Qp ν V k t - Qp ν V k s := by
  have hV := V_nonneg hsupp
  obtain ⟨h1, h2⟩ := Qp_ftc hsupp hk h0 heq hle hgt hs hst
  rw [h1]
  have h := intervalIntegral.integral_mono_on hst (intervalIntegrable_const (c := k)) h2
    fun u hu => by
      have hu0 : 0 < u := h0.trans_le (hs.trans hu.1)
      rw [le_div_iff₀ hu0, Qp_above hsupp hk h0 heq hle hgt (hs.trans hu.1)]
      have h3 := Phi_le_mul_qf (ν := ν) hV hu0.le
      have h4 : (Φ u - k) / u ≤ x u - k / u := by
        rw [sub_div]
        have : Φ u / u ≤ x u := by rw [div_le_iff₀ hu0, mul_comm]; exact h3
        linarith
      have h5 : k * u ≤ k := mul_le_of_le_one_right hk.le (hu.2.trans ht)
      have h6 : k ≤ k / u := by rw [le_div_iff₀ hu0]; exact h5
      linarith
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h
  exact h

lemma Qp_strict : StrictMonoOn (Qp ν V k) (Icc q0 1) := fun s hs t ht h => by
  have := Qp_growth hsupp hk h0 heq hle hgt hs.1 h.le ht.2
  have := mul_pos hk (sub_pos.2 h)
  linarith

lemma Qp_mono : MonotoneOn (Qp ν V k) (Icc 0 1) := by
  intro s hs t ht h
  rcases le_or_gt s q0 with h1 | h1
  · rw [Qp_below hsupp hk h0 heq hle hgt h1]
    exact Qp_nonneg ht.1
  · exact (Qp_strict hsupp hk h0 heq hle hgt).monotoneOn ⟨h1.le, hs.2⟩ ⟨h1.le.trans h, ht.2⟩ h

end Price
end B59

namespace B59

/-! ## Priors -/

section Prior

variable {N : ℕ} [NeZero N] {V : ℝ} {π : Measure (Fin N → ℝ)}

/-- The law of the average value. -/
def avgLaw (π : Measure (Fin N → ℝ)) : Measure ℝ := π.map avg

/-- The revenue function `R` of the law of the average value. -/
def Ry (V : ℝ) (π : Measure (Fin N → ℝ)) (k : ℝ) : ℝ := Rf (avgLaw π) V k

/-- Values in `[0,V]`. -/
def Supported (V : ℝ) (π : Measure (Fin N → ℝ)) : Prop := ∀ᵐ v ∂π, ∀ i, v i ∈ Icc 0 V

/-- Exchangeable prior. -/
def Exchangeable (π : Measure (Fin N → ℝ)) : Prop :=
  ∀ e : Equiv.Perm (Fin N), π.map (fun v => v ∘ e) = π

instance [IsProbabilityMeasure π] : IsProbabilityMeasure (avgLaw π) :=
  ⟨by rw [avgLaw, Measure.map_apply measurable_avg MeasurableSet.univ]; simp⟩

lemma avgLaw_supp (hv : Supported V π) : ∀ᵐ z ∂avgLaw π, z ∈ Icc 0 V := by
  unfold avgLaw
  refine (ae_map_iff measurable_avg.aemeasurable measurableSet_Icc).2 ?_
  filter_upwards [hv] with v h using avg_mem h

lemma mean_avgLaw : mean (avgLaw π) = ∫ v, avg v ∂π :=
  integral_map measurable_avg.aemeasurable aestronglyMeasurable_id

variable [IsProbabilityMeasure π] (hv : Supported V π)
include hv

lemma int_avg : Integrable (fun v => avg v) π := by
  refine Integrable.of_bound measurable_avg.aestronglyMeasurable V ?_
  filter_upwards [hv] with v h
  rw [Real.norm_eq_abs, abs_of_nonneg (avg_mem h).1]; exact (avg_mem h).2

lemma int_top : Integrable (fun v : Fin N → ℝ => top v) π := by
  refine Integrable.of_bound measurable_top.aestronglyMeasurable V ?_
  filter_upwards [hv] with v h
  rw [Real.norm_eq_abs, abs_of_nonneg (top_mem h).1]; exact (top_mem h).2

lemma mean_le_mN : mean (avgLaw π) ≤ mN π := by
  rw [mean_avgLaw]
  exact integral_mono (int_avg hv) (int_top hv) fun v => avg_le_top

lemma mN_le : mN π ≤ N * mean (avgLaw π) := by
  rw [mean_avgLaw, ← integral_const_mul]
  refine integral_mono_ae (int_top hv) ((int_avg hv).const_mul _) ?_
  filter_upwards [hv] with v h using top_le_mul_avg fun i => (h i).1

lemma mean_pos (h : 0 < mN π) : 0 < mean (avgLaw π) := by
  have h1 := mN_le hv
  have h2 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  by_contra hc
  have := mul_nonpos_of_nonneg_of_nonpos h2 (not_lt.1 hc)
  linarith

end Prior

/-! ## Lower bound: every prior, every equilibrium -/

section Lower

variable {N : ℕ} [NeZero N]

open Finset in
/-- The highest bid of the others. -/
def others (i : Fin N) (hN : 2 ≤ N) (a : Fin N → ℝ) : ℝ :=
  (univ.erase i).sup' (by
    have : 0 < (univ.erase i).card := by
      rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]; omega
    exact card_pos.1 this) a

variable (hN : 2 ≤ N)

lemma measurable_others (i : Fin N) : Measurable (others i hN) := by
  have : others i hN = (Finset.univ.erase i).sup' (by
      have : 0 < (Finset.univ.erase i).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        omega
      exact Finset.card_pos.1 this) (fun j (a : Fin N → ℝ) => a j) := by
    funext a
    rw [Finset.sup'_apply]
    rfl
  rw [this]
  exact Finset.measurable_sup' _ fun j _ => measurable_pi_apply j

lemma le_others {i j : Fin N} (h : j ≠ i) (a : Fin N → ℝ) : a j ≤ others i hN a :=
  Finset.le_sup' a (Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩)

lemma others_le_top (i : Fin N) (a : Fin N → ℝ) : others i hN a ≤ top a :=
  Finset.sup'_le _ _ fun j _ => le_top a j

lemma others_nonneg (i : Fin N) {a : Fin N → ℝ} (h : ∀ j, 0 ≤ a j) : 0 ≤ others i hN a := by
  obtain ⟨j, hj⟩ : ∃ j : Fin N, j ≠ i := by
    haveI : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
    exact exists_ne i
  exact (h j).trans (le_others hN hj a)

include hN in
/-- Payoff from a fixed bid `d` that no other highest bid equals. -/
lemma pay_dev (i : Fin N) (v a : Fin N → ℝ) (d : ℝ) (h : others i hN a ≠ d) :
    pay i v (Function.update a i d) = if others i hN a < d then v i - d else 0 := by
  have hi : Function.update a i d i = d := Function.update_self _ _ _
  have ho : ∀ j, j ≠ i → Function.update a i d j = a j := fun j hj =>
    Function.update_of_ne hj _ _
  unfold pay
  rw [hi]
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [if_pos h1]
    have hlt : ∀ j, j ≠ i → Function.update a i d j < d := fun j hj => by
      rw [ho j hj]; exact (le_others hN hj a).trans_lt h1
    have htop : top (Function.update a i d) = d := by
      refine le_antisymm (top_le fun j => ?_) (by
        have := le_top (Function.update a i d) i
        rwa [hi] at this)
      rcases eq_or_ne j i with rfl | hj
      · rw [hi]
      · exact (hlt j hj).le
    have hf : (Finset.univ.filter fun j => Function.update a i d j = d) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hj => ?_, fun hj => hj ▸ hi⟩
      by_contra hc
      exact (hlt j hc).ne hj
    rw [share, hi, htop, if_pos rfl, hf, Finset.card_singleton, Nat.cast_one, inv_one, one_mul]
  · rw [if_neg (not_lt.2 h1.le)]
    have h2 : d < top (Function.update a i d) := by
      obtain ⟨j, hj, he⟩ : ∃ j, j ≠ i ∧ d < a j := by
        rw [others, Finset.lt_sup'_iff] at h1
        obtain ⟨j, hj, he⟩ := h1
        exact ⟨j, (Finset.mem_erase.1 hj).1, he⟩
      exact lt_of_lt_of_le (by rw [ho j hj]; exact he) (le_top _ j)
    rw [share, hi, if_neg h2.ne, zero_mul]

variable {V : ℝ} {π : Measure (Fin N → ℝ)} [IsProbabilityMeasure π]

include hN in
/-- **Lower bound.** For every prior (no exchangeability) every equilibrium earns at least `R(K)`. -/
theorem lower_bound (hv : Supported V π) {σ} (hσ : IsBCCE V π σ) {K : ℝ} (hK : 0 < K)
    (hroot : mN π - N * K = Ry V π K) : Ry V π K ≤ revenue σ := by
  haveI := hσ.prob
  set ν := avgLaw π with hνd
  have hsupp : ∀ᵐ z ∂ν, z ∈ Icc 0 V := avgLaw_supp hv
  have hV : 0 ≤ V := V_nonneg hsupp
  have hzv : ∀ᵐ z ∂σ, ∀ i, z.1 i ∈ Icc 0 V := by
    have h : ∀ᵐ v ∂σ.map Prod.fst, ∀ i, v i ∈ Icc 0 V := by rw [hσ.values]; exact hv
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hrev0 : 0 ≤ revenue σ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hσ.bids] with z hz using (top_mem hz).1
  set m := mean ν with hmd
  have hRdef : Ry V π K = Rf ν V K := rfl
  rcases le_or_gt m K with hKm | hKm
  · rw [hRdef, Rf_of_mean_le hsupp hKm]; exact hrev0
  obtain ⟨q0, h0, h1, heq, hle, hgt⟩ := threshold hsupp hK hKm
  set Q := Qp ν V K with hQd
  set R := Rf ν V K with hRd
  set L := -Real.log q0 with hLd
  have hm0 : 0 < m := hK.trans hKm
  have hNr : (0:ℝ) < N := Nat.cast_pos.2 (by omega)
  have hL0 : 0 ≤ L := neg_nonneg.2 (Real.log_nonpos h0.le h1.le)
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have hq0I : q0 ∈ Icc (0:ℝ) 1 := ⟨h0.le, h1.le⟩
  have hinv : IntervalIntegrable (fun q : ℝ => q⁻¹) volume q0 1 := inv_int hsupp h0 h1.le
  have hintinv : ∫ q in q0..1, q⁻¹ = L := int_inv hsupp h0 h1.le
  have hQab : ∀ q, q0 ≤ q → Q q = (Phi ν V q - K) / q := fun q hq =>
    Qp_above hsupp hK h0 heq hle hgt hq
  have hQbel : ∀ q ≤ q0, Q q = 0 := fun q hq => Qp_below hsupp hK h0 heq hle hgt hq
  have hQstr : StrictMonoOn Q (Icc q0 1) := Qp_strict hsupp hK h0 heq hle hgt
  have hQmono : MonotoneOn Q (Icc 0 1) := Qp_mono hsupp hK h0 heq hle hgt
  have hQmeas : Measurable Q := Qp_meas hV K
  have hQ0 : ∀ q ∈ Icc (0:ℝ) 1, 0 ≤ Q q := fun q hq => Qp_nonneg hq.1
  have hQm : ∀ q ∈ Icc (0:ℝ) 1, Q q ≤ m := fun q hq => Qp_le hsupp hK.le hq
  have hmV : m ≤ V := mean_le_V hsupp
  have hIocI : ∀ q ∈ Ioc q0 1, q ∈ Icc (0:ℝ) 1 := fun q hq => ⟨h0.le.trans hq.1.le, hq.2⟩
  have hR0 : R = ∫ q in (0:ℝ)..1, Q q := rfl
  -- `L < N`
  have hLN : L < N := by
    have h2 : R = ∫ q in q0..1, Q q := by
      have hz : ∫ q in (0:ℝ)..q0, Q q = 0 := by
        have : ∀ q ∈ uIcc (0:ℝ) q0, Q q = 0 := fun q hq => by
          rw [Set.uIcc_of_le h0.le] at hq; exact hQbel q hq.2
        rw [intervalIntegral.integral_congr this, intervalIntegral.integral_zero]
      rw [hR0, ← intervalIntegral.integral_add_adjacent_intervals
        (Qp_int hsupp hK.le h01 hq0I) (Qp_int hsupp hK.le hq0I h11), ← hQd, hz, zero_add]
    have h3 : R ≤ (1 - q0) * m - K * L := by
      have h4 := intervalIntegral.integral_mono_on h1.le (Qp_int hsupp hK.le hq0I h11)
        ((intervalIntegrable_const (c := m)).sub (hinv.const_mul K)) fun q hq => by
          have hq0' : 0 < q := h0.trans_le hq.1
          show Q q ≤ m - K * q⁻¹
          rw [hQab q hq.1, sub_div, div_eq_mul_inv K]
          have h5 := Phi_le_mul_mean hsupp (⟨hq0'.le, hq.2⟩ : q ∈ Icc (0:ℝ) 1)
          have h6 : Phi ν V q / q ≤ m := by rw [div_le_iff₀ hq0', mul_comm]; exact h5
          linarith
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hinv.const_mul K),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hintinv,
        smul_eq_mul, ← hQd, ← h2] at h4
      exact h4
    have h4 := mean_le_mN hv
    rw [← hνd, ← hmd] at h4
    rw [hRdef] at hroot
    have h5 : q0 * m + K * L ≤ K * N := by nlinarith
    have h6 := mul_pos h0 hm0
    exact lt_of_mul_lt_mul_left (by linarith) hK.le
  set c := L / N with hcd
  have hc0 : 0 ≤ c := div_nonneg hL0 hNr.le
  have hc1 : c < 1 := (div_lt_one hNr).2 hLN
  set lam := c / (1 - c) with hlam
  have hlam0 : 0 ≤ lam := div_nonneg hc0 (by linarith)
  have hlc : (1 + lam) * c = lam := by
    have : (1 - c) ≠ 0 := by linarith
    rw [hlam]; field_simp; ring
  set w : ℝ → ℝ := fun q => (1 + lam) / N * q⁻¹ with hwd
  have hw0 : ∀ q ∈ Ioc q0 1, 0 ≤ w q := fun q hq =>
    mul_nonneg (div_nonneg (by linarith) hNr.le) (inv_nonneg.2 (h0.le.trans hq.1.le))
  have hwint : IntervalIntegrable w volume q0 1 := hinv.const_mul _
  have hwmass : ∫ q in q0..1, w q = lam := by
    rw [hwd]
    simp only
    rw [intervalIntegral.integral_const_mul, hintinv, div_mul_eq_mul_div, mul_div_assoc, ← hcd,
      hlc]
  have hwmeas : Measurable w := measurable_const.mul measurable_inv
  have hwb : ∀ q ∈ Ioc q0 1, |w q| ≤ (1 + lam) / N * q0⁻¹ := by
    intro q hq
    rw [abs_of_nonneg (hw0 q hq)]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ h0 hq.1.le) (div_nonneg (by linarith) hNr.le)
  -- multiplier integrals
  set μq := volume.restrict (Ioc q0 1) with hμq
  haveI : IsFiniteMeasure μq := ⟨by rw [hμq, Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  set f : ℝ → ℝ → ℝ → ℝ := fun t u q => w q * (if t < Q q then u - Q q else 0) with hfd
  set F : ℝ → ℝ → ℝ := fun t u => ∫ q, f t u q ∂μq with hFd
  have hfm : ∀ {α : Type} [MeasurableSpace α] (t u q : α → ℝ), Measurable t → Measurable u →
      Measurable q → Measurable fun a => f (t a) (u a) (q a) := by
    intro α _ t u q ht hu hq
    refine (hwmeas.comp hq).mul (Measurable.ite ?_ (hu.sub (hQmeas.comp hq)) measurable_const)
    exact measurableSet_lt ht (hQmeas.comp hq)
  set Cf := (1 + lam) / N * q0⁻¹ * (V + V) with hCf
  have hfb : ∀ t u, u ∈ Icc 0 V → ∀ q ∈ Ioc q0 1, |f t u q| ≤ Cf := by
    intro t u hu q hq
    have hQq := hQ0 q (hIocI q hq)
    have hQV := (hQm q (hIocI q hq)).trans hmV
    rw [hfd]
    simp only [abs_mul]
    refine mul_le_mul (hwb q hq) ?_ (abs_nonneg _)
      (mul_nonneg (div_nonneg (by linarith) hNr.le) (inv_nonneg.2 h0.le))
    split
    · exact abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · rw [abs_zero]; linarith
  have hfi : ∀ t u, u ∈ Icc 0 V → Integrable (f t u) μq := by
    intro t u hu
    refine Integrable.of_bound (hfm (fun _ => t) (fun _ => u) id measurable_const
      measurable_const measurable_id).aestronglyMeasurable Cf ?_
    exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun q hq => hfb t u hu q hq)
  have hμqI : ∀ g : ℝ → ℝ, ∫ q, g q ∂μq = ∫ q in q0..1, g q := fun g => by
    rw [intervalIntegral.integral_of_le h1.le]
  -- the deviation inequalities
  set U : Fin N → ℝ := fun i => ∫ z, pay i z.1 z.2 ∂σ with hUd
  have hstep : ∀ i, ∫ z, F (others i hN z.2) (z.1 i) ∂σ ≤ lam * U i := by
    intro i
    set Mi : (Fin N → ℝ) × (Fin N → ℝ) → ℝ := fun z => others i hN z.2 with hMi
    have hMm : Measurable Mi := (measurable_others hN i).comp measurable_snd
    have hatoms : {q | q ∈ Ioc q0 1 ∧ 0 < σ {z | Mi z = Q q}}.Countable := by
      have hc := Measure.countable_meas_level_set_pos (μ := σ) hMm
      refine Set.MapsTo.countable_of_injOn (f := Q) (t := {t | 0 < σ {z | Mi z = t}})
        (fun q hq => hq.2) (fun a ha b hb h => ?_) hc
      exact hQstr.injOn ⟨ha.1.1.le, ha.1.2⟩ ⟨hb.1.1.le, hb.1.2⟩ h
    have hae : ∀ᵐ q ∂μq, ∫ z, f (Mi z) (z.1 i) q ∂σ ≤ w q * U i := by
      have hn : ∀ᵐ q ∂μq, q ∉ {q | q ∈ Ioc q0 1 ∧ 0 < σ {z | Mi z = Q q}} :=
        ae_restrict_of_ae (hatoms.ae_notMem volume)
      filter_upwards [hn, ae_restrict_mem measurableSet_Ioc] with q hq hqI
      have h2 : σ {z | Mi z = Q q} = 0 := by
        by_contra h
        exact hq ⟨hqI, pos_iff_ne_zero.2 h⟩
      have h3 : ∀ᵐ z ∂σ, Mi z ≠ Q q := by
        rw [ae_iff]; simpa using h2
      have hd : Q q ∈ Icc 0 V := ⟨hQ0 q (hIocI q hqI), (hQm q (hIocI q hqI)).trans hmV⟩
      have h4 := hσ.obey i (Q q) hd
      have h5 : ∫ z, f (Mi z) (z.1 i) q ∂σ
          = w q * ∫ z, pay i z.1 (Function.update z.2 i (Q q)) ∂σ := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [h3] with z hz
        rw [pay_dev hN i z.1 z.2 (Q q) hz]
      rw [h5]
      exact mul_le_mul_of_nonneg_left h4 (hw0 q hqI)
    have hprod : Integrable (fun p : ℝ × ((Fin N → ℝ) × (Fin N → ℝ)) =>
        f (Mi p.2) (p.2.1 i) p.1) (μq.prod σ) := by
      have hmeas : Measurable fun p : ℝ × ((Fin N → ℝ) × (Fin N → ℝ)) =>
          f (Mi p.2) (p.2.1 i) p.1 :=
        hfm (fun p : ℝ × ((Fin N → ℝ) × (Fin N → ℝ)) => Mi p.2) (fun p => p.2.1 i)
          (fun p => p.1) (hMm.comp measurable_snd)
          ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)) measurable_fst
      refine Integrable.of_bound hmeas.aestronglyMeasurable Cf ?_
      have a1 : ∀ᵐ p ∂μq.prod σ, p.1 ∈ Ioc q0 1 :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
      have a2 : ∀ᵐ p ∂μq.prod σ, ∀ j, p.2.1 j ∈ Icc 0 V :=
        Measure.quasiMeasurePreserving_snd.ae hzv
      filter_upwards [a1, a2] with p hp1 hp2
      exact hfb _ _ (hp2 i) _ hp1
    have hswap := integral_integral_swap (f := fun q z => f (Mi z) (z.1 i) q) hprod
    show ∫ z, ∫ q, f (Mi z) (z.1 i) q ∂μq ∂σ ≤ lam * U i
    rw [← hswap]
    have h6 := integral_mono_ae hprod.integral_prod_left
      ((show Integrable w μq from hwint.1).mul_const (U i)) hae
    rwa [integral_mul_const, hμqI w, hwmass] at h6
  -- the pointwise inequality
  set Gs : ℝ → ℝ → ℝ := fun y s => (1 + lam) * (Q s + ∫ q in s..1, (y - Q q) / q) with hGs
  set h : ℝ → ℝ := fun y => ⨅ s : Icc q0 (1:ℝ), Gs y s with hhd
  have hQqint : ∀ s ∈ Icc q0 (1:ℝ), ∀ y : ℝ,
      IntervalIntegrable (fun q => (y - Q q) / q) volume s 1 := by
    intro s hs y
    have hs0 : 0 < s := h0.trans_le hs.1
    have a1 : IntervalIntegrable (fun q => y * q⁻¹) volume s 1 :=
      (inv_int hsupp hs0 hs.2).const_mul y
    have a2 : IntervalIntegrable (fun q => Q q * q⁻¹) volume s 1 :=
      (Qp_int hsupp hK.le ⟨hs0.le, hs.2⟩ h11).mul_continuousOn
        (continuousOn_inv₀.mono fun u hu => by
          rw [Set.uIcc_of_le hs.2] at hu
          exact (hs0.trans_le hu.1).ne')
    refine (a1.sub a2).congr (fun q _ => ?_)
    show y * q⁻¹ - Q q * q⁻¹ = (y - Q q) / q
    rw [div_eq_mul_inv, sub_mul]
  have hGdiff : ∀ y, ∀ s ∈ Icc q0 (1:ℝ), ∀ t ∈ Icc q0 (1:ℝ), s ≤ t →
      Gs y t - Gs y s = (1 + lam) * ∫ u in s..t, (qf ν V u - y) / u ∧
        IntervalIntegrable (fun u => (qf ν V u - y) / u) volume s t := by
    intro y s hs t ht hst
    have hs0 : 0 < s := h0.trans_le hs.1
    obtain ⟨e1, i1⟩ := Qp_ftc hsupp hK h0 heq hle hgt hs.1 hst
    rw [← hQd] at e1 i1
    have i2 : IntervalIntegrable (fun q => (y - Q q) / q) volume s t :=
      (hQqint s hs y).mono_set (by
        rw [Set.uIcc_of_le hst, Set.uIcc_of_le hs.2]
        exact Icc_subset_Icc le_rfl ht.2)
    have e2 := intervalIntegral.integral_add_adjacent_intervals i2 (hQqint t ht y)
    have e3 : ∫ u in s..t, (qf ν V u - y) / u
        = (∫ u in s..t, (qf ν V u - Q u) / u) - ∫ u in s..t, (y - Q u) / u := by
      rw [← intervalIntegral.integral_sub i1 i2]
      exact intervalIntegral.integral_congr fun u _ => by ring
    refine ⟨?_, (i1.sub i2).congr fun u _ => ?_⟩
    · rw [e3, hGs]
      simp only
      rw [← e1, ← e2]; ring
    · show (qf ν V u - Q u) / u - (y - Q u) / u = (qf ν V u - y) / u
      ring
  have hGlip : ∀ s ∈ Icc q0 (1:ℝ), ∀ y y' : ℝ, Gs y s ≤ Gs y' s + (1 + lam) * L * |y - y'| := by
    intro s hs y y'
    have hs0 : 0 < s := h0.trans_le hs.1
    have e : (∫ q in s..1, (y - Q q) / q) - (∫ q in s..1, (y' - Q q) / q)
        = (y - y') * -Real.log s := by
      rw [← intervalIntegral.integral_sub (hQqint s hs y) (hQqint s hs y'),
        ← int_inv hsupp hs0 hs.2, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ => by ring
    have h2 : -Real.log s ≤ L := neg_le_neg (Real.log_le_log h0 hs.1)
    have h3 : 0 ≤ -Real.log s := neg_nonneg.2 (Real.log_nonpos hs0.le hs.2)
    have h4 : (y - y') * -Real.log s ≤ |y - y'| * L :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) h3).trans
        (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    have h5 := mul_le_mul_of_nonneg_left (e.trans_le h4) (by linarith : (0:ℝ) ≤ 1 + lam)
    rw [hGs]
    simp only
    linear_combination h5
  haveI : Nonempty (Icc q0 (1:ℝ)) := ⟨⟨1, h1.le, le_rfl⟩⟩
  have hGbdd : ∀ y, BddBelow (range fun s : Icc q0 (1:ℝ) => Gs y s) := by
    intro y
    refine ⟨-((1 + lam) * ((|y| + m) * L)), ?_⟩
    rintro _ ⟨⟨s, hs⟩, rfl⟩
    have hs0 : 0 < s := h0.trans_le hs.1
    have h2 : -((|y| + m) * L) ≤ ∫ q in s..1, (y - Q q) / q := by
      have h3 : ∫ q in s..1, -(|y| + m) * q⁻¹ ≤ ∫ q in s..1, (y - Q q) / q := by
        refine intervalIntegral.integral_mono_on hs.2 ((inv_int hsupp hs0 hs.2).const_mul _)
          (hQqint s hs y) fun q hq => ?_
        have hq0' : 0 < q := hs0.trans_le hq.1
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hq0'.le)
        have := hQm q ⟨hq0'.le, hq.2⟩
        have := neg_abs_le y
        linarith
      rw [intervalIntegral.integral_const_mul, int_inv hsupp hs0 hs.2] at h3
      refine le_trans ?_ h3
      rw [neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log h0 hs.1))
        (add_nonneg (abs_nonneg _) hm0.le)
    show -((1 + lam) * ((|y| + m) * L)) ≤ (1 + lam) * (Q s + ∫ q in s..1, (y - Q q) / q)
    rw [← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have := hQ0 s ⟨hs0.le, hs.2⟩
    linarith
  have hhle : ∀ y, ∀ s ∈ Icc q0 (1:ℝ), h y ≤ Gs y s := fun y s hs => ciInf_le (hGbdd y) ⟨s, hs⟩
  have hhm : Measurable h := by
    have : LipschitzWith ((1 + lam) * L).toNNReal h := by
      refine LipschitzWith.of_le_add_mul _ fun y y' => ?_
      rw [Real.coe_toNNReal _ (mul_nonneg (by linarith) hL0), Real.dist_eq, ← sub_le_iff_le_add]
      refine le_ciInf fun s => ?_
      have := (hhle y s s.2).trans (hGlip s s.2 y y')
      linarith
    exact this.continuous.measurable
  have hpoint : ∀ v a : Fin N → ℝ, (∀ i, v i ∈ Icc 0 V) → (∀ i, a i ∈ Icc 0 V) →
      h (avg v) - lam * top v ≤ top a * (1 + lam) + (∑ i, F (others i hN a) (v i))
        - lam * ∑ i, share a i * v i := by
    intro v a hvv ha
    set p := top a with hp
    set y := avg v with hy
    set M := top v with hM
    have hp0 : 0 ≤ p := (top_mem ha).1
    have hsumF : ∀ t, ∑ i, F t (v i)
        = ∫ q, w q * (if t < Q q then N * (y - Q q) else 0) ∂μq := by
      intro t
      rw [hFd]
      simp only
      rw [← integral_finsetSum _ fun i _ => hfi t (v i) (hvv i)]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      simp only [hfd]
      rw [← Finset.mul_sum]
      congr 1
      split
      · have hN' : (N:ℝ) ≠ 0 := hNr.ne'
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hy, avg, mul_sub, mul_div_cancel₀ _ hN']
      · exact Finset.sum_const_zero
    set G : ℝ → ℝ := fun t => t * (1 + lam) + ∑ i, F t (v i) with hGd
    have hGQ : ∀ s ∈ Icc q0 (1:ℝ), G (Q s) = Gs y s := by
      intro s hs
      have hs0 : 0 < s := h0.trans_le hs.1
      have e : ∫ q, w q * (if Q s < Q q then N * (y - Q q) else 0) ∂μq
          = (1 + lam) * ∫ q in s..1, (y - Q q) / q := by
        rw [intervalIntegral.integral_of_le hs.2, ← integral_const_mul, hμq]
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (ae_of_all _ fun q => ?_)
        simp only [Set.indicator_apply, mem_Ioc]
        by_cases hq : q0 < q ∧ q ≤ 1
        · have hiff : Q s < Q q ↔ s < q := hQstr.lt_iff_lt hs ⟨hq.1.le, hq.2⟩
          by_cases hsq : s < q
          · simp only [hq, hsq, hiff.2 hsq, and_self, if_true, hwd]
            have := hNr.ne'
            field_simp
          · have h3 : ¬ Q s < Q q := fun h => hsq (hiff.1 h)
            simp [hq, hsq, h3]
        · have h3 : ¬ (s < q ∧ q ≤ 1) := fun h => hq ⟨hs.1.trans_lt h.1, h.2⟩
          simp only [hq, h3, if_false]
      rw [hGd]
      simp only
      rw [hsumF, e, hGs]
      ring
    have hGh : ∀ t, 0 ≤ t → h y ≤ G t := by
      intro t ht
      have h1I : (1:ℝ) ∈ Icc q0 (1:ℝ) := ⟨h1.le, le_rfl⟩
      rcases le_or_gt t (Q 1) with htq | htq
      · have hcont : ContinuousOn Q (Icc q0 1) :=
          (Qp_cont hsupp hK h0 heq hle hgt).mono fun u hu => hu.1
        have hmem : t ∈ Icc (Q q0) (Q 1) := ⟨by rw [hQbel q0 le_rfl]; exact ht, htq⟩
        obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc h1.le hcont hmem
        exact (hhle y s hs).trans (hGQ s hs).ge
      · have hz : ∑ i, F t (v i) = 0 := by
          rw [hsumF]
          refine integral_eq_zero_of_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
          have : Q q ≤ Q 1 := hQstr.monotoneOn ⟨hq.1.le, hq.2⟩ h1I hq.2
          simp [not_lt.2 (this.trans htq.le)]
        have h2 : G (Q 1) = Q 1 * (1 + lam) := by
          rw [hGQ 1 h1I, hGs]
          simp [mul_comm]
        have h3 := (hhle y 1 h1I).trans ((hGQ 1 h1I).ge.trans h2.le)
        rw [hGd]
        simp only [hz, add_zero]
        exact h3.trans (mul_le_mul_of_nonneg_right htq.le (by linarith))
    have hmaxer : ∀ j, a j = p →
        h y - lam * M ≤ p * (1 + lam) + (∑ i, F (others i hN a) (v i)) - lam * v j := by
      intro j hj
      set c0 := others j hN a with hc0d
      have hcp : c0 ≤ p := others_le_top hN j a
      have hoth : ∀ i, i ≠ j → others i hN a = p := fun i hi =>
        le_antisymm (others_le_top hN i a) (hj ▸ le_others hN hi.symm a)
      have hsplit : ∑ i, F (others i hN a) (v i)
          = (∑ i, F p (v i)) + (F c0 (v j) - F p (v j)) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
          ← Finset.sum_erase_add _ (fun i => F p (v i)) (Finset.mem_univ j),
          Finset.sum_congr rfl fun i hi => by rw [hoth i (Finset.mem_erase.1 hi).1]]
        ring
      have hM0 : 0 ≤ M := (top_mem hvv).1
      have hvj : v j ≤ M := le_top v j
      -- the difference between the two thresholds
      set Iv : ℝ → ℝ → ℝ := fun c p' => ∫ q, w q *
        (if c < Q q ∧ Q q ≤ p' then v j - Q q else 0) ∂μq with hIv
      have hIint : ∀ c p' : ℝ, Integrable (fun q => w q *
          (if c < Q q ∧ Q q ≤ p' then v j - Q q else 0)) μq := by
        intro c p'
        have e : (fun q => w q * (if c < Q q ∧ Q q ≤ p' then v j - Q q else 0))
            = fun q => Set.indicator {q | Q q ≤ p'} (f c (v j)) q := by
          funext q
          simp only [Set.indicator_apply, mem_setOf_eq, hfd]
          by_cases h2 : Q q ≤ p'
          · simp [h2]
          · simp [h2]
        rw [e]
        exact (hfi c (v j) (hvv j)).indicator (measurableSet_le hQmeas measurable_const)
      have hIdiff : ∀ c p', c ≤ p' → F c (v j) - F p' (v j) = Iv c p' := by
        intro c p' hcp'
        rw [hFd, hIv]
        simp only
        rw [← integral_sub (hfi c (v j) (hvv j)) (hfi p' (v j) (hvv j))]
        refine integral_congr_ae (ae_of_all _ fun q => ?_)
        simp only [hfd]
        rw [← mul_sub]
        congr 1
        by_cases h2 : p' < Q q
        · rw [if_pos (lt_of_le_of_lt hcp' h2), if_pos h2, sub_self,
            if_neg (fun h => absurd h.2 (not_le.2 h2))]
        · rw [if_neg h2, sub_zero]
          simp [not_lt.1 h2]
      -- lower the prices to the highest value
      set p' := min p M with hp'
      set c' := min c0 p' with hc'
      have hred : G p' + Iv c' p' ≤ G p + Iv c0 p := by
        rcases le_or_gt p M with hpM | hpM
        · have e1 : p' = p := min_eq_left hpM
          have e2 : c' = c0 := by rw [hc', e1]; exact min_eq_left hcp
          rw [e1, e2]
        have e1 : p' = M := min_eq_right hpM.le
        rw [e1]
        have hc'M : c' = min c0 M := by rw [hc', e1]
        set J := ∫ q, w q * (if M < Q q ∧ Q q ≤ p then v j - Q q else 0) ∂μq with hJ
        have hJle : J ≤ Iv c0 p - Iv c' M := by
          rw [hIv]
          simp only
          rw [← integral_sub (hIint c0 p) (hIint c' M), hJ]
          refine integral_mono_ae (hIint M p) ((hIint c0 p).sub (hIint c' M)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
          show w q * _ ≤ w q * _ - w q * _
          rw [← mul_sub]
          refine mul_le_mul_of_nonneg_left ?_ (hw0 q hq)
          rw [hc'M]
          by_cases hQM : M < Q q
          · rw [if_neg (show ¬(min c0 M < Q q ∧ Q q ≤ M) from fun h => absurd h.2 (not_le.2 hQM)),
              sub_zero]
            by_cases hQp : Q q ≤ p
            · rw [if_pos ⟨hQM, hQp⟩]
              by_cases hc : c0 < Q q
              · rw [if_pos ⟨hc, hQp⟩]
              · rw [if_neg (fun h => hc h.1)]
                linarith
            · rw [if_neg (fun h => hQp h.2), if_neg (fun h => hQp h.2)]
          · have hQM' := not_lt.1 hQM
            rw [if_neg (show ¬(M < Q q ∧ Q q ≤ p) from fun h => hQM h.1)]
            have hQp : Q q ≤ p := hQM'.trans hpM.le
            have hiff : (min c0 M < Q q ∧ Q q ≤ M) ↔ (c0 < Q q ∧ Q q ≤ p) := by
              constructor
              · rintro ⟨h2, -⟩
                rcases min_lt_iff.1 h2 with h3 | h3
                · exact ⟨h3, hQp⟩
                · exact absurd h3 hQM
              · rintro ⟨h2, -⟩
                exact ⟨min_lt_of_left_lt h2, hQM'⟩
            simp only [hiff, sub_self, le_refl]
        have hGdiffM : -J ≤ G p - G M := by
          have e2 : (∑ i, F M (v i)) - (∑ i, F p (v i))
              = ∫ q, w q * (if M < Q q ∧ Q q ≤ p then N * (y - Q q) else 0) ∂μq := by
            have hint : ∀ t, Integrable (fun q => w q * (if t < Q q then N * (y - Q q) else 0))
                μq := by
              intro t
              have e : (fun q => w q * (if t < Q q then N * (y - Q q) else 0))
                  = fun q => ∑ i, f t (v i) q := by
                funext q
                simp only [hfd]
                rw [← Finset.mul_sum]
                congr 1
                split
                · have hN' : (N:ℝ) ≠ 0 := hNr.ne'
                  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
                    Fintype.card_fin, nsmul_eq_mul, hy, avg, mul_sub, mul_div_cancel₀ _ hN']
                · exact Finset.sum_const_zero.symm
              rw [e]
              exact integrable_finsetSum _ fun i _ => hfi t (v i) (hvv i)
            rw [hsumF, hsumF, ← integral_sub (hint M) (hint p)]
            refine integral_congr_ae (ae_of_all _ fun q => ?_)
            simp only
            rw [← mul_sub]
            congr 1
            by_cases h2 : p < Q q
            · rw [if_pos (hpM.trans h2), if_pos h2, sub_self,
                if_neg (fun h => absurd h.2 (not_le.2 h2))]
            · rw [if_neg h2, sub_zero]
              simp [not_lt.1 h2]
          have h3 : ∫ q, w q * (if M < Q q ∧ Q q ≤ p then N * (y - Q q) else 0) ∂μq ≤ J := by
            have hi1 : Integrable (fun q => w q *
                (if M < Q q ∧ Q q ≤ p then N * (y - Q q) else 0)) μq := by
              have e : (fun q => w q * (if M < Q q ∧ Q q ≤ p then N * (y - Q q) else 0))
                  = fun q => Set.indicator {q | Q q ≤ p} (fun q => ∑ i, f M (v i) q) q := by
                funext q
                simp only [Set.indicator_apply, mem_setOf_eq, hfd]
                by_cases h2 : Q q ≤ p
                · simp only [h2, and_true, if_true]
                  rw [← Finset.mul_sum]
                  congr 1
                  split
                  · have hN' : (N:ℝ) ≠ 0 := hNr.ne'
                    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
                      Fintype.card_fin, nsmul_eq_mul, hy, avg, mul_sub, mul_div_cancel₀ _ hN']
                  · exact Finset.sum_const_zero.symm
                · simp [h2]
              rw [e]
              exact (integrable_finsetSum _ fun i _ => hfi M (v i) (hvv i)).indicator
                (measurableSet_le hQmeas measurable_const)
            refine integral_mono_ae hi1 (hIint M p) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
            refine mul_le_mul_of_nonneg_left ?_ (hw0 q hq)
            split
            · rename_i h2
              have hNy : (N:ℝ) * y = (∑ i ∈ Finset.univ.erase j, v i) + v j := by
                rw [Finset.sum_erase_add _ _ (Finset.mem_univ j), hy, avg,
                  mul_div_cancel₀ _ hNr.ne']
              have h4 : ∑ i ∈ Finset.univ.erase j, v i ≤ ((N:ℝ) - 1) * Q q := by
                refine (Finset.sum_le_sum fun i _ => (le_top v i).trans h2.1.le).trans
                  (le_of_eq ?_)
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  Nat.cast_sub (by omega), Nat.cast_one]
              rw [mul_sub, hNy]
              linarith
            · exact le_rfl
          have h5 : 0 ≤ (p - M) * (1 + lam) := mul_nonneg (by linarith) (by linarith)
          rw [hGd]
          simp only
          linarith
        linarith
      have hp'0 : 0 ≤ p' := le_min hp0 hM0
      have hc'p : c' ≤ p' := min_le_right _ _
      have hI' : -(lam * (M - v j)) ≤ Iv c' p' := by
        have hpM : p' ≤ M := min_le_right _ _
        have h2 : ∫ q, w q * -(max (p' - v j) 0) ∂μq ≤ Iv c' p' := by
          refine integral_mono_ae ((show Integrable w μq from hwint.1).mul_const _)
            (hIint c' p') ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
          refine mul_le_mul_of_nonneg_left ?_ (hw0 q hq)
          split
          · rename_i h3
            have := le_max_left (p' - v j) 0
            linarith [h3.2]
          · exact neg_nonpos.2 (le_max_right _ _)
        rw [integral_mul_const, hμqI w, hwmass] at h2
        refine le_trans ?_ h2
        rw [mul_neg, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) hlam0
      have h2 := hGh p' hp'0
      have h3 : G p + Iv c0 p = p * (1 + lam) + ∑ i, F (others i hN a) (v i) := by
        rw [hsplit, hIdiff c0 p hcp, hGd]
        ring
      linarith
    have h2 : ∑ j, share a j * (h y - lam * M)
        ≤ ∑ j, share a j * (p * (1 + lam) + (∑ i, F (others i hN a) (v i)) - lam * v j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : a j = p
      · exact mul_le_mul_of_nonneg_left (hmaxer j hj) (share_nonneg a j)
      · have : share a j = 0 := if_neg hj
        simp [this]
    have e : ∑ j, share a j * (p * (1 + lam) + (∑ i, F (others i hN a) (v i)) - lam * v j)
        = p * (1 + lam) + (∑ i, F (others i hN a) (v i)) - lam * ∑ i, share a i * v i := by
      rw [Finset.sum_congr rfl fun j _ => show share a j * (p * (1 + lam)
          + (∑ i, F (others i hN a) (v i)) - lam * v j)
          = share a j * (p * (1 + lam) + ∑ i, F (others i hN a) (v i))
            - lam * (share a j * v j) by ring,
        Finset.sum_sub_distrib, ← Finset.sum_mul, sum_share, one_mul, ← Finset.mul_sum]
    rw [← Finset.sum_mul, sum_share, one_mul, e] at h2
    exact h2
  -- the value of `E h(average)`
  have hEh : ∫ y, h y ∂ν = (1 + lam) * (R + K * L) := by
    set μt := volume.restrict (Ioc (0:ℝ) 1) with hμt
    haveI : IsFiniteMeasure μt := ⟨by
      rw [hμt, Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    have hxm : Measurable (qf ν V) := (qf_mono hV).measurable
    have e1 : ∫ y, h y ∂ν = ∫ t, h (qf ν V t) ∂μt := by
      conv_lhs => rw [← map_qf hsupp]
      exact integral_map hxm.aemeasurable hhm.aestronglyMeasurable
    set g : ℝ → ℝ → ℝ := fun t q => if t < q then (qf ν V t - Q q) / q else 0 with hgd
    have e2 : ∀ t ∈ Ioc (0:ℝ) 1, h (qf ν V t) = (1 + lam) * (Q t + ∫ q, g t q ∂μq) := by
      intro t ht
      set s := max t q0 with hs
      have hsI : s ∈ Icc q0 (1:ℝ) := ⟨le_max_right _ _, max_le ht.2 h1.le⟩
      have hGmin : h (qf ν V t) = Gs (qf ν V t) s := by
        refine le_antisymm (hhle _ s hsI) (le_ciInf fun ⟨u, hu⟩ => ?_)
        show Gs (qf ν V t) s ≤ Gs (qf ν V t) u
        rcases le_total s u with hsu | hus
        · obtain ⟨e, -⟩ := hGdiff (qf ν V t) s hsI u hu hsu
          have : 0 ≤ ∫ z in s..u, (qf ν V z - qf ν V t) / z :=
            intervalIntegral.integral_nonneg hsu fun z hz => by
              have hz0 : 0 < z := h0.trans_le (hsI.1.trans hz.1)
              exact div_nonneg (sub_nonneg.2 (qf_mono hV ((le_max_left _ _).trans hz.1))) hz0.le
          have := mul_nonneg (by linarith : (0:ℝ) ≤ 1 + lam) this
          linarith
        rcases hus.eq_or_lt with hus' | hus'
        · rw [hus']
        have hst : s = t := by
          rcases le_total q0 t with h2 | h2
          · exact max_eq_left h2
          · rw [hs, max_eq_right h2] at hus'
            exact absurd hu.1 (not_le.2 hus')
        obtain ⟨e, i⟩ := hGdiff (qf ν V t) u hu s hsI hus
        have : ∫ z in u..s, (qf ν V z - qf ν V t) / z ≤ 0 := by
          have h3 := intervalIntegral.integral_mono_on hus i intervalIntegrable_const
            (g := fun _ => (0:ℝ)) fun z hz => by
              have hz0 : 0 < z := h0.trans_le (hu.1.trans hz.1)
              exact div_nonpos_of_nonpos_of_nonneg
                (sub_nonpos.2 (qf_mono hV (hz.2.trans hst.le))) hz0.le
          simpa using h3
        have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0:ℝ) ≤ 1 + lam) this
        linarith
      have hQs : Q s = Q t := by
        rcases le_total q0 t with h2 | h2
        · rw [hs, max_eq_left h2]
        · rw [hs, max_eq_right h2, hQbel q0 le_rfl, hQbel t h2]
      have hI : ∫ q in s..1, (qf ν V t - Q q) / q = ∫ q, g t q ∂μq := by
        rw [intervalIntegral.integral_of_le hsI.2, hμq, ← integral_indicator measurableSet_Ioc,
          ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (ae_of_all _ fun q => ?_)
        simp only [Set.indicator_apply, mem_Ioc, hs, max_lt_iff, hgd]
        by_cases h2 : t < q <;> by_cases h3 : q0 < q <;> by_cases h4 : q ≤ 1 <;> simp [h2, h3, h4]
      rw [hGmin, hGs]
      simp only
      rw [hQs, hI]
    have hgm : Measurable fun p : ℝ × ℝ => g p.1 p.2 :=
      Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        (((hxm.comp measurable_fst).sub (hQmeas.comp measurable_snd)).div measurable_snd)
        measurable_const
    have hgi : Integrable (fun p : ℝ × ℝ => g p.1 p.2) (μt.prod μq) := by
      refine Integrable.of_bound hgm.aestronglyMeasurable ((V + V) * q0⁻¹) ?_
      have a2 : ∀ᵐ p ∂μt.prod μq, p.2 ∈ Ioc q0 1 :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [a2] with p hp
      have hp0 : 0 < p.2 := h0.trans hp.1
      rw [Real.norm_eq_abs, hgd]
      simp only
      split
      · rw [abs_div, abs_of_pos hp0, div_eq_mul_inv]
        refine mul_le_mul ?_ (inv_anti₀ h0 hp.1.le) (inv_nonneg.2 hp0.le) (by linarith)
        have a := qf_mem (ν := ν) hV p.1
        have b := hQ0 p.2 (hIocI _ hp)
        have c := (hQm p.2 (hIocI _ hp)).trans hmV
        exact abs_le.2 ⟨by linarith [a.1], by linarith [a.2]⟩
      · rw [abs_zero]
        exact mul_nonneg (by linarith) (inv_nonneg.2 h0.le)
    have hQi : Integrable Q μt := (Qp_int hsupp hK.le h01 h11).1
    have e3 : ∫ t, ∫ q, g t q ∂μq ∂μt = K * L := by
      rw [integral_integral_swap (f := g) hgi]
      have e4 : ∀ q ∈ Ioc q0 1, ∫ t, g t q ∂μt = K * q⁻¹ := by
        intro q hq
        have hq0' : 0 < q := h0.trans hq.1
        have h2 : ∫ t, g t q ∂μt = ∫ t in (0:ℝ)..q, (qf ν V t - Q q) / q := by
          conv_rhs => rw [intervalIntegral.integral_of_le hq0'.le, integral_Ioc_eq_integral_Ioo]
          rw [hμt, ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioo]
          refine integral_congr_ae (ae_of_all _ fun t => ?_)
          simp only [Set.indicator_apply, mem_Ioc, mem_Ioo, hgd]
          by_cases a : 0 < t <;> by_cases b : t < q
          · have c : t ≤ 1 := b.le.trans hq.2
            simp [a, b, c]
          · simp [a, b]
          · simp [a]
          · simp [a]
        rw [h2, intervalIntegral.integral_div, intervalIntegral.integral_sub (qf_int hV _ _)
          intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        change (Phi ν V q - q * Q q) / q = K * q⁻¹
        rw [hQab q hq.1.le, mul_div_cancel₀ _ hq0'.ne', sub_sub_cancel, div_eq_mul_inv]
      rw [integral_congr_ae (g := fun q => K * q⁻¹)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq using e4 q hq),
        hμqI, intervalIntegral.integral_const_mul, hintinv]
    have hie : Integrable (fun t => ∫ q, g t q ∂μq) μt := hgi.integral_prod_left
    have e5 : ∫ t, Q t ∂μt = R := by
      rw [hR0, intervalIntegral.integral_of_le zero_le_one]
    rw [e1, integral_congr_ae (g := fun t => (1 + lam) * (Q t + ∫ q, g t q ∂μq))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using e2 t ht),
      integral_const_mul, integral_add hQi hie, e3, e5]
  -- conclusion
  have hFi : ∀ i, Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) =>
      F (others i hN z.2) (z.1 i)) σ := by
    intro i
    have hmeas : StronglyMeasurable fun z : (Fin N → ℝ) × (Fin N → ℝ) =>
        F (others i hN z.2) (z.1 i) := by
      have : Measurable fun p : ((Fin N → ℝ) × (Fin N → ℝ)) × ℝ =>
          f (others i hN p.1.2) (p.1.1 i) p.2 :=
        hfm (fun p : ((Fin N → ℝ) × (Fin N → ℝ)) × ℝ => others i hN p.1.2) (fun p => p.1.1 i)
          (fun p => p.2) ((measurable_others hN i).comp (measurable_snd.comp measurable_fst))
          ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)) measurable_snd
      exact this.stronglyMeasurable.integral_prod_right'
    refine Integrable.of_bound hmeas.aestronglyMeasurable (Cf * μq.real univ) ?_
    filter_upwards [hzv] with z hz
    refine norm_integral_le_of_norm_le_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    exact hfb _ _ (hz i) q hq
  have hpi : ∀ i, Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => share z.2 i * z.1 i) σ := by
    intro i
    refine Integrable.of_bound (((measurable_share i).comp measurable_snd).mul
      ((measurable_pi_apply i).comp measurable_fst)).aestronglyMeasurable V ?_
    filter_upwards [hzv] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (share_nonneg _ _) (hz i).1)]
    exact (mul_le_of_le_one_left (hz i).1 (share_le_one _ _)).trans (hz i).2
  have htopi : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => top z.2) σ := by
    refine Integrable.of_bound (measurable_top.comp measurable_snd).aestronglyMeasurable V ?_
    filter_upwards [hσ.bids] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (top_mem hz).1]; exact (top_mem hz).2
  have hpayi : ∀ i, Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => pay i z.1 z.2) σ := by
    intro i
    refine Integrable.of_bound (((measurable_share i).comp measurable_snd).mul
      (((measurable_pi_apply i).comp measurable_fst).sub
        ((measurable_pi_apply i).comp measurable_snd))).aestronglyMeasurable (V + V) ?_
    filter_upwards [hzv, hσ.bids] with z hz hz2
    rw [Real.norm_eq_abs, pay, abs_mul, abs_of_nonneg (share_nonneg _ _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (share_le_one _ _)).trans ?_
    have a := hz i
    have c := hz2 i
    exact abs_le.2 ⟨by linarith [a.1, c.2], by linarith [a.2, c.1]⟩
  have hsumU : ∑ i, U i = (∫ z, ∑ i, share z.2 i * z.1 i ∂σ) - ∫ z, top z.2 ∂σ := by
    rw [hUd]
    simp only
    rw [← integral_finsetSum _ fun i _ => hpayi i,
      ← integral_sub (integrable_finsetSum _ fun i _ => hpi i) htopi]
    exact integral_congr_ae (ae_of_all _ fun z => sum_pay _ _)
  have hsumstep : ∫ z, ∑ i, F (others i hN z.2) (z.1 i) ∂σ ≤ lam * ∑ i, U i := by
    rw [integral_finsetSum _ fun i _ => hFi i, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hstep i
  have hhi : Integrable (fun v : Fin N → ℝ => h (avg v)) π := by
    have hb : ∀ y ∈ Icc (0:ℝ) V, |h y| ≤ |h 0| + (1 + lam) * L * V := by
      intro y hy
      have h2 : ∀ y y', h y ≤ h y' + (1 + lam) * L * |y - y'| := by
        intro y y'
        rw [← sub_le_iff_le_add]
        refine le_ciInf fun s => ?_
        have := (hhle y s s.2).trans (hGlip s s.2 y y')
        linarith
      have a := h2 y 0
      have b := h2 0 y
      rw [sub_zero, abs_of_nonneg hy.1] at a
      rw [zero_sub, abs_neg, abs_of_nonneg hy.1] at b
      have c := mul_le_mul_of_nonneg_left hy.2 (mul_nonneg (by linarith : (0:ℝ) ≤ 1 + lam) hL0)
      have d1 := le_abs_self (h 0)
      have d2 := neg_abs_le (h 0)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    refine Integrable.of_bound (hhm.comp measurable_avg).aestronglyMeasurable
      (|h 0| + (1 + lam) * L * V) ?_
    filter_upwards [hv] with v hvv
    rw [Real.norm_eq_abs]; exact hb _ (avg_mem hvv)
  have htv := int_top hv
  have hfinal : (1 + lam) * (R + K * L) - lam * mN π
      ≤ ∫ z, (top z.2 * (1 + lam) + (∑ i, F (others i hN z.2) (z.1 i))
          - lam * ∑ i, share z.2 i * z.1 i) ∂σ := by
    have hg : Integrable (fun v : Fin N → ℝ => h (avg v) - lam * top v) π :=
      hhi.sub (htv.const_mul lam)
    have e1 : ∫ v, (h (avg v) - lam * top v) ∂π = (1 + lam) * (R + K * L) - lam * mN π := by
      rw [integral_sub hhi (htv.const_mul lam), integral_const_mul, ← hEh, hνd]
      unfold avgLaw mN
      rw [integral_map measurable_avg.aemeasurable hhm.aestronglyMeasurable]
    have e2 : ∫ z, (h (avg z.1) - lam * top z.1) ∂σ = ∫ v, (h (avg v) - lam * top v) ∂π := by
      rw [← hσ.values, integral_map measurable_fst.aemeasurable]
      rw [hσ.values]; exact hg.aestronglyMeasurable
    have hg' : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) =>
        h (avg z.1) - lam * top z.1) σ := by
      have : Integrable (fun v : Fin N → ℝ => h (avg v) - lam * top v) (σ.map Prod.fst) := by
        rw [hσ.values]; exact hg
      exact this.comp_measurable measurable_fst
    rw [← e1, ← e2]
    refine integral_mono_ae hg' (((htopi.mul_const _).add
      (integrable_finsetSum _ fun i _ => hFi i)).sub
      ((integrable_finsetSum _ fun i _ => hpi i).const_mul lam)) ?_
    filter_upwards [hzv, hσ.bids] with z hz hz2
    exact hpoint z.1 z.2 hz hz2
  have hsF : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) =>
      ∑ i, F (others i hN z.2) (z.1 i)) σ := integrable_finsetSum _ fun i _ => hFi i
  have hsp : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => ∑ i, share z.2 i * z.1 i) σ :=
    integrable_finsetSum _ fun i _ => hpi i
  have hexp : ∫ z, (top z.2 * (1 + lam) + (∑ i, F (others i hN z.2) (z.1 i))
        - lam * ∑ i, share z.2 i * z.1 i) ∂σ
      = revenue σ * (1 + lam) + (∫ z, ∑ i, F (others i hN z.2) (z.1 i) ∂σ)
        - lam * ∫ z, ∑ i, share z.2 i * z.1 i ∂σ := by
    have a1 : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => top z.2 * (1 + lam)) σ :=
      htopi.mul_const _
    have a2 : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => top z.2 * (1 + lam)
        + ∑ i, F (others i hN z.2) (z.1 i)) σ := a1.add hsF
    rw [integral_sub a2 (hsp.const_mul lam), integral_add a1 hsF, integral_mul_const,
      integral_const_mul]
    rfl
  rw [hexp] at hfinal
  rw [hsumU] at hsumstep
  change _ ≤ lam * (_ - revenue σ) at hsumstep
  have hLc : L = c * N := by rw [hcd, div_mul_cancel₀ _ hNr.ne']
  rw [hRdef] at hroot ⊢
  have hfin : (1 + lam) * (R + K * L) - lam * mN π = R := by
    have e : mN π = R + N * K := by linarith
    rw [e, hLc]
    linear_combination (K * N) * hlc
  rw [hfin] at hfinal
  linarith

end Lower
end B59

namespace B59

/-! ## Upper bound: a common price that increases in the average value -/

section Upper

variable {N : ℕ} [NeZero N] {V : ℝ} {π : Measure (Fin N → ℝ)} [IsProbabilityMeasure π]

/-- There is a joint law of the values and a uniform rank `s` with `avg v = x(s)`. -/
lemma exists_rank (hv : Supported V π) :
    ∃ (μ : Measure ((Fin N → ℝ) × ℝ)) (κ : Kernel ℝ ℝ), IsMarkovKernel κ ∧
      IsProbabilityMeasure μ ∧ μ = π ⊗ₘ (κ.comap (avg : (Fin N → ℝ) → ℝ) measurable_avg) ∧
      μ.map Prod.fst = π ∧ μ.map Prod.snd = volume.restrict (Ioc (0:ℝ) 1) ∧
      ∀ᵐ p ∂μ, avg p.1 = qf (avgLaw π) V p.2 := by
  set ν := avgLaw π with hν
  have hsupp : ∀ᵐ z ∂ν, z ∈ Icc 0 V := avgLaw_supp hv
  have hV : 0 ≤ V := V_nonneg hsupp
  set x := qf ν V with hx
  have hxm : Measurable x := (qf_mono hV).measurable
  set U := volume.restrict (Ioc (0:ℝ) 1) with hU
  haveI : IsProbabilityMeasure U := ⟨by simp [hU]⟩
  have hpm : Measurable fun s => (x s, s) := hxm.prodMk measurable_id
  set ρ := U.map (fun s => (x s, s)) with hρ
  haveI : IsProbabilityMeasure ρ :=
    ⟨by rw [hρ, Measure.map_apply hpm MeasurableSet.univ]; simp⟩
  have hfst : ρ.fst = ν := by
    rw [Measure.fst, hρ, Measure.map_map measurable_fst hpm]
    exact map_qf hsupp
  have hsnd : ρ.snd = U := by
    rw [Measure.snd, hρ, Measure.map_map measurable_snd hpm]
    exact Measure.map_id
  set κ := ρ.condKernel with hκ
  have hdis : ν ⊗ₘ κ = ρ := by
    rw [← hfst]
    exact ρ.disintegrate ρ.condKernel
  set μ := π ⊗ₘ (κ.comap (avg : (Fin N → ℝ) → ℝ) measurable_avg) with hμ
  haveI : IsMarkovKernel (κ.comap (avg : (Fin N → ℝ) → ℝ) measurable_avg) := Kernel.IsMarkovKernel.comap κ measurable_avg
  have hmap : μ.map (fun p => (avg p.1, p.2)) = ρ := by
    have hm : Measurable fun p : (Fin N → ℝ) × ℝ => (avg p.1, p.2) :=
      (measurable_avg.comp measurable_fst).prodMk measurable_snd
    refine Measure.ext fun B hB => ?_
    rw [Measure.map_apply hm hB, hμ, Measure.compProd_apply (hm hB), ← hdis,
      Measure.compProd_apply hB, hν, avgLaw,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hB) measurable_avg]
    rfl
  refine ⟨μ, κ, inferInstance, inferInstance, rfl, ?_, ?_, ?_⟩
  · exact Measure.fst_compProd _ _
  · have hm : Measurable fun p : (Fin N → ℝ) × ℝ => (avg p.1, p.2) :=
      (measurable_avg.comp measurable_fst).prodMk measurable_snd
    rw [← hsnd, ← hmap, Measure.snd, Measure.map_map measurable_snd hm]
    rfl
  · have hm : Measurable fun p : (Fin N → ℝ) × ℝ => (avg p.1, p.2) :=
      (measurable_avg.comp measurable_fst).prodMk measurable_snd
    have h1 : ∀ᵐ z ∂ρ, z.1 = x z.2 := by
      rw [hρ]
      refine (ae_map_iff hpm.aemeasurable ?_).2 (ae_of_all _ fun s => rfl)
      exact measurableSet_eq_fun measurable_fst (hxm.comp measurable_snd)
    rw [← hmap] at h1
    exact ae_of_ae_map hm.aemeasurable h1

/-- Exchanging the names of the bidders does not change the joint law of values and rank. -/
lemma rank_symm (hex : Exchangeable π) (κ : Kernel ℝ ℝ) [IsMarkovKernel κ]
    (e : Equiv.Perm (Fin N)) :
    (π ⊗ₘ (κ.comap (avg : (Fin N → ℝ) → ℝ) measurable_avg)).map (fun p => (p.1 ∘ e, p.2))
      = π ⊗ₘ (κ.comap (avg : (Fin N → ℝ) → ℝ) measurable_avg) := by
  haveI : IsMarkovKernel (κ.comap (avg : (Fin N → ℝ) → ℝ) measurable_avg) := Kernel.IsMarkovKernel.comap κ measurable_avg
  have hc : Measurable fun v : Fin N → ℝ => v ∘ e :=
    measurable_pi_iff.2 fun j => measurable_pi_apply (e j)
  have hm : Measurable fun p : (Fin N → ℝ) × ℝ => (p.1 ∘ e, p.2) :=
    (hc.comp measurable_fst).prodMk measurable_snd
  have havg : ∀ v : Fin N → ℝ, avg (v ∘ e) = avg v := fun v => by
    unfold avg
    exact congrArg (· / (N:ℝ)) (Equiv.sum_comp e v)
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply hm hB, Measure.compProd_apply (hm hB), Measure.compProd_apply hB]
  conv_rhs => rw [← hex e]
  rw [lintegral_map (Kernel.measurable_kernel_prodMk_left hB) hc]
  refine lintegral_congr fun v => ?_
  rw [Kernel.comap_apply, Kernel.comap_apply, havg]
  rfl

lemma top_comp (v : Fin N → ℝ) (e : Equiv.Perm (Fin N)) : top (v ∘ e) = top v := by
  refine le_antisymm (top_le fun i => le_top v (e i)) (top_le fun i => ?_)
  have := le_top (v ∘ e) (e.symm i)
  simpa using this

lemma share_comp (v : Fin N → ℝ) (e : Equiv.Perm (Fin N)) (i : Fin N) :
    share (v ∘ e) i = share v (e i) := by
  have hc : (Finset.univ.filter fun j => (v ∘ e) j = top v).card
      = (Finset.univ.filter fun j => v j = top v).card := by
    refine Finset.card_bij (fun j _ => e j) (fun j hj => ?_) (fun a _ b _ h => e.injective h)
      fun j hj => ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    · simpa using hj
    · simpa using hj
  unfold share
  rw [top_comp, hc]
  rfl

/-- The bids: everyone bids `c`, bidder `w` bids `c + ε`. -/
def bids (w : Fin N) (c ε : ℝ) : Fin N → ℝ := fun j => c + if j = w then ε else 0

lemma top_bids (w : Fin N) (c : ℝ) {ε : ℝ} (hε : 0 < ε) : top (bids w c ε) = c + ε := by
  refine le_antisymm (top_le fun j => ?_) ?_
  · unfold bids; split <;> linarith
  · have := le_top (bids w c ε) w
    simpa [bids] using this

lemma pay_bids (i w : Fin N) (v : Fin N → ℝ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    pay i v (bids w c ε) = if i = w then v i - (c + ε) else 0 := by
  unfold pay share
  rw [top_bids w c hε]
  by_cases h : i = w
  · subst h
    have hf : (Finset.univ.filter fun j => bids i c ε j = c + ε) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      unfold bids
      split
      · rename_i h; exact ⟨fun _ => h, fun _ => rfl⟩
      · rename_i h; exact ⟨fun h' => absurd h' (by linarith), fun h' => absurd h' h⟩
    have hb : bids i c ε i = c + ε := by simp [bids]
    rw [if_pos hb, if_pos rfl, hf, Finset.card_singleton, hb, Nat.cast_one, inv_one, one_mul]
  · have hb : bids w c ε i ≠ c + ε := by
      simp only [bids, if_neg h, add_zero]
      linarith
    rw [if_neg hb, if_neg h, zero_mul]

/-- Payoff from a fixed bid `d` against the bids above, compared with the event `c < d`. -/
lemma dev_bound (hN : 2 ≤ N) (i w : Fin N) (v : Fin N → ℝ) (hv : ∀ j, v j ∈ Icc 0 V)
    {c ε d : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) (hd : d ∈ Icc 0 V) (hd0 : 0 < d) :
    pay i v (Function.update (bids w c ε) i d)
      ≤ (if c < d then v i - d else 0) + ε + V * (if 0 < c ∧ d - ε ≤ c ∧ c ≤ d then 1 else 0) := by
  set a := Function.update (bids w c ε) i d with ha
  have hai : a i = d := Function.update_self _ _ _
  have hao : ∀ j, j ≠ i → a j = bids w c ε j := fun j hj => Function.update_of_ne hj _ _
  have hbc : ∀ j, c ≤ bids w c ε j := fun j => by unfold bids; split <;> linarith
  have hbu : ∀ j, bids w c ε j ≤ c + ε := fun j => by unfold bids; split <;> linarith
  obtain ⟨j0, hj0⟩ : ∃ j : Fin N, j ≠ i := by
    haveI : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
    exact exists_ne i
  set sh := share a i with hsh
  have hsh0 : 0 ≤ sh := share_nonneg _ _
  have hsh1 : sh ≤ 1 := share_le_one _ _
  have hvi := hv i
  have hV : 0 ≤ V := hvi.1.trans hvi.2
  have hpay : pay i v a = sh * (v i - d) := by rw [pay, hai]
  have hlose : ∀ j, j ≠ i → d < a j → sh = 0 := by
    intro j _ h
    have : a i < top a := by rw [hai]; exact h.trans_le (le_top a j)
    rw [hsh, share, if_neg this.ne]
  have hwin : (∀ j, j ≠ i → a j < d) → sh = 1 := by
    intro h
    have htop : top a = d := by
      refine le_antisymm (top_le fun j => ?_) (hai ▸ le_top a i)
      rcases eq_or_ne j i with rfl | hj
      · rw [hai]
      · exact (h j hj).le
    have hf : (Finset.univ.filter fun j => a j = d) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hj => ?_, fun hj => hj ▸ hai⟩
      by_contra hc'
      exact (h j hc').ne hj
    rw [hsh, share, hai, htop, if_pos rfl, hf, Finset.card_singleton, Nat.cast_one, inv_one]
  have hind : 0 ≤ V * (if 0 < c ∧ d - ε ≤ c ∧ c ≤ d then (1:ℝ) else 0) :=
    mul_nonneg hV (by split <;> norm_num)
  rw [hpay]
  have hdiff : |v i - d| ≤ V := abs_le.2 ⟨by linarith [hvi.1, hd.2], by linarith [hvi.2, hd.1]⟩
  by_cases h1 : d < c
  · have : sh = 0 := hlose j0 hj0 (by rw [hao j0 hj0]; exact h1.trans_le (hbc j0))
    rw [this, zero_mul, if_neg (not_lt.2 h1.le)]
    linarith
  have h1' := not_lt.1 h1
  by_cases h2 : 0 < c ∧ d - ε ≤ c
  · rw [if_pos (show 0 < c ∧ d - ε ≤ c ∧ c ≤ d from ⟨h2.1, h2.2, h1'⟩), mul_one]
    have : sh * (v i - d) - (if c < d then v i - d else 0) ≤ V := by
      split
      · have : sh * (v i - d) - (v i - d) = (1 - sh) * (d - v i) := by ring
        rw [this]
        have h6 : d - v i ≤ V := by linarith [hvi.1, hd.2]
        exact (mul_le_mul_of_nonneg_left h6 (by linarith)).trans
          (mul_le_of_le_one_left hV (by linarith))
      · rw [sub_zero]
        calc sh * (v i - d) ≤ sh * |v i - d| := mul_le_mul_of_nonneg_left (le_abs_self _) hsh0
          _ ≤ |v i - d| := mul_le_of_le_one_left (abs_nonneg _) hsh1
          _ ≤ V := hdiff
    linarith
  by_cases h3 : c < d - ε
  · have : sh = 1 := hwin fun j hj => by
      rw [hao j hj]; exact lt_of_le_of_lt (hbu j) (by linarith)
    rw [this, one_mul, if_pos (by linarith)]
    linarith
  · have hc0 : c = 0 := le_antisymm (not_lt.1 fun h => h2 ⟨h, not_lt.1 h3⟩) hc
    have hdε : d ≤ ε := by
      have := not_lt.1 h3
      rw [hc0] at this; linarith
    rw [if_pos (hc0 ▸ hd0)]
    have : sh * (v i - d) - (v i - d) = (1 - sh) * (d - v i) := by ring
    have h4 : (1 - sh) * (d - v i) ≤ ε := by
      have h5 : (1 - sh) * (d - v i) ≤ (1 - sh) * ε :=
        mul_le_mul_of_nonneg_left (by linarith [hvi.1]) (by linarith)
      exact h5.trans (mul_le_of_le_one_left hε.le (by linarith))
    linarith

lemma dev_bound0 (hN : 2 ≤ N) (i w : Fin N) (v : Fin N → ℝ) (hv : ∀ j, v j ∈ Icc 0 V)
    {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    pay i v (Function.update (bids w c ε) i 0) ≤ if c ≤ 0 then v i else 0 := by
  set a := Function.update (bids w c ε) i 0 with ha
  have hai : a i = 0 := Function.update_self _ _ _
  obtain ⟨j0, hj0⟩ : ∃ j : Fin N, j ≠ i := by
    haveI : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
    exact exists_ne i
  have hpay : pay i v a = share a i * v i := by rw [pay, hai, sub_zero]
  rw [hpay]
  split
  · exact mul_le_of_le_one_left (hv i).1 (share_le_one _ _)
  · rename_i h
    have h1 : a i < top a := by
      rw [hai]
      refine lt_of_lt_of_le ?_ (le_top a j0)
      have : a j0 = bids w c ε j0 := Function.update_of_ne hj0 _ _
      rw [this]
      have : c ≤ bids w c ε j0 := by unfold bids; split <;> linarith
      exact (not_le.1 h).trans_le this
    rw [share, if_neg h1.ne, zero_mul]

/-- **Upper bound.** Below the root `K` there is, for every `k` near `K`, an equilibrium with
revenue at most `E max v - N k`. -/
lemma exists_equilibrium (hN : 2 ≤ N) (hv : Supported V π) (hex : Exchangeable π) {k : ℝ}
    (hk : 0 < k) (hkm : k < mean (avgLaw π)) (hslack : 0 < mN π - N * k - Ry V π k) :
    ∃ σ, IsBCCE V π σ ∧ revenue σ ≤ mN π - N * k := by
  set ν := avgLaw π with hν
  have hsupp : ∀ᵐ z ∂ν, z ∈ Icc 0 V := avgLaw_supp hv
  have hV : 0 ≤ V := V_nonneg hsupp
  have hmV : mean ν ≤ V := mean_le_V hsupp
  have hNr : (0:ℝ) < N := Nat.cast_pos.2 (by omega)
  obtain ⟨q0, h0, h1, heq, hle, hgt⟩ := threshold hsupp hk hkm
  set Q := Qp ν V k with hQd
  set R := Rf ν V k with hRd
  have hR : Ry V π k = R := rfl
  rw [hR] at hslack
  set x := qf ν V with hxd
  have hxm : Measurable x := (qf_mono hV).measurable
  have hQm : Measurable Q := Qp_meas hV k
  have hQbel : ∀ q ≤ q0, Q q = 0 := fun q hq => Qp_below hsupp hk h0 heq hle hgt hq
  have hQmono : MonotoneOn Q (Icc 0 1) := Qp_mono hsupp hk h0 heq hle hgt
  have hIocI : ∀ s ∈ Ioc (0:ℝ) 1, s ∈ Icc (0:ℝ) 1 := fun s hs => ⟨hs.1.le, hs.2⟩
  have hQ0 : ∀ s ∈ Ioc (0:ℝ) 1, 0 ≤ Q s := fun s hs => Qp_nonneg hs.1.le
  have hQk : ∀ s ∈ Ioc (0:ℝ) 1, Q s ≤ mean ν - k := by
    intro s hs
    have h2 := Phi_le_mul_mean hsupp (hIocI s hs)
    rw [hQd, Qp, div_le_iff₀ hs.1]
    have h3 : k * s ≤ k := mul_le_of_le_one_right hk.le hs.2
    have h4 : (0:ℝ) ≤ (mean ν - k) * s := mul_nonneg (by linarith) hs.1.le
    exact max_le (by linear_combination h2 + h3) h4
  set δ := mN π - N * k - R with hδ
  set D := (N:ℝ) + N * V / k + 1 with hD
  have hD1 : 1 ≤ D := by
    have : 0 ≤ (N:ℝ) * V / k := div_nonneg (mul_nonneg hNr.le hV) hk.le
    rw [hD]; linarith
  set ε := min k (δ / D) with hεd
  have hε : 0 < ε := lt_min hk (div_pos hslack (by linarith))
  have hεk : ε ≤ k := min_le_left _ _
  have hεD : ε * D ≤ δ := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
  have hεδ : ε ≤ δ := (le_mul_of_one_le_right hε.le hD1).trans hεD
  obtain ⟨μ, κ, hκ, hμ, hμd, hμ1, hμ2, hμx⟩ := exists_rank hv
  haveI := hκ
  haveI := hμ
  rw [← hν, ← hxd] at hμx
  have hae_s : ∀ᵐ p ∂μ, p.2 ∈ Ioc (0:ℝ) 1 := by
    have h : ∀ᵐ s ∂μ.map Prod.snd, s ∈ Ioc (0:ℝ) 1 := by
      rw [hμ2]; exact ae_restrict_mem measurableSet_Ioc
    exact ae_of_ae_map measurable_snd.aemeasurable h
  have hae_v : ∀ᵐ p ∂μ, ∀ j, p.1 j ∈ Icc 0 V := by
    have h : ∀ᵐ v ∂μ.map Prod.fst, ∀ i, v i ∈ Icc 0 V := by rw [hμ1]; exact hv
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hint : ∀ (f : (Fin N → ℝ) × ℝ → ℝ), Measurable f → (C : ℝ) →
      (∀ᵐ p ∂μ, |f p| ≤ C) → Integrable f μ := fun f hf C h =>
    Integrable.of_bound hf.aestronglyMeasurable C (by simpa only [Real.norm_eq_abs] using h)
  set g : Fin N → (Fin N → ℝ) × ℝ → (Fin N → ℝ) × (Fin N → ℝ) :=
    fun w p => (p.1, bids w (Q p.2) ε) with hg
  have hgm : ∀ w, Measurable (g w) := by
    intro w
    refine measurable_fst.prodMk (measurable_pi_iff.2 fun j => ?_)
    exact (hQm.comp measurable_snd).add measurable_const
  set wt : Fin N → (Fin N → ℝ) × ℝ → ℝ := fun w p => share p.1 w with hwt
  have hwm : ∀ w, Measurable (wt w) := fun w => (measurable_share w).comp measurable_fst
  set μw : Fin N → Measure ((Fin N → ℝ) × ℝ) :=
    fun w => μ.withDensity (fun p => ENNReal.ofReal (wt w p)) with hμw
  set σ : Measure ((Fin N → ℝ) × (Fin N → ℝ)) := ∑ w, (μw w).map (g w) with hσ
  have hfin : ∀ w, IsFiniteMeasure (μw w) := by
    intro w
    refine isFiniteMeasure_withDensity_ofReal ?_
    exact (hint (wt w) (hwm w) 1 (ae_of_all _ fun p => by
      rw [abs_of_nonneg (share_nonneg _ _)]; exact share_le_one _ _)).hasFiniteIntegral
  -- integrals with respect to the equilibrium
  have hI : ∀ (f : (Fin N → ℝ) × (Fin N → ℝ) → ℝ), Measurable f →
      (∀ w, ∃ C, ∀ᵐ p ∂μ, |f (g w p)| ≤ C) →
      (∫ z, f z ∂σ = ∑ w, ∫ p, wt w p * f (g w p) ∂μ) ∧
        ∀ w, Integrable (fun p => wt w p * f (g w p)) μ := by
    intro f hf hb
    have hib : ∀ w, Integrable (fun p => wt w p * f (g w p)) μ := by
      intro w
      obtain ⟨C, hC⟩ := hb w
      refine hint (fun p => wt w p * f (g w p)) ((hwm w).mul (hf.comp (hgm w))) C ?_
      filter_upwards [hC] with p hp
      rw [abs_mul, abs_of_nonneg (share_nonneg _ _ : 0 ≤ wt w p)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (share_le_one _ _)).trans hp
    have him : ∀ w, Integrable f ((μw w).map (g w)) := by
      intro w
      haveI := hfin w
      obtain ⟨C, hC⟩ := hb w
      refine (integrable_map_measure hf.aestronglyMeasurable (hgm w).aemeasurable).2 ?_
      refine Integrable.of_bound (hf.comp (hgm w)).aestronglyMeasurable C ?_
      exact (withDensity_absolutelyContinuous _ _).ae_le hC
    refine ⟨?_, hib⟩
    rw [hσ, integral_finsetSum_measure fun w _ => him w]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [integral_map (hgm w).aemeasurable hf.aestronglyMeasurable, hμw]
    simp only
    rw [integral_withDensity_eq_integral_toReal_smul (hwm w).ennreal_ofReal
      (ae_of_all _ fun p => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (share_nonneg _ _)]
  have hsw : ∀ p : (Fin N → ℝ) × ℝ, ∑ w, wt w p = 1 := fun p => sum_share p.1
  have hset : ∀ (B : Set ((Fin N → ℝ) × (Fin N → ℝ))) (A : Set ((Fin N → ℝ) × ℝ)),
      MeasurableSet B → MeasurableSet A → (∀ w, g w ⁻¹' B = A) → σ B = μ A := by
    intro B A hB hA h
    rw [hσ, Measure.coe_finsetSum, Finset.sum_apply]
    have e : ∀ w, (μw w).map (g w) B = ∫⁻ p in A, ENNReal.ofReal (wt w p) ∂μ := by
      intro w
      rw [Measure.map_apply (hgm w) hB, h w, hμw]
      exact withDensity_apply _ hA
    rw [Finset.sum_congr rfl fun w _ => e w, ← lintegral_finsetSum _
      fun w _ => (hwm w).ennreal_ofReal]
    have e2 : ∀ p, ∑ w, ENNReal.ofReal (wt w p) = 1 := fun p => by
      rw [← ENNReal.ofReal_sum_of_nonneg fun w _ => share_nonneg _ _, hsw, ENNReal.ofReal_one]
    simp [e2]
  have hfstσ : σ.map Prod.fst = π := by
    refine Measure.ext fun B hB => ?_
    rw [Measure.map_apply measurable_fst hB,
      hset (Prod.fst ⁻¹' B) (Prod.fst ⁻¹' B) (measurable_fst hB) (measurable_fst hB)
        fun w => rfl,
      ← Measure.map_apply measurable_fst hB, hμ1]
  have hprob : IsProbabilityMeasure σ := ⟨by
    rw [hset univ univ MeasurableSet.univ MeasurableSet.univ fun w => rfl, measure_univ]⟩
  -- bids are admissible
  have hbidsok : ∀ w : Fin N, ∀ᵐ p ∂μ, ∀ j, bids w (Q p.2) ε j ∈ Icc 0 V := by
    intro w
    filter_upwards [hae_s] with p hp j
    have a := hQ0 _ hp
    have c := hQk _ hp
    unfold bids
    constructor
    · split <;> linarith
    · split <;> linarith
  have hbidsσ : ∀ᵐ z ∂σ, ∀ i, z.2 i ∈ Icc 0 V := by
    have hBm : MeasurableSet {z : (Fin N → ℝ) × (Fin N → ℝ) | ¬ ∀ i, z.2 i ∈ Icc 0 V} := by
      show MeasurableSet {z : (Fin N → ℝ) × (Fin N → ℝ) | ∀ i, z.2 i ∈ Icc 0 V}ᶜ
      refine MeasurableSet.compl ?_
      have : {z : (Fin N → ℝ) × (Fin N → ℝ) | ∀ i, z.2 i ∈ Icc 0 V}
          = ⋂ i, (fun z => z.2 i) ⁻¹' Icc 0 V := by
        ext z; simp
      rw [this]
      exact MeasurableSet.iInter fun i => (((measurable_pi_apply i).comp measurable_snd))
        measurableSet_Icc
    rw [ae_iff, hσ, Measure.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [Measure.map_apply (hgm w) hBm]
    refine (withDensity_absolutelyContinuous _ _) ?_
    exact ae_iff.1 (hbidsok w)
  -- symmetry
  have hsym : ∀ (f : (Fin N → ℝ) × ℝ → ℝ), Measurable f → ∀ e : Equiv.Perm (Fin N),
      ∫ p, f (p.1 ∘ e, p.2) ∂μ = ∫ p, f p ∂μ := by
    intro f hf e
    have hm : Measurable fun p : (Fin N → ℝ) × ℝ => (p.1 ∘ e, p.2) :=
      ((measurable_pi_iff.2 fun j => measurable_pi_apply (e j)).comp
        measurable_fst).prodMk measurable_snd
    have h := rank_symm hex κ e
    rw [← hμd] at h
    conv_rhs => rw [← h]
    rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
  have htopm : Measurable fun p : (Fin N → ℝ) × ℝ => top p.1 := measurable_top.comp measurable_fst
  have hQi : Integrable (fun p : (Fin N → ℝ) × ℝ => Q p.2) μ := by
    refine hint _ (hQm.comp measurable_snd) V ?_
    filter_upwards [hae_s] with p hp
    rw [abs_of_nonneg (hQ0 _ hp)]
    exact (hQk _ hp).trans (by linarith)
  have hEQ : ∫ p, Q p.2 ∂μ = R := by
    have h := integral_map (μ := μ) measurable_snd.aemeasurable (f := Q)
      hQm.aestronglyMeasurable
    rw [hμ2] at h
    rw [← h, hRd, Rf, intervalIntegral.integral_of_le zero_le_one]
  have htopi : Integrable (fun p : (Fin N → ℝ) × ℝ => top p.1) μ := by
    refine hint _ htopm V ?_
    filter_upwards [hae_v] with p hp
    rw [abs_of_nonneg (top_mem hp).1]; exact (top_mem hp).2
  have hEtop : ∫ p, top p.1 ∂μ = mN π := by
    have h := integral_map (μ := μ) measurable_fst.aemeasurable
      (f := (top : (Fin N → ℝ) → ℝ)) measurable_top.aestronglyMeasurable
    rw [hμ1] at h
    exact h.symm
  -- equilibrium payoffs
  have hu : ∀ i, ∫ z, pay i z.1 z.2 ∂σ = (mN π - R - ε) / N := by
    intro i
    have hpm : ∀ i, Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) => pay i z.1 z.2 := fun i =>
      ((measurable_share i).comp measurable_snd).mul
        (((measurable_pi_apply i).comp measurable_fst).sub
          ((measurable_pi_apply i).comp measurable_snd))
    have hb : ∀ i w, ∃ C, ∀ᵐ p ∂μ, |pay i (g w p).1 (g w p).2| ≤ C := by
      intro i w
      refine ⟨V + V, ?_⟩
      filter_upwards [hbidsok w, hae_v] with p hp hpv
      simp only [hg, pay, abs_mul]
      rw [abs_of_nonneg (share_nonneg _ _)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (share_le_one _ _)).trans ?_
      have a := hpv i
      have c := hp i
      exact abs_le.2 ⟨by linarith [a.1, c.2], by linarith [a.2, c.1]⟩
    set h : Fin N → (Fin N → ℝ) × ℝ → ℝ := fun i p => wt i p * (top p.1 - Q p.2 - ε) with hh
    have hhm : ∀ i, Measurable (h i) := fun i =>
      (hwm i).mul ((htopm.sub (hQm.comp measurable_snd)).sub measurable_const)
    have hhi : ∀ i, Integrable (h i) μ := by
      intro i
      refine hint _ (hhm i) (V + V + ε) ?_
      filter_upwards [hae_v, hae_s] with p hp hs
      rw [hh]
      simp only [abs_mul]
      rw [abs_of_nonneg (share_nonneg _ _ : 0 ≤ wt i p)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (share_le_one _ _)).trans ?_
      have a := top_mem hp
      have c := hQ0 _ hs
      have d' := hQk _ hs
      exact abs_le.2 ⟨by linarith [a.1], by linarith [a.2]⟩
    have hui : ∀ i, ∫ z, pay i z.1 z.2 ∂σ = ∫ p, h i p ∂μ := by
      intro i
      obtain ⟨e, -⟩ := hI _ (hpm i) (hb i)
      rw [e]
      have : ∀ w, ∫ p, wt w p * pay i (g w p).1 (g w p).2 ∂μ
          = ∫ p, if i = w then h i p else 0 ∂μ := by
        intro w
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        simp only [hg, pay_bids i w p.1 _ hε]
        by_cases hiw : i = w
        · subst hiw
          rw [if_pos rfl, if_pos rfl, hh]
          simp only [hwt, share]
          split
          · rename_i ht; rw [ht]; ring
          · ring
        · rw [if_neg hiw, if_neg hiw, mul_zero]
      rw [Finset.sum_congr rfl fun w _ => this w, Finset.sum_eq_single i]
      · simp
      · intro w _ hw
        simp [hw.symm]
      · exact fun hc => absurd (Finset.mem_univ _) hc
    have heqi : ∀ j, ∫ p, h j p ∂μ = ∫ p, h i p ∂μ := by
      intro j
      rw [← hsym (h i) (hhm i) (Equiv.swap i j)]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [hh, hwt, share_comp, top_comp, Equiv.swap_apply_left]
    have hsum : ∑ j, ∫ p, h j p ∂μ = mN π - R - ε := by
      rw [← integral_finsetSum _ fun j _ => hhi j]
      have : ∀ p : (Fin N → ℝ) × ℝ, ∑ j, h j p = top p.1 - Q p.2 - ε := fun p => by
        simp only [hh]
        rw [← Finset.sum_mul, hsw, one_mul]
      have e1 : Integrable (fun p : (Fin N → ℝ) × ℝ => top p.1 - Q p.2) μ := htopi.sub hQi
      rw [integral_congr_ae (ae_of_all _ this), integral_sub e1 (integrable_const _),
        integral_sub htopi hQi, hEtop, hEQ, integral_const]
      simp
    rw [hui, eq_div_iff hNr.ne', ← hsum, Finset.sum_congr rfl fun j _ => heqi j,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  -- integrals of functions of the rank against one value
  have hrank : ∀ (i : Fin N) (T : Set ℝ), MeasurableSet T →
      ∫ p, T.indicator (fun _ => p.1 i) p.2 ∂μ = ∫ s in Ioc (0:ℝ) 1, T.indicator x s := by
    intro i T hT
    set h : Fin N → (Fin N → ℝ) × ℝ → ℝ := fun j p => (Prod.snd ⁻¹' T).indicator
      (fun p : (Fin N → ℝ) × ℝ => p.1 j) p with hh
    have hhm : ∀ j, Measurable (h j) := fun j =>
      (((measurable_pi_apply j).comp measurable_fst)).indicator (measurable_snd hT)
    have hhi : ∀ j, Integrable (h j) μ := by
      intro j
      refine hint _ (hhm j) V ?_
      filter_upwards [hae_v] with p hp
      by_cases h' : p.2 ∈ T
      · have : h j p = p.1 j := indicator_of_mem (show p ∈ Prod.snd ⁻¹' T from h') _
        rw [this, abs_of_nonneg (hp j).1]; exact (hp j).2
      · have : h j p = 0 := indicator_of_notMem (show p ∉ Prod.snd ⁻¹' T from h') _
        rw [this, abs_zero]; exact hV
    have e0 : ∫ p, T.indicator (fun _ => p.1 i) p.2 ∂μ = ∫ p, h i p ∂μ :=
      integral_congr_ae (ae_of_all _ fun p => by
        by_cases h' : p.2 ∈ T
        · have : h i p = p.1 i := indicator_of_mem (show p ∈ Prod.snd ⁻¹' T from h') _
          simp only [this, indicator_of_mem h']
        · have : h i p = 0 := indicator_of_notMem (show p ∉ Prod.snd ⁻¹' T from h') _
          simp only [this, indicator_of_notMem h'])
    have heqi : ∀ j, ∫ p, h j p ∂μ = ∫ p, h i p ∂μ := by
      intro j
      rw [← hsym (h i) (hhm i) (Equiv.swap i j)]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      show h j p = h i (p.1 ∘ Equiv.swap i j, p.2)
      by_cases h' : p.2 ∈ T <;> simp [hh, indicator_apply, h']
    have hsum : ∑ j, ∫ p, h j p ∂μ = N * ∫ p, T.indicator x p.2 ∂μ := by
      rw [← integral_finsetSum _ fun j _ => hhi j, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hμx] with p hp
      by_cases h' : p.2 ∈ T
      · have a : ∀ j, h j p = p.1 j := fun j =>
          indicator_of_mem (show p ∈ Prod.snd ⁻¹' T from h') _
        simp only [a, indicator_of_mem h']
        rw [← hp, avg, mul_div_cancel₀ _ hNr.ne']
      · have a : ∀ j, h j p = 0 := fun j =>
          indicator_of_notMem (show p ∉ Prod.snd ⁻¹' T from h') _
        simp only [a, indicator_of_notMem h', Finset.sum_const_zero, mul_zero]
    rw [Finset.sum_congr rfl fun j _ => heqi j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    have h2 := integral_map (μ := μ) measurable_snd.aemeasurable (f := T.indicator x)
      (hxm.indicator hT).aestronglyMeasurable
    rw [hμ2] at h2
    rw [e0, h2]
    exact mul_left_cancel₀ hNr.ne' hsum
  -- the main term of a deviation
  have hmain : ∀ d, 0 ≤ d → ∫ s in Ioc (0:ℝ) 1, {s | Q s < d}.indicator (fun s => x s - d) s
      ≤ k := by
    intro d hd
    set A := {s | s ∈ Ioc (0:ℝ) 1 ∧ Q s < d} with hA
    have hAm : MeasurableSet A := measurableSet_Ioc.inter (measurableSet_lt hQm measurable_const)
    have e : ∫ s in Ioc (0:ℝ) 1, {s | Q s < d}.indicator (fun s => x s - d) s
        = ∫ s, A.indicator (fun s => x s - d) s := by
      rw [← integral_indicator measurableSet_Ioc, indicator_indicator]
      rfl
    rw [e]
    set q := sSup (insert 0 A) with hq
    have hbdd : BddAbove (insert (0:ℝ) A) := ⟨1, fun s hs => by
      rcases hs with rfl | hs
      · exact zero_le_one
      · exact hs.1.2⟩
    have hq0' : 0 ≤ q := le_csSup hbdd (mem_insert _ _)
    have hq1 : q ≤ 1 := csSup_le (insert_nonempty _ _) fun s hs => by
      rcases hs with rfl | hs
      · exact zero_le_one
      · exact hs.1.2
    have hbelow : ∀ s ∈ Ioo 0 q, s ∈ A := by
      intro s hs
      obtain ⟨t, ht, hst⟩ := exists_lt_of_lt_csSup (insert_nonempty _ _) hs.2
      rcases ht with rfl | ht
      · exact absurd hst (not_lt.2 hs.1.le)
      have hsI : s ∈ Ioc (0:ℝ) 1 := ⟨hs.1, hst.le.trans ht.1.2⟩
      exact ⟨hsI, lt_of_le_of_lt (hQmono (hIocI _ hsI) (hIocI _ ht.1) hst.le) ht.2⟩
    have hae : (A : Set ℝ) =ᵐ[volume] Ioc 0 q := by
      have h1 : A \ Ioc 0 q = ∅ := diff_eq_empty.2 fun s (hs : s ∈ A) =>
        (⟨hs.1.1, le_csSup hbdd (mem_insert_of_mem _ hs)⟩ : s ∈ Ioc 0 q)
      have h2 : Ioc 0 q \ A ⊆ {q} := fun s hs => by
        rcases hs.1.2.eq_or_lt with h | h
        · exact h
        · exact absurd (hbelow s ⟨hs.1.1, h⟩) hs.2
      refine ae_eq_set.2 ⟨by rw [h1, measure_empty], measure_mono_null h2 (by simp)⟩
    have e2 : ∫ s, A.indicator (fun s => x s - d) s = Phi ν V q - d * q := by
      rw [integral_indicator hAm, setIntegral_congr_set hae, ← intervalIntegral.integral_of_le hq0',
        intervalIntegral.integral_sub (qf_int hV _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
      rfl
    rw [e2]
    rcases hq0'.eq_or_lt with h | h
    · rw [← h, Phi_zero, mul_zero, sub_zero]; exact hk.le
    have hlim : ∀ᶠ s in 𝓝[<] q, Phi ν V s - d * s ≤ k := by
      filter_upwards [Ioo_mem_nhdsLT h] with s hs
      have h2 := (hbelow s hs).2
      rw [hQd, Qp, div_lt_iff₀ hs.1] at h2
      have := le_max_left (Phi ν V s - k) 0
      linarith
    exact le_of_tendsto (((Phi_cont hV).sub (continuous_const.mul continuous_id)).continuousWithinAt
      (s := Iio q) (x := q)) hlim
  -- the small term: the price has no atom above zero
  have hsmall : ∀ d, (volume.restrict (Ioc (0:ℝ) 1)).real
      {s | 0 < Q s ∧ d - ε ≤ Q s ∧ Q s ≤ d} ≤ ε / k := by
    intro d
    set E := {s | s ∈ Ioc (0:ℝ) 1 ∧ 0 < Q s ∧ d - ε ≤ Q s ∧ Q s ≤ d} with hE
    have e : (volume.restrict (Ioc (0:ℝ) 1)).real {s | 0 < Q s ∧ d - ε ≤ Q s ∧ Q s ≤ d}
        = volume.real E := by
      rw [measureReal_def, measureReal_def, Measure.restrict_apply']
      · congr 2
        ext s
        simp only [mem_inter_iff, mem_setOf_eq, hE, and_comm]
      · exact measurableSet_Ioc
    rw [e]
    have hpos : ∀ s ∈ E, q0 < s := fun s hs => by
      by_contra h
      rw [hE] at hs
      exact absurd hs.2.1 (by rw [hQbel s (not_lt.1 h)]; exact lt_irrefl _)
    rcases E.eq_empty_or_nonempty with h | ⟨s0, hs0⟩
    · rw [h]; simpa using div_nonneg hε.le hk.le
    have hbdd : BddBelow E := ⟨0, fun s hs => hs.1.1.le⟩
    set a := sInf E with ha
    have hsub : E ⊆ Icc a (a + ε / k) := by
      intro t ht
      refine ⟨csInf_le hbdd ht, ?_⟩
      have h2 : t - ε / k ≤ a := by
        refine le_csInf ⟨s0, hs0⟩ fun s hs => ?_
        rcases le_or_gt t s with hts | hts
        · have := div_nonneg hε.le hk.le
          linarith
        have h3 := Qp_growth hsupp hk h0 heq hle hgt (hpos s hs).le hts.le ht.1.2
        rw [← hQd] at h3
        have h4 : k * (t - s) ≤ ε := by linarith [ht.2.2.2, hs.2.2.1]
        have h5 : t - s ≤ ε / k := by
          rw [le_div_iff₀ hk, mul_comm]; exact h4
        linarith
      linarith
    refine (measureReal_mono hsub (by simp)).trans (le_of_eq ?_)
    rw [Real.volume_real_Icc_of_le (by
      have := div_nonneg hε.le hk.le
      linarith)]
    ring
  -- deviations do not pay
  have hdev : ∀ i, ∀ d ∈ Icc 0 V,
      ∫ z, pay i z.1 (Function.update z.2 i d) ∂σ ≤ k + ε + V * (ε / k) := by
    intro i d hd
    have hfm : Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) =>
        pay i z.1 (Function.update z.2 i d) := by
      have hup : Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) => Function.update z.2 i d := by
        refine measurable_pi_iff.2 fun j => ?_
        by_cases hj : j = i
        · subst hj; simp
        · simp only [Function.update_of_ne hj]
          exact (measurable_pi_apply j).comp measurable_snd
      exact ((measurable_share i).comp hup).mul
        (((measurable_pi_apply i).comp measurable_fst).sub ((measurable_pi_apply i).comp hup))
    have hb : ∀ w, ∃ C, ∀ᵐ p ∂μ, |pay i (g w p).1 (Function.update (g w p).2 i d)| ≤ C := by
      intro w
      refine ⟨V + V, ?_⟩
      filter_upwards [hae_v] with p hpv
      simp only [hg, pay, abs_mul, Function.update_self]
      rw [abs_of_nonneg (share_nonneg _ _)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (share_le_one _ _)).trans ?_
      have a := hpv i
      exact abs_le.2 ⟨by linarith [a.1, hd.2], by linarith [a.2, hd.1]⟩
    obtain ⟨e, ei⟩ := hI _ hfm hb
    rw [e]
    have hbound : ∀ (B : (Fin N → ℝ) × ℝ → ℝ), Integrable B μ →
        (∀ w, ∀ᵐ p ∂μ, pay i (g w p).1 (Function.update (g w p).2 i d) ≤ B p) →
        ∑ w, ∫ p, wt w p * pay i (g w p).1 (Function.update (g w p).2 i d) ∂μ
          ≤ ∫ p, B p ∂μ := by
      intro B hB h
      have hwB : ∀ w, Integrable (fun p => wt w p * B p) μ := by
        intro w
        refine hB.bdd_mul (c := 1) (hwm w).aestronglyMeasurable (ae_of_all _ fun p => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (share_nonneg _ _ : 0 ≤ wt w p)]
        exact share_le_one _ _
      refine (Finset.sum_le_sum (g := fun w => ∫ p, wt w p * B p ∂μ) fun w _ =>
        integral_mono_ae (ei w) (hwB w) ?_).trans (le_of_eq ?_)
      · filter_upwards [h w] with p hp
        exact mul_le_mul_of_nonneg_left hp (share_nonneg _ _)
      · rw [← integral_finsetSum _ fun w _ => hwB w]
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        show ∑ w, wt w p * B p = B p
        rw [← Finset.sum_mul, hsw, one_mul]
    have hind : ∀ (T : Set ℝ), MeasurableSet T →
        Integrable (fun p : (Fin N → ℝ) × ℝ => T.indicator (fun _ => p.1 i) p.2) μ ∧
        Integrable (fun p : (Fin N → ℝ) × ℝ => T.indicator (fun _ => (1:ℝ)) p.2) μ ∧
        ∫ p, T.indicator (fun _ => (1:ℝ)) p.2 ∂μ
          = (volume.restrict (Ioc (0:ℝ) 1)).real T := by
      intro T hT
      have a1 : Integrable (fun p : (Fin N → ℝ) × ℝ => T.indicator (fun _ => p.1 i) p.2) μ := by
        have e : (fun p : (Fin N → ℝ) × ℝ => T.indicator (fun _ => p.1 i) p.2)
            = (Prod.snd ⁻¹' T).indicator fun p : (Fin N → ℝ) × ℝ => p.1 i := by
          rfl
        rw [e]
        refine Integrable.indicator ?_ (measurable_snd hT)
        refine hint _ ((measurable_pi_apply i).comp measurable_fst) V ?_
        filter_upwards [hae_v] with p hp
        rw [abs_of_nonneg (hp i).1]; exact (hp i).2
      have e : (fun p : (Fin N → ℝ) × ℝ => T.indicator (fun _ => (1:ℝ)) p.2)
          = (Prod.snd ⁻¹' T).indicator 1 := by
        rfl
      refine ⟨a1, ?_, ?_⟩
      · rw [e]; exact (integrable_const (1:ℝ)).indicator (measurable_snd hT)
      · rw [e, integral_indicator_one (measurable_snd hT), ← hμ2, measureReal_def,
          measureReal_def, Measure.map_apply measurable_snd hT]
    have hg1 : ∀ w (p : (Fin N → ℝ) × ℝ), (g w p).1 = p.1 := fun w p => rfl
    have hg2 : ∀ w (p : (Fin N → ℝ) × ℝ), (g w p).2 = bids w (Q p.2) ε := fun w p => rfl
    rcases hd.1.eq_or_lt with hd0 | hd0
    · set T := {s | Q s ≤ 0} with hT
      have hTm : MeasurableSet T := measurableSet_le hQm measurable_const
      obtain ⟨a1, -, -⟩ := hind T hTm
      refine (hbound _ a1 fun w => ?_).trans ?_
      · filter_upwards [hae_v, hae_s] with p hp hs
        rw [hg1, hg2, ← hd0]
        refine (dev_bound0 hN i w p.1 hp (hQ0 _ hs) hε).trans (le_of_eq ?_)
        simp only [indicator_apply, hT, mem_setOf_eq]
      rw [hrank i T hTm]
      have e2 : ∫ s in Ioc (0:ℝ) 1, T.indicator x s = k := by
        have e3 : T ∩ Ioc (0:ℝ) 1 = Ioc 0 q0 := by
          ext s
          simp only [hT, mem_inter_iff, mem_setOf_eq, mem_Ioc]
          constructor
          · rintro ⟨h, hs0, hs1⟩
            refine ⟨hs0, not_lt.1 fun hlt => ?_⟩
            have := Qp_growth hsupp hk h0 heq hle hgt le_rfl hlt.le hs1
            rw [← hQd, hQbel q0 le_rfl] at this
            have := mul_pos hk (sub_pos.2 hlt)
            linarith
          · rintro ⟨hs0, hs1⟩
            exact ⟨(hQbel s hs1).le, hs0, hs1.trans h1.le⟩
        rw [integral_indicator hTm, Measure.restrict_restrict hTm, e3,
          ← intervalIntegral.integral_of_le h0.le]
        exact heq
      rw [e2]
      have := mul_nonneg hV (div_nonneg hε.le hk.le)
      linarith
    · set T := {s | Q s < d} with hT
      set T' := {s | 0 < Q s ∧ d - ε ≤ Q s ∧ Q s ≤ d} with hT'
      have hTm : MeasurableSet T := measurableSet_lt hQm measurable_const
      have hT'm : MeasurableSet T' := by
        have m1 : MeasurableSet {s | (0:ℝ) < Q s} := measurableSet_lt measurable_const hQm
        have m2 : MeasurableSet {s | d - ε ≤ Q s} := measurableSet_le measurable_const hQm
        have m3 : MeasurableSet {s | Q s ≤ d} := measurableSet_le hQm measurable_const
        exact m1.inter (m2.inter m3)
      obtain ⟨a1, a2, -⟩ := hind T hTm
      obtain ⟨-, b2, b3⟩ := hind T' hT'm
      have c1 : Integrable (fun p : (Fin N → ℝ) × ℝ => T.indicator (fun _ => p.1 i) p.2
          - d * T.indicator (fun _ => (1:ℝ)) p.2) μ := a1.sub (a2.const_mul d)
      have c2 : Integrable (fun p : (Fin N → ℝ) × ℝ => (T.indicator (fun _ => p.1 i) p.2
          - d * T.indicator (fun _ => (1:ℝ)) p.2) + ε) μ := c1.add (integrable_const _)
      have c3 : Integrable (fun p : (Fin N → ℝ) × ℝ => V * T'.indicator (fun _ => (1:ℝ)) p.2) μ :=
        b2.const_mul V
      have c4 : Integrable (fun p : (Fin N → ℝ) × ℝ => (T.indicator (fun _ => p.1 i) p.2
          - d * T.indicator (fun _ => (1:ℝ)) p.2) + ε
          + V * T'.indicator (fun _ => (1:ℝ)) p.2) μ := c2.add c3
      refine (hbound _ c4 fun w => ?_).trans ?_
      · filter_upwards [hae_v, hae_s] with p hp hs
        rw [hg1, hg2]
        refine (dev_bound hN i w p.1 hp (hQ0 _ hs) hε hd hd0).trans (le_of_eq ?_)
        simp only [indicator_apply, hT, hT', mem_setOf_eq]
        split <;> split <;> ring
      rw [integral_add c2 c3, integral_add c1 (integrable_const _), integral_sub a1 (a2.const_mul d),
        integral_const_mul, integral_const_mul, b3, integral_const, (hind T hTm).2.2, hrank i T hTm]
      have e2 : (∫ s in Ioc (0:ℝ) 1, T.indicator x s)
          - d * (volume.restrict (Ioc (0:ℝ) 1)).real T
          = ∫ s in Ioc (0:ℝ) 1, T.indicator (fun s => x s - d) s := by
        have i1 : IntegrableOn x (Ioc (0:ℝ) 1) := (qf_int hV 0 1).1
        have i2 : IntegrableOn (fun _ : ℝ => d) (Ioc (0:ℝ) 1) :=
          integrableOn_const (by simp)
        have e4 : (volume.restrict (Ioc (0:ℝ) 1)).real T
            = ∫ s in Ioc (0:ℝ) 1, T.indicator (fun _ => (1:ℝ)) s :=
          (integral_indicator_one hTm).symm
        rw [e4, ← integral_const_mul]
        have i3 : IntegrableOn (fun s => d * T.indicator (fun _ => (1:ℝ)) s) (Ioc (0:ℝ) 1) :=
          (Integrable.indicator (integrableOn_const (C := (1:ℝ)) (by simp)) hTm).const_mul d
        rw [← integral_sub (Integrable.indicator i1 hTm) i3]
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        simp only [indicator_apply]
        split <;> ring
      have h5 := hmain d hd.1
      rw [← hT] at h5
      have h6 := mul_le_mul_of_nonneg_left (hsmall d) hV
      rw [← hT'] at h6
      simp only [probReal_univ, one_smul]
      linarith
  refine ⟨σ, ⟨hprob, hfstσ, hbidsσ, fun i d hd => ?_⟩, ?_⟩
  · rw [hu]
    refine (hdev i d hd).trans ?_
    rw [le_div_iff₀ hNr]
    have e : (k + ε + V * (ε / k)) * N = N * k + ε * (D - 1) := by
      rw [hD]; field_simp; ring
    rw [e]
    have : ε * (D - 1) = ε * D - ε := by ring
    linarith
  · have hrm : Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) => top z.2 :=
      measurable_top.comp measurable_snd
    have hb : ∀ w, ∃ C, ∀ᵐ p ∂μ, |top (g w p).2| ≤ C := by
      intro w
      refine ⟨V, ?_⟩
      filter_upwards [hbidsok w] with p hp
      simp only [hg]
      rw [abs_of_nonneg (top_mem hp).1]; exact (top_mem hp).2
    obtain ⟨e, ei⟩ := hI _ hrm hb
    have hrev : revenue σ = R + ε := by
      unfold revenue
      rw [e, ← integral_finsetSum _ fun w _ => ei w]
      have : ∀ p : (Fin N → ℝ) × ℝ, ∑ w, wt w p * top (g w p).2 = Q p.2 + ε := fun p => by
        simp only [hg, top_bids _ _ hε]
        rw [← Finset.sum_mul, hsw, one_mul]
      rw [integral_congr_ae (ae_of_all _ this), integral_add hQi (integrable_const _), hEQ,
        integral_const]
      simp
    rw [hrev]
    linarith

end Upper

/-! ## The guarantee -/

section Main

variable {N : ℕ} [NeZero N] {V : ℝ} {π : Measure (Fin N → ℝ)} [IsProbabilityMeasure π]

/-- The guarantee at a positive root of `E max v - N K = R(K)`. -/
theorem guarantee_eq_of_root (hN : 2 ≤ N) (hv : Supported V π) (hex : Exchangeable π) {K : ℝ}
    (hK : 0 < K) (hroot : mN π - N * K = Ry V π K) : guarantee V π = Ry V π K := by
  set ν := avgLaw π with hν
  have hsupp : ∀ᵐ z ∂ν, z ∈ Icc 0 V := avgLaw_supp hv
  have hNr : (0:ℝ) < N := Nat.cast_pos.2 (by omega)
  have hR0 : 0 ≤ Ry V π K := Rf_nonneg hsupp K
  have hmN : 0 < mN π := by
    have := mul_pos hNr hK
    linarith
  have hm : 0 < mean ν := mean_pos hv hmN
  have hmM : mean ν ≤ mN π := mean_le_mN hv
  have hMn : mN π ≤ N * mean ν := mN_le hv
  have hKm : K ≤ mean ν := by
    by_contra h
    have h1 : Ry V π K = 0 := Rf_of_mean_le hsupp (not_le.1 h).le
    have h2 := mul_lt_mul_of_pos_left (not_le.1 h) hNr
    linarith
  obtain ⟨k1, hk1, hk1K, hslack⟩ := slack_near hsupp hNr hm hmM hK hroot
  have hex' : ∀ k, k1 ≤ k → k < K → ∃ σ, IsBCCE V π σ ∧ revenue σ ≤ mN π - N * k := by
    intro k h1 h2
    exact exists_equilibrium hN hv hex (hk1.trans_le h1) (h2.trans_le hKm) (hslack k h1 h2)
  have hlow : ∀ r ∈ revenue '' {σ | IsBCCE V π σ}, Ry V π K ≤ r := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact lower_bound hN hv hσ hK hroot
  have hbdd : BddBelow (revenue '' {σ | IsBCCE V π σ}) := ⟨_, hlow⟩
  have hne : (revenue '' {σ | IsBCCE V π σ}).Nonempty := by
    obtain ⟨σ, hσ, -⟩ := hex' k1 le_rfl hk1K
    exact ⟨_, σ, hσ, rfl⟩
  refine le_antisymm ?_ (le_csInf hne hlow)
  refine le_of_forall_pos_le_add fun η hη => ?_
  set k := max k1 (K - η / N) with hk
  have h2 : k < K := max_lt hk1K (by have := div_pos hη hNr; linarith)
  obtain ⟨σ, hσ, hrev⟩ := hex' k (le_max_left _ _) h2
  refine (csInf_le hbdd ⟨σ, hσ, rfl⟩).trans (hrev.trans ?_)
  have h3 : N * (K - η / N) ≤ N * k := mul_le_mul_of_nonneg_left (le_max_right _ _) hNr.le
  rw [mul_sub, mul_div_cancel₀ _ hNr.ne'] at h3
  linarith

/-- **The exact revenue guarantee of a first-price auction with learning bidders, for every
exchangeable prior on `[0,V]^N`.** `K` solves `E max v - N K = R(K)`, where `R` is the revenue
function of the law of the average value; `K` is positive unless the values are zero; the
guarantee is `R(K)`, and every other positive root gives the same value. -/
theorem revenue_guarantee (hN : 2 ≤ N) (hv : Supported V π) (hex : Exchangeable π) :
    ∃ K : ℝ, 0 ≤ K ∧ mN π - N * K = Ry V π K ∧ guarantee V π = Ry V π K ∧
      (0 < mN π → 0 < K) ∧ (∀ K', 0 < K' → mN π - N * K' = Ry V π K' → K' = K) := by
  set ν := avgLaw π with hν
  have hsupp : ∀ᵐ z ∂ν, z ∈ Icc 0 V := avgLaw_supp hv
  have hNr : (0:ℝ) < N := Nat.cast_pos.2 (by omega)
  have hmN0 : 0 ≤ mN π := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hv] with v h using (top_mem h).1
  rcases hmN0.eq_or_lt with h0 | hpos
  · have hm : mean ν = 0 := by
      have h1 := mean_le_mN hv
      rw [← hν, ← h0] at h1
      exact le_antisymm h1 (mean_nonneg hsupp)
    have hR : ∀ k, 0 ≤ k → Ry V π k = 0 := fun k hk => Rf_of_mean_le hsupp (hm ▸ hk)
    have htop : ∀ᵐ v ∂π, top v = 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae ?_ (int_top hv)).1 h0.symm
      filter_upwards [hv] with v h using (top_mem h).1
    have hzero : ∀ᵐ v ∂π, v = 0 := by
      filter_upwards [hv, htop] with v h1 h2
      funext i
      exact le_antisymm ((le_top v i).trans_eq h2) (h1 i).1
    have hV : 0 ≤ V := V_nonneg hsupp
    have hpm : Measurable fun v : Fin N → ℝ => (v, (0 : Fin N → ℝ)) :=
      measurable_id.prodMk measurable_const
    set σ := π.map (fun v => (v, (0 : Fin N → ℝ))) with hσd
    have hb0 : ∀ᵐ z ∂σ, z.1 = 0 ∧ z.2 = 0 := by
      refine (ae_map_iff hpm.aemeasurable ?_).2 ?_
      · exact (measurable_fst (measurableSet_singleton (0 : Fin N → ℝ))).inter
          (measurable_snd (measurableSet_singleton (0 : Fin N → ℝ)))
      · filter_upwards [hzero] with v h using ⟨h, rfl⟩
    have hσ : IsBCCE V π σ := by
      refine ⟨⟨by rw [hσd, Measure.map_apply hpm MeasurableSet.univ]; simp⟩, ?_, ?_, ?_⟩
      · rw [hσd, Measure.map_map measurable_fst hpm]
        exact Measure.map_id
      · filter_upwards [hb0] with z hz i
        rw [hz.2]; exact ⟨le_rfl, hV⟩
      · intro i d hd
        have e1 : ∫ z, pay i z.1 z.2 ∂σ = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [hb0] with z hz
          simp [pay, hz.1, hz.2]
        rw [e1]
        refine integral_nonpos_of_ae ?_
        filter_upwards [hb0] with z hz
        show pay i z.1 (Function.update z.2 i d) ≤ 0
        rw [pay, hz.1, Function.update_self, Pi.zero_apply, zero_sub]
        exact mul_nonpos_of_nonneg_of_nonpos (share_nonneg _ _) (neg_nonpos.2 hd.1)
    have hrev : revenue σ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hb0] with z hz
      rw [hz.2]
      exact le_antisymm (top_le fun _ => le_rfl) (le_top (0 : Fin N → ℝ) 0)
    have hg : guarantee V π = 0 := by
      have hlow : ∀ r ∈ revenue '' {σ | IsBCCE V π σ}, (0:ℝ) ≤ r := by
        rintro _ ⟨τ, hτ, rfl⟩
        refine integral_nonneg_of_ae ?_
        filter_upwards [hτ.bids] with z hz using (top_mem hz).1
      exact le_antisymm (csInf_le ⟨0, hlow⟩ ⟨σ, hσ, hrev⟩)
        (le_csInf ⟨0, σ, hσ, hrev⟩ hlow)
    refine ⟨0, le_rfl, ?_, ?_, fun h => absurd h (by rw [← h0]; exact lt_irrefl _),
      fun K' hK' h => ?_⟩
    · rw [hR 0 le_rfl, mul_zero, sub_zero, h0]
    · rw [hR 0 le_rfl, hg]
    · rw [hR K' hK'.le, ← h0, zero_sub, neg_eq_zero] at h
      exact absurd h (mul_pos hNr hK').ne'
  · have hm : 0 < mean ν := mean_pos hv hpos
    obtain ⟨K, hK, hroot⟩ := root_exists hsupp hNr hm (mean_le_mN hv) (mN_le hv)
    have hg := guarantee_eq_of_root hN hv hex hK hroot
    refine ⟨K, hK.le, hroot, hg, fun _ => hK, fun K' hK' h' => ?_⟩
    have hg' := guarantee_eq_of_root hN hv hex hK' h'
    have h1 : (N:ℝ) * K' = N * K := by
      have a : mN π - N * K = Ry V π K := hroot
      rw [← hg] at a
      rw [← hg'] at h'
      linarith
    exact mul_left_cancel₀ hNr.ne' h1

end Main

/-! ## An example: two bidders who both have value 1

The guarantee is `1 - 2/e`. So equilibria exist, and bidding zero is not one of them. -/

section Example

theorem example_two_bidders :
    guarantee 1 (Measure.dirac (fun _ : Fin 2 => (1:ℝ))) = 1 - 2 * Real.exp (-1) := by
  set π := Measure.dirac (fun _ : Fin 2 => (1:ℝ)) with hπ
  have htop : top (fun _ : Fin 2 => (1:ℝ)) = 1 :=
    le_antisymm (top_le fun _ => le_rfl) (le_top (fun _ : Fin 2 => (1:ℝ)) 0)
  have havg : avg (fun _ : Fin 2 => (1:ℝ)) = 1 := by simp [avg]
  have hv : Supported 1 π := by
    unfold Supported
    rw [hπ, ae_dirac_eq]
    exact fun i => ⟨zero_le_one, le_rfl⟩
  have hex : Exchangeable π := fun e => by
    rw [hπ, Measure.map_dirac' (f := fun v : Fin 2 → ℝ => v ∘ e)
      (measurable_pi_iff.2 fun j => measurable_pi_apply (e j))]
    rfl
  have hν : avgLaw π = Measure.dirac 1 := by
    rw [avgLaw, hπ, Measure.map_dirac' measurable_avg, havg]
  have hsupp : ∀ᵐ z ∂Measure.dirac (1:ℝ), z ∈ Icc (0:ℝ) 1 := by
    rw [ae_dirac_eq]; exact ⟨zero_le_one, le_rfl⟩
  have hmN : mN π = 1 := by rw [mN, hπ, integral_dirac, htop]
  have hq : ∀ s ∈ Ioc (0:ℝ) 1, qf (Measure.dirac 1) 1 s = 1 := by
    intro s hs
    have h1 := qf_mem (ν := Measure.dirac 1) (V := 1) zero_le_one s
    refine le_antisymm h1.2 (le_of_not_gt fun h => ?_)
    have h2 := (qf_le_iff hsupp hs h1).1 le_rfl
    have h3 : cdf (Measure.dirac (1:ℝ)) (qf (Measure.dirac 1) 1 s) = 0 := by
      rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
        indicator_of_notMem (show (1:ℝ) ∉ Iic (qf (Measure.dirac 1) 1 s) from not_le.2 h)]
      rfl
    rw [h3] at h2
    exact absurd hs.1 (not_lt.2 h2)
  have hΦ : ∀ q ∈ Icc (0:ℝ) 1, Phi (Measure.dirac 1) 1 q = q := by
    intro q hq'
    unfold Phi
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (1:ℝ)) (ae_of_all _ fun s hs => ?_)]
    · simp
    rw [uIoc_of_le hq'.1] at hs
    exact hq s ⟨hs.1, hs.2.trans hq'.2⟩
  set K := Real.exp (-1) with hK
  have hK0 : 0 < K := Real.exp_pos _
  have hK1 : K < 1 := by rw [hK, Real.exp_lt_one_iff]; norm_num
  have hlog : Real.log K = -1 := Real.log_exp _
  have hR : Ry 1 π K = 1 - 2 * K := by
    have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
    have h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
    have hKI : K ∈ Icc (0:ℝ) 1 := ⟨hK0.le, hK1.le⟩
    unfold Ry Rf
    rw [hν, ← intervalIntegral.integral_add_adjacent_intervals (Qp_int hsupp hK0.le h01 hKI)
      (Qp_int hsupp hK0.le hKI h11)]
    have a : ∫ q in (0:ℝ)..K, Qp (Measure.dirac 1) 1 K q = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun q hq' => ?_,
        intervalIntegral.integral_zero]
      rw [Set.uIcc_of_le hK0.le] at hq'
      simp only [Qp]
      rw [hΦ q ⟨hq'.1, hq'.2.trans hK1.le⟩, max_eq_right (by linarith [hq'.2]), zero_div]
    have b : ∫ q in K..1, Qp (Measure.dirac 1) 1 K q = ∫ q in K..1, (1 - K * q⁻¹) := by
      refine intervalIntegral.integral_congr fun q hq' => ?_
      rw [Set.uIcc_of_le hK1.le] at hq'
      have hq0 : 0 < q := hK0.trans_le hq'.1
      simp only [Qp]
      rw [hΦ q ⟨hq0.le, hq'.2⟩, max_eq_left (by linarith [hq'.1]), sub_div, div_self hq0.ne',
        div_eq_mul_inv]
    rw [a, b, intervalIntegral.integral_sub intervalIntegrable_const
      ((inv_int hsupp hK0 hK1.le).const_mul K), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, int_inv hsupp hK0 hK1.le, hlog]
    simp
    ring
  have hroot : mN π - (2:ℕ) * K = Ry 1 π K := by rw [hmN, hR]; norm_num
  rw [guarantee_eq_of_root (le_refl 2) hv hex hK0 hroot, hR]

end Example

end B59

namespace B59

/-! ## Attainment: only common values reach Zhang's bound

`eta` is the common marginal law of the values, assumed atomless (the paper assumes a density). -/

section Attain

variable {V : ℝ} {η : Measure ℝ} [IsProbabilityMeasure η] [NullSingletonClass η]

lemma cdf_qf (hsupp : ∀ᵐ z ∂η, z ∈ Icc 0 V) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) :
    cdf η (qf η V s) = s := by
  have hV := V_nonneg hsupp
  have hm := qf_mem (ν := η) hV s
  refine le_antisymm ?_ ((qf_le_iff hsupp hs hm).1 le_rfl)
  have hat : cdf η (qf η V s) = η.real (Iio (qf η V s)) := by
    rw [cdf_eq_real, measureReal_congr Iio_ae_eq_Iic]
  rcases hm.1.eq_or_lt with h | h
  · have h0 : η.real (Iio (qf η V s)) = 0 := by
      rw [measureReal_def, measure_mono_null (t := {z | ¬ z ∈ Icc 0 V}) (fun z hz hz' => ?_)
        (ae_iff.1 hsupp), ENNReal.toReal_zero]
      rw [← h] at hz
      exact absurd hz'.1 (not_le.2 hz)
    rw [hat, h0]; exact hs.1.le
  · have hcont : ContinuousAt (cdf η) (qf η V s) := by
      refine (monotone_cdf η).continuousAt_iff_leftLim_eq_rightLim.2 ?_
      rw [StieltjesFunction.rightLim_eq]
      have h1 := (cdf η).measure_singleton (qf η V s)
      rw [measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero, sub_nonpos] at h1
      exact le_antisymm ((monotone_cdf η).leftLim_le le_rfl) h1
    have hlim : ∀ᶠ z in 𝓝[<] (qf η V s), cdf η z ≤ s := by
      filter_upwards [Ioo_mem_nhdsLT h] with z hz
      refine le_of_not_gt fun hc => ?_
      exact absurd ((qf_le_iff hsupp hs ⟨hz.1.le, hz.2.le.trans hm.2⟩).2 hc.le) (not_le.2 hz.2)
    exact le_of_tendsto hcont.continuousWithinAt hlim

lemma qf_cdf (hsupp : ∀ᵐ z ∂η, z ∈ Icc 0 V) : ∀ᵐ x ∂η, qf η V (cdf η x) = x := by
  have hV := V_nonneg hsupp
  have hm : Measurable (qf η V) := (qf_mono hV).measurable
  have h : ∀ᵐ x ∂(volume.restrict (Ioc (0:ℝ) 1)).map (qf η V), qf η V (cdf η x) = x := by
    refine (ae_map_iff hm.aemeasurable ?_).2 ?_
    · exact measurableSet_eq_fun (hm.comp (monotone_cdf η).measurable) measurable_id
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [cdf_qf hsupp hs]
  rwa [map_qf hsupp] at h

/-- The bathtub bound: the values on an event of probability `p` add up to at least `Phi p`,
with equality only if the event is `{X ≤ x(p)}`. -/
lemma bathtub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hsupp : ∀ᵐ z ∂η, z ∈ Icc 0 V) {X : Ω → ℝ} (hX : Measurable X) (hlaw : P.map X = η)
    {A : Set Ω} (hA : MeasurableSet A) {p : ℝ} (hp : p ∈ Ioc (0:ℝ) 1) (hPA : P.real A = p) :
    Phi η V p ≤ ∫ ω, A.indicator X ω ∂P ∧
      (∫ ω, A.indicator X ω ∂P ≤ Phi η V p → ∀ᵐ ω ∂P, ω ∈ A ↔ X ω ≤ qf η V p) := by
  have hV := V_nonneg hsupp
  set t := qf η V p with ht
  set B := X ⁻¹' Iic t with hB
  have hBm : MeasurableSet B := hX measurableSet_Iic
  have hXs : ∀ᵐ ω ∂P, X ω ∈ Icc 0 V := by
    rw [← hlaw] at hsupp; exact ae_of_ae_map hX.aemeasurable hsupp
  have hXi : Integrable X P := Integrable.of_bound hX.aestronglyMeasurable V (by
    filter_upwards [hXs] with ω h
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2)
  have hPB : P.real B = p := by
    rw [hB, measureReal_def, ← Measure.map_apply hX measurableSet_Iic, hlaw, ← measureReal_def,
      ← cdf_eq_real, ht, cdf_qf hsupp hp]
  have hEB : ∫ ω, B.indicator X ω ∂P = Phi η V p := by
    have hm : Measurable (qf η V) := (qf_mono hV).measurable
    have hid : Measurable ((Iic t).indicator (id : ℝ → ℝ)) :=
      measurable_id.indicator measurableSet_Iic
    have h1 : ∫ ω, B.indicator X ω ∂P = ∫ x, (Iic t).indicator id x ∂η := by
      rw [← hlaw, integral_map hX.aemeasurable hid.aestronglyMeasurable]
      rfl
    have h2 : ∫ x, (Iic t).indicator id x ∂η
        = ∫ s in Ioc (0:ℝ) 1, (Iic t).indicator id (qf η V s) := by
      have := integral_map (μ := volume.restrict (Ioc (0:ℝ) 1)) hm.aemeasurable
        (f := (Iic t).indicator id) hid.aestronglyMeasurable
      rwa [map_qf hsupp] at this
    have h3 : ∫ s in Ioc (0:ℝ) 1, (Iic t).indicator id (qf η V s)
        = ∫ s in Ioc (0:ℝ) 1, (Ioc 0 p).indicator (qf η V) s := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      have e : qf η V s ≤ t ↔ s ≤ p := by
        rw [qf_le_iff hsupp hs (qf_mem hV p), ← ht, ht, cdf_qf hsupp hp]
      by_cases h : s ≤ p
      · rw [indicator_of_mem (show qf η V s ∈ Iic t from e.2 h),
          indicator_of_mem (show s ∈ Ioc 0 p from ⟨hs.1, h⟩)]
        rfl
      · rw [indicator_of_notMem (show qf η V s ∉ Iic t from fun c => h (e.1 c)),
          indicator_of_notMem (show s ∉ Ioc 0 p from fun c => h c.2)]
    rw [h1, h2, h3, setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right (Ioc_subset_Ioc_right hp.2), Phi,
      intervalIntegral.integral_of_le hp.1.le]
  set D := fun ω => (A.indicator X ω - B.indicator X ω)
    - t * (A.indicator 1 ω - B.indicator 1 ω) with hD
  have h1i : ∀ C : Set Ω, MeasurableSet C → Integrable (C.indicator (1 : Ω → ℝ)) P :=
    fun C hC => (integrable_const (1:ℝ)).indicator hC
  have iAB : Integrable (fun ω => A.indicator X ω - B.indicator X ω) P :=
    (hXi.indicator hA).sub (hXi.indicator hBm)
  have i1 : Integrable (fun ω => t * (A.indicator (1 : Ω → ℝ) ω - B.indicator 1 ω)) P :=
    ((h1i A hA).sub (h1i B hBm)).const_mul t
  have hDi : Integrable D P := iAB.sub i1
  have hD0 : 0 ≤ D := fun ω => by
    have hm : ω ∈ B ↔ X ω ≤ t := Iff.rfl
    simp only [hD, Pi.zero_apply]
    by_cases a : ω ∈ A <;> by_cases b : X ω ≤ t <;>
      simp [indicator_apply, a, hm, b] <;> linarith
  have hED : ∫ ω, D ω ∂P = ∫ ω, A.indicator X ω ∂P - Phi η V p := by
    have e1 : ∫ ω, A.indicator (1 : Ω → ℝ) ω ∂P = p := by rw [integral_indicator_one hA, hPA]
    have e2 : ∫ ω, B.indicator (1 : Ω → ℝ) ω ∂P = p := by rw [integral_indicator_one hBm, hPB]
    rw [hD, integral_sub iAB i1, integral_sub (hXi.indicator hA) (hXi.indicator hBm),
      integral_const_mul, integral_sub (h1i A hA) (h1i B hBm), e1, e2, hEB]
    ring
  refine ⟨?_, fun hle => ?_⟩
  · have := integral_nonneg (μ := P) hD0
    linarith
  have h0 : ∫ ω, D ω ∂P = 0 :=
    le_antisymm (by linarith) (integral_nonneg hD0)
  have hne : ∀ᵐ ω ∂P, X ω ≠ t := by
    have : ∀ᵐ x ∂P.map X, x ≠ t := by rw [hlaw]; exact Measure.ae_ne η t
    exact ae_of_ae_map hX.aemeasurable this
  filter_upwards [(integral_eq_zero_iff_of_nonneg hD0 hDi).1 h0, hne] with ω h1 h2
  have hm : ω ∈ B ↔ X ω ≤ t := Iff.rfl
  simp only [hD, Pi.zero_apply] at h1
  by_cases a : ω ∈ A <;> by_cases b : X ω ≤ t <;>
    simp [indicator_apply, a, hm, b] at h1 ⊢
  · exact h2 (by linarith)
  · exact h2 (by linarith)

/-- If `u ≥ Phi(G(d)) - d G(d)` at every `d`, then the quantile of `G` lies above the price. -/
lemma price_le_quantile (hsupp : ∀ᵐ z ∂η, z ∈ Icc 0 V) {lam : Measure ℝ}
    [IsProbabilityMeasure lam] (hl : ∀ᵐ z ∂lam, z ∈ Icc 0 V) {u : ℝ}
    (hu : ∀ d ∈ Icc 0 V, Phi η V (cdf lam d) - d * cdf lam d ≤ u) :
    ∀ q ∈ Ioc (0:ℝ) 1, Qp η V u q ≤ qf lam V q := by
  intro q hq
  have hV := V_nonneg hsupp
  set d := qf lam V q with hd
  have hdm : d ∈ Icc 0 V := qf_mem hV q
  set g := cdf lam d with hg
  have hqg : q ≤ g := (qf_le_iff hl hq hdm).1 le_rfl
  have hg1 : g ≤ 1 := cdf_le_one _ _
  have h1 := hu d hdm
  rw [← hg] at h1
  have hsub := Phi_sub (ν := η) hV q g
  have hmono : (g - q) * qf η V q ≤ Phi η V g - Phi η V q := by
    rw [hsub]
    have h := intervalIntegral.integral_mono_on hqg (μ := volume)
      (intervalIntegrable_const (c := qf η V q)) (qf_int (ν := η) hV q g)
      (fun s hs => qf_mono hV hs.1)
    rwa [intervalIntegral.integral_const, smul_eq_mul] at h
  have hle := Phi_le_mul_qf (ν := η) hV hq.1.le
  rw [Qp, div_le_iff₀ hq.1]
  refine max_le ?_ (mul_nonneg hdm.1 hq.1.le)
  rcases le_or_gt (Phi η V q) (d * q) with h | h
  · have hu0 := hu 0 ⟨le_rfl, hV⟩
    rw [zero_mul, sub_zero] at hu0
    have : 0 ≤ Phi η V (cdf lam 0) := by
      have := Phi_mono (ν := η) hV (cdf_nonneg lam 0)
      rwa [Phi_zero] at this
    linarith
  · have hdx : d ≤ qf η V q := by
      have h3 : d * q ≤ qf η V q * q := by rw [mul_comm (qf η V q)]; exact h.le.trans hle
      exact le_of_mul_le_mul_right h3 hq.1
    have h4 : (g - q) * d ≤ (g - q) * qf η V q :=
      mul_le_mul_of_nonneg_left hdx (sub_nonneg.2 hqg)
    linear_combination h1 + hmono + h4

variable {N : ℕ} [NeZero N] {π : Measure (Fin N → ℝ)} [IsProbabilityMeasure π]

/-- **Attainment.** Common atomless marginal `eta`, any coupling. There is a positive root `K` of
`E max v - N K = R(K)`, and an equilibrium with revenue `R(K)` (Zhang's bound) exists only if all
values are almost surely equal. -/
theorem attained_only_if_common (hN : 2 ≤ N) (hv : Supported V π)
    (hmarg : ∀ i, π.map (fun v => v i) = η) :
    ∃ K, 0 < K ∧ mN π - N * K = Rf η V K ∧
      ∀ σ, IsBCCE V π σ → revenue σ = Rf η V K → ∀ᵐ v ∂π, ∀ i j, v i = v j := by
  have hNr : (0:ℝ) < N := Nat.cast_pos.2 (by omega)
  have hi0 : Fin N := 0
  have hcoord : ∀ i : Fin N, Measurable fun v : Fin N → ℝ => v i := fun i => measurable_pi_apply i
  have hsupp : ∀ᵐ z ∂η, z ∈ Icc 0 V := by
    rw [← hmarg hi0]
    refine (ae_map_iff (hcoord hi0).aemeasurable measurableSet_Icc).2 ?_
    filter_upwards [hv] with v h using h hi0
  have hV := V_nonneg hsupp
  have hcint : ∀ i : Fin N, Integrable (fun v => v i) π := fun i =>
    Integrable.of_bound (hcoord i).aestronglyMeasurable V (by
      filter_upwards [hv] with v h
      rw [Real.norm_eq_abs, abs_of_nonneg (h i).1]; exact (h i).2)
  have hcm : ∀ i : Fin N, ∫ v, v i ∂π = mean η := by
    intro i
    rw [mean, ← hmarg i, integral_map (μ := π) (hcoord i).aemeasurable (f := fun z : ℝ => z)
      measurable_id.aestronglyMeasurable]
  have hm : 0 < mean η := by
    refine (mean_nonneg hsupp).lt_of_ne fun h => ?_
    have h0 : ∀ᵐ z ∂η, z = 0 := by
      have hi : Integrable (fun z : ℝ => z) η := Integrable.of_bound
        measurable_id.aestronglyMeasurable V (by
          filter_upwards [hsupp] with z hz
          show ‖z‖ ≤ V
          rw [Real.norm_eq_abs, abs_of_nonneg hz.1]; exact hz.2)
      refine (integral_eq_zero_iff_of_nonneg_ae ?_ hi).1 h.symm
      filter_upwards [hsupp] with z hz using hz.1
    obtain ⟨z, hz, hz'⟩ := (h0.and (Measure.ae_ne η (0:ℝ))).exists
    exact hz' hz
  have hmM : mean η ≤ mN π := by
    rw [← hcm hi0, mN]
    refine integral_mono_ae (hcint _) (int_top hv) ?_
    exact ae_of_all _ fun v => le_top v _
  have hMn : mN π ≤ N * mean η := by
    have h1 : mN π ≤ ∫ v, ∑ i, v i ∂π := by
      rw [mN]
      refine integral_mono_ae (int_top hv) (integrable_finsetSum _ fun i _ => hcint i) ?_
      filter_upwards [hv] with v h
      obtain ⟨i, hi⟩ := exists_top v
      rw [← hi]
      exact Finset.single_le_sum (f := v) (fun j _ => (h j).1) (Finset.mem_univ i)
    rw [integral_finsetSum _ fun i _ => hcint i, Finset.sum_congr rfl fun i _ => hcm i,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact h1
  obtain ⟨K, hK, hroot⟩ := root_exists hsupp hNr hm hmM hMn
  refine ⟨K, hK, hroot, fun σ hσ hrev => ?_⟩
  haveI := hσ.prob
  have hKm : K < mean η := by
    by_contra h
    have h1 : Rf η V K = 0 := Rf_of_mean_le hsupp (not_lt.1 h)
    have h2 : (N:ℝ) * mean η ≤ N * K := mul_le_mul_of_nonneg_left (not_lt.1 h) hNr.le
    have h3 : mean η = K := le_antisymm (not_lt.1 h) (le_of_mul_le_mul_left (by linarith) hNr)
    have h4 : mN π = ∫ v, ∑ i, v i ∂π := by
      rw [integral_finsetSum _ fun i _ => hcint i, Finset.sum_congr rfl fun i _ => hcm i,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h3]
      linarith
    have hsi : Integrable (fun v : Fin N → ℝ => ∑ i, v i) π :=
      integrable_finsetSum _ fun i _ => hcint i
    have h5 : ∀ᵐ v ∂π, (∑ i, v i) - top v = 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae ?_ (hsi.sub (int_top hv))).1 ?_
      · filter_upwards [hv] with v h
        obtain ⟨i, hi⟩ := exists_top v
        show 0 ≤ (∑ i, v i) - top v
        rw [← hi]
        exact sub_nonneg.2 (Finset.single_le_sum (f := v) (fun j _ => (h j).1)
          (Finset.mem_univ i))
      · rw [integral_sub' hsi (int_top hv), ← h4, mN, sub_self]
    -- with at most one positive value, some value is zero, against atomlessness
    obtain ⟨j, hj⟩ : ∃ j : Fin N, j ≠ hi0 := by
      haveI : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
      exact exists_ne hi0
    have hnz : ∀ i : Fin N, ∀ᵐ v ∂π, v i ≠ 0 := by
      intro i
      have : ∀ᵐ x ∂π.map (fun v => v i), x ≠ 0 := by rw [hmarg i]; exact Measure.ae_ne η 0
      exact ae_of_ae_map (hcoord i).aemeasurable this
    obtain ⟨v, ⟨⟨a, b⟩, c⟩, d⟩ := (((h5.and (hnz hi0)).and (hnz j)).and hv).exists
    have e1 : v hi0 + v j ≤ ∑ i, v i := by
      rw [← Finset.sum_pair hj.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => (d i).1
    have e2 : top v ≤ ∑ i, v i - min (v hi0) (v j) := by
      refine top_le fun i => ?_
      rcases eq_or_ne i hi0 with h | h
      · have := min_le_right (v hi0) (v j)
        rw [h]; linarith
      · have h6 : v i + v hi0 ≤ ∑ i, v i := by
          rw [← Finset.sum_pair h]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => (d i).1
        have := min_le_left (v hi0) (v j)
        linarith
    have e3 : 0 < min (v hi0) (v j) := lt_min ((d hi0).1.lt_of_ne b.symm) ((d j).1.lt_of_ne c.symm)
    linarith
  obtain ⟨q0, h0, h1, heq, hle, hgt⟩ := threshold hsupp hK hKm
  -- basic facts under the equilibrium
  have hzv : ∀ᵐ z ∂σ, ∀ i, z.1 i ∈ Icc 0 V := by
    have : ∀ᵐ v ∂σ.map Prod.fst, ∀ i, v i ∈ Icc 0 V := by rw [hσ.values]; exact hv
    exact ae_of_ae_map measurable_fst.aemeasurable this
  have hzb := hσ.bids
  have hX : ∀ i : Fin N, Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) => z.1 i := fun i =>
    (hcoord i).comp measurable_fst
  have hXlaw : ∀ i : Fin N, σ.map (fun z => z.1 i) = η := by
    intro i
    rw [← hmarg i, ← hσ.values, Measure.map_map (hcoord i) measurable_fst]
    rfl
  have hBm : Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) => top z.2 :=
    measurable_top.comp measurable_snd
  have hMm : ∀ i, Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) => others i hN z.2 := fun i =>
    (measurable_others hN i).comp measurable_snd
  have hbdd : ∀ (f : (Fin N → ℝ) × (Fin N → ℝ) → ℝ), Measurable f → (C : ℝ) →
      (∀ᵐ z ∂σ, |f z| ≤ C) → Integrable f σ := fun f hf C h =>
    Integrable.of_bound hf.aestronglyMeasurable C (by simpa only [Real.norm_eq_abs] using h)
  have hBmem : ∀ᵐ z ∂σ, top z.2 ∈ Icc 0 V := by
    filter_upwards [hzb] with z h using top_mem h
  have hMmem : ∀ i, ∀ᵐ z ∂σ, others i hN z.2 ∈ Icc 0 V := by
    intro i
    filter_upwards [hzb] with z h
    exact ⟨others_nonneg hN i fun j => (h j).1,
      (others_le_top hN i z.2).trans (top_mem h).2⟩
  have hBi : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => top z.2) σ :=
    hbdd _ hBm V (by
      filter_upwards [hBmem] with z h
      rw [abs_of_nonneg h.1]; exact h.2)
  have hMi : ∀ i, Integrable (fun z => others i hN z.2) σ := fun i =>
    hbdd _ (hMm i) V (by
      filter_upwards [hMmem i] with z h
      rw [abs_of_nonneg h.1]; exact h.2)
  have hpm : ∀ i, Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) => pay i z.1 z.2 := fun i =>
    ((measurable_share i).comp measurable_snd).mul
      (((measurable_pi_apply i).comp measurable_fst).sub
        ((measurable_pi_apply i).comp measurable_snd))
  have hpi : ∀ i, Integrable (fun z => pay i z.1 z.2) σ := by
    intro i
    refine hbdd _ (hpm i) (V + V) ?_
    filter_upwards [hzv, hzb] with z a b
    rw [pay, abs_mul, abs_of_nonneg (share_nonneg _ _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (share_le_one _ _)).trans ?_
    exact abs_le.2 ⟨by linarith [(a i).1, (b i).2], by linarith [(a i).2, (b i).1]⟩
  set u : Fin N → ℝ := fun i => ∫ z, pay i z.1 z.2 ∂σ with hu
  -- a fixed bid just above `d` (Lemma S.1 of the paper)
  have hS1 : ∀ i, ∀ d ∈ Icc 0 V,
      ∫ z, {z | others i hN z.2 ≤ d}.indicator (fun z => z.1 i - d) z ∂σ ≤ u i := by
    intro i d hd
    have hAm : ∀ c, MeasurableSet {z : (Fin N → ℝ) × (Fin N → ℝ) | others i hN z.2 ≤ c} :=
      fun c => measurableSet_le (hMm i) measurable_const
    have hu0 : 0 ≤ u i := by
      have h2 := hσ.obey i 0 ⟨le_rfl, hV⟩
      refine le_trans (integral_nonneg_of_ae ?_) h2
      filter_upwards [hzv] with z a
      show 0 ≤ pay i z.1 (Function.update z.2 i 0)
      rw [pay, Function.update_self, sub_zero]
      exact mul_nonneg (share_nonneg _ _) (a i).1
    rcases hd.2.eq_or_lt with hdV | hdV
    · refine le_trans (integral_nonpos_of_ae ?_) hu0
      filter_upwards [hzv] with z a
      exact indicator_apply_nonpos fun _ => by rw [hdV]; linarith [(a i).2]
    haveI : IsProbabilityMeasure (σ.map fun z => others i hN z.2) :=
      ⟨by rw [Measure.map_apply (hMm i) MeasurableSet.univ]; simp⟩
    have hcount : {c : ℝ | σ {z | others i hN z.2 = c} ≠ 0}.Countable := by
      have := Measure.countable_meas_level_set_pos (μ := σ) (hMm i)
      simpa only [pos_iff_ne_zero] using this
    have hpick : ∀ n : ℕ, ∃ c, c ∈ Ioo d (min V (d + 1 / ((n:ℝ) + 1))) ∧
        σ {z | others i hN z.2 = c} = 0 := by
      intro n
      have hlt : d < min V (d + 1 / ((n:ℝ) + 1)) :=
        lt_min hdV (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)
      obtain ⟨c, hc, h2⟩ := (hcount.dense_compl ℝ).exists_between hlt
      exact ⟨c, h2, by simpa using hc⟩
    choose c hc hc0 using hpick
    have hclim : Tendsto c atTop (𝓝 d) := by
      have h2 : Tendsto (fun n : ℕ => d + 1 / ((n:ℝ) + 1)) atTop (𝓝 d) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add d
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
        (fun n => (hc n).1.le) fun n => (hc n).2.le.trans (min_le_right _ _)
    set F : ℕ → (Fin N → ℝ) × (Fin N → ℝ) → ℝ := fun n =>
      {z | others i hN z.2 < c n}.indicator (fun z => z.1 i - c n) with hF
    have hle : ∀ n, ∫ z, F n z ∂σ ≤ u i := by
      intro n
      have hcI : c n ∈ Icc 0 V :=
        ⟨hd.1.trans (hc n).1.le, (hc n).2.le.trans (min_le_left _ _)⟩
      refine le_of_eq_of_le (integral_congr_ae ?_) (hσ.obey i (c n) hcI)
      have hne : ∀ᵐ z ∂σ, others i hN z.2 ≠ c n := by
        rw [ae_iff]; simpa using hc0 n
      filter_upwards [hne] with z h
      rw [pay_dev hN i z.1 z.2 (c n) h]
      simp only [hF, indicator_apply, mem_setOf_eq]
    have hlim : Tendsto (fun n => ∫ z, F n z ∂σ) atTop
        (𝓝 (∫ z, {z | others i hN z.2 ≤ d}.indicator (fun z => z.1 i - d) z ∂σ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => V + V) (fun n => ?_)
        (integrable_const _) (fun n => ?_) ?_
      · exact (((hX i).sub measurable_const).indicator
          (measurableSet_lt (hMm i) measurable_const)).aestronglyMeasurable
      · filter_upwards [hzv] with z a
        refine (norm_indicator_le_norm_self _ _).trans ?_
        have h2 : c n ≤ V := (hc n).2.le.trans (min_le_left _ _)
        have h3 : 0 ≤ c n := hd.1.trans (hc n).1.le
        rw [Real.norm_eq_abs]
        exact abs_le.2 ⟨by linarith [(a i).1], by linarith [(a i).2]⟩
      · refine ae_of_all _ fun z => ?_
        by_cases h : others i hN z.2 ≤ d
        · have e : ∀ n, F n z = z.1 i - c n := fun n =>
            indicator_of_mem (show others i hN z.2 < c n from h.trans_lt (hc n).1) _
          rw [indicator_of_mem (show z ∈ {z : (Fin N → ℝ) × (Fin N → ℝ) |
            others i hN z.2 ≤ d} from h)]
          simp only [e]
          exact hclim.const_sub _
        · rw [indicator_of_notMem (show z ∉ {z : (Fin N → ℝ) × (Fin N → ℝ) |
            others i hN z.2 ≤ d} from h)]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hclim.eventually_lt_const (not_le.1 h)] with n hn
          exact (indicator_of_notMem (show z ∉ {z : (Fin N → ℝ) × (Fin N → ℝ) |
            others i hN z.2 < c n} from not_lt.2 hn.le) _).symm
    exact le_of_tendsto' hlim hle
  -- every payoff is at least `K`
  have hlam : ∀ i : Fin N, ∃ lam : Measure ℝ, IsProbabilityMeasure lam ∧
      lam = σ.map (fun z => others i hN z.2) ∧ (∀ᵐ x ∂lam, x ∈ Icc 0 V) ∧
      (∫ q in Ioc (0:ℝ) 1, qf lam V q) = ∫ z, others i hN z.2 ∂σ ∧
      ∀ q ∈ Ioc (0:ℝ) 1, Qp η V (u i) q ≤ qf lam V q := by
    intro i
    set lam := σ.map (fun z => others i hN z.2) with hlam
    haveI : IsProbabilityMeasure lam :=
      ⟨by rw [hlam, Measure.map_apply (hMm i) MeasurableSet.univ]; simp⟩
    have hl : ∀ᵐ x ∂lam, x ∈ Icc 0 V :=
      (ae_map_iff (hMm i).aemeasurable measurableSet_Icc).2 (hMmem i)
    have hint : (∫ q in Ioc (0:ℝ) 1, qf lam V q) = ∫ z, others i hN z.2 ∂σ := by
      have a := integral_map (μ := volume.restrict (Ioc (0:ℝ) 1))
        (qf_mono (ν := lam) hV).measurable.aemeasurable (f := fun x : ℝ => x)
        measurable_id.aestronglyMeasurable
      rw [map_qf hl] at a
      rw [← a, hlam, integral_map (μ := σ) (hMm i).aemeasurable (f := fun x : ℝ => x)
        measurable_id.aestronglyMeasurable]
    refine ⟨lam, inferInstance, rfl, hl, hint, price_le_quantile hsupp hl fun d hd => ?_⟩
    set A := {z : (Fin N → ℝ) × (Fin N → ℝ) | others i hN z.2 ≤ d} with hA
    have hAm : MeasurableSet A := measurableSet_le (hMm i) measurable_const
    have hcdf : cdf lam d = σ.real A := by
      rw [cdf_eq_real, measureReal_def, hlam, Measure.map_apply (hMm i) measurableSet_Iic]
      rfl
    have h2 := hS1 i d hd
    have hXi : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => z.1 i) σ :=
      hbdd _ (hX i) V (by
        filter_upwards [hzv] with z a
        rw [abs_of_nonneg (a i).1]; exact (a i).2)
    have h3 : ∫ z, A.indicator (fun z => z.1 i - d) z ∂σ
        = ∫ z, A.indicator (fun z => z.1 i) z ∂σ - d * σ.real A := by
      rw [integral_indicator hAm, integral_indicator hAm, integral_sub hXi.integrableOn
        (integrable_const _), setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hA, h3, ← hcdf] at h2
    rcases (cdf_nonneg lam d).eq_or_lt with h | h
    · rw [← h, Phi_zero, mul_zero, sub_zero]
      have hA0 : σ.real A = 0 := by rw [← hcdf, ← h]
      have : ∫ z, A.indicator (fun z => z.1 i) z ∂σ = 0 := by
        rw [integral_indicator hAm, setIntegral_measure_zero]
        exact (measureReal_eq_zero_iff).1 hA0
      rw [this, ← h, mul_zero, sub_zero] at h2
      exact h2
    · have h4 := (bathtub hsupp (hX i) (hXlaw i) hAm (p := cdf lam d)
        ⟨h, cdf_le_one _ _⟩ hcdf.symm).1
      linarith
  have hRK : revenue σ = ∫ z, top z.2 ∂σ := rfl
  have hMB : ∀ i, ∫ z, others i hN z.2 ∂σ ≤ Rf η V K := by
    intro i
    rw [← hrev, hRK]
    exact integral_mono (hMi i) hBi fun z => others_le_top hN i z.2
  have hRf : ∀ k, Rf η V k = ∫ q in Ioc (0:ℝ) 1, Qp η V k q := fun k => by
    rw [Rf, intervalIntegral.integral_of_le zero_le_one]
  have hQi : ∀ k, 0 ≤ k → IntegrableOn (Qp η V k) (Ioc (0:ℝ) 1) := fun k hk =>
    (Qp_int hsupp hk (show (0:ℝ) ∈ Icc (0:ℝ) 1 by simp) (show (1:ℝ) ∈ Icc (0:ℝ) 1 by simp)).1
  have huK : ∀ i, K ≤ u i := by
    intro i
    by_contra h
    push Not at h
    obtain ⟨lam, _, -, hl, hint, hpq⟩ := hlam i
    have hxi : IntegrableOn (qf lam V) (Ioc (0:ℝ) 1) := (qf_int hV 0 1).1
    have hqi : IntegrableOn (Qp η V (u i)) (Ioc (0:ℝ) 1) := by
      refine Integrable.mono' hxi (Qp_meas hV _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
      rw [Real.norm_eq_abs, abs_of_nonneg (Qp_nonneg hq.1.le)]
      exact hpq q hq
    have h2 : ∫ q in Ioc (0:ℝ) 1, Qp η V (u i) q ≤ Rf η V K :=
      (setIntegral_mono_on hqi hxi measurableSet_Ioc hpq).trans (hint ▸ hMB i)
    have hpos : 0 < ∫ q in Ioc (0:ℝ) 1, (Qp η V (u i) q - Qp η V K q) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo q0 1) fun q hq => ?_)
        · rw [Real.volume_Ioo]
          exact ENNReal.ofReal_pos.2 (by linarith)
        have hq0' : 0 < q := h0.trans hq.1
        refine ⟨?_, hq0', hq.2.le⟩
        have hΦ := hgt q hq.1
        refine (sub_pos.2 ?_).ne'
        unfold Qp
        refine (div_lt_div_iff_of_pos_right hq0').2 ?_
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        linarith
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
        refine sub_nonneg.2 ?_
        unfold Qp
        exact div_le_div_of_nonneg_right (max_le_max (by linarith) le_rfl) hq.1.le
      · exact hqi.sub (hQi K hK.le)
    rw [integral_sub hqi (hQi K hK.le), ← hRf K] at hpos
    linarith
  -- the good goes to a highest value
  have hwin : ∀ᵐ z ∂σ, ∑ i, share z.2 i * z.1 i = top z.1 := by
    have htopi : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => top z.1) σ :=
      hbdd _ (measurable_top.comp measurable_fst) V (by
        filter_upwards [hzv] with z a
        rw [abs_of_nonneg (top_mem a).1]; exact (top_mem a).2)
    have hsm : Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) => ∑ i, share z.2 i * z.1 i :=
      Finset.measurable_sum _ fun i _ => ((measurable_share i).comp measurable_snd).mul (hX i)
    have hsle : ∀ᵐ z ∂σ, ∑ i, share z.2 i * z.1 i ∈ Icc 0 (top z.1) := by
      filter_upwards [hzv] with z a
      refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (share_nonneg _ _) (a i).1, ?_⟩
      calc ∑ i, share z.2 i * z.1 i ≤ ∑ i, share z.2 i * top z.1 :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_top _ _) (share_nonneg _ _)
        _ = top z.1 := by rw [← Finset.sum_mul, sum_share, one_mul]
    have hsi : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => ∑ i, share z.2 i * z.1 i) σ :=
      hbdd _ hsm V (by
        filter_upwards [hsle, hzv] with z a b
        rw [abs_of_nonneg a.1]; exact a.2.trans (top_mem b).2)
    have hsum : ∑ i, u i = (∫ z, ∑ i, share z.2 i * z.1 i ∂σ) - ∫ z, top z.2 ∂σ := by
      rw [hu, ← integral_finsetSum _ fun i _ => hpi i, ← integral_sub hsi hBi]
      exact integral_congr_ae (ae_of_all _ fun z => sum_pay z.1 z.2)
    have htm : ∫ z, top z.1 ∂σ = mN π := by
      rw [mN, ← hσ.values, integral_map measurable_fst.aemeasurable
        measurable_top.aestronglyMeasurable]
    have h2 : (N:ℝ) * K ≤ ∑ i, u i := by
      have := Finset.sum_le_sum (s := Finset.univ) fun i _ => huK i
      simpa using this
    have h3 : ∫ z, (top z.1 - ∑ i, share z.2 i * z.1 i) ∂σ = 0 := by
      have h4 : ∫ z, ∑ i, share z.2 i * z.1 i ∂σ ≤ ∫ z, top z.1 ∂σ :=
        integral_mono_ae hsi htopi (by filter_upwards [hsle] with z a using a.2)
      rw [integral_sub htopi hsi]
      rw [hRK] at hrev
      linarith
    have h5 : ∀ᵐ z ∂σ, top z.1 - ∑ i, share z.2 i * z.1 i = 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae ?_ (htopi.sub hsi)).1 h3
      filter_upwards [hsle] with z a using sub_nonneg.2 a.2
    filter_upwards [h5] with z h using (sub_eq_zero.1 h).symm
  have huK' : ∀ i, u i = K := by
    intro i
    have htm : ∫ z, top z.1 ∂σ = mN π := by
      rw [mN, ← hσ.values, integral_map measurable_fst.aemeasurable
        measurable_top.aestronglyMeasurable]
    have hsum : ∑ i, u i = N * K := by
      have h2 : ∑ i, u i = ∫ z, (top z.1 - top z.2) ∂σ := by
        rw [hu, ← integral_finsetSum _ fun i _ => hpi i]
        refine integral_congr_ae ?_
        filter_upwards [hwin] with z h
        rw [sum_pay, h]
      have htopi : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => top z.1) σ :=
        hbdd _ (measurable_top.comp measurable_fst) V (by
          filter_upwards [hzv] with z a
          rw [abs_of_nonneg (top_mem a).1]; exact (top_mem a).2)
      rw [h2, integral_sub htopi hBi, htm, ← hRK, hrev]
      linarith
    refine le_antisymm (le_of_not_gt fun h => ?_) (huK i)
    have := Finset.sum_lt_sum (s := Finset.univ) (f := fun _ => K) (g := u)
      (fun j _ => huK j) ⟨i, Finset.mem_univ _, h⟩
    rw [hsum] at this
    simp at this
  -- the highest other bid is the highest bid, and its law is that of the price
  have hfix : ∀ i, (∀ᵐ z ∂σ, others i hN z.2 = top z.2) ∧
      σ.map (fun z => top z.2) = (volume.restrict (Ioc (0:ℝ) 1)).map (Qp η V K) := by
    intro i
    obtain ⟨lam, _, hlm, hl, hint, hpq⟩ := hlam i
    rw [huK'] at hpq
    have hxi : IntegrableOn (qf lam V) (Ioc (0:ℝ) 1) := (qf_int hV 0 1).1
    have h2 : Rf η V K ≤ ∫ z, others i hN z.2 ∂σ := by
      rw [← hint, hRf]
      exact setIntegral_mono_on (hQi K hK.le) hxi measurableSet_Ioc hpq
    have h3 : ∫ z, others i hN z.2 ∂σ = Rf η V K := le_antisymm (hMB i) h2
    have h4 : ∀ᵐ z ∂σ, others i hN z.2 = top z.2 := by
      have h5 : ∀ᵐ z ∂σ, top z.2 - others i hN z.2 = 0 := by
        set g : (Fin N → ℝ) × (Fin N → ℝ) → ℝ := fun z => top z.2 - others i hN z.2 with hg
        have g0 : 0 ≤ g := fun z => sub_nonneg.2 (others_le_top hN i z.2)
        have gi : Integrable g σ := hBi.sub (hMi i)
        have g1 : ∫ z, g z ∂σ = 0 := by
          have := integral_sub hBi (hMi i)
          rw [h3, ← hRK, hrev, sub_self] at this
          exact this
        exact (integral_eq_zero_iff_of_nonneg g0 gi).1 g1
      filter_upwards [h5] with z h using (sub_eq_zero.1 h).symm
    have h6 : ∀ᵐ q ∂volume.restrict (Ioc (0:ℝ) 1), qf lam V q - Qp η V K q = 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae ?_ (hxi.sub (hQi K hK.le))).1 ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
          using sub_nonneg.2 (hpq q hq)
      · rw [integral_sub' hxi (hQi K hK.le), hint, h3, hRf, sub_self]
    refine ⟨h4, ?_⟩
    rw [← Measure.map_congr h4, ← hlm, ← map_qf hl]
    exact Measure.map_congr (by filter_upwards [h6] with q h using sub_eq_zero.1 h)
  -- the event `top bid ≤ price at q` is `value ≤ x(q)`
  have hQ0 : Qp η V K q0 = 0 := Qp_below hsupp hK h0 heq hle hgt le_rfl
  have hmain : ∀ i : Fin N, ∀ q ∈ Ico q0 1,
      ∀ᵐ z ∂σ, top z.2 ≤ Qp η V K q ↔ z.1 i ≤ qf η V q := by
    intro i q hq
    have hq0' : 0 < q := h0.trans_le hq.1
    have hqI : q ∈ Ioc (0:ℝ) 1 := ⟨hq0', hq.2.le⟩
    obtain ⟨hMeq, hlaw⟩ := hfix i
    set d := Qp η V K q with hd
    have hmono := Qp_mono hsupp hK h0 heq hle hgt
    have hstr := Qp_strict hsupp hK h0 heq hle hgt
    have hΦq : d * q = Phi η V q - K := by
      have : K ≤ Phi η V q := by
        rcases hq.1.eq_or_lt with h | h
        · rw [← h, heq]
        · exact (hgt q h).le
      rw [hd, Qp, max_eq_left (by linarith), div_mul_cancel₀ _ hq0'.ne']
    set A := {z : (Fin N → ℝ) × (Fin N → ℝ) | top z.2 ≤ d} with hA
    have hAm : MeasurableSet A := measurableSet_le hBm measurable_const
    have hPA : σ.real A = q := by
      have e1 : σ A = (volume.restrict (Ioc (0:ℝ) 1)) (Qp η V K ⁻¹' Iic d) := by
        have := congrArg (fun m : Measure ℝ => m (Iic d)) hlaw
        rwa [Measure.map_apply hBm measurableSet_Iic,
          Measure.map_apply (Qp_meas hV K) measurableSet_Iic] at this
      have e2 : Qp η V K ⁻¹' Iic d ∩ Ioc 0 1 = Ioc 0 q := by
        ext s
        constructor
        · rintro ⟨h, hs0, hs1⟩
          refine ⟨hs0, le_of_not_gt fun hc => ?_⟩
          exact absurd h (not_le.2 (hstr ⟨hq.1, hq.2.le⟩ ⟨hq.1.trans hc.le, hs1⟩ hc))
        · rintro ⟨hs0, hs1⟩
          exact ⟨hmono ⟨hs0.le, hs1.trans hq.2.le⟩ ⟨hq0'.le, hq.2.le⟩ hs1,
            hs0, hs1.trans hq.2.le⟩
      rw [measureReal_def, e1, Measure.restrict_apply' measurableSet_Ioc, e2, Real.volume_Ioc,
        sub_zero, ENNReal.toReal_ofReal hq0'.le]
    have hdI : d ∈ Icc 0 V := by
      refine ⟨Qp_nonneg hq0'.le, ?_⟩
      have h2 := Phi_le_mul_mean hsupp ⟨hq0'.le, hq.2.le⟩
      have h3 : d * q ≤ V * q := by
        have := mul_le_mul_of_nonneg_right (mean_le_V hsupp) hq0'.le
        rw [hΦq]; linear_combination h2 + this + hK.le
      exact le_of_mul_le_mul_right h3 hq0'
    have h2 := hS1 i d hdI
    rw [huK'] at h2
    have hXi : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => z.1 i) σ :=
      hbdd _ (hX i) V (by
        filter_upwards [hzv] with z a
        rw [abs_of_nonneg (a i).1]; exact (a i).2)
    have h3 : ∫ z, {z | others i hN z.2 ≤ d}.indicator (fun z => z.1 i - d) z ∂σ
        = ∫ z, A.indicator (fun z => z.1 i) z ∂σ - d * q := by
      have e : ∫ z, {z | others i hN z.2 ≤ d}.indicator (fun z => z.1 i - d) z ∂σ
          = ∫ z, A.indicator (fun z => z.1 i - d) z ∂σ := by
        refine integral_congr_ae ?_
        filter_upwards [hMeq] with z h
        have hs : {z : (Fin N → ℝ) × (Fin N → ℝ) | others i hN z.2 ≤ d}.indicator
            (fun z => z.1 i - d) z = A.indicator (fun z => z.1 i - d) z := by
          by_cases hc : top z.2 ≤ d
          · rw [indicator_of_mem (show z ∈ A from hc),
              indicator_of_mem (show z ∈ {z : (Fin N → ℝ) × (Fin N → ℝ) |
                others i hN z.2 ≤ d} from h.trans_le hc)]
          · rw [indicator_of_notMem (show z ∉ A from hc),
              indicator_of_notMem (show z ∉ {z : (Fin N → ℝ) × (Fin N → ℝ) |
                others i hN z.2 ≤ d} from fun c : others i hN z.2 ≤ d => hc (h ▸ c))]
        exact hs
      rw [e, integral_indicator hAm, integral_indicator hAm, integral_sub hXi.integrableOn
        (integrable_const _), setIntegral_const, hPA, smul_eq_mul, mul_comm]
    have h4 : ∫ z, A.indicator (fun z => z.1 i) z ∂σ ≤ Phi η V q := by
      rw [h3] at h2
      linarith
    exact (bathtub hsupp (hX i) (hXlaw i) hAm hqI hPA).2 h4
  -- conclusion
  have hfinal : ∀ i j : Fin N, ∀ᵐ z ∂σ, z.1 i = z.1 j := by
    intro i j
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ
    have hall : ∀ᵐ z ∂σ, ∀ q ∈ D ∩ Ioo q0 1,
        (z.1 i ≤ qf η V q ↔ z.1 j ≤ qf η V q) := by
      refine (ae_ball_iff (hDc.mono inter_subset_left)).2 fun q hq => ?_
      filter_upwards [hmain i q ⟨hq.2.1.le, hq.2.2⟩, hmain j q ⟨hq.2.1.le, hq.2.2⟩] with z a b
      exact a.symm.trans b
    have hcdfx : ∀ k : Fin N, ∀ᵐ z ∂σ, qf η V (cdf η (z.1 k)) = z.1 k := by
      intro k
      have h := qf_cdf hsupp
      rw [← hXlaw k] at h
      have := ae_of_ae_map (hX k).aemeasurable h
      rwa [hXlaw k] at this
    have h00 : q0 ∈ Ico q0 1 := ⟨le_rfl, h1⟩
    filter_upwards [hall, hcdfx i, hcdfx j, hmain i q0 h00, hmain j q0 h00, hwin, hzv, hzb]
      with z hD a b c d e hzv' hzb'
    rw [hQ0] at c d
    by_cases hB : top z.2 ≤ 0
    · have ha : ∀ k, z.2 k = 0 := fun k => le_antisymm ((le_top _ _).trans hB) (hzb' k).1
      have htop : top z.2 = 0 := le_antisymm hB (top_mem hzb').1
      have hsh : ∀ k, share z.2 k = (N:ℝ)⁻¹ := by
        intro k
        have hf : (Finset.univ.filter fun j => z.2 j = top z.2) = Finset.univ :=
          Finset.filter_true_of_mem fun j _ => by rw [ha, htop]
        rw [share, if_pos (by rw [ha, htop]), hf, Finset.card_univ, Fintype.card_fin]
      have hs : ∑ k, (top z.1 - z.1 k) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← e, Finset.sum_congr rfl fun k _ => by rw [hsh k],
          ← Finset.mul_sum, mul_inv_cancel_left₀ hNr.ne', sub_self]
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sub_nonneg.2 (le_top z.1 k)).1 hs
      rw [← sub_eq_zero.1 (hz i (Finset.mem_univ _)), ← sub_eq_zero.1 (hz j (Finset.mem_univ _))]
    · have hxi : ¬ z.1 i ≤ qf η V q0 := fun h => hB (c.2 h)
      have hxj : ¬ z.1 j ≤ qf η V q0 := fun h => hB (d.2 h)
      have hF0 : cdf η (qf η V q0) = q0 := cdf_qf hsupp ⟨h0, h1.le⟩
      have key : ∀ k l : Fin N, ¬ z.1 k ≤ qf η V q0 →
          (∀ q ∈ D ∩ Ioo q0 1, (z.1 k ≤ qf η V q ↔ z.1 l ≤ qf η V q)) →
          cdf η (z.1 l) ≤ cdf η (z.1 k) := by
        intro k l hk hiff
        by_contra hc
        have hq0k : q0 ≤ cdf η (z.1 k) := hF0 ▸ monotone_cdf η (not_le.1 hk).le
        obtain ⟨q, hqD, hq1, hq2⟩ := hDd.exists_between (not_le.1 hc)
        have hql : q < 1 := hq2.trans_le (cdf_le_one _ _)
        have hqI : q ∈ Ioc (0:ℝ) 1 := ⟨h0.trans (hq0k.trans_lt hq1), hql.le⟩
        have m1 : ¬ qf η V q ≤ z.1 k := fun h =>
          absurd ((qf_le_iff hsupp hqI (hzv' k)).1 h) (not_le.2 hq1)
        have m2 : ¬ z.1 l ≤ qf η V q := fun h =>
          absurd (monotone_cdf η h) (not_le.2 (by rwa [cdf_qf hsupp hqI]))
        exact m2 ((hiff q ⟨hqD, hq0k.trans_lt hq1, hql⟩).1 (not_le.1 m1).le)
      have h5 := key i j hxi hD
      have h6 := key j i hxj fun q hq => (hD q hq).symm
      rw [← a, ← b, le_antisymm h6 h5]
  have hz : ∀ᵐ z ∂σ, ∀ i j : Fin N, z.1 i = z.1 j :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => hfinal i j
  have hmeas : MeasurableSet {v : Fin N → ℝ | ∀ i j, v i = v j} := by
    have : {v : Fin N → ℝ | ∀ i j, v i = v j} = ⋂ i, ⋂ j, {v | v i = v j} := by
      ext v; simp
    rw [this]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_eq_fun (hcoord i) (hcoord j)
  rw [← hσ.values]
  exact (ae_map_iff measurable_fst.aemeasurable hmeas).2 hz

end Attain

end B59
