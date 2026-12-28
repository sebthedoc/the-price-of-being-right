import Mathlib

/-!
# Revenue guarantee of a first-price auction with learning bidders

Zhang, arXiv 2610.24901v1: Definition 2 (Bayes coarse correlated equilibrium), Theorems 4 and 5.
`R` is the revenue function of the law of the average value, `E max v - N K = R(K)`, `zbound` is
the article's bound. Theorem numbers are those of PROOF-GENERAL.md.

* Theorem 1: `B59.lower_bound` (every prior, every equilibrium earns at least `R(K)`).
* Theorem 2: `B59.guarantee_eq_of_ab` (guarantee `= R(K)` under (a), (b)),
  `B59.guarantee_eq_of_transitive`, `B59.revenue_guarantee` (exchangeable priors).
* Theorem 3: `B59.zbound_le_revenue`, `B59.guarantee_eq_zbound_iff` (different atomless marginals:
  the guarantee is the article's bound iff values are common above a level), and
  `B59.zbound_lt_guarantee` (strictly above it if two buyers' values almost surely differ).
* Theorem 4: `B59.attained_iff_common`; also `B59.attained_only_if_common` (common marginal).
* Theorem 5: `B59.guarantee_tendsto_mean` (many buyers).
* Theorem 6: `B59.reserve_bound`, `B59.reserve_strict`, `B59.reserve_pos` (reserve price).
* `B59.exists_reserve_equilibrium`: an equilibrium with reserve `r > 0` exists for every prior;
  `B59.reserve_guarantee_bound`, `B59.reserve_guarantee_strict`: Theorem 6 for the infimum itself.
* `B59.example_two_bidders`: the guarantee is `1 - 2/e` for two bidders with value 1.

In Theorems 3 and 4 the marginals are only assumed to have no atoms (the article assumes densities).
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

/-- **Upper bound, general form.** (a) every bidder's mean value given the average value is the
average value; (b) a highest-value bidder `wt` can be chosen at random so that given the average
value each bidder is chosen with chance `1/N` and each gets the same share of `E max v`. Then below
the root there is an equilibrium with revenue at most `E max v - N k`. -/
lemma exists_equilibrium_of (hN : 2 ≤ N) (hv : Supported V π)
    (ha : ∀ i, ∀ g : ℝ → ℝ, Measurable g → (∀ y, |g y| ≤ 1) →
      ∫ v, v i * g (avg v) ∂π = ∫ v, avg v * g (avg v) ∂π)
    (wt₀ : (Fin N → ℝ) → Fin N → ℝ) (hwm₀ : ∀ i, Measurable fun v => wt₀ v i)
    (hw0 : ∀ v i, 0 ≤ wt₀ v i) (hw1 : ∀ v, ∑ i, wt₀ v i = 1)
    (hwtop : ∀ᵐ v ∂π, ∀ i, wt₀ v i ≠ 0 → v i = top v)
    (hbs : ∀ i, ∀ g : ℝ → ℝ, Measurable g → (∃ C, ∀ y, |g y| ≤ C) →
      ∫ v, wt₀ v i * g (avg v) ∂π = (∫ v, g (avg v) ∂π) / N)
    (hbM : ∀ i, ∫ v, wt₀ v i * top v ∂π = mN π / N)
    {k : ℝ} (hk : 0 < k) (hkm : k < mean (avgLaw π)) (hslack : 0 < mN π - N * k - Ry V π k) :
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
  set wt : Fin N → (Fin N → ℝ) × ℝ → ℝ := fun w p => wt₀ p.1 w with hwt
  have hwm : ∀ w, Measurable (wt w) := fun w => (hwm₀ w).comp measurable_fst
  have hwn : ∀ w p, 0 ≤ wt w p := fun w p => hw0 p.1 w
  have hwle : ∀ w p, wt w p ≤ 1 := fun w p =>
    (Finset.single_le_sum (fun j _ => hw0 p.1 j) (Finset.mem_univ w)).trans (hw1 p.1).le
  set μw : Fin N → Measure ((Fin N → ℝ) × ℝ) :=
    fun w => μ.withDensity (fun p => ENNReal.ofReal (wt w p)) with hμw
  set σ : Measure ((Fin N → ℝ) × (Fin N → ℝ)) := ∑ w, (μw w).map (g w) with hσ
  have hfin : ∀ w, IsFiniteMeasure (μw w) := by
    intro w
    refine isFiniteMeasure_withDensity_ofReal ?_
    exact (hint (wt w) (hwm w) 1 (ae_of_all _ fun p => by
      rw [abs_of_nonneg (hwn _ _)]; exact hwle _ _)).hasFiniteIntegral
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
      rw [abs_mul, abs_of_nonneg (hwn w p)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hwle w p)).trans hp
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
    rw [ENNReal.toReal_ofReal (hwn _ _)]
  have hsw : ∀ p : (Fin N → ℝ) × ℝ, ∑ w, wt w p = 1 := fun p => hw1 p.1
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
      rw [← ENNReal.ofReal_sum_of_nonneg fun w _ => hwn w p, hsw, ENNReal.ofReal_one]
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
  -- integrals against a function of the average value and the rank
  have hcomp : ∀ f : (Fin N → ℝ) × ℝ → ℝ, Integrable f μ →
      ∫ p, f p ∂μ = ∫ v, ∫ s, f (v, s) ∂(κ (avg v)) ∂π := by
    intro f hf
    haveI : IsMarkovKernel (κ.comap (avg : (Fin N → ℝ) → ℝ) measurable_avg) :=
      Kernel.IsMarkovKernel.comap κ measurable_avg
    rw [hμd] at hf ⊢
    rw [Measure.integral_compProd hf]
    rfl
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
      rw [abs_of_nonneg (hwn i p)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hwle i p)).trans ?_
      have a := top_mem hp
      have c := hQ0 _ hs
      have d' := hQk _ hs
      exact abs_le.2 ⟨by linarith [a.1], by linarith [a.2]⟩
    have hui : ∀ i, ∫ z, pay i z.1 z.2 ∂σ = ∫ p, h i p ∂μ := by
      intro i
      obtain ⟨e, -⟩ := hI _ (hpm i) (hb i)
      rw [e]
      have haetop : ∀ᵐ p ∂μ, ∀ j, wt₀ p.1 j ≠ 0 → p.1 j = top p.1 := by
        have h' : ∀ᵐ v ∂μ.map Prod.fst, ∀ j, wt₀ v j ≠ 0 → v j = top v := by rw [hμ1]; exact hwtop
        exact ae_of_ae_map measurable_fst.aemeasurable h'
      have : ∀ w, ∫ p, wt w p * pay i (g w p).1 (g w p).2 ∂μ
          = ∫ p, if i = w then h i p else 0 ∂μ := by
        intro w
        refine integral_congr_ae ?_
        filter_upwards [haetop] with p htp
        simp only [hg, pay_bids i w p.1 _ hε]
        by_cases hiw : i = w
        · subst hiw
          rw [if_pos rfl, if_pos rfl, hh]
          simp only [hwt]
          by_cases hz : wt₀ p.1 i = 0
          · rw [hz, zero_mul, zero_mul]
          · rw [htp i hz]; ring
        · rw [if_neg hiw, if_neg hiw, mul_zero]
      rw [Finset.sum_congr rfl fun w _ => this w, Finset.sum_eq_single i]
      · simp
      · intro w _ hw
        simp [hw.symm]
      · exact fun hc => absurd (Finset.mem_univ _) hc
    set G : ℝ → ℝ := fun y => ∫ s, max (min (Q s) V) 0 ∂(κ y) with hG
    have hQcl : Measurable fun s => max (min (Q s) V) 0 :=
      (hQm.min measurable_const).max measurable_const
    have hGm : Measurable G :=
      (hQcl.stronglyMeasurable.integral_kernel (κ := κ)).measurable
    have hGb : ∀ y, |G y| ≤ V := by
      intro y
      have h1 : ∀ᵐ s ∂κ y, ‖max (min (Q s) V) 0‖ ≤ V := ae_of_all _ fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (min_le_right _ _) hV
      have := norm_integral_le_of_norm_le_const h1
      rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this
    have hQiv : ∀ v : Fin N → ℝ, (∀ᵐ s ∂κ (avg v), Q s = max (min (Q s) V) 0) →
        ∫ s, Q s ∂κ (avg v) = G (avg v) := fun v h => integral_congr_ae h
    have hQcln : ∀ᵐ p ∂μ, Q p.2 = max (min (Q p.2) V) 0 := by
      filter_upwards [hae_s] with p hs
      have a := hQ0 _ hs
      have b : Q p.2 ≤ V := (hQk _ hs).trans (by linarith)
      rw [min_eq_left b, max_eq_left a]
    have hq1 : ∫ p, wt i p * Q p.2 ∂μ = (∫ v, G (avg v) ∂π) / N := by
      have e : ∫ p, wt i p * Q p.2 ∂μ = ∫ p, wt i p * max (min (Q p.2) V) 0 ∂μ :=
        integral_congr_ae (by
          filter_upwards [hQcln] with p hp
          rw [← hp])
      have hint' : Integrable (fun p => wt i p * max (min (Q p.2) V) 0) μ := by
        refine hint _ ((hwm i).mul (hQcl.comp measurable_snd)) V (ae_of_all _ fun p => ?_)
        rw [abs_mul, abs_of_nonneg (hwn i p), abs_of_nonneg (le_max_right _ _)]
        exact (mul_le_of_le_one_left (le_max_right _ _) (hwle i p)).trans
          (max_le (min_le_right _ _) hV)
      rw [e, hcomp _ hint', ← hbs i G hGm ⟨V, hGb⟩]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      show ∫ s, wt₀ v i * max (min (Q s) V) 0 ∂κ (avg v) = wt₀ v i * G (avg v)
      rw [integral_const_mul]
    have hq2 : ∫ p, Q p.2 ∂μ = ∫ v, G (avg v) ∂π := by
      have hint' : Integrable (fun p : (Fin N → ℝ) × ℝ => max (min (Q p.2) V) 0) μ := by
        refine hint _ (hQcl.comp measurable_snd) V (ae_of_all _ fun p => ?_)
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (min_le_right _ _) hV
      rw [integral_congr_ae hQcln, hcomp _ hint']
    have hq3 : ∫ p, wt i p * top p.1 ∂μ = mN π / N := by
      have h' := integral_map (μ := μ) measurable_fst.aemeasurable
        (f := fun v => wt₀ v i * top v) ((hwm₀ i).mul measurable_top).aestronglyMeasurable
      rw [hμ1] at h'
      rw [← hbM i, h']
    have hwi : Integrable (wt i) μ := hint _ (hwm i) 1 (ae_of_all _ fun p => by
      rw [abs_of_nonneg (hwn i p)]; exact hwle i p)
    have hq4 : ∫ p, wt i p ∂μ = 1 / N := by
      have h' := integral_map (μ := μ) measurable_fst.aemeasurable
        (f := fun v => wt₀ v i) (hwm₀ i).aestronglyMeasurable
      rw [hμ1] at h'
      have h'' := hbs i (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩
      simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h''
      rw [← h'', h']
    have hwT : Integrable (fun p => wt i p * top p.1) μ := by
      refine hint _ ((hwm i).mul htopm) V ?_
      filter_upwards [hae_v] with p hp
      rw [abs_mul, abs_of_nonneg (hwn i p), abs_of_nonneg (top_mem hp).1]
      exact (mul_le_of_le_one_left (top_mem hp).1 (hwle i p)).trans (top_mem hp).2
    have hwQ : Integrable (fun p => wt i p * Q p.2) μ := by
      refine hint _ ((hwm i).mul (hQm.comp measurable_snd)) V ?_
      filter_upwards [hae_s] with p hs
      rw [abs_mul, abs_of_nonneg (hwn i p), abs_of_nonneg (hQ0 _ hs)]
      exact (mul_le_of_le_one_left (hQ0 _ hs) (hwle i p)).trans
        ((hQk _ hs).trans (by linarith))
    have e : ∫ p, h i p ∂μ = mN π / N - (∫ p, Q p.2 ∂μ) / N - ε * (1 / N) := by
      have e' : ∀ p, h i p = (wt i p * top p.1 - wt i p * Q p.2) - ε * wt i p := fun p => by
        simp only [hh]; ring
      have i1 : Integrable (fun p => wt i p * top p.1 - wt i p * Q p.2) μ := hwT.sub hwQ
      rw [integral_congr_ae (ae_of_all _ e'), integral_sub i1 (hwi.const_mul ε),
        integral_sub hwT hwQ, integral_const_mul, hq1, hq2, hq3, hq4]
    rw [hui, e, hEQ]
    ring
  -- integrals of functions of the rank against one value
  have hrank : ∀ (i : Fin N) (T : Set ℝ), MeasurableSet T →
      ∫ p, T.indicator (fun _ => p.1 i) p.2 ∂μ = ∫ s in Ioc (0:ℝ) 1, T.indicator x s := by
    intro i T hT
    have hxint : ∫ p, T.indicator x p.2 ∂μ = ∫ s in Ioc (0:ℝ) 1, T.indicator x s := by
      have h2 := integral_map (μ := μ) measurable_snd.aemeasurable (f := T.indicator x)
        (hxm.indicator hT).aestronglyMeasurable
      rw [hμ2] at h2
      exact h2.symm
    set g : ℝ → ℝ := fun y => ∫ s, T.indicator (fun _ => (1:ℝ)) s ∂(κ y) with hgT
    have h1m : Measurable (T.indicator (fun _ : ℝ => (1:ℝ))) := measurable_const.indicator hT
    have hgm' : Measurable g := (h1m.stronglyMeasurable.integral_kernel (κ := κ)).measurable
    have hgb : ∀ y, |g y| ≤ 1 := by
      intro y
      have h1 : ∀ᵐ s ∂κ y, ‖T.indicator (fun _ => (1:ℝ)) s‖ ≤ 1 := ae_of_all _ fun s => by
        by_cases h : s ∈ T <;> simp [h]
      have := norm_integral_le_of_norm_le_const h1
      rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this
    have hsplit : ∀ (f : (Fin N → ℝ) → ℝ), Measurable f → (∀ᵐ v ∂π, |f v| ≤ V) →
        ∫ p, T.indicator (fun _ => f p.1) p.2 ∂μ = ∫ v, f v * g (avg v) ∂π := by
      intro f hf hfb
      have e : ∀ p : (Fin N → ℝ) × ℝ, T.indicator (fun _ => f p.1) p.2
          = f p.1 * T.indicator (fun _ => (1:ℝ)) p.2 := fun p => by
        by_cases h : p.2 ∈ T <;> simp [h]
      have hfb' : ∀ᵐ p ∂μ, |f p.1| ≤ V := by
        have h' : ∀ᵐ v ∂μ.map Prod.fst, |f v| ≤ V := by rw [hμ1]; exact hfb
        exact ae_of_ae_map measurable_fst.aemeasurable h'
      have hi' : Integrable (fun p : (Fin N → ℝ) × ℝ =>
          f p.1 * T.indicator (fun _ => (1:ℝ)) p.2) μ := by
        refine hint _ ((hf.comp measurable_fst).mul (h1m.comp measurable_snd)) V ?_
        filter_upwards [hfb'] with p hp
        rw [abs_mul]
        refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans hp
        by_cases h : p.2 ∈ T <;> simp [h]
      rw [integral_congr_ae (ae_of_all _ e), hcomp _ hi']
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      show ∫ s, f v * T.indicator (fun _ => (1:ℝ)) s ∂κ (avg v) = f v * g (avg v)
      rw [integral_const_mul]
    have e1 := hsplit (fun v => v i) (measurable_pi_apply i) (by
      filter_upwards [hv] with v h
      rw [abs_of_nonneg (h i).1]; exact (h i).2)
    have e2 := hsplit avg measurable_avg (by
      filter_upwards [hv] with v h
      rw [abs_of_nonneg (avg_mem h).1]; exact (avg_mem h).2)
    rw [e1, ha i g hgm' hgb, ← e2, ← hxint]
    refine integral_congr_ae ?_
    filter_upwards [hμx] with p hp
    by_cases h : p.2 ∈ T <;> simp [h, hp]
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
        rw [Real.norm_eq_abs, abs_of_nonneg (hwn _ _ : 0 ≤ wt w p)]
        exact hwle _ _
      refine (Finset.sum_le_sum (g := fun w => ∫ p, wt w p * B p ∂μ) fun w _ =>
        integral_mono_ae (ei w) (hwB w) ?_).trans (le_of_eq ?_)
      · filter_upwards [h w] with p hp
        exact mul_le_mul_of_nonneg_left hp (hwn _ _)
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


/-- A permutation of the bidders that leaves the prior unchanged moves integrals. -/
lemma int_perm (e : Equiv.Perm (Fin N)) (he : π.map (fun v => v ∘ e) = π) (f : (Fin N → ℝ) → ℝ)
    (hf : Measurable f) : ∫ v, f (v ∘ e) ∂π = ∫ v, f v ∂π := by
  have hc : Measurable fun v : Fin N → ℝ => v ∘ e :=
    measurable_pi_iff.2 fun j => measurable_pi_apply (e j)
  conv_rhs => rw [← he]
  rw [integral_map hc.aemeasurable hf.aestronglyMeasurable]

lemma avg_comp (v : Fin N → ℝ) (e : Equiv.Perm (Fin N)) : avg (v ∘ e) = avg v := by
  unfold avg
  exact congrArg (· / (N:ℝ)) (Equiv.sum_comp e v)

/-- A prior invariant under a transitive set of permutations satisfies (a) and (b). -/
lemma transitive_ab (hv : Supported V π)
    (htr : ∀ i j : Fin N, ∃ e : Equiv.Perm (Fin N), π.map (fun v => v ∘ e) = π ∧ e i = j) :
    (∀ i, ∀ g : ℝ → ℝ, Measurable g → (∀ y, |g y| ≤ 1) →
      ∫ v, v i * g (avg v) ∂π = ∫ v, avg v * g (avg v) ∂π) ∧
    (∀ i, ∀ g : ℝ → ℝ, Measurable g → (∃ C, ∀ y, |g y| ≤ C) →
      ∫ v, share v i * g (avg v) ∂π = (∫ v, g (avg v) ∂π) / N) ∧
    (∀ i, ∫ v, share v i * top v ∂π = mN π / N) := by
  have hNr : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hV : 0 ≤ V := V_nonneg (avgLaw_supp hv)
  have key : ∀ (F : Fin N → (Fin N → ℝ) → ℝ), (∀ i, Measurable (F i)) →
      (∀ i (e : Equiv.Perm (Fin N)) v, F i (v ∘ e) = F (e i) v) →
      (∀ i, Integrable (F i) π) → ∀ i, ∫ v, F i v ∂π = (∫ v, ∑ j, F j v ∂π) / N := by
    intro F hF hperm hFi i
    have h : ∀ j, ∫ v, F j v ∂π = ∫ v, F i v ∂π := by
      intro j
      obtain ⟨e, he, hij⟩ := htr i j
      rw [← int_perm e he _ (hF i), ← hij]
      exact integral_congr_ae (ae_of_all _ fun v => (hperm i e v).symm)
    rw [integral_finsetSum _ fun j _ => hFi j, Finset.sum_congr rfl fun j _ => h j,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hNr]
  have hshare : ∀ (i : Fin N) (f : (Fin N → ℝ) → ℝ), Measurable f → ∀ C : ℝ,
      (∀ᵐ v ∂π, |f v| ≤ C) → Integrable (fun v => share v i * f v) π := by
    intro i f hf C hC
    refine Integrable.of_bound ((measurable_share i).mul hf).aestronglyMeasurable C ?_
    filter_upwards [hC] with v h
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (share_nonneg _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (share_le_one _ _)).trans h
  refine ⟨fun i g hg hgb => ?_, fun i g hg hgb => ?_, fun i => ?_⟩
  · have hi : ∀ j : Fin N, Integrable (fun v : Fin N → ℝ => v j * g (avg v)) π := by
      intro j
      refine Integrable.of_bound ((measurable_pi_apply j).mul
        (hg.comp measurable_avg)).aestronglyMeasurable V ?_
      filter_upwards [hv] with v h
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h j).1]
      exact (mul_le_of_le_one_right (h j).1 (hgb _)).trans (h j).2
    rw [key (fun j v => v j * g (avg v)) (fun j => (measurable_pi_apply j).mul
      (hg.comp measurable_avg)) (fun j e v => by simp only [avg_comp]; rfl) hi i,
      ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    show (∑ j, v j * g (avg v)) / N = avg v * g (avg v)
    rw [← Finset.sum_mul, avg]; ring
  · obtain ⟨C, hC⟩ := hgb
    rw [key (fun j v => share v j * g (avg v)) (fun j => (measurable_share j).mul
      (hg.comp measurable_avg)) (fun j e v => by simp only [avg_comp, share_comp])
      (fun j => hshare j _ (hg.comp measurable_avg) C (ae_of_all _ fun v => hC _)) i]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    show ∑ j, share v j * g (avg v) = g (avg v)
    rw [← Finset.sum_mul, sum_share, one_mul]
  · rw [key (fun j v => share v j * top v) (fun j => (measurable_share j).mul measurable_top)
      (fun j e v => by simp only [top_comp, share_comp])
      (fun j => hshare j _ measurable_top V (by
        filter_upwards [hv] with v h
        rw [abs_of_nonneg (top_mem h).1]; exact (top_mem h).2)) i, mN]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    show ∑ j, share v j * top v = top v
    rw [← Finset.sum_mul, sum_share, one_mul]

/-- **Upper bound.** Below the root `K` there is, for every `k` near `K`, an equilibrium with
revenue at most `E max v - N k`. -/
lemma exists_equilibrium (hN : 2 ≤ N) (hv : Supported V π) (hex : Exchangeable π) {k : ℝ}
    (hk : 0 < k) (hkm : k < mean (avgLaw π)) (hslack : 0 < mN π - N * k - Ry V π k) :
    ∃ σ, IsBCCE V π σ ∧ revenue σ ≤ mN π - N * k := by
  obtain ⟨ha, hbs, hbM⟩ := transitive_ab hv fun i j =>
    ⟨Equiv.swap i j, hex _, Equiv.swap_apply_left i j⟩
  refine exists_equilibrium_of hN hv ha share measurable_share share_nonneg sum_share
    (ae_of_all _ fun v i h => ?_) hbs hbM hk hkm hslack
  by_contra hc
  exact h (if_neg hc)

end Upper

/-! ## The guarantee -/

section Main

variable {N : ℕ} [NeZero N] {V : ℝ} {π : Measure (Fin N → ℝ)} [IsProbabilityMeasure π]

/-- The guarantee at the root, given the equilibria of the upper bound. -/
theorem guarantee_eq_of_equilibria (hN : 2 ≤ N) (hv : Supported V π)
    (H : ∀ k, 0 < k → k < mean (avgLaw π) → 0 < mN π - N * k - Ry V π k →
      ∃ σ, IsBCCE V π σ ∧ revenue σ ≤ mN π - N * k) {K : ℝ}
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
    exact H k (hk1.trans_le h1) (h2.trans_le hKm) (hslack k h1 h2)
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

/-- The guarantee at a positive root of `E max v - N K = R(K)`. -/
theorem guarantee_eq_of_root (hN : 2 ≤ N) (hv : Supported V π) (hex : Exchangeable π) {K : ℝ}
    (hK : 0 < K) (hroot : mN π - N * K = Ry V π K) : guarantee V π = Ry V π K :=
  guarantee_eq_of_equilibria hN hv (fun _ hk hkm hs => exists_equilibrium hN hv hex hk hkm hs)
    hK hroot

/-- **Exact guarantee under (a) and (b)** (Theorem 2 of the general theorems). -/
theorem guarantee_eq_of_ab (hN : 2 ≤ N) (hv : Supported V π)
    (ha : ∀ i, ∀ g : ℝ → ℝ, Measurable g → (∀ y, |g y| ≤ 1) →
      ∫ v, v i * g (avg v) ∂π = ∫ v, avg v * g (avg v) ∂π)
    (wt : (Fin N → ℝ) → Fin N → ℝ) (hwm : ∀ i, Measurable fun v => wt v i)
    (hw0 : ∀ v i, 0 ≤ wt v i) (hw1 : ∀ v, ∑ i, wt v i = 1)
    (hwtop : ∀ᵐ v ∂π, ∀ i, wt v i ≠ 0 → v i = top v)
    (hbs : ∀ i, ∀ g : ℝ → ℝ, Measurable g → (∃ C, ∀ y, |g y| ≤ C) →
      ∫ v, wt v i * g (avg v) ∂π = (∫ v, g (avg v) ∂π) / N)
    (hbM : ∀ i, ∫ v, wt v i * top v ∂π = mN π / N)
    {K : ℝ} (hK : 0 < K) (hroot : mN π - N * K = Ry V π K) : guarantee V π = Ry V π K :=
  guarantee_eq_of_equilibria hN hv
    (fun _ hk hkm hs => exists_equilibrium_of hN hv ha wt hwm hw0 hw1 hwtop hbs hbM hk hkm hs)
    hK hroot

/-- Exact guarantee for every prior invariant under a transitive group of permutations. -/
theorem guarantee_eq_of_transitive (hN : 2 ≤ N) (hv : Supported V π)
    (htr : ∀ i j : Fin N, ∃ e : Equiv.Perm (Fin N), π.map (fun v => v ∘ e) = π ∧ e i = j)
    {K : ℝ} (hK : 0 < K) (hroot : mN π - N * K = Ry V π K) : guarantee V π = Ry V π K := by
  obtain ⟨ha, hbs, hbM⟩ := transitive_ab hv htr
  refine guarantee_eq_of_ab hN hv ha share measurable_share share_nonneg sum_share
    (ae_of_all _ fun v i h => ?_) hbs hbM hK hroot
  by_contra hc
  exact h (if_neg hc)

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


section
set_option linter.all false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace B59

/-! ## Many buyers (Theorem 5 of the general theorems)

Independent values with a common law `η` on `[0,V]`: the guarantee tends to the mean value. -/

section Many

variable {V : ℝ} {η : Measure ℝ} [IsProbabilityMeasure η]

/-- Independent values with common law `η`. -/
def iid (η : Measure ℝ) (N : ℕ) : Measure (Fin N → ℝ) := Measure.pi fun _ => η

instance (N : ℕ) : IsProbabilityMeasure (iid η N) := by unfold iid; infer_instance

lemma iid_supp (hsupp : ∀ᵐ z ∂η, z ∈ Icc 0 V) (N : ℕ) : Supported V (iid η N) := by
  unfold Supported iid
  refine ae_all_iff.2 fun i => ?_
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin N => η) i).ae hsupp

lemma iid_exchangeable (N : ℕ) : Exchangeable (iid η N) := by
  intro e
  have hc : Measurable fun v : Fin N → ℝ => v ∘ e :=
    measurable_pi_iff.2 fun j => measurable_pi_apply (e j)
  show Measure.map (fun v => v ∘ e) (Measure.pi fun _ : Fin N => η) = Measure.pi fun _ : Fin N => η
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hc (MeasurableSet.univ_pi hs)]
  have : (fun v : Fin N → ℝ => v ∘ e) ⁻¹' (univ.pi s) = univ.pi fun j => s (e.symm j) := by
    ext v
    simp only [mem_preimage, mem_univ_pi, Function.comp_apply]
    constructor
    · intro h j
      simpa using h (e.symm j)
    · intro h i
      simpa using h (e i)
  rw [this, Measure.pi_pi]
  exact Equiv.prod_comp e.symm fun i => η (s i)

set_option maxHeartbeats 600000 in
/-- The mean distance of the average value from the mean is at most `(V+1)/sqrt N`. -/
lemma avg_dist (hsupp : ∀ᵐ z ∂η, z ∈ Icc 0 V) (N : ℕ) [NeZero N] :
    ∫ v, |avg v - mean η| ∂(iid η N) ≤ (V + 1) / Real.sqrt N := by
  have hV := V_nonneg hsupp
  have hNr : (0:ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hv := iid_supp hsupp N
  have hid : MemLp (fun z : ℝ => z) 2 η := by
    refine MemLp.of_bound aestronglyMeasurable_id V ?_
    filter_upwards [hsupp] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg hz.1]; exact hz.2
  have hvar1 : Var[fun z : ℝ => z; η] ≤ V ^ 2 := by
    refine (variance_le_expectation_sq aestronglyMeasurable_id).trans ?_
    have h := integral_mono_ae (μ := η) hid.integrable_sq (integrable_const (V^2)) (by
      filter_upwards [hsupp] with z hz
      exact pow_le_pow_left₀ hz.1 hz.2 2)
    simpa using h
  have hsum : Var[∑ i : Fin N, fun v : Fin N → ℝ => v i; iid η N] = N * Var[fun z : ℝ => z; η] := by
    have h := variance_sum_pi (μ := fun _ : Fin N => η) (X := fun _ z => z) fun _ => hid
    rw [iid, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have havg : (avg : (Fin N → ℝ) → ℝ) = fun v => (N:ℝ)⁻¹ * (∑ i : Fin N, fun v : Fin N → ℝ => v i) v := by
    funext v
    rw [Finset.sum_apply, avg, div_eq_inv_mul]
  have hvar : Var[(avg : (Fin N → ℝ) → ℝ); iid η N] ≤ V ^ 2 / N := by
    rw [havg, variance_const_mul, hsum]
    have e : ((N:ℝ)⁻¹) ^ 2 * (N * Var[fun z : ℝ => z; η]) = Var[fun z : ℝ => z; η] / N := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right hvar1 hNr.le
  have hEavg : ∫ v, avg v ∂(iid η N) = mean η := by
    have hc : ∀ i : Fin N, ∫ v, v i ∂(iid η N) = mean η := by
      intro i
      have h := integral_map (μ := iid η N) (measurable_pi_apply i).aemeasurable
        (f := fun z : ℝ => z) measurable_id.aestronglyMeasurable
      rw [show (iid η N).map (fun v => v i) = η from
        (measurePreserving_eval (fun _ : Fin N => η) i).map_eq] at h
      exact h.symm
    have hci : ∀ i : Fin N, Integrable (fun v : Fin N → ℝ => v i) (iid η N) := by
      intro i
      refine Integrable.of_bound (measurable_pi_apply i).aestronglyMeasurable V ?_
      filter_upwards [hv] with v h
      rw [Real.norm_eq_abs, abs_of_nonneg (h i).1]; exact (h i).2
    unfold avg
    rw [integral_div, integral_finsetSum _ fun i _ => hci i,
      Finset.sum_congr rfl fun i _ => hc i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel_left₀ _ hNr.ne']
  set δ := (V + 1) / Real.sqrt N with hδ
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hNr
  have hδ0 : 0 < δ := div_pos (by linarith) hs
  have hLp : MemLp (avg : (Fin N → ℝ) → ℝ) 2 (iid η N) := by
    refine MemLp.of_bound measurable_avg.aestronglyMeasurable V ?_
    filter_upwards [hv] with v h
    rw [Real.norm_eq_abs, abs_of_nonneg (avg_mem h).1]; exact (avg_mem h).2
  have hsq : ∫ v, (avg v - mean η) ^ 2 ∂(iid η N) ≤ δ ^ 2 := by
    have h := variance_eq_integral (μ := iid η N) measurable_avg.aemeasurable
    rw [hEavg] at h
    rw [← h]
    refine hvar.trans ?_
    rw [hδ, div_pow, Real.sq_sqrt hNr.le]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hV (by linarith) 2) hNr.le
  have hi2 : Integrable (fun v => (avg v - mean η) ^ 2) (iid η N) :=
    (hLp.sub (memLp_const (mean η))).integrable_sq
  have hi1 : Integrable (fun v => |avg v - mean η|) (iid η N) :=
    (((hLp.sub (memLp_const (mean η))).integrable (by norm_num)).abs)
  have i3 : Integrable (fun v => ((avg v - mean η) ^ 2 / δ + δ) / 2) (iid η N) :=
    ((hi2.div_const δ).add (integrable_const δ)).div_const 2
  have hpt : ∀ x : ℝ, |x| ≤ (x ^ 2 / δ + δ) / 2 := by
    intro x
    have h1 := sq_nonneg (|x| - δ)
    rw [sub_sq, sq_abs] at h1
    have h3 : 2 * |x| - δ ≤ x ^ 2 / δ := by
      rw [le_div_iff₀ hδ0]; nlinarith only [h1]
    linarith
  have h : ∫ v, |avg v - mean η| ∂(iid η N)
      ≤ ∫ v, ((avg v - mean η) ^ 2 / δ + δ) / 2 ∂(iid η N) :=
    integral_mono hi1 i3 (fun v => hpt (avg v - mean η))
  have e : ∫ v, ((avg v - mean η) ^ 2 / δ + δ) / 2 ∂(iid η N)
      = ((∫ v, (avg v - mean η) ^ 2 ∂(iid η N)) / δ + δ) / 2 := by
    rw [integral_div, integral_add (hi2.div_const δ) (integrable_const δ), integral_div,
      integral_const, probReal_univ, one_smul]
  have h2 : (∫ v, (avg v - mean η) ^ 2 ∂(iid η N)) / δ ≤ δ := by
    rw [div_le_iff₀ hδ0, ← sq]; exact hsq
  rw [e] at h
  linarith only [h, h2]

/-- `Phi q` of the average value is close to `q` times the mean. -/
lemma Phi_near (hsupp : ∀ᵐ z ∂η, z ∈ Icc 0 V) (N : ℕ) [NeZero N] {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    q * mean η - (V + 1) / Real.sqrt N ≤ Phi (avgLaw (iid η N)) V q := by
  have hV := V_nonneg hsupp
  set ν := avgLaw (iid η N) with hν
  have hsν : ∀ᵐ z ∂ν, z ∈ Icc 0 V := avgLaw_supp (iid_supp hsupp N)
  set m := mean η with hm
  have hxm : Measurable (qf ν V) := (qf_mono hV).measurable
  have h1 : ∫ s in Ioc (0:ℝ) 1, |qf ν V s - m| = ∫ v, |avg v - m| ∂(iid η N) := by
    have a := integral_map (μ := volume.restrict (Ioc (0:ℝ) 1)) hxm.aemeasurable
      (f := fun z => |z - m|) (by exact (measurable_id.sub_const m).abs.aestronglyMeasurable)
    rw [map_qf hsν] at a
    have b := integral_map (μ := iid η N) measurable_avg.aemeasurable
      (f := fun z => |z - m|) (by exact (measurable_id.sub_const m).abs.aestronglyMeasurable)
    rw [← a, hν]
    exact b
  have h2 : IntervalIntegrable (fun s => |qf ν V s - m|) volume 0 1 :=
    ((qf_int hV 0 1).sub intervalIntegrable_const).abs
  have h3 : ∫ s in (0:ℝ)..q, |qf ν V s - m| ≤ ∫ s in (0:ℝ)..1, |qf ν V s - m| :=
    intervalIntegral.integral_mono_interval le_rfl hq.1 hq.2 (ae_of_all _ fun _ => abs_nonneg _) h2
  have h4 : ∫ s in (0:ℝ)..q, (m - |qf ν V s - m|) ≤ Phi ν V q := by
    refine intervalIntegral.integral_mono_on hq.1 (intervalIntegrable_const.sub
      (((qf_int hV 0 q).sub intervalIntegrable_const).abs)) (qf_int hV 0 q) fun s _ => ?_
    have := neg_abs_le (qf ν V s - m)
    linarith
  rw [intervalIntegral.integral_sub (g := fun s => |qf ν V s - m|) intervalIntegrable_const
    (((qf_int hV 0 q).sub intervalIntegrable_const).abs), intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] at h4
  rw [intervalIntegral.integral_of_le zero_le_one, h1] at h3
  have h5 := avg_dist hsupp N
  rw [← hm] at h5
  linarith

lemma mean_iid (hsupp : ∀ᵐ z ∂η, z ∈ Icc 0 V) (N : ℕ) [NeZero N] :
    mean (avgLaw (iid η N)) = mean η := by
  have hv := iid_supp hsupp N
  have hNr : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hci : ∀ i : Fin N, Integrable (fun v : Fin N → ℝ => v i) (iid η N) := by
    intro i
    refine Integrable.of_bound (measurable_pi_apply i).aestronglyMeasurable V ?_
    filter_upwards [hv] with v h
    rw [Real.norm_eq_abs, abs_of_nonneg (h i).1]; exact (h i).2
  have hc : ∀ i : Fin N, ∫ v, v i ∂(iid η N) = mean η := by
    intro i
    have h := integral_map (μ := iid η N) (measurable_pi_apply i).aemeasurable
      (f := fun z : ℝ => z) measurable_id.aestronglyMeasurable
    rw [show (iid η N).map (fun v => v i) = η from
      (measurePreserving_eval (fun _ : Fin N => η) i).map_eq] at h
    exact h.symm
  rw [mean_avgLaw]
  unfold avg
  rw [integral_div, integral_finsetSum _ fun i _ => hci i,
    Finset.sum_congr rfl fun i _ => hc i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_div_cancel_left₀ _ hNr]

/-- **Many buyers.** For independent values with a common law on `[0,V]` the revenue guarantee
tends to the mean value as the number of buyers grows. -/
theorem guarantee_tendsto_mean (hsupp : ∀ᵐ z ∂η, z ∈ Icc 0 V) :
    Tendsto (fun n => guarantee V (iid η (n + 2))) atTop (𝓝 (mean η)) := by
  have hV := V_nonneg hsupp
  set m := mean η with hm
  have hm0 : 0 ≤ m := mean_nonneg hsupp
  -- the guarantee as `R(K)`
  have H : ∀ n : ℕ, ∃ K : ℝ, 0 ≤ K ∧ K ≤ V / (n + 2 : ℕ) ∧
      guarantee V (iid η (n+2)) = Rf (avgLaw (iid η (n+2))) V K := by
    intro n
    obtain ⟨K, hK, hroot, hg, -, -⟩ := revenue_guarantee (N := n + 2) (by omega)
      (iid_supp hsupp (n+2)) (iid_exchangeable (n+2))
    refine ⟨K, hK, ?_, hg⟩
    have hsν : ∀ᵐ z ∂avgLaw (iid η (n+2)), z ∈ Icc 0 V := avgLaw_supp (iid_supp hsupp (n+2))
    have hR : 0 ≤ Ry V (iid η (n+2)) K := Rf_nonneg hsν K
    have hM : mN (iid η (n+2)) ≤ V := by
      have h := integral_mono_ae (int_top (iid_supp hsupp (n+2))) (integrable_const V) (by
        filter_upwards [iid_supp hsupp (n+2)] with v h using (top_mem h).2)
      simpa [mN] using h
    rw [le_div_iff₀ (Nat.cast_pos.2 (by omega : 0 < n + 2)), mul_comm]
    linarith
  have hsν : ∀ n : ℕ, ∀ᵐ z ∂avgLaw (iid η (n+2)), z ∈ Icc 0 V := fun n =>
    avgLaw_supp (iid_supp hsupp (n+2))
  have hup : ∀ n : ℕ, guarantee V (iid η (n+2)) ≤ m := by
    intro n
    obtain ⟨K, hK, -, hg⟩ := H n
    rw [hg]
    refine (Rf_anti (hsν n) le_rfl hK).trans ((Rf_zero_le (hsν n)).trans ?_)
    rw [mean_iid hsupp]
  -- the lower estimate
  set e : ℕ → ℝ := fun n => (V + 1) / Real.sqrt ((n + 2 : ℕ) : ℝ) + V / ((n + 2 : ℕ) : ℝ) with he
  have hN : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have he0 : Tendsto e atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (V + 1) / Real.sqrt ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hN)
    have h2 : Tendsto (fun n : ℕ => V / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hN
    simpa [he] using h1.add h2
  have hlow : ∀ δ ∈ Ioo (0:ℝ) 1, ∀ n : ℕ,
      (1 - δ) * (m - e n / δ) ≤ guarantee V (iid η (n+2)) := by
    intro δ hδ n
    obtain ⟨K, hK, hKV, hg⟩ := H n
    rw [hg]
    have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
    have h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
    have hδI : δ ∈ Icc (0:ℝ) 1 := ⟨hδ.1.le, hδ.2.le⟩
    set ν := avgLaw (iid η (n+2)) with hν
    have h1 : ∫ q in δ..1, Qp ν V K q ≤ Rf ν V K := by
      refine intervalIntegral.integral_mono_interval hδ.1.le hδ.2.le le_rfl ?_
        (Qp_int (hsν n) hK h01 h11)
      exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun q hq => Qp_nonneg hq.1.le)
    have h2 : ∫ q in δ..1, (m - e n / δ) ≤ ∫ q in δ..1, Qp ν V K q := by
      refine intervalIntegral.integral_mono_on hδ.2.le intervalIntegrable_const
        (Qp_int (hsν n) hK hδI h11) fun q hq => ?_
      have hq0 : 0 < q := hδ.1.trans_le hq.1
      have h3 := Phi_near hsupp (n+2) (q := q) ⟨hq0.le, hq.2⟩
      rw [← hν, ← hm] at h3
      have h4 : m - e n / q ≤ Qp ν V K q := by
        rw [Qp, le_div_iff₀ hq0, sub_mul, div_mul_cancel₀ _ hq0.ne']
        refine le_trans ?_ (le_max_left _ _)
        simp only [he]
        linarith
      have h5 : e n / q ≤ e n / δ := by
        refine div_le_div_of_nonneg_left ?_ hδ.1 hq.1
        simp only [he]
        exact add_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _))
          (div_nonneg hV (Nat.cast_nonneg _))
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    exact h2.trans h1
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  set δ := min (1/2) (ε / (2 * (m + 1))) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδm : δ * m < ε / 2 + 0 := by
    have h1 : δ * (2 * (m + 1)) ≤ ε := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
    nlinarith
  have hlim : ∀ᶠ n in atTop, e n < δ * (ε / 2) :=
    he0.eventually_lt_const (mul_pos hδ0 (by linarith))
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 hlim
  refine ⟨n0, fun n hn => ?_⟩
  have h1 := hlow δ ⟨hδ0, hδ1⟩ n
  have h2 := hup n
  have h3 : e n / δ < ε / 2 := by
    rw [div_lt_iff₀ hδ0, mul_comm]; exact hn0 n hn
  have h4 : 0 ≤ e n / δ := by
    refine div_nonneg ?_ hδ0.le
    simp only [he]
    exact add_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _))
      (div_nonneg hV (Nat.cast_nonneg _))
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
  nlinarith

end Many
end B59

end


section
set_option linter.all false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace B59

/-! ## Different value laws: the revenue function of one marginal -/

section Atomless

variable {V : ℝ} {η : Measure ℝ} [IsProbabilityMeasure η] [NullSingletonClass η]
  (hsupp : ∀ᵐ z ∂η, z ∈ Icc 0 V)
include hsupp

lemma qf_pos {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) : 0 < qf η V s := by
  have hV := V_nonneg hsupp
  refine (qf_mem hV s).1.lt_of_ne fun h => ?_
  have h1 := cdf_qf hsupp hs
  rw [← h, cdf_eq_real] at h1
  have h2 : η.real (Iic 0) = 0 := by
    rw [measureReal_def, ← measure_congr Iio_ae_eq_Iic, measure_mono_null
      (t := {z | ¬ z ∈ Icc 0 V}) (fun z hz h' => absurd h'.1 (not_le.2 hz)) (ae_iff.1 hsupp),
      ENNReal.toReal_zero]
  linarith [hs.1]

lemma mean_pos_atomless : 0 < mean η := by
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

lemma Phi_pos {q : ℝ} (hq : q ∈ Ioc (0:ℝ) 1) : 0 < Phi η V q := by
  have hV := V_nonneg hsupp
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (qf_int hV 0 q) (fun s hs => ?_) hq.1
  exact qf_pos hsupp ⟨hs.1, hs.2.le.trans hq.2⟩

omit [NullSingletonClass η] in
/-- Right continuity of the revenue function at zero. -/
lemma Rf_zero_near {k δ : ℝ} (hk : 0 ≤ k) (hδ : δ ∈ Ioc (0:ℝ) 1) :
    Rf η V 0 - Rf η V k ≤ mean η * δ + k * -Real.log δ := by
  have hV := V_nonneg hsupp
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have hδI : δ ∈ Icc (0:ℝ) 1 := ⟨hδ.1.le, hδ.2⟩
  have i0 := Qp_int hsupp (k := 0) le_rfl h01 hδI
  have i1 := Qp_int hsupp (k := 0) le_rfl hδI h11
  have j0 := Qp_int hsupp hk h01 hδI
  have j1 := Qp_int hsupp hk hδI h11
  unfold Rf
  rw [← intervalIntegral.integral_add_adjacent_intervals i0 i1,
    ← intervalIntegral.integral_add_adjacent_intervals j0 j1]
  have a : ∫ q in (0:ℝ)..δ, Qp η V 0 q ≤ mean η * δ := by
    have h := intervalIntegral.integral_mono_on hδ.1.le i0 (intervalIntegrable_const (c := mean η))
      fun q hq => Qp_le hsupp le_rfl ⟨hq.1, hq.2.trans hδ.2⟩
    rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at h
  have b : 0 ≤ ∫ q in (0:ℝ)..δ, Qp η V k q :=
    intervalIntegral.integral_nonneg hδ.1.le fun q hq => Qp_nonneg hq.1
  have c : ∫ q in δ..1, Qp η V 0 q ≤ ∫ q in δ..1, (Qp η V k q + k * q⁻¹) := by
    refine intervalIntegral.integral_mono_on hδ.2 i1 (j1.add ((inv_int hsupp hδ.1 hδ.2).const_mul k))
      fun q hq => ?_
    have hq0 : 0 < q := hδ.1.trans_le hq.1
    unfold Qp
    rw [← div_eq_mul_inv, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hq0.le
    rw [sub_zero]
    have h1 := le_max_left (Phi η V q - k) 0
    have h2 := le_max_right (Phi η V q - k) 0
    exact max_le (by linarith) (by linarith)
  rw [intervalIntegral.integral_add j1 ((inv_int hsupp hδ.1 hδ.2).const_mul k),
    intervalIntegral.integral_const_mul, int_inv hsupp hδ.1 hδ.2] at c
  linarith

omit [NullSingletonClass η] in
lemma Rf_contOn (hm : 0 < mean η) : ContinuousOn (Rf η V) (Ici 0) := by
  intro k hk
  rcases (mem_Ici.1 hk).eq_or_lt with h | h
  · subst h
    refine Metric.continuousWithinAt_iff.2 fun ε hε => ?_
    set δ := min 1 (ε / (2 * (mean η + 1))) with hδ
    have hδ0 : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hA : mean η * δ ≤ ε / 2 := by
      have h1 : δ * (2 * (mean η + 1)) ≤ ε := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
      nlinarith
    have hlog : 0 ≤ -Real.log δ := neg_nonneg.2 (Real.log_nonpos hδ0.le hδ1)
    refine ⟨ε / (2 * (-Real.log δ + 1)), div_pos hε (by linarith), fun x hx hd => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx] at hd
    have h1 := Rf_zero_near hsupp (k := x) hx ⟨hδ0, hδ1⟩
    have h2 := Rf_anti hsupp le_rfl (show (0:ℝ) ≤ x from hx)
    have h3 : x * (2 * (-Real.log δ + 1)) < ε := (lt_div_iff₀ (by linarith)).1 hd
    have h4 : x * -Real.log δ < ε / 2 := by nlinarith [show (0:ℝ) ≤ x from hx]
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · refine ContinuousAt.continuousWithinAt ?_
    set k1 := min (k / 2) (mean η) with hk1
    have hk10 : 0 < k1 := lt_min (by linarith) hm
    have hlip : LipschitzOnWith (-Real.log (k1 / mean η)).toNNReal (Rf η V) (Ici k1) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [Real.dist_eq, Real.dist_eq]
      refine (Rf_lip hsupp hk10 (min_le_right _ _) hx hy).trans ?_
      exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _)
    exact hlip.continuousOn.continuousAt (Ici_mem_nhds ((min_le_left _ _).trans_lt (by linarith)))

omit [NullSingletonClass η] in
lemma Rf_strict {k k' : ℝ} (hk : 0 ≤ k) (h : k < k') (h' : k' ≤ mean η) :
    Rf η V k' < Rf η V k := by
  have hV := V_nonneg hsupp
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have h1 : Phi η V 1 = mean η := Phi_one hsupp
  have hev : ∀ᶠ q in 𝓝 (1:ℝ), k < Phi η V q :=
    (Phi_cont hV).continuousAt.eventually_const_lt (by rw [h1]; linarith)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set c := max (1 - ε / 2) (1/2) with hc
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hc1 : c < 1 := max_lt (by linarith) (by norm_num)
  have hcI : c ∈ Icc (0:ℝ) 1 := ⟨hc0.le, hc1.le⟩
  have hk' : 0 ≤ k' := hk.trans h.le
  have split : ∀ x, 0 ≤ x → Rf η V x = (∫ q in (0:ℝ)..c, Qp η V x q) + ∫ q in c..1, Qp η V x q :=
    fun x hx => (intervalIntegral.integral_add_adjacent_intervals (Qp_int hsupp hx h01 hcI)
      (Qp_int hsupp hx hcI h11)).symm
  rw [split k hk, split k' hk']
  have a : ∫ q in (0:ℝ)..c, Qp η V k' q ≤ ∫ q in (0:ℝ)..c, Qp η V k q :=
    intervalIntegral.integral_mono_on hc0.le (Qp_int hsupp hk' h01 hcI) (Qp_int hsupp hk h01 hcI)
      fun q hq => div_le_div_of_nonneg_right (max_le_max (by linarith) le_rfl) hq.1
  have b : ∫ q in c..1, Qp η V k' q < ∫ q in c..1, Qp η V k q := by
    have hcont : ∀ x, ContinuousOn (Qp η V x) (Icc c 1) := fun x =>
      ((((Phi_cont hV).sub continuous_const).max continuous_const).continuousOn).div
        continuousOn_id fun q hq => (hc0.trans_le hq.1).ne'
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hc1
      (hcont k') (hcont k) (fun q hq => ?_) ⟨1, ⟨hc1.le, le_rfl⟩, ?_⟩
    · exact div_le_div_of_nonneg_right (max_le_max (by linarith) le_rfl) (hc0.trans hq.1).le
    · unfold Qp
      rw [h1, div_one, div_one, max_eq_left (by linarith), max_eq_left (by linarith)]
      linarith
  linarith

end Atomless

/-! ## The inverse `kappa` of the revenue function -/

section Kappa

variable {V : ℝ} {η : Measure ℝ} [IsProbabilityMeasure η]

/-- `kappa(R) = inf {K ≥ 0 : R(K) ≤ R}`. -/
def kap (η : Measure ℝ) (V R : ℝ) : ℝ := sInf {k | 0 ≤ k ∧ Rf η V k ≤ R}

variable (hsupp : ∀ᵐ z ∂η, z ∈ Icc 0 V) (hm : 0 < mean η)
include hsupp hm

lemma kap_set_ne {R : ℝ} (hR : 0 ≤ R) : (mean η) ∈ {k | 0 ≤ k ∧ Rf η V k ≤ R} :=
  ⟨hm.le, (Rf_of_mean_le hsupp le_rfl).le.trans hR⟩

lemma kap_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ kap η V R :=
  le_csInf ⟨_, kap_set_ne hsupp hm hR⟩ fun _ h => h.1

lemma kap_le {R k : ℝ} (hk : 0 ≤ k) (h : Rf η V k ≤ R) : kap η V R ≤ k :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨hk, h⟩

lemma kap_le_mean {R : ℝ} (hR : 0 ≤ R) : kap η V R ≤ mean η :=
  kap_le hsupp hm hm.le (kap_set_ne hsupp hm hR).2

lemma kap_spec {R : ℝ} (hR : 0 ≤ R) : Rf η V (kap η V R) ≤ R := by
  have hcl : IsClosed {k | 0 ≤ k ∧ Rf η V k ≤ R} := by
    have : {k | 0 ≤ k ∧ Rf η V k ≤ R} = Ici 0 ∩ Rf η V ⁻¹' Iic R := by
      ext; simp
    rw [this]
    exact (Rf_contOn hsupp hm).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
  exact (hcl.csInf_mem ⟨_, kap_set_ne hsupp hm hR⟩ ⟨0, fun _ h => h.1⟩).2

lemma kap_eq {R : ℝ} (hR : 0 ≤ R) (hpos : 0 < kap η V R) : Rf η V (kap η V R) = R := by
  refine le_antisymm (kap_spec hsupp hm hR) (le_of_not_gt fun hlt => ?_)
  have hc : ContinuousAt (Rf η V) (kap η V R) :=
    (Rf_contOn hsupp hm).continuousAt (Ici_mem_nhds hpos)
  have h1 : ∀ᶠ k in 𝓝 (kap η V R), Rf η V k < R ∧ 0 < k :=
    (hc.eventually_lt_const hlt).and (eventually_gt_nhds hpos)
  have h2 : ∀ᶠ k in 𝓝[<] (kap η V R), (Rf η V k < R ∧ 0 < k) ∧ k < kap η V R :=
    (h1.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨k, ⟨hk1, hk2⟩, hk3⟩ := h2.exists
  exact absurd (kap_le hsupp hm hk2.le hk1.le) (not_le.2 hk3)

/-- `kappa` of the revenue at `k` is `k`. -/
lemma kap_Rf {k : ℝ} (hk : 0 ≤ k) (h : k ≤ mean η) : kap η V (Rf η V k) = k := by
  have hR := Rf_nonneg hsupp k
  refine le_antisymm (kap_le hsupp hm hk le_rfl) (le_of_not_gt fun hlt => ?_)
  have h1 := Rf_strict hsupp (kap_nonneg hsupp hm hR) hlt h
  exact absurd (kap_spec hsupp hm hR) (not_le.2 h1)

lemma kap_anti {R R' : ℝ} (hR : 0 ≤ R) (h : R ≤ R') : kap η V R' ≤ kap η V R :=
  kap_le hsupp hm (kap_nonneg hsupp hm hR) ((kap_spec hsupp hm hR).trans h)

lemma kap_contOn : ContinuousOn (kap η V) (Ici 0) := by
  intro R hR
  have hR0 : (0:ℝ) ≤ R := hR
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rcases lt_or_ge a 0 with h | h
    · filter_upwards [self_mem_nhdsWithin] with R' hR'
      exact h.trans_le (kap_nonneg hsupp hm hR')
    have h1 : R < Rf η V a := lt_of_not_ge fun hc => absurd (kap_le hsupp hm h hc) (not_le.2 ha)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds h1)] with R' hR' hlt
    refine lt_of_not_ge fun hc => ?_
    have h2 := Rf_anti hsupp (kap_nonneg hsupp hm hR') hc
    exact absurd (h2.trans (kap_spec hsupp hm hR')) (not_le.2 hlt)
  · rcases lt_or_ge (mean η) a with h | h
    · filter_upwards [self_mem_nhdsWithin] with R' hR'
      exact (kap_le_mean hsupp hm hR').trans_lt h
    obtain ⟨b, hb1, hb2⟩ := exists_between ha
    have h0 := kap_nonneg hsupp hm hR0
    have h1 : Rf η V b < R :=
      (Rf_strict hsupp h0 hb1 (hb2.le.trans h)).trans_le (kap_spec hsupp hm hR0)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h1)] with R' hR'
    exact (kap_le hsupp hm (h0.trans hb1.le) (le_of_lt hR')).trans_lt hb2

end Kappa

/-! ## Zhang's bound for different value laws -/

section Bound

variable {N : ℕ} [NeZero N] {V : ℝ} {π : Measure (Fin N → ℝ)} [IsProbabilityMeasure π]

/-- The law of the value of bidder `i`. -/
def marg (π : Measure (Fin N → ℝ)) (i : Fin N) : Measure ℝ := π.map fun v => v i

instance (i : Fin N) : IsProbabilityMeasure (marg π i) :=
  ⟨by rw [marg, Measure.map_apply (measurable_pi_apply i) MeasurableSet.univ]; simp⟩

/-- **Zhang's bound** (Theorems 4 and 5): the smallest `R` with
`sum_i kappa_i(R) ≤ E max v - R`. -/
def zbound (V : ℝ) (π : Measure (Fin N → ℝ)) : ℝ :=
  sInf {R | 0 ≤ R ∧ ∑ i, kap (marg π i) V R ≤ mN π - R}

lemma marg_supp (hv : Supported V π) (i : Fin N) : ∀ᵐ z ∂marg π i, z ∈ Icc 0 V := by
  refine (ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_Icc).2 ?_
  filter_upwards [hv] with v h using h i

lemma coord_int (hv : Supported V π) (i : Fin N) : Integrable (fun v => v i) π :=
  Integrable.of_bound (measurable_pi_apply i).aestronglyMeasurable V (by
    filter_upwards [hv] with v h
    rw [Real.norm_eq_abs, abs_of_nonneg (h i).1]; exact (h i).2)

lemma mean_marg (i : Fin N) : mean (marg π i) = ∫ v, v i ∂π := by
  exact integral_map (μ := π) (measurable_pi_apply i).aemeasurable (f := fun z : ℝ => z)
    measurable_id.aestronglyMeasurable

lemma mN_le_sum (hv : Supported V π) : mN π ≤ ∑ i, mean (marg π i) := by
  have h1 : mN π ≤ ∫ v, ∑ i, v i ∂π := by
    rw [mN]
    refine integral_mono_ae (int_top hv) (integrable_finsetSum _ fun i _ => coord_int hv i) ?_
    filter_upwards [hv] with v h
    obtain ⟨i, hi⟩ := exists_top v
    rw [← hi]
    exact Finset.single_le_sum (f := v) (fun j _ => (h j).1) (Finset.mem_univ i)
  rw [integral_finsetSum _ fun i _ => coord_int hv i] at h1
  exact h1.trans (le_of_eq (Finset.sum_congr rfl fun i _ => (mean_marg i).symm))

lemma mean_marg_le_mN (hv : Supported V π) (i : Fin N) : mean (marg π i) ≤ mN π := by
  rw [mean_marg, mN]
  exact integral_mono_ae (coord_int hv i) (int_top hv) (ae_of_all _ fun v => le_top v i)

/-! ### Equilibria with any split of the ties

The limit of equilibria need not split ties equally. `IsRelaxed` allows any split `w` among the
highest bids and asks for the deviation inequality against `M_i ≤ d`. -/

structure IsRelaxed (V : ℝ) (π : Measure (Fin N → ℝ)) (hN : 2 ≤ N)
    (σ : Measure ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ))) : Prop where
  prob : IsProbabilityMeasure σ
  values : σ.map Prod.fst = π
  bids : ∀ᵐ z ∂σ, ∀ i, z.2.1 i ∈ Icc 0 V
  wnn : ∀ᵐ z ∂σ, ∀ i, 0 ≤ z.2.2 i
  wsum : ∀ᵐ z ∂σ, ∑ i, z.2.2 i = 1
  wtop : ∀ᵐ z ∂σ, ∀ i, z.2.2 i * (top z.2.1 - z.2.1 i) = 0
  obey : ∀ i, ∀ d ∈ Icc 0 V,
    ∫ z, (if others i hN z.2.1 ≤ d then z.1 i - d else 0) ∂σ
      ≤ ∫ z, z.2.2 i * (z.1 i - top z.2.1) ∂σ

variable (hN : 2 ≤ N)

/-- Revenue of a relaxed equilibrium. -/
def rrev (σ : Measure ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ))) : ℝ := ∫ z, top z.2.1 ∂σ

variable {σ : Measure ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ))}

/-- Payoff of `i`. -/
def rU (σ : Measure ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ))) (i : Fin N) : ℝ :=
  ∫ z, z.2.2 i * (z.1 i - top z.2.1) ∂σ

lemma measurable_M (i : Fin N) :
    Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) => others i hN z.2.1 :=
  (measurable_others hN i).comp (measurable_fst.comp measurable_snd)

lemma measurable_B :
    Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) => top z.2.1 :=
  measurable_top.comp (measurable_fst.comp measurable_snd)

lemma measurable_X (i : Fin N) :
    Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) => z.1 i :=
  (measurable_pi_apply i).comp measurable_fst

variable (hv : Supported V π) (hσ : IsRelaxed V π hN σ)
include hv hσ

lemma r_values : ∀ᵐ z ∂σ, ∀ i, z.1 i ∈ Icc 0 V := by
  have h : ∀ᵐ v ∂σ.map Prod.fst, ∀ i, v i ∈ Icc 0 V := by rw [hσ.values]; exact hv
  exact ae_of_ae_map measurable_fst.aemeasurable h

lemma r_law (i : Fin N) : σ.map (fun z => z.1 i) = marg π i := by
  rw [marg, ← hσ.values, Measure.map_map (measurable_pi_apply i) measurable_fst]
  rfl

lemma r_M_mem (i : Fin N) : ∀ᵐ z ∂σ, others i hN z.2.1 ∈ Icc 0 V := by
  filter_upwards [hσ.bids] with z h
  exact ⟨others_nonneg hN i fun j => (h j).1, (others_le_top hN i z.2.1).trans (top_mem h).2⟩

lemma r_Bi : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) => top z.2.1) σ := by
  haveI := hσ.prob
  refine Integrable.of_bound measurable_B.aestronglyMeasurable V ?_
  filter_upwards [hσ.bids] with z h
  rw [Real.norm_eq_abs, abs_of_nonneg (top_mem h).1]; exact (top_mem h).2

lemma r_Mi (i : Fin N) : Integrable (fun z => others i hN z.2.1) σ := by
  haveI := hσ.prob
  refine Integrable.of_bound (measurable_M hN i).aestronglyMeasurable V ?_
  filter_upwards [r_M_mem hN hv hσ i] with z h
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2

lemma r_dev (i : Fin N) {d : ℝ} (hd : 0 ≤ d) :
    ∫ z, (if others i hN z.2.1 ≤ d then z.1 i - d else 0) ∂σ
      = ∫ z, {z | others i hN z.2.1 ≤ d}.indicator (fun z => z.1 i) z ∂σ
        - d * σ.real {z | others i hN z.2.1 ≤ d} := by
  haveI := hσ.prob
  have hA : MeasurableSet {z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) | others i hN z.2.1 ≤ d} :=
    measurableSet_le (measurable_M hN i) measurable_const
  have hXi : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) => z.1 i) σ := by
    refine Integrable.of_bound (measurable_X i).aestronglyMeasurable V ?_
    filter_upwards [r_values hN hv hσ] with z h
    rw [Real.norm_eq_abs, abs_of_nonneg (h i).1]; exact (h i).2
  have h1 : Integrable ({z | others i hN z.2.1 ≤ d}.indicator (1 : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) → ℝ)) σ :=
    (integrable_const (1:ℝ)).indicator hA
  rw [← integral_indicator_one hA, ← integral_const_mul, ← integral_sub (hXi.indicator hA)
    (h1.const_mul d)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases h : others i hN z.2.1 ≤ d <;> simp [h]

lemma rU_nonneg (i : Fin N) : 0 ≤ rU σ i := by
  have hV : 0 ≤ V := V_nonneg (marg_supp hv i)
  refine le_trans ?_ (hσ.obey i 0 ⟨le_rfl, hV⟩)
  refine integral_nonneg_of_ae ?_
  filter_upwards [r_values hN hv hσ] with z h
  show (0:ℝ) ≤ _
  split
  · rw [sub_zero]; exact (h i).1
  · exact le_rfl

variable [hat : ∀ i, NullSingletonClass (marg π i)]

/-- The quantile of the highest competing bid lies above `(Phi_i(q) - u_i)^+ / q`. -/
lemma r_quantile (i : Fin N) :
    ∀ q ∈ Ioc (0:ℝ) 1, Qp (marg π i) V (rU σ i) q ≤ qf (σ.map fun z => others i hN z.2.1) V q := by
  haveI := hσ.prob
  have hsupp := marg_supp hv i
  haveI : IsProbabilityMeasure (σ.map fun z => others i hN z.2.1) :=
    ⟨by rw [Measure.map_apply (measurable_M hN i) MeasurableSet.univ]; simp⟩
  refine price_le_quantile hsupp ((ae_map_iff (measurable_M hN i).aemeasurable
    measurableSet_Icc).2 (r_M_mem hN hv hσ i)) fun d hd => ?_
  have hcdf : cdf (σ.map fun z => others i hN z.2.1) d = σ.real {z | others i hN z.2.1 ≤ d} := by
    rw [cdf_eq_real, measureReal_def, Measure.map_apply (measurable_M hN i) measurableSet_Iic]
    rfl
  set p := cdf (σ.map fun z => others i hN z.2.1) d with hp
  have hA : MeasurableSet {z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) | others i hN z.2.1 ≤ d} :=
    measurableSet_le (measurable_M hN i) measurable_const
  rcases (show 0 ≤ p from cdf_nonneg _ _).eq_or_lt with h | h
  · rw [← h, Phi_zero, mul_zero, sub_zero]; exact rU_nonneg hN hv hσ i
  have hb := (bathtub (η := marg π i) hsupp (measurable_X i) (r_law hN hv hσ i) hA
    ⟨h, cdf_le_one _ _⟩ hcdf.symm).1
  have h2 := hσ.obey i d hd
  rw [r_dev hN hv hσ i hd.1, ← hcdf] at h2
  unfold rU
  linarith

omit hat in
lemma int_qf_map {f : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) → ℝ} (hf : Measurable f)
    (hfm : ∀ᵐ z ∂σ, f z ∈ Icc 0 V) : ∫ q in (0:ℝ)..1, qf (σ.map f) V q = ∫ z, f z ∂σ := by
  haveI := hσ.prob
  haveI : IsProbabilityMeasure (σ.map f) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ]; simp⟩
  have h := Phi_one (ν := σ.map f) (V := V) ((ae_map_iff hf.aemeasurable measurableSet_Icc).2 hfm)
  unfold Phi at h
  rw [h, mean, integral_map hf.aemeasurable (f := fun z : ℝ => z)
    measurable_id.aestronglyMeasurable]

/-- `R_i(u_i) ≤ E M_i ≤ Rev`. -/
lemma r_Rf_le (i : Fin N) :
    Rf (marg π i) V (rU σ i) ≤ ∫ z, others i hN z.2.1 ∂σ ∧
      ∫ z, others i hN z.2.1 ∂σ ≤ rrev σ := by
  haveI := hσ.prob
  have hsupp := marg_supp hv i
  have hV := V_nonneg hsupp
  haveI : IsProbabilityMeasure (σ.map fun z => others i hN z.2.1) :=
    ⟨by rw [Measure.map_apply (measurable_M hN i) MeasurableSet.univ]; simp⟩
  constructor
  · rw [← int_qf_map hN hv hσ (measurable_M hN i) (r_M_mem hN hv hσ i)]
    have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
    have h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
    unfold Rf
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one
      (Qp_int hsupp (rU_nonneg hN hv hσ i) h01 h11) (qf_int hV 0 1) ?_
    have h0 : ∀ᵐ q ∂volume.restrict (Icc (0:ℝ) 1), q ∈ Ioc (0:ℝ) 1 := by
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [h0] with q hq using r_quantile hN hv hσ i q hq
  · exact integral_mono (r_Mi hN hv hσ i) (r_Bi hN hv hσ)
      fun z => others_le_top hN i z.2.1

omit hat in
/-- Payoffs add up to at most `E max v - Rev`; with equality only if the good goes to a highest
value. -/
lemma r_sum :
    (∑ i, rU σ i) = (∫ z, ∑ i, z.2.2 i * z.1 i ∂σ) - rrev σ ∧
      (∫ z, ∑ i, z.2.2 i * z.1 i ∂σ) ≤ mN π ∧
      (mN π ≤ ∫ z, ∑ i, z.2.2 i * z.1 i ∂σ → ∀ᵐ z ∂σ, ∑ i, z.2.2 i * z.1 i = top z.1) := by
  haveI := hσ.prob
  have hwle : ∀ᵐ z ∂σ, ∀ i, z.2.2 i ≤ 1 := by
    filter_upwards [hσ.wnn, hσ.wsum] with z h1 h2 i
    exact h2 ▸ Finset.single_le_sum (fun j _ => h1 j) (Finset.mem_univ i)
  have hwm : ∀ i, Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) => z.2.2 i :=
    fun i => (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  have i1 : ∀ i, Integrable (fun z => z.2.2 i * z.1 i) σ := by
    intro i
    refine Integrable.of_bound ((hwm i).mul (measurable_X i)).aestronglyMeasurable V ?_
    filter_upwards [hwle, hσ.wnn, r_values hN hv hσ] with z a b c
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (b i) (c i).1)]
    exact (mul_le_of_le_one_left (c i).1 (a i)).trans (c i).2
  have i2 : ∀ i, Integrable (fun z => z.2.2 i * top z.2.1) σ := by
    intro i
    refine Integrable.of_bound ((hwm i).mul measurable_B).aestronglyMeasurable V ?_
    filter_upwards [hwle, hσ.wnn, hσ.bids] with z a b c
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (b i) (top_mem c).1)]
    exact (mul_le_of_le_one_left (top_mem c).1 (a i)).trans (top_mem c).2
  have e1 : (∑ i, rU σ i) = (∫ z, ∑ i, z.2.2 i * z.1 i ∂σ) - rrev σ := by
    have e : ∀ i, rU σ i = (∫ z, z.2.2 i * z.1 i ∂σ) - ∫ z, z.2.2 i * top z.2.1 ∂σ := by
      intro i
      rw [← integral_sub (i1 i) (i2 i), rU]
      exact integral_congr_ae (ae_of_all _ fun z => by simp only; ring)
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib,
      ← integral_finsetSum _ fun i _ => i1 i, ← integral_finsetSum _ fun i _ => i2 i, rrev]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hσ.wsum] with z h
    rw [← Finset.sum_mul, h, one_mul]
  have hle : ∀ᵐ z ∂σ, ∑ i, z.2.2 i * z.1 i ≤ top z.1 := by
    filter_upwards [hσ.wnn, hσ.wsum] with z a b
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_top z.1 i) (a i)).trans ?_
    rw [← Finset.sum_mul, b, one_mul]
  have hti : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) => top z.1) σ := by
    refine Integrable.of_bound (measurable_top.comp measurable_fst).aestronglyMeasurable V ?_
    filter_upwards [r_values hN hv hσ] with z h
    rw [Real.norm_eq_abs, abs_of_nonneg (top_mem h).1]; exact (top_mem h).2
  have hsi : Integrable (fun z => ∑ i, z.2.2 i * z.1 i) σ := integrable_finsetSum _ fun i _ => i1 i
  have e2 : ∫ z, top z.1 ∂σ = mN π := by
    rw [mN, ← hσ.values]
    exact (integral_map measurable_fst.aemeasurable measurable_top.aestronglyMeasurable).symm
  refine ⟨e1, e2 ▸ integral_mono_ae hsi hti hle, fun h => ?_⟩
  have h0 : ∫ z, (top z.1 - ∑ i, z.2.2 i * z.1 i) ∂σ = 0 := by
    have a := integral_mono_ae hsi hti hle
    rw [integral_sub hti hsi]
    linarith
  have h1 := (integral_eq_zero_iff_of_nonneg_ae (by
    filter_upwards [hle] with z hz using sub_nonneg.2 hz) (hti.sub hsi)).1 h0
  filter_upwards [h1] with z hz
  exact (sub_eq_zero.1 hz).symm

/-- `kappa_i(Rev) ≤ u_i`. -/
lemma r_kap_le (i : Fin N) : kap (marg π i) V (rrev σ) ≤ rU σ i := by
  have h := r_Rf_le hN hv hσ i
  exact kap_le (marg_supp hv i) (mean_pos_atomless (marg_supp hv i)) (rU_nonneg hN hv hσ i)
    (h.1.trans h.2)

lemma r_rev_mem : rrev σ ∈ {R | 0 ≤ R ∧ ∑ i, kap (marg π i) V R ≤ mN π - R} := by
  have h0 : 0 ≤ rrev σ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hσ.bids] with z h using (top_mem h).1
  refine ⟨h0, (Finset.sum_le_sum fun i _ => r_kap_le hN hv hσ i).trans ?_⟩
  obtain ⟨a, b, -⟩ := r_sum hN hv hσ
  linarith

/-- Every relaxed equilibrium earns at least Zhang's bound. -/
lemma r_bound : zbound V π ≤ rrev σ :=
  csInf_le ⟨0, fun _ h => h.1⟩ (r_rev_mem hN hv hσ)

end Bound
end B59

end


section
set_option linter.all false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace B59

/-! ## Zhang's bound as a fixed point -/

section Root

variable {V : ℝ} {η : Measure ℝ} [IsProbabilityMeasure η] (hsupp : ∀ᵐ z ∂η, z ∈ Icc 0 V)
include hsupp

lemma kap_convex (hm : 0 < mean η) : ConvexOn ℝ (Ici 0) (kap η V) := by
  refine ⟨convex_Ici 0, fun a ha b hb s t hs ht hst => ?_⟩
  have h1 := kap_nonneg hsupp hm (R := a) ha
  have h2 := kap_nonneg hsupp hm (R := b) hb
  refine kap_le hsupp hm (convex_Ici (0:ℝ) h1 h2 hs ht hst) ?_
  refine ((Rf_convex hsupp).2 h1 h2 hs ht hst).trans ?_
  exact add_le_add (smul_le_smul_of_nonneg_left (kap_spec hsupp hm ha) hs)
    (smul_le_smul_of_nonneg_left (kap_spec hsupp hm hb) ht)

lemma kap_zero (hm : 0 < mean η) : kap η V 0 = mean η := by
  refine le_antisymm (kap_le_mean hsupp hm le_rfl) (le_of_not_gt fun h => ?_)
  have h1 := Rf_strict hsupp (kap_nonneg hsupp hm le_rfl) h le_rfl
  rw [Rf_of_mean_le hsupp le_rfl] at h1
  exact absurd (kap_spec hsupp hm le_rfl) (not_le.2 h1)

variable [NullSingletonClass η]

lemma qf_strict : StrictMonoOn (qf η V) (Ioc 0 1) := by
  intro a ha b hb h
  refine (qf_mono (V_nonneg hsupp) h.le).lt_of_ne fun e => ?_
  have h1 := cdf_qf hsupp ha
  rw [e, cdf_qf hsupp hb] at h1
  exact h.ne' h1

lemma Rf_zero_lt : Rf η V 0 < mean η := by
  have hV := V_nonneg hsupp
  have h1 : Phi η V 1 = mean η := Phi_one hsupp
  have hhalf : Phi η V (1/2) < (1/2) * mean η := by
    have i := fun a b => qf_int (ν := η) hV a b
    have a : Phi η V (1/4) ≤ (1/4) * qf η V (1/4) := Phi_le_mul_qf hV (by norm_num)
    have b : ∫ s in (1/4:ℝ)..(1/2), qf η V s ≤ (1/4) * qf η V (1/2) := by
      have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1/4:ℝ) ≤ 1/2)
        (i _ _) (intervalIntegrable_const (c := qf η V (1/2))) fun s hs => qf_mono hV hs.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at h
      linarith
    have c : (1/2) * qf η V (1/2) ≤ ∫ s in (1/2:ℝ)..1, qf η V s := by
      have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1/2:ℝ) ≤ 1)
        (intervalIntegrable_const (c := qf η V (1/2))) (i _ _) fun s hs => qf_mono hV hs.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at h
      linarith
    have d := qf_strict hsupp (a := 1/4) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    have e1 := Phi_sub (ν := η) hV (1/4) (1/2)
    have e2 := Phi_sub (ν := η) hV (1/2) 1
    linarith
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have h41 : (1/4:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  unfold Rf
  rw [← intervalIntegral.integral_add_adjacent_intervals (Qp_int hsupp le_rfl h01 h41)
    (Qp_int hsupp le_rfl h41 h11)]
  have a : ∫ q in (0:ℝ)..(1/4), Qp η V 0 q ≤ (1/4) * mean η := by
    have h := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1/4)
      (Qp_int hsupp le_rfl h01 h41) (intervalIntegrable_const (c := mean η))
      fun q hq => Qp_le hsupp le_rfl ⟨hq.1, hq.2.trans (by norm_num)⟩
    rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  have b : ∫ q in (1/4:ℝ)..1, Qp η V 0 q < ∫ q in (1/4:ℝ)..1, mean η := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
      ?_ continuousOn_const (fun q hq => Qp_le hsupp le_rfl ⟨by linarith [hq.1], hq.2⟩)
      ⟨1/2, by norm_num, ?_⟩
    · refine ((((Phi_cont hV).sub continuous_const).max continuous_const).continuousOn).div
        continuousOn_id fun q hq => ?_
      have : (0:ℝ) < q := lt_of_lt_of_le (by norm_num) hq.1
      exact this.ne'
    · unfold Qp
      rw [sub_zero, max_eq_left (by
        have := Phi_mono (ν := η) hV (show (0:ℝ) ≤ 1/2 by norm_num)
        rwa [Phi_zero] at this), div_lt_iff₀ (by norm_num)]
      linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at b
  linarith

end Root

section Fixed

variable {N : ℕ} [NeZero N] {V : ℝ} {π : Measure (Fin N → ℝ)} [IsProbabilityMeasure π]
  (hN : 2 ≤ N) (hv : Supported V π) [hat : ∀ i, NullSingletonClass (marg π i)]
include hN hv hat

lemma ae_pos : ∀ᵐ v ∂π, ∀ i, 0 < v i := by
  refine ae_all_iff.2 fun i => ?_
  have h : ∀ᵐ x ∂π.map (fun v => v i), x ≠ 0 := Measure.ae_ne (marg π i) 0
  filter_upwards [ae_of_ae_map (measurable_pi_apply i).aemeasurable h, hv] with v h1 h2
  exact (h2 i).1.lt_of_ne h1.symm

/-- Zhang's bound is the positive solution of `sum_i kappa_i(R) = E max v - R`. -/
lemma zbound_spec :
    0 < zbound V π ∧ zbound V π < mN π ∧
      ∑ i, kap (marg π i) V (zbound V π) = mN π - zbound V π := by
  have hsupp := fun i => marg_supp hv i
  have hm := fun i => mean_pos_atomless (hsupp i)
  have hi0 : Fin N := 0
  have hV := V_nonneg (hsupp hi0)
  set R1 := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N => Rf (marg π i) V 0) with hR1
  have hR10 : 0 ≤ R1 := (Rf_nonneg (hsupp hi0) 0).trans
    (Finset.le_sup' (fun i : Fin N => Rf (marg π i) V 0) (Finset.mem_univ hi0))
  have hR1m : R1 < mN π := by
    rw [hR1, Finset.sup'_lt_iff]
    exact fun i _ => (Rf_zero_lt (hsupp i)).trans_le (mean_marg_le_mN hv i)
  set g : ℝ → ℝ := fun R => ∑ i, kap (marg π i) V R + R - mN π with hg
  have hg0 : 0 < g 0 := by
    have e : g 0 = (∑ i, mean (marg π i)) - mN π := by
      simp only [hg, add_zero]
      rw [Finset.sum_congr rfl fun i _ => kap_zero (hsupp i) (hm i)]
    rw [e, sub_pos]
    have hsi : Integrable (fun v : Fin N → ℝ => ∑ i, v i) π :=
      integrable_finsetSum _ fun i _ => coord_int hv i
    have es : (∑ i, mean (marg π i)) = ∫ v, ∑ i, v i ∂π := by
      rw [integral_finsetSum _ fun i _ => coord_int hv i]
      exact Finset.sum_congr rfl fun i _ => mean_marg i
    rw [es, mN]
    have hlt : ∀ᵐ v ∂π, top v < ∑ i, v i := by
      filter_upwards [ae_pos hN hv] with v h
      obtain ⟨i, hi⟩ := exists_top v
      haveI : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
      obtain ⟨j, hj⟩ := exists_ne i
      rw [← hi]
      exact Finset.single_lt_sum hj (Finset.mem_univ i) (Finset.mem_univ j) (h j)
        (fun k _ _ => (h k).le)
    have hpos : 0 < ∫ v, ((∑ i, v i) - top v) ∂π := by
      refine (integral_pos_iff_support_of_nonneg_ae (by
        filter_upwards [hlt] with v h using sub_nonneg.2 h.le) (hsi.sub (int_top hv))).2 ?_
      have : ∀ᵐ v ∂π, v ∈ Function.support (fun v : Fin N → ℝ => (∑ i, v i) - top v) := by
        filter_upwards [hlt] with v h using (sub_pos.2 h).ne'
      have h1 := measure_eq_zero_iff_ae_notMem (μ := π)
        (s := Function.support (fun v : Fin N → ℝ => (∑ i, v i) - top v))
      refine pos_iff_ne_zero.2 fun h => ?_
      obtain ⟨v, a, b⟩ := (this.and (h1.1 h)).exists
      exact b a
    rw [integral_sub hsi (int_top hv)] at hpos
    linarith
  have hg1 : g R1 < 0 := by
    have : ∀ i : Fin N, kap (marg π i) V R1 = 0 := fun i => le_antisymm
      (kap_le (hsupp i) (hm i) le_rfl
        (Finset.le_sup' (fun i : Fin N => Rf (marg π i) V 0) (Finset.mem_univ i)))
      (kap_nonneg (hsupp i) (hm i) hR10)
    simp only [hg, this, Finset.sum_const_zero, zero_add]
    linarith
  have hgc : ContinuousOn g (Icc 0 R1) := by
    have h1 : ∀ i : Fin N, ContinuousOn (fun R => kap (marg π i) V R) (Icc 0 R1) := fun i =>
      (kap_contOn (hsupp i) (hm i)).mono fun x hx => hx.1
    have h2 : ContinuousOn (fun R => ∑ i, kap (marg π i) V R) (Icc 0 R1) :=
      continuousOn_finsetSum Finset.univ fun i _ => h1 i
    exact (h2.add continuousOn_id).sub continuousOn_const
  obtain ⟨R0, hR0, e0⟩ := intermediate_value_Icc' hR10 hgc ⟨hg1.le, hg0.le⟩
  have hR00 : 0 < R0 := hR0.1.lt_of_ne fun h => by
    rw [← h] at e0; linarith
  have hR01 : R0 < R1 := hR0.2.lt_of_ne fun h => by
    rw [h] at e0; linarith
  have hmem : R0 ∈ {R | 0 ≤ R ∧ ∑ i, kap (marg π i) V R ≤ mN π - R} := by
    refine ⟨hR00.le, ?_⟩
    simp only [hg] at e0
    linarith
  have hlow : ∀ R ∈ {R | 0 ≤ R ∧ ∑ i, kap (marg π i) V R ≤ mN π - R}, R0 ≤ R := by
    rintro R ⟨hR, hle⟩
    by_contra h
    have h := not_le.1 h
    have hcv : ConvexOn ℝ (Ici 0) g := by
      have hs : ConvexOn ℝ (Ici 0) (fun R => ∑ i, kap (marg π i) V R) := by
        have : ∀ s : Finset (Fin N), ConvexOn ℝ (Ici 0) (fun R => ∑ i ∈ s, kap (marg π i) V R) := by
          intro s
          induction s using Finset.induction with
          | empty => simpa using convexOn_const (0:ℝ) (convex_Ici (0:ℝ))
          | insert a s ha ih =>
              simp only [Finset.sum_insert ha]
              exact (kap_convex (hsupp a) (hm a)).add ih
        exact this _
      exact (hs.add (convexOn_id (convex_Ici 0))).sub (concaveOn_const _ (convex_Ici 0))
    have hseg : R0 ∈ openSegment ℝ R R1 := by
      rw [openSegment_eq_Ioo (h.trans hR01)]
      exact ⟨h, hR01⟩
    obtain ⟨a, b, ha, hb, hab, e⟩ := hseg
    have h2 := hcv.2 hR hR10 ha.le hb.le hab
    rw [e, e0, smul_eq_mul, smul_eq_mul] at h2
    have h3 : g R ≤ 0 := by simp only [hg]; linarith
    have h4 := mul_nonpos_of_nonneg_of_nonpos ha.le h3
    have h5 := mul_neg_of_pos_of_neg hb hg1
    linarith
  have e : zbound V π = R0 := by
    refine le_antisymm (csInf_le ⟨0, fun _ h => h.1⟩ hmem) (le_csInf ⟨R0, hmem⟩ hlow)
  refine ⟨e ▸ hR00, e ▸ hR01.trans hR1m, ?_⟩
  rw [e]
  simp only [hg] at e0
  linarith

end Fixed

/-! ## An equilibrium at the bound forces common values above a level -/

section Nec

variable {V : ℝ} {η : Measure ℝ} [IsProbabilityMeasure η] (hsupp : ∀ᵐ z ∂η, z ∈ Icc 0 V)
include hsupp

/-- Left continuity of the quantile function. -/
lemma qf_left {s z : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (hz : z ∈ Icc 0 V)
    (h : ∀ u ∈ Ioo 0 s, qf η V u ≤ z) : qf η V s ≤ z := by
  refine (qf_le_iff hsupp hs hz).2 (le_of_not_gt fun hc => ?_)
  obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt hc hs.1)
  have hu0 : 0 < u := (le_max_right _ _).trans_lt hu1
  have := (qf_le_iff hsupp ⟨hu0, hu2.le.trans hs.2⟩ hz).1 (h u ⟨hu0, hu2⟩)
  exact absurd ((le_max_left _ _).trans_lt hu1) (not_lt.2 this)

/-- The values up to a level of rank `p` add up to `Phi p`. -/
lemma trunc_Phi {t p : ℝ} (ht : t ∈ Icc 0 V) (hp : p ∈ Ioc (0:ℝ) 1) (h : cdf η t = p) :
    ∫ x, (Iic t).indicator id x ∂η = Phi η V p := by
  have hV := V_nonneg hsupp
  have hm : Measurable (qf η V) := (qf_mono hV).measurable
  have hid : Measurable ((Iic t).indicator (id : ℝ → ℝ)) :=
    measurable_id.indicator measurableSet_Iic
  have h2 : ∫ x, (Iic t).indicator id x ∂η
      = ∫ s in Ioc (0:ℝ) 1, (Iic t).indicator id (qf η V s) := by
    have := integral_map (μ := volume.restrict (Ioc (0:ℝ) 1)) hm.aemeasurable
      (f := (Iic t).indicator id) hid.aestronglyMeasurable
    rwa [map_qf hsupp] at this
  have h3 : ∫ s in Ioc (0:ℝ) 1, (Iic t).indicator id (qf η V s)
      = ∫ s in Ioc (0:ℝ) 1, (Ioc 0 p).indicator (qf η V) s := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have e : qf η V s ≤ t ↔ s ≤ p := by rw [qf_le_iff hsupp hs ht, h]
    by_cases c : s ≤ p
    · rw [indicator_of_mem (show qf η V s ∈ Iic t from e.2 c),
        indicator_of_mem (show s ∈ Ioc 0 p from ⟨hs.1, c⟩)]
      rfl
    · rw [indicator_of_notMem (show qf η V s ∉ Iic t from fun d => c (e.1 d)),
        indicator_of_notMem (show s ∉ Ioc 0 p from fun d => c d.2)]
  rw [h2, h3, setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right (Ioc_subset_Ioc_right hp.2), Phi,
    intervalIntegral.integral_of_le hp.1.le]

end Nec

section Nec2

variable {N : ℕ} [NeZero N] {V : ℝ} {π : Measure (Fin N → ℝ)} [IsProbabilityMeasure π]
  (hN : 2 ≤ N) (hv : Supported V π) [hat : ∀ i, NullSingletonClass (marg π i)]
include hN hv hat

set_option maxHeartbeats 2000000 in
lemma necessity {σ} (hσ : IsRelaxed V π hN σ) (hrev : rrev σ = zbound V π) :
    ∃ t q0 : ℝ, 0 < q0 ∧ q0 < 1 ∧
      (∀ i, Phi (marg π i) V q0 = kap (marg π i) V (zbound V π)) ∧
      (∀ i, ∫ x, (Iic t).indicator id x ∂marg π i = kap (marg π i) V (zbound V π)) ∧
      (∀ᵐ v ∂π, t < top v → ∀ i j, v i = v j) ∧
      (∀ i, ∀ᵐ z ∂σ, (top z.2.1 ≤ 0 ↔ z.1 i ≤ t)) ∧
      (∀ᵐ z ∂σ, ∑ i, z.2.2 i * z.1 i = top z.1) := by
  haveI := hσ.prob
  obtain ⟨hR0, hRm, hfix⟩ := zbound_spec hN hv
  set R0 := zbound V π with hR0d
  have hsupp := fun i => marg_supp hv i
  have hm := fun i => mean_pos_atomless (hsupp i)
  have hi0 : Fin N := 0
  have hV := V_nonneg (hsupp hi0)
  set k : Fin N → ℝ := fun i => kap (marg π i) V R0 with hk
  -- payoffs are exactly `kappa`
  have hge : ∀ i, k i ≤ rU σ i := fun i => by
    have := r_kap_le hN hv hσ i
    rwa [hrev] at this
  obtain ⟨s1, s2, s3⟩ := r_sum hN hv hσ
  rw [hrev] at s1
  have hsum : ∑ i, rU σ i = ∑ i, k i := by
    refine le_antisymm ?_ (Finset.sum_le_sum fun i _ => hge i)
    linarith [hfix]
  have hUk : ∀ i, rU σ i = k i := by
    intro i
    have h := (Finset.sum_eq_sum_iff_of_le fun i _ => hge i).1 hsum.symm i (Finset.mem_univ i)
    exact h.symm
  have heff : ∀ᵐ z ∂σ, ∑ i, z.2.2 i * z.1 i = top z.1 := by
    refine s3 ?_
    have : ∑ i, rU σ i = mN π - R0 := by rw [hsum]; exact hfix
    linarith
  -- a bidder with positive `kappa` faces the highest bid
  have hBmem : ∀ᵐ z ∂σ, top z.2.1 ∈ Icc 0 V := by
    filter_upwards [hσ.bids] with z h using top_mem h
  set lB := σ.map (fun z => top z.2.1) with hlB
  haveI : IsProbabilityMeasure lB :=
    ⟨by rw [hlB, Measure.map_apply measurable_B MeasurableSet.univ]; simp⟩
  have hlBs : ∀ᵐ z ∂lB, z ∈ Icc 0 V := (ae_map_iff measurable_B.aemeasurable
    measurableSet_Icc).2 hBmem
  have hkm : ∀ i, k i < mean (marg π i) := by
    intro i
    refine lt_of_le_of_ne (kap_le_mean (hsupp i) (hm i) hR0.le) fun h => ?_
    have h1 := kap_spec (hsupp i) (hm i) hR0.le
    have hpos : 0 < kap (marg π i) V R0 := by
      change 0 < k i
      rw [h]; exact hm i
    have h2 := kap_eq (hsupp i) (hm i) hR0.le hpos
    change Rf (marg π i) V (k i) = R0 at h2
    rw [h, Rf_of_mean_le (hsupp i) le_rfl] at h2
    linarith
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have hQc : ∀ i x, ContinuousOn (Qp (marg π i) V x) (Ioi 0) := fun i x =>
    ((((Phi_cont hV).sub continuous_const).max continuous_const).continuousOn).div
      continuousOn_id fun q hq => (ne_of_gt hq)
  have hkey : ∀ j, 0 < k j →
      (∀ᵐ z ∂σ, others j hN z.2.1 = top z.2.1) ∧
      (∀ᵐ q ∂volume.restrict (Ioc (0:ℝ) 1), qf lB V q = Qp (marg π j) V (k j) q) := by
    intro j hj
    have hRj : Rf (marg π j) V (k j) = R0 := kap_eq (hsupp j) (hm j) hR0.le hj
    set lM := σ.map (fun z => others j hN z.2.1) with hlM
    haveI : IsProbabilityMeasure lM :=
      ⟨by rw [hlM, Measure.map_apply (measurable_M hN j) MeasurableSet.univ]; simp⟩
    have hq : ∀ q ∈ Ioc (0:ℝ) 1, Qp (marg π j) V (k j) q ≤ qf lM V q := fun q hq => by
      have := r_quantile hN hv hσ j q hq
      rwa [hUk j] at this
    have hEM : ∫ q in (0:ℝ)..1, qf lM V q = ∫ z, others j hN z.2.1 ∂σ :=
      int_qf_map hN hv hσ (measurable_M hN j) (r_M_mem hN hv hσ j)
    have hEB : ∫ q in (0:ℝ)..1, qf lB V q = ∫ z, top z.2.1 ∂σ :=
      int_qf_map hN hv hσ measurable_B hBmem
    have hle2 : ∫ z, others j hN z.2.1 ∂σ ≤ R0 :=
      (r_Rf_le hN hv hσ j).2.trans_eq hrev
    have hR' : ∫ q in (0:ℝ)..1, Qp (marg π j) V (k j) q = R0 := hRj
    have h0 : ∀ᵐ q ∂volume.restrict (Ioc (0:ℝ) 1), q ∈ Ioc (0:ℝ) 1 :=
      ae_restrict_mem measurableSet_Ioc
    have hle1 : ∫ q in (0:ℝ)..1, Qp (marg π j) V (k j) q ≤ ∫ q in (0:ℝ)..1, qf lM V q := by
      refine intervalIntegral.integral_mono_ae_restrict zero_le_one
        (Qp_int (hsupp j) hj.le h01 h11) (qf_int hV 0 1) ?_
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      filter_upwards [h0] with q h using hq q h
    have hEMR : ∫ z, others j hN z.2.1 ∂σ = R0 := by
      refine le_antisymm hle2 ?_
      rw [← hEM, ← hR']; exact hle1
    have hMB : ∀ᵐ z ∂σ, others j hN z.2.1 = top z.2.1 := by
      have hd : ∫ z, (top z.2.1 - others j hN z.2.1) ∂σ = 0 := by
        rw [integral_sub (r_Bi hN hv hσ) (r_Mi hN hv hσ j), hEMR]
        have e : ∫ z, top z.2.1 ∂σ = R0 := hrev
        rw [e, sub_self]
      have hn : 0 ≤ᵐ[σ] fun z => top z.2.1 - others j hN z.2.1 :=
        ae_of_all _ fun z => sub_nonneg.2 (others_le_top hN j z.2.1)
      have hi : Integrable (fun z => top z.2.1 - others j hN z.2.1) σ :=
        (r_Bi hN hv hσ).sub (r_Mi hN hv hσ j)
      have h := (integral_eq_zero_iff_of_nonneg_ae hn hi).1 hd
      filter_upwards [h] with z hz
      exact (sub_eq_zero.1 hz).symm
    refine ⟨hMB, ?_⟩
    have elaw : lM = lB := by
      rw [hlM, hlB]; exact Measure.map_congr hMB
    have i1 : Integrable (qf lM V) (volume.restrict (Ioc (0:ℝ) 1)) := (qf_int hV 0 1).1
    have i2 : Integrable (Qp (marg π j) V (k j)) (volume.restrict (Ioc (0:ℝ) 1)) :=
      (Qp_int (hsupp j) hj.le h01 h11).1
    have hd : ∫ q in Ioc (0:ℝ) 1, (qf lM V q - Qp (marg π j) V (k j) q) = 0 := by
      rw [integral_sub i1 i2, ← intervalIntegral.integral_of_le zero_le_one,
        ← intervalIntegral.integral_of_le zero_le_one, hEM, hEMR, hR', sub_self]
    have hn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)]
        fun q => qf lM V q - Qp (marg π j) V (k j) q := by
      filter_upwards [h0] with q h using sub_nonneg.2 (hq q h)
    have hi : Integrable (fun q => qf lM V q - Qp (marg π j) V (k j) q)
        (volume.restrict (Ioc (0:ℝ) 1)) := i1.sub i2
    have h := (integral_eq_zero_iff_of_nonneg_ae hn hi).1 hd
    rw [← elaw]
    filter_upwards [h] with q h using sub_eq_zero.1 h
  -- the threshold of one such bidder
  obtain ⟨j, hj⟩ : ∃ j, 0 < k j := by
    by_contra h
    push Not at h
    have : ∑ i, k i ≤ 0 := Finset.sum_nonpos fun i _ => h i
    have : ∑ i, k i = mN π - R0 := hfix
    linarith
  obtain ⟨q0, h0, h1, heq, hle, hgt⟩ := threshold (hsupp j) hj (hkm j)
  have hQj := (hkey j hj).2
  -- the highest bid is zero with probability at least `q0`
  have hB0 : q0 ≤ cdf lB 0 := by
    refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
    rcases le_or_gt a 0 with h | h
    · exact h.trans (cdf_nonneg _ _)
    have : ∃ q ∈ Ioo a q0, qf lB V q = Qp (marg π j) V (k j) q := by
      by_contra hc
      push Not at hc
      have hsub : Ioo a q0 ⊆ {q | ¬ (qf lB V q = Qp (marg π j) V (k j) q)} ∩ Ioc 0 1 :=
        fun q hq => ⟨hc q hq, h.trans hq.1, hq.2.le.trans h1.le⟩
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc] at hQj
      have h2 := measure_mono_null (μ := volume) hsub hQj
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
      linarith
    obtain ⟨q, hq, e⟩ := this
    rw [Qp_below (hsupp j) hj h0 heq hle hgt hq.2.le] at e
    have h2 := (qf_le_iff hlBs ⟨h.trans hq.1, hq.2.le.trans h1.le⟩
      ⟨le_rfl, hV⟩).1 e.le
    exact hq.1.le.trans h2
  have hcdfB : ∀ d, cdf lB d = σ.real {z | top z.2.1 ≤ d} := by
    intro d
    rw [cdf_eq_real, measureReal_def, hlB, Measure.map_apply measurable_B measurableSet_Iic]
    rfl
  have hXpos : ∀ i, ∀ᵐ z ∂σ, 0 < z.1 i := by
    intro i
    have h : ∀ᵐ v ∂σ.map Prod.fst, ∀ i, 0 < v i := by rw [hσ.values]; exact ae_pos hN hv
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h] with z hz using hz i
  -- every `kappa` is positive
  have hkpos : ∀ i, 0 < k i := by
    intro i
    have hk0 : 0 ≤ k i := kap_nonneg (hsupp i) (hm i) hR0.le
    refine hk0.lt_of_ne fun h => ?_
    have h2 := hσ.obey i 0 ⟨le_rfl, hV⟩
    change _ ≤ rU σ i at h2
    rw [hUk i, ← h] at h2
    have hnn : ∀ᵐ z ∂σ, 0 ≤ (if others i hN z.2.1 ≤ 0 then z.1 i - 0 else 0) := by
      filter_upwards [hXpos i] with z hz
      split
      · linarith
      · exact le_rfl
    have hint : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) =>
        if others i hN z.2.1 ≤ 0 then z.1 i - 0 else 0) σ := by
      refine Integrable.of_bound (Measurable.ite (measurableSet_le (measurable_M hN i)
        measurable_const) ((measurable_X i).sub measurable_const)
        measurable_const).aestronglyMeasurable V ?_
      filter_upwards [r_values hN hv hσ] with z hz
      split
      · rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (hz i).1]; exact (hz i).2
      · rw [norm_zero]; exact hV
    have h3 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1
      (le_antisymm h2 (integral_nonneg_of_ae hnn))
    have h4 : ∀ᵐ z ∂σ, ¬ (top z.2.1 ≤ 0) := by
      filter_upwards [h3, hXpos i] with z hz hp hc
      have : others i hN z.2.1 ≤ 0 := (others_le_top hN i z.2.1).trans hc
      rw [if_pos this] at hz
      simp at hz
      linarith
    have h5 : σ.real {z | top z.2.1 ≤ 0} = 0 := by
      rw [measureReal_def, measure_eq_zero_iff_ae_notMem.2 h4, ENNReal.toReal_zero]
    rw [hcdfB, h5] at hB0
    linarith
  -- all bidders share the same price quantile
  have hQQ : ∀ i, ∀ q ∈ Ioc (0:ℝ) 1, Qp (marg π i) V (k i) q = Qp (marg π j) V (k j) q := by
    intro i
    have hae : Qp (marg π i) V (k i) =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] Qp (marg π j) V (k j) := by
      filter_upwards [(hkey i (hkpos i)).2, hQj] with q a b
      rw [← a, b]
    exact Measure.eqOn_Ioc_of_ae_eq volume hae
      ((hQc i _).mono fun q hq => hq.1) ((hQc j _).mono fun q hq => hq.1)
  have hQpos : ∀ i q, q0 < q → q ≤ 1 → 0 < Qp (marg π i) V (k i) q := by
    intro i q hq hq1
    rw [hQQ i q ⟨h0.trans hq, hq1⟩, Qp_above (hsupp j) hj h0 heq hle hgt hq.le]
    exact div_pos (sub_pos.2 (hgt q hq)) (h0.trans hq)
  have hPhi : ∀ i, Phi (marg π i) V q0 = k i := by
    intro i
    obtain ⟨p0, p1, p2, p3, p4, p5⟩ := threshold (hsupp i) (hkpos i) (hkm i)
    have e : p0 = q0 := by
      rcases lt_trichotomy p0 q0 with h | h | h
      · have a := hQQ i q0 ⟨h0, h1.le⟩
        rw [Qp_below (hsupp j) hj h0 heq hle hgt le_rfl,
          Qp_above (hsupp i) (hkpos i) p1 p3 p4 p5 h.le] at a
        have := div_pos (sub_pos.2 (p5 q0 h)) h0
        linarith
      · exact h
      · have a := hQpos i p0 h p2.le
        rw [Qp_below (hsupp i) (hkpos i) p1 p3 p4 p5 le_rfl] at a
        exact absurd a (lt_irrefl _)
    rw [← e]; exact p3
  -- the level
  set t := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N => qf (marg π i) V q0) with ht
  have hq0I : q0 ∈ Ioc (0:ℝ) 1 := ⟨h0, h1.le⟩
  have htm : t ∈ Icc 0 V := by
    refine ⟨(qf_mem (ν := marg π hi0) hV q0).1.trans
      (Finset.le_sup' (fun i : Fin N => qf (marg π i) V q0) (Finset.mem_univ hi0)), ?_⟩
    exact Finset.sup'_le _ _ fun i _ => (qf_mem hV q0).2
  have hxt : ∀ i, qf (marg π i) V q0 ≤ t := fun i =>
    Finset.le_sup' (fun i : Fin N => qf (marg π i) V q0) (Finset.mem_univ i)
  -- the sets `{B ≤ Q q}`
  have hQstr := Qp_strict (hsupp j) hj h0 heq hle hgt
  have hcdfQ : ∀ q ∈ Ioo q0 1, cdf lB (Qp (marg π j) V (k j) q) = q := by
    intro q hq
    have hqI : q ∈ Ioc (0:ℝ) 1 := ⟨h0.trans hq.1, hq.2.le⟩
    set d := Qp (marg π j) V (k j) q with hd
    have hQmeas : Measurable (Qp (marg π j) V (k j)) := Qp_meas hV _
    have hmap : lB = (volume.restrict (Ioc (0:ℝ) 1)).map (Qp (marg π j) V (k j)) := by
      rw [← map_qf hlBs]
      exact Measure.map_congr hQj
    have hQmono := Qp_mono (hsupp j) hj h0 heq hle hgt
    have hpre : Qp (marg π j) V (k j) ⁻¹' Iic d ∩ Ioc 0 1 = Ioc 0 q := by
      ext s
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨h, s0, s1⟩
        refine ⟨s0, le_of_not_gt fun c => ?_⟩
        exact absurd h (not_le.2 (hQstr ⟨hq.1.le, hq.2.le⟩ ⟨(hq.1.trans c).le, s1⟩ c))
      · rintro ⟨s0, s1⟩
        exact ⟨hQmono ⟨s0.le, s1.trans hq.2.le⟩ ⟨hqI.1.le, hqI.2⟩ s1, s0, s1.trans hq.2.le⟩
    rw [cdf_eq_real, measureReal_def, hmap, Measure.map_apply hQmeas measurableSet_Iic,
      Measure.restrict_apply (hQmeas measurableSet_Iic), hpre, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hqI.1.le]
  have hsets : ∀ i, ∀ q ∈ Ioo q0 1, ∀ᵐ z ∂σ,
      (top z.2.1 ≤ Qp (marg π j) V (k j) q ↔ z.1 i ≤ qf (marg π i) V q) := by
    intro i q hq
    have hqI : q ∈ Ioc (0:ℝ) 1 := ⟨h0.trans hq.1, hq.2.le⟩
    set d := Qp (marg π j) V (k j) q with hd
    have hdm : d ∈ Icc 0 V := ⟨Qp_nonneg hqI.1.le,
      (Qp_le (hsupp j) hj.le ⟨hqI.1.le, hqI.2⟩).trans (mean_le_V (hsupp j))⟩
    have hA : MeasurableSet {z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) | top z.2.1 ≤ d} :=
      measurableSet_le measurable_B measurable_const
    have hPA : σ.real {z | top z.2.1 ≤ d} = q := by rw [← hcdfB, hcdfQ q hq]
    have hb := bathtub (η := marg π i) (hsupp i) (measurable_X i) (r_law hN hv hσ i) hA hqI hPA
    have h2 := hσ.obey i d hdm
    change _ ≤ rU σ i at h2
    have e : ∫ z, (if others i hN z.2.1 ≤ d then z.1 i - d else 0) ∂σ
        = ∫ z, (if top z.2.1 ≤ d then z.1 i - d else 0) ∂σ := by
      refine integral_congr_ae ?_
      filter_upwards [(hkey i (hkpos i)).1] with z hz
      rw [hz]
    have e' : ∫ z, (if top z.2.1 ≤ d then z.1 i - d else 0) ∂σ
        = ∫ z, {z | top z.2.1 ≤ d}.indicator (fun z => z.1 i) z ∂σ - d * q := by
      have hXi : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) => z.1 i) σ := by
        refine Integrable.of_bound (measurable_X i).aestronglyMeasurable V ?_
        filter_upwards [r_values hN hv hσ] with z h
        rw [Real.norm_eq_abs, abs_of_nonneg (h i).1]; exact (h i).2
      have h1' : Integrable ({z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) |
          top z.2.1 ≤ d}.indicator (1 : _ × _ × _ → ℝ)) σ :=
        (integrable_const (1:ℝ)).indicator hA
      rw [← hPA, ← integral_indicator_one hA, ← integral_const_mul,
        ← integral_sub (hXi.indicator hA) (h1'.const_mul d)]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases h : top z.2.1 ≤ d <;> simp [h]
    rw [e, e', hUk i] at h2
    have h3 : k i = Phi (marg π i) V q - d * q := by
      have : d = Qp (marg π i) V (k i) q := (hQQ i q hqI).symm
      have p : k i ≤ Phi (marg π i) V q := hPhi i ▸ Phi_mono hV hq.1.le
      rw [this, Qp, max_eq_left (by linarith), div_mul_cancel₀ _ hqI.1.ne']
      ring
    exact hb.2 (by linarith)
  -- above `q0` all quantile functions agree
  have hx : ∀ l i : Fin N, ∀ u ∈ Ioc q0 1, qf (marg π l) V u = qf (marg π i) V u := by
    intro l i
    have hae : qf (marg π l) V =ᵐ[volume.restrict (Ioc q0 1)] qf (marg π i) V := by
      have hPQ : ∀ u ∈ Icc q0 1, Phi (marg π l) V u - k l = Phi (marg π i) V u - k i := by
        intro u hu
        have huI : u ∈ Ioc (0:ℝ) 1 := ⟨h0.trans_le hu.1, hu.2⟩
        have a := (hQQ l u huI).trans (hQQ i u huI).symm
        rw [Qp, Qp, max_eq_left (sub_nonneg.2 (hPhi l ▸ Phi_mono hV hu.1)),
          max_eq_left (sub_nonneg.2 (hPhi i ▸ Phi_mono hV hu.1))] at a
        exact (div_left_inj' huI.1.ne').1 a
      have hcount : ∀ m : Fin N, {u | ¬ ContinuousAt (qf (marg π m) V) u}.Countable := fun m =>
        (qf_mono hV).countable_not_continuousAt
      have hn : ∀ᵐ u ∂volume.restrict (Ioc q0 1),
          ContinuousAt (qf (marg π l) V) u ∧ ContinuousAt (qf (marg π i) V) u ∧ u ∈ Ioo q0 1 := by
        have a : ∀ᵐ u ∂volume.restrict (Ioc q0 1), ContinuousAt (qf (marg π l) V) u :=
          ae_restrict_of_ae (by
            filter_upwards [(hcount l).ae_notMem volume] with u hu using not_not.1 hu)
        have b : ∀ᵐ u ∂volume.restrict (Ioc q0 1), ContinuousAt (qf (marg π i) V) u :=
          ae_restrict_of_ae (by
            filter_upwards [(hcount i).ae_notMem volume] with u hu using not_not.1 hu)
        have c : ∀ᵐ u ∂volume.restrict (Ioc q0 1), u ∈ Ioo q0 1 := by
          rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
          exact ae_restrict_mem measurableSet_Ioo
        filter_upwards [a, b, c] with u x y z using ⟨x, y, z⟩
      filter_upwards [hn] with u ⟨a, b, c⟩
      have d1 : HasDerivAt (Phi (marg π l) V) (qf (marg π l) V u) u :=
        intervalIntegral.integral_hasDerivAt_right (qf_int hV 0 u)
          (qf_mono hV).measurable.stronglyMeasurable.stronglyMeasurableAtFilter a
      have d2 : HasDerivAt (Phi (marg π i) V) (qf (marg π i) V u) u :=
        intervalIntegral.integral_hasDerivAt_right (qf_int hV 0 u)
          (qf_mono hV).measurable.stronglyMeasurable.stronglyMeasurableAtFilter b
      have d3 : HasDerivAt (Phi (marg π l) V) (qf (marg π i) V u) u := by
        refine (d2.add_const (k l - k i)).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds c.1 c.2] with w hw
        have := hPQ w ⟨hw.1.le, hw.2.le⟩
        linarith
      exact d1.unique d3
    have key : ∀ f g : Fin N, qf (marg π f) V =ᵐ[volume.restrict (Ioc q0 1)] qf (marg π g) V →
        ∀ u ∈ Ioc q0 1, qf (marg π f) V u ≤ qf (marg π g) V u := by
      intro f g h u hu
      refine qf_left (hsupp f) ⟨h0.trans hu.1, hu.2⟩ (qf_mem hV u) fun w hw => ?_
      have : ∃ s ∈ Ioo (max w q0) u, qf (marg π f) V s = qf (marg π g) V s := by
        by_contra hc'
        push Not at hc'
        have hsub : Ioo (max w q0) u ⊆ {s | ¬ (qf (marg π f) V s = qf (marg π g) V s)}
            ∩ Ioc q0 1 := fun s hs =>
          ⟨hc' s hs, (le_max_right _ _).trans_lt hs.1, hs.2.le.trans hu.2⟩
        have h' := h
        unfold Filter.EventuallyEq at h'
        rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc] at h'
        have h2 := measure_mono_null (μ := volume) hsub h'
        rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
        have := max_lt hw.2 hu.1
        linarith
      obtain ⟨s, hs, e⟩ := this
      exact (qf_mono hV ((le_max_left _ _).trans hs.1.le)).trans
        (e.le.trans (qf_mono hV hs.2.le))
    exact fun u hu => le_antisymm (key l i hae u hu) (key i l hae.symm u hu)
  have habove : ∀ i q, q ∈ Ioo q0 1 → t ≤ qf (marg π i) V q := by
    intro i q hq
    refine Finset.sup'_le _ _ fun l _ => ?_
    obtain ⟨p, hp1, hp2⟩ := exists_between hq.1
    refine (qf_mono hV hp1.le).trans ?_
    rw [hx l i p ⟨hp1, (hp2.trans hq.2).le⟩]
    exact qf_mono hV hp2.le
  have hcdft : ∀ i, cdf (marg π i) t = q0 := by
    intro i
    refine le_antisymm ?_ ?_
    · refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
      obtain ⟨q, hq1, hq2⟩ := exists_between (lt_min ha h1)
      have hqI : q ∈ Ioc (0:ℝ) 1 := ⟨h0.trans hq1, hq2.le.trans (min_le_right _ _)⟩
      have h2 := monotone_cdf (marg π i) (habove i q ⟨hq1, hq2.trans_le (min_le_right _ _)⟩)
      rw [cdf_qf (hsupp i) hqI] at h2
      exact h2.trans (hq2.le.trans (min_le_left _ _))
    · have h2 := monotone_cdf (marg π i) (hxt i)
      rwa [cdf_qf (hsupp i) hq0I] at h2
  have hB0eq : σ.real {z | top z.2.1 ≤ 0} = q0 := by
    rw [← hcdfB]
    refine le_antisymm ?_ hB0
    refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
    obtain ⟨q, hq1, hq2⟩ := exists_between (lt_min ha h1)
    have h2 := monotone_cdf lB (show (0:ℝ) ≤ Qp (marg π j) V (k j) q from
      Qp_nonneg (h0.trans hq1).le)
    rw [hcdfQ q ⟨hq1, hq2.trans_le (min_le_right _ _)⟩] at h2
    exact h2.trans (hq2.le.trans (min_le_left _ _))
  -- rational ranks
  have hrat : ∀ᵐ z ∂σ, ∀ q : ℚ, (q:ℝ) ∈ Ioo q0 1 → ∀ i,
      (top z.2.1 ≤ Qp (marg π j) V (k j) q ↔ z.1 i ≤ qf (marg π i) V q) ∧
      z.1 i ≠ qf (marg π i) V q := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : (q:ℝ) ∈ Ioo q0 1
    · have : ∀ᵐ z ∂σ, ∀ i, (top z.2.1 ≤ Qp (marg π j) V (k j) q ↔ z.1 i ≤ qf (marg π i) V q) ∧
          z.1 i ≠ qf (marg π i) V q := by
        refine ae_all_iff.2 fun i => ?_
        have hne : ∀ᵐ z ∂σ, z.1 i ≠ qf (marg π i) V q := by
          have h : ∀ᵐ x ∂σ.map (fun z => z.1 i), x ≠ qf (marg π i) V q := by
            rw [r_law hN hv hσ i]; exact Measure.ae_ne _ _
          exact ae_of_ae_map (measurable_X i).aemeasurable h
        filter_upwards [hsets i q hq, hne] with z a b using ⟨a, b⟩
      filter_upwards [this] with z hz _ using hz
    · exact ae_of_all _ fun z h => absurd h hq
  have hqc : ∀ᵐ z ∂σ, ∀ i, qf (marg π i) V (cdf (marg π i) (z.1 i)) = z.1 i := by
    refine ae_all_iff.2 fun i => ?_
    have h : ∀ᵐ x ∂σ.map (fun z => z.1 i), qf (marg π i) V (cdf (marg π i) x) = x := by
      rw [r_law hN hv hσ i]; exact qf_cdf (hsupp i)
    exact ae_of_ae_map (measurable_X i).aemeasurable h
  have hrank : ∀ i x, t < x → qf (marg π i) V (cdf (marg π i) x) = x →
      q0 < cdf (marg π i) x := by
    intro i x hx e
    refine lt_of_le_of_ne (hcdft i ▸ monotone_cdf _ hx.le) fun h => ?_
    rw [← h] at e
    exact absurd (e ▸ hxt i) (not_le.2 hx)
  have hcommon : ∀ᵐ z ∂σ, t < top z.1 → ∀ i j, z.1 i = z.1 j := by
    filter_upwards [hrat, hqc] with z hz hc htop
    have key : ∀ a b : Fin N, t < z.1 a → z.1 b < z.1 a → False := by
      intro a b ha hab
      have hpa := hrank a _ ha (hc a)
      have hp1 : cdf (marg π a) (z.1 a) ≤ 1 := cdf_le_one _ _
      have main : ∀ lo : ℝ, q0 ≤ lo → lo < cdf (marg π a) (z.1 a) →
          (∀ q : ℝ, lo < q → q < 1 → z.1 b ≤ qf (marg π b) V q) → False := by
        intro lo hlo hlt hb
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
        have hq : (q:ℝ) ∈ Ioo q0 1 := ⟨hlo.trans_lt hq1, hq2.trans_le hp1⟩
        have h2 := hb q hq1 hq.2
        have h3 := (hz q hq b).1.2 h2
        have h4 := (hz q hq a).1.1 h3
        have h5 : qf (marg π a) V q ≤ z.1 a := by
          rw [← hc a]; exact qf_mono hV hq2.le
        exact (hz q hq a).2 (le_antisymm h4 h5)
      rcases le_or_gt (z.1 b) t with hb | hb
      · exact main q0 le_rfl hpa fun q h1' h2' => hb.trans (habove b q ⟨h1', h2'⟩)
      · have hpb := hrank b _ hb (hc b)
        have hlt : cdf (marg π b) (z.1 b) < cdf (marg π a) (z.1 a) := by
          refine lt_of_not_ge fun h => absurd hab (not_lt.2 ?_)
          rw [← hc a, ← hc b, hx b a _ ⟨hpb, cdf_le_one _ _⟩]
          exact qf_mono hV h
        exact main _ hpb.le hlt fun q h1' h2' => by
          rw [← hc b]; exact qf_mono hV h1'.le
    intro i l
    obtain ⟨a, ha⟩ := exists_top z.1
    have hta : t < z.1 a := ha ▸ htop
    have hall : ∀ b, z.1 b = z.1 a := fun b => by
      refine le_antisymm (ha ▸ le_top z.1 b) (le_of_not_gt fun h => key a b hta h)
    rw [hall i, hall l]
  refine ⟨t, q0, h0, h1, hPhi, fun i => ?_, ?_, fun i => ?_, heff⟩
  · rw [trunc_Phi (hsupp i) htm hq0I (hcdft i), hPhi i]
  · rw [← hσ.values]
    refine (ae_map_iff measurable_fst.aemeasurable ?_).2 hcommon
    have : {v : Fin N → ℝ | t < top v → ∀ i j, v i = v j}
        = {v | top v ≤ t} ∪ ⋂ i, ⋂ j, {v | v i = v j} := by
      ext v
      simp only [mem_setOf_eq, mem_union, mem_iInter]
      constructor
      · intro h
        rcases le_or_gt (top v) t with c | c
        · exact Or.inl c
        · exact Or.inr (h c)
      · rintro (h | h) c
        · exact absurd c (not_lt.2 h)
        · exact h
    rw [this]
    exact (measurableSet_le measurable_top measurable_const).union
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j))
  · have h2 : ∀ᵐ z ∂σ, top z.2.1 ≤ 0 → z.1 i ≤ t := by
      filter_upwards [hrat, hqc] with z hz hc hB
      by_contra hcon
      have hcon := not_le.1 hcon
      have hp := hrank i _ hcon (hc i)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hp
      have hq : (q:ℝ) ∈ Ioo q0 1 := ⟨hq1, hq2.trans_le (cdf_le_one _ _)⟩
      have h3 := (hz q hq i).1.1 (hB.trans (Qp_nonneg (h0.trans hq.1).le))
      have h4 : qf (marg π i) V q ≤ z.1 i := by
        rw [← hc i]; exact qf_mono hV hq2.le
      exact (hz q hq i).2 (le_antisymm h3 h4)
    have hm2 : σ.real {z | z.1 i ≤ t} = q0 := by
      have : σ.real {z | z.1 i ≤ t} = cdf (marg π i) t := by
        rw [cdf_eq_real, measureReal_def, measureReal_def, ← r_law hN hv hσ i,
          Measure.map_apply (measurable_X i) measurableSet_Iic]
        rfl
      rw [this, hcdft i]
    have h3 : {z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) | top z.2.1 ≤ 0}
        =ᵐ[σ] {z | z.1 i ≤ t} := by
      refine ae_eq_of_ae_subset_of_measure_ge h2 ?_
        (measurableSet_le measurable_B measurable_const).nullMeasurableSet (measure_ne_top _ _)
      rw [← ofReal_measureReal (μ := σ), ← ofReal_measureReal (μ := σ), hm2, hB0eq]
    exact Filter.eventuallyEq_set.1 h3

end Nec2
end B59

end


section
set_option linter.all false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace B59

/-! ## Limits of equilibria -/

/-- `int_d^{d+h} (x - δ) 1{M < δ} dδ`, in closed form. -/
def psi (d h x M : ℝ) : ℝ :=
  x * (d + h - min (max M d) (d + h)) - ((d + h) ^ 2 - (min (max M d) (d + h)) ^ 2) / 2

lemma psi_eq {d h x M : ℝ} (hh : 0 ≤ h) :
    ∫ δ in d..(d + h), (if M < δ then x - δ else 0) = psi d h x M := by
  set a := min (max M d) (d + h) with ha
  have h1 : d ≤ a := le_min (le_max_right _ _) (by linarith)
  have h2 : a ≤ d + h := min_le_right _ _
  have hint : ∀ b c : ℝ, IntervalIntegrable (fun δ => if M < δ then x - δ else 0) volume b c := by
    intro b c
    have e : (fun δ => if M < δ then x - δ else 0) = (Ioi M).indicator (fun δ => x - δ) := by
      funext δ; simp [indicator_apply]
    rw [e]
    have i : IntervalIntegrable (fun δ => x - δ) volume b c :=
      (continuous_const.sub continuous_id).intervalIntegrable _ _
    exact ⟨i.1.indicator measurableSet_Ioi, i.2.indicator measurableSet_Ioi⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint d a) (hint a (d + h))]
  have e1 : ∫ δ in d..a, (if M < δ then x - δ else 0) = 0 := by
    refine intervalIntegral.integral_zero_ae (ae_of_all _ fun δ hδ => ?_)
    rw [uIoc_of_le h1] at hδ
    refine if_neg (not_lt.2 ?_)
    have h3 : δ ≤ max M d := hδ.2.trans (min_le_left _ _)
    rcases le_max_iff.1 h3 with h4 | h4
    · exact h4
    · exact absurd hδ.1 (not_lt.2 h4)
  have e2 : ∫ δ in a..(d + h), (if M < δ then x - δ else 0) = ∫ δ in a..(d + h), (x - δ) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun δ hδ => ?_)
    rw [uIoc_of_le h2] at hδ
    refine if_pos ?_
    have h3 : min (max M d) (d + h) < δ := hδ.1
    rcases min_lt_iff.1 h3 with h4 | h4
    · exact lt_of_le_of_lt (le_max_left _ _) h4
    · exact absurd hδ.2 (not_le.2 h4)
  have j1 : IntervalIntegrable (fun δ : ℝ => δ) volume a (d + h) :=
    continuous_id.intervalIntegrable _ _
  rw [e1, e2, zero_add, intervalIntegral.integral_sub intervalIntegrable_const j1,
    intervalIntegral.integral_const, smul_eq_mul]
  have e3 : ∫ δ in a..(d + h), δ = ((d + h) ^ 2 - a ^ 2) / 2 := integral_id
  rw [e3, psi, ← ha]
  ring

section Limit

variable {N : ℕ} [NeZero N] {V : ℝ} {π : Measure (Fin N → ℝ)} [IsProbabilityMeasure π]
  (hN : 2 ≤ N)

lemma continuous_top : Continuous (top : (Fin N → ℝ) → ℝ) := by
  have : (top : (Fin N → ℝ) → ℝ)
      = fun a => Finset.univ.sup' Finset.univ_nonempty (fun i => a i) := rfl
  rw [this]
  exact Continuous.finset_sup'_apply _ fun i _ => continuous_apply i

lemma continuous_others (i : Fin N) : Continuous (others i hN) := by
  unfold others
  exact Continuous.finset_sup'_apply _ fun i _ => continuous_apply i

lemma continuous_psi {X : Type*} [TopologicalSpace X] (d h : ℝ) {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun z => psi d h (f z) (g z) := by
  unfold psi
  fun_prop

/-- Add the equal split of ties to a pair of values and bids. -/
def emb (z : (Fin N → ℝ) × (Fin N → ℝ)) : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) :=
  (z.1, z.2, share z.2)

lemma measurable_emb : Measurable (emb (N := N)) :=
  measurable_fst.prodMk (measurable_snd.prodMk
    (measurable_pi_iff.2 fun i => (measurable_share i).comp measurable_snd))

variable {σ : Measure ((Fin N → ℝ) × (Fin N → ℝ))} (hv : Supported V π) (hσ : IsBCCE V π σ)
include hv hσ

lemma b_values : ∀ᵐ z ∂σ, ∀ i, z.1 i ∈ Icc 0 V := by
  have h : ∀ᵐ v ∂σ.map Prod.fst, ∀ i, v i ∈ Icc 0 V := by rw [hσ.values]; exact hv
  exact ae_of_ae_map measurable_fst.aemeasurable h

lemma b_payU (i : Fin N) :
    ∫ z, pay i z.1 z.2 ∂σ = ∫ z, share z.2 i * (z.1 i - top z.2) ∂σ := by
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  unfold pay share
  show (if z.2 i = top z.2 then _ else 0) * _ = (if z.2 i = top z.2 then _ else 0) * _
  split
  · rename_i h; rw [h]
  · simp

/-- The deviation inequality averaged over the fixed bids in `[d, d+h]`. -/
lemma b_moll (i : Fin N) {d h : ℝ} (hd : 0 ≤ d) (hh : 0 ≤ h) (hdh : d + h ≤ V) :
    ∫ z, psi d h (z.1 i) (others i hN z.2) ∂σ ≤ h * ∫ z, pay i z.1 z.2 ∂σ := by
  haveI := hσ.prob
  set U := ∫ z, pay i z.1 z.2 ∂σ with hU
  have hMm : Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) => others i hN z.2 :=
    (measurable_others hN i).comp measurable_snd
  set μd := volume.restrict (Ioc d (d + h)) with hμd
  haveI : IsFiniteMeasure μd :=
    ⟨by rw [hμd, Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  set f : ℝ → (Fin N → ℝ) × (Fin N → ℝ) → ℝ :=
    fun δ z => if others i hN z.2 < δ then z.1 i - δ else 0 with hf
  have hfm : Measurable fun p : ℝ × ((Fin N → ℝ) × (Fin N → ℝ)) => f p.1 p.2 :=
    Measurable.ite (measurableSet_lt (hMm.comp measurable_snd) measurable_fst)
      (((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).sub measurable_fst)
      measurable_const
  have hfi : Integrable (fun p : ℝ × ((Fin N → ℝ) × (Fin N → ℝ)) => f p.1 p.2) (μd.prod σ) := by
    refine Integrable.of_bound hfm.aestronglyMeasurable (V + V) ?_
    have a1 : ∀ᵐ p ∂μd.prod σ, p.1 ∈ Ioc d (d + h) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    have a2 : ∀ᵐ p ∂μd.prod σ, ∀ j, p.2.1 j ∈ Icc 0 V :=
      Measure.quasiMeasurePreserving_snd.ae (b_values hv hσ)
    filter_upwards [a1, a2] with p hp1 hp2
    have h1 := hp2 i
    have h2 : 0 ≤ p.1 := hd.trans hp1.1.le
    have h3 : p.1 ≤ V := hp1.2.trans hdh
    rw [Real.norm_eq_abs]
    simp only [hf]
    split
    · exact abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · rw [abs_zero]; linarith [h1.1, h1.2]
  have hswap := integral_integral_swap (f := f) hfi
  have e1 : ∫ z, ∫ δ, f δ z ∂μd ∂σ = ∫ z, psi d h (z.1 i) (others i hN z.2) ∂σ := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [← psi_eq hh, intervalIntegral.integral_of_le (by linarith)]
  have hae : ∀ᵐ δ ∂μd, ∫ z, f δ z ∂σ ≤ U := by
    have hc := Measure.countable_meas_level_set_pos (μ := σ) hMm
    have hn : ∀ᵐ δ ∂μd, δ ∉ {t | 0 < σ {z | others i hN z.2 = t}} :=
      ae_restrict_of_ae (hc.ae_notMem volume)
    filter_upwards [hn, ae_restrict_mem measurableSet_Ioc] with δ h1 h2
    have h3 : ∀ᵐ z ∂σ, others i hN z.2 ≠ δ := by
      rw [ae_iff]
      have : σ {z | others i hN z.2 = δ} = 0 := by
        by_contra c
        exact h1 (pos_iff_ne_zero.2 c)
      simpa using this
    have h4 := hσ.obey i δ ⟨hd.trans h2.1.le, h2.2.trans hdh⟩
    refine le_trans (le_of_eq ?_) h4
    refine integral_congr_ae ?_
    filter_upwards [h3] with z hz
    rw [pay_dev hN i z.1 z.2 δ hz]
  have h5 := integral_mono_ae hfi.integral_prod_left (integrable_const U) hae
  rw [hswap, e1, integral_const, smul_eq_mul] at h5
  have e2 : μd.real univ = h := by
    rw [hμd, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le (by linarith)]
    ring
  rwa [e2] at h5

lemma b_top (i : Fin N) : ∫ z, (z.1 i - V) ∂σ ≤ ∫ z, pay i z.1 z.2 ∂σ := by
  haveI := hσ.prob
  have hi0 := i
  have hV : 0 ≤ V := by
    obtain ⟨z, hz⟩ := (b_values hv hσ).exists
    exact (hz i).1.trans (hz i).2
  refine le_trans ?_ (hσ.obey i V ⟨hV, le_rfl⟩)
  have hm : Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) => Function.update z.2 i V := by
    refine measurable_pi_iff.2 fun j => ?_
    by_cases hj : j = i
    · subst hj; simp
    · simp only [Function.update_of_ne hj]
      exact (measurable_pi_apply j).comp measurable_snd
  have i1 : Integrable (fun z => z.1 i - V) σ := by
    refine Integrable.of_bound (((measurable_pi_apply i).comp measurable_fst).sub
      measurable_const).aestronglyMeasurable V ?_
    filter_upwards [b_values hv hσ] with z hz
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith [(hz i).1], by linarith [(hz i).2]⟩
  have i2 : Integrable (fun z => pay i z.1 (Function.update z.2 i V)) σ := by
    refine Integrable.of_bound (((measurable_share i).comp hm).mul
      (((measurable_pi_apply i).comp measurable_fst).sub
        ((measurable_pi_apply i).comp hm))).aestronglyMeasurable V ?_
    filter_upwards [b_values hv hσ] with z hz
    rw [Real.norm_eq_abs, pay, abs_mul, abs_of_nonneg (share_nonneg _ _), Function.update_self]
    refine (mul_le_of_le_one_left (abs_nonneg _) (share_le_one _ _)).trans ?_
    exact abs_le.2 ⟨by linarith [(hz i).1], by linarith [(hz i).2]⟩
  refine integral_mono_ae i1 i2 ?_
  filter_upwards [b_values hv hσ] with z hz
  rw [pay, Function.update_self]
  have h1 : z.1 i - V ≤ 0 := by linarith [(hz i).2]
  have h2 := mul_le_mul_of_nonpos_right (share_le_one (Function.update z.2 i V) i) h1
  rwa [one_mul] at h2

end Limit

section Compact

variable {N : ℕ} [NeZero N] {V : ℝ} {π : Measure (Fin N → ℝ)} [IsProbabilityMeasure π]
  (hN : 2 ≤ N) (hv : Supported V π)
include hv

/-- **Limits of equilibria.** If equilibria have revenue tending to `R`, some equilibrium with any
split of the ties has revenue `R`. For a constant sequence it is the equilibrium itself. -/
lemma exists_relaxed (σs : ℕ → Measure ((Fin N → ℝ) × (Fin N → ℝ)))
    (hσs : ∀ n, IsBCCE V π (σs n)) {R : ℝ} (hR : Tendsto (fun n => revenue (σs n)) atTop (𝓝 R)) :
    ∃ τ, IsRelaxed V π hN τ ∧ rrev τ = R ∧
      ∀ φ0 : Measure ((Fin N → ℝ) × (Fin N → ℝ)), (∀ n, σs n = φ0) → τ = φ0.map emb := by
  have hV : 0 ≤ V := by
    obtain ⟨v, hv'⟩ := hv.exists
    exact (hv' 0).1.trans (hv' 0).2
  let E := (Fin N → Icc (0:ℝ) V) × (Fin N → Icc (0:ℝ) V) × (Fin N → Icc (0:ℝ) 1)
  let ι : E → (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) := fun e =>
    (fun i => (e.1 i : ℝ), fun i => (e.2.1 i : ℝ), fun i => (e.2.2 i : ℝ))
  have hι : Continuous ι := by
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · exact continuous_pi fun i => continuous_subtype_val.comp
        ((continuous_apply i).comp continuous_fst)
    · exact continuous_pi fun i => continuous_subtype_val.comp
        ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
    · exact continuous_pi fun i => continuous_subtype_val.comp
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
  let cl : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) → E := fun z =>
    (fun i => projIcc 0 V hV (z.1 i), fun i => projIcc 0 V hV (z.2.1 i),
      fun i => projIcc 0 1 zero_le_one (z.2.2 i))
  have hcl : Continuous cl := by
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · exact continuous_pi fun i => continuous_projIcc.comp
        ((continuous_apply i).comp continuous_fst)
    · exact continuous_pi fun i => continuous_projIcc.comp
        ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
    · exact continuous_pi fun i => continuous_projIcc.comp
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
  have hg : Measurable fun z => cl (emb (N := N) z) := hcl.measurable.comp measurable_emb
  have hid : ∀ n, ∀ᵐ z ∂σs n, ι (cl (emb z)) = emb z := by
    intro n
    filter_upwards [b_values hv (hσs n), (hσs n).bids] with z h1 h2
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · show ((projIcc 0 V hV (z.1 i)) : ℝ) = z.1 i
      rw [projIcc_of_mem hV (h1 i)]
    · show ((projIcc 0 V hV (z.2 i)) : ℝ) = z.2 i
      rw [projIcc_of_mem hV (h2 i)]
    · show ((projIcc 0 1 zero_le_one (share z.2 i)) : ℝ) = share z.2 i
      rw [projIcc_of_mem zero_le_one ⟨share_nonneg _ _, share_le_one _ _⟩]
  have hprob : ∀ n, IsProbabilityMeasure ((σs n).map fun z => cl (emb z)) := by
    intro n
    haveI := (hσs n).prob
    exact ⟨by rw [Measure.map_apply hg MeasurableSet.univ]; simp⟩
  let ρ : ℕ → ProbabilityMeasure E := fun n => ⟨(σs n).map fun z => cl (emb z), hprob n⟩
  obtain ⟨ρl, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq ρ
  set τ := (ρl : Measure E).map ι with hτ
  -- the key limit
  have hL : ∀ F : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) → ℝ, Continuous F →
      Tendsto (fun n => ∫ z, F (emb z) ∂σs (φ n)) atTop (𝓝 (∫ z, F z ∂τ)) := by
    intro F hF
    have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim)
      (BoundedContinuousFunction.mkOfCompact ⟨fun e => F (ι e), hF.comp hι⟩)
    have e1 : ∫ z, F z ∂τ = ∫ e, F (ι e) ∂(ρl : Measure E) := by
      rw [hτ, integral_map hι.aemeasurable hF.aestronglyMeasurable]
    rw [e1]
    refine h.congr fun n => ?_
    show ∫ e, F (ι e) ∂((σs (φ n)).map fun z => cl (emb z)) = _
    rw [integral_map (f := fun e => F (ι e)) hg.aemeasurable
      (hF.comp hι).aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hid (φ n)] with z hz
    rw [hz]
  have hτp : IsProbabilityMeasure τ :=
    ⟨by rw [hτ, Measure.map_apply hι.measurable MeasurableSet.univ]; simp⟩
  -- the support
  have hsup : ∀ᵐ z ∂τ, (∀ i, z.1 i ∈ Icc 0 V) ∧ (∀ i, z.2.1 i ∈ Icc 0 V) ∧
      (∀ i, z.2.2 i ∈ Icc (0:ℝ) 1) := by
    have hm : MeasurableSet {z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) |
        (∀ i, z.1 i ∈ Icc 0 V) ∧ (∀ i, z.2.1 i ∈ Icc 0 V) ∧ (∀ i, z.2.2 i ∈ Icc (0:ℝ) 1)} := by
      simp only [setOf_and, setOf_forall]
      refine (MeasurableSet.iInter fun i => ?_).inter ((MeasurableSet.iInter fun i => ?_).inter
        (MeasurableSet.iInter fun i => ?_))
      · exact ((measurable_pi_apply i).comp measurable_fst) measurableSet_Icc
      · exact ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)) measurableSet_Icc
      · exact ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)) measurableSet_Icc
    rw [hτ]
    refine (ae_map_iff hι.aemeasurable hm).2 (ae_of_all _ fun e => ?_)
    exact ⟨fun i => (e.1 i).2, fun i => (e.2.1 i).2, fun i => (e.2.2 i).2⟩
  have cX : ∀ i : Fin N, Continuous fun z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) => z.1 i :=
    fun i => (continuous_apply i).comp continuous_fst
  have cb : ∀ i : Fin N, Continuous fun z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) => z.2.1 i :=
    fun i => (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have cw : ∀ i : Fin N, Continuous fun z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) => z.2.2 i :=
    fun i => (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  have cB : Continuous fun z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) => top z.2.1 :=
    continuous_top.comp (continuous_fst.comp continuous_snd)
  have cU : ∀ i : Fin N, Continuous fun z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) =>
      z.2.2 i * (z.1 i - top z.2.1) := fun i => (cw i).mul ((cX i).sub cB)
  -- integrals of continuous functions against `τ` are integrable
  have hint : ∀ F : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) → ℝ, Continuous F →
      Integrable F τ := by
    intro F hF
    rw [hτ]
    refine (integrable_map_measure hF.aestronglyMeasurable hι.aemeasurable).2 ?_
    exact (BoundedContinuousFunction.mkOfCompact ⟨fun e => F (ι e), hF.comp hι⟩).integrable _
  have hintσ : ∀ n (F : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) → ℝ), Continuous F →
      Integrable (fun z => F (emb z)) (σs n) := by
    intro n F hF
    haveI := (hσs n).prob
    have h : Integrable (fun z => F (ι (cl (emb z)))) (σs n) := by
      have := (BoundedContinuousFunction.mkOfCompact ⟨fun e => F (ι e), hF.comp hι⟩).integrable
        ((σs n).map fun z => cl (emb z))
      exact this.comp_measurable hg
    exact h.congr (by filter_upwards [hid n] with z hz; rw [hz])
  have hvals : τ.map Prod.fst = π := by
    haveI := hτp
    haveI : IsProbabilityMeasure (τ.map Prod.fst) :=
      ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ]; simp⟩
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
    refine tendsto_nhds_unique (hL (fun z => f z.1) (f.continuous.comp continuous_fst)) ?_
    refine tendsto_const_nhds.congr fun n => ?_
    show ∫ v, f v ∂π = ∫ z, f z.1 ∂σs (φ n)
    rw [← (hσs (φ n)).values, integral_map measurable_fst.aemeasurable
      f.continuous.aestronglyMeasurable]
  -- the split of ties
  set G : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) → ℝ := fun z =>
    |∑ i, z.2.2 i - 1| + ∑ i, |z.2.2 i * (top z.2.1 - z.2.1 i)| with hG
  have cG : Continuous G :=
    ((continuous_finsetSum _ fun i _ => cw i).sub continuous_const).abs.add
      (continuous_finsetSum _ fun i _ => ((cw i).mul (cB.sub (cb i))).abs)
  have hG0 : ∀ z, 0 ≤ G z := fun z =>
    add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hGτ : ∀ᵐ z ∂τ, G z = 0 := by
    have h : ∫ z, G z ∂τ = 0 := by
      refine tendsto_nhds_unique (hL G cG) ?_
      refine tendsto_const_nhds.congr fun n => ?_
      symm
      refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
      have a : ∑ i, share z.2 i = 1 := sum_share _
      have b : ∀ i, share z.2 i * (top z.2 - z.2 i) = 0 := fun i => by
        unfold share
        split
        · rename_i h; rw [h, sub_self, mul_zero]
        · rw [zero_mul]
      show |∑ i, share z.2 i - 1| + ∑ i, |share z.2 i * (top z.2 - z.2 i)| = 0
      rw [a, sub_self, abs_zero, zero_add]
      exact Finset.sum_eq_zero fun i _ => by rw [b i, abs_zero]
    exact (integral_eq_zero_iff_of_nonneg hG0 (hint G cG)).1 h
  have hwsum : ∀ᵐ z ∂τ, ∑ i, z.2.2 i = 1 := by
    filter_upwards [hGτ] with z hz
    have h1 : 0 ≤ ∑ i, |z.2.2 i * (top z.2.1 - z.2.1 i)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 := abs_nonneg (∑ i, z.2.2 i - 1)
    simp only [hG] at hz
    have h3 : |∑ i, z.2.2 i - 1| = 0 := by linarith
    exact sub_eq_zero.1 (abs_eq_zero.1 h3)
  have hwtop : ∀ᵐ z ∂τ, ∀ i, z.2.2 i * (top z.2.1 - z.2.1 i) = 0 := by
    filter_upwards [hGτ] with z hz i
    have h1 : 0 ≤ ∑ i, |z.2.2 i * (top z.2.1 - z.2.1 i)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 := abs_nonneg (∑ i, z.2.2 i - 1)
    simp only [hG] at hz
    have h3 : ∑ i, |z.2.2 i * (top z.2.1 - z.2.1 i)| = 0 := by linarith
    exact abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 h3 i
      (Finset.mem_univ i))
  -- payoffs
  have hUσ : ∀ n i, ∫ z, (emb z).2.2 i * ((emb z).1 i - top (emb z).2.1) ∂σs n
      = ∫ z, pay i z.1 z.2 ∂σs n := fun n i => (b_payU hv (hσs n) i).symm
  have hmoll : ∀ i : Fin N, ∀ d h : ℝ, 0 ≤ d → 0 ≤ h → d + h ≤ V →
      ∫ z, psi d h (z.1 i) (others i hN z.2.1) ∂τ
        ≤ h * ∫ z, z.2.2 i * (z.1 i - top z.2.1) ∂τ := by
    intro i d h hd hh hdh
    have cP : Continuous fun z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) =>
        psi d h (z.1 i) (others i hN z.2.1) :=
      continuous_psi d h (cX i)
        ((continuous_others hN i).comp (continuous_fst.comp continuous_snd))
    refine le_of_tendsto_of_tendsto' (hL _ cP) ((hL _ (cU i)).const_mul h) fun n => ?_
    rw [hUσ]
    exact b_moll hN hv (hσs (φ n)) i hd hh hdh
  have htopV : ∀ i : Fin N, ∫ z, (z.1 i - V) ∂τ
      ≤ ∫ z, z.2.2 i * (z.1 i - top z.2.1) ∂τ := by
    intro i
    refine le_of_tendsto_of_tendsto' (hL (fun z => z.1 i - V) ((cX i).sub continuous_const))
      (hL _ (cU i)) fun n => ?_
    rw [hUσ]
    exact b_top hv (hσs (φ n)) i
  have hobey : ∀ i, ∀ d ∈ Icc 0 V,
      ∫ z, (if others i hN z.2.1 ≤ d then z.1 i - d else 0) ∂τ
        ≤ ∫ z, z.2.2 i * (z.1 i - top z.2.1) ∂τ := by
    intro i d hd
    haveI := hτp
    set U := ∫ z, z.2.2 i * (z.1 i - top z.2.1) ∂τ with hU
    have hMm := measurable_M hN i
    have hMmem : ∀ᵐ z ∂τ, others i hN z.2.1 ∈ Icc 0 V := by
      filter_upwards [hsup] with z h
      exact ⟨others_nonneg hN i fun j => (h.2.1 j).1,
        (others_le_top hN i z.2.1).trans (top_mem h.2.1).2⟩
    rcases hd.2.eq_or_lt with hdV | hdV
    · rw [hdV]
      refine le_trans (le_of_eq ?_) (htopV i)
      refine integral_congr_ae ?_
      filter_upwards [hMmem] with z hz
      rw [if_pos hz.2]
    -- let the interval of fixed bids shrink to `d`
    set h : ℕ → ℝ := fun n => (V - d) / (n + 1) with hh
    have hh0 : ∀ n, 0 < h n := fun n => div_pos (by linarith) (by positivity)
    have hhV : ∀ n, d + h n ≤ V := fun n => by
      have : h n ≤ V - d := div_le_self (by linarith) (by
        have : (0:ℝ) ≤ n := Nat.cast_nonneg n
        linarith)
      linarith
    have hhlim : Tendsto h atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h2 := this.const_mul (V - d)
      rw [mul_zero] at h2
      refine h2.congr fun n => ?_
      rw [hh]; ring
    have hb : ∀ n, ∫ z, psi d (h n) (z.1 i) (others i hN z.2.1) / h n ∂τ ≤ U := by
      intro n
      rw [integral_div, div_le_iff₀ (hh0 n), mul_comm]
      exact hmoll i d (h n) hd.1 (hh0 n).le (hhV n)
    have hdc : Tendsto (fun n => ∫ z, psi d (h n) (z.1 i) (others i hN z.2.1) / h n ∂τ) atTop
        (𝓝 (∫ z, (if others i hN z.2.1 ≤ d then z.1 i - d else 0) ∂τ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => V + V) (fun n => ?_)
        (integrable_const _) (fun n => ?_) ?_
      · have c2 : Continuous fun z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) =>
            psi d (h n) (z.1 i) (others i hN z.2.1) :=
          continuous_psi d (h n) (cX i)
            ((continuous_others hN i).comp (continuous_fst.comp continuous_snd))
        exact (c2.div_const _).aestronglyMeasurable
      · filter_upwards [hsup] with z hz
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (hh0 n), div_le_iff₀ (hh0 n), ← psi_eq (hh0 n).le,
          ← Real.norm_eq_abs]
        have := intervalIntegral.norm_integral_le_of_norm_le_const (C := V + V)
          (a := d) (b := d + h n)
          (f := fun δ => if others i hN z.2.1 < δ then z.1 i - δ else 0) (fun δ hδ => by
            rw [uIoc_of_le (by linarith [(hh0 n).le])] at hδ
            have h1 := hz.1 i
            have h2 : 0 ≤ δ := hd.1.trans hδ.1.le
            have h3 : δ ≤ V := hδ.2.trans (hhV n)
            rw [Real.norm_eq_abs]
            split
            · exact abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
            · rw [abs_zero]; linarith [h1.1, h1.2])
        rwa [add_sub_cancel_left, abs_of_pos (hh0 n)] at this
      · refine ae_of_all _ fun z => ?_
        set M := others i hN z.2.1 with hM
        split
        · rename_i hMd
          have e : ∀ n, psi d (h n) (z.1 i) M / h n = z.1 i - d - h n / 2 := by
            intro n
            have a : min (max M d) (d + h n) = d := by
              rw [max_eq_right hMd, min_eq_left (by linarith [(hh0 n).le])]
            have hne := (hh0 n).ne'
            rw [psi, a]
            field_simp
            ring
          have h1 : Tendsto (fun n => z.1 i - d - h n / 2) atTop (𝓝 (z.1 i - d - 0 / 2)) :=
            tendsto_const_nhds.sub (hhlim.div_const 2)
          rw [zero_div, sub_zero] at h1
          exact h1.congr fun n => (e n).symm
        · rename_i hMd
          have hMd := not_le.1 hMd
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hhlim.eventually_lt_const (sub_pos.2 hMd)] with n hn
          have a : min (max M d) (d + h n) = d + h n := by
            rw [max_eq_left hMd.le, min_eq_right (by linarith)]
          rw [psi, a, sub_self, sub_self, mul_zero, zero_div, sub_zero, zero_div]
    exact le_of_tendsto' hdc hb
  have hrel : IsRelaxed V π hN τ :=
    ⟨hτp, hvals, by filter_upwards [hsup] with z h using h.2.1,
      by filter_upwards [hsup] with z h i using (h.2.2 i).1, hwsum, hwtop, hobey⟩
  refine ⟨τ, hrel, ?_, fun φ0 h0 => ?_⟩
  · refine tendsto_nhds_unique (hL (fun z => top z.2.1) cB) ?_
    exact hR.comp hφ.tendsto_atTop
  · -- a constant sequence
    haveI := hτp
    have h0' : ∀ n, σs n = φ0 := h0
    haveI : IsProbabilityMeasure φ0 := h0' 0 ▸ (hσs 0).prob
    haveI : IsProbabilityMeasure (φ0.map emb) :=
      ⟨by rw [Measure.map_apply measurable_emb MeasurableSet.univ]; simp⟩
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map measurable_emb.aemeasurable f.continuous.aestronglyMeasurable]
    refine tendsto_nhds_unique (hL f f.continuous) ?_
    refine tendsto_const_nhds.congr fun n => ?_
    rw [h0']

/-- An equilibrium, with the equal split of ties written out. -/
lemma bcce_relaxed {σ} (hσ : IsBCCE V π σ) :
    IsRelaxed V π hN (σ.map emb) ∧ rrev (σ.map emb) = revenue σ := by
  obtain ⟨τ, h1, h2, h3⟩ := exists_relaxed hN hv (fun _ => σ) (fun _ => hσ)
    (R := revenue σ) tendsto_const_nhds
  have e := h3 σ fun _ => rfl
  exact ⟨e ▸ h1, e ▸ h2⟩

variable [hat : ∀ i, NullSingletonClass (marg π i)]
include hN

/-- **Zhang's bound** (Theorems 4 and 5): every equilibrium earns at least `zbound`. -/
theorem zbound_le_revenue {σ} (hσ : IsBCCE V π σ) : zbound V π ≤ revenue σ := by
  obtain ⟨h1, h2⟩ := bcce_relaxed hN hv hσ
  exact h2 ▸ r_bound hN hv h1

/-- **Theorem 3, necessity.** If the guarantee equals Zhang's bound, there is a level above which
all values coincide and below which the truncated means are `kappa_i`. -/
theorem common_above_of_guarantee (hg : guarantee V π = zbound V π) :
    ∃ t : ℝ, (∀ᵐ v ∂π, t < top v → ∀ i j, v i = v j) ∧
      ∀ i, ∫ x, (Iic t).indicator id x ∂marg π i = kap (marg π i) V (zbound V π) := by
  obtain ⟨hZ, -, -⟩ := zbound_spec hN hv
  set S := revenue '' {σ | IsBCCE V π σ} with hS
  have hne : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have : guarantee V π = 0 := by
      unfold guarantee
      rw [← hS, h, Real.sInf_empty]
    rw [hg] at this
    linarith
  have hbdd : BddBelow S := ⟨zbound V π, by
    rintro _ ⟨σ, hσ, rfl⟩
    exact zbound_le_revenue hN hv hσ⟩
  obtain ⟨u, -, hu, hmem⟩ := exists_seq_tendsto_sInf hne hbdd
  choose σs h1 h2 using hmem
  have hR : Tendsto (fun n => revenue (σs n)) atTop (𝓝 (zbound V π)) := by
    have : sInf S = zbound V π := hg
    rw [this] at hu
    exact hu.congr fun n => (h2 n).symm
  obtain ⟨τ, hτ, hrev, -⟩ := exists_relaxed hN hv σs h1 hR
  obtain ⟨t, q0, -, -, -, a, b, -, -⟩ := necessity hN hv hτ hrev
  exact ⟨t, b, a⟩

/-- **Theorem 4, necessity.** An equilibrium with revenue equal to Zhang's bound exists only if
all values are almost surely equal. -/
theorem common_of_attained {σ} (hσ : IsBCCE V π σ) (hrev : revenue σ = zbound V π) :
    ∀ᵐ v ∂π, ∀ i j, v i = v j := by
  obtain ⟨hτ, h2⟩ := bcce_relaxed hN hv hσ
  obtain ⟨t, q0, -, -, -, -, habove, hB, heff⟩ := necessity hN hv hτ (h2.trans hrev)
  haveI := hσ.prob
  have h1 : ∀ᵐ z ∂σ.map emb, ∀ v : Fin N → ℝ, v = z.1 → t < top v → ∀ i j, v i = v j := by
    have : ∀ᵐ v ∂(σ.map emb).map Prod.fst, t < top v → ∀ i j, v i = v j := by
      rw [hτ.values]; exact habove
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable this] with z hz v e
    exact e ▸ hz
  have h3 : ∀ᵐ z ∂σ.map emb, ∀ i j : Fin N, z.1 i = z.1 j := by
    have hshare : ∀ᵐ z ∂σ.map emb, z.2.2 = share z.2.1 := by
      refine (ae_map_iff measurable_emb.aemeasurable ?_).2 (ae_of_all _ fun z => rfl)
      exact measurableSet_eq_fun (measurable_snd.comp measurable_snd)
        (measurable_pi_iff.2 fun i => (measurable_share i).comp (measurable_fst.comp
          measurable_snd))
    filter_upwards [h1, ae_all_iff.2 hB, heff, hτ.bids, hshare] with z a b c hb hs
    rcases lt_or_ge t (top z.1) with h | h
    · exact a z.1 rfl h
    have hB0 : top z.2.1 ≤ 0 := (b 0).2 ((le_top z.1 0).trans h)
    have hb0 : ∀ i, z.2.1 i = top z.2.1 := fun i => by
      have h4 := le_top z.2.1 i
      have h5 := (hb i).1
      linarith
    have hsh : ∀ i, share z.2.1 i = (N:ℝ)⁻¹ := fun i => by
      unfold share
      rw [if_pos (hb0 i), Finset.filter_true_of_mem fun j _ => hb0 j, Finset.card_univ,
        Fintype.card_fin]
    rw [hs, Finset.sum_congr rfl fun i _ => by rw [hsh i], ← Finset.mul_sum] at c
    have hNr : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    have hsum : ∑ i, z.1 i = ∑ i : Fin N, top z.1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← c, ← mul_assoc,
        mul_inv_cancel₀ hNr, one_mul]
    have hall := (Finset.sum_eq_sum_iff_of_le fun i _ => le_top z.1 i).1 hsum
    intro i j
    rw [hall i (Finset.mem_univ i), hall j (Finset.mem_univ j)]
  have hm : MeasurableSet {v : Fin N → ℝ | ∀ i j : Fin N, v i = v j} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
  rw [← hσ.values]
  refine (ae_map_iff measurable_fst.aemeasurable hm).2 ?_
  have := ae_of_ae_map (μ := σ) measurable_emb.aemeasurable h3
  exact this

end Compact
end B59

end


section
set_option linter.all false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal Pointwise

namespace B59

/-! ## Building an equilibrium from a price and a choice of winner -/

section Build

variable {N : ℕ} [NeZero N] {V : ℝ} {π : Measure (Fin N → ℝ)}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Everyone bids `c`, a winner chosen with chances `wt` bids `c + ε`. -/
lemma mk_bcce (Vm : Ω → Fin N → ℝ) (hVm : Measurable Vm) (hmap : μ.map Vm = π)
    (hval : ∀ᵐ ω ∂μ, ∀ j, Vm ω j ∈ Icc 0 V) (c : Ω → ℝ) (hc : Measurable c)
    {ε : ℝ} (hε : 0 < ε) (hcb : ∀ᵐ ω ∂μ, 0 ≤ c ω ∧ c ω + ε ≤ V)
    (wt : Ω → Fin N → ℝ) (hwm : ∀ j, Measurable fun ω => wt ω j) (hwn : ∀ ω j, 0 ≤ wt ω j)
    (hw1 : ∀ ω, ∑ j, wt ω j = 1) (hwtop : ∀ᵐ ω ∂μ, ∀ j, wt ω j ≠ 0 → Vm ω j = top (Vm ω))
    (hdev : ∀ i, ∀ d ∈ Icc 0 V, ∃ D : Ω → ℝ, Integrable D μ ∧
      (∀ j, ∀ᵐ ω ∂μ, pay i (Vm ω) (Function.update (bids j (c ω) ε) i d) ≤ D ω) ∧
      ∫ ω, D ω ∂μ ≤ ∫ ω, wt ω i * (top (Vm ω) - c ω - ε) ∂μ) :
    ∃ σ, IsBCCE V π σ ∧ revenue σ = ∫ ω, c ω ∂μ + ε := by
  have hint : ∀ (f : Ω → ℝ), Measurable f → (C : ℝ) → (∀ᵐ ω ∂μ, |f ω| ≤ C) → Integrable f μ :=
    fun f hf C h => Integrable.of_bound hf.aestronglyMeasurable C
      (by simpa only [Real.norm_eq_abs] using h)
  have hwle : ∀ j ω, wt ω j ≤ 1 := fun j ω =>
    (Finset.single_le_sum (fun k _ => hwn ω k) (Finset.mem_univ j)).trans (hw1 ω).le
  set g : Fin N → Ω → (Fin N → ℝ) × (Fin N → ℝ) := fun j ω => (Vm ω, bids j (c ω) ε) with hg
  have hgm : ∀ j, Measurable (g j) := by
    intro j
    refine hVm.prodMk (measurable_pi_iff.2 fun k => ?_)
    exact hc.add measurable_const
  set μw : Fin N → Measure Ω := fun j => μ.withDensity (fun ω => ENNReal.ofReal (wt ω j)) with hμw
  set σ : Measure ((Fin N → ℝ) × (Fin N → ℝ)) := ∑ j, (μw j).map (g j) with hσ
  have hfin : ∀ j, IsFiniteMeasure (μw j) := by
    intro j
    refine isFiniteMeasure_withDensity_ofReal ?_
    exact (hint (fun ω => wt ω j) (hwm j) 1 (ae_of_all _ fun ω => by
      rw [abs_of_nonneg (hwn _ _)]; exact hwle _ _)).hasFiniteIntegral
  have hI : ∀ (f : (Fin N → ℝ) × (Fin N → ℝ) → ℝ), Measurable f →
      (∀ j, ∃ C, ∀ᵐ ω ∂μ, |f (g j ω)| ≤ C) →
      (∫ z, f z ∂σ = ∑ j, ∫ ω, wt ω j * f (g j ω) ∂μ) ∧
        ∀ j, Integrable (fun ω => wt ω j * f (g j ω)) μ := by
    intro f hf hb
    have hib : ∀ j, Integrable (fun ω => wt ω j * f (g j ω)) μ := by
      intro j
      obtain ⟨C, hC⟩ := hb j
      refine hint _ ((hwm j).mul (hf.comp (hgm j))) C ?_
      filter_upwards [hC] with ω h
      rw [abs_mul, abs_of_nonneg (hwn ω j)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hwle j ω)).trans h
    have him : ∀ j, Integrable f ((μw j).map (g j)) := by
      intro j
      haveI := hfin j
      obtain ⟨C, hC⟩ := hb j
      refine (integrable_map_measure hf.aestronglyMeasurable (hgm j).aemeasurable).2 ?_
      refine Integrable.of_bound (hf.comp (hgm j)).aestronglyMeasurable C ?_
      exact (withDensity_absolutelyContinuous _ _).ae_le hC
    refine ⟨?_, hib⟩
    rw [hσ, integral_finsetSum_measure fun j _ => him j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_map (hgm j).aemeasurable hf.aestronglyMeasurable, hμw]
    simp only
    rw [integral_withDensity_eq_integral_toReal_smul (hwm j).ennreal_ofReal
      (ae_of_all _ fun ω => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (hwn _ _)]
  have hset : ∀ (B : Set ((Fin N → ℝ) × (Fin N → ℝ))) (A : Set Ω),
      MeasurableSet B → MeasurableSet A → (∀ j, g j ⁻¹' B = A) → σ B = μ A := by
    intro B A hB hA h
    rw [hσ, Measure.coe_finsetSum, Finset.sum_apply]
    have e : ∀ j, (μw j).map (g j) B = ∫⁻ ω in A, ENNReal.ofReal (wt ω j) ∂μ := by
      intro j
      rw [Measure.map_apply (hgm j) hB, h j, hμw]
      exact withDensity_apply _ hA
    rw [Finset.sum_congr rfl fun j _ => e j, ← lintegral_finsetSum _
      fun j _ => (hwm j).ennreal_ofReal]
    have e2 : ∀ ω, ∑ j, ENNReal.ofReal (wt ω j) = 1 := fun ω => by
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hwn ω j, hw1, ENNReal.ofReal_one]
    simp [e2]
  have hfstσ : σ.map Prod.fst = π := by
    refine Measure.ext fun B hB => ?_
    rw [Measure.map_apply measurable_fst hB,
      hset (Prod.fst ⁻¹' B) (Vm ⁻¹' B) (measurable_fst hB) (hVm hB) fun j => rfl,
      ← Measure.map_apply hVm hB, hmap]
  have hprob : IsProbabilityMeasure σ := ⟨by
    rw [hset univ univ MeasurableSet.univ MeasurableSet.univ fun j => rfl, measure_univ]⟩
  have hbidsok : ∀ j : Fin N, ∀ᵐ ω ∂μ, ∀ k, bids j (c ω) ε k ∈ Icc 0 V := by
    intro j
    filter_upwards [hcb] with ω h k
    unfold bids
    constructor <;> split <;> linarith [h.1, h.2]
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
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Measure.map_apply (hgm j) hBm]
    refine (withDensity_absolutelyContinuous _ _) ?_
    exact ae_iff.1 (hbidsok j)
  have hpm : ∀ i, Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) => pay i z.1 z.2 := fun i =>
    ((measurable_share i).comp measurable_snd).mul
      (((measurable_pi_apply i).comp measurable_fst).sub
        ((measurable_pi_apply i).comp measurable_snd))
  have hpb : ∀ (i : Fin N) (a : Ω → Fin N → ℝ), (∀ᵐ ω ∂μ, a ω i ∈ Icc 0 V) →
      ∀ᵐ ω ∂μ, |pay i (Vm ω) (a ω)| ≤ V := by
    intro i a ha
    filter_upwards [ha, hval] with ω h1 h2
    rw [pay, abs_mul, abs_of_nonneg (share_nonneg _ _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (share_le_one _ _)).trans ?_
    exact abs_le.2 ⟨by linarith [h1.1, h1.2, (h2 i).1], by linarith [h1.1, (h2 i).2]⟩
  have hu : ∀ i, ∫ z, pay i z.1 z.2 ∂σ = ∫ ω, wt ω i * (top (Vm ω) - c ω - ε) ∂μ := by
    intro i
    obtain ⟨e, ei⟩ := hI _ (hpm i) (fun j => ⟨V, hpb i (fun ω => bids j (c ω) ε)
      (by filter_upwards [hbidsok j] with ω h using h i)⟩)
    rw [e]
    have : ∀ j, ∫ ω, wt ω j * pay i (g j ω).1 (g j ω).2 ∂μ
        = ∫ ω, if i = j then wt ω i * (top (Vm ω) - c ω - ε) else 0 ∂μ := by
      intro j
      refine integral_congr_ae ?_
      filter_upwards [hwtop] with ω htp
      simp only [hg, pay_bids i j (Vm ω) _ hε]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl]
        by_cases hz : wt ω i = 0
        · rw [hz, zero_mul, zero_mul]
        · rw [htp i hz]; ring
      · rw [if_neg hij, if_neg hij, mul_zero]
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj.symm]
    · exact fun h => absurd (Finset.mem_univ _) h
  refine ⟨σ, ⟨hprob, hfstσ, hbidsσ, fun i d hd => ?_⟩, ?_⟩
  · have hfm : Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) =>
        pay i z.1 (Function.update z.2 i d) := by
      have hup : Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) => Function.update z.2 i d := by
        refine measurable_pi_iff.2 fun j => ?_
        by_cases hj : j = i
        · subst hj; simp
        · simp only [Function.update_of_ne hj]
          exact (measurable_pi_apply j).comp measurable_snd
      exact ((measurable_share i).comp hup).mul
        (((measurable_pi_apply i).comp measurable_fst).sub ((measurable_pi_apply i).comp hup))
    obtain ⟨e, ei⟩ := hI _ hfm (fun j => ⟨V, hpb i (fun ω => Function.update (bids j (c ω) ε) i d)
      (ae_of_all _ fun ω => by rw [Function.update_self]; exact hd)⟩)
    rw [e, hu]
    obtain ⟨D, hD, hle, hfin'⟩ := hdev i d hd
    refine le_trans ?_ hfin'
    have hwD : ∀ j, Integrable (fun ω => wt ω j * D ω) μ := by
      intro j
      refine hD.bdd_mul (c := 1) (hwm j).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hwn _ _)]
      exact hwle _ _
    refine (Finset.sum_le_sum (g := fun j => ∫ ω, wt ω j * D ω ∂μ) fun j _ =>
      integral_mono_ae (ei j) (hwD j) ?_).trans (le_of_eq ?_)
    · filter_upwards [hle j] with ω h
      exact mul_le_mul_of_nonneg_left h (hwn _ _)
    · rw [← integral_finsetSum _ fun j _ => hwD j]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      show ∑ j, wt ω j * D ω = D ω
      rw [← Finset.sum_mul, hw1, one_mul]
  · have hrm : Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) => top z.2 :=
      measurable_top.comp measurable_snd
    obtain ⟨e, ei⟩ := hI _ hrm (fun j => ⟨V, by
      filter_upwards [hbidsok j] with ω h
      simp only [hg]
      rw [abs_of_nonneg (top_mem h).1]; exact (top_mem h).2⟩)
    unfold revenue
    rw [e, ← integral_finsetSum _ fun j _ => ei j]
    have : ∀ ω, ∑ j, wt ω j * top (g j ω).2 = c ω + ε := fun ω => by
      simp only [hg, top_bids _ _ hε]
      rw [← Finset.sum_mul, hw1, one_mul]
    have hci : Integrable c μ := by
      refine hint _ hc V ?_
      filter_upwards [hcb] with ω h
      rw [abs_of_nonneg h.1]; linarith
    rw [integral_congr_ae (ae_of_all _ this), integral_add hci (integrable_const _),
      integral_const]
    simp

end Build

/-! ## A Hall condition for splitting a surplus -/

section Hall

variable {N : ℕ}

/-- The largest weight on `T`. -/
def mx (lam : Fin N → ℝ) (T : Finset (Fin N)) : ℝ := if h : T.Nonempty then T.sup' h lam else 0

lemma hall_weights (s : Finset (Fin N) → ℝ) (hs : ∀ T, 0 ≤ s T) (r : Fin N → ℝ)
    (hall : ∀ U : Finset (Fin N), ∑ i ∈ U, r i ≤ ∑ T, if (T ∩ U).Nonempty then s T else 0)
    (lam : Fin N → ℝ) (hl : ∀ i, 0 ≤ lam i) : ∑ i, lam i * r i ≤ ∑ T, s T * mx lam T := by
  suffices H : ∀ n, ∀ lam : Fin N → ℝ, (∀ i, 0 ≤ lam i) →
      (Finset.univ.filter fun i => 0 < lam i).card = n →
      ∑ i, lam i * r i ≤ ∑ T, s T * mx lam T from H _ lam hl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro lam hl hn
    set U := Finset.univ.filter fun i => 0 < lam i with hU
    have h0 : ∀ i, i ∉ U → lam i = 0 := fun i hi => by
      refine le_antisymm (not_lt.1 fun h => hi ?_) (hl i)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
    rcases U.eq_empty_or_nonempty with he | hne
    · have : ∀ i, lam i = 0 := fun i => h0 i (by rw [he]; exact Finset.notMem_empty i)
      rw [Finset.sum_eq_zero fun i _ => by rw [this i, zero_mul]]
      refine Finset.sum_nonneg fun T _ => mul_nonneg (hs T) ?_
      unfold mx
      split
      · rename_i h
        obtain ⟨i, hi⟩ := h
        exact (hl i).trans (Finset.le_sup' lam hi)
      · exact le_rfl
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image U lam hne
    set m := lam j with hm
    have hm0 : 0 < m := (Finset.mem_filter.1 hj).2
    set lam' : Fin N → ℝ := fun i => if i ∈ U then lam i - m else 0 with hlam'
    have hl' : ∀ i, 0 ≤ lam' i := fun i => by
      simp only [hlam']
      split
      · rename_i h; exact sub_nonneg.2 (hmin i h)
      · exact le_rfl
    have hcard : (Finset.univ.filter fun i => 0 < lam' i).card < n := by
      rw [← hn]
      refine Finset.card_lt_card ⟨fun i hi => ?_, fun h => ?_⟩
      · by_contra c
        have := (Finset.mem_filter.1 hi).2
        simp only [hlam', if_neg c] at this
        exact lt_irrefl _ this
      · have := (Finset.mem_filter.1 (h hj)).2
        simp only [hlam', if_pos hj] at this
        rw [← hm, sub_self] at this
        exact lt_irrefl _ this
    have e1 : ∀ i, lam i = lam' i + if i ∈ U then m else 0 := fun i => by
      simp only [hlam']
      split
      · ring
      · rename_i h; rw [h0 i h]; ring
    have e2 : ∀ T : Finset (Fin N), mx lam T = mx lam' T + if (T ∩ U).Nonempty then m else 0 := by
      intro T
      by_cases hT : T.Nonempty
      swap
      · have : T = ∅ := Finset.not_nonempty_iff_eq_empty.1 hT
        simp [mx, this]
      unfold mx
      rw [dif_pos hT, dif_pos hT]
      by_cases hTU : (T ∩ U).Nonempty
      · rw [if_pos hTU]
        obtain ⟨a, ha⟩ := hTU
        obtain ⟨haT, haU⟩ := Finset.mem_inter.1 ha
        refine le_antisymm (Finset.sup'_le _ _ fun i hi => ?_) ?_
        · rw [e1 i]
          refine add_le_add (Finset.le_sup' lam' hi) ?_
          split
          · exact le_rfl
          · exact hm0.le
        · rw [← le_sub_iff_add_le]
          refine Finset.sup'_le _ _ fun i hi => ?_
          rw [le_sub_iff_add_le]
          by_cases hiU : i ∈ U
          · have := Finset.le_sup' lam hi
            rw [e1 i, if_pos hiU] at this
            exact this
          · have h1 : lam' i = 0 := by simp only [hlam', if_neg hiU]
            have h2 := Finset.le_sup' lam haT
            rw [h1, zero_add]
            exact (hmin a haU).trans h2
      · rw [if_neg hTU, add_zero]
        refine Finset.sup'_congr hT rfl fun i hi => ?_
        have hiU : i ∉ U := fun c => hTU ⟨i, Finset.mem_inter.2 ⟨hi, c⟩⟩
        rw [e1 i, if_neg hiU, add_zero]
    have a := ih _ hcard lam' hl' rfl
    have b : ∑ i, lam i * r i = ∑ i, lam' i * r i + m * ∑ i ∈ U, r i := by
      have : ∀ i, lam i * r i = lam' i * r i + if i ∈ U then m * r i else 0 := fun i => by
        rw [e1 i]
        split <;> ring
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib,
        Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    have c : ∑ T, s T * mx lam T
        = ∑ T, s T * mx lam' T + m * ∑ T, (if (T ∩ U).Nonempty then s T else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [e2 T]
      split <;> ring
    rw [b, c]
    exact add_le_add a (mul_le_mul_of_nonneg_left (hall U) hm0.le)

/-- **Splitting a surplus.** If every group of bidders can be served from the sets that meet it,
each bidder `i` can be given `r i`. -/
lemma hall_split (s : Finset (Fin N) → ℝ) (hs : ∀ T, 0 ≤ s T) (r : Fin N → ℝ)
    (hall : ∀ U : Finset (Fin N), ∑ i ∈ U, r i ≤ ∑ T, if (T ∩ U).Nonempty then s T else 0) :
    ∃ f : Finset (Fin N) → Fin N → ℝ, (∀ T i, 0 ≤ f T i) ∧ (∀ T, T.Nonempty → ∑ i, f T i = 1) ∧
      (∀ T i, i ∉ T → f T i = 0) ∧ ∀ i, r i ≤ ∑ T, f T i * s T := by
  classical
  set K : Finset (Fin N) → Set (Fin N → ℝ) := fun T =>
    if T.Nonempty then stdSimplex ℝ (Fin N) ∩ {g | ∀ i, i ∉ T → g i = 0} else {0} with hK
  have hKc : ∀ T, IsCompact (K T) ∧ Convex ℝ (K T) := by
    intro T
    simp only [hK]
    split
    · have hcl : IsClosed {g : Fin N → ℝ | ∀ i, i ∉ T → g i = 0} := by
        simp only [setOf_forall]
        exact isClosed_iInter fun i => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply i) continuous_const
      have hcv : Convex ℝ {g : Fin N → ℝ | ∀ i, i ∉ T → g i = 0} := by
        intro a ha b hb x y _ _ _ i hi
        simp [ha i hi, hb i hi]
      exact ⟨(isCompact_stdSimplex ℝ (Fin N)).inter_right hcl,
        (convex_stdSimplex ℝ (Fin N)).inter hcv⟩
    · exact ⟨isCompact_singleton, convex_singleton _⟩
  set D : Set (Finset (Fin N) → Fin N → ℝ) := Set.univ.pi K with hD
  have hDc : IsCompact D := isCompact_univ_pi fun T => (hKc T).1
  have hDv : Convex ℝ D := convex_pi fun T _ => (hKc T).2
  let Lm : (Finset (Fin N) → Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun f i => ∑ T, f T i * s T
      map_add' := fun a b => by
        funext i
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun x a => by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hLc : Continuous Lm := by
    refine continuous_pi fun i => ?_
    have h1 : ∀ T : Finset (Fin N),
        Continuous fun f : Finset (Fin N) → Fin N → ℝ => f T i * s T := fun T =>
      ((continuous_apply (A := fun _ : Fin N => ℝ) i).comp
        (continuous_apply (A := fun _ : Finset (Fin N) => Fin N → ℝ) T)).mul continuous_const
    show Continuous fun f : Finset (Fin N) → Fin N → ℝ => ∑ T, f T i * s T
    exact continuous_finsetSum Finset.univ fun T _ => h1 T
  set C : Set (Fin N → ℝ) := (Lm '' D) + Set.Iic (0 : Fin N → ℝ) with hC
  have hCv : Convex ℝ C := (hDv.linear_image Lm).add (convex_Iic (0 : Fin N → ℝ))
  have hCc : IsClosed C := by
    rw [hC, add_comm]
    exact isClosed_Iic.add_right_of_isCompact (hDc.image hLc)
  suffices hr : r ∈ C by
    obtain ⟨y, ⟨f, hf, rfl⟩, z, hz, e⟩ := Set.mem_add.1 hr
    have hfK : ∀ T, f T ∈ K T := fun T => hf T (Set.mem_univ T)
    have hfne : ∀ T : Finset (Fin N), T.Nonempty →
        f T ∈ stdSimplex ℝ (Fin N) ∧ ∀ i, i ∉ T → f T i = 0 := by
      intro T hT
      have h := hfK T
      simp only [hK, if_pos hT] at h
      exact h
    have hf0 : ∀ T : Finset (Fin N), ¬ T.Nonempty → f T = 0 := by
      intro T hT
      have h := hfK T
      simp only [hK, if_neg hT] at h
      exact h
    refine ⟨f, fun T i => ?_, fun T hT => (hfne T hT).1.2, fun T i hi => ?_, fun i => ?_⟩
    · by_cases hT : T.Nonempty
      · exact (hfne T hT).1.1 i
      · rw [hf0 T hT]; exact le_rfl
    · by_cases hT : T.Nonempty
      · exact (hfne T hT).2 i hi
      · rw [hf0 T hT]; rfl
    · have h1 := congrFun e i
      have h2 : z i ≤ 0 := hz i
      simp only [Pi.add_apply] at h1
      show r i ≤ Lm f i
      linarith
  by_contra hr
  obtain ⟨F, u, hFr, hFC⟩ := geometric_hahn_banach_point_closed hCv hCc hr
  set lam : Fin N → ℝ := fun i => -F (Pi.single i 1) with hlam
  have hF : ∀ x : Fin N → ℝ, F x = -∑ i, lam i * x i := by
    intro x
    have e : x = ∑ i, x i • (Pi.single i (1:ℝ) : Fin N → ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [e]
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, hlam]
    ring
  -- a point of the image that puts all weight on a largest `lam`
  have hpick : ∀ T : Finset (Fin N), ∃ g ∈ K T, ∑ i, lam i * g i = mx lam T := by
    intro T
    by_cases hT : T.Nonempty
    · obtain ⟨a, ha, e⟩ := Finset.exists_mem_eq_sup' hT lam
      refine ⟨Pi.single a 1, ?_, ?_⟩
      · simp only [hK, if_pos hT]
        refine ⟨single_mem_stdSimplex ℝ a, fun i hi => ?_⟩
        have hne : i ≠ a := fun h => by rw [h] at hi; exact hi ha
        exact Pi.single_eq_of_ne hne _
      · rw [mx, dif_pos hT, e, Finset.sum_eq_single a]
        · simp
        · intro b _ hb; simp [hb]
        · exact fun h => absurd (Finset.mem_univ _) h
    · refine ⟨0, ?_, ?_⟩
      · simp only [hK, if_neg hT]
        exact rfl
      · simp [mx, hT]
  choose f hfK hfv using hpick
  have hfD : f ∈ D := fun T _ => hfK T
  have hmem : ∀ z : Fin N → ℝ, z ≤ 0 → Lm f + z ∈ C := fun z hz =>
    Set.add_mem_add ⟨f, hfD, rfl⟩ hz
  have hl : ∀ i, 0 ≤ lam i := by
    intro i
    by_contra hc
    have hc := not_le.1 hc
    set t := (F (Lm f) - u) / (-lam i) with ht
    have h0 := hFC (Lm f + 0) (hmem 0 le_rfl)
    rw [add_zero] at h0
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have h1 := hFC _ (hmem (Pi.single i (-t)) (by
      intro j
      by_cases h : j = i
      · subst h; simpa using ht0
      · simp [h]))
    have e : F (Pi.single i (-t)) = lam i * t := by
      rw [hF, Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb]
      · exact fun h => absurd (Finset.mem_univ _) h
    have e2 : lam i * t = u - F (Lm f) := by
      rw [ht]
      have := hc.ne
      field_simp
      ring
    rw [map_add, e, e2] at h1
    linarith
  have h1 := hFC _ (hmem 0 le_rfl)
  rw [add_zero] at h1
  have h2 : ∑ i, lam i * Lm f i = ∑ T, s T * mx lam T := by
    have : ∀ i, lam i * Lm f i = ∑ T, s T * (lam i * f T i) := by
      intro i
      show lam i * ∑ T, f T i * s T = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun T _ => by ring
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← Finset.mul_sum, hfv]
  have h3 := hall_weights s hs r hall lam hl
  rw [hF] at h1 hFr
  rw [h2] at h1
  linarith

end Hall

/-- A finite measure on `[0, C]` without atoms puts little mass on every short interval. -/
lemma small_intervals (ρ : Measure ℝ) [IsFiniteMeasure ρ] [NullSingletonClass ρ] {C : ℝ}
    (hC : 0 ≤ C) (hs : ∀ᵐ x ∂ρ, x ∈ Icc 0 C) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ e, 0 < e → e < δ → ∀ d, ρ.real (Icc (d - e) d) ≤ η := by
  set F : ℝ → ℝ := fun x => ρ.real (Iic x) with hF
  have hdiff : ∀ a b : ℝ, a ≤ b → ρ.real (Icc a b) = F b - F a := by
    intro a b hab
    have h : Iic b = Iic a ∪ Ioc a b := (Iic_union_Ioc_eq_Iic hab).symm
    have e1 : ρ.real (Icc a b) = ρ.real (Ioc a b) := measureReal_congr Ioc_ae_eq_Icc.symm
    simp only [hF]
    rw [e1, h, measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
    ring
  have hcont : Continuous F := by
    have e : F = fun x => F 0 + ∫ t in (0:ℝ)..x, (1:ℝ) ∂ρ := by
      funext x
      rcases le_total 0 x with h | h
      · rw [intervalIntegral.integral_of_le h, setIntegral_const, smul_eq_mul, mul_one]
        have := hdiff 0 x h
        rw [measureReal_congr Ioc_ae_eq_Icc, this]; ring
      · rw [intervalIntegral.integral_of_ge h, setIntegral_const, smul_eq_mul, mul_one]
        have := hdiff x 0 h
        rw [measureReal_congr Ioc_ae_eq_Icc, this]; ring
    rw [e]
    refine continuous_const.add (intervalIntegral.continuous_primitive (fun a b => ?_) 0)
    exact intervalIntegrable_const
  have hu : UniformContinuousOn F (Icc (-1) (C + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu η hη
  refine ⟨min δ 1, lt_min hδ one_pos, fun e he hed d => ?_⟩
  have hout : ∀ a b : ℝ, (b < 0 ∨ C < a) → ρ.real (Icc a b) = 0 := by
    intro a b hab
    have : ρ (Icc a b) = 0 := by
      refine measure_mono_null (t := {x | ¬ x ∈ Icc 0 C}) (fun x hx hc => ?_) (ae_iff.1 hs)
      rcases hab with h | h
      · exact absurd (hc.1.trans hx.2) (not_le.2 h)
      · exact absurd (hx.1.trans hc.2) (not_le.2 h)
    rw [measureReal_def, this, ENNReal.toReal_zero]
  have he1 : e < 1 := hed.trans_le (min_le_right _ _)
  rcases lt_or_ge d 0 with hd | hd
  · rw [hout _ _ (Or.inl hd)]; exact hη.le
  rcases lt_or_ge (C + 1) d with hd' | hd'
  · rw [hout _ _ (Or.inr (by linarith))]; exact hη.le
  rw [hdiff _ _ (by linarith)]
  have h1 := h d ⟨by linarith, hd'⟩ (d - e) ⟨by linarith, by linarith⟩ (by
    rw [Real.dist_eq, sub_sub_cancel, abs_of_pos he]
    exact hed.trans_le (min_le_left _ _))
  rw [Real.dist_eq] at h1
  exact (le_abs_self _).trans h1.le

/-- The values below the price rank `q` of a price `Q` below `d` earn at most `k`. -/
lemma price_main {V : ℝ} {η : Measure ℝ} [IsProbabilityMeasure η] (hsupp : ∀ᵐ z ∂η, z ∈ Icc 0 V)
    {k q0 : ℝ} (hk : 0 < k) (h0 : 0 < q0) (heq : Phi η V q0 = k) (hle : ∀ q ≤ q0, Phi η V q ≤ k)
    (hgt : ∀ q, q0 < q → k < Phi η V q) {d : ℝ} (hd : 0 ≤ d) :
    ∫ s in Ioc (0:ℝ) 1, {s | Qp η V k s < d}.indicator (fun s => qf η V s - d) s ≤ k := by
  have hV := V_nonneg hsupp
  set Q := Qp η V k with hQ
  have hQm : Measurable Q := Qp_meas hV k
  have hQmono : MonotoneOn Q (Icc 0 1) := Qp_mono hsupp hk h0 heq hle hgt
  have hIocI : ∀ s ∈ Ioc (0:ℝ) 1, s ∈ Icc (0:ℝ) 1 := fun s hs => ⟨hs.1.le, hs.2⟩
  set A := {s | s ∈ Ioc (0:ℝ) 1 ∧ Q s < d} with hA
  have hAm : MeasurableSet A := measurableSet_Ioc.inter (measurableSet_lt hQm measurable_const)
  have e : ∫ s in Ioc (0:ℝ) 1, {s | Q s < d}.indicator (fun s => qf η V s - d) s
      = ∫ s, A.indicator (fun s => qf η V s - d) s := by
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
  have e2 : ∫ s, A.indicator (fun s => qf η V s - d) s = Phi η V q - d * q := by
    rw [integral_indicator hAm, setIntegral_congr_set hae, ← intervalIntegral.integral_of_le hq0',
      intervalIntegral.integral_sub (qf_int hV _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    rfl
  rw [e2]
  rcases hq0'.eq_or_lt with h | h
  · rw [← h, Phi_zero, mul_zero, sub_zero]; exact hk.le
  have hlim : ∀ᶠ s in 𝓝[<] q, Phi η V s - d * s ≤ k := by
    filter_upwards [Ioo_mem_nhdsLT h] with s hs
    have h2 := (hbelow s hs).2
    rw [hQ, Qp, div_lt_iff₀ hs.1] at h2
    have := le_max_left (Phi η V s - k) 0
    linarith
  exact le_of_tendsto (((Phi_cont hV).sub (continuous_const.mul continuous_id)).continuousWithinAt
    (s := Iio q) (x := q)) hlim

end B59

end


section
set_option linter.all false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace B59

variable {N : ℕ} [NeZero N] {V : ℝ} {π : Measure (Fin N → ℝ)} [IsProbabilityMeasure π]

/-! ## Common values attain the bound -/

section Common

variable (hN : 2 ≤ N) (hv : Supported V π) [hat : ∀ i, NullSingletonClass (marg π i)]
include hN hv hat

/-- The fixed point below the revenue at `0` is Zhang's bound. -/
lemma zbound_eq {R : ℝ} (hR : 0 ≤ R) (hR1 : ∀ i, R ≤ Rf (marg π i) V 0)
    (hlt : ∀ i, R < Rf (marg π i) V 0)
    (hfix : ∑ i, kap (marg π i) V R = mN π - R) : zbound V π = R := by
  have hsupp := fun i => marg_supp hv i
  have hm := fun i => mean_pos_atomless (hsupp i)
  have hi0 : Fin N := 0
  obtain ⟨hZ0, -, hZ⟩ := zbound_spec hN hv
  have hle : zbound V π ≤ R := csInf_le ⟨0, fun _ h => h.1⟩ ⟨hR, hfix.le⟩
  refine le_antisymm hle (le_of_not_gt fun hc => ?_)
  set R1 := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N => Rf (marg π i) V 0) with hR1d
  have hR10 : 0 ≤ R1 := (Rf_nonneg (hsupp hi0) 0).trans
    (Finset.le_sup' (fun i : Fin N => Rf (marg π i) V 0) (Finset.mem_univ hi0))
  have hRR1 : R < R1 := (hlt hi0).trans_le
    (Finset.le_sup' (fun i : Fin N => Rf (marg π i) V 0) (Finset.mem_univ hi0))
  have hR1m : R1 < mN π := by
    rw [hR1d, Finset.sup'_lt_iff]
    exact fun i _ => (Rf_zero_lt (hsupp i)).trans_le (mean_marg_le_mN hv i)
  have hk1 : ∀ i : Fin N, kap (marg π i) V R1 = 0 := fun i => le_antisymm
    (kap_le (hsupp i) (hm i) le_rfl
      (Finset.le_sup' (fun i : Fin N => Rf (marg π i) V 0) (Finset.mem_univ i)))
    (kap_nonneg (hsupp i) (hm i) hR10)
  have hsum : ∀ a b x y : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → 0 ≤ x → 0 ≤ y →
      ∑ i, kap (marg π i) V (a * x + b * y)
        ≤ a * ∑ i, kap (marg π i) V x + b * ∑ i, kap (marg π i) V y := by
    intro a b x y ha hb hab hx hy
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (kap_convex (hsupp i) (hm i)).2 hx hy ha hb hab
  have hseg : R ∈ openSegment ℝ (zbound V π) R1 := by
    rw [openSegment_eq_Ioo (hc.trans hRR1)]
    exact ⟨hc, hRR1⟩
  obtain ⟨a, b, ha, hb, hab, e⟩ := hseg
  have h2 := hsum a b (zbound V π) R1 ha.le hb.le hab hZ0.le hR10
  simp only [smul_eq_mul] at e
  rw [e, hfix, hZ, Finset.sum_eq_zero fun i _ => hk1 i, mul_zero, add_zero] at h2
  have h3 : b * (R1 - mN π) < 0 := mul_neg_of_pos_of_neg hb (by linarith)
  have h4 : mN π - R - a * (mN π - zbound V π) = -(b * (R1 - mN π)) := by
    have ea : a = 1 - b := by linarith
    rw [← e, ea]; ring
  linarith

/-- **Theorem 4, converse** (the paper's Theorem 1). With common values some equilibrium has
revenue equal to Zhang's bound. -/
theorem attained_of_common (hc : ∀ᵐ v ∂π, ∀ i j, v i = v j) :
    ∃ σ, IsBCCE V π σ ∧ revenue σ = zbound V π := by
  have hsupp := fun i => marg_supp hv i
  have i0 : Fin N := 0
  set η := marg π 0 with hη
  have hs : ∀ᵐ z ∂η, z ∈ Icc 0 V := hsupp 0
  have hV := V_nonneg hs
  have hNr : (0:ℝ) < N := Nat.cast_pos.2 (by omega)
  have hmarg : ∀ i, marg π i = η := fun i => by
    rw [hη, marg, marg]
    exact Measure.map_congr (by filter_upwards [hc] with v h using h i 0)
  have hm : 0 < mean η := mean_pos_atomless hs
  have hmN : mN π = mean η := by
    rw [hη, mean_marg, mN]
    refine integral_congr_ae ?_
    filter_upwards [hc] with v h
    obtain ⟨j, hj⟩ := exists_top v
    rw [← hj, h j 0]
  have hMn : mean η ≤ N * mean η := le_mul_of_one_le_left hm.le (by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith)
  obtain ⟨K, hK, hroot⟩ := root_exists hs (M := mean η) (n := (N:ℝ)) hNr hm le_rfl hMn
  set R := Rf η V K with hR
  have hKm : K < mean η := by
    refine lt_of_not_ge fun h => ?_
    have h1 : R = 0 := Rf_of_mean_le hs h
    have h2 : (N:ℝ) * mean η ≤ N * K := mul_le_mul_of_nonneg_left h hNr.le
    have h3 : (2:ℝ) ≤ N := by exact_mod_cast hN
    have h4 := mul_le_mul_of_nonneg_right h3 hm.le
    linarith
  have hZ : zbound V π = R := by
    have hlt : R < Rf η V 0 := Rf_strict hs le_rfl hK hKm.le
    refine zbound_eq hN hv (Rf_nonneg hs K) (fun i => by rw [hmarg]; exact hlt.le)
      (fun i => by rw [hmarg]; exact hlt) ?_
    rw [Finset.sum_congr rfl fun i _ => by rw [hmarg i, hR, kap_Rf hs hm hK.le hKm.le],
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hmN]
    linarith
  obtain ⟨q0, h0, h1, heq, hle, hgt⟩ := threshold hs hK hKm
  set Q := Qp η V K with hQ
  have hQm : Measurable Q := Qp_meas hV K
  have hQbel : ∀ q ≤ q0, Q q = 0 := fun q hq => Qp_below hs hK h0 heq hle hgt hq
  have hQmono : MonotoneOn Q (Icc 0 1) := Qp_mono hs hK h0 heq hle hgt
  have hQ0 : ∀ s ∈ Ioc (0:ℝ) 1, 0 ≤ Q s := fun s hs' => Qp_nonneg hs'.1.le
  have hQV : ∀ s ∈ Ioc (0:ℝ) 1, Q s ≤ V := fun s hs' =>
    (Qp_le hs hK.le ⟨hs'.1.le, hs'.2⟩).trans (mean_le_V hs)
  have hcdfm : Measurable (cdf η) := (monotone_cdf η).measurable
  have hv0 : Measurable fun v : Fin N → ℝ => v 0 := measurable_pi_apply 0
  set c : (Fin N → ℝ) → ℝ := fun v => Q (cdf η (v 0)) with hcd
  have hcm : Measurable c := hQm.comp (hcdfm.comp hv0)
  -- transfer to the uniform rank
  have htr : ∀ F : ℝ → ℝ → ℝ, Measurable (fun p : ℝ × ℝ => F p.1 p.2) →
      ∫ v, F (v 0) (cdf η (v 0)) ∂π = ∫ s in Ioc (0:ℝ) 1, F (qf η V s) s := by
    intro F hF
    have hg : Measurable fun z => F z (cdf η z) := hF.comp (measurable_id.prodMk hcdfm)
    have a := integral_map (μ := π) hv0.aemeasurable (f := fun z => F z (cdf η z))
      hg.aestronglyMeasurable
    have e : π.map (fun v => v 0) = η := rfl
    rw [e] at a
    rw [← a]
    have b := integral_map (μ := volume.restrict (Ioc (0:ℝ) 1))
      (qf_mono (ν := η) hV).measurable.aemeasurable (f := fun z => F z (cdf η z))
      hg.aestronglyMeasurable
    rw [map_qf hs] at b
    rw [b]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs' => ?_
    simp only [cdf_qf hs hs']
  have hcrank : ∀ᵐ v ∂π, cdf η (v 0) ∈ Ioc (0:ℝ) 1 := by
    have h : ∀ᵐ z ∂η, cdf η z ∈ Ioc (0:ℝ) 1 := by
      have : ∀ᵐ z ∂(volume.restrict (Ioc (0:ℝ) 1)).map (qf η V), cdf η z ∈ Ioc (0:ℝ) 1 := by
        refine (ae_map_iff (qf_mono hV).measurable.aemeasurable
          (hcdfm measurableSet_Ioc)).2 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
        rw [cdf_qf hs hs']; exact hs'
      rwa [map_qf hs] at this
    exact ae_of_ae_map hv0.aemeasurable h
  have hcV : ∀ᵐ v ∂π, 0 ≤ c v ∧ c v ≤ V := by
    filter_upwards [hcrank] with v h using ⟨hQ0 _ h, hQV _ h⟩
  have hEQ : ∫ v, c v ∂π = R := by
    have := htr (fun _ s => Q s) (hQm.comp measurable_snd)
    rw [hR, Rf, intervalIntegral.integral_of_le zero_le_one]
    exact this
  have hci : Integrable c π := by
    refine Integrable.of_bound hcm.aestronglyMeasurable V ?_
    filter_upwards [hcV] with v h
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2
  have hxi : ∀ i : Fin N, Integrable (fun v => v i) π := coord_int hv
  set σ := π.map (fun v => (v, fun _ : Fin N => c v)) with hσ
  have hpm : Measurable fun v : Fin N → ℝ => (v, fun _ : Fin N => c v) :=
    measurable_id.prodMk (measurable_pi_iff.2 fun _ => hcm)
  have hshare : ∀ (x : ℝ) (i : Fin N), share (fun _ : Fin N => x) i = (N:ℝ)⁻¹ := by
    intro x i
    have ht : top (fun _ : Fin N => x) = x :=
      le_antisymm (top_le fun _ => le_rfl) (le_top (fun _ : Fin N => x) i)
    unfold share
    rw [if_pos ht.symm, Finset.filter_true_of_mem fun _ _ => ht.symm, Finset.card_univ,
      Fintype.card_fin]
  have htop : ∀ x : ℝ, top (fun _ : Fin N => x) = x := fun x =>
    le_antisymm (top_le fun _ => le_rfl) (le_top (fun _ : Fin N => x) 0)
  have hpym : ∀ i, Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) => pay i z.1 z.2 := fun i =>
    ((measurable_share i).comp measurable_snd).mul
      (((measurable_pi_apply i).comp measurable_fst).sub
        ((measurable_pi_apply i).comp measurable_snd))
  have hU : ∀ i, ∫ z, pay i z.1 z.2 ∂σ = K := by
    intro i
    rw [hσ, integral_map hpm.aemeasurable (hpym i).aestronglyMeasurable]
    have e : ∀ᵐ v ∂π, pay i v (fun _ => c v) = (N:ℝ)⁻¹ * (v 0 - c v) := by
      filter_upwards [hc] with v h
      rw [pay, hshare, h i 0]
    rw [integral_congr_ae e, integral_const_mul, integral_sub (hxi 0) hci, hEQ]
    have e2 : ∫ v, v 0 ∂π = mean η := (mean_marg 0).symm
    rw [e2]
    have : mean η - R = N * K := by linarith
    rw [this, inv_mul_cancel_left₀ hNr.ne']
  refine ⟨σ, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨by rw [hσ, Measure.map_apply hpm MeasurableSet.univ]; simp⟩
  · rw [hσ, Measure.map_map measurable_fst hpm]
    exact Measure.map_id
  · have hm' : MeasurableSet {z : (Fin N → ℝ) × (Fin N → ℝ) | ∀ i, z.2 i ∈ Icc 0 V} := by
      simp only [setOf_forall]
      exact MeasurableSet.iInter fun i => (((measurable_pi_apply i).comp measurable_snd))
        measurableSet_Icc
    refine (ae_map_iff hpm.aemeasurable hm').2 ?_
    filter_upwards [hcV] with v h i using h
  · intro i d hd
    rw [hU]
    have hup : Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) => Function.update z.2 i d := by
      refine measurable_pi_iff.2 fun j => ?_
      by_cases hj : j = i
      · subst hj; simp
      · simp only [Function.update_of_ne hj]
        exact (measurable_pi_apply j).comp measurable_snd
    have hdm : Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) =>
        pay i z.1 (Function.update z.2 i d) :=
      ((measurable_share i).comp hup).mul
        (((measurable_pi_apply i).comp measurable_fst).sub ((measurable_pi_apply i).comp hup))
    rw [hσ, integral_map hpm.aemeasurable hdm.aestronglyMeasurable]
    haveI : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
    obtain ⟨j, hj⟩ := exists_ne i
    have hoth : ∀ x : ℝ, others i hN (fun _ : Fin N => x) = x := fun x =>
      le_antisymm (Finset.sup'_le _ _ fun _ _ => le_rfl)
        (le_others hN hj (fun _ : Fin N => x))
    rcases hd.1.eq_or_lt with hd0 | hd0
    · -- the fixed bid `0`
      have e : ∀ᵐ v ∂π, pay i v (Function.update (fun _ => c v) i d)
          ≤ (N:ℝ)⁻¹ * (if cdf η (v 0) ≤ q0 then v 0 else 0) := by
        filter_upwards [hc, hcrank, hcV] with v h hr hcv
        rw [← hd0]
        by_cases hq : cdf η (v 0) ≤ q0
        · have hc0 : c v = 0 := hQbel _ hq
          have : Function.update (fun _ : Fin N => c v) i 0 = fun _ => (0:ℝ) := by
            funext k
            by_cases hk : k = i
            · subst hk; simp
            · rw [Function.update_of_ne hk, hc0]
          rw [this, pay, hshare, if_pos hq, h i 0, sub_zero]
        · have hcp : 0 < c v := by
            have hq' := not_le.1 hq
            show 0 < Q (cdf η (v 0))
            rw [hQ, Qp_above hs hK h0 heq hle hgt hq'.le]
            exact div_pos (sub_pos.2 (hgt _ hq')) hr.1
          have h2 := pay_dev hN i v (fun _ => c v) 0 (by rw [hoth]; exact hcp.ne')
          rw [h2, hoth, if_neg (not_lt.2 hcp.le), if_neg hq, mul_zero]
      have hm1 : Measurable fun v : Fin N → ℝ => if cdf η (v 0) ≤ q0 then v 0 else 0 :=
        Measurable.ite (measurableSet_le (hcdfm.comp hv0) measurable_const) hv0 measurable_const
      have i1 : Integrable (fun v : Fin N → ℝ => if cdf η (v 0) ≤ q0 then v 0 else 0) π := by
        refine Integrable.of_bound hm1.aestronglyMeasurable V ?_
        filter_upwards [hv] with v h
        split
        · rw [Real.norm_eq_abs, abs_of_nonneg (h 0).1]; exact (h 0).2
        · rw [norm_zero]; exact hV
      have i2 : Integrable (fun v => pay i v (Function.update (fun _ => c v) i d)) π := by
        refine Integrable.of_bound (hdm.comp hpm).aestronglyMeasurable V ?_
        filter_upwards [hv] with v h
        show ‖pay i v (Function.update (fun _ => c v) i d)‖ ≤ V
        rw [Real.norm_eq_abs, pay, abs_mul, abs_of_nonneg (share_nonneg _ _), Function.update_self,
          ← hd0, sub_zero, abs_of_nonneg (h i).1]
        exact (mul_le_of_le_one_left (h i).1 (share_le_one _ _)).trans (h i).2
      refine (integral_mono_ae i2 (i1.const_mul _) e).trans ?_
      rw [integral_const_mul]
      have e3 : ∫ v, (if cdf η (v 0) ≤ q0 then v 0 else 0) ∂π = K := by
        have := htr (fun z s => if s ≤ q0 then z else 0) (Measurable.ite
          (measurableSet_le measurable_snd measurable_const) measurable_fst measurable_const)
        rw [this]
        have e4 : ∫ s in Ioc (0:ℝ) 1, (if s ≤ q0 then qf η V s else 0)
            = ∫ s in Ioc (0:ℝ) 1, (Ioc 0 q0).indicator (qf η V) s := by
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs' => ?_
          by_cases h : s ≤ q0
          · rw [if_pos h, indicator_of_mem (show s ∈ Ioc 0 q0 from ⟨hs'.1, h⟩)]
          · rw [if_neg h, indicator_of_notMem (show s ∉ Ioc 0 q0 from fun c' => h c'.2)]
        rw [e4, setIntegral_indicator measurableSet_Ioc,
          inter_eq_self_of_subset_right (Ioc_subset_Ioc_right h1.le),
          ← intervalIntegral.integral_of_le h0.le]
        exact heq
      rw [e3]
      exact mul_le_of_le_one_left hK.le (inv_le_one_of_one_le₀ (by
        have : (2:ℝ) ≤ N := by exact_mod_cast hN
        linarith))
    · -- a positive fixed bid
      have hne : ∀ᵐ v ∂π, c v ≠ d := by
        have h : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 1), Q s ≠ d := by
          have hsub : {s | s ∈ Ioc (0:ℝ) 1 ∧ Q s = d}.Subsingleton := by
            intro a ha b hb
            have hq : ∀ s, s ∈ Ioc (0:ℝ) 1 → Q s = d → q0 ≤ s := fun s _ e =>
              le_of_not_gt fun hlt => by
                rw [hQbel s hlt.le] at e
                exact hd0.ne e
            exact (Qp_strict hs hK h0 heq hle hgt).injOn ⟨hq a ha.1 ha.2, ha.1.2⟩
              ⟨hq b hb.1 hb.2, hb.1.2⟩ (ha.2.trans hb.2.symm)
          have := hsub.countable.ae_notMem (volume.restrict (Ioc (0:ℝ) 1))
          filter_upwards [this, ae_restrict_mem measurableSet_Ioc] with s h1' h2' e
          exact h1' ⟨h2', e⟩
        have h2 : ∀ᵐ z ∂η, Q (cdf η z) ≠ d := by
          have : ∀ᵐ z ∂(volume.restrict (Ioc (0:ℝ) 1)).map (qf η V), Q (cdf η z) ≠ d := by
            refine (ae_map_iff (qf_mono hV).measurable.aemeasurable
              ((hQm.comp hcdfm) (measurableSet_singleton d).compl)).2 ?_
            filter_upwards [h, ae_restrict_mem measurableSet_Ioc] with s hs1 hs2
            show Q (cdf η (qf η V s)) ≠ d
            rw [cdf_qf hs hs2]; exact hs1
          rwa [map_qf hs] at this
        exact ae_of_ae_map hv0.aemeasurable h2
      have e : ∀ᵐ v ∂π, pay i v (Function.update (fun _ => c v) i d)
          = if Q (cdf η (v 0)) < d then v 0 - d else 0 := by
        filter_upwards [hc, hne] with v h hn
        rw [pay_dev hN i v _ d (by rw [hoth]; exact hn), hoth, h i 0]
      rw [integral_congr_ae e]
      have := htr (fun z s => if Q s < d then z - d else 0) (Measurable.ite
        (measurableSet_lt (hQm.comp measurable_snd) measurable_const)
        (measurable_fst.sub measurable_const) measurable_const)
      rw [this]
      refine le_trans (le_of_eq ?_) (price_main hs hK h0 heq hle hgt hd.1)
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
      simp only [indicator_apply, mem_setOf_eq, ← hQ]
  · have hrm : Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) => top z.2 :=
      measurable_top.comp measurable_snd
    unfold revenue
    rw [hσ, integral_map hpm.aemeasurable hrm.aestronglyMeasurable, hZ, ← hEQ]
    exact integral_congr_ae (ae_of_all _ fun v => htop _)

/-- **Theorem 4.** Some equilibrium has revenue equal to Zhang's bound if and only if all values
are almost surely equal. -/
theorem attained_iff_common :
    (∃ σ, IsBCCE V π σ ∧ revenue σ = zbound V π) ↔ ∀ᵐ v ∂π, ∀ i j, v i = v j :=
  ⟨fun ⟨_, hσ, h⟩ => common_of_attained hN hv hσ h, attained_of_common hN hv⟩

end Common
end B59

end


section
set_option linter.all false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace B59

/-! ## Common values above a level give equilibria down to Zhang's bound (Theorem 3) -/

section Suff

variable {N : ℕ} [NeZero N] {V : ℝ} {π : Measure (Fin N → ℝ)} [IsProbabilityMeasure π]
  (hN : 2 ≤ N) (hv : Supported V π) [hat : ∀ i, NullSingletonClass (marg π i)]
include hN hv hat

set_option maxHeartbeats 3000000 in
lemma near_bound {t : ℝ} (hcom : ∀ᵐ v ∂π, t < top v → ∀ i j, v i = v j)
    (htr : ∀ i, ∫ x, (Iic t).indicator id x ∂marg π i = kap (marg π i) V (zbound V π))
    {η : ℝ} (hη : 0 < η) : ∃ σ, IsBCCE V π σ ∧ revenue σ ≤ zbound V π + η := by
  obtain ⟨hZ0, hZm, hfix⟩ := zbound_spec hN hv
  set Z := zbound V π with hZ
  have hsupp := fun i => marg_supp hv i
  have hm := fun i => mean_pos_atomless (hsupp i)
  have hNr : (0:ℝ) < N := Nat.cast_pos.2 (by omega)
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  set i0 : Fin N := 0 with hi0
  have hV := V_nonneg (hsupp i0)
  set k : Fin N → ℝ := fun i => kap (marg π i) V Z with hk
  set A : Set (Fin N → ℝ) := {v | top v ≤ t} with hAd
  have hAm : MeasurableSet A := measurableSet_le measurable_top measurable_const
  set q0 := π.real A with hq0d
  have hco : ∀ i : Fin N, Measurable fun v : Fin N → ℝ => v i := fun i => measurable_pi_apply i
  -- values above the level are common
  have hF1 : ∀ᵐ v ∂π, v ∉ A → ∀ i, v i = top v := by
    filter_upwards [hcom] with v h hnA i
    obtain ⟨j, hj⟩ := exists_top v
    rw [← hj]; exact h (not_le.1 hnA) i j
  have hreal : ∀ (i : Fin N) (y : ℝ), π.real {v | v i ≤ y} = cdf (marg π i) y := by
    intro i y
    rw [cdf_eq_real, measureReal_def, measureReal_def, marg,
      Measure.map_apply (hco i) measurableSet_Iic]
    rfl
  have hF2 : ∀ (i : Fin N) (y : ℝ), t ≤ y → cdf (marg π i) y = cdf (marg π i0) y := by
    intro i y hy
    rw [← hreal, ← hreal]
    refine measureReal_congr (Filter.eventuallyEq_set.2 ?_)
    filter_upwards [hF1] with v h
    show v i ≤ y ↔ v i0 ≤ y
    by_cases hA : v ∈ A
    · exact ⟨fun _ => (le_top v i0).trans (hA.trans hy), fun _ => (le_top v i).trans (hA.trans hy)⟩
    · rw [h hA i, h hA i0]
  have hF3 : ∀ i : Fin N, {v : Fin N → ℝ | v i ≤ t} =ᵐ[π] A := by
    intro i
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [hF1] with v h
    refine ⟨fun hi => ?_, fun hA => (le_top v i).trans hA⟩
    by_contra hA
    rw [show v i = top v from h hA i] at hi
    exact hA hi
  have hcdft : ∀ i : Fin N, cdf (marg π i) t = q0 := fun i => by
    rw [← hreal, hq0d]; exact measureReal_congr (hF3 i)
  have hq0I : 0 ≤ q0 := measureReal_nonneg
  have hq01 : q0 ≤ 1 := measureReal_le_one
  have hsumk : ∑ i, k i = mN π - Z := hfix
  have htrA : ∀ i, ∫ x, (Iic t).indicator id x ∂marg π i = k i := htr
  have hq0pos : 0 < q0 := by
    refine hq0I.lt_of_ne fun h => ?_
    have : ∀ i, k i = 0 := by
      intro i
      rw [← htrA i]
      refine integral_eq_zero_of_ae ?_
      have h1 : (marg π i) (Iic t) = 0 := by
        have h2 : (marg π i).real (Iic t) = 0 := by rw [← cdf_eq_real, hcdft i, ← h]
        rwa [measureReal_eq_zero_iff] at h2
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with x hx
      rw [indicator_of_notMem hx]; rfl
    rw [Finset.sum_eq_zero fun i _ => this i] at hsumk
    linarith
  have hmean : ∀ i : Fin N, ∫ x, x ∂marg π i = mean (marg π i) := fun i => rfl
  have hq0lt : q0 < 1 := by
    refine hq01.lt_of_ne fun h => ?_
    have : ∀ i, k i = mean (marg π i) := by
      intro i
      rw [← htrA i]
      have h1 : (marg π i) (Iic t)ᶜ = 0 := by
        rw [prob_compl_eq_zero_iff measurableSet_Iic, ← ofReal_measureReal (μ := marg π i),
          ← cdf_eq_real, hcdft i, h, ENNReal.ofReal_one]
      refine integral_congr_ae ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with x hx
      rw [indicator_of_mem (not_not.1 hx)]; rfl
    rw [Finset.sum_congr rfl fun i _ => this i] at hsumk
    have := mN_le_sum (π := π) hv
    linarith
  have ht : t ∈ Icc 0 V := by
    refine ⟨le_of_not_gt fun h => ?_, le_of_not_gt fun h => ?_⟩
    · have h0 : (marg π i0) (Iic t) = 0 :=
        measure_mono_null (t := {z | ¬ z ∈ Icc 0 V}) (fun z hz h' =>
          absurd (h'.1.trans hz) (not_le.2 h)) (ae_iff.1 (hsupp i0))
      have := hcdft i0
      rw [cdf_eq_real, measureReal_def, h0, ENNReal.toReal_zero] at this
      linarith
    · have h1 := monotone_cdf (marg π i0) h.le
      rw [cdf_V (hsupp i0), hcdft i0] at h1
      linarith
  have hq0Ioc : q0 ∈ Ioc (0:ℝ) 1 := ⟨hq0pos, hq0lt.le⟩
  have hkPhi : ∀ i, Phi (marg π i) V q0 = k i := fun i => by
    rw [← htrA i, trunc_Phi (hsupp i) ht hq0Ioc (hcdft i)]
  set x0 := qf (marg π i0) V with hx0
  have hF4 : ∀ (i : Fin N), ∀ s ∈ Ioc q0 1, qf (marg π i) V s = x0 s := by
    intro i s hs
    have hsI : s ∈ Ioc (0:ℝ) 1 := ⟨hq0pos.trans hs.1, hs.2⟩
    have habove : ∀ j : Fin N, t < qf (marg π j) V s := by
      intro j
      refine lt_of_not_ge fun h => ?_
      have := (qf_le_iff (hsupp j) hsI ht).1 h
      rw [hcdft j] at this
      exact absurd this (not_le.2 hs.1)
    refine le_antisymm ?_ ?_
    · refine (qf_le_iff (hsupp i) hsI (qf_mem hV s)).2 ?_
      rw [hF2 i _ (habove i0).le]
      exact (qf_le_iff (hsupp i0) hsI (qf_mem hV s)).1 le_rfl
    · refine (qf_le_iff (hsupp i0) hsI (qf_mem hV s)).2 ?_
      rw [← hF2 i _ (habove i).le]
      exact (qf_le_iff (hsupp i) hsI (qf_mem hV s)).1 le_rfl
  have hPhidiff : ∀ (i : Fin N), ∀ q ∈ Icc q0 1,
      Phi (marg π i) V q - k i = Phi (marg π i0) V q - k i0 := by
    intro i q hq
    rw [← hkPhi i, ← hkPhi i0, Phi_sub hV, Phi_sub hV]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
    rw [uIoc_of_le hq.1] at hs
    exact hF4 i s ⟨hs.1, hs.2.trans hq.2⟩
  have hkpos : ∀ i, 0 < k i := fun i => hkPhi i ▸ Phi_pos (hsupp i) hq0Ioc
  have hkm : ∀ i, k i < mean (marg π i) := by
    intro i
    rw [← hkPhi i, ← Phi_one (hsupp i)]
    have h1 := Phi_sub (ν := marg π i) hV q0 1
    have h2 : 0 < ∫ s in q0..1, qf (marg π i) V s :=
      intervalIntegral.intervalIntegral_pos_of_pos_on (qf_int hV _ _)
        (fun s hs => qf_pos (hsupp i) ⟨hq0pos.trans hs.1, hs.2.le⟩) hq0lt
    linarith
  have hRk : ∀ i, Rf (marg π i) V (k i) = Z := fun i =>
    kap_eq (hsupp i) (hm i) hZ0.le (hkpos i)
  -- the price quantile
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have hq0C : q0 ∈ Icc (0:ℝ) 1 := ⟨hq0I, hq01⟩
  set L := -Real.log q0 with hL
  have hL0 : 0 < L := neg_pos.2 (Real.log_neg hq0pos hq0lt)
  have hPhik : ∀ (i : Fin N), ∀ q, q0 ≤ q → k i ≤ Phi (marg π i) V q := fun i q hq =>
    hkPhi i ▸ Phi_mono hV hq
  have hQA : ∀ i, ∫ q in q0..1, (Phi (marg π i) V q - k i) / q = Z := by
    intro i
    rw [← hRk i, Rf, ← intervalIntegral.integral_add_adjacent_intervals
      (Qp_int (hsupp i) (hkpos i).le h01 hq0C) (Qp_int (hsupp i) (hkpos i).le hq0C h11)]
    have a : ∫ q in (0:ℝ)..q0, Qp (marg π i) V (k i) q = 0 := by
      have : ∀ q ∈ uIcc (0:ℝ) q0, Qp (marg π i) V (k i) q = 0 := fun q hq => by
        rw [Set.uIcc_of_le hq0I] at hq
        have : Phi (marg π i) V q ≤ k i := hkPhi i ▸ Phi_mono hV hq.2
        rw [Qp, max_eq_right (by linarith), zero_div]
      rw [intervalIntegral.integral_congr this, intervalIntegral.integral_zero]
    rw [a, zero_add]
    refine intervalIntegral.integral_congr fun q hq => ?_
    rw [Set.uIcc_of_le hq01] at hq
    rw [Qp, max_eq_left (sub_nonneg.2 (hPhik i q hq.1))]
  have hQAi : IntervalIntegrable (fun q => (Phi (marg π i0) V q - k i0) / q) volume q0 1 := by
    refine ContinuousOn.intervalIntegrable (((Phi_cont hV).sub continuous_const).continuousOn.div
      continuousOn_id fun q hq => ?_)
    rw [Set.uIcc_of_le hq01] at hq
    exact (hq0pos.trans_le hq.1).ne'
  have hinv : IntervalIntegrable (fun q : ℝ => q⁻¹) volume q0 1 :=
    inv_int (hsupp i0) hq0pos hq01
  have hintinv : ∫ q in q0..1, q⁻¹ = L := int_inv (hsupp i0) hq0pos hq01
  have hLN : L < N := by
    have h1 : ∀ i, L * k i ≤ Rf (marg π i) V 0 - Z := by
      intro i
      have i1 := Qp_int (hsupp i) (k := 0) le_rfl h01 hq0C
      have i2 := Qp_int (hsupp i) (k := 0) le_rfl hq0C h11
      have e : Rf (marg π i) V 0 = (∫ q in (0:ℝ)..q0, Qp (marg π i) V 0 q)
          + ∫ q in q0..1, Qp (marg π i) V 0 q :=
        (intervalIntegral.integral_add_adjacent_intervals i1 i2).symm
      have a : 0 ≤ ∫ q in (0:ℝ)..q0, Qp (marg π i) V 0 q :=
        intervalIntegral.integral_nonneg hq0I fun q hq => Qp_nonneg hq.1
      have c : ∫ q in q0..1, ((Phi (marg π i) V q - k i) / q + k i * q⁻¹)
          ≤ ∫ q in q0..1, Qp (marg π i) V 0 q := by
        have j : IntervalIntegrable (fun q => (Phi (marg π i) V q - k i) / q) volume q0 1 := by
          refine ContinuousOn.intervalIntegrable (((Phi_cont hV).sub
            continuous_const).continuousOn.div continuousOn_id fun q hq => ?_)
          rw [Set.uIcc_of_le hq01] at hq
          exact (hq0pos.trans_le hq.1).ne'
        refine intervalIntegral.integral_mono_on hq01 (j.add (hinv.const_mul _)) i2 fun q hq => ?_
        rw [← div_eq_mul_inv, ← add_div, sub_add_cancel, Qp, sub_zero]
        exact div_le_div_of_nonneg_right (le_max_left _ _) (hq0pos.trans_le hq.1).le
      have j : IntervalIntegrable (fun q => (Phi (marg π i) V q - k i) / q) volume q0 1 := by
        refine ContinuousOn.intervalIntegrable (((Phi_cont hV).sub
          continuous_const).continuousOn.div continuousOn_id fun q hq => ?_)
        rw [Set.uIcc_of_le hq01] at hq
        exact (hq0pos.trans_le hq.1).ne'
      rw [intervalIntegral.integral_add j (hinv.const_mul _), intervalIntegral.integral_const_mul,
        hintinv, hQA i] at c
      linarith
    have h2 : L * (mN π - Z) < N * (mN π - Z) := by
      have a : ∑ i, L * k i ≤ ∑ i, (Rf (marg π i) V 0 - Z) := Finset.sum_le_sum fun i _ => h1 i
      have b : ∑ i, (Rf (marg π i) V 0 - Z) < ∑ i : Fin N, (mN π - Z) := by
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
        have := (Rf_zero_lt (hsupp i)).trans_le (mean_marg_le_mN hv i)
        linarith
      rw [← Finset.mul_sum, hsumk] at a
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at b
      linarith
    exact lt_of_mul_lt_mul_right h2 (by linarith)
  -- integrals over `A` and its complement
  have hcint := fun i => coord_int (π := π) hv i
  have htopi := int_top (π := π) hv
  have hkA : ∀ i, ∫ v in A, v i ∂π = k i := by
    intro i
    have h1 : ∫ v in {v : Fin N → ℝ | v i ≤ t}, v i ∂π = k i := by
      rw [← htrA i, marg, integral_map (hco i).aemeasurable
        (measurable_id.indicator measurableSet_Iic).aestronglyMeasurable,
        ]
      exact (integral_indicator ((hco i) measurableSet_Iic)).symm
    rw [← h1]
    exact setIntegral_congr_set (hF3 i).symm
  have hEoff : ∫ v in Aᶜ, top v ∂π = mN π - ∫ v in A, top v ∂π := by
    have := integral_add_compl hAm htopi
    unfold mN
    linarith
  -- the case distinction: is some bidder strictly highest below the level
  set Dom : Fin N → Prop := fun j => ∀ᵐ v ∂π, v ∈ A → ∀ i, i ≠ j → v i < v j with hDom
  have hdomL : ∀ j, Dom j → L < N - 1 := by
    intro j hj
    have e1 : ∫ v in A, top v ∂π = k j := by
      rw [← hkA j]
      refine setIntegral_congr_ae hAm ?_
      filter_upwards [hj] with v h hA
      refine le_antisymm (top_le fun i => ?_) (le_top v j)
      rcases eq_or_ne i j with rfl | hij
      · exact le_rfl
      · exact (h hA i hij).le
    have e2 : ∫ v in Aᶜ, top v ∂π = ∫ s in q0..1, x0 s := by
      have a : ∫ v in Aᶜ, top v ∂π = ∫ v in Aᶜ, v i0 ∂π := by
        refine setIntegral_congr_ae hAm.compl ?_
        filter_upwards [hF1] with v h hA using (h hA i0).symm
      have b : ∫ v in Aᶜ, v i0 ∂π = mean (marg π i0) - k i0 := by
        have c := integral_add_compl hAm (hcint i0)
        rw [hkA i0] at c
        rw [mean_marg]; linarith
      rw [a, b, ← Phi_one (hsupp i0), ← hkPhi i0, Phi_sub hV]
    have e3 : Z = ∫ s in q0..1, x0 s * -Real.log s := by
      set G : ℝ → ℝ := fun q => (Phi (marg π i0) V q - k i0) * Real.log q with hG
      have hGc : ContinuousOn G (Icc q0 1) :=
        ((Phi_cont hV).sub continuous_const).continuousOn.mul
          (Real.continuousOn_log.mono fun q hq => (hq0pos.trans_le hq.1).ne')
      have hcount : {u | ¬ ContinuousAt x0 u}.Countable := (qf_mono hV).countable_not_continuousAt
      have i1 : IntervalIntegrable (fun s => x0 s * Real.log s) volume q0 1 :=
        (qf_int hV q0 1).mul_continuousOn (Real.continuousOn_log.mono fun q hq => by
          rw [Set.uIcc_of_le hq01] at hq
          exact (hq0pos.trans_le hq.1).ne')
      have h := integral_eq_of_hasDerivAt_off_countable_of_le G
        (fun s => x0 s * Real.log s + (Phi (marg π i0) V s - k i0) / s) hq01 hcount hGc
        (fun u hu => by
          have hu0 : 0 < u := hq0pos.trans hu.1.1
          have hc : ContinuousAt x0 u := by
            by_contra c; exact hu.2 c
          have hΦ : HasDerivAt (Phi (marg π i0) V) (x0 u) u :=
            intervalIntegral.integral_hasDerivAt_right (qf_int hV 0 u)
              (qf_mono hV).measurable.stronglyMeasurable.stronglyMeasurableAtFilter hc
          have := (hΦ.sub_const (k i0)).mul (Real.hasDerivAt_log hu0.ne')
          refine this.congr_deriv ?_
          rw [div_eq_mul_inv])
        (i1.add hQAi)
      rw [intervalIntegral.integral_add i1 hQAi, hQA i0] at h
      have hG1 : G 1 = 0 := by simp [hG]
      have hG0 : G q0 = 0 := by simp only [hG, hkPhi i0, sub_self, zero_mul]
      rw [hG1, hG0, sub_self] at h
      have : ∫ s in q0..1, x0 s * -Real.log s = -∫ s in q0..1, x0 s * Real.log s := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun s _ => by ring
      rw [this]; linarith
    have hsumj : ∑ i ∈ Finset.univ.erase j, k i = ∫ s in q0..1, x0 s * (1 + Real.log s) := by
      have h1 : ∑ i ∈ Finset.univ.erase j, k i = (∫ v in Aᶜ, top v ∂π) - Z := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ j), hsumk, hEoff, e1]; ring
      have i1 : IntervalIntegrable (fun s => x0 s * -Real.log s) volume q0 1 :=
        (qf_int hV q0 1).mul_continuousOn (Real.continuousOn_log.mono fun q hq => by
          rw [Set.uIcc_of_le hq01] at hq
          exact (hq0pos.trans_le hq.1).ne').neg
      rw [h1, e2, e3, ← intervalIntegral.integral_sub (qf_int hV _ _) i1]
      exact intervalIntegral.integral_congr fun s _ => by ring
    have hlow : t * (q0 * L) ≤ ∫ s in q0..1, x0 s * (1 + Real.log s) := by
      set e := Real.exp (-1) with he
      set xs := if q0 < e then x0 e else t with hxs
      have hlog : IntervalIntegrable (fun s => 1 + Real.log s) volume q0 1 := by
        refine ContinuousOn.intervalIntegrable (continuousOn_const.add
          (Real.continuousOn_log.mono fun q hq => ?_))
        rw [Set.uIcc_of_le hq01] at hq
        exact (hq0pos.trans_le hq.1).ne'
      have hint1 : ∫ s in q0..1, (1 + Real.log s) = q0 * L := by
        rw [intervalIntegral.integral_add intervalIntegrable_const
          intervalIntegral.intervalIntegrable_log', intervalIntegral.integral_const,
          integral_log, Real.log_one, hL, smul_eq_mul]
        ring
      have he1 : e < 1 := by
        rw [he]; exact Real.exp_lt_one_iff.2 (by norm_num)
      have habv : ∀ s ∈ Ioc q0 1, t ≤ x0 s := fun s hs => by
        refine le_of_not_gt fun h => ?_
        have h' := (qf_le_iff (hsupp i0) ⟨hq0pos.trans hs.1, hs.2⟩ ht).1 h.le
        rw [hcdft i0] at h'
        exact absurd h' (not_le.2 hs.1)
      have hxst : t ≤ xs := by
        rw [hxs]; split
        · rename_i h; exact habv e ⟨h, he1.le⟩
        · exact le_rfl
      have hpt : ∀ s ∈ Ioo q0 1, xs * (1 + Real.log s) ≤ x0 s * (1 + Real.log s) := by
        intro s hs
        have hs0 : 0 < s := hq0pos.trans hs.1
        rcases le_or_gt e s with hes | hes
        · have h1 : 0 ≤ 1 + Real.log s := by
            have := Real.log_le_log (Real.exp_pos _) hes
            rw [Real.log_exp] at this; linarith
          refine mul_le_mul_of_nonneg_right ?_ h1
          rw [hxs]; split
          · exact qf_mono hV hes
          · exact habv s ⟨hs.1, hs.2.le⟩
        · have h1 : 1 + Real.log s ≤ 0 := by
            have := Real.log_lt_log hs0 hes
            rw [he, Real.log_exp] at this; linarith
          refine mul_le_mul_of_nonpos_right ?_ h1
          rw [hxs, if_pos (hs.1.trans hes)]
          exact qf_mono hV hes.le
      have i2 : IntervalIntegrable (fun s => x0 s * (1 + Real.log s)) volume q0 1 :=
        (qf_int hV q0 1).mul_continuousOn (continuousOn_const.add
          (Real.continuousOn_log.mono fun q hq => by
            rw [Set.uIcc_of_le hq01] at hq
            exact (hq0pos.trans_le hq.1).ne'))
      have h := intervalIntegral.integral_mono_on_of_le_Ioo hq01 (hlog.const_mul xs) i2 hpt
      rw [intervalIntegral.integral_const_mul, hint1] at h
      exact (mul_le_mul_of_nonneg_right hxst (mul_nonneg hq0I hL0.le)).trans h
    have hki : ∀ i ∈ Finset.univ.erase j, k i < t * q0 := by
      intro i hi
      have hij := (Finset.mem_erase.1 hi).1
      rw [← hkA i]
      have h1 : ∀ᵐ v ∂π.restrict A, v i < t := by
        refine (ae_restrict_iff' hAm).2 ?_
        filter_upwards [hj] with v h hA
        exact (h hA i hij).trans_le ((le_top v j).trans hA)
      have i1 : Integrable (fun v => v i) (π.restrict A) := (hcint i).restrict
      have h2 : 0 < ∫ v in A, (t - v i) ∂π := by
        refine (integral_pos_iff_support_of_nonneg_ae (by
          filter_upwards [h1] with v h using sub_nonneg.2 h.le)
          ((integrable_const t).sub i1)).2 ?_
        refine pos_iff_ne_zero.2 fun h => ?_
        have h3 := measure_eq_zero_iff_ae_notMem.1 h
        haveI : NeZero (π.restrict A) := ⟨fun c => by
          have : π A = 0 := by
            have := congrArg (fun μ : Measure (Fin N → ℝ) => μ univ) c
            simpa using this
          rw [hq0d, measureReal_def, this, ENNReal.toReal_zero] at hq0pos
          exact lt_irrefl _ hq0pos⟩
        obtain ⟨v, a, b⟩ := (h1.and h3).exists
        exact b (sub_pos.2 a).ne'
      rw [integral_sub (integrable_const t) i1, setIntegral_const, smul_eq_mul, ← hq0d] at h2
      linarith
    have h1 := Finset.sum_lt_sum_of_nonempty (by
      haveI : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
      obtain ⟨i, hi⟩ := exists_ne j
      exact ⟨i, Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩⟩) hki
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one, hsumj] at h1
    have htpos : 0 < t := by
      refine ht.1.lt_of_ne fun h => ?_
      have := hcdft i0
      have h0 : cdf (marg π i0) 0 = 0 := by
        rw [cdf_eq_real, measureReal_def, ← measure_congr Iio_ae_eq_Iic, measure_mono_null
          (t := {z | ¬ z ∈ Icc 0 V}) (fun z hz h' => absurd h'.1 (not_le.2 hz))
          (ae_iff.1 (hsupp i0)), ENNReal.toReal_zero]
      rw [← h, h0] at this
      linarith
    have h2 : (t * q0) * L < (t * q0) * (N - 1) := by
      have := hlow.trans_lt h1
      linarith
    exact lt_of_mul_lt_mul_left h2 (mul_pos htpos hq0pos).le
  -- the slack `theta`
  obtain ⟨θ, hθ0, hθ1, hθN, hθd⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ L < N * (1 - θ) ∧
      ((∃ j, Dom j) → L < (N - 1) * (1 - θ)) := by
    have hN1 : (0:ℝ) < N - 1 := by linarith
    by_cases hD : ∃ j, Dom j
    · obtain ⟨j, hj⟩ := hD
      have hL1 := hdomL j hj
      set θ := (N - 1 - L) / (2 * (N - 1)) with hθ
      have h1 : (N - 1) * (1 - θ) = (N - 1 + L) / 2 := by
        rw [hθ]
        have := hN1.ne'
        field_simp
        ring
      have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
      have hθ1 : θ < 1 := by
        rw [hθ, div_lt_one (by linarith)]; linarith
      refine ⟨θ, hθ0, hθ1, ?_, fun _ => by rw [h1]; linarith⟩
      have : (N - 1) * (1 - θ) ≤ N * (1 - θ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    · set θ := (N - L) / (2 * N) with hθ
      have h1 : N * (1 - θ) = (N + L) / 2 := by
        rw [hθ]
        have := hNr.ne'
        field_simp
        ring
      refine ⟨θ, div_pos (by linarith) (by linarith), ?_, by rw [h1]; linarith,
        fun h => absurd h hD⟩
      rw [hθ, div_lt_one (by linarith)]; linarith
  -- the price
  have hk0 := hkpos i0
  set km := Finset.univ.inf' Finset.univ_nonempty k with hkm'
  have hkm0 : 0 < km := by
    rw [hkm', Finset.lt_inf'_iff]; exact fun i _ => hkpos i
  have hkmle : ∀ i, km ≤ k i := fun i => Finset.inf'_le k (Finset.mem_univ i)
  set cA : ℝ → ℝ → ℝ := fun h u => if u ≤ (km - h) / km then 0 else (km - (km - h) / u) / q0
    with hcA
  set cF : ℝ → ℝ → ℝ := fun h q => (Phi (marg π i0) V q - k i0 + h) / q with hcF
  set cdf0 := cdf (marg π i0) with hcdf0
  set c : ℝ → (Fin N → ℝ) × ℝ → ℝ := fun h p =>
    if p.1 ∈ A then cA h p.2 else cF h (cdf0 (p.1 i0)) with hc
  set U := volume.restrict (Ioc (0:ℝ) 1) with hUd
  haveI : IsProbabilityMeasure U := ⟨by simp [hUd]⟩
  set μ := π.prod U with hμ
  have hcdfm : Measurable cdf0 := (monotone_cdf _).measurable
  have hcAm : ∀ h, Measurable (cA h) := fun h =>
    Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      ((measurable_const.sub (measurable_const.div measurable_id)).div_const _)
  have hcFm : ∀ h, Measurable (cF h) := fun h =>
    ((((Phi_cont hV).measurable.sub_const _).add_const _).div measurable_id)
  have hcm : ∀ h, Measurable (c h) := fun h =>
    Measurable.ite (measurable_fst hAm) ((hcAm h).comp measurable_snd)
      ((hcFm h).comp (hcdfm.comp ((hco i0).comp measurable_fst)))
  -- ranks off `A`
  have hoff : ∀ᵐ v ∂π, v ∉ A → cdf0 (v i0) ∈ Ioc q0 1 ∧ qf (marg π i0) V (cdf0 (v i0)) = v i0 := by
    have hn : ∀ᵐ v ∂π, cdf0 (v i0) ∈ Ioc (0:ℝ) 1 ∧ qf (marg π i0) V (cdf0 (v i0)) = v i0 := by
      have h1 : ∀ᵐ z ∂marg π i0, cdf0 z ∈ Ioc (0:ℝ) 1 ∧ qf (marg π i0) V (cdf0 z) = z := by
        have a : ∀ᵐ z ∂(volume.restrict (Ioc (0:ℝ) 1)).map (qf (marg π i0) V),
            cdf0 z ∈ Ioc (0:ℝ) 1 := by
          refine (ae_map_iff (qf_mono hV).measurable.aemeasurable (hcdfm measurableSet_Ioc)).2 ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          show cdf0 (qf (marg π i0) V s) ∈ Ioc (0:ℝ) 1
          rw [hcdf0, cdf_qf (hsupp i0) hs]; exact hs
        rw [map_qf (hsupp i0)] at a
        exact a.and (qf_cdf (hsupp i0))
      exact ae_of_ae_map (hco i0).aemeasurable h1
    filter_upwards [hn, hF1] with v h h1 hA
    refine ⟨⟨lt_of_le_of_ne (hcdft i0 ▸ monotone_cdf _ (le_of_lt ?_)) fun e => ?_, h.1.2⟩, h.2⟩
    · rw [h1 hA i0]; exact not_le.1 hA
    · have h2 := h.2
      rw [← e] at h2
      have h3 : qf (marg π i0) V q0 ≤ t :=
        (qf_le_iff (hsupp i0) hq0Ioc ht).2 (hcdft i0).ge
      rw [h2, h1 hA i0] at h3
      exact hA h3
  -- integrals over `(0,1]` of functions of the common rank, off `A`
  have hoffint : ∀ g : ℝ → ℝ, Measurable g →
      ∫ v in Aᶜ, g (cdf0 (v i0)) ∂π = ∫ s in q0..1, g s := by
    intro g hg
    have a : ∫ v in Aᶜ, g (cdf0 (v i0)) ∂π
        = ∫ v, (Ioi t).indicator (fun z => g (cdf0 z)) (v i0) ∂π := by
      rw [← integral_indicator hAm.compl]
      refine integral_congr_ae ?_
      filter_upwards [hF1] with v h
      by_cases hA : v ∈ A
      · rw [indicator_of_notMem (show v ∉ Aᶜ from fun c => c hA), indicator_of_notMem]
        exact fun c => absurd ((le_top v i0).trans hA) (not_le.2 c)
      · rw [indicator_of_mem (show v ∈ Aᶜ from hA), indicator_of_mem]
        show t < v i0
        rw [h hA i0]; exact not_le.1 hA
    have hm' : Measurable ((Ioi t).indicator fun z => g (cdf0 z)) :=
      (hg.comp hcdfm).indicator measurableSet_Ioi
    have b := integral_map (μ := π) (hco i0).aemeasurable
      (f := (Ioi t).indicator fun z => g (cdf0 z)) hm'.aestronglyMeasurable
    have d := integral_map (μ := volume.restrict (Ioc (0:ℝ) 1))
      (qf_mono (ν := marg π i0) hV).measurable.aemeasurable
      (f := (Ioi t).indicator fun z => g (cdf0 z)) hm'.aestronglyMeasurable
    rw [map_qf (hsupp i0)] at d
    change ∫ z, (Ioi t).indicator (fun z => g (cdf0 z)) z ∂marg π i0 = _ at b
    rw [a, ← b, d, intervalIntegral.integral_of_le hq01]
    have e : ∫ s in Ioc (0:ℝ) 1, (Ioi t).indicator (fun z => g (cdf0 z)) (qf (marg π i0) V s)
        = ∫ s in Ioc (0:ℝ) 1, (Ioc q0 1).indicator g s := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      have hiff : t < qf (marg π i0) V s ↔ q0 < s := by
        rw [← not_le, ← not_le, qf_le_iff (hsupp i0) hs ht, hcdft i0]
      by_cases h : q0 < s
      · rw [indicator_of_mem (show qf (marg π i0) V s ∈ Ioi t from hiff.2 h),
          indicator_of_mem (show s ∈ Ioc q0 1 from ⟨h, hs.2⟩), hcdf0, cdf_qf (hsupp i0) hs]
      · rw [indicator_of_notMem (show qf (marg π i0) V s ∉ Ioi t from fun c => h (hiff.1 c)),
          indicator_of_notMem (show s ∉ Ioc q0 1 from fun c => h c.1)]
    rw [e, setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right (Ioc_subset_Ioc_left hq0I)]
  have hAT : ∀ (v : Fin N → ℝ), (Finset.univ.filter fun i => v i = top v).Nonempty := fun v => by
    obtain ⟨i, hi⟩ := exists_top v
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  set T : (Fin N → ℝ) → Finset (Fin N) := fun v => Finset.univ.filter fun i => v i = top v with hT
  have hTm : ∀ (S : Finset (Fin N) → Prop), MeasurableSet {v : Fin N → ℝ | S (T v)} := by
    intro S
    have h1 : ∀ R : Finset (Fin N), MeasurableSet {v : Fin N → ℝ | T v = R} := by
      intro R
      have : {v : Fin N → ℝ | T v = R}
          = ⋂ i, {v : Fin N → ℝ | v i = top v ↔ i ∈ R} := by
        ext v
        simp only [mem_setOf_eq, mem_iInter, hT, Finset.ext_iff, Finset.mem_filter,
          Finset.mem_univ, true_and]
      rw [this]
      refine MeasurableSet.iInter fun i => ?_
      have hs : MeasurableSet {v : Fin N → ℝ | v i = top v} :=
        measurableSet_eq_fun (hco i) measurable_top
      by_cases hi : i ∈ R
      · simpa [hi] using hs
      · simp only [hi, iff_false]; exact hs.compl
    have : {v : Fin N → ℝ | S (T v)} = ⋃ R ∈ {R | S R}, {v | T v = R} := by
      ext v; simp
    rw [this]
    exact MeasurableSet.biUnion (Set.to_countable _) fun R _ => h1 R
  -- dominance on `A`
  have hstrict : ∀ W : Finset (Fin N), W.Nonempty → (∀ j, W = {j} → ¬ Dom j) →
      ∫ v in A, (if T v ⊆ W then top v else 0) ∂π < ∑ i ∈ W, k i := by
    intro W hW hdom
    have hsumW : ∑ i ∈ W, k i = ∫ v in A, ∑ i ∈ W, v i ∂π := by
      rw [integral_finsetSum _ fun i _ => (hcint i).restrict]
      exact Finset.sum_congr rfl fun i _ => (hkA i).symm
    have hmeas : Measurable fun v : Fin N → ℝ => if T v ⊆ W then top v else 0 :=
      Measurable.ite (hTm fun R => R ⊆ W) measurable_top measurable_const
    have hi1 : Integrable (fun v : Fin N → ℝ => if T v ⊆ W then top v else 0) π := by
      refine Integrable.of_bound hmeas.aestronglyMeasurable V ?_
      filter_upwards [hv] with v h
      split
      · rw [Real.norm_eq_abs, abs_of_nonneg (top_mem h).1]; exact (top_mem h).2
      · rw [norm_zero]; exact hV
    have hi2 : Integrable (fun v : Fin N → ℝ => ∑ i ∈ W, v i) π :=
      integrable_finsetSum _ fun i _ => hcint i
    have hpt : ∀ᵐ v ∂π, (if T v ⊆ W then top v else 0) ≤ ∑ i ∈ W, v i := by
      filter_upwards [hv] with v h
      split
      · rename_i hs
        obtain ⟨a, ha⟩ := hAT v
        have h1 := (Finset.mem_filter.1 ha).2
        rw [← h1]
        exact Finset.single_le_sum (f := v) (fun j _ => (h j).1) (hs ha)
      · exact Finset.sum_nonneg fun j _ => (h j).1
    rw [hsumW]
    refine lt_of_le_of_ne (integral_mono_ae hi1.restrict hi2.restrict (ae_restrict_of_ae hpt))
      fun heq => ?_
    have h0 : ∫ v in A, ((∑ i ∈ W, v i) - (if T v ⊆ W then top v else 0)) ∂π = 0 := by
      rw [integral_sub hi2.restrict hi1.restrict, heq, sub_self]
    have h1 := (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae (by
      filter_upwards [hpt] with v h using sub_nonneg.2 h)) (hi2.sub hi1).restrict).1 h0
    have h2 : ∀ᵐ v ∂π, v ∈ A → (∑ i ∈ W, v i) = (if T v ⊆ W then top v else 0) := by
      refine (ae_restrict_iff' hAm).1 ?_
      filter_upwards [h1] with v h using sub_eq_zero.1 h
    have h3 : ∀ᵐ v ∂π, v ∈ A → T v ⊆ W ∧ ∀ a ∈ T v, ∀ b ∈ W, b = a := by
      filter_upwards [h2, ae_pos hN hv] with v h hp hA
      have e := h hA
      have hsub : T v ⊆ W := by
        by_contra c
        rw [if_neg c] at e
        exact (Finset.sum_pos (fun i _ => hp i) hW).ne' e
      refine ⟨hsub, fun a ha b hb => ?_⟩
      by_contra hne
      rw [if_pos hsub, ← (Finset.mem_filter.1 ha).2] at e
      have := Finset.single_lt_sum (f := v) (s := W) hne (hsub ha) hb (hp b)
        (fun m _ _ => (hp m).le)
      linarith
    haveI : NeZero (π.restrict A) := ⟨fun c => by
      have : π A = 0 := by
        have := congrArg (fun μ : Measure (Fin N → ℝ) => μ univ) c
        simpa using this
      rw [hq0d, measureReal_def, this, ENNReal.toReal_zero] at hq0pos
      exact lt_irrefl _ hq0pos⟩
    obtain ⟨j, hj⟩ := hW
    have hWj : W = {j} := by
      obtain ⟨v, hv1⟩ := ((ae_restrict_iff' hAm).2 h3).exists
      obtain ⟨a, ha⟩ := hAT v
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨hj, fun b hb => ?_⟩
      rw [hv1.2 a ha b hb, hv1.2 a ha j hj]
    refine hdom j hWj ?_
    filter_upwards [h3] with v h hA i hi
    refine lt_of_le_of_ne ?_ fun e => ?_
    · obtain ⟨a, ha⟩ := hAT v
      have haj : a = j := Finset.mem_singleton.1 (hWj ▸ (h hA).1 ha)
      rw [← haj, (Finset.mem_filter.1 ha).2]; exact le_top v i
    · obtain ⟨a, ha⟩ := hAT v
      have haj : a = j := Finset.mem_singleton.1 (hWj ▸ (h hA).1 ha)
      have hi' : i ∈ T v := Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        rw [e, ← haj, (Finset.mem_filter.1 ha).2]⟩
      exact hi (Finset.mem_singleton.1 (hWj ▸ (h hA).1 hi'))
  -- smallness of the states in which the price exceeds the highest value
  set δ : ℝ → ℝ := fun h => ∫ p, max (c h p - top p.1) 0 ∂μ with hδ
  have htop0 : Tendsto (fun h : ℝ => π.real {v | top v < h / q0}) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun y => cdf (marg π i0) y) (𝓝[>] 0) (𝓝 (cdf (marg π i0) 0)) :=
      ((cdf (marg π i0)).right_continuous 0).mono Ioi_subset_Ici_self
    have h0 : cdf (marg π i0) 0 = 0 := by
      rw [cdf_eq_real, measureReal_def, ← measure_congr Iio_ae_eq_Iic, measure_mono_null
        (t := {z | ¬ z ∈ Icc 0 V}) (fun z hz h' => absurd h'.1 (not_le.2 hz))
        (ae_iff.1 (hsupp i0)), ENNReal.toReal_zero]
    rw [h0] at h1
    have h2 : Tendsto (fun h : ℝ => h / q0) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h3 : Tendsto (fun h : ℝ => h / q0) (𝓝 0) (𝓝 (0 / q0)) := tendsto_id.div_const q0
        rw [zero_div] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h hh using div_pos hh hq0pos
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun h => ?_) (h1.comp h2)
    show _ ≤ cdf (marg π i0) (h / q0)
    rw [← hreal]
    exact measureReal_mono (fun v hv' => (le_top v i0).trans (le_of_lt hv'))
  have haeu : ∀ᵐ p ∂μ, p.2 ∈ Ioc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  have haev : ∀ᵐ p ∂μ, ∀ j, p.1 j ∈ Icc 0 V := Measure.quasiMeasurePreserving_fst.ae hv
  -- facts for small `h`
  have hsmall : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h ∧ h < km ∧ h < k i0 ∧ h / q0 < V ∧
      mean (marg π i0) - k i0 + h < V := by
    have hVpos : 0 < V := (hm i0).trans_le (mean_le_V (hsupp i0))
    have h1 : ∀ a : ℝ, 0 < a → ∀ᶠ h in 𝓝[>] (0:ℝ), h < a := fun a ha =>
      nhdsWithin_le_nhds (Iio_mem_nhds ha)
    filter_upwards [self_mem_nhdsWithin, h1 km hkm0, h1 (k i0) hk0, h1 (V * q0) (mul_pos hVpos hq0pos),
      h1 (V - mean (marg π i0) + k i0) (by
        have := mean_le_V (hsupp i0)
        linarith)] with h a b c d e
    exact ⟨a, b, c, (div_lt_iff₀ hq0pos).2 d, by linarith⟩
  -- bounds on the price
  have hcAb : ∀ h, 0 < h → h < km → ∀ u ∈ Ioc (0:ℝ) 1, 0 ≤ cA h u ∧ cA h u ≤ h / q0 := by
    intro h hh hhk u hu
    simp only [hcA]
    split
    · exact ⟨le_rfl, div_nonneg hh.le hq0I⟩
    · rename_i hc'
      have hc' := not_le.1 hc'
      have h1 : (km - h) / u < km := by
        rw [div_lt_iff₀ hu.1]
        rw [div_lt_iff₀ hkm0] at hc'
        linarith
      have h2 : km - h ≤ (km - h) / u := by
        rw [le_div_iff₀ hu.1]
        exact mul_le_of_le_one_right (by linarith) hu.2
      exact ⟨div_nonneg (by linarith) hq0I, div_le_div_of_nonneg_right (by linarith) hq0I⟩
  have hcFQ : ∀ h, ∀ q ∈ Icc q0 1, cF h q = Qp (marg π i0) V (k i0 - h) q ∨ h < 0 := by
    intro h q hq
    by_cases hh : h < 0
    · exact Or.inr hh
    left
    have := hPhik i0 q hq.1
    simp only [hcF, Qp]
    rw [max_eq_left (by linarith)]
    ring_nf
  have hcFq0 : ∀ h, cF h q0 = h / q0 := fun h => by
    simp only [hcF, hkPhi i0, sub_self, zero_add]
  have hcFstr : ∀ h, 0 < h → h < k i0 → StrictMonoOn (cF h) (Icc q0 1) := by
    intro h hh hhk
    have hkh : 0 < k i0 - h := by linarith
    obtain ⟨q1, p0, p1, p2, p3, p4⟩ := threshold (hsupp i0) hkh (by linarith [hkm i0])
    have hq1 : q1 ≤ q0 := le_of_not_gt fun c' => by
      have := p3 q0 c'.le
      rw [hkPhi i0] at this; linarith
    intro a ha b hb hab
    have e : ∀ q ∈ Icc q0 1, cF h q = Qp (marg π i0) V (k i0 - h) q := fun q hq =>
      (hcFQ h q hq).resolve_right (not_lt.2 hh.le)
    rw [e a ha, e b hb]
    exact Qp_strict (hsupp i0) hkh p0 p2 p3 p4 ⟨hq1.trans ha.1, ha.2⟩ ⟨hq1.trans hb.1, hb.2⟩ hab
  have hcF1 : ∀ h, cF h 1 = mean (marg π i0) - k i0 + h := fun h => by
    simp only [hcF, Phi_one (hsupp i0), div_one]
  have hcFb : ∀ h, 0 < h → h < k i0 → ∀ q ∈ Ioc q0 1,
      h / q0 < cF h q ∧ cF h q ≤ mean (marg π i0) - k i0 + h := by
    intro h hh hhk q hq
    have hm' := (hcFstr h hh hhk).monotoneOn
    refine ⟨?_, ?_⟩
    · rw [← hcFq0]
      exact hcFstr h hh hhk ⟨le_rfl, hq01⟩ ⟨hq.1.le, hq.2⟩ hq.1
    · rw [← hcF1]
      exact hm' ⟨hq.1.le, hq.2⟩ ⟨hq01, le_rfl⟩ hq.2
  have hcb : ∀ h, 0 < h → h < km → h < k i0 → ∀ᵐ p ∂μ,
      0 ≤ c h p ∧ c h p ≤ max (h / q0) (mean (marg π i0) - k i0 + h) ∧
        (p.1 ∈ A → c h p ≤ h / q0) ∧ (p.1 ∉ A → h / q0 < c h p ∧ c h p ≤ top p.1) := by
    intro h hh hhm hhk
    filter_upwards [haeu, Measure.quasiMeasurePreserving_fst.ae hoff] with p hu ho
    by_cases hA : p.1 ∈ A
    · have e : c h p = cA h p.2 := if_pos hA
      have := hcAb h hh hhm _ hu
      rw [e]
      exact ⟨this.1, this.2.trans (le_max_left _ _), fun _ => this.2, fun c' => absurd hA c'⟩
    · have e : c h p = cF h (cdf0 (p.1 i0)) := if_neg hA
      have := hcFb h hh hhk _ (ho hA).1
      rw [e]
      refine ⟨(div_nonneg hh.le hq0I).trans this.1.le, this.2.trans (le_max_right _ _),
        fun c' => absurd c' hA, fun _ => ⟨this.1, ?_⟩⟩
      have hr := (ho hA).1
      have hr0 : 0 < cdf0 (p.1 i0) := hq0pos.trans hr.1
      refine le_trans ?_ (le_top p.1 i0)
      conv_rhs => rw [← (ho hA).2]
      have h1 := Phi_le_mul_qf (ν := marg π i0) hV hr0.le
      simp only [hcF]
      rw [div_le_iff₀ hr0, mul_comm]
      linarith
  have hci : ∀ h, 0 < h → h < km → h < k i0 → Integrable (c h) μ := by
    intro h hh hhm hhk
    refine Integrable.of_bound (hcm h).aestronglyMeasurable
      (max (h / q0) (mean (marg π i0) - k i0 + h)) ?_
    filter_upwards [hcb h hh hhm hhk] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg hp.1]; exact hp.2.1
  have htopμ : Integrable (fun p : (Fin N → ℝ) × ℝ => top p.1) μ := by
    refine Integrable.of_bound (measurable_top.comp measurable_fst).aestronglyMeasurable V ?_
    filter_upwards [haev] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (top_mem hp).1]; exact (top_mem hp).2
  have hfst : ∀ f : (Fin N → ℝ) → ℝ, ∫ p, f p.1 ∂μ = ∫ v, f v ∂π := by
    intro f
    rw [hμ, integral_fun_fst, probReal_univ, one_smul]
  have hδb : ∀ h, 0 < h → h < km → h < k i0 → δ h ≤ h / q0 * π.real {v | top v < h / q0} := by
    intro h hh hhm hhk
    have hS : MeasurableSet {v : Fin N → ℝ | top v < h / q0} :=
      measurableSet_lt measurable_top measurable_const
    have e : ∫ p, ({v : Fin N → ℝ | top v < h / q0}.indicator (fun _ => h / q0)) p.1 ∂μ
        = h / q0 * π.real {v | top v < h / q0} := by
      rw [hfst, integral_indicator_const _ hS, smul_eq_mul, mul_comm]
    rw [← e]
    have i1 : Integrable (fun p : (Fin N → ℝ) × ℝ =>
        ({v : Fin N → ℝ | top v < h / q0}.indicator (fun _ => h / q0)) p.1) μ :=
      (integrable_const (h / q0)).indicator (measurable_fst hS)
    have i2 : Integrable (fun p => max (c h p - top p.1) 0) μ :=
      ((hci h hh hhm hhk).sub htopμ).pos_part
    refine integral_mono_ae i2 i1 ?_
    filter_upwards [hcb h hh hhm hhk, haev] with p hp hpv
    have h0 : 0 ≤ h / q0 := div_nonneg hh.le hq0I
    have ht0 := (top_mem hpv).1
    by_cases hlt : top p.1 < c h p
    · have hA : p.1 ∈ A := by
        by_contra hA
        exact absurd (hp.2.2.2 hA).2 (not_le.2 hlt)
      have h1 := hp.2.2.1 hA
      rw [indicator_of_mem (show p.1 ∈ {v : Fin N → ℝ | top v < h / q0} from hlt.trans_le h1)]
      exact max_le (by linarith) h0
    · rw [max_eq_right (by linarith [not_lt.1 hlt])]
      exact indicator_nonneg (fun _ _ => h0) _
  -- the price on average
  have hEc : ∀ h, 0 < h → h < km → h < k i0 → ∫ p, c h p ∂μ
      = (∫ v in A, ∫ u, cA h u ∂U ∂π) + (Z + h * L) := by
    intro h hh hhm hhk
    rw [hμ, integral_prod _ (hci h hh hhm hhk), ← integral_add_compl hAm
      (hci h hh hhm hhk).integral_prod_left]
    congr 1
    · refine setIntegral_congr_fun hAm fun v hvA => ?_
      exact integral_congr_ae (ae_of_all _ fun u => if_pos hvA)
    · have e : ∫ v in Aᶜ, ∫ u, c h (v, u) ∂U ∂π = ∫ v in Aᶜ, cF h (cdf0 (v i0)) ∂π := by
        refine setIntegral_congr_fun hAm.compl fun v hvA => ?_
        have : ∫ u, c h (v, u) ∂U = ∫ u, cF h (cdf0 (v i0)) ∂U :=
          integral_congr_ae (ae_of_all _ fun u => if_neg hvA)
        simp only [this, integral_const, probReal_univ, one_smul]
      rw [e, hoffint _ (hcFm h)]
      have e2 : ∫ q in q0..1, cF h q
          = ∫ q in q0..1, ((Phi (marg π i0) V q - k i0) / q + h * q⁻¹) :=
        intervalIntegral.integral_congr fun q _ => by
          simp only [hcF]; rw [← div_eq_mul_inv, ← add_div]
      rw [e2, intervalIntegral.integral_add hQAi (hinv.const_mul _),
        intervalIntegral.integral_const_mul, hintinv, hQA i0]
  have hcAm' : ∀ h, 0 < h → h < km → 0 ≤ ∫ v in A, ∫ u, cA h u ∂U ∂π ∧
      ∫ v in A, ∫ u, cA h u ∂U ∂π ≤ h ^ 2 / km := by
    intro h hh hhm
    have haeU : ∀ᵐ u ∂U, u ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    have h0 : 0 ≤ ∫ u, cA h u ∂U := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [haeU] with u hu using (hcAb h hh hhm u hu).1
    set a := (km - h) / km with ha
    have ha0 : 0 ≤ a := div_nonneg (by linarith) hkm0.le
    have ha1 : a ≤ 1 := (div_le_one hkm0).2 (by linarith)
    have hUa : U.real (Ioi a) = h / km := by
      rw [hUd, measureReal_restrict_apply measurableSet_Ioi,
        show Ioi a ∩ Ioc (0:ℝ) 1 = Ioc a 1 by
          ext u
          simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
          exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ha0.trans_lt h.1, h.2⟩⟩,
        Real.volume_real_Ioc_of_le ha1, ha]
      field_simp
      ring
    have h1 : ∫ u, cA h u ∂U ≤ h / q0 * (h / km) := by
      have i1 : Integrable (cA h) U := by
        refine Integrable.of_bound (hcAm h).aestronglyMeasurable (h / q0) ?_
        filter_upwards [haeU] with u hu
        have := hcAb h hh hhm u hu
        rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
      have i2 : Integrable ((Ioi a).indicator fun _ => h / q0) U :=
        (integrable_const (h / q0)).indicator measurableSet_Ioi
      have := integral_mono_ae i1 i2 (by
        filter_upwards [haeU] with u hu
        by_cases c' : u ≤ a
        · have : cA h u = 0 := if_pos c'
          rw [this]
          exact indicator_nonneg (fun _ _ => div_nonneg hh.le hq0I) _
        · rw [indicator_of_mem (show u ∈ Ioi a from not_le.1 c')]
          exact (hcAb h hh hhm u hu).2)
      rwa [integral_indicator_const _ measurableSet_Ioi, hUa, smul_eq_mul, mul_comm] at this
    rw [setIntegral_const, smul_eq_mul, ← hq0d]
    refine ⟨mul_nonneg hq0I h0, (mul_le_mul_of_nonneg_left h1 hq0I).trans (le_of_eq ?_)⟩
    have := hq0pos.ne'
    field_simp
  -- the surplus of the sets of highest bidders
  set s : ℝ → Finset (Fin N) → ℝ := fun h R =>
    ∫ p, (if T p.1 = R then max (top p.1 - c h p) 0 else 0) ∂μ with hs
  have hpos_int : ∀ h, 0 < h → h < km → h < k i0 →
      Integrable (fun p => max (top p.1 - c h p) 0) μ := fun h hh hhm hhk =>
    (htopμ.sub (hci h hh hhm hhk)).pos_part
  have hsR : ∀ h, 0 < h → h < km → h < k i0 → ∀ (Pr : Finset (Fin N) → Prop) [DecidablePred Pr],
      Integrable (fun p => if Pr (T p.1) then max (top p.1 - c h p) 0 else 0) μ := by
    intro h hh hhm hhk Pr _
    have hS : MeasurableSet {p : (Fin N → ℝ) × ℝ | Pr (T p.1)} := measurable_fst (hTm Pr)
    refine ((hpos_int h hh hhm hhk).indicator hS).congr (ae_of_all _ fun p => ?_)
    simp only [indicator_apply, mem_setOf_eq]
  have hsum_s : ∀ h, 0 < h → h < km → h < k i0 → ∀ W : Finset (Fin N),
      (∑ R, if (R ∩ W).Nonempty then s h R else 0)
        = ∫ p, (if (T p.1 ∩ W).Nonempty then max (top p.1 - c h p) 0 else 0) ∂μ := by
    intro h hh hhm hhk W
    have e : ∀ R : Finset (Fin N), (if (R ∩ W).Nonempty then s h R else 0)
        = ∫ p, (if T p.1 = R then (if (R ∩ W).Nonempty then max (top p.1 - c h p) 0 else 0)
            else 0) ∂μ := by
      intro R
      by_cases c' : (R ∩ W).Nonempty
      · simp only [if_pos c', hs]
      · simp only [if_neg c', ite_self, integral_zero]
    have i1 : ∀ R : Finset (Fin N), Integrable (fun p => if T p.1 = R then
        (if (R ∩ W).Nonempty then max (top p.1 - c h p) 0 else 0) else 0) μ := by
      intro R
      by_cases c' : (R ∩ W).Nonempty
      · simp only [if_pos c']
        exact hsR h hh hhm hhk (fun R' => R' = R)
      · simp only [if_neg c', ite_self]
        exact integrable_zero _ _ _
    rw [Finset.sum_congr rfl fun R _ => e R, ← integral_finsetSum _ fun R _ => i1 R]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    rw [Finset.sum_ite_eq Finset.univ (T p.1), if_pos (Finset.mem_univ _)]
  -- the demand of every group can be met, for small `h`
  have hδh : Tendsto (fun h => δ h / h) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun h : ℝ => π.real {v | top v < h / q0} / q0) (𝓝[>] 0) (𝓝 0) := by
      simpa using htop0.div_const q0
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact div_nonneg (integral_nonneg fun _ => le_max_right _ _) (le_of_lt hh)
    · filter_upwards [hsmall] with h h5
      obtain ⟨hh, hhm, hhk, -, -⟩ := h5
      rw [div_le_iff₀ hh]
      refine (hδb h hh hhm hhk).trans (le_of_eq ?_)
      ring
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hev : ∀ (n a : ℝ), L + 0 < a → ∀ᶠ h in 𝓝[>] (0:ℝ), L + h / km + n * (δ h / h) < a := by
    intro n a ha
    have h1 : Tendsto (fun h => L + h / km + n * (δ h / h)) (𝓝[>] 0) (𝓝 (L + 0 / km + n * 0)) :=
      (tendsto_const_nhds.add (hid.div_const km)).add (hδh.const_mul n)
    rw [zero_div, mul_zero, add_zero, add_zero] at h1
    exact h1.eventually_lt_const (by linarith)
  have hδ0 : Tendsto δ (𝓝[>] 0) (𝓝 0) := by
    have h1 := hδh.mul hid
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact div_mul_cancel₀ _ (ne_of_gt hh)
  have hmul : ∀ h : ℝ, 0 < h → ∀ x a : ℝ, x + h / km + a * (δ h / h) ≤ x + h / km + a * (δ h / h) ∧
      h * (x + h / km + a * (δ h / h)) = h * x + h ^ 2 / km + a * δ h := by
    intro h hh x a
    have := hh.ne'
    refine ⟨le_rfl, ?_⟩
    field_simp
  have hhall : ∀ W : Finset (Fin N), ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∑ i ∈ W, (k i - h * (1 - θ) + δ h) ≤ ∑ R, if (R ∩ W).Nonempty then s h R else 0 := by
    intro W
    rcases W.eq_empty_or_nonempty with rfl | hW
    · filter_upwards with h
      simp
    have hsplit : ∀ (h : ℝ) (B : Finset (Fin N)), ∑ i ∈ B, (k i - h * (1 - θ) + δ h)
        = ∑ i ∈ B, k i - B.card * (h * (1 - θ)) + B.card * δ h := by
      intro h B
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp [Finset.sum_const, nsmul_eq_mul]
    have hlow : ∀ h, 0 < h → h < km → h < k i0 →
        (∫ p, (if (T p.1 ∩ W).Nonempty then top p.1 else 0) ∂μ)
          - (∫ p, (if (T p.1 ∩ W).Nonempty then c h p else 0) ∂μ)
          ≤ ∑ R, if (R ∩ W).Nonempty then s h R else 0 := by
      intro h hh hhm hhk
      rw [hsum_s h hh hhm hhk]
      have hS : MeasurableSet {p : (Fin N → ℝ) × ℝ | (T p.1 ∩ W).Nonempty} :=
        measurable_fst (hTm fun R => (R ∩ W).Nonempty)
      have i1 : Integrable (fun p => if (T p.1 ∩ W).Nonempty then top p.1 else 0) μ :=
        (htopμ.indicator hS).congr (ae_of_all _ fun p => by
          simp only [indicator_apply, mem_setOf_eq])
      have i2 : Integrable (fun p => if (T p.1 ∩ W).Nonempty then c h p else 0) μ :=
        ((hci h hh hhm hhk).indicator hS).congr (ae_of_all _ fun p => by
          simp only [indicator_apply, mem_setOf_eq])
      rw [← integral_sub i1 i2]
      refine integral_mono (i1.sub i2) (hsR h hh hhm hhk fun R => (R ∩ W).Nonempty) fun p => ?_
      show _ - _ ≤ _
      split
      · exact le_max_left _ _
      · rw [sub_zero]
    have htopW : ∫ p, (if (T p.1 ∩ W).Nonempty then top p.1 else 0) ∂μ
        = mN π - ∫ v, (if T v ⊆ Wᶜ then top v else 0) ∂π := by
      rw [hfst fun v => if (T v ∩ W).Nonempty then top v else 0]
      have i1 : ∀ (Pr : Finset (Fin N) → Prop) [DecidablePred Pr],
          Integrable (fun v => if Pr (T v) then top v else 0) π := fun Pr _ =>
        (htopi.indicator (hTm Pr)).congr (ae_of_all _ fun v => by
          simp only [indicator_apply, mem_setOf_eq])
      rw [mN, ← integral_sub htopi (i1 fun R => R ⊆ Wᶜ)]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      have e : (T v ∩ W).Nonempty ↔ ¬ T v ⊆ Wᶜ := by
        rw [Finset.subset_compl_iff_disjoint_right, Finset.not_disjoint_iff_nonempty_inter]
      by_cases c' : T v ⊆ Wᶜ
      · simp [e, c']
      · simp [e, c']
    have hcW : ∀ h, 0 < h → h < km → h < k i0 →
        ∫ p, (if (T p.1 ∩ W).Nonempty then c h p else 0) ∂μ ≤ Z + h * L + h ^ 2 / km := by
      intro h hh hhm hhk
      have hS : MeasurableSet {p : (Fin N → ℝ) × ℝ | (T p.1 ∩ W).Nonempty} :=
        measurable_fst (hTm fun R => (R ∩ W).Nonempty)
      have i2 : Integrable (fun p => if (T p.1 ∩ W).Nonempty then c h p else 0) μ :=
        ((hci h hh hhm hhk).indicator hS).congr (ae_of_all _ fun p => by
          simp only [indicator_apply, mem_setOf_eq])
      have a := integral_mono_ae i2 (hci h hh hhm hhk) (by
        filter_upwards [hcb h hh hhm hhk] with p hp
        split
        · exact le_rfl
        · exact hp.1)
      rw [hEc h hh hhm hhk] at a
      linarith [(hcAm' h hh hhm).2]
    have hr0 : ∀ h, 0 < h → h < km → ∀ i, 0 ≤ k i - h * (1 - θ) + δ h := by
      intro h hh hhm i
      have h1 : h * (1 - θ) ≤ h := mul_le_of_le_one_right hh.le (by linarith)
      have h2 : 0 ≤ δ h := integral_nonneg fun _ => le_max_right _ _
      linarith [hkmle i]
    by_cases hmeet : Wᶜ = ∅ ∨ ∃ j, Dom j ∧ j ∈ W
    · -- the sets of highest values always meet `W`
      have hae : ∀ᵐ v ∂π, (T v ∩ W).Nonempty := by
        rcases hmeet with he | ⟨j, hj, hjW⟩
        · have : W = Finset.univ := by rw [← compl_compl W, he, Finset.compl_empty]
          exact ae_of_all _ fun v => by rw [this, Finset.inter_univ]; exact hAT v
        · filter_upwards [hj, hF1] with v h1 h2
          by_cases hA : v ∈ A
          · obtain ⟨a, ha⟩ := hAT v
            have haj : a = j := by
              by_contra c'
              have := h1 hA a c'
              rw [(Finset.mem_filter.1 ha).2] at this
              exact absurd (le_top v j) (not_le.2 this)
            exact ⟨j, Finset.mem_inter.2 ⟨haj ▸ ha, hjW⟩⟩
          · obtain ⟨a, ha⟩ := hW
            exact ⟨a, Finset.mem_inter.2
              ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h2 hA a⟩, ha⟩⟩
      filter_upwards [hsmall, hev N (N * (1 - θ)) (by rw [add_zero]; exact hθN)] with h h5 h2
      obtain ⟨hh, hhm, hhk, -, -⟩ := h5
      have h3 := mul_le_mul_of_nonneg_left h2.le hh.le
      rw [(hmul h hh L N).2] at h3
      have haeμ : ∀ᵐ p ∂μ, (T p.1 ∩ W).Nonempty := Measure.quasiMeasurePreserving_fst.ae hae
      refine le_trans ?_ (hlow h hh hhm hhk)
      have e1 : ∫ p, (if (T p.1 ∩ W).Nonempty then top p.1 else 0) ∂μ = mN π := by
        have : ∫ p, (if (T p.1 ∩ W).Nonempty then top p.1 else 0) ∂μ = ∫ p, top p.1 ∂μ :=
          integral_congr_ae (by
            filter_upwards [haeμ] with p hp using if_pos hp)
        rw [this, hfst, mN]
      have e2 := hcW h hh hhm hhk
      have a : ∑ i ∈ W, (k i - h * (1 - θ) + δ h)
          ≤ ∑ i : Fin N, (k i - h * (1 - θ) + δ h) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hr0 h hh hhm i
      rw [hsplit h Finset.univ, hsumk, Finset.card_univ, Fintype.card_fin] at a
      rw [e1]
      have : (N:ℝ) * (h * (1 - θ)) = h * (N * (1 - θ)) := by ring
      linarith
    push Not at hmeet
    obtain ⟨hWc, hnd⟩ := hmeet
    by_cases hex : ∃ j, Dom j ∧ Wᶜ = {j}
    · -- everybody except the dominating bidder
      obtain ⟨j, hj, hWj⟩ := hex
      have hWe : W = Finset.univ.erase j := by
        rw [← compl_compl W, hWj, Finset.compl_singleton]
      have hae : ∀ᵐ v ∂π, (T v ∩ W).Nonempty ↔ v ∈ Aᶜ := by
        filter_upwards [hj, hF1] with v h1 h2
        constructor
        · rintro ⟨a, ha⟩ hA
          obtain ⟨haT, haW⟩ := Finset.mem_inter.1 ha
          rw [hWe] at haW
          have := h1 hA a (Finset.mem_erase.1 haW).1
          rw [(Finset.mem_filter.1 haT).2] at this
          exact absurd (le_top v j) (not_le.2 this)
        · intro hA
          obtain ⟨a, ha⟩ := hW
          exact ⟨a, Finset.mem_inter.2
            ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h2 hA a⟩, ha⟩⟩
      have hcard : (W.card : ℝ) = N - 1 := by
        rw [hWe, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub (by omega), Nat.cast_one]
      have hsW : ∑ i ∈ W, k i = (mN π - k j) - Z := by
        rw [hWe, Finset.sum_erase_eq_sub (Finset.mem_univ j), hsumk]; ring
      have hEj : ∫ v in A, top v ∂π = k j := by
        rw [← hkA j]
        refine setIntegral_congr_ae hAm ?_
        filter_upwards [hj] with v h hA
        refine le_antisymm (top_le fun i => ?_) (le_top v j)
        rcases eq_or_ne i j with rfl | hij
        · exact le_rfl
        · exact (h hA i hij).le
      filter_upwards [hsmall, hev (N - 1) ((N - 1) * (1 - θ)) (by
        rw [add_zero]; exact hθd ⟨j, hj⟩)] with h h5 h2
      obtain ⟨hh, hhm, hhk, -, -⟩ := h5
      have h3 := mul_le_mul_of_nonneg_left h2.le hh.le
      rw [(hmul h hh L (N - 1)).2] at h3
      have haeμ : ∀ᵐ p ∂μ, (T p.1 ∩ W).Nonempty ↔ p.1 ∈ Aᶜ :=
        Measure.quasiMeasurePreserving_fst.ae hae
      refine le_trans ?_ (hlow h hh hhm hhk)
      have e1 : ∫ p, (if (T p.1 ∩ W).Nonempty then top p.1 else 0) ∂μ = mN π - k j := by
        have : ∫ p, (if (T p.1 ∩ W).Nonempty then top p.1 else 0) ∂μ
            = ∫ p, (Aᶜ.indicator top) p.1 ∂μ :=
          integral_congr_ae (by
            filter_upwards [haeμ] with p hp
            simp only [indicator_apply, hp])
        rw [this, hfst, integral_indicator hAm.compl, hEoff, hEj]
      have e2 : ∫ p, (if (T p.1 ∩ W).Nonempty then c h p else 0) ∂μ = Z + h * L := by
        have hS : MeasurableSet (Prod.fst ⁻¹' Aᶜ : Set ((Fin N → ℝ) × ℝ)) :=
          measurable_fst hAm.compl
        have : ∫ p, (if (T p.1 ∩ W).Nonempty then c h p else 0) ∂μ
            = ∫ p, (Prod.fst ⁻¹' Aᶜ).indicator (c h) p ∂μ :=
          integral_congr_ae (by
            filter_upwards [haeμ] with p hp
            by_cases c' : p.1 ∈ Aᶜ
            · rw [if_pos (hp.2 c'), indicator_of_mem (show p ∈ Prod.fst ⁻¹' Aᶜ from c')]
            · rw [if_neg (mt hp.1 c'), indicator_of_notMem (show p ∉ Prod.fst ⁻¹' Aᶜ from c')])
        rw [this]
        have i2 := (hci h hh hhm hhk).indicator hS
        rw [hμ] at i2 ⊢
        rw [integral_prod _ i2]
        have : ∀ v, ∫ u, (Prod.fst ⁻¹' Aᶜ).indicator (c h) (v, u) ∂U
            = Aᶜ.indicator (fun v => cF h (cdf0 (v i0))) v := by
          intro v
          beta_reduce
          by_cases hA : v ∈ A
          · have a : v ∉ Aᶜ := fun c' => c' hA
            rw [indicator_of_notMem a]
            exact integral_eq_zero_of_ae (ae_of_all _ fun u =>
              indicator_of_notMem (show (v, u) ∉ Prod.fst ⁻¹' Aᶜ from a) _)
          · rw [indicator_of_mem (show v ∈ Aᶜ from hA)]
            have : ∫ u, (Prod.fst ⁻¹' Aᶜ).indicator (c h) (v, u) ∂U
                = ∫ u, cF h (cdf0 (v i0)) ∂U :=
              integral_congr_ae (ae_of_all _ fun u => by
                beta_reduce
                rw [indicator_of_mem (show (v, u) ∈ Prod.fst ⁻¹' Aᶜ from hA)]
                exact if_neg hA)
            rw [this, integral_const, probReal_univ, one_smul]
        rw [integral_congr_ae (ae_of_all _ this), integral_indicator hAm.compl,
          hoffint _ (hcFm h)]
        have e3 : ∫ q in q0..1, cF h q
            = ∫ q in q0..1, ((Phi (marg π i0) V q - k i0) / q + h * q⁻¹) :=
          intervalIntegral.integral_congr fun q _ => by
            simp only [hcF]; rw [← div_eq_mul_inv, ← add_div]
        rw [e3, intervalIntegral.integral_add hQAi (hinv.const_mul _),
          intervalIntegral.integral_const_mul, hintinv, hQA i0]
      rw [hsplit h W, hsW, hcard, e1, e2]
      have h4 : 0 ≤ h ^ 2 / km := div_nonneg (sq_nonneg _) hkm0.le
      have : (N - 1 : ℝ) * (h * (1 - θ)) = h * ((N - 1) * (1 - θ)) := by ring
      linarith
    · -- a fixed margin
      have hWc' : Wᶜ.Nonempty := hWc
      have hmargin := hstrict Wᶜ hWc' fun j hj hD => hex ⟨j, hD, hj⟩
      set γ := ∑ i ∈ Wᶜ, k i - ∫ v in A, (if T v ⊆ Wᶜ then top v else 0) ∂π with hγ
      have hγ0 : 0 < γ := by rw [hγ]; linarith
      have hWint : ∫ v, (if T v ⊆ Wᶜ then top v else 0) ∂π
          = ∫ v in A, (if T v ⊆ Wᶜ then top v else 0) ∂π := by
        rw [← integral_indicator hAm]
        refine integral_congr_ae ?_
        filter_upwards [hF1] with v h2
        by_cases hA : v ∈ A
        · rw [indicator_of_mem hA]
        · rw [indicator_of_notMem hA, if_neg]
          intro c'
          obtain ⟨a, ha⟩ := hW
          have := c' (Finset.mem_filter.2 ⟨Finset.mem_univ a, h2 hA a⟩)
          exact (Finset.mem_compl.1 this) ha
      have hlim : Tendsto (fun h => h * L + h ^ 2 / km + W.card * δ h) (𝓝[>] 0) (𝓝 0) := by
        have h1 := ((hid.mul_const L).add ((hid.pow 2).div_const km)).add
          (hδ0.const_mul (W.card : ℝ))
        have e : (0:ℝ) * L + 0 ^ 2 / km + W.card * 0 = 0 := by ring
        rwa [e] at h1
      filter_upwards [hsmall, hlim.eventually_lt_const hγ0] with h h5 h2
      obtain ⟨hh, hhm, hhk, -, -⟩ := h5
      refine le_trans ?_ (hlow h hh hhm hhk)
      have e2 := hcW h hh hhm hhk
      have a : ∑ i ∈ W, k i + ∑ i ∈ Wᶜ, k i = mN π - Z := by
        rw [Finset.sum_add_sum_compl, hsumk]
      have h4 : 0 ≤ (W.card : ℝ) * (h * (1 - θ)) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hh.le (by linarith))
      rw [hsplit h W, htopW, hWint]
      linarith
  -- choose `h`
  have hlim2 : Tendsto (fun h => h * L + h ^ 2 / km) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (hid.mul_const L).add ((hid.pow 2).div_const km)
    have e : (0:ℝ) * L + 0 ^ 2 / km = 0 := by ring
    rwa [e] at h1
  obtain ⟨h, ⟨⟨hh, hhm, hhk, hhV, hhm0⟩, hallW⟩, hhη⟩ :=
    ((hsmall.and (eventually_all.2 hhall)).and
      (hlim2.eventually_lt_const (half_pos hη))).exists
  have hδnn : 0 ≤ δ h := integral_nonneg fun _ => le_max_right _ _
  obtain ⟨f, hf0, hf1, hfz, hfr⟩ := hall_split (s h) (fun R => integral_nonneg fun p => by
    show (0:ℝ) ≤ _
    split
    · exact le_max_right _ _
    · exact le_rfl) (fun i => k i - h * (1 - θ) + δ h) hallW
  -- the winners
  set wt : (Fin N → ℝ) × ℝ → Fin N → ℝ := fun p i =>
    if c h p ≤ top p.1 then f (T p.1) i
    else (if i ∈ T p.1 then ((T p.1).card : ℝ)⁻¹ else 0) with hwt
  have hfinT : ∀ g : Finset (Fin N) → ℝ, Measurable fun p : (Fin N → ℝ) × ℝ => g (T p.1) := by
    intro g
    have : (fun p : (Fin N → ℝ) × ℝ => g (T p.1))
        = fun p => ∑ R, if T p.1 = R then g R else 0 := by
      funext p
      rw [Finset.sum_ite_eq Finset.univ (T p.1), if_pos (Finset.mem_univ _)]
    rw [this]
    exact Finset.measurable_sum _ fun R _ => Measurable.ite
      (measurable_fst (hTm fun R' => R' = R)) measurable_const measurable_const
  have htm' : Measurable fun p : (Fin N → ℝ) × ℝ => top p.1 := measurable_top.comp measurable_fst
  have hwm : ∀ i, Measurable fun p => wt p i := fun i =>
    Measurable.ite (measurableSet_le (hcm h) htm') (hfinT fun R => f R i)
      (hfinT fun R => if i ∈ R then (R.card : ℝ)⁻¹ else 0)
  have hwn : ∀ p i, 0 ≤ wt p i := fun p i => by
    simp only [hwt]
    split
    · exact hf0 _ _
    · split
      · positivity
      · exact le_rfl
  have hw1 : ∀ p, ∑ i, wt p i = 1 := fun p => by
    simp only [hwt]
    split
    · exact hf1 _ (hAT p.1)
    · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀]
      exact Nat.cast_ne_zero.2 (Finset.card_pos.2 (hAT p.1)).ne'
  have hwtop : ∀ p i, wt p i ≠ 0 → p.1 i = top p.1 := fun p i hne => by
    have : i ∈ T p.1 := by
      by_contra c'
      refine hne ?_
      simp only [hwt]
      split
      · exact hfz _ _ c'
      · simp [c']
    exact (Finset.mem_filter.1 this).2
  have hwle : ∀ p i, wt p i ≤ 1 := fun p i =>
    (Finset.single_le_sum (fun j _ => hwn p j) (Finset.mem_univ i)).trans (hw1 p).le
  have hbd := hcb h hh hhm hhk
  have hci' := hci h hh hhm hhk
  have hwS : ∀ i, Integrable (fun p => wt p i * (top p.1 - c h p)) μ := by
    intro i
    refine (htopμ.sub hci').bdd_mul (c := 1) (hwm i).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hwn _ _)]; exact hwle _ _
  have hwi : ∀ i, Integrable (fun p => wt p i) μ := by
    intro i
    refine Integrable.of_bound (hwm i).aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hwn _ _)]; exact hwle _ _
  have hshare : ∀ i, k i - h * (1 - θ) ≤ ∫ p, wt p i * (top p.1 - c h p) ∂μ := by
    intro i
    have i1 : ∀ R : Finset (Fin N), Integrable (fun p => f R i *
        (if T p.1 = R then max (top p.1 - c h p) 0 else 0)) μ := fun R =>
      (hsR h hh hhm hhk (fun R' => R' = R)).const_mul _
    have i2 : Integrable (fun p => ∑ R, f R i *
        (if T p.1 = R then max (top p.1 - c h p) 0 else 0)) μ :=
      integrable_finsetSum _ fun R _ => i1 R
    have i3 : Integrable (fun p => max (c h p - top p.1) 0) μ := (hci'.sub htopμ).pos_part
    have a : ∫ p, (∑ R, f R i * (if T p.1 = R then max (top p.1 - c h p) 0 else 0)) ∂μ
        = ∑ R, f R i * s h R := by
      rw [integral_finsetSum _ fun R _ => i1 R]
      exact Finset.sum_congr rfl fun R _ => integral_const_mul _ _
    have b := integral_mono_ae (i2.sub i3) (hwS i) (ae_of_all _ fun p => by
      have e : ∑ R, f R i * (if T p.1 = R then max (top p.1 - c h p) 0 else 0)
          = f (T p.1) i * max (top p.1 - c h p) 0 := by
        simp only [mul_ite, mul_zero]
        rw [Finset.sum_ite_eq Finset.univ (T p.1), if_pos (Finset.mem_univ _)]
      simp only [Pi.sub_apply]
      rw [e]
      simp only [hwt]
      split
      · rename_i hc'
        rw [max_eq_left (sub_nonneg.2 hc'), max_eq_right (sub_nonpos.2 hc'), sub_zero]
      · rename_i hc'
        have hc' := not_le.1 hc'
        rw [max_eq_right (sub_nonpos.2 hc'.le), max_eq_left (sub_nonneg.2 hc'.le), mul_zero,
          zero_sub]
        have h1 : (if i ∈ T p.1 then ((T p.1).card : ℝ)⁻¹ else 0) ≤ 1 := by
          split
          · exact inv_le_one_of_one_le₀ (by
              exact_mod_cast Finset.card_pos.2 (hAT p.1))
          · exact zero_le_one
        have h2 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hc'.le)
        nlinarith)
    have b' : (∫ p, (∑ R, f R i * (if T p.1 = R then max (top p.1 - c h p) 0 else 0)) ∂μ)
        - δ h ≤ ∫ p, wt p i * (top p.1 - c h p) ∂μ := by
      rw [hδ]
      simp only
      rw [← integral_sub i2 i3]
      exact b
    rw [a] at b'
    have := hfr i
    linarith
  -- the price has no atom above zero
  have hatom : ∀ x : ℝ, 0 < x → μ {p | c h p = x} = 0 := by
    intro x hx
    set u0 := (km - h) / (km - x * q0) with hu0
    have h1 : μ (Prod.snd ⁻¹' {u0}) = 0 := by
      rw [hμ, ← univ_prod, Measure.prod_prod, measure_singleton, mul_zero]
    obtain ⟨p0, hp0⟩ : ∃ p0 : ℝ, ∀ q ∈ Icc q0 1, cF h q = x → q = p0 := by
      by_cases hex : ∃ q ∈ Icc q0 1, cF h q = x
      · obtain ⟨p0, hp0, e⟩ := hex
        exact ⟨p0, fun q hq e' => (hcFstr h hh hhk).injOn hq hp0 (e'.trans e.symm)⟩
      · exact ⟨0, fun q hq e => absurd ⟨q, hq, e⟩ hex⟩
    have h2 : μ (Prod.fst ⁻¹' {v : Fin N → ℝ | v i0 = qf (marg π i0) V p0}) = 0 := by
      have a : π {v : Fin N → ℝ | v i0 = qf (marg π i0) V p0} = 0 := by
        have : (marg π i0) {qf (marg π i0) V p0} = 0 := measure_singleton _
        rw [marg, Measure.map_apply (hco i0) (measurableSet_singleton _)] at this
        exact this
      rw [hμ, ← prod_univ, Measure.prod_prod, a, zero_mul]
    have h3 : ∀ᵐ p ∂μ, c h p = x → p.2 = u0 ∨ p.1 i0 = qf (marg π i0) V p0 := by
      filter_upwards [haeu, Measure.quasiMeasurePreserving_fst.ae hoff] with p hu ho e
      by_cases hA : p.1 ∈ A
      · left
        have e' : cA h p.2 = x := by rw [← e]; exact (if_pos hA).symm
        simp only [hcA] at e'
        split at e'
        · exact absurd e' hx.ne
        · rename_i hc'
          have hu0' : p.2 ≠ 0 := hu.1.ne'
          have h4 : (km - h) / p.2 = km - x * q0 := by
            rw [div_eq_iff hq0pos.ne'] at e'
            linarith
          have h5 : km - x * q0 ≠ 0 := by
            rw [← h4]; exact div_ne_zero (by linarith : km - h ≠ 0) hu0'
          rw [hu0, ← h4]
          have : km - h ≠ 0 := by linarith
          field_simp
      · right
        have e' : cF h (cdf0 (p.1 i0)) = x := by rw [← e]; exact (if_neg hA).symm
        have hr := ho hA
        rw [← hp0 _ ⟨hr.1.1.le, hr.1.2⟩ e', hr.2]
    have h4 : ∀ᵐ p ∂μ, ¬ (c h p = x) := by
      filter_upwards [h3, measure_eq_zero_iff_ae_notMem.1 h1,
        measure_eq_zero_iff_ae_notMem.1 h2] with p a b d e
      rcases a e with a | a
      · exact b a
      · exact d a
    have := ae_iff.1 h4
    simpa using this
  set ρ := (μ.map (c h)).restrict (Ioi 0) with hρ
  haveI : NullSingletonClass ρ := ⟨fun x => by
    rw [hρ, Measure.restrict_apply (measurableSet_singleton x)]
    rcases le_or_gt x 0 with hx | hx
    · have : ({x} : Set ℝ) ∩ Ioi 0 = ∅ := by
        rw [Set.singleton_inter_eq_empty]; exact fun c' => absurd c' (not_lt.2 hx)
      rw [this, measure_empty]
    · refine measure_mono_null inter_subset_left ?_
      rw [Measure.map_apply (hcm h) (measurableSet_singleton x)]
      exact hatom x hx⟩
  set C := max (h / q0) (mean (marg π i0) - k i0 + h) with hC
  have hCV : C < V := max_lt hhV hhm0
  have hC0 : 0 ≤ C := (div_nonneg hh.le hq0I).trans (le_max_left _ _)
  have hρs : ∀ᵐ x ∂ρ, x ∈ Icc 0 C := by
    refine ae_restrict_of_ae ((ae_map_iff (hcm h).aemeasurable measurableSet_Icc).2 ?_)
    filter_upwards [hbd] with p hp using ⟨hp.1, hp.2.1⟩
  have hVpos : 0 < V := hC0.trans_lt hCV
  have hhθ : 0 < h * θ := mul_pos hh hθ0
  obtain ⟨d0, hd0, hsm⟩ := small_intervals ρ hC0 hρs (η := h * θ / (4 * V))
    (div_pos hhθ (by linarith))
  obtain ⟨e, he0, he1, he2, he3, he4⟩ : ∃ e, 0 < e ∧ e < d0 ∧ e ≤ h * θ / 4 ∧ e ≤ V - C ∧
      e ≤ η / 2 := by
    set e := min (min (d0 / 2) (h * θ / 4)) (min (V - C) (η / 2)) with he
    have he0 : 0 < e := lt_min (lt_min (half_pos hd0) (by linarith))
      (lt_min (sub_pos.2 hCV) (half_pos hη))
    exact ⟨e, he0, ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hd0),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  -- what a fixed bid earns against the price
  have hDi : ∀ (i : Fin N) (d : ℝ), 0 ≤ d →
      Integrable (fun p => if c h p ≤ d then p.1 i - d else 0) μ := by
    intro i d hd
    refine Integrable.of_bound (Measurable.ite (measurableSet_le (hcm h) measurable_const)
      (((hco i).comp measurable_fst).sub measurable_const)
      measurable_const).aestronglyMeasurable (V + d) ?_
    filter_upwards [haev] with p hp
    rw [Real.norm_eq_abs]
    split
    · exact abs_le.2 ⟨by linarith [(hp i).1], by linarith [(hp i).2]⟩
    · rw [abs_zero]; linarith [(hp i).1, (hp i).2]
  have hD : ∀ (i : Fin N) (d : ℝ), 0 ≤ d → d ≤ V →
      ∫ p, (if c h p ≤ d then p.1 i - d else 0) ∂μ ≤ k i - h := by
    intro i d hd hdV
    have hvi : ∀ (S : Set (Fin N → ℝ)), Integrable (fun v => v i - d) (π.restrict S) :=
      fun S => ((hcint i).sub (integrable_const d)).restrict
    rcases lt_or_ge d (h / q0) with hdh | hdh
    · have hdq : d * q0 < h := (lt_div_iff₀ hq0pos).1 hdh
      have hdq0 : 0 ≤ d * q0 := mul_nonneg hd hq0I
      have hden : 0 < km - d * q0 := by linarith
      set a := (km - h) / (km - d * q0) with ha
      have ha0 : 0 ≤ a := div_nonneg (by linarith) hden.le
      have ha1 : a ≤ 1 := (div_le_one hden).2 (by linarith)
      have e1 : ∫ p, (if c h p ≤ d then p.1 i - d else 0) ∂μ
          = ∫ p, A.indicator (fun v => v i - d) p.1
              * {u | cA h u ≤ d}.indicator (fun _ => (1:ℝ)) p.2 ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hbd] with p hp
        by_cases hA : p.1 ∈ A
        · have e' : c h p = cA h p.2 := if_pos hA
          rw [indicator_of_mem hA, e']
          by_cases hcd' : cA h p.2 ≤ d
          · rw [if_pos hcd', indicator_of_mem (show p.2 ∈ {u | cA h u ≤ d} from hcd'), mul_one]
          · rw [if_neg hcd', indicator_of_notMem (show p.2 ∉ {u | cA h u ≤ d} from hcd'),
              mul_zero]
        · rw [indicator_of_notMem hA, zero_mul, if_neg]
          exact not_le.2 (hdh.trans (hp.2.2.2 hA).1)
      have hset : {u | cA h u ≤ d} ∩ Ioc (0:ℝ) 1 = Ioc 0 a := by
        ext u
        simp only [mem_inter_iff, mem_setOf_eq, mem_Ioc]
        have key : 0 < u → (cA h u ≤ d ↔ u ≤ a) := by
          intro hu
          simp only [hcA]
          split
          · rename_i hc'
            have : (km - h) / km ≤ a :=
              div_le_div_of_nonneg_left (by linarith) hden (by linarith)
            exact ⟨fun _ => hc'.trans this, fun _ => hd⟩
          · rw [div_le_iff₀ hq0pos, ha, le_div_iff₀ hden]
            constructor
            · intro h'
              have : km - d * q0 ≤ (km - h) / u := by linarith
              rw [le_div_iff₀ hu] at this
              linarith
            · intro h'
              have : km - d * q0 ≤ (km - h) / u := by
                rw [le_div_iff₀ hu]; linarith
              linarith
        constructor
        · rintro ⟨h1, h2, -⟩
          exact ⟨h2, (key h2).1 h1⟩
        · rintro ⟨h1, h2⟩
          exact ⟨(key h1).2 h2, h1, h2.trans ha1⟩
      have hSm : MeasurableSet {u | cA h u ≤ d} := measurableSet_le (hcAm h) measurable_const
      have e2 : ∫ u, {u | cA h u ≤ d}.indicator (fun _ => (1:ℝ)) u ∂U = a := by
        rw [integral_indicator_const _ hSm, smul_eq_mul, mul_one, hUd,
          measureReal_restrict_apply hSm, hset, Real.volume_real_Ioc_of_le ha0, sub_zero]
      have e3 : ∫ v, A.indicator (fun v => v i - d) v ∂π = k i - d * q0 := by
        rw [integral_indicator hAm, integral_sub (hcint i).restrict (integrable_const d), hkA,
          setIntegral_const, smul_eq_mul, ← hq0d, mul_comm]
      rw [e1, hμ, integral_prod_mul (A.indicator fun v => v i - d)
        ({u | cA h u ≤ d}.indicator fun _ => (1:ℝ)), e2, e3, ha, ← mul_div_assoc,
        div_le_iff₀ hden]
      have h1 := mul_le_mul_of_nonpos_right hdq.le (sub_nonpos.2 (hkmle i))
      nlinarith only [h1]
    rcases le_or_gt d (cF h 1) with hd1 | hd1
    · have hcont : ContinuousOn (cF h) (Icc q0 1) :=
        (((Phi_cont hV).sub continuous_const).add continuous_const).continuousOn.div
          continuousOn_id fun q hq => (hq0pos.trans_le hq.1).ne'
      obtain ⟨sq, hsq, hsqe⟩ := intermediate_value_Icc hq01 hcont
        (show d ∈ Icc (cF h q0) (cF h 1) from ⟨by rw [hcFq0]; exact hdh, hd1⟩)
      have hsqI : sq ∈ Ioc (0:ℝ) 1 := ⟨hq0pos.trans_le hsq.1, hsq.2⟩
      set y := qf (marg π i) V sq with hy
      have hrank : ∀ᵐ v ∂π, qf (marg π i) V (cdf (marg π i) (v i)) = v i := by
        have h1 := qf_cdf (η := marg π i) (V := V) (hsupp i)
        exact ae_of_ae_map (hco i).aemeasurable h1
      have e1 : ∫ p, (if c h p ≤ d then p.1 i - d else 0) ∂μ
          = ∫ p, {v : Fin N → ℝ | v i ≤ y}.indicator (fun v => v i - d) p.1 ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hbd, Measure.quasiMeasurePreserving_fst.ae hoff,
          Measure.quasiMeasurePreserving_fst.ae hrank,
          Measure.quasiMeasurePreserving_fst.ae hF1] with p hp ho hr h1
        have hiff : c h p ≤ d ↔ p.1 i ≤ y := by
          by_cases hA : p.1 ∈ A
          · refine ⟨fun _ => ?_, fun _ => (hp.2.2.1 hA).trans hdh⟩
            have h2 : cdf (marg π i) (p.1 i) ≤ sq :=
              (monotone_cdf _ ((le_top p.1 i).trans hA)).trans ((hcdft i).le.trans hsq.1)
            rw [← hr]; exact qf_mono hV h2
          · have h2 : p.1 i = p.1 i0 := by rw [h1 hA i, h1 hA i0]
            have h3 : t ≤ p.1 i0 := by rw [h1 hA i0]; exact (not_le.1 hA).le
            have h4 : cdf (marg π i) (p.1 i) = cdf0 (p.1 i0) := by
              rw [h2]; exact hF2 i _ h3
            have hvi : p.1 i ∈ Icc 0 V := by rw [← hr]; exact qf_mem hV _
            have e' : c h p = cF h (cdf0 (p.1 i0)) := if_neg hA
            have hr0 := (ho hA).1
            rw [e', ← hsqe, hy, ← hr, h4]
            have hm1 := hcFstr h hh hhk
            rw [hm1.le_iff_le ⟨hr0.1.le, hr0.2⟩ hsq]
            constructor
            · exact fun h' => qf_mono hV h'
            · intro h'
              have h5 := (qf_le_iff (hsupp i) ⟨hq0pos.trans hr0.1, hr0.2⟩ (qf_mem hV sq)).1 h'
              have h6 : cdf0 (p.1 i0) ≤ cdf (marg π i) (qf (marg π i) V sq) := h5
              rwa [cdf_qf (hsupp i) hsqI] at h6
        by_cases hcd' : c h p ≤ d
        · rw [if_pos hcd', indicator_of_mem (show p.1 ∈ {v : Fin N → ℝ | v i ≤ y} from hiff.1 hcd')]
        · rw [if_neg hcd', indicator_of_notMem
            (show p.1 ∉ {v : Fin N → ℝ | v i ≤ y} from fun c' => hcd' (hiff.2 c'))]
      have hSm : MeasurableSet {v : Fin N → ℝ | v i ≤ y} := (hco i) measurableSet_Iic
      have hcy : cdf (marg π i) y = sq := cdf_qf (hsupp i) hsqI
      have e2 : ∫ v in {v : Fin N → ℝ | v i ≤ y}, v i ∂π = Phi (marg π i) V sq := by
        rw [← trunc_Phi (hsupp i) (qf_mem hV sq) hsqI hcy, marg,
          integral_map (hco i).aemeasurable
            (measurable_id.indicator measurableSet_Iic).aestronglyMeasurable]
        exact (integral_indicator hSm).symm
      rw [e1, hfst, integral_indicator hSm, integral_sub (hcint i).restrict (integrable_const d),
        setIntegral_const, smul_eq_mul, hreal, hcy, e2]
      have h1 := hPhidiff i sq hsq
      have h2 : sq * d = Phi (marg π i0) V sq - k i0 + h := by
        rw [← hsqe]
        simp only [hcF]
        rw [mul_div_cancel₀ _ hsqI.1.ne']
      linarith
    · have e1 : ∫ p, (if c h p ≤ d then p.1 i - d else 0) ∂μ = ∫ p, (p.1 i - d) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hbd, Measure.quasiMeasurePreserving_fst.ae hoff] with p hp ho
        refine if_pos ?_
        by_cases hA : p.1 ∈ A
        · exact (hp.2.2.1 hA).trans hdh
        · have e' : c h p = cF h (cdf0 (p.1 i0)) := if_neg hA
          rw [e']
          exact ((hcFb h hh hhk _ (ho hA).1).2.trans (hcF1 h).ge).trans hd1.le
      rw [e1, hfst fun v => v i - d, integral_sub (hcint i) (integrable_const d), integral_const,
        probReal_univ, one_smul, ← mean_marg, ← Phi_one (hsupp i)]
      have h1 := hPhidiff i 1 ⟨hq01, le_rfl⟩
      rw [hcF1, ← Phi_one (hsupp i0)] at hd1
      linarith
  -- the equilibrium
  have hVm : Measurable (Prod.fst : (Fin N → ℝ) × ℝ → Fin N → ℝ) := measurable_fst
  have hmapμ : μ.map Prod.fst = π := by
    rw [hμ]
    exact (measurePreserving_fst (μ := π) (ν := U)).map_eq
  obtain ⟨σ, hσ, hrev⟩ := mk_bcce (π := π) (μ := μ) (V := V) Prod.fst hVm hmapμ haev (c h) (hcm h)
    he0 (by
      filter_upwards [hbd] with p hp
      exact ⟨hp.1, by linarith [hp.2.1]⟩)
    wt hwm hwn hw1 (ae_of_all _ hwtop) (fun i d hd => by
    have hU' : k i - h * (1 - θ) - e
        ≤ ∫ p, wt p i * (top p.1 - c h p - e) ∂μ := by
      have e1 : ∫ p, wt p i * (top p.1 - c h p - e) ∂μ
          = (∫ p, wt p i * (top p.1 - c h p) ∂μ) - e * ∫ p, wt p i ∂μ := by
        rw [← integral_const_mul, ← integral_sub (hwS i) ((hwi i).const_mul e)]
        exact integral_congr_ae (ae_of_all _ fun p => by simp only; ring)
      have h1 : ∫ p, wt p i ∂μ ≤ 1 := by
        have := integral_mono (hwi i) (integrable_const (1:ℝ)) fun p => hwle p i
        simpa using this
      have h2 := mul_le_of_le_one_right he0.le h1
      have := hshare i
      rw [e1]; linarith
    have hθk : h * (1 - θ) = h - h * θ := by ring
    rcases hd.1.eq_or_lt with hd0 | hd0
    · refine ⟨fun p => if c h p ≤ 0 then p.1 i - 0 else 0, hDi i 0 le_rfl, fun j => ?_, ?_⟩
      · filter_upwards [hbd, haev] with p hp hpv
        rw [← hd0]
        refine (dev_bound0 hN i j p.1 hpv hp.1 he0).trans (le_of_eq ?_)
        rw [sub_zero]
      · refine (hD i 0 le_rfl (by linarith [hd.2])).trans (le_trans ?_ hU')
        linarith
    · set E : Set ((Fin N → ℝ) × ℝ) := {p | 0 < c h p ∧ d - e ≤ c h p ∧ c h p ≤ d} with hE
      have hEm : MeasurableSet E := by
        show MeasurableSet ({p | 0 < c h p} ∩ ({p | d - e ≤ c h p} ∩ {p | c h p ≤ d}))
        refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
        exacts [measurableSet_lt measurable_const (hcm h),
          measurableSet_le measurable_const (hcm h), measurableSet_le (hcm h) measurable_const]
      set Q : Set ((Fin N → ℝ) × ℝ) := {p | c h p = d} with hQ'
      have hQm : MeasurableSet Q := measurableSet_eq_fun (hcm h) measurable_const
      have iE : Integrable (E.indicator fun _ => V) μ := (integrable_const V).indicator hEm
      have iQ : Integrable (Q.indicator fun _ => V) μ := (integrable_const V).indicator hQm
      have j1 : Integrable (fun p => (if c h p ≤ d then p.1 i - d else 0)
          + Q.indicator (fun _ => V) p) μ := (hDi i d hd0.le).add iQ
      have j2 : Integrable (fun p => (if c h p ≤ d then p.1 i - d else 0)
          + Q.indicator (fun _ => V) p + e) μ := j1.add (integrable_const e)
      refine ⟨fun p => (if c h p ≤ d then p.1 i - d else 0) + Q.indicator (fun _ => V) p + e
        + E.indicator (fun _ => V) p, j2.add iE, fun j => ?_, ?_⟩
      · filter_upwards [hbd, haev] with p hp hpv
        refine (dev_bound hN i j p.1 hpv hp.1 he0 hd hd0).trans ?_
        have a : (if c h p < d then p.1 i - d else 0)
            ≤ (if c h p ≤ d then p.1 i - d else 0) + Q.indicator (fun _ => V) p := by
          rcases lt_trichotomy (c h p) d with h' | h' | h'
          · rw [if_pos h', if_pos h'.le,
              indicator_of_notMem (show p ∉ Q from h'.ne), add_zero]
          · rw [if_neg h'.not_lt, if_pos h'.le, indicator_of_mem (show p ∈ Q from h')]
            linarith [(hpv i).1, hd.2]
          · rw [if_neg (not_lt.2 h'.le), if_neg (not_le.2 h'),
              indicator_of_notMem (show p ∉ Q from h'.ne'), add_zero]
        have b : V * (if 0 < c h p ∧ d - e ≤ c h p ∧ c h p ≤ d then (1:ℝ) else 0)
            = E.indicator (fun _ => V) p := by
          by_cases h' : p ∈ E
          · rw [indicator_of_mem h', if_pos (show 0 < c h p ∧ d - e ≤ c h p ∧ c h p ≤ d from h'),
              mul_one]
          · rw [indicator_of_notMem h',
              if_neg (show ¬ (0 < c h p ∧ d - e ≤ c h p ∧ c h p ≤ d) from h'), mul_zero]
        linarith
      · have hQ0 : μ Q = 0 := hatom d hd0
        have q0' : ∫ p, Q.indicator (fun _ => V) p ∂μ = 0 := by
          rw [integral_indicator_const _ hQm, measureReal_def, hQ0, ENNReal.toReal_zero, zero_smul]
        have hEb : ∫ p, E.indicator (fun _ => V) p ∂μ ≤ h * θ / 4 := by
          have hEρ : μ.real E ≤ ρ.real (Icc (d - e) d) := by
            have : μ E ≤ ρ (Icc (d - e) d) := by
              rw [hρ, Measure.restrict_apply measurableSet_Icc, Measure.map_apply (hcm h)
                (measurableSet_Icc.inter measurableSet_Ioi)]
              exact measure_mono fun p hp => ⟨⟨hp.2.1, hp.2.2⟩, hp.1⟩
            refine ENNReal.toReal_mono ?_ this
            exact measure_ne_top _ _
          have h1 := hEρ.trans (hsm e he0 he1 d)
          rw [integral_indicator_const _ hEm, smul_eq_mul]
          refine (mul_le_mul_of_nonneg_right h1 hVpos.le).trans (le_of_eq ?_)
          have := hVpos.ne'
          field_simp
        rw [integral_add j2 iE, integral_add j1 (integrable_const e),
          integral_add (hDi i d hd0.le) iQ, q0', integral_const, probReal_univ, one_smul]
        have := hD i d hd0.le hd.2
        refine le_trans ?_ hU'
        linarith)
  refine ⟨σ, hσ, ?_⟩
  rw [hrev, hEc h hh hhm hhk]
  have := (hcAm' h hh hhm).2
  linarith

/-- **Theorem 3.** The guarantee equals Zhang's bound if and only if there is a level above which
all values coincide and below which the truncated means are `kappa_i`. -/
theorem guarantee_eq_zbound_iff : guarantee V π = zbound V π ↔
    ∃ t : ℝ, (∀ᵐ v ∂π, t < top v → ∀ i j, v i = v j) ∧
      ∀ i, ∫ x, (Iic t).indicator id x ∂marg π i = kap (marg π i) V (zbound V π) := by
  refine ⟨common_above_of_guarantee hN hv, fun ⟨t, h1, h2⟩ => ?_⟩
  have hlow : ∀ r ∈ revenue '' {σ | IsBCCE V π σ}, zbound V π ≤ r := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact zbound_le_revenue hN hv hσ
  have hne : (revenue '' {σ | IsBCCE V π σ}).Nonempty := by
    obtain ⟨σ, hσ, -⟩ := near_bound hN hv h1 h2 one_pos
    exact ⟨_, σ, hσ, rfl⟩
  refine le_antisymm ?_ (le_csInf hne hlow)
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨σ, hσ, hr⟩ := near_bound hN hv h1 h2 hη
  exact (csInf_le ⟨_, hlow⟩ ⟨σ, hσ, rfl⟩).trans hr

/-- A consequence of Theorem 3: if an equilibrium exists and two buyers almost surely have different
values (for instance independent values without atoms), the guarantee is strictly above Zhang's
bound. -/
theorem zbound_lt_guarantee (hne : ∃ σ, IsBCCE V π σ) {a b : Fin N}
    (hd : ∀ᵐ v ∂π, v a ≠ v b) : zbound V π < guarantee V π := by
  have hle : zbound V π ≤ guarantee V π := by
    obtain ⟨σ0, hσ0⟩ := hne
    refine le_csInf ⟨_, σ0, hσ0, rfl⟩ ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact zbound_le_revenue hN hv hσ
  refine lt_of_le_of_ne hle fun h => ?_
  obtain ⟨t, hcom, htr⟩ := common_above_of_guarantee hN hv h.symm
  obtain ⟨hZ0, -, -⟩ := zbound_spec hN hv
  have hsupp := marg_supp hv a
  have hm := mean_pos_atomless hsupp
  have htop : ∀ᵐ v ∂π, v a ∈ Iic t := by
    filter_upwards [hcom, hd] with v h1 h2
    exact (le_top v a).trans (not_lt.1 fun c => h2 (h1 c a b))
  have htop' : ∀ᵐ x ∂marg π a, x ∈ Iic t :=
    (ae_map_iff (measurable_pi_apply a).aemeasurable measurableSet_Iic).2 htop
  have e : ∫ x, (Iic t).indicator id x ∂marg π a = mean (marg π a) :=
    integral_congr_ae (by
      filter_upwards [htop'] with x hx
      rw [indicator_of_mem hx]; rfl)
  have hk : kap (marg π a) V (zbound V π) = mean (marg π a) := (htr a).symm.trans e
  have h1 := kap_eq hsupp hm hZ0.le (by rw [hk]; exact hm)
  rw [hk, Rf_of_mean_le hsupp le_rfl] at h1
  exact hZ0.ne h1

end Suff
end B59

end


section
/-! ## A small reserve price raises the guarantee (Theorem 6)

With a reserve `r`, a bid below `r` cannot win, and no sale takes place if all bids are below `r`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace B59

set_option linter.all false

noncomputable section

section Reserve

variable {N : ℕ} [NeZero N]

/-- Payoff with a reserve price `r`. -/
def payR (r : ℝ) (i : Fin N) (v a : Fin N → ℝ) : ℝ := if r ≤ a i then pay i v a else 0

/-- Bayes coarse correlated equilibrium of the auction with reserve price `r`. -/
structure IsBCCEr (r V : ℝ) (π : Measure (Fin N → ℝ))
    (σ : Measure ((Fin N → ℝ) × (Fin N → ℝ))) : Prop where
  prob : IsProbabilityMeasure σ
  values : σ.map Prod.fst = π
  bids : ∀ᵐ z ∂σ, ∀ i, z.2 i ∈ Icc 0 V
  obey : ∀ i, ∀ d ∈ Icc 0 V,
    ∫ z, payR r i z.1 (Function.update z.2 i d) ∂σ ≤ ∫ z, payR r i z.1 z.2 ∂σ

/-- Expected revenue with reserve price `r`: the highest bid if it reaches `r`, else nothing. -/
def revenueR (r : ℝ) (σ : Measure ((Fin N → ℝ) × (Fin N → ℝ))) : ℝ :=
  ∫ z, (if r ≤ top z.2 then top z.2 else 0) ∂σ

lemma payR_dev (hN : 2 ≤ N) (i : Fin N) (v a : Fin N → ℝ) (d r : ℝ) (hr : r ≤ d)
    (h : others i hN a ≠ d) :
    payR r i v (Function.update a i d) = if others i hN a < d then v i - d else 0 := by
  rw [payR, Function.update_self, if_pos hr, pay_dev hN i v a d h]

lemma payR_eq (r : ℝ) (i : Fin N) (v a : Fin N → ℝ) :
    payR r i v a = if r ≤ top a then pay i v a else 0 := by
  unfold payR
  by_cases h : r ≤ a i
  · rw [if_pos h, if_pos (h.trans (le_top a i))]
  · rw [if_neg h]
    split
    · rename_i h'
      have : a i ≠ top a := fun c => h (c ▸ h')
      simp [pay, share, this]
    · rfl

lemma sum_payR (r : ℝ) (v a : Fin N → ℝ) :
    ∑ i, payR r i v a = if r ≤ top a then (∑ i, share a i * v i) - top a else 0 := by
  simp only [payR_eq]
  split
  · exact sum_pay v a
  · exact Finset.sum_const_zero

variable {V : ℝ} {π : Measure (Fin N → ℝ)} [IsProbabilityMeasure π]

set_option maxHeartbeats 2000000 in
/-- The bound for one reserve price `r = Q(sr)`. -/
lemma reserve_core (hN : 2 ≤ N) (hv : Supported V π) {r : ℝ} (hr : 0 < r)
    {σ} (hσ : IsBCCEr r V π σ) {K : ℝ} (hK : 0 < K) (hroot : mN π - N * K = Ry V π K)
    (hKm : K < mean (avgLaw π)) {q0 : ℝ} (h0 : 0 < q0) (h1 : q0 < 1)
    (heq : Phi (avgLaw π) V q0 = K) (hle : ∀ q ≤ q0, Phi (avgLaw π) V q ≤ K)
    (hgt : ∀ q, q0 < q → K < Phi (avgLaw π) V q)
    {sr : ℝ} (hsr : sr ∈ Ioo q0 1) (hsrQ : Qp (avgLaw π) V K sr = r)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : ∀ q, q0 < q → t ≤ qf (avgLaw π) V q)
    {L lam κ : ℝ} (hLd : L = -Real.log q0) (hlam : lam = L / N / (1 - L / N))
    (hκd : κ = (1 + lam) / N * (Real.log sr - Real.log q0)) :
    (L < N ∧ 0 < lam ∧ 0 ≤ κ ∧ κ ≤ lam ∧ (1 + lam) * r ≤ N * qf (avgLaw π) V sr * κ) ∧
    Ry V π K + κ * K + (1 + lam) * r * (t / qf (avgLaw π) V sr) * π.real {v | top v ≤ 0}
      - ∫ v, max (r * (1 + (lam - κ)) - (lam - κ) * top v) 0 ∂π ≤ revenueR r σ := by
  haveI := hσ.prob
  set ν := avgLaw π with hνd
  have hsupp : ∀ᵐ z ∂ν, z ∈ Icc 0 V := avgLaw_supp hv
  have hV : 0 ≤ V := V_nonneg hsupp
  have hzv : ∀ᵐ z ∂σ, ∀ i, z.1 i ∈ Icc 0 V := by
    have h : ∀ᵐ v ∂σ.map Prod.fst, ∀ i, v i ∈ Icc 0 V := by rw [hσ.values]; exact hv
    exact ae_of_ae_map measurable_fst.aemeasurable h
  set m := mean ν with hmd
  have hRdef : Ry V π K = Rf ν V K := rfl
  set Q := Qp ν V K with hQd
  set R := Rf ν V K with hRd
  have hm0 : 0 < m := hK.trans hKm
  have hNr : (0:ℝ) < N := Nat.cast_pos.2 (by omega)
  have hL0 : 0 ≤ L := hLd ▸ neg_nonneg.2 (Real.log_nonpos h0.le h1.le)
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have hq0I : q0 ∈ Icc (0:ℝ) 1 := ⟨h0.le, h1.le⟩
  have hinv : IntervalIntegrable (fun q : ℝ => q⁻¹) volume q0 1 := inv_int hsupp h0 h1.le
  have hintinv : ∫ q in q0..1, q⁻¹ = L := hLd ▸ int_inv hsupp h0 h1.le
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
  obtain ⟨c, hcd⟩ : ∃ c, c = L / N := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hcd]; exact div_nonneg hL0 hNr.le
  have hc1 : c < 1 := by rw [hcd]; exact (div_lt_one hNr).2 hLN
  rw [← hcd] at hlam
  have hlam0 : 0 ≤ lam := by rw [hlam]; exact div_nonneg hc0 (by linarith)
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
  set μq := volume.restrict (Ioc sr 1) with hμq
  haveI : IsFiniteMeasure μq := ⟨by rw [hμq, Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  set f : ℝ → ℝ → ℝ → ℝ := fun t u q => w q * (if t < Q q then u - Q q else 0) with hfd
  set F : ℝ → ℝ → ℝ := fun t u => ∫ q, f t u q ∂μq with hFd
  have hfm : ∀ {α : Type} [MeasurableSpace α] (t u q : α → ℝ), Measurable t → Measurable u →
      Measurable q → Measurable fun a => f (t a) (u a) (q a) := by
    intro α _ t u q ht hu hq
    refine (hwmeas.comp hq).mul (Measurable.ite ?_ (hu.sub (hQmeas.comp hq)) measurable_const)
    exact measurableSet_lt ht (hQmeas.comp hq)
  set Cf := (1 + lam) / N * q0⁻¹ * (V + V) with hCf
  have hfb : ∀ t u, u ∈ Icc 0 V → ∀ q ∈ Ioc sr 1, |f t u q| ≤ Cf := by
    intro t u hu q hq'
    have hq : q ∈ Ioc q0 1 := ⟨hsr.1.trans hq'.1, hq'.2⟩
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
  have hμqI : ∀ g : ℝ → ℝ, ∫ q, g q ∂μq = ∫ q in sr..1, g q := fun g => by
    rw [intervalIntegral.integral_of_le hsr.2.le]
  have hsr0 : 0 < sr := h0.trans hsr.1
  have hsrI : sr ∈ Icc q0 (1:ℝ) := ⟨hsr.1.le, hsr.2.le⟩
  have hκ0 : 0 ≤ κ := hκd ▸ mul_nonneg (div_nonneg (by linarith) hNr.le)
    (sub_nonneg.2 (Real.log_le_log h0 hsr.1.le))
  have hwmassr : ∫ q in sr..1, w q = lam - κ := by
    have e : (1 + lam) / N * L = lam := by
      rw [div_mul_eq_mul_div, mul_div_assoc, ← hcd, hlc]
    rw [hwd]
    simp only
    rw [intervalIntegral.integral_const_mul, int_inv hsupp hsr0 hsr.2.le]
    linear_combination e - (1 + lam) / N * hLd + hκd
  have hΛ0 : 0 ≤ lam - κ := by
    rw [← hwmassr]
    exact intervalIntegral.integral_nonneg hsr.2.le fun q hq =>
      mul_nonneg (div_nonneg (by linarith) hNr.le) (inv_nonneg.2 (hsr0.le.trans hq.1))
  have hQr : ∀ q ∈ Ioc sr 1, r < Q q := fun q hq => by
    rw [← hsrQ]
    exact hQstr hsrI ⟨hsr.1.le.trans hq.1.le, hq.2⟩ hq.1
  have hw0r : ∀ q ∈ Ioc sr 1, 0 ≤ w q := fun q hq => hw0 q ⟨hsr.1.trans hq.1, hq.2⟩
  -- the deviation inequalities
  set U : Fin N → ℝ := fun i => ∫ z, payR r i z.1 z.2 ∂σ with hUd
  have hstep : ∀ i, ∫ z, F (others i hN z.2) (z.1 i) ∂σ ≤ (lam - κ) * U i := by
    intro i
    set Mi : (Fin N → ℝ) × (Fin N → ℝ) → ℝ := fun z => others i hN z.2 with hMi
    have hMm : Measurable Mi := (measurable_others hN i).comp measurable_snd
    have hatoms : {q | q ∈ Ioc sr 1 ∧ 0 < σ {z | Mi z = Q q}}.Countable := by
      have hc := Measure.countable_meas_level_set_pos (μ := σ) hMm
      refine Set.MapsTo.countable_of_injOn (f := Q) (t := {t | 0 < σ {z | Mi z = t}})
        (fun q hq => hq.2) (fun a ha b hb h => ?_) hc
      exact hQstr.injOn ⟨hsr.1.le.trans ha.1.1.le, ha.1.2⟩ ⟨hsr.1.le.trans hb.1.1.le, hb.1.2⟩ h
    have hae : ∀ᵐ q ∂μq, ∫ z, f (Mi z) (z.1 i) q ∂σ ≤ w q * U i := by
      have hn : ∀ᵐ q ∂μq, q ∉ {q | q ∈ Ioc sr 1 ∧ 0 < σ {z | Mi z = Q q}} :=
        ae_restrict_of_ae (hatoms.ae_notMem volume)
      filter_upwards [hn, ae_restrict_mem measurableSet_Ioc] with q hq hqI
      have h2 : σ {z | Mi z = Q q} = 0 := by
        by_contra h
        exact hq ⟨hqI, pos_iff_ne_zero.2 h⟩
      have h3 : ∀ᵐ z ∂σ, Mi z ≠ Q q := by
        rw [ae_iff]; simpa using h2
      have hd : Q q ∈ Icc 0 V := ⟨hQ0 q (hIocI q ⟨hsr.1.trans hqI.1, hqI.2⟩),
        (hQm q (hIocI q ⟨hsr.1.trans hqI.1, hqI.2⟩)).trans hmV⟩
      have h4 := hσ.obey i (Q q) hd
      have h5 : ∫ z, f (Mi z) (z.1 i) q ∂σ
          = w q * ∫ z, payR r i z.1 (Function.update z.2 i (Q q)) ∂σ := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [h3] with z hz
        rw [payR_dev hN i z.1 z.2 (Q q) r (hQr q hqI).le hz]
      rw [h5]
      exact mul_le_mul_of_nonneg_left h4 (hw0r q hqI)
    have hprod : Integrable (fun p : ℝ × ((Fin N → ℝ) × (Fin N → ℝ)) =>
        f (Mi p.2) (p.2.1 i) p.1) (μq.prod σ) := by
      have hmeas : Measurable fun p : ℝ × ((Fin N → ℝ) × (Fin N → ℝ)) =>
          f (Mi p.2) (p.2.1 i) p.1 :=
        hfm (fun p : ℝ × ((Fin N → ℝ) × (Fin N → ℝ)) => Mi p.2) (fun p => p.2.1 i)
          (fun p => p.1) (hMm.comp measurable_snd)
          ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)) measurable_fst
      refine Integrable.of_bound hmeas.aestronglyMeasurable Cf ?_
      have a1 : ∀ᵐ p ∂μq.prod σ, p.1 ∈ Ioc sr 1 :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
      have a2 : ∀ᵐ p ∂μq.prod σ, ∀ j, p.2.1 j ∈ Icc 0 V :=
        Measure.quasiMeasurePreserving_snd.ae hzv
      filter_upwards [a1, a2] with p hp1 hp2
      exact hfb _ _ (hp2 i) _ hp1
    have hswap := integral_integral_swap (f := fun q z => f (Mi z) (z.1 i) q) hprod
    show ∫ z, ∫ q, f (Mi z) (z.1 i) q ∂μq ∂σ ≤ (lam - κ) * U i
    rw [← hswap]
    have h6 := integral_mono_ae hprod.integral_prod_left
      ((show Integrable w μq from hwint.1.mono_set (Ioc_subset_Ioc_left hsr.1.le)).mul_const (U i)) hae
    rwa [integral_mul_const, hμqI w, hwmassr] at h6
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
    have h2 : -Real.log s ≤ L := (neg_le_neg (Real.log_le_log h0 hs.1)).trans hLd.ge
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
      exact mul_le_mul_of_nonneg_left ((neg_le_neg (Real.log_le_log h0 hs.1)).trans hLd.ge)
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
  set μ0 := volume.restrict (Ioc q0 1) with hμ0
  haveI : IsFiniteMeasure μ0 := ⟨by rw [hμ0, Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hμ0I : ∀ g : ℝ → ℝ, ∫ q, g q ∂μ0 = ∫ q in q0..1, g q := fun g => by
    rw [intervalIntegral.integral_of_le h1.le]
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
    have e2 : ∀ t ∈ Ioc (0:ℝ) 1, h (qf ν V t) = (1 + lam) * (Q t + ∫ q, g t q ∂μ0) := by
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
      have hI : ∫ q in s..1, (qf ν V t - Q q) / q = ∫ q, g t q ∂μ0 := by
        rw [intervalIntegral.integral_of_le hsI.2, hμ0, ← integral_indicator measurableSet_Ioc,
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
    have hgi : Integrable (fun p : ℝ × ℝ => g p.1 p.2) (μt.prod μ0) := by
      refine Integrable.of_bound hgm.aestronglyMeasurable ((V + V) * q0⁻¹) ?_
      have a2 : ∀ᵐ p ∂μt.prod μ0, p.2 ∈ Ioc q0 1 :=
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
    have e3 : ∫ t, ∫ q, g t q ∂μ0 ∂μt = K * L := by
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
        hμ0I, intervalIntegral.integral_const_mul, hintinv]
    have hie : Integrable (fun t => ∫ q, g t q ∂μ0) μt := hgi.integral_prod_left
    have e5 : ∫ t, Q t ∂μt = R := by
      rw [hR0, intervalIntegral.integral_of_le zero_le_one]
    rw [e1, integral_congr_ae (g := fun t => (1 + lam) * (Q t + ∫ q, g t q ∂μ0))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using e2 t ht),
      integral_const_mul, integral_add hQi hie, e3, e5]
  -- the lower envelope above the reserve
  set A1 : ℝ → ℝ := fun y => ⨅ s : Icc sr (1:ℝ), Gs y s with hA1
  haveI : Nonempty (Icc sr (1:ℝ)) := ⟨⟨1, hsr.2.le, le_rfl⟩⟩
  have hsub : ∀ s ∈ Icc sr (1:ℝ), s ∈ Icc q0 (1:ℝ) := fun s hs => ⟨hsr.1.le.trans hs.1, hs.2⟩
  have hbdd1 : ∀ y, BddBelow (range fun s : Icc sr (1:ℝ) => Gs y s) := fun y => by
    refine (hGbdd y).mono ?_
    rintro _ ⟨s, rfl⟩
    exact ⟨⟨s, hsub s s.2⟩, rfl⟩
  have hA1le : ∀ y, ∀ s ∈ Icc sr (1:ℝ), A1 y ≤ Gs y s := fun y s hs => ciInf_le (hbdd1 y) ⟨s, hs⟩
  have hhA : ∀ y, h y ≤ A1 y := fun y => le_ciInf fun s => hhle y s (hsub s s.2)
  have hA1lip : ∀ y y', A1 y ≤ A1 y' + (1 + lam) * L * |y - y'| := by
    intro y y'
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun s => ?_
    have := (hA1le y s s.2).trans (hGlip s (hsub s s.2) y y')
    linarith
  have hA1m : Measurable A1 := by
    have : LipschitzWith ((1 + lam) * L).toNNReal A1 := by
      refine LipschitzWith.of_le_add_mul _ fun y y' => ?_
      rw [Real.coe_toNNReal _ (mul_nonneg (by linarith) hL0), Real.dist_eq]
      exact hA1lip y y'
    exact this.continuous.measurable
  have hA1i : Integrable (fun v : Fin N → ℝ => A1 (avg v)) π := by
    have hb : ∀ y ∈ Icc (0:ℝ) V, |A1 y| ≤ |A1 0| + (1 + lam) * L * V := by
      intro y hy
      have a := hA1lip y 0
      have b := hA1lip 0 y
      rw [sub_zero, abs_of_nonneg hy.1] at a
      rw [zero_sub, abs_neg, abs_of_nonneg hy.1] at b
      have c' := mul_le_mul_of_nonneg_left hy.2 (mul_nonneg (by linarith : (0:ℝ) ≤ 1 + lam) hL0)
      have d1 := le_abs_self (A1 0)
      have d2 := neg_abs_le (A1 0)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    refine Integrable.of_bound (hA1m.comp measurable_avg).aestronglyMeasurable
      (|A1 0| + (1 + lam) * L * V) ?_
    filter_upwards [hv] with v hvv
    rw [Real.norm_eq_abs]; exact hb _ (avg_mem hvv)
  have hQ1 : Q 1 = m - K := by
    rw [hQab 1 h1.le, Phi_one hsupp, div_one]
  have hpoint : ∀ v a : Fin N → ℝ, (∀ i, v i ∈ Icc 0 V) → (∀ i, a i ∈ Icc 0 V) →
      A1 (avg v) - κ * Q 1 - (lam - κ) * top v - max (r * (1 + (lam - κ)) - (lam - κ) * top v) 0
        ≤ (if r ≤ top a then top a else 0) * (1 + (lam - κ)) + (∑ i, F (others i hN a) (v i))
          - (lam - κ) * (if r ≤ top a then ∑ i, share a i * v i else 0) := by
    intro v a hvv ha
    set p := top a with hp
    set y := avg v with hy
    set M := top v with hM
    set Λ := lam - κ with hΛd
    have hp0 : 0 ≤ p := (top_mem ha).1
    have hM0 : 0 ≤ M := (top_mem hvv).1
    have h1I : (1:ℝ) ∈ Icc sr (1:ℝ) := ⟨hsr.2.le, le_rfl⟩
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
    set G : ℝ → ℝ := fun t => t * (1 + Λ) + ∑ i, F t (v i) with hGd
    have hGQ : ∀ s ∈ Icc sr (1:ℝ), G (Q s) = Gs y s - κ * Q s := by
      intro s hs
      have hs0 : 0 < s := hsr0.trans_le hs.1
      have e : ∫ q, w q * (if Q s < Q q then N * (y - Q q) else 0) ∂μq
          = (1 + lam) * ∫ q in s..1, (y - Q q) / q := by
        rw [intervalIntegral.integral_of_le hs.2, ← integral_const_mul, hμq]
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (ae_of_all _ fun q => ?_)
        simp only [Set.indicator_apply, mem_Ioc]
        by_cases hq : sr < q ∧ q ≤ 1
        · have hiff : Q s < Q q ↔ s < q :=
            hQstr.lt_iff_lt (hsub s hs) ⟨hsr.1.le.trans hq.1.le, hq.2⟩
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
      rw [hsumF, e, hGs, hΛd]
      ring
    have hQsr : ∀ s ∈ Icc sr (1:ℝ), Q s ≤ Q 1 := fun s hs =>
      hQstr.monotoneOn (hsub s hs) (hsub 1 h1I) hs.2
    have hGh : ∀ z, r ≤ z → A1 y - κ * Q 1 ≤ G z := by
      intro z hz
      rcases le_or_gt z (Q 1) with htq | htq
      · have hcont : ContinuousOn Q (Icc sr 1) :=
          (Qp_cont hsupp hK h0 heq hle hgt).mono fun u hu => hsr.1.le.trans hu.1
        have hmem : z ∈ Icc (Q sr) (Q 1) := ⟨by rw [hsrQ]; exact hz, htq⟩
        obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hsr.2.le hcont hmem
        have a1 := hA1le y s hs
        have a2 := mul_le_mul_of_nonneg_left (hQsr s hs) hκ0
        rw [hGQ s hs]
        linarith
      · have hz0 : ∑ i, F z (v i) = 0 := by
          rw [hsumF]
          refine integral_eq_zero_of_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
          have : Q q ≤ Q 1 := hQsr q ⟨hq.1.le, hq.2⟩
          simp [not_lt.2 (this.trans htq.le)]
        have h2 : G (Q 1) = Q 1 * (1 + Λ) := by
          have : ∑ i, F (Q 1) (v i) = 0 := by
            rw [hsumF]
            refine integral_eq_zero_of_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
            have : Q q ≤ Q 1 := hQsr q ⟨hq.1.le, hq.2⟩
            simp [not_lt.2 this]
          rw [hGd]
          simp only [this, add_zero]
        have a1 := hA1le y 1 h1I
        have a2 := hGQ 1 h1I
        have a3 := mul_le_mul_of_nonneg_right htq.le (by linarith : (0:ℝ) ≤ 1 + Λ)
        rw [hGd]
        simp only [hz0, add_zero]
        linarith
    by_cases hsale : r ≤ p
    swap
    · rw [if_neg hsale, if_neg hsale, zero_mul, mul_zero, zero_add, sub_zero]
      have hpr := not_le.1 hsale
      have e : ∑ i, F (others i hN a) (v i) = ∑ i, F r (v i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
        have a1 := hQr q hq
        have a2 : others i hN a < Q q := ((others_le_top hN i a).trans_lt hpr).trans a1
        simp only [hfd, if_pos a1, if_pos a2]
      have a1 := hGh r le_rfl
      rw [hGd] at a1
      simp only at a1
      rw [e]
      have a2 := le_max_left (r * (1 + Λ) - Λ * M) 0
      linarith
    rw [if_pos hsale, if_pos hsale]
    set Mb := max M r with hMb
    have hmaxer : ∀ j, a j = p →
        A1 y - κ * Q 1 - Λ * M ≤ p * (1 + Λ) + (∑ i, F (others i hN a) (v i)) - Λ * v j := by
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
      have hvj : v j ≤ M := le_top v j
      have hMMb : M ≤ Mb := le_max_left _ _
      have hvMb : ∀ i, v i ≤ Mb := fun i => (le_top v i).trans hMMb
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
      set p' := min p Mb with hp'
      set c' := min c0 p' with hc'
      have hred : G p' + Iv c' p' ≤ G p + Iv c0 p := by
        rcases le_or_gt p Mb with hpM | hpM
        · have e1 : p' = p := min_eq_left hpM
          have e2 : c' = c0 := by rw [hc', e1]; exact min_eq_left hcp
          rw [e1, e2]
        have e1 : p' = Mb := min_eq_right hpM.le
        rw [e1]
        have hc'Mb : c' = min c0 Mb := by rw [hc', e1]
        set J := ∫ q, w q * (if Mb < Q q ∧ Q q ≤ p then v j - Q q else 0) ∂μq with hJ
        have hJle : J ≤ Iv c0 p - Iv c' Mb := by
          rw [hIv]
          simp only
          rw [← integral_sub (hIint c0 p) (hIint c' Mb), hJ]
          refine integral_mono_ae (hIint Mb p) ((hIint c0 p).sub (hIint c' Mb)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
          show w q * _ ≤ w q * _ - w q * _
          rw [← mul_sub]
          refine mul_le_mul_of_nonneg_left ?_ (hw0r q hq)
          rw [hc'Mb]
          by_cases hQM : Mb < Q q
          · rw [if_neg (show ¬(min c0 Mb < Q q ∧ Q q ≤ Mb) from fun h => absurd h.2 (not_le.2 hQM)),
              sub_zero]
            by_cases hQp : Q q ≤ p
            · rw [if_pos ⟨hQM, hQp⟩]
              by_cases hc : c0 < Q q
              · rw [if_pos ⟨hc, hQp⟩]
              · rw [if_neg (fun h => hc h.1)]
                linarith
            · rw [if_neg (fun h => hQp h.2), if_neg (fun h => hQp h.2)]
          · have hQM' := not_lt.1 hQM
            rw [if_neg (show ¬(Mb < Q q ∧ Q q ≤ p) from fun h => hQM h.1)]
            have hQp : Q q ≤ p := hQM'.trans hpM.le
            have hiff : (min c0 Mb < Q q ∧ Q q ≤ Mb) ↔ (c0 < Q q ∧ Q q ≤ p) := by
              constructor
              · rintro ⟨h2, -⟩
                rcases min_lt_iff.1 h2 with h3 | h3
                · exact ⟨h3, hQp⟩
                · exact absurd h3 hQM
              · rintro ⟨h2, -⟩
                exact ⟨min_lt_of_left_lt h2, hQM'⟩
            simp only [hiff, sub_self, le_refl]
        have hGdiffM : -J ≤ G p - G Mb := by
          have e2 : (∑ i, F Mb (v i)) - (∑ i, F p (v i))
              = ∫ q, w q * (if Mb < Q q ∧ Q q ≤ p then N * (y - Q q) else 0) ∂μq := by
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
            rw [hsumF, hsumF, ← integral_sub (hint Mb) (hint p)]
            refine integral_congr_ae (ae_of_all _ fun q => ?_)
            simp only
            rw [← mul_sub]
            congr 1
            by_cases h2 : p < Q q
            · rw [if_pos (hpM.trans h2), if_pos h2, sub_self,
                if_neg (fun h => absurd h.2 (not_le.2 h2))]
            · rw [if_neg h2, sub_zero]
              simp [not_lt.1 h2]
          have h3 : ∫ q, w q * (if Mb < Q q ∧ Q q ≤ p then N * (y - Q q) else 0) ∂μq ≤ J := by
            have hi1 : Integrable (fun q => w q *
                (if Mb < Q q ∧ Q q ≤ p then N * (y - Q q) else 0)) μq := by
              have e : (fun q => w q * (if Mb < Q q ∧ Q q ≤ p then N * (y - Q q) else 0))
                  = fun q => Set.indicator {q | Q q ≤ p} (fun q => ∑ i, f Mb (v i) q) q := by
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
              exact (integrable_finsetSum _ fun i _ => hfi Mb (v i) (hvv i)).indicator
                (measurableSet_le hQmeas measurable_const)
            refine integral_mono_ae hi1 (hIint Mb p) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
            refine mul_le_mul_of_nonneg_left ?_ (hw0r q hq)
            split
            · rename_i h2
              have hNy : (N:ℝ) * y = (∑ i ∈ Finset.univ.erase j, v i) + v j := by
                rw [Finset.sum_erase_add _ _ (Finset.mem_univ j), hy, avg,
                  mul_div_cancel₀ _ hNr.ne']
              have h4 : ∑ i ∈ Finset.univ.erase j, v i ≤ ((N:ℝ) - 1) * Q q := by
                refine (Finset.sum_le_sum fun i _ => (hvMb i).trans h2.1.le).trans
                  (le_of_eq ?_)
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  Nat.cast_sub (by omega), Nat.cast_one]
              rw [mul_sub, hNy]
              linarith
            · exact le_rfl
          have h5 : 0 ≤ (p - Mb) * (1 + Λ) := mul_nonneg (by linarith) (by linarith)
          rw [hGd]
          simp only
          linarith
        linarith
      have hp'r : r ≤ p' := le_min hsale (le_max_right _ _)
      have hc'p : c' ≤ p' := min_le_right _ _
      have hI' : -(Λ * (M - v j)) ≤ Iv c' p' := by
        have h2 : ∫ q, w q * -(M - v j) ∂μq ≤ Iv c' p' := by
          refine integral_mono_ae ((show Integrable w μq from hwint.1.mono_set
            (Ioc_subset_Ioc_left hsr.1.le)).mul_const _) (hIint c' p') ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
          refine mul_le_mul_of_nonneg_left ?_ (hw0r q hq)
          split
          · rename_i h3
            have a1 := hQr q hq
            have a2 : Q q ≤ max M r := h3.2.trans (min_le_right _ _)
            rcases le_max_iff.1 a2 with a3 | a3
            · linarith
            · exact absurd a3 (not_le.2 a1)
          · linarith
        rw [integral_mul_const, hμqI w, hwmassr] at h2
        rwa [mul_neg] at h2
      have h2 := hGh p' hp'r
      have h3 : G p + Iv c0 p = p * (1 + Λ) + ∑ i, F (others i hN a) (v i) := by
        rw [hsplit, hIdiff c0 p hcp, hGd]
        ring
      linarith
    have h2 : ∑ j, share a j * (A1 y - κ * Q 1 - Λ * M)
        ≤ ∑ j, share a j * (p * (1 + Λ) + (∑ i, F (others i hN a) (v i)) - Λ * v j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : a j = p
      · exact mul_le_mul_of_nonneg_left (hmaxer j hj) (share_nonneg a j)
      · have : share a j = 0 := if_neg hj
        simp [this]
    have e : ∑ j, share a j * (p * (1 + Λ) + (∑ i, F (others i hN a) (v i)) - Λ * v j)
        = p * (1 + Λ) + (∑ i, F (others i hN a) (v i)) - Λ * ∑ i, share a i * v i := by
      rw [Finset.sum_congr rfl fun j _ => show share a j * (p * (1 + Λ)
          + (∑ i, F (others i hN a) (v i)) - Λ * v j)
          = share a j * (p * (1 + Λ) + ∑ i, F (others i hN a) (v i))
            - Λ * (share a j * v j) by ring,
        Finset.sum_sub_distrib, ← Finset.sum_mul, sum_share, one_mul, ← Finset.mul_sum]
    rw [← Finset.sum_mul, sum_share, one_mul, e] at h2
    have a2 := le_max_right (r * (1 + Λ) - Λ * M) 0
    linarith
  -- integrate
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
  have hsF : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) =>
      ∑ i, F (others i hN z.2) (z.1 i)) σ := integrable_finsetSum _ fun i _ => hFi i
  have hsale : MeasurableSet {z : (Fin N → ℝ) × (Fin N → ℝ) | r ≤ top z.2} :=
    measurableSet_le measurable_const (measurable_top.comp measurable_snd)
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
  have hrevi : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) =>
      if r ≤ top z.2 then top z.2 else 0) σ :=
    (htopi.indicator hsale).congr (ae_of_all _ fun z => by
      simp only [indicator_apply, mem_setOf_eq])
  have hsvi : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) =>
      if r ≤ top z.2 then ∑ i, share z.2 i * z.1 i else 0) σ :=
    ((integrable_finsetSum _ fun i _ => hpi i).indicator hsale).congr (ae_of_all _ fun z => by
      simp only [indicator_apply, mem_setOf_eq]
      rfl)
  have hpayi : ∀ i, Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => payR r i z.1 z.2) σ := by
    intro i
    have : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => pay i z.1 z.2) σ := by
      refine Integrable.of_bound (((measurable_share i).comp measurable_snd).mul
        (((measurable_pi_apply i).comp measurable_fst).sub
          ((measurable_pi_apply i).comp measurable_snd))).aestronglyMeasurable (V + V) ?_
      filter_upwards [hzv, hσ.bids] with z hz hz2
      rw [Real.norm_eq_abs, pay, abs_mul, abs_of_nonneg (share_nonneg _ _)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (share_le_one _ _)).trans ?_
      have a := hz i
      have c' := hz2 i
      exact abs_le.2 ⟨by linarith [a.1, c'.2], by linarith [a.2, c'.1]⟩
    refine (this.indicator hsale).congr (ae_of_all _ fun z => ?_)
    simp only [indicator_apply, mem_setOf_eq, payR_eq]
  have hsumU : ∑ i, U i = (∫ z, (if r ≤ top z.2 then ∑ i, share z.2 i * z.1 i else 0) ∂σ)
      - revenueR r σ := by
    rw [hUd]
    simp only
    rw [revenueR, ← integral_finsetSum _ fun i _ => hpayi i, ← integral_sub hsvi hrevi]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [sum_payR]
    split
    · rfl
    · rw [sub_zero]
  have hsumstep : ∫ z, ∑ i, F (others i hN z.2) (z.1 i) ∂σ ≤ (lam - κ) * ∑ i, U i := by
    rw [integral_finsetSum _ fun i _ => hFi i, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hstep i
  have htv := int_top hv
  have hXi : Integrable (fun v : Fin N → ℝ => max (r * (1 + (lam - κ)) - (lam - κ) * top v) 0) π :=
    ((integrable_const _).sub (htv.const_mul _)).pos_part
  set g1 : (Fin N → ℝ) → ℝ := fun v => A1 (avg v) - κ * Q 1 - (lam - κ) * top v
    - max (r * (1 + (lam - κ)) - (lam - κ) * top v) 0 with hg1
  have hg1a : Integrable (fun v : Fin N → ℝ => A1 (avg v) - κ * Q 1) π :=
    hA1i.sub (integrable_const _)
  have hg1b : Integrable (fun v : Fin N → ℝ => A1 (avg v) - κ * Q 1 - (lam - κ) * top v) π :=
    hg1a.sub (htv.const_mul _)
  have hg1i : Integrable g1 π := hg1b.sub hXi
  have e1 : ∫ v, g1 v ∂π = (∫ v, A1 (avg v) ∂π) - κ * Q 1 - (lam - κ) * mN π
      - ∫ v, max (r * (1 + (lam - κ)) - (lam - κ) * top v) 0 ∂π := by
    rw [hg1, integral_sub hg1b hXi, integral_sub hg1a (htv.const_mul _),
      integral_sub hA1i (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_const_mul]
    rfl
  have hfinal : ∫ v, g1 v ∂π ≤ revenueR r σ * (1 + (lam - κ))
      + (∫ z, ∑ i, F (others i hN z.2) (z.1 i) ∂σ)
      - (lam - κ) * ∫ z, (if r ≤ top z.2 then ∑ i, share z.2 i * z.1 i else 0) ∂σ := by
    have e2 : ∫ z, g1 z.1 ∂σ = ∫ v, g1 v ∂π := by
      rw [← hσ.values, integral_map measurable_fst.aemeasurable]
      rw [hσ.values]; exact hg1i.aestronglyMeasurable
    have hg' : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => g1 z.1) σ := by
      have : Integrable g1 (σ.map Prod.fst) := by rw [hσ.values]; exact hg1i
      exact this.comp_measurable measurable_fst
    have a1 : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) =>
        (if r ≤ top z.2 then top z.2 else 0) * (1 + (lam - κ))) σ := hrevi.mul_const _
    have a2 : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) =>
        (if r ≤ top z.2 then top z.2 else 0) * (1 + (lam - κ))
        + ∑ i, F (others i hN z.2) (z.1 i)) σ := a1.add hsF
    have a3 : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) =>
        (if r ≤ top z.2 then top z.2 else 0) * (1 + (lam - κ))
        + (∑ i, F (others i hN z.2) (z.1 i))
        - (lam - κ) * (if r ≤ top z.2 then ∑ i, share z.2 i * z.1 i else 0)) σ :=
      a2.sub (hsvi.const_mul _)
    have b := integral_mono_ae hg' a3 (by
      filter_upwards [hzv, hσ.bids] with z hz hz2
      exact hpoint z.1 z.2 hz hz2)
    rw [e2, integral_sub a2 (hsvi.const_mul _), integral_add a1 hsF, integral_mul_const,
      integral_const_mul] at b
    exact b
  have hrev : ∫ v, g1 v ∂π ≤ revenueR r σ := by
    rw [hsumU] at hsumstep
    nlinarith only [hfinal, hsumstep]
  -- the envelope at average value zero
  have h0I : q0 ∈ Icc q0 (1:ℝ) := ⟨le_rfl, h1.le⟩
  have hxint : ∀ s ∈ Icc q0 (1:ℝ), ∀ u ∈ Icc q0 (1:ℝ), s ≤ u →
      0 ≤ ∫ z in s..u, (qf ν V z - 0) / z := fun s hs u hu hsu =>
    intervalIntegral.integral_nonneg hsu fun z hz => by
      have hz0 : 0 < z := h0.trans_le (hs.1.trans hz.1)
      exact div_nonneg (by rw [sub_zero]; exact (qf_mem hV _).1) hz0.le
  have hA10 : Gs 0 sr ≤ A1 0 := by
    refine le_ciInf fun ⟨s, hs⟩ => ?_
    obtain ⟨e, -⟩ := hGdiff 0 sr hsrI s (hsub s hs) hs.1
    have := mul_nonneg (by linarith : (0:ℝ) ≤ 1 + lam) (hxint sr hsrI s (hsub s hs) hs.1)
    show Gs 0 sr ≤ Gs 0 s
    linarith
  have hlog : ∫ z in q0..sr, z⁻¹ = Real.log sr - Real.log q0 := by
    rw [integral_inv_of_pos h0 hsr0, Real.log_div hsr0.ne' h0.ne']
  have hinvs : IntervalIntegrable (fun z : ℝ => z⁻¹) volume q0 sr := inv_int hsupp h0 hsr.1.le
  have hjump : (1 + lam) * (t * (Real.log sr - Real.log q0)) ≤ A1 0 - h 0 := by
    obtain ⟨e, i⟩ := hGdiff 0 q0 h0I sr hsrI hsr.1.le
    have a1 : t * (Real.log sr - Real.log q0) ≤ ∫ z in q0..sr, (qf ν V z - 0) / z := by
      rw [← hlog, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on_of_le_Ioo hsr.1.le (hinvs.const_mul t) i
        fun z hz => ?_
      have hz0 : 0 < z := h0.trans hz.1
      rw [sub_zero, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (ht z hz.1) (inv_nonneg.2 hz0.le)
    have a2 := mul_le_mul_of_nonneg_left a1 (by linarith : (0:ℝ) ≤ 1 + lam)
    have a3 := hhle 0 q0 h0I
    linarith
  -- `r` against the price increase
  have hrlog : r ≤ qf ν V sr * (Real.log sr - Real.log q0) := by
    obtain ⟨e, i⟩ := Qp_ftc hsupp hK h0 heq hle hgt le_rfl hsr.1.le
    rw [← hQd] at e i
    rw [hsrQ, hQbel q0 le_rfl, sub_zero] at e
    rw [e, ← hlog, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hsr.1.le i (hinvs.const_mul _)
      fun z hz => ?_
    have hz0 : 0 < z := h0.trans hz.1
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hz0.le)
    have a1 : qf ν V z ≤ qf ν V sr := qf_mono hV hz.2.le
    have a2 := hQ0 z ⟨hz0.le, hz.2.le.trans hsr.2.le⟩
    linarith
  have hxsr : 0 < qf ν V sr := by
    have a1 := Phi_le_mul_qf (ν := ν) hV hsr0.le
    have a2 : 0 < Phi ν V sr := hK.trans (hgt sr hsr.1)
    exact pos_of_mul_pos_right (a2.trans_le a1) hsr0.le
  have hlam_pos : 0 < lam := by
    have hLpos : 0 < L := by
      rw [hLd]; exact neg_pos.2 (Real.log_neg h0 h1)
    have : 0 < c := by rw [hcd]; exact div_pos hLpos hNr
    rw [hlam]; exact div_pos this (by linarith)
  have hκr : (1 + lam) * r ≤ N * qf ν V sr * κ := by
    have a1 := mul_le_mul_of_nonneg_left hrlog (by linarith : (0:ℝ) ≤ 1 + lam)
    refine a1.trans (le_of_eq ?_)
    rw [hκd]
    have := hNr.ne'
    field_simp
  refine ⟨⟨hLN, hlam_pos, hκ0, by linarith, hκr⟩, ?_⟩
  -- the value of `E A1(average)`
  have hz0m : MeasurableSet {v : Fin N → ℝ | top v ≤ 0} :=
    measurableSet_le measurable_top measurable_const
  have hEA : (1 + lam) * (R + K * L)
      + (1 + lam) * r * (t / qf ν V sr) * π.real {v | top v ≤ 0} ≤ ∫ v, A1 (avg v) ∂π := by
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
        have c' := mul_le_mul_of_nonneg_left hy.2 (mul_nonneg (by linarith : (0:ℝ) ≤ 1 + lam) hL0)
        have d1 := le_abs_self (h 0)
        have d2 := neg_abs_le (h 0)
        exact abs_le.2 ⟨by linarith, by linarith⟩
      refine Integrable.of_bound (hhm.comp measurable_avg).aestronglyMeasurable
        (|h 0| + (1 + lam) * L * V) ?_
      filter_upwards [hv] with v hvv
      rw [Real.norm_eq_abs]; exact hb _ (avg_mem hvv)
    have e3 : ∫ v, h (avg v) ∂π = (1 + lam) * (R + K * L) := by
      rw [← hEh, hνd]
      unfold avgLaw
      rw [integral_map measurable_avg.aemeasurable hhm.aestronglyMeasurable]
    set δ := A1 0 - h 0 with hδ
    have hi2 : Integrable (fun v => h (avg v) + {v : Fin N → ℝ | top v ≤ 0}.indicator
        (fun _ => δ) v) π := hhi.add ((integrable_const δ).indicator hz0m)
    have b := integral_mono_ae hi2 hA1i (by
      filter_upwards [hv] with v hvv
      by_cases c' : top v ≤ 0
      · have : avg v = 0 := le_antisymm (avg_le_top.trans c') (avg_mem hvv).1
        rw [indicator_of_mem (show v ∈ {v : Fin N → ℝ | top v ≤ 0} from c'), this, hδ]
        linarith
      · rw [indicator_of_notMem (show v ∉ {v : Fin N → ℝ | top v ≤ 0} from c'), add_zero]
        exact hhA _)
    rw [integral_add hhi ((integrable_const δ).indicator hz0m), e3,
      integral_indicator_const _ hz0m, smul_eq_mul, mul_comm (π.real _)] at b
    have a1 : (1 + lam) * r * (t / qf ν V sr) ≤ δ := by
      refine le_trans ?_ hjump
      have a2 : r * (t / qf ν V sr) ≤ t * (Real.log sr - Real.log q0) := by
        rw [← mul_div_assoc, div_le_iff₀ hxsr]
        have := mul_le_mul_of_nonneg_right hrlog ht0
        linarith
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left a2 (by linarith)
    have a3 := mul_le_mul_of_nonneg_right a1 (measureReal_nonneg (μ := π)
      (s := {v : Fin N → ℝ | top v ≤ 0}))
    linarith
  rw [e1] at hrev
  have hQ1le : Q 1 ≤ mN π - K := by
    rw [hQ1]
    have := mean_le_mN hv
    rw [← hνd, ← hmd] at this
    linarith
  have hfin : (1 + lam) * (R + K * L) - lam * mN π = R := by
    have e : mN π = R + N * K := by
      rw [hRdef] at hroot; linarith
    have hLc : L = c * N := by rw [hcd, div_mul_cancel₀ _ hNr.ne']
    rw [e, hLc]
    linear_combination (K * N) * hlc
  have a4 := mul_le_mul_of_nonneg_left hQ1le hκ0
  rw [hRdef]
  linear_combination hrev + hEA + a4 + hfin.ge

/-- **Theorem 6.** If `R(K) > 0` (that is, `K` lies below the mean of the average value), then for
every prior and every equilibrium with a small reserve `r`, revenue is at least
`R(K) + (1 + Λ) K r / (N t) - ε r`, where `Λ = (L/N) / (1 - L/N)`, `L = -log q0` and `t` is the
limit of the quantile function of the average value from the right at `q0`. -/
theorem reserve_bound (hN : 2 ≤ N) (hv : Supported V π) {K : ℝ} (hK : 0 < K)
    (hroot : mN π - N * K = Ry V π K) (hKm : K < mean (avgLaw π)) :
    ∃ q0, 0 < q0 ∧ q0 < 1 ∧ Phi (avgLaw π) V q0 = K ∧ (∀ q, q0 < q → K < Phi (avgLaw π) V q) ∧
      -Real.log q0 < N ∧ 0 < sInf (qf (avgLaw π) V '' Ioi q0) ∧ ∀ ε > 0, ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∀ σ, IsBCCEr r V π σ →
        Ry V π K + (1 + -Real.log q0 / N / (1 - -Real.log q0 / N)) * K * r
          / (N * sInf (qf (avgLaw π) V '' Ioi q0)) - ε * r ≤ revenueR r σ := by
  set ν := avgLaw π with hνd
  have hsupp : ∀ᵐ z ∂ν, z ∈ Icc 0 V := avgLaw_supp hv
  have hV : 0 ≤ V := V_nonneg hsupp
  have hNr : (0:ℝ) < N := Nat.cast_pos.2 (by omega)
  obtain ⟨q0, h0, h1, heq, hle, hgt⟩ := threshold hsupp hK hKm
  set Q := Qp ν V K with hQd
  set x := qf ν V with hxd
  set t := sInf (x '' Ioi q0) with htd
  set L := -Real.log q0 with hLd
  set lam := L / N / (1 - L / N) with hlam
  have hbdd : BddBelow (x '' Ioi q0) := ⟨0, by
    rintro _ ⟨q, -, rfl⟩; exact (qf_mem hV q).1⟩
  have ht : ∀ q, q0 < q → t ≤ x q := fun q hq => csInf_le hbdd ⟨q, hq, rfl⟩
  have hKt : K ≤ t := by
    refine le_csInf ⟨_, 1, h1, rfl⟩ ?_
    rintro _ ⟨q, hq, rfl⟩
    have key : ∀ s, q0 < s → s ≤ 1 → K ≤ x s := fun s hs hs1 => by
      have hs0 : 0 < s := h0.trans hs
      have a1 := Phi_le_mul_qf (ν := ν) hV hs0.le
      have a2 := (hgt s hs).le.trans a1
      exact a2.trans (mul_le_of_le_one_left (qf_mem hV s).1 hs1)
    rcases le_or_gt q 1 with h | h
    · exact key q hq h
    · exact (key 1 h1 le_rfl).trans (qf_mono hV h.le)
  have ht0 : 0 < t := hK.trans_le hKt
  have hQ1pos : 0 < Q 1 := by
    rw [hQd, Qp_above hsupp hK h0 heq hle hgt h1.le, Phi_one hsupp, div_one]
    linarith
  have hQstr : StrictMonoOn Q (Icc q0 1) := Qp_strict hsupp hK h0 heq hle hgt
  have h1I : (1:ℝ) ∈ Icc q0 (1:ℝ) := ⟨h1.le, le_rfl⟩
  have hQq0 : Q q0 = 0 := Qp_below hsupp hK h0 heq hle hgt le_rfl
  -- the reserve quantile
  classical
  set S : ℝ → ℝ := fun r => if h : ∃ s, s ∈ Ioo q0 1 ∧ Q s = r then h.choose else 1 with hSd
  have hS : ∀ r, 0 < r → r < Q 1 → S r ∈ Ioo q0 1 ∧ Q (S r) = r := by
    intro r hr hr1
    have hex : ∃ s, s ∈ Ioo q0 1 ∧ Q s = r := by
      have hcont : ContinuousOn Q (Icc q0 1) :=
        (Qp_cont hsupp hK h0 heq hle hgt).mono fun u hu => hu.1
      obtain ⟨s, hs, e⟩ := intermediate_value_Icc h1.le hcont
        (show r ∈ Icc (Q q0) (Q 1) from ⟨by rw [hQq0]; exact hr.le, hr1.le⟩)
      refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, e⟩
      · rintro rfl; rw [hQq0] at e; exact hr.ne e
      · rintro rfl; exact hr1.ne' e
    rw [hSd]
    simp only [dif_pos hex]
    exact hex.choose_spec
  have hsm : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r < Q 1 := by
    have h2 : ∀ᶠ r in 𝓝[>] (0:ℝ), r < Q 1 := nhdsWithin_le_nhds (Iio_mem_nhds hQ1pos)
    filter_upwards [h2, self_mem_nhdsWithin] with r a b using ⟨b, a⟩
  have hSlim : Tendsto S (𝓝[>] 0) (𝓝[>] q0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩, ?_⟩
    · filter_upwards [hsm] with r ⟨hr, hr1⟩ using ha.trans (hS r hr hr1).1.1
    · set a' := min a 1 with ha'
      have ha1 : q0 < a' := lt_min ha h1
      have haI : a' ∈ Icc q0 (1:ℝ) := ⟨ha1.le, min_le_right _ _⟩
      have hQa : 0 < Q a' := by
        rw [← hQq0]; exact hQstr ⟨le_rfl, h1.le⟩ haI ha1
      have h2 : ∀ᶠ r in 𝓝[>] (0:ℝ), r < Q a' := nhdsWithin_le_nhds (Iio_mem_nhds hQa)
      filter_upwards [hsm, h2] with r ⟨hr, hr1⟩ hra
      have h3 := hS r hr hr1
      have h4 : S r < a' := (hQstr.lt_iff_lt ⟨h3.1.1.le, h3.1.2.le⟩ haI).1 (by rw [h3.2]; exact hra)
      exact h4.trans_le (min_le_left _ _)
    · filter_upwards [hsm] with r ⟨hr, hr1⟩ using (hS r hr hr1).1.1
  have hxlim : Tendsto (fun r => x (S r)) (𝓝[>] 0) (𝓝 t) :=
    ((qf_mono hV).tendsto_nhdsGT q0).comp hSlim
  set κ : ℝ → ℝ := fun r => (1 + lam) / N * (Real.log (S r) - Real.log q0) with hκd
  have hκlim : Tendsto κ (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto S (𝓝[>] 0) (𝓝 q0) := hSlim.mono_right nhdsWithin_le_nhds
    have h3 := ((h2.log h0.ne').sub_const (Real.log q0)).const_mul ((1 + lam) / N)
    rwa [sub_self, mul_zero] at h3
  have core : ∀ r, 0 < r → r < Q 1 → ∀ σ, IsBCCEr r V π σ →
      (L < N ∧ 0 < lam ∧ 0 ≤ κ r ∧ κ r ≤ lam ∧ (1 + lam) * r ≤ N * x (S r) * κ r) ∧
      Ry V π K + κ r * K + (1 + lam) * r * (t / x (S r)) * π.real {v | top v ≤ 0}
        - ∫ v, max (r * (1 + (lam - κ r)) - (lam - κ r) * top v) 0 ∂π ≤ revenueR r σ :=
    fun r hr hr1 σ hσ => reserve_core hN hv hr hσ hK hroot hKm h0 h1 heq hle hgt
      (hS r hr hr1).1 (hS r hr hr1).2 ht0.le ht hLd hlam rfl
  -- `L < N`
  have hLN : L < N := by
    have h2 : ∀ q ∈ Ioc q0 1, Q q ≤ mean ν - K * q⁻¹ := by
      intro q hq
      have hq0' : 0 < q := h0.trans hq.1
      rw [hQd, Qp_above hsupp hK h0 heq hle hgt hq.1.le, sub_div, div_eq_mul_inv K]
      have h5 := Phi_le_mul_mean hsupp (⟨hq0'.le, hq.2⟩ : q ∈ Icc (0:ℝ) 1)
      have h6 : Phi ν V q / q ≤ mean ν := by rw [div_le_iff₀ hq0', mul_comm]; exact h5
      linarith
    have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
    have h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
    have hq0I : q0 ∈ Icc (0:ℝ) 1 := ⟨h0.le, h1.le⟩
    have hinv : IntervalIntegrable (fun q : ℝ => q⁻¹) volume q0 1 := inv_int hsupp h0 h1.le
    have h3 : Rf ν V K = ∫ q in q0..1, Q q := by
      have hz : ∫ q in (0:ℝ)..q0, Q q = 0 := by
        have : ∀ q ∈ uIcc (0:ℝ) q0, Q q = 0 := fun q hq => by
          rw [Set.uIcc_of_le h0.le] at hq
          exact Qp_below hsupp hK h0 heq hle hgt hq.2
        rw [intervalIntegral.integral_congr this, intervalIntegral.integral_zero]
      show ∫ q in (0:ℝ)..1, Q q = _
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (Qp_int hsupp hK.le h01 hq0I) (Qp_int hsupp hK.le hq0I h11), ← hQd, hz, zero_add]
    have h4 : Rf ν V K ≤ (1 - q0) * mean ν - K * L := by
      have h4 := intervalIntegral.integral_mono_on_of_le_Ioo h1.le (Qp_int hsupp hK.le hq0I h11)
        ((intervalIntegrable_const (c := mean ν)).sub (hinv.const_mul K))
        fun q hq => h2 q ⟨hq.1, hq.2.le⟩
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hinv.const_mul K),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        int_inv hsupp h0 h1.le, smul_eq_mul, ← hQd, ← h3, ← hLd] at h4
      exact h4
    have h5 := mean_le_mN hv
    rw [← hνd] at h5
    have h6 : mN π - N * K = Rf ν V K := hroot
    have h7 : q0 * mean ν + K * L ≤ K * N := by nlinarith
    have h8 := mul_pos h0 (hK.trans hKm)
    exact lt_of_mul_lt_mul_left (by linarith) hK.le
  have hlam_pos : 0 < lam := by
    have hLpos : 0 < L := by rw [hLd]; exact neg_pos.2 (Real.log_neg h0 h1)
    have a : L / N < 1 := (div_lt_one hNr).2 hLN
    exact div_pos (div_pos hLpos hNr) (by linarith)
  refine ⟨q0, h0, h1, heq, hgt, hLN, ht0, fun ε hε => ?_⟩
  set P0 := π.real {v | top v ≤ 0} with hP0
  set cc := (1 + lam) / (lam / 2) with hcc
  have hcc0 : 0 < cc := div_pos (by linarith) (by linarith)
  set P : ℝ → ℝ := fun r => π.real {v | top v ≤ cc * r} with hPd
  have hPlim : Tendsto P (𝓝[>] 0) (𝓝 P0) := by
    haveI : IsProbabilityMeasure (π.map top) :=
      ⟨by rw [Measure.map_apply measurable_top MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have e : ∀ z, cdf (π.map top) z = π.real {v : Fin N → ℝ | top v ≤ z} := fun z => by
      rw [cdf_eq_real, map_measureReal_apply measurable_top measurableSet_Iic]
      rfl
    have h2 : Tendsto (fun r : ℝ => cc * r) (𝓝[>] 0) (𝓝[Ici 0] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun r : ℝ => cc * r) (𝓝 0) (𝓝 (cc * 0)) :=
          tendsto_id.const_mul cc
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr using
          mul_nonneg hcc0.le (le_of_lt hr)
    have h3 := ((cdf (π.map top)).right_continuous 0).tendsto.comp h2
    rw [e] at h3
    exact h3.congr fun r => e _
  have hElim : Tendsto (fun r => K / (N * x (S r)) + t / x (S r) * P0 - P r) (𝓝[>] 0)
      (𝓝 (K / (N * t))) := by
    have a1 : Tendsto (fun r => K / (N * x (S r))) (𝓝[>] 0) (𝓝 (K / (N * t))) :=
      tendsto_const_nhds.div (hxlim.const_mul (N:ℝ)) (mul_pos hNr ht0).ne'
    have a2 : Tendsto (fun r => t / x (S r) * P0) (𝓝[>] 0) (𝓝 (t / t * P0)) :=
      (tendsto_const_nhds.div hxlim ht0.ne').mul_const P0
    rw [div_self ht0.ne', one_mul] at a2
    have a3 := (a1.add a2).sub hPlim
    rwa [add_sub_cancel_right] at a3
  have hev := hElim.eventually_const_lt
    (show K / (N * t) - ε / (1 + lam) < K / (N * t) by
      have : 0 < ε / (1 + lam) := div_pos hε (by linarith)
      linarith)
  have hκev := hκlim.eventually_lt_const (show (0:ℝ) < lam / 2 by linarith)
  filter_upwards [hsm, hev, hκev] with r ⟨hr, hr1⟩ hE hκs σ hσ
  obtain ⟨⟨-, -, hκ0, hκle, hκr⟩, hb⟩ := core r hr hr1 σ hσ
  have hxS : 0 < x (S r) := ht0.trans_le (ht _ (hS r hr hr1).1.1)
  have hκK : (1 + lam) * r * (K / (N * x (S r))) ≤ κ r * K := by
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos hNr hxS)]
    have := mul_le_mul_of_nonneg_right hκr hK.le
    linarith
  have hX : ∫ v, max (r * (1 + (lam - κ r)) - (lam - κ r) * top v) 0 ∂π
      ≤ (1 + lam) * r * P r := by
    have hm : MeasurableSet {v : Fin N → ℝ | top v ≤ cc * r} :=
      measurableSet_le measurable_top measurable_const
    have i1 : Integrable (fun v : Fin N → ℝ =>
        max (r * (1 + (lam - κ r)) - (lam - κ r) * top v) 0) π :=
      ((integrable_const _).sub ((int_top hv).const_mul _)).pos_part
    have a := integral_mono_ae i1 ((integrable_const ((1 + lam) * r)).indicator hm) (by
      filter_upwards [hv] with v hvv
      have hM := (top_mem hvv).1
      have hΛ : lam / 2 ≤ lam - κ r := by linarith
      have hr' : r * (1 + (lam - κ r)) ≤ (1 + lam) * r := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (by linarith) hr.le
      by_cases c' : top v ≤ cc * r
      · rw [indicator_of_mem (show v ∈ {v : Fin N → ℝ | top v ≤ cc * r} from c')]
        have : 0 ≤ (lam - κ r) * top v := mul_nonneg (by linarith) hM
        exact max_le (by linarith) (mul_nonneg (by linarith) hr.le)
      · rw [indicator_of_notMem (show v ∉ {v : Fin N → ℝ | top v ≤ cc * r} from c')]
        refine max_le ?_ le_rfl
        have h2 : (1 + lam) * r ≤ lam / 2 * top v := by
          have h3 := mul_le_mul_of_nonneg_left (not_le.1 c').le
            (show (0:ℝ) ≤ lam / 2 by linarith)
          refine le_trans (le_of_eq ?_) h3
          rw [hcc]
          field_simp
        have h4 := mul_le_mul_of_nonneg_right hΛ hM
        linarith)
    rw [integral_indicator_const _ hm, smul_eq_mul] at a
    exact a.trans_eq (mul_comm _ _)
  have h5 := mul_le_mul_of_nonneg_left hE.le
    (show 0 ≤ (1 + lam) * r from mul_nonneg (by linarith) hr.le)
  have e1 : (1 + lam) * r * (K / (N * t) - ε / (1 + lam))
      = (1 + lam) * K * r / (N * t) - ε * r := by
    have : 1 + lam ≠ 0 := by linarith
    have := ht0.ne'
    have := hNr.ne'
    field_simp
  rw [e1] at h5
  linarith

/-- Under the conditions of Theorem 6 a small reserve strictly beats `R(K)`, the guarantee without
a reserve when the prior is symmetric enough. -/
theorem reserve_strict (hN : 2 ≤ N) (hv : Supported V π) {K : ℝ} (hK : 0 < K)
    (hroot : mN π - N * K = Ry V π K) (hKm : K < mean (avgLaw π)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ σ, IsBCCEr r V π σ → Ry V π K < revenueR r σ := by
  obtain ⟨q0, h0, h1, -, -, hLN, ht0, h⟩ := reserve_bound hN hv hK hroot hKm
  have hNr : (0:ℝ) < N := Nat.cast_pos.2 (by omega)
  set t := sInf (qf (avgLaw π) V '' Ioi q0)
  set lam := -Real.log q0 / N / (1 - -Real.log q0 / N) with hlam
  have hlam0 : 0 ≤ lam := by
    have a : -Real.log q0 / N < 1 := (div_lt_one hNr).2 hLN
    exact div_nonneg (div_nonneg (neg_nonneg.2 (Real.log_nonpos h0.le h1.le)) hNr.le)
      (by linarith)
  set a := (1 + lam) * K / (N * t) with ha
  have ha0 : 0 < a := div_pos (mul_pos (by linarith) hK) (mul_pos hNr ht0)
  filter_upwards [h (a / 2) (half_pos ha0), self_mem_nhdsWithin] with r hr hr0 σ hσ
  have h2 := hr σ hσ
  have e : (1 + lam) * K * r / (N * t) = a * r := by rw [ha]; ring
  rw [e] at h2
  have := mul_pos ha0 (show (0:ℝ) < r from hr0)
  linarith

/-- The case `R(K) = 0`: as soon as one buyer has a positive mean value, revenue with a small
reserve `r` is at least a fixed multiple of `r`. -/
theorem reserve_pos (hN : 2 ≤ N) (hv : Supported V π) (i : Fin N) (hi : 0 < ∫ v, v i ∂π) :
    ∃ a > 0, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ σ, IsBCCEr r V π σ → a * r ≤ revenueR r σ := by
  set mi := ∫ v, v i ∂π with hmi
  have hint : Integrable (fun v : Fin N → ℝ => v i) π := by
    refine Integrable.of_bound (measurable_pi_apply i).aestronglyMeasurable V ?_
    filter_upwards [hv] with v h
    rw [Real.norm_eq_abs, abs_of_nonneg (h i).1]; exact (h i).2
  have hmiV : mi ≤ V := by
    have := integral_mono_ae hint (integrable_const V) (by
      filter_upwards [hv] with v h using (h i).2)
    simpa using this
  have hVpos : 0 < V := hi.trans_le hmiV
  refine ⟨mi / (8 * V), div_pos hi (by linarith), ?_⟩
  have h2 : ∀ᶠ r in 𝓝[>] (0:ℝ), r < mi / 2 := nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hi))
  filter_upwards [h2, self_mem_nhdsWithin] with r hr2 hr0 σ hσ
  have hr : (0:ℝ) < r := hr0
  haveI := hσ.prob
  have hzv : ∀ᵐ z ∂σ, ∀ i, z.1 i ∈ Icc 0 V := by
    have h : ∀ᵐ v ∂σ.map Prod.fst, ∀ i, v i ∈ Icc 0 V := by rw [hσ.values]; exact hv
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hom : Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) => others i hN z.2 :=
    (measurable_others hN i).comp measurable_snd
  obtain ⟨d, hdI, hdA⟩ : ∃ d ∈ Ioo (mi / 2) (3 * mi / 4),
      σ {z | others i hN z.2 = d} = 0 := by
    have hc := Measure.countable_meas_level_set_pos (μ := σ) hom
    by_contra hcon
    push Not at hcon
    have : Ioo (mi / 2) (3 * mi / 4) ⊆ {t | 0 < σ {z | others i hN z.2 = t}} :=
      fun d hd => pos_iff_ne_zero.2 (hcon d hd)
    have h3 := (hc.mono this).le_aleph0
    rw [Cardinal.mk_Ioo_real (by linarith)] at h3
    exact absurd h3 (not_le.2 Cardinal.aleph0_lt_continuum)
  have hd0 : 0 < d := (half_pos hi).trans hdI.1
  have hdV : d ∈ Icc 0 V := ⟨hd0.le, by linarith [hdI.2]⟩
  have hrd : r ≤ d := by linarith [hdI.1]
  set E : Set ((Fin N → ℝ) × (Fin N → ℝ)) := {z | r ≤ top z.2} with hE
  have hEm : MeasurableSet E := measurableSet_le measurable_const (measurable_top.comp measurable_snd)
  have iE : Integrable (E.indicator fun _ => V) σ := (integrable_const V).indicator hEm
  have hzi : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => z.1 i) σ := by
    refine Integrable.of_bound ((measurable_pi_apply i).comp measurable_fst).aestronglyMeasurable
      V ?_
    filter_upwards [hzv] with z h
    rw [Real.norm_eq_abs, abs_of_nonneg (h i).1]; exact (h i).2
  have e1 : ∫ z, z.1 i ∂σ = mi := by
    have b := integral_map (μ := σ) (φ := Prod.fst) measurable_fst.aemeasurable
      (measurable_pi_apply (X := fun _ : Fin N => ℝ) i).aestronglyMeasurable
    rw [hσ.values] at b
    exact b.symm
  have hdev : mi - d - V * σ.real E
      ≤ ∫ z, payR r i z.1 (Function.update z.2 i d) ∂σ := by
    have hae : ∀ᵐ z ∂σ, others i hN z.2 ≠ d := by
      rw [ae_iff]; simpa using hdA
    have e2 : ∫ z, payR r i z.1 (Function.update z.2 i d) ∂σ
        = ∫ z, (if others i hN z.2 < d then z.1 i - d else 0) ∂σ :=
      integral_congr_ae (by
        filter_upwards [hae] with z hz using payR_dev hN i z.1 z.2 d r hrd hz)
    have i3 : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) =>
        if others i hN z.2 < d then z.1 i - d else 0) σ := by
      have hm : MeasurableSet {z : (Fin N → ℝ) × (Fin N → ℝ) | others i hN z.2 < d} :=
        measurableSet_lt hom measurable_const
      have j : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => z.1 i - d) σ :=
        hzi.sub (integrable_const d)
      refine (j.indicator hm).congr (ae_of_all _ fun z => ?_)
      simp only [indicator_apply, mem_setOf_eq]
    have i4 : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => z.1 i - d) σ :=
      hzi.sub (integrable_const d)
    have i5 : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) =>
        z.1 i - d - E.indicator (fun _ => V) z) σ := i4.sub iE
    have a := integral_mono_ae i5 i3 (by
      filter_upwards [hae, hzv] with z hz hzv'
      by_cases c' : others i hN z.2 < d
      · rw [if_pos c']
        have : 0 ≤ E.indicator (fun _ => V) z := indicator_nonneg (fun _ _ => hVpos.le) _
        linarith
      · rw [if_neg c']
        have hsale : z ∈ E :=
          hrd.trans ((not_lt.1 c').trans (others_le_top hN i z.2))
        rw [indicator_of_mem hsale]
        linarith [(hzv' i).2])
    rw [integral_sub i4 iE, integral_sub hzi (integrable_const d), e1, integral_const,
      probReal_univ, one_smul, integral_indicator_const _ hEm, smul_eq_mul, mul_comm] at a
    rwa [e2]
  have hu : ∫ z, payR r i z.1 z.2 ∂σ ≤ V * σ.real E := by
    have i6 : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => payR r i z.1 z.2) σ := by
      have : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => pay i z.1 z.2) σ := by
        refine Integrable.of_bound (((measurable_share i).comp measurable_snd).mul
          (((measurable_pi_apply i).comp measurable_fst).sub
            ((measurable_pi_apply i).comp measurable_snd))).aestronglyMeasurable (V + V) ?_
        filter_upwards [hzv, hσ.bids] with z hz hz2
        rw [Real.norm_eq_abs, pay, abs_mul, abs_of_nonneg (share_nonneg _ _)]
        refine (mul_le_of_le_one_left (abs_nonneg _) (share_le_one _ _)).trans ?_
        have a := hz i
        have c' := hz2 i
        exact abs_le.2 ⟨by linarith [a.1, c'.2], by linarith [a.2, c'.1]⟩
      refine (this.indicator hEm).congr (ae_of_all _ fun z => ?_)
      simp only [indicator_apply, hE, mem_setOf_eq, payR_eq]
    have a := integral_mono_ae i6 iE (by
      filter_upwards [hzv, hσ.bids] with z hz hz2
      rw [payR_eq]
      by_cases c' : r ≤ top z.2
      · rw [if_pos c', indicator_of_mem (show z ∈ E from c'), pay]
        have h5 : z.1 i - z.2 i ≤ V := by linarith [(hz i).2, (hz2 i).1]
        exact (mul_le_mul_of_nonneg_left h5 (share_nonneg _ _)).trans
          (mul_le_of_le_one_left hVpos.le (share_le_one _ _))
      · rw [if_neg c', indicator_of_notMem (show z ∉ E from c')])
    rwa [integral_indicator_const _ hEm, smul_eq_mul, mul_comm] at a
  have hP : mi / (8 * V) ≤ σ.real E := by
    have h3 := hdev.trans ((hσ.obey i d hdV).trans hu)
    rw [div_le_iff₀ (by linarith)]
    have := hdI.2
    linarith
  have hrev : r * σ.real E ≤ revenueR r σ := by
    have i7 : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) =>
        if r ≤ top z.2 then top z.2 else 0) σ := by
      have htopi : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => top z.2) σ := by
        refine Integrable.of_bound (measurable_top.comp measurable_snd).aestronglyMeasurable V ?_
        filter_upwards [hσ.bids] with z hz
        rw [Real.norm_eq_abs, abs_of_nonneg (top_mem hz).1]; exact (top_mem hz).2
      refine (htopi.indicator hEm).congr (ae_of_all _ fun z => ?_)
      simp only [indicator_apply, hE, mem_setOf_eq]
    have a := integral_mono_ae ((integrable_const r).indicator hEm) i7 (ae_of_all _ fun z => by
      beta_reduce
      by_cases c' : r ≤ top z.2
      · rw [indicator_of_mem (show z ∈ E from c'), if_pos c']; exact c'
      · rw [indicator_of_notMem (show z ∉ E from c'), if_neg c'])
    rwa [integral_indicator_const _ hEm, smul_eq_mul, mul_comm] at a
  have := mul_le_mul_of_nonneg_left hP hr.le
  linarith

end Reserve

end
end B59

end

section
/-! ## A reserve-price equilibrium exists (complements Theorem 6)

In every state a buyer with the highest value bids the second value, or the reserve if that is
higher; the other buyers mix below, never above their own values, so that lowering the winning bid
does not pay. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace B59

set_option linter.all false

noncomputable section

section ReserveExists

variable {N : ℕ} [NeZero N] (hN : 2 ≤ N)

/-- A buyer with the highest value (the first one). -/
def topBuyer (v : Fin N → ℝ) : Fin N :=
  (Finset.univ.filter fun i => v i = top v).min'
    (Finset.card_pos.1 (card_top_pos v))

lemma topBuyer_spec (v : Fin N → ℝ) : v (topBuyer v) = top v := by
  have h := Finset.min'_mem (Finset.univ.filter fun i => v i = top v)
    (Finset.card_pos.1 (card_top_pos v))
  exact (Finset.mem_filter.1 h).2

lemma topBuyer_le {v : Fin N → ℝ} {i : Fin N} (h : v i = top v) : topBuyer v ≤ i :=
  Finset.min'_le (Finset.univ.filter fun j => v j = top v) i
    (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ i, h⟩)

lemma measurableSet_topBuyer (i : Fin N) : MeasurableSet {v : Fin N → ℝ | topBuyer v = i} := by
  have e : {v : Fin N → ℝ | topBuyer v = i}
      = {v | v i = top v} ∩ ⋂ j, {v | v j = top v → i ≤ j} := by
    ext v
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro rfl
      exact ⟨topBuyer_spec v, fun j hj => topBuyer_le hj⟩
    · rintro ⟨h1, h2⟩
      refine le_antisymm (topBuyer_le h1) ?_
      exact h2 _ (topBuyer_spec v)
  rw [e]
  have hm : ∀ j : Fin N, MeasurableSet {v : Fin N → ℝ | v j = top v} := fun j =>
    measurableSet_eq_fun (measurable_pi_apply j) measurable_top
  refine (hm i).inter (MeasurableSet.iInter fun j => ?_)
  by_cases h : i ≤ j
  · simp [h]
  · have : {v : Fin N → ℝ | v j = top v → i ≤ j} = {v | v j = top v}ᶜ := by
      ext v; simp [h]
    rw [this]; exact (hm j).compl

lemma measurable_topBuyer : Measurable (topBuyer : (Fin N → ℝ) → Fin N) :=
  measurable_to_countable' fun i => measurableSet_topBuyer i

/-- The second value: the highest value of the others. -/
def second (v : Fin N → ℝ) : ℝ := others (topBuyer v) hN v

lemma measurable_second : Measurable (second hN) := by
  have h : Measurable fun p : (Fin N → ℝ) × Fin N => others p.2 hN p.1 :=
    measurable_from_prod_countable_left fun i => measurable_others hN i
  exact h.comp (measurable_id.prodMk measurable_topBuyer)

/-- The mixed bid at rank `u`. -/
def mix (v : Fin N → ℝ) (u : ℝ) : ℝ := max (top v - (top v - second hN v) / u) 0

/-- The bids in state `v` at rank `u`, with reserve `r`. -/
def resBid (r : ℝ) (p : (Fin N → ℝ) × ℝ) (i : Fin N) : ℝ :=
  if i = topBuyer p.1 then (if r ≤ top p.1 then max (second hN p.1) r else 0)
  else (if r ≤ second hN p.1 then min (mix hN p.1 p.2) (p.1 i) else 0)

lemma measurable_resBid (r : ℝ) : Measurable (resBid hN r) := by
  refine measurable_pi_iff.2 fun i => ?_
  have h1 : Measurable fun p : (Fin N → ℝ) × ℝ => top p.1 := measurable_top.comp measurable_fst
  have h2 : Measurable fun p : (Fin N → ℝ) × ℝ => second hN p.1 :=
    (measurable_second hN).comp measurable_fst
  refine Measurable.ite ?_ ?_ ?_
  · have : {p : (Fin N → ℝ) × ℝ | i = topBuyer p.1} = Prod.fst ⁻¹' {v | topBuyer v = i} := by
      ext p; simp [eq_comm]
    rw [this]; exact measurable_fst (measurableSet_topBuyer i)
  · exact Measurable.ite (measurableSet_le measurable_const h1) (h2.max measurable_const)
      measurable_const
  · refine Measurable.ite (measurableSet_le measurable_const h2) ?_ measurable_const
    unfold mix
    exact ((h1.sub ((h1.sub h2).div measurable_snd)).max measurable_const).min
      ((measurable_pi_apply i).comp measurable_fst)

lemma measurable_payR (r : ℝ) (i : Fin N) :
    Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) => payR r i z.1 z.2 := by
  refine Measurable.ite (measurableSet_le measurable_const
    ((measurable_pi_apply i).comp measurable_snd)) ?_ measurable_const
  exact ((measurable_share i).comp measurable_snd).mul
    (((measurable_pi_apply i).comp measurable_fst).sub
      ((measurable_pi_apply i).comp measurable_snd))

lemma abs_payR_le {V r : ℝ} {i : Fin N} {v a : Fin N → ℝ} (hv : v i ∈ Icc 0 V)
    (ha : a i ∈ Icc 0 V) : |payR r i v a| ≤ V := by
  have hV : 0 ≤ V := hv.1.trans hv.2
  unfold payR pay
  split
  · rw [abs_mul, abs_of_nonneg (share_nonneg _ _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (share_le_one _ _)).trans ?_
    exact abs_le.2 ⟨by linarith [hv.1, ha.2], by linarith [hv.2, ha.1]⟩
  · simpa using hV

/-- A buyer whose bid is below somebody else's gets nothing. -/
lemma share_zero_of_lt {a : Fin N → ℝ} {i j : Fin N} (h : a i < a j) : share a i = 0 :=
  if_neg (h.trans_le (le_top a j)).ne

include hN in
/-- In every state no fixed bid beats the prescribed bids, averaged over the rank. -/
lemma state_obey {V r : ℝ} (hr : 0 < r) {v : Fin N → ℝ} (hv : ∀ i, v i ∈ Icc 0 V)
    (i : Fin N) (d : ℝ) (hd : d ∈ Icc 0 V) :
    (∀ᵐ u ∂volume.restrict (Ioc (0:ℝ) 1), ∀ j, resBid hN r (v, u) j ∈ Icc 0 V) ∧
      ∫ u in Ioc (0:ℝ) 1, payR r i v (Function.update (resBid hN r (v, u)) i d)
        ≤ ∫ u in Ioc (0:ℝ) 1, payR r i v (resBid hN r (v, u)) := by
  set U := volume.restrict (Ioc (0:ℝ) 1) with hU
  haveI : IsProbabilityMeasure U := ⟨by simp [hU]⟩
  set w := topBuyer v with hw
  set s := second hN v with hs
  set M := top v with hM
  have hwM : v w = M := topBuyer_spec v
  have hsM : s ≤ M := others_le_top hN w v
  have hs0 : 0 ≤ s := others_nonneg hN w fun j => (hv j).1
  have hMV : M ≤ V := (top_mem hv).2
  have hvs : ∀ j, j ≠ w → v j ≤ s := fun j hj => le_others hN hj v
  have hU1 : ∀ᵐ u ∂U, u ∈ Ioo (0:ℝ) 1 := by
    rw [hU, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hmix : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ mix hN v u ∧ mix hN v u ≤ s ∧ (s < M → 0 < s →
      mix hN v u < s) := by
    intro u hu
    have h1 : M - s ≤ (M - s) / u := by
      rw [le_div_iff₀ hu.1]
      exact mul_le_of_le_one_right (by linarith) hu.2.le
    refine ⟨le_max_right _ _, max_le (by rw [← hM, ← hs]; linarith) hs0, fun h h' => ?_⟩
    refine max_lt ?_ h'
    have h2 : M - s < (M - s) / u := by
      rw [lt_div_iff₀ hu.1]
      exact mul_lt_of_lt_one_right (by linarith) hu.2
    rw [← hM, ← hs]; linarith
  have hBw : ∀ u, resBid hN r (v, u) w = if r ≤ M then max s r else 0 := fun u => if_pos rfl
  have hBo : ∀ u j, j ≠ w → resBid hN r (v, u) j
      = if r ≤ s then min (mix hN v u) (v j) else 0 := fun u j hj => if_neg hj
  have hbids : ∀ᵐ u ∂U, ∀ j, resBid hN r (v, u) j ∈ Icc 0 V := by
    filter_upwards [hU1] with u hu j
    rcases eq_or_ne j w with rfl | hj
    · rw [hBw]
      split
      · rename_i h
        exact ⟨hs0.trans (le_max_left _ _), (max_le hsM h).trans hMV⟩
      · exact ⟨le_rfl, hd.1.trans hd.2⟩
    · rw [hBo u j hj]
      split
      · exact ⟨le_min (hmix u hu).1 (hv j).1, (min_le_right _ _).trans (hv j).2⟩
      · exact ⟨le_rfl, hd.1.trans hd.2⟩
  refine ⟨hbids, ?_⟩
  -- integrability
  have hBm : Measurable fun u => resBid hN r (v, u) :=
    (measurable_resBid hN r).comp measurable_prodMk_left
  have hint : ∀ a : ℝ → Fin N → ℝ, Measurable a → (∀ᵐ u ∂U, a u i ∈ Icc 0 V) →
      Integrable (fun u => payR r i v (a u)) U := by
    intro a ha h
    refine Integrable.of_bound ((measurable_payR r i).comp
      (measurable_const.prodMk ha)).aestronglyMeasurable V ?_
    filter_upwards [h] with u hu
    rw [Real.norm_eq_abs]; exact abs_payR_le (hv i) hu
  have hupd : Measurable fun u => Function.update (resBid hN r (v, u)) i d := by
    refine measurable_pi_iff.2 fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · simp only [Function.update_self]; exact measurable_const
    · simp only [Function.update_of_ne hj]; exact (measurable_pi_apply j).comp hBm
  have hie : Integrable (fun u => payR r i v (resBid hN r (v, u))) U :=
    hint _ hBm (by filter_upwards [hbids] with u hu using hu i)
  have hid : Integrable (fun u => payR r i v (Function.update (resBid hN r (v, u)) i d)) U :=
    hint _ hupd (ae_of_all _ fun u => by simpa only [Function.update_self] using hd)
  have hpay : ∀ a : Fin N → ℝ, payR r i v (Function.update a i d)
      = if r ≤ d then share (Function.update a i d) i * (v i - d) else 0 := fun a => by
    simp only [payR, pay, Function.update_self]
  rcases ne_or_eq i w with hiw | hiw
  · -- a buyer who does not have the chosen highest value
    have h1 : ∫ u, payR r i v (Function.update (resBid hN r (v, u)) i d) ∂U ≤ 0 := by
      refine integral_nonpos_of_ae (ae_of_all _ fun u => ?_)
      beta_reduce
      rw [hpay]
      split
      swap
      · exact le_rfl
      rename_i hrd
      by_cases h : v i - d ≤ 0
      · exact mul_nonpos_of_nonneg_of_nonpos (share_nonneg _ _) h
      have h := not_le.1 h
      have hrM : r ≤ M := by
        have : v i ≤ M := le_top v i
        linarith
      rw [share_zero_of_lt (j := w) (by
        rw [Function.update_self, Function.update_of_ne hiw.symm, hBw, if_pos hrM]
        have := hvs i hiw
        have := le_max_left s r
        linarith), zero_mul]
      exact le_rfl
    have h2 : 0 ≤ ∫ u, payR r i v (resBid hN r (v, u)) ∂U := by
      refine integral_nonneg_of_ae (ae_of_all _ fun u => ?_)
      beta_reduce
      unfold payR pay
      split
      swap
      · exact le_rfl
      refine mul_nonneg (share_nonneg _ _) (sub_nonneg.2 ?_)
      rw [hBo u i hiw]
      split
      · exact min_le_right _ _
      · exact (hv i).1
    exact h1.trans h2
  -- the chosen buyer with the highest value
  subst i
  by_cases hrM : r ≤ M
  swap
  · have h0 : ∀ u, payR r w v (resBid hN r (v, u)) = 0 := fun u => by
      rw [payR, hBw, if_neg hrM, if_neg (not_le.2 hr)]
    have h1 : ∫ u, payR r w v (Function.update (resBid hN r (v, u)) w d) ∂U ≤ 0 := by
      refine integral_nonpos_of_ae (ae_of_all _ fun u => ?_)
      beta_reduce
      rw [hpay]
      split
      · exact mul_nonpos_of_nonneg_of_nonpos (share_nonneg _ _)
          (by rw [hwM]; linarith [not_le.1 hrM])
      · exact le_rfl
    simpa only [h0, integral_zero] using h1
  set p := max s r with hp
  have hpM : p ≤ M := max_le hsM hrM
  have heq : ∫ u, payR r w v (resBid hN r (v, u)) ∂U = M - p := by
    have : ∀ᵐ u ∂U, payR r w v (resBid hN r (v, u)) = M - p := by
      filter_upwards [hU1] with u hu
      have hb : resBid hN r (v, u) w = p := by rw [hBw, if_pos hrM]
      rw [payR, hb, if_pos (le_max_right s r), pay, hb, hwM]
      rcases hpM.eq_or_lt with h | h
      · rw [h, sub_self, mul_zero]
      have hlt : ∀ j, j ≠ w → resBid hN r (v, u) j < p := by
        intro j hj
        rw [hBo u j hj]
        split
        · rename_i h'
          have hps : p = s := max_eq_left h'
          rw [hps] at h ⊢
          exact (min_le_left _ _).trans_lt ((hmix u hu).2.2 h (hr.trans_le h'))
        · exact hr.trans_le (le_max_right _ _)
      have htop : top (resBid hN r (v, u)) = p := by
        refine le_antisymm (top_le fun j => ?_) (hb ▸ le_top _ w)
        rcases eq_or_ne j w with rfl | hj
        · exact hb.le
        · exact (hlt j hj).le
      have hf : (Finset.univ.filter fun j => resBid hN r (v, u) j = p) = {w} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun hj => ?_, fun hj => hj ▸ hb⟩
        by_contra c
        exact (hlt j c).ne hj
      rw [share, hb, htop, if_pos rfl, hf, Finset.card_singleton, Nat.cast_one, inv_one, one_mul]
    rw [integral_congr_ae this, integral_const, probReal_univ, one_smul]
  rw [heq]
  have hconst : ∀ f : ℝ → ℝ, Integrable f U → (∀ᵐ u ∂U, f u ≤ M - p) → ∫ u, f u ∂U ≤ M - p := by
    intro f hf h
    have := integral_mono_ae hf (integrable_const (M - p)) h
    simpa using this
  rcases lt_or_ge d r with hdr | hdr
  · refine hconst _ hid (ae_of_all _ fun u => ?_)
    rw [hpay, if_neg (not_le.2 hdr)]
    linarith
  rcases le_or_gt p d with hpd | hpd
  · refine hconst _ hid (ae_of_all _ fun u => ?_)
    rw [hpay, if_pos hdr, hwM]
    rcases le_or_gt d M with h | h
    · exact (mul_le_of_le_one_left (by linarith) (share_le_one _ _)).trans (by linarith)
    · exact (mul_nonpos_of_nonneg_of_nonpos (share_nonneg _ _) (by linarith)).trans
        (by linarith)
  -- a lower bid: it wins only if the mixed bid is not above it
  have hrs : r ≤ s := by
    by_contra h
    have : p = r := max_eq_right (not_le.1 h).le
    linarith
  have hps : p = s := max_eq_left hrs
  have hds : d < s := hps ▸ hpd
  have hdM : 0 < M - d := by linarith
  set a := (M - s) / (M - d) with ha
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hdM.le
  have ha1 : a ≤ 1 := (div_le_one hdM).2 (by linarith)
  obtain ⟨j, hjw, hjs⟩ : ∃ j, j ≠ w ∧ v j = s := by
    have hne : (Finset.univ.erase w).Nonempty := by
      haveI : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
      obtain ⟨j, hj⟩ := exists_ne w
      exact ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩⟩
    obtain ⟨j, hj, e⟩ := Finset.exists_mem_eq_sup' hne v
    exact ⟨j, (Finset.mem_erase.1 hj).1, e.symm⟩
  have i2 : Integrable ((Iic a).indicator fun _ => M - d) U :=
    (integrable_const (M - d)).indicator measurableSet_Iic
  have b := integral_mono_ae hid i2 (by
    filter_upwards [hU1] with u hu
    rw [hpay, if_pos hdr, hwM]
    by_cases h : mix hN v u ≤ d
    · have hua : u ∈ Iic a := by
        have h1 : M - (M - s) / u ≤ d := (le_max_left _ _).trans h
        have h2 : M - d ≤ (M - s) / u := by linarith
        rw [le_div_iff₀ hu.1] at h2
        show u ≤ a
        rw [ha, le_div_iff₀ hdM, mul_comm]
        exact h2
      rw [indicator_of_mem hua]
      exact mul_le_of_le_one_left hdM.le (share_le_one _ _)
    · have hjb : resBid hN r (v, u) j = mix hN v u := by
        rw [hBo u j hjw, if_pos hrs, hjs, min_eq_left (hmix u hu).2.1]
      rw [share_zero_of_lt (j := j) (by
        rw [Function.update_self, Function.update_of_ne hjw, hjb]
        exact not_le.1 h), zero_mul]
      exact indicator_nonneg (fun _ _ => hdM.le) _)
  have hUa : U.real (Iic a) = a := by
    rw [hU, measureReal_restrict_apply measurableSet_Iic,
      show Iic a ∩ Ioc (0:ℝ) 1 = Ioc 0 a by
        ext u
        simp only [mem_inter_iff, mem_Iic, mem_Ioc]
        exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans ha1⟩⟩,
      Real.volume_real_Ioc_of_le ha0, sub_zero]
  rw [integral_indicator_const _ measurableSet_Iic, hUa, smul_eq_mul, ha,
    div_mul_cancel₀ _ hdM.ne', ← hps] at b
  exact b

variable {V : ℝ} {π : Measure (Fin N → ℝ)} [IsProbabilityMeasure π]

include hN in
/-- **An equilibrium with reserve price exists**, for every prior and every reserve `r > 0`. -/
theorem exists_reserve_equilibrium (hv : Supported V π) {r : ℝ} (hr : 0 < r) :
    ∃ σ, IsBCCEr r V π σ := by
  set U := volume.restrict (Ioc (0:ℝ) 1) with hU
  haveI : IsProbabilityMeasure U := ⟨by simp [hU]⟩
  set f : (Fin N → ℝ) × ℝ → (Fin N → ℝ) × (Fin N → ℝ) :=
    fun p => (p.1, resBid hN r p) with hf
  have hfm : Measurable f := measurable_fst.prodMk (measurable_resBid hN r)
  have hV : 0 ≤ V := by
    obtain ⟨v, h⟩ := hv.exists
    exact (h 0).1.trans (h 0).2
  have h0V : (0:ℝ) ∈ Icc 0 V := ⟨le_rfl, hV⟩
  have hbm : MeasurableSet {p : (Fin N → ℝ) × ℝ | ∀ j, resBid hN r p j ∈ Icc 0 V} := by
    rw [setOf_forall]
    exact MeasurableSet.iInter fun j =>
      ((measurable_pi_apply j).comp (measurable_resBid hN r)) measurableSet_Icc
  have hbids : ∀ᵐ p ∂π.prod U, ∀ j, resBid hN r p j ∈ Icc 0 V := by
    refine (Measure.ae_prod_iff_ae_ae hbm).2 ?_
    filter_upwards [hv] with v hvv using (state_obey hN hr hvv 0 0 h0V).1
  have hzv : ∀ᵐ p ∂π.prod U, ∀ j, p.1 j ∈ Icc 0 V := Measure.quasiMeasurePreserving_fst.ae hv
  refine ⟨(π.prod U).map f, ?_, ?_, ?_, ?_⟩
  · exact ⟨by rw [Measure.map_apply hfm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  · rw [Measure.map_map measurable_fst hfm]
    exact (measurePreserving_fst (μ := π) (ν := U)).map_eq
  · refine (ae_map_iff hfm.aemeasurable ?_).2 hbids
    have : {z : (Fin N → ℝ) × (Fin N → ℝ) | ∀ j, z.2 j ∈ Icc 0 V}
        = ⋂ j, (fun z => z.2 j) ⁻¹' Icc 0 V := by
      ext z; simp
    rw [this]
    exact MeasurableSet.iInter fun j =>
      ((measurable_pi_apply j).comp measurable_snd) measurableSet_Icc
  intro i d hd
  have hum : Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) => (z.1, Function.update z.2 i d) := by
    refine measurable_fst.prodMk (measurable_pi_iff.2 fun j => ?_)
    rcases eq_or_ne j i with rfl | hj
    · simp only [Function.update_self]; exact measurable_const
    · simp only [Function.update_of_ne hj]; exact (measurable_pi_apply j).comp measurable_snd
  have m1 : Measurable fun z : (Fin N → ℝ) × (Fin N → ℝ) =>
      payR r i z.1 (Function.update z.2 i d) := (measurable_payR r i).comp hum
  rw [integral_map hfm.aemeasurable m1.aestronglyMeasurable,
    integral_map hfm.aemeasurable (measurable_payR r i).aestronglyMeasurable]
  have i1 : Integrable (fun p => payR r i (f p).1 (Function.update (f p).2 i d)) (π.prod U) := by
    refine Integrable.of_bound (m1.comp hfm).aestronglyMeasurable V ?_
    filter_upwards [hzv] with p hp
    rw [Real.norm_eq_abs]
    exact abs_payR_le (hp i) (by rw [Function.update_self]; exact hd)
  have i2 : Integrable (fun p => payR r i (f p).1 (f p).2) (π.prod U) := by
    refine Integrable.of_bound ((measurable_payR r i).comp hfm).aestronglyMeasurable V ?_
    filter_upwards [hzv, hbids] with p hp hb
    rw [Real.norm_eq_abs]
    exact abs_payR_le (hp i) (hb i)
  rw [integral_prod _ i1, integral_prod _ i2]
  refine integral_mono_ae i1.integral_prod_left i2.integral_prod_left ?_
  filter_upwards [hv] with v hvv
  exact (state_obey hN hr hvv i d hd).2

/-- The revenue guarantee with reserve price `r`: the infimum of revenue over all equilibria. -/
def guaranteeR (r V : ℝ) (π : Measure (Fin N → ℝ)) : ℝ :=
  sInf (revenueR r '' {σ | IsBCCEr r V π σ})

include hN in
/-- **Theorem 6 for the guarantee itself**: since equilibria exist, the bound of `reserve_bound`
holds for the infimum of revenue. -/
theorem reserve_guarantee_bound (hv : Supported V π) {K : ℝ} (hK : 0 < K)
    (hroot : mN π - N * K = Ry V π K) (hKm : K < mean (avgLaw π)) :
    ∃ q0, 0 < q0 ∧ q0 < 1 ∧ Phi (avgLaw π) V q0 = K ∧ (∀ q, q0 < q → K < Phi (avgLaw π) V q) ∧
      -Real.log q0 < N ∧ 0 < sInf (qf (avgLaw π) V '' Ioi q0) ∧ ∀ ε > 0, ∀ᶠ r in 𝓝[>] (0:ℝ),
        Ry V π K + (1 + -Real.log q0 / N / (1 - -Real.log q0 / N)) * K * r
          / (N * sInf (qf (avgLaw π) V '' Ioi q0)) - ε * r ≤ guaranteeR r V π := by
  obtain ⟨q0, h0, h1, h2, h3, h4, h5, h⟩ := reserve_bound hN hv hK hroot hKm
  refine ⟨q0, h0, h1, h2, h3, h4, h5, fun ε hε => ?_⟩
  filter_upwards [h ε hε, self_mem_nhdsWithin] with r hr hr0
  obtain ⟨σ, hσ⟩ := exists_reserve_equilibrium hN hv (show (0:ℝ) < r from hr0)
  refine le_csInf ⟨_, σ, hσ, rfl⟩ ?_
  rintro _ ⟨σ', hσ', rfl⟩
  exact hr σ' hσ'

include hN in
/-- A small reserve raises the guarantee strictly above `R(K)`. -/
theorem reserve_guarantee_strict (hv : Supported V π) {K : ℝ} (hK : 0 < K)
    (hroot : mN π - N * K = Ry V π K) (hKm : K < mean (avgLaw π)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Ry V π K < guaranteeR r V π := by
  obtain ⟨q0, h0, h1, -, -, hLN, ht0, h⟩ := reserve_guarantee_bound hN hv hK hroot hKm
  have hNr : (0:ℝ) < N := Nat.cast_pos.2 (by omega)
  set t := sInf (qf (avgLaw π) V '' Ioi q0)
  set lam := -Real.log q0 / N / (1 - -Real.log q0 / N) with hlam
  have hlam0 : 0 ≤ lam := by
    have a : -Real.log q0 / N < 1 := (div_lt_one hNr).2 hLN
    exact div_nonneg (div_nonneg (neg_nonneg.2 (Real.log_nonpos h0.le h1.le)) hNr.le)
      (by linarith)
  set a := (1 + lam) * K / (N * t) with ha
  have ha0 : 0 < a := div_pos (mul_pos (by linarith) hK) (mul_pos hNr ht0)
  filter_upwards [h (a / 2) (half_pos ha0), self_mem_nhdsWithin] with r hr hr0
  have e : (1 + lam) * K * r / (N * t) = a * r := by rw [ha]; ring
  rw [e] at hr
  have := mul_pos ha0 (show (0:ℝ) < r from hr0)
  linarith

end ReserveExists
end
end B59

end
