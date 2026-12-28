/-
Karatzas and Kardaras (2007), Remark 4.17 (arXiv 0803.1877, Remark 3.17): with jumps, can instant
arbitrage always be constructed?

* Theorem 1 (`Entry200.instant_arbitrage_not_always`): no. `Market` has the compensation formula
  as a field; `namespace Build` constructs such a market, so that no assumption is left.
* Theorem 2 (`Entry200.theorem2`): if `E log(1+Z) < ∞` and `E Z > 1/2`, there is instant arbitrage.
* Theorem 4 (`Entry200.theorem4`): the doubling condition of theorem 1 cannot simply be dropped.

Theorems 2 and 4 are proved path by path: the bet is capped by a deterministic function of time,
the gains solve a backward recursion (`namespace Cap`), and positivity follows from strong laws
and Borel-Cantelli. Theorem 3 (general semimartingales) is not in this file.
-/
import Mathlib

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace Entry200

/-! ## Part A. The law of the up mark -/

noncomputable def V (z : ℝ) : ℝ := Real.log (1 + z)

/-- Hypotheses of theorem 1 on the law `ν` of the up mark `Z`. -/
structure Law (ν : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  nonneg : ∀ᵐ z ∂ν, 0 ≤ z
  /-- `E log(1+Z) = ∞` -/
  mean : ∫⁻ z, ENNReal.ofReal (V z) ∂ν = ∞
  /-- `tau(2u) ≥ c tau(u)` -/
  doubling : ∃ c : ℝ, 0 < c ∧ ∀ u : ℝ, 0 ≤ u →
      c * ν.real {z | u < V z} ≤ ν.real {z | 2 * u < V z}

noncomputable def tau (ν : Measure ℝ) (u : ℝ) : ℝ := ν.real {z | u < V z}
noncomputable def Theta (ν : Measure ℝ) (x : ℝ) : ℝ := ∫ z, min (V z) x ∂ν
noncomputable def F (ν : Measure ℝ) (x : ℝ) : ℝ := Real.log (1 + Theta ν x)
noncomputable def D (ν : Measure ℝ) (x : ℝ) : ℝ := tau ν x / (1 + Theta ν x)

@[fun_prop] lemma measurable_V : Measurable V := by unfold V; fun_prop

lemma V_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ V z := Real.log_nonneg (by linarith)

variable {ν : Measure ℝ}

lemma tau_nonneg (u : ℝ) : 0 ≤ tau ν u := measureReal_nonneg

lemma tau_anti (h : Law ν) {a b : ℝ} (hab : a ≤ b) : tau ν b ≤ tau ν a := by
  have := h.prob
  exact measureReal_mono (fun z (hz : b < V z) => lt_of_le_of_lt hab hz)

lemma tau_le_one (h : Law ν) (u : ℝ) : tau ν u ≤ 1 := by
  have := h.prob; exact measureReal_le_one

lemma tau_pos (h : Law ν) (u : ℝ) : 0 < tau ν u := by
  have := h.prob
  refine lt_of_le_of_ne (tau_nonneg u) fun h0 => ?_
  have h1 : ν {z | u < V z} = 0 := (measureReal_eq_zero_iff).1 h0.symm
  have h2 : ∀ᵐ z ∂ν, ENNReal.ofReal (V z) ≤ ENNReal.ofReal u := by
    have : ∀ᵐ z ∂ν, ¬ u < V z := by
      rw [ae_iff]; simpa using h1
    filter_upwards [this] with z hz
    exact ENNReal.ofReal_le_ofReal (not_lt.1 hz)
  have h3 := lintegral_mono_ae h2
  rw [h.mean] at h3
  simp at h3

lemma integrable_min (h : Law ν) {x : ℝ} (hx : 0 ≤ x) :
    Integrable (fun z => min (V z) x) ν := by
  have := h.prob
  refine Integrable.of_bound (by fun_prop) x ?_
  filter_upwards [h.nonneg] with z hz
  rw [Real.norm_of_nonneg (le_min (V_nonneg hz) hx)]
  exact min_le_right _ _

lemma Theta_nonneg (h : Law ν) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Theta ν x :=
  integral_nonneg_of_ae (by
    filter_upwards [h.nonneg] with z hz
    exact le_min (V_nonneg hz) hx)

lemma Theta_mono (h : Law ν) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Theta ν x ≤ Theta ν y :=
  integral_mono (integrable_min h hx) (integrable_min h (hx.trans hxy))
    (fun _ => min_le_min le_rfl hxy)

lemma meas_set (u : ℝ) : MeasurableSet {z : ℝ | u < V z} :=
  measurableSet_lt measurable_const measurable_V

/-- `Θ(x) - Θ(x-g) ≤ g τ(x-g)` -/
lemma Theta_sub (h : Law ν) {x g : ℝ} (hg : 0 ≤ g) (hgx : g ≤ x) :
    Theta ν x - Theta ν (x - g) ≤ g * tau ν (x - g) := by
  have := h.prob
  have hx : 0 ≤ x := hg.trans hgx
  have hi := integrable_min h (x := x - g) (by linarith)
  unfold Theta tau
  rw [← integral_sub (integrable_min h hx) hi]
  have : ∫ z, {z | x - g < V z}.indicator (fun _ => g) z ∂ν
      = g * ν.real {z | x - g < V z} := by
    rw [integral_indicator_const _ (meas_set _), smul_eq_mul, mul_comm]
  rw [← this]
  refine integral_mono ((integrable_min h hx).sub hi)
    ((integrable_const g).indicator (meas_set _)) fun z => ?_
  by_cases hz : x - g < V z
  · rw [indicator_of_mem (show z ∈ {z | x - g < V z} from hz)]
    rw [min_eq_right hz.le]
    have := min_le_right (V z) x
    linarith
  · rw [indicator_of_notMem (show z ∉ {z | x - g < V z} from hz)]
    push Not at hz
    rw [min_eq_left hz, min_eq_left (by linarith)]
    simp

lemma mul_tau_le_Theta (h : Law ν) {x : ℝ} (hx : 0 ≤ x) : x * tau ν x ≤ Theta ν x := by
  have := h.prob
  have e : ∫ z, {z | x < V z}.indicator (fun _ => x) z ∂ν = x * tau ν x := by
    rw [integral_indicator_const _ (meas_set _), smul_eq_mul, mul_comm]; rfl
  rw [← e]
  refine integral_mono_ae ((integrable_const x).indicator (meas_set _))
    (integrable_min h hx) ?_
  filter_upwards [h.nonneg] with z hz
  by_cases hz' : x < V z
  · rw [indicator_of_mem (show z ∈ {z | x < V z} from hz'), min_eq_right hz'.le]
  · rw [indicator_of_notMem (show z ∉ {z | x < V z} from hz')]
    exact le_min (V_nonneg hz) hx

lemma D_nonneg (h : Law ν) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ D ν x :=
  div_nonneg (tau_nonneg _) (by have := Theta_nonneg h hx; linarith)

lemma D_le_one (h : Law ν) {x : ℝ} (hx : 0 ≤ x) : D ν x ≤ 1 := by
  have h0 := Theta_nonneg h hx
  rw [D, div_le_one (by linarith)]
  linarith [tau_le_one h x]

lemma D_mul_le_one (h : Law ν) {x : ℝ} (hx : 0 ≤ x) : D ν x * x ≤ 1 := by
  have h0 := Theta_nonneg h hx
  rw [D, div_mul_eq_mul_div, div_le_one (by linarith)]
  linarith [mul_tau_le_Theta h hx]

lemma F_mono (h : Law ν) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : F ν x ≤ F ν y := by
  have h0 := Theta_nonneg h hx
  have h1 := Theta_mono h hx hxy
  exact Real.log_le_log (by linarith) (by linarith)

/-- Concavity bound used in step 4. -/
lemma F_sub (h : Law ν) {x g : ℝ} (hg : 0 ≤ g) (hgx : g ≤ x / 2) :
    F ν x - F ν (x - g) ≤ g * D ν (x / 2) := by
  have hx : 0 ≤ x := by linarith
  have h1 := Theta_nonneg h (x := x - g) (by linarith)
  have h2 := Theta_mono h (x := x / 2) (y := x - g) (by linarith) (by linarith)
  have h3 := Theta_nonneg h (x := x / 2) (by linarith)
  have h4 := Theta_mono h (x := x - g) (y := x) (by linarith) (by linarith)
  have hT := Theta_sub h hg (show g ≤ x by linarith)
  have ht := tau_anti h (show x / 2 ≤ x - g by linarith)
  have e : F ν x - F ν (x - g) ≤ (Theta ν x - Theta ν (x - g)) / (1 + Theta ν (x - g)) := by
    unfold F
    rw [← Real.log_div (by linarith) (by linarith)]
    refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans_eq ?_
    field_simp
    ring
  refine e.trans ?_
  rw [D, mul_div_assoc']
  refine div_le_div₀ (mul_nonneg hg (tau_nonneg _)) (hT.trans ?_) (by linarith) (by linarith)
  exact mul_le_mul_of_nonneg_left ht hg

lemma F_tendsto (h : Law ν) : Tendsto (F ν) atTop atTop := by
  have hT : Tendsto (Theta ν) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    have hmono : ∀ᵐ z ∂ν, Monotone fun n : ℕ => ENNReal.ofReal (min (V z) n) :=
      Eventually.of_forall fun z m n hmn =>
        ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.2 hmn))
    have hsup : ∀ z, ⨆ n : ℕ, ENNReal.ofReal (min (V z) n) = ENNReal.ofReal (V z) := by
      intro z
      refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
      obtain ⟨n, hn⟩ := exists_nat_ge (V z)
      exact le_iSup_of_le n (by rw [min_eq_left hn])
    have e := lintegral_iSup' (μ := ν) (f := fun (n : ℕ) z => ENNReal.ofReal (min (V z) n))
      (fun n => by fun_prop) hmono
    simp only [hsup] at e
    rw [h.mean] at e
    obtain ⟨n, hn⟩ := lt_iSup_iff.1 (show ENNReal.ofReal b <
      ⨆ n : ℕ, ∫⁻ z, ENNReal.ofReal (min (V z) n) ∂ν by rw [← e]; exact ENNReal.ofReal_lt_top)
    have hn' : ∫⁻ z, ENNReal.ofReal (min (V z) n) ∂ν = ENNReal.ofReal (Theta ν n) := by
      refine (ofReal_integral_eq_lintegral_ofReal (integrable_min h (Nat.cast_nonneg n)) ?_).symm
      filter_upwards [h.nonneg] with z hz
      exact le_min (V_nonneg hz) (Nat.cast_nonneg n)
    rw [hn'] at hn
    have hb : b ≤ Theta ν n := by
      by_contra hc
      exact absurd hn (not_lt.2 (ENNReal.ofReal_le_ofReal (not_le.1 hc).le))
    filter_upwards [eventually_ge_atTop (n : ℝ)] with x hx
    exact hb.trans (Theta_mono h (Nat.cast_nonneg n) hx)
  exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 1 hT)

/-! ### Consequences of doubling -/

lemma quarter (h : Law ν) : ∃ K : ℝ, 0 < K ∧ ∀ u, 0 ≤ u → tau ν u ≤ K * tau ν (4 * u) := by
  obtain ⟨c, hc, hd⟩ := h.doubling
  refine ⟨(c ^ 2)⁻¹, by positivity, fun u hu => ?_⟩
  have h1 : c * tau ν u ≤ tau ν (2 * u) := hd u hu
  have h2 : c * tau ν (2 * u) ≤ tau ν (2 * (2 * u)) := hd (2 * u) (by linarith)
  rw [show (4:ℝ) * u = 2 * (2 * u) by ring, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  calc tau ν u * c ^ 2 = c * (c * tau ν u) := by ring
    _ ≤ c * tau ν (2 * u) := mul_le_mul_of_nonneg_left h1 hc.le
    _ ≤ _ := h2

/-- the exponential is smaller than the tail -/
lemma exp_le_tau (h : Law ν) : ∃ K : ℝ, 0 < K ∧ ∀ l, Real.log 4 ≤ l →
    Real.exp (-(l / 2)) ≤ K * tau ν l := by
  obtain ⟨c, hc, hd⟩ := h.doubling
  set a := Real.log 4 with ha
  have ha0 : 0 < a := Real.log_pos (by norm_num)
  set G : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ (2 ^ n) / c ^ n with hG
  have Gpos : ∀ n, 0 < G n := fun n => by positivity
  have Gsum : Summable G := by
    refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
    have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (2 ^ n)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ) < 2))
    filter_upwards [hlim.eventually (gt_mem_nhds (show 0 < c / 2 by positivity))] with n hn
    rw [Real.norm_of_nonneg (Gpos _).le, Real.norm_of_nonneg (Gpos _).le]
    have e : G (n + 1) = (1 / 2 : ℝ) ^ (2 ^ n) / c * G n := by
      simp only [hG]
      rw [pow_succ 2 n, pow_mul, pow_succ c n]
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (Gpos _).le
    rw [div_le_iff₀ hc]; linarith
  obtain ⟨M, hM⟩ := (Gsum.tendsto_atTop_zero).bddAbove_range
  have hM0 : 0 < M := lt_of_lt_of_le (Gpos 0) (hM ⟨0, rfl⟩)
  have hta : 0 < tau ν a := tau_pos h a
  refine ⟨M / (c * tau ν a), by positivity, fun l hl => ?_⟩
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, (2:ℝ) ^ n * a ≤ l ∧ l < 2 ^ (n + 1) * a := by
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := l / a) (y := (2:ℝ))
      (by rw [one_le_div ha0]; exact hl) (by norm_num)
    exact ⟨n, (le_div_iff₀ ha0).1 hn1, (div_lt_iff₀ ha0).1 hn2⟩
  have htail : ∀ m : ℕ, c ^ m * tau ν a ≤ tau ν (2 ^ m * a) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have := hd (2 ^ m * a) (by positivity)
      rw [show (2:ℝ) ^ (m + 1) * a = 2 * (2 ^ m * a) by ring, pow_succ' c m, mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih hc.le).trans this
  have hexp : Real.exp (-(l / 2)) ≤ (1 / 2 : ℝ) ^ (2 ^ n) := by
    have e : (1 / 2 : ℝ) ^ (2 ^ n) = Real.exp (-(2 ^ n * a / 2)) := by
      have : (1 / 2 : ℝ) = Real.exp (-(a / 2)) := by
        have h4 : a = 2 * Real.log 2 := by
          rw [ha, show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        rw [h4, show -(2 * Real.log 2 / 2) = -Real.log 2 by ring, Real.exp_neg,
          Real.exp_log (by norm_num)]
        norm_num
      rw [this, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    rw [e]; exact Real.exp_le_exp.2 (by linarith)
  have hGn : (1 / 2 : ℝ) ^ (2 ^ n) ≤ M * c ^ n := by
    have := hM ⟨n, rfl⟩
    simp only [hG] at this
    rwa [div_le_iff₀ (by positivity)] at this
  refine hexp.trans (hGn.trans ?_)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h1 := (htail (n + 1)).trans (tau_anti h hn2.le)
  calc M * c ^ n * (c * tau ν a) = M * (c ^ (n + 1) * tau ν a) := by ring
    _ ≤ M * tau ν l := mul_le_mul_of_nonneg_left h1 hM0.le

/-! ### Steps 2 and 3 of the proof -/

/-- `g(z) = log(1 + κ z)`, the drop of `L = -log C` at an up jump. -/
noncomputable def gg (κ z : ℝ) : ℝ := Real.log (1 + κ * z)

@[fun_prop] lemma measurable_gg (κ : ℝ) : Measurable (gg κ) := by unfold gg; fun_prop

noncomputable def ww (κ L : ℝ) : ℝ := Real.log (1 + Real.exp L / κ)

lemma gg_nonneg {κ z : ℝ} (hk : 0 ≤ κ) (hz : 0 ≤ z) : 0 ≤ gg κ z :=
  Real.log_nonneg (by nlinarith)

lemma ww_nonneg {κ L : ℝ} (hk : 0 < κ) : 0 ≤ ww κ L :=
  Real.log_nonneg (by have : 0 ≤ Real.exp L / κ := by positivity
                      linarith)

/-- step 2: a large up jump has probability at most `K τ(w)` -/
lemma large_prob (h : Law ν) : ∃ K : ℝ, 0 < K ∧ ∀ κ L : ℝ, 0 < κ → κ ≤ 2 → Real.log 4 ≤ L →
    ν.real {z | L / 2 < gg κ z} ≤ K * tau ν (ww κ L) := by
  have := h.prob
  obtain ⟨K4, hK4, hq⟩ := quarter h
  set b := 2 * Real.log 8 with hb
  have hb0 : 0 < b := by have := Real.log_pos (show (1:ℝ) < 8 by norm_num); positivity
  have htb := tau_pos h b
  refine ⟨K4 + (tau ν b)⁻¹, by positivity, fun κ L hk hk2 hL => ?_⟩
  have hw0 : 0 ≤ ww κ L := ww_nonneg hk
  have htw := tau_pos h (ww κ L)
  rcases lt_or_ge (ww κ L) b with hw | hw
  · have h1 : (1:ℝ) ≤ (tau ν b)⁻¹ * tau ν (ww κ L) := by
      rw [inv_mul_eq_div, one_le_div htb]; exact tau_anti h hw.le
    refine measureReal_le_one.trans (h1.trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) htw.le
  · have key : ν.real {z | L / 2 < gg κ z} ≤ tau ν (ww κ L / 4) := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [h.nonneg] with z hz (hzg : L / 2 < gg κ z)
      have hE4 : (4:ℝ) ≤ Real.exp L := by
        have := Real.exp_le_exp.2 hL
        rwa [Real.exp_log (by norm_num)] at this
      set s := Real.exp (L / 2) with hs
      have hs2 : s ^ 2 = Real.exp L := by
        rw [hs, sq, ← Real.exp_add]; ring_nf
      have hs0 : 0 < s := Real.exp_pos _
      have hs' : 2 ≤ s := by nlinarith
      have h1 : s < 1 + κ * z := by
        have := Real.exp_lt_exp.2 hzg
        rwa [gg, Real.exp_log (by nlinarith)] at this
      have h2 : s / 2 < κ * z := by linarith
      have h3 : Real.exp L / κ ≤ 8 * z ^ 2 := by
        rw [div_le_iff₀ hk, ← hs2]
        have h4 : s ^ 2 ≤ 4 * (κ * z) ^ 2 := by nlinarith
        nlinarith [mul_nonneg (mul_nonneg hk.le (sq_nonneg z)) (sub_nonneg.2 hk2)]
      have h5 : 1 + Real.exp L / κ ≤ 8 * (1 + z) ^ 2 := by nlinarith
      have h6 : ww κ L ≤ Real.log 8 + 2 * V z := by
        have := Real.log_le_log (by positivity) h5
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
        simpa [ww, V] using this
      have h7 : Real.log 8 < ww κ L / 2 ∨ Real.log 8 = ww κ L / 2 := by
        rcases lt_or_eq_of_le (show Real.log 8 ≤ ww κ L / 2 by linarith) with x | x
        exacts [Or.inl x, Or.inr x]
      rcases h7 with h7 | h7
      · linarith
      · -- boundary case: strict because `8 z² < 8 (1+z)²`
        have h8 : 1 + Real.exp L / κ < 8 * (1 + z) ^ 2 := by nlinarith
        have := Real.log_lt_log (by positivity) h8
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
        have : ww κ L < Real.log 8 + 2 * V z := by simpa [ww, V] using this
        linarith
    have h1 : tau ν (ww κ L / 4) ≤ K4 * tau ν (ww κ L) := by
      have := hq (ww κ L / 4) (by linarith)
      rwa [show 4 * (ww κ L / 4) = ww κ L by ring] at this
    refine key.trans (h1.trans ?_)
    exact mul_le_mul_of_nonneg_right (by have := inv_pos.2 htb; linarith) htw.le

noncomputable def trunc (κ L z : ℝ) : ℝ := if gg κ z ≤ L / 2 then gg κ z else 0

@[fun_prop] lemma measurable_trunc (κ L : ℝ) : Measurable (trunc κ L) := by
  unfold trunc
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop)
    measurable_const

lemma integrable_trunc (h : Law ν) {κ L : ℝ} (hk : 0 ≤ κ) (hL : 0 ≤ L) :
    Integrable (trunc κ L) ν := by
  have := h.prob
  refine Integrable.of_bound (measurable_trunc _ _).aestronglyMeasurable (L / 2) ?_
  filter_upwards [h.nonneg] with z hz
  unfold trunc
  split_ifs with hg
  · rwa [Real.norm_of_nonneg (gg_nonneg hk hz)]
  · simp; linarith

/-- step 3 -/
lemma step3 (h : Law ν) : ∃ K : ℝ, 0 < K ∧ ∀ κ L : ℝ, 0 < κ → κ ≤ 2 → Real.log 4 ≤ L →
    D ν (L / 2) * ∫ z, trunc κ L z ∂ν ≤ K * tau ν (ww κ L) := by
  have := h.prob
  obtain ⟨K4, hK4, hq⟩ := quarter h
  obtain ⟨Ke, hKe, he⟩ := exp_le_tau h
  refine ⟨K4 + (2 * Ke * K4 + K4), by positivity, fun κ L hk hk2 hL => ?_⟩
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hL0 : 0 ≤ L := by linarith
  have hE4 : (4:ℝ) ≤ Real.exp L := by
    have := Real.exp_le_exp.2 hL
    rwa [Real.exp_log (by norm_num)] at this
  have htw := tau_pos h (ww κ L)
  set l := Real.log (1 + 1 / κ) with hl
  have hl0 : 0 ≤ l := Real.log_nonneg (by have : (0:ℝ) ≤ 1 / κ := (by positivity); linarith)
  have hwl : ww κ L ≤ l + L := by
    have h1 : 1 + Real.exp L / κ ≤ (1 + 1 / κ) * Real.exp L := by
      have : Real.exp L / κ = 1 / κ * Real.exp L := by ring
      rw [this, add_mul, one_mul]; linarith
    have := Real.log_le_log (by positivity) h1
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
  have hD0 := D_nonneg h (x := L / 2) (by linarith)
  have hD1 := D_le_one h (x := L / 2) (by linarith)
  have hTh := Theta_nonneg h (x := L / 2) (by linarith)
  have hint := integrable_trunc h hk.le hL0
  rcases le_or_gt l L with hlL | hlL
  · have h1 : ∫ z, trunc κ L z ∂ν ≤ Real.log 2 + Theta ν (L / 2) := by
      have e : Real.log 2 + Theta ν (L / 2) = ∫ z, (Real.log 2 + min (V z) (L / 2)) ∂ν := by
        rw [integral_add (integrable_const _) (integrable_min h (by linarith))]
        simp [Theta]
      rw [e]
      refine integral_mono_ae hint
        ((integrable_const _).add (integrable_min h (show 0 ≤ L / 2 by linarith))) ?_
      filter_upwards [h.nonneg] with z hz
      have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hgV : gg κ z ≤ Real.log 2 + V z := by
        rw [V, ← Real.log_mul (by norm_num) (by linarith)]
        exact Real.log_le_log (by nlinarith) (by nlinarith)
      unfold trunc
      split_ifs with hg
      · rcases le_total (V z) (L / 2) with x | x
        · rwa [min_eq_left x]
        · rw [min_eq_right x]; linarith
      · have := le_min (V_nonneg hz) (show 0 ≤ L / 2 by linarith)
        linarith
    have h3 : D ν (L / 2) * (Real.log 2 + Theta ν (L / 2)) ≤ tau ν (L / 2) := by
      have h2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
      rw [D, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      exact mul_le_mul_of_nonneg_left (by linarith) (tau_nonneg _)
    have h4 : tau ν (L / 2) ≤ K4 * tau ν (ww κ L) := by
      have := hq (L / 2) (by linarith)
      rw [show 4 * (L / 2) = 2 * L by ring] at this
      exact this.trans (mul_le_mul_of_nonneg_left (tau_anti h (by linarith)) hK4.le)
    refine (mul_le_mul_of_nonneg_left h1 hD0).trans (h3.trans (h4.trans ?_))
    exact mul_le_mul_of_nonneg_right (by have : 0 < 2 * Ke * K4 + K4 := (by positivity); linarith)
      htw.le
  · -- `l > L`, so `κ < 1/3`
    have hl4 : Real.log 4 ≤ l := by linarith
    have hel : (4:ℝ) ≤ 1 + 1 / κ := by
      have := Real.exp_le_exp.2 hl4
      rwa [Real.exp_log (by norm_num), hl, Real.exp_log (by positivity)] at this
    have hk3 : κ * 3 ≤ 1 := by
      have : (3:ℝ) ≤ 1 / κ := by linarith
      rw [le_div_iff₀ hk] at this; linarith
    set r := Real.sqrt κ with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 hk
    have hr2 : r ^ 2 = κ := Real.sq_sqrt hk.le
    have h1 : ∫ z, trunc κ L z ∂ν ≤ r + L / 2 * tau ν (l / 2) := by
      have e : r + L / 2 * tau ν (l / 2)
          = ∫ z, (r + {z | l / 2 < V z}.indicator (fun _ => L / 2) z) ∂ν := by
        rw [integral_add (integrable_const _) ((integrable_const _).indicator (meas_set _)),
          integral_indicator_const _ (meas_set _)]
        simp [tau, mul_comm]
      rw [e]
      refine integral_mono_ae hint
        ((integrable_const _).add ((integrable_const _).indicator (meas_set _))) ?_
      filter_upwards [h.nonneg] with z hz
      have hind : 0 ≤ {z | l / 2 < V z}.indicator (fun _ => L / 2) z :=
        indicator_nonneg (fun _ _ => by linarith) z
      unfold trunc
      split_ifs with hg
      · rcases le_or_gt (gg κ z) r with hgr | hgr
        · linarith
        · have h2 : r < κ * z := by
            have := Real.log_le_sub_one_of_pos (show 0 < 1 + κ * z by nlinarith)
            unfold gg at hgr; linarith
          have h3 : 1 < r * z := by
            rw [← hr2] at h2
            by_contra hc
            have := mul_le_mul_of_nonneg_left (not_lt.1 hc) hr0.le
            nlinarith
          have hmem : l / 2 < V z := by
            have h4 : 1 + 1 / κ < (1 + z) ^ 2 := by
              have h5 : 1 / κ < z ^ 2 := by
                rw [div_lt_iff₀ hk, ← hr2]; nlinarith
              nlinarith
            have := Real.log_lt_log (by positivity) h4
            rw [Real.log_pow, ← hl] at this
            unfold V; push_cast at this; linarith
          rw [indicator_of_mem (show z ∈ {z | l / 2 < V z} from hmem)]
          linarith
      · linarith
    have h2 : r ≤ 2 * Real.exp (-(l / 2)) := by
      have h3 : Real.exp l = 1 + 1 / κ := by rw [hl, Real.exp_log (by positivity)]
      have h4 : κ * Real.exp l = κ + 1 := by rw [h3]; field_simp
      have h5 : Real.exp (-(l / 2)) ^ 2 * Real.exp l = 1 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        rw [show -(l / 2) + -(l / 2) + l = 0 by ring, Real.exp_zero]
      have h6 : r ^ 2 ≤ (2 * Real.exp (-(l / 2))) ^ 2 := by
        refine le_of_mul_le_mul_right ?_ (Real.exp_pos l)
        rw [hr2, h4, mul_pow, mul_assoc, h5]; linarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h6
    have h3 : D ν (L / 2) * (r + L / 2 * tau ν (l / 2)) ≤ r + tau ν (l / 2) := by
      have h4 := D_mul_le_one h (x := L / 2) (by linarith)
      rw [mul_add, ← mul_assoc]
      refine add_le_add (mul_le_of_le_one_left hr0.le hD1) ?_
      exact mul_le_of_le_one_left (tau_nonneg _) h4
    have h5 : tau ν (l / 2) ≤ K4 * tau ν (ww κ L) := by
      have := hq (l / 2) (by linarith)
      rw [show 4 * (l / 2) = 2 * l by ring] at this
      exact this.trans (mul_le_mul_of_nonneg_left (tau_anti h (by linarith)) hK4.le)
    have h6 : r ≤ 2 * Ke * K4 * tau ν (ww κ L) := by
      have h7 := he l hl4
      have h8 : tau ν l ≤ tau ν (l / 2) := tau_anti h (by linarith)
      calc r ≤ 2 * (Ke * tau ν l) := h2.trans (by linarith)
        _ ≤ 2 * (Ke * (K4 * tau ν (ww κ L))) := by
              have := h8.trans h5
              gcongr
        _ = _ := by ring
    refine (mul_le_mul_of_nonneg_left h1 hD0).trans (h3.trans ?_)
    nlinarith [mul_nonneg hK4.le htw.le]

/-! ## The market -/

/-- A marked point process on `(0,1]` with time intensity `dt/t` and marks `-1/2` or `Z`,
described by the properties the proof uses. `pred` is the predictable σ-algebra. -/
structure Market (Ω : Type*) [mΩ : MeasurableSpace Ω] (ν : Measure ℝ) where
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  pred : MeasurableSpace (Ω × ℝ)
  pred_le : pred ≤ Prod.instMeasurableSpace
  J : Ω → Set ℕ
  T : Ω → ℕ → ℝ
  Y : Ω → ℕ → ℝ
  J_meas : ∀ n, MeasurableSet {ω | n ∈ J ω}
  T_meas : ∀ n, Measurable fun ω => T ω n
  Y_meas : ∀ n, Measurable fun ω => Y ω n
  T_mem : ∀ ω, ∀ n ∈ J ω, T ω n ∈ Ioc (0:ℝ) 1
  fin : ∀ ω s, 0 < s → {n | n ∈ J ω ∧ s < T ω n}.Finite
  inj : ∀ ω, InjOn (T ω) (J ω)
  marks : ∀ ω, ∀ n ∈ J ω, Y ω n = -(1/2) ∨ 0 ≤ Y ω n
  /-- time is predictable -/
  time_pred : Measurable[pred] (Prod.snd : Ω × ℝ → ℝ)
  /-- the time integral of a predictable process is predictable -/
  integral_pred : ∀ g : Ω × ℝ → ℝ≥0∞, Measurable[pred] g →
    Measurable[pred] fun x => ∫⁻ u in Ioc (0:ℝ) x.2, g (x.1, u)
  /-- sums over strictly earlier jumps are predictable -/
  past_pred : ∀ f : (Ω × ℝ) × ℝ → ℝ≥0∞, Measurable[pred.prod inferInstance] f →
    Measurable[pred] fun x => ∑' n,
      {n | n ∈ J x.1 ∧ T x.1 n < x.2}.indicator (fun n => f ((x.1, T x.1 n), Y x.1 n)) n
  /-- compensation formula for predictable integrands (proved for the market built in `Build`) -/
  comp : ∀ f : (Ω × ℝ) × ℝ → ℝ≥0∞, Measurable[pred.prod inferInstance] f →
    ∫⁻ ω, ∑' n, (J ω).indicator (fun n => f ((ω, T ω n), Y ω n)) n ∂μ
      = ∫⁻ ω, (∫⁻ s in Ioc (0:ℝ) 1, ENNReal.ofReal s⁻¹ *
          (2⁻¹ * f ((ω, s), -(1/2)) + 2⁻¹ * ∫⁻ z, f ((ω, s), z) ∂ν)) ∂μ

namespace Market

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure ℝ} (M : Market Ω ν)

/-- sum of `f` over the jumps -/
noncomputable def jsum (f : (Ω × ℝ) × ℝ → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  ∑' n, (M.J ω).indicator (fun n => f ((ω, M.T ω n), M.Y ω n)) n

/-- the compensator density -/
noncomputable def lam (_M : Market Ω ν) (f : (Ω × ℝ) × ℝ → ℝ≥0∞) (x : Ω × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal x.2⁻¹ * (2⁻¹ * f (x, -(1/2)) + 2⁻¹ * ∫⁻ z, f (x, z) ∂ν)

lemma lam_meas (hp : IsProbabilityMeasure ν) {f : (Ω × ℝ) × ℝ → ℝ≥0∞}
    (hf : Measurable[M.pred.prod inferInstance] f) : Measurable[M.pred] (M.lam f) := by
  let := M.pred
  have h1 := M.time_pred
  have h2 : Measurable fun x : Ω × ℝ => ∫⁻ z, f (x, z) ∂ν := hf.lintegral_prod_right'
  have h3 : Measurable fun x : Ω × ℝ => f (x, -(1/2)) := hf.comp measurable_prodMk_right
  unfold lam
  fun_prop

/-- the predictable σ-algebra is finer than the product one -/
lemma to_prod {g : Ω × ℝ → ℝ≥0∞} (hg : Measurable[M.pred] g) : Measurable g :=
  hg.mono M.pred_le le_rfl

lemma to_prod' {f : (Ω × ℝ) × ℝ → ℝ≥0∞} (hf : Measurable[M.pred.prod inferInstance] f) :
    Measurable f :=
  hf.mono (sup_le_sup (MeasurableSpace.comap_mono M.pred_le) le_rfl) le_rfl

lemma jsum_meas {f : (Ω × ℝ) × ℝ → ℝ≥0∞} (hf : Measurable[M.pred.prod inferInstance] f) :
    Measurable (M.jsum f) := by
  classical
  unfold jsum
  refine Measurable.tsum fun n => ?_
  have e : (fun ω => (M.J ω).indicator (fun n => f ((ω, M.T ω n), M.Y ω n)) n)
      = {ω | n ∈ M.J ω}.indicator (fun ω => f ((ω, M.T ω n), M.Y ω n)) := by
    funext ω; simp [indicator_apply]
  rw [e]
  refine Measurable.indicator ?_ (M.J_meas n)
  exact (M.to_prod' hf).comp ((measurable_id.prodMk (M.T_meas n)).prodMk (M.Y_meas n))

/-- deterministic: the integral of a density while its own integral is at most `N` -/
lemma lintegral_cut {l : ℝ → ℝ≥0∞} (N : ℝ≥0∞) :
    ∫⁻ s in Ioc (0:ℝ) 1, {s | ∫⁻ u in Ioc (0:ℝ) s, l u ≤ N}.indicator l s ≤ N := by
  classical
  set S := {s : ℝ | ∫⁻ u in Ioc (0:ℝ) s, l u ≤ N} with hS
  have down : ∀ a b, a ≤ b → b ∈ S → a ∈ S := fun a b hab hb =>
    (lintegral_mono_set (Ioc_subset_Ioc_right hab)).trans hb
  have hSm : MeasurableSet S := by
    refine OrdConnected.measurableSet ⟨fun x _ y hy z hz => down z y hz.2 hy⟩
  rw [lintegral_indicator hSm, Measure.restrict_restrict hSm]
  set A := S ∩ Ioc (0:ℝ) 1 with hA
  rcases A.eq_empty_or_nonempty with hAe | hAne
  · simp [hAe]
  have hbdd : BddAbove A := ⟨1, fun x hx => hx.2.2⟩
  set m := sSup A with hm
  have hsub : A ⊆ Ioc 0 m := fun x hx => ⟨hx.2.1, le_csSup hbdd hx⟩
  refine (lintegral_mono_set hsub).trans ?_
  have hm0 : 0 < m := by
    obtain ⟨x, hx⟩ := hAne
    exact lt_of_lt_of_le hx.2.1 (le_csSup hbdd hx)
  rw [← setLIntegral_congr (Ioo_ae_eq_Ioc (μ := volume) (a := 0) (b := m))]
  obtain ⟨u, humono, hult, hulim⟩ := exists_seq_strictMono_tendsto' hm0
  have hU : Ioo 0 m = ⋃ k, Ioc 0 (u k) := by
    ext x
    simp only [mem_Ioo, mem_iUnion, mem_Ioc]
    constructor
    · rintro ⟨hx0, hxm⟩
      obtain ⟨k, hk⟩ := (hulim.eventually (lt_mem_nhds hxm)).exists
      exact ⟨k, hx0, hk.le⟩
    · rintro ⟨k, hx0, hk⟩
      exact ⟨hx0, lt_of_le_of_lt hk (hult k).2⟩
  have hdir : Directed (· ⊆ ·) fun k => Ioc 0 (u k) :=
    Monotone.directed_le fun a b hab => Ioc_subset_Ioc_right (humono.monotone hab)
  rw [hU, setLIntegral_iUnion_of_directed _ hdir]
  refine iSup_le fun k => ?_
  obtain ⟨x, hx, hux⟩ := exists_lt_of_lt_csSup hAne (hult k).2
  exact down _ _ hux.le hx.1

/-- If the compensator is finite, the jump sum is finite. -/
lemma jsum_finite (hν : Law ν) {f : (Ω × ℝ) × ℝ → ℝ≥0∞}
    (hf : Measurable[M.pred.prod inferInstance] f) :
    ∀ᵐ ω ∂M.μ, (∫⁻ s in Ioc (0:ℝ) 1, M.lam f (ω, s)) < ∞ → M.jsum f ω < ∞ := by
  classical
  have := M.prob
  have hl := M.lam_meas hν.prob hf
  set Lm : Ω × ℝ → ℝ≥0∞ := fun x => ∫⁻ u in Ioc (0:ℝ) x.2, M.lam f (x.1, u) with hLm
  have hLm' : Measurable[M.pred] Lm := M.integral_pred _ hl
  have main : ∀ N : ℕ, ∀ᵐ ω ∂M.μ,
      M.jsum (({x : Ω × ℝ | Lm x ≤ N} ×ˢ univ).indicator f) ω < ∞ := by
    intro N
    set fN := ({x : Ω × ℝ | Lm x ≤ N} ×ˢ (univ : Set ℝ)).indicator f with hfN
    have hfm : Measurable[M.pred.prod inferInstance] fN := by
      let := M.pred
      exact hf.indicator ((hLm' measurableSet_Iic).prod MeasurableSet.univ)
    have e : ∀ ω s, M.lam fN (ω, s)
        = {s | ∫⁻ u in Ioc (0:ℝ) s, M.lam f (ω, u) ≤ N}.indicator
            (fun s => M.lam f (ω, s)) s := by
      intro ω s
      by_cases hs : Lm (ω, s) ≤ N
      · rw [indicator_of_mem (show s ∈ {s | ∫⁻ u in Ioc (0:ℝ) s, M.lam f (ω, u) ≤ N} from hs)]
        simp [lam, hfN, hs]
      · rw [indicator_of_notMem (show s ∉ {s | ∫⁻ u in Ioc (0:ℝ) s, M.lam f (ω, u) ≤ N} from hs)]
        simp [lam, hfN, hs]
    refine ae_lt_top (M.jsum_meas hfm) (ne_of_lt ?_)
    have h1 : ∫⁻ ω, M.jsum fN ω ∂M.μ ≤ N := by
      have h2 : ∫⁻ ω, M.jsum fN ω ∂M.μ
          = ∫⁻ ω, (∫⁻ s in Ioc (0:ℝ) 1, M.lam fN (ω, s)) ∂M.μ := M.comp fN hfm
      rw [h2]
      refine (lintegral_mono (g := fun _ => (N : ℝ≥0∞)) fun ω => ?_).trans (by simp)
      simp only [e]
      exact lintegral_cut N
    exact h1.trans_lt (ENNReal.natCast_lt_top N)
  filter_upwards [ae_all_iff.2 main] with ω hω hfin
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hfin.ne
  refine lt_of_le_of_lt (le_of_eq ?_) (hω N)
  refine tsum_congr fun n => ?_
  by_cases hn : n ∈ M.J ω
  · have : Lm (ω, M.T ω n) ≤ N :=
      (lintegral_mono_set (Ioc_subset_Ioc_right (M.T_mem ω n hn).2)).trans hN.le
    simp [hn, this]
  · simp [hn]

/-- For a counting sum (values 0 or 1): finitely many events give a finite compensator. -/
lemma comp_finite (hν : Law ν) {f : (Ω × ℝ) × ℝ → ℝ≥0∞}
    (hf : Measurable[M.pred.prod inferInstance] f) (h01 : ∀ p, f p = 0 ∨ f p = 1)
    (hfin : ∀ ω, M.jsum f ω < ∞) :
    ∀ᵐ ω ∂M.μ, (∫⁻ s in Ioc (0:ℝ) 1, M.lam f (ω, s)) < ∞ := by
  classical
  have := M.prob
  set B : Ω × ℝ → ℝ≥0∞ := fun x => ∑' n,
    {n | n ∈ M.J x.1 ∧ M.T x.1 n < x.2}.indicator
      (fun n => f ((x.1, M.T x.1 n), M.Y x.1 n)) n with hB
  have hBm : Measurable[M.pred] B := M.past_pred f hf
  have main : ∀ N : ℕ, ∀ᵐ ω ∂M.μ,
      (∫⁻ s in Ioc (0:ℝ) 1, M.lam (({x : Ω × ℝ | B x < N} ×ˢ univ).indicator f) (ω, s)) < ∞ := by
    intro N
    set fN := ({x : Ω × ℝ | B x < N} ×ˢ (univ : Set ℝ)).indicator f with hfN
    have hfm : Measurable[M.pred.prod inferInstance] fN := by
      let := M.pred
      exact hf.indicator ((hBm measurableSet_Iio).prod MeasurableSet.univ)
    have hcount : ∀ ω, M.jsum fN ω ≤ N := by
      intro ω
      refine ENNReal.summable.tsum_le_of_sum_le fun F => ?_
      set a : ℕ → ℝ≥0∞ := fun n =>
        (M.J ω).indicator (fun n => f ((ω, M.T ω n), M.Y ω n)) n with ha
      set E := F.filter fun n => n ∈ M.J ω ∧ fN ((ω, M.T ω n), M.Y ω n) = 1 with hE
      have h1 : (∑ n ∈ F, (M.J ω).indicator (fun n => fN ((ω, M.T ω n), M.Y ω n)) n)
          = E.card := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases hn : n ∈ M.J ω
        · have : fN ((ω, M.T ω n), M.Y ω n) = 0 ∨ fN ((ω, M.T ω n), M.Y ω n) = 1 := by
            rw [hfN, indicator_apply]
            split_ifs with hc
            exacts [h01 _, Or.inl rfl]
          rcases this with h | h <;> simp [hn, h]
        · simp [hn]
      rw [h1, Nat.cast_le]
      rcases E.eq_empty_or_nonempty with h0 | hne
      · simp [h0]
      obtain ⟨m, hmE, hmax⟩ := E.exists_max_image (M.T ω) hne
      have hm := (Finset.mem_filter.1 hmE).2
      have hBm' : B (ω, M.T ω m) < N := by
        by_contra hc
        have : fN ((ω, M.T ω m), M.Y ω m) = 0 := by
          rw [hfN]; exact indicator_of_notMem (by simp [hc]) _
        rw [this] at hm; exact zero_ne_one hm.2
      have h2 : ((E.erase m).card : ℝ≥0∞) ≤ B (ω, M.T ω m) := by
        have h3 : ((E.erase m).card : ℝ≥0∞) = ∑ n ∈ E.erase m,
            {n | n ∈ M.J ω ∧ M.T ω n < M.T ω m}.indicator
              (fun n => f ((ω, M.T ω n), M.Y ω n)) n := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          refine Finset.sum_congr rfl fun n hn => ?_
          obtain ⟨hne', hnE⟩ := Finset.mem_erase.1 hn
          have hn' := (Finset.mem_filter.1 hnE).2
          have hlt : M.T ω n < M.T ω m :=
            lt_of_le_of_ne (hmax n hnE) fun heq => hne' (M.inj ω hn'.1 hm.1 heq)
          have hf1 : f ((ω, M.T ω n), M.Y ω n) = 1 := by
            have := hn'.2
            rw [hfN, indicator_apply] at this
            split_ifs at this
            exacts [this, absurd this zero_ne_one]
          rw [indicator_of_mem (show n ∈ {n | n ∈ M.J ω ∧ M.T ω n < M.T ω m} from ⟨hn'.1, hlt⟩),
            hf1, Nat.cast_one]
        rw [h3]
        exact ENNReal.sum_le_tsum _
      have h4 : ((E.erase m).card : ℝ≥0∞) < N := h2.trans_lt hBm'
      have h5 := Nat.cast_lt.1 h4
      rw [Finset.card_erase_of_mem hmE] at h5
      omega
    have h1 : ∫⁻ ω, (∫⁻ s in Ioc (0:ℝ) 1, M.lam fN (ω, s)) ∂M.μ ≤ N := by
      have h2 : ∫⁻ ω, M.jsum fN ω ∂M.μ
          = ∫⁻ ω, (∫⁻ s in Ioc (0:ℝ) 1, M.lam fN (ω, s)) ∂M.μ := M.comp fN hfm
      rw [← h2]
      exact (lintegral_mono hcount).trans (by simp)
    have hm : Measurable fun ω => ∫⁻ s in Ioc (0:ℝ) 1, M.lam fN (ω, s) :=
      (M.to_prod (M.lam_meas hν.prob hfm)).lintegral_prod_right'
    exact ae_lt_top hm (ne_of_lt (h1.trans_lt (ENNReal.natCast_lt_top N)))
  filter_upwards [ae_all_iff.2 main] with ω hω
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (hfin ω).ne
  have e : ∀ s, M.lam (({x : Ω × ℝ | B x < N} ×ˢ univ).indicator f) (ω, s) = M.lam f (ω, s) := by
    intro s
    have : B (ω, s) < N := by
      refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => ?_) hN
      refine indicator_apply_le' (fun h => ?_) (fun _ => zero_le)
      rw [indicator_of_mem h.1]
    simp [lam, this]
  simpa only [e] using hω N

/-- an integrand whose compensator vanishes a.e. never sees a jump -/
lemma no_jump (hν : Law ν) {f : (Ω × ℝ) × ℝ → ℝ≥0∞}
    (hf : Measurable[M.pred.prod inferInstance] f)
    (h0 : ∀ᵐ ω ∂M.μ, ∀ᵐ s ∂(volume.restrict (Ioc (0:ℝ) 1)), M.lam f (ω, s) = 0) :
    ∀ᵐ ω ∂M.μ, M.jsum f ω = 0 := by
  have h1 : ∫⁻ ω, M.jsum f ω ∂M.μ = 0 := by
    have h2 : ∫⁻ ω, M.jsum f ω ∂M.μ
        = ∫⁻ ω, (∫⁻ s in Ioc (0:ℝ) 1, M.lam f (ω, s)) ∂M.μ := M.comp f hf
    rw [h2]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h0] with ω hω
    rw [lintegral_congr_ae hω, lintegral_zero]
  exact (lintegral_eq_zero_iff (M.jsum_meas hf)).1 h1

/-! ### Strategies -/

/-- `C = H.X` for an admissible `H`. `d = H δ` (predictable), `Cm` the left limit of `C`.
`incr` is the integral on `(s,t]`, a finite sum; `right0` is right continuity at time 0. -/
structure Strategy where
  C : Ω → ℝ → ℝ
  Cm : Ω × ℝ → ℝ
  d : Ω × ℝ → ℝ
  Cm_pred : Measurable[M.pred] Cm
  d_pred : Measurable[M.pred] d
  C0 : ∀ ω, C ω 0 = 0
  nonneg : ∀ ω, ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ C ω t
  right0 : ∀ ω, Tendsto (C ω) (𝓝[>] 0) (𝓝 0)
  incr : ∀ ω s t, 0 < s → s ≤ t → t ≤ 1 → ∀ S : Finset ℕ,
    (∀ n, n ∈ S ↔ n ∈ M.J ω ∧ M.T ω n ∈ Ioc s t) →
    C ω t - C ω s = ∑ n ∈ S, d (ω, M.T ω n) * M.Y ω n
  left : ∀ ω, ∀ t ∈ Ioc (0:ℝ) 1, Tendsto (C ω) (𝓝[<] t) (𝓝 (Cm (ω, t)))

variable {M}

lemma fin_Ioc (ω : Ω) {s t : ℝ} (hs : 0 < s) : {n | n ∈ M.J ω ∧ M.T ω n ∈ Ioc s t}.Finite :=
  (M.fin ω s hs).subset fun _ h => ⟨h.1, h.2.1⟩

/-- just before `t` there is no jump: the left limit is a value of `C` -/
lemma left_value (H : M.Strategy) (ω : Ω) {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ 1) :
    ∃ u ∈ Ico s t, H.Cm (ω, t) = H.C ω u ∧
      (∀ n ∈ M.J ω, M.T ω n ∈ Ioo u t → False) := by
  classical
  set A := (fin_Ioc (M := M) ω (t := t) hs).toFinset.filter (fun n => M.T ω n < t) with hA
  obtain ⟨u, hsu, hut, hu⟩ : ∃ u, s ≤ u ∧ u < t ∧ ∀ n ∈ A, M.T ω n ≤ u := by
    rcases A.eq_empty_or_nonempty with h0 | hne
    · exact ⟨s, le_rfl, hst, by simp [h0]⟩
    obtain ⟨m, hm, hmax⟩ := A.exists_max_image (M.T ω) hne
    refine ⟨max s (M.T ω m), le_max_left _ _, max_lt hst (Finset.mem_filter.1 hm).2,
      fun n hn => le_max_of_le_right (hmax n hn)⟩
  have hno : ∀ n ∈ M.J ω, M.T ω n ∈ Ioo u t → False := by
    intro n hn h
    have : n ∈ A := by
      simp only [hA, Finset.mem_filter, Set.Finite.mem_toFinset, mem_setOf_eq]
      exact ⟨⟨hn, lt_of_le_of_lt hsu h.1, h.2.le⟩, h.2⟩
    exact absurd (hu n this) (not_le.2 h.1)
  refine ⟨u, ⟨hsu, hut⟩, ?_, hno⟩
  have hconst : H.C ω =ᶠ[𝓝[<] t] fun _ => H.C ω u := by
    filter_upwards [Ioo_mem_nhdsLT hut] with v hv
    have := H.incr ω u v (hs.trans_le hsu) hv.1.le (hv.2.le.trans ht) ∅ (by
      intro n
      simp only [Finset.notMem_empty, false_iff]
      rintro ⟨hn, h⟩
      exact hno n hn ⟨h.1, lt_of_le_of_lt h.2 hv.2⟩)
    simp only [Finset.sum_empty] at this
    linarith
  exact tendsto_nhds_unique (H.left ω t ⟨hs.trans hst, ht⟩)
    (tendsto_const_nhds.congr' hconst.symm)

/-- the value at a jump -/
lemma jump_value (H : M.Strategy) (ω : Ω) {n : ℕ} (hn : n ∈ M.J ω) :
    H.C ω (M.T ω n) = H.Cm (ω, M.T ω n) + H.d (ω, M.T ω n) * M.Y ω n := by
  classical
  have hT := M.T_mem ω n hn
  obtain ⟨u, hu, he, hno⟩ :=
    left_value H ω (s := M.T ω n / 2) (t := M.T ω n) (by linarith [hT.1]) (by linarith [hT.1]) hT.2
  have := H.incr ω u (M.T ω n) (lt_of_lt_of_le (by linarith [hT.1]) hu.1) hu.2.le hT.2 {n} (by
    intro k
    rw [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨hn, hu.2, le_rfl⟩
    · rintro ⟨hk, h⟩
      rcases lt_or_eq_of_le h.2 with x | x
      · exact (hno k hk ⟨h.1, x⟩).elim
      · exact M.inj ω hk hn x)
  rw [Finset.sum_singleton] at this
  rw [he]; linarith

/-- induction over the finitely many jumps of `(s,t]` -/
lemma induct (H : M.Strategy) (ω : Ω) {s : ℝ} (hs : 0 < s) (e : ℕ → ℝ) (Q : ℝ → ℝ → Prop) :
    ∀ (S : Finset ℕ) (t : ℝ), s ≤ t → t ≤ 1 →
      (∀ n, n ∈ S ↔ n ∈ M.J ω ∧ M.T ω n ∈ Ioc s t) →
      Q (H.C ω s) 0 →
      (∀ n ∈ S, ∀ a, (∃ u ∈ Ico s (M.T ω n), H.Cm (ω, M.T ω n) = H.C ω u) →
        Q (H.Cm (ω, M.T ω n)) a → Q (H.C ω (M.T ω n)) (a + e n)) →
      Q (H.C ω t) (∑ n ∈ S, e n) := by
  classical
  intro S
  induction S using Finset.strongInduction with
  | _ S ih =>
    intro t hst ht hS h0 hstep
    rcases S.eq_empty_or_nonempty with rfl | hne
    · have := H.incr ω s t hs hst ht ∅ hS
      simp only [Finset.sum_empty] at this ⊢
      rw [show H.C ω t = H.C ω s by linarith]
      exact h0
    obtain ⟨m, hm, hmax⟩ := S.exists_max_image (M.T ω) hne
    have hm' := (hS m).1 hm
    have hsm : s < M.T ω m := hm'.2.1
    have hm1 : M.T ω m ≤ 1 := hm'.2.2.trans ht
    obtain ⟨u, hu, he, hno⟩ := left_value H ω hs hsm hm1
    have hS' : ∀ n, n ∈ S.erase m ↔ n ∈ M.J ω ∧ M.T ω n ∈ Ioc s u := by
      intro n
      rw [Finset.mem_erase, hS]
      constructor
      · rintro ⟨hne', hn, h⟩
        have hlt : M.T ω n < M.T ω m :=
          lt_of_le_of_ne (hmax n ((hS n).2 ⟨hn, h⟩)) fun x => hne' (M.inj ω hn hm'.1 x)
        refine ⟨hn, h.1, ?_⟩
        by_contra hc
        exact hno n hn ⟨not_le.1 hc, hlt⟩
      · rintro ⟨hn, h⟩
        refine ⟨?_, hn, h.1, (h.2.trans hu.2.le).trans hm'.2.2⟩
        rintro rfl
        exact absurd h.2 (not_le.2 hu.2)
    have hu' := ih (S.erase m) (Finset.erase_ssubset hm) u hu.1 (hu.2.le.trans hm1) hS' h0
      (fun n hn => hstep n (Finset.mem_of_mem_erase hn))
    rw [← he] at hu'
    have h2 := hstep m hm _ ⟨u, hu, he⟩ hu'
    rw [Finset.sum_erase_add _ _ hm] at h2
    have h3 := H.incr ω (M.T ω m) t (hs.trans hsm) hm'.2.2 ht ∅ (by
      intro n
      simp only [Finset.notMem_empty, false_iff]
      rintro ⟨hn, h⟩
      have := hmax n ((hS n).2 ⟨hn, hsm.trans h.1, h.2⟩)
      exact absurd this (not_le.2 h.1))
    simp only [Finset.sum_empty] at h3
    rw [show H.C ω t = H.C ω (M.T ω m) by linarith]
    exact h2

/-! ### Theorem 1 -/

/-- `0 ≤ d ≤ 2 C₋` -/
def Good (H : M.Strategy) (x : Ω × ℝ) : Prop := 0 ≤ H.d x ∧ H.d x ≤ 2 * H.Cm x

lemma good_ae (hν : Law ν) (H : M.Strategy) :
    ∀ᵐ ω ∂M.μ, ∀ᵐ s ∂(volume.restrict (Ioc (0:ℝ) 1)), Good H (ω, s) := by
  classical
  have := hν.prob
  set S : Set ((Ω × ℝ) × ℝ) :=
    {p | p.1.2 ∈ Ioc (0:ℝ) 1 ∧ H.Cm p.1 + H.d p.1 * p.2 < 0} with hS
  have hSm : MeasurableSet[M.pred.prod inferInstance] S := by
    let := M.pred
    have h1 := M.time_pred
    have h2 := H.Cm_pred
    have h3 := H.d_pred
    rw [hS, setOf_and]
    refine MeasurableSet.inter ?_ ?_
    · exact (h1.comp measurable_fst) measurableSet_Ioc
    · exact measurableSet_lt (by fun_prop) measurable_const
  set f : (Ω × ℝ) × ℝ → ℝ≥0∞ := S.indicator 1 with hf
  have hfm : Measurable[M.pred.prod inferInstance] f := by
    let := M.pred
    exact measurable_one.indicator hSm
  have h0 : ∫⁻ ω, M.jsum f ω ∂M.μ = 0 := by
    refine (lintegral_congr fun ω => ?_).trans lintegral_zero
    refine ENNReal.tsum_eq_zero.2 fun n => ?_
    by_cases hn : n ∈ M.J ω
    · rw [indicator_of_mem hn]
      refine indicator_of_notMem (fun hm => ?_) _
      have h1 := jump_value H ω hn
      have h2 := H.nonneg ω _ (Ioc_subset_Icc_self (M.T_mem ω n hn))
      have := hm.2
      simp only at this
      linarith
    · rw [indicator_of_notMem hn]
  have h1 : ∫⁻ ω, (∫⁻ s in Ioc (0:ℝ) 1, M.lam f (ω, s)) ∂M.μ = 0 := by
    have h2 : ∫⁻ ω, M.jsum f ω ∂M.μ
        = ∫⁻ ω, (∫⁻ s in Ioc (0:ℝ) 1, M.lam f (ω, s)) ∂M.μ := M.comp f hfm
    rw [← h2, h0]
  have hlm := M.to_prod (M.lam_meas hν.prob hfm)
  have hm : Measurable fun ω => ∫⁻ s in Ioc (0:ℝ) 1, M.lam f (ω, s) := hlm.lintegral_prod_right'
  filter_upwards [(lintegral_eq_zero_iff hm).1 h1] with ω hω
  have h3 := (lintegral_eq_zero_iff (hlm.comp measurable_prodMk_left)).1 hω
  filter_upwards [h3, ae_restrict_mem measurableSet_Ioc] with s hs hsI
  have hs' : ENNReal.ofReal s⁻¹ ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact inv_pos.2 hsI.1
  have h4 : 2⁻¹ * f ((ω, s), -(1/2)) + 2⁻¹ * ∫⁻ z, f ((ω, s), z) ∂ν = 0 :=
    (mul_eq_zero.1 hs).resolve_left hs'
  obtain ⟨hdn, hup⟩ := add_eq_zero.1 h4
  have h2' : (2:ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (by simp)
  replace hdn := (mul_eq_zero.1 hdn).resolve_left h2'
  replace hup := (mul_eq_zero.1 hup).resolve_left h2'
  have hle : H.d (ω, s) ≤ 2 * H.Cm (ω, s) := by
    by_contra hc
    have : ((ω, s), -(1/2 : ℝ)) ∈ S := ⟨hsI, by simp only; linarith [not_le.1 hc]⟩
    rw [hf, indicator_of_mem this] at hdn
    exact one_ne_zero hdn
  refine ⟨?_, hle⟩
  by_contra hc
  have hd : H.d (ω, s) < 0 := not_le.1 hc
  set a := H.Cm (ω, s) / (- H.d (ω, s)) with ha
  have h5 : ∀ᵐ z ∂ν, ¬ Real.log (1 + |a|) < V z := by
    have h6 : ∀ᵐ z ∂ν, f ((ω, s), z) = 0 :=
      (lintegral_eq_zero_iff ((M.to_prod' hfm).comp measurable_prodMk_left)).1 hup
    filter_upwards [h6, hν.nonneg] with z hz hz0 hlt
    have h7 : |a| < z := by
      have := (Real.log_lt_log_iff (by positivity) (by linarith : (0:ℝ) < 1 + z)).1 hlt
      linarith
    have h8 : a < z := lt_of_le_of_lt (le_abs_self _) h7
    rw [ha, div_lt_iff₀ (by linarith)] at h8
    have : ((ω, s), z) ∈ S := ⟨hsI, by simp only; nlinarith⟩
    rw [hf, indicator_of_mem this] at hz
    exact one_ne_zero hz
  have h9 := tau_pos hν (Real.log (1 + |a|))
  have h10 : tau ν (Real.log (1 + |a|)) = 0 := by
    rw [tau, measureReal_eq_zero_iff]
    rw [ae_iff] at h5
    simpa using h5
  linarith

lemma good_jumps (hν : Law ν) (H : M.Strategy) :
    ∀ᵐ ω ∂M.μ, ∀ n ∈ M.J ω, Good H (ω, M.T ω n) := by
  classical
  have := hν.prob
  set S : Set ((Ω × ℝ) × ℝ) := {p | ¬ Good H p.1} with hS
  have hSm : MeasurableSet[M.pred.prod inferInstance] S := by
    let := M.pred
    have h2 := H.Cm_pred
    have h3 := H.d_pred
    have hG : MeasurableSet {x : Ω × ℝ | Good H x} :=
      (measurableSet_le measurable_const h3).inter (measurableSet_le h3 (by fun_prop))
    exact measurable_fst hG.compl
  set f : (Ω × ℝ) × ℝ → ℝ≥0∞ := S.indicator 1 with hf
  have hfm : Measurable[M.pred.prod inferInstance] f := by
    let := M.pred
    exact measurable_one.indicator hSm
  have h0 := M.no_jump hν hfm (by
    filter_upwards [good_ae hν H] with ω hω
    filter_upwards [hω] with s hs
    have : ∀ z, f ((ω, s), z) = 0 := fun z => indicator_of_notMem (fun h : ¬ Good H (ω, s) => h hs) _
    simp [lam, this])
  filter_upwards [h0] with ω hω n hn
  by_contra hc
  have := ENNReal.tsum_eq_zero.1 hω n
  rw [indicator_of_mem hn, hf,
    indicator_of_mem (show ((ω, M.T ω n), M.Y ω n) ∈ S from hc)] at this
  exact one_ne_zero this

/-- step 1: the compensator of the jumps of `C` larger than 1 is finite -/
lemma step1 (hν : Law ν) (H : M.Strategy) :
    ∀ᵐ ω ∂M.μ, (∫⁻ s in Ioc (0:ℝ) 1, ENNReal.ofReal s⁻¹ *
      (if 0 < H.d (ω, s) then ENNReal.ofReal (tau ν (Real.log (1 + 1 / H.d (ω, s))))
        else 0)) < ∞ := by
  classical
  have := hν.prob
  set S : Set ((Ω × ℝ) × ℝ) :=
    {p | p.1.2 ∈ Ioc (0:ℝ) 1 ∧ 0 ≤ p.2 ∧ 1 < H.d p.1 * p.2} with hS
  have hSm : MeasurableSet[M.pred.prod inferInstance] S := by
    let := M.pred
    have h1 := M.time_pred
    have h3 := H.d_pred
    rw [hS, setOf_and, setOf_and]
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
    · exact (h1.comp measurable_fst) measurableSet_Ioc
    · exact measurableSet_le measurable_const measurable_snd
    · exact measurableSet_lt measurable_const (by fun_prop)
  set f : (Ω × ℝ) × ℝ → ℝ≥0∞ := S.indicator 1 with hf
  have hfm : Measurable[M.pred.prod inferInstance] f := by
    let := M.pred
    exact measurable_one.indicator hSm
  have h01 : ∀ p, f p = 0 ∨ f p = 1 := fun p => by
    by_cases hp : p ∈ S
    · exact Or.inr (indicator_of_mem hp _)
    · exact Or.inl (indicator_of_notMem hp _)
  have hfin : ∀ ω, M.jsum f ω < ∞ := by
    intro ω
    have h1 : ∀ᶠ v in 𝓝[>] (0:ℝ), H.C ω v < 1 :=
      (H.right0 ω).eventually (gt_mem_nhds one_pos)
    obtain ⟨r, hr0, hr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
    have hr0' : 0 < r := hr0
    set A := (M.fin ω (r/2) (by linarith)).toFinset with hA
    have h2 : ∀ n, n ∉ A → (M.J ω).indicator (fun n => f ((ω, M.T ω n), M.Y ω n)) n = 0 := by
      intro n hnA
      by_cases hn : n ∈ M.J ω
      · rw [indicator_of_mem hn]
        refine indicator_of_notMem (fun hm => ?_) _
        have hT := M.T_mem ω n hn
        have hTr : M.T ω n ≤ r / 2 := by
          by_contra hc
          exact hnA (by simp [hA, hn, not_le.1 hc])
        have h3 : H.C ω (M.T ω n) < 1 := hr ⟨hT.1, by linarith⟩
        obtain ⟨u, hu, he, _⟩ := left_value H ω (s := M.T ω n / 2) (t := M.T ω n)
          (by linarith [hT.1]) (by linarith [hT.1]) hT.2
        have h4 : 0 ≤ H.C ω u :=
          H.nonneg ω u ⟨by linarith [hu.1, hT.1], hu.2.le.trans hT.2⟩
        have h5 := jump_value H ω hn
        have := hm.2.2
        simp only at this
        linarith
      · rw [indicator_of_notMem hn]
    unfold jsum
    rw [tsum_eq_sum h2]
    refine ENNReal.sum_lt_top.2 fun n _ => ?_
    refine lt_of_le_of_lt (indicator_le_self' (fun _ _ => zero_le) n) ?_
    rcases h01 ((ω, M.T ω n), M.Y ω n) with h | h <;> simp [h]
  filter_upwards [M.comp_finite hν hfm h01 hfin, good_ae hν H] with ω hω hg
  have h2 : (∫⁻ s in Ioc (0:ℝ) 1, ENNReal.ofReal s⁻¹ *
      (if 0 < H.d (ω, s) then ENNReal.ofReal (tau ν (Real.log (1 + 1 / H.d (ω, s)))) else 0))
      ≤ ∫⁻ s in Ioc (0:ℝ) 1, 2 * M.lam f (ω, s) := by
    refine lintegral_mono_ae ?_
    filter_upwards [hg, ae_restrict_mem measurableSet_Ioc] with s hs hsI
    split_ifs with hd
    swap
    · simp
    have h3 : ENNReal.ofReal (tau ν (Real.log (1 + 1 / H.d (ω, s))))
        ≤ ∫⁻ z, f ((ω, s), z) ∂ν := by
      rw [tau, ofReal_measureReal, ← lintegral_indicator_one (meas_set _)]
      refine lintegral_mono_ae ?_
      filter_upwards [hν.nonneg] with z hz
      by_cases hz' : Real.log (1 + 1 / H.d (ω, s)) < V z
      swap
      · rw [indicator_of_notMem (show z ∉ {z | Real.log (1 + 1 / H.d (ω, s)) < V z} from hz')]
        exact zero_le
      have h4 : 1 / H.d (ω, s) < z := by
        have := (Real.log_lt_log_iff (by positivity) (by linarith : (0:ℝ) < 1 + z)).1 hz'
        linarith
      have h5 : ((ω, s), z) ∈ S :=
        ⟨hsI, hz, by simp only; rw [div_lt_iff₀ hd] at h4; linarith⟩
      rw [indicator_of_mem (show z ∈ {z | Real.log (1 + 1 / H.d (ω, s)) < V z} from hz'), hf,
        indicator_of_mem h5]
      simp
    unfold lam
    dsimp only
    rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    rw [mul_add, ← mul_assoc, ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul, one_mul]
    exact h3.trans le_add_self
  refine h2.trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top hω

open Classical in
/-- integrand of steps 2 and 4: 1 on a large up jump, else the decrease of `F(L)` -/
noncomputable def rfun (ν : Measure ℝ) (H : M.Strategy) (p : (Ω × ℝ) × ℝ) : ℝ≥0∞ :=
  if p.1.2 ∈ Ioc (0:ℝ) 1 ∧ 0 < H.Cm p.1 ∧ H.Cm p.1 ≤ 1/4 ∧ Good H p.1 ∧ 0 ≤ p.2 then
    if -Real.log (H.Cm p.1) / 2 < gg (H.d p.1 / H.Cm p.1) p.2 then 1
    else ENNReal.ofReal (F ν (-Real.log (H.Cm p.1))
          - F ν (-Real.log (H.Cm p.1) - gg (H.d p.1 / H.Cm p.1) p.2))
  else 0

lemma measurable_Theta (hν : Law ν) : Measurable (Theta ν) := by
  have := hν.prob
  have : StronglyMeasurable fun x => ∫ z, min (V z) x ∂ν :=
    StronglyMeasurable.integral_prod_right' (f := fun p : ℝ × ℝ => min (V p.2) p.1)
      ((measurable_V.comp measurable_snd).min measurable_fst).stronglyMeasurable
  exact this.measurable

lemma rfun_meas (hν : Law ν) (H : M.Strategy) :
    Measurable[M.pred.prod inferInstance] (rfun ν H) := by
  let := M.pred
  have h1 := M.time_pred
  have h2 := H.Cm_pred
  have h3 := H.d_pred
  have hF : Measurable (F ν) := by
    unfold F
    exact Real.measurable_log.comp (measurable_const.add (measurable_Theta hν))
  have hg : Measurable fun p : (Ω × ℝ) × ℝ => gg (H.d p.1 / H.Cm p.1) p.2 := by
    unfold gg; fun_prop
  have hL : Measurable fun p : (Ω × ℝ) × ℝ => -Real.log (H.Cm p.1) := by fun_prop
  have hG : MeasurableSet {x : Ω × ℝ | Good H x} :=
    (measurableSet_le measurable_const h3).inter (measurableSet_le h3 (by fun_prop))
  unfold rfun
  refine Measurable.ite ?_ (Measurable.ite ?_ measurable_const ?_) measurable_const
  · simp only [setOf_and]
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_
      (MeasurableSet.inter ?_ ?_)))
    · exact (h1.comp measurable_fst) measurableSet_Ioc
    · exact measurableSet_lt measurable_const (h2.comp measurable_fst)
    · exact measurableSet_le (h2.comp measurable_fst) measurable_const
    · exact measurable_fst hG
    · exact measurableSet_le measurable_const measurable_snd
  · exact measurableSet_lt (hL.div_const 2) hg
  · exact ((hF.comp hL).sub (hF.comp (hL.sub hg))).ennreal_ofReal

/-- steps 2 and 4: the sum of `rfun` over the jumps is finite -/
lemma rsum_finite (hν : Law ν) (H : M.Strategy) :
    ∀ᵐ ω ∂M.μ, M.jsum (rfun ν H) ω < ∞ := by
  classical
  have := hν.prob
  obtain ⟨K1, hK1, hlarge⟩ := large_prob hν
  obtain ⟨K2, hK2, h3⟩ := step3 hν
  filter_upwards [M.jsum_finite hν (rfun_meas hν H), step1 hν H] with ω hfin h1
  refine hfin ?_
  set K : ℝ≥0∞ := ENNReal.ofReal (K1 + K2) with hK
  have key : ∀ s ∈ Ioc (0:ℝ) 1, M.lam (rfun ν H) (ω, s) ≤ K * (ENNReal.ofReal s⁻¹ *
      (if 0 < H.d (ω, s) then ENNReal.ofReal (tau ν (Real.log (1 + 1 / H.d (ω, s))))
        else 0)) := by
    intro s hsI
    unfold lam
    dsimp only
    rw [mul_left_comm K]
    refine mul_le_mul_right ?_ _
    have hdn : rfun ν H ((ω, s), -(1/2)) = 0 := by
      unfold rfun; rw [if_neg]; rintro ⟨-, -, -, -, h⟩; norm_num at h
    rw [hdn, mul_zero, zero_add]
    refine (mul_le_of_le_one_left zero_le (ENNReal.inv_le_one.2 one_le_two)).trans ?_
    by_cases hc : 0 < H.Cm (ω, s) ∧ H.Cm (ω, s) ≤ 1/4 ∧ Good H (ω, s)
    swap
    · have : ∀ z, rfun ν H ((ω, s), z) = 0 := fun z => by
        unfold rfun; rw [if_neg]; rintro ⟨-, a, b, c, -⟩; exact hc ⟨a, b, c⟩
      simp [this]
    obtain ⟨hC0, hC4, hG⟩ := hc
    set L := -Real.log (H.Cm (ω, s)) with hL
    have hLlog : Real.log 4 ≤ L := by
      have := Real.log_le_log hC0 hC4
      rw [one_div, Real.log_inv] at this
      linarith
    have hL0 : 0 ≤ L := (Real.log_nonneg (by norm_num)).trans hLlog
    set κ := H.d (ω, s) / H.Cm (ω, s) with hκ
    have hk0 : 0 ≤ κ := div_nonneg hG.1 hC0.le
    have hk2 : κ ≤ 2 := by rw [hκ, div_le_iff₀ hC0]; exact hG.2
    have hr : ∀ᵐ z ∂ν, rfun ν H ((ω, s), z) ≤
        {z | L / 2 < gg κ z}.indicator 1 z + ENNReal.ofReal (D ν (L / 2) * trunc κ L z) := by
      filter_upwards [hν.nonneg] with z hz
      unfold rfun
      rw [if_pos ⟨hsI, hC0, hC4, hG, hz⟩]
      dsimp only
      rw [← hL, ← hκ]
      split_ifs with hl
      · rw [indicator_of_mem (show z ∈ {z | L / 2 < gg κ z} from hl)]
        exact le_self_add
      · refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
        rw [trunc, if_pos (not_lt.1 hl), mul_comm]
        exact F_sub hν (gg_nonneg hk0 hz) (not_lt.1 hl)
    by_cases hd : 0 < H.d (ω, s)
    swap
    · have hk : κ = 0 := by
        rw [hκ, le_antisymm (not_lt.1 hd) hG.1, zero_div]
      refine le_of_eq_of_le ?_ zero_le
      refine lintegral_eq_zero_of_ae_eq_zero (hr.mono fun z hz => ?_)
      have h0 : z ∉ {z | L / 2 < gg κ z} := by
        simp [gg, hk]; linarith
      have h0' : trunc κ L z = 0 := by simp [trunc, gg, hk]
      rw [indicator_of_notMem h0, h0', mul_zero, ENNReal.ofReal_zero, add_zero] at hz
      exact nonpos_iff_eq_zero.1 hz
    rw [if_pos hd]
    have hk : 0 < κ := div_pos hd hC0
    have hw : Real.log (1 + 1 / H.d (ω, s)) = ww κ L := by
      unfold ww
      rw [hL, Real.exp_neg, Real.exp_log hC0, hκ]
      congr 2
      field_simp
    rw [hw]
    have hD := D_nonneg hν (x := L / 2) (by linarith)
    have htr : 0 ≤ᵐ[ν] fun z => D ν (L / 2) * trunc κ L z := by
      filter_upwards [hν.nonneg] with z hz
      refine mul_nonneg hD ?_
      unfold trunc; split_ifs
      exacts [gg_nonneg hk0 hz, le_rfl]
    have hsm : MeasurableSet {z | L / 2 < gg κ z} :=
      measurableSet_lt measurable_const (measurable_gg _)
    refine (lintegral_mono_ae hr).trans ?_
    rw [lintegral_add_left (measurable_one.indicator hsm), lintegral_indicator_one hsm,
      ← ofReal_integral_eq_lintegral_ofReal ((integrable_trunc hν hk0 hL0).const_mul _) htr,
      integral_const_mul, ← ofReal_measureReal (measure_ne_top ν {z | L / 2 < gg κ z}), hK,
      ← ENNReal.ofReal_add measureReal_nonneg, ← ENNReal.ofReal_mul (by positivity)]
    · refine ENNReal.ofReal_le_ofReal ?_
      rw [add_mul]
      exact add_le_add (hlarge κ L hk hk2 hLlog) (h3 κ L hk hk2 hLlog)
    · refine mul_nonneg hD (integral_nonneg_of_ae ?_)
      filter_upwards [hν.nonneg] with z hz
      unfold trunc; split_ifs
      exacts [gg_nonneg hk0 hz, le_rfl]
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc key) ?_
  rw [lintegral_const_mul' K _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1

/-- **Theorem 1.** In the market above, when `E log(1+Z) = ∞` and the tail of `log(1+Z)` is
doubling, every strategy with `H.X ≥ 0` has `H.X = 0`: no instant arbitrage. -/
theorem no_instant_arbitrage (hν : Law ν) (H : M.Strategy) :
    ∀ᵐ ω ∂M.μ, ∀ t ∈ Icc (0:ℝ) 1, H.C ω t = 0 := by
  classical
  have := hν.prob
  filter_upwards [good_jumps hν H, rsum_finite hν H] with ω hgood hR t ht
  rcases eq_or_lt_of_le ht.1 with h | ht0
  · rw [← h, H.C0]
  by_contra hCt
  have hCt' : 0 < H.C ω t := lt_of_le_of_ne (H.nonneg ω t ht) (Ne.symm hCt)
  -- zero is absorbing, so `C > 0` on `(0,t]`
  have pos : ∀ s, 0 < s → s ≤ t → 0 < H.C ω s := by
    intro s hs hst
    refine lt_of_le_of_ne (H.nonneg ω s ⟨hs.le, hst.trans ht.2⟩) fun h0 => hCt ?_
    refine induct H ω hs (fun _ => 0) (fun v _ => v = 0)
      (fin_Ioc (M := M) ω (t := t) hs).toFinset t hst ht.2 (fun n => by simp; tauto) h0.symm ?_
    intro n hn _ _ hv
    have hn' : n ∈ M.J ω := ((Set.Finite.mem_toFinset _).1 hn).1
    have hg := hgood n hn'
    have : H.d (ω, M.T ω n) = 0 := le_antisymm (by have := hg.2; rw [hv] at this; linarith) hg.1
    rw [jump_value H ω hn', hv, this]; ring
  set e : ℕ → ℝ≥0∞ := fun n =>
    (M.J ω).indicator (fun n => rfun ν H ((ω, M.T ω n), M.Y ω n)) n with he
  have hsum : ∑' n, e n ≠ ∞ := hR.ne
  have hle : ∀ n, e n ≠ ∞ := fun n => ne_top_of_le_ne_top hsum (ENNReal.le_tsum n)
  -- finitely many large jumps
  have hbig : {n | 1 ≤ e n}.Finite := ENNReal.finite_const_le_of_tsum_ne_top hsum one_ne_zero
  have hpos : ∀ n ∈ {n | 1 ≤ e n}, ∀ᶠ v in 𝓝[>] (0:ℝ), v < M.T ω n := by
    intro n hn
    have hn' : n ∈ M.J ω := by
      by_contra hc
      simp [he, hc] at hn
    exact mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (M.T_mem ω n hn').1)
  have h14 : ∀ᶠ v in 𝓝[>] (0:ℝ), H.C ω v < 1/4 :=
    (H.right0 ω).eventually (gt_mem_nhds (by norm_num))
  have hev : ∀ᶠ v in 𝓝[>] (0:ℝ), H.C ω v < 1/4 ∧ v < t ∧ ∀ n ∈ {n | 1 ≤ e n}, v < M.T ω n :=
    h14.and ((show ∀ᶠ v in 𝓝[>] (0:ℝ), v < t from
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht0)).and
      ((eventually_all_finite hbig).2 hpos))
  obtain ⟨r, hr0, hr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hr0' : 0 < r := hr0
  set t0 := r / 2 with ht0def
  have ht00 : 0 < t0 := by positivity
  have hev0 := hr (show t0 ∈ Ioo 0 r from ⟨ht00, by rw [ht0def]; linarith⟩)
  obtain ⟨-, ht0t, hnobig⟩ := hev0
  set R := (∑' n, e n).toReal with hRdef
  have bound : ∀ s, 0 < s → s ≤ t0 →
      F ν (-Real.log (H.C ω s)) ≤ F ν (-Real.log (H.C ω t0)) + R := by
    intro s hs hst
    set S := (fin_Ioc (M := M) ω (t := t0) hs).toFinset with hSdef
    have hlt14 : ∀ u, 0 < u → u ≤ t0 → H.C ω u < 1/4 := by
      intro u hu0 hu
      exact (hr ⟨hu0, lt_of_le_of_lt hu (by rw [ht0def]; linarith)⟩).1
    have h := induct H ω hs (fun n => (e n).toReal)
      (fun v a => 0 < v ∧ F ν (-Real.log (H.C ω s)) ≤ F ν (-Real.log v) + a)
      S t0 hst (ht0t.le.trans ht.2) (fun n => by simp [hSdef]; tauto)
      ⟨pos s hs (hst.trans ht0t.le), by simp⟩ (by
        intro n hn a ⟨u, hu, hCm⟩ ⟨hv, hb⟩
        have hn' := (Set.Finite.mem_toFinset _).1 hn
        have hnJ : n ∈ M.J ω := hn'.1
        have hTt : M.T ω n ≤ t0 := hn'.2.2
        have hT0 : 0 < M.T ω n := hs.trans hn'.2.1
        have hg := hgood n hnJ
        have hCm4 : H.Cm (ω, M.T ω n) < 1/4 := by
          rw [hCm]; exact hlt14 u (hs.trans_le hu.1) (hu.2.le.trans hTt)
        refine ⟨pos _ hT0 (hTt.trans ht0t.le), ?_⟩
        set c := H.Cm (ω, M.T ω n) with hc
        set d := H.d (ω, M.T ω n) with hd
        set L := -Real.log c with hL
        have hL0 : 0 ≤ L := by
          have := Real.log_nonpos hv.le (by linarith : c ≤ 1)
          linarith
        set κ := d / c with hκ
        have hk0 : 0 ≤ κ := div_nonneg hg.1 hv.le
        have hk2 : κ ≤ 2 := by rw [hκ, div_le_iff₀ hv]; exact hg.2
        have hCT : H.C ω (M.T ω n) = c * (1 + κ * M.Y ω n) := by
          rw [jump_value H ω hnJ, hκ, ← hc, ← hd]; field_simp
        have hCTpos := pos _ hT0 (hTt.trans ht0t.le)
        have hfac : 0 < 1 + κ * M.Y ω n := by
          rw [hCT] at hCTpos
          exact pos_of_mul_pos_right hCTpos hv.le
        have hlog : -Real.log (H.C ω (M.T ω n)) = L - Real.log (1 + κ * M.Y ω n) := by
          rw [hCT, Real.log_mul hv.ne' hfac.ne', hL]; ring
        have hen : e n = rfun ν H ((ω, M.T ω n), M.Y ω n) := by
          simp [he, hnJ]
        have he0 : 0 ≤ (e n).toReal := ENNReal.toReal_nonneg
        rcases M.marks ω n hnJ with hY | hY
        · have h1 : Real.log (1 + κ * M.Y ω n) ≤ 0 :=
            Real.log_nonpos hfac.le (by rw [hY]; linarith)
          have h2 := F_mono hν (x := L) (y := -Real.log (H.C ω (M.T ω n))) hL0
            (by rw [hlog]; linarith)
          linarith
        · have hsmall : ¬ L / 2 < gg κ (M.Y ω n) := by
            intro hl
            have h1 : (1:ℝ≥0∞) ≤ e n := by
              rw [hen]
              unfold rfun
              rw [if_pos ⟨M.T_mem ω n hnJ, hv, hCm4.le, hg, hY⟩, if_pos hl]
            have := hnobig n h1
            exact absurd this (not_lt.2 hTt)
          have hval : e n = ENNReal.ofReal (F ν L - F ν (L - gg κ (M.Y ω n))) := by
            rw [hen]
            unfold rfun
            rw [if_pos ⟨M.T_mem ω n hnJ, hv, hCm4.le, hg, hY⟩, if_neg hsmall]
          have h1 : F ν L - F ν (L - gg κ (M.Y ω n)) ≤ (e n).toReal := by
            rw [hval]; exact le_max_left _ _
          rw [hlog]
          change _ ≤ F ν (L - gg κ (M.Y ω n)) + _
          linarith)
    have h1 := h.2
    have h2 : ∑ n ∈ S, (e n).toReal ≤ R := by
      rw [hRdef, ← ENNReal.toReal_sum (fun n _ => hle n)]
      exact ENNReal.toReal_mono hsum (ENNReal.sum_le_tsum _)
    linarith
  -- `C_s → 0`, so `F(L_s) → ∞`
  have hlim : Tendsto (fun s => F ν (-Real.log (H.C ω s))) (𝓝[>] 0) atTop := by
    refine (F_tendsto hν).comp (tendsto_neg_atBot_atTop.comp ?_)
    refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨H.right0 ω, ?_⟩)
    filter_upwards [Ioo_mem_nhdsGT ht0] with s hs
    exact pos s hs.1 hs.2.le
  have h1 := (tendsto_atTop.1 hlim (F ν (-Real.log (H.C ω t0)) + R + 1))
  obtain ⟨s, hs1, hs2⟩ := (h1.and (Ioo_mem_nhdsGT ht00)).exists
  have := bound s hs2.1 hs2.2.le
  linarith

/-! ### The market does satisfy the remark's premise: `rho` is not integrable at 0 -/

/-- down jumps (size `-1/2`) occur arbitrarily close to time 0 -/
lemma down_jumps (hp : IsProbabilityMeasure ν) :
    ∀ᵐ ω ∂M.μ, ∀ r : ℝ, 0 < r → ∃ n ∈ M.J ω, M.T ω n < r ∧ M.Y ω n = -(1/2) := by
  classical
  have := M.prob
  -- it suffices for r = 1/(k+1)
  have main : ∀ k : ℕ, ∀ᵐ ω ∂M.μ,
      ∃ n ∈ M.J ω, M.T ω n < 1 / (k + 1) ∧ M.Y ω n = -(1/2) := by
    intro k
    set r : ℝ := 1 / (k + 1) with hr
    have hr0 : 0 < r := by positivity
    have hr1 : r ≤ 1 := by
      rw [hr, div_le_one (by positivity)]; have := Nat.cast_nonneg (α := ℝ) k; linarith
    set g : (Ω × ℝ) × ℝ → ℝ≥0∞ := {p | p.2 = -(1/2)}.indicator 1 with hg
    have hgm : Measurable[M.pred.prod inferInstance] g := by
      let := M.pred
      exact measurable_one.indicator (measurable_snd (measurableSet_singleton _))
    set B : Ω × ℝ → ℝ≥0∞ := fun x => ∑' n,
      {n | n ∈ M.J x.1 ∧ M.T x.1 n < x.2}.indicator
        (fun n => g ((x.1, M.T x.1 n), M.Y x.1 n)) n with hB
    have hBm : Measurable[M.pred] B := M.past_pred g hgm
    set f : (Ω × ℝ) × ℝ → ℝ≥0∞ :=
      {p | B p.1 = 0 ∧ p.1.2 ∈ Ioc 0 r ∧ p.2 = -(1/2)}.indicator 1 with hf
    have hfm : Measurable[M.pred.prod inferInstance] f := by
      let := M.pred
      have h1 := M.time_pred
      refine measurable_one.indicator ?_
      simp only [setOf_and]
      refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
      · exact (hBm.comp measurable_fst) (measurableSet_singleton _)
      · exact (h1.comp measurable_fst) measurableSet_Ioc
      · exact measurable_snd (measurableSet_singleton _)
    have hmemB : ∀ ω s n, n ∈ M.J ω → M.T ω n < s → M.Y ω n = -(1/2) → 1 ≤ B (ω, s) := by
      intro ω s n hn hT hY
      refine le_trans ?_ (ENNReal.le_tsum n)
      rw [indicator_of_mem (show n ∈ {n | n ∈ M.J ω ∧ M.T ω n < s} from ⟨hn, hT⟩), hg,
        indicator_of_mem (show ((ω, M.T ω n), M.Y ω n) ∈ {p : (Ω × ℝ) × ℝ | p.2 = -(1/2)}
          from hY)]
      rfl
    have hle1 : ∀ ω, M.jsum f ω ≤ 1 := by
      intro ω
      refine ENNReal.summable.tsum_le_of_sum_le fun F => ?_
      set E := F.filter fun n => n ∈ M.J ω ∧ f ((ω, M.T ω n), M.Y ω n) = 1 with hE
      have h1 : (∑ n ∈ F, (M.J ω).indicator (fun n => f ((ω, M.T ω n), M.Y ω n)) n)
          = E.card := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases hn : n ∈ M.J ω
        · have : f ((ω, M.T ω n), M.Y ω n) = 0 ∨ f ((ω, M.T ω n), M.Y ω n) = 1 := by
            rw [hf, indicator_apply]; split_ifs
            exacts [Or.inr rfl, Or.inl rfl]
          rcases this with h | h <;> simp [hn, h]
        · simp [hn]
      rw [h1]
      have h2 : E.card ≤ 1 := by
        refine Finset.card_le_one.2 fun a ha b hb => ?_
        have ha' := (Finset.mem_filter.1 ha).2
        have hb' := (Finset.mem_filter.1 hb).2
        have mem : ∀ n, f ((ω, M.T ω n), M.Y ω n) = 1 →
            B (ω, M.T ω n) = 0 ∧ M.Y ω n = -(1/2) := by
          intro n h
          rw [hf, indicator_apply] at h
          split_ifs at h with hc
          exacts [⟨hc.1, hc.2.2⟩, absurd h zero_ne_one]
        obtain ⟨a0, aY⟩ := mem a ha'.2
        obtain ⟨b0, bY⟩ := mem b hb'.2
        rcases lt_trichotomy (M.T ω a) (M.T ω b) with h | h | h
        · have := hmemB ω _ a ha'.1 h aY
          rw [b0] at this; simp at this
        · exact M.inj ω ha'.1 hb'.1 h
        · have := hmemB ω _ b hb'.1 h bY
          rw [a0] at this; simp at this
      exact_mod_cast h2
    have h1 : ∫⁻ ω, (∫⁻ s in Ioc (0:ℝ) 1, M.lam f (ω, s)) ∂M.μ ≤ 1 := by
      have h2 : ∫⁻ ω, M.jsum f ω ∂M.μ
          = ∫⁻ ω, (∫⁻ s in Ioc (0:ℝ) 1, M.lam f (ω, s)) ∂M.μ := M.comp f hfm
      rw [← h2]
      exact (lintegral_mono hle1).trans (by simp)
    have hm : Measurable fun ω => ∫⁻ s in Ioc (0:ℝ) 1, M.lam f (ω, s) :=
      (M.to_prod (M.lam_meas hp hfm)).lintegral_prod_right'
    filter_upwards [ae_lt_top hm (ne_of_lt (h1.trans_lt ENNReal.one_lt_top))] with ω hω
    by_contra hc
    push Not at hc
    have hB0 : ∀ s ∈ Ioc 0 r, B (ω, s) = 0 := by
      intro s hs
      refine ENNReal.tsum_eq_zero.2 fun n => ?_
      rw [indicator_apply]
      split_ifs with h
      · rw [hg]
        refine indicator_of_notMem (show ((ω, M.T ω n), M.Y ω n) ∉
          {p : (Ω × ℝ) × ℝ | p.2 = -(1/2)} from fun hY => ?_) _
        exact hc n h.1 (h.2.trans_le hs.2) hY
      · rfl
    have h3 : (∫⁻ s in Ioc (0:ℝ) r, ENNReal.ofReal (2⁻¹ * s⁻¹))
        ≤ ∫⁻ s in Ioc (0:ℝ) 1, M.lam f (ω, s) := by
      refine le_trans (setLIntegral_mono' measurableSet_Ioc fun s hs => ?_)
        (lintegral_mono_set (Ioc_subset_Ioc_right hr1))
      have h4 : f ((ω, s), -(1/2)) = 1 := by
        rw [hf]
        exact indicator_of_mem (show ((ω, s), -(1/2 : ℝ)) ∈
          {p : (Ω × ℝ) × ℝ | B p.1 = 0 ∧ p.1.2 ∈ Ioc 0 r ∧ p.2 = -(1/2)} from
          ⟨hB0 s hs, hs, rfl⟩) _
      unfold lam
      dsimp only
      rw [h4, mul_one, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat, mul_comm]
      exact mul_le_mul_right le_self_add _
    have h5 := h3.trans_lt hω
    have h6 : IntegrableOn (fun s : ℝ => 2⁻¹ * s⁻¹) (Ioc 0 r) := by
      refine ⟨(measurable_const.mul measurable_inv).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal]
      · exact h5
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have := inv_pos.2 hs.1
      positivity
    have h7 : IntegrableOn (fun s : ℝ => s⁻¹) (Ioc 0 r) := by
      have := h6.const_mul 2
      refine this.congr (Eventually.of_forall fun s => ?_)
      simp
    have h8 : IntervalIntegrable (fun s : ℝ => s⁻¹) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr0.le).2 h7
    rw [intervalIntegrable_inv_iff] at h8
    rcases h8 with h8 | h8
    · exact hr0.ne h8
    · exact h8 left_mem_uIcc
  filter_upwards [ae_all_iff.2 main] with ω hω r hr
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
  obtain ⟨n, hn, hT, hY⟩ := hω k
  exact ⟨n, hn, hT.trans hk, hY⟩

/-- No process right continuous at 0 can carry `ρ.X` with a constant fraction `a = ρ δ > 0`:
its jumps of size `a/2` do not die out. So `ρ` is not `X`-integrable at time 0. -/
theorem rho_not_integrable (hp : IsProbabilityMeasure ν) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ ω ∂M.μ, ¬ ∃ P : ℝ → ℝ, (∃ p, Tendsto P (𝓝[>] 0) (𝓝 p)) ∧
      ∀ s t, 0 < s → s ≤ t → t ≤ 1 → ∀ S : Finset ℕ,
        (∀ n, n ∈ S ↔ n ∈ M.J ω ∧ M.T ω n ∈ Ioc s t) →
        P t - P s = ∑ n ∈ S, a * M.Y ω n := by
  classical
  filter_upwards [M.down_jumps hp] with ω hω
  rintro ⟨P, ⟨p, hp⟩, hinc⟩
  have h1 : ∀ᶠ v in 𝓝[>] (0:ℝ), dist (P v) p < a / 8 :=
    Metric.tendsto_nhds.1 hp _ (by positivity)
  obtain ⟨r, hr0, hr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  obtain ⟨n, hn, hT, hY⟩ := hω r hr0
  have hT0 := (M.T_mem ω n hn).1
  have hT1 := (M.T_mem ω n hn).2
  -- a time `u` just before the jump with no jump in between
  set A := (M.fin ω (M.T ω n / 2) (by linarith)).toFinset.filter
    (fun k => M.T ω k < M.T ω n) with hA
  obtain ⟨u, hu0, huT, hu⟩ : ∃ u, M.T ω n / 2 ≤ u ∧ u < M.T ω n ∧ ∀ k ∈ A, M.T ω k ≤ u := by
    rcases A.eq_empty_or_nonempty with h0 | hne
    · exact ⟨M.T ω n / 2, le_rfl, by linarith, by simp [h0]⟩
    obtain ⟨m, hm, hmax⟩ := A.exists_max_image (M.T ω) hne
    exact ⟨max (M.T ω n / 2) (M.T ω m), le_max_left _ _,
      max_lt (by linarith) (Finset.mem_filter.1 hm).2, fun k hk => le_max_of_le_right (hmax k hk)⟩
  have h2 := hinc u (M.T ω n) (by linarith) huT.le hT1 {n} (by
    intro k
    rw [Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨hn, huT, le_rfl⟩
    · rintro ⟨hk, h⟩
      rcases lt_or_eq_of_le h.2 with x | x
      · have : k ∈ A := by
          simp only [hA, Finset.mem_filter, Set.Finite.mem_toFinset, mem_setOf_eq]
          exact ⟨⟨hk, by linarith [h.1]⟩, x⟩
        exact absurd (hu k this) (not_le.2 h.1)
      · exact M.inj ω hk hn x)
  rw [Finset.sum_singleton, hY] at h2
  have h3 : dist (P u) p < a / 8 := hr ⟨by linarith, huT.trans hT⟩
  have h4 : dist (P (M.T ω n)) p < a / 8 := hr ⟨hT0, hT⟩
  rw [Real.dist_eq, abs_lt] at h3 h4
  linarith

end Market

/-! ### `rho` exists: the first order condition has a root -/

theorem rho_exists (hν : Law ν) :
    ∃ a ∈ Ioo (0:ℝ) 2, ∫ z, z / (1 + a * z) ∂ν = 1 / (2 - a) := by
  have := hν.prob
  set h : ℝ → ℝ := fun a => ∫ z, z / (1 + a * z) ∂ν with hh
  have bd : ∀ a, 0 < a → ∀ᵐ z ∂ν, 0 ≤ z / (1 + a * z) ∧ z / (1 + a * z) ≤ 1 / a := by
    intro a ha
    filter_upwards [hν.nonneg] with z hz
    have : 0 < 1 + a * z := by positivity
    refine ⟨div_nonneg hz this.le, ?_⟩
    rw [div_le_div_iff₀ this ha]; linarith
  have hint : ∀ a, 0 < a → Integrable (fun z => z / (1 + a * z)) ν := by
    intro a ha
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (1 / a) ?_
    filter_upwards [bd a ha] with z hz
    rw [Real.norm_of_nonneg hz.1]; exact hz.2
  have hZ : ∫⁻ z, ENNReal.ofReal z ∂ν = ∞ := by
    refine top_unique (hν.mean ▸ lintegral_mono_ae ?_)
    filter_upwards [hν.nonneg] with z hz
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + z by linarith)
    exact ENNReal.ofReal_le_ofReal (by unfold V; linarith)
  -- near 0 the left side is larger than 1
  obtain ⟨a0, ha0, ha01, hbig⟩ : ∃ a0 : ℝ, 0 < a0 ∧ a0 ≤ 1 ∧ 1 ≤ h a0 := by
    set f : ℕ → ℝ → ℝ≥0∞ := fun n z => ENNReal.ofReal (z / (1 + z / (n + 1))) with hf
    have hmono : ∀ᵐ z ∂ν, Monotone fun n => f n z := by
      filter_upwards [hν.nonneg] with z hz m n hmn
      refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hz (by positivity) ?_)
      have : (m:ℝ) ≤ n := by exact_mod_cast hmn
      gcongr
    have hsup : ∀ᵐ z ∂ν, ⨆ n, f n z = ENNReal.ofReal z := by
      filter_upwards [hν.nonneg, hmono] with z hz hm
      refine iSup_eq_of_tendsto hm (ENNReal.tendsto_ofReal ?_)
      have h1 : Tendsto (fun n : ℕ => z / ((n:ℝ) + 1)) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul z
        simpa [div_eq_mul_inv] using this
      have h2 := (tendsto_const_nhds (x := z)).div (h1.const_add 1)
        (show (1:ℝ) + 0 ≠ 0 by norm_num)
      simpa [Pi.div_def] using h2
    have e := lintegral_iSup' (μ := ν) (f := f)
      (fun n => by simp only [hf]; exact Measurable.aemeasurable (by fun_prop)) hmono
    rw [lintegral_congr_ae hsup, hZ] at e
    obtain ⟨n, hn⟩ := lt_iSup_iff.1 (show (1:ℝ≥0∞) < ⨆ n, ∫⁻ z, f n z ∂ν by
      rw [← e]; exact ENNReal.one_lt_top)
    have hpos : (0:ℝ) < 1 / (n + 1) := by positivity
    have hfe : ∀ z, f n z = ENNReal.ofReal (z / (1 + 1 / (n + 1) * z)) := fun z => by
      simp only [hf]; congr 3; ring
    refine ⟨1 / (n + 1), hpos, ?_, ?_⟩
    · rw [div_le_one (by positivity)]; have := Nat.cast_nonneg (α := ℝ) n; linarith
    simp only [hfe] at hn
    rw [← ofReal_integral_eq_lintegral_ofReal (hint _ hpos) ((bd _ hpos).mono fun z hz => hz.1),
      ENNReal.one_lt_ofReal] at hn
    exact hn.le
  -- continuity on [a0, 7/4] and the intermediate value theorem
  have hcont : ContinuousOn h (Icc a0 (7/4)) := by
    refine continuousOn_of_dominated (bound := fun _ => 1 / a0)
      (fun a _ => Measurable.aestronglyMeasurable (by fun_prop)) (fun a ha => ?_)
      (integrable_const _) ?_
    · filter_upwards [bd a (ha0.trans_le ha.1)] with z hz
      rw [Real.norm_of_nonneg hz.1]
      exact hz.2.trans (one_div_le_one_div_of_le ha0 ha.1)
    · filter_upwards [hν.nonneg] with z hz
      have hne : ∀ a ∈ Icc a0 (7/4), 1 + a * z ≠ 0 := fun a ha => by
        have : 0 < a := ha0.trans_le ha.1
        positivity
      have h1 : ContinuousOn (fun a : ℝ => 1 + a * z) (Icc a0 (7/4)) :=
        Continuous.continuousOn (by fun_prop)
      exact (continuousOn_const (c := z)).div h1 hne
  set φ : ℝ → ℝ := fun a => h a - 1 / (2 - a) with hφ
  have hφc : ContinuousOn φ (Icc a0 (7/4)) := by
    have hne : ∀ a ∈ Icc a0 (7/4), (2:ℝ) - a ≠ 0 := fun a ha h' => by
      have := ha.2; linarith
    have h1 : ContinuousOn (fun a : ℝ => 2 - a) (Icc a0 (7/4)) :=
      Continuous.continuousOn (by fun_prop)
    exact hcont.sub ((continuousOn_const (c := (1:ℝ))).div h1 hne)
  have h1 : 0 ≤ φ a0 := by
    have : 1 / (2 - a0) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    simp only [hφ]; linarith
  have h2 : φ (7/4) ≤ 0 := by
    have h3 : h (7/4) ≤ 1 / (7/4) := by
      have := integral_mono_ae (hint (7/4) (by norm_num)) (integrable_const (1 / (7/4 : ℝ)))
        ((bd (7/4) (by norm_num)).mono fun z hz => hz.2)
      simpa [hh] using this
    simp only [hφ]; norm_num at h3 ⊢; linarith
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc' (by linarith : a0 ≤ 7/4) hφc ⟨h2, h1⟩
  refine ⟨a, ⟨ha0.trans_le ha.1, by linarith [ha.2]⟩, ?_⟩
  simp only [hφ] at he; change h a = _; linarith

/-! ### The hypotheses on the law can be met: `P(log(1+Z) > u) = 1/(1+u)` -/

theorem law_example : Law ((volume.restrict (Ioc (0:ℝ) 1)).map
    (fun x => Real.exp (1 / x - 1) - 1)) := by
  set ρ := volume.restrict (Ioc (0:ℝ) 1) with hρ
  set g : ℝ → ℝ := fun x => Real.exp (1 / x - 1) - 1 with hg
  have gm : Measurable g := by rw [hg]; fun_prop
  have hρp : IsProbabilityMeasure ρ := ⟨by simp [hρ]⟩
  have hV : ∀ x, V (g x) = 1 / x - 1 := by
    intro x; simp [V, hg]
  have htau : ∀ u : ℝ, 0 ≤ u → (ρ.map g).real {z | u < V z} = 1 / (1 + u) := by
    intro u hu
    have h1 : (ρ.map g) {z | u < V z} = ENNReal.ofReal (1 / (1 + u)) := by
      rw [Measure.map_apply gm (meas_set u), hρ, Measure.restrict_apply (gm (meas_set u))]
      have : g ⁻¹' {z | u < V z} ∩ Ioc (0:ℝ) 1 = Ioo 0 (1 / (1 + u)) := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, hV, mem_Ioc, mem_Ioo]
        have h2 : (0:ℝ) < 1 + u := by linarith
        constructor
        · rintro ⟨h, hx0, -⟩
          refine ⟨hx0, ?_⟩
          rw [lt_div_iff₀ h2]
          rw [lt_sub_iff_add_lt, lt_div_iff₀ hx0] at h
          linarith
        · rintro ⟨hx0, h⟩
          rw [lt_div_iff₀ h2] at h
          refine ⟨?_, hx0, by nlinarith⟩
          rw [lt_sub_iff_add_lt, lt_div_iff₀ hx0]; linarith
      rw [this, Real.volume_Ioo, sub_zero]
    rw [measureReal_def, h1, ENNReal.toReal_ofReal (by positivity)]
  refine ⟨⟨by rw [Measure.map_apply gm MeasurableSet.univ, preimage_univ, measure_univ]⟩,
    ?_, ?_, ?_⟩
  · refine (ae_map_iff gm.aemeasurable measurableSet_Ici).2 ?_
    rw [hρ]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have h1 : (1:ℝ) ≤ 1 / x := by rw [le_div_iff₀ hx.1]; linarith [hx.2]
    have := Real.one_le_exp (show 0 ≤ 1 / x - 1 by linarith)
    change 0 ≤ Real.exp (1 / x - 1) - 1
    linarith
  · rw [lintegral_map (by fun_prop) gm]
    simp only [hV]
    by_contra hc
    have h1 : IntegrableOn (fun x : ℝ => 1 / x - 1) (Ioc 0 1) := by
      refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
      rw [hasFiniteIntegral_iff_ofReal]
      · exact lt_top_iff_ne_top.2 hc
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have h1 : (1:ℝ) ≤ 1 / x := by rw [le_div_iff₀ hx.1]; linarith [hx.2]
      simp only [Pi.zero_apply]; linarith
    have h2 : IntegrableOn (fun x : ℝ => x⁻¹) (Ioc 0 1) := by
      have h3 : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc 0 1) :=
        integrableOn_const (by simp)
      refine (h1.add h3).congr (Eventually.of_forall fun x => ?_)
      simp [one_div]
    have h4 : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 h2
    rw [intervalIntegrable_inv_iff] at h4
    rcases h4 with h4 | h4
    · exact zero_ne_one h4
    · exact h4 left_mem_uIcc
  · refine ⟨1/2, by norm_num, fun u hu => ?_⟩
    rw [htau u hu, htau (2 * u) (by linarith), div_mul_div_comm,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith


/-! ## Construction of a market

In `τ = -log t` the marked process is a Poisson process with unit rate on `(0,∞)`. It is built
from i.i.d. pairs (gap with law Exp(1), mark with law `markLaw ν`): the `n`-th jump is at
`exp(-S n)`, where `S n` is the sum of the first `n+1` gaps. -/

namespace Build

abbrev Path := ℕ → ℝ × ℝ

noncomputable def expLaw : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun u => ENNReal.ofReal (Real.exp (-u))

noncomputable def markLaw (ν : Measure ℝ) : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (-(1/2)) + (2⁻¹ : ℝ≥0∞) • ν

instance : IsProbabilityMeasure expLaw := ⟨by
  rw [expLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal, integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]
  · exact integrableOn_exp_neg_Ioi 0
  · exact Eventually.of_forall fun u => (Real.exp_pos _).le⟩

lemma markLaw_prob (ν : Measure ℝ) [IsProbabilityMeasure ν] : IsProbabilityMeasure (markLaw ν) :=
  ⟨by
    simp only [markLaw, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩

lemma lintegral_markLaw (ν : Measure ℝ) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ y, g y ∂markLaw ν = 2⁻¹ * g (-(1/2)) + 2⁻¹ * ∫⁻ z, g z ∂ν := by
  rw [markLaw, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hg]
  rfl

lemma lintegral_expLaw (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ u, g u ∂expLaw = ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-u)) * g u := by
  rw [expLaw, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg]
  rfl

def cons (a : ℝ × ℝ) (ω : Path) : Path := fun n => Nat.casesOn n a ω
def shift (k : ℕ) (ω : Path) : Path := fun i => ω (i + k)
noncomputable def S (ω : Path) (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n+1), (ω i).1

lemma measurable_cons : Measurable fun p : (ℝ × ℝ) × Path => cons p.1 p.2 := by
  refine measurable_pi_iff.2 fun n => ?_
  cases n
  · exact measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

@[fun_prop] lemma measurable_shift (k : ℕ) : Measurable (shift k) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

@[fun_prop] lemma measurable_S (n : ℕ) : Measurable fun ω => S ω n := by
  unfold S
  exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).fst

lemma S_zero (ω : Path) : S ω 0 = (ω 0).1 := by simp [S]

lemma S_succ (ω : Path) (n : ℕ) : S ω (n+1) = S ω n + (ω (n+1)).1 := by
  unfold S; rw [Finset.sum_range_succ]

lemma S_cons (a : ℝ × ℝ) (ω : Path) (n : ℕ) : S (cons a ω) (n+1) = a.1 + S ω n := by
  unfold S
  rw [Finset.sum_range_succ', add_comm]
  rfl

lemma shift_cons (a : ℝ × ℝ) (ω : Path) (n : ℕ) : shift (n+2) (cons a ω) = shift (n+1) ω := rfl

lemma shift_one_cons (a : ℝ × ℝ) (ω : Path) : shift 1 (cons a ω) = ω := rfl

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

instance : IsProbabilityMeasure (markLaw ν) := markLaw_prob ν

/-- Law of one (gap, mark) pair. -/
noncomputable def P : Measure (ℝ × ℝ) := expLaw.prod (markLaw ν)

instance : IsProbabilityMeasure (P ν) := by unfold P; infer_instance

noncomputable def μ0 : Measure Path := Measure.infinitePi fun _ => P ν

instance : IsProbabilityMeasure (μ0 ν) := by unfold μ0; infer_instance

lemma map_cons : ((P ν).prod (μ0 ν)).map (fun p => cons p.1 p.2) = μ0 ν := by
  unfold μ0
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply measurable_cons
    (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  set s' := s.preimage Nat.succ Nat.succ_injective.injOn with hs'
  have e : (fun p : (ℝ × ℝ) × Path => cons p.1 p.2) ⁻¹' (Set.pi s t)
      = (if 0 ∈ s then t 0 else univ) ×ˢ Set.pi s' (fun i => t (i+1)) := by
    ext ⟨a, ω⟩
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, hs', Finset.mem_preimage]
    constructor
    · intro h
      refine ⟨?_, fun i hi => h (i+1) hi⟩
      split
      · rename_i h0; exact h 0 h0
      · trivial
    · rintro ⟨h0, h⟩ i hi
      cases i with
      | zero => rw [if_pos hi] at h0; exact h0
      | succ i => exact h i hi
  rw [e, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht (i+1)]
  have h1 : ∏ i ∈ s', P ν (t (i+1)) = ∏ i ∈ s.erase 0, P ν (t i) := by
    refine Finset.prod_bij (fun i _ => i+1) (fun i hi => ?_) (fun a _ b _ h => by omega)
      (fun b hb => ?_) (fun a _ => rfl)
    · exact Finset.mem_erase.2 ⟨Nat.succ_ne_zero i, by simpa [hs'] using hi⟩
    · obtain ⟨hb0, hbs⟩ := Finset.mem_erase.1 hb
      obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0
      exact ⟨c, by simpa [hs'] using hbs, rfl⟩
  rw [h1]
  split
  · rename_i h0
    exact Finset.mul_prod_erase s (fun i => P ν (t i)) h0
  · rename_i h0
    rw [Finset.erase_eq_of_notMem h0, measure_univ, one_mul]

/-- First step decomposition. -/
lemma lintegral_cons (g : Path → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ω, g ω ∂μ0 ν = ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-u)) *
      ∫⁻ y, ∫⁻ ω, g (cons (u, y) ω) ∂μ0 ν ∂markLaw ν := by
  have h : Measurable fun p : (ℝ × ℝ) × Path => g (cons p.1 p.2) := hg.comp measurable_cons
  have h' : Measurable fun a : ℝ × ℝ => ∫⁻ ω, g (cons a ω) ∂μ0 ν := h.lintegral_prod_right'
  conv_lhs => rw [← map_cons ν]
  rw [lintegral_map hg measurable_cons, lintegral_prod _ h.aemeasurable]
  unfold P
  rw [lintegral_prod _ h'.aemeasurable, lintegral_expLaw _ h'.lintegral_prod_right']

/-- `∫∫ e^{-e} e^{-u} u^n/n! Ψ(e+u) = ∫ e^{-v} v^{n+1}/(n+1)! Ψ(v)` -/
lemma convolution (n : ℕ) (Ψ : ℝ → ℝ≥0∞) (hΨ : Measurable Ψ) :
    ∫⁻ e in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-e)) *
        ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-u) * u ^ n / n.factorial) * Ψ (e + u)
      = ∫⁻ v in Ioi (0:ℝ),
          ENNReal.ofReal (Real.exp (-v) * v ^ (n+1) / (n+1).factorial) * Ψ v := by
  set w : ℝ → ℝ → ℝ≥0∞ := fun e v => (Ioo 0 v).indicator
    (fun e => ENNReal.ofReal ((v - e) ^ n / n.factorial)) e with hw
  set k : ℝ → ℝ≥0∞ := fun v => ENNReal.ofReal (Real.exp (-v)) * Ψ v with hk
  have hkm : Measurable k := (by fun_prop : Measurable fun v : ℝ =>
    ENNReal.ofReal (Real.exp (-v))).mul hΨ
  have hwm : Measurable (Function.uncurry w) := by
    have : Function.uncurry w = {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2}.indicator
        (fun p => ENNReal.ofReal ((p.2 - p.1) ^ n / n.factorial)) := by
      funext p
      simp only [Function.uncurry, hw, indicator_apply, mem_Ioo, mem_setOf_eq]
    rw [this]
    refine Measurable.indicator (by fun_prop) ?_
    have a : MeasurableSet {p : ℝ × ℝ | (0:ℝ) < p.1} :=
      measurableSet_lt measurable_const measurable_fst
    have b : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
      measurableSet_lt measurable_fst measurable_snd
    exact a.inter b
  have step : ∀ e ∈ Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-e)) *
      (∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-u) * u ^ n / n.factorial) * Ψ (e + u))
      = ∫⁻ v in Ioi (0:ℝ), w e v * k v := by
    intro e he
    have he' : (0:ℝ) < e := he
    have shift' : ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-u) * u ^ n / n.factorial)
          * Ψ (e + u)
        = ∫⁻ v in Ioi e, ENNReal.ofReal (Real.exp (-(v - e)) * (v - e) ^ n / n.factorial)
          * Ψ v := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      conv_rhs => rw [← lintegral_add_left_eq_self _ e]
      refine lintegral_congr fun u => ?_
      by_cases hu : 0 < u
      · rw [indicator_of_mem (show u ∈ Ioi (0:ℝ) from hu),
          indicator_of_mem (show e + u ∈ Ioi e from lt_add_of_pos_right e hu),
          add_sub_cancel_left]
      · rw [indicator_of_notMem (show u ∉ Ioi (0:ℝ) from hu),
          indicator_of_notMem (show e + u ∉ Ioi e from fun c => hu (by
            have : e < e + u := c
            linarith))]
    have e2 : ∫⁻ v in Ioi (0:ℝ), w e v * k v
        = ∫⁻ v in Ioi e, ENNReal.ofReal ((v - e) ^ n / n.factorial) * k v := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun v => ?_
      by_cases hv : e < v
      · have hv0 : (0:ℝ) < v := he'.trans hv
        rw [indicator_of_mem (show v ∈ Ioi (0:ℝ) from hv0),
          indicator_of_mem (show v ∈ Ioi e from hv)]
        simp only [hw]
        rw [indicator_of_mem (show e ∈ Ioo 0 v from ⟨he', hv⟩)]
      · rw [indicator_of_notMem (show v ∉ Ioi e from hv)]
        refine indicator_apply_eq_zero.2 fun _ => ?_
        simp only [hw]
        rw [indicator_of_notMem (show e ∉ Ioo 0 v from fun c => hv c.2), zero_mul]
    rw [shift', e2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun v (hv : e < v) => ?_
    have h0 : 0 ≤ (v - e) ^ n / (n.factorial : ℝ) :=
      div_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
    show ENNReal.ofReal (Real.exp (-e)) *
        (ENNReal.ofReal (Real.exp (-(v - e)) * (v - e) ^ n / n.factorial) * Ψ v)
      = ENNReal.ofReal ((v - e) ^ n / n.factorial) * (ENNReal.ofReal (Real.exp (-v)) * Ψ v)
    have he2 : Real.exp (-e) * Real.exp (-(v - e)) = Real.exp (-v) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul h0, ← he2]
    congr 2
    ring
  have inner : ∀ v ∈ Ioi (0:ℝ), ∫⁻ e in Ioi (0:ℝ), w e v
      = ENNReal.ofReal (v ^ (n+1) / (n+1).factorial) := by
    intro v (hv : 0 < v)
    have e1 : ∫⁻ e in Ioi (0:ℝ), w e v
        = ∫⁻ e in Ioc (0:ℝ) v, ENNReal.ofReal ((v - e) ^ n / n.factorial) := by
      simp only [hw]
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left (Ioo_subset_Ioi_self), setLIntegral_congr Ioo_ae_eq_Ioc]
    have hc : Continuous fun e : ℝ => (v - e) ^ n / (n.factorial : ℝ) := by fun_prop
    have val : ∫ e in (0:ℝ)..v, (v - e) ^ n / (n.factorial : ℝ)
        = v ^ (n+1) / (n+1).factorial := by
      rw [intervalIntegral.integral_div,
        intervalIntegral.integral_comp_sub_left (fun y => y ^ n), sub_self, sub_zero,
        integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ]
      push_cast
      rw [div_div]
    rw [e1, ← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Ioc,
      ← intervalIntegral.integral_of_le hv.le, val]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with e he
    exact div_nonneg (pow_nonneg (by linarith [he.2]) _) (Nat.cast_nonneg _)
  rw [setLIntegral_congr_fun measurableSet_Ioi step,
    lintegral_lintegral_swap (f := fun e v => w e v * k v)
      ((hwm.mul (hkm.comp measurable_snd)).aemeasurable)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) => ?_
  show ∫⁻ e in Ioi (0:ℝ), w e v * k v = _
  have hwv : Measurable fun e => w e v := hwm.comp (measurable_id.prodMk measurable_const)
  have h0 : 0 ≤ v ^ (n+1) / ((n+1).factorial : ℝ) :=
    div_nonneg (pow_nonneg hv.le _) (Nat.cast_nonneg _)
  rw [lintegral_mul_const _ hwv, inner v hv]
  simp only [hk]
  rw [← mul_assoc, ← ENNReal.ofReal_mul h0]
  congr 2
  ring

/-- `Φ` integrated over the law of the mark and of the rest of the path. -/
noncomputable def Psi (Φ : ℝ × ℝ × Path → ℝ≥0∞) (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ∫⁻ ω, Φ (u, y, ω) ∂μ0 ν ∂markLaw ν

lemma measurable_Psi {Φ : ℝ × ℝ × Path → ℝ≥0∞} (hΦ : Measurable Φ) : Measurable (Psi ν Φ) := by
  have h : Measurable fun p : (ℝ × ℝ) × Path => Φ (p.1.1, p.1.2, p.2) :=
    hΦ.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  exact (h.lintegral_prod_right' (ν := μ0 ν)).lintegral_prod_right'

/-- The `n`-th jump: its `τ` has the Gamma(n+1) density, and the mark and the rest of the path
are independent of it. -/
lemma renewal (n : ℕ) : ∀ Φ : ℝ × ℝ × Path → ℝ≥0∞, Measurable Φ →
    ∫⁻ ω, Φ (S ω n, (ω n).2, shift (n+1) ω) ∂μ0 ν
      = ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-u) * u ^ n / n.factorial)
          * Psi ν Φ u := by
  induction n with
  | zero =>
    intro Φ hΦ
    have hm : Measurable fun ω : Path => Φ (S ω 0, (ω 0).2, shift 1 ω) :=
      hΦ.comp ((measurable_S 0).prodMk ((measurable_pi_apply 0).snd.prodMk (measurable_shift 1)))
    rw [lintegral_cons ν _ hm]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, Psi]
    refine congrArg _ (lintegral_congr fun y => lintegral_congr fun ω => ?_)
    rw [S_zero]
    rfl
  | succ n ih =>
    intro Φ hΦ
    have hm : Measurable fun ω : Path => Φ (S ω (n+1), (ω (n+1)).2, shift (n+2) ω) :=
      hΦ.comp ((measurable_S _).prodMk ((measurable_pi_apply _).snd.prodMk (measurable_shift _)))
    have key : ∀ u y : ℝ, ∫⁻ ω, Φ (S (cons (u, y) ω) (n+1), (cons (u, y) ω (n+1)).2,
          shift (n+2) (cons (u, y) ω)) ∂μ0 ν
        = ∫⁻ v in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-v) * v ^ n / n.factorial)
            * Psi ν Φ (u + v) := by
      intro u y
      have hΦu : Measurable fun q : ℝ × ℝ × Path => Φ (u + q.1, q.2.1, q.2.2) :=
        hΦ.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
      have h := ih (fun q => Φ (u + q.1, q.2.1, q.2.2)) hΦu
      refine Eq.trans (lintegral_congr fun ω => ?_) h
      rw [S_cons, shift_cons]
      rfl
    rw [lintegral_cons ν _ hm]
    refine Eq.trans ?_ (convolution n (Psi ν Φ) (measurable_Psi ν hΦ))
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [key, lintegral_const, measure_univ, mul_one]

/-- **The renewal measure of Exp(1) is Lebesgue measure.** -/
lemma renewal_sum (Φ : ℝ × ℝ × Path → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ ω, ∑' n, Φ (S ω n, (ω n).2, shift (n+1) ω) ∂μ0 ν = ∫⁻ u in Ioi (0:ℝ), Psi ν Φ u := by
  have hm : ∀ n, Measurable fun ω : Path => Φ (S ω n, (ω n).2, shift (n+1) ω) := fun n =>
    hΦ.comp ((measurable_S _).prodMk ((measurable_pi_apply _).snd.prodMk (measurable_shift _)))
  have hm2 : ∀ n : ℕ, Measurable fun u : ℝ =>
      ENNReal.ofReal (Real.exp (-u) * u ^ n / n.factorial) * Psi ν Φ u := fun n =>
    (by fun_prop : Measurable fun u : ℝ =>
      ENNReal.ofReal (Real.exp (-u) * u ^ n / n.factorial)).mul (measurable_Psi ν hΦ)
  rw [lintegral_tsum fun n => (hm n).aemeasurable]
  simp only [fun n => renewal ν n Φ hΦ]
  rw [← lintegral_tsum fun n => (hm2 n).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => ?_
  show ∑' n : ℕ, ENNReal.ofReal (Real.exp (-u) * u ^ n / n.factorial) * Psi ν Φ u = _
  rw [ENNReal.tsum_mul_right]
  have hs : HasSum (fun n : ℕ => Real.exp (-u) * u ^ n / n.factorial) 1 := by
    have h := (NormedSpace.expSeries_div_hasSum_exp u).mul_left (Real.exp (-u))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    simpa only [mul_div_assoc] using h
  have h0 : ∀ n : ℕ, 0 ≤ Real.exp (-u) * u ^ n / n.factorial := fun n =>
    div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hu.le _)) (Nat.cast_nonneg _)
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 hs.summable, hs.tsum_eq, ENNReal.ofReal_one, one_mul]

/-! ### The good paths -/

def GoodMark (y : ℝ) : Prop := y = -(1/2) ∨ 0 ≤ y

/-- Positive gaps, admissible marks, and only finitely many jumps before any time `τ`. -/
def Good (ω : Path) : Prop :=
  (∀ n, 0 < (ω n).1) ∧ (∀ n, GoodMark (ω n).2) ∧ Tendsto (S ω) atTop atTop

lemma measurableSet_good : MeasurableSet {ω : Path | Good ω} := by
  have h1 : MeasurableSet {ω : Path | ∀ n, 0 < (ω n).1} := by
    rw [setOf_forall]
    exact MeasurableSet.iInter fun n =>
      measurableSet_lt measurable_const (measurable_pi_apply n).fst
  have h2 : MeasurableSet {ω : Path | ∀ n, GoodMark (ω n).2} := by
    rw [setOf_forall]
    refine MeasurableSet.iInter fun n => ?_
    show MeasurableSet ({ω : Path | (ω n).2 = -(1/2)} ∪ {ω : Path | (0:ℝ) ≤ (ω n).2})
    refine MeasurableSet.union ?_ ?_
    · have a : MeasurableSet {ω : Path | (ω n).2 = -(1/2)} :=
        measurableSet_eq_fun (measurable_pi_apply n).snd measurable_const
      exact a
    · have b : MeasurableSet {ω : Path | (0:ℝ) ≤ (ω n).2} :=
        measurableSet_le measurable_const (measurable_pi_apply n).snd
      exact b
  have h3 : MeasurableSet {ω : Path | Tendsto (S ω) atTop atTop} :=
    measurableSet_tendsto atTop fun n => measurable_S n
  exact h1.inter (h2.inter h3)

lemma law_apply (n : ℕ) : (μ0 ν).map (fun ω => ω n) = P ν := by
  unfold μ0
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => P ν) n).map_eq

lemma ae_pair (Q : ℝ × ℝ → Prop) (hQ : ∀ᵐ a ∂P ν, Q a) : ∀ᵐ ω ∂μ0 ν, ∀ n, Q (ω n) := by
  refine ae_all_iff.2 fun n => ?_
  rw [← law_apply ν n] at hQ
  exact ae_of_ae_map (measurable_pi_apply n).aemeasurable hQ

lemma ae_good (h0 : ∀ᵐ z ∂ν, 0 ≤ z) : ∀ᵐ ω ∂μ0 ν, Good ω := by
  have g1 : ∀ᵐ ω ∂μ0 ν, ∀ n, 0 < (ω n).1 := by
    refine ae_pair ν (fun a => 0 < a.1) ?_
    have : ∀ᵐ u ∂expLaw, 0 < u :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
    exact Measure.quasiMeasurePreserving_fst.ae this
  have g2 : ∀ᵐ ω ∂μ0 ν, ∀ n, GoodMark (ω n).2 := by
    refine ae_pair ν (fun a => GoodMark a.2) ?_
    have : ∀ᵐ y ∂markLaw ν, GoodMark y := by
      unfold markLaw
      refine ae_add_measure_iff.2 ⟨?_, ?_⟩
      · refine Measure.ae_smul_measure ?_ _
        rw [ae_dirac_eq]; exact Or.inl rfl
      · refine Measure.ae_smul_measure ?_ _
        filter_upwards [h0] with z hz using Or.inr hz
    exact Measure.quasiMeasurePreserving_snd.ae this
  have g3 : ∀ᵐ ω ∂μ0 ν, ∀ K : ℕ, ∀ᶠ n in atTop, (K:ℝ) < S ω n := by
    refine ae_all_iff.2 fun K => ?_
    set Φ : ℝ × ℝ × Path → ℝ≥0∞ := fun q => (Iic (K:ℝ)).indicator 1 q.1 with hΦ
    have hΦm : Measurable Φ := (measurable_one.indicator measurableSet_Iic).comp measurable_fst
    have hP : ∀ u, Psi ν Φ u = (Iic (K:ℝ)).indicator 1 u := by
      intro u
      simp only [Psi, hΦ, lintegral_const, measure_univ, mul_one]
    have hfin : ∫⁻ ω, ∑' n, Φ (S ω n, (ω n).2, shift (n+1) ω) ∂μ0 ν ≠ ∞ := by
      rw [renewal_sum ν Φ hΦm]
      simp only [hP]
      rw [lintegral_indicator_one measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
        Iic_inter_Ioi, Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
    have hm : Measurable fun ω => ∑' n, Φ (S ω n, (ω n).2, shift (n+1) ω) :=
      Measurable.tsum fun n => hΦm.comp
        ((measurable_S _).prodMk ((measurable_pi_apply _).snd.prodMk (measurable_shift _)))
    filter_upwards [ae_lt_top hm hfin] with ω hω
    have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
    filter_upwards [h1.eventually_lt_const zero_lt_one] with n hn
    refine lt_of_not_ge fun hc => ?_
    simp only [hΦ, indicator_of_mem (show S ω n ∈ Iic (K:ℝ) from hc), Pi.one_apply] at hn
    exact lt_irrefl _ hn
  filter_upwards [g1, g2, g3] with ω a b c
  refine ⟨a, b, tendsto_atTop.2 fun x => ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_gt x
  filter_upwards [c K] with n hn using (hK.trans hn).le

/-! ### The configuration strictly below `τ = x` -/

open Classical in
/-- The path seen from `τ = x`: the jumps with `τ > x`, re-based at `x`. -/
noncomputable def R (x : ℝ) (ω : Path) : Path :=
  if h : ∃ n, x < S ω n then
    fun i => if i = 0 then (S ω (Nat.find h) - x, (ω (Nat.find h)).2) else ω (Nat.find h + i)
  else ω

open Classical in
lemma measurable_R : Measurable fun p : ℝ × Path => R p.1 p.2 := by
  have hE : MeasurableSet {p : ℝ × Path | ∃ n, p.1 < S p.2 n} := by
    rw [setOf_exists]
    exact MeasurableSet.iUnion fun n =>
      measurableSet_lt measurable_fst ((measurable_S n).comp measurable_snd)
  set N : ℝ × Path → ℕ := fun p => if h : ∃ n, p.1 < S p.2 n then Nat.find h else 0 with hN
  have hNm : Measurable N := by
    refine measurable_to_countable' fun k => ?_
    have : N ⁻¹' {k} = ({p | p.1 < S p.2 k} ∩ ⋂ m < k, {p | p.1 < S p.2 m}ᶜ)
        ∪ ({p | ∃ n, p.1 < S p.2 n}ᶜ ∩ {_p | k = 0}) := by
      ext p
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_iInter,
        mem_compl_iff, mem_setOf_eq, hN]
      by_cases h : ∃ n, p.1 < S p.2 n
      · rw [dif_pos h, Nat.find_eq_iff]
        simp [h]
      · rw [dif_neg h]
        constructor
        · rintro rfl; exact Or.inr ⟨h, rfl⟩
        · rintro (⟨a, -⟩ | ⟨-, a⟩)
          · exact absurd ⟨k, a⟩ h
          · exact a.symm
    rw [this]
    refine MeasurableSet.union (MeasurableSet.inter ?_ ?_) (hE.compl.inter (MeasurableSet.const _))
    · exact measurableSet_lt measurable_fst ((measurable_S k).comp measurable_snd)
    · exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
        (measurableSet_lt measurable_fst ((measurable_S m).comp measurable_snd)).compl
  set G : ℕ → ℝ × Path → Path := fun k p i =>
    if i = 0 then (S p.2 k - p.1, (p.2 k).2) else p.2 (k + i) with hG
  have hGm : Measurable fun q : ℕ × (ℝ × Path) => G q.1 q.2 := by
    refine measurable_from_prod_countable_right fun k => measurable_pi_iff.2 fun i => ?_
    by_cases hi : i = 0
    · simp only [hG, if_pos hi]
      exact (((measurable_S k).comp measurable_snd).sub measurable_fst).prodMk
        ((measurable_pi_apply k).comp measurable_snd).snd
    · simp only [hG, if_neg hi]
      exact (measurable_pi_apply _).comp measurable_snd
  have e : (fun p : ℝ × Path => R p.1 p.2)
      = fun p => if ∃ n, p.1 < S p.2 n then G (N p) p else p.2 := by
    funext p
    unfold R
    by_cases h : ∃ n, p.1 < S p.2 n
    · rw [dif_pos h, if_pos h]
      funext i
      simp only [hG, hN, dif_pos h]
    · rw [dif_neg h, if_neg h]
  rw [e]
  exact Measurable.ite hE (hGm.comp (hNm.prodMk measurable_id)) measurable_snd

/-- What `R x ω` is, when `N` is the index of the first jump with `τ > x`. -/
def Base (x : ℝ) (ω : Path) (N : ℕ) : Prop := x < S ω N ∧ ∀ m < N, S ω m ≤ x

lemma exists_base {ω : Path} (h : Good ω) (x : ℝ) : ∃ N, Base x ω N := by
  classical
  have he : ∃ n, x < S ω n := (h.2.2.eventually_gt_atTop x).exists
  exact ⟨Nat.find he, Nat.find_spec he, fun m hm => not_lt.1 (Nat.find_min he hm)⟩

lemma R_eq {x : ℝ} {ω : Path} {N : ℕ} (h : Base x ω N) :
    R x ω = fun i => if i = 0 then (S ω N - x, (ω N).2) else ω (N + i) := by
  classical
  have he : ∃ n, x < S ω n := ⟨N, h.1⟩
  have : Nat.find he = N := (Nat.find_eq_iff he).2 ⟨h.1, fun m hm => not_lt.2 (h.2 m hm)⟩
  unfold R
  rw [dif_pos he, this]

lemma S_R {x : ℝ} {ω : Path} {N : ℕ} (h : Base x ω N) (m : ℕ) :
    S (R x ω) m = S ω (N + m) - x := by
  induction m with
  | zero => rw [S_zero, R_eq h]; simp
  | succ m ih =>
    rw [S_succ, ih, R_eq h, show N + (m+1) = (N+m)+1 by omega, S_succ]
    simp only [Nat.succ_ne_zero, if_false, show N + (m+1) = N+m+1 by omega]
    ring

lemma mark_R {x : ℝ} {ω : Path} {N : ℕ} (h : Base x ω N) (m : ℕ) :
    (R x ω m).2 = (ω (N + m)).2 := by
  rw [R_eq h]
  by_cases hm : m = 0 <;> simp [hm]

lemma shift_R {x : ℝ} {ω : Path} {N : ℕ} (h : Base x ω N) (m : ℕ) :
    shift (m+1) (R x ω) = shift (N+m+1) ω := by
  rw [R_eq h]
  funext i
  have : i + (m+1) ≠ 0 := by omega
  simp only [shift, if_neg this]
  congr 1
  omega

lemma good_R {x : ℝ} {ω : Path} (hg : Good ω) : Good (R x ω) := by
  obtain ⟨N, h⟩ := exists_base hg x
  refine ⟨fun n => ?_, fun n => by rw [mark_R h]; exact hg.2.1 _, ?_⟩
  · rw [R_eq h]
    by_cases h0 : n = 0
    · simp only [if_pos h0]; exact sub_pos.2 h.1
    · simp only [if_neg h0]; exact hg.1 _
  · have e : S (R x ω) = fun m => S ω (N + m) - x := funext (S_R h)
    rw [e]
    have h1 : Tendsto (fun m => S ω (N + m)) atTop atTop :=
      hg.2.2.comp (tendsto_atTop_mono (fun m => Nat.le_add_left m N) tendsto_id)
    simpa [sub_eq_add_neg] using h1.atTop_add (tendsto_const_nhds (x := -x))

lemma S_mono {ω : Path} (hg : Good ω) : StrictMono (S ω) :=
  strictMono_nat_of_lt_succ fun n => by rw [S_succ]; linarith [hg.1 (n+1)]

lemma S_pos {ω : Path} (hg : Good ω) (n : ℕ) : 0 < S ω n := by
  refine lt_of_lt_of_le ?_ ((S_mono hg).monotone (Nat.zero_le n))
  rw [S_zero]; exact hg.1 0

/-- Looking from `x` and then `δ` further is looking from `x + δ`. -/
lemma R_R {ω : Path} (hg : Good ω) (x : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : R δ (R x ω) = R (x + δ) ω := by
  obtain ⟨N, h⟩ := exists_base hg x
  obtain ⟨M, h'⟩ := exists_base (good_R (x := x) hg) δ
  have hM : Base (x + δ) ω (N + M) := by
    refine ⟨?_, fun m hm => ?_⟩
    · have := h'.1
      rw [S_R h] at this; linarith
    · rcases lt_or_ge m N with h1 | h1
      · exact (h.2 m h1).trans (le_add_of_nonneg_right hδ)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
        have := h'.2 k (by omega)
        rw [S_R h] at this; linarith
  rw [R_eq h', R_eq hM]
  funext i
  by_cases hi : i = 0
  · simp only [if_pos hi, S_R h, mark_R h]
    refine Prod.ext ?_ rfl
    show S ω (N + M) - x - δ = S ω (N + M) - (x + δ)
    ring
  · have : M + i ≠ 0 := by omega
    simp only [if_neg hi]
    rw [R_eq h]
    simp only [if_neg this]
    congr 1
    omega

/-- At a jump time, the configuration strictly below is the rest of the path. -/
lemma R_S {ω : Path} (hg : Good ω) (n : ℕ) : R (S ω n) ω = shift (n+1) ω := by
  have h : Base (S ω n) ω (n+1) :=
    ⟨S_mono hg (Nat.lt_succ_self n), fun m hm => (S_mono hg).monotone (by omega)⟩
  rw [R_eq h]
  funext i
  by_cases hi : i = 0
  · subst hi
    simp only [if_pos, shift, Nat.zero_add]
    refine Prod.ext ?_ rfl
    show S ω (n+1) - S ω n = (ω (n+1)).1
    rw [S_succ]; ring
  · simp only [if_neg hi, shift, add_comm]

/-! ### Memorylessness -/

/-- The first gap is shortened by `a`, on the event that it is longer than `a`. -/
noncomputable def k (h : Path → ℝ≥0∞) (a : ℝ) (ω : Path) : ℝ≥0∞ :=
  if a < (ω 0).1 then h (cons ((ω 0).1 - a, (ω 0).2) (shift 1 ω)) else 0

lemma measurable_k {h : Path → ℝ≥0∞} (hh : Measurable h) :
    Measurable fun p : ℝ × Path => k h p.1 p.2 := by
  have h1 : Measurable fun p : ℝ × Path => (p.2 0).1 :=
    ((measurable_pi_apply 0).comp measurable_snd).fst
  refine Measurable.ite (measurableSet_lt measurable_fst h1) ?_ measurable_const
  exact hh.comp (measurable_cons.comp (((h1.sub measurable_fst).prodMk
    ((measurable_pi_apply 0).comp measurable_snd).snd).prodMk
    ((measurable_shift 1).comp measurable_snd)))

lemma int_k {h : Path → ℝ≥0∞} (hh : Measurable h) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ ω, k h a ω ∂μ0 ν = ENNReal.ofReal (Real.exp (-a)) * ∫⁻ ω, h ω ∂μ0 ν := by
  have hk : Measurable (k h a) := (measurable_k hh).comp measurable_prodMk_left
  set G : ℝ → ℝ≥0∞ := fun v => ∫⁻ y, ∫⁻ ω, h (cons (v, y) ω) ∂μ0 ν ∂markLaw ν with hG
  have hGm : Measurable G := by
    have : Measurable fun p : (ℝ × ℝ) × Path => h (cons p.1 p.2) := hh.comp measurable_cons
    exact (this.lintegral_prod_right' (ν := μ0 ν)).lintegral_prod_right'
  have e1 : ∫⁻ ω, k h a ω ∂μ0 ν
      = ∫⁻ u in Ioi (0:ℝ), (Ioi a).indicator
          (fun u => ENNReal.ofReal (Real.exp (-u)) * G (u - a)) u := by
    rw [lintegral_cons ν _ hk]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    have : ∀ y ω, k h a (cons (u, y) ω) = if a < u then h (cons (u - a, y) ω) else 0 :=
      fun y ω => rfl
    simp only [this]
    by_cases hau : a < u
    · rw [indicator_of_mem (show u ∈ Ioi a from hau)]
      simp only [if_pos hau, hG]
    · rw [indicator_of_notMem (show u ∉ Ioi a from hau)]
      simp only [if_neg hau, lintegral_zero, mul_zero]
  have e2 : ∫⁻ ω, h ω ∂μ0 ν = ∫⁻ v in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-v)) * G v :=
    lintegral_cons ν h hh
  rw [e1, e2, setLIntegral_indicator measurableSet_Ioi,
    inter_eq_self_of_subset_left (Ioi_subset_Ioi ha),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  conv_lhs => rw [← lintegral_add_left_eq_self _ a]
  refine lintegral_congr fun v => ?_
  by_cases hv : 0 < v
  · rw [indicator_of_mem (show a + v ∈ Ioi a from lt_add_of_pos_right a hv),
      indicator_of_mem (show v ∈ Ioi (0:ℝ) from hv), add_sub_cancel_left, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add]
  · rw [indicator_of_notMem (show a + v ∉ Ioi a from fun c => hv (by
        have : a < a + v := c
        linarith)), indicator_of_notMem (show v ∉ Ioi (0:ℝ) from hv)]

lemma exp_total {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (Real.exp (-x)) + ∫⁻ u in Ioc (0:ℝ) x, ENNReal.ofReal (Real.exp (-(x - u)))
      = 1 := by
  have hc : Continuous fun u : ℝ => Real.exp (-(x - u)) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Ioc
    (Eventually.of_forall fun u => (Real.exp_pos _).le), ← intervalIntegral.integral_of_le hx]
  have : ∫ u in (0:ℝ)..x, Real.exp (-(x - u)) = 1 - Real.exp (-x) := by
    rw [intervalIntegral.integral_comp_sub_left (fun y => Real.exp (-y)), sub_self, sub_zero,
      intervalIntegral.integral_comp_neg (fun y => Real.exp y), neg_zero, integral_exp,
      Real.exp_zero]
  have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [this, ← ENNReal.ofReal_add (Real.exp_pos _).le (by linarith), add_sub_cancel,
    ENNReal.ofReal_one]

/-- **Memorylessness.** Seen from any `x ≥ 0`, the path has the law of the path. -/
lemma memoryless (h0 : ∀ᵐ z ∂ν, 0 ≤ z) {h : Path → ℝ≥0∞} (hh : Measurable h) {x : ℝ}
    (hx : 0 ≤ x) : ∫⁻ ω, h (R x ω) ∂μ0 ν = ∫⁻ ω, h ω ∂μ0 ν := by
  set H := ∫⁻ ω, h ω ∂μ0 ν with hH
  set Φ : ℝ × ℝ × Path → ℝ≥0∞ := fun q => (Iic x).indicator (fun u => k h (x - u) q.2.2) q.1
    with hΦ
  have hΦm : Measurable Φ := by
    have : Φ = {q : ℝ × ℝ × Path | q.1 ≤ x}.indicator (fun q => k h (x - q.1) q.2.2) := by
      funext q
      simp only [hΦ, indicator_apply, mem_Iic, mem_setOf_eq]
    rw [this]
    refine Measurable.indicator ?_ (measurableSet_le measurable_fst measurable_const)
    exact (measurable_k hh).comp ((measurable_const.sub measurable_fst).prodMk
      measurable_snd.snd)
  have dec : ∀ᵐ ω ∂μ0 ν, h (R x ω)
      = k h x ω + ∑' n, Φ (S ω n, (ω n).2, shift (n+1) ω) := by
    filter_upwards [ae_good ν h0] with ω hg
    obtain ⟨N, hN⟩ := exists_base hg x
    have term : ∀ n, n + 1 ≠ N → Φ (S ω n, (ω n).2, shift (n+1) ω) = 0 := by
      intro n hn
      simp only [hΦ]
      refine indicator_apply_eq_zero.2 fun (hS : S ω n ≤ x) => if_neg fun hc => hn ?_
      have hc' : x - S ω n < (ω (n+1)).1 := by
        simpa only [shift, Nat.zero_add] using hc
      have h1 : x < S ω (n+1) := by rw [S_succ]; linarith
      refine le_antisymm ?_ ?_
      · refine Nat.succ_le_of_lt (lt_of_not_ge fun c => ?_)
        exact absurd (hN.1.trans_le ((S_mono hg).monotone c)) (not_lt.2 hS)
      · exact le_of_not_gt fun c => absurd h1 (not_lt.2 (hN.2 _ c))
    cases N with
    | zero =>
      have hx0 : x < (ω 0).1 := by rw [← S_zero]; exact hN.1
      rw [ENNReal.tsum_eq_zero.2 fun n => term n (Nat.succ_ne_zero n), add_zero, k, if_pos hx0,
        R_eq hN]
      refine congrArg h (funext fun i => ?_)
      cases i with
      | zero => simp [cons, S_zero]
      | succ i => simp [cons, shift]
    | succ m =>
      have hm : S ω m ≤ x := hN.2 m (Nat.lt_succ_self m)
      have hk0 : k h x ω = 0 := by
        refine if_neg fun c => ?_
        rw [← S_zero] at c
        exact absurd (c.trans_le ((S_mono hg).monotone (Nat.zero_le m))) (not_lt.2 hm)
      rw [hk0, zero_add, tsum_eq_single m fun n hn => term n (by omega)]
      simp only [hΦ, indicator_of_mem (show S ω m ∈ Iic x from hm)]
      have hgap : x - S ω m < (shift (m+1) ω 0).1 := by
        have h1 := hN.1
        rw [S_succ] at h1
        simp only [shift, Nat.zero_add]
        linarith
      rw [k, if_pos hgap, R_eq hN]
      refine congrArg h (funext fun i => ?_)
      cases i with
      | zero =>
        simp only [if_pos, cons, shift, Nat.zero_add]
        refine Prod.ext ?_ rfl
        show S ω (m+1) - x = (ω (m+1)).1 - (x - S ω m)
        rw [S_succ]; ring
      | succ i =>
        have e1 : cons ((shift (m+1) ω 0).1 - (x - S ω m), (shift (m+1) ω 0).2)
            (shift 1 (shift (m+1) ω)) (i+1) = ω (i + 1 + (m+1)) := rfl
        rw [if_neg (Nat.succ_ne_zero i), e1]
        congr 1
        omega
  have hk : Measurable (k h x) := (measurable_k hh).comp measurable_prodMk_left
  have hP : ∀ u ∈ Ioi (0:ℝ), Psi ν Φ u
      = (Iic x).indicator (fun u => ENNReal.ofReal (Real.exp (-(x - u))) * H) u := by
    intro u _
    by_cases hu : u ≤ x
    · rw [indicator_of_mem (show u ∈ Iic x from hu)]
      have : ∀ y ω, Φ (u, y, ω) = k h (x - u) ω := fun y ω => by
        simp only [hΦ, indicator_of_mem (show u ∈ Iic x from hu)]
      simp only [Psi, this, lintegral_const, measure_univ, mul_one]
      exact int_k ν hh (sub_nonneg.2 hu)
    · rw [indicator_of_notMem (show u ∉ Iic x from hu)]
      have : ∀ y ω, Φ (u, y, ω) = 0 := fun y ω => by
        simp only [hΦ, indicator_of_notMem (show u ∉ Iic x from hu)]
      simp only [Psi, this, lintegral_zero]
  have hsum : ∫⁻ ω, ∑' n, Φ (S ω n, (ω n).2, shift (n+1) ω) ∂μ0 ν
      = (∫⁻ u in Ioc (0:ℝ) x, ENNReal.ofReal (Real.exp (-(x - u)))) * H := by
    rw [renewal_sum ν Φ hΦm, setLIntegral_congr_fun measurableSet_Ioi hP,
      setLIntegral_indicator measurableSet_Iic, Iic_inter_Ioi,
      lintegral_mul_const _ (by fun_prop)]
  rw [lintegral_congr_ae dec, lintegral_add_left hk, hsum, int_k ν hh hx, ← hH, ← add_mul,
    exp_total hx, one_mul]

/-! ### The market -/

abbrev Om := {ω : Path // Good ω}

noncomputable def μM : Measure Om := (μ0 ν).comap Subtype.val

lemma int_Om (h0 : ∀ᵐ z ∂ν, 0 ≤ z) (g : Path → ℝ≥0∞) :
    ∫⁻ ω : Om, g ω.1 ∂μM ν = ∫⁻ ω, g ω ∂μ0 ν := by
  have e := lintegral_subtype_comap (μ := μ0 ν) measurableSet_good g
  have r : (μ0 ν).restrict {ω : Path | Good ω} = μ0 ν :=
    Measure.restrict_eq_self_of_ae_mem (ae_good ν h0)
  exact e.trans (by rw [r])

lemma prob_Om (h0 : ∀ᵐ z ∂ν, 0 ≤ z) : IsProbabilityMeasure (μM ν) := ⟨by
  have := int_Om ν h0 (fun _ => 1)
  simpa using this⟩

/-- Time and the configuration of the strictly earlier jumps. -/
noncomputable def past (x : Om × ℝ) : ℝ × Path := (x.2, R (-Real.log x.2) x.1.1)

/-- The predictable σ-algebra. -/
noncomputable def predM : MeasurableSpace (Om × ℝ) := MeasurableSpace.comap past inferInstance

lemma measurable_past : Measurable past := by
  have h1 : Measurable fun x : Om × ℝ => (-Real.log x.2, x.1.1) :=
    (Real.measurable_log.comp measurable_snd).neg.prodMk
      (measurable_subtype_coe.comp measurable_fst)
  have h2 : Measurable fun x : Om × ℝ => R (-Real.log x.2) x.1.1 := by
    exact measurable_R.comp h1
  exact measurable_snd.prodMk h2

lemma past_meas : Measurable[predM] past := comap_measurable past

/-- jump times -/
noncomputable def Tm (ω : Om) (n : ℕ) : ℝ := Real.exp (-S ω.1 n)

lemma log_Tm (ω : Om) (n : ℕ) : -Real.log (Tm ω n) = S ω.1 n := by
  rw [Tm, Real.log_exp, neg_neg]

lemma past_Tm (ω : Om) (n : ℕ) : past (ω, Tm ω n) = (Tm ω n, shift (n+1) ω.1) := by
  unfold past
  simp only [log_Tm, R_S ω.2]

lemma Tm_lt_iff (ω : Om) {s : ℝ} (hs : 0 < s) (n : ℕ) : Tm ω n < s ↔ -Real.log s < S ω.1 n := by
  rw [Tm, ← Real.lt_log_iff_exp_lt hs, neg_lt]

lemma lt_Tm_iff (ω : Om) {s : ℝ} (hs : 0 < s) (n : ℕ) : s < Tm ω n ↔ S ω.1 n < -Real.log s := by
  rw [Tm, ← Real.log_lt_iff_lt_exp hs, lt_neg]

/-- A predictable integrand is a function of time, the earlier jumps and the mark. -/
lemma factor {f : (Om × ℝ) × ℝ → ℝ≥0∞} (hf : Measurable[predM.prod inferInstance] f) :
    ∃ G : (ℝ × Path) × ℝ → ℝ≥0∞, Measurable G ∧ ∀ p, f p = G (past p.1, p.2) := by
  have e : (predM.prod inferInstance : MeasurableSpace ((Om × ℝ) × ℝ))
      = MeasurableSpace.comap (Prod.map past (id : ℝ → ℝ)) inferInstance := by
    rw [show (inferInstance : MeasurableSpace ((ℝ × Path) × ℝ))
        = (inferInstance : MeasurableSpace (ℝ × Path)).prod inferInstance from rfl]
    simp only [predM, MeasurableSpace.prod, MeasurableSpace.comap_sup,
      MeasurableSpace.comap_comp]
    rfl
  rw [e] at hf
  obtain ⟨G, hG, h⟩ := hf.exists_eq_measurable_comp
  exact ⟨G, hG, fun p => congrFun h p⟩

lemma integral_pred_M (g : Om × ℝ → ℝ≥0∞) (hg : Measurable[predM] g) :
    Measurable[predM] fun x => ∫⁻ u in Ioc (0:ℝ) x.2, g (x.1, u) := by
  obtain ⟨G, hG, e⟩ := Measurable.exists_eq_measurable_comp (f := past) hg
  set H : ℝ × Path → ℝ≥0∞ := fun q => ∫⁻ u, {p : (ℝ × Path) × ℝ | p.2 ∈ Ioc 0 p.1.1}.indicator
      (fun p => G (p.2, R (Real.log (p.1.1 / p.2)) p.1.2)) (q, u) with hH
  have hHm : Measurable H := by
    refine Measurable.lintegral_prod_right' (ν := volume)
      (f := {p : (ℝ × Path) × ℝ | p.2 ∈ Ioc 0 p.1.1}.indicator
        (fun p => G (p.2, R (Real.log (p.1.1 / p.2)) p.1.2))) (Measurable.indicator ?_ ?_)
    · have h1 : Measurable fun p : (ℝ × Path) × ℝ => (Real.log (p.1.1 / p.2), p.1.2) :=
        (Real.measurable_log.comp (measurable_fst.fst.div measurable_snd)).prodMk
          measurable_fst.snd
      have h2 : Measurable fun p : (ℝ × Path) × ℝ => R (Real.log (p.1.1 / p.2)) p.1.2 := by
        exact measurable_R.comp h1
      exact hG.comp (measurable_snd.prodMk h2)
    · have a : MeasurableSet {p : (ℝ × Path) × ℝ | (0:ℝ) < p.2} :=
        measurableSet_lt measurable_const measurable_snd
      have b : MeasurableSet {p : (ℝ × Path) × ℝ | p.2 ≤ p.1.1} :=
        measurableSet_le measurable_snd measurable_fst.fst
      exact a.inter b
  have key : (fun x : Om × ℝ => ∫⁻ u in Ioc (0:ℝ) x.2, g (x.1, u)) = H ∘ past := by
    funext x
    obtain ⟨ω, s⟩ := x
    rw [← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun u => ?_
    by_cases hu : u ∈ Ioc 0 s
    · have hs : 0 < s := hu.1.trans_le hu.2
      have hmem : ((past (ω, s), u) : (ℝ × Path) × ℝ)
          ∈ {p : (ℝ × Path) × ℝ | p.2 ∈ Ioc 0 p.1.1} := hu
      rw [indicator_of_mem hu, indicator_of_mem hmem]
      have hδ : 0 ≤ Real.log (s / u) := Real.log_nonneg ((one_le_div hu.1).2 hu.2)
      have : -Real.log s + Real.log (s / u) = -Real.log u := by
        rw [Real.log_div hs.ne' hu.1.ne']; ring
      rw [e]
      show G (past (ω, u)) = G (u, R (Real.log (s / u)) (R (-Real.log s) ω.1))
      rw [R_R ω.2 _ hδ, this]
      rfl
    · have hmem : ((past (ω, s), u) : (ℝ × Path) × ℝ)
          ∉ {p : (ℝ × Path) × ℝ | p.2 ∈ Ioc 0 p.1.1} := hu
      rw [indicator_of_notMem hu, indicator_of_notMem hmem]
  rw [key]
  exact hHm.comp past_meas

lemma past_pred_M (f : (Om × ℝ) × ℝ → ℝ≥0∞) (hf : Measurable[predM.prod inferInstance] f) :
    Measurable[predM] fun x => ∑' n, {n | n ∈ (univ : Set ℕ) ∧ Tm x.1 n < x.2}.indicator
      (fun n => f ((x.1, Tm x.1 n), (x.1.1 n).2)) n := by
  obtain ⟨G, hG, e⟩ := factor hf
  set H : ℝ × Path → ℝ≥0∞ := fun q => {q : ℝ × Path | 0 < q.1}.indicator
    (fun q => ∑' m, G ((q.1 * Real.exp (-S q.2 m), shift (m+1) q.2), (q.2 m).2)) q with hH
  have hHm : Measurable H := by
    refine Measurable.indicator (Measurable.tsum fun m => hG.comp ?_)
      (measurableSet_lt measurable_const measurable_fst)
    exact ((measurable_fst.mul (((measurable_S m).comp measurable_snd).neg.exp)).prodMk
      ((measurable_shift _).comp measurable_snd)).prodMk
      ((measurable_pi_apply m).comp measurable_snd).snd
  have key : (fun x : Om × ℝ => ∑' n, {n | n ∈ (univ : Set ℕ) ∧ Tm x.1 n < x.2}.indicator
      (fun n => f ((x.1, Tm x.1 n), (x.1.1 n).2)) n) = H ∘ past := by
    funext x
    obtain ⟨ω, s⟩ := x
    by_cases hs : 0 < s
    swap
    · have h1 : H (past (ω, s)) = 0 :=
        indicator_of_notMem (show past (ω, s) ∉ {q : ℝ × Path | 0 < q.1} from hs) _
      rw [Function.comp, h1]
      refine ENNReal.tsum_eq_zero.2 fun n => indicator_of_notMem (fun c => hs ?_) _
      exact (Real.exp_pos _).trans c.2
    have h1 : H (past (ω, s)) = ∑' m, G ((s * Real.exp (-S (R (-Real.log s) ω.1) m),
        shift (m+1) (R (-Real.log s) ω.1)), (R (-Real.log s) ω.1 m).2) :=
      indicator_of_mem (show past (ω, s) ∈ {q : ℝ × Path | 0 < q.1} from hs) _
    rw [Function.comp, h1]
    obtain ⟨N, hN⟩ := exists_base ω.2 (-Real.log s)
    have hmem : ∀ n, n ∈ {n | n ∈ (univ : Set ℕ) ∧ Tm ω n < s} ↔ N ≤ n := by
      intro n
      show (True ∧ Tm ω n < s) ↔ N ≤ n
      rw [true_and, Tm_lt_iff ω hs]
      constructor
      · intro h
        exact le_of_not_gt fun c => absurd h (not_lt.2 (hN.2 n c))
      · intro h
        exact hN.1.trans_le ((S_mono ω.2).monotone h)
    set a : ℕ → ℝ≥0∞ := fun n => {n | n ∈ (univ : Set ℕ) ∧ Tm ω n < s}.indicator
      (fun n => f ((ω, Tm ω n), (ω.1 n).2)) n with ha
    have ha0 : ∑ i ∈ Finset.range N, a i = 0 := Finset.sum_eq_zero fun i hi =>
      indicator_of_notMem (fun c => absurd ((hmem i).1 c) (by
        have := Finset.mem_range.1 hi; omega)) _
    have hsplit : ∑' n, a n = ∑' m, a (m + N) := by
      rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := N), ha0, zero_add]
    show ∑' n, a n = _
    rw [hsplit]
    refine tsum_congr fun m => ?_
    have h2 : a (m + N) = f ((ω, Tm ω (m+N)), (ω.1 (m+N)).2) :=
      indicator_of_mem ((hmem _).2 (Nat.le_add_left N m)) _
    have h3 : s * Real.exp (-S (R (-Real.log s) ω.1) m) = Tm ω (m+N) := by
      rw [S_R hN, Tm, add_comm N m]
      conv_lhs => rw [← Real.exp_log hs]
      rw [← Real.exp_add, Real.exp_log hs]
      congr 1
      ring
    rw [h2, e, past_Tm, h3, shift_R hN, mark_R hN, add_comm N m]
  rw [key]
  exact hHm.comp past_meas

/-- change of variables `s = e^{-u}` -/
lemma change_var (g : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioc (0:ℝ) 1, ENNReal.ofReal s⁻¹ * g s = ∫⁻ u in Ioi (0:ℝ), g (Real.exp (-u)) := by
  have himg : (fun u => Real.exp (-u)) '' Ioi (0:ℝ) = Ioo 0 1 := by
    ext s
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (neg_lt_zero.2 hu)⟩
    · rintro ⟨h0, h1⟩
      refine ⟨-Real.log s, neg_pos.2 (Real.log_neg h0 h1), ?_⟩
      simp only [neg_neg, Real.exp_log h0]
  have hd : ∀ u ∈ Ioi (0:ℝ), HasDerivWithinAt (fun u => Real.exp (-u))
      (-Real.exp (-u)) (Ioi 0) u := by
    intro u _
    have := (hasDerivAt_neg u).exp
    simpa using this.hasDerivWithinAt
  have hinj : InjOn (fun u => Real.exp (-u)) (Ioi (0:ℝ)) := fun a _ b _ h =>
    neg_injective (Real.exp_injective h)
  rw [← setLIntegral_congr (Ioo_ae_eq_Ioc (μ := volume) (a := 0) (b := 1)), ← himg,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hinj]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  show ENNReal.ofReal |-Real.exp (-u)| * (ENNReal.ofReal (Real.exp (-u))⁻¹ * g (Real.exp (-u)))
    = g (Real.exp (-u))
  rw [abs_neg, abs_of_pos (Real.exp_pos _), ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_inv_cancel₀ (Real.exp_pos _).ne',
    ENNReal.ofReal_one, one_mul]

/-- **The compensation formula.** -/
lemma comp_M (h0 : ∀ᵐ z ∂ν, 0 ≤ z) (f : (Om × ℝ) × ℝ → ℝ≥0∞)
    (hf : Measurable[predM.prod inferInstance] f) :
    ∫⁻ ω, ∑' n, (univ : Set ℕ).indicator (fun n => f ((ω, Tm ω n), (ω.1 n).2)) n ∂μM ν
      = ∫⁻ ω, (∫⁻ s in Ioc (0:ℝ) 1, ENNReal.ofReal s⁻¹ *
          (2⁻¹ * f ((ω, s), -(1/2)) + 2⁻¹ * ∫⁻ z, f ((ω, s), z) ∂ν)) ∂μM ν := by
  obtain ⟨G, hG, e⟩ := factor hf
  set Φ : ℝ × ℝ × Path → ℝ≥0∞ := fun q => G ((Real.exp (-q.1), q.2.2), q.2.1) with hΦ
  have hΦm : Measurable Φ := hG.comp (((measurable_fst.neg.exp).prodMk
    measurable_snd.snd).prodMk measurable_snd.fst)
  set K : ℝ × Path → ℝ≥0∞ := fun q => ∫⁻ y, G (q, y) ∂markLaw ν with hK
  have hKm : Measurable K := hG.lintegral_prod_right'
  -- left side
  have lhs : ∫⁻ ω, ∑' n, (univ : Set ℕ).indicator (fun n => f ((ω, Tm ω n), (ω.1 n).2)) n ∂μM ν
      = ∫⁻ u in Ioi (0:ℝ), ∫⁻ ω, K (Real.exp (-u), ω) ∂μ0 ν := by
    have a : ∀ ω : Om, ∑' n, (univ : Set ℕ).indicator
          (fun n => f ((ω, Tm ω n), (ω.1 n).2)) n
        = ∑' n, Φ (S ω.1 n, (ω.1 n).2, shift (n+1) ω.1) := by
      intro ω
      refine tsum_congr fun n => ?_
      rw [indicator_of_mem (mem_univ n), e, past_Tm]
      rfl
    simp only [a]
    rw [int_Om ν h0 (fun ω => ∑' n, Φ (S ω n, (ω n).2, shift (n+1) ω)), renewal_sum ν Φ hΦm]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    show ∫⁻ y, ∫⁻ ω, G ((Real.exp (-u), ω), y) ∂μ0 ν ∂markLaw ν
      = ∫⁻ ω, ∫⁻ y, G ((Real.exp (-u), ω), y) ∂markLaw ν ∂μ0 ν
    refine lintegral_lintegral_swap ?_
    exact (hG.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)).aemeasurable
  -- right side
  have rhs : ∫⁻ ω, (∫⁻ s in Ioc (0:ℝ) 1, ENNReal.ofReal s⁻¹ *
        (2⁻¹ * f ((ω, s), -(1/2)) + 2⁻¹ * ∫⁻ z, f ((ω, s), z) ∂ν)) ∂μM ν
      = ∫⁻ s in Ioc (0:ℝ) 1, ENNReal.ofReal s⁻¹ * ∫⁻ ω, K (s, ω) ∂μ0 ν := by
    have a : ∀ (ω : Om) (s : ℝ), 2⁻¹ * f ((ω, s), -(1/2)) + 2⁻¹ * ∫⁻ z, f ((ω, s), z) ∂ν
        = K (s, R (-Real.log s) ω.1) := by
      intro ω s
      simp only [e, hK]
      exact (lintegral_markLaw ν (fun y => G (past (ω, s), y))
        (hG.comp measurable_prodMk_left)).symm
    simp only [a]
    have hm : Measurable fun p : Path × ℝ => ENNReal.ofReal p.2⁻¹
        * K (p.2, R (-Real.log p.2) p.1) :=
      (measurable_snd.inv.ennreal_ofReal).mul (hKm.comp (measurable_snd.prodMk
        (measurable_R.comp ((Real.measurable_log.comp measurable_snd).neg.prodMk
          measurable_fst))))
    rw [int_Om ν h0 (fun ω => ∫⁻ s in Ioc (0:ℝ) 1,
        ENNReal.ofReal s⁻¹ * K (s, R (-Real.log s) ω)),
      lintegral_lintegral_swap (f := fun ω s => ENNReal.ofReal s⁻¹ * K (s, R (-Real.log s) ω))
        hm.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioc fun s (hs : s ∈ Ioc (0:ℝ) 1) => ?_
    show ∫⁻ ω, ENNReal.ofReal s⁻¹ * K (s, R (-Real.log s) ω) ∂μ0 ν = _
    have hKs : Measurable fun ω => K (s, ω) := hKm.comp measurable_prodMk_left
    have hx : 0 ≤ -Real.log s := neg_nonneg.2 (Real.log_nonpos hs.1.le hs.2)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, memoryless ν h0 hKs hx]
  rw [lhs, rhs, change_var]

/-- **A market exists**, for every law of the up mark. -/
noncomputable def market (h0 : ∀ᵐ z ∂ν, 0 ≤ z) : Market Om ν where
  μ := μM ν
  prob := prob_Om ν h0
  pred := predM
  pred_le := measurable_past.comap_le
  J := fun _ => univ
  T := Tm
  Y := fun ω n => (ω.1 n).2
  J_meas := fun _ => MeasurableSet.const _
  T_meas := fun n => (((measurable_S n).comp measurable_subtype_coe).neg).exp
  Y_meas := fun n => ((measurable_pi_apply n).comp measurable_subtype_coe).snd
  T_mem := fun ω n _ => ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (neg_nonpos.2 (S_pos ω.2 n).le)⟩
  fin := fun ω s hs => by
    refine Set.Finite.subset (s := {n | S ω.1 n < -Real.log s}) ?_
      fun n hn => (lt_Tm_iff ω hs n).1 hn.2
    obtain ⟨N, hN⟩ := exists_base ω.2 (-Real.log s)
    refine (Set.finite_Iio (N : ℕ)).subset fun n (hn : S ω.1 n < -Real.log s) => ?_
    refine Set.mem_Iio.2 (lt_of_not_ge fun c => ?_)
    exact absurd (hN.1.trans_le ((S_mono ω.2).monotone c)) (not_lt.2 hn.le)
  inj := fun ω a _ b _ h =>
    (S_mono ω.2).injective (neg_injective (Real.exp_injective h))
  marks := fun ω n _ => ω.2.2.1 n
  time_pred := measurable_fst.comp past_meas
  integral_pred := integral_pred_M
  past_pred := past_pred_M
  comp := comp_M ν h0

/-! ### `pred` contains the predictable σ-algebra of the jumps -/

/-- The natural filtration of the marked point process: what is known at time `s`. -/
def Fs (s : ℝ) : MeasurableSpace Om :=
  MeasurableSpace.generateFrom
    {A | ∃ B C : Set ℝ, MeasurableSet B ∧ MeasurableSet C ∧
      A = {ω | ∃ n, Tm ω n ∈ B ∧ Tm ω n ≤ s ∧ (ω.1 n).2 ∈ C}}

/-- Every predictable rectangle `A × (s,t]`, `A` known at `s`, is in `predM`. -/
theorem predictable_rectangle {s t : ℝ} {A : Set Om} (hA : MeasurableSet[Fs s] A) :
    MeasurableSet[predM] (A ×ˢ Ioc s t) := by
  have htime : Measurable[predM] (Prod.snd : Om × ℝ → ℝ) := measurable_fst.comp past_meas
  have key : MeasurableSet[predM] (A ×ˢ univ ∩ Prod.snd ⁻¹' Ioi s) := by
    induction A, hA using MeasurableSpace.generateFrom_induction with
    | hC A hA _ =>
      obtain ⟨B, C, hB, hC, rfl⟩ := hA
      set f : (Om × ℝ) × ℝ → ℝ≥0∞ := fun p =>
        (B ∩ Iic s).indicator 1 p.1.2 * C.indicator 1 p.2 with hf
      have hfm : Measurable[predM.prod inferInstance] f := by
        let := predM
        exact ((measurable_one.indicator (hB.inter measurableSet_Iic)).comp
          (htime.comp measurable_fst)).mul
          ((measurable_one.indicator hC).comp measurable_snd)
      have h1 := past_pred_M f hfm
      have e : {ω : Om | ∃ n, Tm ω n ∈ B ∧ Tm ω n ≤ s ∧ (ω.1 n).2 ∈ C} ×ˢ univ
            ∩ Prod.snd ⁻¹' Ioi s
          = (fun x : Om × ℝ => ∑' n, {n | n ∈ (univ : Set ℕ) ∧ Tm x.1 n < x.2}.indicator
              (fun n => f ((x.1, Tm x.1 n), (x.1.1 n).2)) n) ⁻¹' {0}ᶜ
            ∩ Prod.snd ⁻¹' Ioi s := by
        ext ⟨ω, u⟩
        simp only [mem_inter_iff, mem_prod, mem_univ, and_true, mem_preimage, mem_Ioi,
          mem_compl_iff, mem_singleton_iff, ENNReal.tsum_eq_zero, not_forall, mem_setOf_eq]
        refine and_congr_left fun hu => exists_congr fun n => ?_
        constructor
        · rintro ⟨h1, h2, h3⟩
          have hm : n ∈ {n : ℕ | True ∧ Tm ω n < u} := ⟨trivial, h2.trans_lt hu⟩
          rw [indicator_of_mem hm]
          simp [hf, h1, h2, h3]
        · intro h
          have h' := (indicator_apply_ne_zero.1 h).2
          simp only [Function.mem_support, hf] at h'
          obtain ⟨a, b⟩ := mul_ne_zero_iff.1 h'
          have a' := (indicator_apply_ne_zero.1 a).1
          have b' := (indicator_apply_ne_zero.1 b).1
          exact ⟨a'.1, a'.2, b'⟩
      rw [e]
      exact (h1 (measurableSet_singleton 0).compl).inter (htime measurableSet_Ioi)
    | empty => simp
    | compl A _ ih =>
      have e : Aᶜ ×ˢ (univ : Set ℝ) ∩ Prod.snd ⁻¹' Ioi s
          = Prod.snd ⁻¹' Ioi s \ (A ×ˢ univ ∩ Prod.snd ⁻¹' Ioi s) := by
        ext ⟨ω, u⟩
        simp only [mem_inter_iff, mem_prod, mem_compl_iff, mem_univ, and_true, mem_preimage,
          Set.mem_sdiff]
        tauto
      rw [e]
      exact (htime measurableSet_Ioi).diff ih
    | iUnion g _ ih =>
      rw [iUnion_prod_const, iUnion_inter]
      exact MeasurableSet.iUnion ih
  have e : A ×ˢ Ioc s t = (A ×ˢ univ ∩ Prod.snd ⁻¹' Ioi s) ∩ Prod.snd ⁻¹' Ioc s t := by
    ext ⟨ω, u⟩
    simp only [mem_prod, mem_inter_iff, mem_univ, and_true, mem_preimage, mem_Ioi, mem_Ioc]
    tauto
  rw [e]
  exact key.inter (htime measurableSet_Ioc)

end Build

/-! ## Theorem 1 without assumptions -/

/-- There are a law `ν` of the up mark and a market (marked Poisson process with intensity
`dt/t`, marks `-1/2` or `Z ~ ν`, predictable σ-algebra containing that of the jumps) in which
every admissible strategy with nonnegative gains gains nothing, while `rho = a/δ` exists and
`∫ rho dX` diverges at 0. -/
theorem instant_arbitrage_not_always :
    ∃ ν : Measure ℝ, Law ν ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (M : Market Ω ν),
      (∀ H : M.Strategy, ∀ᵐ ω ∂M.μ, ∀ t ∈ Icc (0:ℝ) 1, H.C ω t = 0) ∧
      ∃ a ∈ Ioo (0:ℝ) 2, ∫ z, z / (1 + a * z) ∂ν = 1 / (2 - a) ∧
        ∀ᵐ ω ∂M.μ, ¬ ∃ P : ℝ → ℝ, (∃ p, Tendsto P (𝓝[>] 0) (𝓝 p)) ∧
          ∀ s t, 0 < s → s ≤ t → t ≤ 1 → ∀ S : Finset ℕ,
            (∀ n, n ∈ S ↔ n ∈ M.J ω ∧ M.T ω n ∈ Ioc s t) →
            P t - P s = ∑ n ∈ S, a * M.Y ω n := by
  refine ⟨_, law_example, ?_⟩
  have hν := law_example
  have := hν.prob
  set M := Build.market _ hν.nonneg with hM
  obtain ⟨a, ha, hroot⟩ := rho_exists hν
  exact ⟨Build.Om, inferInstance, M, fun H => M.no_instant_arbitrage hν H, a, ha, hroot,
    M.rho_not_integrable hν.prob ha.1⟩

end Entry200

namespace Entry200

/-! ## The scale `δ`, jumps of both signs, and the first order condition for `rho` -/

/-- **A scale `δ` exists** for every law of the up mark: `δ > 0` deterministic with
`Σ δ_t |Δy_t| < ∞`. -/
theorem delta_exists {Ω : Type*} [MeasurableSpace Ω] {ν : Measure ℝ} (M : Market Ω ν)
    (hν : Law ν) :
    ∃ δ : ℝ → ℝ, Measurable δ ∧ (∀ t, 0 < t → 0 < δ t) ∧
      ∀ᵐ ω ∂M.μ, Summable ((M.J ω).indicator fun n => δ (M.T ω n) * |M.Y ω n|) := by
  classical
  have := hν.prob
  have := M.prob
  have hex : ∀ t : ℝ, ∃ k : ℕ, 0 < t → ν {z | (k:ℝ) + 1 < z} ≤ ENNReal.ofReal t := by
    intro t
    by_cases ht : 0 < t
    swap
    · exact ⟨0, fun h => absurd h ht⟩
    have h1 : Tendsto (fun k : ℕ => ν {z | (k:ℝ) + 1 < z}) atTop (𝓝 0) := by
      have anti : Antitone fun k : ℕ => {z : ℝ | (k:ℝ) + 1 < z} := fun a b hab z hz => by
        have h2 : (a:ℝ) ≤ b := Nat.cast_le.2 hab
        have h3 : (b:ℝ) + 1 < z := hz
        show (a:ℝ) + 1 < z
        linarith
      have h := tendsto_measure_iInter_atTop (μ := ν) (s := fun k : ℕ => {z : ℝ | (k:ℝ) + 1 < z})
        (fun k => (measurableSet_lt measurable_const measurable_id).nullMeasurableSet) anti
        ⟨0, measure_ne_top _ _⟩
      have e : (⋂ k : ℕ, {z : ℝ | (k:ℝ) + 1 < z}) = ∅ := by
        refine eq_empty_of_forall_notMem fun z hz => ?_
        obtain ⟨k, hk⟩ := exists_nat_gt z
        have : (k:ℝ) + 1 < z := mem_iInter.1 hz k
        linarith
      rwa [e, measure_empty] at h
    obtain ⟨k, hk⟩ := (h1.eventually_lt_const (ENNReal.ofReal_pos.2 ht)).exists
    exact ⟨k, fun _ => hk.le⟩
  set q : ℝ → ℝ := fun t => (Nat.find (hex t) : ℝ) + 1 with hq
  have hqm : Measurable q := by
    have hN : Measurable fun t => Nat.find (hex t) := by
      refine measurable_find hex fun k => ?_
      have : {t : ℝ | 0 < t → ν {z | (k:ℝ) + 1 < z} ≤ ENNReal.ofReal t}
          = {t | 0 < t}ᶜ ∪ {t | ν {z | (k:ℝ) + 1 < z} ≤ ENNReal.ofReal t} := by
        ext t
        simp only [mem_setOf_eq, mem_union, mem_compl_iff]
        exact imp_iff_not_or
      rw [this]
      exact (measurableSet_lt measurable_const measurable_id).compl.union
        (measurableSet_le measurable_const ENNReal.measurable_ofReal)
    exact ((measurable_of_countable fun k : ℕ => (k:ℝ)).comp hN).add_const 1
  have hq1 : ∀ t, 1 ≤ q t := fun t => le_add_of_nonneg_left (Nat.cast_nonneg _)
  have htail : ∀ t, 0 < t → ν {z | q t < z} ≤ ENNReal.ofReal t := fun t ht =>
    Nat.find_spec (hex t) ht
  refine ⟨fun t => t / q t, measurable_id.div hqm,
    fun t ht => div_pos ht (lt_of_lt_of_le zero_lt_one (hq1 t)), ?_⟩
  set f : (Ω × ℝ) × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal p.1.2 with hf
  set g : (Ω × ℝ) × ℝ → ℝ≥0∞ := fun p =>
    {p : (Ω × ℝ) × ℝ | q p.1.2 < p.2}.indicator 1 p with hg
  have hfm : Measurable[M.pred.prod inferInstance] f := by
    let := M.pred
    exact (M.time_pred.comp measurable_fst).ennreal_ofReal
  have hgm : Measurable[M.pred.prod inferInstance] g := by
    let := M.pred
    exact measurable_one.indicator
      (measurableSet_lt (hqm.comp (M.time_pred.comp measurable_fst)) measurable_snd)
  have hfin : ∀ k : (Ω × ℝ) × ℝ → ℝ≥0∞, Measurable[M.pred.prod inferInstance] k →
      (∀ ω s, s ∈ Ioc (0:ℝ) 1 → M.lam k (ω, s) ≤ 1) → ∀ᵐ ω ∂M.μ, M.jsum k ω < ∞ := by
    intro k hk hle
    have h1 : ∫⁻ ω, M.jsum k ω ∂M.μ ≤ 1 := by
      have h2 : ∫⁻ ω, M.jsum k ω ∂M.μ
          = ∫⁻ ω, (∫⁻ s in Ioc (0:ℝ) 1, M.lam k (ω, s)) ∂M.μ := M.comp k hk
      rw [h2]
      refine (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) fun ω => ?_).trans (by simp)
      refine (setLIntegral_mono measurable_const fun s hs => hle ω s hs).trans ?_
      simp
    exact ae_lt_top (M.jsum_meas hk) (ne_of_lt (h1.trans_lt ENNReal.one_lt_top))
  have lf : ∀ ω s, s ∈ Ioc (0:ℝ) 1 → M.lam f (ω, s) ≤ 1 := by
    intro ω s hs
    have h2 : (2⁻¹ * ENNReal.ofReal s + 2⁻¹ * ∫⁻ _ : ℝ, ENNReal.ofReal s ∂ν)
        = ENNReal.ofReal s := by
      rw [lintegral_const, measure_univ, mul_one, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    show ENNReal.ofReal s⁻¹ * (2⁻¹ * ENNReal.ofReal s + 2⁻¹ * ∫⁻ _ : ℝ, ENNReal.ofReal s ∂ν) ≤ 1
    rw [h2, ← ENNReal.ofReal_mul (inv_nonneg.2 hs.1.le), inv_mul_cancel₀ hs.1.ne',
      ENNReal.ofReal_one]
  have lg : ∀ ω s, s ∈ Ioc (0:ℝ) 1 → M.lam g (ω, s) ≤ 1 := by
    intro ω s hs
    have a : g ((ω, s), -(1/2)) = 0 := by
      refine indicator_of_notMem (fun c : q s < -(1/2) => ?_) _
      linarith [hq1 s]
    have b : ∫⁻ z, g ((ω, s), z) ∂ν ≤ ENNReal.ofReal s := by
      have e : (fun z => g ((ω, s), z)) = {z | q s < z}.indicator 1 := by
        funext z
        rfl
      rw [e]
      exact (lintegral_indicator_one (measurableSet_Ioi (a := q s))).trans_le (htail s hs.1)
    show ENNReal.ofReal s⁻¹ * (2⁻¹ * g ((ω, s), -(1/2)) + 2⁻¹ * ∫⁻ z, g ((ω, s), z) ∂ν) ≤ 1
    rw [a, mul_zero, zero_add]
    have c : 2⁻¹ * ∫⁻ z, g ((ω, s), z) ∂ν ≤ ENNReal.ofReal s :=
      (mul_le_of_le_one_left' (ENNReal.inv_le_one.2 one_le_two)).trans b
    refine (mul_le_mul_of_nonneg_left c zero_le).trans ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hs.1.le), inv_mul_cancel₀ hs.1.ne', ENNReal.ofReal_one]
  filter_upwards [hfin f hfm lf, hfin g hgm lg] with ω h1 h2
  -- finitely many up jumps exceed `q`
  have hF : {n | n ∈ M.J ω ∧ q (M.T ω n) < M.Y ω n}.Finite := by
    have h3 := ENNReal.finite_const_le_of_tsum_ne_top h2.ne (one_ne_zero)
    refine h3.subset fun n hn => ?_
    show (1:ℝ≥0∞) ≤ (M.J ω).indicator (fun n => g ((ω, M.T ω n), M.Y ω n)) n
    have e : g ((ω, M.T ω n), M.Y ω n) = 1 := indicator_of_mem
      (show ((ω, M.T ω n), M.Y ω n) ∈ {p : (Ω × ℝ) × ℝ | q p.1.2 < p.2} from hn.2) _
    rw [indicator_of_mem hn.1, e]
  have s1 : Summable fun n => ((M.J ω).indicator
      (fun n => f ((ω, M.T ω n), M.Y ω n)) n).toReal := ENNReal.summable_toReal h1.ne
  set a : ℕ → ℝ := (M.J ω).indicator fun n => M.T ω n / q (M.T ω n) * |M.Y ω n| with ha
  set b : ℕ → ℝ := {n | n ∈ M.J ω ∧ q (M.T ω n) < M.Y ω n}.indicator a with hb
  have s2 : Summable b := by
    refine summable_of_ne_finset_zero (s := hF.toFinset) fun n hn => ?_
    exact indicator_of_notMem (fun c => hn (hF.mem_toFinset.2 c)) _
  have a0 : ∀ n, 0 ≤ a n := by
    intro n
    refine indicator_nonneg (fun n hn => mul_nonneg (div_nonneg (M.T_mem ω n hn).1.le
      (le_trans zero_le_one (hq1 _))) (abs_nonneg _)) n
  refine Summable.of_nonneg_of_le a0 (fun n => ?_) (s1.add s2)
  by_cases hn : n ∈ M.J ω
  swap
  · rw [show a n = 0 from indicator_of_notMem hn _]
    exact add_nonneg ENNReal.toReal_nonneg (indicator_nonneg (fun n _ => a0 n) n)
  have hT := (M.T_mem ω n hn).1
  rw [indicator_of_mem hn]
  have e1 : (f ((ω, M.T ω n), M.Y ω n)).toReal = M.T ω n := ENNReal.toReal_ofReal hT.le
  rw [e1]
  by_cases hc : q (M.T ω n) < M.Y ω n
  · rw [show b n = a n from indicator_of_mem (show n ∈ {n | n ∈ M.J ω ∧
      q (M.T ω n) < M.Y ω n} from ⟨hn, hc⟩) _]
    exact le_add_of_nonneg_left hT.le
  · have hY : |M.Y ω n| ≤ q (M.T ω n) := by
      rcases M.marks ω n hn with h | h
      · rw [h, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
        linarith [hq1 (M.T ω n)]
      · rw [abs_of_nonneg h]; exact not_lt.1 hc
    have hq0 : 0 < q (M.T ω n) := lt_of_lt_of_le zero_lt_one (hq1 _)
    have : a n ≤ M.T ω n := by
      rw [show a n = M.T ω n / q (M.T ω n) * |M.Y ω n| from indicator_of_mem hn _]
      refine (mul_le_mul_of_nonneg_left hY (div_nonneg hT.le hq0.le)).trans_eq ?_
      rw [div_mul_cancel₀ _ hq0.ne']
    exact this.trans (le_add_of_nonneg_right (indicator_nonneg (fun n _ => a0 n) n))

/-- **No immediate arbitrage.** `X` has no continuous part and no drift beyond its jumps, and for
every position `ξ ≠ 0` and every scale `d = δ_t > 0` the jumps `d y` with `ξ d y < 0` have
positive intensity: down jumps if `ξ > 0`, up jumps if `ξ < 0`. -/
theorem jumps_of_both_signs {ν : Measure ℝ} (hν : Law ν) {ξ d : ℝ} (hξ : ξ ≠ 0) (hd : 0 < d) :
    0 < Build.markLaw ν {y | ξ * (d * y) < 0} := by
  have := hν.prob
  unfold Build.markLaw
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  have h2 : (2⁻¹ : ℝ≥0∞) ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top
  rcases lt_or_gt_of_ne hξ with h | h
  · have hpos : ν {y | ξ * (d * y) < 0} ≠ 0 := by
      intro h0
      have e : {y : ℝ | ξ * (d * y) < 0} = {y | 0 < y} := by
        ext y
        simp only [mem_setOf_eq]
        rw [← mul_assoc]
        have hxd : ξ * d < 0 := mul_neg_of_neg_of_pos h hd
        constructor
        · intro c
          exact pos_of_mul_neg_right c hxd.le
        · intro c
          exact mul_neg_of_neg_of_pos hxd c
      rw [e] at h0
      have hz : ∀ᵐ z ∂ν, ENNReal.ofReal (V z) = 0 := by
        have : ∀ᵐ z ∂ν, ¬ 0 < z := by
          rw [ae_iff]; simpa only [not_not] using h0
        filter_upwards [this, hν.nonneg] with z a b
        have : z = 0 := le_antisymm (not_lt.1 a) b
        simp [V, this]
      have := hν.mean
      rw [lintegral_congr_ae hz, lintegral_zero] at this
      exact ENNReal.zero_ne_top this
    exact lt_of_lt_of_le (pos_iff_ne_zero.2 (mul_ne_zero h2 hpos)) le_add_self
  · have hmem : (-(1/2) : ℝ) ∈ {y | ξ * (d * y) < 0} := by
      show ξ * (d * -(1/2)) < 0
      have := mul_pos h hd
      linarith [show ξ * (d * -(1/2)) = -(ξ * d) / 2 by ring]
    rw [Measure.dirac_apply_of_mem hmem, mul_one]
    exact lt_of_lt_of_le (pos_iff_ne_zero.2 h2) le_self_add

/-- **The root gives `ρ = a/δ`.** With `a` the root and `d = δ_t`, the fraction `a/d` keeps the
wealth positive, and the relative rate of return `∫ (p - a/d) d y / (1 + (a/d) d y)` of every
other fraction `p` against it is zero (the integral against the jump measure, up to `1/t`). -/
theorem rho_is_first_order {ν : Measure ℝ} (hν : Law ν) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 2)
    (hroot : ∫ z, z / (1 + a * z) ∂ν = 1 / (2 - a)) {d : ℝ} (hd : 0 < d) :
    (∀ᵐ y ∂Build.markLaw ν, 0 < 1 + a / d * (d * y)) ∧
    ∀ p : ℝ, Integrable (fun y => (p - a / d) * (d * y) / (1 + a / d * (d * y)))
        (Build.markLaw ν) ∧
      ∫ y, (p - a / d) * (d * y) / (1 + a / d * (d * y)) ∂Build.markLaw ν = 0 := by
  have := hν.prob
  have e1 : ∀ y, a / d * (d * y) = a * y := fun y => by
    rw [← mul_assoc, div_mul_cancel₀ _ hd.ne']
  have half : (0:ℝ) < 1 + a * -(1/2) := by linarith [ha.2]
  have up : ∀ᵐ z ∂ν, 0 < 1 + a * z := by
    filter_upwards [hν.nonneg] with z hz
    have := mul_nonneg ha.1.le hz
    linarith
  have h2 : (2⁻¹ : ℝ≥0∞) ≠ ∞ := ENNReal.inv_ne_top.2 two_ne_zero
  refine ⟨?_, fun p => ?_⟩
  · simp only [e1]
    unfold Build.markLaw
    refine ae_add_measure_iff.2 ⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure up _⟩
    rw [ae_dirac_eq]; exact half
  have e2 : (fun y => (p - a / d) * (d * y) / (1 + a / d * (d * y)))
      = fun y => ((p - a / d) * d) * (y / (1 + a * y)) := by
    funext y
    rw [e1]; ring
  have iu : Integrable (fun z => z / (1 + a * z)) ν := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (1 / a) ?_
    filter_upwards [up, hν.nonneg] with z h hz
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hz h.le), div_le_div_iff₀ h ha.1]
    linarith
  have id : Integrable (fun z : ℝ => z / (1 + a * z)) (Measure.dirac (-(1/2) : ℝ)) := by
    refine (integrable_const ((-(1/2) : ℝ) / (1 + a * -(1/2)))).congr ?_
    rw [Filter.EventuallyEq, ae_dirac_eq]
    rfl
  have i1 := id.smul_measure h2
  have i2 := iu.smul_measure h2
  rw [e2]
  have iall : Integrable (fun z => z / (1 + a * z)) (Build.markLaw ν) := i1.add_measure i2
  refine ⟨iall.const_mul _, ?_⟩
  rw [integral_const_mul]
  unfold Build.markLaw
  rw [integral_add_measure i1 i2, integral_smul_measure, integral_smul_measure, integral_dirac,
    hroot, ← smul_add]
  have : (-(1/2) : ℝ) / (1 + a * -(1/2)) + 1 / (2 - a) = 0 := by
    have a1 : (2:ℝ) - a ≠ 0 := by linarith [ha.2]
    have a2 : (1:ℝ) + a * -(1/2) ≠ 0 := half.ne'
    field_simp
    have h : (2 - a) * (2 - a)⁻¹ = 1 := mul_inv_cancel₀ a1
    linear_combination (-1:ℝ) * h
  rw [this, smul_zero, mul_zero]

end Entry200

/-! # Theorems 2 and 4: a capped bet whose gains stay positive -/

namespace Entry200

/-! ## A backward recursion on a sequence of jumps

`a n` is the cap of the bet at the `n`-th jump counted backwards from time 1 and `y n` its mark.
The wealth gain `c n` just after that jump solves `c n = c (n+1) + min (a n) (κ c (n+1)) * y n`. -/

namespace Cap

variable (κ : ℝ) (a y : ℕ → ℝ)

noncomputable def f (n : ℕ) (c : ℝ) : ℝ := c + min (a n) (κ * c) * y n

/-- apply the jumps `n+k-1, ..., n` to `c` -/
noncomputable def g : ℕ → ℕ → ℝ → ℝ
  | _, 0, c => c
  | n, k+1, c => f κ a y n (g (n+1) k c)

noncomputable def tail (n : ℕ) : ℝ := (∑' i, ENNReal.ofReal (a (n+i) * max (y (n+i)) 0)).toReal

noncomputable def W (n : ℕ) : ℝ := tail a y n + a n / κ

noncomputable def approx (n k : ℕ) : ℝ := g κ a y n k (W κ a y (n+k))

noncomputable def c (n : ℕ) : ℝ := ⨅ k, approx κ a y n k

structure Adm : Prop where
  k0 : 0 < κ
  k1 : κ ≤ 1
  a0 : ∀ n, 0 ≤ a n
  anti : Antitone a
  lim : Tendsto a atTop (𝓝 0)
  y0 : ∀ n, -(1/2) ≤ y n
  sum : Summable fun n => a n * max (y n) 0

variable {κ a y}

lemma tail_eq (h : Adm κ a y) (n : ℕ) : tail a y n = ∑' i, a (i+n) * max (y (i+n)) 0 := by
  have nn : ∀ i, 0 ≤ a i * max (y i) 0 := fun i => mul_nonneg (h.a0 _) (le_max_right _ _)
  have s : Summable fun i => a (i+n) * max (y (i+n)) 0 := (summable_nat_add_iff n).2 h.sum
  unfold tail
  simp only [add_comm n]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => nn _) s, ENNReal.toReal_ofReal]
  exact tsum_nonneg fun i => nn _

lemma tail_succ (h : Adm κ a y) (n : ℕ) :
    tail a y n = a n * max (y n) 0 + tail a y (n+1) := by
  rw [tail_eq h, tail_eq h]
  have s : Summable fun i => a (i+n) * max (y (i+n)) 0 := (summable_nat_add_iff n).2 h.sum
  rw [s.tsum_eq_zero_add]
  simp only [zero_add, add_assoc, add_comm 1 n]

lemma tail_nonneg (n : ℕ) : 0 ≤ tail a y n := ENNReal.toReal_nonneg

lemma tail_tendsto (h : Adm κ a y) : Tendsto (tail a y) atTop (𝓝 0) := by
  have := tendsto_sum_nat_add fun i => a i * max (y i) 0
  exact this.congr fun n => (tail_eq h n).symm

lemma f_mono (h : Adm κ a y) (n : ℕ) : Monotone (f κ a y n) := by
  intro u v huv
  unfold f
  have hk : κ * u ≤ κ * v := mul_le_mul_of_nonneg_left huv h.k0.le
  have m1 : min (a n) (κ * u) ≤ min (a n) (κ * v) := min_le_min le_rfl hk
  have m2 : min (a n) (κ * v) - min (a n) (κ * u) ≤ v - u := by
    have : min (a n) (κ * v) - min (a n) (κ * u) ≤ κ * v - κ * u := by
      rcases le_total (a n) (κ * u) with h1 | h1
      · rw [min_eq_left h1, min_eq_left (h1.trans hk)]; linarith
      · rw [min_eq_right h1]; linarith [min_le_right (a n) (κ * v)]
    have := mul_le_mul_of_nonneg_right h.k1 (sub_nonneg.2 huv)
    linarith
  have := mul_le_mul_of_nonneg_left (h.y0 n) (sub_nonneg.2 m1)
  nlinarith

lemma f_half (h : Adm κ a y) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : u / 2 ≤ f κ a y n u := by
  unfold f
  have m0 : 0 ≤ min (a n) (κ * u) := le_min (h.a0 n) (mul_nonneg h.k0.le hu)
  have m1 : min (a n) (κ * u) ≤ u :=
    (min_le_right _ _).trans (mul_le_of_le_one_left hu h.k1)
  have := mul_le_mul_of_nonneg_left (h.y0 n) m0
  linarith

lemma f_le (h : Adm κ a y) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : f κ a y n u ≤ u + a n * max (y n) 0 := by
  unfold f
  have m0 : 0 ≤ min (a n) (κ * u) := le_min (h.a0 n) (mul_nonneg h.k0.le hu)
  have := mul_le_mul_of_nonneg_left (le_max_left (y n) 0) m0
  have := mul_le_mul_of_nonneg_right (min_le_left (a n) (κ * u)) (le_max_right (y n) 0)
  linarith

lemma g_mono (h : Adm κ a y) : ∀ k n, Monotone (g κ a y n k)
  | 0, _ => fun _ _ x => x
  | k+1, n => fun _ _ x => f_mono h n (g_mono h k (n+1) x)

lemma g_nonneg (h : Adm κ a y) : ∀ k n u, 0 ≤ u → 0 ≤ g κ a y n k u
  | 0, _, _, hu => hu
  | k+1, n, u, hu => by
    have := g_nonneg h k (n+1) u hu
    exact le_trans (by linarith) (f_half h n this)

lemma g_succ : ∀ k n u, g κ a y n (k+1) u = g κ a y n k (f κ a y (n+k) u)
  | 0, n, u => by simp [g]
  | k+1, n, u => by
    show f κ a y n (g κ a y (n+1) (k+1) u) = f κ a y n (g κ a y (n+1) k (f κ a y (n+(k+1)) u))
    rw [g_succ k (n+1) u, show n+1+k = n+(k+1) by omega]

lemma W_nonneg (h : Adm κ a y) (n : ℕ) : 0 ≤ W κ a y n :=
  add_nonneg (tail_nonneg n) (div_nonneg (h.a0 n) h.k0.le)

lemma f_W (h : Adm κ a y) (m : ℕ) : f κ a y m (W κ a y (m+1)) ≤ W κ a y m := by
  refine (f_le h m (W_nonneg h _)).trans ?_
  have : a (m+1) / κ ≤ a m / κ :=
    div_le_div_of_nonneg_right (h.anti (Nat.le_succ m)) h.k0.le
  unfold W
  rw [tail_succ h m]
  linarith

lemma approx_anti (h : Adm κ a y) (n : ℕ) : Antitone (approx κ a y n) := by
  refine antitone_nat_of_succ_le fun k => ?_
  unfold approx
  rw [g_succ, ← add_assoc]
  exact g_mono h k n (f_W h (n+k))

lemma approx_nonneg (h : Adm κ a y) (n k : ℕ) : 0 ≤ approx κ a y n k :=
  g_nonneg h k n _ (W_nonneg h _)

lemma bdd (h : Adm κ a y) (n : ℕ) : BddBelow (range (approx κ a y n)) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; exact approx_nonneg h n k⟩

lemma approx_tendsto (h : Adm κ a y) (n : ℕ) :
    Tendsto (approx κ a y n) atTop (𝓝 (c κ a y n)) :=
  tendsto_atTop_ciInf (approx_anti h n) (bdd h n)

lemma c_nonneg (h : Adm κ a y) (n : ℕ) : 0 ≤ c κ a y n := le_ciInf (approx_nonneg h n)

lemma c_rec (h : Adm κ a y) (n : ℕ) : c κ a y n = f κ a y n (c κ a y (n+1)) := by
  have h1 : Tendsto (fun k => approx κ a y n (k+1)) atTop (𝓝 (c κ a y n)) :=
    (approx_tendsto h n).comp (tendsto_add_atTop_nat 1)
  have hc : Continuous (f κ a y n) := by unfold f; fun_prop
  have h2 := (hc.tendsto _).comp (approx_tendsto h (n+1))
  refine tendsto_nhds_unique h1 (h2.congr fun k => ?_)
  simp only [Function.comp, approx, g]
  rw [show n+1+k = n+(k+1) by omega]

lemma g_le_tail (h : Adm κ a y) : ∀ k n, approx κ a y n k ≤ tail a y n + a (n+k) / κ
  | 0, n => le_rfl
  | k+1, n => by
    have ih := g_le_tail h k (n+1)
    have e : approx κ a y n (k+1) = f κ a y n (approx κ a y (n+1) k) := by
      simp only [approx, g]; rw [show n+1+k = n+(k+1) by omega]
    rw [e]
    refine (f_le h n (approx_nonneg h _ _)).trans ?_
    rw [tail_succ h n, show n+(k+1) = n+1+k by omega]
    linarith

lemma c_le_tail (h : Adm κ a y) (n : ℕ) : c κ a y n ≤ tail a y n := by
  have h2 : Tendsto (fun k => tail a y n + a (n+k) / κ) atTop (𝓝 (tail a y n + 0 / κ)) := by
    have : Tendsto (fun k => a (n+k)) atTop (𝓝 0) := by
      simp only [add_comm n]; exact h.lim.comp (tendsto_add_atTop_nat n)
    exact (this.div_const κ).const_add _
  have := le_of_tendsto_of_tendsto' (approx_tendsto h n) h2 fun k => g_le_tail h k n
  simpa using this

/-- A sequence below the start values and below one step of itself is below the solution. -/
lemma le_c (h : Adm κ a y) {L : ℕ → ℝ} {n0 : ℕ} (hW : ∀ n, n0 ≤ n → L n ≤ W κ a y n)
    (hstep : ∀ n, n0 ≤ n → L n ≤ f κ a y n (L (n+1))) {n : ℕ} (hn : n0 ≤ n) :
    L n ≤ c κ a y n := by
  have key : ∀ k n, n0 ≤ n → L n ≤ approx κ a y n k := by
    intro k
    induction k with
    | zero => exact fun n hn => hW n hn
    | succ k ih =>
      intro n hn
      have e : approx κ a y n (k+1) = f κ a y n (approx κ a y (n+1) k) := by
        simp only [approx, g]; rw [show n+1+k = n+(k+1) by omega]
      rw [e]
      exact (hstep n hn).trans (f_mono h n (ih (n+1) (by omega)))
  exact le_ciInf fun k => key k n hn

/-- Positivity far back in the past propagates to all jumps. -/
lemma c_pos (h : Adm κ a y) {n0 : ℕ} (hp : ∀ n, n0 ≤ n → 0 < c κ a y n) (n : ℕ) :
    0 < c κ a y n := by
  have : ∀ d n, n0 ≤ n + d → 0 < c κ a y n := by
    intro d
    induction d with
    | zero => exact fun n hn => hp n hn
    | succ d ih =>
      intro n hn
      have h1 := ih (n+1) (by omega)
      rw [c_rec h]
      exact lt_of_lt_of_le (by linarith) (f_half h n h1.le)
  exact this n0 n (by omega)

/-! the recursion only sees the jumps from `n` on -/

lemma g_shift (N : ℕ) : ∀ k n u,
    g κ (fun i => a (N+i)) (fun i => y (N+i)) n k u = g κ a y (N+n) k u
  | 0, _, _ => rfl
  | k+1, n, u => by
    simp only [g]; rw [g_shift N k (n+1) u]; rfl

lemma c_shift (N n : ℕ) : c κ (fun i => a (N+i)) (fun i => y (N+i)) n = c κ a y (N+n) := by
  unfold c approx W tail
  simp only [g_shift, add_assoc]

end Cap

/-! ## The strategy in the constructed market -/

namespace Build

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

structure Cp (w : ℝ → ℝ) (κ : ℝ) : Prop where
  k0 : 0 < κ
  k1 : κ ≤ 1
  w0 : ∀ s, 0 ≤ w s
  mono : Monotone w
  lim : Tendsto w (𝓝[>] 0) (𝓝 0)

/-- caps and marks of a path seen from time `s` -/
noncomputable def as (w : ℝ → ℝ) (s : ℝ) (ω : Path) (i : ℕ) : ℝ := w (s * Real.exp (-S ω i))
def ys (ω : Path) (i : ℕ) : ℝ := (ω i).2
def Nice (w : ℝ → ℝ) (s : ℝ) (ω : Path) : Prop :=
  ∑' i, ENNReal.ofReal (as w s ω i * max (ys ω i) 0) ≠ ∞

open Classical in
noncomputable def cval (w : ℝ → ℝ) (κ s : ℝ) (ω : Path) : ℝ :=
  if Nice w s ω then Cap.c κ (as w s ω) (ys ω) 0 else 0

lemma measurable_cval {w : ℝ → ℝ} (hw : Measurable w) (κ : ℝ) :
    Measurable fun p : ℝ × Path => cval w κ p.1 p.2 := by
  have ha : ∀ i, Measurable fun p : ℝ × Path => as w p.1 p.2 i := fun i =>
    hw.comp (measurable_fst.mul ((measurable_S i).comp measurable_snd).neg.exp)
  have hy : ∀ i, Measurable fun p : ℝ × Path => ys p.2 i := fun i =>
    ((measurable_pi_apply i).comp measurable_snd).snd
  have ht : ∀ n, Measurable fun p : ℝ × Path =>
      ∑' i, ENNReal.ofReal (as w p.1 p.2 (n+i) * max (ys p.2 (n+i)) 0) := fun n =>
    Measurable.tsum fun i => ((ha _).mul ((hy _).max measurable_const)).ennreal_ofReal
  have hW : ∀ n, Measurable fun p : ℝ × Path => Cap.W κ (as w p.1 p.2) (ys p.2) n := fun n =>
    ((ht n).ennreal_toReal).add ((ha n).div_const κ)
  have hg : ∀ k n (u : ℝ × Path → ℝ), Measurable u →
      Measurable fun p : ℝ × Path => Cap.g κ (as w p.1 p.2) (ys p.2) n k (u p) := by
    intro k
    induction k with
    | zero => exact fun n u hu => hu
    | succ k ih =>
      intro n u hu
      have h1 := ih (n+1) u hu
      exact h1.add (((ha n).min (h1.const_mul κ)).mul (hy n))
  have hc : Measurable fun p : ℝ × Path => Cap.c κ (as w p.1 p.2) (ys p.2) 0 :=
    Measurable.iInf fun k => hg k 0 _ (hW _)
  have hn : MeasurableSet {p : ℝ × Path | Nice w p.1 p.2} := by
    have := ht 0
    simp only [zero_add] at this
    exact (this (measurableSet_singleton ∞)).compl
  unfold cval
  exact Measurable.ite hn hc measurable_const

variable (w : ℝ → ℝ) (κ : ℝ)

/-- the caps of the actual jump times -/
noncomputable def A (ω : Om) (i : ℕ) : ℝ := w (Tm ω i)

open Classical in
noncomputable def cn (ω : Om) (n : ℕ) : ℝ :=
  if Summable (fun i => A w ω i * max (ys ω.1 i) 0) then Cap.c κ (A w ω) (ys ω.1) n else 0

variable {w κ}

lemma Tm_anti (ω : Om) : StrictAnti (Tm ω) := fun _ _ h =>
  Real.exp_lt_exp.2 (neg_lt_neg (S_mono ω.2 h))

lemma Tm_tendsto (ω : Om) : Tendsto (Tm ω) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => Real.exp_pos _⟩
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ω.2.2.2)

lemma adm (hw : Cp w κ) (ω : Om) (hs : Summable fun i => A w ω i * max (ys ω.1 i) 0) :
    Cap.Adm κ (A w ω) (ys ω.1) where
  k0 := hw.k0
  k1 := hw.k1
  a0 := fun _ => hw.w0 _
  anti := fun _ _ h => hw.mono ((Tm_anti ω).antitone h)
  lim := hw.lim.comp (Tm_tendsto ω)
  y0 := fun n => by
    rcases ω.2.2.1 n with h | h
    · exact h.ge
    · exact le_trans (by norm_num) h
  sum := hs

lemma cn_nonneg (hw : Cp w κ) (ω : Om) (n : ℕ) : 0 ≤ cn w κ ω n := by
  unfold cn
  split_ifs with h
  · exact Cap.c_nonneg (adm hw ω h) n
  · exact le_rfl

lemma cn_rec (hw : Cp w κ) (ω : Om) (n : ℕ) :
    cn w κ ω n - cn w κ ω (n+1) = min (A w ω n) (κ * cn w κ ω (n+1)) * (ω.1 n).2 := by
  unfold cn
  split_ifs with h
  · rw [Cap.c_rec (adm hw ω h) n]
    unfold Cap.f ys
    ring
  · simp [A, hw.w0]

/-- number of jumps after time `t` -/
lemma ex_le (ω : Om) {t : ℝ} (ht : 0 < t) : ∃ n, Tm ω n ≤ t := by
  have := ((Tm_tendsto ω).mono_right nhdsWithin_le_nhds).eventually_lt_const ht
  obtain ⟨n, hn⟩ := this.exists
  exact ⟨n, hn.le⟩

lemma ex_lt (ω : Om) {t : ℝ} (ht : 0 < t) : ∃ n, Tm ω n < t :=
  (((Tm_tendsto ω).mono_right nhdsWithin_le_nhds).eventually_lt_const ht).exists

open Classical in
noncomputable def Cf (w : ℝ → ℝ) (κ : ℝ) (ω : Om) (t : ℝ) : ℝ :=
  if h : 0 < t then cn w κ ω (Nat.find (ex_le ω h)) else 0

/-- left limit of the gains: a function of the strictly earlier jumps -/
noncomputable def Cl (w : ℝ → ℝ) (κ : ℝ) (x : Om × ℝ) : ℝ := cval w κ (past x).1 (past x).2

lemma nice_iff {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑' i, ENNReal.ofReal (f i) ≠ ∞ ↔ Summable f := by
  refine ⟨fun h => ?_, fun h => h.tsum_ofReal_ne_top⟩
  exact (ENNReal.summable_toReal h).congr fun i => ENNReal.toReal_ofReal (hf i)

open Classical in
lemma Cl_eq (hw : Cp w κ) {ω : Om} {s : ℝ} (hs : 0 < s) {N : ℕ} (hN : Tm ω N < s)
    (hm : ∀ m < N, s ≤ Tm ω m) : Cl w κ (ω, s) = cn w κ ω N := by
  have hb : Base (-Real.log s) ω.1 N := by
    refine ⟨(Tm_lt_iff ω hs N).1 hN, fun m hm' => ?_⟩
    exact not_lt.1 fun c => (not_lt.2 (hm m hm')) ((Tm_lt_iff ω hs m).2 c)
  have e1 : as w s (R (-Real.log s) ω.1) = fun i => A w ω (N+i) := by
    funext i
    unfold as A Tm
    rw [S_R hb, sub_neg_eq_add, neg_add, Real.exp_add, Real.exp_neg (Real.log s),
      Real.exp_log hs, mul_left_comm, mul_inv_cancel₀ hs.ne', mul_one]
  have e2 : ys (R (-Real.log s) ω.1) = fun i => ys ω.1 (N+i) := funext fun i => mark_R hb i
  have nn : ∀ i, 0 ≤ A w ω i * max (ys ω.1 i) 0 := fun i =>
    mul_nonneg (hw.w0 _) (le_max_right _ _)
  have iff : Nice w s (R (-Real.log s) ω.1) ↔ Summable (fun i => A w ω i * max (ys ω.1 i) 0) := by
    unfold Nice
    rw [e1, e2, nice_iff (fun i => nn (N+i)),
      ← summable_nat_add_iff N (f := fun i => A w ω i * max (ys ω.1 i) 0)]
    simp only [add_comm N]
  show cval w κ s (R (-Real.log s) ω.1) = cn w κ ω N
  unfold cval cn
  rw [e1, e2, Cap.c_shift, add_zero]
  exact if_congr iff rfl rfl

open Classical in
/-- the first jump strictly before `t` -/
lemma first_lt (ω : Om) {t : ℝ} (ht : 0 < t) :
    ∃ N, Tm ω N < t ∧ ∀ m < N, t ≤ Tm ω m :=
  ⟨Nat.find (ex_lt ω ht), Nat.find_spec (ex_lt ω ht),
    fun _ hm => not_lt.1 (Nat.find_min (ex_lt ω ht) hm)⟩

open Classical in
lemma Cf_eq {ω : Om} {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : Tm ω N ≤ t)
    (hm : ∀ m < N, t < Tm ω m) : Cf w κ ω t = cn w κ ω N := by
  unfold Cf
  rw [dif_pos ht]
  congr 1
  exact (Nat.find_eq_iff _).2 ⟨hN, fun m h => not_le.2 (hm m h)⟩

open Classical in
/-- the capped bet as an admissible strategy of the constructed market -/
noncomputable def strat (h0 : ∀ᵐ z ∂ν, 0 ≤ z) (hw : Cp w κ) : (market ν h0).Strategy := by
  have hClm : Measurable[predM] (Cl w κ) :=
    (measurable_cval hw.mono.measurable κ).comp past_meas
  have htime : Measurable[predM] (fun x : Om × ℝ => x.2) := measurable_fst.comp past_meas
  refine
    { C := Cf w κ
      Cm := Cl w κ
      d := fun x => min (w x.2) (κ * Cl w κ x)
      Cm_pred := hClm
      d_pred := by
        let := predM
        exact (hw.mono.measurable.comp htime).min (hClm.const_mul κ)
      C0 := fun ω => by simp [Cf]
      nonneg := fun ω t _ => by
        unfold Cf
        split_ifs
        · exact cn_nonneg hw ω _
        · exact le_rfl
      right0 := ?_
      incr := ?_
      left := ?_ }
  · intro ω
    show Tendsto (Cf w κ ω) (𝓝[>] 0) (𝓝 0)
    by_cases hs : Summable fun i => A w ω i * max (ys ω.1 i) 0
    swap
    · refine Tendsto.congr (fun t => ?_) tendsto_const_nhds
      unfold Cf cn
      simp only [if_neg hs, dite_eq_ite, ite_self]
    have had := adm hw ω hs
    rw [Metric.tendsto_nhds]
    intro e he
    obtain ⟨n0, hn0⟩ := eventually_atTop.1 ((Cap.tail_tendsto had).eventually_lt_const he)
    have : ∀ᶠ t in 𝓝[>] (0:ℝ), t < Tm ω n0 :=
      nhdsWithin_le_nhds (eventually_lt_nhds (Real.exp_pos _))
    filter_upwards [this, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    unfold Cf
    rw [dif_pos ht0, Real.dist_eq, sub_zero, abs_of_nonneg (cn_nonneg hw ω _)]
    set N := Nat.find (ex_le ω ht0) with hN
    have : n0 ≤ N := by
      by_contra c
      have h1 : Tm ω N ≤ t := Nat.find_spec (ex_le ω ht0)
      have h2 := (Tm_anti ω).antitone (show N ≤ n0 by omega)
      linarith
    refine lt_of_le_of_lt ?_ (hn0 N this)
    unfold cn
    rw [if_pos hs]
    exact Cap.c_le_tail had N
  · intro ω s t hs hst ht S hS
    have ht0 : 0 < t := hs.trans_le hst
    change ∀ n, n ∈ S ↔ n ∈ (univ : Set ℕ) ∧ Tm ω n ∈ Ioc s t at hS
    show Cf w κ ω t - Cf w κ ω s = ∑ n ∈ S, min (w (Tm ω n)) (κ * Cl w κ (ω, Tm ω n)) * (ω.1 n).2
    set N := Nat.find (ex_le ω ht0) with hN
    set M := Nat.find (ex_le ω hs) with hM
    have hNM : N ≤ M := Nat.find_le ((Nat.find_spec (ex_le ω hs)).trans hst)
    have hSe : S = Finset.Ico N M := by
      ext n
      rw [hS, Finset.mem_Ico]
      simp only [mem_univ, true_and, mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨Nat.find_le h2, lt_of_not_ge fun c => ?_⟩
        have h3 : Tm ω M ≤ s := Nat.find_spec (ex_le ω hs)
        have := (Tm_anti ω).antitone c
        linarith
      · rintro ⟨h1, h2⟩
        refine ⟨not_le.1 (Nat.find_min (ex_le ω hs) h2), ?_⟩
        exact ((Tm_anti ω).antitone h1).trans (Nat.find_spec (ex_le ω ht0))
    have e : ∀ n, min (w (Tm ω n)) (κ * Cl w κ (ω, Tm ω n)) * (ω.1 n).2
        = cn w κ ω n - cn w κ ω (n+1) := by
      intro n
      rw [Cl_eq (N := n+1) hw (show 0 < Tm ω n from Real.exp_pos _)
        (Tm_anti ω (Nat.lt_succ_self n))
        (fun m hm => (Tm_anti ω).antitone (by omega)), cn_rec hw]
      rfl
    have tel : ∀ d, ∑ n ∈ Finset.Ico N (N+d), (cn w κ ω n - cn w κ ω (n+1))
        = cn w κ ω N - cn w κ ω (N+d) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
        ring
    have := tel (M - N)
    rw [Nat.add_sub_cancel' hNM] at this
    simp only [e, hSe, this]
    unfold Cf
    rw [dif_pos ht0, dif_pos hs]
  · intro ω t ht
    show Tendsto (Cf w κ ω) (𝓝[<] t) (𝓝 (Cl w κ (ω, t)))
    obtain ⟨N, hN, hm⟩ := first_lt ω ht.1
    rw [Cl_eq hw ht.1 hN hm]
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Ioo_mem_nhdsLT hN] with u hu
    exact (Cf_eq ((Real.exp_pos _).trans hu.1) hu.1.le
      (fun m h => hu.2.trans_le (hm m h))).symm

/-- The conclusion of theorems 2 and 4: the capped bet is admissible (`0 ≤ d ≤ Cm`, so wealth
`1 + C` never falls below 1), its gains are absolutely summable and strictly positive at every
time in `(0,1]`. -/
def Arbitrage {Ω : Type*} [MeasurableSpace Ω] {ν : Measure ℝ} (M : Market Ω ν) : Prop :=
  ∃ H : M.Strategy, (∀ x, 0 ≤ H.Cm x → 0 ≤ H.d x ∧ H.d x ≤ H.Cm x) ∧
    (∀ ω, ∀ t ∈ Ioc (0:ℝ) 1, 0 ≤ H.Cm (ω, t)) ∧
    ∀ᵐ ω ∂M.μ, (∀ t ∈ Ioc (0:ℝ) 1, 0 < H.C ω t) ∧
      Summable fun n => (M.J ω).indicator (fun n => |H.d (ω, M.T ω n) * M.Y ω n|) n

/-- It is enough that, almost surely, the caps and marks are summable and the solution of the
recursion is positive far back in the past. -/
lemma arbitrage (h0 : ∀ᵐ z ∂ν, 0 ≤ z) (hw : Cp w κ)
    (h : ∀ᵐ ω ∂μM ν, Summable (A w ω) ∧ Summable (fun i => A w ω i * max (ys ω.1 i) 0) ∧
      ∃ n0, ∀ n, n0 ≤ n → 0 < Cap.c κ (A w ω) (ys ω.1) n) :
    Arbitrage (market ν h0) := by
  refine ⟨strat ν h0 hw, fun x hx => ?_, fun ω t ht => ?_, ?_⟩
  · exact ⟨le_min (hw.w0 _) (mul_nonneg hw.k0.le hx),
      (min_le_right _ _).trans (mul_le_of_le_one_left hx hw.k1)⟩
  · obtain ⟨N, hN, hm⟩ := first_lt ω ht.1
    show 0 ≤ Cl w κ (ω, t)
    rw [Cl_eq hw ht.1 hN hm]
    exact cn_nonneg hw ω N
  filter_upwards [h] with ω ⟨hA, hs, n0, hp⟩
  have had := adm hw ω hs
  refine ⟨fun t ht => ?_, ?_⟩
  · show 0 < Cf w κ ω t
    unfold Cf cn
    rw [dif_pos ht.1, if_pos hs]
    exact Cap.c_pos had hp _
  · show Summable fun n => (univ : Set ℕ).indicator
      (fun n => |min (w (Tm ω n)) (κ * Cl w κ (ω, Tm ω n)) * (ω.1 n).2|) n
    simp only [indicator_univ]
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
      (hs.add (hA.mul_right (1/2)))
    have hcl : 0 ≤ Cl w κ (ω, Tm ω n) := by
      rw [Cl_eq (N := n+1) hw (show 0 < Tm ω n from Real.exp_pos _)
        (Tm_anti ω (Nat.lt_succ_self n))
        (fun m hm => (Tm_anti ω).antitone (by omega))]
      exact cn_nonneg hw ω _
    have m0 : 0 ≤ min (w (Tm ω n)) (κ * Cl w κ (ω, Tm ω n)) :=
      le_min (hw.w0 _) (mul_nonneg hw.k0.le hcl)
    have y0 := had.y0 n
    have y1 : |(ω.1 n).2| ≤ max (ys ω.1 n) 0 + 1/2 := by
      rw [abs_le]
      have h1 : ys ω.1 n ≤ max (ys ω.1 n) 0 := le_max_left _ _
      have h2 : (0:ℝ) ≤ max (ys ω.1 n) 0 := le_max_right _ _
      unfold ys at y0 h1 h2 ⊢
      constructor <;> linarith
    rw [abs_mul, abs_of_nonneg m0]
    refine (mul_le_mul (min_le_left _ _) y1 (abs_nonneg _) (hw.w0 _)).trans_eq ?_
    unfold A
    ring

end Build

end Entry200

/-! ## The probability: strong laws for the i.i.d. gaps and marks -/

namespace Entry200
namespace Build

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

lemma slln (g : ℝ × ℝ → ℝ) (hg : Measurable g) (hi : Integrable g (P ν)) :
    ∀ᵐ ω ∂μ0 ν, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, g (ω i)) / n) atTop
      (𝓝 (∫ a, g a ∂P ν)) := by
  have mp : ∀ i : ℕ, MeasurePreserving (fun ω : Path => ω i) (μ0 ν) (P ν) := fun i =>
    measurePreserving_eval_infinitePi (fun _ : ℕ => P ν) i
  have ind : ProbabilityTheory.iIndepFun (fun (i : ℕ) (ω : Path) => g (ω i)) (μ0 ν) :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => P ν) (X := fun _ a => g a)
      (fun _ => hg)
  have id : ∀ i : ℕ, ProbabilityTheory.IdentDistrib (fun ω : Path => g (ω i))
      (fun ω : Path => g (ω 0)) (μ0 ν) (μ0 ν) := fun i => by
    have h : ProbabilityTheory.IdentDistrib (fun ω : Path => ω i) (fun ω : Path => ω 0)
        (μ0 ν) (μ0 ν) :=
      ⟨(mp i).measurable.aemeasurable, (mp 0).measurable.aemeasurable,
        by rw [(mp i).map_eq, (mp 0).map_eq]⟩
    exact h.comp hg
  have int : Integrable (fun ω : Path => g (ω 0)) (μ0 ν) :=
    (mp 0).integrable_comp_of_integrable hi
  have e : ∫ ω, g (ω 0) ∂μ0 ν = ∫ a, g a ∂P ν := by
    rw [← (mp 0).map_eq, integral_map (mp 0).measurable.aemeasurable hg.aestronglyMeasurable]
  rw [← e]
  exact ProbabilityTheory.strong_law_ae_real (fun i (ω : Path) => g (ω i)) int
    (fun i j hij => ind.indepFun hij) id

lemma gap_integrable_mean :
    Integrable (fun u : ℝ => u) expLaw ∧ ∫ u, u ∂expLaw = 1 := by
  have h1 : ∫⁻ u, ENNReal.ofReal u ∂expLaw = 1 := by
    rw [lintegral_expLaw _ (by fun_prop)]
    have e : ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-u)) * ENNReal.ofReal u
        = ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-u) * u ^ ((2:ℝ) - 1)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      show _ = ENNReal.ofReal (Real.exp (-u) * u ^ ((2:ℝ) - 1))
      rw [show (2:ℝ) - 1 = 1 by norm_num, Real.rpow_one, ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [e, ← ofReal_integral_eq_lintegral_ofReal (Real.GammaIntegral_convergent (by norm_num)),
      ← Real.Gamma_eq_integral (by norm_num), Real.Gamma_two, ENNReal.ofReal_one]
    refine (ae_restrict_mem measurableSet_Ioi).mono fun u (hu : 0 < u) => ?_
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le _)
  have pos : ∀ᵐ u ∂expLaw, 0 ≤ u :=
    (withDensity_absolutelyContinuous _ _).ae_le
      ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu : 0 < u) => hu.le)
  have hi : Integrable (fun u : ℝ => u) expLaw :=
    ⟨measurable_id.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal pos).2 (by rw [h1]; exact ENNReal.one_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae pos measurable_id.aestronglyMeasurable, h1,
    ENNReal.toReal_one]

/-- `S_n / n → 1` -/
lemma slln_S : ∀ᵐ ω ∂μ0 ν, Tendsto (fun n : ℕ => S ω n / n) atTop (𝓝 1) := by
  have mf : MeasurePreserving Prod.fst (P ν) expLaw := measurePreserving_fst
  have hi : Integrable (fun a : ℝ × ℝ => a.1) (P ν) :=
    mf.integrable_comp_of_integrable gap_integrable_mean.1
  have e : ∫ a : ℝ × ℝ, a.1 ∂P ν = 1 := by
    rw [← gap_integrable_mean.2, ← mf.map_eq, integral_map mf.measurable.aemeasurable]
    exact measurable_id.aestronglyMeasurable
  filter_upwards [slln ν (fun a => a.1) measurable_fst hi] with ω h
  rw [e] at h
  have h1 := h.comp (tendsto_add_atTop_nat 1)
  have r : Tendsto (fun n : ℕ => (((n+1 : ℕ)) : ℝ) / n) atTop (𝓝 1) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    push_cast
    field_simp
  have h2 := h1.mul r
  rw [mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have : ((n:ℝ) + 1) ≠ 0 := by positivity
  show (∑ i ∈ Finset.range (n+1), (ω i).1) / ((n+1 : ℕ) : ℝ) * (((n+1 : ℕ) : ℝ) / n) = S ω n / n
  unfold S
  push_cast
  field_simp

/-- averages of an integrable function of the marks -/
lemma slln_mark (g : ℝ → ℝ) (hg : Measurable g) (hi : Integrable g (markLaw ν)) :
    ∀ᵐ ω ∂μ0 ν, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, g (ω i).2) / n) atTop
      (𝓝 (∫ y, g y ∂markLaw ν)) := by
  have ms : MeasurePreserving Prod.snd (P ν) (markLaw ν) := measurePreserving_snd
  have e : ∫ a : ℝ × ℝ, g a.2 ∂P ν = ∫ y, g y ∂markLaw ν := by
    rw [← ms.map_eq, integral_map ms.measurable.aemeasurable hg.aestronglyMeasurable]
  rw [← e]
  exact slln ν (fun a => g a.2) (hg.comp measurable_snd) (ms.integrable_comp_of_integrable hi)

lemma ae_Om (h0 : ∀ᵐ z ∂ν, 0 ≤ z) {Q : Path → Prop} (h : ∀ᵐ ω ∂μ0 ν, Q ω) :
    ∀ᵐ ω : Om ∂μM ν, Q ω.1 := by
  have r : (μ0 ν).restrict {ω : Path | Good ω} = μ0 ν :=
    Measure.restrict_eq_self_of_ae_mem (ae_good ν h0)
  exact (ae_restrict_iff_subtype measurableSet_good).1 (by rw [r]; exact h)

lemma markLaw_integrable {g : ℝ → ℝ} (hg : Integrable g ν) :
    Integrable g (markLaw ν) := by
  have i1 : Integrable g (Measure.dirac (-(1/2) : ℝ)) := by
    refine (integrable_const (g (-(1/2)))).congr ?_
    rw [Filter.EventuallyEq, ae_dirac_eq]; rfl
  have h2 : (2⁻¹ : ℝ≥0∞) ≠ ∞ := ENNReal.inv_ne_top.2 two_ne_zero
  exact (i1.smul_measure h2).add_measure (hg.smul_measure h2)

lemma markLaw_integral {g : ℝ → ℝ} (hg : Integrable g ν) :
    ∫ y, g y ∂markLaw ν = (g (-(1/2)) + ∫ z, g z ∂ν) / 2 := by
  have i1 : Integrable g (Measure.dirac (-(1/2) : ℝ)) := by
    refine (integrable_const (g (-(1/2)))).congr ?_
    rw [Filter.EventuallyEq, ae_dirac_eq]; rfl
  have h2 : (2⁻¹ : ℝ≥0∞) ≠ ∞ := ENNReal.inv_ne_top.2 two_ne_zero
  unfold markLaw
  rw [integral_add_measure (i1.smul_measure h2) (hg.smul_measure h2), integral_smul_measure,
    integral_smul_measure, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

end Build

/-! ## `rho` exists and is not integrable, under `E Z > 1/2` -/

theorem rho_exists' {ν : Measure ℝ} [IsProbabilityMeasure ν] (h0 : ∀ᵐ z ∂ν, 0 ≤ z)
    (hZ : (2⁻¹ : ℝ≥0∞) < ∫⁻ z, ENNReal.ofReal z ∂ν) :
    ∃ a ∈ Ioo (0:ℝ) 2, ∫ z, z / (1 + a * z) ∂ν = 1 / (2 - a) := by
  set h : ℝ → ℝ := fun a => ∫ z, z / (1 + a * z) ∂ν with hh
  have bd : ∀ a, 0 < a → ∀ᵐ z ∂ν, 0 ≤ z / (1 + a * z) ∧ z / (1 + a * z) ≤ 1 / a := by
    intro a ha
    filter_upwards [h0] with z hz
    have : 0 < 1 + a * z := by positivity
    refine ⟨div_nonneg hz this.le, ?_⟩
    rw [div_le_div_iff₀ this ha]; linarith
  have hint : ∀ a, 0 < a → Integrable (fun z => z / (1 + a * z)) ν := by
    intro a ha
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (1 / a) ?_
    filter_upwards [bd a ha] with z hz
    rw [Real.norm_of_nonneg hz.1]; exact hz.2
  -- near 0 the left side is larger than the right side
  obtain ⟨a0, ha0, ha01, hbig⟩ : ∃ a0 : ℝ, 0 < a0 ∧ a0 ≤ 1 ∧ 1 / (2 - a0) ≤ h a0 := by
    set f : ℕ → ℝ → ℝ≥0∞ := fun n z => ENNReal.ofReal (z / (1 + z / (n + 1))) with hf
    have hmono : ∀ᵐ z ∂ν, Monotone fun n => f n z := by
      filter_upwards [h0] with z hz m n hmn
      refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hz (by positivity) ?_)
      have : (m:ℝ) ≤ n := by exact_mod_cast hmn
      gcongr
    have hsup : ∀ᵐ z ∂ν, ⨆ n, f n z = ENNReal.ofReal z := by
      filter_upwards [h0, hmono] with z hz hm
      refine iSup_eq_of_tendsto hm (ENNReal.tendsto_ofReal ?_)
      have h1 : Tendsto (fun n : ℕ => z / ((n:ℝ) + 1)) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul z
        simpa [div_eq_mul_inv] using this
      have h2 := (tendsto_const_nhds (x := z)).div (h1.const_add 1)
        (show (1:ℝ) + 0 ≠ 0 by norm_num)
      simpa [Pi.div_def] using h2
    have e := lintegral_iSup' (μ := ν) (f := f)
      (fun n => by simp only [hf]; exact Measurable.aemeasurable (by fun_prop)) hmono
    rw [lintegral_congr_ae hsup] at e
    have ev1 : ∀ᶠ n in atTop, (2⁻¹ : ℝ≥0∞) < ∫⁻ z, f n z ∂ν := by
      obtain ⟨n, hn⟩ := lt_iSup_iff.1 (e ▸ hZ)
      filter_upwards [eventually_ge_atTop n] with m hm
      exact hn.trans_le (lintegral_mono_ae (hmono.mono fun z hz => hz hm))
    set c := (∫⁻ z, ENNReal.ofReal z ∂ν) with hc
    obtain ⟨b, hb1, hb2⟩ := exists_between hZ
    have hbt : b ≠ ∞ := (hb2.trans_le le_top).ne
    have hb : (1/2 : ℝ) < b.toReal := by
      have := (ENNReal.toReal_lt_toReal (by simp) hbt).2 hb1
      simpa using this
    have ev2 : ∀ᶠ n in atTop, b < ∫⁻ z, f n z ∂ν := by
      obtain ⟨n, hn⟩ := lt_iSup_iff.1 (e ▸ hb2)
      filter_upwards [eventually_ge_atTop n] with m hm
      exact hn.trans_le (lintegral_mono_ae (hmono.mono fun z hz => hz hm))
    have ev3 : ∀ᶠ n : ℕ in atTop, 1 / (2 - 1 / ((n:ℝ) + 1)) < b.toReal := by
      have t1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 2
      have t2 := (tendsto_const_nhds (x := (1:ℝ))).div t1 (by norm_num)
      exact t2.eventually_lt_const (by simpa using hb)
    obtain ⟨n, hn, hn3⟩ := (ev2.and ev3).exists
    have hpos : (0:ℝ) < 1 / (n + 1) := by positivity
    have hfe : ∀ z, f n z = ENNReal.ofReal (z / (1 + 1 / (n + 1) * z)) := fun z => by
      simp only [hf]; congr 3; ring
    refine ⟨1 / (n + 1), hpos, ?_, hn3.le.trans ?_⟩
    · rw [div_le_one (by positivity)]; have := Nat.cast_nonneg (α := ℝ) n; linarith
    simp only [hfe] at hn
    rw [← ofReal_integral_eq_lintegral_ofReal (hint _ hpos) ((bd _ hpos).mono fun z hz => hz.1)]
      at hn
    exact ((ENNReal.lt_ofReal_iff_toReal_lt hbt).1 hn).le
  have hcont : ContinuousOn h (Icc a0 (7/4)) := by
    refine continuousOn_of_dominated (bound := fun _ => 1 / a0)
      (fun a _ => Measurable.aestronglyMeasurable (by fun_prop)) (fun a ha => ?_)
      (integrable_const _) ?_
    · filter_upwards [bd a (ha0.trans_le ha.1)] with z hz
      rw [Real.norm_of_nonneg hz.1]
      exact hz.2.trans (one_div_le_one_div_of_le ha0 ha.1)
    · filter_upwards [h0] with z hz
      have hne : ∀ a ∈ Icc a0 (7/4), 1 + a * z ≠ 0 := fun a ha => by
        have : 0 < a := ha0.trans_le ha.1
        positivity
      have h1 : ContinuousOn (fun a : ℝ => 1 + a * z) (Icc a0 (7/4)) :=
        Continuous.continuousOn (by fun_prop)
      exact (continuousOn_const (c := z)).div h1 hne
  set φ : ℝ → ℝ := fun a => h a - 1 / (2 - a) with hφ
  have hφc : ContinuousOn φ (Icc a0 (7/4)) := by
    have hne : ∀ a ∈ Icc a0 (7/4), (2:ℝ) - a ≠ 0 := fun a ha h' => by
      have := ha.2; linarith
    have h1 : ContinuousOn (fun a : ℝ => 2 - a) (Icc a0 (7/4)) :=
      Continuous.continuousOn (by fun_prop)
    exact hcont.sub ((continuousOn_const (c := (1:ℝ))).div h1 hne)
  have h1 : 0 ≤ φ a0 := by simp only [hφ]; linarith
  have h2 : φ (7/4) ≤ 0 := by
    have h3 : h (7/4) ≤ 1 / (7/4) := by
      have := integral_mono_ae (hint (7/4) (by norm_num)) (integrable_const (1 / (7/4 : ℝ)))
        ((bd (7/4) (by norm_num)).mono fun z hz => hz.2)
      simpa [hh] using this
    simp only [hφ]; norm_num at h3 ⊢; linarith
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc' (by linarith : a0 ≤ 7/4) hφc ⟨h2, h1⟩
  refine ⟨a, ⟨ha0.trans_le ha.1, by linarith [ha.2]⟩, ?_⟩
  simp only [hφ] at he; change h a = _; linarith

/-- `rho = a/δ` exists and `∫ rho dX` diverges at 0. -/
def RhoNotIntegrable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure ℝ} (M : Market Ω ν) : Prop :=
  ∃ a ∈ Ioo (0:ℝ) 2, ∫ z, z / (1 + a * z) ∂ν = 1 / (2 - a) ∧
    ∀ᵐ ω ∂M.μ, ¬ ∃ P : ℝ → ℝ, (∃ p, Tendsto P (𝓝[>] 0) (𝓝 p)) ∧
      ∀ s t, 0 < s → s ≤ t → t ≤ 1 → ∀ S : Finset ℕ,
        (∀ n, n ∈ S ↔ n ∈ M.J ω ∧ M.T ω n ∈ Ioc s t) →
        P t - P s = ∑ n ∈ S, a * M.Y ω n

lemma rho_part {Ω : Type*} [MeasurableSpace Ω] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (M : Market Ω ν) (h0 : ∀ᵐ z ∂ν, 0 ≤ z)
    (hZ : (2⁻¹ : ℝ≥0∞) < ∫⁻ z, ENNReal.ofReal z ∂ν) : RhoNotIntegrable M := by
  obtain ⟨a, ha, hr⟩ := rho_exists' h0 hZ
  exact ⟨a, ha, hr, M.rho_not_integrable inferInstance ha.1⟩

/-! ## Theorem 2 -/

/-- some proportion `κ` has a positive expected log gain -/
lemma exists_kappa {ν : Measure ℝ} [IsProbabilityMeasure ν] (h0 : ∀ᵐ z ∂ν, 0 ≤ z)
    (hV : Integrable V ν) (hZ : (2⁻¹ : ℝ≥0∞) < ∫⁻ z, ENNReal.ofReal z ∂ν) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ Integrable (fun z => Real.log (1 + κ * z)) ν ∧
      0 < Real.log (1 - κ/2) + ∫ z, Real.log (1 + κ * z) ∂ν := by
  set k : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1) with hk
  have k0 : ∀ n, 0 < k n := fun n => by positivity
  have k1 : ∀ n, k n ≤ 1 := fun n => by
    simp only [hk]; rw [div_le_one (by positivity)]
    have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hint : ∀ n, Integrable (fun z => Real.log (1 + k n * z)) ν := fun n => by
    refine hV.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [h0] with z hz
    have h1 : 0 ≤ k n * z := mul_nonneg (k0 n).le hz
    have h2 : k n * z ≤ z := mul_le_of_le_one_left hz (k1 n)
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
    exact Real.log_le_log (by linarith) (by linarith)
  set f : ℕ → ℝ → ℝ≥0∞ := fun n z => ENNReal.ofReal (Real.log (1 + k n * z) / k n) with hf
  have key : ∀ z, 0 ≤ z → Monotone (fun n => f n z) ∧ ⨆ n, f n z = ENNReal.ofReal z := by
    intro z hz
    have mono : Monotone fun n => f n z := by
      intro m n hmn
      refine ENNReal.ofReal_le_ofReal ?_
      have hmn' : k n ≤ k m := by
        simp only [hk]
        have : (m:ℝ) ≤ n := by exact_mod_cast hmn
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      -- concavity of the logarithm
      have hc := (strictConcaveOn_log_Ioi.concaveOn).2
        (show (1:ℝ) ∈ Ioi 0 by norm_num)
        (show 1 + k m * z ∈ Ioi (0:ℝ) by
          have := mul_nonneg (k0 m).le hz; exact mem_Ioi.2 (by linarith))
        (show 0 ≤ 1 - k n / k m by
          rw [sub_nonneg, div_le_one (k0 m)]; exact hmn')
        (show 0 ≤ k n / k m from div_nonneg (k0 n).le (k0 m).le) (by ring)
      have e : (1 - k n / k m) • (1:ℝ) + (k n / k m) • (1 + k m * z) = 1 + k n * z := by
        have := (k0 m).ne'
        simp only [smul_eq_mul]; field_simp; ring
      rw [e, Real.log_one, smul_zero, zero_add, smul_eq_mul] at hc
      rw [le_div_iff₀ (k0 n)]
      refine le_trans (le_of_eq ?_) hc
      ring
    refine ⟨mono, iSup_eq_of_tendsto mono (ENNReal.tendsto_ofReal ?_)⟩
    have hd : HasDerivAt (fun x : ℝ => Real.log (1 + x * z)) z 0 := by
      have := ((hasDerivAt_id (0:ℝ)).mul_const z).const_add 1
      have := this.log (by simp)
      simpa using this
    have t : Tendsto k atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n => (k0 n).ne'⟩
    have := (hasDerivAt_iff_tendsto_slope.1 hd).comp t
    refine this.congr fun n => ?_
    simp [slope_def_field]
  have e := lintegral_iSup' (μ := ν) (f := f)
    (fun n => by simp only [hf]; exact Measurable.aemeasurable (by fun_prop))
    (h0.mono fun z hz => (key z hz).1)
  rw [lintegral_congr_ae (h0.mono fun z hz => (key z hz).2)] at e
  obtain ⟨b, hb1, hb2⟩ := exists_between hZ
  have hbt : b ≠ ∞ := (hb2.trans_le le_top).ne
  have hb : (1/2 : ℝ) < b.toReal := by
    have := (ENNReal.toReal_lt_toReal (by simp) hbt).2 hb1
    simpa using this
  have ev2 : ∀ᶠ n in atTop, b < ∫⁻ z, f n z ∂ν := by
    obtain ⟨n, hn⟩ := lt_iSup_iff.1 (e ▸ hb2)
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hn.trans_le (lintegral_mono_ae (h0.mono fun z hz => (key z hz).1 hm))
  have ev3 : ∀ᶠ n : ℕ in atTop, (1/2) / (1 - k n / 2) < b.toReal := by
    have t1 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2).const_sub 1
    have t2 := (tendsto_const_nhds (x := (1/2:ℝ))).div t1 (by norm_num)
    exact t2.eventually_lt_const (by simpa using hb)
  obtain ⟨n, hn, hn3⟩ := (ev2.and ev3).exists
  refine ⟨k n, k0 n, k1 n, hint n, ?_⟩
  have pos : ∀ᵐ z ∂ν, 0 ≤ Real.log (1 + k n * z) / k n := h0.mono fun z hz =>
    div_nonneg (Real.log_nonneg (by have := mul_nonneg (k0 n).le hz; linarith)) (k0 n).le
  simp only [hf] at hn
  rw [← ofReal_integral_eq_lintegral_ofReal ((hint n).div_const _) pos,
    ENNReal.lt_ofReal_iff_toReal_lt hbt, integral_div, lt_div_iff₀ (k0 n)] at hn
  have h1 : (0:ℝ) < 1 - k n / 2 := by have := k1 n; linarith
  have h2 := Real.one_sub_inv_le_log_of_pos h1
  have h3 : 1 - (1 - k n / 2)⁻¹ = -((1/2) / (1 - k n / 2) * k n) := by
    have : (2:ℝ) - k n ≠ 0 := by have := k1 n; linarith
    have e : 1 - k n / 2 = (2 - k n) / 2 := by ring
    rw [e]
    field_simp
    ring
  have h4 := mul_lt_mul_of_pos_right hn3 (k0 n)
  linarith

/-- **Theorem 2.** If `E log(1+Z) < ∞` and `E Z > 1/2`, then in the market with intensity `dt/t`
there is instant arbitrage, and `rho` exists and is not integrable at 0. -/
theorem theorem2 (ν : Measure ℝ) [IsProbabilityMeasure ν] (h0 : ∀ᵐ z ∂ν, 0 ≤ z)
    (hV : Integrable V ν) (hZ : (2⁻¹ : ℝ≥0∞) < ∫⁻ z, ENNReal.ofReal z ∂ν) :
    Build.Arbitrage (Build.market ν h0) ∧ RhoNotIntegrable (Build.market ν h0) := by
  refine ⟨?_, rho_part _ h0 hZ⟩
  obtain ⟨κ, κ0, κ1, hL, hpos⟩ := exists_kappa h0 hV hZ
  set ψ : ℝ → ℝ := fun y => Real.log (1 + κ * y) with hψ
  have ψm : Measurable ψ := by rw [hψ]; fun_prop
  set m := ∫ y, ψ y ∂Build.markLaw ν with hm
  have m0 : 0 < m := by
    have e : ψ (-(1/2)) = Real.log (1 - κ/2) := by
      simp only [hψ]; congr 1; ring
    rw [hm, Build.markLaw_integral ν hL, e]
    exact div_pos hpos two_pos
  set l := m / 2 with hl
  have l0 : 0 < l := half_pos m0
  set w : ℝ → ℝ := fun s => (max s 0) ^ l with hw
  have wpos : ∀ s, 0 < s → w s = s ^ l := fun s hs => by simp only [hw, max_eq_left hs.le]
  have hcp : Build.Cp w κ := by
    refine ⟨κ0, κ1, fun s => Real.rpow_nonneg (le_max_right _ _) _, fun a b hab => ?_, ?_⟩
    · exact Real.rpow_le_rpow (le_max_right _ _) (max_le_max hab le_rfl) l0.le
    · have c : Continuous w :=
        (continuous_id.max continuous_const).rpow_const fun _ => Or.inr l0.le
      have e : w 0 = 0 := by simp only [hw, max_self]; exact Real.zero_rpow l0.ne'
      have t : Tendsto w (𝓝[>] 0) (𝓝 (w 0)) := c.continuousAt.continuousWithinAt
      rwa [e] at t
  refine Build.arbitrage ν h0 hcp (Build.ae_Om ν h0 (Q := fun ω =>
    Summable (fun i => w (Real.exp (-Build.S ω i))) ∧
    Summable (fun i => w (Real.exp (-Build.S ω i)) * max (Build.ys ω i) 0) ∧
    ∃ n0, ∀ n, n0 ≤ n → 0 < Cap.c κ (fun i => w (Real.exp (-Build.S ω i))) (Build.ys ω) n) ?_
    |>.mono fun ω h => h)
  have ea : ∀ (ω : Build.Path) i, w (Real.exp (-Build.S ω i)) = Real.exp (-(l * Build.S ω i)) := by
    intro ω i
    rw [wpos _ (Real.exp_pos _), ← Real.exp_mul]; congr 1; ring
  -- the integrability of the log of the up jump
  set U : ℝ → ℝ := fun y => Real.log (1 + max y 0) with hU
  have Um : Measurable U := by rw [hU]; fun_prop
  have hUi : Integrable U ν := hV.congr (h0.mono fun z hz => by
    simp only [hU, V, max_eq_left hz])
  filter_upwards [Build.slln_S ν, Build.slln_mark ν U Um (Build.markLaw_integrable ν hUi),
    Build.slln_mark ν ψ ψm (Build.markLaw_integrable ν hL), Build.ae_good ν h0]
    with ω hS hUa hψa hg
  -- a term of a convergent average is small
  have small : Tendsto (fun n : ℕ => U (ω n).2 / n) atTop (𝓝 0) := by
    have h1 := hUa.comp (tendsto_add_atTop_nat 1)
    have r : Tendsto (fun n : ℕ => (((n+1 : ℕ)) : ℝ) / n) atTop (𝓝 1) := by
      have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      push_cast
      field_simp
    have h2 := (h1.mul r).sub hUa
    rw [mul_one, sub_self] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have : ((n:ℝ) + 1) ≠ 0 := by positivity
    simp only [Function.comp, Finset.sum_range_succ]
    push_cast
    field_simp
    ring
  have Sbig : ∀ᶠ n : ℕ in atTop, (n:ℝ)/2 ≤ Build.S ω n := by
    filter_upwards [hS.eventually_const_lt (show (1/2:ℝ) < 1 by norm_num),
      eventually_gt_atTop 0] with n hn hn0
    have : (0:ℝ) < n := Nat.cast_pos.2 hn0
    rw [lt_div_iff₀ this] at hn; linarith
  have geo : ∀ b : ℝ, 0 < b → Summable fun n : ℕ => Real.exp (-(b * n)) := fun b hb => by
    have := Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 hb)
    exact this.congr fun n => by congr 1; ring
  have sa : Summable (fun i => w (Real.exp (-Build.S ω i))) := by
    refine Summable.of_norm_bounded_eventually_nat (geo (l/2) (half_pos l0)) ?_
    filter_upwards [Sbig] with n hn
    rw [ea, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, neg_le_neg_iff]
    have := mul_le_mul_of_nonneg_left hn l0.le
    linarith
  have say : Summable (fun i => w (Real.exp (-Build.S ω i)) * max (Build.ys ω i) 0) := by
    refine Summable.of_norm_bounded_eventually_nat (geo (l/4) (by linarith)) ?_
    filter_upwards [Sbig, small.eventually_lt_const (show 0 < l/4 by linarith),
      eventually_gt_atTop 0] with n hn hs hn0
    have npos : (0:ℝ) < n := Nat.cast_pos.2 hn0
    rw [div_lt_iff₀ npos] at hs
    have y1 : max (Build.ys ω n) 0 ≤ Real.exp (l/4 * n) := by
      have p : (0:ℝ) < 1 + max (ω n).2 0 := by
        have := le_max_right (ω n).2 0; linarith
      have := (Real.log_le_iff_le_exp p).1 hs.le
      unfold Build.ys; linarith
    rw [ea, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (le_max_right _ _))]
    refine (mul_le_mul_of_nonneg_left y1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left hn l0.le
    linarith
  refine ⟨sa, say, 0, fun n _ => ?_⟩
  -- the random walk of log gains drifts to +∞
  set Pn : ℕ → ℝ := fun n => (∑ i ∈ Finset.range n, ψ (ω i).2) - l * (Build.S ω n - Build.S ω 0)
    with hPn
  have drift : Tendsto (fun n : ℕ => Pn n / n) atTop (𝓝 (m - l * 1)) := by
    have h3 := (tendsto_const_div_atTop_nhds_zero_nat (Build.S ω 0))
    have h4 := hψa.sub ((hS.sub h3).const_mul l)
    rw [sub_zero] at h4
    refine h4.congr fun n => ?_
    simp only [hPn]; ring
  have Ptop : Tendsto Pn atTop atTop := by
    have : 0 < m - l * 1 := by rw [hl]; linarith
    refine (drift.pos_mul_atTop this tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne')
  obtain ⟨B, hB⟩ : BddBelow (range Pn) := (isBoundedUnder_of_eventually_ge (Ptop.eventually_ge_atTop 0)).bddBelow_range
  have had : Cap.Adm κ (fun i => w (Real.exp (-Build.S ω i))) (Build.ys ω) := by
    refine ⟨κ0, κ1, fun i => hcp.w0 _, fun i j h => hcp.mono ?_, sa.tendsto_atTop_zero,
      fun i => ?_, say⟩
    · exact Real.exp_le_exp.2 (neg_le_neg ((Build.S_mono hg).monotone h))
    · unfold Build.ys
      rcases hg.2.1 i with h | h
      · exact h.ge
      · exact le_trans (by norm_num) h
  set a : ℕ → ℝ := fun i => w (Real.exp (-Build.S ω i)) with ha
  set L : ℕ → ℝ := fun i => a i / (2 * κ) * Real.exp (B - Pn i) with hLd
  have Lpos : ∀ i, 0 < L i := fun i => by
    refine mul_pos (div_pos ?_ (by linarith)) (Real.exp_pos _)
    simp only [ha, ea]; exact Real.exp_pos _
  have e1 : ∀ i, Real.exp (B - Pn i) ≤ 1 := fun i => by
    rw [Real.exp_le_one_iff, sub_nonpos]; exact hB ⟨i, rfl⟩
  have Lk : ∀ i, κ * L i ≤ a i / 2 := fun i => by
    have h1 : κ * L i = a i / 2 * Real.exp (B - Pn i) := by
      simp only [hLd]; field_simp
    rw [h1]
    exact mul_le_of_le_one_right (div_nonneg (had.a0 i) two_pos.le) (e1 i)
  refine lt_of_lt_of_le (Lpos n) (Cap.le_c had (L := L) (n0 := 0) (fun i _ => ?_) (fun i _ => ?_)
    (Nat.zero_le n))
  · have h1 : L i ≤ a i / κ := by
      rw [le_div_iff₀ κ0, mul_comm]
      exact (Lk i).trans (by have := had.a0 i; linarith)
    exact h1.trans (le_add_of_nonneg_left (Cap.tail_nonneg i))
  · have cap : κ * L (i+1) ≤ a i := by
      have := had.anti (Nat.le_succ i)
      have := had.a0 i
      linarith [Lk (i+1)]
    have p : 0 < 1 + κ * (ω i).2 := by
      have := had.y0 i
      unfold Build.ys at this
      have := mul_le_mul_of_nonneg_left this κ0.le
      linarith
    refine le_of_eq ?_
    show L i = L (i+1) + min (a i) (κ * L (i+1)) * (ω i).2
    rw [min_eq_right cap]
    have e2 : L (i+1) + κ * L (i+1) * (ω i).2 = L (i+1) * Real.exp (ψ (ω i).2) := by
      simp only [hψ]; rw [Real.exp_log p]; ring
    have e3 : a (i+1) = a i * Real.exp (-(l * (Build.S ω (i+1) - Build.S ω i))) := by
      simp only [ha, ea]
      rw [← Real.exp_add]; congr 1; ring
    have e4 : Pn (i+1) = Pn i + ψ (ω i).2 - l * (Build.S ω (i+1) - Build.S ω i) := by
      simp only [hPn, Finset.sum_range_succ]; ring
    rw [e2]
    simp only [hLd]
    rw [e3, e4]
    have : Real.exp (B - Pn i) = Real.exp (-(l * (Build.S ω (i+1) - Build.S ω i)))
        * Real.exp (B - (Pn i + ψ (ω i).2 - l * (Build.S ω (i+1) - Build.S ω i)))
        * Real.exp (ψ (ω i).2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [this]; ring

end Entry200

/-! # Theorem 4: the doubling condition cannot be dropped -/

namespace Entry200
namespace Four

noncomputable def AA (k : ℕ) : ℝ := 2 ^ (4^k)

/-- the up marks: `z_0 = e - 1`, `z_k = exp(2^(4^k)) - 1` -/
noncomputable def zz (k : ℕ) : ℝ := if k = 0 then Real.exp 1 - 1 else Real.exp (AA k) - 1

noncomputable def qq (k : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ (4^(k+1))

noncomputable def pp : ℕ → ℝ≥0∞
  | 0 => 1 - ∑' k, qq k
  | k+1 => qq k

/-- `P(V = 2^(4^k)) = 2^(-4^k)` for `k ≥ 1`, and `V = 1` otherwise -/
noncomputable def ν4 : Measure ℝ := Measure.sum fun k => pp k • Measure.dirac (zz k)

lemma four_pow_ge (k : ℕ) : k + 1 ≤ 4^k := Nat.lt_pow_self (by norm_num)

lemma qq_sum : ∑' k, qq k ≤ 1 := by
  have h : ∀ k, qq k ≤ (2⁻¹ : ℝ≥0∞) ^ (k+1) := fun k =>
    pow_le_pow_right_of_le_one' (by simp)
      (le_trans (by omega) (four_pow_ge (k+1)))
  refine (ENNReal.tsum_le_tsum h).trans (le_of_eq ?_)
  simp only [pow_succ']
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

lemma pp_sum : ∑' k, pp k = 1 := by
  rw [tsum_eq_zero_add' ENNReal.summable]
  exact tsub_add_cancel_of_le qq_sum

instance : IsProbabilityMeasure ν4 := ⟨by
  rw [ν4, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact pp_sum⟩

lemma AA_ge (k : ℕ) (hk : 1 ≤ k) : 16 ≤ AA k := by
  have : 4 ≤ 4^k := by
    calc 4 = 4^1 := rfl
      _ ≤ 4^k := Nat.pow_le_pow_right (by norm_num) hk
  calc (16:ℝ) = 2^4 := by norm_num
    _ ≤ AA k := pow_le_pow_right₀ (by norm_num) this

lemma zz_pos (k : ℕ) : 0 < zz k := by
  unfold zz
  split_ifs
  · have := Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num); linarith
  · have h : 0 < AA k := by unfold AA; positivity
    have := Real.add_one_lt_exp h.ne'; linarith

lemma V_zz (k : ℕ) (hk : 1 ≤ k) : V (zz k) = AA k := by
  unfold V zz
  rw [if_neg (by omega), add_sub_cancel, Real.log_exp]

lemma V_zz0 : V (zz 0) = 1 := by
  unfold V zz
  rw [if_pos rfl, add_sub_cancel, Real.log_exp]

lemma ae_ν4 : ∀ᵐ z ∂ν4, ∃ k, z = zz k := by
  rw [ν4, Measure.ae_sum_iff]
  intro k
  refine Measure.ae_smul_measure ?_ _
  rw [ae_dirac_eq]
  exact ⟨k, rfl⟩

lemma ae_nonneg : ∀ᵐ z ∂ν4, 0 ≤ z := ae_ν4.mono fun z ⟨k, h⟩ => h ▸ (zz_pos k).le

/-- `E log(1+Z) = ∞` -/
theorem mean_log : ∫⁻ z, ENNReal.ofReal (V z) ∂ν4 = ∞ := by
  rw [ν4, lintegral_sum_measure]
  have h : ∀ k, (∫⁻ z, ENNReal.ofReal (V z) ∂(pp (k+1) • Measure.dirac (zz (k+1)))) = 1 := by
    intro k
    rw [lintegral_smul_measure, lintegral_dirac' _ (by fun_prop), V_zz _ (by omega)]
    show qq k * ENNReal.ofReal (AA (k+1)) = 1
    have : ENNReal.ofReal (AA (k+1)) = (2:ℝ≥0∞) ^ (4^(k+1)) := by
      unfold AA; rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
    rw [this, qq, ← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [h]
  rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero, add_top]

lemma mean_up : (2⁻¹ : ℝ≥0∞) < ∫⁻ z, ENNReal.ofReal z ∂ν4 := by
  have : ∫⁻ z, ENNReal.ofReal z ∂ν4 = ∞ := by
    refine top_unique (mean_log ▸ lintegral_mono_ae ?_)
    filter_upwards [ae_nonneg] with z hz
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + z by linarith)
    exact ENNReal.ofReal_le_ofReal (by unfold V; linarith)
  rw [this]
  exact ENNReal.inv_lt_top.2 two_pos

/-! ## Blocks in the clock `log(1/t)` -/

/-- length of block `k` -/
def NN (k : ℕ) : ℕ := k^2 * 2^(4^k)
def BB (k : ℕ) : ℕ := ∑ i ∈ Finset.range (k+1), NN i

lemma BB_succ (k : ℕ) : BB (k+1) = BB k + NN (k+1) := Finset.sum_range_succ _ _

lemma BB_mono : Monotone BB := fun _ _ h =>
  Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

lemma le_NN (k : ℕ) (hk : 1 ≤ k) : k ≤ NN k := by
  unfold NN
  calc k ≤ k^2 := Nat.le_self_pow two_ne_zero k
    _ ≤ k^2 * 2^(4^k) := Nat.le_mul_of_pos_right _ (by positivity)

lemma le_BB (k : ℕ) : k ≤ BB k := by
  rcases Nat.eq_zero_or_pos k with h | h
  · omega
  · exact (le_NN k h).trans
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega)))

lemma exBB (x : ℝ) : ∃ k : ℕ, x < BB k := by
  obtain ⟨n, hn⟩ := exists_nat_gt x
  exact ⟨n, hn.trans_le (by exact_mod_cast le_BB n)⟩

/-- the block of the log-time `x` -/
noncomputable def K (x : ℝ) : ℕ := Nat.find (exBB x)

lemma K_mono : Monotone K := fun _ _ h =>
  Nat.find_le (h.trans_lt (Nat.find_spec (exBB _)))

lemma K_eq {x : ℝ} {j : ℕ} (h : K x = j+1) : (BB j : ℝ) ≤ x ∧ x < BB (j+1) := by
  refine ⟨not_lt.1 (Nat.find_min (exBB x) (show j < K x by omega)), ?_⟩
  rw [← h]; exact Nat.find_spec (exBB x)

lemma K_of {x : ℝ} {j : ℕ} (h1 : (BB j : ℝ) ≤ x) (h2 : x < BB (j+1)) : K x = j+1 := by
  refine (Nat.find_eq_iff _).2 ⟨h2, fun m hm => not_lt.2 (le_trans ?_ h1)⟩
  exact_mod_cast BB_mono (show m ≤ j by omega)

lemma K_ge {x : ℝ} {j : ℕ} (h : (BB j : ℝ) ≤ x) : j+1 ≤ K x := by
  refine (Nat.le_find_iff _ _).2 fun m hm => not_lt.2 (le_trans ?_ h)
  exact_mod_cast BB_mono (show m ≤ j by omega)

/-! ## The bet -/

/-- `h_k = 2^(-k) / (k^2 z_k)`, with `h_0 = h_1` -/
noncomputable def hh (k : ℕ) : ℝ := (1/2)^(max k 1) / ((max k 1 : ℕ)^2 * zz (max k 1))

lemma hh_pos (k : ℕ) : 0 < hh k := by
  unfold hh
  have h1 : (0:ℝ) < (max k 1 : ℕ) := by exact_mod_cast (show 0 < max k 1 by omega)
  have := zz_pos (max k 1)
  positivity

lemma hh_of {k : ℕ} (hk : 1 ≤ k) : hh k = (1/2)^k / ((k:ℝ)^2 * zz k) := by
  unfold hh; rw [max_eq_left hk]

lemma zz_mono : Monotone zz := by
  refine monotone_nat_of_le_succ fun k => ?_
  have h : ∀ m, 1 ≤ m → zz m = Real.exp (AA m) - 1 := fun m hm => if_neg (by omega)
  rw [h (k+1) (by omega)]
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0
    have : (1:ℝ) ≤ AA 1 := le_trans (by norm_num) (AA_ge 1 le_rfl)
    have := Real.exp_le_exp.2 this
    show Real.exp 1 - 1 ≤ _
    linarith
  · rw [h k h0]
    have : AA k ≤ AA (k+1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have := Real.exp_le_exp.2 this
    linarith

lemma hh_anti : Antitone hh := by
  intro a b hab
  have m : max a 1 ≤ max b 1 := max_le_max hab le_rfl
  have c : ((max a 1 : ℕ):ℝ) ≤ (max b 1 : ℕ) := by exact_mod_cast m
  have c0 : (0:ℝ) < (max a 1 : ℕ) := by exact_mod_cast (show 0 < max a 1 by omega)
  unfold hh
  refine div_le_div₀ (by positivity) (pow_le_pow_of_le_one (by norm_num) (by norm_num) m)
    (mul_pos (by positivity) (zz_pos _)) ?_
  exact mul_le_mul (pow_le_pow_left₀ c0.le c 2) (zz_mono m) (zz_pos _).le (by positivity)

lemma hh_le (k : ℕ) : hh k ≤ (1/2)^k := by
  have m : k ≤ max k 1 := le_max_left _ _
  have c : (1:ℝ) ≤ (max k 1 : ℕ) := by exact_mod_cast (show 1 ≤ max k 1 by omega)
  have z : (1:ℝ) ≤ zz (max k 1) := by
    have h1 : zz 0 ≤ zz (max k 1) := zz_mono (Nat.zero_le _)
    have h2 : (1:ℝ) ≤ zz 0 := by
      have := Real.exp_one_gt_d9
      show (1:ℝ) ≤ Real.exp 1 - 1
      linarith
    linarith
  unfold hh
  have d : (1:ℝ) ≤ (max k 1 : ℕ)^2 * zz (max k 1) := by
    have := one_le_pow₀ c (n := 2)
    exact one_le_mul_of_one_le_of_one_le this z
  exact (div_le_self (by positivity) d).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) m)

noncomputable def w4 (s : ℝ) : ℝ := if 0 < s then hh (K (-Real.log s)) else 0

lemma cp4 : Build.Cp w4 1 where
  k0 := one_pos
  k1 := le_rfl
  w0 := fun s => by unfold w4; split_ifs; exacts [(hh_pos _).le, le_rfl]
  mono := fun a b hab => by
    unfold w4
    split_ifs with ha hb hb
    · exact hh_anti (K_mono (neg_le_neg (Real.log_le_log ha hab)))
    · exact absurd (ha.trans_le hab) hb
    · exact (hh_pos _).le
    · exact le_rfl
  lim := by
    rw [Metric.tendsto_nhds]
    intro e he
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one he (show (1/2:ℝ) < 1 by norm_num)
    have : ∀ᶠ s in 𝓝[>] (0:ℝ), s < Real.exp (-(BB n : ℝ)) :=
      nhdsWithin_le_nhds (eventually_lt_nhds (Real.exp_pos _))
    filter_upwards [this, self_mem_nhdsWithin] with s hs (s0 : 0 < s)
    have h1 : (BB n : ℝ) ≤ -Real.log s := by
      have := (Real.log_lt_iff_lt_exp s0).2 hs
      linarith
    have h2 := K_ge h1
    unfold w4
    rw [if_pos s0, Real.dist_eq, sub_zero, abs_of_pos (hh_pos _)]
    exact lt_of_le_of_lt (hh_le _)
      (lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hn)

lemma w4_exp (x : ℝ) : w4 (Real.exp (-x)) = hh (K x) := by
  unfold w4
  rw [if_pos (Real.exp_pos _), Real.log_exp, neg_neg]

/-! ## Counting marks -/

/-- Chernoff bound for the number of indices in `I` whose pair lies in `E` -/
lemma chernoff (ν : Measure ℝ) [IsProbabilityMeasure ν] (I : Finset ℕ) {E : Set (ℝ × ℝ)}
    (hE : MeasurableSet E) [DecidablePred (· ∈ E)] (θ c : ℝ) :
    Build.μ0 ν {ω | θ * c ≤ θ * ((I.filter fun i => ω i ∈ E).card : ℝ)}
      ≤ ENNReal.ofReal (Real.exp (-(θ * c)
          + I.card * ((Build.P ν).real E * (Real.exp θ - 1)))) := by
  set φ : ℝ × ℝ → ℝ≥0∞ := fun a => if a ∈ E then ENNReal.ofReal (Real.exp θ) else 1 with hφ
  have φm : Measurable φ := Measurable.ite hE measurable_const measurable_const
  have ind : ProbabilityTheory.iIndepFun (fun (i : ℕ) (ω : Build.Path) => φ (ω i))
      (Build.μ0 ν) :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => Build.P ν) (X := fun _ a => φ a)
      (fun _ => φm)
  have prodeq : ∀ ω : Build.Path, ∏ i ∈ I, φ (ω i)
      = ENNReal.ofReal (Real.exp (θ * ((I.filter fun i => ω i ∈ E).card : ℝ))) := by
    intro ω
    simp only [hφ]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
      ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_comm]
  have one : ∀ i : ℕ, ∫⁻ ω, φ (ω i) ∂Build.μ0 ν
      = ENNReal.ofReal (1 + (Build.P ν).real E * (Real.exp θ - 1)) := by
    intro i
    have mp : MeasurePreserving (fun ω : Build.Path => ω i) (Build.μ0 ν) (Build.P ν) :=
      measurePreserving_eval_infinitePi (fun _ : ℕ => Build.P ν) i
    rw [mp.lintegral_comp φm, ← lintegral_add_compl φ hE]
    have e1 : ∫⁻ a in E, φ a ∂Build.P ν = ENNReal.ofReal (Real.exp θ) * Build.P ν E := by
      rw [← setLIntegral_const]
      exact setLIntegral_congr_fun hE fun a ha => if_pos ha
    have e2 : ∫⁻ a in Eᶜ, φ a ∂Build.P ν = Build.P ν Eᶜ := by
      rw [← setLIntegral_one]
      exact setLIntegral_congr_fun hE.compl fun a ha => if_neg ha
    have e3 : Build.P ν E = ENNReal.ofReal ((Build.P ν).real E) := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have e4 : Build.P ν Eᶜ = ENNReal.ofReal (1 - (Build.P ν).real E) := by
      rw [← probReal_compl_eq_one_sub hE, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have p0 : 0 ≤ (Build.P ν).real E := measureReal_nonneg
    have p1 : (Build.P ν).real E ≤ 1 := measureReal_le_one
    rw [e1, e2, e4]
    conv_lhs => rw [e3]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add
      (mul_nonneg (Real.exp_pos _).le p0) (by linarith)]
    congr 1; ring
  have total : ∫⁻ ω, ∏ i ∈ I, φ (ω i) ∂Build.μ0 ν
      ≤ ENNReal.ofReal (Real.exp (I.card * ((Build.P ν).real E * (Real.exp θ - 1)))) := by
    rw [ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun I
      (fun i (ω : Build.Path) => φ (ω i)) ind (fun i => φm.comp (measurable_pi_apply i))]
    simp only [one]
    rw [Finset.prod_const, Real.exp_nat_mul,
      ENNReal.ofReal_pow (Real.exp_pos _).le]
    refine pow_le_pow_left' (ENNReal.ofReal_le_ofReal ?_) _
    have := Real.add_one_le_exp ((Build.P ν).real E * (Real.exp θ - 1))
    linarith
  have mk := mul_meas_ge_le_lintegral (μ := Build.μ0 ν)
    (f := fun ω => ∏ i ∈ I, φ (ω i))
    (Finset.measurable_prod _ fun i _ => φm.comp (measurable_pi_apply i))
    (ENNReal.ofReal (Real.exp (θ * c)))
  have sub : {ω : Build.Path | θ * c ≤ θ * ((I.filter fun i => ω i ∈ E).card : ℝ)}
      ⊆ {ω | ENNReal.ofReal (Real.exp (θ * c)) ≤ ∏ i ∈ I, φ (ω i)} := by
    intro ω h
    show _ ≤ ∏ i ∈ I, φ (ω i)
    rw [prodeq]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h)
  have := (mul_le_mul_right (measure_mono sub) _).trans (mk.trans total)
  have e0 : ENNReal.ofReal (Real.exp (θ * c)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact Real.exp_pos _
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl e0) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub] at this
  refine this.trans (le_of_eq ?_)
  congr 2; ring

/-- inner indices of block `j`, and outer indices of block `j` -/
def Iin (j : ℕ) : Finset ℕ := Finset.Ico (BB (j-1) * 11 / 10 + 1) (BB j * 9 / 10)
def Jout (j : ℕ) : Finset ℕ := Finset.Ico (BB (j-1) * 9 / 10) (BB j * 11 / 10 + 1)

/-- marks equal to `z_j` -/
noncomputable def Eq_ (j : ℕ) : Set (ℝ × ℝ) := Prod.snd ⁻¹' {zz j}
/-- marks `z_i` with `i > j` -/
noncomputable def Gt_ (j : ℕ) : Set (ℝ × ℝ) := Prod.snd ⁻¹' (⋃ i, {zz (i+j+1)})

lemma BB_small (j : ℕ) (hj : 2 ≤ j) : 100 * BB (j-1) ≤ NN j ∧ 100 ≤ NN j := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m+2 := ⟨j-2, by omega⟩
  have s : ∀ n, BB n ≤ 2 * NN n + n^2 := by
    intro n
    induction n with
    | zero => simp [BB, NN]
    | succ n ih =>
      rw [BB_succ]
      have h1 : 2 * NN n + n^2 ≤ NN (n+1) := by
        have a : 8 * 2^(4^n) ≤ 2^(4^(n+1)) := by
          have : 4^n + 3 ≤ 4^(n+1) := by
            have := Nat.one_le_pow n 4 (by norm_num)
            rw [pow_succ]; omega
          calc 8 * 2^(4^n) = 2^(4^n + 3) := by rw [pow_add]; ring
            _ ≤ 2^(4^(n+1)) := Nat.pow_le_pow_right (by norm_num) this
        have b : 1 ≤ 2^(4^n) := Nat.one_le_two_pow
        unfold NN
        calc 2 * (n^2 * 2^(4^n)) + n^2 ≤ (n+1)^2 * (8 * 2^(4^n)) := by
              have c : n^2 ≤ (n+1)^2 := Nat.pow_le_pow_left (Nat.le_succ n) 2
              have d := Nat.mul_le_mul c b
              have e := Nat.mul_le_mul_right (2^(4^n)) c
              rw [mul_one] at d
              nlinarith
          _ ≤ (n+1)^2 * 2^(4^(n+1)) := Nat.mul_le_mul_left _ a
      omega
  have h2 : 1000 * 2^(4^(m+1)) ≤ 2^(4^(m+2)) := by
    have : 4^(m+1) + 10 ≤ 4^(m+2) := by
      have : 4 ≤ 4^(m+1) := by
        calc 4 = 4^1 := rfl
          _ ≤ 4^(m+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ 4 (m+1)]; omega
    calc 1000 * 2^(4^(m+1)) ≤ 2^10 * 2^(4^(m+1)) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2^(4^(m+1) + 10) := by rw [pow_add]; ring
      _ ≤ 2^(4^(m+2)) := Nat.pow_le_pow_right (by norm_num) this
  have b : 16 ≤ 2^(4^(m+1)) := by
    have : 4 ≤ 4^(m+1) := by
      calc 4 = 4^1 := rfl
        _ ≤ 4^(m+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 16 = 2^4 := rfl
      _ ≤ 2^(4^(m+1)) := Nat.pow_le_pow_right (by norm_num) this
  have h3 : 100 * (2 * NN (m+1) + (m+1)^2) ≤ NN (m+2) := by
    unfold NN
    have c : (m+1)^2 ≤ (m+2)^2 := Nat.pow_le_pow_left (by omega) 2
    have d : (m+1)^2 ≤ (m+1)^2 * 2^(4^(m+1)) := Nat.le_mul_of_pos_right _ (by positivity)
    calc 100 * (2 * ((m+1)^2 * 2^(4^(m+1))) + (m+1)^2)
        ≤ (m+1)^2 * (1000 * 2^(4^(m+1))) := by nlinarith
      _ ≤ (m+2)^2 * 2^(4^(m+2)) := Nat.mul_le_mul c h2
  have h4 : 100 ≤ NN (m+2) := by
    unfold NN
    have : 4 ≤ (m+2)^2 := Nat.pow_le_pow_left (by omega : 2 ≤ m+2) 2
    calc 100 ≤ 4 * (1000 * 16) := by norm_num
      _ ≤ (m+2)^2 * 2^(4^(m+2)) :=
        Nat.mul_le_mul this ((Nat.mul_le_mul_left _ b).trans h2)
  refine ⟨?_, h4⟩
  rw [show m+2-1 = m+1 by omega]
  exact (Nat.mul_le_mul_left _ (s (m+1))).trans h3

lemma card_Iin (j : ℕ) (hj : 2 ≤ j) : 8 * NN j ≤ 10 * (Iin j).card := by
  have h := BB_small j hj
  have e : BB j = BB (j-1) + NN j := by
    have := BB_succ (j-1)
    rwa [show j-1+1 = j by omega] at this
  unfold Iin
  rw [Nat.card_Ico]
  omega

lemma card_Jout (j : ℕ) (hj : 2 ≤ j) : 10 * (Jout j).card ≤ 12 * NN j := by
  have h := BB_small j hj
  have e : BB j = BB (j-1) + NN j := by
    have := BB_succ (j-1)
    rwa [show j-1+1 = j by omega] at this
  unfold Jout
  rw [Nat.card_Ico]
  omega

lemma zz_inj : Function.Injective zz := by
  refine StrictMono.injective (strictMono_nat_of_lt_succ fun k => ?_)
  have h : ∀ m, 1 ≤ m → zz m = Real.exp (AA m) - 1 := fun m hm => if_neg (by omega)
  rw [h (k+1) (by omega)]
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0
    have : (1:ℝ) < AA 1 := lt_of_lt_of_le (by norm_num) (AA_ge 1 le_rfl)
    have := Real.exp_lt_exp.2 this
    show Real.exp 1 - 1 < _
    linarith
  · rw [h k h0]
    have : AA k < AA (k+1) :=
      pow_lt_pow_right₀ (by norm_num) (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have := Real.exp_lt_exp.2 this
    linarith

lemma zz_neg (k : ℕ) : zz k ≠ -(1/2) := fun h => by
  have := zz_pos k; linarith

lemma ν4_singleton (k : ℕ) : ν4 {zz k} = pp k := by
  rw [ν4, Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single k]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
  · intro i hi
    have : zz i ≠ zz k := fun h => hi (zz_inj h)
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), this]

lemma P_snd (S : Set ℝ) (hS : MeasurableSet S) :
    Build.P ν4 (Prod.snd ⁻¹' S) = Build.markLaw ν4 S := by
  have : IsProbabilityMeasure (Build.markLaw ν4) := Build.markLaw_prob ν4
  have ms : MeasurePreserving Prod.snd (Build.P ν4) (Build.markLaw ν4) := measurePreserving_snd
  exact ms.measure_preimage hS.nullMeasurableSet

lemma markLaw_up {S : Set ℝ} (hS : MeasurableSet S) (h : -(1/2) ∉ S) :
    Build.markLaw ν4 S = 2⁻¹ * ν4 S := by
  unfold Build.markLaw
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply' _ hS,
    indicator_of_notMem h]
  simp

lemma P_Eq (j : ℕ) (hj : 1 ≤ j) : (Build.P ν4).real (Eq_ j) = (1/2) * (1/2)^(4^j) := by
  have h : -(1/2) ∉ ({zz j} : Set ℝ) := fun h => zz_neg j (mem_singleton_iff.1 h).symm
  have e : Build.P ν4 (Eq_ j) = 2⁻¹ * qq (j-1) := by
    rw [Eq_, P_snd _ (measurableSet_singleton _), markLaw_up (measurableSet_singleton _) h,
      ν4_singleton]
    obtain ⟨i, rfl⟩ : ∃ i, j = i+1 := ⟨j-1, by omega⟩
    rfl
  rw [measureReal_def, e, qq, show j-1+1 = j by omega]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow]

lemma P_Gt (j : ℕ) : Build.P ν4 (Gt_ j) ≤ (2⁻¹ : ℝ≥0∞)^(4^(j+1)) := by
  have m : MeasurableSet (⋃ i, ({zz (i+j+1)} : Set ℝ)) :=
    MeasurableSet.iUnion fun _ => measurableSet_singleton _
  have h : -(1/2) ∉ (⋃ i, ({zz (i+j+1)} : Set ℝ)) := by
    rw [mem_iUnion]
    rintro ⟨i, hi⟩
    exact zz_neg _ (mem_singleton_iff.1 hi).symm
  rw [Gt_, P_snd _ m, markLaw_up m h]
  have s : ∑' i, qq (i+j) ≤ 2 * (2⁻¹ : ℝ≥0∞)^(4^(j+1)) := by
    have t : ∀ i, qq (i+j) ≤ (2⁻¹ : ℝ≥0∞)^(4^(j+1)) * 2⁻¹ ^ i := by
      intro i
      rw [qq, ← pow_add]
      refine pow_le_pow_right_of_le_one' (by simp) ?_
      have h1 := four_pow_ge i
      have h2 : 1 ≤ 4^(j+1) := Nat.one_le_pow _ _ (by norm_num)
      rw [show i+j+1 = (j+1)+i by omega, pow_add 4 (j+1) i]
      have h3 := Nat.mul_le_mul_left (4^(j+1)) h1
      nlinarith
    refine (ENNReal.tsum_le_tsum t).trans (le_of_eq ?_)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
      mul_comm]
  have u : ν4 (⋃ i, ({zz (i+j+1)} : Set ℝ)) ≤ ∑' i, qq (i+j) := by
    refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun i => ?_)
    rw [ν4_singleton]
    exact le_rfl
  refine (mul_le_mul_right (u.trans s) _).trans (le_of_eq ?_)
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- what holds in every late block, almost surely -/
def Blocks (ω : Build.Path) (j : ℕ) : Prop :=
  (j:ℝ)^2/8 ≤ (((Iin j).filter fun i => (ω i).2 = zz j).card : ℝ) ∧
  (((Jout j).filter fun i => (ω i).2 = zz j).card : ℝ) ≤ 2 * (j:ℝ)^2 ∧
  ∀ i ∈ Jout j, ∀ m, j < m → (ω i).2 ≠ zz m

lemma ae_blocks : ∀ᵐ ω ∂Build.μ0 ν4, ∀ᶠ j in atTop, Blocks ω j := by
  classical
  have geo : ∀ b : ℝ, 0 < b → ∑' j : ℕ, ENNReal.ofReal (Real.exp (-(b * j))) ≠ ∞ := by
    intro b hb
    have := Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 hb)
    refine (Summable.congr this fun n => ?_).tsum_ofReal_ne_top
    congr 1; ring
  -- a Borel-Cantelli lemma with exponential bounds from some index on
  have bc : ∀ (E : ℕ → Set Build.Path) (b : ℝ), 0 < b →
      (∀ j, 2 ≤ j → Build.μ0 ν4 (E j) ≤ ENNReal.ofReal (Real.exp (-(b * j)))) →
      ∀ᵐ ω ∂Build.μ0 ν4, ∀ᶠ j in atTop, ω ∉ E j := by
    intro E b hb h
    have h2 : ∑' j, Build.μ0 ν4 (E (j+2)) ≠ ∞ := by
      refine ne_top_of_le_ne_top (geo b hb) (ENNReal.tsum_le_tsum fun j =>
        (h (j+2) (by omega)).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
      push_cast
      nlinarith
    filter_upwards [ae_eventually_notMem h2] with ω hω
    obtain ⟨n, hn⟩ := eventually_atTop.1 hω
    refine eventually_atTop.2 ⟨n+2, fun j hj => ?_⟩
    have := hn (j-2) (by omega)
    rwa [show j-2+2 = j by omega] at this
  have mEq : ∀ j, MeasurableSet (Eq_ j) := fun j =>
    measurable_snd (measurableSet_singleton _)
  have meanI : ∀ j : ℕ, 2 ≤ j → (j:ℝ)^2 * (2/5) ≤ (Iin j).card * (Build.P ν4).real (Eq_ j) := by
    intro j hj
    have h1 : (8 * NN j : ℝ) ≤ 10 * (Iin j).card := by exact_mod_cast card_Iin j hj
    have h2 : (NN j : ℝ) * (1/2)^(4^j) = (j:ℝ)^2 := by
      unfold NN
      push_cast
      rw [mul_assoc, ← mul_pow]; norm_num
    rw [P_Eq j (by omega)]
    have := mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ (1/2)^(4^j) by positivity)
    nlinarith
  have meanJ : ∀ j : ℕ, 2 ≤ j → (Jout j).card * (Build.P ν4).real (Eq_ j) ≤ (j:ℝ)^2 * (3/5) := by
    intro j hj
    have h1 : (10 * (Jout j).card : ℝ) ≤ 12 * NN j := by exact_mod_cast card_Jout j hj
    have h2 : (NN j : ℝ) * (1/2)^(4^j) = (j:ℝ)^2 := by
      unfold NN
      push_cast
      rw [mul_assoc, ← mul_pow]; norm_num
    rw [P_Eq j (by omega)]
    have := mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ (1/2)^(4^j) by positivity)
    nlinarith
  have sq : ∀ j : ℕ, 2 ≤ j → (j:ℝ) ≤ (j:ℝ)^2 := fun j hj =>
    le_self_pow₀ (by exact_mod_cast (show 1 ≤ j by omega)) two_ne_zero
  have B1 := bc (fun j => {ω | (-1:ℝ) * ((j:ℝ)^2/8)
      ≤ (-1) * (((Iin j).filter fun i => ω i ∈ Eq_ j).card : ℝ)}) (1/10) (by norm_num)
    (fun j hj => by
      refine (chernoff ν4 (Iin j) (mEq j) (-1) _).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      have e : Real.exp (-1) - 1 ≤ -(3/5) := by
        have := Real.exp_neg_one_lt_d9
        linarith
      have p : 0 ≤ ((Iin j).card : ℝ) * (Build.P ν4).real (Eq_ j) :=
        mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
      have := mul_le_mul_of_nonneg_left e p
      have := meanI j hj
      have := sq j hj
      rw [← mul_assoc]
      nlinarith)
  have B2 := bc (fun j => {ω | (1:ℝ) * (2 * (j:ℝ)^2)
      ≤ 1 * (((Jout j).filter fun i => ω i ∈ Eq_ j).card : ℝ)}) (1/2) (by norm_num)
    (fun j hj => by
      refine (chernoff ν4 (Jout j) (mEq j) 1 _).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      have e : Real.exp 1 - 1 ≤ 9/5 := by
        have := Real.exp_one_lt_d9
        linarith
      have e0 : 0 ≤ Real.exp 1 - 1 := by
        have := Real.one_le_exp (show (0:ℝ) ≤ 1 by norm_num); linarith
      have p : 0 ≤ ((Jout j).card : ℝ) * (Build.P ν4).real (Eq_ j) :=
        mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
      have := mul_le_mul_of_nonneg_left e p
      have := meanJ j hj
      have := sq j hj
      rw [← mul_assoc]
      nlinarith)
  -- no larger mark in the block
  have B3 : ∀ᵐ ω ∂Build.μ0 ν4, ∀ᶠ j in atTop,
      ω ∉ {ω : Build.Path | ∃ i ∈ Jout j, ω i ∈ Gt_ j} := by
    refine bc _ 1 one_pos fun j hj => ?_
    have mG : MeasurableSet (Gt_ j) :=
      measurable_snd (MeasurableSet.iUnion fun _ => measurableSet_singleton _)
    have u : {ω : Build.Path | ∃ i ∈ Jout j, ω i ∈ Gt_ j}
        = ⋃ i ∈ Jout j, (fun ω : Build.Path => ω i) ⁻¹' Gt_ j := by
      ext ω; simp
    have one : ∀ i : ℕ, Build.μ0 ν4 ((fun ω : Build.Path => ω i) ⁻¹' Gt_ j)
        = Build.P ν4 (Gt_ j) := fun i => by
      have mp : MeasurePreserving (fun ω : Build.Path => ω i) (Build.μ0 ν4) (Build.P ν4) :=
        measurePreserving_eval_infinitePi (fun _ : ℕ => Build.P ν4) i
      exact mp.measure_preimage mG.nullMeasurableSet
    rw [u]
    refine (measure_biUnion_finset_le _ _).trans ?_
    simp only [one, Finset.sum_const, nsmul_eq_mul]
    have card : (Jout j).card ≤ 2 * NN j := by
      have := card_Jout j hj; omega
    have key : 2 * NN j * 2^j * 4^j ≤ 2^(4^(j+1)) := by
      have h1 : j + 1 ≤ 4^j := four_pow_ge j
      have h2 : j^2 ≤ 2^(2*j) := by
        rw [mul_comm, pow_mul]
        exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 2
      have h3 : 1 + 2*j + 4^j + j + 2*j ≤ 4^(j+1) := by
        have : 2*j ≤ 4^j := by
          rcases j with _ | j
          · simp
          · have := four_pow_ge j
            rw [pow_succ]; omega
        rw [pow_succ]; omega
      have e4 : 4^j = 2^(2*j) := by rw [pow_mul]; norm_num
      calc 2 * NN j * 2^j * 4^j = 2^1 * (j^2 * 2^(4^j)) * 2^j * 2^(2*j) := by
            rw [NN, pow_one, ← e4]
        _ ≤ 2^1 * (2^(2*j) * 2^(4^j)) * 2^j * 2^(2*j) := by gcongr
        _ = 2^(1 + 2*j + 4^j + j + 2*j) := by simp only [pow_add]; ring
        _ ≤ 2^(4^(j+1)) := Nat.pow_le_pow_right (by norm_num) h3
    have c2 : (Jout j).card * 4^j ≤ 2^(4^(j+1)) := by
      refine le_trans (Nat.mul_le_mul_right _ card) (le_trans ?_ key)
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))
    have r : ((Jout j).card : ℝ) * (1/2)^(4^(j+1)) ≤ Real.exp (-(1 * j)) := by
      have c3 : ((Jout j).card : ℝ) * 4^j ≤ 2^(4^(j+1)) := by exact_mod_cast c2
      have h4 : ((Jout j).card : ℝ) * (1/2)^(4^(j+1)) ≤ (1/4)^j := by
        rw [one_div_pow, one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity)
          (by positivity), one_mul]
        exact c3
      have h5 : (1/4:ℝ) ≤ Real.exp (-1) := by
        have := Real.exp_neg_one_gt_d9; linarith
      refine h4.trans ((pow_le_pow_left₀ (by norm_num) h5 j).trans (le_of_eq ?_))
      rw [← Real.exp_nat_mul]; congr 1; ring
    refine (mul_le_mul_right (P_Gt j) _).trans ?_
    have e : ((Jout j).card : ℝ≥0∞) * 2⁻¹ ^ (4^(j+1))
        = ENNReal.ofReal (((Jout j).card : ℝ) * (1/2)^(4^(j+1))) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat]
    rw [e]
    exact ENNReal.ofReal_le_ofReal r
  filter_upwards [B1, B2, B3] with ω h1 h2 h3
  filter_upwards [h1, h2, h3] with j a b c
  have f : ∀ I : Finset ℕ, (I.filter fun i => ω i ∈ Eq_ j) = I.filter fun i => (ω i).2 = zz j :=
    fun I => Finset.filter_congr fun i _ => Iff.rfl
  refine ⟨?_, ?_, fun i hi m hm he => c ⟨i, hi, ?_⟩⟩
  · simp only [mem_setOf_eq, f, not_le] at a; linarith
  · simp only [mem_setOf_eq, f, not_le] at b; linarith
  · refine mem_iUnion.2 ⟨m-j-1, ?_⟩
    rw [show m-j-1+j+1 = m by omega]
    exact he

/-! ## The path by path estimate -/

/-- every up mark is some `z_m`, or the mark is `-1/2` -/
def Marks (ω : Build.Path) : Prop := ∀ i, (ω i).2 = -(1/2) ∨ ∃ m, (ω i).2 = zz m

lemma ae_marks : ∀ᵐ ω ∂Build.μ0 ν4, Marks ω := by
  refine ae_all_iff.2 fun i => ?_
  refine Build.ae_pair ν4 (fun a => a.2 = -(1/2) ∨ ∃ m, a.2 = zz m) ?_ |>.mono fun ω h => h i
  have : IsProbabilityMeasure (Build.markLaw ν4) := Build.markLaw_prob ν4
  have h : ∀ᵐ y ∂Build.markLaw ν4, y = -(1/2) ∨ ∃ m, y = zz m := by
    unfold Build.markLaw
    refine ae_add_measure_iff.2 ⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩
    · rw [ae_dirac_eq]; exact Or.inl rfl
    · exact ae_ν4.mono fun z hz => Or.inr hz
  exact Measure.quasiMeasurePreserving_snd.ae h

lemma big (k : ℕ) (hk : 2 ≤ k) : 200 * (2:ℝ)^(4^k) ≤ zz k := by
  have x : (65536:ℝ) ≤ AA k := by
    have : 16 ≤ 4^k := by
      calc 16 = 4^2 := rfl
        _ ≤ 4^k := Nat.pow_le_pow_right (by norm_num) hk
    calc (65536:ℝ) = 2^16 := by norm_num
      _ ≤ AA k := pow_le_pow_right₀ (by norm_num) this
  have e := Real.quadratic_le_exp_of_nonneg (show 0 ≤ AA k by linarith)
  unfold zz
  rw [if_neg (by omega)]
  show 200 * AA k ≤ _
  nlinarith

/-- `z_{j-1} 2^(4^j) ≤ z_j` -/
lemma zz_step (j : ℕ) (hj : 2 ≤ j) : zz (j-1) * (2:ℝ)^(4^j) ≤ zz j := by
  have x : 16 ≤ AA (j-1) := AA_ge _ (by omega)
  have q : AA j = AA (j-1) ^ 4 := by
    unfold AA; rw [← pow_mul, ← pow_succ, show j-1+1 = j by omega]
  have z1 : zz (j-1) = Real.exp (AA (j-1)) - 1 := if_neg (by omega)
  have z2 : zz j = Real.exp (AA j) - 1 := if_neg (by omega)
  have main : Real.exp (AA (j-1)) * AA j + 1 ≤ Real.exp (AA j) := by
    have h1 : AA j ≤ Real.exp (4 * AA (j-1)) := by
      have : AA (j-1) ≤ Real.exp (AA (j-1)) := by
        have := Real.add_one_le_exp (AA (j-1)); linarith
      refine q.le.trans ((pow_le_pow_left₀ (by linarith) this 4).trans (le_of_eq ?_))
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : 5 * AA (j-1) + 1 ≤ AA j := by
      have a : 16 ≤ AA (j-1)^2 := by nlinarith
      have b : 16 * AA (j-1) ≤ AA (j-1)^2 * AA (j-1)^2 :=
        mul_le_mul a (by nlinarith) (by linarith) (by positivity)
      rw [q]; nlinarith
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (AA (j-1))).le
    rw [← Real.exp_add, show AA (j-1) + 4 * AA (j-1) = 5 * AA (j-1) by ring] at h3
    have h4 := Real.exp_le_exp.2 h2
    rw [Real.exp_add] at h4
    have p : 1 ≤ Real.exp (5 * AA (j-1)) := Real.one_le_exp (by linarith)
    have e2 : (2:ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1:ℝ); linarith
    have := mul_le_mul_of_nonneg_left e2 (le_trans zero_le_one p)
    linarith
  have t : (1:ℝ) ≤ AA j := by
    have := AA_ge j (by omega); linarith
  have e : (2:ℝ)^(4^j) = AA j := rfl
  rw [z1, z2, e]
  nlinarith

/-- sum over late blocks -/
lemma block_sum {f b : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (blk : ℕ → ℕ) (J : ℕ → Finset ℕ)
    {i0 k : ℕ} (hb : ∀ j, k ≤ j → ∑ i ∈ (J j).filter (fun i => blk i = j), f i ≤ b j)
    (hbs : Summable fun m => b (m+k)) (h1 : ∀ i, i0 ≤ i → k ≤ blk i ∧ i ∈ J (blk i)) :
    Summable (fun i => f (i+i0)) ∧ ∑' i, f (i+i0) ≤ ∑' m, b (m+k) := by
  have b0 : ∀ m, 0 ≤ b (m+k) := fun m =>
    le_trans (Finset.sum_nonneg fun i _ => hf i) (hb _ (by omega))
  have key : ∀ s : Finset ℕ, ∑ i ∈ s, f (i+i0) ≤ ∑' m, b (m+k) := by
    intro s
    set t := s.image (· + i0) with ht
    have e : ∑ i ∈ s, f (i+i0) = ∑ i ∈ t, f i := by
      rw [ht, Finset.sum_image]
      exact fun a _ c _ h => by simpa using h
    set u := t.image (fun i => blk i - k) with hu
    have mem : ∀ i ∈ t, i0 ≤ i := by
      intro i hi
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hi
      omega
    rw [e, ← Finset.sum_fiberwise_of_maps_to (g := fun i => blk i - k) (t := u)
      (fun i hi => Finset.mem_image_of_mem _ hi)]
    refine le_trans (Finset.sum_le_sum fun m _ => ?_) (hbs.sum_le_tsum u fun m _ => b0 m)
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_)
      (fun i _ _ => hf i)) (hb (m+k) (by omega))
    rw [Finset.mem_filter] at hi ⊢
    have h := h1 i (mem i hi.1)
    have e : blk i = m+k := by have := hi.2; omega
    exact ⟨e ▸ h.2, e⟩
  have s : Summable fun i => f (i+i0) :=
    summable_of_sum_le (fun i => hf _) key
  exact ⟨s, s.tsum_le_of_sum_le key⟩

lemma half_tail (k : ℕ) (c : ℝ) :
    Summable (fun m => c * (1/2:ℝ)^(m+k)) ∧ ∑' m, c * (1/2:ℝ)^(m+k) = c * (2 * (1/2)^k) := by
  have s := summable_geometric_two
  have e : ∀ m, c * (1/2:ℝ)^(m+k) = c * (1/2)^k * (1/2)^m := fun m => by
    rw [pow_add]; ring
  simp only [e]
  refine ⟨s.mul_left _, ?_⟩
  rw [tsum_mul_left, tsum_geometric_two]; ring

/-- **The estimate of the blocks.** On a typical path the caps are summable and the gains of the
late jumps are positive, so the capped recursion is positive there. -/
lemma path (ω : Build.Path) (hg : Build.Good ω) (hm : Marks ω)
    (hS : Tendsto (fun n : ℕ => Build.S ω n / n) atTop (𝓝 1))
    (hb : ∀ᶠ j in atTop, Blocks ω j) :
    let a := fun i => w4 (Real.exp (-Build.S ω i))
    Summable a ∧ Summable (fun i => a i * max (Build.ys ω i) 0) ∧
      ∃ n0, ∀ n, n0 ≤ n → 0 < Cap.c 1 a (Build.ys ω) n := by
  intro a
  have ea : ∀ i, a i = hh (K (Build.S ω i)) := fun i => w4_exp _
  have a0 : ∀ i, 0 ≤ a i := fun i => cp4.w0 _
  have y0 : ∀ i, -(1/2) ≤ (ω i).2 := fun i => by
    rcases hg.2.1 i with h | h
    · exact h.ge
    · exact le_trans (by norm_num) h
  -- `S_n` is close to `n`
  have close : ∀ᶠ n : ℕ in atTop, 99 * (n:ℝ) ≤ 100 * Build.S ω n ∧ 100 * Build.S ω n ≤ 101 * n := by
    filter_upwards [hS.eventually_const_lt (show (99/100:ℝ) < 1 by norm_num),
      hS.eventually_lt_const (show (1:ℝ) < 101/100 by norm_num), eventually_gt_atTop 0]
      with n h1 h2 hn
    have npos : (0:ℝ) < n := Nat.cast_pos.2 hn
    rw [lt_div_iff₀ npos] at h1
    rw [div_lt_iff₀ npos] at h2
    exact ⟨by linarith, by linarith⟩
  obtain ⟨n1, hn1⟩ := eventually_atTop.1 close
  obtain ⟨j1, hj1⟩ := eventually_atTop.1 hb
  set k0 := j1 + 2 with hk0
  -- from some index on all jumps are in blocks `≥ k0`
  obtain ⟨n2, hn2⟩ := eventually_atTop.1 (hg.2.2.eventually_ge_atTop (BB k0 : ℝ))
  set i0 := max n1 n2 with hi0
  have inblock : ∀ i, i0 ≤ i → k0+1 ≤ K (Build.S ω i) ∧ i ∈ Jout (K (Build.S ω i)) := by
    intro i hi
    have h1 := K_ge (hn2 i (le_trans (le_max_right _ _) hi))
    obtain ⟨j, hj⟩ : ∃ j, K (Build.S ω i) = j+1 := ⟨K (Build.S ω i) - 1, by omega⟩
    have h2 := K_eq hj
    have h3 := hn1 i (le_trans (le_max_left _ _) hi)
    refine ⟨h1, ?_⟩
    rw [hj, Jout, Finset.mem_Ico, show j+1-1 = j by omega]
    have c1 : ((99 * i : ℕ) : ℝ) < ((100 * BB (j+1) : ℕ) : ℝ) := by
      push_cast; linarith [h3.1, h2.2]
    have c2 : ((100 * BB j : ℕ) : ℝ) ≤ ((101 * i : ℕ) : ℝ) := by
      push_cast; linarith [h3.2, h2.1]
    have c1' : 99 * i < 100 * BB (j+1) := by exact_mod_cast c1
    have c2' : 100 * BB j ≤ 101 * i := by exact_mod_cast c2
    omega
  have ofinner : ∀ j, k0 ≤ j+1 → ∀ i ∈ Iin (j+1), n1 ≤ i → K (Build.S ω i) = j+1 := by
    intro j _ i hi hn
    rw [Iin, Finset.mem_Ico, show j+1-1 = j by omega] at hi
    have h3 := hn1 i hn
    have c1 : ((110 * BB j : ℕ) : ℝ) ≤ ((100 * i : ℕ) : ℝ) := by
      exact_mod_cast (show 110 * BB j ≤ 100 * i by omega)
    have c2 : ((101 * i : ℕ) : ℝ) < ((100 * BB (j+1) : ℕ) : ℝ) := by
      exact_mod_cast (show 101 * i < 100 * BB (j+1) by omega)
    push_cast at c1 c2
    exact K_of (by linarith [h3.1]) (by linarith [h3.2])
  -- the block sums of the caps
  have card_le : ∀ j, k0 ≤ j → (Jout j).card ≤ 2 * NN j := fun j hj => by
    have := card_Jout j (by omega); omega
  have capsum : ∀ j, k0 ≤ j → ∑ i ∈ (Jout j).filter (fun i => K (Build.S ω i) = j), a i
      ≤ (1/100) * (1/2)^j := by
    intro j hj
    have j2 : 2 ≤ j := by omega
    have jpos : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have z0 := zz_pos j
    calc ∑ i ∈ (Jout j).filter (fun i => K (Build.S ω i) = j), a i
        = ∑ i ∈ (Jout j).filter (fun i => K (Build.S ω i) = j), hh j :=
          Finset.sum_congr rfl fun i hi => by rw [ea, (Finset.mem_filter.1 hi).2]
      _ ≤ (2 * NN j : ℕ) * hh j := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_filter_le _ _).trans (card_le j hj)) (hh_pos _).le
      _ ≤ (1/100) * (1/2)^j := by
          rw [hh_of (by omega), NN]
          push_cast
          have e : 2 * ((j:ℝ)^2 * 2^(4^j)) * ((1/2)^j / ((j:ℝ)^2 * zz j))
              = (2 * 2^(4^j) / zz j) * (1/2)^j := by
            field_simp
          rw [e]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_iff₀ z0]
          linarith [big j j2]
  have capS := block_sum a0 (fun i => K (Build.S ω i)) Jout
    (b := fun j => (1/100) * (1/2)^j) (i0 := i0) (k := k0) capsum (half_tail _ _).1
    (fun i hi => ⟨by have := (inblock i hi).1; omega, (inblock i hi).2⟩)
  have sa : Summable a := (summable_nat_add_iff i0).1 capS.1
  -- the up jumps are summable
  set f : ℕ → ℝ := fun i => a i * max (ω i).2 0 with hf
  have f0 : ∀ i, 0 ≤ f i := fun i => mul_nonneg (a0 _) (le_max_right _ _)
  have upsum : ∀ j, k0 ≤ j → ∑ i ∈ (Jout j).filter (fun i => K (Build.S ω i) = j), f i
      ≤ 5 * (1/2)^j := by
    intro j hj
    have j2 : 2 ≤ j := by omega
    have jpos : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have z0 := zz_pos j
    have z1 := zz_pos (j-1)
    have blk := hj1 j (by omega)
    set F := (Jout j).filter (fun i => K (Build.S ω i) = j) with hF
    have each : ∀ i ∈ F, f i ≤ hh j * ((if (ω i).2 = zz j then zz j else 0) + zz (j-1)) := by
      intro i hi
      rw [hF, Finset.mem_filter] at hi
      simp only [hf]
      rw [ea, hi.2]
      refine mul_le_mul_of_nonneg_left ?_ (hh_pos _).le
      refine max_le ?_ (by split_ifs <;> linarith)
      rcases hm i with h | ⟨m, h⟩
      · rw [h]; split_ifs <;> linarith
      split_ifs with he
      · rw [he]; linarith
      have : m ≤ j-1 := by
        by_contra c
        rcases Nat.lt_or_ge j m with x | x
        · exact blk.2.2 i hi.1 m x h
        · have : m = j := by omega
          exact he (this ▸ h)
      rw [h, zero_add]; exact zz_mono this
    have cnt : ((F.filter fun i => (ω i).2 = zz j).card : ℝ) ≤ 2 * (j:ℝ)^2 := by
      have sub : F.filter (fun i => (ω i).2 = zz j) ⊆ (Jout j).filter fun i => (ω i).2 = zz j :=
        Finset.filter_subset_filter _ (Finset.filter_subset _ _)
      have h : ((F.filter fun i => (ω i).2 = zz j).card : ℝ)
          ≤ (((Jout j).filter fun i => (ω i).2 = zz j).card : ℝ) := by
        exact_mod_cast Finset.card_le_card sub
      exact h.trans blk.2.1
    have Fc : (F.card : ℝ) ≤ 2 * ((j:ℝ)^2 * 2^(4^j)) := by
      have : F.card ≤ 2 * NN j := (Finset.card_filter_le _ _).trans (card_le j hj)
      have h : (F.card : ℝ) ≤ ((2 * NN j : ℕ) : ℝ) := by exact_mod_cast this
      simpa [NN] using h
    refine (Finset.sum_le_sum each).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const,
      Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_right cnt z0.le
    have h2 := mul_le_mul_of_nonneg_right Fc z1.le
    have h3 := mul_le_mul_of_nonneg_left (zz_step j j2) (show (0:ℝ) ≤ 2 * (j:ℝ)^2 by positivity)
    refine (mul_le_mul_of_nonneg_left (b := _) (c := 4 * (j:ℝ)^2 * zz j) ?_ (hh_pos j).le).trans ?_
    · nlinarith
    rw [hh_of (by omega)]
    have e : (1/2)^j / ((j:ℝ)^2 * zz j) * (4 * (j:ℝ)^2 * zz j) = 4 * (1/2)^j := by
      field_simp
    rw [e]
    have : (0:ℝ) ≤ (1/2)^j := by positivity
    linarith
  have upS := block_sum f0 (fun i => K (Build.S ω i)) Jout
    (b := fun j => 5 * (1/2)^j) (i0 := i0) (k := k0) upsum (half_tail _ _).1
    (fun i hi => ⟨by have := (inblock i hi).1; omega, (inblock i hi).2⟩)
  have sf : Summable f := (summable_nat_add_iff i0).1 upS.1
  refine ⟨sa, sf, i0, fun n hn => ?_⟩
  -- the gains of the late jumps
  set d : ℕ → ℝ := fun i => a i * max (-(ω i).2) 0 with hd
  have d0 : ∀ i, 0 ≤ d i := fun i => mul_nonneg (a0 _) (le_max_right _ _)
  have dle : ∀ i, d i ≤ a i * (1/2) := fun i =>
    mul_le_mul_of_nonneg_left (max_le (by linarith [y0 i]) (by norm_num)) (a0 i)
  have sd : Summable d := Summable.of_nonneg_of_le d0 dle (sa.mul_right _)
  have say : Summable (fun i => a i * (ω i).2) := by
    refine (sf.sub sd).congr fun i => ?_
    simp only [hf, hd]
    rw [← mul_sub, max_zero_sub_max_neg_zero_eq_self]
  set G : ℕ → ℝ := fun n => ∑' i, a (i+n) * (ω (i+n)).2 with hG
  have Grec : ∀ n, G n = a n * (ω n).2 + G (n+1) := by
    intro n
    simp only [hG]
    have s : Summable fun i => a (i+n) * (ω (i+n)).2 := (summable_nat_add_iff n).2 say
    rw [s.tsum_eq_zero_add]
    simp only [zero_add, add_assoc, add_comm 1 n]
  -- after jump `n` the gains still to come backwards exceed the cap
  have main : ∀ n, i0 ≤ n → a n ≤ G (n+1) := by
    intro n hn
    obtain ⟨hk, -⟩ := inblock n hn
    set k := K (Build.S ω n) with hkd
    have k2 : 2 ≤ k := by omega
    have s1 : Summable fun i => f (i+(n+1)) := (summable_nat_add_iff (n+1)).2 sf
    have s2 : Summable fun i => d (i+(n+1)) := (summable_nat_add_iff (n+1)).2 sd
    have Gsplit : G (n+1) = (∑' i, f (i+(n+1))) - ∑' i, d (i+(n+1)) := by
      rw [hG, ← s1.tsum_sub s2]
      refine tsum_congr fun i => ?_
      simp only [hf, hd]
      rw [← mul_sub, max_zero_sub_max_neg_zero_eq_self]
    -- the losses
    have loss : ∑' i, d (i+(n+1)) ≤ (1/100) * (1/2)^k := by
      have h := block_sum d0 (fun i => K (Build.S ω i)) Jout
        (b := fun j => (1/200) * (1/2)^j) (i0 := n+1) (k := k)
        (fun j hj => by
          refine (Finset.sum_le_sum fun i _ => dle i).trans ?_
          rw [← Finset.sum_mul]
          have := capsum j (by omega)
          linarith)
        (half_tail _ _).1
        (fun i hi => ⟨K_mono ((Build.S_mono hg).monotone (by omega)),
          (inblock i (by omega)).2⟩)
      refine h.2.trans (le_of_eq ?_)
      rw [(half_tail k (1/200)).2]; ring
    -- the gain from block `k+1`
    have blk := hj1 (k+1) (by omega)
    set F := (Iin (k+1)).filter fun i => (ω i).2 = zz (k+1) with hF
    have Fmem : ∀ i ∈ F, n+1 ≤ i ∧ a i = hh (k+1) ∧ (ω i).2 = zz (k+1) := by
      intro i hi
      rw [hF, Finset.mem_filter] at hi
      have e1 : n1 ≤ i := by
        have h := hi.1
        rw [Iin, Finset.mem_Ico, show k+1-1 = k by omega] at h
        have := le_BB k
        -- index `i` lies beyond `n`
        have h3 := hn1 n (le_trans (le_max_left _ _) hn)
        have h4 : Build.S ω n < BB k := by rw [hkd]; exact Nat.find_spec (exBB _)
        have c : ((99 * n : ℕ) : ℝ) < ((100 * BB k : ℕ) : ℝ) := by
          push_cast; linarith [h3.1]
        have c' : 99 * n < 100 * BB k := by exact_mod_cast c
        have : n1 ≤ n := le_trans (le_max_left _ _) hn
        omega
      have e2 := ofinner k (by omega) i hi.1 e1
      refine ⟨?_, by rw [ea, e2], hi.2⟩
      by_contra c
      have := K_mono ((Build.S_mono hg).monotone (show i ≤ n by omega))
      rw [e2, ← hkd] at this
      omega
    have gain : (1/8) * (1/2)^(k+1) ≤ ∑' i, f (i+(n+1)) := by
      have inj : InjOn (fun i => i - (n+1)) F := fun x hx z hz h => by
        have := (Fmem x hx).1
        have := (Fmem z hz).1
        simp only at h
        omega
      have le := s1.sum_le_tsum (F.image fun i => i - (n+1)) fun i _ => f0 _
      rw [Finset.sum_image inj] at le
      refine le_trans ?_ le
      have each : ∀ i ∈ F, f (i - (n+1) + (n+1)) = hh (k+1) * zz (k+1) := by
        intro i hi
        obtain ⟨h1, h2, h3⟩ := Fmem i hi
        rw [Nat.sub_add_cancel h1]
        simp only [hf]
        rw [h2, h3, max_eq_left (zz_pos _).le]
      rw [Finset.sum_congr rfl each, Finset.sum_const, nsmul_eq_mul]
      have z0 := zz_pos (k+1)
      have kpos : (0:ℝ) < ((k+1 : ℕ) : ℝ) := by positivity
      have e : hh (k+1) * zz (k+1) = (1/2)^(k+1) / ((k+1 : ℕ) : ℝ)^2 := by
        rw [hh_of (by omega)]
        field_simp
      rw [e]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right blk.1 (by positivity))
      field_simp
    have small : a n ≤ (1/100) * (1/2)^k := by
      rw [ea, ← hkd, hh_of (by omega)]
      have z0 := zz_pos k
      have kpos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      rw [div_le_iff₀ (by positivity)]
      have h1 : (100:ℝ) ≤ zz k := by
        have h2 : (1:ℝ) ≤ 2^(4^k) := one_le_pow₀ one_le_two
        linarith [big k k2]
      have h3 : (1:ℝ) ≤ (k:ℝ)^2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
      have h4 : (100:ℝ) ≤ (k:ℝ)^2 * zz k := by
        calc (100:ℝ) = 1 * 100 := by ring
          _ ≤ (k:ℝ)^2 * zz k := mul_le_mul h3 h1 (by norm_num) (by positivity)
      have h5 := mul_le_mul_of_nonneg_left h4 (show (0:ℝ) ≤ (1/2)^k by positivity)
      nlinarith
    rw [Gsplit]
    have e : (1/2:ℝ)^(k+1) = (1/2) * (1/2)^k := by rw [pow_succ]; ring
    have : (0:ℝ) ≤ (1/2)^k := by positivity
    rw [e] at gain
    linarith
  have Gpos : ∀ m, i0 ≤ m → 0 < G m := by
    intro m hm'
    have h1 := main m hm'
    have h2 := mul_le_mul_of_nonneg_left (y0 m) (a0 m)
    have h3 : 0 < a m := by rw [ea]; exact hh_pos _
    rw [Grec]; linarith
  have had : Cap.Adm 1 a (Build.ys ω) :=
    ⟨one_pos, le_rfl, a0, fun i j h => cp4.mono
      (Real.exp_le_exp.2 (neg_le_neg ((Build.S_mono hg).monotone h))), sa.tendsto_atTop_zero,
      y0, sf⟩
  refine lt_of_lt_of_le (Gpos n hn) (Cap.le_c had (L := G) (n0 := i0) (fun m _ => ?_)
    (fun m hm' => ?_) hn)
  · -- below the start values
    have s1 : Summable fun i => f (i+m) := (summable_nat_add_iff m).2 sf
    have h1 : G m ≤ Cap.tail a (Build.ys ω) m := by
      rw [Cap.tail_eq had]
      refine ((summable_nat_add_iff m).2 say).tsum_le_tsum (fun i => ?_) s1
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (a0 _)
    exact h1.trans (le_add_of_nonneg_right (div_nonneg (a0 _) zero_le_one))
  · have h1 := main m hm'
    refine le_of_eq ?_
    show G m = G (m+1) + min (a m) (1 * G (m+1)) * (ω m).2
    rw [one_mul, min_eq_left h1, Grec m, add_comm]

end Four

/-- **Theorem 4.** There is a law with `E log(1+Z) = ∞` for which, in the market with intensity
`dt/t`, there is instant arbitrage, while `rho` exists and is not integrable at 0. So the doubling
condition of theorem 1 cannot simply be dropped. -/
theorem theorem4 :
    ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν) (h0 : ∀ᵐ z ∂ν, 0 ≤ z),
      ∫⁻ z, ENNReal.ofReal (V z) ∂ν = ∞ ∧
      Build.Arbitrage (Build.market ν h0) ∧ RhoNotIntegrable (Build.market ν h0) := by
  refine ⟨Four.ν4, inferInstance, Four.ae_nonneg, Four.mean_log, ?_,
    rho_part _ Four.ae_nonneg Four.mean_up⟩
  refine Build.arbitrage _ Four.ae_nonneg Four.cp4 (Build.ae_Om _ Four.ae_nonneg
    (Q := fun ω =>
      Summable (fun i => Four.w4 (Real.exp (-Build.S ω i))) ∧
      Summable (fun i => Four.w4 (Real.exp (-Build.S ω i)) * max (Build.ys ω i) 0) ∧
      ∃ n0, ∀ n, n0 ≤ n →
        0 < Cap.c 1 (fun i => Four.w4 (Real.exp (-Build.S ω i))) (Build.ys ω) n) ?_
    |>.mono fun ω h => h)
  filter_upwards [Build.ae_good Four.ν4 Four.ae_nonneg, Four.ae_marks, Build.slln_S Four.ν4,
    Four.ae_blocks] with ω h1 h2 h3 h4
  exact Four.path ω h1 h2 h3 h4

end Entry200

#print axioms Entry200.instant_arbitrage_not_always
#print axioms Entry200.theorem2
#print axioms Entry200.theorem4
