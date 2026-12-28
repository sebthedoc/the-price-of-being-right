/-
Entry 200: Karatzas and Kardaras (2007), Remark 4.17 (arXiv 0803.1877, Remark 3.17):
with jumps, can instant arbitrage always be constructed?

Part A. Theorem 1 of the package (the explicit jump market allows none).
        Assumed: the compensation formula of the marked Poisson process (`Market.comp`).
Part B. Theorem 3 (bounded jump gains): NOT the theorem. Only checked steps of its proof,
        including a flaw in the paper's cut at 1 and the repair.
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
  /-- THE ASSUMED THEOREM: compensation formula for predictable integrands -/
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

lemma lam_meas (hν : Law ν) {f : (Ω × ℝ) × ℝ → ℝ≥0∞}
    (hf : Measurable[M.pred.prod inferInstance] f) : Measurable[M.pred] (M.lam f) := by
  have := hν.prob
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
  have hl := M.lam_meas hν hf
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
      (M.to_prod (M.lam_meas hν hfm)).lintegral_prod_right'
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
  have hlm := M.to_prod (M.lam_meas hν hfm)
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
lemma down_jumps (hν : Law ν) :
    ∀ᵐ ω ∂M.μ, ∀ r : ℝ, 0 < r → ∃ n ∈ M.J ω, M.T ω n < r ∧ M.Y ω n = -(1/2) := by
  classical
  have := M.prob
  have := hν.prob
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
      (M.to_prod (M.lam_meas hν hfm)).lintegral_prod_right'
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
theorem rho_not_integrable (hν : Law ν) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ ω ∂M.μ, ¬ ∃ P : ℝ → ℝ, (∃ p, Tendsto P (𝓝[>] 0) (𝓝 p)) ∧
      ∀ s t, 0 < s → s ≤ t → t ≤ 1 → ∀ S : Finset ℕ,
        (∀ n, n ∈ S ↔ n ∈ M.J ω ∧ M.T ω n ∈ Ioc s t) →
        P t - P s = ∑ n ∈ S, a * M.Y ω n := by
  classical
  filter_upwards [M.down_jumps hν] with ω hω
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

/-! ## Part B. Theorem 3: steps of the proof only, NOT the theorem

Stochastic integration, semimartingale characteristics and Freedman's inequality in
continuous time are not used or proved here. -/

namespace Thm3

/-- **The flaw.** The paper takes `H = h rho` while the integral of `p` over the interval so far
is below 1, and then says each interval on which the integral of `p` is infinite reaches 1.
False: `p = 1/(s-r)` after `r` and 0 elsewhere. On `(a,b]` with `a < r < b` the integral of `p`
is infinite, but the cut strategy collects nothing. -/
theorem cut_at_one_fails (a r b : ℝ) (har : a < r) (hrb : r < b) :
    let p : ℝ → ℝ≥0∞ := (Ioi r).indicator fun s => ENNReal.ofReal (s - r)⁻¹
    (∫⁻ s in Ioc a b, p s) = ∞ ∧
    (∫⁻ s in Ioc a b, {s | (∫⁻ u in Ioo a s, p u) < 1}.indicator p s) = 0 := by
  intro p
  have blow : ∀ s, r < s → (∫⁻ u in Ioo r s, p u) = ∞ := by
    intro s hs
    by_contra hc
    have h1 : (∫⁻ u in Ioo r s, ENNReal.ofReal (u - r)⁻¹) ≠ ∞ := by
      rwa [setLIntegral_congr_fun measurableSet_Ioo
        (fun u (hu : u ∈ Ioo r s) => indicator_of_mem (show u ∈ Ioi r from hu.1) _)] at hc
    have h2 : IntegrableOn (fun u : ℝ => (u - r)⁻¹) (Ioc r s) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
      rw [hasFiniteIntegral_iff_ofReal]
      · exact lt_top_iff_ne_top.2 h1
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact inv_nonneg.2 (by linarith [hu.1])
    have h3 : IntervalIntegrable (fun u : ℝ => (u - r)⁻¹) volume r s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).2 h2
    rw [intervalIntegrable_sub_inv_iff] at h3
    rcases h3 with h3 | h3
    · exact hs.ne h3
    · exact h3 left_mem_uIcc
  constructor
  · exact top_unique (blow b hrb ▸ lintegral_mono_set fun u hu =>
      ⟨har.trans hu.1, hu.2.le⟩)
  · refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun s => ?_)
    simp only [Pi.zero_apply, indicator_apply_eq_zero]
    intro hs
    refine indicator_of_notMem (fun (hrs : r < s) => ?_) _
    have : (∫⁻ u in Ioo r s, p u) ≤ ∫⁻ u in Ioo a s, p u :=
      lintegral_mono_set (Ioo_subset_Ioo_left har.le)
    rw [blow s hrs] at this
    exact absurd (lt_of_le_of_lt this hs) (not_lt.2 le_top)

/-- **The repair** (measure theoretic core): cut also at `p ≤ n`. With `n` large the bounded part
still has integral at least 1 with probability near 1, uniformly in the sense needed. `m ω` is
the clock `dG`, finite on bounded intervals; `E` the event where integrability fails at `τ`. -/
theorem choose_cut {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (m : ProbabilityTheory.Kernel Ω ℝ) [ProbabilityTheory.IsSFiniteKernel m]
    (p : Ω → ℝ → ℝ≥0∞) (hp : Measurable (Function.uncurry p))
    (hfin : ∀ ω s, p ω s ≠ ∞)
    (τ : Ω → ℝ) (hτ : Measurable τ) (E : Set Ω) (hE : MeasurableSet E)
    (hdiv : ∀ ω ∈ E, ∀ u > 0, ∫⁻ s in Ioc (τ ω) (τ ω + u), p ω s ∂(m ω) = ∞)
    (u : ℝ) (hu : 0 < u) (ε : ℝ≥0∞) (hε : ε ≠ 0) :
    ∃ v, 0 < v ∧ v < u ∧ ∃ n : ℕ,
      μ {ω | ω ∈ E ∧ (∫⁻ s in Ioc (τ ω + v) (τ ω + u),
        {s | p ω s ≤ n}.indicator (p ω) s ∂(m ω)) < 1} ≤ ε := by
  classical
  set v : ℕ → ℝ := fun k => u / (k + 2) with hv
  have vpos : ∀ k, 0 < v k := fun k => by positivity
  have vlt : ∀ k, v k < u := fun k => by
    rw [hv]; refine div_lt_self hu ?_
    have := Nat.cast_nonneg (α := ℝ) k; linarith
  have vanti : Antitone v := fun a b hab => by
    refine div_le_div_of_nonneg_left hu.le (by positivity) ?_
    have : (a:ℝ) ≤ b := by exact_mod_cast hab
    linarith
  set J : ℕ → Ω → ℝ≥0∞ := fun k ω => ∫⁻ s,
    (Ioc (τ ω + v k) (τ ω + u)).indicator ({s | p ω s ≤ k}.indicator (p ω)) s ∂(m ω) with hJ
  have Jm : ∀ k, Measurable (J k) := by
    intro k
    refine Measurable.lintegral_kernel_prod_right (κ := m)
      (f := fun ω s => (Ioc (τ ω + v k) (τ ω + u)).indicator
        ({s | p ω s ≤ k}.indicator (p ω)) s) ?_
    have e : (Function.uncurry fun ω s => (Ioc (τ ω + v k) (τ ω + u)).indicator
          ({s | p ω s ≤ k}.indicator (p ω)) s)
        = {q : Ω × ℝ | τ q.1 + v k < q.2 ∧ q.2 ≤ τ q.1 + u ∧ p q.1 q.2 ≤ k}.indicator
            (Function.uncurry p) := by
      funext ⟨ω, s⟩
      simp only [Function.uncurry, indicator_apply, mem_Ioc, mem_setOf_eq]
      by_cases h1 : τ ω + v k < s <;> by_cases h2 : s ≤ τ ω + u <;> simp [h1, h2]
    rw [e]
    refine hp.indicator ?_
    simp only [setOf_and]
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
    · exact measurableSet_lt ((hτ.comp measurable_fst).add_const _) measurable_snd
    · exact measurableSet_le measurable_snd ((hτ.comp measurable_fst).add_const _)
    · exact measurableSet_le hp measurable_const
  set B : ℕ → Set Ω := fun k => E ∩ {ω | J k ω < 1} with hB
  have Jmono : ∀ ω, Monotone fun k => (Ioc (τ ω + v k) (τ ω + u)).indicator
      ({s | p ω s ≤ k}.indicator (p ω)) := by
    intro ω a b hab s
    have h1 : Ioc (τ ω + v a) (τ ω + u) ⊆ Ioc (τ ω + v b) (τ ω + u) :=
      Ioc_subset_Ioc_left (add_le_add le_rfl (vanti hab))
    have h2 : {s | p ω s ≤ a} ⊆ {s | p ω s ≤ b} := fun t (ht : p ω t ≤ a) =>
      show p ω t ≤ b from le_trans ht (Nat.cast_le.2 hab)
    refine le_trans (indicator_le_indicator_of_subset h1 (fun _ => zero_le) s) ?_
    exact indicator_le_indicator (indicator_le_indicator_of_subset h2 (fun _ => zero_le) s)
  have Banti : Antitone B := by
    intro a b hab ω hω
    exact ⟨hω.1, lt_of_le_of_lt (lintegral_mono fun s => Jmono ω hab s) hω.2⟩
  have Bempty : ⋂ k, B k = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun ω hω => ?_
    have hωE : ω ∈ E := (mem_iInter.1 hω 0).1
    have hsup : ∀ s, ⨆ k, (Ioc (τ ω + v k) (τ ω + u)).indicator
        ({s | p ω s ≤ k}.indicator (p ω)) s = (Ioc (τ ω) (τ ω + u)).indicator (p ω) s := by
      intro s
      refine le_antisymm (iSup_le fun k => ?_) ?_
      · have h1 : Ioc (τ ω + v k) (τ ω + u) ⊆ Ioc (τ ω) (τ ω + u) :=
          Ioc_subset_Ioc_left (by linarith [vpos k])
        refine le_trans (indicator_le_indicator (indicator_le_self' (fun _ _ => zero_le) s)) ?_
        exact indicator_le_indicator_of_subset h1 (fun _ => zero_le) s
      by_cases hs : s ∈ Ioc (τ ω) (τ ω + u)
      swap
      · rw [indicator_of_notMem hs]; exact zero_le
      obtain ⟨k1, hk1⟩ := exists_nat_gt (u / (s - τ ω))
      obtain ⟨k2, hk2⟩ := ENNReal.exists_nat_gt (hfin ω s)
      refine le_iSup_of_le (max k1 k2) ?_
      have hpos : 0 < s - τ ω := by linarith [hs.1]
      have h1 : v (max k1 k2) < s - τ ω := by
        have h3 : u / (s - τ ω) < (max k1 k2 : ℕ) + 2 := by
          have : (k1:ℝ) ≤ (max k1 k2 : ℕ) := by exact_mod_cast le_max_left _ _
          linarith
        rw [div_lt_iff₀ hpos] at h3
        rw [hv]; simp only
        rw [div_lt_iff₀ (by positivity)]; linarith
      have h2 : p ω s ≤ (max k1 k2 : ℕ) :=
        le_trans hk2.le (Nat.cast_le.2 (le_max_right _ _))
      rw [indicator_of_mem hs,
        indicator_of_mem (show s ∈ Ioc (τ ω + v (max k1 k2)) (τ ω + u) from
          ⟨by linarith, hs.2⟩),
        indicator_of_mem (show s ∈ {s | p ω s ≤ (max k1 k2 : ℕ)} from h2)]
    have hpm : Measurable (p ω) := hp.comp measurable_prodMk_left
    have e : ⨆ k, J k ω = ∞ := by
      have h1 := lintegral_iSup (μ := m ω) (f := fun k => (Ioc (τ ω + v k) (τ ω + u)).indicator
        ({s | p ω s ≤ k}.indicator (p ω)))
        (fun k => (hpm.indicator (measurableSet_le hpm measurable_const)).indicator
          measurableSet_Ioc) (Jmono ω)
      simp only [hsup] at h1
      rw [lintegral_indicator measurableSet_Ioc, hdiv ω hωE u hu] at h1
      exact h1.symm
    have h2 : ⨆ k, J k ω ≤ 1 := iSup_le fun k => (mem_iInter.1 hω k).2.le
    rw [e] at h2
    exact absurd h2 (not_le.2 ENNReal.one_lt_top)
  have hlim : Tendsto (μ ∘ B) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := μ)
      (fun k => (hE.inter (measurableSet_lt (Jm k) measurable_const)).nullMeasurableSet)
      Banti ⟨0, measure_ne_top _ _⟩
    rwa [Bempty, measure_empty] at this
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hε))).exists
  refine ⟨v k, vpos k, vlt k, k, le_trans (le_of_eq ?_) (le_of_lt hk)⟩
  change μ _ = μ (B k)
  congr 1; ext ω
  simp only [hB, hJ, mem_setOf_eq, mem_inter_iff, lintegral_indicator measurableSet_Ioc]

/-- numéraire inequality gives `σ² + ∫y² ≤ (1+K) p` (pointwise, `ν` the jump measure) -/
theorem bracket_bound (lam : Measure ℝ) (y : ℝ → ℝ) (K σ2 p : ℝ) (hK : 0 ≤ K) (hσ : 0 ≤ σ2)
    (hy : ∀ᵐ x ∂lam, -1 < y x ∧ y x ≤ K)
    (h1 : Integrable (fun x => y x ^ 2) lam) (h2 : Integrable (fun x => y x ^ 2 / (1 + y x)) lam)
    (hnum : σ2 + ∫ x, y x ^ 2 / (1 + y x) ∂lam ≤ p) :
    σ2 + ∫ x, y x ^ 2 ∂lam ≤ (1 + K) * p := by
  have h3 : ∫ x, y x ^ 2 ∂lam ≤ (1 + K) * ∫ x, y x ^ 2 / (1 + y x) ∂lam := by
    rw [← integral_const_mul]
    refine integral_mono_ae h1 (h2.const_mul _) ?_
    filter_upwards [hy] with x hx
    have h4 : 0 < 1 + y x := by linarith [hx.1]
    rw [mul_div_assoc', le_div_iff₀ h4]
    nlinarith [mul_le_mul_of_nonneg_left (show 1 + y x ≤ 1 + K by linarith [hx.2])
      (sq_nonneg (y x))]
  have h5 : 0 ≤ ∫ x, y x ^ 2 / (1 + y x) ∂lam := by
    refine integral_nonneg_of_ae (hy.mono fun x hx => ?_)
    exact div_nonneg (sq_nonneg _) (by linarith [hx.1])
  nlinarith

/-- the orders of magnitude: eventually `x_j > 2 h_{j-1}`, with `h_j = j^{-10}` and
`x_j ≥ j^{-9}/C`; here the form `2 (j-1)^{-10} < j^{-9}/36` -/
theorem levels : ∀ᶠ j : ℕ in atTop,
    2 * (((j:ℝ) - 1) ^ 10)⁻¹ < ((j:ℝ) ^ 9)⁻¹ / 36 := by
  have h1 : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [h1.eventually_ge_atTop 100000] with j hj
  set x := (j:ℝ)
  have h0 : 0 < x - 1 := by linarith
  have h2 : 72 * x ^ 9 < (x - 1) ^ 10 := by
    have h3 : (1 - 1 / x) ^ 10 ≥ 1 - 10 / x := by
      have := one_add_mul_le_pow (a := -(1 / x)) (by
        have : 1 / x ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith) 10
      rw [show 1 - 10 / x = 1 + ((10:ℕ):ℝ) * -(1 / x) by push_cast; ring,
        show 1 - 1 / x = 1 + -(1 / x) by ring]
      exact this
    have h4 : (x - 1) ^ 10 = x ^ 10 * (1 - 1 / x) ^ 10 := by
      rw [← mul_pow]; congr 1; field_simp
    have h5 : x ^ 10 * (1 - 10 / x) = x ^ 9 * (x - 10) := by field_simp
    have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ x ^ 10 by positivity)
    have h7 : 72 * x ^ 9 < x ^ 9 * (x - 10) := by
      rw [mul_comm 72]
      exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
    linarith
  rw [← one_div, ← one_div, mul_one_div, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

end Thm3

end Entry200

#print axioms Entry200.Market.no_instant_arbitrage
#print axioms Entry200.Market.rho_not_integrable
#print axioms Entry200.rho_exists
#print axioms Entry200.law_example
#print axioms Entry200.Thm3.cut_at_one_fails
#print axioms Entry200.Thm3.choose_cut
#print axioms Entry200.Thm3.bracket_bound
#print axioms Entry200.Thm3.levels
