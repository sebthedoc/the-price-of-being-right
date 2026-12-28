/-
Sequential social learning with Gaussian private signals: the order of the
probability of a wrong action is exp(-(2√2/σ)·√(log t)).

Model: state θ ∈ {+1,-1} (uniform), signals s_t i.i.d. N(θ, σ²), agent t sees the
earlier actions and s_t.  With m = 2/σ² the private log-likelihood ratio m·s_t has
law N(±m, 2m).
-/
import Mathlib

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped NNReal ENNReal

namespace SocialLearning

noncomputable section

variable (m : ℝ)

/-- variance of the private log-likelihood ratio -/
def v : ℝ≥0 := (2 * m).toNNReal

/-- upper tail of the centred Gaussian -/
def F (c : ℝ) : ℝ := (gaussianReal 0 (v m)).real (Ioi c)

/-- probability of action `+1` at public log-likelihood ratio `x` when `θ = +1` -/
def a (x : ℝ) : ℝ := F m (-x - m)

/-- the same when `θ = -1` -/
def b (x : ℝ) : ℝ := F m (-x + m)

/-- new public log-likelihood ratio after action `+1` -/
def U (x : ℝ) : ℝ := x + log (a m x / b m x)

/-- public log-likelihood ratio after a history (most recent action first) -/
def pub : List Bool → ℝ
  | [] => 0
  | true :: h => U m (pub h)
  | false :: h => -U m (-pub h)

/-- probability of a history when `θ = +1` -/
def prob : List Bool → ℝ
  | [] => 1
  | true :: h => prob h * a m (pub m h)
  | false :: h => prob h * (1 - a m (pub m h))

/-- probability of a history when `θ = -1` -/
def probm : List Bool → ℝ
  | [] => 1
  | true :: h => probm h * b m (pub m h)
  | false :: h => probm h * (1 - b m (pub m h))

/-- expectation (θ = +1) of `f` after `n` further actions -/
def E (f : List Bool → ℝ) : ℕ → List Bool → ℝ
  | 0, h => f h
  | n + 1, h => a m (pub m h) * E f n (true :: h) + (1 - a m (pub m h)) * E f n (false :: h)

def wrong (h : List Bool) : ℝ := if h.head? = some false then 1 else 0

/-- probability (θ = +1) that the last of `n` further actions is wrong -/
def W (n : ℕ) (h : List Bool) : ℝ := E m wrong n h

/-- probability that `|pub|` stays below `c` during `n` further actions -/
def Z (c : ℝ) : ℕ → List Bool → ℝ
  | 0, h => if |pub m h| < c then 1 else 0
  | n + 1, h => if |pub m h| < c then
      a m (pub m h) * Z c n (true :: h) + (1 - a m (pub m h)) * Z c n (false :: h) else 0

def allT : ℕ → List Bool → ℝ
  | 0, _ => 1
  | n + 1, h => a m (pub m h) * allT n (true :: h)

def allF : ℕ → List Bool → ℝ
  | 0, _ => 1
  | n + 1, h => (1 - a m (pub m h)) * allF n (false :: h)

/-- public log-likelihood ratio after `n` actions `+1` -/
def x (n : ℕ) : ℝ := (U m)^[n] 0

def γ : ℝ := a m 0 * (1 - exp (-U m 0))

/-! ### Gaussian facts -/

variable {m} (hm : 0 < m)
include hm

lemma v_coe : ((v m : ℝ≥0) : ℝ) = 2 * m := by
  simp [v, Real.coe_toNNReal _ (by linarith : (0:ℝ) ≤ 2 * m)]

lemma v_ne : v m ≠ 0 := by
  intro h
  have := v_coe hm
  rw [h] at this
  simp at this
  linarith

lemma pdf_eq (μ u : ℝ) :
    gaussianPDFReal μ (v m) u = (√(2 * π * (2 * m)))⁻¹ * exp (-(u - μ) ^ 2 / (4 * m)) := by
  rw [gaussianPDFReal, v_coe hm]
  congr 2
  ring

lemma pdf_pos (μ u : ℝ) : 0 < gaussianPDFReal μ (v m) u :=
  gaussianPDFReal_pos _ _ _ (v_ne hm)

lemma real_eq (μ : ℝ) (s : Set ℝ) :
    (gaussianReal μ (v m)).real s = ∫ u in s, gaussianPDFReal μ (v m) u := by
  rw [measureReal_def, gaussianReal_apply_eq_integral μ (v_ne hm),
    ENNReal.toReal_ofReal]
  exact integral_nonneg fun u => (pdf_pos hm μ u).le

lemma shift (μ c : ℝ) : (gaussianReal μ (v m)).real (Ioi c) = F m (c - μ) := by
  have h := gaussianReal_map_add_const (μ := 0) (v := v m) μ
  rw [zero_add] at h
  rw [F, ← h, map_measureReal_apply (by fun_prop) measurableSet_Ioi]
  congr 1
  ext u
  simp [sub_lt_iff_lt_add]

lemma F_sub {c d : ℝ} (h : c ≤ d) :
    F m c - F m d = (gaussianReal 0 (v m)).real (Ioc c d) := by
  have : Ioc c d = Ioi c \ Ioi d := by
    ext u; simp
  rw [this, measureReal_sdiff (Ioi_subset_Ioi h) measurableSet_Ioi]
  rfl

lemma F_sub_ge {c d κ : ℝ} (h : c ≤ d) (hκ : ∀ u ∈ Ioc c d, κ ≤ gaussianPDFReal 0 (v m) u) :
    κ * (d - c) ≤ F m c - F m d := by
  rw [F_sub hm h, real_eq hm]
  have := setIntegral_ge_of_const_le_real (μ := volume) (s := Ioc c d)
    (f := gaussianPDFReal 0 (v m)) (c := κ) measurableSet_Ioc (by simp) hκ
    (integrable_gaussianPDFReal _ _).integrableOn
  rwa [Real.volume_real_Ioc_of_le h] at this

lemma F_strict {c d : ℝ} (h : c < d) : F m d < F m c := by
  have key : ∀ u ∈ Ioc c d, min (gaussianPDFReal 0 (v m) c) (gaussianPDFReal 0 (v m) d)
      ≤ gaussianPDFReal 0 (v m) u := by
    intro u hu
    have hsq : u ^ 2 ≤ max (c ^ 2) (d ^ 2) := by
      rcases le_total 0 u with h0 | h0
      · exact le_max_of_le_right (by nlinarith [hu.2])
      · exact le_max_of_le_left (by nlinarith [hu.1])
    have mono : ∀ p q : ℝ, p ^ 2 ≤ q ^ 2 →
        gaussianPDFReal 0 (v m) q ≤ gaussianPDFReal 0 (v m) p := by
      intro p q hpq
      rw [pdf_eq hm, pdf_eq hm, sub_zero, sub_zero]
      gcongr
    rcases le_max_iff.1 hsq with h1 | h1
    · exact le_trans (min_le_left _ _) (mono _ _ h1)
    · exact le_trans (min_le_right _ _) (mono _ _ h1)
  have := F_sub_ge hm h.le key
  have hpos : 0 < min (gaussianPDFReal 0 (v m) c) (gaussianPDFReal 0 (v m) d) :=
    lt_min (pdf_pos hm _ _) (pdf_pos hm _ _)
  nlinarith [mul_pos hpos (sub_pos.2 h)]

lemma F_neg (c : ℝ) : F m (-c) = 1 - F m c := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v_ne hm)
  have h := gaussianReal_map_neg (μ := 0) (v := v m)
  rw [neg_zero] at h
  have h1 : F m (-c) = (gaussianReal 0 (v m)).real (Iio c) := by
    conv_lhs => rw [F, ← h]
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ioi]
    congr 1
    ext u
    simp
  have h2 : (gaussianReal 0 (v m)).real (Iio c) = (gaussianReal 0 (v m)).real (Ioi c)ᶜ := by
    rw [compl_Ioi]
    exact measureReal_congr Iio_ae_eq_Iic
  rw [h1, h2, probReal_compl_eq_one_sub measurableSet_Ioi]
  rfl

lemma F_pos (c : ℝ) : 0 < F m c := by
  have h1 := F_strict hm (lt_add_one c)
  have h2 : 0 ≤ F m (c + 1) := measureReal_nonneg
  linarith

lemma F_lt_one (c : ℝ) : F m c < 1 := by
  have h1 := F_pos hm (-c)
  rw [F_neg hm] at h1
  linarith

lemma a_pos (y : ℝ) : 0 < a m y := F_pos hm _
lemma a_lt_one (y : ℝ) : a m y < 1 := F_lt_one hm _
lemma b_pos (y : ℝ) : 0 < b m y := F_pos hm _
lemma b_lt_a (y : ℝ) : b m y < a m y := F_strict hm (by linarith)

lemma one_sub_a (y : ℝ) : 1 - a m y = b m (-y) := by
  rw [a, b, ← F_neg hm]; ring_nf

lemma one_sub_b (y : ℝ) : 1 - b m y = a m (-y) := by
  rw [a, b, ← F_neg hm]; ring_nf

lemma a_mono {y z : ℝ} (h : y ≤ z) : a m y ≤ a m z := by
  rcases h.lt_or_eq with h | h
  · exact (F_strict hm (by linarith : -z - m < -y - m)).le
  · rw [h]

/-! ### The update map is nonnegative and monotone -/

def g (y u : ℝ) : ℝ := gaussianPDFReal m (v m) (u - y)

lemma translate (f : ℝ → ℝ) (y : ℝ) : ∫ u in Ioi (0:ℝ), f (u - y) = ∫ l in Ioi (-y), f l := by
  have := (measurePreserving_sub_right volume y).setIntegral_preimage_emb
    (MeasurableEquiv.subRight y).measurableEmbedding f (Ioi (-y))
  have e : (fun u => u - y) ⁻¹' Ioi (-y) = Ioi 0 := by
    ext u
    simp only [mem_preimage, mem_Ioi]
    constructor <;> intro <;> linarith
  rwa [e] at this

lemma a_int (y : ℝ) : a m y = ∫ u in Ioi (0:ℝ), g (m := m) y u := by
  unfold g
  rw [translate hm (fun l => gaussianPDFReal m (v m) l) y, ← real_eq hm, shift hm]
  rfl

lemma b_int (y : ℝ) : b m y = exp y * ∫ u in Ioi (0:ℝ), g (m := m) y u * exp (-u) := by
  have key : ∀ l : ℝ, gaussianPDFReal (-m) (v m) l = gaussianPDFReal m (v m) l * exp (-l) := by
    intro l
    rw [pdf_eq hm, pdf_eq hm, mul_assoc (√_)⁻¹, ← exp_add]
    congr 2
    have : m ≠ 0 := hm.ne'
    field_simp
    ring
  have h1 : b m y = ∫ l in Ioi (-y), gaussianPDFReal (-m) (v m) l := by
    rw [← real_eq hm, shift hm, b]; ring_nf
  rw [h1, ← translate hm (fun l => gaussianPDFReal (-m) (v m) l) y, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [g]
  rw [key, show -(u - y) = y + -u by ring, exp_add]
  ring

lemma g_integrable (y : ℝ) : IntegrableOn (g (m := m) y) (Ioi 0) :=
  ((integrable_gaussianPDFReal m (v m)).comp_sub_right y).integrableOn

lemma g_exp_integrable (y : ℝ) : IntegrableOn (fun u => g (m := m) y u * exp (-u)) (Ioi 0) := by
  refine Integrable.mono' (g_integrable hm y) ?_ ?_
  · exact ((g_integrable hm y).aestronglyMeasurable).mul (by fun_prop)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u (hu : 0 < u) => ?_)
    have h0 : 0 ≤ g (m := m) y u := (pdf_pos hm _ _).le
    rw [norm_of_nonneg (mul_nonneg h0 (exp_pos _).le)]
    exact mul_le_of_le_one_right h0 (exp_le_one_iff.2 (by linarith))

lemma U_eq (y : ℝ) : U m y = log (a m y / ∫ u in Ioi (0:ℝ), g (m := m) y u * exp (-u)) := by
  have hb := b_pos hm y
  have ha := a_pos hm y
  rw [b_int hm] at hb
  have hB : 0 < ∫ u in Ioi (0:ℝ), g (m := m) y u * exp (-u) :=
    pos_of_mul_pos_right hb (exp_pos _).le
  rw [U, b_int hm, log_div ha.ne' hb.ne', log_div ha.ne' hB.ne',
    log_mul (exp_pos _).ne' hB.ne', log_exp]
  ring

lemma B_pos (y : ℝ) : 0 < ∫ u in Ioi (0:ℝ), g (m := m) y u * exp (-u) := by
  have hb := b_pos hm y
  rw [b_int hm] at hb
  exact pos_of_mul_pos_right hb (exp_pos _).le

lemma U_nonneg (y : ℝ) : 0 ≤ U m y := by
  rw [U_eq hm]
  refine log_nonneg ?_
  rw [le_div_iff₀ (B_pos hm y), one_mul, a_int hm]
  refine setIntegral_mono_on (g_exp_integrable hm y) (g_integrable hm y) measurableSet_Ioi ?_
  intro u (hu : 0 < u)
  exact mul_le_of_le_one_right (pdf_pos hm _ _).le (exp_le_one_iff.2 (by linarith))

lemma U_mono : Monotone (U m) := by
  intro y z hyz
  have hAy := a_pos hm y
  have hBy := B_pos hm y
  have hBz := B_pos hm z
  rw [U_eq hm, U_eq hm]
  refine log_le_log (div_pos hAy hBy) ?_
  rw [div_le_div_iff₀ hBy hBz]
  set By := ∫ u in Ioi (0:ℝ), g (m := m) y u * exp (-u) with hByd
  set c := By / a m y with hc
  have hcpos : 0 < c := div_pos hBy hAy
  set r : ℝ → ℝ := fun u => exp ((2 * (u - m) * (z - y) + y ^ 2 - z ^ 2) / (4 * m)) with hr
  have hg : ∀ u, g (m := m) z u = g (m := m) y u * r u := by
    intro u
    simp only [g, hr]
    rw [pdf_eq hm, pdf_eq hm, mul_assoc (√_)⁻¹, ← exp_add]
    congr 2
    have : m ≠ 0 := hm.ne'
    field_simp
    ring
  have hrm : Monotone r := by
    intro p q hpq
    simp only [hr]
    have : 0 ≤ z - y := by linarith
    gcongr
  set u0 := -log c with hu0
  have hce : exp (-u0) = c := by rw [hu0, neg_neg, exp_log hcpos]
  have int : ∀ w, IntegrableOn (fun u => g (m := m) w u * exp (-u) - c * g (m := m) w u) (Ioi 0) :=
    fun w => (g_exp_integrable hm w).sub ((g_integrable hm w).const_mul c)
  have val : ∀ w, ∫ u in Ioi (0:ℝ), (g (m := m) w u * exp (-u) - c * g (m := m) w u)
      = (∫ u in Ioi (0:ℝ), g (m := m) w u * exp (-u)) - c * a m w := by
    intro w
    rw [integral_sub (g_exp_integrable hm w) ((g_integrable hm w).const_mul c),
      integral_const_mul, ← a_int hm]
  have le : ∫ u in Ioi (0:ℝ), (g (m := m) z u * exp (-u) - c * g (m := m) z u)
      ≤ ∫ u in Ioi (0:ℝ), r u0 * (g (m := m) y u * exp (-u) - c * g (m := m) y u) := by
    refine setIntegral_mono_on (int z) ((int y).const_mul _) measurableSet_Ioi (fun u _ => ?_)
    have hgy : 0 ≤ g (m := m) y u := (pdf_pos hm _ _).le
    have sign : (r u - r u0) * (exp (-u) - c) ≤ 0 := by
      rcases le_total u u0 with h | h
      · have h1 := hrm h
        have h2 : c ≤ exp (-u) := hce ▸ exp_le_exp.2 (by linarith)
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      · have h1 := hrm h
        have h2 : exp (-u) ≤ c := hce ▸ exp_le_exp.2 (by linarith)
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    rw [hg]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hgy sign]
  have zero : By - c * a m y = 0 := by
    rw [hc, div_mul_cancel₀ _ hAy.ne', sub_self]
  rw [val, integral_const_mul, val, ← hByd, zero, mul_zero] at le
  have : (∫ u in Ioi (0:ℝ), g (m := m) z u * exp (-u)) ≤ By / a m y * a m z := by
    rw [← hc]; linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hAy] at this
  linarith [mul_comm (a m z) By]

/-! ### The two martingale inequalities -/

lemma exp_U (y : ℝ) : exp (-U m y) = exp (-y) * (b m y / a m y) := by
  rw [U, neg_add, exp_add, exp_neg (log _), exp_log (div_pos (a_pos hm y) (b_pos hm y)), inv_div]

/-- `exp (-pub)` is a martingale when `θ = +1` -/
lemma mart (y : ℝ) :
    a m y * exp (-U m y) + (1 - a m y) * exp (-(-U m (-y))) = exp (-y) := by
  have h1 : exp (-(-U m (-y))) = exp (-y) * (a m (-y) / b m (-y)) := by
    rw [neg_neg, U, exp_add, exp_log (div_pos (a_pos hm _) (b_pos hm _))]
  have ha := (a_pos hm y).ne'
  have hb := (b_pos hm (-y)).ne'
  rw [h1, exp_U hm, one_sub_a hm, ← one_sub_b hm y]
  field_simp
  ring

lemma W_le_one (n : ℕ) (h : List Bool) : W m n h ≤ 1 := by
  induction n generalizing h with
  | zero => unfold W E wrong; split <;> norm_num
  | succ n ih =>
    have ha := a_pos hm (pub m h)
    have ha' := a_lt_one hm (pub m h)
    have h1 := ih (true :: h)
    have h2 := ih (false :: h)
    unfold W at *
    simp only [E]
    nlinarith

lemma W_le_exp (n : ℕ) (h : List Bool) : W m n h ≤ exp (-pub m h) := by
  induction n generalizing h with
  | zero =>
    unfold W E wrong
    split
    · next hw =>
      obtain ⟨t, rfl⟩ : ∃ t, h = false :: t := by
        cases h with
        | nil => simp at hw
        | cons c t => cases c <;> simp_all
      simp only [pub, neg_neg]
      exact one_le_exp (U_nonneg hm _)
    · exact (exp_pos _).le
  | succ n ih =>
    have ha := a_pos hm (pub m h)
    have ha' := a_lt_one hm (pub m h)
    have h1 := ih (true :: h)
    have h2 := ih (false :: h)
    simp only [pub] at h1 h2
    have := mart hm (pub m h)
    unfold W at *
    simp only [E]
    nlinarith

/-- main decomposition: wrong action, or `|pub|` stayed small, or a rare excursion -/
lemma key {c : ℝ} (n : ℕ) (h : List Bool) :
    W m n h ≤ Z m c n h + exp (-c) * exp (-pub m h) + exp (-c) := by
  have big : ∀ n h, ¬ |pub m h| < c →
      W m n h ≤ exp (-c) * exp (-pub m h) + exp (-c) := by
    intro n h hc
    have p1 := mul_pos (exp_pos (-c)) (exp_pos (-pub m h))
    have p2 := exp_pos (-c)
    rcases le_abs.1 (not_lt.1 hc) with h1 | h1
    · have := (W_le_exp hm n h).trans (exp_le_exp.2 (neg_le_neg h1))
      linarith
    · have : 1 ≤ exp (-c) * exp (-pub m h) := by
        rw [← exp_add]; exact one_le_exp (by linarith)
      linarith [W_le_one hm n h]
  induction n generalizing h with
  | zero =>
    by_cases hc : |pub m h| < c
    · simp only [Z, if_pos hc]
      linarith [W_le_one hm 0 h, mul_pos (exp_pos (-c)) (exp_pos (-pub m h)), exp_pos (-c)]
    · simp only [Z, if_neg hc, zero_add]
      exact big 0 h hc
  | succ n ih =>
    by_cases hc : |pub m h| < c
    · have ha := a_pos hm (pub m h)
      have ha' := a_lt_one hm (pub m h)
      have h1 := mul_le_mul_of_nonneg_left (ih (true :: h)) ha.le
      have h2 := mul_le_mul_of_nonneg_left (ih (false :: h)) (sub_pos.2 ha').le
      simp only [pub] at h1 h2
      have := congrArg (fun t => exp (-c) * t) (mart hm (pub m h))
      simp only [Z, if_pos hc]
      unfold W at *
      simp only [E]
      nlinarith
    · simp only [Z, if_neg hc, zero_add]
      exact big _ h hc

/-! ### `|pub|` cannot stay small for long -/

lemma Z_nonneg (c : ℝ) (n : ℕ) (h : List Bool) : 0 ≤ Z m c n h := by
  induction n generalizing h with
  | zero => unfold Z; split <;> norm_num
  | succ n ih =>
    unfold Z
    split
    · have ha := a_pos hm (pub m h)
      have ha' := a_lt_one hm (pub m h)
      nlinarith [ih (true :: h), ih (false :: h)]
    · rfl

lemma Z_step (c : ℝ) (n : ℕ) (h : List Bool) : Z m c (n+1) h ≤
    a m (pub m h) * Z m c n (true :: h) + (1 - a m (pub m h)) * Z m c n (false :: h) := by
  have ha := a_pos hm (pub m h)
  have ha' := a_lt_one hm (pub m h)
  simp only [Z]
  split
  · rfl
  · nlinarith [Z_nonneg hm c n (true :: h), Z_nonneg hm c n (false :: h)]

lemma Z_add (c β : ℝ) (n : ℕ) (hβ : ∀ k, Z m c n k ≤ β) (B : ℕ) (h : List Bool) :
    Z m c (B + n) h ≤ Z m c B h * β := by
  induction B generalizing h with
  | zero =>
    rw [zero_add]
    by_cases hc : |pub m h| < c
    · simp only [Z, if_pos hc, one_mul]; exact hβ h
    · have : Z m c n h = 0 := by
        cases n <;> simp [Z, hc]
      simp [Z, hc, this]
  | succ B ih =>
    rw [Nat.succ_add]
    by_cases hc : |pub m h| < c
    · have ha := a_pos hm (pub m h)
      have ha' := a_lt_one hm (pub m h)
      simp only [Z, if_pos hc]
      nlinarith [mul_le_mul_of_nonneg_left (ih (true :: h)) ha.le,
        mul_le_mul_of_nonneg_left (ih (false :: h)) (sub_pos.2 ha').le]
    · simp [Z, hc]

lemma Z_le_one (c : ℝ) (n : ℕ) (h : List Bool) : Z m c n h ≤ 1 := by
  induction n generalizing h with
  | zero => unfold Z; split <;> norm_num
  | succ n ih =>
    have ha := a_pos hm (pub m h)
    have ha' := a_lt_one hm (pub m h)
    refine (Z_step hm c n h).trans ?_
    nlinarith [ih (true :: h), ih (false :: h)]

lemma Z_anti (c : ℝ) (B n : ℕ) (h : List Bool) : Z m c (B + n) h ≤ Z m c B h := by
  simpa using Z_add hm c 1 n (Z_le_one hm c n) B h

lemma allT_le_one (n : ℕ) (h : List Bool) : allT m n h ≤ 1 := by
  induction n generalizing h with
  | zero => simp [allT]
  | succ n ih =>
    have ha := a_pos hm (pub m h)
    have ha' := a_lt_one hm (pub m h)
    simp only [allT]
    nlinarith [ih (true :: h)]

/-- a correct herd survives: Ville's inequality -/
lemma allT_ge (n : ℕ) (h : List Bool) : 1 - exp (-pub m h) ≤ allT m n h := by
  induction n generalizing h with
  | zero => simp [allT, (exp_pos _).le]
  | succ n ih =>
    have ha := a_pos hm (pub m h)
    have h1 := mul_le_mul_of_nonneg_left (ih (true :: h)) ha.le
    simp only [pub] at h1
    have h2 := mart hm (pub m h)
    have h3 : 1 ≤ exp (-(-U m (-pub m h))) := by
      rw [neg_neg]; exact one_le_exp (U_nonneg hm _)
    have h4 := mul_le_mul_of_nonneg_left h3 (sub_pos.2 (a_lt_one hm (pub m h))).le
    simp only [allT]
    nlinarith

lemma γ_pos : 0 < γ m := by
  have h0 : 0 < U m 0 := by
    rw [U, zero_add]
    exact log_pos ((one_lt_div (b_pos hm 0)).2 (b_lt_a hm 0))
  exact mul_pos (a_pos hm 0) (sub_pos.2 (exp_lt_one_iff.2 (by linarith)))

lemma γ_le_one : γ m ≤ 1 := by
  have h1 := a_lt_one hm 0
  have h2 := a_pos hm 0
  have h3 := exp_pos (-U m 0)
  have h4 : exp (-U m 0) ≤ 1 := exp_le_one_iff.2 (by linarith [U_nonneg hm 0])
  unfold γ
  nlinarith

lemma γ_le_allT (n : ℕ) (h : List Bool) (h0 : 0 ≤ pub m h) : γ m ≤ allT m n h := by
  cases n with
  | zero => exact γ_le_one hm
  | succ n =>
    have h1 := allT_ge hm n (true :: h)
    simp only [pub] at h1
    have h2 : 1 - exp (-U m 0) ≤ allT m n (true :: h) := by
      refine le_trans ?_ h1
      have := exp_le_exp.2 (neg_le_neg (U_mono hm h0))
      linarith
    have h3 : 0 ≤ 1 - exp (-U m 0) :=
      sub_nonneg.2 (exp_le_one_iff.2 (by linarith [U_nonneg hm 0]))
    exact mul_le_mul (a_mono hm h0) h2 h3 (a_pos hm _).le

omit hm in
lemma x_succ (n : ℕ) : x m (n+1) = U m (x m n) := by
  simp [x, Function.iterate_succ_apply']

lemma pub_trues (k : ℕ) (h : List Bool) (h0 : 0 ≤ pub m h) :
    x m k ≤ pub m (List.replicate k true ++ h) := by
  induction k with
  | zero => simpa [x]
  | succ k ih =>
    rw [x_succ, List.replicate_succ, List.cons_append, pub]
    exact U_mono hm ih

lemma pub_falses (k : ℕ) (h : List Bool) (h0 : pub m h ≤ 0) :
    pub m (List.replicate k false ++ h) ≤ -x m k := by
  induction k with
  | zero => simpa [x]
  | succ k ih =>
    rw [x_succ, List.replicate_succ, List.cons_append, pub, neg_le_neg_iff]
    exact U_mono hm (le_neg.1 ih)

lemma Z_trues (c : ℝ) (k : ℕ) (h : List Bool) (hc : c ≤ pub m (List.replicate k true ++ h)) :
    Z m c k h ≤ 1 - allT m k h := by
  induction k generalizing h with
  | zero =>
    have : ¬ |pub m h| < c := by
      simp only [List.replicate_zero, List.nil_append] at hc
      exact not_lt.2 (hc.trans (le_abs_self _))
    simp [Z, allT, this]
  | succ k ih =>
    have e : List.replicate (k+1) true ++ h = List.replicate k true ++ (true :: h) := by
      rw [List.replicate_succ']; simp
    rw [e] at hc
    have ha := a_pos hm (pub m h)
    have ha' := a_lt_one hm (pub m h)
    by_cases hl : |pub m h| < c
    · simp only [Z, if_pos hl, allT]
      have h1 := mul_le_mul_of_nonneg_left (ih (true :: h) hc) ha.le
      have h2 := mul_le_mul_of_nonneg_left (Z_le_one hm c k (false :: h)) (sub_pos.2 ha').le
      nlinarith
    · simp only [Z, if_neg hl]
      linarith [allT_le_one hm (k+1) h]

lemma Z_block (M : ℕ) (h : List Bool) : Z m (x m M) (M + M) h ≤ 1 - γ m := by
  have pos : ∀ h, 0 ≤ pub m h → Z m (x m M) M h ≤ 1 - γ m := by
    intro h h0
    exact (Z_trues hm _ M h (pub_trues hm M h h0)).trans (by linarith [γ_le_allT hm M h h0])
  have neg : ∀ k h, pub m h ≤ 0 → x m M ≤ -pub m (List.replicate k false ++ h) →
      Z m (x m M) (k + M) h ≤ 1 - γ m := by
    intro k
    induction k with
    | zero =>
      intro h _ hc
      simp only [List.replicate_zero, List.nil_append] at hc
      have : Z m (x m M) 0 h = 0 := by
        have : ¬ |pub m h| < x m M := not_lt.2 (hc.trans (neg_le_abs _))
        simp [Z, this]
      have := Z_anti hm (x m M) 0 M h
      linarith [γ_le_one hm, show Z m (x m M) (0 + M) h ≤ 0 by linarith]
    | succ k ih =>
      intro h h0 hc
      have e : List.replicate (k+1) false ++ h = List.replicate k false ++ (false :: h) := by
        rw [List.replicate_succ']; simp
      rw [e] at hc
      have ha := a_pos hm (pub m h)
      have ha' := a_lt_one hm (pub m h)
      have h0' : pub m (false :: h) ≤ 0 := by
        simp only [pub]; linarith [U_nonneg hm (-pub m h)]
      have h1 : Z m (x m M) (k + M) (true :: h) ≤ 1 - γ m := by
        rw [add_comm]
        exact (Z_anti hm _ M k _).trans (pos _ (by simpa only [pub] using U_nonneg hm _))
      have h2 := ih (false :: h) h0' hc
      rw [Nat.succ_add]
      refine (Z_step hm _ _ h).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left h1 ha.le,
        mul_le_mul_of_nonneg_left h2 (sub_pos.2 ha').le]
  rcases le_total 0 (pub m h) with h0 | h0
  · exact (Z_anti hm _ M M h).trans (pos h h0)
  · exact neg M h h0 (le_neg.1 (pub_falses hm M h h0))

lemma Z_blocks (M N : ℕ) (h : List Bool) : Z m (x m M) (N * (M + M)) h ≤ (1 - γ m) ^ N := by
  induction N generalizing h with
  | zero => simpa using Z_le_one hm _ 0 h
  | succ N ih =>
    rw [Nat.succ_mul, add_comm, pow_succ']
    refine (Z_add hm _ _ _ ih (M + M) h).trans ?_
    exact mul_le_mul_of_nonneg_right (Z_block hm M h) (pow_nonneg (sub_nonneg.2 (γ_le_one hm)) _)

/-- **Non-asymptotic upper bound** -/
theorem upper (M N n : ℕ) (hn : N * (M + M) ≤ n) :
    W m n [] ≤ (1 - γ m) ^ N + 2 * exp (-x m M) := by
  have h1 := key hm (c := x m M) n []
  have h2 : Z m (x m M) n [] ≤ (1 - γ m) ^ N := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact (Z_anti hm _ _ d []).trans (Z_blocks hm M N [])
  simp only [pub, neg_zero, exp_zero, mul_one] at h1
  linarith

/-! ### Lower bound -/

lemma pub_not (h : List Bool) : pub m (h.map not) = -pub m h := by
  induction h with
  | nil => simp [pub]
  | cons c h ih => cases c <;> simp [pub, ih]

lemma allF_eq (n : ℕ) (h : List Bool) :
    allF m n (h.map not) = allT m n h * exp (pub m h - pub m (List.replicate n true ++ h)) := by
  induction n generalizing h with
  | zero => simp [allF, allT]
  | succ n ih =>
    have e : List.replicate (n+1) true ++ h = List.replicate n true ++ (true :: h) := by
      rw [List.replicate_succ']; simp
    have e2 : false :: h.map not = (true :: h).map not := by simp
    have hb : b m (pub m h) = a m (pub m h) * exp (pub m h - U m (pub m h)) := by
      rw [sub_eq_add_neg, exp_add, exp_U hm, ← mul_assoc (exp (pub m h)), ← exp_add,
        add_neg_cancel, exp_zero, one_mul, mul_div_cancel₀ _ (a_pos hm _).ne']
    have e3 : exp (pub m h - pub m (List.replicate n true ++ (true :: h)))
        = exp (pub m h - U m (pub m h)) *
          exp (U m (pub m h) - pub m (List.replicate n true ++ (true :: h))) := by
      rw [← exp_add]; ring_nf
    simp only [allF, allT]
    rw [e2, ih, pub_not hm, one_sub_a hm, neg_neg, hb, e, e3]
    simp only [pub]
    ring

lemma allF_le_W (n : ℕ) (h : List Bool) : allF m (n+1) h ≤ W m (n+1) h := by
  have nn : ∀ n h, 0 ≤ W m n h := by
    intro n
    induction n with
    | zero => intro h; unfold W E wrong; split <;> norm_num
    | succ n ih =>
      intro h
      have ha := a_pos hm (pub m h)
      have ha' := a_lt_one hm (pub m h)
      have h1 := ih (true :: h)
      have h2 := ih (false :: h)
      unfold W at *
      simp only [E]
      nlinarith
  induction n generalizing h with
  | zero =>
    have ha := a_pos hm (pub m h)
    have : (0:ℝ) ≤ wrong (true :: h) := by simp [wrong]
    simp only [allF, W, E, mul_one]
    simp [wrong, ha.le]
  | succ n ih =>
    have ha := a_pos hm (pub m h)
    have ha' := a_lt_one hm (pub m h)
    have h1 := mul_le_mul_of_nonneg_left (ih (false :: h)) (sub_pos.2 ha').le
    have h2 := mul_nonneg ha.le (nn (n+1) (true :: h))
    have e1 : allF m (n+1+1) h = (1 - a m (pub m h)) * allF m (n+1) (false :: h) := rfl
    have e2 : W m (n+1+1) h = a m (pub m h) * W m (n+1) (true :: h)
        + (1 - a m (pub m h)) * W m (n+1) (false :: h) := rfl
    rw [e1, e2]
    linarith

omit hm in
lemma pub_replicate (n : ℕ) : pub m (List.replicate n true) = x m n := by
  induction n with
  | zero => simp [x, pub]
  | succ n ih => rw [List.replicate_succ, pub, ih, x_succ]

/-- **Non-asymptotic lower bound** -/
theorem lower (n : ℕ) (hn : 1 ≤ n) : γ m * exp (-x m n) ≤ W m n [] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine le_trans ?_ (allF_le_W hm k [])
  have h := allF_eq hm (k+1) []
  simp only [List.map_nil, List.append_nil, pub_replicate, pub, zero_sub] at h
  rw [h]
  exact mul_le_mul_of_nonneg_right (γ_le_allT hm _ _ (by simp [pub])) (exp_pos _).le

/-! ### Asymptotics of the herding belief `x n` -/

lemma D_ge (y : ℝ) : a m y - b m y ≤ U m y - y := by
  have ha := a_pos hm y
  have hb := b_pos hm y
  have h1 := one_sub_inv_le_log_of_pos (div_pos ha hb)
  rw [inv_div] at h1
  have h2 : a m y - b m y ≤ 1 - b m y / a m y := by
    rw [one_sub_div ha.ne', le_div_iff₀ ha]
    nlinarith [a_lt_one hm y, b_lt_a hm y]
  rw [U]; linarith

lemma D_le (y : ℝ) : U m y - y ≤ (a m y - b m y) / b m y := by
  have h1 := log_le_sub_one_of_pos (div_pos (a_pos hm y) (b_pos hm y))
  rw [sub_div, div_self (b_pos hm y).ne', U]
  linarith

lemma x_lt (n : ℕ) : x m n < x m (n+1) := by
  rw [x_succ]
  linarith [D_ge hm (x m n), b_lt_a hm (x m n)]

lemma x_mono : Monotone (x m) := monotone_nat_of_le_succ fun n => (x_lt hm n).le

lemma x_nonneg (n : ℕ) : 0 ≤ x m n := by
  simpa [x] using x_mono hm (Nat.zero_le n)

lemma x_tendsto : Tendsto (x m) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone (x_mono hm) fun L => ?_
  by_contra hcon
  push Not at hcon
  have hL : 0 < L := (x_nonneg hm 0).trans_lt (hcon 0)
  set κ := gaussianPDFReal 0 (v m) (L + m) * (2 * m) with hκ
  have κpos : 0 < κ := mul_pos (pdf_pos hm _ _) (by linarith)
  have step : ∀ n, x m n + κ ≤ x m (n+1) := by
    intro n
    have h0 := x_nonneg hm n
    have h1 := hcon n
    have h2 : κ ≤ a m (x m n) - b m (x m n) := by
      have := F_sub_ge hm (c := -x m n - m) (d := -x m n + m)
        (κ := gaussianPDFReal 0 (v m) (L + m)) (by linarith) (fun u hu => by
          rw [pdf_eq hm, pdf_eq hm, sub_zero, sub_zero]
          have : u ^ 2 ≤ (L + m) ^ 2 := by
            refine sq_le_sq' ?_ ?_
            · linarith [hu.1]
            · linarith [hu.2]
          gcongr)
      rw [hκ, a, b]
      convert this using 2
      ring
    rw [x_succ]
    linarith [D_ge hm (x m n)]
  have lin : ∀ n : ℕ, n * κ ≤ x m n := by
    intro n
    induction n with
    | zero => simpa using x_nonneg hm 0
    | succ n ih => push_cast; linarith [step n]
  obtain ⟨n, hn⟩ := exists_nat_gt (L / κ)
  rw [div_lt_iff₀ κpos] at hn
  linarith [lin n, hcon n]

lemma F_upper {c : ℝ} (hc : 0 < c) : F m c ≤ gaussianPDFReal 0 (v m) c * (2 * m / c) := by
  have k : -(c / (2 * m)) < 0 := by
    have : 0 < c / (2 * m) := div_pos hc (by linarith)
    linarith
  have hint : IntegrableOn (fun u => gaussianPDFReal 0 (v m) c * exp (c * c / (2 * m)) *
      exp (-(c / (2 * m)) * u)) (Ioi c) := (integrableOn_exp_mul_Ioi k c).const_mul _
  rw [F, real_eq hm]
  refine le_trans (setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn hint
    measurableSet_Ioi (fun u (_ : c < u) => ?_)) (le_of_eq ?_)
  · rw [pdf_eq hm, pdf_eq hm, sub_zero, sub_zero, mul_assoc (√_)⁻¹, mul_assoc (√_)⁻¹, ← exp_add, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
    have e : -c ^ 2 / (4 * m) + (c * c / (2 * m) + -(c / (2 * m)) * u)
        - -u ^ 2 / (4 * m) = (u - c) ^ 2 / (4 * m) := by
      have : m ≠ 0 := hm.ne'
      field_simp
      ring
    have : 0 ≤ (u - c) ^ 2 / (4 * m) := div_nonneg (sq_nonneg _) (by linarith)
    linarith
  · rw [integral_const_mul, integral_exp_mul_Ioi k]
    have e : exp (c * c / (2 * m)) * exp (-(c / (2 * m)) * c) = 1 := by
      rw [← exp_add, ← exp_zero]; ring_nf
    have hm0 : m ≠ 0 := hm.ne'
    have hc0 : c ≠ 0 := hc.ne'
    rw [neg_div_neg_eq, mul_assoc, ← mul_div_assoc, e, one_div_div]

lemma F_lower {c : ℝ} (hc : 0 < c) (hcm : m ≤ c ^ 2) :
    gaussianPDFReal 0 (v m) c * (2 * m / c) * exp (-2) ≤ F m c := by
  have hd : 0 < 2 * m / c := div_pos (by linarith) hc
  have h := F_sub_ge hm (c := c) (d := c + 2 * m / c)
    (κ := gaussianPDFReal 0 (v m) c * exp (-2)) (by linarith) (fun u hu => by
      rw [pdf_eq hm, pdf_eq hm, sub_zero, sub_zero, mul_assoc (√_)⁻¹, ← exp_add]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
      have h1 : u ^ 2 ≤ (c + 2 * m / c) ^ 2 := by
        refine sq_le_sq' ?_ hu.2
        linarith [hu.1]
      have h2 : (c + 2 * m / c) ^ 2 ≤ c ^ 2 + 8 * m := by
        have e : (c + 2 * m / c) ^ 2 = c ^ 2 + 4 * m + 4 * m * (m / c ^ 2) := by
          have : c ≠ 0 := hc.ne'
          field_simp
          ring
        have : m / c ^ 2 ≤ 1 := (div_le_one (by positivity)).2 hcm
        nlinarith
      have e : -c ^ 2 / (4 * m) + -2 = -(c ^ 2 + 8 * m) / (4 * m) := by
        have : m ≠ 0 := hm.ne'
        field_simp
        ring
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith))
  have h0 : 0 ≤ F m (c + 2 * m / c) := measureReal_nonneg
  rw [add_sub_cancel_left] at h
  linarith [mul_right_comm (gaussianPDFReal 0 (v m) c) (exp (-2)) (2 * m / c)]

lemma D_bounds : ∀ᶠ y in atTop,
    m * exp (-2) * gaussianPDFReal 0 (v m) (y - m) ≤ (U m y - y) * (y - m) ∧
    (U m y - y) * (y - m) ≤ 4 * m * gaussianPDFReal 0 (v m) (y - m) := by
  filter_upwards [eventually_ge_atTop (m + 1), eventually_ge_atTop (2 * m + 3),
    eventually_ge_atTop (3:ℝ)] with y h1 h2 h3
  have hw : 0 < y - m := by linarith
  have hwm : m ≤ (y - m) ^ 2 := by nlinarith
  set p := gaussianPDFReal 0 (v m) (y - m) with hp
  have ppos : 0 < p := pdf_pos hm _ _
  have ea : a m y = 1 - F m (y + m) := by
    rw [a, ← F_neg hm]; ring_nf
  have eb : b m y = 1 - F m (y - m) := by
    rw [b, ← F_neg hm]; ring_nf
  have bhalf : 1 / 2 ≤ b m y := by
    have h0 : F m 0 = 1 / 2 := by
      have := F_neg hm 0
      rw [neg_zero] at this
      linarith
    have : F m (y - m) < F m 0 := F_strict hm hw
    rw [eb]; linarith
  have lo := F_lower hm hw hwm
  rw [← hp] at lo
  have up := F_upper hm hw
  rw [← hp] at up
  have far : F m (y + m) ≤ F m (y - m) / 2 := by
    have hy : 0 < y + m := by linarith
    have u2 := F_upper hm hy
    have e : gaussianPDFReal 0 (v m) (y + m) = p * exp (-y) := by
      rw [hp, pdf_eq hm, pdf_eq hm, mul_assoc (√_)⁻¹, ← exp_add]
      congr 2
      have : m ≠ 0 := hm.ne'
      field_simp
      ring
    rw [e] at u2
    have d : 2 * m / (y + m) ≤ 2 * m / (y - m) :=
      div_le_div_of_nonneg_left (by linarith) hw (by linarith)
    have ex : exp (-y) ≤ exp (-2) / 2 := by
      have : exp (-y) ≤ exp (-2) * exp (-1) := by
        rw [← exp_add]; exact exp_le_exp.2 (by linarith)
      refine this.trans ?_
      have : exp (-1) ≤ 1 / 2 := by
        rw [exp_neg, one_div]
        exact inv_anti₀ two_pos (by linarith [add_one_le_exp (1:ℝ)])
      nlinarith [exp_pos (-2)]
    have : p * exp (-y) * (2 * m / (y + m)) ≤ p * (exp (-2) / 2) * (2 * m / (y - m)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ex ppos.le) d (div_nonneg (by linarith) hy.le)
        (mul_nonneg ppos.le (by positivity))
    nlinarith
  have hab : a m y - b m y = F m (y - m) - F m (y + m) := by rw [ea, eb]; ring
  constructor
  · have h4 : p * (m / (y - m)) * exp (-2) ≤ U m y - y := by
      have e : p * (m / (y - m)) * exp (-2) = p * (2 * m / (y - m)) * exp (-2) / 2 := by ring
      have := D_ge hm y
      rw [hab] at this
      linarith
    have := mul_le_mul_of_nonneg_right h4 hw.le
    refine le_trans (le_of_eq ?_) this
    have : y - m ≠ 0 := hw.ne'
    field_simp
  · have h4 : U m y - y ≤ p * (4 * m / (y - m)) := by
      have hb := b_pos hm y
      have hF : 0 ≤ F m (y + m) := measureReal_nonneg
      have h5 : (a m y - b m y) / b m y ≤ 2 * F m (y - m) := by
        rw [div_le_iff₀ hb, hab]
        have h6 : 0 ≤ F m (y - m) := measureReal_nonneg
        nlinarith
      refine (D_le hm y).trans (h5.trans ?_)
      refine le_trans (mul_le_mul_of_nonneg_left up two_pos.le) (le_of_eq ?_)
      ring
    have := mul_le_mul_of_nonneg_right h4 hw.le
    refine this.trans (le_of_eq ?_)
    have : y - m ≠ 0 := hw.ne'
    field_simp

omit hm in
/-- a sequence with increments bounded above and below grows linearly -/
lemma linear_growth {s : ℕ → ℝ} {k1 k2 : ℝ} (h1 : 0 < k1) (h2 : 0 < k2) (n0 : ℕ)
    (hs : ∀ n ≥ n0, s n + k1 ≤ s (n+1) ∧ s (n+1) ≤ s n + k2) :
    ∀ᶠ n : ℕ in atTop, k1 / 2 * n ≤ s n ∧ s n ≤ 2 * k2 * n := by
  have H : ∀ d : ℕ, s n0 + d * k1 ≤ s (n0 + d) ∧ s (n0 + d) ≤ s n0 + d * k2 := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have := hs (n0 + d) (by omega)
      rw [← add_assoc]
      push_cast
      constructor <;> linarith
  have t : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop n0,
    t.eventually_ge_atTop ((n0 * k1 - s n0) / (k1 / 2)),
    t.eventually_ge_atTop (s n0 / k2)] with n hn e1 e2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [div_le_iff₀ (by linarith)] at e1
  rw [div_le_iff₀ h2] at e2
  have := H d
  push_cast at e1 e2 ⊢
  have p1 : (0:ℝ) ≤ n0 * k2 := mul_nonneg (Nat.cast_nonneg _) h2.le
  constructor
  · linarith [this.1]
  · have p2 : (d:ℝ) * k2 ≤ (n0 + d) * k2 := by nlinarith
    nlinarith [this.2]

/-- `x n = m + 2√(m log n) + o(1)` -/
theorem x_asymp : Tendsto (fun n : ℕ => x m n - 2 * √(m * log n)) atTop (𝓝 m) := by
  set V : ℝ → ℝ := fun y => exp ((y - m) ^ 2 / (4 * m)) with hV
  set K : ℝ := (√(2 * π * (2 * m)))⁻¹ with hK
  have Kpos : 0 < K := by rw [hK]; positivity
  have pV : ∀ y, gaussianPDFReal 0 (v m) (y - m) * V y = K := by
    intro y
    rw [pdf_eq hm, sub_zero, hV, hK, mul_assoc (√_)⁻¹, ← exp_add, neg_div, neg_add_cancel, exp_zero,
      mul_one]
  have xt := x_tendsto hm
  have wt : Tendsto (fun n => x m n - m) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-m) xt
  set D : ℕ → ℝ := fun n => x m (n+1) - x m n with hD
  have Dpos : ∀ n, 0 < D n := fun n => sub_pos.2 (x_lt hm n)
  have Vs : ∀ n, V (x m (n+1)) = V (x m n) *
      exp ((2 * (x m n - m) * D n + D n ^ 2) / (4 * m)) := by
    intro n
    simp only [hV, hD]
    rw [← exp_add]
    congr 1
    ring
  have db : ∀ᶠ n in atTop, m * exp (-2) * K ≤ (x m n - m) * D n * V (x m n) ∧
      (x m n - m) * D n * V (x m n) ≤ 4 * m * K := by
    filter_upwards [xt.eventually (D_bounds hm)] with n hn
    rw [← x_succ] at hn
    have Vp : 0 ≤ V (x m n) := (exp_pos _).le
    have l := mul_le_mul_of_nonneg_right hn.1 Vp
    have u := mul_le_mul_of_nonneg_right hn.2 Vp
    rw [mul_assoc (m * exp (-2)), pV] at l
    rw [mul_assoc (4 * m), pV] at u
    simp only [hD]
    rw [mul_comm (x m n - m)]
    exact ⟨l, u⟩
  have wD : Tendsto (fun n => (x m n - m) * D n) atTop (𝓝 0) := by
    have Vt : Tendsto (fun n => V (x m n)) atTop atTop := by
      refine tendsto_exp_atTop.comp (Tendsto.atTop_div_const (by linarith) ?_)
      exact (tendsto_pow_atTop two_ne_zero).comp wt
    have lim : Tendsto (fun n => 4 * m * K / V (x m n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Vt
    refine squeeze_zero' ?_ ?_ lim
    · filter_upwards [wt.eventually_ge_atTop 0] with n hn
      exact mul_nonneg hn (Dpos n).le
    · filter_upwards [db] with n hn
      exact (le_div_iff₀ (show 0 < V (x m n) from exp_pos _)).2 hn.2
  have inc : ∀ᶠ n in atTop, V (x m n) + m * exp (-2) * K / (2 * m) ≤ V (x m (n+1)) ∧
      V (x m (n+1)) ≤ V (x m n) + 2 * (3 * (4 * m * K) / (4 * m)) := by
    have small : ∀ᶠ n in atTop, (x m n - m) * D n < m :=
      wD.eventually (gt_mem_nhds hm)
    filter_upwards [db, small, wt.eventually_ge_atTop (m + 1)] with n hn hs hw
    set w := x m n - m with hwd
    have wpos : 0 < w := by linarith
    have d0 := (Dpos n).le
    have Dw : D n ≤ w := by
      have : D n < 1 := by
        by_contra h
        push Not at h
        nlinarith
      linarith
    set δ := (2 * w * D n + D n ^ 2) / (4 * m) with hδ
    have δ0 : 0 ≤ δ := by
      refine div_nonneg ?_ (by linarith)
      nlinarith [mul_nonneg wpos.le d0]
    have δlo : w * D n / (2 * m) ≤ δ := by
      have e : w * D n / (2 * m) = 2 * w * D n / (4 * m) := by
        have : m ≠ 0 := hm.ne'
        field_simp
        ring
      rw [e, hδ]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (D n)]) (by linarith)
    have δhi : δ ≤ 3 * (w * D n) / (4 * m) :=
      div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right Dw d0]) (by linarith)
    have δ1 : δ ≤ 1 := by
      refine δhi.trans ((div_le_one (by linarith)).2 (by linarith))
    have Vp : 0 < V (x m n) := exp_pos _
    rw [Vs n, ← hwd, ← hδ]
    constructor
    · have e1 : δ + 1 ≤ exp δ := add_one_le_exp δ
      have e2 : m * exp (-2) * K / (2 * m) ≤ V (x m n) * δ := by
        refine le_trans (div_le_div_of_nonneg_right hn.1 (by linarith)) ?_
        have := mul_le_mul_of_nonneg_left δlo Vp.le
        refine le_trans (le_of_eq ?_) this
        ring
      nlinarith
    · have e1 : exp δ - 1 ≤ 2 * δ := by
        have := abs_exp_sub_one_le (x := δ) (by rw [abs_of_nonneg δ0]; exact δ1)
        rw [abs_of_nonneg δ0] at this
        exact (le_abs_self _).trans this
      have e2 : V (x m n) * δ ≤ 3 * (4 * m * K) / (4 * m) := by
        refine le_trans (mul_le_mul_of_nonneg_left δhi Vp.le) ?_
        have : V (x m n) * (3 * (w * D n) / (4 * m)) = 3 * (w * D n * V (x m n)) / (4 * m) := by
          ring
        rw [this]
        exact div_le_div_of_nonneg_right (by linarith [hn.2]) (by linarith)
      nlinarith
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 inc
  set k1 := m * exp (-2) * K / (2 * m) with hk1
  set k2 := 2 * (3 * (4 * m * K) / (4 * m)) with hk2
  have k1p : 0 < k1 := by rw [hk1]; positivity
  have k2p : 0 < k2 := by rw [hk2]; positivity
  have lin := linear_growth (s := fun n => V (x m n)) k1p k2p n0 hn0
  -- so (x n - m)² / 4m - log n is bounded
  set C := 4 * m * (|log (k1 / 2)| + |log (2 * k2)|) with hC
  have bnd : ∀ᶠ n : ℕ in atTop, |(x m n - m) ^ 2 - 4 * m * log n| ≤ C := by
    filter_upwards [lin, eventually_gt_atTop 0] with n hn n0
    have np : (0:ℝ) < n := Nat.cast_pos.2 n0
    have l := log_le_log (mul_pos (half_pos k1p) np) hn.1
    have u := log_le_log (exp_pos _) hn.2
    simp only [hV, log_exp] at l u
    rw [log_mul (half_pos k1p).ne' np.ne'] at l
    rw [log_mul (by positivity) np.ne'] at u
    have m4 : (0:ℝ) < 4 * m := by linarith
    rw [le_div_iff₀ m4] at l
    rw [div_le_iff₀ m4] at u
    have a1 := neg_abs_le (log (k1 / 2))
    have a2 := le_abs_self (log (2 * k2))
    have a3 := abs_nonneg (log (k1 / 2))
    have a4 := abs_nonneg (log (2 * k2))
    rw [abs_le, hC]
    constructor <;> nlinarith
  have st : Tendsto (fun n : ℕ => 2 * √(m * log n)) atTop atTop := by
    refine Tendsto.const_mul_atTop two_pos (tendsto_sqrt_atTop.comp ?_)
    exact Tendsto.const_mul_atTop hm (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have lim : Tendsto (fun n : ℕ => x m n - m - 2 * √(m * log n)) atTop (𝓝 0) := by
    have l2 : Tendsto (fun n : ℕ => C / (2 * √(m * log n))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop st
    refine squeeze_zero_norm' ?_ l2
    filter_upwards [bnd, wt.eventually_ge_atTop 0, st.eventually_gt_atTop 0,
      eventually_gt_atTop 0] with n hn w0 s0 n0
    have ln : 0 ≤ m * log n := mul_nonneg hm.le (log_nonneg (by exact_mod_cast n0))
    have sq : (2 * √(m * log n)) ^ 2 = 4 * m * log n := by
      rw [mul_pow, sq_sqrt ln]; ring
    rw [Real.norm_eq_abs, le_div_iff₀ s0]
    refine le_trans ?_ hn
    rw [← sq, sq_sub_sq, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_of_nonneg (by linarith)]
    linarith
  have := lim.add_const m
  rw [zero_add] at this
  exact this.congr fun n => by ring

/-! ### Sharp order of the mistake probability -/

/-- replacing `n` by `n` divided by a power of `log n` costs nothing -/
lemma sqrt_log_stable {M : ℕ → ℕ} {C : ℝ} (hC : 0 < C)
    (hM : ∀ᶠ n : ℕ in atTop, (n:ℝ) ≤ C * log n * M n) (hle : ∀ n, M n ≤ n) :
    Tendsto (fun n : ℕ => √(log n) - √(log (M n))) atTop (𝓝 0) := by
  have lt : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have l1 : Tendsto (fun y : ℝ => log (C * y) / √y) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => log C / √y) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
    have h2 : Tendsto (fun y : ℝ => log y / √y) atTop (𝓝 0) := by
      have := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero
      exact this.congr fun y => by rw [sqrt_eq_rpow]
    have := h1.add h2
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [log_mul hC.ne' hy.ne', add_div]
  refine squeeze_zero' ?_ ?_ (l1.comp lt)
  · filter_upwards [hM, eventually_gt_atTop 1] with n hn n1
    have np : (0:ℝ) < n := by exact_mod_cast (zero_lt_one.trans n1)
    have Mp : (0:ℝ) < M n := by
      rcases Nat.eq_zero_or_pos (M n) with h | h
      · rw [h] at hn; simp at hn; omega
      · exact_mod_cast h
    exact sub_nonneg.2 (sqrt_le_sqrt (log_le_log Mp (by exact_mod_cast hle n)))
  · filter_upwards [hM, eventually_gt_atTop 1] with n hn n1
    have np : (0:ℝ) < n := by exact_mod_cast (zero_lt_one.trans n1)
    have ln : 0 < log n := log_pos (by exact_mod_cast n1)
    have Mp : (0:ℝ) < M n := by
      rcases Nat.eq_zero_or_pos (M n) with h | h
      · rw [h] at hn; simp at hn; omega
      · exact_mod_cast h
    have M1 : (1:ℝ) ≤ M n := by exact_mod_cast (Nat.cast_pos.1 Mp : 0 < M n)
    have lM : 0 ≤ log (M n) := log_nonneg M1
    have h1 := log_le_log np hn
    rw [log_mul (mul_pos hC ln).ne' Mp.ne'] at h1
    simp only [Function.comp]
    have s0 : 0 < √(log n) := sqrt_pos.2 ln
    rw [le_div_iff₀ s0]
    have s1 := sqrt_nonneg (log (M n))
    have s2 : √(log (M n)) ≤ √(log n) :=
      sqrt_le_sqrt (log_le_log Mp (by exact_mod_cast hle n))
    have e1 := sq_sqrt ln.le
    have e2 := sq_sqrt lM
    nlinarith [mul_nonneg s1 (sub_nonneg.2 s2)]

/-- **Sharp order**: `W n []` is of order `exp (-2 √(m log n))`. -/
theorem sharp_order : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ᶠ n : ℕ in atTop,
    C₁ * exp (-(2 * √(m * log n))) ≤ W m n [] ∧ W m n [] ≤ C₂ * exp (-(2 * √(m * log n))) := by
  have g0 := γ_pos hm
  have asy := x_asymp hm
  set N : ℕ → ℕ := fun n => ⌈x m n / γ m⌉₊ with hN
  set M : ℕ → ℕ := fun n => n / (2 * (N n + 1)) with hM
  have hMn : ∀ n, M n ≤ n := fun n => Nat.div_le_self _ _
  have lt : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- `N n = O(log n)`
  have Nbd : ∀ᶠ n : ℕ in atTop, (N n : ℝ) + 1 ≤ ((m + 2) / γ m + 2) * log n := by
    filter_upwards [asy.eventually (gt_mem_nhds (lt_add_one m)), lt.eventually_ge_atTop (m + 1),
      lt.eventually_ge_atTop 1] with n h1 h2 h3
    have h4 : √(m * log n) ≤ (m * log n + 1) / 2 := by
      have := sq_nonneg (√(m * log n) - 1)
      have s := sq_sqrt (mul_nonneg hm.le (zero_le_one.trans h3))
      nlinarith
    have h5 : x m n ≤ (m + 2) * log n := by nlinarith
    have h6 : (N n : ℝ) ≤ x m n / γ m + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg (x_nonneg hm n) g0.le)).le
    have h7 : x m n / γ m ≤ (m + 2) / γ m * log n := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h5 g0.le
    nlinarith
  set C := 4 * ((m + 2) / γ m + 2) with hC
  have Cpos : 0 < C := by
    have : 0 < (m + 2) / γ m := div_pos (by linarith) g0
    linarith
  have big : ∀ᶠ n : ℕ in atTop, 2 * (N n + 1) ≤ n := by
    have small : ∀ᶠ n : ℕ in atTop, C / 2 * log n ≤ n := by
      have := (isLittleO_log_id_atTop.def (c := 2 / C) (by positivity))
      filter_upwards [tendsto_natCast_atTop_atTop.eventually this, lt.eventually_ge_atTop 0]
        with n hn h0
      simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg h0, Nat.abs_cast] at hn
      have := mul_le_mul_of_nonneg_left hn (half_pos Cpos).le
      refine this.trans (le_of_eq ?_)
      field_simp
    filter_upwards [small, Nbd] with n h1 h2
    have : (2:ℝ) * (N n + 1) ≤ n := by nlinarith
    exact_mod_cast this
  have Mbd : ∀ᶠ n : ℕ in atTop, (n:ℝ) ≤ C * log n * M n := by
    filter_upwards [big, Nbd] with n h1 h2
    have d0 : 0 < 2 * (N n + 1) := by omega
    have q1 : 1 ≤ M n := (Nat.one_le_div_iff d0).2 h1
    have q2 : n < 2 * (N n + 1) * (M n + 1) := Nat.lt_mul_div_succ n d0
    have q3 : n ≤ 4 * (N n + 1) * M n := by nlinarith
    have q4 : (n:ℝ) ≤ 4 * (N n + 1) * M n := by exact_mod_cast q3
    refine q4.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    nlinarith
  have stab := sqrt_log_stable hm Cpos Mbd hMn
  have Mt : Tendsto M atTop atTop := by
    refine tendsto_atTop.2 fun K => ?_
    have small : ∀ᶠ n : ℕ in atTop, C * K * log n ≤ n := by
      have := (isLittleO_log_id_atTop.def (c := 1 / (C * K + 1)) (by positivity))
      filter_upwards [tendsto_natCast_atTop_atTop.eventually this, lt.eventually_ge_atTop 0]
        with n hn h0
      simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg h0, Nat.abs_cast] at hn
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hn
      nlinarith
    filter_upwards [small, Mbd, lt.eventually_gt_atTop 0] with n h1 h2 h3
    have : (K:ℝ) ≤ M n := by
      have h4 : C * log n * K ≤ C * log n * M n := by nlinarith
      exact le_of_mul_le_mul_left h4 (mul_pos Cpos h3)
    exact_mod_cast this
  -- `x (M n) - 2√(m log n) → m`
  have asyM : Tendsto (fun n => x m (M n) - 2 * √(m * log n)) atTop (𝓝 m) := by
    have h1 := asy.comp Mt
    have h2 := stab.const_mul (2 * √m)
    have h3 := h1.sub h2
    rw [mul_zero, sub_zero] at h3
    refine h3.congr fun n => ?_
    simp only [Function.comp, sqrt_mul hm.le]
    ring
  refine ⟨γ m * exp (-(m + 1)), 3 * exp (-(m - 1)), by positivity, by positivity, ?_⟩
  filter_upwards [asy.eventually (gt_mem_nhds (lt_add_one m)),
    asy.eventually (lt_mem_nhds (sub_one_lt m)),
    asyM.eventually (lt_mem_nhds (sub_one_lt m)), eventually_ge_atTop 1] with n h1 h2 h3 h4
  constructor
  · refine le_trans ?_ (lower hm n h4)
    rw [mul_assoc, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) g0.le
  · have hNM : N n * (M n + M n) ≤ n := by
      have h5 : 2 * (N n + 1) * M n ≤ n := Nat.mul_div_le _ _
      nlinarith
    refine (upper hm (M n) (N n) n hNM).trans ?_
    have h6 : (1 - γ m) ^ N n ≤ exp (-x m n) := by
      have h7 : 1 - γ m ≤ exp (-γ m) := by linarith [add_one_le_exp (-γ m)]
      refine (pow_le_pow_left₀ (sub_nonneg.2 (γ_le_one hm)) h7 _).trans ?_
      rw [← exp_nat_mul]
      refine exp_le_exp.2 ?_
      have h8 : x m n / γ m ≤ N n := Nat.le_ceil _
      rw [div_le_iff₀ g0] at h8
      linarith
    have e : exp (-(m - 1)) * exp (-(2 * √(m * log n))) =
        exp (-(m - 1) - 2 * √(m * log n)) := by
      rw [← exp_add]; ring_nf
    have h9 : exp (-x m n) ≤ exp (-(m - 1) - 2 * √(m * log n)) := exp_le_exp.2 (by linarith)
    have h10 : exp (-x m (M n)) ≤ exp (-(m - 1) - 2 * √(m * log n)) :=
      exp_le_exp.2 (by linarith)
    rw [mul_assoc, e]
    linarith

/-! ### The model on the space of signals -/

omit hm

variable (σ : ℝ)

/-- law of the i.i.d. signals in state `θ` -/
def law (θ : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ => gaussianReal θ (σ ^ 2).toNNReal

/-- actions taken by the first `n` Bayesian agents (most recent first): agent `n`
takes `+1` iff the public plus private log-likelihood ratio is positive -/
def hist (ω : ℕ → ℝ) : ℕ → List Bool
  | 0 => []
  | n + 1 => decide (0 < pub (2 / σ ^ 2) (hist ω n) + 2 * ω n / σ ^ 2) :: hist ω n

/-- signals that lead to action `c` at public log-likelihood ratio `y` -/
def S (y : ℝ) (c : Bool) : Set ℝ := {s | decide (0 < y + 2 * s / σ ^ 2) = c}

def cyl : List Bool → ℕ → Set ℝ
  | [] => fun _ => univ
  | c :: h => Function.update (cyl h) h.length (S σ (pub (2 / σ ^ 2) h) c)

lemma hist_length (ω : ℕ → ℝ) (n : ℕ) : (hist σ ω n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [hist, ih]

lemma cyl_ge (h : List Bool) (i : ℕ) (hi : h.length ≤ i) : cyl σ h i = univ := by
  induction h with
  | nil => rfl
  | cons c h ih =>
    simp only [List.length_cons] at hi
    rw [cyl, Function.update_of_ne (by omega), ih (by omega)]

lemma mem_cyl (ω : ℕ → ℝ) (h : List Bool) :
    hist σ ω h.length = h ↔ ω ∈ Set.pi (Finset.range h.length : Set ℕ) (cyl σ h) := by
  induction h with
  | nil => simp [hist]
  | cons c h ih =>
    have e : ω ∈ Set.pi (Finset.range (h.length+1) : Set ℕ) (cyl σ (c :: h)) ↔
        ω ∈ Set.pi (Finset.range h.length : Set ℕ) (cyl σ h)
          ∧ ω h.length ∈ S σ (pub (2 / σ ^ 2) h) c := by
      simp only [Set.mem_pi, Finset.coe_range, mem_Iio]
      constructor
      · intro H
        refine ⟨fun i hi => ?_, ?_⟩
        · have := H i (by omega)
          rwa [cyl, Function.update_of_ne (by omega)] at this
        · have := H h.length (by omega)
          rwa [cyl, Function.update_self] at this
      · rintro ⟨H1, H2⟩ i hi
        rw [cyl]
        by_cases hih : i = h.length
        · subst hih; rwa [Function.update_self]
        · rw [Function.update_of_ne hih]; exact H1 i (by omega)
    rw [List.length_cons, e, ← ih, hist, List.cons.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h2, ?_⟩
      rw [h2] at h1
      simpa [S] using h1
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1⟩
      rw [h1]
      simpa [S] using h2

lemma S_meas (y : ℝ) (c : Bool) : MeasurableSet (S σ y c) := by
  have : MeasurableSet {s : ℝ | 0 < y + 2 * s / σ ^ 2} :=
    measurableSet_lt measurable_const (by fun_prop)
  cases c
  · have e : S σ y false = {s : ℝ | 0 < y + 2 * s / σ ^ 2}ᶜ := by ext; simp [S]
    rw [e]; exact this.compl
  · have e : S σ y true = {s : ℝ | 0 < y + 2 * s / σ ^ 2} := by ext; simp [S]
    rw [e]; exact this

lemma cyl_meas (h : List Bool) (i : ℕ) : MeasurableSet (cyl σ h i) := by
  induction h with
  | nil => exact MeasurableSet.univ
  | cons c h ih =>
    rw [cyl]
    by_cases hi : i = h.length
    · subst hi; rw [Function.update_self]; exact S_meas σ _ _
    · rwa [Function.update_of_ne hi]

variable {σ} (hσ : 0 < σ)
include hσ

lemma m_pos : 0 < 2 / σ ^ 2 := by positivity

/-- one step: probability of action `+1` -/
lemma step_true (θ y : ℝ) :
    (gaussianReal θ (σ ^ 2).toNNReal).real (S σ y true)
      = F (2 / σ ^ 2) (-y - 2 / σ ^ 2 * θ) := by
  have hm := m_pos hσ
  set m := 2 / σ ^ 2 with hmd
  have h := gaussianReal_map_const_mul (μ := θ) (v := (σ ^ 2).toNNReal) m
  have ev : (NNReal.mk (m ^ 2) (sq_nonneg _)) * (σ ^ 2).toNNReal = v m := by
    apply NNReal.coe_injective
    rw [v_coe hm, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg σ)]
    show m ^ 2 * σ ^ 2 = 2 * m
    have : σ ≠ 0 := hσ.ne'
    rw [hmd]; field_simp
  erw [ev] at h
  rw [← shift hm (m * θ) (-y), ← h, map_measureReal_apply (by fun_prop) measurableSet_Ioi]
  congr 1
  ext s
  have e : 2 * s / σ ^ 2 = m * s := by rw [hmd]; ring
  simp only [S, decide_eq_true_eq, Set.mem_ofPred_eq, mem_preimage, mem_Ioi, e]
  constructor <;> intro <;> linarith

lemma step_false (θ y : ℝ) :
    (gaussianReal θ (σ ^ 2).toNNReal).real (S σ y false)
      = 1 - F (2 / σ ^ 2) (-y - 2 / σ ^ 2 * θ) := by
  have e : S σ y false = (S σ y true)ᶜ := by ext; simp [S]
  rw [e, probReal_compl_eq_one_sub (S_meas σ _ _), step_true hσ]

/-- the recursions `prob`, `probm` are the true probabilities of action histories -/
lemma law_hist (h : List Bool) :
    (law σ 1).real {ω | hist σ ω h.length = h} = prob (2 / σ ^ 2) h ∧
    (law σ (-1)).real {ω | hist σ ω h.length = h} = probm (2 / σ ^ 2) h := by
  have prod : ∀ θ : ℝ, (law σ θ).real {ω | hist σ ω h.length = h}
      = ∏ i ∈ Finset.range h.length,
          (gaussianReal θ (σ ^ 2).toNNReal).real (cyl σ h i) := by
    intro θ
    have e : {ω | hist σ ω h.length = h}
        = Set.pi (Finset.range h.length : Set ℕ) (cyl σ h) := by
      ext ω; exact mem_cyl σ ω h
    rw [e, law, measureReal_def, Measure.infinitePi_pi _ (fun i _ => cyl_meas σ h i),
      ENNReal.toReal_prod]
    rfl
  have rec' : ∀ (θ : ℝ) (c : Bool) (h : List Bool),
      ∏ i ∈ Finset.range (c :: h).length,
          (gaussianReal θ (σ ^ 2).toNNReal).real (cyl σ (c :: h) i)
      = (∏ i ∈ Finset.range h.length, (gaussianReal θ (σ ^ 2).toNNReal).real (cyl σ h i))
        * (gaussianReal θ (σ ^ 2).toNNReal).real (S σ (pub (2 / σ ^ 2) h) c) := by
    intro θ c h
    rw [List.length_cons, Finset.prod_range_succ, cyl, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.mem_range.1 hi).ne]
  rw [prod, prod]
  clear prod
  induction h with
  | nil => simp [prob, probm]
  | cons c h ih =>
    rw [rec', rec', ih.1, ih.2]
    have ea : ∀ y : ℝ, F (2 / σ ^ 2) (-y - 2 / σ ^ 2 * 1) = a (2 / σ ^ 2) y := by
      intro y; rw [a, mul_one]
    have eb : ∀ y : ℝ, F (2 / σ ^ 2) (-y - 2 / σ ^ 2 * -1) = b (2 / σ ^ 2) y := by
      intro y; rw [b, mul_neg_one, sub_neg_eq_add]
    cases c
    · rw [step_false hσ, step_false hσ, ea, eb]
      exact ⟨rfl, rfl⟩
    · rw [step_true hσ, step_true hσ, ea, eb]
      exact ⟨rfl, rfl⟩

lemma probm_eq (h : List Bool) :
    probm (2 / σ ^ 2) h = exp (-pub (2 / σ ^ 2) h) * prob (2 / σ ^ 2) h := by
  have hm := m_pos hσ
  set m := 2 / σ ^ 2
  induction h with
  | nil => simp [prob, probm, pub]
  | cons c h ih =>
    cases c
    · have h1 : 1 - b m (pub m h) = exp (-(-U m (-pub m h))) * exp (pub m h)
          * (1 - a m (pub m h)) := by
        rw [neg_neg, one_sub_b hm, one_sub_a hm, U, exp_add,
          exp_log (div_pos (a_pos hm _) (b_pos hm _)), exp_neg]
        have := (exp_pos (pub m h)).ne'
        have := (b_pos hm (-pub m h)).ne'
        field_simp
      simp only [prob, probm, pub]
      rw [ih, h1, exp_neg (pub m h)]
      have := (exp_pos (pub m h)).ne'
      field_simp
    · have h1 : b m (pub m h) = exp (-U m (pub m h)) * exp (pub m h) * a m (pub m h) := by
        rw [exp_U hm, exp_neg]
        have := (exp_pos (pub m h)).ne'
        have := (a_pos hm (pub m h)).ne'
        field_simp
      simp only [prob, probm, pub]
      rw [ih, h1, exp_neg (pub m h)]
      have := (exp_pos (pub m h)).ne'
      field_simp

lemma prob_pos (h : List Bool) : 0 < prob (2 / σ ^ 2) h := by
  have hm := m_pos hσ
  induction h with
  | nil => simp [prob]
  | cons c h ih =>
    cases c
    · exact mul_pos ih (sub_pos.2 (a_lt_one hm _))
    · exact mul_pos ih (a_pos hm _)

/-- `pub` is the Bayesian public log-likelihood ratio of the observed actions -/
theorem pub_is_bayes (h : List Bool) :
    pub (2 / σ ^ 2) h = log ((law σ 1).real {ω | hist σ ω h.length = h}
      / (law σ (-1)).real {ω | hist σ ω h.length = h}) := by
  obtain ⟨h1, h2⟩ := law_hist hσ h
  have p := prob_pos hσ h
  rw [h1, h2, probm_eq hσ, exp_neg, mul_comm, ← div_eq_mul_inv, div_div_cancel₀ p.ne', log_exp]

omit hσ in
/-- all histories of length `n` -/
def hists : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (hists n).image (List.cons true) ∪ (hists n).image (List.cons false)

omit hσ in
lemma mem_hists (n : ℕ) (h : List Bool) : h ∈ hists n ↔ h.length = n := by
  induction n generalizing h with
  | zero => simp [hists]
  | succ n ih =>
    cases h with
    | nil => simp [hists]
    | cons c h => cases c <;> simp [hists, ih]

omit hσ in
lemma sum_hists (f : List Bool → ℝ) (n : ℕ) :
    ∑ h ∈ hists (n+1), f h = ∑ h ∈ hists n, (f (true :: h) + f (false :: h)) := by
  rw [hists, Finset.sum_union, Finset.sum_image (by simp), Finset.sum_image (by simp),
    Finset.sum_add_distrib]
  rw [Finset.disjoint_left]
  simp only [Finset.mem_image, not_exists, not_and]
  rintro _ ⟨p, _, rfl⟩ q _ h
  simp at h

omit hσ in
lemma sum_prob (m : ℝ) (f : List Bool → ℝ) (n k : ℕ) :
    ∑ h ∈ hists (k + n), prob m h * f h = ∑ h ∈ hists k, prob m h * E m f n h := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [show k + (n+1) = (k+1) + n by omega, ih, sum_hists]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [prob, E]
    ring

omit hσ in
lemma hists_not (n : ℕ) (f : List Bool → ℝ) :
    ∑ h ∈ hists n, f (h.map not) = ∑ h ∈ hists n, f h := by
  have inv : ∀ h : List Bool, (h.map not).map not = h := by
    intro h
    induction h with
    | nil => rfl
    | cons c h ih => simp [ih]
  refine Finset.sum_bij' (fun h _ => h.map not) (fun h _ => h.map not) ?_ ?_ ?_ ?_ ?_
  · intro h hh; simpa [mem_hists] using hh
  · intro h hh; simpa [mem_hists] using hh
  · intro h _; exact inv h
  · intro h _; exact inv h
  · intro h _; rfl

/-- probability that agent `n` takes the wrong action (uniform prior) -/
def mistake (σ : ℝ) (n : ℕ) : ℝ :=
  ((law σ 1).real {ω | (hist σ ω n).head? = some false}
    + (law σ (-1)).real {ω | (hist σ ω n).head? = some true}) / 2

lemma event_sum (θ : ℝ) (n : ℕ) (c : Bool) :
    (law σ θ).real {ω | (hist σ ω n).head? = some c}
      = ∑ h ∈ (hists n).filter (fun h => h.head? = some c),
          (law σ θ).real {ω | hist σ ω h.length = h} := by
  have : IsProbabilityMeasure (law σ θ) := by unfold law; infer_instance
  have e : {ω | (hist σ ω n).head? = some c}
      = ⋃ h ∈ (hists n).filter (fun h => h.head? = some c), {ω | hist σ ω h.length = h} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_iUnion, Finset.mem_filter, mem_hists, exists_prop]
    constructor
    · intro H
      refine ⟨hist σ ω n, ⟨hist_length σ ω n, H⟩, ?_⟩
      rw [hist_length]
    · rintro ⟨h, ⟨hl, hc⟩, H⟩
      rw [hl] at H
      rwa [H]
  rw [e, measureReal_biUnion_finset]
  · intro p hp q hq hpq
    refine Set.disjoint_left.2 fun ω (h1 : _ = p) (h2 : _ = q) => hpq ?_
    have lp := (mem_hists n p).1 (Finset.mem_filter.1 hp).1
    have lq := (mem_hists n q).1 (Finset.mem_filter.1 hq).1
    rw [lp] at h1; rw [lq] at h2
    rw [← h1, ← h2]
  · intro h _
    have e : {ω | hist σ ω h.length = h}
        = Set.pi (Finset.range h.length : Set ℕ) (cyl σ h) := by
      ext ω; exact mem_cyl σ ω h
    rw [e]
    exact MeasurableSet.pi (Finset.range h.length).countable_toSet fun i _ => cyl_meas σ h i

lemma mistake_eq (n : ℕ) : mistake σ n = W (2 / σ ^ 2) n [] := by
  set m := 2 / σ ^ 2 with hmd
  have W1 : ∑ h ∈ hists n, prob m h * wrong h = W m n [] := by
    have := sum_prob m wrong n 0
    rw [zero_add] at this
    rw [this]
    simp [hists, prob, W]
  have p1 : (law σ 1).real {ω | (hist σ ω n).head? = some false} = W m n [] := by
    rw [event_sum hσ, ← W1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [(law_hist hσ h).1, ← hmd]
    simp [wrong]
  have p2 : (law σ (-1)).real {ω | (hist σ ω n).head? = some true} = W m n [] := by
    rw [event_sum hσ, ← W1, Finset.sum_filter, ← hists_not n]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hm := m_pos hσ
    rw [← hmd] at hm
    have flip : ∀ h, probm m (h.map not) = prob m h := by
      intro h
      induction h with
      | nil => rfl
      | cons c h ih =>
        cases c
        · simp only [List.map_cons, Bool.not_false, probm, prob, ih, pub_not hm, one_sub_a hm]
        · simp only [List.map_cons, Bool.not_true, probm, prob, ih, pub_not hm, one_sub_b hm,
            neg_neg]
    rw [(law_hist hσ _).2, ← hmd, flip]
    cases h with
    | nil => simp [wrong]
    | cons c h => cases c <;> simp [wrong]
  rw [mistake, p1, p2]
  ring

/-- **Main theorem.** With Gaussian signals of variance `σ²` the probability that
agent `t` acts wrongly is of exact order `exp (-(2√2/σ) √(log t))`. -/
theorem mistake_order : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ᶠ t : ℕ in atTop,
    C₁ * exp (-(2 * √2 / σ * √(log t))) ≤ mistake σ t ∧
    mistake σ t ≤ C₂ * exp (-(2 * √2 / σ * √(log t))) := by
  obtain ⟨C₁, C₂, h1, h2, h⟩ := sharp_order (m_pos hσ)
  refine ⟨C₁, C₂, h1, h2, h.mono fun t ht => ?_⟩
  have e : 2 * √(2 / σ ^ 2 * log t) = 2 * √2 / σ * √(log t) := by
    rw [sqrt_mul (m_pos hσ).le, sqrt_div (by norm_num : (0:ℝ) ≤ 2), sqrt_sq hσ.le]
    ring
  rw [mistake_eq hσ, ← e]
  exact ht

/-- **No polynomial upper bound exists**: `t^r · mistake → ∞` for every `r > 0`. -/
theorem no_polynomial_bound (r : ℝ) (hr : 0 < r) :
    Tendsto (fun t : ℕ => (t:ℝ) ^ r * mistake σ t) atTop atTop := by
  obtain ⟨C₁, _, h1, _, h⟩ := mistake_order hσ
  set k := 2 * √2 / σ with hk
  have kpos : 0 < k := by rw [hk]; positivity
  have lt : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have g : Tendsto (fun n : ℕ => C₁ * exp (r / 2 * log n)) atTop atTop :=
    Tendsto.const_mul_atTop h1 (tendsto_exp_atTop.comp
      (Tendsto.const_mul_atTop (half_pos hr) lt))
  refine tendsto_atTop_mono' atTop ?_ g
  filter_upwards [h, lt.eventually_ge_atTop ((2 * k / r) ^ 2), eventually_gt_atTop 0]
    with t ht hl t0
  have tp : (0:ℝ) < t := Nat.cast_pos.2 t0
  have l0 : 0 ≤ log t := (sq_nonneg _).trans hl
  have s1 : 2 * k / r ≤ √(log t) := by
    have := sqrt_le_sqrt hl
    rwa [sqrt_sq (by positivity)] at this
  rw [div_le_iff₀ hr] at s1
  have s2 := sq_sqrt l0
  have key : k * √(log t) ≤ r / 2 * log t := by
    nlinarith [sqrt_nonneg (log t)]
  rw [rpow_def_of_pos tp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht.1 (exp_pos _).le)
  rw [mul_left_comm, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) h1.le
  nlinarith

end

end SocialLearning

#print axioms SocialLearning.mistake_order
#print axioms SocialLearning.no_polynomial_bound
#print axioms SocialLearning.pub_is_bayes
