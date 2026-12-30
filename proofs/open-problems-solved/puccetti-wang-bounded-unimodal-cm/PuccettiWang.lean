import Mathlib

/-!
# Complete mixability of bounded unimodal distributions (n = 3)

Formalisation of the results of the package `puccetti-wang-cm` (PROOF.md).
See STATEMENT.md for the mapping between claims and theorems.
-/

set_option linter.style.header false
set_option linter.unusedVariables false
set_option linter.deprecated false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace PuccettiWang

/-! ## 1. The dual witness `Phi_{a,b,L}` and Lemma 1 -/

/-- The piecewise-linear profile of PROOF.md, Lemma 1. -/
noncomputable def Phi (a b L v : ℝ) : ℝ :=
  if v ≤ -2 * b - L then -1
  else if v < -2 * b then 2 + (3 / L) * (v + 2 * b)
  else if v ≤ -2 * a then 2
  else if v < a then -v / a
  else if v ≤ b then -1
  else if v < b + L then -1 + (3 / L) * (v - b)
  else 2

/-- Clamp to `[-1, 2]`. -/
noncomputable def clamp (y : ℝ) : ℝ := max (-1) (min 2 y)

lemma clamp_of_le {y : ℝ} (h : y ≤ -1) : clamp y = -1 := by
  unfold clamp; exact max_eq_left ((min_le_right _ _).trans h)
lemma clamp_of_ge {y : ℝ} (h : 2 ≤ y) : clamp y = 2 := by
  unfold clamp; rw [min_eq_left h]; norm_num
lemma clamp_of_mem {y : ℝ} (h1 : -1 ≤ y) (h2 : y ≤ 2) : clamp y = y := by
  unfold clamp; rw [min_eq_right h2, max_eq_right h1]
lemma neg_one_le_clamp (y : ℝ) : -1 ≤ clamp y := le_max_left _ _
lemma clamp_le_two (y : ℝ) : clamp y ≤ 2 := max_le (by norm_num) (min_le_left _ _)

noncomputable def PhiAlt (a b L v : ℝ) : ℝ :=
  if v ≤ -2 * a then clamp (2 + (3 / L) * (v + 2 * b))
  else if v ≤ a then -v / a
  else clamp (-1 + (3 / L) * (v - b))

section Phi

variable {a b L : ℝ}

lemma Phi_eq_alt (ha : 0 < a) (hab : a ≤ b) (hL : 0 < L) (v : ℝ) :
    Phi a b L v = PhiAlt a b L v := by
  have hk : (0:ℝ) < 3 / L := by positivity
  have hkL : 3 / L * L = 3 := by field_simp
  unfold Phi PhiAlt
  by_cases h1 : v ≤ -2 * b - L
  · have h2a : v ≤ -2 * a := by linarith
    rw [if_pos h1, if_pos h2a, clamp_of_le]
    nlinarith [mul_le_mul_of_nonneg_left (show v + 2 * b ≤ -L by linarith) hk.le]
  rw [if_neg h1]
  rw [not_le] at h1
  by_cases h2 : v < -2 * b
  · have h2a : v ≤ -2 * a := by linarith
    rw [if_pos h2, if_pos h2a, clamp_of_mem]
    · nlinarith [mul_le_mul_of_nonneg_left (show -L ≤ v + 2 * b by linarith) hk.le]
    · nlinarith [mul_nonneg hk.le (show 0 ≤ -(v + 2 * b) by linarith)]
  rw [if_neg h2]
  rw [not_lt] at h2
  by_cases h3 : v ≤ -2 * a
  · rw [if_pos h3, if_pos h3, clamp_of_ge]
    nlinarith [mul_nonneg hk.le (show 0 ≤ v + 2 * b by linarith)]
  rw [if_neg h3, if_neg h3]
  rw [not_le] at h3
  by_cases h4 : v < a
  · rw [if_pos h4, if_pos h4.le]
  rw [if_neg h4]
  rw [not_lt] at h4
  by_cases h5 : v ≤ a
  · have : v = a := le_antisymm h5 h4
    subst this
    rw [if_pos hab, if_pos le_rfl]
    field_simp
  rw [if_neg h5]
  rw [not_le] at h5
  by_cases h6 : v ≤ b
  · rw [if_pos h6, clamp_of_le]
    nlinarith [mul_nonneg hk.le (show 0 ≤ b - v by linarith)]
  rw [if_neg h6]
  rw [not_le] at h6
  by_cases h7 : v < b + L
  · rw [if_pos h7, clamp_of_mem]
    · nlinarith [mul_nonneg hk.le (show 0 ≤ v - b by linarith)]
    · nlinarith [mul_le_mul_of_nonneg_left (show v - b ≤ L by linarith) hk.le]
  · rw [if_neg h7, clamp_of_ge]
    rw [not_lt] at h7
    nlinarith [mul_le_mul_of_nonneg_left (show L ≤ v - b by linarith) hk.le]

/-! ### The seven linear pieces -/

variable (ha : 0 < a) (hab : a ≤ b) (hL : 0 < L)
include ha hab hL

lemma Phi_left {v : ℝ} (h : v ≤ -2 * a) : Phi a b L v = clamp (2 + (3 / L) * (v + 2 * b)) := by
  rw [Phi_eq_alt ha hab hL, PhiAlt, if_pos h]

lemma Phi_mid {v : ℝ} (h1 : -2 * a ≤ v) (h2 : v ≤ a) : Phi a b L v = -v / a := by
  rw [Phi_eq_alt ha hab hL, PhiAlt]
  by_cases h : v ≤ -2 * a
  · have : v = -2 * a := le_antisymm h h1
    rw [if_pos h, this, clamp_of_ge]
    · field_simp
    · have : 0 ≤ 3 / L * (-2 * a + 2 * b) := mul_nonneg (by positivity) (by linarith)
      linarith
  · rw [if_neg h, if_pos h2]

lemma Phi_right {v : ℝ} (h : a ≤ v) : Phi a b L v = clamp (-1 + (3 / L) * (v - b)) := by
  rw [Phi_eq_alt ha hab hL, PhiAlt, if_neg (by intro h'; linarith)]
  by_cases h2 : v ≤ a
  · have : v = a := le_antisymm h2 h
    rw [if_pos h2, this, clamp_of_le]
    · field_simp
    · have : 0 ≤ 3 / L * (b - a) := mul_nonneg (by positivity) (by linarith)
      linarith
  · rw [if_neg h2]

lemma Phi_r1 {v : ℝ} (h : v ≤ -2 * b - L) : Phi a b L v = -1 := by
  rw [Phi, if_pos h]

lemma Phi_r2 {v : ℝ} (h1 : -2 * b - L ≤ v) (h2 : v ≤ -2 * b) :
    Phi a b L v = 2 + (3 / L) * (v + 2 * b) := by
  have hk : (0:ℝ) < 3 / L := by positivity
  have hkL : 3 / L * L = 3 := by field_simp
  rw [Phi_left ha hab hL (by linarith), clamp_of_mem]
  · nlinarith [mul_le_mul_of_nonneg_left (show -L ≤ v + 2 * b by linarith) hk.le]
  · nlinarith [mul_nonneg hk.le (show 0 ≤ -(v + 2 * b) by linarith)]

lemma Phi_r3 {v : ℝ} (h1 : -2 * b ≤ v) (h2 : v ≤ -2 * a) : Phi a b L v = 2 := by
  rw [Phi_left ha hab hL h2, clamp_of_ge]
  have : 0 ≤ 3 / L * (v + 2 * b) := mul_nonneg (by positivity) (by linarith)
  linarith

lemma Phi_r5 {v : ℝ} (h1 : a ≤ v) (h2 : v ≤ b) : Phi a b L v = -1 := by
  rw [Phi_right ha hab hL h1, clamp_of_le]
  have : 0 ≤ 3 / L * (b - v) := mul_nonneg (by positivity) (by linarith)
  linarith

lemma Phi_r6 {v : ℝ} (h1 : b ≤ v) (h2 : v ≤ b + L) : Phi a b L v = -1 + (3 / L) * (v - b) := by
  have hk : (0:ℝ) < 3 / L := by positivity
  have hkL : 3 / L * L = 3 := by field_simp
  rw [Phi_right ha hab hL (by linarith), clamp_of_mem]
  · nlinarith [mul_nonneg hk.le (show 0 ≤ v - b by linarith)]
  · nlinarith [mul_le_mul_of_nonneg_left (show v - b ≤ L by linarith) hk.le]

lemma Phi_r7 {v : ℝ} (h : b + L ≤ v) : Phi a b L v = 2 := by
  have hk : (0:ℝ) < 3 / L := by positivity
  have hkL : 3 / L * L = 3 := by field_simp
  rw [Phi_right ha hab hL (by linarith), clamp_of_ge]
  nlinarith [mul_le_mul_of_nonneg_left (show L ≤ v - b by linarith) hk.le]

lemma neg_one_le_Phi (v : ℝ) : -1 ≤ Phi a b L v := by
  rcases le_or_gt v (-2 * a) with h | h
  · rw [Phi_left ha hab hL h]; exact neg_one_le_clamp _
  rcases le_or_gt v a with h' | h'
  · rw [Phi_mid ha hab hL h.le h', le_div_iff₀ ha]; linarith
  · rw [Phi_right ha hab hL h'.le]; exact neg_one_le_clamp _

lemma Phi_le_two (v : ℝ) : Phi a b L v ≤ 2 := by
  rcases le_or_gt v (-2 * a) with h | h
  · rw [Phi_left ha hab hL h]; exact clamp_le_two _
  rcases le_or_gt v a with h' | h'
  · rw [Phi_mid ha hab hL h.le h', div_le_iff₀ ha]; linarith
  · rw [Phi_right ha hab hL h'.le]; exact clamp_le_two _

lemma norm_Phi_le (v : ℝ) : ‖Phi a b L v‖ ≤ 2 := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_one_le_Phi ha hab hL v], Phi_le_two ha hab hL v⟩

/-- `Phi` is continuous. -/
lemma continuous_Phi : Continuous (Phi a b L) := by
  have h : Phi a b L = PhiAlt a b L := funext (Phi_eq_alt ha hab hL)
  rw [h]
  have hc : ∀ f : ℝ → ℝ, Continuous f → Continuous fun v => clamp (f v) := fun f hf => by
    unfold clamp; fun_prop
  unfold PhiAlt
  refine Continuous.if_le (hc _ (by fun_prop)) ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le (by fun_prop) (hc _ (by fun_prop)) continuous_id continuous_const ?_
    intro v hv
    have hv : v = a := hv
    rw [hv, clamp_of_le]
    · field_simp
    · have : 0 ≤ 3 / L * (b - a) := mul_nonneg (by positivity) (by linarith)
      linarith
  · intro v hv
    have hv : v = -2 * a := hv
    rw [if_pos (by rw [hv]; linarith), hv, clamp_of_ge]
    · field_simp
    · have : 0 ≤ 3 / L * (-2 * a + 2 * b) := mul_nonneg (by positivity) (by linarith)
      linarith

lemma neg_div_le_Phi {v : ℝ} (h : -2 * a ≤ v) : -v / a ≤ Phi a b L v := by
  rcases le_or_gt v a with h' | h'
  · rw [Phi_mid ha hab hL h h']
  · have h1 : -v / a ≤ -1 := by rw [div_le_iff₀ ha]; linarith
    exact h1.trans (neg_one_le_Phi ha hab hL v)

lemma lemma1_ordered {v1 v2 v3 : ℝ} (h12 : v1 ≤ v2) (h23 : v2 ≤ v3) (hs : v1 + v2 + v3 = 0) :
    0 ≤ Phi a b L v1 + Phi a b L v2 + Phi a b L v3 := by
  have hk : (0:ℝ) < 3 / L := by positivity
  have hkL : 3 / L * L = 3 := by field_simp
  have m1 := neg_one_le_Phi ha hab hL v1
  have m2 := neg_one_le_Phi ha hab hL v2
  have m3 := neg_one_le_Phi ha hab hL v3
  by_cases c1 : -2 * a ≤ v1
  · have e1 := neg_div_le_Phi ha hab hL c1
    have e2 := neg_div_le_Phi ha hab hL (c1.trans h12)
    have e3 := neg_div_le_Phi ha hab hL (c1.trans (h12.trans h23))
    have : -v1 / a + -v2 / a + -v3 / a = 0 := by
      rw [← add_div, ← add_div, div_eq_zero_iff]; left; linarith
    linarith
  rw [not_le] at c1
  by_cases c2 : -2 * b ≤ v1
  · have : Phi a b L v1 = 2 := Phi_r3 ha hab hL c2 c1.le
    linarith
  rw [not_le] at c2
  have h3 : b < v3 := by linarith
  have e1 := Phi_left ha hab hL c1.le
  have e3 := Phi_right ha hab hL (show a ≤ v3 by linarith)
  have l1 : min 2 (2 + 3 / L * (v1 + 2 * b)) ≤ Phi a b L v1 := by rw [e1]; exact le_max_right _ _
  have hX1 : 2 + 3 / L * (v1 + 2 * b) ≤ 2 := by
    nlinarith [mul_nonneg hk.le (show 0 ≤ -(v1 + 2 * b) by linarith)]
  rw [min_eq_right hX1] at l1
  have l3 : min 2 (-1 + 3 / L * (v3 - b)) ≤ Phi a b L v3 := by rw [e3]; exact le_max_right _ _
  rcases le_total 2 (-1 + 3 / L * (v3 - b)) with d3 | d3
  · rw [min_eq_left d3] at l3; linarith
  rw [min_eq_right d3] at l3
  by_cases c3 : v2 ≤ b
  · have : 0 ≤ 3 / L * (b - v2) := mul_nonneg hk.le (by linarith)
    have hv : v2 = -v1 - v3 := by linarith
    rw [hv] at this
    nlinarith
  rw [not_le] at c3
  have e2 := Phi_right ha hab hL (show a ≤ v2 by linarith)
  have l2 : min 2 (-1 + 3 / L * (v2 - b)) ≤ Phi a b L v2 := by rw [e2]; exact le_max_right _ _
  rcases le_total 2 (-1 + 3 / L * (v2 - b)) with d2 | d2
  · rw [min_eq_left d2] at l2; linarith
  rw [min_eq_right d2] at l2
  have hv : 3 / L * (v3 - b) = 3 / L * (-v1 - v2 - b) := by
    rw [show v3 = -v1 - v2 by linarith]
  have e4 : 3 / L * (-v1 - v2 - b) + 3 / L * (v2 - b) = -(3 / L * (v1 + 2 * b)) := by ring
  linarith

/-- **Lemma 1.** -/
theorem lemma1 {v1 v2 v3 : ℝ} (hs : v1 + v2 + v3 = 0) :
    0 ≤ Phi a b L v1 + Phi a b L v2 + Phi a b L v3 := by
  have key := fun {x y z : ℝ} (h1 : x ≤ y) (h2 : y ≤ z) (h : x + y + z = 0) =>
    lemma1_ordered ha hab hL h1 h2 h
  rcases le_total v1 v2 with h12 | h12 <;> rcases le_total v2 v3 with h23 | h23 <;>
    rcases le_total v1 v3 with h13 | h13
  all_goals first
    | linarith [key (x := v1) (y := v2) (z := v3) (by linarith) (by linarith) (by linarith)]
    | linarith [key (x := v1) (y := v3) (z := v2) (by linarith) (by linarith) (by linarith)]
    | linarith [key (x := v2) (y := v1) (z := v3) (by linarith) (by linarith) (by linarith)]
    | linarith [key (x := v2) (y := v3) (z := v1) (by linarith) (by linarith) (by linarith)]
    | linarith [key (x := v3) (y := v1) (z := v2) (by linarith) (by linarith) (by linarith)]
    | linarith [key (x := v3) (y := v2) (z := v1) (by linarith) (by linarith) (by linarith)]

end Phi

/-! ## 2. Complete mixability for n = 3 -/

/-- `ν` has a coupling of three copies whose sum is a.s. equal to `c`. -/
def CM3At (ν : Measure ℝ) (c : ℝ) : Prop :=
  ∃ π : Measure (ℝ × ℝ × ℝ), IsProbabilityMeasure π ∧
    π.map (fun x => x.1) = ν ∧ π.map (fun x => x.2.1) = ν ∧ π.map (fun x => x.2.2) = ν ∧
    ∀ᵐ x ∂π, x.1 + x.2.1 + x.2.2 = c

/-- 3-complete mixability. -/
def CM3 (ν : Measure ℝ) : Prop := ∃ c, CM3At ν c

/-- The definition is the usual one with random variables. -/
theorem cm3_iff_randomVariables (ν : Measure ℝ) :
    CM3 ν ↔ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X1 X2 X3 : Ω → ℝ) (c : ℝ),
      IsProbabilityMeasure P ∧ Measurable X1 ∧ Measurable X2 ∧ Measurable X3 ∧
      P.map X1 = ν ∧ P.map X2 = ν ∧ P.map X3 = ν ∧ ∀ᵐ ω ∂P, X1 ω + X2 ω + X3 ω = c := by
  constructor
  · rintro ⟨c, π, hπ, h1, h2, h3, hs⟩
    exact ⟨ℝ × ℝ × ℝ, inferInstance, π, _, _, _, c, hπ, measurable_fst,
      measurable_snd.fst, measurable_snd.snd, h1, h2, h3, hs⟩
  · rintro ⟨Ω, _, P, X1, X2, X3, c, hP, m1, m2, m3, h1, h2, h3, hs⟩
    have hm : Measurable fun ω => (X1 ω, X2 ω, X3 ω) := m1.prodMk (m2.prodMk m3)
    refine ⟨c, P.map fun ω => (X1 ω, X2 ω, X3 ω), inferInstance,
      ?_, ?_, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst hm]; exact h1
    · rw [Measure.map_map measurable_snd.fst hm]; exact h2
    · rw [Measure.map_map measurable_snd.snd hm]; exact h3
    · rw [ae_map_iff hm.aemeasurable]
      · exact hs
      · exact measurableSet_eq_fun (by fun_prop) measurable_const

lemma CM3At.isProb {ν : Measure ℝ} {c : ℝ} (h : CM3At ν c) : IsProbabilityMeasure ν := by
  obtain ⟨π, hπ, h1, -⟩ := h
  rw [← h1]; exact inferInstance

/-- Integrating a function over the three marginals. -/
lemma CM3At.integral_dual {ν : Measure ℝ} {c : ℝ} (h : CM3At ν c) {φ : ℝ → ℝ}
    (hi : Integrable φ ν) (hpos : ∀ x y z, x + y + z = c → 0 ≤ φ x + φ y + φ z) :
    0 ≤ ∫ x, φ x ∂ν := by
  obtain ⟨π, hπ, h1, h2, h3, hs⟩ := h
  have key : ∀ g : ℝ × ℝ × ℝ → ℝ, Measurable g → π.map g = ν →
      Integrable (fun x => φ (g x)) π ∧ ∫ x, φ (g x) ∂π = ∫ x, φ x ∂ν := by
    intro g hg hm
    have hi' : Integrable φ (π.map g) := by rwa [hm]
    refine ⟨hi'.comp_measurable hg, ?_⟩
    rw [← integral_map hg.aemeasurable hi'.aestronglyMeasurable, hm]
  have k1 := key _ measurable_fst h1
  have k2 := key _ measurable_snd.fst h2
  have k3 := key _ measurable_snd.snd h3
  have : 0 ≤ ∫ x, (φ x.1 + φ x.2.1 + φ x.2.2) ∂π := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hs] with x hx using hpos _ _ _ hx
  rw [integral_add, integral_add, k1.2, k2.2, k3.2] at this
  · linarith
  · exact k1.1
  · exact k2.1
  · exact k1.1.add k2.1
  · exact k3.1

/-- The mixing centre is three times the mean. -/
lemma CM3At.center {ν : Measure ℝ} {c : ℝ} (h : CM3At ν c) (hi : Integrable (fun x => x) ν) :
    c = 3 * ∫ x, x ∂ν := by
  have hp := h.isProb
  have h1 : 0 ≤ ∫ x, (x - c / 3) ∂ν :=
    h.integral_dual (hi.sub (integrable_const _)) (fun x y z hs => by linarith)
  have h2 : 0 ≤ ∫ x, (c / 3 - x) ∂ν :=
    h.integral_dual ((integrable_const _).sub hi) (fun x y z hs => by linarith)
  rw [integral_sub hi (integrable_const _)] at h1
  rw [integral_sub (integrable_const _) hi] at h2
  simp at h1 h2
  linarith

lemma integrable_of_bounded {ν : Measure ℝ} [IsFiniteMeasure ν] {φ : ℝ → ℝ} (hm : Measurable φ)
    {C : ℝ} (hb : ∀ x, ‖φ x‖ ≤ C) : Integrable φ ν :=
  Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ hb)

lemma integrable_Phi_comp {ν : Measure ℝ} [IsFiniteMeasure ν] {a b L : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hL : 0 < L) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun x => Phi a b L (g x)) ν :=
  integrable_of_bounded ((continuous_Phi ha hab hL).comp hg).measurable
    (fun x => norm_Phi_le ha hab hL _)

/-- **Corollary 1.** -/
theorem corollary1 {ν : Measure ℝ} (h : CM3 ν) (hi : Integrable (fun x => x) ν)
    {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b) (hL : 0 < L) :
    0 ≤ ∫ x, Phi a b L (x - ∫ y, y ∂ν) ∂ν ∧ 0 ≤ ∫ x, Phi a b L ((∫ y, y ∂ν) - x) ∂ν := by
  obtain ⟨c, hc⟩ := h
  have hp := hc.isProb
  have hcen := hc.center hi
  refine ⟨hc.integral_dual (integrable_Phi_comp ha hab hL (by fun_prop)) ?_,
    hc.integral_dual (integrable_Phi_comp ha hab hL (by fun_prop)) ?_⟩
  · intro x y z hs; exact lemma1 ha hab hL (by linarith)
  · intro x y z hs; exact lemma1 ha hab hL (by linarith)

/-- Corollary 1 in the wording with a random variable `X` of finite mean. -/
theorem corollary1_randomVariable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) (hi : Integrable X P)
    (h : CM3 (P.map X)) {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b) (hL : 0 < L) :
    0 ≤ ∫ ω, Phi a b L (X ω - ∫ ω, X ω ∂P) ∂P ∧
      0 ≤ ∫ ω, Phi a b L ((∫ ω, X ω ∂P) - X ω) ∂P := by
  have hi' : Integrable (fun x => x) (P.map X) := by
    exact (integrable_map_measure (g := fun x : ℝ => x) measurable_id.aestronglyMeasurable
      hX.aemeasurable).mpr hi
  have hm : ∫ y, y ∂(P.map X) = ∫ ω, X ω ∂P :=
    integral_map hX.aemeasurable aestronglyMeasurable_id
  have h1 := corollary1 h hi' ha hab hL
  rw [hm] at h1
  have hc := continuous_Phi ha hab hL
  rw [integral_map hX.aemeasurable, integral_map hX.aemeasurable] at h1
  · exact h1
  · exact (hc.comp (by fun_prop : Continuous fun x : ℝ => (∫ ω, X ω ∂P) - x)).aestronglyMeasurable
  · exact (hc.comp (by fun_prop : Continuous fun x : ℝ => x - ∫ ω, X ω ∂P)).aestronglyMeasurable

/-! ### The elementary interval bound -/

/-- The step-function dual witness of PROOF.md section 3: `P(A) - P(B) ≤ 1/3`. -/
theorem interval_bound {ν : Measure ℝ} {c s t : ℝ} (h : CM3At ν c)
    (hd : Disjoint (Icc s t) (Icc (c - 2 * t) (c - 2 * s))) :
    ν.real (Icc s t) - ν.real (Icc (c - 2 * t) (c - 2 * s)) ≤ 1 / 3 := by
  have hp := h.isProb
  set A := Icc s t with hA
  set B := Icc (c - 2 * t) (c - 2 * s) with hB
  have iA : Integrable (A.indicator (fun _ => (1:ℝ))) ν :=
    (integrable_const _).indicator measurableSet_Icc
  have iB : Integrable (B.indicator (fun _ => (1:ℝ))) ν :=
    (integrable_const _).indicator measurableSet_Icc
  set φ : ℝ → ℝ := fun x => (1 / 3 - A.indicator (fun _ => 1) x) + B.indicator (fun _ => 1) x
    with hφ
  have i1 : Integrable (fun x => 1 / 3 - A.indicator (fun _ => (1:ℝ)) x) ν :=
    (integrable_const _).sub iA
  have key : 0 ≤ ∫ x, φ x ∂ν := by
    refine h.integral_dual (i1.add iB) ?_
    intro x y z hs
    have third : ∀ u v w : ℝ, u + v + w = c → u ∈ A → v ∈ A → w ∈ B := by
      intro u v w huvw hu hv
      rw [hA, mem_Icc] at hu hv
      rw [hB, mem_Icc]; constructor <;> linarith
    have no : ∀ w, w ∈ A → w ∉ B := fun w hw => disjoint_left.mp hd hw
    have hz : x ∈ A → y ∈ A → z ∈ B := third x y z hs
    have hy : x ∈ A → z ∈ A → y ∈ B := third x z y (by linarith)
    have hx : y ∈ A → z ∈ A → x ∈ B := third y z x (by linarith)
    by_cases ax : x ∈ A <;> by_cases ay : y ∈ A <;> by_cases az : z ∈ A
    · exact absurd (hz ax ay) (no z az)
    all_goals
      simp only [hφ, indicator_apply]
      split_ifs <;> first | (norm_num; done) | (exfalso; tauto)
  simp only [hφ] at key
  rw [integral_add i1 iB, integral_sub (integrable_const _) iA,
    integral_indicator_const _ measurableSet_Icc, integral_indicator_const _ measurableSet_Icc]
    at key
  simp at key
  linarith

/-! ### Operations on couplings -/

/-- Symmetrisation of a triple with constant sum over the three cyclic permutations. -/
lemma cm3At_symmetrise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y Z : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) {c : ℝ}
    (hs : ∀ᵐ ω ∂P, X ω + Y ω + Z ω = c) :
    CM3At ((3:ℝ≥0∞)⁻¹ • (P.map X + P.map Y + P.map Z)) c := by
  have m1 : Measurable fun ω => (X ω, Y ω, Z ω) := hX.prodMk (hY.prodMk hZ)
  have m2 : Measurable fun ω => (Y ω, Z ω, X ω) := hY.prodMk (hZ.prodMk hX)
  have m3 : Measurable fun ω => (Z ω, X ω, Y ω) := hZ.prodMk (hX.prodMk hY)
  have h3 : (3:ℝ≥0∞)⁻¹ * 3 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  refine ⟨(3:ℝ≥0∞)⁻¹ • (P.map (fun ω => (X ω, Y ω, Z ω)) + P.map (fun ω => (Y ω, Z ω, X ω))
    + P.map (fun ω => (Z ω, X ω, Y ω))), ⟨?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
    rw [show (1:ℝ≥0∞) + 1 + 1 = 3 by norm_num, h3]
  · rw [Measure.map_smul, Measure.map_add _ _ measurable_fst, Measure.map_add _ _ measurable_fst,
      Measure.map_map measurable_fst m1, Measure.map_map measurable_fst m2,
      Measure.map_map measurable_fst m3]
    rfl
    all_goals exact Measurable.aemeasurable (by fun_prop)
  · rw [Measure.map_smul, Measure.map_add _ _ measurable_snd.fst,
      Measure.map_add _ _ measurable_snd.fst, Measure.map_map measurable_snd.fst m1,
      Measure.map_map measurable_snd.fst m2, Measure.map_map measurable_snd.fst m3]
    change (3:ℝ≥0∞)⁻¹ • (P.map Y + P.map Z + P.map X) = _
    rw [add_rotate (P.map X)]
    all_goals exact Measurable.aemeasurable (by fun_prop)
  · rw [Measure.map_smul, Measure.map_add _ _ measurable_snd.snd,
      Measure.map_add _ _ measurable_snd.snd, Measure.map_map measurable_snd.snd m1,
      Measure.map_map measurable_snd.snd m2, Measure.map_map measurable_snd.snd m3]
    change (3:ℝ≥0∞)⁻¹ • (P.map Z + P.map X + P.map Y) = _
    rw [add_rotate (P.map Z)]
    all_goals exact Measurable.aemeasurable (by fun_prop)
  · have hS : MeasurableSet {x : ℝ × ℝ × ℝ | x.1 + x.2.1 + x.2.2 = c} :=
      measurableSet_eq_fun (by fun_prop) measurable_const
    refine Measure.ae_smul_measure ?_ _
    rw [ae_add_measure_iff, ae_add_measure_iff, ae_map_iff m1.aemeasurable hS,
      ae_map_iff m2.aemeasurable hS, ae_map_iff m3.aemeasurable hS]
    refine ⟨⟨hs, ?_⟩, ?_⟩
    · filter_upwards [hs] with ω h; change Y ω + Z ω + X ω = c; linarith
    · filter_upwards [hs] with ω h; change Z ω + X ω + Y ω = c; linarith

/-- Mixtures of couplings with the same centre. -/
lemma cm3At_mix {ν1 ν2 : Measure ℝ} {c : ℝ} (h1 : CM3At ν1 c) (h2 : CM3At ν2 c) {a b : ℝ≥0∞}
    (hab : a + b = 1) : CM3At (a • ν1 + b • ν2) c := by
  obtain ⟨π1, p1, f1, g1, k1, s1⟩ := h1
  obtain ⟨π2, p2, f2, g2, k2, s2⟩ := h2
  have q1 : AEMeasurable (fun x : ℝ × ℝ × ℝ => x.1) π1 := measurable_fst.aemeasurable
  have q2 : AEMeasurable (fun x : ℝ × ℝ × ℝ => x.1) π2 := measurable_fst.aemeasurable
  refine ⟨a • π1 + b • π2, ⟨by simp [hab]⟩, ?_, ?_, ?_, ?_⟩
  · rw [Measure.map_add _ _ measurable_fst, Measure.map_smul,
      Measure.map_smul, f1, f2]
    all_goals exact Measurable.aemeasurable (by fun_prop)
  · rw [Measure.map_add _ _ measurable_snd.fst,
      Measure.map_smul,
      Measure.map_smul, g1, g2]
    all_goals exact Measurable.aemeasurable (by fun_prop)
  · rw [Measure.map_add _ _ measurable_snd.snd,
      Measure.map_smul,
      Measure.map_smul, k1, k2]
    all_goals exact Measurable.aemeasurable (by fun_prop)
  · rw [ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure s1 _, Measure.ae_smul_measure s2 _⟩

lemma cm3At_dirac (m : ℝ) : CM3At (Measure.dirac m) (3 * m) := by
  refine ⟨Measure.dirac (m, m, m), inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [Measure.map_dirac' measurable_fst]
  · rw [Measure.map_dirac' measurable_snd.fst]
  · rw [Measure.map_dirac' measurable_snd.snd]
  · rw [ae_dirac_iff]
    · change m + m + m = 3 * m; ring
    · exact measurableSet_eq_fun (by fun_prop) measurable_const

/-- Reflection `x ↦ r - x`. -/
lemma cm3At_reflect {ν : Measure ℝ} {c : ℝ} (h : CM3At ν c) (r : ℝ) :
    CM3At (ν.map fun x => r - x) (3 * r - c) := by
  obtain ⟨π, p, h1, h2, h3, hs⟩ := h
  have mr : Measurable fun x : ℝ => r - x := by fun_prop
  have mR : Measurable fun x : ℝ × ℝ × ℝ => (r - x.1, r - x.2.1, r - x.2.2) := by fun_prop
  refine ⟨π.map (fun x => (r - x.1, r - x.2.1, r - x.2.2)),
    inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst mR, ← h1, Measure.map_map mr measurable_fst]; rfl
  · rw [Measure.map_map measurable_snd.fst mR, ← h2, Measure.map_map mr measurable_snd.fst]; rfl
  · rw [Measure.map_map measurable_snd.snd mR, ← h3, Measure.map_map mr measurable_snd.snd]; rfl
  · rw [ae_map_iff mR.aemeasurable]
    · filter_upwards [hs] with x hx
      change r - x.1 + (r - x.2.1) + (r - x.2.2) = 3 * r - c
      linarith
    · exact measurableSet_eq_fun (by fun_prop) measurable_const

/-! ## 3. Uniform laws -/

/-- The uniform law `U([a, b])`. -/
noncomputable def unif (a b : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Icc a b)

lemma isProb_unif {a b : ℝ} (h : a < b) : IsProbabilityMeasure (unif a b) := by
  constructor
  rw [unif, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simpa using h) ENNReal.ofReal_ne_top

lemma integral_unif {a b : ℝ} (h : a < b) (g : ℝ → ℝ) :
    ∫ x, g x ∂(unif a b) = (b - a)⁻¹ * ∫ x in a..b, g x := by
  rw [unif, integral_smul_measure, intervalIntegral.integral_of_le h.le,
    integral_Icc_eq_integral_Ioc, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith),
    smul_eq_mul]

lemma integral_unif01 (g : ℝ → ℝ) : ∫ x, g x ∂(unif 0 1) = ∫ x in (0:ℝ)..1, g x := by
  rw [integral_unif one_pos]; simp

lemma unif_singleton {a b y : ℝ} : unif a b {y} = 0 := by
  simp [unif]

/-- Image of `U([0,1])` under a measurable map, identified through test functions. -/
lemma map_unif01_eq {X : ℝ → ℝ} (hX : Measurable X) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h : ∀ g : ℝ →ᵇ ℝ, ∫ u in (0:ℝ)..1, g (X u) = ∫ x, g x ∂ν) : (unif 0 1).map X = ν := by
  have := isProb_unif (a := 0) (b := 1) one_pos
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  rw [integral_map hX.aemeasurable g.continuous.aestronglyMeasurable, integral_unif01]
  exact h g

lemma map_mul_unif {c : ℝ} (hc : 0 < c) : (unif 0 1).map (fun u => c * u) = unif 0 c := by
  have := isProb_unif hc
  refine map_unif01_eq (by fun_prop) fun g => ?_
  rw [integral_unif hc, intervalIntegral.integral_comp_mul_left (fun x => g x) hc.ne']
  simp

lemma map_mul_compl_unif {c : ℝ} (hc : 0 < c) :
    (unif 0 1).map (fun u => c * (1 - u)) = unif 0 c := by
  have := isProb_unif hc
  refine map_unif01_eq (by fun_prop) fun g => ?_
  have e : (fun u => g (c * (1 - u))) = fun u => g (c - c * u) := by
    funext u; congr 1; ring
  rw [e, integral_unif hc, intervalIntegral.integral_comp_sub_mul (fun x => g x) hc.ne']
  simp

/-- `U([0,1])` is 3-CM (explicit coupling). -/
theorem cm3At_unif01 : CM3At (unif 0 1) (3 / 2) := by
  have hp := isProb_unif (a := 0) (b := 1) one_pos
  set Y : ℝ → ℝ := fun u => if u ≤ 1 / 2 then u + 1 / 2 else u - 1 / 2 with hY
  set Z : ℝ → ℝ := fun u => 3 / 2 - u - Y u with hZ
  have mY : Measurable Y :=
    Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)
  have mZ : Measurable Z := (measurable_const.sub measurable_id).sub mY
  -- splitting a piecewise continuous integrand at 1/2
  have split : ∀ (F f1 f2 : ℝ → ℝ), Continuous f1 → Continuous f2 →
      (∀ u ≤ 1 / 2, F u = f1 u) → (∀ u, 1 / 2 < u → F u = f2 u) →
      ∫ u in (0:ℝ)..1, F u = (∫ u in (0:ℝ)..(1/2), f1 u) + ∫ u in (1/2:ℝ)..1, f2 u := by
    intro F f1 f2 c1 c2 e1 e2
    have q1 : EqOn F f1 (uIoc 0 (1/2)) := fun u hu => by
      rw [uIoc_of_le (by norm_num)] at hu; exact e1 u hu.2
    have q2 : EqOn F f2 (uIoc (1/2) 1) := fun u hu => by
      rw [uIoc_of_le (by norm_num)] at hu; exact e2 u hu.1
    have i1 : IntervalIntegrable F volume 0 (1/2) :=
      (c1.intervalIntegrable _ _).congr q1.symm
    have i2 : IntervalIntegrable F volume (1/2) 1 :=
      (c2.intervalIntegrable _ _).congr q2.symm
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
      intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu => q1 hu),
      intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu => q2 hu)]
  have hmY : (unif 0 1).map Y = unif 0 1 := by
    refine map_unif01_eq mY fun g => ?_
    have gi : ∀ a b : ℝ, IntervalIntegrable g volume a b :=
      fun a b => g.continuous.intervalIntegrable _ _
    rw [split (fun u => g (Y u)) (fun u => g (u + 1/2)) (fun u => g (u - 1/2)) (by fun_prop)
      (by fun_prop) (fun u hu => by simp only [hY, if_pos hu])
      (fun u hu => by simp only [hY, if_neg (not_le.mpr hu)]),
      intervalIntegral.integral_comp_add_right (fun x => g x),
      intervalIntegral.integral_comp_sub_right (fun x => g x), integral_unif01, add_comm,
      ← intervalIntegral.integral_add_adjacent_intervals (gi 0 (1/2)) (gi (1/2) 1)]
    norm_num
  have hmZ : (unif 0 1).map Z = unif 0 1 := by
    refine map_unif01_eq mZ fun g => ?_
    rw [split (fun u => g (Z u)) (fun u => g (1 - 2 * u)) (fun u => g (2 - 2 * u)) (by fun_prop)
      (by fun_prop)
      (fun u hu => by simp only [hZ, hY, if_pos hu]; congr 1; ring)
      (fun u hu => by simp only [hZ, hY, if_neg (not_le.mpr hu)]; congr 1; ring),
      intervalIntegral.integral_comp_sub_mul (fun x => g x) two_ne_zero,
      intervalIntegral.integral_comp_sub_mul (fun x => g x) two_ne_zero, integral_unif01]
    norm_num
    ring
  have h := cm3At_symmetrise (unif 0 1) (X := fun u => u) (Y := Y) (Z := Z) measurable_id mY mZ
    (c := 3/2) (ae_of_all _ fun u => by simp only [hZ]; ring)
  rw [hmY, hmZ, Measure.map_id'] at h
  have e : (3:ℝ≥0∞)⁻¹ • (unif 0 1 + unif 0 1 + unif 0 1) = unif 0 1 := by
    have : unif 0 1 + unif 0 1 + unif 0 1 = (3:ℝ≥0∞) • unif 0 1 := by
      rw [show (3:ℝ≥0∞) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
    rw [this, smul_smul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_smul]
  rwa [e] at h

/-! ## 4. Theorem 2: the family `F_{p,m} = (1-p) U([0,1]) + p δ_m` -/

noncomputable def Fpm (p m : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • unif 0 1 + ENNReal.ofReal p • Measure.dirac m

lemma ofReal_add_compl {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ENNReal.ofReal (1 - p) + ENNReal.ofReal p = 1 := by
  rw [← ENNReal.ofReal_add (by linarith) h0]; simp

lemma isProb_Fpm {p m : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProbabilityMeasure (Fpm p m) := by
  have := isProb_unif (a := 0) (b := 1) one_pos
  exact ⟨by simp [Fpm, ofReal_add_compl h0 h1]⟩

lemma integrable_unif_of_continuous {a b : ℝ} (h : a < b) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable g (unif a b) := by
  unfold unif
  exact (hg.integrableOn_Icc (a := a) (b := b)).integrable.smul_measure
    (by simpa using h)

lemma integral_Fpm {p m : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable g (Fpm p m) ∧
      ∫ x, g x ∂(Fpm p m) = (1 - p) * (∫ x in (0:ℝ)..1, g x) + p * g m := by
  have i1 : Integrable g (ENNReal.ofReal (1 - p) • unif 0 1) :=
    (integrable_unif_of_continuous one_pos hg).smul_measure ENNReal.ofReal_ne_top
  have i2 : Integrable g (ENNReal.ofReal p • Measure.dirac m) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨i1.add_measure i2, ?_⟩
  rw [Fpm, integral_add_measure i1 i2, integral_smul_measure, integral_smul_measure,
    integral_unif01, integral_dirac, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal h0, smul_eq_mul, smul_eq_mul]

lemma mean_Fpm {p m : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    Integrable (fun x => x) (Fpm p m) ∧ ∫ x, x ∂(Fpm p m) = (1 - p) / 2 + p * m := by
  have h := integral_Fpm (m := m) h0 h1 (g := fun x => x) continuous_id
  refine ⟨h.1, ?_⟩
  rw [h.2, integral_id]; ring

/-- `F_{p,1/2}` is 3-CM. -/
theorem cm3_Fpm_half {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : CM3 (Fpm p (1/2)) := by
  refine ⟨3/2, cm3At_mix cm3At_unif01 ?_ (ofReal_add_compl h0 h1)⟩
  have := cm3At_dirac (1/2)
  norm_num at this ⊢
  exact this

/-- `F_{1,m} = δ_m` is 3-CM. -/
theorem cm3_Fpm_one (m : ℝ) : CM3 (Fpm 1 m) := by
  have e : Fpm 1 m = Measure.dirac m := by simp [Fpm]
  rw [e]; exact ⟨_, cm3At_dirac m⟩

/-- Necessity for `m > 1/2`. -/
lemma necessity_aux {p m : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hm : 1/2 < m)
    (h : CM3 (Fpm p m)) : p ≤ 1/3 := by
  obtain ⟨c, h⟩ := h
  have hc : c = 3 * ((1 - p) / 2 + p * m) := by
    rw [h.center (mean_Fpm hp0.le hp1.le).1, (mean_Fpm hp0.le hp1.le).2]
  have hmu : (1 - p) / 2 + p * m < m := by nlinarith
  obtain ⟨π, hπ, h1, h2, h3, hs⟩ := h
  have atom : ∀ y : ℝ, Fpm p m {y} = if y = m then ENNReal.ofReal p else 0 := by
    intro y
    simp only [Fpm, Measure.add_apply, Measure.smul_apply, unif_singleton, smul_zero, zero_add,
      Measure.dirac_apply, smul_eq_mul]
    by_cases hy : y = m
    · subst hy; simp
    · rw [if_neg hy, indicator_of_notMem (by simpa using Ne.symm hy)]; simp
  have meas : ∀ g : ℝ × ℝ × ℝ → ℝ, Measurable g → π.map g = Fpm p m → ∀ y,
      π (g ⁻¹' {y}) = Fpm p m {y} := by
    intro g hg hm' y
    rw [← hm', Measure.map_apply hg (measurableSet_singleton _)]
  set A := (fun x : ℝ × ℝ × ℝ => x.1) ⁻¹' {m} with hA
  set B := (fun x : ℝ × ℝ × ℝ => x.2.1) ⁻¹' {m} with hB
  set C := (fun x : ℝ × ℝ × ℝ => x.2.2) ⁻¹' {m} with hC
  have mA : MeasurableSet A := measurable_fst (measurableSet_singleton _)
  have mB : MeasurableSet B := measurable_snd.fst (measurableSet_singleton _)
  have mC : MeasurableSet C := measurable_snd.snd (measurableSet_singleton _)
  have eA : π A = ENNReal.ofReal p := by
    rw [hA, meas _ measurable_fst h1, atom, if_pos rfl]
  have eB : π B = ENNReal.ofReal p := by
    rw [hB, meas _ measurable_snd.fst h2, atom, if_pos rfl]
  have eC : π C = ENNReal.ofReal p := by
    rw [hC, meas _ measurable_snd.snd h3, atom, if_pos rfl]
  have hne : c - 2 * m ≠ m := by intro h; linarith
  have null : ∀ g : ℝ × ℝ × ℝ → ℝ, Measurable g → π.map g = Fpm p m →
      ∀ S : Set (ℝ × ℝ × ℝ), (∀ x ∈ S, x.1 + x.2.1 + x.2.2 = c → g x = c - 2 * m) → π S = 0 := by
    intro g hg hm' S hS
    have z : π (g ⁻¹' {c - 2 * m}) = 0 := by rw [meas g hg hm', atom, if_neg hne]
    refine measure_mono_null_ae ?_ z
    filter_upwards [hs] with x hx hxS
    exact hS x hxS hx
  have dAB : AEDisjoint π A B := by
    refine null _ measurable_snd.snd h3 _ fun x hx hs => ?_
    have a : x.1 = m := hx.1
    have b : x.2.1 = m := hx.2
    change x.2.2 = c - 2 * m; linarith
  have dAC : AEDisjoint π A C := by
    refine null _ measurable_snd.fst h2 _ fun x hx hs => ?_
    have a : x.1 = m := hx.1
    have b : x.2.2 = m := hx.2
    change x.2.1 = c - 2 * m; linarith
  have dBC : AEDisjoint π B C := by
    refine null _ measurable_fst h1 _ fun x hx hs => ?_
    have a : x.2.1 = m := hx.1
    have b : x.2.2 = m := hx.2
    change x.1 = c - 2 * m; linarith
  have total : π (A ∪ B ∪ C) = π A + π B + π C := by
    rw [measure_union₀ mC.nullMeasurableSet (AEDisjoint.union_left dAC dBC),
      measure_union₀ mB.nullMeasurableSet dAB]
  have le1 : π (A ∪ B ∪ C) ≤ 1 := prob_le_one
  rw [total, eA, eB, eC, ← ENNReal.ofReal_add hp0.le hp0.le,
    ← ENNReal.ofReal_add (by linarith) hp0.le, ENNReal.ofReal_le_one] at le1
  linarith

lemma map_reflect_unif01 : (unif 0 1).map (fun x => 1 - x) = unif 0 1 := by
  have := map_mul_compl_unif (c := 1) one_pos
  simpa using this

lemma map_reflect_Fpm (p m : ℝ) : (Fpm p m).map (fun x => 1 - x) = Fpm p (1 - m) := by
  have mr : Measurable fun x : ℝ => 1 - x := by fun_prop
  rw [Fpm, Fpm, Measure.map_add _ _ mr, Measure.map_smul,
    Measure.map_smul,
    map_reflect_unif01, Measure.map_dirac' mr]
  all_goals exact mr.aemeasurable

lemma cm3_Fpm_reflect {p m : ℝ} (h : CM3 (Fpm p m)) : CM3 (Fpm p (1 - m)) := by
  obtain ⟨c, h⟩ := h
  exact ⟨_, map_reflect_Fpm p m ▸ cm3At_reflect h 1⟩

/-- **Theorem 2, necessity** (unconditional). -/
theorem theorem2_necessity {p m : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (h : CM3 (Fpm p m)) :
    m = 1/2 ∨ p ≤ 1/3 ∨ p = 1 := by
  by_cases hm : m = 1/2
  · exact Or.inl hm
  by_cases h3 : p ≤ 1/3
  · exact Or.inr (Or.inl h3)
  by_cases h1 : p = 1
  · exact Or.inr (Or.inr h1)
  have hp0 : 0 < p := by push Not at h3; linarith
  have hp1 : p < 1 := lt_of_le_of_ne hp.2 h1
  rcases lt_or_gt_of_ne hm with hm' | hm'
  · exact Or.inr (Or.inl (necessity_aux hp0 hp1 (by linarith) (cm3_Fpm_reflect h)))
  · exact Or.inr (Or.inl (necessity_aux hp0 hp1 hm' h))

/-! ### Densities and the cited theorem of Wang and Wang -/

/-- The law with density `f` with respect to Lebesgue measure. -/
noncomputable def densLaw (f : ℝ → ℝ) : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (f x)

/-- **Cited, not proved here** (Wang and Wang 2011; Theorem 3.5(a) of Puccetti and Wang 2015),
in the case used by the package: `n = 3`, a non-decreasing density on `[0,1]` whose mean lies in
`[1/3, 2/3]` is 3-CM. -/
def WangWang3 : Prop :=
  ∀ g : ℝ → ℝ, Measurable g → (∀ x, 0 ≤ g x) → (∀ x, x ∉ Icc (0:ℝ) 1 → g x = 0) →
    MonotoneOn g (Icc 0 1) → (∫ x, g x) = 1 →
    1/3 ≤ (∫ x, x * g x) → (∫ x, x * g x) ≤ 2/3 → CM3 (densLaw g)

lemma integral_densLaw {f : ℝ → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (g : ℝ → ℝ) :
    ∫ x, g x ∂(densLaw f) = ∫ x, f x * g x := by
  rw [densLaw, integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [ENNReal.toReal_ofReal (h0 x)]

/-- Sufficiency for `m > 1/2`, `p ≤ 1/3`. -/
lemma sufficiency_aux {p m : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1/3) (hm : 1/2 < m) (hm1 : m ≤ 1)
    (WW : p < 1/3 → WangWang3) : CM3 (Fpm p m) := by
  set mu : ℝ := (1 - p) / 2 + p * m with hmu
  set c2 : ℝ := 3 * mu - m with hc2
  have hc2' : c2 = 1 - (1 - 3 * p) * (m - 1/2) := by rw [hc2, hmu]; ring
  have c2lo : (1 + 3 * p) / 2 ≤ c2 := by rw [hc2']; nlinarith
  have c2hi : c2 ≤ 1 := by rw [hc2']; nlinarith
  have c2pos : 0 < c2 := by linarith
  have hu := isProb_unif (a := 0) (b := 1) one_pos
  have hu2 := isProb_unif c2pos
  -- the part containing the atom
  have atomPart : CM3At ((3:ℝ≥0∞)⁻¹ • (Measure.dirac m + unif 0 c2 + unif 0 c2)) (3 * mu) := by
    have h := cm3At_symmetrise (unif 0 1) (X := fun _ => m) (Y := fun u => c2 * u)
      (Z := fun u => c2 * (1 - u)) measurable_const (by fun_prop) (by fun_prop) (c := 3 * mu)
      (ae_of_all _ fun u => by rw [hc2]; ring)
    rwa [Measure.map_const, measure_univ, one_smul, map_mul_unif c2pos,
      map_mul_compl_unif c2pos] at h
  have real_eq : ∀ (ν : Measure ℝ), IsFiniteMeasure ν → (∀ g : ℝ →ᵇ ℝ,
      ∫ x, g x ∂ν = (1 - p) * (∫ x in (0:ℝ)..1, g x) + p * g m) → ν = Fpm p m := by
    intro ν _ h
    have := isProb_Fpm (m := m) hp0 (show p ≤ 1 by linarith)
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    rw [h g, (integral_Fpm hp0 (by linarith) g.continuous).2]
  -- integral of the atom part
  have intAtom : ∀ g : ℝ →ᵇ ℝ,
      Integrable g ((3:ℝ≥0∞)⁻¹ • (Measure.dirac m + unif 0 c2 + unif 0 c2)) ∧
      ∫ x, g x ∂((3:ℝ≥0∞)⁻¹ • (Measure.dirac m + unif 0 c2 + unif 0 c2))
        = (1/3) * (g m + 2 * (c2⁻¹ * ∫ x in (0:ℝ)..c2, g x)) := by
    intro g
    have i1 : Integrable g (Measure.dirac m) := g.integrable _
    have i2 : Integrable g (unif 0 c2) := g.integrable _
    refine ⟨((i1.add_measure i2).add_measure i2).smul_measure (by simp), ?_⟩
    rw [integral_smul_measure, integral_add_measure (i1.add_measure i2) i2,
      integral_add_measure i1 i2, integral_dirac, integral_unif c2pos]
    simp; ring
  rcases eq_or_lt_of_le hp with heq | hlt
  · have hc21 : c2 = 1 := by rw [hc2', heq]; ring
    refine ⟨3 * mu, ?_⟩
    have := atomPart.isProb
    have e := real_eq ((3:ℝ≥0∞)⁻¹ • (Measure.dirac m + unif 0 c2 + unif 0 c2)) inferInstance
      (fun g => by rw [(intAtom g).2, hc21, heq]; ring)
    rwa [e] at atomPart
  -- remainder
  have q : 0 < 1 - 3 * p := by linarith
  set α : ℝ := (1 - p - 2 * p / c2) / (1 - 3 * p) with hα
  set β : ℝ := (1 - p) / (1 - 3 * p) with hβ
  have αpos : 0 ≤ α := by
    refine div_nonneg ?_ q.le
    rw [sub_nonneg, div_le_iff₀ c2pos]
    nlinarith
  have αβ : α ≤ β := by
    rw [hα, hβ]
    refine div_le_div_of_nonneg_right ?_ q.le
    have : 0 ≤ 2 * p / c2 := by positivity
    linarith
  have βpos : 0 ≤ β := αpos.trans αβ
  have q' : 1 - p * 3 ≠ 0 := by linarith
  have c2ne : c2 ≠ 0 := c2pos.ne'
  set g0 : ℝ → ℝ := fun x => (Icc (0:ℝ) 1).indicator (fun x => if x ≤ c2 then α else β) x with hg0
  have g0meas : Measurable g0 :=
    (Measurable.ite measurableSet_Iic measurable_const measurable_const).indicator
      measurableSet_Icc
  have g0nonneg : ∀ x, 0 ≤ g0 x := fun x =>
    indicator_nonneg (fun y _ => by split_ifs <;> assumption) x
  -- integrals against g0
  have intg0 : ∀ h : ℝ → ℝ, Continuous h →
      ∫ x, g0 x * h x = α * (∫ x in (0:ℝ)..c2, h x) + β * (∫ x in c2..1, h x) := by
    intro h hh
    have e1 : (fun x => g0 x * h x)
        = (Icc (0:ℝ) 1).indicator (fun x => (if x ≤ c2 then α else β) * h x) := by
      funext x; simp only [hg0, indicator_apply]; split_ifs <;> simp
    rw [e1, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    have q1 : EqOn (fun x => (if x ≤ c2 then α else β) * h x) (fun x => α * h x) (uIoc 0 c2) :=
      fun x hx => by
        rw [uIoc_of_le c2pos.le] at hx; simp only [if_pos hx.2]
    have q2 : EqOn (fun x => (if x ≤ c2 then α else β) * h x) (fun x => β * h x) (uIoc c2 1) :=
      fun x hx => by
        rw [uIoc_of_le c2hi] at hx; simp only [if_neg (not_le.mpr hx.1)]
    have i1 : IntervalIntegrable (fun x => (if x ≤ c2 then α else β) * h x) volume 0 c2 :=
      (show Continuous fun x => α * h x by fun_prop).intervalIntegrable _ _ |>.congr q1.symm
    have i2 : IntervalIntegrable (fun x => (if x ≤ c2 then α else β) * h x) volume c2 1 :=
      (show Continuous fun x => β * h x by fun_prop).intervalIntegrable _ _ |>.congr q2.symm
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
      intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu => q1 hu),
      intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu => q2 hu),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have mass : ∫ x, g0 x = 1 := by
    have := intg0 (fun _ => 1) continuous_const
    simp only [mul_one] at this
    rw [this]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    rw [hα, hβ]; field_simp; ring
  have mean : ∫ x, x * g0 x = mu := by
    have := intg0 (fun x => x) continuous_id
    simp only [mul_comm (g0 _)] at this
    rw [this, integral_id, integral_id, hα, hβ]
    have hm' : m = 3 * mu - c2 := by rw [hc2]; ring
    have hmu' : mu = (1 - p) / 2 + p * (3 * mu - c2) := by rw [← hm', hmu]
    field_simp
    linear_combination (-2 : ℝ) * hmu'
  have mono : MonotoneOn g0 (Icc 0 1) := by
    intro x hx y hy hxy
    simp only [hg0, indicator_of_mem hx, indicator_of_mem hy]
    by_cases h1 : x ≤ c2
    · rw [if_pos h1]; split_ifs
      exacts [le_rfl, αβ]
    · rw [if_neg h1, if_neg (fun h => h1 (hxy.trans h))]
  have mulo : 1/3 ≤ mu := by rw [hmu]; nlinarith
  have muhi : mu ≤ 2/3 := by rw [hmu]; nlinarith
  obtain ⟨c, hrem⟩ := WW hlt g0 g0meas g0nonneg (fun x hx => indicator_of_notMem hx _) mono mass
    (by rw [mean]; exact mulo) (by rw [mean]; exact muhi)
  have hrp := hrem.isProb
  have c_eq : c = 3 * mu := by
    have ii : Integrable (fun x => x) (densLaw g0) := by
      have hae : ∀ᵐ x ∂(densLaw g0), x ∈ Icc (0:ℝ) 1 := by
        rw [densLaw, ae_withDensity_iff g0meas.ennreal_ofReal]
        refine ae_of_all _ fun x hx => ?_
        by_contra hc
        exact hx (by simp [hg0, indicator_of_notMem hc])
      refine Integrable.of_bound aestronglyMeasurable_id 1 ?_
      filter_upwards [hae] with x hx
      change ‖x‖ ≤ 1
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hx.1], hx.2⟩
    rw [hrem.center ii, integral_densLaw g0meas g0nonneg]
    simp only [mul_comm (g0 _)]
    rw [mean]
  rw [c_eq] at hrem
  refine ⟨3 * mu, ?_⟩
  have mix := cm3At_mix atomPart hrem (a := ENNReal.ofReal (3 * p))
    (b := ENNReal.ofReal (1 - 3 * p))
    (by rw [add_comm]; exact ofReal_add_compl (by linarith) (by linarith))
  have := mix.isProb
  suffices e : ENNReal.ofReal (3 * p) •
      ((3:ℝ≥0∞)⁻¹ • (Measure.dirac m + unif 0 c2 + unif 0 c2))
      + ENNReal.ofReal (1 - 3 * p) • densLaw g0 = Fpm p m by rwa [e] at mix
  refine real_eq _ inferInstance (fun g => ?_)
  have i1 : Integrable g (ENNReal.ofReal (3 * p) •
      ((3:ℝ≥0∞)⁻¹ • (Measure.dirac m + unif 0 c2 + unif 0 c2))) :=
    (intAtom g).1.smul_measure ENNReal.ofReal_ne_top
  have i2 : Integrable g (ENNReal.ofReal (1 - 3 * p) • densLaw g0) :=
    (g.integrable _).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure i1 i2, integral_smul_measure, (intAtom g).2, integral_smul_measure,
    integral_densLaw g0meas g0nonneg, intg0 g g.continuous,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal q.le,
    ← intervalIntegral.integral_add_adjacent_intervals (a := (0:ℝ)) (b := c2) (c := 1)
      (g.continuous.intervalIntegrable _ _) (g.continuous.intervalIntegrable _ _)]
  simp only [smul_eq_mul]
  rw [hα, hβ]; field_simp; ring

/-- Sufficiency for all `m`, assuming the cited theorem only when `p < 1/3` and `m ≠ 1/2`. -/
theorem theorem2_sufficiency {p m : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hm : m ∈ Icc (0:ℝ) 1)
    (h : m = 1/2 ∨ p ≤ 1/3 ∨ p = 1) (WW : m ≠ 1/2 → p < 1/3 → WangWang3) : CM3 (Fpm p m) := by
  by_cases hm2 : m = 1/2
  · rw [hm2]; exact cm3_Fpm_half hp.1 hp.2
  rcases h with h | h | h
  · exact absurd h hm2
  · rcases lt_or_gt_of_ne hm2 with hm' | hm'
    · have := sufficiency_aux (p := p) (m := 1 - m) hp.1 h (by linarith) (by linarith [hm.1])
        (WW hm2)
      simpa using cm3_Fpm_reflect this
    · exact sufficiency_aux hp.1 h hm' hm.2 (WW hm2)
  · rw [h]; exact cm3_Fpm_one m

/-- **Theorem 2.** The `←` direction uses the cited theorem of Wang and Wang as a hypothesis. -/
theorem theorem2 (WW : WangWang3) {p m : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hm : m ∈ Icc (0:ℝ) 1) :
    CM3 (Fpm p m) ↔ m = 1/2 ∨ p ≤ 1/3 ∨ p = 1 :=
  ⟨theorem2_necessity hp, fun h => theorem2_sufficiency hp hm h (fun _ _ => WW)⟩

/-- At `p = 1/3` the equivalence's positive direction needs no cited result. -/
theorem cm3_Fpm_third {m : ℝ} (hm : m ∈ Icc (0:ℝ) 1) : CM3 (Fpm (1/3) m) :=
  theorem2_sufficiency ⟨by norm_num, by norm_num⟩ hm (Or.inr (Or.inl le_rfl))
    (fun _ h => absurd h (lt_irrefl _))

/-! ## 5. Piecewise integration -/

lemma int_quad {g : ℝ → ℝ} {l r c0 c1 c2 : ℝ} (hlr : l ≤ r)
    (h : ∀ x ∈ Icc l r, g x = c0 + c1 * x + c2 * x ^ 2) :
    ∫ x in l..r, g x = c0 * (r - l) + c1 * ((r ^ 2 - l ^ 2) / 2) + c2 * ((r ^ 3 - l ^ 3) / 3) := by
  rw [intervalIntegral.integral_congr (g := fun x => c0 + c1 * x + c2 * x ^ 2)
    (by rw [uIcc_of_le hlr]; exact h),
    intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  · norm_num; ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma int_lin {g : ℝ → ℝ} {l r c0 c1 : ℝ} (hlr : l ≤ r)
    (h : ∀ x ∈ Icc l r, g x = c0 + c1 * x) :
    ∫ x in l..r, g x = c0 * (r - l) + c1 * ((r ^ 2 - l ^ 2) / 2) := by
  rw [int_quad (c0 := c0) (c1 := c1) (c2 := 0) hlr (fun x hx => by rw [h x hx]; ring)]; ring

lemma int_split {g : ℝ → ℝ} (hg : Continuous g) (l m r : ℝ) :
    ∫ x in l..r, g x = (∫ x in l..m, g x) + ∫ x in m..r, g x :=
  (intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)).symm

section Pieces

variable {a b L μ l r : ℝ} (ha : 0 < a) (hab : a ≤ b) (hL : 0 < L) (hlr : l ≤ r)
include ha hab hL hlr

lemma P1 (h : r - μ ≤ -2 * b - L) : ∫ x in l..r, Phi a b L (x - μ) = -(r - l) := by
  rw [int_lin (c0 := -1) (c1 := 0) hlr (fun x hx => by
    rw [Phi_r1 ha hab hL (by linarith [hx.2])]; ring)]; ring

lemma P2 (h1 : -2 * b - L ≤ l - μ) (h2 : r - μ ≤ -2 * b) :
    ∫ x in l..r, Phi a b L (x - μ)
      = (2 + 3 / L * (2 * b - μ)) * (r - l) + 3 / L * ((r ^ 2 - l ^ 2) / 2) :=
  int_lin hlr (fun x hx => by
    rw [Phi_r2 ha hab hL (by linarith [hx.1]) (by linarith [hx.2])]; ring)

lemma P3 (h1 : -2 * b ≤ l - μ) (h2 : r - μ ≤ -2 * a) :
    ∫ x in l..r, Phi a b L (x - μ) = 2 * (r - l) := by
  rw [int_lin (c0 := 2) (c1 := 0) hlr (fun x hx => by
    rw [Phi_r3 ha hab hL (by linarith [hx.1]) (by linarith [hx.2])]; ring)]; ring

lemma P4 (h1 : -2 * a ≤ l - μ) (h2 : r - μ ≤ a) :
    ∫ x in l..r, Phi a b L (x - μ) = μ / a * (r - l) + (-1 / a) * ((r ^ 2 - l ^ 2) / 2) :=
  int_lin hlr (fun x hx => by
    rw [Phi_mid ha hab hL (by linarith [hx.1]) (by linarith [hx.2])]; ring)

lemma P5 (h1 : a ≤ l - μ) (h2 : r - μ ≤ b) : ∫ x in l..r, Phi a b L (x - μ) = -(r - l) := by
  rw [int_lin (c0 := -1) (c1 := 0) hlr (fun x hx => by
    rw [Phi_r5 ha hab hL (by linarith [hx.1]) (by linarith [hx.2])]; ring)]; ring

lemma P6 (h1 : b ≤ l - μ) (h2 : r - μ ≤ b + L) :
    ∫ x in l..r, Phi a b L (x - μ)
      = (-1 - 3 / L * (μ + b)) * (r - l) + 3 / L * ((r ^ 2 - l ^ 2) / 2) :=
  int_lin hlr (fun x hx => by
    rw [Phi_r6 ha hab hL (by linarith [hx.1]) (by linarith [hx.2])]; ring)

lemma P7 (h : b + L ≤ l - μ) : ∫ x in l..r, Phi a b L (x - μ) = 2 * (r - l) := by
  rw [int_lin (c0 := 2) (c1 := 0) hlr (fun x hx => by
    rw [Phi_r7 ha hab hL (by linarith [hx.1])]; ring)]; ring

end Pieces

/-! ## 6. The densities `F_1`, `F_2`, `f_3` -/

/-- A function is unimodal: non-decreasing up to some mode and non-increasing after it. -/
def IsUnimodal (f : ℝ → ℝ) : Prop := ∃ m, MonotoneOn f (Iic m) ∧ AntitoneOn f (Ici m)

/-- Bounded unimodal probability density. -/
def IsBoundedUnimodalDensity (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∃ C, ∀ x, f x ≤ C) ∧ (∫ x, f x) = 1 ∧ IsUnimodal f

noncomputable def box (l r c : ℝ) : ℝ → ℝ := (Icc l r).indicator fun _ => c

/-- `tri(x; m, h) = (1 - |x - m|/h)_+ / h`. -/
noncomputable def tri (m h x : ℝ) : ℝ := max (1 - |x - m| / h) 0 / h

noncomputable def F1 (x : ℝ) : ℝ := box 0 1 (1/2) x + box (13/20) (3/4) 5 x
noncomputable def F2 (x : ℝ) : ℝ := box 0 1 (3/5) x + box (13/20) (3/4) 4 x
noncomputable def f3 (x : ℝ) : ℝ := box 0 1 (1/2) x + (1/2) * tri (7/10) (1/10) x

/-- `F1` is `(1/2) U([0,1]) + (1/2) U([13/20, 3/4])`, and similarly `F2`. -/
lemma F1_eq (x : ℝ) : F1 x = (1/2) * box 0 1 1 x + (1/2) * box (13/20) (3/4) (1 / (3/4 - 13/20)) x := by
  simp only [F1, box, indicator_apply]; split_ifs <;> norm_num
lemma F2_eq (x : ℝ) : F2 x = (3/5) * box 0 1 1 x + (2/5) * box (13/20) (3/4) (1 / (3/4 - 13/20)) x := by
  simp only [F2, box, indicator_apply]; split_ifs <;> norm_num

lemma measurable_box (l r c : ℝ) : Measurable (box l r c) :=
  measurable_const.indicator measurableSet_Icc
lemma box_nonneg {c : ℝ} (hc : 0 ≤ c) (l r x : ℝ) : 0 ≤ box l r c x :=
  indicator_nonneg (fun _ _ => hc) x
lemma box_le {c : ℝ} (hc : 0 ≤ c) (l r x : ℝ) : box l r c x ≤ c := by
  unfold box indicator; split_ifs <;> linarith

lemma continuous_tri : Continuous (tri (7/10) (1/10)) := by unfold tri; fun_prop
lemma tri_nonneg (x : ℝ) : 0 ≤ tri (7/10) (1/10) x :=
  div_nonneg (le_max_right _ _) (by norm_num)
lemma tri_le (x : ℝ) : tri (7/10) (1/10) x ≤ 10 := by
  unfold tri
  have : max (1 - |x - 7/10| / (1/10)) 0 ≤ 1 := by
    refine max_le ?_ zero_le_one
    have : 0 ≤ |x - 7/10| / (1/10) := by positivity
    linarith
  rw [div_le_iff₀ (by norm_num)]; linarith
lemma tri_zero {x : ℝ} (hx : x ∉ Icc (3/5 : ℝ) (4/5)) : tri (7/10) (1/10) x = 0 := by
  unfold tri
  rw [max_eq_right, zero_div]
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  have : 1/10 ≤ |x - 7/10| := by
    rcases hx with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  rw [sub_nonpos, le_div_iff₀ (by norm_num)]; linarith
lemma tri_left {x : ℝ} (hx : x ∈ Icc (3/5 : ℝ) (7/10)) : tri (7/10) (1/10) x = 100 * x - 60 := by
  unfold tri
  rw [abs_of_nonpos (by linarith [hx.2]), max_eq_left (by linarith [hx.1])]; ring
lemma tri_right {x : ℝ} (hx : x ∈ Icc (7/10 : ℝ) (4/5)) : tri (7/10) (1/10) x = 80 - 100 * x := by
  unfold tri
  rw [abs_of_nonneg (by linarith [hx.1]), max_eq_left (by linarith [hx.2])]; ring

lemma integrable_box_mul (l r c : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun x => box l r c x * g x) := by
  have e : (fun x => box l r c x * g x) = (Icc l r).indicator (fun x => c * g x) := by
    funext x; simp only [box, indicator_apply]; split_ifs <;> simp
  rw [e, integrable_indicator_iff measurableSet_Icc]
  exact (show Continuous fun x => c * g x by fun_prop).integrableOn_Icc

lemma integral_box_mul {l r : ℝ} (hlr : l ≤ r) (c : ℝ) (g : ℝ → ℝ) :
    ∫ x, box l r c x * g x = c * ∫ x in l..r, g x := by
  have e : (fun x => box l r c x * g x) = (Icc l r).indicator (fun x => c * g x) := by
    funext x; simp only [box, indicator_apply]; split_ifs <;> simp
  rw [e, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hlr, intervalIntegral.integral_const_mul]

lemma integrable_tri_mul {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun x => tri (7/10) (1/10) x * g x) := by
  refine (continuous_tri.mul hg).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := (3/5:ℝ)) (b := 4/5)) fun x hx => ?_
  change tri (7/10) (1/10) x * g x = 0
  rw [tri_zero hx, zero_mul]

lemma integral_tri_mul {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x, tri (7/10) (1/10) x * g x
      = (∫ x in (3/5:ℝ)..(7/10), (100 * x - 60) * g x)
        + ∫ x in (7/10:ℝ)..(4/5), (80 - 100 * x) * g x := by
  have e : (fun x => tri (7/10) (1/10) x * g x)
      = (Icc (3/5:ℝ) (4/5)).indicator (fun x => tri (7/10) (1/10) x * g x) := by
    funext x; simp only [indicator_apply]; split_ifs with h
    · rfl
    · rw [tri_zero h, zero_mul]
  have c : Continuous (fun x => tri (7/10) (1/10) x * g x) := continuous_tri.mul hg
  rw [e, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), int_split c _ (7/10)]
  congr 1
  · refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num)] at hx; simp only [tri_left hx]
  · refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num)] at hx; simp only [tri_right hx]

lemma F1_meas : Measurable F1 := (measurable_box _ _ _).add (measurable_box _ _ _)
lemma F2_meas : Measurable F2 := (measurable_box _ _ _).add (measurable_box _ _ _)
lemma f3_meas : Measurable f3 :=
  (measurable_box _ _ _).add (continuous_tri.measurable.const_mul _)
lemma F1_nonneg (x : ℝ) : 0 ≤ F1 x :=
  add_nonneg (box_nonneg (by norm_num) _ _ _) (box_nonneg (by norm_num) _ _ _)
lemma F2_nonneg (x : ℝ) : 0 ≤ F2 x :=
  add_nonneg (box_nonneg (by norm_num) _ _ _) (box_nonneg (by norm_num) _ _ _)
lemma f3_nonneg (x : ℝ) : 0 ≤ f3 x :=
  add_nonneg (box_nonneg (by norm_num) _ _ _) (mul_nonneg (by norm_num) (tri_nonneg x))

/-- `E g(X)` under `F_1`. -/
lemma E_F1 {g : ℝ → ℝ} (hg : Continuous g) : ∫ x, g x ∂(densLaw F1)
    = (1/2) * (∫ x in (0:ℝ)..1, g x) + 5 * ∫ x in (13/20:ℝ)..(3/4), g x := by
  rw [integral_densLaw F1_meas F1_nonneg]
  simp only [F1, add_mul]
  rw [integral_add (integrable_box_mul _ _ _ hg) (integrable_box_mul _ _ _ hg),
    integral_box_mul (by norm_num), integral_box_mul (by norm_num)]

lemma E_F2 {g : ℝ → ℝ} (hg : Continuous g) : ∫ x, g x ∂(densLaw F2)
    = (3/5) * (∫ x in (0:ℝ)..1, g x) + 4 * ∫ x in (13/20:ℝ)..(3/4), g x := by
  rw [integral_densLaw F2_meas F2_nonneg]
  simp only [F2, add_mul]
  rw [integral_add (integrable_box_mul _ _ _ hg) (integrable_box_mul _ _ _ hg),
    integral_box_mul (by norm_num), integral_box_mul (by norm_num)]

lemma E_f3 {g : ℝ → ℝ} (hg : Continuous g) : ∫ x, g x ∂(densLaw f3)
    = (1/2) * (∫ x in (0:ℝ)..1, g x)
      + (1/2) * ((∫ x in (3/5:ℝ)..(7/10), (100 * x - 60) * g x)
        + ∫ x in (7/10:ℝ)..(4/5), (80 - 100 * x) * g x) := by
  rw [integral_densLaw f3_meas f3_nonneg]
  simp only [f3, add_mul, mul_assoc]
  rw [integral_add (integrable_box_mul _ _ _ hg) ((integrable_tri_mul hg).const_mul _),
    integral_box_mul (by norm_num), integral_const_mul, integral_tri_mul hg]

lemma isProb_densLaw {f : ℝ → ℝ} (hi : Integrable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∫ x, f x = 1) :
    IsProbabilityMeasure (densLaw f) := by
  constructor
  rw [densLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0), h1, ENNReal.ofReal_one]

lemma ae_densLaw {f : ℝ → ℝ} (hf : Measurable f) (h : ∀ x, x ∉ Icc (0:ℝ) 1 → f x = 0) :
    ∀ᵐ x ∂(densLaw f), x ∈ Icc (0:ℝ) 1 := by
  rw [densLaw, ae_withDensity_iff hf.ennreal_ofReal]
  refine ae_of_all _ fun x hx => ?_
  by_contra hc
  exact hx (by simp [h x hc])

lemma integrable_of_ae_Icc {ν : Measure ℝ} [IsFiniteMeasure ν] {a b : ℝ}
    (h : ∀ᵐ x ∂ν, x ∈ Icc a b) {g : ℝ → ℝ} (hg : Continuous g) : Integrable g ν := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hg.continuousOn
  exact Integrable.of_bound hg.aestronglyMeasurable C (h.mono fun x hx => hC x hx)

lemma box01_zero {c x : ℝ} (hx : x ∉ Icc (0:ℝ) 1) : box 0 1 c x = 0 := indicator_of_notMem hx _
lemma box_sub_zero {c x : ℝ} (hx : x ∉ Icc (0:ℝ) 1) : box (13/20) (3/4) c x = 0 :=
  indicator_of_notMem (fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩) _

lemma F1_supp (x : ℝ) (hx : x ∉ Icc (0:ℝ) 1) : F1 x = 0 := by
  simp [F1, box01_zero hx, box_sub_zero hx]
lemma F2_supp (x : ℝ) (hx : x ∉ Icc (0:ℝ) 1) : F2 x = 0 := by
  simp [F2, box01_zero hx, box_sub_zero hx]
lemma f3_supp (x : ℝ) (hx : x ∉ Icc (0:ℝ) 1) : f3 x = 0 := by
  have : tri (7/10) (1/10) x = 0 :=
    tri_zero (fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩)
  simp only [f3, box01_zero hx, this]; ring

lemma integrable_F1 : Integrable F1 := by
  have := (integrable_box_mul 0 1 (1/2) (g := fun _ => 1) continuous_const).add
    (integrable_box_mul (13/20) (3/4) 5 (g := fun _ => 1) continuous_const)
  simp only [mul_one] at this; exact this
lemma integrable_F2 : Integrable F2 := by
  have := (integrable_box_mul 0 1 (3/5) (g := fun _ => 1) continuous_const).add
    (integrable_box_mul (13/20) (3/4) 4 (g := fun _ => 1) continuous_const)
  simp only [mul_one] at this; exact this
lemma integrable_f3 : Integrable f3 := by
  have := (integrable_box_mul 0 1 (1/2) (g := fun _ => 1) continuous_const).add
    ((integrable_tri_mul (g := fun _ => 1) continuous_const).const_mul (1/2))
  simp only [mul_one] at this; exact this

lemma mass_F1 : ∫ x, F1 x = 1 := by
  have h1 := integral_box_mul (l := 0) (r := 1) (by norm_num) (1/2) (fun _ => 1)
  have h2 := integral_box_mul (l := 13/20) (r := 3/4) (by norm_num) 5 (fun _ => 1)
  simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at h1 h2
  have i1 := integrable_box_mul 0 1 (1/2) (g := fun _ => 1) continuous_const
  have i2 := integrable_box_mul (13/20) (3/4) 5 (g := fun _ => 1) continuous_const
  simp only [mul_one] at i1 i2
  unfold F1; rw [integral_add i1 i2, h1, h2]; norm_num
lemma mass_F2 : ∫ x, F2 x = 1 := by
  have h1 := integral_box_mul (l := 0) (r := 1) (by norm_num) (3/5) (fun _ => 1)
  have h2 := integral_box_mul (l := 13/20) (r := 3/4) (by norm_num) 4 (fun _ => 1)
  simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at h1 h2
  have i1 := integrable_box_mul 0 1 (3/5) (g := fun _ => 1) continuous_const
  have i2 := integrable_box_mul (13/20) (3/4) 4 (g := fun _ => 1) continuous_const
  simp only [mul_one] at i1 i2
  unfold F2; rw [integral_add i1 i2, h1, h2]; norm_num
lemma mass_f3 : ∫ x, f3 x = 1 := by
  have h1 := integral_box_mul (l := 0) (r := 1) (by norm_num) (1/2) (fun _ => 1)
  have h2 := integral_tri_mul (g := fun _ => 1) continuous_const
  simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at h1 h2
  have i1 := integrable_box_mul 0 1 (1/2) (g := fun _ => 1) continuous_const
  have i2 := integrable_tri_mul (g := fun _ => 1) continuous_const
  simp only [mul_one] at i1 i2
  unfold f3; rw [integral_add i1 (i2.const_mul _), h1, integral_const_mul, h2,
    int_lin (c0 := -60) (c1 := 100) (by norm_num) (fun x _ => by ring),
    int_lin (c0 := 80) (c1 := -100) (by norm_num) (fun x _ => by ring)]
  norm_num

instance : IsProbabilityMeasure (densLaw F1) := isProb_densLaw integrable_F1 F1_nonneg mass_F1
instance : IsProbabilityMeasure (densLaw F2) := isProb_densLaw integrable_F2 F2_nonneg mass_F2
instance : IsProbabilityMeasure (densLaw f3) := isProb_densLaw integrable_f3 f3_nonneg mass_f3

lemma box_mono {l r c m : ℝ} (hc : 0 ≤ c) (hm : m ≤ r) : MonotoneOn (box l r c) (Iic m) := by
  intro x _ y hy hxy
  by_cases hx : x ∈ Icc l r
  · have : y ∈ Icc l r := ⟨hx.1.trans hxy, le_trans hy hm⟩
    simp [box, indicator_of_mem hx, indicator_of_mem this]
  · rw [show box l r c x = 0 from indicator_of_notMem hx _]; exact box_nonneg hc _ _ _
lemma box_anti {l r c m : ℝ} (hc : 0 ≤ c) (hm : l ≤ m) : AntitoneOn (box l r c) (Ici m) := by
  intro x hx y _ hxy
  by_cases hy : y ∈ Icc l r
  · have : x ∈ Icc l r := ⟨hm.trans hx, hxy.trans hy.2⟩
    simp [box, indicator_of_mem hy, indicator_of_mem this]
  · rw [show box l r c y = 0 from indicator_of_notMem hy _]; exact box_nonneg hc _ _ _
lemma tri_mono : MonotoneOn (tri (7/10) (1/10)) (Iic (7/10)) := by
  intro x hx y hy hxy
  rw [mem_Iic] at hx hy
  unfold tri
  rw [abs_of_nonpos (by linarith : x - 7/10 ≤ 0), abs_of_nonpos (by linarith : y - 7/10 ≤ 0)]
  gcongr
lemma tri_anti : AntitoneOn (tri (7/10) (1/10)) (Ici (7/10)) := by
  intro x hx y hy hxy
  rw [mem_Ici] at hx hy
  unfold tri
  rw [abs_of_nonneg (by linarith : 0 ≤ x - 7/10), abs_of_nonneg (by linarith : 0 ≤ y - 7/10)]
  gcongr

theorem F1_unimodalDensity : IsBoundedUnimodalDensity F1 :=
  ⟨F1_meas, F1_nonneg, ⟨1/2 + 5, fun x => add_le_add (box_le (by norm_num) _ _ _)
    (box_le (by norm_num) _ _ _)⟩, mass_F1, 7/10,
    (box_mono (by norm_num) (by norm_num)).add (box_mono (by norm_num) (by norm_num)),
    (box_anti (by norm_num) (by norm_num)).add (box_anti (by norm_num) (by norm_num))⟩

theorem F2_unimodalDensity : IsBoundedUnimodalDensity F2 :=
  ⟨F2_meas, F2_nonneg, ⟨3/5 + 4, fun x => add_le_add (box_le (by norm_num) _ _ _)
    (box_le (by norm_num) _ _ _)⟩, mass_F2, 7/10,
    (box_mono (by norm_num) (by norm_num)).add (box_mono (by norm_num) (by norm_num)),
    (box_anti (by norm_num) (by norm_num)).add (box_anti (by norm_num) (by norm_num))⟩

theorem f3_unimodalDensity : IsBoundedUnimodalDensity f3 := by
  refine ⟨f3_meas, f3_nonneg, ⟨1/2 + (1/2) * 10, fun x => add_le_add (box_le (by norm_num) _ _ _)
    (mul_le_mul_of_nonneg_left (tri_le x) (by norm_num))⟩, mass_f3, 7/10, ?_, ?_⟩
  · refine (box_mono (by norm_num) (by norm_num)).add fun x hx y hy h => ?_
    exact mul_le_mul_of_nonneg_left (tri_mono hx hy h) (by norm_num)
  · refine (box_anti (by norm_num) (by norm_num)).add fun x hx y hy h => ?_
    exact mul_le_mul_of_nonneg_left (tri_anti hx hy h) (by norm_num)

/-- `f_3` is strictly positive and continuous on `[0,1]`. -/
theorem f3_pos_continuous : (∀ x ∈ Icc (0:ℝ) 1, 0 < f3 x) ∧ ContinuousOn f3 (Icc 0 1) := by
  have e : EqOn f3 (fun x => 1/2 + (1/2) * tri (7/10) (1/10) x) (Icc 0 1) := fun x hx => by
    simp [f3, box, indicator_of_mem hx]
  refine ⟨fun x hx => ?_, ContinuousOn.congr
    (continuous_const.add (continuous_tri.const_mul _)).continuousOn e⟩
  rw [e hx]; have := tri_nonneg x; positivity

theorem F1_mean : ∫ x, x ∂(densLaw F1) = 3/5 := by
  rw [E_F1 (g := fun x => x) continuous_id, integral_id, integral_id]; norm_num
theorem F2_mean : ∫ x, x ∂(densLaw F2) = 29/50 := by
  rw [E_F2 (g := fun x => x) continuous_id, integral_id, integral_id]; norm_num
theorem f3_mean : ∫ x, x ∂(densLaw f3) = 3/5 := by
  rw [E_f3 (g := fun x => x) continuous_id, integral_id,
    int_quad (c0 := 0) (c1 := -60) (c2 := 100) (by norm_num) (fun x _ => by ring),
    int_quad (c0 := 0) (c1 := 80) (c2 := -100) (by norm_num) (fun x _ => by ring)]
  norm_num

lemma not_cm3_of_neg {ν : Measure ℝ} (hi : Integrable (fun x => x) ν) {μ a b L : ℝ}
    (hμ : ∫ x, x ∂ν = μ) (ha : 0 < a) (hab : a ≤ b) (hL : 0 < L)
    (h : ∫ x, Phi a b L (x - μ) ∂ν < 0) : ¬ CM3 ν := fun hc => by
  have := (corollary1 hc hi ha hab hL).1
  rw [hμ] at this
  linarith

lemma cPhi {a b L μ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hL : 0 < L) :
    Continuous fun x => Phi a b L (x - μ) :=
  (continuous_Phi ha hab hL).comp (by fun_prop)

theorem F1_E_Phi : ∫ x, Phi (7/100) (13/100) (3/10) (x - 3/5) ∂(densLaw F1) = -6467/28000 := by
  have ha : (0:ℝ) < 7/100 := by norm_num
  have hab : (7/100:ℝ) ≤ 13/100 := by norm_num
  have hL : (0:ℝ) < 3/10 := by norm_num
  have c := cPhi (μ := 3/5) ha hab hL
  rw [E_F1 c, int_split c 0 (1/25) 1, int_split c (1/25) (17/50) 1, int_split c (17/50) (23/50) 1,
    int_split c (23/50) (67/100) 1, int_split c (67/100) (73/100) 1,
    int_split c (13/20) (67/100) (3/4), int_split c (67/100) (73/100) (3/4),
    P1 ha hab hL (by norm_num) (by norm_num),
    P2 ha hab hL (by norm_num) (by norm_num) (by norm_num),
    P3 ha hab hL (by norm_num) (by norm_num) (by norm_num),
    P4 ha hab hL (by norm_num) (by norm_num) (by norm_num),
    P5 ha hab hL (by norm_num) (by norm_num) (by norm_num),
    P6 ha hab hL (by norm_num) (by norm_num) (by norm_num),
    P4 ha hab hL (by norm_num) (by norm_num) (by norm_num),
    P6 ha hab hL (by norm_num) (by norm_num) (by norm_num)]
  norm_num

theorem F1_E_Phi' : ∫ x, Phi (1/20) (3/20) (3/10) (x - 3/5) ∂(densLaw F1) = -33/160 := by
  have ha : (0:ℝ) < 1/20 := by norm_num
  have hab : (1/20:ℝ) ≤ 3/20 := by norm_num
  have hL : (0:ℝ) < 3/10 := by norm_num
  have c := cPhi (μ := 3/5) ha hab hL
  rw [E_F1 c, int_split c 0 (3/10) 1, int_split c (3/10) (1/2) 1, int_split c (1/2) (13/20) 1,
    int_split c (13/20) (3/4) 1,
    P2 ha hab hL (by norm_num) (by norm_num) (by norm_num),
    P3 ha hab hL (by norm_num) (by norm_num) (by norm_num),
    P4 ha hab hL (by norm_num) (by norm_num) (by norm_num),
    P5 ha hab hL (by norm_num) (by norm_num) (by norm_num),
    P6 ha hab hL (by norm_num) (by norm_num) (by norm_num)]
  norm_num

theorem F2_E_Phi : ∫ x, Phi (9/100) (3/25) (3/10) (x - 29/50) ∂(densLaw F2) = -451/9000 := by
  have ha : (0:ℝ) < 9/100 := by norm_num
  have hab : (9/100:ℝ) ≤ 3/25 := by norm_num
  have hL : (0:ℝ) < 3/10 := by norm_num
  have c := cPhi (μ := 29/50) ha hab hL
  rw [E_F2 c, int_split c 0 (1/25) 1, int_split c (1/25) (17/50) 1, int_split c (17/50) (2/5) 1,
    int_split c (2/5) (67/100) 1, int_split c (67/100) (7/10) 1,
    int_split c (13/20) (67/100) (3/4), int_split c (67/100) (7/10) (3/4),
    P1 ha hab hL (by norm_num) (by norm_num),
    P2 ha hab hL (by norm_num) (by norm_num) (by norm_num),
    P3 ha hab hL (by norm_num) (by norm_num) (by norm_num),
    P4 ha hab hL (by norm_num) (by norm_num) (by norm_num),
    P5 ha hab hL (by norm_num) (by norm_num) (by norm_num),
    P6 ha hab hL (by norm_num) (by norm_num) (by norm_num),
    P4 ha hab hL (by norm_num) (by norm_num) (by norm_num),
    P6 ha hab hL (by norm_num) (by norm_num) (by norm_num)]
  norm_num

lemma f3_unif : ∫ x in (0:ℝ)..1, Phi (1/10) (1/10) (3/10) (x - 3/5) = 7/20 := by
  have ha : (0:ℝ) < 1/10 := by norm_num
  have hL : (0:ℝ) < 3/10 := by norm_num
  have c := cPhi (μ := 3/5) ha le_rfl hL
  rw [int_split c 0 (1/10) 1, int_split c (1/10) (2/5) 1, int_split c (2/5) (7/10) 1,
    P1 ha le_rfl hL (by norm_num) (by norm_num),
    P2 ha le_rfl hL (by norm_num) (by norm_num) (by norm_num),
    P4 ha le_rfl hL (by norm_num) (by norm_num) (by norm_num),
    P6 ha le_rfl hL (by norm_num) (by norm_num) (by norm_num)]
  norm_num

lemma f3_tri_left : ∫ x in (3/5:ℝ)..(7/10), (100 * x - 60) * Phi (1/10) (1/10) (3/10) (x - 3/5)
    = -1/3 := by
  rw [int_quad (c0 := -360) (c1 := 1200) (c2 := -1000) (by norm_num) (fun x hx => by
    rw [Phi_mid (by norm_num) le_rfl (by norm_num) (by linarith [hx.1]) (by linarith [hx.2])]
    ring)]
  norm_num

lemma f3_tri_right : ∫ x in (7/10:ℝ)..(4/5), (80 - 100 * x) * Phi (1/10) (1/10) (3/10) (x - 3/5)
    = -1/3 := by
  rw [int_quad (c0 := -640) (c1 := 1600) (c2 := -1000) (by norm_num) (fun x hx => by
    rw [Phi_r6 (by norm_num) le_rfl (by norm_num) (by linarith [hx.1]) (by linarith [hx.2])]
    ring)]
  norm_num

/-- The two components of `E[Phi(X - 3/5)]` for `f_3`: `7/20` and `-2/3`. -/
theorem f3_components :
    ∫ x, Phi (1/10) (1/10) (3/10) (x - 3/5) ∂(unif 0 1) = 7/20 ∧
    ∫ x, tri (7/10) (1/10) x * Phi (1/10) (1/10) (3/10) (x - 3/5) = -2/3 := by
  refine ⟨by rw [integral_unif01, f3_unif], ?_⟩
  rw [integral_tri_mul (cPhi (by norm_num) le_rfl (by norm_num)), f3_tri_left, f3_tri_right]
  norm_num

theorem f3_E_Phi : ∫ x, Phi (1/10) (1/10) (3/10) (x - 3/5) ∂(densLaw f3) = -19/120 := by
  rw [E_f3 (cPhi (by norm_num) le_rfl (by norm_num)), f3_unif, f3_tri_left, f3_tri_right]
  norm_num

lemma int_id_F {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] (hf : Measurable f)
    (h : ∀ x, x ∉ Icc (0:ℝ) 1 → f x = 0) : Integrable (fun x => x) (densLaw f) :=
  integrable_of_ae_Icc (ae_densLaw hf h) continuous_id

theorem F1_not_cm3 : ¬ CM3 (densLaw F1) :=
  not_cm3_of_neg (int_id_F F1_meas F1_supp) F1_mean (a := 7/100) (b := 13/100) (L := 3/10)
    (by norm_num) (by norm_num) (by norm_num) (by rw [F1_E_Phi]; norm_num)
theorem F2_not_cm3 : ¬ CM3 (densLaw F2) :=
  not_cm3_of_neg (int_id_F F2_meas F2_supp) F2_mean (a := 9/100) (b := 3/25) (L := 3/10)
    (by norm_num) (by norm_num) (by norm_num) (by rw [F2_E_Phi]; norm_num)
theorem f3_not_cm3 : ¬ CM3 (densLaw f3) :=
  not_cm3_of_neg (int_id_F f3_meas f3_supp) f3_mean (a := 1/10) (b := 1/10) (L := 3/10)
    (by norm_num) le_rfl (by norm_num) (by rw [f3_E_Phi]; norm_num)

/-- Laws supported in a fixed compact interval and weakly close to `f_3` are not 3-CM. -/
theorem weakly_close_to_f3_not_cm3 (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)]
    {R : ℝ} (hR : 1 ≤ R) (hs : ∀ n, ∀ᵐ x ∂(ν n), x ∈ Icc (-R) R)
    (hw : ∀ g : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ x, g x ∂(ν n)) atTop (𝓝 (∫ x, g x ∂(densLaw f3)))) :
    ∀ᶠ n in atTop, ¬ CM3 (ν n) := by
  have ha : (0:ℝ) < 1/10 := by norm_num
  have hL : (0:ℝ) < 3/10 := by norm_num
  set Φ := Phi (1/10) (1/10) (3/10) with hΦ
  have cΦ : Continuous Φ := continuous_Phi ha le_rfl hL
  -- convergence of the means
  let clip : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => max (-R) (min R x)) (by fun_prop) R (fun x => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
  have clip_eq : ∀ x ∈ Icc (-R) R, clip x = x := fun x hx => by
    change max (-R) (min R x) = x
    rw [min_eq_right hx.2, max_eq_right hx.1]
  have means : Tendsto (fun n => ∫ x, x ∂(ν n)) atTop (𝓝 (3/5)) := by
    have h := hw clip
    have e1 : ∫ x, clip x ∂(densLaw f3) = 3/5 := by
      rw [← f3_mean]
      refine integral_congr_ae ((ae_densLaw f3_meas f3_supp).mono fun x hx => clip_eq x ?_)
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [e1] at h
    refine h.congr fun n => ?_
    exact integral_congr_ae ((hs n).mono fun x hx => clip_eq x hx)
  let G : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => Φ (x - 3/5)) (cΦ.comp (by fun_prop)) 2 (fun x => norm_Phi_le ha le_rfl hL _)
  have lim : Tendsto (fun n => ∫ x, Φ (x - 3/5) ∂(ν n)) atTop (𝓝 (-19/120)) := by
    have h := hw G
    rw [show ∫ x, G x ∂(densLaw f3) = -19/120 from f3_E_Phi] at h
    exact h
  have uc := (isCompact_Icc (a := -R - 2) (b := R + 2)).uniformContinuousOn_of_continuous
    cΦ.continuousOn
  rw [Metric.uniformContinuousOn_iff] at uc
  obtain ⟨δ, δpos, hδ⟩ := uc (1/20) (by norm_num)
  have e1 := (Metric.tendsto_nhds.mp means) (min δ 1) (lt_min δpos one_pos)
  have e2 : ∀ᶠ n in atTop, ∫ x, Φ (x - 3/5) ∂(ν n) < -1/10 :=
    lim.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [e1, e2] with n h1 h2
  set m := ∫ x, x ∂(ν n) with hm
  rw [Real.dist_eq] at h1
  have h1a := lt_of_lt_of_le h1 (min_le_left _ _)
  have h1b := abs_lt.mp (lt_of_lt_of_le h1 (min_le_right _ _))
  have ii : Integrable (fun x => x) (ν n) := integrable_of_ae_Icc (hs n) continuous_id
  refine not_cm3_of_neg ii hm.symm ha le_rfl hL ?_
  have i1 : Integrable (fun x => Φ (x - m)) (ν n) := integrable_Phi_comp ha le_rfl hL (by fun_prop)
  have i2 : Integrable (fun x => Φ (x - 3/5)) (ν n) :=
    integrable_Phi_comp ha le_rfl hL (by fun_prop)
  have : ∫ x, Φ (x - m) ∂(ν n) ≤ ∫ x, (Φ (x - 3/5) + 1/20) ∂(ν n) := by
    refine integral_mono_ae i1 (i2.add (integrable_const _)) ((hs n).mono fun x hx => ?_)
    have d := hδ (x - m) ⟨by linarith [hx.1, h1b.2], by linarith [hx.2, h1b.1]⟩
      (x - 3/5) ⟨by linarith [hx.1], by linarith [hx.2]⟩
      (by rw [Real.dist_eq, show x - m - (x - 3/5) = -(m - 3/5) by ring, abs_neg]; exact h1a)
    rw [Real.dist_eq, abs_lt] at d
    change Φ (x - m) ≤ Φ (x - 3/5) + 1/20
    linarith [d.2]
  rw [integral_add i2 (integrable_const _)] at this
  simp at this
  linarith

/-! ### The elementary interval check for `F_1`, `F_2` -/

lemma real_densLaw {f : ℝ → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) {S : Set ℝ}
    (hS : MeasurableSet S) : (densLaw f).real S = ∫ x in S, f x := by
  have h := integral_densLaw hf h0 (S.indicator fun _ => (1:ℝ))
  rw [integral_indicator_const _ hS, smul_eq_mul, mul_one] at h
  rw [h, ← integral_indicator hS]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ S <;> simp [hx]

lemma real_densLaw_const {f : ℝ → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) {l r c : ℝ}
    (hlr : l ≤ r) (h : ∀ x ∈ Icc l r, f x = c) : (densLaw f).real (Icc l r) = c * (r - l) := by
  rw [real_densLaw hf h0 measurableSet_Icc, setIntegral_congr_fun measurableSet_Icc
    (g := fun _ => c) h, setIntegral_const, Real.volume_real_Icc_of_le hlr, smul_eq_mul, mul_comm]

lemma box_in {l r c x : ℝ} (h : x ∈ Icc l r) : box l r c x = c := indicator_of_mem h _
lemma box_out {l r c x : ℝ} (h : x < l ∨ r < x) : box l r c x = 0 :=
  indicator_of_notMem (fun hx => by rcases h with h | h <;> linarith [hx.1, hx.2]) _

theorem F1_interval_check :
    Disjoint (Icc (13/20:ℝ) (3/4)) (Icc (3/10) (1/2)) ∧
    (densLaw F1).real (Icc (13/20) (3/4)) - (densLaw F1).real (Icc (3/10) (1/2)) = 9/20 := by
  refine ⟨disjoint_left.mpr fun x h1 h2 => by linarith [h1.1, h2.2], ?_⟩
  rw [real_densLaw_const F1_meas F1_nonneg (c := 11/2) (by norm_num) (fun x hx => by
      rw [F1, box_in ⟨by linarith [hx.1], by linarith [hx.2]⟩, box_in hx]; norm_num),
    real_densLaw_const F1_meas F1_nonneg (c := 1/2) (by norm_num) (fun x hx => by
      rw [F1, box_in ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        box_out (Or.inl (by linarith [hx.2]))]; norm_num)]
  norm_num

theorem F2_interval_check :
    Disjoint (Icc (13/20:ℝ) (3/4)) (Icc (6/25) (11/25)) ∧
    (densLaw F2).real (Icc (13/20) (3/4)) - (densLaw F2).real (Icc (6/25) (11/25)) = 17/50 := by
  refine ⟨disjoint_left.mpr fun x h1 h2 => by linarith [h1.1, h2.2], ?_⟩
  rw [real_densLaw_const F2_meas F2_nonneg (c := 23/5) (by norm_num) (fun x hx => by
      rw [F2, box_in ⟨by linarith [hx.1], by linarith [hx.2]⟩, box_in hx]; norm_num),
    real_densLaw_const F2_meas F2_nonneg (c := 3/5) (by norm_num) (fun x hx => by
      rw [F2, box_in ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        box_out (Or.inl (by linarith [hx.2]))]; norm_num)]
  norm_num

/-! ## 7. Wang's shifted norm condition `N_3` -/

/-- `D(t) = E(3μ - 2X - t)_+ - E(X - t)_+`. -/
noncomputable def Dgap (ν : Measure ℝ) (μ t : ℝ) : ℝ :=
  (∫ x, max (3 * μ - 2 * x - t) 0 ∂ν) - ∫ x, max (x - t) 0 ∂ν

lemma ramp_up {l r t : ℝ} (hlr : l ≤ r) :
    ∫ x in l..r, max (x - t) 0 = ((max (r - t) 0) ^ 2 - (max (l - t) 0) ^ 2) / 2 := by
  have c : Continuous fun x : ℝ => max (x - t) 0 := by fun_prop
  have lin : ∀ u v : ℝ, u ≤ v → t ≤ u → ∫ x in u..v, max (x - t) 0
      = ((v - t) ^ 2 - (u - t) ^ 2) / 2 := fun u v huv htu => by
    rw [int_lin (c0 := -t) (c1 := 1) huv (fun x hx => by
      rw [max_eq_left (by linarith [hx.1])]; ring)]; ring
  have zero : ∀ u v : ℝ, u ≤ v → v ≤ t → ∫ x in u..v, max (x - t) 0 = 0 := fun u v huv hvt => by
    rw [int_lin (c0 := 0) (c1 := 0) huv (fun x hx => by
      rw [max_eq_right (by linarith [hx.2])]; ring)]; ring
  rcases le_total t l with h1 | h1
  · rw [lin l r hlr h1, max_eq_left (by linarith : 0 ≤ r - t),
      max_eq_left (by linarith : 0 ≤ l - t)]
  rcases le_total t r with h2 | h2
  · rw [int_split c l t r, zero l t h1 le_rfl, lin t r h2 le_rfl,
      max_eq_left (by linarith : 0 ≤ r - t), max_eq_right (by linarith : l - t ≤ 0)]
    ring
  · rw [zero l r hlr h2, max_eq_right (by linarith : r - t ≤ 0),
      max_eq_right (by linarith : l - t ≤ 0)]
    ring

lemma ramp_down {l r s : ℝ} (hlr : l ≤ r) :
    ∫ x in l..r, max (s - x) 0 = ((max (s - l) 0) ^ 2 - (max (s - r) 0) ^ 2) / 2 := by
  have h := intervalIntegral.integral_comp_neg (a := l) (b := r) (fun x => max (x - (-s)) 0)
  have e : (fun x : ℝ => max (-x - -s) 0) = fun x => max (s - x) 0 := by
    funext x; rw [show -x - -s = s - x by ring]
  rw [e, ramp_up (by linarith), show -l - -s = s - l by ring, show -r - -s = s - r by ring] at h
  exact h

lemma reflect_ramp (μ x t : ℝ) :
    max (3 * μ - 2 * x - t) 0 = 2 * max ((3 * μ - t) / 2 - x) 0 := by
  rw [mul_max_of_nonneg _ _ zero_le_two]; congr 1 <;> ring

/-- `E (X - t)_+` for the triangular bump. -/
lemma tri_ramp (t : ℝ) :
    (∫ x in (3/5:ℝ)..(7/10), (100 * x - 60) * max (x - t) 0)
      + (∫ x in (7/10:ℝ)..(4/5), (80 - 100 * x) * max (x - t) 0)
    = 50 / 3 * ((max (4/5 - t) 0) ^ 3 - 2 * (max (7/10 - t) 0) ^ 3 + (max (3/5 - t) 0) ^ 3) := by
  have c1 : Continuous fun x : ℝ => (100 * x - 60) * max (x - t) 0 := by fun_prop
  have c2 : Continuous fun x : ℝ => (80 - 100 * x) * max (x - t) 0 := by fun_prop
  have z : ∀ (w : ℝ → ℝ) (u v : ℝ), u ≤ v → v ≤ t → ∫ x in u..v, w x * max (x - t) 0 = 0 :=
    fun w u v huv hvt => by
      rw [int_lin (c0 := 0) (c1 := 0) huv (fun x hx => by
        rw [max_eq_right (by linarith [hx.2])]; ring)]; ring
  have q : ∀ (p0 p1 u v : ℝ), u ≤ v → t ≤ u → ∫ x in u..v, (p0 + p1 * x) * max (x - t) 0
      = -p0 * t * (v - u) + (p0 - p1 * t) * ((v ^ 2 - u ^ 2) / 2)
        + p1 * ((v ^ 3 - u ^ 3) / 3) := fun p0 p1 u v huv htu =>
    int_quad huv (fun x hx => by rw [max_eq_left (by linarith [hx.1])]; ring)
  have e1 : ∀ x : ℝ, 100 * x - 60 = -60 + 100 * x := fun x => by ring
  have e2 : ∀ x : ℝ, 80 - 100 * x = 80 + (-100) * x := fun x => by ring
  rcases le_total t (3/5) with h1 | h1
  · simp only [e1, e2]
    rw [q _ _ _ _ (by norm_num) h1, q _ _ _ _ (by norm_num) (by linarith),
      max_eq_left (by linarith : 0 ≤ 4/5 - t), max_eq_left (by linarith : 0 ≤ 7/10 - t),
      max_eq_left (by linarith : 0 ≤ 3/5 - t)]
    ring
  rcases le_total t (7/10) with h2 | h2
  · rw [int_split c1 _ t, z _ _ _ h1 le_rfl]
    simp only [e1, e2]
    rw [q _ _ _ _ h2 le_rfl, q _ _ _ _ (by norm_num) h2,
      max_eq_left (by linarith : 0 ≤ 4/5 - t), max_eq_left (by linarith : 0 ≤ 7/10 - t),
      max_eq_right (by linarith : 3/5 - t ≤ 0)]
    ring
  rcases le_total t (4/5) with h3 | h3
  · rw [z _ _ _ (by norm_num) h2, int_split c2 _ t, z _ _ _ h2 le_rfl]
    simp only [e2]
    rw [q _ _ _ _ h3 le_rfl,
      max_eq_left (by linarith : 0 ≤ 4/5 - t), max_eq_right (by linarith : 7/10 - t ≤ 0),
      max_eq_right (by linarith : 3/5 - t ≤ 0)]
    ring
  · rw [z _ _ _ (by norm_num) (by linarith), z _ _ _ (by norm_num) h3,
      max_eq_right (by linarith : 4/5 - t ≤ 0), max_eq_right (by linarith : 7/10 - t ≤ 0),
      max_eq_right (by linarith : 3/5 - t ≤ 0)]
    ring

lemma tri_ramp_down (s : ℝ) :
    (∫ x in (3/5:ℝ)..(7/10), (100 * x - 60) * max (s - x) 0)
      + (∫ x in (7/10:ℝ)..(4/5), (80 - 100 * x) * max (s - x) 0)
    = 50 / 3 * ((max (4/5 - s) 0) ^ 3 - 2 * (max (7/10 - s) 0) ^ 3 + (max (3/5 - s) 0) ^ 3)
      + (s - 7/10) := by
  have e : ∀ x : ℝ, max (s - x) 0 = max (x - s) 0 + (s - x) := fun x => by
    rcases le_total x s with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith : x - s ≤ 0)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith : 0 ≤ x - s)]; ring
  have split : ∀ (w : ℝ → ℝ) (u v : ℝ), Continuous w → ∫ x in u..v, w x * max (s - x) 0
      = (∫ x in u..v, w x * max (x - s) 0) + ∫ x in u..v, w x * (s - x) := fun w u v hw => by
    rw [← intervalIntegral.integral_add]
    · congr 1; funext x; rw [e x]; ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [split _ _ _ (by fun_prop), split _ _ _ (by fun_prop), ← tri_ramp s,
    int_quad (g := fun x => (100 * x - 60) * (s - x)) (c0 := -60 * s) (c1 := 100 * s + 60)
      (c2 := -100) (by norm_num) (fun x _ => by ring),
    int_quad (g := fun x => (80 - 100 * x) * (s - x)) (c0 := 80 * s) (c1 := -100 * s - 80)
      (c2 := 100) (by norm_num) (fun x _ => by ring)]
  ring

lemma pm_l {a : ℝ} (h : 0 ≤ a) : max a 0 = a := max_eq_left h
lemma pm_r {a : ℝ} (h : a ≤ 0) : max a 0 = 0 := max_eq_right h

open Lean Elab Tactic Meta in
/-- Resolve every `max a 0` in the goal by deciding the sign of `a` with `linarith`. -/
elab "ramps" : tactic => do
  for _ in [0:40] do
    let g ← instantiateMVars (← getMainTarget)
    let some t := g.find? (fun e => e.isAppOfArity ``Max.max 4 && !e.hasLooseBVars) | break
    let s ← Term.exprToSyntax (t.getArg! 2)
    withMainContext do
      evalTactic (← `(tactic| first
        | rw [pm_l (a := $s) (by linarith)]
        | rw [pm_r (a := $s) (by linarith)]))

/-- Cubic and quadratic positivity on an interval from the Bernstein basis. -/
macro "bern" l:term:max r:term:max t:ident : tactic =>
  `(tactic| (
    have ha : 0 ≤ $t - $l := by linarith
    have hb : 0 ≤ $r - $t := by linarith
    nlinarith [mul_nonneg ha hb, mul_nonneg ha ha, mul_nonneg hb hb,
      mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg (mul_nonneg ha ha) hb,
      mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg (mul_nonneg hb hb) hb]))

lemma Dgap_step {p μ c t : ℝ} {f : ℝ → ℝ}
    (E : ∀ g : ℝ → ℝ, Continuous g → ∫ x, g x ∂(densLaw f)
      = p * (∫ x in (0:ℝ)..1, g x) + c * ∫ x in (13/20:ℝ)..(3/4), g x) :
    Dgap (densLaw f) μ t =
      2 * (p * (((max ((3*μ-t)/2 - 0) 0) ^ 2 - (max ((3*μ-t)/2 - 1) 0) ^ 2) / 2)
        + c * (((max ((3*μ-t)/2 - 13/20) 0) ^ 2 - (max ((3*μ-t)/2 - 3/4) 0) ^ 2) / 2))
      - (p * (((max (1 - t) 0) ^ 2 - (max (0 - t) 0) ^ 2) / 2)
        + c * (((max (3/4 - t) 0) ^ 2 - (max (13/20 - t) 0) ^ 2) / 2)) := by
  unfold Dgap
  simp only [reflect_ramp]
  rw [integral_const_mul, E _ (by fun_prop), E _ (by fun_prop), ramp_down (by norm_num),
    ramp_down (by norm_num), ramp_up (by norm_num), ramp_up (by norm_num)]

theorem F1_N3 (t : ℝ) : 0 ≤ Dgap (densLaw F1) (3/5) t := by
  rw [Dgap_step (p := 1/2) (c := 5) (fun g hg => E_F1 hg)]
  rcases le_total t (-1/5) with h1 | h1
  · ramps; ring_nf; norm_num
  rcases le_total t 0 with h2 | h2
  · ramps; bern (-1/5) 0 t
  rcases le_total t (3/10) with h3 | h3
  · ramps; bern 0 (3/10) t
  rcases le_total t (1/2) with h4 | h4
  · ramps; bern (3/10) (1/2) t
  rcases le_total t (13/20) with h5 | h5
  · ramps; bern (1/2) (13/20) t
  rcases le_total t (3/4) with h6 | h6
  · ramps; bern (13/20) (3/4) t
  rcases le_total t 1 with h7 | h7
  · ramps; bern (3/4) 1 t
  rcases le_total t (9/5) with h8 | h8
  · ramps; bern 1 (9/5) t
  · ramps; ring_nf; norm_num

theorem F2_N3 (t : ℝ) : 0 ≤ Dgap (densLaw F2) (29/50) t := by
  rw [Dgap_step (p := 3/5) (c := 4) (fun g hg => E_F2 hg)]
  rcases le_total t (-13/50) with h1 | h1
  · ramps; ring_nf; norm_num
  rcases le_total t 0 with h2 | h2
  · ramps; bern (-13/50) 0 t
  rcases le_total t (6/25) with h3 | h3
  · ramps; bern 0 (6/25) t
  rcases le_total t (11/25) with h4 | h4
  · ramps; bern (6/25) (11/25) t
  rcases le_total t (13/20) with h5 | h5
  · ramps; bern (11/25) (13/20) t
  rcases le_total t (3/4) with h6 | h6
  · ramps; bern (13/20) (3/4) t
  rcases le_total t 1 with h7 | h7
  · ramps; bern (3/4) 1 t
  rcases le_total t (87/50) with h8 | h8
  · ramps; bern 1 (87/50) t
  · ramps; ring_nf; norm_num

lemma Dgap_f3 (t : ℝ) : Dgap (densLaw f3) (3/5) t =
    2 * ((1/2) * (((max ((9/5-t)/2 - 0) 0) ^ 2 - (max ((9/5-t)/2 - 1) 0) ^ 2) / 2)
      + (1/2) * (50 / 3 * ((max (4/5 - (9/5-t)/2) 0) ^ 3 - 2 * (max (7/10 - (9/5-t)/2) 0) ^ 3
          + (max (3/5 - (9/5-t)/2) 0) ^ 3) + ((9/5-t)/2 - 7/10)))
    - ((1/2) * (((max (1 - t) 0) ^ 2 - (max (0 - t) 0) ^ 2) / 2)
      + (1/2) * (50 / 3 * ((max (4/5 - t) 0) ^ 3 - 2 * (max (7/10 - t) 0) ^ 3
          + (max (3/5 - t) 0) ^ 3))) := by
  unfold Dgap
  simp only [reflect_ramp]
  rw [integral_const_mul, E_f3 (by fun_prop), E_f3 (by fun_prop), ramp_down (by norm_num),
    ramp_up (by norm_num), tri_ramp, tri_ramp_down, show (3 * (3/5:ℝ) - t) / 2 = (9/5-t)/2 by ring]

theorem f3_N3 (t : ℝ) : 0 ≤ Dgap (densLaw f3) (3/5) t := by
  rw [Dgap_f3]
  rcases le_total t (-1/5) with h1 | h1
  · ramps; ring_nf; norm_num
  rcases le_total t 0 with h2 | h2
  · ramps; bern (-1/5) 0 t
  rcases le_total t (1/5) with h3 | h3
  · ramps; bern 0 (1/5) t
  rcases le_total t (2/5) with h4 | h4
  · ramps; bern (1/5) (2/5) t
  rcases le_total t (3/5) with h5 | h5
  · ramps; bern (2/5) (3/5) t
  rcases le_total t (7/10) with h6 | h6
  · ramps; bern (3/5) (7/10) t
  rcases le_total t (4/5) with h7 | h7
  · ramps; bern (7/10) (4/5) t
  rcases le_total t 1 with h8 | h8
  · ramps; bern (4/5) 1 t
  rcases le_total t (9/5) with h9 | h9
  · ramps; bern 1 (9/5) t
  · ramps; ring_nf; norm_num

/-- `D ≥ 0` gives the convex order `X ≤cx 3μ - 2X`, i.e. `X - μ ≤cx -2 (X - μ)`. -/
theorem convexOrder_of_Dgap {ν : Measure ℝ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hs : ∀ᵐ x ∂ν, x ∈ Icc (0:ℝ) 1) (hμ : ∫ x, x ∂ν = μ) (h1 : 1/3 ≤ μ) (h2 : μ ≤ 2/3)
    (hD : ∀ t, 0 ≤ Dgap ν μ t) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) :
    ∫ x, φ x ∂ν ≤ ∫ x, φ (3 * μ - 2 * x) ∂ν := by
  have cφ : Continuous φ := continuousOn_univ.mp (hφ.continuousOn isOpen_univ)
  have mem : ∀ᵐ x ∂ν, x ∈ Icc (-1:ℝ) 2 ∧ 3 * μ - 2 * x ∈ Icc (-1:ℝ) 2 := hs.mono fun x hx =>
    ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩
  have integ : ∀ g : ℝ → ℝ, Continuous g → Integrable g ν ∧ Integrable (fun x => g (3*μ - 2*x)) ν :=
    fun g hg => ⟨integrable_of_ae_Icc hs hg, integrable_of_ae_Icc hs (hg.comp (by fun_prop))⟩
  refine le_of_forall_pos_le_add fun ε εpos => ?_
  have uc := (isCompact_Icc (a := (-1:ℝ)) (b := 2)).uniformContinuousOn_of_continuous
    cφ.continuousOn
  rw [Metric.uniformContinuousOn_iff] at uc
  obtain ⟨δ, δpos, hδ⟩ := uc (ε/2) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt (3/δ)
  have npos : (0:ℝ) < n := lt_trans (by positivity) hn
  have n1 : 1 ≤ n := Nat.cast_pos.mp npos
  set h : ℝ := 3 / n with hh
  have hpos : 0 < h := by positivity
  have hsmall : h < δ := by
    rw [hh, div_lt_iff₀ npos]; rw [div_lt_iff₀ δpos] at hn; linarith
  set X : ℕ → ℝ := fun k => -1 + k * h with hX
  set S : ℕ → ℝ := fun k => (φ (X (k+1)) - φ (X k)) / h with hS
  have step : ∀ k, X (k+1) - X k = h := fun k => by simp only [hX]; push_cast; ring
  have Smono : ∀ k, S k ≤ S (k+1) := fun k => by
    have := hφ.slope_mono_adjacent (x := X k) (y := X (k+1)) (z := X (k+1+1)) (mem_univ _)
      (mem_univ _) (by linarith [step k]) (by linarith [step (k+1)])
    rwa [step, step] at this
  have Sstep : ∀ k, φ (X k) + S k * h = φ (X (k+1)) := fun k => by
    simp only [hS]; field_simp; ring
  set P : ℝ → ℝ := fun x => φ (X 0) + S 0 * (x - X 0)
      + ∑ i ∈ Finset.range (n - 1), (S (i+1) - S i) * max (x - X (i+1)) 0 with hP
  have cP : Continuous P := by
    rw [hP]; exact (by fun_prop : Continuous fun x => φ (X 0) + S 0 * (x - X 0)).add
      (continuous_finsetSum _ fun i _ => by fun_prop)
  -- the interpolant on each cell
  have tele : ∀ k (x : ℝ), φ (X 0) + S 0 * (x - X 0)
      + ∑ i ∈ Finset.range k, (S (i+1) - S i) * (x - X (i+1)) = φ (X k) + S k * (x - X k) := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, ← Sstep k]
      have e : X (k+1) = X k + h := by linarith [step k]
      rw [e]; ring
  have Xmono : Monotone X := fun i j hij => by
    simp only [hX]; gcongr
  have cell : ∀ k < n, ∀ x ∈ Icc (X k) (X (k+1)), P x = φ (X k) + S k * (x - X k) := by
    intro k hk x hx
    rw [← tele k x, hP]
    simp only
    congr 1
    rw [← Finset.sum_range_add_sum_Ico _ (show k ≤ n - 1 by omega),
      Finset.sum_eq_zero (s := Finset.Ico k (n-1)), add_zero]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [max_eq_left (sub_nonneg.mpr ((Xmono (show i+1 ≤ k by omega)).trans hx.1))]
    · intro i hi
      rw [Finset.mem_Ico] at hi
      rw [max_eq_right (sub_nonpos.mpr (hx.2.trans (Xmono (show k+1 ≤ i+1 by omega)))), mul_zero]
  have Xn : X n = 2 := by simp only [hX, hh]; field_simp; ring
  have X0 : X 0 = -1 := by simp [hX]
  have inI : ∀ k ≤ n, X k ∈ Icc (-1:ℝ) 2 := fun k hk =>
    ⟨X0 ▸ Xmono (Nat.zero_le _), Xn ▸ Xmono hk⟩
  have close : ∀ x ∈ Icc (-1:ℝ) 2, |P x - φ x| ≤ ε/2 := by
    intro x hx
    have ex : ∃ k < n, x ∈ Icc (X k) (X (k+1)) := by
      have : ∀ m, x ≤ X m → 1 ≤ m → ∃ k < m, x ∈ Icc (X k) (X (k+1)) := by
        intro m
        induction m with
        | zero => intro _ h; omega
        | succ m ih =>
          intro hxm _
          by_cases hc : x ≤ X m
          · by_cases hm : 1 ≤ m
            · obtain ⟨k, hk, hk'⟩ := ih hc hm
              exact ⟨k, by omega, hk'⟩
            · have m0 : m = 0 := by omega
              subst m0
              exact ⟨0, by omega, ⟨by rw [X0]; exact hx.1, hxm⟩⟩
          · exact ⟨m, by omega, ⟨(not_le.mp hc).le, hxm⟩⟩
      exact this n (Xn ▸ hx.2) n1
    obtain ⟨k, hk, hxk⟩ := ex
    rw [cell k hk x hxk]
    have near : ∀ j ≤ n, |X j - x| ≤ h → |φ (X j) - φ x| ≤ ε/2 := fun j hj hd => by
      have := hδ (X j) (inI j hj) x hx (by rw [Real.dist_eq]; linarith)
      rw [Real.dist_eq] at this; exact this.le
    have s := step k
    have a := near k hk.le (by rw [abs_le]; constructor <;> linarith [hxk.1, hxk.2])
    have b := near (k+1) hk (by rw [abs_le]; constructor <;> linarith [hxk.1, hxk.2])
    set lam : ℝ := (x - X k) / h with hlam
    have l0 : 0 ≤ lam := div_nonneg (by linarith [hxk.1]) hpos.le
    have l1 : lam ≤ 1 := by rw [hlam, div_le_one hpos]; linarith [hxk.2]
    have e : φ (X k) + S k * (x - X k) - φ x
        = (1 - lam) * (φ (X k) - φ x) + lam * (φ (X (k+1)) - φ x) := by
      simp only [hS, hlam]; ring
    rw [e, abs_le]
    rw [abs_le] at a b
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left a.1 (sub_nonneg.mpr l1),
        mul_le_mul_of_nonneg_left b.1 l0]
    · nlinarith [mul_le_mul_of_nonneg_left a.2 (sub_nonneg.mpr l1),
        mul_le_mul_of_nonneg_left b.2 l0]
  -- the interpolant preserves the order
  have order : ∫ x, P x ∂ν ≤ ∫ x, P (3*μ - 2*x) ∂ν := by
    have lin : Continuous fun x : ℝ => φ (X 0) + S 0 * (x - X 0) := by fun_prop
    have term : ∀ i, Continuous fun x : ℝ => (S (i+1) - S i) * max (x - X (i+1)) 0 :=
      fun i => by fun_prop
    simp only [hP]
    rw [integral_add (integ _ lin).1 (integrable_finsetSum _ fun i _ => (integ _ (term i)).1),
      integral_add (integ _ lin).2 (integrable_finsetSum _ fun i _ => (integ _ (term i)).2),
      integral_finsetSum _ (fun i _ => (integ _ (term i)).1),
      integral_finsetSum _ (fun i _ => (integ _ (term i)).2)]
    refine add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun i _ => ?_)
    · have i1 : Integrable (fun x : ℝ => x) ν := (integ _ continuous_id).1
      have i2 : Integrable (fun x : ℝ => 3*μ - 2*x) ν := (integ _ continuous_id).2
      have m2 : ∫ x, (3*μ - 2*x) ∂ν = μ := by
        rw [integral_sub (integrable_const _) (i1.const_mul _), integral_const,
          integral_const_mul, hμ]
        simp; ring
      have aff : ∀ g : ℝ → ℝ, Integrable g ν → ∫ x, g x ∂ν = μ →
          ∫ x, (φ (X 0) + S 0 * (g x - X 0)) ∂ν = φ (X 0) + S 0 * (μ - X 0) := fun g ig hg => by
        have i3 : Integrable (fun x => S 0 * (g x - X 0)) ν :=
          (ig.sub (integrable_const _)).const_mul _
        rw [integral_add (integrable_const _) i3, integral_const_mul,
          integral_sub ig (integrable_const _), hg]
        simp
      rw [aff _ i1 hμ, aff _ i2 m2]
    · rw [integral_const_mul, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (Smono i))
      have := hD (X (i+1))
      unfold Dgap at this; linarith
  have A : ∫ x, φ x ∂ν ≤ ∫ x, (P x + ε/2) ∂ν :=
    integral_mono_ae (integ _ cφ).1 ((integ _ cP).1.add (integrable_const _))
      (mem.mono fun x hx => by
        have := (abs_le.mp (close x hx.1)).1
        change φ x ≤ P x + ε/2; linarith)
  have B : ∫ x, P (3*μ - 2*x) ∂ν ≤ ∫ x, (φ (3*μ - 2*x) + ε/2) ∂ν :=
    integral_mono_ae (integ _ cP).2 ((integ _ cφ).2.add (integrable_const _))
      (mem.mono fun x hx => by
        have := (abs_le.mp (close _ hx.2)).2
        change P (3*μ - 2*x) ≤ φ (3*μ - 2*x) + ε/2; linarith)
  rw [integral_add (integ _ cP).1 (integrable_const _)] at A
  rw [integral_add (integ _ cφ).2 (integrable_const _)] at B
  simp at A B
  linarith

theorem F1_convexOrder {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) :
    ∫ x, φ x ∂(densLaw F1) ≤ ∫ x, φ (3 * (3/5) - 2 * x) ∂(densLaw F1) :=
  convexOrder_of_Dgap (ae_densLaw F1_meas F1_supp) F1_mean (by norm_num) (by norm_num) F1_N3 hφ
theorem F2_convexOrder {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) :
    ∫ x, φ x ∂(densLaw F2) ≤ ∫ x, φ (3 * (29/50) - 2 * x) ∂(densLaw F2) :=
  convexOrder_of_Dgap (ae_densLaw F2_meas F2_supp) F2_mean (by norm_num) (by norm_num) F2_N3 hφ
theorem f3_convexOrder {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) :
    ∫ x, φ x ∂(densLaw f3) ≤ ∫ x, φ (3 * (3/5) - 2 * x) ∂(densLaw f3) :=
  convexOrder_of_Dgap (ae_densLaw f3_meas f3_supp) f3_mean (by norm_num) (by norm_num) f3_N3 hφ

lemma convex_ramp_rpow {p : ℝ} (hp : 1 ≤ p) (c t : ℝ) (hc : c = 1 ∨ c = -1) :
    ConvexOn ℝ univ fun y : ℝ => (max (c * (y - t)) 0) ^ p := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have key : max (c * (a * x + b * y - t)) 0
      ≤ a * max (c * (x - t)) 0 + b * max (c * (y - t)) 0 := by
    refine max_le ?_ (by positivity)
    have e : c * (a * x + b * y - t) = a * (c * (x - t)) + b * (c * (y - t)) := by
      have : b = 1 - a := by linarith
      rw [this]; ring
    rw [e]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  exact (Real.rpow_le_rpow (le_max_right _ _) key (by linarith)).trans
    ((convexOn_rpow hp).2 (le_max_right _ _ : (0:ℝ) ≤ _) (le_max_right _ _ : (0:ℝ) ≤ _) ha hb hab)

/-- Both inequalities of eq. (14) of Wang (2015), `n = 3`, for every `L^p` norm (`p ≥ 1`),
as inequalities between `p`-th moments, with `s = (3μ - t)/2`. -/
theorem N3_Lp {ν : Measure ℝ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hs : ∀ᵐ x ∂ν, x ∈ Icc (0:ℝ) 1) (hμ : ∫ x, x ∂ν = μ) (h1 : 1/3 ≤ μ) (h2 : μ ≤ 2/3)
    (hD : ∀ t, 0 ≤ Dgap ν μ t) {p : ℝ} (hp : 1 ≤ p) (t : ℝ) :
    (∫ x, (max (x - t) 0) ^ p ∂ν) ^ p⁻¹
      ≤ 2 * (∫ x, (max ((3 * μ - t) / 2 - x) 0) ^ p ∂ν) ^ p⁻¹ ∧
    (∫ x, (max (t - x) 0) ^ p ∂ν) ^ p⁻¹
      ≤ 2 * (∫ x, (max (x - (3 * μ - t) / 2) 0) ^ p ∂ν) ^ p⁻¹ := by
  have p0 : 0 < p := by linarith
  have scale : ∀ (g k : ℝ → ℝ), (∀ x, g x = 2 * k x) → (∀ x, 0 ≤ k x) →
      (∫ x, (g x) ^ p ∂ν) ^ p⁻¹ = 2 * (∫ x, (k x) ^ p ∂ν) ^ p⁻¹ := fun g k e hk => by
    have : (fun x => (g x) ^ p) = fun x => (2:ℝ) ^ p * (k x) ^ p := by
      funext x; rw [e x, Real.mul_rpow zero_le_two (hk x)]
    rw [this, integral_const_mul, Real.mul_rpow (by positivity)
      (integral_nonneg fun x => Real.rpow_nonneg (hk x) _), Real.rpow_rpow_inv zero_le_two p0.ne']
  have mono : ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ → (∀ y, 0 ≤ φ y) →
      (∫ x, φ x ∂ν) ^ p⁻¹ ≤ (∫ x, φ (3 * μ - 2 * x) ∂ν) ^ p⁻¹ := fun φ hφ h0 =>
    Real.rpow_le_rpow (integral_nonneg fun x => h0 x)
      (convexOrder_of_Dgap hs hμ h1 h2 hD hφ) (by positivity)
  constructor
  · have a := mono _ (convex_ramp_rpow hp 1 t (Or.inl rfl))
      (fun y => Real.rpow_nonneg (le_max_right _ _) _)
    simp only [one_mul] at a
    refine a.trans_eq (scale _ _ (fun x => ?_) (fun x => le_max_right _ _))
    exact reflect_ramp μ x t
  · have a := mono _ (convex_ramp_rpow hp (-1) t (Or.inr rfl))
      (fun y => Real.rpow_nonneg (le_max_right _ _) _)
    simp only [neg_one_mul, neg_sub] at a
    refine a.trans_eq (scale _ _ (fun x => ?_) (fun x => le_max_right _ _))
    rw [mul_max_of_nonneg _ _ zero_le_two]; congr 1 <;> ring

/-! ## 8. Comparison with the elementary bounds -/

/-- The mean condition is implied by the `Phi` family. Lower side: `a.e. X ≥ α` and positive mass
above `3μ - 2α` (i.e. `2α + ess sup X > 3μ`). -/
lemma neg_of_mean_violation {ν : Measure ℝ} [IsProbabilityMeasure ν] {w : ℝ → ℝ}
    (hw : Continuous w) (hi : Integrable w ν) (h0 : ∫ x, w x ∂ν = 0) {a : ℝ}
    (ha : ∀ᵐ x ∂ν, w x ≤ a) (hpos : 0 < ν {x | w x < -2 * a}) :
    0 < a ∧ ∫ x, Phi a a 1 (w x) ∂ν < 0 := by
  have apos : 0 < a := by
    by_contra hc
    rw [not_lt] at hc
    have : ∫ x, -w x ∂ν = 0 := by rw [integral_neg, h0, neg_zero]
    have z : (fun x => -w x) =ᵐ[ν] 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae (ha.mono fun x hx => ?_) hi.neg).mp this
      change 0 ≤ -w x; linarith
    have : ν {x | w x < -2 * a} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [z, ha] with x hx hxa
      change -w x = 0 at hx
      change ¬ w x < -2 * a
      linarith
    exact absurd this hpos.ne'
  refine ⟨apos, ?_⟩
  have hL : (0:ℝ) < 1 := one_pos
  have iP : Integrable (fun x => Phi a a 1 (w x)) ν := integrable_Phi_comp apos le_rfl hL hw
  set g : ℝ → ℝ := fun x => -w x / a - Phi a a 1 (w x) with hg
  have ig : Integrable g ν := (hi.neg.div_const a).sub iP
  have strict : ∀ x, w x < -2 * a → 0 < g x := fun x hx => by
    have h2 := Phi_le_two apos le_rfl hL (w x)
    have : 2 < -w x / a := by rw [lt_div_iff₀ apos]; linarith
    simp only [hg]; linarith
  have nn : 0 ≤ᵐ[ν] g := ha.mono fun x hx => by
    change 0 ≤ g x
    rcases lt_or_ge (w x) (-2 * a) with h | h
    · exact (strict x h).le
    · simp only [hg, Phi_mid apos le_rfl hL h hx, sub_self, le_refl]
  have : 0 < ∫ x, g x ∂ν := by
    rw [integral_pos_iff_support_of_nonneg_ae nn ig]
    exact lt_of_lt_of_le hpos (measure_mono fun x hx => (strict x hx).ne')
  simp only [hg] at this
  have ia : Integrable (fun x => -w x / a) ν := hi.neg.div_const a
  rw [integral_sub ia iP, integral_div, integral_neg, h0] at this
  simpa using this

theorem mean_bound_implied_lower {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hi : Integrable (fun x => x) ν) {μ α : ℝ} (hμ : ∫ x, x ∂ν = μ) (hα : ∀ᵐ x ∂ν, α ≤ x)
    (hv : 0 < ν (Ioi (3 * μ - 2 * α))) :
    ∃ a b L, 0 < a ∧ a ≤ b ∧ 0 < L ∧ ∫ x, Phi a b L (μ - x) ∂ν < 0 := by
  have h := neg_of_mean_violation (ν := ν) (w := fun x => μ - x) (by fun_prop)
    ((integrable_const _).sub hi) (by rw [integral_sub (integrable_const _) hi, hμ]; simp)
    (a := μ - α) (hα.mono fun x hx => by linarith)
    (lt_of_lt_of_le hv (measure_mono fun x (hx : 3 * μ - 2 * α < x) => by
      change μ - x < -2 * (μ - α); linarith))
  exact ⟨μ - α, μ - α, 1, h.1, le_rfl, one_pos, h.2⟩

theorem mean_bound_implied_upper {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hi : Integrable (fun x => x) ν) {μ β : ℝ} (hμ : ∫ x, x ∂ν = μ) (hβ : ∀ᵐ x ∂ν, x ≤ β)
    (hv : 0 < ν (Iio (3 * μ - 2 * β))) :
    ∃ a b L, 0 < a ∧ a ≤ b ∧ 0 < L ∧ ∫ x, Phi a b L (x - μ) ∂ν < 0 := by
  have h := neg_of_mean_violation (ν := ν) (w := fun x => x - μ) (by fun_prop)
    (hi.sub (integrable_const _)) (by rw [integral_sub hi (integrable_const _), hμ]; simp)
    (a := β - μ) (hβ.mono fun x hx => by linarith)
    (lt_of_lt_of_le hv (measure_mono fun x (hx : x < 3 * μ - 2 * β) => by
      change x - μ < -2 * (β - μ); linarith))
  exact ⟨β - μ, β - μ, 1, h.1, le_rfl, one_pos, h.2⟩

/-! ### The interval bound is NOT implied: counterexample to "strictly stronger" -/

section Counterexample

variable {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b) (hL : 0 < L)
include ha hab hL

lemma cex_pos : 0 ≤ 19 * Phi a b L (1/5) + 10 * Phi a b L (-19/50) := by
  have m := neg_one_le_Phi ha hab hL
  have hk : (0:ℝ) < 3 / L := by positivity
  rcases lt_or_ge (1/5 : ℝ) a with h1 | h1
  · rw [Phi_mid ha hab hL (by linarith) h1.le, Phi_mid ha hab hL (by linarith) (by linarith)]
    exact le_of_eq (by ring)
  rcases le_or_gt (19/100 : ℝ) a with h2 | h2
  · have e : Phi a b L (-19/50) = (19/50) / a := by
      rw [Phi_mid ha hab hL (by linarith) (by linarith)]; ring
    have : 19/10 ≤ (19/50 : ℝ) / a := by rw [le_div_iff₀ ha]; linarith
    linarith [m (1/5)]
  rcases le_or_gt (19/100 : ℝ) b with h3 | h3
  · rw [Phi_r3 ha hab hL (v := -19/50) (by linarith) (by linarith)]; linarith [m (1/5)]
  have e1 := Phi_right ha hab hL (v := 1/5) (by linarith)
  have e2 := Phi_left ha hab hL (v := -19/50) (by linarith)
  have l1 : min 2 (-1 + 3 / L * (1/5 - b)) ≤ Phi a b L (1/5) := by rw [e1]; exact le_max_right _ _
  have l2 : min 2 (2 + 3 / L * (-19/50 + 2 * b)) ≤ Phi a b L (-19/50) := by
    rw [e2]; exact le_max_right _ _
  have X2 : 2 + 3 / L * (-19/50 + 2 * b) ≤ 2 := by
    nlinarith [mul_nonneg hk.le (show 0 ≤ 19/50 - 2 * b by linarith)]
  rw [min_eq_right X2] at l2
  rcases le_total 2 (-1 + 3 / L * (1/5 - b)) with d | d
  · rw [min_eq_left d] at l1; linarith [m (-19/50)]
  rw [min_eq_right d] at l1
  have : 0 ≤ 3 / L * b := mul_nonneg hk.le (by linarith)
  have id : 19 * (-1 + 3 / L * (1/5 - b)) + 10 * (2 + 3 / L * (-19/50 + 2 * b))
      = 1 + 3 / L * b := by ring
  linarith

lemma cex_neg : 0 ≤ 19 * Phi a b L (-1/5) + 10 * Phi a b L (19/50) := by
  have m := neg_one_le_Phi ha hab hL
  have hk : (0:ℝ) < 3 / L := by positivity
  rcases le_or_gt (19/50 : ℝ) a with h1 | h1
  · rw [Phi_mid ha hab hL (by linarith) h1, Phi_mid ha hab hL (by linarith) (by linarith)]
    exact le_of_eq (by ring)
  rcases le_or_gt (1/10 : ℝ) a with h2 | h2
  · have e : Phi a b L (-1/5) = (1/5) / a := by
      rw [Phi_mid ha hab hL (by linarith) (by linarith)]; ring
    have : 10/19 ≤ (1/5 : ℝ) / a := by rw [le_div_iff₀ ha]; linarith
    linarith [m (19/50)]
  rcases le_or_gt (1/10 : ℝ) b with h3 | h3
  · rw [Phi_r3 ha hab hL (v := -1/5) (by linarith) (by linarith)]; linarith [m (19/50)]
  have e1 := Phi_left ha hab hL (v := -1/5) (by linarith)
  have e2 := Phi_right ha hab hL (v := 19/50) (by linarith)
  have l1 : min 2 (2 + 3 / L * (-1/5 + 2 * b)) ≤ Phi a b L (-1/5) := by
    rw [e1]; exact le_max_right _ _
  have l2 : min 2 (-1 + 3 / L * (19/50 - b)) ≤ Phi a b L (19/50) := by
    rw [e2]; exact le_max_right _ _
  have X1 : 2 + 3 / L * (-1/5 + 2 * b) ≤ 2 := by
    nlinarith [mul_nonneg hk.le (show 0 ≤ 1/5 - 2 * b by linarith)]
  rw [min_eq_right X1] at l1
  rcases le_total 2 (-1 + 3 / L * (19/50 - b)) with d | d
  · rw [min_eq_left d] at l2; linarith [m (-1/5)]
  rw [min_eq_right d] at l2
  have : 0 ≤ 3 / L * b := mul_nonneg hk.le (by linarith)
  have id : 19 * (2 + 3 / L * (-1/5 + 2 * b)) + 10 * (-1 + 3 / L * (19/50 - b))
      = 28 + 28 * (3 / L * b) := by ring
  linarith

end Counterexample

/-- `P(X = 4/5) = 19/29`, `P(X = 11/50) = 10/29`. -/
noncomputable def cexLaw : Measure ℝ :=
  ENNReal.ofReal (19/29) • Measure.dirac (4/5) + ENNReal.ofReal (10/29) • Measure.dirac (11/50)

instance : IsProbabilityMeasure cexLaw := by
  constructor
  simp only [cexLaw, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

lemma int_cex (g : ℝ → ℝ) :
    Integrable g cexLaw ∧ ∫ x, g x ∂cexLaw = (19/29) * g (4/5) + (10/29) * g (11/50) := by
  have i : ∀ (q y : ℝ), Integrable g (ENNReal.ofReal q • Measure.dirac y) := fun q y =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨(i _ _).add_measure (i _ _), ?_⟩
  rw [cexLaw, integral_add_measure (i _ _) (i _ _), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul]

/-- **Counterexample.** A law that satisfies the conclusion of Corollary 1 for every `a, b, L`,
with both signs, but violates the interval bound (and is therefore not 3-CM). So the `Phi`
family is not "strictly stronger" than `P(A) - P(B) ≤ 1/3`. -/
theorem phi_family_does_not_imply_interval_bound :
    Integrable (fun x => x) cexLaw ∧ ∫ x, x ∂cexLaw = 3/5 ∧
    (∀ a b L : ℝ, 0 < a → a ≤ b → 0 < L →
      0 ≤ ∫ x, Phi a b L (x - 3/5) ∂cexLaw ∧ 0 ≤ ∫ x, Phi a b L (3/5 - x) ∂cexLaw) ∧
    Disjoint (Icc (4/5:ℝ) (4/5)) (Icc (3 * (3/5) - 2 * (4/5)) (3 * (3/5) - 2 * (4/5))) ∧
    1/3 < cexLaw.real (Icc (4/5) (4/5))
      - cexLaw.real (Icc (3 * (3/5) - 2 * (4/5)) (3 * (3/5) - 2 * (4/5))) ∧
    ¬ CM3 cexLaw := by
  have mean : ∫ x, x ∂cexLaw = 3/5 := by rw [(int_cex _).2]; norm_num
  have hd : Disjoint (Icc (4/5:ℝ) (4/5))
      (Icc (3 * (3/5) - 2 * (4/5)) (3 * (3/5) - 2 * (4/5))) := by
    norm_num [Icc_self]
  have meas : ∀ y : ℝ, cexLaw.real (Icc y y) = (19/29) * (if (4/5:ℝ) = y then 1 else 0)
      + (10/29) * (if (11/50:ℝ) = y then 1 else 0) := fun y => by
    have h := (int_cex (({y} : Set ℝ).indicator fun _ => 1)).2
    rw [integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul, mul_one] at h
    rw [Icc_self, h]
    simp only [indicator_apply, mem_singleton_iff]
  have gap : 1/3 < cexLaw.real (Icc (4/5) (4/5))
      - cexLaw.real (Icc (3 * (3/5) - 2 * (4/5)) (3 * (3/5) - 2 * (4/5))) := by
    rw [meas, meas]; norm_num
  refine ⟨(int_cex _).1, mean, fun a b L ha hab hL => ?_, hd, gap, fun ⟨c, hc⟩ => ?_⟩
  · have h1 := cex_pos ha hab hL
    have h2 := cex_neg ha hab hL
    rw [(int_cex _).2, (int_cex _).2]
    norm_num only
    constructor <;> linarith
  · have e : c = 3 * (3/5) := by rw [hc.center (int_cex _).1, mean]
    rw [e] at hc
    exact absurd (interval_bound hc hd) (not_le.mpr gap)

/-- The same law with non-degenerate intervals `A = [159/200, 161/200]`, `B = [19/100, 21/100]`. -/
theorem counterexample_nondegenerate :
    Disjoint (Icc (159/200:ℝ) (161/200)) (Icc (3 * (3/5) - 2 * (161/200)) (3 * (3/5) - 2 * (159/200))) ∧
    cexLaw.real (Icc (159/200) (161/200))
      - cexLaw.real (Icc (3 * (3/5) - 2 * (161/200)) (3 * (3/5) - 2 * (159/200))) = 19/29 := by
  refine ⟨disjoint_left.mpr fun x h1 h2 => by linarith [h1.1, h2.2], ?_⟩
  have meas : ∀ l r : ℝ, cexLaw.real (Icc l r) = (19/29) * (if (4/5:ℝ) ∈ Icc l r then 1 else 0)
      + (10/29) * (if (11/50:ℝ) ∈ Icc l r then 1 else 0) := fun l r => by
    have h := (int_cex ((Icc l r).indicator fun _ => 1)).2
    rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_one] at h
    rw [h]
    simp only [indicator_apply]
  rw [meas, meas, if_pos (by constructor <;> norm_num), if_neg (fun h => by
      have := h.1; norm_num at this), if_neg (fun h => by have := h.2; norm_num at this),
    if_neg (fun h => by have := h.2; norm_num at this)]
  norm_num

/-! ## 9. Tightness remark, the overlapping example, Proposition 3 -/

/-- Remark after Theorem 2: at `p = 1/3` the witness `Phi_{a,a,L}` has expectation exactly `0`. -/
theorem tightness {m L : ℝ} (hm : 1/2 < m) (hL : 0 < L) (hm1 : m < 1) (hLm : L ≤ 1 - m) :
    ∫ x, Phi ((2*m-1)/3) ((2*m-1)/3) L (x - (1+m)/3) ∂(Fpm (1/3) m) = 0 := by
  have ha : 0 < (2*m-1)/3 := by linarith
  have c := cPhi (μ := (1+m)/3) ha le_rfl hL
  rw [(integral_Fpm (by norm_num) (by norm_num) c).2,
    int_split c 0 (1 - m - L) 1, int_split c (1 - m - L) (1 - m) 1, int_split c (1 - m) m 1,
    int_split c m (m + L) 1,
    P1 ha le_rfl hL (by linarith) (by linarith),
    P2 ha le_rfl hL (by linarith) (by linarith) (by linarith),
    P4 ha le_rfl hL (by linarith) (by linarith) (by linarith),
    P6 ha le_rfl hL (by linarith) (by linarith) (by linarith),
    P7 ha le_rfl hL (by linarith) (by linarith),
    Phi_r5 ha le_rfl hL (v := m - (1+m)/3) (by linarith) (by linarith)]
  have q1 : (2*m-1) ≠ 0 := by linarith
  have q2 : (-1 + m*2) ≠ 0 := by intro h; apply q1; linarith
  have q3 : (m*2 - 1) ≠ 0 := by intro h; apply q1; linarith
  field_simp
  ring

theorem tightness_at_one {L : ℝ} (hL : 0 < L) :
    ∫ x, Phi (1/3) (1/3) L (x - 2/3) ∂(Fpm (1/3) 1) = 0 := by
  have ha : (0:ℝ) < 1/3 := by norm_num
  have c := cPhi (μ := 2/3) ha le_rfl hL
  rw [(integral_Fpm (by norm_num) (by norm_num) c).2,
    P4 ha le_rfl hL (by norm_num) (by norm_num) (by norm_num),
    Phi_r5 ha le_rfl hL (v := 1 - 2/3) (by norm_num) (by norm_num)]
  norm_num

/-- `(1 - p) U([0,1]) + p U([s,t])`. -/
noncomputable def Fbox (p s t : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • unif 0 1 + ENNReal.ofReal p • unif s t

lemma integral_Fbox {p s t : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hst : s < t) {g : ℝ → ℝ}
    (hg : Continuous g) : ∫ x, g x ∂(Fbox p s t)
      = (1 - p) * (∫ x in (0:ℝ)..1, g x) + p * ((t - s)⁻¹ * ∫ x in s..t, g x) := by
  have i1 : Integrable g (ENNReal.ofReal (1 - p) • unif 0 1) :=
    (integrable_unif_of_continuous one_pos hg).smul_measure ENNReal.ofReal_ne_top
  have i2 : Integrable g (ENNReal.ofReal p • unif s t) :=
    (integrable_unif_of_continuous hst hg).smul_measure ENNReal.ofReal_ne_top
  rw [Fbox, integral_add_measure i1 i2, integral_smul_measure, integral_smul_measure,
    integral_unif01, integral_unif hst, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal h0, smul_eq_mul, smul_eq_mul]

/-- **Proposition 3** (uses the cited theorem of Wang and Wang as a hypothesis). -/
theorem proposition3 (WW : WangWang3) {p s t mu : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1)
    (hp0 : 0 < p) (hp : p < 1/3) (hmu : mu = (1 - p) / 2 + p * (s + t) / 2)
    (h1 : 0 < 3 * mu - t) (h2 : 3 * mu - s ≤ 1)
    (h3 : 2 * p * Real.log ((3 * mu - s) / (3 * mu - t)) ≤ (1 - p) * (t - s)) :
    CM3 (Fbox p s t) := by
  have w : 0 < t - s := by linarith
  have pst := isProb_unif hst
  have p01 := isProb_unif (a := 0) (b := 1) one_pos
  set k : ℝ → ℝ → ℝ := fun x y => if y ∈ Icc 0 (3 * mu - x) then (3 * mu - x)⁻¹ else 0 with hk
  set h : ℝ → ℝ := fun y => (t - s)⁻¹ * ∫ x in s..t, k x y with hh
  have mk : Measurable (Function.uncurry k) := by
    have e : Function.uncurry k = fun q : ℝ × ℝ =>
        ({q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ 3 * mu - q.1}).indicator
          (fun q => (3 * mu - q.1)⁻¹) q := by
      funext q; simp only [Function.uncurry, hk, indicator_apply, mem_setOf_eq, mem_Icc]
    rw [e]
    refine Measurable.indicator (by fun_prop) ?_
    exact (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const.sub measurable_fst))
  have cpos : ∀ x ∈ Icc s t, 0 < 3 * mu - x ∧ 3 * mu - x ≤ 1 := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have kbound : ∀ x ∈ Icc s t, ∀ y, 0 ≤ k x y ∧ k x y ≤ (3 * mu - t)⁻¹ := by
    intro x hx y
    have c := (cpos x hx).1
    simp only [hk]
    split_ifs
    · exact ⟨inv_nonneg.mpr c.le, inv_anti₀ h1 (by linarith [hx.2])⟩
    · exact ⟨le_rfl, inv_nonneg.mpr h1.le⟩
  have hmeas : Measurable h := by
    have : StronglyMeasurable fun y => ∫ x in Ioc s t, k x y :=
      StronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc s t))
        (f := Function.uncurry k) mk.stronglyMeasurable
    have e : h = fun y => (t - s)⁻¹ * ∫ x in Ioc s t, k x y := by
      funext y; simp only [hh, intervalIntegral.integral_of_le hst.le]
    rw [e]; exact this.measurable.const_mul _
  have kint : ∀ y, IntervalIntegrable (fun x => k x y) volume s t := fun y => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le]
    refine Integrable.of_bound (mk.comp (measurable_prodMk_right)).aestronglyMeasurable
      (3 * mu - t)⁻¹ ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun x hx => ?_
    have b := kbound x ⟨hx.1.le, hx.2⟩ y
    rw [Real.norm_eq_abs, abs_of_nonneg b.1]; exact b.2
  have h0 : ∀ y, 0 ≤ h y := fun y => mul_nonneg (inv_nonneg.mpr w.le)
    (intervalIntegral.integral_nonneg hst.le fun x hx => (kbound x hx y).1)
  have hanti : ∀ y z, 0 ≤ y → y ≤ z → h z ≤ h y := by
    intro y z hy hyz
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr w.le)
    refine intervalIntegral.integral_mono_on hst.le (kint z) (kint y) fun x hx => ?_
    have c := (cpos x hx).1
    simp only [hk]
    by_cases hz : z ∈ Icc 0 (3 * mu - x)
    · rw [if_pos hz, if_pos ⟨hy, hyz.trans hz.2⟩]
    · rw [if_neg hz]; split_ifs
      exacts [inv_nonneg.mpr c.le, le_rfl]
  have h_zero : h 0 = (t - s)⁻¹ * Real.log ((3 * mu - s) / (3 * mu - t)) := by
    simp only [hh]
    congr 1
    rw [intervalIntegral.integral_congr (g := fun x => (3 * mu - x)⁻¹)]
    · rw [intervalIntegral.integral_comp_sub_left (fun x => x⁻¹),
        integral_inv_of_pos h1 (by linarith)]
    · intro x hx
      rw [uIcc_of_le hst.le] at hx
      simp only [hk]
      rw [if_pos ⟨le_rfl, (cpos x hx).1.le⟩]
  have h0b : 2 * p * h 0 ≤ 1 - p := by
    rw [h_zero, show 2 * p * ((t - s)⁻¹ * Real.log ((3 * mu - s) / (3 * mu - t)))
      = 2 * p * Real.log ((3 * mu - s) / (3 * mu - t)) / (t - s) by ring, div_le_iff₀ w]
    exact h3
  -- the key identity: `h` is the density of `U([0, 3μ - X₁])`
  have key : ∀ g : ℝ → ℝ, Continuous g → ∫ y in (0:ℝ)..1, h y * g y
      = (t - s)⁻¹ * ∫ x in s..t, (3 * mu - x)⁻¹ * ∫ y in (0:ℝ)..(3 * mu - x), g y := by
    intro g hg
    have inner : ∀ x ∈ Icc s t, ∫ y in (0:ℝ)..1, k x y * g y
        = (3 * mu - x)⁻¹ * ∫ y in (0:ℝ)..(3 * mu - x), g y := by
      intro x hx
      have c := cpos x hx
      have e : (fun y => k x y * g y)
          = (Icc 0 (3 * mu - x)).indicator (fun y => (3 * mu - x)⁻¹ * g y) := by
        funext y; simp only [hk, indicator_apply]; split_ifs <;> simp
      rw [e, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
        setIntegral_indicator measurableSet_Icc, Icc_inter_Icc, max_self, min_eq_right c.2,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le c.1.le,
        intervalIntegral.integral_const_mul]
    have swap : ∫ y in (0:ℝ)..1, (∫ x in s..t, k x y * g y)
        = ∫ x in s..t, ∫ y in (0:ℝ)..1, k x y * g y := by
      refine intervalIntegral_intervalIntegral_swap ?_
      rw [uIoc_of_le zero_le_one, uIoc_of_le hst.le]
      unfold IntegrableOn
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
        hg.continuousOn
      refine Integrable.of_bound ?_ ((3 * mu - t)⁻¹ * C) ?_
      · exact ((mk.comp measurable_swap).mul (hg.measurable.comp measurable_fst)).aestronglyMeasurable
      · rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
        refine ae_of_all _ fun q hq => ?_
        have b := kbound q.2 ⟨hq.2.1.le, hq.2.2⟩ q.1
        change ‖k q.2 q.1 * g q.1‖ ≤ _
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg b.1]
        exact mul_le_mul b.2 (hC _ ⟨hq.1.1.le, hq.1.2⟩) (norm_nonneg _) (inv_nonneg.mpr h1.le)
    have e1 : (fun y => h y * g y) = fun y => (t - s)⁻¹ * ∫ x in s..t, k x y * g y := by
      funext y; simp only [hh, intervalIntegral.integral_mul_const]; ring
    rw [e1, intervalIntegral.integral_const_mul, swap]
    congr 1
    refine intervalIntegral.integral_congr fun x hx => inner x ?_
    rwa [uIcc_of_le hst.le] at hx
  have h_mass : ∫ y in (0:ℝ)..1, h y = 1 := by
    have e := key (fun _ => 1) continuous_const
    simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at e
    rw [e, intervalIntegral.integral_congr (g := fun _ => (1:ℝ))]
    · simp [w.ne']
    · intro x hx
      rw [uIcc_of_le hst.le] at hx
      exact inv_mul_cancel₀ (cpos x hx).1.ne'
  have h_mean : ∫ y in (0:ℝ)..1, h y * y = (3 * mu - (s + t) / 2) / 2 := by
    rw [key (fun y => y) continuous_id, intervalIntegral.integral_congr
      (g := fun x => 3 * mu / 2 + (-1/2) * x)]
    · rw [int_lin hst.le (fun x _ => rfl)]; field_simp; ring
    · intro x hx
      rw [uIcc_of_le hst.le] at hx
      have c := (cpos x hx).1.ne'
      change (3 * mu - x)⁻¹ * ∫ y in (0:ℝ)..(3 * mu - x), y = _
      rw [integral_id]; field_simp; ring
  -- the atom-free analogue of the symmetrised part
  set H := densLaw h with hH
  have mapH : ∀ X : ℝ × ℝ → ℝ, Measurable X →
      (∀ᵐ q ∂(unif s t).prod (unif 0 1), X q ∈ Icc (0:ℝ) 1) →
      (∀ g : ℝ →ᵇ ℝ, ∀ x ∈ Icc s t, ∫ u in (0:ℝ)..1, g (X (x, u))
        = (3 * mu - x)⁻¹ * ∫ y in (0:ℝ)..(3 * mu - x), g y) →
      IsFiniteMeasure H → ((unif s t).prod (unif 0 1)).map X = H := by
    intro X mX bX hX fH
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    have ig : Integrable (fun q => g (X q)) ((unif s t).prod (unif 0 1)) :=
      Integrable.of_bound (g.continuous.measurable.comp mX).aestronglyMeasurable ‖g‖
        (ae_of_all _ fun q => g.norm_coe_le_norm _)
    have eR : ∫ x, g x ∂H = ∫ y in (0:ℝ)..1, h y * g y := by
      rw [hH, integral_densLaw hmeas h0, intervalIntegral.integral_of_le zero_le_one,
        ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      by_cases hy : y ∈ Icc (0:ℝ) 1
      · simp [hy]
      · have z : h y = 0 := by
          simp only [hh]
          rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
          · simp
          · intro x hx
            rw [uIcc_of_le hst.le] at hx
            simp only [hk]
            rw [if_neg fun hm => hy ⟨hm.1, hm.2.trans (cpos x hx).2⟩]
        simp [hy, z]
    rw [integral_map mX.aemeasurable g.continuous.aestronglyMeasurable, integral_prod _ ig,
      integral_unif hst, eR, key g g.continuous]
    congr 1
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hst.le] at hx
    change ∫ y, g (X (x, y)) ∂(unif 0 1) = _
    rw [integral_unif01]; exact hX g x hx
  have fH : IsProbabilityMeasure H := by
    have e : densLaw h = densLaw ((Icc (0:ℝ) 1).indicator h) := by
      unfold densLaw
      congr 1
      funext y
      by_cases hy : y ∈ Icc (0:ℝ) 1
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy]
        have z : h y = 0 := by
          simp only [hh]
          rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
          · simp
          · intro x hx
            rw [uIcc_of_le hst.le] at hx
            simp only [hk]
            rw [if_neg fun hm => hy ⟨hm.1, hm.2.trans (cpos x hx).2⟩]
        rw [z]
    have m1 : ∫ y, (Icc (0:ℝ) 1).indicator h y = 1 := by
      rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one, h_mass]
    rw [hH, e]
    refine isProb_densLaw ?_ (fun y => indicator_nonneg (fun _ _ => h0 _) _) m1
    exact Integrable.of_integral_ne_zero (by rw [m1]; exact one_ne_zero)
  have mX : Measurable fun q : ℝ × ℝ => q.1 := measurable_fst
  have mY : Measurable fun q : ℝ × ℝ => q.2 * (3 * mu - q.1) := by fun_prop
  have mZ : Measurable fun q : ℝ × ℝ => (1 - q.2) * (3 * mu - q.1) := by fun_prop
  have box_ae : ∀ᵐ q ∂(unif s t).prod (unif 0 1), q.1 ∈ Icc s t ∧ q.2 ∈ Icc (0:ℝ) 1 := by
    have a1 : ∀ a b : ℝ, ∀ᵐ x ∂(unif a b), x ∈ Icc a b := fun a b =>
      Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
    exact (Measure.quasiMeasurePreserving_fst.ae (a1 s t)).and
      (Measure.quasiMeasurePreserving_snd.ae (a1 0 1))
  have unit : ∀ x ∈ Icc s t, ∀ u ∈ Icc (0:ℝ) 1, u * (3 * mu - x) ∈ Icc (0:ℝ) 1 := by
    intro x hx u hu
    have c := cpos x hx
    exact ⟨mul_nonneg hu.1 c.1.le, mul_le_one₀ hu.2 c.1.le c.2⟩
  have scale : ∀ g : ℝ →ᵇ ℝ, ∀ x ∈ Icc s t, ∫ u in (0:ℝ)..1, g (u * (3 * mu - x))
      = (3 * mu - x)⁻¹ * ∫ y in (0:ℝ)..(3 * mu - x), g y := fun g x hx => by
    rw [intervalIntegral.integral_comp_mul_right (fun y => g y) (cpos x hx).1.ne']
    simp
  have eY : ((unif s t).prod (unif 0 1)).map (fun q => q.2 * (3 * mu - q.1)) = H :=
    mapH _ mY (box_ae.mono fun q hq => unit _ hq.1 _ hq.2) (fun g x hx => scale g x hx)
      inferInstance
  have eZ : ((unif s t).prod (unif 0 1)).map (fun q => (1 - q.2) * (3 * mu - q.1)) = H := by
    refine mapH _ mZ (box_ae.mono fun q hq => unit _ hq.1 _
      ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩) (fun g x hx => ?_) inferInstance
    change ∫ u in (0:ℝ)..1, g ((1 - u) * (3 * mu - x)) = _
    rw [intervalIntegral.integral_comp_sub_left (fun u => g (u * (3 * mu - x))) 1, sub_self,
      sub_zero]
    exact scale g x hx
  have eX : ((unif s t).prod (unif 0 1)).map (fun q => q.1) = unif s t := by
    change ((unif s t).prod (unif 0 1)).map Prod.fst = _
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have sym := cm3At_symmetrise ((unif s t).prod (unif 0 1)) mX mY mZ (c := 3 * mu)
    (ae_of_all _ fun q => by ring)
  rw [eX, eY, eZ] at sym
  -- the remainder
  have q' : 0 < 1 - 3 * p := by linarith
  set g0 : ℝ → ℝ := (Icc (0:ℝ) 1).indicator (fun y => ((1 - p) - 2 * p * h y) / (1 - 3 * p))
    with hg0
  have g0meas : Measurable g0 :=
    ((measurable_const.sub (hmeas.const_mul _)).div_const _).indicator measurableSet_Icc
  have g0nn : ∀ y, 0 ≤ g0 y := fun y => indicator_nonneg (fun z hz => by
    have := hanti 0 z le_rfl hz.1
    have : 2 * p * h z ≤ 2 * p * h 0 := mul_le_mul_of_nonneg_left this (by linarith)
    exact div_nonneg (by linarith) q'.le) y
  have mono : MonotoneOn g0 (Icc 0 1) := by
    intro x hx y hy hxy
    simp only [hg0, indicator_of_mem hx, indicator_of_mem hy]
    refine div_le_div_of_nonneg_right ?_ q'.le
    have : 2 * p * h y ≤ 2 * p * h x :=
      mul_le_mul_of_nonneg_left (hanti x y hx.1 hxy) (by linarith)
    linarith
  have ih : ∀ g : ℝ → ℝ, Continuous g → IntervalIntegrable (fun y => h y * g y) volume 0 1 := by
    intro g hg
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
      hg.continuousOn
    refine Integrable.of_bound (hmeas.mul hg.measurable).aestronglyMeasurable (h 0 * C) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun y hy => ?_
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (h0 y)]
    exact mul_le_mul (hanti 0 y le_rfl hy.1.le) (hC y ⟨hy.1.le, hy.2⟩) (norm_nonneg _) (h0 0)
  have intg0 : ∀ g : ℝ → ℝ, Continuous g → ∫ y, g0 y * g y
      = ((1 - p) * (∫ y in (0:ℝ)..1, g y) - 2 * p * ∫ y in (0:ℝ)..1, h y * g y)
        / (1 - 3 * p) := by
    intro g hg
    have e : (fun y => g0 y * g y) = (Icc (0:ℝ) 1).indicator
        (fun y => ((1 - p) * g y - 2 * p * (h y * g y)) / (1 - 3 * p)) := by
      funext y; simp only [hg0, indicator_apply]; split_ifs
      · ring
      · simp
    rw [e, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_div,
      intervalIntegral.integral_sub ((hg.intervalIntegrable _ _).const_mul _)
        ((ih g hg).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have mass : ∫ y, g0 y = 1 := by
    have e := intg0 (fun _ => 1) continuous_const
    simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at e
    rw [e, h_mass, div_eq_one_iff_eq q'.ne']; ring
  have mean : ∫ y, y * g0 y = mu := by
    have e := intg0 (fun y => y) continuous_id
    simp only [mul_comm (g0 _)] at e
    rw [e, h_mean, integral_id, div_eq_iff q'.ne']
    linear_combination (-1 : ℝ) * hmu
  have st0 : 0 ≤ p * (s + t) := mul_nonneg hp0.le (by linarith)
  have st1 : p * (s + t) ≤ p * 2 := mul_le_mul_of_nonneg_left (by linarith) hp0.le
  obtain ⟨c, hrem⟩ := WW g0 g0meas g0nn (fun y hy => indicator_of_notMem hy _) mono mass
    (by rw [mean, hmu]; linarith) (by rw [mean, hmu]; linarith)
  have hrp := hrem.isProb
  have c_eq : c = 3 * mu := by
    have ae := ae_densLaw g0meas (fun y hy => indicator_of_notMem hy _)
    rw [hrem.center (integrable_of_ae_Icc ae continuous_id), integral_densLaw g0meas g0nn]
    simp only [mul_comm (g0 _)]
    rw [mean]
  rw [c_eq] at hrem
  refine ⟨3 * mu, ?_⟩
  have mix := cm3At_mix sym hrem (a := ENNReal.ofReal (3 * p)) (b := ENNReal.ofReal (1 - 3 * p))
    (by rw [add_comm]; exact ofReal_add_compl (by linarith) (by linarith))
  have := mix.isProb
  suffices e : ENNReal.ofReal (3 * p) • ((3:ℝ≥0∞)⁻¹ • (unif s t + H + H))
      + ENNReal.ofReal (1 - 3 * p) • densLaw g0 = Fbox p s t by rwa [e] at mix
  have : IsProbabilityMeasure (Fbox p s t) :=
    ⟨by simp [Fbox, ofReal_add_compl hp0.le (by linarith : p ≤ 1)]⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  have j1 : Integrable g (unif s t) := g.integrable _
  have j2 : Integrable g H := g.integrable _
  have i1 : Integrable g (ENNReal.ofReal (3 * p) • ((3:ℝ≥0∞)⁻¹ • (unif s t + H + H))) :=
    (((j1.add_measure j2).add_measure j2).smul_measure (by simp)).smul_measure
      ENNReal.ofReal_ne_top
  have i2 : Integrable g (ENNReal.ofReal (1 - 3 * p) • densLaw g0) :=
    (g.integrable _).smul_measure ENNReal.ofReal_ne_top
  have eH : ∫ x, g x ∂H = ∫ y in (0:ℝ)..1, h y * g y := by
    rw [← eY, integral_map mY.aemeasurable g.continuous.aestronglyMeasurable]
    have ig : Integrable (fun q : ℝ × ℝ => g (q.2 * (3 * mu - q.1))) ((unif s t).prod (unif 0 1)) :=
      Integrable.of_bound (g.continuous.measurable.comp mY).aestronglyMeasurable ‖g‖
        (ae_of_all _ fun q => g.norm_coe_le_norm _)
    rw [integral_prod _ ig, integral_unif hst, key g g.continuous]
    congr 1
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hst.le] at hx
    change ∫ u, g (u * (3 * mu - x)) ∂(unif 0 1) = _
    rw [integral_unif01]; exact scale g x hx
  rw [integral_add_measure i1 i2, integral_smul_measure, integral_smul_measure,
    integral_add_measure (j1.add_measure j2) j2, integral_add_measure j1 j2,
    integral_smul_measure, integral_densLaw g0meas g0nn, intg0 g g.continuous, eH,
    integral_unif hst, integral_Fbox hp0.le (by linarith) hst g.continuous,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal q'.le]
  simp only [smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have q'' : 1 - p * 3 ≠ 0 := by linarith
  field_simp
  ring

/-- Section 3: for `B ⊆ [0,1]` disjoint from `A`, the step witness gives `p ≤ (1/3 + w)/(1 + w)`. -/
theorem step_bound {p s t mu : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hst : s < t) (hs : 0 ≤ s)
    (ht : t ≤ 1) (hmu : mu = (1 - p) / 2 + p * (s + t) / 2) (hb0 : 0 ≤ 3 * mu - 2 * t)
    (hb1 : 3 * mu - 2 * s ≤ 1) (hd : Disjoint (Icc s t) (Icc (3 * mu - 2 * t) (3 * mu - 2 * s)))
    (h : CM3 (Fbox p s t)) : p ≤ (1/3 + (t - s)) / (1 + (t - s)) := by
  have p1 := isProb_unif (a := 0) (b := 1) one_pos
  have p2 := isProb_unif hst
  have hp : IsProbabilityMeasure (Fbox p s t) := ⟨by simp [Fbox, ofReal_add_compl hp0 hp1]⟩
  have w : 0 < t - s := by linarith
  obtain ⟨c, hc⟩ := h
  have mean : ∫ x, x ∂(Fbox p s t) = mu := by
    rw [integral_Fbox (g := fun x => x) hp0 hp1 hst continuous_id, integral_id, integral_id, hmu]
    field_simp
    ring
  have ae : ∀ᵐ x ∂(Fbox p s t), x ∈ Icc (0:ℝ) 1 := by
    have a1 : ∀ a b : ℝ, ∀ᵐ x ∂(unif a b), x ∈ Icc a b := fun a b =>
      Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
    rw [Fbox, ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure (a1 0 1) _, Measure.ae_smul_measure
      ((a1 s t).mono fun x hx => ⟨hs.trans hx.1, hx.2.trans ht⟩) _⟩
  have e : c = 3 * mu := by rw [hc.center (integrable_of_ae_Icc ae continuous_id), mean]
  rw [e] at hc
  have bound := interval_bound hc hd
  -- the two probabilities
  have U : ∀ a b l r : ℝ, a < b → a ≤ l → l ≤ r → r ≤ b →
      (unif a b) (Icc l r) = ENNReal.ofReal ((r - l) / (b - a)) := by
    intro a b l r hab h1 h2 h3
    rw [unif, Measure.smul_apply, Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc h1 h3), Real.volume_Icc, smul_eq_mul, mul_comm,
      ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos (by linarith)]
  have A : (Fbox p s t).real (Icc s t) = (1 - p) * (t - s) + p := by
    rw [measureReal_def, Fbox, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      U 0 1 s t one_pos hs hst.le ht, U s t s t hst le_rfl hst.le le_rfl, div_self w.ne',
      smul_eq_mul, smul_eq_mul, sub_zero, div_one, ENNReal.ofReal_one, mul_one,
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (mul_nonneg (by linarith) w.le) hp0,
      ENNReal.toReal_ofReal (by nlinarith)]
  have B : (Fbox p s t).real (Icc (3 * mu - 2 * t) (3 * mu - 2 * s)) = (1 - p) * (2 * (t - s)) := by
    have z : (unif s t) (Icc (3 * mu - 2 * t) (3 * mu - 2 * s)) = 0 := by
      rw [unif, Measure.smul_apply, Measure.restrict_apply measurableSet_Icc,
        (hd.symm).inter_eq, measure_empty, smul_zero]
    rw [measureReal_def, Fbox, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, z,
      U 0 1 _ _ one_pos hb0 (by linarith) hb1, smul_zero, add_zero, smul_eq_mul, sub_zero, div_one,
      ← ENNReal.ofReal_mul (by linarith),
      ENNReal.toReal_ofReal (mul_nonneg (by linarith) (by linarith))]
    ring
  rw [A, B] at bound
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- Section 5's example where `A` and `B` overlap: `w = 0.15`, `m = 0.60`, `p = 0.48`. -/
theorem overlap_example :
    (∫ x, Phi (321/10000) (455/10000) (4540/10000) (x - 137/250) ∂(Fbox (48/100) (21/40) (27/40))
      < -235/10000) ∧ ¬ CM3 (Fbox (48/100) (21/40) (27/40)) := by
  have ha : (0:ℝ) < 321/10000 := by norm_num
  have hab : (321/10000:ℝ) ≤ 455/10000 := by norm_num
  have hL : (0:ℝ) < 4540/10000 := by norm_num
  have c := cPhi (μ := 137/250) ha hab hL
  have hp : IsProbabilityMeasure (Fbox (48/100) (21/40) (27/40)) := by
    have p1 := isProb_unif (a := 0) (b := 1) one_pos
    have p2 := isProb_unif (a := 21/40) (b := 27/40) (by norm_num)
    exact ⟨by simp [Fbox, ofReal_add_compl (p := 48/100) (by norm_num) (by norm_num)]⟩
  have val : ∫ x, Phi (321/10000) (455/10000) (4540/10000) (x - 137/250)
      ∂(Fbox (48/100) (21/40) (27/40)) < -235/10000 := by
    rw [integral_Fbox (by norm_num) (by norm_num) (by norm_num) c,
      int_split c 0 (3/1000) 1, int_split c (3/1000) (4570/10000) 1,
      int_split c (4570/10000) (4838/10000) 1, int_split c (4838/10000) (5801/10000) 1,
      int_split c (5801/10000) (5935/10000) 1,
      int_split c (21/40) (5801/10000) (27/40), int_split c (5801/10000) (5935/10000) (27/40),
      P1 ha hab hL (by norm_num) (by norm_num),
      P2 ha hab hL (by norm_num) (by norm_num) (by norm_num),
      P3 ha hab hL (by norm_num) (by norm_num) (by norm_num),
      P4 ha hab hL (by norm_num) (by norm_num) (by norm_num),
      P5 ha hab hL (by norm_num) (by norm_num) (by norm_num),
      P6 ha hab hL (by norm_num) (by norm_num) (by norm_num),
      P4 ha hab hL (by norm_num) (by norm_num) (by norm_num),
      P6 ha hab hL (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  refine ⟨val, not_cm3_of_neg ?_ ?_ ha hab hL (lt_trans val (by norm_num))⟩
  · have a1 : ∀ a b : ℝ, a < b → Integrable (fun x => x) (unif a b) := fun a b h =>
      integrable_unif_of_continuous h continuous_id
    exact ((a1 0 1 one_pos).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((a1 _ _ (by norm_num)).smul_measure ENNReal.ofReal_ne_top)
  · rw [integral_Fbox (g := fun x => x) (by norm_num) (by norm_num) (by norm_num) continuous_id,
      integral_id, integral_id]
    norm_num

/-! ## 10. Non-vacuity -/

/-- The hypotheses of Corollary 1 are satisfiable: `U([0,1])` is 3-CM with finite mean. -/
example : CM3 (unif 0 1) ∧ Integrable (fun x => x) (unif 0 1) :=
  ⟨⟨_, cm3At_unif01⟩, integrable_unif_of_continuous one_pos continuous_id⟩
/-- A 3-CM member of the family with `m ≠ 1/2`, with no cited result. -/
example : CM3 (Fpm (1/3) (9/10)) := cm3_Fpm_third ⟨by norm_num, by norm_num⟩
/-- A non-3-CM member, with no cited result. -/
example : ¬ CM3 (Fpm (1/2) (9/10)) := fun h => by
  rcases theorem2_necessity ⟨by norm_num, by norm_num⟩ h with h | h | h <;> norm_num at h
/-- The hypotheses of Proposition 3 are satisfiable (the example of GATE.md). -/
example (WW : WangWang3) : CM3 (Fbox (1/5) (13/20) (3/4)) := by
  refine proposition3 WW (mu := 27/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  have := Real.log_le_sub_one_of_pos (x := (3 * (27/50) - 13/20) / (3 * (27/50) - 3/4))
    (by norm_num)
  norm_num at this ⊢
  linarith

end PuccettiWang

/-! ## Axiom audit -/
section
open PuccettiWang
#print axioms lemma1
#print axioms continuous_Phi
#print axioms cm3_iff_randomVariables
#print axioms corollary1
#print axioms corollary1_randomVariable
#print axioms interval_bound
#print axioms cm3At_unif01
#print axioms cm3_Fpm_half
#print axioms cm3_Fpm_one
#print axioms cm3_Fpm_third
#print axioms theorem2_necessity
#print axioms theorem2_sufficiency
#print axioms theorem2
#print axioms tightness
#print axioms tightness_at_one
#print axioms proposition3
#print axioms step_bound
#print axioms F1_eq
#print axioms F2_eq
#print axioms F1_unimodalDensity
#print axioms F2_unimodalDensity
#print axioms f3_unimodalDensity
#print axioms f3_pos_continuous
#print axioms F1_mean
#print axioms F2_mean
#print axioms f3_mean
#print axioms F1_E_Phi
#print axioms F1_E_Phi'
#print axioms F2_E_Phi
#print axioms f3_components
#print axioms f3_E_Phi
#print axioms F1_not_cm3
#print axioms F2_not_cm3
#print axioms f3_not_cm3
#print axioms weakly_close_to_f3_not_cm3
#print axioms F1_interval_check
#print axioms F2_interval_check
#print axioms F1_N3
#print axioms F2_N3
#print axioms f3_N3
#print axioms convexOrder_of_Dgap
#print axioms F1_convexOrder
#print axioms F2_convexOrder
#print axioms f3_convexOrder
#print axioms N3_Lp
#print axioms mean_bound_implied_lower
#print axioms mean_bound_implied_upper
#print axioms phi_family_does_not_imply_interval_bound
#print axioms counterexample_nondegenerate
#print axioms overlap_example
end
