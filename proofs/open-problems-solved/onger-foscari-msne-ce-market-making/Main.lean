/-
Onger and Foscari, "Equilibria and Learning in Competitive Market Making", arXiv 2610.30891v1.
Mixed Nash and correlated equilibria of the CONTINUOUS game, without their regularity assumption.
`all_equilibria_trivial`: with one fixed point of the zero-profit midpoint map, every correlated
equilibrium has the pure-equilibrium quotes. `other_equilibrium`: without that assumption there is
a value without atoms and a mixed equilibrium of two makers whose best quotes are random and are
almost surely not the zero-profit quotes of any fixed point.
`other_equilibrium_full_support`: the same with a density that is positive on all of `[0,1]`.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.ContinuousMap.Compact

open MeasureTheory Set Filter Topology

set_option linter.style.haveILetI false
set_option linter.deprecated false

noncomputable section

namespace OF

/-! ### The value of the asset -/

/-- The law `ν` of the fundamental value `V`: a probability on `[0,1]` without atoms. -/
structure Value (ν : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  noAtoms : NullSingletonClass ν
  supp : ∀ᵐ v ∂ν, v ∈ Icc (0:ℝ) 1

variable {ν : Measure ℝ}

/-- distribution function `P(V ≤ t)` -/
def G (ν : Measure ℝ) (t : ℝ) : ℝ := ν.real (Iic t)
/-- `E V` -/
def mu (ν : Measure ℝ) : ℝ := ∫ v, v ∂ν

/-- Expected profit of the ask side when best ask is `x`, best bid is `y`:
`E[(x - V) 1{V > (x+y)/2}]`. -/
def A (ν : Measure ℝ) (x y : ℝ) : ℝ := ∫ v, (if (x+y)/2 < v then x - v else 0) ∂ν
/-- Expected profit of the bid side: `E[(V - y) 1{V < (x+y)/2}]`. -/
def B (ν : Measure ℝ) (x y : ℝ) : ℝ := ∫ v, (if v < (x+y)/2 then v - y else 0) ∂ν

lemma ae_ne (hV : Value ν) (c : ℝ) : ∀ᵐ v ∂ν, v ≠ c := by
  haveI := hV.noAtoms
  exact compl_mem_ae_iff.2 (measure_singleton c)

lemma int_id (hV : Value ν) : Integrable (fun v : ℝ => v) ν := by
  haveI := hV.prob
  refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
  filter_upwards [hV.supp] with v hv
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hv.1], hv.2⟩

lemma intA (hV : Value ν) (x m : ℝ) :
    Integrable (fun v => if m < v then x - v else 0) ν := by
  haveI := hV.prob
  have h : Integrable (fun v => x - v) ν := (integrable_const x).sub (int_id hV)
  exact h.indicator (measurableSet_Ioi (a := m))

lemma intB (hV : Value ν) (y m : ℝ) :
    Integrable (fun v => if v < m then v - y else 0) ν := by
  haveI := hV.prob
  have h : Integrable (fun v => v - y) ν := (int_id hV).sub (integrable_const y)
  exact h.indicator (measurableSet_Iio (a := m))

lemma cont_AB (hV : Value ν) :
    Continuous (fun p : ℝ × ℝ => A ν p.1 p.2) ∧ Continuous (fun p : ℝ × ℝ => B ν p.1 p.2) := by
  haveI := hV.prob
  constructor
  all_goals
    rw [continuous_iff_continuousAt]
    intro p
  · refine continuousAt_of_dominated (bound := fun _ => |p.1| + 2) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall (fun q => (intA hV q.1 _).aestronglyMeasurable)
    · have : ∀ᶠ q : ℝ × ℝ in 𝓝 p, |q.1| < |p.1| + 1 :=
        (continuous_fst.abs.tendsto p).eventually (gt_mem_nhds (by linarith))
      filter_upwards [this] with q hq
      filter_upwards [hV.supp] with v hv
      rw [Real.norm_eq_abs]
      split_ifs
      · have h1 := abs_sub q.1 v
        have h2 : |v| ≤ 1 := abs_le.2 ⟨by linarith [hv.1], hv.2⟩
        linarith
      · rw [abs_zero]; linarith [abs_nonneg p.1]
    · filter_upwards [ae_ne hV ((p.1+p.2)/2)] with v hv
      have hc : Continuous (fun q : ℝ × ℝ => (q.1+q.2)/2) := by fun_prop
      rcases lt_or_gt_of_ne hv with h | h
      · have : ∀ᶠ q : ℝ × ℝ in 𝓝 p, v < (q.1+q.2)/2 := (hc.tendsto p).eventually (lt_mem_nhds h)
        refine (continuousAt_const (y := (0:ℝ))).congr ?_
        filter_upwards [this] with q hq
        rw [if_neg (not_lt.2 hq.le)]
      · have : ∀ᶠ q : ℝ × ℝ in 𝓝 p, (q.1+q.2)/2 < v := (hc.tendsto p).eventually (gt_mem_nhds h)
        have h2 : ContinuousAt (fun q : ℝ × ℝ => q.1 - v) p := by fun_prop
        refine h2.congr ?_
        filter_upwards [this] with q hq
        rw [if_pos hq]
  · refine continuousAt_of_dominated (bound := fun _ => |p.2| + 2) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall (fun q => (intB hV q.2 _).aestronglyMeasurable)
    · have : ∀ᶠ q : ℝ × ℝ in 𝓝 p, |q.2| < |p.2| + 1 :=
        (continuous_snd.abs.tendsto p).eventually (gt_mem_nhds (by linarith))
      filter_upwards [this] with q hq
      filter_upwards [hV.supp] with v hv
      rw [Real.norm_eq_abs]
      split_ifs
      · have h1 := abs_sub v q.2
        have h2 : |v| ≤ 1 := abs_le.2 ⟨by linarith [hv.1], hv.2⟩
        linarith
      · rw [abs_zero]; linarith [abs_nonneg p.2]
    · filter_upwards [ae_ne hV ((p.1+p.2)/2)] with v hv
      have hc : Continuous (fun q : ℝ × ℝ => (q.1+q.2)/2) := by fun_prop
      rcases lt_or_gt_of_ne hv with h | h
      · have : ∀ᶠ q : ℝ × ℝ in 𝓝 p, v < (q.1+q.2)/2 := (hc.tendsto p).eventually (lt_mem_nhds h)
        have h2 : ContinuousAt (fun q : ℝ × ℝ => v - q.2) p := by fun_prop
        refine h2.congr ?_
        filter_upwards [this] with q hq
        rw [if_pos hq]
      · have : ∀ᶠ q : ℝ × ℝ in 𝓝 p, (q.1+q.2)/2 < v := (hc.tendsto p).eventually (gt_mem_nhds h)
        refine (continuousAt_const (y := (0:ℝ))).congr ?_
        filter_upwards [this] with q hq
        rw [if_neg (not_lt.2 hq.le)]

/-- M1: a higher best bid (still below the ask) hurts the ask side. -/
lemma A_anti (hV : Value ν) {x y y' : ℝ} (h1 : y ≤ y') (h2 : y' ≤ x) : A ν x y' ≤ A ν x y := by
  refine integral_mono (intA hV _ _) (intA hV _ _) (fun v => ?_)
  dsimp only
  split_ifs <;> linarith

/-- M2: a higher best ask (still above the bid) helps the bid side. -/
lemma B_mono (hV : Value ν) {x x' y : ℝ} (h1 : y ≤ x) (h2 : x ≤ x') : B ν x y ≤ B ν x' y := by
  refine integral_mono (intB hV _ _) (intB hV _ _) (fun v => ?_)
  dsimp only
  split_ifs <;> linarith

lemma int_sub (hV : Value ν) (x : ℝ) : ∫ v, (x - v) ∂ν = x - mu ν := by
  haveI := hV.prob
  rw [integral_sub (integrable_const x) (int_id hV)]
  simp [mu]

lemma int_sub' (hV : Value ν) (y : ℝ) : ∫ v, (v - y) ∂ν = mu ν - y := by
  haveI := hV.prob
  rw [integral_sub (int_id hV) (integrable_const y)]
  simp [mu]

/-- An ask below the mean never earns: and it earns zero only if nobody buys. -/
lemma A_nonpos (hV : Value ν) {x y : ℝ} (hx : x ≤ mu ν) : A ν x y ≤ 0 := by
  rcases le_or_gt ((x+y)/2) x with h | h
  · have : A ν x y ≤ ∫ v, (x - v) ∂ν := by
      haveI := hV.prob
      refine integral_mono (intA hV _ _) ((integrable_const x).sub (int_id hV)) (fun v => ?_)
      dsimp only
      split_ifs <;> linarith
    rw [int_sub hV] at this; linarith
  · refine integral_nonpos (fun v => ?_)
    dsimp only [Pi.zero_apply]
    split_ifs <;> linarith

lemma A_zero (hV : Value ν) {x y : ℝ} (hx : x < mu ν) (h0 : A ν x y = 0) :
    x < (x+y)/2 ∧ ∀ᵐ v ∂ν, v < (x+y)/2 := by
  haveI := hV.prob
  have h : x < (x+y)/2 := by
    by_contra h
    push Not at h
    have : A ν x y ≤ ∫ v, (x - v) ∂ν := by
      refine integral_mono (intA hV _ _) ((integrable_const x).sub (int_id hV)) (fun v => ?_)
      dsimp only
      split_ifs <;> linarith
    rw [int_sub hV] at this; linarith
  refine ⟨h, ?_⟩
  have hnn : 0 ≤ᵐ[ν] fun v => -(if (x+y)/2 < v then x - v else 0) := by
    refine Eventually.of_forall (fun v => ?_)
    dsimp only [Pi.zero_apply]
    split_ifs <;> linarith
  have hz : ∫ v, -(if (x+y)/2 < v then x - v else 0) ∂ν = 0 := by
    rw [integral_neg]; unfold A at h0; rw [h0, neg_zero]
  have := (integral_eq_zero_iff_of_nonneg_ae hnn (intA hV _ _).neg).1 hz
  filter_upwards [this, ae_ne hV ((x+y)/2)] with v hv hne
  refine lt_of_le_of_ne (not_lt.1 (fun hc => ?_)) hne
  rw [if_pos hc] at hv
  simp only [Pi.zero_apply] at hv
  linarith

/-- total industry profit is `ask + bid`; lowering nobody: `Π(x,y) - Π(x,c) ≤ (c-y) P(V ≤ (x+c)/2)`. -/
def Pt (ν : Measure ℝ) (x y : ℝ) : ℝ := A ν x y + B ν x y

lemma Pt_eq (hV : Value ν) (x y : ℝ) :
    Pt ν x y = ∫ v, ((x-y)/2 - |v - (x+y)/2|) ∂ν := by
  unfold Pt A B
  rw [← integral_add (intA hV _ _) (intB hV _ _)]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne hV ((x+y)/2)] with v hv
  rcases lt_or_gt_of_ne hv with h | h
  · rw [if_neg (not_lt.2 h.le), if_pos h, abs_of_neg (by linarith)]; ring
  · rw [if_pos h, if_neg (not_lt.2 h.le), abs_of_pos (by linarith)]; ring

lemma int_abs (hV : Value ν) (x y : ℝ) :
    Integrable (fun v => (x-y)/2 - |v - (x+y)/2|) ν := by
  haveI := hV.prob
  exact (integrable_const _).sub ((int_id hV).sub (integrable_const _)).abs

lemma Pt_le (hV : Value ν) {x y c : ℝ} (hyc : y ≤ c) :
    Pt ν x y - Pt ν x c ≤ (c - y) * G ν ((x+c)/2) := by
  haveI := hV.prob
  rw [Pt_eq hV, Pt_eq hV, ← integral_sub (int_abs hV _ _) (int_abs hV _ _)]
  have h2 : (c - y) * G ν ((x+c)/2) = ∫ v, (Iic ((x+c)/2)).indicator (fun _ => c - y) v ∂ν := by
    rw [integral_indicator_const _ measurableSet_Iic]
    simp [G, mul_comm]
  rw [h2]
  refine integral_mono ((int_abs hV _ _).sub (int_abs hV _ _))
    ((integrable_const _).indicator measurableSet_Iic) (fun v => ?_)
  dsimp only
  by_cases h : v ≤ (x+c)/2
  · rw [indicator_of_mem (show v ∈ Iic ((x+c)/2) from h)]
    have := abs_sub_abs_le_abs_sub (v - (x+c)/2) (v - (x+y)/2)
    have e : (v - (x+c)/2) - (v - (x+y)/2) = -((c-y)/2) := by ring
    rw [e, abs_neg, abs_of_nonneg (by linarith : (0:ℝ) ≤ (c-y)/2)] at this
    linarith
  · rw [indicator_of_notMem (show v ∉ Iic ((x+c)/2) from h)]
    push Not at h
    rw [abs_of_pos (by linarith : 0 < v - (x+c)/2), abs_of_pos (by linarith : 0 < v - (x+y)/2)]
    linarith

/-! ### The lower end of the support -/

def vlo (ν : Measure ℝ) : ℝ := sSup {t | G ν t = 0}

lemma G_mono (hV : Value ν) : Monotone (G ν) := by
  haveI := hV.prob
  intro s t h
  exact measureReal_mono (Iic_subset_Iic.2 h)

lemma G_nonneg (t : ℝ) : 0 ≤ G ν t := measureReal_nonneg

lemma G_zero_iff (t : ℝ) (hV : Value ν) : G ν t = 0 ↔ ∀ᵐ v ∂ν, t < v := by
  haveI := hV.prob
  unfold G
  rw [measureReal_eq_zero_iff, ae_iff]
  simp [Iic_def]

lemma vlo_spec (hV : Value ν) :
    (∀ᵐ v ∂ν, vlo ν ≤ v) ∧ (∀ t, vlo ν < t → 0 < G ν t) ∧ 0 ≤ vlo ν ∧ vlo ν < mu ν := by
  haveI := hV.prob
  haveI := hV.noAtoms
  have h0 : G ν 0 = 0 := by
    rw [G_zero_iff 0 hV]
    filter_upwards [hV.supp, ae_ne hV 0] with v hv hne
    exact lt_of_le_of_ne hv.1 (Ne.symm hne)
  have hne : {t | G ν t = 0}.Nonempty := ⟨0, h0⟩
  have hbdd : BddAbove {t | G ν t = 0} := by
    refine ⟨1, fun t ht => ?_⟩
    by_contra h
    push Not at h
    have ht' := (G_zero_iff t hV).1 ht
    have : ∀ᵐ v ∂ν, False := by
      filter_upwards [ht', hV.supp] with v h1 h2
      linarith [h2.2]
    exact this.exists.choose_spec
  have hae : ∀ᵐ v ∂ν, vlo ν ≤ v := by
    obtain ⟨u, _, hu, hmem⟩ := exists_seq_tendsto_sSup hne hbdd
    have : ∀ᵐ v ∂ν, ∀ n, u n < v := ae_all_iff.2 (fun n => (G_zero_iff _ hV).1 (hmem n))
    filter_upwards [this] with v hv
    exact le_of_tendsto' hu (fun n => (hv n).le)
  refine ⟨hae, fun t ht => ?_, le_csSup hbdd h0, ?_⟩
  · refine lt_of_le_of_ne (G_nonneg t) (fun h => ?_)
    have := le_csSup hbdd (show t ∈ {t | G ν t = 0} from h.symm)
    exact absurd this (not_le.2 ht)
  · have hnn : 0 ≤ᵐ[ν] fun v => v - vlo ν := by
      filter_upwards [hae] with v hv
      simpa using hv
    have hle : 0 ≤ ∫ v, (v - vlo ν) ∂ν := integral_nonneg_of_ae hnn
    rw [int_sub' hV] at hle
    refine lt_of_le_of_ne (by linarith) (fun h => ?_)
    have hz : ∫ v, (v - vlo ν) ∂ν = 0 := by rw [int_sub' hV, h, sub_self]
    have := (integral_eq_zero_iff_of_nonneg_ae hnn ((int_id hV).sub (integrable_const _))).1 hz
    have : ∀ᵐ v ∂ν, False := by
      filter_upwards [this, ae_ne hV (vlo ν)] with v h1 h2
      simp only [Pi.zero_apply] at h1
      exact h2 (by linarith)
    exact this.exists.choose_spec

lemma B_ge (hV : Value ν) {x c : ℝ} (hc : c ≤ vlo ν) :
    (vlo ν - c) * G ν ((x+c)/2) ≤ B ν x c := by
  haveI := hV.prob
  haveI := hV.noAtoms
  have h2 : (vlo ν - c) * G ν ((x+c)/2)
      = ∫ v, (Iic ((x+c)/2)).indicator (fun _ => vlo ν - c) v ∂ν := by
    rw [integral_indicator_const _ measurableSet_Iic]
    simp [G, mul_comm]
  rw [h2]
  refine integral_mono_ae ((integrable_const _).indicator measurableSet_Iic) (intB hV _ _) ?_
  filter_upwards [(vlo_spec hV).1, ae_ne hV ((x+c)/2)] with v hv hne
  by_cases h : v ≤ (x+c)/2
  · rw [indicator_of_mem (show v ∈ Iic ((x+c)/2) from h), if_pos (lt_of_le_of_ne h hne)]
    linarith
  · rw [indicator_of_notMem (show v ∉ Iic ((x+c)/2) from h), if_neg (fun h' => h h'.le)]

attribute [local irreducible] A B G

/-! ### The game -/

variable {N : ℕ} [NeZero N]

/-- a quote is `(bid, ask)` with `0 ≤ bid ≤ ask ≤ 1` -/
def Feas (q : ℝ × ℝ) : Prop := 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 1

/-- best (lowest) ask -/
def X (s : Fin N → ℝ × ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i => (s i).2)
/-- best (highest) bid -/
def Y (s : Fin N → ℝ × ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i => (s i).1)
def nA (s : Fin N → ℝ × ℝ) : ℕ := (Finset.univ.filter (fun i => (s i).2 = X s)).card
def nB (s : Fin N → ℝ × ℝ) : ℕ := (Finset.univ.filter (fun i => (s i).1 = Y s)).card

def askPay (ν : Measure ℝ) (s : Fin N → ℝ × ℝ) (i : Fin N) : ℝ :=
  if (s i).2 = X s then A ν (X s) (Y s) / nA s else 0
def bidPay (ν : Measure ℝ) (s : Fin N → ℝ × ℝ) (i : Fin N) : ℝ :=
  if (s i).1 = Y s then B ν (X s) (Y s) / nB s else 0
/-- expected payoff of maker `i`: equal split among the best quotes -/
def u (ν : Measure ℝ) (s : Fin N → ℝ × ℝ) (i : Fin N) : ℝ := askPay ν s i + bidPay ν s i

/-- Correlated equilibrium of the continuous game: a law `π` of quote profiles such that no maker
gains by any measurable rule `φ` that replaces the recommended quote. A mixed Nash equilibrium is
the case where `π` is a product measure. -/
structure IsCE (ν : Measure ℝ) (π : Measure (Fin N → ℝ × ℝ)) : Prop where
  prob : IsProbabilityMeasure π
  feas : ∀ᵐ s ∂π, ∀ i, Feas (s i)
  best : ∀ (i : Fin N) (φ : ℝ × ℝ → ℝ × ℝ), Measurable φ → (∀ q, Feas q → Feas (φ q)) →
    ∫ s, u ν (Function.update s i (φ (s i))) i ∂π ≤ ∫ s, u ν s i ∂π

lemma X_le (s : Fin N → ℝ × ℝ) (i : Fin N) : X s ≤ (s i).2 := Finset.inf'_le _ (Finset.mem_univ i)
lemma le_Y (s : Fin N → ℝ × ℝ) (i : Fin N) : (s i).1 ≤ Y s := Finset.le_sup' (fun i => (s i).1) (Finset.mem_univ i)
lemma le_X {s : Fin N → ℝ × ℝ} {c : ℝ} (h : ∀ i, c ≤ (s i).2) : c ≤ X s :=
  Finset.le_inf' _ _ (fun i _ => h i)
lemma Y_le {s : Fin N → ℝ × ℝ} {c : ℝ} (h : ∀ i, (s i).1 ≤ c) : Y s ≤ c :=
  Finset.sup'_le _ _ (fun i _ => h i)
lemma exX (s : Fin N → ℝ × ℝ) : ∃ i, (s i).2 = X s := by
  obtain ⟨i, _, h⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => (s i).2)
  exact ⟨i, h.symm⟩
lemma exY (s : Fin N → ℝ × ℝ) : ∃ i, (s i).1 = Y s := by
  obtain ⟨i, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => (s i).1)
  exact ⟨i, h.symm⟩
lemma nA_pos (s : Fin N → ℝ × ℝ) : 0 < nA s := by
  obtain ⟨i, h⟩ := exX s
  exact Finset.card_pos.2 ⟨i, by simp [h]⟩
lemma nB_pos (s : Fin N → ℝ × ℝ) : 0 < nB s := by
  obtain ⟨i, h⟩ := exY s
  exact Finset.card_pos.2 ⟨i, by simp [h]⟩

lemma meas_X : Measurable (fun s : Fin N → ℝ × ℝ => X s) := by
  refine measurable_of_Iio (fun t => ?_)
  have : (fun s : Fin N → ℝ × ℝ => X s) ⁻¹' Iio t = ⋃ i, {s | (s i).2 < t} := by
    ext s; simp [X, Finset.inf'_lt_iff]
  rw [this]
  exact MeasurableSet.iUnion (fun i => measurableSet_lt (by fun_prop) measurable_const)
lemma meas_Y : Measurable (fun s : Fin N → ℝ × ℝ => Y s) := by
  refine measurable_of_Ioi (fun t => ?_)
  have : (fun s : Fin N → ℝ × ℝ => Y s) ⁻¹' Ioi t = ⋃ i, {s | t < (s i).1} := by
    ext s; simp [Y, Finset.lt_sup'_iff]
  rw [this]
  exact MeasurableSet.iUnion (fun i => measurableSet_lt measurable_const (by fun_prop))

lemma meas_askPay (hV : Value ν) (i : Fin N) :
    Measurable (fun s : Fin N → ℝ × ℝ => askPay ν s i) := by
  have hn : Measurable (fun s : Fin N → ℝ × ℝ => (nA s : ℝ)) := by
    have : (fun s : Fin N → ℝ × ℝ => (nA s : ℝ))
        = fun s => ∑ j, if (s j).2 = X s then (1:ℝ) else 0 := by
      funext s; simp [nA, Finset.sum_boole]
    rw [this]
    refine Finset.measurable_sum _ (fun j _ => Measurable.ite ?_ measurable_const measurable_const)
    exact measurableSet_eq_fun (by fun_prop) meas_X
  have hA : Measurable (fun s : Fin N → ℝ × ℝ => A ν (X s) (Y s)) :=
    (cont_AB hV).1.measurable.comp (meas_X.prodMk meas_Y)
  exact Measurable.ite (measurableSet_eq_fun (by fun_prop) meas_X) (hA.div hn) measurable_const

lemma meas_bidPay (hV : Value ν) (i : Fin N) :
    Measurable (fun s : Fin N → ℝ × ℝ => bidPay ν s i) := by
  have hn : Measurable (fun s : Fin N → ℝ × ℝ => (nB s : ℝ)) := by
    have : (fun s : Fin N → ℝ × ℝ => (nB s : ℝ))
        = fun s => ∑ j, if (s j).1 = Y s then (1:ℝ) else 0 := by
      funext s; simp [nB, Finset.sum_boole]
    rw [this]
    refine Finset.measurable_sum _ (fun j _ => Measurable.ite ?_ measurable_const measurable_const)
    exact measurableSet_eq_fun (by fun_prop) meas_Y
  have hB : Measurable (fun s : Fin N → ℝ × ℝ => B ν (X s) (Y s)) :=
    (cont_AB hV).2.measurable.comp (meas_X.prodMk meas_Y)
  exact Measurable.ite (measurableSet_eq_fun (by fun_prop) meas_Y) (hB.div hn) measurable_const

lemma bound_AB (hV : Value ν) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |A ν x y| ≤ 1 ∧ |B ν x y| ≤ 1 := by
  haveI := hV.prob
  constructor
  · have := norm_integral_le_of_norm_le_const (μ := ν) (C := 1)
      (f := fun v => if (x+y)/2 < v then x - v else 0) (by
        filter_upwards [hV.supp] with v hv
        rw [Real.norm_eq_abs, abs_le]
        obtain ⟨a, b⟩ := hv; obtain ⟨c, d⟩ := hx
        split_ifs <;> constructor <;> linarith)
    simpa [A] using this
  · have := norm_integral_le_of_norm_le_const (μ := ν) (C := 1)
      (f := fun v => if v < (x+y)/2 then v - y else 0) (by
        filter_upwards [hV.supp] with v hv
        rw [Real.norm_eq_abs, abs_le]
        obtain ⟨a, b⟩ := hv; obtain ⟨c, d⟩ := hy
        split_ifs <;> constructor <;> linarith)
    simpa [B] using this

lemma XY_mem {s : Fin N → ℝ × ℝ} (hs : ∀ i, Feas (s i)) : X s ∈ Icc (0:ℝ) 1 ∧ Y s ∈ Icc (0:ℝ) 1 := by
  obtain ⟨i, hi⟩ := exX s
  obtain ⟨j, hj⟩ := exY s
  have a := hs i
  have b := hs j
  unfold Feas at a b
  rw [← hi, ← hj]
  exact ⟨⟨by linarith [a.1, a.2.1], a.2.2⟩, ⟨b.1, by linarith [b.2.1, b.2.2]⟩⟩

lemma bound_pay (hV : Value ν) {s : Fin N → ℝ × ℝ} (hs : ∀ i, Feas (s i)) (i : Fin N) :
    |askPay ν s i| ≤ 1 ∧ |bidPay ν s i| ≤ 1 := by
  obtain ⟨hx, hy⟩ := XY_mem hs
  have h := bound_AB hV hx hy
  have key : ∀ (z : ℝ) (n : ℕ), 0 < n → |z| ≤ 1 → |z / n| ≤ 1 := by
    intro z n hn hz
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [abs_div, Nat.abs_cast, div_le_one (by linarith)]
    linarith
  constructor
  · unfold askPay; split_ifs
    · exact key _ _ (nA_pos s) h.1
    · simp
  · unfold bidPay; split_ifs
    · exact key _ _ (nB_pos s) h.2
    · simp

section CE
variable {π : Measure (Fin N → ℝ × ℝ)}

lemma int_pay (hV : Value ν) (hπ : IsCE ν π) (i : Fin N) :
    Integrable (fun s => askPay ν s i) π ∧ Integrable (fun s => bidPay ν s i) π := by
  haveI := hπ.prob
  constructor
  · refine Integrable.of_bound (meas_askPay hV i).aestronglyMeasurable 1 ?_
    filter_upwards [hπ.feas] with s hs
    exact (bound_pay hV hs i).1
  · refine Integrable.of_bound (meas_bidPay hV i).aestronglyMeasurable 1 ?_
    filter_upwards [hπ.feas] with s hs
    exact (bound_pay hV hs i).2

/-- the equilibrium condition in the form used: a lower bound of the gain has integral `≤ 0` -/
lemma dev (hV : Value ν) (hπ : IsCE ν π) (i : Fin N) (φ : ℝ × ℝ → ℝ × ℝ) (hm : Measurable φ)
    (hf : ∀ q, Feas q → Feas (φ q)) (f : (Fin N → ℝ × ℝ) → ℝ) (hfi : Integrable f π)
    (hle : ∀ᵐ s ∂π, f s ≤ u ν (Function.update s i (φ (s i))) i - u ν s i) :
    ∫ s, f s ∂π ≤ 0 := by
  haveI := hπ.prob
  have hu : Integrable (fun s => u ν s i) π := (int_pay hV hπ i).1.add (int_pay hV hπ i).2
  have hmu : Measurable (fun s : Fin N → ℝ × ℝ => Function.update s i (φ (s i))) := by
    refine Measurable.of_eval (fun j => ?_)
    by_cases h : j = i
    · subst h; simp only [Function.update_self]; fun_prop
    · simp only [Function.update_of_ne h]; fun_prop
  have hd : Integrable (fun s => u ν (Function.update s i (φ (s i))) i) π := by
    refine Integrable.of_bound
      (((meas_askPay hV i).add (meas_bidPay hV i)).comp hmu).aestronglyMeasurable 2 ?_
    filter_upwards [hπ.feas] with s hs
    have hs' : ∀ j, Feas (Function.update s i (φ (s i)) j) := by
      intro j
      by_cases h : j = i
      · subst h; rw [Function.update_self]; exact hf _ (hs _)
      · rw [Function.update_of_ne h]; exact hs j
    have := bound_pay hV hs' i
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (by linarith [this.1, this.2])
  calc ∫ s, f s ∂π ≤ ∫ s, (u ν (Function.update s i (φ (s i))) i - u ν s i) ∂π :=
        integral_mono_ae hfi (hd.sub hu) hle
    _ ≤ 0 := by
        rw [integral_sub hd hu]
        linarith [hπ.best i φ hm hf]

/-- L1: withdrawing the ask is never better, so ask profit is nonnegative on every set of recommendations. -/
lemma withdraw_ask (hV : Value ν) (hπ : IsCE ν π) (i : Fin N) (W : Set (ℝ × ℝ))
    (hW : MeasurableSet W) [DecidablePred (· ∈ W)] :
    0 ≤ ∫ s, (if s i ∈ W then askPay ν s i else 0) ∂π := by
  haveI := hV.prob
  have hi : Integrable (fun s => if s i ∈ W then askPay ν s i else 0) π := by
    refine ((int_pay hV hπ i).1.indicator (hW.preimage (measurable_pi_apply i))).congr ?_
    exact Eventually.of_forall (fun s => by by_cases h : s i ∈ W <;> simp [h])
  have := dev hV hπ i (fun q => if q ∈ W then (q.1, 1) else q)
    (Measurable.ite hW (by fun_prop) measurable_id)
    (fun q hq => by
      split_ifs
      · exact ⟨hq.1, le_trans hq.2.1 hq.2.2, le_rfl⟩
      · exact hq)
    (fun s => -(if s i ∈ W then askPay ν s i else 0)) hi.neg (by
      filter_upwards [hπ.feas] with s hs
      by_cases h : s i ∈ W
      swap
      · simp [h]
      rw [if_pos h, if_pos h]
      set s' := Function.update s i ((s i).1, 1) with hs'
      have hbid : ∀ j, (s' j).1 = (s j).1 := by
        intro j
        by_cases hj : j = i
        · subst hj; simp [hs']
        · simp [hs', Function.update_of_ne hj]
      have hY : Y s' = Y s := by simp only [Y, hbid]
      have hnB : nB s' = nB s := by simp only [nB, hY, hbid]
      have hXX : X s ≤ X s' := by
        refine le_X (fun j => ?_)
        by_cases hj : j = i
        · subst hj
          simp only [hs', Function.update_self]
          exact le_trans (X_le s j) (hs j).2.2
        · simp only [hs', Function.update_of_ne hj]; exact X_le s j
      have hbp : bidPay ν s i ≤ bidPay ν s' i := by
        unfold bidPay
        rw [hbid, hY, hnB]
        split_ifs with hb
        swap
        · exact le_rfl
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        rcases hXX.eq_or_lt with e | lt
        · rw [e]
        have hia : (s i).2 = X s := by
          obtain ⟨j, hj⟩ := exX s
          by_cases hji : j = i
          · rw [← hji]; exact hj
          exfalso
          have := X_le s' j
          rw [hs', Function.update_of_ne hji, ← hs', hj] at this
          exact absurd this (not_le.2 lt)
        refine B_mono hV ?_ hXX
        rw [← hb, ← hia]
        exact (hs i).2.1
      have hap : 0 ≤ askPay ν s' i := by
        unfold askPay
        split_ifs with ha
        swap
        · exact le_rfl
        have h1 : X s' = 1 := by rw [← ha]; simp [hs']
        refine div_nonneg ?_ (Nat.cast_nonneg _)
        rw [h1]
        unfold A
        refine integral_nonneg_of_ae ?_
        filter_upwards [hV.supp] with v hv
        dsimp only [Pi.zero_apply]
        split_ifs
        · linarith [hv.2]
        · exact le_rfl
      unfold u
      linarith)
  rw [integral_neg] at this
  linarith

end CE

/-! ### The mirror `V ↦ 1 - V`, `(bid, ask) ↦ (1 - ask, 1 - bid)` -/

def mir (ν : Measure ℝ) : Measure ℝ := ν.map (fun v => 1 - v)
def R (q : ℝ × ℝ) : ℝ × ℝ := (1 - q.2, 1 - q.1)
def Rs (s : Fin N → ℝ × ℝ) : Fin N → ℝ × ℝ := fun i => R (s i)

lemma meas_refl : Measurable (fun v : ℝ => 1 - v) := by fun_prop
lemma meas_R : Measurable R := by unfold R; fun_prop
lemma meas_Rs : Measurable (Rs (N := N)) := by
  unfold Rs R; fun_prop
lemma R_R (q : ℝ × ℝ) : R (R q) = q := by simp [R]
lemma Rs_Rs (s : Fin N → ℝ × ℝ) : Rs (Rs s) = s := by funext i; simp [Rs, R_R]
lemma Feas_R {q} (h : Feas q) : Feas (R q) := by
  obtain ⟨a, b, c⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> simp only [R] <;> linarith

lemma ae_mir {P : ℝ → Prop} (hP : MeasurableSet {v | P v}) :
    (∀ᵐ v ∂(mir ν), P v) ↔ ∀ᵐ v ∂ν, P (1 - v) := by
  unfold mir
  exact ae_map_iff meas_refl.aemeasurable hP

lemma mir_value (hV : Value ν) : Value (mir ν) := by
  haveI := hV.prob
  haveI := hV.noAtoms
  refine ⟨?_, ?_, ?_⟩
  · exact (Measure.isProbabilityMeasure_map_iff meas_refl.aemeasurable).2 hV.prob
  · constructor
    intro x
    unfold mir
    rw [Measure.map_apply meas_refl (measurableSet_singleton x)]
    have : (fun v : ℝ => 1 - v) ⁻¹' {x} = {1 - x} := by
      ext v
      simp only [mem_preimage, mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rw [this]
    exact measure_singleton _
  · rw [ae_mir (P := fun v => v ∈ Icc (0:ℝ) 1) measurableSet_Icc]
    filter_upwards [hV.supp] with v hv
    exact ⟨by linarith [hv.2], by linarith [hv.1]⟩

lemma int_mir {f : ℝ → ℝ} (hf : Measurable f) : ∫ v, f v ∂(mir ν) = ∫ v, f (1 - v) ∂ν :=
  integral_map meas_refl.aemeasurable hf.aestronglyMeasurable

lemma mu_mir (hV : Value ν) : mu (mir ν) = 1 - mu ν := by
  unfold mu
  rw [int_mir measurable_id']
  exact int_sub hV 1

lemma A_mir (x y : ℝ) : A (mir ν) x y = B ν (1 - y) (1 - x) := by
  unfold A B
  rw [int_mir (Measurable.ite (measurableSet_Ioi (a := (x+y)/2)) (by fun_prop) measurable_const)]
  refine integral_congr_ae (Eventually.of_forall (fun v => ?_))
  dsimp only
  have : (x+y)/2 < 1 - v ↔ v < ((1-y) + (1-x))/2 := by constructor <;> intro h <;> linarith
  by_cases h : (x+y)/2 < 1 - v
  · rw [if_pos h, if_pos (this.1 h)]; ring
  · rw [if_neg h, if_neg (mt this.2 h)]

lemma B_mir (x y : ℝ) : B (mir ν) x y = A ν (1 - y) (1 - x) := by
  unfold A B
  rw [int_mir (Measurable.ite (measurableSet_Iio (a := (x+y)/2)) (by fun_prop) measurable_const)]
  refine integral_congr_ae (Eventually.of_forall (fun v => ?_))
  dsimp only
  have : 1 - v < (x+y)/2 ↔ ((1-y) + (1-x))/2 < v := by constructor <;> intro h <;> linarith
  by_cases h : 1 - v < (x+y)/2
  · rw [if_pos h, if_pos (this.1 h)]; ring
  · rw [if_neg h, if_neg (mt this.2 h)]

lemma X_Rs (s : Fin N → ℝ × ℝ) : X (Rs s) = 1 - Y s := by
  refine le_antisymm ?_ (le_X (fun i => ?_))
  · obtain ⟨j, hj⟩ := exY s
    have := X_le (Rs s) j
    simp only [Rs, R] at this
    rw [hj] at this
    exact this
  · simp only [Rs, R]; linarith [le_Y s i]
lemma Y_Rs (s : Fin N → ℝ × ℝ) : Y (Rs s) = 1 - X s := by
  refine le_antisymm (Y_le (fun i => ?_)) ?_
  · simp only [Rs, R]; linarith [X_le s i]
  · obtain ⟨j, hj⟩ := exX s
    have := le_Y (Rs s) j
    simp only [Rs, R] at this
    rw [hj] at this
    exact this
lemma iffA (s : Fin N → ℝ × ℝ) (i : Fin N) : (Rs s i).2 = X (Rs s) ↔ (s i).1 = Y s := by
  rw [X_Rs]; simp only [Rs, R]; constructor <;> intro h <;> linarith
lemma iffB (s : Fin N → ℝ × ℝ) (i : Fin N) : (Rs s i).1 = Y (Rs s) ↔ (s i).2 = X s := by
  rw [Y_Rs]; simp only [Rs, R]; constructor <;> intro h <;> linarith
lemma nA_Rs (s : Fin N → ℝ × ℝ) : nA (Rs s) = nB s := by
  unfold nA nB
  exact congrArg _ (Finset.filter_congr (fun i _ => iffA s i))
lemma nB_Rs (s : Fin N → ℝ × ℝ) : nB (Rs s) = nA s := by
  unfold nA nB
  exact congrArg _ (Finset.filter_congr (fun i _ => iffB s i))

lemma askPay_Rs (s : Fin N → ℝ × ℝ) (i : Fin N) : askPay (mir ν) (Rs s) i = bidPay ν s i := by
  unfold askPay bidPay
  rw [if_congr (iffA s i) rfl rfl, nA_Rs, X_Rs, Y_Rs, A_mir, sub_sub_cancel, sub_sub_cancel]
lemma bidPay_Rs (s : Fin N → ℝ × ℝ) (i : Fin N) : bidPay (mir ν) (Rs s) i = askPay ν s i := by
  unfold askPay bidPay
  rw [if_congr (iffB s i) rfl rfl, nB_Rs, X_Rs, Y_Rs, B_mir, sub_sub_cancel, sub_sub_cancel]
lemma u_Rs (s : Fin N → ℝ × ℝ) (i : Fin N) : u (mir ν) (Rs s) i = u ν s i := by
  unfold u; rw [askPay_Rs, bidPay_Rs, add_comm]

lemma mir_CE (hV : Value ν) {π : Measure (Fin N → ℝ × ℝ)} (hπ : IsCE ν π) :
    IsCE (mir ν) (π.map Rs) := by
  haveI := hπ.prob
  have hV' := mir_value hV
  have hfeas : MeasurableSet {s : Fin N → ℝ × ℝ | ∀ i, Feas (s i)} := by
    have : {s : Fin N → ℝ × ℝ | ∀ i, Feas (s i)}
        = ⋂ i, ({s | 0 ≤ (s i).1} ∩ {s | (s i).1 ≤ (s i).2} ∩ {s | (s i).2 ≤ 1}) := by
      ext s; simp [Feas, and_assoc]
    rw [this]
    refine MeasurableSet.iInter (fun i => (MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_))
    · exact measurableSet_le measurable_const (by fun_prop)
    · exact measurableSet_le (by fun_prop) (by fun_prop)
    · exact measurableSet_le (by fun_prop) measurable_const
  refine ⟨(Measure.isProbabilityMeasure_map_iff meas_Rs.aemeasurable).2 hπ.prob, ?_, ?_⟩
  · rw [ae_map_iff meas_Rs.aemeasurable hfeas]
    filter_upwards [hπ.feas] with s hs i
    exact Feas_R (hs i)
  · intro i φ hm hf
    have hmeas : ∀ (ψ : ℝ × ℝ → ℝ × ℝ), Measurable ψ →
        Measurable (fun s : Fin N → ℝ × ℝ => u (mir ν) (Function.update s i (ψ (s i))) i) := by
      intro ψ hψ
      have hmu : Measurable (fun s : Fin N → ℝ × ℝ => Function.update s i (ψ (s i))) := by
        refine Measurable.of_eval (fun j => ?_)
        by_cases h : j = i
        · subst h; simp only [Function.update_self]; fun_prop
        · simp only [Function.update_of_ne h]; fun_prop
      exact ((meas_askPay hV' i).add (meas_bidPay hV' i)).comp hmu
    rw [integral_map meas_Rs.aemeasurable (hmeas φ hm).aestronglyMeasurable,
      integral_map meas_Rs.aemeasurable (f := fun s => u (mir ν) s i)
        (((meas_askPay hV' i).add (meas_bidPay hV' i)).aestronglyMeasurable)]
    have h := hπ.best i (fun q => R (φ (R q))) (meas_R.comp (hm.comp meas_R))
      (fun q hq => Feas_R (hf _ (Feas_R hq)))
    have e : ∀ s : Fin N → ℝ × ℝ, Function.update (Rs s) i (φ (Rs s i))
        = Rs (Function.update s i (R (φ (R (s i))))) := by
      intro s
      funext j
      by_cases hj : j = i
      · subst hj; simp [Rs, R_R]
      · simp [Rs, Function.update_of_ne hj]
    simp only [e, u_Rs]
    exact h

lemma ae_Rs {π : Measure (Fin N → ℝ × ℝ)} {P : (Fin N → ℝ × ℝ) → Prop}
    (h : ∀ᵐ s ∂(π.map Rs), P s) : ∀ᵐ s ∂π, P (Rs s) :=
  ae_of_ae_map meas_Rs.aemeasurable h

/-! ### No correlated equilibrium crosses the mean -/

section CE2
variable {π : Measure (Fin N → ℝ × ℝ)}

open Classical in
lemma ask_below_mean_zero (hV : Value ν) (hπ : IsCE ν π) (i : Fin N) :
    ∀ᵐ s ∂π, (s i).2 < mu ν → askPay ν s i = 0 := by
  set W : Set (ℝ × ℝ) := {q | q.2 < mu ν} with hW
  have hWm : MeasurableSet W := measurableSet_lt measurable_snd measurable_const
  have h0 := withdraw_ask hV hπ i W hWm
  have hi : Integrable (fun s => if s i ∈ W then askPay ν s i else 0) π := by
    refine ((int_pay hV hπ i).1.indicator (hWm.preimage (measurable_pi_apply i))).congr ?_
    exact Eventually.of_forall (fun s => by by_cases h : s i ∈ W <;> simp [h])
  have hle : ∀ s : Fin N → ℝ × ℝ, (if s i ∈ W then askPay ν s i else 0) ≤ 0 := by
    intro s
    split_ifs with h
    swap
    · exact le_rfl
    unfold askPay
    split_ifs with ha
    swap
    · exact le_rfl
    refine div_nonpos_of_nonpos_of_nonneg (A_nonpos hV ?_) (Nat.cast_nonneg _)
    rw [← ha]; exact le_of_lt h
  have hz : ∫ s, -(if s i ∈ W then askPay ν s i else 0) ∂π = 0 := by
    rw [integral_neg]
    have := integral_nonpos (μ := π) (f := fun s => if s i ∈ W then askPay ν s i else 0) hle
    linarith
  have := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun s => neg_nonneg.2 (hle s))) hi.neg).1 hz
  filter_upwards [this] with s hs h
  simp only [Pi.zero_apply, neg_eq_zero] at hs
  rwa [if_pos (show s i ∈ W from h)] at hs

lemma bid_above_mean_zero (hV : Value ν) (hπ : IsCE ν π) (i : Fin N) :
    ∀ᵐ s ∂π, mu ν < (s i).1 → bidPay ν s i = 0 := by
  have := ae_Rs (ask_below_mean_zero (mir_value hV) (mir_CE hV hπ) i)
  filter_upwards [this] with s hs h
  rw [← askPay_Rs (ν := ν)]
  refine hs ?_
  rw [mu_mir hV]; simp only [Rs, R]; linarith

/-- L2: no best ask below the mean, no best bid above it. -/
lemma mean_between (hV : Value ν) (hπ : IsCE ν π) : ∀ᵐ s ∂π, mu ν ≤ X s ∧ Y s ≤ mu ν := by
  haveI := hV.prob
  have key : ∀ {ν : Measure ℝ} (_ : Value ν) {π : Measure (Fin N → ℝ × ℝ)} (_ : IsCE ν π),
      ∀ᵐ s ∂π, mu ν ≤ X s := by
    intro ν hV π hπ
    haveI := hV.prob
    filter_upwards [ae_all_iff.2 (ask_below_mean_zero hV hπ),
      ae_all_iff.2 (bid_above_mean_zero hV hπ)] with s ha hb
    by_contra h
    push Not at h
    obtain ⟨i, hi⟩ := exX s
    obtain ⟨j, hj⟩ := exY s
    have h1 := ha i (hi ▸ h)
    unfold askPay at h1
    rw [if_pos hi] at h1
    have hn : ((nA s : ℝ)) ≠ 0 := by exact_mod_cast (nA_pos s).ne'
    have h2 : A ν (X s) (Y s) = 0 := by
      rcases div_eq_zero_iff.1 h1 with h | h
      · exact h
      · exact absurd h hn
    obtain ⟨h3, h4⟩ := A_zero hV h h2
    have h5 : mu ν ≤ (X s + Y s)/2 := by
      have : mu ν ≤ ∫ _, (X s + Y s)/2 ∂ν :=
        integral_mono_ae (int_id hV) (integrable_const _) (h4.mono (fun v hv => hv.le))
      simpa using this
    have h6 : mu ν < Y s := by linarith
    have h7 := hb j (hj ▸ h6)
    unfold bidPay at h7
    rw [if_pos hj] at h7
    have hn' : ((nB s : ℝ)) ≠ 0 := by exact_mod_cast (nB_pos s).ne'
    have h8 : B ν (X s) (Y s) = 0 := by
      rcases div_eq_zero_iff.1 h7 with h | h
      · exact h
      · exact absurd h hn'
    have h9 : B ν (X s) (Y s) = mu ν - Y s := by
      rw [← int_sub' hV]
      unfold B
      refine integral_congr_ae ?_
      filter_upwards [h4] with v hv
      rw [if_pos hv]
    linarith
  filter_upwards [key hV hπ, ae_Rs (key (mir_value hV) (mir_CE hV hπ))] with s h1 h2
  refine ⟨h1, ?_⟩
  rw [mu_mir hV, X_Rs] at h2
  linarith

/-! ### Competition on the bid side -/

/-- (*) raising every bid below `c` to `c` does not pay on the whole -/
lemma raise_bids (hV : Value ν) (hπ : IsCE ν π) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < mu ν)
    (hBc : ∀ᵐ s ∂π, 0 ≤ B ν (X s) c) (f : (Fin N → ℝ × ℝ) → ℝ) (hf : Integrable f π)
    (hle : ∀ᵐ s ∂π, mu ν ≤ X s → Y s < c →
        f s ≤ ((N:ℝ)-1) * B ν (X s) c - (Pt ν (X s) (Y s) - Pt ν (X s) c))
    (h0 : ∀ᵐ s ∂π, c ≤ Y s → f s ≤ 0) : ∫ s, f s ∂π ≤ 0 := by
  haveI := hπ.prob
  haveI := hV.prob
  classical
  have hmu1 : mu ν ≤ 1 := by
    have : mu ν ≤ ∫ _, (1:ℝ) ∂ν :=
      integral_mono_ae (int_id hV) (integrable_const _) (hV.supp.mono (fun v hv => hv.2))
    simpa using this
  set φ : ℝ × ℝ → ℝ × ℝ := fun q => if q.1 < c then (c, max q.2 c) else q with hφ
  have hφm : Measurable φ :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_const) (by fun_prop) measurable_id
  have hφf : ∀ q, Feas q → Feas (φ q) := by
    intro q hq
    simp only [hφ]
    split_ifs
    · exact ⟨hc0, le_max_right _ _, max_le hq.2.2 (le_trans hc.le hmu1)⟩
    · exact hq
  set g : (Fin N → ℝ × ℝ) → Fin N → ℝ := fun s i => if Y s < c then
      (if (s i).2 = X s then (A ν (X s) c - A ν (X s) (Y s)) / nA s else 0)
        + B ν (X s) c - bidPay ν s i else 0 with hg
  have key : ∀ᵐ s ∂π, mu ν ≤ X s → ∀ i, g s i ≤ u ν (Function.update s i (φ (s i))) i - u ν s i := by
    filter_upwards [hπ.feas, hBc] with s hs hB hX i
    have hai : c ≤ (s i).2 := le_trans hc.le (le_trans hX (X_le s i))
    by_cases hbi : (s i).1 < c
    swap
    · have : ¬ Y s < c := fun h => hbi (lt_of_le_of_lt (le_Y s i) h)
      have e : φ (s i) = s i := by simp only [hφ, if_neg hbi]
      simp only [hg, if_neg this, e, Function.update_eq_self, sub_self, le_refl]
    have e : φ (s i) = (c, (s i).2) := by simp only [hφ, if_pos hbi, max_eq_left hai]
    rw [e]
    set s' := Function.update s i (c, (s i).2) with hs'
    have hask : ∀ j, (s' j).2 = (s j).2 := by
      intro j
      by_cases hj : j = i
      · subst hj; simp [hs']
      · simp [hs', Function.update_of_ne hj]
    have hX' : X s' = X s := by simp only [X, hask]
    have hnA : nA s' = nA s := by simp only [nA, hX', hask]
    have hbi' : (s' i).1 = c := by simp [hs']
    have hbj : ∀ j, j ≠ i → (s' j).1 = (s j).1 := fun j hj => by simp [hs', Function.update_of_ne hj]
    have hbid0 : bidPay ν s i = if Y s < c then bidPay ν s i else 0 := by
      split_ifs with h
      · rfl
      · unfold bidPay
        rw [if_neg]
        intro hh
        exact h (hh ▸ hbi)
    by_cases hY : Y s < c
    · have hY' : Y s' = c := by
        refine le_antisymm (Y_le (fun j => ?_)) (hbi' ▸ le_Y s' i)
        by_cases hj : j = i
        · rw [hj, hbi']
        · rw [hbj j hj]; exact le_trans (le_Y s j) hY.le
      have hnB : nB s' = 1 := by
        unfold nB
        rw [Finset.card_eq_one]
        refine ⟨i, ?_⟩
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hY']
        constructor
        · intro h
          by_contra hj
          rw [hbj j hj] at h
          exact absurd h (ne_of_lt (lt_of_le_of_lt (le_Y s j) hY))
        · intro h; rw [h, hbi']
      have h1 : bidPay ν s' i = B ν (X s) c := by
        unfold bidPay
        rw [hbi', hY', if_pos rfl, hX', hnB, Nat.cast_one, div_one]
      have h2 : askPay ν s' i - askPay ν s i
          = if (s i).2 = X s then (A ν (X s) c - A ν (X s) (Y s)) / nA s else 0 := by
        unfold askPay
        rw [hask, hX', hnA, hY']
        split_ifs
        · rw [sub_div]
        · rw [sub_zero]
      simp only [hg, if_pos hY]
      unfold u
      rw [h1, ← h2]
      linarith
    · have hcY : c ≤ Y s := not_lt.1 hY
      have hY' : Y s' = Y s := by
        refine le_antisymm (Y_le (fun j => ?_)) (Finset.sup'_le _ _ (fun j _ => ?_))
        · by_cases hj : j = i
          · rw [hj, hbi']; exact hcY
          · rw [hbj j hj]; exact le_Y s j
        · by_cases hj : j = i
          · rw [hj]
            exact le_trans (le_of_lt (lt_of_lt_of_le hbi hcY)) (by
              obtain ⟨k, hk⟩ := exY s
              have hki : k ≠ i := by
                intro h
                rw [h] at hk
                exact absurd (hk ▸ hbi) (not_lt.2 hcY)
              rw [← hk, ← hbj k hki]; exact le_Y s' k)
          · rw [← hbj j hj]; exact le_Y s' j
      have h2 : askPay ν s' i = askPay ν s i := by
        unfold askPay; rw [hask, hX', hnA, hY']
      have h3 : bidPay ν s i = 0 := by rw [hbid0, if_neg hY]
      have h4 : 0 ≤ bidPay ν s' i := by
        unfold bidPay
        rw [hbi', hY', hX']
        split_ifs with h
        · rw [← h]; exact div_nonneg hB (Nat.cast_nonneg _)
        · exact le_rfl
      simp only [hg, if_neg hY]
      unfold u
      rw [h2, h3]
      linarith
  have hsum : ∀ s : Fin N → ℝ × ℝ, Y s < c → ∑ i, g s i
      = ((N:ℝ)-1) * B ν (X s) c - (Pt ν (X s) (Y s) - Pt ν (X s) c) := by
    intro s hY
    have hA : (∑ i, if (s i).2 = X s then (A ν (X s) c - A ν (X s) (Y s)) / nA s else 0)
        = A ν (X s) c - A ν (X s) (Y s) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hn : ((nA s : ℝ)) ≠ 0 := by exact_mod_cast (nA_pos s).ne'
      exact mul_div_cancel₀ _ hn
    have hB : ∑ i, bidPay ν s i = B ν (X s) (Y s) := by
      unfold bidPay
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hn : ((nB s : ℝ)) ≠ 0 := by exact_mod_cast (nB_pos s).ne'
      exact mul_div_cancel₀ _ hn
    simp only [hg, if_pos hY, Finset.sum_sub_distrib, Finset.sum_add_distrib, hA, hB,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Pt]
    ring
  have hX := (mean_between hV hπ).mono (fun s h => h.1)
  have hgi : ∀ i, Integrable (fun s => g s i) π := by
    intro i
    have hAc : Measurable (fun s : Fin N → ℝ × ℝ => A ν (X s) c) :=
      (cont_AB hV).1.measurable.comp (meas_X.prodMk measurable_const)
    have hBm : Measurable (fun s : Fin N → ℝ × ℝ => B ν (X s) c) :=
      (cont_AB hV).2.measurable.comp (meas_X.prodMk measurable_const)
    have hAm : Measurable (fun s : Fin N → ℝ × ℝ => A ν (X s) (Y s)) :=
      (cont_AB hV).1.measurable.comp (meas_X.prodMk meas_Y)
    have hn : Measurable (fun s : Fin N → ℝ × ℝ => (nA s : ℝ)) := by
      have : (fun s : Fin N → ℝ × ℝ => (nA s : ℝ))
          = fun s => ∑ j, if (s j).2 = X s then (1:ℝ) else 0 := by
        funext s; simp [nA, Finset.sum_boole]
      rw [this]
      refine Finset.measurable_sum _ (fun j _ => Measurable.ite ?_ measurable_const measurable_const)
      exact measurableSet_eq_fun (by fun_prop) meas_X
    have hm : Measurable (fun s => g s i) := by
      simp only [hg]
      exact Measurable.ite (measurableSet_lt meas_Y measurable_const)
        (((Measurable.ite (measurableSet_eq_fun (by fun_prop) meas_X) ((hAc.sub hAm).div hn)
          measurable_const).add hBm).sub (meas_bidPay hV i)) measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable 4 ?_
    filter_upwards [hπ.feas] with s hs
    obtain ⟨hx, hy⟩ := XY_mem hs
    have hcm : c ∈ Icc (0:ℝ) 1 := ⟨hc0, le_trans hc.le hmu1⟩
    have h1 := bound_AB hV hx hcm
    have h2 := bound_AB hV hx hy
    have h3 := (bound_pay hV hs i).2
    have h4 : |if (s i).2 = X s then (A ν (X s) c - A ν (X s) (Y s)) / nA s else 0| ≤ 2 := by
      split_ifs
      · have hn1 : (1:ℝ) ≤ nA s := by exact_mod_cast nA_pos s
        rw [abs_div, Nat.abs_cast]
        refine (div_le_self (abs_nonneg _) hn1).trans ?_
        exact (abs_sub _ _).trans (by linarith [h1.1, h2.1])
      · simp
    simp only [hg, Real.norm_eq_abs]
    split_ifs at h4 ⊢
    all_goals
      first
        | (rw [abs_zero]; norm_num)
        | (refine (abs_sub _ _).trans ?_
           refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
           linarith [h1.2])
  have hdev : ∀ i, ∫ s, g s i ∂π ≤ 0 := by
    intro i
    refine dev hV hπ i φ hφm hφf _ (hgi i) ?_
    filter_upwards [key, hX] with s h h'
    exact h h' i
  have htot : ∫ s, ∑ i, g s i ∂π ≤ 0 := by
    rw [integral_finsetSum _ (fun i _ => hgi i)]
    exact Finset.sum_nonpos (fun i _ => hdev i)
  refine le_trans (integral_mono_ae hf (integrable_finsetSum _ (fun i _ => hgi i)) ?_) htot
  filter_upwards [hle, h0, hX] with s h1 h2 h3
  by_cases hY : Y s < c
  · rw [hsum s hY]; exact h1 h3 hY
  · have : ∑ i, g s i = 0 := by simp [hg, hY]
    rw [this]; exact h2 (not_lt.1 hY)

/-- L4a: no best bid below the support of `V`. -/
lemma Y_ge_vlo (hV : Value ν) (hπ : IsCE ν π) (hN : 2 ≤ N) : ∀ᵐ s ∂π, vlo ν ≤ Y s := by
  haveI := hπ.prob
  haveI := hV.prob
  classical
  obtain ⟨hvae, hGpos, hv0, hvmu⟩ := vlo_spec hV
  set T : ℝ → Prop := fun c => ∀ᵐ s ∂π, Y s < c → G ν ((X s + c)/2) = 0 with hT
  have hmb := mean_between hV hπ
  have hY0 : ∀ᵐ s ∂π, 0 ≤ Y s := hπ.feas.mono (fun s hs => (XY_mem hs).2.1)
  have hN1 : (1:ℝ) ≤ (N:ℝ) - 1 := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hTmono : ∀ c c', c' ≤ c → T c → T c' := by
    intro c c' h hc
    filter_upwards [hc] with s hs hY
    refine le_antisymm ?_ (G_nonneg _)
    rw [← hs (lt_of_lt_of_le hY h)]
    exact G_mono hV (by linarith)
  have hstep : ∀ c, c < vlo ν → T c := by
    set S : Set ℝ := {c | c < vlo ν ∧ T c} with hS
    have hneg : ∀ c, c < 0 → c ∈ S := by
      intro c hc
      refine ⟨by linarith, ?_⟩
      filter_upwards [hY0] with s hs hY
      linarith
    have hne : S.Nonempty := ⟨-1, hneg _ (by norm_num)⟩
    have hbdd : BddAbove S := ⟨vlo ν, fun c hc => hc.1.le⟩
    set τ := sSup S with hτ
    have hτv : τ ≤ vlo ν := csSup_le hne (fun c hc => hc.1.le)
    have hτ0 : 0 ≤ τ := by
      by_contra h
      push Not at h
      have := le_csSup hbdd (hneg (τ/2) (by linarith))
      linarith
    have hτeq : τ = vlo ν := by
      by_contra h
      have hlt : τ < vlo ν := lt_of_le_of_ne hτv h
      set δ := (vlo ν - τ)/4 with hδ
      have hδ0 : 0 < δ := by rw [hδ]; linarith
      set c := τ + δ with hc
      have hcv : c < vlo ν := by rw [hc, hδ]; linarith
      obtain ⟨c', hc'S, hc'⟩ := exists_lt_of_lt_csSup hne (show τ - δ < sSup S by rw [← hτ]; linarith)
      have hc'τ : c' ≤ τ := le_csSup hbdd hc'S
      have hcc : c - c' ≤ 2*δ := by rw [hc]; linarith
      set k := ((N:ℝ)-1) * (vlo ν - c) - (c - c') with hk
      have hk0 : 0 < k := by
        have h1 : vlo ν - c = 3*δ := by rw [hc, hδ]; ring
        have h2 : (3*δ) ≤ ((N:ℝ)-1) * (3*δ) := le_mul_of_one_le_left (by linarith) hN1
        rw [hk, h1]; linarith
      have hGm : Measurable (fun s : Fin N → ℝ × ℝ => G ν ((X s + c)/2)) :=
        (G_mono hV).measurable.comp (by have := meas_X (N := N); fun_prop)
      set f : (Fin N → ℝ × ℝ) → ℝ := fun s => if Y s < c then k * G ν ((X s + c)/2) else 0 with hf
      have hfm : Measurable f :=
        Measurable.ite (measurableSet_lt meas_Y measurable_const) (hGm.const_mul k) measurable_const
      have hfi : Integrable f π := by
        refine Integrable.of_bound hfm.aestronglyMeasurable k (Eventually.of_forall (fun s => ?_))
        have h1 : G ν ((X s + c)/2) ≤ 1 := by unfold G; exact measureReal_le_one
        simp only [hf, Real.norm_eq_abs]
        split_ifs
        · rw [abs_of_nonneg (mul_nonneg hk0.le (G_nonneg _))]
          exact mul_le_of_le_one_right hk0.le h1
        · rw [abs_zero]; exact hk0.le
      have hBc : ∀ᵐ s ∂π, 0 ≤ B ν (X s) c := by
        refine Eventually.of_forall (fun s => le_trans ?_ (B_ge hV hcv.le))
        exact mul_nonneg (by linarith) (G_nonneg _)
      have hfle : ∫ s, f s ∂π ≤ 0 := by
        refine raise_bids hV hπ (by rw [hc]; linarith) (lt_trans hcv hvmu) hBc f hfi ?_ ?_
        · filter_upwards [hc'S.2] with s hs hX hY
          have hB := B_ge hV (x := X s) hcv.le
          have hP : Pt ν (X s) (Y s) - Pt ν (X s) c ≤ (c - c') * G ν ((X s + c)/2) := by
            rcases le_or_gt c' (Y s) with h1 | h1
            · exact le_trans (Pt_le hV hY.le)
                (mul_le_mul_of_nonneg_right (by linarith) (G_nonneg _))
            · have a1 := Pt_le hV (x := X s) h1.le
              rw [hs h1, mul_zero] at a1
              have a2 := Pt_le hV (x := X s) (show c' ≤ c by rw [hc]; linarith)
              linarith
          have := mul_le_mul_of_nonneg_left hB (show (0:ℝ) ≤ (N:ℝ)-1 by linarith)
          simp only [hf, if_pos hY, hk]
          nlinarith [this, hP]
        · exact Eventually.of_forall (fun s h => by simp only [hf, if_neg (not_lt.2 h), le_refl])
      have hf0 : 0 ≤ᵐ[π] f := by
        refine Eventually.of_forall (fun s => ?_)
        simp only [hf, Pi.zero_apply]
        split_ifs
        · exact mul_nonneg hk0.le (G_nonneg _)
        · exact le_rfl
      have hz : ∫ s, f s ∂π = 0 := le_antisymm hfle (integral_nonneg_of_ae hf0)
      have hTc : T c := by
        filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hf0 hfi).1 hz] with s hs hY
        simp only [hf, if_pos hY, Pi.zero_apply] at hs
        rcases mul_eq_zero.1 hs with h | h
        · exact absurd h hk0.ne'
        · exact h
      have := le_csSup hbdd (show c ∈ S from ⟨hcv, hTc⟩)
      rw [← hτ, hc] at this
      linarith
    intro c hc
    obtain ⟨c', hc'S, hc'⟩ := exists_lt_of_lt_csSup hne (show c < sSup S by rw [← hτ, hτeq]; exact hc)
    exact hTmono c' c hc'.le hc'S.2
  have hfin : ∀ c, 2 * vlo ν - mu ν < c → c < vlo ν → ∀ᵐ s ∂π, c ≤ Y s := by
    intro c h1 h2
    filter_upwards [hstep c h2, hmb] with s hs hm
    by_contra h
    push Not at h
    have h3 := hs h
    have h4 := hGpos ((X s + c)/2) (by linarith [hm.1])
    linarith
  set l := max (2 * vlo ν - mu ν) (vlo ν - 1) with hl
  have hlv : l < vlo ν := max_lt (by linarith) (by linarith)
  obtain ⟨c, _, hcm, hct⟩ := exists_seq_strictMono_tendsto' hlv
  have : ∀ᵐ s ∂π, ∀ n, c n ≤ Y s :=
    ae_all_iff.2 (fun n => hfin _ (lt_of_le_of_lt (le_max_left _ _) (hcm n).1) (hcm n).2)
  filter_upwards [this] with s hs
  exact le_of_tendsto' hct hs

end CE2

/-- essential infimum of a function with values in `[0,1]` -/
lemma ess_low {α : Type*} [MeasurableSpace α] {π : Measure α} [IsProbabilityMeasure π] {f : α → ℝ}
    (h : ∀ᵐ s ∂π, f s ∈ Icc (0:ℝ) 1) :
    ∃ l, (∀ᵐ s ∂π, l ≤ f s) ∧ ∀ t, l < t → ¬ ∀ᵐ s ∂π, t ≤ f s := by
  set S : Set ℝ := {t | ∀ᵐ s ∂π, t ≤ f s} with hS
  have hne : S.Nonempty := ⟨0, h.mono (fun s hs => hs.1)⟩
  have hbdd : BddAbove S := by
    refine ⟨1, fun t ht => ?_⟩
    obtain ⟨s, h1, h2⟩ := (Eventually.and ht h).exists
    exact le_trans h1 h2.2
  refine ⟨sSup S, ?_, fun t ht hc => ?_⟩
  · obtain ⟨u, _, hu, hmem⟩ := exists_seq_tendsto_sSup hne hbdd
    have : ∀ᵐ s ∂π, ∀ n, u n ≤ f s := ae_all_iff.2 (fun n => hmem n)
    filter_upwards [this] with s hs
    exact le_of_tendsto' hu hs
  · exact absurd (le_csSup hbdd (show t ∈ S from hc)) (not_le.2 ht)

section CE3
variable {π : Measure (Fin N → ℝ × ℝ)}

open Classical in
/-- L3 and L4: at the lowest best ask `xl` and lowest best bid `yl` the ask side does not lose and
the bid side does not win. -/
lemma bottom (hV : Value ν) (hπ : IsCE ν π) (hN : 2 ≤ N) :
    ∃ xl yl, (∀ᵐ s ∂π, xl ≤ X s ∧ yl ≤ Y s) ∧ mu ν ≤ xl ∧ vlo ν ≤ yl ∧ yl ≤ mu ν ∧
      0 ≤ A ν xl yl ∧ B ν xl yl ≤ 0 := by
  haveI := hπ.prob
  haveI := hV.prob
  obtain ⟨hvae, hGpos, hv0, hvmu⟩ := vlo_spec hV
  have hmb := mean_between hV hπ
  obtain ⟨xl, hx1, hx2⟩ := ess_low (π := π) (f := fun s => X s)
    (hπ.feas.mono (fun s hs => (XY_mem hs).1))
  obtain ⟨yl, hy1, hy2⟩ := ess_low (π := π) (f := fun s => Y s)
    (hπ.feas.mono (fun s hs => (XY_mem hs).2))
  have hxmu : mu ν ≤ xl := by
    by_contra h
    exact hx2 _ (not_le.1 h) (hmb.mono (fun s hs => hs.1))
  have hylv : vlo ν ≤ yl := by
    by_contra h
    exact hy2 _ (not_le.1 h) (Y_ge_vlo hV hπ hN)
  have hymu : yl ≤ mu ν := by
    obtain ⟨s, h1, h2⟩ := (hy1.and hmb).exists
    exact le_trans h1 h2.2
  refine ⟨xl, yl, hx1.and hy1, hxmu, hylv, hymu, ?_, ?_⟩
  · by_contra hA
    push Not at hA
    have hc : Continuous (fun x => A ν x yl) :=
      (cont_AB hV).1.comp (continuous_id.prodMk continuous_const)
    have : ∀ᶠ x in 𝓝 xl, A ν x yl < 0 := (hc.tendsto xl).eventually (gt_mem_nhds hA)
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 this
    set t := xl + η with ht
    have hsm : ∀ᵐ s ∂π, X s < t → A ν (X s) (Y s) < 0 := by
      filter_upwards [hx1, hy1, hmb] with s h1 h2 h3 h4
      have h5 : A ν (X s) yl < 0 := by
        apply hball
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        linarith
      exact lt_of_le_of_lt (A_anti hV h2 (le_trans h3.2 h3.1)) h5
    have hzero : ∀ i : Fin N, ∀ᵐ s ∂π, (s i).2 = X s → ¬ X s < t := by
      intro i
      set W : Set (ℝ × ℝ) := {q | q.2 < t} with hW
      have hWm : MeasurableSet W := measurableSet_lt measurable_snd measurable_const
      have h0 := withdraw_ask hV hπ i W hWm
      have hi : Integrable (fun s => if s i ∈ W then askPay ν s i else 0) π :=
        (int_pay hV hπ i).1.indicator (hWm.preimage (measurable_pi_apply i))
      have hle : ∀ᵐ s ∂π, (if s i ∈ W then askPay ν s i else 0) ≤ 0 := by
        filter_upwards [hsm] with s hs
        split_ifs with h
        swap
        · exact le_rfl
        unfold askPay
        split_ifs with ha
        swap
        · exact le_rfl
        exact div_nonpos_of_nonpos_of_nonneg (hs (ha ▸ h)).le (Nat.cast_nonneg _)
      have hz : ∫ s, -(if s i ∈ W then askPay ν s i else 0) ∂π = 0 := by
        rw [integral_neg]
        have := integral_nonpos_of_ae (μ := π)
          (f := fun s => if s i ∈ W then askPay ν s i else 0) hle
        linarith
      have hnn : 0 ≤ᵐ[π] fun s => -(if s i ∈ W then askPay ν s i else 0) :=
        hle.mono (fun s hs => neg_nonneg.2 hs)
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hi.neg).1 hz, hsm] with s hs h' ha hlt
      simp only [Pi.zero_apply, neg_eq_zero] at hs
      rw [if_pos (show s i ∈ W by rw [hW]; show (s i).2 < t; rw [ha]; exact hlt)] at hs
      unfold askPay at hs
      rw [if_pos ha] at hs
      have hn : (0:ℝ) < nA s := by exact_mod_cast nA_pos s
      exact absurd hs (div_neg_of_neg_of_pos (h' hlt) hn).ne
    refine hx2 t (by rw [ht]; linarith) ?_
    filter_upwards [ae_all_iff.2 hzero] with s hs
    obtain ⟨i, hi⟩ := exX s
    exact not_lt.1 (hs i hi)
  · by_contra hB
    push Not at hB
    have hylt : yl < mu ν := by
      refine lt_of_le_of_ne hymu (fun h => ?_)
      have h1 : A (mir ν) (1 - yl) (1 - xl) ≤ 0 :=
        A_nonpos (mir_value hV) (by rw [mu_mir hV, h])
      rw [A_mir, sub_sub_cancel, sub_sub_cancel] at h1
      linarith
    set κ := B ν xl yl with hκ
    have hc : Continuous (fun y => B ν xl y) :=
      (cont_AB hV).2.comp (continuous_const.prodMk continuous_id)
    have : ∀ᶠ y in 𝓝 yl, κ/2 < B ν xl y :=
      (hc.tendsto yl).eventually (lt_mem_nhds (by rw [← hκ]; linarith))
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 this
    set d := min (min (η/2) (κ/4)) ((mu ν - yl)/2) with hd
    have hd0 : 0 < d := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
    have hd1 : d ≤ η/2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hd2 : d ≤ κ/4 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hd3 : d ≤ (mu ν - yl)/2 := min_le_right _ _
    set c := yl + d with hcd
    have hcmu : c < mu ν := by rw [hcd]; linarith
    have hBcl : κ/2 < B ν xl c := by
      apply hball
      rw [Real.dist_eq, hcd, add_sub_cancel_left, abs_of_pos hd0]
      linarith
    have hBX : ∀ᵐ s ∂π, κ/2 ≤ B ν (X s) c := by
      filter_upwards [hx1] with s hs
      exact le_trans hBcl.le (B_mono hV (le_trans hcmu.le hxmu) hs)
    set k := κ/2 - d with hk
    have hk0 : 0 < k := by rw [hk]; linarith
    set f : (Fin N → ℝ × ℝ) → ℝ := fun s => if Y s < c then k else 0 with hf
    have hfi : Integrable f π :=
      (integrable_const k).indicator (measurableSet_lt meas_Y measurable_const)
    have hfle : ∫ s, f s ∂π ≤ 0 := by
      refine raise_bids hV hπ (by rw [hcd]; linarith) hcmu
        (hBX.mono (fun s hs => le_trans (by linarith) hs)) f hfi ?_ ?_
      · filter_upwards [hy1, hBX] with s h1 h2 _ hY
        have hP := Pt_le hV (x := X s) hY.le
        have hG : G ν ((X s + c)/2) ≤ 1 := by unfold G; exact measureReal_le_one
        have hP' : Pt ν (X s) (Y s) - Pt ν (X s) c ≤ d := by
          refine le_trans hP (le_trans (mul_le_of_le_one_right (by linarith) hG) ?_)
          rw [hcd]; linarith
        have hN1 : (1:ℝ) ≤ (N:ℝ) - 1 := by
          have : (2:ℝ) ≤ N := by exact_mod_cast hN
          linarith
        have h3 : B ν (X s) c ≤ ((N:ℝ)-1) * B ν (X s) c :=
          le_mul_of_one_le_left (by linarith) hN1
        simp only [hf, if_pos hY, hk]
        linarith
      · exact Eventually.of_forall (fun s h => by simp only [hf, if_neg (not_lt.2 h), le_refl])
    have hf0 : 0 ≤ᵐ[π] f := by
      refine Eventually.of_forall (fun s => ?_)
      simp only [hf, Pi.zero_apply]
      split_ifs
      · exact hk0.le
      · exact le_rfl
    have hz : ∫ s, f s ∂π = 0 := le_antisymm hfle (integral_nonneg_of_ae hf0)
    refine hy2 c (by rw [hcd]; linarith) ?_
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hf0 hfi).1 hz] with s hs
    by_contra h
    simp only [hf, if_pos (not_le.1 h), Pi.zero_apply] at hs
    exact hk0.ne' hs

end CE3

/-! ### Zero-profit quotes and the midpoint map -/

/-- `E[V | V > m]` -/
def a (ν : Measure ℝ) (m : ℝ) : ℝ := (∫ v in Ioi m, v ∂ν) / ν.real (Ioi m)
/-- `E[V | V < m]` -/
def b (ν : Measure ℝ) (m : ℝ) : ℝ := (∫ v in Iio m, v ∂ν) / ν.real (Iio m)
/-- `m` is inside the support and is the midpoint of its own zero-profit quotes. -/
def Fixed (ν : Measure ℝ) (m : ℝ) : Prop := 0 < G ν m ∧ G ν m < 1 ∧ (a ν m + b ν m)/2 = m

lemma Iio_G (hV : Value ν) (m : ℝ) : ν.real (Iio m) = G ν m := by
  haveI := hV.noAtoms
  unfold G
  exact measureReal_congr Iio_ae_eq_Iic
lemma Ioi_G (hV : Value ν) (m : ℝ) : ν.real (Ioi m) = 1 - G ν m := by
  haveI := hV.prob
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
  unfold G
  rfl

lemma A_eq (hV : Value ν) {x y m : ℝ} (hm : (x+y)/2 = m) (hG : G ν m < 1) :
    A ν x y = (1 - G ν m) * (x - a ν m) := by
  haveI := hV.prob
  have h1 : A ν x y = ∫ v in Ioi m, (x - v) ∂ν := by
    unfold A
    rw [hm, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall (fun v => ?_))
    simp [indicator_apply]
  rw [h1, integral_sub (integrable_const x) (int_id hV).integrableOn, setIntegral_const,
    Ioi_G hV, smul_eq_mul]
  unfold a
  rw [Ioi_G hV]
  have : 1 - G ν m ≠ 0 := by linarith
  field_simp

lemma B_eq (hV : Value ν) {x y m : ℝ} (hm : (x+y)/2 = m) (hG : 0 < G ν m) :
    B ν x y = G ν m * (b ν m - y) := by
  haveI := hV.prob
  have h1 : B ν x y = ∫ v in Iio m, (v - y) ∂ν := by
    unfold B
    rw [hm, ← integral_indicator measurableSet_Iio]
    refine integral_congr_ae (Eventually.of_forall (fun v => ?_))
    simp [indicator_apply]
  rw [h1, integral_sub (int_id hV).integrableOn (integrable_const y), setIntegral_const,
    Iio_G hV, smul_eq_mul]
  unfold b
  rw [Iio_G hV]
  have : G ν m ≠ 0 := hG.ne'
  field_simp

lemma a_mono (hV : Value ν) {m m' : ℝ} (h : m ≤ m') (hG : G ν m' < 1) : a ν m ≤ a ν m' := by
  haveI := hV.prob
  have hG0 : G ν m < 1 := lt_of_le_of_lt (G_mono hV h) hG
  set x := a ν m' with hx
  have e1 : A ν x (2*m' - x) = 0 := by
    rw [A_eq hV (m := m') (by ring) hG, ← hx, sub_self, mul_zero]
  have e2 : A ν x (2*m - x) = (1 - G ν m) * (x - a ν m) := A_eq hV (by ring) hG0
  have hmx : m' ≤ x := by
    have hp : ν.real (Ioi m') = 1 - G ν m' := Ioi_G hV m'
    have : m' * ν.real (Ioi m') ≤ ∫ v in Ioi m', v ∂ν := by
      have := setIntegral_ge_of_const_le_real (μ := ν) (s := Ioi m') (f := fun v => v) (c := m')
        measurableSet_Ioi (by finiteness) (fun v hv => le_of_lt hv) (int_id hV).integrableOn
      simpa using this
    rw [hx]; unfold a
    rw [le_div_iff₀ (by rw [hp]; linarith)]
    exact this
  have h3 : A ν x (2*m' - x) ≤ A ν x (2*m - x) := A_anti hV (by linarith) (by linarith)
  rw [e1, e2] at h3
  have : 0 ≤ x - a ν m := nonneg_of_mul_nonneg_right h3 (by linarith)
  linarith

lemma b_mono (hV : Value ν) {m m' : ℝ} (h : m ≤ m') (hG : 0 < G ν m) : b ν m ≤ b ν m' := by
  haveI := hV.prob
  have hG' : 0 < G ν m' := lt_of_lt_of_le hG (G_mono hV h)
  set y := b ν m with hy
  have e1 : B ν (2*m - y) y = 0 := by
    rw [B_eq hV (m := m) (by ring) hG, ← hy, sub_self, mul_zero]
  have e2 : B ν (2*m' - y) y = G ν m' * (b ν m' - y) := B_eq hV (by ring) hG'
  have hym : y ≤ m := by
    have : ∫ v in Iio m, v ∂ν ≤ m * ν.real (Iio m) := by
      have h1 : ∫ v in Iio m, v ∂ν ≤ ∫ _ in Iio m, m ∂ν :=
        setIntegral_mono_on (int_id hV).integrableOn (integrable_const _) measurableSet_Iio
          (fun v hv => le_of_lt hv)
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
      exact h1
    rw [hy]; unfold b
    rw [div_le_iff₀ (by rw [Iio_G hV]; exact hG)]
    exact this
  have h3 : B ν (2*m - y) y ≤ B ν (2*m' - y) y := B_mono hV (by linarith) (by linarith)
  rw [e1, e2] at h3
  have : 0 ≤ b ν m' - y := nonneg_of_mul_nonneg_right h3 hG'
  linarith

lemma a_ge_mu (hV : Value ν) {m : ℝ} (hG : G ν m < 1) : mu ν ≤ a ν m := by
  haveI := hV.prob
  by_contra h
  push Not at h
  have h1 : A ν (mu ν) (2*m - mu ν) = (1 - G ν m) * (mu ν - a ν m) := A_eq hV (by ring) hG
  have h2 := A_nonpos hV (y := 2*m - mu ν) (le_refl (mu ν))
  have h3 : 0 < (1 - G ν m) * (mu ν - a ν m) := mul_pos (by linarith) (by linarith)
  linarith

lemma b_ge_vlo (hV : Value ν) {m : ℝ} (hG : 0 < G ν m) : vlo ν ≤ b ν m := by
  haveI := hV.prob
  have := setIntegral_ge_of_const_le_real (μ := ν) (s := Iio m) (f := fun v => v) (c := vlo ν)
  unfold b
  rw [le_div_iff₀ (by rw [Iio_G hV]; exact hG)]
  have h1 : ∫ _ in Iio m, vlo ν ∂ν ≤ ∫ v in Iio m, v ∂ν :=
    setIntegral_mono_ae (integrable_const _) (int_id hV).integrableOn (vlo_spec hV).1
  rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
  exact h1

section CE4
variable {π : Measure (Fin N → ℝ × ℝ)}

/-- the upper end of the support, seen from the mirror -/
lemma Y_side (hV : Value ν) (hπ : IsCE ν π) (hN : 2 ≤ N) :
    ∀ᵐ s ∂π, X s ≤ 1 - vlo (mir ν) := by
  filter_upwards [ae_Rs (Y_ge_vlo (mir_value hV) (mir_CE hV hπ) hN)] with s hs
  rw [Y_Rs] at hs
  linarith

/-- THEOREM A, lower half: below no correlated equilibrium goes the quotes of the smallest
zero-profit midpoint. -/
theorem lower (hV : Value ν) (hπ : IsCE ν π) (hN : 2 ≤ N) :
    ∃ m, Fixed ν m ∧ ∀ᵐ s ∂π, a ν m ≤ X s ∧ b ν m ≤ Y s := by
  haveI := hπ.prob
  haveI := hV.prob
  obtain ⟨hvae, hGpos, hv0, hvmu⟩ := vlo_spec hV
  obtain ⟨xl, yl, hxy, hxmu, hylv, hymu, hA, hB⟩ := bottom hV hπ hN
  set m0 := (xl+yl)/2 with hm0
  set l := (vlo ν + mu ν)/2 with hl
  have hlm : l ≤ m0 := by rw [hl, hm0]; linarith
  have hlv : vlo ν < l := by rw [hl]; linarith
  have hGm0 : G ν m0 < 1 := by
    have hV' := mir_value hV
    obtain ⟨_, hGpos', _, hvmu'⟩ := vlo_spec hV'
    have hxu : xl ≤ 1 - vlo (mir ν) := by
      obtain ⟨s, h1, h2⟩ := (hxy.and (Y_side hV hπ hN)).exists
      exact le_trans h1.1 h2
    rw [mu_mir hV] at hvmu'
    have h3 : m0 < 1 - vlo (mir ν) := by rw [hm0]; linarith
    have h4 := hGpos' (1 - m0) (by linarith)
    have h5 : G (mir ν) (1 - m0) = 1 - G ν m0 := by
      unfold G mir
      rw [map_measureReal_apply meas_refl measurableSet_Iic]
      have : (fun v : ℝ => 1 - v) ⁻¹' Iic (1 - m0) = Ici m0 := by
        ext v
        simp only [mem_preimage, mem_Iic, mem_Ici]
        constructor <;> intro h <;> linarith
      rw [this]
      haveI := hV.noAtoms
      rw [← measureReal_congr Ioi_ae_eq_Ici, Ioi_G hV]
      unfold G
      rfl
    linarith
  have hGt : ∀ t, l ≤ t → t ≤ m0 → 0 < G ν t ∧ G ν t < 1 := fun t h1 h2 =>
    ⟨hGpos t (lt_of_lt_of_le hlv h1), lt_of_le_of_lt (G_mono hV h2) hGm0⟩
  have hGm00 := hGt m0 hlm le_rfl
  have ha0 : a ν m0 ≤ xl := by
    have := A_eq hV (x := xl) (y := yl) hm0.symm hGm00.2
    rw [this] at hA
    have := nonneg_of_mul_nonneg_right hA (by linarith [hGm00.2])
    linarith
  have hb0 : b ν m0 ≤ yl := by
    have := B_eq hV (x := xl) (y := yl) hm0.symm hGm00.1
    rw [this] at hB
    by_contra h
    push Not at h
    have : 0 < G ν m0 * (b ν m0 - yl) := mul_pos hGm00.1 (by linarith)
    linarith
  set H : ℝ → ℝ := fun t => (a ν t + b ν t)/2 with hH
  have hHmono : ∀ s t, l ≤ s → s ≤ t → t ≤ m0 → H s ≤ H t := by
    intro s t h1 h2 h3
    have hs := hGt s h1 (le_trans h2 h3)
    have ht := hGt t (le_trans h1 h2) h3
    have e1 := a_mono hV h2 ht.2
    have e2 := b_mono hV h2 hs.1
    simp only [hH]; linarith
  have hHl : ∀ t, l ≤ t → t ≤ m0 → l ≤ H t := by
    intro t h1 h2
    have ht := hGt t h1 h2
    have e1 := a_ge_mu hV ht.2
    have e2 := b_ge_vlo hV ht.1
    simp only [hH, hl]; linarith
  have hHm0 : H m0 ≤ m0 := by simp only [hH]; rw [hm0] at *; linarith
  set S : Set ℝ := {t | l ≤ t ∧ t ≤ m0 ∧ H t ≤ t} with hS
  have hne : S.Nonempty := ⟨m0, hlm, le_rfl, hHm0⟩
  have hbdd : BddBelow S := ⟨l, fun t ht => ht.1⟩
  set z := sInf S with hz
  have hlz : l ≤ z := le_csInf hne (fun t ht => ht.1)
  have hzm : z ≤ m0 := csInf_le hbdd ⟨hlm, le_rfl, hHm0⟩
  have h1 : H z ≤ z := by
    refine le_csInf hne (fun t ht => ?_)
    exact le_trans (hHmono z t hlz (csInf_le hbdd ht) ht.2.1) ht.2.2
  have h2 : z ≤ H z := by
    have hHz := hHl z hlz hzm
    refine csInf_le hbdd ⟨hHz, le_trans h1 hzm, ?_⟩
    exact hHmono (H z) z hHz h1 hzm
  have hzG := hGt z hlz hzm
  refine ⟨z, ⟨hzG.1, hzG.2, le_antisymm h1 h2⟩, ?_⟩
  have e1 := a_mono hV hzm hGm00.2
  have e2 := b_mono hV hzm hzG.1
  filter_upwards [hxy] with s hs
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

lemma G_mir (hV : Value ν) (t : ℝ) : G (mir ν) t = 1 - G ν (1 - t) := by
  haveI := hV.noAtoms
  unfold G mir
  rw [map_measureReal_apply meas_refl measurableSet_Iic]
  have : (fun v : ℝ => 1 - v) ⁻¹' Iic t = Ici (1 - t) := by
    ext v
    simp only [mem_preimage, mem_Iic, mem_Ici]
    constructor <;> intro h <;> linarith
  rw [this, ← measureReal_congr Ioi_ae_eq_Ici, Ioi_G hV]
  unfold G
  rfl

lemma a_mir (hV : Value ν) {t : ℝ} (ht : G (mir ν) t < 1) : a (mir ν) t = 1 - b ν (1 - t) := by
  have hG : 0 < G ν (1 - t) := by rw [G_mir hV] at ht; linarith
  have h1 : A (mir ν) 0 (2*t) = (1 - G (mir ν) t) * (0 - a (mir ν) t) :=
    A_eq (mir_value hV) (by ring) ht
  have h2 : B ν (1 - 2*t) (1 - 0) = G ν (1 - t) * (b ν (1 - t) - (1 - 0)) :=
    B_eq hV (by ring) hG
  rw [A_mir, h2, G_mir hV] at h1
  have e : 1 - (1 - G ν (1 - t)) = G ν (1 - t) := by ring
  rw [e] at h1
  have := mul_left_cancel₀ hG.ne' h1
  linarith

lemma b_mir (hV : Value ν) {t : ℝ} (ht : 0 < G (mir ν) t) : b (mir ν) t = 1 - a ν (1 - t) := by
  have hG : G ν (1 - t) < 1 := by rw [G_mir hV] at ht; linarith
  have h1 : B (mir ν) (2*t) 0 = G (mir ν) t * (b (mir ν) t - 0) := B_eq (mir_value hV) (by ring) ht
  have h2 : A ν (1 - 0) (1 - 2*t) = (1 - G ν (1 - t)) * ((1 - 0) - a ν (1 - t)) :=
    A_eq hV (by ring) hG
  rw [B_mir, h2, G_mir hV] at h1
  have := mul_left_cancel₀ (show (1 - G ν (1 - t)) ≠ 0 by linarith) h1
  linarith

/-- THEOREM A, upper half. -/
theorem upper (hV : Value ν) (hπ : IsCE ν π) (hN : 2 ≤ N) :
    ∃ m, Fixed ν m ∧ ∀ᵐ s ∂π, X s ≤ a ν m ∧ Y s ≤ b ν m := by
  obtain ⟨t, ⟨h1, h2, h3⟩, h4⟩ := lower (mir_value hV) (mir_CE hV hπ) hN
  have ea := a_mir hV h2
  have eb := b_mir hV h1
  have hG := G_mir hV t
  refine ⟨1 - t, ⟨by linarith, by linarith, by rw [ea, eb] at h3; linarith⟩, ?_⟩
  filter_upwards [ae_Rs h4] with s hs
  rw [X_Rs, Y_Rs, ea, eb] at hs
  exact ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-! ### One zero-profit midpoint -/

/-- At one zero-profit midpoint, a sole best ask cannot occur: two makers at least. -/
lemma two_asks (hV : Value ν) (hπ : IsCE ν π) (hN : 2 ≤ N) {m : ℝ} (hm : Fixed ν m)
    (hXY : ∀ᵐ s ∂π, X s = a ν m ∧ Y s = b ν m) : ∀ᵐ s ∂π, 2 ≤ nA s := by
  haveI := hπ.prob
  haveI := hV.prob
  haveI := hV.noAtoms
  classical
  obtain ⟨hG0, hG1, hfix⟩ := hm
  set x := a ν m with hx
  set y := b ν m with hy
  have hxy : (x+y)/2 = m := hfix
  have hAz : A ν x y = 0 := by rw [A_eq hV hxy hG1, ← hx, sub_self, mul_zero]
  have hBz : B ν x y = 0 := by rw [B_eq hV hxy hG0, ← hy, sub_self, mul_zero]
  have hym : y < m := by
    have h1 : y ≤ m := by
      have : ∫ v in Iio m, v ∂ν ≤ m * ν.real (Iio m) := by
        have h2 : ∫ v in Iio m, v ∂ν ≤ ∫ _ in Iio m, m ∂ν :=
          setIntegral_mono_on (int_id hV).integrableOn (integrable_const _) measurableSet_Iio
            (fun v hv => le_of_lt hv)
        rw [setIntegral_const, smul_eq_mul, mul_comm] at h2
        exact h2
      rw [hy]; unfold b
      rw [div_le_iff₀ (by rw [Iio_G hV]; exact hG0)]
      exact this
    refine lt_of_le_of_ne h1 (fun h => ?_)
    have hb : B ν x y = ∫ v, (if v < m then v - m else 0) ∂ν := by unfold B; rw [hxy, h]
    have hnp : ∀ᵐ v ∂ν, 0 ≤ -(if v < m then v - m else 0) :=
      Eventually.of_forall (fun v => by split_ifs <;> linarith)
    have hz : ∫ v, -(if v < m then v - m else 0) ∂ν = 0 := by
      rw [integral_neg, ← hb, hBz, neg_zero]
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnp (intB hV _ _).neg).1 hz
    have : G ν m = 0 := by
      rw [G_zero_iff m hV]
      filter_upwards [hae, ae_ne hV m] with v hv hne
      refine lt_of_le_of_ne (not_lt.1 (fun hlt => ?_)) (Ne.symm hne)
      simp only [if_pos hlt, Pi.zero_apply] at hv
      linarith
    linarith
  have hxm : m < x := by linarith
  have hfe : ∀ᵐ s ∂π, x ∈ Icc (0:ℝ) 1 ∧ y ∈ Icc (0:ℝ) 1 := by
    filter_upwards [hXY, hπ.feas] with s h1 h2
    have := XY_mem h2
    rwa [h1.1, h1.2] at this
  obtain ⟨_, hx01, hy01⟩ := hfe.exists
  have hx1 : x < 1 := by
    refine lt_of_le_of_ne hx01.2 (fun h => ?_)
    have h1 : A ν x y = ∫ v, (if m < v then x - v else 0) ∂ν := by unfold A; rw [hxy]
    have hnn : ∀ᵐ v ∂ν, 0 ≤ (if m < v then x - v else 0) := by
      filter_upwards [hV.supp] with v hv
      split_ifs
      · linarith [hv.2]
      · exact le_rfl
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnn (intA hV _ _)).1 (by rw [← h1, hAz])
    have : ∀ᵐ v ∂ν, v ≤ m := by
      filter_upwards [hae, ae_ne hV x, hV.supp] with v hv hne hs
      by_contra hlt
      simp only [if_pos (not_le.1 hlt), Pi.zero_apply] at hv
      exact hne (by linarith)
    have : G ν m = 1 := by
      unfold G
      have h2 : ν (Iic m) = ν univ := measure_congr (eventuallyEq_univ.2 this)
      rw [measureReal_def, h2, measure_univ]; rfl
    linarith
  have hsole : ∀ i : Fin N, ∀ᵐ s ∂π, ¬ ((s i).2 = x ∧ ∀ j, j ≠ i → x < (s j).2) := by
    intro i
    set E : ℕ → Set (Fin N → ℝ × ℝ) := fun n =>
      {s | (s i).2 = x ∧ ∀ j, j ≠ i → x + 1/((n:ℝ)+1) < (s j).2} with hE
    have hEm : ∀ n, MeasurableSet (E n) := by
      intro n
      have : E n = {s | (s i).2 = x} ∩ ⋂ j, {s : Fin N → ℝ × ℝ | j ≠ i → x + 1/((n:ℝ)+1) < (s j).2} := by
        ext s; simp [hE]
      rw [this]
      refine MeasurableSet.inter (measurableSet_eq_fun (by fun_prop) measurable_const)
        (MeasurableSet.iInter (fun j => ?_))
      by_cases h : j = i
      · simp [h]
      · simp only [ne_eq, h, not_false_eq_true, forall_const]
        exact measurableSet_lt measurable_const (by fun_prop)
    have hnull : ∀ n, π (E n) = 0 := by
      intro n
      by_contra hpos
      set p := π.real (E n) with hp
      have hp0 : 0 < p := by
        rw [hp]
        exact lt_of_le_of_ne measureReal_nonneg
          (fun h => hpos ((measureReal_eq_zero_iff (by finiteness)).1 h.symm))
      set g0 := (1 - G ν m)/2 with hg0
      have hg00 : 0 < g0 := by rw [hg0]; linarith
      have hGc : ContinuousAt (G ν) m := by
        have h1 : Continuous (fun t => A ν 1 (2*t - 1)) :=
          (cont_AB hV).1.comp (by fun_prop : Continuous (fun t : ℝ => ((1:ℝ), 2*t-1)))
        have h2 : Continuous (fun t => A ν 0 (2*t)) :=
          (cont_AB hV).1.comp (by fun_prop : Continuous (fun t : ℝ => ((0:ℝ), 2*t)))
        have e : G ν = fun t => 1 - (A ν 1 (2*t - 1) - A ν 0 (2*t)) := by
          funext t
          have h3 : A ν 1 (2*t-1) - A ν 0 (2*t) = ∫ v, (Ioi t).indicator (fun _ => (1:ℝ)) v ∂ν := by
            unfold A
            rw [← integral_sub (intA hV _ _) (intA hV _ _)]
            refine integral_congr_ae (Eventually.of_forall (fun v => ?_))
            have q1 : (1 + (2*t-1))/2 = t := by ring
            have q2 : (0 + 2*t)/2 = t := by ring
            simp only [q1, q2, indicator_apply, mem_Ioi]
            split_ifs <;> ring
          rw [h3, integral_indicator_const _ measurableSet_Ioi, Ioi_G hV, smul_eq_mul]
          ring
        rw [e]
        exact (continuous_const.sub (h1.sub h2)).continuousAt
      have : ∀ᶠ t in 𝓝 m, G ν t < 1 - g0 :=
        hGc.tendsto.eventually (gt_mem_nhds (by rw [hg0]; linarith))
      obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 this
      set e0 := min (min (min (η/2) (1/((n:ℝ)+1))) (min (1 - x) (m - y))) (min 1 (g0*p/2)) with he0
      have he00 : 0 < e0 := by
        refine lt_min (lt_min (lt_min (by linarith) (by positivity)) (lt_min (by linarith) (by linarith)))
          (lt_min one_pos ?_)
        have := mul_pos hg00 hp0
        linarith
      have hcount : Set.Countable {t : ℝ | ∃ j : Fin N, 0 < π {s | (s j).2 = t}} := by
        have : {t : ℝ | ∃ j : Fin N, 0 < π {s | (s j).2 = t}}
            = ⋃ j : Fin N, {t | 0 < π {s | (s j).2 = t}} := by ext t; simp
        rw [this]
        refine countable_iUnion (fun j => ?_)
        exact Measure.countable_meas_level_set_pos (μ := π)
          (g := fun s : Fin N → ℝ × ℝ => (s j).2) (by fun_prop)
      obtain ⟨t, ht1, ht2⟩ := (Set.Countable.dense_compl ℝ hcount).exists_mem_open isOpen_Ioo
        (nonempty_Ioo.2 (show x < x + e0 by linarith))
      set ε := t - x with hε
      have hε0 : 0 < ε := by rw [hε]; linarith [ht2.1]
      have hεe : ε < e0 := by rw [hε]; linarith [ht2.2]
      have h1 : ε < η/2 := lt_of_lt_of_le hεe
        (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
      have h2 : ε < 1/((n:ℝ)+1) := lt_of_lt_of_le hεe
        (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
      have h3 : ε < 1 - x := lt_of_lt_of_le hεe
        (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      have h4 : ε < m - y := lt_of_lt_of_le hεe
        (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      have h5 : ε < 1 := lt_of_lt_of_le hεe (le_trans (min_le_right _ _) (min_le_left _ _))
      have h6 : ε < g0*p/2 := lt_of_lt_of_le hεe (le_trans (min_le_right _ _) (min_le_right _ _))
      have hsq : ε^2 ≤ ε := by nlinarith
      set xx := x + ε with hxx
      set yy := y + ε^2 with hyy
      have hatom : ∀ᵐ s ∂π, ∀ j : Fin N, (s j).2 ≠ xx := by
        refine ae_all_iff.2 (fun j => ?_)
        have : π {s | (s j).2 = xx} = 0 := by
          by_contra h
          refine ht1 ⟨j, ?_⟩
          have e : t = xx := by rw [hxx, hε]; ring
          rw [e]
          exact pos_iff_ne_zero.2 h
        exact measure_eq_zero_iff_ae_notMem.1 this
      set s2 := m + (ε + ε^2)/2 with hs2
      have hGs : G ν s2 < 1 - g0 := by
        apply hball
        rw [Real.dist_eq, hs2, add_sub_cancel_left, abs_of_pos (by positivity)]
        linarith
      have hPt : ε * g0 - ε^2 ≤ Pt ν xx yy := by
        have hz : Pt ν x y = 0 := by unfold Pt; rw [hAz, hBz, add_zero]
        have hd : ∫ v, ((-(ε^2)) + (Ioi s2).indicator (fun _ => ε + ε^2) v) ∂ν
            ≤ Pt ν xx yy - Pt ν x y := by
          rw [Pt_eq hV, Pt_eq hV, ← integral_sub (int_abs hV _ _) (int_abs hV _ _)]
          refine integral_mono ((integrable_const _).add ((integrable_const _).indicator measurableSet_Ioi))
            ((int_abs hV _ _).sub (int_abs hV _ _)) (fun v => ?_)
          dsimp only
          have e1 : (xx + yy)/2 = s2 := by rw [hxx, hyy, hs2, ← hxy]; ring
          have e2 : (xx - yy)/2 = (x - y)/2 + (ε - ε^2)/2 := by rw [hxx, hyy]; ring
          have e3 : s2 - m = (ε + ε^2)/2 := by rw [hs2]; ring
          rw [e1, e2, hxy]
          by_cases hv : s2 < v
          · rw [indicator_of_mem (show v ∈ Ioi s2 from hv),
              abs_of_pos (by linarith : 0 < v - s2),
              abs_of_pos (by linarith [sq_nonneg ε] : 0 < v - m)]
            linarith
          · rw [indicator_of_notMem (show v ∉ Ioi s2 from hv)]
            have := abs_sub_abs_le_abs_sub (v - s2) (v - m)
            have e4 : (v - s2) - (v - m) = -((ε + ε^2)/2) := by rw [hs2]; ring
            rw [e4, abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ (ε + ε^2)/2)] at this
            linarith
        rw [integral_add (integrable_const _) ((integrable_const _).indicator measurableSet_Ioi),
          integral_indicator_const _ measurableSet_Ioi, Ioi_G hV, hz, sub_zero] at hd
        simp only [integral_const, probReal_univ, one_smul, smul_eq_mul] at hd
        have h7 : (ε + ε^2) * g0 ≤ (1 - G ν s2) * (ε + ε^2) := by
          rw [mul_comm (1 - G ν s2)]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h8 : 0 ≤ ε^2 * g0 := by positivity
        nlinarith
      set φ : ℝ × ℝ → ℝ × ℝ := fun q => if q.2 = x then (yy, xx) else q with hφ
      have hφm : Measurable φ := Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
        measurable_const measurable_id
      have hφf : ∀ q, Feas q → Feas (φ q) := by
        intro q hq
        simp only [hφ]
        split_ifs
        swap
        · exact hq
        refine ⟨by rw [hyy]; show 0 ≤ y + ε^2; nlinarith [hy01.1], ?_, by show xx ≤ 1; rw [hxx]; linarith⟩
        show yy ≤ xx
        rw [hxx, hyy]; linarith
      set f : (Fin N → ℝ × ℝ) → ℝ := fun s => (E n).indicator (fun _ => ε * g0) s - ε^2 with hf
      have hfi : Integrable f π :=
        ((integrable_const _).indicator (hEm n)).sub (integrable_const _)
      have hfle : ∫ s, f s ∂π ≤ 0 := by
        refine dev hV hπ i φ hφm hφf f hfi ?_
        filter_upwards [hXY, hatom] with s hs hat
        have hsq0 : 0 ≤ ε^2 := sq_nonneg _
        by_cases hai : (s i).2 = x
        swap
        · have e : φ (s i) = s i := by simp only [hφ, if_neg hai]
          have hnot : s ∉ E n := fun h => hai h.1
          simp only [e, Function.update_eq_self, sub_self, hf, indicator_of_notMem hnot]
          linarith
        have e : φ (s i) = (yy, xx) := by simp only [hφ, if_pos hai]
        rw [e]
        have hu0 : u ν s i = 0 := by
          unfold u askPay bidPay
          rw [hs.1, hs.2, hAz, hBz]
          simp
        rw [hu0, sub_zero]
        set s' := Function.update s i (yy, xx) with hs'
        have hbi : (s' i).1 = yy := by simp [hs']
        have hai' : (s' i).2 = xx := by simp [hs']
        have hbj : ∀ j, j ≠ i → s' j = s j := fun j hj => by simp [hs', Function.update_of_ne hj]
        have hlt : ∀ j, j ≠ i → (s' j).1 < yy := by
          intro j hj
          rw [hbj j hj]
          have := le_Y s j
          rw [hs.2] at this
          rw [hyy]
          have : 0 < ε^2 := by positivity
          linarith
        have hY' : Y s' = yy := by
          refine le_antisymm (Y_le (fun j => ?_)) (hbi ▸ le_Y s' i)
          by_cases hj : j = i
          · rw [hj, hbi]
          · exact (hlt j hj).le
        have hnB : nB s' = 1 := by
          unfold nB
          rw [Finset.card_eq_one]
          refine ⟨i, ?_⟩
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hY']
          constructor
          · intro h
            by_contra hj
            exact absurd h (hlt j hj).ne
          · intro h; rw [h, hbi]
        have hbid : bidPay ν s' i = B ν (X s') yy := by
          unfold bidPay
          rw [hbi, hY', if_pos rfl, hnB, Nat.cast_one, div_one]
        have hX' : x ≤ X s' := by
          refine le_X (fun j => ?_)
          by_cases hj : j = i
          · rw [hj, hai', hxx]; linarith
          · rw [hbj j hj, ← hs.1]; exact X_le s j
        by_cases hall : ∀ j, j ≠ i → xx < (s j).2
        · have hXx : X s' = xx := by
            refine le_antisymm (hai' ▸ X_le s' i) (le_X (fun j => ?_))
            by_cases hj : j = i
            · rw [hj, hai']
            · rw [hbj j hj]; exact (hall j hj).le
          have hnA : nA s' = 1 := by
            unfold nA
            rw [Finset.card_eq_one]
            refine ⟨i, ?_⟩
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hXx]
            constructor
            · intro h
              by_contra hj
              rw [hbj j hj] at h
              exact absurd h (hall j hj).ne'
            · intro h; rw [h, hai']
          have hask : askPay ν s' i = A ν xx yy := by
            unfold askPay
            rw [hai', hXx, if_pos rfl, hnA, Nat.cast_one, div_one, hY']
          have hu : u ν s' i = Pt ν xx yy := by unfold u Pt; rw [hask, hbid, hXx]
          rw [hu]
          have : (E n).indicator (fun _ => ε * g0) s ≤ ε * g0 :=
            indicator_le_self' (fun _ _ => by positivity) s
          simp only [hf]
          linarith
        · have hnot : s ∉ E n := by
            intro h
            exact hall (fun j hj => lt_trans (by rw [hxx]; linarith) (h.2 j hj))
          push Not at hall
          obtain ⟨j, hj, hle⟩ := hall
          have hXlt : X s' < xx := by
            refine lt_of_le_of_lt (X_le s' j) ?_
            rw [hbj j hj]
            exact lt_of_le_of_ne hle (hat j)
          have hask : askPay ν s' i = 0 := by
            unfold askPay
            rw [if_neg (by rw [hai']; exact hXlt.ne')]
          have hB : -(ε^2) ≤ B ν (X s') yy := by
            have hyx : yy ≤ x := by rw [hyy]; linarith
            refine le_trans ?_ (B_mono hV hyx hX')
            have hm' : (x + yy)/2 = m + ε^2/2 := by rw [hyy, ← hxy]; ring
            have : ∫ v, ((if v < m then v - y else 0) - ε^2) ∂ν ≤ B ν x yy := by
              unfold B
              refine integral_mono ((intB hV _ _).sub (integrable_const _)) (intB hV _ _) (fun v => ?_)
              dsimp only
              rw [hm']
              by_cases h1' : v < m
              · rw [if_pos h1', if_pos (by linarith [sq_nonneg ε]), hyy]; linarith
              · rw [if_neg h1']
                split_ifs
                · rw [hyy]; linarith
                · linarith
            rw [integral_sub (intB hV _ _) (integrable_const _)] at this
            have e5 : ∫ v, (if v < m then v - y else 0) ∂ν = B ν x y := by unfold B; rw [hxy]
            rw [e5, hBz] at this
            simpa using this
          unfold u
          rw [hask, hbid, zero_add]
          simp only [hf, indicator_of_notMem hnot]
          linarith
      rw [hf, integral_sub ((integrable_const _).indicator (hEm n)) (integrable_const _),
        integral_indicator_const _ (hEm n)] at hfle
      simp only [integral_const, probReal_univ, one_smul, smul_eq_mul] at hfle
      rw [← hp] at hfle
      have h9 : ε * (g0 * p) ≤ ε * ε := by nlinarith
      have := le_of_mul_le_mul_left h9 hε0
      linarith
    have : ∀ᵐ s ∂π, ∀ n, s ∉ E n :=
      ae_all_iff.2 (fun n => measure_eq_zero_iff_ae_notMem.1 (hnull n))
    filter_upwards [this] with s hs h
    have hlim : Tendsto (fun n : ℕ => x + 1/((n:ℝ)+1)) atTop (𝓝 x) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add x
    have : ∀ᶠ n : ℕ in atTop, ∀ j, j ≠ i → x + 1/((n:ℝ)+1) < (s j).2 := by
      refine eventually_all.2 (fun j => ?_)
      by_cases hj : j = i
      · exact Eventually.of_forall (fun _ h' => absurd hj h')
      · exact (hlim.eventually (gt_mem_nhds (h.2 j hj))).mono (fun _ h' _ => h')
    obtain ⟨n, hn⟩ := this.exists
    exact hs n ⟨h.1, hn⟩
  filter_upwards [ae_all_iff.2 hsole, hXY] with s hs h
  by_contra hlt
  push Not at hlt
  have h1 : nA s = 1 := by have := nA_pos s; omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h1
  have hmem : ∀ j, ((s j).2 = X s ↔ j = i) := by
    intro j
    have := Finset.ext_iff.1 hi j
    simpa using this
  refine hs i ⟨?_, fun j hj => ?_⟩
  · rw [(hmem i).2 rfl, h.1]
  · rw [← h.1]
    exact lt_of_le_of_ne (X_le s j) (fun e => hj ((hmem j).1 e.symm))

/-- THEOREM. If the zero-profit midpoint map has only one fixed point `m`, then in EVERY correlated
equilibrium (so also every mixed Nash equilibrium) of the continuous game, almost surely: the best
ask is `E[V|V>m]`, the best bid is `E[V|V<m]`, and at least two makers quote each. No density, no
differentiability, no bound on the slopes of the zero-profit quotes, any number `N ≥ 2` of makers. -/
theorem all_equilibria_trivial (hV : Value ν) (hπ : IsCE ν π) (hN : 2 ≤ N) (m : ℝ)
    (huniq : ∀ m', Fixed ν m' → m' = m) :
    Fixed ν m ∧ ∀ᵐ s ∂π, X s = a ν m ∧ Y s = b ν m ∧ 2 ≤ nA s ∧ 2 ≤ nB s := by
  obtain ⟨m1, h1, l1⟩ := lower hV hπ hN
  obtain ⟨m2, h2, l2⟩ := upper hV hπ hN
  have e1 := huniq m1 h1
  have e2 := huniq m2 h2
  rw [e1] at h1 l1
  rw [e2] at l2
  have hXY : ∀ᵐ s ∂π, X s = a ν m ∧ Y s = b ν m := by
    filter_upwards [l1, l2] with s h3 h4
    exact ⟨le_antisymm h4.1 h3.1, le_antisymm h4.2 h3.2⟩
  refine ⟨h1, ?_⟩
  have hA := two_asks hV hπ hN h1 hXY
  have hB : ∀ᵐ s ∂π, 2 ≤ nB s := by
    have hG := G_mir hV (1 - m)
    rw [sub_sub_cancel] at hG
    have g1 : 0 < G (mir ν) (1 - m) := by rw [hG]; linarith [h1.2.1]
    have g2 : G (mir ν) (1 - m) < 1 := by rw [hG]; linarith [h1.1]
    have ea : a (mir ν) (1 - m) = 1 - b ν m := by rw [a_mir hV g2, sub_sub_cancel]
    have eb : b (mir ν) (1 - m) = 1 - a ν m := by rw [b_mir hV g1, sub_sub_cancel]
    have hf : Fixed (mir ν) (1 - m) := ⟨g1, g2, by rw [ea, eb]; linarith [h1.2.2]⟩
    have hXY' : ∀ᵐ s ∂(π.map Rs), X s = a (mir ν) (1 - m) ∧ Y s = b (mir ν) (1 - m) := by
      rw [ae_map_iff meas_Rs.aemeasurable]
      · filter_upwards [hXY] with s hs
        rw [X_Rs, Y_Rs, ea, eb, hs.1, hs.2]
        exact ⟨rfl, rfl⟩
      · exact (measurableSet_eq_fun meas_X measurable_const).inter
          (measurableSet_eq_fun meas_Y measurable_const)
    have := ae_Rs (two_asks (mir_value hV) (mir_CE hV hπ) hN hf hXY')
    filter_upwards [this] with s hs
    rwa [nA_Rs] at hs
  filter_upwards [hXY, hA, hB] with s h3 h4 h5
  exact ⟨h3.1, h3.2, h4, h5⟩

end CE4

/-! ### Mixed Nash equilibria are covered -/

/-- Mixed Nash equilibrium: independent strategies `σ i`, and no pure quote does better. -/
structure IsMSNE (ν : Measure ℝ) (σ : Fin N → Measure (ℝ × ℝ)) : Prop where
  prob : ∀ i, IsProbabilityMeasure (σ i)
  feas : ∀ i, ∀ᵐ q ∂(σ i), Feas q
  best : ∀ (i : Fin N) (q : ℝ × ℝ), Feas q →
    ∫ s, u ν (Function.update s i q) i ∂(Measure.pi σ) ≤ ∫ s, u ν s i ∂(Measure.pi σ)

lemma msne_isCE (hV : Value ν) {σ : Fin N → Measure (ℝ × ℝ)} (h : IsMSNE ν σ) :
    IsCE ν (Measure.pi σ) := by
  have := h.prob
  have hfeas : ∀ᵐ s ∂(Measure.pi σ), ∀ i, Feas (s i) :=
    ae_all_iff.2 (fun i => (measurePreserving_eval σ i).quasiMeasurePreserving.ae (h.feas i))
  refine ⟨inferInstance, hfeas, fun i φ hm hf => ?_⟩
  have hup : Measurable (fun p : (ℝ × ℝ) × (Fin N → ℝ × ℝ) => Function.update p.2 i p.1) := by
    refine Measurable.of_eval (fun j => ?_)
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]; fun_prop
    · simp only [Function.update_of_ne hj]; fun_prop
  have hmap : Measure.map (fun p : (ℝ × ℝ) × (Fin N → ℝ × ℝ) => Function.update p.2 i p.1)
      ((σ i).prod (Measure.pi σ)) = Measure.pi σ := by
    refine (Measure.pi_eq (fun t ht => ?_)).symm
    rw [Measure.map_apply hup (MeasurableSet.univ_pi ht)]
    have : (fun p : (ℝ × ℝ) × (Fin N → ℝ × ℝ) => Function.update p.2 i p.1) ⁻¹' (univ.pi t)
        = (t i) ×ˢ (univ.pi (Function.update t i univ)) := by
      ext p
      simp only [mem_preimage, mem_univ_pi, mem_prod]
      constructor
      · intro hp
        refine ⟨by simpa using hp i, fun j => ?_⟩
        by_cases hj : j = i
        · subst hj; simp
        · simpa [Function.update_of_ne hj] using hp j
      · rintro ⟨h1, h2⟩ j
        by_cases hj : j = i
        · subst hj; simpa using h1
        · simpa [Function.update_of_ne hj] using h2 j
    rw [this, Measure.prod_prod, Measure.pi_pi]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => σ j (t j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => σ j (Function.update t i univ j))
        (Finset.mem_univ i)]
    rw [Function.update_self, measure_univ, one_mul]
    congr 1
    refine Finset.prod_congr rfl (fun j hj => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  -- the deviating payoff as a function of (own recommendation, everybody's quotes)
  set F : (ℝ × ℝ) × (Fin N → ℝ × ℝ) → ℝ := fun p => u ν (Function.update p.2 i (φ p.1)) i with hF
  have hu : Measurable (fun s : Fin N → ℝ × ℝ => u ν s i) := (meas_askPay hV i).add (meas_bidPay hV i)
  have hup' : Measurable (fun p : (ℝ × ℝ) × (Fin N → ℝ × ℝ) => Function.update p.2 i (φ p.1)) :=
    hup.comp ((hm.comp measurable_fst).prodMk measurable_snd)
  have hFm : Measurable F := hu.comp hup'
  have hFi : Integrable F ((σ i).prod (Measure.pi σ)) := by
    refine Integrable.of_bound hFm.aestronglyMeasurable 2 ?_
    have h1 : ∀ᵐ p ∂((σ i).prod (Measure.pi σ)), Feas p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (h.feas i)
    have h2 : ∀ᵐ p ∂((σ i).prod (Measure.pi σ)), ∀ j, Feas (p.2 j) :=
      Measure.quasiMeasurePreserving_snd.ae hfeas
    filter_upwards [h1, h2] with p hp1 hp2
    have hs' : ∀ j, Feas (Function.update p.2 i (φ p.1) j) := by
      intro j
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact hf _ hp1
      · rw [Function.update_of_ne hj]; exact hp2 j
    have := bound_pay hV hs' i
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (by linarith [this.1, this.2])
  have e1 : ∫ s, u ν (Function.update s i (φ (s i))) i ∂(Measure.pi σ)
      = ∫ p, F p ∂((σ i).prod (Measure.pi σ)) := by
    have hg : Measurable (fun s : Fin N → ℝ × ℝ => u ν (Function.update s i (φ (s i))) i) :=
      hu.comp (hup.comp ((hm.comp (measurable_pi_apply i)).prodMk measurable_id))
    conv_lhs => rw [← hmap]
    rw [integral_map hup.aemeasurable hg.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall (fun p => ?_))
    simp only [hF, Function.update_self, Function.update_idem]
  rw [e1, integral_prod F hFi]
  have hle : ∀ᵐ q ∂(σ i), ∫ s, F (q, s) ∂(Measure.pi σ) ≤ ∫ s, u ν s i ∂(Measure.pi σ) := by
    filter_upwards [h.feas i] with q hq
    exact h.best i (φ q) (hf q hq)
  refine (integral_mono_ae hFi.integral_prod_left (integrable_const _) hle).trans ?_
  simp

/-- The theorem for mixed Nash equilibria. -/
theorem all_msne_trivial (hV : Value ν) {σ : Fin N → Measure (ℝ × ℝ)} (h : IsMSNE ν σ)
    (hN : 2 ≤ N) (m : ℝ) (huniq : ∀ m', Fixed ν m' → m' = m) :
    Fixed ν m ∧ ∀ᵐ s ∂(Measure.pi σ), X s = a ν m ∧ Y s = b ν m ∧ 2 ≤ nA s ∧ 2 ≤ nB s :=
  all_equilibria_trivial hV (msne_isCE hV h) hN m huniq

/-! ### The hypotheses are not empty: `V` uniform on `[0,1]`, two makers -/

def unif : Measure ℝ := volume.restrict (Icc 0 1)

lemma unif_value : Value unif := by
  refine ⟨⟨by simp [unif]⟩, ?_, ae_restrict_mem measurableSet_Icc⟩
  unfold unif; infer_instance

lemma unif_A {x y : ℝ} (h0 : 0 ≤ (x+y)/2) (h1 : (x+y)/2 ≤ 1) :
    A unif x y = x * (1 - (x+y)/2) - (1 - ((x+y)/2)^2)/2 := by
  unfold A unif
  set m := (x+y)/2 with hm
  have : ∫ v in Icc (0:ℝ) 1, (if m < v then x - v else 0) = ∫ v in Ioc m 1, (x - v) := by
    have e : (fun v => if m < v then x - v else 0) = (Ioi m).indicator (fun v => x - v) := by
      funext v; simp [indicator_apply]
    rw [e, setIntegral_indicator measurableSet_Ioi]
    have : Icc (0:ℝ) 1 ∩ Ioi m = Ioc m 1 := by
      ext v
      simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_Ioc]
      constructor
      · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h', h⟩
      · rintro ⟨h, h'⟩; exact ⟨⟨by linarith, h'⟩, h⟩
    rw [this]
  rw [this, ← intervalIntegral.integral_of_le h1,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

lemma unif_B {x y : ℝ} (h0 : 0 ≤ (x+y)/2) (h1 : (x+y)/2 ≤ 1) :
    B unif x y = ((x+y)/2)^2/2 - y * ((x+y)/2) := by
  unfold B unif
  set m := (x+y)/2 with hm
  have : ∫ v in Icc (0:ℝ) 1, (if v < m then v - y else 0) = ∫ v in Ico 0 m, (v - y) := by
    have e : (fun v => if v < m then v - y else 0) = (Iio m).indicator (fun v => v - y) := by
      funext v; simp [indicator_apply]
    rw [e, setIntegral_indicator measurableSet_Iio]
    have : Icc (0:ℝ) 1 ∩ Iio m = Ico 0 m := by
      ext v
      simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ico]
      constructor
      · rintro ⟨⟨h, _⟩, h'⟩; exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩; exact ⟨⟨h, by linarith⟩, h'⟩
    rw [this]
  rw [this, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le h0,
    intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id intervalIntegrable_const,
    intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

/-- both makers quoting bid 1/4, ask 3/4 is a correlated equilibrium -/
lemma unif_equilibrium : IsCE unif (Measure.dirac (fun _ : Fin 2 => ((1/4 : ℝ), (3/4 : ℝ)))) := by
  have hf0 : Feas ((1/4 : ℝ), (3/4 : ℝ)) := ⟨by norm_num, by norm_num, by norm_num⟩
  refine ⟨inferInstance, ?_, fun i φ _ hf => ?_⟩
  · rw [ae_dirac_eq]; exact fun _ => hf0
  rw [integral_dirac, integral_dirac]
  have hq := hf _ hf0
  set q := φ (1/4, 3/4) with hqd
  set s0 : Fin 2 → ℝ × ℝ := fun _ => (1/4, 3/4) with hs0
  have hA0 : A unif (3/4) (1/4) = 0 := by
    rw [unif_A (by norm_num) (by norm_num)]; norm_num
  have hB0 : B unif (3/4) (1/4) = 0 := by
    rw [unif_B (by norm_num) (by norm_num)]; norm_num
  have hX0 : X s0 = 3/4 := le_antisymm (X_le s0 0) (le_X (fun _ => le_rfl))
  have hY0 : Y s0 = 1/4 := le_antisymm (Y_le (fun _ => le_rfl)) (le_Y s0 0)
  have h0 : u unif s0 i = 0 := by
    unfold u askPay bidPay
    rw [hX0, hY0, hA0, hB0]; simp
  change u unif (Function.update s0 i q) i ≤ u unif s0 i
  rw [h0]
  set s := Function.update s0 i q with hs
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, j ≠ i := exists_ne i
  have hsi : s i = q := by simp [hs]
  have hsj : s j = (1/4, 3/4) := by simp [hs, Function.update_of_ne hj, hs0]
  have hall : ∀ k : Fin 2, k = i ∨ k = j := by
    intro k; omega
  have hX : X s = min q.2 (3/4) := by
    refine le_antisymm (le_min (hsi ▸ X_le s i) ?_) (le_X (fun k => ?_))
    · have := X_le s j; rwa [hsj] at this
    · rcases hall k with h | h <;> rw [h]
      · rw [hsi]; exact min_le_left _ _
      · rw [hsj]; exact min_le_right _ _
  have hY : Y s = max q.1 (1/4) := by
    refine le_antisymm (Y_le (fun k => ?_)) (max_le (hsi ▸ le_Y s i) ?_)
    · rcases hall k with h | h <;> rw [h]
      · rw [hsi]; exact le_max_left _ _
      · rw [hsj]; exact le_max_right _ _
    · have := le_Y s j; rwa [hsj] at this
  obtain ⟨hq0, hq12, hq1⟩ := hq
  have hn : ∀ n : ℕ, 0 < n → ∀ z : ℝ, z ≤ 0 → z / n ≤ 0 :=
    fun n _ z hz => div_nonpos_of_nonpos_of_nonneg hz (Nat.cast_nonneg _)
  have hm0 : 0 ≤ (X s + Y s)/2 := by
    rw [hX, hY]
    have h1 : 0 ≤ min q.2 (3/4) := le_min (by linarith) (by norm_num)
    have h2 : (0:ℝ) ≤ max q.1 (1/4) := le_trans hq0 (le_max_left _ _)
    linarith
  have hm1 : (X s + Y s)/2 ≤ 1 := by
    rw [hX, hY]
    have h1 : min q.2 (3/4) ≤ 3/4 := min_le_right _ _
    have h2 : max q.1 (1/4) ≤ (1:ℝ) := max_le (by linarith) (by norm_num)
    linarith
  have hA := unif_A hm0 hm1
  have hB := unif_B hm0 hm1
  have ask : q.2 = X s → A unif (X s) (Y s) ≤ 0 := by
    intro h
    have h1 : X s ≤ 3/4 := by rw [hX]; exact min_le_right _ _
    have h2 : (1:ℝ)/4 ≤ Y s := by rw [hY]; exact le_max_right _ _
    have e : X s * (1 - (X s + Y s)/2) - (1 - ((X s + Y s)/2)^2)/2
        = (1 - (X s + Y s)/2) * (3 * X s - Y s - 2) / 4 := by ring
    rw [hA, e]
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - (X s + Y s)/2 by linarith)
      (show 3 * X s - Y s - 2 ≤ 0 by linarith)
    linarith
  have bid : q.1 = Y s → B unif (X s) (Y s) ≤ 0 := by
    intro h
    have h1 : X s ≤ 3/4 := by rw [hX]; exact min_le_right _ _
    have h2 : (1:ℝ)/4 ≤ Y s := by rw [hY]; exact le_max_right _ _
    have e : ((X s + Y s)/2)^2/2 - Y s * ((X s + Y s)/2)
        = ((X s + Y s)/2) * (X s - 3 * Y s) / 4 := by ring
    rw [hB, e]
    have := mul_nonpos_of_nonneg_of_nonpos hm0 (show X s - 3 * Y s ≤ 0 by linarith)
    linarith
  unfold u askPay bidPay
  rw [hsi]
  refine add_nonpos ?_ ?_
  · split_ifs with h
    · exact hn _ (nA_pos s) _ (ask h)
    · exact le_rfl
  · split_ifs with h
    · exact hn _ (nB_pos s) _ (bid h)
    · exact le_rfl

lemma unif_fixed : ∀ m, Fixed unif m → m = 1/2 := by
  intro m ⟨h0, h1, h2⟩
  have hG : ∀ t : ℝ, G unif t = volume.real (Icc (0:ℝ) 1 ∩ Iic t) := by
    intro t
    unfold G unif
    rw [measureReal_restrict_apply measurableSet_Iic, inter_comm]
  have hm0 : 0 < m := by
    by_contra h
    push Not at h
    have : G unif m ≤ 0 := by
      rw [hG]
      have : Icc (0:ℝ) 1 ∩ Iic m ⊆ {0} := by
        intro v hv
        exact le_antisymm (le_trans hv.2 h) hv.1.1
      refine le_of_eq ?_
      rw [measureReal_eq_zero_iff (by
        exact ne_top_of_le_ne_top (by simp) (measure_mono this))]
      exact measure_mono_null this (by simp)
    linarith
  have hm1 : m < 1 := by
    by_contra h
    push Not at h
    have : G unif m = 1 := by
      rw [hG]
      have : Icc (0:ℝ) 1 ∩ Iic m = Icc 0 1 :=
        inter_eq_left.2 (fun v hv => le_trans hv.2 h)
      rw [this]; simp
    linarith
  have hGm : G unif m < 1 := h1
  -- the zero-profit quotes of the uniform law
  have ha : a unif m = (1+m)/2 := by
    have e1 : A unif (a unif m) (2*m - a unif m) = 0 := by
      rw [A_eq unif_value (m := m) (by ring) hGm, sub_self, mul_zero]
    have c : (a unif m + (2*m - a unif m))/2 = m := by ring
    rw [unif_A (by rw [c]; exact hm0.le) (by rw [c]; exact hm1.le), c] at e1
    have : (1 - m) * (a unif m - (1+m)/2) = 0 := by linear_combination e1
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have hb : b unif m = m/2 := by
    have e1 : B unif (2*m - b unif m) (b unif m) = 0 := by
      rw [B_eq unif_value (m := m) (by ring) h0, sub_self, mul_zero]
    have c : ((2*m - b unif m) + b unif m)/2 = m := by ring
    rw [unif_B (by rw [c]; exact hm0.le) (by rw [c]; exact hm1.le), c] at e1
    have : m * (m/2 - b unif m) = 0 := by linear_combination e1
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  rw [ha, hb] at h2
  linarith

/-! ### Several fixed points: a mixed equilibrium with other prices

Two makers draw independent uniform types `t` and quote `(1 - a (1 - t), a t)`. The increasing
curve `a` makes each side of the book break even on its own. It solves a non-local equation, found
here by the inverse function theorem near the linear solution `f t = 3 t - 1`. -/

section Curve

abbrev CI := C(Icc (0:ℝ) 1, ℝ)

/-- extension of a function on `[0,1]` to the line -/
def ext (g : CI) : ℝ → ℝ := IccExtend zero_le_one g

lemma ext_cont (g : CI) : Continuous (ext g) := g.continuous.Icc_extend'

lemma ext_val (g : CI) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ext g t = g ⟨t, ht⟩ :=
  IccExtend_of_mem _ _ ht

lemma ext_bd (g : CI) (t : ℝ) : |ext g t| ≤ ‖g‖ := g.norm_coe_le_norm _

lemma ext_add (g g' : CI) (t : ℝ) : ext (g + g') t = ext g t + ext g' t := rfl
lemma ext_smul (r : ℝ) (g : CI) (t : ℝ) : ext (r • g) t = r * ext g t := rfl

/-- weighted mean of `F` over `[0, 1 - t]` -/
def Kw (k : ℕ) (F : ℝ → ℝ) (t : ℝ) : ℝ := ∫ v in (0:ℝ)..1, v ^ k * F ((1 - t) * v)

lemma Kw_cont (k : ℕ) {F : ℝ → ℝ} (hF : Continuous F) : Continuous (Kw k F) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (by fun_prop : Continuous fun p : ℝ × ℝ => p.2 ^ k * F ((1 - p.1) * p.2))

lemma Kw_int (k : ℕ) {F : ℝ → ℝ} (hF : Continuous F) (t : ℝ) :
    IntervalIntegrable (fun v => v ^ k * F ((1 - t) * v)) volume 0 1 :=
  (by fun_prop : Continuous fun v : ℝ => v ^ k * F ((1 - t) * v)).intervalIntegrable _ _

def KL (k : ℕ) : CI →ₗ[ℝ] CI where
  toFun g := ⟨fun t => Kw k (ext g) t, (Kw_cont k (ext_cont g)).comp continuous_subtype_val⟩
  map_add' g g' := by
    ext t
    change Kw k (ext (g + g')) t = Kw k (ext g) t + Kw k (ext g') t
    unfold Kw
    rw [← intervalIntegral.integral_add (Kw_int k (ext_cont g) _) (Kw_int k (ext_cont g') _)]
    simp only [ext_add, mul_add]
  map_smul' r g := by
    ext t
    change Kw k (ext (r • g)) t = r * Kw k (ext g) t
    unfold Kw
    rw [← intervalIntegral.integral_const_mul]
    simp only [ext_smul, mul_left_comm]

lemma KL_bound (k : ℕ) (g : CI) : ‖KL k g‖ ≤ (1 / (k + 1 : ℝ)) * ‖g‖ := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  change ‖Kw k (ext g) t‖ ≤ _
  unfold Kw
  have h : ∫ v in (0:ℝ)..1, v ^ k * ‖g‖ = (1 / (k + 1 : ℝ)) * ‖g‖ := by
    rw [intervalIntegral.integral_mul_const, integral_pow]; simp
  rw [← h]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (ae_of_all _ fun v hv => ?_)
    ((by fun_prop : Continuous fun v : ℝ => v ^ k * ‖g‖).intervalIntegrable _ _)
  have hv0 : 0 ≤ v := hv.1.le
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hv0 k)]
  exact mul_le_mul_of_nonneg_left (ext_bd g _) (pow_nonneg hv0 k)

def K (k : ℕ) : CI →L[ℝ] CI := (KL k).mkContinuous _ (KL_bound k)

def J1 (g : CI) (t : ℝ) : ℝ := ∫ w in (0:ℝ)..t, ext g w
def J0 (g : CI) (t : ℝ) : ℝ := ∫ w in (0:ℝ)..t, J1 g w

lemma J1_deriv (g : CI) (t : ℝ) : HasDerivAt (J1 g) (ext g t) t :=
  (ext_cont g).integral_hasStrictDerivAt 0 t |>.hasDerivAt
lemma J1_cont (g : CI) : Continuous (J1 g) :=
  continuous_iff_continuousAt.2 fun t => (J1_deriv g t).continuousAt
lemma J0_deriv (g : CI) (t : ℝ) : HasDerivAt (J0 g) (J1 g t) t :=
  (J1_cont g).integral_hasStrictDerivAt 0 t |>.hasDerivAt
lemma J0_cont (g : CI) : Continuous (J0 g) :=
  continuous_iff_continuousAt.2 fun t => (J0_deriv g t).continuousAt

lemma J1_bd (g : CI) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : |J1 g t| ≤ ‖g‖ := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := t)
    (f := ext g) (C := ‖g‖) (fun x _ => ext_bd g x)
  rw [sub_zero, abs_of_nonneg ht.1] at this
  exact le_trans this (mul_le_of_le_one_right (norm_nonneg _) ht.2)

lemma J0_bd (g : CI) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : |J0 g t| ≤ ‖g‖ := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := t)
    (f := J1 g) (C := ‖g‖) (fun x hx => by
      rw [uIoc_of_le ht.1] at hx
      exact J1_bd g ⟨hx.1.le, le_trans hx.2 ht.2⟩)
  rw [sub_zero, abs_of_nonneg ht.1] at this
  exact le_trans this (mul_le_of_le_one_right (norm_nonneg _) ht.2)

def P1L : CI →ₗ[ℝ] CI where
  toFun g := ⟨fun t => J1 g t, (J1_cont g).comp continuous_subtype_val⟩
  map_add' g g' := by
    ext t
    change J1 (g + g') t = J1 g t + J1 g' t
    unfold J1
    rw [← intervalIntegral.integral_add ((ext_cont g).intervalIntegrable _ _)
      ((ext_cont g').intervalIntegrable _ _)]
    rfl
  map_smul' r g := by
    ext t
    change J1 (r • g) t = r * J1 g t
    unfold J1
    rw [← intervalIntegral.integral_const_mul]; rfl

def P1 : CI →L[ℝ] CI := P1L.mkContinuous 1 fun g => by
  rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
  exact fun t => J1_bd g t.2

def P0L : CI →ₗ[ℝ] CI where
  toFun g := ⟨fun t => J0 g t, (J0_cont g).comp continuous_subtype_val⟩
  map_add' g g' := by
    ext t
    change J0 (g + g') t = J0 g t + J0 g' t
    unfold J0
    rw [← intervalIntegral.integral_add ((J1_cont g).intervalIntegrable _ _)
      ((J1_cont g').intervalIntegrable _ _)]
    congr 1
    funext w
    unfold J1
    rw [← intervalIntegral.integral_add ((ext_cont g).intervalIntegrable _ _)
      ((ext_cont g').intervalIntegrable _ _)]
    rfl
  map_smul' r g := by
    ext t
    change J0 (r • g) t = r * J0 g t
    unfold J0
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext w
    unfold J1
    rw [← intervalIntegral.integral_const_mul]; rfl

def P0 : CI →L[ℝ] CI := P0L.mkContinuous 1 fun g => by
  rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
  exact fun t => J0_bd g t.2

abbrev Z := CI × ℝ × ℝ

def tt : CI := ⟨fun t => t, continuous_subtype_val⟩
def one1 : Icc (0:ℝ) 1 := ⟨1, by norm_num⟩
def zero1 : Icc (0:ℝ) 1 := ⟨0, by norm_num⟩

/-- `f` and `f'` on `[0,1]`, with `f'' = g`, `f 0 = α`, `f' 0 = 3` -/
def fc (z : Z) : CI := z.2.1 • (1 : CI) + (3:ℝ) • tt + P0 z.1
def fp (z : Z) : CI := (3:ℝ) • (1 : CI) + P1 z.1

def ev (x : Icc (0:ℝ) 1) : CI →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x

/-- the part of the equations that does not depend on `κ` -/
def F0 (z : Z) : Z :=
  (z.1 + (2:ℝ) • K 2 z.1 - (3 * z.2.2) • (z.1 - K 2 z.1),
   ev one1 (P1 z.1) - 3 * z.2.2 * ev one1 (fp z + K 1 (fp z)),
   ev one1 (fc z) + 2 * ev zero1 (fc z) - 3 * z.2.2 * ev one1 (fc z - K 0 (fc z)))

/-- the part multiplied by `κ` -/
def Nl (z : Z) : Z :=
  let f := fc z
  let d := fp z
  let g := z.1
  ((6:ℝ) • (d * d) + (6:ℝ) • (f * g) - (2:ℝ) • (g * K 0 f) + (4:ℝ) • (d * K 1 d)
      - (2:ℝ) • (f * K 2 g) - (2:ℝ) • K 2 (d * d + f * g),
   ev one1 ((6:ℝ) • (f * d) - (2:ℝ) • (d * K 0 f) + (2:ℝ) • (f * K 1 d) + (2:ℝ) • K 1 (f * d)),
   ev one1 ((3:ℝ) • (f * f) - (2:ℝ) • (f * K 0 f) - K 0 (f * f)))

def z0 : Z := (0, -1, 0)

def H (p : ℝ × Z) : ℝ × Z := (p.1, F0 p.2 - p.1 • Nl p.2)

lemma Nl_contDiff : ContDiff ℝ 1 Nl := by
  unfold Nl fc fp
  fun_prop

/-- derivative of `F0` at `z0` -/
def D : Z →L[ℝ] Z :=
  let G : Z →L[ℝ] CI := ContinuousLinearMap.fst ℝ CI (ℝ × ℝ)
  let a : Z →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ CI (ℝ × ℝ))
  let l : Z →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ CI (ℝ × ℝ))
  (G + (2:ℝ) • (K 2).comp G).prod
    (((ev one1).comp (P1.comp G) - (27/2 : ℝ) • l).prod
      ((3:ℝ) • a + (ev one1).comp (P0.comp G) - (9:ℝ) • l))

lemma D_apply (w : Z) : D w = (w.1 + (2:ℝ) • K 2 w.1, ev one1 (P1 w.1) - 27/2 * w.2.2,
    3 * w.2.1 + ev one1 (P0 w.1) - 9 * w.2.2) := rfl

lemma K_apply (k : ℕ) (g : CI) (t : Icc (0:ℝ) 1) : K k g t = Kw k (ext g) t := rfl

lemma ext_const {g : CI} {c : ℝ} (h : ∀ t, g t = c) (x : ℝ) : ext g x = c := h _

lemma fc_z0 (t : Icc (0:ℝ) 1) : fc z0 t = -1 + 3 * t.1 := by
  have h : P0 z0.1 = 0 := by simp [z0]
  unfold fc
  rw [h]
  simp [z0, tt]

lemma fp_z0 (t : Icc (0:ℝ) 1) : fp z0 t = 3 := by
  have h : P1 z0.1 = 0 := by simp [z0]
  unfold fp
  rw [h]
  simp

lemma K1_fp0 : K 1 (fp z0) one1 = 3/2 := by
  rw [K_apply]
  unfold Kw
  simp only [ext_const fp_z0]
  rw [intervalIntegral.integral_mul_const, integral_pow]
  simp [one1]; norm_num

lemma K0_fc0 : K 0 (fc z0) one1 = -1 := by
  rw [K_apply]
  unfold Kw
  have h : ext (fc z0) 0 = -1 := by
    rw [ext_val _ (by norm_num : (0:ℝ) ∈ Icc (0:ℝ) 1), fc_z0]; simp
  simp [one1, h]

lemma F0_deriv : HasStrictFDerivAt F0 D z0 := by
  have hG : HasStrictFDerivAt (fun z : Z => z.1) (ContinuousLinearMap.fst ℝ CI (ℝ × ℝ)) z0 :=
    hasStrictFDerivAt_fst
  have ha : HasStrictFDerivAt (fun z : Z => z.2.1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ CI (ℝ × ℝ))) z0 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ CI (ℝ × ℝ))).hasStrictFDerivAt
  have hl : HasStrictFDerivAt (fun z : Z => z.2.2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ CI (ℝ × ℝ))) z0 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ CI (ℝ × ℝ))).hasStrictFDerivAt
  have hfc : HasStrictFDerivAt fc (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ CI (ℝ × ℝ))).smulRight (1 : CI)
      + P0.comp (ContinuousLinearMap.fst ℝ CI (ℝ × ℝ))) z0 := by
    have := ((ha.smul_const (1 : CI)).add_const ((3:ℝ) • tt)).add
      (P0.hasStrictFDerivAt.comp z0 hG)
    exact this
  have hfp : HasStrictFDerivAt fp (P1.comp (ContinuousLinearMap.fst ℝ CI (ℝ × ℝ))) z0 :=
    (P1.hasStrictFDerivAt.comp z0 hG).const_add ((3:ℝ) • (1 : CI))
  have h3 := hl.const_mul (3:ℝ)
  have c1 := (hG.add (((K 2).hasStrictFDerivAt.comp z0 hG).const_smul (2:ℝ))).sub
    (h3.smul (hG.sub ((K 2).hasStrictFDerivAt.comp z0 hG)))
  have c2 := ((ev one1).hasStrictFDerivAt.comp z0 (P1.hasStrictFDerivAt.comp z0 hG)).sub
    (h3.mul ((ev one1).hasStrictFDerivAt.comp z0
      (hfp.add ((K 1).hasStrictFDerivAt.comp z0 hfp))))
  have c3 := (((ev one1).hasStrictFDerivAt.comp z0 hfc).add
    (((ev zero1).hasStrictFDerivAt.comp z0 hfc).const_mul (2:ℝ))).sub
    (h3.mul ((ev one1).hasStrictFDerivAt.comp z0
      (hfc.sub ((K 0).hasStrictFDerivAt.comp z0 hfc))))
  refine (c1.prodMk (c2.prodMk c3)).congr_fderiv ?_
  have e1 : ev one1 (fp z0 + K 1 (fp z0)) = 9/2 := by
    change fp z0 one1 + K 1 (fp z0) one1 = 9/2
    rw [fp_z0, K1_fp0]; norm_num
  have e2 : ev one1 (fc z0 - K 0 (fc z0)) = 3 := by
    change fc z0 one1 - K 0 (fc z0) one1 = 3
    rw [fc_z0, K0_fc0]; simp [one1]
  have hz1 : z0.1 = 0 := rfl
  have hz2 : z0.2.2 = 0 := rfl
  have hP0 : ∀ g : CI, ev zero1 (P0 g) = 0 := fun g => by
    change J0 g 0 = 0
    simp [J0]
  refine ContinuousLinearMap.ext fun w => ?_
  rw [D_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [hz1, hz2]
  · simp [e1, hz2]; ring
  · have h1 : ∀ x, ev x (1 : CI) = 1 := fun x => rfl
    simp [e2, hz2, h1, hP0]; ring

lemma D_bij : Function.Bijective D := by
  have hu : IsUnit ((1 : CI →L[ℝ] CI) - (-(2:ℝ)) • K 2) := by
    refine isUnit_one_sub_of_norm_lt_one (x := (-(2:ℝ)) • K 2) ?_
    have h : ‖K 2‖ ≤ 1/3 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun g => ?_
      have h13 : (1 : ℝ) / ((2:ℕ) + 1) = 1/3 := by norm_num
      exact h13 ▸ KL_bound 2 g
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_smul_le _ _) ?_
    norm_num; linarith
  obtain ⟨U, hU⟩ := hu
  have hUa : ∀ g : CI, (U : CI →L[ℝ] CI) g = g + (2:ℝ) • K 2 g := fun g => by
    rw [hU]; simp
  constructor
  · rw [injective_iff_map_eq_zero]
    intro w hw
    rw [D_apply] at hw
    simp only [Prod.mk_eq_zero] at hw
    obtain ⟨h1, h2, h3⟩ := hw
    have g0 : w.1 = 0 := by
      have : (U : CI →L[ℝ] CI) w.1 = 0 := by rw [hUa]; exact h1
      have e := congrArg (fun T : CI →L[ℝ] CI => T w.1) U.inv_mul
      simp only [ContinuousLinearMap.mul_apply, this, map_zero] at e
      simpa using e.symm
    rw [g0] at h2 h3
    simp only [map_zero] at h2 h3
    have l0 : w.2.2 = 0 := by linarith
    have a0 : w.2.1 = 0 := by linarith
    exact Prod.ext g0 (Prod.ext a0 l0)
  · rintro ⟨R, r2, r3⟩
    set G : CI := (↑U⁻¹ : CI →L[ℝ] CI) R with hG
    have hGR : G + (2:ℝ) • K 2 G = R := by
      rw [← hUa]
      exact DFunLike.congr_fun U.mul_inv R
    set l : ℝ := (ev one1 (P1 G) - r2) * (2/27) with hl
    refine ⟨(G, (r3 - ev one1 (P0 G) + 9 * l) / 3, l), ?_⟩
    rw [D_apply]
    refine Prod.ext hGR (Prod.ext ?_ ?_)
    · simp only [hl]; ring
    · simp only; ring

lemma solve : ∃ (κ : ℝ) (z : Z), 0 < κ ∧ κ < 1/1000 ∧ ‖z.1‖ < 1/10 ∧ |z.2.1 + 1| < 1/10 ∧
    |z.2.2| < 1/100 ∧ F0 z = κ • Nl z := by
  have hN : HasStrictFDerivAt Nl (fderiv ℝ Nl z0) z0 :=
    Nl_contDiff.contDiffAt.hasStrictFDerivAt'
      (Nl_contDiff.differentiable one_ne_zero z0).hasFDerivAt one_ne_zero
  set N' := fderiv ℝ Nl z0 with hN'
  let k : ℝ × Z →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ Z
  let w : ℝ × Z →L[ℝ] Z := ContinuousLinearMap.snd ℝ ℝ Z
  let E : ℝ × Z →L[ℝ] ℝ × Z := k.prod (D.comp w - k.smulRight (Nl z0))
  have hE : HasStrictFDerivAt H E (0, z0) := by
    have hk : HasStrictFDerivAt (fun p : ℝ × Z => p.1) k (0, z0) := hasStrictFDerivAt_fst
    have hw : HasStrictFDerivAt (fun p : ℝ × Z => p.2) w (0, z0) := hasStrictFDerivAt_snd
    have h1 : HasStrictFDerivAt (fun p : ℝ × Z => F0 p.2) (D.comp w) (0, z0) :=
      F0_deriv.comp (0, z0) hw
    have h2 : HasStrictFDerivAt (fun p : ℝ × Z => Nl p.2) (N'.comp w) (0, z0) :=
      hN.comp (0, z0) hw
    refine (hk.prodMk (h1.sub (hk.smul h2))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p => ?_
    simp [E, k, w]
  have hbij : Function.Bijective E := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro p hp
      have h1 : p.1 = 0 := congrArg Prod.fst hp
      have h2 : D p.2 - p.1 • Nl z0 = 0 := congrArg Prod.snd hp
      rw [h1, zero_smul, sub_zero] at h2
      exact Prod.ext h1 (D_bij.1 (h2.trans (map_zero D).symm))
    · rintro ⟨r, y⟩
      obtain ⟨v, hv⟩ := D_bij.2 (y + r • Nl z0)
      refine ⟨(r, v), Prod.ext rfl ?_⟩
      change D v - r • Nl z0 = y
      rw [hv, add_sub_cancel_right]
  let e : (ℝ × Z) ≃L[ℝ] (ℝ × Z) := ContinuousLinearEquiv.ofBijective E
    (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2)
  have he : HasStrictFDerivAt H (e : ℝ × Z →L[ℝ] ℝ × Z) (0, z0) := by
    rw [ContinuousLinearEquiv.coe_ofBijective]; exact hE
  have H0 : H (0, z0) = (0, 0) := by
    have hF : F0 z0 = 0 := by
      have h3 : ev one1 (fc z0) + 2 * ev zero1 (fc z0) = 0 := by
        change fc z0 one1 + 2 * fc z0 zero1 = 0
        rw [fc_z0, fc_z0]; simp [one1, zero1]; norm_num
      have hz1 : z0.1 = 0 := rfl
      have hz2 : z0.2.2 = 0 := rfl
      unfold F0
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [hz1, hz2]
      · simp [hz1, hz2]
      · simp only [hz2, mul_zero, zero_mul, sub_zero]; exact h3
    simp [H, hF]
  have hr := he.eventually_right_inverse
  have ht := he.localInverse_tendsto
  rw [H0] at hr
  have hline : Tendsto (fun κ : ℝ => ((κ, 0) : ℝ × Z)) (𝓝[>] 0) (𝓝 (H (0, z0))) := by
    rw [H0]
    exact ((continuous_id.prodMk continuous_const).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hr' : ∀ᶠ κ : ℝ in 𝓝[>] 0, H (he.localInverse H e (0, z0) (κ, 0)) = (κ, 0) := by
    rw [H0] at hline
    exact hline.eventually hr
  have hb : ∀ᶠ p in 𝓝 ((0, z0) : ℝ × Z), p ∈ Metric.ball ((0, z0) : ℝ × Z) (1/1000) :=
    Metric.ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/1000)
  have hb' := (ht.comp hline).eventually hb
  obtain ⟨κ, ⟨h1, h2⟩, h3⟩ := ((hr'.and hb').and self_mem_nhdsWithin).exists
  set p := he.localInverse H e (0, z0) (κ, 0) with hp
  have hpk : p.1 = κ := congrArg Prod.fst h1
  have hpF : F0 p.2 - p.1 • Nl p.2 = 0 := congrArg Prod.snd h1
  change p ∈ Metric.ball ((0, z0) : ℝ × Z) (1/1000) at h2
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at h2
  obtain ⟨d1, d2⟩ := h2
  rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at d2
  obtain ⟨g1, a1, l1⟩ := d2
  rw [hpk, Real.dist_eq, sub_zero] at d1
  refine ⟨κ, p.2, h3, lt_of_abs_lt d1, ?_, ?_, ?_, ?_⟩
  · change dist p.2.1 0 < _ at g1
    rw [dist_zero_right] at g1; linarith
  · change dist p.2.2.1 (-1) < _ at a1
    rw [Real.dist_eq, sub_neg_eq_add] at a1; linarith
  · change dist p.2.2.2 0 < _ at l1
    rw [Real.dist_eq, sub_zero] at l1; linarith
  · rw [← hpk]; exact sub_eq_zero.1 hpF

end Curve

/-! #### From the three equations to the identity on `[0,1]` -/

lemma Kw_congr (k : ℕ) {F F' : ℝ → ℝ} (h : ∀ x ∈ Icc (0:ℝ) 1, F x = F' x) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : Kw k F t = Kw k F' t := by
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le zero_le_one] at hv
  have : (1 - t) * v ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (by linarith [ht.2]) hv.1,
      mul_le_one₀ (by linarith [ht.1]) hv.1 hv.2⟩
  simp only [h _ this]

lemma Kw_deriv (k : ℕ) {F F' : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (F' x) x) (hF' : Continuous F')
    (t0 : ℝ) : HasDerivAt (Kw k F) (-Kw (k+1) F' t0) t0 := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(|1 - t0| + 1)) (b := |1 - t0| + 1)).exists_bound_of_continuousOn
    hF'.continuousOn
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun t v => v ^ k * F ((1 - t) * v))
    (F' := fun t v => -(v ^ (k+1) * F' ((1 - t) * v))) (x₀ := t0) (s := Metric.ball t0 1)
    (bound := fun _ => M) (a := 0) (b := 1) (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun t => (by fun_prop : Continuous fun v : ℝ =>
      v ^ k * F ((1 - t) * v)).aestronglyMeasurable)
    (Kw_int k hFc t0)
    ((by fun_prop : Continuous fun v : ℝ => -(v ^ (k+1) * F' ((1 - t0) * v))).aestronglyMeasurable)
    (ae_of_all _ fun v hv t ht => by
      rw [uIoc_of_le zero_le_one] at hv
      have hv0 : 0 ≤ v := hv.1.le
      have h1 : |1 - t| ≤ |1 - t0| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at ht
        have := abs_sub_le (1:ℝ) t0 t
        rw [abs_sub_comm t0 t] at this
        linarith
      have h2 : |(1 - t) * v| ≤ |1 - t0| + 1 := by
        rw [abs_mul, abs_of_nonneg hv0]
        exact le_trans (mul_le_of_le_one_right (abs_nonneg _) hv.2) h1
      have h3 := hM _ (abs_le.1 h2)
      rw [norm_neg, norm_mul, Real.norm_of_nonneg (pow_nonneg hv0 _)]
      exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hv0 hv.2)) h3)
    intervalIntegrable_const
    (ae_of_all _ fun v _ t _ => by
      have h1 : HasDerivAt (fun t : ℝ => (1 - t) * v) (-v) t := by
        have := ((hasDerivAt_id t).const_sub 1).mul_const v
        simpa using this
      have h2 := ((hF ((1 - t) * v)).comp t h1).const_mul (v ^ k)
      refine h2.congr_deriv ?_
      ring)
  refine key.2.congr_deriv ?_
  rw [intervalIntegral.integral_neg]; rfl

lemma curve : ∃ (κ lam α : ℝ) (f fd : ℝ → ℝ), 0 < κ ∧ κ < 1/1000 ∧ |lam| < 1/100 ∧
    |α + 1| < 1/10 ∧ (∀ t, HasDerivAt f (fd t) t) ∧ (∀ t ∈ Icc (0:ℝ) 1, 29/10 ≤ fd t) ∧
    f 0 = α ∧ (∀ t ∈ Icc (0:ℝ) 1, |f t - α - 3 * t| ≤ 1/10) ∧
    ∀ t ∈ Icc (0:ℝ) 1, f t + 2 * Kw 0 f t - 3 * lam * (f t - Kw 0 f t)
      - κ * (3 * f t ^ 2 - 2 * f t * Kw 0 f t - Kw 0 (fun x => f x ^ 2) t) = 0 := by
  obtain ⟨κ, z, hκ0, hκ1, hg, ha, hl, heq⟩ := solve
  obtain ⟨g, α, lam⟩ := z
  simp only at hg ha hl
  set f : ℝ → ℝ := fun t => α + 3 * t + J0 g t with hf
  set fd : ℝ → ℝ := fun t => 3 + J1 g t with hfd
  set gg : ℝ → ℝ := ext g with hgg
  have df : ∀ t, HasDerivAt f (fd t) t := fun t => by
    have := (((hasDerivAt_id t).const_mul (3:ℝ)).const_add α).add (J0_deriv g t)
    exact this.congr_deriv (by simp [hfd])
  have dfd : ∀ t, HasDerivAt fd (gg t) t := fun t => (J1_deriv g t).const_add 3
  have fc_c : Continuous f := continuous_iff_continuousAt.2 fun x => (df x).continuousAt
  have fd_c : Continuous fd := continuous_iff_continuousAt.2 fun x => (dfd x).continuousAt
  have gg_c : Continuous gg := ext_cont g
  have f0 : f 0 = α := by simp [hf, J0]
  have fd0 : fd 0 = 3 := by simp [hfd, J1]
  have Fc : ∀ x ∈ Icc (0:ℝ) 1, ext (fc (g, α, lam)) x = f x := fun x hx => by
    rw [ext_val _ hx]
    change α * 1 + 3 * x + J0 g x = f x
    rw [mul_one]
  have Fp : ∀ x ∈ Icc (0:ℝ) 1, ext (fp (g, α, lam)) x = fd x := fun x hx => by
    rw [ext_val _ hx]
    change 3 * 1 + J1 g x = fd x
    rw [mul_one]
  set e0 : ℝ → ℝ := fun t => f t + 2 * Kw 0 f t - 3 * lam * (f t - Kw 0 f t)
      - κ * (3 * f t ^ 2 - 2 * f t * Kw 0 f t - Kw 0 (fun x => f x ^ 2) t) with he0
  set e1 : ℝ → ℝ := fun t => fd t - 2 * Kw 1 fd t - 3 * lam * (fd t + Kw 1 fd t)
      - κ * (6 * f t * fd t - 2 * fd t * Kw 0 f t + 2 * f t * Kw 1 fd t
        + 2 * Kw 1 (fun x => f x * fd x) t) with he1
  set e2 : ℝ → ℝ := fun t => gg t + 2 * Kw 2 gg t - 3 * lam * (gg t - Kw 2 gg t)
      - κ * (6 * fd t ^ 2 + 6 * f t * gg t - 2 * gg t * Kw 0 f t + 4 * fd t * Kw 1 fd t
        - 2 * f t * Kw 2 gg t - 2 * Kw 2 (fun x => fd x ^ 2 + f x * gg x) t) with he2
  have K0 : ∀ t, HasDerivAt (Kw 0 f) (-Kw 1 fd t) t := Kw_deriv 0 df fd_c
  have K1 : ∀ t, HasDerivAt (Kw 1 fd) (-Kw 2 gg t) t := Kw_deriv 1 dfd gg_c
  have d0 : ∀ t, HasDerivAt e0 (e1 t) t := fun t => by
    have dq : ∀ x, HasDerivAt (fun x => f x ^ 2) (2 * (f x * fd x)) x := fun x =>
      ((df x).pow 2).congr_deriv (by push_cast; ring)
    have Kq := Kw_deriv 0 dq (by fun_prop) t
    have e : Kw 1 (fun x => 2 * (f x * fd x)) t = 2 * Kw 1 (fun x => f x * fd x) t := by
      unfold Kw
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun v _ => by ring
    rw [e] at Kq
    have := ((((df t).add ((K0 t).const_mul 2)).sub (((df t).sub (K0 t)).const_mul (3 * lam))).sub
      (((((df t).pow 2).const_mul 3).sub (((df t).const_mul 2).mul (K0 t))).sub Kq |>.const_mul κ))
    refine this.congr_deriv ?_
    simp only [he1]; push_cast; ring
  have d1 : ∀ t, HasDerivAt e1 (e2 t) t := fun t => by
    have dp : ∀ x, HasDerivAt (fun x => f x * fd x) (fd x ^ 2 + f x * gg x) x := fun x =>
      ((df x).mul (dfd x)).congr_deriv (by ring)
    have Kp := Kw_deriv 1 dp (by fun_prop) t
    have := (((dfd t).sub ((K1 t).const_mul 2)).sub (((dfd t).add (K1 t)).const_mul (3 * lam))).sub
      (((((((df t).const_mul 6).mul (dfd t)).sub (((dfd t).const_mul 2).mul (K0 t))).add
        (((df t).const_mul 2).mul (K1 t))).add (Kp.const_mul 2)).const_mul κ)
    refine this.congr_deriv ?_
    simp only [he2]; ring
  have E1 := congrArg (fun w : Z => w.1) heq
  have E2 := congrArg (fun w : Z => w.2.1) heq
  have E3 := congrArg (fun w : Z => w.2.2) heq
  have h01 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have h00 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have z2 : ∀ t ∈ Icc (0:ℝ) 1, e2 t = 0 := fun t ht => by
    have h := congrArg (fun G : CI => G ⟨t, ht⟩) E1
    have v1 : g ⟨t, ht⟩ = gg t := (ext_val g ht).symm
    have v2 : fc (g, α, lam) ⟨t, ht⟩ = f t := by rw [← ext_val _ ht]; exact Fc t ht
    have v3 : fp (g, α, lam) ⟨t, ht⟩ = fd t := by rw [← ext_val _ ht]; exact Fp t ht
    have k2 : K 2 g ⟨t, ht⟩ = Kw 2 gg t := rfl
    have k0 : K 0 (fc (g, α, lam)) ⟨t, ht⟩ = Kw 0 f t := Kw_congr 0 Fc ht
    have k1 : K 1 (fp (g, α, lam)) ⟨t, ht⟩ = Kw 1 fd t := Kw_congr 1 Fp ht
    have k3 : K 2 (fp (g, α, lam) * fp (g, α, lam) + fc (g, α, lam) * g) ⟨t, ht⟩
        = Kw 2 (fun x => fd x ^ 2 + f x * gg x) t := by
      refine Kw_congr 2 (fun x hx => ?_) ht
      change ext (fp (g, α, lam)) x * ext (fp (g, α, lam)) x + ext (fc (g, α, lam)) x * gg x = _
      rw [Fp x hx, Fc x hx, sq]
    change g ⟨t, ht⟩ + 2 * K 2 g ⟨t, ht⟩ - 3 * lam * (g ⟨t, ht⟩ - K 2 g ⟨t, ht⟩)
      = κ * (6 * (fp (g, α, lam) ⟨t, ht⟩ * fp (g, α, lam) ⟨t, ht⟩)
          + 6 * (fc (g, α, lam) ⟨t, ht⟩ * g ⟨t, ht⟩)
          - 2 * (g ⟨t, ht⟩ * K 0 (fc (g, α, lam)) ⟨t, ht⟩)
          + 4 * (fp (g, α, lam) ⟨t, ht⟩ * K 1 (fp (g, α, lam)) ⟨t, ht⟩)
          - 2 * (fc (g, α, lam) ⟨t, ht⟩ * K 2 g ⟨t, ht⟩)
          - 2 * K 2 (fp (g, α, lam) * fp (g, α, lam) + fc (g, α, lam) * g) ⟨t, ht⟩) at h
    rw [v1, v2, v3, k2, k0, k1, k3] at h
    simp only [he2]; linear_combination h
  have z11 : e1 1 = 0 := by
    have v1 : P1 g one1 = J1 g 1 := rfl
    have v3 : fp (g, α, lam) one1 = fd 1 := by
      change fp (g, α, lam) ⟨1, h01⟩ = fd 1
      rw [← ext_val _ h01]; exact Fp 1 h01
    have v2 : fc (g, α, lam) one1 = f 1 := by
      change fc (g, α, lam) ⟨1, h01⟩ = f 1
      rw [← ext_val _ h01]; exact Fc 1 h01
    have k0 : K 0 (fc (g, α, lam)) one1 = Kw 0 f 1 := Kw_congr 0 Fc h01
    have k1 : K 1 (fp (g, α, lam)) one1 = Kw 1 fd 1 := Kw_congr 1 Fp h01
    have k3 : K 1 (fc (g, α, lam) * fp (g, α, lam)) one1 = Kw 1 (fun x => f x * fd x) 1 := by
      refine Kw_congr 1 (fun x hx => ?_) h01
      change ext (fc (g, α, lam)) x * ext (fp (g, α, lam)) x = _
      rw [Fp x hx, Fc x hx]
    have kk : Kw 1 fd 1 = 3/2 := by
      unfold Kw
      simp only [sub_self, zero_mul, fd0]
      rw [intervalIntegral.integral_mul_const, integral_pow]; norm_num
    change P1 g one1 - 3 * lam * (fp (g, α, lam) one1 + K 1 (fp (g, α, lam)) one1)
      = κ * (6 * (fc (g, α, lam) one1 * fp (g, α, lam) one1)
          - 2 * (fp (g, α, lam) one1 * K 0 (fc (g, α, lam)) one1)
          + 2 * (fc (g, α, lam) one1 * K 1 (fp (g, α, lam)) one1)
          + 2 * K 1 (fc (g, α, lam) * fp (g, α, lam)) one1) at E2
    rw [v1, v2, v3, k0, k1, k3] at E2
    have : fd 1 = 3 + J1 g 1 := rfl
    simp only [he1]; rw [kk] at E2 ⊢; linear_combination E2 + this
  have z01 : e0 1 = 0 := by
    have v2 : fc (g, α, lam) one1 = f 1 := by
      change fc (g, α, lam) ⟨1, h01⟩ = f 1
      rw [← ext_val _ h01]; exact Fc 1 h01
    have v4 : fc (g, α, lam) zero1 = α := by
      change fc (g, α, lam) ⟨0, h00⟩ = α
      rw [← ext_val _ h00, Fc 0 h00, f0]
    have k0 : K 0 (fc (g, α, lam)) one1 = Kw 0 f 1 := Kw_congr 0 Fc h01
    have k3 : K 0 (fc (g, α, lam) * fc (g, α, lam)) one1 = Kw 0 (fun x => f x ^ 2) 1 := by
      refine Kw_congr 0 (fun x hx => ?_) h01
      change ext (fc (g, α, lam)) x * ext (fc (g, α, lam)) x = _
      rw [Fc x hx, sq]
    have kk : Kw 0 f 1 = α := by
      unfold Kw
      simp [f0]
    change fc (g, α, lam) one1 + 2 * fc (g, α, lam) zero1
        - 3 * lam * (fc (g, α, lam) one1 - K 0 (fc (g, α, lam)) one1)
      = κ * (3 * (fc (g, α, lam) one1 * fc (g, α, lam) one1)
          - 2 * (fc (g, α, lam) one1 * K 0 (fc (g, α, lam)) one1)
          - K 0 (fc (g, α, lam) * fc (g, α, lam)) one1) at E3
    rw [v2, v4, k0, k3] at E3
    simp only [he0]; rw [kk] at E3 ⊢; linear_combination E3
  have const : ∀ (u u' : ℝ → ℝ), (∀ t, HasDerivAt u (u' t) t) → (∀ t ∈ Icc (0:ℝ) 1, u' t = 0) →
      u 1 = 0 → ∀ t ∈ Icc (0:ℝ) 1, u t = 0 := by
    intro u u' du hz h1 t ht
    have hc : ContinuousOn u (Icc 0 1) := fun x _ => (du x).continuousAt.continuousWithinAt
    have := constant_of_has_deriv_right_zero hc (fun x hx => by
      have := (du x).hasDerivWithinAt (s := Ici x)
      rwa [hz x (Ico_subset_Icc_self hx)] at this)
    rw [this t ht, ← this 1 h01, h1]
  have z1 := const e1 e2 d1 z2 z11
  have z0' := const e0 e1 d0 z1 z01
  refine ⟨κ, lam, α, f, fd, hκ0, hκ1, hl, ha, df, fun t ht => ?_, f0, fun t ht => ?_, z0'⟩
  · have := J1_bd g ht
    rw [abs_le] at this
    simp only [hfd]; linarith
  · have h : f t - α - 3 * t = J0 g t := by simp only [hf]; ring
    rw [h]; exact le_trans (J0_bd g ht) hg.le

/-! #### The value of the asset in the example -/

/-- a window of weight `3/5` around `1/2` and two clusters of weight `1/5` at `1/2 ∓ k` -/
def nu3 (k : ℝ) : Measure ℝ :=
  ENNReal.ofReal (10/3) • volume.restrict (Icc (41/100) (59/100))
  + ENNReal.ofReal 5 • volume.restrict (Icc (1/2 - k - 1/50) (1/2 - k + 1/50))
  + ENNReal.ofReal 5 • volume.restrict (Icc (1/2 + k - 1/50) (1/2 + k + 1/50))

lemma int_piece {F : ℝ → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ v ∈ Icc (0:ℝ) 1, |F v| ≤ C)
    {p q w : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) (hw : 0 ≤ w) :
    Integrable F (ENNReal.ofReal w • volume.restrict (Icc p q)) ∧
    ∫ v, F v ∂(ENNReal.ofReal w • volume.restrict (Icc p q)) = w * ∫ v in p..q, F v := by
  have hi : Integrable F (volume.restrict (Icc p q)) := by
    refine Integrable.of_bound hF.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    exact hC v ⟨le_trans hp hv.1, le_trans hv.2 hq⟩
  refine ⟨hi.smul_measure ENNReal.ofReal_ne_top, ?_⟩
  rw [integral_smul_measure, ENNReal.toReal_ofReal hw, smul_eq_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpq]

lemma int_nu3 {k : ℝ} (hk : k ∈ Icc (2/5 : ℝ) (9/20)) {F : ℝ → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ v ∈ Icc (0:ℝ) 1, |F v| ≤ C) :
    ∫ v, F v ∂(nu3 k) = 10/3 * (∫ v in (41/100:ℝ)..(59/100), F v)
      + 5 * (∫ v in (1/2 - k - 1/50)..(1/2 - k + 1/50), F v)
      + 5 * (∫ v in (1/2 + k - 1/50)..(1/2 + k + 1/50), F v) := by
  obtain ⟨k1, k2⟩ := hk
  have h1 := int_piece hF hC (p := 41/100) (q := 59/100) (w := 10/3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := int_piece hF hC (p := 1/2 - k - 1/50) (q := 1/2 - k + 1/50) (w := 5) (by linarith)
    (by linarith) (by linarith) (by norm_num)
  have h3 := int_piece hF hC (p := 1/2 + k - 1/50) (q := 1/2 + k + 1/50) (w := 5) (by linarith)
    (by linarith) (by linarith) (by norm_num)
  unfold nu3
  rw [integral_add_measure (h1.1.add_measure h2.1) h3.1, integral_add_measure h1.1 h2.1,
    h1.2, h2.2, h3.2]

lemma nu3_value {k : ℝ} (hk : k ∈ Icc (2/5 : ℝ) (9/20)) : Value (nu3 k) := by
  obtain ⟨k1, k2⟩ := id hk
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · simp only [nu3, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    have e1 : (10/3 : ℝ) * (59/100 - 41/100) = 3/5 := by norm_num
    have e2 : (5:ℝ) * (1/2 - k + 1/50 - (1/2 - k - 1/50)) = 1/5 := by ring
    have e3 : (5:ℝ) * (1/2 + k + 1/50 - (1/2 + k - 1/50)) = 1/5 := by ring
    rw [e1, e2, e3, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  · exact ⟨fun x => by simp [nu3, measure_singleton]⟩
  · unfold nu3
    have key : ∀ (p q : ℝ), 0 ≤ p → q ≤ 1 → ∀ c : ENNReal,
        ∀ᵐ v ∂(c • volume.restrict (Icc p q)), v ∈ Icc (0:ℝ) 1 := fun p q hp hq c => by
      refine Measure.ae_smul_measure ?_ c
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      exact ⟨le_trans hp hv.1, le_trans hv.2 hq⟩
    rw [ae_add_measure_iff, ae_add_measure_iff]
    exact ⟨⟨key _ _ (by norm_num) (by norm_num) _, key _ _ (by linarith) (by linarith) _⟩,
      key _ _ (by linarith) (by linarith) _⟩

lemma nu3_ac (k : ℝ) : nu3 k ≪ volume := by
  have h : ∀ (s : Set ℝ) (c : ENNReal), c • volume.restrict s ≪ volume := fun s c =>
    Measure.smul_absolutelyContinuous.trans Measure.absolutelyContinuous_restrict
  exact ((h _ _).add_left (h _ _)).add_left (h _ _)

lemma nu3_mu {k : ℝ} (hk : k ∈ Icc (2/5 : ℝ) (9/20)) : mu (nu3 k) = 1/2 := by
  unfold mu
  rw [int_nu3 hk (F := fun v => v) measurable_id (C := 1) (fun v hv => by
    rw [abs_of_nonneg hv.1]; exact hv.2)]
  simp only [integral_id]; ring

lemma nu3_flip {k : ℝ} (hk : k ∈ Icc (2/5 : ℝ) (9/20)) {F : ℝ → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ v ∈ Icc (0:ℝ) 1, |F v| ≤ C) :
    ∫ v, F v ∂(nu3 k) = ∫ v, F (1 - v) ∂(nu3 k) := by
  have hC' : ∀ v ∈ Icc (0:ℝ) 1, |F (1 - v)| ≤ C := fun v hv =>
    hC _ ⟨by linarith [hv.2], by linarith [hv.1]⟩
  rw [int_nu3 hk hF hC, int_nu3 hk (F := fun v => F (1 - v)) (by fun_prop) hC']
  simp only [intervalIntegral.integral_comp_sub_left]
  have e1 : (1:ℝ) - 59/100 = 41/100 := by norm_num
  have e2 : (1:ℝ) - 41/100 = 59/100 := by norm_num
  have e3 : 1 - (1/2 - k + 1/50) = 1/2 + k - 1/50 := by ring
  have e4 : 1 - (1/2 - k - 1/50) = 1/2 + k + 1/50 := by ring
  have e5 : 1 - (1/2 + k + 1/50) = 1/2 - k - 1/50 := by ring
  have e6 : 1 - (1/2 + k - 1/50) = 1/2 - k + 1/50 := by ring
  rw [e1, e2, e3, e4, e5, e6]; ring

lemma nu3_B {k : ℝ} (hk : k ∈ Icc (2/5 : ℝ) (9/20)) {x y : ℝ} :
    B (nu3 k) x y = A (nu3 k) (1 - y) (1 - x) := by
  unfold B A
  rw [nu3_flip hk (F := fun v => if v < (x+y)/2 then v - y else 0)
    (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (measurable_id.sub_const y) measurable_const) (C := 1 + |y|) (fun v hv => by
      split
      · have := abs_sub v y
        rw [abs_of_nonneg hv.1] at this
        linarith [hv.2]
      · rw [abs_zero]; positivity)]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  have h : (1 - v < (x+y)/2) ↔ ((1 - y + (1 - x))/2 < v) := by
    constructor <;> intro h <;> linarith
  have e : 1 - v - y = 1 - y - v := by ring
  simp only [h, e]

lemma int_above {p q m x : ℝ} (h1 : p ≤ m) (h2 : m ≤ q) :
    ∫ v in p..q, (if m < v then x - v else 0) = x * (q - m) - (q^2 - m^2)/2 := by
  have hm : Measurable fun v : ℝ => if m < v then x - v else 0 :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (measurable_id.const_sub x) measurable_const
  have hi : ∀ c d : ℝ, IntervalIntegrable (fun v : ℝ => if m < v then x - v else 0) volume c d := by
    intro c d
    have hg : IntervalIntegrable (fun v : ℝ => |x - v|) volume c d :=
      (by fun_prop : Continuous fun v : ℝ => |x - v|).intervalIntegrable _ _
    refine hg.mono_fun' hm.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    dsimp only
    split
    · exact le_rfl
    · simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi p m) (hi m q)]
  have z : ∫ v in p..m, (if m < v then x - v else 0) = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) (ae_of_all _ fun v hv => ?_),
      intervalIntegral.integral_zero]
    rw [uIoc_of_le h1] at hv
    exact if_neg (not_lt.2 hv.2)
  have w : ∫ v in m..q, (if m < v then x - v else 0) = ∫ v in m..q, (x - v) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun v hv => ?_)
    rw [uIoc_of_le h2] at hv
    exact if_pos hv.1
  rw [z, w, zero_add, intervalIntegral.integral_sub intervalIntegrable_const
    intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id,
    smul_eq_mul]
  ring

lemma nu3_A_split {k : ℝ} (hk : k ∈ Icc (2/5 : ℝ) (9/20)) {x y : ℝ}
    (h1 : 3/10 ≤ (x+y)/2) (h2 : (x+y)/2 ≤ 7/10) :
    A (nu3 k) x y = 10/3 * (∫ v in (41/100:ℝ)..(59/100), (if (x+y)/2 < v then x - v else 0))
      + (x - 1/2 - k)/5 := by
  obtain ⟨k1, k2⟩ := id hk
  set m := (x+y)/2 with hm
  unfold A
  rw [← hm, int_nu3 hk (F := fun v => if m < v then x - v else 0)
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (measurable_id.const_sub x) measurable_const) (C := |x| + 1) (fun v hv => by
      split
      · have := abs_sub x v
        rw [abs_of_nonneg hv.1] at this
        linarith [hv.2]
      · rw [abs_zero]; positivity)]
  have low : ∫ v in (1/2 - k - 1/50)..(1/2 - k + 1/50), (if m < v then x - v else 0) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun v hv => ?_),
      intervalIntegral.integral_zero]
    rw [uIcc_of_le (by linarith)] at hv
    exact if_neg (not_lt.2 (by linarith [hv.2]))
  have high : ∫ v in (1/2 + k - 1/50)..(1/2 + k + 1/50), (if m < v then x - v else 0)
      = (x - 1/2 - k)/25 := by
    rw [intervalIntegral.integral_congr (g := fun v => x - v) (fun v hv => ?_),
      intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    · ring
    rw [uIcc_of_le (by linarith)] at hv
    exact if_pos (by linarith [hv.1])
  rw [low, high]; ring

/-- the ask-side profit when the midpoint is in the window, in centred coordinates -/
lemma nu3_A_window {s X Y : ℝ} (hk : 5/2 * (s - 27/1000) ∈ Icc (2/5 : ℝ) (9/20))
    (h1 : -(9/100) ≤ (X+Y)/2) (h2 : (X+Y)/2 ≤ 9/100) :
    A (nu3 (5/2 * (s - 27/1000))) (1/2 + X) (1/2 + Y)
      = X * (1/2 - 10/3 * ((X+Y)/2)) - s/2 + 10/3 * ((X+Y)/2)^2 / 2 := by
  have e : (1/2 + X + (1/2 + Y))/2 = 1/2 + (X+Y)/2 := by ring
  rw [nu3_A_split hk (by rw [e]; linarith) (by rw [e]; linarith), e,
    int_above (by linarith) (by linarith)]
  ring

lemma nu3_A_below {s X Y : ℝ} (hk : 5/2 * (s - 27/1000) ∈ Icc (2/5 : ℝ) (9/20))
    (h1 : -(1/5) ≤ (X+Y)/2) (h2 : (X+Y)/2 ≤ -(9/100)) :
    A (nu3 (5/2 * (s - 27/1000))) (1/2 + X) (1/2 + Y)
      = 4/5 * X - (5/2 * (s - 27/1000))/5 := by
  have e : (1/2 + X + (1/2 + Y))/2 = 1/2 + (X+Y)/2 := by ring
  rw [nu3_A_split hk (by rw [e]; linarith) (by rw [e]; linarith), e]
  have : ∫ v in (41/100:ℝ)..(59/100), (if 1/2 + (X+Y)/2 < v then 1/2 + X - v else 0)
      = ∫ v in (41/100:ℝ)..(59/100), (if (41/100:ℝ) < v then 1/2 + X - v else 0) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun v hv => ?_)
    rw [uIoc_of_le (by norm_num)] at hv
    rw [if_pos hv.1, if_pos (by linarith [hv.1])]
  rw [this, int_above le_rfl (by norm_num)]
  ring

/-! #### The equilibrium -/

/-- payoff of a maker quoting `p` against one other maker quoting `p'` -/
lemma u_two (ν : Measure ℝ) (s : Fin 2 → ℝ × ℝ) (i j : Fin 2) (hij : i ≠ j)
    (h2 : (s i).2 ≠ (s j).2) (h1 : (s i).1 ≠ (s j).1) :
    u ν s i = (if (s i).2 < (s j).2 then A ν (s i).2 (max (s i).1 (s j).1) else 0)
      + (if (s j).1 < (s i).1 then B ν (min (s i).2 (s j).2) (s i).1 else 0) := by
  have hall : ∀ l : Fin 2, l = i ∨ l = j := fun l => by omega
  have hX : X s = min (s i).2 (s j).2 := by
    apply le_antisymm
    · exact le_min (X_le s i) (X_le s j)
    · exact le_X fun l => by
        rcases hall l with rfl | rfl
        · exact min_le_left _ _
        · exact min_le_right _ _
  have hY : Y s = max (s i).1 (s j).1 := by
    apply le_antisymm
    · exact Y_le fun l => by
        rcases hall l with rfl | rfl
        · exact le_max_left _ _
        · exact le_max_right _ _
    · exact max_le (le_Y s i) (le_Y s j)
  have ask : askPay ν s i
      = if (s i).2 < (s j).2 then A ν (s i).2 (max (s i).1 (s j).1) else 0 := by
    unfold askPay
    rcases lt_or_gt_of_ne h2 with h | h
    · have hx : X s = (s i).2 := by rw [hX, min_eq_left h.le]
      have hn : nA s = 1 := by
        unfold nA
        rw [Finset.card_eq_one]
        refine ⟨i, Finset.ext fun l => ?_⟩
        rw [Finset.mem_filter, Finset.mem_singleton, hx]
        refine ⟨fun hl => ?_, fun hl => ⟨Finset.mem_univ _, by rw [hl]⟩⟩
        rcases hall l with rfl | rfl
        · rfl
        · exact absurd hl.2.symm h2
      rw [if_pos hx.symm, if_pos h, hn, hx, hY, Nat.cast_one, div_one]
    · have hx : (s i).2 ≠ X s := by rw [hX, min_eq_right h.le]; exact h2
      rw [if_neg hx, if_neg (not_lt.2 h.le)]
  have bid : bidPay ν s i
      = if (s j).1 < (s i).1 then B ν (min (s i).2 (s j).2) (s i).1 else 0 := by
    unfold bidPay
    rcases lt_or_gt_of_ne h1 with h | h
    · have hy : (s i).1 ≠ Y s := by rw [hY, max_eq_right h.le]; exact h1
      rw [if_neg hy, if_neg (not_lt.2 h.le)]
    · have hy : Y s = (s i).1 := by rw [hY, max_eq_left h.le]
      have hn : nB s = 1 := by
        unfold nB
        rw [Finset.card_eq_one]
        refine ⟨i, Finset.ext fun l => ?_⟩
        rw [Finset.mem_filter, Finset.mem_singleton, hy]
        refine ⟨fun hl => ?_, fun hl => ⟨Finset.mem_univ _, by rw [hl]⟩⟩
        rcases hall l with rfl | rfl
        · rfl
        · exact absurd hl.2.symm h1
      rw [if_pos hy.symm, if_pos h, hn, hy, hX, Nat.cast_one, div_one]
  unfold u
  rw [ask, bid]

set_option maxHeartbeats 1600000 in
/-- The equilibrium exists for every family of values, indexed by the half-spread `s`, that has
mean `1/2`, is symmetric between the two sides, and has the profit formula of a flat middle
window. -/
lemma equilibrium_of (mk : ℝ → Measure ℝ)
    (mkV : ∀ s : ℝ, 197/1000 ≤ s → s ≤ 203/1000 → Value (mk s))
    (mkmu : ∀ s : ℝ, 197/1000 ≤ s → s ≤ 203/1000 → mu (mk s) = 1/2)
    (mkB : ∀ s : ℝ, 197/1000 ≤ s → s ≤ 203/1000 → ∀ x y : ℝ,
      B (mk s) x y = A (mk s) (1 - y) (1 - x))
    (mkW : ∀ s : ℝ, 197/1000 ≤ s → s ≤ 203/1000 → ∀ X Y : ℝ, -(9/100) ≤ (X+Y)/2 →
      (X+Y)/2 ≤ 9/100 → A (mk s) (1/2 + X) (1/2 + Y)
        = X * (1/2 - 10/3 * ((X+Y)/2)) - s/2 + 10/3 * ((X+Y)/2)^2 / 2)
    (mklow : ∀ s : ℝ, 197/1000 ≤ s → s ≤ 203/1000 → ∀ Z Xs Y : ℝ, -(1/2) ≤ Y →
      -(1/5) ≤ (Z+Y)/2 → Z ≤ Xs → (Xs+Y)/2 = -(9/100) →
      A (mk s) (1/2 + Z) (1/2 + Y) ≤ A (mk s) (1/2 + Xs) (1/2 + Y)) :
    ∃ s : ℝ, 197/1000 ≤ s ∧ s ≤ 203/1000 ∧
    ∃ σ : Fin 2 → Measure (ℝ × ℝ), IsMSNE (mk s) σ ∧
      (∀ x, ∀ᵐ q ∂(Measure.pi σ), X q ≠ x) ∧
      ∀ᵐ q ∂(Measure.pi σ), ∀ m, Fixed (mk s) m → ¬ (X q = a (mk s) m ∧ Y q = b (mk s) m) := by
  obtain ⟨κ, lam, α, f, fd, hκ0, hκ1, hl, hα, df, hfd, f0, hfb, heq⟩ := curve
  rw [abs_lt] at hl hα
  set s0 : ℝ := 1/5 + 3/10 * lam with hs0
  set c : ℝ := 2/5 * κ with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have hc1 : c ≤ 1/2000 := by rw [hc]; linarith
  have hsb : 197/1000 ≤ s0 ∧ s0 ≤ 203/1000 := by
    constructor <;> rw [hs0] <;> linarith [hl.1, hl.2]
  set ν := mk s0 with hν
  have hV : Value ν := mkV s0 hsb.1 hsb.2
  have hmu : mu ν = 1/2 := mkmu s0 hsb.1 hsb.2
  have flipB : ∀ x y : ℝ, B ν x y = A ν (1 - y) (1 - x) := mkB s0 hsb.1 hsb.2
  have win := mkW s0 hsb.1 hsb.2
  have low := mklow s0 hsb.1 hsb.2
  have fcont : Continuous f := continuous_iff_continuousAt.2 fun x => (df x).continuousAt
  have fmono : StrictMonoOn f (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) fcont.continuousOn fun x hx => ?_
    rw [(df x).deriv]
    rw [interior_Icc] at hx
    linarith [hfd x (Ioo_subset_Icc_self hx)]
  have fb : ∀ t ∈ Icc (0:ℝ) 1, |c * f t| ≤ 1/500 := fun t ht => by
    have h := abs_le.1 (hfb t ht)
    have hf3 : |f t| ≤ 4 := by
      rw [abs_le]; constructor <;> linarith [h.1, h.2, ht.1, ht.2, hα.1, hα.2]
    rw [abs_mul, abs_of_pos hc0]
    calc c * |f t| ≤ (1/2000) * 4 := mul_le_mul hc1 hf3 (abs_nonneg _) (by norm_num)
      _ = 1/500 := by norm_num
  set qa : ℝ → ℝ := fun t => 1/2 + (s0 + c * f t) with hqa
  set qb : ℝ → ℝ := fun t => 1 - qa (1 - t) with hqb
  have qa_c : Continuous qa := by rw [hqa]; fun_prop
  have qb_c : Continuous qb := by rw [hqb]; fun_prop
  have qa_mono : StrictMonoOn qa (Icc 0 1) := fun x hx y hy h => by
    have := mul_lt_mul_of_pos_left (fmono hx hy h) hc0
    simp only [hqa]; linarith
  have refl : ∀ t ∈ Icc (0:ℝ) 1, 1 - t ∈ Icc (0:ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have qa_b : ∀ t ∈ Icc (0:ℝ) 1, 69/100 ≤ qa t ∧ qa t ≤ 71/100 := fun t ht => by
    have := abs_le.1 (fb t ht)
    constructor <;> simp only [hqa] <;> linarith [this.1, this.2, hsb.1, hsb.2]
  have qb_b : ∀ t ∈ Icc (0:ℝ) 1, 29/100 ≤ qb t ∧ qb t ≤ 31/100 := fun t ht => by
    have := qa_b _ (refl t ht)
    constructor <;> simp only [hqb] <;> linarith [this.1, this.2]
  have feasq : ∀ t ∈ Icc (0:ℝ) 1, Feas (qb t, qa t) := fun t ht => by
    have h1 := qa_b t ht
    have h2 := qb_b t ht
    refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have acont : Continuous fun p : ℝ × ℝ => A ν p.1 p.2 := (cont_AB hV).1
  /- the ask side breaks even -/
  have zero : ∀ t ∈ Icc (0:ℝ) 1, ∫ w in (0:ℝ)..(1 - t), A ν (qa t) (1 - qa w) = 0 := by
    intro t ht
    have hs : 0 ≤ 1 - t := by linarith [ht.2]
    have hpt : ∀ w ∈ uIcc (0:ℝ) (1 - t), A ν (qa t) (1 - qa w)
        = c * (f t / 2 - (2/3 + lam) * f t / 2 + (2/3 + lam) / 2 * f w
          - κ/6 * (3 * f t ^ 2 - 2 * f t * f w - f w ^ 2)) := by
      intro w hw
      rw [uIcc_of_le hs] at hw
      have hw' : w ∈ Icc (0:ℝ) 1 := ⟨hw.1, le_trans hw.2 (by linarith [ht.1])⟩
      have h1 := abs_le.1 (fb t ht)
      have h2 := abs_le.1 (fb w hw')
      have e : 1 - qa w = 1/2 + (-(s0 + c * f w)) := by simp only [hqa]; ring
      rw [e]
      have h := win (s0 + c * f t) (-(s0 + c * f w))
        (by linarith [h1.1, h2.2]) (by linarith [h1.2, h2.1])
      simp only [hqa]
      rw [h, hs0, hc]; ring
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul]
    have m1 : ∀ F : ℝ → ℝ, ∫ w in (0:ℝ)..(1 - t), F w = (1 - t) * Kw 0 F t := fun F => by
      unfold Kw
      simp only [pow_zero, one_mul]
      rw [intervalIntegral.mul_integral_comp_mul_left, mul_zero, mul_one]
    have i1 : IntervalIntegrable f volume 0 (1 - t) := fcont.intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun w => f w ^ 2) volume 0 (1 - t) :=
      (fcont.pow 2).intervalIntegrable _ _
    have split : ∫ w in (0:ℝ)..(1 - t), (f t / 2 - (2/3 + lam) * f t / 2 + (2/3 + lam) / 2 * f w
          - κ/6 * (3 * f t ^ 2 - 2 * f t * f w - f w ^ 2))
        = (1 - t) * (f t / 2 - (2/3 + lam) * f t / 2 - κ/6 * (3 * f t ^ 2))
          + ((2/3 + lam) / 2 + κ/6 * (2 * f t)) * (∫ w in (0:ℝ)..(1 - t), f w)
          + κ/6 * (∫ w in (0:ℝ)..(1 - t), f w ^ 2) := by
      have e : ∀ w : ℝ, f t / 2 - (2/3 + lam) * f t / 2 + (2/3 + lam) / 2 * f w
            - κ/6 * (3 * f t ^ 2 - 2 * f t * f w - f w ^ 2)
          = (f t / 2 - (2/3 + lam) * f t / 2 - κ/6 * (3 * f t ^ 2))
            + ((2/3 + lam) / 2 + κ/6 * (2 * f t)) * f w + κ/6 * f w ^ 2 := fun w => by ring
      simp only [e]
      rw [intervalIntegral.integral_add (intervalIntegrable_const.add (i1.const_mul _))
        (i2.const_mul _), intervalIntegral.integral_add intervalIntegrable_const (i1.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [split, m1, m1]
    linear_combination (c * (1 - t) / 6) * heq t ht
  /- the profit of an ask `x` against the other maker's type `τ` -/
  set gA : ℝ → ℝ → ℝ := fun x τ =>
    if x ≤ 1/2 then 0 else if x < qa τ then A ν x (qb τ) else 0 with hgA
  have acb : ∀ x, Continuous fun τ => A ν x (qb τ) := fun x =>
    acont.comp (continuous_const.prodMk qb_c)
  have gA_meas : Measurable fun p : ℝ × ℝ => gA p.1 p.2 := by
    refine Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_fst (qa_c.measurable.comp measurable_snd)) ?_
        measurable_const)
    exact (acont.comp (continuous_fst.prodMk (qb_c.comp continuous_snd))).measurable
  have gA_int : ∀ x, IntervalIntegrable (gA x) volume 0 1 := fun x => by
    have hg : IntervalIntegrable (fun τ => |A ν x (qb τ)|) volume 0 1 :=
      (acb x).abs.intervalIntegrable _ _
    refine hg.mono_fun' (gA_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun τ => ?_)
    simp only [hgA]
    split
    · simp
    · split
      · exact le_of_eq (Real.norm_eq_abs _)
      · simp
  have on_curve : ∀ t ∈ Icc (0:ℝ) 1, ∫ τ in (0:ℝ)..1, gA (qa t) τ = 0 := by
    intro t ht
    have hx : ¬ qa t ≤ 1/2 := by linarith [(qa_b t ht).1]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := t)
      ((gA_int _).mono_set (by
        rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl ht.2))
      ((gA_int _).mono_set (by
        rw [uIcc_of_le ht.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ht.1 le_rfl))]
    have z : ∫ τ in (0:ℝ)..t, gA (qa t) τ = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) (ae_of_all _ fun τ hτ => ?_),
        intervalIntegral.integral_zero]
      rw [uIoc_of_le ht.1] at hτ
      have hτ' : τ ∈ Icc (0:ℝ) 1 := ⟨hτ.1.le, le_trans hτ.2 ht.2⟩
      simp only [hgA]
      rw [if_neg hx, if_neg (not_lt.2 (qa_mono.monotoneOn hτ' ht hτ.2))]
    have w : ∫ τ in t..1, gA (qa t) τ = ∫ τ in t..1, A ν (qa t) (qb τ) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun τ hτ => ?_)
      rw [uIoc_of_le ht.2] at hτ
      have hτ' : τ ∈ Icc (0:ℝ) 1 := ⟨le_trans ht.1 hτ.1.le, hτ.2⟩
      simp only [hgA]
      rw [if_neg hx, if_pos (qa_mono ht hτ' hτ.1)]
    rw [z, w, zero_add]
    have := intervalIntegral.integral_comp_sub_left (a := t) (b := 1)
      (fun w => A ν (qa t) (1 - qa w)) 1
    rw [sub_self] at this
    simp only [hqb]
    rw [this]
    exact zero t ht
  have below : ∀ x, 1/2 < x → x < qa 0 → ∀ τ ∈ Icc (0:ℝ) 1,
      A ν x (qb τ) ≤ A ν (qa 0) (qb τ) := by
    intro x hx1 hx2 τ hτ
    have h00 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
    have h1 := abs_le.1 (fb 0 h00)
    have h2 := abs_le.1 (fb _ (refl τ hτ))
    set X' := s0 + c * f 0 with hX'
    set Y' := -(s0 + c * f (1 - τ)) with hY'
    set X0 := x - 1/2 with hX0
    have e1 : qb τ = 1/2 + Y' := by simp only [hqb, hqa, hY']; ring
    have e2 : qa 0 = 1/2 + X' := rfl
    have e3 : x = 1/2 + X0 := by rw [hX0]; ring
    have hX0' : X0 < X' := by rw [e2] at hx2; rw [hX0]; linarith
    have hX00 : 0 < X0 := by rw [hX0]; linarith
    have bX : X' ≤ 205/1000 ∧ 195/1000 ≤ X' := by
      constructor <;> rw [hX'] <;> linarith [h1.1, h1.2, hsb.1, hsb.2]
    have bY : Y' ≤ -(195/1000) ∧ -(205/1000) ≤ Y' := by
      constructor <;> rw [hY'] <;> linarith [h2.1, h2.2, hsb.1, hsb.2]
    have n' : -(9/100) ≤ (X'+Y')/2 ∧ (X'+Y')/2 ≤ 9/100 := by
      constructor <;> rw [hX', hY'] <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have W := win X' Y' n'.1 n'.2
    have mono : ∀ Z : ℝ, Z ≤ X' → -(9/100) ≤ (Z+Y')/2 →
        Z * (1/2 - 10/3 * ((Z+Y')/2)) - s0/2 + 10/3 * ((Z+Y')/2)^2 / 2
          ≤ X' * (1/2 - 10/3 * ((X'+Y')/2)) - s0/2 + 10/3 * ((X'+Y')/2)^2 / 2 := by
      intro Z hZ _
      have h : 0 ≤ (X' - Z) * (1/2 - 10/3 * (3 * Z + 3 * X' + 2 * Y') / 8) :=
        mul_nonneg (by linarith) (by linarith [bX.1, bY.1])
      linear_combination h
    rw [e1, e2, e3, W]
    rcases le_or_gt (-(9/100)) ((X0+Y')/2) with hn | hn
    · rw [win X0 Y' hn (by linarith [n'.2])]
      exact mono X0 hX0'.le hn
    · set Xs : ℝ := -(18/100) - Y' with hXs
      have hXs1 : Xs ≤ X' := by rw [hXs]; linarith [bY.2, bX.2]
      have hXsn : (Xs+Y')/2 = -(9/100) := by rw [hXs]; ring
      have hlt : X0 ≤ Xs := by rw [hXs]; linarith
      refine le_trans (low X0 Xs Y' (by linarith [bY.2]) (by linarith [bY.2]) hlt hXsn) ?_
      rw [win Xs Y' (by rw [hXsn]) (by rw [hXsn]; norm_num)]
      exact mono Xs hXs1 (by rw [hXsn])
  have ask_nonpos : ∀ x, ∫ τ in (0:ℝ)..1, gA x τ ≤ 0 := by
    intro x
    have h00 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
    have h01 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
    rcases le_or_gt x (1/2) with hx | hx
    · have z : gA x = fun _ => 0 := by
        funext τ; simp only [hgA, if_pos hx]
      rw [z, intervalIntegral.integral_zero]
    have hx' : ¬ x ≤ 1/2 := not_le.2 hx
    rcases lt_or_ge x (qa 0) with h0 | h0
    · have hle : ∫ τ in (0:ℝ)..1, gA x τ ≤ ∫ τ in (0:ℝ)..1, gA (qa 0) τ := by
        refine intervalIntegral.integral_mono_ae_restrict zero_le_one (gA_int _) (gA_int _) ?_
        have hne : ∀ᵐ τ ∂(volume.restrict (Icc (0:ℝ) 1)), τ ≠ 0 :=
          ae_restrict_of_ae (Measure.ae_ne _ _)
        filter_upwards [ae_restrict_mem measurableSet_Icc, hne] with τ hτ hτ0
        have hpos : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτ0)
        have hlt : qa 0 < qa τ := qa_mono h00 hτ hpos
        have hx0 : ¬ qa 0 ≤ 1/2 := by linarith [(qa_b 0 h00).1]
        simp only [hgA]
        rw [if_neg hx', if_neg hx0, if_pos (lt_trans h0 hlt), if_pos hlt]
        exact below x hx h0 τ hτ
      rwa [on_curve 0 h00] at hle
    rcases le_or_gt (qa 1) x with h1 | h1
    · refine le_of_eq ?_
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun τ hτ => ?_),
        intervalIntegral.integral_zero]
      rw [uIcc_of_le zero_le_one] at hτ
      simp only [hgA]
      rw [if_neg hx', if_neg (not_lt.2 (le_trans (qa_mono.monotoneOn hτ h01 hτ.2) h1))]
    · obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one qa_c.continuousOn ⟨h0, h1.le⟩
      rw [← e]
      exact (on_curve t ht).le
  /- payoffs -/
  set Q : ℝ → ℝ × ℝ := fun t => (qb t, qa t) with hQ
  have Qm : Measurable Q := (qb_c.prodMk qa_c).measurable
  set L : Measure ℝ := volume.restrict (Icc (0:ℝ) 1) with hL
  haveI : IsProbabilityMeasure L := ⟨by simp [hL]⟩
  have Lint : ∀ F : ℝ → ℝ, ∫ t, F t ∂L = ∫ t in (0:ℝ)..1, F t := fun F => by
    rw [hL, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have Lmem : ∀ᵐ t ∂L, t ∈ Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have Lne : ∀ d : ℝ, ∀ᵐ t ∂L, t ≠ d := fun d => ae_restrict_of_ae (Measure.ae_ne _ _)
  set σ0 : Measure (ℝ × ℝ) := L.map Q with hσ0
  haveI : IsProbabilityMeasure σ0 := by rw [hσ0]; infer_instance
  have σfeas : ∀ᵐ q ∂σ0, Feas q := by
    have hS : MeasurableSet {q : ℝ × ℝ | Feas q} := by
      unfold Feas
      exact (measurableSet_le measurable_const measurable_fst).inter
        ((measurableSet_le measurable_fst measurable_snd).inter
          (measurableSet_le measurable_snd measurable_const))
    rw [hσ0, ae_map_iff Qm.aemeasurable hS]
    filter_upwards [Lmem] with t ht using feasq t ht
  set QQ : ℝ × ℝ → (Fin 2 → ℝ × ℝ) := fun p => ![Q p.1, Q p.2] with hQQ
  have QQm : Measurable QQ := by
    refine measurable_pi_iff.2 fun i => ?_
    fin_cases i
    · exact Qm.comp measurable_fst
    · exact Qm.comp measurable_snd
  have hpi : Measure.pi (fun _ : Fin 2 => σ0) = (L.prod L).map QQ := by
    have h := (measurePreserving_finTwoArrow σ0).symm.map_eq
    have e : QQ = (MeasurableEquiv.finTwoArrow (α := ℝ × ℝ)).symm ∘ Prod.map Q Q := by
      funext p i; fin_cases i <;> rfl
    rw [e, ← Measure.map_map (MeasurableEquiv.finTwoArrow (α := ℝ × ℝ)).symm.measurable
      (Qm.prodMap Qm), ← Measure.map_prod_map L L Qm Qm, ← hσ0, h]
  /- the exact payoff of two types -/
  have inj : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≠ y → qa x ≠ qa y := fun x hx y hy h e =>
    h (qa_mono.injOn hx hy e)
  have pair : ∀ t ∈ Icc (0:ℝ) 1, ∀ τ ∈ Icc (0:ℝ) 1, t ≠ τ → ∀ (s : Fin 2 → ℝ × ℝ)
      (i j : Fin 2), i ≠ j → s i = Q t → s j = Q τ →
      u ν s i = gA (qa t) τ + gA (qa (1 - t)) (1 - τ) := by
    intro t ht τ hτ hne s i j hij hi hj
    have hbne : qb t ≠ qb τ := fun e => by
      have : qa (1 - t) = qa (1 - τ) := by simp only [hqb] at e; linarith
      exact inj _ (refl t ht) _ (refl τ hτ) (fun h => hne (by linarith)) this
    rw [u_two ν s i j hij (by rw [hi, hj]; exact inj t ht τ hτ hne) (by rw [hi, hj]; exact hbne),
      hi, hj]
    simp only [hQ, hgA]
    have hx : ¬ qa t ≤ 1/2 := by linarith [(qa_b t ht).1]
    have hx' : ¬ qa (1 - t) ≤ 1/2 := by linarith [(qa_b _ (refl t ht)).1]
    rw [if_neg hx, if_neg hx']
    congr 1
    · by_cases h : qa t < qa τ
      · have htτ : t < τ := (qa_mono.lt_iff_lt ht hτ).1 h
        have : qb t ≤ qb τ := by
          have := qa_mono.monotoneOn (refl τ hτ) (refl t ht) (by linarith : 1 - τ ≤ 1 - t)
          simp only [hqb]; linarith
        rw [if_pos h, if_pos h, max_eq_right this]
      · rw [if_neg h, if_neg h]
    · have iff : qb τ < qb t ↔ qa (1 - t) < qa (1 - τ) := by
        simp only [hqb]; constructor <;> intro h <;> linarith
      by_cases h : qb τ < qb t
      · have h' := iff.1 h
        have hlt : 1 - t < 1 - τ := (qa_mono.lt_iff_lt (refl t ht) (refl τ hτ)).1 h'
        have hm : min (qa t) (qa τ) = qa τ :=
          min_eq_right (qa_mono.monotoneOn hτ ht (by linarith))
        rw [if_pos h, if_pos h', hm, flipB]
        have e1 : 1 - qb t = qa (1 - t) := by simp only [hqb]; ring
        have e2 : 1 - qa τ = qb (1 - τ) := by simp only [hqb, sub_sub_cancel]
        rw [e1, e2]
      · rw [if_neg h, if_neg (mt iff.2 h)]
  /- the bound for a deviation -/
  have devb : ∀ q : ℝ × ℝ, Feas q → ∀ τ ∈ Icc (0:ℝ) 1, qa τ ≠ q.2 → qb τ ≠ q.1 →
      ∀ (s : Fin 2 → ℝ × ℝ) (i j : Fin 2), i ≠ j → s i = q → s j = Q τ →
      u ν s i ≤ gA q.2 τ + gA (1 - q.1) (1 - τ) := by
    intro q hq τ hτ n2 n1 s i j hij hi hj
    rw [u_two ν s i j hij (by rw [hi, hj]; exact n2.symm) (by rw [hi, hj]; exact n1.symm), hi, hj]
    simp only [hQ]
    have ha := qa_b τ hτ
    have hb := qb_b τ hτ
    refine add_le_add ?_ ?_
    · simp only [hgA]
      by_cases h : q.2 ≤ 1/2
      · rw [if_pos h]
        split
        · exact A_nonpos hV (by rw [hmu]; exact h)
        · exact le_rfl
      · rw [if_neg h]
        split
        · refine A_anti hV (le_max_right _ _) (max_le hq.2.1 ?_)
          linarith [hb.2]
        · exact le_rfl
    · have e0 : qa (1 - (1 - τ)) = qa τ := by rw [sub_sub_cancel]
      have eb : qb (1 - τ) = 1 - qa τ := by simp only [hqb, e0]
      have iff : qb τ < q.1 ↔ 1 - q.1 < qa (1 - τ) := by
        simp only [hqb]; constructor <;> intro h <;> linarith
      simp only [hgA]
      by_cases h : (1 - q.1) ≤ 1/2
      · rw [if_pos h]
        split
        · rw [flipB]
          exact A_nonpos hV (by rw [hmu]; exact h)
        · exact le_rfl
      · rw [if_neg h]
        by_cases h' : qb τ < q.1
        · rw [if_pos h', if_pos (iff.1 h'), eb]
          have hq1 : q.1 ≤ min q.2 (qa τ) := le_min hq.2.1 (by linarith [ha.1])
          refine le_trans (B_mono hV hq1 (min_le_right _ _)) (le_of_eq ?_)
          rw [flipB]
        · rw [if_neg h', if_neg (mt iff.2 h')]
  have flip : ∀ F : ℝ → ℝ, ∫ τ in (0:ℝ)..1, F (1 - τ) = ∫ τ in (0:ℝ)..1, F τ := fun F => by
    rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  have gA_int' : ∀ x, IntervalIntegrable (fun τ => gA x (1 - τ)) volume 0 1 := fun x => by
    have := ((gA_int x).comp_sub_left 1).symm
    rwa [sub_self, sub_zero] at this
  have toL : ∀ F : ℝ → ℝ, IntervalIntegrable F volume 0 1 → Integrable F L := fun F hF => by
    change IntegrableOn F (Icc 0 1) volume
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hF
  have two : ∀ i : Fin 2, ∃ j, j ≠ i := fun i => by
    fin_cases i
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  have msne : IsMSNE ν (fun _ : Fin 2 => σ0) := by
    refine ⟨fun _ => inferInstance, fun _ => σfeas, fun i q hq => ?_⟩
    haveI := hV.prob
    rw [hpi]
    have feasQQ : ∀ᵐ p ∂(L.prod L), ∀ l, Feas (QQ p l) := by
      have h1 := Measure.quasiMeasurePreserving_fst.ae (μa := L.prod L) (μb := L) Lmem
      have h2 := Measure.quasiMeasurePreserving_snd.ae (μa := L.prod L) (μb := L) Lmem
      filter_upwards [h1, h2] with p a1 a2 l
      fin_cases l
      · exact feasq _ a1
      · exact feasq _ a2
    have um : ∀ i : Fin 2, Measurable fun s : Fin 2 → ℝ × ℝ => u ν s i := fun i =>
      (meas_askPay hV i).add (meas_bidPay hV i)
    have upm : Measurable fun p : ℝ × ℝ => Function.update (QQ p) i q := by
      refine measurable_pi_iff.2 fun l => ?_
      by_cases h : l = i
      · subst h; simp
      · simp only [Function.update_of_ne h]; exact (measurable_pi_apply l).comp QQm
    have int1 : Integrable (fun p => u ν (Function.update (QQ p) i q) i) (L.prod L) := by
      have hm : Measurable fun p => u ν (Function.update (QQ p) i q) i := (um i).comp upm
      refine Integrable.of_bound hm.aestronglyMeasurable (1 + 1) ?_
      filter_upwards [feasQQ] with p hp
      rw [Real.norm_eq_abs]
      have := bound_pay (ν := ν) hV (s := Function.update (QQ p) i q) (fun l => by
        by_cases h : l = i
        · subst h; simpa using hq
        · rw [Function.update_of_ne h]; exact hp l) i
      exact le_trans (abs_add_le _ _) (add_le_add this.1 this.2)
    have int2 : Integrable (fun p => u ν (QQ p) i) (L.prod L) := by
      have hm : Measurable fun p => u ν (QQ p) i := (um i).comp QQm
      refine Integrable.of_bound hm.aestronglyMeasurable (1 + 1) ?_
      filter_upwards [feasQQ] with p hp
      rw [Real.norm_eq_abs]
      have := bound_pay hV hp i
      exact le_trans (abs_add_le _ _) (add_le_add this.1 this.2)
    have um_up : AEStronglyMeasurable (fun s => u ν (Function.update s i q) i)
        ((L.prod L).map QQ) :=
      ((um i).comp (by
        refine measurable_pi_iff.2 fun l => ?_
        by_cases h : l = i
        · subst h; simp
        · simp only [Function.update_of_ne h]; exact measurable_pi_apply l)).aestronglyMeasurable
    rw [integral_map QQm.aemeasurable um_up,
      integral_map QQm.aemeasurable (um i).aestronglyMeasurable]
    have key : ∀ (g : ℝ × ℝ → ℝ), Integrable g (L.prod L) → ∀ h : ℝ → ℝ → ℝ,
        (∀ t τ, h t τ = if i = 0 then g (t, τ) else g (τ, t)) →
        ∫ p, g p ∂(L.prod L) = ∫ t, ∫ τ, h t τ ∂L ∂L := by
      intro g hg h e
      by_cases hi : i = 0
      · rw [integral_prod g hg]
        simp only [e, if_pos hi]
      · rw [integral_prod_symm g hg]
        simp only [e, if_neg hi]
    have hdev : ∫ p, u ν (Function.update (QQ p) i q) i ∂(L.prod L) ≤ 0 := by
      rw [key _ int1 (fun t τ => u ν (Function.update
        (QQ (if i = 0 then (t, τ) else (τ, t))) i q) i) (fun t τ => by split <;> rfl)]
      refine integral_nonpos_of_ae ?_
      filter_upwards [Lmem] with t ht
      have hb : ∀ᵐ τ ∂L, u ν (Function.update (QQ (if i = 0 then (t, τ) else (τ, t))) i q) i
          ≤ gA q.2 τ + gA (1 - q.1) (1 - τ) := by
        have n2 : ∀ᵐ τ ∂L, τ ∈ Icc (0:ℝ) 1 → qa τ ≠ q.2 := by
          by_cases h : ∃ d ∈ Icc (0:ℝ) 1, qa d = q.2
          · obtain ⟨d, hd, e⟩ := h
            filter_upwards [Lne d] with τ h1 h2
            rw [← e]; exact inj _ h2 _ hd h1
          · exact ae_of_all _ fun τ h1 e => h ⟨τ, h1, e⟩
        have n1 : ∀ᵐ τ ∂L, τ ∈ Icc (0:ℝ) 1 → qb τ ≠ q.1 := by
          by_cases h : ∃ d ∈ Icc (0:ℝ) 1, qb d = q.1
          · obtain ⟨d, hd, e⟩ := h
            filter_upwards [Lne d] with τ h1 h2
            rw [← e]
            intro e'
            have : qa (1 - τ) = qa (1 - d) := by simp only [hqb] at e'; linarith
            exact inj _ (refl _ h2) _ (refl _ hd) (fun h => h1 (by linarith)) this
          · exact ae_of_all _ fun τ h1 e => h ⟨τ, h1, e⟩
        filter_upwards [Lmem, n1, n2] with τ hτ h1 h2
        obtain ⟨j, hj⟩ := two i
        refine devb q hq τ hτ (h2 hτ) (h1 hτ) _ i j hj.symm (by simp) ?_
        rw [Function.update_of_ne hj]
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | rfl
      have hbi : Integrable (fun τ => gA q.2 τ + gA (1 - q.1) (1 - τ)) L :=
        (toL _ (gA_int _)).add (toL _ (gA_int' _))
      have hle : ∫ τ, u ν (Function.update (QQ (if i = 0 then (t, τ) else (τ, t))) i q) i ∂L ≤ 0 := by
        by_cases hu : Integrable (fun τ => u ν (Function.update
            (QQ (if i = 0 then (t, τ) else (τ, t))) i q) i) L
        · refine le_trans (integral_mono_ae hu hbi hb) ?_
          rw [Lint, intervalIntegral.integral_add (gA_int _) (gA_int' _), flip (gA (1 - q.1))]
          linarith [ask_nonpos q.2, ask_nonpos (1 - q.1)]
        · rw [integral_undef hu]
      simpa using hle
    have heqm : ∫ p, u ν (QQ p) i ∂(L.prod L) = 0 := by
      rw [key _ int2 (fun t τ => u ν (QQ (if i = 0 then (t, τ) else (τ, t))) i)
        (fun t τ => by split <;> rfl)]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lmem] with t ht
      have hb : ∀ᵐ τ ∂L, u ν (QQ (if i = 0 then (t, τ) else (τ, t))) i
          = gA (qa t) τ + gA (qa (1 - t)) (1 - τ) := by
        filter_upwards [Lmem, Lne t] with τ hτ hne
        obtain ⟨j, hj⟩ := two i
        refine pair t ht τ hτ hne.symm _ i j hj.symm ?_ ?_
        · fin_cases i <;> rfl
        · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | rfl
      rw [Pi.zero_apply, integral_congr_ae hb, Lint,
        intervalIntegral.integral_add (gA_int _) (gA_int' _), flip (gA (qa (1 - t))),
        on_curve t ht, on_curve _ (refl t ht), add_zero]
    linarith
  /- the best quotes of the equilibrium -/
  have best : ∀ t ∈ Icc (0:ℝ) 1, ∀ τ ∈ Icc (0:ℝ) 1,
      X (QQ (t, τ)) = qa (min t τ) ∧ Y (QQ (t, τ)) = qb (max t τ) := by
    intro t ht τ hτ
    have hmin : min t τ ∈ Icc (0:ℝ) 1 := ⟨le_min ht.1 hτ.1, le_trans (min_le_left _ _) ht.2⟩
    have hmax : max t τ ∈ Icc (0:ℝ) 1 := ⟨le_trans ht.1 (le_max_left _ _), max_le ht.2 hτ.2⟩
    have mb : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y → qb x ≤ qb y := fun x hx y hy h => by
      have := qa_mono.monotoneOn (refl y hy) (refl x hx) (by linarith : 1 - y ≤ 1 - x)
      simp only [hqb]; linarith
    constructor
    · apply le_antisymm
      · rcases le_total t τ with h | h
        · rw [min_eq_left h]; exact X_le (QQ (t, τ)) 0
        · rw [min_eq_right h]; exact X_le (QQ (t, τ)) 1
      · refine le_X fun l => ?_
        fin_cases l
        · exact qa_mono.monotoneOn hmin ht (min_le_left _ _)
        · exact qa_mono.monotoneOn hmin hτ (min_le_right _ _)
    · apply le_antisymm
      · refine Y_le fun l => ?_
        fin_cases l
        · exact mb _ ht _ hmax (le_max_left _ _)
        · exact mb _ hτ _ hmax (le_max_right _ _)
      · rcases le_total t τ with h | h
        · rw [max_eq_right h]; exact le_Y (QQ (t, τ)) 1
        · rw [max_eq_left h]; exact le_Y (QQ (t, τ)) 0
  have aeLL : ∀ P : ℝ × ℝ → Prop, (∀ t ∈ Icc (0:ℝ) 1, ∀ τ ∈ Icc (0:ℝ) 1, ∀ d : ℝ,
      t ≠ d → τ ≠ d → τ ≠ 1 - t → P (t, τ)) → ∀ d : ℝ, ∀ᵐ p ∂(L.prod L), P p := by
    intro P hP d
    have h1 := Measure.quasiMeasurePreserving_fst.ae (μa := L.prod L) (μb := L) (Lmem.and (Lne d))
    have h2 := Measure.quasiMeasurePreserving_snd.ae (μa := L.prod L) (μb := L) (Lmem.and (Lne d))
    have h3 : ∀ᵐ p ∂(L.prod L), p.2 ≠ 1 - p.1 := by
      have hm : MeasurableSet {p : ℝ × ℝ | p.2 ≠ 1 - p.1} :=
        (measurableSet_eq_fun measurable_snd (measurable_fst.const_sub 1)).compl
      rw [Measure.ae_prod_iff_ae_ae hm]
      exact ae_of_all _ fun t => Lne (1 - t)
    filter_upwards [h1, h2, h3] with p a1 a2 a3
    exact hP _ a1.1 _ a2.1 d a1.2 a2.2 a3
  have noatom : ∀ x, ∀ᵐ s ∂(Measure.pi fun _ : Fin 2 => σ0), X s ≠ x := by
    intro x
    have hm : MeasurableSet {s : Fin 2 → ℝ × ℝ | X s ≠ x} :=
      (measurableSet_eq_fun meas_X measurable_const).compl
    rw [hpi, ae_map_iff QQm.aemeasurable hm]
    have : ∃ d, ∀ z ∈ Icc (0:ℝ) 1, z ≠ d → qa z ≠ x := by
      by_cases h : ∃ d ∈ Icc (0:ℝ) 1, qa d = x
      · obtain ⟨d, hd, e⟩ := h
        exact ⟨d, fun z hz hne => e ▸ inj z hz d hd hne⟩
      · exact ⟨0, fun z hz _ e => h ⟨z, hz, e⟩⟩
    obtain ⟨d, hd⟩ := this
    have h1 := Measure.quasiMeasurePreserving_fst.ae (μa := L.prod L) (μb := L) (Lmem.and (Lne d))
    have h2 := Measure.quasiMeasurePreserving_snd.ae (μa := L.prod L) (μb := L) (Lmem.and (Lne d))
    filter_upwards [h1, h2] with p a1 a2
    rw [(best _ a1.1 _ a2.1).1]
    rcases le_total p.1 p.2 with h | h
    · rw [min_eq_left h]; exact hd _ a1.1 a1.2
    · rw [min_eq_right h]; exact hd _ a2.1 a2.2
  have notnash : ∀ᵐ s ∂(Measure.pi fun _ : Fin 2 => σ0),
      ¬ (A ν (X s) (Y s) = 0 ∧ B ν (X s) (Y s) = 0) := by
    have bm : Continuous fun p : ℝ × ℝ => B ν p.1 p.2 := (cont_AB hV).2
    have hm : MeasurableSet {s : Fin 2 → ℝ × ℝ | ¬ (A ν (X s) (Y s) = 0 ∧ B ν (X s) (Y s) = 0)} :=
      ((measurableSet_eq_fun (acont.measurable.comp (meas_X.prodMk meas_Y)) measurable_const).inter
        (measurableSet_eq_fun (bm.measurable.comp (meas_X.prodMk meas_Y)) measurable_const)).compl
    rw [hpi, ae_map_iff QQm.aemeasurable hm]
    have h1 := Measure.quasiMeasurePreserving_fst.ae (μa := L.prod L) (μb := L) Lmem
    have h2 := Measure.quasiMeasurePreserving_snd.ae (μa := L.prod L) (μb := L) Lmem
    have h3 := aeLL (fun p => p.2 ≠ 1 - p.1) (fun _ _ _ _ _ _ _ h => h) 0
    filter_upwards [h1, h2, h3] with p a1 a2 a3
    rintro ⟨hA, hB⟩
    rw [(best _ a1 _ a2).1, (best _ a1 _ a2).2] at hA hB
    set t1 := min p.1 p.2 with ht1
    set t2 := max p.1 p.2 with ht2
    have m1 : t1 ∈ Icc (0:ℝ) 1 := ⟨le_min a1.1 a2.1, le_trans (min_le_left _ _) a1.2⟩
    have m2 : t2 ∈ Icc (0:ℝ) 1 := ⟨le_trans a1.1 (le_max_left _ _), max_le a1.2 a2.2⟩
    have b1 := abs_le.1 (fb t1 m1)
    have b2 := abs_le.1 (fb _ (refl t2 m2))
    set X' := s0 + c * f t1 with hX'
    set Y' := -(s0 + c * f (1 - t2)) with hY'
    set n := (X' + Y')/2 with hn
    have eX : qa t1 = 1/2 + X' := rfl
    have eY : qb t2 = 1/2 + Y' := by simp only [hqb, hqa, hY']; ring
    have nb : -(1/500) ≤ n ∧ n ≤ 1/500 := by
      constructor <;> rw [hn, hX', hY'] <;> linarith [b1.1, b1.2, b2.1, b2.2]
    have W1 := win X' Y' (by rw [← hn]; linarith [nb.1]) (by rw [← hn]; linarith [nb.2])
    have e2 : (-Y' + -X')/2 = -n := by rw [hn]; ring
    have W2 := win (-Y') (-X') (by rw [e2]; linarith [nb.2]) (by rw [e2]; linarith [nb.1])
    rw [← hn] at W1
    rw [e2] at W2
    rw [eX, eY] at hA hB
    rw [flipB] at hB
    have c1 : 1 - (1/2 + Y') = 1/2 + -Y' := by ring
    have c2 : 1 - (1/2 + X') = 1/2 + -X' := by ring
    rw [c1, c2, W2] at hB
    rw [W1] at hA
    have hY2 : -Y' = X' - 2 * n := by rw [hn]; ring
    rw [hY2] at hB
    have prod : n * (1 - 20/3 * (X' - n)) = 0 := by linear_combination hA - hB
    have hX1 : 195/1000 ≤ X' := by rw [hX']; linarith [b1.1, hsb.1]
    have n0 : n = 0 := by
      rcases mul_eq_zero.1 prod with h | h
      · exact h
      · linarith [nb.2]
    have : f t1 = f (1 - t2) := by
      have : c * (f t1 - f (1 - t2)) = 0 := by
        have e : c * (f t1 - f (1 - t2)) = 2 * n := by rw [hn, hX', hY']; ring
        rw [e, n0, mul_zero]
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hc0.ne'
      · linarith
    have := fmono.injOn m1 (refl t2 m2) this
    have hsum : t1 + t2 = p.1 + p.2 := min_add_max _ _
    exact a3 (by linarith)
  refine ⟨s0, hsb.1, hsb.2, fun _ => σ0, msne, noatom, ?_⟩
  filter_upwards [notnash] with s hs m hm
  rintro ⟨hx, hy⟩
  obtain ⟨g0, g1, hfix⟩ := hm
  have mid : (X s + Y s)/2 = m := by rw [hx, hy]; exact hfix
  exact hs ⟨by rw [A_eq hV mid g1, ← hx, sub_self, mul_zero],
    by rw [B_eq hV mid g0, ← hy, sub_self, mul_zero]⟩

/-! #### The two values -/

lemma nu3_range {s : ℝ} (h1 : 197/1000 ≤ s) (h2 : s ≤ 203/1000) :
    5/2 * (s - 27/1000) ∈ Icc (2/5 : ℝ) (9/20) := by
  constructor <;> linarith

/-- Without the assumption of a single fixed point there are other equilibria: a value with a
density and a mixed equilibrium of two makers whose best ask has no atom, and whose best quotes are
almost surely not the zero-profit quotes of any midpoint fixed point. -/
theorem other_equilibrium : ∃ ν : Measure ℝ, Value ν ∧ ν ≪ volume ∧
    ∃ σ : Fin 2 → Measure (ℝ × ℝ), IsMSNE ν σ ∧ (∀ x, ∀ᵐ s ∂(Measure.pi σ), X s ≠ x) ∧
      ∀ᵐ s ∂(Measure.pi σ), ∀ m, Fixed ν m → ¬ (X s = a ν m ∧ Y s = b ν m) := by
  have h := equilibrium_of (fun s => nu3 (5/2 * (s - 27/1000)))
    (fun s h1 h2 => nu3_value (nu3_range h1 h2))
    (fun s h1 h2 => nu3_mu (nu3_range h1 h2))
    (fun s h1 h2 x y => nu3_B (nu3_range h1 h2))
    (fun s h1 h2 X Y h3 h4 => nu3_A_window (nu3_range h1 h2) h3 h4)
    (fun s h1 h2 Z Xs Y _ h3 h4 h5 => by
      have hk := nu3_range h1 h2
      rw [nu3_A_below hk h3 (by linarith), nu3_A_below hk (by linarith) h5.le]
      linarith)
  obtain ⟨s, h1, h2, σ, h3⟩ := h
  exact ⟨_, nu3_value (nu3_range h1 h2), nu3_ac _, σ, h3⟩

/-- the same value with density `1/50` added on both sides of the window, and the two clusters
moved so that the profits near the middle do not change -/
def nu4 (k : ℝ) : Measure ℝ :=
  ENNReal.ofReal (10/3) • volume.restrict (Icc (41/100) (59/100))
  + ENNReal.ofReal (1/50) • volume.restrict (Icc 0 (41/100))
  + ENNReal.ofReal (1/50) • volume.restrict (Icc (59/100) 1)
  + ENNReal.ofReal (959/200) • volume.restrict (Icc (1/2 - k - 1/50) (1/2 - k + 1/50))
  + ENNReal.ofReal (959/200) • volume.restrict (Icc (1/2 + k - 1/50) (1/2 + k + 1/50))

lemma int_nu4 {k : ℝ} (hk : k ∈ Icc (2/5 : ℝ) (9/20)) {F : ℝ → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ v ∈ Icc (0:ℝ) 1, |F v| ≤ C) :
    ∫ v, F v ∂(nu4 k) = 10/3 * (∫ v in (41/100:ℝ)..(59/100), F v)
      + 1/50 * (∫ v in (0:ℝ)..(41/100), F v)
      + 1/50 * (∫ v in (59/100:ℝ)..1, F v)
      + 959/200 * (∫ v in (1/2 - k - 1/50)..(1/2 - k + 1/50), F v)
      + 959/200 * (∫ v in (1/2 + k - 1/50)..(1/2 + k + 1/50), F v) := by
  obtain ⟨k1, k2⟩ := hk
  have h1 := int_piece hF hC (p := 41/100) (q := 59/100) (w := 10/3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := int_piece hF hC (p := 0) (q := 41/100) (w := 1/50) le_rfl (by norm_num)
    (by norm_num) (by norm_num)
  have h3 := int_piece hF hC (p := 59/100) (q := 1) (w := 1/50) (by norm_num) (by norm_num)
    le_rfl (by norm_num)
  have h4 := int_piece hF hC (p := 1/2 - k - 1/50) (q := 1/2 - k + 1/50) (w := 959/200)
    (by linarith) (by linarith) (by linarith) (by norm_num)
  have h5 := int_piece hF hC (p := 1/2 + k - 1/50) (q := 1/2 + k + 1/50) (w := 959/200)
    (by linarith) (by linarith) (by linarith) (by norm_num)
  unfold nu4
  rw [integral_add_measure (((h1.1.add_measure h2.1).add_measure h3.1).add_measure h4.1) h5.1,
    integral_add_measure ((h1.1.add_measure h2.1).add_measure h3.1) h4.1,
    integral_add_measure (h1.1.add_measure h2.1) h3.1, integral_add_measure h1.1 h2.1,
    h1.2, h2.2, h3.2, h4.2, h5.2]

lemma nu4_value {k : ℝ} (hk : k ∈ Icc (2/5 : ℝ) (9/20)) : Value (nu4 k) := by
  obtain ⟨k1, k2⟩ := id hk
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · simp only [nu4, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    have e1 : (10/3 : ℝ) * (59/100 - 41/100) = 3/5 := by norm_num
    have e2 : (1/50 : ℝ) * (41/100 - 0) = 41/5000 := by norm_num
    have e3 : (1/50 : ℝ) * (1 - 59/100) = 41/5000 := by norm_num
    have e4 : (959/200 : ℝ) * (1/2 - k + 1/50 - (1/2 - k - 1/50)) = 959/5000 := by ring
    have e5 : (959/200 : ℝ) * (1/2 + k + 1/50 - (1/2 + k - 1/50)) = 959/5000 := by ring
    rw [e1, e2, e3, e4, e5, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  · exact ⟨fun x => by simp [nu4, measure_singleton]⟩
  · unfold nu4
    have key : ∀ (p q : ℝ), 0 ≤ p → q ≤ 1 → ∀ c : ENNReal,
        ∀ᵐ v ∂(c • volume.restrict (Icc p q)), v ∈ Icc (0:ℝ) 1 := fun p q hp hq c => by
      refine Measure.ae_smul_measure ?_ c
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      exact ⟨le_trans hp hv.1, le_trans hv.2 hq⟩
    simp only [ae_add_measure_iff]
    exact ⟨⟨⟨⟨key _ _ (by norm_num) (by norm_num) _, key _ _ le_rfl (by norm_num) _⟩,
      key _ _ (by norm_num) le_rfl _⟩, key _ _ (by linarith) (by linarith) _⟩,
      key _ _ (by linarith) (by linarith) _⟩

lemma nu4_ac (k : ℝ) : nu4 k ≪ volume := by
  have h : ∀ (s : Set ℝ) (c : ENNReal), c • volume.restrict s ≪ volume := fun s c =>
    Measure.smul_absolutelyContinuous.trans Measure.absolutelyContinuous_restrict
  exact ((((h _ _).add_left (h _ _)).add_left (h _ _)).add_left (h _ _)).add_left (h _ _)

/-- the density is at least `1/50` on all of `[0,1]` -/
lemma nu4_full (k : ℝ) : ENNReal.ofReal (1/50) • volume.restrict (Icc (0:ℝ) 1) ≤ nu4 k := by
  refine Measure.le_iff.2 fun S hS => ?_
  simp only [nu4, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have cover : volume.restrict (Icc (0:ℝ) 1) S
      ≤ volume.restrict (Icc (41/100 : ℝ) (59/100)) S + volume.restrict (Icc (0:ℝ) (41/100)) S
        + volume.restrict (Icc (59/100 : ℝ) 1) S := by
    have e : Icc (0:ℝ) 1 = Icc 0 (41/100) ∪ Icc (41/100) (59/100) ∪ Icc (59/100) 1 := by
      rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
        Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    rw [e]
    refine le_trans (Measure.restrict_union_le _ _ S) ?_
    rw [Measure.add_apply]
    refine add_le_add (le_trans (Measure.restrict_union_le _ _ S) ?_) le_rfl
    rw [Measure.add_apply, add_comm]
  refine le_trans (mul_le_mul_right cover _) ?_
  rw [mul_add, mul_add]
  refine le_trans ?_ le_self_add
  refine le_trans ?_ le_self_add
  refine add_le_add (add_le_add (mul_le_mul_left ?_ _) le_rfl) le_rfl
  exact ENNReal.ofReal_le_ofReal (by norm_num)

lemma nu4_mu {k : ℝ} (hk : k ∈ Icc (2/5 : ℝ) (9/20)) : mu (nu4 k) = 1/2 := by
  unfold mu
  rw [int_nu4 hk (F := fun v => v) measurable_id (C := 1) (fun v hv => by
    rw [abs_of_nonneg hv.1]; exact hv.2)]
  simp only [integral_id]; ring

lemma nu4_flip {k : ℝ} (hk : k ∈ Icc (2/5 : ℝ) (9/20)) {F : ℝ → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ v ∈ Icc (0:ℝ) 1, |F v| ≤ C) :
    ∫ v, F v ∂(nu4 k) = ∫ v, F (1 - v) ∂(nu4 k) := by
  have hC' : ∀ v ∈ Icc (0:ℝ) 1, |F (1 - v)| ≤ C := fun v hv =>
    hC _ ⟨by linarith [hv.2], by linarith [hv.1]⟩
  rw [int_nu4 hk hF hC, int_nu4 hk (F := fun v => F (1 - v)) (by fun_prop) hC']
  simp only [intervalIntegral.integral_comp_sub_left]
  have e1 : (1:ℝ) - 59/100 = 41/100 := by norm_num
  have e2 : (1:ℝ) - 41/100 = 59/100 := by norm_num
  have e3 : 1 - (1/2 - k + 1/50) = 1/2 + k - 1/50 := by ring
  have e4 : 1 - (1/2 - k - 1/50) = 1/2 + k + 1/50 := by ring
  have e5 : 1 - (1/2 + k + 1/50) = 1/2 - k - 1/50 := by ring
  have e6 : 1 - (1/2 + k - 1/50) = 1/2 - k + 1/50 := by ring
  have e7 : (1:ℝ) - 1 = 0 := by norm_num
  have e8 : (1:ℝ) - 0 = 1 := by norm_num
  rw [e1, e2, e3, e4, e5, e6, e7, e8]; ring

lemma nu4_B {k : ℝ} (hk : k ∈ Icc (2/5 : ℝ) (9/20)) {x y : ℝ} :
    B (nu4 k) x y = A (nu4 k) (1 - y) (1 - x) := by
  unfold B A
  rw [nu4_flip hk (F := fun v => if v < (x+y)/2 then v - y else 0)
    (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (measurable_id.sub_const y) measurable_const) (C := 1 + |y|) (fun v hv => by
      split
      · have := abs_sub v y
        rw [abs_of_nonneg hv.1] at this
        linarith [hv.2]
      · rw [abs_zero]; positivity)]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  have h : (1 - v < (x+y)/2) ↔ ((1 - y + (1 - x))/2 < v) := by
    constructor <;> intro h <;> linarith
  have e : 1 - v - y = 1 - y - v := by ring
  simp only [h, e]

/-- the ask-side profit, split into the pieces that the midpoint can cut -/
lemma nu4_A_split {k : ℝ} (hk : k ∈ Icc (2/5 : ℝ) (9/20)) {x y : ℝ}
    (h1 : 3/10 ≤ (x+y)/2) (h2 : (x+y)/2 ≤ 7/10) :
    A (nu4 k) x y = 10/3 * (∫ v in (41/100:ℝ)..(59/100), (if (x+y)/2 < v then x - v else 0))
      + 1/50 * (∫ v in (0:ℝ)..(41/100), (if (x+y)/2 < v then x - v else 0))
      + 1/50 * (∫ v in (59/100:ℝ)..1, (if (x+y)/2 < v then x - v else 0))
      + 959/5000 * (x - 1/2 - k) := by
  obtain ⟨k1, k2⟩ := id hk
  set m := (x+y)/2 with hm
  unfold A
  rw [← hm, int_nu4 hk (F := fun v => if m < v then x - v else 0)
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (measurable_id.const_sub x) measurable_const) (C := |x| + 1) (fun v hv => by
      split
      · have := abs_sub x v
        rw [abs_of_nonneg hv.1] at this
        linarith [hv.2]
      · rw [abs_zero]; positivity)]
  have low : ∫ v in (1/2 - k - 1/50)..(1/2 - k + 1/50), (if m < v then x - v else 0) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun v hv => ?_),
      intervalIntegral.integral_zero]
    rw [uIcc_of_le (by linarith)] at hv
    exact if_neg (not_lt.2 (by linarith [hv.2]))
  have high : ∫ v in (1/2 + k - 1/50)..(1/2 + k + 1/50), (if m < v then x - v else 0)
      = (x - 1/2 - k)/25 := by
    rw [intervalIntegral.integral_congr (g := fun v => x - v) (fun v hv => ?_),
      intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    · ring
    rw [uIcc_of_le (by linarith)] at hv
    exact if_pos (by linarith [hv.1])
  rw [low, high]; ring

lemma int_all_above {p q m x : ℝ} (h1 : m ≤ p) (h2 : p ≤ q) :
    ∫ v in p..q, (if m < v then x - v else 0) = x * (q - p) - (q^2 - p^2)/2 := by
  have w : ∫ v in p..q, (if m < v then x - v else 0) = ∫ v in p..q, (x - v) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun v hv => ?_)
    rw [uIoc_of_le h2] at hv
    exact if_pos (lt_of_le_of_lt h1 hv.1)
  rw [w, intervalIntegral.integral_sub intervalIntegrable_const
    intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id,
    smul_eq_mul]
  ring

lemma int_none_above {p q m x : ℝ} (h1 : q ≤ m) (h2 : p ≤ q) :
    ∫ v in p..q, (if m < v then x - v else 0) = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun v hv => ?_),
    intervalIntegral.integral_zero]
  rw [uIcc_of_le h2] at hv
  exact if_neg (not_lt.2 (le_trans hv.2 h1))

/-- the position of the clusters that gives half-spread `s` -/
def k4 (s : ℝ) : ℝ := 5000/959 * (s/2 - 15919/1000000)

lemma nu4_range {s : ℝ} (h1 : 197/1000 ≤ s) (h2 : s ≤ 203/1000) :
    k4 s ∈ Icc (2/5 : ℝ) (9/20) := by
  unfold k4; constructor <;> linarith

lemma nu4_A_window {s X Y : ℝ} (hk : k4 s ∈ Icc (2/5 : ℝ) (9/20))
    (h1 : -(9/100) ≤ (X+Y)/2) (h2 : (X+Y)/2 ≤ 9/100) :
    A (nu4 (k4 s)) (1/2 + X) (1/2 + Y)
      = X * (1/2 - 10/3 * ((X+Y)/2)) - s/2 + 10/3 * ((X+Y)/2)^2 / 2 := by
  have e : (1/2 + X + (1/2 + Y))/2 = 1/2 + (X+Y)/2 := by ring
  rw [nu4_A_split hk (by rw [e]; linarith) (by rw [e]; linarith), e,
    int_above (by linarith) (by linarith), int_none_above (by linarith) (by norm_num),
    int_all_above (by linarith) (by norm_num)]
  unfold k4; ring

lemma nu4_A_low {s Z Xs Y : ℝ} (hk : k4 s ∈ Icc (2/5 : ℝ) (9/20)) (hY : -(1/2) ≤ Y)
    (h1 : -(1/5) ≤ (Z+Y)/2) (h2 : Z ≤ Xs) (h3 : (Xs+Y)/2 = -(9/100)) :
    A (nu4 (k4 s)) (1/2 + Z) (1/2 + Y) ≤ A (nu4 (k4 s)) (1/2 + Xs) (1/2 + Y) := by
  have e : ∀ W : ℝ, (1/2 + W + (1/2 + Y))/2 = 1/2 + (W+Y)/2 := fun W => by ring
  set n := (Z+Y)/2 with hn
  have hZ : Z = 2 * n - Y := by rw [hn]; ring
  have hXs : Xs = -(18/100) - Y := by linarith
  have hn9 : n ≤ -(9/100) := by rw [hn]; linarith
  rw [nu4_A_split hk (by rw [e, ← hn]; linarith) (by rw [e, ← hn]; linarith),
    nu4_A_split hk (by rw [e, h3]; norm_num) (by rw [e, h3]; norm_num), e, e, ← hn, h3,
    int_all_above (m := 1/2 + n) (p := 41/100) (q := 59/100) (by linarith) (by norm_num),
    int_above (m := 1/2 + n) (p := 0) (q := 41/100) (by linarith) (by linarith),
    int_all_above (m := 1/2 + n) (p := 59/100) (q := 1) (by linarith) (by norm_num),
    int_above (m := 1/2 + -(9/100)) (p := 41/100) (q := 59/100) (by norm_num) (by norm_num),
    int_none_above (m := 1/2 + -(9/100)) (p := 0) (q := 41/100) (by norm_num) (by norm_num),
    int_all_above (m := 1/2 + -(9/100)) (p := 59/100) (q := 1) (by norm_num) (by norm_num)]
  have pos : 0 ≤ (-(9/100) - n) * (8/5 - 1/50 * (1/2 + Z - (41/100 + (1/2 + n))/2)) :=
    mul_nonneg (by linarith) (by rw [hZ]; linarith)
  rw [hXs, hZ]; rw [hZ] at pos
  linear_combination pos

/-- The same as `other_equilibrium`, for a value whose density is positive on all of `[0,1]`, so
that its support is the whole interval. -/
theorem other_equilibrium_full_support : ∃ ν : Measure ℝ, Value ν ∧ ν ≪ volume ∧
    ENNReal.ofReal (1/50) • volume.restrict (Icc (0:ℝ) 1) ≤ ν ∧
    ∃ σ : Fin 2 → Measure (ℝ × ℝ), IsMSNE ν σ ∧ (∀ x, ∀ᵐ s ∂(Measure.pi σ), X s ≠ x) ∧
      ∀ᵐ s ∂(Measure.pi σ), ∀ m, Fixed ν m → ¬ (X s = a ν m ∧ Y s = b ν m) := by
  have h := equilibrium_of (fun s => nu4 (k4 s))
    (fun s h1 h2 => nu4_value (nu4_range h1 h2))
    (fun s h1 h2 => nu4_mu (nu4_range h1 h2))
    (fun s h1 h2 x y => nu4_B (nu4_range h1 h2))
    (fun s h1 h2 X Y h3 h4 => nu4_A_window (nu4_range h1 h2) h3 h4)
    (fun s h1 h2 Z Xs Y h3 h4 h5 h6 => nu4_A_low (nu4_range h1 h2) h3 h4 h5 h6)
  obtain ⟨s, h1, h2, σ, h3⟩ := h
  exact ⟨_, nu4_value (nu4_range h1 h2), nu4_ac _, nu4_full _, σ, h3⟩

end OF

#print axioms OF.lower
#print axioms OF.upper
#print axioms OF.all_equilibria_trivial
#print axioms OF.all_msne_trivial
#print axioms OF.unif_equilibrium
#print axioms OF.unif_fixed
#print axioms OF.other_equilibrium
#print axioms OF.other_equilibrium_full_support
