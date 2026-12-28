import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic

/-!
# Limit indifference on any observation network (Mossel, Sly, Tamuz, Section 5)

The first part of this file is the earlier file on networks with a hub, unchanged. The new parts,
after it, drop the hub. Theorems to read:

* `lemma_sum_llr_zero`: the lemma for finitely many agents with independent signals.
* `no_limit_indifference_of_common_event`: any finite network, pure strategies.
* `theorem_E3`: Theorem E.3 of the article, proved (with `limit_optimal`, its Theorem 5.2, and
  `both_of_half`, the step whose printed proof needs a repair).
* `conjecture_of_equilibrium`, `common_limit_action_of_equilibrium`: the article's conjecture in
  equilibrium, with the conclusion of its Theorem 5.1 as the only theorem of the article assumed.
* `conjecture_mixed_of_equilibrium`, `conjecture_countable_of_equilibrium`: the same with private
  randomness and on countably infinite networks.
* `conjecture_given_agreement`, `common_limit_action`: the same step with the conclusions of
  Theorems 5.1 and E.3 as hypotheses; used by the statements above.
* `no_limit_indifference_mixed`, `conjecture_mixed_given_agreement`: finite networks, private
  randomness.
* `lemma_countable`, `no_limit_indifference_countable`, `conjecture_countable_given_agreement`:
  countably infinite networks.
The signal of an agent is the log odds of the own private belief. The countably infinite case is
not claimed as new (Mossel, Mueller-Frank, Sly, Tamuz 2020, Proposition 2).

* `ring3_instance`: a network where nobody observes everybody.

Equilibrium is Nash equilibrium for the discounted probability of choosing the true state, with
discount factor strictly between 0 and 1 (`IsPureEquilibrium`, `IsNash`). That an equilibrium
exists is not proved here; `ownSignal_isPureEquilibrium` gives one where nobody observes others.
-/

/-!
# End-to-End Lean 4.36 Proof of the hub theorem

**Theorem (`hub_no_limit_indifference`).**
For every finite network `G : Network n` (`n ≥ 1`) with a hub agent `k : Fin n` observing everybody
(`G.nbrs k = Finset.univ`), every Borel-measurable pure strategy profile `q : Strat G`, every
non-atomic signal law `ν₀ : Measure ℝ` with `∫⁻ x, ENNReal.ofReal (exp x) ∂ν₀ = 1` (inducing the
game law `P = (1/2) δ_false ⊗ ν₀^n + (1/2) δ_true ⊗ (ν₀^n).withDensity (exp ∘ ∑)`), and every
event `E` determined by the full action history `H`:

> If on `E` almost surely every agent `j : Fin n` has `P[S = true | F_∞^j] = 1/2`, then `P E = 0`.

NO equilibrium assumption is needed (combining with MST 2015 Theorems 5.1, 5.2, and E.3 yields
`P[B_∞^i = {0, 1}] = 0` for every equilibrium of any finite strongly connected network with a hub).
Networks without a hub and countably infinite networks are treated in the later parts of this file.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace MSTHubTheorem

/-- A finite directed graph on `Fin n` with self-loops (`i ∈ nbrs i`). -/
structure Network (n : ℕ) where
  nbrs : Fin n → Finset (Fin n)
  self_loop : ∀ i : Fin n, i ∈ nbrs i

/-- Agent `j`'s neighbor history up to time `t` (automatically `Fintype` and `DiscreteMeasurableSpace`). -/
abbrev NbrHist {n : ℕ} (G : Network n) (j : Fin n) (t : ℕ) :=
  Fin t → {m : Fin n // m ∈ G.nbrs j} → Bool

/-- A pure strategy profile on `G : Network n` (MST 2015 §4.3). -/
def Strat {n : ℕ} (G : Network n) : Type :=
  ∀ (i : Fin n) (t : ℕ), ℝ → NbrHist G i t → Bool

/-- Strong-recursion action of agent `i` at time `t` under private LLRs `L`. -/
def action {n : ℕ} (G : Network n) (q : Strat G) (L : Fin n → ℝ) : ℕ → Fin n → Bool
  | t, i => q i t (L i) (fun s m => action G q L s.val m.val)
termination_by t _ => t
decreasing_by exact s.isLt

/-- Decoupled action where agent `j`'s actions are replaced by a deterministic sequence `hj`. -/
def actionFix {n : ℕ} (G : Network n) (q : Strat G) (j : Fin n) (hj : ℕ → Bool)
    (L : Fin n → ℝ) : ℕ → Fin n → Bool
  | t, i =>
    if i = j then hj t
    else q i t (L i) (fun s m => actionFix G q j hj L s.val m.val)
termination_by t _ => t
decreasing_by exact s.isLt

/-- `actionFix` does not depend on `L j`. -/
lemma actionFix_indep {n : ℕ} (G : Network n) (q : Strat G) (j : Fin n) (hj : ℕ → Bool)
    (L₁ L₂ : Fin n → ℝ) (hother : ∀ i : Fin n, i ≠ j → L₁ i = L₂ i) :
    ∀ t i, actionFix G q j hj L₁ t i = actionFix G q j hj L₂ t i := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro i
    rw [actionFix, actionFix]
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ite_false]
      rw [hother i hij]
      congr 1
      funext s m
      exact ih s.val s.isLt m.val

/-- Full history of all agents' actions across all times. -/
def fullHist {n : ℕ} (G : Network n) (q : Strat G) (L : Fin n → ℝ) : ℕ → Fin n → Bool :=
  action G q L

/-- Measurability of `action` from Borel-measurability of each `q i t · h`. -/
lemma action_measurable {n : ℕ} (G : Network n) (q : Strat G)
    (hq : ∀ i t h, Measurable (fun x : ℝ => q i t x h)) :
    ∀ t i, Measurable (fun L : Fin n → ℝ => action G q L t i) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro i
    have hprev : Measurable (fun L : Fin n → ℝ =>
        (fun (s : Fin t) (m : {u : Fin n // u ∈ G.nbrs i}) => action G q L s.val m.val)) :=
      Measurable.of_eval (fun s => Measurable.of_eval (fun m => ih s.val s.isLt m.val))
    have hfn : (fun L : Fin n → ℝ => action G q L t i) =
        fun L => q i t (L i) (fun s m => action G q L s.val m.val) := by
      funext L; rw [action]
    rw [hfn]
    have hpair : Measurable (fun p : ℝ × NbrHist G i t => q i t p.1 p.2) := by
      intro s hs
      have : (fun p : ℝ × NbrHist G i t => q i t p.1 p.2) ⁻¹' s =
          ⋃ h : NbrHist G i t, ((fun x : ℝ => q i t x h) ⁻¹' s) ×ˢ {h} := by
        ext ⟨x, h'⟩; simp
      rw [this]
      exact MeasurableSet.iUnion (fun h => (hq i t h hs).prod (measurableSet_singleton h))
    exact hpair.comp ((measurable_pi_apply i).prodMk hprev)

/-- Measurability of `actionFix` from Borel-measurability of each `q i t · h`. -/
lemma actionFix_measurable {n : ℕ} (G : Network n) (q : Strat G)
    (hq : ∀ i t h, Measurable (fun x : ℝ => q i t x h))
    (j : Fin n) (hj : ℕ → Bool) :
    ∀ t i, Measurable (fun L : Fin n → ℝ => actionFix G q j hj L t i) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro i
    have hfn : (fun L : Fin n → ℝ => actionFix G q j hj L t i) =
        if i = j then (fun _ => hj t)
        else (fun L => q i t (L i) (fun s m => actionFix G q j hj L s.val m.val)) := by
      funext L; rw [actionFix]; split_ifs <;> rfl
    rw [hfn]
    split_ifs with hij
    · exact measurable_const
    · have hprev : Measurable (fun L : Fin n → ℝ =>
          (fun (s : Fin t) (m : {u : Fin n // u ∈ G.nbrs i}) => actionFix G q j hj L s.val m.val)) :=
        Measurable.of_eval (fun s => Measurable.of_eval (fun m => ih s.val s.isLt m.val))
      have hpair : Measurable (fun p : ℝ × NbrHist G i t => q i t p.1 p.2) := by
        intro s hs
        have : (fun p : ℝ × NbrHist G i t => q i t p.1 p.2) ⁻¹' s =
            ⋃ h : NbrHist G i t, ((fun x : ℝ => q i t x h) ⁻¹' s) ×ˢ {h} := by
          ext ⟨x, h'⟩; simp
        rw [this]
        exact MeasurableSet.iUnion (fun h => (hq i t h hs).prod (measurableSet_singleton h))
      exact hpair.comp ((measurable_pi_apply i).prodMk hprev)

/-- Game outcome space: state `S : Bool` and vector of private LLRs `L : Fin n → ℝ`. -/
abbrev Ω (n : ℕ) := Bool × (Fin n → ℝ)

/-- State indicator `1_{S = true} : Ω n → ℝ`. -/
def indS {n : ℕ} (ω : Ω n) : ℝ := if ω.1 then 1 else 0

/-- Signal distribution under `S = false`: i.i.d. `ν₀`. -/
def sigLaw0 {n : ℕ} (ν₀ : Measure ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => ν₀)

/-- Signal distribution under `S = true`: `(ν₀^n).withDensity (exp ∘ ∑)`. -/
def sigLaw1 {n : ℕ} (ν₀ : Measure ℝ) : Measure (Fin n → ℝ) :=
  (sigLaw0 ν₀).withDensity (fun x => ENNReal.ofReal (Real.exp (∑ i : Fin n, x i)))

/-- Full game probability law with uniform prior `P[S = true] = P[S = false] = 1/2`. -/
def gameLaw {n : ℕ} (ν₀ : Measure ℝ) : Measure (Ω n) :=
  (1 / 2 : ENNReal) • (Measure.dirac false).prod (sigLaw0 ν₀) +
  (1 / 2 : ENNReal) • (Measure.dirac true).prod (sigLaw1 ν₀)

/-- Observe agent `j`'s neighbor history up to time `t`. -/
def obsNbr {n : ℕ} (G : Network n) (q : Strat G) (j : Fin n) (t : ℕ) (ω : Ω n) : NbrHist G j t :=
  fun s m => action G q ω.2 s.val m.val

/-- Extract agent `j`'s own action sequence from a neighbor history `h : NbrHist G j t`. -/
def selfSeq {n : ℕ} (G : Network n) (j : Fin n) (t : ℕ) (h : NbrHist G j t) (s : ℕ) : Bool :=
  if hs : s < t then h ⟨s, hs⟩ ⟨j, G.self_loop j⟩ else false

/-- Restrict a finite neighbor history `h : NbrHist G j t` to time `s < t`. -/
def prefixNbr {n : ℕ} (G : Network n) (j : Fin n) {t : ℕ} (h : NbrHist G j t) (s : Fin t) :
    NbrHist G j s.val :=
  fun r m => h ⟨r.val, lt_trans r.isLt s.isLt⟩ m

/-- **Exact pointwise factorization of a finite-time neighbor history event.** -/
lemma obsNbr_eq_iff_factor {n : ℕ} (G : Network n) (q : Strat G) (j : Fin n) (t : ℕ)
    (L : Fin n → ℝ) (h : NbrHist G j t) :
    (fun (s : Fin t) (m : {u : Fin n // u ∈ G.nbrs j}) => action G q L s.val m.val) = h ↔
      (∀ s : Fin t, q j s.val (L j) (prefixNbr G j h s) = h s ⟨j, G.self_loop j⟩) ∧
      (∀ (s : Fin t) (m : {u : Fin n // u ∈ G.nbrs j}),
        actionFix G q j (selfSeq G j t h) L s.val m.val = h s m) := by
  constructor
  · intro heq
    have hact_eq : ∀ (r : ℕ) (hr : r < t) (m : {u : Fin n // u ∈ G.nbrs j}),
        action G q L r m.val = h ⟨r, hr⟩ m := fun r hr m =>
      congr_fun (congr_fun heq ⟨r, hr⟩) m
    have hfix_eq : ∀ (r : ℕ) (hr : r < t) (m : Fin n),
        actionFix G q j (selfSeq G j t h) L r m = action G q L r m := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        intro hr m
        rw [actionFix, action]
        by_cases hmj : m = j
        · subst hmj
          simp only [ite_true, selfSeq, hr, dite_true]
          rw [← hact_eq r hr ⟨m, G.self_loop m⟩, action]
        · simp only [hmj, ite_false]
          congr 1
          funext s u
          exact ih s.val s.isLt (lt_trans s.isLt hr) u.val
    constructor
    · intro s
      have := hact_eq s.val s.isLt ⟨j, G.self_loop j⟩
      rw [action] at this
      have hpref : (fun (r : Fin s.val) (u : {u : Fin n // u ∈ G.nbrs j}) => action G q L r.val u.val) =
          prefixNbr G j h s := by
        funext r u
        exact hact_eq r.val (lt_trans r.isLt s.isLt) u
      rwa [hpref] at this
    · intro s m
      rw [hfix_eq s.val s.isLt m.val, hact_eq s.val s.isLt m]
  · rintro ⟨hself, hfix⟩
    have hagree : ∀ (r : ℕ) (hr : r < t) (m : Fin n),
        action G q L r m = actionFix G q j (selfSeq G j t h) L r m := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        intro hr m
        rw [action, actionFix]
        by_cases hmj : m = j
        · subst hmj
          simp only [ite_true, selfSeq, hr, dite_true]
          have hpref : (fun (s : Fin r) (u : {u : Fin n // u ∈ G.nbrs m}) => action G q L s.val u.val) =
              prefixNbr G m h ⟨r, hr⟩ := by
            funext s u
            rw [ih s.val s.isLt (lt_trans s.isLt hr) u.val]
            exact hfix ⟨s.val, lt_trans s.isLt hr⟩ u
          rw [hpref]
          exact hself ⟨r, hr⟩
        · simp only [hmj, ite_false]
          congr 1
          funext s u
          exact ih s.val s.isLt (lt_trans s.isLt hr) u.val
    funext s m
    rw [hagree s.val s.isLt m.val, hfix s m]

/-- Finite-time `σ`-algebra `F_t^j = σ(L_j, A_{[0,t)}^{N(j)})`. -/
@[instance_reducible]
def F_t {n : ℕ} (G : Network n) (q : Strat G) (j : Fin n) (t : ℕ) : MeasurableSpace (Ω n) :=
  MeasurableSpace.comap (fun ω : Ω n => (ω.2 j, obsNbr G q j t ω)) inferInstance

/-- Limit `σ`-algebra `F_∞^j = ⨆ t, F_t^j`. -/
@[instance_reducible]
def F_inf {n : ℕ} (G : Network n) (q : Strat G) (j : Fin n) : MeasurableSpace (Ω n) :=
  ⨆ t : ℕ, F_t G q j t

/-- Full-history `σ`-algebra `H_∞ = σ(fullHist)`. -/
@[instance_reducible]
def H_meas {n : ℕ} (G : Network n) (q : Strat G) : MeasurableSpace (Ω n) :=
  MeasurableSpace.comap (fun ω : Ω n => fullHist G q ω.2) inferInstance

/-- `F_t` as a genuine `MeasureTheory.Filtration`. -/
def F_filt {n : ℕ} (G : Network n) (q : Strat G)
    (hq : ∀ i t h, Measurable (fun x : ℝ => q i t x h)) (j : Fin n) :
    Filtration ℕ (inferInstance : MeasurableSpace (Ω n)) where
  seq := F_t G q j
  mono' t₁ t₂ hle := by
    intro s hs
    rcases hs with ⟨u, hu, rfl⟩
    let proj : (ℝ × NbrHist G j t₂) → (ℝ × NbrHist G j t₁) :=
      fun p => (p.1, fun s m => p.2 ⟨s.val, lt_of_lt_of_le s.isLt hle⟩ m)
    have hpm : Measurable proj := by
      refine measurable_fst.prodMk ?_
      exact Measurable.of_eval (fun s => Measurable.of_eval (fun m =>
        (measurable_pi_apply m).comp
          ((measurable_pi_apply (⟨s.val, lt_of_lt_of_le s.isLt hle⟩ : Fin t₂)).comp measurable_snd)))
    exact Exists.intro (proj ⁻¹' u) (And.intro (hpm hu) (by ext ω; rfl))
  le' t := by
    intro s hs
    rcases hs with ⟨u, hu, rfl⟩
    have hm : Measurable (fun ω : Ω n => (ω.2 j, obsNbr G q j t ω)) :=
      ((measurable_pi_apply j).comp measurable_snd).prodMk
        (Measurable.of_eval fun r => Measurable.of_eval fun m =>
          (action_measurable G q hq r.val m.val).comp measurable_snd)
    exact hm hu

/-- `H_meas G q ≤ F_inf G q k` when `k` is a hub (`G.nbrs k = Finset.univ`). -/
lemma H_meas_le_F_inf_hub {n : ℕ} (G : Network n) (q : Strat G) (k : Fin n)
    (hhub : G.nbrs k = Finset.univ) :
    H_meas G q ≤ F_inf G q k := by
  intro s hs
  rcases hs with ⟨u, hu, rfl⟩
  have hcoord : ∀ t m, Measurable[F_inf G q k] (fun ω : Ω n => fullHist G q ω.2 t m) := by
    intro t m v hv
    have hmem : m ∈ G.nbrs k := by rw [hhub]; exact Finset.mem_univ m
    have hle : F_t G q k (t + 1) ≤ F_inf G q k := le_iSup (F_t G q k) (t + 1)
    let f : ℝ × NbrHist G k (t + 1) → Bool := fun p => p.2 ⟨t, Nat.lt_succ_self t⟩ ⟨m, hmem⟩
    have hm_proj : Measurable f := by
      have hp1 : Measurable (fun p : ℝ × NbrHist G k (t + 1) => p.2 ⟨t, Nat.lt_succ_self t⟩) :=
        (measurable_pi_apply (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1))).comp measurable_snd
      exact (measurable_pi_apply (⟨m, hmem⟩ : {u : Fin n // u ∈ G.nbrs k})).comp hp1
    have hmem_Ft : MeasurableSet[F_t G q k (t + 1)]
        ((fun ω : Ω n => (ω.2 k, obsNbr G q k (t + 1) ω)) ⁻¹' (f ⁻¹' v)) :=
      Exists.intro (f ⁻¹' v) (And.intro (hm_proj hv) rfl)
    exact hle _ hmem_Ft
  let : MeasurableSpace (Ω n) := F_inf G q k
  have hm : Measurable (fun ω : Ω n => fullHist G q ω.2) :=
    Measurable.of_eval (fun t => Measurable.of_eval (fun m => hcoord t m))
  exact hm hu

/-- Product lintegral of `exp (∑ i, x i)` equals `∏ i, ∫⁻ exp x ∂ν₀`. -/
lemma lintegral_pi_exp_sum {n : ℕ} (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀] :
    ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (Real.exp (∑ i : Fin n, x i)) ∂(sigLaw0 (n := n) ν₀) =
      (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂ν₀) ^ n := by
  induction n with
  | zero =>
    unfold sigLaw0
    simp
  | succ m ih =>
    unfold sigLaw0
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν₀) 0
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hm_f : Measurable (fun x : Fin (m + 1) → ℝ => ENNReal.ofReal (Real.exp (∑ i, x i))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i)))
    rw [← hmp.symm.lintegral_comp hm_f]
    have hsplit : (fun p : ℝ × (Fin m → ℝ) => ENNReal.ofReal (Real.exp (∑ i : Fin (m + 1), e.symm p i))) =
        fun p => ENNReal.ofReal (Real.exp p.1) * ENNReal.ofReal (Real.exp (∑ i : Fin m, p.2 i)) := by
      funext ⟨x0, y⟩
      rw [Fin.sum_univ_succ]
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ]
      rw [Real.exp_add, ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
      simp only [cast_eq]
    rw [hsplit]
    have hm1 : Measurable (fun x0 : ℝ => ENNReal.ofReal (Real.exp x0)) :=
      ENNReal.measurable_ofReal.comp Real.continuous_exp.measurable
    have hm2 : Measurable (fun y : Fin m → ℝ => ENNReal.ofReal (Real.exp (∑ i : Fin m, y i))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i)))
    rw [lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable]
    change (∫⁻ x, ENNReal.ofReal (Real.exp x) ∂ν₀) *
      (∫⁻ y, ENNReal.ofReal (Real.exp (∑ i : Fin m, y i)) ∂sigLaw0 (n := m) ν₀) = _
    rw [ih, pow_succ']

/-- `sigLaw1 ν₀` is a probability measure whenever `∫⁻ exp ∂ν₀ = 1`. -/
lemma isProb_sigLaw1 {n : ℕ} (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀]
    (hexp1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂ν₀ = 1) :
    IsProbabilityMeasure (sigLaw1 (n := n) ν₀) := by
  constructor
  unfold sigLaw1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_pi_exp_sum, hexp1, one_pow]

/-- `gameLaw ν₀` is a probability measure. -/
lemma isProb_gameLaw {n : ℕ} (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀]
    (hexp1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂ν₀ = 1) :
    IsProbabilityMeasure (gameLaw (n := n) ν₀) := by
  have : IsProbabilityMeasure (sigLaw0 (n := n) ν₀) := by unfold sigLaw0; infer_instance
  have : IsProbabilityMeasure (sigLaw1 (n := n) ν₀) := isProb_sigLaw1 (n := n) ν₀ hexp1
  constructor
  unfold gameLaw
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [show (Set.univ : Set (Ω n)) = Set.univ ×ˢ Set.univ by ext; simp]
  rw [Measure.prod_prod, Measure.prod_prod]
  simp only [measure_univ, mul_one]
  exact ENNReal.add_halves 1

/-- Non-atomic product sum-zero vanishing for `n ≥ 1`. -/
theorem pi_sum_zero_null {n : ℕ} (hn : 0 < n) (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀]
    (hno : ∀ x : ℝ, ν₀ {x} = 0) :
    sigLaw0 (n := n) ν₀ {x : Fin n → ℝ | ∑ i : Fin n, x i = 0} = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    unfold sigLaw0
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν₀) 0
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    set S : Set (Fin (m + 1) → ℝ) := {x | ∑ i : Fin (m + 1), x i = 0}
    have hSm : MeasurableSet S :=
      measurableSet_eq_fun (Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i))
        measurable_const
    have hT : MeasurableSet (e.symm ⁻¹' S) := e.symm.measurable hSm
    rw [← hmp.symm.measure_preimage hSm.nullMeasurableSet]
    rw [Measure.prod_apply_symm hT]
    have hzero : ∀ y : Fin m → ℝ, ν₀ {x0 : ℝ | (x0, y) ∈ e.symm ⁻¹' S} = 0 := by
      intro y
      have hset : {x0 : ℝ | (x0, y) ∈ e.symm ⁻¹' S} = {-∑ i : Fin m, y i} := by
        ext x0
        simp only [mem_ofPred_eq, mem_preimage, S, mem_singleton_iff, e]
        rw [Fin.sum_univ_succ]
        simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
          Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ]
        change x0 + ∑ i : Fin m, y i = 0 ↔ x0 = -∑ i : Fin m, y i
        constructor <;> intro h <;> linarith
      rw [hset, hno]
    have hcongr : (fun y : Fin m → ℝ => ν₀ ((fun x => (x, y)) ⁻¹' e.symm ⁻¹' S)) = fun _ => 0 :=
      funext hzero
    rw [hcongr, lintegral_zero]

/-- Product-splitting formula for `sigLaw0` on `{L | L j ∈ V ∧ L ∈ F}` when `F` is independent of `L j`. -/
lemma sigLaw0_factor_inter {n : ℕ} (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀] (j : Fin n)
    (V : Set ℝ) (hVm : MeasurableSet V) (F : Set (Fin n → ℝ)) (hFm : MeasurableSet F)
    (hind : ∀ L₁ L₂ : Fin n → ℝ, (∀ i, i ≠ j → L₁ i = L₂ i) → (L₁ ∈ F ↔ L₂ ∈ F)) :
    sigLaw0 ν₀ ({L | L j ∈ V} ∩ F) = ν₀ V * sigLaw0 ν₀ F := by
  cases n with
  | zero => exact j.elim0
  | succ m =>
    unfold sigLaw0
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν₀) j
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
    set F' : Set (Fin m → ℝ) := {y | e.symm (0, y) ∈ F}
    have hF'm : MeasurableSet F' := by
      have hm : Measurable (fun y : Fin m → ℝ => e.symm (0, y)) :=
        e.symm.measurable.comp (measurable_const.prodMk measurable_id)
      exact hm hFm
    have hpreF : e.symm ⁻¹' F = Set.univ ×ˢ F' := by
      ext ⟨x0, y⟩
      simp only [mem_preimage, mem_prod, mem_univ, true_and, F', mem_ofPred_eq]
      apply hind
      intro i hij
      have hne : i ≠ j := hij
      obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hpreV : e.symm ⁻¹' ({L | L j ∈ V} ∩ F) = V ×ˢ F' := by
      ext ⟨x0, y⟩
      simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_prod, F']
      constructor
      · rintro ⟨hV, hF⟩
        refine ⟨by simpa [e] using hV, ?_⟩
        exact (hind (e.symm (x0, y)) (e.symm (0, y)) (fun i hij => by
          obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply])).mp hF
      · rintro ⟨hV, hF⟩
        refine ⟨by simpa [e] using hV, ?_⟩
        exact (hind (e.symm (0, y)) (e.symm (x0, y)) (fun i hij => by
          obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply])).mp hF
    have hnull_m : MeasurableSet ({L : Fin (m + 1) → ℝ | L j ∈ V} ∩ F) :=
      (hVm.preimage (measurable_pi_apply j)).inter hFm
    rw [← hmp.symm.measure_preimage hnull_m.nullMeasurableSet]
    rw [← hmp.symm.measure_preimage hFm.nullMeasurableSet]
    rw [hpreV, hpreF, Measure.prod_prod, Measure.prod_prod]
    simp

/-- Product-splitting formula for `sigLaw1` on `{L | L j ∈ V ∧ L ∈ F}` when `F` is independent of `L j`. -/
lemma sigLaw1_factor_inter {n : ℕ} (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀]
    (hexp1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂ν₀ = 1) (j : Fin n)
    (V : Set ℝ) (hVm : MeasurableSet V) (F : Set (Fin n → ℝ)) (hFm : MeasurableSet F)
    (hind : ∀ L₁ L₂ : Fin n → ℝ, (∀ i, i ≠ j → L₁ i = L₂ i) → (L₁ ∈ F ↔ L₂ ∈ F)) :
    sigLaw1 ν₀ ({L | L j ∈ V} ∩ F) =
      (∫⁻ x in V, ENNReal.ofReal (Real.exp x) ∂ν₀) * sigLaw1 ν₀ F := by
  cases n with
  | zero => exact j.elim0
  | succ m =>
    unfold sigLaw1 sigLaw0
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν₀) j
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
    set F' : Set (Fin m → ℝ) := {y | e.symm (0, y) ∈ F}
    have hF'm : MeasurableSet F' :=
      (e.symm.measurable.comp (measurable_const.prodMk measurable_id)) hFm
    have hpreF : e.symm ⁻¹' F = Set.univ ×ˢ F' := by
      ext ⟨x0, y⟩
      simp only [mem_preimage, mem_prod, mem_univ, true_and, F', mem_ofPred_eq]
      apply hind
      intro i hij
      obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hpreV : e.symm ⁻¹' ({L | L j ∈ V} ∩ F) = V ×ˢ F' := by
      ext ⟨x0, y⟩
      simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_prod, F']
      constructor
      · rintro ⟨hV, hF⟩
        refine ⟨by simpa [e] using hV, ?_⟩
        exact (hind (e.symm (x0, y)) (e.symm (0, y)) (fun i hij => by
          obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply])).mp hF
      · rintro ⟨hV, hF⟩
        refine ⟨by simpa [e] using hV, ?_⟩
        exact (hind (e.symm (0, y)) (e.symm (x0, y)) (fun i hij => by
          obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply])).mp hF
    have hcalc : ∀ (A : Set ℝ), MeasurableSet A →
        ∫⁻ x in A ×ˢ F', ENNReal.ofReal (Real.exp (∑ i : Fin (m + 1), e.symm x i))
          ∂(ν₀.prod (Measure.pi fun _ : Fin m => ν₀)) =
        (∫⁻ x0 in A, ENNReal.ofReal (Real.exp x0) ∂ν₀) *
          (∫⁻ y in F', ENNReal.ofReal (Real.exp (∑ i : Fin m, y i))
            ∂(Measure.pi fun _ : Fin m => ν₀)) := by
      intro A hAm
      have hsplit : (fun p : ℝ × (Fin m → ℝ) =>
            ENNReal.ofReal (Real.exp (∑ i : Fin (m + 1), e.symm p i))) =
          fun p => ENNReal.ofReal (Real.exp p.1) * ENNReal.ofReal (Real.exp (∑ i : Fin m, p.2 i)) := by
        funext ⟨x0, y⟩
        have hsum : ∑ i : Fin (m + 1), e.symm (x0, y) i = x0 + ∑ i : Fin m, y i := by
          rw [Fin.sum_univ_succAbove _ j]
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        rw [hsum, Real.exp_add, ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
      rw [hsplit, ← Measure.prod_restrict]
      have hm1 : Measurable (fun x0 : ℝ => ENNReal.ofReal (Real.exp x0)) :=
        ENNReal.measurable_ofReal.comp Real.continuous_exp.measurable
      have hm2 : Measurable (fun y : Fin m → ℝ => ENNReal.ofReal (Real.exp (∑ i : Fin m, y i))) :=
        ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i)))
      exact lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable
    have hwd : ∀ (S : Set (Fin (m + 1) → ℝ)), MeasurableSet S →
        ∫⁻ x in S, ENNReal.ofReal (Real.exp (∑ i : Fin (m + 1), x i))
          ∂(Measure.pi fun _ : Fin (m + 1) => ν₀) =
        ∫⁻ p in e.symm ⁻¹' S, ENNReal.ofReal (Real.exp (∑ i : Fin (m + 1), e.symm p i))
          ∂(ν₀.prod (Measure.pi fun _ : Fin m => ν₀)) := by
      intro S hSm
      rw [← lintegral_indicator hSm, ← lintegral_indicator (e.symm.measurable hSm)]
      have hm_ind : Measurable (S.indicator fun x : Fin (m + 1) → ℝ =>
          ENNReal.ofReal (Real.exp (∑ i : Fin (m + 1), x i))) :=
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i)))).indicator hSm
      rw [← hmp.symm.lintegral_comp hm_ind]
      rfl
    have hnull_m : MeasurableSet ({L : Fin (m + 1) → ℝ | L j ∈ V} ∩ F) :=
      (hVm.preimage (measurable_pi_apply j)).inter hFm
    rw [withDensity_apply _ hnull_m]
    rw [withDensity_apply _ hFm]
    rw [hwd _ hnull_m, hwd _ hFm]
    rw [hpreV, hpreF, hcalc V hVm, hcalc Set.univ MeasurableSet.univ]
    rw [Measure.restrict_univ, hexp1, one_mul]

/-- **Helper (Steps 1 & 2):**
Under `gameLaw ν₀`, for every agent `j : Fin n`, on any event `E` where `P[indS | F_inf j] = 1/2`
a.s., there exists an `H_meas`-measurable `L'j : Ω n → ℝ` such that `L'j ω = ω.2 j` a.s. on `E`. -/
lemma agent_signal_revealed_on_E {n : ℕ} (G : Network n) (q : Strat G)
    (hq : ∀ i t h, Measurable (fun x : ℝ => q i t x h)) (j : Fin n)
    (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀]
    (hexp1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂ν₀ = 1)
    (E : Set (Ω n))
    (h_indiff_j : ∀ᵐ ω ∂(gameLaw ν₀), ω ∈ E → (gameLaw ν₀)[indS | F_inf G q j] ω = (1 / 2 : ℝ)) :
    ∃ L'j : Ω n → ℝ, Measurable[H_meas G q] L'j ∧ (∀ᵐ ω ∂(gameLaw ν₀), ω ∈ E → L'j ω = ω.2 j) := by
  set P := gameLaw (n := n) ν₀ with hP_def
  have : IsProbabilityMeasure (sigLaw0 (n := n) ν₀) := by unfold sigLaw0; infer_instance
  have : IsProbabilityMeasure (sigLaw1 (n := n) ν₀) := isProb_sigLaw1 (n := n) ν₀ hexp1
  have : IsProbabilityMeasure P := isProb_gameLaw (n := n) ν₀ hexp1
  have hact := action_measurable G q hq
  let Fneg (t : ℕ) (h : NbrHist G j t) : Set (Fin n → ℝ) :=
    {L | ∀ (s : Fin t) (m : {u : Fin n // u ∈ G.nbrs j}),
      actionFix G q j (selfSeq G j t h) L s.val m.val = h s m}
  have hFneg_meas : ∀ t h, MeasurableSet (Fneg t h) := by
    intro t h
    have : Fneg t h = ⋂ s : Fin t, ⋂ m : {u : Fin n // u ∈ G.nbrs j},
        {L | actionFix G q j (selfSeq G j t h) L s.val m.val = h s m} := by
      ext L; simp [Fneg]
    rw [this]
    exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun m =>
      measurableSet_eq_fun (actionFix_measurable G q hq j (selfSeq G j t h) s.val m.val) measurable_const
  have hFneg_ind : ∀ t h L₁ L₂, (∀ i, i ≠ j → L₁ i = L₂ i) → (L₁ ∈ Fneg t h ↔ L₂ ∈ Fneg t h) := by
    intro t h L₁ L₂ hother
    simp only [Fneg, mem_ofPred_eq]
    constructor <;> intro H s m <;> rw [← H s m]
    · exact actionFix_indep G q j (selfSeq G j t h) L₂ L₁ (fun i hi => (hother i hi).symm) s.val m.val
    · exact actionFix_indep G q j (selfSeq G j t h) L₁ L₂ hother s.val m.val
  let c0 (t : ℕ) (h : NbrHist G j t) : ℝ := (sigLaw0 ν₀ (Fneg t h)).toReal
  let c1 (t : ℕ) (h : NbrHist G j t) : ℝ := (sigLaw1 ν₀ (Fneg t h)).toReal
  let Y (t : ℕ) (ω : Ω n) : ℝ := Real.log (c1 t (obsNbr G q j t ω) / c0 t (obsNbr G q j t ω))
  let g (t : ℕ) (ω : Ω n) : ℝ :=
    let h := obsNbr G q j t ω
    Real.exp (ω.2 j) * c1 t h / (Real.exp (ω.2 j) * c1 t h + c0 t h)
  have hY_meas : ∀ t : ℕ, Measurable[H_meas G q] (Y t) := by
    intro t
    let : MeasurableSpace (Ω n) := H_meas G q
    have hobs_H : Measurable (obsNbr G q j t) := by
      refine Measurable.of_eval fun s => Measurable.of_eval fun m => ?_
      intro v hv
      have hp : Measurable (fun f : ℕ → Fin n → Bool => f s.val m.val) :=
        (measurable_pi_apply m.val).comp (measurable_pi_apply s.val)
      exact ⟨(fun f : ℕ → Fin n → Bool => f s.val m.val) ⁻¹' v, hp hv, rfl⟩
    exact (Measurable.of_discrete (f := fun h : NbrHist G j t => Real.log (c1 t h / c0 t h))).comp hobs_H
  let ℱ := F_filt G q hq j
  have hg_meas : ∀ t : ℕ, StronglyMeasurable[ℱ t] (g t) := by
    intro t
    have hpair : Measurable[F_t G q j t] (fun ω : Ω n => (ω.2 j, obsNbr G q j t ω)) :=
      Measurable.of_comap_le le_rfl
    have hf : Measurable (fun p : ℝ × NbrHist G j t =>
        Real.exp p.1 * c1 t p.2 / (Real.exp p.1 * c1 t p.2 + c0 t p.2)) :=
      ((Real.continuous_exp.measurable.comp measurable_fst).mul
        ((Measurable.of_discrete (f := c1 t)).comp measurable_snd)).div
        (((Real.continuous_exp.measurable.comp measurable_fst).mul
          ((Measurable.of_discrete (f := c1 t)).comp measurable_snd)).add
          ((Measurable.of_discrete (f := c0 t)).comp measurable_snd))
    exact (hf.comp hpair).stronglyMeasurable
  -- Show `P[indS | ℱ t] =ᵐ[P] g t` via `ae_eq_condExp_of_forall_setIntegral_eq`
  have hg_cond : ∀ t : ℕ, P[indS | ℱ t] =ᵐ[P] g t := by
    intro t
    have hind_int : Integrable indS P :=
      Integrable.of_bound
        (measurable_const.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const).aestronglyMeasurable
        1 (ae_of_all _ fun ω => by unfold indS; split_ifs <;> norm_num)
    have hg_int : Integrable (g t) P :=
      Integrable.of_bound ((hg_meas t).mono (ℱ.le t)).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
        dsimp only [g]
        have hc0 : 0 ≤ c0 t (obsNbr G q j t ω) := ENNReal.toReal_nonneg
        have hc1 : 0 ≤ c1 t (obsNbr G q j t ω) := ENNReal.toReal_nonneg
        have he : 0 ≤ Real.exp (ω.2 j) := le_of_lt (Real.exp_pos _)
        have hden : 0 ≤ Real.exp (ω.2 j) * c1 t (obsNbr G q j t ω) + c0 t (obsNbr G q j t ω) := by positivity
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) hden)]
        by_cases hz : Real.exp (ω.2 j) * c1 t (obsNbr G q j t ω) + c0 t (obsNbr G q j t ω) = 0
        · rw [hz, div_zero]; norm_num
        · exact (div_le_one (lt_of_le_of_ne hden (Ne.symm hz))).mpr (by linarith))
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le t) hind_int
      (fun s _ _ => hg_int.integrableOn) ?_ (hg_meas t).aestronglyMeasurable
    intro s hs _
    rcases hs with ⟨U, hU, rfl⟩
    -- Split `s` into the finite disjoint union over `h : NbrHist G j t`
    let slice (h : NbrHist G j t) : Set (Ω n) :=
      {ω : Ω n | (ω.2 j, h) ∈ U ∧ obsNbr G q j t ω = h}
    have hdisj : Pairwise (fun h₁ h₂ : NbrHist G j t => Disjoint (slice h₁) (slice h₂)) := by
      intro h₁ h₂ hne
      rw [Set.disjoint_left]
      intro ω ⟨_, e1⟩ ⟨_, e2⟩
      exact hne (e1.symm.trans e2)
    have hsm : ∀ h, MeasurableSet (slice h) := by
      intro h
      have hUm : MeasurableSet {x : ℝ | (x, h) ∈ U} :=
        (measurable_id.prodMk measurable_const) hU
      have hobs_m : Measurable (obsNbr G q j t) :=
        Measurable.of_eval fun r => Measurable.of_eval fun m => (hact r.val m.val).comp measurable_snd
      exact (hUm.preimage ((measurable_pi_apply j).comp measurable_snd)).inter
        (measurableSet_eq_fun hobs_m measurable_const)
    have hunion : (fun ω : Ω n => (ω.2 j, obsNbr G q j t ω)) ⁻¹' U = ⋃ h : NbrHist G j t, slice h := by
      ext ω; simp [slice]
    rw [hunion, integral_iUnion hsm hdisj hg_int.integrableOn, integral_iUnion hsm hdisj hind_int.integrableOn]
    congr 1; funext h
    -- Prove `∫ ω in slice h, g t ω ∂P = ∫ ω in slice h, indS ω ∂P`
    let V : Set ℝ := {x : ℝ | (x, h) ∈ U ∧ ∀ r : Fin t, q j r.val x (prefixNbr G j h r) = h r ⟨j, G.self_loop j⟩}
    have hVm : MeasurableSet V := by
      have h1 : MeasurableSet {x : ℝ | (x, h) ∈ U} := (measurable_id.prodMk measurable_const) hU
      have h2 : MeasurableSet {x : ℝ | ∀ r : Fin t, q j r.val x (prefixNbr G j h r) = h r ⟨j, G.self_loop j⟩} := by
        have : {x : ℝ | ∀ r : Fin t, q j r.val x (prefixNbr G j h r) = h r ⟨j, G.self_loop j⟩} =
            ⋂ r : Fin t, {x : ℝ | q j r.val x (prefixNbr G j h r) = h r ⟨j, G.self_loop j⟩} := by
          ext x; simp
        rw [this]
        exact MeasurableSet.iInter fun r => measurableSet_eq_fun (hq j r.val (prefixNbr G j h r)) measurable_const
      exact h1.inter h2
    have hslice_eq : slice h = (fun ω : Ω n => ω.2) ⁻¹' ({L | L j ∈ V} ∩ Fneg t h) := by
      ext ω
      simp only [slice, mem_ofPred_eq, mem_preimage, mem_inter_iff, V, Fneg]
      have hfac := obsNbr_eq_iff_factor G q j t ω.2 h
      change ((ω.2 j, h) ∈ U ∧
        (fun (s : Fin t) (m : {u : Fin n // u ∈ G.nbrs j}) => action G q ω.2 s.val m.val) = h) ↔ _
      rw [hfac]
      tauto
    -- RHS: `∫ ω in slice h, indS ω ∂P = (1/2) * (∫⁻ x in V, exp x ∂ν₀).toReal * c1 t h`
    have hRHS : ∫ ω in slice h, indS ω ∂P =
        (1 / 2 : ℝ) * (∫⁻ x in V, ENNReal.ofReal (Real.exp x) ∂ν₀).toReal * c1 t h := by
      have hind_eq : indS = Set.indicator {ω : Ω n | ω.1 = true} (fun _ => (1 : ℝ)) := by
        funext ω; unfold indS; by_cases ht : ω.1 = true <;> simp [ht]
      rw [hind_eq, setIntegral_indicator (measurableSet_eq_fun measurable_fst measurable_const)]
      simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      rw [hslice_eq]
      have hset : slice h ∩ {ω : Ω n | ω.1 = true} = {true} ×ˢ ({L | L j ∈ V} ∩ Fneg t h) := by
        rw [hslice_eq]; ext ω; simp [and_comm]
      rw [← hslice_eq, hset, hP_def]
      unfold gameLaw
      simp only [add_apply, smul_apply, smul_eq_mul, Measure.prod_prod]
      have hdir : Measure.dirac false ({true} : Set Bool) = 0 := by simp
      have hdir1 : Measure.dirac true ({true} : Set Bool) = 1 := by simp
      rw [hdir, hdir1, zero_mul, mul_zero, zero_add, one_mul]
      rw [sigLaw1_factor_inter ν₀ hexp1 j V hVm (Fneg t h) (hFneg_meas t h) (hFneg_ind t h)]
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
      dsimp only [c1]
      norm_num; ring
    -- LHS: `∫ ω in slice h, g t ω ∂P = (1/2) * ∫⁻ x in V, exp x dν₀ * c1 t h`
    have hLHS : ∫ ω in slice h, g t ω ∂P =
        (1 / 2 : ℝ) * (∫⁻ x in V, ENNReal.ofReal (Real.exp x) ∂ν₀).toReal * c1 t h := by
      -- On `slice h`, `g t ω = φ (ω.2 j)` where `φ x = e^x c1 / (e^x c1 + c0)`
      let φ (x : ℝ) : ℝ := Real.exp x * c1 t h / (Real.exp x * c1 t h + c0 t h)
      have hcongr : Set.EqOn (g t) (fun ω => φ (ω.2 j)) (slice h) := by
        intro ω hω; dsimp only [g, φ]; rw [hω.2]
      rw [setIntegral_congr_fun (hsm h) hcongr]
      rw [hslice_eq, hP_def]
      -- Expand `∫` against `gameLaw = (1/2) δ_false ⊗ sigLaw0 + (1/2) δ_true ⊗ sigLaw1`
      have hφm : Measurable φ :=
        (Real.continuous_exp.measurable.mul measurable_const).div
          ((Real.continuous_exp.measurable.mul measurable_const).add measurable_const)
      have hφ_nn : ∀ x, 0 ≤ φ x := by
        intro x; dsimp only [φ]
        have hc0 : 0 ≤ c0 t h := ENNReal.toReal_nonneg
        have hc1 : 0 ≤ c1 t h := ENNReal.toReal_nonneg
        have he : 0 ≤ Real.exp x := le_of_lt (Real.exp_pos _)
        exact div_nonneg (by positivity) (by positivity)
      have hφ_le1 : ∀ x, φ x ≤ 1 := by
        intro x; dsimp only [φ]
        have hc0 : 0 ≤ c0 t h := ENNReal.toReal_nonneg
        have hc1 : 0 ≤ c1 t h := ENNReal.toReal_nonneg
        have he : 0 ≤ Real.exp x := le_of_lt (Real.exp_pos _)
        have hd : 0 ≤ Real.exp x * c1 t h + c0 t h := by positivity
        by_cases hz : Real.exp x * c1 t h + c0 t h = 0
        · rw [hz, div_zero]; norm_num
        · exact (div_le_one (lt_of_le_of_ne hd (Ne.symm hz))).mpr (by linarith)
      have hφ_int0 : Integrable (fun ω : Ω n => φ (ω.2 j)) ((Measure.dirac false).prod (sigLaw0 ν₀)) :=
        Integrable.of_bound (hφm.comp ((measurable_pi_apply j).comp measurable_snd)).aestronglyMeasurable
          1 (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn _)]; exact hφ_le1 _)
      have hφ_int1 : Integrable (fun ω : Ω n => φ (ω.2 j)) ((Measure.dirac true).prod (sigLaw1 ν₀)) :=
        Integrable.of_bound (hφm.comp ((measurable_pi_apply j).comp measurable_snd)).aestronglyMeasurable
          1 (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn _)]; exact hφ_le1 _)
      -- Use `integral_eq_lintegral_of_nonneg_ae` so we get exact cancellation via `sigLaw0_factor_inter` + `sigLaw1_factor_inter`!
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => hφ_nn _)
        (hφm.comp ((measurable_pi_apply j).comp measurable_snd)).aestronglyMeasurable]
      have hlin_sum : ∫⁻ ω in (fun ω : Ω n => ω.2) ⁻¹' ({L | L j ∈ V} ∩ Fneg t h),
            ENNReal.ofReal (φ (ω.2 j)) ∂(gameLaw ν₀) =
          (1 / 2 : ENNReal) * (∫⁻ x in V, ENNReal.ofReal (φ x) ∂ν₀) * sigLaw0 ν₀ (Fneg t h) +
          (1 / 2 : ENNReal) * (∫⁻ x in V, ENNReal.ofReal (φ x * Real.exp x) ∂ν₀) * sigLaw1 ν₀ (Fneg t h) := by
        -- Split `gameLaw` add + smul
        unfold gameLaw
        rw [Measure.restrict_add, lintegral_add_measure, Measure.restrict_smul, Measure.restrict_smul,
          lintegral_smul_measure, lintegral_smul_measure]
        -- Each term factors via `sigLaw0_factor_inter` / `sigLaw1_factor_inter`
        have hm_S : MeasurableSet ({L : Fin n → ℝ | L j ∈ V} ∩ Fneg t h) :=
          (hVm.preimage (measurable_pi_apply j)).inter (hFneg_meas t h)
        have hterm0 : ∫⁻ ω in (fun ω : Ω n => ω.2) ⁻¹' ({L | L j ∈ V} ∩ Fneg t h),
              ENNReal.ofReal (φ (ω.2 j)) ∂((Measure.dirac false).prod (sigLaw0 ν₀)) =
            (∫⁻ x in V, ENNReal.ofReal (φ x) ∂ν₀) * sigLaw0 ν₀ (Fneg t h) := by
          have hpre : (fun ω : Ω n => ω.2) ⁻¹' ({L | L j ∈ V} ∩ Fneg t h) =
              Set.univ ×ˢ ({L | L j ∈ V} ∩ Fneg t h) := by ext ω; simp
          rw [hpre, ← Measure.prod_restrict, Measure.restrict_univ]
          have hm_φj : Measurable (fun ω : Bool × (Fin n → ℝ) => ENNReal.ofReal (φ (ω.2 j))) :=
            ENNReal.measurable_ofReal.comp (hφm.comp ((measurable_pi_apply j).comp measurable_snd))
          rw [lintegral_prod _ hm_φj.aemeasurable]
          simp only [lintegral_dirac]
          -- Now `∫⁻ L in ({L | L j ∈ V} ∩ Fneg), ofReal (φ (L j)) ∂sigLaw0`
          rw [← lintegral_indicator hm_S]
          cases n with
          | zero => exact j.elim0
          | succ m =>
            unfold sigLaw0
            have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν₀) j
            set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
            set F' : Set (Fin m → ℝ) := {y | e.symm (0, y) ∈ Fneg t h}
            have hF'm : MeasurableSet F' :=
              (e.symm.measurable.comp (measurable_const.prodMk measurable_id)) (hFneg_meas t h)
            have hm_ind : Measurable (({L : Fin (m + 1) → ℝ | L j ∈ V} ∩ Fneg t h).indicator
                fun L => ENNReal.ofReal (φ (L j))) :=
              (ENNReal.measurable_ofReal.comp (hφm.comp (measurable_pi_apply j))).indicator hm_S
            rw [← hmp.symm.lintegral_comp hm_ind]
            have hfun : (fun p : ℝ × (Fin m → ℝ) =>
                ({L : Fin (m + 1) → ℝ | L j ∈ V} ∩ Fneg t h).indicator
                  (fun L => ENNReal.ofReal (φ (L j))) (e.symm p)) =
                fun p => (V.indicator (fun x => ENNReal.ofReal (φ x)) p.1) *
                  (F'.indicator (fun _ => (1 : ENNReal)) p.2) := by
              funext ⟨x0, y⟩
              have hmem_F : e.symm (x0, y) ∈ Fneg t h ↔ y ∈ F' :=
                hFneg_ind t h (e.symm (x0, y)) (e.symm (0, y)) (fun i hij => by
                  obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
                  simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply])
              have hcoord : e.symm (x0, y) j = x0 := by simp [e]
              by_cases hV : x0 ∈ V <;> by_cases hF : y ∈ F' <;>
                simp [Set.indicator, hmem_F, hcoord, hV, hF]
            rw [hfun]
            rw [lintegral_prod_mul
              (f := V.indicator (fun x => ENNReal.ofReal (φ x)))
              (g := F'.indicator (fun _ => (1 : ENNReal)))
              ((ENNReal.measurable_ofReal.comp hφm).indicator hVm).aemeasurable
              (measurable_const.indicator hF'm).aemeasurable]
            rw [lintegral_indicator hVm, lintegral_indicator hF'm, setLIntegral_one]
            congr 1
            rw [← hmp.symm.measure_preimage (hFneg_meas t h).nullMeasurableSet]
            have hpreF : e.symm ⁻¹' Fneg t h = Set.univ ×ˢ F' := by
              ext ⟨x0, y⟩; simp only [mem_preimage, mem_prod, mem_univ, true_and, F', mem_ofPred_eq]
              exact hFneg_ind t h (e.symm (x0, y)) (e.symm (0, y)) (fun i hij => by
                obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
                simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply])
            rw [hpreF, Measure.prod_prod]; simp
        have hterm1 : ∫⁻ ω in (fun ω : Ω n => ω.2) ⁻¹' ({L | L j ∈ V} ∩ Fneg t h),
              ENNReal.ofReal (φ (ω.2 j)) ∂((Measure.dirac true).prod (sigLaw1 ν₀)) =
            (∫⁻ x in V, ENNReal.ofReal (φ x * Real.exp x) ∂ν₀) * sigLaw1 ν₀ (Fneg t h) := by
          have hpre : (fun ω : Ω n => ω.2) ⁻¹' ({L | L j ∈ V} ∩ Fneg t h) =
              Set.univ ×ˢ ({L | L j ∈ V} ∩ Fneg t h) := by ext ω; simp
          rw [hpre, ← Measure.prod_restrict, Measure.restrict_univ]
          have hm_φj : Measurable (fun ω : Bool × (Fin n → ℝ) => ENNReal.ofReal (φ (ω.2 j))) :=
            ENNReal.measurable_ofReal.comp (hφm.comp ((measurable_pi_apply j).comp measurable_snd))
          rw [lintegral_prod _ hm_φj.aemeasurable]
          simp only [lintegral_dirac]
          unfold sigLaw1
          have hm_e : Measurable (fun x : Fin n → ℝ => ENNReal.ofReal (Real.exp (∑ i : Fin n, x i))) :=
            ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
              (Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i)))
          have hm_φ : Measurable (fun y : Fin n → ℝ => ENNReal.ofReal (φ (y j))) :=
            ENNReal.measurable_ofReal.comp (hφm.comp (measurable_pi_apply j))
          rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hm_e hm_φ hm_S]
          rw [← lintegral_indicator hm_S]
          cases n with
          | zero => exact j.elim0
          | succ m =>
            unfold sigLaw0
            have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν₀) j
            set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
            set F' : Set (Fin m → ℝ) := {y | e.symm (0, y) ∈ Fneg t h}
            have hF'm : MeasurableSet F' :=
              (e.symm.measurable.comp (measurable_const.prodMk measurable_id)) (hFneg_meas t h)
            have hm_ind : Measurable (({L : Fin (m + 1) → ℝ | L j ∈ V} ∩ Fneg t h).indicator
                ((fun L : Fin (m + 1) → ℝ => ENNReal.ofReal (Real.exp (∑ i : Fin (m + 1), L i))) *
                 (fun L : Fin (m + 1) → ℝ => ENNReal.ofReal (φ (L j))))) :=
              ((ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
                (Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i)))).mul
                (ENNReal.measurable_ofReal.comp (hφm.comp (measurable_pi_apply j)))).indicator hm_S
            rw [← hmp.symm.lintegral_comp hm_ind]
            have hfun : (fun p : ℝ × (Fin m → ℝ) =>
                ({L : Fin (m + 1) → ℝ | L j ∈ V} ∩ Fneg t h).indicator
                  ((fun L : Fin (m + 1) → ℝ => ENNReal.ofReal (Real.exp (∑ i : Fin (m + 1), L i))) *
                   (fun L : Fin (m + 1) → ℝ => ENNReal.ofReal (φ (L j))))
                  (e.symm p)) =
                fun p => (V.indicator (fun x => ENNReal.ofReal (φ x * Real.exp x)) p.1) *
                  (F'.indicator (fun y => ENNReal.ofReal (Real.exp (∑ i : Fin m, y i))) p.2) := by
              funext ⟨x0, y⟩
              have hmem_F : e.symm (x0, y) ∈ Fneg t h ↔ y ∈ F' :=
                hFneg_ind t h (e.symm (x0, y)) (e.symm (0, y)) (fun i hij => by
                  obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
                  simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply])
              have hcoord : e.symm (x0, y) j = x0 := by simp [e]
              have hsum : ∑ i : Fin (m + 1), e.symm (x0, y) i = x0 + ∑ i : Fin m, y i := by
                rw [Fin.sum_univ_succAbove _ j]
                simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
              by_cases hV : x0 ∈ V <;> by_cases hF : y ∈ F' <;>
                simp only [Set.indicator, Pi.mul_apply, mem_inter_iff, mem_ofPred_eq, hmem_F, hcoord, hV, hF,
                  and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul]
              rw [hsum, Real.exp_add, ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)),
                ENNReal.ofReal_mul (hφ_nn _)]
              ring
            rw [hfun]
            rw [lintegral_prod_mul
              (f := V.indicator (fun x => ENNReal.ofReal (φ x * Real.exp x)))
              (g := F'.indicator (fun y => ENNReal.ofReal (Real.exp (∑ i : Fin m, y i))))
              ((ENNReal.measurable_ofReal.comp (hφm.mul Real.continuous_exp.measurable)).indicator hVm).aemeasurable
              ((ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
                (Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i)))).indicator hF'm).aemeasurable]
            rw [lintegral_indicator hVm, lintegral_indicator hF'm]
            congr 1
            rw [withDensity_apply _ (hFneg_meas t h), ← lintegral_indicator (hFneg_meas t h)]
            have hm_indF : Measurable ((Fneg t h).indicator
                fun L : Fin (m + 1) → ℝ => ENNReal.ofReal (Real.exp (∑ i : Fin (m + 1), L i))) :=
              (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
                (Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i)))).indicator (hFneg_meas t h)
            rw [← hmp.symm.lintegral_comp hm_indF]
            have hfunF : (fun p : ℝ × (Fin m → ℝ) =>
                (Fneg t h).indicator (fun L : Fin (m + 1) → ℝ =>
                  ENNReal.ofReal (Real.exp (∑ i : Fin (m + 1), L i))) (e.symm p)) =
                fun p => ENNReal.ofReal (Real.exp p.1) *
                  F'.indicator (fun y => ENNReal.ofReal (Real.exp (∑ i : Fin m, y i))) p.2 := by
              funext ⟨x0, y⟩
              have hmem_F : e.symm (x0, y) ∈ Fneg t h ↔ y ∈ F' :=
                hFneg_ind t h (e.symm (x0, y)) (e.symm (0, y)) (fun i hij => by
                  obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
                  simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply])
              have hsum : ∑ i : Fin (m + 1), e.symm (x0, y) i = x0 + ∑ i : Fin m, y i := by
                rw [Fin.sum_univ_succAbove _ j]
                simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
              by_cases hF : y ∈ F' <;> simp only [Set.indicator, hmem_F, hF, ↓reduceIte, mul_zero]
              rw [hsum, Real.exp_add, ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
            rw [hfunF]
            rw [lintegral_prod_mul
              (f := fun x => ENNReal.ofReal (Real.exp x))
              (g := F'.indicator (fun y => ENNReal.ofReal (Real.exp (∑ i : Fin m, y i))))
              (ENNReal.measurable_ofReal.comp Real.continuous_exp.measurable).aemeasurable
              ((ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
                (Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i)))).indicator hF'm).aemeasurable]
            rw [hexp1, one_mul, lintegral_indicator hF'm]
        rw [hterm0, hterm1, smul_eq_mul, smul_eq_mul, mul_assoc, mul_assoc]
      rw [hlin_sum]
      -- Combine the two terms: `φ(x) * c0 + φ(x) * exp(x) * c1 = exp(x) * c1`!
      have hcombine : (∫⁻ x in V, ENNReal.ofReal (φ x) ∂ν₀) * sigLaw0 ν₀ (Fneg t h) +
          (∫⁻ x in V, ENNReal.ofReal (φ x * Real.exp x) ∂ν₀) * sigLaw1 ν₀ (Fneg t h) =
          (∫⁻ x in V, ENNReal.ofReal (Real.exp x) ∂ν₀) * sigLaw1 ν₀ (Fneg t h) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top (sigLaw0 ν₀) (Fneg t h))]
        rw [← ENNReal.ofReal_toReal (measure_ne_top (sigLaw1 ν₀) (Fneg t h))]
        have hm_φe : Measurable (fun x : ℝ => ENNReal.ofReal (φ x)) := ENNReal.measurable_ofReal.comp hφm
        have hm_φexpe : Measurable (fun x : ℝ => ENNReal.ofReal (φ x * Real.exp x)) :=
          ENNReal.measurable_ofReal.comp (hφm.mul Real.continuous_exp.measurable)
        have hm_expe : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp x)) :=
          ENNReal.measurable_ofReal.comp Real.continuous_exp.measurable
        rw [← lintegral_mul_const _ hm_φe]
        rw [← lintegral_mul_const _ hm_φexpe]
        rw [← lintegral_add_left (hm_φe.mul_const _)]
        rw [← lintegral_mul_const _ hm_expe]
        apply setLIntegral_congr_fun hVm
        intro x _
        change ENNReal.ofReal (φ x) * ENNReal.ofReal (sigLaw0 ν₀ (Fneg t h)).toReal +
            ENNReal.ofReal (φ x * Real.exp x) * ENNReal.ofReal (sigLaw1 ν₀ (Fneg t h)).toReal =
          ENNReal.ofReal (Real.exp x) * ENNReal.ofReal (sigLaw1 ν₀ (Fneg t h)).toReal
        rw [← ENNReal.ofReal_mul (hφ_nn x), ← ENNReal.ofReal_mul (mul_nonneg (hφ_nn x) (le_of_lt (Real.exp_pos x)))]
        rw [← ENNReal.ofReal_add (mul_nonneg (hφ_nn x) ENNReal.toReal_nonneg)
          (mul_nonneg (mul_nonneg (hφ_nn x) (le_of_lt (Real.exp_pos x))) ENNReal.toReal_nonneg)]
        rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos x))]
        congr 1
        dsimp only [φ, c0, c1]
        by_cases hz : Real.exp x * (sigLaw1 ν₀ (Fneg t h)).toReal + (sigLaw0 ν₀ (Fneg t h)).toReal = 0
        · have h1z : Real.exp x * (sigLaw1 ν₀ (Fneg t h)).toReal = 0 := by
            have := ENNReal.toReal_nonneg (a := sigLaw0 ν₀ (Fneg t h))
            have := ENNReal.toReal_nonneg (a := sigLaw1 ν₀ (Fneg t h))
            have := le_of_lt (Real.exp_pos x)
            nlinarith
          simp [h1z]
        · field_simp [hz]; ring
      rw [mul_assoc (1 / 2 : ENNReal), mul_assoc (1 / 2 : ENNReal), ← mul_add, hcombine]
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
      dsimp only [c1]
      simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      ring
    rw [hLHS, hRHS]
  -- Step 2: `ℱ.tendsto_ae_condExp` gives `g t ω → P[indS | F_inf G q j] ω` a.s.
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun t : ℕ => g t ω) atTop (𝓝 (P[indS | F_inf G q j] ω)) := by
    have ht : ∀ᵐ ω ∂P, Tendsto (fun t : ℕ => P[indS | ℱ t] ω) atTop (𝓝 (P[indS | ⨆ t, ℱ t] ω)) :=
      MeasureTheory.tendsto_ae_condExp (ℱ := ℱ) indS
    have hae_eq : ∀ᵐ ω ∂P, ∀ t : ℕ, P[indS | ℱ t] ω = g t ω := ae_all_iff.mpr hg_cond
    filter_upwards [ht, hae_eq] with ω hω heq
    exact hω.congr heq
  let L'j (ω : Ω n) : ℝ := -(Filter.liminf (fun t : ℕ => Y t ω) atTop)
  refine ⟨L'j, (Measurable.liminf hY_meas).neg, ?_⟩
  filter_upwards [hconv, h_indiff_j] with ω hω hhalf hE
  rw [hhalf hE] at hω
  have hlog_tend : Tendsto (fun t : ℕ => Real.log (g t ω / (1 - g t ω))) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun t : ℕ => g t ω / (1 - g t ω)) atTop (𝓝 ((1 / 2 : ℝ) / (1 - 1 / 2))) :=
      hω.div (tendsto_const_nhds.sub hω) (by norm_num)
    have h1 : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
    rw [h1] at hdiv
    have hc : Tendsto (fun t : ℕ => Real.log (g t ω / (1 - g t ω))) atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hdiv
    simpa using hc
  have hev : ∀ᶠ t : ℕ in atTop, Real.log (g t ω / (1 - g t ω)) = ω.2 j + Y t ω := by
    have hpos : ∀ᶠ t : ℕ in atTop, 0 < g t ω := hω.eventually (Ioi_mem_nhds (by norm_num))
    have hlt1 : ∀ᶠ t : ℕ in atTop, g t ω < 1 := hω.eventually (Iio_mem_nhds (by norm_num))
    filter_upwards [hpos, hlt1] with t hp hl
    dsimp only [g, Y] at hp hl ⊢
    have hc0_ne : c0 t (obsNbr G q j t ω) ≠ 0 := by
      intro hz; rw [hz, add_zero] at hl
      by_cases h1z : Real.exp (ω.2 j) * c1 t (obsNbr G q j t ω) = 0
      · rw [h1z, zero_div] at hp; linarith
      · rw [div_self h1z] at hl; linarith
    have hc1_ne : c1 t (obsNbr G q j t ω) ≠ 0 := by
      intro hz; rw [hz, mul_zero, zero_div] at hp; linarith
    have hc0_pos : 0 < c0 t (obsNbr G q j t ω) :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hc0_ne)
    have hc1_pos : 0 < c1 t (obsNbr G q j t ω) :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hc1_ne)
    have he_pos : 0 < Real.exp (ω.2 j) := Real.exp_pos _
    have hden_pos : 0 < Real.exp (ω.2 j) * c1 t (obsNbr G q j t ω) + c0 t (obsNbr G q j t ω) :=
      by positivity
    have hrat : (Real.exp (ω.2 j) * c1 t (obsNbr G q j t ω) /
        (Real.exp (ω.2 j) * c1 t (obsNbr G q j t ω) + c0 t (obsNbr G q j t ω))) /
        (1 - Real.exp (ω.2 j) * c1 t (obsNbr G q j t ω) /
        (Real.exp (ω.2 j) * c1 t (obsNbr G q j t ω) + c0 t (obsNbr G q j t ω))) =
        Real.exp (ω.2 j) * (c1 t (obsNbr G q j t ω) / c0 t (obsNbr G q j t ω)) := by
      field_simp [ne_of_gt hden_pos, ne_of_gt hc0_pos]
      ring
    rw [hrat, Real.log_mul (ne_of_gt he_pos) (ne_of_gt (div_pos hc1_pos hc0_pos)), Real.log_exp]
  have hY_tend : Tendsto (fun t : ℕ => Y t ω) atTop (𝓝 (-ω.2 j)) := by
    have hsum : Tendsto (fun t : ℕ => ω.2 j + Y t ω) atTop (𝓝 0) := hlog_tend.congr' hev
    have := hsum.sub (tendsto_const_nhds (x := ω.2 j))
    simpa using this
  dsimp only [L'j]
  rw [hY_tend.liminf_eq]
  ring

/-- **Main Hub Theorem (Steps 1–4):**
For every finite network `G : Network n` (`n ≥ 1`) with a hub agent `k : Fin n` (`G.nbrs k = Finset.univ`),
every Borel-measurable pure strategy profile `q : Strat G`, every non-atomic signal law `ν₀` with
`∫⁻ exp ∂ν₀ = 1`, and every `H_∞`-measurable event `E`:
if on `E` almost surely every agent `j : Fin n` has `P[S = true | F_∞^j] = 1/2`, then `P E = 0`. -/
theorem hub_no_limit_indifference {n : ℕ} (hn : 0 < n) (G : Network n) (q : Strat G)
    (hq : ∀ i t h, Measurable (fun x : ℝ => q i t x h))
    (k : Fin n) (hhub : G.nbrs k = Finset.univ)
    (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀]
    (hno : ∀ x : ℝ, ν₀ {x} = 0)
    (hexp1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂ν₀ = 1)
    (E : Set (Ω n)) (hEm : MeasurableSet[H_meas G q] E)
    (h_indiff : ∀ j : Fin n, ∀ᵐ ω ∂(gameLaw ν₀),
      ω ∈ E → (gameLaw ν₀)[indS | F_inf G q j] ω = (1 / 2 : ℝ)) :
    gameLaw ν₀ E = 0 := by
  set P := gameLaw (n := n) ν₀ with hP_def
  have : IsProbabilityMeasure (sigLaw0 (n := n) ν₀) := by unfold sigLaw0; infer_instance
  have : IsProbabilityMeasure (sigLaw1 (n := n) ν₀) := isProb_sigLaw1 (n := n) ν₀ hexp1
  have : IsProbabilityMeasure P := isProb_gameLaw (n := n) ν₀ hexp1
  have hact := action_measurable G q hq
  -- Steps 1 & 2
  have hL_reveal := fun j => agent_signal_revealed_on_E G q hq j ν₀ hexp1 E (h_indiff j)
  choose L' hL'_meas hL'_eq using hL_reveal
  let Lvec (ω : Ω n) : Fin n → ℝ := fun j => L' j ω
  have hLvec_meas : Measurable[H_meas G q] Lvec := by
    let : MeasurableSpace (Ω n) := H_meas G q
    exact Measurable.of_eval hL'_meas
  have hLvec_eq : ∀ᵐ ω ∂P, ω ∈ E → Lvec ω = ω.2 := by
    have : ∀ᵐ ω ∂P, ∀ j : Fin n, ω ∈ E → L' j ω = ω.2 j := ae_all_iff.mpr hL'_eq
    filter_upwards [this] with ω hω hE
    funext j; exact hω j hE
  -- Step 3: Hub observability
  have hhub_le : H_meas G q ≤ F_inf G q k := H_meas_le_F_inf_hub G q k hhub
  have hinf_le : F_inf G q k ≤ (inferInstance : MeasurableSpace (Ω n)) :=
    iSup_le (fun t => (F_filt G q hq k).le t)
  have hstep3 : ∀ (B : Set (Fin n → ℝ)), MeasurableSet B →
      P ({ω | ω.1 = true} ∩ E ∩ (fun ω : Ω n => ω.2) ⁻¹' B) =
      (1 / 2 : ENNReal) * P (E ∩ (fun ω : Ω n => ω.2) ⁻¹' B) := by
    intro B hBm
    set A := E ∩ (fun ω : Ω n => ω.2) ⁻¹' B
    set A' := E ∩ Lvec ⁻¹' B
    have hA'_H : MeasurableSet[H_meas G q] A' := hEm.inter (hLvec_meas hBm)
    have hA'_k : MeasurableSet[F_inf G q k] A' := hhub_le _ hA'_H
    have hA'_amb : MeasurableSet A' := hinf_le _ hA'_k
    have hAA' : A =ᵐ[P] A' := by
      filter_upwards [hLvec_eq] with ω hω
      refine ⟨fun ⟨hE, hB⟩ => ⟨hE, ?_⟩, fun ⟨hE, hB⟩ => ⟨hE, ?_⟩⟩
      · show Lvec ω ∈ B; rw [hω hE]; exact hB
      · show ω.2 ∈ B; rw [← hω hE]; exact hB
    have hS_AA' : ({ω : Ω n | ω.1 = true} ∩ A) =ᵐ[P] ({ω : Ω n | ω.1 = true} ∩ A') := by
      filter_upwards [hAA'] with ω hω
      exact and_congr_right (fun _ => hω)
    have hind_int : Integrable indS P :=
      Integrable.of_bound
        (measurable_const.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const).aestronglyMeasurable
        1 (ae_of_all _ fun ω => by unfold indS; split_ifs <;> norm_num)
    have hreal : (P ({ω : Ω n | ω.1 = true} ∩ A')).toReal = (1 / 2 : ℝ) * (P A').toReal := by
      have h1 : ∫ ω in A', indS ω ∂P = (P ({ω : Ω n | ω.1 = true} ∩ A')).toReal := by
        have hind_eq : indS = Set.indicator {ω : Ω n | ω.1 = true} (fun _ => (1 : ℝ)) := by
          funext ω; unfold indS; by_cases h : ω.1 = true <;> simp [h]
        rw [hind_eq, setIntegral_indicator (measurableSet_eq_fun measurable_fst measurable_const)]
        simp [Measure.real_def, Set.inter_comm]
      have h2 : ∫ ω in A', indS ω ∂P = ∫ ω in A', P[indS | F_inf G q k] ω ∂P :=
        (setIntegral_condExp hinf_le hind_int hA'_k).symm
      have h3 : ∫ ω in A', P[indS | F_inf G q k] ω ∂P = ∫ _ω in A', (1 / 2 : ℝ) ∂P := by
        apply setIntegral_congr_ae hA'_amb
        filter_upwards [h_indiff k] with ω hω hmem
        exact hω hmem.1
      rw [← h1, h2, h3, setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
    rw [show {ω : Ω n | ω.1 = true} ∩ E ∩ (fun ω : Ω n => ω.2) ⁻¹' B = {ω | ω.1 = true} ∩ A by
      ext ω; simp [A, and_assoc]]
    rw [measure_congr hS_AA', measure_congr hAA']
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)), hreal, ENNReal.toReal_mul]
    norm_num
  -- Step 4
  rcases hEm with ⟨U, hU, hEU⟩
  set E₀ : Set (Fin n → ℝ) := (fullHist G q) ⁻¹' U
  have hE₀m : MeasurableSet E₀ :=
    (Measurable.of_eval fun s => Measurable.of_eval fun m => hact s m) hU
  have hE_eq : E = (fun ω : Ω n => ω.2) ⁻¹' E₀ := by rw [← hEU]; ext ω; rfl
  have hlaw_eq : ∀ (B : Set (Fin n → ℝ)), MeasurableSet B →
      sigLaw1 ν₀ (E₀ ∩ B) = sigLaw0 ν₀ (E₀ ∩ B) := by
    intro B hBm
    have h := hstep3 B hBm
    have hS1 : P ({ω : Ω n | ω.1 = true} ∩ E ∩ (fun ω : Ω n => ω.2) ⁻¹' B) =
        (1 / 2 : ENNReal) * sigLaw1 ν₀ (E₀ ∩ B) := by
      rw [hE_eq, hP_def]; unfold gameLaw
      have hset : ({ω : Ω n | ω.1 = true} ∩ (fun ω : Ω n => ω.2) ⁻¹' E₀ ∩ (fun ω : Ω n => ω.2) ⁻¹' B) =
          {true} ×ˢ (E₀ ∩ B) := by ext ω; simp [and_assoc]
      rw [hset]; simp [Measure.prod_prod]
    have hTot : P (E ∩ (fun ω : Ω n => ω.2) ⁻¹' B) =
        (1 / 2 : ENNReal) * sigLaw0 ν₀ (E₀ ∩ B) + (1 / 2 : ENNReal) * sigLaw1 ν₀ (E₀ ∩ B) := by
      rw [hE_eq, hP_def]; unfold gameLaw
      have hset : ((fun ω : Ω n => ω.2) ⁻¹' E₀ ∩ (fun ω : Ω n => ω.2) ⁻¹' B) =
          Set.univ ×ˢ (E₀ ∩ B) := by ext ω; simp
      rw [hset]; simp [Measure.prod_prod]
    rw [hS1, hTot, mul_add] at h
    have h2 := congr_arg ENNReal.toReal h
    have hhalf_ne : (1 / 2 : ENNReal) ≠ ⊤ := by simp
    have h2i_ne : (2⁻¹ : ENNReal) ≠ ⊤ := by simp
    simp only [ENNReal.toReal_add
      (ENNReal.mul_ne_top hhalf_ne (ENNReal.mul_ne_top hhalf_ne (measure_ne_top _ _)))
      (ENNReal.mul_ne_top hhalf_ne (ENNReal.mul_ne_top hhalf_ne (measure_ne_top _ _))),
      ENNReal.toReal_mul] at h2
    simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h2
    have htr : (sigLaw1 ν₀ (E₀ ∩ B)).toReal = (sigLaw0 ν₀ (E₀ ∩ B)).toReal := by linarith
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp htr
  have hm_sum : Measurable (fun x : Fin n → ℝ => ∑ i : Fin n, x i) :=
    Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i)
  have hpos0 : sigLaw0 ν₀ (E₀ ∩ {x : Fin n → ℝ | 0 < ∑ i : Fin n, x i}) = 0 := by
    set A := E₀ ∩ {x : Fin n → ℝ | 0 < ∑ i : Fin n, x i}
    have hAm : MeasurableSet A := hE₀m.inter (measurableSet_lt measurable_const hm_sum)
    have hmeas : ∫⁻ x in A, ENNReal.ofReal (Real.exp (∑ i : Fin n, x i)) ∂(sigLaw0 ν₀) =
        ∫⁻ _x in A, (1 : ENNReal) ∂(sigLaw0 ν₀) := by
      have h1 := hlaw_eq {x | 0 < ∑ i : Fin n, x i} (measurableSet_lt measurable_const hm_sum)
      unfold sigLaw1 at h1
      rw [withDensity_apply _ hAm] at h1
      rw [h1]; simp [A]
    have hadd : ∫⁻ x in A, (1 + ENNReal.ofReal (Real.exp (∑ i : Fin n, x i) - 1)) ∂(sigLaw0 ν₀) =
        ∫⁻ x in A, ENNReal.ofReal (Real.exp (∑ i : Fin n, x i)) ∂(sigLaw0 ν₀) := by
      apply setLIntegral_congr_fun hAm; intro x hx; dsimp only
      have he : 1 ≤ Real.exp (∑ i : Fin n, x i) := le_of_lt (Real.one_lt_exp_iff.mpr hx.2)
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by linarith)]; ring_nf
    rw [← hadd, lintegral_add_left measurable_const] at hmeas
    have hdiff_zero : ∫⁻ x in A, ENNReal.ofReal (Real.exp (∑ i : Fin n, x i) - 1) ∂(sigLaw0 ν₀) = 0 := by
      have : (∫⁻ _x in A, (1 : ENNReal) ∂(sigLaw0 ν₀)) +
          ∫⁻ x in A, ENNReal.ofReal (Real.exp (∑ i : Fin n, x i) - 1) ∂(sigLaw0 ν₀) =
          (∫⁻ _x in A, (1 : ENNReal) ∂(sigLaw0 ν₀)) + 0 := by rwa [add_zero]
      exact (ENNReal.add_right_inj (by simp)).mp this
    have hm_d : Measurable (fun x : Fin n → ℝ => ENNReal.ofReal (Real.exp (∑ i : Fin n, x i) - 1)) :=
      ENNReal.measurable_ofReal.comp ((Real.continuous_exp.measurable.comp hm_sum).sub measurable_const)
    have hnull : ((sigLaw0 ν₀).restrict A) A = 0 :=
      measure_mono_null (fun x hx => ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx.2))))
        (ae_iff.mp ((lintegral_eq_zero_iff hm_d).mp hdiff_zero))
    rwa [Measure.restrict_apply hAm, Set.inter_self] at hnull
  have hneg0 : sigLaw0 ν₀ (E₀ ∩ {x : Fin n → ℝ | ∑ i : Fin n, x i < 0}) = 0 := by
    set B := E₀ ∩ {x : Fin n → ℝ | ∑ i : Fin n, x i < 0}
    have hBm : MeasurableSet B := hE₀m.inter (measurableSet_lt hm_sum measurable_const)
    have hmeas : ∫⁻ x in B, ENNReal.ofReal (Real.exp (∑ i : Fin n, x i)) ∂(sigLaw0 ν₀) =
        ∫⁻ _x in B, (1 : ENNReal) ∂(sigLaw0 ν₀) := by
      have h1 := hlaw_eq {x | ∑ i : Fin n, x i < 0} (measurableSet_lt hm_sum measurable_const)
      unfold sigLaw1 at h1
      rw [withDensity_apply _ hBm] at h1
      rw [h1]; simp [B]
    have hadd : ∫⁻ x in B, (ENNReal.ofReal (Real.exp (∑ i : Fin n, x i)) +
        ENNReal.ofReal (1 - Real.exp (∑ i : Fin n, x i))) ∂(sigLaw0 ν₀) =
        ∫⁻ _x in B, (1 : ENNReal) ∂(sigLaw0 ν₀) := by
      apply setLIntegral_congr_fun hBm; intro x hx; dsimp only
      have he : Real.exp (∑ i : Fin n, x i) ≤ 1 := le_of_lt (Real.exp_lt_one_iff.mpr hx.2)
      rw [← ENNReal.ofReal_add (le_of_lt (Real.exp_pos _)) (by linarith)]; simp
    have hfin : (∫⁻ x in B, ENNReal.ofReal (Real.exp (∑ i : Fin n, x i)) ∂(sigLaw0 ν₀)) ≠ ⊤ := by
      rw [hmeas]; simp
    have hm_exp : Measurable (fun x : Fin n → ℝ => ENNReal.ofReal (Real.exp (∑ i : Fin n, x i))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hm_sum)
    rw [← hadd, lintegral_add_left hm_exp] at hmeas
    have hdiff_zero : ∫⁻ x in B, ENNReal.ofReal (1 - Real.exp (∑ i : Fin n, x i)) ∂(sigLaw0 ν₀) = 0 := by
      have : (∫⁻ x in B, ENNReal.ofReal (Real.exp (∑ i : Fin n, x i)) ∂(sigLaw0 ν₀)) +
          ∫⁻ x in B, ENNReal.ofReal (1 - Real.exp (∑ i : Fin n, x i)) ∂(sigLaw0 ν₀) =
          (∫⁻ x in B, ENNReal.ofReal (Real.exp (∑ i : Fin n, x i)) ∂(sigLaw0 ν₀)) + 0 := by
        rw [add_zero]; exact hmeas.symm
      exact (ENNReal.add_right_inj hfin).mp this
    have hm_d : Measurable (fun x : Fin n → ℝ => ENNReal.ofReal (1 - Real.exp (∑ i : Fin n, x i))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.sub (Real.continuous_exp.measurable.comp hm_sum))
    have hnull : ((sigLaw0 ν₀).restrict B) B = 0 :=
      measure_mono_null (fun x hx => ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr hx.2))))
        (ae_iff.mp ((lintegral_eq_zero_iff hm_d).mp hdiff_zero))
    rwa [Measure.restrict_apply hBm, Set.inter_self] at hnull
  have hzero0 : sigLaw0 ν₀ (E₀ ∩ {x : Fin n → ℝ | ∑ i : Fin n, x i = 0}) = 0 :=
    measure_mono_null Set.inter_subset_right (pi_sum_zero_null hn ν₀ hno)
  have hE₀_zero : sigLaw0 ν₀ E₀ = 0 := by
    have hcov : E₀ ⊆ (E₀ ∩ {x | 0 < ∑ i, x i}) ∪ (E₀ ∩ {x | ∑ i, x i < 0}) ∪
        (E₀ ∩ {x | ∑ i, x i = 0}) := by
      intro x hx
      rcases lt_trichotomy (∑ i : Fin n, x i) 0 with h | h | h
      · exact Or.inl (Or.inr ⟨hx, h⟩)
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl (Or.inl ⟨hx, h⟩)
    exact measure_mono_null hcov (measure_union_null (measure_union_null hpos0 hneg0) hzero0)
  have hE₀_one : sigLaw1 ν₀ E₀ = 0 := by
    simpa [hE₀_zero] using hlaw_eq Set.univ MeasurableSet.univ
  rw [hE_eq, hP_def]; unfold gameLaw
  have hset : (fun ω : Ω n => ω.2) ⁻¹' E₀ = Set.univ ×ˢ E₀ := by ext ω; simp
  rw [hset]; simp [Measure.prod_prod, hE₀_zero, hE₀_one]

/-! ## Concrete non-vacuous instance: `P_3` (`0 ↔ 1 ↔ 2`, hub `k = 1`, symmetric density on `[-1, 1]`) -/

/-- Undirected path graph `P_3` (**not** a complete graph; hub `1` observes `{0, 1, 2}`). -/
def pathP3 : Network 3 where
  nbrs
    | ⟨0, _⟩ => {0, 1}
    | ⟨1, _⟩ => {0, 1, 2}
    | ⟨2, _⟩ => {1, 2}
  self_loop i := by fin_cases i <;> decide

lemma pathP3_hub : pathP3.nbrs 1 = Finset.univ := by
  ext j; fin_cases j <;> simp [pathP3]

/-- Concrete Borel-measurable pure strategy on `P_3`. -/
def pathP3Strat : Strat pathP3 :=
  fun i t Li prev =>
    match t with
    | 0 => decide (0 ≤ Li)
    | t' + 1 =>
      if h : (1 : Fin 3) ∈ pathP3.nbrs i then
        prev ⟨t', Nat.lt_succ_self t'⟩ ⟨1, h⟩
      else
        prev ⟨t', Nat.lt_succ_self t'⟩ ⟨i, pathP3.self_loop i⟩

lemma pathP3Strat_meas : ∀ i t h, Measurable (fun x : ℝ => pathP3Strat i t x h) := by
  intro i t h
  cases t with
  | zero =>
    change Measurable (fun x : ℝ => decide (0 ≤ x))
    intro s _
    open Classical in
    have hset : (fun x : ℝ => decide (0 ≤ x)) ⁻¹' s =
        (if true ∈ s then Set.Ici (0 : ℝ) else (∅ : Set ℝ)) ∪
        (if false ∈ s then Set.Iio (0 : ℝ) else (∅ : Set ℝ)) := by
      ext x
      by_cases hx : 0 ≤ x
      · simp [hx]
      · simp [hx, lt_of_not_ge hx]
    open Classical in
    rw [hset]
    open Classical in
    apply MeasurableSet.union
    · by_cases ht : true ∈ s <;> simp [ht, measurableSet_Ici]
    · by_cases hf : false ∈ s <;> simp [hf, measurableSet_Iio]
  | succ t' =>
    exact measurable_const

/-- Normalization constant `Z = 2 * (exp (1/2) - exp (-1/2)) > 0`. -/
def normZ : ℝ := 2 * (Real.exp (1 / 2) - Real.exp (-1 / 2))

lemma normZ_pos : 0 < normZ := by
  unfold normZ
  have : Real.exp (-1 / 2) < Real.exp (1 / 2) := Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-- Symmetric non-atomic signal law on `[-1, 1]`: `dν₀(x) = Z⁻¹ exp(-x/2) dx`,
so `dν₁(x) = exp(x) dν₀(x) = Z⁻¹ exp(x/2) dx` (exact mirror image!). -/
def symLaw0 : Measure ℝ :=
  (volume.restrict (Set.Icc (-1 : ℝ) 1)).withDensity
    (fun x => ENNReal.ofReal ((normZ)⁻¹ * Real.exp (-x / 2)))

lemma integral_exp_half (a : ℝ) (ha : a = 1 / 2 ∨ a = -1 / 2) :
    ∫⁻ x in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal (Real.exp (a * x)) ∂volume =
      ENNReal.ofReal normZ := by
  have hint : ∫ x in (-1 : ℝ)..1, Real.exp (a * x) = normZ := by
    have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t : ℝ => a⁻¹ * Real.exp (a * t)) (Real.exp (a * x)) x := by
      intro x _
      have ha_ne : a ≠ 0 := by rcases ha with rfl | rfl <;> norm_num
      have h1 : HasDerivAt (fun t : ℝ => a * t) a x := by
        simpa using (hasDerivAt_id x).const_mul a
      have h2 := (Real.hasDerivAt_exp (a * x)).comp x h1
      have h3 := h2.const_mul a⁻¹
      exact h3.congr_deriv (by field_simp [ha_ne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    rcases ha with rfl | rfl <;> unfold normZ <;> ring_nf
  have hIcc : ∫ x in Set.Icc (-1 : ℝ) 1, Real.exp (a * x) ∂volume = normZ := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), hint]
  have hcont : IntegrableOn (fun x : ℝ => Real.exp (a * x)) (Set.Icc (-1 : ℝ) 1) volume :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hcont (ae_of_all _ fun x => le_of_lt (Real.exp_pos _)), hIcc]

lemma isProb_symLaw0 : IsProbabilityMeasure symLaw0 := by
  constructor
  unfold symLaw0
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have heq : (fun x : ℝ => ENNReal.ofReal ((normZ)⁻¹ * Real.exp (-x / 2))) =
      fun x => ENNReal.ofReal (normZ)⁻¹ * ENNReal.ofReal (Real.exp ((-1 / 2) * x)) := by
    funext x
    rw [ENNReal.ofReal_mul (le_of_lt (inv_pos.mpr normZ_pos))]
    congr 2; ring
  have hm_e : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp ((-1 / 2) * x))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  rw [heq, lintegral_const_mul _ hm_e]
  rw [integral_exp_half (-1 / 2) (Or.inr rfl), ← ENNReal.ofReal_mul (le_of_lt (inv_pos.mpr normZ_pos))]
  rw [inv_mul_cancel₀ (ne_of_gt normZ_pos), ENNReal.ofReal_one]

lemma symLaw0_noAtoms : ∀ x : ℝ, symLaw0 {x} = 0 := by
  intro x
  unfold symLaw0
  rw [withDensity_apply _ (measurableSet_singleton x)]
  have h0 : (volume.restrict (Set.Icc (-1 : ℝ) 1)) {x} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  simp [Measure.restrict_eq_zero.mpr h0]

lemma symLaw0_exp1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂symLaw0 = 1 := by
  unfold symLaw0
  have hm1 : Measurable (fun x : ℝ => ENNReal.ofReal ((normZ)⁻¹ * Real.exp (-x / 2))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (Real.continuous_exp.measurable.comp (measurable_neg.div_const 2)))
  have hm2 : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp x)) :=
    ENNReal.measurable_ofReal.comp Real.continuous_exp.measurable
  rw [lintegral_withDensity_eq_lintegral_mul _ hm1 hm2]
  have heq : ((fun x : ℝ => ENNReal.ofReal ((normZ)⁻¹ * Real.exp (-x / 2))) *
        fun x : ℝ => ENNReal.ofReal (Real.exp x)) =
      fun x => ENNReal.ofReal (normZ)⁻¹ * ENNReal.ofReal (Real.exp ((1 / 2) * x)) := by
    funext x
    dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (mul_nonneg (le_of_lt (inv_pos.mpr normZ_pos)) (le_of_lt (Real.exp_pos _)))]
    rw [← ENNReal.ofReal_mul (le_of_lt (inv_pos.mpr normZ_pos))]
    congr 1; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hm_e : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp ((1 / 2) * x))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  rw [heq, lintegral_const_mul _ hm_e]
  rw [integral_exp_half (1 / 2) (Or.inl rfl), ← ENNReal.ofReal_mul (le_of_lt (inv_pos.mpr normZ_pos))]
  rw [inv_mul_cancel₀ (ne_of_gt normZ_pos), ENNReal.ofReal_one]

/-- **Concrete non-vacuous instance of `hub_no_limit_indifference` on `P_3` (`0 ↔ 1 ↔ 2`, hub `k = 1`).** -/
theorem concrete_P3_hub_theorem (E : Set (Ω 3)) (hEm : MeasurableSet[H_meas pathP3 pathP3Strat] E)
    (h_indiff : ∀ j : Fin 3, ∀ᵐ ω ∂(gameLaw symLaw0),
      ω ∈ E → (gameLaw symLaw0)[indS | F_inf pathP3 pathP3Strat j] ω = (1 / 2 : ℝ)) :
    gameLaw symLaw0 E = 0 := by
  have : IsProbabilityMeasure symLaw0 := isProb_symLaw0
  exact hub_no_limit_indifference (by norm_num) pathP3 pathP3Strat pathP3Strat_meas 1 pathP3_hub
    symLaw0 symLaw0_noAtoms symLaw0_exp1 E hEm h_indiff

#print axioms hub_no_limit_indifference
#print axioms concrete_P3_hub_theorem

end MSTHubTheorem

/-! # Any finite observation network: a common event instead of a hub

The definitions above (`Network`, `Strat`, `action`, `gameLaw`, `F_inf`, `indS`) are used
unchanged. -/

open MeasureTheory Set Filter Topology

noncomputable section

namespace MSTHubTheorem

/-! ## The lemma: no network, no equilibrium -/

section Core

variable {Y : Type*} [MeasurableSpace Y]

/-- The law of (state, signals): a fair state, signals with law `m0` or `m1`. -/
def mix (m0 m1 : Measure Y) : Measure (Bool × Y) :=
  (1 / 2 : ENNReal) • (Measure.dirac false).prod m0 +
  (1 / 2 : ENNReal) • (Measure.dirac true).prod m1

/-- State indicator. -/
def stateInd (ω : Bool × Y) : ℝ := if ω.1 then 1 else 0

lemma measurable_stateInd : Measurable (stateInd (Y := Y)) :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    measurable_const measurable_const

variable (m0 m1 : Measure Y) [IsProbabilityMeasure m0] [IsProbabilityMeasure m1]

instance isProb_mix : IsProbabilityMeasure (mix m0 m1) := by
  constructor
  simp only [mix, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.add_halves 1

lemma integrable_mix {f : Bool × Y → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ ω, ‖f ω‖ ≤ C) :
    Integrable f (mix m0 m1) :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

lemma integral_mix {f : Bool × Y → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ ω, ‖f ω‖ ≤ C) :
    ∫ ω, f ω ∂(mix m0 m1)
      = (1 / 2) * ∫ y, f (false, y) ∂m0 + (1 / 2) * ∫ y, f (true, y) ∂m1 := by
  have h : ∀ (b : Bool) (m : Measure Y) [IsProbabilityMeasure m],
      Integrable f ((Measure.dirac b).prod m) ∧
      ∫ ω, f ω ∂((Measure.dirac b).prod m) = ∫ y, f (b, y) ∂m := by
    intro b m _
    refine ⟨Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC), ?_⟩
    rw [Measure.dirac_prod, integral_map measurable_prodMk_left.aemeasurable
      hf.aestronglyMeasurable]
  rw [mix, integral_add_measure ((h false m0).1.smul_measure (by simp))
    ((h true m1).1.smul_measure (by simp)), integral_smul_measure, integral_smul_measure,
    (h false m0).2, (h true m1).2]
  simp

lemma mix_snd (E0 : Set Y) (h0 : m0 E0 = 0) (h1 : m1 E0 = 0) :
    mix m0 m1 (Prod.snd ⁻¹' E0) = 0 := by
  have e : (Prod.snd ⁻¹' E0 : Set (Bool × Y)) = Set.univ ×ˢ E0 := by ext; simp
  rw [e]
  simp [mix, Measure.prod_prod, h0, h1]

/-- For bounded `g` known to an agent who is undecided on `E`, the two states give the same
integral of `g` over `E`. -/
lemma setIntegral_eq_of_undecided (F : MeasurableSpace (Bool × Y))
    (hF : F ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × Y)))
    (g : Y → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ y, ‖g y‖ ≤ C)
    (hgF : Measurable[F] (fun ω : Bool × Y => g ω.2))
    (E0 : Set Y) (hE0 : MeasurableSet E0)
    (E' : Set (Bool × Y)) (hE' : MeasurableSet[F] E')
    (hae : (Prod.snd ⁻¹' E0 : Set (Bool × Y)) =ᵐ[mix m0 m1] E')
    (hind : ∀ᵐ ω ∂(mix m0 m1), ω ∈ (Prod.snd ⁻¹' E0 : Set (Bool × Y)) →
      (mix m0 m1)[stateInd | F] ω = (1 / 2 : ℝ)) :
    ∫ y in E0, g y ∂m0 = ∫ y in E0, g y ∂m1 := by
  letI : MeasurableSpace (Bool × Y) := Prod.instMeasurableSpace
  set P := mix m0 m1 with hP
  set E : Set (Bool × Y) := Prod.snd ⁻¹' E0 with hE
  have hEm : MeasurableSet E := measurable_snd hE0
  have hS : Integrable (stateInd (Y := Y)) P :=
    integrable_mix m0 m1 measurable_stateInd (C := 1) fun ω => by
      unfold stateInd; split_ifs <;> simp
  have hgm : Measurable (fun ω : Bool × Y => g ω.2) := hg.comp measurable_snd
  have hC0 : ∀ ω : Bool × Y, ‖g ω.2‖ ≤ C := fun ω => hC _
  have hprod : Integrable ((fun ω : Bool × Y => g ω.2) * stateInd) P := by
    refine integrable_mix m0 m1 (hgm.mul measurable_stateInd) (C := C) fun ω => ?_
    have : 0 ≤ C := le_trans (norm_nonneg _) (hC0 ω)
    simp only [Pi.mul_apply, stateInd]
    split_ifs
    · simpa using hC0 ω
    · simpa using this
  have hpull := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := F)
    hgF.stronglyMeasurable hprod hS
  have h1 : ∫ ω in E', g ω.2 * stateInd ω ∂P = ∫ ω in E', g ω.2 * (1 / 2) ∂P := by
    calc ∫ ω in E', g ω.2 * stateInd ω ∂P
        = ∫ ω in E', (P[(fun ω : Bool × Y => g ω.2) * stateInd | F]) ω ∂P :=
          (setIntegral_condExp hF hprod hE').symm
      _ = ∫ ω in E', g ω.2 * (1 / 2) ∂P := by
          refine setIntegral_congr_ae (hF _ hE') ?_
          filter_upwards [hpull, hind, hae.mem_iff] with ω h2 h3 h4 hω
          rw [h2, Pi.mul_apply, h3 (h4.2 hω)]
  rw [← setIntegral_congr_set hae, ← setIntegral_congr_set hae, ← integral_indicator hEm,
    ← integral_indicator hEm] at h1
  have hC' : ∀ ω : Bool × Y, 0 ≤ C := fun ω => le_trans (norm_nonneg _) (hC0 ω)
  rw [integral_mix m0 m1 (f := E.indicator fun ω => g ω.2 * stateInd ω)
      ((hgm.mul measurable_stateInd).indicator hEm) (C := C),
    integral_mix m0 m1 (f := E.indicator fun ω => g ω.2 * (1 / 2))
      ((hgm.mul_const _).indicator hEm) (C := C)] at h1
  · have a : ∀ (b : Bool) (k : Y → ℝ),
        (fun y => E.indicator (fun ω : Bool × Y => k ω.2) (b, y)) = E0.indicator k := by
      intro b k; funext y; by_cases h : y ∈ E0 <;> simp [Set.indicator, hE, h]
    have e1 : (fun y => E.indicator (fun ω => g ω.2 * stateInd ω) (false, y)) = fun _ => 0 := by
      funext y; simp [stateInd, Set.indicator_apply]
    have e2 : (fun y => E.indicator (fun ω => g ω.2 * stateInd ω) (true, y))
        = E0.indicator g := by
      funext y; by_cases h : y ∈ E0 <;> simp [Set.indicator, hE, stateInd, h]
    rw [e1, e2, a false (fun y => g y * (1 / 2)), a true (fun y => g y * (1 / 2)),
      integral_zero, integral_indicator hE0, integral_indicator hE0, integral_indicator hE0,
      integral_mul_const, integral_mul_const] at h1
    linarith
  all_goals
    intro ω
    refine le_trans (norm_indicator_le_norm_self _ _) ?_
    have h0 := hC' ω
    have h2 := hC0 ω
    rw [norm_mul]
    refine le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_) h2
    first
      | (norm_num; done)
      | (unfold stateInd; split_ifs <;> simp)

/-- `x e^{-x} ≤ 1/e`. -/
lemma mul_exp_neg_le (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
  have h : x ≤ Real.exp (x - 1) := by
    have := Real.add_one_le_exp (x - 1); linarith
  have := mul_le_mul_of_nonneg_right h (Real.exp_pos (-x)).le
  rwa [← Real.exp_add, show x - 1 + -x = -1 by ring] at this

end Core

/-! ### Summing the own log likelihood ratios -/

section Sum

variable {Y : Type*} [MeasurableSpace Y] (m0 : Measure Y) [IsProbabilityMeasure m0]
  {n : ℕ} (ℓ : Fin n → Y → ℝ)

/-- **One agent.** If an undecided agent knows the own log likelihood ratio `ℓ` and the event,
then `ℓ` is integrable on the event and has the same integral there in both states. -/
lemma own_llr_identity (ℓ : Y → ℝ) (hℓ : Measurable ℓ)
    (m1 : Measure Y) [IsProbabilityMeasure m1]
    (hexp : ∫⁻ y, ENNReal.ofReal (Real.exp (ℓ y)) ∂m0 ≤ 1)
    (hmarg : ∀ (f : ℝ → ENNReal), Measurable f →
      ∫⁻ y, f (ℓ y) ∂m1 = ∫⁻ y, f (ℓ y) * ENNReal.ofReal (Real.exp (ℓ y)) ∂m0)
    (F : MeasurableSpace (Bool × Y))
    (hF : F ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × Y)))
    (hℓF : Measurable[F] (fun ω : Bool × Y => ℓ ω.2))
    (E0 : Set Y) (hE0 : MeasurableSet E0)
    (hknow : ∃ E', MeasurableSet[F] E' ∧
      (Prod.snd ⁻¹' E0 : Set (Bool × Y)) =ᵐ[mix m0 m1] E')
    (hind : ∀ᵐ ω ∂(mix m0 m1), ω ∈ (Prod.snd ⁻¹' E0 : Set (Bool × Y)) →
      (mix m0 m1)[stateInd | F] ω = (1 / 2 : ℝ)) :
    Integrable ℓ (m0.restrict E0) ∧ Integrable ℓ (m1.restrict E0) ∧
      ∫ y in E0, ℓ y ∂m0 = ∫ y in E0, ℓ y ∂m1 := by
  have hbdd : ∀ (φ : ℝ → ℝ), Measurable φ → ∀ C : ℝ, (∀ x, ‖φ x‖ ≤ C) →
      ∫ y in E0, φ (ℓ y) ∂m0 = ∫ y in E0, φ (ℓ y) ∂m1 := by
    intro φ hφ C hC
    obtain ⟨E', hE', hae⟩ := hknow
    exact setIntegral_eq_of_undecided m0 m1 F hF (fun y => φ (ℓ y)) (hφ.comp (hℓ)) C
      (fun y => hC _) (hφ.comp hℓF) E0 hE0 E' hE' hae hind
  -- integrability: the truncation and `x e^{-x} ≤ 1/e`
  have hbound : (∫⁻ y in E0, ENNReal.ofReal |ℓ y| ∂m0 ≠ ⊤) ∧
      (∫⁻ y in E0, ENNReal.ofReal |ℓ y| ∂m1 ≠ ⊤) := by
    set c : ENNReal := ENNReal.ofReal (Real.exp (-1)) with hc
    -- the two one-sided truncations
    let φn : ℕ → ℝ → ℝ := fun M x => if x < 0 then min (-x) M else 0
    let φp : ℕ → ℝ → ℝ := fun M x => if 0 < x then min x M else 0
    have hφn : ∀ M, Measurable (φn M) := fun M =>
      Measurable.ite measurableSet_Iio (measurable_neg.min measurable_const) measurable_const
    have hφp : ∀ M, Measurable (φp M) := fun M =>
      Measurable.ite measurableSet_Ioi (measurable_id.min measurable_const) measurable_const
    have n0 : ∀ M x, 0 ≤ φn M x := by
      intro M x; simp only [φn]; split_ifs
      · exact le_min (by linarith) (Nat.cast_nonneg _)
      · exact le_rfl
    have p0 : ∀ M x, 0 ≤ φp M x := by
      intro M x; simp only [φp]; split_ifs
      · exact le_min (by linarith) (Nat.cast_nonneg _)
      · exact le_rfl
    have nC : ∀ (M : ℕ) x, ‖φn M x‖ ≤ (M : ℝ) := by
      intro M x
      rw [Real.norm_of_nonneg (n0 M x)]; simp only [φn]; split_ifs
      · exact min_le_right _ _
      · exact Nat.cast_nonneg _
    have pC : ∀ (M : ℕ) x, ‖φp M x‖ ≤ (M : ℝ) := by
      intro M x
      rw [Real.norm_of_nonneg (p0 M x)]; simp only [φp]; split_ifs
      · exact min_le_right _ _
      · exact Nat.cast_nonneg _
    have swap : ∀ (φ : ℝ → ℝ), Measurable φ → (∀ x, 0 ≤ φ x) → ∀ C : ℝ, (∀ x, ‖φ x‖ ≤ C) →
        ∫⁻ y in E0, ENNReal.ofReal (φ (ℓ y)) ∂m0
          = ∫⁻ y in E0, ENNReal.ofReal (φ (ℓ y)) ∂m1 := by
      intro φ hφ h0 C hC
      have i : ∀ (m : Measure Y) [IsProbabilityMeasure m],
          ENNReal.ofReal (∫ y in E0, φ (ℓ y) ∂m)
            = ∫⁻ y in E0, ENNReal.ofReal (φ (ℓ y)) ∂m := by
        intro m _
        exact ofReal_integral_eq_lintegral_ofReal
          (Integrable.of_bound (hφ.comp (hℓ)).aestronglyMeasurable C
            (ae_of_all _ fun y => hC _)) (ae_of_all _ fun y => h0 _)
      rw [← i m0, ← i m1, hbdd φ hφ C hC]
    have hneg : ∀ M, ∫⁻ y, ENNReal.ofReal (φn M (ℓ y)) ∂m1 ≤ c := by
      intro M
      rw [hmarg (fun x => ENNReal.ofReal (φn M x)) (hφn M).ennreal_ofReal]
      refine le_trans (lintegral_mono (g := fun _ => c) fun y => ?_) (by simp)
      rw [← ENNReal.ofReal_mul (n0 _ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [φn]; split_ifs with h
      · have h1 := mul_exp_neg_le (-ℓ y)
        rw [neg_neg] at h1
        exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le) h1
      · rw [zero_mul]; exact (Real.exp_pos _).le
    have hpos : ∀ M, ∫⁻ y, ENNReal.ofReal (φp M (ℓ y)) ∂m0 ≤ c := by
      intro M
      have h1 : ∫⁻ y, ENNReal.ofReal (φp M (ℓ y)) ∂m0
          ≤ ∫⁻ y, c * ENNReal.ofReal (Real.exp (ℓ y)) ∂m0 := by
        refine lintegral_mono fun y => ?_
        rw [hc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [φp]; split_ifs with h
        · have h2 := mul_le_mul_of_nonneg_right (mul_exp_neg_le (ℓ y)) (Real.exp_pos (ℓ y)).le
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h2
          exact le_trans (min_le_left _ _) h2
        · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      rw [lintegral_const_mul _ (show Measurable fun y => ENNReal.ofReal (Real.exp (ℓ y)) from
        (Real.measurable_exp.comp (hℓ)).ennreal_ofReal)] at h1
      exact le_trans h1 (le_trans (mul_le_mul_right (hexp) c) (mul_one c).le)
    have key : ∀ (m : Measure Y),
        (∀ M, ∫⁻ y in E0, ENNReal.ofReal (φn M (ℓ y)) ∂m ≤ c) →
        (∀ M, ∫⁻ y in E0, ENNReal.ofReal (φp M (ℓ y)) ∂m ≤ c) →
        ∫⁻ y in E0, ENNReal.ofReal |ℓ y| ∂m ≠ ⊤ := by
      intro m hn hp
      have hmono : Monotone fun (M : ℕ) (y : Y) => ENNReal.ofReal (min |ℓ y| M) := by
        intro a b hab y
        exact ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.2 hab))
      have hsup : ∀ y, ⨆ M : ℕ, ENNReal.ofReal (min |ℓ y| M) = ENNReal.ofReal |ℓ y| := by
        intro y
        refine le_antisymm (iSup_le fun M => ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
        obtain ⟨M, hM⟩ := exists_nat_ge |ℓ y|
        exact le_iSup_of_le M (by rw [min_eq_left hM])
      have h : ∫⁻ y in E0, ENNReal.ofReal |ℓ y| ∂m ≤ c + c := by
        simp_rw [← hsup]
        rw [lintegral_iSup (f := fun (M : ℕ) (y : Y) => ENNReal.ofReal (min |ℓ y| M))
          (fun M => ((continuous_abs.measurable.comp (hℓ)).min measurable_const).ennreal_ofReal) hmono]
        refine iSup_le fun M => ?_
        have e : ∀ y, ENNReal.ofReal (min |ℓ y| M)
            = ENNReal.ofReal (φn M (ℓ y)) + ENNReal.ofReal (φp M (ℓ y)) := by
          intro y
          rcases lt_trichotomy (ℓ y) 0 with h | h | h
          · simp [φn, φp, h, not_lt.2 h.le, abs_of_neg h]
          · simp [φn, φp, h]
          · simp [φn, φp, h, not_lt.2 h.le, abs_of_pos h]
        simp_rw [e]
        rw [lintegral_add_left (f := fun y => ENNReal.ofReal (φn M (ℓ y)))
          ((hφn M).comp (hℓ)).ennreal_ofReal]
        exact add_le_add (hn M) (hp M)
      exact ne_top_of_le_ne_top (by simp [hc]) h
    constructor
    · refine key m0 (fun M => ?_) (fun M => le_trans (setLIntegral_le_lintegral _ _) (hpos M))
      rw [swap _ (hφn M) (n0 M) M (nC M)]
      exact le_trans (setLIntegral_le_lintegral _ _) (hneg M)
    · refine key m1 (fun M => le_trans (setLIntegral_le_lintegral _ _) (hneg M)) (fun M => ?_)
      rw [← swap _ (hφp M) (p0 M) M (pC M)]
      exact le_trans (setLIntegral_le_lintegral _ _) (hpos M)
  have hint : ∀ (m : Measure Y), (∫⁻ y in E0, ENNReal.ofReal |ℓ y| ∂m ≠ ⊤) →
      Integrable (ℓ) (m.restrict E0) := by
    intro m h
    refine ⟨(hℓ).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    exact lt_top_iff_ne_top.2 (by simpa only [Real.norm_eq_abs] using h)
  have hi0 := hint m0 hbound.1
  have hi1 := hint m1 hbound.2
  -- the identity holds for the log likelihood ratio itself
  have heq : ∫ y in E0, ℓ y ∂m0 = ∫ y in E0, ℓ y ∂m1 := by
    let t : ℕ → ℝ → ℝ := fun M x => max (-(M : ℝ)) (min x M)
    have ht : ∀ M, Measurable (t M) := fun M =>
      measurable_const.max (measurable_id.min measurable_const)
    have tC : ∀ (M : ℕ) x, ‖t M x‖ ≤ (M : ℝ) := by
      intro M x
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (neg_le_self (Nat.cast_nonneg _)) (min_le_right _ _)⟩
    have tle : ∀ (M : ℕ) x, ‖t M x‖ ≤ ‖x‖ := by
      intro M x
      have hM : (0:ℝ) ≤ M := Nat.cast_nonneg _
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
      refine ⟨le_trans ?_ (le_max_right (-(M:ℝ)) _) |>.trans le_rfl, max_le ?_ ?_⟩
      · exact le_min (neg_abs_le x) (le_trans (neg_nonpos.2 (abs_nonneg x)) hM)
      · exact le_trans (neg_nonpos.2 hM) (abs_nonneg x)
      · exact le_trans (min_le_left _ _) (le_abs_self x)
    have tlim : ∀ x : ℝ, Tendsto (fun M => t M x) atTop (𝓝 x) := by
      intro x
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨M0, hM0⟩ := exists_nat_ge |x|
      filter_upwards [eventually_ge_atTop M0] with M hM
      have h1 : |x| ≤ (M : ℝ) := le_trans hM0 (Nat.cast_le.2 hM)
      have h2 := abs_le.1 h1
      simp only [t]
      rw [min_eq_left h2.2, max_eq_right h2.1]
    have lim : ∀ (m : Measure Y), Integrable (ℓ) (m.restrict E0) →
        Tendsto (fun M => ∫ y in E0, t M (ℓ y) ∂m) atTop (𝓝 (∫ y in E0, ℓ y ∂m)) := by
      intro m hi
      exact tendsto_integral_of_dominated_convergence (fun y => ‖ℓ y‖)
        (fun M => ((ht M).comp (hℓ)).aestronglyMeasurable) hi.norm
        (fun M => ae_of_all _ fun y => tle M _) (ae_of_all _ fun y => tlim _)
    refine tendsto_nhds_unique (lim m0 hi0) ?_
    refine (lim m1 hi1).congr fun M => ?_
    exact (hbdd (t M) (ht M) M (tC M)).symm
  exact ⟨hi0, hi1, heq⟩

/-- **Lemma.** `ℓ j` is the log likelihood ratio of agent `j`'s own signal and `∑ j, ℓ j` that of
all signals together (this is conditional independence). If on the event `E0` every agent, who
knows `ℓ j`, knows the event up to null sets and gives the state probability one half, then the
log likelihood ratios add to zero almost surely on `E0`. -/
theorem sum_llr_eq_zero_on (hℓ : ∀ j, Measurable (ℓ j))
    (m1 : Measure Y) [IsProbabilityMeasure m1]
    (hm1 : m1 = m0.withDensity fun y => ENNReal.ofReal (Real.exp (∑ j, ℓ j y)))
    (hexp : ∀ j, ∫⁻ y, ENNReal.ofReal (Real.exp (ℓ j y)) ∂m0 ≤ 1)
    (hmarg : ∀ j (f : ℝ → ENNReal), Measurable f →
      ∫⁻ y, f (ℓ j y) ∂m1 = ∫⁻ y, f (ℓ j y) * ENNReal.ofReal (Real.exp (ℓ j y)) ∂m0)
    (F : Fin n → MeasurableSpace (Bool × Y))
    (hF : ∀ j, F j ≤ (inferInstance : MeasurableSpace (Bool × Y)))
    (hℓF : ∀ j, Measurable[F j] (fun ω : Bool × Y => ℓ j ω.2))
    (E0 : Set Y) (hE0 : MeasurableSet E0)
    (hknow : ∀ j, ∃ E', MeasurableSet[F j] E' ∧
      (Prod.snd ⁻¹' E0 : Set (Bool × Y)) =ᵐ[mix m0 m1] E')
    (hind : ∀ j, ∀ᵐ ω ∂(mix m0 m1), ω ∈ (Prod.snd ⁻¹' E0 : Set (Bool × Y)) →
      (mix m0 m1)[stateInd | F j] ω = (1 / 2 : ℝ)) :
    ∀ᵐ y ∂m0, y ∈ E0 → ∑ j, ℓ j y = 0 := by
  have one := fun j => own_llr_identity m0 (ℓ j) (hℓ j) m1 (hexp j) (hmarg j) (F j) (hF j)
    (hℓF j) E0 hE0 (hknow j) (hind j)
  have hi0 := fun j => (one j).1
  have hi1 := fun j => (one j).2.1
  have heq := fun j => (one j).2.2
  set T : Y → ℝ := fun y => ∑ j, ℓ j y with hT
  have hTm : Measurable T := Finset.measurable_sum _ fun j _ => hℓ j
  have hT0 : Integrable T (m0.restrict E0) := integrable_finsetSum _ fun j _ => hi0 j
  have hT1 : Integrable T (m1.restrict E0) := integrable_finsetSum _ fun j _ => hi1 j
  have hsum : ∫ y in E0, T y ∂m0 = ∫ y in E0, T y ∂m1 := by
    rw [integral_finsetSum _ fun j _ => hi0 j, integral_finsetSum _ fun j _ => hi1 j]
    exact Finset.sum_congr rfl fun j _ => heq j
  have hdens : Measurable fun y => ENNReal.ofReal (Real.exp (T y)) :=
    (Real.measurable_exp.comp hTm).ennreal_ofReal
  have hr : m1.restrict E0 = (m0.restrict E0).withDensity
      fun y => ENNReal.ofReal (Real.exp (T y)) := by
    rw [hm1, restrict_withDensity hE0]
  have hfin : ∀ᵐ y ∂(m0.restrict E0), ENNReal.ofReal (Real.exp (T y)) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hTe : Integrable (fun y => Real.exp (T y) * T y) (m0.restrict E0) := by
    have := (integrable_withDensity_iff_integrable_smul' hdens hfin).1 (hr ▸ hT1)
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul] using this
  have h1 : ∫ y in E0, T y ∂m1 = ∫ y in E0, Real.exp (T y) * T y ∂m0 := by
    rw [hr, integral_withDensity_eq_integral_toReal_smul hdens hfin]
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  have hnn : ∀ t : ℝ, 0 ≤ Real.exp t * t - t := by
    intro t
    have e : Real.exp t * t - t = t * (Real.exp t - 1) := by ring
    rw [e]
    rcases le_total 0 t with h | h
    · exact mul_nonneg h (sub_nonneg.2 (Real.one_le_exp h))
    · exact mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.2 (Real.exp_le_one_iff.2 h))
  have hz : ∫ y in E0, (Real.exp (T y) * T y - T y) ∂m0 = 0 := by
    rw [integral_sub hTe hT0, ← h1, ← hsum, sub_self]
  have h0 := (integral_eq_zero_iff_of_nonneg (fun y => hnn (T y)) (hTe.sub hT0)).1 hz
  refine (ae_restrict_iff' hE0).1 ?_
  filter_upwards [h0] with y hy
  have hy' : T y * (Real.exp (T y) - 1) = 0 := by
    have : Real.exp (T y) * T y - T y = 0 := hy
    linear_combination this
  rcases mul_eq_zero.1 hy' with h | h
  · exact h
  · exact Real.exp_eq_one_iff _ |>.1 (sub_eq_zero.1 h)

/-- **Lemma, second part.** If moreover the sum of the log likelihood ratios is zero with
probability zero, then the event has probability zero. -/
theorem event_null_of_undecided (hℓ : ∀ j, Measurable (ℓ j))
    (m1 : Measure Y) [IsProbabilityMeasure m1]
    (hm1 : m1 = m0.withDensity fun y => ENNReal.ofReal (Real.exp (∑ j, ℓ j y)))
    (hexp : ∀ j, ∫⁻ y, ENNReal.ofReal (Real.exp (ℓ j y)) ∂m0 ≤ 1)
    (hmarg : ∀ j (f : ℝ → ENNReal), Measurable f →
      ∫⁻ y, f (ℓ j y) ∂m1 = ∫⁻ y, f (ℓ j y) * ENNReal.ofReal (Real.exp (ℓ j y)) ∂m0)
    (F : Fin n → MeasurableSpace (Bool × Y))
    (hF : ∀ j, F j ≤ (inferInstance : MeasurableSpace (Bool × Y)))
    (hℓF : ∀ j, Measurable[F j] (fun ω : Bool × Y => ℓ j ω.2))
    (E0 : Set Y) (hE0 : MeasurableSet E0)
    (hknow : ∀ j, ∃ E', MeasurableSet[F j] E' ∧
      (Prod.snd ⁻¹' E0 : Set (Bool × Y)) =ᵐ[mix m0 m1] E')
    (hind : ∀ j, ∀ᵐ ω ∂(mix m0 m1), ω ∈ (Prod.snd ⁻¹' E0 : Set (Bool × Y)) →
      (mix m0 m1)[stateInd | F j] ω = (1 / 2 : ℝ))
    (hzero : m0 {y | ∑ j, ℓ j y = 0} = 0) :
    mix m0 m1 (Prod.snd ⁻¹' E0) = 0 := by
  have h := sum_llr_eq_zero_on m0 ℓ hℓ m1 hm1 hexp hmarg F hF hℓF E0 hE0 hknow hind
  have h0 : m0 E0 = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h, measure_eq_zero_iff_ae_notMem.1 hzero] with y h1 h2 hy
    exact h2 (h1 hy)
  refine mix_snd m0 m1 E0 h0 ?_
  rw [hm1]
  exact withDensity_absolutelyContinuous _ _ h0

end Sum
end MSTHubTheorem
end

open MeasureTheory Set Filter Topology

noncomputable section

namespace MSTHubTheorem

/-! ## The lemma for independent signals and independent private randomness -/

section Product

variable {n : ℕ} {X : Fin n → Type*} [∀ j, MeasurableSpace (X j)]
  (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
  (llr : ∀ j, X j → ℝ)

/-- Independent signals: a product of densities is the density of the product. -/
lemma pi_withDensity_exp (hm : ∀ j, Measurable (llr j))
    (hexp : ∀ j, ∫⁻ x, ENNReal.ofReal (Real.exp (llr j x)) ∂(μ j) = 1) :
    Measure.pi (fun j => (μ j).withDensity fun x => ENNReal.ofReal (Real.exp (llr j x)))
      = (Measure.pi μ).withDensity
          fun x => ENNReal.ofReal (Real.exp (∑ j, llr j (x j))) := by
  have hd : ∀ j, Measurable fun x => ENNReal.ofReal (Real.exp (llr j x)) := fun j =>
    (Real.measurable_exp.comp (hm j)).ennreal_ofReal
  have : ∀ j, IsProbabilityMeasure
      ((μ j).withDensity fun x => ENNReal.ofReal (Real.exp (llr j x))) := by
    intro j
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hexp j]
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have e : (Set.univ.pi s).indicator
        (fun x : (∀ j, X j) => ENNReal.ofReal (Real.exp (∑ j, llr j (x j))))
      = fun x => ∏ j, (s j).indicator (fun t => ENNReal.ofReal (Real.exp (llr j t))) (x j) := by
    funext x
    by_cases h : x ∈ Set.univ.pi s
    · rw [indicator_of_mem h, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun j _ => (Real.exp_pos _).le]
      exact Finset.prod_congr rfl fun j _ => (indicator_of_mem (h j (mem_univ _))
        (fun t => ENNReal.ofReal (Real.exp (llr j t)))).symm
    · rw [indicator_of_notMem h]
      simp only [mem_univ_pi, not_forall] at h
      obtain ⟨k, hk⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ k) (indicator_of_notMem hk _)).symm
  have hi : ∀ j, Measurable ((s j).indicator fun t => ENNReal.ofReal (Real.exp (llr j t))) :=
    fun j => (hd j).indicator (hs j)
  have hI : ProbabilityTheory.iIndepFun (fun (j : Fin n) (x : ∀ j, X j) =>
      (s j).indicator (fun t => ENNReal.ofReal (Real.exp (llr j t))) (x j)) (Measure.pi μ) :=
    ProbabilityTheory.iIndepFun_pi fun j => (hi j).aemeasurable
  rw [e, ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hI
    fun j => (hi j).comp (measurable_pi_apply j)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [(measurePreserving_eval μ j).lintegral_comp (hi j), lintegral_indicator (hs j),
    withDensity_apply _ (hs j)]

/-- If one log likelihood ratio has no atom, the sum of all has none at zero. -/
lemma pi_sum_llr_zero_null (hm : ∀ j, Measurable (llr j)) (k : Fin n)
    (hno : ∀ c : ℝ, μ k {x | llr k x = c} = 0) :
    Measure.pi μ {x | ∑ j, llr j (x j) = 0} = 0 := by
  cases n with
  | zero => exact k.elim0
  | succ m =>
    have hmp := measurePreserving_piFinSuccAbove μ k
    set e := MeasurableEquiv.piFinSuccAbove X k with he
    set S : Set (∀ j, X j) := {x | ∑ j, llr j (x j) = 0}
    have hSm : MeasurableSet S := measurableSet_eq_fun
      (Finset.measurable_sum _ fun j _ => (hm j).comp (measurable_pi_apply j)) measurable_const
    rw [← hmp.symm.measure_preimage hSm.nullMeasurableSet,
      Measure.prod_apply_symm (e.symm.measurable hSm)]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y => ?_)
    have hset : (fun x0 => (x0, y)) ⁻¹' (e.symm ⁻¹' S)
        = {x0 | llr k x0 = -∑ i : Fin m, llr (k.succAbove i) (y i)} := by
      ext x0
      simp only [mem_preimage, S, mem_ofPred_eq, he, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply]
      rw [Fin.sum_univ_succAbove _ k]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      constructor <;> intro h <;> linarith
    simp only [Pi.zero_apply]
    rw [hset, hno]

variable {Z : Type*} [MeasurableSpace Z] (κ : Measure Z) [IsProbabilityMeasure κ]

/-- Signals and private randomness under `S = false`. -/
abbrev law0 : Measure ((∀ j, X j) × Z) := (Measure.pi μ).prod κ

/-- Signals and private randomness under `S = true`: signal `j` has density `exp (llr j)`. -/
abbrev law1 : Measure ((∀ j, X j) × Z) :=
  (Measure.pi fun j => (μ j).withDensity fun x => ENNReal.ofReal (Real.exp (llr j x))).prod κ

lemma product_facts (hm : ∀ j, Measurable (llr j))
    (hexp : ∀ j, ∫⁻ x, ENNReal.ofReal (Real.exp (llr j x)) ∂(μ j) = 1) :
    IsProbabilityMeasure (law1 μ llr κ) ∧
    law1 μ llr κ = (law0 μ κ).withDensity
      (fun y => ENNReal.ofReal (Real.exp (∑ j, llr j (y.1 j)))) ∧
    (∀ j, ∫⁻ y, ENNReal.ofReal (Real.exp (llr j (y.1 j))) ∂(law0 μ κ) ≤ 1) ∧
    (∀ j (f : ℝ → ENNReal), Measurable f →
      ∫⁻ y, f (llr j (y.1 j)) ∂(law1 μ llr κ)
        = ∫⁻ y, f (llr j (y.1 j)) * ENNReal.ofReal (Real.exp (llr j (y.1 j))) ∂(law0 μ κ)) := by
  have hd : ∀ j, Measurable fun x => ENNReal.ofReal (Real.exp (llr j x)) := fun j =>
    (Real.measurable_exp.comp (hm j)).ennreal_ofReal
  have hp : ∀ j, IsProbabilityMeasure
      ((μ j).withDensity fun x => ENNReal.ofReal (Real.exp (llr j x))) := by
    intro j
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hexp j]
  have coord : ∀ (ν : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (ν j)] (j : Fin n)
      (g : X j → ENNReal), Measurable g →
      ∫⁻ y, g (y.1 j) ∂((Measure.pi ν).prod κ) = ∫⁻ x, g x ∂(ν j) := by
    intro ν _ j g hg
    have h := (measurePreserving_eval ν j).comp
      (measurePreserving_fst (μ := Measure.pi ν) (ν := κ))
    exact h.lintegral_comp hg
  refine ⟨by unfold law1; infer_instance, ?_, fun j => ?_, fun j f hf => ?_⟩
  · unfold law1 law0
    rw [pi_withDensity_exp μ llr hm hexp, prod_withDensity_left]
    exact (Real.measurable_exp.comp (Finset.measurable_sum _ fun j _ =>
      (hm j).comp (measurable_pi_apply j))).ennreal_ofReal
  · rw [coord μ j _ (hd j), hexp j]
  · have h1 := coord (fun j => (μ j).withDensity fun x => ENNReal.ofReal (Real.exp (llr j x))) j
      (fun x => f (llr j x)) (hf.comp (hm j))
    have h2 := coord μ j (fun x => f (llr j x) * ENNReal.ofReal (Real.exp (llr j x)))
      ((hf.comp (hm j)).mul (hd j))
    rw [h1, h2, lintegral_withDensity_eq_lintegral_mul _ (hd j)
      (g := fun x => f (llr j x)) (hf.comp (hm j))]
    exact lintegral_congr fun x => mul_comm _ _

/-- **Lemma for finitely many agents.** The state is fair; given the state the signals are
independent, signal `j` with law `μ j` or `(μ j).withDensity (exp ∘ llr j)` (any mutually
absolutely continuous pair); `κ` is private randomness. Agent `j`'s information `F j` contains the
own log likelihood ratio. `E0` is an event on signals and randomness which every agent knows (up to
null sets) and on which every posterior is one half. Then the log likelihood ratios add to zero. -/
theorem lemma_sum_llr_zero (hm : ∀ j, Measurable (llr j))
    (hexp : ∀ j, ∫⁻ x, ENNReal.ofReal (Real.exp (llr j x)) ∂(μ j) = 1)
    (F : Fin n → MeasurableSpace (Bool × ((∀ j, X j) × Z)))
    (hF : ∀ j, F j ≤ (inferInstance : MeasurableSpace (Bool × ((∀ j, X j) × Z))))
    (hown : ∀ j, Measurable[F j] (fun ω : Bool × ((∀ j, X j) × Z) => llr j (ω.2.1 j)))
    (E0 : Set ((∀ j, X j) × Z)) (hE0 : MeasurableSet E0)
    (hknow : ∀ j, ∃ E', MeasurableSet[F j] E' ∧
      (Prod.snd ⁻¹' E0 : Set (Bool × ((∀ j, X j) × Z))) =ᵐ[mix (law0 μ κ) (law1 μ llr κ)] E')
    (hind : ∀ j, ∀ᵐ ω ∂(mix (law0 μ κ) (law1 μ llr κ)),
      ω ∈ (Prod.snd ⁻¹' E0 : Set (Bool × ((∀ j, X j) × Z))) →
      (mix (law0 μ κ) (law1 μ llr κ))[stateInd | F j] ω = (1 / 2 : ℝ)) :
    (∀ᵐ y ∂(law0 μ κ), y ∈ E0 → ∑ j, llr j (y.1 j) = 0) ∧
    ((∃ k, ∀ c : ℝ, μ k {x | llr k x = c} = 0) →
      mix (law0 μ κ) (law1 μ llr κ) (Prod.snd ⁻¹' E0) = 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := product_facts μ llr κ hm hexp
  have hℓ : ∀ j, Measurable fun y : (∀ j, X j) × Z => llr j (y.1 j) := fun j =>
    (hm j).comp ((measurable_pi_apply j).comp measurable_fst)
  refine ⟨sum_llr_eq_zero_on (law0 μ κ) (fun j y => llr j (y.1 j)) hℓ (law1 μ llr κ) h2 h3 h4
      F hF hown E0 hE0 hknow hind, fun ⟨k, hk⟩ => ?_⟩
  refine event_null_of_undecided (law0 μ κ) (fun j y => llr j (y.1 j)) hℓ (law1 μ llr κ) h2 h3 h4
    F hF hown E0 hE0 hknow hind ?_
  have e : {y : (∀ j, X j) × Z | ∑ j, llr j (y.1 j) = 0}
      = {x : ∀ j, X j | ∑ j, llr j (x j) = 0} ×ˢ Set.univ := by ext; simp
  rw [e, law0, Measure.prod_prod, pi_sum_llr_zero_null μ llr hm k hk, zero_mul]

end Product

end MSTHubTheorem
end

open MeasureTheory Set Filter Topology

noncomputable section

namespace MSTHubTheorem

/-! ## Any finite observation network (pure strategies, definitions as above) -/

section Networks

variable {n : ℕ} (G : Network n) (q : Strat G) (ν₀ : Measure ℝ)

/-- What `j` has seen up to time `t` depends on the signals only. -/
lemma F_inf_le_signals (hq : ∀ i t h, Measurable (fun x : ℝ => q i t x h)) (j : Fin n) :
    F_inf G q j ≤ MeasurableSpace.comap (Prod.snd : Ω n → Fin n → ℝ) inferInstance := by
  refine iSup_le fun t => ?_
  have h : Measurable (fun L : Fin n → ℝ =>
      ((L j, fun s m => action G q L s.val m.val) : ℝ × NbrHist G j t)) :=
    (measurable_pi_apply j).prodMk (Measurable.of_eval fun s => Measurable.of_eval fun m =>
      action_measurable G q hq s.val m.val)
  rintro s ⟨u, hu, rfl⟩
  exact ⟨_, h hu, rfl⟩

/-- **Theorem (finite networks).** Any observation network, any Borel pure strategy profile, any
non-atomic signal law. If `E` is an event which every agent can determine from the own
observations (up to null sets) and on which everyone's limit belief is one half, then `P E = 0`. -/
theorem no_limit_indifference_of_common_event (hn : 0 < n)
    (hq : ∀ i t h, Measurable (fun x : ℝ => q i t x h))
    [IsProbabilityMeasure ν₀] (hno : ∀ x : ℝ, ν₀ {x} = 0)
    (hexp1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂ν₀ = 1)
    (E : Set (Ω n))
    (hknow : ∀ j : Fin n, ∃ E', MeasurableSet[F_inf G q j] E' ∧ E =ᵐ[gameLaw ν₀] E')
    (h_indiff : ∀ j : Fin n, ∀ᵐ ω ∂(gameLaw ν₀),
      ω ∈ E → (gameLaw ν₀)[indS | F_inf G q j] ω = (1 / 2 : ℝ)) :
    gameLaw ν₀ E = 0 := by
  have : IsProbabilityMeasure (sigLaw0 (n := n) ν₀) := by unfold sigLaw0; infer_instance
  have : IsProbabilityMeasure (sigLaw1 (n := n) ν₀) := isProb_sigLaw1 (n := n) ν₀ hexp1
  -- `E` is, up to a null set, an event on the signals
  obtain ⟨E1, hE1, hae1⟩ := hknow ⟨0, hn⟩
  obtain ⟨E0, hE0, hE01⟩ := F_inf_le_signals G q hq ⟨0, hn⟩ E1 hE1
  have hae : E =ᵐ[gameLaw ν₀] (Prod.snd ⁻¹' E0 : Set (Ω n)) := hE01 ▸ hae1
  have hlaw : gameLaw (n := n) ν₀ = mix (sigLaw0 ν₀) (sigLaw1 ν₀) := rfl
  have hfacts := product_facts (fun _ : Fin n => ν₀) (fun _ x => x) (Measure.dirac ())
    (fun _ => measurable_id) (fun _ => hexp1)
  have h1 : sigLaw1 (n := n) ν₀
      = Measure.pi fun _ : Fin n => ν₀.withDensity fun x => ENNReal.ofReal (Real.exp x) :=
    (pi_withDensity_exp (fun _ : Fin n => ν₀) (fun _ x => x) (fun _ => measurable_id)
      (fun _ => hexp1)).symm
  have hp : IsProbabilityMeasure (ν₀.withDensity fun x => ENNReal.ofReal (Real.exp x)) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hexp1]
  have coord : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (j : Fin n) (g : ℝ → ENNReal),
      Measurable g → ∫⁻ y, g (y j) ∂(Measure.pi fun _ : Fin n => ν) = ∫⁻ x, g x ∂ν :=
    fun ν _ j g hg => (measurePreserving_eval (fun _ : Fin n => ν) j).lintegral_comp hg
  have hd : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp x) :=
    Real.measurable_exp.ennreal_ofReal
  have key := event_null_of_undecided (sigLaw0 (n := n) ν₀) (fun j L => L j)
    (fun j => measurable_pi_apply j) (sigLaw1 ν₀) rfl
    (fun j => by
      unfold sigLaw0
      rw [coord ν₀ j _ hd, hexp1])
    (fun j f hf => by
      rw [h1]
      unfold sigLaw0
      rw [coord _ j f hf, coord ν₀ j (fun x => f x * ENNReal.ofReal (Real.exp x)) (hf.mul hd),
        lintegral_withDensity_eq_lintegral_mul _ hd hf]
      exact lintegral_congr fun x => mul_comm _ _)
    (fun j => F_inf G q j)
    (fun j => iSup_le fun t => (F_filt G q hq j).le t)
    (fun j => by
      have hle : F_t G q j 0 ≤ F_inf G q j := le_iSup (F_t G q j) 0
      have h : Measurable[F_t G q j 0] (fun ω : Ω n => ω.2 j) := by
        intro v hv
        exact ⟨Prod.fst ⁻¹' v, measurable_fst hv, rfl⟩
      exact h.mono hle le_rfl)
    E0 hE0
    (fun j => by
      obtain ⟨E', hE', h⟩ := hknow j
      exact ⟨E', hE', hae.symm.trans h⟩)
    (fun j => by
      filter_upwards [h_indiff j, hae.mem_iff] with ω h2 h3 hω
      exact h2 (h3.2 hω))
    (by
      have := pi_sum_zero_null hn ν₀ hno
      exact this)
  rw [measure_congr hae]
  exact key

/-! ### The conjecture, given the article's Theorems 5.1 and E.3 -/

/-- `C_j`: the actions which `j` takes infinitely often. -/
def actionSet (j : Fin n) (ω : Ω n) : Set Bool :=
  {a | ∃ᶠ t in atTop, action G q ω.2 t j = a}

/-- `B_∞^j`: the states which are most probable given all `j` ever learns. -/
def bestSet (j : Fin n) (ω : Ω n) : Set Bool :=
  {s | if s then (1 / 2 : ℝ) ≤ (gameLaw ν₀)[indS | F_inf G q j] ω
       else (gameLaw ν₀)[indS | F_inf G q j] ω ≤ (1 / 2 : ℝ)}

lemma bestSet_eq_univ_iff (j : Fin n) (ω : Ω n) :
    bestSet G q ν₀ j ω = univ ↔ (gameLaw ν₀)[indS | F_inf G q j] ω = (1 / 2 : ℝ) := by
  constructor
  · intro h
    have h1 : true ∈ bestSet G q ν₀ j ω := h ▸ mem_univ _
    have h0 : false ∈ bestSet G q ν₀ j ω := h ▸ mem_univ _
    exact le_antisymm h0 h1
  · intro h
    ext s
    cases s <;> simp [bestSet, h]

/-- An agent knows which actions he takes infinitely often. -/
lemma measurableSet_actionSet_univ (j : Fin n) :
    MeasurableSet[F_inf G q j] {ω : Ω n | actionSet G q j ω = univ} := by
  have h : ∀ t (a : Bool), MeasurableSet[F_inf G q j] {ω : Ω n | action G q ω.2 t j = a} := by
    intro t a
    have hle : F_t G q j (t + 1) ≤ F_inf G q j := le_iSup (F_t G q j) (t + 1)
    have hf : Measurable (fun p : ℝ × NbrHist G j (t + 1) =>
        p.2 ⟨t, Nat.lt_succ_self t⟩ ⟨j, G.self_loop j⟩) :=
      (measurable_pi_apply (⟨j, G.self_loop j⟩ : {u : Fin n // u ∈ G.nbrs j})).comp
        ((measurable_pi_apply (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1))).comp measurable_snd)
    exact hle _ ⟨_, hf (measurableSet_singleton a), rfl⟩
  have e : {ω : Ω n | actionSet G q j ω = univ}
      = ⋂ a : Bool, ⋂ N : ℕ, ⋃ t : ℕ, ⋃ _ : N ≤ t, {ω : Ω n | action G q ω.2 t j = a} := by
    ext ω
    simp only [mem_iInter, mem_iUnion, exists_prop, mem_ofPred_eq, actionSet,
      Set.eq_univ_iff_forall, frequently_atTop, ge_iff_le]
  rw [e]
  let : MeasurableSpace (Ω n) := F_inf G q j
  exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun N =>
    MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => h t a

/-- **The conjecture on finite networks.** `h51` is the conclusion of the article's Theorem 5.1
(all agents take the same actions infinitely often) and `hE3` that of Theorem E.3
(`B_∞^i = C_i`). Both are theorems of the article about equilibria on strongly connected networks;
they are hypotheses of this statement. `hE3` is proved below (`bestSet_eq_actionSet`). Conclusion: for every agent the
probability that both states stay optimal is zero. -/
theorem conjecture_given_agreement (hn : 0 < n)
    (hq : ∀ i t h, Measurable (fun x : ℝ => q i t x h))
    [IsProbabilityMeasure ν₀] (hno : ∀ x : ℝ, ν₀ {x} = 0)
    (hexp1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂ν₀ = 1)
    (h51 : ∀ i j : Fin n, ∀ᵐ ω ∂(gameLaw ν₀), actionSet G q i ω = actionSet G q j ω)
    (hE3 : ∀ j : Fin n, ∀ᵐ ω ∂(gameLaw ν₀), bestSet G q ν₀ j ω = actionSet G q j ω)
    (i : Fin n) :
    gameLaw ν₀ {ω | bestSet G q ν₀ i ω = univ} = 0 := by
  have hC : gameLaw ν₀ {ω | actionSet G q i ω = univ} = 0 := by
    refine no_limit_indifference_of_common_event G q ν₀ hn hq hno hexp1 _ (fun j => ?_)
      (fun j => ?_)
    · refine ⟨_, measurableSet_actionSet_univ G q j, ?_⟩
      filter_upwards [h51 i j] with ω h
      exact iff_of_eq (congrArg (· = univ) h)
    · filter_upwards [h51 i j, hE3 j] with ω h1 h2 hω
      refine (bestSet_eq_univ_iff G q ν₀ j ω).1 ?_
      rw [h2, ← h1]; exact hω
  rw [← hC]
  refine measure_congr ?_
  filter_upwards [hE3 i] with ω h
  exact iff_of_eq (congrArg (· = univ) h)

/-- **Consequence.** Under the same hypotheses there is almost surely one action which every agent
takes from some time on. -/
theorem common_limit_action (hn : 0 < n)
    (hq : ∀ i t h, Measurable (fun x : ℝ => q i t x h))
    [IsProbabilityMeasure ν₀] (hno : ∀ x : ℝ, ν₀ {x} = 0)
    (hexp1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂ν₀ = 1)
    (h51 : ∀ i j : Fin n, ∀ᵐ ω ∂(gameLaw ν₀), actionSet G q i ω = actionSet G q j ω)
    (hE3 : ∀ j : Fin n, ∀ᵐ ω ∂(gameLaw ν₀), bestSet G q ν₀ j ω = actionSet G q j ω) :
    ∀ᵐ ω ∂(gameLaw ν₀), ∃ a : Bool, ∀ i : Fin n, ∀ᶠ t in atTop, action G q ω.2 t i = a := by
  set i0 : Fin n := ⟨0, hn⟩
  have h0 := conjecture_given_agreement G q ν₀ hn hq hno hexp1 h51 hE3 i0
  have h1 : ∀ᵐ ω ∂(gameLaw ν₀), ∀ i, actionSet G q i0 ω = actionSet G q i ω :=
    ae_all_iff.2 (h51 i0)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, hE3 i0, h1] with ω hn0 h3 h
  have hne : actionSet G q i0 ω ≠ univ := fun hu => hn0 (show bestSet G q ν₀ i0 ω = univ by
    rw [h3, hu])
  obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem _).1 hne
  refine ⟨!b, fun i => ?_⟩
  rw [h i] at hb
  simp only [actionSet, mem_ofPred_eq, not_frequently] at hb
  filter_upwards [hb] with t ht
  revert ht
  cases action G q ω.2 t i <;> cases b <;> simp

end Networks

/-! ## Mixed strategies: independent private randomness -/

section Mixed

variable {n : ℕ} (G : Network n) {R : Type*} [MeasurableSpace R]

/-- A strategy which may use private randomness `r`. -/
def MixedStrat : Type _ := ∀ (i : Fin n) (t : ℕ), ℝ → R → NbrHist G i t → Bool

/-- The actions for signals `L` and private draws `r`: the pure strategy profile with these draws. -/
def mixedAction (q : MixedStrat G (R := R)) (p : (Fin n → ℝ) × (Fin n → R)) :
    ℕ → Fin n → Bool :=
  action G (fun i t x h => q i t x (p.2 i) h) p.1

lemma mixedAction_measurable (q : MixedStrat G (R := R))
    (hq : ∀ i t h, Measurable (fun z : ℝ × R => q i t z.1 z.2 h)) :
    ∀ t i, Measurable (fun p : (Fin n → ℝ) × (Fin n → R) => mixedAction G q p t i) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro i
    have hfn : (fun p : (Fin n → ℝ) × (Fin n → R) => mixedAction G q p t i) =
        fun p => q i t (p.1 i) (p.2 i) (fun s m => mixedAction G q p s.val m.val) := by
      funext p; exact action.eq_1 (n := n) _ _ _ _ _
    rw [hfn]
    have hpair : Measurable (fun z : (ℝ × R) × NbrHist G i t => q i t z.1.1 z.1.2 z.2) := by
      intro s hs
      have : (fun z : (ℝ × R) × NbrHist G i t => q i t z.1.1 z.1.2 z.2) ⁻¹' s =
          ⋃ h : NbrHist G i t, ((fun x : ℝ × R => q i t x.1 x.2 h) ⁻¹' s) ×ˢ {h} := by
        ext ⟨x, h'⟩; simp
      rw [this]
      exact MeasurableSet.iUnion (fun h => (hq i t h hs).prod (measurableSet_singleton h))
    exact hpair.comp ((((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)).prodMk
      (Measurable.of_eval fun s => Measurable.of_eval fun m => ih s.val s.isLt m.val))

/-- What `j` knows at the end: own signal, own draw and all actions observed. -/
@[instance_reducible]
def mixedInfo (q : MixedStrat G (R := R)) (j : Fin n) :
    MeasurableSpace (Bool × ((Fin n → ℝ) × (Fin n → R))) :=
  ⨆ t : ℕ, MeasurableSpace.comap (fun ω : Bool × ((Fin n → ℝ) × (Fin n → R)) =>
    (((ω.2.1 j, ω.2.2 j), fun s m => mixedAction G q ω.2 s.val m.val) :
      (ℝ × R) × NbrHist G j t)) inferInstance

/-- **Theorem (finite networks, mixed strategies).** As above, with any law `κ` of the private
draws which is independent of the state and the signals. -/
theorem no_limit_indifference_mixed (hn : 0 < n) (q : MixedStrat G (R := R))
    (hq : ∀ i t h, Measurable (fun z : ℝ × R => q i t z.1 z.2 h))
    (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀] (hno : ∀ x : ℝ, ν₀ {x} = 0)
    (hexp1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂ν₀ = 1)
    (κ : Measure (Fin n → R)) [IsProbabilityMeasure κ]
    (E0 : Set ((Fin n → ℝ) × (Fin n → R))) (hE0 : MeasurableSet E0) :
    let P := mix (law0 (fun _ : Fin n => ν₀) κ) (law1 (fun _ : Fin n => ν₀) (fun _ x => x) κ)
    (∀ j, ∃ E', MeasurableSet[mixedInfo G q j] E' ∧ (Prod.snd ⁻¹' E0) =ᵐ[P] E') →
    (∀ j, ∀ᵐ ω ∂P, ω ∈ Prod.snd ⁻¹' E0 → P[stateInd | mixedInfo G q j] ω = (1 / 2 : ℝ)) →
    P (Prod.snd ⁻¹' E0) = 0 := by
  intro P hknow hind
  refine (lemma_sum_llr_zero (fun _ : Fin n => ν₀) (fun _ x => x) κ (fun _ => measurable_id)
    (fun _ => hexp1) (mixedInfo G q) (fun j => ?_) (fun j => ?_) E0 hE0 hknow hind).2
    ⟨⟨0, hn⟩, fun c => hno c⟩
  · refine iSup_le fun t => ?_
    refine Measurable.comap_le ?_
    refine (Measurable.prodMk ?_ ?_).prodMk ?_
    · exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
    · exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
    · exact Measurable.of_eval fun s => Measurable.of_eval fun m =>
        (mixedAction_measurable G q hq s.val m.val).comp measurable_snd
  · have hle : MeasurableSpace.comap (fun ω : Bool × ((Fin n → ℝ) × (Fin n → R)) =>
        (((ω.2.1 j, ω.2.2 j), fun s m => mixedAction G q ω.2 s.val m.val) :
          (ℝ × R) × NbrHist G j 0)) inferInstance ≤ mixedInfo G q j :=
      le_iSup (fun t => MeasurableSpace.comap (fun ω : Bool × ((Fin n → ℝ) × (Fin n → R)) =>
        (((ω.2.1 j, ω.2.2 j), fun s m => mixedAction G q ω.2 s.val m.val) :
          (ℝ × R) × NbrHist G j t)) inferInstance) 0
    refine Measurable.mono ?_ hle le_rfl
    intro v hv
    exact ⟨(fun p => p.1.1) ⁻¹' v, (measurable_fst.comp measurable_fst) hv, rfl⟩

/-- `C_j` with private randomness. -/
def mixedActionSet (q : MixedStrat G (R := R)) (j : Fin n)
    (ω : Bool × ((Fin n → ℝ) × (Fin n → R))) : Set Bool :=
  {a | ∃ᶠ t in atTop, mixedAction G q ω.2 t j = a}

/-- **The conjecture on finite networks with mixed strategies.** `h51` is the conclusion of the
article's Theorem 5.1 and `hE3` the part of Theorem E.3 used here (both states stay most probable
exactly if both actions are taken infinitely often); both are hypotheses of this statement, and
`hE3` is proved below (`conjecture_mixed_of_equilibrium`). Conclusion: the limit
belief of agent `i` equals one half with probability zero. -/
theorem conjecture_mixed_given_agreement (hn : 0 < n) (q : MixedStrat G (R := R))
    (hq : ∀ i t h, Measurable (fun z : ℝ × R => q i t z.1 z.2 h))
    (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀] (hno : ∀ x : ℝ, ν₀ {x} = 0)
    (hexp1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂ν₀ = 1)
    (κ : Measure (Fin n → R)) [IsProbabilityMeasure κ] :
    let P := mix (law0 (fun _ : Fin n => ν₀) κ) (law1 (fun _ : Fin n => ν₀) (fun _ x => x) κ)
    (∀ i j, ∀ᵐ ω ∂P, mixedActionSet G q i ω = mixedActionSet G q j ω) →
    (∀ j, ∀ᵐ ω ∂P, (P[stateInd | mixedInfo G q j] ω = (1 / 2 : ℝ) ↔
      mixedActionSet G q j ω = univ)) →
    ∀ i, P {ω | P[stateInd | mixedInfo G q i] ω = (1 / 2 : ℝ)} = 0 := by
  intro P h51 hE3 i
  have hm : ∀ j, MeasurableSet[mixedInfo G q j] {ω | mixedActionSet G q j ω = univ} := by
    intro j
    have h : ∀ t (a : Bool), MeasurableSet[mixedInfo G q j]
        {ω : Bool × ((Fin n → ℝ) × (Fin n → R)) | mixedAction G q ω.2 t j = a} := by
      intro t a
      have hle : MeasurableSpace.comap (fun ω : Bool × ((Fin n → ℝ) × (Fin n → R)) =>
          (((ω.2.1 j, ω.2.2 j), fun s m => mixedAction G q ω.2 s.val m.val) :
            (ℝ × R) × NbrHist G j (t + 1))) inferInstance ≤ mixedInfo G q j :=
        le_iSup (fun t => MeasurableSpace.comap (fun ω : Bool × ((Fin n → ℝ) × (Fin n → R)) =>
          (((ω.2.1 j, ω.2.2 j), fun s m => mixedAction G q ω.2 s.val m.val) :
            (ℝ × R) × NbrHist G j t)) inferInstance) (t + 1)
      have hf : Measurable (fun p : (ℝ × R) × NbrHist G j (t + 1) =>
          p.2 ⟨t, Nat.lt_succ_self t⟩ ⟨j, G.self_loop j⟩) :=
        (measurable_pi_apply (⟨j, G.self_loop j⟩ : {u : Fin n // u ∈ G.nbrs j})).comp
          ((measurable_pi_apply (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1))).comp measurable_snd)
      exact hle _ ⟨_, hf (measurableSet_singleton a), rfl⟩
    have e : {ω : Bool × ((Fin n → ℝ) × (Fin n → R)) | mixedActionSet G q j ω = univ}
        = ⋂ a : Bool, ⋂ N : ℕ, ⋃ t : ℕ, ⋃ _ : N ≤ t, {ω | mixedAction G q ω.2 t j = a} := by
      ext ω
      simp only [mem_iInter, mem_iUnion, exists_prop, mem_ofPred_eq, mixedActionSet,
        Set.eq_univ_iff_forall, frequently_atTop, ge_iff_le]
    rw [e]
    let : MeasurableSpace (Bool × ((Fin n → ℝ) × (Fin n → R))) := mixedInfo G q j
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun N =>
      MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => h t a
  set E0 : Set ((Fin n → ℝ) × (Fin n → R)) :=
    {p | {a | ∃ᶠ t in atTop, mixedAction G q p t i = a} = univ} with hE0def
  have hE0 : MeasurableSet E0 := by
    have e : E0 = ⋂ a : Bool, ⋂ N : ℕ, ⋃ t : ℕ, ⋃ _ : N ≤ t,
        {p | mixedAction G q p t i = a} := by
      ext p
      simp only [hE0def, mem_iInter, mem_iUnion, exists_prop, mem_ofPred_eq,
        Set.eq_univ_iff_forall, frequently_atTop, ge_iff_le]
    rw [e]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun N =>
      MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ =>
        mixedAction_measurable G q hq t i (measurableSet_singleton a)
  have hC : P (Prod.snd ⁻¹' E0) = 0 := by
    refine no_limit_indifference_mixed G hn q hq ν₀ hno hexp1 κ E0 hE0 (fun j => ?_) (fun j => ?_)
    · refine ⟨_, hm j, ?_⟩
      filter_upwards [h51 i j] with ω h
      exact iff_of_eq (congrArg (· = univ) h)
    · filter_upwards [h51 i j, hE3 j] with ω h1 h2 hω
      exact h2.2 (h1 ▸ hω)
  rw [← hC]
  refine measure_congr ?_
  filter_upwards [hE3 i] with ω h
  exact h

end Mixed

/-! ## Example: a ring of three with one-way observation -/

section Ring

/-- Agent `i` observes itself and agent `i + 1`; nobody observes everybody. -/
def ring3 : Network 3 where
  nbrs i := {i, i + 1}
  self_loop i := by simp

lemma ring3_no_hub : ∀ k : Fin 3, ring3.nbrs k ≠ Finset.univ := by
  intro k
  fin_cases k <;> decide

/-- Start with the sign of the own log likelihood ratio, then copy the neighbour unless the own
signal is stronger than 1/2. -/
def ringStrat : Strat ring3 := fun i t x h =>
  if ht : 0 < t then
    if 1 / 2 < |x| then decide (0 < x)
    else h ⟨t - 1, Nat.sub_lt ht one_pos⟩ ⟨i + 1, by simp [ring3]⟩
  else decide (0 < x)

lemma ringStrat_meas : ∀ i t h, Measurable (fun x : ℝ => ringStrat i t x h) := by
  intro i t h
  have hd : Measurable (fun x : ℝ => decide (0 < x)) := by
    refine measurable_to_countable' fun b => ?_
    cases b
    · have : (fun x : ℝ => decide (0 < x)) ⁻¹' {false} = Iic 0 := by ext; simp
      rw [this]; exact measurableSet_Iic
    · have : (fun x : ℝ => decide (0 < x)) ⁻¹' {true} = Ioi 0 := by ext; simp
      rw [this]; exact measurableSet_Ioi
  unfold ringStrat
  split_ifs with ht
  · exact Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable) hd
      measurable_const
  · exact hd

/-- The hypotheses on the network, the strategies and the signal law of the theorem are met by the
ring, `ringStrat` and the law `symLaw0` of the earlier file; the theorem then applies to every
common event. -/
theorem ring3_instance (E : Set (Ω 3))
    (hknow : ∀ j : Fin 3, ∃ E', MeasurableSet[F_inf ring3 ringStrat j] E' ∧
      E =ᵐ[gameLaw symLaw0] E')
    (h_indiff : ∀ j : Fin 3, ∀ᵐ ω ∂(gameLaw symLaw0),
      ω ∈ E → (gameLaw symLaw0)[indS | F_inf ring3 ringStrat j] ω = (1 / 2 : ℝ)) :
    gameLaw symLaw0 E = 0 :=
  have := isProb_symLaw0
  no_limit_indifference_of_common_event ring3 ringStrat symLaw0 (by norm_num) ringStrat_meas
    symLaw0_noAtoms symLaw0_exp1 E hknow h_indiff

end Ring

end MSTHubTheorem
end

#print axioms MSTHubTheorem.lemma_sum_llr_zero
#print axioms MSTHubTheorem.no_limit_indifference_of_common_event
#print axioms MSTHubTheorem.conjecture_given_agreement
#print axioms MSTHubTheorem.common_limit_action
#print axioms MSTHubTheorem.no_limit_indifference_mixed
#print axioms MSTHubTheorem.ring3_instance

open MeasureTheory Set Filter Topology ProbabilityTheory

noncomputable section

namespace MSTHubTheorem

/-! ## Countably many agents: the strong law in place of the finite sum -/

section Infinite

variable (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀]
  {Z : Type*} [MeasurableSpace Z] (κ : Measure Z) [IsProbabilityMeasure κ]

/-- The law of one signal (as a log likelihood ratio) under `S = true`. -/
abbrev tilt : Measure ℝ := ν₀.withDensity fun x => ENNReal.ofReal (Real.exp x)

/-- Signals of countably many agents and private randomness under `S = false`. -/
abbrev inf0 : Measure ((ℕ → ℝ) × Z) := (Measure.infinitePi fun _ : ℕ => ν₀).prod κ

/-- The same under `S = true`. -/
abbrev inf1 : Measure ((ℕ → ℝ) × Z) := (Measure.infinitePi fun _ : ℕ => tilt ν₀).prod κ

lemma isProb_tilt (hexp1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂ν₀ = 1) :
    IsProbabilityMeasure (tilt ν₀) := by
  constructor
  rw [tilt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hexp1]

/-- A strong law for the signals: averages of an integrable function of the own signals converge
in mean, hence on every event. -/
lemma tendsto_setIntegral_average (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (φ : ℝ → ℝ) (hφ : Measurable φ) (hi : Integrable φ ν) (E0 : Set ((ℕ → ℝ) × Z)) :
    Tendsto (fun N : ℕ => ∫ y in E0, (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, φ (y.1 j)
        ∂((Measure.infinitePi fun _ : ℕ => ν).prod κ)) atTop
      (𝓝 ((∫ x, φ x ∂ν) * (((Measure.infinitePi fun _ : ℕ => ν).prod κ).real E0))) := by
  set π := Measure.infinitePi fun _ : ℕ => ν with hπ
  set X : ℕ → (ℕ → ℝ) → ℝ := fun j x => φ (x j) with hX
  have hev : ∀ j, MeasurePreserving (fun x : ℕ → ℝ => x j) π ν := fun j =>
    measurePreserving_eval_infinitePi (fun _ : ℕ => ν) j
  have hmem : MemLp (X 0) 1 π := (memLp_one_iff_integrable.2 hi).comp_measurePreserving (hev 0)
  have hindep : Pairwise fun i j => X i ⟂ᵢ[π] X j := by
    have h : iIndepFun X π := iIndepFun_infinitePi (P := fun _ : ℕ => ν) fun _ => hφ
    exact fun i j hij => h.indepFun hij
  have hident : ∀ j, IdentDistrib (X j) (X 0) π π := by
    intro j
    have h : ∀ k, IdentDistrib (X k) φ π ν := fun k =>
      ⟨(hφ.comp (measurable_pi_apply k)).aemeasurable, hφ.aemeasurable, by
        rw [show X k = φ ∘ (fun x : ℕ → ℝ => x k) from rfl,
          ← Measure.map_map hφ (measurable_pi_apply k), (hev k).map_eq]⟩
    exact (h j).trans (h 0).symm
  have hlim := strong_law_Lp (μ := π) le_rfl ENNReal.one_ne_top X hmem hindep hident
  have hmean : π[X 0] = ∫ x, φ x ∂ν := by
    rw [← (hev 0).map_eq, integral_map (measurable_pi_apply 0).aemeasurable
      hφ.aestronglyMeasurable]
  rw [hmean] at hlim
  set c := ∫ x, φ x ∂ν
  set A : ℕ → (ℕ → ℝ) × Z → ℝ := fun N y => (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, φ (y.1 j)
  have hAi : ∀ N, Integrable (A N) (π.prod κ) := by
    intro N
    have h1 : ∀ j, Integrable (fun y : (ℕ → ℝ) × Z => φ (y.1 j)) (π.prod κ) := by
      intro j
      have h' : Integrable (fun x : ℕ → ℝ => φ (x j)) π :=
        (hev j).integrable_comp_of_integrable hi
      exact h'.comp_fst κ
    exact (integrable_finsetSum (Finset.range N) fun j _ => h1 j).const_mul ((N : ℝ)⁻¹)
  have hL : Tendsto (fun N => eLpNorm (A N - fun _ => c) 1 (π.prod κ)) atTop (𝓝 0) := by
    refine hlim.congr fun N => ?_
    have hsm : Measurable fun x : ℕ → ℝ => ∑ j ∈ Finset.range N, φ (x j) :=
      Finset.measurable_sum (Finset.range N) fun j _ => hφ.comp (measurable_pi_apply j)
    have hm : AEStronglyMeasurable
        (fun x : ℕ → ℝ => (N : ℝ)⁻¹ • (∑ j ∈ Finset.range N, X j x) - c) π :=
      ((hsm.const_mul ((N : ℝ)⁻¹)).sub_const c).aestronglyMeasurable
    rw [← eLpNorm_comp_measurePreserving hm (measurePreserving_fst (μ := π) (ν := κ))]
    rfl
  have h := tendsto_setIntegral_of_L1' (μ := π.prod κ) (fun _ => c)
    (Eventually.of_forall hAi) hL E0
  rwa [setIntegral_const, smul_eq_mul, mul_comm] at h

end Infinite

/-! ### Two inequalities which give the two states different means -/

section Means

variable (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀]

private lemma pos_of_nonneg_of_ne (hno : ∀ x : ℝ, ν₀ {x} = 0) (h : ℝ → ℝ)
    (h0 : ∀ x, 0 ≤ h x) (hne : ∀ x, x ≠ 0 → h x ≠ 0) (hi : Integrable h ν₀) :
    0 < ∫ x, h x ∂ν₀ := by
  refine lt_of_le_of_ne (integral_nonneg h0) fun e => ?_
  have h1 := (integral_eq_zero_iff_of_nonneg h0 hi).1 e.symm
  have h2 : ∀ᵐ x ∂ν₀, x ≠ 0 := by
    rw [ae_iff]
    have : {x : ℝ | ¬ x ≠ 0} = {0} := by ext; simp
    rw [this]; exact hno 0
  have h3 : ∀ᵐ _x ∂ν₀, False := by
    filter_upwards [h1, h2] with x hx hx0
    exact hne x hx0 hx
  have h4 := ae_iff.1 h3
  simp only [not_false_eq_true, ofPred_true, measure_univ] at h4
  exact one_ne_zero h4

lemma means (hno : ∀ x : ℝ, ν₀ {x} = 0)
    (hexp1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂ν₀ = 1) :
    Integrable (fun x => min x 1) (tilt ν₀) ∧ 0 < ∫ x, min x 1 ∂(tilt ν₀) ∧
    Integrable (fun x => max x (-1)) ν₀ ∧ ∫ x, max x (-1) ∂ν₀ < 0 := by
  have hexpm : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp x) :=
    Real.measurable_exp.ennreal_ofReal
  have hei : Integrable Real.exp ν₀ := by
    refine ⟨Real.measurable_exp.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (Real.exp_pos x).le), hexp1]
    exact ENNReal.one_lt_top
  have he1 : ∫ x, Real.exp x ∂ν₀ = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (Real.exp_pos x).le)
      Real.measurable_exp.aestronglyMeasurable, hexp1, ENNReal.toReal_one]
  -- the lower truncation in the state `false`
  have hmax : Integrable (fun x => max x (-1)) ν₀ := by
    refine Integrable.mono' (hei.add (integrable_const 1))
      (measurable_id.max measurable_const).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have h1 := Real.add_one_le_exp x
    have h2 := (Real.exp_pos x).le
    rw [Real.norm_eq_abs, abs_le, Pi.add_apply]
    constructor
    · exact le_trans (by linarith) (le_max_right _ _)
    · exact max_le (by linarith) (by linarith)
  -- the upper truncation in the state `true`
  have hprod : Integrable (fun x => Real.exp x * min x 1) ν₀ := by
    refine Integrable.mono' (hei.add (integrable_const (Real.exp (-1))))
      (Real.measurable_exp.mul (measurable_id.min measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have h2 := (Real.exp_pos x).le
    have h3 := (Real.exp_pos (-1)).le
    rw [Real.norm_eq_abs, abs_le, Pi.add_apply]
    rcases le_total 0 x with h | h
    · have hm : 0 ≤ min x 1 := le_min h zero_le_one
      have h4 := mul_le_of_le_one_right h2 (min_le_right x 1)
      have h5 := mul_nonneg h2 hm
      exact ⟨by linarith, by linarith⟩
    · rw [min_eq_left (le_trans h zero_le_one)]
      have h4 := mul_exp_neg_le (-x)
      rw [neg_neg] at h4
      have h5 := mul_nonpos_of_nonneg_of_nonpos h2 h
      exact ⟨by nlinarith, by linarith⟩
  have htilt : ∀ g : ℝ → ℝ, ∫ x, g x ∂(tilt ν₀) = ∫ x, Real.exp x * g x ∂ν₀ := by
    intro g
    rw [tilt, integral_withDensity_eq_integral_toReal_smul hexpm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  refine ⟨?_, ?_, hmax, ?_⟩
  · rw [tilt, integrable_withDensity_iff_integrable_smul' hexpm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul] using hprod
  · have hh : Integrable (fun x => Real.exp x * min x 1 - Real.exp x + 1) ν₀ :=
      (hprod.sub hei).add (integrable_const 1)
    have e : ∫ x, (Real.exp x * min x 1 - Real.exp x + 1) ∂ν₀
        = ∫ x, Real.exp x * min x 1 ∂ν₀ := by
      have h1 : ∫ x, (Real.exp x * min x 1 - Real.exp x + 1) ∂ν₀
          = (∫ x, Real.exp x * min x 1 - Real.exp x ∂ν₀) + ∫ _x, (1:ℝ) ∂ν₀ :=
        integral_add (hprod.sub hei) (integrable_const 1)
      rw [h1, integral_sub hprod hei, he1]
      simp
    rw [htilt, ← e]
    have key : ∀ x : ℝ, x ≤ 1 → x ≠ 0 → 0 < Real.exp x * x - Real.exp x + 1 := by
      intro x _ hx
      have h1 := Real.add_one_lt_exp (neg_ne_zero.2 hx)
      have h2 := mul_lt_mul_of_pos_left h1 (Real.exp_pos x)
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
      nlinarith
    have hpos : ∀ x : ℝ, x ≠ 0 → 0 < Real.exp x * min x 1 - Real.exp x + 1 := by
      intro x hx
      rcases le_total x 1 with h | h
      · rw [min_eq_left h]; exact key x h hx
      · rw [min_eq_right h]; linarith
    refine pos_of_nonneg_of_ne ν₀ hno _ (fun x => ?_) (fun x hx => (hpos x hx).ne') hh
    by_cases hx : x = 0
    · subst hx; simp
    · exact (hpos x hx).le
  · have hh : Integrable (fun x => Real.exp x - 1 - max x (-1)) ν₀ :=
      (hei.sub (integrable_const 1)).sub hmax
    have e : ∫ x, (Real.exp x - 1 - max x (-1)) ∂ν₀ = - ∫ x, max x (-1) ∂ν₀ := by
      have h1 : ∫ x, (Real.exp x - 1 - max x (-1)) ∂ν₀
          = (∫ x, Real.exp x - 1 ∂ν₀) - ∫ x, max x (-1) ∂ν₀ :=
        integral_sub (hei.sub (integrable_const 1)) hmax
      rw [h1, integral_sub hei (integrable_const 1), he1]
      simp
    have hpos : ∀ x : ℝ, x ≠ 0 → 0 < Real.exp x - 1 - max x (-1) := by
      intro x hx
      have h1 := Real.add_one_lt_exp hx
      rcases le_total (-1) x with h | h
      · rw [max_eq_left h]; linarith
      · rw [max_eq_right h]; linarith [Real.exp_pos x]
    have := pos_of_nonneg_of_ne ν₀ hno (fun x => Real.exp x - 1 - max x (-1))
      (fun x => by
        by_cases hx : x = 0
        · subst hx; norm_num
        · exact (hpos x hx).le) (fun x hx => (hpos x hx).ne') hh
    rw [e] at this
    linarith

end Means

section InfiniteLemma

variable (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀]
  {Z : Type*} [MeasurableSpace Z] (κ : Measure Z) [IsProbabilityMeasure κ]

/-- **Lemma for countably many agents** with independent signals of the same non-atomic law. -/
theorem lemma_countable (hno : ∀ x : ℝ, ν₀ {x} = 0)
    (hexp1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂ν₀ = 1)
    (F : ℕ → MeasurableSpace (Bool × ((ℕ → ℝ) × Z)))
    (hF : ∀ j, F j ≤ (inferInstance : MeasurableSpace (Bool × ((ℕ → ℝ) × Z))))
    (hown : ∀ j, Measurable[F j] (fun ω : Bool × ((ℕ → ℝ) × Z) => ω.2.1 j))
    (E0 : Set ((ℕ → ℝ) × Z)) (hE0 : MeasurableSet E0)
    (hknow : ∀ j, ∃ E', MeasurableSet[F j] E' ∧
      (Prod.snd ⁻¹' E0 : Set (Bool × ((ℕ → ℝ) × Z))) =ᵐ[mix (inf0 ν₀ κ) (inf1 ν₀ κ)] E')
    (hind : ∀ j, ∀ᵐ ω ∂(mix (inf0 ν₀ κ) (inf1 ν₀ κ)),
      ω ∈ (Prod.snd ⁻¹' E0 : Set (Bool × ((ℕ → ℝ) × Z))) →
      (mix (inf0 ν₀ κ) (inf1 ν₀ κ))[stateInd | F j] ω = (1 / 2 : ℝ)) :
    mix (inf0 ν₀ κ) (inf1 ν₀ κ) (Prod.snd ⁻¹' E0) = 0 := by
  have htp := isProb_tilt ν₀ hexp1
  have hd : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp x) :=
    Real.measurable_exp.ennreal_ofReal
  have hℓ : ∀ j, Measurable fun y : (ℕ → ℝ) × Z => y.1 j := fun j =>
    (measurable_pi_apply j).comp measurable_fst
  have coord : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (j : ℕ) (g : ℝ → ENNReal),
      Measurable g → ∫⁻ y, g (y.1 j) ∂((Measure.infinitePi fun _ : ℕ => ν).prod κ)
        = ∫⁻ x, g x ∂ν := by
    intro ν _ j g hg
    exact ((measurePreserving_eval_infinitePi (fun _ : ℕ => ν) j).comp
      (measurePreserving_fst (ν := κ))).lintegral_comp hg
  have one := fun j => own_llr_identity (inf0 ν₀ κ) (fun y => y.1 j) (hℓ j) (inf1 ν₀ κ)
    (by rw [coord ν₀ j _ hd, hexp1])
    (fun f hf => by
      rw [coord (tilt ν₀) j f hf,
        coord ν₀ j (fun x => f x * ENNReal.ofReal (Real.exp x)) (hf.mul hd), tilt,
        lintegral_withDensity_eq_lintegral_mul _ hd hf]
      exact lintegral_congr fun x => mul_comm _ _)
    (F j) (hF j) (hown j) E0 hE0 (hknow j) (hind j)
  obtain ⟨hi1, hc1, hi0, hc0⟩ := means ν₀ hno hexp1
  have hlo := tendsto_setIntegral_average κ (tilt ν₀) (fun x => min x 1)
    (measurable_id.min measurable_const) hi1 E0
  have hhi := tendsto_setIntegral_average κ ν₀ (fun x => max x (-1))
    (measurable_id.max measurable_const) hi0 E0
  have hle : ∀ N : ℕ,
      ∫ y in E0, (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, min (y.1 j) 1 ∂(inf1 ν₀ κ)
        ≤ ∫ y in E0, (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, max (y.1 j) (-1) ∂(inf0 ν₀ κ) := by
    intro N
    have hI : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (φ : ℝ → ℝ), Integrable φ ν →
        ∀ j : ℕ, Integrable (fun y : (ℕ → ℝ) × Z => φ (y.1 j))
          (((Measure.infinitePi fun _ : ℕ => ν).prod κ).restrict E0) := by
      intro ν _ φ hφ j
      exact (((measurePreserving_eval_infinitePi (fun _ : ℕ => ν) j).comp
        (measurePreserving_fst (ν := κ))).integrable_comp_of_integrable hφ).restrict
    have avg : ∀ (m : Measure ((ℕ → ℝ) × Z)) (f : ℕ → (ℕ → ℝ) × Z → ℝ),
        (∀ j, Integrable (f j) m) →
        Integrable (fun y => (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, f j y) m :=
      fun m f h => (integrable_finsetSum _ fun j _ => h j).const_mul _
    have mono : ∀ (m : Measure ((ℕ → ℝ) × Z)) (f g : ℕ → (ℕ → ℝ) × Z → ℝ),
        (∀ j, Integrable (f j) m) → (∀ j, Integrable (g j) m) → (∀ j y, f j y ≤ g j y) →
        ∫ y, (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, f j y ∂m
          ≤ ∫ y, (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, g j y ∂m := by
      intro m f g hf hg hfg
      exact integral_mono (avg m f hf) (avg m g hg) fun y =>
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hfg j y)
          (inv_nonneg.2 (Nat.cast_nonneg _))
    have h1 := mono ((inf1 ν₀ κ).restrict E0) (fun j y => min (y.1 j) 1) (fun j y => y.1 j)
      (fun j => hI (tilt ν₀) (fun x => min x 1) hi1 j) (fun j => (one j).2.1)
      (fun j y => min_le_left _ _)
    have h2 := mono ((inf0 ν₀ κ).restrict E0) (fun j y => y.1 j) (fun j y => max (y.1 j) (-1))
      (fun j => (one j).1) (fun j => hI ν₀ (fun x => max x (-1)) hi0 j)
      (fun j y => le_max_left _ _)
    have h3 : ∫ y in E0, (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, y.1 j ∂(inf1 ν₀ κ)
        = ∫ y in E0, (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, y.1 j ∂(inf0 ν₀ κ) := by
      rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => (one j).2.1,
        integral_finsetSum _ fun j _ => (one j).1]
      congr 1
      exact Finset.sum_congr rfl fun j _ => ((one j).2.2).symm
    exact h1.trans (h3.le.trans h2)
  have hfin := le_of_tendsto_of_tendsto' hlo hhi hle
  have a1 : 0 ≤ (inf1 ν₀ κ).real E0 := measureReal_nonneg
  have a0 : 0 ≤ (inf0 ν₀ κ).real E0 := measureReal_nonneg
  have z1 : (inf1 ν₀ κ).real E0 = 0 := by
    have := mul_nonpos_of_nonpos_of_nonneg hc0.le a0
    exact le_antisymm (nonpos_of_mul_nonpos_right (hfin.trans this) hc1) a1
  have z0 : (inf0 ν₀ κ).real E0 = 0 := by
    have h := mul_nonneg hc1.le a1
    rw [z1, mul_zero] at hfin
    have : (inf0 ν₀ κ).real E0 ≤ 0 := by
      by_contra hcon
      have := mul_neg_of_neg_of_pos hc0 (not_le.1 hcon)
      linarith
    exact le_antisymm this a0
  exact mix_snd _ _ E0 ((measureReal_eq_zero_iff).1 z0) ((measureReal_eq_zero_iff).1 z1)

end InfiniteLemma

/-! ### Countably infinite observation networks -/

/-- A directed network on countably many agents; everybody observes finitely many agents, among
them himself. -/
structure CNetwork where
  nbrs : ℕ → Finset ℕ
  self_loop : ∀ i, i ∈ nbrs i

section CountableNetwork

variable (G : CNetwork) {R : Type*} [MeasurableSpace R]

abbrev CHist (j t : ℕ) := Fin t → {m : ℕ // m ∈ G.nbrs j} → Bool

/-- A strategy profile with private randomness `r`. -/
def CStrat : Type _ := ∀ (i t : ℕ), ℝ → R → CHist G i t → Bool

def cAction (q : CStrat G (R := R)) (p : (ℕ → ℝ) × (ℕ → R)) : ℕ → ℕ → Bool
  | t, i => q i t (p.1 i) (p.2 i) (fun s m => cAction q p s.val m.val)
termination_by t _ => t
decreasing_by exact s.isLt

lemma cAction_measurable (q : CStrat G (R := R))
    (hq : ∀ i t h, Measurable (fun z : ℝ × R => q i t z.1 z.2 h)) :
    ∀ t i, Measurable (fun p : (ℕ → ℝ) × (ℕ → R) => cAction G q p t i) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro i
    have hfn : (fun p : (ℕ → ℝ) × (ℕ → R) => cAction G q p t i) =
        fun p => q i t (p.1 i) (p.2 i) (fun s m => cAction G q p s.val m.val) := by
      funext p; rw [cAction]
    rw [hfn]
    have hpair : Measurable (fun z : (ℝ × R) × CHist G i t => q i t z.1.1 z.1.2 z.2) := by
      intro s hs
      have : (fun z : (ℝ × R) × CHist G i t => q i t z.1.1 z.1.2 z.2) ⁻¹' s =
          ⋃ h : CHist G i t, ((fun x : ℝ × R => q i t x.1 x.2 h) ⁻¹' s) ×ˢ {h} := by
        ext ⟨x, h'⟩; simp
      rw [this]
      exact MeasurableSet.iUnion (fun h => (hq i t h hs).prod (measurableSet_singleton h))
    exact hpair.comp ((((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)).prodMk
      (Measurable.of_eval fun s => Measurable.of_eval fun m => ih s.val s.isLt m.val))

/-- What `j` has seen up to time `t`. -/
@[instance_reducible]
def cInfoAt (q : CStrat G (R := R)) (j t : ℕ) :
    MeasurableSpace (Bool × ((ℕ → ℝ) × (ℕ → R))) :=
  MeasurableSpace.comap (fun ω : Bool × ((ℕ → ℝ) × (ℕ → R)) =>
    (((ω.2.1 j, ω.2.2 j), fun s m => cAction G q ω.2 s.val m.val) :
      (ℝ × R) × CHist G j t)) inferInstance

/-- What `j` knows at the end. -/
@[instance_reducible]
def cInfo (q : CStrat G (R := R)) (j : ℕ) :
    MeasurableSpace (Bool × ((ℕ → ℝ) × (ℕ → R))) :=
  ⨆ t, cInfoAt G q j t

lemma cInfo_le (q : CStrat G (R := R))
    (hq : ∀ i t h, Measurable (fun z : ℝ × R => q i t z.1 z.2 h)) (j : ℕ) :
    cInfo G q j ≤ MeasurableSpace.comap
      (Prod.snd : Bool × ((ℕ → ℝ) × (ℕ → R)) → (ℕ → ℝ) × (ℕ → R)) inferInstance := by
  refine iSup_le fun t => ?_
  have h : Measurable (fun p : (ℕ → ℝ) × (ℕ → R) =>
      (((p.1 j, p.2 j), fun s m => cAction G q p s.val m.val) : (ℝ × R) × CHist G j t)) :=
    (((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd)).prodMk
      (Measurable.of_eval fun s => Measurable.of_eval fun m =>
        cAction_measurable G q hq s.val m.val)
  rintro s ⟨u, hu, rfl⟩
  exact ⟨_, h hu, rfl⟩

/-- The law of the game: state, signals and private draws. -/
abbrev cLaw (ν₀ : Measure ℝ) (κ : Measure (ℕ → R)) : Measure (Bool × ((ℕ → ℝ) × (ℕ → R))) :=
  mix (inf0 ν₀ κ) (inf1 ν₀ κ)

/-- **Theorem (countably infinite networks).** If an event is known to every agent (up to null
sets) and everyone's limit belief on it is one half, it has probability zero. -/
theorem no_limit_indifference_countable (q : CStrat G (R := R))
    (hq : ∀ i t h, Measurable (fun z : ℝ × R => q i t z.1 z.2 h))
    (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀] (hno : ∀ x : ℝ, ν₀ {x} = 0)
    (hexp1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂ν₀ = 1)
    (κ : Measure (ℕ → R)) [IsProbabilityMeasure κ]
    (E : Set (Bool × ((ℕ → ℝ) × (ℕ → R))))
    (hknow : ∀ j, ∃ E', MeasurableSet[cInfo G q j] E' ∧ E =ᵐ[cLaw ν₀ κ] E')
    (hind : ∀ j, ∀ᵐ ω ∂(cLaw ν₀ κ), ω ∈ E →
      (cLaw ν₀ κ)[stateInd | cInfo G q j] ω = (1 / 2 : ℝ)) :
    cLaw ν₀ κ E = 0 := by
  obtain ⟨E1, hE1, hae1⟩ := hknow 0
  obtain ⟨E0, hE0, hE01⟩ := cInfo_le G q hq 0 E1 hE1
  have hae : E =ᵐ[cLaw ν₀ κ] Prod.snd ⁻¹' E0 := hE01 ▸ hae1
  rw [measure_congr hae]
  refine lemma_countable ν₀ κ hno hexp1 (cInfo G q) (fun j => ?_) (fun j => ?_) E0 hE0
    (fun j => ?_) (fun j => ?_)
  · refine iSup_le fun t => Measurable.comap_le ?_
    refine (Measurable.prodMk ?_ ?_).prodMk ?_
    · exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
    · exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
    · exact Measurable.of_eval fun s => Measurable.of_eval fun m =>
        (cAction_measurable G q hq s.val m.val).comp measurable_snd
  · have hle : cInfoAt G q j 0 ≤ cInfo G q j := le_iSup (cInfoAt G q j) 0
    refine Measurable.mono ?_ hle le_rfl
    intro v hv
    exact ⟨(fun p => p.1.1) ⁻¹' v, (measurable_fst.comp measurable_fst) hv, rfl⟩
  · obtain ⟨E', hE', h⟩ := hknow j
    exact ⟨E', hE', hae.symm.trans h⟩
  · filter_upwards [hind j, hae.mem_iff] with ω h2 h3 hω
    exact h2 (h3.2 hω)

/-- `C_j` on a countable network. -/
def cActionSet (q : CStrat G (R := R)) (j : ℕ) (ω : Bool × ((ℕ → ℝ) × (ℕ → R))) : Set Bool :=
  {a | ∃ᶠ t in atTop, cAction G q ω.2 t j = a}

/-- **The conjecture on countably infinite networks**, given the conclusions of the article's
Theorems 5.1 (`h51`) and E.3 (`hE3`), which are hypotheses of this statement; `hE3` is proved
below (`conjecture_countable_of_equilibrium`). `both` is the event that both
states stay most probable for agent `i`, that is, that the limit belief is one half. -/
theorem conjecture_countable_given_agreement (q : CStrat G (R := R))
    (hq : ∀ i t h, Measurable (fun z : ℝ × R => q i t z.1 z.2 h))
    (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀] (hno : ∀ x : ℝ, ν₀ {x} = 0)
    (hexp1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂ν₀ = 1)
    (κ : Measure (ℕ → R)) [IsProbabilityMeasure κ]
    (h51 : ∀ i j, ∀ᵐ ω ∂(cLaw ν₀ κ), cActionSet G q i ω = cActionSet G q j ω)
    (hE3 : ∀ j, ∀ᵐ ω ∂(cLaw ν₀ κ),
      ((cLaw ν₀ κ)[stateInd | cInfo G q j] ω = (1 / 2 : ℝ) ↔ cActionSet G q j ω = univ))
    (i : ℕ) :
    cLaw ν₀ κ {ω | (cLaw ν₀ κ)[stateInd | cInfo G q i] ω = (1 / 2 : ℝ)} = 0 := by
  have hm : ∀ j, MeasurableSet[cInfo G q j] {ω | cActionSet G q j ω = univ} := by
    intro j
    have h : ∀ t (a : Bool), MeasurableSet[cInfo G q j]
        {ω : Bool × ((ℕ → ℝ) × (ℕ → R)) | cAction G q ω.2 t j = a} := by
      intro t a
      have hle : cInfoAt G q j (t + 1) ≤ cInfo G q j := le_iSup (cInfoAt G q j) (t + 1)
      have hf : Measurable (fun p : (ℝ × R) × CHist G j (t + 1) =>
          p.2 ⟨t, Nat.lt_succ_self t⟩ ⟨j, G.self_loop j⟩) :=
        (measurable_pi_apply (⟨j, G.self_loop j⟩ : {u : ℕ // u ∈ G.nbrs j})).comp
          ((measurable_pi_apply (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1))).comp measurable_snd)
      exact hle _ ⟨_, hf (measurableSet_singleton a), rfl⟩
    have e : {ω : Bool × ((ℕ → ℝ) × (ℕ → R)) | cActionSet G q j ω = univ}
        = ⋂ a : Bool, ⋂ N : ℕ, ⋃ t : ℕ, ⋃ _ : N ≤ t, {ω | cAction G q ω.2 t j = a} := by
      ext ω
      simp only [mem_iInter, mem_iUnion, exists_prop, mem_ofPred_eq, cActionSet,
        Set.eq_univ_iff_forall, frequently_atTop, ge_iff_le]
    rw [e]
    let : MeasurableSpace (Bool × ((ℕ → ℝ) × (ℕ → R))) := cInfo G q j
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun N =>
      MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => h t a
  have hC : cLaw ν₀ κ {ω | cActionSet G q i ω = univ} = 0 := by
    refine no_limit_indifference_countable G q hq ν₀ hno hexp1 κ _ (fun j => ?_) (fun j => ?_)
    · refine ⟨_, hm j, ?_⟩
      filter_upwards [h51 i j] with ω h
      exact iff_of_eq (congrArg (· = univ) h)
    · filter_upwards [h51 i j, hE3 j] with ω h1 h2 hω
      exact h2.2 (h1 ▸ hω)
  rw [← hC]
  refine measure_congr ?_
  filter_upwards [hE3 i] with ω h
  exact h

end CountableNetwork

end MSTHubTheorem
end

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace MSTHubTheorem

/-! ## The article's Theorem E.3, proved

One set of definitions for finite and countable networks, pure and mixed strategies: a countable
set of agents `V`, a space `Y` which carries the signals and the private draws of all agents, and
the two laws `μ0`, `μ1` of `Y` given the state. -/

section Game

variable {V : Type*} [DecidableEq V] (nbrs : V → Finset V)

/-- The actions which `i` has seen before time `t`: those of the neighbours. -/
abbrev Hist (i : V) (t : ℕ) := Fin t → {m : V // m ∈ nbrs i} → Bool

variable {R : Type*} [MeasurableSpace R]

/-- A strategy profile: own log odds, own private draw and observed history give the action. -/
abbrev Profile := ∀ (i : V) (t : ℕ), ℝ → R → Hist nbrs i t → Bool

variable {Y : Type*} [MeasurableSpace Y] (L : V → Y → ℝ) (D : V → Y → R)
  (q : Profile nbrs (R := R))

/-- The actions of all agents. -/
def play (y : Y) : ℕ → V → Bool
  | t, i => q i t (L i y) (D i y) (fun s m => play y s.val m.val)
termination_by t _ => t
decreasing_by exact s.isLt

lemma play_eq (y : Y) (t : ℕ) (i : V) :
    play nbrs L D q y t i = q i t (L i y) (D i y) (fun s m => play nbrs L D q y s.val m.val) := by
  rw [play]

/-- The history which `i` has observed before time `t`. -/
def seen (i : V) (t : ℕ) (y : Y) : Hist nbrs i t := fun s m => play nbrs L D q y s.val m.val

/-- The own data of `i`: signal and private draw. -/
def own (i : V) (y : Y) : ℝ × R := (L i y, D i y)

/-- The signals and draws of everybody except `i`. -/
def rest (i : V) (y : Y) (j : {j : V // j ≠ i}) : ℝ × R := (L j.1 y, D j.1 y)

/-- The actions of all agents when those of `i` are held at the sequence `a`, computed from the
signals and draws of the others alone. -/
def held (i : V) (a : ℕ → Bool) (w : {j : V // j ≠ i} → ℝ × R) : ℕ → V → Bool
  | t, j =>
    if h : j = i then a t
    else q j t (w ⟨j, h⟩).1 (w ⟨j, h⟩).2 (fun s m => held i a w s.val m.val)
termination_by t _ => t
decreasing_by exact s.isLt

/-- What `i` observes when the own actions are held at `a`. -/
def heldSeen (i : V) (a : ℕ → Bool) (t : ℕ) (w : {j : V // j ≠ i} → ℝ × R) : Hist nbrs i t :=
  fun s m => held nbrs q i a w s.val m.val

/-- `i`'s own actions in the history `h` are those which the strategy gives. -/
def Plays (self : ∀ i, i ∈ nbrs i) (i : V) (t : ℕ) (z : ℝ × R) (h : Hist nbrs i t) : Prop :=
  ∀ s : Fin t, q i s.val z.1 z.2 (fun r m => h ⟨r.val, r.isLt.trans s.isLt⟩ m)
    = h s ⟨i, self i⟩

/-- The own actions of the history `h`, continued arbitrarily. -/
def ownSeq (self : ∀ i, i ∈ nbrs i) (i : V) (t : ℕ) (h : Hist nbrs i t) (s : ℕ) : Bool :=
  if hs : s < t then h ⟨s, hs⟩ ⟨i, self i⟩ else false

variable (self : ∀ i, i ∈ nbrs i)

lemma held_self (i : V) (a : ℕ → Bool) (w : {j : V // j ≠ i} → ℝ × R) (t : ℕ) :
    held nbrs q i a w t i = a t := by
  rw [held]; simp

lemma held_other (i : V) (a : ℕ → Bool) (w : {j : V // j ≠ i} → ℝ × R) (t : ℕ) (j : V)
    (h : j ≠ i) : held nbrs q i a w t j
      = q j t (w ⟨j, h⟩).1 (w ⟨j, h⟩).2 (fun s m => held nbrs q i a w s.val m.val) := by
  conv_lhs => rw [held]
  simp [h]

/-- Holding `i`'s actions at those which `i` really takes changes nothing. -/
lemma held_eq_play (i : V) (a : ℕ → Bool) (y : Y) (t : ℕ)
    (ha : ∀ s < t, play nbrs L D q y s i = a s) :
    ∀ s < t, ∀ j, held nbrs q i a (rest L D i y) s j = play nbrs L D q y s j := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs j
    by_cases h : j = i
    · subst h; rw [held_self]; exact (ha s hs).symm
    · rw [held_other nbrs q i a _ s j h, play_eq]
      exact congrArg (q j s (L j y) (D j y))
        (funext fun r => funext fun m => ih r.val r.isLt (r.isLt.trans hs) m.val)

/-- **The repair.** The history `h` occurs exactly if `i`'s own strategy gives the own actions in
`h` and the others produce `h` when `i`'s actions are held at those of `h`. The first event depends
on the own data of `i` only, the second on the data of the others only. -/
lemma seen_eq_iff (i : V) (t : ℕ) (h : Hist nbrs i t) (y : Y) :
    seen nbrs L D q i t y = h ↔
      Plays nbrs q self i t (own L D i y) h ∧
      heldSeen nbrs q i (ownSeq nbrs self i t h) t (rest L D i y) = h := by
  constructor
  · intro hs
    have hplay : ∀ s (hst : s < t) (m : {m : V // m ∈ nbrs i}),
        play nbrs L D q y s m.val = h ⟨s, hst⟩ m := fun s hst m =>
      congrFun (congrFun hs ⟨s, hst⟩) m
    have ha : ∀ s < t, play nbrs L D q y s i = ownSeq nbrs self i t h s := by
      intro s hst
      rw [ownSeq, dif_pos hst]; exact hplay s hst ⟨i, self i⟩
    refine ⟨fun s => ?_, ?_⟩
    · rw [← hplay s.val s.isLt ⟨i, self i⟩, play_eq]
      exact congrArg (q i s.val (L i y) (D i y)) (funext fun r => funext fun m =>
        (hplay r.val (r.isLt.trans s.isLt) m).symm)
    · funext s m
      exact (held_eq_play nbrs L D q i _ y t ha s.val s.isLt m.val).trans (hplay s.val s.isLt m)
  · rintro ⟨hp, hh⟩
    set a := ownSeq nbrs self i t h with hadef
    have hheld : ∀ s (hst : s < t) (m : {m : V // m ∈ nbrs i}),
        held nbrs q i a (rest L D i y) s m.val = h ⟨s, hst⟩ m := fun s hst m =>
      congrFun (congrFun hh ⟨s, hst⟩) m
    have key : ∀ s, s < t → ∀ j, play nbrs L D q y s j = held nbrs q i a (rest L D i y) s j := by
      intro s
      induction s using Nat.strong_induction_on with
      | _ s ih =>
        intro hs j
        by_cases hj : j = i
        · subst hj
          rw [held_self, play_eq]
          have e : (fun (r : Fin s) (m : {m : V // m ∈ nbrs j}) => play nbrs L D q y r.val m.val)
              = fun r m => h ⟨r.val, r.isLt.trans hs⟩ m :=
            funext fun r => funext fun m => (ih r.val r.isLt (r.isLt.trans hs) m.val).trans
              (hheld r.val (r.isLt.trans hs) m)
          rw [e]
          refine (hp ⟨s, hs⟩).trans ?_
          rw [hadef, ownSeq, dif_pos hs]
        · rw [held_other nbrs q i a _ s j hj, play_eq]
          exact congrArg (q j s (L j y) (D j y))
            (funext fun r => funext fun m => ih r.val r.isLt (r.isLt.trans hs) m.val)
    funext s m
    exact (key s.val s.isLt m.val).trans (hheld s.val s.isLt m)

/-! ### Measurability -/

lemma measurable_apply_hist (i : V) (t : ℕ)
    (hq : ∀ h, Measurable (fun z : ℝ × R => q i t z.1 z.2 h)) :
    Measurable (fun p : (ℝ × R) × Hist nbrs i t => q i t p.1.1 p.1.2 p.2) :=
  measurable_from_prod_countable_left fun h => hq h

variable (hq : ∀ i t h, Measurable (fun z : ℝ × R => q i t z.1 z.2 h))
  (hL : ∀ i, Measurable (L i)) (hD : ∀ i, Measurable (D i))
include hq

include hL hD in
lemma measurable_play (t : ℕ) (i : V) : Measurable (fun y => play nbrs L D q y t i) := by
  induction t using Nat.strong_induction_on generalizing i with
  | _ t ih =>
    have e : (fun y => play nbrs L D q y t i) = (fun p => q i t p.1.1 p.1.2 p.2) ∘
        (fun y => ((L i y, D i y), (fun s m => play nbrs L D q y s.val m.val : Hist nbrs i t))) :=
      funext fun y => play_eq nbrs L D q y t i
    rw [e]
    exact (measurable_apply_hist nbrs q i t (hq i t)).comp (((hL i).prodMk (hD i)).prodMk
      (Measurable.of_eval fun s => Measurable.of_eval fun m => ih s.val s.isLt m.val))

include hL hD in
lemma measurable_seen (i : V) (t : ℕ) : Measurable (seen nbrs L D q i t) :=
  Measurable.of_eval fun s => Measurable.of_eval fun m =>
    measurable_play nbrs L D q hq hL hD s.val m.val

lemma measurable_held (i : V) (a : ℕ → Bool) (t : ℕ) (j : V) :
    Measurable (fun w : {j : V // j ≠ i} → ℝ × R => held nbrs q i a w t j) := by
  induction t using Nat.strong_induction_on generalizing j with
  | _ t ih =>
    by_cases h : j = i
    · subst h; simp only [held_self]; exact measurable_const
    · have e : (fun w => held nbrs q i a w t j) = (fun p => q j t p.1.1 p.1.2 p.2) ∘
          (fun w => (w ⟨j, h⟩, (fun s m => held nbrs q i a w s.val m.val : Hist nbrs j t))) :=
        funext fun w => held_other nbrs q i a w t j h
      rw [e]
      exact (measurable_apply_hist nbrs q j t (hq j t)).comp
        ((measurable_pi_apply (⟨j, h⟩ : {j : V // j ≠ i})).prodMk
          (Measurable.of_eval fun s => Measurable.of_eval fun m => ih s.val s.isLt m.val))

lemma measurable_heldSeen (i : V) (a : ℕ → Bool) (t : ℕ) :
    Measurable (heldSeen nbrs q i a t) :=
  Measurable.of_eval fun s => Measurable.of_eval fun m =>
    measurable_held nbrs q hq i a s.val m.val

lemma measurableSet_plays (i : V) (t : ℕ) (h : Hist nbrs i t) :
    MeasurableSet {z : ℝ × R | Plays nbrs q self i t z h} := by
  simp only [Plays, setOf_forall]
  exact MeasurableSet.iInter fun s =>
    (hq i s.val (fun r m => h ⟨r.val, r.isLt.trans s.isLt⟩ m)) (measurableSet_singleton _)

/-! ### The laws -/

omit hq

variable (μ0 μ1 : Measure Y)

/-- The probability, in the state with law `μ`, that the others produce `h` when `i`'s actions are
held at those of `h`. -/
def othersProb (μ : Measure Y) (i : V) (t : ℕ) (h : Hist nbrs i t) : ℝ≥0∞ :=
  μ {y | heldSeen nbrs q i (ownSeq nbrs self i t h) t (rest L D i y) = h}

/-- The posterior probability of state 1 as a function of own data and observed history. -/
def post (i : V) (t : ℕ) (p : (ℝ × R) × Hist nbrs i t) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp p.1.1) * othersProb nbrs L D q self μ1 i t p.2 /
    (ENNReal.ofReal (Real.exp p.1.1) * othersProb nbrs L D q self μ1 i t p.2
      + othersProb nbrs L D q self μ0 i t p.2)

lemma post_le_one (i : V) (t : ℕ) (p : (ℝ × R) × Hist nbrs i t) :
    post nbrs L D q self μ0 μ1 i t p ≤ 1 :=
  ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_self_add)

lemma measurable_post (i : V) (t : ℕ) : Measurable (post nbrs L D q self μ0 μ1 i t) := by
  refine measurable_from_prod_countable_left fun h => ?_
  have he : Measurable (fun z : ℝ × R => ENNReal.ofReal (Real.exp z.1)) :=
    (Real.measurable_exp.comp measurable_fst).ennreal_ofReal
  have h1 : Measurable (fun z : ℝ × R => ENNReal.ofReal (Real.exp z.1)
      * othersProb nbrs L D q self μ1 i t h) := Measurable.mul_const he _
  have h2 : Measurable (fun z : ℝ × R => ENNReal.ofReal (Real.exp z.1)
      * othersProb nbrs L D q self μ1 i t h + othersProb nbrs L D q self μ0 i t h) :=
    Measurable.add_const h1 _
  exact Measurable.div h1 h2

/-- What is assumed of the two laws: the own data of each agent are independent of the data of the
others, and the own signal is the log likelihood ratio of the own data, without atoms. -/
structure Laws : Prop where
  prob0 : IsProbabilityMeasure μ0
  prob1 : IsProbabilityMeasure μ1
  indep0 : ∀ i, IndepFun (own L D i) (rest L D i) μ0
  indep1 : ∀ i, IndepFun (own L D i) (rest L D i) μ1
  tilt : ∀ i, μ1.map (own L D i)
    = (μ0.map (own L D i)).withDensity fun z => ENNReal.ofReal (Real.exp z.1)
  atomless : ∀ i c, μ0 {y | L i y = c} = 0

include hL hD in
lemma measurable_own (i : V) : Measurable (own L D i) := (hL i).prodMk (hD i)

include hL hD in
lemma measurable_rest [Countable V] (i : V) : Measurable (rest L D i) :=
  Measurable.of_eval fun j => (hL j.1).prodMk (hD j.1)

/-- Under independence the integral over an event of the form `{own ∈ A, rest ∈ B}` splits. -/
lemma setLIntegral_own [Countable V] (μ : Measure Y) [IsProbabilityMeasure μ] (i : V)
    (hi : IndepFun (own L D i) (rest L D i) μ)
    (hZ : Measurable (own L D i)) (hW : Measurable (rest L D i))
    (A : Set (ℝ × R)) (hA : MeasurableSet A) (B : Set ({j : V // j ≠ i} → ℝ × R))
    (hB : MeasurableSet B) (f : ℝ × R → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y in {y | own L D i y ∈ A ∧ rest L D i y ∈ B}, f (own L D i y) ∂μ
      = (∫⁻ z in A, f z ∂(μ.map (own L D i))) * μ {y | rest L D i y ∈ B} := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hW.aemeasurable).1 hi
  have e : ∫⁻ y in {y | own L D i y ∈ A ∧ rest L D i y ∈ B}, f (own L D i y) ∂μ
      = ∫⁻ p in A ×ˢ B, f p.1 ∂(μ.map fun y => (own L D i y, rest L D i y)) :=
    (setLIntegral_map (hA.prod hB) (hf.comp measurable_fst) (hZ.prodMk hW)).symm
  rw [e, hmap, ← Measure.prod_restrict]
  have h1 := lintegral_prod_mul (μ := (μ.map (own L D i)).restrict A)
    (ν := (μ.map (rest L D i)).restrict B) (f := f) (g := fun _ => 1) hf.aemeasurable
    aemeasurable_const
  simp only [mul_one] at h1
  rw [h1, setLIntegral_one, Measure.map_apply hW hB]
  rfl

variable (hlaw : Laws L D μ0 μ1)
include hq hL hD hlaw

/-- **Bayes' rule.** On every set which `i` can tell apart at time `t`, integrating the formula
`post` gives the probability of the set together with state 1. -/
lemma lintegral_post [Countable V] (i : V) (t : ℕ) (C : Set ((ℝ × R) × Hist nbrs i t))
    (hC : MeasurableSet C) :
    ∫⁻ y in {y | (own L D i y, seen nbrs L D q i t y) ∈ C},
        post nbrs L D q self μ0 μ1 i t (own L D i y, seen nbrs L D q i t y) ∂μ0
      + ∫⁻ y in {y | (own L D i y, seen nbrs L D q i t y) ∈ C},
        post nbrs L D q self μ0 μ1 i t (own L D i y, seen nbrs L D q i t y) ∂μ1
      = μ1 {y | (own L D i y, seen nbrs L D q i t y) ∈ C} := by
  have := hlaw.prob0
  have := hlaw.prob1
  have hZ := measurable_own L D hL hD i
  have hW := measurable_rest L D hL hD i
  have hJ : Measurable (fun y => (own L D i y, seen nbrs L D q i t y)) :=
    hZ.prodMk (measurable_seen nbrs L D q hq hL hD i t)
  set S := {y | (own L D i y, seen nbrs L D q i t y) ∈ C} with hSdef
  have hS : MeasurableSet S := hJ hC
  set F : Hist nbrs i t → Set Y := fun h => S ∩ seen nbrs L D q i t ⁻¹' {h} with hFdef
  have hF : ∀ h, MeasurableSet (F h) := fun h =>
    hS.inter (measurable_seen nbrs L D q hq hL hD i t (measurableSet_singleton h))
  have hdisj : Pairwise (Function.onFun Disjoint F) := by
    intro h h' hne
    refine Set.disjoint_left.2 fun y hy hy' => hne ?_
    exact hy.2.symm.trans hy'.2
  have hU : S = ⋃ h, F h := by
    ext y; simp [hFdef]
  have split : ∀ (μ : Measure Y) (g : Y → ℝ≥0∞),
      ∫⁻ y in S, g y ∂μ = ∑' h, ∫⁻ y in F h, g y ∂μ := by
    intro μ g
    conv_lhs => rw [hU]
    exact lintegral_iUnion hF hdisj g
  have hone : ∀ μ : Measure Y, μ S = ∑' h, μ (F h) := by
    intro μ
    conv_lhs => rw [hU]
    exact measure_iUnion hdisj hF
  rw [split, split, hone, ← ENNReal.tsum_add]
  refine tsum_congr fun h => ?_
  set A : Set (ℝ × R) := {z | (z, h) ∈ C ∧ Plays nbrs q self i t z h} with hAdef
  set B : Set ({j : V // j ≠ i} → ℝ × R) :=
    {w | heldSeen nbrs q i (ownSeq nbrs self i t h) t w = h} with hBdef
  have hA : MeasurableSet A :=
    (measurable_prodMk_right hC).inter (measurableSet_plays nbrs q self hq i t h)
  have hB : MeasurableSet B := measurable_heldSeen nbrs q hq i _ t (measurableSet_singleton h)
  have hFAB : F h = {y | own L D i y ∈ A ∧ rest L D i y ∈ B} := by
    ext y
    simp only [hFdef, hSdef, hAdef, hBdef, mem_inter_iff, mem_ofPred_eq, mem_preimage,
      mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := (seen_eq_iff nbrs L D q self i t h y).1 h2
      exact ⟨⟨h2 ▸ h1, h3.1⟩, h3.2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h4 := (seen_eq_iff nbrs L D q self i t h y).2 ⟨h2, h3⟩
      exact ⟨h4 ▸ h1, h4⟩
  set e : ℝ × R → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp z.1) with hedef
  have he : Measurable e := (Real.measurable_exp.comp measurable_fst).ennreal_ofReal
  set f : ℝ × R → ℝ≥0∞ := fun z => post nbrs L D q self μ0 μ1 i t (z, h) with hfdef
  have hf : Measurable f := (measurable_post nbrs L D q self μ0 μ1 i t).comp
    measurable_prodMk_right
  have hcongr : ∀ μ : Measure Y,
      ∫⁻ y in F h, post nbrs L D q self μ0 μ1 i t (own L D i y, seen nbrs L D q i t y) ∂μ
        = ∫⁻ y in F h, f (own L D i y) ∂μ := by
    intro μ
    refine setLIntegral_congr_fun (hF h) fun y hy => ?_
    simp only [hfdef]
    rw [show seen nbrs L D q i t y = h from hy.2]
  rw [hcongr, hcongr, hFAB,
    setLIntegral_own L D μ0 i (hlaw.indep0 i) hZ hW A hA B hB f hf,
    setLIntegral_own L D μ1 i (hlaw.indep1 i) hZ hW A hA B hB f hf]
  have hg : ∀ μ : Measure Y, μ {y | rest L D i y ∈ B} = othersProb nbrs L D q self μ i t h :=
    fun μ => rfl
  rw [hg, hg]
  set g0 := othersProb nbrs L D q self μ0 i t h with hg0
  set g1 := othersProb nbrs L D q self μ1 i t h with hg1
  have hg0top : g0 ≠ ∞ := measure_ne_top _ _
  have hg1top : g1 ≠ ∞ := measure_ne_top _ _
  have h1 : μ1 {y | own L D i y ∈ A ∧ rest L D i y ∈ B} = (∫⁻ z in A, e z ∂(μ0.map (own L D i))) * g1 := by
    have := setLIntegral_own L D μ1 i (hlaw.indep1 i) hZ hW A hA B hB (fun _ => 1)
      measurable_const
    rw [setLIntegral_one, setLIntegral_one, hg, ← hg1] at this
    rw [this, hlaw.tilt i, withDensity_apply _ hA]
  rw [h1, hlaw.tilt i, setLIntegral_withDensity_eq_setLIntegral_mul _ he hf hA]
  rw [← lintegral_mul_const _ hf, ← lintegral_mul_const _ (show Measurable fun z => (e * f) z
      from he.mul hf), ← lintegral_mul_const _ he,
    ← lintegral_add_left (hf.mul_const g0)]
  refine lintegral_congr fun z => ?_
  have hz : f z = e z * g1 / (e z * g1 + g0) := rfl
  have hne : e z * g1 + g0 ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg1top, hg0top⟩
  have key : f z * (e z * g1 + g0) = e z * g1 := by
    rw [hz]
    by_cases h0 : e z * g1 + g0 = 0
    · rw [h0, mul_zero]; exact ((add_eq_zero.1 h0).1).symm
    · exact ENNReal.div_mul_cancel h0 hne
  rw [← key, Pi.mul_apply]; ring

/-! ### The information of an agent -/

omit hlaw

/-- What `i` knows at time `t`. -/
@[instance_reducible]
def infoAt (i : V) (t : ℕ) : MeasurableSpace (Bool × Y) :=
  MeasurableSpace.comap (fun ω : Bool × Y => (own L D i ω.2, seen nbrs L D q i t ω.2))
    inferInstance

/-- What `i` knows at the end. -/
@[instance_reducible]
def info (i : V) : MeasurableSpace (Bool × Y) := ⨆ t, infoAt nbrs L D q i t

omit hq hL hD in
lemma infoAt_mono (i : V) : Monotone (infoAt nbrs L D q i) := by
  intro t₁ t₂ hle
  rintro _ ⟨u, hu, rfl⟩
  let proj : (ℝ × R) × Hist nbrs i t₂ → (ℝ × R) × Hist nbrs i t₁ :=
    fun p => (p.1, fun s m => p.2 ⟨s.val, s.isLt.trans_le hle⟩ m)
  have hpm : Measurable proj := measurable_fst.prodMk
    (Measurable.of_eval fun s => Measurable.of_eval fun m =>
      (measurable_pi_apply m).comp ((measurable_pi_apply
        (⟨s.val, s.isLt.trans_le hle⟩ : Fin t₂)).comp measurable_snd))
  exact ⟨proj ⁻¹' u, hpm hu, by ext ω; rfl⟩

lemma infoAt_le (i : V) (t : ℕ) :
    infoAt nbrs L D q i t ≤ (inferInstance : MeasurableSpace (Bool × Y)) :=
  Measurable.comap_le (((measurable_own L D hL hD i).comp measurable_snd).prodMk
    ((measurable_seen nbrs L D q hq hL hD i t).comp measurable_snd))

/-- The filtration of agent `i`. -/
def infoFilt (i : V) : Filtration ℕ (inferInstance : MeasurableSpace (Bool × Y)) where
  seq := infoAt nbrs L D q i
  mono' _ _ h := infoAt_mono nbrs L D q i h
  le' t := infoAt_le nbrs L D q hq hL hD i t

/-- The formula for the belief of `i` at time `t`, along a play. -/
def belief (i : V) (t : ℕ) (ω : Bool × Y) : ℝ :=
  (post nbrs L D q self μ0 μ1 i t (own L D i ω.2, seen nbrs L D q i t ω.2)).toReal

omit hq hL hD in
lemma belief_mem (i : V) (t : ℕ) (ω : Bool × Y) :
    0 ≤ belief nbrs L D q self μ0 μ1 i t ω ∧ belief nbrs L D q self μ0 μ1 i t ω ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have h := ENNReal.toReal_mono ENNReal.one_ne_top
    (post_le_one nbrs L D q self μ0 μ1 i t (own L D i ω.2, seen nbrs L D q i t ω.2))
  rwa [ENNReal.toReal_one] at h

lemma measurable_belief_info (i : V) (t : ℕ) :
    Measurable[infoAt nbrs L D q i t] (belief nbrs L D q self μ0 μ1 i t) :=
  (measurable_post nbrs L D q self μ0 μ1 i t).ennreal_toReal.comp (comap_measurable _)

lemma measurable_belief (i : V) (t : ℕ) : Measurable (belief nbrs L D q self μ0 μ1 i t) :=
  (measurable_belief_info nbrs L D q self hq hL hD μ0 μ1 i t).mono
    (infoAt_le nbrs L D q hq hL hD i t) le_rfl

include hlaw

lemma integrable_belief (i : V) (t : ℕ) :
    Integrable (belief nbrs L D q self μ0 μ1 i t) (mix μ0 μ1) := by
  have := hlaw.prob0
  have := hlaw.prob1
  refine Integrable.of_bound
    (measurable_belief nbrs L D q self hq hL hD μ0 μ1 i t).aestronglyMeasurable 1
    (ae_of_all _ fun ω => ?_)
  have h := belief_mem nbrs L D q self μ0 μ1 i t ω
  rw [Real.norm_of_nonneg h.1]; exact h.2

/-- The formula is the conditional probability of state 1: set integrals. -/
lemma setIntegral_belief [Countable V] (i : V) (t : ℕ) (s : Set (Bool × Y))
    (hs : MeasurableSet[infoAt nbrs L D q i t] s) :
    ∫ ω in s, belief nbrs L D q self μ0 μ1 i t ω ∂(mix μ0 μ1)
      = ∫ ω in s, stateInd ω ∂(mix μ0 μ1) := by
  have := hlaw.prob0
  have := hlaw.prob1
  have hs' : MeasurableSet s := infoAt_le nbrs L D q hq hL hD i t s hs
  obtain ⟨C, hC, hCs⟩ := hs
  set S : Set Y := {y | (own L D i y, seen nbrs L D q i t y) ∈ C} with hSdef
  have hsS : s = Prod.snd ⁻¹' S := hCs.symm
  have hS : MeasurableSet S :=
    ((measurable_own L D hL hD i).prodMk (measurable_seen nbrs L D q hq hL hD i t)) hC
  have hb := measurable_belief nbrs L D q self hq hL hD μ0 μ1 i t
  set f : Y → ℝ≥0∞ := fun y =>
    post nbrs L D q self μ0 μ1 i t (own L D i y, seen nbrs L D q i t y) with hfdef
  have hf : Measurable f := (measurable_post nbrs L D q self μ0 μ1 i t).comp
    ((measurable_own L D hL hD i).prodMk (measurable_seen nbrs L D q hq hL hD i t))
  have hlt : ∀ y, f y < ∞ := fun y =>
    (post_le_one nbrs L D q self μ0 μ1 i t _).trans_lt ENNReal.one_lt_top
  have hprod : ∀ (b : Bool) (m : Measure Y) [IsProbabilityMeasure m],
      ((Measure.dirac b).prod m).restrict s = (Measure.dirac b).prod (m.restrict S) := by
    intro b m _
    rw [hsS, show (Prod.snd ⁻¹' S : Set (Bool × Y)) = univ ×ˢ S from by ext; simp,
      ← Measure.prod_restrict, Measure.restrict_univ]
  have hbelief : ∀ (b : Bool) (m : Measure Y) [IsProbabilityMeasure m],
      ∫ ω in s, belief nbrs L D q self μ0 μ1 i t ω ∂((Measure.dirac b).prod m)
        = (∫⁻ y in S, f y ∂m).toReal := by
    intro b m _
    have e : (fun ω => belief nbrs L D q self μ0 μ1 i t ω) = fun ω : Bool × Y => (f ω.2).toReal :=
      rfl
    rw [hprod b m, e, integral_fun_snd (μ := Measure.dirac b) (ν := m.restrict S)
      (f := fun y => (f y).toReal)]
    simp only [probReal_univ, one_smul]
    exact integral_toReal hf.aemeasurable (ae_of_all _ hlt)
  have hstate : ∀ (b : Bool) (m : Measure Y) [IsProbabilityMeasure m],
      ∫ ω in s, stateInd ω ∂((Measure.dirac b).prod m) = if b then (m S).toReal else 0 := by
    intro b m _
    have e : (stateInd : Bool × Y → ℝ) = fun ω => (fun c : Bool => if c then (1 : ℝ) else 0) ω.1 :=
      rfl
    rw [hprod b m, e, integral_fun_fst (μ := Measure.dirac b) (ν := m.restrict S)
      (fun c : Bool => if c then (1 : ℝ) else 0), integral_dirac]
    cases b <;> simp [measureReal_def]
  have hsm : ∀ g : Bool × Y → ℝ, Measurable g → (∀ ω, ‖g ω‖ ≤ 1) →
      ∫ ω in s, g ω ∂(mix μ0 μ1) = (1 / 2 : ℝ) * ∫ ω in s, g ω ∂((Measure.dirac false).prod μ0)
        + (1 / 2 : ℝ) * ∫ ω in s, g ω ∂((Measure.dirac true).prod μ1) := by
    intro g hg hg1
    have hint : ∀ m : Measure (Bool × Y), IsProbabilityMeasure m → Integrable g (m.restrict s) :=
      fun m _ => (Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ hg1)).restrict
    have h2 : (1 / 2 : ENNReal) ≠ ∞ := by norm_num
    unfold mix
    rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
      integral_add_measure ((hint _ inferInstance).smul_measure h2)
        ((hint _ inferInstance).smul_measure h2), integral_smul_measure, integral_smul_measure]
    norm_num
  rw [hsm _ hb (fun ω => by
      have h := belief_mem nbrs L D q self μ0 μ1 i t ω
      rw [Real.norm_of_nonneg h.1]; exact h.2),
    hsm _ measurable_stateInd (fun ω => by unfold stateInd; split <;> simp),
    hbelief false μ0, hbelief true μ1, hstate false μ0, hstate true μ1]
  simp only [Bool.false_eq_true, if_false, if_true, mul_zero, zero_add]
  have h0 : ∫⁻ y in S, f y ∂μ0 ≠ ∞ := by
    refine ne_top_of_le_ne_top (measure_ne_top μ0 S) ?_
    rw [← setLIntegral_one]
    exact lintegral_mono fun y => post_le_one nbrs L D q self μ0 μ1 i t _
  have h1 : ∫⁻ y in S, f y ∂μ1 ≠ ∞ := by
    refine ne_top_of_le_ne_top (measure_ne_top μ1 S) ?_
    rw [← setLIntegral_one]
    exact lintegral_mono fun y => post_le_one nbrs L D q self μ0 μ1 i t _
  rw [← mul_add, ← ENNReal.toReal_add h0 h1,
    lintegral_post nbrs L D q self hq hL hD μ0 μ1 hlaw i t C hC]

lemma belief_ae_eq [Countable V] (i : V) (t : ℕ) :
    belief nbrs L D q self μ0 μ1 i t
      =ᵐ[mix μ0 μ1] (mix μ0 μ1)[stateInd | infoAt nbrs L D q i t] := by
  have := hlaw.prob0
  have := hlaw.prob1
  have hle := infoAt_le nbrs L D q hq hL hD i t
  have hint : Integrable (stateInd (Y := Y)) (mix μ0 μ1) :=
    Integrable.of_bound measurable_stateInd.aestronglyMeasurable 1
      (ae_of_all _ fun ω => by unfold stateInd; split <;> simp)
  refine ae_eq_condExp_of_forall_setIntegral_eq hle hint
    (fun s _ _ => (integrable_belief nbrs L D q self hq hL hD μ0 μ1 hlaw i t).integrableOn)
    (fun s hs _ => setIntegral_belief nbrs L D q self hq hL hD μ0 μ1 hlaw i t s hs)
    (measurable_belief_info nbrs L D q self hq hL hD μ0 μ1 i t).stronglyMeasurable.aestronglyMeasurable

/-- The beliefs converge to the limit belief. -/
lemma tendsto_belief [Countable V] (i : V) : ∀ᵐ ω ∂(mix μ0 μ1),
    Tendsto (fun t => belief nbrs L D q self μ0 μ1 i t ω) atTop
      (𝓝 ((mix μ0 μ1)[stateInd | info nbrs L D q i] ω)) := by
  have := hlaw.prob0
  have := hlaw.prob1
  have h1 := tendsto_ae_condExp (μ := mix μ0 μ1) (ℱ := infoFilt nbrs L D q hq hL hD i)
    (stateInd (Y := Y))
  have h2 := ae_all_iff.2 fun t => belief_ae_eq nbrs L D q self hq hL hD μ0 μ1 hlaw i t
  filter_upwards [h1, h2] with ω ha hb
  exact ha.congr fun t => (hb t).symm

/-! ### Theorem E.3, the part with the repair: no equilibrium is used -/

include self

/-- An agent whose limit belief is one half cannot take any prescribed sequence of actions, except
on a null set. -/
lemma null_sequence [Countable V] (i : V) (a : ℕ → Bool) :
    mix μ0 μ1 {ω | (∀ t, play nbrs L D q ω.2 t i = a t) ∧
      (mix μ0 μ1)[stateInd | info nbrs L D q i] ω = (1 / 2 : ℝ)} = 0 := by
  have := hlaw.prob0
  have := hlaw.prob1
  have hZ := measurable_own L D hL hD i
  have hW := measurable_rest L D hL hD i
  -- the value which the signal is forced to have, a function of the others' data only
  set g : Measure Y → (t : ℕ) → ({j : V // j ≠ i} → ℝ × R) → ℝ := fun μ t w =>
    (othersProb nbrs L D q self μ i t (heldSeen nbrs q i a t w)).toReal with hgdef
  have hg : ∀ μ t, Measurable (g μ t) := fun μ t =>
    (measurable_of_countable (fun h => (othersProb nbrs L D q self μ i t h).toReal)).comp
      (measurable_heldSeen nbrs q hq i a t)
  set F : ({j : V // j ≠ i} → ℝ × R) → ℝ := fun w =>
    -liminf (fun t => Real.log (g μ1 t w / g μ0 t w)) atTop with hFdef
  have hF : Measurable F :=
    (Measurable.liminf fun t => Real.measurable_log.comp ((hg μ1 t).div (hg μ0 t))).neg
  have hnull : ∀ μ : Measure Y, IsProbabilityMeasure μ →
      IndepFun (own L D i) (rest L D i) μ → (∀ c, μ {y | L i y = c} = 0) →
      μ {y | L i y = F (rest L D i y)} = 0 := by
    intro μ _ hind hat
    have hmap := (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hW.aemeasurable).1 hind
    set T : Set ((ℝ × R) × ({j : V // j ≠ i} → ℝ × R)) := {p | p.1.1 = F p.2} with hTdef
    have hT : MeasurableSet T :=
      measurableSet_eq_fun (measurable_fst.comp measurable_fst) (hF.comp measurable_snd)
    have e : μ {y | L i y = F (rest L D i y)}
        = (μ.map fun y => (own L D i y, rest L D i y)) T := by
      rw [Measure.map_apply (hZ.prodMk hW) hT]; rfl
    rw [e, hmap, Measure.prod_apply_symm hT]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun w => ?_)
    have hsec : MeasurableSet ((fun z : ℝ × R => (z, w)) ⁻¹' T) := measurable_prodMk_right hT
    show (μ.map (own L D i)) ((fun z : ℝ × R => (z, w)) ⁻¹' T) = 0
    rw [Measure.map_apply hZ hsec]
    exact hat (F w)
  have h0 : μ0 {y | L i y = F (rest L D i y)} = 0 :=
    hnull μ0 hlaw.prob0 (hlaw.indep0 i) (hlaw.atomless i)
  have h1 : μ1 {y | L i y = F (rest L D i y)} = 0 := by
    refine hnull μ1 hlaw.prob1 (hlaw.indep1 i) fun c => ?_
    have hm : MeasurableSet {z : ℝ × R | z.1 = c} := measurable_fst (measurableSet_singleton c)
    have e : ∀ μ : Measure Y, μ {y | L i y = c} = (μ.map (own L D i)) {z | z.1 = c} := by
      intro μ; rw [Measure.map_apply hZ hm]; rfl
    rw [e, hlaw.tilt i]
    exact withDensity_absolutelyContinuous _ _ (by rw [← e]; exact hlaw.atomless i c)
  have hP : mix μ0 μ1 (Prod.snd ⁻¹' {y | L i y = F (rest L D i y)}) = 0 :=
    mix_snd μ0 μ1 _ h0 h1
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hP,
    tendsto_belief nbrs L D q self hq hL hD μ0 μ1 hlaw i] with ω hne hlim ⟨hplay, hhalf⟩
  apply hne
  show L i ω.2 = F (rest L D i ω.2)
  rw [hhalf] at hlim
  have hseen : ∀ t, seen nbrs L D q i t ω.2 = heldSeen nbrs q i a t (rest L D i ω.2) := by
    intro t
    funext s m
    exact (held_eq_play nbrs L D q i a ω.2 t (fun r _ => hplay r) s.val s.isLt m.val).symm
  set x := L i ω.2 with hx
  have hb : ∀ t, belief nbrs L D q self μ0 μ1 i t ω
      = Real.exp x * g μ1 t (rest L D i ω.2)
        / (Real.exp x * g μ1 t (rest L D i ω.2) + g μ0 t (rest L D i ω.2)) := by
    intro t
    have hfin : ∀ μ : Measure Y, IsProbabilityMeasure μ → ∀ h : Hist nbrs i t,
        othersProb nbrs L D q self μ i t h ≠ ∞ := fun μ _ h => measure_ne_top _ _
    unfold belief post
    rw [ENNReal.toReal_div, ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin μ1 hlaw.prob1 _))
      (hfin μ0 hlaw.prob0 _), ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
      hseen t]
    rfl
  have hratio : Tendsto (fun t => Real.exp x * (g μ1 t (rest L D i ω.2) / g μ0 t (rest L D i ω.2)))
      atTop (𝓝 1) := by
    have h2 : Tendsto (fun t => belief nbrs L D q self μ0 μ1 i t ω
        / (1 - belief nbrs L D q self μ0 μ1 i t ω)) atTop (𝓝 ((1 / 2) / (1 - 1 / 2))) :=
      hlim.div (tendsto_const_nhds.sub hlim) (by norm_num)
    rw [show ((1 / 2 : ℝ) / (1 - 1 / 2)) = 1 by norm_num] at h2
    refine h2.congr' ?_
    filter_upwards [hlim.eventually_const_lt (show (1 / 4 : ℝ) < 1 / 2 by norm_num),
      hlim.eventually_lt_const (show (1 / 2 : ℝ) < 3 / 4 by norm_num)] with t hlo hhi
    rw [hb t] at hlo hhi ⊢
    have hA0 : 0 ≤ g μ1 t (rest L D i ω.2) := ENNReal.toReal_nonneg
    have hB0 : 0 ≤ g μ0 t (rest L D i ω.2) := ENNReal.toReal_nonneg
    set A := g μ1 t (rest L D i ω.2)
    set B := g μ0 t (rest L D i ω.2)
    have he := Real.exp_pos x
    have hsum : Real.exp x * A + B ≠ 0 := by
      intro hz; rw [hz, div_zero] at hlo; norm_num at hlo
    have hBne : B ≠ 0 := by
      intro hz
      rw [hz, add_zero] at hhi hsum
      rw [div_self hsum] at hhi; norm_num at hhi
    rw [one_sub_div hsum, div_div_div_cancel_right₀ hsum, add_sub_cancel_left, mul_div_assoc]
  have hlog : Tendsto (fun t => Real.log (g μ1 t (rest L D i ω.2) / g μ0 t (rest L D i ω.2)))
      atTop (𝓝 (-x)) := by
    have h3 := (hratio.log one_ne_zero)
    rw [Real.log_one] at h3
    have h4 := h3.sub_const x
    rw [zero_sub] at h4
    refine h4.congr' ?_
    filter_upwards [hratio.eventually_const_lt zero_lt_one] with t ht
    have hr : g μ1 t (rest L D i ω.2) / g μ0 t (rest L D i ω.2) ≠ 0 := by
      intro hz; rw [hz, mul_zero] at ht; exact lt_irrefl _ ht
    rw [Real.log_mul (Real.exp_ne_zero _) hr, Real.log_exp]; ring
  rw [hFdef]
  simp only [hlog.liminf_eq, neg_neg]

/-- **Theorem E.3, the part whose printed proof needs a repair.** For every strategy profile,
in equilibrium or not: if the limit belief of `i` is one half, then `i` takes both actions
infinitely often, almost surely. -/
theorem both_of_half [Countable V] (i : V) : ∀ᵐ ω ∂(mix μ0 μ1),
    (mix μ0 μ1)[stateInd | info nbrs L D q i] ω = (1 / 2 : ℝ) →
      ∀ b, ∃ᶠ t in atTop, play nbrs L D q ω.2 t i = b := by
  -- the sequences in which one action is taken only finitely often form a countable family
  let a : (Σ N : ℕ, Bool × (Fin N → Bool)) → ℕ → Bool := fun p t =>
    if h : t < p.1 then p.2.2 ⟨t, h⟩ else p.2.1
  have h := ae_all_iff.2 fun p => measure_eq_zero_iff_ae_notMem.1
    (null_sequence nbrs L D q self hq hL hD μ0 μ1 hlaw i (a p))
  filter_upwards [h] with ω h hhalf b
  by_contra hfreq
  rw [not_frequently, eventually_atTop] at hfreq
  obtain ⟨N, hN⟩ := hfreq
  refine h ⟨N, !b, fun t => play nbrs L D q ω.2 t.val i⟩ ⟨fun t => ?_, hhalf⟩
  simp only [a]
  split
  · rfl
  · rename_i ht
    have h2 := hN t (not_lt.1 ht)
    revert h2
    cases play nbrs L D q ω.2 t i <;> cases b <;> simp

end Game

section Equilibrium

variable {V : Type*} [DecidableEq V] (nbrs : V → Finset V)
variable {R : Type*} [MeasurableSpace R]
variable {Y : Type*} [MeasurableSpace Y] (L : V → Y → ℝ) (D : V → Y → R)
  (q : Profile nbrs (R := R))

/-! ### Equilibrium, and the article's Theorem 5.2 -/

/-- The probability that `i` chooses the true state at time `t`. -/
def stageProb (μ0 μ1 : Measure Y) (q : Profile nbrs (R := R)) (i : V) (t : ℕ) : ℝ :=
  (mix μ0 μ1).real {ω | play nbrs L D q ω.2 t i = ω.1}

/-- The article's utility: the discounted probability of choosing the true state. -/
def utility (μ0 μ1 : Measure Y) (lam : ℝ) (q : Profile nbrs (R := R)) (i : V) : ℝ :=
  ∑' t : ℕ, (1 - lam) * lam ^ t * stageProb nbrs L D μ0 μ1 q i t

/-- Nash equilibrium: no agent gains by replacing the own strategy. The new strategy may use the
own signal, the own private draw and the observed history. -/
def IsNash (μ0 μ1 : Measure Y) (lam : ℝ) (q : Profile nbrs (R := R)) : Prop :=
  ∀ (i : V) (r : ∀ t : ℕ, ℝ → R → Hist nbrs i t → Bool),
    (∀ t h, Measurable (fun z : ℝ × R => r t z.1 z.2 h)) →
    utility nbrs L D μ0 μ1 lam (Function.update q i r) i ≤ utility nbrs L D μ0 μ1 lam q i

/-- The strategy of `i` which switches to the constant action `b` for good at time `t0`, if the
own data and the history at `t0` lie in `Γ`. -/
def switchTo (q : Profile nbrs (R := R)) (i : V) (t0 : ℕ) (Γ : Set ((ℝ × R) × Hist nbrs i t0))
    [DecidablePred (· ∈ Γ)] (b : Bool) : ∀ t : ℕ, ℝ → R → Hist nbrs i t → Bool :=
  fun t x d h =>
    if ht : t0 ≤ t then
      if ((x, d), fun s m => h ⟨s.val, s.isLt.trans_le ht⟩ m) ∈ Γ then b else q i t x d h
    else q i t x d h

lemma play_switch_before (i : V) (t0 : ℕ) (Γ : Set ((ℝ × R) × Hist nbrs i t0))
    [DecidablePred (· ∈ Γ)] (b : Bool) (y : Y) :
    ∀ s < t0, ∀ j,
      play nbrs L D (Function.update q i (switchTo nbrs q i t0 Γ b)) y s j
        = play nbrs L D q y s j := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs j
    rw [play_eq, play_eq nbrs L D q]
    have e : (fun (r : Fin s) (m : {m : V // m ∈ nbrs j}) =>
        play nbrs L D (Function.update q i (switchTo nbrs q i t0 Γ b)) y r.val m.val)
        = fun r m => play nbrs L D q y r.val m.val :=
      funext fun r => funext fun m => ih r.val r.isLt (r.isLt.trans hs) m.val
    rw [e]
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, switchTo, dite_eq_right (not_le.2 hs)]
    · rw [Function.update_of_ne hj]

lemma play_switch_outside (i : V) (t0 : ℕ) (Γ : Set ((ℝ × R) × Hist nbrs i t0))
    [DecidablePred (· ∈ Γ)] (b : Bool) (y : Y)
    (hy : (own L D i y, seen nbrs L D q i t0 y) ∉ Γ) :
    ∀ s j, play nbrs L D (Function.update q i (switchTo nbrs q i t0 Γ b)) y s j
        = play nbrs L D q y s j := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro j
    rw [play_eq, play_eq nbrs L D q]
    have e : (fun (r : Fin s) (m : {m : V // m ∈ nbrs j}) =>
        play nbrs L D (Function.update q i (switchTo nbrs q i t0 Γ b)) y r.val m.val)
        = fun r m => play nbrs L D q y r.val m.val :=
      funext fun r => funext fun m => ih r.val r.isLt m.val
    rw [e]
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, switchTo]
      split
      · rw [if_neg (by exact hy)]
      · rfl
    · rw [Function.update_of_ne hj]

lemma play_switch_inside (i : V) (t0 : ℕ) (Γ : Set ((ℝ × R) × Hist nbrs i t0))
    [DecidablePred (· ∈ Γ)] (b : Bool) (y : Y)
    (hy : (own L D i y, seen nbrs L D q i t0 y) ∈ Γ) (s : ℕ) (hs : t0 ≤ s) :
    play nbrs L D (Function.update q i (switchTo nbrs q i t0 Γ b)) y s i = b := by
  rw [play_eq, Function.update_self, switchTo, dite_eq_left hs, if_pos]
  have e : (fun (r : Fin t0) (m : {m : V // m ∈ nbrs i}) =>
      play nbrs L D (Function.update q i (switchTo nbrs q i t0 Γ b)) y r.val m.val)
      = seen nbrs L D q i t0 y :=
    funext fun r => funext fun m => play_switch_before nbrs L D q i t0 Γ b y r.val r.isLt m.val
  rw [e]; exact hy

lemma measurable_switch (i : V) (t0 : ℕ) (Γ : Set ((ℝ × R) × Hist nbrs i t0))
    [DecidablePred (· ∈ Γ)] (hΓ : MeasurableSet Γ) (b : Bool)
    (hq : ∀ i t h, Measurable (fun z : ℝ × R => q i t z.1 z.2 h)) (t : ℕ) (h : Hist nbrs i t) :
    Measurable (fun z : ℝ × R => switchTo nbrs q i t0 Γ b t z.1 z.2 h) := by
  unfold switchTo
  by_cases ht : t0 ≤ t
  · simp only [dif_pos ht]
    exact Measurable.ite (measurable_prodMk_right hΓ) measurable_const (hq i t h)
  · simp only [dif_neg ht]
    exact hq i t h

lemma measurableSet_stage (hq : ∀ i t h, Measurable (fun z : ℝ × R => q i t z.1 z.2 h))
    (hL : ∀ i, Measurable (L i)) (hD : ∀ i, Measurable (D i)) (i : V) (t : ℕ) :
    MeasurableSet {ω : Bool × Y | play nbrs L D q ω.2 t i = ω.1} :=
  measurableSet_eq_fun ((measurable_play nbrs L D q hq hL hD t i).comp measurable_snd)
    measurable_fst

lemma summable_utility (μ0 μ1 : Measure Y) [IsProbabilityMeasure μ0] [IsProbabilityMeasure μ1]
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) (q : Profile nbrs (R := R)) (i : V) :
    Summable (fun t : ℕ => (1 - lam) * lam ^ t * stageProb nbrs L D μ0 μ1 q i t) := by
  have hc : ∀ t : ℕ, 0 ≤ (1 - lam) * lam ^ t := fun t =>
    mul_nonneg (by linarith) (pow_nonneg h0 t)
  refine Summable.of_nonneg_of_le (fun t => mul_nonneg (hc t) measureReal_nonneg)
    (fun t => ?_) ((summable_geometric_of_lt_one h0 h1).mul_left (1 - lam))
  calc (1 - lam) * lam ^ t * stageProb nbrs L D μ0 μ1 q i t
      ≤ (1 - lam) * lam ^ t * 1 := mul_le_mul_of_nonneg_left measureReal_le_one (hc t)
    _ = _ := mul_one _

/-- What equilibrium gives: on a set which `i` can tell apart at time `t0`, switching to a constant
action from then on is not better than the strategy. -/
lemma switch_not_better (μ0 μ1 : Measure Y) [IsProbabilityMeasure μ0] [IsProbabilityMeasure μ1]
    (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    (hq : ∀ i t h, Measurable (fun z : ℝ × R => q i t z.1 z.2 h))
    (hL : ∀ i, Measurable (L i)) (hD : ∀ i, Measurable (D i))
    (hN : IsNash nbrs L D μ0 μ1 lam q) (i : V) (t0 : ℕ)
    (Γ : Set ((ℝ × R) × Hist nbrs i t0)) (hΓ : MeasurableSet Γ) (b : Bool) :
    let G : Set (Bool × Y) := {ω | (own L D i ω.2, seen nbrs L D q i t0 ω.2) ∈ Γ}
    ∑' k : ℕ, lam ^ k * ((mix μ0 μ1).real (G ∩ {ω | ω.1 = b})
      - (mix μ0 μ1).real (G ∩ {ω | play nbrs L D q ω.2 (t0 + k) i = ω.1})) ≤ 0 := by
  classical
  intro G
  set q' := Function.update q i (switchTo nbrs q i t0 Γ b) with hq'def
  have hq' : ∀ i t h, Measurable (fun z : ℝ × R => q' i t z.1 z.2 h) := by
    intro j t h
    by_cases hj : j = i
    · subst hj
      simp only [hq'def, Function.update_self]
      exact measurable_switch nbrs q j t0 Γ hΓ b hq t h
    · simp only [hq'def, Function.update_of_ne hj]
      exact hq j t h
  have hG : MeasurableSet G :=
    (((measurable_own L D hL hD i).prodMk (measurable_seen nbrs L D q hq hL hD i t0)).comp
      measurable_snd) hΓ
  have hgain := hN i (switchTo nbrs q i t0 Γ b)
    (measurable_switch nbrs q i t0 Γ hΓ b hq)
  rw [← hq'def] at hgain
  set d : ℕ → ℝ := fun t => (1 - lam) * lam ^ t * stageProb nbrs L D μ0 μ1 q' i t
    - (1 - lam) * lam ^ t * stageProb nbrs L D μ0 μ1 q i t with hddef
  have hs' := summable_utility nbrs L D μ0 μ1 lam h0.le h1 q' i
  have hs := summable_utility nbrs L D μ0 μ1 lam h0.le h1 q i
  have hd : Summable d := hs'.sub hs
  have hsum : ∑' t, d t ≤ 0 := by
    rw [hs'.tsum_sub hs]
    exact sub_nonpos.2 hgain
  have hbefore : ∀ t < t0, d t = 0 := by
    intro t ht
    have : stageProb nbrs L D μ0 μ1 q' i t = stageProb nbrs L D μ0 μ1 q i t := by
      unfold stageProb
      congr 1
      ext ω
      simp only [mem_ofPred_eq, hq'def, play_switch_before nbrs L D q i t0 Γ b ω.2 t ht i]
    simp only [hddef, this, sub_self]
  have hafter : ∀ k, d (k + t0) = ((1 - lam) * lam ^ t0) *
      (lam ^ k * ((mix μ0 μ1).real (G ∩ {ω | ω.1 = b})
        - (mix μ0 μ1).real (G ∩ {ω | play nbrs L D q ω.2 (t0 + k) i = ω.1}))) := by
    intro k
    have split : ∀ p : Profile nbrs (R := R), stageProb nbrs L D μ0 μ1 p i (k + t0)
        = (mix μ0 μ1).real (G ∩ {ω | play nbrs L D p ω.2 (k + t0) i = ω.1})
          + (mix μ0 μ1).real ({ω | play nbrs L D p ω.2 (k + t0) i = ω.1} \ G) := by
      intro p
      unfold stageProb
      rw [inter_comm, measureReal_inter_add_diff hG]
    have hin : G ∩ {ω | play nbrs L D q' ω.2 (k + t0) i = ω.1} = G ∩ {ω | ω.1 = b} := by
      ext ω
      refine and_congr_right fun hω => ?_
      simp only [mem_ofPred_eq, hq'def,
        play_switch_inside nbrs L D q i t0 Γ b ω.2 hω (k + t0) (Nat.le_add_left _ _)]
      exact eq_comm
    have hout : {ω : Bool × Y | play nbrs L D q' ω.2 (k + t0) i = ω.1} \ G
        = {ω | play nbrs L D q ω.2 (k + t0) i = ω.1} \ G := by
      ext ω
      refine and_congr_left fun hω => ?_
      simp only [mem_ofPred_eq, hq'def, play_switch_outside nbrs L D q i t0 Γ b ω.2 hω]
    simp only [hddef, split q', split q, hin, hout]
    rw [Nat.add_comm k t0, pow_add]
    ring
  have htail : ∑' t, d t = ∑' k, d (k + t0) := by
    rw [← hd.sum_add_tsum_nat_add t0,
      Finset.sum_eq_zero fun t ht => hbefore t (Finset.mem_range.1 ht), zero_add]
  rw [htail] at hsum
  simp only [hafter] at hsum
  rw [tsum_mul_left] at hsum
  have hpos : 0 < (1 - lam) * lam ^ t0 := mul_pos (by linarith) (pow_pos h0 _)
  by_contra hcon
  exact absurd hsum (not_le.2 (mul_pos hpos (not_le.1 hcon)))

variable (self : ∀ i, i ∈ nbrs i) (μ0 μ1 : Measure Y) (hlaw : Laws L D μ0 μ1)
  (hq : ∀ i t h, Measurable (fun z : ℝ × R => q i t z.1 z.2 h))
  (hL : ∀ i, Measurable (L i)) (hD : ∀ i, Measurable (D i))
include self hlaw hq hL hD

/-- The probability of a set known at time `t` together with a state, from the belief. -/
lemma real_inter_state [Countable V] (i : V) (t : ℕ) (s : Set (Bool × Y))
    (hs : MeasurableSet[infoAt nbrs L D q i t] s) (c : Bool) :
    (mix μ0 μ1).real (s ∩ {ω | ω.1 = c})
      = ∫ ω in s, (if c then belief nbrs L D q self μ0 μ1 i t ω
          else 1 - belief nbrs L D q self μ0 μ1 i t ω) ∂(mix μ0 μ1) := by
  have := hlaw.prob0
  have := hlaw.prob1
  have hs' : MeasurableSet s := infoAt_le nbrs L D q hq hL hD i t s hs
  have htrue : MeasurableSet {ω : Bool × Y | ω.1 = true} :=
    measurable_fst (measurableSet_singleton true)
  have hb : ∫ ω in s, belief nbrs L D q self μ0 μ1 i t ω ∂(mix μ0 μ1)
      = (mix μ0 μ1).real (s ∩ {ω | ω.1 = true}) := by
    rw [setIntegral_belief nbrs L D q self hq hL hD μ0 μ1 hlaw i t s hs]
    have e : (stateInd : Bool × Y → ℝ) = {ω : Bool × Y | ω.1 = true}.indicator 1 := by
      funext ω
      cases h : ω.1 <;> simp [stateInd, h]
    rw [e, integral_indicator_one htrue, measureReal_restrict_apply htrue, inter_comm]
  cases c
  · have e : s ∩ {ω : Bool × Y | ω.1 = false} = s \ {ω | ω.1 = true} := by
      ext ω; simp
    simp only [Bool.false_eq_true, if_false]
    rw [e, integral_sub (integrable_const _)
      (integrable_belief nbrs L D q self hq hL hD μ0 μ1 hlaw i t).restrict, hb,
      setIntegral_const, smul_eq_mul, mul_one, ← measureReal_inter_add_diff (s := s) htrue]
    ring
  · simp only [if_true]; exact hb.symm

/-- **Theorem 5.2 of the article** (there after Rosenberg, Solan and Vieille), proved from the
equilibrium property: an action which `i` takes infinitely often is optimal in the limit. -/
theorem limit_optimal [Countable V] (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    (hN : IsNash nbrs L D μ0 μ1 lam q) (i : V) : ∀ᵐ ω ∂(mix μ0 μ1), ∀ a : Bool,
      (∃ᶠ t in atTop, play nbrs L D q ω.2 t i = a) →
        (1 / 2 : ℝ) ≤ (if a then (mix μ0 μ1)[stateInd | info nbrs L D q i] ω
          else 1 - (mix μ0 μ1)[stateInd | info nbrs L D q i] ω) := by
  have := hlaw.prob0
  have := hlaw.prob1
  set P := mix μ0 μ1 with hPdef
  set p := P[stateInd | info nbrs L D q i] with hpdef
  set β := belief nbrs L D q self μ0 μ1 i with hβdef
  -- it is enough that, for each margin, the set where the other state is better is null
  have hnull : ∀ (b : Bool) (n : ℕ), P {ω | (∃ᶠ t in atTop, play nbrs L D q ω.2 t i = !b) ∧
      (1 / 2 : ℝ) + 1 / (n + 1) < (if b then p ω else 1 - p ω)} = 0 := by
    intro b n
    set ε : ℝ := 1 / (n + 1) with hεdef
    have hε : 0 < ε := by positivity
    set K := {ω : Bool × Y | (∃ᶠ t in atTop, play nbrs L D q ω.2 t i = !b) ∧
      (1 / 2 : ℝ) + ε < (if b then p ω else 1 - p ω)} with hKdef
    -- the oscillation of the belief after time `N`
    set W : ℕ → Bool × Y → ℝ := fun N ω => ⨆ m : ℕ × ℕ, |β (N + m.1) ω - β (N + m.2) ω| with hWdef
    have hβm : ∀ t, Measurable (β t) := fun t =>
      measurable_belief nbrs L D q self hq hL hD μ0 μ1 i t
    have hβ01 : ∀ t ω, 0 ≤ β t ω ∧ β t ω ≤ 1 := fun t ω =>
      belief_mem nbrs L D q self μ0 μ1 i t ω
    have hdiff : ∀ t s ω, |β t ω - β s ω| ≤ 1 := by
      intro t s ω
      rw [abs_sub_le_iff]
      have h1 := hβ01 t ω
      have h2 := hβ01 s ω
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hbdd : ∀ N ω, BddAbove (range fun m : ℕ × ℕ => |β (N + m.1) ω - β (N + m.2) ω|) :=
      fun N ω => ⟨1, by rintro _ ⟨m, rfl⟩; exact hdiff _ _ _⟩
    have hWm : ∀ N, Measurable (W N) := fun N =>
      Measurable.iSup fun m => ((hβm _).sub (hβm _)).norm
    have hW0 : ∀ N ω, 0 ≤ W N ω := fun N ω => Real.iSup_nonneg fun _ => abs_nonneg _
    have hW1 : ∀ N ω, W N ω ≤ 1 := fun N ω => ciSup_le fun _ => hdiff _ _ _
    have hWi : ∀ N, Integrable (W N) P := fun N =>
      Integrable.of_bound (hWm N).aestronglyMeasurable 1
        (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (hW0 N ω)]; exact hW1 N ω)
    have hconv : ∀ᵐ ω ∂P, Tendsto (fun t => β t ω) atTop (𝓝 (p ω)) :=
      tendsto_belief nbrs L D q self hq hL hD μ0 μ1 hlaw i
    have hWlim : Tendsto (fun N => ∫ ω, W N ω ∂P) atTop (𝓝 0) := by
      have := tendsto_integral_of_dominated_convergence (μ := P) (F := W) (f := fun _ => (0 : ℝ))
        (fun _ => (1 : ℝ)) (fun N => (hWm N).aestronglyMeasurable) (integrable_const _)
        (fun N => ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (hW0 N ω)]; exact hW1 N ω)
        (by
          filter_upwards [hconv] with ω hω
          rw [Metric.tendsto_atTop]
          intro δ hδ
          obtain ⟨N0, hN0⟩ := Metric.cauchySeq_iff.1 hω.cauchySeq (δ / 2) (half_pos hδ)
          refine ⟨N0, fun N hN => ?_⟩
          rw [Real.dist_0_eq_abs, abs_of_nonneg (hW0 N ω)]
          refine lt_of_le_of_lt (ciSup_le fun m => ?_) (half_lt_self hδ)
          have := hN0 (N + m.1) (by omega) (N + m.2) (by omega)
          rw [Real.dist_eq] at this
          exact this.le)
      simpa using this
    -- the first time after `N` at which `i` plays `!b` although `b` looks clearly better
    set val : (t : ℕ) → (ℝ × R) × Hist nbrs i t → ℝ := fun t z =>
      if b then (post nbrs L D q self μ0 μ1 i t z).toReal
      else 1 - (post nbrs L D q self μ0 μ1 i t z).toReal with hvaldef
    set cond : (t : ℕ) → Set ((ℝ × R) × Hist nbrs i t) := fun t =>
      {z | q i t z.1.1 z.1.2 z.2 = !b ∧ 1 / 2 + ε < val t z} with hconddef
    have hcondm : ∀ t, MeasurableSet (cond t) := by
      intro t
      have hv : Measurable (val t) := by
        have hp := (measurable_post nbrs L D q self μ0 μ1 i t).ennreal_toReal
        cases b
        · simp only [hvaldef, Bool.false_eq_true, if_false]; exact measurable_const.sub hp
        · simp only [hvaldef, if_true]; exact hp
      exact ((measurable_apply_hist nbrs q i t (hq i t)) (measurableSet_singleton (!b))).inter
        (hv (measurableSet_Ioi (a := 1 / 2 + ε)))
    have hestimate : ∀ N : ℕ, P.real K * (2 * ε * (1 - lam)) ≤ ∫ ω, W N ω ∂P := by
      intro N
      set cut : (t s : ℕ) → s < t → (ℝ × R) × Hist nbrs i t → (ℝ × R) × Hist nbrs i s :=
        fun t s h z => (z.1, fun r m => z.2 ⟨r.val, r.isLt.trans h⟩ m) with hcutdef
      have hcutm : ∀ t s h, Measurable (cut t s h) := fun t s h =>
        measurable_fst.prodMk (Measurable.of_eval fun r => Measurable.of_eval fun m =>
          (measurable_pi_apply m).comp ((measurable_pi_apply
            (⟨r.val, r.isLt.trans h⟩ : Fin t)).comp measurable_snd))
      set Γ : (k : ℕ) → Set ((ℝ × R) × Hist nbrs i (N + k)) := fun k =>
        cond (N + k) ∩ ⋂ j : Fin k, (cut (N + k) (N + j.val) (by have := j.isLt; omega)) ⁻¹'
          (cond (N + j.val))ᶜ with hΓdef
      have hΓm : ∀ k, MeasurableSet (Γ k) := fun k =>
        (hcondm _).inter (MeasurableSet.iInter fun j => hcutm (N + k) (N + j.val) (by have := j.isLt; omega) (hcondm _).compl)
      set C : ℕ → Set (Bool × Y) := fun k =>
        {ω | (own L D i ω.2, seen nbrs L D q i (N + k) ω.2) ∈ Γ k} with hCdef
      have hCinfo : ∀ k t, N + k ≤ t → MeasurableSet[infoAt nbrs L D q i t] (C k) :=
        fun k t h => infoAt_mono nbrs L D q i h _ ⟨Γ k, hΓm k, rfl⟩
      have hCm : ∀ k, MeasurableSet (C k) := fun k =>
        infoAt_le nbrs L D q hq hL hD i _ _ (hCinfo k _ le_rfl)
      have hmemC : ∀ k ω, ω ∈ C k ↔
          (own L D i ω.2, seen nbrs L D q i (N + k) ω.2) ∈ cond (N + k) ∧
          ∀ j < k, (own L D i ω.2, seen nbrs L D q i (N + j) ω.2) ∉ cond (N + j) := by
        intro k ω
        simp only [hCdef, hΓdef, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage,
          mem_compl_iff]
        exact and_congr_right fun _ => ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j.val j.isLt⟩
      have hdisj : Pairwise (Function.onFun Disjoint C) := by
        refine (pairwise_disjoint_on C).2 fun k l hkl => Set.disjoint_left.2 fun ω hk hl => ?_
        exact ((hmemC l ω).1 hl).2 k hkl ((hmemC k ω).1 hk).1
      have hcell : ∀ k, P.real (C k) * (2 * ε * (1 - lam)) ≤ ∫ ω in C k, W N ω ∂P := by
        intro k
        set t0 := N + k with ht0
        set v : ℕ → Bool × Y → ℝ := fun t ω => if b then β t ω else 1 - β t ω with hvdef
        have hvm : ∀ t, Measurable (v t) := by
          intro t
          cases b
          · simp only [hvdef, Bool.false_eq_true, if_false]; exact measurable_const.sub (hβm t)
          · simp only [hvdef, if_true]; exact hβm t
        have hv01 : ∀ t ω, 0 ≤ v t ω ∧ v t ω ≤ 1 := by
          intro t ω
          have h := hβ01 t ω
          simp only [hvdef]
          split
          · exact h
          · constructor <;> linarith [h.1, h.2]
        have hvi : ∀ t, Integrable (v t) P := fun t =>
          Integrable.of_bound (hvm t).aestronglyMeasurable 1
            (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (hv01 t ω).1]; exact (hv01 t ω).2)
        set M := P.real (C k ∩ {ω | ω.1 = b}) with hMdef
        have hM : M = ∫ ω in C k, v t0 ω ∂P :=
          real_inter_state nbrs L D q self μ0 μ1 hlaw hq hL hD i t0 _ (hCinfo k _ le_rfl) b
        have hvC : ∀ ω ∈ C k, 1 / 2 + ε < v t0 ω := fun ω hω => ((hmemC k ω).1 hω).1.2
        have hMlow : P.real (C k) * (1 / 2 + ε) ≤ M := by
          rw [hM, ← smul_eq_mul, ← setIntegral_const]
          exact setIntegral_mono_on (integrable_const _).integrableOn (hvi t0).integrableOn (hCm k)
            fun ω hω => (hvC ω hω).le
        -- the stage at `t0`: there `i` chooses `!b`
        have hfirst : P.real (C k ∩ {ω | play nbrs L D q ω.2 (t0 + 0) i = ω.1})
            = P.real (C k) - M := by
          have e : C k ∩ {ω | play nbrs L D q ω.2 (t0 + 0) i = ω.1} = C k \ {ω | ω.1 = b} := by
            ext ω
            refine and_congr_right fun hω => ?_
            have hp : play nbrs L D q ω.2 t0 i = !b := by
              rw [play_eq]; exact ((hmemC k ω).1 hω).1.1
            simp only [Nat.add_zero, mem_ofPred_eq, hp]
            cases ω.1 <;> cases b <;> simp
          have hb' : MeasurableSet {ω : Bool × Y | ω.1 = b} :=
            measurable_fst (measurableSet_singleton b)
          rw [e, hMdef, ← measureReal_inter_add_diff (s := C k) hb']
          ring
        -- later stages
        have hlater : ∀ m, P.real (C k ∩ {ω | play nbrs L D q ω.2 (t0 + m) i = ω.1})
            ≤ M + ∫ ω in C k, W N ω ∂P := by
          intro m
          set s := t0 + m with hs
          set Au : Set (Bool × Y) := {ω | play nbrs L D q ω.2 s i = true} with hAu
          have hAinfo : MeasurableSet[infoAt nbrs L D q i s] Au := by
            refine ⟨{z | q i s z.1.1 z.1.2 z.2 = true},
              (measurable_apply_hist nbrs q i s (hq i s)) (measurableSet_singleton true), ?_⟩
            ext ω
            simp only [hAu, mem_preimage, mem_ofPred_eq, play_eq nbrs L D q ω.2 s i]
            rfl
          have hAm : MeasurableSet Au := infoAt_le nbrs L D q hq hL hD i _ _ hAinfo
          have hCs : MeasurableSet[infoAt nbrs L D q i s] (C k) := hCinfo k s (by omega)
          have e1 : C k ∩ {ω | play nbrs L D q ω.2 s i = ω.1} ∩ Au
              = (C k ∩ Au) ∩ {ω | ω.1 = true} := by
            ext ω
            simp only [hAu, mem_inter_iff, mem_ofPred_eq]
            cases play nbrs L D q ω.2 s i <;> cases ω.1 <;> simp
          have e2 : (C k ∩ {ω | play nbrs L D q ω.2 s i = ω.1}) \ Au
              = (C k \ Au) ∩ {ω | ω.1 = false} := by
            ext ω
            simp only [hAu, mem_inter_iff, Set.mem_diff, mem_ofPred_eq]
            cases play nbrs L D q ω.2 s i <;> cases ω.1 <;> simp
          have h1 := real_inter_state nbrs L D q self μ0 μ1 hlaw hq hL hD i s _
            (@MeasurableSet.inter _ (infoAt nbrs L D q i s) _ _ hCs hAinfo) true
          have h2 := real_inter_state nbrs L D q self μ0 μ1 hlaw hq hL hD i s _
            (@MeasurableSet.diff _ (infoAt nbrs L D q i s) _ _ hCs hAinfo) false
          simp only [Bool.false_eq_true, if_false, if_true] at h1 h2
          rw [← measureReal_inter_add_diff (s := C k ∩ {ω | play nbrs L D q ω.2 s i = ω.1}) hAm,
            e1, e2, h1, h2, hM, ← integral_add (hvi t0).integrableOn (hWi N).integrableOn,
            ← integral_inter_add_sdiff (s := C k) (t := Au)
              (f := fun ω => v t0 ω + W N ω) hAm ((hvi t0).add (hWi N)).integrableOn]
          have hbound : ∀ ω ∈ C k, β s ω ≤ v t0 ω + W N ω ∧ 1 - β s ω ≤ v t0 ω + W N ω := by
            intro ω hω
            have hw : |β s ω - β t0 ω| ≤ W N ω := by
              have h := le_ciSup (hbdd N ω) (k + m, k)
              simpa only [hWdef, hs, ht0, Nat.add_assoc] using h
            have h3 := abs_sub_le_iff.1 hw
            have h4 := hvC ω hω
            simp only [hvdef] at h4 ⊢
            cases b
            · simp only [Bool.false_eq_true, if_false] at h4 ⊢
              constructor <;> linarith [h3.1, h3.2]
            · simp only [if_true] at h4 ⊢
              constructor <;> linarith [h3.1, h3.2]
          have hβi : Integrable (β s) P :=
            integrable_belief nbrs L D q self hq hL hD μ0 μ1 hlaw i s
          refine add_le_add
            (setIntegral_mono_on hβi.integrableOn ((hvi t0).add (hWi N)).integrableOn
              ((hCm k).inter hAm) fun ω hω => (hbound ω hω.1).1)
            (setIntegral_mono_on ((integrable_const (1 : ℝ)).sub hβi).integrableOn
              ((hvi t0).add (hWi N)).integrableOn ((hCm k).diff hAm)
              fun ω hω => (hbound ω hω.1).2)
        -- equilibrium
        have heq := switch_not_better nbrs L D q μ0 μ1 lam h0 h1 hq hL hD hN i t0 (Γ k) (hΓm k) b
        change ∑' m : ℕ, lam ^ m * (M - P.real (C k ∩ {ω | play nbrs L D q ω.2 (t0 + m) i = ω.1}))
          ≤ 0 at heq
        set E := ∫ ω in C k, W N ω ∂P with hEdef
        have hE0 : 0 ≤ E := setIntegral_nonneg (hCm k) fun ω _ => hW0 N ω
        set c : ℕ → ℝ := fun m => P.real (C k ∩ {ω | play nbrs L D q ω.2 (t0 + m) i = ω.1})
          with hcdef
        have hgeo := summable_geometric_of_lt_one h0.le h1
        have hsum : Summable (fun m => lam ^ m * (M - c m)) := by
          refine Summable.of_norm_bounded (hgeo.mul_right (|M| + 1)) fun m => ?_
          rw [norm_mul, Real.norm_of_nonneg (pow_nonneg h0.le m), Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add le_rfl ?_))
            (pow_nonneg h0.le m)
          rw [hcdef, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
        have htail : lam * (1 - lam)⁻¹ * (-E) ≤ ∑' m, lam ^ (m + 1) * (M - c (m + 1)) := by
          have hg : Summable (fun m => lam ^ (m + 1) * (-E)) :=
            ((summable_nat_add_iff 1).2 hgeo).mul_right _
          have e : ∑' m, lam ^ (m + 1) * (-E) = lam * (1 - lam)⁻¹ * (-E) := by
            rw [tsum_mul_right]
            simp only [pow_succ']
            rw [tsum_mul_left, tsum_geometric_of_lt_one h0.le h1]
          rw [← e]
          refine hg.tsum_le_tsum (fun m => ?_) ((summable_nat_add_iff 1).2 hsum)
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h0.le _)
          have := hlater (m + 1)
          simp only [hcdef]; linarith
        rw [hsum.tsum_eq_zero_add, pow_zero, one_mul, show c 0 = P.real (C k) - M from hfirst]
          at heq
        have h5 : (M - (P.real (C k) - M)) + lam * (1 - lam)⁻¹ * (-E) ≤ 0 :=
          (add_le_add le_rfl htail).trans heq
        have h6 : (1 - lam) * (2 * M - P.real (C k)) ≤ lam * E := by
          have h7 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 1 - lam by linarith)
          have h8 : (1 - lam) * (1 - lam)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
          have h9 : (1 - lam) * (M - (P.real (C k) - M) + lam * (1 - lam)⁻¹ * -E)
              = (1 - lam) * (2 * M - P.real (C k)) - lam * E * ((1 - lam) * (1 - lam)⁻¹) := by
            ring
          rw [h9, h8, mul_zero, mul_one] at h7
          linarith
        have h10 : lam * E ≤ E := mul_le_of_le_one_left hE0 h1.le
        have h11 : P.real (C k) * (2 * ε) ≤ 2 * M - P.real (C k) := by linarith
        calc P.real (C k) * (2 * ε * (1 - lam))
            = (1 - lam) * (P.real (C k) * (2 * ε)) := by ring
          _ ≤ (1 - lam) * (2 * M - P.real (C k)) :=
              mul_le_mul_of_nonneg_left h11 (by linarith)
          _ ≤ E := h6.trans h10
      -- the cells are disjoint and cover the set
      have hcover : ∀ᵐ ω ∂P, ω ∈ K → ω ∈ ⋃ k, C k := by
        filter_upwards [hconv] with ω hω hK
        obtain ⟨hfreq, hbetter⟩ := hK
        have hv : ∀ᶠ t in atTop, 1 / 2 + ε < (if b then β t ω else 1 - β t ω) := by
          cases b
          · simp only [Bool.false_eq_true, if_false] at hbetter ⊢
            exact (tendsto_const_nhds.sub hω).eventually_const_lt hbetter
          · simp only [if_true] at hbetter ⊢
            exact hω.eventually_const_lt hbetter
        obtain ⟨T, hT⟩ := eventually_atTop.1 hv
        obtain ⟨t, ht, hplay⟩ := frequently_atTop.1 hfreq (max T N)
        have hex : ∃ k, (own L D i ω.2, seen nbrs L D q i (N + k) ω.2) ∈ cond (N + k) := by
          refine ⟨t - N, ?_⟩
          rw [Nat.add_sub_cancel' ((le_max_right _ _).trans ht)]
          refine ⟨?_, hT t ((le_max_left _ _).trans ht)⟩
          rw [play_eq] at hplay
          exact hplay
        classical
        exact mem_iUnion.2 ⟨Nat.find hex,
          (hmemC _ _).2 ⟨Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩⟩
      have hU : MeasurableSet (⋃ k, C k) := MeasurableSet.iUnion hCm
      have hKU : P.real K ≤ P.real (⋃ k, C k) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hcover)
      have hsumC : HasSum (fun k => P.real (C k)) (P.real (⋃ k, C k)) := by
        have h := ENNReal.hasSum_toReal (f := fun k => P (C k))
          (by rw [← measure_iUnion hdisj hCm]; exact measure_ne_top _ _)
        rwa [← ENNReal.tsum_toReal_eq (fun k => measure_ne_top _ _),
          ← measure_iUnion hdisj hCm] at h
      have hsumW := hasSum_integral_iUnion hCm hdisj (hWi N).integrableOn
      have hfinal : P.real (⋃ k, C k) * (2 * ε * (1 - lam)) ≤ ∫ ω in ⋃ k, C k, W N ω ∂P :=
        hasSum_le hcell (hsumC.mul_right _) hsumW
      calc P.real K * (2 * ε * (1 - lam))
          ≤ P.real (⋃ k, C k) * (2 * ε * (1 - lam)) :=
            mul_le_mul_of_nonneg_right hKU (mul_nonneg (by positivity) (by linarith))
        _ ≤ ∫ ω in ⋃ k, C k, W N ω ∂P := hfinal
        _ ≤ ∫ ω, W N ω ∂P := setIntegral_le_integral (hWi N) (ae_of_all _ (hW0 N))
    have hzero : P.real K * (2 * ε * (1 - lam)) ≤ 0 := ge_of_tendsto' hWlim hestimate
    have hK0 : P.real K = 0 := by
      have hpos : 0 < 2 * ε * (1 - lam) := mul_pos (by positivity) (by linarith)
      exact le_antisymm (nonpos_of_mul_nonpos_left hzero hpos) measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hK0
  have h := ae_all_iff.2 fun b : Bool => ae_all_iff.2 fun n : ℕ =>
    measure_eq_zero_iff_ae_notMem.1 (hnull b n)
  filter_upwards [h] with ω h a hfreq
  by_contra hcon
  rw [not_le] at hcon
  have hflip : (1 / 2 : ℝ) < (if (!a) then p ω else 1 - p ω) := by
    cases a
    · simp only [Bool.false_eq_true, if_false, Bool.not_false, if_true] at hcon ⊢; linarith
    · simp only [if_true, Bool.not_true, Bool.false_eq_true, if_false] at hcon ⊢; linarith
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hflip)
  refine h (!a) n ⟨by rwa [Bool.not_not], ?_⟩
  linarith

/-- **Theorem E.3 of the article:** in every equilibrium the actions which `i` takes infinitely
often are exactly those which are optimal given all that `i` learns. -/
theorem theorem_E3 [Countable V] (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    (hN : IsNash nbrs L D μ0 μ1 lam q) (i : V) : ∀ᵐ ω ∂(mix μ0 μ1), ∀ a : Bool,
      (∃ᶠ t in atTop, play nbrs L D q ω.2 t i = a) ↔
        (if a then (1 / 2 : ℝ) ≤ (mix μ0 μ1)[stateInd | info nbrs L D q i] ω
          else (mix μ0 μ1)[stateInd | info nbrs L D q i] ω ≤ (1 / 2 : ℝ)) := by
  filter_upwards [limit_optimal nbrs L D q self μ0 μ1 hlaw hq hL hD lam h0 h1 hN i,
    both_of_half nbrs L D q self hq hL hD μ0 μ1 hlaw i] with ω h52 hboth a
  set p := (mix μ0 μ1)[stateInd | info nbrs L D q i] ω with hp
  have hopt : ∀ c : Bool, (∃ᶠ t in atTop, play nbrs L D q ω.2 t i = c) →
      (if c then (1 / 2 : ℝ) ≤ p else p ≤ (1 / 2 : ℝ)) := by
    intro c hc
    have h := h52 c hc
    cases c
    · simp only [Bool.false_eq_true, if_false] at h ⊢; linarith
    · simpa only [if_true] using h
  refine ⟨hopt a, fun ha => ?_⟩
  by_cases hhalf : p = (1 / 2 : ℝ)
  · exact hboth hhalf a
  have hsome : ∃ c : Bool, ∃ᶠ t in atTop, play nbrs L D q ω.2 t i = c := by
    by_contra hnone
    rw [not_exists] at hnone
    have h := (not_frequently.1 (hnone true)).and (not_frequently.1 (hnone false))
    obtain ⟨t, ht, hf⟩ := h.exists
    revert ht hf
    cases play nbrs L D q ω.2 t i <;> simp
  obtain ⟨c, hc⟩ := hsome
  have h2 := hopt c hc
  have e : c = a := by
    cases a <;> cases c <;> simp only [Bool.false_eq_true, if_false, if_true] at ha h2 ⊢
    · exact (hhalf (le_antisymm ha h2)).elim
    · exact (hhalf (le_antisymm h2 ha)).elim
  exact e ▸ hc

end Equilibrium

/-! ### The laws of the game satisfy the assumptions -/

/-- Replacing one coordinate by that of an independent copy keeps a product law. -/
lemma measurePreserving_exchange {ι X : Type*} [DecidableEq ι] [MeasurableSpace X]
    (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)] (i : ι) :
    MeasurePreserving (fun p : (ι → X) × (ι → X) => Function.update p.1 i (p.2 i))
      ((Measure.infinitePi μ).prod (Measure.infinitePi μ)) (Measure.infinitePi μ) := by
  have hm : Measurable (fun p : (ι → X) × (ι → X) => Function.update p.1 i (p.2 i)) := by
    refine Measurable.of_eval fun j => ?_
    by_cases h : j = i
    · subst h; simp only [Function.update_self]
      exact (measurable_pi_apply j).comp measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply j).comp measurable_fst
  refine ⟨hm, Measure.eq_infinitePi μ fun s t ht => ?_⟩
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun j _ => ht j)]
  have e : (fun p : (ι → X) × (ι → X) => Function.update p.1 i (p.2 i)) ⁻¹' Set.pi s t
      = Set.pi (s.erase i : Set ι) t ×ˢ (if i ∈ s then (fun y : ι → X => y i) ⁻¹' t i else univ) := by
    ext ⟨x, y⟩
    simp only [mem_preimage, mem_prod, Set.mem_pi, SetLike.mem_coe, Finset.mem_erase]
    constructor
    · intro h
      refine ⟨fun j hj => ?_, ?_⟩
      · have := h j hj.2
        rwa [Function.update_of_ne hj.1] at this
      · split
        · rename_i hi
          have := h i hi
          rwa [Function.update_self] at this
        · trivial
    · rintro ⟨h1, h2⟩ j hj
      by_cases hji : j = i
      · subst hji
        rw [if_pos hj] at h2
        rw [Function.update_self]; exact h2
      · rw [Function.update_of_ne hji]; exact h1 j ⟨hji, hj⟩
  rw [e, Measure.prod_prod, Measure.infinitePi_pi μ fun j _ => ht j]
  split
  · rename_i hi
    have : (Measure.infinitePi μ) ((fun y : ι → X => y i) ⁻¹' t i) = μ i (t i) :=
      (measurePreserving_eval_infinitePi μ i).measure_preimage (ht i).nullMeasurableSet
    rw [this, Finset.prod_erase_mul _ _ hi]
  · rename_i hi
    rw [measure_univ, mul_one, Finset.erase_eq_of_notMem hi]

/-- Exchanging the two middle factors of a product of four probability measures. -/
lemma measurePreserving_middle_swap {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (a : Measure A) (b : Measure B) (c : Measure C)
    (d : Measure D) [IsProbabilityMeasure a] [IsProbabilityMeasure b] [IsProbabilityMeasure c]
    [IsProbabilityMeasure d] :
    MeasurePreserving (fun p : (A × B) × (C × D) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have h1 := measurePreserving_prodAssoc a b (c.prod d)
  have h2 := (MeasurePreserving.id a).prod ((measurePreserving_prodAssoc b c d).symm
    MeasurableEquiv.prodAssoc)
  have h3 := (MeasurePreserving.id a).prod
    ((Measure.measurePreserving_swap (μ := b) (ν := c)).prod (MeasurePreserving.id d))
  have h4 := (MeasurePreserving.id a).prod (measurePreserving_prodAssoc c b d)
  have h5 := (measurePreserving_prodAssoc a c (b.prod d)).symm MeasurableEquiv.prodAssoc
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

/-- Independence from a measure preserving exchange of two independent copies. -/
lemma indepFun_of_exchange {Y A B : Type*} [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace B] (μ : Measure Y) [IsProbabilityMeasure μ] (Z : Y → A) (W : Y → B)
    (hZ : Measurable Z) (hW : Measurable W) (U : Y × Y → Y)
    (hU : MeasurePreserving U (μ.prod μ) μ) (h1 : ∀ p, Z (U p) = Z p.2)
    (h2 : ∀ p, W (U p) = W p.1) : IndepFun Z W μ := by
  refine indepFun_iff_measure_inter_preimage_eq_mul.2 fun s t hs ht => ?_
  rw [← hU.measure_preimage ((hZ hs).inter (hW ht)).nullMeasurableSet]
  have e : U ⁻¹' (Z ⁻¹' s ∩ W ⁻¹' t) = (W ⁻¹' t) ×ˢ (Z ⁻¹' s) := by
    ext p
    simp only [mem_preimage, mem_inter_iff, mem_prod, h1, h2]
    exact and_comm
  rw [e, Measure.prod_prod, mul_comm]

section ProductLaws

variable {V : Type*} [DecidableEq V] [Countable V] {R : Type*} [MeasurableSpace R]
  (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀]

/-- Independent signals and independent private draws satisfy `Laws`. -/
theorem laws_product (hno : ∀ x : ℝ, ν₀ {x} = 0)
    (hexp1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂ν₀ = 1)
    (κ : V → Measure R) [∀ i, IsProbabilityMeasure (κ i)] :
    Laws (Y := (V → ℝ) × (V → R)) (fun i p => p.1 i) (fun i p => p.2 i)
      ((Measure.infinitePi fun _ : V => ν₀).prod (Measure.infinitePi κ))
      ((Measure.infinitePi fun _ : V => tilt ν₀).prod (Measure.infinitePi κ)) := by
  have htilt : IsProbabilityMeasure (tilt ν₀) := isProb_tilt ν₀ hexp1
  have hind : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (i : V),
      IndepFun (own (fun i (p : (V → ℝ) × (V → R)) => p.1 i) (fun i p => p.2 i) i)
        (rest (fun i (p : (V → ℝ) × (V → R)) => p.1 i) (fun i p => p.2 i) i)
        ((Measure.infinitePi fun _ : V => ν).prod (Measure.infinitePi κ)) := by
    intro ν _ i
    refine indepFun_of_exchange _ _ _
      (measurable_own _ _ (fun i => (measurable_pi_apply i).comp measurable_fst)
        (fun i => (measurable_pi_apply i).comp measurable_snd) i)
      (measurable_rest _ _ (fun i => (measurable_pi_apply i).comp measurable_fst)
        (fun i => (measurable_pi_apply i).comp measurable_snd) i)
      (fun p => (Function.update p.1.1 i (p.2.1 i), Function.update p.1.2 i (p.2.2 i))) ?_ ?_ ?_
    · have h1 := measurePreserving_exchange (fun _ : V => ν) i
      have h2 := measurePreserving_exchange κ i
      exact (h1.prod h2).comp (measurePreserving_middle_swap
        (Measure.infinitePi fun _ : V => ν) (Measure.infinitePi κ)
        (Measure.infinitePi fun _ : V => ν) (Measure.infinitePi κ))
    · intro p
      simp only [own, Function.update_self]
    · intro p
      funext j
      simp only [rest, Function.update_of_ne j.2]
  have hown : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (i : V),
      ((Measure.infinitePi fun _ : V => ν).prod (Measure.infinitePi κ)).map
        (own (fun i (p : (V → ℝ) × (V → R)) => p.1 i) (fun i p => p.2 i) i) = ν.prod (κ i) := by
    intro ν _ i
    have e : own (fun i (p : (V → ℝ) × (V → R)) => p.1 i) (fun i p => p.2 i) i
        = Prod.map (fun x : V → ℝ => x i) (fun r : V → R => r i) := rfl
    rw [e, ← Measure.map_prod_map _ _ (measurable_pi_apply i) (measurable_pi_apply i),
      (measurePreserving_eval_infinitePi (fun _ : V => ν) i).map_eq,
      (measurePreserving_eval_infinitePi κ i).map_eq]
  have he : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp x) :=
    Real.measurable_exp.ennreal_ofReal
  refine ⟨inferInstance, inferInstance, fun i => hind ν₀ i, fun i => hind (tilt ν₀) i,
    fun i => ?_, fun i c => ?_⟩
  · rw [hown, hown, tilt, prod_withDensity_left he]
  · have e : {y : (V → ℝ) × (V → R) | y.1 i = c} = ((fun x : V → ℝ => x i) ⁻¹' {c}) ×ˢ univ := by
      ext; simp
    rw [e, Measure.prod_prod, (measurePreserving_eval_infinitePi (fun _ : V => ν₀) i).measure_preimage
      (measurableSet_singleton c).nullMeasurableSet, hno, zero_mul]

/-- Independent signals alone (pure strategies) satisfy `Laws`. -/
theorem laws_pure {n : ℕ} (hno : ∀ x : ℝ, ν₀ {x} = 0)
    (hexp1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂ν₀ = 1) :
    Laws (Y := Fin n → ℝ) (R := Unit) (fun i x => x i) (fun _ _ => ())
      (sigLaw0 ν₀) (sigLaw1 ν₀) := by
  have htilt : IsProbabilityMeasure (tilt ν₀) := isProb_tilt ν₀ hexp1
  have he : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp x) :=
    Real.measurable_exp.ennreal_ofReal
  have h0 : sigLaw0 (n := n) ν₀ = Measure.infinitePi fun _ : Fin n => ν₀ := by
    rw [Measure.infinitePi_eq_pi]; rfl
  have h1 : sigLaw1 (n := n) ν₀ = Measure.infinitePi fun _ : Fin n => tilt ν₀ := by
    rw [Measure.infinitePi_eq_pi]
    exact (pi_withDensity_exp (fun _ : Fin n => ν₀) (fun _ x => x) (fun _ => measurable_id)
      (fun _ => hexp1)).symm
  rw [h0, h1]
  have hind : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (i : Fin n),
      IndepFun (own (R := Unit) (fun i (x : Fin n → ℝ) => x i) (fun _ _ => ()) i)
        (rest (R := Unit) (fun i (x : Fin n → ℝ) => x i) (fun _ _ => ()) i)
        (Measure.infinitePi fun _ : Fin n => ν) := by
    intro ν _ i
    refine indepFun_of_exchange _ _ _
      (measurable_own _ _ (fun i => measurable_pi_apply i) (fun _ => measurable_const) i)
      (measurable_rest _ _ (fun i => measurable_pi_apply i) (fun _ => measurable_const) i)
      (fun p => Function.update p.1 i (p.2 i)) (measurePreserving_exchange (fun _ => ν) i) ?_ ?_
    · intro p
      simp only [own, Function.update_self]
    · intro p
      funext j
      simp only [rest, Function.update_of_ne j.2]
  have hown : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (i : Fin n),
      (Measure.infinitePi fun _ : Fin n => ν).map
        (own (R := Unit) (fun i (x : Fin n → ℝ) => x i) (fun _ _ => ()) i)
        = ν.prod (Measure.dirac ()) := by
    intro ν _ i
    have e : own (R := Unit) (fun i (x : Fin n → ℝ) => x i) (fun _ _ => ()) i
        = (fun a : ℝ => (a, ())) ∘ fun x : Fin n → ℝ => x i := rfl
    have hg : Measurable (fun a : ℝ => (a, ())) := measurable_id.prodMk measurable_const
    rw [e, ← Measure.map_map hg (measurable_pi_apply i),
      (measurePreserving_eval_infinitePi (fun _ : Fin n => ν) i).map_eq, Measure.prod_dirac]
  refine ⟨inferInstance, inferInstance, fun i => hind ν₀ i, fun i => hind (tilt ν₀) i,
    fun i => ?_, fun i c => ?_⟩
  · rw [hown, hown, tilt, prod_withDensity_left he]
  · show (Measure.infinitePi fun _ : Fin n => ν₀) ((fun x : Fin n → ℝ => x i) ⁻¹' {c}) = 0
    rw [(measurePreserving_eval_infinitePi (fun _ : Fin n => ν₀) i).measure_preimage
      (measurableSet_singleton c).nullMeasurableSet, hno]

end ProductLaws

/-! ### Finite networks, pure strategies: no hypothesis on Theorem E.3 -/

section PureGame

variable {n : ℕ} (G : Network n) (q : Strat G) (ν₀ : Measure ℝ)

/-- The article's utility of agent `i`. -/
def pureUtility (lam : ℝ) (i : Fin n) : ℝ :=
  ∑' t : ℕ, (1 - lam) * lam ^ t * (gameLaw ν₀).real {ω | action G q ω.2 t i = ω.1}

/-- Nash equilibrium in pure strategies. -/
def IsPureEquilibrium (lam : ℝ) : Prop :=
  ∀ (i : Fin n) (r : ∀ t : ℕ, ℝ → NbrHist G i t → Bool),
    (∀ t h, Measurable (fun x : ℝ => r t x h)) →
    pureUtility G (Function.update q i r) ν₀ lam i ≤ pureUtility G q ν₀ lam i

/-- A pure strategy profile as a profile which ignores its private draw. -/
def liftPure : Profile G.nbrs (R := Unit) := fun i t x _ h => q i t x h

lemma action_eq_play (L : Fin n → ℝ) : ∀ t i,
    action G q L t i
      = play G.nbrs (fun i (x : Fin n → ℝ) => x i) (fun _ _ => ()) (liftPure G q) L t i := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro i
    rw [action, play_eq]
    exact congrArg (q i t (L i)) (funext fun s => funext fun m => ih s.val s.isLt m.val)

lemma F_inf_eq_info (j : Fin n) :
    F_inf G q j = info G.nbrs (fun i (x : Fin n → ℝ) => x i) (fun _ _ => ())
      (liftPure G q) j := by
  refine iSup_congr fun t => ?_
  set f : Ω n → ℝ × NbrHist G j t := fun ω => (ω.2 j, obsNbr G q j t ω) with hf
  set g : Ω n → (ℝ × Unit) × Hist G.nbrs j t := fun ω =>
    (own (R := Unit) (fun i (x : Fin n → ℝ) => x i) (fun _ _ => ()) j ω.2,
      seen G.nbrs (fun i (x : Fin n → ℝ) => x i) (fun _ _ => ()) (liftPure G q) j t ω.2) with hg
  have h1 : g = (fun p : ℝ × NbrHist G j t => ((p.1, ()), p.2)) ∘ f := by
    funext ω
    refine Prod.ext rfl ?_
    funext s m
    exact (action_eq_play G q ω.2 s.val m.val).symm
  have h2 : f = (fun p : (ℝ × Unit) × Hist G.nbrs j t => (p.1.1, p.2)) ∘ g := by
    rw [h1]; rfl
  show MeasurableSpace.comap f inferInstance = MeasurableSpace.comap g inferInstance
  apply le_antisymm
  · conv_lhs => rw [h2]
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd).comap_le
  · conv_lhs => rw [h1]
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd).comap_le

lemma isNash_of_pureEquilibrium (lam : ℝ) (heq : IsPureEquilibrium G q ν₀ lam) :
    IsNash G.nbrs (fun i (x : Fin n → ℝ) => x i) (fun _ _ => ()) (sigLaw0 ν₀) (sigLaw1 ν₀) lam
      (liftPure G q) := by
  intro i r hr
  set r' : ∀ t : ℕ, ℝ → NbrHist G i t → Bool := fun t x h => r t x () h with hr'
  have e : Function.update (liftPure G q) i r = liftPure G (Function.update q i r') := by
    funext j t x u h
    show Function.update (liftPure G q) i r j t x u h = Function.update q i r' j t x h
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact (congrFun (congrFun (congrFun (Function.update_self
        (β := fun k => ∀ t : ℕ, ℝ → NbrHist G k t → Bool) j r' q) t) x) h).symm
    · rw [Function.update_of_ne hj]
      exact (congrFun (congrFun (congrFun (Function.update_of_ne
        (β := fun k => ∀ t : ℕ, ℝ → NbrHist G k t → Bool) hj r' q) t) x) h).symm
  have key : ∀ (p : Strat G),
      utility G.nbrs (fun i (x : Fin n → ℝ) => x i) (fun _ _ => ()) (sigLaw0 ν₀) (sigLaw1 ν₀) lam
        (liftPure G p) i = pureUtility G p ν₀ lam i := by
    intro p
    refine tsum_congr fun t => ?_
    unfold stageProb
    congr 2
    ext ω
    simp only [mem_ofPred_eq, ← action_eq_play]
  rw [e]
  exact (key _).le.trans ((heq i r' fun t h =>
    (hr t h).comp (measurable_id.prodMk measurable_const)).trans (key q).ge)

variable (hq : ∀ i t h, Measurable (fun x : ℝ => q i t x h))
  [IsProbabilityMeasure ν₀] (hno : ∀ x : ℝ, ν₀ {x} = 0)
  (hexp1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂ν₀ = 1)
  (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (heq : IsPureEquilibrium G q ν₀ lam)
include hq hno hexp1 h0 h1 heq

/-- **Theorem E.3 of the article**, finite networks, pure strategies: in every equilibrium the set
of limit optimal actions is the set of actions taken infinitely often. -/
theorem bestSet_eq_actionSet (j : Fin n) :
    ∀ᵐ ω ∂(gameLaw ν₀), bestSet G q ν₀ j ω = actionSet G q j ω := by
  have h := theorem_E3 G.nbrs (fun i (x : Fin n → ℝ) => x i) (fun _ _ => ()) (liftPure G q)
    G.self_loop (sigLaw0 ν₀) (sigLaw1 ν₀) (laws_pure ν₀ hno hexp1)
    (fun i t h => (hq i t h).comp measurable_fst) (fun i => measurable_pi_apply i)
    (fun _ => measurable_const) lam h0 h1 (isNash_of_pureEquilibrium G q ν₀ lam heq) j
  have h' : ∀ᵐ ω ∂(gameLaw ν₀), ∀ a : Bool, (∃ᶠ t in atTop, action G q ω.2 t j = a) ↔
      (if a then (1 / 2 : ℝ) ≤ (gameLaw ν₀)[indS | F_inf G q j] ω
        else (gameLaw ν₀)[indS | F_inf G q j] ω ≤ (1 / 2 : ℝ)) := by
    simp only [action_eq_play, F_inf_eq_info]
    exact h
  filter_upwards [h'] with ω hω
  ext a
  exact (hω a).symm

/-- **The article's conjecture** on finite networks with pure equilibria. The only theorem of the
article which is assumed is the conclusion `h51` of Theorem 5.1. -/
theorem conjecture_of_equilibrium (hn : 0 < n)
    (h51 : ∀ i j : Fin n, ∀ᵐ ω ∂(gameLaw ν₀), actionSet G q i ω = actionSet G q j ω)
    (i : Fin n) : gameLaw ν₀ {ω | bestSet G q ν₀ i ω = univ} = 0 :=
  conjecture_given_agreement G q ν₀ hn hq hno hexp1 h51
    (bestSet_eq_actionSet G q ν₀ hq hno hexp1 lam h0 h1 heq) i

/-- Under the same assumptions there is almost surely one action which everybody takes from some
time on. -/
theorem common_limit_action_of_equilibrium (hn : 0 < n)
    (h51 : ∀ i j : Fin n, ∀ᵐ ω ∂(gameLaw ν₀), actionSet G q i ω = actionSet G q j ω) :
    ∀ᵐ ω ∂(gameLaw ν₀), ∃ a : Bool, ∀ i : Fin n, ∀ᶠ t in atTop, action G q ω.2 t i = a :=
  common_limit_action G q ν₀ hn hq hno hexp1 h51
    (bestSet_eq_actionSet G q ν₀ hq hno hexp1 lam h0 h1 heq)

end PureGame

/-! ### Finite networks, mixed strategies -/

section MixedGame

variable {n : ℕ} (G : Network n) {R : Type*} [MeasurableSpace R] (q : MixedStrat G (R := R))

lemma mixedAction_eq_play (p : (Fin n → ℝ) × (Fin n → R)) : ∀ t i,
    mixedAction G q p t i
      = play G.nbrs (fun i (p : (Fin n → ℝ) × (Fin n → R)) => p.1 i) (fun i p => p.2 i) q p t i := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro i
    unfold mixedAction
    refine (action.eq_1 (n := n) _ _ _ _ _).trans (Eq.trans ?_ (play_eq G.nbrs
      (fun i (p : (Fin n → ℝ) × (Fin n → R)) => p.1 i) (fun i p => p.2 i) q p t i).symm)
    exact congrArg (q i t (p.1 i) (p.2 i))
      (funext fun s => funext fun m => ih s.val s.isLt m.val)

/-- **Theorem E.3 and the article's conjecture**, finite networks, mixed strategies: the private
draws are independent, agent `i` having law `κ i`. Equilibrium is `IsNash`. The only theorem of the
article which is assumed is the conclusion `h51` of Theorem 5.1. -/
theorem conjecture_mixed_of_equilibrium (hn : 0 < n)
    (hq : ∀ i t h, Measurable (fun z : ℝ × R => q i t z.1 z.2 h))
    (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀] (hno : ∀ x : ℝ, ν₀ {x} = 0)
    (hexp1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂ν₀ = 1)
    (κ : Fin n → Measure R) [∀ i, IsProbabilityMeasure (κ i)]
    (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    let μ0 := law0 (fun _ : Fin n => ν₀) (Measure.pi κ)
    let μ1 := law1 (fun _ : Fin n => ν₀) (fun _ x => x) (Measure.pi κ)
    let P := mix μ0 μ1
    IsNash G.nbrs (fun i (p : (Fin n → ℝ) × (Fin n → R)) => p.1 i) (fun i p => p.2 i) μ0 μ1 lam q →
    (∀ i j, ∀ᵐ ω ∂P, mixedActionSet G q i ω = mixedActionSet G q j ω) →
    (∀ j, ∀ᵐ ω ∂P, (P[stateInd | mixedInfo G q j] ω = (1 / 2 : ℝ) ↔
      mixedActionSet G q j ω = univ)) ∧
    ∀ i, P {ω | P[stateInd | mixedInfo G q i] ω = (1 / 2 : ℝ)} = 0 := by
  intro μ0 μ1 P hN h51
  have htilt : IsProbabilityMeasure (tilt ν₀) := isProb_tilt ν₀ hexp1
  have hlaw : Laws (Y := (Fin n → ℝ) × (Fin n → R)) (fun i p => p.1 i) (fun i p => p.2 i)
      μ0 μ1 := by
    have e0 : μ0 = (Measure.infinitePi fun _ : Fin n => ν₀).prod (Measure.infinitePi κ) := by
      simp only [Measure.infinitePi_eq_pi]; rfl
    have e1 : μ1 = (Measure.infinitePi fun _ : Fin n => tilt ν₀).prod (Measure.infinitePi κ) := by
      simp only [Measure.infinitePi_eq_pi]; rfl
    rw [e0, e1]
    exact laws_product ν₀ hno hexp1 κ
  have hinfo : ∀ j, mixedInfo G q j = info G.nbrs
      (fun i (p : (Fin n → ℝ) × (Fin n → R)) => p.1 i) (fun i p => p.2 i) q j := by
    intro j
    unfold mixedInfo info infoAt
    simp only [mixedAction_eq_play]
    rfl
  have hE3 : ∀ j, ∀ᵐ ω ∂P, (P[stateInd | mixedInfo G q j] ω = (1 / 2 : ℝ) ↔
      mixedActionSet G q j ω = univ) := by
    intro j
    have h := theorem_E3 G.nbrs _ _ q G.self_loop μ0 μ1 hlaw hq
      (fun i => (measurable_pi_apply i).comp measurable_fst)
      (fun i => (measurable_pi_apply i).comp measurable_snd) lam h0 h1 hN j
    have h' : ∀ᵐ ω ∂P, ∀ a : Bool, (∃ᶠ t in atTop, mixedAction G q ω.2 t j = a) ↔
        (if a then (1 / 2 : ℝ) ≤ P[stateInd | mixedInfo G q j] ω
          else P[stateInd | mixedInfo G q j] ω ≤ (1 / 2 : ℝ)) := by
      simp only [mixedAction_eq_play, hinfo]
      exact h
    filter_upwards [h'] with ω hω
    rw [Set.eq_univ_iff_forall]
    constructor
    · intro hp a
      refine (hω a).2 ?_
      rw [hp]; split <;> exact le_rfl
    · intro hu
      exact le_antisymm ((hω false).1 (hu false)) ((hω true).1 (hu true))
  exact ⟨hE3, conjecture_mixed_given_agreement G hn q hq ν₀ hno hexp1 (Measure.pi κ) h51 hE3⟩

end MixedGame

/-! ### Countably infinite networks -/

section CountableGame

variable (G : CNetwork) {R : Type*} [MeasurableSpace R] (q : CStrat G (R := R))

lemma cAction_eq_play (p : (ℕ → ℝ) × (ℕ → R)) : ∀ t i,
    cAction G q p t i
      = play G.nbrs (fun i (p : (ℕ → ℝ) × (ℕ → R)) => p.1 i) (fun i p => p.2 i) q p t i := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro i
    rw [cAction]
    refine Eq.trans ?_ (play_eq G.nbrs (fun i (p : (ℕ → ℝ) × (ℕ → R)) => p.1 i) (fun i p => p.2 i)
      q p t i).symm
    exact congrArg (q i t (p.1 i) (p.2 i))
      (funext fun s => funext fun m => ih s.val s.isLt m.val)

/-- **Theorem E.3 and the article's conjecture**, countably infinite networks. Equilibrium is
`IsNash`. The only theorem of the article which is assumed is the conclusion `h51` of
Theorem 5.1. -/
theorem conjecture_countable_of_equilibrium
    (hq : ∀ i t h, Measurable (fun z : ℝ × R => q i t z.1 z.2 h))
    (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀] (hno : ∀ x : ℝ, ν₀ {x} = 0)
    (hexp1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂ν₀ = 1)
    (κ : ℕ → Measure R) [∀ i, IsProbabilityMeasure (κ i)]
    (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    let P := cLaw ν₀ (Measure.infinitePi κ)
    IsNash G.nbrs (fun i (p : (ℕ → ℝ) × (ℕ → R)) => p.1 i) (fun i p => p.2 i)
      (inf0 ν₀ (Measure.infinitePi κ)) (inf1 ν₀ (Measure.infinitePi κ)) lam q →
    (∀ i j, ∀ᵐ ω ∂P, cActionSet G q i ω = cActionSet G q j ω) →
    (∀ j, ∀ᵐ ω ∂P, (P[stateInd | cInfo G q j] ω = (1 / 2 : ℝ) ↔ cActionSet G q j ω = univ)) ∧
    ∀ i, P {ω | P[stateInd | cInfo G q i] ω = (1 / 2 : ℝ)} = 0 := by
  intro P hN h51
  have hlaw : Laws (Y := (ℕ → ℝ) × (ℕ → R)) (fun i p => p.1 i) (fun i p => p.2 i)
      (inf0 ν₀ (Measure.infinitePi κ)) (inf1 ν₀ (Measure.infinitePi κ)) :=
    laws_product ν₀ hno hexp1 κ
  have hinfo : ∀ j, cInfo G q j = info G.nbrs
      (fun i (p : (ℕ → ℝ) × (ℕ → R)) => p.1 i) (fun i p => p.2 i) q j := by
    intro j
    unfold cInfo cInfoAt info infoAt
    simp only [cAction_eq_play]
    rfl
  have hE3 : ∀ j, ∀ᵐ ω ∂P, (P[stateInd | cInfo G q j] ω = (1 / 2 : ℝ) ↔
      cActionSet G q j ω = univ) := by
    intro j
    have h := theorem_E3 G.nbrs _ _ q G.self_loop _ _ hlaw hq
      (fun i => (measurable_pi_apply i).comp measurable_fst)
      (fun i => (measurable_pi_apply i).comp measurable_snd) lam h0 h1 hN j
    have h' : ∀ᵐ ω ∂P, ∀ a : Bool, (∃ᶠ t in atTop, cAction G q ω.2 t j = a) ↔
        (if a then (1 / 2 : ℝ) ≤ P[stateInd | cInfo G q j] ω
          else P[stateInd | cInfo G q j] ω ≤ (1 / 2 : ℝ)) := by
      simp only [cAction_eq_play, hinfo]
      exact h
    filter_upwards [h'] with ω hω
    rw [Set.eq_univ_iff_forall]
    constructor
    · intro hp a
      refine (hω a).2 ?_
      rw [hp]; split <;> exact le_rfl
    · intro hu
      exact le_antisymm ((hω false).1 (hu false)) ((hω true).1 (hu true))
  exact ⟨hE3, conjecture_countable_given_agreement G q hq ν₀ hno hexp1
    (Measure.infinitePi κ) h51 hE3⟩

end CountableGame

/-! ### The equilibrium assumption can be met -/

/-- Where nobody observes anybody else, following the own signal is an equilibrium. -/
theorem ownSignal_isPureEquilibrium {n : ℕ} (G : Network n) (hself : ∀ i, G.nbrs i = {i})
    (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀] (hno : ∀ x : ℝ, ν₀ {x} = 0)
    (hexp1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂ν₀ = 1)
    (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    IsPureEquilibrium G (fun _ _ x _ => decide (0 < x)) ν₀ lam := by
  intro i r hr
  have htilt : IsProbabilityMeasure (tilt ν₀) := isProb_tilt ν₀ hexp1
  have hlaw := laws_pure (n := n) ν₀ hno hexp1
  have := hlaw.prob0
  have := hlaw.prob1
  set q : Strat G := fun _ _ x _ => decide (0 < x) with hqdef
  set q' := Function.update q i r with hq'def
  have hq : ∀ j t h, Measurable (fun x : ℝ => q j t x h) := by
    intro j t h
    refine measurable_to_countable' fun b => ?_
    cases b
    · have e : (fun x : ℝ => q j t x h) ⁻¹' {false} = (Ioi 0)ᶜ := by ext; simp [hqdef]
      rw [e]; exact measurableSet_Ioi.compl
    · have e : (fun x : ℝ => q j t x h) ⁻¹' {true} = Ioi 0 := by ext; simp [hqdef]
      rw [e]; exact measurableSet_Ioi
  have hq' : ∀ j t h, Measurable (fun x : ℝ => q' j t x h) := by
    intro j t h
    by_cases hj : j = i
    · subst hj
      rw [show q' j = r from
        Function.update_self (β := fun k => ∀ t : ℕ, ℝ → NbrHist G k t → Bool) j r q]
      exact hr t h
    · rw [show q' j = q j from
        Function.update_of_ne (β := fun k => ∀ t : ℕ, ℝ → NbrHist G k t → Bool) hj r q]
      exact hq j t h
  -- the action of `i` under any profile with these neighbourhoods depends on the own signal only
  have hown : ∀ t, ∀ L L' : Fin n → ℝ, L i = L' i → action G q' L t i = action G q' L' t i := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro L L' h
      rw [action.eq_1 (n := n) G q' L, action.eq_1 (n := n) G q' L', h]
      refine congrArg (q' i t (L' i)) (funext fun s => funext fun m => ?_)
      have hm : m.val = i := Finset.mem_singleton.1 (hself i ▸ m.2)
      rw [hm]; exact ih s.val s.isLt L L' h
  have hstage : ∀ t, (gameLaw ν₀).real {ω | action G q' ω.2 t i = ω.1}
      ≤ (gameLaw ν₀).real {ω | action G q ω.2 t i = ω.1} := by
    intro t
    have hsplit : ∀ A : Set (Fin n → ℝ), MeasurableSet A → ∀ S : Set (Ω n),
        (∀ ω, ω ∈ S ↔ (ω.1 = true ↔ ω.2 ∈ A)) →
        (gameLaw (n := n) ν₀).real S
          = (1 / 2) * (sigLaw1 ν₀).real A + (1 / 2) * (sigLaw0 ν₀).real Aᶜ := by
      intro A hA S hS
      have hSm : MeasurableSet S := by
        have e : S = ({true} ×ˢ A) ∪ ({false} ×ˢ Aᶜ) := by
          ext ⟨b, x⟩
          rw [hS]
          cases b <;> simp
        rw [e]
        exact ((measurableSet_singleton _).prod hA).union
          ((measurableSet_singleton _).prod hA.compl)
      have h0' : Prod.mk false ⁻¹' S = Aᶜ := by ext x; simp [hS]
      have h1' : Prod.mk true ⁻¹' S = A := by ext x; simp [hS]
      have e : gameLaw (n := n) ν₀ S
          = (1 / 2) * sigLaw0 ν₀ Aᶜ + (1 / 2) * sigLaw1 ν₀ A := by
        unfold gameLaw
        rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_prod,
          Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hSm,
          Measure.map_apply measurable_prodMk_left hSm, h0', h1']
        rfl
      have h2 : (1 / 2 : ENNReal) ≠ ∞ := by norm_num
      rw [measureReal_def, e, ENNReal.toReal_add (ENNReal.mul_ne_top h2 (measure_ne_top _ _))
        (ENNReal.mul_ne_top h2 (measure_ne_top _ _)), ENNReal.toReal_mul, ENNReal.toReal_mul,
        add_comm]
      norm_num [measureReal_def]
    -- the value of the set of signal profiles on which `i` chooses 1
    set f : (Fin n → ℝ) → ℝ := fun x => Real.exp (x i) with hfdef
    have hm : Measurable (own (R := Unit) (fun i (x : Fin n → ℝ) => x i) (fun _ _ => ()) i) :=
      (measurable_pi_apply i).prodMk measurable_const
    have he1 : Measurable (fun z : ℝ × Unit => ENNReal.ofReal (Real.exp z.1)) :=
      (Real.measurable_exp.comp measurable_fst).ennreal_ofReal
    have hdens : ∀ C : Set (ℝ × Unit), MeasurableSet C →
        sigLaw1 (n := n) ν₀ (own (R := Unit) (fun i (x : Fin n → ℝ) => x i) (fun _ _ => ()) i ⁻¹' C)
          = ∫⁻ x in own (R := Unit) (fun i (x : Fin n → ℝ) => x i) (fun _ _ => ()) i ⁻¹' C,
              ENNReal.ofReal (f x) ∂(sigLaw0 ν₀) := by
      intro C hC
      have h : (sigLaw1 (n := n) ν₀).map
          (own (R := Unit) (fun i (x : Fin n → ℝ) => x i) (fun _ _ => ()) i) C
          = ((sigLaw0 (n := n) ν₀).map
              (own (R := Unit) (fun i (x : Fin n → ℝ) => x i) (fun _ _ => ()) i)).withDensity
              (fun z => ENNReal.ofReal (Real.exp z.1)) C := by rw [hlaw.tilt i]
      rw [Measure.map_apply hm hC, withDensity_apply _ hC, setLIntegral_map hC he1 hm] at h
      exact h
    have htl : ∀ B : Set ℝ, MeasurableSet B →
        (sigLaw1 (n := n) ν₀).real ((fun x => x i) ⁻¹' B)
          = ∫ x in (fun x : Fin n → ℝ => x i) ⁻¹' B, f x ∂(sigLaw0 ν₀) := by
      intro B hB
      have h := hdens {z | z.1 ∈ B} (measurable_fst hB)
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => Real.exp_nonneg _)
        (by exact (Real.measurable_exp.comp (measurable_pi_apply i)).aestronglyMeasurable),
        measureReal_def]
      exact congrArg ENNReal.toReal h
    have hfi : Integrable f (sigLaw0 (n := n) ν₀) := by
      refine ⟨(Real.measurable_exp.comp (measurable_pi_apply i)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => Real.exp_nonneg _)]
      have h := hdens univ MeasurableSet.univ
      rw [preimage_univ, setLIntegral_univ] at h
      rw [← h]
      exact measure_lt_top _ _
    have hval : ∀ A : Set (Fin n → ℝ), MeasurableSet A → (∃ B, MeasurableSet B ∧
        A = (fun x => x i) ⁻¹' B) →
        (sigLaw1 ν₀).real A + (sigLaw0 ν₀).real Aᶜ
          = 1 + ∫ x, A.indicator (fun x => f x - 1) x ∂(sigLaw0 ν₀) := by
      rintro A hA ⟨B, hB, rfl⟩
      rw [integral_indicator hA, integral_sub hfi.restrict (integrable_const _), htl B hB,
        probReal_compl_eq_one_sub hA, setIntegral_const, smul_eq_mul, mul_one]
      ring
    set A' : Set (Fin n → ℝ) := {x | action G q' x t i = true} with hA'
    set A : Set (Fin n → ℝ) := (fun x => x i) ⁻¹' Ioi 0 with hAdef
    have hA'm : MeasurableSet A' :=
      action_measurable G q' hq' t i (measurableSet_singleton true)
    have hAm : MeasurableSet A := measurable_pi_apply i measurableSet_Ioi
    have hA'own : ∃ B, MeasurableSet B ∧ A' = (fun x => x i) ⁻¹' B := by
      set c : ℝ → (Fin n → ℝ) := fun a _ => a with hc
      refine ⟨c ⁻¹' A', (Measurable.of_eval fun _ => measurable_id) hA'm, ?_⟩
      ext x
      simp only [hA', hc, mem_preimage, mem_ofPred_eq]
      rw [hown t x (fun _ => x i) rfl]
    have hS' : ∀ ω : Ω n, ω ∈ {ω : Ω n | action G q' ω.2 t i = ω.1} ↔ (ω.1 = true ↔ ω.2 ∈ A') := by
      intro ω
      simp only [hA', mem_ofPred_eq]
      cases ω.1 <;> simp
    have hS : ∀ ω : Ω n, ω ∈ {ω : Ω n | action G q ω.2 t i = ω.1} ↔ (ω.1 = true ↔ ω.2 ∈ A) := by
      intro ω
      have e : action G q ω.2 t i = decide (0 < ω.2 i) := action.eq_1 (n := n) _ _ _ _ _
      simp only [hAdef, mem_ofPred_eq, mem_preimage, mem_Ioi, e]
      cases ω.1 <;> simp
    rw [hsplit A' hA'm _ hS', hsplit A hAm _ hS, ← mul_add, ← mul_add,
      hval A' hA'm hA'own, hval A hAm ⟨Ioi 0, measurableSet_Ioi, rfl⟩]
    have hgi : Integrable (fun x => f x - 1) (sigLaw0 (n := n) ν₀) := hfi.sub (integrable_const _)
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num)
    refine integral_mono (hgi.indicator hA'm) (hgi.indicator hAm) fun x => ?_
    by_cases hx : x ∈ A
    · have : 0 ≤ f x - 1 := sub_nonneg.2 (Real.one_le_exp (le_of_lt hx))
      rw [indicator_of_mem hx]
      exact indicator_le_self' (fun _ _ => this) x
    · have : f x - 1 ≤ 0 := sub_nonpos.2 (Real.exp_le_one_iff.2 (not_lt.1 hx))
      rw [indicator_of_notMem hx]
      exact indicator_apply_le' (fun _ => this) (fun _ => le_rfl)
  have hsum : ∀ p : Strat G, (∀ j t h, Measurable (fun x : ℝ => p j t x h)) →
      Summable fun t : ℕ => (1 - lam) * lam ^ t
        * (gameLaw ν₀).real {ω | action G p ω.2 t i = ω.1} := by
    intro p _
    have : IsProbabilityMeasure (gameLaw (n := n) ν₀) := isProb_mix (sigLaw0 ν₀) (sigLaw1 ν₀)
    have hc : ∀ t : ℕ, 0 ≤ (1 - lam) * lam ^ t := fun t =>
      mul_nonneg (by linarith) (pow_nonneg h0.le t)
    refine Summable.of_nonneg_of_le (fun t => mul_nonneg (hc t) measureReal_nonneg)
      (fun t => ?_) ((summable_geometric_of_lt_one h0.le h1).mul_left (1 - lam))
    calc _ ≤ (1 - lam) * lam ^ t * 1 := mul_le_mul_of_nonneg_left measureReal_le_one (hc t)
      _ = _ := mul_one _
  exact (hsum q' hq').tsum_le_tsum (fun t => mul_le_mul_of_nonneg_left (hstage t)
    (mul_nonneg (by linarith) (pow_nonneg h0.le t))) (hsum q hq)

end MSTHubTheorem
end

#print axioms MSTHubTheorem.lemma_countable
#print axioms MSTHubTheorem.no_limit_indifference_countable
#print axioms MSTHubTheorem.conjecture_countable_given_agreement
#print axioms MSTHubTheorem.ring3_no_hub
#print axioms MSTHubTheorem.conjecture_mixed_given_agreement
#print axioms MSTHubTheorem.both_of_half
#print axioms MSTHubTheorem.limit_optimal
#print axioms MSTHubTheorem.theorem_E3
#print axioms MSTHubTheorem.bestSet_eq_actionSet
#print axioms MSTHubTheorem.conjecture_of_equilibrium
#print axioms MSTHubTheorem.common_limit_action_of_equilibrium
#print axioms MSTHubTheorem.conjecture_mixed_of_equilibrium
#print axioms MSTHubTheorem.conjecture_countable_of_equilibrium
#print axioms MSTHubTheorem.ownSignal_isPureEquilibrium
