import Mathlib

/-!
# De Meyer and Fournier (2017), Q1 — Formal Statement (Finite-`n` Theorem)

This file defines the simultaneous-move repeated game `G_n(μ)` and the reduced game `Ḡ_n(μ)`
of Bernard De Meyer and Gaëtan Fournier, *"Price dynamics on a risk-averse market with
asymmetric information"*, `arXiv:1701.03341v1` (Section 3, Definition 4, Section 5), and
states the finite-`n` equivalence theorem underlying our affirmative answer to **Q1**
(Section 10, PDF p. 33):

> "This naturally raises two questions: do we have the same asymptotic for any sequence of
> equilibria in our game? And will this dynamic appear for more general price based mechanism?
> We conjecture a positive answer to both questions but are presently unable to prove it."

## Important notes on scope and conventions
1. **Finite-`n` theorem only:** The continuous-time limit theorems (Theorems 35 and 39 of the
   print, converging to a CMMV) remain cited from the print. The theorem stated here is the
   finite-`n` equivalence theorem: every Nash equilibrium of `G_n(μ)` induces the exact same
   joint law of `(L, orders, prices)` as a reduced equilibrium of `Ḡ_n(μ)`, and on the
   equilibrium path Player 2 plays the pure strategy `p*` almost surely.
2. **Assumption A2 typo in print (p. 7):** The print writes *"strictly positive, strictly
   convex and `C^2` ... `ε < H'(x) < K` for all `x ∈ ℝ`"*. Strict positivity and `H' > ε > 0`
   on all of `ℝ` cannot both hold. We formalize the corrected reading **`StrictMono H`**
   (strictly increasing), alongside `StrictConvexOn ℝ Set.univ H`, `ContDiff ℝ 2 H`, and
   `ε < deriv H x < K` for all `x : ℝ`.
3. **Admissibility and undefined payoffs:** An admissible Player 2 strategy `τ` has a finite
   price mean in every round against every fixed order sequence (`FixedOrderInt τ`). We prove
   in `fixedOrderInt_implies_onPathInt` that this implies `OnPathInt μ σ τ` (and integrability
   of `totalGain` and `H ∘ totalGain`) for every Player 1 strategy `σ`, so Lean's Bochner
   integral convention `∫ = 0` for non-integrable functions never decides any comparison.
4. **Non-vacuity:** An explicit `n = 1` Nash equilibrium (`nonvacuous_n1`) is placed in its own
   file `NonvacuousN1.lean` so that this file stays small (definitions, theorem statement, and
   integrability lemmas only).
5. **No `sorry`, no axioms:** This file states the theorem as a `Prop` (`FiniteNEquivalence`)
   for review before writing the proof.
-/

namespace DeMeyerFournierQ1

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

/-! ## 1. Standing assumptions A1 and (corrected) A2 -/

/-- Assumption A1 (p. 7): `μ` is a probability measure on `[0, 1]` with a strictly positive
`C¹` Lebesgue density `fμ`. -/
structure AssumptionA1 (μ : Measure ℝ) : Prop where
  isProb : IsProbabilityMeasure μ
  exists_density : ∃ fμ : ℝ → ℝ,
    ContDiff ℝ 1 fμ ∧
    (∀ l ∈ Icc (0 : ℝ) 1, 0 < fμ l) ∧
    μ = (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun l => ENNReal.ofReal (fμ l))

/-- Corrected Assumption A2 (p. 7): `H : ℝ → ℝ` is strictly increasing (reading the print's
"strictly positive" as "strictly increasing", since `H' > ε > 0` on all of `ℝ` precludes
positivity everywhere), strictly convex, `C²`, with uniformly bounded derivative
`0 < ε < H'(x) < K` for all `x : ℝ`. -/
structure AssumptionA2 (H : ℝ → ℝ) : Prop where
  strictMono : StrictMono H
  strictConvex : StrictConvexOn ℝ univ H
  contDiff : ContDiff ℝ 2 H
  deriv_bounds : ∃ ε K : ℝ, 0 < ε ∧ ∀ x : ℝ, ε < deriv H x ∧ deriv H x < K

/-! ## 2. Game spaces: orders, histories, and payoffs -/

/-- Player 1's order in a single round: `false` stands for `-1`, `true` for `+1`. -/
abbrev Order := Bool

/-- Real sign of an order: `-1` or `+1`. -/
def orderSign (u : Order) : ℝ := if u then 1 else -1

/-- Sequence of orders in the first `q` rounds. -/
abbrev OrderSeq (q : ℕ) := Fin q → Order

/-- Public history of `(order, price)` pairs through `q` rounds. -/
abbrev Hist (q : ℕ) := Fin q → Order × ℝ

/-- Append one `(order, price)` pair to a length-`q` history. -/
def snocHist {q : ℕ} (h : Hist q) (a : Order × ℝ) : Hist (q + 1) :=
  Fin.snoc h a

lemma measurable_snocHist (q : ℕ) :
    Measurable (fun x : Hist q × (Order × ℝ) => snocHist x.1 x.2) := by
  refine measurable_pi_iff.2 (fun i => ?_)
  induction i using Fin.lastCases with
  | last =>
    simp [snocHist, Fin.snoc_last]
    exact measurable_snd
  | cast j =>
    simp [snocHist, Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

/-- Append one price to a length-`q` price sequence. -/
def snocPrice {q : ℕ} (ps : Fin q → ℝ) (p : ℝ) : Fin (q + 1) → ℝ :=
  Fin.snoc ps p

lemma measurable_snocPrice (q : ℕ) :
    Measurable (fun x : (Fin q → ℝ) × ℝ => snocPrice x.1 x.2) := by
  refine measurable_pi_iff.2 (fun i => ?_)
  induction i using Fin.lastCases with
  | last =>
    simp [snocPrice, Fin.snoc_last]
    exact measurable_snd
  | cast j =>
    simp [snocPrice, Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

/-- Normalized cumulative trading gain `X = n^{-1/2} ∑_{q=0}^{n-1} u_q (L - p_q)`. -/
noncomputable def totalGain {n : ℕ} (lh : ℝ × Hist n) : ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ * ∑ q : Fin n, orderSign (lh.2 q).1 * (lh.1 - (lh.2 q).2)

/-! ## 3. Behavioral strategies and recursive joint law -/

/-- Behavioral strategy for Player 1 in `G_n(μ)`: at round `q`, a Markov kernel from
`(past history, L)` to `{-1, +1}`. -/
structure Strat1 (n : ℕ) where
  kernel : ∀ q : Fin n, Kernel (Hist q.val × ℝ) Order
  isMarkov : ∀ q : Fin n, IsMarkovKernel (kernel q)

/-- Behavioral strategy for Player 2 in `G_n(μ)`: at round `q`, a Markov kernel from
`past history` to `ℝ`. -/
structure Strat2 (n : ℕ) where
  kernel : ∀ q : Fin n, Kernel (Hist q.val) ℝ
  isMarkov : ∀ q : Fin n, IsMarkovKernel (kernel q)

/-- One-round step kernel given `(L, h_q)`: Player 1 and Player 2 move independently
conditional on `(h_q, L)`, and Player 2's kernel ignores `L`. -/
noncomputable def stepKernel {n : ℕ} (σ : Strat1 n) (τ : Strat2 n) (q : Fin n) :
    Kernel (ℝ × Hist q.val) (ℝ × Hist (q.val + 1)) :=
  let k1 : Kernel (Hist q.val × ℝ) Order := σ.kernel q
  let k2 : Kernel (Hist q.val × ℝ) ℝ := (τ.kernel q).comap Prod.fst measurable_fst
  let kSwap : Kernel (ℝ × Hist q.val) (Order × ℝ) := (k1 ×ₖ k2).comap Prod.swap measurable_swap
  let kFull : Kernel (ℝ × Hist q.val) ((ℝ × Hist q.val) × (Order × ℝ)) :=
    Kernel.id ×ₖ kSwap
  kFull.map (fun x => (x.1.1, snocHist x.1.2 x.2))

/-- Prefix joint law of `(L, h_k)` for `k ≤ n`, constructed by recursion on `k`. -/
noncomputable def histLaw {n : ℕ} (μ : Measure ℝ) (σ : Strat1 n) (τ : Strat2 n) :
    ∀ k : ℕ, k ≤ n → Measure (ℝ × Hist k)
  | 0, _ => μ.map (fun l => (l, Fin.elim0))
  | k + 1, hk =>
      (histLaw μ σ τ k (Nat.le_of_succ_le hk)).bind
        (stepKernel σ τ ⟨k, Nat.lt_of_succ_le hk⟩)

/-- Full joint law of `(L, h_n)` induced by `(μ, σ, τ)`. -/
noncomputable def gameLaw {n : ℕ} (μ : Measure ℝ) (σ : Strat1 n) (τ : Strat2 n) :
    Measure (ℝ × Hist n) :=
  histLaw μ σ τ n le_rfl

/-- One-round price kernel under fixed order prefix `ω_q`. -/
noncomputable def fixedStepKernel {n : ℕ} (τ : Strat2 n) (ω : OrderSeq n) (q : Fin n) :
    Kernel (Fin q.val → ℝ) (Fin (q.val + 1) → ℝ) :=
  let mkHist : (Fin q.val → ℝ) → Hist q.val := fun ps i => (ω ⟨i.val, lt_trans i.isLt q.isLt⟩, ps i)
  have hmk : Measurable mkHist := by
    refine measurable_pi_iff.2 (fun i => ?_)
    exact measurable_const.prodMk (measurable_pi_apply i)
  let kp : Kernel (Fin q.val → ℝ) ℝ := (τ.kernel q).comap mkHist hmk
  (Kernel.id ×ₖ kp).map (fun x => snocPrice x.1 x.2)

/-- Price law of `(p_0, ..., p_{k-1})` when Player 1's orders are fixed deterministically at `ω`. -/
noncomputable def fixedPricePrefixLaw {n : ℕ} (τ : Strat2 n) (ω : OrderSeq n) :
    ∀ k : ℕ, k ≤ n → Measure (Fin k → ℝ)
  | 0, _ => Measure.dirac Fin.elim0
  | k + 1, hk =>
      (fixedPricePrefixLaw τ ω k (Nat.le_of_succ_le hk)).bind
        (fixedStepKernel τ ω ⟨k, Nat.lt_of_succ_le hk⟩)

/-- Full law of prices `(p_0, ..., p_{n-1})` against a fixed order sequence `ω`. -/
noncomputable def fixedPriceLaw {n : ℕ} (τ : Strat2 n) (ω : OrderSeq n) : Measure (Fin n → ℝ) :=
  fixedPricePrefixLaw τ ω n le_rfl

/-! ## 4. Admissibility, payoffs, and Nash equilibrium -/

/-- Fixed-order integrability: every round's price has a finite mean against every fixed
order sequence `ω ∈ Ω_n`. -/
def FixedOrderInt {n : ℕ} (τ : Strat2 n) : Prop :=
  ∀ (ω : OrderSeq n) (q : Fin n), Integrable (fun ps : Fin n → ℝ => ps q) (fixedPriceLaw τ ω)

/-- On-path integrability: every round's price is integrable under the induced game law. -/
def OnPathInt {n : ℕ} (μ : Measure ℝ) (σ : Strat1 n) (τ : Strat2 n) : Prop :=
  ∀ q : Fin n, Integrable (fun lh : ℝ × Hist n => (lh.2 q).2) (gameLaw μ σ τ)

/-- Player 1's payoff `g_1(σ, τ) = E[totalGain]`. -/
noncomputable def g1 {n : ℕ} (μ : Measure ℝ) (σ : Strat1 n) (τ : Strat2 n) : ℝ :=
  ∫ lh, totalGain lh ∂(gameLaw μ σ τ)

/-- Player 2's cost `g_2(σ, τ) = E[H(totalGain)]`. -/
noncomputable def g2 {n : ℕ} (μ : Measure ℝ) (H : ℝ → ℝ) (σ : Strat1 n) (τ : Strat2 n) : ℝ :=
  ∫ lh, H (totalGain lh) ∂(gameLaw μ σ τ)

/-- Nash equilibrium of the full game `G_n(μ)` among all strategies of Player 1 and all
admissible strategies of Player 2 (reacting strategies included). By
`fixedOrderInt_implies_onPathInt`, `integrable_totalGain`, and `integrable_H_totalGain`,
every comparison below involves well-defined finite Bochner integrals. -/
structure IsNashEquilibrium {n : ℕ} (μ : Measure ℝ) (H : ℝ → ℝ)
    (σ : Strat1 n) (τ : Strat2 n) : Prop where
  fixedInt : FixedOrderInt τ
  p1_opt : ∀ σ' : Strat1 n, g1 μ σ' τ ≤ g1 μ σ τ
  p2_opt : ∀ τ' : Strat2 n, FixedOrderInt τ' → g2 μ H σ τ ≤ g2 μ H σ τ'

/-! ## 5. Reduced game `Ḡ_n(μ)` (Definition 4) -/

/-- Pure reduced strategy for Player 2: at round `q`, a price depending only on past orders. -/
abbrev PurePrice (n : ℕ) := ∀ q : Fin n, OrderSeq q.val → ℝ

/-- Reduced strategy for Player 1: at round `q`, a Markov kernel from `(past orders, L)` to
`{-1, +1}`, ignoring past prices. -/
structure ReducedStrat1 (n : ℕ) where
  kernel : ∀ q : Fin n, Kernel (OrderSeq q.val × ℝ) Order
  isMarkov : ∀ q : Fin n, IsMarkovKernel (kernel q)

/-- Embed a pure reduced strategy `p` of Player 2 into `Strat2 n` as a Dirac kernel. -/
noncomputable def embedPure {n : ℕ} (p : PurePrice n) : Strat2 n where
  kernel q :=
    let f : Hist q.val → ℝ := fun h => p q (fun i => (h i).1)
    have hf : Measurable f := (measurable_of_finite (p q)).comp
      (measurable_pi_iff.2 (fun i => measurable_fst.comp (measurable_pi_apply i)))
    Kernel.deterministic f hf
  isMarkov _ := inferInstance

/-- Embed a reduced strategy `σ` of Player 1 into `Strat1 n` by ignoring past prices. -/
noncomputable def embedRed1 {n : ℕ} (σ : ReducedStrat1 n) : Strat1 n where
  kernel q :=
    let proj : Hist q.val × ℝ → OrderSeq q.val × ℝ :=
      fun hl => (fun i => (hl.1 i).1, hl.2)
    have hproj : Measurable proj :=
      (measurable_pi_iff.2 (fun i => measurable_fst.comp
        ((measurable_pi_apply i).comp measurable_fst))).prodMk measurable_snd
    (σ.kernel q).comap proj hproj
  isMarkov q := by
    have := σ.isMarkov q
    infer_instance

/-- Reduced equilibrium of `Ḡ_n(μ)` (Definition 4): best replies among reduced strategies
for Player 1 and pure reduced strategies for Player 2. -/
structure IsReducedEquilibrium {n : ℕ} (μ : Measure ℝ) (H : ℝ → ℝ)
    (σ : ReducedStrat1 n) (p : PurePrice n) : Prop where
  p1_opt : ∀ σ' : ReducedStrat1 n,
    g1 μ (embedRed1 σ') (embedPure p) ≤ g1 μ (embedRed1 σ) (embedPure p)
  p2_opt : ∀ p' : PurePrice n,
    g2 μ H (embedRed1 σ) (embedPure p) ≤ g2 μ H (embedRed1 σ) (embedPure p')

/-! ## 6. Statement of the finite-`n` equivalence theorem (Q1) -/

/-- Exact statement of our finite-`n` theorem answering De Meyer and Fournier (2017), Q1:
for every `n ≥ 1`, every `(μ, H)` satisfying A1 and (corrected) A2, and every admissible
Nash equilibrium `(σ, τ)` of `G_n(μ)`, there exists a reduced equilibrium `(σ*, p*)` of
`Ḡ_n(μ)` such that `(σ, τ)` and `(σ*, p*)` induce the exact same joint law of
`(L, orders, prices)`, and Player 2 plays the pure strategy `p*` almost surely on the
equilibrium path. -/
def FiniteNEquivalence : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (μ : Measure ℝ) (H : ℝ → ℝ),
    AssumptionA1 μ →
    AssumptionA2 H →
    ∀ (σ : Strat1 n) (τ : Strat2 n),
      IsNashEquilibrium μ H σ τ →
      ∃ (σstar : ReducedStrat1 n) (pstar : PurePrice n),
        IsReducedEquilibrium μ H σstar pstar ∧
        gameLaw μ σ τ = gameLaw μ (embedRed1 σstar) (embedPure pstar) ∧
        (∀ᵐ lh ∂(gameLaw μ σ τ), ∀ q : Fin n,
          (lh.2 q).2 = pstar q (fun i => (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1))

/-! ## 7. Integrability lemmas: `FixedOrderInt` implies `OnPathInt`, `totalGain`, and `H ∘ totalGain` -/

/-- Append one order to a length-`q` order sequence. -/
def snocOrder {q : ℕ} (v : OrderSeq q) (u : Order) : OrderSeq (q + 1) :=
  Fin.snoc v u

/-- Combine an order sequence and a price sequence into a history. -/
def zipHist {q : ℕ} (v : OrderSeq q) (ps : Fin q → ℝ) : Hist q :=
  fun i => (v i, ps i)

lemma measurable_zipHist {q : ℕ} (v : OrderSeq q) :
    Measurable (fun ps : Fin q → ℝ => zipHist v ps) :=
  measurable_pi_iff.2 fun i => measurable_const.prodMk (measurable_pi_apply i)

/-- One-round price transition kernel given a fixed order prefix `v`. -/
noncomputable def prefixStepK {n : ℕ} (τ : Strat2 n) (k : ℕ) (hk : k + 1 ≤ n)
    (v : OrderSeq k) : Kernel (Fin k → ℝ) (Fin (k + 1) → ℝ) :=
  let q : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
  let kp : Kernel (Fin k → ℝ) ℝ := (τ.kernel q).comap (zipHist v) (measurable_zipHist v)
  (Kernel.id ×ₖ kp).map (fun x => snocPrice x.1 x.2)

/-- Prefix price law using a length-`k` order sequence `v` directly. -/
noncomputable def prefixPriceLaw {n : ℕ} (τ : Strat2 n) :
    ∀ (k : ℕ), k ≤ n → OrderSeq k → Measure (Fin k → ℝ)
  | 0, _, _ => Measure.dirac Fin.elim0
  | k + 1, hk, v =>
      let vPrev : OrderSeq k := fun i => v ⟨i.val, lt_trans i.isLt (Nat.lt_succ_self k)⟩
      (prefixPriceLaw τ k (Nat.le_of_succ_le hk) vPrev).bind (prefixStepK τ k hk vPrev)

/-- Every `prefixPriceLaw` is a probability measure. -/
lemma prefixPriceLaw_isProb {n : ℕ} (τ : Strat2 n) :
    ∀ (k : ℕ) (hk : k ≤ n) (v : OrderSeq k), IsProbabilityMeasure (prefixPriceLaw τ k hk v)
  | 0, _, _ => by unfold prefixPriceLaw; infer_instance
  | k + 1, hk, v => by
      have := prefixPriceLaw_isProb τ k (Nat.le_of_succ_le hk)
        (fun i => v ⟨i.val, lt_trans i.isLt (Nat.lt_succ_self k)⟩)
      have := τ.isMarkov ⟨k, Nat.lt_of_succ_le hk⟩
      have : IsMarkovKernel (prefixStepK τ k hk (fun i => v ⟨i.val, lt_trans i.isLt (Nat.lt_succ_self k)⟩)) := by
        unfold prefixStepK
        exact Kernel.IsMarkovKernel.map _ (measurable_snocPrice k)
      unfold prefixPriceLaw
      exact ⟨by simp [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _), measure_univ]⟩

/-- The recursive prefix price law agrees with `fixedPricePrefixLaw`. -/
lemma prefixPriceLaw_eq_fixed {n : ℕ} (τ : Strat2 n) (ω : OrderSeq n) :
    ∀ (k : ℕ) (hk : k ≤ n),
      prefixPriceLaw τ k hk (fun i => ω ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) =
        fixedPricePrefixLaw τ ω k hk
  | 0, _ => rfl
  | k + 1, hk => by
      simp only [prefixPriceLaw, fixedPricePrefixLaw, prefixStepK, fixedStepKernel]
      congr 1
      exact prefixPriceLaw_eq_fixed τ ω k (Nat.le_of_succ_le hk)

/-- Projection from `(L, h_k)` to `(orders, prices)`. -/
def projOP {k : ℕ} (lh : ℝ × Hist k) : OrderSeq k × (Fin k → ℝ) :=
  (fun i => (lh.2 i).1, fun i => (lh.2 i).2)

lemma measurable_projOP (k : ℕ) : Measurable (projOP (k := k)) :=
  (measurable_pi_iff.2 fun i => measurable_fst.comp
    ((measurable_pi_apply i).comp measurable_snd)).prodMk
  (measurable_pi_iff.2 fun i => measurable_snd.comp
    ((measurable_pi_apply i).comp measurable_snd))

/-- Marginal law of `(orders, prices)` through round `k`. -/
noncomputable def opLaw {n : ℕ} (μ : Measure ℝ) (σ : Strat1 n) (τ : Strat2 n)
    (k : ℕ) (hk : k ≤ n) : Measure (OrderSeq k × (Fin k → ℝ)) :=
  (histLaw μ σ τ k hk).map projOP

lemma opLaw_zero_eq {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σ : Strat1 n) (τ : Strat2 n) (hk : 0 ≤ n) :
    opLaw μ σ τ 0 hk = (Measure.dirac (Fin.elim0 : OrderSeq 0)).prod
      (Measure.dirac (Fin.elim0 : Fin 0 → ℝ)) := by
  rw [Measure.dirac_prod_dirac]
  simp only [opLaw, histLaw]
  have h0 : Measurable (fun l : ℝ => (l, (Fin.elim0 : Hist 0))) :=
    measurable_id.prodMk measurable_const
  rw [Measure.map_map (measurable_projOP 0) h0]
  have hconst : (projOP (k := 0)) ∘ (fun l : ℝ => (l, (Fin.elim0 : Hist 0))) =
      fun _ => (Fin.elim0, Fin.elim0) := by
    ext l i <;> exact i.elim0
  rw [hconst, Measure.map_const, measure_univ, one_smul]

/-- Key measure domination: at every round `k ≤ n`, the joint law of `(orders, prices)` is
bounded above by the finite sum over all order prefixes `v` of `δ_v × prefixPriceLaw τ k v`. -/
lemma opLaw_le_sum_prefix {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σ : Strat1 n) (τ : Strat2 n) :
    ∀ (k : ℕ) (hk : k ≤ n),
      opLaw μ σ τ k hk ≤
        ∑ v : OrderSeq k, (Measure.dirac v).prod (prefixPriceLaw τ k hk v) := by
  intro k
  induction k with
  | zero =>
    intro hk
    rw [opLaw_zero_eq μ σ τ hk]
    refine Measure.le_intro fun A _ _ => ?_
    exact Finset.single_le_sum (f := fun v => ((Measure.dirac v).prod (Measure.dirac Fin.elim0)) A)
      (fun _ _ => zero_le) (Finset.mem_univ (Fin.elim0 : OrderSeq 0))
  | succ k ih =>
    intro hk
    let q : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
    have := σ.isMarkov q
    have := τ.isMarkov q
    refine Measure.le_intro (fun A hA _ => ?_)
    -- One-step bound: drop σ_q ≤ 1 by dominating it with counting measure on Bool
    have hstep_le : ∀ (lh : ℝ × Hist k),
        ((stepKernel σ τ q lh).map projOP) A ≤
        ∑ u : Order,
          (prefixStepK τ k hk (fun i => (lh.2 i).1) (fun i => (lh.2 i).2))
            {ps' | (snocOrder (fun i => (lh.2 i).1) u, ps') ∈ A} := by
      intro lh
      let v : OrderSeq k := fun i => (lh.2 i).1
      let ps : Fin k → ℝ := fun i => (lh.2 i).2
      have hzip : zipHist v ps = lh.2 := rfl
      have hmeas_g : Measurable (fun x : (ℝ × Hist k) × (Order × ℝ) =>
          (x.1.1, snocHist x.1.2 x.2)) :=
        (measurable_fst.comp measurable_fst).prodMk
          ((measurable_snocHist k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have hmeas_f : Measurable (fun up : Order × ℝ =>
          (snocOrder v up.1, snocPrice ps up.2)) :=
        (measurable_pi_iff.2 fun i => by
          induction i using Fin.lastCases with
          | last => simp [snocOrder, Fin.snoc_last]; exact measurable_fst
          | cast j => simp [snocOrder, Fin.snoc_castSucc]).prodMk
        ((measurable_snocPrice k).comp (measurable_const.prodMk measurable_snd))
      have hLHS : ((stepKernel σ τ q lh).map projOP) A =
          (((σ.kernel q) (lh.2, lh.1)).prod ((τ.kernel q) lh.2))
            ((fun up : Order × ℝ => (snocOrder v up.1, snocPrice ps up.2)) ⁻¹' A) := by
        unfold stepKernel
        rw [Kernel.map_apply _ hmeas_g, Measure.map_map (measurable_projOP (k + 1)) hmeas_g,
          Measure.map_apply ((measurable_projOP (k + 1)).comp hmeas_g) hA,
          Kernel.prod_apply, Kernel.id_apply, Measure.prod_apply
            (((measurable_projOP (k + 1)).comp hmeas_g) hA), lintegral_dirac]
        simp only [Kernel.comap_apply, Kernel.prod_apply]
        congr 1
        ext ⟨u, p⟩
        simp only [Set.mem_preimage, Function.comp_apply, projOP, snocHist, snocOrder, snocPrice]
        refine Iff.of_eq (congrArg (· ∈ A) (Prod.ext ?_ ?_))
        · ext i; induction i using Fin.lastCases <;> simp [Fin.snoc_last, Fin.snoc_castSucc, show ∀ j, (lh.2 j).1 = v j from fun _ => rfl]
        · ext i; induction i using Fin.lastCases <;> simp [Fin.snoc_last, Fin.snoc_castSucc, show ∀ j, (lh.2 j).2 = ps j from fun _ => rfl]
      rw [hLHS, Measure.prod_apply (hmeas_f hA)]
      calc ∫⁻ u : Order, ((τ.kernel q) lh.2)
              (Prod.mk u ⁻¹' ((fun up => (snocOrder v up.1, snocPrice ps up.2)) ⁻¹' A))
              ∂((σ.kernel q) (lh.2, lh.1))
          ≤ ∫⁻ u : Order, ((τ.kernel q) lh.2)
              (Prod.mk u ⁻¹' ((fun up => (snocOrder v up.1, snocPrice ps up.2)) ⁻¹' A))
              ∂(Measure.count) := by
            refine lintegral_mono' (Measure.le_intro fun s hs _ => ?_) le_rfl
            rw [Measure.count_apply hs]
            by_cases hne : s.Nonempty
            · calc ((σ.kernel q) (lh.2, lh.1)) s ≤ 1 := prob_le_one
                _ ≤ (s.encard : ENNReal) := by
                    exact_mod_cast Set.one_le_encard_iff_nonempty.2 hne
            · rw [Set.not_nonempty_iff_eq_empty.1 hne, measure_empty]
              exact bot_le
        _ = ∑ u : Order, ((τ.kernel q) lh.2)
              {p | (snocOrder v u, snocPrice ps p) ∈ A} := by
            rw [lintegral_fintype]
            simp only [Measure.count_singleton, mul_one]
            rfl
        _ = ∑ u : Order, (prefixStepK τ k hk v ps) {ps' | (snocOrder v u, ps') ∈ A} := by
            refine Finset.sum_congr rfl fun u _ => ?_
            unfold prefixStepK
            have hA' : MeasurableSet {ps' : Fin (k + 1) → ℝ | (snocOrder v u, ps') ∈ A} :=
              measurable_prodMk_left hA
            rw [Kernel.map_apply _ (measurable_snocPrice k),
              Measure.map_apply (measurable_snocPrice k) hA',
              Kernel.prod_apply, Kernel.id_apply,
              Measure.prod_apply ((measurable_snocPrice k) hA'), lintegral_dirac]
            simp only [Kernel.comap_apply, hzip]
            rfl
    -- Measurability of the RHS integrand (OrderSeq k is finite/discrete)
    have hRHS_meas : ∀ u : Order, Measurable (fun vp : OrderSeq k × (Fin k → ℝ) =>
        (prefixStepK τ k hk vp.1 vp.2) {ps' | (snocOrder vp.1 u, ps') ∈ A}) := by
      intro u
      have hterm : ∀ v : OrderSeq k, Measurable (fun ps : Fin k → ℝ =>
          (prefixStepK τ k hk v ps) {ps' | (snocOrder v u, ps') ∈ A}) := by
        intro v
        have hA' : MeasurableSet {ps' : Fin (k + 1) → ℝ | (snocOrder v u, ps') ∈ A} :=
          measurable_prodMk_left hA
        have : IsMarkovKernel (prefixStepK τ k hk v) := by
          unfold prefixStepK
          exact Kernel.IsMarkovKernel.map _ (measurable_snocPrice k)
        exact Kernel.measurable_coe _ hA'
      exact measurable_from_prod_countable_right fun v => hterm v
    calc opLaw μ σ τ (k + 1) hk A
        = ∫⁻ lh, ((stepKernel σ τ q lh).map projOP) A
            ∂(histLaw μ σ τ k (Nat.le_of_succ_le hk)) := by
          simp only [opLaw, histLaw]
          have hstepM : AEMeasurable (fun a => (stepKernel σ τ q a).map projOP)
              (histLaw μ σ τ k (Nat.le_of_succ_le hk)) := by
            have := Kernel.aemeasurable (μ := histLaw μ σ τ k (Nat.le_of_succ_le hk))
              ((stepKernel σ τ q).map projOP)
            have heq : (fun a => (stepKernel σ τ q a).map projOP) =
                ⇑((stepKernel σ τ q).map projOP) :=
              funext fun a => (Kernel.map_apply _ (measurable_projOP (k + 1)) a).symm
            exact heq ▸ this
          rw [Measure.map_bind (Kernel.aemeasurable _) (measurable_projOP (k + 1)).aemeasurable]
          exact Measure.bind_apply hA hstepM
      _ ≤ ∫⁻ lh, ∑ u : Order,
            (prefixStepK τ k hk (projOP lh).1 (projOP lh).2)
              {ps' | (snocOrder (projOP lh).1 u, ps') ∈ A}
            ∂(histLaw μ σ τ k (Nat.le_of_succ_le hk)) := lintegral_mono hstep_le
      _ = ∑ u : Order, ∫⁻ vp,
            (prefixStepK τ k hk vp.1 vp.2) {ps' | (snocOrder vp.1 u, ps') ∈ A}
            ∂(opLaw μ σ τ k (Nat.le_of_succ_le hk)) := by
          simp only [Fintype.sum_bool]
          have hadd := lintegral_add_left (μ := histLaw μ σ τ k (Nat.le_of_succ_le hk))
            ((hRHS_meas true).comp (measurable_projOP k))
            (fun lh => (prefixStepK τ k hk (projOP lh).1 (projOP lh).2)
              {ps' | (snocOrder (projOP lh).1 false, ps') ∈ A})
          refine hadd.trans ?_
          have hpair : ∀ u : Order,
              ∫⁻ lh, (prefixStepK τ k hk (projOP lh).1 (projOP lh).2)
                {ps' | (snocOrder (projOP lh).1 u, ps') ∈ A}
                ∂(histLaw μ σ τ k (Nat.le_of_succ_le hk)) =
              ∫⁻ vp, (prefixStepK τ k hk vp.1 vp.2) {ps' | (snocOrder vp.1 u, ps') ∈ A}
                ∂(opLaw μ σ τ k (Nat.le_of_succ_le hk)) := fun u =>
            (lintegral_map (hRHS_meas u) (measurable_projOP k)).symm
          exact congrArg₂ (· + ·) (hpair true) (hpair false)
      _ ≤ ∑ u : Order, ∫⁻ vp,
            (prefixStepK τ k hk vp.1 vp.2) {ps' | (snocOrder vp.1 u, ps') ∈ A}
            ∂(∑ v : OrderSeq k, (Measure.dirac v).prod (prefixPriceLaw τ k (Nat.le_of_succ_le hk) v)) :=
          Finset.sum_le_sum fun u _ => lintegral_mono' (ih (Nat.le_of_succ_le hk)) le_rfl
      _ = (∑ w : OrderSeq (k + 1), (Measure.dirac w).prod (prefixPriceLaw τ (k + 1) hk w)) A := by
          have hsum_apply : ∀ (s : Finset (OrderSeq (k + 1)))
              (ν : OrderSeq (k + 1) → Measure (OrderSeq (k + 1) × (Fin (k + 1) → ℝ))),
              (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
            intro s ν
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a t ha iht => simp [Finset.sum_insert ha, iht]
          rw [hsum_apply]
          have hlint_sum : ∀ (s : Finset (OrderSeq k))
              (ν : OrderSeq k → Measure (OrderSeq k × (Fin k → ℝ)))
              (f : OrderSeq k × (Fin k → ℝ) → ENNReal),
              ∫⁻ x, f x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫⁻ x, f x ∂(ν i) := by
            intro s ν f
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a t ha iht => simp [Finset.sum_insert ha, lintegral_add_measure, iht]
          simp_rw [hlint_sum]
          rw [Finset.sum_comm]
          let e : (OrderSeq k × Order) ≃ OrderSeq (k + 1) :=
            { toFun := fun vu => snocOrder vu.1 vu.2
              invFun := fun w => (fun i => w i.castSucc, w (Fin.last k))
              left_inv := fun ⟨v, u⟩ => by
                ext i <;> simp [snocOrder, Fin.snoc_castSucc, Fin.snoc_last]
              right_inv := fun w => by
                ext i
                induction i using Fin.lastCases with
                | last => simp [snocOrder, Fin.snoc_last]
                | cast j => simp [snocOrder, Fin.snoc_castSucc] }
          rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun v _ => ?_
          refine Finset.sum_congr rfl fun u _ => ?_
          have := prefixPriceLaw_isProb τ k (Nat.le_of_succ_le hk) v
          have : IsMarkovKernel (prefixStepK τ k hk v) := by
            unfold prefixStepK
            exact Kernel.IsMarkovKernel.map _ (measurable_snocPrice k)
          rw [lintegral_prod _ (hRHS_meas u).aemeasurable, lintegral_dirac]
          change _ = ((Measure.dirac (snocOrder v u)).prod
            (prefixPriceLaw τ (k + 1) hk (snocOrder v u))) A
          have := prefixPriceLaw_isProb τ (k + 1) hk (snocOrder v u)
          rw [Measure.prod_apply hA, lintegral_dirac]
          have hprev : (fun i : Fin k => snocOrder v u ⟨i.val, lt_trans i.isLt (Nat.lt_succ_self k)⟩) = v := by
            ext i
            exact @Fin.snoc_castSucc k (fun _ => Order) u v i
          simp only [prefixPriceLaw, hprev]
          rw [Measure.bind_apply (measurable_prodMk_left hA) (Kernel.aemeasurable _)]
          rfl

/-- Helper: integrability against a finite sum of measures. -/
lemma integrable_of_finset_sum_measure {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    (s : Finset ι) (ν : ι → Measure α) (f : α → ℝ)
    (h : ∀ i ∈ s, Integrable f (ν i)) :
    Integrable f (∑ i ∈ s, ν i) := by
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add_measure
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **Lemma (`fixedOrderInt_implies_onPathInt`):** Fixed-order integrability of Player 2's
prices implies on-path integrability against **every** strategy `σ` of Player 1. -/
theorem fixedOrderInt_implies_onPathInt {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σ : Strat1 n) (τ : Strat2 n) (hfix : FixedOrderInt τ) :
    OnPathInt μ σ τ := by
  intro q
  have hmeas_ps : Measurable (fun lh : ℝ × Hist n => fun i => (lh.2 i).2) :=
    measurable_pi_iff.2 fun i => measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)
  have hle : (gameLaw μ σ τ).map (fun lh : ℝ × Hist n => fun i => (lh.2 i).2) ≤
      ∑ ω : OrderSeq n, fixedPriceLaw τ ω := by
    have hmap : (gameLaw μ σ τ).map (fun lh : ℝ × Hist n => fun i => (lh.2 i).2) =
        (opLaw μ σ τ n le_rfl).map Prod.snd := by
      simp only [opLaw, gameLaw]
      rw [Measure.map_map measurable_snd (measurable_projOP n)]
      rfl
    rw [hmap]
    calc (opLaw μ σ τ n le_rfl).map Prod.snd
        ≤ (∑ ω : OrderSeq n, (Measure.dirac ω).prod (prefixPriceLaw τ n le_rfl ω)).map Prod.snd :=
          Measure.map_mono (opLaw_le_sum_prefix μ σ τ n le_rfl) measurable_snd
      _ = ∑ ω : OrderSeq n, ((Measure.dirac ω).prod (prefixPriceLaw τ n le_rfl ω)).map Prod.snd :=
          Measure.map_finset_sum measurable_snd.aemeasurable
      _ = ∑ ω : OrderSeq n, prefixPriceLaw τ n le_rfl ω := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          have := prefixPriceLaw_isProb τ n le_rfl ω
          rw [Measure.map_snd_prod, measure_univ, one_smul]
      _ = ∑ ω : OrderSeq n, fixedPriceLaw τ ω := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          exact prefixPriceLaw_eq_fixed τ ω n le_rfl
  have hint_sum : Integrable (fun ps : Fin n → ℝ => ps q) (∑ ω : OrderSeq n, fixedPriceLaw τ ω) :=
    integrable_of_finset_sum_measure Finset.univ _ _ fun ω _ => hfix ω q
  have hint_marg : Integrable (fun ps : Fin n → ℝ => ps q)
      ((gameLaw μ σ τ).map (fun lh : ℝ × Hist n => fun i => (lh.2 i).2)) :=
    hint_sum.mono_measure hle
  exact (integrable_map_measure (measurable_pi_apply q).aestronglyMeasurable
    hmeas_ps.aemeasurable).1 hint_marg

/-- `histLaw` is a probability measure at every round `k ≤ n`. -/
lemma histLaw_isProb {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σ : Strat1 n) (τ : Strat2 n) :
    ∀ (k : ℕ) (hk : k ≤ n), IsProbabilityMeasure (histLaw μ σ τ k hk)
  | 0, _ => by
      unfold histLaw
      have h0 : Measurable (fun l : ℝ => (l, (Fin.elim0 : Hist 0))) :=
        measurable_id.prodMk measurable_const
      exact ⟨by rw [Measure.map_apply h0 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  | k + 1, hk => by
      have := histLaw_isProb μ σ τ k (Nat.le_of_succ_le hk)
      have := σ.isMarkov ⟨k, Nat.lt_of_succ_le hk⟩
      have := τ.isMarkov ⟨k, Nat.lt_of_succ_le hk⟩
      have : IsMarkovKernel (stepKernel σ τ ⟨k, Nat.lt_of_succ_le hk⟩) := by
        unfold stepKernel
        refine Kernel.IsMarkovKernel.map _ ?_
        exact (measurable_fst.comp measurable_fst).prodMk
          ((measurable_snocHist k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      unfold histLaw
      exact ⟨by simp [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _), measure_univ]⟩

/-- Under `AssumptionA1`, `L ∈ [0, 1]` almost surely under `gameLaw`. -/
lemma fst_mem_Icc_ae {n : ℕ} (μ : Measure ℝ) (hA1 : AssumptionA1 μ)
    (σ : Strat1 n) (τ : Strat2 n) :
    ∀ᵐ lh ∂(gameLaw μ σ τ), lh.1 ∈ Icc (0 : ℝ) 1 := by
  have hL : ∀ᵐ l ∂μ, l ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨fμ, _, _, hμeq⟩ := hA1.exists_density
    rw [hμeq]
    refine ae_iff.2 ?_
    change ((volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun l => ENNReal.ofReal (fμ l))) (Icc (0 : ℝ) 1)ᶜ = 0
    rw [withDensity_apply _ measurableSet_Icc.compl, Measure.restrict_restrict measurableSet_Icc.compl,
      compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
  have hmarg : ∀ (k : ℕ) (hk : k ≤ n),
      (histLaw μ σ τ k hk).map Prod.fst = μ := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp only [histLaw]
      have h0 : Measurable (fun l : ℝ => (l, (Fin.elim0 : Hist 0))) :=
        measurable_id.prodMk measurable_const
      rw [Measure.map_map measurable_fst h0]
      simp [Function.comp_def]
    | succ k ih =>
      intro hk
      let q : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
      have := hA1.isProb
      have := histLaw_isProb μ σ τ k (Nat.le_of_succ_le hk)
      have := σ.isMarkov q
      have := τ.isMarkov q
      simp only [histLaw]
      rw [Measure.map_bind (Kernel.aemeasurable _) measurable_fst.aemeasurable]
      have hstep : ∀ lh : ℝ × Hist k, (stepKernel σ τ q lh).map Prod.fst = Measure.dirac lh.1 := by
        intro lh
        unfold stepKernel
        have hmeas_g : Measurable (fun x : (ℝ × Hist k) × (Order × ℝ) =>
            (x.1.1, snocHist x.1.2 x.2)) :=
          (measurable_fst.comp measurable_fst).prodMk
            ((measurable_snocHist k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        rw [Kernel.map_apply _ hmeas_g, Measure.map_map measurable_fst hmeas_g,
          Kernel.prod_apply, Kernel.id_apply]
        have hcomp : Prod.fst ∘ (fun x : (ℝ × Hist k) × (Order × ℝ) =>
            (x.1.1, snocHist x.1.2 x.2)) = fun x => x.1.1 := rfl
        rw [hcomp]
        have hfst_m : Measurable (fun x : (ℝ × Hist k) × (Order × ℝ) => x.1.1) :=
          measurable_fst.comp measurable_fst
        ext s hs
        rw [Measure.map_apply hfst_m hs, Measure.prod_apply (hfst_m hs),
          lintegral_dirac, Measure.dirac_apply' _ hs]
        by_cases hmem : lh.1 ∈ s <;> simp [hmem, Set.preimage, measure_univ]
      calc (histLaw μ σ τ k (Nat.le_of_succ_le hk)).bind
              (fun lh => (stepKernel σ τ q lh).map Prod.fst)
          = (histLaw μ σ τ k (Nat.le_of_succ_le hk)).map Prod.fst := by
            ext s hs
            rw [Measure.bind_apply hs (by
              simp_rw [hstep]; exact (Measure.measurable_dirac.comp measurable_fst).aemeasurable),
              Measure.map_apply measurable_fst hs]
            simp_rw [hstep, Measure.dirac_apply' _ hs]
            change ∫⁻ a : ℝ × Hist k, (Prod.fst ⁻¹' s).indicator (fun _ => (1 : ENNReal)) a
                ∂(histLaw μ σ τ k (Nat.le_of_succ_le hk)) = _
            rw [lintegral_indicator (measurable_fst hs), lintegral_one, Measure.restrict_apply_univ]
        _ = μ := ih (Nat.le_of_succ_le hk)
  have hfst : (gameLaw μ σ τ).map Prod.fst = μ := hmarg n le_rfl
  exact (ae_map_iff measurable_fst.aemeasurable measurableSet_Icc).1 (hfst.symm ▸ hL)

/-- `totalGain` is integrable under `gameLaw` whenever `FixedOrderInt τ` holds. -/
theorem integrable_totalGain {n : ℕ} (μ : Measure ℝ) (hA1 : AssumptionA1 μ)
    (σ : Strat1 n) (τ : Strat2 n) (hfix : FixedOrderInt τ) :
    Integrable totalGain (gameLaw μ σ τ) := by
  have : IsProbabilityMeasure μ := hA1.isProb
  haveI : IsProbabilityMeasure (gameLaw μ σ τ) := histLaw_isProb μ σ τ n le_rfl
  have hon := fixedOrderInt_implies_onPathInt μ σ τ hfix
  unfold totalGain
  refine Integrable.const_mul ?_ _
  have hterm : ∀ q : Fin n, Integrable (fun lh : ℝ × Hist n => orderSign (lh.2 q).1 * (lh.1 - (lh.2 q).2))
      (gameLaw μ σ τ) := by
    intro q
    have hL : Integrable (fun lh : ℝ × Hist n => lh.1) (gameLaw μ σ τ) := by
      refine Integrable.of_bound measurable_fst.aestronglyMeasurable 1 ?_
      filter_upwards [fst_mem_Icc_ae μ hA1 σ τ] with lh hlh
      rw [Real.norm_eq_abs, abs_of_nonneg hlh.1]
      exact hlh.2
    have hdiff : Integrable (fun lh : ℝ × Hist n => lh.1 - (lh.2 q).2) (gameLaw μ σ τ) :=
      hL.sub (hon q)
    refine hdiff.norm.mono' ?_ (ae_of_all _ fun lh => ?_)
    · exact ((measurable_of_finite orderSign).comp (measurable_fst.comp
        ((measurable_pi_apply q).comp measurable_snd))).aestronglyMeasurable.mul
        hdiff.aestronglyMeasurable
    · simp only [Real.norm_eq_abs, abs_mul]
      have hsign : |orderSign (lh.2 q).1| = 1 := by cases (lh.2 q).1 <;> simp [orderSign]
      rw [hsign, one_mul]
  have hsum : ∀ s : Finset (Fin n),
      Integrable (fun lh : ℝ × Hist n => ∑ q ∈ s, orderSign (lh.2 q).1 * (lh.1 - (lh.2 q).2))
        (gameLaw μ σ τ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha iht =>
      have : (fun lh : ℝ × Hist n => ∑ q ∈ insert a t, orderSign (lh.2 q).1 * (lh.1 - (lh.2 q).2)) =
          fun lh => orderSign (lh.2 a).1 * (lh.1 - (lh.2 a).2) +
            ∑ q ∈ t, orderSign (lh.2 q).1 * (lh.1 - (lh.2 q).2) := by
        ext lh; exact Finset.sum_insert ha
      rw [this]
      exact (hterm a).add iht
  exact hsum Finset.univ

/-- `H ∘ totalGain` is integrable under `gameLaw` whenever `AssumptionA1`, `AssumptionA2`,
and `FixedOrderInt τ` hold. So no payoff in `IsNashEquilibrium` is `0` by convention. -/
theorem integrable_H_totalGain {n : ℕ} (μ : Measure ℝ) (H : ℝ → ℝ)
    (hA1 : AssumptionA1 μ) (hA2 : AssumptionA2 H)
    (σ : Strat1 n) (τ : Strat2 n) (hfix : FixedOrderInt τ) :
    Integrable (fun lh => H (totalGain lh)) (gameLaw μ σ τ) := by
  have := hA1.isProb
  haveI : IsProbabilityMeasure (gameLaw μ σ τ) := histLaw_isProb μ σ τ n le_rfl
  obtain ⟨ε, K, hε, hderiv⟩ := hA2.deriv_bounds
  have hK : 0 ≤ K := le_of_lt (lt_trans hε (lt_trans (hderiv 0).1 (hderiv 0).2))
  have hdiff : Differentiable ℝ H := hA2.contDiff.differentiable (by norm_num)
  have hLip : LipschitzWith ⟨K, hK⟩ H :=
    lipschitzWith_of_nnNorm_deriv_le hdiff fun x => by
      have hx := hderiv x
      exact (Real.norm_eq_abs _).trans_le (abs_le.2 ⟨by linarith, by linarith⟩)
  have hgain := integrable_totalGain μ hA1 σ τ hfix
  have hbound : Integrable (fun lh => |H 0| + K * |totalGain lh|) (gameLaw μ σ τ) :=
    (integrable_const |H 0|).add (hgain.norm.const_mul K)
  refine hbound.mono' (hA2.contDiff.continuous.comp_aestronglyMeasurable hgain.aestronglyMeasurable)
    (ae_of_all _ fun lh => ?_)
  have hd := hLip.dist_le_mul (totalGain lh) 0
  simp only [Real.dist_eq, sub_zero] at hd
  change |H (totalGain lh) - H 0| ≤ K * |totalGain lh| at hd
  have htri : |H (totalGain lh)| - |H 0| ≤ |H (totalGain lh) - H 0| :=
    abs_sub_abs_le_abs_sub _ _
  calc ‖H (totalGain lh)‖ = |H (totalGain lh)| := Real.norm_eq_abs _
    _ ≤ |H (totalGain lh) - H 0| + |H 0| := by linarith
    _ ≤ K * |totalGain lh| + |H 0| := by linarith
    _ = |H 0| + K * |totalGain lh| := add_comm _ _



/-! ## 8. Pure strategy algebra and Step 1 (`g2_le_pureJ`) -/

/-- Prefix of an order sequence before round `q`. -/
def prefixOrder {n : ℕ} (q : Fin n) (ω : OrderSeq n) : OrderSeq q.val :=
  fun i => ω ⟨i.val, lt_trans i.isLt q.isLt⟩

/-- Scaled sum of orders `S(ω) = n^{-1/2} ∑ u_q`. -/
noncomputable def orderSum {n : ℕ} (ω : OrderSeq n) : ℝ :=
  (Real.sqrt n)⁻¹ * ∑ q : Fin n, orderSign (ω q)

/-- Pure strategy value `A_p(ω) = n^{-1/2} ∑ u_q p_q(ω_{<q})`. -/
noncomputable def pureA {n : ℕ} (p : PurePrice n) (ω : OrderSeq n) : ℝ :=
  (Real.sqrt n)⁻¹ * ∑ q : Fin n, orderSign (ω q) * p q (prefixOrder q ω)

/-- `m_p(l) = max_{ω ∈ Ω_n} (l * S(ω) - A_p(ω))`. -/
noncomputable def pureM {n : ℕ} (p : PurePrice n) (l : ℝ) : ℝ :=
  Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩
    (fun ω : OrderSeq n => l * orderSum ω - pureA p ω)

/-- Reduced payoff `J(p) = E_μ[H(m_p(L))]`. -/
noncomputable def pureJ {n : ℕ} (μ : Measure ℝ) (H : ℝ → ℝ) (p : PurePrice n) : ℝ :=
  ∫ l, H (pureM p l) ∂μ

lemma le_pureM {n : ℕ} (p : PurePrice n) (l : ℝ) (ω : OrderSeq n) :
    l * orderSum ω - pureA p ω ≤ pureM p l :=
  Finset.le_sup' (f := fun ω : OrderSeq n => l * orderSum ω - pureA p ω) (Finset.mem_univ ω)

lemma sub_pureM_le_pureA {n : ℕ} (p : PurePrice n) (l : ℝ) (ω : OrderSeq n) :
    l * orderSum ω - pureM p l ≤ pureA p ω := by
  linarith [le_pureM p l ω]

lemma continuous_pureM {n : ℕ} (p : PurePrice n) : Continuous (pureM p) := by
  unfold pureM
  refine Continuous.finset_sup'_apply ⟨fun _ => false, Finset.mem_univ _⟩ ?_
  intro ω _
  exact (continuous_id.mul continuous_const).sub continuous_const

lemma abs_pureM_le {n : ℕ} (p : PurePrice n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℝ, |pureM p l| ≤ C * (1 + |l|) := by
  let B : ℝ := Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩
    (fun ω : OrderSeq n => max |orderSum ω| |pureA p ω|)
  have hB0 : 0 ≤ B :=
    le_trans (abs_nonneg _) (le_trans (le_max_left _ _)
      (Finset.le_sup' (f := fun ω : OrderSeq n => max |orderSum ω| |pureA p ω|)
        (Finset.mem_univ (fun _ => false))))
  refine ⟨B, hB0, fun l => ?_⟩
  rw [abs_le]
  constructor
  · have hω := le_pureM p l (fun _ => false)
    have hS : |orderSum (fun _ : Fin n => false)| ≤ B :=
      le_trans (le_max_left _ _)
        (Finset.le_sup' (f := fun ω : OrderSeq n => max |orderSum ω| |pureA p ω|) (Finset.mem_univ _))
    have hA : |pureA p (fun _ : Fin n => false)| ≤ B :=
      le_trans (le_max_right _ _)
        (Finset.le_sup' (f := fun ω : OrderSeq n => max |orderSum ω| |pureA p ω|) (Finset.mem_univ _))
    have hlS : -(B * |l|) ≤ l * orderSum (fun _ : Fin n => false) := by
      have := neg_abs_le (l * orderSum (fun _ : Fin n => false))
      rw [abs_mul] at this
      have : |l| * |orderSum (fun _ : Fin n => false)| ≤ B * |l| := by nlinarith [abs_nonneg l]
      linarith
    have hA' : pureA p (fun _ : Fin n => false) ≤ B := (abs_le.1 hA).2
    linarith
  · refine Finset.sup'_le _ _ fun ω _ => ?_
    have hS : |orderSum ω| ≤ B :=
      le_trans (le_max_left _ _)
        (Finset.le_sup' (f := fun ω : OrderSeq n => max |orderSum ω| |pureA p ω|) (Finset.mem_univ ω))
    have hA : |pureA p ω| ≤ B :=
      le_trans (le_max_right _ _)
        (Finset.le_sup' (f := fun ω : OrderSeq n => max |orderSum ω| |pureA p ω|) (Finset.mem_univ ω))
    have hlS : l * orderSum ω ≤ B * |l| := by
      have := le_abs_self (l * orderSum ω)
      rw [abs_mul] at this
      have : |l| * |orderSum ω| ≤ B * |l| := by nlinarith [abs_nonneg l]
      linarith
    have hA' : -B ≤ pureA p ω := (abs_le.1 hA).1
    linarith

lemma totalGain_pure_eq {n : ℕ} (p : PurePrice n) (l : ℝ) (ω : OrderSeq n) :
    (Real.sqrt n)⁻¹ * ∑ q : Fin n, orderSign (ω q) * (l - p q (prefixOrder q ω)) =
      l * orderSum ω - pureA p ω := by
  unfold orderSum pureA
  have h : ∑ q : Fin n, orderSign (ω q) * (l - p q (prefixOrder q ω)) =
      l * (∑ q : Fin n, orderSign (ω q)) -
      ∑ q : Fin n, orderSign (ω q) * p q (prefixOrder q ω) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun q _ => mul_comm _ _
  rw [h]; ring

lemma sum_pureA_eq_zero {n : ℕ} (p : PurePrice n) :
    ∑ ω : OrderSeq n, pureA p ω = 0 := by
  unfold pureA
  rw [← Finset.mul_sum, Finset.sum_comm]
  suffices h : ∀ q : Fin n,
      ∑ ω : OrderSeq n, orderSign (ω q) * p q (prefixOrder q ω) = 0 by
    simp [h]
  intro q
  let flip : OrderSeq n ≃ OrderSeq n :=
    { toFun := fun ω i => if i = q then !(ω i) else ω i
      invFun := fun ω i => if i = q then !(ω i) else ω i
      left_inv := fun ω => by ext i; by_cases hi : i = q <;> simp [hi]
      right_inv := fun ω => by ext i; by_cases hi : i = q <;> simp [hi] }
  have hneg : ∀ ω : OrderSeq n,
      orderSign (flip ω q) * p q (prefixOrder q (flip ω)) =
      -(orderSign (ω q) * p q (prefixOrder q ω)) := by
    intro ω
    have hpre : prefixOrder q (flip ω) = prefixOrder q ω := by
      ext i
      have hne : (⟨i.val, lt_trans i.isLt q.isLt⟩ : Fin n) ≠ q := by
        intro heq; exact absurd (congrArg Fin.val heq) (ne_of_lt i.isLt)
      simp [prefixOrder, flip, hne]
    rw [hpre]
    have hf : flip ω q = !(ω q) := by simp [flip]
    rw [hf]
    cases ω q <;> simp [orderSign]
  have heq : ∑ ω : OrderSeq n, orderSign (ω q) * p q (prefixOrder q ω) =
      -(∑ ω : OrderSeq n, orderSign (ω q) * p q (prefixOrder q ω)) := by
    calc ∑ ω : OrderSeq n, orderSign (ω q) * p q (prefixOrder q ω)
        = ∑ ω : OrderSeq n, orderSign (flip ω q) * p q (prefixOrder q (flip ω)) :=
          (Equiv.sum_comp flip _).symm
      _ = ∑ ω : OrderSeq n, -(orderSign (ω q) * p q (prefixOrder q ω)) :=
          Finset.sum_congr rfl fun ω _ => hneg ω
      _ = -(∑ ω : OrderSeq n, orderSign (ω q) * p q (prefixOrder q ω)) :=
          Finset.sum_neg_distrib _
  linarith

/-- Marginal of `histLaw` on `L` equals `μ` at every round `k ≤ n`. -/
lemma histLaw_map_fst {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σ : Strat1 n) (τ : Strat2 n) :
    ∀ (k : ℕ) (hk : k ≤ n), (histLaw μ σ τ k hk).map Prod.fst = μ
  | 0, _ => by
      simp only [histLaw]
      have h0 : Measurable (fun l : ℝ => (l, (Fin.elim0 : Hist 0))) :=
        measurable_id.prodMk measurable_const
      rw [Measure.map_map measurable_fst h0]
      simp [Function.comp_def]
  | k + 1, hk => by
      let q : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
      have := histLaw_isProb μ σ τ k (Nat.le_of_succ_le hk)
      have := σ.isMarkov q
      have := τ.isMarkov q
      simp only [histLaw]
      rw [Measure.map_bind (Kernel.aemeasurable _) measurable_fst.aemeasurable]
      have hstep : ∀ lh : ℝ × Hist k, (stepKernel σ τ q lh).map Prod.fst = Measure.dirac lh.1 := by
        intro lh
        have hmeas_g : Measurable (fun x : (ℝ × Hist k) × (Order × ℝ) =>
            (x.1.1, snocHist x.1.2 x.2)) :=
          (measurable_fst.comp measurable_fst).prodMk
            ((measurable_snocHist k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        dsimp only [stepKernel]
        rw [Kernel.map_apply _ hmeas_g, Measure.map_map measurable_fst hmeas_g,
          Kernel.prod_apply, Kernel.id_apply]
        have hcomp : Prod.fst ∘ (fun x : (ℝ × Hist k) × (Order × ℝ) =>
            (x.1.1, snocHist x.1.2 x.2)) = fun x => x.1.1 := rfl
        rw [hcomp]
        have hfst_m : Measurable (fun x : (ℝ × Hist k) × (Order × ℝ) => x.1.1) :=
          measurable_fst.comp measurable_fst
        ext s hs
        rw [Measure.map_apply hfst_m hs, Measure.prod_apply (hfst_m hs),
          lintegral_dirac, Measure.dirac_apply' _ hs]
        by_cases hmem : lh.1 ∈ s <;> simp [hmem, Set.preimage, measure_univ]
      calc (histLaw μ σ τ k (Nat.le_of_succ_le hk)).bind
              (fun lh => (stepKernel σ τ q lh).map Prod.fst)
          = (histLaw μ σ τ k (Nat.le_of_succ_le hk)).map Prod.fst := by
            ext s hs
            rw [Measure.bind_apply hs (by
              simp_rw [hstep]; exact (Measure.measurable_dirac.comp measurable_fst).aemeasurable),
              Measure.map_apply measurable_fst hs]
            simp_rw [hstep, Measure.dirac_apply' _ hs]
            change ∫⁻ a : ℝ × Hist k, (Prod.fst ⁻¹' s).indicator (fun _ => (1 : ENNReal)) a
                ∂(histLaw μ σ τ k (Nat.le_of_succ_le hk)) = _
            rw [lintegral_indicator (measurable_fst hs), lintegral_one, Measure.restrict_apply_univ]
        _ = μ := histLaw_map_fst μ σ τ k (Nat.le_of_succ_le hk)

/-- Pure price vector generated by `p` along a fixed order sequence `ω` through round `k`. -/
def purePriceSeq {n : ℕ} (p : PurePrice n) (ω : OrderSeq n) (k : ℕ) (hk : k ≤ n) : Fin k → ℝ :=
  fun i => p ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ (fun j => ω ⟨j.val, lt_of_lt_of_le j.isLt (le_trans (le_of_lt i.isLt) hk)⟩)

/-- For a pure strategy `embedPure p`, `fixedPricePrefixLaw` is a Dirac mass at `purePriceSeq`. -/
lemma fixedPricePrefixLaw_embedPure {n : ℕ} (p : PurePrice n) (ω : OrderSeq n) :
    ∀ (k : ℕ) (hk : k ≤ n),
      fixedPricePrefixLaw (embedPure p) ω k hk = Measure.dirac (purePriceSeq p ω k hk)
  | 0, _ => by
      simp only [fixedPricePrefixLaw]
      congr 1; funext i; exact i.elim0
  | k + 1, hk => by
      let q : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
      have := (embedPure p).isMarkov q
      simp only [fixedPricePrefixLaw]
      rw [fixedPricePrefixLaw_embedPure p ω k (Nat.le_of_succ_le hk)]
      ext s hs
      rw [Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_dirac]
      dsimp only [fixedStepKernel]
      rw [Kernel.map_apply _ (measurable_snocPrice k),
        Measure.map_apply (measurable_snocPrice k) hs,
        Kernel.prod_apply, Kernel.id_apply,
        Measure.prod_apply ((measurable_snocPrice k) hs), lintegral_dirac,
        Kernel.comap_apply]
      have hk_det : (embedPure p).kernel q
          (fun i : Fin k => (ω ⟨i.val, lt_trans i.isLt (Nat.lt_of_succ_le hk)⟩,
            purePriceSeq p ω k (Nat.le_of_succ_le hk) i)) =
          Measure.dirac (p q (fun i : Fin k => ω ⟨i.val, lt_trans i.isLt (Nat.lt_of_succ_le hk)⟩)) := by
        simp [embedPure, Kernel.deterministic_apply]; rfl
      rw [hk_det, Measure.dirac_apply' _ (measurable_prodMk_left ((measurable_snocPrice k) hs)),
        Measure.dirac_apply' _ hs]
      have hsn : snocPrice (purePriceSeq p ω k (Nat.le_of_succ_le hk))
          (p q (fun i : Fin k => ω ⟨i.val, lt_trans i.isLt (Nat.lt_of_succ_le hk)⟩)) =
          purePriceSeq p ω (k + 1) hk := by
        funext i
        induction i using Fin.lastCases with
        | last => simp [snocPrice, Fin.snoc_last, purePriceSeq, q]
        | cast j => simp [snocPrice, Fin.snoc_castSucc, purePriceSeq]
      change Set.indicator (Prod.mk (purePriceSeq p ω k (Nat.le_of_succ_le hk)) ⁻¹'
        ((fun x : (Fin k → ℝ) × ℝ => snocPrice x.1 x.2) ⁻¹' s))
        (fun _ => (1 : ENNReal)) _ = Set.indicator s (fun _ => (1 : ENNReal)) _
      by_cases hmem : purePriceSeq p ω (k + 1) hk ∈ s
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem]
        change snocPrice (purePriceSeq p ω k (Nat.le_of_succ_le hk))
          (p q (fun i : Fin k => ω ⟨i.val, lt_trans i.isLt (Nat.lt_of_succ_le hk)⟩)) ∈ s
        rwa [hsn]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem]
        change ¬snocPrice (purePriceSeq p ω k (Nat.le_of_succ_le hk))
          (p q (fun i : Fin k => ω ⟨i.val, lt_trans i.isLt (Nat.lt_of_succ_le hk)⟩)) ∈ s
        rwa [hsn]

/-- Every pure reduced price strategy `embedPure p` is admissible (`FixedOrderInt`). -/
lemma fixedOrderInt_embedPure {n : ℕ} (p : PurePrice n) : FixedOrderInt (embedPure p) := by
  intro ω q
  unfold fixedPriceLaw
  rw [fixedPricePrefixLaw_embedPure p ω n le_rfl]
  exact integrable_dirac (by norm_num)

/-- Under `histLaw μ σ (embedPure p) k`, all prices in rounds `< k` agree with `p` almost surely. -/
lemma histLaw_embedPure_prices_ae {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σ : Strat1 n) (p : PurePrice n) :
    ∀ (k : ℕ) (hk : k ≤ n),
      ∀ᵐ lh ∂(histLaw μ σ (embedPure p) k hk),
        ∀ i : Fin k, (lh.2 i).2 = p ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
          (fun j => (lh.2 ⟨j.val, lt_trans j.isLt i.isLt⟩).1)
  | 0, _ => ae_of_all _ fun _ i => i.elim0
  | k + 1, hk => by
      let q : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
      have := histLaw_isProb μ σ (embedPure p) k (Nat.le_of_succ_le hk)
      have := σ.isMarkov q
      have := (embedPure p).isMarkov q
      have ih := histLaw_embedPure_prices_ae μ σ p k (Nat.le_of_succ_le hk)
      let bad : Set (ℝ × Hist (k + 1)) :=
        {lh | ¬∀ i : Fin (k + 1), (lh.2 i).2 = p ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
          (fun j => (lh.2 ⟨j.val, lt_trans j.isLt i.isLt⟩).1)}
      have hbad_meas : MeasurableSet bad := by
        have hbad_eq : bad = (⋂ i : Fin (k + 1),
          {lh : ℝ × Hist (k + 1) | (lh.2 i).2 = p ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
            (fun j => (lh.2 ⟨j.val, lt_trans j.isLt i.isLt⟩).1)})ᶜ := by
          ext lh; simp [bad]
        rw [hbad_eq]
        refine (MeasurableSet.iInter fun i : Fin (k + 1) => ?_).compl
        exact measurableSet_eq_fun
          (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd))
          ((measurable_of_finite (p ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)).comp
            (measurable_pi_iff.2 fun j : Fin i.val =>
              measurable_fst.comp ((measurable_pi_apply (⟨j.val, lt_trans j.isLt i.isLt⟩ : Fin (k + 1))).comp measurable_snd)))
      refine ae_iff.2 ?_
      change (histLaw μ σ (embedPure p) (k + 1) hk) bad = 0
      unfold histLaw
      rw [Measure.bind_apply hbad_meas (Kernel.aemeasurable _)]
      refine (lintegral_eq_zero_iff (Kernel.measurable_coe _ hbad_meas)).2 ?_
      filter_upwards [ih] with x hx
      have hmeas_g : Measurable (fun y : (ℝ × Hist k) × (Order × ℝ) =>
          (y.1.1, snocHist y.1.2 y.2)) :=
        (measurable_fst.comp measurable_fst).prodMk
          ((measurable_snocHist k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have hpre : MeasurableSet (Prod.mk x ⁻¹'
          ((fun y : (ℝ × Hist k) × (Order × ℝ) => (y.1.1, snocHist y.1.2 y.2)) ⁻¹' bad)) :=
        measurable_prodMk_left (hmeas_g hbad_meas)
      dsimp only [stepKernel]
      rw [Kernel.map_apply _ hmeas_g, Measure.map_apply hmeas_g hbad_meas,
        Kernel.prod_apply, Kernel.id_apply, Measure.prod_apply (hmeas_g hbad_meas), lintegral_dirac,
        Kernel.comap_apply, Kernel.prod_apply, Measure.prod_apply hpre]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hpre)).2 (ae_of_all _ fun u => ?_)
      rw [Kernel.comap_apply]
      have hk_det : (embedPure p).kernel q x.2 =
          Measure.dirac (p q (fun j : Fin k => (x.2 j).1)) := by
        simp [embedPure, Kernel.deterministic_apply]; rfl
      change ((embedPure p).kernel q x.2) _ = 0
      rw [hk_det, Measure.dirac_apply' _ (measurable_prodMk_left hpre), Set.indicator_of_notMem]
      simp only [Set.mem_preimage, bad, Set.mem_ofPred_eq, not_not]
      intro i
      induction i using Fin.lastCases with
      | last =>
          have hsn : @Fin.snoc k (fun _ => Order × ℝ) x.2 (u, p q (fun j => (x.2 j).1)) (Fin.last k) =
              (u, p q (fun j => (x.2 j).1)) := Fin.snoc_last _ _
          have hprev : (fun j : Fin k =>
              (snocHist x.2 (u, p q (fun j => (x.2 j).1)) ⟨j.val, lt_trans j.isLt (Fin.last k).isLt⟩).1) =
              fun j => (x.2 j).1 := by
            funext j
            have := @Fin.snoc_castSucc k (fun _ => Order × ℝ) (u, p q (fun j => (x.2 j).1)) x.2 j
            exact congr_arg (@Prod.fst Order ℝ) this
          change (snocHist x.2 (u, p q (fun j => (x.2 j).1)) (Fin.last k)).2 =
            p q (fun j => (snocHist x.2 (u, p q (fun j => (x.2 j).1)) ⟨j.val, lt_trans j.isLt (Fin.last k).isLt⟩).1)
          rw [hprev]
          exact congr_arg (@Prod.snd Order ℝ) hsn
      | cast j =>
          have hcast := @Fin.snoc_castSucc k (fun _ => Order × ℝ) (u, p q (fun j => (x.2 j).1)) x.2 j
          have hprev : (fun m : Fin j.val =>
              (snocHist x.2 (u, p q (fun j => (x.2 j).1)) ⟨m.val, lt_trans m.isLt j.castSucc.isLt⟩).1) =
              fun m => (x.2 ⟨m.val, lt_trans m.isLt j.isLt⟩).1 := by
            funext m
            have hm := @Fin.snoc_castSucc k (fun _ => Order × ℝ) (u, p q (fun j => (x.2 j).1)) x.2
              ⟨m.val, lt_trans m.isLt j.isLt⟩
            exact congr_arg (@Prod.fst Order ℝ) hm
          change (snocHist x.2 (u, p q (fun j => (x.2 j).1)) j.castSucc).2 =
            p ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hk)⟩
              (fun m => (snocHist x.2 (u, p q (fun j => (x.2 j).1)) ⟨m.val, lt_trans m.isLt j.castSucc.isLt⟩).1)
          rw [hprev, show (snocHist x.2 (u, p q (fun j => (x.2 j).1)) j.castSucc).2 = (x.2 j).2 from
            congr_arg (@Prod.snd Order ℝ) hcast]
          exact hx j

/-- **Step 1 (`step1_g2_le_pureJ`):** In any Nash equilibrium `(σ, τ)`, for every pure reduced
strategy `p` of Player 2, `g2 μ H σ τ ≤ J(p)`. -/
theorem step1_g2_le_pureJ {n : ℕ} (μ : Measure ℝ) (H : ℝ → ℝ)
    (hA1 : AssumptionA1 μ) (hA2 : AssumptionA2 H)
    (σ : Strat1 n) (τ : Strat2 n) (hNE : IsNashEquilibrium μ H σ τ) (p : PurePrice n) :
    g2 μ H σ τ ≤ pureJ μ H p := by
  haveI : IsProbabilityMeasure μ := hA1.isProb
  haveI : IsProbabilityMeasure (gameLaw μ σ (embedPure p)) :=
    histLaw_isProb μ σ (embedPure p) n le_rfl
  have h1 : g2 μ H σ τ ≤ g2 μ H σ (embedPure p) :=
    hNE.p2_opt (embedPure p) (fixedOrderInt_embedPure p)
  have hH_int := integrable_H_totalGain μ H hA1 hA2 σ (embedPure p) (fixedOrderInt_embedPure p)
  obtain ⟨C, hC0, hC⟩ := abs_pureM_le p
  obtain ⟨ε, K, hε, hderiv⟩ := hA2.deriv_bounds
  have hK : 0 ≤ K := le_of_lt (lt_trans hε (lt_trans (hderiv 0).1 (hderiv 0).2))
  have hLip : LipschitzWith ⟨K, hK⟩ H :=
    lipschitzWith_of_nnNorm_deriv_le (hA2.contDiff.differentiable (by norm_num)) fun x => by
      have hx := hderiv x
      exact (Real.norm_eq_abs _).trans_le (abs_le.2 ⟨by linarith, by linarith⟩)
  have hM_int_μ : Integrable (fun l : ℝ => H (pureM p l)) μ := by
    refine Integrable.of_bound
      (hA2.contDiff.continuous.comp (continuous_pureM p)).aestronglyMeasurable
      (|H 0| + K * (2 * C)) ?_
    obtain ⟨fμ, _, _, hμeq⟩ := hA1.exists_density
    have hL : ∀ᵐ l ∂μ, l ∈ Icc (0 : ℝ) 1 := by
      rw [hμeq]
      refine ae_iff.2 ?_
      change ((volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun l => ENNReal.ofReal (fμ l))) (Icc (0 : ℝ) 1)ᶜ = 0
      rw [withDensity_apply _ measurableSet_Icc.compl, Measure.restrict_restrict measurableSet_Icc.compl,
        compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
    filter_upwards [hL] with l hl
    have hd := hLip.dist_le_mul (pureM p l) 0
    simp only [Real.dist_eq, sub_zero] at hd
    change |H (pureM p l) - H 0| ≤ K * |pureM p l| at hd
    have hml := hC l
    rw [abs_of_nonneg hl.1] at hml
    have htri := abs_sub_abs_le_abs_sub (H (pureM p l)) (H 0)
    have hml' : |pureM p l| ≤ 2 * C := by nlinarith [hl.2, hml, hC0]
    have hKml : K * |pureM p l| ≤ K * (2 * C) := mul_le_mul_of_nonneg_left hml' hK
    rw [Real.norm_eq_abs]; linarith
  have hM_int_game : Integrable (fun lh : ℝ × Hist n => H (pureM p lh.1))
      (gameLaw μ σ (embedPure p)) := by
    have hfst : (gameLaw μ σ (embedPure p)).map Prod.fst = μ :=
      histLaw_map_fst μ σ (embedPure p) n le_rfl
    exact (integrable_map_measure
      (hA2.contDiff.continuous.comp (continuous_pureM p)).aestronglyMeasurable
      measurable_fst.aemeasurable).1 (by rwa [hfst])
  have h2 : g2 μ H σ (embedPure p) ≤ pureJ μ H p := by
    unfold g2 pureJ
    calc ∫ lh, H (totalGain lh) ∂(gameLaw μ σ (embedPure p))
        ≤ ∫ lh, H (pureM p lh.1) ∂(gameLaw μ σ (embedPure p)) := by
          refine integral_mono_ae hH_int hM_int_game ?_
          filter_upwards [histLaw_embedPure_prices_ae μ σ p n le_rfl] with lh hplh
          refine hA2.strictMono.monotone ?_
          let ω : OrderSeq n := fun q => (lh.2 q).1
          have htg : totalGain lh =
              (Real.sqrt n)⁻¹ * ∑ q : Fin n, orderSign (ω q) * (lh.1 - p q (prefixOrder q ω)) := by
            unfold totalGain
            congr 1; refine Finset.sum_congr rfl fun q _ => ?_
            rw [hplh q]; rfl
          rw [htg, totalGain_pure_eq]
          exact le_pureM p lh.1 ω
      _ = ∫ l, H (pureM p l) ∂μ := by
          conv_rhs => rw [← histLaw_map_fst μ σ (embedPure p) n le_rfl]
          exact (integral_map measurable_fst.aemeasurable
            (hA2.contDiff.continuous.comp (continuous_pureM p)).aestronglyMeasurable).symm
  exact le_trans h1 h2

/-- Pad a length-`k` order prefix to a full length-`n` sequence with `false`. -/
def padOrder {n k : ℕ} (v : OrderSeq k) : OrderSeq n :=
  fun i => if h : i.val < k then v ⟨i.val, h⟩ else false

/-- The averaged pure reduced strategy `p̄` of Lemma 5, defined under the fixed-order law
`fixedPriceLaw τ` (independent of `σ`). -/
noncomputable def avgPure {n : ℕ} (τ : Strat2 n) : PurePrice n :=
  fun q v => ∫ ps, ps q ∂(fixedPriceLaw τ (padOrder v))



/-! ## 9. Marginal equality (`hmarg_eq`): reduced strategy ignores past prices

For any reduced strategy `σstar : ReducedStrat1 n` and any two strategies `τ₁, τ₂ : Strat2 n`
of Player 2 (in particular, `embedPure p₁` and `embedPure p₂`), the induced joint laws of
`(L, orders)` are identical, because Player 1's kernel `embedRed1 σstar` ignores past prices.
No `sorry`, no axioms.
-/

/-- Projection from `(L, h_k)` to `(L, order sequence)`. -/
def projLO {k : ℕ} (lh : ℝ × Hist k) : ℝ × OrderSeq k :=
  (lh.1, fun i => (lh.2 i).1)

lemma measurable_projLO (k : ℕ) : Measurable (projLO (k := k)) :=
  measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))

/-- One-step transition kernel on `(L, order sequence)` for a reduced strategy `σstar`. -/
noncomputable def redOrderStepKernel {n : ℕ} (σstar : ReducedStrat1 n) (q : Fin n) :
    Kernel (ℝ × OrderSeq q.val) (ℝ × OrderSeq (q.val + 1)) :=
  let ku : Kernel (ℝ × OrderSeq q.val) Order :=
    (σstar.kernel q).comap Prod.swap measurable_swap
  (Kernel.id ×ₖ ku).map (fun x => (x.1.1, snocOrder x.1.2 x.2))

/-- Recursive law of `(L, orders)` through round `k` for a reduced strategy `σstar`. -/
noncomputable def redOrderLaw {n : ℕ} (μ : Measure ℝ) (σstar : ReducedStrat1 n) :
    ∀ (k : ℕ), k ≤ n → Measure (ℝ × OrderSeq k)
  | 0, _ => μ.map (fun l => (l, Fin.elim0))
  | k + 1, hk =>
      (redOrderLaw μ σstar k (Nat.le_of_succ_le hk)).bind
        (redOrderStepKernel σstar ⟨k, Nat.lt_of_succ_le hk⟩)

lemma measurable_snocOrder (k : ℕ) :
    Measurable (fun x : OrderSeq k × Order => snocOrder x.1 x.2) :=
  measurable_pi_iff.2 fun i => by
    induction i using Fin.lastCases with
    | last => simp [snocOrder, Fin.snoc_last]; exact measurable_snd
    | cast j => simp [snocOrder, Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst

/-- For any `τ : Strat2 n`, the `(L, orders)` marginal of `histLaw μ (embedRed1 σstar) τ k`
equals `redOrderLaw μ σstar k` (independent of `τ`). -/
lemma histLaw_map_lo_eq_redOrderLaw {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σstar : ReducedStrat1 n) (τ : Strat2 n) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (histLaw μ (embedRed1 σstar) τ k hk).map projLO = redOrderLaw μ σstar k hk
  | 0, _ => by
      simp only [histLaw, redOrderLaw]
      have h0 : Measurable (fun l : ℝ => (l, (Fin.elim0 : Hist 0))) :=
        measurable_id.prodMk measurable_const
      rw [Measure.map_map (measurable_projLO 0) h0]
      congr 1; funext l; refine Prod.ext rfl (funext fun i => i.elim0)
  | k + 1, hk => by
      let q : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
      have := histLaw_isProb μ (embedRed1 σstar) τ k (Nat.le_of_succ_le hk)
      have := (embedRed1 σstar).isMarkov q
      have := σstar.isMarkov q
      have := τ.isMarkov q
      have ih := histLaw_map_lo_eq_redOrderLaw μ σstar τ k (Nat.le_of_succ_le hk)
      simp only [histLaw, redOrderLaw]
      rw [Measure.map_bind (Kernel.aemeasurable _) (measurable_projLO (k + 1)).aemeasurable]
      have hstep : ∀ lh : ℝ × Hist k,
          (stepKernel (embedRed1 σstar) τ q lh).map projLO =
          redOrderStepKernel σstar q (projLO lh) := by
        intro lh
        classical
        have hmeas_g : Measurable (fun x : (ℝ × Hist k) × (Order × ℝ) =>
            (x.1.1, snocHist x.1.2 x.2)) :=
          (measurable_fst.comp measurable_fst).prodMk
            ((measurable_snocHist k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        have hmeas_r : Measurable (fun x : (ℝ × OrderSeq k) × Order =>
            (x.1.1, snocOrder x.1.2 x.2)) :=
          (measurable_fst.comp measurable_fst).prodMk
            ((measurable_snocOrder k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        ext A hA
        dsimp only [stepKernel, redOrderStepKernel]
        rw [Kernel.map_apply _ hmeas_g, Measure.map_map (measurable_projLO (k + 1)) hmeas_g,
          Measure.map_apply ((measurable_projLO (k + 1)).comp hmeas_g) hA,
          Kernel.prod_apply, Kernel.id_apply,
          Measure.prod_apply (((measurable_projLO (k + 1)).comp hmeas_g) hA), lintegral_dirac,
          Kernel.map_apply _ hmeas_r, Measure.map_apply hmeas_r hA,
          Kernel.prod_apply, Kernel.id_apply,
          Measure.prod_apply (hmeas_r hA), lintegral_dirac,
          Kernel.comap_apply, Kernel.prod_apply, Kernel.comap_apply]
        have hpre : MeasurableSet (Prod.mk lh ⁻¹'
            ((projLO ∘ fun x : (ℝ × Hist k) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹' A)) :=
          measurable_prodMk_left (((measurable_projLO (k + 1)).comp hmeas_g) hA)
        rw [Measure.prod_apply hpre]
        have hk_eq : (embedRed1 σstar).kernel q lh.swap = (σstar.kernel q) (projLO lh).swap := rfl
        have h_inner : ∀ u : Order,
            (τ.kernel q) lh.2
              (Prod.mk u ⁻¹' (Prod.mk lh ⁻¹'
                ((projLO ∘ fun x : (ℝ × Hist k) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹' A))) =
            if (lh.1, snocOrder (projLO lh).2 u) ∈ A then 1 else 0 := by
          intro u
          have hm_u : MeasurableSet (Prod.mk u ⁻¹' (Prod.mk lh ⁻¹'
              ((projLO ∘ fun x : (ℝ × Hist k) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹' A))) :=
            measurable_prodMk_left hpre
          have hset_eq : Prod.mk u ⁻¹' (Prod.mk lh ⁻¹'
              ((projLO ∘ fun x : (ℝ × Hist k) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹' A)) =
              if (lh.1, snocOrder (projLO lh).2 u) ∈ A then Set.univ else ∅ := by
            ext p
            have hlo : projLO (lh.1, snocHist lh.2 (u, p)) = (lh.1, snocOrder (projLO lh).2 u) := by
              refine Prod.ext rfl (funext fun i => ?_)
              induction i using Fin.lastCases with
              | last =>
                  have h1 : snocHist lh.2 (u, p) (Fin.last k) = (u, p) := @Fin.snoc_last k (fun _ => Order × ℝ) (u, p) lh.2
                  have h2 : snocOrder (projLO lh).2 u (Fin.last k) = u := @Fin.snoc_last k (fun _ => Order) u (projLO lh).2
                  change (snocHist lh.2 (u, p) (Fin.last k)).1 = snocOrder (projLO lh).2 u (Fin.last k)
                  rw [h1, h2]
              | cast j =>
                  have h1 : snocHist lh.2 (u, p) j.castSucc = lh.2 j := @Fin.snoc_castSucc k (fun _ => Order × ℝ) (u, p) lh.2 j
                  have h2 : snocOrder (projLO lh).2 u j.castSucc = (lh.2 j).1 := @Fin.snoc_castSucc k (fun _ => Order) u (projLO lh).2 j
                  change (snocHist lh.2 (u, p) j.castSucc).1 = snocOrder (projLO lh).2 u j.castSucc
                  rw [h1, h2]
            by_cases hmem : (lh.1, snocOrder (projLO lh).2 u) ∈ A
            · simp only [Set.mem_preimage, Function.comp_apply, hlo, hmem, ↓reduceIte, Set.mem_univ]
            · simp only [Set.mem_preimage, Function.comp_apply, hlo, hmem, ↓reduceIte, Set.mem_empty_iff_false]
          rw [hset_eq]
          by_cases hmem : (lh.1, snocOrder (projLO lh).2 u) ∈ A
          · simp [hmem, measure_univ]
          · simp [hmem]
        simp only [Prod.fst_swap]
        rw [lintegral_congr h_inner]
        have hLHS_eq : ∫⁻ u, (if (lh.1, snocOrder (projLO lh).2 u) ∈ A then (1 : ENNReal) else 0)
            ∂((embedRed1 σstar).kernel q lh.swap) =
            ((σstar.kernel q) (projLO lh).swap) (Prod.mk (projLO lh) ⁻¹'
              ((fun x : (ℝ × OrderSeq k) × Order => (x.1.1, snocOrder x.1.2 x.2)) ⁻¹' A)) := by
          rw [hk_eq]
          have hm_r : MeasurableSet (Prod.mk (projLO lh) ⁻¹'
              ((fun x : (ℝ × OrderSeq k) × Order => (x.1.1, snocOrder x.1.2 x.2)) ⁻¹' A)) :=
            measurable_prodMk_left (hmeas_r hA)
          have hfn : (fun u : Order => if (lh.1, snocOrder (projLO lh).2 u) ∈ A then (1 : ENNReal) else 0) =
              Set.indicator (Prod.mk (projLO lh) ⁻¹'
                ((fun x : (ℝ × OrderSeq k) × Order => (x.1.1, snocOrder x.1.2 x.2)) ⁻¹' A)) (fun _ => 1) := by
            ext u
            by_cases hmem : (lh.1, snocOrder (projLO lh).2 u) ∈ A
            · dsimp only [projLO] at hmem
              simp only [Set.indicator, Set.mem_preimage, projLO, hmem, ↓reduceIte]
            · dsimp only [projLO] at hmem
              simp only [Set.indicator, Set.mem_preimage, projLO, hmem, ↓reduceIte]
          rw [hfn, lintegral_indicator hm_r, lintegral_one, Measure.restrict_apply_univ]
        exact hLHS_eq
      calc (histLaw μ (embedRed1 σstar) τ k (Nat.le_of_succ_le hk)).bind
              (fun lh => (stepKernel (embedRed1 σstar) τ q lh).map projLO)
          = (histLaw μ (embedRed1 σstar) τ k (Nat.le_of_succ_le hk)).bind
              (fun lh => redOrderStepKernel σstar q (projLO lh)) := by
            congr 1; funext lh; exact hstep lh
        _ = ((histLaw μ (embedRed1 σstar) τ k (Nat.le_of_succ_le hk)).map projLO).bind
              (redOrderStepKernel σstar q) := by
            rw [Measure.bind_map (measurable_projLO k).aemeasurable (Kernel.aemeasurable _)]
        _ = (redOrderLaw μ σstar k (Nat.le_of_succ_le hk)).bind
              (redOrderStepKernel σstar q) := by rw [ih]

/-- **`hmarg_eq`:** For any reduced strategy `σstar` and any two Player 2 strategies `τ₁, τ₂`,
the induced joint laws of `(L, orders)` are equal. -/
theorem hmarg_eq {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σstar : ReducedStrat1 n) (τ₁ τ₂ : Strat2 n) :
    (gameLaw μ (embedRed1 σstar) τ₁).map projLO =
    (gameLaw μ (embedRed1 σstar) τ₂).map projLO := by
  unfold gameLaw
  rw [histLaw_map_lo_eq_redOrderLaw μ σstar τ₁ n le_rfl,
    histLaw_map_lo_eq_redOrderLaw μ σstar τ₂ n le_rfl]


/-! ## 9. Claim (a) on the game (`step123_totalGain_eq_pureM_ae`): `X = pureM pbar L` a.s.

Proves Steps 2 and 3 of `PROOF.md` for the game, joining with `step1_g2_le_pureJ` (Step 1)
to yield `totalGain =ᵐ[gameLaw μ σ τ] fun lh => pureM (avgPure τ) lh.1`.
-/

/-- Player 1's open-loop deviation `σ^{ω, B}`: when `L ∈ B`, ignore history and play `ω`;
when `L ∉ B`, follow `σ`. -/
noncomputable def openLoopStrat1 {n : ℕ} (σ : Strat1 n) (ω : OrderSeq n)
    {B : Set ℝ} (hB : MeasurableSet B) : Strat1 n where
  kernel q :=
    let S : Set (Hist q.val × ℝ) := {hl | hl.2 ∈ B}
    have hS : MeasurableSet S := measurable_snd hB
    letI : DecidablePred (· ∈ S) := Classical.decPred _
    Kernel.piecewise hS (Kernel.deterministic (fun _ => ω q) measurable_const) (σ.kernel q)
  isMarkov q := by
    have := σ.isMarkov q
    infer_instance

/-- On `{lh | lh.1 ∉ B}`, `histLaw μ (openLoopStrat1 σ ω B) τ k` equals `histLaw μ σ τ k`. -/
lemma histLaw_openLoop_restrict_compl {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σ : Strat1 n) (τ : Strat2 n) (ω : OrderSeq n) {B : Set ℝ} (hB : MeasurableSet B) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (histLaw μ (openLoopStrat1 σ ω hB) τ k hk).restrict {lh | lh.1 ∉ B} =
      (histLaw μ σ τ k hk).restrict {lh | lh.1 ∉ B}
  | 0, _ => by
      simp only [histLaw]
  | k + 1, hk => by
      let q : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
      haveI := histLaw_isProb μ (openLoopStrat1 σ ω hB) τ k (Nat.le_of_succ_le hk)
      haveI := histLaw_isProb μ σ τ k (Nat.le_of_succ_le hk)
      haveI := (openLoopStrat1 σ ω hB).isMarkov q
      haveI := σ.isMarkov q
      haveI := τ.isMarkov q
      have ih := histLaw_openLoop_restrict_compl μ σ τ ω hB k (Nat.le_of_succ_le hk)
      ext A hA
      rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
      simp only [histLaw]
      have hS : MeasurableSet (A ∩ {lh : ℝ × Hist (k + 1) | lh.1 ∉ B}) := hA.inter (measurable_fst hB.compl)
      rw [Measure.bind_apply hS (Kernel.aemeasurable _),
        Measure.bind_apply hS (Kernel.aemeasurable _)]
      have hker : ∀ lh : ℝ × Hist k,
          (stepKernel (openLoopStrat1 σ ω hB) τ q lh) (A ∩ {lh' | lh'.1 ∉ B}) =
          Set.indicator {lh' : ℝ × Hist k | lh'.1 ∉ B}
            (fun lh' => (stepKernel σ τ q lh') (A ∩ {lh'' | lh''.1 ∉ B})) lh := by
        intro lh
        have hmeas_g : Measurable (fun x : (ℝ × Hist k) × (Order × ℝ) =>
            (x.1.1, snocHist x.1.2 x.2)) :=
          (measurable_fst.comp measurable_fst).prodMk
            ((measurable_snocHist k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        have hAB : MeasurableSet (A ∩ {lh' : ℝ × Hist (k + 1) | lh'.1 ∉ B}) :=
          hA.inter (measurable_fst hB.compl)
        by_cases hmem : lh.1 ∈ B
        · rw [Set.indicator_of_notMem (by simp [hmem])]
          dsimp only [stepKernel]
          rw [Kernel.map_apply _ hmeas_g, Measure.map_apply hmeas_g hAB,
            Kernel.prod_apply, Kernel.id_apply, Measure.prod_apply (hmeas_g hAB), lintegral_dirac]
          have hemp : Prod.mk lh ⁻¹' ((fun x : (ℝ × Hist k) × (Order × ℝ) =>
              (x.1.1, snocHist x.1.2 x.2)) ⁻¹' (A ∩ {lh' | lh'.1 ∉ B})) = ∅ := by
            ext ⟨u, p⟩; simp [hmem]
          rw [hemp, measure_empty]
        · rw [Set.indicator_of_mem (show lh ∈ {lh' | lh'.1 ∉ B} from hmem)]
          dsimp only [stepKernel]
          rw [Kernel.map_apply _ hmeas_g, Measure.map_apply hmeas_g hAB,
            Kernel.prod_apply, Kernel.id_apply, Measure.prod_apply (hmeas_g hAB), lintegral_dirac,
            Kernel.map_apply _ hmeas_g, Measure.map_apply hmeas_g hAB,
            Kernel.prod_apply, Kernel.id_apply, Measure.prod_apply (hmeas_g hAB), lintegral_dirac,
            Kernel.comap_apply, Kernel.comap_apply]
          have hkeq : (openLoopStrat1 σ ω hB).kernel q lh.swap = σ.kernel q lh.swap := by
            dsimp only [openLoopStrat1]
            letI : DecidablePred (· ∈ ({hl : Hist q.val × ℝ | hl.2 ∈ B})) := Classical.decPred _
            rw [Kernel.piecewise_apply, ite_eq_right (by simpa using hmem)]
          congr 1; ext s hs
          rw [Kernel.prod_apply, Measure.prod_apply hs, Kernel.prod_apply, Measure.prod_apply hs, hkeq]
      have hker_σ : ∀ lh : ℝ × Hist k,
          (stepKernel σ τ q lh) (A ∩ {lh' | lh'.1 ∉ B}) =
          Set.indicator {lh' : ℝ × Hist k | lh'.1 ∉ B}
            (fun lh' => (stepKernel σ τ q lh') (A ∩ {lh'' | lh''.1 ∉ B})) lh := by
        intro lh
        by_cases hmem : lh.1 ∈ B
        · rw [Set.indicator_of_notMem (by simp [hmem])]
          have hmeas_g : Measurable (fun x : (ℝ × Hist k) × (Order × ℝ) =>
              (x.1.1, snocHist x.1.2 x.2)) :=
            (measurable_fst.comp measurable_fst).prodMk
              ((measurable_snocHist k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
          have hAB : MeasurableSet (A ∩ {lh' : ℝ × Hist (k + 1) | lh'.1 ∉ B}) :=
            hA.inter (measurable_fst hB.compl)
          dsimp only [stepKernel]
          rw [Kernel.map_apply _ hmeas_g, Measure.map_apply hmeas_g hAB,
            Kernel.prod_apply, Kernel.id_apply, Measure.prod_apply (hmeas_g hAB), lintegral_dirac]
          have hemp : Prod.mk lh ⁻¹' ((fun x : (ℝ × Hist k) × (Order × ℝ) =>
              (x.1.1, snocHist x.1.2 x.2)) ⁻¹' (A ∩ {lh' | lh'.1 ∉ B})) = ∅ := by
            ext ⟨u, p⟩; simp [hmem]
          rw [hemp, measure_empty]
        · rw [Set.indicator_of_mem (show lh ∈ {lh' | lh'.1 ∉ B} from hmem)]
      rw [lintegral_congr hker,
        show ({lh' : ℝ × Hist k | lh'.1 ∉ B} : Set (ℝ × Hist k)) = Prod.fst ⁻¹' Bᶜ from rfl,
        lintegral_indicator (measurable_fst hB.compl)]
      conv_rhs => rw [lintegral_congr hker_σ,
        show ({lh' : ℝ × Hist k | lh'.1 ∉ B} : Set (ℝ × Hist k)) = Prod.fst ⁻¹' Bᶜ from rfl,
        lintegral_indicator (measurable_fst hB.compl)]
      exact congrArg (fun ν : Measure (ℝ × Hist k) => ∫⁻ a, ((stepKernel σ τ q) a) (A ∩ {lh | lh.1 ∉ B}) ∂ν) ih

set_option maxHeartbeats 800000 in
private lemma bind_dirac_eq_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) {f : α → β} (hf : Measurable f) :
    ν.bind (fun a => Measure.dirac (f a)) = ν.map f := by
  have hdm : AEMeasurable (fun a => Measure.dirac (f a)) ν :=
    (Measure.measurable_dirac.comp hf).aemeasurable
  ext s hs
  rw [Measure.bind_apply hs hdm, Measure.map_apply hf hs]
  simp_rw [Measure.dirac_apply' _ hs]
  change ∫⁻ a, (f ⁻¹' s).indicator (fun _ => (1 : ENNReal)) a ∂ν = ν (f ⁻¹' s)
  rw [lintegral_indicator (hf hs), lintegral_one, Measure.restrict_apply_univ]

/-- Helper: `padOrder` agrees with `ω` on coordinates `< q`. -/
lemma fixedPriceLaw_map_coord_eq_pad {n : ℕ} (τ : Strat2 n) (ω : OrderSeq n) (q : Fin n) :
    (fixedPriceLaw τ ω).map (fun ps => ps q) =
    (fixedPriceLaw τ (padOrder (prefixOrder q ω))).map (fun ps => ps q) := by
  have hpref : ∀ (k : ℕ) (hk : k ≤ n), k ≤ q.val + 1 →
      fixedPricePrefixLaw τ ω k hk = fixedPricePrefixLaw τ (padOrder (prefixOrder q ω)) k hk := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
        intro hk hkq
        have ih' := ih (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hkq)
        have hord : (fun i : Fin k => ω ⟨i.val, lt_trans i.isLt (Nat.lt_of_succ_le hk)⟩) =
            (fun i : Fin k => padOrder (prefixOrder q ω) ⟨i.val, lt_trans i.isLt (Nat.lt_of_succ_le hk)⟩) := by
          funext i
          have hilt : i.val < q.val := lt_of_lt_of_le i.isLt (Nat.le_of_succ_le_succ hkq)
          simp [padOrder, prefixOrder, hilt]
        have h_prod : ∀ ps : Fin k → ℝ,
            (fun i : Fin k => (ω ⟨i.val, lt_trans i.isLt (Nat.lt_of_succ_le hk)⟩, ps i)) =
            (fun i : Fin k => (padOrder (prefixOrder q ω) ⟨i.val, lt_trans i.isLt (Nat.lt_of_succ_le hk)⟩, ps i)) := by
          intro ps; funext i; exact congrArg (fun u => (u, ps i)) (congrFun hord i)
        haveI := τ.isMarkov ⟨k, Nat.lt_of_succ_le hk⟩
        have hstep_eq : fixedStepKernel τ ω ⟨k, Nat.lt_of_succ_le hk⟩ =
            fixedStepKernel τ (padOrder (prefixOrder q ω)) ⟨k, Nat.lt_of_succ_le hk⟩ := by
          ext ps s hs
          dsimp only [fixedStepKernel]
          rw [Kernel.map_apply _ (measurable_snocPrice k), Kernel.map_apply _ (measurable_snocPrice k),
            Measure.map_apply (measurable_snocPrice k) hs, Measure.map_apply (measurable_snocPrice k) hs,
            Kernel.prod_apply, Kernel.prod_apply, Kernel.id_apply,
            Kernel.comap_apply, Kernel.comap_apply, h_prod ps]
        simp only [fixedPricePrefixLaw, ih', hstep_eq]
  have hmarg : ∀ (ω' : OrderSeq n) (k : ℕ) (hk : k ≤ n) (hqk : q.val < k),
      (fixedPricePrefixLaw τ ω' k hk).map (fun ps => ps ⟨q.val, hqk⟩) =
      (fixedPricePrefixLaw τ ω' (q.val + 1) (Nat.succ_le_of_lt q.isLt)).map
        (fun ps => ps ⟨q.val, Nat.lt_succ_self q.val⟩) := by
    intro ω' k
    induction k with
    | zero => intro _ hqk; exact absurd hqk (Nat.not_lt_zero _)
    | succ k ih =>
        intro hk hqk
        by_cases heq : q.val = k
        · subst heq; rfl
        have hqk' : q.val < k := lt_of_le_of_ne (Nat.lt_succ_iff.1 hqk) heq
        haveI := τ.isMarkov ⟨k, Nat.lt_of_succ_le hk⟩
        haveI : IsProbabilityMeasure (fixedPricePrefixLaw τ ω' k (Nat.le_of_succ_le hk)) := by
          have := prefixPriceLaw_isProb τ k (Nat.le_of_succ_le hk)
            (fun i => ω' ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩)
          rwa [prefixPriceLaw_eq_fixed τ ω' k (Nat.le_of_succ_le hk)] at this
        simp only [fixedPricePrefixLaw]
        rw [Measure.map_bind (Kernel.aemeasurable _) (measurable_pi_apply (⟨q.val, hqk⟩ : Fin (k + 1))).aemeasurable]
        have hstep : ∀ ps : Fin k → ℝ,
            (fixedStepKernel τ ω' ⟨k, Nat.lt_of_succ_le hk⟩ ps).map (fun ps' => ps' ⟨q.val, hqk⟩) =
            Measure.dirac (ps ⟨q.val, hqk'⟩) := by
          intro ps
          dsimp only [fixedStepKernel]
          rw [Kernel.map_apply _ (measurable_snocPrice k),
            Measure.map_map (measurable_pi_apply ⟨q.val, hqk⟩) (measurable_snocPrice k)]
          have hcomp : (fun ps' : Fin (k + 1) → ℝ => ps' ⟨q.val, hqk⟩) ∘
              (fun x : (Fin k → ℝ) × ℝ => snocPrice x.1 x.2) = fun x => x.1 ⟨q.val, hqk'⟩ := by
            funext ⟨p, y⟩; exact @Fin.snoc_castSucc k (fun _ => ℝ) y p ⟨q.val, hqk'⟩
          rw [hcomp]
          have hm : Measurable (fun x : (Fin k → ℝ) × ℝ => x.1 ⟨q.val, hqk'⟩) :=
            (measurable_pi_apply (⟨q.val, hqk'⟩ : Fin k)).comp measurable_fst
          ext s hs
          rw [Measure.map_apply hm hs, Kernel.prod_apply, Kernel.id_apply,
            Measure.prod_apply (hm hs), lintegral_dirac, Measure.dirac_apply' _ hs]
          by_cases hmem : ps ⟨q.val, hqk'⟩ ∈ s <;> simp [hmem, Set.preimage, measure_univ]
        calc (fixedPricePrefixLaw τ ω' k (Nat.le_of_succ_le hk)).bind
                (fun ps => (fixedStepKernel τ ω' ⟨k, Nat.lt_of_succ_le hk⟩ ps).map (fun ps' => ps' ⟨q.val, hqk⟩))
            = (fixedPricePrefixLaw τ ω' k (Nat.le_of_succ_le hk)).bind
                (fun ps => Measure.dirac (ps ⟨q.val, hqk'⟩)) := by
              congr 1; funext ps; exact hstep ps
          _ = (fixedPricePrefixLaw τ ω' k (Nat.le_of_succ_le hk)).map (fun ps => ps ⟨q.val, hqk'⟩) :=
              bind_dirac_eq_map _ (measurable_pi_apply (⟨q.val, hqk'⟩ : Fin k))
          _ = _ := ih (Nat.le_of_succ_le hk) hqk'
  unfold fixedPriceLaw
  rw [hmarg ω n le_rfl q.isLt, hmarg (padOrder (prefixOrder q ω)) n le_rfl q.isLt,
    hpref (q.val + 1) (Nat.succ_le_of_lt q.isLt) le_rfl]

/-- Under `FixedOrderInt τ`, `avgPure τ q (prefixOrder q ω) = ∫ ps, ps q ∂(fixedPriceLaw τ ω)`. -/
lemma avgPure_eq_integral_fixedPriceLaw {n : ℕ} (τ : Strat2 n) (ω : OrderSeq n) (q : Fin n) :
    avgPure τ q (prefixOrder q ω) = ∫ ps, ps q ∂(fixedPriceLaw τ ω) := by
  unfold avgPure
  calc ∫ ps, ps q ∂(fixedPriceLaw τ (padOrder (prefixOrder q ω)))
      = ∫ x, x ∂((fixedPriceLaw τ (padOrder (prefixOrder q ω))).map (fun ps => ps q)) :=
        (integral_map (φ := fun ps : Fin n → ℝ => ps q) (f := fun x : ℝ => x)
          (measurable_pi_apply q).aemeasurable measurable_id.aestronglyMeasurable).symm
    _ = ∫ x, x ∂((fixedPriceLaw τ ω).map (fun ps => ps q)) := by
        rw [fixedPriceLaw_map_coord_eq_pad τ ω q]
    _ = ∫ ps, ps q ∂(fixedPriceLaw τ ω) :=
        integral_map (φ := fun ps : Fin n → ℝ => ps q) (f := fun x : ℝ => x)
          (measurable_pi_apply q).aemeasurable measurable_id.aestronglyMeasurable

/-- On `{lh | lh.1 ∈ B}`, `histLaw μ (openLoopStrat1 σ ω B) τ k` equals the pushforward of
`(μ.restrict B).prod (fixedPricePrefixLaw τ ω k)`. -/
lemma histLaw_openLoop_restrict_mem {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σ : Strat1 n) (τ : Strat2 n) (ω : OrderSeq n) {B : Set ℝ} (hB : MeasurableSet B) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (histLaw μ (openLoopStrat1 σ ω hB) τ k hk).restrict {lh | lh.1 ∈ B} =
      ((μ.restrict B).prod (fixedPricePrefixLaw τ ω k hk)).map
        (fun lp => (lp.1, zipHist (fun i => ω ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) lp.2))
  | 0, _ => by
      simp only [histLaw, fixedPricePrefixLaw]
      have h0 : Measurable (fun l : ℝ => (l, (Fin.elim0 : Hist 0))) :=
        measurable_id.prodMk measurable_const
      have hzip0 : Measurable (fun lp : ℝ × (Fin 0 → ℝ) =>
          (lp.1, zipHist (fun i : Fin 0 => ω ⟨i.val, lt_of_lt_of_le i.isLt (Nat.zero_le n)⟩) lp.2)) :=
        measurable_fst.prodMk ((measurable_zipHist _).comp measurable_snd)
      ext A hA
      have hAB0 : MeasurableSet (A ∩ {lh : ℝ × Hist 0 | lh.1 ∈ B}) := hA.inter (measurable_fst hB)
      rw [Measure.restrict_apply hA, Measure.map_apply h0 hAB0,
        Measure.map_apply hzip0 hA, Measure.prod_apply (hzip0 hA)]
      have hlin : ∫⁻ l, Measure.dirac (Fin.elim0 : Fin 0 → ℝ)
            (Prod.mk l ⁻¹' ((fun lp : ℝ × (Fin 0 → ℝ) =>
              (lp.1, zipHist (fun i : Fin 0 => ω ⟨i.val, lt_of_lt_of_le i.isLt (Nat.zero_le n)⟩) lp.2)) ⁻¹' A))
            ∂(μ.restrict B) =
          ∫⁻ l in B, Set.indicator ((fun l : ℝ => (l, (Fin.elim0 : Hist 0))) ⁻¹' (A ∩ {lh | lh.1 ∈ B}))
            (fun _ => (1 : ENNReal)) l ∂μ := by
        refine setLIntegral_congr_fun hB fun l hl => ?_
        have h_eq : (l, zipHist (fun i : Fin 0 => ω ⟨i.val, lt_of_lt_of_le i.isLt (Nat.zero_le n)⟩) Fin.elim0) =
            (l, Fin.elim0) := Prod.ext rfl (funext fun i => i.elim0)
        by_cases hA0 : (l, (Fin.elim0 : Hist 0)) ∈ A
        · simp [Set.mem_preimage, h_eq, hA0, hl]
        · simp [Set.mem_preimage, h_eq, hA0, hl]
      have hAB0_pre : MeasurableSet ((fun l : ℝ => (l, (Fin.elim0 : Hist 0))) ⁻¹' (A ∩ {lh : ℝ × Hist 0 | lh.1 ∈ B})) :=
        h0 hAB0
      rw [hlin, lintegral_indicator hAB0_pre, Measure.restrict_restrict hAB0_pre]
      have hinter : (fun l : ℝ => (l, (Fin.elim0 : Hist 0))) ⁻¹' (A ∩ {lh | lh.1 ∈ B}) ∩ B =
          (fun l : ℝ => (l, (Fin.elim0 : Hist 0))) ⁻¹' (A ∩ {lh | lh.1 ∈ B}) := by
        ext l; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]; tauto
      rw [hinter, lintegral_one, Measure.restrict_apply_univ]
  | k + 1, hk => by
      let q : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
      haveI := histLaw_isProb μ (openLoopStrat1 σ ω hB) τ k (Nat.le_of_succ_le hk)
      haveI := (openLoopStrat1 σ ω hB).isMarkov q
      haveI := τ.isMarkov q
      have ih := histLaw_openLoop_restrict_mem μ σ τ ω hB k (Nat.le_of_succ_le hk)
      haveI : IsProbabilityMeasure (fixedPricePrefixLaw τ ω k (Nat.le_of_succ_le hk)) := by
        have := prefixPriceLaw_isProb τ k (Nat.le_of_succ_le hk)
          (fun i => ω ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩)
        rwa [prefixPriceLaw_eq_fixed τ ω k (Nat.le_of_succ_le hk)] at this
      have hzip_k : Measurable (fun lp : ℝ × (Fin k → ℝ) =>
          (lp.1, zipHist (fun i => ω ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩) lp.2)) :=
        measurable_fst.prodMk ((measurable_zipHist _).comp measurable_snd)
      have hzip_k1 : Measurable (fun lp : ℝ × (Fin (k + 1) → ℝ) =>
          (lp.1, zipHist (fun i => ω ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) lp.2)) :=
        measurable_fst.prodMk ((measurable_zipHist _).comp measurable_snd)
      ext A hA
      rw [Measure.restrict_apply hA, Measure.map_apply hzip_k1 hA]
      simp only [histLaw, fixedPricePrefixLaw]
      have hAB : MeasurableSet (A ∩ {lh : ℝ × Hist (k + 1) | lh.1 ∈ B}) := hA.inter (measurable_fst hB)
      rw [Measure.bind_apply hAB (Kernel.aemeasurable _)]
      have hstep : ∀ lh : ℝ × Hist k,
          (stepKernel (openLoopStrat1 σ ω hB) τ q lh) (A ∩ {lh' | lh'.1 ∈ B}) =
          Set.indicator {lh' : ℝ × Hist k | lh'.1 ∈ B}
            (fun lh' => (stepKernel (openLoopStrat1 σ ω hB) τ q lh') A) lh := by
        intro lh
        have hmeas_g : Measurable (fun x : (ℝ × Hist k) × (Order × ℝ) =>
            (x.1.1, snocHist x.1.2 x.2)) :=
          (measurable_fst.comp measurable_fst).prodMk
            ((measurable_snocHist k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        have hAB' : MeasurableSet (A ∩ {lh' : ℝ × Hist (k + 1) | lh'.1 ∈ B}) := hA.inter (measurable_fst hB)
        by_cases hmem : lh.1 ∈ B
        · rw [Set.indicator_of_mem (show lh ∈ {lh' | lh'.1 ∈ B} from hmem)]
          dsimp only [stepKernel]
          rw [Kernel.map_apply _ hmeas_g, Measure.map_apply hmeas_g hAB',
            Kernel.prod_apply, Kernel.id_apply, Measure.prod_apply (hmeas_g hAB'),
            lintegral_dirac]
          rw [Measure.map_apply hmeas_g hA, Measure.prod_apply (hmeas_g hA), lintegral_dirac]
          congr 1; ext ⟨u, p⟩; simp [hmem]
        · rw [Set.indicator_of_notMem (by simp [hmem])]
          dsimp only [stepKernel]
          rw [Kernel.map_apply _ hmeas_g, Measure.map_apply hmeas_g hAB',
            Kernel.prod_apply, Kernel.id_apply, Measure.prod_apply (hmeas_g hAB'),
            lintegral_dirac]
          have hemp : Prod.mk lh ⁻¹' ((fun x : (ℝ × Hist k) × (Order × ℝ) =>
              (x.1.1, snocHist x.1.2 x.2)) ⁻¹' (A ∩ {lh' | lh'.1 ∈ B})) = ∅ := by
            ext ⟨u, p⟩; simp [hmem]
          rw [hemp, measure_empty]
      haveI : SigmaFinite (fixedPricePrefixLaw τ ω k (Nat.le_of_succ_le hk)) := inferInstance
      haveI : IsMarkovKernel (fixedStepKernel τ ω ⟨k, Nat.lt_of_succ_le hk⟩) := by
        unfold fixedStepKernel
        exact Kernel.IsMarkovKernel.map _ (measurable_snocPrice k)
      haveI : IsProbabilityMeasure
          ((fixedPricePrefixLaw τ ω k (Nat.le_of_succ_le hk)).bind
            (fixedStepKernel τ ω ⟨k, Nat.lt_of_succ_le hk⟩)) :=
        ⟨by simp [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _), measure_univ]⟩
      have hkm : Measurable (fun lh : ℝ × Hist k => (stepKernel (openLoopStrat1 σ ω hB) τ q lh) A) :=
        Kernel.measurable_coe (stepKernel (openLoopStrat1 σ ω hB) τ q) hA
      rw [lintegral_congr hstep,
        show ({lh' : ℝ × Hist k | lh'.1 ∈ B} : Set (ℝ × Hist k)) = Prod.fst ⁻¹' B from rfl,
        lintegral_indicator (measurable_fst hB),
        show (Prod.fst ⁻¹' B : Set (ℝ × Hist k)) = {lh | lh.1 ∈ B} from rfl, ih,
        lintegral_map hkm hzip_k,
        Measure.prod_apply (hzip_k1 hA),
        lintegral_prod (fun lp => (stepKernel (openLoopStrat1 σ ω hB) τ q
          (lp.1, zipHist (fun i => ω ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩) lp.2)) A)
          (hkm.comp hzip_k).aemeasurable]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem hB] with l hl
      rw [Measure.bind_apply (measurable_prodMk_left (hzip_k1 hA)) (Kernel.aemeasurable _)]
      refine lintegral_congr fun ps => ?_
      have hmeas_g : Measurable (fun x : (ℝ × Hist k) × (Order × ℝ) =>
          (x.1.1, snocHist x.1.2 x.2)) :=
        (measurable_fst.comp measurable_fst).prodMk
          ((measurable_snocHist k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have hpre : MeasurableSet (Prod.mk (l, zipHist (fun i => ω ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩) ps) ⁻¹'
          ((fun x : (ℝ × Hist k) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹' A)) :=
        measurable_prodMk_left (hmeas_g hA)
      -- On `l ∈ B`, `openLoopStrat1` plays `dirac (ω q)`!
      dsimp only [stepKernel, fixedStepKernel]
      rw [Kernel.map_apply _ hmeas_g, Measure.map_apply hmeas_g hA,
        Kernel.prod_apply, Kernel.id_apply, Measure.prod_apply (hmeas_g hA), lintegral_dirac,
        Kernel.comap_apply, Kernel.prod_apply, Measure.prod_apply hpre,
        Kernel.map_apply _ (measurable_snocPrice k),
        Measure.map_apply (measurable_snocPrice k) (measurable_prodMk_left (hzip_k1 hA)),
        Kernel.prod_apply, Kernel.id_apply,
        Measure.prod_apply ((measurable_snocPrice k) (measurable_prodMk_left (hzip_k1 hA))),
        lintegral_dirac, Kernel.comap_apply]
      have hdet : (openLoopStrat1 σ ω hB).kernel q
          (zipHist (fun i => ω ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩) ps, l) =
          Measure.dirac (ω q) := by
        dsimp only [openLoopStrat1]
        letI : DecidablePred (· ∈ ({hl : Hist q.val × ℝ | hl.2 ∈ B})) := Classical.decPred _
        rw [Kernel.piecewise_apply, ite_eq_left (by simpa using hl), Kernel.deterministic_apply]
      dsimp only [Prod.swap]
      change ∫⁻ u, _ ∂((openLoopStrat1 σ ω hB).kernel q
        (zipHist (fun i => ω ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩) ps, l)) = _
      rw [hdet, lintegral_dirac, Kernel.comap_apply]
      congr 1; ext p
      have hsn : snocHist (zipHist (fun i => ω ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩) ps) (ω q, p) =
          zipHist (fun i => ω ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) (snocPrice ps p) := by
        funext i
        induction i using Fin.lastCases with
        | last =>
            have h1 := @Fin.snoc_last k (fun _ => Order × ℝ) (ω q, p)
              (zipHist (fun i => ω ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩) ps)
            have h2 := @Fin.snoc_last k (fun _ => ℝ) p ps
            simp only [snocHist, zipHist, snocPrice, h1, h2, q, Fin.val_last]
        | cast j =>
            have h1 := @Fin.snoc_castSucc k (fun _ => Order × ℝ) (ω q, p)
              (zipHist (fun i => ω ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩) ps) j
            have h2 := @Fin.snoc_castSucc k (fun _ => ℝ) p ps j
            simp only [snocHist, zipHist, snocPrice, h1, h2, Fin.val_castSucc]
      simp only [Set.mem_preimage, hsn]

/-- **Step 2 (`step2_setIntegral_le`):** For every `ω : OrderSeq n` and measurable `B ⊆ ℝ`,
`∫ l in B, (l * orderSum ω - pureA (avgPure τ) ω) ∂μ ≤ ∫ lh in {lh | lh.1 ∈ B}, totalGain lh ∂P`. -/
lemma step2_setIntegral_le {n : ℕ} (μ : Measure ℝ) (H : ℝ → ℝ)
    (hA1 : AssumptionA1 μ) (_hA2 : AssumptionA2 H)
    (σ : Strat1 n) (τ : Strat2 n) (hNE : IsNashEquilibrium μ H σ τ)
    (ω : OrderSeq n) {B : Set ℝ} (hB : MeasurableSet B) :
    ∫ l in B, (l * orderSum ω - pureA (avgPure τ) ω) ∂μ ≤
      ∫ lh in {lh : ℝ × Hist n | lh.1 ∈ B}, totalGain lh ∂(gameLaw μ σ τ) := by
  haveI : IsProbabilityMeasure μ := hA1.isProb
  let P := gameLaw μ σ τ
  let σ' := openLoopStrat1 σ ω hB
  let P' := gameLaw μ σ' τ
  haveI : IsProbabilityMeasure P := histLaw_isProb μ σ τ n le_rfl
  haveI : IsProbabilityMeasure P' := histLaw_isProb μ σ' τ n le_rfl
  have hgain_P := integrable_totalGain μ hA1 σ τ hNE.fixedInt
  have hgain_P' := integrable_totalGain μ hA1 σ' τ hNE.fixedInt
  have hopt : g1 μ σ' τ ≤ g1 μ σ τ := hNE.p1_opt σ'
  unfold g1 at hopt
  have hsplit_P : ∫ lh, totalGain lh ∂P =
      ∫ lh in {lh | lh.1 ∈ B}, totalGain lh ∂P + ∫ lh in {lh | lh.1 ∉ B}, totalGain lh ∂P := by
    rw [← integral_add_compl (measurable_fst hB) hgain_P]; rfl
  have hsplit_P' : ∫ lh, totalGain lh ∂P' =
      ∫ lh in {lh | lh.1 ∈ B}, totalGain lh ∂P' + ∫ lh in {lh | lh.1 ∉ B}, totalGain lh ∂P' := by
    rw [← integral_add_compl (measurable_fst hB) hgain_P']; rfl
  have hcompl_eq : ∫ lh in {lh | lh.1 ∉ B}, totalGain lh ∂P' =
      ∫ lh in {lh | lh.1 ∉ B}, totalGain lh ∂P := by
    rw [show P'.restrict {lh | lh.1 ∉ B} = P.restrict {lh | lh.1 ∉ B} from
      histLaw_openLoop_restrict_compl μ σ τ ω hB n le_rfl]
  have hmem_eq : ∫ lh in {lh | lh.1 ∈ B}, totalGain lh ∂P' =
      ∫ l in B, (l * orderSum ω - pureA (avgPure τ) ω) ∂μ := by
    haveI : IsProbabilityMeasure (fixedPriceLaw τ ω) := by
      have := prefixPriceLaw_isProb τ n le_rfl ω
      rwa [prefixPriceLaw_eq_fixed τ ω n le_rfl] at this
    have hzip_m : Measurable (fun lp : ℝ × (Fin n → ℝ) => (lp.1, zipHist ω lp.2)) :=
      measurable_fst.prodMk ((measurable_zipHist ω).comp measurable_snd)
    have htg_m : Measurable (totalGain (n := n)) := by
      have hs : Measurable (fun lh : ℝ × Hist n => ∑ r : Fin n, orderSign (lh.2 r).1 * (lh.1 - (lh.2 r).2)) :=
        Finset.measurable_sum Finset.univ fun r _ =>
          ((measurable_of_finite orderSign).comp (measurable_fst.comp ((measurable_pi_apply r).comp measurable_snd))).mul
            (measurable_fst.sub (measurable_snd.comp ((measurable_pi_apply r).comp measurable_snd)))
      exact measurable_const.mul hs
    have hmem_law := histLaw_openLoop_restrict_mem μ σ τ ω hB n le_rfl
    have hP'_B : P'.restrict {lh | lh.1 ∈ B} =
        ((μ.restrict B).prod (fixedPriceLaw τ ω)).map (fun lp => (lp.1, zipHist ω lp.2)) := hmem_law
    change ∫ lh, totalGain lh ∂(P'.restrict {lh | lh.1 ∈ B}) = _
    rw [hP'_B, integral_map hzip_m.aemeasurable htg_m.aestronglyMeasurable]
    have h_int_prod : Integrable (fun lp : ℝ × (Fin n → ℝ) => totalGain (lp.1, zipHist ω lp.2))
        ((μ.restrict B).prod (fixedPriceLaw τ ω)) := by
      refine (integrable_map_measure htg_m.aestronglyMeasurable hzip_m.aemeasurable).1 ?_
      rw [← hP'_B]; exact hgain_P'.restrict
    rw [MeasureTheory.integral_prod _ h_int_prod]
    refine integral_congr_ae (ae_of_all _ fun l => ?_)
    have h_int_l : ∀ q : Fin n, Integrable (fun ps : Fin n → ℝ => orderSign (ω q) * (l - ps q))
        (fixedPriceLaw τ ω) := fun q =>
      ((integrable_const l).sub (hNE.fixedInt ω q)).const_mul (orderSign (ω q))
    have hsum_int : ∀ s : Finset (Fin n),
        ∫ ps, ∑ q ∈ s, orderSign (ω q) * (l - ps q) ∂(fixedPriceLaw τ ω) =
        ∑ q ∈ s, orderSign (ω q) * (l - avgPure τ q (prefixOrder q ω)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert q rest hq ih =>
          have hfn : (fun ps : Fin n → ℝ => ∑ r ∈ insert q rest, orderSign (ω r) * (l - ps r)) =
              fun ps => orderSign (ω q) * (l - ps q) + ∑ r ∈ rest, orderSign (ω r) * (l - ps r) := by
            ext ps; exact Finset.sum_insert hq
          have hrest_int : Integrable (fun ps : Fin n → ℝ => ∑ r ∈ rest, orderSign (ω r) * (l - ps r))
              (fixedPriceLaw τ ω) := by
            clear ih hfn hq
            induction rest using Finset.induction_on with
            | empty => simp
            | @insert a b ha ihb =>
              have : (fun ps : Fin n → ℝ => ∑ r ∈ insert a b, orderSign (ω r) * (l - ps r)) =
                  fun ps => orderSign (ω a) * (l - ps a) + ∑ r ∈ b, orderSign (ω r) * (l - ps r) := by
                ext ps; exact Finset.sum_insert ha
              rw [this]; exact (h_int_l a).add ihb
          rw [hfn, integral_add (h_int_l q) hrest_int, ih, Finset.sum_insert hq]
          congr 1
          rw [integral_const_mul, integral_sub (integrable_const l) (hNE.fixedInt ω q),
            integral_const, avgPure_eq_integral_fixedPriceLaw τ ω q]
          simp
    change ∫ ps, (Real.sqrt n)⁻¹ * ∑ q : Fin n, orderSign (ω q) * (l - ps q) ∂(fixedPriceLaw τ ω) = _
    rw [integral_const_mul, hsum_int Finset.univ, totalGain_pure_eq]
  linarith

/-- **Claim (a) (`step123_totalGain_eq_pureM_ae`):** In any admissible Nash equilibrium `(σ, τ)`,
`totalGain =ᵐ[gameLaw μ σ τ] fun lh => pureM (avgPure τ) lh.1`. -/
theorem step123_totalGain_eq_pureM_ae {n : ℕ} (_hn : 0 < n) (μ : Measure ℝ) (H : ℝ → ℝ)
    (hA1 : AssumptionA1 μ) (hA2 : AssumptionA2 H)
    (σ : Strat1 n) (τ : Strat2 n) (hNE : IsNashEquilibrium μ H σ τ) :
    totalGain =ᵐ[gameLaw μ σ τ] fun lh => pureM (avgPure τ) lh.1 := by
  haveI : IsProbabilityMeasure μ := hA1.isProb
  let P := gameLaw μ σ τ
  haveI : IsProbabilityMeasure P := histLaw_isProb μ σ τ n le_rfl
  let pbar := avgPure τ
  have hfst_P : P.map Prod.fst = μ := histLaw_map_fst μ σ τ n le_rfl
  have hmap_M : ∀ (f : ℝ → ℝ), Continuous f → ∫ l, f l ∂(P.map Prod.fst) = ∫ lh, f lh.1 ∂P :=
    fun f hf => integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable
  let mL : MeasurableSpace (ℝ × Hist n) := MeasurableSpace.comap (Prod.fst : ℝ × Hist n → ℝ) inferInstance
  have hmL_le : mL ≤ Prod.instMeasurableSpace := measurable_fst.comap_le
  haveI : SigmaFinite (P.trim hmL_le) := by
    haveI : IsFiniteMeasure (P.trim hmL_le) :=
      ⟨by rw [trim_measurableSet_eq hmL_le MeasurableSet.univ]; exact measure_lt_top P Set.univ⟩
    infer_instance
  let X := totalGain (n := n)
  let Y := P[X | mL]
  have hX_int : Integrable X P := integrable_totalGain μ hA1 σ τ hNE.fixedInt
  have hY_int : Integrable Y P := integrable_condExp
  have hHX_int : Integrable (fun lh => H (X lh)) P :=
    integrable_H_totalGain μ H hA1 hA2 σ τ hNE.fixedInt
  obtain ⟨ε, K, hε, hderiv⟩ := hA2.deriv_bounds
  have hK : 0 ≤ K := le_of_lt (lt_trans hε (lt_trans (hderiv 0).1 (hderiv 0).2))
  have hdiff : Differentiable ℝ H := hA2.contDiff.differentiable (by norm_num)
  have hbound : ∀ x : ℝ, |deriv H x| ≤ K :=
    fun x => abs_le.2 ⟨by linarith [(hderiv x).1], le_of_lt (hderiv x).2⟩
  have hLip : LipschitzWith ⟨K, hK⟩ H :=
    lipschitzWith_of_nnNorm_deriv_le hdiff fun x => (Real.norm_eq_abs _).trans_le (hbound x)
  -- Step 2: `pureM pbar lh.1 ≤ Y lh` `P`-a.s.
  have hω_le_Y : ∀ ω : OrderSeq n, (fun lh : ℝ × Hist n => lh.1 * orderSum ω - pureA pbar ω) ≤ᵐ[P] Y := by
    intro ω
    have hfm_int : Integrable (fun lh : ℝ × Hist n => lh.1 * orderSum ω - pureA pbar ω) P := by
      have hL : Integrable (fun lh : ℝ × Hist n => lh.1) P := by
        refine Integrable.of_bound measurable_fst.aestronglyMeasurable 1 ?_
        filter_upwards [fst_mem_Icc_ae μ hA1 σ τ] with lh hlh
        rw [Real.norm_eq_abs, abs_of_nonneg hlh.1]; exact hlh.2
      exact (hL.mul_const (orderSum ω)).sub (integrable_const _)
    have hfm_sm : StronglyMeasurable[mL] (fun lh : ℝ × Hist n => lh.1 * orderSum ω - pureA pbar ω) :=
      (((measurable_id.mul measurable_const).sub measurable_const).stronglyMeasurable).comp_measurable
        (Measurable.of_comap_le le_rfl)
    have hset_le : ∀ (s : Set (ℝ × Hist n)), MeasurableSet[mL] s →
        ∫ lh in s, (lh.1 * orderSum ω - pureA pbar ω) ∂P ≤ ∫ lh in s, Y lh ∂P := by
      intro s hs
      obtain ⟨B, hB, rfl⟩ := hs
      rw [setIntegral_condExp hmL_le hX_int ⟨B, hB, rfl⟩]
      have hlhs : ∫ lh in Prod.fst ⁻¹' B, (lh.1 * orderSum ω - pureA pbar ω) ∂P =
          ∫ l in B, (l * orderSum ω - pureA pbar ω) ∂μ := by
        rw [← hfst_P, setIntegral_map hB (f := fun l : ℝ => l * orderSum ω - pureA pbar ω)
          ((measurable_id.mul measurable_const).sub measurable_const).aestronglyMeasurable
          measurable_fst.aemeasurable]
      rw [hlhs]
      exact step2_setIntegral_le μ H hA1 hA2 σ τ hNE ω hB
    by_contra hnot
    let bad : Set (ℝ × Hist n) := {lh | Y lh < lh.1 * orderSum ω - pureA pbar ω}
    have hbad_mL : MeasurableSet[mL] bad :=
      measurableSet_lt stronglyMeasurable_condExp.measurable hfm_sm.measurable
    have hbad_pos : 0 < P bad := by
      by_contra h0; push Not at h0
      have h0' : P {a | ¬(fun lh => lh.1 * orderSum ω - pureA pbar ω) a ≤ Y a} ≤ 0 := by
        simpa only [not_le, bad] using h0
      exact hnot (ae_iff.2 (le_antisymm h0' zero_le))
    have hlt_int : ∫ lh in bad, Y lh ∂P < ∫ lh in bad, (lh.1 * orderSum ω - pureA pbar ω) ∂P := by
      have hpos_int : 0 < ∫ lh in bad, ((lh.1 * orderSum ω - pureA pbar ω) - Y lh) ∂P := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae]
        · have hsupp : Function.support (fun lh => (lh.1 * orderSum ω - pureA pbar ω) - Y lh) ∩ bad = bad := by
            ext lh; simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, bad, Set.mem_ofPred_eq]
            exact ⟨fun h => h.2, fun h => ⟨by linarith, h⟩⟩
          rw [hsupp]; exact hbad_pos
        · exact (ae_restrict_mem (hmL_le _ hbad_mL)).mono fun lh hlh =>
            sub_nonneg.mpr (le_of_lt (show Y lh < lh.1 * orderSum ω - pureA pbar ω from hlh))
        · exact (hfm_int.sub hY_int).restrict
      rw [integral_sub hfm_int.restrict hY_int.restrict] at hpos_int
      linarith
    exact not_le_of_gt hlt_int (hset_le bad hbad_mL)
  have hM_le_Y : (fun lh : ℝ × Hist n => pureM pbar lh.1) ≤ᵐ[P] Y := by
    filter_upwards [(Filter.eventually_all.2 hω_le_Y)] with lh hlh
    exact Finset.sup'_le _ _ fun ω _ => hlh ω
  -- Integrability of `H (pureM pbar lh.1)` and `H (Y lh)`
  have hHM_int : Integrable (fun lh : ℝ × Hist n => H (pureM pbar lh.1)) P := by
    obtain ⟨C, hC0, hC⟩ := abs_pureM_le pbar
    refine Integrable.of_bound
      ((hdiff.continuous.comp (continuous_pureM pbar)).comp continuous_fst).aestronglyMeasurable
      (|H 0| + K * (2 * C)) ?_
    filter_upwards [fst_mem_Icc_ae μ hA1 σ τ] with lh hlh
    have hd := hLip.dist_le_mul (pureM pbar lh.1) 0
    simp only [Real.dist_eq, sub_zero] at hd
    change |H (pureM pbar lh.1) - H 0| ≤ K * |pureM pbar lh.1| at hd
    have hml := hC lh.1; rw [abs_of_nonneg hlh.1] at hml
    have hml' : |pureM pbar lh.1| ≤ 2 * C := by nlinarith [hlh.2, hml, hC0]
    have hKml : K * |pureM pbar lh.1| ≤ K * (2 * C) := mul_le_mul_of_nonneg_left hml' hK
    have htri := abs_sub_abs_le_abs_sub (H (pureM pbar lh.1)) (H 0)
    change |H (pureM pbar lh.1)| ≤ _; linarith
  have hHY_int : Integrable (fun lh => H (Y lh)) P := by
    refine ((integrable_const |H 0|).add (hY_int.norm.const_mul K)).mono'
      (hdiff.continuous.comp_aestronglyMeasurable hY_int.aestronglyMeasurable) (ae_of_all _ fun lh => ?_)
    have hd := hLip.dist_le_mul (Y lh) 0
    simp only [Real.dist_eq, sub_zero] at hd
    change |H (Y lh) - H 0| ≤ K * |Y lh| at hd
    have htri := abs_sub_abs_le_abs_sub (H (Y lh)) (H 0)
    change |H (Y lh)| ≤ |H 0| + K * |Y lh|; linarith
  -- Supporting-line inequality gives `∫ H(Y) dP ≤ ∫ H(X) dP` (Jensen)!
  have hJensen : ∫ lh, H (Y lh) ∂P ≤ ∫ lh, H (X lh) ∂P := by
    have hDY_sm : StronglyMeasurable[mL] (fun lh => deriv H (Y lh)) :=
      (measurable_deriv H).stronglyMeasurable.comp_measurable stronglyMeasurable_condExp.measurable
    have hDY_bdd : ∀ᵐ lh ∂P, ‖deriv H (Y lh)‖ ≤ K :=
      ae_of_all _ fun lh => (Real.norm_eq_abs _).trans_le (hbound (Y lh))
    have hprodX_int : Integrable (fun lh => deriv H (Y lh) * X lh) P :=
      (hX_int.norm.const_mul K).mono'
        ((hDY_sm.mono hmL_le).aestronglyMeasurable.mul hX_int.aestronglyMeasurable)
        (by filter_upwards [hDY_bdd] with lh hω; rw [norm_mul]; exact mul_le_mul_of_nonneg_right hω (norm_nonneg _))
    have hprodY_int : Integrable (fun lh => deriv H (Y lh) * Y lh) P :=
      (hY_int.norm.const_mul K).mono'
        ((hDY_sm.mono hmL_le).aestronglyMeasurable.mul hY_int.aestronglyMeasurable)
        (by filter_upwards [hDY_bdd] with lh hω; rw [norm_mul]; exact mul_le_mul_of_nonneg_right hω (norm_nonneg _))
    have hcross0 : ∫ lh, deriv H (Y lh) * (X lh - Y lh) ∂P = 0 := by
      have hpull := condExp_mul_of_stronglyMeasurable_left hDY_sm hprodX_int hX_int
      calc ∫ lh, deriv H (Y lh) * (X lh - Y lh) ∂P
          = ∫ lh, deriv H (Y lh) * X lh ∂P - ∫ lh, deriv H (Y lh) * Y lh ∂P := by
            simp_rw [mul_sub]; exact integral_sub hprodX_int hprodY_int
        _ = ∫ lh, P[fun lh => deriv H (Y lh) * X lh | mL] lh ∂P - ∫ lh, deriv H (Y lh) * Y lh ∂P := by
            rw [integral_condExp hmL_le]
        _ = 0 := by
            have hpull' : P[fun lh => deriv H (Y lh) * X lh | mL] =ᵐ[P] fun lh => deriv H (Y lh) * Y lh := hpull
            rw [integral_congr_ae hpull', sub_self]
    have hCsub : Integrable (fun lh => deriv H (Y lh) * (X lh - Y lh)) P :=
      (hprodX_int.sub hprodY_int).congr (ae_of_all _ fun lh => by dsimp; ring)
    calc ∫ lh, H (Y lh) ∂P
        = ∫ lh, (H (Y lh) + deriv H (Y lh) * (X lh - Y lh)) ∂P := by
          rw [integral_add hHY_int hCsub, hcross0, add_zero]
      _ ≤ ∫ lh, H (X lh) ∂P := by
          refine integral_mono (hHY_int.add hCsub) hHX_int fun lh => ?_
          by_cases hxy : X lh = Y lh
          · simp [hxy]
          · have hlt := strictConvexOn_tangent_lt2 hdiff hA2.strictConvex hxy
            linarith
  -- Step 1 gives `∫ H(X) dP ≤ ∫ H(pureM pbar L) dP`, so all inequalities are equalities!
  have h1 : ∫ lh, H (X lh) ∂P ≤ ∫ lh, H (pureM pbar lh.1) ∂P := by
    have hs1 := step1_g2_le_pureJ μ H hA1 hA2 σ τ hNE pbar
    unfold g2 pureJ at hs1
    refine le_trans hs1 (le_of_eq ?_)
    rw [← hfst_P]
    exact hmap_M (fun l => H (pureM pbar l)) (hdiff.continuous.comp (continuous_pureM pbar))
  have hM_le_HY : ∫ lh, H (pureM pbar lh.1) ∂P ≤ ∫ lh, H (Y lh) ∂P :=
    integral_mono_ae hHM_int hHY_int (by filter_upwards [hM_le_Y] with lh h; exact hA2.strictMono.monotone h)
  have heq_XY : ∫ lh, H (X lh) ∂P = ∫ lh, H (Y lh) ∂P := le_antisymm (le_trans h1 hM_le_HY) hJensen
  have heq_MY : ∫ lh, H (pureM pbar lh.1) ∂P = ∫ lh, H (Y lh) ∂P := le_antisymm hM_le_HY (le_trans hJensen h1)
  -- Step 3: conclude `X =ᵐ[P] Y` and `Y =ᵐ[P] pureM pbar L`!
  have hXY : X =ᵐ[P] Y := by
    have hDY_sm : StronglyMeasurable[mL] (fun lh => deriv H (Y lh)) :=
      (measurable_deriv H).stronglyMeasurable.comp_measurable stronglyMeasurable_condExp.measurable
    have hDY_bdd : ∀ᵐ lh ∂P, ‖deriv H (Y lh)‖ ≤ K :=
      ae_of_all _ fun lh => (Real.norm_eq_abs _).trans_le (hbound (Y lh))
    have hprodX_int : Integrable (fun lh => deriv H (Y lh) * X lh) P :=
      (hX_int.norm.const_mul K).mono'
        ((hDY_sm.mono hmL_le).aestronglyMeasurable.mul hX_int.aestronglyMeasurable)
        (by filter_upwards [hDY_bdd] with lh hω; rw [norm_mul]; exact mul_le_mul_of_nonneg_right hω (norm_nonneg _))
    have hprodY_int : Integrable (fun lh => deriv H (Y lh) * Y lh) P :=
      (hY_int.norm.const_mul K).mono'
        ((hDY_sm.mono hmL_le).aestronglyMeasurable.mul hY_int.aestronglyMeasurable)
        (by filter_upwards [hDY_bdd] with lh hω; rw [norm_mul]; exact mul_le_mul_of_nonneg_right hω (norm_nonneg _))
    have hcross0 : ∫ lh, deriv H (Y lh) * (X lh - Y lh) ∂P = 0 := by
      have hpull : P[fun lh => deriv H (Y lh) * X lh | mL] =ᵐ[P] fun lh => deriv H (Y lh) * Y lh :=
        condExp_mul_of_stronglyMeasurable_left hDY_sm hprodX_int hX_int
      calc ∫ lh, deriv H (Y lh) * (X lh - Y lh) ∂P
          = ∫ lh, deriv H (Y lh) * X lh ∂P - ∫ lh, deriv H (Y lh) * Y lh ∂P := by
            simp_rw [mul_sub]; exact integral_sub hprodX_int hprodY_int
        _ = ∫ lh, P[fun lh => deriv H (Y lh) * X lh | mL] lh ∂P - ∫ lh, deriv H (Y lh) * Y lh ∂P := by
            rw [integral_condExp hmL_le]
        _ = 0 := by
            have hpull' : P[fun lh => deriv H (Y lh) * X lh | mL] =ᵐ[P] fun lh => deriv H (Y lh) * Y lh := hpull
            rw [integral_congr_ae hpull', sub_self]
    let D : ℝ × Hist n → ℝ := fun lh => H (X lh) - H (Y lh) - deriv H (Y lh) * (X lh - Y lh)
    have hD_nn : ∀ lh, 0 ≤ D lh := fun lh => by
      dsimp [D]
      by_cases hxy : X lh = Y lh; · simp [hxy]
      · linarith [strictConvexOn_tangent_lt2 hdiff hA2.strictConvex hxy]
    have hHsub : Integrable (fun lh => H (X lh) - H (Y lh)) P := hHX_int.sub hHY_int
    have hCsub : Integrable (fun lh => deriv H (Y lh) * (X lh - Y lh)) P :=
      (hprodX_int.sub hprodY_int).congr (ae_of_all _ fun lh => by dsimp; ring)
    have hD_int : Integrable D P := hHsub.sub hCsub
    have hD_zero : ∫ lh, D lh ∂P = 0 := by
      change ∫ lh, (H (X lh) - H (Y lh)) - deriv H (Y lh) * (X lh - Y lh) ∂P = 0
      rw [integral_sub hHsub hCsub, integral_sub hHX_int hHY_int, heq_XY, sub_self, hcross0, sub_self]
    filter_upwards [(integral_eq_zero_iff_of_nonneg hD_nn hD_int).1 hD_zero] with lh hlh
    by_contra hne
    have hpos : 0 < D lh := by
      dsimp [D]; linarith [strictConvexOn_tangent_lt2 hdiff hA2.strictConvex hne]
    exact ne_of_gt hpos hlh
  have hYM : Y =ᵐ[P] fun lh => pureM pbar lh.1 := by
    have hnn : 0 ≤ᵐ[P] fun lh => H (Y lh) - H (pureM pbar lh.1) := by
      filter_upwards [hM_le_Y] with lh h; exact sub_nonneg.2 (hA2.strictMono.monotone h)
    have hzero : ∫ lh, (H (Y lh) - H (pureM pbar lh.1)) ∂P = 0 := by
      rw [integral_sub hHY_int hHM_int, heq_MY, sub_self]
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn (hHY_int.sub hHM_int)).1 hzero] with lh hlh
    exact hA2.strictMono.injective (by linarith [show H (Y lh) - H (pureM pbar lh.1) = 0 from hlh])
  exact hXY.trans hYM
where
  /-- Tangent-line inequality (same proof as `Step23.strictConvexOn_tangent_lt'`). -/
  strictConvexOn_tangent_lt2 {H : ℝ → ℝ}
      (hdiff : Differentiable ℝ H) (hconv : StrictConvexOn ℝ univ H)
      {x y : ℝ} (hne : y ≠ x) :
      H x + deriv H x * (y - x) < H y := by
    have hmono_d : StrictMono (deriv H) := by
      intro a b hab
      let c := (a + b) / 2
      have hac : a < c := by dsimp [c]; linarith
      have hcb : c < b := by dsimp [c]; linarith
      have h1 : deriv H a ≤ (H c - H a) / (c - a) := by
        have hsec_mono : MonotoneOn (fun t => (H t - H a) / (t - a)) (Ioi a) := by
          intro u hu v hv huv
          rcases eq_or_lt_of_le huv with rfl | hlt; · exact le_rfl
          have hau : 0 < u - a := sub_pos.2 hu; have hav : 0 < v - a := sub_pos.2 hv
          let t := (v - u) / (v - a); let s := (u - a) / (v - a)
          have ht : 0 ≤ t := le_of_lt (div_pos (sub_pos.2 hlt) hav)
          have hs : 0 ≤ s := le_of_lt (div_pos hau hav)
          have hts : t + s = 1 := by dsimp [t, s]; field_simp; ring
          have hcomb : t • a + s • v = u := by simp only [smul_eq_mul, t, s]; field_simp; ring
          have hc := hconv.convexOn.2 (mem_univ a) (mem_univ v) ht hs hts
          rw [hcomb] at hc; simp only [smul_eq_mul, t, s] at hc
          rw [div_le_div_iff₀ hau hav]
          have := mul_le_mul_of_nonneg_left hc (le_of_lt hav); field_simp at this; linarith
        refine le_of_tendsto (x := nhdsWithin (0 : ℝ) (Ioi 0)) (f := fun t => (H (a + t) - H a) / t) ?_ ?_
        · simpa only [smul_eq_mul, div_eq_inv_mul] using
            ((hasDerivAt_iff_tendsto_slope_zero.1 (hdiff a).hasDerivAt).mono_left
              (nhdsWithin_mono 0 (fun t (ht : t ∈ Ioi (0 : ℝ)) => ne_of_gt ht)))
        · refine Filter.eventually_of_mem (Ioo_mem_nhdsGT (sub_pos.2 hac)) fun t ht => ?_
          have hle := hsec_mono (by linarith [ht.1] : a < a + t) hac (by linarith [ht.2] : a + t ≤ c)
          change (H (a + t) - H a) / (a + t - a) ≤ (H c - H a) / (c - a) at hle
          rwa [add_sub_cancel_left] at hle
      have h2 : (H c - H a) / (c - a) < (H b - H c) / (b - c) := by
        let t := (b - c) / (b - a); let s := (c - a) / (b - a)
        have ht : 0 < t := div_pos (sub_pos.2 hcb) (sub_pos.2 hab)
        have hs : 0 < s := div_pos (sub_pos.2 hac) (sub_pos.2 hab)
        have hts : t + s = 1 := by dsimp [t, s]; field_simp; ring
        have hcomb : t • a + s • b = c := by simp only [smul_eq_mul, t, s]; field_simp; ring
        have hc := hconv.2 (mem_univ a) (mem_univ b) hab.ne ht hs hts
        rw [hcomb] at hc; simp only [smul_eq_mul, t, s] at hc
        rw [div_lt_div_iff₀ (sub_pos.2 hac) (sub_pos.2 hcb)]
        have := mul_lt_mul_of_pos_left hc (sub_pos.2 hab); field_simp at this; nlinarith
      have h3 : (H b - H c) / (b - c) ≤ deriv H b := by
        have hsec_mono : MonotoneOn (fun t => (H b - H t) / (b - t)) (Iio b) := by
          intro u hu v hv huv
          rcases eq_or_lt_of_le huv with rfl | hlt; · exact le_rfl
          have hbu : 0 < b - u := sub_pos.2 hu; have hbv : 0 < b - v := sub_pos.2 hv
          let t := (b - v) / (b - u); let s := (v - u) / (b - u)
          have ht : 0 ≤ t := le_of_lt (div_pos hbv hbu)
          have hs : 0 ≤ s := le_of_lt (div_pos (sub_pos.2 hlt) hbu)
          have hts : t + s = 1 := by dsimp [t, s]; field_simp; ring
          have hcomb : t • u + s • b = v := by simp only [smul_eq_mul, t, s]; field_simp; ring
          have hc := hconv.convexOn.2 (mem_univ u) (mem_univ b) ht hs hts
          rw [hcomb] at hc; simp only [smul_eq_mul, t, s] at hc
          rw [div_le_div_iff₀ hbu hbv]
          have := mul_le_mul_of_nonneg_left hc (le_of_lt hbu); field_simp at this; linarith
        refine ge_of_tendsto (x := nhdsWithin (0 : ℝ) (Iio 0)) (f := fun t => (H (b + t) - H b) / t) ?_ ?_
        · simpa only [smul_eq_mul, div_eq_inv_mul] using
            ((hasDerivAt_iff_tendsto_slope_zero.1 (hdiff b).hasDerivAt).mono_left
              (nhdsWithin_mono 0 (fun t (ht : t ∈ Iio (0 : ℝ)) => ne_of_lt ht)))
        · refine Filter.eventually_of_mem (Ioo_mem_nhdsLT (sub_neg.2 hcb)) fun t ht => ?_
          have hle := hsec_mono hcb (by linarith [ht.2] : b + t < b) (by linarith [ht.1] : c ≤ b + t)
          change (H b - H c) / (b - c) ≤ (H b - H (b + t)) / (b - (b + t)) at hle
          have hrew : (H b - H (b + t)) / (b - (b + t)) = (H (b + t) - H b) / t := by
            have : b - (b + t) = -t := by ring
            rw [this]; ring
          rwa [hrew] at hle
      linarith
    rcases lt_or_gt_of_ne (Ne.symm hne) with hxy | hyx
    · obtain ⟨c, hc, hMVT⟩ := exists_deriv_eq_slope H hxy
        hdiff.continuous.continuousOn hdiff.differentiableOn
      have hd : deriv H x < deriv H c := hmono_d hc.1
      rw [hMVT] at hd; linarith [(lt_div_iff₀ (sub_pos.2 hxy)).1 hd]
    · obtain ⟨c, hc, hMVT⟩ := exists_deriv_eq_slope H hyx
        hdiff.continuous.continuousOn hdiff.differentiableOn
      have hd : deriv H c < deriv H x := hmono_d hc.2
      rw [hMVT] at hd; linarith [(div_lt_iff₀ (sub_pos.2 hyx)).1 hd]


/-! ## 9. Step 5 on the game (`step5_order_pos_prob`): every order sequence has positive probability

Standalone proof of claim **(b)** from `Glue.lean` (no `sorry`, no axioms):
for every `n ≥ 1`, every `(μ, H)` satisfying A1 and corrected A2, every admissible Nash
equilibrium `(σ, τ)` of `G_n(μ)`, and every order sequence `ω : OrderSeq n`,
`0 < orderLaw μ σ τ {ω}`.

Method: induction on `k ≤ n` showing every order prefix `v : OrderSeq k` has strictly positive
probability. If `v` has positive probability and `v ++ u` has probability `0`, then Player 2's
deviation `devStrat2 τ q v u M` (quote `±M` in round `q` whenever past orders equal `v`, then
`1/2` in all rounds `r > q`, and follow `τ` otherwise) is admissible (`FixedOrderInt`) because
its trigger depends only on past orders, leaves the law unchanged off `{orders_{<q} = v}`, and
drives `g2` to `-∞` as `M → ∞` by `H' > ε > 0` (MVT), contradicting `hNE.p2_opt`.
-/

/-- If `ε ≤ H'(x)` on `ℝ`, then for all `M ≥ 0`, `H (x - M) ≤ H x - ε * M` (MVT). -/
lemma H_sub_le_of_deriv_ge' {H : ℝ → ℝ} {ε : ℝ}
    (hdiff : Differentiable ℝ H) (hε : ∀ x : ℝ, ε ≤ deriv H x)
    (x M : ℝ) (hM : 0 ≤ M) :
    H (x - M) ≤ H x - ε * M := by
  by_cases hM0 : M = 0
  · subst hM0; simp
  have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
  have hlt : x - M < x := by linarith
  obtain ⟨c, _, hslope⟩ := exists_deriv_eq_slope H hlt
    hdiff.continuous.continuousOn hdiff.differentiableOn
  have hge := hε c
  rw [hslope] at hge
  have hmul : ε * M ≤ H x - H (x - M) := by
    have : x - (x - M) = M := by ring
    rw [this] at hge
    exact (le_div_iff₀ hMpos).1 hge
  linarith

/-- Truncate a history `h : Hist r` to its order prefix of length `k` (when `k ≤ r`). -/
def histTruncOrders {r k : ℕ} (hkr : k ≤ r) (h : Hist r) : OrderSeq k :=
  fun i => (h ⟨i.val, lt_of_lt_of_le i.isLt hkr⟩).1

lemma measurable_histTruncOrders {r k : ℕ} (hkr : k ≤ r) :
    Measurable (histTruncOrders (r := r) hkr) :=
  measurable_pi_iff.2 fun i =>
    measurable_fst.comp (measurable_pi_apply (⟨i.val, lt_of_lt_of_le i.isLt hkr⟩ : Fin r))

/-- Truncate a history `h : Hist r` to length `k` (when `k ≤ r`). -/
def histTrunc {r k : ℕ} (hkr : k ≤ r) (h : Hist r) : Hist k :=
  fun i => h ⟨i.val, lt_of_lt_of_le i.isLt hkr⟩

open scoped Classical in
/-- Order-triggered deviation `τ^{q, v, u, M}` of Player 2:
- For `r < q`: play `τ.kernel r`.
- For `r = q`: if past orders equal `v`, quote `if u then M else -M`; else play `τ.kernel q`.
- For `r > q`: if the length-`q` order prefix equals `v`, quote `1/2`; else play `τ.kernel r`. -/
noncomputable def devStrat2 {n : ℕ} (τ : Strat2 n) (q : Fin n) (v : OrderSeq q.val)
    (u : Order) (M : ℝ) : Strat2 n where
  kernel r :=
    if hlt : r.val < q.val then τ.kernel r
    else
      let hqr : q.val ≤ r.val := le_of_not_gt hlt
      let S : Set (Hist r.val) := histTruncOrders hqr ⁻¹' {v}
      have hS : MeasurableSet S := measurable_histTruncOrders hqr (measurableSet_singleton v)
      let c : ℝ := if r.val = q.val then (if u then M else -M) else (1 : ℝ) / 2
      Kernel.piecewise hS (Kernel.deterministic (fun _ => c) measurable_const) (τ.kernel r)
  isMarkov r := by
    by_cases hlt : r.val < q.val
    · rw [dif_pos hlt]; exact τ.isMarkov r
    · rw [dif_neg hlt]
      have := τ.isMarkov r
      refine ⟨fun h => ?_⟩
      rw [Kernel.piecewise_apply]
      split_ifs <;> infer_instance

lemma devStrat2_kernel_of_lt {n : ℕ} (τ : Strat2 n) (q : Fin n) (v : OrderSeq q.val)
    (u : Order) (M : ℝ) {r : Fin n} (hlt : r.val < q.val) :
    (devStrat2 τ q v u M).kernel r = τ.kernel r := by
  dsimp only [devStrat2]; exact dif_pos hlt

lemma devStrat2_kernel_of_ge_mem {n : ℕ} (τ : Strat2 n) (q : Fin n) (v : OrderSeq q.val)
    (u : Order) (M : ℝ) {r : Fin n} (hqr : q.val ≤ r.val) {h : Hist r.val}
    (hh : histTruncOrders hqr h = v) :
    (devStrat2 τ q v u M).kernel r h =
      Measure.dirac (if r.val = q.val then (if u then M else -M) else (1 : ℝ) / 2) := by
  classical
  dsimp only [devStrat2]
  rw [dif_neg (not_lt_of_ge hqr), Kernel.piecewise_apply]
  have hmem : h ∈ histTruncOrders hqr ⁻¹' {v} := hh
  rw [if_pos hmem, Kernel.deterministic_apply]

lemma devStrat2_kernel_of_ge_notMem {n : ℕ} (τ : Strat2 n) (q : Fin n) (v : OrderSeq q.val)
    (u : Order) (M : ℝ) {r : Fin n} (hqr : q.val ≤ r.val) {h : Hist r.val}
    (hh : histTruncOrders hqr h ≠ v) :
    (devStrat2 τ q v u M).kernel r h = τ.kernel r h := by
  classical
  dsimp only [devStrat2]
  rw [dif_neg (not_lt_of_ge hqr), Kernel.piecewise_apply]
  have hnotMem : h ∉ histTruncOrders hqr ⁻¹' {v} := hh
  rw [if_neg hnotMem]

lemma fixedStepKernel_congr {n : ℕ} (τ₁ τ₂ : Strat2 n) (ω : OrderSeq n) (r : Fin n)
    (ps : Fin r.val → ℝ)
    (hker : τ₁.kernel r (fun i : Fin r.val => (ω ⟨i.val, lt_trans i.isLt r.isLt⟩, ps i)) =
            τ₂.kernel r (fun i : Fin r.val => (ω ⟨i.val, lt_trans i.isLt r.isLt⟩, ps i))) :
    fixedStepKernel τ₁ ω r ps = fixedStepKernel τ₂ ω r ps := by
  have := τ₁.isMarkov r
  have := τ₂.isMarkov r
  dsimp only [fixedStepKernel]
  rw [Kernel.map_apply _ (measurable_snocPrice r.val),
      Kernel.map_apply _ (measurable_snocPrice r.val)]
  congr 1
  rw [Kernel.prod_apply, Kernel.id_apply, Kernel.prod_apply, Kernel.id_apply,
      Kernel.comap_apply, Kernel.comap_apply, hker]

lemma stepKernel_congr {n : ℕ} (σ : Strat1 n) (τ₁ τ₂ : Strat2 n) (r : Fin n)
    (lh : ℝ × Hist r.val)
    (hker : τ₁.kernel r lh.2 = τ₂.kernel r lh.2) :
    stepKernel σ τ₁ r lh = stepKernel σ τ₂ r lh := by
  have := σ.isMarkov r
  have := τ₁.isMarkov r
  have := τ₂.isMarkov r
  have hsnoc_m : Measurable (fun x : (ℝ × Hist r.val) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snocHist r.val).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  dsimp only [stepKernel]
  rw [Kernel.map_apply _ hsnoc_m, Kernel.map_apply _ hsnoc_m]
  congr 1
  rw [Kernel.prod_apply, Kernel.id_apply, Kernel.prod_apply, Kernel.id_apply,
      Kernel.comap_apply, Kernel.comap_apply,
      Kernel.prod_apply, Kernel.prod_apply,
      Kernel.comap_apply, Kernel.comap_apply]
  simp only [Prod.fst_swap, hker]

/-- Does an order sequence `ω : OrderSeq n` extend `v : OrderSeq q.val`? -/
def extendsPrefix {n : ℕ} (q : Fin n) (v : OrderSeq q.val) (ω : OrderSeq n) : Prop :=
  prefixOrder q ω = v

/-- When `ω` does NOT extend `v`, `devStrat2` has the exact same `fixedPricePrefixLaw` as `τ`. -/
lemma fixedPricePrefixLaw_devStrat2_of_not_extends {n : ℕ} (τ : Strat2 n)
    (q : Fin n) (v : OrderSeq q.val) (u : Order) (M : ℝ) (ω : OrderSeq n)
    (hne : ¬extendsPrefix q v ω) :
    ∀ (k : ℕ) (hk : k ≤ n),
      fixedPricePrefixLaw (devStrat2 τ q v u M) ω k hk = fixedPricePrefixLaw τ ω k hk
  | 0, _ => rfl
  | k + 1, hk => by
      let r : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
      have ih := fixedPricePrefixLaw_devStrat2_of_not_extends τ q v u M ω hne k (Nat.le_of_succ_le hk)
      simp only [fixedPricePrefixLaw, ih]
      congr 1; funext ps
      refine fixedStepKernel_congr (devStrat2 τ q v u M) τ ω r ps ?_
      by_cases hlt : r.val < q.val
      · rw [devStrat2_kernel_of_lt _ _ _ _ _ hlt]
      · exact devStrat2_kernel_of_ge_notMem τ q v u M (le_of_not_gt hlt) (fun h => hne h)

/-- Marginalization helper: projecting `fixedPricePrefixLaw τ' ω k` onto coordinate `r < k`
agrees with projecting `fixedPricePrefixLaw τ' ω (r + 1)` onto its last coordinate `r`. -/
lemma fixedPricePrefixLaw_map_coord {n : ℕ} (τ' : Strat2 n) (ω : OrderSeq n) (r : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n) (hrk : r.val < k),
      (fixedPricePrefixLaw τ' ω k hk).map (fun ps => ps ⟨r.val, hrk⟩) =
      (fixedPricePrefixLaw τ' ω (r.val + 1) (Nat.succ_le_of_lt r.isLt)).map
        (fun ps => ps ⟨r.val, Nat.lt_succ_self r.val⟩)
  | 0, _, hrk => absurd hrk (Nat.not_lt_zero _)
  | k + 1, hk, hrk => by
      by_cases heq : r.val = k
      · subst heq; rfl
      have hrk' : r.val < k := lt_of_le_of_ne (Nat.lt_succ_iff.1 hrk) heq
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      have := τ'.isMarkov ⟨k, Nat.lt_of_succ_le hk⟩
      haveI hprob : IsProbabilityMeasure (fixedPricePrefixLaw τ' ω k hk') := by
        have := prefixPriceLaw_isProb τ' k hk'
          (fun i => ω ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩)
        rwa [prefixPriceLaw_eq_fixed τ' ω k hk'] at this
      have hm_r : Measurable (fun ps : Fin (k + 1) → ℝ => ps ⟨r.val, hrk⟩) :=
        measurable_pi_apply (⟨r.val, hrk⟩ : Fin (k + 1))
      have hm_r' : Measurable (fun ps : Fin k → ℝ => ps ⟨r.val, hrk'⟩) :=
        measurable_pi_apply (⟨r.val, hrk'⟩ : Fin k)
      simp only [fixedPricePrefixLaw]
      rw [Measure.map_bind (Kernel.aemeasurable _) hm_r.aemeasurable]
      have hstep : ∀ ps : Fin k → ℝ,
          (fixedStepKernel τ' ω ⟨k, Nat.lt_of_succ_le hk⟩ ps).map (fun ps' => ps' ⟨r.val, hrk⟩) =
          Measure.dirac (ps ⟨r.val, hrk'⟩) := by
        intro ps
        have hsnoc_m : Measurable (fun x : (Fin k → ℝ) × ℝ => snocPrice x.1 x.2) :=
          measurable_snocPrice k
        dsimp only [fixedStepKernel]
        rw [Kernel.map_apply _ hsnoc_m, Measure.map_map hm_r hsnoc_m]
        have hcomp : (fun ps' : Fin (k + 1) → ℝ => ps' ⟨r.val, hrk⟩) ∘
            (fun x : (Fin k → ℝ) × ℝ => snocPrice x.1 x.2) = fun x => x.1 ⟨r.val, hrk'⟩ := by
          funext ⟨p, y⟩
          exact @Fin.snoc_castSucc k (fun _ => ℝ) y p ⟨r.val, hrk'⟩
        rw [hcomp]
        have hm_fst : Measurable (fun x : (Fin k → ℝ) × ℝ => x.1 ⟨r.val, hrk'⟩) :=
          hm_r'.comp measurable_fst
        ext s hs
        rw [Measure.map_apply hm_fst hs, Kernel.prod_apply, Kernel.id_apply,
          Measure.prod_apply (hm_fst hs), lintegral_dirac, Measure.dirac_apply' _ hs]
        by_cases hmem : ps ⟨r.val, hrk'⟩ ∈ s <;> simp [hmem, Set.preimage, measure_univ]
      calc (fixedPricePrefixLaw τ' ω k hk').bind
              (fun ps => (fixedStepKernel τ' ω ⟨k, Nat.lt_of_succ_le hk⟩ ps).map
                (fun ps' => ps' ⟨r.val, hrk⟩))
          = (fixedPricePrefixLaw τ' ω k hk').map (fun ps => ps ⟨r.val, hrk'⟩) := by
            ext s hs
            rw [Measure.bind_apply hs (by
                  simp_rw [hstep]
                  exact (Measure.measurable_dirac.comp hm_r').aemeasurable),
              Measure.map_apply hm_r' hs]
            simp_rw [hstep, Measure.dirac_apply' _ hs]
            have hfn : (fun a : Fin k → ℝ => Set.indicator s (1 : ℝ → ENNReal) (a ⟨r.val, hrk'⟩)) =
                Set.indicator ((fun a : Fin k → ℝ => a ⟨r.val, hrk'⟩) ⁻¹' s) 1 := by
              ext a; by_cases hm : a ⟨r.val, hrk'⟩ ∈ s <;> simp [hm, Set.mem_preimage]
            rw [hfn, lintegral_indicator_one (hm_r' hs)]
        _ = (fixedPricePrefixLaw τ' ω (r.val + 1) (Nat.succ_le_of_lt r.isLt)).map
              (fun ps => ps ⟨r.val, Nat.lt_succ_self r.val⟩) :=
            fixedPricePrefixLaw_map_coord τ' ω r k hk' hrk'

/-- When `ω` DOES extend `v`, every round `r ≥ q` under `devStrat2` is a Dirac mass at `±M` or `1/2`. -/
lemma fixedPriceLaw_devStrat2_int {n : ℕ} (τ : Strat2 n)
    (q : Fin n) (v : OrderSeq q.val) (u : Order) (M : ℝ) :
    FixedOrderInt τ → FixedOrderInt (devStrat2 τ q v u M) := by
  intro hfix ω r
  by_cases hne : ¬extendsPrefix q v ω
  · unfold fixedPriceLaw
    rw [fixedPricePrefixLaw_devStrat2_of_not_extends τ q v u M ω hne n le_rfl]
    exact hfix ω r
  push_neg at hne
  have hm_rn : Measurable (fun ps : Fin n → ℝ => ps r) := measurable_pi_apply r
  by_cases hlt : r.val < q.val
  · have hpref : ∀ (k : ℕ) (hk : k ≤ n), k ≤ q.val →
        fixedPricePrefixLaw (devStrat2 τ q v u M) ω k hk = fixedPricePrefixLaw τ ω k hk := by
      intro k
      induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
          intro hk hkq
          have ih' := ih (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hkq)
          simp only [fixedPricePrefixLaw, ih']
          congr 1; funext ps
          have hrlt : k < q.val := Nat.lt_of_succ_le hkq
          refine fixedStepKernel_congr (devStrat2 τ q v u M) τ ω ⟨k, Nat.lt_of_succ_le hk⟩ ps ?_
          rw [devStrat2_kernel_of_lt τ q v u M (r := ⟨k, Nat.lt_of_succ_le hk⟩) (Nat.lt_of_succ_le hkq)]
    have hmap_eq : (fixedPriceLaw (devStrat2 τ q v u M) ω).map (fun ps => ps r) =
        (fixedPriceLaw τ ω).map (fun ps => ps r) := by
      unfold fixedPriceLaw
      rw [fixedPricePrefixLaw_map_coord (devStrat2 τ q v u M) ω r n le_rfl r.isLt,
        fixedPricePrefixLaw_map_coord τ ω r n le_rfl r.isLt,
        hpref (r.val + 1) (Nat.succ_le_of_lt r.isLt) (Nat.succ_le_of_lt hlt)]
    have hτ := (integrable_map_measure measurable_id.aestronglyMeasurable hm_rn.aemeasurable).2 (hfix ω r)
    rw [← hmap_eq] at hτ
    exact (integrable_map_measure measurable_id.aestronglyMeasurable hm_rn.aemeasurable).1 hτ
  · let c : ℝ := if r.val = q.val then (if u then M else -M) else (1 : ℝ) / 2
    have hdir : (fixedPriceLaw (devStrat2 τ q v u M) ω).map (fun ps => ps r) = Measure.dirac c := by
      have hm_last : Measurable (fun ps : Fin (r.val + 1) → ℝ => ps ⟨r.val, Nat.lt_succ_self r.val⟩) :=
        measurable_pi_apply (⟨r.val, Nat.lt_succ_self r.val⟩ : Fin (r.val + 1))
      have hconst_r : (fixedPricePrefixLaw (devStrat2 τ q v u M) ω (r.val + 1) (Nat.succ_le_of_lt r.isLt)).map
          (fun ps => ps ⟨r.val, Nat.lt_succ_self r.val⟩) = Measure.dirac c := by
        have := (devStrat2 τ q v u M).isMarkov r
        haveI hprob : IsProbabilityMeasure (fixedPricePrefixLaw (devStrat2 τ q v u M) ω r.val (le_of_lt r.isLt)) := by
          have := prefixPriceLaw_isProb (devStrat2 τ q v u M) r.val (le_of_lt r.isLt)
            (fun i => ω ⟨i.val, lt_of_lt_of_le i.isLt (le_of_lt r.isLt)⟩)
          rwa [prefixPriceLaw_eq_fixed (devStrat2 τ q v u M) ω r.val (le_of_lt r.isLt)] at this
        simp only [fixedPricePrefixLaw]
        rw [Measure.map_bind (Kernel.aemeasurable _) hm_last.aemeasurable]
        have hstep_c : ∀ ps : Fin r.val → ℝ,
            (fixedStepKernel (devStrat2 τ q v u M) ω r ps).map
              (fun ps' => ps' ⟨r.val, Nat.lt_succ_self r.val⟩) = Measure.dirac c := by
          intro ps
          have hsnoc_m : Measurable (fun x : (Fin r.val → ℝ) × ℝ => snocPrice x.1 x.2) :=
            measurable_snocPrice r.val
          dsimp only [fixedStepKernel]
          rw [Kernel.map_apply _ hsnoc_m, Measure.map_map hm_last hsnoc_m]
          have hcomp : (fun ps' : Fin (r.val + 1) → ℝ => ps' ⟨r.val, Nat.lt_succ_self r.val⟩) ∘
              (fun x : (Fin r.val → ℝ) × ℝ => snocPrice x.1 x.2) = Prod.snd := by
            funext ⟨p, y⟩; exact @Fin.snoc_last r.val (fun _ => ℝ) y p
          rw [hcomp]
          have hker_c : (devStrat2 τ q v u M).kernel r
              (fun i : Fin r.val => (ω ⟨i.val, lt_trans i.isLt r.isLt⟩, ps i)) = Measure.dirac c :=
            devStrat2_kernel_of_ge_mem τ q v u M (le_of_not_gt hlt) hne
          ext s hs
          rw [Measure.map_apply measurable_snd hs, Kernel.prod_apply, Kernel.id_apply,
            Measure.prod_apply (measurable_snd hs), lintegral_dirac, Kernel.comap_apply, hker_c]
          rfl
        simp_rw [hstep_c]
        ext s hs
        rw [Measure.bind_apply hs measurable_const.aemeasurable, lintegral_const, measure_univ, mul_one]
      unfold fixedPriceLaw
      rw [fixedPricePrefixLaw_map_coord (devStrat2 τ q v u M) ω r n le_rfl r.isLt, hconst_r]
    exact (integrable_map_measure measurable_id.aestronglyMeasurable hm_rn.aemeasurable).1
      (by rw [hdir]; exact integrable_dirac (by simp))

/-- Marginal order law on `OrderSeq n` under `gameLaw μ σ τ`. -/
noncomputable def orderLaw5 {n : ℕ} (μ : Measure ℝ) (σ : Strat1 n) (τ : Strat2 n) :
    Measure (OrderSeq n) :=
  (gameLaw μ σ τ).map (fun lh => fun q => (lh.2 q).1)

/-- Prefix order law at round `k ≤ n`. -/
noncomputable def prefixOrderLaw {n : ℕ} (μ : Measure ℝ) (σ : Strat1 n) (τ : Strat2 n)
    (k : ℕ) (hk : k ≤ n) : Measure (OrderSeq k) :=
  (histLaw μ σ τ k hk).map (fun lh => fun i => (lh.2 i).1)

/-- Marginalization: truncating `histLaw` from round `m` to round `k ≤ m` gives `histLaw` at `k`. -/
lemma histLaw_map_trunc {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σ : Strat1 n) (τ : Strat2 n) :
    ∀ {k m : ℕ} (hkm : k ≤ m) (hmn : m ≤ n),
      (histLaw μ σ τ m hmn).map (fun lh => (lh.1, histTrunc hkm lh.2)) =
      histLaw μ σ τ k (le_trans hkm hmn)
  | k, 0, hkm, hmn => by
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
      subst hk0
      have hid : (fun lh : ℝ × Hist 0 => (lh.1, histTrunc (le_refl 0) lh.2)) = id := by
        funext ⟨l, h⟩; exact Prod.ext rfl (funext fun i => i.elim0)
      rw [hid, Measure.map_id]
  | k, m + 1, hkm, hmn => by
      by_cases heq : k = m + 1
      · subst heq
        have hid : (fun lh : ℝ × Hist (m + 1) => (lh.1, histTrunc (le_refl (m + 1)) lh.2)) = id := by
          funext ⟨l, h⟩; exact Prod.ext rfl (funext fun _ => rfl)
        rw [hid, Measure.map_id]
      have hkm' : k ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne hkm heq)
      have hm' : m ≤ n := Nat.le_of_succ_le hmn
      haveI : IsProbabilityMeasure (histLaw μ σ τ m hm') := histLaw_isProb μ σ τ m hm'
      have hmeas_tr : Measurable (fun lh : ℝ × Hist (m + 1) => (lh.1, histTrunc (Nat.le_succ m) lh.2)) :=
        measurable_fst.prodMk (measurable_pi_iff.2 fun i : Fin m =>
          (measurable_pi_apply i.castSucc).comp measurable_snd)
      have hmeas_tr' : Measurable (fun lh : ℝ × Hist m => (lh.1, histTrunc hkm' lh.2)) :=
        measurable_fst.prodMk (measurable_pi_iff.2 fun i : Fin k =>
          (measurable_pi_apply (⟨i.val, lt_of_lt_of_le i.isLt hkm'⟩ : Fin m)).comp measurable_snd)
      have hstep : (histLaw μ σ τ (m + 1) hmn).map (fun lh => (lh.1, histTrunc (Nat.le_succ m) lh.2)) =
          histLaw μ σ τ m hm' := by
        simp only [histLaw]
        rw [Measure.map_bind (Kernel.aemeasurable _) hmeas_tr.aemeasurable]
        have hker : ∀ lh : ℝ × Hist m,
            (stepKernel σ τ ⟨m, Nat.lt_of_succ_le hmn⟩ lh).map
              (fun lh' => (lh'.1, histTrunc (Nat.le_succ m) lh'.2)) = Measure.dirac lh := by
          intro lh
          have := σ.isMarkov ⟨m, Nat.lt_of_succ_le hmn⟩
          have := τ.isMarkov ⟨m, Nat.lt_of_succ_le hmn⟩
          dsimp only [stepKernel]
          have hsnoc_m : Measurable (fun x : (ℝ × Hist m) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) :=
            (measurable_fst.comp measurable_fst).prodMk
              ((measurable_snocHist m).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
          rw [Kernel.map_apply _ hsnoc_m, Measure.map_map hmeas_tr hsnoc_m]
          have hcomp : (fun lh' : ℝ × Hist (m + 1) => (lh'.1, histTrunc (Nat.le_succ m) lh'.2)) ∘
              (fun x : (ℝ × Hist m) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) = Prod.fst := by
            funext ⟨⟨l, h⟩, ⟨o, p⟩⟩
            ext1; · rfl
            · funext i; exact @Fin.snoc_castSucc m (fun _ => Order × ℝ) (o, p) h i
          rw [hcomp]
          ext s hs
          rw [Measure.map_apply measurable_fst hs, Kernel.prod_apply, Kernel.id_apply,
            Measure.prod_apply (measurable_fst hs), lintegral_dirac, Measure.dirac_apply' _ hs]
          by_cases hmem : lh ∈ s <;> simp [hmem, Set.preimage, measure_univ]
        simp_rw [hker]
        ext s hs
        rw [Measure.bind_apply hs Measure.measurable_dirac.aemeasurable]
        simp_rw [Measure.dirac_apply' _ hs]
        exact lintegral_indicator_one hs
      have hcomp_tr : (fun lh : ℝ × Hist (m + 1) => (lh.1, histTrunc hkm lh.2)) =
          (fun lh : ℝ × Hist m => (lh.1, histTrunc hkm' lh.2)) ∘
          (fun lh : ℝ × Hist (m + 1) => (lh.1, histTrunc (Nat.le_succ m) lh.2)) := by
        funext ⟨l, h⟩; rfl
      rw [hcomp_tr, ← Measure.map_map hmeas_tr' hmeas_tr, hstep]
      exact histLaw_map_trunc μ σ τ hkm' hm'

/-- `stepKernel` maps `lh` to histories whose prefix orders of length `k ≤ m` agree with `lh`. -/
lemma stepKernel_trunc_eq_ae {n : ℕ} (σ : Strat1 n) (τ : Strat2 n)
    {k m : ℕ} (hkm : k ≤ m) (hmn : m + 1 ≤ n) (lh : ℝ × Hist m) :
    ∀ᵐ lh' ∂(stepKernel σ τ ⟨m, Nat.lt_of_succ_le hmn⟩ lh),
      lh'.1 = lh.1 ∧ histTrunc hkm (histTrunc (Nat.le_succ m) lh'.2) = histTrunc hkm lh.2 := by
  have := σ.isMarkov ⟨m, Nat.lt_of_succ_le hmn⟩
  have := τ.isMarkov ⟨m, Nat.lt_of_succ_le hmn⟩
  dsimp only [stepKernel]
  have hsnoc_m : Measurable (fun x : (ℝ × Hist m) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snocHist m).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  rw [Kernel.map_apply _ hsnoc_m]
  have hS : MeasurableSet {lh' : ℝ × Hist (m + 1) |
      lh'.1 = lh.1 ∧ histTrunc hkm (histTrunc (Nat.le_succ m) lh'.2) = histTrunc hkm lh.2} := by
    have hm : Measurable (fun lh' : ℝ × Hist (m + 1) => histTrunc hkm (histTrunc (Nat.le_succ m) lh'.2)) :=
      measurable_pi_iff.2 fun i : Fin k =>
        (measurable_pi_apply (⟨i.val, lt_trans (lt_of_lt_of_le i.isLt hkm) (Nat.lt_succ_self m)⟩ : Fin (m + 1))).comp measurable_snd
    exact (measurableSet_eq_fun measurable_fst measurable_const).inter
      (measurableSet_eq_fun hm measurable_const)
  rw [ae_iff]
  change (Measure.map _ _) _ = 0
  have hS_compl : MeasurableSet {lh' : ℝ × Hist (m + 1) |
      ¬(lh'.1 = lh.1 ∧ histTrunc hkm (histTrunc (Nat.le_succ m) lh'.2) = histTrunc hkm lh.2)} := hS.compl
  rw [Measure.map_apply hsnoc_m hS_compl, Kernel.prod_apply, Kernel.id_apply,
    Measure.prod_apply (hsnoc_m hS_compl), lintegral_dirac]
  have hempty : Prod.mk lh ⁻¹' ((fun x : (ℝ × Hist m) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹'
      {lh' : ℝ × Hist (m + 1) |
        ¬(lh'.1 = lh.1 ∧ histTrunc hkm (histTrunc (Nat.le_succ m) lh'.2) = histTrunc hkm lh.2)}) = ∅ := by
    ext ⟨o, p⟩
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
      not_not]
    refine ⟨trivial, ?_⟩
    funext i
    dsimp only [histTrunc]
    exact @Fin.snoc_castSucc m (fun _ => Order × ℝ) (o, p) lh.2 ⟨i.val, lt_of_lt_of_le i.isLt hkm⟩
  rw [hempty, measure_empty]

/-- Off the event `{orders_{<q} = v}`, `histLaw μ σ (devStrat2 τ q v u M)` agrees with
`histLaw μ σ τ` at every round `k ≤ n`. -/
lemma histLaw_devStrat2_restrict_compl {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σ : Strat1 n) (τ : Strat2 n) (q : Fin n) (v : OrderSeq q.val) (u : Order) (M : ℝ) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (if hqk : q.val ≤ k then
        (histLaw μ σ (devStrat2 τ q v u M) k hk).restrict {lh | histTruncOrders hqk lh.2 ≠ v}
       else histLaw μ σ (devStrat2 τ q v u M) k hk) =
      (if hqk : q.val ≤ k then
        (histLaw μ σ τ k hk).restrict {lh | histTruncOrders hqk lh.2 ≠ v}
       else histLaw μ σ τ k hk)
  | 0, _ => by
      split_ifs <;> rfl
  | k + 1, hk => by
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      have ih := histLaw_devStrat2_restrict_compl μ σ τ q v u M k hk'
      let r : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
      by_cases hlt : k < q.val
      · have hnotk : ¬q.val ≤ k := not_le_of_gt hlt
        simp only [hnotk, dite_false] at ih
        have hker_eq : stepKernel σ (devStrat2 τ q v u M) r = stepKernel σ τ r := by
          have ht := devStrat2_kernel_of_lt τ q v u M (r := r) hlt
          simp only [stepKernel, ht]
        have hlaw_eq : histLaw μ σ (devStrat2 τ q v u M) (k + 1) hk = histLaw μ σ τ (k + 1) hk := by
          dsimp only [histLaw]
          rw [ih, hker_eq]
        rw [hlaw_eq]
      · have hqk : q.val ≤ k := le_of_not_gt hlt
        have hqk1 : q.val ≤ k + 1 := Nat.le_succ_of_le hqk
        simp only [hqk, hqk1, dite_true] at ih ⊢
        let Ak : Set (ℝ × Hist k) := {lh | histTruncOrders hqk lh.2 ≠ v}
        let Ak1 : Set (ℝ × Hist (k + 1)) := {lh | histTruncOrders hqk1 lh.2 ≠ v}
        have hAk : MeasurableSet Ak :=
          ((measurable_histTruncOrders hqk).comp measurable_snd) (measurableSet_singleton v).compl
        have hAk1 : MeasurableSet Ak1 :=
          ((measurable_histTruncOrders hqk1).comp measurable_snd) (measurableSet_singleton v).compl
        have hstep_eq_on : ∀ lh ∈ Ak,
            stepKernel σ (devStrat2 τ q v u M) r lh = stepKernel σ τ r lh := fun lh hlh =>
          stepKernel_congr σ (devStrat2 τ q v u M) τ r lh
            (devStrat2_kernel_of_ge_notMem τ q v u M hqk hlh)
        have hbind_restrict : ∀ (τ' : Strat2 n),
            (histLaw μ σ τ' (k + 1) hk).restrict Ak1 =
            ((histLaw μ σ τ' k hk').restrict Ak).bind (stepKernel σ τ' r) := by
          intro τ'
          ext s hs
          simp only [histLaw]
          rw [Measure.restrict_apply hs, Measure.bind_apply (hs.inter hAk1) (Kernel.aemeasurable _),
            Measure.bind_apply hs (Kernel.aemeasurable _)]
          have hpw : ∀ lh : ℝ × Hist k,
              stepKernel σ τ' r lh (s ∩ Ak1) =
              Ak.indicator (fun lh => stepKernel σ τ' r lh s) lh := by
            intro lh
            have hae := stepKernel_trunc_eq_ae σ τ' hqk hk lh
            have hiff : ∀ᵐ lh' ∂(stepKernel σ τ' r lh), (lh' ∈ Ak1 ↔ lh ∈ Ak) := by
              filter_upwards [hae] with lh' ⟨_, htr⟩
              have heq_ord : histTruncOrders hqk1 lh'.2 = histTruncOrders hqk lh.2 := by
                funext i
                have hi := congr_fun htr i
                exact congr_arg Prod.fst hi
              change histTruncOrders hqk1 lh'.2 ≠ v ↔ histTruncOrders hqk lh.2 ≠ v
              rw [heq_ord]
            by_cases hmem : lh ∈ Ak
            · rw [Set.indicator_of_mem hmem]
              refine measure_congr ?_
              filter_upwards [hiff] with lh' h'
              exact Set.mem_inter_iff lh' s Ak1 |>.trans ⟨fun h => h.1, fun h => ⟨h, h'.2 hmem⟩⟩
            · rw [Set.indicator_of_notMem hmem]
              have h0 : stepKernel σ τ' r lh Ak1 = 0 := by
                rw [measure_eq_zero_iff_ae_notMem]
                filter_upwards [hiff] with lh' h'
                exact fun hm => hmem (h'.1 hm)
              exact measure_mono_null Set.inter_subset_right h0
          rw [lintegral_congr hpw, lintegral_indicator hAk _]
        rw [hbind_restrict (devStrat2 τ q v u M), hbind_restrict τ, ih]
        ext s hs
        rw [Measure.bind_apply hs (Kernel.aemeasurable _),
          Measure.bind_apply hs (Kernel.aemeasurable _)]
        refine setLIntegral_congr_fun hAk fun lh hlh => ?_
        rw [hstep_eq_on lh hlh]

set_option maxHeartbeats 400000 in
/-- Changing `τ` at round `k` does not affect the joint marginal of `(L, h_k, u_k)` when
`histLaw` agrees at round `k` (simultaneous independent moves). -/
lemma histLaw_map_order_step_indep_tau {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σ : Strat1 n) (τ₁ τ₂ : Strat2 n) (k : ℕ) (hk : k + 1 ≤ n)
    (hprev : histLaw μ σ τ₁ k (Nat.le_of_succ_le hk) = histLaw μ σ τ₂ k (Nat.le_of_succ_le hk)) :
    (histLaw μ σ τ₁ (k + 1) hk).map
      (fun lh => (lh.1, histTrunc (Nat.le_succ k) lh.2, (lh.2 (Fin.last k)).1)) =
    (histLaw μ σ τ₂ (k + 1) hk).map
      (fun lh => (lh.1, histTrunc (Nat.le_succ k) lh.2, (lh.2 (Fin.last k)).1)) := by
  let proj : ℝ × Hist (k + 1) → ℝ × Hist k × Order :=
    fun lh => (lh.1, histTrunc (Nat.le_succ k) lh.2, (lh.2 (Fin.last k)).1)
  have hproj_m : Measurable proj :=
    measurable_fst.prodMk
      ((measurable_pi_iff.2 fun i => (measurable_pi_apply i.castSucc).comp measurable_snd).prodMk
        (measurable_fst.comp ((measurable_pi_apply (Fin.last k)).comp measurable_snd)))
  have hstep_eq : ∀ lh : ℝ × Hist k,
      (stepKernel σ τ₁ ⟨k, Nat.lt_of_succ_le hk⟩ lh).map proj =
      (stepKernel σ τ₂ ⟨k, Nat.lt_of_succ_le hk⟩ lh).map proj := by
    intro lh
    have hsnoc_m : Measurable (fun x : (ℝ × Hist k) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) :=
      (measurable_fst.comp measurable_fst).prodMk
        ((measurable_snocHist k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have hcomp : proj ∘ (fun x : (ℝ × Hist k) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) =
        fun x => (x.1.1, x.1.2, x.2.1) := by
      funext ⟨⟨l, h⟩, ⟨o, p⟩⟩
      dsimp only [proj, Function.comp]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · funext i; exact @Fin.snoc_castSucc k (fun _ => Order × ℝ) (o, p) h i
      · exact congr_arg Prod.fst (@Fin.snoc_last k (fun _ => Order × ℝ) (o, p) h)
    have hsub : ∀ (τ : Strat2 n),
        (stepKernel σ τ ⟨k, Nat.lt_of_succ_le hk⟩ lh).map proj =
        ((σ.kernel ⟨k, Nat.lt_of_succ_le hk⟩ (lh.2, lh.1)).map (fun o => (lh.1, lh.2, o))) := by
      intro τ
      have := σ.isMarkov ⟨k, Nat.lt_of_succ_le hk⟩
      have := τ.isMarkov ⟨k, Nat.lt_of_succ_le hk⟩
      dsimp only [stepKernel]
      rw [Kernel.map_apply _ hsnoc_m, Measure.map_map hproj_m hsnoc_m, hcomp]
      ext s hs
      have hm_r : Measurable (fun x : (ℝ × Hist k) × (Order × ℝ) => (x.1.1, x.1.2, x.2.1)) :=
        (measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
      have hm_o : Measurable (fun o : Order => (lh.1, lh.2, o)) :=
        measurable_const.prodMk (measurable_const.prodMk measurable_id)
      let f_r : (ℝ × Hist k) × (Order × ℝ) → ℝ × Hist k × Order :=
        fun x => (x.1.1, x.1.2, x.2.1)
      have hpre_lh : MeasurableSet (Prod.mk lh ⁻¹' (f_r ⁻¹' s)) :=
        measurable_prodMk_left (hm_r hs)
      rw [Measure.map_apply hm_r hs, Measure.map_apply hm_o hs,
        Kernel.prod_apply, Kernel.id_apply, Measure.prod_apply (hm_r hs), lintegral_dirac,
        Kernel.comap_apply, Kernel.prod_apply, Kernel.comap_apply,
        Measure.prod_apply hpre_lh]
      have hslice : ∀ o : Order,
          τ.kernel ⟨k, Nat.lt_of_succ_le hk⟩ lh.2 (Prod.mk o ⁻¹' (Prod.mk lh ⁻¹' (f_r ⁻¹' s))) =
          ((fun o => (lh.1, lh.2, o)) ⁻¹' s).indicator (fun _ => (1 : ENNReal)) o := by
        intro o
        by_cases hm : (lh.1, lh.2, o) ∈ s
        · have hset : Prod.mk o ⁻¹' (Prod.mk lh ⁻¹' (f_r ⁻¹' s)) = Set.univ := by
            ext p; simp [f_r, hm]
          rw [hset, measure_univ]; simp [Set.indicator, hm]
        · have hset : Prod.mk o ⁻¹' (Prod.mk lh ⁻¹' (f_r ⁻¹' s)) = ∅ := by
            ext p; simp [f_r, hm]
          rw [hset, measure_empty]; simp [Set.indicator, hm]
      exact lintegral_congr hslice |>.trans (lintegral_indicator_one (hm_o hs))
    rw [hsub τ₁, hsub τ₂]
  simp only [histLaw]
  rw [Measure.map_bind (Kernel.aemeasurable _) hproj_m.aemeasurable,
    Measure.map_bind (Kernel.aemeasurable _) hproj_m.aemeasurable, hprev]
  congr 1; funext lh; exact hstep_eq lh

/-- **Claim (b) (`step5_order_pos_prob`):** In any admissible Nash equilibrium `(σ, τ)`,
every order sequence `ω ∈ {-1, +1}^n` has strictly positive probability under `orderLaw5 μ σ τ`. -/
theorem step5_order_pos_prob {n : ℕ} (_hn : 0 < n) (μ : Measure ℝ) (H : ℝ → ℝ)
    (hA1 : AssumptionA1 μ) (hA2 : AssumptionA2 H)
    (σ : Strat1 n) (τ : Strat2 n) (hNE : IsNashEquilibrium μ H σ τ) :
    ∀ ω : OrderSeq n, 0 < orderLaw5 μ σ τ {ω} := by
  haveI : IsProbabilityMeasure μ := hA1.isProb
  have hprefix : ∀ (k : ℕ) (hk : k ≤ n) (w : OrderSeq k),
      0 < prefixOrderLaw μ σ τ k hk {w} := by
    intro k
    induction k with
    | zero =>
        intro hk w
        have hw : w = Fin.elim0 := funext fun i => i.elim0
        subst hw
        haveI := histLaw_isProb μ σ τ 0 hk
        have hm : Measurable (fun lh : ℝ × Hist 0 => fun i : Fin 0 => (lh.2 i).1) :=
          measurable_pi_iff.2 fun i => i.elim0
        have : prefixOrderLaw μ σ τ 0 hk {Fin.elim0} = 1 := by
          unfold prefixOrderLaw
          rw [Measure.map_apply hm (measurableSet_singleton _)]
          have hpre : (fun lh : ℝ × Hist 0 => fun i : Fin 0 => (lh.2 i).1) ⁻¹' {Fin.elim0} = Set.univ := by
            ext lh; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
            funext i; exact i.elim0
          rw [hpre, measure_univ]
        rw [this]; exact zero_lt_one
    | succ k ih =>
        intro hk w
        let q : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
        let v : OrderSeq k := fun i => w i.castSucc
        let u : Order := w (Fin.last k)
        have hvpos : 0 < prefixOrderLaw μ σ τ k (Nat.le_of_succ_le hk) {v} :=
          ih (Nat.le_of_succ_le hk) v
        by_contra h0
        push_neg at h0
        have hzero : prefixOrderLaw μ σ τ (k + 1) hk {w} = 0 :=
          le_antisymm h0 (bot_le : (0 : ENNReal) ≤ _)
        obtain ⟨ε, K, hεpos, hderiv⟩ := hA2.deriv_bounds
        have hdiff : Differentiable ℝ H := hA2.contDiff.differentiable (by norm_num)
        have hε : ∀ x : ℝ, ε ≤ deriv H x := fun x => le_of_lt (hderiv x).1
        have hK : ∀ x : ℝ, deriv H x ≤ K := fun x => le_of_lt (hderiv x).2
        have hKpos : 0 < K := lt_trans hεpos (lt_of_lt_of_le (hderiv 0).1 (hK 0))
        have hLip : ∀ x y : ℝ, |H x - H y| ≤ K * |x - y| := by
          intro x y
          by_cases hxy : x = y
          · subst hxy; simp
          rcases lt_or_gt_of_ne hxy with hlt | hgt
          · obtain ⟨c, _, hs⟩ := exists_deriv_eq_slope H hlt
              hdiff.continuous.continuousOn hdiff.differentiableOn
            have hle : |deriv H c| ≤ K := abs_le.2 ⟨by linarith [(hderiv c).1], hK c⟩
            rw [hs, abs_div, abs_of_pos (sub_pos.2 hlt)] at hle
            have := (div_le_iff₀ (sub_pos.2 hlt)).1 hle
            rw [abs_sub_comm x y, abs_sub_comm (H x) (H y), abs_of_pos (sub_pos.2 hlt)]
            exact this
          · obtain ⟨c, _, hs⟩ := exists_deriv_eq_slope H hgt
              hdiff.continuous.continuousOn hdiff.differentiableOn
            have hle : |deriv H c| ≤ K := abs_le.2 ⟨by linarith [(hderiv c).1], hK c⟩
            rw [hs, abs_div, abs_of_pos (sub_pos.2 hgt)] at hle
            have := (div_le_iff₀ (sub_pos.2 hgt)).1 hle
            rw [abs_of_pos (sub_pos.2 hgt)]
            exact this
        let P := gameLaw μ σ τ
        let Pk := histLaw μ σ τ k (Nat.le_of_succ_le hk)
        haveI : IsProbabilityMeasure P := histLaw_isProb μ σ τ n le_rfl
        haveI : IsProbabilityMeasure Pk := histLaw_isProb μ σ τ k (Nat.le_of_succ_le hk)
        let Ek : Set (ℝ × Hist k) := {lh | histTruncOrders (le_refl k) lh.2 = v}
        let En : Set (ℝ × Hist n) := {lh | histTruncOrders (le_of_lt q.isLt) lh.2 = v}
        have hEk_m : MeasurableSet Ek :=
          ((measurable_histTruncOrders (le_refl k)).comp measurable_snd) (measurableSet_singleton v)
        have hEn_m : MeasurableSet En :=
          ((measurable_histTruncOrders (le_of_lt q.isLt)).comp measurable_snd) (measurableSet_singleton v)
        have hEk_eq : Pk Ek = prefixOrderLaw μ σ τ k (Nat.le_of_succ_le hk) {v} := by
          unfold prefixOrderLaw
          have hm : Measurable (fun lh : ℝ × Hist k => fun i : Fin k => (lh.2 i).1) :=
            measurable_pi_iff.2 fun i => measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
          rw [Measure.map_apply hm (measurableSet_singleton v)]
          rfl
        have hEk_pos : 0 < (Pk Ek).toReal := by
          rw [hEk_eq]
          exact ENNReal.toReal_pos (ne_of_gt hvpos) (by
            unfold prefixOrderLaw
            haveI : IsFiniteMeasure ((histLaw μ σ τ k (Nat.le_of_succ_le hk)).map (fun lh => fun i => (lh.2 i).1)) :=
              Measure.isFiniteMeasure_map _ _
            exact measure_ne_top _ _)
        -- Truncation map from `n` to `k`.
        let trk : ℝ × Hist n → ℝ × Hist k := fun lh => (lh.1, histTrunc (le_of_lt q.isLt) lh.2)
        have htrk_m : Measurable trk :=
          measurable_fst.prodMk (measurable_pi_iff.2 fun i : Fin k =>
            (measurable_pi_apply (⟨i.val, lt_of_lt_of_le i.isLt (le_of_lt q.isLt)⟩ : Fin n)).comp measurable_snd)
        -- Upper bound function depending only on `(L, h_k)`.
        let B : ℝ × Hist k → ℝ := fun lh =>
          (Real.sqrt n)⁻¹ *
            ((∑ i : Fin k, orderSign (lh.2 i).1 * (lh.1 - (lh.2 i).2)) + 1 + ((n - k - 1 : ℕ) : ℝ) / 2)
        have hB_m : Measurable B := by
          unfold B
          refine measurable_const.mul ?_
          refine Measurable.add (Measurable.add ?_ measurable_const) measurable_const
          exact Finset.measurable_sum Finset.univ fun i : Fin k => fun _ =>
            ((measurable_of_finite orderSign).comp
              (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))).mul
              (measurable_fst.sub (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)))
        have hHB_int : Integrable (fun lh => H (B lh)) Pk := by
          have hon : OnPathInt μ σ τ := fixedOrderInt_implies_onPathInt μ σ τ hNE.fixedInt
          have hL_int : Integrable (fun lh : ℝ × Hist n => lh.1) P := by
            have := fst_mem_Icc_ae μ hA1 σ τ
            refine Integrable.mono' (integrable_const (1 : ℝ)) measurable_fst.aestronglyMeasurable ?_
            filter_upwards [this] with lh hlh
            rw [Real.norm_eq_abs, abs_of_nonneg hlh.1]; exact hlh.2
          have hB_int : Integrable B Pk := by
            have hmap : P.map trk = Pk := histLaw_map_trunc μ σ τ (le_of_lt q.isLt) le_rfl
            rw [← hmap]
            refine (integrable_map_measure hB_m.aestronglyMeasurable htrk_m.aemeasurable).2 ?_
            refine Integrable.const_mul ?_ _
            refine Integrable.add (Integrable.add ?_ (integrable_const _)) (integrable_const _)
            have hsum_int : ∀ (s : Finset (Fin k)),
                Integrable (fun lh : ℝ × Hist n => ∑ i ∈ s,
                  orderSign (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1 *
                    (lh.1 - (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).2)) P := by
              intro s
              induction s using Finset.induction_on with
              | empty => simpa using (integrable_const (0 : ℝ) : Integrable (fun _ : ℝ × Hist n => (0 : ℝ)) P)
              | @insert i s hi ih =>
                  have hi_int : Integrable (fun lh : ℝ × Hist n =>
                      orderSign (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1 *
                        (lh.1 - (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).2)) P := by
                    let idx : Fin n := ⟨i.val, lt_trans i.isLt q.isLt⟩
                    have hsub : Integrable (fun lh : ℝ × Hist n => lh.1 - (lh.2 idx).2) P :=
                      hL_int.sub (hon idx)
                    refine Integrable.mono' hsub.norm ?_ ?_
                    · exact (((measurable_of_finite orderSign).comp
                        (measurable_fst.comp ((measurable_pi_apply idx).comp measurable_snd))).mul
                        (measurable_fst.sub (measurable_snd.comp ((measurable_pi_apply idx).comp measurable_snd)))).aestronglyMeasurable
                    · filter_upwards with lh
                      rw [norm_mul, Real.norm_eq_abs]
                      have : |orderSign (lh.2 idx).1| = 1 := by
                        cases (lh.2 idx).1 <;> simp [orderSign]
                      rw [this, one_mul]
                  have heq : (fun lh : ℝ × Hist n => ∑ j ∈ insert i s,
                      orderSign (lh.2 ⟨j.val, lt_trans j.isLt q.isLt⟩).1 *
                        (lh.1 - (lh.2 ⟨j.val, lt_trans j.isLt q.isLt⟩).2)) =
                      fun lh => orderSign (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1 *
                        (lh.1 - (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).2) +
                        ∑ j ∈ s, orderSign (lh.2 ⟨j.val, lt_trans j.isLt q.isLt⟩).1 *
                          (lh.1 - (lh.2 ⟨j.val, lt_trans j.isLt q.isLt⟩).2) := by
                    funext lh; exact Finset.sum_insert hi
                  rw [heq]; exact hi_int.add ih
            exact hsum_int Finset.univ
          refine Integrable.mono' ((integrable_const |H 0|).add (hB_int.norm.const_mul K))
            (hdiff.continuous.measurable.comp hB_m).aestronglyMeasurable ?_
          filter_upwards with lh
          rw [Real.norm_eq_abs]
          have h1 := hLip (B lh) 0
          rw [sub_zero] at h1
          have h2 : |H (B lh)| ≤ |H 0| + |H (B lh) - H 0| := by
            calc |H (B lh)| = |H 0 + (H (B lh) - H 0)| := by ring_nf
              _ ≤ |H 0| + |H (B lh) - H 0| := abs_add_le _ _
          have h3 : |H (B lh) - H 0| ≤ K * ‖B lh‖ := by rwa [Real.norm_eq_abs]
          change |H (B lh)| ≤ |H 0| + K * ‖B lh‖
          linarith
        -- Choose `M ≥ 0` large enough to contradict `hNE.p2_opt`.
        let c0 : ℝ := ε * (Real.sqrt n)⁻¹ * (Pk Ek).toReal
        have hc0_pos : 0 < c0 := by
          have hsq : 0 < (Real.sqrt n)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 _hn))
          exact mul_pos (mul_pos hεpos hsq) hEk_pos
        let R : ℝ := (∫ lh in Enᶜ, H (totalGain lh) ∂P) + (∫ lh in Ek, H (B lh) ∂Pk) - g2 μ H σ τ
        let M : ℝ := max 0 ((R + 1) / c0)
        have hM_nn : 0 ≤ M := le_max_left _ _
        have hM_big : R + 1 ≤ c0 * M := by
          have := (div_le_iff₀ hc0_pos).1 (le_max_right 0 ((R + 1) / c0))
          linarith
        let τ' : Strat2 n := devStrat2 τ q v u (-M)
        let Q := gameLaw μ σ τ'
        haveI : IsProbabilityMeasure Q := histLaw_isProb μ σ τ' n le_rfl
        have hfix' : FixedOrderInt τ' := fixedPriceLaw_devStrat2_int τ q v u (-M) hNE.fixedInt
        have hopt : g2 μ H σ τ ≤ g2 μ H σ τ' := hNE.p2_opt τ' hfix'
        have hH_int_P : Integrable (fun lh => H (totalGain lh)) P :=
          integrable_H_totalGain μ H hA1 hA2 σ τ hNE.fixedInt
        have hH_int_Q : Integrable (fun lh => H (totalGain lh)) Q :=
          integrable_H_totalGain μ H hA1 hA2 σ τ' hfix'
        -- (1) Off `En`, `Q` agrees with `P`.
        have hcompl_eq : Q.restrict Enᶜ = P.restrict Enᶜ := by
          have h := histLaw_devStrat2_restrict_compl μ σ τ q v u (-M) n le_rfl
          simp only [le_of_lt q.isLt, dite_true] at h
          exact h
        have hint_compl : ∫ lh in Enᶜ, H (totalGain lh) ∂Q = ∫ lh in Enᶜ, H (totalGain lh) ∂P := by
          rw [hcompl_eq]
        -- (2) `histLaw` under `τ'` agrees with `τ` at all rounds `m ≤ k = q.val`.
        have hprev_all : ∀ (m : ℕ) (hm : m ≤ n), m ≤ q.val →
            histLaw μ σ τ' m hm = histLaw μ σ τ m hm := by
          intro m
          induction m with
          | zero => intro _ _; rfl
          | succ m ihm =>
              intro hm hmq
              have hlt : m < q.val := Nat.lt_of_succ_le hmq
              have hker_eq : stepKernel σ τ' ⟨m, Nat.lt_of_succ_le hm⟩ =
                  stepKernel σ τ ⟨m, Nat.lt_of_succ_le hm⟩ := by
                have ht : τ'.kernel ⟨m, Nat.lt_of_succ_le hm⟩ = τ.kernel ⟨m, Nat.lt_of_succ_le hm⟩ := by
                  dsimp only [τ', devStrat2]; exact dif_pos hlt
                simp only [stepKernel, ht]
              simp only [histLaw, ihm (Nat.le_of_succ_le hm) (Nat.le_of_succ_le hmq), hker_eq]
        have hprev_k : histLaw μ σ τ' k (Nat.le_of_succ_le hk) = Pk :=
          hprev_all k (Nat.le_of_succ_le hk) (le_refl k)
        -- Helper: at any round `r ≥ q`, if `τ'.kernel r` is deterministic `c` on `{orders_{<q} = v}`,
        -- then `(lh.2 r).2 = c` holds `Q`-a.s. on `En`.
        have hprice_eq_ae : ∀ (r : Fin n) (hqr : q.val ≤ r.val) (c : ℝ)
            (hdet : ∀ h : Hist r.val, histTruncOrders hqr h = v → τ'.kernel r h = Measure.dirac c),
            ∀ᵐ lh ∂(Q.restrict En), (lh.2 r).2 = c := by
          intro r hqr c hdet
          let rLast : Fin (r.val + 1) := ⟨r.val, Nat.lt_succ_self r.val⟩
          let badSet : Set (ℝ × Hist (r.val + 1)) :=
            (histTruncOrders (Nat.le_succ_of_le hqr) ∘ Prod.snd ⁻¹' {v}) ∩
            {lh | (lh.2 rLast).2 ≠ c}
          have hbad_m : MeasurableSet badSet :=
            ((measurable_histTruncOrders (Nat.le_succ_of_le hqr)).comp measurable_snd
              (measurableSet_singleton v)).inter
              ((measurableSet_eq_fun
                (measurable_snd.comp ((measurable_pi_apply rLast).comp measurable_snd))
                measurable_const).compl)
          have hstep_ae : ∀ᵐ lh ∂(histLaw μ σ τ' (r.val + 1) (Nat.succ_le_of_lt r.isLt)),
              histTruncOrders (Nat.le_succ_of_le hqr) lh.2 = v → (lh.2 rLast).2 = c := by
            rw [ae_iff]
            have hcompl_eq_set : {lh : ℝ × Hist (r.val + 1) |
                ¬(histTruncOrders (Nat.le_succ_of_le hqr) lh.2 = v → (lh.2 rLast).2 = c)} =
                badSet := by
              ext lh; simp only [Set.mem_setOf_eq, badSet, Set.mem_preimage, Set.mem_inter_iff,
                Set.mem_singleton_iff, Function.comp_apply, not_imp]
            rw [hcompl_eq_set]
            dsimp only [histLaw]
            rw [Measure.bind_apply hbad_m (Kernel.aemeasurable _)]
            refine (lintegral_eq_zero_iff (Kernel.measurable_coe _ hbad_m)).2 ?_
            refine ae_of_all _ fun lh => ?_
            have := σ.isMarkov r
            have := τ'.isMarkov r
            have hsnoc_m : Measurable (fun x : (ℝ × Hist r.val) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) :=
              (measurable_fst.comp measurable_fst).prodMk
                ((measurable_snocHist r.val).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
            have hpre_lh : MeasurableSet (Prod.mk lh ⁻¹' ((fun x : (ℝ × Hist r.val) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹' badSet)) :=
              measurable_prodMk_left (hsnoc_m hbad_m)
            dsimp only [stepKernel]
            rw [Kernel.map_apply _ hsnoc_m, Measure.map_apply hsnoc_m hbad_m,
              Kernel.prod_apply, Kernel.id_apply, Measure.prod_apply (hsnoc_m hbad_m), lintegral_dirac,
              Kernel.comap_apply, Kernel.prod_apply, Kernel.comap_apply,
              Measure.prod_apply hpre_lh]
            have hpre_o : ∀ o : Order,
                Prod.mk o ⁻¹' (Prod.mk lh ⁻¹' ((fun x : (ℝ × Hist r.val) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹' badSet)) =
                if histTruncOrders hqr lh.2 = v then {c}ᶜ else ∅ := by
              intro o; ext p
              have htr : histTruncOrders (Nat.le_succ_of_le hqr) (snocHist lh.2 (o, p)) = histTruncOrders hqr lh.2 := by
                funext i
                exact congr_arg Prod.fst (@Fin.snoc_castSucc r.val (fun _ => Order × ℝ) (o, p) lh.2 ⟨i.val, lt_of_lt_of_le i.isLt hqr⟩)
              have hlast : (snocHist lh.2 (o, p) rLast).2 = p :=
                congr_arg Prod.snd (@Fin.snoc_last r.val (fun _ => Order × ℝ) (o, p) lh.2)
              by_cases hm : histTruncOrders hqr lh.2 = v
              · simp only [badSet, Set.mem_preimage, Set.mem_inter_iff, Set.mem_singleton_iff,
                  Set.mem_setOf_eq, Set.mem_compl_iff, Function.comp_apply, htr, hlast, hm, true_and,
                  ↓reduceIte]
              · simp only [badSet, Set.mem_preimage, Set.mem_inter_iff, Set.mem_singleton_iff,
                  Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_empty_iff_false, Function.comp_apply,
                  htr, hlast, hm, false_and, ↓reduceIte]
            have hzero_fun : (fun o : Order => τ'.kernel r lh.2
                (Prod.mk o ⁻¹' (Prod.mk lh ⁻¹' ((fun x : (ℝ × Hist r.val) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹' badSet)))) =
                fun _ => 0 := by
              funext o
              rw [hpre_o o]
              by_cases hm : histTruncOrders hqr lh.2 = v
              · simp only [hm, ↓reduceIte, hdet lh.2 hm,
                  Measure.dirac_apply' _ (measurableSet_singleton c).compl,
                  Set.indicator_of_notMem (by simp : c ∉ ({c}ᶜ : Set ℝ))]
              · simp only [hm, ↓reduceIte, measure_empty]
            simp only [Prod.fst_swap]
            rw [hzero_fun, lintegral_zero]
            rfl
          -- Pull back via truncation from `n` to `r.val + 1`.
          have htr := histLaw_map_trunc μ σ τ' (Nat.succ_le_of_lt r.isLt) le_rfl
          have hm_tr : Measurable (fun lh : ℝ × Hist n => (lh.1, histTrunc (Nat.succ_le_of_lt r.isLt) lh.2)) :=
            measurable_fst.prodMk (measurable_pi_iff.2 fun i : Fin (r.val + 1) =>
              (measurable_pi_apply (⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt r.isLt)⟩ : Fin n)).comp measurable_snd)
          have hS_good : MeasurableSet {lh : ℝ × Hist (r.val + 1) |
              histTruncOrders (Nat.le_succ_of_le hqr) lh.2 = v → (lh.2 rLast).2 = c} := by
            have heq : {lh : ℝ × Hist (r.val + 1) |
                histTruncOrders (Nat.le_succ_of_le hqr) lh.2 = v → (lh.2 rLast).2 = c} = badSetᶜ := by
              ext lh; simp [badSet, imp_iff_not_or]
            rw [heq]; exact hbad_m.compl
          have hae_n : ∀ᵐ lh ∂Q, histTruncOrders (le_of_lt q.isLt) lh.2 = v → (lh.2 r).2 = c := by
            have := (ae_map_iff hm_tr.aemeasurable hS_good).1 (by rwa [htr])
            filter_upwards [this] with lh hlh hmem
            exact hlh hmem
          rw [ae_restrict_iff' hEn_m]
          exact hae_n
        -- (2b) Under `Q`, on `En`, `u_q = !u` a.s.
        have huq_ae : ∀ᵐ lh ∂(Q.restrict En), (lh.2 q).1 = !u := by
          have hord_eq := histLaw_map_order_step_indep_tau μ σ τ τ' k hk hprev_k.symm
          have hproj_m : Measurable (fun lh : ℝ × Hist (k + 1) =>
              (lh.1, histTrunc (Nat.le_succ k) lh.2, (lh.2 (Fin.last k)).1)) :=
            measurable_fst.prodMk
              ((measurable_pi_iff.2 fun i : Fin k => (measurable_pi_apply i.castSucc).comp measurable_snd).prodMk
                (measurable_fst.comp ((measurable_pi_apply (Fin.last k)).comp measurable_snd)))
          let Sw : Set (ℝ × Hist k × Order) := {x | histTruncOrders (le_refl k) x.2.1 = v ∧ x.2.2 = u}
          have hSw_m : MeasurableSet Sw :=
            MeasurableSet.inter
              (((measurable_histTruncOrders (le_refl k)).comp (measurable_fst.comp measurable_snd)) (measurableSet_singleton v))
              (measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const)
          have hP_Sw0 : ((histLaw μ σ τ (k + 1) hk).map
              (fun lh => (lh.1, histTrunc (Nat.le_succ k) lh.2, (lh.2 (Fin.last k)).1))) Sw = 0 := by
            rw [Measure.map_apply hproj_m hSw_m]
            have hsub : (fun lh : ℝ × Hist (k + 1) => (lh.1, histTrunc (Nat.le_succ k) lh.2, (lh.2 (Fin.last k)).1)) ⁻¹' Sw =
                (fun lh : ℝ × Hist (k + 1) => fun i : Fin (k + 1) => (lh.2 i).1) ⁻¹' {w} := by
              ext lh; simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_singleton_iff, Sw]
              constructor
              · rintro ⟨hv', hu'⟩; funext i
                refine Fin.lastCases ?_ ?_ i
                · exact hu'
                · intro j; exact congr_fun hv' j
              · intro hw'; refine ⟨funext fun j => congr_fun hw' j.castSucc, congr_fun hw' (Fin.last k)⟩
            rw [hsub]
            have hm_ord : Measurable (fun lh : ℝ × Hist (k + 1) => fun i : Fin (k + 1) => (lh.2 i).1) :=
              measurable_pi_iff.2 fun i : Fin (k + 1) => measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
            rw [← Measure.map_apply hm_ord (measurableSet_singleton w)]
            exact hzero
          have hQ_Sw0 : ((histLaw μ σ τ' (k + 1) hk).map
              (fun lh => (lh.1, histTrunc (Nat.le_succ k) lh.2, (lh.2 (Fin.last k)).1))) Sw = 0 := by
            rw [← hord_eq]; exact hP_Sw0
          have hm_tr : Measurable (fun lh : ℝ × Hist n => (lh.1, histTrunc hk lh.2)) :=
            measurable_fst.prodMk (measurable_pi_iff.2 fun i : Fin (k + 1) =>
              (measurable_pi_apply (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin n)).comp measurable_snd)
          have hQ_bad0 : Q (En ∩ {lh : ℝ × Hist n | (lh.2 q).1 = u}) = 0 := by
            rw [Measure.map_apply hproj_m hSw_m] at hQ_Sw0
            have htr := histLaw_map_trunc μ σ τ' hk le_rfl
            have hpre : (fun lh : ℝ × Hist n => (lh.1, histTrunc hk lh.2)) ⁻¹'
                ((fun lh : ℝ × Hist (k + 1) => (lh.1, histTrunc (Nat.le_succ k) lh.2, (lh.2 (Fin.last k)).1)) ⁻¹' Sw) =
                En ∩ {lh : ℝ × Hist n | (lh.2 q).1 = u} := by
              ext lh; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq, Sw, En]
              rfl
            rw [← hpre, ← Measure.map_apply hm_tr (hproj_m hSw_m)]
            dsimp only [Q, gameLaw]
            rw [htr]
            exact hQ_Sw0
          rw [ae_restrict_iff' hEn_m, ae_iff]
          have hbad : {lh : ℝ × Hist n | ¬(lh ∈ En → (lh.2 q).1 = !u)} =
              En ∩ {lh : ℝ × Hist n | (lh.2 q).1 = u} := by
            ext lh; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, not_imp]
            cases (lh.2 q).1 <;> cases u <;> simp
          rw [hbad]; exact hQ_bad0
        -- (3) Combine to get `g2 μ H σ τ' ≤ g2 μ H σ τ - 1`, contradicting `hopt`.
        have hQ_En_ub : ∫ lh in En, H (totalGain lh) ∂Q ≤
            (∫ lh in Ek, H (B lh) ∂Pk) - c0 * M := by
          have htrQ : Q.map trk = Pk := by
            dsimp only [Q, Pk, trk, gameLaw]
            rw [histLaw_map_trunc μ σ τ' (le_of_lt q.isLt) le_rfl, hprev_k]
          let c_q : ℝ := if u then -M else M
          have hprice_q : ∀ᵐ lh ∂(Q.restrict En), (lh.2 q).2 = c_q :=
            hprice_eq_ae q (le_refl k) c_q fun h hh => by
              simpa [c_q] using devStrat2_kernel_of_ge_mem τ q v u (-M) (le_refl k) hh
          have hprice_gt : ∀ᵐ lh ∂(Q.restrict En), ∀ r : Fin n, q.val < r.val → (lh.2 r).2 = (1 : ℝ) / 2 := by
            rw [ae_all_iff]; intro r
            by_cases hgt : q.val < r.val
            · filter_upwards [hprice_eq_ae r (le_of_lt hgt) ((1 : ℝ) / 2) (fun h hh => by
                simpa [ne_of_gt hgt] using devStrat2_kernel_of_ge_mem τ q v u (-M) (le_of_lt hgt) hh)] with lh hlh _
              exact hlh
            · exact ae_of_all _ fun _ h => absurd h hgt
          have hL_ae : ∀ᵐ lh ∂(Q.restrict En), lh.1 ∈ Set.Icc (0 : ℝ) 1 :=
            ae_restrict_of_ae (fst_mem_Icc_ae μ hA1 σ τ')
          have hle_ae : ∀ᵐ lh ∂(Q.restrict En),
              H (totalGain lh) ≤ H (B (trk lh)) - ε * (Real.sqrt n)⁻¹ * M := by
            filter_upwards [hL_ae, huq_ae, hprice_q, hprice_gt] with lh hL huq hpq hpgt
            have htg_le : totalGain lh ≤ B (trk lh) - (Real.sqrt n)⁻¹ * M := by
              unfold totalGain
              dsimp only [B, trk]
              have hsplit_sum : ∑ r : Fin n, orderSign (lh.2 r).1 * (lh.1 - (lh.2 r).2) =
                  (∑ i : Fin k, orderSign (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1 *
                      (lh.1 - (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).2)) +
                  orderSign (lh.2 q).1 * (lh.1 - (lh.2 q).2) +
                  ∑ r ∈ Finset.univ.filter (fun r : Fin n => q.val < r.val),
                      orderSign (lh.2 r).1 * (lh.1 - (lh.2 r).2) := by
                have hpart : (Finset.univ : Finset (Fin n)) =
                    (Finset.univ.filter (fun r : Fin n => r.val < q.val)) ∪
                    ({q} ∪ Finset.univ.filter (fun r : Fin n => q.val < r.val)) := by
                  ext r; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
                    Finset.mem_singleton, true_iff, true_and]
                  rcases lt_trichotomy r.val q.val with h | h | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inl (Fin.ext h))
                  · exact Or.inr (Or.inr h)
                conv_lhs => rw [hpart]
                rw [Finset.sum_union, Finset.sum_union]
                · rw [Finset.sum_singleton, ← add_assoc]
                  congr 2
                  refine Finset.sum_bij (fun (r : Fin n) hr => ⟨r.val, (Finset.mem_filter.1 hr).2⟩)
                    (fun _ _ => Finset.mem_univ _)
                    (fun r₁ _ r₂ _ h => Fin.ext (congr_arg (fun x : Fin q.val => x.val) h))
                    (fun i _ => ⟨⟨i.val, lt_trans i.isLt q.isLt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
                    (fun _ _ => rfl)
                · rw [Finset.disjoint_singleton_left]; simp
                · rw [Finset.disjoint_left]; intro r h1 h2
                  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton] at h1 h2
                  rcases h2 with rfl | h2 <;> omega
              rw [hsplit_sum]
              have hterm_q : orderSign (lh.2 q).1 * (lh.1 - (lh.2 q).2) ≤ 1 - M := by
                rw [huq, hpq]
                dsimp only [c_q]
                cases u <;> simp [orderSign] <;> linarith [hL.1, hL.2]
              have hterm_gt : ∑ r ∈ Finset.univ.filter (fun r : Fin n => q.val < r.val),
                    orderSign (lh.2 r).1 * (lh.1 - (lh.2 r).2) ≤ ((n - k - 1 : ℕ) : ℝ) / 2 := by
                have h1 : ∀ r ∈ Finset.univ.filter (fun r : Fin n => q.val < r.val),
                    orderSign (lh.2 r).1 * (lh.1 - (lh.2 r).2) ≤ (1 : ℝ) / 2 := by
                  intro r hr
                  rw [hpgt r (Finset.mem_filter.1 hr).2]
                  cases (lh.2 r).1 <;> simp [orderSign] <;> linarith [hL.1, hL.2]
                calc ∑ r ∈ Finset.univ.filter (fun r : Fin n => q.val < r.val),
                        orderSign (lh.2 r).1 * (lh.1 - (lh.2 r).2)
                    ≤ ∑ _r ∈ Finset.univ.filter (fun r : Fin n => q.val < r.val), (1 : ℝ) / 2 :=
                      Finset.sum_le_sum h1
                  _ = ((Finset.univ.filter (fun r : Fin n => q.val < r.val)).card : ℝ) * ((1 : ℝ) / 2) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                  _ = ((n - k - 1 : ℕ) : ℝ) / 2 := by
                      have hcard : (Finset.univ.filter (fun r : Fin n => q.val < r.val)).card = n - k - 1 := by
                        have hbij : (Finset.univ.filter (fun r : Fin n => q.val < r.val)).card =
                            (Finset.Ioo k n).card := by
                          refine Finset.card_bij (fun r _ => r.val)
                            (fun r hr => Finset.mem_Ioo.2 ⟨(Finset.mem_filter.1 hr).2, r.isLt⟩)
                            (fun r₁ _ r₂ _ h => Fin.ext h)
                            (fun j hj => ⟨⟨j, (Finset.mem_Ioo.1 hj).2⟩,
                              Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_Ioo.1 hj).1⟩, rfl⟩)
                        rw [hbij, Nat.card_Ioo]
                      rw [hcard]; ring
              have hsq_nn : 0 ≤ (Real.sqrt n)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
              have hsum_le :
                  (∑ i : Fin k, orderSign (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1 *
                      (lh.1 - (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).2)) +
                  orderSign (lh.2 q).1 * (lh.1 - (lh.2 q).2) +
                  ∑ r ∈ Finset.univ.filter (fun r : Fin n => q.val < r.val),
                      orderSign (lh.2 r).1 * (lh.1 - (lh.2 r).2) ≤
                  ((∑ i : Fin k, orderSign (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1 *
                      (lh.1 - (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).2)) + 1 + ((n - k - 1 : ℕ) : ℝ) / 2) - M := by
                linarith
              calc (Real.sqrt n)⁻¹ * _
                  ≤ (Real.sqrt n)⁻¹ *
                      (((∑ i : Fin k, orderSign (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1 *
                          (lh.1 - (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).2)) + 1 + ((n - k - 1 : ℕ) : ℝ) / 2) - M) :=
                    mul_le_mul_of_nonneg_left hsum_le hsq_nn
                _ = (Real.sqrt n)⁻¹ *
                      ((∑ i : Fin k, orderSign (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1 *
                          (lh.1 - (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).2)) + 1 + ((n - k - 1 : ℕ) : ℝ) / 2) -
                    (Real.sqrt n)⁻¹ * M := by ring
            have h1 := hA2.strictMono.monotone htg_le
            have h2 := H_sub_le_of_deriv_ge' hdiff hε (B (trk lh)) ((Real.sqrt n)⁻¹ * M)
              (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) hM_nn)
            linarith
          calc ∫ lh in En, H (totalGain lh) ∂Q
              ≤ ∫ lh in En, (H (B (trk lh)) - ε * (Real.sqrt n)⁻¹ * M) ∂Q := by
                refine integral_mono_ae hH_int_Q.integrableOn ?_ hle_ae
                have : Integrable (fun lh => H (B (trk lh))) Q :=
                  (integrable_map_measure (hdiff.continuous.measurable.comp hB_m).aestronglyMeasurable
                    htrk_m.aemeasurable).1 (by rwa [htrQ])
                exact (this.sub (integrable_const _)).integrableOn
            _ = (∫ lh in En, H (B (trk lh)) ∂Q) - ε * (Real.sqrt n)⁻¹ * M * (Q En).toReal := by
                rw [integral_sub]
                · rw [setIntegral_const, smul_eq_mul, Measure.real_def]; ring
                · have : Integrable (fun lh => H (B (trk lh))) Q :=
                    (integrable_map_measure (hdiff.continuous.measurable.comp hB_m).aestronglyMeasurable
                      htrk_m.aemeasurable).1 (by rwa [htrQ])
                  exact this.integrableOn
                · exact (integrable_const _).integrableOn
            _ = (∫ lh in Ek, H (B lh) ∂Pk) - c0 * M := by
                have hEn_pre : En = trk ⁻¹' Ek := rfl
                have hQEn : Q En = Pk Ek := by
                  rw [hEn_pre, ← Measure.map_apply htrk_m hEk_m, htrQ]
                have hset_int : ∫ lh in En, H (B (trk lh)) ∂Q = ∫ lh in Ek, H (B lh) ∂Pk := by
                  rw [hEn_pre, ← htrQ]
                  exact (setIntegral_map hEk_m (hdiff.continuous.measurable.comp hB_m).aestronglyMeasurable
                    htrk_m.aemeasurable).symm
                rw [hset_int, hQEn]
                dsimp only [c0]; ring
        have hsplit : g2 μ H σ τ' =
            (∫ lh in Enᶜ, H (totalGain lh) ∂Q) + (∫ lh in En, H (totalGain lh) ∂Q) := by
          unfold g2
          rw [add_comm, integral_add_compl hEn_m hH_int_Q]
        linarith
  intro ω
  exact hprefix n le_rfl ω


/-! ## 9. Claim (d) on the game (`step7_cond_foc`): first-order condition via `shiftPure`

Uses the clean **pure-price perturbation** `shiftPure pbar q v δ`:
- `shiftPure pbar q v δ` is a `PurePrice n`, so `FixedOrderInt (embedPure ...)` is immediate
  (`fixedOrderInt_embedPure`).
- On every path `(l, ω)`, the gain under `embedPure (shiftPure pbar q v δ)` is
  `l * orderSum ω - pureA pbar ω - δ * 1_{ω_{<q} = v} * orderSign (ω q) / √n
   ≤ pureM pbar l - δ * 1_{ω_{<q} = v} * orderSign (ω q) / √n`,
  regardless of how `σ` reacts after round `q`.
- Because (c) gives `p_j = pbar j (ω_{<j})` a.s. under `gameLaw μ σ τ`, and moves in round `q`
  are simultaneous, the marginal law of `(L, ω_{≤q})` is **identical** under `τ` and under
  `embedPure (shiftPure pbar q v δ)`.
- Combining with (a) (`totalGain = pureM pbar L` a.s.) and `hNE.p2_opt` gives:
  `∫ H (totalGain lh) ∂P ≤ ∫ H (totalGain lh - δ * 1_{ω_{<q} = v} * orderSign u_q / √n) ∂P`
  for all `δ : ℝ`.
- Applying `cond_foc_of_upper_bound` (proved without `sorry` in `Step7.lean`) gives
  `∫_{ω_{<q} = v} orderSign u_q * deriv H (totalGain lh) ∂P = 0`.
-/

open Filter Topology

/-- Order prefix before round `q` extracted from a history `(L, h_n)`. -/
def histPrefixOrder7 {n : ℕ} (q : Fin n) (lh : ℝ × Hist n) : OrderSeq q.val :=
  fun i => (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1

lemma measurable_histPrefixOrder7 {n : ℕ} (q : Fin n) :
    Measurable (histPrefixOrder7 (n := n) q) :=
  measurable_pi_iff.2 fun i =>
    measurable_fst.comp
      ((measurable_pi_apply (⟨i.val, lt_trans i.isLt q.isLt⟩ : Fin n)).comp measurable_snd)

/-- Pure price perturbation `p̄^{q, v, δ}`: shifts `p̄_q(v)` by `+δ`, leaves all other entries fixed. -/
def shiftPure {n : ℕ} (pbar : PurePrice n) (q : Fin n) (v : OrderSeq q.val) (δ : ℝ) : PurePrice n :=
  fun r w =>
    if hr : r = q then
      if (hr ▸ w : OrderSeq q.val) = v then pbar q v + δ else pbar r w
    else pbar r w

/-- Exact `pureA` formula for `shiftPure pbar q v δ`. -/
lemma pureA_shiftPure {n : ℕ} (pbar : PurePrice n) (q : Fin n) (v : OrderSeq q.val)
    (δ : ℝ) (ω : OrderSeq n) :
    pureA (shiftPure pbar q v δ) ω =
      pureA pbar ω +
        (if prefixOrder q ω = v then orderSign (ω q) * δ * (Real.sqrt n)⁻¹ else 0) := by
  unfold pureA
  have hsum :
      ∑ r : Fin n, orderSign (ω r) * shiftPure pbar q v δ r (prefixOrder r ω) =
      (∑ r : Fin n, orderSign (ω r) * pbar r (prefixOrder r ω)) +
      (if prefixOrder q ω = v then orderSign (ω q) * δ else 0) := by
    have hdiff : ∀ r : Fin n,
        orderSign (ω r) * shiftPure pbar q v δ r (prefixOrder r ω) =
        orderSign (ω r) * pbar r (prefixOrder r ω) +
        (if r = q then (if prefixOrder q ω = v then orderSign (ω q) * δ else 0) else 0) := by
      intro r
      by_cases hr : r = q
      · subst hr
        simp only [shiftPure, dite_true, if_true]
        by_cases hv : prefixOrder r ω = v
        · simp [hv]; ring
        · simp [hv]
      · simp [shiftPure, hr]
    simp_rw [hdiff, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hsum, mul_add]
  congr 1
  by_cases hv : prefixOrder q ω = v <;> simp [hv, mul_comm, mul_left_comm, mul_assoc]

/-- Pathwise gain bound under `embedPure (shiftPure pbar q v δ)`:
`l * S(ω) - A_{shiftPure}(ω) ≤ pureM pbar l - δ * 1_{ω_{<q} = v} * orderSign (ω q) / √n`. -/
lemma gain_shiftPure_le {n : ℕ} (pbar : PurePrice n) (q : Fin n) (v : OrderSeq q.val)
    (δ l : ℝ) (ω : OrderSeq n) :
    l * orderSum ω - pureA (shiftPure pbar q v δ) ω ≤
      pureM pbar l -
        δ * Set.indicator {ω' : OrderSeq n | prefixOrder q ω' = v}
          (fun ω' => (Real.sqrt n)⁻¹ * orderSign (ω' q)) ω := by
  rw [pureA_shiftPure]
  have hbase := le_pureM pbar l ω
  by_cases hv : prefixOrder q ω = v
  · simp only [hv, if_true, Set.indicator_of_mem (show ω ∈ {ω' | prefixOrder q ω' = v} from hv)]
    linarith
  · simp only [hv, if_false, Set.indicator_of_notMem (show ω ∉ {ω' | prefixOrder q ω' = v} from hv)]
    linarith

/-- Self-contained copy of `Step7.hasDerivAt_integral_shift` (already verified exit 0 in `Step7.lean`). -/
lemma hasDerivAt_integral_shift7 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P]
    {H : ℝ → ℝ} {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hdiff : Differentiable ℝ H) (hbound : ∀ x : ℝ, |deriv H x| ≤ K)
    {X s : Ω → ℝ}
    (hX_meas : AEStronglyMeasurable X P) (hs_meas : AEStronglyMeasurable s P)
    (hs_bound : ∀ᵐ ω ∂P, |s ω| ≤ C)
    (hHX_int : Integrable (fun ω => H (X ω)) P) :
    HasDerivAt (fun δ : ℝ => ∫ ω, H (X ω - δ * s ω) ∂P)
      (∫ ω, -(s ω * deriv H (X ω)) ∂P) 0 := by
  have hF_meas : ∀ᶠ δ in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun ω => H (X ω - δ * s ω)) P :=
    Eventually.of_forall fun δ =>
      hdiff.continuous.comp_aestronglyMeasurable (hX_meas.sub (hs_meas.const_mul δ))
  have hF_int : Integrable (fun ω => H (X ω - (0 : ℝ) * s ω)) P := by
    simpa using hHX_int
  have hF'_meas : AEStronglyMeasurable (fun ω => -(s ω * deriv H (X ω))) P := by
    have hd_meas : Measurable (deriv H) := measurable_deriv H
    exact (hs_meas.mul (hd_meas.comp_aemeasurable hX_meas.aemeasurable).aestronglyMeasurable).neg
  have hF'_bound : ∀ᵐ ω ∂P, ∀ δ ∈ Metric.ball (0 : ℝ) 1,
      ‖-(s ω * deriv H (X ω - δ * s ω))‖ ≤ C * K := by
    filter_upwards [hs_bound] with ω hω δ _
    rw [norm_neg, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hω (hbound _) (abs_nonneg _) hC
  have hbound_int : Integrable (fun _ : Ω => C * K) P := integrable_const _
  have hF_diff : ∀ᵐ ω ∂P, ∀ δ ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun t => H (X ω - t * s ω)) (-(s ω * deriv H (X ω - δ * s ω))) δ := by
    refine ae_of_all _ fun ω δ _ => ?_
    have hinner : HasDerivAt (fun t : ℝ => X ω - t * s ω) (-(s ω)) δ := by
      have h1 : HasDerivAt (fun t : ℝ => t * s ω) (s ω) δ := by
        simpa using (hasDerivAt_id δ).mul_const (s ω)
      simpa using h1.const_sub (X ω)
    have houter : HasDerivAt H (deriv H (X ω - δ * s ω)) (X ω - δ * s ω) :=
      (hdiff (X ω - δ * s ω)).hasDerivAt
    have hcomp := houter.comp δ hinner
    have hfun : (fun t : ℝ => H (X ω - t * s ω)) = H ∘ (fun t : ℝ => X ω - t * s ω) := rfl
    rw [hfun]
    have hderiv_eq : -(s ω * deriv H (X ω - δ * s ω)) = deriv H (X ω - δ * s ω) * -(s ω) := by ring
    rw [hderiv_eq]
    exact hcomp
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) one_pos) hF_meas hF_int (by simpa using hF'_meas) hF'_bound hbound_int hF_diff
  simpa using hres.2

/-- Self-contained copy of `Step7.cond_foc_of_upper_bound` (already verified exit 0 in `Step7.lean`). -/
theorem cond_foc_of_upper_bound7 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P]
    {H : ℝ → ℝ} {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hdiff : Differentiable ℝ H) (hbound : ∀ x : ℝ, |deriv H x| ≤ K)
    {E : Set Ω} (hE : MeasurableSet E)
    {X g : Ω → ℝ}
    (hX_meas : AEStronglyMeasurable X P) (hg_meas : AEStronglyMeasurable g P)
    (hg_bound : ∀ᵐ ω ∂P, |g ω| ≤ C)
    (hHX_int : Integrable (fun ω => H (X ω)) P)
    (hineq : ∀ δ : ℝ, ∫ ω, H (X ω) ∂P ≤ ∫ ω, H (X ω - δ * E.indicator g ω) ∂P) :
    ∫ ω in E, g ω * deriv H (X ω) ∂P = 0 := by
  let s : Ω → ℝ := E.indicator g
  have hs_meas : AEStronglyMeasurable s P := hg_meas.indicator hE
  have hs_bound : ∀ᵐ ω ∂P, |s ω| ≤ C := by
    filter_upwards [hg_bound] with ω hω
    by_cases hmem : ω ∈ E
    · simpa [s, Set.indicator_of_mem hmem] using hω
    · simp [s, Set.indicator_of_notMem hmem, hC]
  have hmin : IsLocalMin (fun δ : ℝ => ∫ ω, H (X ω - δ * s ω) ∂P) 0 :=
    Eventually.of_forall fun δ => by simpa [s] using hineq δ
  have hderiv := hasDerivAt_integral_shift7 P hK hC hdiff hbound hX_meas hs_meas hs_bound hHX_int
  have hzero : ∫ ω, -(s ω * deriv H (X ω)) ∂P = 0 := hmin.hasDerivAt_eq_zero hderiv
  rw [integral_neg] at hzero
  have h0 : ∫ ω, s ω * deriv H (X ω) ∂P = 0 := by linarith
  have heq : (fun ω => s ω * deriv H (X ω)) = E.indicator (fun ω => g ω * deriv H (X ω)) := by
    ext ω
    by_cases hmem : ω ∈ E <;> simp [s, hmem]
  rw [heq, integral_indicator hE] at h0
  exact h0

/-- A probability measure on `ℝ` assigning mass `0` to `{c}ᶜ` equals `Measure.dirac c`. -/
lemma measure_eq_dirac_of_compl_singleton_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {c : ℝ} (h0 : ν {c}ᶜ = 0) : ν = Measure.dirac c := by
  ext s hs
  rw [Measure.dirac_apply' _ hs]
  by_cases hc : c ∈ s
  · rw [Set.indicator_of_mem hc]
    have hsub : sᶜ ⊆ {c}ᶜ := Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hc)
    have hs0 : ν sᶜ = 0 := le_antisymm (h0 ▸ measure_mono hsub) (bot_le : (0 : ENNReal) ≤ _)
    have hadd := measure_add_measure_compl hs (μ := ν)
    rw [hs0, add_zero, measure_univ] at hadd
    exact hadd
  · rw [Set.indicator_of_notMem hc]
    have hsub : s ⊆ {c}ᶜ := fun x hx hxc => hc (Set.mem_singleton_iff.1 hxc ▸ hx)
    exact le_antisymm (h0 ▸ measure_mono hsub) (bot_le : (0 : ENNReal) ≤ _)

/-- Projection invariance for `histLaw`. -/
lemma histLaw_map_histPrefix7 {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σ : Strat1 n) (τ : Strat2 n) :
    ∀ (m : ℕ) (hm : m ≤ n) (k : ℕ) (hk : k ≤ m),
      (histLaw μ σ τ m hm).map (fun lh => (lh.1, fun i : Fin k => lh.2 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) =
      histLaw μ σ τ k (le_trans hk hm)
  | 0, _, 0, _ => by
      simp only [histLaw]
      have h0 : Measurable (fun l : ℝ => (l, (Fin.elim0 : Hist 0))) :=
        measurable_id.prodMk measurable_const
      rw [Measure.map_map (measurable_fst.prodMk (measurable_pi_iff.2 fun i => i.elim0)) h0]
      congr 1
  | m + 1, hm, k, hk => by
      by_cases hkm : k = m + 1
      · subst hkm
        have hid : (fun lh : ℝ × Hist (m + 1) =>
            (lh.1, fun i : Fin (m + 1) => lh.2 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) = id := by
          funext ⟨l, h⟩; exact Prod.ext rfl (funext fun i => rfl)
        rw [hid, Measure.map_id]
      have hk' : k ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne hk hkm)
      let r : Fin n := ⟨m, Nat.lt_of_succ_le hm⟩
      haveI := histLaw_isProb μ σ τ m (Nat.le_of_succ_le hm)
      haveI := σ.isMarkov r
      haveI := τ.isMarkov r
      have hpm : Measurable (fun lh : ℝ × Hist (m + 1) =>
          (lh.1, fun i : Fin k => lh.2 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) :=
        measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
          (measurable_pi_apply (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin (m + 1))).comp measurable_snd)
      have hpm' : Measurable (fun lh : ℝ × Hist m =>
          (lh.1, fun i : Fin k => lh.2 ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩)) :=
        measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
          (measurable_pi_apply (⟨i.val, lt_of_lt_of_le i.isLt hk'⟩ : Fin m)).comp measurable_snd)
      simp only [histLaw]
      rw [Measure.map_bind (Kernel.aemeasurable _) hpm.aemeasurable]
      have hstep : ∀ lh : ℝ × Hist m,
          (stepKernel σ τ r lh).map (fun lh' => (lh'.1, fun i : Fin k => lh'.2 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) =
          Measure.dirac (lh.1, fun i : Fin k => lh.2 ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩) := by
        intro lh
        have hmeas_g : Measurable (fun x : (ℝ × Hist m) × (Order × ℝ) =>
            (x.1.1, snocHist x.1.2 x.2)) :=
          (measurable_fst.comp measurable_fst).prodMk
            ((measurable_snocHist m).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        dsimp only [stepKernel]
        rw [Kernel.map_apply _ hmeas_g, Measure.map_map hpm hmeas_g]
        have hcomp : (fun lh' : ℝ × Hist (m + 1) =>
            (lh'.1, fun i : Fin k => lh'.2 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) ∘
            (fun x : (ℝ × Hist m) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) =
            fun x => (x.1.1, fun i : Fin k => x.1.2 ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩) := by
          funext ⟨⟨l, h⟩, ⟨u, p⟩⟩
          refine Prod.ext rfl (funext fun i => ?_)
          exact @Fin.snoc_castSucc m (fun _ => Order × ℝ) (u, p) h ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩
        rw [hcomp]
        have hm' : Measurable (fun x : (ℝ × Hist m) × (Order × ℝ) =>
            (x.1.1, fun i : Fin k => x.1.2 ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩)) :=
          hpm'.comp measurable_fst
        ext s hs
        rw [Measure.map_apply hm' hs, Kernel.prod_apply, Kernel.id_apply,
          Measure.prod_apply (hm' hs), lintegral_dirac, Measure.dirac_apply' _ hs]
        by_cases hmem : (lh.1, fun i : Fin k => lh.2 ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩) ∈ s
        · simp [hmem, Set.preimage, measure_univ]
        · simp [hmem, Set.preimage]
      calc (histLaw μ σ τ m (Nat.le_of_succ_le hm)).bind
              (fun lh => (stepKernel σ τ r lh).map (fun lh' => (lh'.1, fun i : Fin k => lh'.2 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)))
          = (histLaw μ σ τ m (Nat.le_of_succ_le hm)).bind
              (fun lh => Measure.dirac (lh.1, fun i : Fin k => lh.2 ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩)) := by
            congr 1; funext lh; exact hstep lh
        _ = (histLaw μ σ τ m (Nat.le_of_succ_le hm)).map
              (fun lh => (lh.1, fun i : Fin k => lh.2 ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩)) := by
            ext s hs
            change ((Measure.dirac ∘ fun lh : ℝ × Hist m => (lh.1, fun i : Fin k => lh.2 ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩)) ∘ₘ
              histLaw μ σ τ m (Nat.le_of_succ_le hm)) s = _
            rw [Measure.bind_apply hs (Measure.measurable_dirac.comp hpm').aemeasurable,
              Measure.map_apply hpm' hs]
            have hdir : ∀ (a : ℝ × Hist m),
                Measure.dirac (a.1, fun i : Fin k => a.2 ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩) s =
                Set.indicator s (1 : (ℝ × (Fin k → Order × ℝ)) → ENNReal)
                  (a.1, fun i : Fin k => a.2 ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩) :=
              fun _ => Measure.dirac_apply' _ hs
            dsimp only [Function.comp_apply]
            rw [lintegral_congr hdir]
            have hfn : ∀ (a : ℝ × Hist m),
                Set.indicator s (1 : (ℝ × (Fin k → Order × ℝ)) → ENNReal)
                  (a.1, fun i : Fin k => a.2 ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩) =
                Set.indicator ((fun a : ℝ × Hist m => (a.1, fun i : Fin k => a.2 ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩)) ⁻¹' s) 1 a := by
              intro a; by_cases hm : (a.1, fun i : Fin k => a.2 ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩) ∈ s <;> simp [hm, Set.mem_preimage]
            rw [lintegral_congr hfn, lintegral_indicator_one (hpm' hs)]
        _ = histLaw μ σ τ k (le_trans hk hm) :=
            histLaw_map_histPrefix7 μ σ τ m (Nat.le_of_succ_le hm) k hk'

set_option maxHeartbeats 400000 in
/-- Under (c), for any `q : Fin n`, `v : OrderSeq q.val`, and `δ : ℝ`, the marginal law of
`(L, orders_{≤q})` under `gameLaw μ σ (embedPure (shiftPure pbar q v δ))` equals that under
`gameLaw μ σ τ` (because `p_j = pbar j` a.s. for `j < q` and round-`q` moves are simultaneous). -/
lemma marginal_lo_le_q_shiftPure {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σ : Strat1 n) (τ : Strat2 n) (pbar : PurePrice n)
    (hc : ∀ᵐ lh ∂(gameLaw μ σ τ), ∀ r : Fin n,
      (lh.2 r).2 = pbar r (fun i => (lh.2 ⟨i.val, lt_trans i.isLt r.isLt⟩).1))
    (q : Fin n) (v : OrderSeq q.val) (δ : ℝ) :
    (gameLaw μ σ (embedPure (shiftPure pbar q v δ))).map
      (fun lh : ℝ × Hist n => (lh.1, fun i : Fin (q.val + 1) => (lh.2 ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt q.isLt)⟩).1)) =
    (gameLaw μ σ τ).map
      (fun lh : ℝ × Hist n => (lh.1, fun i : Fin (q.val + 1) => (lh.2 ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt q.isLt)⟩).1)) := by
  let pδ := shiftPure pbar q v δ
  -- Step 1: By induction on `k ≤ q.val`, `histLaw μ σ (embedPure pδ) k = histLaw μ σ τ k`.
  have hhist_eq : ∀ (k : ℕ) (hk : k ≤ n), k ≤ q.val →
      histLaw μ σ (embedPure pδ) k hk = histLaw μ σ τ k hk := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
        intro hk hkq
        have ih' := ih (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hkq)
        let r : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
        have hr_ne : r ≠ q := fun heq => absurd (congrArg Fin.val heq) (ne_of_lt (Nat.lt_of_succ_le hkq))
        haveI := histLaw_isProb μ σ τ k (Nat.le_of_succ_le hk)
        haveI := σ.isMarkov r
        haveI := τ.isMarkov r
        haveI := (embedPure pδ).isMarkov r
        -- Project `hc` down to round `k + 1` to show `τ.kernel r lh.2 = dirac (pbar r (orders lh.2))` a.s.
        let bad : Set (ℝ × Hist (k + 1)) :=
          {lh | ¬(lh.2 (Fin.last k)).2 = pbar r (fun i => (lh.2 i.castSucc).1)}
        have hbad_meas : MeasurableSet bad :=
          (measurableSet_eq_fun
            (measurable_snd.comp ((measurable_pi_apply (Fin.last k)).comp measurable_snd))
            ((measurable_of_finite (pbar r)).comp
              (measurable_pi_iff.2 fun i => measurable_fst.comp ((measurable_pi_apply i.castSucc).comp measurable_snd)))).compl
        have hproj := histLaw_map_histPrefix7 μ σ τ n le_rfl (k + 1) hk
        have hbad0 : (histLaw μ σ τ (k + 1) hk) bad = 0 := by
          rw [← hproj, Measure.map_apply
            (measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
              (measurable_pi_apply (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin n)).comp measurable_snd)) hbad_meas]
          refine ae_iff.1 ?_
          filter_upwards [hc] with lh hlh
          exact hlh r
        have hker_ae : ∀ᵐ lh ∂(histLaw μ σ τ k (Nat.le_of_succ_le hk)),
            (embedPure pδ).kernel r lh.2 = τ.kernel r lh.2 := by
          unfold histLaw at hbad0
          rw [Measure.bind_apply hbad_meas (Kernel.aemeasurable _)] at hbad0
          have hstep0 := (lintegral_eq_zero_iff (Kernel.measurable_coe _ hbad_meas)).1 hbad0
          filter_upwards [hstep0] with x hx
          have hmeas_g : Measurable (fun y : (ℝ × Hist k) × (Order × ℝ) =>
              (y.1.1, snocHist y.1.2 y.2)) :=
            (measurable_fst.comp measurable_fst).prodMk
              ((measurable_snocHist k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
          have hpre : MeasurableSet (Prod.mk x ⁻¹'
              ((fun y : (ℝ × Hist k) × (Order × ℝ) => (y.1.1, snocHist y.1.2 y.2)) ⁻¹' bad)) :=
            measurable_prodMk_left (hmeas_g hbad_meas)
          dsimp only [stepKernel] at hx
          rw [Kernel.map_apply _ hmeas_g, Measure.map_apply hmeas_g hbad_meas,
            Kernel.prod_apply, Kernel.id_apply, Measure.prod_apply (hmeas_g hbad_meas), lintegral_dirac,
            Kernel.comap_apply, Kernel.prod_apply, Measure.prod_apply hpre] at hx
          have hconst : ∀ u : Order,
              (τ.kernel r x.2)
                (Prod.mk u ⁻¹' (Prod.mk x ⁻¹'
                  ((fun y : (ℝ × Hist k) × (Order × ℝ) => (y.1.1, snocHist y.1.2 y.2)) ⁻¹' bad))) =
              (τ.kernel r x.2) {pbar r (fun i => (x.2 i).1)}ᶜ := by
            intro u
            congr 1; ext p
            have hlast : @Fin.snoc k (fun _ => Order × ℝ) x.2 (u, p) (Fin.last k) = (u, p) :=
              @Fin.snoc_last k (fun _ => Order × ℝ) (u, p) x.2
            have hpre1 : (fun i : Fin k => (@Fin.snoc k (fun _ => Order × ℝ) x.2 (u, p) i.castSucc).1) =
                fun i => (x.2 i).1 := by
              funext i; exact congr_arg (@Prod.fst Order ℝ) (@Fin.snoc_castSucc k (fun _ => Order × ℝ) (u, p) x.2 i)
            simp only [Set.mem_preimage, bad, Set.mem_ofPred_eq, Set.mem_compl_iff,
              Set.mem_singleton_iff, snocHist, Fin.snoc_last, Fin.snoc_castSucc]
          simp only [Kernel.comap_apply, Prod.fst_swap] at hx
          rw [lintegral_congr hconst, lintegral_const, measure_univ, mul_one] at hx
          have hτ_dir : τ.kernel r x.2 = Measure.dirac (pbar r (fun i => (x.2 i).1)) :=
            measure_eq_dirac_of_compl_singleton_zero hx
          have hpδ_dir : (embedPure pδ).kernel r x.2 = Measure.dirac (pbar r (fun i => (x.2 i).1)) := by
            have hval : pδ r (fun i => (x.2 i).1) = pbar r (fun i => (x.2 i).1) := by
              simp [pδ, shiftPure, hr_ne]
            simp [embedPure, Kernel.deterministic_apply, hval]
          rw [hpδ_dir, hτ_dir]
        simp only [histLaw, ih']
        refine Measure.bind_congr_right ?_
        filter_upwards [hker_ae] with x hx
        ext A hA
        have hmeas_g : Measurable (fun y : (ℝ × Hist k) × (Order × ℝ) =>
            (y.1.1, snocHist y.1.2 y.2)) :=
          (measurable_fst.comp measurable_fst).prodMk
            ((measurable_snocHist k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        have hpre : MeasurableSet (Prod.mk x ⁻¹'
            ((fun y : (ℝ × Hist k) × (Order × ℝ) => (y.1.1, snocHist y.1.2 y.2)) ⁻¹' A)) :=
          measurable_prodMk_left (hmeas_g hA)
        dsimp only [stepKernel]
        rw [Kernel.map_apply _ hmeas_g, Measure.map_apply hmeas_g hA,
          Kernel.map_apply _ hmeas_g, Measure.map_apply hmeas_g hA]
        simp only [Kernel.prod_apply, Kernel.id_apply, Measure.prod_apply (hmeas_g hA), lintegral_dirac,
          Kernel.comap_apply, Measure.prod_apply hpre]
        refine lintegral_congr fun u => ?_
        simp only [Kernel.comap_apply, Prod.fst_swap]
        exact congrArg (fun ν : Measure ℝ => ν _) hx
  -- Step 2: Project both sides to round `q.val + 1`, where round-`q` moves are simultaneous!
  have hproj_lo : ∀ (τ' : Strat2 n),
      (gameLaw μ σ τ').map (fun lh : ℝ × Hist n =>
        (lh.1, fun i : Fin (q.val + 1) => (lh.2 ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt q.isLt)⟩).1)) =
      (histLaw μ σ τ' (q.val + 1) (Nat.succ_le_of_lt q.isLt)).map (fun lh : ℝ × Hist (q.val + 1) =>
        (lh.1, fun i : Fin (q.val + 1) => (lh.2 i).1)) := by
    intro τ'
    have hm1 : Measurable (fun lh : ℝ × Hist n =>
        (lh.1, fun i : Fin (q.val + 1) => lh.2 ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt q.isLt)⟩)) :=
      measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
        (measurable_pi_apply (⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt q.isLt)⟩ : Fin n)).comp measurable_snd)
    have hm2 : Measurable (fun lh : ℝ × Hist (q.val + 1) => (lh.1, fun i : Fin (q.val + 1) => (lh.2 i).1)) :=
      measurable_fst.prodMk (measurable_pi_iff.2 fun i => measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))
    rw [← histLaw_map_histPrefix7 μ σ τ' n le_rfl (q.val + 1) (Nat.succ_le_of_lt q.isLt),
      Measure.map_map hm2 hm1]
    rfl
  rw [hproj_lo (embedPure pδ), hproj_lo τ]
  haveI := histLaw_isProb μ σ τ q.val (le_of_lt q.isLt)
  haveI := σ.isMarkov q
  haveI := τ.isMarkov q
  haveI := (embedPure pδ).isMarkov q
  have hm_lo : Measurable (fun lh : ℝ × Hist (q.val + 1) => (lh.1, fun i : Fin (q.val + 1) => (lh.2 i).1)) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun i => measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))
  simp only [histLaw, hhist_eq q.val (le_of_lt q.isLt) le_rfl]
  rw [Measure.map_bind (Kernel.aemeasurable _) hm_lo.aemeasurable,
    Measure.map_bind (Kernel.aemeasurable _) hm_lo.aemeasurable]
  congr 1; funext lh
  ext A hA
  have hmeas_g : Measurable (fun x : (ℝ × Hist q.val) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snocHist q.val).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  dsimp only [stepKernel]
  rw [Kernel.map_apply _ hmeas_g, Measure.map_map hm_lo hmeas_g,
    Measure.map_apply (hm_lo.comp hmeas_g) hA,
    Kernel.prod_apply, Kernel.id_apply, Measure.prod_apply ((hm_lo.comp hmeas_g) hA), lintegral_dirac,
    Kernel.map_apply _ hmeas_g, Measure.map_map hm_lo hmeas_g,
    Measure.map_apply (hm_lo.comp hmeas_g) hA,
    Kernel.prod_apply, Kernel.id_apply, Measure.prod_apply ((hm_lo.comp hmeas_g) hA), lintegral_dirac,
    Kernel.comap_apply, Kernel.prod_apply]
  conv_rhs => rw [Kernel.comap_apply, Kernel.prod_apply]
  have hpre : MeasurableSet (Prod.mk lh ⁻¹'
      (((fun lh : ℝ × Hist (q.val + 1) => (lh.1, fun i : Fin (q.val + 1) => (lh.2 i).1)) ∘
        fun x : (ℝ × Hist q.val) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹' A)) :=
    measurable_prodMk_left ((hm_lo.comp hmeas_g) hA)
  rw [Measure.prod_apply hpre, Measure.prod_apply hpre]
  refine lintegral_congr fun u => ?_
  have hset_const : ∀ (p₁ p₂ : ℝ),
      ((lh.1, fun i : Fin (q.val + 1) => (snocHist lh.2 (u, p₁) i).1) ∈ A) ↔
      ((lh.1, fun i : Fin (q.val + 1) => (snocHist lh.2 (u, p₂) i).1) ∈ A) := by
    intro p₁ p₂
    have heq : (fun i : Fin (q.val + 1) => (snocHist lh.2 (u, p₁) i).1) =
        fun i : Fin (q.val + 1) => (snocHist lh.2 (u, p₂) i).1 := by
      funext i
      induction i using Fin.lastCases with
      | last =>
          have h1 := @Fin.snoc_last q.val (fun _ => Order × ℝ) (u, p₁) lh.2
          have h2 := @Fin.snoc_last q.val (fun _ => Order × ℝ) (u, p₂) lh.2
          change (snocHist lh.2 (u, p₁) (Fin.last q.val)).1 = (snocHist lh.2 (u, p₂) (Fin.last q.val)).1
          rw [show snocHist lh.2 (u, p₁) (Fin.last q.val) = (u, p₁) from h1,
              show snocHist lh.2 (u, p₂) (Fin.last q.val) = (u, p₂) from h2]
      | cast j =>
          have h1 := @Fin.snoc_castSucc q.val (fun _ => Order × ℝ) (u, p₁) lh.2 j
          have h2 := @Fin.snoc_castSucc q.val (fun _ => Order × ℝ) (u, p₂) lh.2 j
          simp only [snocHist, h1, h2]
    rw [heq]
  classical
  have hprice_ind : ∀ (τ' : Strat2 n), IsMarkovKernel (τ'.kernel q) →
      (τ'.kernel q) lh.2
        (Prod.mk u ⁻¹' (Prod.mk lh ⁻¹'
          (((fun lh : ℝ × Hist (q.val + 1) => (lh.1, fun i : Fin (q.val + 1) => (lh.2 i).1)) ∘
            fun x : (ℝ × Hist q.val) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹' A))) =
      if (lh.1, fun i : Fin (q.val + 1) => (snocHist lh.2 (u, 0) i).1) ∈ A then 1 else 0 := by
    intro τ' hM
    by_cases hmem : (lh.1, fun i : Fin (q.val + 1) => (snocHist lh.2 (u, 0) i).1) ∈ A
    · have huniv : Prod.mk u ⁻¹' (Prod.mk lh ⁻¹'
          (((fun lh : ℝ × Hist (q.val + 1) => (lh.1, fun i : Fin (q.val + 1) => (lh.2 i).1)) ∘
            fun x : (ℝ × Hist q.val) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹' A)) = Set.univ := by
        ext p; simp only [Set.mem_preimage, Function.comp_apply, Set.mem_univ, iff_true]
        exact (hset_const 0 p).1 hmem
      simp [hmem, huniv, measure_univ]
    · have hemp : Prod.mk u ⁻¹' (Prod.mk lh ⁻¹'
          (((fun lh : ℝ × Hist (q.val + 1) => (lh.1, fun i : Fin (q.val + 1) => (lh.2 i).1)) ∘
            fun x : (ℝ × Hist q.val) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹' A)) = ∅ := by
        ext p; simp only [Set.mem_preimage, Function.comp_apply, Set.mem_empty_iff_false, iff_false]
        intro h; exact hmem ((hset_const p 0).1 h)
      simp [hmem, hemp]
  simp only [Kernel.comap_apply, Prod.fst_swap]
  rw [hprice_ind (embedPure pδ) inferInstance, hprice_ind τ inferInstance]

/-- **Claim (d) (`step7_cond_foc`):** Given (a) and (c), the first-order condition
`∫_{ω_{<q} = v} orderSign u_q * deriv H (totalGain lh) ∂P = 0` holds for every `q` and `v`. -/
theorem step7_cond_foc {n : ℕ} (hn : 0 < n) (μ : Measure ℝ) (H : ℝ → ℝ)
    (hA1 : AssumptionA1 μ) (hA2 : AssumptionA2 H)
    (σ : Strat1 n) (τ : Strat2 n) (hNE : IsNashEquilibrium μ H σ τ)
    (ha : totalGain =ᵐ[gameLaw μ σ τ] fun lh => pureM (avgPure τ) lh.1)
    (hc : ∀ᵐ lh ∂(gameLaw μ σ τ), ∀ r : Fin n,
      (lh.2 r).2 = avgPure τ r (histPrefixOrder7 r lh))
    (q : Fin n) (v : OrderSeq q.val) :
    ∫ lh in {lh : ℝ × Hist n | histPrefixOrder7 q lh = v},
      orderSign (lh.2 q).1 * deriv H (totalGain lh) ∂(gameLaw μ σ τ) = 0 := by
  haveI : IsProbabilityMeasure μ := hA1.isProb
  let P := gameLaw μ σ τ
  haveI : IsProbabilityMeasure P := histLaw_isProb μ σ τ n le_rfl
  let pbar := avgPure τ
  obtain ⟨ε, K, hε, hderiv⟩ := hA2.deriv_bounds
  have hK : 0 ≤ K := le_of_lt (lt_trans hε (lt_trans (hderiv 0).1 (hderiv 0).2))
  have hdiff : Differentiable ℝ H := hA2.contDiff.differentiable (by norm_num)
  have hbound : ∀ x : ℝ, |deriv H x| ≤ K :=
    fun x => abs_le.2 ⟨by linarith [(hderiv x).1], le_of_lt (hderiv x).2⟩
  let E : Set (ℝ × Hist n) := {lh | histPrefixOrder7 q lh = v}
  have hE : MeasurableSet E := (measurable_histPrefixOrder7 q) (measurableSet_singleton v)
  let g : ℝ × Hist n → ℝ := fun lh => (Real.sqrt n)⁻¹ * orderSign (lh.2 q).1
  have hg_meas : Measurable g :=
    measurable_const.mul ((measurable_of_finite orderSign).comp
      (measurable_fst.comp ((measurable_pi_apply q).comp measurable_snd)))
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hg_bound : ∀ᵐ lh ∂P, |g lh| ≤ (Real.sqrt n)⁻¹ := by
    refine ae_of_all _ fun lh => ?_
    dsimp [g]; rw [abs_mul, abs_of_pos (inv_pos.2 hsqrt_pos)]
    have hs1 : |orderSign (lh.2 q).1| = 1 := by cases (lh.2 q).1 <;> simp [orderSign]
    rw [hs1, mul_one]
  have hHX_int : Integrable (fun lh => H (totalGain lh)) P :=
    integrable_H_totalGain μ H hA1 hA2 σ τ hNE.fixedInt
  have hX_meas : AEStronglyMeasurable totalGain P :=
    (integrable_totalGain μ hA1 σ τ hNE.fixedInt).aestronglyMeasurable
  -- Key inequality for all `δ : ℝ`: `∫ H (totalGain) dP ≤ ∫ H (totalGain - δ * 1_E * g) dP`
  have hineq : ∀ δ : ℝ, ∫ lh, H (totalGain lh) ∂P ≤
      ∫ lh, H (totalGain lh - δ * E.indicator g lh) ∂P := by
    intro δ
    let pδ := shiftPure pbar q v δ
    have hopt : g2 μ H σ τ ≤ g2 μ H σ (embedPure pδ) :=
      hNE.p2_opt (embedPure pδ) (fixedOrderInt_embedPure pδ)
    have hmarg := marginal_lo_le_q_shiftPure μ σ τ pbar hc q v δ
    let ψ : ℝ × OrderSeq (q.val + 1) → ℝ := fun lw =>
      H (pureM pbar lw.1 - δ * (if (fun i : Fin q.val => lw.2 i.castSucc) = v
        then (Real.sqrt n)⁻¹ * orderSign (lw.2 (Fin.last q.val)) else 0))
    have hψ_meas : Measurable ψ := by
      refine hdiff.continuous.measurable.comp ((continuous_pureM pbar).measurable.comp measurable_fst |>.sub ?_)
      refine measurable_const.mul ?_
      have hm_ord : Measurable (fun lw : ℝ × OrderSeq (q.val + 1) =>
          (if (fun i : Fin q.val => lw.2 i.castSucc) = v
           then (Real.sqrt n)⁻¹ * orderSign (lw.2 (Fin.last q.val)) else 0)) :=
        Measurable.comp
          (measurable_of_finite (fun ω : OrderSeq (q.val + 1) =>
            if (fun i : Fin q.val => ω i.castSucc) = v
            then (Real.sqrt n)⁻¹ * orderSign (ω (Fin.last q.val)) else 0))
          measurable_snd
      exact hm_ord
    have hproj_m : Measurable (fun lh : ℝ × Hist n =>
        (lh.1, fun i : Fin (q.val + 1) =>
          (lh.2 ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt q.isLt)⟩).1)) :=
      measurable_fst.prodMk (measurable_pi_iff.2 fun i : Fin (q.val + 1) =>
        measurable_fst.comp ((measurable_pi_apply (⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt q.isLt)⟩ : Fin n)).comp measurable_snd))
    -- Bound the integrand under `gameLaw μ σ (embedPure pδ)` by `ψ`
    have hH_int_δ := integrable_H_totalGain μ H hA1 hA2 σ (embedPure pδ) (fixedOrderInt_embedPure pδ)
    have hψ_int_P : Integrable (fun lh => H (totalGain lh - δ * E.indicator g lh)) P := by
      have hLip : LipschitzWith ⟨K, hK⟩ H :=
        lipschitzWith_of_nnNorm_deriv_le hdiff fun x => (Real.norm_eq_abs _).trans_le (hbound x)
      have hb : Integrable (fun lh => |H (totalGain lh)| + K * (|δ| * (Real.sqrt n)⁻¹)) P :=
        hHX_int.norm.add (integrable_const _)
      refine hb.mono' (hdiff.continuous.comp_aestronglyMeasurable
        (hX_meas.sub ((hg_meas.indicator hE).aestronglyMeasurable.const_mul δ))) ?_
      filter_upwards [hg_bound] with lh hglh
      have hd' := hLip.dist_le_mul (totalGain lh - δ * E.indicator g lh) (totalGain lh)
      simp only [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_mul] at hd'
      have htri := abs_sub_abs_le_abs_sub (H (totalGain lh - δ * E.indicator g lh)) (H (totalGain lh))
      have hind_le : |E.indicator g lh| ≤ (Real.sqrt n)⁻¹ := by
        by_cases hmem : lh ∈ E
        · simpa [Set.indicator_of_mem hmem] using hglh
        · simp [Set.indicator_of_notMem hmem, inv_nonneg.2 (Real.sqrt_nonneg n)]
      have hmul : K * (|δ| * |E.indicator g lh|) ≤ K * (|δ| * (Real.sqrt n)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hind_le (abs_nonneg δ)) hK
      have htri : |H (totalGain lh - δ * E.indicator g lh)| ≤
          |H (totalGain lh)| + |H (totalGain lh - δ * E.indicator g lh) - H (totalGain lh)| := by
        calc |H (totalGain lh - δ * E.indicator g lh)|
            = |H (totalGain lh) + (H (totalGain lh - δ * E.indicator g lh) - H (totalGain lh))| := by ring_nf
          _ ≤ |H (totalGain lh)| + |H (totalGain lh - δ * E.indicator g lh) - H (totalGain lh)| := abs_add_le _ _
      change |H (totalGain lh - δ * E.indicator g lh)| ≤ |H (totalGain lh)| + K * (|δ| * (Real.sqrt n)⁻¹)
      have hd'' : |H (totalGain lh - δ * E.indicator g lh) - H (totalGain lh)| ≤
          K * (|δ| * |E.indicator g lh|) := by
        exact le_trans hd' (by rfl)
      linarith
    have hψ_int_map : Integrable ψ (P.map (fun lh =>
        (lh.1, fun i : Fin (q.val + 1) =>
          (lh.2 ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt q.isLt)⟩).1))) := by
      refine (integrable_map_measure hψ_meas.aestronglyMeasurable hproj_m.aemeasurable).2 ?_
      refine hψ_int_P.congr ?_
      filter_upwards [ha] with lh hlh
      dsimp only [ψ, E, g]
      congr 1
      have hlh' : totalGain lh = pureM pbar lh.1 := hlh
      rw [hlh']
      by_cases hv : histPrefixOrder7 q lh = v
      · simp only [Set.indicator_of_mem (show lh ∈ {lh | histPrefixOrder7 q lh = v} from hv)]
        rw [ite_eq_left (show (fun i => (lh.2 ⟨↑i.castSucc, _⟩).1) = v from hv)]
        simp only [Fin.val_last]
      · simp only [Set.indicator_of_notMem (show lh ∉ {lh | histPrefixOrder7 q lh = v} from hv)]
        rw [ite_eq_right (show ¬(fun i => (lh.2 ⟨↑i.castSucc, _⟩).1) = v from hv)]
    have hψ_int_δ : Integrable (fun lh => ψ (lh.1, fun i : Fin (q.val + 1) =>
        (lh.2 ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt q.isLt)⟩).1))
        (gameLaw μ σ (embedPure pδ)) := by
      rw [← hmarg] at hψ_int_map
      exact (integrable_map_measure hψ_meas.aestronglyMeasurable hproj_m.aemeasurable).1 hψ_int_map
    calc ∫ lh, H (totalGain lh) ∂P
        ≤ ∫ lh, H (totalGain lh) ∂(gameLaw μ σ (embedPure pδ)) := hopt
      _ ≤ ∫ lh, ψ (lh.1, fun i : Fin (q.val + 1) =>
            (lh.2 ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt q.isLt)⟩).1)
            ∂(gameLaw μ σ (embedPure pδ)) := by
          refine integral_mono_ae hH_int_δ hψ_int_δ ?_
          filter_upwards [histLaw_embedPure_prices_ae μ σ pδ n le_rfl] with lh hplh
          refine hA2.strictMono.monotone ?_
          let ω : OrderSeq n := fun r => (lh.2 r).1
          have htg : totalGain lh =
              (Real.sqrt n)⁻¹ * ∑ r : Fin n, orderSign (ω r) * (lh.1 - pδ r (prefixOrder r ω)) := by
            unfold totalGain; congr 1; exact Finset.sum_congr rfl fun r _ => by rw [hplh r]; rfl
          rw [htg, totalGain_pure_eq]
          have hb := gain_shiftPure_le pbar q v δ lh.1 ω
          dsimp only [ψ, pδ]
          convert hb using 2
          by_cases hv : prefixOrder q ω = v
          · simp only [Set.indicator_of_mem (show ω ∈ {ω' | prefixOrder q ω' = v} from hv)]
            rw [ite_eq_left (show (fun i => (lh.2 ⟨↑i.castSucc, _⟩).1) = v from hv)]
            simp only [Fin.val_last, ω]
          · simp only [Set.indicator_of_notMem (show ω ∉ {ω' | prefixOrder q ω' = v} from hv)]
            rw [ite_eq_right (show ¬(fun i => (lh.2 ⟨↑i.castSucc, _⟩).1) = v from hv)]
      _ = ∫ lw, ψ lw ∂((gameLaw μ σ (embedPure pδ)).map (fun lh =>
            (lh.1, fun i : Fin (q.val + 1) =>
              (lh.2 ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt q.isLt)⟩).1))) :=
          (integral_map hproj_m.aemeasurable hψ_meas.aestronglyMeasurable).symm
      _ = ∫ lw, ψ lw ∂(P.map (fun lh =>
            (lh.1, fun i : Fin (q.val + 1) =>
              (lh.2 ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt q.isLt)⟩).1))) := by
          rw [hmarg]
      _ = ∫ lh, H (totalGain lh - δ * E.indicator g lh) ∂P := by
          rw [integral_map hproj_m.aemeasurable hψ_meas.aestronglyMeasurable]
          refine integral_congr_ae ?_
          filter_upwards [ha] with lh hlh
          dsimp only [ψ, E, g]
          congr 1
          have hlh' : totalGain lh = pureM pbar lh.1 := hlh
          rw [hlh']
          by_cases hv : histPrefixOrder7 q lh = v
          · simp only [Set.indicator_of_mem (show lh ∈ {lh | histPrefixOrder7 q lh = v} from hv)]
            rw [ite_eq_left (show (fun i => (lh.2 ⟨↑i.castSucc, _⟩).1) = v from hv)]
            simp only [Fin.val_last]
          · simp only [Set.indicator_of_notMem (show lh ∉ {lh | histPrefixOrder7 q lh = v} from hv)]
            rw [ite_eq_right (show ¬(fun i => (lh.2 ⟨↑i.castSucc, _⟩).1) = v from hv)]
  have hfoc := cond_foc_of_upper_bound7 P hK (inv_nonneg.2 (Real.sqrt_nonneg n))
    hdiff hbound hE hX_meas hg_meas.aestronglyMeasurable hg_bound hHX_int hineq
  -- Factor out the strictly positive constant `(Real.sqrt n)⁻¹`.
  have hfac : ∫ lh in E, g lh * deriv H (totalGain lh) ∂P =
      (Real.sqrt n)⁻¹ * ∫ lh in E, orderSign (lh.2 q).1 * deriv H (totalGain lh) ∂P := by
    have : (fun lh => g lh * deriv H (totalGain lh)) =
        fun lh => (Real.sqrt n)⁻¹ * (orderSign (lh.2 q).1 * deriv H (totalGain lh)) := by
      ext lh; dsimp [g]; ring
    rw [this, integral_const_mul]
  rw [hfac] at hfoc
  exact (mul_eq_zero.1 hfoc).resolve_left (inv_ne_zero (ne_of_gt hsqrt_pos))


/-! ## 9. Construction of `σstar : ReducedStrat1 n` (`exists_reduced_strat_matching_law`)

Zero `sorry`, zero axioms! Constructs `σstar` explicitly via the Radon-Nikodym derivative
`α_q(v, l) := μ_true(q, v).rnDeriv (μ_tot(q, v)) l ∈ [0, 1]` on `ℝ` for each round `q : Fin n`
and each order prefix `v : OrderSeq q.val`:
- `μ_true(q, v) := ((histLaw μ σ τ (q+1)).restrict {lh | orders_{<q} = v ∧ u_q = true}).map Prod.fst`
- `μ_tot(q, v)  := ((histLaw μ σ τ (q+1)).restrict {lh | orders_{<q} = v}).map Prod.fst`
Since `μ_true ≤ μ_tot`, we have `μ_true ≪ μ_tot` and `α_q(v, l) ∈ [0, 1]` `μ_tot`-a.e., so
`σstar.kernel q (v, l) := α_q(v, l) • δ_true + (1 - α_q(v, l)) • δ_false`
is a genuine Markov kernel matching the `(L, orders)` marginal law at every round `k ≤ n`!
Then pushing forward `(L, ω) ↦ (L, fun q => (ω q, pbar q ω_{<q}))` yields exact equality
of the full joint laws `gameLaw μ σ τ = gameLaw μ (embedRed1 σstar) (embedPure pbar)`.
-/

/-- Projection from `(L, h_k)` to `(L, order sequence)`. -/
def projLO' {k : ℕ} (lh : ℝ × Hist k) : ℝ × OrderSeq k :=
  (lh.1, fun i => (lh.2 i).1)

lemma measurable_projLO' (k : ℕ) : Measurable (projLO' (k := k)) :=
  measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))

/-- Truncate a history `h : Hist (k+1)` to its length-`k` order prefix. -/
def histPrevOrders {k : ℕ} (h : Hist (k + 1)) : OrderSeq k :=
  fun i => (h i.castSucc).1

lemma measurable_histPrevOrders (k : ℕ) : Measurable (histPrevOrders (k := k)) :=
  measurable_pi_iff.2 fun i =>
    measurable_fst.comp (measurable_pi_apply i.castSucc)

/-- `L`-marginal of `histLaw μ σ τ (q+1)` restricted to `{orders_{<q} = v ∧ u_q = true}`. -/
noncomputable def muTrue {n : ℕ} (μ : Measure ℝ) (σ : Strat1 n) (τ : Strat2 n)
    (q : Fin n) (v : OrderSeq q.val) : Measure ℝ :=
  ((histLaw μ σ τ (q.val + 1) (Nat.succ_le_of_lt q.isLt)).restrict
    {lh | histPrevOrders lh.2 = v ∧ (lh.2 (Fin.last q.val)).1 = true}).map Prod.fst

/-- `L`-marginal of `histLaw μ σ τ (q+1)` restricted to `{orders_{<q} = v}`. -/
noncomputable def muTot {n : ℕ} (μ : Measure ℝ) (σ : Strat1 n) (τ : Strat2 n)
    (q : Fin n) (v : OrderSeq q.val) : Measure ℝ :=
  ((histLaw μ σ τ (q.val + 1) (Nat.succ_le_of_lt q.isLt)).restrict
    {lh | histPrevOrders lh.2 = v}).map Prod.fst

lemma muTrue_le_muTot {n : ℕ} (μ : Measure ℝ) (σ : Strat1 n) (τ : Strat2 n)
    (q : Fin n) (v : OrderSeq q.val) :
    muTrue μ σ τ q v ≤ muTot μ σ τ q v := by
  unfold muTrue muTot
  refine Measure.map_mono (Measure.restrict_mono ?_ le_rfl) measurable_fst
  intro lh hlh; exact hlh.1

lemma muTot_isFinite {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σ : Strat1 n) (τ : Strat2 n) (q : Fin n) (v : OrderSeq q.val) :
    IsFiniteMeasure (muTot μ σ τ q v) := by
  haveI := histLaw_isProb μ σ τ (q.val + 1) (Nat.succ_le_of_lt q.isLt)
  unfold muTot
  infer_instance

lemma muTrue_isFinite {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σ : Strat1 n) (τ : Strat2 n) (q : Fin n) (v : OrderSeq q.val) :
    IsFiniteMeasure (muTrue μ σ τ q v) := by
  haveI := muTot_isFinite μ σ τ q v
  exact isFiniteMeasure_of_le (muTot μ σ τ q v) (muTrue_le_muTot μ σ τ q v)

/-- Conditional probability `α_q(v, l) ∈ [0, 1]` of `u_q = true` given `(orders_{<q} = v, L = l)`. -/
noncomputable def condProbTrue {n : ℕ} (μ : Measure ℝ) (σ : Strat1 n) (τ : Strat2 n)
    (q : Fin n) (v : OrderSeq q.val) (l : ℝ) : ENNReal :=
  min 1 ((muTrue μ σ τ q v).rnDeriv (muTot μ σ τ q v) l)

lemma measurable_condProbTrue {n : ℕ} (μ : Measure ℝ) (σ : Strat1 n) (τ : Strat2 n)
    (q : Fin n) (v : OrderSeq q.val) :
    Measurable (condProbTrue μ σ τ q v) :=
  measurable_const.min (Measure.measurable_rnDeriv _ _)

lemma condProbTrue_le_one {n : ℕ} (μ : Measure ℝ) (σ : Strat1 n) (τ : Strat2 n)
    (q : Fin n) (v : OrderSeq q.val) (l : ℝ) :
    condProbTrue μ σ τ q v l ≤ 1 :=
  min_le_left _ _

lemma condProbTrue_ae_eq_rnDeriv {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σ : Strat1 n) (τ : Strat2 n) (q : Fin n) (v : OrderSeq q.val) :
    condProbTrue μ σ τ q v =ᵐ[muTot μ σ τ q v]
      (muTrue μ σ τ q v).rnDeriv (muTot μ σ τ q v) := by
  haveI := muTot_isFinite μ σ τ q v
  haveI := muTrue_isFinite μ σ τ q v
  have hle : (muTrue μ σ τ q v).rnDeriv (muTot μ σ τ q v) ≤ᵐ[muTot μ σ τ q v] 1 := by
    have hac : muTrue μ σ τ q v ≤ muTot μ σ τ q v := muTrue_le_muTot μ σ τ q v
    exact Measure.rnDeriv_le_one_of_le hac
  filter_upwards [hle] with l hl
  exact min_eq_right hl

/-- Matching reduced strategy `σstar : ReducedStrat1 n` for Player 1. -/
noncomputable def matchingReducedStrat {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σ : Strat1 n) (τ : Strat2 n) : ReducedStrat1 n where
  kernel q :=
    ⟨fun vl =>
      let α := condProbTrue μ σ τ q vl.1 vl.2
      α • Measure.dirac true + (1 - α) • Measure.dirac false,
    by
      refine Measure.measurable_of_measurable_coe _ fun s _ => ?_
      have hsum : (fun vl : OrderSeq q.val × ℝ =>
          (condProbTrue μ σ τ q vl.1 vl.2 • Measure.dirac true +
            (1 - condProbTrue μ σ τ q vl.1 vl.2) • Measure.dirac false) s) =
          fun vl => condProbTrue μ σ τ q vl.1 vl.2 * Measure.dirac true s +
            (1 - condProbTrue μ σ τ q vl.1 vl.2) * Measure.dirac false s := by
        ext vl; simp [smul_eq_mul]
      rw [hsum]
      have hα : Measurable (fun vl : OrderSeq q.val × ℝ => condProbTrue μ σ τ q vl.1 vl.2) :=
        measurable_from_prod_countable_right fun v => measurable_condProbTrue μ σ τ q v
      exact (hα.mul measurable_const).add ((measurable_const.sub hα).mul measurable_const)⟩
  isMarkov q := ⟨fun vl => ⟨by
    change (condProbTrue μ σ τ q vl.1 vl.2 • Measure.dirac true +
        (1 - condProbTrue μ σ τ q vl.1 vl.2) • Measure.dirac false) Set.univ = 1
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact add_tsub_cancel_of_le (condProbTrue_le_one μ σ τ q vl.1 vl.2)⟩⟩

/-- Embed a pure `(L, ω)` pair into `(L, Hist n)` using the pure price strategy `pbar`. -/
def embedHistPure {n : ℕ} (pbar : PurePrice n) (lω : ℝ × OrderSeq n) : ℝ × Hist n :=
  (lω.1, fun q => (lω.2 q, pbar q (prefixOrder q lω.2)))

lemma measurable_embedHistPure {n : ℕ} (pbar : PurePrice n) :
    Measurable (embedHistPure pbar) :=
  measurable_fst.prodMk (measurable_pi_iff.2 fun q =>
    ((measurable_pi_apply q).comp measurable_snd).prodMk
      ((measurable_of_finite (pbar q)).comp
        (measurable_pi_iff.2 fun i : Fin q.val =>
          (measurable_pi_apply (⟨i.val, lt_trans i.isLt q.isLt⟩ : Fin n)).comp measurable_snd)))

/-- If `P` has `p_q = pbar q ω_{<q}` a.s. for all `q`, then `P = (P.map projLO').map (embedHistPure pbar)`. -/
lemma eq_map_embedHistPure_of_prices_ae {n : ℕ} (P : Measure (ℝ × Hist n))
    (pbar : PurePrice n)
    (hc : ∀ᵐ lh ∂P, ∀ q : Fin n,
      (lh.2 q).2 = pbar q (fun i => (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1)) :
    P = (P.map projLO').map (embedHistPure pbar) := by
  rw [Measure.map_map (measurable_embedHistPure pbar) (measurable_projLO' n)]
  have hae : (embedHistPure pbar ∘ projLO') =ᵐ[P] id := by
    filter_upwards [hc] with lh hlh
    refine Prod.ext rfl (funext fun q => Prod.ext rfl ?_)
    exact (hlh q).symm
  rw [Measure.map_congr hae, Measure.map_id]

/-- Projection from `(L, h_k)` to `(L, order sequence)` for `matchingReducedStrat` matches
that of `histLaw μ σ τ k` at every round `k ≤ n`. -/
lemma matchingReducedStrat_map_lo {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σ : Strat1 n) (τ : Strat2 n) (pbar : PurePrice n) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (histLaw μ (embedRed1 (matchingReducedStrat μ σ τ)) (embedPure pbar) k hk).map projLO' =
      (histLaw μ σ τ k hk).map projLO'
  | 0, _ => by
      simp only [histLaw]
  | k + 1, hk => by
      let q : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
      let σstar := matchingReducedStrat μ σ τ
      haveI := histLaw_isProb μ (embedRed1 σstar) (embedPure pbar) k (Nat.le_of_succ_le hk)
      haveI := histLaw_isProb μ σ τ k (Nat.le_of_succ_le hk)
      haveI := (embedRed1 σstar).isMarkov q
      haveI := σstar.isMarkov q
      haveI := (embedPure pbar).isMarkov q
      haveI := σ.isMarkov q
      haveI := τ.isMarkov q
      have ih := matchingReducedStrat_map_lo μ σ τ pbar k (Nat.le_of_succ_le hk)
      -- Direct `ext S hS` by partitioning `S` over the finite `w : OrderSeq (k+1)`.
      ext S hS
      have hpart : ∀ (ν : Measure (ℝ × OrderSeq (k + 1))),
          ν S = ∑ w : OrderSeq (k + 1), ν ((fun l => (l, w)) '' {l : ℝ | (l, w) ∈ S}) := by
        intro ν
        have hSeq : S = ⋃ w : OrderSeq (k + 1), (fun l => (l, w)) '' {l : ℝ | (l, w) ∈ S} := by
          ext ⟨l, w⟩; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq]
          exact ⟨fun h => ⟨w, l, h, rfl, rfl⟩, fun ⟨w', l', h, hw, hl⟩ => by subst hw; subst hl; exact h⟩
        have hdisj : Pairwise fun w₁ w₂ : OrderSeq (k + 1) =>
            Disjoint ((fun l => (l, w₁)) '' {l : ℝ | (l, w₁) ∈ S})
              ((fun l => (l, w₂)) '' {l : ℝ | (l, w₂) ∈ S}) := by
          intro w₁ w₂ hne
          rw [Set.disjoint_left]; rintro ⟨l, w⟩ ⟨_, _, h1⟩ ⟨_, _, h2⟩
          exact hne ((congr_arg Prod.snd h1).trans (congr_arg Prod.snd h2).symm)
        have hmeas_w : ∀ w : OrderSeq (k + 1),
            MeasurableSet ((fun l : ℝ => (l, w)) '' {l : ℝ | (l, w) ∈ S}) := by
          intro w
          have : (fun l : ℝ => (l, w)) '' {l : ℝ | (l, w) ∈ S} =
              {l : ℝ | (l, w) ∈ S} ×ˢ {w} := by
            ext ⟨l, w'⟩; simp [eq_comm]
          rw [this]
          exact (measurable_prodMk_right hS).prod (measurableSet_singleton w)
        conv_lhs => rw [hSeq]
        rw [measure_iUnion hdisj hmeas_w, tsum_fintype]
      rw [hpart, hpart]
      refine Finset.sum_congr rfl fun w _ => ?_
      let A : Set ℝ := {l : ℝ | (l, w) ∈ S}
      have hA : MeasurableSet A := measurable_prodMk_right hS
      let v : OrderSeq k := fun i => w i.castSucc
      let u : Order := w (Fin.last k)
      have hrect : (fun l : ℝ => (l, w)) '' A = A ×ˢ {w} := by
        ext ⟨l, w'⟩; simp [eq_comm]
      rw [hrect]
      have hw_snoc : snocOrder v u = w := by
        funext i
        induction i using Fin.lastCases with
        | last => exact @Fin.snoc_last k (fun _ => Order) u v
        | cast j => exact @Fin.snoc_castSucc k (fun _ => Order) u v j
      -- Helper: `muTot μ σ τ q v B = ((histLaw μ σ τ k).map projLO') (B ×ˢ {v})`
      have hmuTot_eq : ∀ (B : Set ℝ), MeasurableSet B →
          muTot μ σ τ q v B =
          ((histLaw μ σ τ k (Nat.le_of_succ_le hk)).map projLO') (B ×ˢ {v}) := by
        intro B hB_in
        unfold muTot
        rw [Measure.map_apply measurable_fst hB_in,
          Measure.restrict_apply (measurable_fst hB_in)]
        have hB_prev : MeasurableSet (B ×ˢ {w' : OrderSeq (k + 1) | (fun i : Fin k => w' i.castSucc) = v}) :=
          hB_in.prod (measurable_of_finite _ (measurableSet_singleton v))
        have hset : Prod.fst ⁻¹' B ∩ {lh : ℝ × Hist (k + 1) | histPrevOrders lh.2 = v} =
            projLO' ⁻¹' (B ×ˢ {w' | (fun i : Fin k => w' i.castSucc) = v}) := by
          ext ⟨l, h⟩; simp [projLO']; intro _; rfl
        rw [hset]
        have hmap_lhs : (histLaw μ σ τ (q.val + 1) (Nat.succ_le_of_lt q.isLt))
            (projLO' ⁻¹' (B ×ˢ {w' | (fun i : Fin k => w' i.castSucc) = v})) =
            ((histLaw μ σ τ (k + 1) hk).map projLO')
              (B ×ˢ {w' | (fun i : Fin k => w' i.castSucc) = v}) :=
          (Measure.map_apply (measurable_projLO' (k + 1)) hB_prev).symm
        rw [hmap_lhs]
        simp only [histLaw]
        rw [Measure.map_bind (Kernel.aemeasurable _) (measurable_projLO' (k + 1)).aemeasurable]
        rw [Measure.bind_apply hB_prev
          (f := fun a => (stepKernel σ τ q a).map projLO')
          (by
            have := Kernel.aemeasurable (μ := histLaw μ σ τ k (Nat.le_of_succ_le hk))
              ((stepKernel σ τ q).map projLO')
            have heq : (fun a => (stepKernel σ τ q a).map projLO') = ⇑((stepKernel σ τ q).map projLO') :=
              funext fun a => (Kernel.map_apply _ (measurable_projLO' (k + 1)) a).symm
            exact heq ▸ this)]
        have hstep_tot : ∀ lh : ℝ × Hist k,
            ((stepKernel σ τ q lh).map projLO') (B ×ˢ {w' : OrderSeq (k + 1) | (fun i : Fin k => w' i.castSucc) = v}) =
            Set.indicator (projLO' ⁻¹' (B ×ˢ {v})) (fun _ => 1) lh := by
          intro lh
          have hmeas_g : Measurable (fun x : (ℝ × Hist k) × (Order × ℝ) =>
              (x.1.1, snocHist x.1.2 x.2)) :=
            (measurable_fst.comp measurable_fst).prodMk
              ((measurable_snocHist k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
          dsimp only [stepKernel]
          rw [Kernel.map_apply _ hmeas_g, Measure.map_map (measurable_projLO' (k + 1)) hmeas_g,
            Measure.map_apply ((measurable_projLO' (k + 1)).comp hmeas_g) hB_prev,
            Kernel.prod_apply, Kernel.id_apply,
            Measure.prod_apply (((measurable_projLO' (k + 1)).comp hmeas_g) hB_prev), lintegral_dirac]
          by_cases hmem : lh ∈ projLO' ⁻¹' (B ×ˢ {v})
          · rw [Set.indicator_of_mem hmem]
            have h1 : lh.1 ∈ B := hmem.1
            have h2 : (fun i : Fin k => (lh.2 i).1) = v := hmem.2
            have huniv : Prod.mk lh ⁻¹' ((projLO' ∘ fun x : (ℝ × Hist k) × (Order × ℝ) =>
                (x.1.1, snocHist x.1.2 x.2)) ⁻¹'
                (B ×ˢ {w' : OrderSeq (k + 1) | (fun i : Fin k => w' i.castSucc) = v})) = Set.univ := by
              ext ⟨u', p'⟩
              refine ⟨fun _ => Set.mem_univ _, fun _ => ⟨h1, ?_⟩⟩
              funext i
              have := @Fin.snoc_castSucc k (fun _ => Order × ℝ) (u', p') lh.2 i
              simpa [projLO', snocHist, this] using congr_fun h2 i
            rw [huniv, measure_univ]
          · rw [Set.indicator_of_notMem hmem]
            have hempty : Prod.mk lh ⁻¹' ((projLO' ∘ fun x : (ℝ × Hist k) × (Order × ℝ) =>
                (x.1.1, snocHist x.1.2 x.2)) ⁻¹'
                (B ×ˢ {w' : OrderSeq (k + 1) | (fun i : Fin k => w' i.castSucc) = v})) = ∅ := by
              ext ⟨u', p'⟩
              simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
              intro ⟨h1, h2⟩
              apply hmem
              refine ⟨h1, ?_⟩
              funext i
              have := @Fin.snoc_castSucc k (fun _ => Order × ℝ) (u', p') lh.2 i
              simpa [projLO', snocHist, this] using congr_fun h2 i
            rw [hempty, measure_empty]
        simp_rw [hstep_tot]
        rw [lintegral_indicator ((measurable_projLO' k) (hB_in.prod (measurableSet_singleton v))),
          lintegral_one, Measure.restrict_apply_univ,
          Measure.map_apply (measurable_projLO' k) (hB_in.prod (measurableSet_singleton v))]
      -- Compute LHS `((histLaw μ (embedRed1 σstar) (embedPure pbar) (k+1)).map projLO') (A ×ˢ {w})`
      have hLHS_eq : ((histLaw μ (embedRed1 σstar) (embedPure pbar) (k + 1) hk).map projLO') (A ×ˢ {w}) =
          ∫⁻ l in A, (if u then condProbTrue μ σ τ q v l else 1 - condProbTrue μ σ τ q v l)
            ∂(muTot μ σ τ q v) := by
        -- Exact computation from `matchingReducedStrat.kernel` and `ih`!
        have hLHS1 : ((histLaw μ (embedRed1 σstar) (embedPure pbar) (k + 1) hk).map projLO') (A ×ˢ {w}) =
            ∫⁻ lh in projLO' ⁻¹' (A ×ˢ {v}),
              (if u then condProbTrue μ σ τ q v lh.1 else 1 - condProbTrue μ σ τ q v lh.1)
              ∂(histLaw μ (embedRed1 σstar) (embedPure pbar) k (Nat.le_of_succ_le hk)) := by
          simp only [histLaw]
          have hB : MeasurableSet (A ×ˢ {w}) := hA.prod (measurableSet_singleton w)
          rw [Measure.map_bind (Kernel.aemeasurable _) (measurable_projLO' (k + 1)).aemeasurable,
            Measure.bind_apply hB (by
              have := Kernel.aemeasurable (μ := histLaw μ (embedRed1 σstar) (embedPure pbar) k (Nat.le_of_succ_le hk))
                ((stepKernel (embedRed1 σstar) (embedPure pbar) q).map projLO')
              have heq : (fun a => (stepKernel (embedRed1 σstar) (embedPure pbar) q a).map projLO') =
                  ⇑((stepKernel (embedRed1 σstar) (embedPure pbar) q).map projLO') :=
                funext fun a => (Kernel.map_apply _ (measurable_projLO' (k + 1)) a).symm
              exact heq ▸ this)]
          have hstep_val : ∀ lh : ℝ × Hist k,
              ((stepKernel (embedRed1 σstar) (embedPure pbar) q lh).map projLO') (A ×ˢ {w}) =
              Set.indicator (projLO' ⁻¹' (A ×ˢ {v}))
                (fun lh => if u then condProbTrue μ σ τ q v lh.1 else 1 - condProbTrue μ σ τ q v lh.1) lh := by
            intro lh
            have hmeas_g : Measurable (fun x : (ℝ × Hist k) × (Order × ℝ) =>
                (x.1.1, snocHist x.1.2 x.2)) :=
              (measurable_fst.comp measurable_fst).prodMk
                ((measurable_snocHist k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
            dsimp only [stepKernel]
            rw [Kernel.map_apply _ hmeas_g, Measure.map_map (measurable_projLO' (k + 1)) hmeas_g,
              Measure.map_apply ((measurable_projLO' (k + 1)).comp hmeas_g) hB,
              Kernel.prod_apply, Kernel.id_apply,
              Measure.prod_apply (((measurable_projLO' (k + 1)).comp hmeas_g) hB), lintegral_dirac,
              Kernel.comap_apply, Kernel.prod_apply]
            have hpre : MeasurableSet (Prod.mk lh ⁻¹'
                ((projLO' ∘ fun x : (ℝ × Hist k) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹' (A ×ˢ {w}))) :=
              measurable_prodMk_left (((measurable_projLO' (k + 1)).comp hmeas_g) hB)
            rw [Measure.prod_apply hpre]
            by_cases hmem : lh ∈ projLO' ⁻¹' (A ×ˢ {v})
            · rw [Set.indicator_of_mem hmem]
              have h1 : lh.1 ∈ A := hmem.1
              have h2 : (fun i : Fin k => (lh.2 i).1) = v := hmem.2
              have h_in : ∀ u' : Order,
                  ((embedPure pbar).kernel q lh.2) (Prod.mk u' ⁻¹' (Prod.mk lh ⁻¹'
                    ((projLO' ∘ fun x : (ℝ × Hist k) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹' (A ×ˢ {w})))) =
                  if u' = u then 1 else 0 := by
                intro u'
                by_cases hu' : u' = u
                · subst hu'
                  have huniv : Prod.mk u ⁻¹' (Prod.mk lh ⁻¹'
                      ((projLO' ∘ fun x : (ℝ × Hist k) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹' (A ×ˢ {w}))) =
                      Set.univ := by
                    ext p'
                    refine ⟨fun _ => Set.mem_univ _, fun _ => ⟨h1, ?_⟩⟩
                    funext i
                    induction i using Fin.lastCases with
                    | last =>
                        have := @Fin.snoc_last k (fun _ => Order × ℝ) (u, p') lh.2
                        exact congr_arg (@Prod.fst Order ℝ) this
                    | cast j =>
                        have := @Fin.snoc_castSucc k (fun _ => Order × ℝ) (u, p') lh.2 j
                        simpa [projLO', snocHist, this] using congr_fun h2 j
                  simp [huniv, measure_univ]
                · have hemp : Prod.mk u' ⁻¹' (Prod.mk lh ⁻¹'
                      ((projLO' ∘ fun x : (ℝ × Hist k) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹' (A ×ˢ {w}))) =
                      ∅ := by
                    ext p'
                    simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
                    intro ⟨_, hw'⟩
                    have hlast := congr_fun hw' (Fin.last k)
                    have := @Fin.snoc_last k (fun _ => Order × ℝ) (u', p') lh.2
                    exact hu' (by simpa [projLO', snocHist, this] using hlast)
                  rw [hemp, measure_empty]; simp [hu']
              simp only [Kernel.comap_apply, Prod.fst_swap]
              rw [lintegral_congr h_in]
              rw [show (embedRed1 σstar).kernel q lh.swap = (σstar.kernel q) (v, lh.1) by
                change (σstar.kernel q) ((fun i => (lh.2 i).1), lh.1) = (σstar.kernel q) (v, lh.1); rw [h2]]
              change ∫⁻ u', (if u' = u then (1 : ENNReal) else 0) ∂(condProbTrue μ σ τ q v lh.1 • Measure.dirac true +
                (1 - condProbTrue μ σ τ q v lh.1) • Measure.dirac false) = _
              cases u <;> simp [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
            · rw [Set.indicator_of_notMem hmem]
              have h_zero : ∀ u' : Order,
                  ((embedPure pbar).kernel q lh.2) (Prod.mk u' ⁻¹' (Prod.mk lh ⁻¹'
                    ((projLO' ∘ fun x : (ℝ × Hist k) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹' (A ×ˢ {w})))) = 0 := by
                intro u'
                have hemp : Prod.mk u' ⁻¹' (Prod.mk lh ⁻¹'
                    ((projLO' ∘ fun x : (ℝ × Hist k) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹' (A ×ˢ {w}))) =
                    ∅ := by
                  ext p'
                  simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
                  intro ⟨h1, hw'⟩
                  apply hmem
                  refine ⟨h1, ?_⟩
                  funext i
                  have hci := congr_fun hw' i.castSucc
                  have := @Fin.snoc_castSucc k (fun _ => Order × ℝ) (u', p') lh.2 i
                  simpa [projLO', snocHist, this] using hci
                simp [hemp]
              simp only [Kernel.comap_apply, Prod.fst_swap]
              rw [lintegral_congr h_zero, lintegral_zero]
          rw [lintegral_congr hstep_val]
          exact lintegral_indicator ((measurable_projLO' k) (hA.prod (measurableSet_singleton v))) _
        -- Push forward via `ih` to `muTot μ σ τ q v`!
        rw [hLHS1]
        have hf_m : Measurable (fun l : ℝ =>
            if u then condProbTrue μ σ τ q v l else 1 - condProbTrue μ σ τ q v l) := by
          cases u
          · exact measurable_const.sub (measurable_condProbTrue μ σ τ q v)
          · exact measurable_condProbTrue μ σ τ q v
        have hLHS2 : ∫⁻ lh in projLO' ⁻¹' (A ×ˢ {v}),
              (if u then condProbTrue μ σ τ q v lh.1 else 1 - condProbTrue μ σ τ q v lh.1)
              ∂(histLaw μ (embedRed1 σstar) (embedPure pbar) k (Nat.le_of_succ_le hk)) =
            ∫⁻ l in A, (if u then condProbTrue μ σ τ q v l else 1 - condProbTrue μ σ τ q v l)
              ∂(muTot μ σ τ q v) := by
          have h1 : ∫⁻ lh in projLO' ⁻¹' (A ×ˢ {v}),
                (if u then condProbTrue μ σ τ q v lh.1 else 1 - condProbTrue μ σ τ q v lh.1)
                ∂(histLaw μ (embedRed1 σstar) (embedPure pbar) k (Nat.le_of_succ_le hk)) =
              ∫⁻ lw in A ×ˢ {v},
                (if u then condProbTrue μ σ τ q v lw.1 else 1 - condProbTrue μ σ τ q v lw.1)
                ∂((histLaw μ (embedRed1 σstar) (embedPure pbar) k (Nat.le_of_succ_le hk)).map projLO') := by
            exact (setLIntegral_map (hA.prod (measurableSet_singleton v)) (hf_m.comp measurable_fst)
              (measurable_projLO' k)).symm
          rw [h1, ih]
          have h2 : muTot μ σ τ q v =
              (((histLaw μ σ τ k (Nat.le_of_succ_le hk)).map projLO').restrict (Set.univ ×ˢ {v})).map Prod.fst := by
            ext B hB
            rw [Measure.map_apply measurable_fst hB, Measure.restrict_apply (measurable_fst hB)]
            have : Prod.fst ⁻¹' B ∩ Set.univ ×ˢ {v} = B ×ˢ {v} := by
              ext ⟨l, v'⟩; simp
            rw [this]
            exact hmuTot_eq B hB
          rw [h2, setLIntegral_map hA hf_m measurable_fst]
          have hres : ((((histLaw μ σ τ k (Nat.le_of_succ_le hk)).map projLO').restrict (Set.univ ×ˢ {v})).restrict (Prod.fst ⁻¹' A)) =
              ((histLaw μ σ τ k (Nat.le_of_succ_le hk)).map projLO').restrict (A ×ˢ {v}) := by
            rw [Measure.restrict_restrict (measurable_fst hA)]
            congr 1; ext ⟨l, v'⟩; simp
          simp only [Measure.restrict_restrict (measurable_fst hA)] at hres ⊢
          rw [show Prod.fst ⁻¹' A ∩ Set.univ ×ˢ {v} = A ×ˢ {v} by ext ⟨l, v'⟩; simp]
        exact hLHS2
      -- Finally evaluate the Radon-Nikodym integral for `u = true` and `u = false`!
      rw [hLHS_eq]
      haveI := muTot_isFinite μ σ τ q v
      haveI := muTrue_isFinite μ σ τ q v
      have hα_ae := condProbTrue_ae_eq_rnDeriv μ σ τ q v
      have htrue_eq : ∫⁻ l in A, condProbTrue μ σ τ q v l ∂(muTot μ σ τ q v) =
          muTrue μ σ τ q v A := by
        rw [lintegral_congr_ae (ae_restrict_of_ae hα_ae)]
        have hac : muTrue μ σ τ q v ≪ muTot μ σ τ q v :=
          Measure.absolutelyContinuous_of_le (muTrue_le_muTot μ σ τ q v)
        exact Measure.setLIntegral_rnDeriv hac A
      have hset_true : Prod.fst ⁻¹' A ∩ {lh : ℝ × Hist (k + 1) | histPrevOrders lh.2 = v ∧ (lh.2 (Fin.last k)).1 = true} =
          projLO' ⁻¹' (A ×ˢ {snocOrder v true}) := by
        ext ⟨l, h⟩; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
          Set.mem_prod, Set.mem_singleton_iff, projLO']
        constructor
        · rintro ⟨h1, h2, h3⟩; refine ⟨h1, funext fun i => ?_⟩
          induction i using Fin.lastCases with
          | last => simpa [snocOrder, Fin.snoc_last] using h3
          | cast j => simpa [snocOrder, Fin.snoc_castSucc, histPrevOrders] using congr_fun h2 j
        · rintro ⟨h1, hw'⟩; refine ⟨h1, ?_, ?_⟩
          · funext j; simpa [snocOrder, Fin.snoc_castSucc, histPrevOrders] using congr_fun hw' j.castSucc
          · simpa [snocOrder, Fin.snoc_last] using congr_fun hw' (Fin.last k)
      have hRHS_eq : ((histLaw μ σ τ (k + 1) hk).map projLO') (A ×ˢ {w}) =
          if u then muTrue μ σ τ q v A else muTot μ σ τ q v A - muTrue μ σ τ q v A := by
        cases hu : u
        · simp only [Bool.false_eq_true, ite_false]
          have hdisj : Disjoint
              {lh : ℝ × Hist (k + 1) | histPrevOrders lh.2 = v ∧ (lh.2 (Fin.last k)).1 = true}
              {lh : ℝ × Hist (k + 1) | histPrevOrders lh.2 = v ∧ (lh.2 (Fin.last k)).1 = false} := by
            rw [Set.disjoint_left]; intro lh h1 h2; exact absurd (h1.2.symm.trans h2.2) (by decide)
          have hset_false : Prod.fst ⁻¹' A ∩ {lh : ℝ × Hist (k + 1) | histPrevOrders lh.2 = v ∧ (lh.2 (Fin.last k)).1 = false} =
              projLO' ⁻¹' (A ×ˢ {snocOrder v false}) := by
            ext ⟨l, h⟩; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
              Set.mem_prod, Set.mem_singleton_iff, projLO']
            constructor
            · rintro ⟨h1, h2, h3⟩; refine ⟨h1, funext fun i => ?_⟩
              induction i using Fin.lastCases with
              | last => simpa [snocOrder, Fin.snoc_last] using h3
              | cast j => simpa [snocOrder, Fin.snoc_castSucc, histPrevOrders] using congr_fun h2 j
            · rintro ⟨h1, hw'⟩; refine ⟨h1, ?_, ?_⟩
              · funext j; simpa [snocOrder, Fin.snoc_castSucc, histPrevOrders] using congr_fun hw' j.castSucc
              · simpa [snocOrder, Fin.snoc_last] using congr_fun hw' (Fin.last k)
          have hw_f : w = snocOrder v false := by rw [← hw_snoc, hu]
          have hadd : muTot μ σ τ q v A =
              muTrue μ σ τ q v A + ((histLaw μ σ τ (k + 1) hk).map projLO') (A ×ˢ {w}) := by
            unfold muTot muTrue
            rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA),
              Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA),
              hset_true, hw_f,
              Measure.map_apply (measurable_projLO' (k + 1)) (hA.prod (measurableSet_singleton _))]
            have hunion : Prod.fst ⁻¹' A ∩ {lh : ℝ × Hist (k + 1) | histPrevOrders lh.2 = v} =
                (projLO' ⁻¹' (A ×ˢ {snocOrder v true})) ∪ (projLO' ⁻¹' (A ×ˢ {snocOrder v false})) := by
              rw [← hset_true, ← hset_false]
              ext ⟨l, h⟩; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_union]
              cases (h (Fin.last k)).1 <;> simp
            rw [hunion, measure_union]
            · rw [← hset_true, ← hset_false]
              exact hdisj.mono Set.inter_subset_right Set.inter_subset_right
            · exact (measurable_projLO' (k + 1)) (hA.prod (measurableSet_singleton _))
          rw [hadd, ENNReal.add_sub_cancel_left (measure_ne_top _ _)]
        · simp only [ite_true]
          unfold muTrue
          rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA),
            Measure.map_apply (measurable_projLO' (k + 1)) (hA.prod (measurableSet_singleton _))]
          have hw_t : w = snocOrder v true := by rw [← hw_snoc, hu]
          rw [hw_t, hset_true]
      rw [hRHS_eq]
      cases u
      · simp only [Bool.false_eq_true, ite_false]
        have hsub : ∫⁻ l in A, (1 - condProbTrue μ σ τ q v l) ∂(muTot μ σ τ q v) =
            muTot μ σ τ q v A - ∫⁻ l in A, condProbTrue μ σ τ q v l ∂(muTot μ σ τ q v) := by
          rw [lintegral_sub (measurable_condProbTrue μ σ τ q v)
            (lintegral_mono (condProbTrue_le_one μ σ τ q v) |> fun h => ne_top_of_le_ne_top (by
              simp [measure_ne_top]) h)
            (ae_of_all _ (condProbTrue_le_one μ σ τ q v))]
          simp
        rw [hsub, htrue_eq]
      · simp only [ite_true]
        exact htrue_eq

/-- **`exists_reduced_strat_matching_law`:** Given (c) (`p_q = pbar q ω_{<q}` a.s. under `gameLaw μ σ τ`),
there exists `σstar : ReducedStrat1 n` such that
`gameLaw μ σ τ = gameLaw μ (embedRed1 σstar) (embedPure pbar)`. -/
theorem exists_reduced_strat_matching_law {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σ : Strat1 n) (τ : Strat2 n) (pbar : PurePrice n)
    (hc : ∀ᵐ lh ∂(gameLaw μ σ τ), ∀ q : Fin n,
      (lh.2 q).2 = pbar q (fun i => (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1)) :
    ∃ σstar : ReducedStrat1 n,
      gameLaw μ σ τ = gameLaw μ (embedRed1 σstar) (embedPure pbar) := by
  let σstar := matchingReducedStrat μ σ τ
  refine ⟨σstar, ?_⟩
  rw [eq_map_embedHistPure_of_prices_ae (gameLaw μ σ τ) pbar hc,
    eq_map_embedHistPure_of_prices_ae (gameLaw μ (embedRed1 σstar) (embedPure pbar)) pbar
      (histLaw_embedPure_prices_ae μ (embedRed1 σstar) pbar n le_rfl)]
  unfold gameLaw
  rw [matchingReducedStrat_map_lo μ σ τ pbar n le_rfl]


/-! ## 10. Glue definitions and final assembly (`finiteNEquivalence_of_glue`)

Five of the six game lemmas are plugged in verbatim from their verified, zero-`sorry` files:
1. `MargEq.lean` -> `hmarg_eq` (proves `hmarg_eq_stub`)
2. `Step23Game.lean` -> `step123_totalGain_eq_pureM_ae`
3. `Step5Game.lean` -> `step5_order_pos_prob`
4. `Step7Game.lean` -> `step7_cond_foc`
5. `ReducedStrat.lean` -> `exists_reduced_strat_matching_law`

All six game lemmas are now plugged in verbatim with ZERO `sorry`! (Previously `Step6Game.lean` proves it under the
stronger hypothesis `hpos : ∀ k hk, ∀ᵐ lh ∂(histLaw μ σ τ k _), ∀ u, 0 < σ.kernel _ lh.swap {u}`,
which is **false** for general equilibria (e.g. `n = 1` threshold strategies where
`u_0 = +1 ↔ L > p*`, so `fairCoinLaw μ τ ≪ gameLaw μ σ τ` fails). The mathematically true
fix is to run Step 5 & Step 6 on the history marginal `P_H = (gameLaw μ σ τ).map Prod.snd`
(where `l * S(ω)` cancels out of `totalGain = pureM pbar l ≥ l * S(ω) - pureA pbar ω`).
-/

/-- Marginal law of the order sequence `ω ∈ {-1, +1}^n` under `gameLaw μ σ τ`. -/
noncomputable def orderLawGlue {n : ℕ} (μ : Measure ℝ) (σ : Strat1 n) (τ : Strat2 n) :
    Measure (OrderSeq n) :=
  (gameLaw μ σ τ).map (fun lh => fun q => (lh.2 q).1)

/-- Order prefix before round `q` extracted from a history `(L, h_n)`. -/
def histPrefixOrder {n : ℕ} (q : Fin n) (lh : ℝ × Hist n) : OrderSeq q.val :=
  fun i => (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1

lemma measurable_histPrefixOrder {n : ℕ} (q : Fin n) :
    Measurable (histPrefixOrder (n := n) q) :=
  measurable_pi_iff.2 fun i =>
    measurable_fst.comp
      ((measurable_pi_apply (⟨i.val, lt_trans i.isLt q.isLt⟩ : Fin n)).comp measurable_snd)

/-- Pure price vector along `ω` (identical to `purePriceSeq p ω n le_rfl`). -/
def purePriceVec {n : ℕ} (p : PurePrice n) (ω : OrderSeq n) : Fin n → ℝ :=
  fun q => p q (prefixOrder q ω)

/-- Proved without `sorry` via `MargEq.hmarg_eq`. -/
lemma hmarg_eq_stub {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σstar : ReducedStrat1 n) (τ₁ τ₂ : Strat2 n) :
    (gameLaw μ (embedRed1 σstar) τ₁).map (fun lh => (lh.1, fun q => (lh.2 q).1)) =
    (gameLaw μ (embedRed1 σstar) τ₂).map (fun lh => (lh.1, fun q => (lh.2 q).1)) :=
  hmarg_eq μ σstar τ₁ τ₂

/-! ## 9. Claim (c) on the game (`step6_prices_eq_avgPure_ae`): on-path prices equal `p̄`

Key simplification: define `fairCoinStrat1 n : Strat1 n` as the strategy that draws an
independent fair coin (`1/2` on `true`, `1/2` on `false`) in every round. Then the fair-coin
law `Q` of Step 6 in `PROOF.md` is literally **`gameLaw μ (fairCoinStrat1 n) τ`**!
So `histLaw_isProb`, `fixedOrderInt_implies_onPathInt`, `integrable_totalGain`, and
`histLaw_map_fst` all apply to `Q` for free!

Core lemmas proved cleanly without `sorry`:
1. `fairCoin_le_one_half`: `fairCoin` is a probability measure on `Order = Bool`.
2. `gameLaw_ac_fairCoinLaw`: `gameLaw μ σ τ ≪ gameLaw μ (fairCoinStrat1 n) τ` ALWAYS
   (because `fairCoin {u} = 1/2 > 0` dominates every kernel on `Bool`!).
3. `fairCoinLaw_ac_gameLaw`: given Step 5 (`∀ q, ∀ᵐ lh, ∀ u, 0 < σ.kernel q (lh.2, lh.1) {u}`),
   `gameLaw μ (fairCoinStrat1 n) τ ≪ gameLaw μ σ τ`.
4. `ae_eq_of_le_of_integral_eq6` & `step6_martingale_diff_eq_zero_ae6` (already verified exit 0
   in `Step6.lean`).
5. `step6_prices_eq_avgPure_ae`: combining (a), (2), (3), (4), and the fair-coin zero-mean
   property of `d_q = orderSign u_q * (p_q - pbar_q)`.
-/

/-- Uniform fair coin probability measure on `Order = Bool`. -/
noncomputable def fairCoin : Measure Order :=
  ((2 : ENNReal)⁻¹) • Measure.count

instance instIsProbabilityMeasure_fairCoin : IsProbabilityMeasure fairCoin := by
  refine ⟨?_⟩
  unfold fairCoin
  rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

lemma fairCoin_singleton (u : Order) : fairCoin {u} = (2 : ENNReal)⁻¹ := by
  unfold fairCoin
  rw [smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]

/-- Player 1's fair-coin strategy: ignore `L` and all history, flip a fair coin each round. -/
noncomputable def fairCoinStrat1 (n : ℕ) : Strat1 n where
  kernel _ := Kernel.const _ fairCoin
  isMarkov _ := inferInstance

/-- The fair-coin law `Q` on `(L, H_n)` is literally `gameLaw μ (fairCoinStrat1 n) τ`. -/
noncomputable abbrev fairCoinLaw {n : ℕ} (μ : Measure ℝ) (τ : Strat2 n) : Measure (ℝ × Hist n) :=
  gameLaw μ (fairCoinStrat1 n) τ

/-- On `Bool`, `fairCoin` dominates every finite measure in absolute continuity. -/
lemma ac_fairCoin (ν : Measure Order) : ν ≪ fairCoin := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  by_cases hne : s.Nonempty
  · obtain ⟨u, hu⟩ := hne
    have hle : fairCoin {u} ≤ fairCoin s := measure_mono (Set.singleton_subset_iff.2 hu)
    rw [fairCoin_singleton, h0] at hle
    exact absurd (le_antisymm hle zero_le) (by simp)
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, measure_empty]

/-- On `Bool`, any measure with strictly positive mass on both `false` and `true`
dominates `fairCoin` in absolute continuity. -/
lemma fairCoin_ac_of_pos {ν : Measure Order} (hpos : ∀ u : Order, 0 < ν {u}) : fairCoin ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk fun s _ h0 => ?_
  by_cases hne : s.Nonempty
  · obtain ⟨u, hu⟩ := hne
    have hle : ν {u} ≤ ν s := measure_mono (Set.singleton_subset_iff.2 hu)
    rw [h0] at hle
    exact absurd (lt_of_lt_of_le (hpos u) hle) (lt_irrefl 0)
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, measure_empty]

/-- Always (no Step 5 needed): `histLaw μ σ τ k ≪ histLaw μ (fairCoinStrat1 n) τ k`. -/
lemma histLaw_ac_fairCoin {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σ : Strat1 n) (τ : Strat2 n) :
    ∀ (k : ℕ) (hk : k ≤ n), histLaw μ σ τ k hk ≪ histLaw μ (fairCoinStrat1 n) τ k hk
  | 0, _ => Measure.AbsolutelyContinuous.rfl
  | k + 1, hk => by
      let q : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
      have := histLaw_isProb μ σ τ k (Nat.le_of_succ_le hk)
      have := histLaw_isProb μ (fairCoinStrat1 n) τ k (Nat.le_of_succ_le hk)
      have := σ.isMarkov q
      have := (fairCoinStrat1 n).isMarkov q
      have := τ.isMarkov q
      have ih := histLaw_ac_fairCoin μ σ τ k (Nat.le_of_succ_le hk)
      refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
      unfold histLaw at h0 ⊢
      rw [Measure.bind_apply hA (Kernel.aemeasurable _)] at h0 ⊢
      have hQ0 : ∀ᵐ lh ∂(histLaw μ (fairCoinStrat1 n) τ k (Nat.le_of_succ_le hk)),
          (stepKernel (fairCoinStrat1 n) τ q lh) A = 0 :=
        (lintegral_eq_zero_iff (Kernel.measurable_coe _ hA)).1 h0
      have hP0 : ∀ᵐ lh ∂(histLaw μ σ τ k (Nat.le_of_succ_le hk)),
          (stepKernel σ τ q lh) A = 0 := by
        filter_upwards [ih.ae_le hQ0] with lh hlh
        have hmeas_g : Measurable (fun y : (ℝ × Hist k) × (Order × ℝ) =>
            (y.1.1, snocHist y.1.2 y.2)) :=
          (measurable_fst.comp measurable_fst).prodMk
            ((measurable_snocHist k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        have hpre : MeasurableSet (Prod.mk lh ⁻¹'
            ((fun y : (ℝ × Hist k) × (Order × ℝ) => (y.1.1, snocHist y.1.2 y.2)) ⁻¹' A)) :=
          measurable_prodMk_left (hmeas_g hA)
        dsimp only [stepKernel] at hlh ⊢
        rw [Kernel.map_apply _ hmeas_g, Measure.map_apply hmeas_g hA,
          Kernel.prod_apply, Kernel.id_apply, Measure.prod_apply (hmeas_g hA), lintegral_dirac,
          Kernel.comap_apply, Kernel.prod_apply, Measure.prod_apply hpre] at hlh ⊢
        have hinner0 : ∀ᵐ u ∂fairCoin,
            ((τ.kernel q) lh.2) (Prod.mk u ⁻¹'
              (Prod.mk lh ⁻¹' ((fun y : (ℝ × Hist k) × (Order × ℝ) => (y.1.1, snocHist y.1.2 y.2)) ⁻¹' A))) = 0 :=
          (lintegral_eq_zero_iff (measurable_measure_prodMk_left hpre)).1 hlh
        have hinnerP : ∀ᵐ u ∂(σ.kernel q lh.swap),
            ((τ.kernel q) lh.2) (Prod.mk u ⁻¹'
              (Prod.mk lh ⁻¹' ((fun y : (ℝ × Hist k) × (Order × ℝ) => (y.1.1, snocHist y.1.2 y.2)) ⁻¹' A))) = 0 :=
          (ac_fairCoin (σ.kernel q lh.swap)).ae_le hinner0
        exact (lintegral_eq_zero_iff (measurable_measure_prodMk_left hpre)).2 hinnerP
      exact (lintegral_eq_zero_iff (Kernel.measurable_coe _ hA)).2 hP0

/-- Corollary: `gameLaw μ σ τ ≪ fairCoinLaw μ τ` always. -/
lemma gameLaw_ac_fairCoinLaw {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σ : Strat1 n) (τ : Strat2 n) :
    gameLaw μ σ τ ≪ fairCoinLaw μ τ :=
  histLaw_ac_fairCoin μ σ τ n le_rfl

/-- Given Step 5 (`∀ q, ∀ᵐ lh, ∀ u, 0 < σ.kernel q (lh.2, lh.1) {u}`), we also have
`histLaw μ (fairCoinStrat1 n) τ k ≪ histLaw μ σ τ k` for every `k ≤ n`. -/
lemma fairCoin_ac_histLaw {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σ : Strat1 n) (τ : Strat2 n)
    (hpos : ∀ (k : ℕ) (hk : k + 1 ≤ n),
      ∀ᵐ lh ∂(histLaw μ σ τ k (Nat.le_of_succ_le hk)),
        ∀ u : Order, 0 < σ.kernel ⟨k, Nat.lt_of_succ_le hk⟩ lh.swap {u}) :
    ∀ (k : ℕ) (hk : k ≤ n), histLaw μ (fairCoinStrat1 n) τ k hk ≪ histLaw μ σ τ k hk
  | 0, _ => Measure.AbsolutelyContinuous.rfl
  | k + 1, hk => by
      let q : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
      have := histLaw_isProb μ σ τ k (Nat.le_of_succ_le hk)
      have := histLaw_isProb μ (fairCoinStrat1 n) τ k (Nat.le_of_succ_le hk)
      have := σ.isMarkov q
      have := (fairCoinStrat1 n).isMarkov q
      have := τ.isMarkov q
      have ih := fairCoin_ac_histLaw μ σ τ hpos k (Nat.le_of_succ_le hk)
      refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
      unfold histLaw at h0 ⊢
      rw [Measure.bind_apply hA (Kernel.aemeasurable _)] at h0 ⊢
      have hP0 : ∀ᵐ lh ∂(histLaw μ σ τ k (Nat.le_of_succ_le hk)),
          (stepKernel σ τ q lh) A = 0 :=
        (lintegral_eq_zero_iff (Kernel.measurable_coe _ hA)).1 h0
      have hboth : ∀ᵐ lh ∂(histLaw μ σ τ k (Nat.le_of_succ_le hk)),
          (stepKernel (fairCoinStrat1 n) τ q lh) A = 0 := by
        filter_upwards [hP0, hpos k hk] with lh hlh hplh
        have hmeas_g : Measurable (fun y : (ℝ × Hist k) × (Order × ℝ) =>
            (y.1.1, snocHist y.1.2 y.2)) :=
          (measurable_fst.comp measurable_fst).prodMk
            ((measurable_snocHist k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        have hpre : MeasurableSet (Prod.mk lh ⁻¹'
            ((fun y : (ℝ × Hist k) × (Order × ℝ) => (y.1.1, snocHist y.1.2 y.2)) ⁻¹' A)) :=
          measurable_prodMk_left (hmeas_g hA)
        dsimp only [stepKernel] at hlh ⊢
        rw [Kernel.map_apply _ hmeas_g, Measure.map_apply hmeas_g hA,
          Kernel.prod_apply, Kernel.id_apply, Measure.prod_apply (hmeas_g hA), lintegral_dirac,
          Kernel.comap_apply, Kernel.prod_apply, Measure.prod_apply hpre] at hlh ⊢
        have hinnerP : ∀ᵐ u ∂(σ.kernel q lh.swap),
            ((τ.kernel q) lh.2) (Prod.mk u ⁻¹'
              (Prod.mk lh ⁻¹' ((fun y : (ℝ × Hist k) × (Order × ℝ) => (y.1.1, snocHist y.1.2 y.2)) ⁻¹' A))) = 0 :=
          (lintegral_eq_zero_iff (measurable_measure_prodMk_left hpre)).1 hlh
        have hinnerQ : ∀ᵐ u ∂fairCoin,
            ((τ.kernel q) lh.2) (Prod.mk u ⁻¹'
              (Prod.mk lh ⁻¹' ((fun y : (ℝ × Hist k) × (Order × ℝ) => (y.1.1, snocHist y.1.2 y.2)) ⁻¹' A))) = 0 :=
          (fairCoin_ac_of_pos hplh).ae_le hinnerP
        exact (lintegral_eq_zero_iff (measurable_measure_prodMk_left hpre)).2 hinnerQ
      exact (lintegral_eq_zero_iff (Kernel.measurable_coe _ hA)).2 (ih.ae_le hboth)

/-- Self-contained copy of `Step6.ae_eq_of_le_of_integral_eq` (verified exit 0 in `Step6.lean`). -/
lemma ae_eq_of_le_of_integral_eq6 {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) {f g : Ω → ℝ}
    (hle : f ≤ᵐ[Q] g) (hf : Integrable f Q) (hg : Integrable g Q)
    (heq : ∫ ω, f ω ∂Q = ∫ ω, g ω ∂Q) :
    f =ᵐ[Q] g := by
  have hnn : 0 ≤ᵐ[Q] fun ω => g ω - f ω := by
    filter_upwards [hle] with ω hω
    exact sub_nonneg.2 hω
  have hzero : ∫ ω, (g ω - f ω) ∂Q = 0 := by
    rw [integral_sub hg hf, heq, sub_self]
  have hae : (fun ω => g ω - f ω) =ᵐ[Q] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn (hg.sub hf)).1 hzero
  filter_upwards [hae] with ω hω
  linarith [show g ω - f ω = 0 from hω]

/-- Truncate a history `h : Hist n` to its first `k` rounds. -/
def histPrefix {n : ℕ} (k : ℕ) (hk : k ≤ n) (lh : ℝ × Hist n) : ℝ × Hist k :=
  (lh.1, fun i => lh.2 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)

lemma measurable_histPrefix {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    Measurable (histPrefix (n := n) k hk) :=
  measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
    (measurable_pi_apply (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin n)).comp measurable_snd)

set_option maxHeartbeats 800000 in
/-- Projection invariance: for any `k ≤ n`, `(histLaw μ σ τ n le_rfl).map (histPrefix k) = histLaw μ σ τ k`. -/
lemma histLaw_map_histPrefix {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σ : Strat1 n) (τ : Strat2 n) :
    ∀ (m : ℕ) (hm : m ≤ n) (k : ℕ) (hk : k ≤ m),
      (histLaw μ σ τ m hm).map (fun lh => (lh.1, fun i : Fin k => lh.2 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) =
      histLaw μ σ τ k (le_trans hk hm)
  | 0, _, 0, _ => by
      simp only [histLaw]
      have h0 : Measurable (fun l : ℝ => (l, (Fin.elim0 : Hist 0))) :=
        measurable_id.prodMk measurable_const
      rw [Measure.map_map (measurable_fst.prodMk (measurable_pi_iff.2 fun i => i.elim0)) h0]
      congr 1
  | m + 1, hm, k, hk => by
      by_cases hkm : k = m + 1
      · subst hkm
        have hid : (fun lh : ℝ × Hist (m + 1) =>
            (lh.1, fun i : Fin (m + 1) => lh.2 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) = id := by
          funext ⟨l, h⟩; exact Prod.ext rfl (funext fun i => rfl)
        rw [hid, Measure.map_id]
      have hk' : k ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne hk hkm)
      let q : Fin n := ⟨m, Nat.lt_of_succ_le hm⟩
      haveI := histLaw_isProb μ σ τ m (Nat.le_of_succ_le hm)
      haveI := σ.isMarkov q
      haveI := τ.isMarkov q
      have hpm : Measurable (fun lh : ℝ × Hist (m + 1) =>
          (lh.1, fun i : Fin k => lh.2 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) :=
        measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
          (measurable_pi_apply (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin (m + 1))).comp measurable_snd)
      have hpm' : Measurable (fun lh : ℝ × Hist m =>
          (lh.1, fun i : Fin k => lh.2 ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩)) :=
        measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
          (measurable_pi_apply (⟨i.val, lt_of_lt_of_le i.isLt hk'⟩ : Fin m)).comp measurable_snd)
      simp only [histLaw]
      rw [Measure.map_bind (Kernel.aemeasurable _) hpm.aemeasurable]
      have hstep : ∀ lh : ℝ × Hist m,
          (stepKernel σ τ q lh).map (fun lh' => (lh'.1, fun i : Fin k => lh'.2 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) =
          Measure.dirac (lh.1, fun i : Fin k => lh.2 ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩) := by
        intro lh
        have hmeas_g : Measurable (fun x : (ℝ × Hist m) × (Order × ℝ) =>
            (x.1.1, snocHist x.1.2 x.2)) :=
          (measurable_fst.comp measurable_fst).prodMk
            ((measurable_snocHist m).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        dsimp only [stepKernel]
        rw [Kernel.map_apply _ hmeas_g, Measure.map_map hpm hmeas_g]
        have hcomp : (fun lh' : ℝ × Hist (m + 1) =>
            (lh'.1, fun i : Fin k => lh'.2 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) ∘
            (fun x : (ℝ × Hist m) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) =
            fun x => (x.1.1, fun i : Fin k => x.1.2 ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩) := by
          funext ⟨⟨l, h⟩, ⟨u, p⟩⟩
          refine Prod.ext rfl (funext fun i => ?_)
          exact @Fin.snoc_castSucc m (fun _ => Order × ℝ) (u, p) h ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩
        rw [hcomp]
        have hm' : Measurable (fun x : (ℝ × Hist m) × (Order × ℝ) =>
            (x.1.1, fun i : Fin k => x.1.2 ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩)) :=
          hpm'.comp measurable_fst
        ext s hs
        rw [Measure.map_apply hm' hs, Kernel.prod_apply, Kernel.id_apply,
          Measure.prod_apply (hm' hs), lintegral_dirac, Measure.dirac_apply' _ hs]
        by_cases hmem : (lh.1, fun i : Fin k => lh.2 ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩) ∈ s
        · simp [hmem, Set.preimage, measure_univ]
        · simp [hmem, Set.preimage]
      calc (histLaw μ σ τ m (Nat.le_of_succ_le hm)).bind
              (fun lh => (stepKernel σ τ q lh).map (fun lh' => (lh'.1, fun i : Fin k => lh'.2 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)))
          = (histLaw μ σ τ m (Nat.le_of_succ_le hm)).bind
              (fun lh => Measure.dirac (lh.1, fun i : Fin k => lh.2 ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩)) := by
            congr 1; funext lh; exact hstep lh
        _ = (histLaw μ σ τ m (Nat.le_of_succ_le hm)).map
              (fun lh => (lh.1, fun i : Fin k => lh.2 ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩)) := by
            ext s hs
            change ((Measure.dirac ∘ fun lh : ℝ × Hist m => (lh.1, fun i : Fin k => lh.2 ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩)) ∘ₘ
              histLaw μ σ τ m (Nat.le_of_succ_le hm)) s = _
            rw [Measure.bind_apply hs (Measure.measurable_dirac.comp hpm').aemeasurable,
              Measure.map_apply hpm' hs]
            have hdir : ∀ (a : ℝ × Hist m),
                Measure.dirac (a.1, fun i : Fin k => a.2 ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩) s =
                Set.indicator s (1 : (ℝ × (Fin k → Order × ℝ)) → ENNReal)
                  (a.1, fun i : Fin k => a.2 ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩) :=
              fun _ => Measure.dirac_apply' _ hs
            dsimp only [Function.comp_apply]
            rw [lintegral_congr hdir]
            have hfn : ∀ (a : ℝ × Hist m),
                Set.indicator s (1 : (ℝ × (Fin k → Order × ℝ)) → ENNReal)
                  (a.1, fun i : Fin k => a.2 ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩) =
                Set.indicator ((fun a : ℝ × Hist m => (a.1, fun i : Fin k => a.2 ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩)) ⁻¹' s) 1 a := by
              intro a; by_cases hm : (a.1, fun i : Fin k => a.2 ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩) ∈ s <;> simp [hm, Set.mem_preimage]
            rw [lintegral_congr hfn, lintegral_indicator_one (hpm' hs)]
        _ = histLaw μ σ τ k (le_trans hk hm) :=
            histLaw_map_histPrefix μ σ τ m (Nat.le_of_succ_le hm) k hk'

/-- Under `fairCoinLaw μ τ`, for any round `q` and any measurable event `A` depending on
`(L, h_{<q})`, `∫_{histPrefix q ∈ A} orderSign u_q * (p_q - pbar_q) dQ = 0`. -/
lemma fairCoin_setIntegral_diff_eq_zero {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (τ : Strat2 n) (hfix : FixedOrderInt τ) (pbar : PurePrice n) (q : Fin n)
    {A : Set (ℝ × Hist q.val)} (hA : MeasurableSet A) :
    ∫ lh in {lh : ℝ × Hist n | histPrefix q.val (le_of_lt q.isLt) lh ∈ A},
      orderSign (lh.2 q).1 *
        ((lh.2 q).2 - pbar q (fun i => (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1))
      ∂(fairCoinLaw μ τ) = 0 := by
  let Q := fairCoinLaw μ τ
  haveI : IsProbabilityMeasure Q := histLaw_isProb μ (fairCoinStrat1 n) τ n le_rfl
  haveI : IsProbabilityMeasure (histLaw μ (fairCoinStrat1 n) τ q.val (le_of_lt q.isLt)) :=
    histLaw_isProb μ (fairCoinStrat1 n) τ q.val (le_of_lt q.isLt)
  haveI : IsProbabilityMeasure (histLaw μ (fairCoinStrat1 n) τ (q.val + 1) (Nat.succ_le_of_lt q.isLt)) :=
    histLaw_isProb μ (fairCoinStrat1 n) τ (q.val + 1) (Nat.succ_le_of_lt q.isLt)
  haveI := τ.isMarkov q
  -- Integrand depending only on `Hist (q.val + 1)`.
  let f : ℝ × Hist (q.val + 1) → ℝ := fun lh =>
    Set.indicator A (fun _ => (1 : ℝ)) (histPrefix q.val (Nat.le_succ q.val) lh) *
      (orderSign (lh.2 (Fin.last q.val)).1 *
        ((lh.2 (Fin.last q.val)).2 - pbar q (fun i => (lh.2 i.castSucc).1)))
  have hf_meas : Measurable f := by
    refine ((measurable_const.indicator hA).comp (measurable_histPrefix q.val (Nat.le_succ q.val))).mul ?_
    exact ((measurable_of_finite orderSign).comp (measurable_fst.comp ((measurable_pi_apply (Fin.last q.val)).comp measurable_snd))).mul
      ((measurable_snd.comp ((measurable_pi_apply (Fin.last q.val)).comp measurable_snd)).sub
        ((measurable_of_finite (pbar q)).comp
          (measurable_pi_iff.2 fun i => measurable_fst.comp ((measurable_pi_apply i.castSucc).comp measurable_snd))))
  -- Show `f` is integrable under `histLaw ... (q.val + 1)` using `fixedOrderInt_implies_onPathInt`.
  have honQ := fixedOrderInt_implies_onPathInt μ (fairCoinStrat1 n) τ hfix q
  have hproj := histLaw_map_histPrefix μ (fairCoinStrat1 n) τ n le_rfl (q.val + 1) (Nat.succ_le_of_lt q.isLt)
  have hf_int_n : Integrable (fun lh : ℝ × Hist n => f (histPrefix (q.val + 1) (Nat.succ_le_of_lt q.isLt) lh)) Q := by
    let B := Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩ (fun v : OrderSeq q.val => |pbar q v|)
    have hpb_int : Integrable (fun lh : ℝ × Hist n =>
        pbar q (fun i => (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1)) Q := by
      have hm : Measurable (fun lh : ℝ × Hist n =>
          pbar q (fun i => (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1)) :=
        (measurable_of_finite (pbar q)).comp
          (measurable_pi_iff.2 fun i : Fin q.val =>
            measurable_fst.comp ((measurable_pi_apply (⟨i.val, lt_trans i.isLt q.isLt⟩ : Fin n)).comp measurable_snd))
      exact Integrable.of_bound hm.aestronglyMeasurable B
        (ae_of_all _ fun lh => (Real.norm_eq_abs _).trans_le
          (Finset.le_sup' (f := fun v => |pbar q v|) (Finset.mem_univ _)))
    have hdiff_int := honQ.sub hpb_int
    refine hdiff_int.norm.mono' (hf_meas.comp (measurable_histPrefix (q.val + 1) (Nat.succ_le_of_lt q.isLt))).aestronglyMeasurable
      (ae_of_all _ fun lh => ?_)
    dsimp only [f, histPrefix]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hs1 : |orderSign (lh.2 ⟨(Fin.last q.val).val, lt_of_lt_of_le (Fin.last q.val).isLt (Nat.succ_le_of_lt q.isLt)⟩).1| = 1 := by
      simp only [Fin.val_last]; cases (lh.2 q).1 <;> simp [orderSign]
    have hind : |Set.indicator A (fun _ => (1 : ℝ)) (lh.1, fun i => lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩)| ≤ 1 := by
      by_cases hm : (lh.1, fun i : Fin q.val => lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩) ∈ A
      · simp [Set.indicator_of_mem hm]
      · simp [Set.indicator_of_notMem hm]
    rw [hs1, one_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hind
  have hf_int_q1 : Integrable f (histLaw μ (fairCoinStrat1 n) τ (q.val + 1) (Nat.succ_le_of_lt q.isLt)) := by
    rw [← hproj]
    exact (integrable_map_measure hf_meas.aestronglyMeasurable
      (measurable_histPrefix (q.val + 1) (Nat.succ_le_of_lt q.isLt)).aemeasurable).2 hf_int_n
  -- Push the integral down to round `q.val + 1`, then evaluate the inner `fairCoin` integral = 0!
  have hLHS : ∫ lh in {lh : ℝ × Hist n | histPrefix q.val (le_of_lt q.isLt) lh ∈ A},
        orderSign (lh.2 q).1 *
          ((lh.2 q).2 - pbar q (fun i => (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1)) ∂Q =
      ∫ lh, f lh ∂(histLaw μ (fairCoinStrat1 n) τ (q.val + 1) (Nat.succ_le_of_lt q.isLt)) := by
    have hE_meas : MeasurableSet {lh : ℝ × Hist n | histPrefix q.val (le_of_lt q.isLt) lh ∈ A} :=
      (measurable_histPrefix q.val (le_of_lt q.isLt)) hA
    rw [← integral_indicator hE_meas]
    have hfn_eq : (fun lh : ℝ × Hist n => f (histPrefix (q.val + 1) (Nat.succ_le_of_lt q.isLt) lh)) =
        Set.indicator {lh : ℝ × Hist n | histPrefix q.val (le_of_lt q.isLt) lh ∈ A}
          (fun lh => orderSign (lh.2 q).1 *
            ((lh.2 q).2 - pbar q (fun i => (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1))) := by
      ext lh; dsimp only [f, histPrefix]
      by_cases hm : (lh.1, fun i : Fin q.val => lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩) ∈ A
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (show lh ∈ {lh : ℝ × Hist n | (lh.1, fun i : Fin q.val => lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩) ∈ A} from hm)]
        simp only [one_mul, Fin.val_last, Fin.val_castSucc]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (show lh ∉ {lh : ℝ × Hist n | (lh.1, fun i : Fin q.val => lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩) ∈ A} from hm)]
        simp only [zero_mul]
    rw [← hfn_eq]
    have hmap_eq : ∫ lh, f lh ∂(Q.map (histPrefix (q.val + 1) (Nat.succ_le_of_lt q.isLt))) =
        ∫ lh, f (histPrefix (q.val + 1) (Nat.succ_le_of_lt q.isLt) lh) ∂Q :=
      integral_map (measurable_histPrefix (q.val + 1) (Nat.succ_le_of_lt q.isLt)).aemeasurable
        hf_meas.aestronglyMeasurable
    rw [← hmap_eq]
    exact congrArg (fun ν : Measure (ℝ × Hist (q.val + 1)) => ∫ lh, f lh ∂ν) hproj
  rw [hLHS]
  -- Evaluate `∫ f d(bind)` using `Kernel.integral_comp` + Fubini over `fairCoin × τ.kernel q`.
  haveI : IsMarkovKernel ((fairCoinStrat1 n).kernel q) := (fairCoinStrat1 n).isMarkov q
  haveI : IsMarkovKernel (τ.kernel q) := τ.isMarkov q
  haveI : IsMarkovKernel (stepKernel (fairCoinStrat1 n) τ q) := by
    unfold stepKernel
    refine Kernel.IsMarkovKernel.map _ ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snocHist q.val).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  simp only [histLaw]
  have hcomp_eq : (stepKernel (fairCoinStrat1 n) τ q) ∘ₘ (histLaw μ (fairCoinStrat1 n) τ q.val (le_of_lt q.isLt)) =
      ((stepKernel (fairCoinStrat1 n) τ q) ∘ₖ (Kernel.const Unit (histLaw μ (fairCoinStrat1 n) τ q.val (le_of_lt q.isLt)))) () := by
    ext s hs; rw [Measure.bind_apply hs (Kernel.aemeasurable _), Kernel.comp_apply' _ _ _ hs, Kernel.const_apply]
  have hf_int_comp : Integrable f
      (((stepKernel (fairCoinStrat1 n) τ q) ∘ₖ (Kernel.const Unit (histLaw μ (fairCoinStrat1 n) τ q.val (le_of_lt q.isLt)))) ()) := by
    rwa [← hcomp_eq]
  rw [hcomp_eq, Kernel.integral_comp hf_int_comp, Kernel.const_apply]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hf_int_comp.ae_of_comp] with x hx
  have hmeas_g : Measurable (fun y : (ℝ × Hist q.val) × (Order × ℝ) =>
      (y.1.1, snocHist y.1.2 y.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snocHist q.val).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  dsimp only [stepKernel] at hx ⊢
  rw [Kernel.map_apply _ hmeas_g, integral_map hmeas_g.aemeasurable hf_meas.aestronglyMeasurable,
    Kernel.prod_apply, Kernel.id_apply]
  have h1 : Integrable (f ∘ fun y : (ℝ × Hist q.val) × (Order × ℝ) => (y.1.1, snocHist y.1.2 y.2))
      ((Measure.dirac x).prod ((((fairCoinStrat1 n).kernel q ×ₖ (τ.kernel q).comap Prod.fst measurable_fst).comap Prod.swap measurable_swap) x)) := by
    have := (integrable_map_measure hf_meas.aestronglyMeasurable hmeas_g.aemeasurable).1
      (by rwa [Kernel.map_apply _ hmeas_g] at hx)
    rwa [Kernel.prod_apply, Kernel.id_apply] at this
  rw [MeasureTheory.integral_prod (fun y : (ℝ × Hist q.val) × (Order × ℝ) => f (y.1.1, snocHist y.1.2 y.2)) h1, integral_dirac]
  rw [Kernel.comap_apply, Kernel.prod_apply]
  change ∫ up : Order × ℝ, f (x.1, snocHist x.2 up) ∂(fairCoin.prod (τ.kernel q x.2)) = 0
  have hsnoc_f : ∀ up : Order × ℝ, f (x.1, snocHist x.2 up) =
      Set.indicator A (fun _ => (1 : ℝ)) x *
        (orderSign up.1 * (up.2 - pbar q (fun i => (x.2 i).1))) := by
    intro ⟨u, p⟩
    dsimp only [f, histPrefix, snocHist]
    have hpre : (fun i : Fin q.val => @Fin.snoc q.val (fun _ => Order × ℝ) x.2 (u, p) i.castSucc) = x.2 := by
      funext i; exact @Fin.snoc_castSucc q.val (fun _ => Order × ℝ) (u, p) x.2 i
    have hpre1 : (fun i : Fin q.val => (@Fin.snoc q.val (fun _ => Order × ℝ) x.2 (u, p) i.castSucc).1) =
        fun i => (x.2 i).1 := by
      funext i; exact congr_arg (@Prod.fst Order ℝ) (@Fin.snoc_castSucc q.val (fun _ => Order × ℝ) (u, p) x.2 i)
    have hlast : @Fin.snoc q.val (fun _ => Order × ℝ) x.2 (u, p) (Fin.last q.val) = (u, p) :=
      Fin.snoc_last _ _
    rw [show (fun i : Fin q.val => @Fin.snoc q.val (fun _ => Order × ℝ) x.2 (u, p) ⟨i.val, lt_trans i.isLt (Nat.lt_succ_self q.val)⟩) = x.2 from hpre, hpre1, hlast]
  simp_rw [hsnoc_f]
  rw [integral_const_mul]
  suffices hprod0 : ∫ up : Order × ℝ, orderSign up.1 * (up.2 - pbar q (fun i => (x.2 i).1))
      ∂(fairCoin.prod (τ.kernel q x.2)) = 0 by
    rw [hprod0, mul_zero]
  rw [MeasureTheory.integral_prod_mul (f := orderSign)
    (g := fun p : ℝ => p - pbar q (fun i => (x.2 i).1))]
  have hcoin0 : ∫ u : Order, orderSign u ∂fairCoin = 0 := by
    rw [integral_fintype]
    · simp [Measure.real, fairCoin_singleton, orderSign]
    · exact Integrable.of_finite
  rw [hcoin0, zero_mul]

/-- Under `fairCoinLaw μ τ`, `E[orderSign (u_q) * (p_q - pbar_q)] = 0` for every `q`. -/
lemma fairCoin_integral_diff_eq_zero {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (τ : Strat2 n) (hfix : FixedOrderInt τ) (pbar : PurePrice n) (q : Fin n) :
    ∫ lh, orderSign (lh.2 q).1 *
      ((lh.2 q).2 - pbar q (fun i => (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1))
      ∂(fairCoinLaw μ τ) = 0 := by
  simpa using fairCoin_setIntegral_diff_eq_zero μ τ hfix pbar q MeasurableSet.univ

/-- Self-contained copy of `Step6.step6_martingale_diff_eq_zero_ae` (verified exit 0 in `Step6.lean`). -/
theorem step6_martingale_diff_eq_zero_ae6 {Ω : Type*} {m0 : MeasurableSpace Ω}
    (Q : Measure[m0] Ω) [IsFiniteMeasure Q]
    {n : ℕ} (ℱ : Fin (n + 1) → MeasurableSpace Ω)
    (hℱ_le : ∀ i : Fin (n + 1), ℱ i ≤ m0)
    (hℱ_mono : Monotone ℱ)
    (d : Fin n → Ω → ℝ)
    (hd_int : ∀ q : Fin n, Integrable (d q) Q)
    (hd_meas : ∀ q : Fin n, StronglyMeasurable[ℱ ⟨q.val + 1, Nat.succ_lt_succ q.isLt⟩] (d q))
    (hd_mart : ∀ (q r : Fin n), q.val ≤ r.val →
      Q[d r | ℱ ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩] =ᵐ[Q] 0)
    (hsum0 : (fun ω => ∑ q : Fin n, d q ω) =ᵐ[Q] 0) :
    ∀ q : Fin n, d q =ᵐ[Q] 0 := by
  have hpart : ∀ (k : ℕ) (hk : k ≤ n),
      (fun ω => ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val < k), d r ω) =ᵐ[Q] 0 := by
    intro k hk
    by_cases hkn : k = n
    · rw [hkn]
      have hfilt : Finset.univ.filter (fun r : Fin n => r.val < n) = Finset.univ := by
        ext r; simp
      simpa [hfilt] using hsum0
    have hklt : k < n := lt_of_le_of_ne hk hkn
    let m := ℱ ⟨k, Nat.lt_succ_of_le hk⟩
    have hm : m ≤ m0 := hℱ_le ⟨k, Nat.lt_succ_of_le hk⟩
    have hce_sum0 : Q[fun ω => ∑ r : Fin n, d r ω | m] =ᵐ[Q] 0 :=
      (condExp_congr_ae hsum0).trans (by rw [condExp_zero])
    let sLow : Finset (Fin n) := Finset.univ.filter (fun r : Fin n => r.val < k)
    let sHigh : Finset (Fin n) := Finset.univ.filter (fun r : Fin n => k ≤ r.val)
    have hsplit : (fun ω => ∑ r : Fin n, d r ω) =
        fun ω => (∑ r ∈ sLow, d r ω) + (∑ r ∈ sHigh, d r ω) := by
      ext ω
      have hdisj : Disjoint sLow sHigh := by
        rw [Finset.disjoint_left]; intro r hr1 hr2
        exact not_le_of_gt (Finset.mem_filter.1 hr1).2 (Finset.mem_filter.1 hr2).2
      have hunion : Finset.univ = sLow ∪ sHigh := by
        ext r; simp only [Finset.mem_univ, Finset.mem_union, sLow, sHigh, Finset.mem_filter,
          true_and, true_iff]
        exact lt_or_ge r.val k
      conv_lhs => rw [hunion]
      rw [Finset.sum_union hdisj]
    have hLow_sm : StronglyMeasurable[m] (fun ω => ∑ r ∈ sLow, d r ω) := by
      refine Finset.stronglyMeasurable_fun_sum sLow fun r hr => ?_
      have hrm : (⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ : Fin (n + 1)) ≤ ⟨k, Nat.lt_succ_of_le hk⟩ :=
        (Finset.mem_filter.1 hr).2
      exact (hd_meas r).mono (hℱ_mono hrm)
    have hint_sum : ∀ s : Finset (Fin n), Integrable (fun ω => ∑ r ∈ s, d r ω) Q := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha iht =>
        have : (fun ω => ∑ r ∈ insert a t, d r ω) = fun ω => d a ω + ∑ r ∈ t, d r ω := by
          ext ω; exact Finset.sum_insert ha
        rw [this]; exact (hd_int a).add iht
    have hLow_int := hint_sum sLow
    have hHigh_int := hint_sum sHigh
    have hce_high : Q[fun ω => ∑ r ∈ sHigh, d r ω | m] =ᵐ[Q] 0 := by
      have hind : ∀ s : Finset (Fin n), (∀ r ∈ s, Q[d r | m] =ᵐ[Q] 0) →
          Q[fun ω => ∑ r ∈ s, d r ω | m] =ᵐ[Q] 0 := by
        intro s; induction s using Finset.induction_on with
        | empty => intro _; simp; rfl
        | @insert a t ha iht =>
          intro hs
          have hfn : (fun ω => ∑ r ∈ insert a t, d r ω) = fun ω => d a ω + ∑ r ∈ t, d r ω := by
            ext ω; exact Finset.sum_insert ha
          rw [hfn]
          refine (condExp_add (hd_int a) (hint_sum t) m).trans ?_
          filter_upwards [hs a (Finset.mem_insert_self a t),
            iht (fun r hr => hs r (Finset.mem_insert_of_mem hr))] with ω h1 h2
          simp [h1, h2]
      exact hind sHigh fun r hr => hd_mart ⟨k, hklt⟩ r (Finset.mem_filter.1 hr).2
    have hce_low : Q[fun ω => ∑ r ∈ sLow, d r ω | m] =ᵐ[Q] fun ω => ∑ r ∈ sLow, d r ω := by
      rw [condExp_of_stronglyMeasurable hm hLow_sm hLow_int]
    have hadd : Q[fun ω => (∑ r ∈ sLow, d r ω) + (∑ r ∈ sHigh, d r ω) | m] =ᵐ[Q]
        fun ω => (∑ r ∈ sLow, d r ω) + 0 := by
      refine (condExp_add hLow_int hHigh_int m).trans ?_
      filter_upwards [hce_low, hce_high] with ω h1 h2; simp [h1, h2]
    rw [hsplit] at hce_sum0
    filter_upwards [hce_sum0, hadd] with ω h1 h2
    have := h2.symm.trans h1; simpa using this
  intro q
  have h1 := hpart (q.val + 1) (Nat.succ_le_of_lt q.isLt)
  have h0 := hpart q.val (le_of_lt q.isLt)
  filter_upwards [h1, h0] with ω hω1 hω0
  have hstep :
      (∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val < q.val + 1), d r ω) =
      (∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val < q.val), d r ω) + d q ω := by
    have hins : Finset.univ.filter (fun r : Fin n => r.val < q.val + 1) =
        insert q (Finset.univ.filter (fun r : Fin n => r.val < q.val)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hr
        rcases Nat.lt_succ_iff_lt_or_eq.1 hr with h | h
        · exact Or.inr h
        · exact Or.inl (Fin.ext h)
      · rintro (rfl | h)
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt h
    rw [hins, Finset.sum_insert (by simp), add_comm]
  have hω1' : ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val < q.val + 1), d r ω = 0 := hω1
  have hω0' : ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val < q.val), d r ω = 0 := hω0
  linarith

/-! ### History-marginal Step 5 (`step5_hist_zero_imp` and `fairCoinHist_ac_histMarg`)

To eliminate `hpos` (which required `σ.kernel q (h, L) {u} > 0` conditional on `L` and is
false for threshold strategies in `n = 1`), we run Step 5 and Step 6 on the **history marginal**
`P_H = (gameLaw μ σ τ).map Prod.snd`. Because `l * S(ω)` cancels out of
`totalGain = pureM pbar l ≥ l * S(ω) - pureA pbar ω`, `∑ d_q ≤ 0` holds `P_H`-a.s., and
`Q_H ≪ P_H` follows from Step 5 on histories (`step5_hist_zero_imp`). -/

private lemma H_sub_le_of_deriv_ge6 {H : ℝ → ℝ} {ε : ℝ}
    (hdiff : Differentiable ℝ H) (hε : ∀ x : ℝ, ε ≤ deriv H x)
    (x M : ℝ) (hM : 0 ≤ M) :
    H (x - M) ≤ H x - ε * M := by
  by_cases hM0 : M = 0
  · subst hM0; simp
  have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
  have hlt : x - M < x := by linarith
  obtain ⟨c, _, hs⟩ := exists_deriv_eq_slope H hlt
    hdiff.continuous.continuousOn hdiff.differentiableOn
  have hge : ε ≤ (H x - H (x - M)) / M := by
    have h1 := hε c
    rw [hs] at h1
    have hsub : x - (x - M) = M := by ring
    rwa [hsub] at h1
  have := (le_div_iff₀ hMpos).1 hge
  linarith

/-- Truncate a history `h : Hist r` to length `k` (when `k ≤ r`). -/
def histTrunc6 {r k : ℕ} (hkr : k ≤ r) (h : Hist r) : Hist k :=
  fun i => h ⟨i.val, lt_of_lt_of_le i.isLt hkr⟩

lemma measurable_histTrunc6 {r k : ℕ} (hkr : k ≤ r) :
    Measurable (histTrunc6 (r := r) hkr) :=
  measurable_pi_iff.2 fun i =>
    measurable_pi_apply (⟨i.val, lt_of_lt_of_le i.isLt hkr⟩ : Fin r)

open scoped Classical in
/-- History-triggered deviation `τ^{q, E, u, M}` of Player 2:
- For `r < q`: play `τ.kernel r`.
- For `r = q`: if `histTrunc6 hqr h ∈ E`, quote `if u then M else -M`; else play `τ.kernel q`.
- For `r > q`: if `histTrunc6 hqr h ∈ E`, quote `1/2`; else play `τ.kernel r`. -/
noncomputable def histDevStrat2 {n : ℕ} (τ : Strat2 n) (q : Fin n)
    (E : Set (Hist q.val)) (hE : MeasurableSet E)
    (u : Order) (M : ℝ) : Strat2 n where
  kernel r :=
    if hlt : r.val < q.val then τ.kernel r
    else
      let hqr : q.val ≤ r.val := le_of_not_gt hlt
      let S : Set (Hist r.val) := histTrunc6 hqr ⁻¹' E
      have hS : MeasurableSet S := measurable_histTrunc6 hqr hE
      let c : ℝ := if r.val = q.val then (if u then M else -M) else (1 : ℝ) / 2
      Kernel.piecewise hS (Kernel.deterministic (fun _ => c) measurable_const) (τ.kernel r)
  isMarkov r := by
    by_cases hlt : r.val < q.val
    · rw [dif_pos hlt]; exact τ.isMarkov r
    · rw [dif_neg hlt]
      have := τ.isMarkov r
      refine ⟨fun h => ?_⟩
      rw [Kernel.piecewise_apply]
      split_ifs <;> infer_instance

lemma histDevStrat2_kernel_of_lt {n : ℕ} (τ : Strat2 n) (q : Fin n)
    (E : Set (Hist q.val)) (hE : MeasurableSet E) (u : Order) (M : ℝ)
    {r : Fin n} (hlt : r.val < q.val) :
    (histDevStrat2 τ q E hE u M).kernel r = τ.kernel r := by
  dsimp only [histDevStrat2]; exact dif_pos hlt

lemma histDevStrat2_kernel_of_ge_mem {n : ℕ} (τ : Strat2 n) (q : Fin n)
    (E : Set (Hist q.val)) (hE : MeasurableSet E) (u : Order) (M : ℝ)
    {r : Fin n} (hqr : q.val ≤ r.val) {h : Hist r.val}
    (hh : histTrunc6 hqr h ∈ E) :
    (histDevStrat2 τ q E hE u M).kernel r h =
      Measure.dirac (if r.val = q.val then (if u then M else -M) else (1 : ℝ) / 2) := by
  classical
  dsimp only [histDevStrat2]
  rw [dif_neg (not_lt_of_ge hqr), Kernel.piecewise_apply]
  have hmem : h ∈ histTrunc6 hqr ⁻¹' E := hh
  rw [ite_eq_left hmem, Kernel.deterministic_apply]

lemma histDevStrat2_kernel_of_ge_notMem {n : ℕ} (τ : Strat2 n) (q : Fin n)
    (E : Set (Hist q.val)) (hE : MeasurableSet E) (u : Order) (M : ℝ)
    {r : Fin n} (hqr : q.val ≤ r.val) {h : Hist r.val}
    (hh : histTrunc6 hqr h ∉ E) :
    (histDevStrat2 τ q E hE u M).kernel r h = τ.kernel r h := by
  classical
  dsimp only [histDevStrat2]
  rw [dif_neg (not_lt_of_ge hqr), Kernel.piecewise_apply]
  have hnotMem : h ∉ histTrunc6 hqr ⁻¹' E := hh
  rw [ite_eq_right hnotMem]

lemma fixedPricePrefixLaw_map_coord6 {n : ℕ} (τ' : Strat2 n) (ω : OrderSeq n) (r : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n) (hrk : r.val < k),
      (fixedPricePrefixLaw τ' ω k hk).map (fun ps => ps ⟨r.val, hrk⟩) =
      (fixedPricePrefixLaw τ' ω (r.val + 1) (Nat.succ_le_of_lt r.isLt)).map
        (fun ps => ps ⟨r.val, Nat.lt_succ_self r.val⟩)
  | 0, _, hrk => absurd hrk (Nat.not_lt_zero _)
  | k + 1, hk, hrk => by
      by_cases heq : r.val = k
      · subst heq; rfl
      have hrk' : r.val < k := lt_of_le_of_ne (Nat.lt_succ_iff.1 hrk) heq
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      have := τ'.isMarkov ⟨k, Nat.lt_of_succ_le hk⟩
      haveI : IsProbabilityMeasure (fixedPricePrefixLaw τ' ω k hk') := by
        have := prefixPriceLaw_isProb τ' k hk'
          (fun i => ω ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩)
        rwa [prefixPriceLaw_eq_fixed τ' ω k hk'] at this
      have hm_r : Measurable (fun ps : Fin (k + 1) → ℝ => ps ⟨r.val, hrk⟩) :=
        measurable_pi_apply (⟨r.val, hrk⟩ : Fin (k + 1))
      have hm_r' : Measurable (fun ps : Fin k → ℝ => ps ⟨r.val, hrk'⟩) :=
        measurable_pi_apply (⟨r.val, hrk'⟩ : Fin k)
      simp only [fixedPricePrefixLaw]
      rw [Measure.map_bind (Kernel.aemeasurable _) hm_r.aemeasurable]
      have hstep : ∀ ps : Fin k → ℝ,
          (fixedStepKernel τ' ω ⟨k, Nat.lt_of_succ_le hk⟩ ps).map (fun ps' => ps' ⟨r.val, hrk⟩) =
          Measure.dirac (ps ⟨r.val, hrk'⟩) := by
        intro ps
        dsimp only [fixedStepKernel]
        rw [Kernel.map_apply _ (measurable_snocPrice k),
          Measure.map_map hm_r (measurable_snocPrice k)]
        have hcomp : (fun ps' : Fin (k + 1) → ℝ => ps' ⟨r.val, hrk⟩) ∘
            (fun x : (Fin k → ℝ) × ℝ => snocPrice x.1 x.2) = fun x => x.1 ⟨r.val, hrk'⟩ := by
          funext ⟨p, y⟩; exact @Fin.snoc_castSucc k (fun _ => ℝ) y p ⟨r.val, hrk'⟩
        rw [hcomp]
        have hm_fst : Measurable (fun x : (Fin k → ℝ) × ℝ => x.1 ⟨r.val, hrk'⟩) :=
          hm_r'.comp measurable_fst
        ext s hs
        rw [Measure.map_apply hm_fst hs, Kernel.prod_apply, Kernel.id_apply,
          Measure.prod_apply (hm_fst hs), lintegral_dirac, Measure.dirac_apply' _ hs]
        by_cases hmem : ps ⟨r.val, hrk'⟩ ∈ s <;> simp [hmem, Set.preimage, measure_univ]
      calc (fixedPricePrefixLaw τ' ω k hk').bind
              (fun ps => (fixedStepKernel τ' ω ⟨k, Nat.lt_of_succ_le hk⟩ ps).map
                (fun ps' => ps' ⟨r.val, hrk⟩))
          = (fixedPricePrefixLaw τ' ω k hk').bind (fun ps => Measure.dirac (ps ⟨r.val, hrk'⟩)) := by
            congr 1; funext ps; exact hstep ps
        _ = (fixedPricePrefixLaw τ' ω k hk').map (fun ps => ps ⟨r.val, hrk'⟩) := by
            have hdm : AEMeasurable (fun ps : Fin k → ℝ => Measure.dirac (ps ⟨r.val, hrk'⟩))
                (fixedPricePrefixLaw τ' ω k hk') :=
              (Measure.measurable_dirac.comp hm_r').aemeasurable
            ext s hs
            rw [Measure.bind_apply hs hdm, Measure.map_apply hm_r' hs]
            simp_rw [Measure.dirac_apply' _ hs]
            change ∫⁻ a, ((fun ps : Fin k → ℝ => ps ⟨r.val, hrk'⟩) ⁻¹' s).indicator
              (fun _ => (1 : ENNReal)) a ∂_ = _
            rw [lintegral_indicator (hm_r' hs), lintegral_one, Measure.restrict_apply_univ]
        _ = _ := fixedPricePrefixLaw_map_coord6 τ' ω r k hk' hrk'

lemma fixedPricePrefixLaw_histDevStrat2_restrict_compl {n : ℕ} (τ : Strat2 n) (q : Fin n)
    (E : Set (Hist q.val)) (hE : MeasurableSet E) (u : Order) (M : ℝ) (ω : OrderSeq n) :
    ∀ (k : ℕ) (hk : k ≤ n),
      let S : Set (Fin k → ℝ) :=
        if hqk : q.val ≤ k then
          {ps | histTrunc6 hqk (zipHist (fun i => ω ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) ps) ∉ E}
        else Set.univ
      (fixedPricePrefixLaw (histDevStrat2 τ q E hE u M) ω k hk).restrict S =
      (fixedPricePrefixLaw τ ω k hk).restrict S
  | 0, _ => by
      intro S
      by_cases hq0 : q.val ≤ 0
      · have hq0' : q.val = 0 := Nat.eq_zero_of_le_zero hq0
        simp only [fixedPricePrefixLaw]
      · simp only [fixedPricePrefixLaw]
  | k + 1, hk => by
      let τ' := histDevStrat2 τ q E hE u M
      have ih := fixedPricePrefixLaw_histDevStrat2_restrict_compl τ q E hE u M ω k (Nat.le_of_succ_le hk)
      have := τ.isMarkov ⟨k, Nat.lt_of_succ_le hk⟩
      have := τ'.isMarkov ⟨k, Nat.lt_of_succ_le hk⟩
      by_cases hlt : k < q.val
      · have hker : fixedStepKernel τ' ω ⟨k, Nat.lt_of_succ_le hk⟩ =
            fixedStepKernel τ ω ⟨k, Nat.lt_of_succ_le hk⟩ := by
          dsimp only [fixedStepKernel]
          rw [histDevStrat2_kernel_of_lt τ q E hE u M (r := ⟨k, Nat.lt_of_succ_le hk⟩) hlt]
        have hnot' : ¬(q.val ≤ k) := by omega
        have ih' : fixedPricePrefixLaw τ' ω k (Nat.le_of_succ_le hk) =
            fixedPricePrefixLaw τ ω k (Nat.le_of_succ_le hk) := by
          simpa [hnot'] using ih
        have hfull : fixedPricePrefixLaw τ' ω (k + 1) hk =
            fixedPricePrefixLaw τ ω (k + 1) hk := by
          change (fixedPricePrefixLaw τ' ω k (Nat.le_of_succ_le hk)).bind
              (fixedStepKernel τ' ω ⟨k, Nat.lt_of_succ_le hk⟩) =
            (fixedPricePrefixLaw τ ω k (Nat.le_of_succ_le hk)).bind
              (fixedStepKernel τ ω ⟨k, Nat.lt_of_succ_le hk⟩)
          rw [ih', hker]
        exact congrArg (fun ν => ν.restrict _) hfull
      · have hqk : q.val ≤ k := le_of_not_gt hlt
        have hqk1 : q.val ≤ k + 1 := Nat.le_succ_of_le hqk
        simp only [hqk1, dite_true]
        let Sk : Set (Fin k → ℝ) :=
          {ps | histTrunc6 hqk (zipHist (fun i => ω ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩) ps) ∉ E}
        let Sk1 : Set (Fin (k + 1) → ℝ) :=
          {ps | histTrunc6 hqk1 (zipHist (fun i => ω ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) ps) ∉ E}
        have hSk_m : MeasurableSet Sk :=
          ((measurable_histTrunc6 hqk).comp (measurable_zipHist _)) hE.compl
        have hSk1_m : MeasurableSet Sk1 :=
          ((measurable_histTrunc6 hqk1).comp (measurable_zipHist _)) hE.compl
        have ih' : (fixedPricePrefixLaw τ' ω k (Nat.le_of_succ_le hk)).restrict Sk =
            (fixedPricePrefixLaw τ ω k (Nat.le_of_succ_le hk)).restrict Sk := by
          simpa [hqk] using ih
        ext A hA
        rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
        simp only [fixedPricePrefixLaw]
        rw [Measure.bind_apply (hA.inter hSk1_m) (Kernel.aemeasurable _),
          Measure.bind_apply (hA.inter hSk1_m) (Kernel.aemeasurable _)]
        have htr_snoc : ∀ (ps : Fin k → ℝ) (p : ℝ),
            histTrunc6 hqk1 (zipHist (fun i => ω ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) (snocPrice ps p)) =
            histTrunc6 hqk (zipHist (fun i => ω ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩) ps) := by
          intro ps p; funext i
          exact Prod.ext rfl (@Fin.snoc_castSucc k (fun _ => ℝ) p ps ⟨i.val, lt_of_lt_of_le i.isLt hqk⟩)
        have hstep_eq : ∀ (τ0 : Strat2 n),
            ∀ ps : Fin k → ℝ,
              (fixedStepKernel τ0 ω ⟨k, Nat.lt_of_succ_le hk⟩ ps) (A ∩ Sk1) =
              Sk.indicator (fun ps => (fixedStepKernel τ0 ω ⟨k, Nat.lt_of_succ_le hk⟩ ps) (A ∩ Sk1)) ps := by
          intro τ0 ps
          have := τ0.isMarkov ⟨k, Nat.lt_of_succ_le hk⟩
          by_cases hmem : ps ∈ Sk
          · rw [Set.indicator_of_mem hmem]
          · rw [Set.indicator_of_notMem hmem]
            dsimp only [fixedStepKernel]
            rw [Kernel.map_apply _ (measurable_snocPrice k),
              Measure.map_apply (measurable_snocPrice k) (hA.inter hSk1_m),
              Kernel.prod_apply, Kernel.id_apply,
              Measure.prod_apply ((measurable_snocPrice k) (hA.inter hSk1_m)), lintegral_dirac]
            have hemp : Prod.mk ps ⁻¹' ((fun x : (Fin k → ℝ) × ℝ => snocPrice x.1 x.2) ⁻¹' (A ∩ Sk1)) = ∅ := by
              ext p; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
              rintro ⟨_, hp⟩
              exact hmem (by simpa [Sk, Sk1, htr_snoc ps p] using hp)
            rw [hemp, measure_empty]
        have hker_agree : ∀ ps ∈ Sk,
            fixedStepKernel τ' ω ⟨k, Nat.lt_of_succ_le hk⟩ ps =
            fixedStepKernel τ ω ⟨k, Nat.lt_of_succ_le hk⟩ ps := by
          intro ps hps
          have hkt : τ'.kernel ⟨k, Nat.lt_of_succ_le hk⟩
              (fun i : Fin k => (ω ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩, ps i)) =
              τ.kernel ⟨k, Nat.lt_of_succ_le hk⟩
              (fun i : Fin k => (ω ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩, ps i)) :=
            histDevStrat2_kernel_of_ge_notMem τ q E hE u M hqk hps
          ext s hs
          dsimp only [fixedStepKernel]
          rw [Kernel.map_apply _ (measurable_snocPrice k), Kernel.map_apply _ (measurable_snocPrice k),
            Measure.map_apply (measurable_snocPrice k) hs, Measure.map_apply (measurable_snocPrice k) hs,
            Kernel.prod_apply, Kernel.prod_apply, Kernel.id_apply,
            Kernel.comap_apply, Kernel.comap_apply, hkt]
        rw [lintegral_congr (hstep_eq τ'), lintegral_indicator hSk_m]
        conv_rhs => rw [lintegral_congr (hstep_eq τ), lintegral_indicator hSk_m]
        have hcongr_k : ∀ ps ∈ Sk,
            (fixedStepKernel τ' ω ⟨k, Nat.lt_of_succ_le hk⟩ ps) (A ∩ Sk1) =
            (fixedStepKernel τ ω ⟨k, Nat.lt_of_succ_le hk⟩ ps) (A ∩ Sk1) :=
          fun ps hps => by rw [hker_agree ps hps]
        rw [setLIntegral_congr_fun hSk_m hcongr_k, ih']

/-- `histDevStrat2` preserves `FixedOrderInt` (on `E^c` it matches `τ`; on `E` it quotes a
constant `c`, so each coordinate marginal is bounded by `(fixedPriceLaw τ ω).map (· r) + δ_c`). -/
lemma fixedPriceLaw_histDevStrat2_int {n : ℕ} (τ : Strat2 n) (q : Fin n)
    (E : Set (Hist q.val)) (hE : MeasurableSet E) (u : Order) (M : ℝ) :
    FixedOrderInt τ → FixedOrderInt (histDevStrat2 τ q E hE u M) := by
  intro hfix ω r
  let τ' := histDevStrat2 τ q E hE u M
  have hm_rn : Measurable (fun ps : Fin n → ℝ => ps r) := measurable_pi_apply r
  by_cases hlt : r.val < q.val
  · have hpref : ∀ (k : ℕ) (hk : k ≤ n), k ≤ q.val →
        fixedPricePrefixLaw τ' ω k hk = fixedPricePrefixLaw τ ω k hk := by
      intro k
      induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
          intro hk hkq
          have ih' := ih (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hkq)
          have hker : fixedStepKernel τ' ω ⟨k, Nat.lt_of_succ_le hk⟩ =
              fixedStepKernel τ ω ⟨k, Nat.lt_of_succ_le hk⟩ := by
            dsimp only [fixedStepKernel]
            rw [histDevStrat2_kernel_of_lt τ q E hE u M (r := ⟨k, Nat.lt_of_succ_le hk⟩) (Nat.lt_of_succ_le hkq)]
          simp only [fixedPricePrefixLaw, ih', hker]
    have hmap_eq : (fixedPriceLaw τ' ω).map (fun ps => ps r) =
        (fixedPriceLaw τ ω).map (fun ps => ps r) := by
      unfold fixedPriceLaw
      rw [fixedPricePrefixLaw_map_coord6 τ' ω r n le_rfl r.isLt,
        fixedPricePrefixLaw_map_coord6 τ ω r n le_rfl r.isLt,
        hpref (r.val + 1) (Nat.succ_le_of_lt r.isLt) (Nat.succ_le_of_lt hlt)]
    have hτ := (integrable_map_measure measurable_id.aestronglyMeasurable hm_rn.aemeasurable).2 (hfix ω r)
    rw [← hmap_eq] at hτ
    exact (integrable_map_measure measurable_id.aestronglyMeasurable hm_rn.aemeasurable).1 hτ
  · have hqr : q.val ≤ r.val := le_of_not_gt hlt
    let c : ℝ := if r.val = q.val then (if u then M else -M) else (1 : ℝ) / 2
    have hle_marg : (fixedPriceLaw τ' ω).map (fun ps => ps r) ≤
        (fixedPriceLaw τ ω).map (fun ps => ps r) + Measure.dirac c := by
      have hm_last : Measurable (fun ps : Fin (r.val + 1) → ℝ => ps ⟨r.val, Nat.lt_succ_self r.val⟩) :=
        measurable_pi_apply (⟨r.val, Nat.lt_succ_self r.val⟩ : Fin (r.val + 1))
      have hqr1 : q.val ≤ r.val + 1 := Nat.le_succ_of_le hqr
      let Sr1 : Set (Fin (r.val + 1) → ℝ) :=
        {ps | histTrunc6 hqr1 (zipHist (fun i => ω ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt r.isLt)⟩) ps) ∉ E}
      have hSr1_m : MeasurableSet Sr1 :=
        ((measurable_histTrunc6 hqr1).comp (measurable_zipHist _)) hE.compl
      have hcompl_r : (fixedPricePrefixLaw τ' ω (r.val + 1) (Nat.succ_le_of_lt r.isLt)).restrict Sr1 =
          (fixedPricePrefixLaw τ ω (r.val + 1) (Nat.succ_le_of_lt r.isLt)).restrict Sr1 := by
        simpa [hqr1, Sr1] using
          fixedPricePrefixLaw_histDevStrat2_restrict_compl τ q E hE u M ω (r.val + 1) (Nat.succ_le_of_lt r.isLt)
      have hbad_zero : (fixedPricePrefixLaw τ' ω (r.val + 1) (Nat.succ_le_of_lt r.isLt))
          (Sr1ᶜ ∩ {ps | ps ⟨r.val, Nat.lt_succ_self r.val⟩ ≠ c}) = 0 := by
        have := τ'.isMarkov r
        have hbad_m : MeasurableSet (Sr1ᶜ ∩ {ps : Fin (r.val + 1) → ℝ | ps ⟨r.val, Nat.lt_succ_self r.val⟩ ≠ c}) :=
          hSr1_m.compl.inter (measurableSet_eq_fun hm_last measurable_const).compl
        simp only [fixedPricePrefixLaw]
        rw [Measure.bind_apply hbad_m (Kernel.aemeasurable _)]
        refine (lintegral_eq_zero_iff (Kernel.measurable_coe _ hbad_m)).2 (ae_of_all _ fun ps => ?_)
        dsimp only [Pi.zero_apply, fixedStepKernel]
        rw [Kernel.map_apply _ (measurable_snocPrice r.val),
          Measure.map_apply (measurable_snocPrice r.val) hbad_m,
          Kernel.prod_apply, Kernel.id_apply,
          Measure.prod_apply ((measurable_snocPrice r.val) hbad_m), lintegral_dirac,
          Kernel.comap_apply]
        by_cases hmem : histTrunc6 hqr (zipHist (fun i => ω ⟨i.val, lt_trans i.isLt r.isLt⟩) ps) ∈ E
        · have hker_m : (τ'.kernel r) (fun i : Fin r.val => (ω ⟨i.val, lt_trans i.isLt r.isLt⟩, ps i)) =
              Measure.dirac c :=
            histDevStrat2_kernel_of_ge_mem τ q E hE u M hqr hmem
          change (τ'.kernel r) (fun i : Fin r.val => (ω ⟨i.val, lt_trans i.isLt r.isLt⟩, ps i)) _ = 0
          rw [hker_m, Measure.dirac_apply' _ (measurable_prodMk_left ((measurable_snocPrice r.val) hbad_m)),
            Set.indicator_of_notMem]
          simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and, not_not]
          intro _; exact @Fin.snoc_last r.val (fun _ => ℝ) c ps
        · have hemp : Prod.mk ps ⁻¹' ((fun x : (Fin r.val → ℝ) × ℝ => snocPrice x.1 x.2) ⁻¹'
              (Sr1ᶜ ∩ {ps' | ps' ⟨r.val, Nat.lt_succ_self r.val⟩ ≠ c})) = ∅ := by
            ext p; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff,
              Set.mem_empty_iff_false, iff_false]
            rintro ⟨hp, _⟩
            refine hp ?_
            change histTrunc6 hqr1 (zipHist (fun i => ω ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt r.isLt)⟩) (snocPrice ps p)) ∉ E
            have htr : histTrunc6 hqr1 (zipHist (fun i => ω ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt r.isLt)⟩) (snocPrice ps p)) =
                histTrunc6 hqr (zipHist (fun i => ω ⟨i.val, lt_trans i.isLt r.isLt⟩) ps) := by
              funext i
              exact Prod.ext rfl (@Fin.snoc_castSucc r.val (fun _ => ℝ) p ps ⟨i.val, lt_of_lt_of_le i.isLt hqr⟩)
            rwa [htr]
          rw [hemp, measure_empty]
      unfold fixedPriceLaw
      rw [fixedPricePrefixLaw_map_coord6 τ' ω r n le_rfl r.isLt,
        fixedPricePrefixLaw_map_coord6 τ ω r n le_rfl r.isLt]
      refine Measure.le_intro fun s hs _ => ?_
      rw [Measure.add_apply, Measure.map_apply hm_last hs, Measure.map_apply hm_last hs,
        Measure.dirac_apply' _ hs]
      have hsplit : (fixedPricePrefixLaw τ' ω (r.val + 1) (Nat.succ_le_of_lt r.isLt))
            ((fun ps : Fin (r.val + 1) → ℝ => ps ⟨r.val, Nat.lt_succ_self r.val⟩) ⁻¹' s) =
          (fixedPricePrefixLaw τ' ω (r.val + 1) (Nat.succ_le_of_lt r.isLt))
            (((fun ps => ps ⟨r.val, Nat.lt_succ_self r.val⟩) ⁻¹' s) ∩ Sr1) +
          (fixedPricePrefixLaw τ' ω (r.val + 1) (Nat.succ_le_of_lt r.isLt))
            (((fun ps => ps ⟨r.val, Nat.lt_succ_self r.val⟩) ⁻¹' s) ∩ Sr1ᶜ) :=
        (measure_inter_add_diff _ hSr1_m).symm
      rw [hsplit]
      have h1 : (fixedPricePrefixLaw τ' ω (r.val + 1) (Nat.succ_le_of_lt r.isLt))
            (((fun ps => ps ⟨r.val, Nat.lt_succ_self r.val⟩) ⁻¹' s) ∩ Sr1) ≤
          (fixedPricePrefixLaw τ ω (r.val + 1) (Nat.succ_le_of_lt r.isLt))
            ((fun ps => ps ⟨r.val, Nat.lt_succ_self r.val⟩) ⁻¹' s) := by
        rw [← Measure.restrict_apply (hm_last hs), hcompl_r, Measure.restrict_apply (hm_last hs)]
        exact measure_mono Set.inter_subset_left
      have h2 : (fixedPricePrefixLaw τ' ω (r.val + 1) (Nat.succ_le_of_lt r.isLt))
            (((fun ps => ps ⟨r.val, Nat.lt_succ_self r.val⟩) ⁻¹' s) ∩ Sr1ᶜ) ≤
          Set.indicator s (fun _ => (1 : ENNReal)) c := by
        by_cases hc : c ∈ s
        · rw [Set.indicator_of_mem hc]
          haveI : IsProbabilityMeasure (fixedPricePrefixLaw τ' ω (r.val + 1) (Nat.succ_le_of_lt r.isLt)) := by
            have := prefixPriceLaw_isProb τ' (r.val + 1) (Nat.succ_le_of_lt r.isLt)
              (fun i => ω ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt r.isLt)⟩)
            rwa [prefixPriceLaw_eq_fixed τ' ω (r.val + 1) (Nat.succ_le_of_lt r.isLt)] at this
          exact prob_le_one
        · rw [Set.indicator_of_notMem hc]
          calc _ ≤ (fixedPricePrefixLaw τ' ω (r.val + 1) (Nat.succ_le_of_lt r.isLt))
                  (Sr1ᶜ ∩ {ps | ps ⟨r.val, Nat.lt_succ_self r.val⟩ ≠ c}) := by
                refine measure_mono fun ps ⟨hsps, hsr⟩ => ⟨hsr, fun heq => hc (heq ▸ hsps)⟩
            _ = 0 := hbad_zero
            _ ≤ 0 := le_rfl
      exact add_le_add h1 h2
    have hτ := (integrable_map_measure measurable_id.aestronglyMeasurable hm_rn.aemeasurable).2 (hfix ω r)
    have hint_sum : Integrable id ((fixedPriceLaw τ ω).map (fun ps => ps r) + Measure.dirac c) :=
      hτ.add_measure (integrable_dirac (by simp))
    exact (integrable_map_measure measurable_id.aestronglyMeasurable hm_rn.aemeasurable).1
      (hint_sum.mono_measure hle_marg)

/-- Marginalization: truncating `histLaw` from round `m` to round `k ≤ m` gives `histLaw` at `k`. -/
lemma histLaw_map_trunc6 {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σ : Strat1 n) (τ : Strat2 n) :
    ∀ {k m : ℕ} (hkm : k ≤ m) (hmn : m ≤ n),
      (histLaw μ σ τ m hmn).map (fun lh => (lh.1, histTrunc6 hkm lh.2)) =
      histLaw μ σ τ k (le_trans hkm hmn)
  | k, 0, hkm, hmn => by
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
      subst hk0
      have hid : (fun lh : ℝ × Hist 0 => (lh.1, histTrunc6 (le_refl 0) lh.2)) = id := by
        funext ⟨l, h⟩; exact Prod.ext rfl (funext fun i => i.elim0)
      rw [hid, Measure.map_id]
  | k, m + 1, hkm, hmn => by
      by_cases heq : k = m + 1
      · subst heq
        have hid : (fun lh : ℝ × Hist (m + 1) => (lh.1, histTrunc6 (le_refl (m + 1)) lh.2)) = id := by
          funext ⟨l, h⟩; exact Prod.ext rfl (funext fun _ => rfl)
        rw [hid, Measure.map_id]
      have hkm' : k ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne hkm heq)
      have hm' : m ≤ n := Nat.le_of_succ_le hmn
      haveI : IsProbabilityMeasure (histLaw μ σ τ m hm') := histLaw_isProb μ σ τ m hm'
      have hmeas_tr : Measurable (fun lh : ℝ × Hist (m + 1) => (lh.1, histTrunc6 (Nat.le_succ m) lh.2)) :=
        measurable_fst.prodMk (measurable_pi_iff.2 fun i : Fin m =>
          (measurable_pi_apply i.castSucc).comp measurable_snd)
      have hmeas_tr' : Measurable (fun lh : ℝ × Hist m => (lh.1, histTrunc6 hkm' lh.2)) :=
        measurable_fst.prodMk (measurable_pi_iff.2 fun i : Fin k =>
          (measurable_pi_apply (⟨i.val, lt_of_lt_of_le i.isLt hkm'⟩ : Fin m)).comp measurable_snd)
      have hstep : (histLaw μ σ τ (m + 1) hmn).map (fun lh => (lh.1, histTrunc6 (Nat.le_succ m) lh.2)) =
          histLaw μ σ τ m hm' := by
        simp only [histLaw]
        rw [Measure.map_bind (Kernel.aemeasurable _) hmeas_tr.aemeasurable]
        have hker : ∀ lh : ℝ × Hist m,
            (stepKernel σ τ ⟨m, Nat.lt_of_succ_le hmn⟩ lh).map
              (fun lh' => (lh'.1, histTrunc6 (Nat.le_succ m) lh'.2)) = Measure.dirac lh := by
          intro lh
          have := σ.isMarkov ⟨m, Nat.lt_of_succ_le hmn⟩
          have := τ.isMarkov ⟨m, Nat.lt_of_succ_le hmn⟩
          dsimp only [stepKernel]
          have hsnoc_m : Measurable (fun x : (ℝ × Hist m) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) :=
            (measurable_fst.comp measurable_fst).prodMk
              ((measurable_snocHist m).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
          rw [Kernel.map_apply _ hsnoc_m, Measure.map_map hmeas_tr hsnoc_m]
          have hcomp : (fun lh' : ℝ × Hist (m + 1) => (lh'.1, histTrunc6 (Nat.le_succ m) lh'.2)) ∘
              (fun x : (ℝ × Hist m) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) = Prod.fst := by
            funext ⟨⟨l, h⟩, ⟨o, p⟩⟩
            ext1; · rfl
            · funext i; exact @Fin.snoc_castSucc m (fun _ => Order × ℝ) (o, p) h i
          rw [hcomp]
          ext s hs
          rw [Measure.map_apply measurable_fst hs, Kernel.prod_apply, Kernel.id_apply,
            Measure.prod_apply (measurable_fst hs), lintegral_dirac, Measure.dirac_apply' _ hs]
          by_cases hmem : lh ∈ s <;> simp [hmem, Set.preimage, measure_univ]
        simp_rw [hker]
        ext s hs
        rw [Measure.bind_apply hs Measure.measurable_dirac.aemeasurable]
        simp_rw [Measure.dirac_apply' _ hs]
        exact lintegral_indicator_one hs
      have hcomp_tr : (fun lh : ℝ × Hist (m + 1) => (lh.1, histTrunc6 hkm lh.2)) =
          (fun lh : ℝ × Hist m => (lh.1, histTrunc6 hkm' lh.2)) ∘
          (fun lh : ℝ × Hist (m + 1) => (lh.1, histTrunc6 (Nat.le_succ m) lh.2)) := rfl
      rw [hcomp_tr, ← Measure.map_map hmeas_tr' hmeas_tr, hstep]
      exact histLaw_map_trunc6 μ σ τ hkm' hm'

/-- Off `{histTrunc6 lh.2 ∈ E}`, `histLaw` under `histDevStrat2` agrees with `histLaw` under `τ`. -/
lemma histLaw_histDevStrat2_restrict_compl {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σ : Strat1 n) (τ : Strat2 n) (q : Fin n) (E : Set (Hist q.val)) (hE : MeasurableSet E)
    (u : Order) (M : ℝ) :
    ∀ (k : ℕ) (hk : k ≤ n),
      let S : Set (ℝ × Hist k) :=
        if hqk : q.val ≤ k then {lh | histTrunc6 hqk lh.2 ∉ E} else Set.univ
      (histLaw μ σ (histDevStrat2 τ q E hE u M) k hk).restrict S =
      (histLaw μ σ τ k hk).restrict S
  | 0, _ => by intro S; simp only [histLaw]
  | k + 1, hk => by
      let τ' := histDevStrat2 τ q E hE u M
      have ih := histLaw_histDevStrat2_restrict_compl μ σ τ q E hE u M k (Nat.le_of_succ_le hk)
      have := σ.isMarkov ⟨k, Nat.lt_of_succ_le hk⟩
      have := τ.isMarkov ⟨k, Nat.lt_of_succ_le hk⟩
      have := τ'.isMarkov ⟨k, Nat.lt_of_succ_le hk⟩
      by_cases hlt : k < q.val
      · have hnot' : ¬(q.val ≤ k) := by omega
        have hker : stepKernel σ τ' ⟨k, Nat.lt_of_succ_le hk⟩ =
            stepKernel σ τ ⟨k, Nat.lt_of_succ_le hk⟩ := by
          have ht : τ'.kernel ⟨k, Nat.lt_of_succ_le hk⟩ = τ.kernel ⟨k, Nat.lt_of_succ_le hk⟩ :=
            histDevStrat2_kernel_of_lt τ q E hE u M hlt
          simp only [stepKernel, ht]
        have ih' : histLaw μ σ τ' k (Nat.le_of_succ_le hk) =
            histLaw μ σ τ k (Nat.le_of_succ_le hk) := by simpa [hnot'] using ih
        have hfull : histLaw μ σ τ' (k + 1) hk = histLaw μ σ τ (k + 1) hk := by
          change (histLaw μ σ τ' k (Nat.le_of_succ_le hk)).bind
              (stepKernel σ τ' ⟨k, Nat.lt_of_succ_le hk⟩) =
            (histLaw μ σ τ k (Nat.le_of_succ_le hk)).bind
              (stepKernel σ τ ⟨k, Nat.lt_of_succ_le hk⟩)
          rw [ih', hker]
        exact congrArg (fun ν => ν.restrict _) hfull
      · have hqk : q.val ≤ k := le_of_not_gt hlt
        have hqk1 : q.val ≤ k + 1 := Nat.le_succ_of_le hqk
        simp only [hqk1, dite_true]
        let Sk : Set (ℝ × Hist k) := {lh | histTrunc6 hqk lh.2 ∉ E}
        let Sk1 : Set (ℝ × Hist (k + 1)) := {lh | histTrunc6 hqk1 lh.2 ∉ E}
        have hSk_m : MeasurableSet Sk := ((measurable_histTrunc6 hqk).comp measurable_snd) hE.compl
        have hSk1_m : MeasurableSet Sk1 := ((measurable_histTrunc6 hqk1).comp measurable_snd) hE.compl
        have ih' : (histLaw μ σ τ' k (Nat.le_of_succ_le hk)).restrict Sk =
            (histLaw μ σ τ k (Nat.le_of_succ_le hk)).restrict Sk := by simpa [hqk] using ih
        ext A hA
        rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
        simp only [histLaw]
        rw [Measure.bind_apply (hA.inter hSk1_m) (Kernel.aemeasurable _),
          Measure.bind_apply (hA.inter hSk1_m) (Kernel.aemeasurable _)]
        have hmeas_g : Measurable (fun x : (ℝ × Hist k) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) :=
          (measurable_fst.comp measurable_fst).prodMk
            ((measurable_snocHist k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        have hstep_ind : ∀ (τ0 : Strat2 n) (lh : ℝ × Hist k),
            (stepKernel σ τ0 ⟨k, Nat.lt_of_succ_le hk⟩ lh) (A ∩ Sk1) =
            Sk.indicator (fun lh => (stepKernel σ τ0 ⟨k, Nat.lt_of_succ_le hk⟩ lh) (A ∩ Sk1)) lh := by
          intro τ0 lh
          have := τ0.isMarkov ⟨k, Nat.lt_of_succ_le hk⟩
          by_cases hmem : lh ∈ Sk
          · rw [Set.indicator_of_mem hmem]
          · rw [Set.indicator_of_notMem hmem]
            dsimp only [stepKernel]
            rw [Kernel.map_apply _ hmeas_g, Measure.map_apply hmeas_g (hA.inter hSk1_m),
              Kernel.prod_apply, Kernel.id_apply,
              Measure.prod_apply (hmeas_g (hA.inter hSk1_m)), lintegral_dirac]
            have hemp : Prod.mk lh ⁻¹' ((fun x : (ℝ × Hist k) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹' (A ∩ Sk1)) = ∅ := by
              ext ⟨o, p⟩; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
              rintro ⟨_, hp⟩
              have htr : histTrunc6 hqk1 (snocHist lh.2 (o, p)) = histTrunc6 hqk lh.2 := by
                funext i
                exact @Fin.snoc_castSucc k (fun _ => Order × ℝ) (o, p) lh.2 ⟨i.val, lt_of_lt_of_le i.isLt hqk⟩
              exact hmem (by simpa [Sk, Sk1, htr] using hp)
            rw [hemp, measure_empty]
        have hker_agree : ∀ lh ∈ Sk,
            stepKernel σ τ' ⟨k, Nat.lt_of_succ_le hk⟩ lh =
            stepKernel σ τ ⟨k, Nat.lt_of_succ_le hk⟩ lh := by
          intro lh hlh
          have hkt : τ'.kernel ⟨k, Nat.lt_of_succ_le hk⟩ lh.2 =
              τ.kernel ⟨k, Nat.lt_of_succ_le hk⟩ lh.2 :=
            histDevStrat2_kernel_of_ge_notMem τ q E hE u M hqk hlh
          ext s hs
          dsimp only [stepKernel]
          rw [Kernel.map_apply _ hmeas_g, Kernel.map_apply _ hmeas_g,
            Measure.map_apply hmeas_g hs, Measure.map_apply hmeas_g hs,
            Kernel.prod_apply, Kernel.prod_apply, Kernel.id_apply,
            Measure.prod_apply (hmeas_g hs), Measure.prod_apply (hmeas_g hs),
            lintegral_dirac, lintegral_dirac,
            Kernel.comap_apply, Kernel.comap_apply,
            Kernel.prod_apply, Kernel.prod_apply,
            Measure.prod_apply (measurable_prodMk_left (hmeas_g hs)),
            Measure.prod_apply (measurable_prodMk_left (hmeas_g hs)),
            Kernel.comap_apply, Kernel.comap_apply]
          dsimp only [Prod.swap]
          rw [hkt]
        rw [lintegral_congr (hstep_ind τ'), lintegral_indicator hSk_m]
        conv_rhs => rw [lintegral_congr (hstep_ind τ), lintegral_indicator hSk_m]
        have hcongr_k : ∀ lh ∈ Sk,
            (stepKernel σ τ' ⟨k, Nat.lt_of_succ_le hk⟩ lh) (A ∩ Sk1) =
            (stepKernel σ τ ⟨k, Nat.lt_of_succ_le hk⟩ lh) (A ∩ Sk1) :=
          fun lh hlh => by rw [hker_agree lh hlh]
        rw [setLIntegral_congr_fun hSk_m hcongr_k, ih']

set_option maxHeartbeats 400000 in
lemma histLaw_map_order_step_indep_tau6 {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σ : Strat1 n) (τ₁ τ₂ : Strat2 n) (k : ℕ) (hk : k + 1 ≤ n)
    (hprev : histLaw μ σ τ₁ k (Nat.le_of_succ_le hk) = histLaw μ σ τ₂ k (Nat.le_of_succ_le hk)) :
    (histLaw μ σ τ₁ (k + 1) hk).map
      (fun lh => (lh.1, histTrunc6 (Nat.le_succ k) lh.2, (lh.2 (Fin.last k)).1)) =
    (histLaw μ σ τ₂ (k + 1) hk).map
      (fun lh => (lh.1, histTrunc6 (Nat.le_succ k) lh.2, (lh.2 (Fin.last k)).1)) := by
  let proj : ℝ × Hist (k + 1) → ℝ × Hist k × Order :=
    fun lh => (lh.1, histTrunc6 (Nat.le_succ k) lh.2, (lh.2 (Fin.last k)).1)
  have hproj_m : Measurable proj :=
    measurable_fst.prodMk
      ((measurable_pi_iff.2 fun i => (measurable_pi_apply i.castSucc).comp measurable_snd).prodMk
        (measurable_fst.comp ((measurable_pi_apply (Fin.last k)).comp measurable_snd)))
  have hstep_eq : ∀ lh : ℝ × Hist k,
      (stepKernel σ τ₁ ⟨k, Nat.lt_of_succ_le hk⟩ lh).map proj =
      (stepKernel σ τ₂ ⟨k, Nat.lt_of_succ_le hk⟩ lh).map proj := by
    intro lh
    have hsnoc_m : Measurable (fun x : (ℝ × Hist k) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) :=
      (measurable_fst.comp measurable_fst).prodMk
        ((measurable_snocHist k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have hcomp : proj ∘ (fun x : (ℝ × Hist k) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) =
        fun x => (x.1.1, x.1.2, x.2.1) := by
      funext ⟨⟨l, h⟩, ⟨o, p⟩⟩
      dsimp only [proj, Function.comp]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · funext i; exact @Fin.snoc_castSucc k (fun _ => Order × ℝ) (o, p) h i
      · exact congr_arg Prod.fst (@Fin.snoc_last k (fun _ => Order × ℝ) (o, p) h)
    have hsub : ∀ (τ : Strat2 n),
        (stepKernel σ τ ⟨k, Nat.lt_of_succ_le hk⟩ lh).map proj =
        ((σ.kernel ⟨k, Nat.lt_of_succ_le hk⟩ (lh.2, lh.1)).map (fun o => (lh.1, lh.2, o))) := by
      intro τ
      have := σ.isMarkov ⟨k, Nat.lt_of_succ_le hk⟩
      have := τ.isMarkov ⟨k, Nat.lt_of_succ_le hk⟩
      dsimp only [stepKernel]
      rw [Kernel.map_apply _ hsnoc_m, Measure.map_map hproj_m hsnoc_m, hcomp]
      ext s hs
      have hm_r : Measurable (fun x : (ℝ × Hist k) × (Order × ℝ) => (x.1.1, x.1.2, x.2.1)) :=
        (measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
      have hm_o : Measurable (fun o : Order => (lh.1, lh.2, o)) :=
        measurable_const.prodMk (measurable_const.prodMk measurable_id)
      let f_r : (ℝ × Hist k) × (Order × ℝ) → ℝ × Hist k × Order :=
        fun x => (x.1.1, x.1.2, x.2.1)
      have hpre_lh : MeasurableSet (Prod.mk lh ⁻¹' (f_r ⁻¹' s)) :=
        measurable_prodMk_left (hm_r hs)
      rw [Measure.map_apply hm_r hs, Measure.map_apply hm_o hs,
        Kernel.prod_apply, Kernel.id_apply, Measure.prod_apply (hm_r hs), lintegral_dirac,
        Kernel.comap_apply, Kernel.prod_apply, Kernel.comap_apply,
        Measure.prod_apply hpre_lh]
      have hslice : ∀ o : Order,
          τ.kernel ⟨k, Nat.lt_of_succ_le hk⟩ lh.2 (Prod.mk o ⁻¹' (Prod.mk lh ⁻¹' (f_r ⁻¹' s))) =
          ((fun o => (lh.1, lh.2, o)) ⁻¹' s).indicator (fun _ => (1 : ENNReal)) o := by
        intro o
        by_cases hm : (lh.1, lh.2, o) ∈ s
        · have hset : Prod.mk o ⁻¹' (Prod.mk lh ⁻¹' (f_r ⁻¹' s)) = Set.univ := by
            ext p; simp [f_r, hm]
          rw [hset, measure_univ]; simp [Set.indicator, hm]
        · have hset : Prod.mk o ⁻¹' (Prod.mk lh ⁻¹' (f_r ⁻¹' s)) = ∅ := by
            ext p; simp [f_r, hm]
          rw [hset, measure_empty]; simp [Set.indicator, hm]
      exact lintegral_congr hslice |>.trans (lintegral_indicator_one (hm_o hs))
    rw [hsub τ₁, hsub τ₂]
  simp only [histLaw]
  rw [Measure.map_bind (Kernel.aemeasurable _) hproj_m.aemeasurable,
    Measure.map_bind (Kernel.aemeasurable _) hproj_m.aemeasurable, hprev]
  congr 1; funext lh; exact hstep_eq lh

/-- **Step 5 on histories (`step5_hist_zero_imp`):** In any admissible Nash equilibrium `(σ, τ)`,
if a measurable event `E ⊆ Hist k` satisfies `P(h_k ∈ E, u_k = u) = 0`, then `P_H(E) = 0`. -/
lemma step5_hist_zero_imp {n : ℕ} (hn : 0 < n) (μ : Measure ℝ) (H : ℝ → ℝ)
    (hA1 : AssumptionA1 μ) (hA2 : AssumptionA2 H)
    (σ : Strat1 n) (τ : Strat2 n) (hNE : IsNashEquilibrium μ H σ τ)
    (k : ℕ) (hk : k + 1 ≤ n) (u : Order)
    (E : Set (Hist k)) (hE : MeasurableSet E)
    (hzero : (histLaw μ σ τ (k + 1) hk)
      {lh | histTrunc6 (Nat.le_succ k) lh.2 ∈ E ∧ (lh.2 (Fin.last k)).1 = u} = 0) :
    (histLaw μ σ τ k (Nat.le_of_succ_le hk)).map Prod.snd E = 0 := by
  haveI : IsProbabilityMeasure μ := hA1.isProb
  let q : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
  let P := gameLaw μ σ τ
  let Pk := histLaw μ σ τ k (Nat.le_of_succ_le hk)
  haveI : IsProbabilityMeasure P := histLaw_isProb μ σ τ n le_rfl
  haveI : IsProbabilityMeasure Pk := histLaw_isProb μ σ τ k (Nat.le_of_succ_le hk)
  by_contra hne0
  have hEk_pos : 0 < (Pk.map Prod.snd E).toReal :=
    ENNReal.toReal_pos hne0 (measure_ne_top _ _)
  let Ek : Set (ℝ × Hist k) := {lh | lh.2 ∈ E}
  let En : Set (ℝ × Hist n) := {lh | histTrunc6 (le_of_lt q.isLt) lh.2 ∈ E}
  have hEk_m : MeasurableSet Ek := measurable_snd hE
  have hEn_m : MeasurableSet En := ((measurable_histTrunc6 (le_of_lt q.isLt)).comp measurable_snd) hE
  have hEk_eq : Pk Ek = Pk.map Prod.snd E := (Measure.map_apply measurable_snd hE).symm
  obtain ⟨ε, K, hεpos, hderiv⟩ := hA2.deriv_bounds
  have hdiff : Differentiable ℝ H := hA2.contDiff.differentiable (by norm_num)
  have hε : ∀ x : ℝ, ε ≤ deriv H x := fun x => le_of_lt (hderiv x).1
  have hK : ∀ x : ℝ, deriv H x ≤ K := fun x => le_of_lt (hderiv x).2
  have hKpos : 0 < K := lt_trans hεpos (lt_trans (hderiv 0).1 (hderiv 0).2)
  have hLip : ∀ x y : ℝ, |H x - H y| ≤ K * |x - y| := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; simp
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · obtain ⟨c, _, hs⟩ := exists_deriv_eq_slope H hlt
        hdiff.continuous.continuousOn hdiff.differentiableOn
      have hle : |deriv H c| ≤ K := abs_le.2 ⟨by linarith [(hderiv c).1, hεpos, hKpos], hK c⟩
      rw [hs, abs_div, abs_of_pos (sub_pos.2 hlt)] at hle
      have := (div_le_iff₀ (sub_pos.2 hlt)).1 hle
      rw [abs_sub_comm x y, abs_sub_comm (H x) (H y), abs_of_pos (sub_pos.2 hlt)]
      exact this
    · obtain ⟨c, _, hs⟩ := exists_deriv_eq_slope H hgt
        hdiff.continuous.continuousOn hdiff.differentiableOn
      have hle : |deriv H c| ≤ K := abs_le.2 ⟨by linarith [(hderiv c).1, hεpos, hKpos], hK c⟩
      rw [hs, abs_div, abs_of_pos (sub_pos.2 hgt)] at hle
      have := (div_le_iff₀ (sub_pos.2 hgt)).1 hle
      rw [abs_of_pos (sub_pos.2 hgt)]
      exact this
  let trk : ℝ × Hist n → ℝ × Hist k := fun lh => (lh.1, histTrunc6 (le_of_lt q.isLt) lh.2)
  have htrk_m : Measurable trk :=
    measurable_fst.prodMk ((measurable_histTrunc6 (le_of_lt q.isLt)).comp measurable_snd)
  let B : ℝ × Hist k → ℝ := fun lh =>
    (Real.sqrt n)⁻¹ *
      ((∑ i : Fin k, orderSign (lh.2 i).1 * (lh.1 - (lh.2 i).2)) + 1 + ((n - k - 1 : ℕ) : ℝ) / 2)
  have hB_m : Measurable B := by
    unfold B
    refine measurable_const.mul (Measurable.add (Measurable.add ?_ measurable_const) measurable_const)
    exact Finset.measurable_sum Finset.univ fun i : Fin k => fun _ =>
      ((measurable_of_finite orderSign).comp
        (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))).mul
        (measurable_fst.sub (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)))
  have hHB_int : Integrable (fun lh => H (B lh)) Pk := by
    have hon : OnPathInt μ σ τ := fixedOrderInt_implies_onPathInt μ σ τ hNE.fixedInt
    have hL_int : Integrable (fun lh : ℝ × Hist n => lh.1) P := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) measurable_fst.aestronglyMeasurable ?_
      filter_upwards [fst_mem_Icc_ae μ hA1 σ τ] with lh hlh
      rw [Real.norm_eq_abs, abs_of_nonneg hlh.1]; exact hlh.2
    have hB_int : Integrable B Pk := by
      have hmap : P.map trk = Pk := histLaw_map_trunc6 μ σ τ (le_of_lt q.isLt) le_rfl
      rw [← hmap]
      refine (integrable_map_measure hB_m.aestronglyMeasurable htrk_m.aemeasurable).2 ?_
      have hsum_int : ∀ (s : Finset (Fin k)),
          Integrable (fun lh : ℝ × Hist n => ∑ i ∈ s,
            orderSign (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1 *
              (lh.1 - (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).2)) P := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using (integrable_const (0 : ℝ) : Integrable (fun _ : ℝ × Hist n => (0 : ℝ)) P)
        | @insert i s hi ih =>
            have hi_int : Integrable (fun lh : ℝ × Hist n =>
                orderSign (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1 *
                  (lh.1 - (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).2)) P := by
              let idx : Fin n := ⟨i.val, lt_trans i.isLt q.isLt⟩
              have hsub := hL_int.sub (hon idx)
              refine Integrable.mono' hsub.norm ?_ (ae_of_all _ fun lh => ?_)
              · exact (((measurable_of_finite orderSign).comp
                  (measurable_fst.comp ((measurable_pi_apply idx).comp measurable_snd))).mul
                  (measurable_fst.sub (measurable_snd.comp ((measurable_pi_apply idx).comp measurable_snd)))).aestronglyMeasurable
              · rw [norm_mul, Real.norm_eq_abs]
                have : |orderSign (lh.2 idx).1| = 1 := by cases (lh.2 idx).1 <;> simp [orderSign]
                rw [this, one_mul]
                exact le_rfl
            have heq : (fun lh : ℝ × Hist n => ∑ j ∈ insert i s,
                orderSign (lh.2 ⟨j.val, lt_trans j.isLt q.isLt⟩).1 *
                  (lh.1 - (lh.2 ⟨j.val, lt_trans j.isLt q.isLt⟩).2)) =
                fun lh => orderSign (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1 *
                  (lh.1 - (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).2) +
                  ∑ j ∈ s, orderSign (lh.2 ⟨j.val, lt_trans j.isLt q.isLt⟩).1 *
                    (lh.1 - (lh.2 ⟨j.val, lt_trans j.isLt q.isLt⟩).2) := by
              funext lh; exact Finset.sum_insert hi
            rw [heq]; exact hi_int.add ih
      exact (((hsum_int Finset.univ).add (integrable_const (1 : ℝ))).add
        (integrable_const (((n - k - 1 : ℕ) : ℝ) / 2))).const_mul (Real.sqrt n)⁻¹
    refine Integrable.mono' ((integrable_const |H 0|).add (hB_int.norm.const_mul K))
      (hdiff.continuous.measurable.comp hB_m).aestronglyMeasurable (ae_of_all _ fun lh => ?_)
    rw [Real.norm_eq_abs]
    have h1 := hLip (B lh) 0; rw [sub_zero] at h1
    have h2 : |H (B lh)| ≤ |H 0| + |H (B lh) - H 0| := by
      calc |H (B lh)| = |H 0 + (H (B lh) - H 0)| := by ring_nf
        _ ≤ |H 0| + |H (B lh) - H 0| := abs_add_le _ _
    have h3 : |H (B lh) - H 0| ≤ K * ‖B lh‖ := by rwa [Real.norm_eq_abs]
    change |H (B lh)| ≤ |H 0| + K * ‖B lh‖; linarith
  let c0 : ℝ := ε * (Real.sqrt n)⁻¹ * (Pk Ek).toReal
  have hc0_pos : 0 < c0 := by
    dsimp only [c0]
    rw [hEk_eq]
    exact mul_pos (mul_pos hεpos (inv_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 hn)))) hEk_pos
  let R : ℝ := (∫ lh in Enᶜ, H (totalGain lh) ∂P) + (∫ lh in Ek, H (B lh) ∂Pk) - g2 μ H σ τ
  let M : ℝ := max 0 ((R + 1) / c0)
  have hM_nn : 0 ≤ M := le_max_left _ _
  have hM_big : R + 1 ≤ c0 * M := by
    have := (div_le_iff₀ hc0_pos).1 (le_max_right 0 ((R + 1) / c0))
    linarith
  let τ' : Strat2 n := histDevStrat2 τ q E hE u (-M)
  let Q := gameLaw μ σ τ'
  haveI : IsProbabilityMeasure Q := histLaw_isProb μ σ τ' n le_rfl
  have hfix' : FixedOrderInt τ' := fixedPriceLaw_histDevStrat2_int τ q E hE u (-M) hNE.fixedInt
  have hopt : g2 μ H σ τ ≤ g2 μ H σ τ' := hNE.p2_opt τ' hfix'
  have hH_int_P : Integrable (fun lh => H (totalGain lh)) P :=
    integrable_H_totalGain μ H hA1 hA2 σ τ hNE.fixedInt
  have hH_int_Q : Integrable (fun lh => H (totalGain lh)) Q :=
    integrable_H_totalGain μ H hA1 hA2 σ τ' hfix'
  have hcompl_eq : Q.restrict Enᶜ = P.restrict Enᶜ := by
    have h := histLaw_histDevStrat2_restrict_compl μ σ τ q E hE u (-M) n le_rfl
    simp only [le_of_lt q.isLt, dite_true] at h
    exact h
  have hint_compl : ∫ lh in Enᶜ, H (totalGain lh) ∂Q = ∫ lh in Enᶜ, H (totalGain lh) ∂P := by
    rw [hcompl_eq]
  have hprev_all : ∀ (m : ℕ) (hm : m ≤ n), m ≤ q.val →
      histLaw μ σ τ' m hm = histLaw μ σ τ m hm := by
    intro m
    induction m with
    | zero => intro _ _; rfl
    | succ m ihm =>
        intro hm hmq
        have hker_eq : stepKernel σ τ' ⟨m, Nat.lt_of_succ_le hm⟩ =
            stepKernel σ τ ⟨m, Nat.lt_of_succ_le hm⟩ := by
          have ht : τ'.kernel ⟨m, Nat.lt_of_succ_le hm⟩ = τ.kernel ⟨m, Nat.lt_of_succ_le hm⟩ :=
            histDevStrat2_kernel_of_lt τ q E hE u (-M) (Nat.lt_of_succ_le hmq)
          simp only [stepKernel, ht]
        simp only [histLaw, ihm (Nat.le_of_succ_le hm) (Nat.le_of_succ_le hmq), hker_eq]
  have hprev_k : histLaw μ σ τ' k (Nat.le_of_succ_le hk) = Pk :=
    hprev_all k (Nat.le_of_succ_le hk) (le_refl k)
  have hprice_eq_ae : ∀ (r : Fin n) (hqr : q.val ≤ r.val) (c : ℝ)
      (hdet : ∀ h : Hist r.val, histTrunc6 hqr h ∈ E → τ'.kernel r h = Measure.dirac c),
      ∀ᵐ lh ∂(Q.restrict En), (lh.2 r).2 = c := by
    intro r hqr c hdet
    let rLast : Fin (r.val + 1) := ⟨r.val, Nat.lt_succ_self r.val⟩
    let badSet : Set (ℝ × Hist (r.val + 1)) :=
      (histTrunc6 (Nat.le_succ_of_le hqr) ∘ Prod.snd ⁻¹' E) ∩ {lh | (lh.2 rLast).2 ≠ c}
    have hbad_m : MeasurableSet badSet :=
      (((measurable_histTrunc6 (Nat.le_succ_of_le hqr)).comp measurable_snd) hE).inter
        ((measurableSet_eq_fun (measurable_snd.comp ((measurable_pi_apply rLast).comp measurable_snd))
          measurable_const).compl)
    have hstep_ae : ∀ᵐ lh ∂(histLaw μ σ τ' (r.val + 1) (Nat.succ_le_of_lt r.isLt)),
        histTrunc6 (Nat.le_succ_of_le hqr) lh.2 ∈ E → (lh.2 rLast).2 = c := by
      rw [ae_iff]
      have hcompl_set : {lh : ℝ × Hist (r.val + 1) |
          ¬(histTrunc6 (Nat.le_succ_of_le hqr) lh.2 ∈ E → (lh.2 rLast).2 = c)} = badSet := by
        ext lh; simp only [Set.mem_setOf_eq, badSet, Set.mem_preimage, Set.mem_inter_iff,
          Function.comp_apply, not_imp]
      rw [hcompl_set]
      dsimp only [histLaw]
      rw [Measure.bind_apply hbad_m (Kernel.aemeasurable _)]
      refine (lintegral_eq_zero_iff (Kernel.measurable_coe _ hbad_m)).2 (ae_of_all _ fun lh => ?_)
      have := σ.isMarkov r; have := τ'.isMarkov r
      have hsnoc_m : Measurable (fun x : (ℝ × Hist r.val) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) :=
        (measurable_fst.comp measurable_fst).prodMk
          ((measurable_snocHist r.val).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have hpre_lh : MeasurableSet (Prod.mk lh ⁻¹' ((fun x : (ℝ × Hist r.val) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹' badSet)) :=
        measurable_prodMk_left (hsnoc_m hbad_m)
      dsimp only [stepKernel]
      rw [Kernel.map_apply _ hsnoc_m, Measure.map_apply hsnoc_m hbad_m,
        Kernel.prod_apply, Kernel.id_apply, Measure.prod_apply (hsnoc_m hbad_m), lintegral_dirac,
        Kernel.comap_apply, Kernel.prod_apply, Kernel.comap_apply, Measure.prod_apply hpre_lh]
      have hzero_fun : (fun o : Order => τ'.kernel r lh.2
          (Prod.mk o ⁻¹' (Prod.mk lh ⁻¹' ((fun x : (ℝ × Hist r.val) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹' badSet)))) =
          fun _ => 0 := by
        funext o
        have htr : ∀ p : ℝ, histTrunc6 (Nat.le_succ_of_le hqr) (snocHist lh.2 (o, p)) = histTrunc6 hqr lh.2 := by
          intro p; funext i
          exact @Fin.snoc_castSucc r.val (fun _ => Order × ℝ) (o, p) lh.2 ⟨i.val, lt_of_lt_of_le i.isLt hqr⟩
        have hlast : ∀ p : ℝ, (snocHist lh.2 (o, p) rLast).2 = p :=
          fun p => congr_arg Prod.snd (@Fin.snoc_last r.val (fun _ => Order × ℝ) (o, p) lh.2)
        by_cases hm : histTrunc6 hqr lh.2 ∈ E
        · have hs : Prod.mk o ⁻¹' (Prod.mk lh ⁻¹' ((fun x : (ℝ × Hist r.val) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹' badSet)) = {c}ᶜ := by
            ext p; simp only [badSet, Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq,
              Set.mem_compl_iff, Set.mem_singleton_iff, Function.comp_apply, htr p, hlast p, hm, true_and]
          rw [hs, hdet lh.2 hm, Measure.dirac_apply' _ (measurableSet_singleton c).compl,
            Set.indicator_of_notMem (by simp : c ∉ ({c}ᶜ : Set ℝ))]
        · have hs : Prod.mk o ⁻¹' (Prod.mk lh ⁻¹' ((fun x : (ℝ × Hist r.val) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹' badSet)) = ∅ := by
            ext p; simp only [badSet, Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq,
              Set.mem_empty_iff_false, Function.comp_apply, htr p, hm, false_and]
          rw [hs, measure_empty]
      simp only [Prod.fst_swap]; rw [hzero_fun, lintegral_zero]; rfl
    have htr := histLaw_map_trunc6 μ σ τ' (Nat.succ_le_of_lt r.isLt) le_rfl
    have hm_tr : Measurable (fun lh : ℝ × Hist n => (lh.1, histTrunc6 (Nat.succ_le_of_lt r.isLt) lh.2)) :=
      measurable_fst.prodMk ((measurable_histTrunc6 (Nat.succ_le_of_lt r.isLt)).comp measurable_snd)
    have hS_good : MeasurableSet {lh : ℝ × Hist (r.val + 1) |
        histTrunc6 (Nat.le_succ_of_le hqr) lh.2 ∈ E → (lh.2 rLast).2 = c} := by
      have heq : {lh : ℝ × Hist (r.val + 1) |
          histTrunc6 (Nat.le_succ_of_le hqr) lh.2 ∈ E → (lh.2 rLast).2 = c} = badSetᶜ := by
        ext lh; simp [badSet, imp_iff_not_or]
      rw [heq]; exact hbad_m.compl
    have hae_n : ∀ᵐ lh ∂Q, histTrunc6 (le_of_lt q.isLt) lh.2 ∈ E → (lh.2 r).2 = c := by
      have := (ae_map_iff hm_tr.aemeasurable hS_good).1 (by rwa [htr])
      filter_upwards [this] with lh hlh hmem; exact hlh hmem
    rw [ae_restrict_iff' hEn_m]; exact hae_n
  have huq_ae : ∀ᵐ lh ∂(Q.restrict En), (lh.2 q).1 = !u := by
    have hord_eq := histLaw_map_order_step_indep_tau6 μ σ τ τ' k hk hprev_k.symm
    have hproj_m : Measurable (fun lh : ℝ × Hist (k + 1) =>
        (lh.1, histTrunc6 (Nat.le_succ k) lh.2, (lh.2 (Fin.last k)).1)) :=
      measurable_fst.prodMk
        (((measurable_histTrunc6 (Nat.le_succ k)).comp measurable_snd).prodMk
          (measurable_fst.comp ((measurable_pi_apply (Fin.last k)).comp measurable_snd)))
    let Sw : Set (ℝ × Hist k × Order) := {x | x.2.1 ∈ E ∧ x.2.2 = u}
    have hSw_m : MeasurableSet Sw :=
      ((measurable_fst.comp measurable_snd) hE).inter
        (measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const)
    have hP_Sw0 : ((histLaw μ σ τ (k + 1) hk).map
        (fun lh => (lh.1, histTrunc6 (Nat.le_succ k) lh.2, (lh.2 (Fin.last k)).1))) Sw = 0 := by
      rw [Measure.map_apply hproj_m hSw_m]; exact hzero
    have hQ_Sw0 : ((histLaw μ σ τ' (k + 1) hk).map
        (fun lh => (lh.1, histTrunc6 (Nat.le_succ k) lh.2, (lh.2 (Fin.last k)).1))) Sw = 0 := by
      rw [← hord_eq]; exact hP_Sw0
    have hm_tr : Measurable (fun lh : ℝ × Hist n => (lh.1, histTrunc6 hk lh.2)) :=
      measurable_fst.prodMk ((measurable_histTrunc6 hk).comp measurable_snd)
    have hQ_bad0 : Q (En ∩ {lh : ℝ × Hist n | (lh.2 q).1 = u}) = 0 := by
      rw [Measure.map_apply hproj_m hSw_m] at hQ_Sw0
      have htr := histLaw_map_trunc6 μ σ τ' hk le_rfl
      have hpre : (fun lh : ℝ × Hist n => (lh.1, histTrunc6 hk lh.2)) ⁻¹'
          ((fun lh : ℝ × Hist (k + 1) => (lh.1, histTrunc6 (Nat.le_succ k) lh.2, (lh.2 (Fin.last k)).1)) ⁻¹' Sw) =
          En ∩ {lh : ℝ × Hist n | (lh.2 q).1 = u} := rfl
      rw [← hpre, ← Measure.map_apply hm_tr (hproj_m hSw_m)]
      dsimp only [Q, gameLaw]; rw [htr]; exact hQ_Sw0
    rw [ae_restrict_iff' hEn_m, ae_iff]
    have hbad : {lh : ℝ × Hist n | ¬(lh ∈ En → (lh.2 q).1 = !u)} =
        En ∩ {lh : ℝ × Hist n | (lh.2 q).1 = u} := by
      ext lh; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, not_imp]
      cases (lh.2 q).1 <;> cases u <;> simp
    rw [hbad]; exact hQ_bad0
  have hQ_En_ub : ∫ lh in En, H (totalGain lh) ∂Q ≤ (∫ lh in Ek, H (B lh) ∂Pk) - c0 * M := by
    have htrQ : Q.map trk = Pk := by
      dsimp only [Q, Pk, trk, gameLaw]
      rw [histLaw_map_trunc6 μ σ τ' (le_of_lt q.isLt) le_rfl, hprev_k]
    let c_q : ℝ := if u then -M else M
    have hprice_q : ∀ᵐ lh ∂(Q.restrict En), (lh.2 q).2 = c_q :=
      hprice_eq_ae q (le_refl k) c_q fun h hh => by
        simpa [c_q] using histDevStrat2_kernel_of_ge_mem τ q E hE u (-M) (le_refl k) hh
    have hprice_gt : ∀ᵐ lh ∂(Q.restrict En), ∀ r : Fin n, q.val < r.val → (lh.2 r).2 = (1 : ℝ) / 2 := by
      rw [ae_all_iff]; intro r
      by_cases hgt : q.val < r.val
      · filter_upwards [hprice_eq_ae r (le_of_lt hgt) ((1 : ℝ) / 2) (fun h hh => by
          simpa [ne_of_gt hgt] using histDevStrat2_kernel_of_ge_mem τ q E hE u (-M) (le_of_lt hgt) hh)] with lh hlh _
        exact hlh
      · exact ae_of_all _ fun _ h => absurd h hgt
    have hL_ae : ∀ᵐ lh ∂(Q.restrict En), lh.1 ∈ Set.Icc (0 : ℝ) 1 :=
      ae_restrict_of_ae (fst_mem_Icc_ae μ hA1 σ τ')
    have hle_ae : ∀ᵐ lh ∂(Q.restrict En),
        H (totalGain lh) ≤ H (B (trk lh)) - ε * (Real.sqrt n)⁻¹ * M := by
      filter_upwards [hL_ae, huq_ae, hprice_q, hprice_gt] with lh hL huq hpq hpgt
      have htg_le : totalGain lh ≤ B (trk lh) - (Real.sqrt n)⁻¹ * M := by
        unfold totalGain; dsimp only [B, trk]
        have hsplit_sum : ∑ r : Fin n, orderSign (lh.2 r).1 * (lh.1 - (lh.2 r).2) =
            (∑ i : Fin k, orderSign (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1 *
                (lh.1 - (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).2)) +
            orderSign (lh.2 q).1 * (lh.1 - (lh.2 q).2) +
            ∑ r ∈ Finset.univ.filter (fun r : Fin n => q.val < r.val),
                orderSign (lh.2 r).1 * (lh.1 - (lh.2 r).2) := by
          have hpart : (Finset.univ : Finset (Fin n)) =
              (Finset.univ.filter (fun r : Fin n => r.val < q.val)) ∪
              ({q} ∪ Finset.univ.filter (fun r : Fin n => q.val < r.val)) := by
            ext r; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
              Finset.mem_singleton, true_iff, true_and]
            rcases lt_trichotomy r.val q.val with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl (Fin.ext h))
            · exact Or.inr (Or.inr h)
          conv_lhs => rw [hpart]
          rw [Finset.sum_union, Finset.sum_union]
          · rw [Finset.sum_singleton, ← add_assoc]
            congr 2
            refine Finset.sum_bij (fun (r : Fin n) hr => ⟨r.val, (Finset.mem_filter.1 hr).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun r₁ _ r₂ _ h => Fin.ext (congr_arg (fun x : Fin q.val => x.val) h))
              (fun i _ => ⟨⟨i.val, lt_trans i.isLt q.isLt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
              (fun _ _ => rfl)
          · rw [Finset.disjoint_singleton_left]; simp
          · rw [Finset.disjoint_left]; intro r h1 h2
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton] at h1 h2
            rcases h2 with rfl | h2 <;> omega
        rw [hsplit_sum]
        have hterm_q : orderSign (lh.2 q).1 * (lh.1 - (lh.2 q).2) ≤ 1 - M := by
          rw [huq, hpq]; dsimp only [c_q]
          cases u <;> simp [orderSign] <;> linarith [hL.1, hL.2]
        have hterm_gt : ∑ r ∈ Finset.univ.filter (fun r : Fin n => q.val < r.val),
              orderSign (lh.2 r).1 * (lh.1 - (lh.2 r).2) ≤ ((n - k - 1 : ℕ) : ℝ) / 2 := by
          have h1 : ∀ r ∈ Finset.univ.filter (fun r : Fin n => q.val < r.val),
              orderSign (lh.2 r).1 * (lh.1 - (lh.2 r).2) ≤ (1 : ℝ) / 2 := by
            intro r hr; rw [hpgt r (Finset.mem_filter.1 hr).2]
            cases (lh.2 r).1 <;> simp [orderSign] <;> linarith [hL.1, hL.2]
          calc _ ≤ ∑ _r ∈ Finset.univ.filter (fun r : Fin n => q.val < r.val), (1 : ℝ) / 2 := Finset.sum_le_sum h1
            _ = ((Finset.univ.filter (fun r : Fin n => q.val < r.val)).card : ℝ) * ((1 : ℝ) / 2) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = ((n - k - 1 : ℕ) : ℝ) / 2 := by
                have hcard : (Finset.univ.filter (fun r : Fin n => q.val < r.val)).card = n - k - 1 := by
                  have hbij : (Finset.univ.filter (fun r : Fin n => q.val < r.val)).card = (Finset.Ioo k n).card :=
                    Finset.card_bij (fun r _ => r.val)
                      (fun r hr => Finset.mem_Ioo.2 ⟨(Finset.mem_filter.1 hr).2, r.isLt⟩)
                      (fun r₁ _ r₂ _ h => Fin.ext h)
                      (fun j hj => ⟨⟨j, (Finset.mem_Ioo.1 hj).2⟩,
                        Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_Ioo.1 hj).1⟩, rfl⟩)
                  rw [hbij, Nat.card_Ioo]
                rw [hcard]; ring
        have hsq_nn : 0 ≤ (Real.sqrt n)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
        have hsum_le :
            (∑ i : Fin k, orderSign (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1 *
                (lh.1 - (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).2)) +
            orderSign (lh.2 q).1 * (lh.1 - (lh.2 q).2) +
            ∑ r ∈ Finset.univ.filter (fun r : Fin n => q.val < r.val),
                orderSign (lh.2 r).1 * (lh.1 - (lh.2 r).2) ≤
            ((∑ i : Fin k, orderSign (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1 *
                (lh.1 - (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).2)) + 1 + ((n - k - 1 : ℕ) : ℝ) / 2) - M := by
          linarith
        calc (Real.sqrt n)⁻¹ * _
            ≤ (Real.sqrt n)⁻¹ *
                (((∑ i : Fin k, orderSign (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1 *
                    (lh.1 - (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).2)) + 1 + ((n - k - 1 : ℕ) : ℝ) / 2) - M) :=
              mul_le_mul_of_nonneg_left hsum_le hsq_nn
          _ = (Real.sqrt n)⁻¹ *
                ((∑ i : Fin k, orderSign (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1 *
                    (lh.1 - (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).2)) + 1 + ((n - k - 1 : ℕ) : ℝ) / 2) -
              (Real.sqrt n)⁻¹ * M := by ring
      have h1 := hA2.strictMono.monotone htg_le
      have h2 := H_sub_le_of_deriv_ge6 hdiff hε (B (trk lh)) ((Real.sqrt n)⁻¹ * M)
        (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) hM_nn)
      linarith
    have hBQ_int : Integrable (fun lh => H (B (trk lh))) Q :=
      (integrable_map_measure (hdiff.continuous.measurable.comp hB_m).aestronglyMeasurable
        htrk_m.aemeasurable).1 (by rwa [htrQ])
    calc ∫ lh in En, H (totalGain lh) ∂Q
        ≤ ∫ lh in En, (H (B (trk lh)) - ε * (Real.sqrt n)⁻¹ * M) ∂Q :=
          integral_mono_ae hH_int_Q.integrableOn (hBQ_int.sub (integrable_const _)).integrableOn hle_ae
      _ = (∫ lh in En, H (B (trk lh)) ∂Q) - ε * (Real.sqrt n)⁻¹ * M * (Q En).toReal := by
          rw [integral_sub hBQ_int.integrableOn (integrable_const _).integrableOn,
            setIntegral_const, smul_eq_mul, Measure.real_def]; ring
      _ = (∫ lh in Ek, H (B lh) ∂Pk) - c0 * M := by
          have hEn_pre : En = trk ⁻¹' Ek := rfl
          have hQEn : Q En = Pk Ek := by rw [hEn_pre, ← Measure.map_apply htrk_m hEk_m, htrQ]
          have hset_int : ∫ lh in En, H (B (trk lh)) ∂Q = ∫ lh in Ek, H (B lh) ∂Pk := by
            rw [hEn_pre, ← htrQ]
            exact (setIntegral_map hEk_m (hdiff.continuous.measurable.comp hB_m).aestronglyMeasurable
              htrk_m.aemeasurable).symm
          rw [hset_int, hQEn]; dsimp only [c0]; ring
  have hsplit : g2 μ H σ τ' =
      (∫ lh in Enᶜ, H (totalGain lh) ∂Q) + (∫ lh in En, H (totalGain lh) ∂Q) := by
    unfold g2; rw [add_comm, integral_add_compl hEn_m hH_int_Q]
  linarith

/-- **History-marginal absolute continuity (`fairCoinHist_ac_histMarg`):**
In any admissible Nash equilibrium `(σ, τ)`, for every `k ≤ n`,
`(histLaw μ (fairCoinStrat1 n) τ k hk).map Prod.snd ≪ (histLaw μ σ τ k hk).map Prod.snd`.
(No `hpos` assumption on `σ.kernel` given `L`!) -/
lemma fairCoinHist_ac_histMarg {n : ℕ} (hn : 0 < n) (μ : Measure ℝ) (H : ℝ → ℝ)
    (hA1 : AssumptionA1 μ) (hA2 : AssumptionA2 H)
    (σ : Strat1 n) (τ : Strat2 n) (hNE : IsNashEquilibrium μ H σ τ) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (histLaw μ (fairCoinStrat1 n) τ k hk).map Prod.snd ≪
      (histLaw μ σ τ k hk).map Prod.snd
  | 0, _ => by
      haveI : IsProbabilityMeasure μ := hA1.isProb
      have h0 : ∀ (σ0 : Strat1 n),
          (histLaw μ σ0 τ 0 (Nat.zero_le n)).map Prod.snd = Measure.dirac (Fin.elim0 : Hist 0) := by
        intro σ0; simp only [histLaw]
        have h0m : Measurable (fun l : ℝ => (l, (Fin.elim0 : Hist 0))) :=
          measurable_id.prodMk measurable_const
        rw [Measure.map_map measurable_snd h0m]
        have : Prod.snd ∘ (fun l : ℝ => (l, (Fin.elim0 : Hist 0))) = fun _ => Fin.elim0 := rfl
        rw [this, Measure.map_const, measure_univ, one_smul]
      rw [h0 (fairCoinStrat1 n), h0 σ]
  | k + 1, hk => by
      haveI : IsProbabilityMeasure μ := hA1.isProb
      let q : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
      let hk' : k ≤ n := Nat.le_of_succ_le hk
      let Pk := histLaw μ σ τ k hk'
      let Pk1 := histLaw μ σ τ (k + 1) hk
      let PHk := Pk.map Prod.snd
      let PHk1 := Pk1.map Prod.snd
      let Qk := histLaw μ (fairCoinStrat1 n) τ k hk'
      let Qk1 := histLaw μ (fairCoinStrat1 n) τ (k + 1) hk
      let QHk := Qk.map Prod.snd
      let QHk1 := Qk1.map Prod.snd
      haveI : IsProbabilityMeasure Pk := histLaw_isProb μ σ τ k hk'
      haveI : IsProbabilityMeasure Pk1 := histLaw_isProb μ σ τ (k + 1) hk
      haveI : IsProbabilityMeasure Qk := histLaw_isProb μ (fairCoinStrat1 n) τ k hk'
      haveI : IsProbabilityMeasure Qk1 := histLaw_isProb μ (fairCoinStrat1 n) τ (k + 1) hk
      haveI : IsFiniteMeasure PHk := Measure.isFiniteMeasure_map _ _
      haveI : IsFiniteMeasure PHk1 := Measure.isFiniteMeasure_map _ _
      haveI : IsFiniteMeasure QHk := Measure.isFiniteMeasure_map _ _
      haveI : IsFiniteMeasure QHk1 := Measure.isFiniteMeasure_map _ _
      have := σ.isMarkov q; have := (fairCoinStrat1 n).isMarkov q; have := τ.isMarkov q
      have ih : QHk ≪ PHk := fairCoinHist_ac_histMarg hn μ H hA1 hA2 σ τ hNE k hk'
      refine Measure.AbsolutelyContinuous.mk fun A hA hA0 => ?_
      have hfu_zero : ∀ u : Order,
          ∀ᵐ h ∂QHk, ((τ.kernel q) h) {p : ℝ | snocHist h (u, p) ∈ A} = 0 := by
        intro u
        let fu : Hist k → ENNReal := fun h => ((τ.kernel q) h) {p : ℝ | snocHist h (u, p) ∈ A}
        have hfu_m : Measurable fu := by
          let k_u : Kernel (Hist k) (Hist (k + 1)) :=
            ((Kernel.id : Kernel (Hist k) (Hist k)) ×ₖ τ.kernel q).map (fun hp => snocHist hp.1 (u, hp.2))
          have hk_u_m : Measurable (fun hp : Hist k × ℝ => snocHist hp.1 (u, hp.2)) :=
            (measurable_snocHist k).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
          have heq : fu = fun h => k_u h A := by
            funext h; dsimp only [fu, k_u]
            rw [Kernel.map_apply _ hk_u_m, Measure.map_apply hk_u_m hA,
              Kernel.prod_apply, Kernel.id_apply, Measure.prod_apply (hk_u_m hA), lintegral_dirac]
            rfl
          rw [heq]; exact Kernel.measurable_coe k_u hA
        let μu : Measure (Hist k) :=
          (Pk1.restrict {lh | (lh.2 (Fin.last k)).1 = u}).map (fun lh => histTrunc6 (Nat.le_succ k) lh.2)
        have htr_m : Measurable (fun lh : ℝ × Hist (k + 1) => histTrunc6 (Nat.le_succ k) lh.2) :=
          (measurable_histTrunc6 (Nat.le_succ k)).comp measurable_snd
        have hμu_le : μu ≤ PHk := by
          calc μu ≤ Pk1.map (fun lh => histTrunc6 (Nat.le_succ k) lh.2) :=
                Measure.map_mono Measure.restrict_le_self htr_m
            _ = (Pk1.map (fun lh => (lh.1, histTrunc6 (Nat.le_succ k) lh.2))).map Prod.snd := by
                rw [Measure.map_map measurable_snd
                  (measurable_fst.prodMk htr_m)]; rfl
            _ = PHk := by
                rw [histLaw_map_trunc6 μ σ τ (Nat.le_succ k) hk]
        have hμu_ac : μu ≪ PHk := Measure.AbsolutelyContinuous.mk fun s _ h0 =>
          le_antisymm ((hμu_le s).trans_eq h0) bot_le
        haveI : IsFiniteMeasure μu := isFiniteMeasure_of_le PHk hμu_le
        haveI : SFinite μu := inferInstance
        haveI : SigmaFinite PHk := inferInstance
        haveI : μu.HaveLebesgueDecomposition PHk := Measure.haveLebesgueDecomposition_of_sigmaFinite μu PHk
        let gu : Hist k → ENNReal := μu.rnDeriv PHk
        have hwd : PHk.withDensity gu = μu := by
          ext s hs
          rw [withDensity_apply _ hs]
          exact Measure.setLIntegral_rnDeriv hμu_ac s
        let Eu : Set (Hist k) := {h | gu h = 0}
        have hEu_m : MeasurableSet Eu :=
          (Measure.measurable_rnDeriv μu PHk) (measurableSet_singleton 0)
        have hμu_Eu0 : μu Eu = 0 := by
          rw [← hwd, withDensity_apply _ hEu_m]
          calc ∫⁻ h in Eu, gu h ∂PHk
              = ∫⁻ _ in Eu, (0 : ENNReal) ∂PHk := setLIntegral_congr_fun hEu_m fun h hh => hh
            _ = 0 := by simp
        have hPH_Eu0 : PHk Eu = 0 := by
          refine step5_hist_zero_imp hn μ H hA1 hA2 σ τ hNE k hk u Eu hEu_m ?_
          rw [Measure.map_apply htr_m hEu_m,
            Measure.restrict_apply (htr_m hEu_m)] at hμu_Eu0
          exact hμu_Eu0
        have hgu_pos : ∀ᵐ h ∂PHk, 0 < gu h := by
          rw [ae_iff]
          have : {h : Hist k | ¬0 < gu h} = Eu := by ext h; simp [Eu]
          rw [this]; exact hPH_Eu0
        have hlin_μu : ∫⁻ h, fu h ∂μu = 0 := by
          have hS_m : MeasurableSet {lh : ℝ × Hist (k + 1) | lh.2 ∈ A ∧ (lh.2 (Fin.last k)).1 = u} :=
            (measurable_snd hA).inter (measurableSet_eq_fun
              (measurable_fst.comp ((measurable_pi_apply (Fin.last k)).comp measurable_snd)) measurable_const)
          have hle_zero : Pk1 {lh : ℝ × Hist (k + 1) | lh.2 ∈ A ∧ (lh.2 (Fin.last k)).1 = u} = 0 := by
            refine le_antisymm ?_ bot_le
            calc Pk1 {lh : ℝ × Hist (k + 1) | lh.2 ∈ A ∧ (lh.2 (Fin.last k)).1 = u}
                ≤ Pk1 (Prod.snd ⁻¹' A) := measure_mono fun _ h => h.1
              _ = PHk1 A := (Measure.map_apply measurable_snd hA).symm
              _ = 0 := hA0
          have hμu_eq : ∀ E : Set (Hist k), MeasurableSet E →
              μu E = ∫⁻ lh, (σ.kernel q lh.swap {u}) * E.indicator (fun _ => (1 : ENNReal)) lh.2 ∂Pk := by
            intro E hE
            rw [Measure.map_apply htr_m hE, Measure.restrict_apply (htr_m hE)]
            let SE : Set (ℝ × Hist (k + 1)) :=
              (fun lh => histTrunc6 (Nat.le_succ k) lh.2) ⁻¹' E ∩ {lh | (lh.2 (Fin.last k)).1 = u}
            have hSE_m : MeasurableSet SE := (htr_m hE).inter
              (measurableSet_eq_fun (measurable_fst.comp ((measurable_pi_apply (Fin.last k)).comp measurable_snd)) measurable_const)
            change Pk1 SE = _
            dsimp only [Pk1, histLaw]
            rw [Measure.bind_apply hSE_m (Kernel.aemeasurable _)]
            refine lintegral_congr fun lh => ?_
            have hsnoc_m : Measurable (fun x : (ℝ × Hist k) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) :=
              (measurable_fst.comp measurable_fst).prodMk
                ((measurable_snocHist k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
            have hpre_lh : MeasurableSet (Prod.mk lh ⁻¹' ((fun x : (ℝ × Hist k) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹' SE)) :=
              measurable_prodMk_left (hsnoc_m hSE_m)
            dsimp only [stepKernel]
            rw [Kernel.map_apply _ hsnoc_m, Measure.map_apply hsnoc_m hSE_m,
              Kernel.prod_apply, Kernel.id_apply, Measure.prod_apply (hsnoc_m hSE_m), lintegral_dirac,
              Kernel.comap_apply, Kernel.prod_apply, Kernel.comap_apply, Measure.prod_apply hpre_lh]
            have hslice : ∀ o : Order,
                τ.kernel q lh.2 (Prod.mk o ⁻¹' (Prod.mk lh ⁻¹' ((fun x : (ℝ × Hist k) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹' SE))) =
                ({u} : Set Order).indicator (fun _ => E.indicator (fun _ => (1 : ENNReal)) lh.2) o := by
              intro o
              have htr_sn : ∀ p : ℝ, histTrunc6 (Nat.le_succ k) (snocHist lh.2 (o, p)) = lh.2 := by
                intro p; funext i; exact @Fin.snoc_castSucc k (fun _ => Order × ℝ) (o, p) lh.2 i
              have hlast_sn : ∀ p : ℝ, (snocHist lh.2 (o, p) (Fin.last k)).1 = o :=
                fun p => congr_arg Prod.fst (@Fin.snoc_last k (fun _ => Order × ℝ) (o, p) lh.2)
              by_cases ho : o = u
              · subst ho; by_cases hlE : lh.2 ∈ E
                · have : Prod.mk o ⁻¹' (Prod.mk lh ⁻¹' ((fun x : (ℝ × Hist k) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹' SE)) = Set.univ := by
                    ext p; simp [SE, htr_sn p, hlast_sn p, hlE]
                  rw [this, measure_univ]; simp [Set.indicator, hlE]
                · have : Prod.mk o ⁻¹' (Prod.mk lh ⁻¹' ((fun x : (ℝ × Hist k) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹' SE)) = ∅ := by
                    ext p; simp [SE, htr_sn p, hlast_sn p, hlE]
                  rw [this, measure_empty]; simp [Set.indicator, hlE]
              · have : Prod.mk o ⁻¹' (Prod.mk lh ⁻¹' ((fun x : (ℝ × Hist k) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹' SE)) = ∅ := by
                  ext p; simp [SE, htr_sn p, hlast_sn p, ho]
                rw [this, measure_empty]; simp [Set.indicator, ho]
            simp only [Prod.fst_swap]
            rw [lintegral_congr hslice, lintegral_indicator (measurableSet_singleton u),
              lintegral_const, Measure.restrict_apply_univ, mul_comm]
          have hlin_eq : ∫⁻ h, fu h ∂μu =
              ∫⁻ lh, (σ.kernel q lh.swap {u}) * fu lh.2 ∂Pk := by
            let ν : Measure (Hist k) :=
              (Pk.withDensity (fun lh => σ.kernel q lh.swap {u})).map Prod.snd
            have hσu_m : Measurable (fun lh : ℝ × Hist k => σ.kernel q lh.swap {u}) :=
              (Kernel.measurable_coe (σ.kernel q) (measurableSet_singleton u)).comp measurable_swap
            have hμu_eq_ν : μu = ν := by
              ext E hE
              rw [hμu_eq E hE, Measure.map_apply measurable_snd hE,
                withDensity_apply _ (measurable_snd hE)]
              rw [← lintegral_indicator (measurable_snd hE)]
              refine lintegral_congr fun lh => ?_
              by_cases hl : lh.2 ∈ E <;> simp [Set.indicator, hl]
            rw [hμu_eq_ν, lintegral_map hfu_m measurable_snd]
            exact lintegral_withDensity_eq_lintegral_mul Pk hσu_m (hfu_m.comp measurable_snd)
          rw [hlin_eq]
          have hstep_eq : ∫⁻ lh, (σ.kernel q lh.swap {u}) * fu lh.2 ∂Pk =
              Pk1 {lh : ℝ × Hist (k + 1) | lh.2 ∈ A ∧ (lh.2 (Fin.last k)).1 = u} := by
            dsimp only [Pk1, histLaw]
            rw [Measure.bind_apply hS_m (Kernel.aemeasurable _)]
            refine lintegral_congr fun lh => ?_
            have hsnoc_m : Measurable (fun x : (ℝ × Hist k) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) :=
              (measurable_fst.comp measurable_fst).prodMk
                ((measurable_snocHist k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
            have hpre_lh : MeasurableSet (Prod.mk lh ⁻¹' ((fun x : (ℝ × Hist k) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹'
                {lh' : ℝ × Hist (k + 1) | lh'.2 ∈ A ∧ (lh'.2 (Fin.last k)).1 = u})) :=
              measurable_prodMk_left (hsnoc_m hS_m)
            dsimp only [stepKernel]
            rw [Kernel.map_apply _ hsnoc_m, Measure.map_apply hsnoc_m hS_m,
              Kernel.prod_apply, Kernel.id_apply, Measure.prod_apply (hsnoc_m hS_m), lintegral_dirac,
              Kernel.comap_apply, Kernel.prod_apply, Kernel.comap_apply, Measure.prod_apply hpre_lh]
            have hslice : ∀ o : Order,
                τ.kernel q lh.2 (Prod.mk o ⁻¹' (Prod.mk lh ⁻¹' ((fun x : (ℝ × Hist k) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹'
                  {lh' : ℝ × Hist (k + 1) | lh'.2 ∈ A ∧ (lh'.2 (Fin.last k)).1 = u}))) =
                ({u} : Set Order).indicator (fun _ => fu lh.2) o := by
              intro o
              have hlast_sn : ∀ p : ℝ, (snocHist lh.2 (o, p) (Fin.last k)).1 = o :=
                fun p => congr_arg Prod.fst (@Fin.snoc_last k (fun _ => Order × ℝ) (o, p) lh.2)
              by_cases ho : o = u
              · subst ho; rw [Set.indicator_of_mem (Set.mem_singleton o)]
                congr 1; ext p; simp [hlast_sn p]
              · have : Prod.mk o ⁻¹' (Prod.mk lh ⁻¹' ((fun x : (ℝ × Hist k) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹'
                    {lh' : ℝ × Hist (k + 1) | lh'.2 ∈ A ∧ (lh'.2 (Fin.last k)).1 = u})) = ∅ := by
                  ext p; simp [hlast_sn p, ho]
                rw [this, measure_empty, Set.indicator_of_notMem (by simpa using ho)]
            simp only [Prod.fst_swap]
            rw [lintegral_congr hslice, lintegral_indicator (measurableSet_singleton u),
              lintegral_const, Measure.restrict_apply_univ, mul_comm]
          rw [hstep_eq, hle_zero]
        have hmul0 : ∫⁻ h, gu h * fu h ∂PHk = 0 := by
          have := lintegral_withDensity_eq_lintegral_mul PHk (Measure.measurable_rnDeriv μu PHk) hfu_m
          rw [hwd] at this
          exact this.symm.trans hlin_μu
        have hprod_ae : ∀ᵐ h ∂PHk, gu h * fu h = 0 :=
          (lintegral_eq_zero_iff ((Measure.measurable_rnDeriv μu PHk).mul hfu_m)).1 hmul0
        have hfu_PH : ∀ᵐ h ∂PHk, fu h = 0 := by
          filter_upwards [hgu_pos, hprod_ae] with h hg hgf
          exact (mul_eq_zero.1 hgf).resolve_left (ne_of_gt hg)
        exact ih.ae_le hfu_PH
      -- Now evaluate `QHk1 A = 0`.
      rw [Measure.map_apply measurable_snd hA]
      dsimp only [Qk1, histLaw]
      rw [Measure.bind_apply (measurable_snd hA) (Kernel.aemeasurable _)]
      refine (lintegral_eq_zero_iff (Kernel.measurable_coe _ (measurable_snd hA))).2 ?_
      have hQ_all : ∀ᵐ h ∂QHk, ∀ u : Order, ((τ.kernel q) h) {p : ℝ | snocHist h (u, p) ∈ A} = 0 :=
        Filter.eventually_all.2 hfu_zero
      filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hQ_all] with lh hlh
      have hsnoc_m : Measurable (fun x : (ℝ × Hist k) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) :=
        (measurable_fst.comp measurable_fst).prodMk
          ((measurable_snocHist k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have hpre_lh : MeasurableSet (Prod.mk lh ⁻¹' ((fun x : (ℝ × Hist k) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹' (Prod.snd ⁻¹' A))) :=
        measurable_prodMk_left (hsnoc_m (measurable_snd hA))
      dsimp only [stepKernel]
      rw [Kernel.map_apply _ hsnoc_m, Measure.map_apply hsnoc_m (measurable_snd hA),
        Kernel.prod_apply, Kernel.id_apply, Measure.prod_apply (hsnoc_m (measurable_snd hA)), lintegral_dirac,
        Kernel.comap_apply, Kernel.prod_apply, Kernel.comap_apply, Measure.prod_apply hpre_lh]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hpre_lh)).2 (ae_of_all _ fun u => ?_)
      exact hlh u

/-- **Claim (c) (`step6_prices_eq_avgPure_ae`):**
Given (a) (`totalGain = pureM pbar L` a.s.), every round's price equals `avgPure τ` evaluated
at the previous orders, almost surely under `gameLaw μ σ τ`.
(No `hpos` assumption on `σ.kernel` given `L`!) -/
theorem step6_prices_eq_avgPure_ae {n : ℕ} (hn : 0 < n) (μ : Measure ℝ) (H : ℝ → ℝ)
    (hA1 : AssumptionA1 μ) (hA2 : AssumptionA2 H)
    (σ : Strat1 n) (τ : Strat2 n) (hNE : IsNashEquilibrium μ H σ τ)
    (ha : totalGain =ᵐ[gameLaw μ σ τ] fun lh => pureM (avgPure τ) lh.1) :
    ∀ᵐ lh ∂(gameLaw μ σ τ), ∀ q : Fin n,
      (lh.2 q).2 = avgPure τ q (fun i => (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1) := by
  haveI : IsProbabilityMeasure μ := hA1.isProb
  let pbar := avgPure τ
  let Q := fairCoinLaw μ τ
  haveI : IsProbabilityMeasure Q := histLaw_isProb μ (fairCoinStrat1 n) τ n le_rfl
  have hQHacPH : Q.map Prod.snd ≪ (gameLaw μ σ τ).map Prod.snd :=
    fairCoinHist_ac_histMarg hn μ H hA1 hA2 σ τ hNE n le_rfl
  have hPacQ : gameLaw μ σ τ ≪ Q := gameLaw_ac_fairCoinLaw μ σ τ
  let dH : Fin n → Hist n → ℝ := fun q h =>
    orderSign (h q).1 *
      ((h q).2 - pbar q (fun i => (h ⟨i.val, lt_trans i.isLt q.isLt⟩).1))
  let d : Fin n → ℝ × Hist n → ℝ := fun q lh => dH q lh.2
  -- Under `gameLaw μ σ τ`, `∑ q, d q ≤ 0` a.s. (`l * S(ω)` cancels out of `totalGain = pureM pbar l`).
  have hsum_le_P : (fun lh => ∑ q : Fin n, d q lh) ≤ᵐ[gameLaw μ σ τ] 0 := by
    filter_upwards [ha] with lh hlh
    let ω : OrderSeq n := fun q => (lh.2 q).1
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
    have hsub := sub_pureM_le_pureA pbar lh.1 ω
    have htg : totalGain lh =
        lh.1 * orderSum ω - (Real.sqrt n)⁻¹ * ∑ q : Fin n, orderSign (ω q) * (lh.2 q).2 := by
      unfold totalGain orderSum
      have h : ∑ q : Fin n, orderSign (ω q) * (lh.1 - (lh.2 q).2) =
          lh.1 * (∑ q : Fin n, orderSign (ω q)) -
          ∑ q : Fin n, orderSign (ω q) * (lh.2 q).2 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun q _ => mul_comm _ _
      rw [h]; ring
    have hlh' : totalGain lh = pureM pbar lh.1 := hlh
    rw [hlh'] at htg
    have hA_le : (Real.sqrt n)⁻¹ * ∑ q : Fin n, orderSign (ω q) * (lh.2 q).2 ≤ pureA pbar ω := by
      linarith
    unfold pureA at hA_le
    have hsum_le' : ∑ q : Fin n, orderSign (ω q) * (lh.2 q).2 ≤
        ∑ q : Fin n, orderSign (ω q) * pbar q (prefixOrder q ω) :=
      (mul_le_mul_iff_right₀ (inv_pos.2 hsqrt_pos)).1 hA_le
    have hd_eq : ∑ q : Fin n, d q lh =
        (∑ q : Fin n, orderSign (ω q) * (lh.2 q).2) -
        ∑ q : Fin n, orderSign (ω q) * pbar q (prefixOrder q ω) := by
      dsimp only [d, dH]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ => by
        change orderSign (lh.2 q).1 * ((lh.2 q).2 - pbar q (prefixOrder q ω)) =
          orderSign (lh.2 q).1 * (lh.2 q).2 - orderSign (lh.2 q).1 * pbar q (prefixOrder q ω)
        ring
    rw [hd_eq]; exact sub_nonpos.mpr hsum_le'
  -- Transfer `∑ q, dH q ≤ 0` from `P` to `P_H`, then to `Q_H` via `hQHacPH`, then to `Q`!
  have hdH_sum_m : Measurable (fun h : Hist n => ∑ q : Fin n, dH q h) :=
    Finset.measurable_sum Finset.univ fun q _ =>
      ((measurable_of_finite orderSign).comp (measurable_fst.comp (measurable_pi_apply q))).mul
        ((measurable_snd.comp (measurable_pi_apply q)).sub
          ((measurable_of_finite (pbar q)).comp
            (measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply (⟨i.val, lt_trans i.isLt q.isLt⟩ : Fin n)))))
  have hsum_le_PH : (fun h : Hist n => ∑ q : Fin n, dH q h) ≤ᵐ[(gameLaw μ σ τ).map Prod.snd] 0 := by
    change ∀ᵐ h ∂(gameLaw μ σ τ).map Prod.snd, ∑ q : Fin n, dH q h ≤ 0
    rw [ae_map_iff measurable_snd.aemeasurable (measurableSet_le hdH_sum_m measurable_const)]
    exact hsum_le_P
  have hsum_le : (fun lh => ∑ q : Fin n, d q lh) ≤ᵐ[Q] 0 :=
    ae_of_ae_map measurable_snd.aemeasurable (hQHacPH.ae_le hsum_le_PH)
  -- Integrability of each `d q` under `Q` (from `fixedOrderInt_implies_onPathInt`!).
  have honQ := fixedOrderInt_implies_onPathInt μ (fairCoinStrat1 n) τ hNE.fixedInt
  have hd_int : ∀ q : Fin n, Integrable (d q) Q := by
    intro q
    have hpb_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ v : OrderSeq q.val, |pbar q v| ≤ B := by
      let B := Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩ (fun v : OrderSeq q.val => |pbar q v|)
      exact ⟨B, le_trans (abs_nonneg (pbar q fun _ => false))
        (Finset.le_sup' (f := fun v : OrderSeq q.val => |pbar q v|) (Finset.mem_univ (fun _ => false))),
        fun v => Finset.le_sup' (f := fun v : OrderSeq q.val => |pbar q v|) (Finset.mem_univ v)⟩
    obtain ⟨B, _, hB⟩ := hpb_bdd
    have hpb_int : Integrable (fun lh : ℝ × Hist n =>
        pbar q (fun i => (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1)) Q := by
      have hm : Measurable (fun lh : ℝ × Hist n =>
          pbar q (fun i => (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1)) :=
        (measurable_of_finite (pbar q)).comp
          (measurable_pi_iff.2 fun i : Fin q.val =>
            measurable_fst.comp ((measurable_pi_apply (⟨i.val, lt_trans i.isLt q.isLt⟩ : Fin n)).comp measurable_snd))
      exact Integrable.of_bound hm.aestronglyMeasurable B
        (ae_of_all _ fun lh => (Real.norm_eq_abs _).trans_le (hB _))
    have hdiff := (honQ q).sub hpb_int
    refine hdiff.norm.mono' ?_ (ae_of_all _ fun lh => ?_)
    · exact ((measurable_of_finite orderSign).comp (measurable_fst.comp
        ((measurable_pi_apply q).comp measurable_snd))).aestronglyMeasurable.mul
        hdiff.aestronglyMeasurable
    · simp only [Real.norm_eq_abs, d, dH, abs_mul, Pi.sub_apply]
      have hs1 : |orderSign (lh.2 q).1| = 1 := by cases (lh.2 q).1 <;> simp [orderSign]
      rw [hs1, one_mul]
  -- Mean of `∑ d q` under `Q` is `0`, so `∑ d q = 0` `Q`-a.s.!
  have hsum_int : Integrable (fun lh => ∑ q : Fin n, d q lh) Q := by
    have : ∀ s : Finset (Fin n), Integrable (fun lh => ∑ q ∈ s, d q lh) Q := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha iht =>
        have : (fun lh => ∑ q ∈ insert a t, d q lh) = fun lh => d a lh + ∑ q ∈ t, d q lh := by
          ext lh; exact Finset.sum_insert ha
        rw [this]; exact (hd_int a).add iht
    exact this Finset.univ
  have hsum_mean : ∫ lh, ∑ q : Fin n, d q lh ∂Q = 0 := by
    have : ∀ s : Finset (Fin n), ∫ lh, ∑ q ∈ s, d q lh ∂Q = 0 := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha iht =>
        have hfn : (fun lh => ∑ q ∈ insert a t, d q lh) = fun lh => d a lh + ∑ q ∈ t, d q lh := by
          ext lh; exact Finset.sum_insert ha
        have ht_int : Integrable (fun lh => ∑ q ∈ t, d q lh) Q := by
          clear iht hfn ha
          induction t using Finset.induction_on with
          | empty => simp
          | @insert x y hx ihy =>
            have : (fun lh => ∑ q ∈ insert x y, d q lh) = fun lh => d x lh + ∑ q ∈ y, d q lh := by
              ext lh; exact Finset.sum_insert hx
            rw [this]; exact (hd_int x).add ihy
        rw [hfn, integral_add (hd_int a) ht_int, iht, add_zero]
        exact fairCoin_integral_diff_eq_zero μ τ hNE.fixedInt pbar a
    exact this Finset.univ
  have hsum0Q : (fun lh => ∑ q : Fin n, d q lh) =ᵐ[Q] 0 :=
    ae_eq_of_le_of_integral_eq6 (Q := Q) hsum_le hsum_int (integrable_zero (ℝ × Hist n) ℝ Q) (by simpa using hsum_mean)
  -- Apply `step6_martingale_diff_eq_zero_ae6` with the natural filtration `ℱ i = comap (histPrefix i)`.
  let ℱ : Fin (n + 1) → MeasurableSpace (ℝ × Hist n) :=
    fun i => MeasurableSpace.comap (histPrefix i.val (Nat.le_of_lt_succ i.isLt)) inferInstance
  have hℱ_le : ∀ i : Fin (n + 1), ℱ i ≤ Prod.instMeasurableSpace := fun i =>
    (measurable_histPrefix i.val (Nat.le_of_lt_succ i.isLt)).comap_le
  have hℱ_mono : Monotone ℱ := by
    intro i j hij
    have hfac : histPrefix (n := n) i.val (Nat.le_of_lt_succ i.isLt) =
        (fun lh : ℝ × Hist j.val => (lh.1, fun m : Fin i.val => lh.2 ⟨m.val, lt_of_lt_of_le m.isLt hij⟩)) ∘
        histPrefix j.val (Nat.le_of_lt_succ j.isLt) := rfl
    rw [show ℱ i = MeasurableSpace.comap _ inferInstance from rfl, hfac, ← MeasurableSpace.comap_comp]
    refine MeasurableSpace.comap_mono ?_
    exact (measurable_fst.prodMk (measurable_pi_iff.2 fun m =>
      (measurable_pi_apply (⟨m.val, lt_of_lt_of_le m.isLt hij⟩ : Fin j.val)).comp measurable_snd)).comap_le
  have hd_meas : ∀ q : Fin n, StronglyMeasurable[ℱ ⟨q.val + 1, Nat.succ_lt_succ q.isLt⟩] (d q) := by
    intro q
    let g : ℝ × Hist (q.val + 1) → ℝ := fun lh =>
      orderSign (lh.2 (Fin.last q.val)).1 *
        ((lh.2 (Fin.last q.val)).2 - pbar q (fun i => (lh.2 i.castSucc).1))
    have hg_m : Measurable g :=
      ((measurable_of_finite orderSign).comp (measurable_fst.comp ((measurable_pi_apply (Fin.last q.val)).comp measurable_snd))).mul
        ((measurable_snd.comp ((measurable_pi_apply (Fin.last q.val)).comp measurable_snd)).sub
          ((measurable_of_finite (pbar q)).comp
            (measurable_pi_iff.2 fun i => measurable_fst.comp ((measurable_pi_apply i.castSucc).comp measurable_snd))))
    have heq : d q = g ∘ histPrefix (q.val + 1) (Nat.succ_le_of_lt q.isLt) := rfl
    rw [heq]
    exact hg_m.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  have hd_mart : ∀ (q r : Fin n), q.val ≤ r.val →
      Q[d r | ℱ ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩] =ᵐ[Q] 0 := by
    intro q r hqr
    haveI : SigmaFinite (Q.trim (hℱ_le ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩)) :=
      IsFiniteMeasure.toSigmaFinite _
    haveI : SigmaFinite (Q.trim (hℱ_le ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)) :=
      IsFiniteMeasure.toSigmaFinite _
    have hr0 : Q[d r | ℱ ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩] =ᵐ[Q] 0 := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq (hℱ_le ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)
        (hd_int r) (fun _ _ _ => integrableOn_zero) (fun s hs _ => ?_)
        (stronglyMeasurable_zero.aestronglyMeasurable)).symm
      obtain ⟨A, hA, rfl⟩ := hs
      rw [integral_zero]
      exact (fairCoin_setIntegral_diff_eq_zero μ τ hNE.fixedInt pbar r hA).symm
    have hle_qr : ℱ ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩ ≤ ℱ ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ :=
      hℱ_mono hqr
    calc Q[d r | ℱ ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩]
        =ᵐ[Q] Q[Q[d r | ℱ ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩] | ℱ ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩] :=
          (condExp_condExp_of_le hle_qr (hℱ_le ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩)).symm
      _ =ᵐ[Q] Q[(0 : ℝ × Hist n → ℝ) | ℱ ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩] :=
          condExp_congr_ae hr0
      _ =ᵐ[Q] 0 := by rw [condExp_zero]
  have hd0 := step6_martingale_diff_eq_zero_ae6 Q ℱ hℱ_le hℱ_mono d hd_int hd_meas hd_mart hsum0Q
  have hallQ : ∀ᵐ lh ∂Q, ∀ q : Fin n, d q lh = 0 :=
    (Filter.eventually_all.2 hd0)
  have hallP : ∀ᵐ lh ∂(gameLaw μ σ τ), ∀ q : Fin n, d q lh = 0 := hPacQ.ae_le hallQ
  filter_upwards [hallP] with lh hlh q
  have h := hlh q
  dsimp only [d, dH] at h
  cases hu : (lh.2 q).1 <;> simp [hu, orderSign] at h <;> linarith


/-- **(e) Assembly of `IsReducedEquilibrium` from (a), (c), (d) (NO `sorry` here):**
given (a)–(d) and `σstar` matching the joint law, prove directly that
`(σstar, avgPure τ)` is a reduced equilibrium of `Ḡ_n(μ)`. -/
theorem reduced_eq_of_abcd {n : ℕ} (hn : 0 < n) (μ : Measure ℝ) (H : ℝ → ℝ)
    (hA1 : AssumptionA1 μ) (hA2 : AssumptionA2 H)
    (σ : Strat1 n) (τ : Strat2 n) (hNE : IsNashEquilibrium μ H σ τ)
    (ha : totalGain =ᵐ[gameLaw μ σ τ] fun lh => pureM (avgPure τ) lh.1)
    (hc : ∀ᵐ lh ∂(gameLaw μ σ τ), ∀ q : Fin n,
      (lh.2 q).2 = avgPure τ q (histPrefixOrder q lh))
    (hd : ∀ (q : Fin n) (v : OrderSeq q.val),
      ∫ lh in {lh : ℝ × Hist n | histPrefixOrder q lh = v},
        orderSign (lh.2 q).1 * deriv H (totalGain lh) ∂(gameLaw μ σ τ) = 0)
    (σstar : ReducedStrat1 n)
    (hlaw : gameLaw μ σ τ = gameLaw μ (embedRed1 σstar) (embedPure (avgPure τ))) :
    IsReducedEquilibrium μ H σstar (avgPure τ) := by
  haveI : IsProbabilityMeasure μ := hA1.isProb
  let P := gameLaw μ σ τ
  haveI : IsProbabilityMeasure P := histLaw_isProb μ σ τ n le_rfl
  let pbar := avgPure τ
  refine ⟨?_, ?_⟩
  · -- Player 1 optimality: every reduced σ' gets ≤ E_μ[pureM pbar L] = g1 σstar pbar
    intro σ'
    have hgain' := integrable_totalGain μ hA1 (embedRed1 σ') (embedPure pbar) (fixedOrderInt_embedPure pbar)
    have hgain_eq := integrable_totalGain μ hA1 σ τ hNE.fixedInt
    obtain ⟨C, hC0, hC⟩ := abs_pureM_le pbar
    have hM_int_μ : Integrable (pureM pbar) μ := by
      obtain ⟨fμ, _, _, hμeq⟩ := hA1.exists_density
      have hL : ∀ᵐ l ∂μ, l ∈ Icc (0 : ℝ) 1 := by
        rw [hμeq]; refine ae_iff.2 ?_
        change ((volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun l => ENNReal.ofReal (fμ l))) (Icc (0 : ℝ) 1)ᶜ = 0
        rw [withDensity_apply _ measurableSet_Icc.compl, Measure.restrict_restrict measurableSet_Icc.compl,
          compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
      refine Integrable.of_bound (continuous_pureM pbar).aestronglyMeasurable (2 * C) ?_
      filter_upwards [hL] with l hl
      have hml := hC l; rw [abs_of_nonneg hl.1] at hml
      rw [Real.norm_eq_abs]; nlinarith [hl.2, hC0]
    have hM_int' : Integrable (fun lh : ℝ × Hist n => pureM pbar lh.1)
        (gameLaw μ (embedRed1 σ') (embedPure pbar)) := by
      have hfst : (gameLaw μ (embedRed1 σ') (embedPure pbar)).map Prod.fst = μ :=
        histLaw_map_fst μ (embedRed1 σ') (embedPure pbar) n le_rfl
      exact (integrable_map_measure (continuous_pureM pbar).aestronglyMeasurable
        measurable_fst.aemeasurable).1 (by rwa [hfst])
    have hle : g1 μ (embedRed1 σ') (embedPure pbar) ≤ ∫ l, pureM pbar l ∂μ := by
      unfold g1
      calc ∫ lh, totalGain lh ∂(gameLaw μ (embedRed1 σ') (embedPure pbar))
          ≤ ∫ lh, pureM pbar lh.1 ∂(gameLaw μ (embedRed1 σ') (embedPure pbar)) := by
            refine integral_mono_ae hgain' hM_int' ?_
            filter_upwards [histLaw_embedPure_prices_ae μ (embedRed1 σ') pbar n le_rfl] with lh hplh
            let ω : OrderSeq n := fun q => (lh.2 q).1
            have htg : totalGain lh =
                (Real.sqrt n)⁻¹ * ∑ q : Fin n, orderSign (ω q) * (lh.1 - pbar q (prefixOrder q ω)) := by
              unfold totalGain; congr 1; exact Finset.sum_congr rfl fun q _ => by rw [hplh q]; rfl
            rw [htg, totalGain_pure_eq]; exact le_pureM pbar lh.1 ω
        _ = ∫ l, pureM pbar l ∂μ := by
            conv_rhs => rw [← histLaw_map_fst μ (embedRed1 σ') (embedPure pbar) n le_rfl]
            exact (integral_map measurable_fst.aemeasurable (continuous_pureM pbar).aestronglyMeasurable).symm
    have heq : g1 μ (embedRed1 σstar) (embedPure pbar) = ∫ l, pureM pbar l ∂μ := by
      unfold g1; rw [← hlaw]
      calc ∫ lh, totalGain lh ∂P
          = ∫ lh, pureM pbar lh.1 ∂P := integral_congr_ae ha
        _ = ∫ l, pureM pbar l ∂μ := by
            conv_rhs => rw [← histLaw_map_fst μ σ τ n le_rfl]
            exact (integral_map measurable_fst.aemeasurable (continuous_pureM pbar).aestronglyMeasurable).symm
    linarith
  · -- Player 2 optimality: convex 1D function φ(t) = ∫ H (X - t * s) dP has deriv φ 0 = 0, so φ 0 ≤ φ 1
    intro p'
    obtain ⟨ε, K, hε, hderiv⟩ := hA2.deriv_bounds
    have hK : 0 ≤ K := le_of_lt (lt_trans hε (lt_trans (hderiv 0).1 (hderiv 0).2))
    have hdiff : Differentiable ℝ H := hA2.contDiff.differentiable (by norm_num)
    have hbound : ∀ x : ℝ, |deriv H x| ≤ K := fun x => abs_le.2 ⟨by linarith [(hderiv x).1], le_of_lt (hderiv x).2⟩
    let s : ℝ × Hist n → ℝ := fun lh =>
      (Real.sqrt n)⁻¹ * ∑ q : Fin n,
        orderSign (lh.2 q).1 * (p' q (histPrefixOrder q lh) - pbar q (histPrefixOrder q lh))
    -- Boundedness of `s` since `OrderSeq n` is finite
    have hs_meas : Measurable s := by
      change Measurable fun lh =>
        (Real.sqrt n)⁻¹ * ∑ q : Fin n,
          orderSign (lh.2 q).1 * (p' q (histPrefixOrder q lh) - pbar q (histPrefixOrder q lh))
      refine (Finset.measurable_sum Finset.univ fun q _ => ?_).const_mul (Real.sqrt n)⁻¹
      exact ((measurable_of_finite orderSign).comp (measurable_fst.comp ((measurable_pi_apply q).comp measurable_snd))).mul
        (((measurable_of_finite (p' q)).comp (measurable_histPrefixOrder q)).sub
          ((measurable_of_finite (pbar q)).comp (measurable_histPrefixOrder q)))
    have hs_bdd_exists : ∃ C : ℝ, 0 ≤ C ∧ ∀ lh : ℝ × Hist n, |s lh| ≤ C := by
      let f : OrderSeq n → ℝ := fun ω =>
        |(Real.sqrt n)⁻¹ * ∑ q : Fin n, orderSign (ω q) * (p' q (prefixOrder q ω) - pbar q (prefixOrder q ω))|
      let C := Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩ f
      refine ⟨C, le_trans (abs_nonneg _) (Finset.le_sup' (f := f) (Finset.mem_univ (fun _ => false))), fun lh => ?_⟩
      exact Finset.le_sup' (f := f) (Finset.mem_univ (fun q => (lh.2 q).1))
    obtain ⟨C, hC0, hC⟩ := hs_bdd_exists
    have hHX_int : Integrable (fun lh => H (totalGain lh)) P :=
      integrable_H_totalGain μ H hA1 hA2 σ τ hNE.fixedInt
    have hX_meas : AEStronglyMeasurable totalGain P :=
      (integrable_totalGain μ hA1 σ τ hNE.fixedInt).aestronglyMeasurable
    -- Derivative-free direct proof via convexity + (d): ∫ s * deriv H(X) dP = 0
    have htotalGain_meas : Measurable (totalGain (n := n)) := by
      change Measurable fun lh : ℝ × Hist n =>
        (Real.sqrt n)⁻¹ * ∑ r : Fin n, orderSign (lh.2 r).1 * (lh.1 - (lh.2 r).2)
      refine (Finset.measurable_sum Finset.univ fun r _ => ?_).const_mul (Real.sqrt n)⁻¹
      exact ((measurable_of_finite orderSign).comp (measurable_fst.comp ((measurable_pi_apply r).comp measurable_snd))).mul
        (measurable_fst.sub (measurable_snd.comp ((measurable_pi_apply r).comp measurable_snd)))
    have hsum_zero_int : ∫ lh, s lh * deriv H (totalGain lh) ∂P = 0 := by
      have hterm_int : ∀ q : Fin n, Integrable (fun lh : ℝ × Hist n =>
          orderSign (lh.2 q).1 * (p' q (histPrefixOrder q lh) - pbar q (histPrefixOrder q lh)) *
          deriv H (totalGain lh)) P := by
        intro q
        let Bq := Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩
          (fun ω : OrderSeq n => |p' q (prefixOrder q ω) - pbar q (prefixOrder q ω)|)
        have hm : Measurable (fun lh : ℝ × Hist n =>
            orderSign (lh.2 q).1 * (p' q (histPrefixOrder q lh) - pbar q (histPrefixOrder q lh)) *
            deriv H (totalGain lh)) :=
          (((measurable_of_finite orderSign).comp (measurable_fst.comp ((measurable_pi_apply q).comp measurable_snd))).mul
            (((measurable_of_finite (p' q)).comp (measurable_histPrefixOrder q)).sub
              ((measurable_of_finite (pbar q)).comp (measurable_histPrefixOrder q)))).mul
            ((measurable_deriv H).comp htotalGain_meas)
        refine Integrable.of_bound hm.aestronglyMeasurable (Bq * K) (ae_of_all _ fun lh => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hs1 : |orderSign (lh.2 q).1| = 1 := by cases (lh.2 q).1 <;> simp [orderSign]
        rw [hs1, one_mul]
        have hbq : |p' q (histPrefixOrder q lh) - pbar q (histPrefixOrder q lh)| ≤ Bq :=
          Finset.le_sup' (f := fun ω : OrderSeq n => |p' q (prefixOrder q ω) - pbar q (prefixOrder q ω)|)
            (Finset.mem_univ (fun r => (lh.2 r).1))
        exact mul_le_mul hbq (hbound _) (abs_nonneg _) (le_trans (abs_nonneg _) hbq)
      have hint_set : ∀ (t : Finset (Fin n)),
          Integrable (fun lh => ∑ r ∈ t,
            orderSign (lh.2 r).1 * (p' r (histPrefixOrder r lh) - pbar r (histPrefixOrder r lh)) *
            deriv H (totalGain lh)) P := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a b ha ihb =>
          have : (fun lh => ∑ r ∈ insert a b,
              orderSign (lh.2 r).1 * (p' r (histPrefixOrder r lh) - pbar r (histPrefixOrder r lh)) *
              deriv H (totalGain lh)) = fun lh =>
              orderSign (lh.2 a).1 * (p' a (histPrefixOrder a lh) - pbar a (histPrefixOrder a lh)) *
                deriv H (totalGain lh) +
              ∑ r ∈ b,
                orderSign (lh.2 r).1 * (p' r (histPrefixOrder r lh) - pbar r (histPrefixOrder r lh)) *
                deriv H (totalGain lh) := by
            ext lh; exact Finset.sum_insert ha
          rw [this]; exact (hterm_int a).add ihb
      have hexpand : (fun lh => s lh * deriv H (totalGain lh)) = fun lh =>
          (Real.sqrt n)⁻¹ * ∑ q : Fin n,
            orderSign (lh.2 q).1 * (p' q (histPrefixOrder q lh) - pbar q (histPrefixOrder q lh)) *
            deriv H (totalGain lh) := by
        ext lh; dsimp [s]; rw [mul_assoc, Finset.sum_mul]
      rw [hexpand, integral_const_mul]
      have hind : ∀ t : Finset (Fin n),
          ∫ lh, ∑ q ∈ t,
            orderSign (lh.2 q).1 * (p' q (histPrefixOrder q lh) - pbar q (histPrefixOrder q lh)) *
            deriv H (totalGain lh) ∂P = 0 := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | @insert q rest hq ih =>
          have hf : (fun lh => ∑ r ∈ insert q rest,
              orderSign (lh.2 r).1 * (p' r (histPrefixOrder r lh) - pbar r (histPrefixOrder r lh)) *
              deriv H (totalGain lh)) = fun lh =>
              (orderSign (lh.2 q).1 * (p' q (histPrefixOrder q lh) - pbar q (histPrefixOrder q lh)) *
                deriv H (totalGain lh)) +
              ∑ r ∈ rest,
                orderSign (lh.2 r).1 * (p' r (histPrefixOrder r lh) - pbar r (histPrefixOrder r lh)) *
                deriv H (totalGain lh) := by
            ext lh; exact Finset.sum_insert hq
          rw [hf, integral_add (hterm_int q) (hint_set rest), ih, add_zero]
          have hpart_eq : (fun lh : ℝ × Hist n =>
              orderSign (lh.2 q).1 * (p' q (histPrefixOrder q lh) - pbar q (histPrefixOrder q lh)) *
              deriv H (totalGain lh)) = fun lh =>
              ∑ v : OrderSeq q.val,
                Set.indicator {lh | histPrefixOrder q lh = v}
                  (fun lh => (p' q v - pbar q v) * (orderSign (lh.2 q).1 * deriv H (totalGain lh))) lh := by
            ext lh
            rw [Finset.sum_eq_single (histPrefixOrder q lh)]
            · simp; ring
            · intro v _ hv
              rw [Set.indicator_of_notMem]
              exact Ne.symm hv
            · intro h; exact absurd (Finset.mem_univ _) h
          have hind_v : ∀ v : OrderSeq q.val,
              Integrable (Set.indicator {lh : ℝ × Hist n | histPrefixOrder q lh = v}
                (fun lh => (p' q v - pbar q v) * (orderSign (lh.2 q).1 * deriv H (totalGain lh)))) P := by
            intro v
            have hmv : MeasurableSet {lh : ℝ × Hist n | histPrefixOrder q lh = v} :=
              (measurable_histPrefixOrder q) (measurableSet_singleton v)
            have hmi : Measurable (fun lh : ℝ × Hist n =>
                (p' q v - pbar q v) * (orderSign (lh.2 q).1 * deriv H (totalGain lh))) :=
              measurable_const.mul
                (((measurable_of_finite orderSign).comp (measurable_fst.comp ((measurable_pi_apply q).comp measurable_snd))).mul
                  ((measurable_deriv H).comp htotalGain_meas))
            refine (Integrable.of_bound hmi.aestronglyMeasurable (|p' q v - pbar q v| * K) (ae_of_all _ fun lh => ?_)).indicator hmv
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            have hs1 : |orderSign (lh.2 q).1| = 1 := by cases (lh.2 q).1 <;> simp [orderSign]
            rw [hs1, one_mul]
            exact mul_le_mul_of_nonneg_left (hbound _) (abs_nonneg _)
          have hind_set_v : ∀ S : Finset (OrderSeq q.val),
              Integrable (fun lh => ∑ v ∈ S,
                Set.indicator {lh | histPrefixOrder q lh = v}
                  (fun lh => (p' q v - pbar q v) * (orderSign (lh.2 q).1 * deriv H (totalGain lh))) lh) P := by
            intro S
            induction S using Finset.induction_on with
            | empty => simp
            | @insert a b ha ihb =>
              have : (fun lh => ∑ w ∈ insert a b,
                  Set.indicator {lh | histPrefixOrder q lh = w}
                    (fun lh => (p' q w - pbar q w) * (orderSign (lh.2 q).1 * deriv H (totalGain lh))) lh) =
                  fun lh =>
                    Set.indicator {lh | histPrefixOrder q lh = a}
                      (fun lh => (p' q a - pbar q a) * (orderSign (lh.2 q).1 * deriv H (totalGain lh))) lh +
                    ∑ w ∈ b,
                      Set.indicator {lh | histPrefixOrder q lh = w}
                        (fun lh => (p' q w - pbar q w) * (orderSign (lh.2 q).1 * deriv H (totalGain lh))) lh := by
                ext lh; exact Finset.sum_insert ha
              rw [this]; exact (hind_v a).add ihb
          rw [hpart_eq]
          have hsum_v : ∀ S : Finset (OrderSeq q.val),
              ∫ lh, ∑ v ∈ S,
                Set.indicator {lh | histPrefixOrder q lh = v}
                  (fun lh => (p' q v - pbar q v) * (orderSign (lh.2 q).1 * deriv H (totalGain lh))) lh ∂P = 0 := by
            intro S
            induction S using Finset.induction_on with
            | empty => simp
            | @insert v rest hv ihv =>
              have hf2 : (fun lh => ∑ w ∈ insert v rest,
                  Set.indicator {lh | histPrefixOrder q lh = w}
                    (fun lh => (p' q w - pbar q w) * (orderSign (lh.2 q).1 * deriv H (totalGain lh))) lh) =
                  fun lh =>
                    Set.indicator {lh | histPrefixOrder q lh = v}
                      (fun lh => (p' q v - pbar q v) * (orderSign (lh.2 q).1 * deriv H (totalGain lh))) lh +
                    ∑ w ∈ rest,
                      Set.indicator {lh | histPrefixOrder q lh = w}
                        (fun lh => (p' q w - pbar q w) * (orderSign (lh.2 q).1 * deriv H (totalGain lh))) lh := by
                ext lh; exact Finset.sum_insert hv
              have hmv : MeasurableSet {lh : ℝ × Hist n | histPrefixOrder q lh = v} :=
                (measurable_histPrefixOrder q) (measurableSet_singleton v)
              rw [hf2, integral_add (hind_v v) (hind_set_v rest), ihv, add_zero, integral_indicator hmv,
                integral_const_mul, hd q v, mul_zero]
          exact hsum_v Finset.univ
      rw [hind Finset.univ, mul_zero]
    -- By convexity of H, `H (X - s) ≥ H X - s * deriv H X`, so integrating yields `∫ H X ≤ ∫ H (X - s)`!
    have hLip : LipschitzWith ⟨K, hK⟩ H :=
      lipschitzWith_of_nnNorm_deriv_le hdiff fun x => (Real.norm_eq_abs _).trans_le (hbound x)
    have hHXs_int : Integrable (fun lh => H (totalGain lh - s lh)) P := by
      have hb : Integrable (fun lh => |H (totalGain lh)| + K * C) P :=
        hHX_int.norm.add (integrable_const (K * C))
      refine hb.mono' (hdiff.continuous.comp_aestronglyMeasurable
        (hX_meas.sub hs_meas.aestronglyMeasurable)) (ae_of_all _ fun lh => ?_)
      have hd' := hLip.dist_le_mul (totalGain lh - s lh) (totalGain lh)
      simp only [Real.dist_eq, sub_sub_cancel_left, abs_neg] at hd'
      change |H (totalGain lh - s lh) - H (totalGain lh)| ≤ K * |s lh| at hd'
      have htri := abs_sub_abs_le_abs_sub (H (totalGain lh - s lh)) (H (totalGain lh))
      have hKC : K * |s lh| ≤ K * C := mul_le_mul_of_nonneg_left (hC lh) hK
      change |H (totalGain lh - s lh)| ≤ |H (totalGain lh)| + K * C
      linarith
    have hsDX_int : Integrable (fun lh => s lh * deriv H (totalGain lh)) P := by
      have hm : AEStronglyMeasurable (fun lh => s lh * deriv H (totalGain lh)) P :=
        hs_meas.aestronglyMeasurable.mul
          ((measurable_deriv H).comp_aemeasurable hX_meas.aemeasurable).aestronglyMeasurable
      refine Integrable.of_bound hm (C * K) (ae_of_all _ fun lh => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hC lh) (hbound _) (abs_nonneg _) hC0
    have hsupp : ∀ x y : ℝ, H x + deriv H x * (y - x) ≤ H y := by
      intro x y
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · have hpos : 0 < y - x := sub_pos.2 hxy
        have hsec : deriv H x ≤ (H y - H x) / (y - x) := by
          have hmono_s : MonotoneOn (fun t => (H t - H x) / (t - x)) (Ioi x) := by
            intro u hu v hv huv
            rcases eq_or_lt_of_le huv with rfl | hlt; · exact le_rfl
            have hau : 0 < u - x := sub_pos.2 hu
            have hav : 0 < v - x := sub_pos.2 hv
            let t := (v - u) / (v - x); let r := (u - x) / (v - x)
            have ht : 0 ≤ t := le_of_lt (div_pos (sub_pos.2 hlt) hav)
            have hr : 0 ≤ r := le_of_lt (div_pos hau hav)
            have htr : t + r = 1 := by dsimp [t, r]; field_simp; ring
            have hcomb : t • x + r • v = u := by simp only [smul_eq_mul, t, r]; field_simp; ring
            have hc' := hA2.strictConvex.convexOn.2 (mem_univ x) (mem_univ v) ht hr htr
            rw [hcomb] at hc'; simp only [smul_eq_mul, t, r] at hc'
            rw [div_le_div_iff₀ hau hav]
            have := mul_le_mul_of_nonneg_left hc' (le_of_lt hav)
            field_simp at this; linarith
          refine le_of_tendsto (x := nhdsWithin (0 : ℝ) (Ioi 0))
            (f := fun t => (H (x + t) - H x) / t) ?_ ?_
          · simpa only [smul_eq_mul, add_sub_cancel_left, div_eq_inv_mul] using
              ((hasDerivAt_iff_tendsto_slope_zero.1 (hdiff x).hasDerivAt).mono_left
                (nhdsWithin_mono 0 (fun t (ht : t ∈ Ioi (0 : ℝ)) => ne_of_gt ht)))
          · refine Filter.eventually_of_mem (Ioo_mem_nhdsGT hpos) fun t ht => ?_
            have hle := hmono_s (by linarith [ht.1] : x < x + t) hxy (by linarith [ht.2] : x + t ≤ y)
            change (H (x + t) - H x) / (x + t - x) ≤ (H y - H x) / (y - x) at hle
            rwa [add_sub_cancel_left] at hle
        linarith [(le_div_iff₀ hpos).1 hsec]
      · simp
      · have hpos : 0 < x - y := sub_pos.2 hyx
        have hsec : (H x - H y) / (x - y) ≤ deriv H x := by
          have hmono_s : MonotoneOn (fun t => (H x - H t) / (x - t)) (Iio x) := by
            intro u hu v hv huv
            rcases eq_or_lt_of_le huv with rfl | hlt; · exact le_rfl
            have hbu : 0 < x - u := sub_pos.2 hu
            have hbv : 0 < x - v := sub_pos.2 hv
            let t := (x - v) / (x - u); let r := (v - u) / (x - u)
            have ht : 0 ≤ t := le_of_lt (div_pos hbv hbu)
            have hr : 0 ≤ r := le_of_lt (div_pos (sub_pos.2 hlt) hbu)
            have htr : t + r = 1 := by dsimp [t, r]; field_simp; ring
            have hcomb : t • u + r • x = v := by simp only [smul_eq_mul, t, r]; field_simp; ring
            have hc' := hA2.strictConvex.convexOn.2 (mem_univ u) (mem_univ x) ht hr htr
            rw [hcomb] at hc'; simp only [smul_eq_mul, t, r] at hc'
            rw [div_le_div_iff₀ hbu hbv]
            have := mul_le_mul_of_nonneg_left hc' (le_of_lt hbu)
            field_simp at this; linarith
          refine ge_of_tendsto (x := nhdsWithin (0 : ℝ) (Iio 0))
            (f := fun t => (H (x + t) - H x) / t) ?_ ?_
          · simpa only [smul_eq_mul, add_sub_cancel_left, div_eq_inv_mul] using
              ((hasDerivAt_iff_tendsto_slope_zero.1 (hdiff x).hasDerivAt).mono_left
                (nhdsWithin_mono 0 (fun t (ht : t ∈ Iio (0 : ℝ)) => ne_of_lt ht)))
          · refine Filter.eventually_of_mem (Ioo_mem_nhdsLT (sub_neg.2 hyx)) fun t ht => ?_
            have hle := hmono_s hyx (by linarith [ht.2] : x + t < x) (by linarith [ht.1] : y ≤ x + t)
            change (H x - H y) / (x - y) ≤ (H x - H (x + t)) / (x - (x + t)) at hle
            have hrew : (H x - H (x + t)) / (x - (x + t)) = (H (x + t) - H x) / t := by
              have : x - (x + t) = -t := by ring
              rw [this]; ring
            rwa [hrew] at hle
        linarith [(div_le_iff₀ hpos).1 hsec]
    have hle_P : ∫ lh, H (totalGain lh) ∂P ≤ ∫ lh, H (totalGain lh - s lh) ∂P := by
      calc ∫ lh, H (totalGain lh) ∂P
          = ∫ lh, (H (totalGain lh) - s lh * deriv H (totalGain lh)) ∂P := by
            rw [integral_sub hHX_int hsDX_int, hsum_zero_int, sub_zero]
        _ ≤ ∫ lh, H (totalGain lh - s lh) ∂P := by
            refine integral_mono (hHX_int.sub hsDX_int) hHXs_int fun lh => ?_
            have := hsupp (totalGain lh) (totalGain lh - s lh)
            linarith
    -- Identify `∫ H (totalGain - s) dP` with `g2 μ H (embedRed1 σstar) (embedPure p')`
    have hmarg_eq : (gameLaw μ (embedRed1 σstar) (embedPure p')).map (fun lh => (lh.1, fun q => (lh.2 q).1)) =
        P.map (fun lh => (lh.1, fun q => (lh.2 q).1)) := by
      change (gameLaw μ (embedRed1 σstar) (embedPure p')).map (fun lh => (lh.1, fun q => (lh.2 q).1)) =
        (gameLaw μ σ τ).map (fun lh => (lh.1, fun q => (lh.2 q).1))
      rw [hlaw]
      exact hmarg_eq_stub μ σstar (embedPure p') (embedPure pbar)
    unfold g2
    have hlhs : ∫ lh, H (totalGain lh) ∂(gameLaw μ (embedRed1 σstar) (embedPure pbar)) =
        ∫ lh, H (totalGain lh) ∂P := by
      change ∫ lh, H (totalGain lh) ∂(gameLaw μ (embedRed1 σstar) (embedPure pbar)) =
        ∫ lh, H (totalGain lh) ∂(gameLaw μ σ τ)
      rw [hlaw]
    rw [hlhs]
    refine le_trans hle_P ?_
    have hrhs_eq : ∫ lh, H (totalGain lh - s lh) ∂P =
        ∫ lh, H (totalGain lh) ∂(gameLaw μ (embedRed1 σstar) (embedPure p')) := by
      have hm_lo : Measurable (fun lh : ℝ × Hist n => (lh.1, fun q : Fin n => (lh.2 q).1)) :=
        measurable_fst.prodMk (measurable_pi_iff.2 fun q => measurable_fst.comp ((measurable_pi_apply q).comp measurable_snd))
      let ψ : ℝ × OrderSeq n → ℝ := fun lω =>
        H ((Real.sqrt n)⁻¹ * ∑ q : Fin n, orderSign (lω.2 q) * (lω.1 - p' q (prefixOrder q lω.2)))
      have hψ_meas : Measurable ψ :=
        hdiff.continuous.measurable.comp (measurable_const.mul (Finset.measurable_sum Finset.univ fun q _ =>
          ((measurable_of_finite orderSign).comp ((measurable_pi_apply q).comp measurable_snd)).mul
            (measurable_fst.sub ((measurable_of_finite (p' q)).comp
              (measurable_pi_iff.2 fun i : Fin q.val =>
                (measurable_pi_apply (⟨i.val, lt_trans i.isLt q.isLt⟩ : Fin n)).comp measurable_snd)))))
      have h1 : ∫ lh, H (totalGain lh - s lh) ∂P = ∫ lω, ψ lω ∂(P.map (fun lh => (lh.1, fun q => (lh.2 q).1))) := by
        rw [integral_map hm_lo.aemeasurable hψ_meas.aestronglyMeasurable]
        refine integral_congr_ae ?_
        filter_upwards [hc] with lh hplh
        dsimp only [ψ, s]; congr 1
        unfold totalGain
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun q _ => ?_
        rw [hplh q]
        have hp_eq : prefixOrder q (fun r => (lh.2 r).1) = histPrefixOrder q lh := rfl
        rw [hp_eq]; dsimp only [pbar]; ring
      have h2 : ∫ lh, H (totalGain lh) ∂(gameLaw μ (embedRed1 σstar) (embedPure p')) =
          ∫ lω, ψ lω ∂((gameLaw μ (embedRed1 σstar) (embedPure p')).map (fun lh => (lh.1, fun q => (lh.2 q).1))) := by
        rw [integral_map hm_lo.aemeasurable hψ_meas.aestronglyMeasurable]
        refine integral_congr_ae ?_
        filter_upwards [histLaw_embedPure_prices_ae μ (embedRed1 σstar) p' n le_rfl] with lh hplh
        dsimp only [ψ]; congr 1
        unfold totalGain
        congr 1; refine Finset.sum_congr rfl fun q _ => ?_
        rw [hplh q]; rfl
      rw [h1, h2, hmarg_eq]
    exact le_of_eq hrhs_eq


/-- **Join check (`finiteNEquivalence_of_glue`):**
Proves `FiniteNEquivalence` directly from (a)–(e) with ZERO `sorry`. -/
theorem finiteNEquivalence_of_glue : FiniteNEquivalence := by
  intro n hn μ H hA1 hA2 σ τ hNE
  haveI : IsProbabilityMeasure μ := hA1.isProb
  have ha := step123_totalGain_eq_pureM_ae hn μ H hA1 hA2 σ τ hNE
  have _hb := step5_order_pos_prob hn μ H hA1 hA2 σ τ hNE
  have hc := step6_prices_eq_avgPure_ae hn μ H hA1 hA2 σ τ hNE ha
  have hd := step7_cond_foc hn μ H hA1 hA2 σ τ hNE ha hc
  obtain ⟨σstar, hlaw⟩ := exists_reduced_strat_matching_law μ σ τ (avgPure τ) hc
  have hred := reduced_eq_of_abcd hn μ H hA1 hA2 σ τ hNE ha hc hd σstar hlaw
  exact ⟨σstar, avgPure τ, hred, hlaw, hc⟩


/-! ## 8. Limit hypotheses (Theorems 35 and 39 of the print) and the limit statement of Q1

Per the ruling of the top lead and `STATEMENT_CHECK.md` (26 December 2026), the printed
question on p. 33 asks about the **limit** for any sequence of equilibria of `G_n(μ)`.
The authors' own **Theorem 35** and **Theorem 39** (pp. 26-32 of `arXiv:1701.03341v1`) are
stated below as openly named hypotheses (`Theorem35Hyp`, `Theorem39Hyp`):
1. They speak of **reduced equilibria only** (`IsReducedEquilibrium`), never of Nash equilibria.
2. They hold for **every** sequence of reduced equilibria, one for each `n ≥ 1`, under A1 and
   corrected A2.
3. The process is `Z^n_t = p_{⌊nt⌋}` for `t ∈ (0, 1]`; since the print counts rounds from `1`
   and this file counts from `0`, the index is `⌊nt⌋ - 1` (convention `0` when `⌊nt⌋ = 0`).
4. Convergence is in **finite-dimensional distributions** (Definition 34): for every finite
   tuple of times in `(0, 1]` and every bounded continuous test function, the expectations
   converge.
5. The limit process `Z` (a CMMV in the sense of Definition 1: `Z_t = f(B_t, t)` with `f`
   increasing in its first variable) is **one** process for each `(μ, H)`, quantified outside
   the sequence, the same for all sequences and shared by both Theorems 35 and 39.
6. Theorem 35 uses the uniform law `λ_n` on `{-1, +1}^n`.
7. Theorem 39 uses the equilibrium law of the orders, with limit law `y · P` for a strictly
   positive probability density `y > 0` `P`-a.s.

The hypotheses cannot be proved for the `n = 1` example; they are the authors' limit theorems.
-/

open Filter Topology BoundedContinuousFunction

/-- Convergence of finite-dimensional distributions (Definition 34): for every finite family of
times in `(0, 1]` and every bounded continuous function `φ : (Fin m → ℝ) →ᵇ ℝ`, expectations
under the finite-dimensional marginals of `law n` converge to those of `limLaw`. -/
def TendstoFDD (law : ℕ → Measure (ℝ → ℝ)) (limLaw : Measure (ℝ → ℝ)) : Prop :=
  ∀ (m : ℕ) (times : Fin m → ℝ),
    (∀ i : Fin m, times i ∈ Ioc (0 : ℝ) 1) →
    ∀ (φ : (Fin m → ℝ) →ᵇ ℝ),
      Tendsto (fun n : ℕ => ∫ x, φ x ∂((law n).map (fun z i => z (times i))))
        atTop (𝓝 (∫ x, φ x ∂(limLaw.map (fun z i => z (times i)))))

/-- Continuous-time step process `Z^n_t = p_{⌊nt⌋}` (0-indexed: `⌊nt⌋ - 1` when `1 ≤ ⌊nt⌋ ≤ n`,
and `0` otherwise). -/
noncomputable def priceAt (n : ℕ) (ps : Fin n → ℝ) (t : ℝ) : ℝ :=
  let k := Nat.floor ((n : ℝ) * t)
  if h : 1 ≤ k ∧ k ≤ n then ps ⟨k - 1, by omega⟩ else 0

/-- Pure price vector generated by `p : PurePrice n` along an order sequence `ω`. -/
def purePricePath {n : ℕ} (p : PurePrice n) (ω : OrderSeq n) : Fin n → ℝ :=
  fun q => p q (fun i => ω ⟨i.val, lt_trans i.isLt q.isLt⟩)

/-- Uniform probability measure `λ_n` on `OrderSeq n = {-1, +1}^n`. -/
noncomputable def uniformOrderLaw (n : ℕ) : Measure (OrderSeq n) :=
  ((2 : ENNReal) ^ n)⁻¹ • Measure.count

/-- Law of the price path `t ↦ p_{⌊nt⌋}(ω)` under `λ_n` (Theorem 35). -/
noncomputable def reducedUniformPriceLaw (n : ℕ) (p : PurePrice n) : Measure (ℝ → ℝ) :=
  (uniformOrderLaw n).map (fun ω => priceAt n (purePricePath p ω))

/-- Historical law of the price path `t ↦ p_{⌊nt⌋}` under `gameLaw μ σ τ` (Theorem 39). -/
noncomputable def historicalPriceLaw {n : ℕ} (μ : Measure ℝ) (σ : Strat1 n) (τ : Strat2 n) :
    Measure (ℝ → ℝ) :=
  (gameLaw μ σ τ).map (fun lh => priceAt n (fun q => (lh.2 q).2))

/-- Marginal law of the order sequence `ω ∈ {-1, +1}^n` under `gameLaw μ σ τ`. -/
noncomputable def orderLaw {n : ℕ} (μ : Measure ℝ) (σ : Strat1 n) (τ : Strat2 n) :
    Measure (OrderSeq n) :=
  (gameLaw μ σ τ).map (fun lh => fun q => (lh.2 q).1)

/-- Equivalent martingale measure `Q_n` on `(L, H_n)` defined by the density
`dλ_n / d(orderLaw μ σ τ)` with respect to `gameLaw μ σ τ` (well-defined whenever every
order sequence has strictly positive probability under `orderLaw μ σ τ`; that the prices
are a martingale under this measure is Theorems 15 and 16 of the print applied to `p*`). -/
noncomputable def equivMartingaleLaw {n : ℕ} (μ : Measure ℝ) (σ : Strat1 n) (τ : Strat2 n) :
    Measure (ℝ × Hist n) :=
  (gameLaw μ σ τ).withDensity fun lh =>
    let ω : OrderSeq n := fun q => (lh.2 q).1
    ((2 : ENNReal) ^ n)⁻¹ / (orderLaw μ σ τ {ω})

/-- Price-path law under the equivalent martingale measure `equivMartingaleLaw`. -/
noncomputable def emmPriceLaw {n : ℕ} (μ : Measure ℝ) (σ : Strat1 n) (τ : Strat2 n) :
    Measure (ℝ → ℝ) :=
  (equivMartingaleLaw μ σ τ).map (fun lh => priceAt n (fun q => (lh.2 q).2))

/-- Natural filtration generated by `{B u : u ≤ s}` for a Brownian motion `B : NNReal → Ω → ℝ`. -/
def brownianFiltration {Ω : Type*} [MeasurableSpace Ω] (B : NNReal → Ω → ℝ) (s : ℝ) :
    MeasurableSpace Ω :=
  ⨆ (u : NNReal) (_ : (u : ℝ) ≤ s), MeasurableSpace.comap (B u) inferInstance

/-- A continuous-time process `Z : ℝ → Ω → ℝ` on `(Ω, P)` is a CMMV (Definition 1, p. 5):
there is a real standard Brownian motion `B : NNReal → Ω → ℝ` (`IsBrownianReal B P`)
and a function `f : ℝ → ℝ → ℝ` with `x ↦ f t x` monotone increasing for every `t ∈ [0, 1]`,
such that each `Z t` is measurable and integrable, `Z t ω = f t (B ⟨t, _⟩ ω)` `P`-a.s.
for every `t ∈ [0, 1]`, and `Z` is a martingale with respect to the natural filtration
generated by `{B u : u ≤ s}`. -/
structure IsCMMV {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℝ → Ω → ℝ) : Prop where
  isProb : IsProbabilityMeasure P
  meas_Z : ∀ t : ℝ, Measurable (Z t)
  int_Z : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (Z t) P
  exists_repr : ∃ (B : NNReal → Ω → ℝ) (f : ℝ → ℝ → ℝ),
    IsBrownianReal B P ∧
    (∀ t ∈ Icc (0 : ℝ) 1, Monotone (f t)) ∧
    (∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1), ∀ᵐ ω ∂P, Z t ω = f t (B ⟨t, ht.1⟩ ω)) ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      ∀ (A : Set Ω), MeasurableSet[brownianFiltration B s] A →
        ∫ ω in A, Z t ω ∂P = ∫ ω in A, Z s ω ∂P)

/-- **Theorem 35** of De Meyer and Fournier (2017) (p. 27), for a fixed `(μ, H, P, Z)`:
for every sequence of reduced equilibria `(σ*_n, p*_n)`, the uniform-order price paths
converge in finite-dimensional distributions to the law of `Z` under `P`.
(Mentions `IsReducedEquilibrium` only, never `IsNashEquilibrium`.) -/
def Theorem35For {Ω : Type*} [MeasurableSpace Ω] (μ : Measure ℝ) (H : ℝ → ℝ)
    (P : Measure Ω) (Z : ℝ → Ω → ℝ) : Prop :=
  ∀ (σstar : ∀ n, ReducedStrat1 n) (pstar : ∀ n, PurePrice n),
    (∀ n, 0 < n → IsReducedEquilibrium μ H (σstar n) (pstar n)) →
    TendstoFDD (fun n => reducedUniformPriceLaw n (pstar n))
      (P.map (fun ω t => Z t ω))

/-- **Theorem 39** of De Meyer and Fournier (2017) (p. 32), for a fixed `(μ, H, P, Z, y)`:
for every sequence of reduced equilibria `(σ*_n, p*_n)`, the equilibrium-law price paths
converge in finite-dimensional distributions to the law of the **same** `Z` under `y · P`.
(Mentions `IsReducedEquilibrium` only, never `IsNashEquilibrium`.) -/
def Theorem39For {Ω : Type*} [MeasurableSpace Ω] (μ : Measure ℝ) (H : ℝ → ℝ)
    (P : Measure Ω) (Z : ℝ → Ω → ℝ) (y : Ω → ℝ) : Prop :=
  ∀ (σstar : ∀ n, ReducedStrat1 n) (pstar : ∀ n, PurePrice n),
    (∀ n, 0 < n → IsReducedEquilibrium μ H (σstar n) (pstar n)) →
    TendstoFDD (fun n => historicalPriceLaw μ (embedRed1 (σstar n)) (embedPure (pstar n)))
      ((P.withDensity fun ω => ENNReal.ofReal (y ω)).map (fun ω t => Z t ω))

/-- A limit `(P, Z, y)` for `(μ, H)` as given by Theorems 35 and 39 of De Meyer and Fournier
(2017) (for reduced equilibria only): `Z` is a CMMV under `P`, `y > 0` (`P`-a.s.) is a
probability density, and both `Theorem35For` and `Theorem39For` hold for `(P, Z, y)`. -/
structure LimitOf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure ℝ) (H : ℝ → ℝ)
    (P : Measure Ω) (Z : ℝ → Ω → ℝ) (y : Ω → ℝ) : Prop where
  isCMMV : IsCMMV P Z
  meas_y : Measurable y
  pos_y : ∀ᵐ ω ∂P, 0 < y ω
  int_y : ∫ ω, y ω ∂P = 1
  thm35 : Theorem35For μ H P Z
  thm39 : Theorem39For μ H P Z y

/-- Existence hypothesis combining **Theorems 35 and 39** of De Meyer and Fournier (2017):
for every `(μ, H)` satisfying A1 and corrected A2, there exists a limit `(Ω, P, Z, y)`
satisfying `LimitOf μ H P Z y`. (Mentions reduced equilibria only.) -/
def Theorems35And39Hyp : Prop :=
  ∀ (μ : Measure ℝ) (H : ℝ → ℝ),
    AssumptionA1 μ →
    AssumptionA2 H →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : ℝ → Ω → ℝ) (y : Ω → ℝ),
      LimitOf μ H P Z y

/-- Full limit statement of **De Meyer and Fournier (2017), Q1** (Section 10, p. 33),
with Theorems 35 and 39 as openly named hypotheses:
for every `(μ, H)` satisfying A1 and corrected A2, and **every** limit `(P, Z, y)` of the
reduced equilibria (`LimitOf μ H P Z y`), every sequence of admissible Nash equilibria
`(σ_n, τ_n)` of `G_n(μ)` satisfies:
1. Every order sequence has strictly positive probability under `orderLaw μ (σ_n) (τ_n)`
   (so `equivMartingaleLaw μ (σ_n) (τ_n)` is a genuine equivalent probability measure).
2. Under the historical law, the price paths converge in finite-dimensional distributions to
   the law of the **same** `Z` under `y · P`.
3. Under the equivalent martingale measure `equivMartingaleLaw`, the price paths converge in
   finite-dimensional distributions to the law of the **same** `Z` under `P`. -/
def Q1LimitTheorem : Prop :=
  Theorems35And39Hyp →
  ∀ (μ : Measure ℝ) (H : ℝ → ℝ),
    AssumptionA1 μ →
    AssumptionA2 H →
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : ℝ → Ω → ℝ) (y : Ω → ℝ),
      LimitOf μ H P Z y) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (Z : ℝ → Ω → ℝ) (y : Ω → ℝ),
      LimitOf μ H P Z y →
      ∀ (σ : ∀ n, Strat1 n) (τ : ∀ n, Strat2 n),
        (∀ n, 0 < n → IsNashEquilibrium μ H (σ n) (τ n)) →
        (∀ n, 0 < n → ∀ ω : OrderSeq n, 0 < orderLaw μ (σ n) (τ n) {ω}) ∧
        TendstoFDD (fun n => historicalPriceLaw μ (σ n) (τ n))
          ((P.withDensity fun ω => ENNReal.ofReal (y ω)).map (fun ω t => Z t ω)) ∧
        TendstoFDD (fun n => emmPriceLaw μ (σ n) (τ n))
          (P.map (fun ω t => Z t ω))


/-! ## 9. Proof of `Q1LimitTheorem` from `FiniteNEquivalence` and Step 5 (`q1LimitTheorem_of_finiteNEq`)

Given:
- `hFin : FiniteNEquivalence` (our finite-`n` equivalence theorem), and
- `hPos`: Step 5 (every order sequence has strictly positive probability under every Nash equilibrium),

this section proves `Q1LimitTheorem` completely with **zero `sorry`s**.
-/

/-- Helper: under `equivMartingaleLaw μ σ τ`, if every order sequence `ω` has strictly positive
probability and prices agree a.s. with `purePricePath p ω`, then `emmPriceLaw μ σ τ` equals
`reducedUniformPriceLaw n p`. -/
lemma emmPriceLaw_eq_reducedUniform {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σ : Strat1 n) (τ : Strat2 n) (p : PurePrice n)
    (hpos : ∀ ω : OrderSeq n, 0 < orderLaw μ σ τ {ω})
    (hprices : ∀ᵐ lh ∂(gameLaw μ σ τ), ∀ q : Fin n,
      (lh.2 q).2 = p q (fun i => (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1)) :
    emmPriceLaw μ σ τ = reducedUniformPriceLaw n p := by
  haveI : IsProbabilityMeasure (gameLaw μ σ τ) := histLaw_isProb μ σ τ n le_rfl
  let ord : ℝ × Hist n → OrderSeq n := fun lh q => (lh.2 q).1
  have hord_meas : Measurable ord :=
    measurable_pi_iff.2 fun q => measurable_fst.comp ((measurable_pi_apply q).comp measurable_snd)
  let dens : ℝ × Hist n → ENNReal := fun lh =>
    ((2 : ENNReal) ^ n)⁻¹ / (orderLaw μ σ τ {ord lh})
  have hdens_meas : Measurable dens := by
    have : Measurable (fun ω : OrderSeq n => ((2 : ENNReal) ^ n)⁻¹ / orderLaw μ σ τ {ω}) :=
      measurable_of_finite _
    exact this.comp hord_meas
  -- Step 1: `equivMartingaleLaw` is absolutely continuous w.r.t. `gameLaw`, so `hprices` holds a.s.
  have hprices_emm : ∀ᵐ lh ∂(equivMartingaleLaw μ σ τ),
      priceAt n (fun q => (lh.2 q).2) = priceAt n (purePricePath p (ord lh)) := by
    have hae : ∀ᵐ lh ∂(gameLaw μ σ τ),
        priceAt n (fun q => (lh.2 q).2) = priceAt n (purePricePath p (ord lh)) := by
      filter_upwards [hprices] with lh hlh
      congr 1; funext q; exact hlh q
    exact withDensity_absolutelyContinuous _ _ hae
  -- Step 2: The order marginal of `equivMartingaleLaw` equals `uniformOrderLaw n`.
  have hord_marg : (equivMartingaleLaw μ σ τ).map ord = uniformOrderLaw n := by
    classical
    ext A hA
    haveI : IsFiniteMeasure (orderLaw μ σ τ) := by
      unfold orderLaw; infer_instance
    rw [Measure.map_apply hord_meas hA]
    unfold equivMartingaleLaw uniformOrderLaw
    rw [withDensity_apply _ (hord_meas hA)]
    have hset : ord ⁻¹' A = ⋃ ω ∈ A, ord ⁻¹' {ω} := by
      ext lh; simp [Set.mem_preimage]
    have hdisj : Pairwise fun ω₁ ω₂ : OrderSeq n => Disjoint (ord ⁻¹' {ω₁}) (ord ⁻¹' {ω₂}) := by
      intro ω₁ ω₂ hne
      rw [Set.disjoint_left]; intro lh h1 h2
      exact hne (Eq.trans (Set.mem_singleton_iff.1 h1).symm (Set.mem_singleton_iff.1 h2))
    rw [Measure.smul_apply, smul_eq_mul, Measure.count_apply hA]
    have hpart : ∫⁻ lh in ord ⁻¹' A, dens lh ∂(gameLaw μ σ τ) =
        ∑ ω ∈ A.toFinset, ∫⁻ lh in ord ⁻¹' {ω}, dens lh ∂(gameLaw μ σ τ) := by
      have hAeq : ord ⁻¹' A = ⋃ ω ∈ A.toFinset, ord ⁻¹' {ω} := by
        ext lh; simp [Set.mem_preimage, Set.mem_toFinset]
      rw [hAeq]
      exact lintegral_biUnion_finset
        (fun ω₁ _ ω₂ _ hne => hdisj hne)
        (fun ω _ => hord_meas (measurableSet_singleton ω)) _
    rw [hpart]
    have hterm : ∀ ω : OrderSeq n,
        ∫⁻ lh in ord ⁻¹' {ω}, dens lh ∂(gameLaw μ σ τ) = ((2 : ENNReal) ^ n)⁻¹ := by
      intro ω
      have hconst : ∀ lh ∈ ord ⁻¹' {ω}, dens lh = ((2 : ENNReal) ^ n)⁻¹ / orderLaw μ σ τ {ω} := by
        intro lh hlh
        have : ord lh = ω := Set.mem_singleton_iff.1 hlh
        simp [dens, this]
      rw [setLIntegral_congr_fun (hord_meas (measurableSet_singleton ω)) hconst,
        setLIntegral_const]
      have hmeas_eq : (gameLaw μ σ τ) (ord ⁻¹' {ω}) = orderLaw μ σ τ {ω} := by
        unfold orderLaw
        exact (Measure.map_apply hord_meas (measurableSet_singleton ω)).symm
      rw [hmeas_eq]
      have hne0 : orderLaw μ σ τ {ω} ≠ 0 := ne_of_gt (hpos ω)
      have hne_top : orderLaw μ σ τ {ω} ≠ ⊤ := measure_ne_top _ _
      exact ENNReal.div_mul_cancel hne0 hne_top
    simp_rw [hterm, Finset.sum_const, nsmul_eq_mul]
    rw [mul_comm, Set.encard_eq_coe_toFinset_card]
    rfl
  -- Step 3: Conclude equality of price-path laws.
  unfold emmPriceLaw reducedUniformPriceLaw
  rw [Measure.map_congr hprices_emm]
  have hf_meas : Measurable (fun ω : OrderSeq n => priceAt n (purePricePath p ω)) :=
    measurable_of_finite _
  calc (equivMartingaleLaw μ σ τ).map (fun lh => priceAt n (purePricePath p (ord lh)))
      = ((equivMartingaleLaw μ σ τ).map ord).map (fun ω => priceAt n (purePricePath p ω)) :=
        (Measure.map_map hf_meas hord_meas).symm
    _ = (uniformOrderLaw n).map (fun ω => priceAt n (purePricePath p ω)) := by
        rw [hord_marg]

/-- **`q1LimitTheorem_of_finiteNEq`:** Zero `sorry`! Proves the full `Q1LimitTheorem`
(including `LimitOf` existence, positive order probabilities, historical FDD convergence
to `y · P`, and EMM FDD convergence to `P`) from `FiniteNEquivalence` and Step 5. -/
theorem q1LimitTheorem_of_finiteNEq
    (hFin : FiniteNEquivalence)
    (hPos : ∀ (n : ℕ) (_ : 0 < n) (μ : Measure ℝ) (H : ℝ → ℝ),
      AssumptionA1 μ → AssumptionA2 H →
      ∀ (σ : Strat1 n) (τ : Strat2 n), IsNashEquilibrium μ H σ τ →
      ∀ ω : OrderSeq n, 0 < orderLaw μ σ τ {ω}) :
    Q1LimitTheorem := by
  intro h3539 μ H hA1 hA2
  refine ⟨h3539 μ H hA1 hA2, ?_⟩
  intro Ω _ P Z y hLim σ τ hNE
  haveI : IsProbabilityMeasure μ := hA1.isProb
  have hpos_all : ∀ n, 0 < n → ∀ ω : OrderSeq n, 0 < orderLaw μ (σ n) (τ n) {ω} :=
    fun n hn => hPos n hn μ H hA1 hA2 (σ n) (τ n) (hNE n hn)
  -- For each `n > 0`, pick a matching reduced equilibrium `(σstar n, pstar n)`.
  let σstar : ∀ n, ReducedStrat1 n := fun n =>
    if hn : 0 < n then
      (hFin n hn μ H hA1 hA2 (σ n) (τ n) (hNE n hn)).choose
    else
      { kernel := fun _ => Kernel.deterministic (fun _ => false) measurable_const
        isMarkov := fun _ => inferInstance }
  let pstar : ∀ n, PurePrice n := fun n =>
    if hn : 0 < n then
      (hFin n hn μ H hA1 hA2 (σ n) (τ n) (hNE n hn)).choose_spec.choose
    else
      fun _ _ => 0
  have hspec : ∀ n (hn : 0 < n),
      IsReducedEquilibrium μ H (σstar n) (pstar n) ∧
      gameLaw μ (σ n) (τ n) = gameLaw μ (embedRed1 (σstar n)) (embedPure (pstar n)) ∧
      (∀ᵐ lh ∂(gameLaw μ (σ n) (τ n)), ∀ q : Fin n,
        (lh.2 q).2 = pstar n q (fun i => (lh.2 ⟨i.val, lt_trans i.isLt q.isLt⟩).1)) := by
    intro n hn
    have h := (hFin n hn μ H hA1 hA2 (σ n) (τ n) (hNE n hn)).choose_spec.choose_spec
    have hσ : σstar n = (hFin n hn μ H hA1 hA2 (σ n) (τ n) (hNE n hn)).choose := dif_pos hn
    have hp : pstar n = (hFin n hn μ H hA1 hA2 (σ n) (τ n) (hNE n hn)).choose_spec.choose := dif_pos hn
    rw [hσ, hp]
    exact h
  have hred : ∀ n, 0 < n → IsReducedEquilibrium μ H (σstar n) (pstar n) :=
    fun n hn => (hspec n hn).1
  refine ⟨hpos_all, ?_, ?_⟩
  · -- Historical law equals reduced equilibrium historical law for every `n ≥ 1`.
    have h39 := hLim.thm39 σstar pstar hred
    intro m times htimes φ
    refine (h39 m times htimes φ).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have heq : historicalPriceLaw μ (σ n) (τ n) =
        historicalPriceLaw μ (embedRed1 (σstar n)) (embedPure (pstar n)) := by
      unfold historicalPriceLaw
      rw [(hspec n hn).2.1]
    rw [heq]
  · -- EMM law equals reduced uniform price law for every `n ≥ 1`.
    have h35 := hLim.thm35 σstar pstar hred
    intro m times htimes φ
    refine (h35 m times htimes φ).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have heq : emmPriceLaw μ (σ n) (τ n) = reducedUniformPriceLaw n (pstar n) :=
      emmPriceLaw_eq_reducedUniform μ (σ n) (τ n) (pstar n) (hpos_all n hn) (hspec n hn).2.2
    rw [heq]


/-! ## 8. Non-vacuity: explicit `n = 1` Nash equilibrium under A1 and (corrected) A2 -/

/-- Uniform distribution on `[0, 1]`. -/
noncomputable def unif01 : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

/-- Smooth risk-aversion function `H₀(x) = 2x + √(1 + x²)` with `1 < H₀'(x) < 3` on `ℝ`. -/
noncomputable def H0 (x : ℝ) : ℝ := 2 * x + Real.sqrt (1 + x ^ 2)

lemma assumptionA1_unif01 : AssumptionA1 unif01 := by
  refine ⟨⟨?_⟩, ⟨fun _ => 1, contDiff_const, fun _ _ => zero_lt_one, ?_⟩⟩
  · simp [unif01]
  · simp [unif01]

lemma hasDerivAt_H0 (x : ℝ) : HasDerivAt H0 (2 + x / Real.sqrt (1 + x ^ 2)) x := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add (1 : ℝ)
  have h3 : HasDerivAt (fun t : ℝ => Real.sqrt (1 + t ^ 2))
      (2 * x / (2 * Real.sqrt (1 + x ^ 2))) x :=
    h2.sqrt (ne_of_gt hpos)
  have hsimp : 2 * x / (2 * Real.sqrt (1 + x ^ 2)) = x / Real.sqrt (1 + x ^ 2) := by
    field_simp
  rw [hsimp] at h3
  exact h1.add h3

lemma deriv_H0_bounds (x : ℝ) : 1 < deriv H0 x ∧ deriv H0 x < 3 := by
  rw [(hasDerivAt_H0 x).deriv]
  have hsq : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
  have habs : |x| < Real.sqrt (1 + x ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)
  have hlt := abs_lt.1 habs
  have h1 : -1 < x / Real.sqrt (1 + x ^ 2) := (lt_div_iff₀ hsq).2 (by linarith)
  have h2 : x / Real.sqrt (1 + x ^ 2) < 1 := (div_lt_iff₀ hsq).2 (by linarith)
  exact ⟨by linarith, by linarith⟩

lemma strictMono_deriv_H0 : StrictMono (deriv H0) := by
  have heq : deriv H0 = fun x => 2 + x / Real.sqrt (1 + x ^ 2) :=
    funext fun x => (hasDerivAt_H0 x).deriv
  rw [heq]
  have hdiff : ∀ x : ℝ, HasDerivAt (fun t : ℝ => 2 + t / Real.sqrt (1 + t ^ 2))
      (1 / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2))) x := by
    intro x
    have hpos : 0 < 1 + x ^ 2 := by positivity
    have hsq : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.2 hpos
    have h2 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add (1 : ℝ)
    have hden : HasDerivAt (fun t : ℝ => Real.sqrt (1 + t ^ 2))
        (x / Real.sqrt (1 + x ^ 2)) x := by
      have h3 := h2.sqrt (ne_of_gt hpos)
      have hs : 2 * x / (2 * Real.sqrt (1 + x ^ 2)) = x / Real.sqrt (1 + x ^ 2) := by
        field_simp
      rwa [hs] at h3
    have hc := (hasDerivAt_id x |>.div hden (ne_of_gt hsq)).const_add (2 : ℝ)
    have hval : (1 * Real.sqrt (1 + x ^ 2) - x * (x / Real.sqrt (1 + x ^ 2))) /
        Real.sqrt (1 + x ^ 2) ^ 2 = 1 / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2)) := by
      have hsq2 : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (le_of_lt hpos)
      have hne : Real.sqrt (1 + x ^ 2) ≠ 0 := ne_of_gt hsq
      have hne2 : 1 + x ^ 2 ≠ 0 := ne_of_gt hpos
      field_simp [hne, hne2]
      nlinarith [hsq2]
    exact hval ▸ hc
  exact strictMono_of_deriv_pos fun x => by
    rw [(hdiff x).deriv]
    positivity

lemma assumptionA2_H0 : AssumptionA2 H0 := by
  refine ⟨?_, ?_, ?_, ⟨1, 3, one_pos, deriv_H0_bounds⟩⟩
  · exact strictMono_of_deriv_pos fun x => lt_trans one_pos (deriv_H0_bounds x).1
  · -- Direct MVT proof of StrictConvexOn from strictMono_deriv_H0
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
    have hlt_or : x < y ∨ y < x := lt_or_gt_of_ne hxy
    have hdiff : Differentiable ℝ H0 := fun t => (hasDerivAt_H0 t).differentiableAt
    have hmain : ∀ u v t s : ℝ, u < v → 0 < t → 0 < s → t + s = 1 →
        H0 (t * u + s * v) < t * H0 u + s * H0 v := by
      intro u v t s huv ht hs hts
      set z := t * u + s * v
      have hzu : z - u = s * (v - u) := by dsimp [z]; rw [show t = 1 - s by linarith]; ring
      have hvz : v - z = t * (v - u) := by dsimp [z]; rw [show s = 1 - t by linarith]; ring
      have hzu_pos : 0 < z - u := by rw [hzu]; exact mul_pos hs (sub_pos.2 huv)
      have hvz_pos : 0 < v - z := by rw [hvz]; exact mul_pos ht (sub_pos.2 huv)
      have huz : u < z := sub_pos.1 hzu_pos
      have hzv : z < v := sub_pos.1 hvz_pos
      obtain ⟨c₁, hc₁, hslope₁⟩ := exists_deriv_eq_slope H0 huz
        hdiff.continuous.continuousOn hdiff.differentiableOn
      obtain ⟨c₂, hc₂, hslope₂⟩ := exists_deriv_eq_slope H0 hzv
        hdiff.continuous.continuousOn hdiff.differentiableOn
      have hder : deriv H0 c₁ < deriv H0 c₂ :=
        strictMono_deriv_H0 (lt_trans hc₁.2 hc₂.1)
      have hsl : (H0 z - H0 u) / (z - u) < (H0 v - H0 z) / (v - z) := by
        linarith [hslope₁, hslope₂]
      have h1 : (H0 z - H0 u) * (v - z) < (H0 v - H0 z) * (z - u) :=
        (div_lt_div_iff₀ hzu_pos hvz_pos).1 hsl
      rw [hzu, hvz] at h1
      have hvup : 0 < v - u := sub_pos.2 huv
      have h2 : t * (H0 z - H0 u) < s * (H0 v - H0 z) := by nlinarith
      have h3 : (t + s) * H0 z < t * H0 u + s * H0 v := by linarith
      rwa [hts, one_mul] at h3
    rcases hlt_or with h | h
    · simpa [smul_eq_mul] using hmain x y a b h ha hb hab
    · have hm := hmain y x b a h hb ha (by linarith)
      simp only [smul_eq_mul]
      rw [show a * x + b * y = b * y + a * x by ring,
          show a * H0 x + b * H0 y = b * H0 y + a * H0 x by ring]
      exact hm
  · refine contDiff_const.mul contDiff_id |>.add ?_
    exact (contDiff_const.add (contDiff_id.pow 2)).sqrt fun x => by positivity

/-- Helper: `decide (1/2 < ·) : ℝ → Bool` is measurable. -/
lemma measurable_decide_half_lt : Measurable (fun l : ℝ => decide ((1 : ℝ) / 2 < l)) := by
  intro s _
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · have : (fun l : ℝ => decide ((1 : ℝ) / 2 < l)) ⁻¹' s = univ := by
      ext l; change decide ((1 : ℝ) / 2 < l) ∈ s ↔ True
      cases decide ((1 : ℝ) / 2 < l) <;> simp [ht, hf]
    rw [this]; exact MeasurableSet.univ
  · have : (fun l : ℝ => decide ((1 : ℝ) / 2 < l)) ⁻¹' s = Ioi ((1 : ℝ) / 2) := by
      ext l; change decide ((1 : ℝ) / 2 < l) ∈ s ↔ (1 : ℝ) / 2 < l
      by_cases hl : (2 : ℝ)⁻¹ < l
      · simp [one_div, hl, ht]
      · simp [one_div, hl, hf]
    rw [this]; exact measurableSet_Ioi
  · have : (fun l : ℝ => decide ((1 : ℝ) / 2 < l)) ⁻¹' s = Iic ((1 : ℝ) / 2) := by
      ext l; change decide ((1 : ℝ) / 2 < l) ∈ s ↔ l ≤ (1 : ℝ) / 2
      by_cases hl : (2 : ℝ)⁻¹ < l
      · simp [one_div, hl, ht, not_le.2 hl]
      · simp [one_div, hl, hf, not_lt.1 hl]
    rw [this]; exact measurableSet_Iic
  · have : (fun l : ℝ => decide ((1 : ℝ) / 2 < l)) ⁻¹' s = ∅ := by
      ext l; change decide ((1 : ℝ) / 2 < l) ∈ s ↔ False
      cases decide ((1 : ℝ) / 2 < l) <;> simp [ht, hf]
    rw [this]; exact MeasurableSet.empty

/-- Pure price `p₀ = 1/2` in the 1-round game. -/
noncomputable def p0 : PurePrice 1 := fun _ _ => (1 : ℝ) / 2

/-- Player 1's equilibrium reduced strategy for `n = 1`: buy (`true`) iff `L > 1/2`. -/
noncomputable def sigma0 : ReducedStrat1 1 where
  kernel _ := Kernel.deterministic (fun hl => decide ((1 : ℝ) / 2 < hl.2))
    (measurable_decide_half_lt.comp measurable_snd)
  isMarkov _ := inferInstance

/-- Helper: `fixedPriceLaw` for `n = 1` is the pushforward of `τ.kernel 0 Fin.elim0`. -/
lemma fixedPriceLaw_n1 (τ : Strat2 1) (ω : OrderSeq 1) :
    fixedPriceLaw τ ω = (τ.kernel 0 Fin.elim0).map (fun p : ℝ => fun _ : Fin 1 => p) := by
  have := τ.isMarkov ⟨0, Nat.lt_succ_self 0⟩
  have hmk : Measurable (fun p : ℝ => fun _ : Fin 1 => p) :=
    measurable_pi_iff.2 fun _ => measurable_id
  ext s hs
  change ((fixedStepKernel τ ω ⟨0, Nat.lt_succ_self 0⟩) ∘ₘ Measure.dirac Fin.elim0) s = _
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_dirac]
  change (fixedStepKernel τ ω ⟨0, Nat.lt_succ_self 0⟩ Fin.elim0) s = _
  dsimp only [fixedStepKernel]
  rw [Kernel.map_apply _ (measurable_snocPrice 0),
    Measure.map_apply (measurable_snocPrice 0) hs,
    Kernel.prod_apply, Kernel.id_apply,
    Measure.prod_apply ((measurable_snocPrice 0) hs), lintegral_dirac,
    Kernel.comap_apply, Measure.map_apply hmk hs]
  have h0eq : (fun i : Fin 0 => (ω ⟨i.val, lt_trans i.isLt (Nat.lt_succ_self 0)⟩,
      (Fin.elim0 : Fin 0 → ℝ) i)) = Fin.elim0 := by funext i; exact i.elim0
  rw [h0eq]
  change (τ.kernel 0 Fin.elim0) _ = (τ.kernel 0 Fin.elim0) _
  congr 1

/-- Helper: `FixedOrderInt (embedPure p0)`. -/
lemma fixedOrderInt_p0 : FixedOrderInt (embedPure p0) := by
  intro ω q
  have hq : q = 0 := Fin.eq_zero q; subst hq
  rw [fixedPriceLaw_n1]
  have hmk : Measurable (fun p : ℝ => fun _ : Fin 1 => p) :=
    measurable_pi_iff.2 fun _ => measurable_id
  have hk : (embedPure p0).kernel 0 Fin.elim0 = Measure.dirac ((1 : ℝ) / 2) := by
    simp [embedPure, p0, Kernel.deterministic_apply]
  rw [hk]
  exact (integrable_map_measure (measurable_pi_apply 0).aestronglyMeasurable hmk.aemeasurable).2
    (integrable_dirac (by norm_num))

/-- Helper: marginal of `gameLaw` on `L` equals `μ`. -/
lemma gameLaw_map_fst {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σ : Strat1 n) (τ : Strat2 n) :
    (gameLaw μ σ τ).map Prod.fst = μ := by
  have hmarg : ∀ (k : ℕ) (hk : k ≤ n), (histLaw μ σ τ k hk).map Prod.fst = μ := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp only [histLaw]
      have h0 : Measurable (fun l : ℝ => (l, (Fin.elim0 : Hist 0))) :=
        measurable_id.prodMk measurable_const
      rw [Measure.map_map measurable_fst h0]
      simp [Function.comp_def]
    | succ k ih =>
      intro hk
      let q : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
      have := histLaw_isProb μ σ τ k (Nat.le_of_succ_le hk)
      have := σ.isMarkov q
      have := τ.isMarkov q
      simp only [histLaw]
      rw [Measure.map_bind (Kernel.aemeasurable _) measurable_fst.aemeasurable]
      have hstep : ∀ lh : ℝ × Hist k, (stepKernel σ τ q lh).map Prod.fst = Measure.dirac lh.1 := by
        intro lh
        unfold stepKernel
        have hmeas_g : Measurable (fun x : (ℝ × Hist k) × (Order × ℝ) =>
            (x.1.1, snocHist x.1.2 x.2)) :=
          (measurable_fst.comp measurable_fst).prodMk
            ((measurable_snocHist k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        rw [Kernel.map_apply _ hmeas_g, Measure.map_map measurable_fst hmeas_g,
          Kernel.prod_apply, Kernel.id_apply]
        have hcomp : Prod.fst ∘ (fun x : (ℝ × Hist k) × (Order × ℝ) =>
            (x.1.1, snocHist x.1.2 x.2)) = fun x => x.1.1 := rfl
        rw [hcomp]
        have hfst_m : Measurable (fun x : (ℝ × Hist k) × (Order × ℝ) => x.1.1) :=
          measurable_fst.comp measurable_fst
        ext s hs
        rw [Measure.map_apply hfst_m hs, Measure.prod_apply (hfst_m hs),
          lintegral_dirac, Measure.dirac_apply' _ hs]
        by_cases hmem : lh.1 ∈ s <;> simp [hmem, Set.preimage, measure_univ]
      calc (histLaw μ σ τ k (Nat.le_of_succ_le hk)).bind
              (fun lh => (stepKernel σ τ q lh).map Prod.fst)
          = (histLaw μ σ τ k (Nat.le_of_succ_le hk)).map Prod.fst := by
            ext s hs
            rw [Measure.bind_apply hs (by
              simp_rw [hstep]; exact (Measure.measurable_dirac.comp measurable_fst).aemeasurable),
              Measure.map_apply measurable_fst hs]
            simp_rw [hstep, Measure.dirac_apply' _ hs]
            change ∫⁻ a : ℝ × Hist k, (Prod.fst ⁻¹' s).indicator (fun _ => (1 : ENNReal)) a
                ∂(histLaw μ σ τ k (Nat.le_of_succ_le hk)) = _
            rw [lintegral_indicator (measurable_fst hs), lintegral_one, Measure.restrict_apply_univ]
        _ = μ := ih (Nat.le_of_succ_le hk)
  exact hmarg n le_rfl

/-- Non-vacuity theorem: `(unif01, H0, sigma0, p0)` satisfies `AssumptionA1`, `AssumptionA2`,
and `IsNashEquilibrium` for `n = 1`. -/
theorem nonvacuous_n1 :
    AssumptionA1 unif01 ∧ AssumptionA2 H0 ∧
    IsNashEquilibrium unif01 H0 (embedRed1 sigma0) (embedPure p0) := by
  have hA1 := assumptionA1_unif01
  have hA2 := assumptionA2_H0
  haveI : IsProbabilityMeasure unif01 := hA1.isProb
  refine ⟨hA1, hA2, fixedOrderInt_p0, ?_, ?_⟩
  · -- p1_opt: sigma0 maximizes `orderSign u * (L - 1/2)` pointwise by `|L - 1/2|`
    intro σ'
    have hp_ae : ∀ (σ : Strat1 1),
        ∀ᵐ lh ∂(gameLaw unif01 σ (embedPure p0)), (lh.2 0).2 = (1 : ℝ) / 2 := by
      intro σ
      have := σ.isMarkov ⟨0, Nat.lt_succ_self 0⟩
      have := (embedPure p0).isMarkov ⟨0, Nat.lt_succ_self 0⟩
      refine ae_iff.2 ?_
      simp only [gameLaw, histLaw]
      have hset : MeasurableSet {lh : ℝ × Hist 1 | ¬(lh.2 0).2 = (1 : ℝ) / 2} :=
        ((measurable_snd.comp ((measurable_pi_apply 0).comp measurable_snd))
          (measurableSet_singleton _)).compl
      rw [Measure.bind_apply hset (Kernel.aemeasurable _)]
      refine (lintegral_eq_zero_iff (Kernel.measurable_coe _ hset)).2 (ae_of_all _ fun x => ?_)
      have hmeas_g : Measurable (fun y : (ℝ × Hist 0) × (Order × ℝ) =>
          (y.1.1, snocHist y.1.2 y.2)) :=
        (measurable_fst.comp measurable_fst).prodMk
          ((measurable_snocHist 0).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have hpre : MeasurableSet (Prod.mk x ⁻¹' ((fun y : (ℝ × Hist 0) × (Order × ℝ) =>
          (y.1.1, snocHist y.1.2 y.2)) ⁻¹' {lh : ℝ × Hist 1 | ¬(lh.2 0).2 = (1 : ℝ) / 2})) :=
        measurable_prodMk_left (hmeas_g hset)
      dsimp only [stepKernel]
      rw [Kernel.map_apply _ hmeas_g, Measure.map_apply hmeas_g hset,
        Kernel.prod_apply, Kernel.id_apply, Measure.prod_apply (hmeas_g hset), lintegral_dirac,
        Kernel.comap_apply, Kernel.prod_apply, Measure.prod_apply hpre]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hpre)).2 ?_
      refine ae_of_all _ fun u => ?_
      rw [Kernel.comap_apply]
      have hk_p0 : (embedPure p0).kernel 0 x.2 = Measure.dirac ((1 : ℝ) / 2) := by
        simp [embedPure, p0, Kernel.deterministic_apply]
      change ((embedPure p0).kernel 0 x.2) _ = 0
      rw [hk_p0, Measure.dirac_apply' _ (measurable_prodMk_left hpre), Set.indicator_of_notMem]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, snocHist, one_div, not_not]
      exact congr_arg (@Prod.snd Order ℝ) (Fin.snoc_last (α := fun _ => Order × ℝ) (u, (2 : ℝ)⁻¹) x.2)
    have hσ0_ae : ∀ᵐ lh ∂(gameLaw unif01 (embedRed1 sigma0) (embedPure p0)),
        (lh.2 0).1 = decide ((1 : ℝ) / 2 < lh.1) := by
      have := (embedRed1 sigma0).isMarkov ⟨0, Nat.lt_succ_self 0⟩
      have := (embedPure p0).isMarkov ⟨0, Nat.lt_succ_self 0⟩
      refine ae_iff.2 ?_
      simp only [gameLaw, histLaw]
      have hset : MeasurableSet {lh : ℝ × Hist 1 | ¬(lh.2 0).1 = decide ((1 : ℝ) / 2 < lh.1)} :=
        (measurableSet_eq_fun (measurable_fst.comp ((measurable_pi_apply 0).comp measurable_snd))
          (measurable_decide_half_lt.comp measurable_fst)).compl
      rw [Measure.bind_apply hset (Kernel.aemeasurable _)]
      refine (lintegral_eq_zero_iff (Kernel.measurable_coe _ hset)).2 (ae_of_all _ fun x => ?_)
      have hmeas_g : Measurable (fun y : (ℝ × Hist 0) × (Order × ℝ) =>
          (y.1.1, snocHist y.1.2 y.2)) :=
        (measurable_fst.comp measurable_fst).prodMk
          ((measurable_snocHist 0).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have hpre : MeasurableSet (Prod.mk x ⁻¹' ((fun y : (ℝ × Hist 0) × (Order × ℝ) =>
          (y.1.1, snocHist y.1.2 y.2)) ⁻¹' {lh : ℝ × Hist 1 | ¬(lh.2 0).1 = decide ((1 : ℝ) / 2 < lh.1)})) :=
        measurable_prodMk_left (hmeas_g hset)
      dsimp only [stepKernel]
      rw [Kernel.map_apply _ hmeas_g, Measure.map_apply hmeas_g hset,
        Kernel.prod_apply, Kernel.id_apply, Measure.prod_apply (hmeas_g hset), lintegral_dirac,
        Kernel.comap_apply, Kernel.prod_apply, Measure.prod_apply hpre]
      have hk_s0 : (embedRed1 sigma0).kernel 0 x.swap = Measure.dirac (decide ((1 : ℝ) / 2 < x.1)) := by
        simp [embedRed1, sigma0, Kernel.comap_apply, Kernel.deterministic_apply]
      change ∫⁻ u, _ ∂((embedRed1 sigma0).kernel 0 x.swap) = 0
      rw [hk_s0, lintegral_dirac, Kernel.comap_apply]
      have hk_p0 : (embedPure p0).kernel 0 x.2 = Measure.dirac ((1 : ℝ) / 2) := by
        simp [embedPure, p0, Kernel.deterministic_apply]
      change ((embedPure p0).kernel 0 x.2) _ = 0
      rw [hk_p0, Measure.dirac_apply' _ (measurable_prodMk_left hpre), Set.indicator_of_notMem]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, snocHist, one_div, not_not]
      exact congr_arg (@Prod.fst Order ℝ) (Fin.snoc_last (α := fun _ => Order × ℝ) (decide ((2 : ℝ)⁻¹ < x.1), (2 : ℝ)⁻¹) x.2)
    have hle : g1 unif01 σ' (embedPure p0) ≤ ∫ l, |l - (1 : ℝ) / 2| ∂unif01 := by
      unfold g1
      have hi1 := integrable_totalGain unif01 hA1 σ' (embedPure p0) fixedOrderInt_p0
      have hi2 : Integrable (fun lh : ℝ × Hist 1 => |lh.1 - (1 : ℝ) / 2|)
          (gameLaw unif01 σ' (embedPure p0)) := by
        haveI : IsProbabilityMeasure (gameLaw unif01 σ' (embedPure p0)) :=
          histLaw_isProb unif01 σ' (embedPure p0) 1 le_rfl
        refine Integrable.of_bound ((measurable_fst.sub measurable_const).abs.aestronglyMeasurable) 1 ?_
        filter_upwards [fst_mem_Icc_ae unif01 hA1 σ' (embedPure p0)] with lh hlh
        rw [Real.norm_eq_abs, abs_abs, abs_le]; constructor <;> linarith [hlh.1, hlh.2]
      calc ∫ lh, totalGain lh ∂(gameLaw unif01 σ' (embedPure p0))
          ≤ ∫ lh, |lh.1 - (1 : ℝ) / 2| ∂(gameLaw unif01 σ' (embedPure p0)) := by
            refine integral_mono_ae hi1 hi2 ?_
            filter_upwards [hp_ae σ'] with lh hplh
            simp only [totalGain, Fin.sum_univ_one, Nat.cast_one, Real.sqrt_one, inv_one, one_mul, hplh]
            cases (lh.2 0).1 <;> simp [orderSign, le_abs_self]
            · linarith [neg_le_abs (lh.1 - (1 : ℝ) / 2)]
        _ = ∫ l, |l - (1 : ℝ) / 2| ∂unif01 := by
            have hm : Measurable (fun l : ℝ => |l - (1 : ℝ) / 2|) :=
              (measurable_id.sub measurable_const).abs
            conv_rhs => rw [← gameLaw_map_fst unif01 σ' (embedPure p0)]
            exact (integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable).symm
    have heq : g1 unif01 (embedRed1 sigma0) (embedPure p0) = ∫ l, |l - (1 : ℝ) / 2| ∂unif01 := by
      unfold g1
      calc ∫ lh, totalGain lh ∂(gameLaw unif01 (embedRed1 sigma0) (embedPure p0))
          = ∫ lh, |lh.1 - (1 : ℝ) / 2| ∂(gameLaw unif01 (embedRed1 sigma0) (embedPure p0)) := by
            refine integral_congr_ae ?_
            filter_upwards [hp_ae (embedRed1 sigma0), hσ0_ae] with lh hplh hulh
            simp only [totalGain, Fin.sum_univ_one, Nat.cast_one, Real.sqrt_one, inv_one, one_mul, hplh, hulh]
            by_cases hl : (2 : ℝ)⁻¹ < lh.1
            · simp [hl, orderSign, abs_of_pos (sub_pos.2 hl)]
            · simp [hl, orderSign, abs_of_nonpos (sub_nonpos.2 (not_lt.1 hl))]
        _ = ∫ l, |l - (1 : ℝ) / 2| ∂unif01 := by
            have hm : Measurable (fun l : ℝ => |l - (1 : ℝ) / 2|) :=
              (measurable_id.sub measurable_const).abs
            conv_rhs => rw [← gameLaw_map_fst unif01 (embedRed1 sigma0) (embedPure p0)]
            exact (integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable).symm
    linarith
  · -- p2_opt: conditional Jensen + symmetry `l ↦ 1 - l` + convexity of H0
    intro τ' hfix'
    have := τ'.isMarkov 0
    let ν : Measure ℝ := τ'.kernel 0 Fin.elim0
    haveI : IsProbabilityMeasure ν := inferInstance
    let m : ℝ := ∫ p, p ∂ν
    have hint_ν : Integrable id ν := by
      have hf := hfix' (fun _ => false) 0
      rw [fixedPriceLaw_n1] at hf
      exact (integrable_map_measure (measurable_pi_apply 0).aestronglyMeasurable
        (measurable_pi_iff.2 fun _ => measurable_id).aemeasurable).1 hf
    let φ : ℝ × ℝ → ℝ := fun lp => H0 (orderSign (decide ((1 : ℝ) / 2 < lp.1)) * (lp.1 - lp.2))
    have hlaw_prod : ∀ τ : Strat2 1,
        (gameLaw unif01 (embedRed1 sigma0) τ).map (fun lh : ℝ × Hist 1 => (lh.1, (lh.2 0).2)) =
          unif01.prod (τ.kernel 0 Fin.elim0) := by
      intro τ; have := τ.isMarkov 0
      have hproj : Measurable (fun lh : ℝ × Hist 1 => (lh.1, (lh.2 0).2)) :=
        measurable_fst.prodMk (measurable_snd.comp ((measurable_pi_apply 0).comp measurable_snd))
      ext A hA
      rw [Measure.map_apply hproj hA]
      simp only [gameLaw, histLaw]
      have h0 : Measurable (fun l : ℝ => (l, (Fin.elim0 : Hist 0))) :=
        measurable_id.prodMk measurable_const
      rw [Measure.bind_apply (hproj hA) (Kernel.aemeasurable _),
        lintegral_map (Kernel.measurable_coe _ (hproj hA)) h0,
        Measure.prod_apply hA]
      refine lintegral_congr fun l => ?_
      have hmeas_g : Measurable (fun x : (ℝ × Hist 0) × (Order × ℝ) =>
          (x.1.1, snocHist x.1.2 x.2)) :=
        (measurable_fst.comp measurable_fst).prodMk
          ((measurable_snocHist 0).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have hA' : MeasurableSet ((fun lh : ℝ × Hist 1 => (lh.1, (lh.2 0).2)) ⁻¹' A) := hproj hA
      have hpre : MeasurableSet (Prod.mk (l, (Fin.elim0 : Hist 0)) ⁻¹'
          ((fun x : (ℝ × Hist 0) × (Order × ℝ) => (x.1.1, snocHist x.1.2 x.2)) ⁻¹'
            ((fun lh : ℝ × Hist 1 => (lh.1, (lh.2 0).2)) ⁻¹' A))) :=
        measurable_prodMk_left (hmeas_g hA')
      have := (embedRed1 sigma0).isMarkov ⟨0, Nat.lt_succ_self 0⟩
      have := τ.isMarkov ⟨0, Nat.lt_succ_self 0⟩
      dsimp only [stepKernel]
      rw [Kernel.map_apply _ hmeas_g, Measure.map_apply hmeas_g hA',
        Kernel.prod_apply, Kernel.id_apply, Measure.prod_apply (hmeas_g hA'), lintegral_dirac,
        Kernel.comap_apply, Kernel.prod_apply, Measure.prod_apply hpre]
      have hk_s0 : (embedRed1 sigma0).kernel 0 (Fin.elim0, l) = Measure.dirac (decide ((1 : ℝ) / 2 < l)) := by
        simp [embedRed1, sigma0, Kernel.comap_apply, Kernel.deterministic_apply]
      change ∫⁻ u, _ ∂((embedRed1 sigma0).kernel 0 (Fin.elim0, l)) = _
      rw [hk_s0, lintegral_dirac, Kernel.comap_apply]
      congr 1
    have hg2_eq : ∀ τ : Strat2 1, FixedOrderInt τ →
        g2 unif01 H0 (embedRed1 sigma0) τ = ∫ lp, φ lp ∂(unif01.prod (τ.kernel 0 Fin.elim0)) := by
      intro τ hfixτ
      have hproj : Measurable (fun lh : ℝ × Hist 1 => (lh.1, (lh.2 0).2)) :=
        measurable_fst.prodMk (measurable_snd.comp ((measurable_pi_apply 0).comp measurable_snd))
      have hφ_meas : Measurable φ :=
        hA2.contDiff.continuous.measurable.comp
          (((measurable_of_finite orderSign).comp (measurable_decide_half_lt.comp measurable_fst)).mul
            (measurable_fst.sub measurable_snd))
      have hσ0_ae : ∀ᵐ lh ∂(gameLaw unif01 (embedRed1 sigma0) τ),
          (lh.2 0).1 = decide ((1 : ℝ) / 2 < lh.1) := by
        have := (embedRed1 sigma0).isMarkov ⟨0, Nat.lt_succ_self 0⟩
        have := τ.isMarkov ⟨0, Nat.lt_succ_self 0⟩
        refine ae_iff.2 ?_
        simp only [gameLaw, histLaw]
        have hset : MeasurableSet {lh : ℝ × Hist 1 | ¬(lh.2 0).1 = decide ((1 : ℝ) / 2 < lh.1)} :=
          (measurableSet_eq_fun (measurable_fst.comp ((measurable_pi_apply 0).comp measurable_snd))
            (measurable_decide_half_lt.comp measurable_fst)).compl
        rw [Measure.bind_apply hset (Kernel.aemeasurable _)]
        refine (lintegral_eq_zero_iff (Kernel.measurable_coe _ hset)).2 (ae_of_all _ fun x => ?_)
        have hmeas_g : Measurable (fun y : (ℝ × Hist 0) × (Order × ℝ) =>
            (y.1.1, snocHist y.1.2 y.2)) :=
          (measurable_fst.comp measurable_fst).prodMk
            ((measurable_snocHist 0).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        have hpre : MeasurableSet (Prod.mk x ⁻¹' ((fun y : (ℝ × Hist 0) × (Order × ℝ) =>
            (y.1.1, snocHist y.1.2 y.2)) ⁻¹' {lh : ℝ × Hist 1 | ¬(lh.2 0).1 = decide ((1 : ℝ) / 2 < lh.1)})) :=
          measurable_prodMk_left (hmeas_g hset)
        dsimp only [stepKernel]
        rw [Kernel.map_apply _ hmeas_g, Measure.map_apply hmeas_g hset,
          Kernel.prod_apply, Kernel.id_apply, Measure.prod_apply (hmeas_g hset), lintegral_dirac,
          Kernel.comap_apply, Kernel.prod_apply, Measure.prod_apply hpre]
        have hk_s0 : (embedRed1 sigma0).kernel 0 x.swap = Measure.dirac (decide ((1 : ℝ) / 2 < x.1)) := by
          simp [embedRed1, sigma0, Kernel.comap_apply, Kernel.deterministic_apply]
        change ∫⁻ u, _ ∂((embedRed1 sigma0).kernel 0 x.swap) = 0
        rw [hk_s0, lintegral_dirac, Kernel.comap_apply]
        have : Prod.mk (decide ((1 : ℝ) / 2 < x.1)) ⁻¹'
            (Prod.mk x ⁻¹' ((fun y : (ℝ × Hist 0) × (Order × ℝ) =>
              (y.1.1, snocHist y.1.2 y.2)) ⁻¹' {lh : ℝ × Hist 1 | ¬(lh.2 0).1 = decide ((1 : ℝ) / 2 < lh.1)})) = ∅ := by
          ext p
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, snocHist,
            one_div, not_not]
          exact congr_arg (@Prod.fst Order ℝ) (Fin.snoc_last (α := fun _ => Order × ℝ) (decide ((2 : ℝ)⁻¹ < x.1), p) x.2)
        rw [this, measure_empty]
      unfold g2
      calc ∫ lh, H0 (totalGain lh) ∂(gameLaw unif01 (embedRed1 sigma0) τ)
          = ∫ lh, φ (lh.1, (lh.2 0).2) ∂(gameLaw unif01 (embedRed1 sigma0) τ) := by
            refine integral_congr_ae ?_
            filter_upwards [hσ0_ae] with lh hulh
            simp [totalGain, φ, hulh]
        _ = ∫ lp, φ lp ∂(unif01.prod (τ.kernel 0 Fin.elim0)) := by
            rw [← hlaw_prod τ, integral_map hproj.aemeasurable hφ_meas.aestronglyMeasurable]
    have hLip : LipschitzWith ⟨3, by norm_num⟩ H0 :=
      lipschitzWith_of_nnNorm_deriv_le (hA2.contDiff.differentiable (by norm_num)) fun x => by
        have hx := deriv_H0_bounds x
        exact (Real.norm_eq_abs _).trans_le (abs_le.2 ⟨by linarith, by linarith⟩)
    have hφ_int_of : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
        Integrable id ρ → Integrable φ (unif01.prod ρ) := by
      intro ρ _ hρ
      have hL : Integrable (fun lp : ℝ × ℝ => lp.1) (unif01.prod ρ) := by
        refine Integrable.of_bound measurable_fst.aestronglyMeasurable 1 ?_
        have hmem : ∀ᵐ lp ∂(unif01.prod ρ), lp.1 ∈ Icc (0 : ℝ) 1 := by
          have : ∀ᵐ l ∂unif01, l ∈ Icc (0 : ℝ) 1 := by
            rw [unif01]; exact ae_restrict_mem measurableSet_Icc
          exact (ae_map_iff measurable_fst.aemeasurable measurableSet_Icc).1 (by
            rwa [Measure.map_fst_prod, measure_univ, one_smul])
        filter_upwards [hmem] with lp hlp
        rw [Real.norm_eq_abs, abs_of_nonneg hlp.1]; exact hlp.2
      have hP : Integrable (fun lp : ℝ × ℝ => lp.2) (unif01.prod ρ) :=
        (integrable_map_measure measurable_id.aestronglyMeasurable measurable_snd.aemeasurable).1 (by
          rwa [Measure.map_snd_prod, measure_univ, one_smul])
      refine ((integrable_const |H0 0|).add ((hL.sub hP).norm.const_mul 3)).mono'
        (hA2.contDiff.continuous.comp_aestronglyMeasurable
          (((measurable_of_finite orderSign).comp (measurable_decide_half_lt.comp measurable_fst)).mul
            (measurable_fst.sub measurable_snd)).aestronglyMeasurable)
        (ae_of_all _ fun lp => ?_)
      have hd := hLip.dist_le_mul (orderSign (decide ((1 : ℝ) / 2 < lp.1)) * (lp.1 - lp.2)) 0
      simp only [Real.dist_eq, sub_zero] at hd
      change |H0 (orderSign (decide ((1 : ℝ) / 2 < lp.1)) * (lp.1 - lp.2)) - H0 0| ≤
        3 * |orderSign (decide ((1 : ℝ) / 2 < lp.1)) * (lp.1 - lp.2)| at hd
      have hs : |orderSign (decide ((1 : ℝ) / 2 < lp.1))| = 1 := by
        cases decide ((1 : ℝ) / 2 < lp.1) <;> simp [orderSign]
      rw [abs_mul, hs, one_mul] at hd
      have ht := abs_sub_abs_le_abs_sub (φ lp) (H0 0)
      change |φ lp| ≤ |H0 0| + 3 * ‖lp.1 - lp.2‖
      rw [Real.norm_eq_abs]; linarith
    have hφ_int : Integrable φ (unif01.prod ν) := hφ_int_of ν hint_ν
    have hstep1 : ∫ l, φ (l, m) ∂unif01 ≤ g2 unif01 H0 (embedRed1 sigma0) τ' := by
      rw [hg2_eq τ' hfix', MeasureTheory.integral_prod φ hφ_int]
      have hJ : ∀ l : ℝ, φ (l, m) ≤ ∫ p, φ (l, p) ∂ν := by
        intro l
        set u := orderSign (decide ((1 : ℝ) / 2 < l))
        have hlin : Integrable (fun p => u * (l - p)) ν :=
          ((integrable_const l).sub hint_ν).const_mul u
        have hmean : ∫ p, u * (l - p) ∂ν = u * (l - m) := by
          rw [integral_const_mul]
          have hsub : ∫ a, (l - a) ∂ν = ∫ a, l ∂ν - ∫ a, id a ∂ν :=
            integral_sub (integrable_const l) hint_ν
          rw [hsub, integral_const]; simp [m]
        have hH0p : Integrable (fun p => H0 (u * (l - p))) ν := by
          refine ((integrable_const |H0 0|).add (hlin.norm.const_mul 3)).mono'
            (hA2.contDiff.continuous.comp_aestronglyMeasurable hlin.aestronglyMeasurable)
            (ae_of_all _ fun p => ?_)
          have hd := hLip.dist_le_mul (u * (l - p)) 0
          simp only [Real.dist_eq, sub_zero] at hd
          change |H0 (u * (l - p)) - H0 0| ≤ 3 * |u * (l - p)| at hd
          have ht := abs_sub_abs_le_abs_sub (H0 (u * (l - p))) (H0 0)
          change |H0 (u * (l - p))| ≤ |H0 0| + 3 * ‖u * (l - p)‖
          rw [Real.norm_eq_abs]; linarith
        show H0 (u * (l - m)) ≤ ∫ p, H0 (u * (l - p)) ∂ν
        rw [← hmean]
        exact hA2.strictConvex.convexOn.map_integral_le hA2.contDiff.continuous.continuousOn
          isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _) hlin hH0p
      have hφm_int : Integrable (fun l => φ (l, m)) unif01 := by
        refine Integrable.of_bound
          (hA2.contDiff.continuous.comp_aestronglyMeasurable
            (((measurable_of_finite orderSign).comp measurable_decide_half_lt).mul
              (measurable_id.sub measurable_const)).aestronglyMeasurable)
          (|H0 0| + 3 * (1 + |m|)) ?_
        have hmem : ∀ᵐ l ∂unif01, l ∈ Icc (0 : ℝ) 1 := by
          rw [unif01]; exact ae_restrict_mem measurableSet_Icc
        filter_upwards [hmem] with l hl
        have hd := hLip.dist_le_mul (orderSign (decide ((1 : ℝ) / 2 < l)) * (l - m)) 0
        simp only [Real.dist_eq, sub_zero] at hd
        change |H0 (orderSign (decide ((1 : ℝ) / 2 < l)) * (l - m)) - H0 0| ≤
          3 * |orderSign (decide ((1 : ℝ) / 2 < l)) * (l - m)| at hd
        have hs : |orderSign (decide ((1 : ℝ) / 2 < l))| = 1 := by
          cases decide ((1 : ℝ) / 2 < l) <;> simp [orderSign]
        rw [abs_mul, hs, one_mul] at hd
        have hlm : |l - m| ≤ 1 + |m| := by
          have := abs_sub l m; rw [abs_of_nonneg hl.1] at this; linarith [hl.2]
        have ht := abs_sub_abs_le_abs_sub (φ (l, m)) (H0 0)
        rw [Real.norm_eq_abs]; linarith
      exact integral_mono hφm_int hφ_int.integral_prod_left hJ
    have hstep2 : g2 unif01 H0 (embedRed1 sigma0) (embedPure p0) ≤ ∫ l, φ (l, m) ∂unif01 := by
      have hg2_0 : g2 unif01 H0 (embedRed1 sigma0) (embedPure p0) = ∫ l, φ (l, (1 : ℝ) / 2) ∂unif01 := by
        rw [hg2_eq (embedPure p0) fixedOrderInt_p0]
        have hk : (embedPure p0).kernel 0 Fin.elim0 = Measure.dirac ((1 : ℝ) / 2) := by
          simp [embedPure, p0, Kernel.deterministic_apply]
        rw [hk]
        have hφ_int_p0 : Integrable φ (unif01.prod (Measure.dirac ((1 : ℝ) / 2))) :=
          hφ_int_of (Measure.dirac ((1 : ℝ) / 2)) (integrable_dirac (by norm_num))
        rw [MeasureTheory.integral_prod φ hφ_int_p0]
        simp [integral_dirac]
      rw [hg2_0]
      have hsym : ∀ a : ℝ,
          ∫ l, φ (l, a) ∂unif01 =
          ∫ l in Ioc (0 : ℝ) (1 / 2), (H0 (a - l) + H0 (1 - l - a)) := by
        intro a
        have hI1 : IntervalIntegrable (fun l => φ (l, a)) volume 0 (1 / 2) := by
          refine ((hA2.contDiff.continuous.comp
            ((continuous_const (y := a)).sub continuous_id)).intervalIntegrable 0 (1 / 2)).congr ?_
          intro l hl
          rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hl
          have hnot : ¬(2 : ℝ)⁻¹ < l := by have := hl.2; norm_num at this ⊢; linarith
          simp [φ, hnot, orderSign]
        have hI2 : IntervalIntegrable (fun l => φ (l, a)) volume (1 / 2) 1 := by
          refine ((hA2.contDiff.continuous.comp
            (continuous_id.sub (continuous_const (y := a)))).intervalIntegrable (1 / 2) 1).congr ?_
          intro l hl
          rw [Set.uIoc_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1)] at hl
          have hlt : (2 : ℝ)⁻¹ < l := by have := hl.1; norm_num at this ⊢; linarith
          simp [φ, hlt, orderSign]
        rw [unif01, MeasureTheory.Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
          ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          ← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
        have h1 : ∫ l in (0 : ℝ)..(1 / 2), φ (l, a) = ∫ l in Ioc (0 : ℝ) (1 / 2), H0 (a - l) := by
          rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          refine setIntegral_congr_fun measurableSet_Ioc fun l hl => ?_
          have hnot : ¬(2 : ℝ)⁻¹ < l := by have := hl.2; norm_num at this ⊢; linarith
          simp [φ, hnot, orderSign]
        have h2 : ∫ l in ((1 : ℝ) / 2)..1, φ (l, a) = ∫ l in Ioc (0 : ℝ) (1 / 2), H0 (1 - l - a) := by
          rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1)]
          have heq : ∫ l in Ioc ((1 : ℝ) / 2) 1, φ (l, a) = ∫ l in Ioc ((1 : ℝ) / 2) 1, H0 (l - a) :=
            setIntegral_congr_fun measurableSet_Ioc fun l hl => by
              have hlt : (2 : ℝ)⁻¹ < l := by have := hl.1; norm_num at this ⊢; linarith
              change H0 (orderSign (decide ((1 : ℝ) / 2 < l)) * (l - a)) = H0 (l - a)
              simp [hlt, orderSign]
          rw [heq, ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1)]
          have hsub := intervalIntegral.integral_comp_sub_left (fun t => H0 (t - a)) (1 : ℝ)
            (a := (0 : ℝ)) (b := (1 : ℝ) / 2)
          have hl : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
          have hr : (1 : ℝ) - 0 = 1 := by norm_num
          rw [hl, hr] at hsub
          rw [← hsub, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        rw [h1, h2, ← integral_add]
        · exact (hA2.contDiff.continuous.comp (continuous_const.sub continuous_id)).integrableOn_Ioc
        · exact (hA2.contDiff.continuous.comp ((continuous_const.sub continuous_id).sub continuous_const)).integrableOn_Ioc
      rw [hsym (1 / 2), hsym m]
      refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun l _ => ?_
      · exact ((hA2.contDiff.continuous.comp (continuous_const.sub continuous_id)).add
          (hA2.contDiff.continuous.comp ((continuous_const.sub continuous_id).sub continuous_const))).integrableOn_Ioc
      · exact ((hA2.contDiff.continuous.comp (continuous_const.sub continuous_id)).add
          (hA2.contDiff.continuous.comp ((continuous_const.sub continuous_id).sub continuous_const))).integrableOn_Ioc
      · have hconv := hA2.strictConvex.convexOn.2 (Set.mem_univ (m - l)) (Set.mem_univ (1 - l - m))
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at hconv
        have harg : (1 : ℝ) / 2 * (m - l) + 1 / 2 * (1 - l - m) = 1 / 2 - l := by ring
        rw [harg] at hconv
        have h1 : (1 : ℝ) / 2 - l = 1 - l - 1 / 2 := by ring
        rw [← h1]; linarith
    exact le_trans hstep2 hstep1

/-- Final finite-`n` theorem matching `Statement.lean`. -/
theorem finiteNEquivalence : FiniteNEquivalence :=
  finiteNEquivalence_of_glue

/-- Final limit theorem matching `LimitStatement.lean` (`Q1LimitTheorem`). -/
theorem q1LimitTheorem : Q1LimitTheorem :=
  q1LimitTheorem_of_finiteNEq finiteNEquivalence
    (fun _ hn μ H hA1 hA2 σ τ hNE => step5_order_pos_prob hn μ H hA1 hA2 σ τ hNE)

end DeMeyerFournierQ1

#print axioms DeMeyerFournierQ1.fixedOrderInt_implies_onPathInt
#print axioms DeMeyerFournierQ1.integrable_totalGain
#print axioms DeMeyerFournierQ1.integrable_H_totalGain
#print axioms DeMeyerFournierQ1.step1_g2_le_pureJ
#print axioms DeMeyerFournierQ1.hmarg_eq
#print axioms DeMeyerFournierQ1.step123_totalGain_eq_pureM_ae
#print axioms DeMeyerFournierQ1.step5_order_pos_prob
#print axioms DeMeyerFournierQ1.step6_prices_eq_avgPure_ae
#print axioms DeMeyerFournierQ1.step7_cond_foc
#print axioms DeMeyerFournierQ1.exists_reduced_strat_matching_law
#print axioms DeMeyerFournierQ1.reduced_eq_of_abcd
#print axioms DeMeyerFournierQ1.finiteNEquivalence
#print axioms DeMeyerFournierQ1.emmPriceLaw_eq_reducedUniform
#print axioms DeMeyerFournierQ1.q1LimitTheorem
#print axioms DeMeyerFournierQ1.nonvacuous_n1
