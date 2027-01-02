import Mathlib

/-!
# Hotelling's location–price game with linear transport cost (Osborne–Pitchik 1987)

**What is proved here is a REDUCTION, not the full existence theorem.**

`Hotelling.exists_spe_of_certificate` : the two-stage game has a subgame perfect equilibrium with
symmetric locations `(x, x)`, `x ∈ [0.269460244208, 0.269460246208]`, PROVIDED

* `hDM`   : every price subgame has a mixed equilibrium with prices in `[0,3]`
            (Dasgupta–Maskin 1986; not in Mathlib, not proved here);
* `hCert` : the computer-assisted part (RESULT.md §3.3–3.4): a symmetric price equilibrium at
            `(x, x)` with profit `≥ 0.493`, and for each deviation `y ∈ (0.19, 0.665)` a price
            equilibrium in which the deviator earns no more (NOT checked in Lean).

**Scope of the claim.** Osborne and Pitchik (1987) already have the location, the form of the price
strategies and a Nash equilibrium of the whole game (with imperfect off-path strategies).  The new
statement (proved in RESULT.md with computer assistance, only reduced here) is existence of *a*
subgame perfect equilibrium at these locations.  Nothing here says their strategy pair is perfect.

Proved without these hypotheses: the lemmas L0–L4, the payoff formula (K), and the bounds for all
deviations `y ∉ (0.19, 0.665)` (regions A, E, F, G), for every price equilibrium.

## Model
Firm `i` chooses a distance `x i ∈ [0,1]` from its own end, then a mixed price.  `z = |1 - x₁ - x₂|`
is the distance between the firms and `own` is the length of a firm's hinterland.  At a price
difference of exactly `z` the cheaper firm gets `1 - (rival hinterland)`.
-/

open MeasureTheory Set

noncomputable section

namespace Hotelling

/-! ## The game -/

/-- Demand of a firm with hinterland `a`, distance `z` to the rival, `u` = rival price − own price. -/
def share (a z u : ℝ) : ℝ := if z < u then 1 else if -z ≤ u then a + (u + z) / 2 else 0

/-- Expected profit of the pure price `p` against the rival's price distribution `ν`. -/
def payoff (a z : ℝ) (ν : Measure ℝ) (p : ℝ) : ℝ := p * ∫ q, share a z (q - p) ∂ν

/-- Expected profit of the mixed price `μ` against `ν`. -/
def value (a z : ℝ) (μ ν : Measure ℝ) : ℝ := ∫ p, payoff a z ν p ∂μ

/-- A mixed price strategy: a probability measure with prices in `[0,3]`. -/
structure IsStrategy (μ : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  supp : ∀ᵐ p ∂μ, p ∈ Icc (0 : ℝ) 3

/-- Price equilibrium: hinterlands `a`, `b`, distance `z`.  Deviations to any price `p ≥ 0`
(also above 3) are allowed. -/
structure PriceEq (a b z : ℝ) (μ ν : Measure ℝ) : Prop where
  strat₁ : IsStrategy μ
  strat₂ : IsStrategy ν
  best₁ : ∀ p, 0 ≤ p → payoff a z ν p ≤ value a z μ ν
  best₂ : ∀ p, 0 ≤ p → payoff b z μ p ≤ value b z ν μ

lemma PriceEq.swap {a b z : ℝ} {μ ν : Measure ℝ} (h : PriceEq a b z μ ν) : PriceEq b a z ν μ :=
  ⟨h.strat₂, h.strat₁, h.best₂, h.best₁⟩

/-- Distance between the firms. -/
def gap (x₁ x₂ : ℝ) : ℝ := |1 - x₁ - x₂|

/-- Hinterland of the firm located at `x₁` (the other at `x₂`): mirrored if the firms have crossed. -/
def own (x₁ x₂ : ℝ) : ℝ := if x₁ + x₂ ≤ 1 then x₁ else 1 - x₁

/-- Price equilibrium of the subgame after locations `(x₁, x₂)`. -/
def SubgameEq (x₁ x₂ : ℝ) (μ ν : Measure ℝ) : Prop :=
  PriceEq (own x₁ x₂) (own x₂ x₁) (gap x₁ x₂) μ ν

/-- Firm 1's profit in the subgame `(x₁, x₂)` under mixed prices `(μ, ν)`. -/
def profit (x₁ x₂ : ℝ) (μ ν : Measure ℝ) : ℝ := value (own x₁ x₂) (gap x₁ x₂) μ ν

/-- Subgame perfect equilibrium with pure locations `(l₁, l₂)`: a choice of price equilibrium
`σ x₁ x₂` in every subgame such that no firm gains by moving.  Firm 2's profit in `(x₁,x₂)` is
`profit x₂ x₁` with the price strategies exchanged. -/
def IsSPE (l₁ l₂ : ℝ) (σ : ℝ → ℝ → Measure ℝ × Measure ℝ) : Prop :=
  l₁ ∈ Icc (0 : ℝ) 1 ∧ l₂ ∈ Icc (0 : ℝ) 1 ∧
  (∀ x₁ ∈ Icc (0 : ℝ) 1, ∀ x₂ ∈ Icc (0 : ℝ) 1, SubgameEq x₁ x₂ (σ x₁ x₂).1 (σ x₁ x₂).2) ∧
  (∀ y ∈ Icc (0 : ℝ) 1,
    profit y l₂ (σ y l₂).1 (σ y l₂).2 ≤ profit l₁ l₂ (σ l₁ l₂).1 (σ l₁ l₂).2) ∧
  (∀ y ∈ Icc (0 : ℝ) 1,
    profit y l₁ (σ l₁ y).2 (σ l₁ y).1 ≤ profit l₂ l₁ (σ l₁ l₂).2 (σ l₁ l₂).1)

/-! ## Elementary facts about demand -/

lemma share_measurable (a z p : ℝ) : Measurable fun q => share a z (q - p) := by
  unfold share
  refine Measurable.ite ?_ measurable_const (Measurable.ite ?_ (by fun_prop) measurable_const)
  · exact measurableSet_lt measurable_const (by fun_prop)
  · exact measurableSet_le measurable_const (by fun_prop)

lemma share_nonneg {a z : ℝ} (ha : 0 ≤ a) (u : ℝ) : 0 ≤ share a z u := by
  unfold share; split_ifs <;> linarith

lemma share_le_one {a z : ℝ} (h : a + z ≤ 1) (u : ℝ) : share a z u ≤ 1 := by
  unfold share; split_ifs <;> linarith

lemma share_mono {a z : ℝ} (ha : 0 ≤ a) (h : a + z ≤ 1) : Monotone (share a z) := by
  intro u v huv
  unfold share
  split_ifs <;> linarith

lemma share_integrable {a z : ℝ} (ha : 0 ≤ a) (h : a + z ≤ 1) (p : ℝ)
    (ν : Measure ℝ) [IsFiniteMeasure ν] : Integrable (fun q => share a z (q - p)) ν := by
  refine Integrable.of_bound (share_measurable a z p).aestronglyMeasurable 1 ?_
  refine Filter.Eventually.of_forall fun q => ?_
  rw [Real.norm_of_nonneg (share_nonneg ha _)]
  exact share_le_one h _

/-! ## Mixed strategies: averaging, support, top price -/

lemma payoff_measurable (a z : ℝ) (ν : Measure ℝ) [SFinite ν] : Measurable (payoff a z ν) := by
  unfold payoff
  refine measurable_id.mul (StronglyMeasurable.integral_prod_right ?_).measurable
  have h : Measurable fun u => share a z u := by simpa using share_measurable a z 0
  exact (h.comp (measurable_snd.sub measurable_fst)).stronglyMeasurable

lemma payoff_integrable {a z : ℝ} (ha : 0 ≤ a) (h : a + z ≤ 1) {μ ν : Measure ℝ}
    (hμ : IsStrategy μ) (hν : IsStrategy ν) : Integrable (payoff a z ν) μ := by
  have := hμ.prob; have := hν.prob
  refine Integrable.of_bound (payoff_measurable a z ν).aestronglyMeasurable 3 ?_
  filter_upwards [hμ.supp] with p hp
  have h0 : 0 ≤ ∫ q, share a z (q - p) ∂ν := integral_nonneg fun q => share_nonneg ha _
  have h1 : ∫ q, share a z (q - p) ∂ν ≤ 1 := by
    have := integral_mono (share_integrable ha h p ν) (integrable_const 1)
      fun q => share_le_one h (q - p)
    simpa using this
  rw [payoff, Real.norm_of_nonneg (mul_nonneg hp.1 h0)]
  nlinarith [hp.1, hp.2]

/-- In an equilibrium, μ-almost every price attains the equilibrium profit. -/
lemma ae_attains {a b z : ℝ} (ha : 0 ≤ a) (h : a + z ≤ 1) {μ ν : Measure ℝ}
    (he : PriceEq a b z μ ν) : ∀ᵐ p ∂μ, payoff a z ν p = value a z μ ν := by
  have := he.strat₁.prob
  have hle : ∀ᵐ p ∂μ, 0 ≤ value a z μ ν - payoff a z ν p := by
    filter_upwards [he.strat₁.supp] with p hp
    linarith [he.best₁ p hp.1]
  have hi := payoff_integrable ha h he.strat₁ he.strat₂
  have h0 : ∫ p, (value a z μ ν - payoff a z ν p) ∂μ = 0 := by
    rw [integral_sub (integrable_const _) hi]
    simp [value]
  have := (integral_eq_zero_iff_of_nonneg_ae hle ((integrable_const _).sub hi)).1 h0
  filter_upwards [this] with p hp
  simp only [Pi.zero_apply] at hp
  linarith

/-- A price set of positive probability contains an optimal price in `[0,3]`. -/
lemma exists_attains {a b z : ℝ} (ha : 0 ≤ a) (h : a + z ≤ 1) {μ ν : Measure ℝ}
    (he : PriceEq a b z μ ν) {A : Set ℝ} (hA : μ A ≠ 0) :
    ∃ p ∈ A, p ∈ Icc (0 : ℝ) 3 ∧ payoff a z ν p = value a z μ ν := by
  by_contra hc
  push Not at hc
  apply hA
  have h1 : ∀ᵐ p ∂μ, p ∉ A := by
    filter_upwards [ae_attains ha h he, he.strat₁.supp] with p hp hs hpA
    exact hc p hpA hs hp
  simpa [ae_iff] using h1

/-- `B` is the top of the support of `μ`. -/
structure IsTop (μ : Measure ℝ) (B : ℝ) : Prop where
  le : ∀ᵐ p ∂μ, p ≤ B
  near : ∀ c < B, μ (Ioi c) ≠ 0

lemma exists_top {μ : Measure ℝ} (hμ : IsStrategy μ) : ∃ B, IsTop μ B := by
  have := hμ.prob
  set T : Set ℝ := {t | μ (Ioi t) = 0} with hT
  have h3 : (3 : ℝ) ∈ T := by
    have : ∀ᵐ p ∂μ, p ∉ Ioi (3 : ℝ) := by
      filter_upwards [hμ.supp] with p hp h
      exact absurd hp.2 (not_le.2 h)
    exact measure_eq_zero_iff_ae_notMem.2 this
  have hbdd : BddBelow T := by
    refine ⟨-1, fun t ht => ?_⟩
    by_contra h
    push Not at h
    have h1 : ∀ᵐ p ∂μ, p ∈ Ioi t := by
      filter_upwards [hμ.supp] with p hp
      show t < p
      linarith [hp.1]
    have h2 : ∀ᵐ p ∂μ, p ∉ Ioi t := measure_eq_zero_iff_ae_notMem.1 ht
    have : ∀ᵐ p ∂μ, False := by
      filter_upwards [h1, h2] with p a b
      exact b a
    exact this.exists.elim fun _ h => h
  refine ⟨sInf T, ?_, ?_⟩
  · have hn : ∀ n : ℕ, ∀ᵐ p ∂μ, p ≤ sInf T + 1 / (n + 1) := by
      intro n
      have : sInf T < sInf T + 1 / ((n : ℝ) + 1) := by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      obtain ⟨t, ht, htlt⟩ := exists_lt_of_csInf_lt ⟨3, h3⟩ this
      have h2 : ∀ᵐ p ∂μ, p ∉ Ioi t := measure_eq_zero_iff_ae_notMem.1 ht
      filter_upwards [h2] with p hp
      exact le_trans (not_lt.1 hp) htlt.le
    rw [← ae_all_iff] at hn
    filter_upwards [hn] with p hp
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    linarith [hp n]
  · intro c hc hz
    exact absurd (csInf_le hbdd (show c ∈ T from hz)) (not_le.2 hc)

/-! ## The lemmas of RESULT.md §3.1, for every equilibrium -/

section Lemmas
variable {a b z : ℝ} {μ ν : Measure ℝ}

/-- **L0**: profits are positive when the firms are apart. -/
lemma value_pos (ha : 0 ≤ a) (hz : 0 < z) (h : a + z ≤ 1) (he : PriceEq a b z μ ν) :
    0 < value a z μ ν := by
  have := he.strat₂.prob
  have h1 : ∫ _ : ℝ, z / 4 ∂ν ≤ ∫ q, share a z (q - z / 2) ∂ν := by
    refine integral_mono_ae (integrable_const _) (share_integrable ha h _ ν) ?_
    filter_upwards [he.strat₂.supp] with q hq
    unfold share
    split_ifs <;> linarith [hq.1]
  have h2 : z / 4 ≤ ∫ q, share a z (q - z / 2) ∂ν := by simpa using h1
  have h3 := he.best₁ (z / 2) (by linarith)
  unfold payoff at h3
  have h4 : 0 < z / 2 * ∫ q, share a z (q - z / 2) ∂ν := mul_pos (by linarith) (by linarith)
  linarith

/-- The profit is at most any bound `M` on the payoff of the prices used. -/
lemma value_le_of (ha : 0 ≤ a) (h : a + z ≤ 1) (he : PriceEq a b z μ ν) {M B : ℝ}
    (ht : IsTop μ B) (hM : ∀ p, 0 ≤ p → p ≤ B → payoff a z ν p ≤ M) : value a z μ ν ≤ M := by
  have := he.strat₁.prob
  have h1 : ∀ᵐ p ∂μ, payoff a z ν p ≤ M := by
    filter_upwards [he.strat₁.supp, ht.le] with p hp hB
    exact hM p hp.1 hB
  have := integral_mono_ae (payoff_integrable ha h he.strat₁ he.strat₂) (integrable_const M) h1
  simpa [value] using this

/-- Profit ≤ top price. -/
lemma value_le_top (ha : 0 ≤ a) (h : a + z ≤ 1) (he : PriceEq a b z μ ν) {B : ℝ}
    (ht : IsTop μ B) : value a z μ ν ≤ B := by
  have := he.strat₂.prob
  refine value_le_of ha h he ht fun p hp hB => ?_
  have h1 : ∫ q, share a z (q - p) ∂ν ≤ 1 := by
    have := integral_mono (share_integrable ha h p ν) (integrable_const 1)
      fun q => share_le_one h (q - p)
    simpa using this
  unfold payoff
  nlinarith

/-- **L1**: the two top prices differ by at most `z`. -/
lemma top_le_add (ha : 0 ≤ a) (hz : 0 < z) (h : a + z ≤ 1) (he : PriceEq a b z μ ν) {B C : ℝ}
    (hB : IsTop μ B) (hC : IsTop ν C) : B ≤ C + z := by
  by_contra hc
  push Not at hc
  obtain ⟨p, hp, _, hv⟩ := exists_attains ha h he (hB.near _ hc)
  have h0 : ∫ q, share a z (q - p) ∂ν = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hC.le] with q hq
    have hp' : C + z < p := hp
    have h1 : ¬ z < q - p := by linarith
    have h2 : ¬ -z ≤ q - p := by push Not; linarith
    simp [share, h1, h2]
  have := value_pos ha hz h he
  rw [← hv, payoff, h0, mul_zero] at this
  exact lt_irrefl _ this

/-- Best reply above `B - z`, rival never above `B`: then `p * aj ≤ 2 z` (`aj` rival hinterland). -/
theorem best_reply_bound {ai aj z B p : ℝ} (hi : 0 ≤ ai) (hj : 0 ≤ aj) (hz : 0 < z)
    (hsum : ai + aj + z = 1) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsupp : ∀ᵐ q ∂ν, q ≤ B) (hp : B - z < p) (hpos : 0 < payoff ai z ν p)
    (hbest : ∀ p', 0 ≤ p' → payoff ai z ν p' ≤ payoff ai z ν p) :
    p * aj ≤ 2 * z := by
  by_contra hc
  push Not at hc
  have hp0 : 0 < p := by
    by_contra h
    push Not at h
    have : p * aj ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hj
    linarith
  set η := (p * aj - 2 * z) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  set p' := p - 2 * z - η with hp'
  have hp'0 : 0 ≤ p' := by
    have : p * aj ≤ p := by nlinarith
    rw [hp', hη]; nlinarith
  set c := p' - p * (1 - aj) with hc'
  have hc0 : 0 < c := by
    have : c = p * aj - 2 * z - η := by rw [hc', hp']; ring
    rw [this, hη]; linarith
  have key : ∀ᵐ q ∂ν, c * share ai z (q - p) ≤ p' * share ai z (q - p') - p * share ai z (q - p) := by
    filter_upwards [hsupp] with q hq
    have hu : ¬ z < q - p := by push Not; linarith
    by_cases hsale : -z ≤ q - p
    · have h1 : share ai z (q - p) = ai + (q - p + z) / 2 := by
        unfold share; rw [if_neg hu, if_pos hsale]
      have h2 : share ai z (q - p') = 1 := by
        unfold share
        have : z < q - p' := by rw [hp']; linarith
        rw [if_pos this]
      have h3 : share ai z (q - p) ≤ 1 - aj := by
        rw [h1]; push Not at hu; linarith
      have h5 : share ai z (q - p) ≤ 1 := share_le_one (by linarith) _
      rw [h2]
      have h6 : p * share ai z (q - p) ≤ p * (1 - aj) := mul_le_mul_of_nonneg_left h3 hp0.le
      have h7 : c * share ai z (q - p) ≤ c := by
        calc c * share ai z (q - p) ≤ c * 1 := mul_le_mul_of_nonneg_left h5 hc0.le
          _ = c := mul_one c
      linarith
    · have h1 : share ai z (q - p) = 0 := by
        unfold share; rw [if_neg hu, if_neg hsale]
      rw [h1]
      have := mul_nonneg hp'0 (share_nonneg (z := z) hi (q - p'))
      linarith
  have hint : ∀ r, Integrable (fun q => share ai z (q - r)) ν := fun r =>
    share_integrable hi (by linarith) r ν
  have hle := integral_mono_ae ((hint p).const_mul c)
    (((hint p').const_mul p').sub ((hint p).const_mul p)) key
  simp only [Pi.sub_apply] at hle
  rw [integral_sub ((hint p').const_mul p') ((hint p).const_mul p), integral_const_mul,
    integral_const_mul, integral_const_mul] at hle
  have hI : 0 < ∫ q, share ai z (q - p) ∂ν := pos_of_mul_pos_right hpos hp0.le
  have := hbest p' hp'0
  unfold payoff at this
  have := mul_pos hc0 hI
  linarith

/-- **L2**: if `ν`'s top `C` is at least `μ`'s top `B`, then `C * a ≤ 2 z`. -/
lemma top_price (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 < z) (hs : a + b + z = 1)
    (he : PriceEq a b z μ ν) {B C : ℝ} (hB : IsTop μ B) (hC : IsTop ν C) (hBC : B ≤ C) :
    C * a ≤ 2 * z := by
  by_contra hc
  push Not at hc
  have := he.strat₁.prob
  have h2 : 2 * z < a * C := by linarith
  have ha0 : 0 < a := by
    rcases ha.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at h2; linarith
  have hlt : max (C - z) (2 * z / a) < C := by
    refine max_lt (by linarith) ?_
    rw [div_lt_iff₀ ha0]; linarith
  obtain ⟨p, hp, hp3, hv⟩ := exists_attains hb (by linarith) he.swap (hC.near _ hlt)
  have hp' : max (C - z) (2 * z / a) < p := hp
  have h1 := lt_of_le_of_lt (le_max_left _ _) hp'
  have h3 := lt_of_le_of_lt (le_max_right _ _) hp'
  rw [div_lt_iff₀ ha0] at h3
  have := best_reply_bound (ai := b) (aj := a) (p := p) hb ha hz (by linarith) μ hB.le
    (by linarith) (hv ▸ value_pos hb hz (by linarith) he.swap)
    (fun p' hp'0 => hv.symm ▸ he.best₂ p' hp'0)
  linarith

/-- **L3** (domination): `C ≤ max ((B + mj)/2) (B - z)` with `mj = 2b + z`. -/
lemma top_dom (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 < z) (hs : a + b + z = 1)
    (he : PriceEq a b z μ ν) {B C : ℝ} (hB : IsTop μ B) (hC : IsTop ν C) :
    C ≤ max ((B + (2 * b + z)) / 2) (B - z) := by
  by_contra hc
  push Not at hc
  have := he.strat₁.prob
  set w := max ((B + (2 * b + z)) / 2) (B - z) with hw
  obtain ⟨p, hp, hp3, hv⟩ := exists_attains hb (by linarith) he.swap (hC.near _ hc)
  have hwp : w < p := hp
  set p' := (w + p) / 2 with hp'
  have h1 : w < p' := by rw [hp']; linarith
  have h2 : p' < p := by rw [hp']; linarith
  have hwm : (B + (2 * b + z)) / 2 ≤ w := le_max_left _ _
  have hwz : B - z ≤ w := le_max_right _ _
  have hp'0 : 0 ≤ p' := by
    have h0 : 0 ≤ B := by
      obtain ⟨q, hq1, hq2⟩ := (hB.le.and he.strat₁.supp).exists
      linarith [hq2.1]
    linarith
  set c := (p - p') * (p + p' - B - (2 * b + z)) / 2 with hc'
  have hc0 : 0 < c := by
    rw [hc']
    have : 0 < p + p' - B - (2 * b + z) := by linarith
    have : 0 < p - p' := by linarith
    positivity
  have key : ∀ᵐ q ∂μ, c * share b z (q - p) ≤ p' * share b z (q - p') - p * share b z (q - p) := by
    filter_upwards [hB.le] with q hq
    have hu : ¬ z < q - p := by push Not; linarith
    have hu' : ¬ z < q - p' := by push Not; linarith
    by_cases hsale : -z ≤ q - p
    · have e1 : share b z (q - p) = b + (q - p + z) / 2 := by
        unfold share; rw [if_neg hu, if_pos hsale]
      have e2 : share b z (q - p') = b + (q - p' + z) / 2 := by
        unfold share; rw [if_neg hu', if_pos (by linarith)]
      have h5 : share b z (q - p) ≤ 1 := share_le_one (by linarith) _
      have h6 : c * share b z (q - p) ≤ c := by
        calc c * share b z (q - p) ≤ c * 1 := mul_le_mul_of_nonneg_left h5 hc0.le
          _ = c := mul_one c
      have h7 : c ≤ (p - p') * (p + p' - q - (2 * b + z)) / 2 := by
        rw [hc']
        have : 0 ≤ p - p' := by linarith
        have := mul_le_mul_of_nonneg_left
          (show p + p' - B - (2 * b + z) ≤ p + p' - q - (2 * b + z) by linarith) this
        linarith
      have h8 : p' * share b z (q - p') - p * share b z (q - p)
          = (p - p') * (p + p' - q - (2 * b + z)) / 2 := by rw [e1, e2]; ring
      linarith
    · have e1 : share b z (q - p) = 0 := by
        unfold share; rw [if_neg hu, if_neg hsale]
      rw [e1]
      have := mul_nonneg hp'0 (share_nonneg (z := z) hb (q - p'))
      linarith
  have hint : ∀ r, Integrable (fun q => share b z (q - r)) μ := fun r =>
    share_integrable hb (by linarith) r μ
  have hle := integral_mono_ae ((hint p).const_mul c)
    (((hint p').const_mul p').sub ((hint p).const_mul p)) key
  simp only [Pi.sub_apply] at hle
  rw [integral_sub ((hint p').const_mul p') ((hint p).const_mul p), integral_const_mul,
    integral_const_mul, integral_const_mul] at hle
  have hpos : 0 < payoff b z μ p := hv ▸ value_pos hb hz (by linarith) he.swap
  have hI : 0 < ∫ q, share b z (q - p) ∂μ := pos_of_mul_pos_right hpos (by linarith)
  have h3 := he.best₂ p' hp'0
  rw [← hv] at h3
  unfold payoff at h3
  have := mul_pos hc0 hI
  linarith

/-- **L4**: profit is at most `(1 - b) * B` when the rival has a hinterland `b > 0`. -/
lemma value_le_hinterland (ha : 0 ≤ a) (hb : 0 < b) (hz : 0 < z) (hs : a + b + z = 1)
    (he : PriceEq a b z μ ν) {B : ℝ} (hB : IsTop μ B) : value a z μ ν ≤ (1 - b) * B := by
  have := he.strat₁.prob
  have := he.strat₂.prob
  obtain ⟨C, hC⟩ := exists_top he.strat₂
  have h1 : a + z ≤ 1 := by linarith
  have hCB : C ≤ B + z := top_le_add hb.le hz (by linarith) he.swap hC hB
  have hV : 0 < value a z μ ν := value_pos ha hz h1 he
  have hB0 : 0 < B := lt_of_lt_of_le hV (value_le_top ha h1 he hB)
  have hint : ∀ r, Integrable (fun q => share a z (q - r)) ν := fun r =>
    share_integrable ha h1 r ν
  -- payoff bound through the mass the rival puts strictly above `p + z`
  have hbound : ∀ p, 0 ≤ p → payoff a z ν p ≤ p * ((1 - b) + b * ν.real (Ioi (p + z))) := by
    intro p hp
    refine mul_le_mul_of_nonneg_left ?_ hp
    have hi : Integrable ((Ioi (p + z)).indicator (fun _ => b)) ν :=
      (integrable_const b).indicator measurableSet_Ioi
    have h2 := integral_mono (hint p) ((integrable_const (1 - b)).add hi) fun q => by
      by_cases hq : p + z < q
      · have : q ∈ Ioi (p + z) := hq
        simp only [Pi.add_apply, indicator_of_mem this]
        linarith [share_le_one h1 (q - p)]
      · have : q ∉ Ioi (p + z) := hq
        simp only [Pi.add_apply, indicator_of_notMem this, add_zero]
        have hu : ¬ z < q - p := by push Not at hq ⊢; linarith
        unfold share
        rw [if_neg hu]
        split_ifs <;> linarith
    simp only [Pi.add_apply] at h2
    rw [integral_add (integrable_const _) hi, integral_indicator_const _ measurableSet_Ioi] at h2
    simpa [mul_comm] using h2
  -- the rival has no atom at `B + z`, otherwise undercutting `B` is profitable
  have hatom : ν {B + z} = 0 := by
    by_contra hβ
    obtain ⟨q, hq, _, hqv⟩ := exists_attains hb.le (by linarith) he.swap hβ
    have hqeq : q = B + z := hq
    have hpos : 0 < payoff b z μ (B + z) := by
      rw [← hqeq, hqv]; exact value_pos hb.le hz (by linarith) he.swap
    have hμB : μ {B} ≠ 0 := by
      intro h0
      have h2 : ∀ᵐ r ∂μ, r ≠ B := measure_eq_zero_iff_ae_notMem.1 h0
      have : ∫ r, share b z (r - (B + z)) ∂μ = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hB.le, h2] with r hr hne
        have hlt : r < B := lt_of_le_of_ne hr hne
        have e1 : ¬ z < r - (B + z) := by linarith
        have e2 : ¬ -z ≤ r - (B + z) := by push Not; linarith
        simp [share, e1, e2]
      rw [payoff, this, mul_zero] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨r, hr, _, hrv⟩ := exists_attains ha h1 he hμB
    have hreq : r = B := hr
    rw [hreq] at hrv
    set β := ν.real {B + z} with hβdef
    have hβ0 : 0 < β := by
      rw [hβdef]
      exact ENNReal.toReal_pos hβ (measure_ne_top _ _)
    set I := ∫ q, share a z (q - B) ∂ν with hI
    have hI0 : 0 ≤ I := integral_nonneg fun q => share_nonneg ha _
    have hVI : value a z μ ν = B * I := by rw [← hrv]; rfl
    set δ := B * (b * β) / (2 * (I + b * β)) with hδ
    have hden : 0 < I + b * β := by positivity
    have hδ0 : 0 < δ := by rw [hδ]; positivity
    have hδB : δ < B := by
      rw [hδ, div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hb hβ0]
    set p := B - δ with hp
    have hi : Integrable (({B + z} : Set ℝ).indicator (fun _ => b)) ν :=
      (integrable_const b).indicator (measurableSet_singleton _)
    have h2 := integral_mono ((hint B).add hi) (hint p) fun q => by
      by_cases hq : q = B + z
      · have hm : q ∈ ({B + z} : Set ℝ) := hq
        simp only [Pi.add_apply, indicator_of_mem hm]
        have e1 : share a z (q - B) = a + z := by
          unfold share
          rw [if_neg (by rw [hq]; linarith), if_pos (by rw [hq]; linarith), hq]; ring
        have e2 : share a z (q - p) = 1 := by
          unfold share
          rw [if_pos (by rw [hq, hp]; linarith)]
        rw [e1, e2]; linarith
      · have hm : q ∉ ({B + z} : Set ℝ) := hq
        simp only [Pi.add_apply, indicator_of_notMem hm, add_zero]
        exact share_mono ha h1 (by rw [hp]; linarith)
    simp only [Pi.add_apply] at h2
    rw [integral_add (hint B) hi, integral_indicator_const _ (measurableSet_singleton _)] at h2
    rw [← hI, smul_eq_mul, ← hβdef] at h2
    have h3 := he.best₁ p (by rw [hp]; linarith)
    rw [hVI] at h3
    unfold payoff at h3
    have h4 : p * (I + β * b) ≤ B * I :=
      le_trans (mul_le_mul_of_nonneg_left h2 (by rw [hp]; linarith)) h3
    have h5 : δ * (I + b * β) = B * (b * β) / 2 := by
      rw [hδ]; field_simp
    have h6 : p * (I + β * b) = B * I + B * (b * β) - δ * (I + b * β) := by rw [hp]; ring
    nlinarith [mul_pos hB0 (mul_pos hb hβ0)]
  -- pass to the limit of optimal prices near `B`
  by_contra hcon
  push Not at hcon
  set ε₀ := value a z μ ν - (1 - b) * B with hε
  have hε0 : 0 < ε₀ := by rw [hε]; linarith
  set S : ℕ → Set ℝ := fun n => Ioi (B + z - 1 / (n + 1)) with hS
  have hanti : Antitone S := by
    intro m n hmn
    apply Ioi_subset_Ioi
    have : (1 : ℝ) / (n + 1) ≤ 1 / (m + 1) := Nat.one_div_le_one_div hmn
    linarith
  have hInter : ⋂ n, S n = Ici (B + z) := by
    ext q
    simp only [hS, mem_iInter, mem_Ioi, mem_Ici]
    constructor
    · intro h
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      linarith [h n]
    · intro h n
      have : (0 : ℝ) < 1 / (n + 1) := by positivity
      linarith
  have hIci : ν (Ici (B + z)) = 0 := by
    have h2 : ∀ᵐ q ∂ν, q ∉ Ici (B + z) := by
      have h3 : ∀ᵐ q ∂ν, q ≠ B + z := measure_eq_zero_iff_ae_notMem.1 hatom
      filter_upwards [hC.le, h3] with q hq hne h4
      exact hne (le_antisymm (le_trans hq hCB) h4)
    exact measure_eq_zero_iff_ae_notMem.2 h2
  have htend : Filter.Tendsto (fun n => ν (S n)) Filter.atTop (nhds 0) := by
    rw [← hIci, ← hInter]
    exact tendsto_measure_iInter_atTop (fun n => measurableSet_Ioi.nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
  have htend' : Filter.Tendsto (fun n => ν.real (S n)) Filter.atTop (nhds 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
    simpa [Function.comp_def, Measure.real] using this
  have h7 : ∀ᶠ n in Filter.atTop, ν.real (S n) < ε₀ / (b * 4) :=
    htend'.eventually_lt_const (by positivity)
  have h8 : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) / (n + 1) < B := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hB0
  obtain ⟨n, hn7, hn8⟩ := (h7.and h8).exists
  obtain ⟨p, hp, hp3, hv⟩ := exists_attains ha h1 he
    (hB.near (B - 1 / (n + 1)) (by have : (0 : ℝ) < 1 / (n + 1) := by positivity
                                   linarith))
  have hpB : p ≤ B := by
    by_contra h
    push Not at h
    have h0 : ∫ q, share a z (q - p) ∂ν ≤ 1 := by
      have := integral_mono (hint p) (integrable_const 1) fun q => share_le_one h1 (q - p)
      simpa using this
    -- an optimal price above the top can be replaced by one below it
    obtain ⟨p₂, hp₂, _, hv₂⟩ := exists_attains ha h1 he
      (A := Ioc (B - 1 / (n + 1)) B) (by
        intro h0'
        apply hB.near (B - 1 / (n + 1)) (by
          have : (0 : ℝ) < 1 / (n + 1) := by positivity
          linarith)
        have h2 : ∀ᵐ r ∂μ, r ∉ Ioi (B - 1 / (n + 1)) := by
          have h3 : ∀ᵐ r ∂μ, r ∉ Ioc (B - 1 / (n + 1)) B := by
            exact measure_eq_zero_iff_ae_notMem.1 h0'
          filter_upwards [hB.le, h3] with r hr hn h4
          exact hn ⟨h4, hr⟩
        exact measure_eq_zero_iff_ae_notMem.2 h2)
    have hp₂0 : 0 ≤ p₂ := by linarith [hp₂.1]
    have h2 := hbound p₂ hp₂0
    rw [hv₂] at h2
    have h3 : ν.real (Ioi (p₂ + z)) ≤ ν.real (S n) :=
      measureReal_mono (Ioi_subset_Ioi (by linarith [hp₂.1]))
    have h4 : b * ν.real (Ioi (p₂ + z)) ≤ ε₀ / 4 := by
      have := mul_le_mul_of_nonneg_left (le_trans h3 hn7.le) hb.le
      have e : b * (ε₀ / (b * 4)) = ε₀ / 4 := by field_simp
      linarith
    have hb1 : 0 ≤ 1 - b := by linarith
    have h5 : p₂ * ((1 - b) + b * ν.real (Ioi (p₂ + z))) ≤ B * ((1 - b) + ε₀ / 4) :=
      mul_le_mul hp₂.2 (by linarith)
        (add_nonneg hb1 (mul_nonneg hb.le measureReal_nonneg)) hB0.le
    -- `B ≤ 3`, so the error is below `ε₀`
    have hB3 : B ≤ 3 := by
      by_contra h
      push Not at h
      have h0 : ∀ᵐ r ∂μ, r ∉ Ioi (3 : ℝ) := by
        filter_upwards [he.strat₁.supp] with r hr h
        exact absurd hr.2 (not_le.2 h)
      exact hB.near 3 h (measure_eq_zero_iff_ae_notMem.2 h0)
    have h6 : B * (ε₀ / 4) ≤ 3 * (ε₀ / 4) := mul_le_mul_of_nonneg_right hB3 (by positivity)
    nlinarith
  have hp' : B - 1 / (n + 1) < p := hp
  have h2 := hbound p hp3.1
  rw [hv] at h2
  have h3 : ν.real (Ioi (p + z)) ≤ ν.real (S n) :=
    measureReal_mono (Ioi_subset_Ioi (by linarith))
  have h4 : b * ν.real (Ioi (p + z)) ≤ ε₀ / 4 := by
    have := mul_le_mul_of_nonneg_left (le_trans h3 hn7.le) hb.le
    have e : b * (ε₀ / (b * 4)) = ε₀ / 4 := by field_simp
    linarith
  have hb1 : 0 ≤ 1 - b := by linarith
  have h5 : p * ((1 - b) + b * ν.real (Ioi (p + z))) ≤ B * ((1 - b) + ε₀ / 4) :=
    mul_le_mul hpB (by linarith)
      (add_nonneg hb1 (mul_nonneg hb.le measureReal_nonneg)) hB0.le
  have hB3 : B ≤ 3 := by
    by_contra h
    push Not at h
    have h0 : ∀ᵐ r ∂μ, r ∉ Ioi (3 : ℝ) := by
      filter_upwards [he.strat₁.supp] with r hr h
      exact absurd hr.2 (not_le.2 h)
    exact hB.near 3 h (measure_eq_zero_iff_ae_notMem.2 h0)
  have h6 : B * (ε₀ / 4) ≤ 3 * (ε₀ / 4) := mul_le_mul_of_nonneg_right hB3 (by positivity)
  nlinarith

end Lemmas

/-! ## The payoff formula (K) -/

/-- **(K)**: `K(p) = p [ a S(≥ p−z) + b S(> p+z) + ½ ∫_{p−z}^{p+z} S(> t) dt ]`. -/
theorem payoff_eq_survival {a b z : ℝ} (hz : 0 ≤ z) (hs : a + b + z = 1)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (p : ℝ) :
    payoff a z ν p = p * (a * ν.real (Ici (p - z)) + b * ν.real (Ioi (p + z))
      + (∫ t in (p - z)..(p + z), ν.real (Ioi t)) / 2) := by
  unfold payoff
  congr 1
  have hzz : p - z ≤ p + z := by linarith
  have hpt : ∀ q, share a z (q - p) = (Ici (p - z)).indicator (fun _ => a) q
      + (Ioi (p + z)).indicator (fun _ => b) q
      + (∫ t in Ioc (p - z) (p + z), (Iio q).indicator (fun _ => (1 : ℝ)) t) / 2 := by
    intro q
    have hI : (∫ t in Ioc (p - z) (p + z), (Iio q).indicator (fun _ => (1 : ℝ)) t)
        = max (min q (p + z) - (p - z)) 0 := by
      rw [integral_indicator_const _ measurableSet_Iio,
        measureReal_restrict_apply measurableSet_Iio, smul_eq_mul, mul_one]
      have : Iio q ∩ Ioc (p - z) (p + z)
          = if p + z < q then Ioc (p - z) (p + z) else Ioo (p - z) q := by
        split_ifs with h
        · ext t; simp only [mem_inter_iff, mem_Iio, mem_Ioc]
          exact ⟨fun h' => h'.2, fun h' => ⟨by linarith [h'.2], h'⟩⟩
        · ext t; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
          constructor
          · intro h'; exact ⟨h'.2.1, h'.1⟩
          · intro h'; exact ⟨h'.2, h'.1, by linarith [h'.2]⟩
      rw [this]
      split_ifs with h
      · rw [Real.volume_real_Ioc_of_le hzz, min_eq_right h.le, max_eq_left (by linarith)]
      · rw [Real.volume_real_Ioo, min_eq_left (not_lt.1 h)]
    rw [hI]
    unfold share
    simp only [indicator_apply, mem_Ici, mem_Ioi]
    by_cases h1 : p + z < q
    · rw [if_pos (by linarith), if_pos (by linarith), if_pos h1, min_eq_right h1.le,
        max_eq_left (by linarith)]
      linarith
    · rw [if_neg (by linarith), if_neg h1, min_eq_left (not_lt.1 h1)]
      by_cases h2 : p - z ≤ q
      · rw [if_pos (by linarith), if_pos h2, max_eq_left (by linarith)]; ring
      · rw [if_neg (by intro h; exact h2 (by linarith)), if_neg h2,
          max_eq_right (by linarith [not_le.1 h2])]
        ring
  have hA : Integrable ((Ici (p - z)).indicator (fun _ => a)) ν :=
    (integrable_const a).indicator measurableSet_Ici
  have hB : Integrable ((Ioi (p + z)).indicator (fun _ => b)) ν :=
    (integrable_const b).indicator measurableSet_Ioi
  have hjoint : Integrable (Function.uncurry fun q t => (Iio q).indicator (fun _ => (1 : ℝ)) t)
      (ν.prod (volume.restrict (Ioc (p - z) (p + z)))) := by
    have : Function.uncurry (fun q t => (Iio q).indicator (fun _ => (1 : ℝ)) t)
        = {w : ℝ × ℝ | w.2 < w.1}.indicator (fun _ => 1) := by
      funext w; simp [Function.uncurry, indicator_apply]
    rw [this]
    exact (integrable_const _).indicator (measurableSet_lt measurable_snd measurable_fst)
  have hC := hjoint.integral_prod_left
  simp only [Function.uncurry] at hC
  simp_rw [hpt]
  rw [integral_add (f := fun q => _ + _) (hA.add hB) (hC.div_const 2), integral_add hA hB,
    integral_indicator_const _ measurableSet_Ici, integral_indicator_const _ measurableSet_Ioi,
    integral_div, integral_integral_swap hjoint, intervalIntegral.integral_of_le hzz]
  have hsw : ∀ t, (∫ q, (Iio q).indicator (fun _ => (1 : ℝ)) t ∂ν) = ν.real (Ioi t) := by
    intro t
    have : (fun q => (Iio q).indicator (fun _ => (1 : ℝ)) t) = (Ioi t).indicator fun _ => 1 := by
      funext q; simp [indicator_apply]
    rw [this, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one]
  simp_rw [hsw, smul_eq_mul]
  ring

/-! ## Deviations that need no computation (regions A, E, G) -/

/-- **Region A**: the deviator stays close to its own end. -/
lemma region_A {x y : ℝ} {μ ν : Measure ℝ} (hx : 2694 / 10000 ≤ x) (hx' : x ≤ 2695 / 10000)
    (hy : 0 ≤ y) (hy' : y ≤ 19 / 100) (he : PriceEq y x (1 - y - x) μ ν) :
    value y (1 - y - x) μ ν ≤ 4865 / 10000 := by
  set z := 1 - y - x with hz'
  have hz : 0 < z := by rw [hz']; linarith
  have hx0 : 0 ≤ x := by linarith
  have h1 : y + z ≤ 1 := by rw [hz']; linarith
  have := he.strat₁.prob; have := he.strat₂.prob
  obtain ⟨B, hB⟩ := exists_top he.strat₁
  obtain ⟨C, hC⟩ := exists_top he.strat₂
  have hs : y + x + z = 1 := by rw [hz']; ring
  have hC3 := top_dom hy hx0 hz hs he hB hC
  have hB3 := top_dom hx0 hy hz (by linarith) he.swap hC hB
  -- payoff when the rival never charges more than `γ`
  have key : ∀ γ, C ≤ γ → ∀ M, γ - z ≤ M → (γ + (2 * y + z)) ^ 2 / 8 ≤ M → 0 ≤ M →
      value y z μ ν ≤ M := by
    intro γ hγ M h2 h3 h4
    refine value_le_of hy h1 he hB fun p hp _ => ?_
    have hI : ∫ q, share y z (q - p) ∂ν ≤ share y z (γ - p) := by
      have := integral_mono_ae (share_integrable hy h1 p ν) (integrable_const (share y z (γ - p)))
        (by
          filter_upwards [hC.le] with q hq
          exact share_mono hy h1 (by linarith))
      simpa using this
    refine le_trans (mul_le_mul_of_nonneg_left hI hp) ?_
    unfold share
    split_ifs with h5 h6
    · linarith
    · nlinarith [sq_nonneg (2 * p - (γ + (2 * y + z)))]
    · simpa using h4
  have hV := value_le_top hy h1 he hB
  rcases le_total B C with hBC | hCB
  · -- `B ≤ C`
    have hC' : C ≤ (B + (2 * x + z)) / 2 := by
      rcases le_max_iff.1 hC3 with h | h
      · exact h
      · have : C ≤ (B + (2 * x + z)) / 2 := by linarith
        exact this
    rcases le_max_iff.1 hB3 with h | h
    · refine key (1 + (x - y) / 3) (by rw [hz'] at hC' h; linarith) _ ?_ ?_ (by norm_num)
      · rw [hz']; linarith
      · have h7 : 1 + (x - y) / 3 + (2 * y + z) = 2 * (1 + (y - x) / 3) := by rw [hz']; ring
        rw [h7]
        have h8 : 0 ≤ 1 + (y - x) / 3 := by linarith
        have h9 : 1 + (y - x) / 3 ≤ 974 / 1000 := by linarith
        nlinarith
    · have : C ≤ 2 * x := by rw [hz'] at h hC'; linarith
      rw [hz'] at h
      linarith
  · -- `C ≤ B`
    have hB' : B ≤ (C + (2 * y + z)) / 2 := by
      rcases le_max_iff.1 hB3 with h | h
      · exact h
      · have : C = B := le_antisymm hCB (by linarith)
        linarith
    refine key (2 * y + z) (by linarith) _ ?_ ?_ (by norm_num)
    · linarith
    · have h8 : 0 ≤ 2 * y + z := by linarith
      have h9 : 2 * y + z ≤ 9206 / 10000 := by rw [hz']; linarith
      nlinarith

/-- **Region E**: the deviator comes close to the rival from the left. -/
lemma region_E {x y : ℝ} {μ ν : Measure ℝ} (hx : 2694 / 10000 ≤ x) (hx' : x ≤ 2695 / 10000)
    (hy : 665 / 1000 ≤ y) (hy' : y < 1 - x) (he : PriceEq y x (1 - y - x) μ ν) :
    value y (1 - y - x) μ ν ≤ 4871 / 10000 := by
  set z := 1 - y - x with hz'
  have hz : 0 < z := by rw [hz']; linarith
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have h1 : y + z ≤ 1 := by rw [hz']; linarith
  obtain ⟨B, hB⟩ := exists_top he.strat₁
  obtain ⟨C, hC⟩ := exists_top he.strat₂
  have hs : y + x + z = 1 := by rw [hz']; ring
  have hV := value_le_top hy0 h1 he hB
  have hBx : B * x ≤ 2 * z := by
    rcases le_total B C with h | h
    · have h2 := top_price hy0 hx0 hz hs he hB hC h
      have h3 : 0 ≤ C := by
        have := value_pos hx0 hz (by linarith) he.swap
        have := value_le_top hx0 (by linarith) he.swap hC
        linarith
      have h4 : B * x ≤ C * y := mul_le_mul h (by linarith) hx0 h3
      linarith
    · exact top_price hx0 hy0 hz (by linarith) he.swap hC hB h
  have h5 : z ≤ 656 / 10000 := by rw [hz']; linarith
  have h6 : value y z μ ν * x ≤ B * x := mul_le_mul_of_nonneg_right hV hx0
  have h7 : 0 < value y z μ ν := value_pos hy0 hz h1 he
  nlinarith

/-- **Region G**: the deviator jumps over the rival. -/
lemma region_G {x y : ℝ} {μ ν : Measure ℝ} (hx : 2694 / 10000 ≤ x) (hx' : x ≤ 2695 / 10000)
    (hy : 1 - x < y) (hy' : y ≤ 1) (he : PriceEq (1 - y) (1 - x) (x + y - 1) μ ν) :
    value (1 - y) (x + y - 1) μ ν ≤ 4865 / 10000 := by
  set z := x + y - 1 with hz'
  have hz : 0 < z := by rw [hz']; linarith
  have ha : 0 ≤ 1 - y := by linarith
  have hb : 0 < 1 - x := by linarith
  have hs : (1 - y) + (1 - x) + z = 1 := by rw [hz']; ring
  obtain ⟨B, hB⟩ := exists_top he.strat₁
  obtain ⟨C, hC⟩ := exists_top he.strat₂
  have hV := value_le_hinterland ha hb hz hs he hB
  have h0 : 0 < value (1 - y) z μ ν := value_pos ha hz (by linarith) he
  have hB0 : 0 < B := lt_of_lt_of_le h0 (value_le_top ha (by linarith) he hB)
  have hzx : z ≤ x := by rw [hz']; linarith
  have hBb : B ≤ 2 - x := by
    rcases le_or_gt C B with h | h
    · have h2 := top_price hb.le ha hz (by linarith) he.swap hC hB h
      have h3 : B * (1 - x) ≤ (2 - x) * (1 - x) := by nlinarith
      exact le_of_mul_le_mul_right h3 hb
    · have h2 := top_dom ha hb.le hz hs he hB hC
      rcases le_max_iff.1 h2 with h3 | h3
      · rw [hz'] at h3
        linarith
      · linarith
  have h4 : value (1 - y) z μ ν ≤ x * (2 - x) := by
    have h5 : (1 - (1 - x)) * B ≤ x * (2 - x) := by
      have e : 1 - (1 - x) = x := by ring
      rw [e]; exact mul_le_mul_of_nonneg_left hBb (by linarith)
    linarith
  nlinarith

/-! ## Concrete equilibria (non-vacuity) -/

lemma dirac_strategy {p : ℝ} (h0 : 0 ≤ p) (h3 : p ≤ 3) : IsStrategy (Measure.dirac p) := by
  refine ⟨inferInstance, ?_⟩
  rw [ae_dirac_eq]
  exact ⟨h0, h3⟩

/-- **Region F**: firms at the same place, both price 0. -/
lemma zero_eq (a b : ℝ) : PriceEq a b 0 (Measure.dirac 0) (Measure.dirac 0) := by
  have key : ∀ c : ℝ, ∀ p, 0 ≤ p → payoff c 0 (Measure.dirac 0) p
      ≤ value c 0 (Measure.dirac 0) (Measure.dirac 0) := by
    intro c p hp
    simp only [value, payoff, integral_dirac, zero_mul]
    rcases hp.lt_or_eq with h | h
    · have h1 : ¬ (0 : ℝ) < 0 - p := by linarith
      have h2 : ¬ -(0 : ℝ) ≤ 0 - p := by push Not; linarith
      unfold share
      rw [if_neg h1, if_neg h2, mul_zero]
    · rw [← h, zero_mul]
  exact ⟨dirac_strategy le_rfl (by norm_num), dirac_strategy le_rfl (by norm_num),
    key a, key b⟩

/-- At maximal differentiation both firms charging 1 is a price equilibrium. -/
theorem maxdiff_eq : SubgameEq 0 0 (Measure.dirac 1) (Measure.dirac 1) ∧
    profit 0 0 (Measure.dirac 1) (Measure.dirac 1) = 1 / 2 := by
  have hown : own 0 0 = 0 := by norm_num [own]
  have hgap : gap 0 0 = 1 := by norm_num [gap]
  have hval : value 0 1 (Measure.dirac 1) (Measure.dirac 1) = 1 / 2 := by
    simp [value, payoff, share]
  have key : ∀ p : ℝ, 0 ≤ p → payoff 0 1 (Measure.dirac 1) p ≤ 1 / 2 := by
    intro p hp
    simp only [payoff, integral_dirac]
    unfold share
    split_ifs with h1 h2
    · linarith
    · nlinarith [sq_nonneg (p - 1)]
    · rw [mul_zero]; norm_num
  refine ⟨?_, ?_⟩
  · unfold SubgameEq
    rw [hown, hgap]
    have s := dirac_strategy (p := 1) (by norm_num) (by norm_num)
    exact ⟨s, s, fun p hp => hval.symm ▸ key p hp, fun p hp => hval.symm ▸ key p hp⟩
  · unfold profit
    rw [hown, hgap, hval]

/-! ## The reduction theorem -/

/-- Unilateral deviations outside `(0.19, 0.665)` earn at most `0.4871` in every equilibrium of the
subgame (in the case of coinciding firms: in the zero-price equilibrium). -/
theorem deviation_outside {x y : ℝ} {μ ν : Measure ℝ} (hx : 2694 / 10000 ≤ x)
    (hx' : x ≤ 2695 / 10000) (hy : y ∈ Icc (0 : ℝ) 1) (hout : y ∉ Ioo (19 / 100 : ℝ) (665 / 1000))
    (hyx : y ≠ 1 - x) (he : SubgameEq y x μ ν) : profit y x μ ν ≤ 4871 / 10000 := by
  unfold SubgameEq at he
  unfold profit
  rcases lt_or_gt_of_ne hyx with h | h
  · have e1 : own y x = y := by unfold own; rw [if_pos (by linarith)]
    have e2 : own x y = x := by unfold own; rw [if_pos (by linarith)]
    have e3 : gap y x = 1 - y - x := by unfold gap; rw [abs_of_nonneg (by linarith)]
    rw [e1, e2, e3] at he
    rw [e1, e3]
    rcases le_or_gt y (19 / 100) with h19 | h19
    · exact le_trans (region_A hx hx' hy.1 h19 he) (by norm_num)
    · have h665 : 665 / 1000 ≤ y := by
        by_contra hc
        exact hout ⟨h19, not_le.1 hc⟩
      exact region_E hx hx' h665 h he
  · have e1 : own y x = 1 - y := by unfold own; rw [if_neg (by linarith)]
    have e2 : own x y = 1 - x := by unfold own; rw [if_neg (by linarith)]
    have e3 : gap y x = x + y - 1 := by
      unfold gap; rw [abs_of_nonpos (by linarith)]; ring
    rw [e1, e2, e3] at he
    rw [e1, e3]
    exact le_trans (region_G hx hx' h hy.2 he) (by norm_num)

/-- The price equilibria that the computer-assisted part has to supply at location `x`. -/
def Certificate (x : ℝ) : Prop :=
  ∃ μ : Measure ℝ, SubgameEq x x μ μ ∧ 493 / 1000 ≤ profit x x μ μ ∧
    ∀ y ∈ Ioo (19 / 100 : ℝ) (665 / 1000),
      ∃ α β : Measure ℝ, SubgameEq y x α β ∧ profit y x α β ≤ profit x x μ μ

lemma SubgameEq.swap {x y : ℝ} {μ ν : Measure ℝ} (h : SubgameEq x y μ ν) : SubgameEq y x ν μ := by
  unfold SubgameEq at *
  have : gap y x = gap x y := by unfold gap; congr 1; ring
  rw [this]
  exact PriceEq.swap h

/-- **Reduction theorem.**  Dasgupta–Maskin existence plus the certificate give a subgame perfect
equilibrium with symmetric locations. -/
theorem exists_spe_of_certificate
    (hDM : ∀ x₁ ∈ Icc (0 : ℝ) 1, ∀ x₂ ∈ Icc (0 : ℝ) 1, ∃ μ ν, SubgameEq x₁ x₂ μ ν)
    (hCert : ∃ x : ℝ, x ∈ Icc (269460244208 / 10 ^ 12 : ℝ) (269460246208 / 10 ^ 12) ∧
      Certificate x) :
    ∃ x σ, x ∈ Icc (269460244208 / 10 ^ 12 : ℝ) (269460246208 / 10 ^ 12) ∧ IsSPE x x σ := by
  obtain ⟨x, hxb, μ, hon, hE, hnear⟩ := hCert
  have hx : 2694 / 10000 ≤ x := le_trans (by norm_num) hxb.1
  have hx' : x ≤ 2695 / 10000 := le_trans hxb.2 (by norm_num)
  have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  -- the equilibrium chosen when firm 1 is at `y` and firm 2 at `x`
  have hdev : ∀ y, ∃ q : Measure ℝ × Measure ℝ, y ∈ Icc (0 : ℝ) 1 →
      SubgameEq y x q.1 q.2 ∧ profit y x q.1 q.2 ≤ profit x x μ μ ∧ (y = x → q = (μ, μ)) := by
    intro y
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    swap
    · exact ⟨(μ, μ), fun h => absurd h hy⟩
    by_cases hyx : y = x
    · subst hyx
      exact ⟨(μ, μ), fun _ => ⟨hon, le_rfl, fun _ => rfl⟩⟩
    by_cases hin : y ∈ Ioo (19 / 100 : ℝ) (665 / 1000)
    · obtain ⟨α, β, h1, h2⟩ := hnear y hin
      exact ⟨(α, β), fun _ => ⟨h1, h2, fun h => absurd h hyx⟩⟩
    by_cases hF : y = 1 - x
    · have e : gap y x = 0 := by
        unfold gap; rw [hF]
        rw [show 1 - (1 - x) - x = 0 by ring, abs_zero]
      refine ⟨(Measure.dirac 0, Measure.dirac 0), fun _ => ⟨?_, ?_, fun h => absurd h hyx⟩⟩
      · unfold SubgameEq; rw [e]; exact zero_eq _ _
      · have : profit y x (Measure.dirac 0) (Measure.dirac 0) = 0 := by
          simp [profit, value, payoff]
        linarith
    · obtain ⟨α, β, h1⟩ := hDM y hy x hx01
      refine ⟨(α, β), fun _ => ⟨h1, ?_, fun h => absurd h hyx⟩⟩
      exact le_trans (deviation_outside hx hx' hy hin hF h1) (le_trans (by norm_num) hE)
  choose τ hτ using hdev
  classical
  -- all subgames: firm 1 deviations, firm 2 deviations (mirrored), and the rest
  set σ : ℝ → ℝ → Measure ℝ × Measure ℝ := fun x₁ x₂ =>
    if x₂ = x then τ x₁ else if x₁ = x then ((τ x₂).2, (τ x₂).1)
    else if h : ∃ μ ν, SubgameEq x₁ x₂ μ ν then (h.choose, h.choose_spec.choose)
    else (μ, μ) with hσ
  have hxx : σ x x = (μ, μ) := by
    have := (hτ x hx01).2.2 rfl
    simp [hσ, this]
  have h1 : ∀ y, σ y x = τ y := fun y => by simp [hσ]
  have h2 : ∀ y ∈ Icc (0 : ℝ) 1, (σ x y).2 = (τ y).1 ∧ (σ x y).1 = (τ y).2 := by
    intro y hy
    by_cases hyx : y = x
    · have := (hτ x hx01).2.2 rfl
      rw [hyx, hxx, this]; exact ⟨rfl, rfl⟩
    · simp [hσ, hyx]
  refine ⟨x, σ, hxb, hx01, hx01, ?_, ?_, ?_⟩
  · intro x₁ h₁ x₂ h₂
    by_cases e2 : x₂ = x
    · rw [e2, h1]; exact (hτ x₁ h₁).1
    by_cases e1 : x₁ = x
    · rw [e1]
      obtain ⟨a, b⟩ := h2 x₂ h₂
      rw [a, b]
      exact (hτ x₂ h₂).1.swap
    have h := hDM x₁ h₁ x₂ h₂
    have : σ x₁ x₂ = (h.choose, h.choose_spec.choose) := by
      simp only [hσ, if_neg e2, if_neg e1, dif_pos h]
    rw [this]; exact h.choose_spec.choose_spec
  · intro y hy
    rw [h1, hxx]
    exact (hτ y hy).2.1
  · intro y hy
    obtain ⟨a, b⟩ := h2 y hy
    rw [a, b, hxx]
    exact (hτ y hy).2.1

end Hotelling

#print axioms Hotelling.exists_spe_of_certificate
#print axioms Hotelling.deviation_outside
#print axioms Hotelling.value_le_hinterland
#print axioms Hotelling.payoff_eq_survival
#print axioms Hotelling.maxdiff_eq
