import Mathlib

/-!
Hellwig and Veldkamp, "Knowing What Others Know: Coordination Motives in Information
Acquisition", Review of Economic Studies 76(1) (2009), 223-251. Formulas and section numbers are
those of the authors' draft of 12 March 2008 (InfoCoord.pdf); page numbers are the draft's.

Proposition 1 ("Main Result", section 1.2.3, p.10) does not hold as stated, for r > 0 and for r < 0.
It holds, weakly, when the other agents are distributed over the agent's own two choices.
-/

set_option autoImplicit false
noncomputable section

namespace HV1

open Finset MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

/-! ## The paper's definitions, section 1.1, pp.4-7 -/

/- p.5: "Nature selects a state s ~ N(0,1). In addition, nature selects a k × 1 vector of common
signal noises u ~ N(0, I_k), which are independent of the state s. Finally, for each agent, nature
selects an l × 1 vector of idiosyncratic signal noises v_i ... distribution v_i ~ N(0, I_l), and are
independent of s and u." These are 1 + k + l independent standard normals. A linear combination of
them is represented by its coefficient vector in `H k l`; the inner product of two such vectors is
the second moment E[XY] of the two random variables. Indices: `inl (inl ())` is s, `inl (inr a)`
is u_a, `inr b` is v_b (the own noise of the agent under consideration). -/
abbrev Shock (k l : ℕ) := (Unit ⊕ Fin k) ⊕ Fin l

abbrev H (k l : ℕ) := EuclideanSpace ℝ (Shock k l)

variable {n k l : ℕ}

/- p.5: "z_i = 1_n · s + A u + B v_i". -/
def signal (A : Matrix (Fin n) (Fin k) ℝ) (B : Matrix (Fin n) (Fin l) ℝ) (j : Fin n) : H k l :=
  WithLp.toLp 2 (Sum.elim (Sum.elim (fun _ => 1) (A j)) (B j))

/- p.5: "The matrix [A B] has row rank n": the n rows of [A B] are linearly independent. -/
def FullRowRank (A : Matrix (Fin n) (Fin k) ℝ) (B : Matrix (Fin n) (Fin l) ℝ) : Prop :=
  LinearIndependent ℝ (Matrix.fromCols A B).row

/- p.6: "their information choice consists of a vector χ_i comprised of zeros and ones, such that
χ_ij = 1 means that agent i observes the j-th entry of z_i." -/
abbrev Choice (n : ℕ) := Fin n → Bool

/- Definition 1, p.6: "χ is at least as informative as χ', if and only if χ - χ' ≥ 0,
entry-by-entry." With false < true this is the order χ' ≤ χ on `Choice n`; "more informative" in
the strict sense used below is χ' < χ. -/

/- p.6: a probability distribution μ over the feasible set Υ ⊆ {0,1}^n. -/
structure IsDist (Υ : Finset (Choice n)) (μ : Choice n → ℝ) : Prop where
  nonneg : ∀ χ, 0 ≤ μ χ
  outside : ∀ χ ∉ Υ, μ χ = 0
  sum_one : ∑ χ, μ χ = 1

/- Definition 2, p.7: "μ generates more aggregate information acquisition than μ', if and only if μ
first-order stochastically dominates μ'": every upper set has at least as much mass under μ. -/
open Classical in
def Dominates (μ μ' : Choice n → ℝ) : Prop :=
  ∀ S : Set (Choice n), IsUpperSet S →
    ∑ χ ∈ univ.filter (· ∈ S), μ' χ ≤ ∑ χ ∈ univ.filter (· ∈ S), μ χ

/-! ## Stage two: linear pricing strategies and their equilibrium -/

/- A linear strategy of an agent with choice χ puts weight w_j on the signal z_j and no weight on a
signal it does not observe (p.6: the information set is the observed signals). -/
def Admissible (χ : Choice n) (w : Fin n → ℝ) : Prop := ∀ j, χ j = false → w j = 0

/- The price p_i = Σ_j w_j z_ij as a random variable. -/
def price (A : Matrix (Fin n) (Fin k) ℝ) (B : Matrix (Fin n) (Fin l) ℝ) (w : Fin n → ℝ) : H k l :=
  ∑ j, w j • signal A B j

/- The part of a random variable that loads on s and u only. -/
def common (x : H k l) : H k l := WithLp.toLp 2 (Sum.elim (fun i => x (Sum.inl i)) 0)

/- p.4: "p̄ = ∫ p_i di". A share μ χ of the agents has choice χ and uses the rule σ χ. Over a
continuum of agents the idiosyncratic noises v_i average to zero (the paper, p.9: "using the fact
that the v_i's have mean zero"), so only the common parts remain. -/
def avgPrice (A : Matrix (Fin n) (Fin k) ℝ) (B : Matrix (Fin n) (Fin l) ℝ) (μ : Choice n → ℝ)
    (σ : Choice n → Fin n → ℝ) : H k l :=
  ∑ χ, μ χ • common (price A B (σ χ))

/- The state s. -/
def state : H k l := EuclideanSpace.single (Sum.inl (Sum.inl ())) 1

/- Equation (1), p.5: "p* = (1-r) s + r p̄". -/
def target (r : ℝ) (pbar : H k l) : H k l := (1 - r) • state + r • pbar

/- Equation (1), p.5: the loss (p_i - p*)^2 / (1-r)^2, in expectation: E[(p_i - p*)^2] is the
squared norm of the coefficient vector of p_i - p*. -/
noncomputable def loss (A : Matrix (Fin n) (Fin k) ℝ) (B : Matrix (Fin n) (Fin l) ℝ) (r : ℝ)
    (t : H k l) (w : Fin n → ℝ) : ℝ :=
  ‖price A B w - t‖ ^ 2 / (1 - r) ^ 2

/- A rule that minimises the expected loss among the linear rules in the observed signals. -/
structure BestResponse (A : Matrix (Fin n) (Fin k) ℝ) (B : Matrix (Fin n) (Fin l) ℝ) (r : ℝ)
    (t : H k l) (χ : Choice n) (w : Fin n → ℝ) : Prop where
  adm : Admissible χ w
  le : ∀ w', Admissible χ w' → loss A B r t w ≤ loss A B r t w'

/- p.6, part (i) of the equilibrium definition, among linear rules: given the distribution μ, the
rule of every information choice is a best response to the average price that the rules generate. -/
def Equilibrium (A : Matrix (Fin n) (Fin k) ℝ) (B : Matrix (Fin n) (Fin l) ℝ) (r : ℝ)
    (μ : Choice n → ℝ) (σ : Choice n → Fin n → ℝ) : Prop :=
  ∀ χ, BestResponse A B r (target r (avgPrice A B μ σ)) χ (σ χ)

/- p.9, "EU(χ,μ)": the expected payoff of an agent with choice χ who responds optimally when the
others have distribution μ and play σ. It is minus the smallest normalised loss. The paper's
equation (6) is not used. -/
noncomputable def EU (A : Matrix (Fin n) (Fin k) ℝ) (B : Matrix (Fin n) (Fin l) ℝ) (r : ℝ)
    (μ : Choice n → ℝ) (σ : Choice n → Fin n → ℝ) (χ : Choice n) : ℝ :=
  -sInf (loss A B r (target r (avgPrice A B μ σ)) '' {w | Admissible χ w})

/- The value of additional information, EU(χ,μ) - EU(χ',μ). -/
noncomputable def value (A : Matrix (Fin n) (Fin k) ℝ) (B : Matrix (Fin n) (Fin l) ℝ) (r : ℝ)
    (μ : Choice n → ℝ) (σ : Choice n → Fin n → ℝ) (χ χ' : Choice n) : ℝ :=
  EU A B r μ σ χ - EU A B r μ σ χ'

/-! ## General facts about best responses -/

section general

variable (A : Matrix (Fin n) (Fin k) ℝ) (B : Matrix (Fin n) (Fin l) ℝ)

/- Restriction of a rule to the observed signals, as a linear map to random variables. -/
def mask (χ : Choice n) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun w j := if χ j then w j else 0
  map_add' u v := by funext j; by_cases h : χ j <;> simp [h]
  map_smul' c v := by funext j; by_cases h : χ j <;> simp [h]

def priceL : (Fin n → ℝ) →ₗ[ℝ] H k l := Fintype.linearCombination ℝ (signal A B)

lemma priceL_apply (w : Fin n → ℝ) : priceL A B w = price A B w :=
  Fintype.linearCombination_apply ℝ (signal A B) w

/- The random variables that an agent with choice χ can form linearly. -/
def V (χ : Choice n) : Submodule ℝ (H k l) := LinearMap.range (priceL A B ∘ₗ mask χ)

lemma mask_adm (χ : Choice n) (w : Fin n → ℝ) : Admissible χ (mask χ w) := by
  intro j hj; simp [mask, hj]

lemma mask_of_adm {χ : Choice n} {w : Fin n → ℝ} (h : Admissible χ w) : mask χ w = w := by
  funext j
  cases hj : χ j
  · simp [mask, hj, h j hj]
  · simp [mask, hj]

lemma price_mem_V {χ : Choice n} {w : Fin n → ℝ} (h : Admissible χ w) : price A B w ∈ V A B χ :=
  ⟨w, by simp [LinearMap.comp_apply, mask_of_adm h, priceL_apply]⟩

lemma exists_of_mem_V {χ : Choice n} {x : H k l} (h : x ∈ V A B χ) :
    ∃ w, Admissible χ w ∧ price A B w = x := by
  obtain ⟨w, hw⟩ := h
  exact ⟨mask χ w, mask_adm χ w, by rw [← priceL_apply]; exact hw⟩

lemma V_mono {χ χ' : Choice n} (h : χ' ≤ χ) : V A B χ' ≤ V A B χ := by
  intro x hx
  obtain ⟨w, hw, rfl⟩ := exists_of_mem_V A B hx
  refine price_mem_V A B (fun j hj => hw j ?_)
  have := h j
  rw [hj] at this
  exact le_antisymm this (Bool.false_le _)

lemma price_sub (u v : Fin n → ℝ) : price A B (u - v) = price A B u - price A B v := by
  simp [← priceL_apply, map_sub]

/- The error of a rule is orthogonal to every observed signal. -/
def Orth (t : H k l) (χ : Choice n) (w : Fin n → ℝ) : Prop :=
  ∀ j, χ j = true → ⟪signal A B j, price A B w - t⟫_ℝ = 0

lemma orth_iff_V (t : H k l) (χ : Choice n) (w : Fin n → ℝ) :
    Orth A B t χ w ↔ ∀ x ∈ V A B χ, ⟪x, price A B w - t⟫_ℝ = 0 := by
  constructor
  · intro h x hx
    obtain ⟨v, hv, rfl⟩ := exists_of_mem_V A B hx
    rw [price, sum_inner]
    refine sum_eq_zero fun j _ => ?_
    rw [real_inner_smul_left]
    cases hj : χ j
    · simp [hv j hj]
    · simp [h j hj]
  · intro h j hj
    refine h _ ⟨Pi.single j 1, ?_⟩
    have : mask χ (Pi.single j (1 : ℝ)) = Pi.single j 1 := by
      apply mask_of_adm
      intro i hi
      have : i ≠ j := by rintro rfl; simp [hj] at hi
      simp [this]
    rw [LinearMap.comp_apply, this]
    simp [priceL]

lemma norm_sq_of_orth {t : H k l} {χ : Choice n} {w w' : Fin n → ℝ} (hw : Admissible χ w)
    (ho : Orth A B t χ w) (hw' : Admissible χ w') :
    ‖price A B w' - t‖ ^ 2 = ‖price A B w - t‖ ^ 2 + ‖price A B w' - price A B w‖ ^ 2 := by
  have h0 : ⟪price A B w' - price A B w, price A B w - t⟫_ℝ = 0 :=
    (orth_iff_V A B t χ w).1 ho _ (sub_mem (price_mem_V A B hw') (price_mem_V A B hw))
  have e : price A B w' - t = (price A B w' - price A B w) + (price A B w - t) := by abel
  rw [e, norm_add_sq_real, h0]
  ring

lemma exists_orth (t : H k l) (χ : Choice n) : ∃ w, Admissible χ w ∧ Orth A B t χ w := by
  obtain ⟨w, hw, hp⟩ := exists_of_mem_V A B ((V A B χ).starProjection_apply_mem t)
  refine ⟨w, hw, (orth_iff_V A B t χ w).2 fun x hx => ?_⟩
  have := (V A B χ).starProjection_inner_eq_zero t x hx
  rw [hp, real_inner_comm, ← neg_sub, inner_neg_left, this, neg_zero]

/- Best response (minimum mean square loss among linear rules) is the same as orthogonality of the
error to every observed signal (the conditional expectation for Gaussian variables). -/
theorem bestResponse_iff {r : ℝ} (hr : r < 1) (t : H k l) (χ : Choice n) (w : Fin n → ℝ) :
    BestResponse A B r t χ w ↔ Admissible χ w ∧ Orth A B t χ w := by
  have hpos : (0 : ℝ) < (1 - r) ^ 2 := by have : 0 < 1 - r := by linarith
                                          positivity
  constructor
  · intro h
    refine ⟨h.adm, ?_⟩
    obtain ⟨v, hv, ho⟩ := exists_orth A B t χ
    have h1 := h.le v hv
    rw [loss, loss, div_le_div_iff_of_pos_right hpos] at h1
    have h2 := norm_sq_of_orth A B hv ho h.adm
    have h3 : ‖price A B w - price A B v‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    have h4 : price A B w = price A B v :=
      sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))
    intro j hj
    rw [h4]; exact ho j hj
  · rintro ⟨ha, ho⟩
    refine ⟨ha, fun w' hw' => ?_⟩
    rw [loss, loss, div_le_div_iff_of_pos_right hpos, norm_sq_of_orth A B ha ho hw']
    exact le_add_of_nonneg_right (sq_nonneg _)

/- EU is the loss of any best response: the infimum in its definition is attained. -/
lemma EU_eq {r : ℝ} {μ : Choice n → ℝ} {σ : Choice n → Fin n → ℝ} {χ : Choice n} {w : Fin n → ℝ}
    (h : BestResponse A B r (target r (avgPrice A B μ σ)) χ w) :
    EU A B r μ σ χ = -loss A B r (target r (avgPrice A B μ σ)) w := by
  rw [EU, IsLeast.csInf_eq]
  refine ⟨⟨w, h.adm, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact h.le v hv

/- Pythagoras: the loss of the best response is E[p*^2] minus E[p^2]. -/
lemma norm_sq_err {t : H k l} {χ : Choice n} {w : Fin n → ℝ} (ha : Admissible χ w)
    (ho : Orth A B t χ w) : ‖price A B w - t‖ ^ 2 = ‖t‖ ^ 2 - ‖price A B w‖ ^ 2 := by
  have h0 : ⟪price A B w, price A B w - t⟫_ℝ = 0 :=
    (orth_iff_V A B t χ w).1 ho _ (price_mem_V A B ha)
  have h1 := norm_sub_sq_real (price A B w) t
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at h0
  linarith

/- The value of additional information in equilibrium. -/
lemma value_eq {r : ℝ} (hr : r < 1) {μ : Choice n → ℝ} {σ : Choice n → Fin n → ℝ}
    (h : Equilibrium A B r μ σ) (χ χ' : Choice n) :
    value A B r μ σ χ χ' =
      (‖price A B (σ χ)‖ ^ 2 - ‖price A B (σ χ')‖ ^ 2) / (1 - r) ^ 2 := by
  have h1 := (bestResponse_iff A B hr _ _ _).1 (h χ)
  have h2 := (bestResponse_iff A B hr _ _ _).1 (h χ')
  rw [value, EU_eq A B (h χ), EU_eq A B (h χ'), loss, loss, norm_sq_err A B h1.1 h1.2,
    norm_sq_err A B h2.1 h2.2]
  ring

/-! ### Common parts -/

lemma common_add (x y : H k l) : common (x + y) = common x + common y := by
  ext i; rcases i with i | i <;> simp [common]

lemma common_smul (c : ℝ) (x : H k l) : common (c • x) = c • common x := by
  ext i; rcases i with i | i <;> simp [common]

lemma common_sub (x y : H k l) : common (x - y) = common x - common y := by
  ext i; rcases i with i | i <;> simp [common]

lemma common_state : common (state : H k l) = state := by
  ext i; rcases i with i | i <;> simp [common, state]

lemma inner_common (x y : H k l) : ⟪common x, y⟫_ℝ = ⟪common x, common y⟫_ℝ := by
  simp [PiLp.inner_apply, common, Fintype.sum_sum_type]

lemma inner_common_comm (x y : H k l) : ⟪common x, y⟫_ℝ = ⟪x, common y⟫_ℝ := by
  simp [PiLp.inner_apply, common, Fintype.sum_sum_type]

lemma norm_common_le (x : H k l) : ‖common x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine sum_le_sum fun i _ => ?_
  rcases i with i | i
  · simp [common]
  · simpa [common] using sq_nonneg (x (Sum.inr i))

/-! ### Uniqueness for a degenerate distribution -/

/- The distribution in which all other agents choose χ₀. -/
def pure (χ₀ : Choice n) : Choice n → ℝ := Pi.single χ₀ 1

lemma isDist_pure (χ₀ : Choice n) : IsDist univ (pure χ₀) where
  nonneg χ := by
    by_cases h : χ = χ₀
    · subst h; simp [pure]
    · simp [pure, h]
  outside χ h := absurd (mem_univ χ) h
  sum_one := by simp [pure]

lemma avgPrice_pure (χ₀ : Choice n) (σ : Choice n → Fin n → ℝ) :
    avgPrice A B (pure χ₀) σ = common (price A B (σ χ₀)) := by
  rw [avgPrice, sum_eq_single χ₀]
  · simp [pure]
  · intro χ _ h; simp [pure, h]
  · simp

lemma indep_signal (h : FullRowRank A B) : LinearIndependent ℝ (signal A B) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  refine Fintype.linearIndependent_iff.1 h g ?_
  funext c
  rcases c with a | b
  · have := congrArg (fun x : H k l => x (Sum.inl (Sum.inr a))) hg
    simpa [signal, Matrix.row, Matrix.fromCols] using this
  · have := congrArg (fun x : H k l => x (Sum.inr b)) hg
    simpa [signal, Matrix.row, Matrix.fromCols] using this

lemma price_inj (h : FullRowRank A B) {u v : Fin n → ℝ} (e : price A B u = price A B v) : u = v := by
  funext j
  have h0 : ∑ i, (u - v) i • signal A B i = 0 := by
    have := price_sub A B u v
    rw [e, sub_self] at this
    exact this
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 (indep_signal A B h) _ h0 j)

/- When all others have the same choice, there is at most one linear equilibrium. -/
theorem equilibrium_unique (h : FullRowRank A B) {r : ℝ} (hr : r < 1) (χ₀ : Choice n)
    {σ τ : Choice n → Fin n → ℝ} (hσ : Equilibrium A B r (pure χ₀) σ)
    (hτ : Equilibrium A B r (pure χ₀) τ) : σ = τ := by
  have s := fun χ => (bestResponse_iff A B hr _ _ _).1 (hσ χ)
  have t := fun χ => (bestResponse_iff A B hr _ _ _).1 (hτ χ)
  have key : price A B (σ χ₀) = price A B (τ χ₀) := by
    set x := price A B (σ χ₀) - price A B (τ χ₀) with hx
    have hm : x ∈ V A B χ₀ := sub_mem (price_mem_V A B (s χ₀).1) (price_mem_V A B (t χ₀).1)
    have h1 := (orth_iff_V A B _ _ _).1 (s χ₀).2 x hm
    have h2 := (orth_iff_V A B _ _ _).1 (t χ₀).2 x hm
    have h3 : ⟪x, x - r • common x⟫_ℝ = 0 := by
      have e : x - r • common x = (price A B (σ χ₀) - target r (avgPrice A B (pure χ₀) σ)) -
          (price A B (τ χ₀) - target r (avgPrice A B (pure χ₀) τ)) := by
        rw [avgPrice_pure, avgPrice_pure, hx, common_sub]
        simp only [target, smul_sub]
        abel
      rw [e, inner_sub_right, h1, h2, sub_zero]
    have h4 : ⟪x, common x⟫_ℝ = ‖common x‖ ^ 2 := by
      rw [← inner_common_comm, inner_common, real_inner_self_eq_norm_sq]
    rw [inner_sub_right, real_inner_smul_right, h4, real_inner_self_eq_norm_sq] at h3
    have h5 : ‖x‖ ^ 2 ≤ 0 := by
      rcases le_or_gt 0 r with h0 | h0
      · have := mul_le_mul_of_nonneg_left (norm_common_le x) h0
        by_contra hc
        have : 0 < (1 - r) * ‖x‖ ^ 2 := mul_pos (by linarith) (lt_of_not_ge hc)
        linarith
      · have := mul_nonpos_of_nonpos_of_nonneg h0.le (sq_nonneg ‖common x‖)
        linarith
    have h6 : ‖x‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h5 (sq_nonneg _))
    exact sub_eq_zero.1 (norm_eq_zero.1 h6)
  have eavg : avgPrice A B (pure χ₀) σ = avgPrice A B (pure χ₀) τ := by
    rw [avgPrice_pure, avgPrice_pure, key]
  funext χ
  refine price_inj A B h ?_
  have m : price A B (σ χ) - price A B (τ χ) ∈ V A B χ :=
    sub_mem (price_mem_V A B (s χ).1) (price_mem_V A B (t χ).1)
  have h1 := (orth_iff_V A B _ _ _).1 (s χ).2 _ m
  have h2 := (orth_iff_V A B _ _ _).1 (t χ).2 _ m
  rw [eavg] at h1
  have : ⟪price A B (σ χ) - price A B (τ χ), price A B (σ χ) - price A B (τ χ)⟫_ℝ = 0 := by
    refine (congrArg (fun z => ⟪price A B (σ χ) - price A B (τ χ), z⟫_ℝ)
      (sub_sub_sub_cancel_right (price A B (σ χ)) (price A B (τ χ))
        (target r (avgPrice A B (pure χ₀) τ))).symm).trans ?_
    rw [inner_sub_right, h1, h2, sub_zero]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)

/- A rule that is a best response to its own average price extends to an equilibrium. -/
theorem equilibrium_exists {r : ℝ} (hr : r < 1) (χ₀ : Choice n) (w₀ : Fin n → ℝ)
    (ha : Admissible χ₀ w₀) (ho : Orth A B (target r (common (price A B w₀))) χ₀ w₀) :
    ∃ σ, Equilibrium A B r (pure χ₀) σ ∧ σ χ₀ = w₀ := by
  choose f hf using fun χ => exists_orth A B (target r (common (price A B w₀))) χ
  refine ⟨Function.update f χ₀ w₀, fun χ => ?_, Function.update_self _ _ _⟩
  rw [bestResponse_iff A B hr, avgPrice_pure, Function.update_self]
  by_cases h : χ = χ₀
  · subst h; rw [Function.update_self]; exact ⟨ha, ho⟩
  · rw [Function.update_of_ne h]; exact hf χ

theorem existsUnique_pure (h : FullRowRank A B) {r : ℝ} (hr : r < 1) (χ₀ : Choice n)
    (w₀ : Fin n → ℝ) (ha : Admissible χ₀ w₀)
    (ho : Orth A B (target r (common (price A B w₀))) χ₀ w₀) :
    ∃! σ, Equilibrium A B r (pure χ₀) σ := by
  obtain ⟨σ, hσ, -⟩ := equilibrium_exists A B hr χ₀ w₀ ha ho
  exact ⟨σ, hσ, fun τ hτ => equilibrium_unique A B h hr χ₀ hτ hσ⟩

/-! ### Second moments in coordinates -/

/- E[z_j z_m] without and with the idiosyncratic part. -/
def Kc (j m : Fin n) : ℝ := 1 + ∑ a, A j a * A m a
def G (j m : Fin n) : ℝ := Kc A j m + ∑ b, B j b * B m b

lemma inner_signal (j m : Fin n) : ⟪signal A B j, signal A B m⟫_ℝ = G A B j m := by
  simp [PiLp.inner_apply, signal, G, Kc, Fintype.sum_sum_type, mul_comm]

lemma inner_signal_common (j m : Fin n) :
    ⟪signal A B j, common (signal A B m)⟫_ℝ = Kc A j m := by
  simp [PiLp.inner_apply, signal, common, Kc, Fintype.sum_sum_type, mul_comm]

lemma inner_signal_state (j : Fin n) : ⟪signal A B j, (state : H k l)⟫_ℝ = 1 := by
  simp [state, EuclideanSpace.inner_single_right, signal]

lemma common_price (w : Fin n → ℝ) :
    common (price A B w) = ∑ m, w m • common (signal A B m) := by
  let C : H k l →ₗ[ℝ] H k l :=
    { toFun := common, map_add' := common_add, map_smul' := common_smul }
  change C (price A B w) = ∑ m, w m • C (signal A B m)
  simp [price, map_sum]

/- E[z_j p*] when all others use the rule w0. -/
def hv (r : ℝ) (w0 : Fin n → ℝ) (j : Fin n) : ℝ := (1 - r) + r * ∑ m, w0 m * Kc A j m

lemma inner_signal_target (r : ℝ) (w0 : Fin n → ℝ) (j : Fin n) :
    ⟪signal A B j, target r (common (price A B w0))⟫_ℝ = hv A r w0 j := by
  simp [target, hv, common_price, inner_add_right, real_inner_smul_right, inner_sum,
    inner_signal_state, inner_signal_common]

lemma inner_signal_price (w : Fin n → ℝ) (j : Fin n) :
    ⟪signal A B j, price A B w⟫_ℝ = ∑ m, w m * G A B j m := by
  simp [price, inner_sum, real_inner_smul_right, inner_signal]

/- The normal equations. -/
lemma orth_iff_eqs (r : ℝ) (w0 w : Fin n → ℝ) (χ : Choice n) :
    Orth A B (target r (common (price A B w0))) χ w ↔
      ∀ j, χ j = true → ∑ m, w m * G A B j m = hv A r w0 j := by
  simp only [Orth, inner_sub_right, inner_signal_price, inner_signal_target, sub_eq_zero]

lemma norm_sq_price {r : ℝ} {w0 w : Fin n → ℝ} {χ : Choice n} (ha : Admissible χ w)
    (ho : Orth A B (target r (common (price A B w0))) χ w) :
    ‖price A B w‖ ^ 2 = ∑ j, w j * hv A r w0 j := by
  rw [← real_inner_self_eq_norm_sq]
  nth_rewrite 1 [price]
  rw [sum_inner]
  refine sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left]
  cases hj : χ j
  · simp [ha j hj]
  · rw [inner_signal_price, (orth_iff_eqs A B r w0 w χ).1 ho j hj]

/- The value of additional information when all others choose χ₀, in coordinates. -/
lemma value_pure {r : ℝ} (hr : r < 1) {χ₀ : Choice n} {σ : Choice n → Fin n → ℝ}
    (h : Equilibrium A B r (pure χ₀) σ) (χ χ' : Choice n) :
    Admissible χ₀ (σ χ₀) ∧
    (∀ j, χ₀ j = true → ∑ m, σ χ₀ m * G A B j m = hv A r (σ χ₀) j) ∧
    (∀ χ, Admissible χ (σ χ) ∧ ∀ j, χ j = true → ∑ m, σ χ m * G A B j m = hv A r (σ χ₀) j) ∧
    value A B r (pure χ₀) σ χ χ' =
      (∑ j, σ χ j * hv A r (σ χ₀) j - ∑ j, σ χ' j * hv A r (σ χ₀) j) / (1 - r) ^ 2 := by
  have e : ∀ χ, Admissible χ (σ χ) ∧ Orth A B (target r (common (price A B (σ χ₀)))) χ (σ χ) := by
    intro χ
    have := (bestResponse_iff A B hr _ _ _).1 (h χ)
    rwa [avgPrice_pure] at this
  refine ⟨(e χ₀).1, (orth_iff_eqs A B _ _ _ _).1 (e χ₀).2,
    fun χ => ⟨(e χ).1, (orth_iff_eqs A B _ _ _ _).1 (e χ).2⟩, ?_⟩
  rw [value_eq A B hr h, norm_sq_price A B (e χ).1 (e χ).2, norm_sq_price A B (e χ').1 (e χ').2]

end general

/-! ## Proposition 1 as stated -/

/- Proposition 1, p.10: "Suppose that χ is more informative than χ', and μ leads to more
information acquisition than μ'. Then ... If decisions are complementary (r > 0) ...
EU(χ,μ) - EU(χ',μ) > EU(χ,μ') - EU(χ',μ')." `R` is the relation between the two values. The
quantification is over all signal structures with [A B] of full row rank, all r < 1 in the range,
all feasible sets Υ, all ordered pairs of choices and distributions, and all linear equilibria.
"More" is taken strictly in both orders: χ' < χ, and μ dominates μ' with μ ≠ μ'. -/
def Claim (range : ℝ → Prop) (R : ℝ → ℝ → Prop) : Prop :=
  ∀ (n k l : ℕ) (A : Matrix (Fin n) (Fin k) ℝ) (B : Matrix (Fin n) (Fin l) ℝ), FullRowRank A B →
  ∀ r : ℝ, r < 1 → range r →
  ∀ Υ : Finset (Choice n), ∀ χ ∈ Υ, ∀ χ' ∈ Υ, χ' < χ →
  ∀ μ μ' : Choice n → ℝ, IsDist Υ μ → IsDist Υ μ' → Dominates μ μ' → μ ≠ μ' →
  ∀ σ σ', Equilibrium A B r μ σ → Equilibrium A B r μ' σ' →
    R (value A B r μ σ χ χ') (value A B r μ' σ' χ χ')

/- r > 0: the value of additional information is higher under μ. -/
def Prop1Complements : Prop := Claim (fun r => 0 < r) (fun new old => new > old)
/- r < 0: it is lower under μ. -/
def Prop1Substitutes : Prop := Claim (fun r => r < 0) (fun new old => new < old)
/- The same with weak inequalities. -/
def Prop1ComplementsWeak : Prop := Claim (fun r => 0 < r) (fun new old => new ≥ old)
def Prop1SubstitutesWeak : Prop := Claim (fun r => r < 0) (fun new old => new ≤ old)

lemma dominates_pure {χ₀ χ₁ : Choice n} (h : χ₀ ≤ χ₁) : Dominates (pure χ₁) (pure χ₀) := by
  classical
  intro S hS
  simp only [pure, sum_pi_single', mem_filter, mem_univ, true_and]
  by_cases h0 : χ₀ ∈ S
  · simp [h0, hS h h0]
  · simp only [h0, ite_false]
    split_ifs <;> norm_num

lemma pure_ne {χ₀ χ₁ : Choice n} (h : χ₀ ≠ χ₁) : pure χ₁ ≠ pure χ₀ := by
  intro e
  have := congrFun e χ₁
  simp [pure, h.symm] at this

/- To refute a claim it is enough to give one instance with two degenerate distributions. -/
lemma not_claim {range : ℝ → Prop} {R : ℝ → ℝ → Prop} (A : Matrix (Fin n) (Fin k) ℝ)
    (B : Matrix (Fin n) (Fin l) ℝ) (hF : FullRowRank A B) (r : ℝ) (hr : r < 1) (hg : range r)
    {χ χ' χ₀ χ₁ : Choice n} (hc : χ' < χ) (hm : χ₀ ≤ χ₁) (hne : χ₀ ≠ χ₁) {a b : ℝ}
    (h0 : (∃! σ, Equilibrium A B r (pure χ₀) σ) ∧
      ∀ σ, Equilibrium A B r (pure χ₀) σ → value A B r (pure χ₀) σ χ χ' = a)
    (h1 : (∃! σ, Equilibrium A B r (pure χ₁) σ) ∧
      ∀ σ, Equilibrium A B r (pure χ₁) σ → value A B r (pure χ₁) σ χ χ' = b)
    (hR : ¬ R b a) : ¬ Claim range R := by
  intro C
  obtain ⟨σ', e', -⟩ := h0.1
  obtain ⟨σ, e, -⟩ := h1.1
  have := C n k l A B hF r hr hg univ χ (mem_univ _) χ' (mem_univ _) hc (pure χ₁) (pure χ₀)
    (isDist_pure _) (isDist_pure _) (dominates_pure hm) (pure_ne hne) σ σ' e e'
  rw [h1.2 σ e, h0.2 σ' e'] at this
  exact hR this

/-! ## The examples -/

/- What a theorem about one example says: for distribution "all choose χ₀" there is exactly one
linear equilibrium, and in it the value of moving from χ' to χ is g. -/
def Gain (A : Matrix (Fin n) (Fin k) ℝ) (B : Matrix (Fin n) (Fin l) ℝ) (r : ℝ)
    (χ₀ χ χ' : Choice n) (g : ℝ) : Prop :=
  (∃! σ, Equilibrium A B r (pure χ₀) σ) ∧
    ∀ σ, Equilibrium A B r (pure χ₀) σ → value A B r (pure χ₀) σ χ χ' = g

/- Two signals: it suffices to give the equilibrium weights w₀ of the others and the best-response
weights w and w' of the agent's two choices. -/
lemma gain_two (A : Matrix (Fin 2) (Fin k) ℝ) (B : Matrix (Fin 2) (Fin l) ℝ)
    (hF : FullRowRank A B) (r : ℝ) (hr : r < 1) (χ₀ χ χ' : Choice 2) (w₀ w w' : Fin 2 → ℝ)
    (g : ℝ) (ha : Admissible χ₀ w₀)
    (he : ∀ j, χ₀ j = true → ∑ m, w₀ m * G A B j m = hv A r w₀ j)
    (huniq : ∀ v : Fin 2 → ℝ, Admissible χ₀ v →
      (∀ j, χ₀ j = true → ∑ m, v m * G A B j m = hv A r v j) → v = w₀)
    (hbr : ∀ v : Fin 2 → ℝ, Admissible χ v →
      (∀ j, χ j = true → ∑ m, v m * G A B j m = hv A r w₀ j) → v = w)
    (hbr' : ∀ v : Fin 2 → ℝ, Admissible χ' v →
      (∀ j, χ' j = true → ∑ m, v m * G A B j m = hv A r w₀ j) → v = w')
    (hg : (∑ j, w j * hv A r w₀ j - ∑ j, w' j * hv A r w₀ j) / (1 - r) ^ 2 = g) :
    Gain A B r χ₀ χ χ' g := by
  refine ⟨existsUnique_pure A B hF hr χ₀ w₀ ha ((orth_iff_eqs A B _ _ _ _).2 he), fun σ hσ => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := value_pure A B hr hσ χ χ'
  have e0 := huniq _ h1 h2
  rw [e0] at h3 h4
  rw [h4, hbr _ (h3 χ).1 (h3 χ).2, hbr' _ (h3 χ').1 (h3 χ').2]
  exact hg

/- Choices over two signals: {} , {1}, {2}, {1,2}. -/
def c0 : Choice 2 := ![false, false]
def c1 : Choice 2 := ![true, false]
def c2 : Choice 2 := ![false, true]
def c12 : Choice 2 := ![true, true]

lemma c1_lt : c1 < c12 := by
  refine lt_of_le_of_ne (fun j => ?_) (fun h => by simpa [c1, c12] using congrFun h 1)
  fin_cases j <;> simp [c1, c12]
lemma c2_lt : c2 < c12 := by
  refine lt_of_le_of_ne (fun j => ?_) (fun h => by simpa [c2, c12] using congrFun h 0)
  fin_cases j <;> simp [c2, c12]
lemma c0_lt : c0 < c2 := by
  refine lt_of_le_of_ne (fun j => ?_) (fun h => by simpa [c0, c2] using congrFun h 1)
  fin_cases j <;> simp [c0, c2]
lemma c0_lt1 : c0 < c1 := by
  refine lt_of_le_of_ne (fun j => ?_) (fun h => by simpa [c0, c1] using congrFun h 0)
  fin_cases j <;> simp [c0, c1]

/- The three signal structures: examples 1, 2 and 3 below. -/
def A1 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
def B1 : Matrix (Fin 2) (Fin 0) ℝ := 0

def A2 : Matrix (Fin 2) (Fin 1) ℝ := !![1; -2]
def B2 : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

def A3 : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
def B3 : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

/- Solving the normal equations for each of the four choices of two signals. -/
syntax "solve2" : tactic
macro_rules
  | `(tactic| solve2) => `(tactic|
      (intro v ha he
       simp only [Admissible, Fin.forall_fin_two, c0, c1, c2, c12, Matrix.cons_val_zero,
         Matrix.cons_val_one, Matrix.cons_val_fin_one, Bool.true_eq_false, Bool.false_eq_true,
         false_implies, true_implies, forall_const, and_true, true_and] at ha he
       norm_num [G, Kc, hv, A1, A2, A3, B1, B2, B3, Fin.sum_univ_two, Fin.sum_univ_one] at he
       funext j
       fin_cases j <;> simp <;> (try casesm* _ ∧ _) <;> (try simp only [*] at *) <;> linarith))

syntax "check2" : tactic
macro_rules
  | `(tactic| check2) => `(tactic|
      ((try simp only [Admissible, Fin.forall_fin_two, c0, c1, c2, c12, Matrix.cons_val_zero,
         Matrix.cons_val_one, Matrix.cons_val_fin_one, Bool.true_eq_false, Bool.false_eq_true,
         false_implies, true_implies, forall_const, and_true, true_and]) <;>
       (try norm_num [G, Kc, hv, A1, A2, A3, B1, B2, B3, Fin.sum_univ_two, Fin.sum_univ_one])))

/-! ### Example 1: two public signals z_j = s + u_j -/

lemma full1 : FullRowRank A1 B1 := by
  rw [FullRowRank, Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrFun hg (Sum.inl 0)
  have h1 := congrFun hg (Sum.inl 1)
  simp [Fin.sum_univ_two, Matrix.row, Matrix.fromCols, A1] at h0 h1
  intro i; fin_cases i <;> assumption

/- r = 1/2, others from {2} to {1,2}, agent from {1} to {1,2}: 25/24, then 2/3. -/
theorem ex1_pos_before : Gain A1 B1 (1/2) c2 c12 c1 (25/24) := by
  refine gain_two A1 B1 full1 _ (by norm_num) _ _ _ ![0, 1/2] ![1/6, 5/12] ![3/8, 0] _
    ?_ ?_ ?_ ?_ ?_ ?_
  · check2
  · check2
  · solve2
  · solve2
  · solve2
  · check2

theorem ex1_pos_after : Gain A1 B1 (1/2) c12 c12 c1 (2/3) := by
  refine gain_two A1 B1 full1 _ (by norm_num) _ _ _ ![1/3, 1/3] ![1/3, 1/3] ![1/2, 0] _
    ?_ ?_ ?_ ?_ ?_ ?_
  · check2
  · check2
  · solve2
  · solve2
  · solve2
  · check2

/- r = -1/2: 1/24, then 2/27. -/
theorem ex1_neg_before : Gain A1 B1 (-1/2) c2 c12 c1 (1/24) := by
  refine gain_two A1 B1 full1 _ (by norm_num) _ _ _ ![0, 1/2] ![1/2, 1/4] ![5/8, 0] _
    ?_ ?_ ?_ ?_ ?_ ?_
  · check2
  · check2
  · solve2
  · solve2
  · solve2
  · check2

theorem ex1_neg_after : Gain A1 B1 (-1/2) c12 c12 c1 (2/27) := by
  refine gain_two A1 B1 full1 _ (by norm_num) _ _ _ ![1/3, 1/3] ![1/3, 1/3] ![1/2, 0] _
    ?_ ?_ ?_ ?_ ?_ ?_
  · check2
  · check2
  · solve2
  · solve2
  · solve2
  · check2

/-! ### Example 2: z1 = s + u, z2 = s - 2u + v -/

lemma full2 : FullRowRank A2 B2 := by
  rw [FullRowRank, Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrFun hg (Sum.inl 0)
  have h1 := congrFun hg (Sum.inr 0)
  simp [Fin.sum_univ_two, Matrix.row, Matrix.fromCols, A2, B2] at h0 h1
  intro i; fin_cases i <;> simp <;> linarith

theorem ex2_pos_before : Gain A2 B2 (1/2) c0 c2 c0 (1/6) := by
  refine gain_two A2 B2 full2 _ (by norm_num) _ _ _ ![0, 0] ![0, 1/12] ![0, 0] _
    ?_ ?_ ?_ ?_ ?_ ?_
  · check2
  · check2
  · solve2
  · solve2
  · solve2
  · check2

theorem ex2_pos_after : Gain A2 B2 (1/2) c1 c2 c0 (1/24) := by
  refine gain_two A2 B2 full2 _ (by norm_num) _ _ _ ![1/2, 0] ![0, 1/24] ![0, 0] _
    ?_ ?_ ?_ ?_ ?_ ?_
  · check2
  · check2
  · solve2
  · solve2
  · solve2
  · check2

theorem ex2_neg_before : Gain A2 B2 (-1/2) c0 c2 c0 (1/6) := by
  refine gain_two A2 B2 full2 _ (by norm_num) _ _ _ ![0, 0] ![0, 1/4] ![0, 0] _
    ?_ ?_ ?_ ?_ ?_ ?_
  · check2
  · check2
  · solve2
  · solve2
  · solve2
  · check2

theorem ex2_neg_after : Gain A2 B2 (-1/2) c1 c2 c0 (49/216) := by
  refine gain_two A2 B2 full2 _ (by norm_num) _ _ _ ![1/2, 0] ![0, 7/24] ![0, 0] _
    ?_ ?_ ?_ ?_ ?_ ?_
  · check2
  · check2
  · solve2
  · solve2
  · solve2
  · check2

/-! ### Example 3: z1 = s + u public, z2 = s + v private -/

lemma full3 : FullRowRank A3 B3 := by
  rw [FullRowRank, Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrFun hg (Sum.inl 0)
  have h1 := congrFun hg (Sum.inr 0)
  simp [Fin.sum_univ_two, Matrix.row, Matrix.fromCols, A3, B3] at h0 h1
  intro i; fin_cases i <;> assumption

theorem ex3_pos_before : Gain A3 B3 (1/2) c1 c12 c2 (25/24) := by
  refine gain_two A3 B3 full3 _ (by norm_num) _ _ _ ![1/2, 0] ![5/12, 1/6] ![0, 3/8] _
    ?_ ?_ ?_ ?_ ?_ ?_
  · check2
  · check2
  · solve2
  · solve2
  · solve2
  · check2

theorem ex3_pos_after : Gain A3 B3 (1/2) c12 c12 c2 (24/25) := by
  refine gain_two A3 B3 full3 _ (by norm_num) _ _ _ ![2/5, 1/5] ![2/5, 1/5] ![0, 2/5] _
    ?_ ?_ ?_ ?_ ?_ ?_
  · check2
  · check2
  · solve2
  · solve2
  · solve2
  · check2

/-! ## Proposition 1 is false as stated -/

theorem prop1_complements_weak_false : ¬ Prop1ComplementsWeak :=
  not_claim A1 B1 full1 (1/2) (by norm_num) (by norm_num) c1_lt c2_lt.le c2_lt.ne
    ex1_pos_before ex1_pos_after (by norm_num)

theorem prop1_substitutes_weak_false : ¬ Prop1SubstitutesWeak :=
  not_claim A1 B1 full1 (-1/2) (by norm_num) (by norm_num) c1_lt c2_lt.le c2_lt.ne
    ex1_neg_before ex1_neg_after (by norm_num)

theorem prop1_complements_false : ¬ Prop1Complements := fun h =>
  prop1_complements_weak_false fun n k l A B hF r hr hg Υ χ h1 χ' h2 hc μ μ' d d' dom ne σ σ' e e' =>
    le_of_lt (h n k l A B hF r hr hg Υ χ h1 χ' h2 hc μ μ' d d' dom ne σ σ' e e')

theorem prop1_substitutes_false : ¬ Prop1Substitutes := fun h =>
  prop1_substitutes_weak_false fun n k l A B hF r hr hg Υ χ h1 χ' h2 hc μ μ' d d' dom ne σ σ' e e' =>
    le_of_lt (h n k l A B hF r hr hg Υ χ h1 χ' h2 hc μ μ' d d' dom ne σ σ' e e')

/- The second example (the claim's) refutes both parts as well, with an agent holding nothing. -/
theorem prop1_false_by_example2 : ¬ Prop1ComplementsWeak ∧ ¬ Prop1SubstitutesWeak :=
  ⟨not_claim A2 B2 full2 (1/2) (by norm_num) (by norm_num) c0_lt c0_lt1.le c0_lt1.ne
      ex2_pos_before ex2_pos_after (by norm_num),
    not_claim A2 B2 full2 (-1/2) (by norm_num) (by norm_num) c0_lt c0_lt1.le c0_lt1.ne
      ex2_neg_before ex2_neg_after (by norm_num)⟩

/-! ## The true version: the others are distributed over the agent's own two choices -/

section repair

variable (A : Matrix (Fin n) (Fin k) ℝ) (B : Matrix (Fin n) (Fin l) ℝ)

lemma two_sum {χ χ' : Choice n} (hne : χ' ≠ χ) {μ : Choice n → ℝ} (hμ : IsDist {χ', χ} μ)
    {M : Type*} [AddCommMonoid M] [Module ℝ M] (f : Choice n → M) :
    ∑ ψ, μ ψ • f ψ = μ χ' • f χ' + μ χ • f χ := by
  rw [← sum_subset (subset_univ {χ', χ}), sum_pair hne]
  intro ψ _ h
  rw [hμ.outside ψ h, zero_smul]

set_option maxHeartbeats 1000000 in
theorem value_monotone {r : ℝ} (hr : r < 1) {χ χ' : Choice n} (hc : χ' < χ)
    {μ μ' : Choice n → ℝ} (hμ : IsDist {χ', χ} μ) (hμ' : IsDist {χ', χ} μ')
    (hd : Dominates μ μ') {σ σ' : Choice n → Fin n → ℝ}
    (e : Equilibrium A B r μ σ) (e' : Equilibrium A B r μ' σ') :
    0 ≤ r * (value A B r μ σ χ χ' - value A B r μ' σ' χ χ') := by
  classical
  have hne : χ' ≠ χ := hc.ne
  have sum1 : ∀ ν : Choice n → ℝ, IsDist {χ', χ} ν → ν χ' = 1 - ν χ := by
    intro ν hν
    have := two_sum hne hν (fun _ => (1 : ℝ))
    simp [hν.sum_one] at this
    linarith
  -- the share of the more informative choice is larger under μ
  have hshare : μ' χ ≤ μ χ := by
    have := hd (Set.Ici χ) (IsUpperSet.Ici χ)
    have key : ∀ ν : Choice n → ℝ, IsDist {χ', χ} ν →
        ∑ ψ ∈ univ.filter (· ∈ Set.Ici χ), ν ψ = ν χ := by
      intro ν hν
      refine sum_eq_single χ (fun ψ hψ h => hν.outside ψ ?_) (fun h => absurd (by simp) h)
      simp only [mem_insert, mem_singleton, not_or]
      refine ⟨?_, h⟩
      rintro rfl
      simp only [mem_filter, mem_univ, true_and, Set.mem_Ici] at hψ
      exact absurd (lt_of_lt_of_le hc hψ) (lt_irrefl _)
    rw [← key _ hμ, ← key _ hμ']
    convert this
  set l2 := μ χ with hl2
  set l1 := μ' χ with hl1
  have l1nn : 0 ≤ l1 := hμ'.nonneg χ
  have l1le : l1 ≤ 1 := by have := hμ'.nonneg χ'; rw [sum1 _ hμ', ← hl1] at this; linarith
  have E := fun ψ => (bestResponse_iff A B hr _ _ _).1 (e ψ)
  have E' := fun ψ => (bestResponse_iff A B hr _ _ _).1 (e' ψ)
  set t := target r (avgPrice A B μ σ) with ht
  set t' := target r (avgPrice A B μ' σ') with ht'
  set p := price A B (σ χ) with hp
  set p0 := price A B (σ χ') with hp0
  set p' := price A B (σ' χ) with hp'
  set p0' := price A B (σ' χ') with hp0'
  have mp : p ∈ V A B χ := price_mem_V A B (E χ).1
  have mp' : p' ∈ V A B χ := price_mem_V A B (E' χ).1
  have mp0 : p0 ∈ V A B χ' := price_mem_V A B (E χ').1
  have mp0' : p0' ∈ V A B χ' := price_mem_V A B (E' χ').1
  have up : V A B χ' ≤ V A B χ := V_mono A B hc.le
  have O : ∀ x ∈ V A B χ, ⟪x, p - t⟫_ℝ = 0 := (orth_iff_V A B _ _ _).1 (E χ).2
  have O' : ∀ x ∈ V A B χ, ⟪x, p' - t'⟫_ℝ = 0 := (orth_iff_V A B _ _ _).1 (E' χ).2
  have P : ∀ x ∈ V A B χ', ⟪x, p0 - t⟫_ℝ = 0 := (orth_iff_V A B _ _ _).1 (E χ').2
  have P' : ∀ x ∈ V A B χ', ⟪x, p0' - t'⟫_ℝ = 0 := (orth_iff_V A B _ _ _).1 (E' χ').2
  -- the parts of the price that come from the extra signals
  set q := p - p0 with hq
  set q' := p' - p0' with hq'
  have mq : q ∈ V A B χ := sub_mem mp (up mp0)
  have mq' : q' ∈ V A B χ := sub_mem mp' (up mp0')
  have q0 : ∀ x ∈ V A B χ', ⟪x, q⟫_ℝ = 0 := by
    intro x hx
    have : q = (p - t) - (p0 - t) := by rw [hq]; abel
    rw [this, inner_sub_right, O x (up hx), P x hx, sub_zero]
  have q0' : ∀ x ∈ V A B χ', ⟪x, q'⟫_ℝ = 0 := by
    intro x hx
    have : q' = (p' - t') - (p0' - t') := by rw [hq']; abel
    rw [this, inner_sub_right, O' x (up hx), P' x hx, sub_zero]
  set D := t - t' with hD
  set dp0 := p0 - p0' with hdp0
  set dq := q - q' with hdq
  have mdp0 : dp0 ∈ V A B χ' := sub_mem mp0 mp0'
  have mdq : dq ∈ V A B χ := sub_mem mq mq'
  have mdp : dp0 + dq ∈ V A B χ := add_mem (up mdp0) mdq
  have orthq : ⟪dp0, dq⟫_ℝ = 0 := by rw [hdq, inner_sub_right, q0 _ mdp0, q0' _ mdp0, sub_zero]
  -- dp0 + dq is the projection of D
  have proj : ∀ x ∈ V A B χ, ⟪x, D⟫_ℝ = ⟪x, dp0 + dq⟫_ℝ := by
    intro x hx
    have h1 : D - (dp0 + dq) = (p' - t') - (p - t) := by rw [hD, hdp0, hdq, hq, hq']; abel
    have h2 : ⟪x, D - (dp0 + dq)⟫_ℝ = 0 := by
      rw [h1, inner_sub_right, O x hx, O' x hx, sub_zero]
    rw [inner_sub_right] at h2
    linarith
  have proj0 : ∀ x ∈ V A B χ', ⟪x, D⟫_ℝ = ⟪x, dp0⟫_ℝ := by
    intro x hx
    have h1 : D - dp0 = (p0' - t') - (p0 - t) := by rw [hD, hdp0]; abel
    have h2 : ⟪x, D - dp0⟫_ℝ = 0 := by rw [h1, inner_sub_right, P x hx, P' x hx, sub_zero]
    rw [inner_sub_right] at h2
    linarith
  have a1 : ⟪D, dp0⟫_ℝ = ‖dp0‖ ^ 2 := by
    rw [real_inner_comm, proj0 _ mdp0, real_inner_self_eq_norm_sq]
  have a2 : ⟪D, dq⟫_ℝ = ‖dq‖ ^ 2 := by
    rw [real_inner_comm, proj _ mdq, inner_add_right, real_inner_comm dp0, orthq, zero_add,
      real_inner_self_eq_norm_sq]
  have bessel : ‖dp0‖ ^ 2 + ‖dq‖ ^ 2 ≤ ‖D‖ ^ 2 := by
    have h1 := proj _ mdp
    rw [real_inner_self_eq_norm_sq, inner_add_left, real_inner_comm D, real_inner_comm D, a1,
      a2] at h1
    have h2 := norm_sub_sq_real D (dp0 + dq)
    rw [inner_add_right, a1, a2, ← h1] at h2
    nlinarith [sq_nonneg ‖D - (dp0 + dq)‖]
  have cross : ∀ y ∈ V A B χ, (∀ x ∈ V A B χ', ⟪x, y⟫_ℝ = 0) → ⟪D, y⟫_ℝ = ⟪y, dq⟫_ℝ := by
    intro y hy hy0
    rw [real_inner_comm, proj _ hy, inner_add_right, real_inner_comm dp0, hy0 _ mdp0, zero_add]
  -- the change of the target comes from the change of the average price
  have cD : common D = D := by
    simp only [hD, ht, ht', target, avgPrice, two_sum hne hμ, two_sum hne hμ', common_sub,
      common_add, common_smul, common_state]
    have cc : ∀ x : H k l, common (common x) = common x := by
      intro x; ext i; rcases i with i | i <;> simp [common]
    simp only [cc]
  have pairD : ∀ y : H k l, ⟪D, common y⟫_ℝ = ⟪D, y⟫_ℝ := by
    intro y; rw [← inner_common_comm, cD]
  have dform : D = r • common (dp0 + l1 • dq + (l2 - l1) • q) ∧
      D = r • common (dp0 + l2 • dq + (l2 - l1) • q') := by
    have m1 : μ χ' = 1 - l2 := sum1 _ hμ
    have m2 : μ' χ' = 1 - l1 := sum1 _ hμ'
    constructor
    · simp only [hD, ht, ht', target, avgPrice, two_sum hne hμ, two_sum hne hμ', m1, m2, ← hl1,
        ← hl2, ← hp, ← hp0, ← hp', ← hp0', hdp0, hdq, hq, hq', common_sub, common_add,
        common_smul]
      module
    · simp only [hD, ht, ht', target, avgPrice, two_sum hne hμ, two_sum hne hμ', m1, m2, ← hl1,
        ← hl2, ← hp, ← hp0, ← hp', ← hp0', hdp0, hdq, hq, hq', common_sub, common_add,
        common_smul]
      module
  have main : ∀ (lam : ℝ) (y : H k l), 0 ≤ lam → lam ≤ 1 → y ∈ V A B χ →
      (∀ x ∈ V A B χ', ⟪x, y⟫_ℝ = 0) → D = r • common (dp0 + lam • dq + (l2 - l1) • y) →
      0 ≤ r * (l2 - l1) * ⟪y, dq⟫_ℝ := by
    intro lam y h0 h1 hy hy0 hf
    have h2 : ⟪D, D⟫_ℝ = r * (‖dp0‖ ^ 2 + lam * ‖dq‖ ^ 2 + (l2 - l1) * ⟪y, dq⟫_ℝ) := by
      refine (congrArg (fun z => ⟪D, z⟫_ℝ) hf).trans ?_
      rw [real_inner_smul_right, pairD, inner_add_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, a1, a2, cross y hy hy0]
    rw [real_inner_self_eq_norm_sq] at h2
    have h3 : r * (‖dp0‖ ^ 2 + lam * ‖dq‖ ^ 2) ≤ ‖D‖ ^ 2 := by
      have s0 : 0 ≤ ‖dp0‖ ^ 2 + lam * ‖dq‖ ^ 2 := by positivity
      have s1 : ‖dp0‖ ^ 2 + lam * ‖dq‖ ^ 2 ≤ ‖D‖ ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.2 h1) (sq_nonneg ‖dq‖)]
      rcases le_or_gt 0 r with h | h
      · have := mul_le_mul_of_nonneg_right hr.le s0
        linarith
      · have := mul_nonpos_of_nonpos_of_nonneg h.le s0
        nlinarith [sq_nonneg ‖D‖]
    nlinarith
  have i1 := main l1 q l1nn l1le mq q0 dform.1
  have i2 := main l2 q' (hμ.nonneg χ) (by
    have := hμ.nonneg χ'; rw [sum1 _ hμ, ← hl2] at this; linarith) mq' q0' dform.2
  -- conclude
  have nq : ‖q‖ ^ 2 = ‖p‖ ^ 2 - ‖p0‖ ^ 2 := by
    have h1 : ⟪p0, q⟫_ℝ = 0 := q0 _ mp0
    have h2 := norm_add_sq_real p0 q
    rw [h1, show p0 + q = p by rw [hq]; abel] at h2
    linarith
  have nq' : ‖q'‖ ^ 2 = ‖p'‖ ^ 2 - ‖p0'‖ ^ 2 := by
    have h1 : ⟪p0', q'⟫_ℝ = 0 := q0' _ mp0'
    have h2 := norm_add_sq_real p0' q'
    rw [h1, show p0' + q' = p' by rw [hq']; abel] at h2
    linarith
  have sq : ⟪q, dq⟫_ℝ + ⟪q', dq⟫_ℝ = ‖q‖ ^ 2 - ‖q'‖ ^ 2 := by
    have gen : ∀ x y : H k l, ⟪x, x - y⟫_ℝ + ⟪y, x - y⟫_ℝ = ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
      intro x y
      rw [inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm x y]
      ring
    exact gen q q'
  rw [value_eq A B hr e, value_eq A B hr e', ← hp, ← hp0, ← hp', ← hp0', ← nq, ← nq',
    ← sub_div, mul_div_assoc']
  refine div_nonneg ?_ (sq_nonneg _)
  rcases hshare.lt_or_eq with h | h
  · have : 0 ≤ (l2 - l1) * (r * (‖q‖ ^ 2 - ‖q'‖ ^ 2)) := by rw [← sq]; linarith
    exact (mul_nonneg_iff_of_pos_left (sub_pos.2 h)).1 this
  · have hz : D = r • common (dp0 + l1 • dq) := by
      have := dform.1
      rwa [h, sub_self, zero_smul, add_zero, ← h] at this
    have h2 : ⟪D, D⟫_ℝ = r * (‖dp0‖ ^ 2 + l1 * ‖dq‖ ^ 2) := by
      refine (congrArg (fun z => ⟪D, z⟫_ℝ) hz).trans ?_
      rw [real_inner_smul_right, pairD, inner_add_right, real_inner_smul_right, a1, a2]
    rw [real_inner_self_eq_norm_sq] at h2
    have s1 : ‖dp0‖ ^ 2 + l1 * ‖dq‖ ^ 2 ≤ ‖D‖ ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 l1le) (sq_nonneg ‖dq‖)]
    have s0 : 0 ≤ ‖dp0‖ ^ 2 + l1 * ‖dq‖ ^ 2 := by positivity
    have D0 : ‖D‖ ^ 2 = 0 := by
      refine le_antisymm ?_ (sq_nonneg _)
      rcases le_or_gt 0 r with h | h
      · have := mul_le_mul_of_nonneg_left s1 h
        by_contra hc
        have : 0 < (1 - r) * ‖D‖ ^ 2 := mul_pos (by linarith) (lt_of_not_ge hc)
        linarith
      · have := mul_nonpos_of_nonpos_of_nonneg h.le s0
        linarith
    have dq0 : dq = 0 := by
      have : ‖dq‖ ^ 2 = 0 :=
        le_antisymm (by nlinarith [sq_nonneg ‖dp0‖]) (sq_nonneg _)
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    have : q = q' := sub_eq_zero.1 dq0
    rw [this, sub_self, mul_zero]

theorem complements_two_choices {r : ℝ} (hr : r < 1) (hr0 : 0 < r) {χ χ' : Choice n}
    (hc : χ' < χ) {μ μ' : Choice n → ℝ} (hμ : IsDist {χ', χ} μ) (hμ' : IsDist {χ', χ} μ')
    (hd : Dominates μ μ') {σ σ' : Choice n → Fin n → ℝ}
    (e : Equilibrium A B r μ σ) (e' : Equilibrium A B r μ' σ') :
    value A B r μ' σ' χ χ' ≤ value A B r μ σ χ χ' := by
  have := value_monotone A B hr hc hμ hμ' hd e e'
  exact sub_nonneg.1 ((mul_nonneg_iff_of_pos_left hr0).1 this)

theorem substitutes_two_choices {r : ℝ} (hr0 : r < 0) {χ χ' : Choice n}
    (hc : χ' < χ) {μ μ' : Choice n → ℝ} (hμ : IsDist {χ', χ} μ) (hμ' : IsDist {χ', χ} μ')
    (hd : Dominates μ μ') {σ σ' : Choice n → Fin n → ℝ}
    (e : Equilibrium A B r μ σ) (e' : Equilibrium A B r μ' σ') :
    value A B r μ σ χ χ' ≤ value A B r μ' σ' χ χ' := by
  have := value_monotone A B (by linarith) hc hμ hμ' hd e e'
  by_contra h
  have := mul_neg_of_neg_of_pos hr0 (sub_pos.2 (lt_of_not_ge h))
  linarith

end repair

/-! ## Optimality among all measurable rules

The shocks are now actual random variables: ω is drawn from the standard Gaussian measure on
`H k l` and the variable with coefficient vector x is ω ↦ ⟪x, ω⟫. -/

section measurable

variable (A : Matrix (Fin n) (Fin k) ℝ) (B : Matrix (Fin n) (Fin l) ℝ)

lemma integral_rv (x : H k l) : ∫ ω, ⟪x, ω⟫_ℝ ∂stdGaussian (H k l) = 0 := by
  have h := (innerSL ℝ x).integral_comp_comm (μ := stdGaussian (H k l)) (φ := fun ω => ω)
    IsGaussian.integrable_id
  simpa [integral_id_stdGaussian] using h

lemma memLp_rv (x : H k l) : MemLp (fun ω => ⟪x, ω⟫_ℝ) 2 (stdGaussian (H k l)) :=
  (innerSL ℝ x).comp_memLp' IsGaussian.memLp_two_id

/- The second moment of the variable with coefficient vector x is ‖x‖². -/
lemma integral_rv_sq (x : H k l) : ∫ ω, ⟪x, ω⟫_ℝ ^ 2 ∂stdGaussian (H k l) = ‖x‖ ^ 2 := by
  have h := variance_dual_stdGaussian (innerSL ℝ x)
  rw [innerSL_apply_norm] at h
  rw [← h]
  exact (variance_of_integral_eq_zero (memLp_rv x).aestronglyMeasurable.aemeasurable
    (integral_rv x)).symm

/- What an agent with choice χ observes: the realisations of its signals (0 for the others). -/
def observed (χ : Choice n) (ω : H k l) (j : Fin n) : ℝ :=
  if χ j then ⟪signal A B j, ω⟫_ℝ else 0

/- A linear best response has the smallest expected loss among all measurable rules of the observed
signals with finite second moment: it is the conditional expectation of the target. -/
theorem linear_optimal_among_measurable {r : ℝ} (hr : r < 1) (t : H k l) (χ : Choice n)
    (w : Fin n → ℝ) (hw : BestResponse A B r t χ w) (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
    (hf2 : MemLp (fun ω => f (observed A B χ ω)) 2 (stdGaussian (H k l))) :
    (∫ ω, (⟪price A B w, ω⟫_ℝ - ⟪t, ω⟫_ℝ) ^ 2 ∂stdGaussian (H k l)) / (1 - r) ^ 2
        = loss A B r t w ∧
    loss A B r t w ≤
      (∫ ω, (f (observed A B χ ω) - ⟪t, ω⟫_ℝ) ^ 2 ∂stdGaussian (H k l)) / (1 - r) ^ 2 := by
  obtain ⟨ha, ho⟩ := (bestResponse_iff A B hr _ _ _).1 hw
  set e := price A B w - t with he
  have hsub : ∀ ω, ⟪price A B w, ω⟫_ℝ - ⟪t, ω⟫_ℝ = ⟪e, ω⟫_ℝ := fun ω => by
    rw [he, inner_sub_left]
  have first : ∫ ω, (⟪price A B w, ω⟫_ℝ - ⟪t, ω⟫_ℝ) ^ 2 ∂stdGaussian (H k l) = ‖e‖ ^ 2 := by
    simp only [hsub]; exact integral_rv_sq e
  refine ⟨by rw [first]; rfl, div_le_div_of_nonneg_right ?_ (sq_nonneg _)⟩
  change ‖e‖ ^ 2 ≤ _
  let z : Fin n → H k l := fun j => if χ j then signal A B j else 0
  have hz : ∀ ω j, ⟪z j, ω⟫_ℝ = observed A B χ ω j := by
    intro ω j; simp only [z, observed]; split_ifs <;> simp
  -- the error of the linear rule is independent of the observed signals
  have joint : HasGaussianLaw (fun ω : H k l => (fun _ : Unit => ⟪e, ω⟫_ℝ, fun j => ⟪z j, ω⟫_ℝ))
      (stdGaussian (H k l)) :=
    (IsGaussian.hasGaussianLaw_id (μ := stdGaussian (H k l))).map_fun
      ((ContinuousLinearMap.pi fun _ : Unit => innerSL ℝ e).prod
        (ContinuousLinearMap.pi fun j => innerSL ℝ (z j)))
  have cov0 : ∀ j, cov[fun ω => ⟪e, ω⟫_ℝ, fun ω => ⟪z j, ω⟫_ℝ; stdGaussian (H k l)] = 0 := by
    intro j
    rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
      innerSL_apply_apply]
    simp only [z]
    split_ifs with h
    · rw [real_inner_comm]; exact ho j h
    · simp
  have ind := joint.indepFun_of_covariance_eval (X := fun (_ : Unit) ω => ⟪e, ω⟫_ℝ)
    (Y := fun j ω => ⟪z j, ω⟫_ℝ) (fun _ j => cov0 j)
  simp only [hz] at ind
  set g : (Fin n → ℝ) → ℝ := fun y => f y - ∑ j, w j * y j with hg
  have gm : Measurable g := by rw [hg]; fun_prop
  have lin : ∀ ω, ∑ j, w j * observed A B χ ω j = ⟪price A B w, ω⟫_ℝ := by
    intro ω
    rw [price, sum_inner]
    refine sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left]
    cases hj : χ j
    · simp [ha j hj]
    · simp [observed, hj]
  have g2 : MemLp (fun ω => g (observed A B χ ω)) 2 (stdGaussian (H k l)) := by
    simp only [hg, lin]
    exact hf2.sub (memLp_rv _)
  have ind' : IndepFun (fun ω => g (observed A B χ ω)) (fun ω => ⟪e, ω⟫_ℝ)
      (stdGaussian (H k l)) :=
    (ind.symm).comp gm (measurable_pi_apply ())
  have cross : ∫ ω, g (observed A B χ ω) * ⟪e, ω⟫_ℝ ∂stdGaussian (H k l) = 0 := by
    rw [ind'.integral_fun_mul_eq_mul_integral g2.aestronglyMeasurable
      (memLp_rv e).aestronglyMeasurable, integral_rv, mul_zero]
  have split : ∀ ω, (f (observed A B χ ω) - ⟪t, ω⟫_ℝ) ^ 2 =
      g (observed A B χ ω) ^ 2 + 2 * (g (observed A B χ ω) * ⟪e, ω⟫_ℝ) + ⟪e, ω⟫_ℝ ^ 2 := by
    intro ω
    simp only [hg, lin, ← hsub]
    ring
  have i1 : Integrable (fun ω => g (observed A B χ ω) ^ 2) (stdGaussian (H k l)) :=
    g2.integrable_sq
  have i2 : Integrable (fun ω => 2 * (g (observed A B χ ω) * ⟪e, ω⟫_ℝ))
      (stdGaussian (H k l)) := (g2.integrable_mul (memLp_rv e)).const_mul 2
  have i3 : Integrable (fun ω => ⟪e, ω⟫_ℝ ^ 2) (stdGaussian (H k l)) := (memLp_rv e).integrable_sq
  have i12 : Integrable (fun ω => g (observed A B χ ω) ^ 2 +
      2 * (g (observed A B χ ω) * ⟪e, ω⟫_ℝ)) (stdGaussian (H k l)) := i1.add i2
  simp only [split]
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, cross,
    integral_rv_sq]
  have : 0 ≤ ∫ ω, g (observed A B χ ω) ^ 2 ∂stdGaussian (H k l) :=
    integral_nonneg fun ω => sq_nonneg _
  linarith

end measurable

end HV1

#print axioms HV1.bestResponse_iff
#print axioms HV1.equilibrium_unique
#print axioms HV1.existsUnique_pure
#print axioms HV1.ex1_pos_before
#print axioms HV1.ex1_pos_after
#print axioms HV1.ex1_neg_before
#print axioms HV1.ex1_neg_after
#print axioms HV1.ex2_pos_before
#print axioms HV1.ex2_pos_after
#print axioms HV1.ex2_neg_before
#print axioms HV1.ex2_neg_after
#print axioms HV1.ex3_pos_before
#print axioms HV1.ex3_pos_after
#print axioms HV1.prop1_complements_false
#print axioms HV1.prop1_substitutes_false
#print axioms HV1.prop1_complements_weak_false
#print axioms HV1.prop1_substitutes_weak_false
#print axioms HV1.prop1_false_by_example2
#print axioms HV1.value_monotone
#print axioms HV1.complements_two_choices
#print axioms HV1.substitutes_two_choices
#print axioms HV1.linear_optimal_among_measurable
