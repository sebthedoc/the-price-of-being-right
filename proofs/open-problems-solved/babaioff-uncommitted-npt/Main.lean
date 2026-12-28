import Mathlib

/-!
# BKL (arXiv:1204.5519v1), Example 5.3: no positive transfers, uncommitted buyers

Sections:
1. Protocols of Definitions 2.1-2.4 (printed pages 6-8), Example 5.3 (pp. 18-19).
2. Analytic certificate (reused from an earlier partial formalisation,
   parts 2 and 2b, copied with unused results removed or kept unchanged).
3. Strict payment step and the invariant on points `(a, b, g, y, z)`.
4. Reduced trees: upper bound, strict.
5. Reduction from general protocols (Theorem 2.6, p. 9 and p. 22, extended to quitting).
6. Lower bound: ladder protocols.
7. Bounded height: compactness and Carathéodory.
8. Main statements.
-/

namespace BKL53

/-! ## 1. Context and protocols -/

/-- Joint law `μ(θ, ω)`: 3/10 on the diagonal, 2/10 off it. -/
noncomputable def mu (θ ω : Fin 2) : ℝ := if θ = ω then 3 / 10 else 2 / 10

/-- Buyer utility: action 0 pays `ω`, action 1 pays `1 - 9ω`. It does not depend on `θ`. -/
noncomputable def util (_θ ω a : Fin 2) : ℝ := if a = 0 then (ω.val : ℝ) else 1 - 9 * (ω.val : ℝ)

/-- A weight vector: `w ω` is the probability that the seller's moves so far have the observed
outcome when the state is `ω`. -/
abbrev W := Fin 2 → ℝ

/-- Value of stopping now and choosing the best action, weighted by `μ(θ, ·) w`. -/
noncomputable def act (θ : Fin 2) (w : W) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a : Fin 2 => ∑ ω, mu θ ω * w ω * util θ ω a)

/-- Probability that the type is `θ` and the node is reached by the seller's moves. -/
noncomputable def mass (θ : Fin 2) (w : W) : ℝ := ∑ ω, mu θ ω * w ω

/-- Definition 2.1: finite trees with seller, buyer and transfer nodes. `ψ ω i` is the probability
that the seller moves to child `i` in state `ω`; `t` is paid by the buyer to the seller. -/
inductive Protocol : Type
  | leaf : Protocol
  | seller (n : ℕ) (ψ : Fin 2 → Fin n → ℝ) (child : Fin n → Protocol) : Protocol
  | buyer (n : ℕ) (child : Fin n → Protocol) : Protocol
  | transfer (t : ℝ) (child : Protocol) : Protocol

namespace Protocol

/-- The seller's prescriptions are probability distributions and buyer nodes have a child. -/
def WF : Protocol → Prop
  | leaf => True
  | seller _ ψ c => (∀ ω i, 0 ≤ ψ ω i) ∧ (∀ ω, ∑ i, ψ ω i = 1) ∧ ∀ i, (c i).WF
  | buyer n c => 0 < n ∧ ∀ i, (c i).WF
  | transfer _ c => c.WF

/-- No positive transfers: the seller never pays the buyer. -/
def NPT : Protocol → Prop
  | leaf => True
  | seller _ _ c => ∀ i, (c i).NPT
  | buyer _ c => ∀ i, (c i).NPT
  | transfer t c => 0 ≤ t ∧ c.NPT

/-- Height of the tree. -/
def height : Protocol → ℕ
  | leaf => 0
  | seller _ _ c => (Finset.univ.sup fun i => (c i).height) + 1
  | buyer _ c => (Finset.univ.sup fun i => (c i).height) + 1
  | transfer _ c => c.height + 1

end Protocol

/-- Definition 2.2, uncommitted strategy of one type: at a buyer node a distribution over the
children and quitting (`none`); at a transfer node the probability of paying (else quit). -/
inductive Strategy : Protocol → Type
  | leaf : Strategy .leaf
  | seller {n ψ c} (next : ∀ i : Fin n, Strategy (c i)) : Strategy (.seller n ψ c)
  | buyer {n c} (choice : Option (Fin n) → ℝ) (next : ∀ i : Fin n, Strategy (c i)) :
      Strategy (.buyer n c)
  | transfer {t c} (pay : ℝ) (next : Strategy c) : Strategy (.transfer t c)

/-- The numbers of the strategy are probabilities. -/
def Strategy.Valid : {P : Protocol} → Strategy P → Prop
  | _, .leaf => True
  | _, .seller next => ∀ i, (next i).Valid
  | _, .buyer choice next =>
      (∀ o, 0 ≤ choice o) ∧ (∑ o, choice o) = 1 ∧ ∀ i, (next i).Valid
  | _, .transfer pay next => 0 ≤ pay ∧ pay ≤ 1 ∧ next.Valid

/-- `μ(θ)` times the utility `U(θ, φ)` of Section 2 (p. 7), computed node by node. -/
noncomputable def value (θ : Fin 2) : (P : Protocol) → Strategy P → W → ℝ
  | .leaf, _, w => act θ w
  | .seller _ ψ c, .seller s, w => ∑ i, value θ (c i) (s i) (fun ω => w ω * ψ ω i)
  | .buyer _ c, .buyer p s, w => p none * act θ w + ∑ i, p (some i) * value θ (c i) (s i) w
  | .transfer t c, .transfer q s, w =>
      (1 - q) * act θ w + q * (value θ c s w - t * mass θ w)

/-- Expected transfers paid by type `θ`, times `μ(θ)`. -/
noncomputable def pays (θ : Fin 2) : (P : Protocol) → Strategy P → W → ℝ
  | .leaf, _, _ => 0
  | .seller _ ψ c, .seller s, w => ∑ i, pays θ (c i) (s i) (fun ω => w ω * ψ ω i)
  | .buyer _ c, .buyer p s, w => ∑ i, p (some i) * pays θ (c i) (s i) w
  | .transfer t c, .transfer q s, w => q * (t * mass θ w + pays θ c s w)

/-- The weight at the root. -/
def one : W := fun _ => 1

/-- Revenue `E[τ(Z)]` when type `θ` plays `φ θ`. -/
noncomputable def revenue (P : Protocol) (φ : Fin 2 → Strategy P) : ℝ :=
  ∑ θ, pays θ P (φ θ) one

/-- Every type plays an optimal uncommitted strategy (ties are resolved by `φ`). -/
def Optimal (P : Protocol) (φ : Fin 2 → Strategy P) : Prop :=
  ∀ θ (s : Strategy P), s.Valid → value θ P s one ≤ value θ P (φ θ) one

/-- A protocol without positive transfers together with optimal uncommitted strategies. -/
structure Admissible (P : Protocol) (φ : Fin 2 → Strategy P) : Prop where
  wf : P.WF
  npt : P.NPT
  valid : ∀ θ, (φ θ).Valid
  optimal : Optimal P φ

/-- Definition 2.3: it is possible to extract revenue `R`. -/
def Extractable (R : ℝ) : Prop :=
  ∃ (P : Protocol) (φ : Fin 2 → Strategy P), Admissible P φ ∧ R ≤ revenue P φ

/-! ## 2. Analytic certificate -/

/-- Slope function `s(ρ) = (3 + 2ρ) / (2 + 3ρ)`. -/
noncomputable def s (ρ : ℝ) : ℝ := (3 + 2 * ρ) / (2 + 3 * ρ)

/-- Cumulative unconditional type-1 payment `ỹ(ρ) = (27/10)·ρ - (9/4)·ln(1 + 2ρ/3)`. -/
noncomputable def yTilde (ρ : ℝ) : ℝ :=
  (27 / 10) * ρ - (9 / 4) * Real.log (1 + 2 * ρ / 3)

/-- Coefficient `A(ρ) = 3/10 - (9/5)·ρ + s(ρ)·ỹ(ρ)`. -/
noncomputable def A (ρ : ℝ) : ℝ :=
  3 / 10 - (9 / 5) * ρ + s ρ * yTilde ρ

/-- Linear supporting functional `ℓ_ρ(a, b, y) = A(ρ)·a + (1/5)·b - s(ρ)·y`. -/
noncomputable def ell (ρ a b y : ℝ) : ℝ :=
  A ρ * a + (1 / 5) * b - s ρ * y

/-- Analytical convex dual certificate `L_peel(a, b, y) = sup_{ρ ∈ [0, ρ*]} ℓ_ρ(a, b, y)`. -/
noncomputable def Lpeel (ρ_star a b y : ℝ) : ℝ :=
  sSup ((fun ρ => ell ρ a b y) '' Set.Icc 0 ρ_star)

/-! ### Basic values and positivity -/

lemma s_pos {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 < s ρ := by
  unfold s
  positivity

lemma s_zero : s 0 = 3 / 2 := by
  norm_num [s]

lemma yTilde_zero : yTilde 0 = 0 := by
  simp [yTilde]

lemma A_zero : A 0 = 3 / 10 := by
  simp [A, yTilde_zero]

/-! ### Derivatives and ODE identities -/

/-- `s'(ρ) = -5 / (2 + 3ρ)²` whenever `2 + 3ρ ≠ 0`. -/
theorem hasDerivAt_s {ρ : ℝ} (h : 2 + 3 * ρ ≠ 0) :
    HasDerivAt s (-5 / (2 + 3 * ρ) ^ 2) ρ := by
  have hnum : HasDerivAt (fun t : ℝ => 3 + 2 * t) 2 ρ := by
    have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 ρ := by
      simpa using (hasDerivAt_id ρ).const_mul (2 : ℝ)
    exact h1.const_add (3 : ℝ)
  have hden : HasDerivAt (fun t : ℝ => 2 + 3 * t) 3 ρ := by
    have h1 : HasDerivAt (fun t : ℝ => 3 * t) 3 ρ := by
      simpa using (hasDerivAt_id ρ).const_mul (3 : ℝ)
    exact h1.const_add (2 : ℝ)
  have hd : HasDerivAt (fun t : ℝ => (3 + 2 * t) / (2 + 3 * t))
      ((2 * (2 + 3 * ρ) - (3 + 2 * ρ) * 3) / (2 + 3 * ρ) ^ 2) ρ :=
    hnum.div hden h
  refine hd.congr_deriv ?_
  field_simp [h]
  ring

lemma deriv_s_eq {ρ : ℝ} (h : 2 + 3 * ρ ≠ 0) :
    deriv s ρ = -5 / (2 + 3 * ρ) ^ 2 :=
  (hasDerivAt_s h).deriv

lemma deriv_s_neg {ρ : ℝ} (h : 2 + 3 * ρ ≠ 0) : deriv s ρ < 0 := by
  rw [deriv_s_eq h]
  have hpos : 0 < (2 + 3 * ρ) ^ 2 := sq_pos_of_ne_zero h
  exact div_neg_of_neg_of_pos (by norm_num) hpos

lemma strictAntiOn_s : StrictAntiOn s (Set.Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0)
  · intro ρ hρ
    exact (hasDerivAt_s (by linarith [Set.mem_Ici.mp hρ])).continuousAt.continuousWithinAt
  · intro ρ hρ
    have hρ' : 0 ≤ ρ := le_of_lt (by simpa [interior_Ici] using hρ)
    exact deriv_s_neg (by linarith)

/-- `ỹ'(ρ) = (9/5) · (2 + 3ρ)/(3 + 2ρ)` whenever `3 + 2ρ ≠ 0`. -/
theorem hasDerivAt_yTilde {ρ : ℝ} (h : 3 + 2 * ρ ≠ 0) :
    HasDerivAt yTilde ((9 / 5) * ((2 + 3 * ρ) / (3 + 2 * ρ))) ρ := by
  have harg : 1 + 2 * ρ / 3 ≠ 0 := by
    intro h0
    apply h
    linarith
  have hlin : HasDerivAt (fun t : ℝ => (27 / 10) * t) (27 / 10) ρ := by
    simpa using (hasDerivAt_id ρ).const_mul (27 / 10 : ℝ)
  have hinner : HasDerivAt (fun t : ℝ => 1 + 2 * t / 3) (2 / 3) ρ := by
    have h1 : HasDerivAt (fun t : ℝ => (2 / 3 : ℝ) * t) (2 / 3) ρ := by
      simpa using (hasDerivAt_id ρ).const_mul (2 / 3 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => (1 : ℝ) + (2 / 3) * t) (2 / 3) ρ :=
      h1.const_add (1 : ℝ)
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    ring
  have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + 2 * t / 3)) ((2 / 3) / (1 + 2 * ρ / 3)) ρ :=
    hinner.log harg
  have hlog' : HasDerivAt (fun t : ℝ => (9 / 4 : ℝ) * Real.log (1 + 2 * t / 3))
      ((9 / 4) * ((2 / 3) / (1 + 2 * ρ / 3))) ρ :=
    hlog.const_mul (9 / 4 : ℝ)
  have hd : HasDerivAt yTilde (27 / 10 - (9 / 4) * ((2 / 3) / (1 + 2 * ρ / 3))) ρ :=
    hlin.sub hlog'
  refine hd.congr_deriv ?_
  field_simp [h, harg]
  ring

lemma deriv_yTilde_eq {ρ : ℝ} (h : 3 + 2 * ρ ≠ 0) :
    deriv yTilde ρ = (9 / 5) * ((2 + 3 * ρ) / (3 + 2 * ρ)) :=
  (hasDerivAt_yTilde h).deriv

/-- Key ODE identity: `s(ρ) · ỹ'(ρ) = 9/5`. -/
theorem s_mul_deriv_yTilde {ρ : ℝ} (h1 : 2 + 3 * ρ ≠ 0) (h2 : 3 + 2 * ρ ≠ 0) :
    s ρ * deriv yTilde ρ = 9 / 5 := by
  rw [deriv_yTilde_eq h2]
  unfold s
  field_simp [h1, h2]

lemma deriv_yTilde_pos {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 < deriv yTilde ρ := by
  rw [deriv_yTilde_eq (by linarith)]
  positivity

lemma strictMonoOn_yTilde : StrictMonoOn yTilde (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · intro ρ hρ
    exact (hasDerivAt_yTilde (by linarith [Set.mem_Ici.mp hρ])).continuousAt.continuousWithinAt
  · intro ρ hρ
    have hρ' : 0 ≤ ρ := le_of_lt (by simpa [interior_Ici] using hρ)
    exact deriv_yTilde_pos hρ'

lemma yTilde_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < yTilde ρ := by
  rw [← yTilde_zero]
  exact strictMonoOn_yTilde (Set.mem_Ici.mpr le_rfl) (le_of_lt hρ) hρ

/-- Key ODE identity: `A'(ρ) = s'(ρ) · ỹ(ρ)`. -/
theorem hasDerivAt_A {ρ : ℝ} (h1 : 2 + 3 * ρ ≠ 0) (h2 : 3 + 2 * ρ ≠ 0) :
    HasDerivAt A (deriv s ρ * yTilde ρ) ρ := by
  have hs := hasDerivAt_s h1
  have hy := hasDerivAt_yTilde h2
  have hbase : HasDerivAt (fun t : ℝ => (3 / 10 : ℝ) - (9 / 5) * t) (-(9 / 5)) ρ := by
    have hm : HasDerivAt (fun t : ℝ => (9 / 5 : ℝ) * t) (9 / 5) ρ := by
      simpa using (hasDerivAt_id ρ).const_mul (9 / 5 : ℝ)
    exact hm.const_sub (3 / 10 : ℝ)
  have hprod : HasDerivAt (fun t : ℝ => s t * yTilde t)
      ((-5 / (2 + 3 * ρ) ^ 2) * yTilde ρ + s ρ * ((9 / 5) * ((2 + 3 * ρ) / (3 + 2 * ρ)))) ρ :=
    hs.mul hy
  have hd : HasDerivAt A
      (-(9 / 5) + ((-5 / (2 + 3 * ρ) ^ 2) * yTilde ρ +
        s ρ * ((9 / 5) * ((2 + 3 * ρ) / (3 + 2 * ρ))))) ρ :=
    hbase.add hprod
  refine hd.congr_deriv ?_
  rw [hs.deriv]
  unfold s
  field_simp [h1, h2]
  ring

lemma deriv_A_eq {ρ : ℝ} (h1 : 2 + 3 * ρ ≠ 0) (h2 : 3 + 2 * ρ ≠ 0) :
    deriv A ρ = deriv s ρ * yTilde ρ :=
  (hasDerivAt_A h1 h2).deriv

/-- `A'(ρ) < 0` for all `ρ > 0`. -/
theorem deriv_A_neg {ρ : ℝ} (hρ : 0 < ρ) : deriv A ρ < 0 := by
  have h1 : 2 + 3 * ρ ≠ 0 := by linarith
  have h2 : 3 + 2 * ρ ≠ 0 := by linarith
  rw [deriv_A_eq h1 h2]
  exact mul_neg_of_neg_of_pos (deriv_s_neg h1) (yTilde_pos hρ)

/-- `A` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_A : StrictAntiOn A (Set.Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0)
  · intro ρ hρ
    have hρ' : 0 ≤ ρ := Set.mem_Ici.mp hρ
    exact (hasDerivAt_A (by linarith) (by linarith)).continuousAt.continuousWithinAt
  · intro ρ hρ
    have hρ' : 0 < ρ := by simpa [interior_Ici] using hρ
    exact deriv_A_neg hρ'

lemma A_le_A_zero {ρ : ℝ} (hρ : 0 ≤ ρ) : A ρ ≤ 3 / 10 := by
  rw [← A_zero]
  exact strictAntiOn_A.antitoneOn (Set.mem_Ici.mpr le_rfl) hρ hρ

/-! ### Existence, uniqueness, and defining equation of `ρ*` -/

/-- Exact equivalence between `ỹ(ρ) = 1/5` and the transcendental equation
    `exp((9/5)·x - 17/9) = x` where `x = 1 + 2ρ/3`. -/
theorem yTilde_eq_fifth_iff_exp {ρ : ℝ} (hx : 0 < 1 + 2 * ρ / 3) :
    yTilde ρ = 1 / 5 ↔
      Real.exp ((9 / 5) * (1 + 2 * ρ / 3) - 17 / 9) = 1 + 2 * ρ / 3 := by
  set x : ℝ := 1 + 2 * ρ / 3 with hx_def
  have hρ_eq : ρ = (3 / 2) * (x - 1) := by linarith
  constructor
  · intro hy
    have hlog : Real.log x = (9 / 5) * x - 17 / 9 := by
      unfold yTilde at hy
      rw [← hx_def, hρ_eq] at hy
      linarith
    rw [← hlog, Real.exp_log hx]
  · intro hexp
    have hlog : Real.log x = (9 / 5) * x - 17 / 9 := by
      have := congrArg Real.log hexp
      rw [Real.log_exp] at this
      exact this.symm
    unfold yTilde
    rw [← hx_def, hρ_eq, hlog]
    ring

/-- Upper bound `ỹ(1/6) > 1/5` (from `ln(10/9) < 1/9`). -/
lemma yTilde_one_sixth_gt : (1 / 5 : ℝ) < yTilde (1 / 6) := by
  unfold yTilde
  have hlog : Real.log (1 + 2 * (1 / 6 : ℝ) / 3) < 1 + 2 * (1 / 6 : ℝ) / 3 - 1 :=
    Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
  linarith

/-- Lower bound `ln(x) ≥ (x - 1) - (x - 1)²/2` for `x ≥ 1`. -/
lemma log_ge_quad {x : ℝ} (hx : 1 ≤ x) :
    (x - 1) - (x - 1) ^ 2 / 2 ≤ Real.log x := by
  let f : ℝ → ℝ := fun t => Real.log t - (t - 1) + (t - 1) ^ 2 / 2
  have hf_deriv : ∀ t : ℝ, 0 < t → HasDerivAt f (t⁻¹ - 1 + (t - 1)) t := by
    intro t htpos
    have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log (ne_of_gt htpos)
    have h2 : HasDerivAt (fun u : ℝ => u - 1) 1 t := (hasDerivAt_id t).sub_const 1
    have h3 : HasDerivAt (fun u : ℝ => (u - 1) ^ 2 / 2) (t - 1) t := by
      have hsq : HasDerivAt (fun u : ℝ => (u - 1) ^ 2) (2 * (t - 1) ^ 1 * 1) t :=
        h2.pow 2
      exact (hsq.div_const 2).congr_deriv (by ring)
    exact (h1.sub h2).add h3
  have hmono : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · intro t ht
      exact (hf_deriv t (lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp ht))).continuousAt.continuousWithinAt
    · intro t ht
      exact (hf_deriv t (lt_of_lt_of_le zero_lt_one
        (Set.mem_Ici.mp (interior_subset ht)))).differentiableAt.differentiableWithinAt
    · intro t ht
      have htpos : 0 < t := lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp (interior_subset ht))
      rw [(hf_deriv t htpos).deriv]
      have hsq : 0 ≤ (t - 1) ^ 2 := sq_nonneg (t - 1)
      have heq : t⁻¹ - 1 + (t - 1) = (t - 1) ^ 2 / t := by
        field_simp [ne_of_gt htpos]
        ring
      rw [heq]
      exact div_nonneg hsq (le_of_lt htpos)
  have hle : f 1 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  have hf1 : f 1 = 0 := by simp [f]
  have hfx : 0 ≤ f x := by linarith
  dsimp [f] at hfx
  linarith

/-- Lower bound `ỹ(3/20) < 1/5`, proving `ρ* > 3/20` and `R* > 47/100`. -/
lemma yTilde_three_twentieths_lt : yTilde (3 / 20) < 1 / 5 := by
  unfold yTilde
  have hlog : ((1 + 2 * (3 / 20 : ℝ) / 3) - 1) - ((1 + 2 * (3 / 20 : ℝ) / 3) - 1) ^ 2 / 2 ≤
      Real.log (1 + 2 * (3 / 20 : ℝ) / 3) :=
    log_ge_quad (by norm_num)
  linarith

/-- Existence and uniqueness of `ρ* ∈ (3/20, 1/6)` satisfying `ỹ(ρ*) = 1/5`. -/
theorem exists_unique_rhoStar :
    ∃! ρ : ℝ, ρ ∈ Set.Ioo (3 / 20 : ℝ) (1 / 6) ∧ yTilde ρ = 1 / 5 := by
  have hcont : ContinuousOn yTilde (Set.Icc (3 / 20 : ℝ) (1 / 6)) := by
    intro ρ hρ
    exact (hasDerivAt_yTilde (by linarith [hρ.1])).continuousAt.continuousWithinAt
  have hmem : (1 / 5 : ℝ) ∈ Set.Icc (yTilde (3 / 20)) (yTilde (1 / 6)) :=
    ⟨le_of_lt yTilde_three_twentieths_lt, le_of_lt yTilde_one_sixth_gt⟩
  obtain ⟨ρ, hρ_mem, hρ_eq⟩ := intermediate_value_Icc (by norm_num) hcont hmem
  have hρ_gt : 3 / 20 < ρ := by
    rcases eq_or_lt_of_le hρ_mem.1 with h | h
    · exfalso; rw [← h] at hρ_eq; linarith [yTilde_three_twentieths_lt]
    · exact h
  have hρ_lt : ρ < 1 / 6 := by
    rcases eq_or_lt_of_le hρ_mem.2 with h | h
    · exfalso; rw [h] at hρ_eq; linarith [yTilde_one_sixth_gt]
    · exact h
  refine ⟨ρ, ⟨⟨hρ_gt, hρ_lt⟩, hρ_eq⟩, ?_⟩
  intro ρ' ⟨hρ'_mem, hρ'_eq⟩
  exact strictMonoOn_yTilde.injOn
    (show 0 ≤ ρ' by linarith [hρ'_mem.1])
    (show 0 ≤ ρ by linarith [hρ_gt])
    (by rw [hρ'_eq, hρ_eq])

/-- The canonical continuous peeling limit parameter `ρ*`. -/
noncomputable def rhoStar : ℝ := Classical.choose exists_unique_rhoStar.exists

theorem rhoStar_mem : rhoStar ∈ Set.Ioo (3 / 20 : ℝ) (1 / 6) :=
  (Classical.choose_spec exists_unique_rhoStar.exists).1

theorem rhoStar_pos : 0 < rhoStar := by linarith [rhoStar_mem.1]

theorem yTilde_rhoStar : yTilde rhoStar = 1 / 5 :=
  (Classical.choose_spec exists_unique_rhoStar.exists).2

/-- Defining equation for `x* = 1 + 2·ρ*/3 > 1`: `exp((9/5)·x* - 17/9) = x*`. -/
theorem rhoStar_exp_eq :
    Real.exp ((9 / 5) * (1 + 2 * rhoStar / 3) - 17 / 9) = 1 + 2 * rhoStar / 3 :=
  (yTilde_eq_fifth_iff_exp (by linarith [rhoStar_pos])).mp yTilde_rhoStar

/-- Continuous peeling limit revenue `R* = 1/5 + (9/5)·ρ*`. -/
noncomputable def RStar : ℝ := 1 / 5 + (9 / 5) * rhoStar

theorem RStar_bounds : (47 / 100 : ℝ) < RStar ∧ RStar < 1 / 2 := by
  unfold RStar
  constructor <;> linarith [rhoStar_mem.1, rhoStar_mem.2]

/-! ### Structural properties of `L_peel` -/

lemma continuousOn_ell (ρ_star a b y : ℝ) (_hρs : 0 ≤ ρ_star) :
    ContinuousOn (fun ρ => ell ρ a b y) (Set.Icc 0 ρ_star) := by
  intro ρ hρ
  have h1 : 2 + 3 * ρ ≠ 0 := by linarith [hρ.1]
  have h2 : 3 + 2 * ρ ≠ 0 := by linarith [hρ.1]
  have hA : ContinuousAt A ρ := (hasDerivAt_A h1 h2).continuousAt
  have hs : ContinuousAt s ρ := (hasDerivAt_s h1).continuousAt
  exact ((hA.mul_const a).add continuousAt_const |>.sub (hs.mul_const y)).continuousWithinAt

lemma bddAbove_ell_image {ρ_star : ℝ} (hρs : 0 ≤ ρ_star) (a b y : ℝ) :
    BddAbove ((fun ρ => ell ρ a b y) '' Set.Icc 0 ρ_star) :=
  (isCompact_Icc.image_of_continuousOn (continuousOn_ell ρ_star a b y hρs)).bddAbove

lemma ell_le_Lpeel {ρ_star ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 ρ_star) (a b y : ℝ) :
    ell ρ a b y ≤ Lpeel ρ_star a b y :=
  le_csSup (bddAbove_ell_image (le_trans hρ.1 hρ.2) a b y) ⟨ρ, hρ, rfl⟩

lemma Lpeel_le_of_forall {ρ_star a b y c : ℝ} (hρs : 0 ≤ ρ_star)
    (h : ∀ ρ ∈ Set.Icc 0 ρ_star, ell ρ a b y ≤ c) :
    Lpeel ρ_star a b y ≤ c := by
  apply csSup_le
  · exact ⟨ell 0 a b y, 0, ⟨le_rfl, hρs⟩, rfl⟩
  · rintro _ ⟨ρ, hρ, rfl⟩
    exact h ρ hρ

/-- Positive homogeneity of degree 1: `L_peel(c·a, c·b, c·y) = c · L_peel(a, b, y)` for `c ≥ 0`. -/
theorem Lpeel_pos_hom {ρ_star c : ℝ} (hρs : 0 ≤ ρ_star) (hc : 0 ≤ c) (a b y : ℝ) :
    Lpeel ρ_star (c * a) (c * b) (c * y) = c * Lpeel ρ_star a b y := by
  apply le_antisymm
  · apply Lpeel_le_of_forall hρs
    intro ρ hρ
    have hlin : ell ρ (c * a) (c * b) (c * y) = c * ell ρ a b y := by
      unfold ell; ring
    rw [hlin]
    exact mul_le_mul_of_nonneg_left (ell_le_Lpeel hρ a b y) hc
  · rcases eq_or_lt_of_le hc with rfl | hcpos
    · have h0 : ell 0 0 0 0 = 0 := by simp [ell]
      simpa [h0] using ell_le_Lpeel ⟨le_rfl, hρs⟩ 0 0 0
    · rw [← le_div_iff₀' hcpos]
      apply Lpeel_le_of_forall hρs
      intro ρ hρ
      rw [le_div_iff₀' hcpos]
      have hlin : c * ell ρ a b y = ell ρ (c * a) (c * b) (c * y) := by
        unfold ell; ring
      rw [hlin]
      exact ell_le_Lpeel hρ (c * a) (c * b) (c * y)

/-- Subadditivity of `L_peel` (closure under all signal splits). -/
theorem Lpeel_subadd {ρ_star : ℝ} (hρs : 0 ≤ ρ_star) (a₁ b₁ y₁ a₂ b₂ y₂ : ℝ) :
    Lpeel ρ_star (a₁ + a₂) (b₁ + b₂) (y₁ + y₂) ≤
      Lpeel ρ_star a₁ b₁ y₁ + Lpeel ρ_star a₂ b₂ y₂ := by
  apply Lpeel_le_of_forall hρs
  intro ρ hρ
  have hlin : ell ρ (a₁ + a₂) (b₁ + b₂) (y₁ + y₂) =
      ell ρ a₁ b₁ y₁ + ell ρ a₂ b₂ y₂ := by
    unfold ell; ring
  rw [hlin]
  exact add_le_add (ell_le_Lpeel hρ a₁ b₁ y₁) (ell_le_Lpeel hρ a₂ b₂ y₂)

/-- Convexity of `L_peel`. -/
theorem Lpeel_convex_comb {ρ_star α : ℝ} (hρs : 0 ≤ ρ_star)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (a₁ b₁ y₁ a₂ b₂ y₂ : ℝ) :
    Lpeel ρ_star (α * a₁ + (1 - α) * a₂) (α * b₁ + (1 - α) * b₂) (α * y₁ + (1 - α) * y₂) ≤
      α * Lpeel ρ_star a₁ b₁ y₁ + (1 - α) * Lpeel ρ_star a₂ b₂ y₂ := by
  calc
    Lpeel ρ_star (α * a₁ + (1 - α) * a₂) (α * b₁ + (1 - α) * b₂) (α * y₁ + (1 - α) * y₂)
        ≤ Lpeel ρ_star (α * a₁) (α * b₁) (α * y₁) +
          Lpeel ρ_star ((1 - α) * a₂) ((1 - α) * b₂) ((1 - α) * y₂) :=
          Lpeel_subadd hρs _ _ _ _ _ _
    _ = α * Lpeel ρ_star a₁ b₁ y₁ + (1 - α) * Lpeel ρ_star a₂ b₂ y₂ := by
          rw [Lpeel_pos_hom hρs hα0, Lpeel_pos_hom hρs (sub_nonneg.mpr hα1)]

/-- `L_peel` is antitone in `y` (since `s(ρ) > 0`). -/
theorem Lpeel_antitone_y {ρ_star : ℝ} (hρs : 0 ≤ ρ_star) (a b : ℝ) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    Lpeel ρ_star a b y₂ ≤ Lpeel ρ_star a b y₁ := by
  apply Lpeel_le_of_forall hρs
  intro ρ hρ
  have hle : ell ρ a b y₂ ≤ ell ρ a b y₁ := by
    unfold ell
    have hspos : 0 ≤ s ρ := le_of_lt (s_pos hρ.1)
    nlinarith
  exact le_trans hle (ell_le_Lpeel hρ a b y₁)

/-- Base case (`ỹ = 0`): `L_peel(a, b, 0) = (3/10)·a + (1/5)·b = w₀(a, b)` for `a ≥ 0`. -/
theorem Lpeel_base_case {ρ_star a b : ℝ} (hρs : 0 ≤ ρ_star) (ha : 0 ≤ a) :
    Lpeel ρ_star a b 0 = (3 / 10) * a + (1 / 5) * b := by
  apply le_antisymm
  · apply Lpeel_le_of_forall hρs
    intro ρ hρ
    unfold ell
    have hA : A ρ ≤ 3 / 10 := A_le_A_zero hρ.1
    nlinarith
  · have h0 := ell_le_Lpeel ⟨le_rfl, hρs⟩ a b 0
    simpa [ell, A_zero] using h0

/-! ### Tangent identity, maximizer characterization, and payment-step closure -/

/-- Derivative of `ρ ↦ ℓ_ρ(1, r, y)`: `∂_ρ ℓ_ρ(1, r, y) = s'(ρ) · (ỹ(ρ) - y)`. -/
theorem hasDerivAt_ell_rho {ρ r y : ℝ} (h1 : 2 + 3 * ρ ≠ 0) (h2 : 3 + 2 * ρ ≠ 0) :
    HasDerivAt (fun t => ell t 1 r y) (deriv s ρ * (yTilde ρ - y)) ρ := by
  have hA := hasDerivAt_A h1 h2
  have hs := hasDerivAt_s h1
  have hd : HasDerivAt (fun t => ell t 1 r y)
      (deriv s ρ * yTilde ρ * 1 + 0 - (-5 / (2 + 3 * ρ) ^ 2) * y) ρ :=
    ((hA.mul_const (1 : ℝ)).add (hasDerivAt_const ρ ((1 / 5) * r))).sub (hs.mul_const y)
  refine hd.congr_deriv ?_
  rw [← hs.deriv]
  ring

/-- Global maximizer property: for any `r ∈ [0, ρ*]`, `ρ = r` maximizes `ℓ_ρ(1, r, ỹ(r))`. -/
theorem ell_le_at_yTilde {ρ_star r ρ : ℝ} (hr : r ∈ Set.Icc 0 ρ_star) (hρ : ρ ∈ Set.Icc 0 ρ_star) :
    ell ρ 1 r (yTilde r) ≤ ell r 1 r (yTilde r) := by
  let f : ℝ → ℝ := fun t => ell t 1 r (yTilde r)
  have hf_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (deriv s t * (yTilde t - yTilde r)) t := by
    intro t ht
    exact hasDerivAt_ell_rho (by linarith) (by linarith)
  rcases le_total ρ r with hρr | hrρ
  · have hmono : MonotoneOn f (Set.Icc ρ r) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc ρ r)
      · intro t ht
        exact (hf_deriv t (le_trans hρ.1 ht.1)).continuousAt.continuousWithinAt
      · intro t ht
        exact (hf_deriv t (le_trans hρ.1 (interior_subset ht).1)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht_mem : t ∈ Set.Icc ρ r := interior_subset ht
        have ht0 : 0 ≤ t := le_trans hρ.1 ht_mem.1
        rw [(hf_deriv t ht0).deriv]
        have hsneg : deriv s t < 0 := deriv_s_neg (by linarith)
        have hyle : yTilde t ≤ yTilde r := strictMonoOn_yTilde.monotoneOn ht0 hr.1 ht_mem.2
        exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt hsneg) (sub_nonpos.mpr hyle)
    exact hmono ⟨le_rfl, hρr⟩ ⟨hρr, le_rfl⟩ hρr
  · have hanti : AntitoneOn f (Set.Icc r ρ) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc r ρ)
      · intro t ht
        exact (hf_deriv t (le_trans hr.1 ht.1)).continuousAt.continuousWithinAt
      · intro t ht
        exact (hf_deriv t (le_trans hr.1 (interior_subset ht).1)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht_mem : t ∈ Set.Icc r ρ := interior_subset ht
        have ht0 : 0 ≤ t := le_trans hr.1 ht_mem.1
        rw [(hf_deriv t ht0).deriv]
        have hsneg : deriv s t < 0 := deriv_s_neg (by linarith)
        have hyge : yTilde r ≤ yTilde t := strictMonoOn_yTilde.monotoneOn hr.1 ht0 ht_mem.1
        exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hsneg) (sub_nonneg.mpr hyge)
    exact hanti ⟨le_rfl, hrρ⟩ ⟨hrρ, le_rfl⟩ hrρ

/-- Exact tangent value: `L_peel(1, r, ỹ(r)) = ℓ_r(1, r, ỹ(r)) = (3 - 16r)/10 = v₀(1, r)`. -/
theorem Lpeel_at_yTilde {ρ_star r : ℝ} (hr : r ∈ Set.Icc 0 ρ_star) :
    Lpeel ρ_star 1 r (yTilde r) = (3 - 16 * r) / 10 := by
  have hval : ell r 1 r (yTilde r) = (3 - 16 * r) / 10 := by
    unfold ell A
    ring
  rw [← hval]
  apply le_antisymm
  · exact Lpeel_le_of_forall (le_trans hr.1 hr.2) (fun ρ hρ => ell_le_at_yTilde hr hρ)
  · exact ell_le_Lpeel hr 1 r (yTilde r)

/-- For any `y ≤ ỹ(r)` with `0 ≤ r ≤ ρ*`, the maximizer of `ℓ_ρ(1, r, y)` on `[0, ρ*]`
    lies in `[0, r]`: for any `ρ ∈ [r, ρ*]`, `ℓ_ρ(1, r, y) ≤ ℓ_r(1, r, y)`. -/
theorem ell_le_at_r_of_y_le {ρ_star r ρ y : ℝ} (hr : r ∈ Set.Icc 0 ρ_star)
    (hρ : ρ ∈ Set.Icc r ρ_star) (hy : y ≤ yTilde r) :
    ell ρ 1 r y ≤ ell r 1 r y := by
  let f : ℝ → ℝ := fun t => ell t 1 r y
  have hanti : AntitoneOn f (Set.Icc r ρ) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc r ρ)
    · intro t ht
      have ht0 : 0 ≤ t := le_trans hr.1 ht.1
      exact (hasDerivAt_ell_rho (by linarith) (by linarith)).continuousAt.continuousWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := le_trans hr.1 (interior_subset ht).1
      exact (hasDerivAt_ell_rho (by linarith) (by linarith)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht_mem : t ∈ Set.Icc r ρ := interior_subset ht
      have ht0 : 0 ≤ t := le_trans hr.1 ht_mem.1
      rw [(hasDerivAt_ell_rho (by linarith) (by linarith)).deriv]
      have hsneg : deriv s t < 0 := deriv_s_neg (by linarith)
      have hyge : y ≤ yTilde t := le_trans hy (strictMonoOn_yTilde.monotoneOn hr.1 ht0 ht_mem.1)
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hsneg) (sub_nonneg.mpr hyge)
  exact hanti ⟨le_rfl, hρ.1⟩ ⟨hρ.1, le_rfl⟩ hρ.1

/-- Payment-step closure (staying regime): if `0 ≤ r ≤ ρ*`, `Δ ≥ 0`, and `y + Δ ≤ ỹ(r)`,
    then `L_peel(1, r, y + Δ) ≤ L_peel(1, r, y) - s(r) · Δ`. -/
theorem Lpeel_payment_closure_stay {ρ_star r y Δ : ℝ}
    (hr : r ∈ Set.Icc 0 ρ_star) (hΔ : 0 ≤ Δ) (hy : y + Δ ≤ yTilde r) :
    Lpeel ρ_star 1 r (y + Δ) ≤ Lpeel ρ_star 1 r y - s r * Δ := by
  have hρs : 0 ≤ ρ_star := le_trans hr.1 hr.2
  apply Lpeel_le_of_forall hρs
  intro ρ hρ
  rcases le_total ρ r with hρr | hrρ
  · have hsr : s r ≤ s ρ := strictAntiOn_s.antitoneOn hρ.1 hr.1 hρr
    have hdiff : ell ρ 1 r (y + Δ) = ell ρ 1 r y - s ρ * Δ := by
      unfold ell; ring
    have hle1 : ell ρ 1 r y ≤ Lpeel ρ_star 1 r y := ell_le_Lpeel hρ 1 r y
    nlinarith
  · have hstep : ell ρ 1 r (y + Δ) ≤ ell r 1 r (y + Δ) :=
      ell_le_at_r_of_y_le hr ⟨hrρ, hρ.2⟩ hy
    have hdiff : ell r 1 r (y + Δ) = ell r 1 r y - s r * Δ := by
      unfold ell; ring
    have hle1 : ell r 1 r y ≤ Lpeel ρ_star 1 r y := ell_le_Lpeel hr 1 r y
    linarith

/-- Payment-step closure (exit regime): if `0 ≤ r ≤ ρ*` and `y ≥ ỹ(r)`,
    then `L_peel(1, r, y) ≤ (3 - 16r)/10 = v₀(1, r)`. -/
theorem Lpeel_payment_closure_exit {ρ_star r y : ℝ}
    (hr : r ∈ Set.Icc 0 ρ_star) (hy : yTilde r ≤ y) :
    Lpeel ρ_star 1 r y ≤ (3 - 16 * r) / 10 := by
  calc
    Lpeel ρ_star 1 r y ≤ Lpeel ρ_star 1 r (yTilde r) :=
      Lpeel_antitone_y (le_trans hr.1 hr.2) 1 r hy
    _ = (3 - 16 * r) / 10 := Lpeel_at_yTilde hr

/-- Root evaluation of `L_peel`: `L_peel(1, 1, 1/5) = 1/2 - (9/5)·ρ*`,
    hence `7/10 - L_peel(1, 1, 1/5) = R*`. -/
theorem Lpeel_root_eval :
    Lpeel rhoStar 1 1 (1 / 5) = 1 / 2 - (9 / 5) * rhoStar := by
  have hr : rhoStar ∈ Set.Icc 0 rhoStar := ⟨le_of_lt rhoStar_pos, le_rfl⟩
  have hval : ell rhoStar 1 1 (1 / 5) = 1 / 2 - (9 / 5) * rhoStar := by
    rw [← yTilde_rhoStar]
    unfold ell A
    ring
  rw [← hval]
  apply le_antisymm
  · apply Lpeel_le_of_forall (le_of_lt rhoStar_pos)
    intro ρ hρ
    have hdiff : ell ρ 1 1 (1 / 5) - ell rhoStar 1 1 (1 / 5) =
        ell ρ 1 rhoStar (yTilde rhoStar) - ell rhoStar 1 rhoStar (yTilde rhoStar) := by
      rw [yTilde_rhoStar]
      unfold ell
      ring
    linarith [ell_le_at_yTilde hr hρ]
  · exact ell_le_Lpeel hr 1 1 (1 / 5)

theorem dual_root_gives_RStar :
    (7 / 10 : ℝ) - Lpeel rhoStar 1 1 (1 / 5) = RStar := by
  rw [Lpeel_root_eval]
  unfold RStar
  ring

/-! ### Part 2b: Extended Dual Certificate `L_full` (Closure of Early-Exit / Partial-Info Leaves) -/

/-- Type-0 zero-info outside option weight `v₀(a, b) = max(b/5, (3a - 16b)/10)`. -/
noncomputable def v0 (a b : ℝ) : ℝ := max (b / 5) ((3 * a - 16 * b) / 10)

/-- Type-1 gross welfare shortfall at a zero-info early-exit leaf:
    `loss₁(a, b) = w₁(a, b) - v₁(a, b) = min(a/5, 27b/10)`. -/
noncomputable def loss1 (a b : ℝ) : ℝ := min (a / 5) (27 * b / 10)

/-- Extended dual certificate `L_full(a, b, y, ℓ₁) = L_peel(a, b, y + ℓ₁) - ℓ₁`. -/
noncomputable def Lfull (ρ_star a b y l1 : ℝ) : ℝ :=
  Lpeel ρ_star a b (y + l1) - l1

lemma s_gt_one {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 rhoStar) : 1 < s ρ := by
  unfold s
  have hlt1 : ρ < 1 := by linarith [hρ.2, rhoStar_mem.2]
  have hden : 0 < 2 + 3 * ρ := by linarith [hρ.1]
  rw [one_lt_div hden]
  linarith

lemma loss1_pos_hom {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) :
    loss1 (c * a) (c * b) = c * loss1 a b := by
  unfold loss1
  rw [show c * a / 5 = c * (a / 5) by ring,
      show 27 * (c * b) / 10 = c * (27 * b / 10) by ring,
      mul_min_of_nonneg _ _ hc]

lemma v0_pos_hom {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) :
    v0 (c * a) (c * b) = c * v0 a b := by
  unfold v0
  rw [show c * b / 5 = c * (b / 5) by ring,
      show (3 * (c * a) - 16 * (c * b)) / 10 = c * ((3 * a - 16 * b) / 10) by ring,
      mul_max_of_nonneg _ _ hc]

/-- **Lemma 1 (pointwise):** For all `r ≥ 0` and `ρ ∈ [0, ρ*]`,
    `v₀(1, r) - r/5 + (1 + s(ρ)) · loss₁(1, r) ≥ 3/10 ≥ A(ρ)`. -/
theorem lemma1_pointwise {r ρ : ℝ} (hr : 0 ≤ r) (hρ : ρ ∈ Set.Icc 0 rhoStar) :
    v0 1 r - r / 5 + (1 + s ρ) * loss1 1 r ≥ 3 / 10 ∧
      v0 1 r - r / 5 + (1 + s ρ) * loss1 1 r ≥ A ρ := by
  have hs1 : 1 < s ρ := s_gt_one hρ
  have hA : A ρ ≤ 3 / 10 := A_le_A_zero hρ.1
  have hmain : (3 / 10 : ℝ) ≤ v0 1 r - r / 5 + (1 + s ρ) * loss1 1 r := by
    by_cases hcase : (2 / 27 : ℝ) ≤ r
    · have hloss : loss1 1 r = 1 / 5 := by
        unfold loss1
        exact min_eq_left (by linarith)
      have hv : r / 5 ≤ v0 1 r := le_max_left _ _
      rw [hloss]
      nlinarith
    · push Not at hcase
      have hloss : loss1 1 r = 27 * r / 10 := by
        unfold loss1
        exact min_eq_right (by linarith)
      have hv : (3 * 1 - 16 * r) / 10 ≤ v0 1 r := le_max_right _ _
      rw [hloss]
      nlinarith
  exact ⟨hmain, le_trans hA hmain⟩

/-- **Lemma 1 (Zero-info early-exit leaf dominance):**
    For all `(a, b) ∈ ℝ≥0²`, `L_full(a, b, 0, loss₁(a, b)) ≤ v₀(a, b)`. -/
theorem Lfull_early_exit_leaf {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Lfull rhoStar a b 0 (loss1 a b) ≤ v0 a b := by
  unfold Lfull
  rw [zero_add]
  rcases eq_or_lt_of_le ha with rfl | hapos
  · have hloss0 : loss1 0 b = 0 := by
      unfold loss1
      rw [zero_div]
      exact min_eq_left (by linarith)
    rw [hloss0, sub_zero, Lpeel_base_case (le_of_lt rhoStar_pos) le_rfl]
    have hv : b / 5 ≤ v0 0 b := le_max_left _ _
    linarith
  · set r : ℝ := b / a
    have hr : 0 ≤ r := div_nonneg hb (le_of_lt hapos)
    have hmul_b : b = a * r := by
      dsimp [r]; field_simp [ne_of_gt hapos]
    have hmul_loss : loss1 a b = a * loss1 1 r := by
      rw [hmul_b, ← loss1_pos_hom (le_of_lt hapos) 1 r, mul_one]
    have hmul_v0 : v0 a b = a * v0 1 r := by
      rw [hmul_b, ← v0_pos_hom (le_of_lt hapos) 1 r, mul_one]
    rw [hmul_v0, hmul_loss]
    have hL : Lpeel rhoStar a b (a * loss1 1 r) = a * Lpeel rhoStar 1 r (loss1 1 r) := by
      rw [hmul_b, ← Lpeel_pos_hom (le_of_lt rhoStar_pos) (le_of_lt hapos) 1 r (loss1 1 r), mul_one]
    rw [hL]
    have hnorm : Lpeel rhoStar 1 r (loss1 1 r) - loss1 1 r ≤ v0 1 r := by
      have : Lpeel rhoStar 1 r (loss1 1 r) ≤ v0 1 r + loss1 1 r := by
        apply Lpeel_le_of_forall (le_of_lt rhoStar_pos)
        intro ρ hρ
        have hpt := (lemma1_pointwise hr hρ).2
        unfold ell
        linarith
      linarith
    nlinarith


/-- Monotonicity of `z ↦ z - L_peel(1, 1, z)` (since `s(ρ) > 1` on `[0, ρ*]`). -/
theorem sub_Lpeel_mono {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    z₁ - Lpeel rhoStar 1 1 z₁ ≤ z₂ - Lpeel rhoStar 1 1 z₂ := by
  have hle : Lpeel rhoStar 1 1 z₂ + (z₂ - z₁) ≤ Lpeel rhoStar 1 1 z₁ := by
    have : Lpeel rhoStar 1 1 z₂ ≤ Lpeel rhoStar 1 1 z₁ - (z₂ - z₁) := by
      apply Lpeel_le_of_forall (le_of_lt rhoStar_pos)
      intro ρ hρ
      have hs1 : 1 ≤ s ρ := le_of_lt (s_gt_one hρ)
      have hdiff : ell ρ 1 1 z₂ = ell ρ 1 1 z₁ - s ρ * (z₂ - z₁) := by
        unfold ell; ring
      have hsup : ell ρ 1 1 z₁ ≤ Lpeel rhoStar 1 1 z₁ := ell_le_Lpeel hρ 1 1 z₁
      nlinarith
    linarith
  linarith

/-! ## 3. Strict payment step and the invariant -/

noncomputable abbrev Lp (a b z : ℝ) : ℝ := Lpeel rhoStar a b z

lemma exists_max_ell (a b z : ℝ) :
    ∃ ρ ∈ Set.Icc 0 rhoStar, Lp a b z = ell ρ a b z := by
  have hρs := le_of_lt rhoStar_pos
  obtain ⟨ρ, hρ, hmax⟩ := (isCompact_Icc (a := (0:ℝ)) (b := rhoStar)).exists_isMaxOn
    (Set.nonempty_Icc.mpr hρs) (continuousOn_ell rhoStar a b z hρs)
  exact ⟨ρ, hρ, le_antisymm (Lpeel_le_of_forall hρs fun x hx => hmax hx) (ell_le_Lpeel hρ a b z)⟩

lemma Lp_strictAnti (a b : ℝ) {z₁ z₂ : ℝ} (hz : z₁ < z₂) : Lp a b z₂ < Lp a b z₁ := by
  obtain ⟨ρ, hρ, h⟩ := exists_max_ell a b z₂
  have h1 : ell ρ a b z₁ ≤ Lp a b z₁ := ell_le_Lpeel hρ a b z₁
  have hs : 0 < s ρ := s_pos hρ.1
  have : ell ρ a b z₂ < ell ρ a b z₁ := by
    unfold ell; nlinarith
  linarith

lemma ell_strictAnti_right {r z c d : ℝ} (hc : 0 ≤ c) (hcd : c < d) (hz : z ≤ yTilde c) :
    ell d 1 r z < ell c 1 r z := by
  have hderiv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun t => ell t 1 r z) (deriv s t * (yTilde t - z)) t :=
    fun t ht => hasDerivAt_ell_rho (by linarith) (by linarith)
  have hanti : StrictAntiOn (fun t => ell t 1 r z) (Set.Icc c d) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc c d)
    · intro t ht
      exact (hderiv t (le_trans hc ht.1)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 ≤ t := le_trans hc (le_of_lt ht.1)
      rw [(hderiv t ht0).deriv]
      have h1 : deriv s t < 0 := deriv_s_neg (by linarith)
      have h2 : yTilde c < yTilde t := strictMonoOn_yTilde hc ht0 ht.1
      exact mul_neg_of_neg_of_pos h1 (by linarith)
  exact hanti ⟨le_rfl, le_of_lt hcd⟩ ⟨le_of_lt hcd, le_rfl⟩ hcd

/-- The payment step is strict below the threshold `yTilde r`. -/
lemma Lp_stay_strict {r z Δ : ℝ} (hr : 0 ≤ r) (hz : 0 ≤ z) (hΔ : 0 < Δ)
    (h : z + Δ ≤ yTilde r) : Lp 1 r (z + Δ) < Lp 1 r z - s r * Δ := by
  obtain ⟨ρ, hρ, hmax⟩ := exists_max_ell 1 r (z + Δ)
  rw [hmax]
  have hshift : ∀ x : ℝ, ell x 1 r (z + Δ) = ell x 1 r z - s x * Δ := by
    intro x; unfold ell; ring
  have hle : ∀ x ∈ Set.Icc 0 rhoStar, ell x 1 r z ≤ Lp 1 r z := fun x hx => ell_le_Lpeel hx 1 r z
  rcases lt_trichotomy ρ r with hlt | heq | hgt
  · have h1 : s r < s ρ := strictAntiOn_s hρ.1 hr hlt
    have h2 := hle ρ hρ
    rw [hshift]
    have := mul_lt_mul_of_pos_right h1 hΔ
    linarith
  · have hzr : z < yTilde r := by linarith
    have hcont : ContinuousOn yTilde (Set.Icc 0 r) := by
      intro x hx
      exact (hasDerivAt_yTilde (by linarith [hx.1])).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc hr hcont
      (show z ∈ Set.Icc (yTilde 0) (yTilde r) from ⟨by rw [yTilde_zero]; exact hz, le_of_lt hzr⟩)
    have hcr : c < r := by
      rcases lt_or_eq_of_le hc.2 with h' | h'
      · exact h'
      · rw [h'] at hcz; linarith
    have hstrict := ell_strictAnti_right (r := r) hc.1 hcr (le_of_eq hcz.symm)
    have h2 := hle c ⟨hc.1, by rw [← heq] at hcr; linarith [hρ.2]⟩
    rw [hshift, heq]
    linarith
  · have hstrict := ell_strictAnti_right (r := r) hr hgt h
    have h2 := hle r ⟨hr, le_of_lt (lt_of_lt_of_le hgt hρ.2)⟩
    rw [hshift r] at hstrict
    linarith

/-- Strict payment step in the original variables. -/
lemma payment_strict {a b z Δ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hz : 0 ≤ z) (hΔ : 0 < Δ)
    (hir : z + Δ ≤ loss1 a b) :
    Lp a b (z + Δ) < v0 a b ∨ Lp a b (z + Δ) < Lp a b z - ((3*a+2*b)/(2*a+3*b)) * Δ := by
  set r : ℝ := b / a with hr_def
  set z' : ℝ := z / a with hz_def
  set Δ' : ℝ := Δ / a with hΔ_def
  have hr : 0 ≤ r := div_nonneg hb ha.le
  have hz' : 0 ≤ z' := div_nonneg hz ha.le
  have hΔ' : 0 < Δ' := div_pos hΔ ha
  have eb : b = a * r := by rw [hr_def]; field_simp
  have ez : z = a * z' := by rw [hz_def]; field_simp
  have eΔ : Δ = a * Δ' := by rw [hΔ_def]; field_simp
  have hs : (3*a+2*b)/(2*a+3*b) = s r := by
    unfold s
    rw [eb]
    have : 2 + 3 * r ≠ 0 := by positivity
    field_simp
  have hhom : ∀ x : ℝ, Lp a b (a * x) = a * Lp 1 r x := by
    intro x
    have := Lpeel_pos_hom (le_of_lt rhoStar_pos) ha.le 1 r x
    rw [mul_one, ← eb] at this
    exact this
  have hloss : loss1 a b = a * loss1 1 r := by
    rw [eb]
    have := loss1_pos_hom ha.le 1 r
    rwa [mul_one] at this
  have hir' : z' + Δ' ≤ loss1 1 r := by
    rw [hloss, ez, eΔ, ← mul_add] at hir
    exact le_of_mul_le_mul_left hir ha
  have hzsum : z + Δ = a * (z' + Δ') := by rw [ez, eΔ]; ring
  by_cases hcase : z' + Δ' ≤ yTilde r
  · right
    have h := Lp_stay_strict hr hz' hΔ' hcase
    have h2 := mul_lt_mul_of_pos_left h ha
    rw [hs, hzsum, hhom, show Lp a b z = a * Lp 1 r z' by rw [ez, hhom],
      show s r * Δ = a * (s r * Δ') by rw [eΔ]; ring, ← mul_sub]
    exact h2
  · left
    push Not at hcase
    have hr_lt : r < rhoStar := by
      by_contra hge
      push Not at hge
      have hyle : yTilde rhoStar ≤ yTilde r :=
        strictMonoOn_yTilde.monotoneOn rhoStar_pos.le hr hge
      rw [yTilde_rhoStar] at hyle
      have : loss1 1 r ≤ 1 / 5 := min_le_left _ _
      linarith
    have h1 : Lp 1 r (z' + Δ') < Lp 1 r (yTilde r) := Lp_strictAnti 1 r hcase
    have h2 : Lp 1 r (yTilde r) = (3 - 16 * r) / 10 := Lpeel_at_yTilde ⟨hr, hr_lt.le⟩
    have h3 : (3 - 16 * r) / 10 ≤ v0 1 r := by
      unfold v0; exact le_of_eq_of_le (by ring) (le_max_right _ _)
    have h4 : v0 a b = a * v0 1 r := by
      rw [eb]
      have := v0_pos_hom ha.le 1 r
      rwa [mul_one] at this
    rw [hzsum, hhom, h4]
    exact mul_lt_mul_of_pos_left (by linarith) ha

/-- A point `(a, b, g, y, z)`: weights, best value of type 0, payments of type 1, and
full-information value of type 1 minus what it gets. -/
abbrev Pt := Fin 5 → ℝ

/-- The invariant, strict as soon as type 1 pays something. -/
structure Good (p : Pt) : Prop where
  a0 : 0 ≤ p 0
  b0 : 0 ≤ p 1
  y0 : 0 ≤ p 3
  yz : p 3 ≤ p 4
  ir : p 4 ≤ loss1 (p 0) (p 1)
  g0 : 0 ≤ p 2
  gm : p 2 ≤ 3 / 10 * p 0 + 1 / 5 * p 1
  weak : Lp (p 0) (p 1) (p 4) - (p 4 - p 3) ≤ p 2
  strict : 0 < p 3 → Lp (p 0) (p 1) (p 4) - (p 4 - p 3) < p 2

def mkPt (a b g y z : ℝ) : Pt := ![a, b, g, y, z]

section
variable (a b g y z : ℝ)
@[simp] lemma mkPt0 : mkPt a b g y z 0 = a := rfl
@[simp] lemma mkPt1 : mkPt a b g y z 1 = b := rfl
@[simp] lemma mkPt2 : mkPt a b g y z 2 = g := rfl
@[simp] lemma mkPt3 : mkPt a b g y z 3 = y := rfl
@[simp] lemma mkPt4 : mkPt a b g y z 4 = z := rfl
end

lemma v0_nonneg {a b : ℝ} (hb : 0 ≤ b) : 0 ≤ v0 a b :=
  le_trans (by linarith) (le_max_left (b / 5) ((3 * a - 16 * b) / 10))

lemma v0_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : v0 a b ≤ 3 / 10 * a + 1 / 5 * b :=
  max_le (by linarith) (by linarith)

lemma good_leaf {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : Good (mkPt a b (v0 a b) 0 (loss1 a b)) := by
  have h := Lfull_early_exit_leaf ha hb
  unfold Lfull at h
  rw [zero_add] at h
  have hl : 0 ≤ loss1 a b := le_min (by linarith) (by linarith)
  exact ⟨ha, hb, le_rfl, hl, le_rfl, v0_nonneg hb, v0_le ha hb,
    by show Lp a b (loss1 a b) - (loss1 a b - 0) ≤ v0 a b
       rw [sub_zero]; exact h,
    fun h0 => absurd h0 (lt_irrefl 0)⟩

lemma Lp_zero : Lp 0 0 0 = 0 := by
  have := Lpeel_base_case (ρ_star := rhoStar) (a := 0) (b := 0) rhoStar_pos.le le_rfl
  simpa using this

lemma loss1_superadd (a b c d : ℝ) : loss1 a b + loss1 c d ≤ loss1 (a + c) (b + d) := by
  unfold loss1
  refine le_min ?_ ?_
  · have h1 := min_le_left (a/5) (27*b/10)
    have h2 := min_le_left (c/5) (27*d/10)
    linarith
  · have h1 := min_le_right (a/5) (27*b/10)
    have h2 := min_le_right (c/5) (27*d/10)
    linarith

/-- Closure under seller nodes: sums. -/
lemma good_sum {ι : Type*} (t : Finset ι) (p : ι → Pt) (h : ∀ i ∈ t, Good (p i)) :
    Good (∑ i ∈ t, p i) := by
  have app : ∀ j, (∑ i ∈ t, p i) j = ∑ i ∈ t, p i j := fun j => Finset.sum_apply _ _ _
  have hL : Lp (∑ i ∈ t, p i 0) (∑ i ∈ t, p i 1) (∑ i ∈ t, p i 4)
      ≤ ∑ i ∈ t, Lp (p i 0) (p i 1) (p i 4) :=
    Finset.le_sum_of_subadditive
      (fun q : ℝ × ℝ × ℝ => Lp q.1 q.2.1 q.2.2) Lp_zero.le
      (fun q r => Lpeel_subadd rhoStar_pos.le _ _ _ _ _ _) t (fun i => (p i 0, p i 1, p i 4))
      |> fun H => by simpa [Prod.fst_sum, Prod.snd_sum] using H
  have hloss : ∑ i ∈ t, loss1 (p i 0) (p i 1) ≤ loss1 (∑ i ∈ t, p i 0) (∑ i ∈ t, p i 1) := by
    have := Finset.le_sum_of_subadditive (fun q : ℝ × ℝ => -loss1 q.1 q.2)
      (le_of_eq (by simp [loss1]))
      (fun q r => by
        have := loss1_superadd q.1 q.2 r.1 r.2
        simp only [Prod.fst_add, Prod.snd_add]; linarith) t (fun i => (p i 0, p i 1))
    simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_neg_distrib] at this
    linarith
  have hsub : ∑ i ∈ t, (Lp (p i 0) (p i 1) (p i 4) - (p i 4 - p i 3))
      = (∑ i ∈ t, Lp (p i 0) (p i 1) (p i 4)) - (∑ i ∈ t, p i 4 - ∑ i ∈ t, p i 3) := by
    simp only [Finset.sum_sub_distrib]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [app]
  · exact Finset.sum_nonneg fun i hi => (h i hi).a0
  · exact Finset.sum_nonneg fun i hi => (h i hi).b0
  · exact Finset.sum_nonneg fun i hi => (h i hi).y0
  · exact Finset.sum_le_sum fun i hi => (h i hi).yz
  · exact le_trans (Finset.sum_le_sum fun i hi => (h i hi).ir) hloss
  · exact Finset.sum_nonneg fun i hi => (h i hi).g0
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi => (h i hi).gm
  · have := Finset.sum_le_sum fun i hi => (h i hi).weak
    rw [hsub] at this
    linarith
  · intro hy
    obtain ⟨j, hj, hjy⟩ : ∃ j ∈ t, 0 < p j 3 := by
      by_contra hc
      push Not at hc
      exact absurd hy (not_lt.mpr (Finset.sum_nonpos hc))
    have := Finset.sum_lt_sum (fun i hi => (h i hi).weak) ⟨j, hj, (h j hj).strict hjy⟩
    rw [hsub] at this
    linarith

/-- Closure under transfer nodes: `D` is paid by type 1, `E` by type 0. -/
lemma good_transfer {a b g y z D E : ℝ} (h : Good (mkPt a b g y z)) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hED : E ≤ 2 * D) (hrel : E * (2 * a + 3 * b) = D * (3 * a + 2 * b))
    (hir : z + D ≤ loss1 a b) : Good (mkPt a b (max (v0 a b) (g - E)) (y + D) (z + D)) := by
  obtain ⟨ha, hb, hy, hyz, _, hg0, hgm, hw, hst⟩ := h
  simp only [mkPt0, mkPt1, mkPt2, mkPt3, mkPt4] at ha hb hy hyz hg0 hgm hw hst
  have key : (Lp a b (z + D) - (z - y) ≤ max (v0 a b) (g - E)) ∧
      (0 < y + D → Lp a b (z + D) - (z - y) < max (v0 a b) (g - E)) := by
    rcases eq_or_lt_of_le hD with hD0 | hDpos
    · have hE0 : E = 0 := by linarith
      subst hE0
      rw [← hD0]
      simp only [add_zero, sub_zero]
      exact ⟨le_trans hw (le_max_right _ _), fun hy' => lt_of_lt_of_le (hst hy') (le_max_right _ _)⟩
    · have hz : 0 ≤ z := le_trans hy hyz
      have haa : 0 < a := by
        have h1 : loss1 a b ≤ a / 5 := min_le_left _ _
        linarith
      have hden : 0 < 2 * a + 3 * b := by linarith
      have hE' : ((3*a+2*b)/(2*a+3*b)) * D = E := by
        rw [div_mul_eq_mul_div, div_eq_iff hden.ne']
        linarith
      have : Lp a b (z + D) - (z - y) < max (v0 a b) (g - E) := by
        rcases payment_strict haa hb hz hDpos hir with h1 | h1
        · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
        · rw [hE'] at h1
          exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
      exact ⟨this.le, fun _ => this⟩
  have hsimp : z + D - (y + D) = z - y := by ring
  refine ⟨ha, hb, by simp only [mkPt3]; linarith, by simp only [mkPt3, mkPt4]; linarith, hir,
    le_trans (v0_nonneg hb) (le_max_left _ _), max_le (v0_le ha hb) (by
      show g - E ≤ 3 / 10 * a + 1 / 5 * b
      linarith), ?_, ?_⟩
  · simp only [mkPt0, mkPt1, mkPt2, mkPt3, mkPt4, hsimp]; exact key.1
  · simp only [mkPt0, mkPt1, mkPt2, mkPt3, mkPt4, hsimp]; exact key.2

/-- Root bound: every good point at weights `(1, 1)` gives less than `R*`. -/
lemma good_root {p : Pt} (h : Good p) (ha : p 0 = 1) (hb : p 1 = 1) (hg : 1 / 5 ≤ p 2) :
    p 3 + 1 / 2 - p 2 < RStar := by
  have hR := RStar_bounds.1
  rcases eq_or_lt_of_le h.y0 with hy | hy
  · rw [← hy]; linarith
  · have hst := h.strict hy
    have hir := h.ir
    rw [ha, hb] at hst hir
    have h15 : loss1 1 1 = 1 / 5 := by unfold loss1; norm_num
    rw [h15] at hir
    have hmono := sub_Lpeel_mono hir
    have hroot := dual_root_gives_RStar
    unfold Lp at hst
    linarith

/-! ## 4. Reduced trees -/

/-- A tree with seller and transfer nodes only. -/
inductive RTree : Type
  | leaf : RTree
  | seller (n : ℕ) (ψ : Fin 2 → Fin n → ℝ) (child : Fin n → RTree) : RTree
  | transfer (t : ℝ) (child : RTree) : RTree

namespace RTree

def WF : RTree → Prop
  | leaf => True
  | seller _ ψ c => (∀ ω i, 0 ≤ ψ ω i) ∧ (∀ ω, ∑ i, ψ ω i = 1) ∧ ∀ i, (c i).WF
  | transfer _ c => c.WF

def NPT : RTree → Prop
  | leaf => True
  | seller _ _ c => ∀ i, (c i).NPT
  | transfer t c => 0 ≤ t ∧ c.NPT

def height : RTree → ℕ
  | leaf => 0
  | seller _ _ c => (Finset.univ.sup fun i => (c i).height) + 1
  | transfer _ c => c.height + 1

/-- Value of a type that always pays. -/
noncomputable def follow (θ : Fin 2) : RTree → W → ℝ
  | leaf, w => act θ w
  | seller _ ψ c, w => ∑ i, follow θ (c i) (fun ω => w ω * ψ ω i)
  | transfer t c, w => follow θ c w - t * mass θ w

/-- Payments of a type that always pays. -/
noncomputable def paid (θ : Fin 2) : RTree → W → ℝ
  | leaf, _ => 0
  | seller _ ψ c, w => ∑ i, paid θ (c i) (fun ω => w ω * ψ ω i)
  | transfer t c, w => t * mass θ w + paid θ c w

/-- Best value of type `θ`, who may quit before any transfer. -/
noncomputable def best (θ : Fin 2) : RTree → W → ℝ
  | leaf, w => act θ w
  | seller _ ψ c, w => ∑ i, best θ (c i) (fun ω => w ω * ψ ω i)
  | transfer t c, w => max (act θ w) (best θ c w - t * mass θ w)

end RTree

/-- Truthful reporting and paying everything is optimal; `T θ` is the tree for report `θ`. -/
def IC (T : Fin 2 → RTree) : Prop :=
  ∀ θ θ', (T θ').best θ one ≤ (T θ).follow θ one

noncomputable def redRevenue (T : Fin 2 → RTree) : ℝ := ∑ θ, (T θ).paid θ one

lemma act_eq (θ : Fin 2) (w : W) :
    act θ w = max (mu θ 1 * w 1) (mu θ 0 * w 0 - 8 * (mu θ 1 * w 1)) := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have h0 : ∑ ω, mu θ ω * w ω * util θ ω 0 = mu θ 1 * w 1 := by
    simp [Fin.sum_univ_two, util]
  have h1 : ∑ ω, mu θ ω * w ω * util θ ω 1 = mu θ 0 * w 0 - 8 * (mu θ 1 * w 1) := by
    simp [Fin.sum_univ_two, util]; ring
  rw [← h1, ← h0]
  unfold act
  apply le_antisymm
  · apply Finset.sup'_le
    intro a _
    fin_cases a
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup' (fun a => ∑ ω, mu θ ω * w ω * util θ ω a) (Finset.mem_univ 0))
      (Finset.le_sup' (fun a => ∑ ω, mu θ ω * w ω * util θ ω a) (Finset.mem_univ 1))

lemma mass_eq (θ : Fin 2) (w : W) : mass θ w = mu θ 0 * w 0 + mu θ 1 * w 1 := by
  simp [mass, Fin.sum_univ_two]

lemma act0_eq (w : W) : act 0 w = v0 (w 0) (w 1) := by
  rw [act_eq]; unfold v0; congr 1 <;> simp [mu] <;> ring

lemma act1_eq (w : W) : act 1 w = mass 1 w - loss1 (w 0) (w 1) := by
  rw [act_eq, mass_eq]
  have e0 : mu 1 0 = 2 / 10 := by simp [mu]
  have e1 : mu 1 1 = 3 / 10 := by simp [mu]
  unfold loss1
  rw [e0, e1]
  rcases le_total (w 0 / 5) (27 * w 1 / 10) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

lemma mass_sum {n : ℕ} (θ : Fin 2) (w : W) {ψ : Fin 2 → Fin n → ℝ} (h : ∀ ω, ∑ i, ψ ω i = 1) :
    ∑ i, mass θ (fun ω => w ω * ψ ω i) = mass θ w := by
  simp only [mass_eq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, h, h, mul_one, mul_one]

lemma sum_weights {n : ℕ} (w : W) {ψ : Fin 2 → Fin n → ℝ} (h : ∀ ω, ∑ i, ψ ω i = 1) (ω : Fin 2) :
    ∑ i, w ω * ψ ω i = w ω := by
  rw [← Finset.mul_sum, h, mul_one]

/-- Splitting by a seller node does not lower the value of acting (convexity). -/
lemma act_le_sum {n : ℕ} (θ : Fin 2) (w : W) {ψ : Fin 2 → Fin n → ℝ} (h : ∀ ω, ∑ i, ψ ω i = 1) :
    act θ w ≤ ∑ i, act θ (fun ω => w ω * ψ ω i) := by
  unfold act
  apply Finset.sup'_le
  intro a ha
  have : ∑ ω, mu θ ω * w ω * util θ ω a
      = ∑ i, ∑ ω, mu θ ω * (w ω * ψ ω i) * util θ ω a := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    conv_lhs => rw [← sum_weights w h ω]
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [this]
  exact Finset.sum_le_sum fun i _ =>
    Finset.le_sup' (fun a => ∑ ω, mu θ ω * (w ω * ψ ω i) * util θ ω a) ha

lemma act_le_best (θ : Fin 2) (T : RTree) (hT : T.WF) (w : W) : act θ w ≤ T.best θ w := by
  induction T generalizing w with
  | leaf => exact le_of_eq rfl
  | seller n ψ c ih =>
      exact le_trans (act_le_sum θ w hT.2.1) (Finset.sum_le_sum fun i _ => ih i (hT.2.2 i) _)
  | transfer t c _ => exact le_max_left _ _

lemma follow_le_best (θ : Fin 2) (T : RTree) (w : W) : T.follow θ w ≤ T.best θ w := by
  induction T generalizing w with
  | leaf => exact le_of_eq rfl
  | seller n ψ c ih => exact Finset.sum_le_sum fun i _ => ih i _
  | transfer t c ih =>
      refine le_trans ?_ (le_max_right _ _)
      simp only [RTree.follow]
      linarith [ih w]

lemma follow_add_paid_le (θ : Fin 2) (T : RTree) (hT : T.WF) (w : W) (hw : ∀ ω, 0 ≤ w ω) :
    T.follow θ w + T.paid θ w ≤ mass θ w := by
  induction T generalizing w with
  | leaf =>
      simp only [RTree.follow, RTree.paid, add_zero, act_eq, mass_eq]
      have hmu : ∀ ω, 0 ≤ mu θ ω := fun ω => by unfold mu; split <;> norm_num
      have h0 := mul_nonneg (hmu 0) (hw 0)
      have h1 := mul_nonneg (hmu 1) (hw 1)
      exact max_le (by linarith) (by linarith)
  | seller n ψ c ih =>
      simp only [RTree.follow, RTree.paid]
      rw [← Finset.sum_add_distrib, ← mass_sum θ w hT.2.1]
      exact Finset.sum_le_sum fun i _ =>
        ih i (hT.2.2 i) _ fun ω => mul_nonneg (hw ω) (hT.1 ω i)
  | transfer t c ih =>
      simp only [RTree.follow, RTree.paid]
      linarith [ih hT w hw]

/-- The point of a tree at weight `w`. -/
noncomputable def pt (T : RTree) (w : W) : Pt :=
  mkPt (w 0) (w 1) (T.best 0 w) (T.paid 1 w) (mass 1 w - T.follow 1 w)

lemma pt_seller {n : ℕ} (ψ : Fin 2 → Fin n → ℝ) (c : Fin n → RTree) (w : W)
    (h : ∀ ω, ∑ i, ψ ω i = 1) :
    pt (.seller n ψ c) w = ∑ i, pt (c i) (fun ω => w ω * ψ ω i) := by
  funext j
  rw [Finset.sum_apply]
  fin_cases j <;> simp [pt, mkPt, RTree.best, RTree.paid, RTree.follow, sum_weights w h,
    Finset.sum_sub_distrib, mass_sum 1 w h]

lemma stays_seller {n : ℕ} {ψ : Fin 2 → Fin n → ℝ} {c : Fin n → RTree} {w : W}
    (hs : (RTree.seller n ψ c).follow 1 w = (RTree.seller n ψ c).best 1 w) (i : Fin n) :
    (c i).follow 1 (fun ω => w ω * ψ ω i) = (c i).best 1 (fun ω => w ω * ψ ω i) := by
  simp only [RTree.follow, RTree.best] at hs
  exact (Finset.sum_eq_sum_iff_of_le fun j _ => follow_le_best 1 (c j) _).mp hs i
    (Finset.mem_univ i)

lemma stays_transfer {t : ℝ} {c : RTree} {w : W}
    (hs : (RTree.transfer t c).follow 1 w = (RTree.transfer t c).best 1 w) :
    c.follow 1 w = c.best 1 w ∧ act 1 w ≤ c.follow 1 w - t * mass 1 w := by
  simp only [RTree.follow, RTree.best] at hs
  have h1 := le_max_left (act 1 w) (c.best 1 w - t * mass 1 w)
  have h2 := le_max_right (act 1 w) (c.best 1 w - t * mass 1 w)
  exact ⟨le_antisymm (follow_le_best 1 c w) (by linarith), by linarith⟩

lemma mass_nonneg' (θ : Fin 2) {w : W} (hw : ∀ ω, 0 ≤ w ω) : 0 ≤ mass θ w :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (by unfold mu; split <;> norm_num) (hw ω)

/-- The data of a transfer node at weight `w`. -/
lemma transfer_data {t : ℝ} {c : RTree} {w : W} (ht : 0 ≤ t) (hw : ∀ ω, 0 ≤ w ω)
    (hs : (RTree.transfer t c).follow 1 w = (RTree.transfer t c).best 1 w) :
    0 ≤ t * mass 1 w ∧ 0 ≤ t * mass 0 w ∧ t * mass 0 w ≤ 2 * (t * mass 1 w) ∧
      t * mass 0 w * (2 * w 0 + 3 * w 1) = t * mass 1 w * (3 * w 0 + 2 * w 1) ∧
      mass 1 w - c.follow 1 w + t * mass 1 w ≤ loss1 (w 0) (w 1) ∧
      pt (.transfer t c) w = mkPt (w 0) (w 1) (max (v0 (w 0) (w 1)) (c.best 0 w - t * mass 0 w))
        (c.paid 1 w + t * mass 1 w) (mass 1 w - c.follow 1 w + t * mass 1 w) := by
  have m0 : mass 0 w = 3 / 10 * w 0 + 2 / 10 * w 1 := by rw [mass_eq]; simp [mu]
  have m1 : mass 1 w = 2 / 10 * w 0 + 3 / 10 * w 1 := by rw [mass_eq]; simp [mu]
  have hm : mass 0 w ≤ 2 * mass 1 w := by rw [m0, m1]; linarith [hw 0, hw 1]
  refine ⟨mul_nonneg ht (mass_nonneg' 1 hw), mul_nonneg ht (mass_nonneg' 0 hw),
    by nlinarith, by rw [m0, m1]; ring, ?_, ?_⟩
  · have h := (stays_transfer hs).2
    rw [act1_eq] at h
    linarith
  · unfold pt
    simp only [RTree.best, RTree.paid, RTree.follow, act0_eq]
    congr 1
    · ring
    · ring

lemma good_tree (T : RTree) (hwf : T.WF) (hnpt : T.NPT) (w : W) (hw : ∀ ω, 0 ≤ w ω)
    (hs : T.follow 1 w = T.best 1 w) : Good (pt T w) := by
  induction T generalizing w with
  | leaf =>
      have : pt .leaf w = mkPt (w 0) (w 1) (v0 (w 0) (w 1)) 0 (loss1 (w 0) (w 1)) := by
        unfold pt
        simp only [RTree.best, RTree.paid, RTree.follow, act0_eq, act1_eq, sub_sub_cancel]
      rw [this]
      exact good_leaf (hw 0) (hw 1)
  | seller n ψ c ih =>
      rw [pt_seller ψ c w hwf.2.1]
      exact good_sum _ _ fun i _ => ih i (hwf.2.2 i) (hnpt i) _
        (fun ω => mul_nonneg (hw ω) (hwf.1 ω i)) (stays_seller hs i)
  | transfer t c ih =>
      obtain ⟨hD, hE, hED, hrel, hir, heq⟩ := transfer_data hnpt.1 hw hs
      rw [heq]
      exact good_transfer (ih hwf hnpt.2 w hw (stays_transfer hs).1) hD hE hED hrel hir

/-- Revenue of an incentive compatible reduced mechanism is at most the root expression. -/
lemma red_root (T : Fin 2 → RTree) (hwf : ∀ θ, (T θ).WF) (hic : IC T) :
    (T 1).follow 1 one = (T 1).best 1 one ∧ (pt (T 1) one) 0 = 1 ∧ (pt (T 1) one) 1 = 1 ∧
      1 / 5 ≤ (pt (T 1) one) 2 ∧
      redRevenue T ≤ (pt (T 1) one) 3 + 1 / 2 - (pt (T 1) one) 2 := by
  refine ⟨le_antisymm (follow_le_best _ _ _) (hic 1 1), rfl, rfl, ?_, ?_⟩
  · have h := act_le_best 0 (T 1) (hwf 1) one
    rw [act0_eq] at h
    have : (1 / 5 : ℝ) ≤ v0 (one 0) (one 1) := le_trans (by norm_num [one]) (le_max_left _ _)
    simp [pt, mkPt]
    linarith
  · have h1 := hic 0 1
    have h2 := follow_add_paid_le 0 (T 0) (hwf 0) one (fun _ => by norm_num [one])
    have h3 : mass 0 one = 1 / 2 := by rw [mass_eq]; norm_num [mu, one]
    simp [pt, mkPt, redRevenue, Fin.sum_univ_two]
    linarith

/-- **Upper bound for reduced trees**: strictly below `R*`. -/
theorem reduced_revenue_lt (T : Fin 2 → RTree) (hwf : ∀ θ, (T θ).WF) (hnpt : (T 1).NPT)
    (hic : IC T) : redRevenue T < RStar := by
  obtain ⟨hs, ha, hb, hg, hr⟩ := red_root T hwf hic
  have hgood := good_tree (T 1) (hwf 1) hnpt one (fun _ => by norm_num [one]) hs
  exact lt_of_le_of_lt hr (good_root hgood ha hb hg)

/-! ## 5. Reduction from general protocols -/

lemma act_smul (θ : Fin 2) (w : W) {k : ℝ} (hk : 0 ≤ k) :
    act θ (fun ω => w ω * k) = k * act θ w := by
  simp only [act_eq]
  rw [mul_max_of_nonneg _ _ hk]
  congr 1 <;> ring

lemma mass_smul (θ : Fin 2) (w : W) (k : ℝ) : mass θ (fun ω => w ω * k) = k * mass θ w := by
  simp only [mass_eq]; ring

lemma swapk (w : W) (k : ℝ) {n : ℕ} (ψ : Fin 2 → Fin n → ℝ) (i : Fin n) :
    (fun ω => w ω * k * ψ ω i) = (fun ω => (w ω * ψ ω i) * k) := by
  funext ω; ring

lemma value_smul (θ : Fin 2) {k : ℝ} (hk : 0 ≤ k) (P : Protocol) (s : Strategy P) (w : W) :
    value θ P s (fun ω => w ω * k) = k * value θ P s w := by
  induction s generalizing w with
  | leaf => exact act_smul θ w hk
  | seller next ih =>
      simp only [value]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [swapk, ih]
  | buyer p next ih =>
      simp only [value, act_smul θ w hk, ih]
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ => by ring
  | transfer q next ih =>
      simp only [value, act_smul θ w hk, ih, mass_smul]
      ring

lemma pays_smul (θ : Fin 2) (k : ℝ) (P : Protocol) (s : Strategy P) (w : W) :
    pays θ P s (fun ω => w ω * k) = k * pays θ P s w := by
  induction s generalizing w with
  | leaf => simp [pays]
  | seller next ih =>
      simp only [pays]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [swapk, ih]
  | buyer p next ih =>
      simp only [pays, ih]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  | transfer q next ih =>
      simp only [pays, ih, mass_smul]
      ring

lemma best_smul (θ : Fin 2) {k : ℝ} (hk : 0 ≤ k) (T : RTree) (w : W) :
    T.best θ (fun ω => w ω * k) = k * T.best θ w := by
  induction T generalizing w with
  | leaf => exact act_smul θ w hk
  | seller n ψ c ih =>
      simp only [RTree.best]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [swapk, ih]
  | transfer t c ih =>
      simp only [RTree.best, act_smul θ w hk, ih, mass_smul]
      rw [mul_max_of_nonneg _ _ hk]
      congr 1; ring

/-- The reduced tree of one type: its buyer moves are drawn by the seller, independently of `ω`;
a quit becomes a leaf. -/
def reduce : (P : Protocol) → Strategy P → RTree
  | .leaf, _ => .leaf
  | .seller n ψ c, .seller s => .seller n ψ (fun i => reduce (c i) (s i))
  | .buyer n c, .buyer p s =>
      .seller (n + 1) (fun _ i => Fin.cases (p none) (fun j => p (some j)) i)
        (fun i => Fin.cases (motive := fun _ => RTree) .leaf (fun j => reduce (c j) (s j)) i)
  | .transfer t c, .transfer q s =>
      .seller 2 (fun _ i => if i = 0 then 1 - q else q)
        (fun i => if i = 0 then .leaf else .transfer t (reduce c s))

lemma reduce_follow (θ : Fin 2) (P : Protocol) (s : Strategy P) (hs : s.Valid) (w : W) :
    (reduce P s).follow θ w = value θ P s w := by
  induction s generalizing w with
  | leaf => rfl
  | seller next ih =>
      simp only [reduce, RTree.follow, value]
      exact Finset.sum_congr rfl fun i _ => ih i (hs i) _
  | buyer p next ih =>
      obtain ⟨hp, _, hn⟩ := hs
      simp only [reduce, RTree.follow, value, Fin.sum_univ_succ (n := _), Fin.cases_zero,
        Fin.cases_succ]
      rw [act_smul θ w (hp none)]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by
        rw [ih i (hn i), value_smul θ (hp _)])
  | transfer q next ih =>
      obtain ⟨h0, h1, hn⟩ := hs
      simp only [reduce, RTree.follow, value, Fin.sum_univ_two, ite_true,
        show (1 : Fin 2) ≠ 0 by decide, ite_false]
      rw [act_smul θ w (by linarith), ih hn, value_smul θ h0, mass_smul]
      ring

lemma reduce_paid (θ : Fin 2) (P : Protocol) (s : Strategy P) (w : W) :
    (reduce P s).paid θ w = pays θ P s w := by
  induction s generalizing w with
  | leaf => rfl
  | seller next ih =>
      simp only [reduce, RTree.paid, pays]
      exact Finset.sum_congr rfl fun i _ => ih i _
  | buyer p next ih =>
      simp only [reduce, RTree.paid, pays, Fin.sum_univ_succ (n := _), Fin.cases_zero,
        Fin.cases_succ, zero_add]
      exact Finset.sum_congr rfl fun i _ => by rw [ih i, pays_smul]
  | transfer q next ih =>
      simp only [reduce, RTree.paid, pays, Fin.sum_univ_two, ite_true,
        show (1 : Fin 2) ≠ 0 by decide, ite_false, zero_add]
      rw [ih, pays_smul, mass_smul]
      ring

lemma reduce_wf (P : Protocol) (s : Strategy P) (hP : P.WF) (hs : s.Valid) : (reduce P s).WF := by
  induction s with
  | leaf => trivial
  | seller next ih =>
      exact ⟨hP.1, hP.2.1, fun i => ih i (hP.2.2 i) (hs i)⟩
  | buyer p next ih =>
      obtain ⟨hp, hsum, hn⟩ := hs
      refine ⟨fun _ i => ?_, fun _ => ?_, fun i => ?_⟩
      · refine Fin.cases ?_ (fun j => ?_) i
        · simpa using hp none
        · simpa using hp (some j)
      · rw [Fin.sum_univ_succ]
        rw [Fintype.sum_option] at hsum
        simpa using hsum
      · refine Fin.cases ?_ (fun j => ?_) i
        · simp [RTree.WF]
        · simpa using ih j (hP.2 j) (hn j)
  | transfer q next ih =>
      obtain ⟨h0, h1, hn⟩ := hs
      refine ⟨fun _ i => ?_, fun _ => ?_, fun i => ?_⟩
      · show 0 ≤ (if i = 0 then 1 - q else q)
        split <;> linarith
      · simp [Fin.sum_univ_two]
      · show (if i = 0 then RTree.leaf else RTree.transfer _ (reduce _ next)).WF
        split
        · trivial
        · exact ih hP hn

lemma reduce_npt (P : Protocol) (s : Strategy P) (hP : P.NPT) : (reduce P s).NPT := by
  induction s with
  | leaf => trivial
  | seller next ih => exact fun i => ih i (hP i)
  | buyer p next ih =>
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [RTree.NPT]
      · simpa using ih j (hP j)
  | transfer q next ih =>
      intro i
      simp only
      split
      · trivial
      · exact ⟨hP.1, ih hP.2⟩

/-- A buyer of any type facing the reduced tree of `s` can do no better than some strategy in the
original protocol. -/
lemma reduce_best (θ : Fin 2) (P : Protocol) (s : Strategy P) (hs : s.Valid) (w : W) :
    ∃ s' : Strategy P, s'.Valid ∧ (reduce P s).best θ w ≤ value θ P s' w := by
  induction s generalizing w with
  | leaf => exact ⟨.leaf, trivial, le_of_eq rfl⟩
  | seller next ih =>
      choose f hf hle using fun i => ih i (hs i) (fun ω => w ω * _)
      exact ⟨.seller f, hf, Finset.sum_le_sum fun i _ => hle i⟩
  | buyer p next ih =>
      obtain ⟨hp, hsum, hn⟩ := hs
      choose f hf hle using fun i => ih i (hn i) w
      refine ⟨.buyer p f, ⟨hp, hsum, hf⟩, ?_⟩
      simp only [reduce, RTree.best, value, Fin.sum_univ_succ (n := _), Fin.cases_zero,
        Fin.cases_succ]
      rw [act_smul θ w (hp none)]
      refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
      rw [best_smul θ (hp _)]
      exact mul_le_mul_of_nonneg_left (hle i) (hp _)
  | @transfer t c q next ih =>
      obtain ⟨h0, h1, hn⟩ := hs
      obtain ⟨f, hf, hle⟩ := ih hn w
      have hbest : (reduce (.transfer t c) (.transfer q next)).best θ w
          = (1 - q) * act θ w + q * max (act θ w) ((reduce c next).best θ w - t * mass θ w) := by
        simp only [reduce, RTree.best, Fin.sum_univ_two, ite_true,
          show (1 : Fin 2) ≠ 0 by decide, ite_false]
        rw [act_smul θ w (by linarith), act_smul θ w h0, best_smul θ h0, mass_smul,
          mul_max_of_nonneg _ _ h0]
        congr 2; ring
      by_cases hc : act θ w ≤ value θ c f w - t * mass θ w
      · refine ⟨.transfer q f, ⟨h0, h1, hf⟩, ?_⟩
        rw [hbest]
        simp only [value]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (max_le hc (by linarith)) h0)
      · refine ⟨.transfer 0 f, ⟨le_rfl, zero_le_one, hf⟩, ?_⟩
        rw [hbest]
        simp only [value, sub_zero, one_mul, zero_mul, add_zero]
        have : max (act θ w) ((reduce c next).best θ w - t * mass θ w) ≤ act θ w :=
          max_le le_rfl (by push Not at hc; linarith)
        have := mul_le_mul_of_nonneg_left this h0
        linarith

/-- **Reduction** (Theorem 2.6 extended to quitting). -/
theorem reduction {P : Protocol} {φ : Fin 2 → Strategy P} (h : Admissible P φ) :
    ∃ T : Fin 2 → RTree, (∀ θ, (T θ).WF) ∧ (∀ θ, (T θ).NPT) ∧ IC T ∧
      redRevenue T = revenue P φ ∧ ∀ θ, T θ = reduce P (φ θ) := by
  refine ⟨fun θ => reduce P (φ θ), fun θ => reduce_wf P _ h.wf (h.valid θ),
    fun θ => reduce_npt P _ h.npt, ?_, ?_, fun _ => rfl⟩
  · intro θ θ'
    obtain ⟨s', hs', hle⟩ := reduce_best θ P (φ θ') (h.valid θ') one
    rw [reduce_follow θ P (φ θ) (h.valid θ)]
    exact le_trans hle (h.optimal θ s' hs')
  · exact Finset.sum_congr rfl fun θ _ => reduce_paid θ P (φ θ) one

/-- **Upper bound** for all protocols. -/
theorem revenue_lt_RStar {P : Protocol} {φ : Fin 2 → Strategy P} (h : Admissible P φ) :
    revenue P φ < RStar := by
  obtain ⟨T, hwf, hnpt, hic, hrev, _⟩ := reduction h
  rw [← hrev]
  exact reduced_revenue_lt T hwf (hnpt 1) hic

/-! ## 6. Lower bound -/

/-- A reduced tree read as a protocol. -/
def embed : RTree → Protocol
  | .leaf => .leaf
  | .seller n ψ c => .seller n ψ (fun i => embed (c i))
  | .transfer t c => .transfer t (embed c)

/-- Pay every transfer. -/
def payAll : (T : RTree) → Strategy (embed T)
  | .leaf => .leaf
  | .seller _ _ c => .seller (fun i => payAll (c i))
  | .transfer _ c => .transfer 1 (payAll c)

lemma embed_wf (T : RTree) (h : T.WF) : (embed T).WF := by
  induction T with
  | leaf => trivial
  | seller n ψ c ih => exact ⟨h.1, h.2.1, fun i => ih i (h.2.2 i)⟩
  | transfer t c ih => exact ih h

lemma embed_npt (T : RTree) (h : T.NPT) : (embed T).NPT := by
  induction T with
  | leaf => trivial
  | seller n ψ c ih => exact fun i => ih i (h i)
  | transfer t c ih => exact ⟨h.1, ih h.2⟩

lemma payAll_valid (T : RTree) : (payAll T).Valid := by
  induction T with
  | leaf => trivial
  | seller n ψ c ih => exact ih
  | transfer t c ih => exact ⟨zero_le_one, le_rfl, ih⟩

lemma payAll_value (θ : Fin 2) (T : RTree) (w : W) :
    value θ (embed T) (payAll T) w = T.follow θ w := by
  induction T generalizing w with
  | leaf => rfl
  | seller n ψ c ih => exact Finset.sum_congr rfl fun i _ => ih i _
  | transfer t c ih =>
      show (1 - 1) * act θ w + 1 * (value θ (embed c) (payAll c) w - t * mass θ w) = _
      rw [ih]; simp [RTree.follow]

lemma payAll_pays (θ : Fin 2) (T : RTree) (w : W) :
    pays θ (embed T) (payAll T) w = T.paid θ w := by
  induction T generalizing w with
  | leaf => rfl
  | seller n ψ c ih => exact Finset.sum_congr rfl fun i _ => ih i _
  | transfer t c ih =>
      show 1 * (t * mass θ w + pays θ (embed c) (payAll c) w) = _
      rw [ih]; simp [RTree.paid]

lemma value_embed_le (θ : Fin 2) (T : RTree) (s : Strategy (embed T)) (hs : s.Valid) (w : W) :
    value θ (embed T) s w ≤ T.best θ w := by
  induction T generalizing w with
  | leaf => cases s; exact le_of_eq rfl
  | seller n ψ c ih =>
      cases s with
      | seller next => exact Finset.sum_le_sum fun i _ => ih i (next i) (hs i) _
  | transfer t c ih =>
      cases s with
      | transfer q next =>
          obtain ⟨h0, h1, hn⟩ := hs
          show (1 - q) * act θ w + q * (value θ (embed c) next w - t * mass θ w)
            ≤ max (act θ w) (c.best θ w - t * mass θ w)
          have e1 := le_max_left (act θ w) (c.best θ w - t * mass θ w)
          have e2 := le_max_right (act θ w) (c.best θ w - t * mass θ w)
          have e3 := ih next hn w
          have m1 := mul_le_mul_of_nonneg_left e1 (sub_nonneg.mpr h1)
          have m2 := mul_le_mul_of_nonneg_left
            (show value θ (embed c) next w - t * mass θ w
              ≤ max (act θ w) (c.best θ w - t * mass θ w) by linarith) h0
          linarith

/-- An incentive compatible reduced mechanism is a protocol of the model with the same revenue. -/
theorem extractable_of_IC (T : Fin 2 → RTree) (hwf : ∀ θ, (T θ).WF) (hnpt : ∀ θ, (T θ).NPT)
    (hic : IC T) : Extractable (redRevenue T) := by
  let P : Protocol := .buyer 2 (fun i => embed (T i))
  let φ : Fin 2 → Strategy P := fun θ =>
    .buyer (fun o => if o = some θ then 1 else 0) (fun i => payAll (T i))
  have hval : ∀ θ, value θ P (φ θ) one = (T θ).follow θ one := by
    intro θ
    show (if (none : Option (Fin 2)) = some θ then (1:ℝ) else 0) * act θ one +
      ∑ i : Fin 2, (if some i = some θ then (1:ℝ) else 0) *
        value θ (embed (T i)) (payAll (T i)) one = _
    simp [payAll_value]
  have hpays : ∀ θ, pays θ P (φ θ) one = (T θ).paid θ one := by
    intro θ
    show ∑ i : Fin 2, (if some i = some θ then (1:ℝ) else 0) *
        pays θ (embed (T i)) (payAll (T i)) one = _
    simp [payAll_pays]
  refine ⟨P, φ, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨by norm_num, fun i => embed_wf _ (hwf i)⟩
  · exact fun i => embed_npt _ (hnpt i)
  · intro θ
    refine ⟨fun o => by dsimp only; split <;> norm_num, ?_, fun i => payAll_valid _⟩
    rw [Fintype.sum_option]
    simp
  · intro θ s hs
    rw [hval]
    change Strategy (Protocol.buyer 2 (fun i => embed (T i))) at s
    cases s with
    | buyer p next =>
      obtain ⟨hp, hsum, hn⟩ := hs
      show p none * act θ one + ∑ i : Fin 2, p (some i) * value θ (embed (T i)) (next i) one
        ≤ (T θ).follow θ one
      have hact : act θ one ≤ (T θ).follow θ one :=
        le_trans (act_le_best θ (T θ) (hwf θ) one) (hic θ θ)
      have h1 := mul_le_mul_of_nonneg_left hact (hp none)
      have h2 : ∑ i : Fin 2, p (some i) * value θ (embed (T i)) (next i) one
          ≤ ∑ i : Fin 2, p (some i) * (T θ).follow θ one :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (le_trans (value_embed_le θ (T i) (next i) (hn i) one) (hic θ i)) (hp _)
      rw [Fintype.sum_option] at hsum
      rw [← Finset.sum_mul] at h2
      have : p none * (T θ).follow θ one + (∑ i, p (some i)) * (T θ).follow θ one
          = (T θ).follow θ one := by rw [← add_mul, hsum, one_mul]
      linarith
  · exact le_of_eq (Finset.sum_congr rfl fun θ _ => (hpays θ).symm)

/-! ### The ladder -/

def reveal : RTree := .seller 2 (fun ω i => if ω = i then 1 else 0) (fun _ => .leaf)

/-- Keep the path (child 0) with probability 1 in state 0 and `p` in state 1. -/
def peel (p : ℝ) (next : RTree) : RTree :=
  .seller 2 (fun ω i => if i = 0 then (if ω = 0 then 1 else p) else (if ω = 0 then 0 else 1 - p))
    (fun i => if i = 0 then next else .leaf)

noncomputable def inc (h : ℝ) (i : ℕ) : ℝ := (9 / 5) * h / s (i * h)

noncomputable def node (h : ℝ) : ℕ → RTree
  | 0 => reveal
  | i + 1 => .transfer (inc h (i + 1) / ((2 + 3 * ((i + 1 : ℕ) * h)) / 10))
      (peel (((i : ℕ) * h) / ((i + 1 : ℕ) * h)) (node h i))

noncomputable def paySum (h : ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => paySum h i + inc h (i + 1)

noncomputable def T1 (ρ : ℝ) (k : ℕ) : RTree := peel ρ (node (ρ / k) k)

noncomputable def T0 (ρ : ℝ) : RTree := .transfer (18 * ρ / 5) reveal

noncomputable def vec (a b : ℝ) : W := fun ω => if ω = 0 then a else b

lemma vec0 (a b : ℝ) : vec a b 0 = a := rfl
lemma vec1 (a b : ℝ) : vec a b 1 = b := rfl

lemma one_eq : one = vec 1 1 := by funext ω; fin_cases ω <;> rfl

lemma act_vec (θ : Fin 2) (a b : ℝ) :
    act θ (vec a b) = max (mu θ 1 * b) (mu θ 0 * a - 8 * (mu θ 1 * b)) := by rw [act_eq]; rfl

lemma mass_vec (θ : Fin 2) (a b : ℝ) : mass θ (vec a b) = mu θ 0 * a + mu θ 1 * b := by
  rw [mass_eq]; rfl

lemma mu_nonneg (θ ω : Fin 2) : 0 ≤ mu θ ω := by unfold mu; split <;> norm_num

lemma act_left (θ : Fin 2) {a : ℝ} (ha : 0 ≤ a) : act θ (vec a 0) = mu θ 0 * a := by
  rw [act_vec, mul_zero, mul_zero, sub_zero, max_eq_right (mul_nonneg (mu_nonneg _ _) ha)]

lemma act_right (θ : Fin 2) {b : ℝ} (hb : 0 ≤ b) : act θ (vec 0 b) = mu θ 1 * b := by
  have := mul_nonneg (mu_nonneg θ 1) hb
  rw [act_vec, mul_zero, max_eq_left (by linarith)]

/-- Revealing `ω` gives every type its full-information value and costs nothing. -/
lemma reveal_vals (θ : Fin 2) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    reveal.follow θ (vec a b) = mass θ (vec a b) ∧ reveal.paid θ (vec a b) = 0 ∧
      reveal.best θ (vec a b) = mass θ (vec a b) := by
  have e0 : (fun ω => vec a b ω * (if ω = (0:Fin 2) then (1:ℝ) else 0)) = vec a 0 := by
    funext ω; fin_cases ω <;> simp [vec]
  have e1 : (fun ω => vec a b ω * (if ω = (1:Fin 2) then (1:ℝ) else 0)) = vec 0 b := by
    funext ω; fin_cases ω <;> simp [vec]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [reveal, RTree.follow, RTree.paid, RTree.best, Fin.sum_univ_two, e0, e1,
      act_left θ ha, act_right θ hb, mass_vec, add_zero]

lemma peel_vals (θ : Fin 2) (p : ℝ) (next : RTree) {b : ℝ} (hb : 0 ≤ b) (hp : p ≤ 1) :
    (peel p next).follow θ (vec 1 b) = next.follow θ (vec 1 (b * p)) + mu θ 1 * (b * (1 - p)) ∧
    (peel p next).paid θ (vec 1 b) = next.paid θ (vec 1 (b * p)) ∧
    (peel p next).best θ (vec 1 b) = next.best θ (vec 1 (b * p)) + mu θ 1 * (b * (1 - p)) := by
  have e0 : (fun ω => vec 1 b ω * (if ω = (0:Fin 2) then (1:ℝ) else p)) = vec 1 (b * p) := by
    funext ω; fin_cases ω <;> simp [vec]
  have e1 : (fun ω => vec 1 b ω * (if ω = (0:Fin 2) then (0:ℝ) else 1 - p))
      = vec 0 (b * (1 - p)) := by
    funext ω; fin_cases ω <;> simp [vec]
  have h := act_right θ (mul_nonneg hb (sub_nonneg.mpr hp))
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [peel, RTree.follow, RTree.paid, RTree.best, Fin.sum_univ_two, ite_true,
      show (1 : Fin 2) ≠ 0 by decide, ite_false, e0, e1, h, add_zero]

lemma s_ge_one {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : 1 ≤ s r := by
  unfold s; rw [one_le_div (by linarith)]; linarith

lemma inc_bounds {h : ℝ} {i : ℕ} (hh : 0 ≤ h) (hi : (i : ℝ) * h ≤ 1) :
    0 ≤ inc h i ∧ inc h i ≤ 9 / 5 * h := by
  have h0 : 0 ≤ (i : ℝ) * h := mul_nonneg (Nat.cast_nonneg i) hh
  have hs := s_ge_one h0 hi
  unfold inc
  exact ⟨div_nonneg (by linarith) (by linarith), div_le_self (by linarith) hs⟩

lemma paySum_le {h : ℝ} (hh : 0 ≤ h) (i : ℕ) (hi : (i : ℝ) * h ≤ 1) :
    paySum h i ≤ 9 / 5 * (i * h) ∧ 0 ≤ paySum h i := by
  induction i with
  | zero => simp [paySum]
  | succ n ih =>
      have hn : (n : ℝ) * h ≤ 1 := by push_cast at hi; nlinarith
      have hb := inc_bounds (i := n + 1) hh hi
      have := ih hn
      simp only [paySum]
      push_cast
      constructor <;> linarith [this.1, this.2, hb.1, hb.2]

lemma paySum_mono {h : ℝ} (hh : 0 ≤ h) {i k : ℕ} (hik : i ≤ k) (hk : (k : ℝ) * h ≤ 1) :
    paySum h i ≤ paySum h k := by
  induction hik with
  | refl => exact le_rfl
  | @step m _ ih =>
      have hm : (m : ℝ) * h ≤ 1 := by push_cast at hk; nlinarith
      have := (inc_bounds (i := m + 1) hh hk).1
      simp only [paySum]
      linarith [ih hm]

/-- The invariants along the ladder. -/
lemma node_vals {h : ℝ} (hh : 0 < h) (k : ℕ) (hk : (k : ℝ) * h ≤ 1 / 6)
    (hsum : paySum h k ≤ 1 / 5) : ∀ i ≤ k,
    (node h i).follow 1 (vec 1 (i * h)) = mass 1 (vec 1 (i * h)) - paySum h i ∧
    (node h i).best 1 (vec 1 (i * h)) = mass 1 (vec 1 (i * h)) - paySum h i ∧
    (node h i).paid 1 (vec 1 (i * h)) = paySum h i ∧
    (node h i).best 0 (vec 1 (i * h)) = (3 - 16 * (i * h)) / 10 := by
  have m1 : ∀ x : ℝ, mass 1 (vec 1 x) = 2 / 10 + 3 / 10 * x := by
    intro x; rw [mass_vec]; simp [mu]
  have m0 : ∀ x : ℝ, mass 0 (vec 1 x) = 3 / 10 + 2 / 10 * x := by
    intro x; rw [mass_vec]; simp [mu]
  intro i
  induction i with
  | zero =>
      intro _
      have r1 := reveal_vals 1 (a := 1) (b := 0) zero_le_one le_rfl
      have r0 := reveal_vals 0 (a := 1) (b := 0) zero_le_one le_rfl
      simp only [node, paySum, Nat.cast_zero, zero_mul, sub_zero]
      refine ⟨r1.1, r1.2.2, r1.2.1, ?_⟩
      rw [r0.2.2, m0]; ring
  | succ n ih =>
      intro hn
      have ihn := ih (by omega)
      set r : ℝ := ((n + 1 : ℕ) : ℝ) * h with hr
      set q : ℝ := (n : ℝ) * h with hq
      have hrpos : 0 < r := by rw [hr]; exact mul_pos (by positivity) hh
      have hrle : r ≤ 1 / 6 := by
        refine le_trans ?_ hk
        rw [hr]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hh.le
      have hrq : r = q + h := by rw [hr, hq]; push_cast; ring
      have hq0 : 0 ≤ q := mul_nonneg (Nat.cast_nonneg n) hh.le
      have hqr : q / r ≤ 1 := by rw [div_le_one hrpos]; linarith
      have hbq : r * (q / r) = q := by field_simp
      have hS : paySum h (n + 1) ≤ 1 / 5 :=
        le_trans (paySum_mono hh.le hn (by linarith)) hsum
      have hS2 := (paySum_le hh.le (n + 1) (by rw [← hr]; linarith)).1
      rw [← hr] at hS2
      have hSn : paySum h (n + 1) = paySum h n + inc h (n + 1) := rfl
      have hs : s r = (3 + 2 * r) / (2 + 3 * r) := rfl
      have hspos : 0 < s r := s_pos hrpos.le
      have hD : inc h (n + 1) / ((2 + 3 * r) / 10) * mass 1 (vec 1 r) = inc h (n + 1) := by
        rw [m1]
        have : (2 + 3 * r) ≠ 0 := by positivity
        field_simp
      have hE : inc h (n + 1) / ((2 + 3 * r) / 10) * mass 0 (vec 1 r) = 9 / 5 * h := by
        have e : inc h (n + 1) = 9 / 5 * h / s r := by rw [inc, ← hr]
        rw [e, m0, hs]
        have h1 : (2 + 3 * r) ≠ 0 := by positivity
        have h2 : (3 + 2 * r) ≠ 0 := by positivity
        field_simp
      have p1 := peel_vals 1 (q / r) (node h n) (b := r) hrpos.le hqr
      have p0 := peel_vals 0 (q / r) (node h n) (b := r) hrpos.le hqr
      rw [hbq] at p1 p0
      have hrest : r * (1 - q / r) = h := by rw [mul_sub, hbq]; linarith
      rw [hrest] at p1 p0
      have mu11' : mu 1 1 = 3 / 10 := by simp [mu]
      have mu01' : mu 0 1 = 2 / 10 := by simp [mu]
      have hfollow1 : (peel (q / r) (node h n)).follow 1 (vec 1 r)
          = mass 1 (vec 1 r) - paySum h n := by
        rw [p1.1, ihn.1, m1, m1, mu11', hrq]; ring
      have hbest1 : (peel (q / r) (node h n)).best 1 (vec 1 r)
          = mass 1 (vec 1 r) - paySum h n := by
        rw [p1.2.2, ihn.2.1, m1, m1, mu11', hrq]; ring
      have hnode : node h (n + 1) = .transfer (inc h (n + 1) / ((2 + 3 * r) / 10))
          (peel (q / r) (node h n)) := rfl
      rw [hnode]
      simp only [RTree.follow, RTree.best, RTree.paid]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hfollow1, hD, hSn]; ring
      · rw [hbest1, hD, show mass 1 (vec 1 r) - paySum h n - inc h (n + 1)
            = mass 1 (vec 1 r) - paySum h (n + 1) by rw [hSn]; ring]
        apply max_eq_right
        rw [act_vec, m1, show mu 1 0 = 2 / 10 by simp [mu], mu11']
        exact max_le (by linarith) (by linarith)
      · rw [hD, p1.2.1, ihn.2.2.1, hSn]; ring
      · rw [p0.2.2, ihn.2.2.2, hE, mu01']
        have hval : (3 - 16 * q) / 10 + 2 / 10 * h - 9 / 5 * h = (3 - 16 * r) / 10 := by
          rw [hrq]; ring
        rw [hval]
        apply max_eq_right
        rw [act_vec, show mu 0 0 = 3 / 10 by simp [mu], mu01']
        exact max_le (by linarith) (by linarith)

lemma reveal_wf : reveal.WF := by
  refine ⟨fun ω i => by dsimp only; split <;> norm_num, fun ω => ?_, fun _ => trivial⟩
  fin_cases ω <;> simp

lemma peel_wf {p : ℝ} {next : RTree} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hn : next.WF) : (peel p next).WF := by
  refine ⟨fun ω i => ?_, fun ω => ?_, fun i => ?_⟩
  · dsimp only; split <;> split <;> linarith
  · simp only [Fin.sum_univ_two, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    split <;> ring
  · dsimp only
    split
    · exact hn
    · trivial

lemma peel_npt {p : ℝ} {next : RTree} (hn : next.NPT) : (peel p next).NPT := by
  intro i
  show (if i = 0 then next else .leaf).NPT
  split
  · exact hn
  · trivial

lemma reveal_npt : reveal.NPT := fun _ => trivial

lemma node_wf_npt {h : ℝ} (hh : 0 < h) (i : ℕ) (hi : (i : ℝ) * h ≤ 1) :
    (node h i).WF ∧ (node h i).NPT := by
  induction i with
  | zero => exact ⟨reveal_wf, reveal_npt⟩
  | succ n ih =>
      have hn : (n : ℝ) * h ≤ 1 := by push_cast at hi; nlinarith
      have hrpos : 0 < ((n + 1 : ℕ) : ℝ) * h := mul_pos (by positivity) hh
      have hq0 : 0 ≤ (n : ℝ) * h := mul_nonneg (Nat.cast_nonneg n) hh.le
      have hqr : (n : ℝ) * h / (((n + 1 : ℕ) : ℝ) * h) ≤ 1 := by
        rw [div_le_one hrpos]; push_cast; nlinarith
      refine ⟨peel_wf (div_nonneg hq0 hrpos.le) hqr (ih hn).1, ?_, peel_npt (ih hn).2⟩
      exact div_nonneg (inc_bounds hh.le hi).1 (by linarith)

/-- The ladder with `k` steps up to `ρ` is incentive compatible and earns at least
`9ρ/5 + Σ payments`, provided the payments stay at most `1/5`. -/
lemma ladder {ρ : ℝ} (hρ : 0 < ρ) (hρ6 : ρ ≤ 1 / 6) {k : ℕ} (hk : 0 < k)
    (hsum : paySum (ρ / k) k ≤ 1 / 5) :
    Extractable (9 * ρ / 5 + paySum (ρ / k) k) := by
  set h : ℝ := ρ / k with hh_def
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hh : 0 < h := div_pos hρ hkR
  have hkh : (k : ℝ) * h = ρ := by rw [hh_def]; field_simp
  have nv := node_vals hh k (by rw [hkh]; exact hρ6) hsum k le_rfl
  rw [hkh] at nv
  have S9 := (paySum_le hh.le k (by rw [hkh]; linarith)).1
  rw [hkh] at S9
  have p1 := peel_vals 1 ρ (node h k) (b := 1) zero_le_one (by linarith)
  have p0 := peel_vals 0 ρ (node h k) (b := 1) zero_le_one (by linarith)
  rw [one_mul, one_mul] at p1 p0
  have mu11' : mu 1 1 = 3 / 10 := by simp [mu]
  have mu01' : mu 0 1 = 2 / 10 := by simp [mu]
  have hT1 : T1 ρ k = peel ρ (node h k) := rfl
  have F11 : (T1 ρ k).follow 1 one = 1 / 2 - paySum h k := by
    rw [hT1, one_eq, p1.1, nv.1, mass_vec, mu11', show mu 1 0 = 2 / 10 by simp [mu]]; ring
  have B11 : (T1 ρ k).best 1 one = 1 / 2 - paySum h k := by
    rw [hT1, one_eq, p1.2.2, nv.2.1, mass_vec, mu11', show mu 1 0 = 2 / 10 by simp [mu]]; ring
  have Y11 : (T1 ρ k).paid 1 one = paySum h k := by rw [hT1, one_eq, p1.2.1, nv.2.2.1]
  have B01 : (T1 ρ k).best 0 one = 1 / 2 - 9 * ρ / 5 := by
    rw [hT1, one_eq, p0.2.2, nv.2.2.2, mu01']; ring
  have hm : ∀ θ : Fin 2, mass θ (vec 1 1) = 1 / 2 := by
    intro θ; rw [mass_vec]; fin_cases θ <;> norm_num [mu]
  have F0 : ∀ θ, (T0 ρ).follow θ one = 1 / 2 - 9 * ρ / 5 := by
    intro θ
    simp only [T0, RTree.follow]
    rw [one_eq, (reveal_vals θ zero_le_one zero_le_one).1, hm]; ring
  have Y0 : ∀ θ, (T0 ρ).paid θ one = 9 * ρ / 5 := by
    intro θ
    simp only [T0, RTree.paid]
    rw [one_eq, (reveal_vals θ zero_le_one zero_le_one).2.1, hm]; ring
  have B0 : ∀ θ, (T0 ρ).best θ one = max (act θ one) (1 / 2 - 9 * ρ / 5) := by
    intro θ
    simp only [T0, RTree.best]
    rw [one_eq, (reveal_vals θ zero_le_one zero_le_one).2.2, hm]; congr 1; ring
  have a0 : act 0 one = 1 / 5 := by rw [one_eq, act_vec]; norm_num [mu]
  have a1 : act 1 one = 3 / 10 := by rw [one_eq, act_vec]; norm_num [mu]
  let T : Fin 2 → RTree := fun θ => if θ = 0 then T0 ρ else T1 ρ k
  have hT0' : T 0 = T0 ρ := rfl
  have hT1' : T 1 = T1 ρ k := rfl
  have hwfn := node_wf_npt hh k (by rw [hkh]; linarith)
  have hwf : ∀ θ, (T θ).WF := by
    intro θ; fin_cases θ
    · exact reveal_wf
    · exact peel_wf hρ.le (by linarith) hwfn.1
  have hnpt : ∀ θ, (T θ).NPT := by
    intro θ; fin_cases θ
    · exact ⟨by linarith, reveal_npt⟩
    · exact peel_npt hwfn.2
  have hic : IC T := by
    intro θ θ'
    fin_cases θ <;> fin_cases θ' <;> simp only [Fin.zero_eta, Fin.mk_one, hT0', hT1']
    · rw [B0, F0, a0]; exact max_le (by linarith) le_rfl
    · rw [B01, F0]
    · rw [B0, F11, a1]; exact max_le (by linarith) (by linarith)
    · rw [B11, F11]
  have hrev : redRevenue T = 9 * ρ / 5 + paySum h k := by
    simp only [redRevenue, Fin.sum_univ_two, hT0', hT1', Y0, Y11]
  rw [← hrev]
  exact extractable_of_IC T hwf hnpt hic

/-- Riemann sums: the payments are between `yTilde ρ` and `yTilde ρ + (9/5) h`. -/
lemma paySum_riemann {h : ℝ} (hh : 0 < h) (i : ℕ) (hi : (i : ℝ) * h ≤ 1) :
    yTilde (i * h) ≤ paySum h i ∧ paySum h i ≤ yTilde (i * h) + (inc h i - inc h 0) := by
  induction i with
  | zero => simp [paySum, yTilde_zero]
  | succ n ih =>
      have hn : (n : ℝ) * h ≤ 1 := by push_cast at hi; nlinarith
      have hq0 : 0 ≤ (n : ℝ) * h := mul_nonneg (Nat.cast_nonneg n) hh.le
      have hqr : (n : ℝ) * h < ((n + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith
      have hdiff : (((n + 1 : ℕ) : ℝ) * h) - (n : ℝ) * h = h := by push_cast; ring
      obtain ⟨c, hc, hmvt⟩ := exists_hasDerivAt_eq_slope yTilde
        (fun t => (9 / 5) * ((2 + 3 * t) / (3 + 2 * t))) hqr
        (fun x hx => (hasDerivAt_yTilde (by linarith [hx.1])).continuousAt.continuousWithinAt)
        (fun x hx => hasDerivAt_yTilde (by linarith [hx.1]))
      rw [hdiff, eq_div_iff hh.ne'] at hmvt
      have hinc : ∀ m : ℕ, inc h m
          = (9 / 5) * ((2 + 3 * ((m:ℝ) * h)) / (3 + 2 * ((m:ℝ) * h))) * h := by
        intro m
        have h0 : 0 ≤ (m:ℝ) * h := mul_nonneg (Nat.cast_nonneg m) hh.le
        have h1 : (3 + 2 * ((m:ℝ) * h)) ≠ 0 := by positivity
        have h2 : (2 + 3 * ((m:ℝ) * h)) ≠ 0 := by positivity
        unfold inc s; field_simp
      have hmono : ∀ x y : ℝ, 0 ≤ x → x ≤ y →
          (9 / 5) * ((2 + 3 * x) / (3 + 2 * x)) * h ≤ (9 / 5) * ((2 + 3 * y) / (3 + 2 * y)) * h := by
        intro x y hx hxy
        have : (2 + 3 * x) / (3 + 2 * x) ≤ (2 + 3 * y) / (3 + 2 * y) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num)) hh.le
      have hup := hmono c _ (le_trans hq0 hc.1.le) hc.2.le
      have hlo := hmono _ c hq0 hc.1.le
      have e1 := hinc (n + 1)
      have e2 := hinc n
      have := ih hn
      simp only [paySum]
      constructor <;> linarith [this.1, this.2]

/-- **Lower bound**: every `R < R*` is extracted by a ladder protocol. -/
theorem extractable_of_lt {R : ℝ} (hR : R < RStar) : Extractable R := by
  have hstar := rhoStar_mem
  have hcont : ContinuousAt (fun ρ => 9 * ρ / 5 + yTilde ρ) rhoStar :=
    ((continuousAt_id.const_mul 9).div_const 5).add
      (hasDerivAt_yTilde (by linarith [rhoStar_pos])).continuousAt
  have hval : 9 * rhoStar / 5 + yTilde rhoStar = RStar := by
    rw [yTilde_rhoStar]; unfold RStar; ring
  have hnear : ∀ᶠ ρ in nhds rhoStar, R < 9 * ρ / 5 + yTilde ρ ∧ 0 < ρ := by
    refine Filter.Eventually.and (hcont.eventually_const_lt (by
      show R < 9 * rhoStar / 5 + yTilde rhoStar
      rw [hval]; exact hR)) ?_
    exact eventually_gt_nhds rhoStar_pos
  have hleft : ∀ᶠ ρ in nhdsWithin rhoStar (Set.Iio rhoStar),
      (R < 9 * ρ / 5 + yTilde ρ ∧ 0 < ρ) ∧ ρ < rhoStar :=
    (hnear.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨ρ, ⟨hρR, hρ0⟩, hρlt⟩ := hleft.exists
  have hρ6 : ρ ≤ 1 / 6 := by linarith [hstar.2]
  have hy : yTilde ρ < 1 / 5 := by
    rw [← yTilde_rhoStar]
    exact strictMonoOn_yTilde hρ0.le rhoStar_pos.le hρlt
  obtain ⟨k, hk⟩ := exists_nat_gt ((9 / 5 * ρ) / (1 / 5 - yTilde ρ))
  have hgap : 0 < 1 / 5 - yTilde ρ := by linarith
  have hkR : (0 : ℝ) < k := lt_trans (div_pos (by linarith) hgap) hk
  have hk0 : 0 < k := by exact_mod_cast hkR
  set h : ℝ := ρ / k with hh_def
  have hh : 0 < h := div_pos hρ0 hkR
  have hkh : (k : ℝ) * h = ρ := by rw [hh_def]; field_simp
  have hsmall : 9 / 5 * h < 1 / 5 - yTilde ρ := by
    rw [div_lt_iff₀ hgap] at hk
    rw [hh_def, ← mul_div_assoc, div_lt_iff₀ hkR]
    linarith
  have hr := paySum_riemann hh k (by rw [hkh]; linarith)
  rw [hkh] at hr
  have b1 := (inc_bounds (i := k) hh.le (by rw [hkh]; linarith)).2
  have b0 := (inc_bounds (i := 0) hh.le (by simp)).1
  have hsum : paySum h k ≤ 1 / 5 := by linarith [hr.2]
  obtain ⟨P, φ, hadm, hrev⟩ := ladder hρ0 hρ6 hk0 hsum
  exact ⟨P, φ, hadm, by linarith [hr.1]⟩

/-! ## 7. Bounded height -/

def Leaves : Set Pt := {p | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ p = mkPt a b (v0 a b) 0 (loss1 a b)}

def TrSet (S : Set Pt) : Set Pt :=
  {q | ∃ p ∈ S, ∃ D E : ℝ, 0 ≤ D ∧ 0 ≤ E ∧ E ≤ 2 * D ∧
    E * (2 * p 0 + 3 * p 1) = D * (3 * p 0 + 2 * p 1) ∧ p 4 + D ≤ loss1 (p 0) (p 1) ∧
    q = mkPt (p 0) (p 1) (max (v0 (p 0) (p 1)) (p 2 - E)) (p 3 + D) (p 4 + D)}

def SumSet (S : Set Pt) : Set Pt := {q | ∃ f : Fin 6 → Pt, (∀ i, f i ∈ S) ∧ q = ∑ i, f i}

def step (S : Set Pt) : Set Pt := Leaves ∪ S ∪ TrSet S

def C : ℕ → Set Pt
  | 0 => SumSet Leaves
  | n + 1 => SumSet (step (C n))

lemma mkPt_eta (p : Pt) : mkPt (p 0) (p 1) (p 2) (p 3) (p 4) = p := by
  funext i; fin_cases i <;> rfl

/-- A closed cone of good points. -/
structure Cone (S : Set Pt) : Prop where
  good : ∀ p ∈ S, Good p
  smul : ∀ p ∈ S, ∀ k : ℝ, 0 ≤ k → k • p ∈ S
  closed : IsClosed S

lemma continuous_v0 : Continuous fun q : ℝ × ℝ => v0 q.1 q.2 := by unfold v0; fun_prop
lemma continuous_loss1 : Continuous fun q : ℝ × ℝ => loss1 q.1 q.2 := by unfold loss1; fun_prop

/-- Good points are bounded by their weights. -/
lemma good_bound {p : Pt} (h : Good p) {M : ℝ} (hM : p 0 + p 1 ≤ M) : ∀ i, |p i| ≤ M := by
  have h1 : loss1 (p 0) (p 1) ≤ p 0 / 5 := min_le_left _ _
  have ha := h.a0
  have hb := h.b0
  have hy := h.y0
  have hyz := h.yz
  have hir := h.ir
  have hg := h.g0
  have hgm := h.gm
  intro i
  have : 0 ≤ p i ∧ p i ≤ M := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      constructor <;> linarith
  rw [abs_of_nonneg this.1]; exact this.2

/-- Closed sets of good points are compact when the weights are bounded. -/
lemma compact_slice {S : Set Pt} (hS : Cone S) (M : ℝ) : IsCompact (S ∩ {p | p 0 + p 1 ≤ M}) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin 5 => Set.Icc (-M) M) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset (hS.closed.inter (isClosed_le (by fun_prop) continuous_const)) ?_
  intro p hp i _
  exact abs_le.mp (good_bound (hS.good p hp.1) hp.2 i)

/-- To see that a set of good points is closed, it is enough to see it on bounded weights. -/
lemma closed_of_slices {S : Set Pt} (h : ∀ M : ℝ, IsClosed (S ∩ {p | p 0 + p 1 ≤ M})) :
    IsClosed S := by
  refine isClosed_of_closure_subset fun p hp => ?_
  have hU : IsOpen {q : Pt | q 0 + q 1 < p 0 + p 1 + 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have h1 : p ∈ closure ({q : Pt | q 0 + q 1 < p 0 + p 1 + 1} ∩ S) :=
    hU.inter_closure ⟨by simp, hp⟩
  have h2 : ({q : Pt | q 0 + q 1 < p 0 + p 1 + 1} ∩ S) ⊆ S ∩ {q | q 0 + q 1 ≤ p 0 + p 1 + 1} :=
    fun q hq => ⟨hq.2, show q 0 + q 1 ≤ p 0 + p 1 + 1 from le_of_lt hq.1⟩
  exact ((h _).closure_subset_iff.mpr h2 h1).1

lemma loss1_smul {k : ℝ} (hk : 0 ≤ k) (a b : ℝ) : loss1 (k * a) (k * b) = k * loss1 a b :=
  loss1_pos_hom hk a b

lemma cone_leaves : Cone Leaves := by
  refine ⟨?_, ?_, ?_⟩
  · rintro p ⟨a, b, ha, hb, rfl⟩; exact good_leaf ha hb
  · rintro p ⟨a, b, ha, hb, rfl⟩ k hk
    refine ⟨k * a, k * b, mul_nonneg hk ha, mul_nonneg hk hb, ?_⟩
    rw [v0_pos_hom hk, loss1_smul hk]
    funext i; fin_cases i <;> simp [mkPt]
  · have : Leaves = {p : Pt | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 2 = v0 (p 0) (p 1) ∧ p 3 = 0 ∧
        p 4 = loss1 (p 0) (p 1)} := by
      ext p
      constructor
      · rintro ⟨a, b, ha, hb, rfl⟩; exact ⟨ha, hb, rfl, rfl, rfl⟩
      · rintro ⟨ha, hb, h2, h3, h4⟩
        refine ⟨p 0, p 1, ha, hb, ?_⟩
        rw [← h2, ← h4, ← h3, mkPt_eta]
    rw [this]
    have hv : Continuous fun p : Pt => v0 (p 0) (p 1) := by unfold v0; fun_prop
    have hl : Continuous fun p : Pt => loss1 (p 0) (p 1) := by unfold loss1; fun_prop
    exact (isClosed_le continuous_const (continuous_apply 0)).inter
      ((isClosed_le continuous_const (continuous_apply 1)).inter
        ((isClosed_eq (continuous_apply 2) hv).inter
          ((isClosed_eq (continuous_apply 3) continuous_const).inter
            (isClosed_eq (continuous_apply 4) hl))))

lemma cone_union {S T : Set Pt} (hS : Cone S) (hT : Cone T) : Cone (S ∪ T) :=
  ⟨fun p hp => hp.elim (hS.good p) (hT.good p),
   fun p hp k hk => hp.imp (fun h => hS.smul p h k hk) (fun h => hT.smul p h k hk),
   hS.closed.union hT.closed⟩

lemma cone_tr {S : Set Pt} (hS : Cone S) : Cone (TrSet S) := by
  have hgood : ∀ q ∈ TrSet S, Good q := by
    rintro q ⟨p, hp, D, E, hD, hE, hED, hrel, hir, rfl⟩
    exact good_transfer (by rw [mkPt_eta]; exact hS.good p hp) hD hE hED hrel hir
  refine ⟨hgood, ?_, ?_⟩
  · rintro q ⟨p, hp, D, E, hD, hE, hED, hrel, hir, rfl⟩ k hk
    have app : ∀ i, (k • p) i = k * p i := fun i => rfl
    refine ⟨k • p, hS.smul p hp k hk, k * D, k * E, mul_nonneg hk hD, mul_nonneg hk hE,
      by nlinarith, ?_, ?_, ?_⟩
    · simp only [app]; linear_combination k ^ 2 * hrel
    · simp only [app]
      rw [loss1_smul hk, ← mul_add]
      exact mul_le_mul_of_nonneg_left hir hk
    · simp only [app]
      have e : max (v0 (k * p 0) (k * p 1)) (k * p 2 - k * E)
          = k * max (v0 (p 0) (p 1)) (p 2 - E) := by
        rw [v0_pos_hom hk, ← mul_sub, mul_max_of_nonneg _ _ hk]
      rw [e]
      funext i; fin_cases i <;> simp [mkPt, mul_add]
  · refine closed_of_slices fun M => ?_
    let K : Set (Pt × ℝ × ℝ) :=
      ((S ∩ {p | p 0 + p 1 ≤ M}) ×ˢ (Set.Icc 0 M ×ˢ Set.Icc 0 (2 * M))) ∩
      {x | x.2.2 ≤ 2 * x.2.1 ∧
        x.2.2 * (2 * x.1 0 + 3 * x.1 1) = x.2.1 * (3 * x.1 0 + 2 * x.1 1) ∧
        x.1 4 + x.2.1 ≤ loss1 (x.1 0) (x.1 1)}
    let F : Pt × ℝ × ℝ → Pt := fun x =>
      mkPt (x.1 0) (x.1 1) (max (v0 (x.1 0) (x.1 1)) (x.1 2 - x.2.2)) (x.1 3 + x.2.1)
        (x.1 4 + x.2.1)
    have hc : ∀ i : Fin 5, Continuous fun x : Pt × ℝ × ℝ => x.1 i :=
      fun i => (continuous_apply i).comp continuous_fst
    have hD : Continuous fun x : Pt × ℝ × ℝ => x.2.1 := continuous_fst.comp continuous_snd
    have hE : Continuous fun x : Pt × ℝ × ℝ => x.2.2 := continuous_snd.comp continuous_snd
    have hv : Continuous fun x : Pt × ℝ × ℝ => v0 (x.1 0) (x.1 1) :=
      continuous_v0.comp ((hc 0).prodMk (hc 1))
    have hl : Continuous fun x : Pt × ℝ × ℝ => loss1 (x.1 0) (x.1 1) :=
      continuous_loss1.comp ((hc 0).prodMk (hc 1))
    have hK : IsCompact K := by
      refine ((compact_slice hS M).prod (isCompact_Icc.prod isCompact_Icc)).inter_right ?_
      exact (isClosed_le hE (continuous_const.mul hD)).inter
        ((isClosed_eq (hE.mul ((continuous_const.mul (hc 0)).add (continuous_const.mul (hc 1))))
          (hD.mul ((continuous_const.mul (hc 0)).add (continuous_const.mul (hc 1))))).inter
          (isClosed_le ((hc 4).add hD) hl))
    have hF : Continuous F := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact hc 0
      · exact hc 1
      · exact hv.max ((hc 2).sub hE)
      · exact (hc 3).add hD
      · exact (hc 4).add hD
    have himg : TrSet S ∩ {p | p 0 + p 1 ≤ M} = F '' K := by
      ext q
      constructor
      · rintro ⟨⟨p, hp, D, E, hD0, hE0, hED, hrel, hir, rfl⟩, hM⟩
        have hM' : p 0 + p 1 ≤ M := hM
        have hg := hS.good p hp
        have hDM : D ≤ M := by
          have h1 : loss1 (p 0) (p 1) ≤ p 0 / 5 := min_le_left _ _
          linarith [hg.y0, hg.yz, hg.a0, hg.b0]
        exact ⟨(p, D, E), ⟨⟨⟨hp, hM'⟩, ⟨hD0, hDM⟩, hE0, by linarith⟩, hED, hrel, hir⟩, rfl⟩
      · rintro ⟨⟨p, D, E⟩, ⟨⟨⟨hp, hM⟩, ⟨hD0, _⟩, hE0, _⟩, hED, hrel, hir⟩, rfl⟩
        exact ⟨⟨p, hp, D, E, hD0, hE0, hED, hrel, hir, rfl⟩, hM⟩
    rw [himg]
    exact (hK.image hF).isClosed

lemma cone_sum {S : Set Pt} (hS : Cone S) : Cone (SumSet S) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro q ⟨f, hf, rfl⟩
    exact good_sum _ _ fun i _ => hS.good _ (hf i)
  · rintro q ⟨f, hf, rfl⟩ k hk
    exact ⟨fun i => k • f i, fun i => hS.smul _ (hf i) k hk, Finset.smul_sum⟩
  · refine closed_of_slices fun M => ?_
    let K : Set (Fin 6 → Pt) :=
      (Set.pi Set.univ fun _ => S ∩ {p | p 0 + p 1 ≤ M}) ∩ {f | ∑ i, (f i 0 + f i 1) ≤ M}
    have hc : ∀ (i : Fin 6) (j : Fin 5), Continuous fun f : Fin 6 → Pt => f i j :=
      fun i j => (continuous_apply j).comp (continuous_apply i)
    have hK : IsCompact K :=
      (isCompact_univ_pi fun _ => compact_slice hS M).inter_right
        (isClosed_le (continuous_finsetSum _ fun i _ => (hc i 0).add (hc i 1)) continuous_const)
    have himg : SumSet S ∩ {p | p 0 + p 1 ≤ M} = (fun f => ∑ i, f i) '' K := by
      have app : ∀ f : Fin 6 → Pt, (∑ i, f i) 0 + (∑ i, f i) 1 = ∑ i, (f i 0 + f i 1) := by
        intro f
        rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_add_distrib]
      ext q
      constructor
      · rintro ⟨⟨f, hf, rfl⟩, hM⟩
        have hM' : ∑ i, (f i 0 + f i 1) ≤ M := by rw [← app]; exact hM
        refine ⟨f, ⟨fun i _ => ⟨hf i, ?_⟩, hM'⟩, rfl⟩
        exact le_trans (Finset.single_le_sum (f := fun j => f j 0 + f j 1)
          (fun j _ => add_nonneg (hS.good _ (hf j)).a0 (hS.good _ (hf j)).b0)
          (Finset.mem_univ i)) hM'
      · rintro ⟨f, ⟨hf, hM⟩, rfl⟩
        refine ⟨⟨f, fun i => (hf i (Set.mem_univ i)).1, rfl⟩, ?_⟩
        show (∑ i, f i) 0 + (∑ i, f i) 1 ≤ M
        rw [app]; exact hM
    rw [himg]
    exact (hK.image (continuous_finsetSum _ fun i _ => continuous_apply i)).isClosed

lemma zero_mem_leaves : (0 : Pt) ∈ Leaves := by
  refine ⟨0, 0, le_rfl, le_rfl, ?_⟩
  funext i; fin_cases i <;> simp [mkPt, v0, loss1]

lemma cone_C (n : ℕ) : Cone (C n) := by
  induction n with
  | zero => exact cone_sum cone_leaves
  | succ n ih => exact cone_sum (cone_union (cone_union cone_leaves ih) (cone_tr ih))

/-- Carathéodory: any finite sum from a cone is a sum of six of its elements. -/
lemma sum_mem_SumSet {S : Set Pt} (h0 : (0 : Pt) ∈ S)
    (hsm : ∀ p ∈ S, ∀ k : ℝ, 0 ≤ k → k • p ∈ S) {ι : Type*} (t : Finset ι) (p : ι → Pt)
    (hp : ∀ i ∈ t, p i ∈ S) : ∑ i ∈ t, p i ∈ SumSet S := by
  rcases t.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, fun _ => h0, by simp⟩
  set N : ℝ := (t.card : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast hne.card_pos
  have hmem : ∑ i ∈ t, N⁻¹ • p i ∈ convexHull ℝ S := by
    refine (convex_convexHull ℝ S).sum_mem (fun _ _ => inv_nonneg.mpr hNpos.le) ?_
      (fun i hi => subset_convexHull ℝ S (hp i hi))
    rw [Finset.sum_const, nsmul_eq_mul, ← hN, mul_inv_cancel₀ hNpos.ne']
  obtain ⟨κ, _, z, w, hz, hind, hw, _, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hmem
  have hcard : Fintype.card κ ≤ Fintype.card (Fin 6) := by
    have h1 := hind.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ 5 :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
    rw [Fintype.card_fin]
    exact le_trans h1 (Nat.add_le_add_right h2 1)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let f : Fin 6 → Pt := Function.extend e (fun k => (N * w k) • z k) 0
  refine ⟨f, fun i => ?_, ?_⟩
  · by_cases h : ∃ k, e k = i
    · obtain ⟨k, rfl⟩ := h
      simp only [f, e.injective.extend_apply]
      exact hsm _ (hz ⟨k, rfl⟩) _ (mul_nonneg hNpos.le (hw k).le)
    · simp only [f, Function.extend_apply' _ _ _ h, Pi.zero_apply]
      exact h0
  · have h1 : ∑ i, f i = ∑ k, (N * w k) • z k := by
      refine (Fintype.sum_of_injective e e.injective _ _ (fun i hi => ?_) (fun k => ?_)).symm
      · simp only [f, Function.extend_apply' _ _ _ (by simpa using hi), Pi.zero_apply]
      · simp only [f, e.injective.extend_apply]
    rw [h1]
    simp only [mul_smul]
    rw [← Finset.smul_sum, hsum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (smul_inv_smul₀ hNpos.ne' _).symm

lemma subset_SumSet {S : Set Pt} (h0 : (0 : Pt) ∈ S) : S ⊆ SumSet S := by
  intro p hp
  refine ⟨fun i => if i = 0 then p else 0, fun i => by dsimp only; split <;> assumption, ?_⟩
  simp

lemma pt_leaf (w : W) : pt .leaf w = mkPt (w 0) (w 1) (v0 (w 0) (w 1)) 0 (loss1 (w 0) (w 1)) := by
  unfold pt
  simp only [RTree.best, RTree.paid, RTree.follow, act0_eq, act1_eq, sub_sub_cancel]

lemma zero_mem_C (n : ℕ) : (0 : Pt) ∈ C n := by
  have h : ∀ S : Set Pt, (0 : Pt) ∈ S → (0 : Pt) ∈ SumSet S := fun S hS => subset_SumSet hS hS
  cases n with
  | zero => exact h _ zero_mem_leaves
  | succ n => exact h _ (Or.inl (Or.inl zero_mem_leaves))

/-- The point of a tree of height at most `n` lies in `C n`. -/
lemma pt_mem_C (n : ℕ) (T : RTree) (hn : T.height ≤ n) (hwf : T.WF) (hnpt : T.NPT) (w : W)
    (hw : ∀ ω, 0 ≤ w ω) (hs : T.follow 1 w = T.best 1 w) : pt T w ∈ C n := by
  have hleafmem : ∀ w : W, (∀ ω, 0 ≤ w ω) → pt .leaf w ∈ Leaves := fun w hw => by
    rw [pt_leaf]; exact ⟨w 0, w 1, hw 0, hw 1, rfl⟩
  induction n generalizing T w with
  | zero =>
      cases T with
      | leaf => exact subset_SumSet zero_mem_leaves (hleafmem w hw)
      | seller k ψ c => simp [RTree.height] at hn
      | transfer t c => simp [RTree.height] at hn
  | succ n ih =>
      have h0 : (0 : Pt) ∈ step (C n) := Or.inl (Or.inl zero_mem_leaves)
      have hstep := cone_union (cone_union cone_leaves (cone_C n)) (cone_tr (cone_C n))
      cases T with
      | leaf => exact subset_SumSet h0 (Or.inl (Or.inl (hleafmem w hw)))
      | seller k ψ c =>
          rw [pt_seller ψ c w hwf.2.1]
          refine sum_mem_SumSet h0 hstep.smul _ _ fun i _ => Or.inl (Or.inr ?_)
          have hi : (c i).height ≤ n := by
            have h1 : (c i).height ≤ Finset.univ.sup fun j => (c j).height :=
              Finset.le_sup (f := fun j => (c j).height) (Finset.mem_univ i)
            simp only [RTree.height] at hn
            omega
          exact ih (c i) hi (hwf.2.2 i) (hnpt i) _ (fun ω => mul_nonneg (hw ω) (hwf.1 ω i))
            (stays_seller hs i)
      | transfer t c =>
          refine subset_SumSet h0 (Or.inr ?_)
          obtain ⟨hD, hE, hED, hrel, hir, heq⟩ := transfer_data hnpt.1 hw hs
          have hc : c.height ≤ n := by simp only [RTree.height] at hn; omega
          have hmem := ih c hc hwf hnpt.2 w hw (stays_transfer hs).1
          rw [heq]
          exact ⟨pt c w, hmem, t * mass 1 w, t * mass 0 w, hD, hE, hED, hrel, hir, rfl⟩

/-- For reduced trees of height at most `n` the revenue is bounded away from `R*`. -/
theorem reduced_height_bound (n : ℕ) : ∃ c < RStar, ∀ T : Fin 2 → RTree,
    (∀ θ, (T θ).WF) → (T 1).NPT → (T 1).height ≤ n → IC T → redRevenue T ≤ c := by
  set K : Set Pt := (C n ∩ {p | p 0 + p 1 ≤ 2}) ∩ {p | p 0 = 1 ∧ p 1 = 1 ∧ 1 / 5 ≤ p 2} with hK
  have hKc : IsCompact K := by
    refine (compact_slice (cone_C n) 2).inter_right ?_
    exact (isClosed_eq (continuous_apply 0) continuous_const).inter
      ((isClosed_eq (continuous_apply 1) continuous_const).inter
        (isClosed_le continuous_const (continuous_apply 2)))
  have hmemK : ∀ T : Fin 2 → RTree, (∀ θ, (T θ).WF) → (T 1).NPT → (T 1).height ≤ n → IC T →
      pt (T 1) one ∈ K := by
    intro T hwf hnpt hh hic
    obtain ⟨hs, ha, hb, hg, _⟩ := red_root T hwf hic
    have hmem := pt_mem_C n (T 1) hh (hwf 1) hnpt one (fun _ => by norm_num [one]) hs
    refine ⟨⟨hmem, ?_⟩, ha, hb, hg⟩
    show _ + _ ≤ (2:ℝ)
    rw [ha, hb]; norm_num
  rcases K.eq_empty_or_nonempty with he | hne
  · refine ⟨RStar - 1, by linarith, fun T hwf hnpt hh hic => ?_⟩
    have := hmemK T hwf hnpt hh hic
    rw [he] at this
    exact absurd this (Set.notMem_empty _)
  · obtain ⟨p, hp, hmax⟩ := hKc.exists_isMaxOn hne
      (f := fun p : Pt => p 3 + 1 / 2 - p 2)
      (by fun_prop)
    refine ⟨p 3 + 1 / 2 - p 2, ?_, fun T hwf hnpt hh hic => ?_⟩
    · exact good_root ((cone_C n).good p hp.1.1) hp.2.1 hp.2.2.1 hp.2.2.2
    · obtain ⟨_, _, _, _, hr⟩ := red_root T hwf hic
      exact le_trans hr (hmax (hmemK T hwf hnpt hh hic))

lemma reduce_height (P : Protocol) (s : Strategy P) : (reduce P s).height ≤ 2 * P.height := by
  induction s with
  | leaf => simp [reduce, RTree.height]
  | @seller n ψ c next ih =>
      simp only [reduce, RTree.height, Protocol.height]
      have : (Finset.univ.sup fun i => (reduce (c i) (next i)).height)
          ≤ 2 * Finset.univ.sup fun i => (c i).height :=
        Finset.sup_le fun i _ => le_trans (ih i) (Nat.mul_le_mul_left 2
          (Finset.le_sup (f := fun j => (c j).height) (Finset.mem_univ i)))
      omega
  | @buyer n c p next ih =>
      simp only [reduce, RTree.height, Protocol.height]
      have : (Finset.univ.sup fun i : Fin (n+1) => (Fin.cases (motive := fun _ => RTree)
            RTree.leaf (fun j => reduce (c j) (next j)) i).height)
          ≤ 2 * Finset.univ.sup fun i => (c i).height := by
        refine Finset.sup_le fun i _ => ?_
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [RTree.height]
        · simpa using le_trans (ih j) (Nat.mul_le_mul_left 2
            (Finset.le_sup (f := fun j => (c j).height) (Finset.mem_univ j)))
      omega
  | @transfer t c q next ih =>
      simp only [reduce, RTree.height, Protocol.height]
      have : (Finset.univ.sup fun i : Fin 2 => (if i = 0 then RTree.leaf
            else RTree.transfer t (reduce c next)).height) ≤ 2 * c.height + 1 := by
        refine Finset.sup_le fun i _ => ?_
        split
        · simp [RTree.height]
        · simp only [RTree.height]; omega
      omega

/-! ## 8. Main statements -/

/-- Protocols of height at most `n` stay strictly below `R*`, uniformly. -/
theorem height_bound (n : ℕ) : ∃ c < RStar, ∀ (P : Protocol) (φ : Fin 2 → Strategy P),
    Admissible P φ → P.height ≤ n → revenue P φ ≤ c := by
  obtain ⟨c, hc, h⟩ := reduced_height_bound (2 * n)
  refine ⟨c, hc, fun P φ hadm hn => ?_⟩
  obtain ⟨T, hwf, hnpt, hic, hrev, hT⟩ := reduction hadm
  rw [← hrev]
  refine h T hwf (hnpt 1) ?_ hic
  rw [hT 1]
  exact le_trans (reduce_height _ _) (by omega)

/-- `ρ*` is the only nonnegative solution of `27ρ/10 - (9/4) ln(1 + 2ρ/3) = 1/5`. -/
theorem rhoStar_unique {ρ : ℝ} (h0 : 0 ≤ ρ)
    (h : 27 * ρ / 10 - 9 / 4 * Real.log (1 + 2 * ρ / 3) = 1 / 5) : ρ = rhoStar := by
  refine strictMonoOn_yTilde.injOn h0 rhoStar_pos.le ?_
  rw [yTilde_rhoStar]; unfold yTilde; linarith

theorem rhoStar_solves :
    27 * rhoStar / 10 - 9 / 4 * Real.log (1 + 2 * rhoStar / 3) = 1 / 5 := by
  have := yTilde_rhoStar; unfold yTilde at this; linarith

/-- **Example 5.3, Definition 2.4**: the optimal revenue is `R* = 1/5 + 9ρ*/5`, it is not attained
by any finite protocol, and every smaller revenue is attained. -/
theorem example_5_3 :
    RStar = 1 / 5 + 9 * rhoStar / 5 ∧
    (∀ (P : Protocol) (φ : Fin 2 → Strategy P), Admissible P φ → revenue P φ < RStar) ∧
    (∀ R < RStar, Extractable R) ∧
    IsGreatest {R : ℝ | ∀ ε > 0, Extractable (R - ε)} RStar := by
  refine ⟨by unfold RStar; ring, fun P φ h => revenue_lt_RStar h,
    fun R hR => extractable_of_lt hR, fun ε hε => extractable_of_lt (by linarith), ?_⟩
  intro R hR
  by_contra hc
  push Not at hc
  obtain ⟨P, φ, hadm, hrev⟩ := hR (R - RStar) (by linarith)
  have := revenue_lt_RStar hadm
  linarith

end BKL53

#print axioms BKL53.example_5_3
#print axioms BKL53.height_bound
#print axioms BKL53.reduction
#print axioms BKL53.reduced_revenue_lt
#print axioms BKL53.reduced_height_bound
#print axioms BKL53.extractable_of_lt
#print axioms BKL53.rhoStar_unique
#print axioms BKL53.rhoStar_solves
