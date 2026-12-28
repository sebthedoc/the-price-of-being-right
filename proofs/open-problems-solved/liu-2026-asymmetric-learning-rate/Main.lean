import Mathlib

/-!
# The learning frontier with asymmetric signals (Liu, arXiv:2612.00118, "Future work")

Model. `n ≥ 2` investors, a finite signal alphabet `X`, signal laws `P` (state +) and `Q`
(state -), full support and different, prior `w ∈ (0,1)` on state +, discount factor
`δ ∈ (0,1)`. At each date every investor receives a new signal and takes an action in `Bool`
(`true` = plus). `obs j i` means that investor `i` sees the past actions of investor `j`.
Strategies are behavioural (private randomisation) and use own signals and observed history.
`IsNash` is Nash equilibrium of the discounted game with payoff 1 for a correct action.
Every sequential equilibrium is a Nash equilibrium; existence is the paper's (not proved here).

Results, with `Γ = min (max_u n c(u)/(1+(n-1)u)) (max_u n c(1-u)/(1+(n-1)u))`:

* `frontier_network` : on every network, some investor learns at rate at most `Γ`.
* `frontier_complete` : on the complete network every investor learns at rate exactly `Γ`.
* `frontier` : both statements together.
* `nash_netBand` : the paper's posterior support band (its Lemma 1) follows from Nash.
-/

open Finset Real

namespace AsymRate

set_option linter.unusedSectionVars false

variable {X : Type*} [Fintype X] [Nonempty X] {n : ℕ}

/-- A public transcript, latest action profile first. -/
abbrev Hist (n : ℕ) := List (Fin n → Bool)

/-- Behavioural strategies: investor, public history, own signals (latest first), action. -/
abbrev Strat (X : Type*) (n : ℕ) := Fin n → Hist n → List X → Bool → ℝ

structure IsStrat (σ : Strat X n) : Prop where
  nonneg : ∀ i h ξ b, 0 ≤ σ i h ξ b
  sum_one : ∀ i h ξ, σ i h ξ true + σ i h ξ false = 1

/-- Probability that investor `i` plays along `h` given the own signals. -/
def wt (σ : Strat X n) (i : Fin n) : Hist n → List X → ℝ
  | a :: h, z :: ξ => wt σ i h ξ * σ i h (z :: ξ) (a i)
  | _, _ => 1

/-- The private factor of investor `i` in the transcript `h` under signal weights `μ`. -/
noncomputable def cell (σ : Strat X n) (μ : X → ℝ) (i : Fin n) (h : Hist n) : ℝ :=
  ∑ f : Fin h.length → X, (∏ k, μ (f k)) * wt σ i h (List.ofFn f)

/-- Same, with the next action of investor `i` equal to `b`. -/
noncomputable def cellNext (σ : Strat X n) (μ : X → ℝ) (i : Fin n) (h : Hist n) (b : Bool) : ℝ :=
  ∑ z : X, ∑ f : Fin h.length → X,
    (μ z * ∏ k, μ (f k)) * (wt σ i h (List.ofFn f) * σ i h (z :: List.ofFn f) b)

/-- Log likelihood ratio of a signal path. -/
noncomputable def R (P Q : X → ℝ) (ξ : List X) : ℝ := (ξ.map fun z => log (P z / Q z)).sum

/-- Likelihood slope revealed by investor `j`'s actions. -/
noncomputable def B (σ : Strat X n) (P Q : X → ℝ) (j : Fin n) (h : Hist n) : ℝ :=
  log (cell σ P j h) - log (cell σ Q j h)

/-- Posterior support band: a minus action needs log odds at most `K`, a plus action at least `-K`. -/
def Band (σ : Strat X n) (P Q : X → ℝ) (K : ℝ) : Prop :=
  ∀ i h (z : X) (f : Fin h.length → X), (∀ j, 0 < cell σ P j h) → 0 < wt σ i h (List.ofFn f) →
    (0 < σ i h (z :: List.ofFn f) false →
      R P Q (z :: List.ofFn f) + ∑ j ∈ univ.erase i, B σ P Q j h ≤ K) ∧
    (0 < σ i h (z :: List.ofFn f) true →
      -K ≤ R P Q (z :: List.ofFn f) + ∑ j ∈ univ.erase i, B σ P Q j h)

/-- Signal laws: full support, probabilities. -/
structure Law (P : X → ℝ) : Prop where
  pos : ∀ z, 0 < P z
  sum_one : ∑ z, P z = 1

noncomputable def tilt (P Q : X → ℝ) (u : ℝ) (z : X) : ℝ := P z ^ (1 - u) * Q z ^ u

/-- The Chernoff function. -/
noncomputable def c (P Q : X → ℝ) (u : ℝ) : ℝ := -log (∑ z, tilt P Q u z)

/-! ## Chernoff function -/

variable {P Q : X → ℝ}

lemma tilt_pos (hP : Law P) (hQ : Law Q) (u : ℝ) (z : X) : 0 < tilt P Q u z :=
  mul_pos (rpow_pos_of_pos (hP.pos z) _) (rpow_pos_of_pos (hQ.pos z) _)

lemma M_pos (hP : Law P) (hQ : Law Q) (u : ℝ) : 0 < ∑ z, tilt P Q u z :=
  sum_pos (fun z _ => tilt_pos hP hQ u z) univ_nonempty

lemma M_eq (hP : Law P) (hQ : Law Q) (u : ℝ) : ∑ z, tilt P Q u z = exp (-c P Q u) := by
  rw [c, neg_neg, exp_log (M_pos hP hQ u)]

/-- Hölder for a weighted geometric mean. -/
lemma holder {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    ∑ i ∈ s, f i ^ θ * g i ^ (1 - θ) ≤ (∑ i ∈ s, f i) ^ θ * (∑ i ∈ s, g i) ^ (1 - θ) := by
  rcases eq_or_lt_of_le h0 with rfl | h0'
  · simp
  rcases eq_or_lt_of_le h1 with rfl | h1'
  · simp
  have h1θ : 0 < 1 - θ := by linarith
  have hpq : (θ⁻¹).HolderConjugate ((1 - θ)⁻¹) := by
    refine Real.holderConjugate_iff.2 ⟨?_, by simp⟩
    exact (one_lt_inv₀ h0').2 h1'
  have := Real.inner_le_Lp_mul_Lq_of_nonneg s (f := fun i => f i ^ θ)
    (g := fun i => g i ^ (1 - θ)) hpq (fun i hi => rpow_nonneg (hf i hi) _)
    (fun i hi => rpow_nonneg (hg i hi) _)
  have e1 : ∑ i ∈ s, (f i ^ θ) ^ θ⁻¹ = ∑ i ∈ s, f i :=
    sum_congr rfl fun i hi => rpow_rpow_inv (hf i hi) h0'.ne'
  have e2 : ∑ i ∈ s, (g i ^ (1 - θ)) ^ (1 - θ)⁻¹ = ∑ i ∈ s, g i :=
    sum_congr rfl fun i hi => rpow_rpow_inv (hg i hi) h1θ.ne'
  rw [e1, e2] at this
  simpa using this

lemma c_concave (hP : Law P) (hQ : Law Q) (a b θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    θ * c P Q a + (1 - θ) * c P Q b ≤ c P Q (θ * a + (1 - θ) * b) := by
  have key : ∑ z, tilt P Q (θ * a + (1 - θ) * b) z
      ≤ (∑ z, tilt P Q a z) ^ θ * (∑ z, tilt P Q b z) ^ (1 - θ) := by
    refine le_trans (le_of_eq (sum_congr rfl fun z _ => ?_))
      (holder univ (tilt P Q a) (tilt P Q b) θ h0 h1
        (fun z _ => (tilt_pos hP hQ _ _).le) (fun z _ => (tilt_pos hP hQ _ _).le))
    have hp := hP.pos z
    have hq := hQ.pos z
    simp only [tilt]
    rw [mul_rpow (rpow_nonneg hp.le _) (rpow_nonneg hq.le _),
      mul_rpow (rpow_nonneg hp.le _) (rpow_nonneg hq.le _), ← rpow_mul hp.le, ← rpow_mul hq.le,
      ← rpow_mul hp.le, ← rpow_mul hq.le, mul_mul_mul_comm, ← rpow_add hp, ← rpow_add hq]
    congr 2 <;> ring
  have := log_le_log (M_pos hP hQ _) key
  rw [log_mul (rpow_pos_of_pos (M_pos hP hQ _) _).ne' (rpow_pos_of_pos (M_pos hP hQ _) _).ne',
    log_rpow (M_pos hP hQ _), log_rpow (M_pos hP hQ _)] at this
  simp only [c]; linarith

lemma c_zero (hP : Law P) : c P Q 0 = 0 := by simp [c, tilt, hP.sum_one]

lemma c_one (hQ : Law Q) : c P Q 1 = 0 := by simp [c, tilt, hQ.sum_one]

lemma c_nonneg (hP : Law P) (hQ : Law Q) (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) : 0 ≤ c P Q u := by
  have := c_concave hP hQ 1 0 u h0 h1
  rw [c_zero hP, c_one hQ] at this
  simpa using this

/-- Mixed action profiles are never the slowest event. -/
lemma mixed_gap (hP : Law P) (hQ : Law Q) (n : ℕ) (hn : 2 ≤ n) (G u uB uA : ℝ)
    (hu : 1 / (n : ℝ) ≤ u) (hu' : u ≤ 1 - 1 / (n : ℝ))
    (huB : 0 ≤ uB) (huB' : uB ≤ 1) (huA : 0 ≤ uA) (huA' : uA ≤ 1)
    (hGB : G ≤ n * c P Q uB / (1 + ((n : ℝ) - 1) * uB))
    (hGA : G ≤ n * c P Q (1 - uA) / (1 + ((n : ℝ) - 1) * uA)) :
    G ≤ n * c P Q u := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hinv : 0 < 1 / (n : ℝ) := by positivity
  have hu0 : 0 < u := lt_of_lt_of_le hinv hu
  have hu1 : 0 < 1 - u := by linarith
  have hnu : 1 ≤ (n : ℝ) * u := by
    have := mul_le_mul_of_nonneg_left hu hn0.le
    rwa [mul_one_div_cancel hn0.ne'] at this
  have hnu' : 1 ≤ (n : ℝ) * (1 - u) := by
    have h : 1 / (n : ℝ) ≤ 1 - u := by linarith
    have := mul_le_mul_of_nonneg_left h hn0.le
    rwa [mul_one_div_cancel hn0.ne'] at this
  have hDB : 0 < 1 + ((n : ℝ) - 1) * uB := by nlinarith
  have hDA : 0 < 1 + ((n : ℝ) - 1) * uA := by nlinarith
  rw [le_div_iff₀ hDB] at hGB
  rw [le_div_iff₀ hDA] at hGA
  by_contra hcon
  push Not at hcon
  have hcu : 0 ≤ c P Q u := c_nonneg hP hQ u hu0.le (by linarith)
  have hG0 : 0 < G := lt_of_le_of_lt (mul_nonneg hn0.le hcu) hcon
  -- a chord from the end point shows that the witness lies beyond `u`
  have side : ∀ (d : ℝ → ℝ), (∀ a b θ : ℝ, 0 ≤ θ → θ ≤ 1 →
        θ * d a + (1 - θ) * d b ≤ d (θ * a + (1 - θ) * b)) → d 0 = 0 →
      ∀ x v : ℝ, 0 < x → 1 ≤ (n:ℝ) * x → 0 ≤ v → v ≤ 1 → n * d x < G →
        G * (1 + ((n : ℝ) - 1) * v) ≤ n * d v → v < x ∧ d x < d v := by
    intro d conc d0 x v hx hnx hv hv1 hlt hle
    have hD : 0 < 1 + ((n : ℝ) - 1) * v := by nlinarith
    have hdv : 0 < d v := by
      have : 0 < (n:ℝ) * d v := lt_of_lt_of_le (mul_pos hG0 hD) hle
      exact pos_of_mul_pos_right this hn0.le
    have hdx : d x < d v := by
      have h1 : G ≤ n * d v := le_trans (le_mul_of_one_le_right hG0.le (by nlinarith)) hle
      exact lt_of_mul_lt_mul_left (lt_of_lt_of_le hlt h1) hn0.le
    refine ⟨?_, hdx⟩
    by_contra hvx
    push Not at hvx
    have hv0 : 0 < v := lt_of_lt_of_le hx hvx
    have := conc v 0 (x / v) (by positivity) ((div_le_one hv0).2 hvx)
    simp only [d0, mul_zero, add_zero] at this
    rw [div_mul_cancel₀ x hv0.ne', div_mul_eq_mul_div, div_le_iff₀ hv0] at this
    have h2 : d v ≤ n * d x * v := by
      have h3 : d v * 1 ≤ d v * (n * x) := mul_le_mul_of_nonneg_left hnx hdv.le
      have h4 := mul_le_mul_of_nonneg_left this hn0.le
      nlinarith
    have h5 : n * d v ≤ n * (n * d x) * v := by nlinarith
    have h6 : (n:ℝ) * v ≤ 1 + ((n : ℝ) - 1) * v := by nlinarith
    have h7 : n * (n * d x) * v < G * (n * v) := by
      have := mul_lt_mul_of_pos_right hlt (mul_pos hn0 hv0)
      nlinarith
    have h8 := mul_le_mul_of_nonneg_left h6 hG0.le
    linarith
  have conc' : ∀ a b θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      θ * c P Q (1 - a) + (1 - θ) * c P Q (1 - b) ≤ c P Q (1 - (θ * a + (1 - θ) * b)) := by
    intro a b θ h0 h1
    have := c_concave hP hQ (1 - a) (1 - b) θ h0 h1
    have e : θ * (1 - a) + (1 - θ) * (1 - b) = 1 - (θ * a + (1 - θ) * b) := by ring
    rwa [e] at this
  obtain ⟨hvB, hcB⟩ := side (c P Q) (c_concave hP hQ) (c_zero hP) u uB hu0 hnu huB huB' hcon hGB
  obtain ⟨hvA, hcA⟩ := side (fun x => c P Q (1 - x)) conc' (by simp [c_one hQ]) (1 - u) uA hu1 hnu'
    huA huA' (by simpa using hcon) hGA
  simp only [sub_sub_cancel] at hcA
  -- `uB < u < 1 - uA` with both values above `c u` contradicts concavity
  have hlen : 0 < (1 - uA) - uB := by linarith
  set θ := ((1 - uA) - u) / ((1 - uA) - uB) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hlen.le
  have hθ1 : θ ≤ 1 := (div_le_one hlen).2 (by linarith)
  have hcomb : θ * uB + (1 - θ) * (1 - uA) = u := by
    have h : θ * ((1 - uA) - uB) = (1 - uA) - u := div_mul_cancel₀ _ hlen.ne'
    linear_combination -h
  have := c_concave hP hQ uB (1 - uA) θ hθ0 hθ1
  rw [hcomb] at this
  have hmin : c P Q u < θ * c P Q uB + (1 - θ) * c P Q (1 - uA) := by
    rcases eq_or_lt_of_le hθ0 with h | h
    · rw [← h]; simpa using hcA
    · have h1 := mul_lt_mul_of_pos_left hcB h
      have h2 := mul_le_mul_of_nonneg_left hcA.le (sub_nonneg.2 hθ1)
      nlinarith
  linarith

/-! ## Transcripts -/

/-- All transcripts of length `s`. -/
def H (n : ℕ) : ℕ → Finset (Hist n)
  | 0 => {[]}
  | s + 1 => ((univ : Finset (Fin n → Bool)) ×ˢ H n s).image fun x => x.1 :: x.2

lemma sum_H_succ (s : ℕ) (F : Hist n → ℝ) :
    ∑ h ∈ H n (s+1), F h = ∑ h ∈ H n s, ∑ a : Fin n → Bool, F (a :: h) := by
  rw [H, sum_image, sum_product_right]
  intro x _ y _ h
  simp only [List.cons.injEq] at h
  exact Prod.ext h.1 h.2

lemma length_of_mem : ∀ {s : ℕ} {h : Hist n}, h ∈ H n s → h.length = s := by
  intro s
  induction s with
  | zero => intro h hh; simp [H] at hh; simp [hh]
  | succ s ih =>
    intro h hh
    simp only [H, mem_image, mem_product] at hh
    obtain ⟨⟨a, g⟩, ⟨_, hg⟩, rfl⟩ := hh
    simp [ih hg]

lemma card_H (s : ℕ) : ((H n s).card : ℝ) ≤ ((2:ℝ) ^ n) ^ s := by
  induction s with
  | zero => simp [H]
  | succ s ih =>
    have : (H n (s+1)).card ≤ 2 ^ n * (H n s).card := by
      refine le_trans card_image_le ?_
      simp
    calc ((H n (s+1)).card : ℝ) ≤ (2:ℝ)^n * (H n s).card := by exact_mod_cast this
      _ ≤ (2:ℝ)^n * ((2:ℝ)^n)^s := by gcongr
      _ = _ := by rw [pow_succ]; ring

variable {σ : Strat X n} {μ : X → ℝ}

lemma wt_nonneg (hσ : IsStrat σ) (i : Fin n) : ∀ h ξ, 0 ≤ wt σ i h ξ := by
  intro h
  induction h with
  | nil => intro ξ; simp [wt]
  | cons a h ih =>
    intro ξ
    cases ξ with
    | nil => simp [wt]
    | cons z ξ => exact mul_nonneg (ih ξ) (hσ.nonneg _ _ _ _)

lemma cell_nonneg (hσ : IsStrat σ) (hμ : ∀ z, 0 ≤ μ z) (i : Fin n) (h : Hist n) :
    0 ≤ cell σ μ i h :=
  sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => hμ _) (wt_nonneg hσ i _ _)

lemma cell_cons (i : Fin n) (a : Fin n → Bool) (h : Hist n) :
    cell σ μ i (a :: h) = cellNext σ μ i h (a i) := by
  unfold cell cellNext
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (h.length+1) => X) _ _ fun x => ?_).symm
  simp [Fin.consEquiv, Fin.prod_univ_succ, List.ofFn_succ, wt]

lemma cellNext_sum (hσ : IsStrat σ) (i : Fin n) (h : Hist n) :
    ∑ b, cellNext σ μ i h b = (∑ z, μ z) * cell σ μ i h := by
  rw [Fintype.sum_bool, cellNext, cellNext, cell, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  rw [← mul_add, ← mul_add, hσ.sum_one, mul_one, mul_assoc]

lemma sum_children (hσ : IsStrat σ) (h : Hist n) :
    ∑ a : Fin n → Bool, ∏ i, cell σ μ i (a :: h) = (∑ z, μ z) ^ n * ∏ i, cell σ μ i h := by
  simp only [cell_cons]
  rw [← Fintype.prod_sum (fun i b => cellNext σ μ i h b)]
  simp only [cellNext_sum hσ]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

lemma sum_cells (hσ : IsStrat σ) (s : ℕ) :
    ∑ h ∈ H n s, ∏ i, cell σ μ i h = ((∑ z, μ z) ^ n) ^ s := by
  induction s with
  | zero => simp [H, cell, wt]
  | succ s ih =>
    rw [sum_H_succ]
    simp only [sum_children hσ]
    rw [← mul_sum, ih, pow_succ, mul_comm]

lemma cellNext_nonneg (hσ : IsStrat σ) (hμ : ∀ z, 0 ≤ μ z) (i : Fin n) (h : Hist n) (b : Bool) :
    0 ≤ cellNext σ μ i h b :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (hμ _) (prod_nonneg fun _ _ => hμ _))
      (mul_nonneg (wt_nonneg hσ i _ _) (hσ.nonneg _ _ _ _))

lemma cell_cons_le (hσ : IsStrat σ) (hP : Law P) (i : Fin n) (a : Fin n → Bool) (h : Hist n) :
    cell σ P i (a :: h) ≤ cell σ P i h := by
  have hs := cellNext_sum (μ := P) hσ i h
  rw [hP.sum_one, one_mul] at hs
  rw [cell_cons, ← hs]
  exact single_le_sum (fun b _ => cellNext_nonneg hσ (fun z => (hP.pos z).le) i h b) (mem_univ _)

/-- A cell has positive probability under one state iff under the other. -/
lemma cell_pos_iff (hσ : IsStrat σ) (hP : ∀ z, 0 < P z) (hQ : ∀ z, 0 < Q z) (i : Fin n)
    (h : Hist n) :
    0 < cell σ P i h ↔ 0 < cell σ Q i h := by
  have key : ∀ μ : X → ℝ, (∀ z, 0 < μ z) →
      (0 < cell σ μ i h ↔ ∃ f : Fin h.length → X, 0 < wt σ i h (List.ofFn f)) := by
    intro μ hμ
    unfold cell
    rw [sum_pos_iff_of_nonneg fun _ _ =>
      mul_nonneg (prod_nonneg fun _ _ => (hμ _).le) (wt_nonneg hσ i _ _)]
    constructor
    · rintro ⟨f, _, hf⟩
      exact ⟨f, pos_of_mul_pos_right hf (prod_nonneg fun _ _ => (hμ _).le)⟩
    · rintro ⟨f, hf⟩
      exact ⟨f, mem_univ _, mul_pos (prod_pos fun _ _ => hμ _) hf⟩
  rw [key P hP, key Q hQ]

/-! ## Change of measure -/

lemma prod_tilt (hP : Law P) (hQ : Law Q) (u : ℝ) {m : ℕ} (f : Fin m → X) :
    ∏ k, P (f k) = exp (u * R P Q (List.ofFn f)) * ∏ k, tilt P Q u (f k) := by
  have : u * R P Q (List.ofFn f) = ∑ k, u * log (P (f k) / Q (f k)) := by
    rw [R, List.map_ofFn, List.sum_ofFn, mul_sum]; rfl
  rw [this, exp_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  have hp := hP.pos (f k)
  have hq := hQ.pos (f k)
  simp only [tilt]
  rw [rpow_def_of_pos hp, rpow_def_of_pos hq, ← exp_add, ← exp_add, log_div hp.ne' hq.ne']
  conv_lhs => rw [← exp_log hp]
  congr 1; ring

lemma prod_tilt' (hP : Law P) (hQ : Law Q) (u : ℝ) {m : ℕ} (f : Fin m → X) :
    ∏ k, Q (f k) = exp (-((1-u) * R P Q (List.ofFn f))) * ∏ k, tilt P Q u (f k) := by
  have h1 := prod_tilt hP hQ 1 f
  have e : ∀ z, tilt P Q 1 z = Q z := fun z => by simp [tilt]
  simp only [e, one_mul] at h1
  rw [prod_tilt hP hQ u f] at h1
  have : ∏ k, Q (f k) = exp (-R P Q (List.ofFn f)) *
      (exp (u * R P Q (List.ofFn f)) * ∏ k, tilt P Q u (f k)) := by
    rw [h1, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  rw [this, ← mul_assoc, ← exp_add]; congr 2; ring

/-- Minus players: paths below `T` are cheap under the tilted law. -/
lemma cell_le_tilt (hσ : IsStrat σ) (hP : Law P) (hQ : Law Q) (i : Fin n) (h : Hist n)
    (u T : ℝ) (hu : 0 ≤ u)
    (hT : ∀ f : Fin h.length → X, 0 < wt σ i h (List.ofFn f) → R P Q (List.ofFn f) ≤ T) :
    cell σ P i h ≤ exp (u * T) * cell σ (tilt P Q u) i h := by
  unfold cell
  rw [mul_sum]
  refine sum_le_sum fun f _ => ?_
  rcases eq_or_lt_of_le (wt_nonneg hσ i h (List.ofFn f)) with h0 | h0
  · rw [← h0]; simp
  rw [prod_tilt hP hQ u f, mul_assoc]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.2 (mul_le_mul_of_nonneg_left (hT f h0) hu)) ?_
  exact mul_nonneg (prod_nonneg fun _ _ => (tilt_pos hP hQ _ _).le) h0.le

/-- Plus players. -/
lemma cell_le_tilt' (hσ : IsStrat σ) (hP : Law P) (hQ : Law Q) (i : Fin n) (h : Hist n)
    (u T : ℝ) (hu : u ≤ 1)
    (hT : ∀ f : Fin h.length → X, 0 < wt σ i h (List.ofFn f) → -T ≤ R P Q (List.ofFn f)) :
    cell σ Q i h ≤ exp ((1-u) * T) * cell σ (tilt P Q u) i h := by
  unfold cell
  rw [mul_sum]
  refine sum_le_sum fun f _ => ?_
  rcases eq_or_lt_of_le (wt_nonneg hσ i h (List.ofFn f)) with h0 | h0
  · rw [← h0]; simp
  rw [prod_tilt' hP hQ u f, mul_assoc]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) ?_
  · have := mul_le_mul_of_nonneg_left (hT f h0) (sub_nonneg.2 hu)
    linarith
  exact mul_nonneg (prod_nonneg fun _ _ => (tilt_pos hP hQ _ _).le) h0.le

/-! ## Regular nodes -/

noncomputable def pr (σ : Strat X n) (μ : X → ℝ) (h : Hist n) : ℝ := ∏ i, cell σ μ i h

noncomputable def M (σ : Strat X n) (P Q : X → ℝ) (h : Hist n) : ℝ := min (pr σ P h) (pr σ Q h)

lemma pr_nonneg (hσ : IsStrat σ) (hμ : ∀ z, 0 ≤ μ z) (h : Hist n) : 0 ≤ pr σ μ h :=
  prod_nonneg fun i _ => cell_nonneg hσ hμ i h

lemma M_nonneg (hσ : IsStrat σ) (hP : Law P) (hQ : Law Q) (h : Hist n) : 0 ≤ M σ P Q h :=
  le_min (pr_nonneg hσ (fun z => (hP.pos z).le) h) (pr_nonneg hσ (fun z => (hQ.pos z).le) h)

/-- The last action reveals little, and the node has positive probability. -/
def Reg (σ : Strat X n) (P Q : X → ℝ) (d : ℝ) : Hist n → Prop
  | [] => False
  | a :: h => (∀ j, 0 < cell σ P j (a :: h)) ∧ ∀ j, |B σ P Q j (a :: h) - B σ P Q j h| ≤ d

/-- The band, transported to the likelihoods of a regular node. -/
lemma reg_paths (hσ : IsStrat σ) (hP : Law P) {K d : ℝ} (hb : Band σ P Q K)
    (a : Fin n → Bool) (h : Hist n) (hr : Reg σ P Q d (a :: h)) (i : Fin n)
    (g : Fin (h.length+1) → X) (hf : 0 < wt σ i (a :: h) (List.ofFn g)) :
    (a i = false → R P Q (List.ofFn g) ≤
        K + ((n:ℝ)-1) * d - ∑ j ∈ univ.erase i, B σ P Q j (a :: h)) ∧
    (a i = true → -(K + ((n:ℝ)-1) * d + ∑ j ∈ univ.erase i, B σ P Q j (a :: h)) ≤
        R P Q (List.ofFn g)) := by
  have e : List.ofFn g = g 0 :: List.ofFn (fun k : Fin h.length => g k.succ) := List.ofFn_succ
  rw [e] at hf ⊢
  simp only [wt] at hf
  have hw : 0 < wt σ i h (List.ofFn fun k : Fin h.length => g k.succ) :=
    pos_of_mul_pos_left hf (hσ.nonneg _ _ _ _)
  have hs : 0 < σ i h (g 0 :: List.ofFn fun k : Fin h.length => g k.succ) (a i) :=
    pos_of_mul_pos_right hf (wt_nonneg hσ _ _ _)
  have hpos : ∀ j, 0 < cell σ P j h := fun j =>
    lt_of_lt_of_le (hr.1 j) (cell_cons_le hσ hP j a h)
  have hdiff : |∑ j ∈ univ.erase i, B σ P Q j (a :: h) - ∑ j ∈ univ.erase i, B σ P Q j h|
      ≤ ((n:ℝ)-1) * d := by
    rw [← sum_sub_distrib]
    refine le_trans (abs_sum_le_sum_abs _ _) (le_trans (sum_le_sum fun j _ => hr.2 j) ?_)
    have hn : 1 ≤ n := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    simp [card_erase_of_mem, Nat.cast_sub hn]
  rw [abs_le] at hdiff
  have := hb i h (g 0) (fun k => g k.succ) hpos hw
  constructor
  · intro ha
    rw [ha] at hs
    have := this.1 hs
    linarith
  · intro ha
    rw [ha] at hs
    have := this.2 hs
    linarith

lemma sum_erase_B (P Q : X → ℝ) (h : Hist n) (i : Fin n) :
    ∑ j ∈ univ.erase i, B σ P Q j h = ∑ j, B σ P Q j h - B σ P Q i h := by
  rw [sum_erase_eq_sub (mem_univ i)]

lemma sum_B (h : Hist n) (hp : ∀ j, 0 < cell σ P j h) (hq : ∀ j, 0 < cell σ Q j h) :
    ∑ j, B σ P Q j h = log (pr σ P h) - log (pr σ Q h) := by
  unfold B pr
  rw [sum_sub_distrib, log_prod (fun j _ => (hp j).ne'), log_prod (fun j _ => (hq j).ne')]

lemma log_pr (h : Hist n) (hp : ∀ j, 0 < cell σ μ j h) :
    log (pr σ μ h) = ∑ j, log (cell σ μ j h) := log_prod (fun j _ => (hp j).ne')

/-- Unanimous minus node: `p^(1+(n-1)u) ≤ e^(unH) A q^((n-1)u)`. -/
lemma unan_minus (hσ : IsStrat σ) (hP : Law P) (hQ : Law Q) {K d : ℝ} (hb : Band σ P Q K)
    (h : Hist n) (hr : Reg σ P Q d ((fun _ => false) :: h)) (u : ℝ) (hu : 0 ≤ u) :
    (1 + ((n:ℝ)-1) * u) * log (pr σ P ((fun _ => false) :: h)) ≤
      u * n * (K + ((n:ℝ)-1) * d) + log (pr σ (tilt P Q u) ((fun _ => false) :: h))
        + ((n:ℝ)-1) * u * log (pr σ Q ((fun _ => false) :: h)) := by
  set g : Hist n := (fun _ => false) :: h with hg
  have hp : ∀ j, 0 < cell σ P j g := hr.1
  have hq : ∀ j, 0 < cell σ Q j g := fun j => (cell_pos_iff hσ hP.pos hQ.pos j g).1 (hp j)
  have each : ∀ i, log (cell σ P i g) ≤
      u * (K + ((n:ℝ)-1) * d - (∑ j, B σ P Q j g - B σ P Q i g))
        + log (cell σ (tilt P Q u) i g) := by
    intro i
    have h1 := cell_le_tilt hσ hP hQ i g u
      (K + ((n:ℝ)-1) * d - ∑ j ∈ univ.erase i, B σ P Q j g) hu
      (fun f hf => (reg_paths hσ hP hb _ h hr i f hf).1 rfl)
    have hA : 0 < cell σ (tilt P Q u) i g :=
      pos_of_mul_pos_right (lt_of_lt_of_le (hp i) h1) (exp_pos _).le
    have := log_le_log (hp i) h1
    rwa [log_mul (exp_pos _).ne' hA.ne', log_exp, sum_erase_B] at this
  have hA : ∀ i, 0 < cell σ (tilt P Q u) i g := by
    intro i
    have h1 := cell_le_tilt hσ hP hQ i g u
      (K + ((n:ℝ)-1) * d - ∑ j ∈ univ.erase i, B σ P Q j g) hu
      (fun f hf => (reg_paths hσ hP hb _ h hr i f hf).1 rfl)
    exact pos_of_mul_pos_right (lt_of_lt_of_le (hp i) h1) (exp_pos _).le
  have := sum_le_sum fun i (_ : i ∈ univ) => each i
  rw [sum_add_distrib, ← log_pr g hp, ← log_pr g hA, ← mul_sum, sum_sub_distrib, sum_sub_distrib,
    sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
    sum_B g hp hq] at this
  nlinarith

/-- Unanimous plus node. -/
lemma unan_plus (hσ : IsStrat σ) (hP : Law P) (hQ : Law Q) {K d : ℝ} (hb : Band σ P Q K)
    (h : Hist n) (hr : Reg σ P Q d ((fun _ => true) :: h)) (v : ℝ) (hv : 0 ≤ v) :
    (1 + ((n:ℝ)-1) * v) * log (pr σ Q ((fun _ => true) :: h)) ≤
      v * n * (K + ((n:ℝ)-1) * d) + log (pr σ (tilt P Q (1-v)) ((fun _ => true) :: h))
        + ((n:ℝ)-1) * v * log (pr σ P ((fun _ => true) :: h)) := by
  set g : Hist n := (fun _ => true) :: h with hg
  have hp : ∀ j, 0 < cell σ P j g := hr.1
  have hq : ∀ j, 0 < cell σ Q j g := fun j => (cell_pos_iff hσ hP.pos hQ.pos j g).1 (hp j)
  have h1 : ∀ i, cell σ Q i g ≤ exp ((1-(1-v)) *
      (K + ((n:ℝ)-1) * d + ∑ j ∈ univ.erase i, B σ P Q j g)) * cell σ (tilt P Q (1-v)) i g :=
    fun i => cell_le_tilt' hσ hP hQ i g (1-v) _ (by linarith)
      (fun f hf => (reg_paths hσ hP hb _ h hr i f hf).2 rfl)
  have hA : ∀ i, 0 < cell σ (tilt P Q (1-v)) i g := fun i =>
    pos_of_mul_pos_right (lt_of_lt_of_le (hq i) (h1 i)) (exp_pos _).le
  have each : ∀ i, log (cell σ Q i g) ≤
      v * (K + ((n:ℝ)-1) * d + (∑ j, B σ P Q j g - B σ P Q i g))
        + log (cell σ (tilt P Q (1-v)) i g) := by
    intro i
    have := log_le_log (hq i) (h1 i)
    rwa [log_mul (exp_pos _).ne' (hA i).ne', log_exp, sum_erase_B, sub_sub_cancel] at this
  have := sum_le_sum fun i (_ : i ∈ univ) => each i
  rw [sum_add_distrib, ← log_pr g hq, ← log_pr g hA, ← mul_sum, sum_add_distrib, sum_sub_distrib,
    sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
    sum_B g hp hq] at this
  nlinarith

/-- Mixed node with `r` plus players, tilted at `r/n`: `p^(1-r/n) q^(r/n)` is small. -/
lemma mixed_node (hσ : IsStrat σ) (hP : Law P) (hQ : Law Q) {K d : ℝ} (hb : Band σ P Q K)
    (hH : 0 ≤ K + ((n:ℝ)-1) * d) (hn : 0 < n)
    (a : Fin n → Bool) (h : Hist n) (hr : Reg σ P Q d (a :: h)) (u : ℝ)
    (hu : u = ((univ.filter fun i => a i = true).card : ℝ) / n) :
    (1 - u) * log (pr σ P (a :: h)) + u * log (pr σ Q (a :: h)) ≤
      n * (K + ((n:ℝ)-1) * d) + log (pr σ (tilt P Q u) (a :: h)) := by
  set g : Hist n := a :: h with hg
  set T := K + ((n:ℝ)-1) * d with hTdef
  set S := ∑ j, B σ P Q j g with hS
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp : ∀ j, 0 < cell σ P j g := hr.1
  have hq : ∀ j, 0 < cell σ Q j g := fun j => (cell_pos_iff hσ hP.pos hQ.pos j g).1 (hp j)
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hu1 : u ≤ 1 := by
    rw [hu, div_le_one hn']
    exact_mod_cast (card_filter_le _ _).trans (by simp)
  have each : ∀ i, 0 < cell σ (tilt P Q u) i g ∧
      (if a i = true then log (cell σ Q i g) else log (cell σ P i g)) ≤
      (if a i = true then (1-u) * (T + (S - B σ P Q i g)) else u * (T - (S - B σ P Q i g)))
        + log (cell σ (tilt P Q u) i g) := by
    intro i
    rcases Bool.eq_false_or_eq_true (a i) with ha | ha
    · have h1 := cell_le_tilt' hσ hP hQ i g u
        (T + ∑ j ∈ univ.erase i, B σ P Q j g) hu1
        (fun f hf => (reg_paths hσ hP hb a h hr i f hf).2 ha)
      have hA : 0 < cell σ (tilt P Q u) i g :=
        pos_of_mul_pos_right (lt_of_lt_of_le (hq i) h1) (exp_pos _).le
      refine ⟨hA, ?_⟩
      have := log_le_log (hq i) h1
      rw [log_mul (exp_pos _).ne' hA.ne', log_exp, sum_erase_B] at this
      simpa [ha] using this
    · have h1 := cell_le_tilt hσ hP hQ i g u
        (T - ∑ j ∈ univ.erase i, B σ P Q j g) hu0
        (fun f hf => (reg_paths hσ hP hb a h hr i f hf).1 ha)
      have hA : 0 < cell σ (tilt P Q u) i g :=
        pos_of_mul_pos_right (lt_of_lt_of_le (hp i) h1) (exp_pos _).le
      refine ⟨hA, ?_⟩
      have := log_le_log (hp i) h1
      rw [log_mul (exp_pos _).ne' hA.ne', log_exp, sum_erase_B] at this
      simpa [ha] using this
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => (each i).2
  rw [sum_add_distrib, ← log_pr g (fun i => (each i).1)] at hsum
  -- rewrite both sides
  set r : ℝ := ((univ.filter fun i => a i = true).card : ℝ) with hrdef
  set SP := ∑ i, if a i = true then B σ P Q i g else 0 with hSP
  have hL : ∑ i, (if a i = true then log (cell σ Q i g) else log (cell σ P i g))
      = log (pr σ P g) - SP := by
    rw [log_pr g hp, hSP, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases ha : a i = true <;> simp [ha, B]
  have hR : ∑ i, (if a i = true then (1-u) * (T + (S - B σ P Q i g))
        else u * (T - (S - B σ P Q i g)))
      = r * ((1-u) * (T+S)) + (n - r) * (u * (T - S)) - (1-u) * SP + u * (S - SP) := by
    have e : ∀ i, (if a i = true then (1-u) * (T + (S - B σ P Q i g))
          else u * (T - (S - B σ P Q i g)))
        = (if a i = true then (1:ℝ) else 0) * ((1-u) * (T+S))
          + (1 - (if a i = true then (1:ℝ) else 0)) * (u * (T - S))
          - (1-u) * (if a i = true then B σ P Q i g else 0)
          + u * (B σ P Q i g - (if a i = true then B σ P Q i g else 0)) := by
      intro i
      by_cases ha : a i = true <;> simp [ha] <;> ring
    simp only [e]
    rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum,
      ← mul_sum, sum_sub_distrib, sum_sub_distrib, ← hSP, ← hS, sum_boole, ← hrdef]
    simp
  rw [hL, hR] at hsum
  have hS' : S = log (pr σ P g) - log (pr σ Q g) := sum_B g hp hq
  have hur : r = u * n := by rw [hu]; field_simp
  have hT : r * ((1-u) * T) + (n - r) * (u * T) ≤ n * T := by
    have h1 : r * (1-u) + (n - r) * u ≤ n := by
      rw [hur]
      nlinarith [mul_nonneg (mul_nonneg hn'.le hu0) hu0,
        mul_nonneg hn'.le (mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 hu1))]
    have := mul_le_mul_of_nonneg_right h1 hH
    nlinarith
  have key : r * ((1-u) * (T+S)) + (n - r) * (u * (T - S)) - (1-u) * SP + u * (S - SP)
      = (r * ((1-u) * T) + (n - r) * (u * T)) + u * S - SP := by
    rw [hur]; ring
  rw [key] at hsum
  have e : (1 - u) * log (pr σ P g) + u * log (pr σ Q g) = log (pr σ P g) - u * S := by
    rw [hS']; ring
  rw [e]
  have h2 : log (pr σ P g) - u * S = log (pr σ P g) - SP - (u * S - SP) := by ring
  linarith

/-! ## Mass of the regular nodes -/

open Classical in
/-- Regular nodes of length `s+1` with last profile `a`. -/
noncomputable def RN (σ : Strat X n) (P Q : X → ℝ) (d : ℝ) (s : ℕ) (a : Fin n → Bool) :
    Finset (Hist n) := (H n s).filter fun h => Reg σ P Q d (a :: h)

lemma sum_tilt_le (hσ : IsStrat σ) (hP : Law P) (hQ : Law Q) (d : ℝ) (s : ℕ)
    (a : Fin n → Bool) (u : ℝ) :
    ∑ h ∈ RN σ P Q d s a, pr σ (tilt P Q u) (a :: h) ≤ exp (-(n * c P Q u * (s+1))) := by
  have hnn : ∀ g : Hist n, 0 ≤ pr σ (tilt P Q u) g :=
    fun g => pr_nonneg hσ (fun z => (tilt_pos hP hQ u z).le) g
  calc ∑ h ∈ RN σ P Q d s a, pr σ (tilt P Q u) (a :: h)
      ≤ ∑ h ∈ H n s, pr σ (tilt P Q u) (a :: h) := by
        classical
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => hnn _
    _ ≤ ∑ h ∈ H n s, ∑ b : Fin n → Bool, pr σ (tilt P Q u) (b :: h) :=
        sum_le_sum fun h _ => single_le_sum (fun b _ => hnn (b :: h)) (mem_univ a)
    _ = ∑ h ∈ H n (s+1), pr σ (tilt P Q u) h := (sum_H_succ s _).symm
    _ = exp (-(n * c P Q u * (s+1))) := by
        unfold pr
        rw [sum_cells hσ, M_eq hP hQ, ← exp_nat_mul, ← exp_nat_mul]
        congr 1; push_cast; ring

/-- Common Hölder step for both unanimous profiles. -/
lemma unan_sum {ι : Type*} (s : Finset ι) (p q A : ι → ℝ) (E F D : ℝ) (hD : 1 ≤ D)
    (hp : ∀ i ∈ s, 0 < p i) (hq : ∀ i ∈ s, 0 < q i) (hA : ∀ i ∈ s, 0 < A i)
    (h : ∀ i ∈ s, D * log (p i) ≤ E + log (A i) + (D-1) * log (q i))
    (hAs : ∑ i ∈ s, A i ≤ exp F) (hqs : ∑ i ∈ s, q i ≤ 1) :
    ∑ i ∈ s, p i ≤ exp ((E + F) / D) := by
  have hD0 : 0 < D := by linarith
  have h1 : ∀ i ∈ s, p i ≤ exp (E / D) * (A i ^ D⁻¹ * q i ^ (1 - D⁻¹)) := by
    intro i hi
    rw [rpow_def_of_pos (hA i hi), rpow_def_of_pos (hq i hi), ← exp_add, ← exp_add]
    conv_lhs => rw [← exp_log (hp i hi)]
    refine exp_le_exp.2 ?_
    have e : E / D + (log (A i) * D⁻¹ + log (q i) * (1 - D⁻¹))
        = (E + log (A i) + (D-1) * log (q i)) / D := by field_simp; ring
    rw [e, le_div_iff₀ hD0, mul_comm]
    exact h i hi
  have h2 := holder s A q D⁻¹ (by positivity) (inv_le_one_of_one_le₀ hD)
    (fun i hi => (hA i hi).le) (fun i hi => (hq i hi).le)
  have h3 : (∑ i ∈ s, A i) ^ D⁻¹ * (∑ i ∈ s, q i) ^ (1 - D⁻¹) ≤ exp (F / D) := by
    have a1 : (∑ i ∈ s, A i) ^ D⁻¹ ≤ exp (F / D) := by
      rw [div_eq_mul_inv, exp_mul]
      exact rpow_le_rpow (sum_nonneg fun i hi => (hA i hi).le) hAs (by positivity)
    have a2 : (∑ i ∈ s, q i) ^ (1 - D⁻¹) ≤ 1 :=
      rpow_le_one (sum_nonneg fun i hi => (hq i hi).le) hqs
        (sub_nonneg.2 (inv_le_one_of_one_le₀ hD))
    calc _ ≤ exp (F / D) * 1 := mul_le_mul a1 a2
          (rpow_nonneg (sum_nonneg fun i hi => (hq i hi).le) _) (exp_pos _).le
      _ = _ := mul_one _
  calc ∑ i ∈ s, p i ≤ ∑ i ∈ s, exp (E / D) * (A i ^ D⁻¹ * q i ^ (1 - D⁻¹)) := sum_le_sum h1
    _ = exp (E / D) * ∑ i ∈ s, A i ^ D⁻¹ * q i ^ (1 - D⁻¹) := (mul_sum _ _ _).symm
    _ ≤ exp (E / D) * exp (F / D) := mul_le_mul_of_nonneg_left (h2.trans h3) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

lemma reg_pr_pos (hσ : IsStrat σ) (hP : Law P) (hQ : Law Q) {d : ℝ} {a : Fin n → Bool}
    {h : Hist n} (hr : Reg σ P Q d (a :: h)) :
    0 < pr σ P (a :: h) ∧ 0 < pr σ Q (a :: h) :=
  ⟨prod_pos fun j _ => hr.1 j, prod_pos fun j _ => (cell_pos_iff hσ hP.pos hQ.pos j _).1 (hr.1 j)⟩

lemma tilt_pr_pos (hσ : IsStrat σ) (hP : Law P) (hQ : Law Q) (u : ℝ) {d : ℝ}
    {a : Fin n → Bool} {h : Hist n} (hr : Reg σ P Q d (a :: h)) :
    0 < pr σ (tilt P Q u) (a :: h) :=
  prod_pos fun j _ => (cell_pos_iff hσ hP.pos (tilt_pos hP hQ u) j _).1 (hr.1 j)

lemma sum_pr_le_one (hσ : IsStrat σ) (hP : Law P) (d : ℝ) (s : ℕ) (a : Fin n → Bool) :
    ∑ h ∈ RN σ P Q d s a, pr σ P (a :: h) ≤ 1 := by
  have hnn : ∀ g : Hist n, 0 ≤ pr σ P g := fun g => pr_nonneg hσ (fun z => (hP.pos z).le) g
  calc ∑ h ∈ RN σ P Q d s a, pr σ P (a :: h)
      ≤ ∑ h ∈ H n s, pr σ P (a :: h) := by
        classical
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => hnn _
    _ ≤ ∑ h ∈ H n s, ∑ b : Fin n → Bool, pr σ P (b :: h) :=
        sum_le_sum fun h _ => single_le_sum (fun b _ => hnn (b :: h)) (mem_univ a)
    _ = ∑ h ∈ H n (s+1), pr σ P h := (sum_H_succ s _).symm
    _ = 1 := by
        unfold pr
        rw [sum_cells hσ, hP.sum_one, one_pow, one_pow]

lemma sum_Q_le_one (hσ : IsStrat σ) (hQ : Law Q) (d : ℝ) (s : ℕ) (a : Fin n → Bool) :
    ∑ h ∈ RN σ P Q d s a, pr σ Q (a :: h) ≤ 1 := by
  have hnn : ∀ g : Hist n, 0 ≤ pr σ Q g := fun g => pr_nonneg hσ (fun z => (hQ.pos z).le) g
  calc ∑ h ∈ RN σ P Q d s a, pr σ Q (a :: h)
      ≤ ∑ h ∈ H n s, pr σ Q (a :: h) := by
        classical
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => hnn _
    _ ≤ ∑ h ∈ H n s, ∑ b : Fin n → Bool, pr σ Q (b :: h) :=
        sum_le_sum fun h _ => single_le_sum (fun b _ => hnn (b :: h)) (mem_univ a)
    _ = ∑ h ∈ H n (s+1), pr σ Q h := (sum_H_succ s _).symm
    _ = 1 := by
        unfold pr
        rw [sum_cells hσ, hQ.sum_one, one_pow, one_pow]

/-- `G` is below both wrong-consensus exponents. -/
structure Below (P Q : X → ℝ) (n : ℕ) (G : ℝ) : Prop where
  nonneg : 0 ≤ G
  minus : ∃ u, 0 ≤ u ∧ u ≤ 1 ∧ G ≤ n * c P Q u / (1 + ((n : ℝ) - 1) * u)
  plus : ∃ v, 0 ≤ v ∧ v ≤ 1 ∧ G ≤ n * c P Q (1 - v) / (1 + ((n : ℝ) - 1) * v)

lemma unan_exponent {n : ℕ} (hn : 2 ≤ n) {u T G C : ℝ} {s : ℕ} (hu : 0 ≤ u) (hT : 0 ≤ T)
    (hG : G ≤ n * C / (1 + ((n : ℝ) - 1) * u)) :
    (u * n * T + -(n * C * (s+1))) / (1 + ((n:ℝ)-1) * u) ≤ n * T - G * (s+1) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set D := 1 + ((n:ℝ)-1) * u with hD
  have hD0 : 0 < D := by rw [hD]; nlinarith
  have huD : u ≤ D := by rw [hD]; nlinarith
  rw [le_div_iff₀ hD0] at hG
  rw [div_le_iff₀ hD0]
  have h1 := mul_le_mul_of_nonneg_right huD (mul_nonneg (Nat.cast_nonneg n) hT : (0:ℝ) ≤ n * T)
  have h2 := mul_le_mul_of_nonneg_right hG (by positivity : (0:ℝ) ≤ s+1)
  nlinarith

lemma reg_profile (hσ : IsStrat σ) (hP : Law P) (hQ : Law Q) {K d G : ℝ} (hb : Band σ P Q K)
    (hK : 0 ≤ K) (hd : 0 ≤ d) (hn : 2 ≤ n) (hG : Below P Q n G) (s : ℕ) (a : Fin n → Bool) :
    ∑ h ∈ RN σ P Q d s a, M σ P Q (a :: h) ≤
      exp (n * (K + ((n:ℝ)-1) * d) - G * (s+1)) := by
  classical
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by linarith
  set T := K + ((n:ℝ)-1) * d with hTdef
  have hT : 0 ≤ T := by rw [hTdef]; nlinarith
  obtain ⟨uB, huB, huB', hGB⟩ := hG.minus
  obtain ⟨uA, huA, huA', hGA⟩ := hG.plus
  have hreg : ∀ h ∈ RN σ P Q d s a, Reg σ P Q d (a :: h) := fun h hh => (mem_filter.1 hh).2
  by_cases h0 : a = fun _ => false
  · refine (sum_le_sum fun h _ => min_le_left _ _).trans ?_
    refine (unan_sum _ (fun h => pr σ P (a :: h)) (fun h => pr σ Q (a :: h))
      (fun h => pr σ (tilt P Q uB) (a :: h)) (uB * n * T) (-(n * c P Q uB * (s+1)))
      (1 + ((n:ℝ)-1) * uB) (by nlinarith) (fun h hh => (reg_pr_pos hσ hP hQ (hreg h hh)).1)
      (fun h hh => (reg_pr_pos hσ hP hQ (hreg h hh)).2)
      (fun h hh => tilt_pr_pos hσ hP hQ uB (hreg h hh)) ?_
      (sum_tilt_le hσ hP hQ d s a uB) (sum_Q_le_one hσ hQ d s a)).trans ?_
    · intro h hh
      have hr := hreg h hh
      subst h0
      have := unan_minus hσ hP hQ hb h hr uB huB
      rw [add_sub_cancel_left]; exact this
    · exact exp_le_exp.2 (unan_exponent hn huB hT hGB)
  by_cases h1 : a = fun _ => true
  · refine (sum_le_sum fun h _ => min_le_right _ _).trans ?_
    refine (unan_sum _ (fun h => pr σ Q (a :: h)) (fun h => pr σ P (a :: h))
      (fun h => pr σ (tilt P Q (1-uA)) (a :: h)) (uA * n * T) (-(n * c P Q (1-uA) * (s+1)))
      (1 + ((n:ℝ)-1) * uA) (by nlinarith) (fun h hh => (reg_pr_pos hσ hP hQ (hreg h hh)).2)
      (fun h hh => (reg_pr_pos hσ hP hQ (hreg h hh)).1)
      (fun h hh => tilt_pr_pos hσ hP hQ (1-uA) (hreg h hh)) ?_
      (sum_tilt_le hσ hP hQ d s a (1-uA)) (sum_pr_le_one hσ hP d s a)).trans ?_
    · intro h hh
      have hr := hreg h hh
      subst h1
      have := unan_plus hσ hP hQ hb h hr uA huA
      rw [add_sub_cancel_left]; exact this
    · exact exp_le_exp.2 (unan_exponent hn huA hT hGA)
  set r := (univ.filter fun i => a i = true).card with hr
  have hr1 : 1 ≤ r := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
    exact card_pos.2 ⟨i, by simpa using hi⟩
  have hrn : r + 1 ≤ n := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h1
    have : r < (univ : Finset (Fin n)).card :=
      card_lt_card ⟨filter_subset _ _, fun h => hi (by simpa using h (mem_univ i))⟩
    simpa using this
  set u := (r:ℝ) / n with hu
  have hr1' : (1:ℝ) ≤ r := by exact_mod_cast hr1
  have hrn' : (r:ℝ) + 1 ≤ n := by exact_mod_cast hrn
  have hu_lo : 1 / (n:ℝ) ≤ u := div_le_div_of_nonneg_right hr1' hn'.le
  have hu_hi : u ≤ 1 - 1 / (n:ℝ) := by
    rw [hu, one_sub_div hn'.ne']
    exact div_le_div_of_nonneg_right (by linarith) hn'.le
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := hu_hi.trans (by have : (0:ℝ) ≤ 1 / n := by positivity
                                      linarith)
  have hgap : G ≤ n * c P Q u :=
    mixed_gap hP hQ n hn G u uB uA hu_lo hu_hi huB huB' huA huA' hGB hGA
  have each : ∀ h ∈ RN σ P Q d s a,
      M σ P Q (a :: h) ≤ exp (n * T) * pr σ (tilt P Q u) (a :: h) := by
    intro h hh
    have hR := hreg h hh
    have hp := reg_pr_pos hσ hP hQ hR
    have hA := tilt_pr_pos hσ hP hQ u hR
    have hm : 0 < M σ P Q (a :: h) := lt_min hp.1 hp.2
    have h3 := mixed_node hσ hP hQ hb hT hn0 a h hR u hu
    have h4 := log_le_log hm (min_le_left (pr σ P (a :: h)) (pr σ Q (a :: h)))
    have h5 := log_le_log hm (min_le_right (pr σ P (a :: h)) (pr σ Q (a :: h)))
    change log (M σ P Q (a :: h)) ≤ _ at h4 h5
    have h6 := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hu1)
    have h7 := mul_le_mul_of_nonneg_left h5 hu0
    rw [← exp_log hm, ← exp_log hA, ← exp_add]
    exact exp_le_exp.2 (by nlinarith)
  calc ∑ h ∈ RN σ P Q d s a, M σ P Q (a :: h)
      ≤ ∑ h ∈ RN σ P Q d s a, exp (n * T) * pr σ (tilt P Q u) (a :: h) := sum_le_sum each
    _ = exp (n * T) * ∑ h ∈ RN σ P Q d s a, pr σ (tilt P Q u) (a :: h) := (mul_sum _ _ _).symm
    _ ≤ exp (n * T) * exp (-(n * c P Q u * (s+1))) :=
        mul_le_mul_of_nonneg_left (sum_tilt_le hσ hP hQ d s a u) (exp_pos _).le
    _ ≤ exp (n * T - G * (s+1)) := by
        rw [← exp_add]
        have := mul_le_mul_of_nonneg_right hgap (by positivity : (0:ℝ) ≤ s+1)
        exact exp_le_exp.2 (by linarith)

open Classical in
lemma reg_mass (hσ : IsStrat σ) (hP : Law P) (hQ : Law Q) {K d G : ℝ} (hb : Band σ P Q K)
    (hK : 0 ≤ K) (hd : 0 ≤ d) (hn : 2 ≤ n) (hG : Below P Q n G) (s : ℕ) :
    ∑ g ∈ H n (s+1), (if Reg σ P Q d g then M σ P Q g else 0) ≤
      2^n * exp (n * (K + ((n:ℝ)-1) * d) - G * (s+1)) := by
  rw [sum_H_succ, sum_comm]
  refine le_trans (sum_le_sum fun a (_ : a ∈ univ) => ?_) (le_of_eq (by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]))
  rw [← sum_filter]
  exact reg_profile hσ hP hQ hb hK hd hn hG s a

/-! ## The switching lemma -/

lemma M_children (hσ : IsStrat σ) (hP : Law P) (hQ : Law Q) (h : Hist n) :
    ∑ a : Fin n → Bool, M σ P Q (a :: h) ≤ M σ P Q h := by
  have key : ∀ μ : X → ℝ, ∑ z, μ z = 1 → ∑ a : Fin n → Bool, pr σ μ (a :: h) = pr σ μ h := by
    intro μ hμ
    unfold pr
    rw [sum_children hσ, hμ, one_pow, one_mul]
  refine le_min ?_ ?_
  · exact (sum_le_sum fun a _ => min_le_left _ _).trans (key P hP.sum_one).le
  · exact (sum_le_sum fun a _ => min_le_right _ _).trans (key Q hQ.sum_one).le

lemma sum_drop (hσ : IsStrat σ) (hP : Law P) (hQ : Law Q) (φ : Hist n → ℝ) (hφ : ∀ g, 0 ≤ φ g)
    (m k : ℕ) : ∑ h ∈ H n (m+k), φ (h.drop k) * M σ P Q h ≤ ∑ g ∈ H n m, φ g * M σ P Q g := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine le_trans ?_ ih
    rw [← Nat.add_assoc, sum_H_succ]
    refine sum_le_sum fun h _ => ?_
    simp only [List.drop_succ_cons]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (M_children hσ hP hQ h) (hφ _)

lemma cell_le_one (hσ : IsStrat σ) (hP : Law P) (i : Fin n) (h : Hist n) : cell σ P i h ≤ 1 := by
  induction h with
  | nil => simp [cell, wt]
  | cons a h ih => exact (cell_cons_le hσ hP i a h).trans ih

noncomputable def V (σ : Strat X n) (P Q : X → ℝ) (g : Hist n) : ℝ :=
  ∑ j, (-log (cell σ P j g) - log (cell σ Q j g))

lemma singular_V (hσ : IsStrat σ) (hP : Law P) (hQ : Law Q) {d : ℝ} :
    ∀ (m : ℕ) (g : Hist n), (∀ j, 0 < cell σ P j g) → m ≤ g.length →
      (∀ k < m, ¬ Reg σ P Q d (g.drop k)) → (m:ℝ) * d ≤ V σ P Q g := by
  intro m
  induction m with
  | zero =>
    intro g hg _ _
    rw [Nat.cast_zero, zero_mul]
    refine sum_nonneg fun j _ => ?_
    have hq := (cell_pos_iff hσ hP.pos hQ.pos j g).1 (hg j)
    have h1 := log_nonpos (hg j).le (cell_le_one hσ hP j g)
    have h2 := log_nonpos hq.le (cell_le_one hσ hQ j g)
    linarith
  | succ m ih =>
    intro g hg hlen hs
    cases g with
    | nil => simp at hlen
    | cons a g =>
      have hg0 : ∀ j, 0 < cell σ P j g := fun j =>
        lt_of_lt_of_le (hg j) (cell_cons_le hσ hP j a g)
      have h1 := ih g hg0 (by simpa using hlen) fun k hk => by
        simpa using hs (k+1) (by omega)
      have h2 : ¬ Reg σ P Q d (a :: g) := by simpa using hs 0 (by omega)
      obtain ⟨j, hj⟩ : ∃ j, d < |B σ P Q j (a :: g) - B σ P Q j g| := by
        by_contra h
        push Not at h
        exact h2 ⟨hg, h⟩
      have mono : ∀ μ : X → ℝ, Law μ → ∀ i, 0 < cell σ μ i (a :: g) →
          log (cell σ μ i (a :: g)) ≤ log (cell σ μ i g) :=
        fun μ hμ i hp => log_le_log hp (cell_cons_le hσ hμ i a g)
      have hq : ∀ i, 0 < cell σ Q i (a :: g) := fun i =>
        (cell_pos_iff hσ hP.pos hQ.pos i _).1 (hg i)
      have step : ∀ i, |B σ P Q i (a :: g) - B σ P Q i g| ≤
          (-log (cell σ P i (a :: g)) - log (cell σ Q i (a :: g)))
            - (-log (cell σ P i g) - log (cell σ Q i g)) := by
        intro i
        have m1 := mono P hP i (hg i)
        have m2 := mono Q hQ i (hq i)
        unfold B
        rw [abs_le]; constructor <;> linarith
      have h3 : d ≤ V σ P Q (a :: g) - V σ P Q g := by
        unfold V
        rw [← sum_sub_distrib]
        refine le_trans (le_of_lt (lt_of_lt_of_le hj (step j))) ?_
        exact single_le_sum (fun i _ => le_trans (abs_nonneg _) (step i)) (mem_univ j)
      push_cast; linarith

lemma singular_M (hσ : IsStrat σ) (hP : Law P) (hQ : Law Q) {d : ℝ} (L : ℕ) (g : Hist n)
    (hL : L ≤ g.length) (hs : ∀ k < L, ¬ Reg σ P Q d (g.drop k)) :
    M σ P Q g ≤ exp (-(L * d / 2)) := by
  rcases eq_or_lt_of_le (M_nonneg hσ hP hQ g) with h0 | h0
  · rw [← h0]; exact (exp_pos _).le
  have hp : 0 < pr σ P g := lt_of_lt_of_le h0 (min_le_left _ _)
  have hg : ∀ j, 0 < cell σ P j g := fun j =>
    lt_of_le_of_ne (cell_nonneg hσ (fun z => (hP.pos z).le) j g) fun h =>
      hp.ne' (prod_eq_zero (mem_univ j) h.symm)
  have hq : ∀ j, 0 < cell σ Q j g := fun j => (cell_pos_iff hσ hP.pos hQ.pos j g).1 (hg j)
  have hV := singular_V hσ hP hQ L g hg hL hs
  have e : V σ P Q g = -log (pr σ P g) - log (pr σ Q g) := by
    rw [log_pr g hg, log_pr g hq, V, sum_sub_distrib, sum_neg_distrib]
  have h1 := log_le_log h0 (min_le_left (pr σ P g) (pr σ Q g))
  have h2 := log_le_log h0 (min_le_right (pr σ P g) (pr σ Q g))
  change log (M σ P Q g) ≤ _ at h1 h2
  rw [← exp_log h0]
  exact exp_le_exp.2 (by linarith)

/-- Public overlap decays at rate `G`. -/
theorem overlap_bound (hσ : IsStrat σ) (hP : Law P) (hQ : Law Q) {K G : ℝ} (hb : Band σ P Q K)
    (hK : 0 ≤ K) (hn : 2 ≤ n) (hG : Below P Q n G) (ε : ℝ) (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ t : ℕ, ∑ h ∈ H n t, M σ P Q h ≤ C * exp (-((G - ε) * t)) := by
  classical
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hG0 := hG.nonneg
  have hnn : (0:ℝ) < n * ((n:ℝ)-1) := by nlinarith
  set η := ε / (n * ((n:ℝ)-1)) with hη
  have hη0 : 0 < η := div_pos hε hnn
  have hηε : (n:ℝ) * ((n:ℝ)-1) * η = ε := mul_div_cancel₀ _ hnn.ne'
  obtain ⟨L, hL⟩ := exists_nat_ge (2 * (n * log 2 + G) / η)
  rw [div_le_iff₀ hη0] at hL
  refine ⟨L * 2^n * exp (n * K + G * L) + exp (G * L), by positivity, fun t => ?_⟩
  rw [add_mul]
  by_cases ht : L ≤ t
  swap
  · have h1 : ∑ h ∈ H n t, M σ P Q h ≤ 1 := by
      have := sum_drop hσ hP hQ (fun _ => 1) (fun _ => zero_le_one) 0 t
      simp only [Nat.zero_add, one_mul] at this
      refine this.trans ?_
      simp [H, M, pr, cell, wt, hP.sum_one, hQ.sum_one]
    have h2 : (1:ℝ) ≤ exp (G * L) * exp (-((G - ε) * t)) := by
      rw [← exp_add]
      refine one_le_exp ?_
      have htL : (t:ℝ) ≤ L := by exact_mod_cast (not_le.1 ht).le
      nlinarith [mul_le_mul_of_nonneg_left htL hG0, mul_nonneg hε.le (Nat.cast_nonneg t : (0:ℝ) ≤ t)]
    have h3 : 0 ≤ L * 2^n * exp (n * K + G * L) * exp (-((G - ε) * t)) := by positivity
    linarith
  set d := η * t with hd
  have hd0 : 0 ≤ d := by positivity
  have split : ∀ h ∈ H n t, M σ P Q h ≤
      (∑ k ∈ range L, (if Reg σ P Q d (h.drop k) then (1:ℝ) else 0) * M σ P Q h)
        + exp (-(L * d / 2)) := by
    intro h hh
    have hM := M_nonneg hσ hP hQ h
    have hsum : ∀ k ∈ range L, 0 ≤ (if Reg σ P Q d (h.drop k) then (1:ℝ) else 0) * M σ P Q h :=
      fun k _ => mul_nonneg (by split <;> norm_num) hM
    by_cases he : ∃ k < L, Reg σ P Q d (h.drop k)
    · obtain ⟨k, hk, hr⟩ := he
      have := single_le_sum hsum (mem_range.2 hk)
      rw [if_pos hr, one_mul] at this
      exact this.trans (le_add_of_nonneg_right (exp_pos _).le)
    · push Not at he
      have := singular_M hσ hP hQ L h (by rw [length_of_mem hh]; exact ht) he
      exact this.trans (le_add_of_nonneg_left (sum_nonneg hsum))
  have reg : ∀ k ∈ range L,
      ∑ h ∈ H n t, (if Reg σ P Q d (h.drop k) then (1:ℝ) else 0) * M σ P Q h
        ≤ 2^n * exp (n * (K + ((n:ℝ)-1) * d) - G * ((t:ℝ) - L)) := by
    intro k hk
    have hk' := mem_range.1 hk
    obtain ⟨s, hs⟩ : ∃ s, t = (s+1) + k := ⟨t - k - 1, by omega⟩
    have h1 := sum_drop hσ hP hQ (fun g => if Reg σ P Q d g then (1:ℝ) else 0)
      (fun g => by split <;> norm_num) (s+1) k
    rw [← hs] at h1
    simp only [ite_mul, one_mul, zero_mul] at h1 ⊢
    refine h1.trans ((reg_mass hσ hP hQ hb hK hd0 hn hG s).trans ?_)
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
    have : (t:ℝ) - L ≤ s + 1 := by
      have : t ≤ s + 1 + L := by omega
      have : (t:ℝ) ≤ s + 1 + L := by exact_mod_cast this
      linarith
    linarith [mul_le_mul_of_nonneg_left this hG0]
  have hsing : ((H n t).card : ℝ) * exp (-(L * d / 2)) ≤ exp (G * L) * exp (-((G - ε) * t)) := by
    have h1 : ((H n t).card : ℝ) ≤ exp (n * log 2 * t) := by
      refine (card_H t).trans (le_of_eq ?_)
      rw [mul_comm (n:ℝ), mul_comm _ (t:ℝ), exp_nat_mul, mul_comm (log 2), exp_nat_mul,
        exp_log two_pos]
    refine (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans ?_
    rw [← exp_add, ← exp_add]
    refine exp_le_exp.2 ?_
    have ht0 : (0:ℝ) ≤ t := Nat.cast_nonneg t
    have := mul_le_mul_of_nonneg_right hL ht0
    have e : (L:ℝ) * d / 2 = L * η * t / 2 := by rw [hd]; ring
    rw [e]
    nlinarith [mul_nonneg hG0 (Nat.cast_nonneg L : (0:ℝ) ≤ L), mul_nonneg hε.le ht0]
  have hreg : (L:ℝ) * (2^n * exp (n * (K + ((n:ℝ)-1) * d) - G * ((t:ℝ) - L)))
      = L * 2^n * exp (n * K + G * L) * exp (-((G - ε) * t)) := by
    have e : (n:ℝ) * (K + ((n:ℝ)-1) * d) - G * ((t:ℝ) - L) = (n * K + G * L) + -((G - ε) * t) := by
      rw [hd, ← hηε]; ring
    rw [e, exp_add]; ring
  calc ∑ h ∈ H n t, M σ P Q h
      ≤ ∑ h ∈ H n t, ((∑ k ∈ range L, (if Reg σ P Q d (h.drop k) then (1:ℝ) else 0) * M σ P Q h)
          + exp (-(L * d / 2))) := sum_le_sum split
    _ = (∑ k ∈ range L, ∑ h ∈ H n t,
          (if Reg σ P Q d (h.drop k) then (1:ℝ) else 0) * M σ P Q h)
          + (H n t).card * exp (-(L * d / 2)) := by
        rw [sum_add_distrib, sum_comm, sum_const, nsmul_eq_mul]
    _ ≤ (L:ℝ) * (2^n * exp (n * (K + ((n:ℝ)-1) * d) - G * ((t:ℝ) - L)))
          + exp (G * L) * exp (-((G - ε) * t)) := by
        refine add_le_add ((sum_le_sum reg).trans (le_of_eq ?_)) hsing
        rw [sum_const, card_range, nsmul_eq_mul]
    _ = _ := by rw [hreg]

/-! ## The investor's error -/

/-- Probability, under signal law `μ`, of history `h` followed by action `b` of investor `i`. -/
noncomputable def joint (σ : Strat X n) (μ : X → ℝ) (i : Fin n) (h : Hist n) (b : Bool) : ℝ :=
  cellNext σ μ i h b * ∏ j ∈ univ.erase i, cell σ μ j h

/-- Error probability of investor `i` at date `s+1` under prior `w` on state +. -/
noncomputable def err (σ : Strat X n) (P Q : X → ℝ) (w : ℝ) (i : Fin n) (s : ℕ) : ℝ :=
  w * ∑ h ∈ H n s, joint σ P i h false + (1-w) * ∑ h ∈ H n s, joint σ Q i h true

lemma joint_le_pr (hσ : IsStrat σ) (hμ : Law μ) (i : Fin n) (h : Hist n) (b : Bool) :
    joint σ μ i h b ≤ pr σ μ h := by
  have h0 : ∀ z, 0 ≤ μ z := fun z => (hμ.pos z).le
  unfold joint pr
  rw [← mul_prod_erase univ (fun j => cell σ μ j h) (mem_univ i)]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun j _ => cell_nonneg hσ h0 j h)
  have hs := cellNext_sum (μ := μ) hσ i h
  rw [hμ.sum_one, one_mul] at hs
  rw [← hs]
  exact single_le_sum (fun b _ => cellNext_nonneg hσ h0 i h b) (mem_univ b)

lemma R_prod (hP : Law P) (hQ : Law Q) (z : X) {m : ℕ} (f : Fin m → X) :
    P z * ∏ k, P (f k) = exp (R P Q (z :: List.ofFn f)) * (Q z * ∏ k, Q (f k)) := by
  have h1 := prod_tilt hP hQ 1 (Fin.cons z f : Fin (m+1) → X)
  have e : ∀ z, tilt P Q 1 z = Q z := fun z => by simp [tilt]
  simp only [e, one_mul] at h1
  simpa [Fin.prod_univ_succ, List.ofFn_succ] using h1

/-- On positive histories the wrong action costs at most `e^K` in likelihood ratio. -/
lemma joint_change (hσ : IsStrat σ) (hP : Law P) (hQ : Law Q) {K : ℝ} (hb : Band σ P Q K)
    (i : Fin n) (h : Hist n) (hp : ∀ j, 0 < cell σ P j h) :
    joint σ P i h false ≤ exp K * joint σ Q i h false ∧
    joint σ Q i h true ≤ exp K * joint σ P i h true := by
  have hq : ∀ j, 0 < cell σ Q j h := fun j => (cell_pos_iff hσ hP.pos hQ.pos j h).1 (hp j)
  set S := ∑ j ∈ univ.erase i, B σ P Q j h with hS
  have others : ∏ j ∈ univ.erase i, cell σ P j h
      = exp S * ∏ j ∈ univ.erase i, cell σ Q j h := by
    rw [hS, exp_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [B, exp_sub, exp_log (hp j), exp_log (hq j), div_mul_cancel₀ _ (hq j).ne']
  have others' : ∏ j ∈ univ.erase i, cell σ Q j h
      = exp (-S) * ∏ j ∈ univ.erase i, cell σ P j h := by
    rw [others, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  have nn : ∀ μ : X → ℝ, (∀ z, 0 < μ z) → ∀ b (z : X) (f : Fin h.length → X),
      0 ≤ (μ z * ∏ k, μ (f k)) * (wt σ i h (List.ofFn f) * σ i h (z :: List.ofFn f) b) :=
    fun μ hμ b z f => mul_nonneg (mul_nonneg (hμ _).le (prod_nonneg fun _ _ => (hμ _).le))
      (mul_nonneg (wt_nonneg hσ i _ _) (hσ.nonneg _ _ _ _))
  have minus : cellNext σ P i h false ≤ exp (K - S) * cellNext σ Q i h false := by
    unfold cellNext
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun f _ => ?_
    rcases eq_or_lt_of_le (mul_nonneg (wt_nonneg hσ i h (List.ofFn f))
      (hσ.nonneg i h (z :: List.ofFn f) false)) with h0 | h0
    · rw [← h0]; simp
    have hw := pos_of_mul_pos_left h0 (hσ.nonneg _ _ _ _)
    have hs := pos_of_mul_pos_right h0 (wt_nonneg hσ _ _ _)
    have := (hb i h z f hp hw).1 hs
    rw [R_prod hP hQ, mul_assoc (exp _)]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (by linarith)) (nn Q hQ.pos false z f)
  have plus : cellNext σ Q i h true ≤ exp (K + S) * cellNext σ P i h true := by
    unfold cellNext
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun f _ => ?_
    rcases eq_or_lt_of_le (mul_nonneg (wt_nonneg hσ i h (List.ofFn f))
      (hσ.nonneg i h (z :: List.ofFn f) true)) with h0 | h0
    · have e : ∀ A : ℝ, A * (wt σ i h (List.ofFn f) * σ i h (z :: List.ofFn f) true) = 0 :=
        fun A => by rw [← h0, mul_zero]
      simp only [e, mul_zero, le_refl]
    have hw := pos_of_mul_pos_left h0 (hσ.nonneg _ _ _ _)
    have hs := pos_of_mul_pos_right h0 (wt_nonneg hσ _ _ _)
    have h1 := (hb i h z f hp hw).2 hs
    have e : Q z * ∏ k, Q (f k)
        = exp (-R P Q (z :: List.ofFn f)) * (P z * ∏ k, P (f k)) := by
      rw [R_prod hP hQ, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
    rw [e, mul_assoc (exp _)]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (by linarith)) (nn P hP.pos true z f)
  constructor
  · unfold joint
    rw [others]
    refine (mul_le_mul_of_nonneg_right minus
      (mul_nonneg (exp_pos _).le (prod_nonneg fun j _ => (hq j).le))).trans (le_of_eq ?_)
    rw [mul_mul_mul_comm, ← exp_add, sub_add_cancel]
  · unfold joint
    rw [others']
    refine (mul_le_mul_of_nonneg_right plus
      (mul_nonneg (exp_pos _).le (prod_nonneg fun j _ => (hp j).le))).trans (le_of_eq ?_)
    rw [mul_mul_mul_comm, ← exp_add, add_neg_cancel_right]

lemma joint_le_M (hσ : IsStrat σ) (hP : Law P) (hQ : Law Q) {K : ℝ} (hK : 0 ≤ K)
    (hb : Band σ P Q K) (i : Fin n) (h : Hist n) :
    joint σ P i h false ≤ exp K * M σ P Q h ∧ joint σ Q i h true ≤ exp K * M σ P Q h := by
  have e1 : 1 ≤ exp K := one_le_exp hK
  have P1 := joint_le_pr hσ hP i h false
  have Q1 := joint_le_pr hσ hQ i h true
  have P0 := pr_nonneg hσ (fun z => (hP.pos z).le) h
  have Q0 := pr_nonneg hσ (fun z => (hQ.pos z).le) h
  by_cases hp : ∀ j, 0 < cell σ P j h
  · have hc := joint_change hσ hP hQ hb i h hp
    have P2 := hc.1.trans (mul_le_mul_of_nonneg_left (joint_le_pr hσ hQ i h false) (exp_pos K).le)
    have Q2 := hc.2.trans (mul_le_mul_of_nonneg_left (joint_le_pr hσ hP i h true) (exp_pos K).le)
    unfold M
    rw [mul_min_of_nonneg _ _ (exp_pos K).le]
    exact ⟨le_min (P1.trans (le_mul_of_one_le_left P0 e1)) P2,
      le_min Q2 (Q1.trans (le_mul_of_one_le_left Q0 e1))⟩
  · push Not at hp
    obtain ⟨j, hj⟩ := hp
    have zp : cell σ P j h = 0 := le_antisymm hj (cell_nonneg hσ (fun z => (hP.pos z).le) j h)
    have zq : cell σ Q j h = 0 := by
      refine le_antisymm (not_lt.1 fun hq => ?_) (cell_nonneg hσ (fun z => (hQ.pos z).le) j h)
      exact hj.not_gt ((cell_pos_iff hσ hP.pos hQ.pos j h).2 hq)
    have a0 : pr σ P h = 0 := prod_eq_zero (mem_univ j) zp
    have b0 : pr σ Q h = 0 := prod_eq_zero (mem_univ j) zq
    have m0 : M σ P Q h = 0 := by simp [M, a0, b0]
    rw [m0, mul_zero]
    exact ⟨a0 ▸ P1, b0 ▸ Q1⟩

/-- **Attainment, asymmetric signals.** Every investor's error decays at rate at least `G`. -/
theorem error_bound (hσ : IsStrat σ) (hP : Law P) (hQ : Law Q) {K G w : ℝ} (hb : Band σ P Q K)
    (hK : 0 ≤ K) (hn : 2 ≤ n) (hG : Below P Q n G) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C, ∀ (i : Fin n) (s : ℕ), err σ P Q w i s ≤ C * exp (-((G - ε) * s)) := by
  obtain ⟨C, _, hC⟩ := overlap_bound hσ hP hQ hb hK hn hG ε hε
  refine ⟨exp K * C, fun i s => ?_⟩
  have h1 : ∑ h ∈ H n s, joint σ P i h false ≤ exp K * ∑ h ∈ H n s, M σ P Q h := by
    rw [mul_sum]; exact sum_le_sum fun h _ => (joint_le_M hσ hP hQ hK hb i h).1
  have h2 : ∑ h ∈ H n s, joint σ Q i h true ≤ exp K * ∑ h ∈ H n s, M σ P Q h := by
    rw [mul_sum]; exact sum_le_sum fun h _ => (joint_le_M hσ hP hQ hK hb i h).2
  have h3 : err σ P Q w i s ≤ exp K * ∑ h ∈ H n s, M σ P Q h := by
    have a := mul_le_mul_of_nonneg_left h1 hw
    have b := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hw')
    unfold err
    linarith
  refine h3.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC s) (exp_pos K).le

/-! ## Signal paths as lists -/

/-- All signal paths of length `m`, latest signal first. -/
noncomputable def L (X : Type*) [Fintype X] : ℕ → Finset (List X)
  | 0 => {[]}
  | m + 1 => open Classical in ((univ : Finset X) ×ˢ L X m).image fun x => x.1 :: x.2

/-- Weight of a signal path. -/
def wp (μ : X → ℝ) (ξ : List X) : ℝ := (ξ.map μ).prod

@[simp] lemma wp_nil (μ : X → ℝ) : wp μ [] = 1 := rfl
@[simp] lemma wp_cons (μ : X → ℝ) (z : X) (ξ : List X) : wp μ (z :: ξ) = μ z * wp μ ξ := by
  simp [wp]
lemma wp_append (μ : X → ℝ) (ξ η : List X) : wp μ (ξ ++ η) = wp μ ξ * wp μ η := by
  simp [wp]
lemma wp_nonneg {μ : X → ℝ} (h : ∀ z, 0 ≤ μ z) (ξ : List X) : 0 ≤ wp μ ξ :=
  List.prod_nonneg fun x hx => by
    obtain ⟨z, _, rfl⟩ := List.mem_map.1 hx; exact h z
lemma wp_pos {μ : X → ℝ} (h : ∀ z, 0 < μ z) (ξ : List X) : 0 < wp μ ξ :=
  List.prod_pos fun x hx => by
    obtain ⟨z, _, rfl⟩ := List.mem_map.1 hx; exact h z

lemma sum_L_succ (m : ℕ) (F : List X → ℝ) :
    ∑ ξ ∈ L X (m+1), F ξ = ∑ z : X, ∑ ξ ∈ L X m, F (z :: ξ) := by
  classical
  rw [L, sum_image, sum_product]
  intro x _ y _ h
  simp only [List.cons.injEq] at h
  exact Prod.ext h.1 h.2

lemma length_L : ∀ {m : ℕ} {ξ : List X}, ξ ∈ L X m → ξ.length = m := by
  classical
  intro m
  induction m with
  | zero => intro ξ h; simp [L] at h; simp [h]
  | succ m ih =>
    intro ξ h
    simp only [L, mem_image, mem_product] at h
    obtain ⟨⟨z, g⟩, ⟨_, hg⟩, rfl⟩ := h
    simp [ih hg]

lemma mem_L : ∀ (ξ : List X), ξ ∈ L X ξ.length := by
  classical
  intro ξ
  induction ξ with
  | nil => simp [L]
  | cons z ξ ih =>
    simp only [List.length_cons, L, mem_image, mem_product]
    exact ⟨(z, ξ), ⟨mem_univ _, ih⟩, rfl⟩

lemma sum_L_add (a b : ℕ) (F : List X → ℝ) :
    ∑ ξ ∈ L X (a+b), F ξ = ∑ η ∈ L X a, ∑ ξ ∈ L X b, F (η ++ ξ) := by
  induction a generalizing F with
  | zero => simp [L]
  | succ a ih =>
    rw [Nat.add_right_comm, sum_L_succ, sum_L_succ]
    refine sum_congr rfl fun z _ => ?_
    rw [ih]
    rfl

lemma sum_ofFn (m : ℕ) (F : List X → ℝ) :
    ∑ f : Fin m → X, F (List.ofFn f) = ∑ ξ ∈ L X m, F ξ := by
  induction m generalizing F with
  | zero => simp [L]
  | succ m ih =>
    rw [sum_L_succ]
    simp only [← ih]
    rw [← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (m+1) => X) _ _ fun x => ?_).symm
    simp [Fin.consEquiv, List.ofFn_succ]

lemma wp_ofFn (μ : X → ℝ) {m : ℕ} (f : Fin m → X) : wp μ (List.ofFn f) = ∏ k, μ (f k) := by
  simp [wp, List.map_ofFn, List.prod_ofFn]

lemma cell_eq (μ : X → ℝ) (i : Fin n) (h : Hist n) :
    cell σ μ i h = ∑ ξ ∈ L X h.length, wp μ ξ * wt σ i h ξ := by
  unfold cell
  rw [← sum_ofFn]
  exact sum_congr rfl fun f _ => by rw [wp_ofFn]

lemma sum_wp (μ : X → ℝ) (hμ : ∑ z, μ z = 1) (m : ℕ) : ∑ ξ ∈ L X m, wp μ ξ = 1 := by
  induction m with
  | zero => simp [L]
  | succ m ih =>
    rw [sum_L_succ]
    simp only [wp_cons, ← mul_sum, ih, mul_one, hμ]

lemma sum_H_add (a b : ℕ) (F : Hist n → ℝ) :
    ∑ h ∈ H n (a+b), F h = ∑ g ∈ H n b, ∑ A ∈ H n a, F (A ++ g) := by
  induction a generalizing F with
  | zero => simp [H]
  | succ a ih =>
    rw [Nat.add_right_comm, sum_H_succ, ih]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_H_succ]
    rfl

lemma mem_H : ∀ (h : Hist n), h ∈ H n h.length := by
  intro h
  induction h with
  | nil => simp [H]
  | cons a h ih =>
    simp only [List.length_cons, H, mem_image, mem_product]
    exact ⟨(a, h), ⟨mem_univ _, ih⟩, rfl⟩

/-! ## Networks -/

variable {obs : Fin n → Fin n → Prop}

/-- Two action profiles look the same to investor `i`. -/
def See (obs : Fin n → Fin n → Prop) (i : Fin n) (a a' : Fin n → Bool) : Prop :=
  ∀ j, j = i ∨ obs j i → a j = a' j

/-- Two transcripts look the same to investor `i`. -/
def Agree (obs : Fin n → Fin n → Prop) (i : Fin n) (h h' : Hist n) : Prop :=
  List.Forall₂ (See obs i) h h'

/-- Strategies depend on the public transcript only through what the investor observes. -/
def Adapted (obs : Fin n → Fin n → Prop) (σ : Strat X n) : Prop :=
  ∀ i h h' ξ b, Agree obs i h h' → σ i h ξ b = σ i h' ξ b

lemma Agree.refl (i : Fin n) (h : Hist n) : Agree obs i h h :=
  List.forall₂_same.2 fun _ _ _ _ => rfl

lemma Agree.symm {i : Fin n} {h h' : Hist n} (H : Agree obs i h h') : Agree obs i h' h :=
  List.Forall₂.flip (List.Forall₂.imp (fun _ _ s j hj => (s j hj).symm) H)

lemma Agree.trans {i : Fin n} {h h' h'' : Hist n} (H1 : Agree obs i h h') (H2 : Agree obs i h' h'') :
    Agree obs i h h'' := by
  unfold Agree at *
  induction H1 generalizing h'' with
  | nil => exact H2
  | cons s _ ih =>
    cases H2 with
    | cons s' t => exact .cons (fun j hj => (s j hj).trans (s' j hj)) (ih t)

lemma wt_agree (ha : Adapted obs σ) {i : Fin n} {h h' : Hist n} (H : Agree obs i h h') :
    ∀ ξ, wt σ i h ξ = wt σ i h' ξ := by
  unfold Agree at H
  induction H with
  | nil => intro ξ; rfl
  | @cons a a' h h' s t ih =>
    intro ξ
    cases ξ with
    | nil => simp [wt]
    | cons z ξ =>
      simp only [wt]
      rw [ih, ha i h h' _ _ t, s i (Or.inl rfl)]

open Classical in
/-- Transcripts that investor `i` cannot distinguish from `h`. -/
noncomputable def fib (obs : Fin n → Fin n → Prop) (i : Fin n) (h : Hist n) : Finset (Hist n) :=
  (H n h.length).filter fun g => Agree obs i g h

lemma mem_fib {i : Fin n} {h g : Hist n} : g ∈ fib obs i h ↔ Agree obs i g h := by
  classical
  unfold fib
  rw [mem_filter]
  refine ⟨fun x => x.2, fun x => ⟨?_, x⟩⟩
  have e : g.length = h.length := List.Forall₂.length_eq x
  exact e ▸ mem_H g

lemma self_mem_fib (i : Fin n) (h : Hist n) : h ∈ fib obs i h := mem_fib.2 (Agree.refl i h)

/-- Probability of what `i` observes of the others, `i`'s own actions being frozen at `h`. -/
noncomputable def others (σ : Strat X n) (obs : Fin n → Fin n → Prop) (μ : X → ℝ) (i : Fin n)
    (h : Hist n) : ℝ :=
  ∑ g ∈ fib obs i h, ∏ j ∈ univ.erase i, cell σ μ j g

lemma prod_cell_nonneg (hσ : IsStrat σ) (hμ : ∀ z, 0 ≤ μ z) (i : Fin n) (h : Hist n) :
    0 ≤ ∏ j ∈ univ.erase i, cell σ μ j h := prod_nonneg fun j _ => cell_nonneg hσ hμ j h

lemma le_others (hσ : IsStrat σ) (hμ : ∀ z, 0 ≤ μ z) (i : Fin n) (h : Hist n) :
    ∏ j ∈ univ.erase i, cell σ μ j h ≤ others σ obs μ i h :=
  single_le_sum (f := fun g => ∏ j ∈ univ.erase i, cell σ μ j g)
    (fun g _ => prod_cell_nonneg hσ hμ i g) (self_mem_fib i h)

lemma others_pos_iff (hσ : IsStrat σ) (hP : Law P) (hQ : Law Q) (i : Fin n) (h : Hist n) :
    0 < others σ obs P i h ↔ 0 < others σ obs Q i h := by
  have key : ∀ μ : X → ℝ, (∀ z, 0 < μ z) →
      (0 < others σ obs μ i h ↔ ∃ g ∈ fib obs i h, ∀ j ∈ univ.erase i, 0 < cell σ μ j g) := by
    intro μ hμ
    have h0 := fun z => (hμ z).le
    unfold others
    rw [sum_pos_iff_of_nonneg fun g _ => prod_cell_nonneg hσ h0 i g]
    refine exists_congr fun g => and_congr_right fun _ => ?_
    constructor
    · intro hp j hj
      exact lt_of_le_of_ne (cell_nonneg hσ h0 j g)
        (Ne.symm (prod_ne_zero_iff.1 hp.ne' j hj))
    · exact prod_pos
  rw [key P hP.pos, key Q hQ.pos]
  refine exists_congr fun g => and_congr_right fun _ => forall₂_congr fun j _ => ?_
  exact cell_pos_iff hσ hP.pos hQ.pos j g

/-- The observed history of `i` factors into an own part and the others' part. -/
lemma sum_fib (ha : Adapted obs σ) (μ : X → ℝ) (i : Fin n) (h : Hist n) :
    ∑ g ∈ fib obs i h, pr σ μ g = cell σ μ i h * others σ obs μ i h := by
  unfold others
  rw [mul_sum]
  refine sum_congr rfl fun g hg => ?_
  have e : cell σ μ i g = cell σ μ i h := by
    have hA := mem_fib.1 hg
    rw [cell_eq, cell_eq, show g.length = h.length from List.Forall₂.length_eq hA]
    exact sum_congr rfl fun ξ _ => by rw [wt_agree ha hA]
  rw [pr, ← mul_prod_erase univ (fun j => cell σ μ j g) (mem_univ i), e]

/-- Summing over the others' next actions, `i`'s next action being fixed. -/
lemma sum_fix (hσ : IsStrat σ) (hμ : ∑ z, μ z = 1) (i : Fin n) (x : Bool) (h : Hist n) :
    ∑ a : Fin n → Bool, (if a i = x then ∏ j ∈ univ.erase i, cell σ μ j (a :: h) else 0)
      = ∏ j ∈ univ.erase i, cell σ μ j h := by
  classical
  let t : Fin n → Finset Bool := fun j => if j = i then {x} else univ
  let f : Fin n → Bool → ℝ := fun j b => if j = i then 1 else cellNext σ μ j h b
  have hf : ∀ a : Fin n → Bool, ∏ j, f j (a j) = ∏ j ∈ univ.erase i, cell σ μ j (a :: h) := by
    intro a
    rw [← mul_prod_erase univ (fun j => f j (a j)) (mem_univ i)]
    simp only [f, if_true, one_mul]
    exact prod_congr rfl fun j hj => by rw [if_neg (ne_of_mem_erase hj), cell_cons]
  have ht : Fintype.piFinset t = univ.filter fun a => a i = x := by
    ext a
    simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and, t]
    constructor
    · intro H; simpa using H i
    · intro H j
      split_ifs with hj
      · simp [hj, H]
      · exact mem_univ _
  rw [← sum_filter, ← ht]
  simp only [← hf]
  rw [← prod_univ_sum t f, ← mul_prod_erase univ (fun j => ∑ b ∈ t j, f j b) (mem_univ i)]
  have h1 : ∑ b ∈ t i, f i b = 1 := by simp [t, f]
  rw [h1, one_mul]
  refine prod_congr rfl fun j hj => ?_
  simp only [t, f, if_neg (ne_of_mem_erase hj)]
  rw [cellNext_sum hσ, hμ, one_mul]

lemma joint_eq (hσ : IsStrat σ) (hμ : ∑ z, μ z = 1) (i : Fin n) (h : Hist n) (x : Bool) :
    joint σ μ i h x = ∑ a : Fin n → Bool, if a i = x then pr σ μ (a :: h) else 0 := by
  unfold joint
  rw [← sum_fix hσ hμ i x h, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  split_ifs with e
  · rw [pr, ← mul_prod_erase univ (fun j => cell σ μ j (a :: h)) (mem_univ i), cell_cons, e]
  · rw [mul_zero]

/-- The others' observed part is a probability. -/
lemma others_le_one (hσ : IsStrat σ) (hμ : Law μ) (i : Fin n) (h : Hist n) :
    others σ obs μ i h ≤ 1 := by
  classical
  have h0 := fun z => (hμ.pos z).le
  have key : ∀ h : Hist n, ∑ g ∈ (H n h.length).filter (fun g => g.map (· i) = h.map (· i)),
      ∏ j ∈ univ.erase i, cell σ μ j g = 1 := by
    intro h
    induction h with
    | nil => simp [H, filter_singleton, cell, wt]
    | cons a h ih =>
      refine Eq.trans ?_ ih
      rw [sum_filter, sum_filter, List.length_cons, sum_H_succ]
      refine sum_congr rfl fun g _ => ?_
      simp only [List.map_cons, List.cons.injEq, ite_and]
      split_ifs with e
      · exact sum_fix hσ hμ.sum_one i (a i) g
      · simp
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_
    (fun g _ _ => prod_cell_nonneg hσ h0 i g)) (key h).le
  intro g hg
  have hA := mem_fib.1 hg
  rw [mem_filter]
  refine ⟨(show g.length = h.length from List.Forall₂.length_eq hA) ▸ mem_H g, ?_⟩
  unfold Agree at hA
  induction hA with
  | nil => rfl
  | cons s _ ih =>
    rw [List.map_cons, List.map_cons, s i (Or.inl rfl)]
    exact congrArg _ (ih (mem_fib.2 ‹_›))

/-- The support band on an arbitrary network, at information sets of positive probability. -/
def NetBand (σ : Strat X n) (obs : Fin n → Fin n → Prop) (P Q : X → ℝ) (K : ℝ) : Prop :=
  ∀ i h (z : X) (ξ : List X), ξ.length = h.length → 0 < wt σ i h ξ → 0 < others σ obs P i h →
    (0 < σ i h (z :: ξ) false →
      R P Q (z :: ξ) + (log (others σ obs P i h) - log (others σ obs Q i h)) ≤ K) ∧
    (0 < σ i h (z :: ξ) true →
      -K ≤ R P Q (z :: ξ) + (log (others σ obs P i h) - log (others σ obs Q i h)))

/-! ## Nash equilibrium implies the support band -/

/-- Probability that investor `i`'s action at date `t+1` is correct. -/
noncomputable def succ (σ : Strat X n) (P Q : X → ℝ) (w : ℝ) (i : Fin n) (t : ℕ) : ℝ :=
  w * ∑ h ∈ H n t, joint σ P i h true + (1-w) * ∑ h ∈ H n t, joint σ Q i h false

/-- Normalised discounted payoff. -/
noncomputable def util (σ : Strat X n) (P Q : X → ℝ) (w δ : ℝ) (i : Fin n) : ℝ :=
  ∑' t, δ ^ t * (1 - δ) * succ σ P Q w i t

/-- Nash equilibrium in behavioural strategies on the network `obs`. -/
def IsNash (σ : Strat X n) (obs : Fin n → Fin n → Prop) (P Q : X → ℝ) (w δ : ℝ) : Prop :=
  ∀ i (τ : Strat X n), IsStrat τ → Adapted obs τ → (∀ j, j ≠ i → τ j = σ j) →
    util τ P Q w δ i ≤ util σ P Q w δ i

lemma pr_sum (hσ : IsStrat σ) (hμ : ∑ z, μ z = 1) (s : ℕ) : ∑ h ∈ H n s, pr σ μ h = 1 := by
  have := sum_cells (σ := σ) (μ := μ) hσ s
  rw [hμ, one_pow, one_pow] at this
  exact this

lemma sum_joint (hσ : IsStrat σ) (hμ : ∑ z, μ z = 1) (i : Fin n) (x : Bool) (s : ℕ) :
    ∑ h ∈ H n s, joint σ μ i h x
      = ∑ h ∈ H n (s+1), if (h.headI) i = x then pr σ μ h else 0 := by
  rw [sum_H_succ]
  exact sum_congr rfl fun h _ => joint_eq hσ hμ i h x

lemma joint_nonneg (hσ : IsStrat σ) (hμ : ∀ z, 0 ≤ μ z) (i : Fin n) (h : Hist n) (x : Bool) :
    0 ≤ joint σ μ i h x :=
  mul_nonneg (cellNext_nonneg hσ hμ i h x) (prod_cell_nonneg hσ hμ i h)

lemma sum_joint_le_one (hσ : IsStrat σ) (hμ : Law μ) (i : Fin n) (x : Bool) (s : ℕ) :
    ∑ h ∈ H n s, joint σ μ i h x ≤ 1 := by
  rw [sum_joint hσ hμ.sum_one, ← pr_sum hσ hμ.sum_one (s+1)]
  refine sum_le_sum fun h _ => ?_
  split_ifs
  · exact le_rfl
  · exact pr_nonneg hσ (fun z => (hμ.pos z).le) h

lemma summable_util (hσ : IsStrat σ) (hP : Law P) (hQ : Law Q) {w δ : ℝ} (hw : 0 ≤ w)
    (hw' : w ≤ 1) (hδ : 0 ≤ δ) (hδ' : δ < 1) (i : Fin n) :
    Summable fun t => δ ^ t * (1 - δ) * succ σ P Q w i t := by
  have c0 : ∀ t, 0 ≤ δ ^ t * (1 - δ) :=
    fun t => mul_nonneg (pow_nonneg hδ _) (sub_nonneg.2 hδ'.le)
  have s0 : ∀ t, 0 ≤ succ σ P Q w i t := fun t =>
    add_nonneg (mul_nonneg hw (sum_nonneg fun h _ => joint_nonneg hσ (fun z => (hP.pos z).le) _ _ _))
      (mul_nonneg (sub_nonneg.2 hw')
        (sum_nonneg fun h _ => joint_nonneg hσ (fun z => (hQ.pos z).le) _ _ _))
  have s1 : ∀ t, succ σ P Q w i t ≤ 1 := by
    intro t
    have a := mul_le_mul_of_nonneg_left (sum_joint_le_one hσ hP i true t) hw
    have b := mul_le_mul_of_nonneg_left (sum_joint_le_one hσ hQ i false t) (sub_nonneg.2 hw')
    unfold succ; linarith
  refine Summable.of_nonneg_of_le (fun t => mul_nonneg (c0 t) (s0 t))
    (fun t => mul_le_of_le_one_right (c0 t) (s1 t)) ?_
  exact (summable_geometric_of_lt_one hδ hδ').mul_right _

/-- A decision node: investor, observed history, signals (latest first). -/
structure Node (X : Type*) (n : ℕ) where
  i : Fin n
  h0 : Hist n
  z : X
  ξ0 : List X
  len : ξ0.length = h0.length

/-- The information set is at or after the node. -/
def Node.Cone (N : Node X n) (obs : Fin n → Fin n → Prop) (h : Hist n) (ξ : List X) : Prop :=
  N.h0.length ≤ h.length ∧ Agree obs N.i (h.drop (h.length - N.h0.length)) N.h0 ∧
    ξ.drop (ξ.length - (N.h0.length + 1)) = N.z :: N.ξ0

open Classical in
/-- Play `x` at the node (`ever = false`) or at the node and ever after (`ever = true`). -/
noncomputable def Node.dev (N : Node X n) (σ : Strat X n) (obs : Fin n → Fin n → Prop)
    (ever : Bool) (x : Bool) : Strat X n :=
  fun j h ξ b => if j = N.i ∧ N.Cone obs h ξ ∧ (ever = true ∨ h.length = N.h0.length) then
    (if b = x then 1 else 0) else σ j h ξ b

lemma dev_strat (N : Node X n) (hσ : IsStrat σ) (ever x : Bool) :
    IsStrat (N.dev σ obs ever x) := by
  constructor
  · intro j h ξ b
    unfold Node.dev
    split_ifs <;> first | exact zero_le_one | exact le_rfl | exact hσ.nonneg _ _ _ _
  · intro j h ξ
    unfold Node.dev
    split_ifs with c h1 h2 h2
    · exact absurd (h1.trans h2.symm) (by decide)
    · simp
    · simp
    · cases x <;> simp_all
    · exact hσ.sum_one _ _ _

lemma cone_agree (N : Node X n) {h h' : Hist n} (A : Agree obs N.i h h') (ξ : List X) :
    N.Cone obs h ξ ↔ N.Cone obs h' ξ := by
  have e : h.length = h'.length := List.Forall₂.length_eq A
  have d : Agree obs N.i (h.drop (h'.length - N.h0.length)) (h'.drop (h'.length - N.h0.length)) :=
    List.forall₂_drop _ A
  unfold Node.Cone
  rw [e]
  exact and_congr_right fun _ => and_congr_left fun _ =>
    ⟨fun a => d.symm.trans a, fun a => d.trans a⟩

lemma dev_adapted (N : Node X n) (ha : Adapted obs σ) (ever x : Bool) :
    Adapted obs (N.dev σ obs ever x) := by
  intro j h h' ξ b A
  have e : h.length = h'.length := List.Forall₂.length_eq A
  have c : (j = N.i ∧ N.Cone obs h ξ ∧ (ever = true ∨ h.length = N.h0.length)) ↔
      (j = N.i ∧ N.Cone obs h' ξ ∧ (ever = true ∨ h'.length = N.h0.length)) := by
    refine and_congr_right fun hj => ?_
    subst hj
    rw [cone_agree N A, e]
  unfold Node.dev
  by_cases d : j = N.i ∧ N.Cone obs h ξ ∧ (ever = true ∨ h.length = N.h0.length)
  · rw [if_pos d, if_pos (c.1 d)]
  · rw [if_neg d, if_neg (mt c.2 d)]
    exact ha j h h' ξ b A

lemma dev_other (N : Node X n) (ever x : Bool) (j : Fin n) (hj : j ≠ N.i) :
    N.dev σ obs ever x j = σ j := by
  funext h ξ b
  exact if_neg fun c => hj c.1

lemma dev_prefix (N : Node X n) (ever x : Bool) (j : Fin n) (h : Hist n) (ξ : List X) (b : Bool)
    (hl : h.length < N.h0.length) : N.dev σ obs ever x j h ξ b = σ j h ξ b :=
  if_neg fun c => absurd c.2.1.1 (not_le.2 hl)

/-- Off the cone of the node nothing changes. -/
lemma dev_wt_off (N : Node X n) (ever x : Bool) : ∀ (h : Hist n) (ξ : List X),
    ξ.length = h.length →
    (h.length ≤ N.h0.length ∨ ¬ (Agree obs N.i (h.drop (h.length - N.h0.length)) N.h0 ∧
        ξ.drop (ξ.length - (N.h0.length + 1)) = N.z :: N.ξ0)) →
    wt (N.dev σ obs ever x) N.i h ξ = wt σ N.i h ξ := by
  intro h
  induction h with
  | nil => intro ξ _ _; simp [wt]
  | cons a h ih =>
    intro ξ hl hc
    cases ξ with
    | nil => simp at hl
    | cons z ξ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [wt]
      by_cases hs : h.length < N.h0.length
      · rw [ih ξ hl (Or.inl hs.le), dev_prefix N _ _ _ _ _ _ hs]
      have hc' : ¬ (Agree obs N.i ((a :: h).drop ((a :: h).length - N.h0.length)) N.h0 ∧
          (z :: ξ).drop ((z :: ξ).length - (N.h0.length + 1)) = N.z :: N.ξ0) := by
        refine hc.resolve_left ?_
        simp only [List.length_cons]; omega
      have d1 : (a :: h).drop ((a :: h).length - N.h0.length)
          = h.drop (h.length - N.h0.length) := by
        rw [List.length_cons, show h.length + 1 - N.h0.length = (h.length - N.h0.length) + 1 by omega,
          List.drop_succ_cons]
      rw [d1] at hc'
      have hcone : ¬ N.Cone obs h (z :: ξ) := fun c => hc' ⟨c.2.1, c.2.2⟩
      have hσ' : N.dev σ obs ever x N.i h (z :: ξ) (a N.i) = σ N.i h (z :: ξ) (a N.i) :=
        if_neg fun c => hcone c.2.1
      rw [hσ']
      congr 1
      refine ih ξ hl ?_
      by_cases he : h.length = N.h0.length
      · exact Or.inl he.le
      refine Or.inr fun c => hc' ⟨c.1, ?_⟩
      have d2 : (z :: ξ).drop ((z :: ξ).length - (N.h0.length + 1))
          = ξ.drop (ξ.length - (N.h0.length + 1)) := by
        rw [List.length_cons, show ξ.length + 1 - (N.h0.length + 1)
          = (ξ.length - (N.h0.length + 1)) + 1 by omega, List.drop_succ_cons]
      rw [d2]; exact c.2

/-- The strategy is the mixture of the two one-time deviations. -/
lemma dev_mix (N : Node X n) (hσ : IsStrat σ) (ha : Adapted obs σ) : ∀ (h : Hist n) (ξ : List X),
    ξ.length = h.length →
    wt σ N.i h ξ = σ N.i N.h0 (N.z :: N.ξ0) true * wt (N.dev σ obs false true) N.i h ξ
      + σ N.i N.h0 (N.z :: N.ξ0) false * wt (N.dev σ obs false false) N.i h ξ := by
  have s1 := hσ.sum_one N.i N.h0 (N.z :: N.ξ0)
  intro h
  induction h with
  | nil => intro ξ _; simp only [wt, mul_one]; exact s1.symm
  | cons a h ih =>
    intro ξ hl
    cases ξ with
    | nil => simp at hl
    | cons z ξ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [wt]
      by_cases c : N.Cone obs h (z :: ξ) ∧ h.length = N.h0.length
      · have hA : Agree obs N.i h N.h0 := by
          have := c.1.2.1
          rwa [c.2, Nat.sub_self, List.drop_zero] at this
        have hξ : z :: ξ = N.z :: N.ξ0 := by
          have := c.1.2.2
          rwa [show (z :: ξ).length - (N.h0.length + 1) = 0 by
            simp only [List.length_cons]; omega, List.drop_zero] at this
        have e : ∀ y b, N.dev σ obs false y N.i h (z :: ξ) b = if b = y then 1 else 0 :=
          fun y b => if_pos ⟨rfl, c.1, Or.inr c.2⟩
        rw [e, e, ha N.i h N.h0 _ _ hA, hξ,
          dev_wt_off N false true h ξ hl (Or.inl c.2.le),
          dev_wt_off N false false h ξ hl (Or.inl c.2.le)]
        cases a N.i <;> simp [mul_comm]
      · have e : ∀ y b, N.dev σ obs false y N.i h (z :: ξ) b = σ N.i h (z :: ξ) b :=
          fun y b => if_neg fun d => c ⟨d.2.1, d.2.2.resolve_left Bool.false_ne_true⟩
        rw [e, e, ih ξ hl]
        ring

/-- One side of the payoff: action `x` at date `|h|` under signal law `μ`. -/
lemma sum_joint_eq (hσ : IsStrat σ) (hμ : ∑ z, μ z = 1) (i : Fin n) (x : Bool) (t : ℕ) :
    ∑ h ∈ H n t, joint σ μ i h x = ∑ h ∈ H n (t+1), ∑ ξ ∈ L X (t+1),
      if (h.headI) i = x then wp μ ξ * wt σ i h ξ * ∏ j ∈ univ.erase i, cell σ μ j h else 0 := by
  rw [sum_joint hσ hμ]
  refine sum_congr rfl fun h hh => ?_
  rw [sum_ite_irrel, sum_const_zero, ← sum_mul, ← length_of_mem hh, ← cell_eq, pr,
    ← mul_prod_erase univ (fun j => cell σ μ j h) (mem_univ i)]

lemma succ_mix (N : Node X n) (hσ : IsStrat σ) (ha : Adapted obs σ) (hP : ∑ z, P z = 1)
    (hQ : ∑ z, Q z = 1) (w : ℝ) (t : ℕ) :
    succ σ P Q w N.i t
      = σ N.i N.h0 (N.z :: N.ξ0) true * succ (N.dev σ obs false true) P Q w N.i t
        + σ N.i N.h0 (N.z :: N.ξ0) false * succ (N.dev σ obs false false) P Q w N.i t := by
  have key : ∀ (μ : X → ℝ), (∑ z, μ z = 1) → ∀ x,
      ∑ h ∈ H n t, joint σ μ N.i h x
        = σ N.i N.h0 (N.z :: N.ξ0) true
            * ∑ h ∈ H n t, joint (N.dev σ obs false true) μ N.i h x
          + σ N.i N.h0 (N.z :: N.ξ0) false
            * ∑ h ∈ H n t, joint (N.dev σ obs false false) μ N.i h x := by
    intro μ hμ x
    have others_same : ∀ y (h : Hist n),
        ∏ j ∈ univ.erase N.i, cell (N.dev σ obs false y) μ j h
          = ∏ j ∈ univ.erase N.i, cell σ μ j h := by
      intro y h
      refine prod_congr rfl fun j hj => ?_
      rw [cell_eq, cell_eq]
      refine sum_congr rfl fun ξ _ => congrArg _ ?_
      have : ∀ h ξ, wt (N.dev σ obs false y) j h ξ = wt σ j h ξ := by
        intro h
        induction h with
        | nil => intro ξ; simp [wt]
        | cons a h ih =>
          intro ξ
          cases ξ with
          | nil => simp [wt]
          | cons z ξ => simp only [wt, ih, dev_other N _ _ _ (ne_of_mem_erase hj)]
      exact this _ _
    rw [sum_joint_eq hσ hμ, sum_joint_eq (dev_strat N hσ _ _) hμ,
      sum_joint_eq (dev_strat N hσ _ _) hμ]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun h hh => sum_congr rfl fun ξ hξ => ?_
    split_ifs
    · rw [others_same, others_same, dev_mix N hσ ha h ξ
        (by rw [length_L hξ, length_of_mem hh])]
      ring
    · ring
  unfold succ
  rw [key P hP, key Q hQ]
  ring

/-- Probability mass, after `k` further dates, of the cone of the node under strategy `τ`,
restricted to latest action `x` of the investor (`σ` fixes the others' cells). -/
noncomputable def Node.mass (N : Node X n) (σ τ : Strat X n) (obs : Fin n → Fin n → Prop)
    (μ : X → ℝ) (k : ℕ) (x : Bool) : ℝ :=
  ∑ g ∈ fib obs N.i N.h0, ∑ A ∈ H n (k+1), ∑ η ∈ L X k,
    if (A.headI) N.i = x then
      wp μ (η ++ N.z :: N.ξ0) * wt τ N.i (A ++ g) (η ++ N.z :: N.ξ0)
        * ∏ j ∈ univ.erase N.i, cell σ μ j (A ++ g)
    else 0

/-- Mass of the node itself. -/
noncomputable def Node.m (N : Node X n) (σ : Strat X n) (obs : Fin n → Fin n → Prop)
    (μ : X → ℝ) : ℝ :=
  wp μ (N.z :: N.ξ0) * wt σ N.i N.h0 N.ξ0 * others σ obs μ N.i N.h0

lemma mass_nonneg (N : Node X n) {τ : Strat X n} (hσ : IsStrat σ) (hτ : IsStrat τ)
    (hμ : ∀ z, 0 ≤ μ z) (k : ℕ) (x : Bool) : 0 ≤ N.mass σ τ obs μ k x := by
  refine sum_nonneg fun g _ => sum_nonneg fun A _ => sum_nonneg fun η _ => ?_
  split_ifs
  · exact mul_nonneg (mul_nonneg (wp_nonneg hμ _) (wt_nonneg hτ _ _ _)) (prod_cell_nonneg hσ hμ _ _)
  · exact le_rfl

/-- Cone mass at the node date: the action probability times the mass of the node. -/
lemma mass_zero (N : Node X n) (hσ : IsStrat σ) (ha : Adapted obs σ) (hμ : ∑ z, μ z = 1)
    (ever y x : Bool) :
    N.mass σ (N.dev σ obs ever y) obs μ 0 x
      = N.dev σ obs ever y N.i N.h0 (N.z :: N.ξ0) x * N.m σ obs μ := by
  have hτ := dev_adapted N ha ever y
  unfold Node.mass Node.m others
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun g hg => ?_
  have A := mem_fib.1 hg
  have gl : g.length = N.h0.length := List.Forall₂.length_eq A
  have e0 : L X 0 = {[]} := rfl
  have eH : H n 0 = {[]} := rfl
  rw [sum_H_succ, eH, sum_singleton]
  simp only [e0, sum_singleton, List.nil_append, List.cons_append, List.headI_cons, wt]
  have w1 : wt (N.dev σ obs ever y) N.i g N.ξ0 = wt σ N.i N.h0 N.ξ0 := by
    rw [dev_wt_off N ever y g N.ξ0 (N.len.trans gl.symm) (Or.inl gl.le), wt_agree ha A]
  have w2 : ∀ b, N.dev σ obs ever y N.i g (N.z :: N.ξ0) b
      = N.dev σ obs ever y N.i N.h0 (N.z :: N.ξ0) b := fun b => hτ _ _ _ _ _ A
  simp only [w1, w2]
  rw [show N.dev σ obs ever y N.i N.h0 (N.z :: N.ξ0) x
        * (wp μ (N.z :: N.ξ0) * wt σ N.i N.h0 N.ξ0 * ∏ j ∈ univ.erase N.i, cell σ μ j g)
      = (wp μ (N.z :: N.ξ0) * wt σ N.i N.h0 N.ξ0 * N.dev σ obs ever y N.i N.h0 (N.z :: N.ξ0) x)
        * ∏ j ∈ univ.erase N.i, cell σ μ j g by ring,
    ← sum_fix hσ hμ N.i x g, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  split_ifs with e
  · rw [e]; ring
  · rw [mul_zero]

/-- The total mass of the cone does not depend on the date or on the strategy. -/
lemma mass_total (N : Node X n) (hσ : IsStrat σ) (ha : Adapted obs σ) (hμ : ∑ z, μ z = 1)
    (ever y : Bool) (k : ℕ) :
    N.mass σ (N.dev σ obs ever y) obs μ k true + N.mass σ (N.dev σ obs ever y) obs μ k false
      = N.m σ obs μ := by
  have hτ := dev_strat (obs := obs) N hσ ever y
  induction k with
  | zero =>
    rw [mass_zero N hσ ha hμ, mass_zero N hσ ha hμ, ← add_mul, hτ.sum_one, one_mul]
  | succ k ih =>
    rw [← ih]
    unfold Node.mass
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun g _ => ?_
    have split : ∀ (c : Prop) [Decidable c] (b : Bool) (v : ℝ),
        ((if b = true then v else 0) + if b = false then v else 0) = v := by
      intro c _ b v; cases b <;> simp
    simp only [split True]
    rw [sum_H_succ]
    refine sum_congr rfl fun A _ => ?_
    simp only [sum_L_succ]
    rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
    refine sum_congr rfl fun η hη => ?_
    rw [sum_comm]
    set τ := N.dev σ obs ever y with hτd
    set ζ := η ++ N.z :: N.ξ0 with hζ
    have e : ∀ (z : X) (a : Fin n → Bool),
        wp μ (z :: η ++ N.z :: N.ξ0) * wt τ N.i (a :: A ++ g) (z :: η ++ N.z :: N.ξ0)
            * ∏ j ∈ univ.erase N.i, cell σ μ j (a :: A ++ g)
          = μ z * wp μ ζ * wt τ N.i (A ++ g) ζ * (τ N.i (A ++ g) (z :: ζ) (a N.i)
            * ∏ j ∈ univ.erase N.i, cell σ μ j (a :: (A ++ g))) := by
      intro z a
      simp only [List.cons_append, ← hζ, wp_cons, wt]
      ring
    simp only [e]
    have inner : ∀ z : X, ∑ a : Fin n → Bool, (τ N.i (A ++ g) (z :: ζ) (a N.i)
          * ∏ j ∈ univ.erase N.i, cell σ μ j (a :: (A ++ g)))
        = ∏ j ∈ univ.erase N.i, cell σ μ j (A ++ g) := by
      intro z
      have q : ∀ a : Fin n → Bool, τ N.i (A ++ g) (z :: ζ) (a N.i)
            * ∏ j ∈ univ.erase N.i, cell σ μ j (a :: (A ++ g))
          = ∑ b, τ N.i (A ++ g) (z :: ζ) b
            * (if a N.i = b then ∏ j ∈ univ.erase N.i, cell σ μ j (a :: (A ++ g)) else 0) := by
        intro a; rw [Fintype.sum_bool]; cases a N.i <;> simp
      simp only [q]
      rw [sum_comm]
      simp only [← mul_sum, sum_fix hσ hμ]
      rw [← sum_mul, Fintype.sum_bool, hτ.sum_one, one_mul]
    simp only [← mul_sum, inner]
    rw [← sum_mul, ← sum_mul, ← sum_mul, hμ, one_mul]

lemma dev_prod (N : Node X n) (ever y : Bool) (μ : X → ℝ) (h : Hist n) :
    ∏ j ∈ univ.erase N.i, cell (N.dev σ obs ever y) μ j h = ∏ j ∈ univ.erase N.i, cell σ μ j h := by
  refine prod_congr rfl fun j hj => ?_
  rw [cell_eq, cell_eq]
  refine sum_congr rfl fun ξ _ => congrArg _ ?_
  have : ∀ h ξ, wt (N.dev σ obs ever y) j h ξ = wt σ j h ξ := by
    intro h
    induction h with
    | nil => intro ξ; simp [wt]
    | cons a h ih =>
      intro ξ
      cases ξ with
      | nil => simp [wt]
      | cons z ξ => simp only [wt, ih, dev_other N _ _ _ (ne_of_mem_erase hj)]
  exact this _ _

/-- Two deviations differ only on the cone of the node. -/
lemma dev_diff (N : Node X n) (hσ : IsStrat σ) {μ : X → ℝ} (hμ : ∑ z, μ z = 1)
    (e1 y1 e2 y2 x : Bool) (k : ℕ) :
    ∑ h ∈ H n (N.h0.length + k), joint (N.dev σ obs e1 y1) μ N.i h x
      - ∑ h ∈ H n (N.h0.length + k), joint (N.dev σ obs e2 y2) μ N.i h x
    = N.mass σ (N.dev σ obs e1 y1) obs μ k x - N.mass σ (N.dev σ obs e2 y2) obs μ k x := by
  set t0 := N.h0.length with ht0
  set ξ1 := N.z :: N.ξ0 with hξ1
  have l1 : ξ1.length = t0 + 1 := by simp [hξ1, N.len, ht0]
  rw [sum_joint_eq (dev_strat N hσ _ _) hμ, sum_joint_eq (dev_strat N hσ _ _) hμ]
  simp only [dev_prod]
  unfold Node.mass
  rw [show t0 + k + 1 = (k+1) + t0 by omega, sum_H_add, sum_H_add]
  simp only [← sum_sub_distrib, ← hξ1]
  have sub : fib obs N.i N.h0 ⊆ H n t0 := by
    intro g hg
    have A := mem_fib.1 hg
    rw [ht0, ← show g.length = N.h0.length from List.Forall₂.length_eq A]
    exact mem_H g
  have zero : ∀ g ∈ H n t0, ∀ A ∈ H n (k+1), ∀ η ∈ L X k, ∀ ξ' ∈ L X (t0+1),
      ¬ (g ∈ fib obs N.i N.h0 ∧ ξ' = ξ1) →
      wt (N.dev σ obs e1 y1) N.i (A ++ g) (η ++ ξ')
        = wt (N.dev σ obs e2 y2) N.i (A ++ g) (η ++ ξ') := by
    intro g hg A hA η hη ξ' hξ' c
    have lg := length_of_mem hg
    have lA := length_of_mem hA
    have lη := length_L hη
    have lξ := length_L hξ'
    have len : (η ++ ξ').length = (A ++ g).length := by
      simp only [List.length_append]; omega
    have off : ¬ (Agree obs N.i ((A ++ g).drop ((A ++ g).length - t0)) N.h0 ∧
        (η ++ ξ').drop ((η ++ ξ').length - (t0 + 1)) = ξ1) := by
      rw [show (A ++ g).length - t0 = A.length by simp only [List.length_append]; omega,
        show (η ++ ξ').length - (t0+1) = η.length by simp only [List.length_append]; omega,
        List.drop_left, List.drop_left]
      exact fun d => c ⟨mem_fib.2 d.1, d.2⟩
    rw [dev_wt_off N _ _ _ _ len (Or.inr off), dev_wt_off N _ _ _ _ len (Or.inr off)]
  symm
  refine Eq.trans ?_ (sum_subset sub fun g hg hng => ?_)
  · refine sum_congr rfl fun g hg => sum_congr rfl fun A hA => ?_
    rw [show k + 1 + t0 = k + (t0+1) by omega, sum_L_add]
    refine sum_congr rfl fun η hη => ?_
    have hmem : ξ1 ∈ L X (t0+1) := by rw [← l1]; exact mem_L ξ1
    rw [sum_eq_single_of_mem ξ1 hmem]
    · have : (A ++ g).headI = A.headI := by
        cases A with
        | nil => have := length_of_mem hA; simp at this
        | cons a A => rfl
      rw [this]
    · intro ξ' hξ' ne
      rw [zero g (sub hg) A hA η hη ξ' hξ' fun c => ne c.2, sub_self]
  · refine sum_eq_zero fun A hA => ?_
    rw [show k + 1 + t0 = k + (t0+1) by omega, sum_L_add]
    refine sum_eq_zero fun η hη => sum_eq_zero fun ξ' hξ' => ?_
    rw [zero g hg A hA η hη ξ' hξ' fun c => hng c.1, sub_self]

/-- Before the node date nothing changes. -/
lemma dev_before (N : Node X n) (hσ : IsStrat σ) {μ : X → ℝ} (hμ : ∑ z, μ z = 1)
    (ever y x : Bool) (t : ℕ) (ht : t < N.h0.length) :
    ∑ h ∈ H n t, joint (N.dev σ obs ever y) μ N.i h x = ∑ h ∈ H n t, joint σ μ N.i h x := by
  rw [sum_joint_eq (dev_strat N hσ _ _) hμ, sum_joint_eq hσ hμ]
  simp only [dev_prod]
  refine sum_congr rfl fun h hh => sum_congr rfl fun ξ hξ => ?_
  have l : h.length ≤ N.h0.length := by rw [length_of_mem hh]; omega
  rw [dev_wt_off N _ _ _ _ (by rw [length_L hξ, length_of_mem hh]) (Or.inl l)]

/-- Playing `y` for ever never produces the other action. -/
lemma mass_ever_zero (N : Node X n) (y : Bool) (μ : X → ℝ) (k : ℕ) :
    N.mass σ (N.dev σ obs true y) obs μ k (!y) = 0 := by
  unfold Node.mass
  refine sum_eq_zero fun g hg => sum_eq_zero fun A hA => sum_eq_zero fun η hη => ?_
  split_ifs with e
  · cases A with
    | nil => have := length_of_mem hA; simp at this
    | cons a A =>
      have lA : A.length = k := by simpa using length_of_mem hA
      have lη := length_L hη
      have G := mem_fib.1 hg
      have lg : g.length = N.h0.length := List.Forall₂.length_eq G
      obtain ⟨z', ζ, hz⟩ : ∃ z' ζ, η ++ N.z :: N.ξ0 = z' :: ζ := by
        cases η with
        | nil => exact ⟨_, _, rfl⟩
        | cons a η => exact ⟨_, _, rfl⟩
      have lz : ζ.length = k + N.h0.length := by
        have := congrArg List.length hz
        simp only [List.length_append, List.length_cons, N.len] at this
        omega
      have cone : N.Cone obs (A ++ g) (z' :: ζ) := by
        refine ⟨by simp only [List.length_append]; omega, ?_, ?_⟩
        · rw [show (A ++ g).length - N.h0.length = A.length by
            simp only [List.length_append]; omega, List.drop_left]
          exact G
        · rw [← hz, show (η ++ N.z :: N.ξ0).length - (N.h0.length + 1) = η.length by
            simp only [List.length_append, List.length_cons, N.len]; omega, List.drop_left]
      have : N.dev σ obs true y N.i (A ++ g) (z' :: ζ) (a N.i) = 0 := by
        unfold Node.dev
        rw [if_pos ⟨rfl, cone, Or.inl rfl⟩, if_neg]
        have e' : a N.i = !y := e
        rw [e']; cases y <;> decide
      rw [hz, List.cons_append]
      simp only [wt, this, mul_zero, zero_mul]
  · rfl

/-- The key inequality: in equilibrium a supported action is not too unlikely to be right. -/
lemma nash_key (hσ : IsStrat σ) (ha : Adapted obs σ) (hP : Law P) (hQ : Law Q) {w δ : ℝ}
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hδ : 0 < δ) (hδ' : δ < 1) (hN : IsNash σ obs P Q w δ)
    (N : Node X n) (b : Bool) (hb : 0 < σ N.i N.h0 (N.z :: N.ξ0) b) :
    (1 - δ) * (if (!b) = true then w * N.m σ obs P else (1-w) * N.m σ obs Q)
      ≤ (if b = true then w * N.m σ obs P else (1-w) * N.m σ obs Q) := by
  set V : Bool → ℝ := fun a => if a = true then w * N.m σ obs P else (1-w) * N.m σ obs Q with hV
  set U : Bool → Bool → ℝ := fun e y => util (N.dev σ obs e y) P Q w δ N.i with hU
  have sm : ∀ τ : Strat X n, IsStrat τ → Summable fun t => δ ^ t * (1-δ) * succ τ P Q w N.i t :=
    fun τ hτ => summable_util hτ hP hQ hw hw' hδ.le hδ' N.i
  have le : ∀ e y, U e y ≤ util σ P Q w δ N.i := fun e y =>
    hN N.i _ (dev_strat N hσ e y) (dev_adapted N ha e y) fun j hj => dev_other N e y j hj
  have mix : util σ P Q w δ N.i = σ N.i N.h0 (N.z :: N.ξ0) true * U false true
      + σ N.i N.h0 (N.z :: N.ξ0) false * U false false := by
    simp only [hU, util]
    rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add
      ((sm _ (dev_strat N hσ _ _)).mul_left _) ((sm _ (dev_strat N hσ _ _)).mul_left _)]
    refine tsum_congr fun t => ?_
    rw [succ_mix N hσ ha hP.sum_one hQ.sum_one]
    ring
  have opt : util σ P Q w δ N.i ≤ U false b := by
    have s1 := hσ.sum_one N.i N.h0 (N.z :: N.ξ0)
    have key : ∀ x y X Y W : ℝ, x + y = 1 → 0 ≤ y → 0 < x → W = x * X + y * Y → Y ≤ W → W ≤ X := by
      intro x y X Y W h1 h2 h3 h4 h5
      have h6 := mul_le_mul_of_nonneg_left h5 h2
      have h7 : x * W ≤ x * X := by
        have : x * W = W - y * W := by rw [show x = 1 - y by linarith]; ring
        linarith
      exact le_of_mul_le_mul_left h7 h3
    cases b
    · exact key _ _ _ _ _ (by rw [add_comm]; exact s1) (hσ.nonneg _ _ _ _) hb
        (by rw [mix, add_comm]) (le _ _)
    · exact key _ _ _ _ _ s1 (hσ.nonneg _ _ _ _) hb mix (le _ _)
  have main : U true (!b) ≤ U false b := (le _ _).trans opt
  have m0 : ∀ μ : X → ℝ, (∀ z, 0 ≤ μ z) → 0 ≤ N.m σ obs μ := fun μ h =>
    mul_nonneg (mul_nonneg (wp_nonneg h _) (wt_nonneg hσ _ _ _))
      (sum_nonneg fun g _ => prod_cell_nonneg hσ h _ _)
  have P0 := m0 P fun z => (hP.pos z).le
  have Q0 := m0 Q fun z => (hQ.pos z).le
  set t0 := N.h0.length with ht0
  set d : ℕ → ℝ := fun t => succ (N.dev σ obs true (!b)) P Q w N.i t
    - succ (N.dev σ obs false b) P Q w N.i t with hd
  have d_before : ∀ t < t0, d t = 0 := by
    intro t ht
    simp only [hd, succ]
    rw [dev_before N hσ hP.sum_one _ _ _ t ht, dev_before N hσ hQ.sum_one _ _ _ t ht,
      dev_before N hσ hP.sum_one _ _ _ t ht, dev_before N hσ hQ.sum_one _ _ _ t ht, sub_self]
  have d_mass : ∀ k, d (t0 + k)
      = (w * N.mass σ (N.dev σ obs true (!b)) obs P k true
          + (1-w) * N.mass σ (N.dev σ obs true (!b)) obs Q k false)
        - (w * N.mass σ (N.dev σ obs false b) obs P k true
          + (1-w) * N.mass σ (N.dev σ obs false b) obs Q k false) := by
    intro k
    have a := dev_diff (obs := obs) N hσ hP.sum_one true (!b) false b true k
    have c := dev_diff (obs := obs) N hσ hQ.sum_one true (!b) false b false k
    simp only [hd, succ, ht0]
    linear_combination w * a + (1-w) * c
  have ever : ∀ k, w * N.mass σ (N.dev σ obs true (!b)) obs P k true
      + (1-w) * N.mass σ (N.dev σ obs true (!b)) obs Q k false = V (!b) := by
    intro k
    have tP := mass_total N hσ ha hP.sum_one true (!b) k
    have tQ := mass_total N hσ ha hQ.sum_one true (!b) k
    have zP := mass_ever_zero (σ := σ) (obs := obs) N (!b) P k
    have zQ := mass_ever_zero (σ := σ) (obs := obs) N (!b) Q k
    cases b <;> simp only [Bool.not_false, Bool.not_true] at tP tQ zP zQ ⊢ <;>
      simp only [hV, Bool.false_eq_true, if_true, if_false]
    · rw [zP, add_zero] at tP; rw [zQ, tP]; ring
    · rw [zQ, zero_add] at tQ; rw [zP, tQ]; ring
  have d_zero : d t0 = V (!b) - V b := by
    have := d_mass 0
    rw [add_zero] at this
    rw [this, ever]
    congr 1
    rw [mass_zero N hσ ha hP.sum_one, mass_zero N hσ ha hQ.sum_one]
    have e : ∀ x, N.dev σ obs false b N.i N.h0 (N.z :: N.ξ0) x = if x = b then 1 else 0 := by
      intro x
      unfold Node.dev
      rw [if_pos]
      refine ⟨rfl, ⟨le_rfl, ?_, ?_⟩, Or.inr rfl⟩
      · rw [Nat.sub_self, List.drop_zero]; exact Agree.refl _ _
      · rw [show (N.z :: N.ξ0).length - (N.h0.length + 1) = 0 by
          simp only [List.length_cons, N.len]; omega, List.drop_zero]
    rw [e, e]
    cases b <;> simp [hV]
  have d_later : ∀ t, t0 < t → - V b ≤ d t := by
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt ht
    rw [add_assoc, d_mass, ever]
    have tP := mass_total N hσ ha hP.sum_one false b (k+1)
    have tQ := mass_total N hσ ha hQ.sum_one false b (k+1)
    have nP := mass_nonneg (obs := obs) N hσ (dev_strat (obs := obs) N hσ false b) (fun z => (hP.pos z).le) (k+1) false
    have nQ := mass_nonneg (obs := obs) N hσ (dev_strat (obs := obs) N hσ false b) (fun z => (hQ.pos z).le) (k+1) true
    have a := mul_le_mul_of_nonneg_left (show N.mass σ (N.dev σ obs false b) obs P (k+1) true
      ≤ N.m σ obs P by linarith) hw
    have c := mul_le_mul_of_nonneg_left (show N.mass σ (N.dev σ obs false b) obs Q (k+1) false
      ≤ N.m σ obs Q by linarith) (sub_nonneg.2 hw')
    have s : V (!b) + V b = w * N.m σ obs P + (1-w) * N.m σ obs Q := by
      cases b <;> simp [hV, add_comm]
    linarith
  set e : ℕ → ℝ := fun t => (if t = t0 then δ^t0 * (1-δ) * V (!b) else 0)
    + (if t0 ≤ t then δ^t * (1-δ) * (- V b) else 0) with he
  have He : HasSum e (δ^t0 * (1-δ) * V (!b) + δ^t0 * (-V b)) := by
    refine (hasSum_ite_eq t0 _).add ?_
    have g : HasSum (fun k => δ^(k+t0) * (1-δ) * (-V b)) (δ^t0 * (-V b)) := by
      have := (hasSum_geometric_of_lt_one hδ.le hδ').mul_left (δ^t0 * (1-δ) * (-V b))
      have h1 : (1:ℝ) - δ ≠ 0 := by linarith
      convert this using 1
      · funext k; rw [pow_add]; ring
      · field_simp
    have := (hasSum_nat_add_iff (f := fun t => if t0 ≤ t then δ^t * (1-δ) * (-V b) else 0)
      (g := δ^t0 * (-V b)) t0).1 (by simpa using g)
    rwa [sum_eq_zero (fun i hi => if_neg (not_le.2 (mem_range.1 hi))), add_zero] at this
  have Hd : HasSum (fun t => δ^t * (1-δ) * d t) (U true (!b) - U false b) := by
    have := (sm _ (dev_strat (obs := obs) N hσ true (!b))).hasSum.sub
      (sm _ (dev_strat (obs := obs) N hσ false b)).hasSum
    simp only [← mul_sub] at this
    exact this
  have cmp : ∀ t, e t ≤ δ^t * (1-δ) * d t := by
    intro t
    rcases lt_trichotomy t t0 with h | h | h
    · simp [he, h.ne, not_le.2 h, d_before t h]
    · subst h
      simp only [he, if_true, le_refl, d_zero]
      exact le_of_eq (by ring)
    · simp only [he, h.ne', h.le, if_true, if_false, zero_add]
      exact mul_le_mul_of_nonneg_left (d_later t h)
        (mul_nonneg (pow_nonneg hδ.le _) (by linarith))
  have fin := hasSum_le cmp He Hd
  have : δ^t0 * ((1-δ) * V (!b) - V b) ≤ 0 := by
    have : δ^t0 * ((1-δ) * V (!b) - V b) = δ^t0 * (1-δ) * V (!b) + δ^t0 * (-V b) := by ring
    linarith
  have := nonpos_of_mul_nonpos_right this (pow_pos hδ _)
  show (1-δ) * V (!b) ≤ V b
  linarith

/-- The constant of the support band. -/
noncomputable def bandK (w δ : ℝ) : ℝ := -log (1 - δ) + |log w - log (1 - w)|

lemma bandK_nonneg {w δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) : 0 ≤ bandK w δ :=
  add_nonneg (neg_nonneg.2 (log_nonpos (by linarith) (by linarith))) (abs_nonneg _)

/-- **The support band follows from Nash equilibrium** (the paper's Lemma 1). -/
theorem nash_netBand (hσ : IsStrat σ) (ha : Adapted obs σ) (hP : Law P) (hQ : Law Q) {w δ : ℝ}
    (hw : 0 < w) (hw' : w < 1) (hδ : 0 < δ) (hδ' : δ < 1) (hN : IsNash σ obs P Q w δ) :
    NetBand σ obs P Q (bandK w δ) := by
  intro i h z ξ hl hwt ho
  set N : Node X n := ⟨i, h, z, ξ, hl⟩ with hNd
  have hoQ := (others_pos_iff hσ hP hQ i h).1 ho
  have v1 : 0 < 1 - w := by linarith
  have d1 : 0 < 1 - δ := by linarith
  have lm : ∀ μ : X → ℝ, (∀ z, 0 < μ z) → 0 < others σ obs μ i h →
      0 < N.m σ obs μ ∧ log (N.m σ obs μ)
        = log (wp μ (z :: ξ)) + log (wt σ i h ξ) + log (others σ obs μ i h) := by
    intro μ hμ hμo
    have a := wp_pos hμ (z :: ξ)
    refine ⟨mul_pos (mul_pos a hwt) hμo, ?_⟩
    simp only [hNd, Node.m]
    rw [log_mul (mul_pos a hwt).ne' hμo.ne', log_mul a.ne' hwt.ne']
  have hR : log (wp P (z :: ξ)) - log (wp Q (z :: ξ)) = R P Q (z :: ξ) := by
    have : ∀ ζ : List X, log (wp P ζ) - log (wp Q ζ) = R P Q ζ := by
      intro ζ
      induction ζ with
      | nil => simp [R]
      | cons y ζ ih =>
        rw [wp_cons, wp_cons, log_mul (hP.pos y).ne' (wp_pos hP.pos ζ).ne',
          log_mul (hQ.pos y).ne' (wp_pos hQ.pos ζ).ne']
        have e : R P Q (y :: ζ) = log (P y / Q y) + R P Q ζ := by simp [R]
        rw [e, log_div (hP.pos y).ne' (hQ.pos y).ne', ← ih]
        ring
    exact this _
  obtain ⟨p0, pl⟩ := lm P hP.pos ho
  obtain ⟨q0, ql⟩ := lm Q hQ.pos hoQ
  have key := fun b => nash_key hσ ha hP hQ hw.le hw'.le hδ hδ' hN N b
  have abs1 := le_abs_self (log w - log (1-w))
  have abs2 := neg_abs_le (log w - log (1-w))
  unfold bandK
  constructor
  · intro hb
    have k := key false hb
    simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false] at k
    have := log_le_log (mul_pos d1 (mul_pos hw p0)) k
    rw [log_mul d1.ne' (mul_pos hw p0).ne', log_mul hw.ne' p0.ne', log_mul v1.ne' q0.ne',
      pl, ql] at this
    linarith
  · intro hb
    have k := key true hb
    simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true] at k
    have := log_le_log (mul_pos d1 (mul_pos v1 q0)) k
    rw [log_mul d1.ne' (mul_pos v1 q0).ne', log_mul v1.ne' q0.ne', log_mul hw.ne' p0.ne',
      pl, ql] at this
    linarith

/-! ## Tilted signal laws -/

/-- The mean log likelihood ratio under the signal law `ν`. -/
noncomputable def mean (P Q ν : X → ℝ) : ℝ := ∑ z, ν z * log (P z / Q z)

/-- The signal law proportional to `Q^(1-u) P^u`. -/
noncomputable def tl (P Q : X → ℝ) (u : ℝ) (z : X) : ℝ := tilt Q P u z / ∑ y, tilt Q P u y

lemma tl_law (hP : Law P) (hQ : Law Q) (u : ℝ) : Law (tl P Q u) :=
  ⟨fun z => div_pos (tilt_pos hQ hP u z) (M_pos hQ hP u), by
    unfold tl; rw [← sum_div, div_self (M_pos hQ hP u).ne']⟩

lemma tl_zero (hQ : Law Q) : tl P Q 0 = Q := by
  funext z; simp [tl, tilt, hQ.sum_one]

lemma tl_one (hP : Law P) : tl P Q 1 = P := by
  funext z; simp [tl, tilt, hP.sum_one]

lemma Q_eq_tl (hP : Law P) (hQ : Law Q) (u : ℝ) (z : X) :
    Q z = tl P Q u z * exp (-(u * log (P z / Q z)) - c Q P u) := by
  have m := M_pos hQ hP u
  have e : tilt Q P u z = Q z * exp (u * log (P z / Q z)) := by
    rw [tilt, rpow_def_of_pos (hQ.pos z), rpow_def_of_pos (hP.pos z),
      log_div (hP.pos z).ne' (hQ.pos z).ne', ← exp_add]
    conv_rhs => rw [← exp_log (hQ.pos z), ← exp_add]
    rw [log_exp]
    congr 1
    ring
  unfold tl c
  rw [sub_neg_eq_add, exp_add, exp_neg, exp_log m, e]
  field_simp

lemma mean_cont (hP : Law P) (hQ : Law Q) : Continuous fun u => mean P Q (tl P Q u) := by
  have t : ∀ z, Continuous fun u => tilt Q P u z := by
    intro z
    unfold tilt
    have a : Continuous fun u : ℝ => Q z ^ (1 - u) :=
      continuous_const.rpow (continuous_const.sub continuous_id) fun _ => Or.inl (hQ.pos z).ne'
    have b : Continuous fun u : ℝ => P z ^ u :=
      continuous_const.rpow continuous_id fun _ => Or.inl (hP.pos z).ne'
    exact a.mul b
  unfold mean tl
  exact continuous_finsetSum _ fun z _ =>
    ((t z).div (continuous_finsetSum _ fun y _ => t y) fun u => (M_pos hQ hP u).ne').mul
      continuous_const

/-- Gibbs: under `Q` the mean log ratio is negative. -/
lemma mean_Q_neg (hP : Law P) (hQ : Law Q) (hne : P ≠ Q) : mean P Q Q < 0 := by
  obtain ⟨z0, hz0⟩ := Function.ne_iff.1 hne
  have term : ∀ z, Q z * log (P z / Q z) ≤ P z - Q z := by
    intro z
    have h := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos (hP.pos z) (hQ.pos z))) (hQ.pos z).le
    rwa [mul_sub, mul_one, mul_div_cancel₀ _ (hQ.pos z).ne'] at h
  have strict : Q z0 * log (P z0 / Q z0) < P z0 - Q z0 := by
    have h := mul_lt_mul_of_pos_left
      (log_lt_sub_one_of_pos (div_pos (hP.pos z0) (hQ.pos z0))
        (fun h => hz0 ((div_eq_one_iff_eq (hQ.pos z0).ne').1 h))) (hQ.pos z0)
    rwa [mul_sub, mul_one, mul_div_cancel₀ _ (hQ.pos z0).ne'] at h
  have := sum_lt_sum (s := univ) (fun z _ => term z) ⟨z0, mem_univ _, strict⟩
  rw [sum_sub_distrib, hP.sum_one, hQ.sum_one, sub_self] at this
  exact this

lemma mean_P_pos (hP : Law P) (hQ : Law Q) (hne : P ≠ Q) : 0 < mean P Q P := by
  have h := mean_Q_neg hQ hP hne.symm
  have e : mean Q P P = -mean P Q P := by
    unfold mean
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [← mul_neg, ← log_inv, inv_div]
  linarith

/-- Jensen: the Chernoff function lies below its tangent at `u = 0`. -/
lemma c_le_mean (hP : Law P) (hQ : Law Q) (u : ℝ) : c Q P u ≤ -(u * mean P Q Q) := by
  have key : exp (u * mean P Q Q) ≤ ∑ z, tilt Q P u z := by
    have e : ∀ z, tilt Q P u z = Q z * exp (u * log (P z / Q z)) := by
      intro z
      rw [tilt, rpow_def_of_pos (hQ.pos z), rpow_def_of_pos (hP.pos z),
        log_div (hP.pos z).ne' (hQ.pos z).ne', ← exp_add]
      conv_rhs => rw [← exp_log (hQ.pos z), ← exp_add]
      rw [log_exp]
      congr 1
      ring
    set m := u * mean P Q Q with hm
    have low : ∀ z, Q z * (exp m * (1 + (u * log (P z / Q z) - m))) ≤ tilt Q P u z := by
      intro z
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (hQ.pos z).le
      have := mul_le_mul_of_nonneg_left (add_one_le_exp (u * log (P z / Q z) - m)) (exp_pos m).le
      rw [← exp_add, add_sub_cancel] at this
      linarith
    have s := sum_le_sum (s := univ) fun z _ => low z
    have t : ∑ z, Q z * (exp m * (1 + (u * log (P z / Q z) - m))) = exp m := by
      have : ∀ z, Q z * (exp m * (1 + (u * log (P z / Q z) - m)))
          = (exp m * (1 - m)) * Q z + (exp m * u) * (Q z * log (P z / Q z)) := fun z => by ring
      simp only [this]
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hQ.sum_one]
      change exp m * (1 - m) * 1 + exp m * u * mean P Q Q = exp m
      rw [hm]; ring
    linarith
  have := log_le_log (exp_pos _) key
  rw [log_exp] at this
  unfold c
  linarith

lemma c_half_pos (hP : Law P) (hQ : Law Q) (hne : P ≠ Q) : 0 < c Q P (1/2) := by
  obtain ⟨z0, hz0⟩ := Function.ne_iff.1 hne
  have e : ∀ z, tilt Q P (1/2) z = √(Q z) * √(P z) := by
    intro z
    rw [tilt, sqrt_eq_rpow, sqrt_eq_rpow]
    norm_num
  have le : ∀ z, tilt Q P (1/2) z ≤ (Q z + P z) / 2 := by
    intro z
    rw [e]
    nlinarith [sq_nonneg (√(Q z) - √(P z)), sq_sqrt (hQ.pos z).le, sq_sqrt (hP.pos z).le]
  have lt : tilt Q P (1/2) z0 < (Q z0 + P z0) / 2 := by
    rw [e]
    have : √(Q z0) - √(P z0) ≠ 0 := by
      rw [sub_ne_zero]
      intro h
      exact hz0 ((sqrt_inj (hQ.pos z0).le (hP.pos z0).le).1 h).symm
    nlinarith [sq_pos_of_ne_zero this, sq_sqrt (hQ.pos z0).le, sq_sqrt (hP.pos z0).le]
  have := sum_lt_sum (s := univ) (fun z _ => le z) ⟨z0, mem_univ _, lt⟩
  rw [← sum_div, sum_add_distrib, hP.sum_one, hQ.sum_one] at this
  have h1 : ∑ z, tilt Q P (1/2) z < 1 := by linarith
  unfold c
  exact neg_pos.2 (log_neg (M_pos hQ hP _) h1)

/-! ## Elementary tail bounds -/

/-- A variable with negative mean has an exponential moment below one. -/
lemma exp_moment {ν h : X → ℝ} (hν : Law ν) (hh : ∑ z, ν z * h z < 0) :
    ∃ φ : ℝ, 0 < φ ∧ φ < 1 ∧ ∃ l : ℝ, 0 < l ∧ ∑ z, ν z * exp (l * h z) = φ := by
  set f : ℝ → ℝ := fun l => ∑ z, ν z * exp (l * h z) with hf
  have d : HasDerivAt f (∑ z, ν z * h z) 0 := by
    have := HasDerivAt.fun_sum (u := univ) (A := fun z l => ν z * exp (l * h z))
      (A' := fun z => ν z * h z) (x := (0:ℝ)) fun z _ => by
        have := (((hasDerivAt_id (0:ℝ)).mul_const (h z)).exp).const_mul (ν z)
        simpa using this
    exact this
  have f0 : f 0 = 1 := by simp [hf, hν.sum_one]
  have ev : ∀ᶠ l in nhdsWithin (0:ℝ) (Set.Ioi 0), slope f 0 l < 0 :=
    ((hasDerivAt_iff_tendsto_slope.1 d).mono_left
      (nhdsWithin_mono _ fun x hx => ne_of_gt hx)).eventually_lt_const hh
  obtain ⟨l, hl, lp⟩ := (ev.and self_mem_nhdsWithin).exists
  have lp' : 0 < l := lp
  have flt : f l < 1 := by
    rw [slope_def_field, f0, sub_zero, div_neg_iff] at hl
    rcases hl with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact absurd h2 (not_lt.2 lp'.le)
    · linarith
  obtain ⟨z⟩ := (inferInstance : Nonempty X)
  refine ⟨f l, ?_, flt, l, lp', rfl⟩
  exact sum_pos (fun z _ => mul_pos (hν.pos z) (exp_pos _)) ⟨z, mem_univ _⟩

lemma sum_wp_exp (ν h : X → ℝ) (l : ℝ) (m : ℕ) :
    ∑ ξ ∈ L X m, wp ν ξ * exp (l * (ξ.map h).sum) = (∑ z, ν z * exp (l * h z)) ^ m := by
  induction m with
  | zero => simp [L]
  | succ m ih =>
    rw [sum_L_succ, pow_succ', ← ih, sum_mul]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun ξ _ => ?_
    rw [wp_cons, List.map_cons, List.sum_cons, mul_add, exp_add]
    ring

/-- Chernoff bound. -/
lemma tail_le {ν h : X → ℝ} (hν : ∀ z, 0 ≤ ν z) {l : ℝ} (hl : 0 ≤ l) (m : ℕ)
    (s : Finset (List X)) (hs : s ⊆ L X m) (t : ℝ) (ht : ∀ ξ ∈ s, t ≤ (ξ.map h).sum) :
    ∑ ξ ∈ s, wp ν ξ ≤ exp (-(l * t)) * (∑ z, ν z * exp (l * h z)) ^ m := by
  rw [← sum_wp_exp, mul_sum]
  refine le_trans (sum_le_sum fun ξ hξ => ?_) (sum_le_sum_of_subset_of_nonneg hs fun ξ _ _ => ?_)
  · have : 1 ≤ exp (-(l * t)) * exp (l * (ξ.map h).sum) := by
      rw [← exp_add]
      refine one_le_exp ?_
      nlinarith [mul_le_mul_of_nonneg_left (ht ξ hξ) hl]
    have := mul_le_mul_of_nonneg_left this (wp_nonneg hν ξ)
    nlinarith
  · exact mul_nonneg (exp_pos _).le (mul_nonneg (wp_nonneg hν ξ) (exp_pos _).le)

/-- The walk with increments `Y`, started at `b`, has stayed positive (latest increment first). -/
def Surv (b : ℝ) (Y : X → ℝ) : List X → Prop
  | [] => True
  | z :: ξ => Surv b Y ξ ∧ 0 < b + ((z :: ξ).map Y).sum

/-- A walk with positive drift survives with probability bounded below, uniformly in time. -/
lemma survival {ν Y : X → ℝ} (hν : Law ν) (hY : 0 < ∑ z, ν z * Y z) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ m, ∀ s : Finset (List X), s ⊆ L X m → (∀ ξ ∈ s, ¬ Surv b Y ξ) →
      ∑ ξ ∈ s, wp ν ξ ≤ 1/2 := by
  classical
  obtain ⟨φ, p0, p1, l, lp, hφ⟩ := exp_moment (h := fun z => -Y z) hν
    (by simp only [mul_neg, sum_neg_distrib]; linarith)
  have q : 0 < 1 - φ := by linarith
  obtain ⟨b, b0, hb⟩ : ∃ b : ℝ, 0 ≤ b ∧ exp (-(l * b)) ≤ (1 - φ) / 2 := by
    refine ⟨max 0 (-log ((1-φ)/2) / l), le_max_left _ _, ?_⟩
    have h2 : 0 < (1-φ)/2 := by linarith
    conv_rhs => rw [← exp_log h2]
    refine exp_le_exp.2 ?_
    have := (div_le_iff₀ lp).1 (le_max_right 0 (-log ((1-φ)/2) / l))
    nlinarith
  refine ⟨b, b0, fun m s hs hns => ?_⟩
  set F : ℕ → ℝ := fun m => ∑ ξ ∈ (L X m).filter (fun ξ => ¬ Surv b Y ξ), wp ν ξ with hF
  have step : ∀ m, F (m+1) ≤ F m + exp (-(l * b)) * φ^(m+1) := by
    intro m
    have nn := fun ξ => wp_nonneg (fun z => (hν.pos z).le) ξ
    have split : F (m+1) ≤ (∑ ξ ∈ L X (m+1), if ¬ Surv b Y ξ.tail then wp ν ξ else 0)
        + ∑ ξ ∈ (L X (m+1)).filter (fun ξ => b ≤ (ξ.map fun z => -Y z).sum), wp ν ξ := by
      simp only [hF]
      rw [sum_filter, sum_filter, ← sum_add_distrib]
      refine sum_le_sum fun ξ hξ => ?_
      cases ξ with
      | nil => have := length_L hξ; simp at this
      | cons z ξ =>
        have neg : ((z :: ξ).map fun z => -Y z).sum = -((z :: ξ).map Y).sum := by
          induction (z :: ξ) with
          | nil => simp
          | cons a t ih => simp [ih]; ring
        have n0 := nn (z :: ξ)
        rw [neg]
        simp only [List.tail_cons, Surv]
        have c3 : ¬ 0 < b + ((z :: ξ).map Y).sum → b ≤ -((z :: ξ).map Y).sum := fun h => by
          push Not at h; linarith
        by_cases h1 : Surv b Y ξ <;> by_cases h2 : 0 < b + ((z :: ξ).map Y).sum <;>
          by_cases h3 : b ≤ -((z :: ξ).map Y).sum <;>
          simp only [h1, h2, h3, and_true, true_and, and_false, false_and, not_true_eq_false,
            not_false_eq_true, if_true, if_false] <;>
          first | linarith | exact absurd (c3 h2) h3
    have first : (∑ ξ ∈ L X (m+1), if ¬ Surv b Y ξ.tail then wp ν ξ else 0) = F m := by
      simp only [hF]
      rw [sum_filter, sum_L_succ, sum_comm]
      refine sum_congr rfl fun ξ _ => ?_
      simp only [List.tail_cons, wp_cons]
      split_ifs
      · simp
      · rw [← sum_mul, hν.sum_one, one_mul]
    have second := tail_le (ν := ν) (h := fun z => -Y z) (fun z => (hν.pos z).le) lp.le (m+1)
      ((L X (m+1)).filter (fun ξ => b ≤ (ξ.map fun z => -Y z).sum)) (filter_subset _ _) b
      (fun ξ hξ => (mem_filter.1 hξ).2)
    rw [hφ] at second
    rw [first] at split
    linarith
  have bound : ∀ m, F m ≤ exp (-(l * b)) * (φ / (1 - φ)) * (1 - φ^m) := by
    intro m
    induction m with
    | zero => simp [hF, L, Surv, filter_singleton]
    | succ m ih =>
      refine (step m).trans (le_trans (add_le_add ih le_rfl) (le_of_eq ?_))
      field_simp
      ring
  have sub : s ⊆ (L X m).filter (fun ξ => ¬ Surv b Y ξ) :=
    fun ξ hξ => mem_filter.2 ⟨hs hξ, hns ξ hξ⟩
  refine (sum_le_sum_of_subset_of_nonneg sub
    fun ξ _ _ => wp_nonneg (fun z => (hν.pos z).le) ξ).trans ?_
  refine (bound m).trans ?_
  have h1 : 1 - φ^m ≤ 1 := by linarith [pow_nonneg p0.le m]
  have h2 : 0 ≤ exp (-(l * b)) * (φ / (1 - φ)) :=
    mul_nonneg (exp_pos _).le (div_nonneg p0.le q.le)
  refine (mul_le_of_le_one_right h2 h1).trans ?_
  have h3 := mul_le_mul_of_nonneg_right hb (div_nonneg p0.le q.le)
  have h4 : (1 - φ) / 2 * (φ / (1 - φ)) = φ / 2 := by field_simp
  linarith

/-- A sum of i.i.d. log ratios exceeds its mean by `ε` per date only rarely. -/
lemma lln_upper {ν g : X → ℝ} (hν : Law ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ, 0 ≤ φ ∧ φ < 1 ∧ ∀ m, ∀ s : Finset (List X), s ⊆ L X m →
      (∀ ξ ∈ s, ((∑ z, ν z * g z) + ε) * m ≤ (ξ.map g).sum) → ∑ ξ ∈ s, wp ν ξ ≤ φ^m := by
  set μ := ∑ z, ν z * g z with hμ
  obtain ⟨φ, p0, p1, l, lp, hφ⟩ := exp_moment (h := fun z => g z - (μ + ε)) hν (by
    have : ∑ z, ν z * (g z - (μ+ε)) = -ε := by
      simp only [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, hν.sum_one, ← hμ]; ring
    linarith)
  refine ⟨φ, p0.le, p1, fun m s hs ht => ?_⟩
  have := tail_le (h := fun z => g z - (μ + ε)) (fun z => (hν.pos z).le) lp.le m s hs 0
    (fun ξ hξ => by
      have e : ∀ ζ : List X, (ζ.map fun z => g z - (μ+ε)).sum = (ζ.map g).sum - (μ+ε) * ζ.length := by
        intro ζ
        induction ζ with
        | nil => simp
        | cons a t ih => simp [ih]; ring
      rw [e, length_L (hs hξ)]
      linarith [ht ξ hξ])
  rwa [hφ, mul_zero, neg_zero, exp_zero, one_mul] at this

/-! ## Persistence -/

lemma R_eq (ξ : List X) : R P Q ξ = (ξ.map fun z => log (P z / Q z)).sum := rfl

lemma wp_Q_eq (hP : Law P) (hQ : Law Q) (u : ℝ) : ∀ ξ : List X,
    wp Q ξ = wp (tl P Q u) ξ * exp (-(u * R P Q ξ) - c Q P u * ξ.length) := by
  intro ξ
  induction ξ with
  | nil => simp [R]
  | cons z ξ ih =>
    have e : R P Q (z :: ξ) = log (P z / Q z) + R P Q ξ := by simp [R]
    conv_lhs => rw [wp_cons, ih, Q_eq_tl hP hQ u z]
    rw [wp_cons, e, List.length_cons, mul_mul_mul_comm, ← exp_add]
    congr 2
    push_cast; ring

/-- The all-plus profile. -/
abbrev allP (n : ℕ) : Fin n → Bool := fun _ => true

/-- The transcript `g` followed by `T` dates of unanimous plus. -/
def E (g : Hist n) (T : ℕ) : Hist n := List.replicate T (allP n) ++ g

lemma E_succ (g : Hist n) (T : ℕ) : E g (T+1) = allP n :: E g T := rfl

lemma E_length (g : Hist n) (T : ℕ) : (E g T).length = T + g.length := by simp [E]

section Persist

variable (σ) (obs)

/-- Social evidence: what `i` learns about the state from the others' actions along `E g`. -/
noncomputable def soc (P Q : X → ℝ) (i : Fin n) (g : Hist n) (T : ℕ) : ℝ :=
  log (others σ obs P i (E g T)) - log (others σ obs Q i (E g T))

/-- Wrong-state cost of `i`'s own private fibre along `E g`. -/
noncomputable def cost (Q : X → ℝ) (i : Fin n) (g : Hist n) (T : ℕ) : ℝ :=
  -log (cell σ Q i (E g T))

variable {σ obs}

lemma cell_pos_of {μ : X → ℝ} (hσ : IsStrat σ) (hμ : ∀ z, 0 < μ z) {i : Fin n} {h : Hist n}
    {ξ : List X} (hl : ξ.length = h.length) (hw : 0 < wt σ i h ξ) : 0 < cell σ μ i h := by
  rw [cell_eq]
  refine sum_pos' (fun ζ _ => mul_nonneg (wp_nonneg (fun z => (hμ z).le) ζ) (wt_nonneg hσ _ _ _))
    ⟨ξ, hl ▸ mem_L ξ, mul_pos (wp_pos hμ ξ) hw⟩

lemma cell_ge_sum {μ : X → ℝ} (hσ : IsStrat σ) (hμ : ∀ z, 0 ≤ μ z) (i : Fin n) (h : Hist n)
    (s : Finset (List X)) (hs : s ⊆ L X h.length) :
    ∑ ξ ∈ s, wp μ ξ * wt σ i h ξ ≤ cell σ μ i h := by
  rw [cell_eq]
  exact sum_le_sum_of_subset_of_nonneg hs
    fun ξ _ _ => mul_nonneg (wp_nonneg hμ ξ) (wt_nonneg hσ _ _ _)

lemma wt_le_one (hσ : IsStrat σ) (i : Fin n) : ∀ h ξ, wt σ i h ξ ≤ 1 := by
  intro h
  induction h with
  | nil => intro ξ; simp [wt]
  | cons a h ih =>
    intro ξ
    cases ξ with
    | nil => simp [wt]
    | cons z ξ =>
      have s1 := hσ.sum_one i h (z :: ξ)
      have t := hσ.nonneg i h (z :: ξ) true
      have f := hσ.nonneg i h (z :: ξ) false
      refine mul_le_one₀ (ih ξ) (hσ.nonneg _ _ _ _) ?_
      cases a i <;> linarith

/-- Along the band, a path with strong enough evidence keeps playing plus. -/
lemma wt_persist (hσ : IsStrat σ) (hP : Law P) {K : ℝ} (hb : NetBand σ obs P Q K)
    (i : Fin n) (g : Hist n) (hg : ∀ T, 0 < others σ obs P i (E g T)) (S : ℕ) (ξ0 : List X)
    (h0 : ξ0.length = (E g S).length) :
    ∀ η : List X, (∀ z ζ, z :: ζ <:+ η →
        K < R P Q (z :: ζ ++ ξ0) + soc σ obs P Q i g (S + ζ.length)) →
      wt σ i (E g (S + η.length)) (η ++ ξ0) = wt σ i (E g S) ξ0 := by
  intro η
  induction η with
  | nil => intro _; rfl
  | cons z η ih =>
    intro h
    have IH := ih fun y ζ s => h y ζ (s.trans (List.suffix_cons _ _))
    rw [List.length_cons, ← Nat.add_assoc, E_succ, List.cons_append]
    simp only [wt]
    rcases eq_or_lt_of_le (wt_nonneg hσ i (E g S) ξ0) with w0 | wpos
    · rw [IH, ← w0, zero_mul]
    have wpos' : 0 < wt σ i (E g (S + η.length)) (η ++ ξ0) := IH ▸ wpos
    have len : (η ++ ξ0).length = (E g (S + η.length)).length := by
      rw [List.length_append, h0, E_length, E_length]; omega
    have B := hb i _ z (η ++ ξ0) len wpos' (hg _)
    have big := h z η (List.suffix_refl _)
    have f0 : σ i (E g (S + η.length)) (z :: (η ++ ξ0)) false = 0 := by
      refine le_antisymm (not_lt.1 fun pos => ?_) (hσ.nonneg _ _ _ _)
      have := B.1 pos
      unfold soc at big
      rw [List.cons_append] at big
      linarith
    have s1 := hσ.sum_one i (E g (S + η.length)) (z :: (η ++ ξ0))
    rw [f0, add_zero] at s1
    rw [IH, s1, mul_one]

variable (hσ : IsStrat σ) (hP : Law P) (hQ : Law Q) (i : Fin n) (g : Hist n) {ξ : ℝ}
  (hξ : 0 < ξ) (hA : ∀ T, ξ ≤ cell σ P i (E g T))

include hσ hP hQ hξ hA

/-- The cost is at most the autarkic drift. -/
lemma cost_drift (δ : ℝ) (hδ : 0 < δ) :
    ∃ B, ∀ᶠ T : ℕ in Filter.atTop,
      cost σ Q i g T ≤ (mean P Q P + δ) * (T + g.length) + B := by
  classical
  obtain ⟨φ, p0, p1, tail⟩ := lln_upper (g := fun z => log (P z / Q z)) hP hδ
  have ev : ∀ᶠ T : ℕ in Filter.atTop, φ ^ (T + g.length) < ξ / 2 := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one p0 p1).comp
      (Filter.tendsto_add_atTop_nat g.length)
    exact this.eventually_lt_const (half_pos hξ)
  refine ⟨-log (ξ/2), ev.mono fun T hT => ?_⟩
  set t := (E g T).length with ht
  have tl' : t = T + g.length := E_length g T
  set D := mean P Q P + δ with hD
  set bad := (L X t).filter (fun ζ => D * t ≤ R P Q ζ) with hbad
  set good := (L X t).filter (fun ζ => ¬ D * t ≤ R P Q ζ) with hgood
  have split : cell σ P i (E g T)
      = ∑ ζ ∈ bad, wp P ζ * wt σ i (E g T) ζ + ∑ ζ ∈ good, wp P ζ * wt σ i (E g T) ζ := by
    rw [cell_eq, sum_filter_add_sum_filter_not]
  have b1 : ∑ ζ ∈ bad, wp P ζ * wt σ i (E g T) ζ ≤ φ ^ t := by
    refine (sum_le_sum fun ζ _ => mul_le_of_le_one_right (wp_nonneg (fun z => (hP.pos z).le) ζ)
      (wt_le_one hσ _ _ _)).trans (tail t bad (filter_subset _ _) fun ζ hζ => ?_)
    exact (mem_filter.1 hζ).2
  have g1 : ξ / 2 ≤ ∑ ζ ∈ good, wp P ζ * wt σ i (E g T) ζ := by
    have := hA T
    rw [← tl'] at hT
    linarith
  have g2 : (ξ/2) * exp (-(D * t)) ≤ cell σ Q i (E g T) := by
    refine le_trans (mul_le_mul_of_nonneg_right g1 (exp_pos _).le) ?_
    rw [sum_mul]
    refine le_trans (sum_le_sum fun ζ hζ => ?_)
      (cell_ge_sum hσ (fun z => (hQ.pos z).le) i (E g T) good (filter_subset _ _))
    have hζ' := mem_filter.1 hζ
    have lz : ζ.length = t := length_L hζ'.1
    have q : wp P ζ * exp (-(D * t)) ≤ wp Q ζ := by
      have e := wp_Q_eq hP hQ 1 ζ
      have c1 : c Q P 1 = 0 := c_one hP
      rw [tl_one hP, c1, zero_mul, sub_zero, one_mul] at e
      rw [e]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (wp_nonneg (fun z => (hP.pos z).le) ζ)
      have := hζ'.2
      push Not at this
      linarith
    have := mul_le_mul_of_nonneg_right q (wt_nonneg hσ i (E g T) ζ)
    linarith
  have := log_le_log (mul_pos (half_pos hξ) (exp_pos _)) g2
  rw [log_mul (half_pos hξ).ne' (exp_pos _).ne', log_exp] at this
  unfold cost
  have c2 : (t:ℝ) = T + g.length := by rw [tl']; push_cast; rfl
  rw [← c2]
  linarith

/-- **Persistence** (the paper's Lemma 2, both signs of the slope): if the social evidence
for plus grows at least at slope `a`, a persistent plus action is cheap under state minus. -/
lemma persistence {K : ℝ} (hb : NetBand σ obs P Q K) (hne : P ≠ Q)
    (hO : ∀ T, 0 < others σ obs P i (E g T)) (a J : ℝ) (ha1 : -mean P Q P < a)
    (ha2 : a < -mean P Q Q) (hJ : ∀ u, 0 ≤ u → u ≤ 1 → c Q P u - u * a ≤ J)
    (hV : ∀ᶠ T : ℕ in Filter.atTop, a * (T + g.length) ≤ soc σ obs P Q i g T)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ B, ∀ᶠ T : ℕ in Filter.atTop, cost σ Q i g T ≤ (J + δ) * (T + g.length) + B := by
  classical
  have J0 : 0 ≤ J := by
    have := hJ 0 le_rfl zero_le_one
    rwa [c_zero hQ, zero_mul, sub_zero] at this
  obtain ⟨ζ, z0, z1, z2⟩ : ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ δ/2 ∧ -a + ζ < mean P Q P := by
    refine ⟨min (δ/2) ((mean P Q P + a)/2), lt_min (half_pos hδ) (by linarith), min_le_left _ _, ?_⟩
    have := min_le_right (δ/2) ((mean P Q P + a)/2)
    linarith
  obtain ⟨u, ⟨u0, u1⟩, hu⟩ : ∃ u ∈ Set.Icc (0:ℝ) 1, mean P Q (tl P Q u) = -a + ζ := by
    have := intermediate_value_Icc (zero_le_one' ℝ) (mean_cont hP hQ).continuousOn
    rw [tl_zero hQ, tl_one hP] at this
    exact this ⟨by linarith, z2.le⟩
  set ν := tl P Q u with hν
  have lν : Law ν := tl_law hP hQ u
  set gl : X → ℝ := fun z => log (P z / Q z) with hgl
  obtain ⟨ε, e0, e1, e2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ/2 ∧ 0 < mean P Q P - ε + a := by
    refine ⟨min (δ/2) ((mean P Q P + a)/2), lt_min (half_pos hδ) (by linarith), min_le_left _ _, ?_⟩
    have := min_le_right (δ/2) ((mean P Q P + a)/2)
    linarith
  obtain ⟨b, b0, surv⟩ := survival (Y := fun z => gl z + a) lν (by
    have : ∑ z, ν z * (gl z + a) = mean P Q ν + a := by
      simp only [mul_add]
      rw [sum_add_distrib, ← sum_mul, lν.sum_one, one_mul]; rfl
    linarith)
  obtain ⟨φ, p0, p1, tail⟩ := lln_upper (g := gl) lν e0
  -- the typical start
  obtain ⟨φ', q0, q1, tail'⟩ := lln_upper (g := fun z => -gl z) hP e0
  have mneg : ∑ z, P z * (-gl z) = -mean P Q P := by
    simp only [mul_neg, sum_neg_distrib]; rfl
  have negsum : ∀ ω : List X, (ω.map fun z => -gl z).sum = -R P Q ω := by
    intro ω
    induction ω with
    | nil => simp [R]
    | cons x t ih =>
      have e : R P Q (x :: t) = gl x + R P Q t := by simp [R, hgl]
      rw [List.map_cons, List.sum_cons, ih, e]; ring
  obtain ⟨T1, hT1⟩ := Filter.eventually_atTop.1 hV
  have ev1 : ∀ᶠ S : ℕ in Filter.atTop, φ' ^ (S + g.length) < ξ :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).comp
      (Filter.tendsto_add_atTop_nat g.length)).eventually_lt_const hξ
  have ev2 : ∀ᶠ S : ℕ in Filter.atTop, K + b + a < (mean P Q P - ε + a) * (S + g.length) := by
    have : Filter.Tendsto (fun S : ℕ => (mean P Q P - ε + a) * ((S:ℝ) + g.length))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop e2
        (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    exact this.eventually_gt_atTop _
  obtain ⟨S, S1, S2, S3⟩ := (ev1.and (ev2.and (Filter.eventually_ge_atTop T1))).exists
  set t0 := (E g S).length with ht0
  have t0e : t0 = S + g.length := E_length g S
  set Z := (L X t0).filter (fun ω => (mean P Q P - ε) * t0 ≤ R P Q ω) with hZ
  set Q0 := ∑ ω ∈ Z, wp Q ω * wt σ i (E g S) ω with hQ0
  have Q0pos : 0 < Q0 := by
    set bad := (L X t0).filter (fun ω => ¬ (mean P Q P - ε) * t0 ≤ R P Q ω) with hbad
    have split : cell σ P i (E g S)
        = ∑ ω ∈ Z, wp P ω * wt σ i (E g S) ω + ∑ ω ∈ bad, wp P ω * wt σ i (E g S) ω := by
      rw [cell_eq, sum_filter_add_sum_filter_not]
    have b1 : ∑ ω ∈ bad, wp P ω * wt σ i (E g S) ω ≤ φ' ^ t0 := by
      refine (sum_le_sum fun ω _ => mul_le_of_le_one_right (wp_nonneg (fun z => (hP.pos z).le) ω)
        (wt_le_one hσ _ _ _)).trans (tail' t0 bad (filter_subset _ _) fun ω hω => ?_)
      have := (mem_filter.1 hω).2
      push Not at this
      rw [mneg, negsum]
      linarith
    have pos : 0 < ∑ ω ∈ Z, wp P ω * wt σ i (E g S) ω := by
      have := hA S
      rw [← t0e] at S1
      linarith
    obtain ⟨ω, hω, h⟩ := exists_lt_of_sum_lt (f := fun _ => (0:ℝ)) (by simpa using pos)
    have wpos : 0 < wt σ i (E g S) ω := pos_of_mul_pos_right h (wp_nonneg (fun z => (hP.pos z).le) ω)
    exact sum_pos' (fun ω _ => mul_nonneg (wp_nonneg (fun z => (hQ.pos z).le) ω) (wt_nonneg hσ _ _ _))
      ⟨ω, hω, mul_pos (wp_pos hQ.pos ω) wpos⟩
  -- continuation
  set k := c Q P u + u * (mean P Q ν + ε) with hk
  have cJ : c Q P u + u * mean P Q ν ≤ J + ζ := by
    rw [hu]
    have := hJ u u0 u1
    nlinarith [mul_le_of_le_one_left z0.le u1]
  have kJ : k ≤ J + δ := by
    have := mul_le_of_le_one_left e0.le u1
    rw [hk, mul_add]
    linarith
  have ev3 : ∀ᶠ T : ℕ in Filter.atTop, φ ^ T < 1/4 :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one p0 p1).eventually_lt_const (by norm_num)
  have main : ∀ᶠ T : ℕ in Filter.atTop, Q0 * (exp (-(k * T)) / 4) ≤ cell σ Q i (E g (S + T)) := by
    refine ev3.mono fun T hT => ?_
    set good := (L X T).filter (fun η => Surv b (fun z => gl z + a) η ∧
      ¬ (mean P Q ν + ε) * T ≤ R P Q η) with hgood
    have mass : 1/4 ≤ ∑ η ∈ good, wp ν η := by
      have tot := sum_wp ν lν.sum_one T
      rw [← sum_filter_add_sum_filter_not (L X T) (fun η => Surv b (fun z => gl z + a) η ∧
        ¬ (mean P Q ν + ε) * T ≤ R P Q η), ← hgood] at tot
      set rest := (L X T).filter (fun η => ¬ (Surv b (fun z => gl z + a) η ∧
        ¬ (mean P Q ν + ε) * T ≤ R P Q η)) with hrest
      set r1 := (L X T).filter (fun η => ¬ Surv b (fun z => gl z + a) η) with hr1
      set r2 := (L X T).filter (fun η => (mean P Q ν + ε) * T ≤ R P Q η) with hr2
      have nn := fun η : List X => wp_nonneg (fun z => (lν.pos z).le) η
      have cover : ∑ η ∈ rest, wp ν η ≤ ∑ η ∈ r1, wp ν η + ∑ η ∈ r2, wp ν η := by
        have sub : rest ⊆ r1 ∪ r2 := by
          intro η hη
          rw [hrest, mem_filter] at hη
          rw [mem_union, hr1, hr2, mem_filter, mem_filter]
          by_cases s : Surv b (fun z => gl z + a) η
          · exact Or.inr ⟨hη.1, not_not.1 fun c => hη.2 ⟨s, c⟩⟩
          · exact Or.inl ⟨hη.1, s⟩
        refine (sum_le_sum_of_subset_of_nonneg sub fun η _ _ => nn η).trans ?_
        rw [← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun η _ => nn η)
      have c1 : ∑ η ∈ r1, wp ν η ≤ 1/2 :=
        surv T r1 (filter_subset _ _) fun η hη => (mem_filter.1 hη).2
      have c2 : ∑ η ∈ r2, wp ν η ≤ φ ^ T :=
        tail T r2 (filter_subset _ _) fun η hη => (mem_filter.1 hη).2
      linarith
    have cont : ∀ η ∈ good, ∀ ω ∈ Z,
        wt σ i (E g (S + T)) (η ++ ω) = wt σ i (E g S) ω := by
      intro η hη ω hω
      have hη' := mem_filter.1 hη
      have lη : η.length = T := length_L hη'.1
      have hω' := mem_filter.1 hω
      rw [← lη]
      refine wt_persist hσ hP hb i g hO S ω (length_L hω'.1) η fun x ρ suf => ?_
      have sv : Surv b (fun z => gl z + a) (x :: ρ) := by
        have all : ∀ {l1 l2 : List X}, l1 <:+ l2 → Surv b (fun z => gl z + a) l2 →
            Surv b (fun z => gl z + a) l1 := by
          intro l1 l2 ⟨pre, e⟩ h
          subst e
          induction pre with
          | nil => exact h
          | cons y pre ih => exact ih h.1
        exact all suf hη'.2.1
      have pos := sv.2
      have sumY : ∀ l : List X, (l.map fun z => gl z + a).sum = R P Q l + a * l.length := by
        intro l
        induction l with
        | nil => simp [R]
        | cons y t ih =>
          have e : R P Q (y :: t) = gl y + R P Q t := by simp [R, hgl]
          rw [List.map_cons, List.sum_cons, ih, e, List.length_cons]; push_cast; ring
      rw [sumY, List.length_cons] at pos
      have Radd : R P Q (x :: ρ ++ ω) = R P Q (x :: ρ) + R P Q ω := by
        simp [R, add_assoc]
      have V := hT1 (S + ρ.length) (by omega)
      rw [Radd]
      have st := hω'.2
      have c0 : (t0:ℝ) = S + g.length := by rw [t0e]; push_cast; rfl
      rw [c0] at st
      push_cast at pos V
      linarith
    have lenE : (E g (S+T)).length = T + t0 := by rw [E_length, t0e]; omega
    have sub : (good ×ˢ Z).image (fun p => p.1 ++ p.2) ⊆ L X (E g (S+T)).length := by
      intro x hx
      obtain ⟨⟨η, ω⟩, h, rfl⟩ := mem_image.1 hx
      rw [mem_product] at h
      have a1 := length_L (mem_filter.1 h.1).1
      have a2 := length_L (mem_filter.1 h.2).1
      have : (η ++ ω).length = (E g (S+T)).length := by rw [List.length_append, lenE, a1, a2]
      exact this ▸ mem_L _
    refine le_trans ?_ (cell_ge_sum hσ (fun z => (hQ.pos z).le) i (E g (S+T)) _ sub)
    rw [sum_image, sum_product]
    swap
    · rintro ⟨η, ω⟩ h ⟨η', ω'⟩ h' e
      simp only [coe_product, Set.mem_prod, mem_coe] at h h'
      have a1 := length_L (mem_filter.1 h.1).1
      have a2 := length_L (mem_filter.1 h'.1).1
      obtain ⟨x, y⟩ := List.append_inj e (a1.trans a2.symm)
      exact Prod.ext x y
    have each : ∀ η ∈ good, wp ν η * exp (-(k * T)) * Q0
        ≤ ∑ ω ∈ Z, wp Q (η ++ ω) * wt σ i (E g (S+T)) (η ++ ω) := by
      intro η hη
      have hη' := mem_filter.1 hη
      have lη : η.length = T := length_L hη'.1
      have q : wp ν η * exp (-(k * T)) ≤ wp Q η := by
        rw [wp_Q_eq hP hQ u η, ← hν, lη]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (wp_nonneg (fun z => (lν.pos z).le) η)
        have r := hη'.2.2
        push Not at r
        have := mul_le_mul_of_nonneg_left r.le u0
        rw [hk]; nlinarith
      rw [hQ0, mul_sum]
      refine sum_le_sum fun ω hω => ?_
      rw [cont η hη ω hω, wp_append, mul_assoc (wp Q η)]
      exact mul_le_mul_of_nonneg_right q
        (mul_nonneg (wp_nonneg (fun z => (hQ.pos z).le) ω) (wt_nonneg hσ _ _ _))
    refine le_trans ?_ (sum_le_sum each)
    rw [← sum_mul, ← sum_mul]
    have := mul_le_mul_of_nonneg_right mass (mul_nonneg (exp_pos (-(k * T))).le Q0pos.le)
    nlinarith
  obtain ⟨T2, hT2⟩ := Filter.eventually_atTop.1 main
  refine ⟨-log (Q0/4), Filter.eventually_atTop.2 ⟨S + T2, fun T hT => ?_⟩⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show S ≤ T by omega)
  have h := hT2 m (by omega)
  have q4 : 0 < Q0/4 := by linarith
  have e : Q0 * (exp (-(k * m)) / 4) = (Q0/4) * exp (-(k * m)) := by ring
  rw [e] at h
  have := log_le_log (mul_pos q4 (exp_pos _)) h
  rw [log_mul q4.ne' (exp_pos _).ne', log_exp] at this
  unfold cost
  have m1 : k * m ≤ (J+δ) * m := mul_le_mul_of_nonneg_right kJ (Nat.cast_nonneg m)
  have m2 : (J+δ) * m ≤ (J+δ) * (((S+m : ℕ):ℝ) + g.length) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) S, Nat.cast_nonneg (α := ℝ) g.length]
  linarith

end Persist

/-! ## Upper bound -/

lemma pr_cons_le (hσ : IsStrat σ) (hP : Law P) (a : Fin n → Bool) (h : Hist n) :
    pr σ P (a :: h) ≤ pr σ P h :=
  Finset.prod_le_prod₀ (fun i _ => cell_nonneg hσ (fun z => (hP.pos z).le) i _)
    fun i _ => cell_cons_le hσ hP i a h

/-- If errors vanish exponentially, some transcript ending in unanimous plus for ever has
positive probability under state plus (the Borel-Cantelli step). -/
lemma atom (hσ : IsStrat σ) (hP : Law P) {C ρ : ℝ} (hC : 0 < C) (hρ : 0 < ρ)
    (dec : ∀ i s, ∑ h ∈ H n s, joint σ P i h false ≤ C * exp (-(ρ * s))) :
    ∃ (g : Hist n) (ξ : ℝ), 0 < ξ ∧ ∀ T, ξ ≤ pr σ P (E g T) := by
  classical
  have h0 := fun z => (hP.pos z).le
  set r := exp (-ρ) with hr
  have r0 : 0 ≤ r := (exp_pos _).le
  have r1 : r < 1 := by rw [hr, ← exp_zero]; exact exp_lt_exp.2 (by linarith)
  have pw : ∀ s : ℕ, exp (-(ρ * s)) = r^s := by
    intro s; rw [hr, ← exp_nat_mul]; congr 1; ring
  obtain ⟨S0, hS0⟩ : ∃ S0 : ℕ, (n:ℝ) * C * r^S0 / (1 - r) ≤ 1/2 := by
    have t : Filter.Tendsto (fun S0 : ℕ => (n:ℝ) * C * r^S0 / (1 - r)) Filter.atTop
        (nhds ((n:ℝ) * C * 0 / (1 - r))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).const_mul _).div_const _
    rw [mul_zero, zero_div] at t
    exact (t.eventually_le_const (by norm_num : (0:ℝ) < 1/2)).exists
  have step : ∀ T, ∑ g ∈ H n S0, pr σ P (E g T)
      ≤ ∑ g ∈ H n S0, pr σ P (E g (T+1)) + (n:ℝ) * C * r^(S0+T) := by
    intro T
    have inj : Set.InjOn (fun g : Hist n => E g T) (H n S0 : Set (Hist n)) :=
      fun a _ b _ e => List.append_cancel_left e
    have sub : (H n S0).image (fun g => E g T) ⊆ H n (S0+T) := by
      intro x hx
      obtain ⟨g, hg, rfl⟩ := mem_image.1 hx
      have : (E g T).length = S0 + T := by rw [E_length, length_of_mem hg, add_comm]
      exact this ▸ mem_H _
    set other : Hist n → ℝ := fun h => ∑ a ∈ univ.erase (allP n), pr σ P (a :: h) with ho
    have ch : ∀ h, pr σ P h = pr σ P (allP n :: h) + other h := by
      intro h
      have := sum_children (σ := σ) (μ := P) hσ h
      rw [hP.sum_one, one_pow, one_mul] at this
      change ∑ a, pr σ P (a :: h) = pr σ P h at this
      rw [← this, ho]
      exact (add_sum_erase univ (fun a => pr σ P (a :: h)) (mem_univ _)).symm
    have bad : ∀ h, other h ≤ ∑ i, joint σ P i h false := by
      intro h
      have nn : ∀ a : Fin n → Bool, 0 ≤ pr σ P (a :: h) := fun a => pr_nonneg hσ h0 _
      simp only [joint_eq hσ hP.sum_one]
      rw [sum_comm, ho]
      refine (sum_le_sum fun a ha => ?_).trans (sum_le_sum_of_subset_of_nonneg
        (erase_subset (allP n) univ) fun a _ _ => sum_nonneg fun i _ => by
          split_ifs
          exacts [nn a, le_rfl])
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (ne_of_mem_erase ha)
      have hi' : a i = false := by simpa using hi
      refine le_trans (le_of_eq ?_) (single_le_sum
        (f := fun i => if a i = false then pr σ P (a :: h) else 0)
        (fun i _ => by split_ifs; exacts [nn a, le_rfl]) (mem_univ i))
      rw [if_pos hi']
    have tot : ∑ g ∈ H n S0, other (E g T) ≤ (n:ℝ) * C * r^(S0+T) := by
      rw [← sum_image (f := other) inj]
      refine (sum_le_sum_of_subset_of_nonneg sub
        fun h _ _ => sum_nonneg fun a _ => pr_nonneg hσ h0 _).trans ?_
      refine (sum_le_sum fun h _ => bad h).trans ?_
      rw [sum_comm]
      refine (sum_le_sum fun i _ => dec i (S0+T)).trans_eq ?_
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, pw, mul_assoc]
    rw [sum_congr rfl fun g _ => ch (E g T), sum_add_distrib]
    exact add_le_add le_rfl tot
  have q : 0 < 1 - r := by linarith
  have low : ∀ T, 1 - (n:ℝ) * C * r^S0 / (1-r) * (1 - r^T) ≤ ∑ g ∈ H n S0, pr σ P (E g T) := by
    intro T
    induction T with
    | zero =>
      rw [pow_zero, sub_self, mul_zero, sub_zero]
      exact (pr_sum hσ hP.sum_one S0).ge
    | succ T ih =>
      have := step T
      have e : (n:ℝ) * C * r^S0 / (1-r) * (1 - r^(T+1))
          = (n:ℝ) * C * r^S0 / (1-r) * (1 - r^T) + (n:ℝ) * C * r^(S0+T) := by
        field_simp
        ring
      linarith
  have half : ∀ T, 1/2 ≤ ∑ g ∈ H n S0, pr σ P (E g T) := by
    intro T
    have a : 0 ≤ (n:ℝ) * C * r^S0 / (1-r) :=
      div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC.le) (pow_nonneg r0 _)) q.le
    have := mul_le_of_le_one_right a (show 1 - r^T ≤ 1 by linarith [pow_nonneg r0 T])
    linarith [low T]
  set N := ((H n S0).card : ℝ) with hN
  have N0 : 0 < N := by
    have : (H n S0).Nonempty := by
      have h := mem_H (List.replicate S0 (allP n))
      rw [List.length_replicate] at h
      exact ⟨_, h⟩
    exact Nat.cast_pos.2 this.card_pos
  set ξ := 1 / (4 * N) with hξ
  have ξ0 : 0 < ξ := by positivity
  have anti : ∀ g : Hist n, Antitone fun T => pr σ P (E g T) :=
    fun g => antitone_nat_of_succ_le fun T => by rw [E_succ]; exact pr_cons_le hσ hP _ _
  by_contra hcon
  have ex : ∀ g : Hist n, ∃ T, pr σ P (E g T) < ξ := by
    intro g
    by_contra h
    push Not at h
    exact hcon ⟨g, ξ, ξ0, h⟩
  choose T hT using ex
  set M := (H n S0).sup T with hM
  have : ∑ g ∈ H n S0, pr σ P (E g M) ≤ N * ξ := by
    refine (sum_le_sum fun g hg => (anti g (le_sup hg)).trans (hT g).le).trans_eq ?_
    rw [sum_const, nsmul_eq_mul]
  have e : N * ξ = 1/4 := by rw [hξ]; field_simp
  linarith [half M]

/-- **Upper bound, all-plus case.** Errors on every investor cannot decay faster than
`n v`, where `v = max_u c(1-u)/(1+(n-1)u)`. -/
theorem upper_plus (hσ : IsStrat σ) (hP : Law P) (hQ : Law Q) (hne : P ≠ Q) {K C ρ v u₀ : ℝ}
    (hb : NetBand σ obs P Q K) (ha : Adapted obs σ) (hn : 2 ≤ n)
    (hv : ∀ u, 0 ≤ u → u ≤ 1 → c Q P u ≤ v * (1 + ((n:ℝ)-1) * u))
    (hu0 : 0 ≤ u₀) (hu1 : u₀ ≤ 1) (hu : c Q P u₀ = v * (1 + ((n:ℝ)-1) * u₀))
    (hρ : (n:ℝ) * v < ρ) (hC : 0 < C)
    (decP : ∀ i s, ∑ h ∈ H n s, joint σ P i h false ≤ C * exp (-(ρ * s)))
    (decQ : ∀ i s, ∑ h ∈ H n s, joint σ Q i h true ≤ C * exp (-(ρ * s))) : False := by
  classical
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  set D := mean P Q P with hD
  have D0 : 0 < D := mean_P_pos hP hQ hne
  set D' := -mean P Q Q with hD'
  have D'0 : 0 < D' := by have := mean_Q_neg hP hQ hne; linarith
  have v0 : 0 < v := by
    have h := hv (1/2) (by norm_num) (by norm_num)
    have := c_half_pos hP hQ hne
    exact pos_of_mul_pos_left (this.trans_le h) (by linarith)
  have ρ0 : 0 < ρ := lt_trans (mul_pos (by linarith) v0) hρ
  set β := ((n:ℝ)-1) * v with hβ
  have β0 : 0 < β := mul_pos (by linarith) v0
  have βD : β < D' := by
    have h1 : c Q P u₀ ≤ u₀ * D' := by
      refine (c_le_mean hP hQ u₀).trans_eq ?_
      rw [hD']; ring
    rw [hu] at h1
    have h2 : β * u₀ < D' * u₀ ∨ β = 0 ∨ u₀ = 0 := by
      left
      have u0pos : 0 < u₀ := by
        rcases eq_or_lt_of_le hu0 with h | h
        · rw [← h] at h1; linarith
        · exact h
      have : β * u₀ + v = v * (1 + ((n:ℝ)-1) * u₀) := by rw [hβ]; ring
      nlinarith
    rcases h2 with h2 | h2 | h2
    · exact lt_of_mul_lt_mul_right h2 hu0
    · linarith
    · rw [h2] at h1; linarith
  obtain ⟨g, ξ, ξ0, hA⟩ := atom hσ hP hC ρ0 decP
  have h0P := fun z => (hP.pos z).le
  have h0Q := fun z => (hQ.pos z).le
  have cP : ∀ i T, ξ ≤ cell σ P i (E g T) := by
    intro i T
    refine (hA T).trans ?_
    unfold pr
    rw [← mul_prod_erase univ (fun j => cell σ P j (E g T)) (mem_univ i)]
    exact mul_le_of_le_one_right (cell_nonneg hσ h0P _ _)
      (Finset.prod_le_one₀ (fun j _ => cell_nonneg hσ h0P _ _) fun j _ => cell_le_one hσ hP _ _)
  have cPpos : ∀ i T, 0 < cell σ P i (E g T) := fun i T => ξ0.trans_le (cP i T)
  have cQpos : ∀ i T, 0 < cell σ Q i (E g T) :=
    fun i T => (cell_pos_iff hσ hP.pos hQ.pos i _).1 (cPpos i T)
  have oP : ∀ i T, 0 < others σ obs P i (E g T) := fun i T =>
    lt_of_lt_of_le (prod_pos fun j _ => cPpos j T) (le_others hσ h0P i _)
  have oQ : ∀ i T, 0 < others σ obs Q i (E g T) := fun i T =>
    (others_pos_iff hσ hP hQ i _).1 (oP i T)
  -- the others' evidence is at most the sum of their costs
  have social : ∀ i T, soc σ obs P Q i g T ≤ ∑ j ∈ univ.erase i, cost σ Q j g T := by
    intro i T
    have a : log (others σ obs P i (E g T)) ≤ 0 :=
      log_nonpos (oP i T).le (others_le_one hσ hP i _)
    have b := log_le_log (prod_pos fun j _ => cQpos j T)
      (le_others (obs := obs) hσ h0Q i (E g T))
    rw [log_prod (fun j _ => (cQpos j T).ne')] at b
    unfold soc cost
    rw [sum_neg_distrib]
    linarith
  -- an outside observer learns at rate at least `ρ`
  set B0 := log C - log ξ + ρ with hB0
  have outside : ∀ i, ∀ T : ℕ, 1 ≤ T →
      ρ * (T + g.length) - B0 ≤ cost σ Q i g T + soc σ obs P Q i g T := by
    intro i T hT
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hT
    set T := m + 1 with hTm
    have low : ξ ≤ cell σ P i (E g T) * others σ obs P i (E g T) := by
      rw [← sum_fib ha]
      exact (hA T).trans (single_le_sum (fun f _ => pr_nonneg hσ h0P f) (self_mem_fib i _))
    have high : cell σ Q i (E g T) * others σ obs Q i (E g T)
        ≤ C * exp (-(ρ * ((m + g.length : ℕ) : ℝ))) := by
      rw [← sum_fib ha]
      refine le_trans ?_ (decQ i (m + g.length))
      simp only [joint_eq hσ hQ.sum_one]
      have inner : ∀ f ∈ fib obs i (E g T), ∃ h ∈ H n (m + g.length), ∃ a : Fin n → Bool,
          a i = true ∧ a :: h = f := by
        intro f hf
        have A := mem_fib.1 hf
        unfold Agree at A
        rw [hTm, E_succ] at A
        cases f with
        | nil => cases A
        | cons a h =>
          cases A with
          | cons s t =>
            refine ⟨h, ?_, a, s i (Or.inl rfl), rfl⟩
            have : h.length = m + g.length := by
              rw [← E_length]; exact List.Forall₂.length_eq t
            exact this ▸ mem_H h
      rw [← sum_product' (f := fun h a => if a i = true then pr σ Q (a :: h) else 0),
        ← sum_filter]
      set S := ((H n (m + g.length)) ×ˢ (univ : Finset (Fin n → Bool))).filter
        (fun x => x.2 i = true) with hS
      have sub : fib obs i (E g T) ⊆ S.image (fun x => x.2 :: x.1) := by
        intro f hf
        obtain ⟨h, hh, a, ai, rfl⟩ := inner f hf
        exact mem_image.2 ⟨(h, a), mem_filter.2 ⟨mem_product.2 ⟨hh, mem_univ _⟩, ai⟩, rfl⟩
      refine (sum_le_sum_of_subset_of_nonneg sub fun f _ _ => pr_nonneg hσ h0Q f).trans_eq ?_
      rw [sum_image]
      intro x _ y _ e
      simp only [List.cons.injEq] at e
      exact Prod.ext e.2 e.1
    have l1 := log_le_log ξ0 low
    have l2 := log_le_log (mul_pos (cQpos i T) (oQ i T)) high
    rw [log_mul (cPpos i T).ne' (oP i T).ne'] at l1
    rw [log_mul (cQpos i T).ne' (oQ i T).ne', log_mul hC.ne' (exp_pos _).ne', log_exp] at l2
    have l3 : log (cell σ P i (E g T)) ≤ 0 :=
      log_nonpos (cPpos i T).le (cell_le_one hσ hP _ _)
    have e : ρ * ((m + g.length : ℕ) : ℝ) = ρ * (T + g.length) - ρ := by
      rw [hTm]; push_cast; ring
    unfold cost soc
    rw [hB0]
    linarith
  -- `P a`: every investor's social evidence grows at least at slope `a`
  set Pr : ℝ → Prop := fun a => ∀ i, ∀ᶠ T : ℕ in Filter.atTop,
    a * (T + g.length) ≤ soc σ obs P Q i g T with hPr
  have grow : ∀ e B : ℝ, 0 < e → ∀ᶠ T : ℕ in Filter.atTop, B ≤ e * (T + g.length) := by
    intro e B he
    have : Filter.Tendsto (fun T : ℕ => e * ((T:ℝ) + g.length)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop he
        (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    exact this.eventually_ge_atTop _
  have absorb : ∀ (a e B : ℝ), 0 < e → (∀ i, ∀ᶠ T : ℕ in Filter.atTop,
      (a + e) * (T + g.length) - B ≤ soc σ obs P Q i g T) → Pr a := by
    intro a e B he h i
    filter_upwards [h i, grow e B he] with T h1 h2
    nlinarith
  have next : ∀ (J δ : ℝ), 0 < δ → (∀ i, ∃ B, ∀ᶠ T : ℕ in Filter.atTop,
      cost σ Q i g T ≤ (J + δ) * (T + g.length) + B) → Pr (ρ - J - 2 * δ) := by
    intro J δ hδ h i
    obtain ⟨B, hB⟩ := h i
    filter_upwards [hB, grow δ (B + B0) hδ, Filter.eventually_ge_atTop 1] with T h1 h2 h3
    have := outside i T h3
    nlinarith
  have start : Pr (ρ/2 - D) := by
    have := next D (ρ/4) (by linarith) fun i =>
      cost_drift hσ hP hQ i g ξ0 (cP i) (ρ/4) (by linarith)
    have e : ρ - D - 2 * (ρ/4) = ρ/2 - D := by ring
    rwa [e] at this
  have mono : ∀ a a', a' ≤ a → Pr a → Pr a' := by
    intro a a' h p i
    filter_upwards [p i] with T hT
    exact le_trans (mul_le_mul_of_nonneg_right h
      (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hT
  set gap := ρ - (n:ℝ) * v with hgap
  have gap0 : 0 < gap := by linarith
  have persist : ∀ a, -D < a → a ≤ β → Pr a → ∀ δ, 0 < δ → ∀ i, ∃ B, ∀ᶠ T : ℕ in Filter.atTop,
      cost σ Q i g T ≤ (v + β - a + δ) * (T + g.length) + B := by
    intro a a1 a2 p δ hδ i
    have a3 : a < -mean P Q Q := lt_of_le_of_lt a2 βD
    refine persistence hσ hP hQ i g ξ0 (cP i) hb hne (oP i) a (v + β - a) a1 a3
      (fun u u0 u1 => ?_) (p i) δ hδ
    have h1 := hv u u0 u1
    have h2 := mul_le_of_le_one_left (sub_nonneg.2 a2) u1
    have e : v * (1 + ((n:ℝ)-1) * u) = v + u * β := by rw [hβ]; ring
    linarith
  have step : ∀ a, -D < a → a ≤ β → Pr a → Pr (a + gap/2) := by
    intro a a1 a2 p
    have := next (v + β - a) (gap/4) (by linarith) (persist a a1 a2 p _ (by linarith))
    have e : ρ - (v + β - a) - 2 * (gap/4) = a + gap/2 := by
      have : v + β = (n:ℝ) * v := by rw [hβ]; ring
      rw [this, hgap]; ring
    rwa [e] at this
  have low : -D < ρ/2 - D := by linarith
  have iter : ∀ k : ℕ, Pr (min β (ρ/2 - D + k * (gap/2))) := by
    intro k
    induction k with
    | zero => exact mono _ _ (by simp) start
    | succ k ih =>
      have l : -D < min β (ρ/2 - D + k * (gap/2)) :=
        lt_min (by linarith) (lt_of_lt_of_le low
          (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (by linarith))))
      refine mono _ _ ?_ (step _ l (min_le_left _ _) ih)
      push_cast
      rcases le_total β (ρ/2 - D + k * (gap/2)) with h | h
      · rw [min_eq_left h]
        exact (min_le_left _ _).trans (by linarith)
      · rw [min_eq_right h]
        exact (min_le_right _ _).trans (by linarith)
  have pβ : Pr β := by
    obtain ⟨k, hk⟩ := exists_nat_ge ((β - (ρ/2 - D)) / (gap/2))
    rw [div_le_iff₀ (by linarith)] at hk
    have := iter k
    rwa [min_eq_left (by linarith)] at this
  -- the contradiction
  set δ := gap / (4 * n) with hδ
  have δ0 : 0 < δ := div_pos gap0 (by linarith)
  have nδ : (n:ℝ) * δ = gap/4 := by
    have : (n:ℝ) ≠ 0 := by positivity
    rw [hδ]; field_simp
  have cst := persist β (by linarith) le_rfl pβ δ δ0
  choose B hB using cst
  have i0 : Fin n := ⟨0, by omega⟩
  obtain ⟨T, h1, h2, h3, h4⟩ := ((Filter.eventually_all.2 hB).and ((Filter.eventually_ge_atTop 1).and
    ((grow (gap/4) (B0 + B i0 + ∑ j ∈ univ.erase i0, B j + 1) (by linarith)).and
      (Filter.eventually_ge_atTop 0)))).exists
  have e : v + β - β = v := by ring
  have a := outside i0 T h2
  have b := social i0 T
  have c1 := h1 i0
  have c2 := sum_le_sum (s := univ.erase i0) fun j _ => h1 j
  rw [sum_add_distrib, sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    nsmul_eq_mul] at c2
  rw [e] at c1 c2
  have n1 : ((n - 1 : ℕ) : ℝ) = (n:ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [n1] at c2
  set t : ℝ := (T:ℝ) + g.length with ht
  have e2 : ((n:ℝ)-1) * ((v+δ) * t) = (n:ℝ) * v * t + (n:ℝ) * δ * t - v * t - δ * t := by ring
  rw [nδ] at e2
  have e3 : ρ * t = (n:ℝ) * v * t + gap * t := by rw [hgap]; ring
  nlinarith

/-! ## Exchanging the two states -/

def flipP (a : Fin n → Bool) : Fin n → Bool := fun i => !a i

def flipH (h : Hist n) : Hist n := h.map flipP

def flipS (σ : Strat X n) : Strat X n := fun i h ξ b => σ i (flipH h) ξ (!b)

lemma flipP_flipP (a : Fin n → Bool) : flipP (flipP a) = a := by funext i; simp [flipP]

lemma flipH_flipH (h : Hist n) : flipH (flipH h) = h := by
  simp [flipH, Function.comp_def, flipP_flipP]

lemma flip_strat (hσ : IsStrat σ) : IsStrat (flipS σ) :=
  ⟨fun _ _ _ _ => hσ.nonneg _ _ _ _, fun i h ξ => by
    unfold flipS
    rw [Bool.not_true, Bool.not_false, add_comm]
    exact hσ.sum_one _ _ _⟩

lemma agree_flip {i : Fin n} {h h' : Hist n} (A : Agree obs i h h') :
    Agree obs i (flipH h) (flipH h') := by
  unfold Agree flipH at *
  induction A with
  | nil => exact .nil
  | cons s _ ih => exact .cons (fun j hj => by simp [flipP, s j hj]) ih

lemma flip_adapted (ha : Adapted obs σ) : Adapted obs (flipS σ) :=
  fun i h h' ξ b A => ha i _ _ ξ _ (agree_flip A)

lemma wt_flip (i : Fin n) : ∀ h ξ, wt (flipS σ) i h ξ = wt σ i (flipH h) ξ := by
  intro h
  induction h with
  | nil => intro ξ; simp [wt, flipH]
  | cons a h ih =>
    intro ξ
    cases ξ with
    | nil => simp [wt, flipH]
    | cons z ξ =>
      change wt (flipS σ) i h ξ * σ i (flipH h) (z :: ξ) (!(a i))
        = wt σ i (flipH h) ξ * σ i (flipH h) (z :: ξ) (flipP a i)
      rw [ih]; rfl

lemma cell_flip (μ : X → ℝ) (i : Fin n) (h : Hist n) :
    cell (flipS σ) μ i h = cell σ μ i (flipH h) := by
  rw [cell_eq, cell_eq, show (flipH h).length = h.length by simp [flipH]]
  exact sum_congr rfl fun ξ _ => by rw [wt_flip]

lemma sum_flipH (s : ℕ) (F : Hist n → ℝ) : ∑ h ∈ H n s, F (flipH h) = ∑ h ∈ H n s, F h := by
  have m : ∀ h ∈ H n s, flipH h ∈ H n s := by
    intro h hh
    have : (flipH h).length = s := by simp [flipH, length_of_mem hh]
    exact this ▸ mem_H _
  exact sum_nbij' flipH flipH m m (fun h _ => flipH_flipH h) (fun h _ => flipH_flipH h)
    fun h _ => rfl

lemma joint_flip (μ : X → ℝ) (i : Fin n) (x : Bool) (s : ℕ) :
    ∑ h ∈ H n s, joint (flipS σ) μ i h x = ∑ h ∈ H n s, joint σ μ i h (!x) := by
  rw [← sum_flipH s fun h => joint σ μ i h (!x)]
  refine sum_congr rfl fun h _ => ?_
  unfold joint
  congr 1
  · unfold cellNext
    rw [show (flipH h).length = h.length by simp [flipH]]
    refine sum_congr rfl fun z _ => sum_congr rfl fun f _ => ?_
    rw [wt_flip]; rfl
  · exact prod_congr rfl fun j _ => cell_flip μ j h

lemma others_flip (μ : X → ℝ) (i : Fin n) (h : Hist n) :
    others (flipS σ) obs μ i h = others σ obs μ i (flipH h) := by
  unfold others
  refine sum_nbij' flipH flipH (fun g hg => ?_) (fun g hg => ?_) (fun g _ => flipH_flipH g)
    (fun g _ => flipH_flipH g) fun g _ => prod_congr rfl fun j _ => cell_flip μ j g
  · exact mem_fib.2 (agree_flip (mem_fib.1 hg))
  · have := agree_flip (mem_fib.1 hg)
    rw [flipH_flipH] at this
    exact mem_fib.2 this

lemma R_swap (hP : Law P) (hQ : Law Q) (ξ : List X) : R Q P ξ = -R P Q ξ := by
  induction ξ with
  | nil => simp [R]
  | cons z ξ ih =>
    have e : ∀ A B : X → ℝ, R A B (z :: ξ) = log (A z / B z) + R A B ξ := fun A B => by simp [R]
    rw [e, e, ih, neg_add, ← log_inv, inv_div]

lemma flip_netBand (hσ : IsStrat σ) (hP : Law P) (hQ : Law Q) {K : ℝ}
    (hb : NetBand σ obs P Q K) : NetBand (flipS σ) obs Q P K := by
  intro i h z ξ hl hw ho
  rw [wt_flip] at hw
  rw [others_flip] at ho
  have B := hb i (flipH h) z ξ (by simpa [flipH] using hl) hw
    ((others_pos_iff hσ hP hQ i _).2 ho)
  rw [others_flip, others_flip, R_swap hP hQ]
  constructor
  · intro p
    have := B.2 p
    linarith
  · intro p
    have := B.1 p
    linarith

/-! ## The frontier -/

/-- Investor `i`'s error decays at least at the exponential rate `ρ`. -/
def Decays (σ : Strat X n) (P Q : X → ℝ) (w : ℝ) (i : Fin n) (ρ : ℝ) : Prop :=
  ∃ C, ∀ s : ℕ, err σ P Q w i s ≤ C * exp (-(ρ * ((s:ℝ)+1)))

/-- The learning rate: `liminf -log(error at date t)/t`, with `t = s+1`. -/
noncomputable def rate (σ : Strat X n) (P Q : X → ℝ) (w : ℝ) (i : Fin n) : ℝ :=
  Filter.liminf (fun s : ℕ => -log (err σ P Q w i s) / ((s:ℝ)+1)) Filter.atTop

/-- `max_u n c(u) / (1 + (n-1) u)` with `c` the Chernoff function of the pair. -/
noncomputable def side (P Q : X → ℝ) (n : ℕ) : ℝ :=
  sSup ((fun u => n * c P Q u / (1 + ((n:ℝ)-1) * u)) '' Set.Icc 0 1)

/-- The frontier. `side Q P` is `max_u n c(1-u) / (1 + (n-1) u)` for the pair `(P, Q)`. -/
noncomputable def Γ (P Q : X → ℝ) (n : ℕ) : ℝ := min (side P Q n) (side Q P n)

lemma c_cont (hP : Law P) (hQ : Law Q) : Continuous fun u => c P Q u := by
  have t : ∀ z, Continuous fun u => tilt P Q u z := by
    intro z
    unfold tilt
    have a : Continuous fun u : ℝ => P z ^ (1 - u) :=
      continuous_const.rpow (continuous_const.sub continuous_id) fun _ => Or.inl (hP.pos z).ne'
    have b : Continuous fun u : ℝ => Q z ^ u :=
      continuous_const.rpow continuous_id fun _ => Or.inl (hQ.pos z).ne'
    exact a.mul b
  unfold c
  exact ((continuous_finsetSum _ fun z _ => t z).log fun u => (M_pos hP hQ u).ne').neg

lemma side_max (hP : Law P) (hQ : Law Q) (hn : 2 ≤ n) :
    ∃ u₀, 0 ≤ u₀ ∧ u₀ ≤ 1 ∧ side P Q n = n * c P Q u₀ / (1 + ((n:ℝ)-1) * u₀) ∧
      ∀ u, 0 ≤ u → u ≤ 1 → n * c P Q u / (1 + ((n:ℝ)-1) * u) ≤ side P Q n := by
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have cont : ContinuousOn (fun u => n * c P Q u / (1 + ((n:ℝ)-1) * u)) (Set.Icc 0 1) := by
    have c1 : Continuous fun u : ℝ => (n:ℝ) * c P Q u := continuous_const.mul (c_cont hP hQ)
    have c2 : Continuous fun u : ℝ => 1 + ((n:ℝ)-1) * u :=
      continuous_const.add (continuous_const.mul continuous_id)
    refine ContinuousOn.div c1.continuousOn c2.continuousOn fun u hu => ?_
    have := hu.1
    have : 0 ≤ ((n:ℝ)-1) * u := mul_nonneg (by linarith) this
    exact (show (0:ℝ) < 1 + ((n:ℝ)-1) * u by linarith).ne'
  obtain ⟨u₀, h0, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 zero_le_one) cont
  have g : IsGreatest ((fun u => n * c P Q u / (1 + ((n:ℝ)-1) * u)) '' Set.Icc 0 1)
      (n * c P Q u₀ / (1 + ((n:ℝ)-1) * u₀)) :=
    ⟨⟨u₀, h0, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact hmax hu⟩
  have e : side P Q n = n * c P Q u₀ / (1 + ((n:ℝ)-1) * u₀) := g.csSup_eq
  exact ⟨u₀, h0.1, h0.2, e, fun u a b => le_trans (g.2 ⟨u, ⟨a, b⟩, rfl⟩) (ge_of_eq e)⟩

/-- The upper bound for one of the two sides. -/
lemma upper_side (hσ : IsStrat σ) (ha : Adapted obs σ) (hP : Law P) (hQ : Law Q) (hne : P ≠ Q)
    {K C ρ : ℝ} (hb : NetBand σ obs P Q K) (hn : 2 ≤ n) (hρ : side Q P n < ρ) (hC : 0 < C)
    (decP : ∀ i s, ∑ h ∈ H n s, joint σ P i h false ≤ C * exp (-(ρ * s)))
    (decQ : ∀ i s, ∑ h ∈ H n s, joint σ Q i h true ≤ C * exp (-(ρ * s))) : False := by
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (n:ℝ) ≠ 0 := by positivity
  obtain ⟨u₀, a, b, e, hmax⟩ := side_max hQ hP hn
  set v := side Q P n / n with hv
  have D : ∀ u : ℝ, 0 ≤ u → 0 < 1 + ((n:ℝ)-1) * u := fun u hu => by
    have : 0 ≤ ((n:ℝ)-1) * u := mul_nonneg (by linarith) hu
    positivity
  have nv : (n:ℝ) * v = side Q P n := by rw [hv]; field_simp
  refine upper_plus (v := v) (u₀ := u₀) (ρ := ρ) (C := C) hσ hP hQ hne hb ha hn
    (fun u u0 u1 => ?_) a b ?_ (by rw [nv]; exact hρ) hC decP decQ
  · have h := hmax u u0 u1
    rw [← nv, div_le_iff₀ (D u u0), mul_assoc] at h
    exact le_of_mul_le_mul_left h (by positivity)
  · have h := e
    rw [← nv, eq_div_iff (D u₀ a).ne', mul_assoc] at h
    exact (mul_left_cancel₀ n0 h).symm

/-- **Upper bound.** On every network, in every equilibrium satisfying the support band,
the errors of all investors cannot decay faster than `Γ`. -/
theorem not_all_decay (hσ : IsStrat σ) (ha : Adapted obs σ) (hP : Law P) (hQ : Law Q)
    (hne : P ≠ Q) {K w ρ : ℝ} (hb : NetBand σ obs P Q K) (hn : 2 ≤ n) (hw : 0 < w)
    (hw' : w < 1) (hρ : Γ P Q n < ρ) : ¬ ∀ i, Decays σ P Q w i ρ := by
  intro dec
  choose C hC using dec
  set mw := min w (1-w) with hmw
  have mw0 : 0 < mw := lt_min hw (by linarith)
  set C0 := 1 + ∑ i, |C i| with hC0
  have C00 : 0 < C0 := by
    have : 0 ≤ ∑ i, |C i| := sum_nonneg fun i _ => abs_nonneg _
    linarith
  have ρ0 : 0 ≤ ρ := by
    have key : ∀ A B : X → ℝ, Law A → Law B → 0 ≤ side A B n := by
      intro A B hA hB
      obtain ⟨_, _, _, _, hmax⟩ := side_max hA hB hn
      have := hmax 0 le_rfl zero_le_one
      rwa [c_zero hA, mul_zero, zero_div] at this
    exact (le_min (key _ _ hP hQ) (key _ _ hQ hP)).trans hρ.le
  have both : ∀ i s, mw * (∑ h ∈ H n s, joint σ P i h false) ≤ C0 * exp (-(ρ * s)) ∧
      mw * (∑ h ∈ H n s, joint σ Q i h true) ≤ C0 * exp (-(ρ * s)) := by
    intro i s
    have a : 0 ≤ ∑ h ∈ H n s, joint σ P i h false :=
      sum_nonneg fun h _ => joint_nonneg hσ (fun z => (hP.pos z).le) _ _ _
    have b : 0 ≤ ∑ h ∈ H n s, joint σ Q i h true :=
      sum_nonneg fun h _ => joint_nonneg hσ (fun z => (hQ.pos z).le) _ _ _
    have le : err σ P Q w i s ≤ C0 * exp (-(ρ * s)) := by
      refine (hC i s).trans (mul_le_mul ?_ (exp_le_exp.2 ?_) (exp_pos _).le C00.le)
      · have := single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _) (mem_univ i)
        linarith [le_abs_self (C i)]
      · nlinarith
    unfold err at le
    have c1 := mul_le_mul_of_nonneg_right (min_le_left w (1-w)) a
    have c2 := mul_le_mul_of_nonneg_right (min_le_right w (1-w)) b
    have d1 := mul_nonneg hw.le a
    have d2 := mul_nonneg (sub_nonneg.2 hw'.le) b
    exact ⟨by linarith, by linarith⟩
  have conv : ∀ x y : ℝ, mw * x ≤ C0 * y → x ≤ C0 / mw * y := by
    intro x y h
    rw [div_mul_eq_mul_div, le_div_iff₀ mw0]
    linarith
  have decP := fun i s => conv _ _ (both i s).1
  have decQ := fun i s => conv _ _ (both i s).2
  have C1 : 0 < C0 / mw := div_pos C00 mw0
  rcases min_lt_iff.1 hρ with h | h
  · refine upper_side (σ := flipS σ) (obs := obs) (P := Q) (Q := P) (C := C0/mw) (ρ := ρ)
      (flip_strat hσ) (flip_adapted ha) hQ hP hne.symm (flip_netBand hσ hP hQ hb) hn h C1
      (fun i s => ?_) (fun i s => ?_)
    · rw [joint_flip]; exact decQ i s
    · rw [joint_flip]; exact decP i s
  · exact upper_side hσ ha hP hQ hne hb hn h C1 decP decQ

/-! ## The complete network -/

/-- Everybody observes everybody. -/
abbrev complete (n : ℕ) : Fin n → Fin n → Prop := fun _ _ => True

lemma complete_adapted (σ : Strat X n) : Adapted (complete n) σ := by
  intro i h h' ξ b A
  have : h = h' := by
    unfold Agree at A
    induction A with
    | nil => rfl
    | cons s _ ih => rw [ih, funext fun j => s j (Or.inr trivial)]
  rw [this]

lemma fib_complete (i : Fin n) (h : Hist n) : fib (complete n) i h = {h} := by
  ext g
  rw [mem_fib, mem_singleton]
  refine ⟨fun A => ?_, fun e => e ▸ Agree.refl _ _⟩
  unfold Agree at A
  induction A with
  | nil => rfl
  | cons s _ ih => rw [ih, funext fun j => s j (Or.inr trivial)]

lemma complete_band (hσ : IsStrat σ) (hP : Law P) {K : ℝ} (hb : NetBand σ (complete n) P Q K)
    (hQ : Law Q) : Band σ P Q K := by
  intro i h z f hp hw
  have e : ∀ μ : X → ℝ, others σ (complete n) μ i h = ∏ j ∈ univ.erase i, cell σ μ j h := by
    intro μ; unfold others; rw [fib_complete, sum_singleton]
  have hq : ∀ j, 0 < cell σ Q j h := fun j => (cell_pos_iff hσ hP.pos hQ.pos j h).1 (hp j)
  have ho : 0 < others σ (complete n) P i h := by rw [e]; exact prod_pos fun j _ => hp j
  have s : log (others σ (complete n) P i h) - log (others σ (complete n) Q i h)
      = ∑ j ∈ univ.erase i, B σ P Q j h := by
    rw [e, e, log_prod (fun j _ => (hp j).ne'), log_prod (fun j _ => (hq j).ne'),
      ← sum_sub_distrib]
    rfl
  have := hb i h z (List.ofFn f) (by simp) hw ho
  rwa [s] at this

/-- The public overlap at date `s+2` is positive and is a lower bound for every investor's
error at date `s+1`, on every network. -/
lemma overlap_le_err (hσ : IsStrat σ) (hP : Law P) (hQ : Law Q) {w : ℝ} (hw : 0 < w)
    (hw' : w < 1) (i : Fin n) (s : ℕ) :
    0 < ∑ h ∈ H n (s+1), M σ P Q h ∧
      min w (1-w) * ∑ h ∈ H n (s+1), M σ P Q h ≤ err σ P Q w i s := by
  set mw := min w (1-w) with hmw
  have mw0 : 0 < mw := lt_min hw (by linarith)
  have h0P := fun z => (hP.pos z).le
  have h0Q := fun z => (hQ.pos z).le
  set S := ∑ h ∈ H n (s+1), M σ P Q h with hS
  have S0 : 0 < S := by
    have : ∑ h ∈ H n (s+1), pr σ P h = 1 := pr_sum hσ hP.sum_one _
    obtain ⟨h, hh, pos⟩ := exists_lt_of_sum_lt (s := H n (s+1)) (f := fun _ => (0:ℝ))
      (g := fun h => pr σ P h) (by rw [sum_const_zero, this]; exact one_pos)
    have cp : ∀ k, 0 < cell σ P k h := fun k =>
      lt_of_le_of_ne (cell_nonneg hσ h0P k h) (Ne.symm (prod_ne_zero_iff.1 pos.ne' k (mem_univ _)))
    have : 0 < pr σ Q h := prod_pos fun k _ => (cell_pos_iff hσ hP.pos hQ.pos k h).1 (cp k)
    exact sum_pos' (fun h _ => M_nonneg hσ hP hQ h) ⟨h, hh, lt_min pos this⟩
  have lower : mw * S ≤ err σ P Q w i s := by
    have a : S ≤ ∑ h ∈ H n s, joint σ P i h false + ∑ h ∈ H n s, joint σ Q i h true := by
      rw [hS, sum_H_succ, ← sum_add_distrib]
      refine sum_le_sum fun h _ => ?_
      rw [joint_eq hσ hP.sum_one, joint_eq hσ hQ.sum_one, ← sum_add_distrib]
      refine sum_le_sum fun a _ => ?_
      unfold M
      cases a i <;> simp [min_le_left, min_le_right]
    have b := mul_le_mul_of_nonneg_left a mw0.le
    have x : 0 ≤ ∑ h ∈ H n s, joint σ P i h false :=
      sum_nonneg fun h _ => joint_nonneg hσ h0P _ _ _
    have y : 0 ≤ ∑ h ∈ H n s, joint σ Q i h true :=
      sum_nonneg fun h _ => joint_nonneg hσ h0Q _ _ _
    have c1 := mul_le_mul_of_nonneg_right (min_le_left w (1-w)) x
    have c2 := mul_le_mul_of_nonneg_right (min_le_right w (1-w)) y
    unfold err
    linarith
  exact ⟨S0, lower⟩

lemma err_pos (hσ : IsStrat σ) (hP : Law P) (hQ : Law Q) {w : ℝ} (hw : 0 < w)
    (hw' : w < 1) (i : Fin n) (s : ℕ) : 0 < err σ P Q w i s :=
  have h := overlap_le_err hσ hP hQ hw hw' i s
  (mul_pos (lt_min hw (by linarith)) h.1).trans_le h.2

/-- Public overlap and investors' errors bound each other, so all rates coincide
(the paper's display (49)). -/
lemma sandwich (hσ : IsStrat σ) (hP : Law P) (hQ : Law Q) {K w : ℝ} (hb : Band σ P Q K)
    (hK : 0 ≤ K) (hw : 0 < w) (hw' : w < 1) (i j : Fin n) (s : ℕ) :
    err σ P Q w j (s+1) ≤ exp K / min w (1-w) * err σ P Q w i s := by
  set mw := min w (1-w) with hmw
  have mw0 : 0 < mw := lt_min hw (by linarith)
  obtain ⟨_, lower⟩ := overlap_le_err hσ hP hQ hw hw' i s
  rw [← hmw] at lower
  set S := ∑ h ∈ H n (s+1), M σ P Q h with hS
  have upper : err σ P Q w j (s+1) ≤ exp K * S := by
    have h1 : ∑ h ∈ H n (s+1), joint σ P j h false ≤ exp K * S := by
      rw [hS, mul_sum]; exact sum_le_sum fun h _ => (joint_le_M hσ hP hQ hK hb j h).1
    have h2 : ∑ h ∈ H n (s+1), joint σ Q j h true ≤ exp K * S := by
      rw [hS, mul_sum]; exact sum_le_sum fun h _ => (joint_le_M hσ hP hQ hK hb j h).2
    have a := mul_le_mul_of_nonneg_left h1 hw.le
    have b := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hw'.le)
    unfold err
    linarith
  refine upper.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ mw0, mul_assoc, mul_comm S]
  exact mul_le_mul_of_nonneg_left lower (exp_pos K).le

lemma rate_le_of_not_decays {w ρ : ℝ} {i : Fin n} (hρ : 0 ≤ ρ)
    (pos : ∀ s, 0 < err σ P Q w i s) (le1 : ∀ s, err σ P Q w i s ≤ 1)
    (nd : ¬ Decays σ P Q w i ρ) :
    (∃ᶠ s : ℕ in Filter.atTop, -log (err σ P Q w i s) / ((s:ℝ)+1) ≤ ρ) ∧
      rate σ P Q w i ≤ ρ := by
  have fr : ∃ᶠ s : ℕ in Filter.atTop, -log (err σ P Q w i s) / ((s:ℝ)+1) ≤ ρ := by
    by_contra h
    rw [Filter.not_frequently, Filter.eventually_atTop] at h
    obtain ⟨N, hN⟩ := h
    refine nd ⟨1 + ∑ s ∈ range N, err σ P Q w i s * exp (ρ * ((s:ℝ)+1)), fun s => ?_⟩
    have nn : ∀ s ∈ range N, 0 ≤ err σ P Q w i s * exp (ρ * ((s:ℝ)+1)) :=
      fun s _ => mul_nonneg (pos s).le (exp_pos _).le
    have back : err σ P Q w i s
        = (err σ P Q w i s * exp (ρ * ((s:ℝ)+1))) * exp (-(ρ * ((s:ℝ)+1))) := by
      rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    conv_lhs => rw [back]
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    by_cases hs : s < N
    · have := single_le_sum nn (mem_range.2 hs)
      linarith
    · have h1 := not_le.1 (hN s (not_lt.1 hs))
      rw [lt_div_iff₀ (by positivity)] at h1
      have h2 : err σ P Q w i s * exp (ρ * ((s:ℝ)+1)) ≤ 1 := by
        conv_lhs => rw [← exp_log (pos s)]
        rw [← exp_add]
        exact exp_le_one_iff.2 (by linarith)
      linarith [sum_nonneg nn]
  refine ⟨fr, Filter.liminf_le_of_frequently_le fr ?_⟩
  refine Filter.isBoundedUnder_of ⟨0, fun s => ?_⟩
  exact div_nonneg (neg_nonneg.2 (log_nonpos (pos s).le (le1 s))) (by positivity)

lemma err_le_one (hσ : IsStrat σ) (hP : Law P) (hQ : Law Q) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    (i : Fin n) (s : ℕ) : err σ P Q w i s ≤ 1 := by
  have a := mul_le_mul_of_nonneg_left (sum_joint_le_one hσ hP i false s) hw
  have b := mul_le_mul_of_nonneg_left (sum_joint_le_one hσ hQ i true s) (sub_nonneg.2 hw')
  unfold err; linarith

lemma Γ_nonneg (hP : Law P) (hQ : Law Q) (hn : 2 ≤ n) : 0 ≤ Γ P Q n := by
  have key : ∀ A B : X → ℝ, Law A → Law B → 0 ≤ side A B n := by
    intro A B hA hB
    obtain ⟨_, _, _, _, hmax⟩ := side_max hA hB hn
    have := hmax 0 le_rfl zero_le_one
    rwa [c_zero hA, mul_zero, zero_div] at this
  exact le_min (key _ _ hP hQ) (key _ _ hQ hP)

lemma Γ_below (hP : Law P) (hQ : Law Q) (hn : 2 ≤ n) : Below P Q n (Γ P Q n) := by
  refine ⟨Γ_nonneg hP hQ hn, ?_, ?_⟩
  · obtain ⟨u, a, b, e, _⟩ := side_max hP hQ hn
    exact ⟨u, a, b, (min_le_left _ _).trans e.le⟩
  · obtain ⟨u, a, b, e, _⟩ := side_max hQ hP hn
    refine ⟨u, a, b, (min_le_right _ _).trans (e.le.trans_eq ?_)⟩
    have s : c Q P u = c P Q (1-u) := by
      unfold c tilt
      congr 2
      refine sum_congr rfl fun z _ => ?_
      rw [sub_sub_cancel, mul_comm]
    rw [s]

variable {w δ : ℝ}

/-- **No network does better than `Γ`.** In every Nash equilibrium on every network some
investor learns at rate at most `Γ`. -/
theorem frontier_network (hσ : IsStrat σ) (ha : Adapted obs σ) (hP : Law P) (hQ : Law Q)
    (hne : P ≠ Q) (hn : 2 ≤ n) (hw : 0 < w) (hw' : w < 1) (hδ : 0 < δ) (hδ' : δ < 1)
    (hN : IsNash σ obs P Q w δ) : ∃ i, rate σ P Q w i ≤ Γ P Q n := by
  have pos : ∀ i s, 0 < err σ P Q w i s := fun i s => err_pos hσ hP hQ hw hw' i s
  have hb := nash_netBand hσ ha hP hQ hw hw' hδ hδ' hN
  have G0 := Γ_nonneg (n := n) hP hQ hn
  have one : ∃ i, ∀ ρ, Γ P Q n < ρ → ¬ Decays σ P Q w i ρ := by
    by_contra h
    push Not at h
    choose ρ h1 h2 using h
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨i0, _, hmin⟩ := exists_min_image univ ρ univ_nonempty
    refine not_all_decay hσ ha hP hQ hne hb hn hw hw' (h1 i0) fun i => ?_
    obtain ⟨C, hC⟩ := h2 i
    refine ⟨max C 0, fun s => (hC s).trans ?_⟩
    refine mul_le_mul (le_max_left _ _) (exp_le_exp.2 ?_) (exp_pos _).le (le_max_right _ _)
    have := mul_le_mul_of_nonneg_right (hmin i (mem_univ _)) (show (0:ℝ) ≤ s+1 by positivity)
    linarith
  obtain ⟨i, hi⟩ := one
  refine ⟨i, le_of_forall_gt_imp_ge_of_dense fun ρ hρ => ?_⟩
  exact (rate_le_of_not_decays (G0.trans hρ.le) (pos i)
    (fun s => err_le_one hσ hP hQ hw.le hw'.le i s) (hi ρ hρ)).2

/-- **The complete network attains `Γ`, investor by investor.** -/
theorem frontier_complete (hσ : IsStrat σ) (hP : Law P) (hQ : Law Q) (hne : P ≠ Q) (hn : 2 ≤ n)
    (hw : 0 < w) (hw' : w < 1) (hδ : 0 < δ) (hδ' : δ < 1)
    (hN : IsNash σ (complete n) P Q w δ) (i : Fin n) : rate σ P Q w i = Γ P Q n := by
  have ha := complete_adapted σ
  have hbn := nash_netBand hσ ha hP hQ hw hw' hδ hδ' hN
  have hK := bandK_nonneg (w := w) hδ hδ'
  have hb := complete_band hσ hP hbn hQ
  have G0 := Γ_nonneg (n := n) hP hQ hn
  have pos : ∀ k s, 0 < err σ P Q w k s :=
    fun k s => err_pos hσ hP hQ hw hw' k s
  have le1 := err_le_one (n := n) hσ hP hQ hw.le hw'.le
  have nd : ∀ ρ, Γ P Q n < ρ → ¬ Decays σ P Q w i ρ := by
    intro ρ hρ ⟨C, hC⟩
    refine not_all_decay hσ ha hP hQ hne hbn hn hw hw' hρ fun j => ?_
    obtain ⟨A, hA, A0⟩ : ∃ A : ℝ, A = exp (bandK w δ) / min w (1-w) ∧ 0 ≤ A :=
      ⟨_, rfl, div_nonneg (exp_pos _).le (le_min hw.le (by linarith))⟩
    refine ⟨max (A * C * exp ρ) (exp ρ), fun s => ?_⟩
    cases s with
    | zero =>
      refine (le1 j 0).trans ?_
      have : 1 = exp ρ * exp (-(ρ * (((0:ℕ):ℝ)+1))) := by
        rw [← exp_add]; simp
      exact this.le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
    | succ s =>
      have h1 : err σ P Q w j (s+1) ≤ A * err σ P Q w i s :=
        by rw [hA]; exact sandwich (w := w) (K := bandK w δ) hσ hP hQ hb hK hw hw' i j s
      have h2 := mul_le_mul_of_nonneg_left (hC s) A0
      have C0 : 0 ≤ C := by
        have := (pos i 0).le.trans (hC 0)
        exact nonneg_of_mul_nonneg_left this (exp_pos _)
      have AC : 0 ≤ A * C := mul_nonneg A0 C0
      refine h1.trans (h2.trans ?_)
      have e : exp (-(ρ * ((s:ℝ)+1))) = exp ρ * exp (-(ρ * (((s+1 : ℕ):ℝ)+1))) := by
        rw [← exp_add]; congr 1; push_cast; ring
      rw [e, show ∀ E : ℝ, A * (C * (exp ρ * E)) = (A * C * exp ρ) * E from fun E => by ring]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le
  have up : rate σ P Q w i ≤ Γ P Q n :=
    le_of_forall_gt_imp_ge_of_dense fun ρ hρ =>
      (rate_le_of_not_decays (G0.trans hρ.le) (pos i) (le1 i) (nd ρ hρ)).2
  refine le_antisymm up (le_of_forall_lt_imp_le_of_dense fun a ha' => ?_)
  set ε := (Γ P Q n - a) / 2 with hε
  have ε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨C, hC⟩ := error_bound hσ hP hQ (w := w) hb hK hn (Γ_below hP hQ hn) hw.le hw'.le ε ε0
  have cob : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun s : ℕ => -log (err σ P Q w i s) / ((s:ℝ)+1)) :=
    Filter.IsCoboundedUnder.of_frequently_le
      (rate_le_of_not_decays (ρ := Γ P Q n + 1) (by linarith) (pos i) (le1 i)
        (nd _ (lt_add_one _))).1
  refine Filter.le_liminf_of_le cob ?_
  have C0 : 0 < C := pos_of_mul_pos_left ((pos i 0).trans_le (hC i 0)) (exp_pos _).le
  have big : ∀ᶠ s : ℕ in Filter.atTop, log C + Γ P Q n ≤ ε * (s:ℝ) := by
    have : Filter.Tendsto (fun s : ℕ => ε * (s:ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop ε0 tendsto_natCast_atTop_atTop
    exact this.eventually_ge_atTop _
  filter_upwards [big] with s hs
  rw [le_div_iff₀ (by positivity)]
  have l := log_le_log (pos i s) (hC i s)
  rw [log_mul C0.ne' (exp_pos _).ne', log_exp] at l
  have e1 : a = Γ P Q n - 2 * ε := by rw [hε]; ring
  rw [e1]
  nlinarith

/-- **The learning frontier with asymmetric signals.** `Γ` bounds the slowest investor on
every network and is every investor's rate on the complete network. -/
theorem frontier (hP : Law P) (hQ : Law Q) (hne : P ≠ Q) (hn : 2 ≤ n) (hw : 0 < w)
    (hw' : w < 1) (hδ : 0 < δ) (hδ' : δ < 1) :
    (∀ (obs : Fin n → Fin n → Prop) (σ : Strat X n), IsStrat σ → Adapted obs σ →
      IsNash σ obs P Q w δ → ∃ i, rate σ P Q w i ≤ Γ P Q n) ∧
    (∀ σ : Strat X n, IsStrat σ → IsNash σ (complete n) P Q w δ →
      ∀ i, rate σ P Q w i = Γ P Q n) :=
  ⟨fun _ _ hσ ha hN => frontier_network hσ ha hP hQ hne hn hw hw' hδ hδ' hN,
    fun σ hσ hN i => frontier_complete hσ hP hQ hne hn hw hw' hδ hδ' hN i⟩

end AsymRate

#print axioms AsymRate.frontier
#print axioms AsymRate.nash_netBand
#print axioms AsymRate.not_all_decay
