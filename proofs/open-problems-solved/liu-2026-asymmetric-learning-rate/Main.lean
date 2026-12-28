import Mathlib

/-!
# The learning rate with asymmetric signals (Liu, arXiv:2612.00118, "Future work")

`n` investors, a finite signal alphabet `X`, signal laws `P` (state +) and `Q` (state -),
complete disclosure network, arbitrary behavioural strategies `σ` with private randomisation.
The only thing assumed about equilibrium is the posterior support band `Band`
(Lemma 1 of the paper; the prior log odds are absorbed into `K`).

`error_bound` : every investor's error is at most `C * exp (-(G - ε) s)` for every `G` with
`G ≤ n c(u) / (1 + (n-1) u)` and `G ≤ n c(1-v) / (1 + (n-1) v)`.
`upper_scalar` : the last step of the upper bound, with its probabilistic inputs as hypotheses.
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

/-! ## Upper bound: the last step -/

/-- The paper's Section 5.5 for a general persistence cost `J`. Hypotheses, investor by investor:
`persist` (survival of a random walk above a line of slope `ν`), `outside` (an outside observer
learns at rate at least `ρ`), `social` (others' evidence is at most their wrong-state cost). -/
theorem upper_scalar (n : ℕ) (J : ℝ → ℝ) (hJ : Antitone J) (hg : Monotone fun a => a + J a)
    (β ρ : ℝ) (hβ : β = ((n:ℝ)-1) * J β) (p ν : Fin n → ℝ) (hn : 0 < n)
    (persist : ∀ i, p i ≤ J (ν i))
    (outside : ∀ i, ρ ≤ p i + ν i)
    (social : ∀ i, ν i ≤ ∑ j, p j - p i) : ρ ≤ n * J β := by
  by_contra hcon
  push Not at hcon
  have hgβ : β + J β = n * J β := by linear_combination hβ
  have hν : ∀ i, β < ν i := by
    intro i
    by_contra h
    push Not at h
    have h1 : ν i + J (ν i) ≤ β + J β := hg h
    linarith [persist i, outside i]
  have hsum : ∑ j, p j ≤ n * J β := by
    refine (sum_le_sum fun i (_ : i ∈ univ) => (persist i).trans (hJ (hν i).le)).trans_eq ?_
    simp
  have i : Fin n := ⟨0, hn⟩
  linarith [outside i, social i]

end AsymRate

#print axioms AsymRate.error_bound
#print axioms AsymRate.upper_scalar
