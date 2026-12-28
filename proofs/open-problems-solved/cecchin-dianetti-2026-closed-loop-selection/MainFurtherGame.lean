import Mathlib

/-! Formalisation of the proof in PROOF-FURTHER-GAME.md.
The main statement is `ShortProof.main_theorem` at the end of the file. -/

/-! ### Part 1 -/
section

set_option linter.all false

namespace ShortProof

open Set Real MeasureTheory
open scoped NNReal ContDiff Topology

/-! ## Data (section 1) -/

/-- alpha = 2 -/
def α : ℝ := 2
/-- eps = 1/5 -/
noncomputable def eps : ℝ := 1/5
/-- the horizon T = 4/5 -/
noncomputable def T : ℝ := 4/5
/-- theta = 3/20 -/
noncomputable def θ : ℝ := 3/20
/-- n1 = 97/100 -/
noncomputable def n1 : ℝ := 97/100
/-- J = (alpha - eps)/2 = 0.9 -/
noncomputable def J : ℝ := (α - eps)/2

/-- y1(tau) = alpha/(1 + alpha tau/2) -/
noncomputable def y1 (τ : ℝ) : ℝ := α / (1 + α*τ/2)
/-- y0(tau) = eps/(1 + eps tau/2) -/
noncomputable def y0 (τ : ℝ) : ℝ := eps / (1 + eps*τ/2)
/-- D = y1 - y0 -/
noncomputable def D (τ : ℝ) : ℝ := y1 τ - y0 τ
/-- x_p(tau) = theta (1 + alpha tau/2)(1 + eps tau/2) -/
noncomputable def xp (τ : ℝ) : ℝ := θ * (1 + α*τ/2) * (1 + eps*τ/2)

/-- The ramp lambda: smooth, nonincreasing, 1 on (-inf,-1], 0 on [0,inf), lambda(s)+lambda(-1-s)=1. -/
structure Ramp where
  lam : ℝ → ℝ
  smooth : ContDiff ℝ ∞ lam
  anti : Antitone lam
  one : ∀ s ≤ -1, lam s = 1
  zero : ∀ s, 0 ≤ s → lam s = 0
  symm : ∀ s, lam s + lam (-1 - s) = 1

/-- Such a ramp exists. -/
noncomputable def Ramp.std : Ramp where
  lam s := Real.smoothTransition (-s)
  smooth := Real.smoothTransition.contDiff.comp contDiff_neg
  anti a b h := Real.smoothTransition.monotone (neg_le_neg h)
  one s hs := Real.smoothTransition.one_of_one_le (by linarith)
  zero s hs := Real.smoothTransition.zero_of_nonpos (by linarith)
  symm s := by
    have key : ∀ x : ℝ, Real.smoothTransition x + Real.smoothTransition (1 - x) = 1 := by
      intro x
      have h := (Real.smoothTransition.pos_denom x).ne'
      have e : (1 : ℝ) - (1 - x) = x := by ring
      unfold Real.smoothTransition
      rw [e, add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), ← add_div, div_self h]
    have := key (-s)
    have e : -(-1 - s) = 1 - -s := by ring
    rw [e]; exact this

lemma Ramp.nonneg (R : Ramp) (s : ℝ) : 0 ≤ R.lam s := by
  have h := R.anti (le_max_left s 0)
  rwa [R.zero _ (le_max_right s 0)] at h

lemma Ramp.le_one (R : Ramp) (s : ℝ) : R.lam s ≤ 1 := by
  have h := R.anti (min_le_left s (-1))
  rwa [R.one _ (min_le_right s (-1))] at h

/-- L1 = max |lambda'|: the ramp is Lipschitz. -/
lemma Ramp.lipschitz (R : Ramp) : ∃ L : ℝ≥0, LipschitzWith L R.lam := by
  have hd : Continuous (deriv R.lam) := R.smooth.continuous_deriv (by exact_mod_cast le_top)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 0)).exists_bound_of_continuousOn hd.continuousOn
  refine ⟨C.toNNReal, lipschitzWith_of_nnnorm_deriv_le
    (R.smooth.differentiable (by simp)) (fun x => ?_)⟩
  have hb : ‖deriv R.lam x‖ ≤ max C 0 := by
    by_cases hx : x ∈ Icc (-1:ℝ) 0
    · exact (hC x hx).trans (le_max_left _ _)
    · have : deriv R.lam x = 0 := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with hx | hx
        · have : R.lam =ᶠ[𝓝 x] fun _ => 1 := by
            filter_upwards [Iio_mem_nhds hx] with y hy
            exact R.one y hy.le
          rw [this.deriv_eq]; simp
        · have : R.lam =ᶠ[𝓝 x] fun _ => 0 := by
            filter_upwards [Ioi_mem_nhds hx] with y hy
            exact R.zero y hy.le
          rw [this.deriv_eq]; simp
      rw [this, norm_zero]; exact le_max_right _ _
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
  exact hb

/-- g of the comparison game G_w: eps + (alpha-eps) lambda((n-theta)/w). -/
noncomputable def g2 (R : Ramp) (w n : ℝ) : ℝ := eps + (α - eps) * R.lam ((n - θ)/w)

/-- g of the game Gamma. -/
noncomputable def gfull (R : Ramp) (w n : ℝ) : ℝ :=
  g2 R w n + (eps + α) * (R.lam ((n - n1 - 1/100)/(1/100)) - 1)

/-- The reward f(m) = g((1-m)/2)/2. -/
noncomputable def reward (R : Ramp) (w m : ℝ) : ℝ := gfull R w ((1 - m)/2) / 2

/-! ## Comparison tools -/

lemma le_zero_of_deriv {a b C : ℝ} {v v' : ℝ → ℝ}
    (hv : ∀ t ∈ Icc a b, HasDerivWithinAt v (v' t) (Icc a b) t)
    (h0 : v a ≤ 0) (h : ∀ t ∈ Icc a b, 0 < v t → v' t ≤ C * v t) :
    ∀ t ∈ Icc a b, v t ≤ 0 := by
  intro t ht
  set u : ℝ → ℝ := fun s => v s * exp (-C*s) with hu
  set u' : ℝ → ℝ := fun s => (v' s - C * v s) * exp (-C*s) with hu'
  have hud : ∀ s ∈ Icc a b, HasDerivWithinAt u (u' s) (Icc a b) s := by
    intro s hs
    have he : HasDerivAt (fun s => exp (-C*s)) (exp (-C*s) * (-C)) s := by
      have := ((hasDerivAt_id s).const_mul (-C)).exp
      simpa using this
    have := (hv s hs).mul he.hasDerivWithinAt
    refine this.congr_deriv ?_
    simp only [hu']; ring
  have key : ∀ δ > 0, u t ≤ δ * (t - a + 1) := by
    intro δ hδ
    refine image_le_of_deriv_right_lt_deriv_boundary' (f := u) (f' := u') (a := a) (b := b)
      (B := fun s => δ * (s - a + 1)) (B' := fun _ => δ)
      (fun s hs => (hud s hs).continuousWithinAt) ?_ ?_ (by fun_prop) ?_ ?_ ht
    · intro s hs
      exact (hud s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
    · have : u a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 (exp_pos _).le
      nlinarith
    · intro s hs
      have := (((hasDerivAt_id s).sub_const a).add_const 1).const_mul δ
      simpa using this.hasDerivWithinAt
    · intro s hs hsB
      have h1 : 0 < δ * (s - a + 1) := mul_pos hδ (by linarith [hs.1])
      have h2 : 0 < v s := by
        have : 0 < v s * exp (-C*s) := by rw [show v s * exp (-C*s) = u s from rfl, hsB]; exact h1
        exact pos_of_mul_pos_left this (exp_pos _).le
      have h3 := h s (Ico_subset_Icc_self hs) h2
      have : u' s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_pos _).le
      linarith
  have hu0 : u t ≤ 0 := by
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    have hpos : 0 < t - a + 1 := by linarith [ht.1]
    have := key (ε/(t - a + 1)) (div_pos hε hpos)
    rw [div_mul_cancel₀ _ hpos.ne'] at this
    linarith
  exact nonpos_of_mul_nonpos_left hu0 (exp_pos _)

lemma hasDerivAt_posSq (x : ℝ) : HasDerivAt (fun y : ℝ => (max y 0)^2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have : (fun y : ℝ => (max y 0)^2) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with y hy
      simp [max_eq_right (le_of_lt (mem_Iio.1 hy))]
    rw [max_eq_right h.le, mul_zero]
    exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq this
  · subst h
    rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, smul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    have h1 : (fun y : ℝ => (max y 0)^2) =O[𝓝 0] fun y => y^2 := by
      refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun y => ?_)
      rw [one_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
      rcases le_total y 0 with hy | hy
      · rw [max_eq_right hy]; nlinarith
      · rw [max_eq_left hy]
    exact h1.trans_isLittleO (Asymptotics.isLittleO_pow_id (by norm_num))
  · have : (fun y : ℝ => (max y 0)^2) =ᶠ[𝓝 x] fun y => y^2 := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      simp [max_eq_left (le_of_lt (mem_Ioi.1 hy))]
    rw [max_eq_left h.le]
    exact (by simpa using hasDerivAt_pow 2 x : HasDerivAt (fun y : ℝ => y^2) (2*x) x).congr_of_eventuallyEq this

/-- Maximum principle for a finite coupled system, in integrated (square) form. -/
lemma vector_le_zero {ι : Type*} [Fintype ι] {a b K : ℝ} {v v' : ι → ℝ → ℝ}
    (hv : ∀ i, ∀ t ∈ Icc a b, HasDerivWithinAt (v i) (v' i t) (Icc a b) t)
    (h0 : ∀ i, v i a ≤ 0)
    (h : ∀ t ∈ Icc a b, ∑ i, max (v i t) 0 * v' i t ≤ K * ∑ i, (max (v i t) 0)^2) :
    ∀ i, ∀ t ∈ Icc a b, v i t ≤ 0 := by
  have hΦ : ∀ t ∈ Icc a b, ∑ i, (max (v i t) 0)^2 ≤ 0 := by
    refine le_zero_of_deriv (C := 2*K) (v := fun t => ∑ i, (max (v i t) 0)^2)
      (v' := fun t => ∑ i, 2 * max (v i t) 0 * v' i t) (fun t ht => ?_) ?_ (fun t ht _ => ?_)
    · exact HasDerivWithinAt.fun_sum (fun i _ => (hasDerivAt_posSq _).comp_hasDerivWithinAt t (hv i t ht))
    · exact le_of_eq (Finset.sum_eq_zero fun i _ => by simp [max_eq_right (h0 i)])
    · have := h t ht
      have e : ∑ i, 2 * max (v i t) 0 * v' i t = 2 * ∑ i, max (v i t) 0 * v' i t := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [e]; linarith
  intro i t ht
  have h1 : (max (v i t) 0)^2 ≤ 0 :=
    (Finset.single_le_sum (f := fun i => (max (v i t) 0)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans (hΦ t ht)
  have h2 : max (v i t) 0 = 0 := by
    have := le_antisymm h1 (sq_nonneg _)
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  exact (le_max_left _ _).trans h2.le

/-- Solution of u' = -a u + b. -/
noncomputable def linSol (a b : ℝ → ℝ) (t0 u0 t : ℝ) : ℝ :=
  exp (-(∫ s in t0..t, a s)) * (u0 + ∫ s in t0..t, exp (∫ r in t0..s, a r) * b s)

lemma linSol_init (a b : ℝ → ℝ) (t0 u0 : ℝ) : linSol a b t0 u0 t0 = u0 := by simp [linSol]

lemma linSol_deriv {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) (t0 u0 t : ℝ) :
    HasDerivAt (linSol a b t0 u0) (-(a t) * linSol a b t0 u0 t + b t) t := by
  have hA : ∀ s, HasDerivAt (fun s => ∫ r in t0..s, a r) (a s) s := fun s =>
    (ha.integral_hasStrictDerivAt t0 s).hasDerivAt
  have hAc : Continuous (fun s => ∫ r in t0..s, a r) :=
    continuous_iff_continuousAt.2 fun s => (hA s).continuousAt
  have hf : Continuous (fun s => exp (∫ r in t0..s, a r) * b s) := (continuous_exp.comp hAc).mul hb
  have hB := (hf.integral_hasStrictDerivAt t0 t).hasDerivAt
  have := ((hA t).neg.exp).mul (hB.const_add u0)
  refine this.congr_deriv ?_
  have e : exp (-∫ r in t0..t, a r) * exp (∫ r in t0..t, a r) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  simp only [Pi.neg_apply, linSol]
  linear_combination (b t) * e

/-- Global existence for a bounded, globally Lipschitz right side. -/
lemma exists_ode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → E) (K C : ℝ≥0) (hlip : ∀ t, LipschitzWith K (f t))
    (hcont : ∀ x, Continuous (f · x)) (hb : ∀ t x, ‖f t x‖ ≤ C) (x0 : E) {S : ℝ} (hS : 0 ≤ S) :
    ∃ u : ℝ → E, u 0 = x0 ∧ ∀ t ∈ Icc 0 S, HasDerivWithinAt u (f t (u t)) (Icc 0 S) t := by
  have h : IsPicardLindelof f (tmin := 0) (tmax := S) ⟨0, le_rfl, hS⟩ x0 (C * S.toNNReal) 0 C K := by
    refine ⟨fun t _ => (hlip t).lipschitzOnWith, fun x _ => (hcont x).continuousOn,
      fun t _ x _ => hb t x, ?_⟩
    simp [Real.coe_toNNReal _ hS, max_eq_left hS]
  exact IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀ h

/-- Continuity induction. -/
lemma cont_induction {S η : ℝ} {m : ℝ → ℝ} (hm : ContinuousOn m (Icc 0 S)) (h0 : m 0 < η)
    (h : ∀ s ∈ Icc 0 S, (∀ t ∈ Icc 0 s, m t ≤ η) → m s < η) : ∀ t ∈ Icc 0 S, m t ≤ η := by
  by_contra hc
  push Not at hc
  obtain ⟨t1, ht1, hlt⟩ := hc
  set A := Icc 0 S ∩ m ⁻¹' Ici η with hA
  have hAc : IsClosed A := hm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hAn : A.Nonempty := ⟨t1, ht1, hlt.le⟩
  have hAb : BddBelow A := ⟨0, fun x hx => hx.1.1⟩
  have hmem : sInf A ∈ A := hAc.csInf_mem hAn hAb
  set s := sInf A with hs
  have hs0 : 0 < s := by
    rcases hmem.1.1.lt_or_eq with h1 | h1
    · exact h1
    · have := hmem.2; rw [← h1] at this; exact absurd (mem_Ici.1 this) (not_le.2 h0)
  have hbelow : ∀ t ∈ Ico 0 s, m t < η := by
    intro t ht
    by_contra hge
    have : t ∈ A := ⟨⟨ht.1, ht.2.le.trans hmem.1.2⟩, not_lt.1 hge⟩
    exact absurd (csInf_le hAb this) (not_le.2 ht.2)
  have hle : ∀ t ∈ Icc 0 s, m t ≤ η := by
    intro t ht
    rcases ht.2.lt_or_eq with h1 | h1
    · exact (hbelow t ⟨ht.1, h1⟩).le
    · have hcl : t ∈ closure (Ico 0 s) := by rw [closure_Ico hs0.ne]; exact ht
      have hsub : Ico 0 s ⊆ Icc 0 S := fun x hx => ⟨hx.1, hx.2.le.trans hmem.1.2⟩
      have htS : t ∈ Icc 0 S := ⟨ht.1, ht.2.trans hmem.1.2⟩
      have hc := (hm t htS).mono hsub
      have : (𝓝[Ico 0 s] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
      exact le_of_tendsto hc (eventually_nhdsWithin_of_forall fun x hx => (hbelow x hx).le)
  exact absurd (h s hmem.1 hle) (not_lt.2 hmem.2)

/-! ## Section 2: the comparison game G_w -/

/-- A solution on [0,T] of the V, W system of the comparison game G_w with M = N-1 others. -/
structure GSol (R : Ramp) (w : ℝ) (M : ℕ) where
  V : ℕ → ℝ → ℝ
  W : ℕ → ℝ → ℝ
  hV : ∀ k ≤ M, ∀ τ ∈ Icc 0 T, HasDerivWithinAt (V k)
    (-(k:ℝ) * max (W (k-1) τ - V (k-1) τ) 0 * (V k τ - V (k-1) τ)) (Icc 0 T) τ
  hW : ∀ k ≤ M, ∀ τ ∈ Icc 0 T, HasDerivWithinAt (W k)
    (-(max (W k τ - V k τ) 0)^2/2 - (k:ℝ) * max (W k τ - V k τ) 0 * (W k τ - W (k-1) τ))
    (Icc 0 T) τ
  V0 : ∀ k ≤ M, V k 0 = -(g2 R w (k/M))/2
  W0 : ∀ k ≤ M, W k 0 = g2 R w (k/M)/2

variable {R : Ramp} {w : ℝ} {M : ℕ}

def GSol.Z (s : GSol R w M) (k : ℕ) (τ : ℝ) : ℝ := s.W k τ - s.V k τ
def GSol.E (s : GSol R w M) (k : ℕ) (τ : ℝ) : ℝ := s.V k τ - s.V (k-1) τ

lemma T_pos : 0 < T := by unfold T; norm_num

lemma one_add_pos {τ : ℝ} (h : 0 ≤ τ) : 0 < 1 + α*τ/2 ∧ 0 < 1 + eps*τ/2 := by
  unfold α eps; constructor <;> nlinarith

lemma y0_hasDerivAt {τ : ℝ} (h : 0 ≤ τ) : HasDerivAt y0 (-(y0 τ)^2/2) τ := by
  have hp := (one_add_pos h).2.ne'
  have hd : HasDerivAt (fun τ => 1 + eps*τ/2) (eps/2) τ := by
    simpa using (((hasDerivAt_id τ).const_mul eps).div_const 2).const_add 1
  refine ((hasDerivAt_const τ eps).div hd hp).congr_deriv ?_
  unfold y0; field_simp; ring

lemma y1_hasDerivAt {τ : ℝ} (h : 0 ≤ τ) : HasDerivAt y1 (-(y1 τ)^2/2) τ := by
  have hp := (one_add_pos h).1.ne'
  have hd : HasDerivAt (fun τ => 1 + α*τ/2) (α/2) τ := by
    simpa using (((hasDerivAt_id τ).const_mul α).div_const 2).const_add 1
  refine ((hasDerivAt_const τ α).div hd hp).congr_deriv ?_
  unfold y1; field_simp; ring

lemma y0_pos {τ : ℝ} (h : 0 ≤ τ) : 0 < y0 τ :=
  div_pos (by unfold eps; norm_num) (one_add_pos h).2

lemma y0_le {τ : ℝ} (h : 0 ≤ τ) : y0 τ ≤ eps := by
  unfold y0
  rw [div_le_iff₀ (one_add_pos h).2]
  unfold eps; nlinarith

lemma y1_le {τ : ℝ} (h : 0 ≤ τ) : y1 τ ≤ α := by
  unfold y1
  rw [div_le_iff₀ (one_add_pos h).1]
  unfold α; nlinarith

lemma y0_zero : y0 0 = eps := by simp [y0]
lemma y1_zero : y1 0 = α := by simp [y1]

lemma g2_bounds (R : Ramp) (w n : ℝ) : eps ≤ g2 R w n ∧ g2 R w n ≤ α := by
  have h1 := R.nonneg ((n - θ)/w)
  have h2 := R.le_one ((n - θ)/w)
  unfold g2 α eps
  constructor <;> nlinarith

lemma g2_anti (R : Ramp) {w : ℝ} (hw : 0 < w) : Antitone (g2 R w) := by
  intro a b h
  have := R.anti (show (a - θ)/w ≤ (b - θ)/w by gcongr)
  unfold g2 α eps
  nlinarith

variable (s : GSol R w M)

lemma GSol.Z0 {k : ℕ} (hk : k ≤ M) : s.Z k 0 = g2 R w (k/M) := by
  unfold GSol.Z; rw [s.W0 k hk, s.V0 k hk]; ring

lemma GSol.E_nonneg (hw : 0 < w) : ∀ k ≤ M, ∀ τ ∈ Icc 0 T, 0 ≤ s.E k τ := by
  intro k
  induction k with
  | zero => intro _ τ _; simp [GSol.E]
  | succ n ih =>
    intro hk τ hτ
    have hn : n ≤ M := by omega
    have := le_zero_of_deriv (C := 0) (a := 0) (b := T) (v := fun τ => -(s.E (n+1) τ))
      (v' := fun τ => -((-((n+1:ℕ):ℝ) * max (s.Z n τ) 0 * (s.V (n+1) τ - s.V n τ))
          - (-(n:ℝ) * max (s.Z (n-1) τ) 0 * (s.V n τ - s.V (n-1) τ))))
      (fun t ht => ((s.hV (n+1) hk t ht).sub (s.hV n hn t ht)).neg) ?_ ?_ τ hτ
    · simpa using this
    · have hmono := g2_anti R hw (show (n:ℝ)/M ≤ ((n+1:ℕ):ℝ)/M by
        gcongr; exact_mod_cast Nat.le_succ n)
      simp only [GSol.E, Nat.add_sub_cancel]
      rw [s.V0 (n+1) hk, s.V0 n hn]; linarith
    · intro t ht hpos
      have e1 := ih hn t ht
      simp only [GSol.E, Nat.add_sub_cancel] at hpos e1 ⊢
      have h1 : 0 ≤ (n:ℝ) * max (s.Z (n-1) t) 0 * (s.V n t - s.V (n-1) t) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) e1
      have h2 : ((n+1:ℕ):ℝ) * max (s.Z n t) 0 * (s.V (n+1) t - s.V n t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
          (by linarith)
      nlinarith

/-- Right side of the equation of Z_k (before Z^+ = Z is known). -/
noncomputable def GSol.Zd (s : GSol R w M) (k : ℕ) (τ : ℝ) : ℝ :=
  -(max (s.Z k τ) 0)^2/2 + (k:ℝ) * s.E k τ * (max (s.Z (k-1) τ) 0 - max (s.Z k τ) 0)
    + (k:ℝ) * max (s.Z k τ) 0 * (s.Z (k-1) τ - s.Z k τ)

lemma GSol.Z_hasDeriv {k : ℕ} (hk : k ≤ M) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    HasDerivWithinAt (s.Z k) (s.Zd k τ) (Icc 0 T) τ := by
  refine ((s.hW k hk τ hτ).sub (s.hV k hk τ hτ)).congr_deriv ?_
  unfold GSol.Zd GSol.E GSol.Z; ring

/-- Lemma A, bounds: y0 <= Z_k <= y1. -/
lemma GSol.Z_bounds (hw : 0 < w) : ∀ k ≤ M, ∀ τ ∈ Icc 0 T, y0 τ ≤ s.Z k τ ∧ s.Z k τ ≤ y1 τ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk τ hτ
    have prev : ∀ t ∈ Icc 0 T, k ≠ 0 → y0 t ≤ s.Z (k-1) t ∧ s.Z (k-1) t ≤ y1 t :=
      fun t ht h0 => ih (k-1) (by omega) (by omega) t ht
    have g0 := g2_bounds R w (k/M)
    constructor
    · have := le_zero_of_deriv (C := 0) (a := 0) (b := T) (v := fun t => y0 t - s.Z k t)
        (v' := fun t => -(y0 t)^2/2 - s.Zd k t)
        (fun t ht => (y0_hasDerivAt ht.1).hasDerivWithinAt.sub (s.Z_hasDeriv hk ht)) ?_ ?_ τ hτ
      · linarith
      · simp only [y0_zero, s.Z0 hk]; linarith
      · intro t ht hpos
        have hZ : s.Z k t < y0 t := by linarith
        have hy := y0_pos ht.1
        have hm : max (s.Z k t) 0 ≤ y0 t := max_le hZ.le hy.le
        have hm0 : 0 ≤ max (s.Z k t) 0 := le_max_right _ _
        have hsq : (max (s.Z k t) 0)^2 ≤ (y0 t)^2 := pow_le_pow_left₀ hm0 hm 2
        have hrest : 0 ≤ (k:ℝ) * s.E k t * (max (s.Z (k-1) t) 0 - max (s.Z k t) 0)
            + (k:ℝ) * max (s.Z k t) 0 * (s.Z (k-1) t - s.Z k t) := by
          by_cases h0 : k = 0
          · simp [h0]
          · have p := prev t ht h0
            have h1 : y0 t ≤ max (s.Z (k-1) t) 0 := p.1.trans (le_max_left _ _)
            refine add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
              (s.E_nonneg hw k hk t ht)) (by linarith)) (mul_nonneg
              (mul_nonneg (Nat.cast_nonneg _) hm0) (by linarith [p.1]))
        unfold GSol.Zd
        nlinarith
    · have := le_zero_of_deriv (C := 0) (a := 0) (b := T) (v := fun t => s.Z k t - y1 t)
        (v' := fun t => s.Zd k t - (-(y1 t)^2/2))
        (fun t ht => (s.Z_hasDeriv hk ht).sub (y1_hasDerivAt ht.1).hasDerivWithinAt) ?_ ?_ τ hτ
      · linarith
      · simp only [y1_zero, s.Z0 hk]; linarith
      · intro t ht hpos
        have hZ : y1 t < s.Z k t := by linarith
        have hy1 : 0 < y1 t := div_pos (by unfold α; norm_num) (one_add_pos ht.1).1
        have hm : max (s.Z k t) 0 = s.Z k t := max_eq_left (by linarith)
        have hsq : (y1 t)^2 ≤ (s.Z k t)^2 := pow_le_pow_left₀ hy1.le hZ.le 2
        have hrest : (k:ℝ) * s.E k t * (max (s.Z (k-1) t) 0 - max (s.Z k t) 0)
            + (k:ℝ) * max (s.Z k t) 0 * (s.Z (k-1) t - s.Z k t) ≤ 0 := by
          by_cases h0 : k = 0
          · simp [h0]
          · have p := prev t ht h0
            have h1 : max (s.Z (k-1) t) 0 ≤ y1 t := max_le p.2 hy1.le
            refine add_nonpos (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg _)
              (s.E_nonneg hw k hk t ht)) (by linarith)) (mul_nonpos_of_nonneg_of_nonpos
              (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) (by linarith [p.2]))
        unfold GSol.Zd
        nlinarith

lemma GSol.Z_pos (hw : 0 < w) {k : ℕ} (hk : k ≤ M) {τ : ℝ} (hτ : τ ∈ Icc 0 T) : 0 < s.Z k τ :=
  (y0_pos hτ.1).trans_le (s.Z_bounds hw k hk τ hτ).1

/-- Equation (Z). -/
lemma GSol.eqZ (hw : 0 < w) {k : ℕ} (hk : k ≤ M) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    HasDerivWithinAt (s.Z k)
      (-(s.Z k τ)^2/2 + (k:ℝ) * (s.E k τ + s.Z k τ) * (s.Z (k-1) τ - s.Z k τ)) (Icc 0 T) τ := by
  refine (s.Z_hasDeriv hk hτ).congr_deriv ?_
  have h1 := (s.Z_pos hw hk hτ).le
  have h2 := (s.Z_pos hw (show k-1 ≤ M by omega) hτ).le
  unfold GSol.Zd
  rw [max_eq_left h1, max_eq_left h2]; ring

/-- Lemma A, monotonicity: F_k >= 0. -/
lemma GSol.F_nonneg (hw : 0 < w) : ∀ k ≤ M, ∀ τ ∈ Icc 0 T, s.Z k τ ≤ s.Z (k-1) τ := by
  intro k
  induction k with
  | zero => intro _ τ _; simp
  | succ n ih =>
    intro hk τ hτ
    have hn : n ≤ M := by omega
    have := le_zero_of_deriv (C := 0) (a := 0) (b := T) (v := fun t => s.Z (n+1) t - s.Z n t)
      (v' := fun t => (-(s.Z (n+1) t)^2/2 + ((n+1:ℕ):ℝ) * (s.E (n+1) t + s.Z (n+1) t) * (s.Z n t - s.Z (n+1) t))
          - (-(s.Z n t)^2/2 + (n:ℝ) * (s.E n t + s.Z n t) * (s.Z (n-1) t - s.Z n t)))
      (fun t ht => by
        have h1 := s.eqZ hw hk ht
        simp only [Nat.add_sub_cancel] at h1
        exact h1.sub (s.eqZ hw hn ht)) ?_ ?_ τ hτ
    · simp only [Nat.add_sub_cancel]; linarith
    · simp only [s.Z0 hk, s.Z0 hn]
      have := g2_anti R hw (show (n:ℝ)/M ≤ ((n+1:ℕ):ℝ)/M by
        gcongr; exact_mod_cast Nat.le_succ n)
      linarith
    · intro t ht hpos
      have hz1 := s.Z_pos hw hk ht
      have hz0 := s.Z_pos hw hn ht
      have hE1 := s.E_nonneg hw (n+1) hk t ht
      have hE0 := s.E_nonneg hw n hn t ht
      have hF := ih hn t ht
      have h1 : 0 ≤ (n:ℝ) * (s.E n t + s.Z n t) * (s.Z (n-1) t - s.Z n t) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith)
      have h2 : ((n+1:ℕ):ℝ) * (s.E (n+1) t + s.Z (n+1) t) * (s.Z n t - s.Z (n+1) t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg _) (by linarith))
          (by linarith)
      have h3 : (s.Z n t)^2 ≤ (s.Z (n+1) t)^2 := pow_le_pow_left₀ hz0.le (by linarith) 2
      nlinarith

/-! ## Section 3: the chain I (its distribution function Psi) and the error equation -/

/-- Z_{min(i,M)}, extended to all times by freezing it outside [0,T]. -/
noncomputable def GSol.z (s : GSol R w M) (i : ℕ) (τ : ℝ) : ℝ :=
  s.Z (min i M) (projIcc 0 T T_pos.le τ)

lemma GSol.z_cont (i : ℕ) : Continuous (s.z i) := by
  have h : ContinuousOn (s.Z (min i M)) (Icc 0 T) := fun t ht =>
    (s.Z_hasDeriv (min_le_right _ _) ht).continuousWithinAt
  exact (continuousOn_iff_continuous_restrict.1 h).comp continuous_projIcc

lemma GSol.z_eq {i : ℕ} (hi : i ≤ M) {τ : ℝ} (hτ : τ ∈ Icc 0 T) : s.z i τ = s.Z i τ := by
  unfold GSol.z; rw [projIcc_of_mem _ hτ, min_eq_left hi]

lemma GSol.z_bounds (hw : 0 < w) (i : ℕ) (τ : ℝ) : y0 T ≤ s.z i τ ∧ s.z i τ ≤ α := by
  have hm := (projIcc 0 T T_pos.le τ).2
  have h := s.Z_bounds hw (min i M) (min_le_right _ _) _ hm
  refine ⟨le_trans ?_ h.1, h.2.trans (y1_le hm.1)⟩
  unfold y0 eps
  have := hm.1
  have := hm.2
  gcongr

lemma GSol.z_nonneg (hw : 0 < w) (i : ℕ) (τ : ℝ) : 0 ≤ s.z i τ :=
  (y0_pos T_pos.le).le.trans (s.z_bounds hw i τ).1

/-- Initial distribution function of I. -/
noncomputable def Psi0 (R : Ramp) (w : ℝ) (M k : ℕ) : ℝ := 1 - R.lam (((k:ℝ)/M - θ)/w)

/-- Psi_k(tau) = P(I(tau) < k). -/
noncomputable def GSol.Ψ (s : GSol R w M) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | n+1 => linSol (fun t => ((n+1:ℕ):ℝ) * s.z n t)
      (fun t => ((n+1:ℕ):ℝ) * s.z n t * GSol.Ψ s n t) 0 (Psi0 R w M (n+1))

lemma GSol.Ψ_cont : ∀ k, Continuous (s.Ψ k) := by
  intro k
  induction k with
  | zero => exact continuous_const
  | succ n ih =>
    have h1 : Continuous (fun t => ((n+1:ℕ):ℝ) * s.z n t) := continuous_const.mul (s.z_cont n)
    exact continuous_iff_continuousAt.2 fun t =>
      (linSol_deriv h1 (h1.mul ih) 0 _ t).continuousAt

lemma GSol.Ψ_deriv (k : ℕ) (τ : ℝ) :
    HasDerivAt (s.Ψ k) (-(k:ℝ) * s.z (k-1) τ * (s.Ψ k τ - s.Ψ (k-1) τ)) τ := by
  cases k with
  | zero => simpa [GSol.Ψ] using hasDerivAt_const τ (0:ℝ)
  | succ n =>
    have h1 : Continuous (fun t => ((n+1:ℕ):ℝ) * s.z n t) := continuous_const.mul (s.z_cont n)
    have := linSol_deriv (a := fun t => ((n+1:ℕ):ℝ) * s.z n t) h1 (h1.mul (s.Ψ_cont n)) 0
      (Psi0 R w M (n+1)) τ
    refine this.congr_deriv ?_
    have e : linSol (fun t => ((n+1:ℕ):ℝ) * s.z n t)
        ((fun t => ((n+1:ℕ):ℝ) * s.z n t) * s.Ψ n) 0 (Psi0 R w M (n+1)) τ = s.Ψ (n+1) τ := rfl
    rw [e]
    simp only [Nat.add_sub_cancel, Pi.mul_apply]; ring

lemma GSol.Ψ_init (hw : 0 < w) (hwθ : w ≤ θ) (k : ℕ) : s.Ψ k 0 = Psi0 R w M k := by
  cases k with
  | zero =>
    have : (((0:ℕ):ℝ)/M - θ)/w ≤ -1 := by
      rw [Nat.cast_zero, zero_div, zero_sub, div_le_iff₀ hw]; linarith
    simp only [GSol.Ψ, Psi0, R.one _ this, sub_self]
  | succ n => exact linSol_init _ _ _ _

/-- delta_k = P(I = k). -/
noncomputable def GSol.δ (s : GSol R w M) (k : ℕ) (τ : ℝ) : ℝ := s.Ψ (k+1) τ - s.Ψ k τ

lemma Psi0_mono (R : Ramp) {w : ℝ} (hw : 0 < w) (M : ℕ) : Monotone (Psi0 R w M) := by
  intro a b h
  have := R.anti (show ((a:ℝ)/M - θ)/w ≤ ((b:ℝ)/M - θ)/w by gcongr)
  unfold Psi0; linarith

lemma GSol.δ_nonneg (hw : 0 < w) (hwθ : w ≤ θ) : ∀ k, ∀ τ ∈ Icc 0 T, 0 ≤ s.δ k τ := by
  intro k
  induction k with
  | zero =>
    intro τ hτ
    have := le_zero_of_deriv (C := 0) (a := 0) (b := T) (v := fun t => -(s.δ 0 t))
      (v' := fun t => -(-((1:ℕ):ℝ) * s.z 0 t * (s.Ψ 1 t - s.Ψ 0 t) - 0))
      (fun t _ => ((s.Ψ_deriv 1 t).sub (hasDerivAt_const t (0:ℝ))).neg.hasDerivWithinAt) ?_ ?_ τ hτ
    · linarith
    · have := Psi0_mono R hw M (Nat.zero_le 1)
      simp only [GSol.δ, s.Ψ_init hw hwθ]; linarith
    · intro t _ hpos
      have h1 := s.z_nonneg hw 0 t
      simp only [GSol.δ, zero_add] at hpos
      push_cast
      nlinarith
  | succ n ih =>
    intro τ hτ
    have := le_zero_of_deriv (C := 0) (a := 0) (b := T) (v := fun t => -(s.δ (n+1) t))
      (v' := fun t => -(-((n+2:ℕ):ℝ) * s.z (n+1) t * (s.Ψ (n+2) t - s.Ψ (n+1) t)
          - (-((n+1:ℕ):ℝ) * s.z n t * (s.Ψ (n+1) t - s.Ψ n t))))
      (fun t _ => ((s.Ψ_deriv (n+2) t).sub (s.Ψ_deriv (n+1) t)).neg.hasDerivWithinAt) ?_ ?_ τ hτ
    · linarith
    · have := Psi0_mono R hw M (Nat.le_succ (n+1))
      simp only [GSol.δ, s.Ψ_init hw hwθ, Nat.succ_eq_add_one] at this ⊢; linarith
    · intro t ht hpos
      have h1 := s.z_nonneg hw n t
      have h2 := s.z_nonneg hw (n+1) t
      have h3 := ih t ht
      simp only [GSol.δ] at hpos h3
      have h4 : ((n+2:ℕ):ℝ) * s.z (n+1) t * (s.Ψ (n+2) t - s.Ψ (n+1) t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg _) h2)
          (by rw [show n+1+1 = n+2 from rfl] at hpos; linarith)
      have h5 : 0 ≤ ((n+1:ℕ):ℝ) * s.z n t * (s.Ψ (n+1) t - s.Ψ n t) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h1) h3
      linarith

lemma GSol.Ψ_mono (hw : 0 < w) (hwθ : w ≤ θ) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    Monotone (fun k => s.Ψ k τ) :=
  monotone_nat_of_le_succ fun n => by
    have := s.δ_nonneg hw hwθ n τ hτ
    unfold GSol.δ at this; linarith

lemma GSol.Ψ_nonneg (hw : 0 < w) (hwθ : w ≤ θ) (k : ℕ) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    0 ≤ s.Ψ k τ :=
  s.Ψ_mono hw hwθ hτ (Nat.zero_le k)

lemma GSol.Ψ_le_one (hw : 0 < w) (hwθ : w ≤ θ) : ∀ k, ∀ τ ∈ Icc 0 T, s.Ψ k τ ≤ 1 := by
  intro k
  induction k with
  | zero => intro τ _; simp [GSol.Ψ]
  | succ n ih =>
    intro τ hτ
    have := le_zero_of_deriv (C := 0) (a := 0) (b := T) (v := fun t => s.Ψ (n+1) t - 1)
      (v' := fun t => -((n+1:ℕ):ℝ) * s.z n t * (s.Ψ (n+1) t - s.Ψ n t))
      (fun t _ => by
        have := (s.Ψ_deriv (n+1) t).sub_const 1
        simp only [Nat.add_sub_cancel] at this
        exact this.hasDerivWithinAt) ?_ ?_ τ hτ
    · linarith
    · simp only [s.Ψ_init hw hwθ, Psi0]
      have := R.nonneg ((((n+1:ℕ):ℝ)/M - θ)/w)
      linarith
    · intro t ht hpos
      have h1 := s.z_nonneg hw n t
      have h3 := ih t ht
      have : 0 ≤ ((n+1:ℕ):ℝ) * s.z n t * (s.Ψ (n+1) t - s.Ψ n t) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h1) (by linarith)
      linarith

/-- Lemma B: V_k = -alpha/2 + J Psi_k. -/
lemma GSol.lemmaB (hw : 0 < w) (hwθ : w ≤ θ) :
    ∀ k ≤ M, ∀ τ ∈ Icc 0 T, s.V k τ = -α/2 + J * s.Ψ k τ := by
  intro k
  induction k with
  | zero =>
    intro hk τ hτ
    have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → σ * (s.V 0 τ - (-α/2 + J * s.Ψ 0 τ)) ≤ 0 := by
      intro σ _
      refine le_zero_of_deriv (C := 0) (a := 0) (b := T)
        (v := fun t => σ * (s.V 0 t - (-α/2 + J * s.Ψ 0 t)))
        (v' := fun t => σ * (-((0:ℕ):ℝ) * max (s.W (0-1) t - s.V (0-1) t) 0 * (s.V 0 t - s.V (0-1) t)
            - J * (-((0:ℕ):ℝ) * s.z (0-1) t * (s.Ψ 0 t - s.Ψ (0-1) t))))
        (fun t ht => ((s.hV 0 hk t ht).sub (((s.Ψ_deriv 0 t).const_mul J).const_add
          (-α/2)).hasDerivWithinAt).const_mul σ) ?_ ?_ τ hτ
      · simp only [s.V0 0 hk, s.Ψ_init hw hwθ, Psi0, g2, J]
        ring_nf; norm_num
      · intro t _ _; simp
    have a := key 1 (Or.inl rfl)
    have b := key (-1) (Or.inr rfl)
    linarith
  | succ n ih =>
    intro hk τ hτ
    have hn : n ≤ M := by omega
    have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → σ * (s.V (n+1) τ - (-α/2 + J * s.Ψ (n+1) τ)) ≤ 0 := by
      intro σ _
      refine le_zero_of_deriv (C := 0) (a := 0) (b := T)
        (v := fun t => σ * (s.V (n+1) t - (-α/2 + J * s.Ψ (n+1) t)))
        (v' := fun t => σ * (-((n+1:ℕ):ℝ) * max (s.W n t - s.V n t) 0 * (s.V (n+1) t - s.V n t)
            - J * (-((n+1:ℕ):ℝ) * s.z n t * (s.Ψ (n+1) t - s.Ψ n t))))
        (fun t ht => by
          have h1 := s.hV (n+1) hk t ht
          have h2 := s.Ψ_deriv (n+1) t
          simp only [Nat.add_sub_cancel] at h1 h2
          exact (h1.sub ((h2.const_mul J).const_add (-α/2)).hasDerivWithinAt).const_mul σ)
        ?_ ?_ τ hτ
      · simp only [s.V0 (n+1) hk, s.Ψ_init hw hwθ, Psi0, g2, J]
        ring_nf; norm_num
      · intro t ht hpos
        have hz : s.z n t = s.Z n t := s.z_eq hn ht
        have hZ := (s.Z_pos hw hn ht).le
        have hm : max (s.W n t - s.V n t) 0 = s.z n t := by rw [hz]; exact max_eq_left hZ
        have hV := ih hn t ht
        rw [hm, hV]
        have h0 := s.z_nonneg hw n t
        have e : σ * (-((n+1:ℕ):ℝ) * s.z n t * (s.V (n+1) t - (-α/2 + J * s.Ψ n t))
            - J * (-((n+1:ℕ):ℝ) * s.z n t * (s.Ψ (n+1) t - s.Ψ n t)))
            = -(((n+1:ℕ):ℝ) * s.z n t) * (σ * (s.V (n+1) t - (-α/2 + J * s.Ψ (n+1) t))) := by
          ring
        rw [e, zero_mul]
        have : 0 ≤ ((n+1:ℕ):ℝ) * s.z n t := mul_nonneg (Nat.cast_nonneg _) h0
        nlinarith
    have a := key 1 (Or.inl rfl)
    have b := key (-1) (Or.inr rfl)
    linarith

lemma GSol.E_eq (hw : 0 < w) (hwθ : w ≤ θ) {k : ℕ} (hk : k ≤ M) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    s.E k τ = J * (s.Ψ k τ - s.Ψ (k-1) τ) := by
  unfold GSol.E
  rw [s.lemmaB hw hwθ k hk τ hτ, s.lemmaB hw hwθ (k-1) (by omega) τ hτ]; ring

/-- A-hat_k = y1 - (D-J) Psi_{k+1} - J Psi_k. -/
noncomputable def GSol.Ah (s : GSol R w M) (k : ℕ) (τ : ℝ) : ℝ :=
  y1 τ - (D τ - J) * s.Ψ (k+1) τ - J * s.Ψ k τ
/-- e_k = Z_k - A-hat_k -/
noncomputable def GSol.err (s : GSol R w M) (k : ℕ) (τ : ℝ) : ℝ := s.Z k τ - s.Ah k τ
noncomputable def GSol.c (s : GSol R w M) (k : ℕ) (τ : ℝ) : ℝ :=
  (s.Z k τ + s.Ah k τ)/2 + (D τ - J) * s.δ k τ
noncomputable def GSol.Rem (s : GSol R w M) (k : ℕ) (τ : ℝ) : ℝ :=
  D τ * s.δ k τ * (y1 τ - D τ * s.Ψ (k+1) τ) + J * (D τ - J/2) * (s.δ k τ)^2
    - (D τ)^2 * s.Ψ (k+1) τ * (1 - s.Ψ (k+1) τ) / 2

/-- Lemma C. -/
lemma GSol.lemmaC (hw : 0 < w) (hwθ : w ≤ θ) {k : ℕ} (hk : k ≤ M) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    HasDerivWithinAt (s.err k)
      ((k:ℝ) * s.Z k τ * (s.err (k-1) τ - s.err k τ) - s.c k τ * s.err k τ - s.Rem k τ)
      (Icc 0 T) τ := by
  have hDd : HasDerivAt D (-(y1 τ)^2/2 - -(y0 τ)^2/2) τ :=
    (y1_hasDerivAt hτ.1).sub (y0_hasDerivAt hτ.1)
  have h1 := s.Ψ_deriv (k+1) τ
  have h0 := s.Ψ_deriv k τ
  simp only [Nat.add_sub_cancel] at h1
  have hA := (((y1_hasDerivAt hτ.1).sub ((hDd.sub_const J).mul h1)).sub (h0.const_mul J))
  have := (s.eqZ hw hk hτ).sub hA.hasDerivWithinAt
  refine this.congr_deriv ?_
  have hz : s.z k τ = s.Z k τ := s.z_eq hk hτ
  have hE := s.E_eq hw hwθ hk hτ
  have hy0 : y0 τ = y1 τ - D τ := by unfold D; ring
  cases k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, neg_zero, add_zero, zero_add, zero_sub] at *
    simp only [GSol.err, GSol.Ah, GSol.c, GSol.Rem, GSol.δ, zero_add]
    have p0 : s.Ψ 0 τ = 0 := rfl
    rw [p0, hz, hy0]; push_cast; ring
  | succ n =>
    have hzn : s.z n τ = s.Z n τ := s.z_eq (by omega) hτ
    simp only [Nat.add_sub_cancel] at *
    simp only [GSol.err, GSol.Ah, GSol.c, GSol.Rem, GSol.δ]
    rw [hE, hz, hzn, hy0]; push_cast; ring

lemma GSol.err_init (hw : 0 < w) (hwθ : w ≤ θ) {k : ℕ} (hk : k ≤ M) :
    s.err k 0 = J * s.δ k 0 := by
  simp only [GSol.err, GSol.Ah, GSol.δ, s.Z0 hk, s.Ψ_init hw hwθ, Psi0, g2, D, y1_zero, y0_zero, J]
  ring

end ShortProof

end

/-! ### Part 2 -/
section

set_option linter.all false

namespace ShortProof

open Set Real Finset
open scoped NNReal Topology

/-! ## Finite sums -/

/-- Triple-sum median inequality, ties included: a factor 1/3. -/
lemma median_third {ι : Type*} (s : Finset ι) (p x A : ι → ℝ) (f : ι → ι → ℝ) {β : ℝ} (hβ : 0 < β)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1) (hf : ∀ i j, 0 ≤ f i j)
    (hfsymm : ∀ i j, f i j = f j i) (hfdiag : ∀ i, f i i = 0)
    (hfmono : ∀ i j a b, x i ≤ x a → x a ≤ x b → x b ≤ x j → f a b ≤ f i j)
    (btw : ι → ι → ι → Prop) [∀ i j k, Decidable (btw i j k)]
    (hbtw : ∀ i j k, x i ≤ x k → x k ≤ x j → btw i j k)
    (hbsymm : ∀ i j k, btw i j k → btw j i k)
    (hmass : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → β * ∑ k ∈ s, (if btw i j k then p k else 0) ≤ |A i - A j|) :
    β/3 * ∑ i ∈ s, ∑ j ∈ s, p i * p j * f i j ≤
      ∑ i ∈ s, ∑ j ∈ s, p i * p j * (|A i - A j| * f i j) := by
  set S := ∑ i ∈ s, ∑ j ∈ s, p i * p j * f i j with hS
  set g : ι → ι → ι → ℝ := fun i j k => if btw i j k then f i j else 0 with hg
  set U := ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, p i * p j * p k * g i j k with hU
  have h1 : β * U ≤ ∑ i ∈ s, ∑ j ∈ s, p i * p j * (|A i - A j| * f i j) := by
    rw [hU, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    by_cases hij : i = j
    · subst hij
      have : ∀ k, g i i k = 0 := fun k => by simp [hg, hfdiag]
      simp [this, hfdiag]
    · have e : ∑ k ∈ s, p i * p j * p k * g i j k
          = p i * p j * f i j * ∑ k ∈ s, (if btw i j k then p k else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [hg]; split <;> ring
      rw [e]
      have := mul_le_mul_of_nonneg_left (hmass i hi j hj hij)
        (mul_nonneg (mul_nonneg (hp i hi) (hp j hj)) (hf i j))
      linarith
  have h2 : S ≤ 3 * U := by
    have rot : ∀ F : ι → ι → ι → ℝ, ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, F i j k
        = ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, F b c a := by
      intro F
      rw [show ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, F i j k = ∑ i ∈ s, ∑ k ∈ s, ∑ j ∈ s, F i j k from
        sum_congr rfl fun i _ => sum_comm]
      exact sum_comm
    have rot1 : U = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, p i * p j * p k * g j k i := by
      rw [hU, rot]
      exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
    have rot2 : U = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, p i * p j * p k * g k i j := by
      rw [hU, rot, rot]
      exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
    have base : S = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, p i * p j * p k * f i j := by
      rw [hS]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one]
    have base1 : S = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, p i * p j * p k * f j k := by
      rw [base, rot]
      exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
    have base2 : S = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, p i * p j * p k * f k i := by
      rw [base, rot, rot]
      exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
    have key : ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, p i * p j * p k * (f i j + f j k + f k i)
        ≤ ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, p i * p j * p k * (3 * (g i j k + g j k i + g k i j)) := by
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
        Finset.sum_le_sum fun k hk => ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (hp i hi) (hp j hj)) (hp k hk))
      have gnn : ∀ a b c, 0 ≤ g a b c := fun a b c => by
        simp only [hg]; split
        · exact hf _ _
        · exact le_rfl
      -- one of the three lies between the other two, which then span the range
      have span : ∀ a b c : ι, x a ≤ x c → x c ≤ x b →
          f a b + f b c + f c a ≤ 3 * (g a b c + g b c a + g c a b) := by
        intro a b c hac hcb
        have hgab : g a b c = f a b := if_pos (hbtw a b c hac hcb)
        have m1 : f b c ≤ f a b := by
          rw [hfsymm b c]; exact hfmono a b c b hac hcb le_rfl
        have m2 : f c a ≤ f a b := by
          rw [hfsymm c a]; exact hfmono a b a c le_rfl hac hcb
        have := gnn b c a
        have := gnn c a b
        rw [hgab]; linarith
      have gsw : ∀ a b c, g a b c = g b a c := by
        intro a b c
        simp only [hg]
        by_cases h : btw a b c
        · rw [if_pos h, if_pos (hbsymm _ _ _ h), hfsymm]
        · rw [if_neg h, if_neg (fun h' => h (hbsymm _ _ _ h'))]
      rcases le_total (x i) (x j) with a | a <;> rcases le_total (x j) (x k) with b | b <;>
        rcases le_total (x i) (x k) with c | c
      all_goals first
        | (have := span i j k (by linarith) (by linarith); linarith)
        | (have := span j k i (by linarith) (by linarith); linarith)
        | (have := span k i j (by linarith) (by linarith); linarith)
        | (have := span j i k (by linarith) (by linarith)
           rw [gsw j i k, gsw i k j, gsw k j i, hfsymm j i, hfsymm i k, hfsymm k j] at this; linarith)
        | (have := span k j i (by linarith) (by linarith)
           rw [gsw k j i, gsw j i k, gsw i k j, hfsymm k j, hfsymm j i, hfsymm i k] at this; linarith)
        | (have := span i k j (by linarith) (by linarith)
           rw [gsw i k j, gsw k j i, gsw j i k, hfsymm i k, hfsymm k j, hfsymm j i] at this; linarith)
    have lhs : ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, p i * p j * p k * (f i j + f j k + f k i) = S + S + S := by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [← base, ← base1, ← base2]
    have rhs : ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, p i * p j * p k * (3 * (g i j k + g j k i + g k i j))
        = 3 * (U + U + U) := by
      have : ∀ i j k, p i * p j * p k * (3 * (g i j k + g j k i + g k i j))
          = 3 * (p i * p j * p k * g i j k) + 3 * (p i * p j * p k * g j k i)
            + 3 * (p i * p j * p k * g k i j) := fun i j k => by ring
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [← rot1, ← rot2, ← hU]; ring
    rw [lhs, rhs] at key; linarith
  have := mul_le_mul_of_nonneg_left h2 hβ.le
  linarith

/-! ## The clipped chain min(I, M0) -/

variable {R : Ramp} {w : ℝ} {M : ℕ}

/-- M0 = ceil(0.9 M) -/
def M0 (M : ℕ) : ℕ := (9*M+9)/10

lemma M0_bounds (M : ℕ) : 9*M ≤ 10 * M0 M ∧ 10 * M0 M ≤ 9*M+9 := by unfold M0; omega

lemma M0_real (M : ℕ) : 9*(M:ℝ) ≤ 10 * M0 M ∧ 10 * (M0 M : ℝ) ≤ 9*M+9 := by
  have := M0_bounds M
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

/-- theta' = 0.13 -/
noncomputable def θ' : ℝ := 13/100

/-- phi(i) = theta' M (1 + 1/2 + ... + 1/i) -/
noncomputable def φ (M i : ℕ) : ℝ := θ' * M * ∑ j ∈ range i, (1:ℝ)/(j+1)

lemma φ_succ (M i : ℕ) : φ M (i+1) - φ M i = θ' * M / (i+1) := by
  unfold φ; rw [sum_range_succ]; ring

lemma φ_mono (M : ℕ) : Monotone (φ M) := by
  refine monotone_nat_of_le_succ fun n => ?_
  have h := φ_succ M n
  have : 0 ≤ θ' * M / ((n:ℝ)+1) := by unfold θ'; positivity
  linarith

/-- phi(b) - phi(a) <= theta' M ln(b/a). -/
lemma φ_sub_le_log (M : ℕ) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    φ M b - φ M a ≤ θ' * M * (log b - log a) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hn0 : (0:ℝ) < n := by exact_mod_cast lt_of_lt_of_le ha hn
    have h1 : (1:ℝ)/(n+1) ≤ log (n+1) - log n := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < n/(n+1) by positivity)
      rw [Real.log_div hn0.ne' (by positivity)] at this
      have e : (n:ℝ)/(n+1) - 1 = -(1/(n+1)) := by field_simp; ring
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ θ' * (M:ℝ) by unfold θ'; positivity)
    have h3 := φ_succ M n
    have e : θ' * (M:ℝ) / (n+1) = θ' * M * (1/(n+1)) := by ring
    push_cast
    linarith

/-- Increments of phi below M are at least theta'. -/
lemma φ_gap {M i j : ℕ} (hij : i ≤ j) (hj : j ≤ M) : θ' * ((j:ℝ) - i) ≤ φ M j - φ M i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have ih := ih (by omega)
    have h3 := φ_succ M n
    have hM : (n:ℝ)+1 ≤ M := by exact_mod_cast hj
    have : θ' ≤ θ' * M / (n+1) := by
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hM (by unfold θ'; norm_num)
    push_cast; linarith

noncomputable def GSol.cdf (s : GSol R w M) (i : ℕ) (τ : ℝ) : ℝ := if i ≤ M0 M then s.Ψ i τ else 1
/-- law of min(I, M0) -/
noncomputable def GSol.p (s : GSol R w M) (i : ℕ) (τ : ℝ) : ℝ := s.cdf (i+1) τ - s.cdf i τ
/-- expectation of f(min(I, M0)) -/
noncomputable def GSol.Ex (s : GSol R w M) (f : ℕ → ℝ) (τ : ℝ) : ℝ := ∑ i ∈ range (M0 M + 1), s.p i τ * f i

variable (s : GSol R w M)

lemma GSol.cdf_zero (τ : ℝ) : s.cdf 0 τ = 0 := by simp [GSol.cdf, GSol.Ψ]

lemma GSol.sum_p (n : ℕ) (τ : ℝ) : ∑ i ∈ range n, s.p i τ = s.cdf n τ := by
  unfold GSol.p
  rw [sum_range_sub (fun i => s.cdf i τ), s.cdf_zero, sub_zero]

lemma GSol.sum_p_one (τ : ℝ) : ∑ i ∈ range (M0 M + 1), s.p i τ = 1 := by
  rw [s.sum_p]; simp [GSol.cdf]

lemma GSol.p_of_lt {i : ℕ} (hi : i < M0 M) (τ : ℝ) : s.p i τ = s.δ i τ := by
  simp only [GSol.p, GSol.cdf, if_pos (show i+1 ≤ M0 M by omega), if_pos hi.le, GSol.δ]

lemma GSol.p_M0 (τ : ℝ) : s.p (M0 M) τ = 1 - s.Ψ (M0 M) τ := by
  simp [GSol.p, GSol.cdf]

lemma GSol.p_nonneg (hw : 0 < w) (hwθ : w ≤ θ) (i : ℕ) {τ : ℝ} (hτ : τ ∈ Icc 0 T) : 0 ≤ s.p i τ := by
  rcases lt_trichotomy i (M0 M) with h | h | h
  · rw [s.p_of_lt h]; exact s.δ_nonneg hw hwθ i τ hτ
  · rw [h, s.p_M0]
    have := s.Ψ_le_one hw hwθ (M0 M) τ hτ
    linarith
  · simp only [GSol.p, GSol.cdf, if_neg (show ¬ i+1 ≤ M0 M by omega), if_neg (show ¬ i ≤ M0 M by omega)]
    norm_num

lemma GSol.cdf_mono (hw : 0 < w) (hwθ : w ≤ θ) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    Monotone (fun i => s.cdf i τ) :=
  monotone_nat_of_le_succ fun n => by
    have := s.p_nonneg hw hwθ n hτ
    unfold GSol.p at this; linarith

/-- Abel summation: E f = f(M0) - sum (f(i+1)-f(i)) Psi_{i+1}. -/
lemma GSol.Ex_abel (f : ℕ → ℝ) (τ : ℝ) :
    s.Ex f τ = f (M0 M) - ∑ i ∈ range (M0 M), (f (i+1) - f i) * s.Ψ (i+1) τ := by
  have gen : ∀ n ≤ M0 M, ∑ i ∈ range n, s.p i τ * f i
      = s.Ψ n τ * f n - ∑ i ∈ range n, (f (i+1) - f i) * s.Ψ (i+1) τ := by
    intro n
    induction n with
    | zero => intro _; simp [GSol.Ψ]
    | succ n ih =>
      intro hn
      rw [sum_range_succ, sum_range_succ, ih (by omega), s.p_of_lt (by omega), GSol.δ]; ring
  unfold GSol.Ex
  rw [sum_range_succ, gen _ le_rfl, s.p_M0]; ring

/-- Forward equation of min(I, M0) tested against f. -/
lemma GSol.Ex_deriv (f : ℕ → ℝ) (τ : ℝ) :
    HasDerivAt (s.Ex f)
      (∑ i ∈ range (M0 M), (f (i+1) - f i) * (((i:ℝ)+1) * s.z i τ * s.p i τ)) τ := by
  have e : s.Ex f = fun τ => f (M0 M) - ∑ i ∈ range (M0 M), (f (i+1) - f i) * s.Ψ (i+1) τ :=
    funext (s.Ex_abel f)
  rw [e]
  have := (HasDerivAt.fun_sum (u := range (M0 M)) (fun i _ => (s.Ψ_deriv (i+1) τ).const_mul (f (i+1) - f i))).const_sub (f (M0 M))
  refine this.congr_deriv ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [s.p_of_lt (mem_range.1 hi), GSol.δ]
  simp only [Nat.add_sub_cancel]; push_cast; ring

/-- Psi_i = 0 below (theta - w) M. -/
lemma GSol.Ψ_low (hw : 0 < w) (hwθ : w ≤ θ) (hM : 0 < M) :
    ∀ i : ℕ, (i:ℝ) ≤ (θ-w)*M → ∀ τ ∈ Icc 0 T, s.Ψ i τ = 0 := by
  intro i
  induction i with
  | zero => intro _ τ _; rfl
  | succ n ih =>
    intro hi τ hτ
    have hn : (n:ℝ) ≤ (θ-w)*M := by push_cast at hi; linarith
    refine le_antisymm ?_ (s.Ψ_nonneg hw hwθ _ hτ)
    refine le_zero_of_deriv (C := 0) (a := 0) (b := T) (v := s.Ψ (n+1))
      (v' := fun t => -((n+1:ℕ):ℝ) * s.z n t * (s.Ψ (n+1) t - s.Ψ n t))
      (fun t _ => by
        have := s.Ψ_deriv (n+1) t
        simp only [Nat.add_sub_cancel] at this
        exact this.hasDerivWithinAt) ?_ ?_ τ hτ
    · rw [s.Ψ_init hw hwθ, Psi0]
      have hM' : (0:ℝ) < M := by exact_mod_cast hM
      have : (((n+1:ℕ):ℝ)/M - θ)/w ≤ -1 := by
        rw [div_le_iff₀ hw]
        have : ((n+1:ℕ):ℝ)/M ≤ θ - w := by rw [div_le_iff₀ hM']; exact hi
        linarith
      rw [R.one _ this, sub_self]
    · intro t ht hpos
      rw [ih hn t ht, zero_mul, sub_zero]
      have := s.z_nonneg hw n t
      have : 0 ≤ ((n+1:ℕ):ℝ) * s.z n t := mul_nonneg (Nat.cast_nonneg _) this
      nlinarith

/-- Initially I < theta M. -/
lemma GSol.Ψ_high (hw : 0 < w) (hwθ : w ≤ θ) (hM : 0 < M) {i : ℕ} (hi : θ*M ≤ i) : s.Ψ i 0 = 1 := by
  rw [s.Ψ_init hw hwθ, Psi0]
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have : 0 ≤ ((i:ℝ)/M - θ)/w := by
    refine div_nonneg ?_ hw.le
    have : θ ≤ (i:ℝ)/M := by rw [le_div_iff₀ hM']; exact hi
    linarith
  rw [R.zero _ this, sub_zero]

lemma GSol.p_supp (hw : 0 < w) (hwθ : w ≤ θ) (hM : 100 ≤ M) {i : ℕ} {τ : ℝ} (hτ : τ ∈ Icc 0 T)
    (hp : s.p i τ ≠ 0) : (θ-w)*M - 1 < i := by
  by_contra h
  push Not at h
  have hM' : (100:ℝ) ≤ M := by exact_mod_cast hM
  have hi : ((i+1:ℕ):ℝ) ≤ (θ-w)*M := by push_cast; linarith
  have h1 := s.Ψ_low hw hwθ (by omega) (i+1) hi τ hτ
  have h2 := s.Ψ_low hw hwθ (by omega) i (le_trans (by push_cast; linarith) hi) τ hτ
  have hiM : i < M0 M := by
    have a := (M0_real M).1
    have : (θ-w)*M ≤ 3/20 * M := by
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      unfold θ; linarith
    have : (i:ℝ) < M0 M := by linarith
    exact_mod_cast this
  rw [s.p_of_lt hiM, GSol.δ, h1, h2, sub_self] at hp
  exact hp rfl

lemma GSol.p_init_supp (hw : 0 < w) (hwθ : w ≤ θ) (hM : 100 ≤ M) {i : ℕ} (hi : i ≤ M0 M)
    (hp : s.p i 0 ≠ 0) : (i:ℝ) < θ*M := by
  by_contra h
  push Not at h
  have hM' : (100:ℝ) ≤ M := by exact_mod_cast hM
  rcases hi.lt_or_eq with hi | hi
  · rw [s.p_of_lt hi, GSol.δ, s.Ψ_high hw hwθ (by omega) h,
      s.Ψ_high hw hwθ (by omega) (le_trans h (by push_cast; linarith)), sub_self] at hp
    exact hp rfl
  · have : θ*(M:ℝ) ≤ M0 M := by
      have := (M0_real M).1
      unfold θ; linarith
    rw [hi, s.p_M0, s.Ψ_high hw hwθ (by omega) this, sub_self] at hp
    exact hp rfl

/-! ## The Yule tail -/

/-- pi_M: the bound on P(I >= M0). -/
noncomputable def πM (M : ℕ) : ℝ := 2 * exp (-(M:ℝ)/625)

lemma exp_16_le : exp (8/5) ≤ 496/100 := by
  have h8 : (exp (8/5))^5 ≤ (496/100 : ℝ)^5 := by
    rw [← exp_nat_mul]
    have e : ((5:ℕ):ℝ) * (8/5) = ((8:ℕ):ℝ) * 1 := by norm_num
    rw [e, exp_nat_mul]
    have h1 := Real.exp_one_lt_d9
    have h2 : (exp 1)^8 ≤ (2.7182818286:ℝ)^8 := pow_le_pow_left₀ (exp_pos _).le h1.le 8
    refine h2.trans ?_
    norm_num
  exact (pow_le_pow_iff_left₀ (exp_pos _).le (by norm_num) (by norm_num)).1 h8

lemma GSol.tail (hw : 0 < w) (hwθ : w ≤ θ) (hM : 100 ≤ M) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    s.p (M0 M) τ ≤ πM M := by
  set m := M/50 with hm
  set W : ℕ → ℝ := fun i => ((i+1).ascFactorial m : ℝ) with hW
  have Wpos : ∀ i, 0 < W i := fun i => by
    simp only [hW]; exact_mod_cast Nat.ascFactorial_pos i m
  have Wmono : Monotone W := fun a b h => by
    simp only [hW]; exact_mod_cast Nat.ascFactorial_le m (by omega)
  have Wrec : ∀ i : ℕ, (W (i+1) - W i) * ((i:ℝ)+1) = m * W i := by
    intro i
    have h := Nat.succ_ascFactorial (i+1) m
    have h' : ((i:ℝ)+1) * W (i+1) = ((i:ℝ)+1+m) * W i := by
      simp only [hW]; exact_mod_cast h
    linear_combination h'
  set a := ⌊θ*(M:ℝ)⌋₊ with ha
  have hθM : 0 ≤ θ*(M:ℝ) := by unfold θ; positivity
  have hmom0 : s.Ex W 0 ≤ W a := by
    have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, T_pos.le⟩
    have : s.Ex W 0 ≤ ∑ i ∈ range (M0 M + 1), s.p i 0 * W a := by
      refine sum_le_sum fun i hi => ?_
      by_cases hp : s.p i 0 = 0
      · simp [hp]
      · have := s.p_init_supp hw hwθ hM (by simpa [Nat.lt_succ_iff] using hi) hp
        exact mul_le_mul_of_nonneg_left (Wmono (Nat.le_floor this.le)) (s.p_nonneg hw hwθ i h0)
    rwa [← sum_mul, s.sum_p_one, one_mul] at this
  have hgrow : s.Ex W τ ≤ s.Ex W 0 * exp (m*α*τ) := by
    have := le_zero_of_deriv (C := (m:ℝ)*α) (a := 0) (b := T)
      (v := fun t => s.Ex W t - s.Ex W 0 * exp (m*α*t))
      (v' := fun t => (∑ i ∈ range (M0 M), (W (i+1) - W i) * (((i:ℝ)+1) * s.z i t * s.p i t))
          - s.Ex W 0 * (exp (m*α*t) * (m*α)))
      (fun t _ => by
        have h1 := s.Ex_deriv W t
        have h2 : HasDerivAt (fun t => exp (m*α*t)) (exp (m*α*t) * (m*α)) t := by
          simpa using ((hasDerivAt_id t).const_mul ((m:ℝ)*α)).exp
        exact (h1.sub (h2.const_mul _)).hasDerivWithinAt) (by simp) ?_ τ hτ
    · linarith
    · intro t ht _
      have h1 : ∑ i ∈ range (M0 M), (W (i+1) - W i) * (((i:ℝ)+1) * s.z i t * s.p i t)
          ≤ ∑ i ∈ range (M0 M), (m:ℝ) * α * (s.p i t * W i) := by
        refine sum_le_sum fun i _ => ?_
        have e : (W (i+1) - W i) * (((i:ℝ)+1) * s.z i t * s.p i t) = m * W i * (s.z i t * s.p i t) := by
          rw [← Wrec i]; ring
        rw [e]
        have h2 := (s.z_bounds hw i t).2
        have h3 := s.p_nonneg hw hwθ i ht
        have h4 : 0 ≤ (m:ℝ) * W i * s.p i t := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Wpos i).le) h3
        have := mul_le_mul_of_nonneg_left h2 h4
        linarith
      have h5 : ∑ i ∈ range (M0 M), (m:ℝ) * α * (s.p i t * W i) ≤ (m:ℝ) * α * s.Ex W t := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by unfold α; positivity)
        unfold GSol.Ex
        rw [sum_range_succ]
        have := mul_nonneg (s.p_nonneg hw hwθ (M0 M) ht) (Wpos (M0 M)).le
        linarith
      linear_combination (h1.trans h5)
  have hlow : s.p (M0 M) τ * W (M0 M) ≤ s.Ex W τ := by
    unfold GSol.Ex
    exact single_le_sum (f := fun i => s.p i τ * W i)
      (fun i _ => mul_nonneg (s.p_nonneg hw hwθ i hτ) (Wpos i).le) (self_mem_range_succ _)
  have hratio : W a ≤ (17/92)^m * W (M0 M) := by
    have key : ∀ n ≤ m, ((a+1).ascFactorial n : ℝ) ≤ (17/92)^n * ((M0 M+1).ascFactorial n : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro hn
        rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ, pow_succ]
        have ih := ih (by omega)
        have h1 : ((a+1+n : ℕ):ℝ) ≤ 17/92 * ((M0 M+1+n : ℕ):ℝ) := by
          have h2 : (a:ℝ) ≤ θ*M := Nat.floor_le hθM
          have h3 : ((50*(n+1) : ℕ):ℝ) ≤ M := by exact_mod_cast (show 50*(n+1) ≤ M by omega)
          have h4 := (M0_real M).1
          push_cast at h3 ⊢
          unfold θ at h2
          linarith
        have := mul_le_mul h1 ih (Nat.cast_nonneg _) (by positivity)
        push_cast at this ⊢
        linarith
    exact key m le_rfl
  have hfin : s.p (M0 M) τ ≤ (17/92)^m * exp (m*α*T) := by
    have h1 : s.p (M0 M) τ * W (M0 M) ≤ ((17/92)^m * exp (m*α*T)) * W (M0 M) := by
      refine hlow.trans (hgrow.trans ?_)
      have h2 : exp (m*α*τ) ≤ exp (m*α*T) := by
        refine exp_le_exp.2 (mul_le_mul_of_nonneg_left hτ.2 (by unfold α; positivity))
      have := mul_le_mul (hmom0.trans hratio) h2 (exp_pos _).le
        (mul_nonneg (by positivity) (Wpos _).le)
      linarith
    exact le_of_mul_le_mul_right h1 (Wpos _)
  refine hfin.trans ?_
  have e1 : exp (m*α*T) = (exp (8/5))^m := by
    rw [← exp_nat_mul]; congr 1; unfold α T; ring
  rw [e1, ← mul_pow]
  have h1 : (17/92 : ℝ) * exp (8/5) ≤ exp (-(8/100)) := by
    have h2 := exp_16_le
    have h3 := Real.add_one_le_exp (-(8/100 : ℝ))
    linarith
  refine (pow_le_pow_left₀ (mul_nonneg (by norm_num) (exp_pos _).le) h1 m).trans ?_
  rw [← exp_nat_mul]
  unfold πM
  have h2 : (M:ℝ) ≤ 50*m + 50 := by
    exact_mod_cast (show M ≤ 50*m+50 by omega)
  have h3 : exp (m * -(8/100)) ≤ exp (8/100) * exp (-(M:ℝ)/625) := by
    rw [← exp_add]; refine exp_le_exp.2 (by linarith)
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  have h4 := Real.exp_bound_div_one_sub_of_interval (x := 8/100) (by norm_num) (by norm_num)
  exact h4.trans (by norm_num)

/-! ## Lemma D: the width -/

/-- property (P) on [0,S] -/
def GSol.P (s : GSol R w M) (η S : ℝ) : Prop := ∀ τ ∈ Icc 0 S, ∀ k ≤ M, |s.err k τ| ≤ η

noncomputable def GSol.At (s : GSol R w M) (i : ℕ) (τ : ℝ) : ℝ :=
  y1 τ - (D τ - J) * s.cdf (i+1) τ - J * s.cdf i τ

lemma GSol.At_of_lt {i : ℕ} (hi : i < M0 M) (τ : ℝ) : s.At i τ = s.Ah i τ := by
  simp only [GSol.At, GSol.Ah, GSol.cdf, if_pos (show i+1 ≤ M0 M by omega), if_pos hi.le]

/-- q = P(I = I') -/
noncomputable def GSol.q (s : GSol R w M) (τ : ℝ) : ℝ := ∑ i ∈ range (M0 M + 1), (s.p i τ)^2

lemma GSol.Ex_At (τ : ℝ) :
    s.Ex (fun i => s.At i τ) τ = (y0 τ + y1 τ)/2 + (J - D τ/2) * s.q τ := by
  have sq : ∀ n, (s.cdf n τ)^2
      = 2 * ∑ i ∈ range n, s.p i τ * s.cdf (i+1) τ - ∑ i ∈ range n, (s.p i τ)^2 := by
    intro n
    induction n with
    | zero => simp [s.cdf_zero]
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ]
      have e : s.cdf (n+1) τ = s.cdf n τ + s.p n τ := by unfold GSol.p; ring
      rw [e]; linear_combination ih
  have h1 : s.cdf (M0 M + 1) τ = 1 := by simp [GSol.cdf]
  have A : ∑ i ∈ range (M0 M + 1), s.p i τ * s.cdf (i+1) τ = (1 + s.q τ)/2 := by
    have := sq (M0 M + 1); rw [h1] at this; unfold GSol.q; linarith
  have B : ∑ i ∈ range (M0 M + 1), s.p i τ * s.cdf i τ = (1 - s.q τ)/2 := by
    have e : ∑ i ∈ range (M0 M + 1), s.p i τ * s.cdf i τ
        = ∑ i ∈ range (M0 M + 1), s.p i τ * s.cdf (i+1) τ - s.q τ := by
      unfold GSol.q
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by unfold GSol.p; ring
    rw [e, A]; ring
  have e : s.Ex (fun i => s.At i τ) τ = y1 τ * (∑ i ∈ range (M0 M + 1), s.p i τ)
      - (D τ - J) * (∑ i ∈ range (M0 M + 1), s.p i τ * s.cdf (i+1) τ)
      - J * ∑ i ∈ range (M0 M + 1), s.p i τ * s.cdf i τ := by
    unfold GSol.Ex GSol.At
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e, s.sum_p_one, A, B]; unfold D; ring

lemma D_bounds {τ : ℝ} (hτ : τ ∈ Icc 0 T) : J ≤ D τ ∧ D τ ≤ 2*J := by
  have h1 := hτ.1
  have h2 : τ ≤ 4/5 := hτ.2
  have d0 : 0 < 1 + τ := by linarith
  have d1 : 0 < 1 + τ/10 := by linarith
  have e : D τ = 2/(1+τ) - (1/5)/(1+τ/10) := by
    unfold D y1 y0 α eps; congr 2 <;> ring
  have e2 : D τ = (9/5) / ((1+τ)*(1+τ/10)) := by
    rw [e]; field_simp; ring
  have eJ : J = 9/10 := by unfold J α eps; norm_num
  have hd : 0 < (1+τ)*(1+τ/10) := mul_pos d0 d1
  rw [e2, eJ]
  constructor
  · rw [le_div_iff₀ hd]; nlinarith
  · rw [div_le_iff₀ hd]; nlinarith

/-- cosh(a+b) - cosh a with the two convexity bounds. -/
lemma jump_bound {l h z a : ℝ} (hl : 0 ≤ l) (h0 : 0 < h) (h1 : h ≤ 1) (hz : 0 ≤ z) (hzα : z ≤ α) :
    z * (cosh (a + l*h) - cosh a) / h ≤ α * (exp l - 1 - l) * cosh a + l * z * sinh a := by
  have cv : exp (l*h) ≤ h * exp l + (1-h) := by
    have := convexOn_exp.2 (mem_univ l) (mem_univ 0) h0.le (sub_nonneg.2 h1) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at this
    rwa [mul_comm l h]
  have cv' : exp (-(l*h)) ≤ h * exp (-l) + (1-h) := by
    have := convexOn_exp.2 (mem_univ (-l)) (mem_univ 0) h0.le (sub_nonneg.2 h1) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at this
    rwa [show -(l*h) = h * -l by ring]
  have c1 : cosh (l*h) - 1 ≤ h * (cosh l - 1) := by
    rw [cosh_eq, cosh_eq]; linarith
  have sconv : ConvexOn ℝ (Ici 0) (fun x => sinh x - x) := by
    have hd : ∀ x : ℝ, HasDerivAt (fun x => sinh x - x) (cosh x - 1) x := fun x =>
      (hasDerivAt_sinh x).sub (hasDerivAt_id x)
    refine MonotoneOn.convexOn_of_deriv (convex_Ici 0)
      (continuous_iff_continuousAt.2 fun x => (hd x).continuousAt).continuousOn
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
    intro x hx y hy hxy
    rw [(hd x).deriv, (hd y).deriv]
    rw [interior_Ici] at hx hy
    have := cosh_le_cosh.2 (show |x| ≤ |y| by
      rw [abs_of_pos hx, abs_of_pos hy]; exact hxy)
    linarith
  have c2 : sinh (l*h) - l*h ≤ h * (sinh l - l) := by
    have := sconv.2 (show l ∈ Ici (0:ℝ) from hl) (Set.self_mem_Ici (a := (0:ℝ))) h0.le
      (sub_nonneg.2 h1) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, sinh_zero, sub_zero] at this
    rwa [mul_comm l h]
  have s0 : 0 ≤ sinh (l*h) - l*h := by
    have := self_le_sinh_iff.2 (mul_nonneg hl h0.le)
    linarith
  have hca : 0 ≤ cosh a := (cosh_pos a).le
  have hsa : sinh a ≤ cosh a := (sinh_lt_cosh a).le
  have hcl : 0 ≤ cosh l - 1 := by linarith [one_le_cosh l]
  have hsl : 0 ≤ sinh l - l := by linarith [self_le_sinh_iff.2 hl]
  have hα : 0 ≤ α := hz.trans hzα
  have eq1 : exp l - 1 - l = (cosh l - 1) + (sinh l - l) := by
    rw [← cosh_add_sinh l]; ring
  rw [div_le_iff₀ h0, cosh_add, eq1]
  -- the three contributions
  have A : z * (cosh a * (cosh (l*h) - 1)) ≤ α * (cosh a * (h * (cosh l - 1))) :=
    mul_le_mul hzα (mul_le_mul_of_nonneg_left c1 hca)
      (mul_nonneg hca (by linarith [one_le_cosh (l*h)])) hα
  have B : z * (sinh a * (sinh (l*h) - l*h)) ≤ α * (cosh a * (h * (sinh l - l))) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsa s0) hz).trans
      (mul_le_mul hzα (mul_le_mul_of_nonneg_left c2 hca) (mul_nonneg hca s0) hα)
  linear_combination A + B

/-- G + 1 = E exp(l X) E exp(-l X) = E cosh(l (X - X')). -/
lemma GSol.cosh_sum (l : ℝ) (x : ℕ → ℝ) (τ : ℝ) :
    ∑ i ∈ range (M0 M + 1), ∑ j ∈ range (M0 M + 1), s.p i τ * s.p j τ * cosh (l * (x i - x j))
      = s.Ex (fun i => exp (l * x i)) τ * s.Ex (fun i => exp (-(l * x i))) τ := by
  set n := M0 M + 1
  have a : ∑ i ∈ range n, ∑ j ∈ range n, s.p i τ * s.p j τ * exp (l * (x i - x j))
      = s.Ex (fun i => exp (l * x i)) τ * s.Ex (fun i => exp (-(l * x i))) τ := by
    unfold GSol.Ex
    rw [sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [mul_sub, sub_eq_add_neg, exp_add]; ring
  have b : ∑ i ∈ range n, ∑ j ∈ range n, s.p i τ * s.p j τ * exp (-(l * (x i - x j)))
      = ∑ i ∈ range n, ∑ j ∈ range n, s.p i τ * s.p j τ * exp (l * (x i - x j)) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [show -(l * (x j - x i)) = l * (x i - x j) by ring]; ring
  rw [← a]
  have c : ∑ i ∈ range n, ∑ j ∈ range n, s.p i τ * s.p j τ * cosh (l * (x i - x j))
      = (∑ i ∈ range n, ∑ j ∈ range n, s.p i τ * s.p j τ * exp (l * (x i - x j))
        + ∑ i ∈ range n, ∑ j ∈ range n, s.p i τ * s.p j τ * exp (-(l * (x i - x j))))/2 := by
    rw [← sum_add_distrib, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, sum_div]
    exact sum_congr rfl fun j _ => by rw [cosh_eq]; ring
  rw [c, b]; ring

/-- The hypotheses "M and wM large enough" of Lemma D. -/
structure Big (w : ℝ) (M : ℕ) (βs : ℝ) : Prop where
  M100 : 100 ≤ M
  wM : 1 ≤ w * M
  eps : 48 * πM M * exp (βs/48 * (26/100 * M)) / βs ≤ 1/10

lemma GSol.spread (hw : 0 < w) (hw1 : w ≤ 1/100) (hM : 100 ≤ M) {i j : ℕ} {τ : ℝ}
    (hτ : τ ∈ Icc 0 T) (hi : i ≤ M0 M) (hj : j ≤ M0 M) (hpi : s.p i τ ≠ 0) (hpj : s.p j τ ≠ 0) :
    |φ M i - φ M j| ≤ 26/100 * M := by
  have hwθ : w ≤ θ := hw1.trans (by unfold θ; norm_num)
  have hM' : (100:ℝ) ≤ M := by exact_mod_cast hM
  have key : ∀ a, a ≤ M0 M → s.p a τ ≠ 0 → φ M (M0 M) - φ M a ≤ 26/100 * M := by
    intro a ha hpa
    have h1 := s.p_supp hw hwθ hM hτ hpa
    have h2 : 13/100 * (M:ℝ) ≤ a := by
      have : (θ - 1/100) * (M:ℝ) ≤ (θ-w)*M := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      unfold θ at this h1
      linarith
    have ha0 : (0:ℝ) < a := by linarith
    have ha0' : 0 < a := by exact_mod_cast ha0
    have h3 := φ_sub_le_log M ha0' ha
    have h4 : (M0 M : ℝ) ≤ 7 * a := by
      have := (M0_real M).2
      linarith
    have h5 : log (M0 M) - log a ≤ 2 := by
      have hM0 : (0:ℝ) < M0 M := lt_of_lt_of_le ha0 (by exact_mod_cast ha)
      rw [← Real.log_div hM0.ne' ha0.ne', Real.log_le_iff_le_exp (div_pos hM0 ha0)]
      have h6 : (M0 M : ℝ)/a ≤ 7 := by rw [div_le_iff₀ ha0]; exact h4
      have h7 : (7:ℝ) ≤ exp 2 := by
        have e : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
        have := Real.exp_one_gt_d9
        rw [e]; nlinarith
      exact h6.trans h7
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ θ' * (M:ℝ) by unfold θ'; positivity)
    unfold θ' at h6 h3
    linarith
  have a := key i hi hpi
  have b := key j hj hpj
  have c := φ_mono M hi
  have d := φ_mono M hj
  rw [abs_le]; constructor <;> linarith

/-- Lemma D: E cosh(l (X - X')) <= 3.1 from tau1 = 24 w/(theta' beta_s) on. -/
theorem GSol.lemmaD (hw : 0 < w) (hw1 : w ≤ 1/100) {βs η S : ℝ} (hβ : 0 < βs) (hβJ : βs ≤ J)
    (hβl : βs ≤ 1/4) (hS : S ≤ T) (hβD : ∀ τ ∈ Icc 0 S, βs ≤ D τ - J) (hη : η ≤ βs/12)
    (hP : s.P η S) (hB : Big w M βs) :
    ∀ τ ∈ Icc (24*w/(θ'*βs)) S,
      s.Ex (fun i => exp (βs/48 * φ M i)) τ * s.Ex (fun i => exp (-(βs/48 * φ M i))) τ ≤ 31/10 := by
  have hwθ : w ≤ θ := hw1.trans (by unfold θ; norm_num)
  have hM := hB.M100
  have hM' : (100:ℝ) ≤ M := by exact_mod_cast hM
  set l := βs/48 with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l ≤ 1 := by rw [hl]; linarith
  set Ep : ℝ → ℝ := fun τ => s.Ex (fun i => exp (l * φ M i)) τ with hEp
  set Em : ℝ → ℝ := fun τ => s.Ex (fun i => exp (-(l * φ M i))) τ with hEm
  set G : ℝ → ℝ := fun τ => Ep τ * Em τ - 1 with hG
  set κ := θ' * l * βs/12 with hκ
  have hθ' : 0 < θ' := by unfold θ'; norm_num
  have hκ0 : 0 < κ := by positivity
  set r := range (M0 M + 1) with hr
  set d : ℝ → ℝ := fun t =>
    (∑ i ∈ range (M0 M), (exp (l * φ M (i+1)) - exp (l * φ M i)) * (((i:ℝ)+1) * s.z i t * s.p i t)) * Em t
    + Ep t * ∑ i ∈ range (M0 M), (exp (-(l * φ M (i+1))) - exp (-(l * φ M i))) * (((i:ℝ)+1) * s.z i t * s.p i t) with hd
  have hGd : ∀ t, HasDerivAt G (d t) t := fun t =>
    ((s.Ex_deriv (fun i => exp (l * φ M i)) t).mul
      (s.Ex_deriv (fun i => exp (-(l * φ M i))) t)).sub_const 1
  have hbad : πM M * exp (l * (26/100 * M)) * 48 / βs ≤ 1/10 := by
    have := hB.eps
    rw [← hl] at this
    calc _ = 48 * πM M * exp (l * (26/100*M)) / βs := by ring
      _ ≤ _ := this
  -- the differential inequality
  have hineq : ∀ t ∈ Icc 0 S, d t ≤ κ * M * (11/10 - G t) := by
    intro t ht
    have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans hS⟩
    have hp : ∀ i, 0 ≤ s.p i t := fun i => s.p_nonneg hw hwθ i htT
    set Δ : ℕ → ℕ → ℝ := fun i j => l * (φ M i - φ M j) with hΔ
    set zt : ℕ → ℝ := fun i => if i < M0 M then s.z i t else 0 with hzt
    set C := ∑ i ∈ r, ∑ j ∈ r, s.p i t * s.p j t * cosh (Δ i j) with hC
    set U := ∑ i ∈ r, ∑ j ∈ r, s.p i t * s.p j t * (zt i * sinh (Δ i j)) with hU
    set Sf := ∑ i ∈ r, ∑ j ∈ r, s.p i t * s.p j t * sinh (l * |φ M i - φ M j|) with hSf
    have hCG : C = G t + 1 := by
      rw [hC]; simp only [hG, hΔ]; rw [hr, s.cosh_sum]; simp [hEp, hEm]
    -- G' as a double sum
    have h1 : d t = ∑ i ∈ range (M0 M), ∑ j ∈ r, s.p i t * s.p j t *
        ((((i:ℝ)+1) * s.z i t) * (2 * (cosh (l * (φ M (i+1) - φ M j)) - cosh (l * (φ M i - φ M j))))) := by
      simp only [hd, hEp, hEm, GSol.Ex, ← hr]
      rw [sum_mul, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have e : ∀ u v : ℝ, (exp (l*u) - exp (l*v)) * exp (-(l * φ M j)) + exp (l * φ M j) * (exp (-(l*u)) - exp (-(l*v)))
          = 2 * (cosh (l * (u - φ M j)) - cosh (l * (v - φ M j))) := by
        intro u v
        have k : ∀ u : ℝ, 2 * cosh (l * (u - φ M j))
            = exp (l*u) * exp (-(l * φ M j)) + exp (l * φ M j) * exp (-(l*u)) := by
          intro u
          rw [cosh_eq, ← exp_add, ← exp_add]
          rw [show l * (u - φ M j) = l*u + -(l * φ M j) by ring,
            show -(l*u + -(l * φ M j)) = l * φ M j + -(l*u) by ring]
          ring
        rw [mul_sub 2, k u, k v]; ring
      rw [← e]; ring
    have h2 : d t ≤ 2 * θ' * M * (α * (exp l - 1 - l) * C + l * U) := by
      have h3 : d t ≤ ∑ i ∈ range (M0 M), ∑ j ∈ r, 2 * θ' * M * (s.p i t * s.p j t *
          (α * (exp l - 1 - l) * cosh (Δ i j) + l * (zt i * sinh (Δ i j)))) := by
        rw [h1]
        refine sum_le_sum fun i hi => sum_le_sum fun j _ => ?_
        have hi' := mem_range.1 hi
        by_cases hpi : s.p i t = 0
        · simp [hpi]
        have hsup := s.p_supp hw hwθ hM htT hpi
        set h := θ' * M / ((i:ℝ)+1) with hh
        have h0 : 0 < h := div_pos (mul_pos hθ' (by linarith)) (by positivity)
        have h1' : h ≤ 1 := by
          rw [hh, div_le_one (by positivity)]
          have : (θ - 1/100) * (M:ℝ) ≤ (θ-w)*M := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          unfold θ at this hsup
          unfold θ'; linarith
        have hΔs : l * (φ M (i+1) - φ M j) = Δ i j + l * h := by
          simp only [hΔ, hh, ← φ_succ]; ring
        have hz : zt i = s.z i t := if_pos hi'
        have jb := jump_bound (a := Δ i j) hl0.le h0 h1' (s.z_nonneg hw i t) (s.z_bounds hw i t).2
        rw [hΔs, hz, show l * (φ M i - φ M j) = Δ i j from rfl]
        have hfac : ((i:ℝ)+1) = θ' * M / h := by
          rw [hh]; field_simp
        have := mul_le_mul_of_nonneg_left jb
          (show 0 ≤ 2 * θ' * M * (s.p i t * s.p j t) by
            have := hp i; have := hp j; unfold θ'; positivity)
        rw [hfac]
        calc s.p i t * s.p j t * (θ' * M / h * s.z i t * (2 * (cosh (Δ i j + l * h) - cosh (Δ i j))))
            = 2 * θ' * M * (s.p i t * s.p j t) * (s.z i t * (cosh (Δ i j + l * h) - cosh (Δ i j)) / h) := by
              ring
          _ ≤ _ := this
          _ = _ := by ring
      refine h3.trans ?_
      have h4 : ∑ i ∈ range (M0 M), ∑ j ∈ r, 2 * θ' * M * (s.p i t * s.p j t *
          (α * (exp l - 1 - l) * cosh (Δ i j) + l * (zt i * sinh (Δ i j))))
          ≤ ∑ i ∈ r, ∑ j ∈ r, 2 * θ' * M * (s.p i t * s.p j t *
          (α * (exp l - 1 - l) * cosh (Δ i j) + l * (zt i * sinh (Δ i j)))) := by
        refine sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ _)) (fun i hi hni => ?_)
        have : zt i = 0 := if_neg (fun h => hni (mem_range.2 h))
        refine sum_nonneg fun j _ => ?_
        rw [this, zero_mul, mul_zero, add_zero]
        have := hp i
        have := hp j
        have : 0 ≤ exp l - 1 - l := by linarith [add_one_le_exp l]
        have : 0 ≤ α := by unfold α; norm_num
        have := (cosh_pos (Δ i j)).le
        unfold θ'
        positivity
      refine h4.trans (le_of_eq ?_)
      rw [hC, hU]
      simp only [mul_sum, mul_add, sum_add_distrib]
      congr 1 <;> exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have hUsym : 2 * U = ∑ i ∈ r, ∑ j ∈ r, s.p i t * s.p j t * ((zt i - zt j) * sinh (Δ i j)) := by
      have : U = ∑ i ∈ r, ∑ j ∈ r, s.p i t * s.p j t * (-(zt j) * sinh (Δ i j)) := by
        rw [hU, sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        have : Δ j i = -(Δ i j) := by simp only [hΔ]; ring
        rw [this, sinh_neg]; ring
      rw [two_mul]
      conv_lhs => arg 2; rw [this]
      rw [hU, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    -- pairwise bound
    set E := exp (l * (26/100 * M)) with hE
    have hpair : ∀ i ∈ r, ∀ j ∈ r, s.p i t * s.p j t * ((zt i - zt j) * sinh (Δ i j)) ≤
        - (s.p i t * s.p j t * (|s.At i t - s.At j t| * sinh (l * |φ M i - φ M j|)))
        + 2 * η * (s.p i t * s.p j t * sinh (l * |φ M i - φ M j|))
        + 2 * E * (s.p i t * s.p j t * ((if i = M0 M then 1 else 0) + (if j = M0 M then 1 else 0))) := by
      intro i hi j hj
      have hi' : i ≤ M0 M := by simpa [hr, Nat.lt_succ_iff] using hi
      have hj' : j ≤ M0 M := by simpa [hr, Nat.lt_succ_iff] using hj
      by_cases hpp : s.p i t * s.p j t = 0
      · simp [hpp]
      have hpi : s.p i t ≠ 0 := left_ne_zero_of_mul hpp
      have hpj : s.p j t ≠ 0 := right_ne_zero_of_mul hpp
      set f := sinh (l * |φ M i - φ M j|) with hf
      have hf0 : 0 ≤ f := sinh_nonneg_iff.2 (mul_nonneg hl0.le (abs_nonneg _))
      have hfE : f ≤ E := by
        have h1 := s.spread hw hw1 hM htT hi' hj' hpi hpj
        have h2 : sinh (l * |φ M i - φ M j|) ≤ exp (l * |φ M i - φ M j|) := by
          rw [sinh_eq]
          have := (exp_pos (l * |φ M i - φ M j|)).le
          have := (exp_pos (-(l * |φ M i - φ M j|))).le
          linarith
        exact h2.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 hl0.le))
      have hbd : ∀ a ≤ M0 M, 0 ≤ s.cdf a t ∧ s.cdf a t ≤ 1 := by
        intro a ha
        have h0 := s.cdf_mono hw hwθ htT (Nat.zero_le a)
        have h1 := s.cdf_mono hw hwθ htT (show a ≤ M0 M + 1 by omega)
        simp only [s.cdf_zero] at h0
        simp only [show s.cdf (M0 M + 1) t = 1 by simp [GSol.cdf]] at h1
        exact ⟨h0, h1⟩
      have hDJ : βs ≤ D t - J := hβD t ht
      have hD2 := (D_bounds htT).2
      have hJ : J = 9/10 := by unfold J α eps; norm_num
      have Atb : ∀ a ≤ M0 M, y1 t - D t ≤ s.At a t ∧ s.At a t ≤ y1 t := by
        intro a ha
        have c1 := hbd a ha
        have c2 : 0 ≤ s.cdf (a+1) t ∧ s.cdf (a+1) t ≤ 1 := by
          have h0 := s.cdf_mono hw hwθ htT (Nat.zero_le (a+1))
          have h1 := s.cdf_mono hw hwθ htT (show a+1 ≤ M0 M + 1 by omega)
          simp only [s.cdf_zero] at h0
          simp only [show s.cdf (M0 M + 1) t = 1 by simp [GSol.cdf]] at h1
          exact ⟨h0, h1⟩
        have k1 : 0 ≤ D t - J := hβ.le.trans hDJ
        have k2 : 0 ≤ J := by rw [hJ]; norm_num
        have m1 := mul_le_of_le_one_right k1 c2.2
        have m2 := mul_le_of_le_one_right k2 c1.2
        have m3 := mul_nonneg k1 c2.1
        have m4 := mul_nonneg k2 c1.1
        unfold GSol.At; constructor <;> linarith
      have hAtanti : ∀ a b, a ≤ b → b ≤ M0 M → s.At b t ≤ s.At a t := by
        intro a b hab hb
        have c1 := s.cdf_mono hw hwθ htT hab
        have c2 := s.cdf_mono hw hwθ htT (show a+1 ≤ b+1 by omega)
        have k1 : 0 ≤ D t - J := hβ.le.trans hDJ
        have k2 : 0 ≤ J := by rw [hJ]; norm_num
        have m1 := mul_le_mul_of_nonneg_left c2 k1
        have m2 := mul_le_mul_of_nonneg_left c1 k2
        unfold GSol.At; linarith
      have key : (zt i - zt j) * sinh (Δ i j) ≤
          -(|s.At i t - s.At j t| * f) + 2*η*f
            + 2 * E * ((if i = M0 M then (1:ℝ) else 0) + (if j = M0 M then 1 else 0)) := by
        -- reduce to j <= i by symmetry
        suffices H : ∀ a b : ℕ, a ≤ M0 M → b ≤ M0 M → b ≤ a → s.p a t ≠ 0 → s.p b t ≠ 0 →
            sinh (l * |φ M a - φ M b|) ≤ E →
            (zt a - zt b) * sinh (Δ a b) ≤ -(|s.At a t - s.At b t| * sinh (l * |φ M a - φ M b|))
              + 2*η*sinh (l * |φ M a - φ M b|)
              + 2 * E * ((if a = M0 M then (1:ℝ) else 0) + (if b = M0 M then 1 else 0)) by
          rcases le_total j i with h | h
          · exact H i j hi' hj' h hpi hpj hfE
          · have e1 : |φ M j - φ M i| = |φ M i - φ M j| := abs_sub_comm _ _
            have := H j i hj' hi' h hpj hpi (by rw [e1]; exact hfE)
            have e2 : Δ j i = -(Δ i j) := by simp only [hΔ]; ring
            rw [e1, e2, sinh_neg, abs_sub_comm (s.At j t)] at this
            linear_combination this
        intro a b ha hb hab hpa hpb hfab
        set g := sinh (l * |φ M a - φ M b|) with hg
        have hg0 : 0 ≤ g := sinh_nonneg_iff.2 (mul_nonneg hl0.le (abs_nonneg _))
        have hφ := φ_mono M hab
        have hΔg : sinh (Δ a b) = g := by
          simp only [hg, hΔ, abs_of_nonneg (sub_nonneg.2 hφ)]
        rw [hΔg]
        have hAt := hAtanti b a hab ha
        rw [abs_of_nonpos (sub_nonpos.2 hAt)]
        have herr : ∀ c < M0 M, c ≤ M → |s.z c t - s.At c t| ≤ η := by
          intro c hc hcM
          rw [s.z_eq hcM htT, s.At_of_lt hc]
          exact hP t ht c hcM
        have hM0M : M0 M ≤ M := by unfold M0; omega
        have hηnn : 0 ≤ η := by
          have := hP t ht 0 (Nat.zero_le _)
          exact (abs_nonneg _).trans this
        rcases ha.lt_or_eq with haM | haM
        · have hbM : b < M0 M := lt_of_le_of_lt hab haM
          have za : zt a = s.z a t := if_pos haM
          have zb : zt b = s.z b t := if_pos hbM
          have ea := abs_le.1 (herr a haM (haM.le.trans hM0M))
          have eb := abs_le.1 (herr b hbM (hbM.le.trans hM0M))
          rw [za, zb, if_neg haM.ne, if_neg hbM.ne]
          have : s.z a t - s.z b t ≤ (s.At a t - s.At b t) + 2*η := by linarith [ea.2, eb.1]
          have := mul_le_mul_of_nonneg_right this hg0
          linear_combination this
        · have za : zt a = 0 := if_neg (by omega)
          have zb0 : 0 ≤ zt b := by
            simp only [hzt]; split
            · exact s.z_nonneg hw _ _
            · exact le_rfl
          rw [za, if_pos haM]
          have h1 : (0 - zt b) * g ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hg0
          have h2 : -(s.At a t - s.At b t) ≥ -(-(0:ℝ)) - 0 ∨ True := Or.inr trivial
          have h3 : s.At b t - s.At a t ≤ 2 := by
            have u := (Atb b hb).2
            have v := (Atb a ha).1
            rw [hJ] at hD2
            linarith
          have h4 : (s.At b t - s.At a t) * g ≤ 2 * E :=
            mul_le_mul h3 hfab hg0 (by norm_num)
          have h5 : (0:ℝ) ≤ (if b = M0 M then (1:ℝ) else 0) := by split <;> norm_num
          have h6 : 0 ≤ 2 * η * g := mul_nonneg (mul_nonneg (by norm_num) hηnn) hg0
          have h7 : 0 ≤ E := (exp_pos _).le
          have h8 := mul_nonneg h7 h5
          linear_combination h1 + h4 + h6 + 2 * h8
      have := mul_le_mul_of_nonneg_left key (mul_nonneg (hp i) (hp j))
      linear_combination this
    -- median inequality
    have hmed : βs/3 * Sf ≤ ∑ i ∈ r, ∑ j ∈ r, s.p i t * s.p j t *
        (|s.At i t - s.At j t| * sinh (l * |φ M i - φ M j|)) := by
      have hφm := φ_mono M
      refine median_third r (fun i => s.p i t) (fun i => (i:ℝ)) (fun i => s.At i t)
        (fun i j => sinh (l * |φ M i - φ M j|)) hβ (fun i _ => hp i) (by rw [hr]; exact s.sum_p_one t)
        (fun i j => sinh_nonneg_iff.2 (mul_nonneg hl0.le (abs_nonneg _)))
        (fun i j => by simp only [abs_sub_comm]) (fun i => by simp) ?_
        (fun i j k => min i j ≤ k ∧ k ≤ max i j) ?_ ?_ ?_
      · intro i j a b h1 h2 h3
        have h1' : i ≤ a := by exact_mod_cast h1
        have h2' : a ≤ b := by exact_mod_cast h2
        have h3' : b ≤ j := by exact_mod_cast h3
        refine sinh_le_sinh.2 (mul_le_mul_of_nonneg_left ?_ hl0.le)
        have u := hφm h1'
        have v := hφm h2'
        have x := hφm h3'
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · intro i j k h1 h2
        have h1' : i ≤ k := by exact_mod_cast h1
        have h2' : k ≤ j := by exact_mod_cast h2
        exact ⟨le_trans (min_le_left _ _) h1', le_trans h2' (le_max_right _ _)⟩
      · intro i j k h
        rwa [min_comm, max_comm]
      · intro i hi j hj hij
        have hi' : i ≤ M0 M := by simpa [hr, Nat.lt_succ_iff] using hi
        have hj' : j ≤ M0 M := by simpa [hr, Nat.lt_succ_iff] using hj
        suffices H : ∀ a b, a < b → b ≤ M0 M →
            βs * ∑ k ∈ r, (if a ≤ k ∧ k ≤ b then s.p k t else 0) ≤ s.At a t - s.At b t by
          rcases Nat.lt_or_gt_of_ne hij with h | h
          · have := H i j h hj'
            simp only [min_eq_left h.le, max_eq_right h.le]
            exact this.trans (le_abs_self _)
          · have := H j i h hi'
            simp only [min_eq_right h.le, max_eq_left h.le]
            rw [abs_sub_comm]
            exact this.trans (le_abs_self _)
        intro a b hab hb
        have hmass : ∑ k ∈ r, (if a ≤ k ∧ k ≤ b then s.p k t else 0) = s.cdf (b+1) t - s.cdf a t := by
          have e : r.filter (fun k => a ≤ k ∧ k ≤ b) = Finset.Ico a (b+1) := by
            ext k
            simp only [hr, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
            omega
          rw [← sum_filter, e, sum_Ico_eq_sub _ (by omega), s.sum_p, s.sum_p]
        rw [hmass]
        have c0 := s.cdf_mono hw hwθ htT (show a+1 ≤ b by omega)
        have c1 := s.cdf_mono hw hwθ htT (Nat.le_succ a)
        have c2 := s.cdf_mono hw hwθ htT (Nat.le_succ b)
        have c3 := s.cdf_mono hw hwθ htT hab.le
        have c4 := s.cdf_mono hw hwθ htT (show a+1 ≤ b+1 by omega)
        simp only [Nat.succ_eq_add_one] at c0 c1 c2 c3 c4
        have k1 : βs ≤ D t - J := hβD t ht
        have m1 := mul_le_mul_of_nonneg_right k1 (sub_nonneg.2 c4)
        have m2 := mul_le_mul_of_nonneg_right hβJ (sub_nonneg.2 c3)
        have m3 := mul_le_mul_of_nonneg_left (show s.cdf (b+1) t - s.cdf a t ≤
          (s.cdf (b+1) t - s.cdf (a+1) t) + (s.cdf b t - s.cdf a t) by linarith) hβ.le
        unfold GSol.At; linear_combination m1 + m2 + m3
    have hbadsum : ∑ i ∈ r, ∑ j ∈ r, s.p i t * s.p j t *
        ((if i = M0 M then (1:ℝ) else 0) + (if j = M0 M then 1 else 0)) = 2 * s.p (M0 M) t := by
      have hm : M0 M ∈ r := by rw [hr]; exact self_mem_range_succ _
      have e : ∀ i j, s.p i t * s.p j t * ((if i = M0 M then (1:ℝ) else 0) + (if j = M0 M then 1 else 0))
          = (if i = M0 M then s.p i t else 0) * s.p j t + s.p i t * (if j = M0 M then s.p j t else 0) := by
        intro i j; split <;> split <;> ring
      simp only [e, sum_add_distrib, ← sum_mul_sum, sum_ite_eq', if_pos hm]
      rw [hr, s.sum_p_one]; ring
    have h5 : 2 * U ≤ -(βs/3 * Sf) + 2*η*Sf + 4 * E * πM M := by
      rw [hUsym]
      refine (sum_le_sum fun i hi => sum_le_sum fun j hj => hpair i hi j hj).trans ?_
      have e : ∑ i ∈ r, ∑ j ∈ r, (-(s.p i t * s.p j t * (|s.At i t - s.At j t| * sinh (l * |φ M i - φ M j|)))
            + 2 * η * (s.p i t * s.p j t * sinh (l * |φ M i - φ M j|))
            + 2 * E * (s.p i t * s.p j t * ((if i = M0 M then 1 else 0) + (if j = M0 M then 1 else 0))))
          = -(∑ i ∈ r, ∑ j ∈ r, s.p i t * s.p j t * (|s.At i t - s.At j t| * sinh (l * |φ M i - φ M j|)))
            + 2 * η * Sf + 2 * E * (∑ i ∈ r, ∑ j ∈ r, s.p i t * s.p j t *
              ((if i = M0 M then (1:ℝ) else 0) + (if j = M0 M then 1 else 0))) := by
        simp only [hSf, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
      rw [e, hbadsum]
      have htail := s.tail hw hwθ hM htT
      have := mul_le_mul_of_nonneg_left htail (show 0 ≤ 4 * E by rw [hE]; positivity)
      linear_combination hmed + this
    have hSG : G t ≤ Sf := by
      have h6 : ∀ i j : ℕ, cosh (Δ i j) ≤ 1 + sinh (l * |φ M i - φ M j|) := by
        intro i j
        have e : cosh (Δ i j) = cosh (l * |φ M i - φ M j|) := by
          rw [← cosh_abs]; simp only [hΔ, abs_mul, abs_of_pos hl0]
        rw [e]
        have h0 : 0 ≤ l * |φ M i - φ M j| := mul_nonneg hl0.le (abs_nonneg _)
        have := exp_le_one_iff.2 (neg_nonpos.2 h0)
        have := cosh_sub_sinh (l * |φ M i - φ M j|)
        linarith
      have h7 : C ≤ ∑ i ∈ r, ∑ j ∈ r, (s.p i t * s.p j t + s.p i t * s.p j t * sinh (l * |φ M i - φ M j|)) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        have := mul_le_mul_of_nonneg_left (h6 i j) (mul_nonneg (hp i) (hp j))
        linear_combination this
      have h8 : ∑ i ∈ r, ∑ j ∈ r, s.p i t * s.p j t = 1 := by
        rw [← sum_mul_sum, hr, s.sum_p_one]; ring
      simp only [sum_add_distrib] at h7
      simp only [sum_add_distrib, h8] at h7
      rw [← hSf, hCG] at h7
      linarith
    have hSf0 : 0 ≤ Sf := sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hp i) (hp j)) (sinh_nonneg_iff.2 (mul_nonneg hl0.le (abs_nonneg _)))
    have hC0 : 0 ≤ C := sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hp i) (hp j)) (cosh_pos _).le
    have hexp : α * (exp l - 1 - l) ≤ l * (βs/24) := by
      have h9 := Real.abs_exp_sub_one_sub_id_le (x := l) (by rw [abs_of_pos hl0]; exact hl1)
      have h10 := (le_abs_self _).trans h9
      have e : l * (βs/24) = 2 * l^2 := by rw [hl]; ring
      rw [e]; unfold α; linarith
    have h11 : 2 * θ' * M * (α * (exp l - 1 - l) * C + l * U)
        = θ' * M * (2 * (α * (exp l - 1 - l)) * C + l * (2*U)) := by ring
    have h12 : 2 * (α * (exp l - 1 - l)) * C ≤ l * (βs/12 * C) := by
      have := mul_le_mul_of_nonneg_right hexp hC0
      linear_combination 2 * this
    have h13 : 2 * U ≤ -(βs/6 * Sf) + 4 * E * πM M := by
      have := mul_le_mul_of_nonneg_right (show 2*η ≤ βs/6 by linarith) hSf0
      linear_combination h5 + this
    have h14 : 4 * E * πM M ≤ βs/12 * (1/10) := by
      have := (div_le_iff₀ hβ).1 hbad
      rw [hE]; linear_combination (1/12) * this
    have h15 : 2 * (α * (exp l - 1 - l)) * C + l * (2*U) ≤ l * (βs/12 * (11/10 - G t)) := by
      have a1 := mul_le_mul_of_nonneg_left h13 hl0.le
      have a2 := mul_le_mul_of_nonneg_left h14 hl0.le
      have a3 := mul_le_mul_of_nonneg_left hSG (mul_nonneg hl0.le (show 0 ≤ βs/12 by positivity))
      rw [hCG] at h12 ⊢
      linear_combination h12 + a1 + a2 + 2 * a3
    refine h2.trans ?_
    rw [h11]
    refine (mul_le_mul_of_nonneg_left h15 (by positivity)).trans (le_of_eq ?_)
    rw [hκ]; ring
  -- initial value
  have hG0 : G 0 ≤ exp (l * (w*M+1)) := by
    have h0T : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, T_pos.le⟩
    have h1 : Ep 0 * Em 0 ≤ exp (l * (w*M+1)) := by
      have e : Ep 0 * Em 0 = ∑ i ∈ r, ∑ j ∈ r, s.p i 0 * s.p j 0 * cosh (l * (φ M i - φ M j)) := by
        rw [hr, s.cosh_sum]
      have h2 : ∑ i ∈ r, ∑ j ∈ r, s.p i 0 * s.p j 0 * cosh (l * (φ M i - φ M j))
          ≤ ∑ i ∈ r, ∑ j ∈ r, s.p i 0 * s.p j 0 * exp (l * (w*M+1)) := by
        refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
        have hi' : i ≤ M0 M := by simpa [hr, Nat.lt_succ_iff] using hi
        have hj' : j ≤ M0 M := by simpa [hr, Nat.lt_succ_iff] using hj
        by_cases hpp : s.p i 0 * s.p j 0 = 0
        · simp [hpp]
        have hpi : s.p i 0 ≠ 0 := left_ne_zero_of_mul hpp
        have hpj : s.p j 0 ≠ 0 := right_ne_zero_of_mul hpp
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (s.p_nonneg hw hwθ i h0T)
          (s.p_nonneg hw hwθ j h0T))
        have key : ∀ a b : ℕ, a ≤ b → (θ-w)*M - 1 < a → (b:ℝ) < θ*M → φ M b - φ M a ≤ w*M+1 := by
          intro a b hab ha hb
          have h1 : φ M b - φ M a ≤ ((b:ℝ) - a) := by
            clear hb
            induction b, hab using Nat.le_induction with
            | base => simp
            | succ n hn ih =>
              have h3 := φ_succ M n
              have : θ' * M / ((n:ℝ)+1) ≤ 1 := by
                rw [div_le_one (by positivity)]
                have hn' : (a:ℝ) ≤ n := by exact_mod_cast hn
                have : (θ - 1/100) * (M:ℝ) ≤ (θ-w)*M :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                unfold θ at this ha
                unfold θ'; linarith
              push_cast; linarith
          linarith
        have si := s.p_supp hw hwθ hM h0T hpi
        have sj := s.p_supp hw hwθ hM h0T hpj
        have ti := s.p_init_supp hw hwθ hM hi' hpi
        have tj := s.p_init_supp hw hwθ hM hj' hpj
        have habs : |φ M i - φ M j| ≤ w*M+1 := by
          rcases le_total i j with h | h
          · have := key i j h si tj
            have := φ_mono M h
            rw [abs_le]; constructor <;> linarith
          · have := key j i h sj ti
            have := φ_mono M h
            rw [abs_le]; constructor <;> linarith
        have h3 : cosh (l * (φ M i - φ M j)) ≤ exp (|l * (φ M i - φ M j)|) := by
          rw [← cosh_abs, cosh_eq]
          have := exp_le_exp.2 (show -|l * (φ M i - φ M j)| ≤ |l * (φ M i - φ M j)| by
            linarith [abs_nonneg (l * (φ M i - φ M j))])
          linarith
        refine h3.trans (exp_le_exp.2 ?_)
        rw [abs_mul, abs_of_pos hl0]
        exact mul_le_mul_of_nonneg_left habs hl0.le
      have h4 : ∑ i ∈ r, ∑ j ∈ r, s.p i 0 * s.p j 0 * exp (l * (w*M+1)) = exp (l * (w*M+1)) := by
        simp only [← sum_mul]
        rw [← sum_mul_sum, hr, s.sum_p_one]; ring
      rw [e]; exact h2.trans h4.le
    simp only [hG]; linarith
  -- Gronwall
  intro τ hτ
  have hτ1 : 0 ≤ 24*w/(θ'*βs) := by positivity
  have hτS : τ ∈ Icc 0 S := ⟨hτ1.trans hτ.1, hτ.2⟩
  set C0 := exp (l * (w*M+1)) with hC0
  have := le_zero_of_deriv (C := -(κ*M)) (a := 0) (b := S)
    (v := fun t => G t - 11/10 - C0 * exp (-(κ*M)*t))
    (v' := fun t => d t - C0 * (exp (-(κ*M)*t) * -(κ*M)))
    (fun t _ => by
      have h2 : HasDerivAt (fun t => exp (-(κ*M)*t)) (exp (-(κ*M)*t) * -(κ*M)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-(κ*M))).exp
      exact (((hGd t).sub_const _).sub (h2.const_mul C0)).hasDerivWithinAt) ?_ ?_ τ hτS
  · have h1 : C0 * exp (-(κ*M)*τ) ≤ 1 := by
      rw [hC0, ← exp_add, exp_le_one_iff]
      have h2 : κ * M * (24*w/(θ'*βs)) = 2 * l * (w*M) := by
        rw [hκ]; field_simp; ring
      have h3 := mul_le_mul_of_nonneg_left hτ.1 (show 0 ≤ κ * M by positivity)
      have h4 := mul_le_mul_of_nonneg_left hB.wM hl0.le
      linarith
    have h5 : G τ = Ep τ * Em τ - 1 := rfl
    try simp only at this
    show Ep τ * Em τ ≤ 31/10
    linarith
  · simp only [mul_zero, exp_zero, mul_one]
    linarith
  · intro t ht _
    have := hineq t ht
    linear_combination this

end ShortProof

end

/-! ### Part 3 -/
section

set_option linter.all false

namespace ShortProof

open Set Real Finset Filter
open scoped NNReal Topology

variable {R : Ramp} {w : ℝ} {M : ℕ} (s : GSol R w M)

/-! ## Section 5: speed of the front -/

/-- E[z_I 1{I < M0}] -/
noncomputable def GSol.Ez (s : GSol R w M) (τ : ℝ) : ℝ := ∑ i ∈ Finset.range (M0 M), s.p i τ * s.z i τ
/-- mu = E phi(min(I,M0)) -/
noncomputable def GSol.μ (s : GSol R w M) (τ : ℝ) : ℝ := s.Ex (φ M) τ

lemma GSol.μ_deriv (τ : ℝ) : HasDerivAt s.μ (θ' * M * s.Ez τ) τ := by
  refine (s.Ex_deriv (φ M) τ).congr_deriv ?_
  unfold GSol.Ez
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [φ_succ]; field_simp

lemma M0_le (hM : 100 ≤ M) : M0 M ≤ M := by unfold M0; omega

/-- (S) -/
lemma GSol.speed (hw : 0 < w) (hwθ : w ≤ θ) (hM : 100 ≤ M) {η S : ℝ} (hP : s.P η S) (hS : S ≤ T)
    {τ : ℝ} (hτ : τ ∈ Icc 0 S) :
    (y0 τ + y1 τ)/2 + (J - D τ/2) * s.q τ - η - 2 * πM M ≤ s.Ez τ := by
  have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans hS⟩
  have hM0M := M0_le hM
  have hηnn : 0 ≤ η := (abs_nonneg _).trans (hP τ hτ 0 (Nat.zero_le _))
  have hsum : ∑ i ∈ Finset.range (M0 M), s.p i τ ≤ 1 := by
    have h := s.sum_p_one τ
    rw [sum_range_succ] at h
    have := s.p_nonneg hw hwθ (M0 M) hτT
    linarith
  have h1 : ∑ i ∈ Finset.range (M0 M), s.p i τ * (s.At i τ - η) ≤ s.Ez τ := by
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (s.p_nonneg hw hwθ i hτT)
    have hi' := mem_range.1 hi
    have hiM : i ≤ M := hi'.le.trans hM0M
    have h := (abs_le.1 (hP τ hτ i hiM)).1
    rw [s.z_eq hiM hτT, s.At_of_lt hi']
    unfold GSol.err at h; linarith
  have h2 : ∑ i ∈ Finset.range (M0 M), s.p i τ * (s.At i τ - η)
      = s.Ex (fun i => s.At i τ) τ - s.p (M0 M) τ * s.At (M0 M) τ
        - η * ∑ i ∈ Finset.range (M0 M), s.p i τ := by
    unfold GSol.Ex
    rw [sum_range_succ, mul_sum]
    simp only [mul_sub, sum_sub_distrib]
    have : ∑ i ∈ Finset.range (M0 M), s.p i τ * η = ∑ i ∈ Finset.range (M0 M), η * s.p i τ :=
      sum_congr rfl fun i _ => mul_comm _ _
    rw [this]; ring
  have h3 : s.p (M0 M) τ * s.At (M0 M) τ ≤ 2 * πM M := by
    have hA : s.At (M0 M) τ ≤ 2 := by
      have c1 : 0 ≤ s.cdf (M0 M) τ := by
        have := s.cdf_mono hw hwθ hτT (Nat.zero_le (M0 M))
        simpa [s.cdf_zero] using this
      have c2 : 0 ≤ s.cdf (M0 M+1) τ := by simp [GSol.cdf]
      have d := (D_bounds hτT).1
      have y := y1_le hτ.1
      have hJ : J = 9/10 := by unfold J α eps; norm_num
      have m1 := mul_nonneg (sub_nonneg.2 d) c2
      have m2 := mul_nonneg (show 0 ≤ J by rw [hJ]; norm_num) c1
      unfold α at y
      unfold GSol.At; linarith
    have ht := s.tail hw hwθ hM hτT
    have p0 := s.p_nonneg hw hwθ (M0 M) hτT
    have := mul_le_mul_of_nonneg_left hA p0
    linarith
  have h4 := mul_le_mul_of_nonneg_left hsum hηnn
  rw [h2, s.Ex_At] at h1
  linarith

/-- the crude form of (S) -/
lemma GSol.speed_low (hw : 0 < w) (hwθ : w ≤ θ) (hM : 100 ≤ M) {η S : ℝ} (hP : s.P η S) (hS : S ≤ T)
    {τ : ℝ} (hτ : τ ∈ Icc 0 S) : (y0 τ + y1 τ)/2 - η - 2 * πM M ≤ s.Ez τ := by
  have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans hS⟩
  have h := s.speed hw hwθ hM hP hS hτ
  have q0 : 0 ≤ s.q τ := sum_nonneg fun _ _ => sq_nonneg _
  have := (D_bounds hτT).2
  have := mul_nonneg (show 0 ≤ J - D τ/2 by linarith) q0
  linarith

lemma y_bounds {τ : ℝ} (hτ : τ ∈ Icc 0 T) : y0 τ ≤ 1/5 ∧ 11/10 ≤ y1 τ := by
  constructor
  · simpa [eps] using y0_le hτ.1
  · have h2 : τ ≤ 4/5 := hτ.2
    unfold y1 α
    rw [le_div_iff₀ (by linarith [hτ.1])]
    linarith

lemma yT_bounds {τ : ℝ} (hτ : τ ∈ Icc 0 T) : 129/100 ≤ y0 τ + y1 τ := by
  have h0 : y0 T ≤ y0 τ := by
    unfold y0 eps
    have := hτ.1
    have := hτ.2
    gcongr
  have h1 : y1 T ≤ y1 τ := by
    unfold y1 α
    have := hτ.1
    have := hτ.2
    gcongr
  have e0 : y0 T = 5/27 := by unfold y0 eps T; norm_num
  have e1 : y1 T = 10/9 := by unfold y1 α T; norm_num
  rw [e0] at h0; rw [e1] at h1
  linarith

/-! ## Jensen and the two tails (consequences of Lemma D) -/

lemma GSol.jensen (hw : 0 < w) (hwθ : w ≤ θ) {τ : ℝ} (hτ : τ ∈ Icc 0 T) (c : ℝ) :
    exp (c * s.μ τ) ≤ s.Ex (fun i => exp (c * φ M i)) τ := by
  have h : ∀ i, s.p i τ * (exp (c * s.μ τ) * (1 + c * (φ M i - s.μ τ))) ≤ s.p i τ * exp (c * φ M i) := by
    intro i
    refine mul_le_mul_of_nonneg_left ?_ (s.p_nonneg hw hwθ i hτ)
    have h1 := add_one_le_exp (c * (φ M i - s.μ τ))
    have h2 := mul_le_mul_of_nonneg_left h1 (exp_pos (c * s.μ τ)).le
    rw [← exp_add] at h2
    have e : c * s.μ τ + c * (φ M i - s.μ τ) = c * φ M i := by ring
    rw [e] at h2
    linarith
  have h3 := sum_le_sum (s := Finset.range (M0 M + 1)) (fun i _ => h i)
  have e : ∑ i ∈ Finset.range (M0 M + 1), s.p i τ * (exp (c * s.μ τ) * (1 + c * (φ M i - s.μ τ)))
      = exp (c * s.μ τ) * ((∑ i ∈ Finset.range (M0 M + 1), s.p i τ) * (1 - c * s.μ τ)
          + c * ∑ i ∈ Finset.range (M0 M + 1), s.p i τ * φ M i) := by
    rw [sum_mul, mul_sum, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have eμ : ∑ i ∈ Finset.range (M0 M + 1), s.p i τ * φ M i = s.μ τ := rfl
  rw [e, s.sum_p_one, eμ] at h3
  have e2 : 1 * (1 - c * s.μ τ) + c * s.μ τ = 1 := by ring
  rw [e2, mul_one] at h3
  exact h3

/-- h(L) = 3.1 exp(-l L) -/
noncomputable def hL (l L : ℝ) : ℝ := 31/10 * exp (-(l*L))

lemma GSol.tails (hw : 0 < w) (hwθ : w ≤ θ) (hM : 100 ≤ M) {τ l L : ℝ} (hτ : τ ∈ Icc 0 T)
    (hl : 0 ≤ l) (hπ : πM M ≤ hL l L)
    (hAB : s.Ex (fun i => exp (l * φ M i)) τ * s.Ex (fun i => exp (-(l * φ M i))) τ ≤ 31/10) :
    (∀ k ≤ M, φ M k ≤ s.μ τ - L → s.Ψ (k+1) τ ≤ hL l L ∨ M0 M ≤ k) ∧
    (∀ k ≤ M, s.μ τ + L ≤ φ M k → 1 - s.Ψ k τ ≤ hL l L) := by
  set Ep := s.Ex (fun i => exp (l * φ M i)) τ with hEp
  set Em := s.Ex (fun i => exp (-(l * φ M i))) τ with hEm
  have p0 : ∀ i, 0 ≤ s.p i τ := fun i => s.p_nonneg hw hwθ i hτ
  have J1 := s.jensen hw hwθ hτ l
  have J2 := s.jensen hw hwθ hτ (-l)
  have eq2 : (fun i => exp (-l * φ M i)) = fun i => exp (-(l * φ M i)) := by
    funext i; rw [neg_mul]
  rw [eq2, ← hEm] at J2
  rw [← hEp] at J1
  have Ep0 : 0 ≤ Ep := (exp_pos _).le.trans J1
  have Em0 : 0 ≤ Em := (exp_pos _).le.trans J2
  -- E exp(+-l (X - mu)) <= 3.1
  have up : exp (-(l * s.μ τ)) * Ep ≤ 31/10 := by
    rw [show -(l * s.μ τ) = -l * s.μ τ by ring]
    have := mul_le_mul_of_nonneg_right J2 Ep0
    linarith
  have dn : exp (l * s.μ τ) * Em ≤ 31/10 := (mul_le_mul_of_nonneg_right J1 Em0).trans hAB
  have markov : ∀ (S : Finset ℕ) (g : ℕ → ℝ), S ⊆ Finset.range (M0 M + 1) → (∀ i, 0 ≤ g i) →
      (∀ i ∈ S, l * L ≤ g i) → ∑ i ∈ S, s.p i τ ≤ exp (-(l*L)) * ∑ i ∈ Finset.range (M0 M + 1), s.p i τ * exp (g i) := by
    intro S g hS hg h
    rw [mul_sum]
    refine (sum_le_sum fun i hi => ?_).trans (sum_le_sum_of_subset_of_nonneg hS fun i _ _ =>
      mul_nonneg (exp_pos _).le (mul_nonneg (p0 i) (exp_pos _).le))
    have h1 : 1 ≤ exp (-(l*L)) * exp (g i) := by
      rw [← exp_add]; exact one_le_exp (by linarith [h i hi])
    have := mul_le_mul_of_nonneg_left h1 (p0 i)
    linarith
  constructor
  · intro k hk hφ
    by_cases hk0 : M0 M ≤ k
    · exact Or.inr hk0
    push Not at hk0
    refine Or.inl ?_
    have e : s.Ψ (k+1) τ = ∑ i ∈ Finset.range (k+1), s.p i τ := by
      rw [s.sum_p]; unfold GSol.cdf; rw [if_pos (by omega)]
    have hS : Finset.range (k+1) ⊆ Finset.range (M0 M + 1) := range_mono (by omega)
    have hq : ∑ i ∈ Finset.range (k+1), s.p i τ
        ≤ exp (-(l*L)) * ∑ i ∈ Finset.range (M0 M + 1), s.p i τ * exp (l * s.μ τ + -(l * φ M i)) := by
      rw [mul_sum]
      refine (sum_le_sum fun i hi => ?_).trans (sum_le_sum_of_subset_of_nonneg hS fun i _ _ =>
        mul_nonneg (exp_pos _).le (mul_nonneg (p0 i) (exp_pos _).le))
      have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have h2 := mul_le_mul_of_nonneg_left ((φ_mono M hik).trans hφ) hl
      have h1 : 1 ≤ exp (-(l*L)) * exp (l * s.μ τ + -(l * φ M i)) := by
        rw [← exp_add]; exact one_le_exp (by linarith)
      have := mul_le_mul_of_nonneg_left h1 (p0 i)
      linarith
    have e2 : ∑ i ∈ Finset.range (M0 M + 1), s.p i τ * exp (l * s.μ τ + -(l * φ M i))
        = exp (l * s.μ τ) * Em := by
      rw [hEm]; unfold GSol.Ex
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [exp_add]; ring
    rw [e2] at hq
    rw [e]
    refine hq.trans ?_
    unfold hL
    have := mul_le_mul_of_nonneg_left dn (exp_pos (-(l*L))).le
    linarith
  · intro k hk hφ
    by_cases hk0 : k ≤ M0 M
    swap
    · push Not at hk0
      have h1 := s.Ψ_mono hw hwθ hτ hk0.le
      have h2 := s.tail hw hwθ hM hτ
      rw [s.p_M0] at h2
      simp only at h1
      linarith
    have e : 1 - s.Ψ k τ = ∑ i ∈ Finset.Ico k (M0 M + 1), s.p i τ := by
      rw [sum_Ico_eq_sub _ (by omega), s.sum_p_one, s.sum_p]
      unfold GSol.cdf; rw [if_pos hk0]
    have hS : Finset.Ico k (M0 M + 1) ⊆ Finset.range (M0 M + 1) := by
      intro i hi
      exact Finset.mem_range.2 (Finset.mem_Ico.1 hi).2
    have hq : ∑ i ∈ Finset.Ico k (M0 M + 1), s.p i τ
        ≤ exp (-(l*L)) * ∑ i ∈ Finset.range (M0 M + 1), s.p i τ * exp (-(l * s.μ τ) + l * φ M i) := by
      rw [mul_sum]
      refine (sum_le_sum fun i hi => ?_).trans (sum_le_sum_of_subset_of_nonneg hS fun i _ _ =>
        mul_nonneg (exp_pos _).le (mul_nonneg (p0 i) (exp_pos _).le))
      have hik : k ≤ i := (Finset.mem_Ico.1 hi).1
      have h2 := mul_le_mul_of_nonneg_left (hφ.trans (φ_mono M hik)) hl
      have h1 : 1 ≤ exp (-(l*L)) * exp (-(l * s.μ τ) + l * φ M i) := by
        rw [← exp_add]; exact one_le_exp (by linarith)
      have := mul_le_mul_of_nonneg_left h1 (p0 i)
      linarith
    have e2 : ∑ i ∈ Finset.range (M0 M + 1), s.p i τ * exp (-(l * s.μ τ) + l * φ M i)
        = exp (-(l * s.μ τ)) * Ep := by
      rw [hEp]; unfold GSol.Ex
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [exp_add]; ring
    rw [e2] at hq
    rw [e]
    refine hq.trans ?_
    unfold hL
    have := mul_le_mul_of_nonneg_left up (exp_pos (-(l*L))).le
    linarith

/-! ## Lemma E: the second chain leaves the front quickly -/

/-- continuous window: 1 where |phi(k) - mu| <= L, 0 where >= 2L -/
noncomputable def GSol.χ (s : GSol R w M) (L : ℝ) (k : ℕ) (σ : ℝ) : ℝ :=
  max 0 (min 1 (2 - |φ M k - s.μ σ| / L))

lemma GSol.χ_cont (L : ℝ) (k : ℕ) : Continuous (s.χ L k) := by
  have : Continuous s.μ := continuous_iff_continuousAt.2 fun t => (s.μ_deriv t).continuousAt
  unfold GSol.χ; fun_prop

lemma GSol.χ_bounds (L : ℝ) (k : ℕ) (σ : ℝ) : 0 ≤ s.χ L k σ ∧ s.χ L k σ ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- the occupation function of the window: U_k' = k z_k (U_{k-1} - U_k) + chi_k, U_k(tau1) = 0 -/
noncomputable def GSol.U (s : GSol R w M) (L τ1 : ℝ) : ℕ → ℝ → ℝ
  | 0 => linSol (fun _ => 0) (s.χ L 0) τ1 0
  | n+1 => linSol (fun t => ((n+1:ℕ):ℝ) * s.z (n+1) t)
      (fun t => ((n+1:ℕ):ℝ) * s.z (n+1) t * GSol.U s L τ1 n t + s.χ L (n+1) t) τ1 0

lemma GSol.U_cont (L τ1 : ℝ) : ∀ k, Continuous (s.U L τ1 k) := by
  intro k
  induction k with
  | zero =>
    exact continuous_iff_continuousAt.2 fun t =>
      (linSol_deriv (continuous_const (y := (0:ℝ))) (s.χ_cont L 0) τ1 0 t).continuousAt
  | succ n ih =>
    have h1 : Continuous (fun t => ((n+1:ℕ):ℝ) * s.z (n+1) t) := continuous_const.mul (s.z_cont _)
    exact continuous_iff_continuousAt.2 fun t =>
      (linSol_deriv h1 ((h1.mul ih).add (s.χ_cont L _)) τ1 0 t).continuousAt

lemma GSol.U_deriv (L τ1 : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (s.U L τ1 k)
      ((k:ℝ) * s.z k t * (s.U L τ1 (k-1) t - s.U L τ1 k t) + s.χ L k t) t := by
  cases k with
  | zero =>
    have h := linSol_deriv (continuous_const (y := (0:ℝ))) (s.χ_cont L 0) τ1 0 t
    refine h.congr_deriv ?_
    simp
  | succ n =>
    have h1 : Continuous (fun t => ((n+1:ℕ):ℝ) * s.z (n+1) t) := continuous_const.mul (s.z_cont _)
    have h := linSol_deriv h1 ((h1.mul (s.U_cont L τ1 n)).add (s.χ_cont L (n+1))) τ1 0 t
    refine h.congr_deriv ?_
    have e : linSol (fun t => ((n+1:ℕ):ℝ) * s.z (n+1) t)
        ((fun t => ((n+1:ℕ):ℝ) * s.z (n+1) t) * s.U L τ1 n + s.χ L (n+1)) τ1 0 t = s.U L τ1 (n+1) t := rfl
    rw [e]
    simp only [Nat.add_sub_cancel, Pi.add_apply, Pi.mul_apply]; ring

lemma GSol.U_init (L τ1 : ℝ) (k : ℕ) : s.U L τ1 k τ1 = 0 := by
  cases k <;> exact linSol_init _ _ _ _

lemma GSol.U_nonneg (hw : 0 < w) (L τ1 S : ℝ) : ∀ k, ∀ t ∈ Icc τ1 S, 0 ≤ s.U L τ1 k t := by
  intro k
  induction k with
  | zero =>
    intro t ht
    have := le_zero_of_deriv (C := 0) (a := τ1) (b := S) (v := fun t => -(s.U L τ1 0 t))
      (v' := fun t => -(((0:ℕ):ℝ) * s.z 0 t * (s.U L τ1 (0-1) t - s.U L τ1 0 t) + s.χ L 0 t))
      (fun t _ => (s.U_deriv L τ1 0 t).neg.hasDerivWithinAt) (by simp [s.U_init])
      (fun t _ _ => by
        have := (s.χ_bounds L 0 t).1
        simp only [Nat.cast_zero, zero_mul, zero_add]; linarith) t ht
    linarith
  | succ n ih =>
    intro t ht
    have := le_zero_of_deriv (C := 0) (a := τ1) (b := S) (v := fun t => -(s.U L τ1 (n+1) t))
      (v' := fun t => -(((n+1:ℕ):ℝ) * s.z (n+1) t * (s.U L τ1 n t - s.U L τ1 (n+1) t) + s.χ L (n+1) t))
      (fun t _ => (s.U_deriv L τ1 (n+1) t).neg.hasDerivWithinAt) (by simp [s.U_init])
      (fun t ht hpos => by
        have h1 := (s.χ_bounds L (n+1) t).1
        have h2 := ih t ht
        have h3 : 0 ≤ ((n+1:ℕ):ℝ) * s.z (n+1) t := mul_nonneg (Nat.cast_nonneg _) (s.z_nonneg hw _ _)
        have h4 := mul_nonneg h3 (show 0 ≤ s.U L τ1 n t - s.U L τ1 (n+1) t by linarith)
        linarith) t ht
    linarith

/-- what Lemma E needs -/
structure EHyp (s : GSol R w M) (η l L τ1 S : ℝ) : Prop where
  hw : 0 < w
  hw1 : w ≤ 1/100
  M100 : 100 ≤ M
  P : s.P η S
  S_le : S ≤ T
  τ1_pos : 0 ≤ τ1
  τ1S : τ1 ≤ S
  l0 : 0 ≤ l
  L70 : 70 ≤ L
  h2 : 2 * hL l L ≤ η
  pi_h : πM M ≤ hL l L
  eta : η ≤ 1/100
  pi_small : πM M ≤ 1/1000
  width : ∀ τ ∈ Icc τ1 S,
    s.Ex (fun i => exp (l * φ M i)) τ * s.Ex (fun i => exp (-(l * φ M i))) τ ≤ 31/10

lemma GSol.Ez_low {η l L τ1 S : ℝ} (H : EHyp s η l L τ1 S) {τ : ℝ} (hτ : τ ∈ Icc 0 S) :
    (y0 τ + y1 τ)/2 - η - 2*πM M ≤ s.Ez τ ∧ 3/5 ≤ s.Ez τ := by
  have hwθ : w ≤ θ := H.hw1.trans (by unfold θ; norm_num)
  have h := s.speed_low H.hw hwθ H.M100 H.P H.S_le hτ
  have y := yT_bounds (τ := τ) ⟨hτ.1, hτ.2.trans H.S_le⟩
  have := H.eta
  have := H.pi_small
  exact ⟨h, by linarith⟩

lemma GSol.lemmaE {η l L τ1 S : ℝ} (H : EHyp s η l L τ1 S) :
    ∀ k ≤ M, ∀ τ ∈ Icc τ1 S,
      s.U L τ1 k τ ≤ 2 * (10*L/(θ'*M)) * exp (20*L/θ') := by
  have hw := H.hw
  have hwθ : w ≤ θ := H.hw1.trans (by unfold θ; norm_num)
  have hM := H.M100
  have hM' : (100:ℝ) ≤ M := by exact_mod_cast hM
  have hθ' : 0 < θ' := by unfold θ'; norm_num
  have hθM : 0 < θ' * M := mul_pos hθ' (by linarith)
  have hL0 : 0 < L := by linarith [H.L70]
  have hτ1S := H.τ1S
  have hST := H.S_le
  have toT : ∀ t ∈ Icc τ1 S, t ∈ Icc 0 T := fun t ht => ⟨H.τ1_pos.trans ht.1, ht.2.trans hST⟩
  have to0 : ∀ t ∈ Icc τ1 S, t ∈ Icc 0 S := fun t ht => ⟨H.τ1_pos.trans ht.1, ht.2⟩
  -- the maximum A
  set F : ℝ → ℝ := fun t => (Finset.range (M+1)).sup' nonempty_range_add_one (fun k => s.U L τ1 k t) with hF
  have hFc : Continuous F := Continuous.finset_sup'_apply _ (fun k _ => s.U_cont L τ1 k)
  obtain ⟨tm, htm, hmax⟩ := (isCompact_Icc (a := τ1) (b := S)).exists_isMaxOn
    (nonempty_Icc.2 hτ1S) hFc.continuousOn
  set A := F tm with hA
  have hUA : ∀ k ≤ M, ∀ t ∈ Icc τ1 S, s.U L τ1 k t ≤ A := by
    intro k hk t ht
    have h1 : s.U L τ1 k t ≤ F t := by
      simp only [hF]
      exact Finset.le_sup' (fun k => s.U L τ1 k t) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    exact h1.trans (hmax ht)
  have hA0 : 0 ≤ A := (s.U_nonneg hw L τ1 S 0 tm htm).trans (hUA 0 (Nat.zero_le _) tm htm)
  have hμmono : ∀ a b : ℝ, a ∈ Icc τ1 S → b ∈ Icc τ1 S → a ≤ b → θ' * M * (3/5) * (b - a) ≤ s.μ b - s.μ a := by
    intro a b ha hb hab
    have hm : MonotoneOn (fun t => s.μ t - θ' * M * (3/5) * t) (Icc τ1 S) := by
      have hd : ∀ t, HasDerivAt (fun t => s.μ t - θ' * M * (3/5) * t) (θ' * M * s.Ez t - θ' * M * (3/5)) t :=
        fun t => ((s.μ_deriv t).sub ((hasDerivAt_id t).const_mul (θ' * M * (3/5)))).congr_deriv (by ring)
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (continuous_iff_continuousAt.2 fun t => (hd t).continuousAt).continuousOn
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
      rw [(hd t).deriv]
      have h2 := (s.Ez_low H (to0 t (interior_subset ht))).2
      have := mul_le_mul_of_nonneg_left h2 hθM.le
      linarith
    have := hm ha hb hab
    simp only at this
    linarith
  -- (i) escape barrier
  set κ : ℝ := 1/10 with hκ
  have hesc : ∀ j ≤ M, ∀ t ∈ Icc τ1 S,
      s.U L τ1 j t ≤ A * exp (-κ * (φ M j - s.μ t - 2*L)) := by
    intro j
    induction j with
    | zero =>
      intro _ t ht
      refine (hUA 0 (Nat.zero_le _) t ht).trans (le_mul_of_one_le_right hA0 (one_le_exp ?_))
      have h0 : φ M 0 = 0 := by simp [φ]
      have : 0 ≤ s.μ t := by
        unfold GSol.μ GSol.Ex
        refine sum_nonneg fun i _ => mul_nonneg (s.p_nonneg hw hwθ i (toT t ht)) ?_
        unfold φ θ'
        exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
      rw [h0, hκ]; linarith
    | succ n ih =>
      intro hn t ht
      have ih := ih (by omega)
      have := le_zero_of_deriv (C := 0) (a := τ1) (b := S)
        (v := fun t => s.U L τ1 (n+1) t - A * exp (-κ * (φ M (n+1) - s.μ t - 2*L)))
        (v' := fun t => (((n+1:ℕ):ℝ) * s.z (n+1) t * (s.U L τ1 n t - s.U L τ1 (n+1) t) + s.χ L (n+1) t)
          - A * (exp (-κ * (φ M (n+1) - s.μ t - 2*L)) * (-κ * -(θ' * M * s.Ez t))))
        (fun t _ => by
          have h1 := s.U_deriv L τ1 (n+1) t
          simp only [Nat.add_sub_cancel] at h1
          have h2 := ((((s.μ_deriv t).const_sub (φ M (n+1))).sub_const (2*L)).const_mul (-κ)).exp
          exact (h1.sub (h2.const_mul A)).hasDerivWithinAt)
        (by
          have := mul_nonneg hA0 (exp_pos (-κ * (φ M (n+1) - s.μ τ1 - 2*L))).le
          rw [s.U_init]; linarith)
        (fun t ht hpos => by
          set B := A * exp (-κ * (φ M (n+1) - s.μ t - 2*L)) with hB
          have hUle := hUA (n+1) hn t ht
          have hB0 : 0 ≤ B := mul_nonneg hA0 (exp_pos _).le
          -- where v > 0, the state is above the window
          have hR : 2*L < φ M (n+1) - s.μ t := by
            by_contra hc
            push Not at hc
            have h1 : 1 ≤ exp (-κ * (φ M (n+1) - s.μ t - 2*L)) := by
              refine one_le_exp ?_
              rw [hκ]; linarith
            have h2 := le_mul_of_one_le_right hA0 h1
            linarith
          have hχ : s.χ L (n+1) t = 0 := by
            unfold GSol.χ
            refine max_eq_left (le_trans (min_le_right _ _) ?_)
            have : 2 ≤ |φ M (n+1) - s.μ t| / L := by
              rw [le_div_iff₀ hL0]
              exact le_trans hR.le (le_abs_self _)
            linarith
          have htT := toT t ht
          set h := θ' * M / ((n:ℝ)+1) with hh
          have hh0 : 0 < h := div_pos hθM (by positivity)
          -- mu >= phi(m), m = ceil(theta' M), hence n+1 > theta' M
          have hh1 : h ≤ 1 := by
            set m := ⌈θ' * (M:ℝ)⌉₊ with hm
            have hμm : φ M m ≤ s.μ t := by
              have h1 : ∑ i ∈ Finset.range (M0 M + 1), s.p i t * φ M m
                  ≤ ∑ i ∈ Finset.range (M0 M + 1), s.p i t * φ M i := by
                refine sum_le_sum fun i _ => ?_
                by_cases hp : s.p i t = 0
                · simp [hp]
                refine mul_le_mul_of_nonneg_left (φ_mono M ?_) (s.p_nonneg hw hwθ i htT)
                refine Nat.ceil_le.2 ?_
                have h2 := s.p_supp hw hwθ hM htT hp
                have : (θ - 1/100) * (M:ℝ) ≤ (θ-w)*M :=
                  mul_le_mul_of_nonneg_right (by linarith [H.hw1]) (by positivity)
                unfold θ at this h2
                unfold θ'; linarith
              rw [← sum_mul, s.sum_p_one, one_mul] at h1
              exact h1
            have hmn : m < n+1 := by
              by_contra hc
              push Not at hc
              have := φ_mono M hc
              linarith
            have h3 : θ' * (M:ℝ) ≤ n+1 := by
              refine (Nat.le_ceil _).trans ?_
              rw [← hm]; exact_mod_cast hmn.le
            rw [hh, div_le_one (by positivity)]; exact h3
          -- z is small above the window
          have hz : s.z (n+1) t ≤ y0 t + 2*η := by
            have htail := (s.tails hw hwθ hM htT H.l0 H.pi_h (H.width t ht)).2 (n+1) hn
              (by linarith)
            have hΨ1 := s.Ψ_mono hw hwθ htT (Nat.le_succ (n+1))
            simp only [Nat.succ_eq_add_one] at hΨ1
            have he := (abs_le.1 (H.P t (to0 t ht) (n+1) hn)).2
            rw [s.z_eq hn htT]
            unfold GSol.err GSol.Ah at he
            have d := D_bounds htT
            have hJ : J = 9/10 := by unfold J α eps; norm_num
            have m1 := mul_le_mul_of_nonneg_left hΨ1 (show 0 ≤ D t - J by linarith [d.1])
            have hP1 := s.Ψ_le_one hw hwθ (n+1) t htT
            have m2 := mul_le_mul (show D t ≤ 2 by rw [hJ] at d; linarith [d.2]) htail
              (show 0 ≤ 1 - s.Ψ (n+1) t by linarith) (by norm_num : (0:ℝ) ≤ 2)
            have ey : y0 t = y1 t - D t := by unfold D; ring
            have := H.h2
            linear_combination he + m1 + m2 + this - ey
          have hEz := (s.Ez_low H (to0 t ht)).1
          have y := y_bounds htT
          have hkey : (11/10) * s.z (n+1) t ≤ s.Ez t := by
            have := H.eta
            have := H.pi_small
            linarith
          have hBn : s.U L τ1 n t ≤ B * exp (κ * h) := by
            refine (ih t ht).trans (le_of_eq ?_)
            rw [hB, mul_assoc, ← exp_add]
            congr 2
            rw [hh, ← φ_succ]; ring
          have hexp : exp (κ * h) - 1 ≤ (11/10) * (κ * h) := by
            have h0 : 0 ≤ κ * h := by rw [hκ]; positivity
            have h1 : κ * h ≤ 1/10 := by rw [hκ]; linarith
            have h2 := Real.abs_exp_sub_one_sub_id_le (x := κ*h) (by rw [abs_of_nonneg h0]; exact h1.trans (by norm_num))
            have h3 := (le_abs_self _).trans h2
            have := mul_le_mul_of_nonneg_left h1 h0
            rw [sq] at h3
            linear_combination h3 + this
          have hz0 := s.z_nonneg hw (n+1) t
          have hk : (0:ℝ) ≤ ((n+1:ℕ):ℝ) * s.z (n+1) t := mul_nonneg (Nat.cast_nonneg _) hz0
          have m1 := mul_le_mul_of_nonneg_left hBn hk
          have m2 := mul_le_mul_of_nonneg_left hexp (mul_nonneg hk hB0)
          have eh : ((n+1:ℕ):ℝ) * h = θ' * M := by
            rw [hh]; push_cast; field_simp
          have m3 := mul_le_mul_of_nonneg_left hkey (show 0 ≤ B * κ * (θ' * M) by
            rw [hκ]; positivity)
          have eB : A * (exp (-κ * (φ M (n+1) - s.μ t - 2*L)) * (-κ * -(θ' * M * s.Ez t)))
              = B * κ * (θ' * M * s.Ez t) := by rw [hB]; ring
          rw [hχ, eB]
          have eb2 : ((n+1:ℕ):ℝ) * s.z (n+1) t * B * (11/10 * (κ * h))
              = B * κ * (θ' * M) * ((11/10) * s.z (n+1) t) := by rw [← eh]; ring
          have hv : 0 ≤ ((n+1:ℕ):ℝ) * s.z (n+1) t * (s.U L τ1 (n+1) t - B) :=
            mul_nonneg hk hpos.le
          linear_combination m1 + m2 + m3 + eb2 + hv) t ht
      linarith
  -- (ii) bound on the window
  set r := 10*L/(θ'*M) with hr
  set P := exp (-(20*L/θ')) with hPdef
  have hr0 : 0 < r := div_pos (by linarith) hθM
  have hP0 : 0 < P := exp_pos _
  have hP1 : P ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg (by linarith) hθ'.le))
  have hMαr : (M:ℝ) * α * r = 20*L/θ' := by
    have : (M:ℝ) ≠ 0 := by positivity
    rw [hr]; unfold α; field_simp; ring
  have hwin : ∀ k ≤ M, ∀ τ ∈ Icc τ1 S, |φ M k - s.μ τ| ≤ 2*L → s.U L τ1 k τ ≤ r + A * (1 - P/2) := by
    intro k hk τ hτ hR
    set σ0 := max τ1 (τ - r) with hσ0
    have hσ1 : τ1 ≤ σ0 := le_max_left _ _
    have hσ2 : σ0 ≤ τ := max_le hτ.1 (by linarith)
    have hσS : σ0 ∈ Icc τ1 S := ⟨hσ1, hσ2.trans hτ.2⟩
    have hdur : τ - σ0 ≤ r := by
      have := le_max_right τ1 (τ - r)
      rw [← hσ0] at this; linarith
    set c : ℝ := s.U L τ1 k σ0 - A with hc
    have hc0 : c ≤ 0 := by have := hUA k hk σ0 hσS; rw [hc]; linarith
    set kα : ℝ := (k:ℝ) * α with hkα
    have sub : ∀ t ∈ Icc σ0 τ, t ∈ Icc τ1 S := fun t ht => ⟨hσ1.trans ht.1, ht.2.trans hτ.2⟩
    have main := le_zero_of_deriv (C := 0) (a := σ0) (b := τ)
      (v := fun t => s.U L τ1 k t - (t - σ0) - A - c * exp (-kα*(t-σ0)))
      (v' := fun t => ((k:ℝ) * s.z k t * (s.U L τ1 (k-1) t - s.U L τ1 k t) + s.χ L k t) - 1
          - c * (exp (-kα*(t-σ0)) * -kα))
      (fun t _ => by
        have h1 := s.U_deriv L τ1 k t
        have h2 : HasDerivAt (fun t => exp (-kα*(t-σ0))) (exp (-kα*(t-σ0)) * -kα) t := by
          simpa using (((hasDerivAt_id t).sub_const σ0).const_mul (-kα)).exp
        have := ((h1.sub ((hasDerivAt_id t).sub_const σ0)).sub_const A).sub (h2.const_mul c)
        exact this.hasDerivWithinAt)
      (by simp [hc])
      (fun t ht hpos => by
        have htS := sub t ht
        have hχ := (s.χ_bounds L k t).2
        have hz0 := s.z_nonneg hw k t
        have hzα := (s.z_bounds hw k t).2
        have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
        have hkz : 0 ≤ (k:ℝ) * s.z k t := mul_nonneg hk0 hz0
        have hUm := hUA (k-1) (by omega) t htS
        have m1 := mul_le_mul_of_nonneg_left (show s.U L τ1 (k-1) t - s.U L τ1 k t
          ≤ A - s.U L τ1 k t by linarith) hkz
        set ex := exp (-kα*(t-σ0)) with hex
        have hex0 : 0 < ex := exp_pos _
        have m2 := mul_le_mul_of_nonneg_left hzα hk0
        have m3 := mul_nonneg (show 0 ≤ kα - (k:ℝ) * s.z k t by rw [hkα]; linarith)
          (mul_nonneg (neg_nonneg.2 hc0) hex0.le)
        have m4 := mul_nonneg hkz hpos.le
        have m5 := mul_nonneg hkz (sub_nonneg.2 ht.1)
        linear_combination m1 + hχ + m3 + m4 + m5)
      τ ⟨hσ2, le_rfl⟩
    try simp only at main
    have hdec : c * exp (-kα*(τ-σ0)) ≤ c * P := by
      refine mul_le_mul_of_nonpos_left (exp_le_exp.2 ?_) hc0
      have h1 : kα * (τ - σ0) ≤ (M:ℝ) * α * r := by
        have hα : (0:ℝ) ≤ α := by unfold α; norm_num
        exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hα) hdur
          (by linarith) (mul_nonneg (Nat.cast_nonneg _) hα)
      rw [hMαr] at h1; linarith
    have hfin : s.U L τ1 k τ ≤ r + A + c * P := by linarith
    have hAP : 0 ≤ A * P := mul_nonneg hA0 hP0.le
    rcases le_total (τ - r) τ1 with h | h
    · have : σ0 = τ1 := max_eq_left h
      have hc' : c = -A := by rw [hc, this, s.U_init]; ring
      rw [hc'] at hfin
      linear_combination hfin + (1/2) * hAP
    · have hσ : σ0 = τ - r := max_eq_right h
      have hμ := hμmono σ0 τ hσS hτ hσ2
      have e : τ - σ0 = r := by rw [hσ]; ring
      have er : θ' * M * r = 10 * L := by rw [hr]; field_simp
      rw [e] at hμ
      have hμ' : 6 * L ≤ s.μ τ - s.μ σ0 := by linear_combination hμ - (3/5) * er
      have hR' : 4*L ≤ φ M k - s.μ σ0 := by
        have := (abs_le.1 hR).1
        linarith
      have hUs := hesc k hk σ0 hσS
      have hsmall : exp (-κ * (φ M k - s.μ σ0 - 2*L)) ≤ 1/2 := by
        have h1 : -κ * (φ M k - s.μ σ0 - 2*L) ≤ -1 := by rw [hκ]; linarith [H.L70]
        refine (exp_le_exp.2 h1).trans ?_
        have h2 := Real.exp_one_gt_d9
        rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
        norm_num; linarith
      have hUh : s.U L τ1 k σ0 ≤ A * (1/2) := hUs.trans (mul_le_mul_of_nonneg_left hsmall hA0)
      have m := mul_le_mul_of_nonneg_right (show c ≤ -(A/2) by rw [hc]; linarith) hP0.le
      linear_combination hfin + m
  -- (iii) everywhere, then solve for A
  set Bd := r + A * (1 - P/2) with hBd
  have hBd0 : 0 ≤ Bd := add_nonneg hr0.le (mul_nonneg hA0 (by linarith))
  have hall : ∀ k ≤ M, ∀ t ∈ Icc τ1 S, s.U L τ1 k t ≤ Bd := by
    intro k
    induction k with
    | zero =>
      intro _ t ht
      have := le_zero_of_deriv (C := 0) (a := τ1) (b := S) (v := fun t => s.U L τ1 0 t - Bd)
        (v' := fun t => ((0:ℕ):ℝ) * s.z 0 t * (s.U L τ1 (0-1) t - s.U L τ1 0 t) + s.χ L 0 t)
        (fun t _ => ((s.U_deriv L τ1 0 t).sub_const Bd).hasDerivWithinAt)
        (by rw [s.U_init]; linarith)
        (fun t ht hpos => by
          have : s.χ L 0 t = 0 := by
            by_contra hc
            have hR : |φ M 0 - s.μ t| ≤ 2*L := by
              by_contra h
              push Not at h
              refine hc (max_eq_left (le_trans (min_le_right _ _) ?_))
              have : 2 ≤ |φ M 0 - s.μ t| / L := by rw [le_div_iff₀ hL0]; linarith
              linarith
            have := hwin 0 (Nat.zero_le _) t ht hR
            linarith
          simp [this]) t ht
      linarith
    | succ n ih =>
      intro hn t ht
      have ih := ih (by omega)
      have := le_zero_of_deriv (C := 0) (a := τ1) (b := S) (v := fun t => s.U L τ1 (n+1) t - Bd)
        (v' := fun t => ((n+1:ℕ):ℝ) * s.z (n+1) t * (s.U L τ1 n t - s.U L τ1 (n+1) t) + s.χ L (n+1) t)
        (fun t _ => by
          have h1 := s.U_deriv L τ1 (n+1) t
          simp only [Nat.add_sub_cancel] at h1
          exact (h1.sub_const Bd).hasDerivWithinAt)
        (by rw [s.U_init]; linarith)
        (fun t ht hpos => by
          have h0 : s.χ L (n+1) t = 0 := by
            by_contra hc
            have hR : |φ M (n+1) - s.μ t| ≤ 2*L := by
              by_contra h
              push Not at h
              refine hc (max_eq_left (le_trans (min_le_right _ _) ?_))
              have : 2 ≤ |φ M (n+1) - s.μ t| / L := by rw [le_div_iff₀ hL0]; linarith
              linarith
            have := hwin (n+1) hn t ht hR
            linarith
          have hk : (0:ℝ) ≤ ((n+1:ℕ):ℝ) * s.z (n+1) t :=
            mul_nonneg (Nat.cast_nonneg _) (s.z_nonneg hw _ _)
          have := mul_nonneg hk (show 0 ≤ s.U L τ1 (n+1) t - s.U L τ1 n t by
            have := ih t ht; linarith)
          rw [h0]; linarith) t ht
      linarith
  have hAB : A ≤ Bd := by
    have : F tm ≤ Bd := by
      simp only [hF]
      refine Finset.sup'_le _ _ (fun k hk => ?_)
      exact hall k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) tm htm
    exact this
  have hAr : A * P ≤ 2 * r := by rw [hBd] at hAB; linear_combination 2 * hAB
  have eP : exp (20*L/θ') * P = 1 := by rw [hPdef, ← exp_add, add_neg_cancel, exp_zero]
  intro k hk τ hτ
  refine (hUA k hk τ hτ).trans ?_
  have := mul_le_mul_of_nonneg_right hAr (exp_pos (20*L/θ')).le
  have e : A * P * exp (20*L/θ') = A := by
    rw [mul_assoc, mul_comm P, eP, mul_one]
  linarith

end ShortProof

end

/-! ### Part 4 -/
section

set_option linter.all false

namespace ShortProof

open Set Real Finset Filter
open scoped NNReal Topology

variable {R : Ramp} {w : ℝ} {M : ℕ} (s : GSol R w M)

/-! ## Section 6: the bootstrap -/

/-- |R| <= 7 h where delta <= h and the chain is below or above the point. -/
lemma GSol.Rem_bound (hw : 0 < w) (hwθ : w ≤ θ) (k : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    |s.Rem k τ| ≤ 7 ∧ ∀ h, (s.Ψ (k+1) τ ≤ h ∨ 1 - s.Ψ k τ ≤ h) → |s.Rem k τ| ≤ 7 * h := by
  have d := D_bounds hτ
  have hJ : J = 9/10 := by unfold J α eps; norm_num
  have y0' : 0 ≤ y1 τ := by
    unfold y1 α
    exact div_nonneg (by norm_num) (by linarith [hτ.1])
  have y2 := y1_le hτ.1
  have δ0 := s.δ_nonneg hw hwθ k τ hτ
  have P0 := s.Ψ_nonneg hw hwθ (k+1) hτ
  have P1 := s.Ψ_le_one hw hwθ (k+1) τ hτ
  have Q0 := s.Ψ_nonneg hw hwθ k hτ
  have hδP : s.δ k τ ≤ s.Ψ (k+1) τ := by unfold GSol.δ; linarith
  have hδQ : s.δ k τ ≤ 1 - s.Ψ k τ := by unfold GSol.δ; linarith
  unfold GSol.Rem
  set δ := s.δ k τ
  set P := s.Ψ (k+1) τ
  set d' := D τ
  rw [hJ] at d ⊢
  unfold α at y2
  have d1 : 9/10 ≤ d' := d.1
  have d2 : d' ≤ 9/5 := by linarith [d.2]
  have δ1 : δ ≤ 1 := hδP.trans P1
  have A : |y1 τ - d' * P| ≤ 2 := by
    have m1 := mul_le_mul d2 P1 P0 (by norm_num : (0:ℝ) ≤ 9/5)
    have m2 := mul_nonneg (show (0:ℝ) ≤ d' by linarith) P0
    rw [abs_le]; constructor <;> linarith
  have t1 : |d' * δ * (y1 τ - d' * P)| ≤ 18/5 * δ := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (show (0:ℝ) ≤ d' by linarith) δ0)]
    have m := mul_le_mul (mul_le_mul_of_nonneg_right d2 δ0) A (abs_nonneg _)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 9/5) δ0)
    linarith
  have t2a : 0 ≤ 9/10 * (d' - 9/10/2) * δ^2 :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
  have t2 : 9/10 * (d' - 9/10/2) * δ^2 ≤ 13/10 * δ := by
    have h1 : δ^2 ≤ δ := by
      rw [sq]; exact mul_le_of_le_one_left δ0 δ1
    have m := mul_le_mul (show 9/10 * (d' - 9/10/2) ≤ 13/10 by linarith) h1 (sq_nonneg _)
      (by norm_num : (0:ℝ) ≤ 13/10)
    exact m
  have dsq : d'^2 ≤ 324/100 := by
    have := pow_le_pow_left₀ (show (0:ℝ) ≤ d' by linarith) d2 2
    norm_num at this ⊢; linarith
  have t3a : 0 ≤ d'^2 * P * (1-P) / 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) P0) (by linarith)) (by norm_num)
  have t3 : ∀ u, P * (1-P) ≤ u → 0 ≤ u → d'^2 * P * (1-P) / 2 ≤ 81/50 * u := by
    intro u hu hu0
    have m := mul_le_mul dsq hu (mul_nonneg P0 (by linarith)) (by norm_num : (0:ℝ) ≤ 324/100)
    have e : d'^2 * P * (1-P) = d'^2 * (P * (1-P)) := by ring
    rw [e]; linarith
  have t1' := abs_le.1 t1
  have PP : P * (1-P) ≤ 1/4 := by
    have := sq_nonneg (P - 1/2)
    linarith
  constructor
  · have := t3 (1/4) PP (by norm_num)
    rw [abs_le]; constructor <;> linarith [t1'.1, t1'.2]
  · intro h hh
    have key : δ ≤ h ∧ P * (1-P) ≤ h := by
      rcases hh with hh | hh
      · refine ⟨hδP.trans hh, le_trans ?_ hh⟩
        exact mul_le_of_le_one_right P0 (by linarith)
      · refine ⟨hδQ.trans hh, le_trans ?_ hh⟩
        have hQP : s.Ψ k τ ≤ P := by
          have : 0 ≤ P - s.Ψ k τ := δ0
          linarith
        have := mul_le_of_le_one_left (show 0 ≤ 1-P by linarith) P1
        linarith
    have h0 : 0 ≤ h := δ0.trans key.1
    have := t3 h key.2 h0
    rw [abs_le]; constructor <;> linarith [t1'.1, t1'.2, key.1]

lemma GSol.c_nonneg (hw : 0 < w) (hwθ : w ≤ θ) {k : ℕ} (hk : k ≤ M) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    0 ≤ s.c k τ := by
  have d := D_bounds hτ
  have hZ := (s.Z_pos hw hk hτ).le
  have δ0 := s.δ_nonneg hw hwθ k τ hτ
  have hJ : J = 9/10 := by unfold J α eps; norm_num
  have hA : 0 ≤ s.Ah k τ := by
    have P1 := s.Ψ_le_one hw hwθ (k+1) τ hτ
    have Q1 := s.Ψ_le_one hw hwθ k τ hτ
    have m1 := mul_le_of_le_one_right (show 0 ≤ D τ - J by linarith [d.1]) P1
    have m2 := mul_le_of_le_one_right (show 0 ≤ J by rw [hJ]; norm_num) Q1
    have y := (y0_pos hτ.1).le
    unfold GSol.Ah D at *
    linarith
  unfold GSol.c
  have := mul_nonneg (show 0 ≤ D τ - J by linarith [d.1]) δ0
  linarith

/-- the barrier argument for e (replaces the Feynman-Kac formula) -/
lemma GSol.err_barrier (hw : 0 < w) (hwθ : w ≤ θ) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T)
    (B B' : ℕ → ℝ → ℝ)
    (hB : ∀ k ≤ M, ∀ t ∈ Set.Icc a b, HasDerivWithinAt (B k) (B' k t) (Set.Icc a b) t)
    (hB0 : ∀ k ≤ M, ∀ t ∈ Set.Icc a b, 0 ≤ B k t)
    (hinit : ∀ k ≤ M, |s.err k a| ≤ B k a)
    (hsup : ∀ k ≤ M, ∀ t ∈ Set.Icc a b,
      |s.Rem k t| + (k:ℝ) * s.Z k t * (B (k-1) t - B k t) ≤ B' k t) :
    ∀ k ≤ M, ∀ t ∈ Set.Icc a b, |s.err k t| ≤ B k t := by
  have sub : Set.Icc a b ⊆ Set.Icc 0 T := Icc_subset_Icc ha hb
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk t ht
    have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → σ * s.err k t - B k t ≤ 0 := by
      intro σ hσ
      have σabs : ∀ x : ℝ, σ * x ≤ |x| := by
        intro x
        rcases hσ with h | h <;> subst h
        · simpa using le_abs_self x
        · simpa using neg_le_abs x
      refine le_zero_of_deriv (C := 0) (a := a) (b := b) (v := fun t => σ * s.err k t - B k t)
        (v' := fun t => σ * ((k:ℝ) * s.Z k t * (s.err (k-1) t - s.err k t) - s.c k t * s.err k t
          - s.Rem k t) - B' k t)
        (fun u hu => (((s.lemmaC hw hwθ hk (sub hu)).mono sub).const_mul σ).sub (hB k hk u hu))
        (by have := σabs (s.err k a); have := hinit k hk; linarith) (fun u hu hpos => ?_) t ht
      have huT := sub hu
      have hc := s.c_nonneg hw hwθ hk huT
      have hZ := (s.Z_pos hw hk huT).le
      have hk0 : 0 ≤ (k:ℝ) * s.Z k u := mul_nonneg (Nat.cast_nonneg _) hZ
      have he : 0 ≤ σ * s.err k u := by
        have := hB0 k hk u hu; linarith
      have m1 := mul_nonneg hc he
      have m2 : (k:ℝ) * s.Z k u * (σ * s.err (k-1) u - σ * s.err k u)
          ≤ (k:ℝ) * s.Z k u * (B (k-1) u - B k u) := by
        by_cases h0 : k = 0
        · simp [h0]
        refine mul_le_mul_of_nonneg_left ?_ hk0
        have h1 := ih (k-1) (by omega) (by omega) u hu
        have h2 := (σabs (s.err (k-1) u)).trans h1
        linarith
      have m3 := σabs (-(s.Rem k u))
      rw [abs_neg] at m3
      have m4 := hsup k hk u hu
      rw [zero_mul]
      linear_combination m1 + m2 + m3 + m4
    have a1 := key 1 (Or.inl rfl)
    have a2 := key (-1) (Or.inr rfl)
    rw [abs_le]; constructor <;> linarith

lemma GSol.err_cont {k : ℕ} (hk : k ≤ M) (hw : 0 < w) (hwθ : w ≤ θ) : ContinuousOn (s.err k) (Set.Icc 0 T) :=
  fun τ hτ => (s.lemmaC hw hwθ hk hτ).continuousWithinAt

/-- beta = D(T) - J -/
noncomputable def β : ℝ := 7/270
/-- beta_s on [0,1/2]: D(1/2) - J -/
noncomputable def β2 : ℝ := 17/70
noncomputable def τ1 (w : ℝ) : ℝ := 24*w/(θ'*β)

lemma β_le_D {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) : β ≤ D τ - J := by
  have h1 := hτ.1
  have h2 : τ ≤ 4/5 := hτ.2
  have d0 : 0 < 1 + τ := by linarith
  have d1 : 0 < 1 + τ/10 := by linarith
  have e : D τ = (9/5) / ((1+τ)*(1+τ/10)) := by
    have e : D τ = 2/(1+τ) - (1/5)/(1+τ/10) := by
      unfold D y1 y0 α eps; congr 2 <;> ring
    rw [e]; field_simp; ring
  have eJ : J = 9/10 := by unfold J α eps; norm_num
  have : β + J ≤ D τ := by
    rw [e, eJ, le_div_iff₀ (mul_pos d0 d1)]
    unfold β; nlinarith
  linarith

lemma β2_le_D {τ : ℝ} (hτ : τ ∈ Set.Icc 0 (1/2)) : β2 ≤ D τ - J := by
  have h1 := hτ.1
  have h2 : τ ≤ 1/2 := hτ.2
  have d0 : 0 < 1 + τ := by linarith
  have d1 : 0 < 1 + τ/10 := by linarith
  have e : D τ = (9/5) / ((1+τ)*(1+τ/10)) := by
    have e : D τ = 2/(1+τ) - (1/5)/(1+τ/10) := by
      unfold D y1 y0 α eps; congr 2 <;> ring
    rw [e]; field_simp; ring
  have eJ : J = 9/10 := by unfold J α eps; norm_num
  have : β2 + J ≤ D τ := by
    rw [e, eJ, le_div_iff₀ (mul_pos d0 d1)]
    unfold β2; nlinarith
  linarith

lemma πM_tendsto : Tendsto πM atTop (𝓝 0) := by
  have h : Tendsto (fun M : ℕ => (M:ℝ)/625) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have := (tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul 2
  rw [mul_zero] at this
  refine this.congr (fun M => ?_)
  simp only [Function.comp, πM, neg_div]

lemma eventually_big (w : ℝ) (hw : 0 < w) {βs : ℝ} (hβ : 0 < βs) (hβ1 : βs ≤ 1/4) :
    ∀ᶠ M : ℕ in atTop, Big w M βs := by
  have h1 : ∀ᶠ M : ℕ in atTop, 100 ≤ M := eventually_ge_atTop 100
  have h2 : ∀ᶠ M : ℕ in atTop, 1 ≤ w * M := by
    have : Tendsto (fun M : ℕ => w * (M:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hw
    exact this.eventually_ge_atTop 1
  set γ := 1/625 - βs/48 * (26/100) with hγ
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  have h3 : ∀ᶠ M : ℕ in atTop, 48 * πM M * exp (βs/48 * (26/100 * M)) / βs ≤ 1/10 := by
    have h : Tendsto (fun M : ℕ => γ * (M:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hγ0
    have t := (tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul (96/βs)
    rw [mul_zero] at t
    refine (t.eventually_le_const (show (0:ℝ) < 1/10 by norm_num)).mono (fun M hM => ?_)
    refine le_trans (le_of_eq ?_) hM
    simp only [Function.comp, πM]
    have e : exp (-(γ * M)) = exp (-(M:ℝ)/625) * exp (βs/48 * (26/100 * M)) := by
      rw [← exp_add]; congr 1; rw [hγ]; ring
    rw [e]; ring
  filter_upwards [h1, h2, h3] with M a b c
  exact ⟨a, b, c⟩

lemma eventually_const_div (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop, c/(M:ℝ) ≤ ε :=
  (tendsto_const_div_atTop_nhds_zero_nat c).eventually_le_const hε

/-- the data of the bootstrap: L(eta) -/
def LOK (η L : ℝ) : Prop := 70 ≤ L ∧ hL (β/48) L ≤ η/100

lemma exists_L {η : ℝ} (hη : 0 < η) : ∃ L, LOK η L := by
  have hl : (0:ℝ) < β/48 := by unfold β; norm_num
  have h : Tendsto (fun L : ℝ => (β/48) * L) atTop atTop := tendsto_id.const_mul_atTop hl
  have t := (tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul (31/10)
  rw [mul_zero] at t
  obtain ⟨L, h1, h2⟩ := ((t.eventually_le_const (show (0:ℝ) < η/100 by positivity)).and
    (eventually_ge_atTop 70)).exists
  exact ⟨L, h2, h1⟩

/-- "M large" in the bootstrap -/
structure MBig (R : Ramp) (w η L : ℝ) (M : ℕ) : Prop where
  big : Big w M β
  pi_h : πM M ≤ hL (β/48) L
  pi_small : πM M ≤ 1/1000
  init : ∀ s : GSol R w M, ∀ k ≤ M, |s.err k 0| ≤ η/5
  occ : 7 * (2 * (10*L/(θ'*M)) * exp (20*L/θ')) ≤ η/5

lemma eventually_MBig (R : Ramp) {w η L : ℝ} (hw : 0 < w) (hwθ : w ≤ θ) (hη : 0 < η) :
    ∀ᶠ M : ℕ in atTop, MBig R w η L M := by
  have h1 := eventually_big w hw (βs := β) (by unfold β; norm_num) (by unfold β; norm_num)
  have h2 : ∀ᶠ M : ℕ in atTop, πM M ≤ hL (β/48) L :=
    πM_tendsto.eventually_le_const (by unfold hL; positivity)
  have h3 : ∀ᶠ M : ℕ in atTop, πM M ≤ 1/1000 := πM_tendsto.eventually_le_const (by norm_num)
  obtain ⟨Lc, hLc⟩ := R.lipschitz
  have h4 := eventually_const_div (J * Lc / w) (show 0 < η/5 by positivity)
  have h5 := eventually_const_div (7 * (2 * (10*L/θ') * exp (20*L/θ'))) (show 0 < η/5 by positivity)
  filter_upwards [h1, h2, h3, h4, h5, eventually_ge_atTop 100] with M a b c d e f
  refine ⟨a, b, c, fun s k hk => ?_, ?_⟩
  · have hM : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have hJ : J = 9/10 := by unfold J α eps; norm_num
    have δ0 := s.δ_nonneg hw hwθ k 0 ⟨le_rfl, T_pos.le⟩
    rw [s.err_init hw hwθ hk, abs_of_nonneg (mul_nonneg (by rw [hJ]; norm_num) δ0)]
    have hδ : s.δ k 0 ≤ Lc / w / M := by
      unfold GSol.δ
      rw [s.Ψ_init hw hwθ, s.Ψ_init hw hwθ]
      unfold Psi0
      have := hLc.dist_le_mul (((k:ℝ)/M - θ)/w) ((((k+1:ℕ):ℝ)/M - θ)/w)
      rw [Real.dist_eq, Real.dist_eq] at this
      have e : ((k:ℝ)/M - θ)/w - (((k+1:ℕ):ℝ)/M - θ)/w = -(1/w/M) := by
        push_cast; field_simp; ring
      rw [e, abs_neg, abs_of_nonneg (show (0:ℝ) ≤ 1/w/M by positivity)] at this
      have h := (le_abs_self _).trans this
      have e2 : (Lc:ℝ) * (1/w/M) = Lc / w / M := by ring
      rw [e2] at h
      linarith
    have := mul_le_mul_of_nonneg_left hδ (show 0 ≤ J by rw [hJ]; norm_num)
    have e3 : J * (Lc / w / M) = J * Lc / w / M := by ring
    linarith
  · have e2 : 7 * (2 * (10*L/(θ'*M)) * exp (20*L/θ'))
        = 7 * (2 * (10*L/θ') * exp (20*L/θ')) / M := by ring
    rw [e2]; exact e

/-- Proposition of section 6: (P) holds on all of [0,T]. -/
theorem GSol.bootstrap {η L : ℝ} (hw : 0 < w) (hw1 : w ≤ 1/100) (hη : 0 < η) (hη1 : η ≤ 1/1000)
    (hτ1 : 7 * τ1 w ≤ η/5) (hL' : LOK η L) (hM : MBig R w η L M) : s.P η T := by
  have hwθ : w ≤ θ := hw1.trans (by unfold θ; norm_num)
  have hM100 := hM.big.M100
  have hθ' : 0 < θ' := by unfold θ'; norm_num
  have hβ0 : 0 < β := by unfold β; norm_num
  have hτ10 : 0 ≤ τ1 w := by unfold τ1; positivity
  set h := hL (β/48) L with hh
  have h0 : 0 ≤ h := by rw [hh]; unfold hL; positivity
  have hh1 : h ≤ η/100 := hL'.2
  set m : ℝ → ℝ := fun t => (Finset.range (M+1)).sup' nonempty_range_add_one (fun k => |s.err k t|) with hm
  have hmc : ContinuousOn m (Set.Icc 0 T) :=
    ContinuousOn.finset_sup'_apply _ (fun k hk =>
      (s.err_cont (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hw hwθ).abs)
  have hmk : ∀ t k, k ≤ M → |s.err k t| ≤ m t := fun t k hk =>
    Finset.le_sup' (fun k => |s.err k t|) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  have hmle : ∀ t c, (∀ k ≤ M, |s.err k t| ≤ c) → m t ≤ c := fun t c hc =>
    Finset.sup'_le _ _ (fun k hk => hc k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
  have h0m : m 0 < η := lt_of_le_of_lt (hmle 0 _ (fun k hk => hM.init s k hk)) (by linarith)
  have main := cont_induction hmc h0m (fun S hS hP => by
    have hPS : s.P η S := fun t ht k hk => (hmk t k hk).trans (hP t ht)
    refine lt_of_le_of_lt (hmle S (4*η/5) (fun k hk => ?_)) (by linarith)
    set a := min (τ1 w) S with ha
    have ha0 : 0 ≤ a := le_min hτ10 hS.1
    have haS : a ≤ S := min_le_right _ _
    have haT : a ≤ T := haS.trans hS.2
    have haτ : a ≤ τ1 w := min_le_left _ _
    -- first stage: |e| <= eta/5 + 7 tau
    have st1 := s.err_barrier hw hwθ (a := 0) (b := a) le_rfl haT
      (fun _ t => η/5 + 7*t) (fun _ _ => 7)
      (fun k _ t _ => by
        have := ((hasDerivAt_id t).const_mul (7:ℝ)).const_add (η/5)
        simpa using this.hasDerivWithinAt)
      (fun k _ t ht => by have := ht.1; positivity)
      (fun k hk => by simpa using hM.init s k hk)
      (fun k _ t ht => by
        have := (s.Rem_bound hw hwθ k (τ := t) ⟨ht.1, ht.2.trans haT⟩).1
        simpa using this)
    rcases le_total S (τ1 w) with hc | hc
    · have eS : a = S := min_eq_right hc
      have := st1 k hk S ⟨hS.1, eS.ge⟩
      linarith
    have ea : a = τ1 w := min_eq_left hc
    have H : EHyp s η (β/48) L (τ1 w) S :=
      { hw := hw, hw1 := hw1, M100 := hM100, P := hPS, S_le := hS.2, τ1_pos := hτ10,
        τ1S := hc, l0 := by positivity, L70 := hL'.1,
        h2 := by rw [← hh]; linarith
        pi_h := hM.pi_h
        eta := by linarith
        pi_small := hM.pi_small
        width := fun t ht => by
          have hτ1e : τ1 w = 24*w/(θ'*β) := rfl
          exact s.lemmaD (βs := β) (η := η) (S := S) hw hw1 hβ0
            (by unfold β J α eps; norm_num) (by unfold β; norm_num) hS.2
            (fun u hu => β_le_D ⟨hu.1, hu.2.trans hS.2⟩) (by unfold β; linarith) hPS hM.big t
            (hτ1e ▸ ht) }
    have sub : ∀ t ∈ Set.Icc (τ1 w) S, t ∈ Set.Icc 0 T := fun t ht => ⟨hτ10.trans ht.1, ht.2.trans hS.2⟩
    have st2 := s.err_barrier hw hwθ (a := τ1 w) (b := S) hτ10 hS.2
      (fun k t => η/5 + 7 * τ1 w + 7*h*(t - τ1 w) + 7 * s.U L (τ1 w) k t)
      (fun k t => 7*h + 7 * ((k:ℝ) * s.z k t * (s.U L (τ1 w) (k-1) t - s.U L (τ1 w) k t) + s.χ L k t))
      (fun k _ t _ => by
        have h1 := (((hasDerivAt_id t).sub_const (τ1 w)).const_mul (7*h)).const_add (η/5 + 7*τ1 w)
        have h2 := (s.U_deriv L (τ1 w) k t).const_mul 7
        have := h1.add h2
        rw [mul_one] at this
        exact this.hasDerivWithinAt)
      (fun k _ t ht => by
        have h1 := s.U_nonneg hw L (τ1 w) S k t ht
        have h2 := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 7 by norm_num) h0) (sub_nonneg.2 ht.1)
        linarith)
      (fun k hk => by
        have := st1 k hk (τ1 w) ⟨hτ10, ea.ge⟩
        rw [s.U_init, sub_self]; linarith)
      (fun k hk t ht => by
        have htT := sub t ht
        have hR := s.Rem_bound hw hwθ k htT
        have hz : s.z k t = s.Z k t := s.z_eq hk htT
        have hbound : |s.Rem k t| ≤ 7*h + 7 * s.χ L k t := by
          by_cases hc : |φ M k - s.μ t| ≤ L
          · have : s.χ L k t = 1 := by
              have hL0 : 0 < L := by linarith [hL'.1]
              have : |φ M k - s.μ t| / L ≤ 1 := by rw [div_le_one hL0]; exact hc
              unfold GSol.χ
              rw [min_eq_left (by linarith), max_eq_right zero_le_one]
            rw [this]; linarith [hR.1]
          push Not at hc
          have key : |s.Rem k t| ≤ 7 * h := by
            refine hR.2 h ?_
            have tl := s.tails hw hwθ hM100 htT (show 0 ≤ β/48 by positivity) hM.pi_h (H.width t ht)
            rcases le_abs.1 hc.le with hc' | hc'
            · exact Or.inr (tl.2 k hk (by linarith))
            · rcases tl.1 k hk (by linarith) with h1 | h1
              · exact Or.inl h1
              · exfalso
                have h2 := φ_mono M h1
                have h3 : s.μ t ≤ φ M (M0 M) := by
                  have : ∑ i ∈ Finset.range (M0 M + 1), s.p i t * φ M i
                      ≤ ∑ i ∈ Finset.range (M0 M + 1), s.p i t * φ M (M0 M) :=
                    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
                      (φ_mono M (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
                      (s.p_nonneg hw hwθ i htT)
                  rw [← sum_mul, s.sum_p_one, one_mul] at this
                  exact this
                have hL0 : 0 < L := by linarith [hL'.1]
                linarith
          linarith [(s.χ_bounds L k t).1]
        rw [← hz]
        linear_combination hbound)
    have hU := s.lemmaE H k hk S ⟨hc, le_rfl⟩
    have := st2 k hk S ⟨hc, le_rfl⟩
    have hocc := hM.occ
    have hSb : 7*h*(S - τ1 w) ≤ η/5 := by
      have h1 : S - τ1 w ≤ 4/5 := by
        have : S ≤ 4/5 := hS.2
        linarith
      have := mul_le_mul (show 7*h ≤ 7*(η/100) by linarith) h1 (sub_nonneg.2 hc) (by positivity)
      linarith
    linarith)
  intro τ hτ k hk
  exact (hmk τ k hk).trans (main τ hτ)

/-! ## Section 7: the front bound -/

/-- the atom bound q = P(I = I') >= 1/(3(2K+1)) with K = 4013 on [tau1, 1/2] -/
lemma GSol.q_low {η : ℝ} (hw : 0 < w) (hw1 : w ≤ 1/100) (hη : η ≤ β2/12) (hP : s.P η T)
    (hB : Big w M β2) (hπ : πM M ≤ 1/1000) {t : ℝ} (ht : t ∈ Set.Icc (24*w/(θ'*β2)) (1/2)) :
    1/(3*8027) ≤ s.q t := by
  have hwθ : w ≤ θ := hw1.trans (by unfold θ; norm_num)
  have hM := hB.M100
  have hθ' : 0 < θ' := by unfold θ'; norm_num
  have hβ0 : 0 < β2 := by unfold β2; norm_num
  have h12 : (1/2:ℝ) ≤ T := by unfold T; norm_num
  have ht0 : t ∈ Set.Icc 0 (1/2) := by
    refine ⟨le_trans (by positivity) ht.1, ht.2⟩
  have htT : t ∈ Set.Icc 0 T := ⟨ht0.1, ht0.2.trans h12⟩
  have hAB := s.lemmaD (βs := β2) (η := η) (S := 1/2) hw hw1 hβ0
    (by unfold β2 J α eps; norm_num) (by unfold β2; norm_num) h12
    (fun u hu => β2_le_D hu) hη (fun u hu k hk => hP u ⟨hu.1, hu.2.trans h12⟩ k hk) hB t ht
  set l := β2/48 with hl
  have hl0 : 0 < l := by positivity
  set r := Finset.range (M0 M + 1) with hr
  have hp : ∀ i, 0 ≤ s.p i t := fun i => s.p_nonneg hw hwθ i htT
  rw [← s.cosh_sum l (φ M) t, ← hr] at hAB
  have pt : ∀ i ∈ r, ∀ j ∈ r, s.p i t * s.p j t ≤
      s.p i t * s.p j t * (if i ≤ j + 4013 ∧ j ≤ i + 4013 then 1 else 0)
      + s.p i t * s.p j t * cosh (l * (φ M i - φ M j)) / 7
      + s.p i t * s.p j t * ((if i = M0 M then 1 else 0) + (if j = M0 M then 1 else 0)) := by
    intro i hi j hj
    have hi' : i ≤ M0 M := by simpa [hr, Nat.lt_succ_iff] using hi
    have hj' : j ≤ M0 M := by simpa [hr, Nat.lt_succ_iff] using hj
    have pp := mul_nonneg (hp i) (hp j)
    have c0 := mul_nonneg pp (cosh_pos (l * (φ M i - φ M j))).le
    have i0 : (0:ℝ) ≤ if i ≤ j + 4013 ∧ j ≤ i + 4013 then 1 else 0 := by split <;> norm_num
    have m0 := mul_nonneg pp i0
    have key : (1:ℝ) ≤ (if i ≤ j + 4013 ∧ j ≤ i + 4013 then 1 else 0)
        + cosh (l * (φ M i - φ M j)) / 7
        + ((if i = M0 M then 1 else 0) + (if j = M0 M then 1 else 0)) := by
      have c1 := (cosh_pos (l * (φ M i - φ M j))).le
      have e1 : (0:ℝ) ≤ if i = M0 M then 1 else 0 := by split <;> norm_num
      have e2 : (0:ℝ) ≤ if j = M0 M then 1 else 0 := by split <;> norm_num
      by_cases h1 : i = M0 M
      · rw [if_pos h1]; linarith
      by_cases h2 : j = M0 M
      · rw [if_pos h2]; linarith
      by_cases h3 : i ≤ j + 4013 ∧ j ≤ i + 4013
      · rw [if_pos h3]; linarith
      have far : ∀ a b : ℕ, a + 4014 ≤ b → b ≤ M0 M → 7 ≤ cosh (l * (φ M b - φ M a)) := by
        intro a b hab hb
        have h4 := φ_gap (M := M) (i := a) (j := b) (by omega) (hb.trans (M0_le hM))
        have h5 : (4014:ℝ) ≤ (b:ℝ) - a := by
          have : ((a + 4014 : ℕ):ℝ) ≤ b := by exact_mod_cast hab
          push_cast at this; linarith
        have h6 : 264/100 ≤ l * (φ M b - φ M a) := by
          have h7 := mul_le_mul_of_nonneg_left h5 hθ'.le
          have h8 := mul_le_mul_of_nonneg_left (h7.trans h4) hl0.le
          refine le_trans ?_ h8
          rw [hl]; unfold β2 θ'; norm_num
        have h9 : (14:ℝ) ≤ exp (264/100) := by
          have e : (264/100:ℝ) = 1 + 1 + 64/100 := by norm_num
          rw [e, exp_add, exp_add]
          have a1 := Real.exp_one_gt_d9
          have a2 := Real.sum_le_exp_of_nonneg (x := 64/100) (by norm_num) 5
          norm_num [Finset.sum_range_succ, Nat.factorial] at a2
          have a3 : (27/10:ℝ) * 27182/10000 ≤ exp 1 * exp 1 := by
            have := mul_le_mul (show (2718281/1000000:ℝ) ≤ exp 1 by linarith)
              (show (2718281/1000000:ℝ) ≤ exp 1 by linarith) (by norm_num) (exp_pos 1).le
            linarith
          have a4 : (2718281/1000000:ℝ) * (2718281/1000000) ≤ exp 1 * exp 1 :=
            mul_le_mul (by linarith) (by linarith) (by norm_num) (exp_pos 1).le
          have a5 := mul_le_mul a4 a2 (by norm_num) (mul_nonneg (exp_pos 1).le (exp_pos 1).le)
          norm_num at a5 ⊢
          linarith
        have h10 := h9.trans (exp_le_exp.2 h6)
        rw [cosh_eq]
        have := (exp_pos (-(l * (φ M b - φ M a)))).le
        linarith
      have h7 : 7 ≤ cosh (l * (φ M i - φ M j)) := by
        rcases le_total i j with h | h
        · have := far i j (by omega) hj'
          rw [show l * (φ M i - φ M j) = -(l * (φ M j - φ M i)) by ring, cosh_neg]
          exact this
        · exact far j i (by omega) hi'
      linarith
    have := mul_le_mul_of_nonneg_left key pp
    linear_combination this
  have sum1 : ∑ i ∈ r, ∑ j ∈ r, s.p i t * s.p j t = 1 := by
    rw [← sum_mul_sum, hr, s.sum_p_one]; ring
  have hbadsum : ∑ i ∈ r, ∑ j ∈ r, s.p i t * s.p j t *
      ((if i = M0 M then (1:ℝ) else 0) + (if j = M0 M then 1 else 0)) = 2 * s.p (M0 M) t := by
    have hm : M0 M ∈ r := by rw [hr]; exact self_mem_range_succ _
    have e : ∀ i j, s.p i t * s.p j t * ((if i = M0 M then (1:ℝ) else 0) + (if j = M0 M then 1 else 0))
        = (if i = M0 M then s.p i t else 0) * s.p j t + s.p i t * (if j = M0 M then s.p j t else 0) := by
      intro i j; split <;> split <;> ring
    simp only [e, sum_add_distrib, ← sum_mul_sum, sum_ite_eq', if_pos hm]
    rw [hr, s.sum_p_one]; ring
  set near := ∑ i ∈ r, ∑ j ∈ r, s.p i t * s.p j t * (if i ≤ j + 4013 ∧ j ≤ i + 4013 then (1:ℝ) else 0)
    with hnear
  have big := sum_le_sum (s := r) (fun i hi => sum_le_sum (s := r) (fun j hj => pt i hi j hj))
  simp only [sum_add_distrib, ← Finset.sum_div] at big
  try simp only [sum_add_distrib] at hbadsum
  rw [sum1, ← hnear, hbadsum] at big
  have htail := s.tail hw hwθ hM htT
  have h13 : 1/3 ≤ near := by linarith
  -- near <= (2K+1) q
  have count : ∀ i, ∑ j ∈ r, (if i ≤ j + 4013 ∧ j ≤ i + 4013 then (1:ℝ) else 0) ≤ 8027 := by
    intro i
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have : (r.filter (fun j => i ≤ j + 4013 ∧ j ≤ i + 4013)).card ≤ (Finset.Icc (i - 4013) (i + 4013)).card := by
      refine card_le_card (fun j hj => ?_)
      rw [Finset.mem_filter] at hj
      exact Finset.mem_Icc.2 (by omega)
    rw [Nat.card_Icc] at this
    exact_mod_cast this.trans (by omega)
  have hsq : near ≤ 8027 * s.q t := by
    set ind : ℕ → ℕ → ℝ := fun i j => if i ≤ j + 4013 ∧ j ≤ i + 4013 then 1 else 0 with hind
    have ind0 : ∀ i j, 0 ≤ ind i j := fun i j => by simp only [hind]; split <;> norm_num
    have indsymm : ∀ i j, ind i j = ind j i := fun i j => by simp only [hind, and_comm]
    have half : ∑ i ∈ r, ∑ j ∈ r, (s.p i t)^2 * ind i j ≤ 8027 * s.q t := by
      unfold GSol.q
      rw [← hr, mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sum]
      have := mul_le_mul_of_nonneg_left (count i) (sq_nonneg (s.p i t))
      simp only [hind]; linarith
    have other : ∑ i ∈ r, ∑ j ∈ r, (s.p j t)^2 * ind i j = ∑ i ∈ r, ∑ j ∈ r, (s.p i t)^2 * ind i j := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [indsymm]
    have h1 : near ≤ ∑ i ∈ r, ∑ j ∈ r, ((s.p i t)^2 * ind i j / 2 + (s.p j t)^2 * ind i j / 2) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have h2 := mul_le_mul_of_nonneg_right (two_mul_le_add_sq (s.p i t) (s.p j t)) (ind0 i j)
      change s.p i t * s.p j t * ind i j ≤ _
      linear_combination (1/2) * h2
    simp only [sum_add_distrib, ← Finset.sum_div] at h1
    rw [other] at h1
    linarith
  linarith

/-- "M large" in section 7 -/
structure MBig7 (w L : ℝ) (M : ℕ) : Prop where
  big2 : Big w M β2
  pi8 : πM M ≤ 1/1000000000
  L1 : L/(θ'*M) ≤ 1/100000000
  L2 : L ≤ θ' * M * (3/5) * τ1 w
  M1 : 1/(M:ℝ) ≤ 1/1000000000

lemma eventually_MBig7 {w L : ℝ} (hw : 0 < w) : ∀ᶠ M : ℕ in atTop, MBig7 w L M := by
  have h1 := eventually_big w hw (βs := β2) (by unfold β2; norm_num) (by unfold β2; norm_num)
  have h2 : ∀ᶠ M : ℕ in atTop, πM M ≤ 1/1000000000 := πM_tendsto.eventually_le_const (by norm_num)
  have h3 := eventually_const_div (L/θ') (show (0:ℝ) < 1/100000000 by norm_num)
  have hθ' : 0 < θ' := by unfold θ'; norm_num
  have hβ0 : 0 < β := by unfold β; norm_num
  have h4 : ∀ᶠ M : ℕ in atTop, L ≤ θ' * M * (3/5) * τ1 w := by
    have : Tendsto (fun M : ℕ => (θ' * (3/5) * τ1 w) * (M:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by unfold τ1; positivity)
    refine (this.eventually_ge_atTop L).mono (fun M hM => le_trans hM (le_of_eq (by ring)))
  have h5 := eventually_const_div 1 (show (0:ℝ) < 1/1000000000 by norm_num)
  filter_upwards [h1, h2, h3, h4, h5] with M a b c d e
  refine ⟨a, b, ?_, d, e⟩
  have : L/(θ'*M) = L/θ'/M := by rw [div_div]
  rw [this]; exact c

/-- w small: the bound on w* -/
structure WOK (η w : ℝ) : Prop where
  pos : 0 < w
  w1 : w ≤ 1/1000000000000000
  τ : 7 * τ1 w ≤ η/5

lemma WOK.τ1_small {η w : ℝ} (h : WOK η w) : τ1 w ≤ 1/100000000 := by
  have := h.w1
  have := h.pos
  unfold τ1 θ' β
  rw [div_le_iff₀ (by norm_num)]; linarith

set_option maxHeartbeats 1000000 in
/-- The front bound, all times. -/
theorem GSol.front {η L : ℝ} (hη : 0 < η) (hη1 : η ≤ 1/100000000) (hW : WOK η w) (hL' : LOK η L)
    (hM : MBig R w η L M) (hM7 : MBig7 w L M) :
    ∀ τ ∈ Set.Icc 0 T, ∀ c : ℝ, (c ≤ -(1/10000000) ∨ (1/2 ≤ τ ∧ c ≤ 15/10000000)) →
      ∀ k ≤ M, (k:ℝ) ≤ xp τ * M * exp c → y1 τ - 3*η ≤ s.Z k τ := by
  intro τ hτ c hc k hk hkF
  have hw := hW.pos
  have hw1 : w ≤ 1/100 := hW.w1.trans (by norm_num)
  have hwθ : w ≤ θ := hw1.trans (by unfold θ; norm_num)
  have hM100 := hM.big.M100
  have hM' : (100:ℝ) ≤ M := by exact_mod_cast hM100
  have hθ' : 0 < θ' := by unfold θ'; norm_num
  have hβ0 : 0 < β := by unfold β; norm_num
  have hθM : 0 < θ' * M := mul_pos hθ' (by linarith)
  have hτ10 : 0 ≤ τ1 w := by unfold τ1; positivity
  have hτ1s := hW.τ1_small
  have hT : T = 4/5 := rfl
  have hP : s.P η T := s.bootstrap hw hw1 hη (hη1.trans (by norm_num)) hW.τ hL' hM
  have hh1 : hL (β/48) L ≤ η/100 := hL'.2
  have hJ : J = 9/10 := by unfold J α eps; norm_num
  have d := D_bounds hτ
  have herr := (abs_le.1 (hP τ hτ k hk)).1
  -- it suffices that Psi_{k+1} <= eta/2
  suffices hΨ : s.Ψ (k+1) τ ≤ η/2 by
    have hΨ1 := s.Ψ_mono hw hwθ hτ (Nat.le_succ k)
    simp only [Nat.succ_eq_add_one] at hΨ1
    have m1 := mul_le_mul_of_nonneg_left hΨ1 (show 0 ≤ J by rw [hJ]; norm_num)
    have m2 := mul_le_mul (show D τ ≤ 2 by rw [hJ] at d; linarith [d.2]) hΨ
      (s.Ψ_nonneg hw hwθ (k+1) hτ) (by norm_num : (0:ℝ) ≤ 2)
    unfold GSol.err GSol.Ah at herr
    linarith
  have hxp0 : 0 < xp τ := by
    unfold xp α eps θ
    have := hτ.1
    positivity
  rcases le_total τ (τ1 w) with hcase | hcase
  · -- early times: Psi_{k+1} = 0
    have hc' : c ≤ -(1/10000000) := by
      rcases hc with h | h
      · exact h
      · linarith [h.1]
    have h1 : exp c ≤ 1 - 9/100000000 := by
      refine (exp_le_exp.2 hc').trans ?_
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      refine le_trans ?_ (add_one_le_exp _)
      norm_num
    have h2 : xp τ ≤ θ * (1 + 2/100000000) := by
      have h3 : τ ≤ 1/100000000 := hcase.trans hτ1s
      have h4 := hτ.1
      unfold xp α eps θ
      nlinarith
    have h3 : xp τ * exp c ≤ θ - w - 2/1000000000 := by
      have m := mul_le_mul h2 h1 (exp_pos _).le (by unfold θ; norm_num : (0:ℝ) ≤ θ * (1 + 2/100000000))
      have := hW.w1
      refine m.trans ?_
      unfold θ; linarith
    have h4 : ((k+1:ℕ):ℝ) ≤ (θ - w)*M := by
      have h5 := mul_le_mul_of_nonneg_right h3 (show (0:ℝ) ≤ M by positivity)
      have h6 : 1 ≤ 2/1000000000 * (M:ℝ) := by
        have := hM7.M1
        rw [div_le_iff₀ (by linarith)] at this
        linarith
      push_cast; linarith
    rw [s.Ψ_low hw hwθ (by omega) (k+1) h4 τ hτ]
    positivity
  -- later times
  set ηp := η + 2 * πM M with hηp
  have hπ := hM7.pi8
  have hπ0 : 0 ≤ πM M := by unfold πM; positivity
  have hln : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun t => log (xp t / θ)) ((y0 t + y1 t)/2) t := by
    intro t ht
    have d0 : 0 < 1 + t := by linarith [ht.1]
    have d1 : 0 < 1 + t/10 := by linarith [ht.1]
    have e : (fun t => xp t / θ) = fun t => (1+t) * (1+t/10) := by
      funext u; unfold xp α eps θ; ring
    have h1 : HasDerivAt (fun t => (1+t) * (1+t/10)) (1 * (1+t/10) + (1+t) * (1/10)) t :=
      ((hasDerivAt_id t).const_add 1).mul (((hasDerivAt_id t).div_const 10).const_add 1)
    have h2 := h1.log (mul_pos d0 d1).ne'
    have e2 : (fun t => log (xp t / θ)) = fun t => log ((1+t) * (1+t/10)) := by
      funext u; exact congrArg log (congrFun e u)
    rw [e2]
    refine h2.congr_deriv ?_
    have e0 : y0 t = (1/5)/(1+t/10) := by unfold y0 eps; congr 1; ring
    have e1 : y1 t = 2/(1+t) := by unfold y1 α; congr 1; ring
    have n0 := d0.ne'
    have n1 := d1.ne'
    have n2 : (10:ℝ) + t ≠ 0 := by linarith [ht.1]
    rw [e0, e1]; field_simp
    try ring_nf
    try field_simp
    try ring
  set g : ℝ → ℝ := fun t => s.μ t - θ' * M * (log (xp t / θ) - ηp * t) with hg
  have hgd : ∀ t ∈ Set.Icc 0 T, HasDerivAt g (θ' * M * s.Ez t - θ' * M * ((y0 t + y1 t)/2 - ηp)) t := by
    intro t ht
    have := (s.μ_deriv t).sub (((hln t ht).sub ((hasDerivAt_id t).const_mul ηp)).const_mul (θ' * M))
    rw [mul_one] at this
    exact this
  have hEz : ∀ t ∈ Set.Icc 0 T, (y0 t + y1 t)/2 + (J - D t/2) * s.q t - ηp ≤ s.Ez t := by
    intro t ht
    have := s.speed hw hwθ hM100 hP le_rfl ht
    rw [hηp]; linarith
  have hgain : ∀ a b γ : ℝ, 0 ≤ a → b ≤ T → a ≤ b → (∀ t ∈ Set.Icc a b, γ ≤ (J - D t/2) * s.q t) →
      θ' * M * γ * (b - a) ≤ g b - g a := by
    intro a b γ ha hb hab hγ
    have hm : MonotoneOn (fun t => g t - θ' * M * γ * t) (Set.Icc a b) := by
      have hd : ∀ t ∈ Set.Icc a b, HasDerivAt (fun t => g t - θ' * M * γ * t)
          (θ' * M * s.Ez t - θ' * M * ((y0 t + y1 t)/2 - ηp) - θ' * M * γ) t := by
        intro t ht
        have := (hgd t ⟨ha.trans ht.1, ht.2.trans hb⟩).sub ((hasDerivAt_id t).const_mul (θ' * M * γ))
        rw [mul_one] at this
        exact this
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => ?_)
      have ht' := interior_subset ht
      rw [(hd t ht').deriv]
      have h1 := hEz t ⟨ha.trans ht'.1, ht'.2.trans hb⟩
      have h2 := hγ t ht'
      have h3 := mul_le_mul_of_nonneg_left (show (y0 t + y1 t)/2 - ηp + γ ≤ s.Ez t by linarith) hθM.le
      linarith
    have := hm ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    simp only at this
    linarith
  have hmono : ∀ a b : ℝ, 0 ≤ a → b ≤ T → a ≤ b → g a ≤ g b := by
    intro a b ha hb hab
    have := hgain a b 0 ha hb hab (fun t ht => by
      have htT : t ∈ Set.Icc 0 T := ⟨ha.trans ht.1, ht.2.trans hb⟩
      exact mul_nonneg (by linarith [(D_bounds htT).2]) (sum_nonneg fun _ _ => sq_nonneg _))
    rw [mul_zero, zero_mul] at this
    linarith
  -- the gain over [1/5, 1/2]
  have hbig : 1/2 ≤ τ → 2/1000000 * (θ' * M) ≤ g τ - g 0 := by
    intro h12
    have hhalf : (1/2:ℝ) ≤ T := by rw [hT]; norm_num
    have gam : ∀ t ∈ Set.Icc (1/5:ℝ) (1/2), 67/10000000 ≤ (J - D t/2) * s.q t := by
      intro t ht
      have h1 := ht.1
      have htT : t ∈ Set.Icc 0 T := ⟨by linarith, ht.2.trans hhalf⟩
      have hq : 1/(3*8027) ≤ s.q t := by
        refine s.q_low (η := η) hw hw1 (hη1.trans (by unfold β2; norm_num)) hP hM7.big2
          (hπ.trans (by norm_num)) ⟨?_, ht.2⟩
        have : 24*w/(θ'*β2) ≤ 1/5 := by
          have := hW.w1
          unfold θ' β2
          rw [div_le_iff₀ (by norm_num)]; linarith
        linarith
      have hD : 1647/10000 ≤ J - D t/2 := by
        have d0 : 0 < 1 + t := by linarith
        have d1 : 0 < 1 + t/10 := by linarith
        have e : D t = (9/5) / ((1+t)*(1+t/10)) := by
          have e : D t = 2/(1+t) - (1/5)/(1+t/10) := by
            unfold D y1 y0 α eps; congr 2 <;> ring
          rw [e]; field_simp; ring
        have : D t ≤ 14706/10000 := by
          rw [e, div_le_iff₀ (mul_pos d0 d1)]; nlinarith
        rw [hJ]; linarith
      have := mul_le_mul hD hq (by norm_num) (le_trans (by norm_num) hD)
      refine le_trans ?_ this
      norm_num
    have a1 := hmono 0 (1/5) le_rfl (by rw [hT]; norm_num) (by norm_num)
    have a2 := hgain (1/5) (1/2) (67/10000000) (by norm_num) hhalf (by norm_num) gam
    have a3 := hmono (1/2) τ (by norm_num) hτ.2 h12
    have : 2/1000000 * (θ' * M) ≤ θ' * M * (67/10000000) * (1/2 - 1/5) := by
      have e : θ' * M * (67/10000000) * (1/2 - 1/5) = 201/100000000 * (θ' * M) := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right (by norm_num) hθM.le
    linarith
  -- Lemma D / tails at tau
  have htails := s.tails hw hwθ hM100 hτ (show 0 ≤ β/48 by positivity) hM.pi_h
    (s.lemmaD (βs := β) (η := η) (S := T) hw hw1 hβ0 (by unfold β J α eps; norm_num)
      (by unfold β; norm_num) le_rfl (fun u hu => β_le_D hu)
      (hη1.trans (by unfold β; norm_num)) hP hM.big τ ⟨hcase, hτ.2⟩)
  set im := ⌈(θ-w)*(M:ℝ)⌉₊ - 1 with him
  have hθw : 0 ≤ (θ-w)*(M:ℝ) := mul_nonneg (by linarith) (by positivity)
  have him1 : (θ-w)*M - 1 ≤ (im:ℝ) := by
    have h1 := Nat.le_ceil ((θ-w)*(M:ℝ))
    have h2 : ⌈(θ-w)*(M:ℝ)⌉₊ ≤ im + 1 := by omega
    have : (⌈(θ-w)*(M:ℝ)⌉₊ : ℝ) ≤ (im:ℝ) + 1 := by exact_mod_cast h2
    linarith
  have hμ0 : φ M im ≤ s.μ 0 := by
    have h0T : (0:ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, T_pos.le⟩
    have h1 : ∑ i ∈ Finset.range (M0 M + 1), s.p i 0 * φ M im
        ≤ ∑ i ∈ Finset.range (M0 M + 1), s.p i 0 * φ M i := by
      refine sum_le_sum fun i _ => ?_
      by_cases hp : s.p i 0 = 0
      · simp [hp]
      refine mul_le_mul_of_nonneg_left (φ_mono M ?_) (s.p_nonneg hw hwθ i h0T)
      have h2 := s.p_supp hw hwθ hM100 h0T hp
      have h3 : ⌈(θ-w)*(M:ℝ)⌉₊ ≤ i + 1 := Nat.ceil_le.2 (by push_cast; linarith)
      omega
    rw [← sum_mul, s.sum_p_one, one_mul] at h1
    exact h1
  have hstart : s.μ 0 = g 0 := by
    have : log (xp 0 / θ) = 0 := by
      have : xp 0 / θ = 1 := by unfold xp α eps θ; norm_num
      rw [this, log_one]
    simp only [hg, this, mul_zero, sub_zero, sub_self]
  have hμτ : s.μ τ = g τ + θ' * M * (log (xp τ / θ) - ηp * τ) := by simp only [hg]; ring
  have key : φ M k ≤ s.μ τ - L := by
    rcases le_total k im with hki | hki
    · have h1 := φ_mono M hki
      have hmv : θ' * M * (3/5) * τ ≤ s.μ τ - s.μ 0 := by
        have hm : MonotoneOn (fun t => s.μ t - θ' * M * (3/5) * t) (Set.Icc 0 τ) := by
          have hd : ∀ t, HasDerivAt (fun t => s.μ t - θ' * M * (3/5) * t)
              (θ' * M * s.Ez t - θ' * M * (3/5)) t := fun t => by
            have := (s.μ_deriv t).sub ((hasDerivAt_id t).const_mul (θ' * M * (3/5)))
            rw [mul_one] at this
            exact this
          refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
            (fun t _ => (hd t).continuousAt.continuousWithinAt)
            (fun t _ => (hd t).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
          have ht' := interior_subset ht
          have htT : t ∈ Set.Icc 0 T := ⟨ht'.1, ht'.2.trans hτ.2⟩
          rw [(hd t).deriv]
          have h2 := s.speed_low hw hwθ hM100 hP le_rfl htT
          have y := yT_bounds htT
          have h3 := mul_le_mul_of_nonneg_left (show (3:ℝ)/5 ≤ s.Ez t by linarith) hθM.le
          linarith
        have := hm ⟨le_rfl, hτ.1⟩ ⟨hτ.1, le_rfl⟩ hτ.1
        simp only [mul_zero, sub_zero] at this
        linarith
      have h4 := mul_le_mul_of_nonneg_left hcase (show 0 ≤ θ' * M * (3/5) by positivity)
      have := hM7.L2
      linarith
    · -- k above the lowest initial position
      have him0 : (0:ℝ) < im := by
        have : (θ - 1/100) * (M:ℝ) ≤ (θ-w)*M := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        unfold θ at this him1
        linarith
      have him0' : 0 < im := by exact_mod_cast him0
      have hk0 : (0:ℝ) < k := him0.trans_le (by exact_mod_cast hki)
      have h1 := φ_sub_le_log M him0' hki
      have h2 : log k ≤ log (xp τ) + log M + c := by
        refine (Real.log_le_log hk0 hkF).trans (le_of_eq ?_)
        rw [log_mul (mul_pos hxp0 (by linarith)).ne' (exp_pos _).ne', log_mul hxp0.ne'
          (by positivity : (M:ℝ) ≠ 0), log_exp]
      have hθ0 : (0:ℝ) < θ := by unfold θ; norm_num
      have h3 : log M + log θ - log im ≤ 1/50000000 := by
        have hr : θ * M / im ≤ 1 + 1/100000000 := by
          rw [div_le_iff₀ him0]
          have e1 := hW.w1
          have e2 : 1 ≤ 1/1000000000 * (M:ℝ) := by
            have := hM7.M1
            rw [div_le_iff₀ (by linarith)] at this
            linarith
          have e3 := mul_le_mul_of_nonneg_right e1 (show (0:ℝ) ≤ M by positivity)
          have e4 : (1 + 1/100000000) * ((θ-w)*M - 1) ≤ (1 + 1/100000000) * (im:ℝ) :=
            mul_le_mul_of_nonneg_left him1 (by norm_num)
          unfold θ at e4 ⊢
          linarith
        have hr0 : 0 < θ * M / im := div_pos (mul_pos hθ0 (by linarith)) him0
        have h4 := Real.log_le_sub_one_of_pos hr0
        rw [log_div (mul_pos hθ0 (by linarith)).ne' him0.ne', log_mul hθ0.ne' (by positivity)] at h4
        linarith
      have h5 : log (xp τ / θ) = log (xp τ) - log θ := log_div hxp0.ne' hθ0.ne'
      have h6 : ηp * τ ≤ 2/100000000 := by
        have : ηp ≤ 2/100000000 := by rw [hηp]; linarith
        have h7 : τ ≤ 4/5 := hτ.2
        have := mul_le_mul this h7 hτ.1 (by norm_num : (0:ℝ) ≤ 2/100000000)
        linarith
      have h8 : θ' * M * (c + 1/50000000 + 2/100000000 + 1/100000000) ≤ g τ - g 0 := by
        rcases hc with hc | ⟨h12, hc⟩
        · have h9 : c + 1/50000000 + 2/100000000 + 1/100000000 ≤ 0 := by linarith
          have h10 := mul_nonpos_of_nonneg_of_nonpos hθM.le h9
          have := hmono 0 τ le_rfl hτ.2 hτ.1
          linarith
        · have h9 := hbig h12
          have h10 := mul_le_mul_of_nonneg_left (show c + 1/50000000 + 2/100000000 + 1/100000000
            ≤ 2/1000000 by linarith) hθM.le
          linarith
      have h11 : L ≤ θ' * M * (1/100000000) := by
        have := hM7.L1
        rw [div_le_iff₀ hθM] at this
        linarith
      have h12 := mul_le_mul_of_nonneg_left (show log k - log im + (ηp * τ) + 1/100000000
        ≤ log (xp τ / θ) + c + 1/50000000 + 2/100000000 + 1/100000000 by linarith) hθM.le
      linarith
  rcases htails.1 k hk key with h1 | h1
  · linarith
  · exfalso
    have h2 := φ_mono M h1
    have h3 : s.μ τ ≤ φ M (M0 M) := by
      have : ∑ i ∈ Finset.range (M0 M + 1), s.p i τ * φ M i
          ≤ ∑ i ∈ Finset.range (M0 M + 1), s.p i τ * φ M (M0 M) :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
          (φ_mono M (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) (s.p_nonneg hw hwθ i hτ)
      rw [← sum_mul, s.sum_p_one, one_mul] at this
      exact this
    have hL0 : 0 < L := by linarith [hL'.1]
    linarith

/-- Proposition (front), with the order of quantifiers: for all eta there is w*, for all
w <= w* there is N*, for all N >= N*. N = M+1 players. -/
theorem front_bound (R : Ramp) :
    ∀ η : ℝ, 0 < η → η ≤ 1/100000000 → ∃ wstar > 0, ∀ w : ℝ, 0 < w → w ≤ wstar →
      ∃ Nstar : ℕ, ∀ N ≥ Nstar, ∀ s : GSol R w (N-1), ∀ τ ∈ Set.Icc (1/2:ℝ) T, ∀ k ≤ N-1,
        (k:ℝ) ≤ xp τ * exp (15/10000000) * (N-1 : ℕ) → y1 τ - 3*η ≤ s.Z k τ := by
  intro η hη hη1
  refine ⟨min (1/1000000000000000) (η * θ' * β / 840), lt_min (by norm_num)
    (by unfold θ' β; positivity), fun w hw hws => ?_⟩
  have hθ' : 0 < θ' := by unfold θ'; norm_num
  have hβ0 : 0 < β := by unfold β; norm_num
  have hW : WOK η w := by
    refine ⟨hw, hws.trans (min_le_left _ _), ?_⟩
    have h := hws.trans (min_le_right _ _)
    unfold τ1
    have e : 7 * (24*w/(θ'*β)) = 168 * w / (θ'*β) := by ring
    rw [e, div_le_iff₀ (mul_pos hθ' hβ0)]
    linarith
  obtain ⟨L, hL'⟩ := exists_L hη
  have hwθ : w ≤ θ := hW.w1.trans (by unfold θ; norm_num)
  have ev := (eventually_MBig R (L := L) hw hwθ hη).and (eventually_MBig7 (L := L) hw)
  obtain ⟨M1, hM1⟩ := eventually_atTop.1 ev
  refine ⟨M1 + 1, fun N hN s τ hτ k hk hkF => ?_⟩
  have h := hM1 (N-1) (by omega)
  have hτ' : τ ∈ Set.Icc 0 T := ⟨le_trans (by norm_num) hτ.1, hτ.2⟩
  refine s.front hη hη1 hW hL' h.1 h.2 τ hτ' (15/10000000) (Or.inr ⟨hτ.1, le_rfl⟩) k hk ?_
  refine hkF.trans (le_of_eq ?_)
  ring

end ShortProof

end

/-! ### Part 5 -/
section

set_option linter.all false

namespace ShortProof

open Set Real Finset Filter
open scoped NNReal Topology

/-! ## Stage 8: existence, the two-way system, Lemmas 1 and 2 -/

/-- clamp to [-b, b] -/
noncomputable def clip (b x : ℝ) : ℝ := max (-b) (min b x)

lemma clip_of {b x : ℝ} (h : |x| ≤ b) : clip b x = x := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  unfold clip; rw [min_eq_right h2, max_eq_right h1]

lemma abs_clip {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : |clip b x| ≤ b :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- bounded and Lipschitz -/
def BL {E : Type*} [PseudoMetricSpace E] (f : E → ℝ) : Prop :=
  (∃ K : ℝ≥0, LipschitzWith K f) ∧ ∃ C, ∀ x, |f x| ≤ C

section
variable {E : Type*} [PseudoMetricSpace E] {f g : E → ℝ}

lemma BL.const (c : ℝ) : BL (fun _ : E => c) := ⟨⟨0, LipschitzWith.const c⟩, |c|, fun _ => le_rfl⟩

lemma BL.add (hf : BL f) (hg : BL g) : BL (fun x => f x + g x) := by
  obtain ⟨⟨K, hK⟩, C, hC⟩ := hf
  obtain ⟨⟨L, hL⟩, D, hD⟩ := hg
  exact ⟨⟨K+L, hK.add hL⟩, C+D, fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

lemma BL.neg (hf : BL f) : BL (fun x => -f x) := by
  obtain ⟨⟨K, hK⟩, C, hC⟩ := hf
  exact ⟨⟨K, hK.neg⟩, C, fun x => by rw [abs_neg]; exact hC x⟩

lemma BL.sub (hf : BL f) (hg : BL g) : BL (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma BL.mul (hf : BL f) (hg : BL g) : BL (fun x => f x * g x) := by
  obtain ⟨⟨K, hK⟩, C, hC⟩ := hf
  obtain ⟨⟨L, hL⟩, D, hD⟩ := hg
  refine ⟨⟨C.toNNReal * L + D.toNNReal * K, LipschitzWith.of_dist_le_mul fun x y => ?_⟩, C*D, fun x => ?_⟩
  · have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x)
    have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD x)
    have h1 := hK.dist_le_mul x y
    have h2 := hL.dist_le_mul x y
    rw [Real.dist_eq] at h1 h2 ⊢
    push_cast
    rw [Real.coe_toNNReal _ hC0, Real.coe_toNNReal _ hD0]
    have e : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a := mul_le_mul (hC x) h2 (abs_nonneg _) hC0
    have b := mul_le_mul (hD y) h1 (abs_nonneg _) hD0
    linear_combination a + b
  · have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x)
    rw [abs_mul]; exact mul_le_mul (hC x) (hD x) (abs_nonneg _) hC0

lemma BL.max0 (hf : BL f) : BL (fun x => max (f x) 0) := by
  obtain ⟨⟨K, hK⟩, C, hC⟩ := hf
  refine ⟨⟨K, hK.max_const 0⟩, C, fun x => ?_⟩
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (hC x)) ((abs_nonneg _).trans (hC x))

lemma BL.sq (hf : BL f) : BL (fun x => (f x)^2) := by
  simpa only [pow_two] using hf.mul hf

lemma BL.div (hf : BL f) (c : ℝ) : BL (fun x => f x / c) := by
  simpa only [div_eq_mul_inv] using hf.mul (BL.const c⁻¹)

lemma BL.sum {ι : Type*} (S : Finset ι) {F : ι → E → ℝ} (h : ∀ i ∈ S, BL (F i)) :
    BL (fun x => ∑ i ∈ S, F i x) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using BL.const (E := E) 0
  | insert a S ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

end

lemma BL.coord {ι : Type*} [Fintype ι] (i : ι) {b : ℝ} (hb : 0 ≤ b) : BL (fun y : ι → ℝ => clip b (y i)) := by
  refine ⟨⟨1, ?_⟩, b, fun y => abs_clip hb _⟩
  exact ((LipschitzWith.eval i).const_min b).const_max (-b)

lemma BL.pi {ι : Type*} [Fintype ι] {F : (ι → ℝ) → (ι → ℝ)} (h : ∀ i, BL (fun y => F y i)) :
    ∃ K C : ℝ≥0, LipschitzWith K F ∧ ∀ y, ‖F y‖ ≤ C := by
  have h1 : ∀ i, ∃ K : ℝ≥0, LipschitzWith K (fun y => F y i) := fun i => (h i).1
  have h2 : ∀ i, ∃ C, ∀ y, |F y i| ≤ C := fun i => (h i).2
  choose K hK using h1
  choose C hC using h2
  refine ⟨∑ i, K i, ∑ i, (C i).toNNReal, LipschitzWith.of_dist_le_mul fun x y => ?_, fun y => ?_⟩
  · refine (dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).2 fun i => ?_
    refine ((hK i).dist_le_mul x y).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    exact_mod_cast single_le_sum (f := K) (fun j _ => by positivity) (mem_univ i)
  · refine (pi_norm_le_iff_of_nonneg (NNReal.coe_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    refine (hC i y).trans ((Real.le_coe_toNNReal _).trans ?_)
    exact_mod_cast single_le_sum (f := fun i => (C i).toNNReal) (fun j _ => by positivity) (mem_univ i)

/-- existence for an autonomous bounded Lipschitz system on [0,T] -/
lemma exists_sys {ι : Type*} [Fintype ι] (F : (ι → ℝ) → (ι → ℝ)) (h : ∀ i, BL (fun y => F y i))
    (y0 : ι → ℝ) : ∃ u : ℝ → ι → ℝ, u 0 = y0 ∧
      ∀ i, ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun t => u t i) (F (u t) i) (Set.Icc 0 T) t := by
  obtain ⟨K, C, hK, hC⟩ := BL.pi h
  obtain ⟨u, h0, hu⟩ := exists_ode (fun _ => F) K C (fun _ => hK) (fun _ => continuous_const)
    (fun _ y => hC y) y0 T_pos.le
  exact ⟨u, h0, fun i t ht => hasDerivWithinAt_pi.1 (hu t ht) i⟩

/-- uniqueness for an autonomous system whose clamped form is bounded Lipschitz -/
lemma unique_sys {ι : Type*} [Fintype ι] (F : ℝ → (ι → ℝ) → (ι → ℝ)) (K : ℝ≥0)
    (hK : ∀ t, LipschitzWith K (F t)) (u v : ℝ → ι → ℝ)
    (hu : ∀ i, ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun t => u t i) (F t (u t) i) (Set.Icc 0 T) t)
    (hv : ∀ i, ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun t => v t i) (F t (v t) i) (Set.Icc 0 T) t)
    (h0 : u 0 = v 0) : ∀ t ∈ Set.Icc 0 T, u t = v t := by
  have d : ∀ u : ℝ → ι → ℝ, (∀ i, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun t => u t i) (F t (u t) i) (Set.Icc 0 T) t) →
      ContinuousOn u (Set.Icc 0 T) ∧ ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt u (F t (u t)) (Set.Ici t) t := by
    intro u hu
    have h1 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt u (F t (u t)) (Set.Icc 0 T) t := fun t ht =>
      hasDerivWithinAt_pi.2 fun i => hu i t ht
    exact ⟨fun t ht => (h1 t ht).continuousWithinAt, fun t ht =>
      (h1 t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)⟩
  have := ODE_solution_unique_of_mem_Icc_right (v := F) (s := fun _ => Set.univ) (K := K)
    (a := 0) (b := T) (fun t _ => (hK t).lipschitzOnWith)
    (d u hu).1 (d u hu).2 (fun _ _ => Set.mem_univ _) (d v hv).1 (d v hv).2 (fun _ _ => Set.mem_univ _) h0
  exact fun t ht => this ht

/-- a vector maximum principle: a positive component grows at most like the sum of positive parts -/
lemma vector_le_zero' {ι : Type*} [Fintype ι] {a b C : ℝ} (hC : 0 ≤ C) {v v' : ι → ℝ → ℝ}
    (hv : ∀ i, ∀ t ∈ Set.Icc a b, HasDerivWithinAt (v i) (v' i t) (Set.Icc a b) t)
    (h0 : ∀ i, v i a ≤ 0)
    (h : ∀ t ∈ Set.Icc a b, ∀ i, 0 < v i t → v' i t ≤ C * ∑ j, max (v j t) 0) :
    ∀ i, ∀ t ∈ Set.Icc a b, v i t ≤ 0 := by
  refine vector_le_zero (K := C * Fintype.card ι) hv h0 (fun t ht => ?_)
  set S := ∑ j, max (v j t) 0 with hS
  have h1 : ∑ i, max (v i t) 0 * v' i t ≤ ∑ i, max (v i t) 0 * (C * S) := by
    refine sum_le_sum fun i _ => ?_
    rcases le_or_gt (v i t) 0 with hi | hi
    · simp [max_eq_right hi]
    · exact mul_le_mul_of_nonneg_left (h t ht i hi) (le_max_right _ _)
  rw [← sum_mul] at h1
  have h2 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := fun j => max (v j t) 0)
  have h3 := mul_le_mul_of_nonneg_left h2 hC
  rw [← hS] at h1 h3
  rw [card_univ] at h3
  refine h1.trans ?_
  linear_combination h3

/-! ### The two-way system of values -/

variable {M : ℕ}

/-- index k as an element of 0..M -/
def fin (M k : ℕ) : Fin (M+1) := ⟨min k M, by omega⟩

/-- right side of the value system; two = 0 gives G_w, two = 1 gives Gamma.
    (false,k) is V_k, (true,k) is W_k; values are clamped to [-1,1]. -/
noncomputable def field (M : ℕ) (two : ℝ) (y : Bool × Fin (M+1) → ℝ) (i : Bool × Fin (M+1)) : ℝ :=
  let V := fun k => clip 1 (y (false, fin M k))
  let W := fun k => clip 1 (y (true, fin M k))
  let k := i.2.val
  if i.1 then
    -(max (W k - V k) 0)^2/2 + (k:ℝ) * max (W k - V k) 0 * (W (k-1) - W k)
      + two * (((M:ℝ) - k) * max (V (k+1) - W (k+1)) 0 * (W (k+1) - W k))
  else
    -(two * (max (V k - W k) 0)^2)/2 + (k:ℝ) * max (W (k-1) - V (k-1)) 0 * (V (k-1) - V k)
      + two * (((M:ℝ) - k) * max (V k - W k) 0 * (V (k+1) - V k))

lemma field_BL (two : ℝ) (i : Bool × Fin (M+1)) : BL (fun y => field M two y i) := by
  have c : ∀ j : Bool × Fin (M+1), BL (fun y : Bool × Fin (M+1) → ℝ => clip 1 (y j)) :=
    fun j => BL.coord j zero_le_one
  obtain ⟨b, k⟩ := i
  cases b
  · simp only [field, Bool.false_eq_true, if_false]
    exact ((((BL.const two).mul (((c _).sub (c _)).max0.sq)).neg.div 2).add
      (((BL.const _).mul ((c _).sub (c _)).max0).mul ((c _).sub (c _)))).add
      ((BL.const two).mul (((BL.const _).mul ((c _).sub (c _)).max0).mul ((c _).sub (c _))))
  · simp only [field, if_true]
    exact ((((c _).sub (c _)).max0.sq.neg.div 2).add
      (((BL.const _).mul ((c _).sub (c _)).max0).mul ((c _).sub (c _)))).add
      ((BL.const two).mul (((BL.const _).mul ((c _).sub (c _)).max0).mul ((c _).sub (c _))))

/-- the truncated system stays in [-1,1] -/
lemma exists_values (M : ℕ) (two : ℝ) (h2 : 0 ≤ two) (init : Bool × Fin (M+1) → ℝ) (hi : ∀ i, |init i| ≤ 1) :
    ∃ u : ℝ → Bool × Fin (M+1) → ℝ, u 0 = init ∧ (∀ t ∈ Set.Icc 0 T, ∀ i, |u t i| ≤ 1) ∧
      ∀ i, ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun t => u t i) (field M two (u t) i) (Set.Icc 0 T) t := by
  obtain ⟨u, h0, hu⟩ := exists_sys (field M two) (field_BL two) init
  refine ⟨u, h0, ?_, hu⟩
  have hk : ∀ k : Fin (M+1), (0:ℝ) ≤ (M:ℝ) - k.val := fun k => by
    have : k.val ≤ M := Nat.lt_succ_iff.1 k.2
    have : (k.val:ℝ) ≤ M := by exact_mod_cast this
    linarith
  have ef : ∀ k : Fin (M+1), fin M k.val = k := fun k => by
    ext; simp only [fin]; have := k.2; omega
  have cb : ∀ (t : ℝ) (j), -1 ≤ clip 1 (u t j) ∧ clip 1 (u t j) ≤ 1 := fun t j =>
    abs_le.1 (abs_clip zero_le_one _)
  have up : ∀ i, ∀ t ∈ Set.Icc 0 T, u t i - 1 ≤ 0 := by
    refine vector_le_zero' (C := 0) le_rfl (v := fun i t => u t i - 1)
      (v' := fun i t => field M two (u t) i) (fun i t ht => (hu i t ht).sub_const 1)
      (fun i => by have := (abs_le.1 (hi i)).2; rw [h0]; linarith) (fun t _ i hpos => ?_)
    rw [zero_mul]
    obtain ⟨b, k⟩ := i
    have hc : clip 1 (u t (b, k)) = 1 := by
      unfold clip
      rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
    have n1 : ∀ (r x : ℝ), 0 ≤ r → x ≤ 1 → r * (x - 1) ≤ 0 := fun r x hr hx =>
      mul_nonpos_of_nonneg_of_nonpos hr (by linarith)
    cases b
    · simp only [field, Bool.false_eq_true, if_false, ef, hc]
      refine add_nonpos (add_nonpos ?_ (n1 _ _ ?_ (cb t _).2)) (mul_nonpos_of_nonneg_of_nonpos h2
        (n1 _ _ ?_ (cb t _).2))
      · have := mul_nonneg h2 (sq_nonneg (max (1 - clip 1 (u t (true, k))) 0))
        linarith
      · first
          | exact mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
          | exact le_rfl
          | positivity
      · exact mul_nonneg (hk k) (le_max_right _ _)
    · simp only [field, if_true, ef, hc]
      refine add_nonpos (add_nonpos ?_ (n1 _ _ ?_ (cb t _).2)) (mul_nonpos_of_nonneg_of_nonpos h2
        (n1 _ _ ?_ (cb t _).2))
      · have := sq_nonneg (max (1 - clip 1 (u t (false, k))) 0)
        linarith
      · first
          | exact mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
          | exact le_rfl
          | positivity
      · exact mul_nonneg (hk k) (le_max_right _ _)
  have dn : ∀ i, ∀ t ∈ Set.Icc 0 T, -1 - u t i ≤ 0 := by
    refine vector_le_zero' (C := 0) le_rfl (v := fun i t => -1 - u t i)
      (v' := fun i t => -(field M two (u t) i)) (fun i t ht => (hu i t ht).const_sub (-1))
      (fun i => by have := (abs_le.1 (hi i)).1; rw [h0]; linarith) (fun t _ i hpos => ?_)
    rw [zero_mul, neg_nonpos]
    obtain ⟨b, k⟩ := i
    have hc : clip 1 (u t (b, k)) = -1 := by
      unfold clip
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    have n1 : ∀ (r x : ℝ), 0 ≤ r → -1 ≤ x → 0 ≤ r * (x - -1) := fun r x hr hx =>
      mul_nonneg hr (by linarith)
    cases b
    · have z : max (-1 - clip 1 (u t (true, k))) 0 = 0 := max_eq_right (by have := (cb t (true, k)).1; linarith)
      simp only [field, Bool.false_eq_true, if_false, ef, hc, z]
      refine add_nonneg (add_nonneg (by norm_num) (n1 _ _ ?_ (cb t _).1))
        (mul_nonneg h2 (by simp))
      exact mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
    · have z : max (-1 - clip 1 (u t (false, k))) 0 = 0 := max_eq_right (by have := (cb t (false, k)).1; linarith)
      simp only [field, if_true, ef, hc, z]
      refine add_nonneg (add_nonneg (by norm_num) (n1 _ _ ?_ (cb t _).1))
        (mul_nonneg h2 (n1 _ _ ?_ (cb t _).1))
      · first
          | exact mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
          | exact le_rfl
          | positivity
      · exact mul_nonneg (hk k) (le_max_right _ _)
  intro t ht i
  rw [abs_le]; constructor
  · have := dn i t ht; linarith
  · have := up i t ht; linarith

lemma gfull_bounds (R : Ramp) (w n : ℝ) : -α ≤ gfull R w n ∧ gfull R w n ≤ α := by
  have h := g2_bounds R w n
  have a := R.nonneg ((n - n1 - 1/100)/(1/100))
  have b := R.le_one ((n - n1 - 1/100)/(1/100))
  unfold gfull eps α at *
  constructor <;> nlinarith

/-- A solution of the comparison game G_w exists. -/
theorem exists_GSol (R : Ramp) (w : ℝ) (M : ℕ) : Nonempty (GSol R w M) := by
  set init : Bool × Fin (M+1) → ℝ := fun i =>
    if i.1 then g2 R w (i.2.val/M)/2 else -(g2 R w (i.2.val/M))/2 with hinit
  have hi : ∀ i, |init i| ≤ 1 := by
    intro i
    have h := g2_bounds R w (i.2.val/M)
    unfold eps α at h
    simp only [hinit]; split <;> rw [abs_le] <;> constructor <;> linarith
  obtain ⟨u, h0, hb, hu⟩ := exists_values M 0 le_rfl init hi
  have ev : ∀ k ≤ M, (fin M k).val = k := fun k hk => by simp [fin, hk]
  have c : ∀ t ∈ Set.Icc 0 T, ∀ j, clip 1 (u t j) = u t j := fun t ht j => clip_of (hb t ht j)
  refine ⟨{ V := fun k t => u t (false, fin M k), W := fun k t => u t (true, fin M k)
            hV := fun k hk t ht => ?_, hW := fun k hk t ht => ?_
            V0 := fun k hk => by simp only [h0, hinit, Bool.false_eq_true, if_false, ev k hk]
            W0 := fun k hk => by simp only [h0, hinit, if_true, ev k hk] }⟩
  · refine (hu (false, fin M k) t ht).congr_deriv ?_
    simp only [field, Bool.false_eq_true, if_false, ev k hk, c t ht]; ring
  · refine (hu (true, fin M k) t ht).congr_deriv ?_
    simp only [field, if_true, ev k hk, c t ht]; ring

/-- The Nash system of Gamma in the symmetric variables (section 8). -/
structure NSol (R : Ramp) (w : ℝ) (M : ℕ) where
  V : ℕ → ℝ → ℝ
  W : ℕ → ℝ → ℝ
  hV : ∀ k ≤ M, ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt (V k)
    (-(max (V k τ - W k τ) 0)^2/2 + (k:ℝ) * max (W (k-1) τ - V (k-1) τ) 0 * (V (k-1) τ - V k τ)
      + ((M:ℝ)-k) * max (V k τ - W k τ) 0 * (V (k+1) τ - V k τ)) (Set.Icc 0 T) τ
  hW : ∀ k ≤ M, ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt (W k)
    (-(max (W k τ - V k τ) 0)^2/2 + (k:ℝ) * max (W k τ - V k τ) 0 * (W (k-1) τ - W k τ)
      + ((M:ℝ)-k) * max (V (k+1) τ - W (k+1) τ) 0 * (W (k+1) τ - W k τ)) (Set.Icc 0 T) τ
  V0 : ∀ k ≤ M, V k 0 = -(gfull R w (k/M))/2
  W0 : ∀ k ≤ M, W k 0 = gfull R w (k/M)/2
  bound : ∀ τ ∈ Set.Icc 0 T, ∀ k, |V k τ| ≤ 1 ∧ |W k τ| ≤ 1

def NSol.Z {R : Ramp} {w : ℝ} (p : NSol R w M) (k : ℕ) (τ : ℝ) : ℝ := p.W k τ - p.V k τ

theorem exists_NSol (R : Ramp) (w : ℝ) (M : ℕ) : Nonempty (NSol R w M) := by
  set init : Bool × Fin (M+1) → ℝ := fun i =>
    if i.1 then gfull R w (i.2.val/M)/2 else -(gfull R w (i.2.val/M))/2 with hinit
  have hi : ∀ i, |init i| ≤ 1 := by
    intro i
    have h := gfull_bounds R w (i.2.val/M)
    unfold α at h
    simp only [hinit]; split <;> rw [abs_le] <;> constructor <;> linarith
  obtain ⟨u, h0, hb, hu⟩ := exists_values M 1 zero_le_one init hi
  have ev : ∀ k ≤ M, (fin M k).val = k := fun k hk => by simp [fin, hk]
  have c : ∀ t ∈ Set.Icc 0 T, ∀ j, clip 1 (u t j) = u t j := fun t ht j => clip_of (hb t ht j)
  refine ⟨{ V := fun k t => u t (false, fin M k), W := fun k t => u t (true, fin M k)
            hV := fun k hk t ht => ?_, hW := fun k hk t ht => ?_
            V0 := fun k hk => by simp only [h0, hinit, Bool.false_eq_true, if_false, ev k hk]
            W0 := fun k hk => by simp only [h0, hinit, if_true, ev k hk]
            bound := fun t ht k => ⟨hb t ht _, hb t ht _⟩ }⟩
  · refine (hu (false, fin M k) t ht).congr_deriv ?_
    simp only [field, Bool.false_eq_true, if_false, ev k hk, c t ht]; ring
  · refine (hu (true, fin M k) t ht).congr_deriv ?_
    simp only [field, if_true, ev k hk, c t ht]; ring

/-! ### Lemma 1 (thinning, as a barrier) -/

/-- barrier: bounds the probability that the final share of the others leaves [theta, n1] -/
noncomputable def bet (τ : ℝ) : ℝ := (1 - exp (-(1/20))) * exp (-(α*τ))
noncomputable def Φlo (M k : ℕ) (τ : ℝ) : ℝ := exp (θ*M/20) * (1 - bet τ)^k
noncomputable def Φhi (M k : ℕ) (τ : ℝ) : ℝ := exp (3*M/2000) * (1 - bet τ)^(M-k)
noncomputable def Φ (M k : ℕ) (τ : ℝ) : ℝ := Φlo M k τ + Φhi M k τ
noncomputable def Φ' (M k : ℕ) (τ : ℝ) : ℝ :=
  (k:ℝ) * (α * bet τ / (1 - bet τ)) * Φlo M k τ + ((M:ℝ)-k) * (α * bet τ / (1 - bet τ)) * Φhi M k τ

lemma bet_bounds {τ : ℝ} (hτ : 0 ≤ τ) : 0 < bet τ ∧ bet τ ≤ 1 - exp (-(1/20)) := by
  have h1 : exp (-(1/20 : ℝ)) < 1 := exp_lt_one_iff.2 (by norm_num)
  have h2 : exp (-(α*τ)) ≤ 1 := exp_le_one_iff.2 (by unfold α; linarith)
  refine ⟨mul_pos (by linarith) (exp_pos _), ?_⟩
  exact mul_le_of_le_one_right (by linarith) h2

lemma one_sub_bet {τ : ℝ} (hτ : 0 ≤ τ) : 0 < 1 - bet τ ∧ exp (-(1/20)) ≤ 1 - bet τ := by
  have h := (bet_bounds hτ).2
  have := exp_pos (-(1/20 : ℝ))
  constructor <;> linarith

lemma Φ_nonneg (M k : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ Φlo M k τ ∧ 0 ≤ Φhi M k τ := by
  have := (one_sub_bet hτ).1.le
  exact ⟨mul_nonneg (exp_pos _).le (pow_nonneg this _), mul_nonneg (exp_pos _).le (pow_nonneg this _)⟩

lemma pow_deriv_bet (C : ℝ) (n : ℕ) (τ : ℝ) (hτ : 0 ≤ τ) :
    HasDerivAt (fun τ => C * (1 - bet τ)^n) ((n:ℝ) * (α * bet τ / (1 - bet τ)) * (C * (1 - bet τ)^n)) τ := by
  have hb : HasDerivAt bet (-(α * bet τ)) τ := by
    have h := (((hasDerivAt_id τ).const_mul α).neg.exp).const_mul (1 - exp (-(1/20)))
    refine h.congr_deriv ?_
    simp only [bet, mul_one, Pi.neg_apply, id]; ring
  have h := ((hb.const_sub 1).pow n).const_mul C
  refine h.congr_deriv ?_
  have h1 := (one_sub_bet hτ).1.ne'
  rcases n with - | n
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]; field_simp

lemma Φ_deriv (M k : ℕ) (hk : k ≤ M) {τ : ℝ} (hτ : 0 ≤ τ) : HasDerivAt (Φ M k) (Φ' M k τ) τ := by
  have h1 := pow_deriv_bet (exp (θ*M/20)) k τ hτ
  have h2 := pow_deriv_bet (exp (3*M/2000)) (M-k) τ hτ
  have := h1.add h2
  refine this.congr_deriv ?_
  unfold Φ' Φlo Φhi
  rw [Nat.cast_sub hk]

/-- the barrier is a supersolution for any rates below alpha per player -/
lemma Φ_super (M k : ℕ) (hk : k ≤ M) {τ : ℝ} (hτ : 0 ≤ τ) {d u : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ k * α)
    (hu0 : 0 ≤ u) (hu : u ≤ ((M:ℝ)-k) * α) (hd' : k = 0 → d = 0) (hu' : k = M → u = 0) :
    d * (Φ M (k-1) τ - Φ M k τ) + u * (Φ M (k+1) τ - Φ M k τ) ≤ Φ' M k τ := by
  have b0 := (bet_bounds hτ).1.le
  have q0 := (one_sub_bet hτ).1
  set b := bet τ with hb
  set c := b / (1 - b) with hc
  have c0 : 0 ≤ c := div_nonneg b0 q0.le
  have inv : ∀ (C : ℝ) (n : ℕ), C * (1-b)^n = C * (1-b)^(n+1) * (1 + c) := by
    intro C n
    have : (1-b) * (1+c) = 1 := by rw [hc]; field_simp; ring
    rw [pow_succ]
    linear_combination (-(C * (1-b)^n)) * this
  have dn : ∀ (C : ℝ) (n : ℕ), C * (1-b)^(n+1) = C * (1-b)^n + C * (1-b)^n * (-b) := by
    intro C n; rw [pow_succ]; ring
  have key1 : d * (Φ M (k-1) τ - Φ M k τ) = d * c * Φlo M k τ - d * b * Φhi M k τ := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [hd' h]
    obtain ⟨n, rfl⟩ : ∃ n, k = n+1 := ⟨k-1, by omega⟩
    have e1 : Φlo M n τ = Φlo M (n+1) τ * (1+c) := inv _ n
    have e2 : Φhi M n τ = Φhi M (n+1) τ * (1 - b) := by
      unfold Φhi
      rw [show M - n = (M - (n+1)) + 1 by omega, pow_succ, ← hb]; ring
    rw [Nat.add_sub_cancel]; unfold Φ; rw [e1, e2]; ring
  have key2 : u * (Φ M (k+1) τ - Φ M k τ) = - (u * b * Φlo M k τ) + u * c * Φhi M k τ := by
    rcases eq_or_lt_of_le hk with h | h
    · simp [hu' h]
    have e1 : Φlo M (k+1) τ = Φlo M k τ * (1 - b) := by
      unfold Φlo; rw [pow_succ, ← hb]; ring
    have e2 : Φhi M (k+1) τ = Φhi M k τ * (1+c) := by
      unfold Φhi
      rw [← hb, show M - k = (M - (k+1)) + 1 by omega]
      exact inv _ _
    unfold Φ; rw [e1, e2]; ring
  rw [key1, key2]
  have p := Φ_nonneg M k hτ
  have e : Φ' M k τ = ((k:ℝ)*α) * c * Φlo M k τ + (((M:ℝ)-k)*α) * c * Φhi M k τ := by
    unfold Φ'; rw [← hb, hc]; ring
  rw [e]
  have m1 := mul_le_mul_of_nonneg_right hd (mul_nonneg c0 p.1)
  have m2 := mul_le_mul_of_nonneg_right hu (mul_nonneg c0 p.2)
  have m3 := mul_nonneg (mul_nonneg hd0 b0) p.2
  have m4 := mul_nonneg (mul_nonneg hu0 b0) p.1
  linear_combination m1 + m2 + m3 + m4

lemma Φ_init (M k : ℕ) (hk : k ≤ M) (h : (k:ℝ) < θ*M ∨ n1*M < k) : 1 ≤ Φ M k 0 := by
  have e : 1 - bet 0 = exp (-(1/20)) := by
    unfold bet; rw [mul_zero, neg_zero, exp_zero]; ring
  have p := Φ_nonneg M k le_rfl
  unfold Φ
  rcases h with h | h
  · have : 1 ≤ Φlo M k 0 := by
      unfold Φlo
      rw [e, ← exp_nat_mul, ← exp_add]
      exact one_le_exp (by linarith)
    linarith [p.2]
  · have : 1 ≤ Φhi M k 0 := by
      unfold Φhi
      rw [e, ← exp_nat_mul, ← exp_add, Nat.cast_sub hk]
      refine one_le_exp ?_
      unfold n1 at h; linarith
    linarith [p.1]

/-- b = ceil(0.8 M) -/
def bb (M : ℕ) : ℕ := (4*M+4)/5

lemma bb_bounds (M : ℕ) : 4*(M:ℝ) ≤ 5 * bb M ∧ 5 * (bb M : ℝ) ≤ 4*M+4 := by
  have h : 4*M ≤ 5 * bb M ∧ 5 * bb M ≤ 4*M+4 := by unfold bb; omega
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

lemma Φ_small (M : ℕ) (hM : 100 ≤ M) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    Φ M (bb M) τ ≤ 3 * exp (-(3/10000) * M) := by
  have hM' : (100:ℝ) ≤ M := by exact_mod_cast hM
  have hb := (bet_bounds hτ.1).1.le
  have hq := (one_sub_bet hτ.1).1.le
  have low : 98/10000 ≤ bet τ := by
    have h1 : 4875/100000 ≤ 1 - exp (-(1/20 : ℝ)) := by
      have h3 := Real.quadratic_le_exp_of_nonneg (x := 1/20) (by norm_num)
      have h4 : exp (-(1/20 : ℝ)) ≤ 1 - 4875/100000 := by
        rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
        refine le_trans ?_ h3
        norm_num
      linarith
    have h2 : 100/496 ≤ exp (-(α*τ)) := by
      have h3 : exp (-(8/5)) ≤ exp (-(α*τ)) := by
        refine exp_le_exp.2 ?_
        have : τ ≤ 4/5 := hτ.2
        unfold α; linarith
      refine le_trans ?_ h3
      rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)]
      exact exp_16_le.trans (by norm_num)
    have := mul_le_mul h1 h2 (by norm_num) (le_trans (by norm_num) h1)
    unfold bet
    refine le_trans ?_ this
    norm_num
  have pw : ∀ n : ℕ, (1 - bet τ)^n ≤ exp (-(98/10000 * n)) := by
    intro n
    have h1 : 1 - bet τ ≤ exp (-(98/10000)) := by
      have := add_one_le_exp (-(98/10000 : ℝ)); linarith
    refine (pow_le_pow_left₀ hq h1 n).trans (le_of_eq ?_)
    rw [← exp_nat_mul]; congr 1; ring
  have B := bb_bounds M
  have hbM : bb M ≤ M := by unfold bb; omega
  have A : Φlo M (bb M) τ ≤ exp (-(3/10000) * M) := by
    unfold Φlo
    refine (mul_le_mul_of_nonneg_left (pw _) (exp_pos _).le).trans ?_
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    unfold θ; linarith
  have C : Φhi M (bb M) τ ≤ 2 * exp (-(3/10000) * M) := by
    unfold Φhi
    refine (mul_le_mul_of_nonneg_left (pw _) (exp_pos _).le).trans ?_
    rw [← exp_add, Nat.cast_sub hbM]
    have h1 : exp (3*(M:ℝ)/2000 + -(98/10000 * ((M:ℝ) - bb M))) ≤ exp (98/10000) * exp (-(3/10000) * M) := by
      rw [← exp_add]; refine exp_le_exp.2 (by linarith)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    have := Real.exp_bound_div_one_sub_of_interval (x := 98/10000) (by norm_num) (by norm_num)
    exact this.trans (by norm_num)
  unfold Φ; linarith

/-- Lemma 1 (values): Z_k >= y0 - 4 Phi_k. -/
lemma NSol.lemma1 {R : Ramp} {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1/100) (p : NSol R w M) (hM : 0 < M) :
    ∀ k ≤ M, ∀ τ ∈ Set.Icc 0 T, y0 τ - 4 * Φ M k τ ≤ p.Z k τ := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have kle : ∀ k : Fin (M+1), k.val ≤ M := fun k => Nat.lt_succ_iff.1 k.2
  have kR : ∀ k : Fin (M+1), (k.val:ℝ) ≤ M := fun k => by exact_mod_cast kle k
  have geps : ∀ k : ℕ, θ*M ≤ k → (k:ℝ) ≤ n1*M → gfull R w (k/M) = eps := by
    intro k h1 h2
    have a : R.lam (((k:ℝ)/M - θ)/w) = 0 := by
      refine R.zero _ (div_nonneg ?_ hw.le)
      rw [sub_nonneg, le_div_iff₀ hM']; exact h1
    have b : R.lam (((k:ℝ)/M - n1 - 1/100)/(1/100)) = 1 := by
      refine R.one _ ?_
      rw [div_le_iff₀ (by norm_num)]
      have : (k:ℝ)/M ≤ n1 := by rw [div_le_iff₀ hM']; exact h2
      linarith
    unfold gfull g2; rw [a, b]; ring
  have gdev : ∀ k ≤ M, |eps - gfull R w (k/M)| ≤ 4 * Φ M k 0 := by
    intro k hk
    have p0 := Φ_nonneg M k (le_refl (0:ℝ))
    by_cases h : θ*M ≤ k ∧ (k:ℝ) ≤ n1*M
    · rw [geps k h.1 h.2, sub_self, abs_zero]; unfold Φ; linarith [p0.1, p0.2]
    · have h1 : 1 ≤ Φ M k 0 := by
        refine Φ_init M k hk ?_
        rw [not_and_or, not_le, not_le] at h
        exact h
      have g := gfull_bounds R w (k/M)
      unfold eps α at *
      rw [abs_le]; constructor <;> linarith
  -- rates
  have zb : ∀ (t : ℝ), t ∈ Set.Icc 0 T → ∀ k, max (p.W k t - p.V k t) 0 ≤ α
      ∧ max (p.V k t - p.W k t) 0 ≤ α := by
    intro t ht k
    have h := p.bound t ht k
    have a := abs_le.1 h.1
    have b := abs_le.1 h.2
    unfold α
    constructor <;> refine max_le (by linarith) (by norm_num)
  set r1V : ℕ → ℝ → ℝ := fun k t => (k:ℝ) * max (p.W (k-1) t - p.V (k-1) t) 0 with h1V
  set r2V : ℕ → ℝ → ℝ := fun k t => ((M:ℝ)-k) * max (p.V k t - p.W k t) 0 with h2V
  set r1W : ℕ → ℝ → ℝ := fun k t => (k:ℝ) * max (p.W k t - p.V k t) 0 with h1W
  set r2W : ℕ → ℝ → ℝ := fun k t => ((M:ℝ)-k) * max (p.V (k+1) t - p.W (k+1) t) 0 with h2W
  have rb : ∀ t ∈ Set.Icc 0 T, ∀ k ≤ M, ∀ x y : ℝ, 0 ≤ x → x ≤ α → 0 ≤ y → y ≤ α →
      0 ≤ (k:ℝ)*x ∧ (k:ℝ)*x ≤ k*α ∧ 0 ≤ ((M:ℝ)-k)*y ∧ ((M:ℝ)-k)*y ≤ ((M:ℝ)-k)*α := by
    intro t _ k hk x y x0 xa y0' ya
    have : (k:ℝ) ≤ M := by exact_mod_cast hk
    exact ⟨mul_nonneg (Nat.cast_nonneg _) x0, mul_le_mul_of_nonneg_left xa (Nat.cast_nonneg _),
      mul_nonneg (by linarith) y0', mul_le_mul_of_nonneg_left ya (by linarith)⟩
  have supV : ∀ t ∈ Set.Icc 0 T, ∀ k ≤ M,
      r1V k t * (Φ M (k-1) t - Φ M k t) + r2V k t * (Φ M (k+1) t - Φ M k t) ≤ Φ' M k t := by
    intro t ht k hk
    have z1 := (zb t ht (k-1)).1
    have z2 := (zb t ht k).2
    have b := rb t ht k hk _ _ (le_max_right _ _) z1 (le_max_right _ _) z2
    exact Φ_super M k hk ht.1 b.1 b.2.1 b.2.2.1 b.2.2.2 (fun h => by simp [h1V, h])
      (fun h => by simp [h2V, h])
  have supW : ∀ t ∈ Set.Icc 0 T, ∀ k ≤ M,
      r1W k t * (Φ M (k-1) t - Φ M k t) + r2W k t * (Φ M (k+1) t - Φ M k t) ≤ Φ' M k t := by
    intro t ht k hk
    have z1 := (zb t ht k).1
    have z2 := (zb t ht (k+1)).2
    have b := rb t ht k hk _ _ (le_max_right _ _) z1 (le_max_right _ _) z2
    exact Φ_super M k hk ht.1 b.1 b.2.1 b.2.2.1 b.2.2.2 (fun h => by simp [h1W, h])
      (fun h => by simp [h2W, h])
  have rnn : ∀ t ∈ Set.Icc 0 T, ∀ k ≤ M, (0 ≤ r1V k t ∧ r1V k t ≤ M*α) ∧ (0 ≤ r2V k t ∧ r2V k t ≤ M*α)
      ∧ (0 ≤ r1W k t ∧ r1W k t ≤ M*α) ∧ (0 ≤ r2W k t ∧ r2W k t ≤ M*α) := by
    intro t ht k hk
    have kM : (k:ℝ) ≤ M := by exact_mod_cast hk
    have hα : (0:ℝ) ≤ α := by unfold α; norm_num
    have q : ∀ (x y : ℝ), 0 ≤ x → x ≤ α → 0 ≤ y → y ≤ M → 0 ≤ y*x ∧ y*x ≤ M*α := fun x y x0 xa y0' yM =>
      ⟨mul_nonneg y0' x0, mul_le_mul yM xa x0 (Nat.cast_nonneg _)⟩
    exact ⟨q _ _ (le_max_right _ _) (zb t ht (k-1)).1 (Nat.cast_nonneg _) kM,
      q _ _ (le_max_right _ _) (zb t ht k).2 (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k]),
      q _ _ (le_max_right _ _) (zb t ht k).1 (Nat.cast_nonneg _) kM,
      q _ _ (le_max_right _ _) (zb t ht (k+1)).2 (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
  -- upper bound for V
  have upV : ∀ k : Fin (M+1), ∀ τ ∈ Set.Icc 0 T, p.V k.val τ + eps/2 - 2 * Φ M k.val τ ≤ 0 := by
    refine vector_le_zero' (C := 2 * (M*α)) (by unfold α; positivity)
      (v := fun (k : Fin (M+1)) t => p.V k.val t + eps/2 - 2 * Φ M k.val t)
      (v' := fun (k : Fin (M+1)) t => (-(max (p.V k.val t - p.W k.val t) 0)^2/2
        + r1V k.val t * (p.V (k.val-1) t - p.V k.val t) + r2V k.val t * (p.V (k.val+1) t - p.V k.val t))
        - 2 * Φ' M k.val t)
      (fun k t ht => ((p.hV k.val (kle k) t ht).add_const (eps/2)).sub
        (((Φ_deriv M k.val (kle k) ht.1).const_mul 2).hasDerivWithinAt)) (fun k => ?_) (fun t ht k hpos => ?_)
    · rw [p.V0 _ (kle k)]
      have := (abs_le.1 (gdev k.val (kle k))).2
      have := (abs_le.1 (gdev k.val (kle k))).1
      linarith
    · set v : Fin (M+1) → ℝ := fun j => p.V j.val t + eps/2 - 2 * Φ M j.val t with hv
      set S := ∑ j, max (v j) 0 with hS
      have one : ∀ j ≤ M, p.V j t + eps/2 - 2 * Φ M j t ≤ S := by
        intro j hj
        have h1 := single_le_sum (f := fun j => max (v j) 0) (fun _ _ => le_max_right _ _)
          (mem_univ (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (M+1)))
        exact (le_max_left _ _).trans h1
      have S0 : 0 ≤ S := sum_nonneg fun _ _ => le_max_right _ _
      have vk0 : 0 < v k := hpos
      have rr := rnn t ht k.val (kle k)
      have sup := supV t ht k.val (kle k)
      have t1 : r1V k.val t * (v ⟨k.val-1, by have := kle k; omega⟩ - v k) ≤ M*α * S := by
        have h1 := one (k.val-1) (by have := kle k; omega)
        have m := mul_le_mul_of_nonneg_left (show v ⟨k.val-1, by have := kle k; omega⟩ - v k ≤ S by
          show p.V (k.val-1) t + eps/2 - 2 * Φ M (k.val-1) t - v k ≤ S
          linarith) rr.1.1
        exact m.trans (mul_le_mul_of_nonneg_right rr.1.2 S0)
      have t2 : r2V k.val t * (p.V (k.val+1) t + eps/2 - 2 * Φ M (k.val+1) t - v k) ≤ M*α * S := by
        rcases eq_or_lt_of_le (kle k) with h | h
        · have : r2V k.val t = 0 := by simp [h2V, h]
          rw [this, zero_mul]
          exact mul_nonneg (by unfold α; positivity) S0
        have h1 := one (k.val+1) (by omega)
        have m := mul_le_mul_of_nonneg_left (show p.V (k.val+1) t + eps/2 - 2 * Φ M (k.val+1) t - v k ≤ S by
          linarith) rr.2.1.1
        exact m.trans (mul_le_mul_of_nonneg_right rr.2.1.2 S0)
      have sq0 := sq_nonneg (max (p.V k.val t - p.W k.val t) 0)
      have ev : v k = p.V k.val t + eps/2 - 2 * Φ M k.val t := rfl
      have ev1 : v ⟨k.val-1, by have := kle k; omega⟩ = p.V (k.val-1) t + eps/2 - 2 * Φ M (k.val-1) t := rfl
      rw [ev1, ev] at t1
      rw [ev] at t2
      linear_combination t1 + t2 + 2 * sup + (1/2) * sq0
  -- lower bounds for V and W
  set dV : ℕ → ℝ → ℝ := fun k t => -eps/2 - 2 * Φ M k t - p.V k t with hdV
  set dW : ℕ → ℝ → ℝ := fun k t => -eps/2 + y0 t - 2 * Φ M k t - p.W k t with hdW
  have low : ∀ i : Bool × Fin (M+1), ∀ τ ∈ Set.Icc 0 T,
      (if i.1 then dW i.2.val τ else dV i.2.val τ) ≤ 0 := by
    refine vector_le_zero' (C := 2 * (M*α) + 2) (by unfold α; positivity)
      (v := fun (i : Bool × Fin (M+1)) t => if i.1 then dW i.2.val t else dV i.2.val t)
      (v' := fun (i : Bool × Fin (M+1)) t => if i.1 then
        -(y0 t)^2/2 - 2 * Φ' M i.2.val t - (-(max (p.W i.2.val t - p.V i.2.val t) 0)^2/2
          + r1W i.2.val t * (p.W (i.2.val-1) t - p.W i.2.val t)
          + r2W i.2.val t * (p.W (i.2.val+1) t - p.W i.2.val t))
        else -(2 * Φ' M i.2.val t) - (-(max (p.V i.2.val t - p.W i.2.val t) 0)^2/2
          + r1V i.2.val t * (p.V (i.2.val-1) t - p.V i.2.val t)
          + r2V i.2.val t * (p.V (i.2.val+1) t - p.V i.2.val t)))
      (fun i t ht => ?_) (fun i => ?_) (fun t ht i hpos => ?_)
    · obtain ⟨b, k⟩ := i
      cases b
      · simp only [Bool.false_eq_true, if_false]
        have := (((Φ_deriv M k.val (kle k) ht.1).const_mul 2).hasDerivWithinAt
          (s := Set.Icc 0 T)).const_sub (-eps/2)
        exact this.sub (p.hV k.val (kle k) t ht)
      · simp only [if_true]
        have := (((y0_hasDerivAt ht.1).const_add (-eps/2)).sub
          ((Φ_deriv M k.val (kle k) ht.1).const_mul 2)).hasDerivWithinAt (s := Set.Icc 0 T)
        exact this.sub (p.hW k.val (kle k) t ht)
    · obtain ⟨b, k⟩ := i
      have g1 := (abs_le.1 (gdev k.val (kle k)))
      cases b
      · simp only [Bool.false_eq_true, if_false, hdV]
        rw [p.V0 _ (kle k)]; linarith [g1.1]
      · simp only [if_true, hdW]
        rw [p.W0 _ (kle k), y0_zero]; linarith [g1.2]
    · set v : Bool × Fin (M+1) → ℝ := fun i => if i.1 then dW i.2.val t else dV i.2.val t with hv
      set S := ∑ j, max (v j) 0 with hS
      have S0 : 0 ≤ S := sum_nonneg fun _ _ => le_max_right _ _
      have oneV : ∀ j ≤ M, max (dV j t) 0 ≤ S := by
        intro j hj
        exact single_le_sum (f := fun i => max (v i) 0) (fun _ _ => le_max_right _ _)
          (mem_univ ((false, ⟨j, Nat.lt_succ_of_le hj⟩) : Bool × Fin (M+1)))
      have oneW : ∀ j ≤ M, max (dW j t) 0 ≤ S := by
        intro j hj
        exact single_le_sum (f := fun i => max (v i) 0) (fun _ _ => le_max_right _ _)
          (mem_univ ((true, ⟨j, Nat.lt_succ_of_le hj⟩) : Bool × Fin (M+1)))
      obtain ⟨b, k⟩ := i
      have hk := kle k
      have rr := rnn t ht k.val hk
      have y0b := (y_bounds ht).1
      have y00 := (y0_pos ht.1).le
      have tm : ∀ (r : ℝ) (x xk : ℝ), 0 ≤ r → r ≤ M*α → x ≤ S → 0 ≤ xk → r * (x - xk) ≤ M*α*S := by
        intro r x xk r0 rM xS xk0
        have m := mul_le_mul_of_nonneg_left (show x - xk ≤ S by linarith) r0
        exact m.trans (mul_le_mul_of_nonneg_right rM S0)
      cases b
      · simp only [Bool.false_eq_true, if_false] at hpos ⊢
        have sup := supV t ht k.val hk
        have t1 := tm (r1V k.val t) (dV (k.val-1) t) (dV k.val t) rr.1.1 rr.1.2
          ((le_max_left _ _).trans (oneV _ (by omega))) hpos.le
        have t2 : r2V k.val t * (dV (k.val+1) t - dV k.val t) ≤ M*α*S := by
          rcases eq_or_lt_of_le hk with h | h
          · have : r2V k.val t = 0 := by simp [h2V, h]
            rw [this, zero_mul]; exact mul_nonneg (by unfold α; positivity) S0
          exact tm _ _ _ rr.2.1.1 rr.2.1.2 ((le_max_left _ _).trans (oneV _ (by omega))) hpos.le
        have zm : max (p.V k.val t - p.W k.val t) 0 ≤ max (dW k.val t) 0 := by
          refine max_le ?_ (le_max_right _ _)
          refine le_trans ?_ (le_max_left _ _)
          have : p.V k.val t - p.W k.val t = -y0 t - dV k.val t + dW k.val t := by
            simp only [hdV, hdW]; ring
          rw [this]; linarith
        have sq : (max (p.V k.val t - p.W k.val t) 0)^2/2 ≤ S := by
          have h1 := (zb t ht k.val).2
          have h0 := le_max_right (p.V k.val t - p.W k.val t) 0
          have h2 := zm.trans (oneW _ hk)
          unfold α at h1
          have := mul_le_mul h1 h2 h0 (by norm_num : (0:ℝ) ≤ 2)
          rw [sq]; linarith
        have e : -(2 * Φ' M k.val t) - (-(max (p.V k.val t - p.W k.val t) 0)^2/2
              + r1V k.val t * (p.V (k.val-1) t - p.V k.val t)
              + r2V k.val t * (p.V (k.val+1) t - p.V k.val t))
            ≤ (max (p.V k.val t - p.W k.val t) 0)^2/2 + r1V k.val t * (dV (k.val-1) t - dV k.val t)
              + r2V k.val t * (dV (k.val+1) t - dV k.val t) := by
          simp only [hdV]; linear_combination 2 * sup
        refine e.trans ?_
        have : 0 ≤ S := S0
        linarith
      · simp only [if_true] at hpos ⊢
        have sup := supW t ht k.val hk
        have t1 := tm (r1W k.val t) (dW (k.val-1) t) (dW k.val t) rr.2.2.1.1 rr.2.2.1.2
          ((le_max_left _ _).trans (oneW _ (by omega))) hpos.le
        have t2 : r2W k.val t * (dW (k.val+1) t - dW k.val t) ≤ M*α*S := by
          rcases eq_or_lt_of_le hk with h | h
          · have : r2W k.val t = 0 := by simp [h2W, h]
            rw [this, zero_mul]; exact mul_nonneg (by unfold α; positivity) S0
          exact tm _ _ _ rr.2.2.2.1 rr.2.2.2.2 ((le_max_left _ _).trans (oneW _ (by omega))) hpos.le
        have zm : max (p.W k.val t - p.V k.val t) 0 ≤ y0 t + max (dV k.val t) 0 := by
          refine max_le ?_ (add_nonneg y00 (le_max_right _ _))
          have : p.W k.val t - p.V k.val t = y0 t - dW k.val t + dV k.val t := by
            simp only [hdV, hdW]; ring
          rw [this]; linarith [le_max_left (dV k.val t) 0]
        have sq : (max (p.W k.val t - p.V k.val t) 0)^2/2 - (y0 t)^2/2 ≤ 2 * S := by
          have h1 := (zb t ht k.val).1
          have h0 := le_max_right (p.W k.val t - p.V k.val t) 0
          have h2 := oneV _ hk
          unfold α at h1
          set z := max (p.W k.val t - p.V k.val t) 0
          rcases le_total z (y0 t) with h | h
          · have := pow_le_pow_left₀ h0 h 2
            linarith
          · have m := mul_le_mul (show z - y0 t ≤ S by linarith) (show z + y0 t ≤ 4 by linarith)
              (by linarith) S0
            have e : z^2/2 - (y0 t)^2/2 = (z - y0 t) * (z + y0 t)/2 := by ring
            rw [e]; linarith
        have e : -(y0 t)^2/2 - 2 * Φ' M k.val t - (-(max (p.W k.val t - p.V k.val t) 0)^2/2
              + r1W k.val t * (p.W (k.val-1) t - p.W k.val t)
              + r2W k.val t * (p.W (k.val+1) t - p.W k.val t))
            ≤ ((max (p.W k.val t - p.V k.val t) 0)^2/2 - (y0 t)^2/2)
              + r1W k.val t * (dW (k.val-1) t - dW k.val t)
              + r2W k.val t * (dW (k.val+1) t - dW k.val t) := by
          simp only [hdW]; linear_combination 2 * sup
        refine e.trans ?_
        linarith
  intro k hk τ hτ
  have a := upV ⟨k, Nat.lt_succ_of_le hk⟩ τ hτ
  have b := low (true, ⟨k, Nat.lt_succ_of_le hk⟩) τ hτ
  simp only [if_true, hdW] at a b
  unfold NSol.Z
  linarith

/-! ### Lemma 2: below b the values of Gamma are those of G_w -/

lemma NSol.lemma2 {R : Ramp} {w : ℝ} (hw : 0 < w) (hwθ : w ≤ θ) (p : NSol R w M) (s : GSol R w M)
    (hM : 100 ≤ M) (hb : ∀ τ ∈ Set.Icc 0 T, 0 ≤ p.Z (bb M) τ) :
    ∀ k < bb M, ∀ τ ∈ Set.Icc 0 T, p.V k τ = s.V k τ ∧ p.W k τ = s.W k τ := by
  set b := bb M with hbdef
  have hbM : b ≤ M := by rw [hbdef]; unfold bb; omega
  -- bounds for the G_w solution
  have sW : ∀ k ≤ M, ∀ t ∈ Set.Icc 0 T, s.W k t ≤ 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk t ht
      have := le_zero_of_deriv (C := 0) (a := 0) (b := T) (v := fun u => s.W k u - 1)
        (v' := fun u => -(max (s.W k u - s.V k u) 0)^2/2
            - (k:ℝ) * max (s.W k u - s.V k u) 0 * (s.W k u - s.W (k-1) u))
        (fun u hu => (s.hW k hk u hu).sub_const 1)
        (by
          rw [s.W0 k hk]; have := (g2_bounds R w (k/M)).2; unfold α at this; linarith)
        (fun u hu hpos => by
          rw [zero_mul]
          have h1 : 0 ≤ (k:ℝ) * max (s.W k u - s.V k u) 0 * (s.W k u - s.W (k-1) u) := by
            by_cases h0 : k = 0
            · simp [h0]
            have h2 := ih (k-1) (by omega) (by omega) u hu
            exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) (by linarith)
          have := sq_nonneg (max (s.W k u - s.V k u) 0)
          linarith) t ht
      linarith
  have sbound : ∀ t ∈ Set.Icc 0 T, ∀ k ≤ M, |s.V k t| ≤ 1 ∧ |s.W k t| ≤ 1 := by
    intro t ht k hk
    have hJ : J = 9/10 := by unfold J α eps; norm_num
    have hV : s.V k t = -1 + 9/10 * s.Ψ k t := by
      rw [s.lemmaB hw hwθ k hk t ht, hJ]; unfold α; ring
    have P0 := s.Ψ_nonneg hw hwθ k ht
    have P1 := s.Ψ_le_one hw hwθ k t ht
    have Z := (s.Z_pos hw hk ht).le
    unfold GSol.Z at Z
    have hW := sW k hk t ht
    constructor
    · rw [hV, abs_le]; constructor <;> linarith
    · rw [abs_le]; refine ⟨?_, hW⟩
      have : -1 ≤ s.V k t := by rw [hV]; linarith
      linarith
  have ev : ∀ k ≤ M, (fin M k).val = k := fun k hk => by simp [fin, hk]
  have efin : ∀ k : Fin (M+1), fin M k.val = k := fun k => by
    ext; simp only [fin]; have := k.2; omega
  have kle : ∀ k : Fin (M+1), k.val ≤ M := fun k => Nat.lt_succ_iff.1 k.2
  set up : ℝ → Bool × Fin (M+1) → ℝ := fun t i => if i.1 then p.W i.2.val t else p.V i.2.val t with hup
  set us : ℝ → Bool × Fin (M+1) → ℝ := fun t i =>
    if i.2.val < b then (if i.1 then s.W i.2.val t else s.V i.2.val t) else up t i with hus
  set merge : ℝ → (Bool × Fin (M+1) → ℝ) → (Bool × Fin (M+1) → ℝ) :=
    fun t x i => if i.2.val < b then x i else up t i with hmerge
  set F : ℝ → (Bool × Fin (M+1) → ℝ) → (Bool × Fin (M+1) → ℝ) := fun t x i =>
    if i.2.val < b then field M 1 (merge (projIcc 0 T T_pos.le t) x) i
    else field M 1 (up (projIcc 0 T T_pos.le t)) i with hF
  -- F is Lipschitz in x
  have hfl : ∃ K : ℝ≥0, LipschitzWith K (field M 1) := by
    obtain ⟨K, C, hK, _⟩ := BL.pi (F := field M 1) (field_BL 1)
    exact ⟨K, hK⟩
  obtain ⟨K, hK⟩ := hfl
  have hml : ∀ t, LipschitzWith 1 (merge t) := by
    intro t
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul]
    refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
    simp only [hmerge]
    split
    · exact dist_le_pi_dist x y i
    · rw [dist_self]; exact dist_nonneg
  have hFl : ∀ t, LipschitzWith K (F t) := by
    intro t
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    refine (dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).2 fun i => ?_
    simp only [hF]
    split
    · have h1 := (hK.comp (hml (projIcc 0 T T_pos.le t))).dist_le_mul x y
      rw [mul_one] at h1
      exact (dist_le_pi_dist _ _ i).trans h1
    · rw [dist_self]; exact mul_nonneg (NNReal.coe_nonneg _) dist_nonneg
  have pproj : ∀ t ∈ Set.Icc 0 T, ((projIcc 0 T T_pos.le t : Set.Icc (0:ℝ) T) : ℝ) = t := fun t ht => by
    rw [projIcc_of_mem _ ht]
  have cp : ∀ t ∈ Set.Icc 0 T, ∀ i, clip 1 (up t i) = up t i := by
    intro t ht i
    refine clip_of ?_
    simp only [hup]; split
    · exact (p.bound t ht _).2
    · exact (p.bound t ht _).1
  have cs : ∀ t ∈ Set.Icc 0 T, ∀ i, clip 1 (us t i) = us t i := by
    intro t ht i
    refine clip_of ?_
    simp only [hus]; split
    · split
      · exact (sbound t ht _ (kle _)).2
      · exact (sbound t ht _ (kle _)).1
    · simp only [hup]; split
      · exact (p.bound t ht _).2
      · exact (p.bound t ht _).1
  have cV : ∀ t ∈ Set.Icc 0 T, ∀ j, clip 1 (p.V j t) = p.V j t := fun t ht j =>
    clip_of (p.bound t ht j).1
  have cW : ∀ t ∈ Set.Icc 0 T, ∀ j, clip 1 (p.W j t) = p.W j t := fun t ht j =>
    clip_of (p.bound t ht j).2
  have pderiv : ∀ i, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun t => up t i) (field M 1 (up t) i) (Set.Icc 0 T) t := by
    intro i t ht
    obtain ⟨c, k⟩ := i
    have hk := kle k
    have h1 : (fin M (k.val - 1)).val = k.val - 1 := ev _ (by omega)
    have h2 : (fin M k.val) = k := efin k
    have h3 : (M:ℝ) - k.val = 0 ∨ (fin M (k.val+1)).val = k.val+1 := by
      rcases eq_or_lt_of_le hk with h | h
      · left; rw [h]; ring
      · right; exact ev _ (by omega)
    cases c
    · simp only [hup, Bool.false_eq_true, if_false]
      refine (p.hV k.val hk t ht).congr_deriv ?_
      simp only [field, Bool.false_eq_true, if_false]
      simp only [hup, Bool.false_eq_true, if_false, if_true, h1, h2, cV t ht, cW t ht]
      rcases h3 with h3 | h3
      · rw [h3]; ring
      · rw [h3]; ring
    · simp only [hup, if_true]
      refine (p.hW k.val hk t ht).congr_deriv ?_
      simp only [field, if_true]
      simp only [hup, Bool.false_eq_true, if_false, if_true, h1, h2, cV t ht, cW t ht]
      rcases h3 with h3 | h3
      · rw [h3]; ring
      · rw [h3]; ring
  have huF : ∀ i, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun t => up t i) (F t (up t) i) (Set.Icc 0 T) t := by
    intro i t ht
    have e : merge t (up t) = up t := by
      funext j; simp only [hmerge]; split <;> rfl
    have : F t (up t) i = field M 1 (up t) i := by
      simp only [hF, pproj t ht, e, ite_self]
    rw [this]; exact pderiv i t ht
  have hsF : ∀ i, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun t => us t i) (F t (us t) i) (Set.Icc 0 T) t := by
    intro i t ht
    have e : merge t (us t) = us t := by
      funext j; simp only [hmerge, hus]; split <;> rfl
    by_cases hib : i.2.val < b
    swap
    · have e1 : (fun t => us t i) = fun t => up t i := by
        funext u; simp only [hus, if_neg hib]
      have e2 : F t (us t) i = field M 1 (up t) i := by
        simp only [hF, if_neg hib, pproj t ht]
      rw [e1, e2]; exact pderiv i t ht
    have e2 : F t (us t) i = field M 1 (us t) i := by
      simp only [hF, if_pos hib, pproj t ht, e]
    rw [e2]
    obtain ⟨c, k⟩ := i
    have hk := kle k
    simp only at hib
    have h1 : (fin M (k.val - 1)).val = k.val - 1 := ev _ (by omega)
    have h2 : (fin M k.val) = k := efin k
    have h3 : (fin M (k.val+1)).val = k.val+1 := ev _ (by omega)
    have h1b : k.val - 1 < b := by omega
    have zk : max (s.V k.val t - s.W k.val t) 0 = 0 := by
      have := (s.Z_pos hw hk ht).le
      unfold GSol.Z at this
      exact max_eq_right (by linarith)
    have q := cs t ht
    cases c
    · have e3 : (fun t => us t (false, k)) = s.V k.val := by
        funext u; simp only [hus, if_pos hib, Bool.false_eq_true, if_false]
      rw [e3]
      refine (s.hV k.val hk t ht).congr_deriv ?_
      simp only [field, Bool.false_eq_true, if_false, q]
      simp only [hus, hup, Bool.false_eq_true, if_false, if_true, h1, h2, if_pos hib, if_pos h1b, zk]
      ring
    · have e3 : (fun t => us t (true, k)) = s.W k.val := by
        funext u; simp only [hus, if_pos hib, if_true]
      rw [e3]
      refine (s.hW k.val hk t ht).congr_deriv ?_
      have zk1 : max (us t (false, fin M (k.val+1)) - us t (true, fin M (k.val+1))) 0 = 0 := by
        refine max_eq_right ?_
        simp only [hus, hup, h3, Bool.false_eq_true, if_false, if_true]
        split
        · rename_i hlt
          have := (s.Z_pos hw (show k.val+1 ≤ M by omega) ht).le
          unfold GSol.Z at this; linarith
        · have hkb : k.val + 1 = b := by omega
          have := hb t ht
          rw [← hkb] at this
          unfold NSol.Z at this; linarith
      simp only [field, if_true, q, zk1]
      simp only [hus, hup, Bool.false_eq_true, if_false, if_true, h1, h2, if_pos hib, if_pos h1b]
      ring
  have h0 : up 0 = us 0 := by
    funext i
    obtain ⟨c, k⟩ := i
    simp only [hus]
    split
    swap
    · rfl
    rename_i hib
    have hk := kle k
    have hkb : (k.val:ℝ) ≤ 4/5 * M := by
      have h1 := (bb_bounds M).2
      rw [← hbdef] at h1
      have h2 : ((k.val+1 : ℕ):ℝ) ≤ b := by exact_mod_cast hib
      push_cast at h2
      linarith
    have gg : gfull R w (k.val/M) = g2 R w (k.val/M) := by
      have hM' : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
      have : R.lam (((k.val:ℝ)/M - n1 - 1/100)/(1/100)) = 1 := by
        refine R.one _ ?_
        rw [div_le_iff₀ (by norm_num)]
        have : (k.val:ℝ)/M ≤ 4/5 := by rw [div_le_iff₀ hM']; exact hkb
        unfold n1; linarith
      unfold gfull; rw [this]; ring
    cases c
    · simp only [hup, Bool.false_eq_true, if_false, p.V0 _ hk, s.V0 _ hk, gg]
    · simp only [hup, if_true, p.W0 _ hk, s.W0 _ hk, gg]
  have main := unique_sys F K hFl up us huF hsF h0
  intro k hk τ hτ
  have hkM : k ≤ M := hk.le.trans hbM
  have a := congrFun (main τ hτ) (false, fin M k)
  have c := congrFun (main τ hτ) (true, fin M k)
  simp only [hus, hup, ev k hkM, if_pos hk, Bool.false_eq_true, if_false, if_true] at a c
  exact ⟨a, c⟩

end ShortProof

end

/-! ### Part 6 -/
section

set_option linter.all false

namespace ShortProof

open Set Real Finset Filter
open scoped NNReal Topology

/-! ## Stage 9: the end share -/

/-- falling factorial of a real number -/
noncomputable def ff (m : ℕ) (x : ℝ) : ℝ := ∏ j ∈ Finset.range m, (x - j)

lemma ff_pos {m : ℕ} {x : ℝ} (h : (m:ℝ) ≤ x) : 0 < ff m x :=
  prod_pos fun j hj => by
    have : (j:ℝ) + 1 ≤ m := by exact_mod_cast (Finset.mem_range.1 hj)
    linarith

lemma ff_nat (m K : ℕ) : ff m (K:ℝ) = (K.descFactorial m : ℝ) := by
  induction m with
  | zero => simp [ff]
  | succ n ih =>
    have e : ff (n+1) (K:ℝ) = ff n K * ((K:ℝ) - n) := prod_range_succ _ _
    rw [e, ih, Nat.descFactorial_succ]
    rcases le_or_gt n K with h | h
    · push_cast [Nat.cast_sub h]; ring
    · rw [Nat.descFactorial_of_lt h]; simp

lemma desc_step (m K : ℕ) : (K:ℝ) * (((K-1).descFactorial m : ℝ) - (K.descFactorial m : ℝ))
    = -(m:ℝ) * (K.descFactorial m : ℝ) := by
  rcases Nat.eq_zero_or_pos K with h | h
  · subst h
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp
    · simp [Nat.descFactorial_of_lt hm]
  have h1 : K * (K-1).descFactorial m = (K - m) * K.descFactorial m := by
    obtain ⟨n, rfl⟩ : ∃ n, K = n+1 := ⟨K-1, by omega⟩
    rw [Nat.add_sub_cancel, ← Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
  rcases le_or_gt m K with hm | hm
  · have h2 : (K:ℝ) * ((K-1).descFactorial m : ℝ) = ((K:ℝ) - m) * (K.descFactorial m : ℝ) := by
      rw [← Nat.cast_sub hm]; exact_mod_cast h1
    linear_combination h2
  · rw [Nat.descFactorial_of_lt hm, Nat.descFactorial_of_lt (show K-1 < m by omega)]; simp

lemma ff_deriv {m : ℕ} {F : ℝ → ℝ} {F' t : ℝ} (hF : HasDerivAt F F' t) (h : (m:ℝ) ≤ F t) :
    HasDerivAt (fun t => ff m (F t)) (ff m (F t) * ∑ j ∈ Finset.range m, F' / (F t - j)) t := by
  have := HasDerivAt.fun_finsetProd (u := Finset.range m) (f := fun j t => F t - (j:ℝ))
    (f' := fun _ => F') (x := t) (fun j _ => hF.sub_const _)
  refine this.congr_deriv ?_
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' : (j:ℝ) + 1 ≤ m := by exact_mod_cast (Finset.mem_range.1 hj)
  have ne : F t - j ≠ 0 := by
    have : 0 < F t - j := by linarith
    exact this.ne'
  unfold ff
  rw [smul_eq_mul, ← mul_prod_erase (Finset.range m) (fun j => F t - (j:ℝ)) hj]
  field_simp

/-- log of the front of the barrier: c(tau) = -2.6e-6 + 5e-6 tau -/
noncomputable def cf (τ : ℝ) : ℝ := -(26/10000000) + 5/1000000 * τ
/-- F(tau) = x_p(tau) M e^{c(tau)} -/
noncomputable def Fr (M : ℕ) (τ : ℝ) : ℝ := xp τ * M * exp (cf τ)
noncomputable def mm (M : ℕ) : ℕ := M/1000

lemma xp_bounds {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) : θ ≤ xp τ ∧ xp τ ≤ 3/10 := by
  have h1 := hτ.1
  have h2 : τ ≤ 4/5 := hτ.2
  unfold xp α eps θ
  constructor <;> nlinarith

lemma Fr_low (M : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) : (M:ℝ)/10 ≤ Fr M τ := by
  have h1 := (xp_bounds hτ).1
  have h2 : 9/10 ≤ exp (cf τ) := by
    have h := add_one_le_exp (cf τ)
    unfold cf at h ⊢
    have := hτ.1
    linarith
  have h3 := mul_le_mul h1 h2 (by norm_num) (le_trans (by unfold θ; norm_num : (0:ℝ) ≤ θ) h1)
  have h4 := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) M)
  unfold Fr θ at *
  have := Nat.cast_nonneg (α := ℝ) M
  linarith

lemma Fr_deriv (M : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    HasDerivAt (Fr M) (Fr M τ * ((y0 τ + y1 τ)/2 + 5/1000000)) τ := by
  have h1 : HasDerivAt xp (xp τ * ((y0 τ + y1 τ)/2)) τ := by
    have a : HasDerivAt (fun t => 1 + α*t/2) (α/2) τ := by
      simpa using (((hasDerivAt_id τ).const_mul α).div_const 2).const_add 1
    have b : HasDerivAt (fun t => 1 + eps*t/2) (eps/2) τ := by
      simpa using (((hasDerivAt_id τ).const_mul eps).div_const 2).const_add 1
    have := (a.const_mul θ).mul b
    refine this.congr_deriv ?_
    have p := (one_add_pos hτ.1)
    unfold xp y0 y1
    generalize hA : 1 + α*τ/2 = A at p ⊢
    generalize hB : 1 + eps*τ/2 = B at p ⊢
    have n1 := p.1.ne'
    have n2 := p.2.ne'
    field_simp
    ring
  have h2 : HasDerivAt (fun t => exp (cf t)) (exp (cf τ) * (5/1000000)) τ := by
    have : HasDerivAt cf (5/1000000) τ := by
      have := ((hasDerivAt_id τ).const_mul (5/1000000 : ℝ)).const_add (-(26/10000000))
      rw [mul_one] at this
      exact this
    exact this.exp
  have := (h1.mul_const (M:ℝ)).mul h2
  refine this.congr_deriv ?_
  unfold Fr; ring

/-- a(tau) = e^{3 eta tau}/(1+tau)^2 = exp(-int_0^tau (y1 - 3 eta)) -/
noncomputable def af (η τ : ℝ) : ℝ := exp (3*η*τ) / (1+τ)^2

lemma af_deriv {η τ : ℝ} (hτ : 0 ≤ τ) : HasDerivAt (af η) (-(y1 τ - 3*η) * af η τ) τ := by
  have h0 : 0 < 1 + τ := by linarith
  have a : HasDerivAt (fun t => exp (3*η*t)) (exp (3*η*τ) * (3*η)) τ := by
    simpa using ((hasDerivAt_id τ).const_mul (3*η)).exp
  have b : HasDerivAt (fun t => (1+t)^2) (2*(1+τ)) τ := by
    have := ((hasDerivAt_id τ).const_add 1).pow 2
    exact this.congr_deriv (by simp)
  have := a.div b (pow_ne_zero 2 h0.ne')
  refine this.congr_deriv ?_
  have e : y1 τ = 2/(1+τ) := by unfold y1 α; congr 1; ring
  rw [e]; unfold af; field_simp; ring

/-- The barrier for the expected share in the pure death phase. -/
lemma share_barrier {N M : ℕ} (hM : 10000000 ≤ M) {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1/100000000)
    (b : ℕ) (Z : ℕ → ℝ → ℝ) (hZpos : ∀ k < b, ∀ τ ∈ Set.Icc 0 T, 0 ≤ Z k τ)
    (hfront : ∀ τ ∈ Set.Icc 0 T, ∀ k < b, (k:ℝ) ≤ Fr M τ → y1 τ - 3*η ≤ Z k τ)
    (u : ℕ → ℝ → ℝ)
    (hu : ∀ K ≤ b, ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt (u K)
      ((K:ℝ) * Z (K-1) τ * (u (K-1) τ - u K τ)) (Set.Icc 0 T) τ)
    (hu0 : ∀ K ≤ b, u K 0 = (K:ℝ)/N) (hbN : b ≤ N) (hN : 0 < N) (hb0 : 0 < b) :
    ∀ K ≤ b, ∀ τ ∈ Set.Icc 0 T,
      u K τ ≤ (K:ℝ)/N * af η τ + (K.descFactorial (mm M) : ℝ) / ff (mm M) (Fr M τ) := by
  set m := mm M with hm
  have hM' : (10000000:ℝ) ≤ M := by exact_mod_cast hM
  have mM : (m:ℝ) ≤ M/1000 := by
    have h : 1000 * m ≤ M := by rw [hm]; unfold mm; omega
    have : ((1000*m : ℕ):ℝ) ≤ M := by exact_mod_cast h
    push_cast at this; linarith
  have mF : ∀ τ ∈ Set.Icc 0 T, (m:ℝ) ≤ Fr M τ / 100 := by
    intro τ hτ
    have := Fr_low M hτ
    linarith
  have mF' : ∀ τ ∈ Set.Icc 0 T, (m:ℝ) ≤ Fr M τ := by
    intro τ hτ
    have := mF τ hτ
    have := Fr_low M hτ
    linarith
  have af0 : ∀ τ : ℝ, 0 ≤ τ → 0 ≤ af η τ := fun τ h =>
    div_nonneg (exp_pos _).le (sq_nonneg _)
  -- u lies in [0,1]
  have rate : ∀ K ≤ b, ∀ τ ∈ Set.Icc 0 T, 0 ≤ (K:ℝ) * Z (K-1) τ := by
    intro K hK τ hτ
    by_cases h : K = 0
    · simp [h]
    exact mul_nonneg (Nat.cast_nonneg _) (hZpos (K-1) (by omega) τ hτ)
  have u1 : ∀ K ≤ b, ∀ τ ∈ Set.Icc 0 T, u K τ ≤ 1 := by
    intro K
    induction K using Nat.strong_induction_on with
    | _ K ih =>
      intro hK τ hτ
      have := le_zero_of_deriv (C := 0) (a := 0) (b := T) (v := fun t => u K t - 1)
        (v' := fun t => (K:ℝ) * Z (K-1) t * (u (K-1) t - u K t))
        (fun t ht => (hu K hK t ht).sub_const 1)
        (by
          rw [hu0 K hK, sub_nonpos, div_le_one (by exact_mod_cast hN)]
          exact_mod_cast hK.trans hbN)
        (fun t ht hpos => by
          rw [zero_mul]
          by_cases h : K = 0
          · simp [h]
          have := ih (K-1) (by omega) (by omega) t ht
          exact mul_nonpos_of_nonneg_of_nonpos (rate K hK t ht) (by linarith)) τ hτ
      linarith
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    intro hK τ hτ
    set B : ℝ → ℝ := fun t => (K:ℝ)/N * af η t + (K.descFactorial m : ℝ) / ff m (Fr M t) with hB
    set B' : ℝ → ℝ := fun t => (K:ℝ)/N * (-(y1 t - 3*η) * af η t)
      - (K.descFactorial m : ℝ) / ff m (Fr M t)
        * ∑ j ∈ Finset.range m, (Fr M t * ((y0 t + y1 t)/2 + 5/1000000)) / (Fr M t - j) with hB'
    have hBd : ∀ t ∈ Set.Icc 0 T, HasDerivAt B (B' t) t := by
      intro t ht
      have h1 := (af_deriv (η := η) ht.1).const_mul ((K:ℝ)/N)
      have hf := ff_deriv (Fr_deriv M ht) (mF' t ht)
      have ne := (ff_pos (mF' t ht)).ne'
      have h2 := (hasDerivAt_const t (K.descFactorial m : ℝ)).div hf ne
      refine (h1.add h2).congr_deriv ?_
      simp only [hB']
      field_simp; ring
    have := le_zero_of_deriv (C := 0) (a := 0) (b := T) (v := fun t => u K t - B t)
      (v' := fun t => (K:ℝ) * Z (K-1) t * (u (K-1) t - u K t) - B' t)
      (fun t ht => (hu K hK t ht).sub (hBd t ht).hasDerivWithinAt)
      (by
        have h0 : (0:ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, T_pos.le⟩
        have : 0 ≤ (K.descFactorial m : ℝ) / ff m (Fr M 0) :=
          div_nonneg (Nat.cast_nonneg _) (ff_pos (mF' 0 h0)).le
        have e : af η 0 = 1 := by simp [af]
        simp only [hB, e, hu0 K hK]; linarith)
      (fun t ht hpos => by
        rw [zero_mul]
        have Fp := ff_pos (mF' t ht)
        have d0 : (0:ℝ) ≤ (K.descFactorial m : ℝ) / ff m (Fr M t) :=
          div_nonneg (Nat.cast_nonneg _) Fp.le
        have KN : 0 ≤ (K:ℝ)/N := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        -- above the front the barrier exceeds 1
        have below : (K:ℝ) < Fr M t := by
          by_contra hc
          push Not at hc
          have h1 : ff m (Fr M t) ≤ (K.descFactorial m : ℝ) := by
            rw [← ff_nat]
            refine Finset.prod_le_prod₀ (fun j hj => ?_) (fun j _ => by linarith)
            have : (j:ℝ) + 1 ≤ m := by exact_mod_cast (Finset.mem_range.1 hj)
            have := mF' t ht
            linarith
          have h2 : 1 ≤ (K.descFactorial m : ℝ) / ff m (Fr M t) := by
            rw [one_le_div Fp]; exact h1
          have h3 := mul_nonneg KN (af0 t ht.1)
          have h4 := u1 K hK t ht
          simp only [hB] at hpos
          linarith
        have hK0 : K ≠ 0 := by
          rintro rfl
          have h1 := hu0 0 hK
          -- u 0 is constant
          have h2 := le_zero_of_deriv (C := 0) (a := 0) (b := T) (v := fun t => u 0 t)
            (v' := fun t => 0) (fun t ht => by simpa using hu 0 hK t ht)
            (by rw [h1]; simp) (fun _ _ _ => by simp) t ht
          have h3 : 0 ≤ B t := by
            have : 0 ≤ (((0:ℕ)):ℝ)/N := by simp
            exact add_nonneg (mul_nonneg KN (af0 t ht.1)) d0
          linarith
        have hz : y1 t - 3*η ≤ Z (K-1) t := by
          refine hfront t ht (K-1) (by omega) (le_trans ?_ below.le)
          exact_mod_cast Nat.sub_le K 1
        have rt := rate K hK t ht
        have prev := ih (K-1) (by omega) (by omega) t ht
        have m1 := mul_le_mul_of_nonneg_left (show u (K-1) t - u K t ≤ (u (K-1) t - B t) + 0 - (u K t - B t) by
          linarith) rt
        have m2 : (K:ℝ) * Z (K-1) t * (u (K-1) t - B t) ≤
            (K:ℝ) * Z (K-1) t * (((K-1 : ℕ):ℝ)/N * af η t + ((K-1).descFactorial m : ℝ) / ff m (Fr M t) - B t) :=
          mul_le_mul_of_nonneg_left (by linarith) rt
        have m3 := mul_nonneg rt hpos.le
        -- the barrier is a supersolution
        have gen : (K:ℝ) * Z (K-1) t * (((K-1 : ℕ):ℝ)/N * af η t + ((K-1).descFactorial m : ℝ) / ff m (Fr M t) - B t)
            ≤ B' t := by
          have e1 : (((K-1 : ℕ)):ℝ) = (K:ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]; simp
          have ds := desc_step m K
          have e2 : (K:ℝ) * Z (K-1) t * (((K-1 : ℕ):ℝ)/N * af η t + ((K-1).descFactorial m : ℝ) / ff m (Fr M t) - B t)
              = -((K:ℝ)/N * af η t) * Z (K-1) t
                - (m:ℝ) * Z (K-1) t * ((K.descFactorial m : ℝ) / ff m (Fr M t)) := by
            simp only [hB, e1]
            linear_combination (Z (K-1) t / ff m (Fr M t)) * ds
          rw [e2]
          have s1 : -((K:ℝ)/N * af η t) * Z (K-1) t ≤ (K:ℝ)/N * (-(y1 t - 3*η) * af η t) := by
            have := mul_le_mul_of_nonneg_left hz (mul_nonneg KN (af0 t ht.1))
            linarith
          have s2 : ∑ j ∈ Finset.range m, (Fr M t * ((y0 t + y1 t)/2 + 5/1000000)) / (Fr M t - j)
              ≤ (m:ℝ) * Z (K-1) t := by
            have each : ∀ j ∈ Finset.range m,
                (Fr M t * ((y0 t + y1 t)/2 + 5/1000000)) / (Fr M t - j) ≤ Z (K-1) t := by
              intro j hj
              have hj' : (j:ℝ) + 1 ≤ m := by exact_mod_cast (Finset.mem_range.1 hj)
              have Fl := Fr_low M ht
              have h1 := mF t ht
              have den : 0 < Fr M t - j := by linarith
              rw [div_le_iff₀ den]
              have y := y_bounds ht
              have y00 := (y0_pos ht.1).le
              have y1b : y1 t ≤ 2 := by
                have := y1_le ht.1
                unfold α at this; exact this
              have F0 : 0 ≤ Fr M t := by linarith
              have s3 : (y0 t + y1 t)/2 + 5/1000000 ≤ 99/100 * (y1 t - 3*η) := by
                linarith [y.1, y.2]
              have s4 := mul_le_mul_of_nonneg_left s3 F0
              have s5 := mul_le_mul_of_nonneg_left (show 99/100 * Fr M t ≤ Fr M t - j by linarith)
                (show 0 ≤ y1 t - 3*η by linarith [y.2])
              have s6 := mul_le_mul_of_nonneg_right hz den.le
              linarith
            have := sum_le_sum each
            rwa [sum_const, card_range, nsmul_eq_mul] at this
          have s7 := mul_le_mul_of_nonneg_left s2 d0
          simp only [hB']
          linear_combination s1 + s7
        linear_combination m1 + m2 + m3 + gen) τ hτ
    simp only [hB] at this
    linarith

/-! ## The N-player game on state vectors -/

/-- x i = true: player i is in state -1. -/
def flip' {N : ℕ} (x : Fin N → Bool) (i : Fin N) : Fin N → Bool := Function.update x i (!x i)

noncomputable def spin (b : Bool) : ℝ := if b then -1 else 1

/-- mean state of the other players -/
noncomputable def mbar {N : ℕ} (x : Fin N → Bool) (i : Fin N) : ℝ :=
  (∑ j ∈ univ.erase i, spin (x j)) / ((N:ℝ) - 1)

/-- terminal cost of player i: - x_i f(mbar_i) -/
noncomputable def term (f : ℝ → ℝ) {N : ℕ} (i : Fin N) (x : Fin N → Bool) : ℝ :=
  -(spin (x i)) * f (mbar x i)

/-- equilibrium rate of player j (tau = time to go) -/
noncomputable def rate {N : ℕ} (v : Fin N → (Fin N → Bool) → ℝ → ℝ) (j : Fin N) (x : Fin N → Bool) (τ : ℝ) : ℝ :=
  max (v j x τ - v j (flip' x j) τ) 0

/-- The Nash system of the N-player game, in time to go tau on [0,T]. -/
structure NashSys (f : ℝ → ℝ) (N : ℕ) (v : Fin N → (Fin N → Bool) → ℝ → ℝ) : Prop where
  eq : ∀ i x, ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt (v i x)
    (-(rate v i x τ)^2/2 + ∑ j ∈ univ.erase i, rate v j x τ * (v i (flip' x j) τ - v i x τ))
    (Set.Icc 0 T) τ
  init : ∀ i x, v i x 0 = term f i x

/-- Cost of player i under feedback rates a (backward equation of the controlled chain). -/
structure CostSys (f : ℝ → ℝ) (N : ℕ) (a : Fin N → (Fin N → Bool) → ℝ → ℝ) (i : Fin N)
    (u : (Fin N → Bool) → ℝ → ℝ) : Prop where
  eq : ∀ x, ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt (u x)
    ((a i x τ)^2/2 + ∑ j, a j x τ * (u (flip' x j) τ - u x τ)) (Set.Icc 0 T) τ
  init : ∀ x, u x 0 = term f i x

/-- number of players in -1 -/
def count {N : ℕ} (x : Fin N → Bool) : ℕ := (univ.filter fun j => x j = true).card
/-- number of other players in -1 -/
def oth {N : ℕ} (x : Fin N → Bool) (i : Fin N) : ℕ := ((univ.erase i).filter fun j => x j = true).card

/-- expected final share of players in -1, under the feedback rates a: u(tau,x) -/
structure ShareSys (N : ℕ) (a : Fin N → (Fin N → Bool) → ℝ → ℝ) (u : (Fin N → Bool) → ℝ → ℝ) : Prop where
  eq : ∀ x, ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt (u x)
    (∑ j, a j x τ * (u (flip' x j) τ - u x τ)) (Set.Icc 0 T) τ
  init : ∀ x, u x 0 = (count x : ℝ)/N

variable {N : ℕ}

lemma oth_le (x : Fin N → Bool) (i : Fin N) : oth x i ≤ N-1 := by
  unfold oth
  refine (card_filter_le _ _).trans (le_of_eq ?_)
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

lemma oth_flip_self (x : Fin N → Bool) (i : Fin N) : oth (flip' x i) i = oth x i := by
  unfold oth flip'
  congr 1
  refine filter_congr fun j hj => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hj)]

lemma oth_flip {x : Fin N → Bool} {i j : Fin N} (h : j ≠ i) :
    oth (flip' x j) i = if x j then oth x i - 1 else oth x i + 1 := by
  unfold oth flip'
  have hj : j ∈ univ.erase i := mem_erase.2 ⟨h, mem_univ _⟩
  cases hx : x j
  · have e : ((univ.erase i).filter fun k => Function.update x j (!false) k = true)
        = insert j ((univ.erase i).filter fun k => x k = true) := by
      ext k
      by_cases hk : k = j
      · subst hk; simp [h, Function.update_self]
      · simp [hk, Function.update_of_ne hk]
    rw [e, card_insert_of_notMem (by simp [hx])]; simp
  · have e : ((univ.erase i).filter fun k => Function.update x j (!true) k = true)
        = ((univ.erase i).filter fun k => x k = true).erase j := by
      ext k
      by_cases hk : k = j
      · subst hk; simp [Function.update_self]
      · simp [hk, Function.update_of_ne hk]
    rw [e, card_erase_of_mem (by simp [h, hx])]; simp

lemma oth_split (x : Fin N → Bool) (i j : Fin N) (h : j ≠ i) :
    oth x j + (if x j then 1 else 0) = oth x i + (if x i then 1 else 0) := by
  have key : ∀ k : Fin N, oth x k + (if x k then 1 else 0) = count x := by
    intro k
    unfold oth count
    rw [show univ.filter (fun j => x j = true) = (insert k (univ.erase k)).filter (fun j => x j = true) by
      rw [insert_erase (mem_univ k)], filter_insert]
    split
    · rw [card_insert_of_notMem (by simp)]
    · simp
  rw [key, key]

lemma count_oth (x : Fin N → Bool) (i : Fin N) : oth x i + (if x i then 1 else 0) = count x := by
  unfold oth count
  rw [show univ.filter (fun j => x j = true) = (insert i (univ.erase i)).filter (fun j => x j = true) by
    rw [insert_erase (mem_univ i)], filter_insert]
  split
  · rw [card_insert_of_notMem (by simp)]
  · simp

/-- the others of i split into those in -1 and those in +1 -/
lemma sum_others (x : Fin N → Bool) (i : Fin N) (g : Fin N → ℝ) (A B : ℝ)
    (hA : ∀ j, j ≠ i → x j = true → g j = A) (hB : ∀ j, j ≠ i → x j = false → g j = B) :
    ∑ j ∈ univ.erase i, g j = (oth x i : ℝ) * A + (((N-1 : ℕ):ℝ) - oth x i) * B := by
  have h1 := sum_filter_add_sum_filter_not (univ.erase i) (fun j => x j = true) g
  have c1 : ∑ j ∈ (univ.erase i).filter (fun j => x j = true), g j = (oth x i : ℝ) * A := by
    rw [sum_congr rfl (g := fun _ => A) (fun j hj => ?_), sum_const, nsmul_eq_mul]
    · rfl
    rw [mem_filter] at hj
    exact hA j (ne_of_mem_erase hj.1) hj.2
  have c2 : ∑ j ∈ (univ.erase i).filter (fun j => ¬ x j = true), g j
      = (((N-1 : ℕ):ℝ) - oth x i) * B := by
    rw [sum_congr rfl (g := fun _ => B) (fun j hj => ?_), sum_const, nsmul_eq_mul]
    · have h2 := card_filter_add_card_filter_not (s := univ.erase i) (fun j => x j = true)
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h2
      have h3 : ((univ.erase i).filter (fun j => ¬ x j = true)).card = (N-1) - oth x i := by
        unfold oth; omega
      rw [h3, Nat.cast_sub (oth_le x i)]
    rw [mem_filter] at hj
    exact hB j (ne_of_mem_erase hj.1) (by simpa using hj.2)
  rw [← h1, c1, c2]

lemma mbar_eq (hN : 2 ≤ N) (x : Fin N → Bool) (i : Fin N) :
    mbar x i = 1 - 2 * ((oth x i : ℝ) / ((N-1 : ℕ):ℝ)) := by
  unfold mbar
  rw [sum_others x i (fun j => spin (x j)) (-1) 1 (fun j _ h => by simp [spin, h])
    (fun j _ h => by simp [spin, h])]
  have e : ((N-1 : ℕ):ℝ) = (N:ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have : (N:ℝ) - 1 ≠ 0 := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    intro h; linarith
  rw [e]; field_simp; ring

/-- the symmetric solution built from the (V, W) system -/
noncomputable def symv {R : Ramp} {w : ℝ} (p : NSol R w (N-1)) :
    Fin N → (Fin N → Bool) → ℝ → ℝ :=
  fun i x τ => if x i then p.W (oth x i) τ else p.V (oth x i) τ

lemma rate_symv {R : Ramp} {w : ℝ} (p : NSol R w (N-1)) (j : Fin N) (x : Fin N → Bool) (τ : ℝ) :
    rate (symv p) j x τ = if x j then max (p.Z (oth x j) τ) 0 else max (-(p.Z (oth x j) τ)) 0 := by
  unfold rate symv NSol.Z
  rw [oth_flip_self]
  have : flip' x j j = !x j := Function.update_self _ _ _
  rw [this]
  cases x j <;> simp [neg_sub]

/-- the symmetric values solve the Nash system of the N-player game -/
lemma symv_nash {R : Ramp} {w : ℝ} (hN : 2 ≤ N) (p : NSol R w (N-1)) : NashSys (reward R w) N (symv p) := by
  constructor
  · intro i x τ hτ
    set k := oth x i with hk
    have hkM : k ≤ N-1 := oth_le x i
    set Zm : ℕ → ℝ := fun n => max (-(p.Z n τ)) 0 with hZm
    set Zp : ℕ → ℝ := fun n => max (p.Z n τ) 0 with hZp
    cases hx : x i
    · have e1 : symv p i x = p.V k := by
        funext t; simp only [symv, hx, Bool.false_eq_true, if_false, ← hk]
      rw [e1]
      refine (p.hV k hkM τ hτ).congr_deriv ?_
      have sum := sum_others x i
        (fun j => rate (symv p) j x τ * (symv p i (flip' x j) τ - symv p i x τ))
        (Zp (k-1) * (p.V (k-1) τ - p.V k τ)) (Zm k * (p.V (k+1) τ - p.V k τ))
        (fun j hj hxj => by
          have o := oth_split x i j hj
          rw [hx, hxj, ← hk] at o
          simp only [if_true, Bool.false_eq_true, if_false, add_zero] at o
          have oj : oth x j = k - 1 := by omega
          have f1 : flip' x j i = false := by rw [flip', Function.update_of_ne hj.symm, hx]
          rw [rate_symv, hxj, oj]
          simp only [if_true, symv, f1, hx, Bool.false_eq_true, if_false, oth_flip hj, hxj, ← hk, hZp])
        (fun j hj hxj => by
          have o := oth_split x i j hj
          rw [hx, hxj, ← hk] at o
          simp only [Bool.false_eq_true, if_false, add_zero] at o
          have f1 : flip' x j i = false := by rw [flip', Function.update_of_ne hj.symm, hx]
          rw [rate_symv, hxj, o]
          simp only [symv, f1, hx, Bool.false_eq_true, if_false, oth_flip hj, hxj, ← hk, hZm])
      have own : rate (symv p) i x τ = max (p.V k τ - p.W k τ) 0 := by
        rw [rate_symv, hx, ← hk]; simp [NSol.Z, neg_sub]
      have ex : symv p i x τ = p.V k τ := congrFun e1 τ
      rw [ex] at sum
      rw [sum, own]
      simp only [hZm, hZp, NSol.Z, neg_sub]; ring
    · have e1 : symv p i x = p.W k := by
        funext t; simp only [symv, hx, if_true, ← hk]
      rw [e1]
      refine (p.hW k hkM τ hτ).congr_deriv ?_
      have sum := sum_others x i
        (fun j => rate (symv p) j x τ * (symv p i (flip' x j) τ - symv p i x τ))
        (Zp k * (p.W (k-1) τ - p.W k τ)) (Zm (k+1) * (p.W (k+1) τ - p.W k τ))
        (fun j hj hxj => by
          have o := oth_split x i j hj
          rw [hx, hxj, ← hk] at o
          simp only [if_true] at o
          have oj : oth x j = k := by omega
          have f1 : flip' x j i = true := by rw [flip', Function.update_of_ne hj.symm, hx]
          rw [rate_symv, hxj, oj]
          simp only [if_true, symv, f1, hx, oth_flip hj, hxj, ← hk, hZp])
        (fun j hj hxj => by
          have o := oth_split x i j hj
          rw [hx, hxj, ← hk] at o
          simp only [Bool.false_eq_true, if_false, if_true, add_zero] at o
          have f1 : flip' x j i = true := by rw [flip', Function.update_of_ne hj.symm, hx]
          rw [rate_symv, hxj, o]
          simp only [symv, f1, hx, Bool.false_eq_true, if_false, if_true, oth_flip hj, hxj, ← hk, hZm])
      have own : rate (symv p) i x τ = max (p.W k τ - p.V k τ) 0 := by
        rw [rate_symv, hx, ← hk]; simp [NSol.Z]
      have ex : symv p i x τ = p.W k τ := congrFun e1 τ
      rw [ex] at sum
      rw [sum, own]
      simp only [hZm, hZp, NSol.Z, neg_sub]; ring
  · intro i x
    have hk : oth x i ≤ N-1 := oth_le x i
    unfold symv term reward
    rw [mbar_eq hN]
    have e : (1 - (1 - 2 * ((oth x i : ℝ) / ((N-1 : ℕ):ℝ))))/2 = (oth x i : ℝ) / ((N-1 : ℕ):ℝ) := by ring
    rw [e]
    cases x i
    · simp only [Bool.false_eq_true, if_false, p.V0 _ hk, spin]; ring
    · simp only [if_true, p.W0 _ hk, spin]; ring

/-- uniqueness of the solution of the Nash system -/
lemma nash_unique {f : ℝ → ℝ} {v v' : Fin N → (Fin N → Bool) → ℝ → ℝ}
    (h : NashSys f N v) (h' : NashSys f N v') : ∀ i x, ∀ τ ∈ Set.Icc 0 T, v i x τ = v' i x τ := by
  have bnd : ∀ v : Fin N → (Fin N → Bool) → ℝ → ℝ, NashSys f N v →
      ∃ B, 0 ≤ B ∧ ∀ i x, ∀ τ ∈ Set.Icc 0 T, |v i x τ| ≤ B := by
    intro v h
    have c : ∀ q : Fin N × (Fin N → Bool), ∃ C, ∀ τ ∈ Set.Icc 0 T, ‖v q.1 q.2 τ‖ ≤ C := fun q =>
      isCompact_Icc.exists_bound_of_continuousOn
        (fun τ hτ => (h.eq q.1 q.2 τ hτ).continuousWithinAt)
    choose C hC using c
    refine ⟨∑ q, |C q|, sum_nonneg fun _ _ => abs_nonneg _, fun i x τ hτ => ?_⟩
    rw [← Real.norm_eq_abs]
    refine (hC (i,x) τ hτ).trans ((le_abs_self _).trans ?_)
    exact single_le_sum (f := fun q => |C q|) (fun _ _ => abs_nonneg _) (mem_univ (i,x))
  obtain ⟨B, hB0, hB⟩ := bnd v h
  obtain ⟨B', hB0', hB'⟩ := bnd v' h'
  set b := B + B' with hb
  have hb0 : 0 ≤ b := by rw [hb]; linarith
  set F : (Fin N × (Fin N → Bool) → ℝ) → (Fin N × (Fin N → Bool) → ℝ) := fun y q =>
    -(max (clip b (y (q.1, q.2)) - clip b (y (q.1, flip' q.2 q.1))) 0)^2/2
      + ∑ j ∈ univ.erase q.1, max (clip b (y (j, q.2)) - clip b (y (j, flip' q.2 j))) 0
        * (clip b (y (q.1, flip' q.2 j)) - clip b (y (q.1, q.2))) with hF
  have hBL : ∀ q, BL (fun y => F y q) := by
    intro q
    have c : ∀ j : Fin N × (Fin N → Bool), BL (fun y : Fin N × (Fin N → Bool) → ℝ => clip b (y j)) :=
      fun j => BL.coord j hb0
    exact (((c _).sub (c _)).max0.sq.neg.div 2).add
      (BL.sum _ fun j _ => ((c _).sub (c _)).max0.mul ((c _).sub (c _)))
  obtain ⟨K, C, hK, _⟩ := BL.pi hBL
  have sol : ∀ v : Fin N → (Fin N → Bool) → ℝ → ℝ, NashSys f N v →
      (∀ i x, ∀ τ ∈ Set.Icc 0 T, |v i x τ| ≤ b) → ∀ q : Fin N × (Fin N → Bool), ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun t => v q.1 q.2 t) (F (fun q => v q.1 q.2 t) q) (Set.Icc 0 T) t := by
    intro v h hv q t ht
    refine (h.eq q.1 q.2 t ht).congr_deriv ?_
    have c : ∀ i x, clip b (v i x t) = v i x t := fun i x => clip_of (hv i x t ht)
    simp only [hF, rate, c]
  have main := unique_sys (fun _ => F) K (fun _ => hK) (fun t q => v q.1 q.2 t) (fun t q => v' q.1 q.2 t)
    (sol v h (fun i x τ hτ => (hB i x τ hτ).trans (by rw [hb]; linarith)))
    (sol v' h' (fun i x τ hτ => (hB' i x τ hτ).trans (by rw [hb]; linarith)))
    (by funext q; rw [h.init, h'.init])
  intro i x τ hτ
  exact congrFun (main τ hτ) (i, x)

/-- Verification: no player gains by a unilateral change of feedback strategy. -/
lemma nash_verify {f : ℝ → ℝ} {v : Fin N → (Fin N → Bool) → ℝ → ℝ} (h : NashSys f N v) (i : Fin N)
    (β : (Fin N → Bool) → ℝ → ℝ) (hβ0 : ∀ x, ∀ τ ∈ Set.Icc 0 T, 0 ≤ β x τ)
    (hβc : ∀ x, ContinuousOn (β x) (Set.Icc 0 T)) (u : (Fin N → Bool) → ℝ → ℝ)
    (hu : CostSys f N (Function.update (rate v) i β) i u) :
    ∀ x, ∀ τ ∈ Set.Icc 0 T, v i x τ ≤ u x τ := by
  have rc : ∀ j x, ContinuousOn (rate v j x) (Set.Icc 0 T) := fun j x => by
    have a : ∀ j x, ContinuousOn (v j x) (Set.Icc 0 T) := fun j x τ hτ => (h.eq j x τ hτ).continuousWithinAt
    exact (continuous_id.max continuous_const).comp_continuousOn ((a j x).sub (a j _))
  have c : ∀ q : Fin N × (Fin N → Bool), ∃ C, ∀ τ ∈ Set.Icc 0 T,
      ‖(Function.update (rate v) i β) q.1 q.2 τ‖ ≤ C := by
    intro q
    refine isCompact_Icc.exists_bound_of_continuousOn ?_
    by_cases hq : q.1 = i
    · rw [hq, Function.update_self]; exact hβc _
    · rw [Function.update_of_ne hq]; exact rc _ _
  choose C hC using c
  set A := ∑ q, |C q| with hA
  have hA0 : 0 ≤ A := sum_nonneg fun _ _ => abs_nonneg _
  have aA : ∀ j x, ∀ τ ∈ Set.Icc 0 T, (Function.update (rate v) i β) j x τ ≤ A := by
    intro j x τ hτ
    refine (le_abs_self _).trans ((hC (j,x) τ hτ).trans ((le_abs_self _).trans ?_))
    exact single_le_sum (f := fun q => |C q|) (fun _ _ => abs_nonneg _) (mem_univ (j,x))
  have a0 : ∀ j x, ∀ τ ∈ Set.Icc 0 T, 0 ≤ (Function.update (rate v) i β) j x τ := by
    intro j x τ hτ
    by_cases hj : j = i
    · rw [hj, Function.update_self]; exact hβ0 x τ hτ
    · rw [Function.update_of_ne hj]; exact le_max_right _ _
  set a := Function.update (rate v) i β with ha
  have main : ∀ x, ∀ τ ∈ Set.Icc 0 T, v i x τ - u x τ ≤ 0 := by
    refine vector_le_zero' (C := N * A) (mul_nonneg (Nat.cast_nonneg _) hA0)
      (v := fun x τ => v i x τ - u x τ)
      (v' := fun x τ => (-(rate v i x τ)^2/2 + ∑ j ∈ univ.erase i, rate v j x τ * (v i (flip' x j) τ - v i x τ))
        - ((a i x τ)^2/2 + ∑ j, a j x τ * (u (flip' x j) τ - u x τ)))
      (fun x τ hτ => (h.eq i x τ hτ).sub (hu.eq x τ hτ))
      (fun x => by rw [h.init, hu.init, sub_self]) (fun τ hτ x hpos => ?_)
    have split := add_sum_erase univ (fun j => a j x τ * (u (flip' x j) τ - u x τ)) (mem_univ i)
    have ai : a i x τ = β x τ := by rw [ha, Function.update_self]
    have others : ∑ j ∈ univ.erase i, a j x τ * (u (flip' x j) τ - u x τ)
        = ∑ j ∈ univ.erase i, rate v j x τ * (u (flip' x j) τ - u x τ) :=
      sum_congr rfl fun j hj => by rw [ha, Function.update_of_ne (ne_of_mem_erase hj)]
    have young : -(rate v i x τ)^2/2 ≤ (β x τ)^2/2 - β x τ * (v i x τ - v i (flip' x i) τ) := by
      unfold rate
      set D := v i x τ - v i (flip' x i) τ
      have b0 := hβ0 x τ hτ
      rcases le_total D 0 with hD | hD
      · rw [max_eq_right hD]
        have := mul_nonpos_of_nonneg_of_nonpos b0 hD
        have := sq_nonneg (β x τ)
        linarith
      · rw [max_eq_left hD]
        have := sq_nonneg (β x τ - D)
        linarith
    set S := ∑ y, max (v i y τ - u y τ) 0 with hS
    have S0 : 0 ≤ S := sum_nonneg fun _ _ => le_max_right _ _
    have one : ∀ y, v i y τ - u y τ ≤ S := fun y =>
      (le_max_left _ _).trans (single_le_sum (f := fun y => max (v i y τ - u y τ) 0)
        (fun _ _ => le_max_right _ _) (mem_univ y))
    have bound : ∀ j, a j x τ * ((v i (flip' x j) τ - u (flip' x j) τ) - (v i x τ - u x τ)) ≤ A * S := by
      intro j
      have m := mul_le_mul_of_nonneg_left (show (v i (flip' x j) τ - u (flip' x j) τ) - (v i x τ - u x τ) ≤ S by
        linarith [one (flip' x j)]) (a0 j x τ hτ)
      exact m.trans (mul_le_mul_of_nonneg_right (aA j x τ hτ) S0)
    have total := sum_le_sum (s := univ) (fun j _ => bound j)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at total
    have split2 := add_sum_erase univ (fun j => a j x τ *
      ((v i (flip' x j) τ - u (flip' x j) τ) - (v i x τ - u x τ))) (mem_univ i)
    have others2 : ∑ j ∈ univ.erase i, a j x τ * ((v i (flip' x j) τ - u (flip' x j) τ) - (v i x τ - u x τ))
        = ∑ j ∈ univ.erase i, rate v j x τ * (v i (flip' x j) τ - v i x τ)
          - ∑ j ∈ univ.erase i, rate v j x τ * (u (flip' x j) τ - u x τ) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun j hj => by
        rw [ha, Function.update_of_ne (ne_of_mem_erase hj)]; ring
    rw [← split2, others2, ai] at total
    rw [← split, others, ai]
    linear_combination young + total
  intro x τ hτ
  have := main x τ hτ
  linarith

/-- the equilibrium rates are an admissible strategy with cost v: equality in the verification -/
lemma nash_cost {f : ℝ → ℝ} {v : Fin N → (Fin N → Bool) → ℝ → ℝ} (h : NashSys f N v) (i : Fin N) :
    CostSys f N (rate v) i (v i) := by
  refine ⟨fun x τ hτ => (h.eq i x τ hτ).congr_deriv ?_, h.init i⟩
  have split := add_sum_erase univ (fun j => rate v j x τ * (v i (flip' x j) τ - v i x τ)) (mem_univ i)
  have key : rate v i x τ * (v i (flip' x i) τ - v i x τ) = -(rate v i x τ)^2 := by
    unfold rate
    set D := v i x τ - v i (flip' x i) τ with hD
    have e : v i (flip' x i) τ - v i x τ = -D := by rw [hD]; ring
    rw [e]
    rcases le_total D 0 with h0 | h0
    · rw [max_eq_right h0]; ring
    · rw [max_eq_left h0]; ring
  rw [← split, key]; ring

/-- the expected-share function exists -/
lemma exists_share {f : ℝ → ℝ} {v : Fin N → (Fin N → Bool) → ℝ → ℝ} (h : NashSys f N v) (hN : 0 < N) :
    ∃ u, ShareSys N (rate v) u := by
  have rc : ∀ q : Fin N × (Fin N → Bool), ContinuousOn (rate v q.1 q.2) (Set.Icc 0 T) := fun q => by
    have a : ∀ j x, ContinuousOn (v j x) (Set.Icc 0 T) := fun j x τ hτ => (h.eq j x τ hτ).continuousWithinAt
    exact (continuous_id.max continuous_const).comp_continuousOn ((a _ _).sub (a _ _))
  set r : Fin N → (Fin N → Bool) → ℝ → ℝ := fun j x t => rate v j x (projIcc 0 T T_pos.le t) with hr
  have rcont : ∀ j x, Continuous (r j x) := fun j x =>
    (continuousOn_iff_continuous_restrict.1 (rc (j,x))).comp continuous_projIcc
  have c : ∀ q : Fin N × (Fin N → Bool), ∃ C, ∀ τ ∈ Set.Icc 0 T, ‖rate v q.1 q.2 τ‖ ≤ C := fun q =>
    isCompact_Icc.exists_bound_of_continuousOn (rc q)
  choose C hC using c
  set A := ∑ q, |C q| with hA
  have hA0 : 0 ≤ A := sum_nonneg fun _ _ => abs_nonneg _
  have rA : ∀ j x t, 0 ≤ r j x t ∧ r j x t ≤ A := by
    intro j x t
    refine ⟨le_max_right _ _, ?_⟩
    refine (le_abs_self _).trans ((hC (j,x) _ (projIcc 0 T T_pos.le t).2).trans ((le_abs_self _).trans ?_))
    exact single_le_sum (f := fun q => |C q|) (fun _ _ => abs_nonneg _) (mem_univ (j,x))
  -- clamp the unknown to [-1,1]; time enters through the rates
  set F : ℝ → ((Fin N → Bool) → ℝ) → ((Fin N → Bool) → ℝ) := fun t y x =>
    ∑ j, r j x t * (clip 1 (y (flip' x j)) - clip 1 (y x)) with hF
  have c1 : ∀ x : Fin N → Bool, LipschitzWith 1 (fun y : (Fin N → Bool) → ℝ => clip 1 (y x)) := fun x =>
    ((LipschitzWith.eval x).const_min 1).const_max (-1)
  set K : ℝ≥0 := (N * (A * 2)).toNNReal with hK
  have hKr : (K:ℝ) = N * (A*2) := Real.coe_toNNReal _ (by positivity)
  have hlip : ∀ t, LipschitzWith K (F t) := by
    intro t
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    refine (dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).2 fun x => ?_
    rw [Real.dist_eq]
    simp only [hF, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have each : ∀ j : Fin N, |r j x t * (clip 1 (y (flip' x j)) - clip 1 (y x))
        - r j x t * (clip 1 (z (flip' x j)) - clip 1 (z x))| ≤ A * 2 * dist y z := by
      intro j
      rw [← mul_sub, abs_mul, abs_of_nonneg (rA j x t).1]
      have d : ∀ x, |clip 1 (y x) - clip 1 (z x)| ≤ dist y z := fun x => by
        have := (c1 x).dist_le_mul y z
        rwa [NNReal.coe_one, one_mul, Real.dist_eq] at this
      have h2 : |(clip 1 (y (flip' x j)) - clip 1 (y x)) - (clip 1 (z (flip' x j)) - clip 1 (z x))|
          ≤ 2 * dist y z := by
        have e : (clip 1 (y (flip' x j)) - clip 1 (y x)) - (clip 1 (z (flip' x j)) - clip 1 (z x))
            = (clip 1 (y (flip' x j)) - clip 1 (z (flip' x j))) - (clip 1 (y x) - clip 1 (z x)) := by ring
        rw [e]
        refine (abs_sub _ _).trans ?_
        linarith [d (flip' x j), d x]
      have := mul_le_mul (rA j x t).2 h2 (abs_nonneg _) hA0
      linarith
    refine (sum_le_sum fun j _ => each j).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hKr]; ring
  have hbd : ∀ t y, ‖F t y‖ ≤ K := by
    intro t y
    refine (pi_norm_le_iff_of_nonneg (NNReal.coe_nonneg _)).2 fun x => ?_
    rw [Real.norm_eq_abs]
    simp only [hF]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have each : ∀ j : Fin N, |r j x t * (clip 1 (y (flip' x j)) - clip 1 (y x))| ≤ A * 2 := by
      intro j
      rw [abs_mul, abs_of_nonneg (rA j x t).1]
      have h2 : |clip 1 (y (flip' x j)) - clip 1 (y x)| ≤ 2 := by
        refine (abs_sub _ _).trans ?_
        linarith [abs_clip zero_le_one (y (flip' x j)), abs_clip zero_le_one (y x)]
      exact mul_le_mul (rA j x t).2 h2 (abs_nonneg _) hA0
    refine (sum_le_sum fun j _ => each j).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hKr]
  have hcont : ∀ y, Continuous (fun t => F t y) := by
    intro y
    refine continuous_pi fun x => ?_
    exact continuous_finsetSum _ fun j _ => (rcont j x).mul continuous_const
  set init : (Fin N → Bool) → ℝ := fun x => (count x : ℝ)/N with hinit
  have ib : ∀ x : Fin N → Bool, 0 ≤ init x ∧ init x ≤ 1 := by
    intro x
    refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
    rw [hinit]
    simp only
    rw [div_le_one (by exact_mod_cast hN)]
    have : count x ≤ N := (card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  obtain ⟨u, h0, hu⟩ := exists_ode F K K hlip hcont hbd init T_pos.le
  have hux : ∀ x, ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun t => u t x) (F t (u t) x) (Set.Icc 0 T) t :=
    fun x t ht => hasDerivWithinAt_pi.1 (hu t ht) x
  have up : ∀ x, ∀ t ∈ Set.Icc 0 T, u t x - 1 ≤ 0 := by
    refine vector_le_zero' (C := 0) le_rfl (v := fun x t => u t x - 1) (v' := fun x t => F t (u t) x)
      (fun x t ht => (hux x t ht).sub_const 1) (fun x => by rw [h0]; linarith [(ib x).2])
      (fun t ht x hpos => ?_)
    rw [zero_mul]
    refine sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (rA j x t).1 ?_
    have e : clip 1 (u t x) = 1 := by
      unfold clip; rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
    have := (abs_le.1 (abs_clip zero_le_one (u t (flip' x j)))).2
    linarith
  have dn : ∀ x, ∀ t ∈ Set.Icc 0 T, -1 - u t x ≤ 0 := by
    refine vector_le_zero' (C := 0) le_rfl (v := fun x t => -1 - u t x) (v' := fun x t => -(F t (u t) x))
      (fun x t ht => (hux x t ht).const_sub (-1)) (fun x => by rw [h0]; linarith [(ib x).1])
      (fun t ht x hpos => ?_)
    rw [zero_mul, neg_nonpos]
    refine sum_nonneg fun j _ => mul_nonneg (rA j x t).1 ?_
    have e : clip 1 (u t x) = -1 := by
      unfold clip; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    have := (abs_le.1 (abs_clip zero_le_one (u t (flip' x j)))).1
    linarith
  refine ⟨fun x t => u t x, fun x t ht => (hux x t ht).congr_deriv ?_, fun x => by simp [h0, hinit]⟩
  have cu : ∀ x, clip 1 (u t x) = u t x := fun x => by
    refine clip_of (abs_le.2 ⟨?_, ?_⟩)
    · have := dn x t ht; linarith
    · have := up x t ht; linarith
  simp only [hF, hr, cu, projIcc_of_mem _ ht]

/-- The end share: for one fixed game and all large N, at most 0.091 < 0.10. -/
theorem end_share (R : Ramp) :
    ∃ wstar > 0, ∀ w : ℝ, 0 < w → w ≤ wstar → ∃ Nstar : ℕ, ∀ N ≥ Nstar,
      ∀ v : Fin N → (Fin N → Bool) → ℝ → ℝ, NashSys (reward R w) N v →
      ∀ u : (Fin N → Bool) → ℝ → ℝ, ShareSys N (rate v) u →
      ∀ x : Fin N → Bool, (count x : ℝ)/N ≤ xp T * (1 + 11/10000000) → u x T < 1/10 := by
  set η : ℝ := 1/100000000 with hηdef
  have hη : 0 < η := by rw [hηdef]; norm_num
  have hθ' : 0 < θ' := by unfold θ'; norm_num
  have hβ0 : 0 < β := by unfold β; norm_num
  refine ⟨min (1/1000000000000000) (η * θ' * β / 840), lt_min (by norm_num) (by positivity),
    fun w hw hws => ?_⟩
  have hW : WOK η w := by
    refine ⟨hw, hws.trans (min_le_left _ _), ?_⟩
    have h := hws.trans (min_le_right _ _)
    unfold τ1
    have e : 7 * (24*w/(θ'*β)) = 168 * w / (θ'*β) := by ring
    rw [e, div_le_iff₀ (mul_pos hθ' hβ0)]
    linarith
  obtain ⟨L, hL'⟩ := exists_L hη
  have hw1 : w ≤ 1/100 := hW.w1.trans (by norm_num)
  have hwθ : w ≤ θ := hw1.trans (by unfold θ; norm_num)
  have mmt : Tendsto (fun M : ℕ => (mm M : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp ?_
    refine tendsto_atTop_atTop.2 fun b => ⟨1000*b, fun a ha => ?_⟩
    unfold mm; omega
  have small : ∀ᶠ M : ℕ in atTop, exp (-(1/10000000 * (mm M : ℝ))) ≤ 1/1000 :=
    (tendsto_exp_neg_atTop_nhds_zero.comp (mmt.const_mul_atTop (by norm_num))).eventually_le_const
      (by norm_num)
  have occ : ∀ᶠ M : ℕ in atTop, 4 * (3 * exp (-(3/10000) * M)) ≤ 1/10 := by
    have h : Tendsto (fun M : ℕ => (3/10000 : ℝ) * M) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
    have t := ((tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul 3).const_mul 4
    rw [mul_zero, mul_zero] at t
    refine (t.eventually_le_const (show (0:ℝ) < 1/10 by norm_num)).mono fun M hM => ?_
    simpa only [Function.comp, neg_mul] using hM
  have ev := (((eventually_MBig R (L := L) hw hwθ hη).and (eventually_MBig7 (L := L) hw)).and
    (small.and occ)).and (eventually_ge_atTop 20000000)
  obtain ⟨M1, hM1⟩ := eventually_atTop.1 ev
  refine ⟨M1 + 1, fun N hN v hv u hu x hx => ?_⟩
  obtain ⟨⟨⟨hMB, hMB7⟩, hsm, hocc⟩, hM20⟩ := hM1 (N-1) (by omega)
  set M := N-1 with hMdef
  have hN1 : N = M+1 := by omega
  have hN2 : 2 ≤ N := by omega
  have hM' : (20000000:ℝ) ≤ M := by exact_mod_cast hM20
  obtain ⟨p⟩ := exists_NSol R w M
  obtain ⟨s⟩ := exists_GSol R w M
  have hM100 := hMB.big.M100
  set b := bb M with hbdef
  have hbM : b ≤ M := by rw [hbdef]; unfold bb; omega
  have hbb := bb_bounds M
  rw [← hbdef] at hbb
  have hZb : ∀ τ ∈ Set.Icc 0 T, 0 ≤ p.Z b τ := by
    intro τ hτ
    have h1 := p.lemma1 hw hw1 (by omega) b hbM τ hτ
    have h2 := Φ_small M hM100 hτ
    rw [← hbdef] at h2
    have h3 : 1/10 ≤ y0 τ := by
      have h4 : y0 T ≤ y0 τ := by
        unfold y0 eps
        have := hτ.1
        have := hτ.2
        gcongr
      have e0 : y0 T = 5/27 := by unfold y0 eps T; norm_num
      linarith
    linarith
  have same := p.lemma2 hw hwθ s hM100 hZb
  rw [← hbdef] at same
  have front := s.front hη le_rfl hW hL' hMB hMB7
  set Z : ℕ → ℝ → ℝ := fun k τ => p.Z k τ with hZ
  have Zs : ∀ k < b, ∀ τ ∈ Set.Icc 0 T, Z k τ = s.Z k τ := by
    intro k hk τ hτ
    have h := same k hk τ hτ
    simp only [hZ, NSol.Z, GSol.Z, h.1, h.2]
  have Zpos : ∀ k < b, ∀ τ ∈ Set.Icc 0 T, 0 ≤ Z k τ := by
    intro k hk τ hτ
    rw [Zs k hk τ hτ]; exact (s.Z_pos hw (by omega) hτ).le
  have Zfront : ∀ τ ∈ Set.Icc 0 T, ∀ k < b, (k:ℝ) ≤ Fr M τ → y1 τ - 3*η ≤ Z k τ := by
    intro τ hτ k hk hkF
    rw [Zs k hk τ hτ]
    refine front τ hτ (cf τ) ?_ k (by omega) hkF
    have h1 := hτ.1
    have h2 : τ ≤ 4/5 := hτ.2
    rcases le_total τ (1/2) with h | h
    · left; unfold cf; linarith
    · right; exact ⟨h, by unfold cf; linarith⟩
  have veq := nash_unique hv (symv_nash hN2 p)
  -- the share is symmetric: it solves the chain on K = number in -1
  have countx : (count x : ℝ) ≤ xp T * (1 + 11/10000000) * N := by
    have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [div_le_iff₀ hN0] at hx; exact hx
  have xpT : xp T = 2916/10000 := by unfold xp α eps θ T; norm_num
  have NR : (N:ℝ) = M + 1 := by rw [hN1]; push_cast; ring
  have hKb : count x < b := by
    have h : (count x : ℝ) < b := by
      refine lt_of_le_of_lt countx ?_
      rw [xpT, NR]; linarith [hbb.1]
    exact_mod_cast h
  have ux : ∃ U : ℕ → ℝ → ℝ, (∀ K ≤ b, ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt (U K)
      ((K:ℝ) * Z (K-1) τ * (U (K-1) τ - U K τ)) (Set.Icc 0 T) τ) ∧ (∀ K ≤ b, U K 0 = (K:ℝ)/N)
      ∧ (∀ y : Fin N → Bool, count y < b → ∀ τ ∈ Set.Icc 0 T, u y τ = U (count y) τ) := by
    -- build U and compare by uniqueness on the states with at most b players in -1
    set Zc : ℕ → ℝ → ℝ := fun k t => Z k (projIcc 0 T T_pos.le t) with hZc
    have Zcc : ∀ k ≤ M, Continuous (Zc k) := by
      intro k hk
      have h : ContinuousOn (fun t => p.Z k t) (Set.Icc 0 T) := fun t ht =>
        ((p.hW k hk t ht).sub (p.hV k hk t ht)).continuousWithinAt
      exact (continuousOn_iff_continuous_restrict.1 h).comp continuous_projIcc
    set Zd : ℕ → ℝ → ℝ := fun k t => Zc (min k M) t with hZd
    have Zdc : ∀ k, Continuous (Zd k) := fun k => Zcc _ (min_le_right _ _)
    let U : ℕ → {f : ℝ → ℝ // Continuous f} := fun K => Nat.rec
      (motive := fun _ => {f : ℝ → ℝ // Continuous f}) ⟨fun _ => 0, continuous_const⟩
      (fun n Un => ⟨linSol (fun t => ((n+1:ℕ):ℝ) * Zd n t) (fun t => ((n+1:ℕ):ℝ) * Zd n t * Un.1 t) 0 (((n+1:ℕ):ℝ)/N),
        continuous_iff_continuousAt.2 fun t => (linSol_deriv (continuous_const.mul (Zdc n))
          ((continuous_const.mul (Zdc n)).mul Un.2) 0 _ t).continuousAt⟩) K
    have Ud : ∀ K t, HasDerivAt (U K).1 ((K:ℝ) * Zd (K-1) t * ((U (K-1)).1 t - (U K).1 t)) t := by
      intro K t
      cases K with
      | zero => simpa [U] using hasDerivAt_const t (0:ℝ)
      | succ n =>
        have h := linSol_deriv (a := fun t => ((n+1:ℕ):ℝ) * Zd n t) (b := fun t => ((n+1:ℕ):ℝ) * Zd n t * (U n).1 t)
          (continuous_const.mul (Zdc n)) ((continuous_const.mul (Zdc n)).mul (U n).2) 0 (((n+1:ℕ):ℝ)/N) t
        refine h.congr_deriv ?_
        have e : linSol (fun t => ((n+1:ℕ):ℝ) * Zd n t) (fun t => ((n+1:ℕ):ℝ) * Zd n t * (U n).1 t) 0
            (((n+1:ℕ):ℝ)/N) t = (U (n+1)).1 t := rfl
        rw [e, Nat.add_sub_cancel]; ring
    have U0 : ∀ K : ℕ, (U K).1 0 = (K:ℝ)/N := by
      intro K
      cases K with
      | zero => simp [U]
      | succ n => exact linSol_init _ _ _ _
    have Zde : ∀ k ≤ M, ∀ t ∈ Set.Icc 0 T, Zd k t = Z k t := by
      intro k hk t ht
      simp only [hZd, hZc, min_eq_left hk, projIcc_of_mem _ ht]
    have Ueq : ∀ K ≤ b, ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt (U K).1
        ((K:ℝ) * Z (K-1) τ * ((U (K-1)).1 τ - (U K).1 τ)) (Set.Icc 0 T) τ := by
      intro K hK τ hτ
      rw [← Zde (K-1) (by omega) τ hτ]
      exact (Ud K τ).hasDerivWithinAt
    refine ⟨fun K => (U K).1, Ueq, fun K _ => U0 K, ?_⟩
    -- uniqueness: states with fewer than b players in -1 only lose such players
    have rates : ∀ (y : Fin N → Bool), count y < b → ∀ τ ∈ Set.Icc 0 T, ∀ j,
        rate v j y τ = if y j then Z (count y - 1) τ else 0 := by
      intro y hy τ hτ j
      have e : rate v j y τ = rate (symv p) j y τ := by
        unfold rate; rw [veq j y τ hτ, veq j (flip' y j) τ hτ]
      rw [e, rate_symv]
      have o := count_oth y j
      cases hj : y j
      · rw [hj] at o
        simp only [Bool.false_eq_true, if_false, add_zero] at o ⊢
        have := Zpos (oth y j) (by omega) τ hτ
        exact max_eq_right (neg_nonpos.2 this)
      · rw [hj] at o
        simp only [if_true] at o ⊢
        have e2 : oth y j = count y - 1 := by omega
        rw [e2]
        exact max_eq_left (Zpos _ (by omega) τ hτ)
    have cflip : ∀ (y : Fin N → Bool) (j), y j = true → count (flip' y j) = count y - 1 := by
      intro y j hj
      have a := count_oth y j
      have c := count_oth (flip' y j) j
      have f : flip' y j j = false := by
        rw [flip', Function.update_self, hj]; rfl
      rw [hj] at a
      rw [f, oth_flip_self] at c
      simp only [if_true, Bool.false_eq_true, if_false, add_zero] at a c
      omega
    have diff : ∀ n < b, ∀ y : Fin N → Bool, count y = n → ∀ τ ∈ Set.Icc 0 T, u y τ = (U n).1 τ := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn y hy τ hτ
        have der : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun t => u y t - (U n).1 t)
            (-((n:ℝ) * Z (n-1) t) * (u y t - (U n).1 t)) (Set.Icc 0 T) t := by
          intro t ht
          refine ((hu.eq y t ht).sub (Ueq n hn.le t ht)).congr_deriv ?_
          have each : ∀ j, rate v j y t * (u (flip' y j) t - u y t)
              = if y j = true then Z (n-1) t * ((U (n-1)).1 t - u y t) else 0 := by
            intro j
            rw [rates y (by omega) t ht j, hy]
            cases hj : y j
            · simp
            · simp only [if_true]
              have cf' : count (flip' y j) = n-1 := by rw [cflip y j hj, hy]
              have hn0 : n ≠ 0 := by
                intro h0
                have := count_oth y j
                rw [hj, hy, h0] at this
                simp at this
              rw [ih (n-1) (by omega) (by omega) _ cf' t ht]
          rw [sum_congr rfl (fun j _ => each j), ← sum_filter, sum_const, nsmul_eq_mul]
          have : (univ.filter fun j => y j = true).card = n := hy
          rw [this]; ring
        have key : ∀ σ : ℝ, σ * (u y τ - (U n).1 τ) ≤ 0 := by
          intro σ
          refine le_zero_of_deriv (C := 0) (a := 0) (b := T) (v := fun t => σ * (u y t - (U n).1 t))
            (v' := fun t => σ * (-((n:ℝ) * Z (n-1) t) * (u y t - (U n).1 t)))
            (fun t ht => (der t ht).const_mul σ) ?_ (fun t ht hpos => ?_) τ hτ
          · rw [hu.init, U0, hy]; simp
          · rw [zero_mul]
            have rn : 0 ≤ (n:ℝ) * Z (n-1) t := by
              by_cases h0 : n = 0
              · simp [h0]
              exact mul_nonneg (Nat.cast_nonneg _) (Zpos _ (by omega) t ht)
            have := mul_nonneg rn hpos.le
            linarith
        have a1 := key 1
        have a2 := key (-1)
        linarith
    intro y hy τ hτ
    exact diff (count y) hy y rfl τ hτ
  obtain ⟨U, U1, U0, Uu⟩ := ux
  have hTT : T ∈ Set.Icc 0 T := ⟨T_pos.le, le_rfl⟩
  have bar := share_barrier (N := N) (M := M) (by omega) hη.le le_rfl b Z Zpos Zfront U U1 U0
    (by omega) (by omega) (by omega) (count x) hKb.le T hTT
  rw [Uu x hKb T hTT]
  refine lt_of_le_of_lt bar ?_
  set K := count x with hK
  -- first term
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have t1 : (K:ℝ)/N * af η T ≤ 91/1000 := by
    have a : (K:ℝ)/N ≤ 29161/100000 := by
      refine hx.trans ?_
      rw [xpT]; norm_num
    have c : af η T ≤ 31/100 := by
      unfold af
      rw [div_le_iff₀ (by unfold T; norm_num)]
      have h1 : exp (3*η*T) ≤ 1001/1000 := by
        have h2 := Real.exp_bound_div_one_sub_of_interval (x := 3*η*T)
          (by rw [hηdef]; unfold T; norm_num) (by rw [hηdef]; unfold T; norm_num)
        exact h2.trans (by rw [hηdef]; unfold T; norm_num)
      refine h1.trans ?_
      unfold T; norm_num
    have := mul_le_mul a c (div_nonneg (exp_pos _).le (sq_nonneg _)) (by norm_num)
    linarith
  have t2 : (K.descFactorial (mm M) : ℝ) / ff (mm M) (Fr M T) ≤ 1/1000 := by
    have Fl := Fr_low M hTT
    have mF : (mm M : ℝ) ≤ Fr M T := by
      have h : 1000 * mm M ≤ M := by unfold mm; omega
      have : ((1000 * mm M : ℕ):ℝ) ≤ M := by exact_mod_cast h
      push_cast at this; linarith
    have Fp := ff_pos mF
    have cfT : cf T = 14/10000000 := by unfold cf T; norm_num
    have ratio : (K:ℝ) ≤ exp (-(1/10000000)) * Fr M T := by
      have h1 : (K:ℝ) ≤ xp T * M * (1 + 12/10000000) := by
        refine countx.trans ?_
        rw [xpT, NR]; linarith
      refine h1.trans ?_
      unfold Fr
      rw [cfT]
      have h2 : 1 + 12/10000000 ≤ exp (-(1/10000000)) * exp (14/10000000) := by
        rw [← exp_add]
        refine le_trans ?_ (add_one_le_exp _)
        norm_num
      have h3 := mul_le_mul_of_nonneg_left h2
        (show 0 ≤ xp T * M by rw [xpT]; positivity)
      linarith
    have r1 : exp (-(1/10000000 : ℝ)) ≤ 1 := exp_le_one_iff.2 (by norm_num)
    have prod : (K.descFactorial (mm M) : ℝ) ≤ exp (-(1/10000000))^(mm M) * ff (mm M) (Fr M T) := by
      rcases lt_or_ge K (mm M) with h | h
      · rw [Nat.descFactorial_of_lt h]; simp only [Nat.cast_zero]
        exact mul_nonneg (pow_nonneg (exp_pos _).le _) Fp.le
      rw [← ff_nat]
      unfold ff
      have e : exp (-(1/10000000 : ℝ))^(mm M) = ∏ _j ∈ Finset.range (mm M), exp (-(1/10000000 : ℝ)) := by
        rw [prod_const, card_range]
      rw [e, ← prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun j hj => ?_) (fun j hj => ?_)
      · have : j+1 ≤ K := (Finset.mem_range.1 hj).trans_le h
        have : (j:ℝ) + 1 ≤ K := by exact_mod_cast this
        linarith
      · have hj0 := Nat.cast_nonneg (α := ℝ) j
        have := mul_le_mul_of_nonneg_right r1 hj0
        rw [one_mul] at this
        linarith
    rw [div_le_iff₀ Fp]
    refine prod.trans (mul_le_mul_of_nonneg_right ?_ Fp.le)
    rw [← exp_nat_mul]
    refine le_trans (le_of_eq ?_) hsm
    congr 1; ring
  linarith

end ShortProof

end

/-! ### Part 7 -/
section

set_option linter.all false

namespace ShortProof

open Set Real Finset Filter MeasureTheory intervalIntegral
open scoped NNReal Topology ContDiff

/-! ## The potential problem (part (a)) -/

/-- Phi(n) = int_0^n g -/
noncomputable def Phi (R : Ramp) (w n : ℝ) : ℝ := ∫ s in (0:ℝ)..n, gfull R w s

/-- Admissible controlled paths: n absolutely continuous (an integral), a0, a1 >= 0 square
integrable, n a share. -/
structure Adm (n0 : ℝ) (n a0 a1 : ℝ → ℝ) : Prop where
  a0_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ a0 t
  a1_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ a1 t
  int0 : IntervalIntegrable a0 volume 0 T
  int1 : IntervalIntegrable a1 volume 0 T
  sq0 : IntervalIntegrable (fun t => (a0 t)^2) volume 0 T
  sq1 : IntervalIntegrable (fun t => (a1 t)^2) volume 0 T
  cont : ContinuousOn n (Set.Icc 0 T)
  share : ∀ t ∈ Set.Icc 0 T, 0 ≤ n t ∧ n t ≤ 1
  state : ∀ t ∈ Set.Icc 0 T, n t = n0 + ∫ s in (0:ℝ)..t, ((1 - n s) * a0 s - n s * a1 s)

/-- int_0^T [n a1^2 + (1-n) a0^2]/2 dt -/
noncomputable def running (n a0 a1 : ℝ → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..T, (n t * (a1 t)^2 + (1 - n t) * (a0 t)^2)/2

/-- the cost of the potential problem -/
noncomputable def potCost (R : Ramp) (w : ℝ) (n a0 a1 : ℝ → ℝ) : ℝ := running n a0 a1 + Phi R w (n T)

/-- p(t) = a/(1 + a (T-t)/2) -/
noncomputable def pp (a t : ℝ) : ℝ := a / (1 + a*(T-t)/2)

noncomputable def remv (a : ℝ) (n a0 a1 : ℝ → ℝ) (t : ℝ) : ℝ :=
  n t * (a1 t - pp a t)^2/2 + (1 - n t) * ((a0 t)^2/2 + pp a t * a0 t)

lemma pp_den {a t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Set.Icc 0 T) : 0 < 1 + a*(T-t)/2 := by
  have := mul_nonneg ha (sub_nonneg.2 ht.2)
  linarith

lemma pp_nonneg {a t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Set.Icc 0 T) : 0 ≤ pp a t :=
  div_nonneg ha (pp_den ha ht).le

lemma pp_deriv {a t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Set.Icc 0 T) : HasDerivAt (pp a) ((pp a t)^2/2) t := by
  have h := pp_den ha ht
  have d : HasDerivAt (fun t => 1 + a*(T-t)/2) (a * (-1)/2) t :=
    ((((hasDerivAt_id t).const_sub T).const_mul a).div_const 2).const_add 1
  have := (hasDerivAt_const t a).div d h.ne'
  refine this.congr_deriv ?_
  unfold pp; field_simp; ring

/-- The verification identity for the terminal cost a n. -/
lemma identity {n0 : ℝ} {n a0 a1 : ℝ → ℝ} (h : Adm n0 n a0 a1) {a : ℝ} (ha : 0 ≤ a) :
    running n a0 a1 + a * n T = pp a 0 * n0 + ∫ t in (0:ℝ)..T, remv a n a0 a1 t ∧
      IntervalIntegrable (remv a n a0 a1) volume 0 T := by
  have T0 := T_pos.le
  have uI : Set.uIcc (0:ℝ) T = Set.Icc 0 T := Set.uIcc_of_le T0
  set v : ℝ → ℝ := fun s => (1 - n s) * a0 s - n s * a1 s with hv
  have ncont : ContinuousOn n (Set.uIcc 0 T) := by rw [uI]; exact h.cont
  have vint : IntervalIntegrable v volume 0 T :=
    (h.int0.continuousOn_mul (continuousOn_const.sub ncont)).sub (h.int1.continuousOn_mul ncont)
  set N : ℝ → ℝ := fun t => n0 + ∫ s in (0:ℝ)..t, v s with hN
  have Nn : ∀ t ∈ Set.Icc 0 T, N t = n t := fun t ht => (h.state t ht).symm
  have Nac : AbsolutelyContinuousOnInterval N 0 T := by
    have h1 := vint.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (Set.left_mem_uIcc)
    have h2 : AbsolutelyContinuousOnInterval (fun _ : ℝ => n0) 0 T :=
      (LipschitzWith.const n0).lipschitzOnWith.absolutelyContinuousOnInterval
    exact h2.fun_add h1
  have pC : ContDiffOn ℝ 1 (pp a) (Set.uIcc 0 T) := by
    rw [uI]
    refine contDiffOn_const.div ?_ (fun t ht => (pp_den ha ht).ne')
    exact contDiffOn_const.add ((contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id)).div_const 2)
  have pac : AbsolutelyContinuousOnInterval (pp a) 0 T := by
    obtain ⟨K, hK⟩ := pC.exists_lipschitzOnWith (by norm_num) (by rw [uI]; exact convex_Icc _ _) isCompact_uIcc
    exact hK.absolutelyContinuousOnInterval
  have parts := pac.integral_deriv_mul_eq_sub Nac
  have ae : ∀ᵐ t, t ∈ Set.uIoc 0 T → deriv (pp a) t * N t + pp a t * deriv N t
      = (pp a t)^2/2 * n t + pp a t * v t := by
    filter_upwards [vint.ae_hasDerivAt_integral] with t ht htm
    have htu : t ∈ Set.uIcc 0 T := Set.uIoc_subset_uIcc htm
    have htI : t ∈ Set.Icc 0 T := by rwa [uI] at htu
    have d1 := (pp_deriv ha htI).deriv
    have d2 := ((ht htu 0 Set.left_mem_uIcc).const_add n0).deriv
    rw [d1, show deriv N t = v t from d2, Nn t htI]
  rw [intervalIntegral.integral_congr_ae ae] at parts
  have pcont : ContinuousOn (pp a) (Set.uIcc 0 T) := pC.continuousOn
  have i1 : IntervalIntegrable (fun t => (pp a t)^2/2 * n t + pp a t * v t) volume 0 T :=
    ((((pcont.pow 2).div_const 2).mul ncont).intervalIntegrable).add (vint.continuousOn_mul pcont)
  have i2 : IntervalIntegrable (fun t => (n t * (a1 t)^2 + (1 - n t) * (a0 t)^2)/2) volume 0 T :=
    ((h.sq1.continuousOn_mul ncont).add (h.sq0.continuousOn_mul (continuousOn_const.sub ncont))).div_const 2
  have e : ∀ t, remv a n a0 a1 t = (n t * (a1 t)^2 + (1 - n t) * (a0 t)^2)/2
      + ((pp a t)^2/2 * n t + pp a t * v t) := by
    intro t; simp only [remv, hv]; ring
  have irem : IntervalIntegrable (remv a n a0 a1) volume 0 T := by
    have : remv a n a0 a1 = fun t => (n t * (a1 t)^2 + (1 - n t) * (a0 t)^2)/2
      + ((pp a t)^2/2 * n t + pp a t * v t) := funext e
    rw [this]; exact i2.add i1
  refine ⟨?_, irem⟩
  have s : ∫ t in (0:ℝ)..T, remv a n a0 a1 t = running n a0 a1
      + ∫ t in (0:ℝ)..T, ((pp a t)^2/2 * n t + pp a t * v t) := by
    unfold running
    rw [← intervalIntegral.integral_add i2 i1]
    exact intervalIntegral.integral_congr fun t _ => e t
  have pT : pp a T = a := by unfold pp; simp
  have N0 : N 0 = n0 := by simp [hN]
  rw [s, parts, pT, N0, Nn T ⟨T0, le_rfl⟩]
  ring

lemma remv_nonneg {n0 : ℝ} {n a0 a1 : ℝ → ℝ} (h : Adm n0 n a0 a1) {a : ℝ} (ha : 0 ≤ a) :
    ∀ t ∈ Set.Icc 0 T, 0 ≤ remv a n a0 a1 t := by
  intro t ht
  have s := h.share t ht
  have p := pp_nonneg ha ht
  have c := h.a0_nonneg t ht
  unfold remv
  exact add_nonneg (div_nonneg (mul_nonneg s.1 (sq_nonneg _)) (by norm_num))
    (mul_nonneg (by linarith) (add_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (mul_nonneg p c)))

/-- swapping the two states -/
lemma Adm.swap {n0 : ℝ} {n a0 a1 : ℝ → ℝ} (h : Adm n0 n a0 a1) :
    Adm (1 - n0) (fun t => 1 - n t) a1 a0 where
  a0_nonneg := h.a1_nonneg
  a1_nonneg := h.a0_nonneg
  int0 := h.int1
  int1 := h.int0
  sq0 := h.sq1
  sq1 := h.sq0
  cont := continuousOn_const.sub h.cont
  share t ht := by have := h.share t ht; constructor <;> linarith
  state t ht := by
    have e : (∫ s in (0:ℝ)..t, ((1 - (1 - n s)) * a1 s - (1 - n s) * a0 s))
        = -∫ s in (0:ℝ)..t, ((1 - n s) * a0 s - n s * a1 s) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun s _ => by ring
    rw [e, h.state t ht]; ring

lemma running_swap (n a0 a1 : ℝ → ℝ) : running (fun t => 1 - n t) a1 a0 = running n a0 a1 := by
  unfold running
  exact intervalIntegral.integral_congr fun t _ => by ring

/-! ### The values of Phi -/

lemma ramp_half (R : Ramp) : ∫ u in (-1:ℝ)..0, R.lam u = 1/2 := by
  have c : Continuous R.lam := R.smooth.continuous
  have h1 : ∫ u in (-1:ℝ)..0, R.lam (-1 - u) = ∫ u in (-1:ℝ)..0, R.lam u := by
    rw [intervalIntegral.integral_comp_sub_left (f := R.lam) (-1)]
    norm_num
  have h2 : ∫ u in (-1:ℝ)..0, (R.lam u + R.lam (-1 - u)) = 1 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) (fun u _ => R.symm u)]
    simp
  have i2 : IntervalIntegrable (fun u => R.lam (-1 - u)) volume (-1) 0 :=
    (c.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (c.intervalIntegrable _ _) i2, h1] at h2
  linarith

lemma gfull_cont (R : Ramp) (w : ℝ) : Continuous (gfull R w) := by
  have c : Continuous R.lam := R.smooth.continuous
  unfold gfull g2; fun_prop

/-- int_0^n lambda((s-theta)/w) = theta - w/2 for n >= theta -/
lemma ramp_int (R : Ramp) {w n : ℝ} (hw : 0 < w) (hwθ : w ≤ θ) (hn : θ ≤ n) :
    ∫ s in (0:ℝ)..n, R.lam ((s - θ)/w) = θ - w/2 := by
  have c : Continuous (fun s => R.lam ((s - θ)/w)) := R.smooth.continuous.comp (by fun_prop)
  have i := fun a b : ℝ => c.intervalIntegrable (μ := volume) a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 (θ-w)) (i (θ-w) n),
    ← intervalIntegral.integral_add_adjacent_intervals (i (θ-w) θ) (i θ n)]
  have A : ∫ s in (0:ℝ)..(θ-w), R.lam ((s - θ)/w) = θ - w := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) (fun s hs => ?_)]
    · simp
    rw [Set.uIcc_of_le (by linarith)] at hs
    refine R.one _ ?_
    rw [div_le_iff₀ hw]; linarith [hs.2]
  have B : ∫ s in (θ-w)..θ, R.lam ((s - θ)/w) = w/2 := by
    have e : (fun s => R.lam ((s - θ)/w)) = fun s => R.lam (s/w - θ/w) := by
      funext s; rw [sub_div]
    rw [e, intervalIntegral.integral_comp_div_sub (f := R.lam) hw.ne' (θ/w)]
    have e1 : (θ-w)/w - θ/w = -1 := by field_simp; ring
    have e2 : θ/w - θ/w = 0 := sub_self _
    rw [e1, e2, ramp_half, smul_eq_mul]; ring
  have C : ∫ s in θ..n, R.lam ((s - θ)/w) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun s hs => ?_)]
    · simp
    rw [Set.uIcc_of_le hn] at hs
    exact R.zero _ (div_nonneg (by linarith [hs.1]) hw.le)
  rw [A, B, C]; ring

lemma Phi_low_eq (R : Ramp) {w n : ℝ} (h0 : 0 ≤ n) (hn : n ≤ n1) :
    Phi R w n = eps * n + (α - eps) * ∫ s in (0:ℝ)..n, R.lam ((s - θ)/w) := by
  unfold Phi
  have c : Continuous (fun s => R.lam ((s - θ)/w)) := R.smooth.continuous.comp (by fun_prop)
  rw [intervalIntegral.integral_congr (g := fun s => eps + (α - eps) * R.lam ((s - θ)/w)) (fun s hs => ?_)]
  · rw [intervalIntegral.integral_add intervalIntegrable_const ((c.intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
    ring
  rw [Set.uIcc_of_le h0] at hs
  have : R.lam ((s - n1 - 1/100)/(1/100)) = 1 := by
    refine R.one _ ?_
    rw [div_le_iff₀ (by norm_num)]
    linarith [hs.2]
  unfold gfull g2; rw [this]; ring

lemma Phi_mid (R : Ramp) {w n : ℝ} (hw : 0 < w) (hwθ : w ≤ θ) (h1 : θ ≤ n) (h2 : n ≤ n1) :
    Phi R w n = eps * n + (α - eps) * (θ - w/2) := by
  rw [Phi_low_eq R (le_trans (by unfold θ; norm_num) h1) h2, ramp_int R hw hwθ h1]

lemma Phi_below (R : Ramp) {w n : ℝ} (hw : 0 < w) (hwθ : w ≤ θ) (h0 : 0 ≤ n) (h1 : n ≤ θ) :
    α * n - (α - eps) * w/2 ≤ Phi R w n := by
  have c : Continuous (fun s => R.lam ((s - θ)/w)) := R.smooth.continuous.comp (by fun_prop)
  have i := fun a b : ℝ => c.intervalIntegrable (μ := volume) a b
  have h2 : n ≤ n1 := h1.trans (by unfold θ n1; norm_num)
  rw [Phi_low_eq R h0 h2]
  have full := ramp_int R hw hwθ (le_refl θ)
  rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 n) (i n θ)] at full
  have tail : ∫ s in n..θ, R.lam ((s - θ)/w) ≤ θ - n := by
    have := intervalIntegral.integral_mono_on h1 (i n θ) intervalIntegrable_const (fun s _ => R.le_one ((s - θ)/w))
    simpa using this
  have m := mul_le_mul_of_nonneg_left (show n - w/2 ≤ ∫ s in (0:ℝ)..n, R.lam ((s - θ)/w) by linarith)
    (show 0 ≤ α - eps by unfold α eps; norm_num)
  linarith

lemma Phi_above (R : Ramp) {w n : ℝ} (h1 : n1 ≤ n) (h2 : n ≤ 1) :
    Phi R w n1 - α * (1 - n1) ≤ Phi R w n := by
  unfold Phi
  have c := gfull_cont R w
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable (μ := volume) 0 n1)
    (c.intervalIntegrable n1 n)]
  have := intervalIntegral.integral_mono_on (μ := volume) h1 (intervalIntegrable_const (c := -α))
    (c.intervalIntegrable n1 n) (fun s _ => (gfull_bounds R w s).1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  have : -α * (1 - n1) ≤ (n - n1) * -α := by
    have := mul_le_mul_of_nonneg_left (show n - n1 ≤ 1 - n1 by linarith) (show (0:ℝ) ≤ α by unfold α; norm_num)
    linarith
  linarith

/-- the minimiser: m(t) = n0 [(1 + eps (T-t)/2)/(1 + eps T/2)]^2, a1 = y0(T-t), a0 = 0 -/
noncomputable def nstar (n0 t : ℝ) : ℝ := n0 * ((1 + eps*(T-t)/2)/(1 + eps*T/2))^2

lemma nstar_deriv {n0 t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (nstar n0) (-(pp eps t) * nstar n0 t) t := by
  have e0 : (0:ℝ) ≤ eps := by unfold eps; norm_num
  have h := pp_den e0 ht
  have hT : (1 + eps*T/2) ≠ 0 := by unfold eps T; norm_num
  have d : HasDerivAt (fun t => 1 + eps*(T-t)/2) (eps * (-1)/2) t :=
    ((((hasDerivAt_id t).const_sub T).const_mul eps).div_const 2).const_add 1
  have := ((d.div_const (1 + eps*T/2)).pow 2).const_mul n0
  refine this.congr_deriv ?_
  unfold pp nstar
  generalize hA : 1 + eps*(T-t)/2 = A at h ⊢
  generalize hB : 1 + eps*T/2 = B at hT ⊢
  have := h.ne'
  push_cast
  field_simp

/-- Part (a): the potential problem has exactly one minimising path; it ends at n0/(1+eps T/2)^2. -/
theorem potential_minimiser (R : Ramp) {w n0 : ℝ} (hw : 0 < w) (hw1 : w ≤ 1/100)
    (hn0 : xp T < n0) (hn0' : n0 ≤ 3/10) :
    Adm n0 (nstar n0) (fun _ => 0) (fun t => pp eps t) ∧
    (∀ n a0 a1, Adm n0 n a0 a1 → potCost R w (nstar n0) (fun _ => 0) (fun t => pp eps t) ≤ potCost R w n a0 a1) ∧
    (∀ n a0 a1, Adm n0 n a0 a1 → potCost R w n a0 a1 ≤ potCost R w (nstar n0) (fun _ => 0) (fun t => pp eps t)
      → ∀ t ∈ Set.Icc 0 T, n t = nstar n0 t) ∧
    nstar n0 T = n0 / (1 + eps*T/2)^2 := by
  have T0 := T_pos.le
  have hwθ : w ≤ θ := hw1.trans (by unfold θ; norm_num)
  have uI : Set.uIcc (0:ℝ) T = Set.Icc 0 T := Set.uIcc_of_le T0
  have e0 : (0:ℝ) ≤ eps := by unfold eps; norm_num
  have xpT : xp T = 2916/10000 := by unfold xp α eps θ T; norm_num
  have n00 : 0 ≤ n0 := by rw [xpT] at hn0; linarith
  have endv : nstar n0 T = n0 / (1 + eps*T/2)^2 := by
    unfold nstar
    have : 1 + eps*(T-T)/2 = 1 := by ring
    rw [this, div_pow, one_pow]; ring
  have endn : nstar n0 T = n0 * (625/729) := by
    rw [endv]; unfold eps T; ring
  have pc : ContinuousOn (fun t => pp eps t) (Set.Icc 0 T) := fun t ht =>
    (pp_deriv e0 ht).continuousAt.continuousWithinAt
  have nc : ContinuousOn (nstar n0) (Set.Icc 0 T) := fun t ht =>
    (nstar_deriv ht).continuousAt.continuousWithinAt
  have nshare : ∀ t ∈ Set.Icc 0 T, 0 ≤ nstar n0 t ∧ nstar n0 t ≤ 1 := by
    intro t ht
    have h1 := pp_den e0 ht
    have h2 : 0 < 1 + eps*T/2 := by unfold eps T; norm_num
    have h3 : (1 + eps*(T-t)/2)/(1 + eps*T/2) ≤ 1 := by
      rw [div_le_one h2]
      have := mul_le_mul_of_nonneg_left (show T - t ≤ T by linarith [ht.1]) e0
      linarith
    have h4 : 0 ≤ (1 + eps*(T-t)/2)/(1 + eps*T/2) := div_nonneg h1.le h2.le
    refine ⟨mul_nonneg n00 (sq_nonneg _), ?_⟩
    have h5 := pow_le_one₀ h4 h3 (n := 2)
    have := mul_le_of_le_one_right n00 h5
    unfold nstar; linarith
  have adm : Adm n0 (nstar n0) (fun _ => 0) (fun t => pp eps t) := by
    refine ⟨fun _ _ => le_rfl, fun t ht => pp_nonneg e0 ht, intervalIntegrable_const, ?_,
      by simp, ?_, nc, nshare, fun t ht => ?_⟩
    · exact (show ContinuousOn (fun t => pp eps t) (Set.uIcc 0 T) by rw [uI]; exact pc).intervalIntegrable
    · exact (show ContinuousOn (fun t => (pp eps t)^2) (Set.uIcc 0 T) by
        rw [uI]; exact pc.pow 2).intervalIntegrable
    have sub : Set.uIcc 0 t ⊆ Set.Icc 0 T := by
      rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc le_rfl ht.2
    have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := nstar n0)
      (f' := fun s => (1 - nstar n0 s) * 0 - nstar n0 s * pp eps s) (a := 0) (b := t)
      (fun s hs => (nstar_deriv (sub hs)).congr_deriv (by ring))
      (show ContinuousOn (fun s => (1 - nstar n0 s) * 0 - nstar n0 s * pp eps s) (Set.uIcc 0 t) from
        ((continuousOn_const.sub (nc.mono sub)).mul continuousOn_const).sub
          ((nc.mono sub).mul (pc.mono sub))).intervalIntegrable
    have N0 : nstar n0 0 = n0 := by
      unfold nstar
      rw [sub_zero, div_self (by unfold eps T; norm_num), one_pow, mul_one]
    rw [ftc, N0]; ring
  -- cost of the path
  have midrange : θ ≤ nstar n0 T ∧ nstar n0 T ≤ n1 := by
    rw [endn]; rw [xpT] at hn0; unfold θ n1; constructor <;> linarith
  set C := (α - eps) * (θ - w/2) with hC
  have zero_rem : ∫ t in (0:ℝ)..T, remv eps (nstar n0) (fun _ => 0) (fun t => pp eps t) t = 0 := by
    have : remv eps (nstar n0) (fun _ => 0) (fun t => pp eps t) = fun _ => 0 := by
      funext t; simp [remv]
    rw [this]; simp
  have cstar : potCost R w (nstar n0) (fun _ => 0) (fun t => pp eps t) = pp eps 0 * n0 + C := by
    have h1 := (identity adm e0).1
    rw [zero_rem] at h1
    unfold potCost
    rw [Phi_mid R hw hwθ midrange.1 midrange.2]
    linarith
  have p0e : pp eps 0 = 5/27 := by unfold pp eps T; norm_num
  have p0a : pp α 0 = 10/9 := by unfold pp α T; norm_num
  have main : ∀ n a0 a1, Adm n0 n a0 a1 →
      potCost R w n a0 a1 ≤ potCost R w (nstar n0) (fun _ => 0) (fun t => pp eps t) →
      potCost R w n a0 a1 = potCost R w (nstar n0) (fun _ => 0) (fun t => pp eps t) ∧
      (∫ t in (0:ℝ)..T, remv eps n a0 a1 t) = 0 := by
    intro n a0 a1 h hle
    have hTT : T ∈ Set.Icc 0 T := ⟨T0, le_rfl⟩
    have sh := h.share T hTT
    rw [cstar] at hle ⊢
    unfold potCost at hle ⊢
    have n0t : θ ≤ n0 ∧ n0 ≤ n1 := by
      rw [xpT] at hn0; unfold θ n1; constructor <;> linarith
    rcases le_or_gt (n T) θ with c1 | c1
    · -- ends below the switch: strictly worse
      exfalso
      have id := identity h (a := α) (by unfold α; norm_num)
      have rn : 0 ≤ ∫ t in (0:ℝ)..T, remv α n a0 a1 t :=
        intervalIntegral.integral_nonneg T0 (remv_nonneg h (by unfold α; norm_num))
      have ph := Phi_below R hw hwθ sh.1 c1
      have h1 := id.1
      rw [p0a] at h1
      rw [p0e, hC] at hle
      rw [xpT] at hn0
      unfold α eps θ at *
      linarith
    rcases le_or_gt (n T) n1 with c2 | c2
    · have id := identity h e0
      have rn : 0 ≤ ∫ t in (0:ℝ)..T, remv eps n a0 a1 t :=
        intervalIntegral.integral_nonneg T0 (remv_nonneg h e0)
      have ph := Phi_mid R hw hwθ c1.le c2
      have h1 := id.1
      rw [ph, ← hC] at hle ⊢
      constructor <;> linarith
    · exfalso
      have id := identity h.swap (a := 10) (by norm_num)
      have rn : 0 ≤ ∫ t in (0:ℝ)..T, remv 10 (fun t => 1 - n t) a1 a0 t :=
        intervalIntegral.integral_nonneg T0 (remv_nonneg h.swap (by norm_num))
      have h1 := id.1
      rw [running_swap] at h1
      have p10 : pp 10 0 = 2 := by unfold pp T; norm_num
      rw [p10] at h1
      have ph := Phi_above R (w := w) c2.le sh.2
      have pn1 := Phi_mid R hw hwθ (show θ ≤ n1 by unfold θ n1; norm_num) le_rfl
      rw [pn1, ← hC] at ph
      rw [p0e] at hle
      unfold n1 eps α at *
      linarith
  refine ⟨adm, fun n a0 a1 h => ?_, fun n a0 a1 h hle => ?_, endv⟩
  · rcases le_total (potCost R w (nstar n0) (fun _ => 0) (fun t => pp eps t)) (potCost R w n a0 a1) with c | c
    · exact c
    · exact (main n a0 a1 h c).1.ge
  -- uniqueness of the path
  have rz := (main n a0 a1 h hle).2
  have irem := (identity h e0).2
  have ae0 : ∀ᵐ t, t ∈ Set.Ioc 0 T → remv eps n a0 a1 t = 0 := by
    have nn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 T)] remv eps n a0 a1 :=
      (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht =>
        remv_nonneg h e0 t (Set.Ioc_subset_Icc_self ht))
    have := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae T0 nn irem).1 rz
    exact (ae_restrict_iff' measurableSet_Ioc).1 this
  have aev : ∀ᵐ t, t ∈ Set.Ioc 0 T → (1 - n t) * a0 t - n t * a1 t = -(pp eps t) * n t := by
    filter_upwards [ae0] with t ht htm
    have htI := Set.Ioc_subset_Icc_self htm
    have s := h.share t htI
    have p := pp_nonneg e0 htI
    have c := h.a0_nonneg t htI
    have z := ht htm
    unfold remv at z
    have t1 : 0 ≤ n t * (a1 t - pp eps t)^2/2 :=
      div_nonneg (mul_nonneg s.1 (sq_nonneg _)) (by norm_num)
    have t2a : 0 ≤ (a0 t)^2/2 + pp eps t * a0 t :=
      add_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (mul_nonneg p c)
    have t2 := mul_nonneg (show 0 ≤ 1 - n t by linarith [s.2]) t2a
    have z1 : n t * (a1 t - pp eps t)^2 = 0 := by linarith
    have z2 : (1 - n t) * ((a0 t)^2/2 + pp eps t * a0 t) = 0 := by linarith
    have u : n t * (a1 t - pp eps t) = 0 := by
      rcases mul_eq_zero.1 z1 with h | h
      · simp [h]
      · rw [pow_eq_zero_iff two_ne_zero] at h; simp [h]
    have v : (1 - n t) * a0 t = 0 := by
      rcases mul_eq_zero.1 z2 with h | h
      · simp [h]
      · have : (a0 t)^2 = 0 := by
          have := mul_nonneg p c
          have := sq_nonneg (a0 t)
          linarith
        rw [pow_eq_zero_iff two_ne_zero] at this; simp [this]
    linear_combination v - u
  have ncont := h.cont
  have integ : ∀ t ∈ Set.Icc 0 T, n t = n0 + ∫ s in (0:ℝ)..t, -(pp eps s) * n s := by
    intro t ht
    rw [h.state t ht]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [aev] with s hs hsm
    rw [Set.uIoc_of_le ht.1] at hsm
    exact hs ⟨hsm.1, hsm.2.trans ht.2⟩
  have gc : ContinuousOn (fun s => -(pp eps s) * n s) (Set.Icc 0 T) := pc.neg.mul ncont
  have nd : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt n (-(pp eps t) * n t) (Set.Icc 0 T) t := by
    intro t ht
    have : Fact (t ∈ Set.Icc 0 T) := ⟨ht⟩
    have gi : IntervalIntegrable (fun s => -(pp eps s) * n s) volume 0 t := by
      refine (gc.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc le_rfl ht.2
    have d := intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Icc 0 T) (t := Set.Icc 0 T) gi
      (gc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (gc t ht)
    exact (d.const_add n0).congr (fun u hu => integ u hu) (integ t ht)
  have N0 : n 0 = n0 := by rw [integ 0 ⟨le_rfl, T0⟩]; simp
  intro t ht
  have key : ∀ σ : ℝ, σ * (n t - nstar n0 t) ≤ 0 := by
    intro σ
    refine le_zero_of_deriv (C := 0) (a := 0) (b := T) (v := fun t => σ * (n t - nstar n0 t))
      (v' := fun t => σ * (-(pp eps t) * n t - -(pp eps t) * nstar n0 t))
      (fun t ht => ((nd t ht).sub (nstar_deriv ht).hasDerivWithinAt).const_mul σ) ?_
      (fun t ht hpos => ?_) t ht
    · have : nstar n0 0 = n0 := by
        unfold nstar
        rw [sub_zero, div_self (by unfold eps T; norm_num), one_pow, mul_one]
      rw [N0, this]; simp
    · rw [zero_mul]
      have := mul_nonneg (pp_nonneg e0 ht) hpos.le
      linarith
  have a := key 1
  have b := key (-1)
  linarith

/-! ## The theorem -/

/-- The reward is smooth, nondecreasing and takes both signs. -/
theorem reward_props (R : Ramp) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1/100) :
    ContDiff ℝ ∞ (reward R w) ∧ Monotone (reward R w) ∧ reward R w (-1) < 0 ∧ 0 < reward R w 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have c := R.smooth
    unfold reward gfull g2
    refine ContDiff.div_const ?_ 2
    refine (contDiff_const.add (contDiff_const.mul (c.comp ?_))).add
      (contDiff_const.mul ((c.comp ?_).sub contDiff_const))
    · exact (((contDiff_const.sub contDiff_id).div_const 2).sub contDiff_const).div_const w
    · exact ((((contDiff_const.sub contDiff_id).div_const 2).sub contDiff_const).sub contDiff_const).div_const _
  · intro a b h
    unfold reward gfull
    have h1 := g2_anti R hw (show (1-b)/2 ≤ (1-a)/2 by linarith)
    have h2 := R.anti (show ((1-b)/2 - n1 - 1/100)/(1/100) ≤ ((1-a)/2 - n1 - 1/100)/(1/100) by
      gcongr)
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ eps + α by unfold eps α; norm_num)
    linarith
  · have a : R.lam (((1 - -1)/2 - θ)/w) = 0 := by
      refine R.zero _ (div_nonneg (by unfold θ; norm_num) hw.le)
    have b : R.lam (((1 - -1)/2 - n1 - 1/100)/(1/100)) = 0 :=
      R.zero _ (by unfold n1; norm_num)
    unfold reward gfull g2; rw [a, b]; unfold eps α; norm_num
  · have a : R.lam (((1 - 1)/2 - θ)/w) = 1 := by
      refine R.one _ ?_
      rw [div_le_iff₀ hw]; unfold θ; linarith
    have b : R.lam (((1 - 1)/2 - n1 - 1/100)/(1/100)) = 1 :=
      R.one _ (by unfold n1; norm_num)
    unfold reward gfull g2; rw [a, b]; unfold eps α; norm_num

/-- MAIN THEOREM. For every ramp there is w* such that for all 0 < w <= w* there is N* such that for
all N >= N*, in the N-player game with reward f = reward R w (one fixed game):
the Nash system has a solution v, unique on [0,T]; its feedback rates are a Markov Nash equilibrium;
for every initial state whose share of players in -1 lies in (x_p(T), x_p(T)(1+10^-6)] (such states
exist) the expected share at time T is below 0.10, while the potential problem started at any n0 in
that interval has exactly one minimising path, which ends at n0/(1+eps T/2)^2 >= 0.25. -/
theorem main_theorem (R : Ramp) :
    ∃ wstar > 0, ∀ w : ℝ, 0 < w → w ≤ wstar →
      (ContDiff ℝ ∞ (reward R w) ∧ Monotone (reward R w) ∧ reward R w (-1) < 0 ∧ 0 < reward R w 1) ∧
      ∃ Nstar : ℕ, ∀ N ≥ Nstar,
        -- the game
        (∃ v : Fin N → (Fin N → Bool) → ℝ → ℝ, NashSys (reward R w) N v ∧
          (∃ u, ShareSys N (rate v) u) ∧
          (∀ i, CostSys (reward R w) N (rate v) i (v i)) ∧
          (∀ i (β : (Fin N → Bool) → ℝ → ℝ), (∀ x, ∀ τ ∈ Set.Icc 0 T, 0 ≤ β x τ) →
            (∀ x, ContinuousOn (β x) (Set.Icc 0 T)) → ∀ u, CostSys (reward R w) N (Function.update (rate v) i β) i u →
            ∀ x, ∀ τ ∈ Set.Icc 0 T, v i x τ ≤ u x τ) ∧
          (∀ v', NashSys (reward R w) N v' → ∀ i x, ∀ τ ∈ Set.Icc 0 T, v' i x τ = v i x τ)) ∧
        -- initial states with share just above x_p(T) exist
        (∃ x : Fin N → Bool, xp T < (count x : ℝ)/N ∧ (count x : ℝ)/N ≤ xp T * (1 + 1/1000000)) ∧
        -- the players end below 0.10
        (∀ v, NashSys (reward R w) N v → ∀ u, ShareSys N (rate v) u →
          ∀ x : Fin N → Bool, xp T < (count x : ℝ)/N → (count x : ℝ)/N ≤ xp T * (1 + 1/1000000) →
            u x T < 1/10) ∧
        -- the unique minimiser of the potential ends at 0.25
        (∀ n0 : ℝ, xp T < n0 → n0 ≤ xp T * (1 + 1/1000000) →
          ∃ m a0 a1, Adm n0 m a0 a1 ∧ (∀ n b0 b1, Adm n0 n b0 b1 → potCost R w m a0 a1 ≤ potCost R w n b0 b1) ∧
            (∀ n b0 b1, Adm n0 n b0 b1 → potCost R w n b0 b1 ≤ potCost R w m a0 a1 →
              ∀ t ∈ Set.Icc 0 T, n t = m t) ∧
            m T = n0 / (1 + eps*T/2)^2 ∧ 1/4 ≤ m T) := by
  obtain ⟨w1, hw1, H⟩ := end_share R
  refine ⟨min w1 (1/100), lt_min hw1 (by norm_num), fun w hw hws => ?_⟩
  have hw100 : w ≤ 1/100 := hws.trans (min_le_right _ _)
  refine ⟨reward_props R hw hw100, ?_⟩
  obtain ⟨N1, H1⟩ := H w hw (hws.trans (min_le_left _ _))
  refine ⟨max N1 10000000, fun N hN => ?_⟩
  have hN1 : N1 ≤ N := (le_max_left _ _).trans hN
  have hN2 : 10000000 ≤ N := (le_max_right _ _).trans hN
  have xpT : xp T = 2916/10000 := by unfold xp α eps θ T; norm_num
  obtain ⟨p⟩ := exists_NSol R w (N-1)
  have nv := symv_nash (N := N) (by omega) p
  refine ⟨⟨symv p, nv, exists_share nv (by omega), nash_cost nv,
    fun i β h0 hc u hu => nash_verify nv i β h0 hc u hu, fun v' h' => nash_unique h' nv⟩, ?_, ?_, ?_⟩
  · set K := ⌊xp T * N⌋₊ + 1 with hK
    have hN' : (10000000:ℝ) ≤ N := by exact_mod_cast hN2
    have h0 : 0 ≤ xp T * N := by rw [xpT]; positivity
    have f1 := Nat.floor_le h0
    have f2 := Nat.lt_floor_add_one (xp T * N)
    have KR : (K:ℝ) = (⌊xp T * N⌋₊ : ℝ) + 1 := by rw [hK]; push_cast; ring
    have KN : K ≤ N := by
      have : (K:ℝ) ≤ N := by rw [KR]; rw [xpT] at f1 ⊢; linarith
      exact_mod_cast this
    set x : Fin N → Bool := fun i => decide (i.val < K) with hx
    have cx : count x = K := by
      unfold count
      have e : (univ.filter fun j : Fin N => x j = true) = (univ.filter fun j : Fin N => j.val < K) :=
        filter_congr fun j _ => by simp [hx]
      rw [e, Fin.card_filter_val_lt]
      exact min_eq_right KN
    have Npos : (0:ℝ) < N := by linarith
    refine ⟨x, ?_, ?_⟩
    · rw [cx, lt_div_iff₀ Npos, KR]; exact f2
    · rw [cx, div_le_iff₀ Npos, KR]
      rw [xpT] at f1 ⊢
      linarith
  · intro v hv u hu x _ h2
    refine H1 N hN1 v hv u hu x (h2.trans ?_)
    rw [xpT]; norm_num
  · intro n0 h1 h2
    have h3 : n0 ≤ 3/10 := by rw [xpT] at h2; linarith
    obtain ⟨a, b, c, d⟩ := potential_minimiser R hw hw100 h1 h3
    refine ⟨_, _, _, a, b, c, d, ?_⟩
    rw [d]
    rw [xpT] at h1
    unfold eps T
    rw [le_div_iff₀ (by norm_num)]
    linarith

end ShortProof


end

#print axioms ShortProof.main_theorem
#print axioms ShortProof.front_bound
#print axioms ShortProof.GSol.lemmaD
#print axioms ShortProof.GSol.lemmaE
#print axioms ShortProof.GSol.bootstrap
#print axioms ShortProof.GSol.front
#print axioms ShortProof.exists_GSol
#print axioms ShortProof.exists_NSol
#print axioms ShortProof.nash_verify
#print axioms ShortProof.nash_unique
#print axioms ShortProof.end_share
#print axioms ShortProof.potential_minimiser
#print axioms ShortProof.reward_props
