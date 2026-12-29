/- LIM.lean: the exact limit for the exit cost (WIDE-L.md, L1 to L4). Lattice (N) for a general cost
(it is L9's `Exit.lv` with data g(n/M)), Lemma H, and Theorem E with a deterministic proof.
Imports Mathlib and L9's EXIT/EXITD/GENG. -/
import GENG

set_option linter.all false
set_option maxHeartbeats 800000

namespace LIM

open Set Real Finset MeasureTheory Exit
open scoped Topology

/-- the cost: continuous, positive, nonincreasing, constant beyond 1 -/
structure Cost (g : ℝ → ℝ) : Prop where
  cont : Continuous g
  anti : Antitone g
  pos : ∀ y, 0 < g y
  flat : ∀ y, 1 ≤ y → g y = g 1

/-- lam_n(t) with data g(n/M) -/
noncomputable def lam (g : ℝ → ℝ) (M n : ℕ) (t : ℝ) : ℝ := lv (fun n : ℕ => g ((n:ℝ)/M)) n t

variable {g : ℝ → ℝ} {M : ℕ}

lemma gm_pos (G : Cost g) (M : ℕ) : ∀ n : ℕ, 0 < g ((n:ℝ)/M) := fun n => G.pos _
lemma gm_anti (G : Cost g) (M : ℕ) : Antitone (fun n : ℕ => g ((n:ℝ)/M)) := fun a b h =>
  G.anti (div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _))

/-! ## 1. The lattice (N): existence, uniqueness, facts (i) to (iv) -/

/-- a solution of (N) on [0, oo) -/
structure SolN (g : ℝ → ℝ) (M : ℕ) (l : ℕ → ℝ → ℝ) : Prop where
  eq : ∀ n, ∀ t, 0 ≤ t → HasDerivWithinAt (l n)
    (-(l n t)^2/2 + n * l n t * (l (n-1) t - l n t)) (Ici 0) t
  init : ∀ n : ℕ, l n 0 = g ((n:ℝ)/M)

theorem lam_sol (G : Cost g) (M : ℕ) : SolN g M (lam g M) := by
  refine ⟨fun n t t0 => ?_, fun n => (lv_props (gm_pos G M) n).2.2.1⟩
  refine ((lv_props (gm_pos G M) n).2.2.2 t t0).congr_deriv ?_
  unfold lam; ring

lemma lam_cont (G : Cost g) (M n : ℕ) : Continuous (lam g M n) := (lv_props (gm_pos G M) n).1
lemma lam_pos (G : Cost g) (M n : ℕ) (t : ℝ) : 0 < lam g M n t := (lv_props (gm_pos G M) n).2.1 t
/-- (iii) -/
lemma lam_anti (G : Cost g) (M : ℕ) {n m : ℕ} (h : n ≤ m) {t : ℝ} (t0 : 0 ≤ t) : lam g M m t ≤ lam g M n t :=
  lv_ge (gm_pos G M) (gm_anti G M) h t0
/-- (i) -/
lemma lam_le (G : Cost g) (M n : ℕ) {t : ℝ} (t0 : 0 ≤ t) : lam g M n t ≤ Zt (g 0) t := by
  have h := lv_top (gm_pos G M) (gm_anti G M) n t0
  simpa only [lam, Nat.cast_zero, zero_div] using h

lemma g1_le (G : Cost g) (y : ℝ) : g 1 ≤ g y := by
  rcases le_total y 1 with h | h
  · exact G.anti h
  · rw [G.flat y h]

/-- (ii) -/
lemma lam_ge (G : Cost g) (M n : ℕ) {t : ℝ} (t0 : 0 ≤ t) : Zt (g 1) t ≤ lam g M n t :=
  lv_bot (gm_pos G M) (gm_anti G M) (M := n) (G.pos 1) (g1_le G _) t0

/-- uniqueness -/
theorem solN_unique (G : Cost g) {l : ℕ → ℝ → ℝ} (h : SolN g M l) :
    ∀ n, ∀ t, 0 ≤ t → l n t = lam g M n t := by
  have s := lam_sol G M
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have lc : Continuous (fun t => l n (max t 0)) :=
      (show ContinuousOn (l n) (Ici 0) from fun t ht => (h.eq n t ht).continuousWithinAt).comp_continuous
        (continuous_id.max continuous_const) fun t => le_max_right t 0
    have prev : ∀ t, 0 ≤ t → (n:ℝ) * l (n-1) t = n * lam g M (n-1) t := by
      intro t t0
      rcases Nat.eq_zero_or_pos n with c | c
      · rw [c]; simp
      · rw [ih (n-1) (by omega) t t0]
    set c : ℝ → ℝ := fun t => (l n (max t 0) + lam g M n t)/2 + n * (l n (max t 0) + lam g M n t)
      - n * lam g M (n-1) t with hc
    have cc : Continuous c := (((lc.add (lam_cont G M n)).div_const 2).add
      (continuous_const.mul (lc.add (lam_cont G M n)))).sub (continuous_const.mul (lam_cont G M _))
    have d : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => l n t - lam g M n t) (-(c t) * (l n t - lam g M n t)) (Ici 0) t := by
      intro t t0
      refine ((h.eq n t t0).sub (s.eq n t t0)).congr_deriv ?_
      have p := prev t t0
      have e : (n:ℝ) * l n t * (l (n-1) t - l n t) = l n t * ((n:ℝ) * lam g M (n-1) t) - n * (l n t)^2 := by
        rw [← p]; ring
      rw [e]
      simp only [hc, max_eq_left t0]
      ring
    have z : l n 0 - lam g M n 0 = 0 := by rw [h.init, s.init, sub_self]
    have a := nonneg_of_deriv cc d (fun t _ => le_rfl) (le_of_eq z.symm)
    have b := nonneg_of_deriv cc (fun t t0 => (d t t0).neg) (fun t _ => le_of_eq (by simp only [Pi.neg_apply]; ring))
      (show 0 ≤ (-(fun t => l n t - lam g M n t)) 0 by simp only [Pi.neg_apply, z, neg_zero, le_refl])
    intro t t0
    have := a t t0
    have := b t t0
    simp only [Pi.neg_apply] at this
    linarith

/-- (iv): the solution is nondecreasing in the data -/
theorem lam_mono {g' : ℝ → ℝ} (G : Cost g) (G' : Cost g') (le : ∀ y, g y ≤ g' y) (M n : ℕ) :
    ∀ t, 0 ≤ t → lam g M n t ≤ lam g' M n t := by
  have s := lam_sol G M
  have s' := lam_sol G' M
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have d := nonneg_of_deriv (f := fun t => lam g' M n t - lam g M n t)
      (c := fun t => (lam g' M n t + lam g M n t)/2 + n * (lam g' M n t + lam g M n t) - n * lam g' M (n-1) t)
      ((((lam_cont G' M n).add (lam_cont G M n)).div_const 2).add
        (continuous_const.mul ((lam_cont G' M n).add (lam_cont G M n))) |>.sub
        (continuous_const.mul (lam_cont G' M _)))
      (fun t t0 => (s'.eq n t t0).sub (s.eq n t t0))
      (fun t t0 => by
        have w : 0 ≤ (n:ℝ) * lam g M n t * (lam g' M (n-1) t - lam g M (n-1) t) := by
          rcases Nat.eq_zero_or_pos n with c | c
          · rw [c]; simp
          · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (lam_pos G M n t).le)
              (sub_nonneg.2 (ih (n-1) (by omega) t t0))
        refine le_of_sub_nonneg (le_of_le_of_eq w ?_)
        ring)
      (by rw [s'.init, s.init]; exact sub_nonneg.2 (le _))
    intro t t0
    linarith [d t t0]

/-! ## 2. Lemma H -/

noncomputable def cc : ℕ → ℝ
  | 0 => 1
  | n+1 => cc n * (2*n+1)/(2*n+2)

noncomputable def sM (M k : ℕ) : ℝ := k * cc k * sqrt (π/M)
noncomputable def hM (M n : ℕ) : ℝ := sM M (n+1) - sM M n
noncomputable def PhiK (g : ℝ → ℝ) (M k : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ range k, hM M n * log (sM M (n+1) * lam g M n t)

lemma cc_pos : ∀ n, 0 < cc n
  | 0 => one_pos
  | n+1 => by
    have := cc_pos n
    simp only [cc]; positivity

lemma sM_zero (M : ℕ) : sM M 0 = 0 := by simp [sM]
lemma hM_eq (M n : ℕ) : hM M n = cc n * sqrt (π/M) / 2 := by
  unfold hM sM
  have : (2*(n:ℝ)+2) ≠ 0 := by positivity
  simp only [cc]; push_cast; field_simp; ring
lemma sM_succ (M n : ℕ) : sM M (n+1) = (2*n+1) * hM M n := by
  rw [hM_eq]; unfold sM
  have : (2*(n:ℝ)+2) ≠ 0 := by positivity
  simp only [cc]; push_cast; field_simp
lemma sM_self (M n : ℕ) : sM M n = 2*n*hM M n := by
  rw [hM_eq]; unfold sM; ring

lemma M_pos {M : ℕ} (M0 : 0 < M) : 0 < sqrt (π/M) := sqrt_pos.2 (div_pos pi_pos (by exact_mod_cast M0))
lemma hM_pos {M : ℕ} (M0 : 0 < M) (n : ℕ) : 0 < hM M n := by
  rw [hM_eq]; have := cc_pos n; have := M_pos M0; positivity
lemma sM_pos {M : ℕ} (M0 : 0 < M) (n : ℕ) : 0 < sM M (n+1) := by
  rw [sM_succ]; exact mul_pos (by positivity) (hM_pos M0 n)
lemma sM_nonneg (M n : ℕ) : 0 ≤ sM M n := by
  unfold sM; have := (cc_pos n).le; positivity
lemma sM_mono {M : ℕ} (M0 : 0 < M) : Monotone (sM M) :=
  monotone_nat_of_le_succ fun n => by
    have := (hM_pos M0 n).le
    unfold hM at this; linarith
lemma hM_anti (M : ℕ) : Antitone (hM M) := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [hM_eq, hM_eq]
  have c : cc (n+1) ≤ cc n := by
    simp only [cc]
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) (cc_pos n).le
  have := sqrt_nonneg (π/M)
  have := mul_le_mul_of_nonneg_right c this
  linarith
/-- h_n/(2n+2) = h_n - h_{n+1} -/
lemma hM_diff (M n : ℕ) : hM M n / (2*n+2) = hM M n - hM M (n+1) := by
  rw [hM_eq, hM_eq]
  have : (2*(n:ℝ)+2) ≠ 0 := by positivity
  simp only [cc]; field_simp; ring

/-- **Lemma H** -/
theorem lemmaH (G : Cost g) {M : ℕ} (M0 : 0 < M) (k : ℕ) {t : ℝ} (t0 : 0 ≤ t) :
    HasDerivWithinAt (PhiK g M (k+1)) (-(sM M (k+1) * lam g M k t)/2) (Ici 0) t := by
  have s := lam_sol G M
  have term : ∀ n, HasDerivWithinAt (fun t => hM M n * log (sM M (n+1) * lam g M n t))
      (hM M n * (n * (lam g M (n-1) t - lam g M n t) - lam g M n t/2)) (Ici 0) t := by
    intro n
    have l0 := lam_pos G M n t
    have sp := sM_pos M0 n
    have d := (((s.eq n t t0).const_mul (sM M (n+1))).log (mul_pos sp l0).ne').const_mul (hM M n)
    refine d.congr_deriv ?_
    have := l0.ne'
    have := sp.ne'
    field_simp
    ring
  have key : ∀ k, ∑ n ∈ range (k+1), hM M n * (n * (lam g M (n-1) t - lam g M n t) - lam g M n t/2)
      = -(sM M (k+1) * lam g M k t)/2 := by
    intro k
    induction k with
    | zero =>
      rw [sum_range_one, sM_succ]; push_cast; ring
    | succ k ih =>
      rw [sum_range_succ, ih, Nat.add_sub_cancel, sM_succ M (k+1), sM_self M (k+1)]
      push_cast; ring
  rw [← key k]
  exact HasDerivWithinAt.fun_sum (u := range (k+1)) fun n _ => term n

lemma PhiK_step (g : ℝ → ℝ) (M j : ℕ) (t : ℝ) :
    PhiK g M (j+1) t = PhiK g M j t + hM M j * log (sM M (j+1) * lam g M j t) := by
  unfold PhiK; rw [sum_range_succ]

/-- the second form of Lemma H -/
lemma lemmaH_exp (G : Cost g) {M : ℕ} (M0 : 0 < M) (j : ℕ) (t : ℝ) :
    exp ((PhiK g M (j+1) t - PhiK g M j t)/hM M j) = sM M (j+1) * lam g M j t := by
  rw [PhiK_step, add_sub_cancel_left, mul_div_cancel_left₀ _ (hM_pos M0 j).ne',
    exp_log (mul_pos (sM_pos M0 j) (lam_pos G M j t))]

/-! ## 3. The continuum action -/

/-- int_0^r ln (v g(v^2)) dv -/
noncomputable def Fc (g : ℝ → ℝ) (r : ℝ) : ℝ := r * log r - r + ∫ v in (0:ℝ)..r, log (g (v^2))
noncomputable def Lq (q : ℝ) : ℝ := q * log (2*q) - q
/-- the action of the label r -/
noncomputable def Act (g : ℝ → ℝ) (r t x : ℝ) : ℝ := Fc g r + t * Lq ((x-r)/t)
/-- the value: min over 0 <= r <= x of Fc(r) + t L((x-r)/t), and Fc(x) at t = 0 -/
noncomputable def Phi (g : ℝ → ℝ) (t x : ℝ) : ℝ :=
  if t ≤ 0 then Fc g x else sInf ((fun r => Act g r t x) '' Icc 0 x)

lemma lg_cont (G : Cost g) : Continuous (fun v : ℝ => log (g (v^2))) :=
  (G.cont.comp (continuous_pow 2)).log fun v => (G.pos _).ne'

lemma Fc_cont (G : Cost g) : Continuous (Fc g) := by
  unfold Fc
  exact (continuous_mul_log.sub continuous_id).add
    (intervalIntegral.continuous_primitive (fun a b => (lg_cont G).intervalIntegrable a b) 0)

lemma Fc_zero : Fc g 0 = 0 := by simp [Fc]

lemma Fc_der (G : Cost g) {r : ℝ} (r0 : 0 < r) : HasDerivAt (Fc g) (log (r * g (r^2))) r := by
  have a := (hasDerivAt_mul_log r0.ne').sub (hasDerivAt_id r)
  have b := ((lg_cont G).integral_hasStrictDerivAt 0 r).hasDerivAt
  refine (a.add b).congr_deriv ?_
  rw [log_mul r0.ne' (G.pos _).ne']
  ring

/-- conjugacy: a q - e^a/2 <= L(q) -/
lemma conj {q : ℝ} (q0 : 0 ≤ q) (a : ℝ) : a*q - exp a/2 ≤ Lq q := by
  unfold Lq
  rcases q0.eq_or_lt with c | c
  · rw [← c]
    have := (exp_pos a).le
    simp; linarith
  have e := exp_pos a
  set u := 2*q*exp (-a) with hu
  have u0 : 0 < u := by positivity
  have h := one_sub_inv_le_log_of_pos u0
  have lu : log u = log (2*q) - a := by
    rw [hu, log_mul (by positivity) (exp_pos _).ne', log_exp]; ring
  rw [lu] at h
  have ui : u⁻¹ = exp a/(2*q) := by
    rw [hu, exp_neg]; field_simp
  rw [ui] at h
  have := mul_le_mul_of_nonneg_left h c.le
  have e2 : q * (1 - exp a/(2*q)) = q - exp a/2 := by field_simp
  rw [e2] at this
  nlinarith

lemma Act_eq (g : ℝ → ℝ) {r t x : ℝ} (t0 : 0 < t) (rx : r ≤ x) :
    Act g r t x = Fc g r + ((x-r) * log (2*(x-r)) - (x-r) * log t - (x-r)) := by
  unfold Act Lq
  rcases (sub_nonneg.2 rx).eq_or_lt with c | c
  · rw [← c]; simp
  have e : log (2*((x-r)/t)) = log (2*(x-r)) - log t := by
    rw [mul_div_assoc', log_div (by positivity) t0.ne']
  rw [e]
  have := t0.ne'
  field_simp

lemma Act_cont (G : Cost g) {t x : ℝ} (t0 : 0 < t) : ContinuousOn (fun r => Act g r t x) (Icc 0 x) := by
  have c : Continuous fun r => Fc g r + ((x-r) * log (2*(x-r)) - (x-r) * log t - (x-r)) := by
    have z : Continuous fun r : ℝ => (x-r) * log (2*(x-r)) := by
      have h : Continuous fun u : ℝ => u * log (2*u) := by
        have e : (fun u : ℝ => u * log (2*u)) = fun u => (2*u * log (2*u))/2 := by funext u; ring
        rw [e]
        exact (continuous_mul_log.comp (continuous_const.mul continuous_id)).div_const 2
      exact h.comp (continuous_const.sub continuous_id)
    exact (Fc_cont G).add ((z.sub ((continuous_const.sub continuous_id).mul continuous_const)).sub
      (continuous_const.sub continuous_id))
  exact c.continuousOn.congr fun r hr => Act_eq g t0 hr.2

lemma Phi_min (G : Cost g) {t x : ℝ} (t0 : 0 < t) (x0 : 0 ≤ x) :
    ∃ r ∈ Icc 0 x, Phi g t x = Act g r t x ∧ ∀ r' ∈ Icc 0 x, Act g r t x ≤ Act g r' t x := by
  obtain ⟨r, hr, m⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 x0) (Act_cont G (x := x) t0)
  refine ⟨r, hr, ?_, fun r' hr' => m hr'⟩
  unfold Phi
  rw [if_neg (not_le.2 t0)]
  exact IsLeast.csInf_eq ⟨⟨r, hr, rfl⟩, by rintro _ ⟨r', hr', rfl⟩; exact m hr'⟩

lemma Phi_le (G : Cost g) {t x r : ℝ} (t0 : 0 < t) (hr : r ∈ Icc 0 x) : Phi g t x ≤ Act g r t x := by
  obtain ⟨r0, _, e, m⟩ := Phi_min G t0 (hr.1.trans hr.2)
  rw [e]; exact m r hr

lemma Phi_le_Fc (G : Cost g) {t x : ℝ} (t0 : 0 ≤ t) (x0 : 0 ≤ x) : Phi g t x ≤ Fc g x := by
  rcases t0.eq_or_lt with c | c
  · simp [Phi, ← c]
  · refine (Phi_le G c ⟨x0, le_rfl⟩).trans_eq ?_
    simp [Act, Lq]

/-- derivative of the action in r, inside (0, x) -/
lemma Act_der (G : Cost g) {r t x : ℝ} (t0 : 0 < t) (r0 : 0 < r) (rx : r < x) :
    HasDerivAt (fun r => Act g r t x) (log (r * g (r^2)) - log (2*((x-r)/t))) r := by
  have z : 0 < x - r := by linarith
  have q : HasDerivAt (fun r => (x-r)/t) (-1/t) r := by
    simpa using ((hasDerivAt_id r).const_sub x).div_const t
  have L : HasDerivAt Lq (log (2*((x-r)/t))) ((x-r)/t) := by
    have qp : 0 < (x-r)/t := div_pos z t0
    have a : HasDerivAt (fun q : ℝ => log (2*q)) (2/(2*((x-r)/t))) ((x-r)/t) := by
      have := ((hasDerivAt_id ((x-r)/t)).const_mul 2).log (by simp only [id_eq]; positivity)
      simpa using this
    refine (((hasDerivAt_id _).mul a).sub (hasDerivAt_id _)).congr_deriv ?_
    have := qp.ne'
    field_simp; ring
  refine ((Fc_der G r0).add ((L.comp r q).const_mul t)).congr_deriv ?_
  have := t0.ne'
  field_simp
  ring

/-- (M1): a minimiser is inside (0, x) and satisfies the characteristic equation -/
theorem M1 (G : Cost g) {r t x : ℝ} (t0 : 0 < t) (x0 : 0 < x) (hr : r ∈ Icc 0 x)
    (min : ∀ r' ∈ Icc 0 x, Act g r t x ≤ Act g r' t x) :
    0 < r ∧ r < x ∧ 2*((x-r)/t) = r * g (r^2) := by
  have g0 := G.pos 0
  have cont := Act_cont G (x := x) t0
  -- not at 0
  have n0 : 0 < r := by
    rcases hr.1.eq_or_lt with c | c
    swap; · exact c
    exfalso
    set a := Min.min (x/2) (x/(t * g 0)) with ha
    have a0 : 0 < a := lt_min (by positivity) (by positivity)
    have ax : a < x := (min_le_left _ _).trans_lt (by linarith)
    have anti : StrictAntiOn (fun r => Act g r t x) (Icc 0 a) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (cont.mono (Icc_subset_Icc le_rfl ax.le)) fun v hv => ?_
      rw [interior_Icc] at hv
      have vx : v < x := hv.2.trans ax
      rw [(Act_der G t0 hv.1 vx).deriv, sub_neg]
      refine log_lt_log (mul_pos hv.1 (G.pos _)) ?_
      have v1 : v < x/2 := hv.2.trans_le (min_le_left _ _)
      have v2 : v < x/(t * g 0) := hv.2.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (mul_pos t0 g0)] at v2
      have gv : g (v^2) ≤ g 0 := G.anti (sq_nonneg _)
      have m := mul_le_mul_of_nonneg_left gv hv.1.le
      rw [mul_div_assoc', lt_div_iff₀ t0]
      have := mul_le_mul_of_nonneg_right m t0.le
      nlinarith
    have := anti ⟨le_rfl, a0.le⟩ ⟨a0.le, le_rfl⟩ a0
    have m := min a ⟨a0.le, ax.le⟩
    rw [← c] at m
    exact absurd this (not_lt.2 m)
  -- not at x
  have nx : r < x := by
    rcases hr.2.eq_or_lt with c | c
    swap; · exact c
    exfalso
    have gx := G.pos (x^2)
    set e := Min.min (x/2) (t * (x * g (x^2))/8) with he
    have e0 : 0 < e := lt_min (by positivity) (by positivity)
    have ex : e < x := (min_le_left _ _).trans_lt (by linarith)
    have mono : StrictMonoOn (fun r => Act g r t x) (Icc (x-e) x) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (cont.mono (Icc_subset_Icc (by linarith) le_rfl)) fun v hv => ?_
      rw [interior_Icc] at hv
      have e2 : e ≤ x/2 := min_le_left _ _
      have v0 : 0 < v := by have := hv.1; linarith
      rw [(Act_der G t0 v0 hv.2).deriv, sub_pos]
      have z : 0 < x - v := by have := hv.2; linarith
      refine log_lt_log (by positivity) ?_
      have zz : x - v < t * (x * g (x^2))/8 := by
        have := hv.1
        have : e ≤ t * (x * g (x^2))/8 := min_le_right _ _
        linarith
      have gv : g (x^2) ≤ g (v^2) := G.anti (pow_le_pow_left₀ v0.le hv.2.le 2)
      have vh : x/2 ≤ v := by have := hv.1; linarith
      have m : x/2 * g (x^2) ≤ v * g (v^2) := mul_le_mul vh gv gx.le v0.le
      rw [mul_div_assoc', div_lt_iff₀ t0]
      have := mul_le_mul_of_nonneg_right m t0.le
      nlinarith
    have := mono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (show x - e < x by linarith)
    have m := min (x-e) ⟨by linarith, by linarith⟩
    rw [c] at m
    exact absurd this (not_lt.2 m)
  refine ⟨n0, nx, ?_⟩
  have loc : IsLocalMin (fun r => Act g r t x) r := by
    filter_upwards [Ioo_mem_nhds n0 nx] with v hv
    exact min v ⟨hv.1.le, hv.2.le⟩
  have d := loc.hasDerivAt_eq_zero (Act_der G t0 n0 nx)
  have qp : 0 < 2*((x-r)/t) := by
    have := div_pos (sub_pos.2 nx) t0
    linarith
  exact (log_injOn_pos (mem_Ioi.2 (mul_pos n0 (G.pos _))) (mem_Ioi.2 qp) (sub_eq_zero.1 d)).symm

/-- a quadratic majorant for the increments of Fc -/
lemma Fc_quad (G : Cost g) (X : ℝ) {e : ℝ} (e0 : 0 < e) :
    ∃ C, 0 ≤ C ∧ ∀ a ∈ Icc 0 X, ∀ b ∈ Icc 0 X, Fc g a - Fc g b ≤ e + C * (a-b)^2 := by
  have uc := (isCompact_Icc (a := (0:ℝ)) (b := X)).uniformContinuousOn_of_continuous (Fc_cont G).continuousOn
  obtain ⟨d, d0, hd⟩ := Metric.uniformContinuousOn_iff.1 uc e e0
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (Fc_cont G).continuousOn (s := Icc (0:ℝ) X)
  refine ⟨2*|B|/d^2, by positivity, fun a ha b hb => ?_⟩
  by_cases c : |a - b| < d
  · have := hd a ha b hb (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at this
    have : 0 ≤ 2*|B|/d^2 * (a-b)^2 := by positivity
    linarith [le_abs_self (Fc g a - Fc g b)]
  · have d2 : d^2 ≤ (a-b)^2 := by
      have := pow_le_pow_left₀ d0.le (not_lt.1 c) 2
      rwa [sq_abs] at this
    have a1 := hB a ha
    have b1 := hB b hb
    rw [Real.norm_eq_abs] at a1 b1
    have : 2*|B| ≤ 2*|B|/d^2 * (a-b)^2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left d2 (by positivity)
    have := le_abs_self (Fc g a)
    have := neg_abs_le (Fc g b)
    have := le_abs_self B
    linarith

/-- Phi is continuous on [0,T] x [0,X] -/
theorem Phi_cont (G : Cost g) (T : ℝ) {X : ℝ} (X0 : 0 ≤ X) :
    ContinuousOn (fun p : ℝ × ℝ => Phi g p.1 p.2) (Icc 0 T ×ˢ Icc 0 X) := by
  rintro ⟨t1, x1⟩ ⟨ht1, hx1⟩
  rcases ht1.1.eq_or_lt with c | c
  · simp only at c
    subst c
    rw [Metric.continuousWithinAt_iff]
    intro e e0
    obtain ⟨C, C0, hC⟩ := Fc_quad G X (show 0 < e/4 by linarith)
    set K := exp (C*X) with hK
    have Kp : 0 < K := exp_pos _
    obtain ⟨d, d0, hd⟩ := Metric.continuousAt_iff.1 ((Fc_cont G).continuousAt (x := x1)) (e/4) (by linarith)
    refine ⟨Min.min d (e/(2*K)), lt_min d0 (by positivity), fun {p} hp pd => ?_⟩
    obtain ⟨t, x⟩ := p
    obtain ⟨ht, hx⟩ := hp
    simp only at ht hx
    rw [Prod.dist_eq, max_lt_iff] at pd
    simp only at pd ⊢
    have dx : dist x x1 < d := pd.2.trans_le (min_le_left _ _)
    have dt : t < e/(2*K) := by
      have := pd.1.trans_le (min_le_right _ _)
      rw [Real.dist_eq, sub_zero] at this
      exact (le_abs_self _).trans_lt this
    have F := hd dx
    rw [Real.dist_eq] at F ⊢
    have up := Phi_le_Fc G ht.1 hx.1
    have lo : Fc g x - e/4 - t*K/2 ≤ Phi g t x := by
      rcases ht.1.eq_or_lt with c | c
      · simp only [Phi, ← c, le_refl, if_true]
        linarith
      obtain ⟨r, hr, eq, _⟩ := Phi_min G c hx.1
      rw [eq]
      have zX : x - r ≤ X := by have := hx.2; have := hr.1; linarith
      have z0 : 0 ≤ x - r := sub_nonneg.2 hr.2
      have q := conj (div_nonneg z0 c.le) (C*X)
      have m := mul_le_mul_of_nonneg_left q c.le
      have e1 : t * (C*X * ((x-r)/t) - K/2) = C*X*(x-r) - t*K/2 := by field_simp
      rw [← hK, e1] at m
      have h2 := hC x hx r ⟨hr.1, hr.2.trans hx.2⟩
      have h3 : C * (x-r)^2 ≤ C*X*(x-r) := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right zX z0) C0
        nlinarith
      unfold Act
      linarith
    have tK : t*K/2 < e/4 := by
      rw [lt_div_iff₀ (by positivity)] at dt
      linarith
    have e1 : Phi g 0 x1 = Fc g x1 := by simp [Phi]
    rw [e1, abs_lt]
    rw [abs_lt] at F
    constructor <;> linarith [F.1, F.2]
  · simp only at c
    -- continuity for positive times
    set tau := t1/2 with htau
    have tau0 : 0 < tau := by positivity
    have F : Continuous (fun p : (ℝ × ℝ) × ℝ => Fc g (p.2 * max p.1.2 0)
        + (((1-p.2) * max p.1.2 0) * log (2*((1-p.2) * max p.1.2 0))
          - ((1-p.2) * max p.1.2 0) * log (max p.1.1 tau) - (1-p.2) * max p.1.2 0)) := by
      have x : Continuous fun p : (ℝ × ℝ) × ℝ => max p.1.2 0 :=
        (continuous_snd.comp continuous_fst).max continuous_const
      have z : Continuous fun p : (ℝ × ℝ) × ℝ => (1-p.2) * max p.1.2 0 :=
        (continuous_const.sub continuous_snd).mul x
      have h : Continuous fun u : ℝ => u * log (2*u) := by
        have e : (fun u : ℝ => u * log (2*u)) = fun u => (2*u * log (2*u))/2 := by funext u; ring
        rw [e]
        exact (continuous_mul_log.comp (continuous_const.mul continuous_id)).div_const 2
      have lt : Continuous fun p : (ℝ × ℝ) × ℝ => log (max p.1.1 tau) :=
        ((continuous_fst.comp continuous_fst).max continuous_const).log
          fun p => (lt_of_lt_of_le tau0 (le_max_right _ _)).ne'
      exact ((Fc_cont G).comp (continuous_snd.mul x)).add (((h.comp z).sub (z.mul lt)).sub z)
    have cs := (isCompact_Icc (a := (0:ℝ)) (b := 1)).continuous_sInf
      (f := fun (p : ℝ × ℝ) (th : ℝ) => Fc g (th * max p.2 0)
        + (((1-th) * max p.2 0) * log (2*((1-th) * max p.2 0))
          - ((1-th) * max p.2 0) * log (max p.1 tau) - (1-th) * max p.2 0)) F
    refine (cs.continuousWithinAt).congr_of_eventuallyEq ?_ ?_
    swap
    all_goals
      have key : ∀ t x : ℝ, tau ≤ t → 0 ≤ x → Phi g t x = sInf ((fun th => Fc g (th * max x 0)
          + (((1-th) * max x 0) * log (2*((1-th) * max x 0))
            - ((1-th) * max x 0) * log (max t tau) - (1-th) * max x 0)) '' Icc 0 1) := by
        intro t x tt x0
        have t0 : 0 < t := tau0.trans_le tt
        rw [max_eq_left x0, max_eq_left tt]
        unfold Phi
        rw [if_neg (not_le.2 t0)]
        congr 1
        have im : (fun th => th * x) '' Icc 0 1 = Icc 0 x := by
          rcases x0.eq_or_lt with c | c
          · rw [← c]
            simp only [mul_zero, Set.Icc_self]
            exact (Set.nonempty_Icc.2 zero_le_one).image_const 0
          · rw [image_mul_right_Icc zero_le_one x0, zero_mul, one_mul]
        rw [← im, Set.image_image]
        refine Set.image_congr fun th ht => ?_
        have le : th * x ≤ x := by
          have := mul_le_mul_of_nonneg_right ht.2 x0; rwa [one_mul] at this
        rw [Act_eq g t0 le, show x - th * x = (1-th) * x by ring]
    · exact key t1 x1 (by simp only [htau]; linarith) hx1.1
    · have ev : ∀ᶠ p : ℝ × ℝ in 𝓝[Icc 0 T ×ˢ Icc 0 X] (t1, x1), tau ≤ p.1 ∧ 0 ≤ p.2 := by
        have a : ∀ᶠ p : ℝ × ℝ in 𝓝 (t1, x1), tau < p.1 :=
          continuous_fst.continuousAt.eventually (lt_mem_nhds (show tau < t1 by simp only [htau]; linarith))
        filter_upwards [nhdsWithin_le_nhds a, self_mem_nhdsWithin] with p h1 h2
        exact ⟨h1.le, h2.2.1⟩
      filter_upwards [ev] with p hp
      exact key p.1 p.2 hp.1 hp.2

/-! ## 4. Theorem E -/

lemma Zt_anti {v s t : ℝ} (v0 : 0 < v) (s0 : 0 ≤ s) (st : s ≤ t) : Zt v t ≤ Zt v s := by
  unfold Zt
  have := mul_le_mul_of_nonneg_left st v0.le
  have := mul_nonneg v0.le s0
  exact div_le_div_of_nonneg_left v0.le (by linarith) (by linarith)

lemma PhiK_zero_index (g : ℝ → ℝ) (M : ℕ) (t : ℝ) : PhiK g M 0 t = 0 := by simp [PhiK]

/-- Phi_k does not increase in time -/
lemma PhiK_anti (G : Cost g) {M : ℕ} (M0 : 0 < M) (k : ℕ) {t : ℝ} (t0 : 0 ≤ t) : PhiK g M k t ≤ PhiK g M k 0 := by
  cases k with
  | zero => simp [PhiK_zero_index]
  | succ k =>
    have a := anti_from (f := PhiK g M (k+1)) (c := 0) le_rfl t0 (fun t t0 => lemmaH G M0 k t0)
      (fun t t0 => by
        have := mul_pos (sM_pos M0 k) (lam_pos G M k t)
        linarith)
    exact a

/-- lower bound of Phi_k: s ln (s m) - s -/
lemma PhiK_low (G : Cost g) {M : ℕ} (M0 : 0 < M) (k : ℕ) {t T : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) :
    sM M k * log (sM M k) - sM M k + sM M k * log (Zt (g 1) T) ≤ PhiK g M k t := by
  have m0 : 0 < Zt (g 1) T := by
    have := mul_nonneg (G.pos 1).le (t0.trans tT)
    exact div_pos (G.pos 1) (by linarith)
  have le : ∀ n, Zt (g 1) T ≤ lam g M n t := fun n =>
    (Zt_anti (G.pos 1) t0 tT).trans (lam_ge G M n t0)
  induction k with
  | zero => simp [PhiK_zero_index, sM_zero]
  | succ k ih =>
    rw [PhiK_step]
    have sp := sM_pos M0 k
    have h0 := hM_pos M0 k
    have e : sM M (k+1) = sM M k + hM M k := by unfold hM; ring
    have a : sM M (k+1) * log (sM M (k+1)) - sM M k * log (sM M k) - hM M k ≤ hM M k * log (sM M (k+1)) := by
      rcases (sM_nonneg M k).eq_or_lt with c | c
      · rw [← c] at e ⊢
        rw [zero_add] at e
        rw [e]; simp; linarith
      have h := log_le_sub_one_of_pos (div_pos sp c)
      rw [log_div sp.ne' c.ne'] at h
      have := mul_le_mul_of_nonneg_left h c.le
      have q : sM M k * (sM M (k+1) / sM M k - 1) = hM M k := by
        rw [e]; field_simp; ring
      rw [q] at this
      have e2 : sM M (k+1) * log (sM M (k+1)) = (sM M k + hM M k) * log (sM M (k+1)) := by rw [← e]
      rw [e2]
      nlinarith
    have b : hM M k * log (Zt (g 1) T) ≤ hM M k * log (lam g M k t) :=
      mul_le_mul_of_nonneg_left (log_le_log m0 (le k)) h0.le
    rw [log_mul sp.ne' (lam_pos G M k t).ne', mul_add]
    have e3 : sM M (k+1) * log (Zt (g 1) T) = sM M k * log (Zt (g 1) T) + hM M k * log (Zt (g 1) T) := by
      rw [e]; ring
    linarith

/-- |s_k - sqrt(k/M)| <= 1/(4 sqrt M) (Wallis) -/
lemma cc_wallis (n : ℕ) : cc n ^2 * (2*n+1) * Real.Wallis.W n = 1 := by
  induction n with
  | zero => simp [cc, Real.Wallis.W]
  | succ n ih =>
    rw [Real.Wallis.W_succ]
    have a : (2*(n:ℝ)+1) ≠ 0 := by positivity
    have b : (2*(n:ℝ)+2) ≠ 0 := by positivity
    have c : (2*(n:ℝ)+3) ≠ 0 := by positivity
    conv_rhs => rw [← ih]
    simp only [cc]; push_cast
    have d : 2*((n:ℝ)+1)+1 = 2*n+3 := by ring
    rw [d]; field_simp

lemma sM_sqrt {M : ℕ} (M0 : 0 < M) (k : ℕ) :
    sM M k ≤ sqrt (k/M) ∧ sqrt (k/M) - 1/(4 * sqrt M) ≤ sM M k := by
  have Mr : (0:ℝ) < M := by exact_mod_cast M0
  have sM0 : 0 < sqrt M := sqrt_pos.2 Mr
  set a : ℝ := k * cc k * sqrt π with ha
  have e : sM M k = a / sqrt M := by
    unfold sM; rw [sqrt_div pi_pos.le, ha]; ring
  have e' : sqrt (k/M) = sqrt k / sqrt M := sqrt_div (Nat.cast_nonneg _) _
  have a0 : 0 ≤ a := by
    have := (cc_pos k).le
    have := sqrt_nonneg π
    positivity
  have W0 : 0 < Real.Wallis.W k := Real.Wallis.W_pos k
  have k1 : (0:ℝ) < 2*k+1 := by positivity
  have a2 : a^2 * ((2*k+1) * Real.Wallis.W k) = (k:ℝ)^2 * π := by
    have w := cc_wallis k
    have : a^2 = (k:ℝ)^2 * cc k^2 * π := by rw [ha, mul_pow, mul_pow, sq_sqrt pi_pos.le]
    rw [this]; linear_combination (k:ℝ)^2 * π * w
  have up : a^2 ≤ k := by
    have l := Real.Wallis.le_W k
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at l
    have m := mul_le_mul_of_nonneg_left l (show 0 ≤ a^2 * (2*(k:ℝ)+1) by positivity)
    have : a^2 * π * (2*k+1)^2 ≤ (k:ℝ) * π * (2*k+1)^2 := by
      have e1 : a^2 * (2*(k:ℝ)+1) * (Real.Wallis.W k * (2*k+2)) = (k:ℝ)^2 * π * (2*k+2) := by
        linear_combination (2*(k:ℝ)+2) * a2
      have e2 : (k:ℝ)^2 * π * (2*k+2) * 2 ≤ (k:ℝ) * π * (2*k+1)^2 := by
        have : (0:ℝ) ≤ k * π := mul_nonneg (Nat.cast_nonneg _) pi_pos.le
        nlinarith
      nlinarith
    have p : 0 < π * (2*(k:ℝ)+1)^2 := mul_pos pi_pos (by positivity)
    exact le_of_mul_le_mul_right (by linarith : a^2 * (π * (2*(k:ℝ)+1)^2) ≤ k * (π * (2*(k:ℝ)+1)^2)) p
  have low : 2*(k:ℝ)^2 ≤ a^2 * (2*k+1) := by
    have u := Real.Wallis.W_le k
    have m := mul_le_mul_of_nonneg_left u (show 0 ≤ a^2 * (2*(k:ℝ)+1) by positivity)
    have : (k:ℝ)^2 * π ≤ a^2 * (2*k+1) * (π/2) := by
      have : a^2 * (2*(k:ℝ)+1) * Real.Wallis.W k = (k:ℝ)^2 * π := by linear_combination a2
      linarith
    exact le_of_mul_le_mul_right (by linarith : 2*(k:ℝ)^2 * π ≤ a^2 * (2*k+1) * π) pi_pos
  have h1 : a ≤ sqrt k := (le_sqrt a0 (Nat.cast_nonneg _)).2 up
  have h2 : sqrt k - 1/4 ≤ a := by
    rcases Nat.eq_zero_or_pos k with c | c
    · rw [c]; simp [ha, c]
    have kr : (1:ℝ) ≤ k := by exact_mod_cast c
    have s1 : 1 ≤ sqrt k := by rw [← sqrt_one]; exact sqrt_le_sqrt kr
    have s2 : sqrt k^2 = k := sq_sqrt (Nat.cast_nonneg _)
    have : (sqrt k - 1/4)^2 ≤ a^2 := by
      have t : (sqrt k - 1/4)^2 * (2*k+1) ≤ 2*(k:ℝ)^2 := by
        set w := sqrt k with hw
        rw [← s2]
        rcases le_or_gt w (6/5) with h | h
        · nlinarith [mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 h), sq_nonneg (w-1), sq_nonneg w]
        · nlinarith [mul_nonneg (sub_nonneg.2 h.le) (sq_nonneg w), sq_nonneg (w-1), sq_nonneg w]
      exact le_of_mul_le_mul_right (t.trans low) k1
    have p : 0 ≤ sqrt k - 1/4 := by linarith
    exact (pow_le_pow_iff_left₀ p a0 two_ne_zero).1 this
  rw [e, e']
  refine ⟨div_le_div_of_nonneg_right h1 sM0.le, ?_⟩
  have : sqrt k / sqrt M - 1/(4 * sqrt M) = (sqrt k - 1/4)/sqrt M := by field_simp
  rw [this]
  exact div_le_div_of_nonneg_right h2 sM0.le

lemma h0_small {e : ℝ} (e0 : 0 < e) : ∀ᶠ M : ℕ in Filter.atTop, hM M 0 < e := by
  have a : Filter.Tendsto (fun M : ℕ => sqrt (π/M)/2) Filter.atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat π).sqrt.div_const 2
    simpa using this
  filter_upwards [a.eventually (gt_mem_nhds e0)] with M hM'
  rw [hM_eq]
  simpa [cc] using hM'

/-- the data: Phi_k(0) is close to Fc(s_k) -/
lemma data (G : Cost g) (S : ℝ) (S0 : 0 ≤ S) {e : ℝ} (e0 : 0 < e) :
    ∀ᶠ M : ℕ in Filter.atTop, ∀ k, sM M k ≤ S → |PhiK g M k 0 - Fc g (sM M k)| ≤ e := by
  set e1 := e/(2*(S+1)) with he1
  have e10 : 0 < e1 := by positivity
  have lc : ContinuousOn (fun y => log (g y)) (Icc 0 ((S+1)^2)) :=
    (G.cont.log fun y => (G.pos y).ne').continuousOn
  obtain ⟨d, d0, hd⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous lc) e1 e10
  have small : ∀ᶠ M : ℕ in Filter.atTop, 1/(M:ℝ) < d ∧ (S+1)/(2 * sqrt M) < d := by
    have a : Filter.Tendsto (fun M : ℕ => 1/(M:ℝ)) Filter.atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 1
    have b : Filter.Tendsto (fun M : ℕ => (S+1)/(2 * sqrt M)) Filter.atTop (𝓝 0) := by
      have s : Filter.Tendsto (fun M : ℕ => sqrt M) Filter.atTop Filter.atTop :=
        tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      exact Filter.Tendsto.div_atTop tendsto_const_nhds (s.const_mul_atTop two_pos)
    filter_upwards [a.eventually (gt_mem_nhds d0), b.eventually (gt_mem_nhds d0)] with M x y
    exact ⟨x, y⟩
  filter_upwards [small, h0_small (show 0 < e/6 by linarith), Filter.eventually_ge_atTop 1] with M sm h0 M1
  intro k kS
  have M0 : 0 < M := by omega
  have Mr : (1:ℝ) ≤ M := by exact_mod_cast M1
  have sq1 : 1 ≤ sqrt M := by rw [← sqrt_one]; exact sqrt_le_sqrt Mr
  have split : ∀ j, j ≤ k → |PhiK g M j 0 - Fc g (sM M j)|
      ≤ 3 * hM M 0 - 2 * hM M j * (if 0 < j then 1 else 0) - (if j = 0 then 3 * hM M 0 else 0) + e1 * sM M j := by
    intro j
    induction j with
    | zero => intro _; simp [PhiK_zero_index, sM_zero, Fc_zero]
    | succ j ih =>
      intro jk
      have i := ih (by omega)
      have sp := sM_pos M0 j
      have h0j := hM_pos M0 j
      have sj0 := sM_nonneg M j
      have es : sM M (j+1) = sM M j + hM M j := by unfold hM; ring
      have le : sM M j ≤ sM M (j+1) := by linarith
      have sS : sM M (j+1) ≤ S := (sM_mono M0 jk).trans kS
      -- the logarithm part
      have I1 : ∫ v in (sM M j)..(sM M (j+1)), log v
          = sM M (j+1) * log (sM M (j+1)) - sM M j * log (sM M j) - hM M j := by
        rw [integral_log, es]; ring
      have F : Fc g (sM M (j+1)) - Fc g (sM M j)
          = (∫ v in (sM M j)..(sM M (j+1)), log v) + ∫ v in (sM M j)..(sM M (j+1)), log (g (v^2)) := by
        unfold Fc
        rw [I1, ← intervalIntegral.integral_add_adjacent_intervals
          ((lg_cont G).intervalIntegrable 0 (sM M j)) ((lg_cont G).intervalIntegrable _ (sM M (j+1)))]
        have : hM M j = sM M (j+1) - sM M j := rfl
        rw [this]; ring
      have D : PhiK g M (j+1) 0 = PhiK g M j 0 + hM M j * log (sM M (j+1)) + hM M j * log (g ((j:ℝ)/M)) := by
        rw [PhiK_step, log_mul sp.ne' (lam_pos G M j 0).ne', mul_add, (lam_sol G M).init]; ring
      set A := hM M j * log (sM M (j+1)) - ∫ v in (sM M j)..(sM M (j+1)), log v with hA
      set B := hM M j * log (g ((j:ℝ)/M)) - ∫ v in (sM M j)..(sM M (j+1)), log (g (v^2)) with hB
      have dec : PhiK g M (j+1) 0 - Fc g (sM M (j+1)) = (PhiK g M j 0 - Fc g (sM M j)) + A + B := by
        rw [D, hA, hB]; linarith
      -- A
      have Ab : 0 ≤ A ∧ A ≤ (if j = 0 then hM M 0 else 2 * (hM M j - hM M (j+1))) := by
        rcases Nat.eq_zero_or_pos j with c | c
        · rw [if_pos c]
          have z : sM M j = 0 := by rw [c]; exact sM_zero M
          have e2 : sM M (j+1) = hM M 0 := by rw [es, z, zero_add, c]
          have : A = hM M 0 := by
            rw [hA, I1, z, e2, c]; ring
          exact ⟨by rw [this]; exact (hM_pos M0 0).le, this.le⟩
        · rw [if_neg (by omega)]
          have spj : 0 < sM M j := by
            have := sM_pos M0 (j-1)
            rwa [show j-1+1 = j by omega] at this
          have lg := log_le_sub_one_of_pos (div_pos sp spj)
          rw [log_div sp.ne' spj.ne'] at lg
          have m := mul_le_mul_of_nonneg_left lg spj.le
          have q : sM M j * (sM M (j+1) / sM M j - 1) = hM M j := by rw [es]; field_simp; ring
          rw [q] at m
          have mono : log (sM M j) ≤ log (sM M (j+1)) := log_le_log spj le
          have eA : A = hM M j - sM M j * (log (sM M (j+1)) - log (sM M j)) := by
            have e3 : sM M (j+1) * log (sM M (j+1)) = (sM M j + hM M j) * log (sM M (j+1)) := by rw [← es]
            rw [hA, I1, e3]; ring
          refine ⟨by rw [eA]; linarith, ?_⟩
          have lg2 := one_sub_inv_le_log_of_pos (div_pos sp spj)
          rw [log_div sp.ne' spj.ne', inv_div] at lg2
          have m2 := mul_le_mul_of_nonneg_left lg2 spj.le
          have q2 : sM M j * (1 - sM M j / sM M (j+1)) = hM M j * sM M j / sM M (j+1) := by
            rw [show hM M j = sM M (j+1) - sM M j from rfl]; field_simp
          rw [q2] at m2
          have b1 : A ≤ hM M j - hM M j * sM M j / sM M (j+1) := by rw [eA]; linarith
          have b2 : hM M j - hM M j * sM M j / sM M (j+1) = hM M j * (hM M j / sM M (j+1)) := by
            rw [show hM M j = sM M (j+1) - sM M j from rfl]; field_simp
          have b3 : hM M j / sM M (j+1) = 1/(2*j+1) := by
            rw [sM_succ]; have := h0j.ne'; field_simp
          have jr : (1:ℝ) ≤ j := by exact_mod_cast c
          have b4 : hM M j * (1/(2*(j:ℝ)+1)) ≤ 2 * (hM M j / (2*j+2)) := by
            have : 1/(2*(j:ℝ)+1) ≤ 2/(2*j+2) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
            have := mul_le_mul_of_nonneg_left this h0j.le
            exact this.trans_eq (by ring)
          rw [hM_diff] at b4
          rw [b2, b3] at b1
          exact b1.trans b4
      -- B
      have Bb : |B| ≤ e1 * hM M j := by
        have cst : ∫ _ in (sM M j)..(sM M (j+1)), log (g ((j:ℝ)/M)) = hM M j * log (g ((j:ℝ)/M)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; rfl
        rw [hB, ← cst, ← intervalIntegral.integral_sub intervalIntegrable_const ((lg_cont G).intervalIntegrable _ _)]
        have bnd : ∀ v ∈ uIoc (sM M j) (sM M (j+1)), ‖log (g ((j:ℝ)/M)) - log (g (v^2))‖ ≤ e1 := by
          intro v hv
          rw [uIoc_of_le le] at hv
          have v0 : 0 ≤ v := sj0.trans hv.1.le
          have vS : v ≤ S := hv.2.trans sS
          have s1 := (sM_sqrt M0 (j+1)).1
          have s2 := (sM_sqrt M0 j).2
          have w1 : v^2 ≤ ((j+1 : ℕ):ℝ)/M := by
            have := pow_le_pow_left₀ v0 (hv.2.trans s1) 2
            rwa [sq_sqrt (by positivity)] at this
          set w := sqrt ((j:ℝ)/M) with hw
          have w0 : 0 ≤ w := sqrt_nonneg _
          have w2 : w^2 = (j:ℝ)/M := sq_sqrt (by positivity)
          set u := 1/(4 * sqrt M) with hu
          have u0 : 0 ≤ u := by positivity
          have u4 : u ≤ 1/4 := by
            rw [hu]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
          have wS : w ≤ S + 1/4 := by
            have := s2.trans (le.trans sS)
            linarith
          have w3 : (j:ℝ)/M - v^2 ≤ 2*w*u := by
            have l : w - u ≤ v := s2.trans hv.1.le
            rw [← w2]
            rcases le_total u w with c | c
            · have := pow_le_pow_left₀ (sub_nonneg.2 c) l 2
              nlinarith
            · have := mul_le_mul_of_nonneg_left c w0
              nlinarith
          have wu : 2*w*u ≤ (S+1)/(2 * sqrt M) := by
            have e4 : 2*w*u = w/(2 * sqrt M) := by rw [hu]; field_simp; ring
            rw [e4]
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          have dist_lt : |(j:ℝ)/M - v^2| < d := by
            rw [abs_lt]
            have : ((j+1 : ℕ):ℝ)/M = (j:ℝ)/M + 1/M := by push_cast; ring
            constructor <;> linarith [sm.1, sm.2]
          have mem1 : v^2 ∈ Set.Icc 0 ((S+1)^2) := ⟨sq_nonneg _, pow_le_pow_left₀ v0 (by linarith) 2⟩
          have mem2 : (j:ℝ)/M ∈ Set.Icc 0 ((S+1)^2) := by
            refine ⟨by positivity, ?_⟩
            rw [← w2]; exact pow_le_pow_left₀ w0 (by linarith) 2
          have := hd _ mem2 _ mem1 (by rwa [Real.dist_eq])
          rw [Real.dist_eq] at this
          rw [Real.norm_eq_abs]
          exact this.le
        have := intervalIntegral.norm_integral_le_of_norm_le_const bnd
        rw [Real.norm_eq_abs] at this
        refine this.trans_eq ?_
        rw [abs_of_nonneg (sub_nonneg.2 le)]; rfl
      have eS : e1 * sM M (j+1) = e1 * sM M j + e1 * hM M j := by rw [es]; ring
      rw [dec, if_pos (Nat.succ_pos j), if_neg (Nat.succ_ne_zero j), eS]
      have tri := abs_add_le (PhiK g M j 0 - Fc g (sM M j) + A) B
      have tri2 := abs_add_le (PhiK g M j 0 - Fc g (sM M j)) A
      rw [abs_of_nonneg Ab.1] at tri2
      rcases Nat.eq_zero_or_pos j with c | c
      · have A2 := Ab.2
        rw [if_pos c] at A2
        rw [if_neg (by omega), if_pos c] at i
        have h1 : hM M (j+1) ≤ hM M 0 := hM_anti M (Nat.zero_le _)
        have h2 : hM M j = hM M 0 := by rw [c]
        have h3 := (hM_pos M0 0).le
        linarith
      · have A2 := Ab.2
        rw [if_neg (show j ≠ 0 by omega)] at A2
        rw [if_pos c, if_neg (show j ≠ 0 by omega)] at i
        linarith
  have s := split k le_rfl
  have h3 := (hM_pos M0 0).le
  have hk := (hM_pos M0 k).le
  have es : e1 * sM M k ≤ e/2 := by
    have : e1 * (S+1) = e/2 := by rw [he1]; field_simp
    have := mul_le_mul_of_nonneg_left (show sM M k ≤ S+1 by linarith) e10.le
    linarith
  rcases Nat.eq_zero_or_pos k with c | c
  · rw [c]; simp [PhiK_zero_index, sM_zero, Fc_zero]; linarith
  · rw [if_pos c, if_neg (by omega)] at s
    linarith

/-- s ln s - s + s m is small or bounded below -/
lemma slog_low (a : ℝ) {e : ℝ} (e0 : 0 < e) (S : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ Icc 0 S, -e ≤ s * log s - s + s * a + C * s^2 := by
  set f : ℝ → ℝ := fun s => s * log s - s + s * a with hf
  have fc : Continuous f := (continuous_mul_log.sub continuous_id).add (continuous_id.mul continuous_const)
  obtain ⟨d, d0, hd⟩ := Metric.continuousAt_iff.1 (fc.continuousAt (x := 0)) e e0
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn fc.continuousOn (s := Icc (0:ℝ) S)
  refine ⟨|B|/d^2, by positivity, fun s hs => ?_⟩
  change -e ≤ f s + |B|/d^2 * s^2
  by_cases c : s < d
  · have := hd (show dist s 0 < d by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hs.1])
    have f0 : f 0 = 0 := by simp [hf]
    rw [f0, Real.dist_eq, sub_zero] at this
    have : 0 ≤ |B|/d^2 * s^2 := by positivity
    linarith [neg_abs_le (f s)]
  · have h := hB s hs
    rw [Real.norm_eq_abs] at h
    have : |B| ≤ |B|/d^2 * s^2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d0.le (not_lt.1 c) 2) (abs_nonneg _)
    have := neg_abs_le (f s)
    have := le_abs_self B
    linarith

/-- dynamic programming, the easy inequality: it holds for every speed q -/
lemma dpp (G : Cost g) {t1 t x q : ℝ} (t10 : 0 < t1) (tt : t1 < t) (q0 : 0 < q) (y0 : 0 ≤ x - (t-t1)*q) :
    Phi g t x ≤ Phi g t1 (x - (t-t1)*q) + (t-t1) * Lq q := by
  have t0 : 0 < t := t10.trans tt
  have hq : 0 < (t-t1)*q := mul_pos (sub_pos.2 tt) q0
  obtain ⟨r, hr, eq, _⟩ := Phi_min G t10 y0
  have rx : r ≤ x := by have := hr.2; linarith
  refine (Phi_le G t0 ⟨hr.1, rx⟩).trans ?_
  rw [eq]
  unfold Act
  set z := x - r with hz
  set z1 := x - (t-t1)*q - r with hz1
  have z10 : 0 ≤ z1 := sub_nonneg.2 hr.2
  have zz : z = z1 + (t-t1)*q := by rw [hz, hz1]; ring
  have zp : 0 < z := by rw [zz]; linarith
  set a := log (2*(z/t)) with ha
  have ea : exp a = 2*(z/t) := exp_log (by positivity)
  have l : t * Lq (z/t) = a*z - t * exp a/2 := by
    unfold Lq
    rw [← ha, ea]
    have := t0.ne'
    field_simp
  have c1 := mul_le_mul_of_nonneg_left (conj (div_nonneg z10 t10.le) a) t10.le
  have c2 := mul_le_mul_of_nonneg_left (conj q0.le a) (sub_pos.2 tt).le
  have e1 : t1 * (a * (z1/t1) - exp a/2) = a*z1 - t1 * exp a/2 := by
    have := t10.ne'
    field_simp
  rw [e1] at c1
  have e2 : a*z - t * exp a/2 = (a*z1 - t1 * exp a/2) + (t-t1) * (a*q - exp a/2) := by rw [zz]; ring
  linarith

/-- **Theorem E, lower bound** -/
theorem lowerE (G : Cost g) {S T e : ℝ} (S0 : 0 ≤ S) (T0 : 0 ≤ T) (e0 : 0 < e) :
    ∀ᶠ M : ℕ in Filter.atTop, ∀ k, sM M k ≤ S → ∀ t ∈ Icc 0 T, Phi g t (sM M k) - e ≤ PhiK g M k t := by
  set eta := e/4 with heta
  have eta0 : 0 < eta := by positivity
  set X := S + 1 with hX
  have X0 : 0 ≤ X := by linarith
  set m1 := Zt (g 1) T with hm1
  have m10 : 0 < m1 := by
    have := mul_nonneg (G.pos 1).le T0
    exact div_pos (G.pos 1) (by linarith)
  -- the penalisation constant
  obtain ⟨C1, C10, h1⟩ := Fc_quad G X eta0
  obtain ⟨C2, C20, h2⟩ := slog_low (log m1) eta0 S
  obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show Continuous (fun s : ℝ => s * log s - s + s * log m1) from
      (continuous_mul_log.sub continuous_id).add (continuous_id.mul continuous_const)).continuousOn
    (s := Icc (0:ℝ) S)
  obtain ⟨B2, hB2⟩ := isCompact_Icc.exists_bound_of_continuousOn (Fc_cont G).continuousOn (s := Icc (0:ℝ) X)
  set C := C1 + C2 + |B1| + |B2| with hC
  have C0 : 0 ≤ C := by positivity
  set delta := eta/(T+1) with hdelta
  have delta0 : 0 < delta := by positivity
  set Q := exp (2*C*X) / 2 with hQ
  have Q0 : 0 ≤ Q := by positivity
  have small : ∀ᶠ M : ℕ in Filter.atTop, Q * (exp (C * hM M 0) - 1) < delta := by
    have a : Filter.Tendsto (fun M : ℕ => hM M 0) Filter.atTop (𝓝 0) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat π).sqrt.div_const 2
      rw [sqrt_zero, zero_div] at this
      refine this.congr fun M => ?_
      rw [hM_eq]; simp [cc]
    have b : Filter.Tendsto (fun M : ℕ => Q * (exp (C * hM M 0) - 1)) Filter.atTop (𝓝 0) := by
      have := (((a.const_mul C).rexp).sub_const 1).const_mul Q
      simpa using this
    exact b.eventually (gt_mem_nhds delta0)
  filter_upwards [data G S S0 eta0, small, Filter.eventually_ge_atTop 1] with M dat sm Mge
  intro k kS t ht
  have M0 : 0 < M := by omega
  have jS : ∀ j ∈ range (k+1), sM M j ≤ S := fun j hj =>
    (sM_mono M0 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).trans kS
  set W : ℕ → ℝ × ℝ → ℝ := fun j p => PhiK g M j p.1 - Phi g p.1 p.2 + C * (p.2 - sM M j)^2 + delta * p.1 with hW
  set D : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc 0 X with hD
  have Dc : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have Dne : D.Nonempty := ⟨(0,0), ⟨le_rfl, T0⟩, ⟨le_rfl, X0⟩⟩
  have Wc : ∀ j, ContinuousOn (W j) D := by
    intro j
    have pc : ContinuousOn (fun p : ℝ × ℝ => PhiK g M j p.1) D := by
      have c0 : ContinuousOn (PhiK g M j) (Ici 0) := by
        cases j with
        | zero =>
          have : PhiK g M 0 = fun _ => 0 := funext (PhiK_zero_index g M)
          rw [this]; exact continuousOn_const
        | succ j => exact fun u hu => (lemmaH G M0 j hu).continuousWithinAt
      exact c0.comp continuous_fst.continuousOn fun p hp => hp.1.1
    exact ((pc.sub (Phi_cont G T X0)).add
      (continuousOn_const.mul ((continuous_snd.continuousOn.sub continuousOn_const).pow 2))).add
      (continuousOn_const.mul continuous_fst.continuousOn)
  have mins : ∀ j, ∃ p ∈ D, IsMinOn (W j) D p := fun j => Dc.exists_isMinOn Dne (Wc j)
  choose pm pmD pmin using mins
  obtain ⟨j, hj, jmin⟩ := exists_min_image (range (k+1)) (fun j => W j (pm j)) ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
  have glob : ∀ i ∈ range (k+1), ∀ p ∈ D, W j (pm j) ≤ W i p := fun i hi p hp =>
    (jmin i hi).trans (pmin i hp)
  set tm := (pm j).1 with htm
  set xm := (pm j).2 with hxm
  have tmI : tm ∈ Icc 0 T := (pmD j).1
  have xmI : xm ∈ Icc 0 X := (pmD j).2
  have sjS := jS j hj
  have sj0 := sM_nonneg M j
  have Wm : W j (pm j) = PhiK g M j tm - Phi g tm xm + C * (xm - sM M j)^2 + delta * tm := rfl
  have key : -(2*eta) ≤ W j (pm j) := by
    have dt0 : 0 ≤ delta * tm := mul_nonneg delta0.le tmI.1
    have pen : 0 ≤ C * (xm - sM M j)^2 := mul_nonneg C0 (sq_nonneg _)
    have up := Phi_le_Fc G tmI.1 xmI.1
    have low := PhiK_low G M0 j tmI.1 tmI.2
    rw [← hm1] at low
    by_cases t0 : tm = 0
    · have d := dat j sjS
      rw [abs_le] at d
      have q := h1 xm xmI (sM M j) ⟨sj0, by linarith⟩
      have cc1 : C1 * (xm - sM M j)^2 ≤ C * (xm - sM M j)^2 :=
        mul_le_mul_of_nonneg_right (by rw [hC]; linarith [abs_nonneg B1, abs_nonneg B2]) (sq_nonneg _)
      have e1 : Phi g tm xm = Fc g xm := by rw [t0]; simp [Phi]
      rw [Wm, t0]
      rw [t0] at e1
      rw [e1]
      linarith [d.1]
    have tp : 0 < tm := lt_of_le_of_ne tmI.1 (Ne.symm t0)
    by_cases j0 : j = 0
    · have z : sM M j = 0 := by rw [j0]; exact sM_zero M
      have pz : PhiK g M j tm = 0 := by rw [j0]; exact PhiK_zero_index _ _ _
      have q := h1 xm xmI 0 ⟨le_rfl, X0⟩
      rw [Fc_zero, sub_zero, sub_zero] at q
      have cc1 : C1 * xm^2 ≤ C * xm^2 :=
        mul_le_mul_of_nonneg_right (by rw [hC]; linarith [abs_nonneg B1, abs_nonneg B2]) (sq_nonneg _)
      rw [Wm, z, pz, sub_zero]
      linarith
    by_cases x0 : xm = 0
    · have e1 : Phi g tm xm = 0 := by
        rw [x0]
        obtain ⟨r, hr, eq, _⟩ := Phi_min G tp le_rfl
        have r0 : r = 0 := le_antisymm hr.2 hr.1
        rw [eq, r0]; simp [Act, Lq, Fc_zero]
      have q := h2 (sM M j) ⟨sj0, sjS⟩
      have cc1 : C2 * (sM M j)^2 ≤ C * (sM M j)^2 :=
        mul_le_mul_of_nonneg_right (by rw [hC]; linarith [abs_nonneg B1, abs_nonneg B2]) (sq_nonneg _)
      have e2 : (xm - sM M j)^2 = (sM M j)^2 := by rw [x0]; ring
      rw [Wm, e1, e2]
      linarith
    have xp : 0 < xm := lt_of_le_of_ne xmI.1 (Ne.symm x0)
    by_cases xX : xm = X
    · have b1 := hB1 (sM M j) ⟨sj0, sjS⟩
      have b2 := hB2 xm xmI
      rw [Real.norm_eq_abs] at b1 b2
      have d1 : 1 ≤ (xm - sM M j)^2 := by
        have : 1 ≤ xm - sM M j := by rw [xX, hX]; linarith
        exact one_le_pow₀ this
      have cc1 : |B1| + |B2| ≤ C * (xm - sM M j)^2 := by
        have : |B1| + |B2| ≤ C := by rw [hC]; linarith
        refine this.trans ?_
        exact le_mul_of_one_le_right C0 d1
      rw [Wm]
      linarith [neg_abs_le (sM M j * log (sM M j) - sM M j + sM M j * log m1), le_abs_self B1,
        le_abs_self (Fc g xm), le_abs_self B2]
    -- an interior minimum is impossible
    exfalso
    obtain ⟨i, rfl⟩ : ∃ i, j = i+1 := ⟨j-1, by omega⟩
    set pp := 2*C*(xm - sM M (i+1)) with hpp
    set q := exp pp / 2 with hq
    have qp : 0 < q := by positivity
    have qQ : q ≤ Q := by
      have : pp ≤ 2*C*X := by
        rw [hpp]
        exact mul_le_mul_of_nonneg_left (by linarith [xmI.2]) (by linarith)
      exact div_le_div_of_nonneg_right (exp_le_exp.2 this) two_pos.le
    have xcond : log (2*q) = pp := by
      rw [show 2*q = exp pp by rw [hq]; ring, log_exp]
    have low1 : ∀ i' ∈ range (k+1), ∀ u x, u ∈ Set.Icc 0 T → x ∈ Set.Icc 0 X →
        W (i+1) (pm (i+1)) ≤ PhiK g M i' u - Phi g u x + C * (x - sM M i')^2 + delta * u := by
      intro i' hi u x hu hx'
      exact glob i' hi (u, x) ⟨hu, hx'⟩
    have val : W (i+1) (pm (i+1)) = PhiK g M (i+1) tm - Phi g tm xm + C * (xm - sM M (i+1))^2 + delta * tm := Wm
    have dPhi := lemmaH G M0 i tmI.1
    have tcond : -(sM M (i+1) * lam g M i tm)/2 + q + delta ≤ 0 := by
      set F : ℝ → ℝ := fun u => PhiK g M (i+1) u + C * (xm - (tm-u)*q - sM M (i+1))^2 + delta * u
        + (tm-u) * Lq q with hF
      have Fd : HasDerivWithinAt F (-(sM M (i+1) * lam g M i tm)/2 + pp*q + delta - Lq q) (Set.Icc 0 tm) tm := by
        have a : HasDerivWithinAt (PhiK g M (i+1)) (-(sM M (i+1) * lam g M i tm)/2) (Set.Icc 0 tm) tm :=
          dPhi.mono fun u hu => hu.1
        have l : HasDerivAt (fun u => xm - (tm-u)*q - sM M (i+1)) q tm := by
          have := ((((hasDerivAt_id tm).const_sub tm).mul_const q).const_sub xm).sub_const (sM M (i+1))
          refine this.congr_deriv ?_
          ring
        have b := (l.pow 2).const_mul C
        have c := (hasDerivAt_id tm).const_mul delta
        have d := ((hasDerivAt_id tm).const_sub tm).mul_const (Lq q)
        refine (((a.add b.hasDerivWithinAt).add c.hasDerivWithinAt).add d.hasDerivWithinAt).congr_deriv ?_
        rw [hpp]
        simp only [Nat.cast_ofNat, show (2:ℕ)-1 = 1 from rfl, pow_one, sub_self, zero_mul, sub_zero]
        ring
      have le : ∀ᶠ u in 𝓝[<] tm, F tm ≤ F u := by
        have near : ∀ᶠ u in 𝓝 tm, 0 < xm - (tm-u)*q := by
          have c : Continuous fun u => xm - (tm-u)*q :=
            continuous_const.sub ((continuous_const.sub continuous_id).mul continuous_const)
          exact c.continuousAt.eventually (lt_mem_nhds (by simpa using xp))
        filter_upwards [Ioo_mem_nhdsLT tp, nhdsWithin_le_nhds near] with u hu y0
        have yX : xm - (tm-u)*q ∈ Set.Icc 0 X := by
          have := mul_nonneg (sub_nonneg.2 hu.2.le) qp.le
          exact ⟨y0.le, by linarith [xmI.2]⟩
        have a := low1 (i+1) hj u (xm - (tm-u)*q) ⟨hu.1.le, hu.2.le.trans tmI.2⟩ yX
        rw [val] at a
        have b := dpp G hu.1 hu.2 qp y0.le
        simp only [hF, sub_self, zero_mul, sub_zero, add_zero]
        linarith
      have sl := (hasDerivWithinAt_iff_tendsto_slope.1
        (Fd.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE tp) : HasDerivWithinAt F _ (Iic tm) tm))
      rw [Iic_diff_right] at sl
      have : -(sM M (i+1) * lam g M i tm)/2 + pp*q + delta - Lq q ≤ 0 := by
        refine le_of_tendsto sl ?_
        filter_upwards [le, self_mem_nhdsWithin] with u h1' h2'
        rw [slope_def_field]
        exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h1') (sub_nonpos.2 (le_of_lt h2'))
      have e : pp*q - Lq q = q := by unfold Lq; rw [xcond]; ring
      linarith
    -- the neighbour
    have ncond : (PhiK g M (i+1) tm - PhiK g M i tm) / hM M i ≤ log (2*q) + C * hM M i := by
      have a := low1 i (Finset.mem_range.2 (by have := Finset.mem_range.1 hj; omega)) tm xm tmI xmI
      rw [val] at a
      have e1 : sM M (i+1) = sM M i + hM M i := by unfold hM; ring
      rw [div_le_iff₀ (hM_pos M0 i), xcond]
      have e2 : C * (xm - sM M i)^2 - C * (xm - sM M (i+1))^2
          = (pp + C * hM M i) * hM M i := by rw [hpp, e1]; ring
      linarith
    have E := exp_le_exp.2 ncond
    rw [lemmaH_exp G M0, exp_add, exp_log (by positivity : (0:ℝ) < 2*q)] at E
    have h0 : exp (C * hM M i) ≤ exp (C * hM M 0) :=
      exp_le_exp.2 (mul_le_mul_of_nonneg_left (hM_anti M (Nat.zero_le i)) C0)
    have one : 1 ≤ exp (C * hM M 0) := one_le_exp (mul_nonneg C0 (hM_pos M0 0).le)
    have a := E.trans (mul_le_mul_of_nonneg_left h0 (by positivity : (0:ℝ) ≤ 2*q))
    have b : delta ≤ q * (exp (C * hM M 0) - 1) := by nlinarith
    have c := b.trans (mul_le_mul_of_nonneg_right qQ (by linarith))
    linarith
  have at_t := glob k (Finset.mem_range.2 (Nat.lt_succ_self _)) (t, sM M k) ⟨ht, ⟨sM_nonneg M k, by linarith⟩⟩
  have e1 : W k (t, sM M k) = PhiK g M k t - Phi g t (sM M k) + delta * t := by
    simp only [hW, sub_self]; ring
  have dt : delta * t ≤ eta := by
    have : delta * (T+1) = eta := by rw [hdelta]; field_simp
    have := mul_le_mul_of_nonneg_left (show t ≤ T+1 by linarith [ht.2]) delta0.le
    linarith
  rw [e1] at at_t
  linarith

lemma pos_on {f f' : ℝ → ℝ} {S c : ℝ} (d : ∀ u ∈ Icc 0 S, HasDerivWithinAt f (f' u) (Icc 0 S) u)
    (f0 : 0 ≤ f 0) (h : ∀ u ∈ Icc 0 S, -c * f u ≤ f' u) : ∀ u ∈ Icc 0 S, 0 ≤ f u := by
  have D : ∀ u ∈ Icc 0 S, HasDerivWithinAt (fun u => f u * exp (c*u)) ((f' u + c * f u) * exp (c*u)) (Icc 0 S) u := by
    intro u hu
    have e := ((hasDerivAt_id u).const_mul c).exp.hasDerivWithinAt (s := Icc 0 S)
    refine ((d u hu).mul e).congr_deriv ?_
    simp only [id_eq]; ring
  have mono : MonotoneOn (fun u => f u * exp (c*u)) (Icc 0 S) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun u => (f' u + c * f u) * exp (c*u)) (convex_Icc _ _)
      (fun u hu => (D u hu).continuousWithinAt) (fun u hu => (D u (interior_subset hu)).mono interior_subset)
      fun u hu => ?_
    have := h u (interior_subset hu)
    exact mul_nonneg (by linarith) (exp_pos _).le
  intro u hu
  have := mono ⟨le_rfl, hu.1.trans hu.2⟩ hu hu.1
  simp only [mul_zero, exp_zero, mul_one] at this
  exact nonneg_of_mul_nonneg_left (f0.trans this) (exp_pos _)

/-- **Theorem E, upper bound** -/
theorem upperE (G : Cost g) {S T e : ℝ} (S0 : 0 ≤ S) (T0 : 0 ≤ T) (e0 : 0 < e) :
    ∀ᶠ M : ℕ in Filter.atTop, ∀ k, sM M k ≤ S → ∀ t ∈ Icc 0 T, PhiK g M k t ≤ Phi g t (sM M k) + e := by
  set eta := e/4 with heta
  have eta0 : 0 < eta := by positivity
  -- Phi is uniformly small near s = 0
  obtain ⟨d, d0, hd⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (Phi_cont G T S0)) eta eta0
  have Fz : ContinuousAt (Fc g) 0 := (Fc_cont G).continuousAt
  obtain ⟨d', d0', hd'⟩ := Metric.continuousAt_iff.1 Fz eta eta0
  -- Phi(t,s) is close to Fc(s) - and Phi(t,0) = 0
  have Phi0 : ∀ t, 0 ≤ t → Phi g t 0 = 0 := by
    intro t t0
    rcases t0.eq_or_lt with c | c
    · simp [Phi, ← c, Fc_zero]
    obtain ⟨r, hr, eq, _⟩ := Phi_min G c le_rfl
    have r0 : r = 0 := le_antisymm hr.2 hr.1
    rw [eq, r0]; simp [Act, Lq, Fc_zero]
  set dl := Min.min d d' / 2 with hdl
  have dl0 : 0 < dl := by
    have := lt_min d0 d0'
    positivity
  set r0 := dl/(1 + T * g 0/2) with hr0
  have den : 0 < 1 + T * g 0/2 := by
    have := mul_nonneg T0 (G.pos 0).le
    linarith
  have r00 : 0 < r0 := div_pos dl0 den
  obtain ⟨C1, C10, h1⟩ := Fc_quad G S eta0
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (Fc_cont G).continuousOn (s := Icc (0:ℝ) S)
  set C := C1 + (|B| + T/2)/r0^2 with hC
  have C0 : 0 ≤ C := by
    have : 0 ≤ (|B| + T/2)/r0^2 := by positivity
    linarith
  have small : ∀ᶠ M : ℕ in Filter.atTop, hM M 0 < eta/(C*S+1) := h0_small (by positivity)
  filter_upwards [data G S S0 eta0, small, Filter.eventually_ge_atTop 1] with M dat sm M1'
  intro k kS t ht
  have M0 : 0 < M := by omega
  have sk0 := sM_nonneg M k
  have dk := dat k kS
  rw [abs_le] at dk
  have anti := PhiK_anti G M0 k ht.1
  by_cases tz : t = 0
  · have : Phi g t (sM M k) = Fc g (sM M k) := by simp [Phi, tz]
    rw [this, tz]
    linarith [dk.2]
  have tp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm tz)
  by_cases sd : sM M k < dl
  · have a := hd' (show dist (sM M k) 0 < d' by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg sk0]
      have := min_le_right d d'
      linarith)
    rw [Fc_zero, Real.dist_eq, sub_zero] at a
    have b := hd (t, sM M k) ⟨ht, sk0, kS⟩ (t, 0) ⟨ht, le_rfl, S0⟩ (by
      rw [Prod.dist_eq]
      simp only [dist_self]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg sk0, max_lt_iff]
      have := min_le_left d d'
      exact ⟨d0, by linarith⟩)
    simp only [Phi0 t ht.1, Real.dist_eq, sub_zero] at b
    linarith [dk.2, le_abs_self (Fc g (sM M k)), neg_abs_le (Phi g t (sM M k))]
  have sp : 0 < sM M k := lt_of_lt_of_le dl0 (not_lt.1 sd)
  obtain ⟨r, hr, eq, rmin⟩ := Phi_min G tp sp.le
  obtain ⟨rp, rx, m1⟩ := M1 G tp sp hr rmin
  set s := sM M k with hs
  set q := (s - r)/t with hq
  have qp : 0 < q := div_pos (sub_pos.2 rx) tp
  have rr : r0 ≤ r := by
    have gr : g (r^2) ≤ g 0 := G.anti (sq_nonneg _)
    have a : s - r = t * (r * g (r^2))/2 := by
      have e2 : t * q = s - r := by rw [hq]; field_simp
      rw [← m1]; linear_combination -e2
    have b : t * (r * g (r^2)) ≤ T * (r * g 0) :=
      mul_le_mul ht.2 (mul_le_mul_of_nonneg_left gr rp.le) (mul_nonneg rp.le (G.pos _).le) T0
    rw [hr0, div_le_iff₀ den]
    have := not_lt.1 sd
    nlinarith
  have rS : r ∈ Icc 0 S := ⟨rp.le, rx.le.trans kS⟩
  set V : ℕ → ℝ → ℝ := fun j u => Fc g r + 2*eta + u * Lq q + C * ((sM M j - q*u - r)^2 + q * hM M 0 * u) with hV
  have Vd : ∀ j u, HasDerivAt (V j) (Lq q + C * (-(2*q*(sM M j - q*u - r)) + q * hM M 0)) u := by
    intro j u
    have a : HasDerivAt (fun u => sM M j - q*u - r) (-q) u := by
      simpa using (((hasDerivAt_id u).const_mul q).const_sub (sM M j)).sub_const r
    have b := (((a.pow 2).add ((hasDerivAt_id u).const_mul (q * hM M 0))).const_mul C)
    have c := (((hasDerivAt_id u).mul_const (Lq q)).const_add (Fc g r + 2*eta)).add b
    refine c.congr_deriv ?_
    simp only [Nat.cast_ofNat, show (2:ℕ)-1 = 1 from rfl, pow_one]; ring
  have Lq_low : -(1/2) ≤ Lq q := by
    have := conj qp.le 0
    rw [exp_zero, zero_mul] at this
    linarith
  have comp : ∀ j, j ≤ k → ∀ u, 0 ≤ u → u ≤ t → PhiK g M j u ≤ V j u := by
    intro j
    induction j with
    | zero =>
      intro _ u u0 ut
      rw [PhiK_zero_index]
      have h0 := (hM_pos M0 0).le
      have uT : u ≤ T := ut.trans ht.2
      have a : -(T/2) ≤ u * Lq q := by
        have := mul_le_mul_of_nonneg_left Lq_low u0
        linarith
      have b : r0^2 ≤ (sM M 0 - q*u - r)^2 := by
        have : r0 ≤ q*u + r := by
          have := mul_nonneg qp.le u0; linarith
        have := pow_le_pow_left₀ r00.le this 2
        have e3 : (sM M 0 - q*u - r)^2 = (q*u + r)^2 := by rw [sM_zero]; ring
        rw [e3]; exact this
      have c : |B| + T/2 ≤ C * r0^2 := by
        have e4 : (|B| + T/2)/r0^2 * r0^2 = |B| + T/2 := by
          have := r00.ne'; field_simp
        have : C * r0^2 = C1 * r0^2 + (|B| + T/2) := by rw [hC, add_mul, e4]
        have := mul_nonneg C10 (sq_nonneg r0)
        linarith
      have d' := hB r rS
      rw [Real.norm_eq_abs] at d'
      have e5 : C * r0^2 ≤ C * ((sM M 0 - q*u - r)^2 + q * hM M 0 * u) := by
        refine mul_le_mul_of_nonneg_left ?_ C0
        have := mul_nonneg (mul_nonneg qp.le h0) u0
        linarith
      simp only [hV]
      linarith [neg_abs_le (Fc g r), le_abs_self B]
    | succ j ih =>
      intro jk u u0 ut
      have ih' := ih (by omega)
      have h0j := hM_pos M0 j
      have sj : sM M (j+1) = sM M j + hM M j := by unfold hM; ring
      -- the difference
      have w0 : 0 ≤ V (j+1) 0 - PhiK g M (j+1) 0 := by
        have sS : sM M (j+1) ≤ S := (sM_mono M0 jk).trans kS
        have d1 := dat (j+1) sS
        rw [abs_le] at d1
        have q1 := h1 (sM M (j+1)) ⟨sM_nonneg _ _, sS⟩ r rS
        have cc1 : C1 * (sM M (j+1) - r)^2 ≤ C * (sM M (j+1) - r)^2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have : 0 ≤ (|B| + T/2)/r0^2 := by positivity
          linarith
        have e6 : V (j+1) 0 = Fc g r + 2*eta + C * (sM M (j+1) - r)^2 := by simp only [hV]; ring
        rw [e6]
        linarith [d1.2]
      have key : ∀ u ∈ Icc 0 t, 0 ≤ V (j+1) u - PhiK g M (j+1) u := by
        refine pos_on (S := t) (c := q / hM M j)
          (f := fun u => V (j+1) u - PhiK g M (j+1) u)
          (f' := fun u => (Lq q + C * (-(2*q*(sM M (j+1) - q*u - r)) + q * hM M 0))
            - (-(sM M (j+1) * lam g M j u)/2)) (fun u hu => ?_) w0 (fun u hu => ?_)
        · exact ((Vd (j+1) u).hasDerivWithinAt).sub ((lemmaH G M0 j hu.1).mono fun v hv => hv.1)
        · have prev := ih' u hu.1 hu.2
          have cj := conj qp.le (log (sM M (j+1) * lam g M j u))
          have pos := mul_pos (sM_pos M0 j) (lam_pos G M j u)
          rw [exp_log pos] at cj
          have lg : log (sM M (j+1) * lam g M j u) = (PhiK g M (j+1) u - PhiK g M j u)/hM M j := by
            rw [← lemmaH_exp G M0 j u, log_exp]
          rw [lg] at cj
          have dV : (V (j+1) u - V j u)/hM M j = C * (2*(sM M (j+1) - q*u - r) - hM M j) := by
            rw [div_eq_iff h0j.ne']
            simp only [hV, sj]; ring
          have h0le : hM M j ≤ hM M 0 := hM_anti M (Nat.zero_le j)
          have extra : 0 ≤ C * q * (hM M 0 - hM M j) := mul_nonneg (mul_nonneg C0 qp.le) (sub_nonneg.2 h0le)
          have e7 : (V (j+1) u - V j u)/hM M j - (PhiK g M (j+1) u - PhiK g M j u)/hM M j
              = ((V (j+1) u - PhiK g M (j+1) u) - (V j u - PhiK g M j u))/hM M j := by ring
          have e8 : q * (((V (j+1) u - PhiK g M (j+1) u) - (V j u - PhiK g M j u))/hM M j)
              = q/hM M j * (V (j+1) u - PhiK g M (j+1) u) - q/hM M j * (V j u - PhiK g M j u) := by ring
          have n2 : 0 ≤ q/hM M j * (V j u - PhiK g M j u) :=
            mul_nonneg (div_nonneg qp.le h0j.le) (sub_nonneg.2 prev)
          rw [← e7, mul_sub, dV] at e8
          have e9 : q * ((PhiK g M (j+1) u - PhiK g M j u)/hM M j)
              = (PhiK g M (j+1) u - PhiK g M j u)/hM M j * q := mul_comm _ _
          nlinarith
      have := key u ⟨u0, ut⟩
      linarith
  have c := comp k le_rfl t ht.1 le_rfl
  have z : sM M k - q*t - r = 0 := by
    have : q * t = s - r := by rw [hq]; field_simp
    rw [← hs, this]; ring
  have e10 : V k t = Fc g r + t * Lq q + 2*eta + C * (s - r) * hM M 0 := by
    have : q * t = s - r := by rw [hq]; field_simp
    simp only [hV, z]
    have e11 : q * hM M 0 * t = (s - r) * hM M 0 := by rw [← this]; ring
    rw [e11]; ring
  have small2 : C * (s - r) * hM M 0 ≤ eta := by
    have a : C * (s - r) ≤ C * S + 1 := by
      have := mul_le_mul_of_nonneg_left (show s - r ≤ S by linarith) C0
      linarith
    have b := mul_le_mul a sm.le (hM_pos M0 0).le (by positivity)
    have e12 : (C*S+1) * (eta/(C*S+1)) = eta := by
      have : C*S+1 ≠ 0 := by have := mul_nonneg C0 S0; positivity
      field_simp
    linarith
  have PhiEq : Phi g t s = Fc g r + t * Lq q := eq
  rw [PhiEq]
  linarith

/-- **Theorem E**: Phi_k(t) - Phi(t,s_k) -> 0 as M -> oo, uniformly for s_k <= S and t <= T -/
theorem theoremE (G : Cost g) {S T e : ℝ} (S0 : 0 ≤ S) (T0 : 0 ≤ T) (e0 : 0 < e) :
    ∀ᶠ M : ℕ in Filter.atTop, ∀ k, sM M k ≤ S → ∀ t ∈ Icc 0 T, |PhiK g M k t - Phi g t (sM M k)| ≤ e := by
  filter_upwards [lowerE G S0 T0 e0, upperE G S0 T0 e0] with M a b
  intro k kS t ht
  rw [abs_le]
  have := a k kS t ht
  have := b k kS t ht
  constructor <;> linarith

/-! ## 5. The game -/

/-- every solution of the Nash system of the N-player game with exit cost g has, for a player in state 0 with
c others there, the value lam_c(m t), and 0 for a player elsewhere -/
theorem nash_value (G : Cost g) {m M : ℕ} (M0 : 0 < M) {T : ℝ}
    {v : Fin (M+1) → (Fin (M+1) → Fin (m+1)) → ℝ → ℝ} (hv : NashSysG (termH g) T v) :
    ∀ i x, ∀ t ∈ Icc 0 T, v i x t = if x i = 0 then lam g M (othD x i) (m*t) else 0 := by
  have NM : (((M+1 : ℕ)):ℝ) - 1 = M := by push_cast; ring
  have sv : NashSysG (termH g) T
      (solD (fun n : ℕ => g ((n:ℝ)/M)) : Fin (M+1) → (Fin (M+1) → Fin (m+1)) → ℝ → ℝ) :=
    sol_nashG (fun n => G.pos _) T (fun n => by rw [NM])
  intro i x t ht
  rw [nash_uniqueG hv sv i x t ht]
  rfl

/-- such a solution exists -/
theorem nash_exists (G : Cost g) {m M : ℕ} (T : ℝ) :
    ∃ v : Fin (M+1) → (Fin (M+1) → Fin (m+1)) → ℝ → ℝ, NashSysG (termH g) T v := by
  have NM : (((M+1 : ℕ)):ℝ) - 1 = M := by push_cast; ring
  exact ⟨_, sol_nashG (fun n => G.pos _) T (gm := fun n : ℕ => g ((n:ℝ)/M)) (fun n => by rw [NM])⟩

/-- **Theorem E for the game.** m+1 states, M other players. For every solution v of the Nash system and every
choice of states y_n in which player i is in state 0 and n others are there too, the sum
Phi_k built from the values v_i(y_n, t) is within e of the action at time m t and position s_k -/
theorem theoremE_game (G : Cost g) {S T e : ℝ} (S0 : 0 ≤ S) (T0 : 0 ≤ T) (e0 : 0 < e) :
    ∀ᶠ M : ℕ in Filter.atTop, ∀ (m : ℕ) (Tg : ℝ) (v : Fin (M+1) → (Fin (M+1) → Fin (m+1)) → ℝ → ℝ),
      NashSysG (termH g) Tg v → ∀ (i : Fin (M+1)) (y : ℕ → Fin (M+1) → Fin (m+1)) (k : ℕ), sM M k ≤ S →
      (∀ n < k, y n i = 0 ∧ othD (y n) i = n) → ∀ t ∈ Set.Icc 0 Tg, (m:ℝ) * t ≤ T →
      |(∑ n ∈ Finset.range k, hM M n * log (sM M (n+1) * v i (y n) t)) - Phi g (m*t) (sM M k)| ≤ e := by
  filter_upwards [theoremE G S0 T0 e0, Filter.eventually_ge_atTop 1] with M E M1
  intro m Tg v hv i y k kS hy t ht tT
  have M0 : 0 < M := by omega
  have eq : (∑ n ∈ Finset.range k, hM M n * log (sM M (n+1) * v i (y n) t)) = PhiK g M k (m*t) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have h := hy n (Finset.mem_range.1 hn)
    rw [nash_value G M0 hv i (y n) t ht, if_pos h.1, h.2]
  rw [eq]
  exact E k kS _ ⟨mul_nonneg (Nat.cast_nonneg _) ht.1, tT⟩

/-- the states used above exist: player 0 and exactly n of the M others in state 0 (two or more states) -/
lemma state_exists {m M n : ℕ} (m1 : 1 ≤ m) (nM : n ≤ M) :
    ∃ y : Fin (M+1) → Fin (m+1), y 0 = 0 ∧ othD y 0 = n := by
  refine ⟨fun j => if j.val ≤ n then 0 else ⟨1, by omega⟩, by simp, ?_⟩
  have e : ((Finset.univ.erase (0 : Fin (M+1))).filter fun j : Fin (M+1) =>
      (if j.val ≤ n then (0 : Fin (m+1)) else ⟨1, by omega⟩) = 0) = Finset.Ioc 0 ⟨n, by omega⟩ := by
    ext j
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_Ioc, Fin.pos_iff_ne_zero, Fin.le_def]
    by_cases h : j.val ≤ n
    · rw [if_pos h]
      exact ⟨fun a => ⟨a.1.1, h⟩, fun a => ⟨⟨a.1, Finset.mem_univ _⟩, rfl⟩⟩
    · rw [if_neg h]
      exact ⟨fun a => absurd (Fin.mk.inj_iff.1 a.2) one_ne_zero, fun a => absurd a.2 h⟩
  unfold othD
  rw [e, Fin.card_Ioc]
  simp

/-! ## the notation of the text: c_n and Fc -/

/-- c_n = binom(2n,n)/4^n -/
lemma cc_eq (n : ℕ) : cc n = (n.centralBinom : ℝ)/4^n := by
  induction n with
  | zero => simp [cc]
  | succ n ih =>
    have h : ((n:ℝ)+1) * ((n+1).centralBinom : ℝ) = 2*(2*n+1) * (n.centralBinom : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have a : (2*(n:ℝ)+2) ≠ 0 := by positivity
    have b : ((n:ℝ)+1) ≠ 0 := by positivity
    have e : ((n+1).centralBinom : ℝ) = 2*(2*n+1) * (n.centralBinom : ℝ)/((n:ℝ)+1) := by
      rw [eq_div_iff b]; linear_combination h
    simp only [cc]; rw [ih, e, pow_succ]; field_simp; ring

/-- Fc(r) = int_0^r ln (v g(v^2)) dv -/
lemma Fc_eq (G : Cost g) {r : ℝ} (r0 : 0 ≤ r) : Fc g r = ∫ v in (0:ℝ)..r, log (v * g (v^2)) := by
  have e : ∫ v in (0:ℝ)..r, log (v * g (v^2)) = ∫ v in (0:ℝ)..r, (log v + log (g (v^2))) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun v hv => ?_)
    rw [Set.uIoc_of_le r0] at hv
    exact log_mul hv.1.ne' (G.pos _).ne'
  rw [e, intervalIntegral.integral_add intervalIntegral.intervalIntegrable_log'
    ((lg_cont G).intervalIntegrable _ _), integral_log]
  unfold Fc; simp

end LIM

#print axioms LIM.cc_eq
#print axioms LIM.Fc_eq
#print axioms LIM.state_exists
#print axioms LIM.lam_sol
#print axioms LIM.nash_exists
#print axioms LIM.theoremE_game
#print axioms LIM.solN_unique
#print axioms LIM.lam_mono
#print axioms LIM.lemmaH
#print axioms LIM.theoremE
#print axioms LIM.nash_value
