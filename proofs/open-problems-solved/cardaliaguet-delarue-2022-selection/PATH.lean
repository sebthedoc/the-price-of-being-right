/- PATH.lean: first two pieces of the path statement for the two-level example.
The reduced system is l_n' = -l_n^2/2 + n l_n (l_{n-1} - l_n), l_n(0) = g(n/M), solved by `Exit.lv`.
`resid`: the residual identity of the travelling-front function L. `lat_comp`: the lattice comparison.
`init_ge`: L starts above g. `below_front`: the two together on the initial region. -/
import EXIT

set_option linter.all false

namespace Exit.Path

open Set Real Exit

/-- the solution of z' = -z^2/2, z(0) = A -/
noncomputable def za (A t : ℝ) : ℝ := A/(1+A*t/2)
/-- R = ln(a/b) -/
noncomputable def Rf (A B t : ℝ) : ℝ := log (za A t / za B t)
/-- theta_nu = exp(nu R - c) -/
noncomputable def th (A B : ℝ) (c : ℝ → ℝ) (ν t : ℝ) : ℝ := exp (ν * Rf A B t - c t)
/-- L_nu = (a + b theta)/(1 + theta) -/
noncomputable def Lf (A B : ℝ) (c : ℝ → ℝ) (ν t : ℝ) : ℝ :=
  (za A t + za B t * th A B c ν t)/(1 + th A B c ν t)

section
variable {A B t : ℝ} (B0 : 0 < B) (AB : B < A) (t0 : 0 ≤ t)
include B0 AB t0

lemma za_pos : 0 < za B t ∧ 0 < za A t ∧ za B t < za A t := by
  have A0 : 0 < A := B0.trans AB
  have p : 0 < 1+B*t/2 := by have := mul_nonneg B0.le t0; linarith
  have q : 0 < 1+A*t/2 := by have := mul_nonneg A0.le t0; linarith
  refine ⟨div_pos B0 p, div_pos A0 q, ?_⟩
  unfold za
  rw [div_lt_div_iff₀ p q]; nlinarith

lemma Rf_pos : 0 < Rf A B t := by
  have h := za_pos B0 AB t0
  exact log_pos ((one_lt_div h.1).2 h.2.2)

omit AB in
lemma za_deriv {C : ℝ} (C0 : 0 < C) : HasDerivAt (za C) (-(za C t)^2/2) t := by
  have p : 0 < 1+C*t/2 := by have := mul_nonneg C0.le t0; linarith
  have d : HasDerivAt (fun t => 1+C*t/2) (C/2) t := by
    simpa using (((hasDerivAt_id t).const_mul C).div_const 2).const_add 1
  refine ((hasDerivAt_const t C).div d p.ne').congr_deriv ?_
  unfold za; field_simp; ring

lemma Rf_deriv : HasDerivAt (Rf A B) (-(za A t - za B t)/2) t := by
  have h := za_pos B0 AB t0
  have d := (za_deriv B0 t0 (B0.trans AB)).div (za_deriv B0 t0 B0) h.1.ne'
  have := d.log (div_pos h.2.1 h.1).ne'
  refine this.congr_deriv ?_
  have h1 := h.1.ne'
  have h2 := h.2.1.ne'
  simp only [Pi.div_apply]
  field_simp
  ring

/-- **Residual identity**, any differentiable c and any real index nu. -/
theorem resid {c : ℝ → ℝ} {c' : ℝ} (hc : HasDerivAt c c' t) (ν : ℝ) :
    ∃ D, HasDerivAt (Lf A B c ν) D t ∧
      D + (Lf A B c ν t)^2/2 - ν * Lf A B c ν t * (Lf A B c (ν-1) t - Lf A B c ν t)
        = th A B c ν t * (za A t - za B t)/(1 + th A B c ν t)^2
            * (c' - (ν+1) * (za A t - za B t)/2) := by
  have h := za_pos B0 AB t0
  have ha := za_deriv B0 t0 (B0.trans AB)
  have hb := za_deriv B0 t0 B0
  have hR := Rf_deriv B0 AB t0
  have hth : HasDerivAt (th A B c ν) (th A B c ν t * (ν * (-(za A t - za B t)/2) - c')) t :=
    ((hR.const_mul ν).sub hc).exp
  have th0 : 0 < th A B c ν t := exp_pos _
  have p : (1 + th A B c ν t) ≠ 0 := by positivity
  have d := (ha.add (hb.mul hth)).div (hth.const_add 1) p
  refine ⟨_, d, ?_⟩
  have shift : th A B c (ν-1) t = th A B c ν t * (za B t / za A t) := by
    unfold th
    have e : exp (-(Rf A B t)) = za B t / za A t := by
      unfold Rf
      rw [exp_neg, exp_log (div_pos h.2.1 h.1), inv_div]
    rw [← e, ← exp_add]; congr 1; ring
  have q : za A t + th A B c ν t * za B t ≠ 0 := by
    have := mul_pos th0 h.1
    have := h.2.1
    positivity
  have h2 := h.2.1.ne'
  unfold Lf
  rw [shift]
  simp only [Pi.add_apply, Pi.mul_apply]
  set x := th A B c ν t
  set a := za A t
  set b := za B t
  have q' : a + x * b ≠ 0 := q
  have r : (1 + x * (b/a)) ≠ 0 := by
    have : 0 < x * (b/a) := mul_pos th0 (div_pos h.1 h.2.1)
    positivity
  have s2 : (a + b * (x * (b/a)))/(1 + x * (b/a)) = (a^2 + b^2 * x)/(a + x * b) := by
    rw [div_eq_div_iff r q']
    field_simp
  rw [s2]
  have q2 : a + b * x ≠ 0 := by rw [mul_comm b x]; exact q'
  rw [mul_comm x b]
  field_simp
  ring

end

/-! ## The lattice comparison -/

/-- u a supersolution of the reduced system for n <= N0 which starts above g: then l_n <= u_n there. -/
theorem lat_comp {gm : ℕ → ℝ} (gp : ∀ n, 0 < gm n) (u u' : ℕ → ℝ → ℝ) (N0 : ℕ)
    (ud : ∀ n ≤ N0, ∀ t, 0 ≤ t → HasDerivWithinAt (u n) (u' n t) (Ici 0) t)
    (sup : ∀ n ≤ N0, ∀ t, 0 ≤ t → -(u n t)^2/2 + n * u n t * (u (n-1) t - u n t) ≤ u' n t)
    (init : ∀ n ≤ N0, gm n ≤ u n 0) : ∀ n ≤ N0, ∀ t, 0 ≤ t → lv gm n t ≤ u n t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro nN t t0
    have pred : n - 1 ≤ N0 := le_trans (Nat.sub_le _ _) nN
    set l := lv gm n with hl
    set c : ℝ → ℝ := fun s => ((n:ℝ)+1/2) * (u n (max s 0) + l (max s 0)) - n * u (n-1) (max s 0) with hc
    have lp := lv_props gp n
    have cont : ∀ k ≤ N0, Continuous fun s => u k (max s 0) := fun k kN => by
      have co : ContinuousOn (u k) (Ici 0) := fun s hs => (ud k kN s hs).continuousWithinAt
      exact co.comp_continuous (continuous_id.max continuous_const) (fun s => le_max_right s 0)
    have cc : Continuous c :=
      (continuous_const.mul ((cont n nN).add (lp.1.comp (continuous_id.max continuous_const)))).sub
        (continuous_const.mul (cont (n-1) pred))
    have key := nonneg_of_deriv (f := fun s => u n s - l s)
      (f' := fun s => u' n s - (n * lv gm (n-1) s * l s - ((n:ℝ)+1/2) * (l s)^2)) cc
      (fun s s0 => (ud n nN s s0).sub (lp.2.2.2 s s0)) ?_ ?_ t t0
    · linarith
    · intro s s0
      have m : max s 0 = s := max_eq_left s0
      have h1 := sup n nN s s0
      have h2 : (n:ℝ) * lv gm (n-1) s * l s ≤ n * u (n-1) s * l s := by
        rcases Nat.eq_zero_or_pos n with z | z
        · simp [z]
        · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)) (lp.2.1 s).le
          exact ih (n-1) (by omega) pred s s0
      simp only [hc, m]
      nlinarith [h1, h2]
    · have e : l 0 = gm n := lp.2.2.1
      have := init n nN
      simp only [e]; linarith

/-! ## The initial data -/

/-- the two-level example: A on [0, y0-d], B on [y0, 1], linear between -/
noncomputable def g2 (A B y0 d x : ℝ) : ℝ := max B (min A (B + (y0 - x) * (A-B)/d))

/-- L with upper level A1 > A starts above g when c(0) = f0 R(0), f0 >= y0 M + k and
(A1 - B) (A1/B)^(-k) <= A1 - A. -/
theorem init_ge {A A1 B y0 d f0 k : ℝ} (B0 : 0 < B) (BA : B < A) (AA : A < A1) (d0 : 0 < d)
    (hk : (A1 - B) * exp (-(k * log (A1/B))) ≤ A1 - A) {M : ℝ} (M0 : 0 < M) (hf : y0 * M + k ≤ f0)
    (c : ℝ → ℝ) (c0 : c 0 = f0 * log (A1/B)) (n : ℝ) :
    g2 A B y0 d (n/M) ≤ Lf A1 B c n 0 := by
  have BA1 : B < A1 := BA.trans AA
  have R0 : Rf A1 B 0 = log (A1/B) := by simp [Rf, za]
  have Rp : 0 < log (A1/B) := log_pos ((one_lt_div B0).2 BA1)
  have th0 : 0 < th A1 B c n 0 := exp_pos _
  have L0 : Lf A1 B c n 0 = (A1 + B * th A1 B c n 0)/(1 + th A1 B c n 0) := by simp [Lf, za]
  have low : B ≤ Lf A1 B c n 0 := by
    rw [L0, le_div_iff₀ (by positivity)]; nlinarith
  rcases le_or_gt y0 (n/M) with h | h
  · have : g2 A B y0 d (n/M) = B := by
      unfold g2
      refine max_eq_left (le_trans (min_le_right _ _) ?_)
      have : (y0 - n/M) * (A-B)/d ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) d0.le
      linarith
    rw [this]; exact low
  · have nM : n < y0 * M := by rwa [div_lt_iff₀ M0] at h
    have t1 : th A1 B c n 0 ≤ exp (-(k * log (A1/B))) := by
      unfold th
      rw [R0, c0, exp_le_exp]
      nlinarith
    have up : A ≤ Lf A1 B c n 0 := by
      rw [L0, le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left t1 (by linarith : (0:ℝ) ≤ A1 - B)
      have := mul_pos (by linarith : (0:ℝ) < A - B) th0
      nlinarith
    exact max_le low (le_trans (min_le_left _ _) up)

/-! ## The initial region of the front -/

/-- c = f R with f(t) = f0 (R(0)/R(t))^(2+eta) -/
noncomputable def cf (A B f0 η t : ℝ) : ℝ := f0 * Rf A B 0 * (Rf A B 0 / Rf A B t)^(1+η)
noncomputable def ff (A B f0 η t : ℝ) : ℝ := f0 * (Rf A B 0 / Rf A B t)^(2+η)

lemma cf_deriv {A B f0 η t : ℝ} (B0 : 0 < B) (AB : B < A) (t0 : 0 ≤ t) :
    HasDerivAt (cf A B f0 η) ((1+η) * ff A B f0 η t * (za A t - za B t)/2) t := by
  have R0 : 0 < Rf A B 0 := Rf_pos B0 AB le_rfl
  have Rt : 0 < Rf A B t := Rf_pos B0 AB t0
  have q : 0 < Rf A B 0 / Rf A B t := div_pos R0 Rt
  have d := (hasDerivAt_const t (Rf A B 0)).div (Rf_deriv B0 AB t0) Rt.ne'
  have := (d.rpow_const (p := 1+η) (Or.inl q.ne')).const_mul (f0 * Rf A B 0)
  refine this.congr_deriv ?_
  have e : (Rf A B 0 / Rf A B t)^(2+η) = (Rf A B 0 / Rf A B t)^η * (Rf A B 0 / Rf A B t)^2 := by
    rw [add_comm, rpow_add q, rpow_two]
  unfold ff
  rw [e, show 1+η-1 = η by ring]
  simp only [Pi.div_apply]
  field_simp
  ring

lemma ff_ge {A B f0 η t : ℝ} (B0 : 0 < B) (AB : B < A) (t0 : 0 ≤ t) (f00 : 0 ≤ f0) (η0 : 0 ≤ η) :
    f0 ≤ ff A B f0 η t := by
  have Rt : 0 < Rf A B t := Rf_pos B0 AB t0
  have mono : AntitoneOn (Rf A B) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s hs => (Rf_deriv B0 AB hs).continuousAt.continuousWithinAt)
      (f' := fun s => -(za A s - za B s)/2) (fun s hs => ?_) (fun s hs => ?_)
    · rw [interior_Ici] at hs
      exact (Rf_deriv B0 AB (le_of_lt hs)).hasDerivWithinAt
    · rw [interior_Ici] at hs
      have := (za_pos B0 AB (le_of_lt hs)).2.2
      linarith
  have le : Rf A B t ≤ Rf A B 0 := mono self_mem_Ici t0 t0
  have one : 1 ≤ Rf A B 0 / Rf A B t := (one_le_div Rt).2 le
  unfold ff
  calc f0 = f0 * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_rpow one (by linarith)) f00

/-- L is a supersolution where nu + 1 <= (1+eta) f(t). -/
theorem super_front {A B f0 η t ν : ℝ} (B0 : 0 < B) (AB : B < A) (t0 : 0 ≤ t)
    (hν : ν + 1 ≤ (1+η) * ff A B f0 η t) :
    ∃ D, HasDerivAt (Lf A B (cf A B f0 η) ν) D t ∧
      -(Lf A B (cf A B f0 η) ν t)^2/2
        + ν * Lf A B (cf A B f0 η) ν t * (Lf A B (cf A B f0 η) (ν-1) t - Lf A B (cf A B f0 η) ν t) ≤ D := by
  obtain ⟨D, hD, e⟩ := resid B0 AB t0 (cf_deriv (f0 := f0) (η := η) B0 AB t0) ν
  refine ⟨D, hD, ?_⟩
  have h := (za_pos B0 AB t0).2.2
  have th0 : 0 < th A B (cf A B f0 η) ν t := exp_pos _
  have nn : 0 ≤ th A B (cf A B f0 η) ν t * (za A t - za B t)/(1 + th A B (cf A B f0 η) ν t)^2
      * ((1+η) * ff A B f0 η t * (za A t - za B t)/2 - (ν+1) * (za A t - za B t)/2) := by
    refine mul_nonneg (div_nonneg (mul_nonneg th0.le (by linarith)) (sq_nonneg _)) ?_
    have := mul_le_mul_of_nonneg_right hν (by linarith : (0:ℝ) ≤ za A t - za B t)
    linarith
  linarith

/-- **l_n <= L_n** for all n + 1 <= (1+eta) f0 and all t >= 0, two-level data. -/
theorem below_front {A A1 B y0 d f0 k η : ℝ} (B0 : 0 < B) (BA : B < A) (AA : A < A1) (d0 : 0 < d)
    (hk : (A1 - B) * exp (-(k * log (A1/B))) ≤ A1 - A) {M : ℝ} (M0 : 0 < M) (hf : y0 * M + k ≤ f0)
    (f00 : 0 ≤ f0) (η0 : 0 ≤ η) (n : ℕ) (hn : (n:ℝ) + 1 ≤ (1+η) * f0) (t : ℝ) (t0 : 0 ≤ t) :
    lv (fun n : ℕ => g2 A B y0 d ((n:ℝ)/M)) n t ≤ Lf A1 B (cf A1 B f0 η) n t := by
  have BA1 : B < A1 := BA.trans AA
  have gp : ∀ n : ℕ, 0 < g2 A B y0 d ((n:ℝ)/M) := fun n => lt_of_lt_of_le B0 (le_max_left _ _)
  have region : ∀ m ≤ n, ∀ s, 0 ≤ s → (m:ℝ) + 1 ≤ (1+η) * ff A1 B f0 η s := fun m mn s s0 => by
    have h1 : (m:ℝ) ≤ n := by exact_mod_cast mn
    have h2 := mul_le_mul_of_nonneg_left (ff_ge B0 BA1 s0 f00 η0) (by linarith : (0:ℝ) ≤ 1+η)
    linarith
  have ex : ∀ m s, ∃ D, m ≤ n → 0 ≤ s → HasDerivAt (Lf A1 B (cf A1 B f0 η) (m:ℕ)) D s ∧
      -(Lf A1 B (cf A1 B f0 η) m s)^2/2 + m * Lf A1 B (cf A1 B f0 η) m s
        * (Lf A1 B (cf A1 B f0 η) ((m-1 : ℕ)) s - Lf A1 B (cf A1 B f0 η) m s) ≤ D := by
    intro m s
    by_cases h : m ≤ n ∧ 0 ≤ s
    · obtain ⟨D, hD, le⟩ := super_front B0 BA1 h.2 (region m h.1 s h.2)
      refine ⟨D, fun _ _ => ⟨hD, ?_⟩⟩
      rcases Nat.eq_zero_or_pos m with z | z
      · simpa [z] using le
      · rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]; exact le
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  choose D hD using ex
  refine lat_comp gp (fun m s => Lf A1 B (cf A1 B f0 η) m s) D n
    (fun m mn s s0 => (hD m s mn s0).1.hasDerivWithinAt) (fun m mn s s0 => (hD m s mn s0).2)
    (fun m _ => ?_) n le_rfl t t0
  refine init_ge B0 BA AA d0 hk M0 hf _ ?_ _
  have R0 : Rf A1 B 0 = log (A1/B) := by simp [Rf, za]
  have q : Rf A1 B 0 / Rf A1 B 0 = 1 := div_self (Rf_pos B0 BA1 le_rfl).ne'
  unfold cf
  rw [q, one_rpow, mul_one, R0]

end Exit.Path

#print axioms Exit.Path.resid
#print axioms Exit.Path.lat_comp
#print axioms Exit.Path.init_ge
#print axioms Exit.Path.super_front
#print axioms Exit.Path.below_front
