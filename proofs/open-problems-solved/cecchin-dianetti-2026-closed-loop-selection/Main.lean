import Mathlib

/-!
# B93: N-player equilibria that do not minimise the potential

Main result (end of file): terminal costs `G(0,m) = 0`, `G(1,m) = g(m)`.
* `value_exists`, `value_unique` : the value of a feedback profile (linear backward equation);
* `example_mpe` : a Markov perfect equilibrium exists, is unique a.e., and does not move above
  the threshold; `example_stays` : so the configuration keeps its start;
* `cost_above`, `cost_flow`, `stay_not_optimal`, `stay_mfe`, `Phi_deriv` : the control problem;
* `zero_nash_not_mpe` : from one fixed state there is another Nash equilibrium, not Markov perfect;
* `instance_thm` : alpha = 2, T = 1, theta0 = 0.30, theta1 = 0.32, every n0 in (0.32, 0.60).

Further, finished parts of the longer example (not needed for the above):
`levels`, `nash_of_levels`, `nash_unique` (part 1, finite system, all N);
`levelsA`, `lemmaB`, `nashA` (part 2 Theorem A without noise: finite system and both front lemmas).
-/


/-! # Tools: ODEs in integral form, a sign lemma, bounded Lipschitz functions -/

open MeasureTheory Set Filter intervalIntegral
open scoped Topology NNReal

set_option linter.unusedVariables false

namespace B93

section ODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
variable {F : ℝ → E → E} {K : ℝ≥0} {C T : ℝ}

/-- Carathéodory conditions: measurable in time, Lipschitz and bounded in the state. -/
structure Car (F : ℝ → E → E) (K : ℝ≥0) (C : ℝ) : Prop where
  meas : ∀ x, StronglyMeasurable (fun s => F s x)
  lip : ∀ s, LipschitzWith K (F s)
  bd : ∀ s, ‖F s 0‖ ≤ C

lemma Car.C0 (h : Car F K C) : 0 ≤ C := (norm_nonneg _).trans (h.bd 0)

lemma Car.le (h : Car F K C) (s : ℝ) (x : E) : ‖F s x‖ ≤ C + K * ‖x‖ := by
  have a := (h.lip s).norm_sub_le x 0
  rw [sub_zero] at a
  have b := norm_le_norm_add_norm_sub' (F s x) (F s 0)
  linarith [h.bd s]

lemma Car.comp_meas (h : Car F K C) {x : ℝ → E} (hx : Continuous x) :
    StronglyMeasurable (fun s => F s (x s)) := by
  have m : StronglyMeasurable (Function.uncurry (fun (y : E) (s : ℝ) => F s y)) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun s => (h.lip s).continuous) h.meas
  exact m.comp_measurable (hx.measurable.prodMk measurable_id)

lemma Car.int (h : Car F K C) {x : ℝ → E} (hx : Continuous x) (a b : ℝ) :
    IntervalIntegrable (fun s => F s (x s)) volume a b := by
  refine IntervalIntegrable.mono_fun' (g := fun s => C + K * ‖x s‖)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (h.comp_meas hx).aestronglyMeasurable (Eventually.of_forall (fun s => h.le _ _))

lemma int_pow_fact (A t : ℝ) (n : ℕ) :
    ∫ s in (0:ℝ)..t, A * (s^n / n.factorial) = A * (t^(n+1) / (n+1).factorial) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, integral_pow,
    zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ]
  push_cast
  field_simp

/-- Grönwall by iteration. -/
lemma Car.unique (h : Car F K C) (hT : 0 ≤ T) {x y : ℝ → E} (hx : Continuous x)
    (hy : Continuous y) {x0 : E}
    (ex : ∀ t ∈ Icc 0 T, x t = x0 + ∫ s in (0:ℝ)..t, F s (x s))
    (ey : ∀ t ∈ Icc 0 T, y t = x0 + ∫ s in (0:ℝ)..t, F s (y s)) :
    ∀ t ∈ Icc 0 T, x t = y t := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    (hx.sub hy).continuousOn
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hT⟩)
  have key : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ‖x t - y t‖ ≤ B * (K:ℝ)^n * (t^n / n.factorial) := by
    intro n
    induction n with
    | zero => intro t ht; simpa using hB t ht
    | succ n ih =>
      intro t ht
      have e : x t - y t = ∫ s in (0:ℝ)..t, (F s (x s) - F s (y s)) := by
        rw [ex t ht, ey t ht, intervalIntegral.integral_sub (h.int hx _ _) (h.int hy _ _)]
        abel
      rw [e, pow_succ, show B * ((K:ℝ)^n * K) = B * (K:ℝ)^n * K by ring,
        ← int_pow_fact (B * (K:ℝ)^n * K) t n]
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1
        (Eventually.of_forall (fun s hs => ?_)) (Continuous.intervalIntegrable (by fun_prop) _ _)
      have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      calc ‖F s (x s) - F s (y s)‖ ≤ K * ‖x s - y s‖ := (h.lip s).norm_sub_le _ _
        _ ≤ K * (B * (K:ℝ)^n * (s^n / n.factorial)) :=
            mul_le_mul_of_nonneg_left (ih s hs') K.coe_nonneg
        _ = _ := by ring
  intro t ht
  have lim : Tendsto (fun n : ℕ => B * (K:ℝ)^n * (t^n / n.factorial)) atTop (𝓝 0) := by
    have := (FloorSemiring.tendsto_pow_div_factorial_atTop ((K:ℝ) * t)).const_mul B
    rw [mul_zero] at this
    refine this.congr (fun n => ?_)
    rw [mul_pow]; ring
  have : ‖x t - y t‖ ≤ 0 := ge_of_tendsto lim (Eventually.of_forall (fun n => key n t ht))
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- Picard iteration. -/
lemma Car.exists (h : Car F K C) (hT : 0 ≤ T) (x0 : E) :
    ∃ x : ℝ → E, Continuous x ∧ ∀ t ∈ Icc 0 T, x t = x0 + ∫ s in (0:ℝ)..t, F s (x s) := by
  let X : ℕ → ℝ → E := fun n => Nat.rec (motive := fun _ => ℝ → E) (fun _ => x0)
    (fun _ g t => x0 + ∫ s in (0:ℝ)..t, F s (g s)) n
  have X0 : X 0 = fun _ => x0 := rfl
  have Xs : ∀ n t, X (n+1) t = x0 + ∫ s in (0:ℝ)..t, F s (X n s) := fun _ _ => rfl
  have Xc : ∀ n, Continuous (X n) := by
    intro n
    induction n with
    | zero => rw [X0]; exact continuous_const
    | succ n ih =>
      have : X (n+1) = fun t => x0 + ∫ s in (0:ℝ)..t, F s (X n s) := funext (Xs n)
      rw [this]
      exact continuous_const.add (intervalIntegral.continuous_primitive (h.int ih) 0)
  set C' : ℝ := C + K * ‖x0‖ with hC'
  have C0 : 0 ≤ C' := add_nonneg h.C0 (mul_nonneg K.coe_nonneg (norm_nonneg _))
  have diff : ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      ‖X (n+1) t - X n t‖ ≤ C' * (K:ℝ)^n * (t^(n+1) / (n+1).factorial) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      rw [Xs, X0]
      simp only [add_sub_cancel_left, pow_zero, mul_one, zero_add, pow_one, Nat.factorial_one,
        Nat.cast_one, div_one]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
        (f := fun s => F s x0) (C := C') (fun s _ => h.le _ _)
      rwa [sub_zero, abs_of_nonneg ht.1] at this
    | succ n ih =>
      intro t ht
      have e : X (n+2) t - X (n+1) t = ∫ s in (0:ℝ)..t, (F s (X (n+1) s) - F s (X n s)) := by
        rw [Xs (n+1), Xs n, intervalIntegral.integral_sub (h.int (Xc (n+1)) 0 t) (h.int (Xc n) 0 t)]
        abel
      rw [e, pow_succ, show C' * ((K:ℝ)^n * K) = C' * (K:ℝ)^n * K by ring,
        ← int_pow_fact (C' * (K:ℝ)^n * K) t (n+1)]
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1
        (Eventually.of_forall (fun s hs => ?_)) (Continuous.intervalIntegrable (by fun_prop) _ _)
      have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      calc ‖F s (X (n+1) s) - F s (X n s)‖ ≤ K * ‖X (n+1) s - X n s‖ := (h.lip s).norm_sub_le _ _
        _ ≤ K * (C' * (K:ℝ)^n * (s^(n+1) / (n+1).factorial)) :=
            mul_le_mul_of_nonneg_left (ih s hs') K.coe_nonneg
        _ = _ := by ring
  -- the limit, on time clamped to [0,T]
  set cl : ℝ → ℝ := fun t => max 0 (min t T) with hcl
  have clm : ∀ t, cl t ∈ Icc 0 T := fun t =>
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have clid : ∀ t ∈ Icc 0 T, cl t = t := fun t ht => by
    simp only [hcl]; rw [min_eq_left ht.2, max_eq_right ht.1]
  have clc : Continuous cl := by rw [hcl]; fun_prop
  set u : ℕ → ℝ := fun n => C' * T * (((K:ℝ) * T)^n / n.factorial) with hu
  have su : Summable u := (Real.summable_pow_div_factorial _).mul_left _
  have le_u : ∀ n t, ‖X (n+1) (cl t) - X n (cl t)‖ ≤ u n := by
    intro n t
    have ct := clm t
    refine (diff n _ ct).trans ?_
    have e : u n = C' * (K:ℝ)^n * (T^(n+1) / n.factorial) := by
      simp only [hu]; rw [mul_pow, pow_succ]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg C0 (pow_nonneg K.coe_nonneg _))
    refine div_le_div₀ (pow_nonneg hT _) (pow_le_pow_left₀ ct.1 ct.2 _)
      (by exact_mod_cast n.factorial_pos) ?_
    exact_mod_cast Nat.factorial_le n.le_succ
  set x : ℝ → E := fun t => x0 + ∑' n, (X (n+1) (cl t) - X n (cl t)) with hx
  have xc : Continuous x := by
    refine continuous_const.add (continuous_tsum (fun n => ?_) su le_u)
    exact ((Xc (n+1)).comp clc).sub ((Xc n).comp clc)
  have conv : ∀ t, Tendsto (fun n => X n (cl t)) atTop (𝓝 (x t)) := by
    intro t
    have s : Summable (fun n => X (n+1) (cl t) - X n (cl t)) :=
      Summable.of_norm_bounded su (fun n => le_u n t)
    have h1 := s.hasSum.tendsto_sum_nat.const_add x0
    refine h1.congr (fun n => ?_)
    rw [Finset.sum_range_sub (fun n => X n (cl t)), X0]; abel
  refine ⟨x, xc, fun t ht => ?_⟩
  have l1 : Tendsto (fun n => X (n+1) t) atTop (𝓝 (x t)) := by
    have := (conv t).comp (tendsto_add_atTop_nat 1)
    rwa [clid t ht] at this
  set B : ℝ := ‖x0‖ + ∑' n, u n with hB
  have u0 : ∀ n, 0 ≤ u n := fun n => (norm_nonneg _).trans (le_u n 0)
  have Xb : ∀ n, ∀ s ∈ Icc 0 T, ‖X n s‖ ≤ B := by
    intro n s hs
    have e : X n s = x0 + ∑ m ∈ Finset.range n, (X (m+1) (cl s) - X m (cl s)) := by
      rw [Finset.sum_range_sub (fun m => X m (cl s)), X0, clid s hs]; abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
    exact (Finset.sum_le_sum (fun m _ => le_u m s)).trans (su.sum_le_tsum _ (fun m _ => u0 m))
  have l2 : Tendsto (fun n => X (n+1) t) atTop (𝓝 (x0 + ∫ s in (0:ℝ)..t, F s (x s))) := by
    simp only [Xs]
    refine (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => C + K * B)
      (Eventually.of_forall (fun n => (h.comp_meas (Xc n)).aestronglyMeasurable))
      (Eventually.of_forall (fun n => Eventually.of_forall (fun s hs => by
        rw [uIoc_of_le ht.1] at hs
        exact (h.le _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (Xb n s ⟨hs.1.le, hs.2.trans ht.2⟩) K.coe_nonneg)))))
      intervalIntegrable_const (Eventually.of_forall (fun s hs => ?_))).const_add _
    rw [uIoc_of_le ht.1] at hs
    have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have := conv s
    rw [clid s hs'] at this
    exact ((h.lip s).continuous.tendsto _).comp this
  exact tendsto_nhds_unique l1 l2

/-- For a right side continuous in time the solution of the integral equation is differentiable. -/
lemma Car.deriv (h : Car F K C) (hc : Continuous (Function.uncurry F)) {x : ℝ → E}
    (hx : Continuous x) {x0 : E} (ex : ∀ t ∈ Icc 0 T, x t = x0 + ∫ s in (0:ℝ)..t, F s (x s))
    {t : ℝ} (ht : t ∈ Icc 0 T) : HasDerivWithinAt x (F t (x t)) (Icc 0 T) t := by
  have c : Continuous (fun s => F s (x s)) := hc.comp (continuous_id.prodMk hx)
  have d := (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
    (c.stronglyMeasurableAtFilter volume (𝓝 t)) c.continuousAt).const_add x0
  exact d.hasDerivWithinAt.congr ex (ex t ht)

/-- A differentiable solution solves the integral equation. -/
lemma integral_of_deriv {x g : ℝ → E} (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (g t) (Icc 0 T) t)
    (hg : ContinuousOn g (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    x t = x 0 + ∫ s in (0:ℝ)..t, g s := by
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have i : IntervalIntegrable g volume 0 t :=
    (hg.mono (by rw [uIcc_of_le ht.1]; exact sub)).intervalIntegrable
  have e : ∫ s in (0:ℝ)..t, g s = x t - x 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 ?_ (fun s hs => ?_) i
    · exact fun s hs => ((hd s (sub hs)).continuousWithinAt).mono sub
    · have m : s ∈ Icc 0 T := sub (Ioo_subset_Icc_self hs)
      exact ((hd s m).hasDerivAt
        (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht.2))).hasDerivWithinAt
  rw [e]; abel

end ODE

/-- A function which is non-negative at 0 and does not decrease while negative stays non-negative. -/
lemma nonneg_of_deriv {f g : ℝ → ℝ} {T : ℝ}
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (g t) (Icc 0 T) t) (h0 : 0 ≤ f 0)
    (hg : ∀ t ∈ Icc 0 T, f t < 0 → 0 ≤ g t) : ∀ t ∈ Icc 0 T, 0 ≤ f t := by
  intro t1 ht1
  by_contra bad
  have bad' := not_le.1 bad
  have sub : Icc 0 t1 ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht1.2
  have fc : ContinuousOn f (Icc 0 t1) := fun s hs => (hf s (sub hs)).continuousWithinAt.mono sub
  set A := Icc 0 t1 ∩ f ⁻¹' Ici 0 with hA
  have Ac : IsClosed A := fc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have An : A.Nonempty := ⟨0, ⟨le_rfl, ht1.1⟩, h0⟩
  have Ab : BddAbove A := ⟨t1, fun s hs => hs.1.2⟩
  have m : sSup A ∈ A := Ac.csSup_mem An Ab
  set t0 := sSup A with ht0
  have lt : t0 < t1 := lt_of_le_of_ne m.1.2 (fun e => by
    have : 0 ≤ f t0 := m.2
    rw [e] at this; exact bad this)
  have neg : ∀ s ∈ Ioc t0 t1, f s < 0 := by
    intro s hs
    by_contra c
    have : s ∈ A := ⟨⟨m.1.1.trans hs.1.le, hs.2⟩, not_lt.1 c⟩
    exact absurd (le_csSup Ab this) (not_le.2 hs.1)
  have sub' : Icc t0 t1 ⊆ Icc 0 t1 := Icc_subset_Icc m.1.1 le_rfl
  have mono : MonotoneOn f (Icc t0 t1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc _ _) (fc.mono sub')
      (fun s hs => ?_) (fun s hs => ?_)
    · rw [interior_Icc] at hs ⊢
      exact (hf s (sub (sub' (Ioo_subset_Icc_self hs)))).mono
        ((Ioo_subset_Icc_self.trans sub').trans sub)
    · rw [interior_Icc] at hs
      exact hg s (sub (sub' (Ioo_subset_Icc_self hs))) (neg s ⟨hs.1, hs.2.le⟩)
  have := mono ⟨le_rfl, lt.le⟩ ⟨lt.le, le_rfl⟩ lt.le
  have : 0 ≤ f t0 := m.2
  linarith

/-- The same with a linear lower bound on the derivative, of any sign of the constant. -/
lemma nonneg_of_lin {f g : ℝ → ℝ} {T : ℝ} (C : ℝ)
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (g t) (Icc 0 T) t) (h0 : 0 ≤ f 0)
    (hg : ∀ t ∈ Icc 0 T, f t < 0 → C * f t ≤ g t) : ∀ t ∈ Icc 0 T, 0 ≤ f t := by
  have d : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => Real.exp (-(C*t)) * f t)
      (Real.exp (-(C*t)) * (g t - C * f t)) (Icc 0 T) t := by
    intro t ht
    have e : HasDerivAt (fun t => Real.exp (-(C*t))) (Real.exp (-(C*t)) * (-C)) t := by
      simpa using (((hasDerivAt_id t).const_mul C).neg).exp
    refine (e.hasDerivWithinAt.mul (hf t ht)).congr_deriv ?_
    ring
  have := nonneg_of_deriv d (by simpa using h0) (fun t ht neg => by
    have fn : f t < 0 := by
      by_contra c
      exact absurd neg (not_lt.2 (mul_nonneg (Real.exp_pos _).le (not_lt.1 c)))
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (hg t ht fn)))
  intro t ht
  exact (mul_nonneg_iff_of_pos_left (Real.exp_pos _)).1 (this t ht)

/-! ### Bounded Lipschitz functions with explicit constants -/

def BL {X : Type*} [PseudoMetricSpace X] (M K : ℝ≥0) (g : X → ℝ) : Prop :=
  (∀ x, |g x| ≤ M) ∧ LipschitzWith K g

namespace BL
variable {X : Type*} [PseudoMetricSpace X] {M M' K K' : ℝ≥0} {f g : X → ℝ}

lemma const (c : ℝ) {M : ℝ≥0} (h : |c| ≤ M) : BL M 0 (fun _ : X => c) :=
  ⟨fun _ => h, LipschitzWith.const c⟩

lemma add (hf : BL M K f) (hg : BL M' K' g) : BL (M+M') (K+K') (fun x => f x + g x) :=
  ⟨fun x => (abs_add_le _ _).trans (by push_cast; exact add_le_add (hf.1 x) (hg.1 x)),
    hf.2.add hg.2⟩

lemma neg (hf : BL M K f) : BL M K (fun x => - f x) :=
  ⟨fun x => by rw [abs_neg]; exact hf.1 x, hf.2.neg⟩

lemma sub (hf : BL M K f) (hg : BL M' K' g) : BL (M+M') (K+K') (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma mul (hf : BL M K f) (hg : BL M' K' g) : BL (M*M') (M*K' + M'*K) (fun x => f x * g x) := by
  refine ⟨fun x => ?_, LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
  · rw [abs_mul, NNReal.coe_mul]
    exact mul_le_mul (hf.1 x) (hg.1 x) (abs_nonneg _) M.coe_nonneg
  · have a := hf.2.dist_le_mul x y
    have b := hg.2.dist_le_mul x y
    rw [Real.dist_eq] at a b ⊢
    have e : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul (hf.1 x) b (abs_nonneg _) M.coe_nonneg
    have h2 := mul_le_mul (hg.1 y) a (abs_nonneg _) M'.coe_nonneg
    push_cast
    nlinarith [h1, h2]

/-- Clip to `[0,a]`. -/
def cl (a x : ℝ) : ℝ := max 0 (min x a)

lemma cl_mem {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : 0 ≤ cl a x ∧ cl a x ≤ a :=
  ⟨le_max_left _ _, max_le ha (min_le_right _ _)⟩

lemma cl_id {a x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ a) : cl a x = x := by
  unfold cl; rw [min_eq_left h1, max_eq_right h0]

lemma cl_of_nonpos {a x : ℝ} (h : x ≤ 0) : cl a x = 0 := by
  unfold cl; exact max_eq_left ((min_le_left _ _).trans h)

lemma cl_of_ge {a x : ℝ} (ha : 0 ≤ a) (h : a ≤ x) : cl a x = a := by
  unfold cl; rw [min_eq_right h, max_eq_right ha]

lemma cl_le {a x : ℝ} (h : 0 ≤ x) : cl a x ≤ x := by
  unfold cl; exact max_le h (min_le_left _ _)

lemma clip {a : ℝ≥0} (hf : BL M K f) : BL a K (fun x => cl a (f x)) := by
  refine ⟨fun x => ?_, ?_⟩
  · have := cl_mem a.coe_nonneg (f x)
    rw [abs_of_nonneg this.1]; exact this.2
  · exact (hf.2.min_const _).const_max _

lemma cl_cont (a : ℝ) : Continuous (cl a) := by unfold cl; fun_prop

end BL
end B93


/-! # Stage 1: the Nash system for every N -/

open MeasureTheory Set Filter intervalIntegral
open scoped Topology NNReal

set_option linter.unusedVariables false

namespace B93
open BL

/-- The solution of `y' = -y^2/2`, `y 0 = al`. -/
noncomputable def yf (al τ : ℝ) : ℝ := al / (1 + al*τ/2)

lemma den_pos {al τ : ℝ} (ha : 0 < al) (h : 0 ≤ τ) : 0 < 1 + al*τ/2 := by positivity

lemma yf_pos {al τ : ℝ} (ha : 0 < al) (h : 0 ≤ τ) : 0 < yf al τ := div_pos ha (den_pos ha h)

lemma yf_le {al τ : ℝ} (ha : 0 < al) (h : 0 ≤ τ) : yf al τ ≤ al :=
  div_le_self ha.le (by have := mul_nonneg ha.le h; linarith)

lemma yf_zero (al : ℝ) : yf al 0 = al := by simp [yf]

lemma yf_deriv {al τ : ℝ} (ha : 0 < al) (h : 0 ≤ τ) :
    HasDerivAt (yf al) (-(yf al τ)^2/2) τ := by
  have d : HasDerivAt (fun t => 1 + al*t/2) (al/2) τ := by
    simpa using (((hasDerivAt_id τ).const_mul al).div_const 2).const_add 1
  have := (hasDerivAt_const τ al).div d (den_pos ha h).ne'
  refine this.congr_deriv ?_
  have := (den_pos ha h).ne'
  unfold yf; field_simp; ring

/-- What is true of the values at level `k`, given those at level `k-1` (`Vp`, `Wp`). -/
structure Lvl (al T f : ℝ) (k : ℕ) (Vp Wp V W : ℝ → ℝ) : Prop where
  cV : Continuous V
  cW : Continuous W
  V0 : V 0 = al * f
  W0 : W 0 = al
  dV : ∀ t ∈ Icc 0 T, HasDerivWithinAt V (-(k * (Wp t - Vp t) * (V t - Vp t))) (Icc 0 T) t
  dW : ∀ t ∈ Icc 0 T, HasDerivWithinAt W
    (-(W t - V t)^2/2 - k * (W t - V t) * (W t - Wp t)) (Icc 0 T) t
  bV : ∀ t ∈ Icc 0 T, 0 ≤ V t ∧ V t ≤ al
  bW : ∀ t ∈ Icc 0 T, 0 ≤ W t ∧ W t ≤ al
  Z0 : ∀ t ∈ Icc 0 T, 0 ≤ W t - V t
  Zy : ∀ t ∈ Icc 0 T, W t - V t ≤ yf al t
  D0 : ∀ t ∈ Icc 0 T, 0 ≤ V t - Vp t
  F0 : ∀ t ∈ Icc 0 T, 0 ≤ (Wp t - Vp t) - (W t - V t)
  E0 : ∀ t ∈ Icc 0 T, 0 ≤ W t - Wp t
  h0 : ∀ t ∈ Icc 0 T, 0 ≤ (W t - V t)/yf al t + V t/al - 1

/-- Level `0`: `V = 0`, `W = y`. -/
lemma level_zero (al T : ℝ) (ha : 0 < al) (hT : 0 ≤ T) :
    ∃ V W : ℝ → ℝ, Lvl al T 0 0 V W V W := by
  set W : ℝ → ℝ := fun t => yf al (max 0 (min t T)) with hW
  have cm : ∀ t : ℝ, 0 ≤ max 0 (min t T) := fun t => le_max_left _ _
  have id : ∀ t ∈ Icc 0 T, W t = yf al t := fun t ht => by
    simp only [hW]; rw [min_eq_left ht.2, max_eq_right ht.1]
  have cW : Continuous W := by
    have : Continuous (fun t : ℝ => 1 + al * max 0 (min t T) / 2) := by fun_prop
    exact continuous_const.div this (fun t => (den_pos ha (cm t)).ne')
  refine ⟨fun _ => 0, W, ?_⟩
  have z : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  constructor
  · exact continuous_const
  · exact cW
  · simp
  · rw [id 0 z, yf_zero]
  · intro t ht; simp [hasDerivWithinAt_const]
  · intro t ht
    have d := (yf_deriv (al := al) ha ht.1).hasDerivWithinAt (s := Icc 0 T)
    refine (d.congr id (id t ht)).congr_deriv ?_
    rw [id t ht]; simp
  · intro t ht; exact ⟨le_rfl, ha.le⟩
  · intro t ht; rw [id t ht]; exact ⟨(yf_pos ha ht.1).le, yf_le ha ht.1⟩
  · intro t ht; rw [id t ht, sub_zero]; exact (yf_pos ha ht.1).le
  · intro t ht; rw [id t ht, sub_zero]
  · intro t ht; simp
  · intro t ht; simp
  · intro t ht; simp
  · intro t ht; rw [id t ht, sub_zero, div_self (yf_pos ha ht.1).ne']; simp

/-- The truncated right side for the pair `(V_k, W_k)`. -/
noncomputable def pairF (al : ℝ) (k : ℕ) (Vp Wp : ℝ → ℝ) (s : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (-(k * cl al (Wp s - Vp s) * (cl al u.1 - cl al (Vp s))),
   -(cl al (cl al u.2 - cl al u.1))^2/2
     - k * cl al (cl al u.2 - cl al u.1) * (cl al u.2 - cl al (Wp s)))

lemma pair_car (al : ℝ) (ha : 0 < al) (k : ℕ) (Vp Wp : ℝ → ℝ) (cV : Continuous Vp)
    (cW : Continuous Wp) :
    (∃ K : ℝ≥0, ∃ C : ℝ, Car (pairF al k Vp Wp) K C) ∧
      Continuous (Function.uncurry (pairF al k Vp Wp)) := by
  set a : ℝ≥0 := al.toNNReal with haa
  have ea : (a:ℝ) = al := Real.coe_toNNReal al ha.le
  have c : Continuous (Function.uncurry (pairF al k Vp Wp)) := by
    unfold Function.uncurry pairF cl
    fun_prop
  refine ⟨?_, c⟩
  have k1 : |(k:ℝ)| ≤ ((k:ℝ≥0):ℝ) := by simp
  have cst : ∀ s : ℝ, |cl al s| ≤ (a:ℝ) := fun s => by
    have := cl_mem ha.le s
    rw [abs_of_nonneg this.1, ea]; exact this.2
  have h1 : BL a 1 (fun u : ℝ × ℝ => cl al u.1) := by
    have := cl_mem ha.le
    refine ⟨fun u => cst _, ?_⟩
    exact (LipschitzWith.prod_fst.min_const _).const_max _
  have h2 : BL a 1 (fun u : ℝ × ℝ => cl al u.2) := by
    refine ⟨fun u => cst _, ?_⟩
    exact (LipschitzWith.prod_snd.min_const _).const_max _
  have hz : BL a (1+1) (fun u : ℝ × ℝ => cl al (cl al u.2 - cl al u.1)) := by
    have := (h2.sub h1).clip (a := a)
    rwa [ea] at this
  have b1 : ∀ s : ℝ, ∃ M K : ℝ≥0, BL M K (fun u : ℝ × ℝ => (pairF al k Vp Wp s u).1) ∧
      M = k * a * (a + a) ∧ K = k * a * (0+1) + (a+a) * (k * 0 + a * 0) := by
    intro s
    have p := ((BL.const (X := ℝ × ℝ) (k:ℝ) k1).mul
      (BL.const (cl al (Wp s - Vp s)) (cst _))).mul (h1.sub (BL.const (cl al (Vp s)) (cst _)))
    refine ⟨_, _, p.neg, rfl, ?_⟩
    ring
  have half : |((1:ℝ)/2)| ≤ ((1:ℝ≥0):ℝ) := by norm_num
  have b2 : ∃ M K : ℝ≥0, ∀ s : ℝ, BL M K (fun u : ℝ × ℝ => (pairF al k Vp Wp s u).2) := by
    have p := fun s : ℝ => ((hz.mul hz).mul (BL.const (X := ℝ × ℝ) (1/2) half)).neg.sub
      (((BL.const (X := ℝ × ℝ) (k:ℝ) k1).mul hz).mul (h2.sub (BL.const (cl al (Wp s)) (cst _))))
    apply Exists.intro
    apply Exists.intro
    intro s
    have q := p s
    have e : (fun u : ℝ × ℝ => (pairF al k Vp Wp s u).2) = fun u =>
        -(cl al (cl al u.2 - cl al u.1) * cl al (cl al u.2 - cl al u.1) * (1/2))
        - (k:ℝ) * cl al (cl al u.2 - cl al u.1) * (cl al u.2 - cl al (Wp s)) := by
      funext u; simp only [pairF]; ring
    rw [e]; exact q
  obtain ⟨M2, K2, b2⟩ := b2
  set M1 := (k:ℝ≥0) * a * (a + a) with hM1
  set K1 := (k:ℝ≥0) * a * (0+1) + (a+a) * ((k:ℝ≥0) * 0 + a * 0) with hK1
  have b1' : ∀ s, BL M1 K1 (fun u : ℝ × ℝ => (pairF al k Vp Wp s u).1) := by
    intro s
    obtain ⟨M, K, h, eM, eK⟩ := b1 s
    rw [eM, eK] at h; exact h
  refine ⟨max K1 K2, max (M1:ℝ) M2, ⟨fun u => ?_, fun s => ?_, fun s => ?_⟩⟩
  · exact (c.comp (continuous_id.prodMk continuous_const)).stronglyMeasurable
  · exact (b1' s).2.prodMk (b2 s).2
  · rw [Prod.norm_def]
    exact max_le_max ((b1' s).1 0) ((b2 s).1 0)

/-- **Lemma 1, one step of the induction.** -/
lemma level_succ (al T f fp : ℝ) (ha : 0 < al) (hT : 0 ≤ T) (k : ℕ) (Vpp Wpp Vp Wp : ℝ → ℝ)
    (p : Lvl al T fp k Vpp Wpp Vp Wp) (hf : fp ≤ f) (hf1 : f ≤ 1) (hf0 : 0 ≤ f) :
    ∃ V W : ℝ → ℝ, Lvl al T f (k+1) Vp Wp V W := by
  obtain ⟨⟨K, C, car⟩, cont⟩ := pair_car al ha (k+1) Vp Wp p.cV p.cW
  obtain ⟨u, uc, ue⟩ := car.exists hT (al * f, al)
  have ud := fun t (ht : t ∈ Icc 0 T) => car.deriv cont uc ue ht
  have z : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have u0 : u 0 = (al * f, al) := by rw [ue 0 z, intervalIntegral.integral_same, add_zero]
  set V : ℝ → ℝ := fun t => (u t).1 with hV
  set W : ℝ → ℝ := fun t => (u t).2 with hW
  have cV : Continuous V := uc.fst
  have cW : Continuous W := uc.snd
  have V0 : V 0 = al * f := by simp [hV, u0]
  have W0 : W 0 = al := by simp [hW, u0]
  have dV : ∀ t ∈ Icc 0 T, HasDerivWithinAt V
      (-(((k+1:ℕ):ℝ) * cl al (Wp t - Vp t) * (cl al (V t) - cl al (Vp t)))) (Icc 0 T) t := by
    intro t ht
    have := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (ud t ht)
    exact this
  have dW : ∀ t ∈ Icc 0 T, HasDerivWithinAt W
      (-(cl al (cl al (W t) - cl al (V t)))^2/2
        - ((k+1:ℕ):ℝ) * cl al (cl al (W t) - cl al (V t)) * (cl al (W t) - cl al (Wp t)))
      (Icc 0 T) t := by
    intro t ht
    have := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (ud t ht)
    exact this
  -- values of the previous level
  have Zp0 := p.Z0
  have Zpy := p.Zy
  have Zpal : ∀ t ∈ Icc 0 T, Wp t - Vp t ≤ al := fun t ht => (Zpy t ht).trans (yf_le ha ht.1)
  have clZp : ∀ t ∈ Icc 0 T, cl al (Wp t - Vp t) = Wp t - Vp t := fun t ht =>
    cl_id (Zp0 t ht) (Zpal t ht)
  have clVp : ∀ t ∈ Icc 0 T, cl al (Vp t) = Vp t := fun t ht => cl_id (p.bV t ht).1 (p.bV t ht).2
  have clWp : ∀ t ∈ Icc 0 T, cl al (Wp t) = Wp t := fun t ht => cl_id (p.bW t ht).1 (p.bW t ht).2
  have kpos : (0:ℝ) ≤ ((k+1:ℕ):ℝ) := Nat.cast_nonneg _
  have af1 : al * f ≤ al := mul_le_of_le_one_right ha.le hf1
  -- bounds
  have Vlo : ∀ t ∈ Icc 0 T, 0 ≤ V t := by
    refine nonneg_of_deriv dV (by rw [V0]; exact mul_nonneg ha.le hf0) (fun t ht neg => ?_)
    rw [cl_of_nonpos neg.le, clZp t ht, clVp t ht, zero_sub]
    have := mul_nonneg (mul_nonneg kpos (Zp0 t ht)) (p.bV t ht).1
    linarith
  have Vhi : ∀ t ∈ Icc 0 T, 0 ≤ al - V t := by
    refine nonneg_of_deriv (fun t ht => (dV t ht).const_sub al) (by rw [V0]; linarith)
      (fun t ht neg => ?_)
    have : al ≤ V t := by linarith
    rw [cl_of_ge ha.le this, clZp t ht, clVp t ht, neg_neg]
    exact mul_nonneg (mul_nonneg kpos (Zp0 t ht)) (sub_nonneg.2 (p.bV t ht).2)
  have clV : ∀ t ∈ Icc 0 T, cl al (V t) = V t := fun t ht =>
    cl_id (Vlo t ht) (sub_nonneg.1 (Vhi t ht))
  have zzero : ∀ t ∈ Icc 0 T, W t ≤ V t → cl al (cl al (W t) - cl al (V t)) = 0 := by
    intro t ht h
    refine cl_of_nonpos (sub_nonpos.2 ?_)
    rw [clV t ht]
    exact max_le (Vlo t ht) ((min_le_left _ _).trans h)
  have Wlo : ∀ t ∈ Icc 0 T, 0 ≤ W t := by
    refine nonneg_of_deriv dW (by rw [W0]; exact ha.le) (fun t ht neg => ?_)
    rw [zzero t ht (neg.le.trans (Vlo t ht))]; simp
  have Whi : ∀ t ∈ Icc 0 T, 0 ≤ al - W t := by
    refine nonneg_of_deriv (fun t ht => (dW t ht).const_sub al) (by rw [W0]; simp)
      (fun t ht neg => ?_)
    have : al ≤ W t := by linarith
    have z0 := (cl_mem ha.le (cl al (W t) - cl al (V t))).1
    rw [cl_of_ge ha.le this, clWp t ht]
    rw [cl_of_ge ha.le this] at z0
    have h1 := mul_nonneg (mul_nonneg kpos z0) (sub_nonneg.2 (p.bW t ht).2)
    have h2 := sq_nonneg (cl al (al - cl al (V t)))
    linarith
  have clW : ∀ t ∈ Icc 0 T, cl al (W t) = W t := fun t ht =>
    cl_id (Wlo t ht) (sub_nonneg.1 (Whi t ht))
  have dZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => W t - V t)
      ((-(cl al (W t - V t))^2/2 - ((k+1:ℕ):ℝ) * cl al (W t - V t) * (W t - Wp t))
        - (-(((k+1:ℕ):ℝ) * (Wp t - Vp t) * (V t - Vp t)))) (Icc 0 T) t := by
    intro t ht
    refine ((dW t ht).sub (dV t ht)).congr_deriv ?_
    rw [clW t ht, clV t ht, clWp t ht, clVp t ht, clZp t ht]
  have D0 : ∀ t ∈ Icc 0 T, 0 ≤ V t - Vp t := by
    refine nonneg_of_deriv (g := fun t => -(((k+1:ℕ):ℝ) * (Wp t - Vp t) * (V t - Vp t))
      - -((k:ℝ) * (Wpp t - Vpp t) * (Vp t - Vpp t))) (fun t ht => ?_) ?_ (fun t ht neg => ?_)
    · refine ((dV t ht).sub (p.dV t ht)).congr_deriv ?_
      rw [clV t ht, clVp t ht, clZp t ht]
    · rw [V0, p.V0]
      exact sub_nonneg.2 (mul_le_mul_of_nonneg_left hf ha.le)
    · have h1 := mul_nonneg (mul_nonneg kpos (Zp0 t ht)) (neg_nonneg.2 neg.le)
      have h2 : 0 ≤ (k:ℝ) * (Wpp t - Vpp t) * (Vp t - Vpp t) := by
        have a1 : 0 ≤ Wpp t - Vpp t := (Zp0 t ht).trans (by have := p.F0 t ht; linarith)
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) a1) (p.D0 t ht)
      nlinarith [h1, h2]
  have Z0 : ∀ t ∈ Icc 0 T, 0 ≤ W t - V t := by
    refine nonneg_of_deriv dZ ?_ (fun t ht neg => ?_)
    · rw [W0, V0]; linarith
    · rw [cl_of_nonpos neg.le]
      have := mul_nonneg (mul_nonneg kpos (Zp0 t ht)) (D0 t ht)
      simp only [mul_zero, zero_mul, sub_zero, sub_neg_eq_add]
      linarith [show (-(0:ℝ)^2/2) = 0 by norm_num]
  have clZ : ∀ t ∈ Icc 0 T, cl al (W t - V t) = W t - V t := fun t ht =>
    cl_id (Z0 t ht) (by have := Vlo t ht; have := Whi t ht; linarith)
  -- the true equations
  have dV' : ∀ t ∈ Icc 0 T, HasDerivWithinAt V
      (-(((k+1:ℕ):ℝ) * (Wp t - Vp t) * (V t - Vp t))) (Icc 0 T) t := fun t ht => by
    refine (dV t ht).congr_deriv ?_
    rw [clV t ht, clVp t ht, clZp t ht]
  have dW' : ∀ t ∈ Icc 0 T, HasDerivWithinAt W
      (-(W t - V t)^2/2 - ((k+1:ℕ):ℝ) * (W t - V t) * (W t - Wp t)) (Icc 0 T) t := fun t ht => by
    refine (dW t ht).congr_deriv ?_
    rw [clW t ht, clV t ht, clWp t ht, clZ t ht]
  have dZ' : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => W t - V t)
      ((-(W t - V t)^2/2 - ((k+1:ℕ):ℝ) * (W t - V t) * (W t - Wp t))
        - (-(((k+1:ℕ):ℝ) * (Wp t - Vp t) * (V t - Vp t)))) (Icc 0 T) t := fun t ht =>
    (dW' t ht).sub (dV' t ht)
  -- derivative of the previous gap
  have dZp : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => Wp t - Vp t)
      ((-(Wp t - Vp t)^2/2 - (k:ℝ) * (Wp t - Vp t) * (Wp t - Wpp t))
        - (-((k:ℝ) * (Wpp t - Vpp t) * (Vp t - Vpp t)))) (Icc 0 T) t := fun t ht =>
    (p.dW t ht).sub (p.dV t ht)
  have kFp : ∀ t ∈ Icc 0 T, 0 ≤ (k:ℝ) * ((Wpp t - Vpp t) - (Wp t - Vp t))
      * ((Wp t - Vp t) + (Vp t - Vpp t)) := fun t ht =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (p.F0 t ht)) (add_nonneg (Zp0 t ht) (p.D0 t ht))
  have F0 : ∀ t ∈ Icc 0 T, 0 ≤ (Wp t - Vp t) - (W t - V t) := by
    refine nonneg_of_deriv (fun t ht => (dZp t ht).sub (dZ' t ht)) ?_ (fun t ht neg => ?_)
    · rw [W0, V0, p.W0, p.V0]
      have := mul_le_mul_of_nonneg_left hf ha.le
      linarith
    · have a0 : 0 ≤ ((Wp t - Vp t) + (W t - V t))/2
          + ((k+1:ℕ):ℝ) * ((W t - V t) + (V t - Vp t)) :=
        add_nonneg (div_nonneg (add_nonneg (Zp0 t ht) (Z0 t ht)) zero_le_two)
          (mul_nonneg kpos (add_nonneg (Z0 t ht) (D0 t ht)))
      have h1 := mul_nonneg a0 (neg_nonneg.2 neg.le)
      have h2 := kFp t ht
      push_cast at h1 h2 ⊢
      linarith
  have E0 : ∀ t ∈ Icc 0 T, 0 ≤ W t - Wp t := by
    refine nonneg_of_deriv (fun t ht => (dW' t ht).sub (p.dW t ht)) (by rw [W0, p.W0]; simp)
      (fun t ht neg => ?_)
    have h1 := mul_nonneg (mul_nonneg kpos (Z0 t ht)) (neg_nonneg.2 neg.le)
    have h2 : 0 ≤ ((Wp t - Vp t) + (W t - V t)) * ((Wp t - Vp t) - (W t - V t))/2 :=
      div_nonneg (mul_nonneg (add_nonneg (Zp0 t ht) (Z0 t ht)) (F0 t ht)) zero_le_two
    have h3 : 0 ≤ (k:ℝ) * (Wp t - Vp t) * (Wp t - Wpp t) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Zp0 t ht)) (p.E0 t ht)
    nlinarith [h1, h2, h3]
  have Zy : ∀ t ∈ Icc 0 T, W t - V t ≤ yf al t := fun t ht => by
    have := F0 t ht; have := Zpy t ht; linarith
  -- (e)
  have h0 : ∀ t ∈ Icc 0 T, 0 ≤ (W t - V t)/yf al t + V t/al - 1 := by
    set Z : ℝ → ℝ := fun t => W t - V t with hZ
    have dh : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => Z t / yf al t + V t / al - 1)
        (((-(Z t)^2/2 - ((k+1:ℕ):ℝ) * Z t * (W t - Wp t)
            - (-(((k+1:ℕ):ℝ) * (Wp t - Vp t) * (V t - Vp t)))) * yf al t
          - Z t * (-(yf al t)^2/2)) / (yf al t)^2
          + (-(((k+1:ℕ):ℝ) * (Wp t - Vp t) * (V t - Vp t))) / al) (Icc 0 T) t := by
      intro t ht
      have y := (yf_deriv (al := al) ha ht.1).hasDerivWithinAt (s := Icc 0 T)
      exact (((dZ' t ht).div y (yf_pos ha ht.1).ne').add ((dV' t ht).div_const al)).sub_const 1
    refine nonneg_of_deriv dh ?_ (fun t ht neg => ?_)
    · change 0 ≤ (W 0 - V 0)/yf al 0 + V 0/al - 1
      rw [W0, V0, yf_zero]
      have : (al - al*f)/al + al*f/al - 1 = 0 := by
        have := ha.ne'; field_simp; ring
      rw [this]
    · have yp := yf_pos ha ht.1
      have yl := yf_le ha ht.1
      set y := yf al t with hy
      set z := Z t / y with hz
      set d := (V t - Vp t)/al with hd
      set ff := (Wp t - Vp t)/y - z with hff
      set hp := (Wp t - Vp t)/y + Vp t/al - 1 with hhp
      have z0 : 0 ≤ z := div_nonneg (Z0 t ht) yp.le
      have z1 : z ≤ 1 := (div_le_one yp).2 (Zy t ht)
      have d0 : 0 ≤ d := div_nonneg (D0 t ht) ha.le
      have f0 : 0 ≤ ff := by
        rw [hff, hz, div_sub_div_same]; exact div_nonneg (F0 t ht) yp.le
      have hp0 : 0 ≤ hp := p.h0 t ht
      have zZ : Z t = z * y := by rw [hz, div_mul_cancel₀ _ yp.ne']
      have zW : Wp t - Vp t = (ff + z) * y := by
        rw [hff, sub_add_cancel, div_mul_cancel₀ _ yp.ne']
      have zD : V t - Vp t = d * al := by rw [hd, div_mul_cancel₀ _ ha.ne']
      have zE : W t - Wp t = z * y - (ff + z) * y + d * al := by
        rw [← zZ, ← zW, ← zD]; simp only [hZ]; ring
      have key : ((-(Z t)^2/2 - ((k+1:ℕ):ℝ) * Z t * (W t - Wp t)
            - (-(((k+1:ℕ):ℝ) * (Wp t - Vp t) * (V t - Vp t)))) * y
          - Z t * (-y^2/2)) / y^2
          + (-(((k+1:ℕ):ℝ) * (Wp t - Vp t) * (V t - Vp t))) / al
          = y * z * (1 - z)/2 + ((k+1:ℕ):ℝ) * y * z * (ff - d) + ((k+1:ℕ):ℝ) * ff * d * (al - y) := by
        rw [zE, zZ, zW, zD]
        have := ha.ne'; have := yp.ne'
        field_simp
        ring
      rw [key]
      have fd : ff - d = hp - (z + V t/al - 1) := by
        rw [hff, hhp, hd]; ring
      have negh : z + V t/al - 1 < 0 := neg
      have t1 : 0 ≤ y * z * (1 - z)/2 :=
        div_nonneg (mul_nonneg (mul_nonneg yp.le z0) (by linarith)) zero_le_two
      have t2 : 0 ≤ ((k+1:ℕ):ℝ) * y * z * (ff - d) :=
        mul_nonneg (mul_nonneg (mul_nonneg kpos yp.le) z0) (by rw [fd]; linarith)
      have t3 : 0 ≤ ((k+1:ℕ):ℝ) * ff * d * (al - y) :=
        mul_nonneg (mul_nonneg (mul_nonneg kpos f0) d0) (by linarith)
      linarith
  exact ⟨V, W, cV, cW, V0, W0, dV', dW', fun t ht => ⟨Vlo t ht, sub_nonneg.1 (Vhi t ht)⟩,
    fun t ht => ⟨Wlo t ht, sub_nonneg.1 (Whi t ht)⟩, Z0, Zy, D0, F0, E0, h0⟩

/-- **The values for every level**, for a non-decreasing sequence of terminal data `f`. -/
theorem levels (al T : ℝ) (ha : 0 < al) (hT : 0 ≤ T) (f : ℕ → ℝ) (fm : Monotone f) (f0 : f 0 = 0)
    (f1 : ∀ k, f k ≤ 1) :
    ∃ V W : ℕ → ℝ → ℝ, ∀ k, Lvl al T (f k) k (V (k-1)) (W (k-1)) (V k) (W k) := by
  have fnn : ∀ k, 0 ≤ f k := fun k => f0 ▸ fm (Nat.zero_le k)
  let Q : ℕ → ((ℝ → ℝ) × (ℝ → ℝ)) → Prop := fun k q =>
    ∃ Vp Wp, Lvl al T (f k) k Vp Wp q.1 q.2
  have start : ∃ q : (ℝ → ℝ) × (ℝ → ℝ), Lvl al T (f 0) 0 q.1 q.2 q.1 q.2 := by
    obtain ⟨V, W, h⟩ := level_zero al T ha hT
    exact ⟨(V, W), f0 ▸ h⟩
  have step : ∀ k (q : (ℝ → ℝ) × (ℝ → ℝ)), Q k q →
      ∃ r : (ℝ → ℝ) × (ℝ → ℝ), Lvl al T (f (k+1)) (k+1) q.1 q.2 r.1 r.2 := by
    rintro k q ⟨Vp, Wp, h⟩
    obtain ⟨V, W, h'⟩ := level_succ al T (f (k+1)) (f k) ha hT k Vp Wp q.1 q.2 h
      (fm k.le_succ) (f1 _) (fnn _)
    exact ⟨(V, W), h'⟩
  choose q0 hq0 using start
  choose nx hnx using step
  let S : (k : ℕ) → {q // Q k q} := fun k => Nat.rec (motive := fun k => {q // Q k q})
    ⟨q0, q0.1, q0.2, hq0⟩
    (fun k q => ⟨nx k q.1 q.2, q.1.1, q.1.2, hnx k q.1 q.2⟩) k
  refine ⟨fun k => (S k).1.1, fun k => (S k).1.2, fun k => ?_⟩
  cases k with
  | zero => exact hq0
  | succ k => exact hnx k (S k).1 (S k).2

/-! ## The N-player system of section 1 -/

/-- The full Nash system in symmetric form for `n` other players (`N = n+1`), terminal data `v k`
in state 0 and `w k` in state 1.  Time is `tau = T - t`.  `k` = number of others in state 1. -/
structure NashSys (T : ℝ) (n : ℕ) (v w : ℕ → ℝ) (V W : ℕ → ℝ → ℝ) : Prop where
  V0 : ∀ k ≤ n, V k 0 = v k
  W0 : ∀ k ≤ n, W k 0 = w k
  dV : ∀ k ≤ n, ∀ t ∈ Icc 0 T, HasDerivWithinAt (V k)
    (-(max (-(W k t - V k t)) 0)^2/2
      - k * max (W (k-1) t - V (k-1) t) 0 * (V k t - V (k-1) t)
      + ((n - k : ℕ) : ℝ) * max (-(W k t - V k t)) 0 * (V (k+1) t - V k t)) (Icc 0 T) t
  dW : ∀ k ≤ n, ∀ t ∈ Icc 0 T, HasDerivWithinAt (W k)
    (-(max (W k t - V k t) 0)^2/2
      - k * max (W k t - V k t) 0 * (W k t - W (k-1) t)
      + ((n - k : ℕ) : ℝ) * max (-(W (k+1) t - V (k+1) t)) 0 * (W (k+1) t - W k t)) (Icc 0 T) t

/-- The solution of the triangular system solves the full system. -/
lemma nash_of_levels {al T : ℝ} {n : ℕ} {f : ℕ → ℝ} {V W : ℕ → ℝ → ℝ}
    (h : ∀ k, Lvl al T (f k) k (V (k-1)) (W (k-1)) (V k) (W k)) :
    NashSys T n (fun k => al * f k) (fun _ => al) V W := by
  have neg : ∀ k, ∀ t ∈ Icc 0 T, max (-(W k t - V k t)) 0 = 0 := fun k t ht =>
    max_eq_right (neg_nonpos.2 ((h k).Z0 t ht))
  have pos : ∀ k, ∀ t ∈ Icc 0 T, max (W k t - V k t) 0 = W k t - V k t := fun k t ht =>
    max_eq_left ((h k).Z0 t ht)
  refine ⟨fun k _ => (h k).V0, fun k _ => (h k).W0, fun k _ t ht => ?_, fun k _ t ht => ?_⟩
  · refine ((h k).dV t ht).congr_deriv ?_
    rw [neg k t ht, pos (k-1) t ht]; ring
  · refine ((h k).dW t ht).congr_deriv ?_
    rw [neg (k+1) t ht, pos k t ht]; ring

/-! ### Uniqueness for the full system -/

section Uniq
variable (al : ℝ) (n : ℕ) (R : ℝ≥0)

abbrev St := (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)

/-- Component `k` (capped at `n`), truncated to `[-R, R]`. -/
noncomputable def gv (k : ℕ) (u : St n) : ℝ := cl (2*R) (u.1 ⟨min k n, by omega⟩ + R) - R
noncomputable def gw (k : ℕ) (u : St n) : ℝ := cl (2*R) (u.2 ⟨min k n, by omega⟩ + R) - R

noncomputable def fullF (_ : ℝ) (u : St n) : St n :=
  (fun k => -(max (-(gw n R k u - gv n R k u)) 0)^2/2
      - (k:ℕ) * max (gw n R (k-1) u - gv n R (k-1) u) 0 * (gv n R k u - gv n R (k-1) u)
      + ((n - k : ℕ) : ℝ) * max (-(gw n R k u - gv n R k u)) 0 * (gv n R (k+1) u - gv n R k u),
   fun k => -(max (gw n R k u - gv n R k u) 0)^2/2
      - (k:ℕ) * max (gw n R k u - gv n R k u) 0 * (gw n R k u - gw n R (k-1) u)
      + ((n - k : ℕ) : ℝ) * max (-(gw n R (k+1) u - gv n R (k+1) u)) 0
          * (gw n R (k+1) u - gw n R k u))

/-- Bounded and Lipschitz with some constants. -/
def BLx {X : Type*} [PseudoMetricSpace X] (g : X → ℝ) : Prop := ∃ M K, BL M K g

lemma BLx.const {X : Type*} [PseudoMetricSpace X] (c : ℝ) : BLx (fun _ : X => c) :=
  ⟨‖c‖₊, 0, BL.const c (by simp)⟩
lemma BLx.add {X : Type*} [PseudoMetricSpace X] {f g : X → ℝ} (hf : BLx f) (hg : BLx g) :
    BLx (fun x => f x + g x) := by
  obtain ⟨_, _, a⟩ := hf; obtain ⟨_, _, b⟩ := hg; exact ⟨_, _, a.add b⟩
lemma BLx.neg {X : Type*} [PseudoMetricSpace X] {f : X → ℝ} (hf : BLx f) :
    BLx (fun x => - f x) := by
  obtain ⟨_, _, a⟩ := hf; exact ⟨_, _, a.neg⟩
lemma BLx.sub {X : Type*} [PseudoMetricSpace X] {f g : X → ℝ} (hf : BLx f) (hg : BLx g) :
    BLx (fun x => f x - g x) := by
  obtain ⟨_, _, a⟩ := hf; obtain ⟨_, _, b⟩ := hg; exact ⟨_, _, a.sub b⟩
lemma BLx.mul {X : Type*} [PseudoMetricSpace X] {f g : X → ℝ} (hf : BLx f) (hg : BLx g) :
    BLx (fun x => f x * g x) := by
  obtain ⟨_, _, a⟩ := hf; obtain ⟨_, _, b⟩ := hg; exact ⟨_, _, a.mul b⟩
lemma BLx.pos {X : Type*} [PseudoMetricSpace X] {f : X → ℝ} (hf : BLx f) :
    BLx (fun x => max (f x) 0) := by
  obtain ⟨M, K, a⟩ := hf
  refine ⟨M, K, fun x => ?_, a.2.max_const 0⟩
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (a.1 x)) M.coe_nonneg
lemma BLx.sq {X : Type*} [PseudoMetricSpace X] {f : X → ℝ} (hf : BLx f) :
    BLx (fun x => (f x)^2) := by simpa only [pow_two] using hf.mul hf
lemma BLx.half {X : Type*} [PseudoMetricSpace X] {f : X → ℝ} (hf : BLx f) :
    BLx (fun x => f x / 2) := by simpa only [div_eq_mul_inv] using hf.mul (BLx.const _)

lemma BLx.coord (g : St n → ℝ) (hg : LipschitzWith 1 g) :
    BLx (fun u => cl (2*R) (g u + R) - R) := by
  have l : LipschitzWith 1 (fun u => cl (2*R) (g u + R) - R) := by
    have h1 : LipschitzWith 1 (fun u => g u + (R:ℝ)) := by
      refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
      rw [dist_add_right]; exact hg.dist_le_mul x y
    have h2 : LipschitzWith 1 (fun u => cl (2*R) (g u + R)) := (h1.min_const _).const_max _
    refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    rw [dist_sub_right]; exact h2.dist_le_mul x y
  refine ⟨R, 1, fun u => ?_, l⟩
  have := cl_mem (a := 2*(R:ℝ)) (mul_nonneg zero_le_two R.coe_nonneg) (g u + R)
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

lemma BLx_gv (k : ℕ) : BLx (gv n R k) := by
  refine BLx.coord n R _ ?_
  exact (LipschitzWith.eval _).comp LipschitzWith.prod_fst |>.weaken (by simp)
lemma BLx_gw (k : ℕ) : BLx (gw n R k) := by
  refine BLx.coord n R _ ?_
  exact (LipschitzWith.eval _).comp LipschitzWith.prod_snd |>.weaken (by simp)

lemma full_car : ∃ K : ℝ≥0, ∃ C : ℝ, Car (fullF n R) K C := by
  have z := fun k => (BLx_gw n R k).sub (BLx_gv n R k)
  have h1 : ∀ k : Fin (n+1), BLx (fun u => (fullF n R 0 u).1 k) := fun k =>
    ((((z k).neg.pos.sq.neg.half).sub
      (((BLx.const ((k:ℕ):ℝ)).mul (z ((k:ℕ)-1)).pos).mul
        ((BLx_gv n R k).sub (BLx_gv n R ((k:ℕ)-1))))).add
      (((BLx.const (((n - k : ℕ)):ℝ)).mul (z k).neg.pos).mul
        ((BLx_gv n R ((k:ℕ)+1)).sub (BLx_gv n R k))))
  have h2 : ∀ k : Fin (n+1), BLx (fun u => (fullF n R 0 u).2 k) := fun k =>
    ((((z k).pos.sq.neg.half).sub
      (((BLx.const ((k:ℕ):ℝ)).mul (z k).pos).mul
        ((BLx_gw n R k).sub (BLx_gw n R ((k:ℕ)-1))))).add
      (((BLx.const (((n - k : ℕ)):ℝ)).mul (z ((k:ℕ)+1)).neg.pos).mul
        ((BLx_gw n R ((k:ℕ)+1)).sub (BLx_gw n R k))))
  choose M1 K1 b1 using h1
  choose M2 K2 b2 using h2
  set K := max (Finset.univ.sup K1) (Finset.univ.sup K2) with hK
  set M := max (Finset.univ.sup M1) (Finset.univ.sup M2) with hM
  have nb : ∀ u, ‖fullF n R 0 u‖ ≤ (M:ℝ) := by
    intro u
    rw [Prod.norm_def]
    refine max_le ((pi_norm_le_iff_of_nonneg M.coe_nonneg).2 (fun k => ?_))
      ((pi_norm_le_iff_of_nonneg M.coe_nonneg).2 (fun k => ?_))
    · refine ((b1 k).1 u).trans (NNReal.coe_le_coe.2 ?_)
      exact (Finset.le_sup (Finset.mem_univ k)).trans (le_max_left _ _)
    · refine ((b2 k).1 u).trans (NNReal.coe_le_coe.2 ?_)
      exact (Finset.le_sup (Finset.mem_univ k)).trans (le_max_right _ _)
  have lp : LipschitzWith K (fullF n R 0) := by
    refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    rw [Prod.dist_eq]
    have c0 : 0 ≤ (K:ℝ) * dist x y := mul_nonneg K.coe_nonneg dist_nonneg
    refine max_le ((dist_pi_le_iff c0).2 (fun k => ?_)) ((dist_pi_le_iff c0).2 (fun k => ?_))
    · refine ((b1 k).2.dist_le_mul x y).trans
        (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 ?_) dist_nonneg)
      exact (Finset.le_sup (Finset.mem_univ k)).trans (le_max_left _ _)
    · refine ((b2 k).2.dist_le_mul x y).trans
        (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 ?_) dist_nonneg)
      exact (Finset.le_sup (Finset.mem_univ k)).trans (le_max_right _ _)
  exact ⟨K, M, ⟨fun u => stronglyMeasurable_const, fun _ => lp, fun _ => nb 0⟩⟩

end Uniq

/-- **Uniqueness**: two solutions of the full system agree on `[0,T]`. -/
theorem nash_unique {T : ℝ} (hT : 0 ≤ T) {n : ℕ} {v w : ℕ → ℝ} {V W V' W' : ℕ → ℝ → ℝ}
    (h : NashSys T n v w V W) (h' : NashSys T n v w V' W') :
    ∀ k ≤ n, ∀ t ∈ Icc 0 T, V k t = V' k t ∧ W k t = W' k t := by
  set u : (ℕ → ℝ → ℝ) → (ℕ → ℝ → ℝ) → ℝ → St n := fun V W t =>
    (fun k => V k (max 0 (min t T)), fun k => W k (max 0 (min t T))) with hu
  have cm : ∀ t : ℝ, max 0 (min t T) ∈ Icc 0 T := fun t =>
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have cid : ∀ t ∈ Icc 0 T, max 0 (min t T) = t := fun t ht => by
    rw [min_eq_left ht.2, max_eq_right ht.1]
  have cont : ∀ V W, NashSys T n v w V W → Continuous (u V W) := by
    intro V W h
    have c : ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 T) → Continuous (fun t => g (max 0 (min t T))) :=
      fun g hg => hg.comp_continuous (by fun_prop) cm
    refine Continuous.prodMk (continuous_pi fun k => ?_) (continuous_pi fun k => ?_)
    · exact c _ (fun t ht => (h.dV k (Nat.lt_succ_iff.1 k.2) t ht).continuousWithinAt)
    · exact c _ (fun t ht => (h.dW k (Nat.lt_succ_iff.1 k.2) t ht).continuousWithinAt)
  have c1 := cont V W h
  have c2 := cont V' W' h'
  obtain ⟨R1, hR1⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    c1.continuousOn
  obtain ⟨R2, hR2⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    c2.continuousOn
  set R : ℝ≥0 := (max R1 R2).toNNReal with hR
  obtain ⟨K, C, car⟩ := full_car n R
  have sol : ∀ V W, NashSys T n v w V W → (∀ t ∈ Icc 0 T, ‖u V W t‖ ≤ R) →
      ∀ t ∈ Icc 0 T, u V W t = u V W 0 + ∫ s in (0:ℝ)..t, fullF n R s (u V W s) := by
    intro V W h bd t ht
    have c := cont V W h
    have cc : Continuous (fun s => fullF n R s (u V W s)) :=
      (car.lip 0).continuous.comp c
    refine integral_of_deriv (T := T) (fun s hs => ?_) cc.continuousOn ht
    have inb : ∀ k ≤ n, |V k s| ≤ R ∧ |W k s| ≤ R := by
      intro k hk
      have b := bd s hs
      rw [Prod.norm_def, max_le_iff] at b
      have a1 := (norm_le_pi_norm (u V W s).1 ⟨k, Nat.lt_succ_of_le hk⟩).trans b.1
      have a2 := (norm_le_pi_norm (u V W s).2 ⟨k, Nat.lt_succ_of_le hk⟩).trans b.2
      simp only [hu, cid s hs, Real.norm_eq_abs] at a1 a2
      exact ⟨a1, a2⟩
    have trunc : ∀ x : ℝ, |x| ≤ R → cl (2*R) (x + R) - R = x := by
      intro x hx
      have := abs_le.1 hx
      rw [cl_id (by linarith [this.1]) (by linarith [this.2])]; ring
    have gV : ∀ k, gv n R k (u V W s) = V (min k n) s := by
      intro k
      unfold gv
      simp only [hu, cid s hs]
      exact trunc _ (inb _ (min_le_right _ _)).1
    have gW : ∀ k, gw n R k (u V W s) = W (min k n) s := by
      intro k
      unfold gw
      simp only [hu, cid s hs]
      exact trunc _ (inb _ (min_le_right _ _)).2
    have eu : ∀ x ∈ Icc 0 T, u V W x = (fun k : Fin (n+1) => V k x, fun k : Fin (n+1) => W k x) :=
      fun x hx => by simp only [hu, cid x hx]
    refine HasDerivWithinAt.congr ?_ eu (eu s hs)
    refine HasDerivWithinAt.prodMk (hasDerivWithinAt_pi.2 fun k => ?_)
      (hasDerivWithinAt_pi.2 fun k => ?_)
    · have kn : (k:ℕ) ≤ n := Nat.lt_succ_iff.1 k.2
      refine (h.dV k kn s hs).congr_deriv ?_
      have m1 : min (k:ℕ) n = k := min_eq_left kn
      have m0 : min ((k:ℕ)-1) n = (k:ℕ)-1 := min_eq_left (by omega)
      simp only [fullF, gV, gW, m1, m0]
      by_cases e : (k:ℕ) = n
      · simp [e]
      · have m2 : min ((k:ℕ)+1) n = (k:ℕ)+1 := min_eq_left (by omega)
        rw [m2]
    · have kn : (k:ℕ) ≤ n := Nat.lt_succ_iff.1 k.2
      refine (h.dW k kn s hs).congr_deriv ?_
      have m1 : min (k:ℕ) n = k := min_eq_left kn
      have m0 : min ((k:ℕ)-1) n = (k:ℕ)-1 := min_eq_left (by omega)
      simp only [fullF, gV, gW, m1, m0]
      by_cases e : (k:ℕ) = n
      · simp [e]
      · have m2 : min ((k:ℕ)+1) n = (k:ℕ)+1 := min_eq_left (by omega)
        rw [m2]
  have z : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have s1 := sol V W h (fun t ht => (hR1 t ht).trans
    ((le_max_left _ _).trans (Real.le_coe_toNNReal _)))
  have s2 := sol V' W' h' (fun t ht => (hR2 t ht).trans
    ((le_max_right _ _).trans (Real.le_coe_toNNReal _)))
  have e0 : u V' W' 0 = u V W 0 := by
    simp only [hu, cid 0 z]
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · have kn : (k:ℕ) ≤ n := Nat.lt_succ_iff.1 k.2
      simp only [h.V0 k kn, h'.V0 k kn]
    · have kn : (k:ℕ) ≤ n := Nat.lt_succ_iff.1 k.2
      simp only [h.W0 k kn, h'.W0 k kn]
  rw [e0] at s2
  intro k hk t ht
  have e := car.unique hT c1 c2 s1 s2 t ht
  have a1 := congr_fun (congr_arg Prod.fst e) ⟨k, Nat.lt_succ_of_le hk⟩
  have a2 := congr_fun (congr_arg Prod.snd e) ⟨k, Nat.lt_succ_of_le hk⟩
  simp only [hu, cid t ht] at a1 a2
  exact ⟨a1, a2⟩

end B93


/-! # Theorem A (centred costs, no noise): the finite system and the two front lemmas

`al = 2`, `T = 1`, `th = 10^-5`, `ep = 3 th`.  Time is `tau = 1 - t`. -/

open MeasureTheory Set Filter intervalIntegral
open scoped Topology NNReal

set_option linter.unusedVariables false

namespace B93
open BL

noncomputable def th : ℝ := 1/100000
noncomputable def ep : ℝ := 3/100000

/-- The interaction: non-increasing, `2` up to `0.99 th`, `ep` from `th` on. -/
structure Gfun (g : ℝ → ℝ) : Prop where
  anti : Antitone g
  cont : Continuous g
  low : ∀ x ≤ 99/100 * th, g x = 2
  high : ∀ x, th ≤ x → g x = ep

lemma Gfun.ge {g : ℝ → ℝ} (G : Gfun g) (x : ℝ) : ep ≤ g x := by
  have := G.anti (le_max_left x th)
  rwa [G.high _ (le_max_right _ _)] at this

lemma Gfun.le {g : ℝ → ℝ} (G : Gfun g) (x : ℝ) : g x ≤ 2 := by
  have := G.anti (min_le_left x (99/100*th))
  rwa [G.low _ (min_le_right _ _)] at this

/-- Lower barrier for `Z`. -/
noncomputable def ye (t : ℝ) : ℝ := yf ep t
/-- `exp (- ∫ ye)`. -/
noncomputable def qe (t : ℝ) : ℝ := 1/(1 + ep*t/2)^2

lemma ep_pos : (0:ℝ) < ep := by norm_num [ep]
lemma ye_pos {t : ℝ} (h : 0 ≤ t) : 0 < ye t := yf_pos ep_pos h
lemma ye_le {t : ℝ} (h : 0 ≤ t) : ye t ≤ ep := yf_le ep_pos h
lemma ye_le2 {t : ℝ} (h : 0 ≤ t) : ye t ≤ 2 := (ye_le h).trans (by norm_num [ep])
lemma ye_zero : ye 0 = ep := yf_zero _
lemma ye_deriv {t : ℝ} (h : 0 ≤ t) : HasDerivAt ye (-(ye t)^2/2) t := yf_deriv ep_pos h

lemma qe_deriv {t : ℝ} (h : 0 ≤ t) : HasDerivAt qe (-(ye t * qe t)) t := by
  have p := den_pos ep_pos h
  have d : HasDerivAt (fun t => 1 + ep*t/2) (ep/2) t := by
    simpa using (((hasDerivAt_id t).const_mul ep).div_const 2).const_add 1
  have := (hasDerivAt_const t (1:ℝ)).div (d.pow 2) (pow_ne_zero 2 p.ne')
  refine this.congr_deriv ?_
  have u0 := p.ne'
  simp only [ye, yf, qe, Pi.pow_apply]
  generalize 1 + ep*t/2 = u at u0 ⊢
  rw [show (2:ℕ)-1 = 1 from rfl]
  push_cast
  field_simp
  ring

/-! ### Linear relaxation towards the previous level -/

/-- Solution of `x' = -r (x - p)`, `x 0 = c`. -/
noncomputable def lin (r p : ℝ → ℝ) (c : ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(∫ s in (0:ℝ)..t, r s))
    * (c + ∫ s in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..s, r u) * (r s * p s))

lemma lin_zero (r p : ℝ → ℝ) (c : ℝ) : lin r p c 0 = c := by simp [lin]

lemma lin_deriv {r p : ℝ → ℝ} (hr : Continuous r) (hp : Continuous p) (c t : ℝ) :
    HasDerivAt (lin r p c) (-(r t * (lin r p c t - p t))) t := by
  have R : ∀ t, HasDerivAt (fun t => ∫ s in (0:ℝ)..t, r s) (r t) t := fun t =>
    hr.integral_hasStrictDerivAt 0 t |>.hasDerivAt
  have Rc : Continuous (fun t => ∫ s in (0:ℝ)..t, r s) :=
    continuous_iff_continuousAt.2 (fun t => (R t).continuousAt)
  have ic : Continuous (fun s => Real.exp (∫ u in (0:ℝ)..s, r u) * (r s * p s)) :=
    (Real.continuous_exp.comp Rc).mul (hr.mul hp)
  have I := (ic.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add c
  have := ((R t).neg.exp).mul I
  refine this.congr_deriv ?_
  unfold lin
  simp only [Pi.neg_apply]
  have e : Real.exp (-∫ s in (0:ℝ)..t, r s) * Real.exp (∫ u in (0:ℝ)..t, r u) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination (r t * p t) * e

lemma lin_cont {r p : ℝ → ℝ} (hr : Continuous r) (hp : Continuous p) (c : ℝ) :
    Continuous (lin r p c) :=
  continuous_iff_continuousAt.2 (fun t => (lin_deriv hr hp c t).continuousAt)

/-! ### One level -/

/-- Clamp time to `[0,1]`. -/
def tc (t : ℝ) : ℝ := max 0 (min t 1)
lemma tc_mem (t : ℝ) : tc t ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
lemma tc_id {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) : tc t = t := by
  unfold tc; rw [min_eq_left h.2, max_eq_right h.1]
lemma tc_cont : Continuous tc := by unfold tc; fun_prop

/-- Value in state 0: `V = -(ep h) A - B`. -/
noncomputable def Vf (h : ℝ) (A B : ℝ → ℝ) (t : ℝ) : ℝ := -(ep*h) * A t - B t

/-- The properties of level `k` given level `k-1`; `h = 1/(N-1)`, `kap` = first node with
`g = ep`. -/
structure Lv (g : ℝ → ℝ) (h : ℝ) (kap k : ℕ) (Z1 A1 B1 P1 Z A B P : ℝ → ℝ) : Prop where
  cZ : Continuous Z
  cA : Continuous A
  cB : Continuous B
  cP : Continuous P
  Z0 : Z 0 = g (k*h)
  A0 : A 0 = k
  B0 : B 0 = k*h*(g (k*h) - ep)
  P0 : P 0 = if k < kap then 1 else 0
  dA : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt A (-(k * Z1 t * (A t - A1 t))) (Icc 0 1) t
  dB : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt B (-(k * Z1 t * (B t - B1 t))) (Icc 0 1) t
  dP : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt P (-(k * Z1 t * (P t - P1 t))) (Icc 0 1) t
  dZ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt Z
    (-(Z t)^2/2 + k * (Z1 t - Z t) * (Z t + (Vf h A B t - Vf h A1 B1 t))) (Icc 0 1) t
  Zlo : ∀ t ∈ Icc (0:ℝ) 1, ye t ≤ Z t
  Zhi : ∀ t ∈ Icc (0:ℝ) 1, Z t ≤ 2
  Zmono : ∀ t ∈ Icc (0:ℝ) 1, Z t ≤ Z1 t
  H0 : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ Z t + (Vf h A B t - Vf h A1 B1 t)
  Dle : ∀ t ∈ Icc (0:ℝ) 1, Vf h A B t - Vf h A1 B1 t ≤ 2*th
  Am : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ A t - A1 t
  A_nn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ A t
  Aq : ∀ t ∈ Icc (0:ℝ) 1, A t ≤ k * qe t
  Bm : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ B t ∧ B t ≤ 2*th
  BP : ∀ t ∈ Icc (0:ℝ) 1, B t ≤ 2*th * P t
  Pm : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ P t ∧ P t ≤ 1
  T1 : ∀ t ∈ Icc (0:ℝ) 1, P t ≤ (100:ℝ)^kap / 100^k * (1 + 200*t)^k
  T2 : ∀ t ∈ Icc (0:ℝ) 1, P t ≤ Real.exp kap * (1 - (1 - Real.exp (-1)) * Real.exp (-(2*t)))^k
  T3 : kap < k → ∀ t ∈ Icc (0:ℝ) 1,
    P t ≤ 2*k*t * ((100:ℝ)^kap / 100^(k-1) * (1 + 200*t)^(k-1))

/-- `gam t = 1 - (1 - e^{-1}) e^{-2t}`. -/
noncomputable def gam (t : ℝ) : ℝ := 1 - (1 - Real.exp (-1)) * Real.exp (-(2*t))

lemma gam_mem {t : ℝ} (ht : 0 ≤ t) : Real.exp (-1) ≤ gam t ∧ gam t ≤ 1 := by
  have a : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have b : Real.exp (-(2*t)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have c := (Real.exp_pos (-(2*t))).le
  have d := mul_le_mul_of_nonneg_left b (sub_nonneg.2 a)
  have e := mul_nonneg (sub_nonneg.2 a) c
  unfold gam; constructor <;> linarith

lemma gam_deriv (t : ℝ) : HasDerivAt gam (2*(1 - gam t)) t := by
  have e : HasDerivAt (fun t => Real.exp (-(2*t))) (Real.exp (-(2*t)) * (-2)) t := by
    simpa using (((hasDerivAt_id t).const_mul 2).neg).exp
  have := ((e.const_mul (1 - Real.exp (-1))).const_sub 1)
  refine this.congr_deriv ?_
  unfold gam; ring

/-- Level `0`. -/
lemma lv_zero {g : ℝ → ℝ} (G : Gfun g) (h : ℝ) (kap : ℕ) (hk : 0 < kap) :
    ∃ Z A B P : ℝ → ℝ, Lv g h kap 0 Z A B P Z A B P := by
  set Z : ℝ → ℝ := fun t => yf 2 (tc t) with hZ
  have two : (0:ℝ) < 2 := two_pos
  have Zc : Continuous Z := by
    have : Continuous (fun t : ℝ => 1 + 2 * tc t / 2) := by
      have := tc_cont; fun_prop
    exact continuous_const.div this (fun t => (den_pos two (tc_mem t).1).ne')
  have id : ∀ t ∈ Icc (0:ℝ) 1, Z t = yf 2 t := fun t ht => by simp only [hZ, tc_id ht]
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have g0 : g 0 = 2 := G.low 0 (by norm_num [th])
  have ylo : ∀ t ∈ Icc (0:ℝ) 1, ye t ≤ yf 2 t := by
    intro t ht
    have h1 := ye_le ht.1
    have h2 : 1 ≤ yf 2 t := by
      unfold yf
      rw [one_le_div (den_pos two ht.1)]; linarith [ht.2]
    exact h1.trans (le_trans (by norm_num [ep]) h2)
  have V0 : ∀ t, Vf h (fun _ => 0) (fun _ => 0) t = 0 := fun t => by simp [Vf]
  refine ⟨Z, fun _ => 0, fun _ => 0, fun _ => 1, ?_⟩
  refine ⟨Zc, continuous_const, continuous_const, continuous_const, ?_, by simp, by simp,
    by simp [hk], fun t ht => by simp [hasDerivWithinAt_const],
    fun t ht => by simp [hasDerivWithinAt_const], fun t ht => by simp [hasDerivWithinAt_const],
    ?_, fun t ht => by rw [id t ht]; exact ylo t ht,
    fun t ht => by rw [id t ht]; exact yf_le two ht.1, fun t ht => le_rfl, ?_, ?_,
    fun t ht => by simp, fun t ht => by simp, fun t ht => by simp,
    fun t ht => ⟨le_rfl, by norm_num [th]⟩, fun t ht => by norm_num [th],
    fun t ht => ⟨zero_le_one, le_rfl⟩, ?_, ?_, fun c => absurd c (by omega)⟩
  · simp [id 0 z, yf_zero, g0]
  · intro t ht
    have d := (yf_deriv (al := 2) two ht.1).hasDerivWithinAt (s := Icc (0:ℝ) 1)
    refine (d.congr id (id t ht)).congr_deriv ?_
    rw [id t ht]; simp
  · intro t ht
    rw [V0, sub_zero, add_zero, id t ht]
    exact (yf_pos two ht.1).le
  · intro t ht; rw [V0, sub_zero]; norm_num [th]
  · intro t ht
    simp only [pow_zero, div_one, mul_one]
    exact one_le_pow₀ (by norm_num)
  · intro t ht
    simp only [pow_zero, mul_one]
    exact Real.one_le_exp (Nat.cast_nonneg _)

set_option maxHeartbeats 2000000 in
/-- **One step of the induction** (Lemma A without noise). -/
lemma lv_succ {g : ℝ → ℝ} (G : Gfun g) (h : ℝ) (h0 : 0 ≤ h) (kap k : ℕ)
    (kap_lo : th ≤ kap*h) (kap_hi : ∀ j : ℕ, j < kap → (j:ℝ)*h < th) (hk1 : ((k+1:ℕ):ℝ)*h ≤ 1)
    (Z2 A2 B2 P2 Z1 A1 B1 P1 : ℝ → ℝ) (p : Lv g h kap k Z2 A2 B2 P2 Z1 A1 B1 P1)
    (tail : th ≥ 0 → ((k+1:ℕ):ℝ)*h > 1/4 → ∀ P : ℝ → ℝ, (∀ t ∈ Icc (0:ℝ) 1,
      P t ≤ (100:ℝ)^kap / 100^(k+1) * (1 + 200*t)^(k+1) ∧
      P t ≤ Real.exp kap * (gam t)^(k+1) ∧
      (kap < k+1 → P t ≤ 2*((k+1:ℕ):ℝ)*t * ((100:ℝ)^kap / 100^k * (1 + 200*t)^k))) →
      (kap < k+1) ∧ ∀ t ∈ Icc (0:ℝ) 1, 2*th*P t ≤ ye t - ep * qe t) :
    ∃ Z A B P : ℝ → ℝ, Lv g h kap (k+1) Z1 A1 B1 P1 Z A B P := by
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  set K : ℝ := ((k+1:ℕ):ℝ) with hK
  have K0 : 0 ≤ K := Nat.cast_nonneg _
  set r : ℝ → ℝ := fun s => K * Z1 (tc s) with hr
  have rc : Continuous r := continuous_const.mul (p.cZ.comp tc_cont)
  have rid : ∀ t ∈ Icc (0:ℝ) 1, r t = K * Z1 t := fun t ht => by simp only [hr, tc_id ht]
  have Z1nn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ Z1 t := fun t ht => (ye_pos ht.1).le.trans (p.Zlo t ht)
  have r0 : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ r t := fun t ht => by
    rw [rid t ht]; exact mul_nonneg K0 (Z1nn t ht)
  have r2 : ∀ t ∈ Icc (0:ℝ) 1, r t ≤ 2*K := fun t ht => by
    rw [rid t ht]
    have := mul_le_mul_of_nonneg_left (p.Zhi t ht) K0
    linarith
  set c : ℝ := g (K*h) with hc
  set A := lin r A1 K with hA
  set B := lin r B1 (K*h*(c - ep)) with hB
  set P := lin r P1 (if k+1 < kap then 1 else 0) with hP
  have Ac : Continuous A := lin_cont rc p.cA _
  have Bc : Continuous B := lin_cont rc p.cB _
  have Pc : Continuous P := lin_cont rc p.cP _
  have A0 : A 0 = K := lin_zero _ _ _
  have B0 : B 0 = K*h*(c - ep) := lin_zero _ _ _
  have P0 : P 0 = if k+1 < kap then 1 else 0 := lin_zero _ _ _
  have dA' : ∀ t, HasDerivAt A (-(r t * (A t - A1 t))) t := lin_deriv rc p.cA _
  have dB' : ∀ t, HasDerivAt B (-(r t * (B t - B1 t))) t := lin_deriv rc p.cB _
  have dP' : ∀ t, HasDerivAt P (-(r t * (P t - P1 t))) t := lin_deriv rc p.cP _
  have dlin : ∀ (x x1 : ℝ → ℝ), (∀ t, HasDerivAt x (-(r t * (x t - x1 t))) t) →
      ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt x (-(K * Z1 t * (x t - x1 t))) (Icc 0 1) t := by
    intro x x1 d t ht
    refine (d t).hasDerivWithinAt.congr_deriv ?_
    rw [rid t ht]
  have dA := dlin A A1 dA'
  have dB := dlin B B1 dB'
  have dP := dlin P P1 dP'
  -- a comparison principle for the linear equation
  have cmp : ∀ (f s : ℝ → ℝ), (∀ t ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt f (-(r t * f t) + s t) (Icc 0 1) t) → 0 ≤ f 0 →
      (∀ t ∈ Icc (0:ℝ) 1, 0 ≤ s t) → ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f t := by
    intro f s d f0 s0
    refine nonneg_of_deriv d f0 (fun t ht neg => ?_)
    have := mul_nonneg (r0 t ht) (neg_nonneg.2 neg.le)
    have := s0 t ht
    linarith
  have kK : (k:ℝ) ≤ K := by rw [hK]; exact_mod_cast k.le_succ
  -- A
  have A1k : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ A t - A1 t := by
    refine cmp _ (fun t => (k:ℝ) * Z2 t * (A1 t - A2 t)) (fun t ht => ?_) ?_ (fun t ht => ?_)
    · refine ((dA t ht).sub (p.dA t ht)).congr_deriv ?_
      rw [rid t ht]; ring
    · rw [A0, p.A0]; linarith
    · have Z2nn : 0 ≤ Z2 t := (Z1nn t ht).trans (p.Zmono t ht)
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) Z2nn) (p.Am t ht)
  have Ann : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ A t := fun t ht => by
    have := A1k t ht; have := p.A_nn t ht; linarith
  have Aq : ∀ t ∈ Icc (0:ℝ) 1, A t ≤ K * qe t := by
    have := cmp (fun t => K * qe t - A t)
      (fun t => r t * (K * qe t - A1 t) - K * (ye t * qe t)) (fun t ht => ?_) ?_ (fun t ht => ?_)
    · intro t ht; have := this t ht; linarith
    · refine (((qe_deriv ht.1).hasDerivWithinAt.const_mul K).sub (dA t ht)).congr_deriv ?_
      rw [rid t ht]; ring
    · rw [A0]; simp [qe]
    · have q0 : 0 ≤ qe t := by unfold qe; positivity
      have h1 : qe t ≤ K * qe t - A1 t := by
        have := p.Aq t ht
        have e : K * qe t = (k:ℝ) * qe t + qe t := by rw [hK]; push_cast; ring
        linarith
      have h2 : ye t ≤ Z1 t := p.Zlo t ht
      have h3 : K * ye t ≤ r t := by rw [rid t ht]; exact mul_le_mul_of_nonneg_left h2 K0
      have h4 := mul_le_mul h3 h1 q0 (r0 t ht)
      linarith
  -- B and P
  have cK : ep ≤ c := G.ge _
  have nu0 : 0 ≤ K*h*(c - ep) := mul_nonneg (mul_nonneg K0 h0) (sub_nonneg.2 cK)
  have nu1 : K*h*(c - ep) ≤ 2*th * (if k+1 < kap then 1 else 0) := by
    split_ifs with hh
    · have a := kap_hi _ hh
      rw [← hK] at a
      have b : c - ep ≤ 2 := by
        have := G.le (K*h); have := ep_pos; rw [hc]; linarith
      have := mul_le_mul a.le b (sub_nonneg.2 cK) (by norm_num [th] : (0:ℝ) ≤ th)
      linarith
    · have a : th ≤ K*h := by
        refine kap_lo.trans (mul_le_mul_of_nonneg_right ?_ h0)
        rw [hK]; exact_mod_cast (not_lt.1 hh)
      rw [hc, G.high _ a]; simp
  have nu2 : K*h*(c - ep) ≤ 2*th := nu1.trans (by split_ifs <;> norm_num [th])
  have Bnn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ B t := by
    refine cmp B (fun t => r t * B1 t) (fun t ht => ?_) (by rw [B0]; exact nu0)
      (fun t ht => mul_nonneg (r0 t ht) (p.Bm t ht).1)
    refine (dB' t).hasDerivWithinAt.congr_deriv ?_
    ring
  have Bhi : ∀ t ∈ Icc (0:ℝ) 1, B t ≤ 2*th := by
    have := cmp (fun t => 2*th - B t) (fun t => r t * (2*th - B1 t)) (fun t ht => ?_)
      (by rw [B0]; linarith) (fun t ht => mul_nonneg (r0 t ht) (sub_nonneg.2 (p.Bm t ht).2))
    · intro t ht; have := this t ht; linarith
    · refine ((dB' t).const_sub (2*th)).hasDerivWithinAt.congr_deriv ?_
      ring
  have BP : ∀ t ∈ Icc (0:ℝ) 1, B t ≤ 2*th * P t := by
    have := cmp (fun t => 2*th * P t - B t) (fun t => r t * (2*th * P1 t - B1 t)) (fun t ht => ?_)
      (by rw [B0, P0]; linarith) (fun t ht => mul_nonneg (r0 t ht) (sub_nonneg.2 (p.BP t ht)))
    · intro t ht; have := this t ht; linarith
    · refine (((dP' t).const_mul (2*th)).sub (dB' t)).hasDerivWithinAt.congr_deriv ?_
      ring
  have Pnn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ P t := by
    refine cmp P (fun t => r t * P1 t) (fun t ht => ?_) (by rw [P0]; split_ifs <;> norm_num)
      (fun t ht => mul_nonneg (r0 t ht) (p.Pm t ht).1)
    refine (dP' t).hasDerivWithinAt.congr_deriv ?_
    ring
  have Phi : ∀ t ∈ Icc (0:ℝ) 1, P t ≤ 1 := by
    have := cmp (fun t => 1 - P t) (fun t => r t * (1 - P1 t)) (fun t ht => ?_)
      (by rw [P0]; split_ifs <;> norm_num)
      (fun t ht => mul_nonneg (r0 t ht) (sub_nonneg.2 (p.Pm t ht).2))
    · intro t ht; have := this t ht; linarith
    · refine ((dP' t).const_sub 1).hasDerivWithinAt.congr_deriv ?_
      ring
  -- tail bounds
  set C1 : ℝ := (100:ℝ)^kap / 100^(k+1) with hC1
  set C0 : ℝ := (100:ℝ)^kap / 100^k with hC0
  have C10 : 0 ≤ C1 := by positivity
  have CC : C0 = 100 * C1 := by rw [hC0, hC1, pow_succ]; field_simp
  have bpos : ∀ t : ℝ, 0 ≤ t → 0 < 1 + 200*t := fun t ht => by linarith
  have dpow : ∀ (m : ℕ) (t : ℝ), HasDerivAt (fun t : ℝ => (1 + 200*t)^m)
      (m * (1 + 200*t)^(m-1) * 200) t := by
    intro m t
    have d : HasDerivAt (fun t : ℝ => 1 + 200*t) 200 t := by
      simpa using ((hasDerivAt_id t).const_mul 200).const_add 1
    exact d.pow m
  have P01 : P 0 ≤ C1 := by
    rw [P0]; split_ifs with hh
    · rw [hC1, one_le_div (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) hh.le
    · exact C10
  have T1 : ∀ t ∈ Icc (0:ℝ) 1, P t ≤ C1 * (1 + 200*t)^(k+1) := by
    have := cmp (fun t => C1 * (1 + 200*t)^(k+1) - P t)
      (fun t => C1 * (((k+1:ℕ):ℝ) * (1 + 200*t)^k * 200)
        + r t * (C1 * (1 + 200*t)^(k+1) - P1 t)) (fun t ht => ?_) ?_ (fun t ht => ?_)
    · intro t ht; have := this t ht; linarith
    · refine (((dpow (k+1) t).const_mul C1).sub (dP' t)).hasDerivWithinAt.congr_deriv ?_
      simp only [Nat.add_sub_cancel]; ring
    · simpa using P01
    · have b0 := bpos t ht.1
      have a1 := p.T1 t ht
      rw [← hC0, CC] at a1
      have b1 : 1 ≤ 1 + 200*t := by linarith [ht.1]
      have m0 : 0 ≤ C1 * (1 + 200*t)^k := mul_nonneg C10 (pow_nonneg b0.le _)
      have h1 : C1 * (1 + 200*t)^(k+1) - P1 t ≥ -(100 * (C1 * (1 + 200*t)^k)) := by
        have h2 : 0 ≤ C1 * (1 + 200*t)^(k+1) := mul_nonneg C10 (pow_nonneg b0.le _)
        linarith
      have h3 := mul_le_mul_of_nonneg_left h1 (r0 t ht)
      have h4 := mul_le_mul_of_nonneg_right (r2 t ht) m0
      rw [← hK]
      nlinarith [h3, h4, mul_nonneg K0 m0]
  have T3 : kap < k+1 → ∀ t ∈ Icc (0:ℝ) 1, P t ≤ 2*K*t * (C0 * (1 + 200*t)^k) := by
    intro hh
    have := cmp (fun t => 2*K*t * (C0 * (1 + 200*t)^k) - P t)
      (fun t => 2*K * (C0 * (1 + 200*t)^k) + 2*K*t * (C0 * ((k:ℝ) * (1 + 200*t)^(k-1) * 200))
        + r t * (2*K*t * (C0 * (1 + 200*t)^k) - P1 t)) (fun t ht => ?_) ?_ (fun t ht => ?_)
    · intro t ht; have := this t ht; linarith
    · have d : HasDerivAt (fun t : ℝ => 2*K*t) (2*K) t := by
        simpa using (hasDerivAt_id t).const_mul (2*K)
      refine ((d.mul ((dpow k t).const_mul C0)).sub (dP' t)).hasDerivWithinAt.congr_deriv ?_
      ring
    · have : P 0 = 0 := by rw [P0, if_neg (by omega)]
      simp [this]
    · have b0 := bpos t ht.1
      have C00 : 0 ≤ C0 := by positivity
      have a1 := p.T1 t ht
      rw [← hC0] at a1
      have m0 : 0 ≤ C0 * (1 + 200*t)^k := mul_nonneg C00 (pow_nonneg b0.le _)
      have h0' : 0 ≤ 2*K*t := mul_nonneg (mul_nonneg zero_le_two K0) ht.1
      have h1 : 2*K*t * (C0 * (1 + 200*t)^k) - P1 t ≥ -(C0 * (1 + 200*t)^k) := by
        have := mul_nonneg h0' m0; linarith
      have h3 := mul_le_mul_of_nonneg_left h1 (r0 t ht)
      have h4 := mul_le_mul_of_nonneg_right (r2 t ht) m0
      have h5 : 0 ≤ 2*K*t * (C0 * ((k:ℝ) * (1 + 200*t)^(k-1) * 200)) :=
        mul_nonneg h0' (mul_nonneg C00 (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg b0.le _)) (by norm_num)))
      linarith
  have T2 : ∀ t ∈ Icc (0:ℝ) 1, P t ≤ Real.exp kap * (gam t)^(k+1) := by
    set E : ℝ := Real.exp kap with hE
    have E0 : 0 ≤ E := (Real.exp_pos _).le
    have := cmp (fun t => E * (gam t)^(k+1) - P t)
      (fun t => E * (((k+1:ℕ):ℝ) * (gam t)^k * (2*(1 - gam t)))
        + r t * (E * (gam t)^(k+1) - P1 t)) (fun t ht => ?_) ?_ (fun t ht => ?_)
    · intro t ht; have := this t ht; linarith
    · refine ((((gam_deriv t).pow (k+1)).const_mul E).sub (dP' t)).hasDerivWithinAt.congr_deriv ?_
      simp only [Nat.add_sub_cancel]; ring
    · have g0 : gam 0 = Real.exp (-1) := by simp [gam]
      rw [g0, P0, sub_nonneg]
      split_ifs with hh
      · rw [hE, ← Real.exp_nat_mul, ← Real.exp_add]
        refine Real.one_le_exp ?_
        have : ((k+1:ℕ):ℝ) ≤ kap := by exact_mod_cast hh.le
        linarith
      · exact mul_nonneg E0 (pow_nonneg (Real.exp_pos _).le _)
    · obtain ⟨g1, g2⟩ := gam_mem ht.1
      have gn : 0 ≤ gam t := (Real.exp_pos _).le.trans g1
      have a1 : P1 t ≤ E * (gam t)^k := p.T2 t ht
      have m0 : 0 ≤ E * (gam t)^k * (1 - gam t) :=
        mul_nonneg (mul_nonneg E0 (pow_nonneg gn _)) (sub_nonneg.2 g2)
      have h1 : E * (gam t)^(k+1) - P1 t ≥ -(E * (gam t)^k * (1 - gam t)) := by
        have : E * (gam t)^(k+1) = E * (gam t)^k - E * (gam t)^k * (1 - gam t) := by
          rw [pow_succ]; ring
        linarith
      have h3 := mul_le_mul_of_nonneg_left h1 (r0 t ht)
      have h4 := mul_le_mul_of_nonneg_right (r2 t ht) m0
      rw [← hK]
      linarith
  -- D = V - V1
  set D : ℝ → ℝ := fun t => Vf h A B t - Vf h A1 B1 t with hD
  have Dc : Continuous D := by
    have := p.cA; have := p.cB
    simp only [hD, Vf]; fun_prop
  have Dle : ∀ t ∈ Icc (0:ℝ) 1, D t ≤ 2*th := by
    intro t ht
    have h1 := mul_nonneg (mul_nonneg ep_pos.le h0) (A1k t ht)
    have h2 := Bnn t ht
    have h3 := (p.Bm t ht).2
    simp only [hD, Vf]; nlinarith [h1]
  have H1 : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ ye t + D t := by
    intro t ht
    have V1 : Vf h A1 B1 t ≤ 0 := by
      have := mul_nonneg (mul_nonneg ep_pos.le h0) (p.A_nn t ht)
      have := (p.Bm t ht).1
      simp only [Vf]; linarith
    have Dlo : -(ep*h) * A t - B t ≤ D t := by
      have : D t = -(ep*h) * A t - B t - Vf h A1 B1 t := rfl
      linarith
    have q0 : 0 ≤ qe t := by unfold qe; positivity
    have q1 : qe t ≤ 1 := by
      unfold qe
      rw [div_le_one (pow_pos (den_pos ep_pos ht.1) 2)]
      refine one_le_pow₀ ?_
      have := mul_nonneg ep_pos.le ht.1; linarith
    have hA' : ep*h * A t ≤ ep * (K*h) * qe t := by
      have := mul_le_mul_of_nonneg_left (Aq t ht) (mul_nonneg ep_pos.le h0)
      linarith
    by_cases big : K*h > 1/4
    · obtain ⟨_, tl⟩ := tail (by norm_num [th]) big P (fun s hs =>
        ⟨T1 s hs, T2 s hs, fun hh => T3 hh s hs⟩)
      have h1 := tl t ht
      have h2 := BP t ht
      have h3 : ep * (K*h) * qe t ≤ ep * qe t :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ep_pos.le hk1) q0
      linarith
    · have big' := not_lt.1 big
      have h1 : ep * (K*h) * qe t ≤ ep * (1/4) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left big' ep_pos.le) q1 q0 (by norm_num [ep])
      have h2 := Bhi t ht
      have h3 : ep * (999/1000) ≤ ye t := by
        unfold ye yf
        rw [le_div_iff₀ (den_pos ep_pos ht.1)]
        have h4 : ep * t ≤ 1/1000 := by
          have := mul_le_mul_of_nonneg_left ht.2 ep_pos.le
          have : ep * 1 ≤ 1/1000 := by norm_num [ep]
          linarith
        have := mul_le_mul_of_nonneg_left (show 999/1000 * (1 + ep*t/2) ≤ 1 by linarith) ep_pos.le
        linarith
      have e1 : ep = 3/100000 := rfl
      have e2 : th = 1/100000 := rfl
      rw [e1] at h1 h3 hA' Dlo
      rw [e2] at h2
      linarith
  -- the equation for Z
  set F : ℝ → ℝ → ℝ := fun s x =>
    -(cl 2 x)^2/2 + K * (Z1 (tc s) - cl 2 x) * (cl 2 x + D (tc s)) with hF
  have Fc : Continuous (Function.uncurry F) := by
    have := p.cZ; have := tc_cont
    unfold Function.uncurry; simp only [hF, cl]; fun_prop
  obtain ⟨MD, hMD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    Dc.continuousOn
  have car : ∃ L : ℝ≥0, ∃ C : ℝ, Car F L C := by
    set a : ℝ≥0 := 2 with ha
    have ea : (a:ℝ) = 2 := by simp [ha]
    have cs : ∀ x : ℝ, 0 ≤ cl 2 x ∧ cl 2 x ≤ 2 := cl_mem zero_le_two
    have hcl : BL a 1 (fun x : ℝ => cl 2 x) := by
      refine ⟨fun x => ?_, (LipschitzWith.id.min_const _).const_max _⟩
      rw [abs_of_nonneg (cs x).1, ea]; exact (cs x).2
    set M : ℝ≥0 := MD.toNNReal with hM
    have k1 : |K| ≤ ((k+1 : ℝ≥0):ℝ) := by
      rw [abs_of_nonneg K0, hK]; push_cast; exact le_rfl
    have half : |((1:ℝ)/2)| ≤ ((1:ℝ≥0):ℝ) := by norm_num
    have z1b : ∀ s, |Z1 (tc s)| ≤ (a:ℝ) := fun s => by
      rw [abs_of_nonneg (Z1nn _ (tc_mem s)), ea]; exact p.Zhi _ (tc_mem s)
    have db : ∀ s, |D (tc s)| ≤ (M:ℝ) := fun s =>
      (hMD _ (tc_mem s)).trans (Real.le_coe_toNNReal _)
    have pp : ∀ s : ℝ, ∃ M' L' : ℝ≥0, BL M' L' (F s) ∧
        M' = a*a*1 + (k+1)*(a+a)*(a+M) ∧
        L' = (a*a*0 + 1 * (a*1 + a*1)) + ((k+1)*(a+a)*(1+0) + (a+M)*((k+1)*(0+1) + (a+a)*0)) := by
      intro s
      have q := ((hcl.mul hcl).mul (BL.const (X := ℝ) (1/2) half)).neg.add
        (((BL.const (X := ℝ) K k1).mul ((BL.const (Z1 (tc s)) (z1b s)).sub hcl)).mul
          (hcl.add (BL.const (D (tc s)) (db s))))
      have e : F s = fun x => -(cl 2 x * cl 2 x * (1/2))
          + K * (Z1 (tc s) - cl 2 x) * (cl 2 x + D (tc s)) := by
        funext x; simp only [hF]; ring
      rw [e]
      exact ⟨_, _, q, rfl, rfl⟩
    set M' : ℝ≥0 := a*a*1 + (k+1)*(a+a)*(a+M)
    set L' : ℝ≥0 :=
      (a*a*0 + 1 * (a*1 + a*1)) + ((k+1)*(a+a)*(1+0) + (a+M)*((k+1)*(0+1) + (a+a)*0))
    have pp' : ∀ s, BL M' L' (F s) := fun s => by
      obtain ⟨M'', L'', q, e1, e2⟩ := pp s
      rw [e1, e2] at q; exact q
    refine ⟨L', M', ⟨fun x => ?_, fun s => (pp' s).2, fun s => (pp' s).1 0⟩⟩
    exact (Fc.comp (continuous_id.prodMk continuous_const)).stronglyMeasurable
  obtain ⟨L, C, car⟩ := car
  obtain ⟨Z, Zc, Ze⟩ := car.exists zero_le_one c
  have Z0 : Z 0 = c := by rw [Ze 0 z, intervalIntegral.integral_same, add_zero]
  have dZ0 : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt Z
      (-(cl 2 (Z t))^2/2 + K * (Z1 t - cl 2 (Z t)) * (cl 2 (Z t) + D t)) (Icc 0 1) t := by
    intro t ht
    refine (car.deriv Fc Zc Ze ht).congr_deriv ?_
    simp only [hF, tc_id ht]
  -- lower barrier
  have Zlo : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ Z t - ye t := by
    refine nonneg_of_lin (2*K + 2)
      (fun t ht => (dZ0 t ht).sub (ye_deriv ht.1).hasDerivWithinAt) ?_ (fun t ht neg => ?_)
    · rw [Z0, ye_zero, sub_nonneg]; exact G.ge _
    · have y0 := ye_pos ht.1
      have y2 := ye_le2 ht.1
      have Zy := p.Zlo t ht
      have Z12 := p.Zhi t ht
      have hH := H1 t ht
      rcases lt_or_ge (Z t) 0 with zn | zp
      · rw [cl_of_nonpos zn.le]
        have h1 : -(ye t) ≤ D t := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg K0 (Z1nn t ht))
        have h3 : K * Z1 t * ye t ≤ K * 2 * ye t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Z12 K0) y0.le
        have h4 : (2*K+2) * (Z t - ye t) ≤ (2*K+2) * (- ye t) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h5 := sq_nonneg (ye t)
        have h6 : 0 ≤ K * ye t := mul_nonneg K0 y0.le
        nlinarith [h2, h3, h4, h5, h6, y0]
      · have zy : Z t < ye t := by linarith
        rw [cl_id zp (zy.le.trans y2)]
        have h1 : (Z1 t - Z t) * (Z t - ye t) ≤ (Z1 t - Z t) * (Z t + D t) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h2 := mul_le_mul_of_nonneg_left h1 K0
        have h3 : (Z1 t - Z t) * K ≤ 2 * K := mul_le_mul_of_nonneg_right (by linarith) K0
        have h4 := mul_le_mul_of_nonpos_right h3 neg.le
        have h5 : (2:ℝ) * (Z t - ye t) ≤ -((Z t)^2 - (ye t)^2)/2 := by
          have : 0 ≤ (ye t - Z t) * (Z t + ye t) := mul_nonneg (by linarith) (by linarith)
          have e : -((Z t)^2 - (ye t)^2)/2 = (ye t - Z t) * (Z t + ye t)/2 := by ring
          linarith only [this, e, neg]
        nlinarith [h2, h4, h5]
  -- upper barrier: the previous level
  have Zmono : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ Z1 t - Z t := by
    refine nonneg_of_deriv (fun t ht => (p.dZ t ht).sub (dZ0 t ht)) ?_ (fun t ht neg => ?_)
    · rw [p.Z0, Z0, sub_nonneg]
      exact G.anti (mul_le_mul_of_nonneg_right kK h0)
    · have Z1y := p.Zlo t ht
      have Z12 := p.Zhi t ht
      have lt : Z1 t < Z t := by linarith
      have c1 : Z1 t ≤ cl 2 (Z t) := by
        unfold cl; exact le_max_of_le_right (le_min lt.le Z12)
      have src : 0 ≤ (k:ℝ) * (Z2 t - Z1 t) * (Z1 t + (Vf h A1 B1 t - Vf h A2 B2 t)) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (p.Zmono t ht))) (p.H0 t ht)
      have h1 : 0 ≤ cl 2 (Z t) + D t := by
        have := H1 t ht; linarith
      have h2 := mul_nonneg (mul_nonneg K0 (sub_nonneg.2 c1)) h1
      have Z1n := Z1nn t ht
      have h3 : (Z1 t)^2 ≤ (cl 2 (Z t))^2 := pow_le_pow_left₀ Z1n c1 2
      nlinarith [src, h2, h3]
  have Zlo' : ∀ t ∈ Icc (0:ℝ) 1, ye t ≤ Z t := fun t ht => sub_nonneg.1 (Zlo t ht)
  have Zmono' : ∀ t ∈ Icc (0:ℝ) 1, Z t ≤ Z1 t := fun t ht => sub_nonneg.1 (Zmono t ht)
  have Zhi : ∀ t ∈ Icc (0:ℝ) 1, Z t ≤ 2 := fun t ht => (Zmono' t ht).trans (p.Zhi t ht)
  have clZ : ∀ t ∈ Icc (0:ℝ) 1, cl 2 (Z t) = Z t := fun t ht =>
    cl_id ((ye_pos ht.1).le.trans (Zlo' t ht)) (Zhi t ht)
  have dZ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt Z
      (-(Z t)^2/2 + K * (Z1 t - Z t) * (Z t + D t)) (Icc 0 1) t := fun t ht => by
    refine (dZ0 t ht).congr_deriv ?_
    rw [clZ t ht]
  refine ⟨Z, A, B, P, ⟨Zc, Ac, Bc, Pc, Z0, A0, B0, P0, dA, dB, dP, dZ, Zlo', Zhi, Zmono', ?_,
    Dle, A1k, Ann, Aq, fun t ht => ⟨Bnn t ht, Bhi t ht⟩, BP, fun t ht => ⟨Pnn t ht, Phi t ht⟩,
    T1, T2, fun hh t ht => ?_⟩⟩
  · intro t ht
    have := H1 t ht; have := Zlo' t ht
    change 0 ≤ Z t + D t
    linarith
  · simpa only [Nat.add_sub_cancel] using T3 hh t ht

end B93


/-! # All levels for `N` large, Lemma B (the front barely moves), and the Nash system -/

open MeasureTheory Set Filter
open scoped Topology NNReal

set_option linter.unusedVariables false

namespace B93
open BL

/-- First node with `g = ep`. -/
noncomputable def kp (n : ℕ) : ℕ := ⌈th * n⌉₊
/-- Top of the window used for the dynamics. -/
noncomputable def kb (n : ℕ) : ℕ := ⌊205/100 * (kp n : ℝ)⌋₊

lemma kp_ge (n : ℕ) : th * n ≤ kp n := Nat.le_ceil _
lemma kp_lt (n : ℕ) : (kp n : ℝ) < th * n + 1 := by
  refine Nat.ceil_lt_add_one (mul_nonneg ?_ (Nat.cast_nonneg _))
  norm_num [th]
lemma kp_pos {n : ℕ} (hn : 0 < n) : 0 < kp n := by
  refine Nat.ceil_pos.2 (mul_pos ?_ (by exact_mod_cast hn))
  norm_num [th]

/-- The tail estimate needed to keep `ye + D >= 0`. -/
lemma tail_small : ∃ M0 : ℕ, ∀ m : ℕ, M0 ≤ m →
    10000 * ((m:ℝ) * (1/25)^m) ≤ 1/1000000 ∧ 3 * (93/100:ℝ)^m ≤ 1/1000000/200 := by
  have a : Tendsto (fun m : ℕ => 10000 * ((m:ℝ) * (1/25:ℝ)^m)) atTop (𝓝 (10000 * 0)) :=
    (tendsto_self_mul_const_pow_of_lt_one (by norm_num) (by norm_num)).const_mul _
  have b : Tendsto (fun m : ℕ => 3 * (93/100:ℝ)^m) atTop (𝓝 (3 * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
  rw [mul_zero] at a b
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((a.eventually_le_const (by norm_num : (0:ℝ) < 1/1000000)).and
    (b.eventually_le_const (by norm_num : (0:ℝ) < 1/1000000/200)))
  exact ⟨M, hM⟩

lemma exp_small : Real.exp (4*th) ≤ 1001/1000 := by
  have h := Real.abs_exp_sub_one_le (x := 4*th) (by norm_num [th, abs_le])
  have := (abs_le.1 h).2
  rw [abs_of_nonneg (by norm_num [th] : (0:ℝ) ≤ 4*th)] at this
  have e : th = 1/100000 := rfl
  rw [e] at this ⊢
  linarith

lemma gam_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : gam t ≤ 92/100 := by
  have a := Real.exp_neg_one_lt_d9
  have b := Real.exp_neg_one_gt_d9
  have c : Real.exp (-2) ≤ Real.exp (-(2*t)) := Real.exp_le_exp.2 (by linarith)
  have d : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
    rw [← Real.exp_add]; norm_num
  have e : (135/1000 : ℝ) ≤ Real.exp (-(2*t)) := by
    refine le_trans ?_ c
    rw [d]; nlinarith
  unfold gam
  have f : (63/100 : ℝ) ≤ 1 - Real.exp (-1) := by linarith
  nlinarith [mul_le_mul f e (by norm_num) (by linarith)]

lemma tail_ok : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ k : ℕ, ((k+1:ℕ):ℝ) * (1/n) > 1/4 →
    ∀ P : ℝ → ℝ, (∀ t ∈ Icc (0:ℝ) 1,
      P t ≤ (100:ℝ)^(kp n) / 100^(k+1) * (1 + 200*t)^(k+1) ∧
      P t ≤ Real.exp (kp n) * (gam t)^(k+1) ∧
      (kp n < k+1 → P t ≤ 2*((k+1:ℕ):ℝ)*t * ((100:ℝ)^(kp n) / 100^k * (1 + 200*t)^k))) →
      (kp n < k+1) ∧ ∀ t ∈ Icc (0:ℝ) 1, 2*th*P t ≤ ye t - ep * qe t := by
  obtain ⟨M0, hM⟩ := tail_small
  refine ⟨4*M0 + 10000, fun n hn k big P hP => ?_⟩
  set m := k+1 with hm
  have npos : (0:ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have big' : (n:ℝ) < 4 * m := by
    have := big
    rw [gt_iff_lt, mul_one_div, lt_div_iff₀ npos] at this
    linarith
  have bigN : n < 4*m := by exact_mod_cast big'
  have m0 : M0 ≤ m := by omega
  have m2500 : 2500 ≤ m := by omega
  have kpm : ((kp n : ℕ):ℝ) ≤ 4*th*m + 1 := by
    have := (kp_lt n).le
    have h2 := mul_le_mul_of_nonneg_left big'.le (show (0:ℝ) ≤ th by norm_num [th])
    linarith
  have kpN : 7 * kp n ≤ m + 7 := by
    have : (7:ℝ) * (kp n : ℝ) ≤ (m:ℝ) + 7 := by
      have h1 : 28*th*(m:ℝ) ≤ m := by
        have e : th = 1/100000 := rfl
        have : (0:ℝ) ≤ m := Nat.cast_nonneg _
        rw [e]; linarith
      linarith
    exact_mod_cast this
  have lt : kp n < m := by omega
  refine ⟨lt, fun t ht => ?_⟩
  obtain ⟨_, h2, h3⟩ := hP t ht
  obtain ⟨s1, s2⟩ := hM m m0
  have Pt : P t ≤ t / 1000000 := by
    rcases le_or_gt t (1/200) with c | c
    · refine (h3 lt).trans ?_
      have p1 : (1 + 200*t)^k ≤ (2:ℝ)^k :=
        pow_le_pow_left₀ (by linarith [ht.1]) (by linarith) _
      have p2 : (100:ℝ)^(kp n) ≤ 100 * 2^m := by
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (kp_pos (n := n) (by omega))
        rw [hj, pow_succ, zero_add, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have q : (100:ℝ)^j ≤ 2^(7*j) := by
          rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
        exact q.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      have p3 : (100:ℝ)^(kp n) / 100^k * (1 + 200*t)^k ≤ 5000 * (1/25)^m := by
        have e : (100 * 2^m : ℝ) / 100^k * 2^k = 5000 * (1/25)^m := by
          rw [show (1/25 : ℝ) = 2*2/100 by norm_num, hm, pow_succ, div_pow, mul_pow, pow_succ,
            pow_succ]
          have : (100:ℝ)^k ≠ 0 := by positivity
          field_simp
          ring
        rw [← e]
        exact mul_le_mul (div_le_div_of_nonneg_right p2 (by positivity)) p1
          (pow_nonneg (by linarith [ht.1]) _) (by positivity)
      have p4 := mul_le_mul_of_nonneg_left p3 (show 0 ≤ 2*(m:ℝ)*t from
        mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) ht.1)
      refine p4.trans ?_
      have p5 := mul_le_mul_of_nonneg_left s1 ht.1
      calc 2*(m:ℝ)*t * (5000 * (1/25)^m) = t * (10000 * ((m:ℝ) * (1/25)^m)) := by ring
        _ ≤ t * (1/1000000) := p5
        _ = t / 1000000 := by ring
    · refine h2.trans ?_
      have e1 : Real.exp (kp n) ≤ 3 * (1001/1000)^m := by
        have a1 : Real.exp (kp n) ≤ Real.exp (1 + (m:ℝ) * (4*th)) :=
          Real.exp_le_exp.2 (by linarith)
        rw [Real.exp_add, Real.exp_nat_mul] at a1
        refine a1.trans (mul_le_mul Real.exp_one_lt_three.le
          (pow_le_pow_left₀ (Real.exp_pos _).le exp_small _) (by positivity) (by norm_num))
      have gn : 0 ≤ gam t := (Real.exp_pos _).le.trans (gam_mem ht.1).1
      have e2 := pow_le_pow_left₀ gn (gam_one ht.1 ht.2) m
      have e3 := mul_le_mul e1 e2 (pow_nonneg gn _) (by positivity)
      have e4 : 3 * (1001/1000:ℝ)^m * (92/100)^m ≤ 3 * (93/100)^m := by
        rw [mul_assoc, ← mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
          (by norm_num)
      linarith
  have x0 : 0 ≤ ep*t/2 := by
    have := mul_nonneg ep_pos.le ht.1; linarith
  have x1 : ep*t/2 ≤ 1/1000 := by
    have := mul_le_mul_of_nonneg_left ht.2 ep_pos.le
    have : ep * 1 ≤ 1/1000 := by norm_num [ep]
    linarith
  have gap : ep * (ep*t/2) * (99/100) ≤ ye t - ep * qe t := by
    have u0 : 0 < 1 + ep*t/2 := by linarith
    have e : ye t - ep * qe t = ep * (ep*t/2) / (1 + ep*t/2)^2 := by
      unfold ye yf qe
      generalize hx : ep*t/2 = x at u0 ⊢
      have := u0.ne'
      field_simp
      ring
    rw [e, le_div_iff₀ (pow_pos u0 2)]
    have : (1 + ep*t/2)^2 ≤ 100/99 :=
      (pow_le_pow_left₀ u0.le (show 1 + ep*t/2 ≤ 1001/1000 by linarith) 2).trans (by norm_num)
    have h1 := mul_le_mul_of_nonneg_left this (mul_nonneg ep_pos.le x0)
    linarith only [h1]
  have h4 := mul_le_mul_of_nonneg_left Pt (show (0:ℝ) ≤ 2*th by norm_num [th])
  refine h4.trans (le_trans ?_ gap)
  have e1 : ep = 3/100000 := rfl
  have e2 : th = 1/100000 := rfl
  rw [e1, e2]
  linarith [ht.1]

/-- Level `k` relates the quadruple `k-1` to the quadruple `k`. -/
def LvAt (g : ℝ → ℝ) (n : ℕ) (Z A B P : ℕ → ℝ → ℝ) (k : ℕ) : Prop :=
  Lv g (1/n) (kp n) k (Z (k-1)) (A (k-1)) (B (k-1)) (P (k-1)) (Z k) (A k) (B k) (P k)

/-- **All levels `k <= n = N-1`, for `N` large.** -/
theorem levelsA : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → 0 < n ∧ ∀ g : ℝ → ℝ, Gfun g →
    ∃ Z A B P : ℕ → ℝ → ℝ, ∀ k ≤ n, LvAt g n Z A B P k := by
  obtain ⟨n0, h0⟩ := tail_ok
  refine ⟨n0 + 1, fun n hn => ⟨by omega, fun g G => ?_⟩⟩
  have npos : 0 < n := by omega
  have nR : (0:ℝ) < n := by exact_mod_cast npos
  have hh : (0:ℝ) ≤ 1/n := by positivity
  have lo : th ≤ (kp n : ℝ) * (1/n) := by
    rw [mul_one_div, le_div_iff₀ nR]; exact kp_ge n
  have hi : ∀ j : ℕ, j < kp n → (j:ℝ) * (1/n) < th := by
    intro j hj
    rw [mul_one_div, div_lt_iff₀ nR]
    exact Nat.lt_ceil.1 hj
  let Q := (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)
  let R : ℕ → Q → Q → Prop := fun k p q =>
    Lv g (1/n) (kp n) k p.1 p.2.1 p.2.2.1 p.2.2.2 q.1 q.2.1 q.2.2.1 q.2.2.2
  have start : ∃ q : Q, R 0 q q := by
    obtain ⟨Z, A, B, P, h⟩ := lv_zero G (1/n) (kp n) (kp_pos npos)
    exact ⟨(Z, A, B, P), h⟩
  have step : ∀ (k : ℕ) (q : Q), (k ≤ n → ∃ p, R k p q) → ∃ r : Q, k+1 ≤ n → R (k+1) q r := by
    intro k q hq
    by_cases c : k+1 ≤ n
    · obtain ⟨p, hp⟩ := hq (by omega)
      have k1 : ((k+1:ℕ):ℝ) * (1/n) ≤ 1 := by
        rw [mul_one_div, div_le_one nR]; exact_mod_cast c
      obtain ⟨Z, A, B, P, h⟩ := lv_succ G (1/n) hh (kp n) k lo hi k1 _ _ _ _ _ _ _ _ hp
        (fun _ big P hP => h0 n (by omega) k big P hP)
      exact ⟨(Z, A, B, P), fun _ => h⟩
    · exact ⟨q, fun h => absurd h c⟩
  choose q0 hq0 using start
  choose nx hnx using step
  let S : (k : ℕ) → {q : Q // k ≤ n → ∃ p, R k p q} := fun k =>
    Nat.rec (motive := fun k => {q : Q // k ≤ n → ∃ p, R k p q})
      ⟨q0, fun _ => ⟨q0, hq0⟩⟩
      (fun k q => ⟨nx k q.1 q.2, fun h => ⟨q.1, hnx k q.1 q.2 h⟩⟩) k
  refine ⟨fun k => (S k).1.1, fun k => (S k).1.2.1, fun k => (S k).1.2.2.1,
    fun k => (S k).1.2.2.2, fun k hk => ?_⟩
  cases k with
  | zero => exact hq0
  | succ k => exact hnx k (S k).1 (S k).2 hk

/-! ## Lemma B -/

noncomputable def wk (n k : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-(21/2 * ((k:ℝ) - kp n) - 4 * kb n * t))

lemma lam_bound : (1/40000 : ℝ) ≤ Real.exp (-(21/2)) := by
  have h : Real.exp (21/2) ≤ 40000 := by
    have a : Real.exp (21/2) ^ 2 ≤ 40000^2 := by
      have e : Real.exp (21/2) ^ 2 = Real.exp 1 ^ 21 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      rw [e]
      refine (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 21).trans ?_
      norm_num
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) a
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (Real.exp_pos _) h

lemma wk_succ (n k : ℕ) (t : ℝ) : wk n k t = wk n (k+1) t * Real.exp (21/2) := by
  unfold wk; rw [← Real.exp_add]; congr 1; push_cast; ring

/-- **Lemma B**: ahead of the front `Z` stays near its lower barrier. -/
theorem lemmaB {g : ℝ → ℝ} (G : Gfun g) {n : ℕ} (npos : 0 < n) (kbn : kb n ≤ n)
    {Z A B P : ℕ → ℝ → ℝ} (h : ∀ k ≤ n, LvAt g n Z A B P k) :
    ∀ k ≤ kb n, ∀ t ∈ Icc (0:ℝ) 1, Z k t ≤ ye t + 2 * wk n k t := by
  have nR : (0:ℝ) < n := by exact_mod_cast npos
  intro k
  induction k with
  | zero =>
    intro _ t ht
    have h0 := h 0 (Nat.zero_le _)
    have w1 : 1 ≤ wk n 0 t := by
      unfold wk
      refine Real.one_le_exp ?_
      have h1 : (0:ℝ) ≤ kp n := Nat.cast_nonneg _
      have h2 : (0:ℝ) ≤ 4 * kb n * t := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) ht.1
      push_cast; linarith
    have := h0.Zhi t ht
    have := ye_pos ht.1
    linarith
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have L := h (k+1) (hk.trans kbn)
    unfold LvAt at L
    simp only [Nat.add_sub_cancel] at L
    set K : ℝ := ((k+1:ℕ):ℝ) with hK
    have K0 : 0 ≤ K := Nat.cast_nonneg _
    have Kb : K ≤ kb n := by rw [hK]; exact_mod_cast hk
    have dw : ∀ t, HasDerivAt (fun t => wk n (k+1) t) (4 * kb n * wk n (k+1) t) t := by
      intro t
      have e : HasDerivAt (fun t : ℝ => -(21/2 * (((k+1:ℕ):ℝ) - kp n) - 4 * kb n * t))
          (4 * kb n) t := by
        have e' : (fun t : ℝ => -(21/2 * (((k+1:ℕ):ℝ) - kp n) - 4 * kb n * t))
            = fun t => 4 * kb n * t - 21/2 * (((k+1:ℕ):ℝ) - kp n) := by funext s; ring
        rw [e']
        have := ((hasDerivAt_id t).const_mul (4 * (kb n:ℝ))).sub_const
          (21/2 * (((k+1:ℕ):ℝ) - kp n))
        rw [mul_one] at this
        exact this
      refine e.exp.congr_deriv ?_
      unfold wk; ring
    have main : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ ye t + 2 * wk n (k+1) t - Z (k+1) t := by
      refine nonneg_of_lin (10*K) (fun t ht => ((ye_deriv ht.1).hasDerivWithinAt.add
        ((dw t).hasDerivWithinAt.const_mul 2)).sub (L.dZ t ht)) ?_ (fun t ht neg => ?_)
      · rw [L.Z0, ye_zero]
        have w0 : wk n (k+1) 0 = Real.exp (-(21/2 * (K - kp n))) := by
          unfold wk; rw [mul_zero, sub_zero]
        rw [w0, ← hK]
        by_cases c : k+1 < kp n
        · have c' : K ≤ kp n := by rw [hK]; exact_mod_cast c.le
          have h1 : (1:ℝ) ≤ Real.exp (-(21/2 * (K - kp n))) :=
            Real.one_le_exp (by linarith)
          have := G.le (K * (1/n))
          have := ep_pos
          linarith
        · have c' : (kp n:ℝ) ≤ K := by rw [hK]; exact_mod_cast (not_lt.1 c)
          have h1 : th ≤ K * (1/n) := by
            rw [mul_one_div, le_div_iff₀ nR]
            exact (kp_ge n).trans c'
          rw [G.high _ h1]
          have := Real.exp_pos (-(21/2 * (K - kp n)))
          linarith
      · set w := wk n (k+1) t with hw
        set z := Z (k+1) t with hz
        set y := ye t with hy
        set D := Vf (1/n) (A (k+1)) (B (k+1)) t - Vf (1/n) (A k) (B k) t with hD
        set z1 := Z k t with hz1
        have w0 : 0 < w := Real.exp_pos _
        have y0 : 0 < y := ye_pos ht.1
        have yep : y ≤ ep := ye_le ht.1
        have z2 : z ≤ 2 := L.Zhi t ht
        have zz : z ≤ z1 := L.Zmono t ht
        have H0 : 0 ≤ z + D := L.H0 t ht
        have Dle : D ≤ 2*th := L.Dle t ht
        have zgt : y + 2*w < z := by linarith
        have w1 : w < 1 := by linarith
        set a := Real.exp (-(21/2)) with ha
        have a0 : 0 < a := Real.exp_pos _
        have a1 : a ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
        have alo : (1/40000:ℝ) ≤ a := lam_bound
        set m := min 1 (w / a) with hm
        have m1 : m ≤ 1 := min_le_left _ _
        have wm : w ≤ m := by
          refine le_min w1.le ?_
          rw [le_div_iff₀ a0]; exact mul_le_of_le_one_right w0.le a1
        have z1m : z1 ≤ y + 2*m := by
          have h1 : z1 ≤ y + 2 * (w / a) := by
            have h2 := ih' t ht
            have e : wk n k t = w / a := by
              rw [wk_succ n k t, ← hw, ha, Real.exp_neg, div_inv_eq_mul]
            rw [e] at h2; exact h2
          have h3 : z1 ≤ y + 2 * 1 := by
            have h4 : z1 ≤ 2 := by
              have L0 := h k (by omega)
              exact L0.Zhi t ht
            linarith
          rcases le_total 1 (w/a) with c | c
          · rw [hm, min_eq_left c]; exact h3
          · rw [hm, min_eq_right c]; exact h1
        have key : (m - w) * (w + a) ≤ 2*w := by
          rcases le_total w a with c | c
          · have h1 : m - w ≤ w / a := by
              have := min_le_right 1 (w/a); linarith
            have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ w + a)
            have h3 : w / a * (w + a) = w * (w/a) + w := by
              have := a0.ne'; field_simp
            have h4 : w/a ≤ 1 := (div_le_one a0).2 c
            have h5 := mul_le_mul_of_nonneg_left h4 w0.le
            linarith
          · have h1 : m - w ≤ 1 := by linarith
            have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ w + a)
            linarith
        have thb : y/2 + th ≤ a := by
          have : ep/2 + th ≤ 1/40000 := by norm_num [ep, th]
          linarith
        have m0 : 0 ≤ m - w := by linarith
        have phi0 : K * (y + 2*m - (y + 2*w)) * ((y + 2*w) + 2*th) ≤ 8 * kb n * w := by
          have h1 : (m - w) * (w + y/2 + th) ≤ (m - w) * (w + a) :=
            mul_le_mul_of_nonneg_left (by linarith) m0
          have h2 := mul_le_mul_of_nonneg_left (h1.trans key) K0
          have h3 := mul_le_mul_of_nonneg_right Kb w0.le
          linear_combination 4 * h2 + 8 * h3
        have step : K * (z1 - z) * (z + D) ≤ K * (y + 2*m - z) * (z + 2*th) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) K0) (by linarith) H0 ?_
          exact mul_nonneg K0 (by linarith)
        have diff : K * (y + 2*m - z) * (z + 2*th)
            ≤ K * (y + 2*m - (y + 2*w)) * ((y + 2*w) + 2*th) + (10*K) * (z - (y + 2*w)) := by
          have e : K * (y + 2*m - z) * (z + 2*th)
              - K * (y + 2*m - (y + 2*w)) * ((y + 2*w) + 2*th)
              = K * (z - (y + 2*w)) * (y + 2*m - 2*th - z - (y + 2*w)) := by ring
          have b : y + 2*m - 2*th - z - (y + 2*w) ≤ 10 := by
            have : 0 ≤ th := by norm_num [th]
            linarith
          have := mul_le_mul_of_nonneg_left b (mul_nonneg K0 (by linarith : 0 ≤ z - (y + 2*w)))
          linarith
        have sq : y^2 ≤ z^2 := pow_le_pow_left₀ y0.le (by linarith) 2
        linarith
    intro t ht
    have := main t ht
    linarith

/-! ## The Nash system of the game with centred costs -/

/-- Values in state 0 and state 1, as functions of `tau`. -/
noncomputable def Vn (n : ℕ) (A B : ℕ → ℝ → ℝ) (k : ℕ) : ℝ → ℝ := Vf (1/n) (A k) (B k)
noncomputable def Wn (n : ℕ) (Z A B : ℕ → ℝ → ℝ) (k : ℕ) : ℝ → ℝ := fun t => Vn n A B k t + Z k t

/-- Terminal costs `G(x, m) = (x - m) g(m)`, `m = k/n` the share of the others. -/
noncomputable def cost0 (g : ℝ → ℝ) (n k : ℕ) : ℝ := -((k:ℝ)/n) * g ((k:ℝ)/n)
noncomputable def cost1 (g : ℝ → ℝ) (n k : ℕ) : ℝ := (1 - (k:ℝ)/n) * g ((k:ℝ)/n)

/-- **The solution solves the full Nash system**, and `Z >= 0` everywhere. -/
theorem nashA {g : ℝ → ℝ} {n : ℕ} {Z A B P : ℕ → ℝ → ℝ} (h : ∀ k ≤ n, LvAt g n Z A B P k) :
    NashSys 1 n (cost0 g n) (cost1 g n) (Vn n A B) (Wn n Z A B) := by
  have e1 : ∀ k : ℕ, (k:ℝ) * (1/n) = (k:ℝ)/n := fun k => mul_one_div _ _
  have Znn : ∀ k ≤ n, ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ Z k t := fun k hk t ht =>
    (ye_pos ht.1).le.trans ((h k hk).Zlo t ht)
  have gapW : ∀ k t, Wn n Z A B k t - Vn n A B k t = Z k t := fun k t => by
    unfold Wn; ring
  have V0 : ∀ k ≤ n, Vn n A B k 0 = cost0 g n k := by
    intro k hk
    unfold Vn Vf cost0
    rw [(h k hk).A0, (h k hk).B0, e1]
    ring
  have dV : ∀ k ≤ n, ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (Vn n A B k)
      (-(k * Z (k-1) t * (Vn n A B k t - Vn n A B (k-1) t))) (Icc 0 1) t := by
    intro k hk t ht
    have L := h k hk
    have P0 := h (k-1) (by omega)
    have d1 := L.dA t ht
    have d2 := L.dB t ht
    have := (d1.const_mul (-(ep * (1/n)))).sub d2
    refine this.congr_deriv ?_
    unfold Vn Vf; ring
  have negQ : ∀ k ≤ n, ∀ t ∈ Icc (0:ℝ) 1, max (-(Wn n Z A B k t - Vn n A B k t)) 0 = 0 :=
    fun k hk t ht => by
      rw [gapW]; exact max_eq_right (neg_nonpos.2 (Znn k hk t ht))
  have posP : ∀ k ≤ n, ∀ t ∈ Icc (0:ℝ) 1, max (Wn n Z A B k t - Vn n A B k t) 0 = Z k t :=
    fun k hk t ht => by rw [gapW]; exact max_eq_left (Znn k hk t ht)
  refine ⟨V0, fun k hk => ?_, fun k hk t ht => ?_, fun k hk t ht => ?_⟩
  · unfold Wn cost1
    rw [V0 k hk, (h k hk).Z0, e1]; unfold cost0; ring
  · refine (dV k hk t ht).congr_deriv ?_
    rw [negQ k hk t ht, posP (k-1) (by omega) t ht]; ring
  · have := (dV k hk t ht).add ((h k hk).dZ t ht)
    refine this.congr_deriv ?_
    have last : ((n - k : ℕ) : ℝ) * max (-(Wn n Z A B (k+1) t - Vn n A B (k+1) t)) 0
        * (Wn n Z A B (k+1) t - Wn n Z A B k t) = 0 := by
      by_cases c : k = n
      · simp [c]
      · rw [negQ (k+1) (by omega) t ht]; ring
    rw [last, posP k hk t ht]
    change -((k:ℝ) * Z (k-1) t * (Vn n A B k t - Vn n A B (k-1) t))
      + (-(Z k t)^2/2 + k * (Z (k-1) t - Z k t) * (Z k t + (Vn n A B k t - Vn n A B (k-1) t)))
      = _
    unfold Wn
    ring

end B93


/-! # The N-player game on configurations, and its Markov perfect equilibria -/

open MeasureTheory Set Filter intervalIntegral
open scoped Topology NNReal

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace B93
open BL

variable {N : ℕ}

/-- Configurations of `N` players, `true` = state 1. -/
abbrev Cfg (N : ℕ) := Fin N → Bool

/-- Player `j` changes state. -/
def flip (j : Fin N) (x : Cfg N) : Cfg N := Function.update x j (!x j)

/-- A feedback: bounded, measurable in time, non-negative rate. -/
structure Adm (b : ℝ → Cfg N → ℝ) : Prop where
  meas : ∀ x, Measurable (fun t => b t x)
  bd : ∃ C : ℝ, ∀ t x, 0 ≤ b t x ∧ b t x ≤ C

/-- **The value of player `i`** under the profile `a`, when its terminal cost is `G`: the solution of
the linear backward equation `-dv/dt = a_i^2/2 + sum_j a_j (v(x^j) - v(x))`, `v(T) = G`. -/
structure IsValue (T : ℝ) (G : Cfg N → ℝ) (a : Fin N → ℝ → Cfg N → ℝ) (i : Fin N)
    (v : ℝ → Cfg N → ℝ) : Prop where
  cont : Continuous v
  eq : ∀ t ∈ Icc 0 T, ∀ x, v t x = G x + ∫ s in t..T,
    ((a i s x)^2/2 + ∑ j, a j s x * (v s (flip j x) - v s x))

/-- **Markov perfect Nash equilibrium**: every player's feedback is optimal from every time and
configuration against all admissible feedbacks. -/
structure IsMPE (T : ℝ) (G : Fin N → Cfg N → ℝ) (a : Fin N → ℝ → Cfg N → ℝ) : Prop where
  adm : ∀ i, Adm (a i)
  opt : ∀ i b, Adm b → ∀ v w, IsValue T (G i) a i v → IsValue T (G i) (Function.update a i b) i w →
    ∀ t ∈ Icc 0 T, ∀ x, v t x ≤ w t x

/-! ### Linear equations with non-negative rates -/

/-- Generator. -/
noncomputable def gen (r : Fin N → ℝ) (x : Cfg N) (v : Cfg N → ℝ) : ℝ := ∑ j, r j * (v (flip j x) - v x)

/-- `d/dtau v = f + L v`, `v 0 = v0`, in integral form. -/
def Solves (T : ℝ) (r : Fin N → ℝ → Cfg N → ℝ) (f : ℝ → Cfg N → ℝ) (v0 : Cfg N → ℝ)
    (v : ℝ → Cfg N → ℝ) : Prop :=
  Continuous v ∧ ∀ t ∈ Icc 0 T, ∀ x, v t x = v0 x
    + ∫ s in (0:ℝ)..t, (f s x + gen (fun j => r j s x) x (v s))

/-- Bounded measurable coefficients. -/
structure Coef (r : Fin N → ℝ → Cfg N → ℝ) (f : ℝ → Cfg N → ℝ) (C : ℝ) : Prop where
  rm : ∀ j x, Measurable (fun t => r j t x)
  fm : ∀ x, Measurable (fun t => f t x)
  r0 : ∀ j t x, 0 ≤ r j t x
  rC : ∀ j t x, r j t x ≤ C
  fC : ∀ t x, |f t x| ≤ C
  C0 : 0 ≤ C

/-- The right side, with `phi` applied to the neighbouring values. -/
noncomputable def rhs (r : Fin N → ℝ → Cfg N → ℝ) (f : ℝ → Cfg N → ℝ) (φ : ℝ → ℝ) (s : ℝ) (v : Cfg N → ℝ) :
    Cfg N → ℝ := fun x => f s x + ∑ j, r j s x * (φ (v (flip j x)) - v x)

lemma rhs_car {r : Fin N → ℝ → Cfg N → ℝ} {f C} (h : Coef r f C) (φ : ℝ → ℝ)
    (φl : LipschitzWith 1 φ) (φ0 : φ 0 = 0) :
    Car (rhs r f φ) ((2 * N * C).toNNReal) C := by
  have C0 := h.C0
  have r_abs : ∀ j s x, |r j s x| ≤ C := fun j s x => by
    rw [abs_of_nonneg (h.r0 _ _ _)]; exact h.rC _ _ _
  refine ⟨fun v => ?_, fun s => ?_, fun s => ?_⟩
  · refine (measurable_pi_iff.2 (fun x => ?_)).stronglyMeasurable
    unfold rhs
    exact (h.fm x).add (Finset.measurable_sum _ (fun j _ => (h.rm j x).mul_const _))
  · refine LipschitzWith.of_dist_le_mul (fun u v => ?_)
    have d0 : 0 ≤ 2 * (N:ℝ) * C * dist u v :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) C0) dist_nonneg
    rw [Real.coe_toNNReal _ (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) C0)]
    refine (dist_pi_le_iff d0).2 (fun x => ?_)
    rw [Real.dist_eq]
    have e : rhs r f φ s u x - rhs r f φ s v x
        = ∑ j, r j s x * ((φ (u (flip j x)) - φ (v (flip j x))) - (u x - v x)) := by
      unfold rhs
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ j : Fin N, |r j s x * ((φ (u (flip j x)) - φ (v (flip j x))) - (u x - v x))|
        ≤ C * (2 * dist u v) := by
      intro j
      rw [abs_mul]
      refine mul_le_mul (r_abs _ _ _) ?_ (abs_nonneg _) C0
      refine (abs_sub _ _).trans ?_
      have h1 := φl.dist_le_mul (u (flip j x)) (v (flip j x))
      rw [NNReal.coe_one, one_mul] at h1
      have h2 := dist_le_pi_dist u v (flip j x)
      have h3 := dist_le_pi_dist u v x
      simp only [Real.dist_eq] at h1 h2 h3
      linarith
    refine (Finset.sum_le_sum (fun j _ => this j)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  · refine (pi_norm_le_iff_of_nonneg C0).2 (fun x => ?_)
    have : rhs r f φ s 0 x = f s x := by simp [rhs, φ0]
    rw [this, Real.norm_eq_abs]; exact h.fC _ _

/-- The integral over the coordinates. -/
lemma int_apply {F : ℝ → Cfg N → ℝ} {a b : ℝ} (hF : IntervalIntegrable F volume a b) (x : Cfg N) :
    (∫ s in a..b, F s) x = ∫ s in a..b, F s x :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Cfg N => ℝ) x).intervalIntegral_comp_comm
    hF).symm

lemma solves_iff {T} {r : Fin N → ℝ → Cfg N → ℝ} {f C} (h : Coef r f C) (v0 : Cfg N → ℝ)
    {v : ℝ → Cfg N → ℝ} (hv : Continuous v) :
    Solves T r f v0 v ↔ ∀ t ∈ Icc 0 T, v t = v0 + ∫ s in (0:ℝ)..t, rhs r f id s (v s) := by
  have car := rhs_car h id LipschitzWith.id rfl
  have e : ∀ t x, (v0 + ∫ s in (0:ℝ)..t, rhs r f id s (v s)) x
      = v0 x + ∫ s in (0:ℝ)..t, (f s x + gen (fun j => r j s x) x (v s)) := by
    intro t x
    rw [Pi.add_apply, int_apply (car.int hv 0 t)]
    rfl
  constructor
  · intro s t ht
    funext x
    rw [e]; exact s.2 t ht x
  · intro s
    exact ⟨hv, fun t ht x => by rw [← e, ← s t ht]⟩

lemma solves_exists {T} (hT : 0 ≤ T) {r : Fin N → ℝ → Cfg N → ℝ} {f C} (h : Coef r f C)
    (v0 : Cfg N → ℝ) : ∃ v, Solves T r f v0 v := by
  obtain ⟨v, vc, ve⟩ := (rhs_car h id LipschitzWith.id rfl).exists hT v0
  exact ⟨v, (solves_iff h v0 vc).2 ve⟩

lemma solves_unique {T} (hT : 0 ≤ T) {r : Fin N → ℝ → Cfg N → ℝ} {f C} (h : Coef r f C)
    {v0 : Cfg N → ℝ} {u v} (hu : Solves T r f v0 u) (hv : Solves T r f v0 v) :
    ∀ t ∈ Icc 0 T, u t = v t :=
  (rhs_car h id LipschitzWith.id rfl).unique hT hu.1 hv.1 ((solves_iff h v0 hu.1).1 hu)
    ((solves_iff h v0 hv.1).1 hv)

/-- **Maximum principle.** -/
lemma solves_nonneg {T} (hT : 0 ≤ T) {r : Fin N → ℝ → Cfg N → ℝ} {f C} (h : Coef r f C)
    (f0 : ∀ t x, 0 ≤ f t x) {v0 : Cfg N → ℝ} (h0 : ∀ x, 0 ≤ v0 x) {v} (hv : Solves T r f v0 v) :
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ v t x := by
  set φ : ℝ → ℝ := fun z => max z 0 with hφ
  have φl : LipschitzWith 1 φ := LipschitzWith.id.max_const 0
  have car := rhs_car h φ φl (max_self 0)
  obtain ⟨w, wc, we⟩ := car.exists hT v0
  have we' : ∀ t ∈ Icc 0 T, ∀ x, w t x = v0 x + ∫ s in (0:ℝ)..t, rhs r f φ s (w s) x := by
    intro t ht x
    conv_lhs => rw [we t ht]
    rw [Pi.add_apply, int_apply (car.int wc 0 t)]
  have nn : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ w t x := by
    intro t1 ht1 x
    by_contra bad
    have bad' := not_le.1 bad
    have sub : Icc 0 t1 ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht1.2
    have wx : Continuous (fun t => w t x) := (continuous_apply x).comp wc
    set A := Icc 0 t1 ∩ (fun t => w t x) ⁻¹' Ici 0 with hA
    have Ac : IsClosed A := isClosed_Icc.inter (isClosed_Ici.preimage wx)
    have z : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
    have An : A.Nonempty := ⟨0, ⟨le_rfl, ht1.1⟩, by
      show 0 ≤ w 0 x
      rw [we' 0 z, intervalIntegral.integral_same, add_zero]; exact h0 x⟩
    have Ab : BddAbove A := ⟨t1, fun s hs => hs.1.2⟩
    have m : sSup A ∈ A := Ac.csSup_mem An Ab
    set t0 := sSup A with ht0
    have neg : ∀ s ∈ Ioc t0 t1, w s x < 0 := by
      intro s hs
      by_contra c
      have : s ∈ A := ⟨⟨m.1.1.trans hs.1.le, hs.2⟩, not_lt.1 c⟩
      exact absurd (le_csSup Ab this) (not_le.2 hs.1)
    have i : ∀ a b, IntervalIntegrable (fun s => rhs r f φ s (w s) x) volume a b := fun a b =>
      ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Cfg N => ℝ) x).integrable_comp
        (car.int wc a b).1,
       (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Cfg N => ℝ) x).integrable_comp
        (car.int wc a b).2⟩
    have m0 : t0 ∈ Icc 0 T := sub m.1
    have d : w t1 x - w t0 x = ∫ s in t0..t1, rhs r f φ s (w s) x := by
      rw [we' t1 ht1, we' t0 m0, add_sub_add_left_eq_sub]
      exact intervalIntegral.integral_interval_sub_left (i _ _) (i _ _)
    have pos : 0 ≤ ∫ s in t0..t1, rhs r f φ s (w s) x := by
      rw [intervalIntegral.integral_of_le m.1.2]
      refine setIntegral_nonneg measurableSet_Ioc (fun s hs => ?_)
      refine add_nonneg (f0 _ _) (Finset.sum_nonneg (fun j _ => mul_nonneg (h.r0 _ _ _) ?_))
      have := neg s hs
      have h2 : 0 ≤ φ (w s (flip j x)) := le_max_right _ _
      linarith
    have : 0 ≤ w t0 x := m.2
    linarith
  have ws : Solves T r f v0 w := by
    refine ⟨wc, fun t ht x => ?_⟩
    rw [we' t ht x]
    congr 1
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [uIcc_of_le ht.1] at hs
    have s' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    unfold rhs gen
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [show φ (w s (flip j x)) = w s (flip j x) from max_eq_left (nn s s' _)]
  intro t ht x
  rw [solves_unique hT h hv ws t ht]
  exact nn t ht x

/-! ### Values -/

/-- A common bound for the profile. -/
lemma adm_bound {a : Fin N → ℝ → Cfg N → ℝ} (ha : ∀ i, Adm (a i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i t x, 0 ≤ a i t x ∧ a i t x ≤ C := by
  have : ∀ i, ∃ C : ℝ, ∀ t x, 0 ≤ a i t x ∧ a i t x ≤ C := fun i => (ha i).bd
  choose C hC using this
  refine ⟨∑ i, max (C i) 0, Finset.sum_nonneg (fun i _ => le_max_right _ _), fun i t x =>
    ⟨(hC i t x).1, (hC i t x).2.trans ((le_max_left _ 0).trans ?_)⟩⟩
  exact Finset.single_le_sum (f := fun i => max (C i) 0) (fun i _ => le_max_right _ _)
    (Finset.mem_univ i)

/-- Coefficients in reversed time. -/
noncomputable def rv (T : ℝ) (a : Fin N → ℝ → Cfg N → ℝ) : Fin N → ℝ → Cfg N → ℝ := fun j s x => a j (T - s) x
noncomputable def fv (T : ℝ) (a : Fin N → ℝ → Cfg N → ℝ) (i : Fin N) : ℝ → Cfg N → ℝ :=
  fun s x => (a i (T - s) x)^2/2

lemma coef_value {T} {a : Fin N → ℝ → Cfg N → ℝ} (ha : ∀ i, Adm (a i)) (i : Fin N) :
    ∃ C, Coef (rv T a) (fv T a i) C := by
  obtain ⟨C, C0, hC⟩ := adm_bound ha
  have m : ∀ (j : Fin N) x, Measurable (fun s => a j (T - s) x) := fun j x =>
    ((ha j).meas x).comp (measurable_const.sub measurable_id)
  refine ⟨max C (C^2), ⟨m, fun x => ((m i x).pow_const 2).div_const 2, fun j t x => (hC _ _ _).1,
    fun j t x => (hC _ _ _).2.trans (le_max_left _ _), fun t x => ?_, C0.trans (le_max_left _ _)⟩⟩
  have h := hC i (T - t) x
  have h2 : (a i (T - t) x)^2 ≤ C^2 := pow_le_pow_left₀ h.1 h.2 2
  unfold fv
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) zero_le_two)]
  exact le_trans (by linarith [sq_nonneg (a i (T - t) x)]) (le_max_right C (C^2))

lemma value_iff {T} (hT : 0 ≤ T) {G : Cfg N → ℝ} {a : Fin N → ℝ → Cfg N → ℝ} {i : Fin N}
    {v : ℝ → Cfg N → ℝ} (hv : Continuous v) :
    IsValue T G a i v ↔ Solves T (rv T a) (fv T a i) G (fun s => v (T - s)) := by
  have key : ∀ t x, ∫ s in t..T, ((a i s x)^2/2 + ∑ j, a j s x * (v s (flip j x) - v s x))
      = ∫ s in (0:ℝ)..(T-t),
        (fv T a i s x + gen (fun j => rv T a j s x) x (v (T - s))) := by
    intro t x
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := T - t)
      (fun s => (a i s x)^2/2 + ∑ j, a j s x * (v s (flip j x) - v s x)) T
    rw [sub_zero, sub_sub_cancel] at this
    rw [← this]
    rfl
  have m : ∀ t ∈ Icc (0:ℝ) T, T - t ∈ Icc (0:ℝ) T := fun t ht =>
    ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  constructor
  · intro h
    refine ⟨hv.comp (continuous_const.sub continuous_id), fun t ht x => ?_⟩
    have := h.eq (T - t) (m t ht) x
    rw [key, sub_sub_cancel] at this
    exact this
  · intro h
    refine ⟨hv, fun t ht x => ?_⟩
    have := h.2 (T - t) (m t ht) x
    simp only [sub_sub_cancel] at this
    rw [key]
    exact this

/-- **Every admissible profile has a value, and only one.** -/
theorem value_exists {T} (hT : 0 ≤ T) (G : Cfg N → ℝ) {a : Fin N → ℝ → Cfg N → ℝ}
    (ha : ∀ i, Adm (a i)) (i : Fin N) : ∃ v, IsValue T G a i v := by
  obtain ⟨C, hC⟩ := coef_value (T := T) ha i
  obtain ⟨u, hu⟩ := solves_exists hT hC G
  refine ⟨fun t => u (T - t), (value_iff hT (hu.1.comp (continuous_const.sub continuous_id))).2 ?_⟩
  change Solves T (rv T a) (fv T a i) G (fun s => u (T - (T - s)))
  simp only [sub_sub_cancel]
  exact hu

theorem value_unique {T} (hT : 0 ≤ T) {G : Cfg N → ℝ} {a : Fin N → ℝ → Cfg N → ℝ}
    (ha : ∀ i, Adm (a i)) {i : Fin N} {v w} (hv : IsValue T G a i v) (hw : IsValue T G a i w) :
    ∀ t ∈ Icc 0 T, v t = w t := by
  obtain ⟨C, hC⟩ := coef_value (T := T) ha i
  intro t ht
  have := solves_unique hT hC ((value_iff hT hv.cont).1 hv) ((value_iff hT hw.cont).1 hw)
    (T - t) ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  simpa only [sub_sub_cancel] using this

lemma adm_update {a : Fin N → ℝ → Cfg N → ℝ} (ha : ∀ i, Adm (a i)) (i : Fin N)
    {b : ℝ → Cfg N → ℝ} (hb : Adm b) : ∀ j, Adm (Function.update a i b j) := by
  intro j
  by_cases c : j = i
  · subst c; rwa [Function.update_self]
  · rw [Function.update_of_ne c]; exact ha j

/-- **The comparison identity.**  `u` is the value of `a`, `w` of `(b, a_{-i})`.  If the drop
`p^2/2 + p D - (q^2/2 + q D)` has the sign `e`, where `D = u(x^i) - u(x)`, so has `u - w`. -/
lemma compare {T} (hT : 0 ≤ T) {G : Cfg N → ℝ} {a : Fin N → ℝ → Cfg N → ℝ} (ha : ∀ i, Adm (a i))
    {i : Fin N} {b : ℝ → Cfg N → ℝ} (hb : Adm b) {u w} (hu : IsValue T G a i u)
    (hw : IsValue T G (Function.update a i b) i w) (e : ℝ) (e1 : e^2 = 1)
    (sg : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ e * (((a i t x)^2/2 + a i t x * (u t (flip i x) - u t x))
      - ((b t x)^2/2 + b t x * (u t (flip i x) - u t x)))) :
    (∀ t ∈ Icc 0 T, ∀ x, 0 ≤ e * (u t x - w t x)) ∧
    ((∀ t ∈ Icc 0 T, ∀ x, u t x = w t x) → ∀ x, ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      ((a i t x)^2/2 + a i t x * (u t (flip i x) - u t x))
        - ((b t x)^2/2 + b t x * (u t (flip i x) - u t x)) = 0) := by
  set a' := Function.update a i b with ha'
  have adm' := adm_update ha i hb
  obtain ⟨C, C0, hC⟩ := adm_bound ha
  obtain ⟨C', C0', hC'⟩ := adm_bound adm'
  set D : ℝ → Cfg N → ℝ := fun t x => u t (flip i x) - u t x with hD
  set f0 : ℝ → Cfg N → ℝ := fun t x =>
    ((a i t x)^2/2 + a i t x * D t x) - ((b t x)^2/2 + b t x * D t x) with hf0
  set cl : ℝ → ℝ := fun s => max 0 (min s T) with hcl
  have clm : ∀ s, cl s ∈ Icc 0 T := fun s => ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have clid : ∀ s ∈ Icc 0 T, cl s = s := fun s hs => by
    simp only [hcl]; rw [min_eq_left hs.2, max_eq_right hs.1]
  have clc : Continuous cl := by rw [hcl]; fun_prop
  set f : ℝ → Cfg N → ℝ := fun s x => e * f0 (cl (T - s)) x with hf
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    hu.cont.continuousOn
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩)
  have Db : ∀ t ∈ Icc 0 T, ∀ x, |D t x| ≤ 2*M := by
    intro t ht x
    have h1 := (norm_le_pi_norm (u t) (flip i x)).trans (hM t ht)
    have h2 := (norm_le_pi_norm (u t) x).trans (hM t ht)
    rw [Real.norm_eq_abs] at h1 h2
    exact (abs_sub _ _).trans (by linarith)
  have eabs : |e| = 1 := by
    have h := sq_abs e
    rw [e1] at h
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 h
  obtain ⟨Cb, Cb0, hCb⟩ : ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ t x, 0 ≤ b t x ∧ b t x ≤ Cb := by
    obtain ⟨c, hc⟩ := hb.bd
    exact ⟨max c 0, le_max_right _ _, fun t x => ⟨(hc t x).1, (hc t x).2.trans (le_max_left _ _)⟩⟩
  set B : ℝ := max C' (C^2 + C*(2*M) + Cb^2 + Cb*(2*M)) with hB
  have coef : Coef (rv T a') f B := by
    refine ⟨fun j x => ((adm' j).meas x).comp (measurable_const.sub measurable_id), fun x => ?_,
      fun j t x => (hC' _ _ _).1, fun j t x => (hC' _ _ _).2.trans (le_max_left _ _),
      fun t x => ?_, C0'.trans (le_max_left _ _)⟩
    · have mc : Measurable (fun s => cl (T - s)) :=
        (clc.comp (continuous_const.sub continuous_id)).measurable
      have m1 : Measurable (fun s => a i (cl (T - s)) x) := ((ha i).meas x).comp mc
      have m2 : Measurable (fun s => b (cl (T - s)) x) := (hb.meas x).comp mc
      have m3 : Measurable (fun s => D (cl (T - s)) x) := by
        refine Continuous.measurable ?_
        have c : ∀ y, Continuous (fun s => u (cl (T - s)) y) := fun y =>
          (continuous_apply y).comp (hu.cont.comp (clc.comp (continuous_const.sub continuous_id)))
        exact (c _).sub (c _)
      simp only [hf, hf0]
      exact ((((m1.pow_const 2).div_const 2).add (m1.mul m3)).sub
        (((m2.pow_const 2).div_const 2).add (m2.mul m3))).const_mul e
    · simp only [hf, hf0]
      rw [abs_mul, eabs, one_mul]
      refine le_trans ?_ (le_max_right _ _)
      set s := cl (T - t)
      have hs : s ∈ Icc 0 T := clm _
      have h1 := hC i s x
      have h2 := hCb s x
      have h3 := Db s hs x
      have q : ∀ (p c : ℝ), 0 ≤ p → p ≤ c → |p^2/2 + p * D s x| ≤ c^2 + c*(2*M) := by
        intro p c p0 pc
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_of_nonneg (div_nonneg (sq_nonneg _) zero_le_two)]
          have := pow_le_pow_left₀ p0 pc 2
          have := sq_nonneg p
          linarith
        · rw [abs_mul, abs_of_nonneg p0]
          exact mul_le_mul pc h3 (abs_nonneg _) (p0.trans pc)
      refine (abs_sub _ _).trans ?_
      have := q _ _ h1.1 h1.2
      have := q _ _ h2.1 h2.2
      linarith
  set δ : ℝ → Cfg N → ℝ := fun s x => e * (u (cl (T - s)) x - w (cl (T - s)) x) with hδ
  have su := (value_iff hT hu.cont).1 hu
  have sw := (value_iff hT hw.cont).1 hw
  obtain ⟨Cu, cu⟩ := coef_value (T := T) ha i
  obtain ⟨Cw, cw⟩ := coef_value (T := T) adm' i
  have sol : Solves T (rv T a') f (fun _ => 0) δ := by
    have dc : Continuous δ := by
      refine continuous_pi (fun x => continuous_const.mul (Continuous.sub ?_ ?_))
      · exact (continuous_apply x).comp (hu.cont.comp (clc.comp (continuous_const.sub continuous_id)))
      · exact (continuous_apply x).comp (hw.cont.comp (clc.comp (continuous_const.sub continuous_id)))
    refine ⟨dc, fun t ht x => ?_⟩
    have m : ∀ s ∈ Icc 0 T, cl (T - s) = T - s := fun s hs =>
      clid _ ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩
    have I : ∀ {r : Fin N → ℝ → Cfg N → ℝ} {g : ℝ → Cfg N → ℝ} {c : ℝ} (_ : Coef r g c)
        {v : ℝ → Cfg N → ℝ} (_ : Continuous v),
        IntervalIntegrable (fun s => g s x + gen (fun j => r j s x) x (v s)) volume 0 t := by
      intro r g c h v hv
      have car := rhs_car h id LipschitzWith.id rfl
      exact ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Cfg N => ℝ) x).integrable_comp
        (car.int hv 0 t).1,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Cfg N => ℝ) x).integrable_comp
        (car.int hv 0 t).2⟩
    have iu := I cu su.1
    have iw := I cw sw.1
    have eu : u (T - t) x = G x + ∫ s in (0:ℝ)..t,
        (fv T a i s x + gen (fun j => rv T a j s x) x (u (T - s))) := su.2 t ht x
    have ew : w (T - t) x = G x + ∫ s in (0:ℝ)..t,
        (fv T a' i s x + gen (fun j => rv T a' j s x) x (w (T - s))) := sw.2 t ht x
    have lhs : δ t x = e * (u (T - t) x - w (T - t) x) := by simp only [hδ, m t ht]
    rw [lhs, eu, ew, zero_add, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub iu iw,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [uIcc_of_le ht.1] at hs
    have s' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have dδ : ∀ y, δ s y = e * (u (T - s) y - w (T - s) y) := fun y => by
      simp only [hδ, m s s']
    have others : ∀ j, j ≠ i → rv T a' j s x = rv T a j s x := fun j hj => by
      simp only [rv, ha', Function.update_of_ne hj]
    have own : rv T a' i s x = b (T - s) x := by simp only [rv, ha', Function.update_self]
    have fvw : fv T a' i s x = (b (T - s) x)^2/2 := by
      simp only [fv, ha', Function.update_self]
    have split : ∀ (r : Fin N → ℝ) (v : Cfg N → ℝ), gen r x v
        = r i * (v (flip i x) - v x) + ∑ j ∈ Finset.univ.erase i, r j * (v (flip j x) - v x) :=
      fun r v => (Finset.add_sum_erase _ (fun j => r j * (v (flip j x) - v x))
        (Finset.mem_univ i)).symm
    have rest : ∑ j ∈ Finset.univ.erase i, rv T a' j s x * (δ s (flip j x) - δ s x)
        = e * (∑ j ∈ Finset.univ.erase i, rv T a j s x * (u (T-s) (flip j x) - u (T-s) x))
          - e * (∑ j ∈ Finset.univ.erase i, rv T a' j s x * (w (T-s) (flip j x) - w (T-s) x)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [others j (Finset.ne_of_mem_erase hj), dδ, dδ]; ring
    have fe : f s x = e * f0 (T - s) x := by simp only [hf, m s s']
    change e * ((fv T a i s x + gen (fun j => rv T a j s x) x (u (T-s)))
        - (fv T a' i s x + gen (fun j => rv T a' j s x) x (w (T-s))))
      = f s x + gen (fun j => rv T a' j s x) x (δ s)
    rw [split, split, split, rest, own, fvw, fe, dδ, dδ]
    have ow : rv T a i s x = a i (T - s) x := rfl
    have fvu : fv T a i s x = (a i (T - s) x)^2/2 := rfl
    rw [ow, fvu]
    simp only [hf0, hD]
    ring
  have f00 : ∀ s x, 0 ≤ f s x := fun s x => sg _ (clm _) x
  have pos := solves_nonneg hT coef f00 (fun _ => le_rfl) sol
  constructor
  · intro t ht x
    have m : T - t ∈ Icc 0 T := ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
    have := pos (T - t) m x
    simp only [hδ, sub_sub_cancel, clid t ht] at this
    exact this
  · intro same x
    have d0 : ∀ s y, δ s y = 0 := fun s y => by
      simp only [hδ, same _ (clm _), sub_self, mul_zero]
    have zT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
    have h := sol.2 T zT x
    rw [d0, zero_add] at h
    have h' : ∫ s in (0:ℝ)..T, f s x = 0 := by
      refine Eq.trans (intervalIntegral.integral_congr (fun s _ => ?_)) h.symm
      simp [gen, d0]
    have fi : IntervalIntegrable (fun s => f s x) volume 0 T := by
      refine IntervalIntegrable.mono_fun' (g := fun _ => B) intervalIntegrable_const
        (coef.fm x).aestronglyMeasurable (Eventually.of_forall (fun s => ?_))
      dsimp only
      rw [Real.norm_eq_abs]; exact coef.fC _ _
    have refl : ∫ s in (0:ℝ)..T, e * f0 (cl s) x = 0 := by
      have := intervalIntegral.integral_comp_sub_left (a := 0) (b := T)
        (fun s => e * f0 (cl s) x) T
      rw [sub_zero, sub_self] at this
      rw [← this]; exact h'
    have gi : IntervalIntegrable (fun s => e * f0 (cl s) x) volume 0 T := by
      have := (fi.comp_sub_left T).symm
      rw [sub_zero, sub_self] at this
      simpa only [hf, sub_sub_cancel] using this
    have ae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT
      (Eventually.of_forall (fun s => sg _ (clm s) x)) gi).1 refl
    rw [restrict_Ioc_eq_restrict_Icc] at ae
    refine (ae.and (ae_restrict_mem measurableSet_Icc)).mono (fun t ht => ?_)
    have h1 : e * f0 (cl t) x = 0 := ht.1
    rw [clid t ht.2] at h1
    have e0 : e ≠ 0 := fun c => by rw [c] at e1; norm_num at e1
    exact (mul_eq_zero.1 h1).resolve_left e0

/-! ### Verification and uniqueness -/

/-- The candidate value of the deviator: the drop is never better than the positive part. -/
lemma drop_ge (p D : ℝ) (hp : 0 ≤ p) :
    (p - max (-D) 0)^2/2 ≤ (p^2/2 + p*D) - ((max (-D) 0)^2/2 + max (-D) 0 * D) := by
  rcases le_total D 0 with c | c
  · rw [max_eq_left (by linarith : (0:ℝ) ≤ -D)]
    apply le_of_eq; ring
  · rw [max_eq_right (by linarith : -D ≤ 0)]
    have := mul_nonneg hp c
    apply le_of_sub_nonneg; ring_nf; ring_nf at this; linarith

/-- **Verification.**  If `u i` is the value of player `i` and every player uses
`a_i = (u_i(x) - u_i(x^i))_+`, the profile is a Markov perfect equilibrium. -/
theorem verification {T} (hT : 0 ≤ T) {G : Fin N → Cfg N → ℝ} {a : Fin N → ℝ → Cfg N → ℝ}
    (ha : ∀ i, Adm (a i)) (u : Fin N → ℝ → Cfg N → ℝ) (hu : ∀ i, IsValue T (G i) a i (u i))
    (br : ∀ i, ∀ t ∈ Icc 0 T, ∀ x, a i t x = max (-(u i t (flip i x) - u i t x)) 0) :
    IsMPE T G a := by
  refine ⟨ha, fun i b hb v w hv hw t ht x => ?_⟩
  rw [value_unique hT ha hv (hu i) t ht]
  have sg : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ (-1 : ℝ) *
      (((a i t x)^2/2 + a i t x * (u i t (flip i x) - u i t x))
        - ((b t x)^2/2 + b t x * (u i t (flip i x) - u i t x))) := by
    intro t ht x
    obtain ⟨c, hc⟩ := hb.bd
    have := drop_ge (b t x) (u i t (flip i x) - u i t x) (hc t x).1
    rw [br i t ht x]
    have s := sq_nonneg (b t x - max (-(u i t (flip i x) - u i t x)) 0)
    linarith
  have := (compare hT ha hb (hu i) hw (-1) (by norm_num) sg).1 t ht x
  linarith

/-- **Necessity.**  In a Markov perfect equilibrium every player uses
`a_i = (u_i(x) - u_i(x^i))_+` almost everywhere. -/
theorem necessity {T} (hT : 0 ≤ T) {G : Fin N → Cfg N → ℝ} {a : Fin N → ℝ → Cfg N → ℝ}
    (h : IsMPE T G a) (u : Fin N → ℝ → Cfg N → ℝ) (hu : ∀ i, IsValue T (G i) a i (u i))
    (i : Fin N) (x : Cfg N) : ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      a i t x = max (-(u i t (flip i x) - u i t x)) 0 := by
  set cl : ℝ → ℝ := fun s => max 0 (min s T) with hcl
  have clm : ∀ s, cl s ∈ Icc 0 T := fun s => ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have clid : ∀ s ∈ Icc 0 T, cl s = s := fun s hs => by
    simp only [hcl]; rw [min_eq_left hs.2, max_eq_right hs.1]
  have clc : Continuous cl := by rw [hcl]; fun_prop
  set b : ℝ → Cfg N → ℝ := fun t x => max (-(u i (cl t) (flip i x) - u i (cl t) x)) 0 with hb
  have bc : ∀ x, Continuous (fun t => b t x) := by
    intro x
    have c : ∀ y, Continuous (fun t => u i (cl t) y) := fun y =>
      (continuous_apply y).comp ((hu i).cont.comp clc)
    exact ((c _).sub (c _)).neg.max continuous_const
  have badm : Adm b := by
    refine ⟨fun x => (bc x).measurable, ?_⟩
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
      (hu i).cont.continuousOn
    have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩)
    refine ⟨2*M, fun t x => ⟨le_max_right _ _, max_le ?_ (by linarith)⟩⟩
    have h1 := (norm_le_pi_norm (u i (cl t)) (flip i x)).trans (hM _ (clm t))
    have h2 := (norm_le_pi_norm (u i (cl t)) x).trans (hM _ (clm t))
    rw [Real.norm_eq_abs, abs_le] at h1 h2
    linarith [h1.1, h2.2]
  obtain ⟨w, hw⟩ := value_exists hT (G i) (adm_update h.adm i badm) i
  have bid : ∀ t ∈ Icc 0 T, ∀ x, b t x = max (-(u i t (flip i x) - u i t x)) 0 :=
    fun t ht x => by simp only [hb, clid t ht]
  have sg : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ (1 : ℝ) *
      (((a i t x)^2/2 + a i t x * (u i t (flip i x) - u i t x))
        - ((b t x)^2/2 + b t x * (u i t (flip i x) - u i t x))) := by
    intro t ht x
    obtain ⟨c, hc⟩ := (h.adm i).bd
    have := drop_ge (a i t x) (u i t (flip i x) - u i t x) (hc t x).1
    rw [bid t ht x, one_mul]
    exact le_trans (div_nonneg (sq_nonneg _) zero_le_two) this
  have cmp := compare hT h.adm badm (hu i) hw 1 (by norm_num) sg
  have same : ∀ t ∈ Icc 0 T, ∀ x, u i t x = w t x := by
    intro t ht x
    have h1 := cmp.1 t ht x
    have h2 := h.opt i b badm (u i) w (hu i) hw t ht x
    linarith
  refine ((cmp.2 same x).and (ae_restrict_mem measurableSet_Icc)).mono (fun t ht => ?_)
  obtain ⟨z, m⟩ := ht
  obtain ⟨c, hc⟩ := (h.adm i).bd
  have := drop_ge (a i t x) (u i t (flip i x) - u i t x) (hc t x).1
  rw [bid t m x] at z
  rw [z] at this
  have s : (a i t x - max (-(u i t (flip i x) - u i t x)) 0)^2 = 0 :=
    le_antisymm (by linarith) (sq_nonneg _)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 s)

end B93


/-! # Symmetric Markov perfect equilibria: existence and uniqueness for any terminal costs -/

open MeasureTheory Set Filter intervalIntegral
open scoped Topology NNReal

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace B93
open BL

variable {N : ℕ}

/-- Number of players other than `i` in state 1. -/
def others (x : Cfg N) (i : Fin N) : ℕ := ((Finset.univ.erase i).filter (fun j => x j = true)).card

/-- Number of players in state 1. -/
def ones (x : Cfg N) : ℕ := (Finset.univ.filter (fun j => x j = true)).card

lemma others_le (x : Cfg N) (i : Fin N) : others x i ≤ N - 1 := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

lemma others_ones (x : Cfg N) (i : Fin N) : ones x = others x i + (if x i = true then 1 else 0) := by
  unfold ones others
  rw [Finset.filter_erase]
  by_cases h : x i = true
  · have m : i ∈ Finset.univ.filter (fun j => x j = true) := by simp [h]
    rw [Finset.card_erase_add_one m |>.symm, if_pos h]
  · have m : i ∉ Finset.univ.filter (fun j => x j = true) := by simp [h]
    rw [Finset.erase_eq_of_notMem m, if_neg h, add_zero]

lemma flip_self (x : Cfg N) (i : Fin N) : flip i x i = !x i := by simp [flip]
lemma flip_ne (x : Cfg N) {i j : Fin N} (h : i ≠ j) : flip j x i = x i := by
  simp [flip, Function.update_of_ne h]

lemma others_flip_self (x : Cfg N) (i : Fin N) : others (flip i x) i = others x i := by
  unfold others
  congr 1
  refine Finset.filter_congr (fun j hj => ?_)
  rw [flip_ne x (Finset.ne_of_mem_erase hj)]

lemma others_flip (x : Cfg N) {i j : Fin N} (h : j ≠ i) (hj : x j = true) :
    others (flip j x) i = others x i - 1 := by
  unfold others
  have m : j ∈ (Finset.univ.erase i).filter (fun l => x l = true) := by simp [h, hj]
  rw [← Finset.card_erase_of_mem m]
  congr 1
  ext l
  by_cases c : l = j
  · subst c; simp [flip_self, hj]
  · simp [flip_ne x c, c]

/-- The symmetric solution: values `V k`, `W k` (in state 0 and 1, `k` others in state 1) as
functions of the time to go, with `Z = W - V >= 0`. -/
structure Sym (T : ℝ) (n : ℕ) (g0 g1 : ℕ → ℝ) (V W : ℕ → ℝ → ℝ) : Prop where
  cV : ∀ k ≤ n, Continuous (V k)
  cW : ∀ k ≤ n, Continuous (W k)
  V0 : ∀ k ≤ n, V k 0 = g0 k
  W0 : ∀ k ≤ n, W k 0 = g1 k
  dV : ∀ k ≤ n, ∀ t ∈ Icc 0 T, HasDerivWithinAt (V k)
    (-(k * (W (k-1) t - V (k-1) t) * (V k t - V (k-1) t))) (Icc 0 T) t
  dW : ∀ k ≤ n, ∀ t ∈ Icc 0 T, HasDerivWithinAt (W k)
    (-(W k t - V k t)^2/2 - k * (W k t - V k t) * (W k t - W (k-1) t)) (Icc 0 T) t
  Znn : ∀ k ≤ n, ∀ t ∈ Icc 0 T, 0 ≤ W k t - V k t

/-- Terminal costs: `g0 k` in state 0, `g1 k` in state 1, with `k` others in state 1. -/
def cost (g0 g1 : ℕ → ℝ) (i : Fin N) (x : Cfg N) : ℝ :=
  if x i = true then g1 (others x i) else g0 (others x i)

/-- Clamp to `[0,T]`. -/
def clT (T t : ℝ) : ℝ := max 0 (min t T)
lemma clT_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clT T t ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
lemma clT_id {T t : ℝ} (h : t ∈ Icc 0 T) : clT T t = t := by
  unfold clT; rw [min_eq_left h.2, max_eq_right h.1]
lemma clT_cont (T : ℝ) : Continuous (clT T) := by unfold clT; fun_prop
lemma refl_mem {T t : ℝ} (h : t ∈ Icc (0:ℝ) T) : T - t ∈ Icc 0 T :=
  ⟨sub_nonneg.2 h.2, sub_le_self _ h.1⟩

/-- **The equilibrium rates**: a player in state 1 moves at rate `Z`, a player in state 0 stays. -/
noncomputable def eqA (T : ℝ) (V W : ℕ → ℝ → ℝ) (i : Fin N) (t : ℝ) (x : Cfg N) : ℝ :=
  if x i = true then
    max (W (others x i) (clT T (T-t)) - V (others x i) (clT T (T-t))) 0
  else 0

/-- Its values. -/
noncomputable def eqU (T : ℝ) (V W : ℕ → ℝ → ℝ) (i : Fin N) (t : ℝ) (x : Cfg N) : ℝ :=
  if x i = true then W (others x i) (T-t) else V (others x i) (T-t)

section
variable {T : ℝ} {g0 g1 : ℕ → ℝ} {V W : ℕ → ℝ → ℝ}

lemma eqA_adm (hT : 0 ≤ T) (s : Sym T (N-1) g0 g1 V W) (i : Fin N) : Adm (eqA T V W i) := by
  have c : ∀ k ≤ N-1, Continuous (fun t => max (W k (clT T (T-t)) - V k (clT T (T-t))) 0) := by
    intro k hk
    have a : Continuous (fun t => clT T (T - t)) :=
      (clT_cont T).comp (continuous_const.sub continuous_id)
    exact (((s.cW k hk).comp a).sub ((s.cV k hk).comp a)).max continuous_const
  refine ⟨fun x => ?_, ?_⟩
  · unfold eqA
    by_cases h : x i = true
    · simp only [if_pos h]; exact (c _ (others_le x i)).measurable
    · simp only [if_neg h]; exact measurable_const
  · have : ∀ k : ℕ, ∃ C : ℝ, k ≤ N-1 → ∀ t ∈ Icc 0 T, W k t - V k t ≤ C := by
      intro k
      by_cases hk : k ≤ N-1
      · obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
          ((s.cW k hk).sub (s.cV k hk)).continuousOn
        exact ⟨C, fun _ t ht => (le_abs_self _).trans (hC t ht)⟩
      · exact ⟨0, fun h => absurd h hk⟩
    choose C hC using this
    set B := ∑ k ∈ Finset.range (N-1+1), max (C k) 0 with hB
    have B0 : 0 ≤ B := Finset.sum_nonneg (fun _ _ => le_max_right _ _)
    refine ⟨B, fun t x => ?_⟩
    unfold eqA
    split_ifs with h
    · refine ⟨le_max_right _ _, max_le ?_ B0⟩
      have hk := others_le x i
      refine (hC _ hk _ (clT_mem hT _)).trans ((le_max_left _ 0).trans ?_)
      exact Finset.single_le_sum (f := fun k => max (C k) 0) (fun _ _ => le_max_right _ _)
        (Finset.mem_range.2 (by omega))
    · exact ⟨le_rfl, B0⟩

/-- The contribution of the other players. -/
lemma sum_others (i : Fin N) (x : Cfg N) (r : Fin N → ℝ) (F : ℕ → ℝ) (ρ δ : ℝ)
    (up : Cfg N → ℝ) (hup : ∀ y, y i = x i → up y = F (others y i))
    (hr1 : ∀ j ≠ i, x j = true → r j = ρ) (hr0 : ∀ j ≠ i, x j = false → r j = 0) :
    ∑ j ∈ Finset.univ.erase i, r j * (up (flip j x) - up x)
      = (others x i : ℝ) * ρ * (F (others x i - 1) - F (others x i)) := by
  have e : ∀ j ∈ Finset.univ.erase i, r j * (up (flip j x) - up x)
      = if x j = true then ρ * (F (others x i - 1) - F (others x i)) else 0 := by
    intro j hj
    have ne := Finset.ne_of_mem_erase hj
    by_cases c : x j = true
    · rw [if_pos c, hr1 j ne c, hup _ (flip_ne x ne.symm), hup x rfl, others_flip x ne c]
    · rw [if_neg c, hr0 j ne (by simpa using c), zero_mul]
  rw [Finset.sum_congr rfl e, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold others; ring

lemma eqU_cont (s : Sym T (N-1) g0 g1 V W) (i : Fin N) : Continuous (eqU T V W i) := by
  refine continuous_pi (fun x => ?_)
  unfold eqU
  have a : Continuous (fun t : ℝ => T - t) := continuous_const.sub continuous_id
  split_ifs
  · exact (s.cW _ (others_le x i)).comp a
  · exact (s.cV _ (others_le x i)).comp a

lemma eqU_value (hT : 0 ≤ T) (s : Sym T (N-1) g0 g1 V W) (i : Fin N) :
    IsValue T (cost g0 g1 i) (eqA T V W) i (eqU T V W i) := by
  refine (value_iff hT (eqU_cont s i)).2
    ⟨(eqU_cont s i).comp (continuous_const.sub continuous_id), fun t ht x => ?_⟩
  have hk : others x i ≤ N-1 := others_le x i
  have hk' : others x i - 1 ≤ N-1 := (Nat.sub_le _ _).trans hk
  set φ : ℝ → ℝ := fun τ => if x i = true then W (others x i) τ else V (others x i) τ with hφ
  have uφ : ∀ τ, eqU T V W i (T - τ) x = φ τ := fun τ => by
    simp only [eqU, hφ, sub_sub_cancel]
  -- the integrand on [0,T]
  set k := others x i with hkd
  set K : ℝ → ℝ := fun τ =>
    if x i = true then
      -(W k τ - V k τ)^2/2 - k * (W k τ - V k τ) * (W k τ - W (k-1) τ)
    else -(k * (W (k-1) τ - V (k-1) τ) * (V k τ - V (k-1) τ)) with hK
  have dφ : ∀ τ ∈ Icc 0 T, HasDerivWithinAt φ (K τ) (Icc 0 T) τ := by
    intro τ hτ
    simp only [hφ, hK]
    split_ifs
    · exact s.dW k hk τ hτ
    · exact s.dV k hk τ hτ
  have Kc : ContinuousOn K (Icc 0 T) := by
    have := (s.cV k hk).continuousOn (s := Icc 0 T)
    have := (s.cW k hk).continuousOn (s := Icc 0 T)
    have := (s.cV (k-1) hk').continuousOn (s := Icc 0 T)
    have := (s.cW (k-1) hk').continuousOn (s := Icc 0 T)
    simp only [hK]
    split_ifs <;> fun_prop
  have I := integral_of_deriv dφ Kc ht
  have z : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have init : φ 0 = cost g0 g1 i x := by
    simp only [hφ, cost, ← hkd, s.W0 k hk, s.V0 k hk]
  change eqU T V W i (T - t) x = cost g0 g1 i x + ∫ s in (0:ℝ)..t,
    (fv T (eqA T V W) i s x + gen (fun j => rv T (eqA T V W) j s x) x (eqU T V W i (T - s)))
  rw [uφ, I, init]
  congr 1
  refine intervalIntegral.integral_congr (fun τ hτ => ?_)
  rw [uIcc_of_le ht.1] at hτ
  have m : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
  have m' := refl_mem m
  -- evaluate the right side at time-to-go τ
  have c : clT T (T - (T - τ)) = τ := by rw [sub_sub_cancel, clT_id m]
  have rate : ∀ j : Fin N, ∀ y : Cfg N, eqA T V W j (T - τ) y
      = if y j = true then W (others y j) τ - V (others y j) τ else 0 := by
    intro j y
    unfold eqA
    rw [c]
    split_ifs
    · exact max_eq_left (s.Znn _ (others_le y j) τ m)
    · rfl
  set ρ : ℝ := if x i = true then W k τ - V k τ else W (k-1) τ - V (k-1) τ with hρ
  have hr1 : ∀ j ≠ i, x j = true → rv T (eqA T V W) j τ x = ρ := by
    intro j ne hj
    have e1 := others_ones x i
    have e2 := others_ones x j
    rw [hj, if_pos rfl] at e2
    rw [← hkd] at e1
    have : rv T (eqA T V W) j τ x = W (others x j) τ - V (others x j) τ := by
      unfold rv; rw [rate, if_pos hj]
    rw [this, hρ]
    by_cases ci : x i = true
    · rw [if_pos ci] at e1 ⊢
      have : others x j = k := by omega
      rw [this]
    · rw [if_neg ci] at e1 ⊢
      have : others x j = k - 1 := by omega
      rw [this]
  have hr0 : ∀ j ≠ i, x j = false → rv T (eqA T V W) j τ x = 0 := by
    intro j ne hj
    unfold rv
    rw [rate, if_neg (by simp [hj])]
  set F : ℕ → ℝ := fun m => if x i = true then W m τ else V m τ with hF
  have hup : ∀ y : Cfg N, y i = x i → eqU T V W i (T - τ) y = F (others y i) := by
    intro y hy
    simp only [eqU, sub_sub_cancel, hy, hF]
  have so := sum_others i x (fun j => rv T (eqA T V W) j τ x) F ρ 0
    (eqU T V W i (T - τ)) hup hr1 hr0
  have split : gen (fun j => rv T (eqA T V W) j τ x) x (eqU T V W i (T - τ))
      = rv T (eqA T V W) i τ x * (eqU T V W i (T - τ) (flip i x)
          - eqU T V W i (T - τ) x)
        + (k:ℝ) * ρ * (F (k - 1) - F k) := by
    rw [hkd, ← so]
    exact (Finset.add_sum_erase _ (fun j => rv T (eqA T V W) j τ x
      * (eqU T V W i (T - τ) (flip j x) - eqU T V W i (T - τ) x))
      (Finset.mem_univ i)).symm
  change K τ = fv T (eqA T V W) i τ x
    + gen (fun j => rv T (eqA T V W) j τ x) x (eqU T V W i (T - τ))
  rw [split]
  have ev : ∀ y, eqU T V W i (T - τ) y
      = if y i = true then W (others y i) τ else V (others y i) τ := fun y => by
    simp only [eqU, sub_sub_cancel]
  have own : rv T (eqA T V W) i τ x = if x i = true then W k τ - V k τ else 0 := by
    unfold rv; rw [rate]
  have fvo : fv T (eqA T V W) i τ x = (rv T (eqA T V W) i τ x)^2/2 := rfl
  rw [fvo, own, ev, ev, flip_self, others_flip_self, ← hkd]
  by_cases ci : x i = true
  · simp only [hK, hρ, hF, ci, Bool.not_true, Bool.false_eq_true, if_false, if_true]
    ring
  · have cf : x i = false := by simpa using ci
    simp only [hK, hρ, hF, cf, Bool.not_false, Bool.false_eq_true, if_false, if_true]
    ring

lemma eqA_br (hT : 0 ≤ T) (s : Sym T (N-1) g0 g1 V W) (i : Fin N) :
    ∀ t ∈ Icc 0 T, ∀ x, eqA T V W i t x
      = max (-(eqU T V W i t (flip i x) - eqU T V W i t x)) 0 := by
  intro t ht x
  have m := refl_mem ht
  have Z := s.Znn _ (others_le x i) _ m
  unfold eqA eqU
  rw [clT_id m, flip_self, others_flip_self]
  by_cases c : x i = true
  · simp only [c, Bool.not_true, Bool.false_eq_true, if_false, if_true, neg_sub]
  · have cf : x i = false := by simpa using c
    simp only [cf, Bool.not_false, Bool.false_eq_true, if_false, if_true, neg_sub]
    exact (max_eq_right (by linarith)).symm

/-- **Existence**: the symmetric profile is a Markov perfect equilibrium. -/
theorem sym_mpe (hT : 0 ≤ T) (s : Sym T (N-1) g0 g1 V W) :
    IsMPE T (fun i : Fin N => cost g0 g1 i) (eqA T V W) :=
  verification hT (eqA_adm hT s) (eqU T V W) (eqU_value hT s) (eqA_br hT s)

end

/-! ### The nonlinear system of the values -/

lemma BLx.sum {X ι : Type*} [PseudoMetricSpace X] (S : Finset ι) {f : ι → X → ℝ}
    (h : ∀ j ∈ S, BLx (f j)) : BLx (fun x => ∑ j ∈ S, f j x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using BLx.const (X := X) 0
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact BLx.add (h a (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

noncomputable def trunc (R z : ℝ) : ℝ := cl (2*R) (z + R) - R

lemma trunc_id {R z : ℝ} (h : |z| ≤ R) : trunc R z = z := by
  have := abs_le.1 h
  unfold trunc
  rw [cl_id (by linarith [this.1]) (by linarith [this.2])]; ring

abbrev Vals (N : ℕ) := Fin N → Cfg N → ℝ

lemma BLx_trunc (R : ℝ≥0) (j : Fin N) (x : Cfg N) : BLx (fun v : Vals N => trunc R (v j x)) := by
  have g : LipschitzWith 1 (fun v : Vals N => v j x) :=
    ((LipschitzWith.eval x).comp (LipschitzWith.eval j)).weaken (by simp)
  have h1 : LipschitzWith 1 (fun v : Vals N => v j x + (R:ℝ)) := by
    refine LipschitzWith.of_dist_le_mul (fun a b => ?_)
    rw [dist_add_right]; exact g.dist_le_mul a b
  have h2 : LipschitzWith 1 (fun v : Vals N => cl (2*R) (v j x + R)) := (h1.min_const _).const_max _
  refine ⟨R, 1, fun v => ?_, LipschitzWith.of_dist_le_mul (fun a b => ?_)⟩
  · have := cl_mem (a := 2*(R:ℝ)) (mul_nonneg zero_le_two R.coe_nonneg) (v j x + R)
    unfold trunc; rw [abs_le]; constructor <;> linarith [this.1, this.2]
  · unfold trunc; rw [dist_sub_right]; exact h2.dist_le_mul a b

/-- Right side of the Nash system on `{0,1}^N`, truncated at `R`. -/
noncomputable def nl (R : ℝ) (_ : ℝ) (v : Vals N) : Vals N := fun i x =>
  -(max (-(trunc R (v i (flip i x)) - trunc R (v i x))) 0)^2/2
  + ∑ j ∈ Finset.univ.erase i, max (-(trunc R (v j (flip j x)) - trunc R (v j x))) 0
      * (trunc R (v i (flip j x)) - trunc R (v i x))

lemma nl_car (R : ℝ≥0) : ∃ K : ℝ≥0, ∃ C : ℝ, Car (nl (N := N) R) K C := by
  have d : ∀ (i j : Fin N) (x : Cfg N),
      BLx (fun v : Vals N => trunc R (v i (flip j x)) - trunc R (v i x)) := fun i j x =>
    (BLx_trunc R i _).sub (BLx_trunc R i _)
  have h : ∀ p : Fin N × Cfg N, BLx (fun v : Vals N => nl R 0 v p.1 p.2) := fun p =>
    ((((d p.1 p.1 p.2).neg.pos.sq.neg.half).add
      (BLx.sum _ (fun j _ => (d j j p.2).neg.pos.mul (d p.1 j p.2)))))
  choose M K b using h
  set K' := Finset.univ.sup K with hK
  set M' := Finset.univ.sup M with hM
  have nb : ∀ v : Vals N, ‖nl R 0 v‖ ≤ (M':ℝ) := by
    intro v
    refine (pi_norm_le_iff_of_nonneg M'.coe_nonneg).2 (fun i => ?_)
    refine (pi_norm_le_iff_of_nonneg M'.coe_nonneg).2 (fun x => ?_)
    exact ((b (i,x)).1 v).trans (NNReal.coe_le_coe.2 (Finset.le_sup (Finset.mem_univ (i,x))))
  have lp : LipschitzWith K' (nl (N := N) R 0) := by
    refine LipschitzWith.of_dist_le_mul (fun a c => ?_)
    have c0 : 0 ≤ (K':ℝ) * dist a c := mul_nonneg K'.coe_nonneg dist_nonneg
    refine (dist_pi_le_iff c0).2 (fun i => (dist_pi_le_iff c0).2 (fun x => ?_))
    exact ((b (i,x)).2.dist_le_mul a c).trans (mul_le_mul_of_nonneg_right
      (NNReal.coe_le_coe.2 (Finset.le_sup (Finset.mem_univ (i,x)))) dist_nonneg)
  exact ⟨K', M', ⟨fun _ => stronglyMeasurable_const, fun _ => lp, fun _ => nb 0⟩⟩

/-- A profile whose rates are a.e. the best replies to its own values has those values solving
the Nash system. -/
lemma nash_form {T : ℝ} (hT : 0 ≤ T) {G : Fin N → Cfg N → ℝ} {a : Fin N → ℝ → Cfg N → ℝ}
    (v : Vals N → Prop) (u : Fin N → ℝ → Cfg N → ℝ) (hu : ∀ i, IsValue T (G i) a i (u i))
    (br : ∀ i x, ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      a i t x = max (-(u i t (flip i x) - u i t x)) 0)
    (R : ℝ≥0) (bd : ∀ i, ∀ t ∈ Icc 0 T, ∀ x, |u i t x| ≤ R) :
    ∀ τ ∈ Icc 0 T, (fun i => u i (T - τ)) = (fun i x => G i x)
      + ∫ s in (0:ℝ)..τ, nl R s (fun i => u i (T - s)) := by
  intro τ hτ
  have cc : Continuous (fun s => nl (N := N) R s (fun i => u i (T - s))) := by
    obtain ⟨K, C, car⟩ := nl_car (N := N) R
    exact (car.lip 0).continuous.comp
      (continuous_pi (fun i => (hu i).cont.comp (continuous_const.sub continuous_id)))
  funext i x
  have e := (value_iff hT (hu i).cont).1 (hu i)
  have eq : u i (T - τ) x = G i x + ∫ s in (0:ℝ)..τ,
      (fv T a i s x + gen (fun j => rv T a j s x) x (u i (T - s))) := e.2 τ hτ x
  have ii : IntervalIntegrable (fun s => nl (N := N) R s (fun i => u i (T - s))) volume 0 τ :=
    cc.intervalIntegrable _ _
  have ap : (∫ s in (0:ℝ)..τ, nl (N := N) R s (fun i => u i (T - s))) i x
      = ∫ s in (0:ℝ)..τ, nl (N := N) R s (fun i => u i (T - s)) i x :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Cfg N => ℝ) x).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Cfg N → ℝ) i)).intervalIntegral_comp_comm
      ii).symm
  rw [Pi.add_apply, Pi.add_apply, ap, eq]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  -- the rates are the best replies for a.e. time to go
  have ae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Icc 0 T → ∀ j : Fin N,
      a j t x = max (-(u j t (flip j x) - u j t x)) 0 := by
    refine (ae_restrict_iff' measurableSet_Icc).1 ?_
    exact ae_all_iff.2 (fun j => br j x)
  have mp : MeasurePreserving (fun s : ℝ => T - s) volume volume :=
    Measure.measurePreserving_sub_left volume T
  have ae' := mp.quasiMeasurePreserving.ae ae
  refine ae'.mono (fun s hs ms => ?_)
  rw [uIoc_of_le hτ.1] at ms
  have m : s ∈ Icc 0 T := ⟨ms.1.le, ms.2.trans hτ.2⟩
  have m' := refl_mem m
  have h := hs m'
  have tr : ∀ j y, trunc R (u j (T - s) y) = u j (T - s) y := fun j y =>
    trunc_id (bd j _ m' y)
  have split : gen (fun j => rv T a j s x) x (u i (T - s))
      = rv T a i s x * (u i (T-s) (flip i x) - u i (T-s) x)
        + ∑ j ∈ Finset.univ.erase i, rv T a j s x * (u i (T-s) (flip j x) - u i (T-s) x) :=
    (Finset.add_sum_erase _ (fun j => rv T a j s x * (u i (T-s) (flip j x) - u i (T-s) x))
      (Finset.mem_univ i)).symm
  have oth : ∑ j ∈ Finset.univ.erase i, rv T a j s x * (u i (T-s) (flip j x) - u i (T-s) x)
      = ∑ j ∈ Finset.univ.erase i, max (-(u j (T-s) (flip j x) - u j (T-s) x)) 0
          * (u i (T-s) (flip j x) - u i (T-s) x) :=
    Finset.sum_congr rfl (fun j _ => by unfold rv; rw [h j])
  unfold nl
  simp only [tr]
  rw [split, oth]
  unfold fv rv
  rw [h i]
  rcases le_total (u i (T-s) (flip i x) - u i (T-s) x) 0 with c | c
  · rw [max_eq_left (by linarith : (0:ℝ) ≤ -(u i (T-s) (flip i x) - u i (T-s) x))]; ring
  · rw [max_eq_right (by linarith : -(u i (T-s) (flip i x) - u i (T-s) x) ≤ 0)]; ring

/-- **Uniqueness**: every Markov perfect equilibrium is the symmetric one, a.e. in time. -/
theorem sym_unique {T : ℝ} (hT : 0 ≤ T) {g0 g1 : ℕ → ℝ} {V W : ℕ → ℝ → ℝ}
    (s : Sym T (N-1) g0 g1 V W) {a : Fin N → ℝ → Cfg N → ℝ}
    (h : IsMPE T (fun i => cost g0 g1 i) a) (i : Fin N) (x : Cfg N) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)), a i t x = eqA T V W i t x := by
  have ex : ∀ i : Fin N, ∃ v, IsValue T (cost g0 g1 i) a i v := fun i =>
    value_exists hT _ h.adm i
  choose v hv using ex
  have br : ∀ i x, ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      a i t x = max (-(v i t (flip i x) - v i t x)) 0 := fun i x =>
    necessity hT h v hv i x
  have bnd : ∀ u : Fin N → ℝ → Cfg N → ℝ, (∀ i, Continuous (u i)) →
      ∃ B : ℝ, ∀ i, ∀ t ∈ Icc 0 T, ∀ x, |u i t x| ≤ B := by
    intro u uc
    have c : Continuous (fun t => (fun i => u i t : Vals N)) := continuous_pi uc
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
      c.continuousOn
    refine ⟨B, fun i t ht x => ?_⟩
    exact (norm_le_pi_norm (u i t) x).trans ((norm_le_pi_norm (fun i => u i t) i).trans (hB t ht))
  obtain ⟨B1, h1⟩ := bnd v (fun i => (hv i).cont)
  obtain ⟨B2, h2⟩ := bnd (eqU T V W) (eqU_cont s)
  set R : ℝ≥0 := (max B1 B2).toNNReal with hR
  have r1 : ∀ i, ∀ t ∈ Icc 0 T, ∀ x, |v i t x| ≤ R := fun i t ht x =>
    (h1 i t ht x).trans ((le_max_left _ _).trans (Real.le_coe_toNNReal _))
  have r2 : ∀ i, ∀ t ∈ Icc 0 T, ∀ x, |eqU T V W i t x| ≤ R := fun i t ht x =>
    (h2 i t ht x).trans ((le_max_right _ _).trans (Real.le_coe_toNNReal _))
  have br2 : ∀ i x, ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      eqA T V W i t x = max (-(eqU T V W i t (flip i x) - eqU T V W i t x)) 0 := fun i x =>
    (ae_restrict_mem measurableSet_Icc).mono (fun t ht => eqA_br hT s i t ht x)
  have n1 := nash_form (N := N) hT (G := fun i => cost g0 g1 i) (fun _ => True) v hv br R r1
  have n2 := nash_form (N := N) hT (G := fun i => cost g0 g1 i) (fun _ => True) (eqU T V W)
    (eqU_value hT s) br2 R r2
  obtain ⟨K, C, car⟩ := nl_car (N := N) R
  have c1 : Continuous (fun τ => (fun i => v i (T - τ) : Vals N)) :=
    continuous_pi (fun i => (hv i).cont.comp (continuous_const.sub continuous_id))
  have c2 : Continuous (fun τ => (fun i => eqU T V W i (T - τ) : Vals N)) :=
    continuous_pi (fun i => (eqU_cont s i).comp (continuous_const.sub continuous_id))
  have same := car.unique hT c1 c2 n1 n2
  refine ((br i x).and (ae_restrict_mem measurableSet_Icc)).mono (fun t ht => ?_)
  obtain ⟨e, m⟩ := ht
  have s' := congr_fun (same (T - t) (refl_mem m)) i
  simp only [sub_sub_cancel] at s'
  rw [e, s', eqA_br hT s i t m x]

end B93


/-! # The example: `G(0,m) = 0`, `G(1,m) = g(m)` -/

open MeasureTheory Set Filter intervalIntegral
open scoped Topology NNReal

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace B93
open BL

/-- The data of the example: `al > 0`, `T > 0`, `g` continuous, non-increasing, `al` on
`(-inf, th0]`, `0` on `[th1, inf)`. -/
structure Data (al T th0 th1 : ℝ) (g : ℝ → ℝ) : Prop where
  al0 : 0 < al
  T0 : 0 < T
  th00 : 0 < th0
  th01 : th0 < th1
  cont : Continuous g
  anti : Antitone g
  low : ∀ m ≤ th0, g m = al
  high : ∀ m, th1 ≤ m → g m = 0

variable {al T th0 th1 : ℝ} {g : ℝ → ℝ}

lemma Data.nn (D : Data al T th0 th1 g) (m : ℝ) : 0 ≤ g m := by
  have := D.anti (le_max_left m th1)
  rwa [D.high _ (le_max_right _ _)] at this

lemma Data.le (D : Data al T th0 th1 g) (m : ℝ) : g m ≤ al := by
  have := D.anti (min_le_left m th0)
  rwa [D.low _ (min_le_right _ _)] at this

/-! ## The values `W_k` -/

/-- Level `k`: `W' = -W^2/2 - k W (W - Wp)`, `0 <= W <= al`. -/
structure WL (al T c k : ℝ) (Wp W : ℝ → ℝ) : Prop where
  cont : Continuous W
  init : W 0 = c
  d : ∀ t ∈ Icc 0 T, HasDerivWithinAt W (-(W t)^2/2 - k * W t * (W t - Wp t)) (Icc 0 T) t
  bd : ∀ t ∈ Icc 0 T, 0 ≤ W t ∧ W t ≤ al
  zero : c = 0 → ∀ t ∈ Icc 0 T, W t = 0

lemma wl_exists (al T : ℝ) (ha : 0 < al) (hT : 0 ≤ T) (c k : ℝ) (c0 : 0 ≤ c) (ca : c ≤ al)
    (k0 : 0 ≤ k) (Wp : ℝ → ℝ) (cp : Continuous Wp) (bp : ∀ t ∈ Icc 0 T, 0 ≤ Wp t ∧ Wp t ≤ al) :
    ∃ W, WL al T c k Wp W := by
  set F : ℝ → ℝ → ℝ := fun s z =>
    -(cl al z)^2/2 - k * cl al z * (cl al z - cl al (Wp s)) with hF
  have Fc : Continuous (Function.uncurry F) := by
    unfold Function.uncurry; simp only [hF, cl]; fun_prop
  have cs : ∀ x : ℝ, 0 ≤ cl al x ∧ cl al x ≤ al := cl_mem ha.le
  have car : ∃ L : ℝ≥0, ∃ C : ℝ, Car F L C := by
    set a : ℝ≥0 := al.toNNReal with haa
    have ea : (a:ℝ) = al := Real.coe_toNNReal al ha.le
    set kk : ℝ≥0 := k.toNNReal with hkk
    have ek : (kk:ℝ) = k := Real.coe_toNNReal k k0
    have cst : ∀ s : ℝ, |cl al s| ≤ (a:ℝ) := fun s => by
      rw [abs_of_nonneg (cs s).1, ea]; exact (cs s).2
    have hcl : BL a 1 (fun x : ℝ => cl al x) :=
      ⟨fun x => cst _, (LipschitzWith.id.min_const _).const_max _⟩
    have k1 : |k| ≤ (kk:ℝ) := by rw [abs_of_nonneg k0, ek]
    have half : |((1:ℝ)/2)| ≤ ((1:ℝ≥0):ℝ) := by norm_num
    have pp : ∀ s : ℝ, ∃ M L : ℝ≥0, BL M L (F s) ∧ M = a*a*1 + kk*a*(a+a) ∧
        L = (a*a*0 + 1 * (a*1 + a*1)) + (kk*a*(1+0) + (a+a)*(kk*1 + a*0)) := by
      intro s
      have q := ((hcl.mul hcl).mul (BL.const (X := ℝ) (1/2) half)).neg.sub
        (((BL.const (X := ℝ) k k1).mul hcl).mul (hcl.sub (BL.const (cl al (Wp s)) (cst _))))
      have e : F s = fun x => -(cl al x * cl al x * (1/2))
          - k * cl al x * (cl al x - cl al (Wp s)) := by
        funext x; simp only [hF]; ring
      rw [e]
      exact ⟨_, _, q, rfl, rfl⟩
    set M : ℝ≥0 := a*a*1 + kk*a*(a+a)
    set L : ℝ≥0 := (a*a*0 + 1 * (a*1 + a*1)) + (kk*a*(1+0) + (a+a)*(kk*1 + a*0))
    have pp' : ∀ s, BL M L (F s) := fun s => by
      obtain ⟨M', L', q, e1, e2⟩ := pp s
      rw [e1, e2] at q; exact q
    refine ⟨L, M, ⟨fun x => ?_, fun s => (pp' s).2, fun s => (pp' s).1 0⟩⟩
    exact (Fc.comp (continuous_id.prodMk continuous_const)).stronglyMeasurable
  obtain ⟨L, C, car⟩ := car
  obtain ⟨W, Wc, We⟩ := car.exists hT c
  have z : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have W0 : W 0 = c := by rw [We 0 z, intervalIntegral.integral_same, add_zero]
  have d := fun t (ht : t ∈ Icc 0 T) => car.deriv Fc Wc We ht
  have lo : ∀ t ∈ Icc 0 T, 0 ≤ W t := by
    refine nonneg_of_deriv d (by rw [W0]; exact c0) (fun t ht neg => ?_)
    simp only [hF, cl_of_nonpos neg.le]; simp
  have hi : ∀ t ∈ Icc 0 T, 0 ≤ al - W t := by
    refine nonneg_of_deriv (fun t ht => (d t ht).const_sub al) (by rw [W0]; linarith)
      (fun t ht neg => ?_)
    have h : al ≤ W t := by linarith
    simp only [hF, cl_of_ge ha.le h]
    have h1 := mul_nonneg (mul_nonneg k0 ha.le) (sub_nonneg.2 (cs (Wp t)).2)
    have h2 := sq_nonneg al
    linarith
  have bd : ∀ t ∈ Icc 0 T, 0 ≤ W t ∧ W t ≤ al := fun t ht =>
    ⟨lo t ht, sub_nonneg.1 (hi t ht)⟩
  refine ⟨W, Wc, W0, fun t ht => ?_, bd, fun c00 t ht => ?_⟩
  · refine (d t ht).congr_deriv ?_
    have e : cl al (W t) = W t := cl_id (bd t ht).1 (bd t ht).2
    have e2 : cl al (Wp t) = Wp t := cl_id (bp t ht).1 (bp t ht).2
    simp only [hF, e, e2]
  · have zero : ∀ s ∈ Icc 0 T, (fun _ => (0:ℝ)) s
        = c + ∫ u in (0:ℝ)..s, F u ((fun _ => (0:ℝ)) u) := by
      intro s hs
      have : ∀ u : ℝ, F u 0 = 0 := fun u => by simp only [hF, cl_of_nonpos (le_refl (0:ℝ))]; simp
      simp only [this, intervalIntegral.integral_zero, add_zero, c00]
    exact car.unique hT Wc continuous_const We zero t ht

/-- All levels. -/
lemma wl_all (D : Data al T th0 th1 g) (n : ℕ) : ∃ W : ℕ → ℝ → ℝ, ∀ k : ℕ,
    WL al T (g ((k:ℝ)/n)) k (W (k-1)) (W k) := by
  have T0 := D.T0.le
  let Q : (ℝ → ℝ) → Prop := fun q => Continuous q ∧ ∀ t ∈ Icc 0 T, 0 ≤ q t ∧ q t ≤ al
  have ex : ∀ (k : ℕ) (p : ℝ → ℝ), Q p → ∃ W, WL al T (g ((k:ℝ)/n)) k p W := fun k p hp =>
    wl_exists al T D.al0 T0 _ _ (D.nn _) (D.le _) (Nat.cast_nonneg _) p hp.1 hp.2
  -- level 0 does not use its predecessor
  obtain ⟨W0, h0⟩ := ex 0 (fun _ => 0) ⟨continuous_const, fun _ _ => ⟨le_rfl, D.al0.le⟩⟩
  have h0' : WL al T (g (((0:ℕ):ℝ)/n)) ((0:ℕ):ℝ) W0 W0 := by
    refine ⟨h0.cont, h0.init, fun t ht => (h0.d t ht).congr_deriv ?_, h0.bd, h0.zero⟩
    simp
  have step : ∀ (k : ℕ) (p : {q // Q q}), ∃ W, WL al T (g (((k+1:ℕ):ℝ)/n)) ((k+1:ℕ):ℝ) p.1 W :=
    fun k p => ex (k+1) p.1 p.2
  choose nx hnx using step
  let S : ℕ → {q // Q q} := fun k => Nat.rec (motive := fun _ => {q // Q q})
    ⟨W0, h0.cont, h0.bd⟩
    (fun k p => ⟨nx k p, (hnx k p).cont, (hnx k p).bd⟩) k
  refine ⟨fun k => (S k).1, fun k => ?_⟩
  cases k with
  | zero => exact h0'
  | succ k => exact hnx k (S k)

/-- The levels give a symmetric solution with `V = 0`. -/
lemma data_sym (D : Data al T th0 th1 g) (n : ℕ) {W : ℕ → ℝ → ℝ}
    (h : ∀ k : ℕ, WL al T (g ((k:ℝ)/n)) k (W (k-1)) (W k)) :
    Sym T n (fun _ => 0) (fun k => g ((k:ℝ)/n)) (fun _ _ => 0) W := by
  refine ⟨fun _ _ => continuous_const, fun k _ => (h k).cont, fun _ _ => rfl,
    fun k _ => (h k).init, fun k _ t ht => ?_, fun k _ t ht => ?_, fun k _ t ht => ?_⟩
  · simp [hasDerivWithinAt_const]
  · simpa only [sub_zero] using (h k).d t ht
  · rw [sub_zero]; exact ((h k).bd t ht).1

/-! ## The game and its equilibrium -/

variable {N : ℕ}

/-- Terminal cost of player `i`: `g(share of the others in state 1)` in state 1, `0` in state 0. -/
noncomputable def Gex (g : ℝ → ℝ) (i : Fin N) (x : Cfg N) : ℝ :=
  if x i = true then g ((others x i : ℝ)/((N-1 : ℕ) : ℝ)) else 0

lemma Gex_eq (g : ℝ → ℝ) (i : Fin N) :
    Gex g i = cost (fun _ => 0) (fun k => g ((k:ℝ)/((N-1 : ℕ):ℝ))) i := rfl

/-- The configuration is above the threshold: `#ones > th1 (N-1) + 1`. -/
def Above (th1 : ℝ) (x : Cfg N) : Prop := th1 * ((N-1 : ℕ):ℝ) + 1 < (ones x : ℝ)

/-- **(1)-(3).**  A Markov perfect equilibrium exists; it is unique a.e.; above the threshold it
does not move. -/
theorem example_mpe (D : Data al T th0 th1 g) (N : ℕ) :
    ∃ astar : Fin N → ℝ → Cfg N → ℝ,
      IsMPE T (Gex g) astar ∧
      (∀ a, IsMPE T (Gex g) a → ∀ i x, ∀ᵐ t ∂(volume.restrict (Icc 0 T)), a i t x = astar i t x) ∧
      (∀ x, Above th1 x → ∀ i t, astar i t x = 0) := by
  obtain ⟨W, h⟩ := wl_all D (N-1)
  have s := data_sym D (N-1) h
  have T0 := D.T0.le
  refine ⟨eqA T (fun _ _ => 0) W, sym_mpe T0 s, fun a ha i x => sym_unique T0 s ha i x,
    fun x hx i t => ?_⟩
  unfold eqA
  split_ifs with c
  swap
  · rfl
  have e := others_ones x i
  rw [if_pos c] at e
  unfold Above at hx
  set n : ℕ := N-1 with hn
  have hk := others_le x i
  rw [← hn] at hk
  have big : th1 * (n:ℝ) < (others x i : ℝ) := by
    have : (ones x : ℝ) = (others x i : ℝ) + 1 := by exact_mod_cast e
    linarith
  have th10 : 0 < th1 := D.th00.trans D.th01
  have npos : (0:ℝ) < n := by
    have : 0 < others x i := by
      have : (0:ℝ) < (others x i : ℝ) :=
        lt_of_le_of_lt (mul_nonneg th10.le (Nat.cast_nonneg _)) big
      exact_mod_cast this
    have : 0 < n := lt_of_lt_of_le this hk
    exact_mod_cast this
  have z : g ((others x i : ℝ)/(n:ℝ)) = 0 := by
    refine D.high _ ?_
    rw [le_div_iff₀ npos]; exact big.le
  rw [(h (others x i)).zero z _ (clT_mem T0 _)]
  simp

/-! ## The forward equation: the share stays constant -/

/-- `p t y` = probability of configuration `y` at time `t`, started from `x0` under `a`. -/
def IsLaw (T : ℝ) (a : Fin N → ℝ → Cfg N → ℝ) (x0 : Cfg N) (p : ℝ → Cfg N → ℝ) : Prop :=
  Continuous p ∧ ∀ t ∈ Icc 0 T, ∀ y, p t y = (if y = x0 then 1 else 0)
    + ∫ s in (0:ℝ)..t, ∑ j, (p s (flip j y) * a j s (flip j y) - p s y * a j s y)

lemma law_const {a : Fin N → ℝ → Cfg N → ℝ} (ha : ∀ i, Adm (a i)) {T : ℝ} (hT : 0 ≤ T)
    (x0 : Cfg N) (still : ∀ j, ∀ᵐ t ∂(volume.restrict (Icc 0 T)), a j t x0 = 0) :
    IsLaw T a x0 (fun _ y => if y = x0 then 1 else 0) ∧
    ∀ p, IsLaw T a x0 p → ∀ t ∈ Icc 0 T, ∀ y, p t y = if y = x0 then 1 else 0 := by
  set δ : Cfg N → ℝ := fun y => if y = x0 then 1 else 0 with hδ
  have zero : ∀ t ∈ Icc 0 T, ∀ y, ∫ s in (0:ℝ)..t,
      ∑ j, (δ (flip j y) * a j s (flip j y) - δ y * a j s y) = 0 := by
    intro t ht y
    have z : ∀ j (z : Cfg N), ∀ᵐ s ∂(volume.restrict (Icc 0 T)), δ z * a j s z = 0 := by
      intro j z
      by_cases c : z = x0
      · subst c; exact (still j).mono (fun s hs => by rw [hs, mul_zero])
      · exact Eventually.of_forall (fun s => by simp [hδ, c])
    have ae : ∀ᵐ s ∂(volume.restrict (Icc 0 T)),
        ∑ j, (δ (flip j y) * a j s (flip j y) - δ y * a j s y) = 0 := by
      have h1 := ae_all_iff.2 (fun j => z j (flip j y))
      have h2 := ae_all_iff.2 (fun j => z j y)
      refine (h1.and h2).mono (fun s hs => Finset.sum_eq_zero (fun j _ => ?_))
      rw [hs.1 j, hs.2 j, sub_zero]
    rw [ae_restrict_iff' measurableSet_Icc] at ae
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)), intervalIntegral.integral_zero]
    refine ae.mono (fun s hs ms => hs ?_)
    rw [uIoc_of_le ht.1] at ms
    exact ⟨ms.1.le, ms.2.trans ht.2⟩
  have sol : IsLaw T a x0 (fun _ => δ) := by
    refine ⟨continuous_const, fun t ht y => ?_⟩
    rw [zero t ht y, add_zero]
  refine ⟨sol, fun p hp t ht y => ?_⟩
  -- uniqueness for the forward equation
  obtain ⟨C, C0, hC⟩ := adm_bound ha
  set F : ℝ → (Cfg N → ℝ) → Cfg N → ℝ := fun s q y =>
    ∑ j, (q (flip j y) * a j s (flip j y) - q y * a j s y) with hF
  have car : Car F ((2 * N * C).toNNReal) 0 := by
    have c0 : (0:ℝ) ≤ 2 * N * C := mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) C0
    refine ⟨fun q => ?_, fun s => ?_, fun s => ?_⟩
    · refine (measurable_pi_iff.2 (fun y => ?_)).stronglyMeasurable
      refine Finset.measurable_sum _ (fun j _ => ?_)
      exact (((ha j).meas _).const_mul _).sub (((ha j).meas _).const_mul _)
    · refine LipschitzWith.of_dist_le_mul (fun q r => ?_)
      rw [Real.coe_toNNReal _ c0]
      refine (dist_pi_le_iff (mul_nonneg c0 dist_nonneg)).2 (fun y => ?_)
      rw [Real.dist_eq]
      have e : F s q y - F s r y = ∑ j, ((q (flip j y) - r (flip j y)) * a j s (flip j y)
          - (q y - r y) * a j s y) := by
        simp only [hF]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [e]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have b : ∀ (j : Fin N) (z w : Cfg N), |(q z - r z) * a j s w| ≤ dist q r * C := by
        intro j z w
        rw [abs_mul, abs_of_nonneg (hC j s w).1]
        have h := dist_le_pi_dist q r z
        rw [Real.dist_eq] at h
        exact mul_le_mul h (hC j s w).2 (hC j s w).1 dist_nonneg
      have : ∀ j : Fin N, |(q (flip j y) - r (flip j y)) * a j s (flip j y)
          - (q y - r y) * a j s y| ≤ 2 * C * dist q r := by
        intro j
        refine (abs_sub _ _).trans ?_
        have := b j (flip j y) (flip j y)
        have := b j y y
        linarith
      refine (Finset.sum_le_sum (fun j _ => this j)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by ring)
    · have : F s 0 = 0 := by funext y; simp [hF]
      rw [this, norm_zero]
  have conv : ∀ q : ℝ → Cfg N → ℝ, IsLaw T a x0 q → ∀ t ∈ Icc 0 T,
      q t = δ + ∫ s in (0:ℝ)..t, F s (q s) := by
    intro q hq t ht
    funext y
    rw [Pi.add_apply, int_apply (car.int hq.1 0 t)]
    exact hq.2 t ht y
  have := car.unique hT hp.1 continuous_const (conv p hp) (conv _ sol) t ht
  exact congr_fun this y

/-- **(3), the law.**  From a configuration above the threshold, under any Markov perfect
equilibrium, the law of the configuration is the point mass at the start for all times. -/
theorem example_stays (D : Data al T th0 th1 g) {a : Fin N → ℝ → Cfg N → ℝ}
    (h : IsMPE T (Gex g) a) (x0 : Cfg N) (hx : Above th1 x0) :
    IsLaw T a x0 (fun _ y => if y = x0 then 1 else 0) ∧
    ∀ p, IsLaw T a x0 p → ∀ t ∈ Icc 0 T, ∀ y, p t y = if y = x0 then 1 else 0 := by
  obtain ⟨astar, _, un, still⟩ := example_mpe D N
  refine law_const h.adm D.T0.le x0 (fun j => ?_)
  exact (un a h j x0).mono (fun t ht => by rw [ht, still x0 hx])

/-! ## (4) The control problem -/

/-- An admissible flow from `n0`: bounded non-negative controls, `n' = (1-n) a0 - n a1`. -/
structure Flow (T n0 : ℝ) (a0 a1 n : ℝ → ℝ) : Prop where
  m0 : Measurable a0
  m1 : Measurable a1
  b0 : ∃ C, ∀ t, 0 ≤ a0 t ∧ a0 t ≤ C
  b1 : ∃ C, ∀ t, 0 ≤ a1 t ∧ a1 t ≤ C
  cont : Continuous n
  mem : ∀ t ∈ Icc 0 T, 0 ≤ n t ∧ n t ≤ 1
  eq : ∀ t ∈ Icc 0 T, n t = n0 + ∫ s in (0:ℝ)..t, ((1 - n s) * a0 s - n s * a1 s)

/-- The potential. -/
noncomputable def Phi (g : ℝ → ℝ) (m : ℝ) : ℝ := ∫ y in (0:ℝ)..m, g y

noncomputable def Jcost (T : ℝ) (g : ℝ → ℝ) (a0 a1 n : ℝ → ℝ) : ℝ :=
  (∫ t in (0:ℝ)..T, (n t * (a1 t)^2 + (1 - n t) * (a0 t)^2)/2) + Phi g (n T)

/-- `g` is the derivative of the potential. -/
theorem Phi_deriv (D : Data al T th0 th1 g) (m : ℝ) : HasDerivAt (Phi g) (g m) m :=
  (D.cont.integral_hasStrictDerivAt 0 m).hasDerivAt

lemma Phi_low (D : Data al T th0 th1 g) {m : ℝ} (h0 : 0 ≤ m) (h : m ≤ th0) : Phi g m = al * m := by
  unfold Phi
  rw [intervalIntegral.integral_congr (g := fun _ => al), intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_comm]
  intro y hy
  rw [uIcc_of_le h0] at hy
  exact D.low y (hy.2.trans h)

lemma Phi_mono (D : Data al T th0 th1 g) {a b : ℝ} (h : a ≤ b) : Phi g a ≤ Phi g b := by
  unfold Phi
  have i : ∀ u v, IntervalIntegrable g volume u v := fun u v => D.cont.intervalIntegrable u v
  rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 a) (i a b)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg h (fun y _ => D.nn y))

/-- **(4a)** Every flow that ends at or above `th0` costs at least `al th0`. -/
theorem cost_above (D : Data al T th0 th1 g) {n0 : ℝ} {a0 a1 n : ℝ → ℝ} (F : Flow T n0 a0 a1 n)
    (h : th0 ≤ n T) : al * th0 ≤ Jcost T g a0 a1 n := by
  have k : 0 ≤ ∫ t in (0:ℝ)..T, (n t * (a1 t)^2 + (1 - n t) * (a0 t)^2)/2 := by
    refine intervalIntegral.integral_nonneg D.T0.le (fun t ht => div_nonneg (add_nonneg ?_ ?_)
      zero_le_two)
    · exact mul_nonneg (F.mem t ht).1 (sq_nonneg _)
    · exact mul_nonneg (sub_nonneg.2 (F.mem t ht).2) (sq_nonneg _)
  have p := Phi_mono D h
  rw [Phi_low D D.th00.le le_rfl] at p
  unfold Jcost; linarith

/-- `c = al T / 2`. -/
noncomputable def cc (al T : ℝ) : ℝ := al * T / 2

/-- The explicit flow: state-1 players leave at rate `al/(1 + al (T-t)/2)`. -/
noncomputable def mflow (al T n0 t : ℝ) : ℝ :=
  n0 * ((1 + al * (T - clT T t)/2)/(1 + cc al T))^2
noncomputable def mrate (al T t : ℝ) : ℝ := al / (1 + al * (T - clT T t)/2)

lemma den_T {al T t : ℝ} (ha : 0 < al) (hT : 0 ≤ T) : 1 ≤ 1 + al * (T - clT T t)/2 := by
  have := mul_nonneg ha.le (sub_nonneg.2 (clT_mem hT t).2)
  linarith

lemma cc_pos {al T : ℝ} (ha : 0 < al) (hT : 0 < T) : 0 < cc al T := by
  unfold cc; positivity

lemma flow_data (ha : 0 < al) (hT : 0 < T) {n0 : ℝ} (n00 : 0 ≤ n0) (n01 : n0 ≤ 1) :
    Flow T n0 (fun _ => 0) (mrate al T) (mflow al T n0) ∧
    (∀ t ∈ Icc 0 T, mflow al T n0 t * mrate al T t ^ 2 = n0 * al^2 / (1 + cc al T)^2) ∧
    mflow al T n0 T = n0 / (1 + cc al T)^2 ∧ mflow al T n0 0 = n0 := by
  have c0 := cc_pos ha hT
  have T0 := hT.le
  have d0 : ∀ t, 0 < 1 + al * (T - clT T t)/2 := fun t => lt_of_lt_of_le one_pos (den_T ha T0)
  have mc : Continuous (mflow al T n0) := by
    unfold mflow; have := clT_cont T; fun_prop
  have rc : Continuous (mrate al T) := by
    unfold mrate
    have := clT_cont T
    exact continuous_const.div
      (continuous_const.add ((continuous_const.mul (continuous_const.sub this)).div_const 2))
      (fun t => (d0 t).ne')
  have at0 : mflow al T n0 0 = n0 := by
    unfold mflow
    rw [clT_id ⟨le_rfl, T0⟩, sub_zero]
    have : 1 + al * T/2 = 1 + cc al T := by unfold cc; ring
    rw [this, div_self (by linarith : (1 + cc al T) ≠ 0)]; ring
  have range : ∀ t, 0 ≤ mflow al T n0 t ∧ mflow al T n0 t ≤ n0 := by
    intro t
    unfold mflow
    have u1 : 1 + al * (T - clT T t)/2 ≤ 1 + cc al T := by
      have := mul_le_mul_of_nonneg_left (sub_le_self T (clT_mem T0 t).1) ha.le
      unfold cc; linarith
    have r0 : 0 ≤ (1 + al * (T - clT T t)/2)/(1 + cc al T) :=
      div_nonneg (d0 t).le (by linarith)
    have r1 : (1 + al * (T - clT T t)/2)/(1 + cc al T) ≤ 1 := (div_le_one (by linarith)).2 u1
    exact ⟨mul_nonneg n00 (sq_nonneg _), mul_le_of_le_one_right n00 (pow_le_one₀ r0 r1)⟩
  refine ⟨⟨measurable_const, rc.measurable, ⟨0, fun _ => ⟨le_rfl, le_rfl⟩⟩, ⟨al, fun t => ?_⟩, mc,
    fun t _ => ⟨(range t).1, (range t).2.trans n01⟩, fun t ht => ?_⟩, fun t ht => ?_, ?_, at0⟩
  · exact ⟨div_nonneg ha.le (d0 t).le, div_le_self ha.le (den_T ha T0)⟩
  · set f : ℝ → ℝ := fun t => n0 * ((1 + al * (T - t)/2)/(1 + cc al T))^2 with hf
    have fm : ∀ t ∈ Icc 0 T, mflow al T n0 t = f t := fun t ht => by
      simp only [mflow, hf, clT_id ht]
    have dm : ∀ s ∈ Icc 0 T, HasDerivWithinAt (mflow al T n0)
        ((1 - mflow al T n0 s) * 0 - mflow al T n0 s * mrate al T s) (Icc 0 T) s := by
      intro s hs
      have d1 : HasDerivAt (fun t => (1 + al * (T - t)/2)/(1 + cc al T))
          (-(al/2)/(1 + cc al T)) s := by
        have := ((((hasDerivAt_id s).const_sub T).const_mul al).div_const 2).const_add 1
        refine (this.div_const (1 + cc al T)).congr_deriv ?_
        ring
      have d2 := (d1.pow 2).const_mul n0
      refine (d2.hasDerivWithinAt.congr fm (fm s hs)).congr_deriv ?_
      rw [fm s hs]
      unfold mrate
      rw [clT_id hs]
      have u0 : (1 + al * (T - s)/2) ≠ 0 := by
        have := d0 s; rw [clT_id hs] at this; exact this.ne'
      have c1 : (1 + cc al T) ≠ 0 := by linarith
      simp only [hf]
      generalize 1 + al * (T - s)/2 = u at u0 ⊢
      generalize 1 + cc al T = w at c1 ⊢
      rw [show (2:ℕ)-1 = 1 from rfl]
      push_cast
      field_simp
      ring
    have := integral_of_deriv dm (Continuous.continuousOn (by fun_prop)) ht
    rw [at0] at this
    exact this
  · unfold mflow mrate
    have u0 := (d0 t).ne'
    have c1 : (1 + cc al T) ≠ 0 := by linarith
    generalize 1 + al * (T - clT T t)/2 = u at u0 ⊢
    field_simp
  · unfold mflow
    rw [clT_id ⟨T0, le_rfl⟩, sub_self, mul_zero, zero_div, add_zero, div_pow, one_pow, mul_one_div]

/-- **(4b)** The explicit flow ends below `th0` and costs `al n0/(1+c) < al th0`. -/
theorem cost_flow (D : Data al T th0 th1 g) {n0 : ℝ} (n00 : 0 ≤ n0) (n01 : n0 ≤ 1)
    (up : n0 < th0 * (1 + cc al T)) :
    Flow T n0 (fun _ => 0) (mrate al T) (mflow al T n0) ∧
    mflow al T n0 T < th0 ∧
    Jcost T g (fun _ => 0) (mrate al T) (mflow al T n0) = al * n0/(1 + cc al T) ∧
    al * n0/(1 + cc al T) < al * th0 := by
  obtain ⟨F, kin, mT, _⟩ := flow_data D.al0 D.T0 n00 n01
  have c0 := cc_pos D.al0 D.T0
  have u0 : 0 < 1 + cc al T := by linarith
  have lt : n0 / (1 + cc al T)^2 < th0 := by
    rw [div_lt_iff₀ (pow_pos u0 2)]
    have h1 : th0 * (1 + cc al T) ≤ th0 * (1 + cc al T)^2 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith) two_ne_zero) D.th00.le
    linarith
  refine ⟨F, mT ▸ lt, ?_, ?_⟩
  · unfold Jcost
    have I : ∫ t in (0:ℝ)..T, (mflow al T n0 t * mrate al T t ^ 2
        + (1 - mflow al T n0 t) * (0:ℝ)^2)/2 = T * (n0 * al^2 / (1 + cc al T)^2 / 2) := by
      rw [intervalIntegral.integral_congr (g := fun _ => n0 * al^2 / (1 + cc al T)^2 / 2),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      intro t ht
      rw [uIcc_of_le D.T0.le] at ht
      dsimp only
      rw [kin t ht]; ring
    rw [I, mT, Phi_low D (div_nonneg n00 (sq_nonneg _)) lt.le]
    have e : al = 2 * cc al T / T := by
      unfold cc; have := D.T0.ne'; field_simp
    have T0 := D.T0.ne'
    have u1 := u0.ne'
    set c := cc al T with hc
    rw [e]; field_simp; ring
  · rw [div_lt_iff₀ u0, mul_assoc]
    exact mul_lt_mul_of_pos_left up D.al0

/-- **(4c)** So no flow that ends at or above `th0` (in particular not staying at `n0 > th0`) is a
minimiser: the explicit flow costs strictly less. -/
theorem stay_not_optimal (D : Data al T th0 th1 g) {n0 : ℝ} (lo : th1 < n0) (n01 : n0 ≤ 1)
    (up : n0 < th0 * (1 + cc al T)) :
    (∀ a0 a1 n, Flow T n0 a0 a1 n → th0 ≤ n T →
      Jcost T g (fun _ => 0) (mrate al T) (mflow al T n0) < Jcost T g a0 a1 n) ∧
    Flow T n0 (fun _ => 0) (fun _ => 0) (fun _ => n0) ∧ th0 ≤ n0 := by
  have n00 : 0 ≤ n0 := (D.th00.trans D.th01).le.trans lo.le
  obtain ⟨_, _, c, lt⟩ := cost_flow D n00 n01 up
  refine ⟨fun a0 a1 n F h => ?_, ?_, (D.th01.trans lo).le⟩
  · rw [c]; exact lt.trans_le (cost_above D F h)
  · exact ⟨measurable_const, measurable_const, ⟨0, fun _ => ⟨le_rfl, le_rfl⟩⟩,
      ⟨0, fun _ => ⟨le_rfl, le_rfl⟩⟩, continuous_const, fun _ _ => ⟨n00, n01⟩,
      fun t _ => by simp⟩

/-! ### Mean field equilibria -/

/-- `(m, U0, U1)` solves the mean field equations with terminal costs `0` and `g(m(T))`. -/
structure IsMFE (T : ℝ) (g : ℝ → ℝ) (n0 : ℝ) (m U0 U1 : ℝ → ℝ) : Prop where
  init : m 0 = n0
  end0 : U0 T = 0
  end1 : U1 T = g (m T)
  hjb0 : ∀ t ∈ Icc 0 T, HasDerivWithinAt U0 ((max (U0 t - U1 t) 0)^2/2) (Icc 0 T) t
  hjb1 : ∀ t ∈ Icc 0 T, HasDerivWithinAt U1 ((max (U1 t - U0 t) 0)^2/2) (Icc 0 T) t
  kfp : ∀ t ∈ Icc 0 T, HasDerivWithinAt m
    ((1 - m t) * max (U0 t - U1 t) 0 - m t * max (U1 t - U0 t) 0) (Icc 0 T) t

/-- Staying is a mean field equilibrium. -/
theorem stay_mfe (D : Data al T th0 th1 g) {n0 : ℝ} (lo : th1 < n0) :
    IsMFE T g n0 (fun _ => n0) (fun _ => 0) (fun _ => 0) := by
  refine ⟨rfl, rfl, (D.high _ lo.le).symm, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_⟩ <;>
    simp [hasDerivWithinAt_const]

/-! ### Non-uniqueness among Nash equilibria from one fixed state -/

/-- Nash equilibrium from the single initial condition `(0, x0)`. -/
def IsNashFrom (T : ℝ) (G : Fin N → Cfg N → ℝ) (a : Fin N → ℝ → Cfg N → ℝ) (x0 : Cfg N) : Prop :=
  (∀ i, Adm (a i)) ∧ ∀ i b, Adm b → ∀ v w, IsValue T (G i) a i v →
    IsValue T (G i) (Function.update a i b) i w → v 0 x0 ≤ w 0 x0

lemma adm_zero : Adm (N := N) (fun _ _ => 0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => ⟨le_rfl, le_rfl⟩⟩⟩

/-- **"Nobody ever moves, anywhere" is a Nash equilibrium from every state above the threshold,
but it is not Markov perfect** (`N >= 2`).  So uniqueness is only true for Markov perfect
equilibria. -/
theorem zero_nash_not_mpe (D : Data al T th0 th1 g) (hN : 2 ≤ N) (x0 : Cfg N)
    (hx : Above th1 x0) :
    IsNashFrom T (Gex g) (fun _ _ _ => 0) x0 ∧ ¬ IsMPE T (Gex g) (fun (_ : Fin N) _ _ => 0) := by
  have T0 := D.T0.le
  have z : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, T0⟩
  have adm0 : ∀ i : Fin N, Adm (N := N) (fun _ _ => 0) := fun _ => adm_zero
  have Gnn : ∀ (i : Fin N) x, 0 ≤ Gex g i x := fun i x => by
    unfold Gex; split_ifs
    · exact D.nn _
    · exact le_rfl
  constructor
  · refine ⟨adm0, fun i b hb v w hv hw => ?_⟩
    -- the value of staying still is the terminal cost
    have sv : IsValue T (Gex g i) (fun _ _ _ => 0) i (fun _ => Gex g i) := by
      refine ⟨continuous_const, fun t _ x => ?_⟩
      simp
    rw [value_unique T0 adm0 hv sv 0 z]
    have zero : Gex g i x0 = 0 := by
      unfold Gex
      split_ifs with c
      swap
      · rfl
      refine D.high _ ?_
      have e := others_ones x0 i
      rw [if_pos c] at e
      have big : th1 * ((N-1 : ℕ):ℝ) < (others x0 i : ℝ) := by
        have : (ones x0 : ℝ) = (others x0 i : ℝ) + 1 := by exact_mod_cast e
        unfold Above at hx
        linarith
      have npos : (0:ℝ) < ((N-1 : ℕ):ℝ) := by
        have : 0 < N - 1 := by omega
        exact_mod_cast this
      rw [le_div_iff₀ npos]; exact big.le
    change Gex g i x0 ≤ w 0 x0
    rw [zero]
    have adm' := adm_update (a := fun _ _ _ => 0) adm0 i hb
    obtain ⟨C, hC⟩ := coef_value (T := T) adm' i
    have sol := (value_iff T0 hw.cont).1 hw
    have nn := solves_nonneg T0 hC (fun t x => div_nonneg (sq_nonneg _) zero_le_two) (Gnn i) sol
    have := nn T ⟨T0, le_rfl⟩ x0
    simpa only [sub_self] using this
  · intro h
    obtain ⟨W, hW⟩ := wl_all D (N-1)
    have s := data_sym D (N-1) hW
    -- one player alone in state 1
    set i : Fin N := ⟨0, by omega⟩ with hi
    set x : Cfg N := fun j => decide (j = i) with hxx
    have xi : x i = true := by simp [hxx]
    have k0 : others x i = 0 := by
      unfold others
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j hj
      simp [hxx, Finset.ne_of_mem_erase hj]
    have ae := sym_unique T0 s h i x
    have cont : Continuous (fun t => max (W 0 (clT T (T-t)) - 0) 0) := by
      have := (hW 0).cont.comp ((clT_cont T).comp
        (continuous_const.sub continuous_id : Continuous (fun t : ℝ => T - t)))
      exact (this.sub continuous_const).max continuous_const
    have eqz : EqOn (fun t => max (W 0 (clT T (T-t)) - 0) 0) (fun _ => (0:ℝ)) (Icc 0 T) := by
      refine Measure.eqOn_Icc_of_ae_eq volume D.T0.ne ?_ cont.continuousOn continuousOn_const
      refine ae.mono (fun t ht => ?_)
      simp only [eqA, if_pos xi, k0] at ht
      exact ht.symm
    have := eqz ⟨T0, le_rfl⟩
    simp only [sub_self, sub_zero] at this
    rw [clT_id z, (hW 0).init] at this
    have g0 : g (((0:ℕ):ℝ)/((N-1 : ℕ):ℝ)) = al := by
      rw [Nat.cast_zero, zero_div]; exact D.low 0 D.th00.le
    rw [g0, max_eq_left D.al0.le] at this
    exact D.al0.ne' this

/-! ## (5) The instance -/

/-- `alpha = 2`, `T = 1`, `theta0 = 0.30`, `theta1 = 0.32`, a smooth interaction. -/
noncomputable def gs (m : ℝ) : ℝ := 2 * (1 - Real.smoothTransition ((m - 30/100) * 50))

lemma gs_smooth : ContDiff ℝ (⊤ : ℕ∞) gs :=
  contDiff_const.mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)))

lemma gs_data : Data 2 1 (30/100) (32/100) gs := by
  refine ⟨two_pos, one_pos, by norm_num, by norm_num, gs_smooth.continuous, fun a b h => ?_,
    fun m hm => ?_, fun m hm => ?_⟩
  · unfold gs
    have : (a - 30/100) * 50 ≤ (b - 30/100) * 50 := by linarith
    have := Real.smoothTransition.monotone this
    linarith
  · unfold gs
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring
  · unfold gs
    rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

/-- **The final statement for the instance**: every `n0` in `(0.32, 0.60)`. -/
theorem instance_thm (n0 : ℝ) (lo : 32/100 < n0) (up : n0 < 60/100) :
    (∀ N : ℕ, ∃ astar : Fin N → ℝ → Cfg N → ℝ,
      IsMPE 1 (Gex gs) astar ∧
      (∀ a, IsMPE 1 (Gex gs) a → ∀ i x, ∀ᵐ t ∂(volume.restrict (Icc 0 1)), a i t x = astar i t x) ∧
      (∀ x, Above (32/100) x → ∀ i t, astar i t x = 0)) ∧
    IsMFE 1 gs n0 (fun _ => n0) (fun _ => 0) (fun _ => 0) ∧
    Flow 1 n0 (fun _ => 0) (mrate 2 1) (mflow 2 1 n0) ∧
    mflow 2 1 n0 1 = n0/4 ∧
    Jcost 1 gs (fun _ => 0) (mrate 2 1) (mflow 2 1 n0) = n0 ∧
    (∀ a0 a1 n, Flow 1 n0 a0 a1 n → 30/100 ≤ n 1 →
      60/100 ≤ Jcost 1 gs a0 a1 n ∧ n0 < Jcost 1 gs a0 a1 n) := by
  have c1 : cc 2 1 = 1 := by norm_num [cc]
  have n00 : (0:ℝ) ≤ n0 := by linarith
  have n01 : n0 ≤ 1 := by linarith
  have up' : n0 < 30/100 * (1 + cc 2 1) := by rw [c1]; linarith
  obtain ⟨F, _, J, _⟩ := cost_flow gs_data n00 n01 up'
  have J' : Jcost 1 gs (fun _ => 0) (mrate 2 1) (mflow 2 1 n0) = n0 := by
    rw [J, c1]; ring
  refine ⟨fun N => example_mpe gs_data N, stay_mfe gs_data lo, F, ?_, J', fun a0 a1 n G h => ?_⟩
  · rw [(flow_data (al := 2) two_pos one_pos n00 n01).2.2.1, c1]; norm_num
  · have := cost_above gs_data G h
    constructor <;> linarith

/-- A share above `th1` is, for `N` large, a configuration above the threshold. -/
lemma above_of_share {th1 s : ℝ} (h0 : 0 ≤ th1) (x : Cfg N) (big : 1 < (s - th1) * N)
    (share : s * N ≤ (ones x : ℝ)) : Above th1 x := by
  unfold Above
  have h1 : ((N-1 : ℕ):ℝ) ≤ (N:ℝ) := by exact_mod_cast Nat.sub_le N 1
  have := mul_le_mul_of_nonneg_left h1 h0
  linarith

end B93

/-! # Part 2: Theorem A without noise (appended; the same text as Main2.lean) -/

/-! # B93, Theorem A without noise (centred costs): the game, the minimiser, the convergence

`alpha = 2`, `T = 1`, `th = 10^-5`, `ep = 3 th`.  The finite system and the two front lemmas are
`levelsA`, `lemmaB`, `nashA` above. -/

open MeasureTheory Set Filter intervalIntegral
open scoped Topology NNReal

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace B93
open BL

variable {N : ℕ}

/-! ## The costs are centred -/

/-- Share of the other players in state 1. -/
noncomputable def mo (x : Cfg N) (i : Fin N) : ℝ := (others x i : ℝ)/((N-1 : ℕ) : ℝ)

/-- **Centred terminal cost** `G(x, m) = (1_{x=1} - m) g(m)`. -/
noncomputable def Gcen (g : ℝ → ℝ) (i : Fin N) (x : Cfg N) : ℝ :=
  ((if x i = true then 1 else 0) - mo x i) * g (mo x i)

lemma Gcen_eq (g : ℝ → ℝ) (i : Fin N) :
    Gcen g i = cost (cost0 g (N-1)) (cost1 g (N-1)) i := by
  funext x
  unfold Gcen cost cost0 cost1 mo
  split_ifs <;> ring

/-- What "centred" means: with `G(1,m) = (1-m) g m` and `G(0,m) = -m g m`, the average
`(1-m) G(0,m) + m G(1,m)` is zero and the difference `G(1,m) - G(0,m)` is `g m`, the derivative of
the potential. -/
theorem centred (g : ℝ → ℝ) (m : ℝ) :
    (1 - m) * (-(m * g m)) + m * ((1 - m) * g m) = 0 ∧ (1 - m) * g m - -(m * g m) = g m := by
  constructor <;> ring

/-- The instance: a smooth interaction. -/
noncomputable def gC (m : ℝ) : ℝ :=
  ep + (2 - ep) * (1 - Real.smoothTransition ((m - 99/100*th) * 10000000))

lemma gC_smooth : ContDiff ℝ (⊤ : ℕ∞) gC :=
  contDiff_const.add (contDiff_const.mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const))))

lemma gC_fun : Gfun gC := by
  have e2 : (0:ℝ) ≤ 2 - ep := by norm_num [ep]
  refine ⟨fun a b h => ?_, gC_smooth.continuous, fun x hx => ?_, fun x hx => ?_⟩
  · unfold gC
    have h1 : (a - 99/100*th) * 10000000 ≤ (b - 99/100*th) * 10000000 := by linarith
    have h2 := Real.smoothTransition.monotone h1
    have := mul_le_mul_of_nonneg_left
      (show 1 - Real.smoothTransition ((b - 99/100*th) * 10000000)
        ≤ 1 - Real.smoothTransition ((a - 99/100*th) * 10000000) by linarith) e2
    linarith
  · unfold gC
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring
  · unfold gC
    rw [Real.smoothTransition.one_of_one_le]
    · ring
    have e : th = 1/100000 := rfl
    rw [e] at hx ⊢; linarith

/-! ## The game -/

/-- `g(share)` data give a symmetric solution in the sense of `Sym`. -/
lemma cen_sym {g : ℝ → ℝ} {n : ℕ} {Z A B P : ℕ → ℝ → ℝ} (h : ∀ k ≤ n, LvAt g n Z A B P k) :
    Sym 1 n (cost0 g n) (cost1 g n) (Vn n A B) (Wn n Z A B) := by
  have ns := nashA h
  have gap : ∀ k t, Wn n Z A B k t - Vn n A B k t = Z k t := fun k t => by unfold Wn; ring
  have Znn : ∀ k ≤ n, ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ Z k t := fun k hk t ht =>
    (ye_pos ht.1).le.trans ((h k hk).Zlo t ht)
  have cV : ∀ k ≤ n, Continuous (Vn n A B k) := by
    intro k hk
    have := (h k hk).cA
    have := (h k hk).cB
    unfold Vn Vf; fun_prop
  refine ⟨cV, fun k hk => (cV k hk).add (h k hk).cZ, ns.V0, ns.W0, fun k hk t ht => ?_,
    fun k hk t ht => ?_, fun k hk t ht => by rw [gap]; exact Znn k hk t ht⟩
  · refine (ns.dV k hk t ht).congr_deriv ?_
    have z0 : max (-(Wn n Z A B k t - Vn n A B k t)) 0 = 0 := by
      rw [gap]; exact max_eq_right (neg_nonpos.2 (Znn k hk t ht))
    have z1 : max (Wn n Z A B (k-1) t - Vn n A B (k-1) t) 0
        = Wn n Z A B (k-1) t - Vn n A B (k-1) t := by
      rw [gap]; exact max_eq_left (Znn (k-1) (by omega) t ht)
    rw [z0, z1]; ring
  · refine (ns.dW k hk t ht).congr_deriv ?_
    have z0 : max (Wn n Z A B k t - Vn n A B k t) 0 = Wn n Z A B k t - Vn n A B k t := by
      rw [gap]; exact max_eq_left (Znn k hk t ht)
    have last : ((n - k : ℕ) : ℝ) * max (-(Wn n Z A B (k+1) t - Vn n A B (k+1) t)) 0
        * (Wn n Z A B (k+1) t - Wn n Z A B k t) = 0 := by
      by_cases c : k = n
      · simp [c]
      · have : max (-(Wn n Z A B (k+1) t - Vn n A B (k+1) t)) 0 = 0 := by
          rw [gap]; exact max_eq_right (neg_nonpos.2 (Znn (k+1) (by omega) t ht))
        rw [this]; ring
    rw [last, z0, add_zero]

/-! ## The control problem -/

section Control
variable {g : ℝ → ℝ} (G : Gfun g)

include G in
lemma Gfun.nn (m : ℝ) : 0 ≤ g m := ep_pos.le.trans (G.ge m)

include G in
lemma PhiC_low {m : ℝ} (h0 : 0 ≤ m) (h : m ≤ 99/100*th) : Phi g m = 2 * m := by
  unfold Phi
  rw [intervalIntegral.integral_congr (g := fun _ => (2:ℝ)), intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_comm]
  intro y hy
  rw [uIcc_of_le h0] at hy
  exact G.low y (hy.2.trans h)

include G in
lemma PhiC_mono {a b : ℝ} (h : a ≤ b) : Phi g a ≤ Phi g b := by
  unfold Phi
  have i : ∀ u v, IntervalIntegrable g volume u v := fun u v => G.cont.intervalIntegrable u v
  rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 a) (i a b)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg h (fun y _ => G.nn y))

/-- The multiplier `Z(t) = 2/(2-t)`. -/
noncomputable def Zc (t : ℝ) : ℝ := 2/(2 - t)

lemma Zc_mrate {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : mrate 2 1 t = Zc t := by
  unfold mrate Zc
  rw [clT_id ht]
  congr 1; ring

lemma Zc_pos {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 0 < Zc t :=
  div_pos two_pos (by linarith [ht.2])

lemma Zc_deriv {t : ℝ} (ht : t < 2) : HasDerivAt Zc (Zc t^2/2) t := by
  have d : HasDerivAt (fun t : ℝ => 2 - t) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 2
  have ne : (2 - t) ≠ 0 := by linarith
  refine ((hasDerivAt_const t (2:ℝ)).div d ne).congr_deriv ?_
  unfold Zc; field_simp; ring

/-- The non-negative excess of a flow over the value. -/
noncomputable def Exc (a0 a1 n : ℝ → ℝ) (t : ℝ) : ℝ :=
  n t * (a1 t - Zc t)^2/2 + (1 - n t) * a0 t * (a0 t/2 + Zc t)

/-- **The verification identity**: the running cost of any flow is
`n0 - 2 n(1) + (non-negative excess)`. -/
lemma kin_id {n0 : ℝ} {a0 a1 n : ℝ → ℝ} (F : Flow 1 n0 a0 a1 n) :
    (∫ t in (0:ℝ)..1, (n t * (a1 t)^2 + (1 - n t) * (a0 t)^2)/2)
      = n0 - 2 * n 1 + ∫ t in (0:ℝ)..1, Exc a0 a1 n t ∧
    IntervalIntegrable (Exc a0 a1 n) volume 0 1 ∧ (∀ t ∈ Icc (0:ℝ) 1, 0 ≤ Exc a0 a1 n t) := by
  have u01 : uIcc (0:ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  obtain ⟨C0, h0⟩ := F.b0
  obtain ⟨C1, h1⟩ := F.b1
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set v : ℝ → ℝ := fun s => (1 - n s) * a0 s - n s * a1 s with hv
  have vm : Measurable v := by
    have := F.cont.measurable
    have := F.m0; have := F.m1
    simp only [hv]; fun_prop
  have vb : ∀ s ∈ Icc (0:ℝ) 1, |v s| ≤ C0 + C1 := by
    intro s hs
    have n01 := F.mem s hs
    have p := h0 s
    have q := h1 s
    have a : 0 ≤ (1 - n s) * a0 s ∧ (1 - n s) * a0 s ≤ C0 :=
      ⟨mul_nonneg (by linarith) p.1,
        (mul_le_of_le_one_left p.1 (by linarith)).trans p.2⟩
    have b : 0 ≤ n s * a1 s ∧ n s * a1 s ≤ C1 :=
      ⟨mul_nonneg n01.1 q.1, (mul_le_of_le_one_left q.1 n01.2).trans q.2⟩
    simp only [hv]
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  have C00 : 0 ≤ C0 + C1 := (abs_nonneg _).trans (vb 0 z)
  have ii : ∀ (f : ℝ → ℝ) (M : ℝ), Measurable f → (∀ s ∈ Icc (0:ℝ) 1, |f s| ≤ M) →
      ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, IntervalIntegrable f volume a b := by
    intro f M fm fb a ha b hb
    refine IntervalIntegrable.mono_fun' (g := fun _ => M) intervalIntegrable_const
      fm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_uIoc).2
        (Eventually.of_forall (fun s hs => ?_)))
    show ‖f s‖ ≤ M
    rw [Real.norm_eq_abs]
    refine fb s ?_
    have := uIoc_subset_uIcc hs
    exact (uIcc_subset_Icc ha hb) this
  set ñ : ℝ → ℝ := fun t => n0 + ∫ s in (0:ℝ)..t, v s with hñ
  have eqn : ∀ t ∈ Icc (0:ℝ) 1, ñ t = n t := fun t ht => (F.eq t ht).symm
  have lipn : LipschitzOnWith (C0 + C1).toNNReal ñ (uIcc (0:ℝ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul (fun a ha b hb => ?_)
    rw [u01] at ha hb
    rw [Real.coe_toNNReal _ C00, Real.dist_eq, Real.dist_eq]
    have e : ñ a - ñ b = ∫ s in b..a, v s := by
      simp only [hñ]
      rw [add_sub_add_left_eq_sub]
      exact intervalIntegral.integral_interval_sub_left (ii v _ vm vb 0 z a ha)
        (ii v _ vm vb 0 z b hb)
    rw [e, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs => ?_)
    rw [Real.norm_eq_abs]
    exact vb s ((uIcc_subset_Icc hb ha) (uIoc_subset_uIcc hs))
  have lipz : LipschitzOnWith 2 Zc (uIcc (0:ℝ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul (fun a ha b hb => ?_)
    rw [u01] at ha hb
    have a1' : 1 ≤ 2 - a := by linarith [ha.2]
    have b1' : 1 ≤ 2 - b := by linarith [hb.2]
    have e : Zc a - Zc b = 2 * (a - b) / ((2 - a) * (2 - b)) := by
      unfold Zc
      have := (by linarith : (2 - a) ≠ 0)
      have := (by linarith : (2 - b) ≠ 0)
      field_simp; ring
    rw [Real.dist_eq, Real.dist_eq, e, abs_div, abs_mul, abs_two,
      abs_of_pos (a := (2-a)*(2-b)) (by positivity)]
    push_cast
    exact div_le_self (mul_nonneg zero_le_two (abs_nonneg _)) (one_le_mul_of_one_le_of_one_le a1' b1')
  have ibp := AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub
    lipn.absolutelyContinuousOnInterval lipz.absolutelyContinuousOnInterval
  have dae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc (0:ℝ) 1 →
      deriv ñ t * Zc t + ñ t * deriv Zc t = v t * Zc t + n t * (Zc t^2/2) := by
    have h := (ii v _ vm vb 0 z 1 o).ae_hasDerivAt_integral
    refine h.mono (fun t ht m => ?_)
    have m' := uIoc_subset_uIcc m
    have mI : t ∈ Icc (0:ℝ) 1 := u01 ▸ m'
    have d : HasDerivAt ñ (v t) t := (ht m' 0 (u01 ▸ z)).const_add n0
    rw [d.deriv, (Zc_deriv (by linarith [mI.2])).deriv, eqn t mI]
  rw [intervalIntegral.integral_congr_ae dae, eqn 1 o, eqn 0 z] at ibp
  have n00 : n 0 = n0 := by rw [F.eq 0 z, intervalIntegral.integral_same, add_zero]
  have Z1 : Zc 1 = 2 := by norm_num [Zc]
  have Z0 : Zc 0 = 1 := by norm_num [Zc]
  rw [n00, Z1, Z0, mul_one] at ibp
  have Zm : Measurable Zc := by unfold Zc; fun_prop
  have Zb : ∀ s ∈ Icc (0:ℝ) 1, |Zc s| ≤ 2 := by
    intro s hs
    rw [abs_of_pos (Zc_pos hs)]
    unfold Zc
    exact div_le_self zero_le_two (by linarith [hs.2])
  have nb : ∀ s ∈ Icc (0:ℝ) 1, |n s| ≤ 1 := fun s hs => by
    rw [abs_of_nonneg (F.mem s hs).1]; exact (F.mem s hs).2
  have a0b : ∀ s ∈ Icc (0:ℝ) 1, |a0 s| ≤ C0 := fun s _ => by
    rw [abs_of_nonneg (h0 s).1]; exact (h0 s).2
  have a1b : ∀ s ∈ Icc (0:ℝ) 1, |a1 s| ≤ C1 := fun s _ => by
    rw [abs_of_nonneg (h1 s).1]; exact (h1 s).2
  have nm := F.cont.measurable
  have m0 := F.m0
  have m1 := F.m1
  have icon : IntervalIntegrable (fun t => v t * Zc t + n t * (Zc t^2/2)) volume 0 1 := by
    refine ii _ ((C0+C1)*2 + 1*2) (by fun_prop) (fun s hs => ?_) 0 z 1 o
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul (vb s hs) (Zb s hs) (abs_nonneg _) C00
    · rw [abs_mul]
      refine mul_le_mul (nb s hs) ?_ (abs_nonneg _) zero_le_one
      have := Zb s hs
      have := Zc_pos hs
      rw [abs_of_nonneg (by positivity)]
      rw [abs_of_pos (Zc_pos hs)] at *
      nlinarith
  have iK : IntervalIntegrable (fun t => (n t * (a1 t)^2 + (1 - n t) * (a0 t)^2)/2) volume 0 1 := by
    refine ii _ (C1^2 + C0^2) (by fun_prop) (fun s hs => ?_) 0 z 1 o
    have n01 := F.mem s hs
    have p := h0 s
    have q := h1 s
    have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q.1 q.2 2) n01.1
    have a' := mul_le_of_le_one_left (sq_nonneg C1) n01.2
    have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.1 p.2 2)
      (show 0 ≤ 1 - n s by linarith [n01.2])
    have b' := mul_le_of_le_one_left (sq_nonneg C0) (show 1 - n s ≤ 1 by linarith [n01.1])
    have c := mul_nonneg n01.1 (sq_nonneg (a1 s))
    have d := mul_nonneg (show 0 ≤ 1 - n s by linarith [n01.2]) (sq_nonneg (a0 s))
    rw [abs_of_nonneg (by linarith)]
    linarith [sq_nonneg C0, sq_nonneg C1]
  have split : ∀ t, Exc a0 a1 n t = (n t * (a1 t)^2 + (1 - n t) * (a0 t)^2)/2
      + (v t * Zc t + n t * (Zc t^2/2)) := fun t => by simp only [Exc, hv]; ring
  have iE : IntervalIntegrable (Exc a0 a1 n) volume 0 1 := by
    have e : Exc a0 a1 n = fun t => (n t * (a1 t)^2 + (1 - n t) * (a0 t)^2)/2
      + (v t * Zc t + n t * (Zc t^2/2)) := funext split
    rw [e]; exact iK.add icon
  refine ⟨?_, iE, fun t ht => ?_⟩
  · have e : ∫ t in (0:ℝ)..1, Exc a0 a1 n t
        = (∫ t in (0:ℝ)..1, (n t * (a1 t)^2 + (1 - n t) * (a0 t)^2)/2)
          + ∫ t in (0:ℝ)..1, (v t * Zc t + n t * (Zc t^2/2)) := by
      rw [← intervalIntegral.integral_add iK icon]
      exact intervalIntegral.integral_congr (fun t _ => split t)
    rw [e, ibp]; ring
  · unfold Exc
    have n01 := F.mem t ht
    have p := (h0 t).1
    have Zp := Zc_pos ht
    exact add_nonneg (div_nonneg (mul_nonneg n01.1 (sq_nonneg _)) zero_le_two)
      (mul_nonneg (mul_nonneg (by linarith [n01.2]) p) (by linarith))

include G in
/-- **The control problem** for `n0 <= 1.95 th`, `n0 > 0`: the explicit flow `n0 (2-t)^2/4` is a
minimiser with cost `n0`, every flow costs at least `n0`, and a flow with cost `n0` is that one.
So the minimiser is unique and ends at `n0/4`. -/
theorem minimiser {n0 : ℝ} (n00 : 0 ≤ n0) (up : n0 < 197/100*th) :
    (Flow 1 n0 (fun _ => 0) (mrate 2 1) (mflow 2 1 n0) ∧
      Jcost 1 g (fun _ => 0) (mrate 2 1) (mflow 2 1 n0) = n0 ∧ mflow 2 1 n0 1 = n0/4) ∧
    ∀ a0 a1 n, Flow 1 n0 a0 a1 n → n0 ≤ Jcost 1 g a0 a1 n ∧
      (Jcost 1 g a0 a1 n ≤ n0 → ∀ t ∈ Icc (0:ℝ) 1, n t = mflow 2 1 n0 t) := by
  have n01 : n0 ≤ 1 := by
    have : th = 1/100000 := rfl
    rw [this] at up; linarith
  obtain ⟨Fm, _, mT, _⟩ := flow_data (al := 2) (T := 1) two_pos one_pos n00 n01
  have c1 : cc 2 1 = 1 := by norm_num [cc]
  have mT' : mflow 2 1 n0 1 = n0/4 := by rw [mT, c1]; norm_num
  have th0 : 0 < th := by norm_num [th]
  have below : mflow 2 1 n0 1 ≤ 99/100*th := by rw [mT']; linarith
  -- cost of a flow ending below the kink
  have low : ∀ a0 a1 n, Flow 1 n0 a0 a1 n → n 1 ≤ 99/100*th →
      Jcost 1 g a0 a1 n = n0 + ∫ t in (0:ℝ)..1, Exc a0 a1 n t := by
    intro a0 a1 n F h
    have n1 := (F.mem 1 ⟨zero_le_one, le_rfl⟩).1
    unfold Jcost
    rw [(kin_id F).1, PhiC_low G n1 h]; ring
  have Jm : Jcost 1 g (fun _ => 0) (mrate 2 1) (mflow 2 1 n0) = n0 := by
    rw [low _ _ _ Fm below]
    have : ∫ t in (0:ℝ)..1, Exc (fun _ => 0) (mrate 2 1) (mflow 2 1 n0) t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)), intervalIntegral.integral_zero]
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      simp [Exc, Zc_mrate ht]
    rw [this, add_zero]
  have high : ∀ a0 a1 n, Flow 1 n0 a0 a1 n → 99/100*th < n 1 → n0 < Jcost 1 g a0 a1 n := by
    intro a0 a1 n F h
    have k : 0 ≤ ∫ t in (0:ℝ)..1, (n t * (a1 t)^2 + (1 - n t) * (a0 t)^2)/2 := by
      refine intervalIntegral.integral_nonneg zero_le_one (fun t ht => div_nonneg (add_nonneg ?_ ?_)
        zero_le_two)
      · exact mul_nonneg (F.mem t ht).1 (sq_nonneg _)
      · exact mul_nonneg (sub_nonneg.2 (F.mem t ht).2) (sq_nonneg _)
    have p := PhiC_mono G h.le
    rw [PhiC_low G (mul_nonneg (by norm_num) th0.le) le_rfl] at p
    unfold Jcost; linarith
  refine ⟨⟨Fm, Jm, mT'⟩, fun a0 a1 n F => ?_⟩
  rcases le_or_gt (n 1) (99/100*th) with h | h
  swap
  · have := high a0 a1 n F h
    exact ⟨this.le, fun c => absurd c (not_le.2 this)⟩
  obtain ⟨_, iE, E0⟩ := kin_id F
  have En : 0 ≤ ∫ t in (0:ℝ)..1, Exc a0 a1 n t := intervalIntegral.integral_nonneg zero_le_one E0
  rw [low a0 a1 n F h]
  refine ⟨by linarith, fun c t ht => ?_⟩
  have zero : ∫ t in (0:ℝ)..1, Exc a0 a1 n t = 0 := le_antisymm (by linarith) En
  have ae : ∀ᵐ t ∂(volume.restrict (Ioc (0:ℝ) 1)), Exc a0 a1 n t = 0 := by
    have := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
      (show 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] Exc a0 a1 n from
        (ae_restrict_mem measurableSet_Ioc).mono (fun s hs => E0 s ⟨hs.1.le, hs.2⟩)) iE).1 zero
    exact this
  -- so n' = -n Z, the equation of the explicit flow
  have veq : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc (0:ℝ) 1 →
      (1 - n s) * a0 s - n s * a1 s = -(n s * Zc s) := by
    refine ((ae_restrict_iff' measurableSet_Ioc).1 ae).mono (fun s hs m => ?_)
    have m' : s ∈ Icc (0:ℝ) 1 := ⟨m.1.le, m.2⟩
    have h0 := hs m
    have n01' := F.mem s m'
    have Zp := Zc_pos m'
    obtain ⟨C, hC⟩ := F.b0
    have p := (hC s).1
    unfold Exc at h0
    have A : 0 ≤ n s * (a1 s - Zc s)^2/2 :=
      div_nonneg (mul_nonneg n01'.1 (sq_nonneg _)) zero_le_two
    have B : 0 ≤ (1 - n s) * a0 s * (a0 s/2 + Zc s) :=
      mul_nonneg (mul_nonneg (by linarith [n01'.2]) p) (by linarith)
    have B0 : (1 - n s) * a0 s = 0 := by
      have : (1 - n s) * a0 s * (a0 s/2 + Zc s) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (by linarith : a0 s/2 + Zc s ≠ 0)
    have A0 : n s * (a1 s - Zc s) = 0 := by
      have : n s * (a1 s - Zc s)^2 = 0 := by linarith
      rcases mul_eq_zero.1 this with c | c
      · rw [c, zero_mul]
      · rw [(pow_eq_zero_iff two_ne_zero).1 c, mul_zero]
    linear_combination B0 - A0
  set Fz : ℝ → ℝ → ℝ := fun s x => -(x * Zc (clT 1 s)) with hFz
  have Zb : ∀ s, 0 ≤ Zc (clT 1 s) ∧ Zc (clT 1 s) ≤ 2 := by
    intro s
    have m := clT_mem zero_le_one s
    refine ⟨(Zc_pos m).le, ?_⟩
    unfold Zc
    exact div_le_self zero_le_two (by linarith [m.2])
  have car : Car Fz 2 0 := by
    refine ⟨fun x => ?_, fun s => ?_, fun s => by simp [hFz]⟩
    · have : Measurable (fun s => Zc (clT 1 s)) := by
        have := (clT_cont 1).measurable
        unfold Zc; fun_prop
      exact ((this.const_mul x).neg).stronglyMeasurable
    · refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
      rw [Real.dist_eq, Real.dist_eq]
      have e : Fz s x - Fz s y = -((x - y) * Zc (clT 1 s)) := by simp only [hFz]; ring
      rw [e, abs_neg, abs_mul, abs_of_nonneg (Zb s).1, mul_comm]
      push_cast
      exact mul_le_mul_of_nonneg_right (Zb s).2 (abs_nonneg _)
  have sol : ∀ (b0 b1 m : ℝ → ℝ), Flow 1 n0 b0 b1 m →
      (∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc (0:ℝ) 1 →
        (1 - m s) * b0 s - m s * b1 s = -(m s * Zc s)) →
      ∀ t ∈ Icc (0:ℝ) 1, m t = n0 + ∫ s in (0:ℝ)..t, Fz s (m s) := by
    intro b0 b1 m Fl v t ht
    rw [Fl.eq t ht]
    congr 1
    refine intervalIntegral.integral_congr_ae (v.mono (fun s hs ms => ?_))
    rw [uIoc_of_le ht.1] at ms
    have mm : s ∈ Ioc (0:ℝ) 1 := ⟨ms.1, ms.2.trans ht.2⟩
    rw [hs mm]
    simp only [hFz, clT_id (show s ∈ Icc (0:ℝ) 1 from ⟨mm.1.le, mm.2⟩)]
  have vm : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc (0:ℝ) 1 →
      (1 - mflow 2 1 n0 s) * 0 - mflow 2 1 n0 s * mrate 2 1 s = -(mflow 2 1 n0 s * Zc s) := by
    refine Eventually.of_forall (fun s m => ?_)
    rw [Zc_mrate ⟨m.1.le, m.2⟩]; ring
  exact car.unique zero_le_one F.cont Fm.cont (sol _ _ _ F veq) (sol _ _ _ Fm vm) t ht

end Control

/-! ## The mean field equilibrium of the game with centred costs -/

/-- Mean field equations with terminal costs `-m g(m)` and `(1-m) g(m)`, `m = m(T)`. -/
structure IsMFEc (T : ℝ) (g : ℝ → ℝ) (n0 : ℝ) (m U0 U1 : ℝ → ℝ) : Prop where
  init : m 0 = n0
  end0 : U0 T = -(m T * g (m T))
  end1 : U1 T = (1 - m T) * g (m T)
  hjb0 : ∀ t ∈ Icc 0 T, HasDerivWithinAt U0 ((max (U0 t - U1 t) 0)^2/2) (Icc 0 T) t
  hjb1 : ∀ t ∈ Icc 0 T, HasDerivWithinAt U1 ((max (U1 t - U0 t) 0)^2/2) (Icc 0 T) t
  kfp : ∀ t ∈ Icc 0 T, HasDerivWithinAt m
    ((1 - m t) * max (U0 t - U1 t) 0 - m t * max (U1 t - U0 t) 0) (Icc 0 T) t

/-- The equilibrium share `m(t) = n0 ((1 + ep(1-t)/2)/(1 + ep/2))^2`. -/
noncomputable def qq (t : ℝ) : ℝ := ((1 + ep*(1-t)/2)/(1 + ep/2))^2

lemma qq_deriv {t : ℝ} (ht : t ≤ 1) : HasDerivAt qq (-(ye (1-t) * qq t)) t := by
  have u0 : 0 < 1 + ep*(1-t)/2 := by
    have := mul_nonneg ep_pos.le (sub_nonneg.2 ht); linarith
  have w0 : (1 + ep/2) ≠ 0 := by have := ep_pos; positivity
  have d : HasDerivAt (fun t => (1 + ep*(1-t)/2)/(1 + ep/2)) (-(ep/2)/(1 + ep/2)) t := by
    have := ((((hasDerivAt_id t).const_sub 1).const_mul ep).div_const 2).const_add 1
    refine (this.div_const (1 + ep/2)).congr_deriv ?_
    ring
  refine (d.pow 2).congr_deriv ?_
  unfold ye yf qq
  have := u0.ne'
  generalize 1 + ep*(1-t)/2 = u at this ⊢
  generalize 1 + ep/2 = w at w0 ⊢
  rw [show (2:ℕ)-1 = 1 from rfl]
  push_cast
  field_simp

lemma qq_bounds {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 1 - ep ≤ qq t ∧ qq t ≤ 1 := by
  have e0 := ep_pos
  have w0 : 0 < 1 + ep/2 := by positivity
  have lo : 1 ≤ 1 + ep*(1-t)/2 := by
    have := mul_nonneg e0.le (sub_nonneg.2 ht.2); linarith
  have hi : 1 + ep*(1-t)/2 ≤ 1 + ep/2 := by
    have := mul_le_mul_of_nonneg_left (show 1 - t ≤ 1 by linarith [ht.1]) e0.le
    linarith
  have r1 : (1 + ep*(1-t)/2)/(1 + ep/2) ≤ 1 := (div_le_one w0).2 hi
  have r0 : 0 ≤ (1 + ep*(1-t)/2)/(1 + ep/2) := div_nonneg (by linarith) w0.le
  refine ⟨?_, pow_le_one₀ r0 r1⟩
  unfold qq
  rw [div_pow, le_div_iff₀ (pow_pos w0 2)]
  have h1 : 1 ≤ (1 + ep*(1-t)/2)^2 := one_le_pow₀ lo
  have h2 : (1 - ep) * (1 + ep/2)^2 ≤ 1 := by norm_num [ep]
  linarith

theorem stay_mfec {g : ℝ → ℝ} (G : Gfun g) {n0 : ℝ} (lo : 18/10*th ≤ n0) :
    IsMFEc 1 g n0 (fun t => n0 * qq t) (fun _ => -((n0 * qq 1) * ep))
      (fun t => -((n0 * qq 1) * ep) + ye (1-t)) := by
  have big : th ≤ n0 * qq 1 := by
    have q := (qq_bounds (t := 1) ⟨zero_le_one, le_rfl⟩).1
    have n00 : 0 ≤ n0 := le_trans (by norm_num [th]) lo
    have h := mul_le_mul lo q (by norm_num [ep]) n00
    refine le_trans ?_ h
    norm_num [th, ep]
  have gm : g (n0 * qq 1) = ep := G.high _ big
  have yp : ∀ t ∈ Icc (0:ℝ) 1, 0 < ye (1-t) := fun t ht => ye_pos (sub_nonneg.2 ht.2)
  have m0 : ∀ t : ℝ, max (-((n0 * qq 1) * ep) - (-((n0 * qq 1) * ep) + ye (1-t))) 0
      = max (-(ye (1-t))) 0 := fun t => by congr 1; ring
  have m1 : ∀ t : ℝ, max (-((n0 * qq 1) * ep) + ye (1-t) - -((n0 * qq 1) * ep)) 0
      = max (ye (1-t)) 0 := fun t => by congr 1; ring
  have a0 : ∀ t ∈ Icc (0:ℝ) 1, max (-(ye (1-t))) 0 = 0 := fun t ht =>
    max_eq_right (neg_nonpos.2 (yp t ht).le)
  have a1 : ∀ t ∈ Icc (0:ℝ) 1, max (ye (1-t)) 0 = ye (1-t) := fun t ht => max_eq_left (yp t ht).le
  refine ⟨?_, by rw [gm], ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have : qq 0 = 1 := by
      unfold qq; rw [sub_zero, mul_one, div_self (by have := ep_pos; positivity), one_pow]
    simp only [this, mul_one]
  · rw [gm]
    have : ye (1-1) = ep := by rw [sub_self, ye_zero]
    simp only [this]; ring
  · rw [m0, a0 t ht]
    simpa using (hasDerivWithinAt_const t (Icc (0:ℝ) 1) (-((n0 * qq 1) * ep)))
  · rw [m1, a1 t ht]
    have d := (ye_deriv (sub_nonneg.2 ht.2)).comp t ((hasDerivAt_id t).const_sub 1)
    refine (d.const_add (-((n0 * qq 1) * ep))).hasDerivWithinAt.congr_deriv ?_
    ring
  · rw [m0, m1, a0 t ht, a1 t ht]
    refine ((qq_deriv ht.2).const_mul n0).hasDerivWithinAt.congr_deriv ?_
    ring

/-! ## The law of the configuration -/

lemma fwd_car {a : Fin N → ℝ → Cfg N → ℝ} (ha : ∀ i, Adm (a i)) :
    ∃ K : ℝ≥0, Car (fun s (q : Cfg N → ℝ) y =>
      ∑ j, (q (flip j y) * a j s (flip j y) - q y * a j s y)) K 0 := by
  obtain ⟨C, C0, hC⟩ := adm_bound ha
  have c0 : (0:ℝ) ≤ 2 * N * C := mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) C0
  refine ⟨(2 * N * C).toNNReal, ⟨fun q => ?_, fun s => ?_, fun s => ?_⟩⟩
  · refine (measurable_pi_iff.2 (fun y => ?_)).stronglyMeasurable
    refine Finset.measurable_sum _ (fun j _ => ?_)
    exact (((ha j).meas _).const_mul _).sub (((ha j).meas _).const_mul _)
  · refine LipschitzWith.of_dist_le_mul (fun q r => ?_)
    rw [Real.coe_toNNReal _ c0]
    refine (dist_pi_le_iff (mul_nonneg c0 dist_nonneg)).2 (fun y => ?_)
    rw [Real.dist_eq]
    have e : (∑ j, (q (flip j y) * a j s (flip j y) - q y * a j s y))
        - (∑ j, (r (flip j y) * a j s (flip j y) - r y * a j s y))
        = ∑ j, ((q (flip j y) - r (flip j y)) * a j s (flip j y) - (q y - r y) * a j s y) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have b : ∀ (j : Fin N) (z w : Cfg N), |(q z - r z) * a j s w| ≤ dist q r * C := by
      intro j z w
      rw [abs_mul, abs_of_nonneg (hC j s w).1]
      have h := dist_le_pi_dist q r z
      rw [Real.dist_eq] at h
      exact mul_le_mul h (hC j s w).2 (hC j s w).1 dist_nonneg
    have : ∀ j : Fin N, |(q (flip j y) - r (flip j y)) * a j s (flip j y)
        - (q y - r y) * a j s y| ≤ 2 * C * dist q r := by
      intro j
      refine (abs_sub _ _).trans ?_
      have := b j (flip j y) (flip j y)
      have := b j y y
      linarith
    refine (Finset.sum_le_sum (fun j _ => this j)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  · have : (fun y : Cfg N => ∑ j, ((0 : Cfg N → ℝ) (flip j y) * a j s (flip j y)
        - (0 : Cfg N → ℝ) y * a j s y)) = 0 := by funext y; simp
    simp only [this, norm_zero, le_refl]

/-- The forward equation has a solution. -/
theorem law_exists {a : Fin N → ℝ → Cfg N → ℝ} (ha : ∀ i, Adm (a i)) {T : ℝ} (hT : 0 ≤ T)
    (x0 : Cfg N) : ∃ p, IsLaw T a x0 p := by
  obtain ⟨K, car⟩ := fwd_car ha
  obtain ⟨p, pc, pe⟩ := car.exists hT (fun y => if y = x0 then 1 else 0)
  refine ⟨p, pc, fun t ht y => ?_⟩
  conv_lhs => rw [pe t ht]
  rw [Pi.add_apply, int_apply (car.int pc 0 t)]

lemma flip_flip (j : Fin N) (y : Cfg N) : flip j (flip j y) = y := by
  funext i
  by_cases c : i = j
  · subst c; simp [flip_self]
  · rw [flip_ne _ c, flip_ne _ c]

lemma flip_sum (j : Fin N) (f : Cfg N → ℝ) : ∑ y, f (flip j y) = ∑ y, f y :=
  Equiv.sum_comp (Function.Involutive.toPerm (flip j) (flip_flip j)) f

lemma dyn_alg (a : Fin N → Cfg N → ℝ) (p f : Cfg N → ℝ) :
    ∑ y, (∑ j, (p (flip j y) * a j (flip j y) - p y * a j y)) * f y
      = ∑ y, p y * ∑ j, a j y * (f (flip j y) - f y) := by
  have l : ∑ y, (∑ j, (p (flip j y) * a j (flip j y) - p y * a j y)) * f y
      = ∑ j, ∑ y, (p (flip j y) * a j (flip j y) * f y - p y * a j y * f y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have r : ∑ y, p y * ∑ j, a j y * (f (flip j y) - f y)
      = ∑ j, ∑ y, (p y * a j y * f (flip j y) - p y * a j y * f y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [l, r]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 1
  have h := flip_sum j (fun y => p y * a j y * f (flip j y))
  simp only [flip_flip] at h
  exact h

section Law
variable {T : ℝ} {a : Fin N → ℝ → Cfg N → ℝ} (ha : ∀ i, Adm (a i))
  (ac : ∀ i y, Continuous (fun t => a i t y)) {x0 : Cfg N} {p : ℝ → Cfg N → ℝ}
  (hp : IsLaw T a x0 p)

include ac hp

lemma law_deriv (y : Cfg N) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun t => p t y)
      (∑ j, (p t (flip j y) * a j t (flip j y) - p t y * a j t y)) (Icc 0 T) t := by
  have c : Continuous (fun s => ∑ j, (p s (flip j y) * a j s (flip j y) - p s y * a j s y)) := by
    have pc : ∀ z : Cfg N, Continuous (fun s => p s z) := fun z => (continuous_apply z).comp hp.1
    exact continuous_finsetSum _ (fun j _ => ((pc _).mul (ac j _)).sub ((pc _).mul (ac j _)))
  have d := (c.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add
    (if y = x0 then (1:ℝ) else 0)
  exact d.hasDerivWithinAt.congr (fun s hs => hp.2 s hs y) (hp.2 t ht y)

/-- **Dynkin's formula.** -/
lemma law_dynkin (f f' : ℝ → Cfg N → ℝ) {S : ℝ} (ST : S ≤ T)
    (df : ∀ y, ∀ t ∈ Icc 0 S, HasDerivWithinAt (fun t => f t y) (f' t y) (Icc 0 S) t)
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun t => ∑ y, p t y * f t y)
      (∑ y, p t y * (f' t y + ∑ j, a j t y * (f t (flip j y) - f t y))) (Icc 0 S) t := by
  have sub : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc le_rfl ST
  have h := HasDerivWithinAt.fun_sum (u := (Finset.univ : Finset (Cfg N)))
    (fun y _ => (((law_deriv ac hp y (sub ht)).mono sub).mul (df y t ht)))
  refine h.congr_deriv ?_
  rw [Finset.sum_add_distrib, dyn_alg (fun j y => a j t y) (p t) (f t), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun y _ => by ring)

lemma law_init : ∀ y, 0 ≤ T → p 0 y = if y = x0 then 1 else 0 := fun y hT => by
  rw [hp.2 0 ⟨le_rfl, hT⟩ y, intervalIntegral.integral_same, add_zero]

include ha in
lemma law_nonneg : ∀ t ∈ Icc 0 T, ∀ y, 0 ≤ p t y := by
  intro t1 ht1 y1
  have t10 : 0 ≤ t1 := ht1.1
  have T0 : 0 ≤ T := t10.trans ht1.2
  obtain ⟨C, C0, hC⟩ := adm_bound ha
  have coef : Coef (rv t1 a) (fun _ _ => 0) C :=
    ⟨fun j x => ((ha j).meas x).comp (measurable_const.sub measurable_id),
      fun _ => measurable_const, fun j t x => (hC _ _ _).1, fun j t x => (hC _ _ _).2,
      fun _ _ => by simpa using C0, C0⟩
  set v0 : Cfg N → ℝ := fun y => if y = y1 then 1 else 0 with hv0
  obtain ⟨w, hw⟩ := solves_exists t10 coef v0
  have nn := solves_nonneg t10 coef (fun _ _ => le_rfl) (v0 := v0)
    (fun y => by simp only [hv0]; split_ifs <;> norm_num) hw
  have dw : ∀ y, ∀ s ∈ Icc 0 t1, HasDerivWithinAt (fun s => w s y)
      (∑ j, a j (t1 - s) y * (w s (flip j y) - w s y)) (Icc 0 t1) s := by
    intro y s hs
    have c : Continuous (fun s => (0:ℝ) + gen (fun j => rv t1 a j s y) y (w s)) := by
      have wc : ∀ z : Cfg N, Continuous (fun s => w s z) := fun z =>
        (continuous_apply z).comp hw.1
      have cs : ∀ j : Fin N, Continuous (fun s => rv t1 a j s y * (w s (flip j y) - w s y)) :=
        fun j => ((ac j y).comp (continuous_const.sub continuous_id)).mul ((wc _).sub (wc _))
      have := continuous_finsetSum Finset.univ (fun j (_ : j ∈ Finset.univ) => cs j)
      exact continuous_const.add this
    have d := (c.integral_hasStrictDerivAt 0 s).hasDerivAt.const_add (v0 y)
    refine (d.hasDerivWithinAt.congr (fun r hr => hw.2 r hr y) (hw.2 s hs y)).congr_deriv ?_
    rw [zero_add]; rfl
  have du : ∀ y, ∀ s ∈ Icc 0 t1, HasDerivWithinAt (fun s => w (t1 - s) y)
      (-(∑ j, a j s y * (w (t1 - s) (flip j y) - w (t1 - s) y))) (Icc 0 t1) s := by
    intro y s hs
    have m : t1 - s ∈ Icc 0 t1 := refl_mem hs
    have inner : HasDerivWithinAt (fun s : ℝ => t1 - s) (-1) (Icc 0 t1) s := by
      simpa using ((hasDerivAt_id s).const_sub t1).hasDerivWithinAt
    have h := (dw y _ m).comp s inner (fun r hr => refl_mem hr)
    refine h.congr_deriv ?_
    rw [sub_sub_cancel]; ring
  have zero : ∀ s ∈ Icc 0 t1, HasDerivWithinAt (fun s => ∑ y, p s y * w (t1 - s) y) 0
      (Icc 0 t1) s := by
    intro s hs
    refine (law_dynkin ac hp (fun s y => w (t1 - s) y) _ ht1.2 du hs).congr_deriv ?_
    refine Finset.sum_eq_zero (fun y _ => ?_)
    rw [neg_add_cancel, mul_zero]
  have con := integral_of_deriv (T := t1) zero continuousOn_const (t := t1) ⟨t10, le_rfl⟩
  rw [intervalIntegral.integral_zero, add_zero] at con
  have w0 : ∀ y, w 0 y = v0 y := fun y => by
    rw [hw.2 0 ⟨le_rfl, t10⟩ y, intervalIntegral.integral_same, add_zero]
  simp only [sub_self, sub_zero, w0] at con
  have lhs : ∑ y, p t1 y * v0 y = p t1 y1 := by
    simp [hv0]
  have rhs : ∑ y, p 0 y * w t1 y = w t1 x0 := by
    simp [law_init ac hp _ T0]
  rw [lhs, rhs] at con
  rw [con]
  exact nn t1 ⟨t10, le_rfl⟩ x0

lemma law_sum : ∀ t ∈ Icc 0 T, ∑ y, p t y = 1 := by
  intro t ht
  have T0 : 0 ≤ T := ht.1.trans ht.2
  have zero : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s => ∑ y, p s y * (1:ℝ)) 0 (Icc 0 T) s := by
    intro s hs
    refine (law_dynkin ac hp (fun _ _ => 1) (fun _ _ => 0) le_rfl
      (fun _ _ _ => hasDerivWithinAt_const _ _ _) hs).congr_deriv ?_
    simp
  have con := integral_of_deriv zero continuousOn_const ht
  simp only [intervalIntegral.integral_zero, add_zero, mul_one] at con
  rw [con]
  simp [law_init ac hp _ T0]

end Law

/-! ## A crowd that only leaves state 1 -/

lemma ones_flip {y : Cfg N} {j : Fin N} (h : y j = true) :
    ones (flip j y) = others y j ∧ ones y = others y j + 1 := by
  have a := others_ones y j
  rw [ite_eq_left h] at a
  have b := others_ones (flip j y) j
  rw [flip_self, h, others_flip_self] at b
  exact ⟨by simpa using b, a⟩

lemma ones_le (y : Cfg N) : ones y ≤ N := by
  unfold ones
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- The derivative of `(max x 0)^2`. -/
lemma dpos (x : ℝ) : HasDerivAt (fun x : ℝ => (max x 0)^2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [max_eq_right h.le, mul_zero]
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y (hy : y < 0)
    rw [max_eq_right hy.le]; ring
  · subst h
    rw [max_self, mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have b : (fun h : ℝ => (max (0 + h) 0)^2 - (max (0:ℝ) 0)^2 - h • (0:ℝ))
        =O[𝓝 0] fun h : ℝ => h^2 := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall (fun h => ?_))
      rw [zero_add, max_self, smul_zero, sub_zero, one_mul]
      have e : (0:ℝ)^2 = 0 := by norm_num
      rw [e, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (sq_nonneg _), sq_le_sq, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    exact b.trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two)
  · rw [max_eq_left h.le]
    refine (hasDerivAt_pow 2 x).congr_of_eventuallyEq ?_ |>.congr_deriv (by simp)
    filter_upwards [Ioi_mem_nhds h] with y (hy : 0 < y)
    rw [max_eq_left hy.le]

section Crowd
variable {a : Fin N → ℝ → Cfg N → ℝ} (ha : ∀ i, Adm (a i))
  (ac : ∀ i y, Continuous (fun t => a i t y)) {x0 : Cfg N} {p : ℝ → Cfg N → ℝ}
  (hp : IsLaw 1 a x0 p) (Z : ℕ → ℝ → ℝ)
  (rate : ∀ j, ∀ t ∈ Icc (0:ℝ) 1, ∀ y, a j t y = if y j = true then Z (others y j) (1-t) else 0)

include ac hp rate

/-- Generator on functions of the number of players in state 1. -/
lemma gen_ones (F : ℕ → ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (y : Cfg N) :
    ∑ j, a j t y * (F (ones (flip j y)) - F (ones y))
      = (ones y : ℝ) * Z (ones y - 1) (1-t) * (F (ones y - 1) - F (ones y)) := by
  have e : ∀ j : Fin N, a j t y * (F (ones (flip j y)) - F (ones y))
      = if y j = true then Z (ones y - 1) (1-t) * (F (ones y - 1) - F (ones y)) else 0 := by
    intro j
    rw [rate j t ht y]
    split_ifs with c
    swap
    · rw [zero_mul]
    obtain ⟨h1, h2⟩ := ones_flip c
    have e1 : others y j = ones y - 1 := by omega
    rw [h1, e1]
  rw [Finset.sum_congr rfl (fun j _ => e j), ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold ones
  ring

/-- Derivative of the expectation of a function of the number of players in state 1. -/
lemma E_deriv (F F' : ℝ → ℕ → ℝ)
    (dF : ∀ m, ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun t => F t m) (F' t m) (Icc 0 1) t)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun t => ∑ y, p t y * F t (ones y))
      (∑ y, p t y * (F' t (ones y)
        + (ones y : ℝ) * Z (ones y - 1) (1-t) * (F t (ones y - 1) - F t (ones y)))) (Icc 0 1) t := by
  refine (law_dynkin ac hp (fun t y => F t (ones y)) (fun t y => F' t (ones y)) le_rfl
    (fun y s hs => dF _ s hs) ht).congr_deriv ?_
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [gen_ones ac hp Z rate (F t) ht y]

include ha in
/-- The number of players in state 1 never exceeds its start. -/
lemma support (Z0 : ∀ k ≤ N - 1, ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ Z k (1-t)) :
    ∀ t ∈ Icc (0:ℝ) 1, ∀ y, ones x0 < ones y → p t y = 0 := by
  have nn := law_nonneg ha ac hp
  set F : ℕ → ℝ := fun m => if ones x0 < m then 1 else 0 with hF
  set S : ℝ → ℝ := fun t => ∑ y, p t y * F (ones y) with hS
  have dS := fun t (ht : t ∈ Icc (0:ℝ) 1) =>
    E_deriv ac hp Z rate (fun _ => F) (fun _ _ => 0) (fun _ _ _ => hasDerivWithinAt_const _ _ _) ht
  have S0 : S 0 = 0 := by
    simp only [hS, law_init ac hp _ zero_le_one]
    refine Finset.sum_eq_zero (fun y _ => ?_)
    by_cases c : y = x0
    · simp [hF, c]
    · simp [c]
  have mono : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ 0 - S t := by
    refine nonneg_of_deriv (g := fun t => 0 - ∑ y, p t y * (0 + (ones y : ℝ)
      * Z (ones y - 1) (1-t) * (F (ones y - 1) - F (ones y))))
      (fun t ht => (hasDerivWithinAt_const _ _ _).sub (dS t ht)) (by rw [S0]; simp)
      (fun t ht _ => ?_)
    rw [zero_sub, neg_nonneg]
    refine Finset.sum_nonpos (fun y _ => mul_nonpos_of_nonneg_of_nonpos (nn t ht y) ?_)
    rw [zero_add]
    have hk : ones y - 1 ≤ N - 1 := Nat.sub_le_sub_right (ones_le y) 1
    refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg _) (Z0 _ hk t ht)) ?_
    simp only [hF, sub_nonpos]
    split_ifs with h1 h2 <;> norm_num
    exact absurd (h1.trans_le (Nat.sub_le _ _)) h2
  intro t ht y hy
  have nonneg : ∀ z, 0 ≤ p t z * F (ones z) := fun z => by
    refine mul_nonneg (nn t ht z) ?_
    simp only [hF]; split_ifs <;> norm_num
  have le : p t y * F (ones y) ≤ S t :=
    Finset.single_le_sum (fun z _ => nonneg z) (Finset.mem_univ y)
  have one : F (ones y) = 1 := by simp [hF, hy]
  rw [one, mul_one] at le
  exact le_antisymm (by have := mono t ht; linarith) (nn t ht y)

include ha in
/-- **The mean distance to the fluid limit.**  `kl` is the lower end of the window in which the rate
is within `d` of the barrier, `marg` the distance of the limit from that end. -/
theorem crowd (kl : ℕ) (d marg : ℝ) (d0 : 0 ≤ d) (marg0 : 0 < marg)
    (Zlo : ∀ k ≤ N - 1, ∀ t ∈ Icc (0:ℝ) 1, ye (1-t) ≤ Z k (1-t))
    (Zhi : ∀ k ≤ N - 1, ∀ t ∈ Icc (0:ℝ) 1, Z k (1-t) ≤ 2)
    (Zwin : ∀ k, kl ≤ k → k + 1 ≤ ones x0 → ∀ t ∈ Icc (0:ℝ) 1, Z k (1-t) ≤ ye (1-t) + d)
    (gap : ∀ t ∈ Icc (0:ℝ) 1, (kl:ℝ) + marg ≤ ones x0 * qq t)
    (slope : 2 * (kl:ℝ) / marg ≤ 800) (N1 : 1 ≤ N) :
    ∀ t ∈ Icc (0:ℝ) 1, ∑ y, p t y * |(ones y : ℝ) - ones x0 * qq t|
      ≤ (5 * Real.sqrt N + d * N / 800) * Real.exp 800 + 10 * Real.sqrt N := by
  have nn := law_nonneg ha ac hp
  have sm := law_sum ac hp
  have Z0 : ∀ k ≤ N - 1, ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ Z k (1-t) := fun k hk t ht =>
    (ye_pos (sub_nonneg.2 ht.2)).le.trans (Zlo k hk t ht)
  have sup := support ha ac hp Z rate Z0
  set M0 : ℕ := ones x0 with hM0
  have M0N : (M0:ℝ) ≤ N := by exact_mod_cast ones_le x0
  set μ : ℝ → ℝ := fun t => M0 * qq t with hμ
  have dμ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt μ (-(ye (1-t) * μ t)) (Icc 0 1) t := by
    intro t ht
    refine ((qq_deriv ht.2).const_mul (M0:ℝ)).hasDerivWithinAt.congr_deriv ?_
    simp only [hμ]; ring
  have μr : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ μ t ∧ μ t ≤ N := by
    intro t ht
    obtain ⟨q1, q2⟩ := qq_bounds ht
    have e1 : (0:ℝ) ≤ 1 - ep := by norm_num [ep]
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (e1.trans q1),
      (mul_le_of_le_one_right (Nat.cast_nonneg _) q2).trans M0N⟩
  have q0 : qq 0 = 1 := by
    unfold qq; rw [sub_zero, mul_one, div_self (by have := ep_pos; positivity), one_pow]
  have N0 : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have y2 : ∀ t ∈ Icc (0:ℝ) 1, 0 < ye (1-t) ∧ ye (1-t) ≤ 2 := fun t ht =>
    ⟨ye_pos (sub_nonneg.2 ht.2), ye_le2 (sub_nonneg.2 ht.2)⟩
  -- upper deviations
  set G : ℝ → ℕ → ℝ := fun t m => (max ((m:ℝ) - μ t) 0)^2 with hG
  have dG : ∀ (m : ℕ), ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun t => G t m)
      (2 * max ((m:ℝ) - μ t) 0 * (ye (1-t) * μ t)) (Icc 0 1) t := by
    intro m t ht
    have inner := (dμ t ht).const_sub (m:ℝ)
    rw [neg_neg] at inner
    exact (dpos _).comp_hasDerivWithinAt t inner
  have dEG := fun t (ht : t ∈ Icc (0:ℝ) 1) =>
    E_deriv ac hp Z rate G (fun t m => 2 * max ((m:ℝ) - μ t) 0 * (ye (1-t) * μ t)) dG ht
  have genG : ∀ t ∈ Icc (0:ℝ) 1, ∀ y : Cfg N, p t y *
      (2 * max ((ones y:ℝ) - μ t) 0 * (ye (1-t) * μ t)
        + (ones y : ℝ) * Z (ones y - 1) (1-t) * (G t (ones y - 1) - G t (ones y)))
      ≤ p t y * (4 * N) := by
    intro t ht y
    rcases lt_or_ge M0 (ones y) with c | c
    · rw [sup t ht y c, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (nn t ht y)
    set m := ones y with hm
    have mN : (m:ℝ) ≤ N := by exact_mod_cast ones_le y
    have hk : m - 1 ≤ N - 1 := Nat.sub_le_sub_right (ones_le y) 1
    obtain ⟨y0, y22⟩ := y2 t ht
    obtain ⟨μ0, μN⟩ := μr t ht
    rcases Nat.eq_zero_or_pos m with m0 | mpos
    · have : max ((m:ℝ) - μ t) 0 = 0 := max_eq_right (by rw [m0]; simpa using μ0)
      rw [this, m0]; simp [N0]
    have cast : ((m - 1 : ℕ) : ℝ) = (m:ℝ) - 1 := by rw [Nat.cast_sub mpos, Nat.cast_one]
    have dec : G t (m-1) ≤ G t m := by
      simp only [hG, cast]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) 2
    have low : (m:ℝ) * Z (m-1) (1-t) * (G t (m-1) - G t m)
        ≤ (m:ℝ) * ye (1-t) * (G t (m-1) - G t m) :=
      mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left (Zlo _ hk t ht) (Nat.cast_nonneg _))
        (sub_nonpos.2 dec)
    refine le_trans (add_le_add le_rfl low) ?_
    rcases le_or_gt (m:ℝ) (μ t) with c1 | c1
    · have a1 : max ((m:ℝ) - μ t) 0 = 0 := max_eq_right (by linarith)
      have a2 : max ((m:ℝ) - 1 - μ t) 0 = 0 := max_eq_right (by linarith)
      simp only [hG, cast, a1, a2]
      simp [N0]
    have a1 : max ((m:ℝ) - μ t) 0 = (m:ℝ) - μ t := max_eq_left (by linarith)
    rcases lt_or_ge (m:ℝ) (μ t + 1) with c2 | c2
    · have h1 : (m:ℝ) * ye (1-t) * (G t (m-1) - G t m) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg _) y0.le) (sub_nonpos.2 dec)
      have h2 : 2 * max ((m:ℝ) - μ t) 0 ≤ 2 := by rw [a1]; linarith
      have h3 : ye (1-t) * μ t ≤ 2 * N := mul_le_mul y22 μN μ0 zero_le_two
      have h4 := mul_le_mul h2 h3 (mul_nonneg y0.le μ0) zero_le_two
      linarith
    · have a2 : max ((m:ℝ) - 1 - μ t) 0 = (m:ℝ) - 1 - μ t := max_eq_left (by linarith)
      simp only [hG, cast, a1, a2]
      have e : 2 * ((m:ℝ) - μ t) * (ye (1-t) * μ t)
          + (m:ℝ) * ye (1-t) * (((m:ℝ) - 1 - μ t)^2 - ((m:ℝ) - μ t)^2)
          = ye (1-t) * (m:ℝ) - ye (1-t) * (2 * ((m:ℝ) - μ t)^2) := by ring
      rw [e]
      have h1 : ye (1-t) * (m:ℝ) ≤ 2 * N := mul_le_mul y22 mN (Nat.cast_nonneg _) zero_le_two
      have h2 : 0 ≤ ye (1-t) * (2 * ((m:ℝ) - μ t)^2) :=
        mul_nonneg y0.le (mul_nonneg zero_le_two (sq_nonneg _))
      linarith
  have EG : ∀ t ∈ Icc (0:ℝ) 1, ∑ y, p t y * G t (ones y) ≤ 4 * N := by
    have h : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ 4 * (N:ℝ) * t - ∑ y, p t y * G t (ones y) := by
      have d1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 4 * (N:ℝ) * t) (4 * N) t := fun t => by
        simpa using (hasDerivAt_id t).const_mul (4 * (N:ℝ))
      refine nonneg_of_deriv (fun t ht => (d1 t).hasDerivWithinAt.sub (dEG t ht)) ?_
        (fun t ht _ => ?_)
      · have i : ∑ y, p 0 y * G 0 (ones y) = G 0 M0 := by
          simp [law_init ac hp _ zero_le_one, hM0]
        rw [i]
        simp [hG, hμ, q0]
      · rw [sub_nonneg]
        refine (Finset.sum_le_sum (fun y _ => genG t ht y)).trans ?_
        rw [← Finset.sum_mul, sm t ht, one_mul]
    intro t ht
    have := h t ht
    have := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 4 * (N:ℝ) by positivity)
    linarith
  set sq : ℝ := Real.sqrt N with hsq
  have sq0 : 0 < sq := Real.sqrt_pos.2 (by exact_mod_cast N1)
  have sq2 : sq^2 = N := Real.sq_sqrt N0
  have rr : ∀ t ∈ Icc (0:ℝ) 1, ∑ y, p t y * max ((ones y:ℝ) - μ t) 0 ≤ 5 * sq := by
    intro t ht
    have h : ∀ y : Cfg N, p t y * max ((ones y:ℝ) - μ t) 0
        ≤ p t y * (G t (ones y)) * (1/sq) + p t y * (sq/4) := by
      intro y
      have e : max ((ones y:ℝ) - μ t) 0 ≤ G t (ones y) * (1/sq) + sq/4 := by
        simp only [hG]
        set x := max ((ones y:ℝ) - μ t) 0
        rw [mul_one_div, ← sub_le_iff_le_add, le_div_iff₀ sq0]
        nlinarith [sq_nonneg (x - sq/2)]
      have := mul_le_mul_of_nonneg_left e (nn t ht y)
      linarith
    refine (Finset.sum_le_sum (fun y _ => h y)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, sm t ht, one_mul]
    have h1 := mul_le_mul_of_nonneg_right (EG t ht) (show 0 ≤ 1/sq by positivity)
    have h2 : 4 * (N:ℝ) * (1/sq) = 4 * sq := by
      rw [← sq2]; have := sq0.ne'; field_simp
    linarith
  -- the mean
  set e : ℝ → ℝ := fun t => μ t - ∑ y, p t y * (ones y : ℝ) with he
  set X : ℝ → ℝ := fun t => ∑ y, p t y * ((ones y : ℝ) * (Z (ones y - 1) (1-t) - ye (1-t))) with hX
  have de : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt e (-(ye (1-t) * e t) + X t) (Icc 0 1) t := by
    intro t ht
    have h := (dμ t ht).sub (E_deriv ac hp Z rate (fun _ m => (m:ℝ)) (fun _ _ => 0)
      (fun _ _ _ => hasDerivWithinAt_const _ _ _) ht)
    refine h.congr_deriv ?_
    have s : ∑ y, p t y * (0 + (ones y : ℝ) * Z (ones y - 1) (1-t)
          * (((ones y - 1 : ℕ):ℝ) - (ones y : ℝ)))
        = -(X t + ye (1-t) * ∑ y, p t y * (ones y : ℝ)) := by
      simp only [hX]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rcases Nat.eq_zero_or_pos (ones y) with m0 | mpos
      · rw [m0]; simp
      rw [Nat.cast_sub mpos, Nat.cast_one]; ring
    rw [s]; simp only [he]; ring
  have X0 : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ X t := by
    intro t ht
    refine Finset.sum_nonneg (fun y _ => mul_nonneg (nn t ht y)
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 ?_)))
    exact Zlo _ (Nat.sub_le_sub_right (ones_le y) 1) t ht
  have e00 : e 0 = 0 := by
    have i : ∑ y, p 0 y * (ones y : ℝ) = M0 := by
      simp [law_init ac hp _ zero_le_one, hM0]
    simp [he, i, hμ, q0]
  have enn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ e t := by
    refine nonneg_of_deriv de (by rw [e00]) (fun t ht neg => ?_)
    have := mul_nonneg (y2 t ht).1.le (neg_nonneg.2 neg.le)
    have := X0 t ht
    linarith
  have low : ∀ t ∈ Icc (0:ℝ) 1, ∑ y, p t y * max (μ t - (ones y:ℝ)) 0
      = e t + ∑ y, p t y * max ((ones y:ℝ) - μ t) 0 := by
    intro t ht
    have h : ∀ y : Cfg N, p t y * max (μ t - (ones y:ℝ)) 0
        = p t y * μ t - p t y * (ones y:ℝ) + p t y * max ((ones y:ℝ) - μ t) 0 := by
      intro y
      have : max (μ t - (ones y:ℝ)) 0 = μ t - (ones y:ℝ) + max ((ones y:ℝ) - μ t) 0 := by
        rcases le_total (μ t) (ones y) with c | c
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      rw [this]; ring
    rw [Finset.sum_congr rfl (fun y _ => h y), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, sm t ht, one_mul]
  have Xb : ∀ t ∈ Icc (0:ℝ) 1, X t ≤ d * N + 800 * (e t + 5 * sq) := by
    intro t ht
    have h : ∀ y : Cfg N, p t y * ((ones y : ℝ) * (Z (ones y - 1) (1-t) - ye (1-t)))
        ≤ p t y * (d * N) + 800 * (p t y * max (μ t - (ones y:ℝ)) 0) := by
      intro y
      rcases lt_or_ge M0 (ones y) with c | c
      · rw [sup t ht y c]; simp
      have key : (ones y : ℝ) * (Z (ones y - 1) (1-t) - ye (1-t))
          ≤ d * N + 800 * max (μ t - (ones y:ℝ)) 0 := by
        set m := ones y with hm
        have mN : (m:ℝ) ≤ N := by exact_mod_cast ones_le y
        have hk : m - 1 ≤ N - 1 := Nat.sub_le_sub_right (ones_le y) 1
        have pos : (0:ℝ) ≤ max (μ t - (m:ℝ)) 0 := le_max_right _ _
        rcases Nat.eq_zero_or_pos m with m0 | mpos
        · rw [m0]
          have := mul_nonneg d0 N0
          simp only [Nat.cast_zero, zero_mul]
          have : (0:ℝ) ≤ max (μ t - 0) 0 := le_max_right _ _
          positivity
        rcases le_or_gt m kl with c1 | c1
        · have c1' : (m:ℝ) ≤ kl := by exact_mod_cast c1
          have far : marg ≤ μ t - (m:ℝ) := by
            have := gap t ht
            simp only [hμ]; linarith
          have h1 : (m:ℝ) * (Z (m - 1) (1-t) - ye (1-t)) ≤ (kl:ℝ) * 2 := by
            refine mul_le_mul c1' ?_ (sub_nonneg.2 (Zlo _ hk t ht)) (Nat.cast_nonneg _)
            have := Zhi _ hk t ht
            have := (y2 t ht).1
            linarith
          have h2 : (kl:ℝ) * 2 ≤ 800 * marg := by
            have := (div_le_iff₀ marg0).1 slope
            linarith
          have h3 : marg ≤ max (μ t - (m:ℝ)) 0 := far.trans (le_max_left _ _)
          have := mul_nonneg d0 N0
          linarith
        · have w := Zwin (m-1) (by omega) (by omega) t ht
          have h1 : (m:ℝ) * (Z (m - 1) (1-t) - ye (1-t)) ≤ (N:ℝ) * d :=
            mul_le_mul mN (by linarith) (sub_nonneg.2 (Zlo _ hk t ht)) N0
          linarith
      have := mul_le_mul_of_nonneg_left key (nn t ht y)
      linarith
    refine (Finset.sum_le_sum (fun y _ => h y)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sm t ht, one_mul, ← Finset.mul_sum, low t ht]
    have := rr t ht
    linarith
  set A : ℝ := 5 * sq + d * N / 800 with hA
  have A0 : 0 ≤ A := add_nonneg (mul_nonneg (by norm_num) sq0.le)
    (div_nonneg (mul_nonneg d0 N0) (by norm_num))
  have eb : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ A * (Real.exp (800 * t) - 1) - e t := by
    have d1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => A * (Real.exp (800 * t) - 1))
        (A * (Real.exp (800 * t) * 800)) t := fun t => by
      have := ((hasDerivAt_id t).const_mul (800:ℝ)).exp
      rw [mul_one] at this
      exact (this.sub_const 1).const_mul A
    refine nonneg_of_lin 800 (fun t ht => (d1 t).hasDerivWithinAt.sub (de t ht))
      (by rw [e00]; simp) (fun t ht _ => ?_)
    have h1 := Xb t ht
    have h2 := mul_nonneg (y2 t ht).1.le (enn t ht)
    have h3 : 800 * A = 4000 * sq + d * N := by rw [hA]; ring
    have h4 : A * (Real.exp (800 * t) * 800) = 800 * (A * (Real.exp (800 * t) - 1)) + 800 * A := by
      ring
    linarith
  intro t ht
  have split : ∀ y : Cfg N, p t y * |(ones y : ℝ) - M0 * qq t|
      = p t y * max ((ones y:ℝ) - μ t) 0 + p t y * max (μ t - (ones y:ℝ)) 0 := by
    intro y
    rw [← mul_add]
    congr 1
    change |(ones y : ℝ) - μ t| = _
    rcases le_total (μ t) (ones y) with c | c
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith),
        add_zero]
    · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left (by linarith),
        zero_add, neg_sub]
  rw [Finset.sum_congr rfl (fun y _ => split y), Finset.sum_add_distrib, low t ht]
  have h1 := rr t ht
  have h2 := eb t ht
  have h3 : A * (Real.exp (800 * t) - 1) ≤ A * Real.exp 800 := by
    refine mul_le_mul_of_nonneg_left ?_ A0
    have : Real.exp (800 * t) ≤ Real.exp 800 := Real.exp_le_exp.2 (by linarith [ht.2])
    linarith
  linarith

end Crowd

/-! ## The constants for the instance -/

noncomputable def klo (n : ℕ) : ℕ := ⌈179/100 * th * n⌉₊

/-- In the window the front term tends to zero. -/
lemma window : ∀ d : ℝ, 0 < d → ∃ n1 : ℕ, ∀ n : ℕ, n1 ≤ n → ∀ k : ℕ, klo n ≤ k →
    ∀ τ ∈ Icc (0:ℝ) 1, 2 * wk n k τ ≤ d := by
  intro d d0
  have t : Tendsto (fun n : ℕ => 2 * Real.exp (-(95/1000 * th * n - 187/10))) atTop (𝓝 (2 * 0)) := by
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_).const_mul 2
    refine tendsto_atTop_add_const_right _ (-(187/10)) ?_
    exact Tendsto.const_mul_atTop (by norm_num [th]) tendsto_natCast_atTop_atTop
  rw [mul_zero] at t
  obtain ⟨n1, h⟩ := eventually_atTop.1 (t.eventually_le_const d0)
  refine ⟨n1, fun n hn k hk τ hτ => le_trans ?_ (h n hn)⟩
  unfold wk
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) zero_le_two
  have h1 : 179/100 * th * n ≤ (k:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have h2 : (kp n : ℝ) ≤ th * n + 1 := (kp_lt n).le
  have h3 : (kb n : ℝ) ≤ 205/100 * kp n := Nat.floor_le (by positivity)
  have h4 : (kb n : ℝ) * τ ≤ kb n := mul_le_of_le_one_right (Nat.cast_nonneg _) hτ.2
  linarith

/-- **The finite game for `N` large**: equilibrium, uniqueness, and the concentration of the law. -/
theorem game {g : ℝ → ℝ} (G : Gfun g) : ∀ eps : ℝ, 0 < eps → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ astar : Fin N → ℝ → Cfg N → ℝ,
      IsMPE 1 (Gcen g) astar ∧
      (∀ a, IsMPE 1 (Gcen g) a → ∀ i x, ∀ᵐ t ∂(volume.restrict (Icc 0 1)), a i t x = astar i t x) ∧
      ∀ n0 : ℝ, 18/10*th < n0 → n0 < 195/100*th → ∀ x0 : Cfg N,
        |(ones x0 : ℝ)/N - n0| ≤ min (eps/2) (min (n0 - 18/10*th) (195/100*th - n0)) →
        ∀ a, IsMPE 1 (Gcen g) a → (∃ p, IsLaw 1 a x0 p) ∧ ∀ p, IsLaw 1 a x0 p →
          ∀ t ∈ Icc (0:ℝ) 1, (∀ y, 0 ≤ p t y) ∧ ∑ y, p t y = 1 ∧
            ∑ y ∈ Finset.univ.filter (fun y => eps < |(ones y : ℝ)/N - n0 * qq t|), p t y < eps := by
  intro eps eps0
  obtain ⟨n0L, hL⟩ := levelsA
  set d : ℝ := eps^2 * 100 * Real.exp (-800) with hd
  have d0 : 0 < d := by have := Real.exp_pos (-800); positivity
  obtain ⟨n1, hW⟩ := window d d0
  -- size of N for the square-root terms
  set C : ℝ := 5 * Real.exp 800 + 10 with hC
  have C0 : 0 < C := by have := Real.exp_pos 800; positivity
  have big : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n2, h2⟩ := eventually_atTop.1 (big.eventually_gt_atTop (4 * C / eps^2))
  have big' : Tendsto (fun n : ℕ => th * (n:ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num [th]) tendsto_natCast_atTop_atTop
  obtain ⟨n3, h3⟩ := eventually_atTop.1 (big'.eventually_ge_atTop 1000)
  refine ⟨max (max (n0L + 1) (n1 + 1)) (max n2 (n3 + 1)), fun N hN => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨N_L, N_W⟩, N_2, N_3⟩ := hN
  set n := N - 1 with hn
  have nN : N = n + 1 := by omega
  have thn : 1000 ≤ th * (n:ℝ) := h3 n (by omega)
  have th0 : (0:ℝ) < th := by norm_num [th]
  obtain ⟨npos, hZ⟩ := hL n (by omega)
  obtain ⟨Z, A, B, P, h⟩ := hZ g G
  have kbn : kb n ≤ n := by
    have h1 : (kb n : ℝ) ≤ 205/100 * kp n := Nat.floor_le (by positivity)
    have h2' := (kp_lt n).le
    have e : th = 1/100000 := rfl
    have : (kb n : ℝ) ≤ n := by
      rw [e] at h2' thn
      have n0' : (0:ℝ) ≤ n := Nat.cast_nonneg _
      linarith
    exact_mod_cast this
  have LB := lemmaB G npos kbn h
  have s := cen_sym h
  have eG : (fun i : Fin N => cost (cost0 g (N-1)) (cost1 g (N-1)) i) = Gcen g :=
    funext (fun i => (Gcen_eq g i).symm)
  have mpe := sym_mpe (N := N) zero_le_one s
  rw [eG] at mpe
  have uniq : ∀ a : Fin N → ℝ → Cfg N → ℝ, IsMPE 1 (Gcen g) a → ∀ i x,
      ∀ᵐ t ∂(volume.restrict (Icc 0 1)), a i t x = eqA 1 (Vn n A B) (Wn n Z A B) i t x := by
    intro a ha i x
    rw [← eG] at ha
    exact sym_unique zero_le_one s ha i x
  set astar : Fin N → ℝ → Cfg N → ℝ := eqA 1 (Vn n A B) (Wn n Z A B) with has
  refine ⟨astar, mpe, uniq, fun n0 lo up x0 close a ha => ?_⟩
  refine ⟨law_exists ha.1 zero_le_one x0, fun p hp => ?_⟩
  have adm : ∀ i, Adm (astar i) := fun i => by rw [has]; exact eqA_adm zero_le_one s i
  have ac : ∀ i y, Continuous (fun t => astar i t y) := by
    intro i y
    have hk : others y i ≤ n := others_le y i
    have c : Continuous (fun t => clT 1 (1 - t)) :=
      (clT_cont 1).comp (continuous_const.sub continuous_id)
    simp only [has, eqA]
    split_ifs
    · exact (((s.cW _ hk).comp c).sub ((s.cV _ hk).comp c)).max continuous_const
    · exact continuous_const
  -- the law of any equilibrium is the law under `astar`
  have hp' : IsLaw 1 astar x0 p := by
    refine ⟨hp.1, fun t ht y => ?_⟩
    rw [hp.2 t ht y]
    congr 1
    have all : ∀ᵐ u ∂(volume.restrict (Icc (0:ℝ) 1)), ∀ i x, a i u x = astar i u x := by
      rw [ae_all_iff]; intro i
      rw [ae_all_iff]; intro x
      exact uniq a ha i x
    refine intervalIntegral.integral_congr_ae
      (((ae_restrict_iff' measurableSet_Icc).1 all).mono (fun u hu m => ?_))
    rw [uIoc_of_le ht.1] at m
    have e := hu ⟨m.1.le, m.2.trans ht.2⟩
    exact Finset.sum_congr rfl (fun j _ => by rw [e j (flip j y), e j y])
  have rate : ∀ j, ∀ t ∈ Icc (0:ℝ) 1, ∀ y : Cfg N,
      astar j t y = if y j = true then Z (others y j) (1-t) else 0 := by
    intro j t ht y
    have hk : others y j ≤ n := others_le y j
    have m : 1 - t ∈ Icc (0:ℝ) 1 := refl_mem ht
    simp only [has, eqA]
    split_ifs
    · rw [clT_id m]
      have e : Wn n Z A B (others y j) (1-t) - Vn n A B (others y j) (1-t)
          = Z (others y j) (1-t) := by unfold Wn; ring
      rw [e]
      exact max_eq_left ((ye_pos m.1).le.trans ((h _ hk).Zlo _ m))
    · rfl
  have N1 : 1 ≤ N := by omega
  have N0' : (0:ℝ) < N := by exact_mod_cast N1
  have cn : (N:ℝ) = (n:ℝ) + 1 := by exact_mod_cast nN
  have thN : 1000 ≤ th * (N:ℝ) := by
    rw [cn, mul_add, mul_one]; linarith
  have e2 : |(ones x0 : ℝ)/N - n0| ≤ eps/2 := close.trans (min_le_left _ _)
  have lo' : 18/10*th ≤ (ones x0 : ℝ)/N := by
    have := (abs_le.1 (close.trans ((min_le_right _ _).trans (min_le_left _ _)))).1
    linarith
  have up' : (ones x0 : ℝ)/N ≤ 195/100*th := by
    have := (abs_le.1 (close.trans ((min_le_right _ _).trans (min_le_right _ _)))).2
    linarith
  have M0lo : 18/10*th*N ≤ (ones x0 : ℝ) := (le_div_iff₀ N0').1 lo'
  have M0up : (ones x0 : ℝ) ≤ 195/100*th*N := (div_le_iff₀ N0').1 up'
  have M0kb : ones x0 ≤ kb n + 1 := by
    have h1 : 205/100 * (kp n : ℝ) < (kb n : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2' := kp_ge n
    have : (ones x0 : ℝ) ≤ (kb n : ℝ) + 1 := by
      refine M0up.trans ?_
      have e : th = 1/100000 := rfl
      rw [cn]
      rw [e] at h2' thn ⊢
      linarith
    exact_mod_cast this
  have klup : (klo n : ℝ) ≤ 179/100 * th * n + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  set marg : ℝ := th * N / 200 with hmarg
  have marg0 : 0 < marg := by rw [hmarg]; linarith
  have gap : ∀ t ∈ Icc (0:ℝ) 1, (klo n : ℝ) + marg ≤ ones x0 * qq t := by
    intro t ht
    have q := (qq_bounds ht).1
    have e1 : (0:ℝ) ≤ 1 - ep := by norm_num [ep]
    have h1 := mul_le_mul M0lo q e1 (Nat.cast_nonneg (ones x0))
    have h2' : 1799/1000 * (th * N) ≤ 18/10*th*N * (1 - ep) := by
      have e : 18/10*th*N * (1 - ep) = (18/10 * (1 - ep)) * (th * N) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by norm_num [ep]) (by linarith)
    have h3 : th * (n:ℝ) ≤ th * N := mul_le_mul_of_nonneg_left (by linarith) th0.le
    have h4 : 179/100 * th * (n:ℝ) = 179/100 * (th * n) := by ring
    rw [hmarg]
    linarith
  have slope : 2 * (klo n : ℝ) / marg ≤ 800 := by
    rw [div_le_iff₀ marg0, hmarg]
    have h3 : th * (n:ℝ) ≤ th * N := mul_le_mul_of_nonneg_left (by linarith) th0.le
    have h4 : 179/100 * th * (n:ℝ) = 179/100 * (th * n) := by ring
    linarith
  have cr := crowd adm ac hp' Z rate (klo n) d marg d0.le marg0
    (fun k hk t ht => (h k hk).Zlo _ (refl_mem ht))
    (fun k hk t ht => (h k hk).Zhi _ (refl_mem ht))
    (fun k hk1 hk2 t ht => by
      have l := LB k (by omega) (1-t) (refl_mem ht)
      have w := hW n (by omega) k hk1 (1-t) (refl_mem ht)
      linarith)
    gap slope N1
  intro t ht
  have nn := law_nonneg adm ac hp' t ht
  have sm := law_sum ac hp' t ht
  refine ⟨nn, sm, ?_⟩
  -- the bound on the mean distance is of order eps^2 N
  have E : ∑ y, p t y * |(ones y : ℝ) - ones x0 * qq t| ≤ 3/8 * eps^2 * N := by
    refine (cr t ht).trans ?_
    set sq := Real.sqrt N with hsq
    have sq0 : 0 < sq := Real.sqrt_pos.2 N0'
    have sq2 : sq^2 = N := Real.sq_sqrt N0'.le
    have ex : d * N / 800 * Real.exp 800 = eps^2 * N / 8 := by
      have : Real.exp (-800) * Real.exp 800 = 1 := by rw [← Real.exp_add]; simp
      rw [hd]; linear_combination (eps^2 * N / 8) * this
    have e : (5 * sq + d * N / 800) * Real.exp 800 + 10 * sq = C * sq + eps^2 * N / 8 := by
      rw [hC, ← ex]; ring
    rw [e]
    have big2 : 4 * C / eps^2 < sq := h2 N (by omega)
    have h1 : 4 * C ≤ sq * eps^2 := ((div_lt_iff₀ (by positivity)).1 big2).le
    have h2' := mul_le_mul_of_nonneg_right h1 sq0.le
    have h3 : sq * eps^2 * sq = eps^2 * N := by rw [← sq2]; ring
    linarith
  set bad := Finset.univ.filter (fun y : Cfg N => eps < |(ones y : ℝ)/N - n0 * qq t|) with hbad
  have far : ∀ y ∈ bad, p t y * (eps * N / 2) ≤ p t y * |(ones y : ℝ) - ones x0 * qq t| := by
    intro y hy
    refine mul_le_mul_of_nonneg_left ?_ (nn y)
    rw [hbad, Finset.mem_filter] at hy
    have far := hy.2
    have q := qq_bounds ht
    have e1 : (0:ℝ) ≤ 1 - ep := by norm_num [ep]
    have q0 : 0 ≤ qq t := e1.trans q.1
    have split : (ones y : ℝ)/N - n0 * qq t
        = ((ones y : ℝ) - ones x0 * qq t)/N + ((ones x0 : ℝ)/N - n0) * qq t := by ring
    rw [split] at far
    have b : |((ones x0 : ℝ)/N - n0) * qq t| ≤ eps/2 := by
      rw [abs_mul, abs_of_nonneg q0]
      exact (mul_le_of_le_one_right (abs_nonneg _) q.2).trans e2
    have c := far.trans_le (abs_add_le _ _)
    rw [abs_div, abs_of_pos N0'] at c
    have c' : eps/2 < |(ones y : ℝ) - ones x0 * qq t|/N := by linarith
    have := (lt_div_iff₀ N0').1 c'
    linarith
  have mk : (∑ y ∈ bad, p t y) * (eps * N / 2) ≤ 3/8 * eps^2 * N := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum far).trans (le_trans ?_ E)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun y _ _ => mul_nonneg (nn y) (abs_nonneg _))
  have pos : 0 < eps * N / 2 := by positivity
  have : (∑ y ∈ bad, p t y) * (eps * N / 2) < eps * (eps * N / 2) := by
    refine mk.trans_lt ?_
    have : 0 < eps^2 * N := by positivity
    have e : eps * (eps * N / 2) = eps^2 * N / 2 := by ring
    linarith
  exact lt_of_mul_lt_mul_right this pos.le

/-! ## The theorem for one cost and one horizon -/

/-- There are initial configurations with share of state 1 within `1/N` of `n0`. -/
lemma start_exists {N : ℕ} (N1 : 1 ≤ N) {n0 : ℝ} (h0 : 0 ≤ n0) (h1 : n0 ≤ 1) :
    ∃ x0 : Cfg N, |(ones x0 : ℝ)/N - n0| ≤ 1/N := by
  have N0 : (0:ℝ) < N := by exact_mod_cast N1
  set k : ℕ := ⌊n0 * N⌋₊ with hk
  have kN : k ≤ N := Nat.floor_le_of_le (mul_le_of_le_one_left N0.le h1)
  refine ⟨fun i => decide (i.val < k), ?_⟩
  have e : ones (fun i : Fin N => decide (i.val < k)) = k := by
    have h : ∀ m : ℕ, m ≤ N → (Finset.univ.filter (fun i : Fin N => i.val < m)).card = m := by
      intro m hm
      have : Finset.univ.filter (fun i : Fin N => i.val < m)
          = (Finset.univ : Finset (Fin m)).map (Fin.castLEEmb hm) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
        constructor
        · exact fun c => ⟨⟨i.val, c⟩, rfl⟩
        · rintro ⟨j, rfl⟩; exact j.isLt
      rw [this]; simp
    unfold ones
    simp only [decide_eq_true_eq]
    exact h k kN
  rw [e]
  have f1 := Nat.floor_le (mul_nonneg h0 N0.le)
  have f2 := Nat.lt_floor_add_one (n0 * N)
  rw [← hk] at f1 f2
  have d : (k:ℝ)/N - n0 = ((k:ℝ) - n0 * N)/N := by field_simp
  rw [d, abs_div, abs_of_pos N0]
  refine div_le_div_of_nonneg_right ?_ N0.le
  rw [abs_le]; constructor <;> linarith

/-- **Theorem A without noise**, for the cost `G(x,m) = (1_{x=1} - m) gC m`, horizon `T = 1`,
rates squared over two, and every initial share `n0` in `(1.8 th, 1.95 th)`, `th = 10^-5`.

The control problem has exactly one minimiser, which ends at `n0/4`.  The mean field game has the
equilibrium `m(t) = n0 qq t`, which ends at `n0 qq 1 >= th > n0/4`.  For `N` large the
`(N)`-player game has a Markov perfect equilibrium, unique at almost every time, and its law
concentrates on that mean field equilibrium, hence not on the minimiser. -/
theorem theoremA :
    (ContDiff ℝ (⊤ : ℕ∞) gC ∧ Gfun gC ∧ ∀ m, HasDerivAt (Phi gC) (gC m) m) ∧
    ∀ n0 : ℝ, 18/10*th < n0 → n0 < 195/100*th →
      -- the control problem
      ((Flow 1 n0 (fun _ => 0) (mrate 2 1) (mflow 2 1 n0) ∧
          Jcost 1 gC (fun _ => 0) (mrate 2 1) (mflow 2 1 n0) = n0 ∧ mflow 2 1 n0 1 = n0/4) ∧
        ∀ a0 a1 n, Flow 1 n0 a0 a1 n → n0 ≤ Jcost 1 gC a0 a1 n ∧
          (Jcost 1 gC a0 a1 n ≤ n0 → ∀ t ∈ Icc (0:ℝ) 1, n t = mflow 2 1 n0 t)) ∧
      -- the mean field equilibrium that is not the minimiser
      (IsMFEc 1 gC n0 (fun t => n0 * qq t) (fun _ => -((n0 * qq 1) * ep))
          (fun t => -((n0 * qq 1) * ep) + ye (1-t)) ∧ th ≤ n0 * qq 1 ∧ n0/4 < n0 * qq 1) ∧
      -- the finite games
      ∀ eps : ℝ, 0 < eps → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
        (∃ x0 : Cfg N, |(ones x0 : ℝ)/N - n0|
            ≤ min (eps/2) (min (n0 - 18/10*th) (195/100*th - n0))) ∧
        ∃ astar : Fin N → ℝ → Cfg N → ℝ,
          IsMPE 1 (Gcen gC) astar ∧
          (∀ a, IsMPE 1 (Gcen gC) a → ∀ i x,
            ∀ᵐ t ∂(volume.restrict (Icc 0 1)), a i t x = astar i t x) ∧
          ∀ x0 : Cfg N, |(ones x0 : ℝ)/N - n0|
              ≤ min (eps/2) (min (n0 - 18/10*th) (195/100*th - n0)) →
            ∀ a, IsMPE 1 (Gcen gC) a → (∃ p, IsLaw 1 a x0 p) ∧ ∀ p, IsLaw 1 a x0 p →
              ∀ t ∈ Icc (0:ℝ) 1, (∀ y, 0 ≤ p t y) ∧ ∑ y, p t y = 1 ∧
                ∑ y ∈ Finset.univ.filter (fun y => eps < |(ones y : ℝ)/N - n0 * qq t|), p t y
                  < eps := by
  have G := gC_fun
  have th0 : (0:ℝ) < th := by norm_num [th]
  refine ⟨⟨gC_smooth, G, fun m => (G.cont.integral_hasStrictDerivAt 0 m).hasDerivAt⟩,
    fun n0 lo up => ?_⟩
  have n00 : 0 < n0 := lt_trans (by positivity) lo
  have big : th ≤ n0 * qq 1 := by
    have q := (qq_bounds (t := 1) ⟨zero_le_one, le_rfl⟩).1
    have h := mul_le_mul lo.le q (by norm_num [ep]) n00.le
    refine le_trans ?_ h
    norm_num [th, ep]
  refine ⟨minimiser G n00.le (by linarith), ⟨stay_mfec G lo.le, big, by linarith⟩,
    fun eps eps0 => ?_⟩
  obtain ⟨N0, hN0⟩ := game G eps eps0
  set δ : ℝ := min (eps/2) (min (n0 - 18/10*th) (195/100*th - n0)) with hδ
  have δ0 : 0 < δ := lt_min (by positivity) (lt_min (by linarith) (by linarith))
  obtain ⟨N1, h1⟩ := exists_nat_ge (1/δ)
  refine ⟨max N0 (max 1 N1), fun N hN => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨hNa, hNb, hNc⟩ := hN
  have N0' : (0:ℝ) < N := by exact_mod_cast hNb
  refine ⟨?_, ?_⟩
  · have n01 : n0 ≤ 1 := by
      have : th = 1/100000 := rfl
      rw [this] at up; linarith
    obtain ⟨x0, hx⟩ := start_exists (N := N) hNb n00.le n01
    refine ⟨x0, hx.trans ?_⟩
    have : 1/δ ≤ (N:ℝ) := h1.trans (by exact_mod_cast hNc)
    rw [div_le_iff₀ N0']
    rw [div_le_iff₀ δ0] at this
    linarith
  obtain ⟨astar, mpe, uniq, conv⟩ := hN0 N hNa
  exact ⟨astar, mpe, uniq, fun x0 close a ha => conv n0 lo up x0 close a ha⟩

end B93

/-! # Part 3: Theorem 1 of section 2, the pair of games A and B (appended) -/

/-! # B93, the pair of games (Theorem 1 of section 2): game B and the separation

Game B: `G(0,n) = al - g n`, `G(1,n) = al`, so `G(1,.) - G(0,.) = g` as in game A.  `T = 1`. -/

open MeasureTheory Set Filter intervalIntegral
open scoped Topology NNReal

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace B93
open BL

/-! ## The front (Lemma 3), in analytic form -/

section Front
variable (al : ℝ) (kap : ℕ)

noncomputable def yc (t : ℝ) : ℝ := yf al (clT 1 t)

variable {al}

lemma yc_cont (ha : 0 < al) : Continuous (yc al) := by
  have c : Continuous (fun t : ℝ => 1 + al * clT 1 t / 2) :=
    continuous_const.add ((continuous_const.mul (clT_cont 1)).div_const 2)
  exact continuous_const.div c (fun t => (den_pos ha (clT_mem zero_le_one t).1).ne')

lemma yc_id {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : yc al t = yf al t := by
  unfold yc; rw [clT_id ht]

lemma yc_nn (ha : 0 < al) (t : ℝ) : 0 ≤ yc al t :=
  (yf_pos ha (clT_mem zero_le_one t).1).le

variable (al)

/-- `om k` = probability that the front has passed `k`: `om' = y k om_{k-1} (om_{k-1} - om)`. -/
noncomputable def om : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | k+1 => if k+1 < kap then fun _ => 1
      else lin (fun t => yc al t * ((k+1 : ℕ):ℝ) * om k t) (om k) 0

variable {al kap}

lemma om_low {k : ℕ} (h : k < kap) : om al kap k = fun _ => 1 := by
  cases k with
  | zero => rfl
  | succ k => simp only [om, ite_eq_left h]

lemma om_cont (ha : 0 < al) : ∀ k, Continuous (om al kap k) := by
  intro k
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    simp only [om]
    split_ifs
    · exact continuous_const
    · exact lin_cont (((yc_cont ha).mul continuous_const).mul ih) ih 0

lemma om_high_deriv (ha : 0 < al) (kap0 : 0 < kap) {k : ℕ} (h : kap ≤ k) (t : ℝ) :
    HasDerivAt (om al kap k)
      (yc al t * (k:ℝ) * om al kap (k-1) t * (om al kap (k-1) t - om al kap k t)) t := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  have e : om al kap (j+1)
      = lin (fun t => yc al t * ((j+1 : ℕ):ℝ) * om al kap j t) (om al kap j) 0 := by
    conv_lhs => rw [om]
    rw [ite_eq_right (by omega : ¬ j+1 < kap)]
  have d := lin_deriv (r := fun t => yc al t * ((j+1 : ℕ):ℝ) * om al kap j t) (p := om al kap j)
    (((yc_cont ha).mul continuous_const).mul (om_cont ha j)) (om_cont ha j) 0 t
  rw [← e] at d
  refine d.congr_deriv ?_
  rw [Nat.add_sub_cancel]; ring

lemma om_high_zero (ha : 0 < al) {k : ℕ} (h : kap ≤ k) (k0 : 0 < k) : om al kap k 0 = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  simp only [om, ite_eq_right (by omega : ¬ j+1 < kap), lin_zero]

/-- Bounds, monotonicity in `k` and in `t`. -/
lemma om_props (ha : 0 < al) (kap0 : 0 < kap) : ∀ k,
    (∀ t ∈ Icc (0:ℝ) 1, 0 ≤ om al kap k t ∧ om al kap k t ≤ om al kap (k-1) t ∧
      om al kap k t ≤ 1) ∧
    (∀ t ∈ Icc (0:ℝ) 1, ∃ d, 0 ≤ d ∧ HasDerivWithinAt (om al kap k) d (Icc 0 1) t) := by
  intro k
  induction k with
  | zero =>
    exact ⟨fun t _ => ⟨zero_le_one, le_rfl, le_rfl⟩,
      fun t _ => ⟨0, le_rfl, hasDerivWithinAt_const _ _ _⟩⟩
  | succ k ih =>
    by_cases c : k+1 < kap
    · have e := om_low (al := al) c
      have e' := om_low (al := al) (show k < kap by omega)
      refine ⟨fun t _ => ?_, fun t _ => ⟨0, le_rfl, ?_⟩⟩
      · rw [e, Nat.add_sub_cancel, e']; exact ⟨zero_le_one, le_rfl, le_rfl⟩
      · rw [e]; exact hasDerivWithinAt_const _ _ _
    have h : kap ≤ k+1 := not_lt.1 c
    have d := fun t => om_high_deriv ha kap0 h t
    simp only [Nat.add_sub_cancel] at d ⊢
    have p0 : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ om al kap k t := fun t ht => (ih.1 t ht).1
    have rr : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ yc al t * ((k+1 : ℕ):ℝ) * om al kap k t := fun t ht =>
      mul_nonneg (mul_nonneg (yc_nn ha t) (Nat.cast_nonneg _)) (p0 t ht)
    have z0 : om al kap (k+1) 0 = 0 := om_high_zero ha h (Nat.succ_pos _)
    have nn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ om al kap (k+1) t := by
      refine nonneg_of_deriv (fun t _ => (d t).hasDerivWithinAt) (by rw [z0]) (fun t ht neg => ?_)
      exact mul_nonneg (rr t ht) (by linarith [p0 t ht])
    have le : ∀ t ∈ Icc (0:ℝ) 1, om al kap (k+1) t ≤ om al kap k t := by
      choose dk dk0 dkd using ih.2
      have h' : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ om al kap k t - om al kap (k+1) t := by
        refine nonneg_of_deriv (g := fun t => (if ht : t ∈ Icc (0:ℝ) 1 then dk t ht else 0)
          - yc al t * ((k+1 : ℕ):ℝ) * om al kap k t * (om al kap k t - om al kap (k+1) t))
          (fun t ht => ?_) ?_ (fun t ht neg => ?_)
        · rw [dite_eq_left ht]
          exact (dkd t ht).sub (d t).hasDerivWithinAt
        · rw [z0, sub_zero]; exact p0 0 ⟨le_rfl, zero_le_one⟩
        · rw [dite_eq_left ht]
          have := mul_nonpos_of_nonneg_of_nonpos (rr t ht) neg.le
          have := dk0 t ht
          linarith
      intro t ht; linarith [h' t ht]
    refine ⟨fun t ht => ⟨nn t ht, le t ht, (le t ht).trans (ih.1 t ht).2.2⟩, fun t ht => ?_⟩
    exact ⟨_, mul_nonneg (rr t ht) (sub_nonneg.2 (le t ht)), (d t).hasDerivWithinAt⟩

lemma om_mono_t (ha : 0 < al) (kap0 : 0 < kap) (k : ℕ) {s t : ℝ} (hs : 0 ≤ s) (st : s ≤ t)
    (t1 : t ≤ 1) : om al kap k s ≤ om al kap k t := by
  have m : MonotoneOn (om al kap k) (Icc 0 1) := by
    choose d d0 dd using (om_props ha kap0 k).2
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t => if h : t ∈ Icc (0:ℝ) 1 then d t h else 0) (convex_Icc _ _)
      (om_cont ha k).continuousOn (fun x hx => ?_) (fun x hx => ?_)
    · have hx' := interior_subset hx
      rw [dite_eq_left hx']
      exact (dd x hx').mono interior_subset
    · have hx' := interior_subset hx
      rw [dite_eq_left hx']; exact d0 x hx'
  exact m ⟨hs, st.trans t1⟩ ⟨hs.trans st, t1⟩ st

/-- Summation by parts. -/
lemma abel (a u : ℕ → ℝ) (k m : ℕ) (h : k ≤ m) :
    ∑ j ∈ Finset.Ico k m, (a (j-1) - a j) * u j + a (m-1) * u m
      = a (k-1) * u k + ∑ j ∈ Finset.Ico k m, a j * (u (j+1) - u j) := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m h ih =>
    rw [Finset.sum_Ico_succ_top h, Finset.sum_Ico_succ_top h, Nat.add_sub_cancel]
    linear_combination ih

/-- A non-decreasing and a non-increasing function have non-positive covariance. -/
lemma cov_le (s : Finset ℕ) (p r h : ℕ → ℝ) (m : ℝ) (p0 : ∀ j ∈ s, 0 ≤ p j)
    (rm : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → r j ≤ r i) (hm : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → h i ≤ h j)
    (mean : ∑ j ∈ s, p j * (h j - m) = 0) : ∑ j ∈ s, p j * r j * (h j - m) ≤ 0 := by
  set T := s.filter (fun j => m < h j) with hT
  rcases T.eq_empty_or_nonempty with e | ne
  · have le : ∀ j ∈ s, p j * (h j - m) ≤ 0 := fun j hj => by
      refine mul_nonpos_of_nonneg_of_nonpos (p0 j hj) (sub_nonpos.2 (not_lt.1 (fun c => ?_)))
      have : j ∈ T := Finset.mem_filter.2 ⟨hj, c⟩
      simp [e] at this
    have z := (Finset.sum_eq_zero_iff_of_nonpos le).1 mean
    exact le_of_eq (Finset.sum_eq_zero (fun j hj => by
      rw [mul_right_comm, z j hj, zero_mul]))
  set j0 := T.min' ne with hj0
  have m0 := Finset.mem_filter.1 (T.min'_mem ne)
  have split : ∑ j ∈ s, p j * r j * (h j - m)
      = ∑ j ∈ s, p j * ((r j - r j0) * (h j - m)) + r j0 * ∑ j ∈ s, p j * (h j - m) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [split, mean, mul_zero, add_zero]
  refine Finset.sum_nonpos (fun j hj => mul_nonpos_of_nonneg_of_nonpos (p0 j hj) ?_)
  rcases lt_or_ge m (h j) with c | c
  · have le : j0 ≤ j := T.min'_le j (Finset.mem_filter.2 ⟨hj, c⟩)
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (rm j0 m0.1 j hj le)) (sub_pos.2 c).le
  · have le : j ≤ j0 := by
      by_contra x
      have := hm j0 m0.1 j hj (not_le.1 x).le
      linarith [m0.2]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (rm j hj j0 m0.1 le)) (sub_nonpos.2 c)

/-- `hh k = sum_{kap <= i < k} 1/i`. -/
noncomputable def hh (kap k : ℕ) : ℝ := ∑ i ∈ Finset.Ico kap k, (1:ℝ)/i

lemma hh_succ {k : ℕ} (h : kap ≤ k) : hh kap (k+1) = hh kap k + 1/(k:ℝ) := by
  unfold hh; rw [Finset.sum_Ico_succ_top h]

lemma hh_mono {i j : ℕ} (h : i ≤ j) : hh kap i ≤ hh kap j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl h)
    (fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))

lemma hh_le (kap2 : 2 ≤ kap) {k : ℕ} (h : kap ≤ k) :
    hh kap k ≤ Real.log (((k:ℝ)-1)/((kap:ℝ)-1)) := by
  have k2 : (2:ℝ) ≤ kap := by exact_mod_cast kap2
  induction k, h using Nat.le_induction with
  | base =>
    rw [div_self (by linarith : (kap:ℝ) - 1 ≠ 0), Real.log_one]
    simp [hh]
  | succ k h ih =>
    have kr : (kap:ℝ) ≤ k := by exact_mod_cast h
    have a0 : (0:ℝ) < (k:ℝ) - 1 := by linarith
    have b0 : (0:ℝ) < (kap:ℝ) - 1 := by linarith
    have k0 : (0:ℝ) < k := by linarith
    have l := Real.one_sub_inv_le_log_of_pos (div_pos k0 a0)
    have e : 1 - ((k:ℝ)/((k:ℝ)-1))⁻¹ = 1/(k:ℝ) := by
      rw [inv_div]; field_simp; ring
    rw [e, Real.log_div k0.ne' a0.ne'] at l
    rw [Real.log_div a0.ne' b0.ne'] at ih
    push_cast
    rw [add_sub_cancel_right, Real.log_div k0.ne' b0.ne', hh_succ h]
    linarith

/-- `s t = int_0^t y`. -/
noncomputable def sc (al t : ℝ) : ℝ := 2 * Real.log (1 + al*t/2)

lemma sc_deriv (ha : 0 < al) {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (sc al) (yf al t) t := by
  have d : HasDerivAt (fun t => 1 + al*t/2) (al/2) t := by
    simpa using (((hasDerivAt_id t).const_mul al).div_const 2).const_add 1
  have := (d.log (den_pos ha ht).ne').const_mul 2
  refine this.congr_deriv ?_
  unfold yf; ring

/-- **The estimates of the front**: mean, variance and total mass of the harmonic sum. -/
lemma front_est (ha : 0 < al) (kap0 : 0 < kap) {L K : ℕ} (hL : kap ≤ L) (hK : kap ≤ K)
    (KL : K ≤ L) {t1 : ℝ} (ht1 : t1 ∈ Icc (0:ℝ) 1) :
    (((L+1-kap : ℕ):ℝ) * om al kap L t1 ≤ kap * ((1 + al*t1/2)^2 - 1)) ∧
    ∃ Φ : ℝ, sc al t1 * (1 - (om al kap L t1)^2)/2 ≤ Φ ∧
      (hh kap K ≤ Φ → (1 - om al kap K t1) * (Φ - hh kap K)^2 ≤ al * t1 / kap) := by
  have kapR : (0:ℝ) < kap := by exact_mod_cast kap0
  set I := Finset.Ico kap (L+1) with hI
  set a : ℕ → ℝ → ℝ := fun k t => om al kap k t with haa
  set y : ℝ → ℝ := fun t => yf al t with hy
  have mI : ∀ j ∈ I, kap ≤ j ∧ j ≤ L := fun j hj => by
    rw [hI, Finset.mem_Ico] at hj; exact ⟨hj.1, by omega⟩
  have a1 : ∀ t, a (kap-1) t = 1 := fun t => by
    simp only [haa, om_low (al := al) (show kap - 1 < kap by omega)]
  have pr : ∀ k, ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ a k t ∧ a k t ≤ a (k-1) t ∧ a k t ≤ 1 := fun k t ht =>
    (om_props ha kap0 k).1 t ht
  have y0 : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ y t := fun t ht => (yf_pos ha ht.1).le
  have yle : ∀ t ∈ Icc (0:ℝ) 1, y t ≤ al := fun t ht => yf_le ha ht.1
  have da : ∀ j ∈ I, ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (a j)
      (y t * j * a (j-1) t * (a (j-1) t - a j t)) (Icc 0 1) t := by
    intro j hj t ht
    have d := (om_high_deriv ha kap0 (mI j hj).1 t).hasDerivWithinAt (s := Icc 0 1)
    rw [yc_id ht] at d
    exact d
  have dsum : ∀ u : ℕ → ℝ, ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun t => ∑ j ∈ I, a j t * u j)
      (y t * ∑ j ∈ I, a (j-1) t * (a (j-1) t - a j t) * (j * u j)) (Icc 0 1) t := by
    intro u t ht
    have h := HasDerivWithinAt.fun_sum (u := I) (fun j hj => (da j hj t ht).mul_const (u j))
    refine h.congr_deriv ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have a00 : ∀ j ∈ I, a j 0 = 0 := fun j hj => by
    simp only [haa]
    exact om_high_zero ha (mI j hj).1 (lt_of_lt_of_le kap0 (mI j hj).1)
  have z1 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- summation by parts
  have ab : ∀ (u : ℕ → ℝ) (t : ℝ) (m : ℕ), kap ≤ m →
      ∑ j ∈ Finset.Ico kap m, (a (j-1) t - a j t) * u j + a (m-1) t * u m
        = u kap + ∑ j ∈ Finset.Ico kap m, a j t * (u (j+1) - u j) := by
    intro u t m hm
    have h := abel (fun k => a k t) u kap m hm
    rw [a1 t, one_mul] at h
    exact h
  have mass : ∀ t, ∀ m, kap ≤ m →
      ∑ j ∈ Finset.Ico kap m, (a (j-1) t - a j t) = 1 - a (m-1) t := by
    intro t m hm
    have h := ab (fun _ => 1) t m hm
    simp only [mul_one, sub_self, mul_zero, Finset.sum_const_zero, add_zero] at h
    linarith
  have ppos : ∀ j, ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ a (j-1) t - a j t := fun j t ht =>
    sub_nonneg.2 (pr j t ht).2.1
  have rp1 : ∀ t ∈ Icc (0:ℝ) 1, ∑ j ∈ I, a (j-1) t * (a (j-1) t - a j t) ≤ 1 := by
    intro t ht
    have h : ∑ j ∈ I, a (j-1) t * (a (j-1) t - a j t) ≤ ∑ j ∈ I, (a (j-1) t - a j t) :=
      Finset.sum_le_sum (fun j _ => mul_le_of_le_one_left (ppos j t ht) (pr (j-1) t ht).2.2)
    rw [hI] at h ⊢
    rw [mass t (L+1) (by omega), Nat.add_sub_cancel] at h
    linarith [(pr L t ht).1]
  refine ⟨?_, ?_⟩
  · -- the far tail
    set F : ℝ → ℝ := fun t => ∑ j ∈ I, a j t * 1 with hF
    have bound : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ (kap:ℝ) * (1 + al*t/2)^2 - kap - F t := by
      have d1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (kap:ℝ) * (1 + al*t/2)^2 - kap)
          (kap * al * (1 + al*t/2)) t := by
        intro t
        have d : HasDerivAt (fun t => 1 + al*t/2) (al/2) t := by
          simpa using (((hasDerivAt_id t).const_mul al).div_const 2).const_add 1
        refine (((d.pow 2).const_mul (kap:ℝ)).sub_const (kap:ℝ)).congr_deriv ?_
        push_cast
        rw [pow_one]; ring
      refine nonneg_of_lin al (fun t ht => (d1 t).hasDerivWithinAt.sub (dsum (fun _ => 1) t ht))
        ?_ (fun t ht neg => ?_)
      · have : F 0 = 0 := by
          simp only [hF]
          exact Finset.sum_eq_zero (fun j hj => by rw [a00 j hj, zero_mul])
        simp [this]
      have jp : ∑ j ∈ I, a (j-1) t * (a (j-1) t - a j t) * ((j:ℝ) * 1) ≤ kap + F t := by
        have h1 : ∑ j ∈ I, a (j-1) t * (a (j-1) t - a j t) * ((j:ℝ) * 1)
            ≤ ∑ j ∈ I, (a (j-1) t - a j t) * (j:ℝ) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_left (ppos j t ht) (pr (j-1) t ht).2.2) (Nat.cast_nonneg _)
        have h2 := ab (fun j => (j:ℝ)) t (L+1) (by omega)
        rw [Nat.add_sub_cancel, ← hI] at h2
        have h3 : ∑ j ∈ I, a j t * (((j+1 : ℕ):ℝ) - (j:ℝ)) = F t := by
          simp only [hF]
          exact Finset.sum_congr rfl (fun j _ => by push_cast; ring)
        rw [h3] at h2
        have h4 := mul_nonneg (pr L t ht).1 (Nat.cast_nonneg (α := ℝ) (L+1))
        linarith
      have e : (kap:ℝ) * al * (1 + al*t/2) = y t * (kap * (1 + al*t/2)^2) := by
        have := (den_pos ha ht.1).ne'
        simp only [hy, yf]; field_simp
      have h1 := mul_le_mul_of_nonneg_left jp (y0 t ht)
      have h2 := mul_le_mul_of_nonpos_right (yle t ht) neg.le
      have h3 : y t * (kap * (1 + al*t/2)^2 - kap - F t)
          = y t * (kap * (1 + al*t/2)^2) - y t * (kap + F t) := by ring
      linarith
    have low : ((L+1-kap : ℕ):ℝ) * a L t1 ≤ F t1 := by
      have mono : ∀ j ∈ I, a L t1 ≤ a j t1 * 1 := by
        intro j hj
        rw [mul_one]
        have : ∀ m, j ≤ m → a m t1 ≤ a j t1 := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => exact le_rfl
          | succ m _ ih =>
            have h := (pr (m+1) t1 ht1).2.1
            rw [Nat.add_sub_cancel] at h
            exact h.trans ih
        exact this L (mI j hj).2
      have := Finset.card_nsmul_le_sum I (fun j => a j t1 * 1) (a L t1) mono
      rw [hI, Nat.card_Ico, nsmul_eq_mul] at this
      exact this
    have := bound t1 ht1
    change ((L+1-kap : ℕ):ℝ) * a L t1 ≤ _
    linarith
  · -- mean and variance of the harmonic sum
    set h : ℕ → ℝ := fun j => hh kap j with hhh
    have h0 : h kap = 0 := by simp [hhh, hh]
    have hs : ∀ j ∈ I, h (j+1) = h j + 1/(j:ℝ) := fun j hj => hh_succ (mI j hj).1
    have j0 : ∀ j ∈ I, (j:ℝ) ≠ 0 := fun j hj => by
      have : 0 < j := lt_of_lt_of_le kap0 (mI j hj).1
      positivity
    set Φ : ℝ → ℝ := fun t => ∑ j ∈ I, a j t * (h (j+1) - h j) with hΦ
    set Ψ : ℝ → ℝ := fun t => ∑ j ∈ I, a j t * (h (j+1)^2 - h j^2) with hΨ
    have dΦ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt Φ
        (y t * ∑ j ∈ I, a (j-1) t * (a (j-1) t - a j t)) (Icc 0 1) t := by
      intro t ht
      refine (dsum (fun j => h (j+1) - h j) t ht).congr_deriv ?_
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have e : (j:ℝ) * (h (j+1) - h j) = 1 := by
        rw [hs j hj]; have := j0 j hj; field_simp; ring
      rw [e, mul_one]
    have dΨ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt Ψ
        (y t * ∑ j ∈ I, a (j-1) t * (a (j-1) t - a j t) * (2 * h j + 1/(j:ℝ))) (Icc 0 1) t := by
      intro t ht
      refine (dsum (fun j => h (j+1)^2 - h j^2) t ht).congr_deriv ?_
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have e : (j:ℝ) * (h (j+1)^2 - h j^2) = 2 * h j + 1/(j:ℝ) := by
        rw [hs j hj]; have := j0 j hj; field_simp; ring
      rw [e]
    have Φ0 : Φ 0 = 0 := Finset.sum_eq_zero (fun j hj => by rw [a00 j hj, zero_mul])
    have Ψ0 : Ψ 0 = 0 := Finset.sum_eq_zero (fun j hj => by rw [a00 j hj, zero_mul])
    -- the whole distribution: levels kap..L and the tail at L+1
    set J := Finset.Ico kap (L+2) with hJ
    set p : ℝ → ℕ → ℝ := fun t j => if j ≤ L then a (j-1) t - a j t else a L t with hp
    set r : ℝ → ℕ → ℝ := fun t j => if j ≤ L then a (j-1) t else 0 with hr
    have Jsum : ∀ (t : ℝ) (f : ℕ → ℝ → ℝ),
        ∑ j ∈ J, f j (p t j) = ∑ j ∈ I, f j (a (j-1) t - a j t) + f (L+1) (a L t) := by
      intro t f
      rw [hJ, Finset.sum_Ico_succ_top (by omega : kap ≤ L+1), ← hI]
      congr 1
      · refine Finset.sum_congr rfl (fun j hj => ?_)
        simp only [hp, ite_eq_left (mI j hj).2]
      · simp only [hp, ite_eq_right (by omega : ¬ L+1 ≤ L)]
    have pnn : ∀ t ∈ Icc (0:ℝ) 1, ∀ j, 0 ≤ p t j := by
      intro t ht j
      simp only [hp]; split_ifs
      · exact ppos j t ht
      · exact (pr L t ht).1
    have Ep : ∀ (t : ℝ) (u : ℕ → ℝ), u kap = 0 →
        ∑ j ∈ J, p t j * u j = ∑ j ∈ I, a j t * (u (j+1) - u j) := by
      intro t u u0
      rw [Jsum t (fun j x => x * u j)]
      have h2 := ab u t (L+1) (by omega)
      rw [Nat.add_sub_cancel, ← hI, u0, zero_add] at h2
      exact h2
    have pm : ∀ t, ∑ j ∈ J, p t j = 1 := by
      intro t
      rw [Jsum t (fun _ x => x), hI, mass t (L+1) (by omega), Nat.add_sub_cancel]; ring
    have cov : ∀ t ∈ Icc (0:ℝ) 1, ∑ j ∈ I, a (j-1) t * (a (j-1) t - a j t) * (h j - Φ t) ≤ 0 := by
      intro t ht
      have mean : ∑ j ∈ J, p t j * (h j - Φ t) = 0 := by
        have e : ∑ j ∈ J, p t j * (h j - Φ t) = ∑ j ∈ J, p t j * h j - Φ t * ∑ j ∈ J, p t j := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun j _ => by ring)
        rw [e, Ep t h h0, pm t, mul_one]; exact sub_self _
      have rm : ∀ i ∈ J, ∀ j ∈ J, i ≤ j → r t j ≤ r t i := by
        intro i _ j _ ij
        simp only [hr]
        split_ifs with cj ci ci
        · have : ∀ m, i-1 ≤ m → a m t ≤ a (i-1) t := by
            intro m hm
            induction m, hm using Nat.le_induction with
            | base => exact le_rfl
            | succ m _ ih =>
              have h := (pr (m+1) t ht).2.1
              rw [Nat.add_sub_cancel] at h
              exact h.trans ih
          exact this (j-1) (by omega)
        · omega
        · exact (pr (i-1) t ht).1
        · exact le_rfl
      have c := cov_le J (p t) (r t) h (Φ t) (fun j _ => pnn t ht j) rm
        (fun i _ j _ ij => hh_mono ij) mean
      have e : ∑ j ∈ J, p t j * r t j * (h j - Φ t)
          = ∑ j ∈ I, a (j-1) t * (a (j-1) t - a j t) * (h j - Φ t) := by
        rw [hJ, Finset.sum_Ico_succ_top (by omega : kap ≤ L+1), ← hI]
        have z : p t (L+1) * r t (L+1) * (h (L+1) - Φ t) = 0 := by
          simp only [hr, ite_eq_right (by omega : ¬ L+1 ≤ L), mul_zero, zero_mul]
        rw [z, add_zero]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        simp only [hp, hr, ite_eq_left (mI j hj).2]; ring
      rw [e] at c; exact c
    -- variance
    have Vb : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ al * t / kap - (Ψ t - (Φ t)^2) := by
      have d1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => al * t / kap) (al/kap) t := fun t => by
        simpa using ((hasDerivAt_id t).const_mul al).div_const (kap:ℝ)
      refine nonneg_of_deriv (fun t ht => (d1 t).hasDerivWithinAt.sub
        ((dΨ t ht).sub ((dΦ t ht).pow 2))) (by rw [Φ0, Ψ0]; simp) (fun t ht _ => ?_)
      set S := ∑ j ∈ I, a (j-1) t * (a (j-1) t - a j t) with hS
      have e : ∑ j ∈ I, a (j-1) t * (a (j-1) t - a j t) * (2 * h j + 1/(j:ℝ))
          = 2 * (∑ j ∈ I, a (j-1) t * (a (j-1) t - a j t) * (h j - Φ t)) + 2 * Φ t * S
            + ∑ j ∈ I, a (j-1) t * (a (j-1) t - a j t) * (1/(j:ℝ)) := by
        rw [hS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      have small : ∑ j ∈ I, a (j-1) t * (a (j-1) t - a j t) * (1/(j:ℝ)) ≤ 1/kap := by
        have b : ∑ j ∈ I, a (j-1) t * (a (j-1) t - a j t) * (1/(j:ℝ))
            ≤ ∑ j ∈ I, a (j-1) t * (a (j-1) t - a j t) * (1/(kap:ℝ)) := by
          refine Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (pr (j-1) t ht).1 (ppos j t ht)))
          exact one_div_le_one_div_of_le kapR (by exact_mod_cast (mI j hj).1)
        rw [← Finset.sum_mul, ← hS] at b
        exact b.trans (mul_le_of_le_one_left (by positivity) (rp1 t ht))
      have c := cov t ht
      have key : y t * (∑ j ∈ I, a (j-1) t * (a (j-1) t - a j t) * (2 * h j + 1/(j:ℝ)))
          - (2:ℕ) * Φ t ^ (2-1) * (y t * S) ≤ al/kap := by
        rw [show (2:ℕ)-1 = 1 from rfl, pow_one, e]
        have e2 : y t * (2 * (∑ j ∈ I, a (j-1) t * (a (j-1) t - a j t) * (h j - Φ t))
              + 2 * Φ t * S + ∑ j ∈ I, a (j-1) t * (a (j-1) t - a j t) * (1/(j:ℝ)))
              - ((2:ℕ):ℝ) * Φ t * (y t * S)
            = y t * (2 * (∑ j ∈ I, a (j-1) t * (a (j-1) t - a j t) * (h j - Φ t))
              + ∑ j ∈ I, a (j-1) t * (a (j-1) t - a j t) * (1/(j:ℝ))) := by
          push_cast; ring
        rw [e2, div_eq_mul_one_div al]
        refine (mul_le_mul_of_nonneg_left (show _ ≤ 1/(kap:ℝ) by linarith) (y0 t ht)).trans ?_
        exact mul_le_mul_of_nonneg_right (yle t ht) (by positivity)
      linarith
    -- mean
    refine ⟨Φ t1, ?_, fun hle => ?_⟩
    · set q := a L t1 with hq
      have q0 := (pr L t1 ht1).1
      have sub : Icc (0:ℝ) t1 ⊆ Icc 0 1 := Icc_subset_Icc le_rfl ht1.2
      have key : ∀ t ∈ Icc 0 t1, 0 ≤ Φ t - sc al t * (1 - q^2)/2 := by
        refine nonneg_of_deriv (g := fun t => y t * (∑ j ∈ I, a (j-1) t * (a (j-1) t - a j t))
            - yf al t * (1 - q^2)/2)
          (fun t ht => ((dΦ t (sub ht)).mono sub).sub
            (((sc_deriv ha ht.1).mul_const (1 - q^2)).div_const 2).hasDerivWithinAt)
          (by rw [Φ0]; simp [sc]) (fun t ht _ => ?_)
        have tI := sub ht
        have low : ∀ m, kap ≤ m → (1 - (a (m-1) t)^2)/2
            ≤ ∑ j ∈ Finset.Ico kap m, a (j-1) t * (a (j-1) t - a j t) := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => rw [a1 t]; simp
          | succ m hm ih =>
            rw [Finset.sum_Ico_succ_top hm, Nat.add_sub_cancel]
            nlinarith [sq_nonneg (a (m-1) t - a m t)]
        have l := low (L+1) (by omega)
        rw [Nat.add_sub_cancel, ← hI] at l
        have mq : a L t ≤ q := om_mono_t ha kap0 L ht.1 ht.2 ht1.2
        have sq : (a L t)^2 ≤ q^2 := pow_le_pow_left₀ (pr L t tI).1 mq 2
        have l' : (1 - q^2)/2 ≤ ∑ j ∈ I, a (j-1) t * (a (j-1) t - a j t) := by linarith
        have := mul_le_mul_of_nonneg_left l' (y0 t tI)
        change 0 ≤ y t * _ - y t * (1 - q^2)/2
        linarith
      have := key t1 ⟨ht1.1, le_rfl⟩
      change sc al t1 * (1 - q^2)/2 ≤ _
      linarith
    · change (1 - a K t1) * (Φ t1 - h K)^2 ≤ _
      have V := Vb t1 ht1
      have var : ∑ j ∈ J, p t1 j * (h j - Φ t1)^2 = Ψ t1 - (Φ t1)^2 := by
        have e : ∑ j ∈ J, p t1 j * (h j - Φ t1)^2 = ∑ j ∈ J, p t1 j * h j^2
            - 2 * Φ t1 * ∑ j ∈ J, p t1 j * h j + (Φ t1)^2 * ∑ j ∈ J, p t1 j := by
          generalize Φ t1 = m
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun j _ => by ring)
        rw [e, Ep t1 h h0, pm t1, Ep t1 (fun j => h j^2) (by rw [h0]; ring)]
        simp only [hΨ, hΦ]; ring
      have part : (1 - a K t1) * (Φ t1 - h K)^2 ≤ ∑ j ∈ J, p t1 j * (h j - Φ t1)^2 := by
        have m := mass t1 (K+1) (by omega)
        rw [Nat.add_sub_cancel] at m
        rw [← m, Finset.sum_mul]
        have sub : Finset.Ico kap (K+1) ⊆ J := by
          rw [hJ]; exact Finset.Ico_subset_Ico le_rfl (by omega)
        refine le_trans (Finset.sum_le_sum (fun j hj => ?_))
          (Finset.sum_le_sum_of_subset_of_nonneg sub
            (fun j _ _ => mul_nonneg (pnn t1 ht1 j) (sq_nonneg _)))
        rw [Finset.mem_Ico] at hj
        have jL : j ≤ L := by omega
        have ep' : p t1 j = a (j-1) t1 - a j t1 := by simp only [hp, ite_eq_left jL]
        rw [ep']
        refine mul_le_mul_of_nonneg_left ?_ (ppos j t1 ht1)
        have h1 : h j ≤ h K := hh_mono (by omega)
        have h2 : (h j - Φ t1)^2 = (Φ t1 - h j)^2 := by ring
        rw [h2]
        exact pow_le_pow_left₀ (sub_nonneg.2 hle) (by linarith) 2
      rw [var] at part
      linarith

/-- **Lemma 3.**  For large `kap` the front is past `(1-d) kap (1 + al t/2)`. -/
theorem front (ha : 0 < al) {d : ℝ} (d0 : 0 < d) (d1 : d < 1) :
    ∃ kap0 : ℕ, ∀ kap : ℕ, kap0 ≤ kap → 0 < kap ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ K : ℕ,
      (K:ℝ) ≤ (1-d) * kap * (1 + al*t/2) → 1 - d ≤ om al kap K t := by
  set E : ℝ := (1 + al/2)^2 with hE
  have E1 : 1 ≤ E := one_le_pow₀ (by linarith)
  set S : ℝ := sc al 1 with hS
  have S0 : 0 ≤ S := by
    have : 0 ≤ Real.log (1 + al*1/2) := Real.log_nonneg (by linarith)
    simp only [hS, sc]; linarith
  set M : ℕ := ⌈1 + E + 2*S*E/d⌉₊ with hM
  have Mge : 1 + E + 2*S*E/d ≤ (M:ℝ) := Nat.le_ceil _
  obtain ⟨k0, hk0⟩ := exists_nat_ge (max (2 + 2/d) (16*al/d^3))
  refine ⟨max k0 2, fun kap hk => ?_⟩
  have kap2 : 2 ≤ kap := le_trans (le_max_right _ _) hk
  have kap0 : 0 < kap := by omega
  refine ⟨kap0, fun t ht K hK => ?_⟩
  have kr : max (2 + 2/d) (16*al/d^3) ≤ (kap:ℝ) :=
    hk0.trans (by exact_mod_cast le_trans (le_max_left _ _) hk)
  have k1 : 2 + 2/d ≤ (kap:ℝ) := (le_max_left _ _).trans kr
  have k2 : 16*al/d^3 ≤ (kap:ℝ) := (le_max_right _ _).trans kr
  have kapR : (0:ℝ) < kap := by exact_mod_cast kap0
  rcases lt_or_ge K kap with c | c
  · rw [om_low c]; change 1 - d ≤ 1; linarith
  have w1 : 1 ≤ 1 + al*t/2 := by
    have := mul_nonneg ha.le ht.1; linarith
  have w0 : 0 < 1 + al*t/2 := by linarith
  have wle : 1 + al*t/2 ≤ 1 + al/2 := by
    have := mul_le_mul_of_nonneg_left ht.2 ha.le; linarith
  have wE : (1 + al*t/2)^2 ≤ E := pow_le_pow_left₀ w0.le wle 2
  have wE' : 1 + al*t/2 ≤ E := by
    refine wle.trans ?_
    rw [hE]; exact le_self_pow₀ (by linarith) two_ne_zero
  have SE : 0 ≤ 2*S*E/d := div_nonneg (mul_nonneg (mul_nonneg zero_le_two S0) (by linarith)) d0.le
  have M2 : 2 ≤ M := by
    have : (2:ℝ) ≤ M := by linarith
    exact_mod_cast this
  set L := M * kap with hL
  have KL : K ≤ L := by
    have h1 : (K:ℝ) ≤ kap * E := by
      refine hK.trans ?_
      have : (1-d) * kap ≤ kap := mul_le_of_le_one_left kapR.le (by linarith)
      exact mul_le_mul this wE' w0.le kapR.le
    have h2 : (kap:ℝ) * E ≤ (M:ℝ) * kap := by
      rw [mul_comm (M:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith) kapR.le
    have : (K:ℝ) ≤ (L:ℝ) := by rw [hL]; push_cast; exact h1.trans h2
    exact_mod_cast this
  have kL : kap ≤ L := le_trans c KL
  obtain ⟨tail, Φ, mean, var⟩ := front_est ha kap0 kL c KL ht
  set q := om al kap L t with hq
  have q0 : 0 ≤ q := ((om_props ha kap0 L).1 t ht).1
  have q1 : q ≤ 1 := ((om_props ha kap0 L).1 t ht).2.2
  -- the far tail is small
  have qE : q * ((M:ℝ) - 1) ≤ E := by
    have h1 : ((M:ℝ) - 1) * kap ≤ ((L+1-kap : ℕ):ℝ) := by
      rw [Nat.cast_sub (by omega), hL]; push_cast; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 q0
    have h3 : (kap:ℝ) * ((1 + al*t/2)^2 - 1) ≤ kap * E :=
      mul_le_mul_of_nonneg_left (by linarith) kapR.le
    have h4 : (q * ((M:ℝ) - 1)) * kap ≤ E * kap := by
      have e1 : (q * ((M:ℝ) - 1)) * kap = ((M:ℝ) - 1) * kap * q := by ring
      have e2 : E * (kap:ℝ) = kap * E := by ring
      linarith
    exact le_of_mul_le_mul_right h4 kapR
  have qd : S * q ≤ d/2 := by
    have h1 : 2*S*E/d ≤ (M:ℝ) - 1 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 q0
    have h3 : q * (2*S*E/d) ≤ E := h2.trans qE
    have h4 : (S * q) * (2 * E) ≤ (d/2) * (2*E) := by
      have e : q * (2*S*E/d) = (S*q) * (2*E) / d := by ring
      rw [e, div_le_iff₀ d0] at h3
      linarith
    exact le_of_mul_le_mul_right h4 (by linarith)
  have st : sc al t ≤ S := by
    have := Real.log_le_log w0 (show 1 + al*t/2 ≤ 1 + al*1/2 by linarith)
    simp only [hS, sc]; linarith
  have s0 : 0 ≤ sc al t := by
    have := Real.log_nonneg w1
    simp only [sc]; linarith
  have Φlow : sc al t/2 - d/4 ≤ Φ := by
    have h1 : q^2 ≤ q := by
      rw [sq]; exact mul_le_of_le_one_left q0 q1
    have h2 : sc al t * q^2 ≤ S * q := mul_le_mul st h1 (sq_nonneg _) S0
    have e : sc al t * (1 - q^2)/2 = sc al t/2 - sc al t * q^2/2 := by ring
    linarith
  have hK' : hh kap K ≤ sc al t/2 - d/2 := by
    have l := hh_le kap2 c
    have kr' : (kap:ℝ) ≤ K := by exact_mod_cast c
    have two : (2:ℝ) ≤ kap := by exact_mod_cast kap2
    have a0 : (0:ℝ) < (K:ℝ) - 1 := by linarith
    have b0 : (0:ℝ) < (kap:ℝ) - 1 := by linarith
    have u0 : (0:ℝ) < (kap:ℝ)/((kap:ℝ)-1) := div_pos kapR b0
    have d0' : 0 < 1 - d := by linarith
    have le : ((K:ℝ)-1)/((kap:ℝ)-1) ≤ (1-d) * (1 + al*t/2) * ((kap:ℝ)/((kap:ℝ)-1)) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right b0]
      have e : (1-d) * (1 + al*t/2) * (kap:ℝ) = (1-d) * kap * (1 + al*t/2) := by ring
      linarith
    have l2 := Real.log_le_log (div_pos a0 b0) le
    rw [Real.log_mul (mul_pos d0' w0).ne' u0.ne', Real.log_mul d0'.ne' w0.ne'] at l2
    have l3 : Real.log (1-d) ≤ -d := by
      have := Real.log_le_sub_one_of_pos d0'; linarith
    have l4 : Real.log ((kap:ℝ)/((kap:ℝ)-1)) ≤ d/2 := by
      have h1 := Real.log_le_sub_one_of_pos u0
      have h2 : (kap:ℝ)/((kap:ℝ)-1) - 1 = 1/((kap:ℝ)-1) := by
        have := b0.ne'; field_simp; ring
      have h3 : 1/((kap:ℝ)-1) ≤ d/2 := by
        rw [div_le_iff₀ b0]
        have h4 : 2/d ≤ (kap:ℝ) - 1 := by linarith
        rw [div_le_iff₀ d0] at h4
        linarith
      linarith
    simp only [sc]; linarith
  have gap : d/4 ≤ Φ - hh kap K := by linarith
  have v := var (by linarith)
  have om1 : om al kap K t ≤ 1 := ((om_props ha kap0 K).1 t ht).2.2
  have h1 : (1 - om al kap K t) * (d/4)^2 ≤ al * t / kap :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) gap 2)
      (by linarith)) v
  have h2 : al * t / kap ≤ d * (d/4)^2 := by
    rw [div_le_iff₀ kapR]
    have h3 := (div_le_iff₀ (pow_pos d0 3)).1 k2
    have h4 := mul_le_of_le_one_right ha.le ht.2
    have e : d * (d/4)^2 * (kap:ℝ) = (kap:ℝ) * d^3 / 16 := by ring
    linarith
  have := le_of_mul_le_mul_right (h1.trans h2) (pow_pos (by linarith : (0:ℝ) < d/4) 2)
  linarith

end Front

/-! ## Game B -/

variable {N : ℕ} {al th0 th1 : ℝ} {g : ℝ → ℝ}

/-- **Game B**: `G(0,n) = al - g n`, `G(1,n) = al`, `n` the share of the others in state 1. -/
noncomputable def GexB (g : ℝ → ℝ) (al : ℝ) (i : Fin N) (x : Cfg N) : ℝ :=
  if x i = true then al else al - g ((others x i : ℝ)/((N-1 : ℕ) : ℝ))

lemma GexB_eq (g : ℝ → ℝ) (al : ℝ) (i : Fin N) :
    GexB g al i = cost (fun k => al - g ((k:ℝ)/((N-1 : ℕ):ℝ))) (fun _ => al) i := rfl

/-- Both games have `G(1,.) - G(0,.) = g`: the same mean field game and the same potential. -/
theorem same_difference (g : ℝ → ℝ) (al : ℝ) (i : Fin N) (x y : Cfg N) (hx : x i = true)
    (hy : y i = false) (h : others x i = others y i) :
    GexB g al i x - GexB g al i y = Gex g i x - Gex g i y ∧
      Gex g i x - Gex g i y = g ((others x i : ℝ)/((N-1 : ℕ) : ℝ)) := by
  unfold GexB Gex
  rw [h]
  simp [hx, hy]

/-- `V, W` solve the triangular system of game B for `n` other players (Lemma 1). -/
def LvB (al : ℝ) (g : ℝ → ℝ) (n : ℕ) (V W : ℕ → ℝ → ℝ) : Prop :=
  ∀ k : ℕ, Lvl al 1 (1 - g ((k:ℝ)/(n:ℝ))/al) k (V (k-1)) (W (k-1)) (V k) (W k)

lemma D_nn (D : Data al 1 th0 th1 g) (m : ℝ) : 0 ≤ g m := by
  have h := D.anti (le_max_left m th1)
  rwa [D.high _ (le_max_right _ _)] at h

lemma D_le (D : Data al 1 th0 th1 g) {m : ℝ} (m0 : 0 ≤ m) : g m ≤ al := by
  have h := D.anti m0
  rwa [D.low 0 D.th00.le] at h

/-- **Lemma 1** for every `n`. -/
lemma lvB_exists (D : Data al 1 th0 th1 g) (n : ℕ) : ∃ V W, LvB al g n V W := by
  have al0 := D.al0
  refine levels al 1 al0 zero_le_one (fun k => 1 - g ((k:ℝ)/(n:ℝ))/al) ?_ ?_ ?_
  · intro i j ij
    have : (i:ℝ)/(n:ℝ) ≤ (j:ℝ)/(n:ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast ij) (Nat.cast_nonneg _)
    have := div_le_div_of_nonneg_right (D.anti this) al0.le
    linarith
  · show 1 - g (((0:ℕ):ℝ)/(n:ℝ))/al = 0
    rw [Nat.cast_zero, zero_div, D.low 0 D.th00.le, div_self al0.ne', sub_self]
  · intro k
    have := div_nonneg (D_nn D ((k:ℝ)/(n:ℝ))) al0.le
    linarith

lemma symB (D : Data al 1 th0 th1 g) {n : ℕ} {V W : ℕ → ℝ → ℝ} (h : LvB al g n V W) :
    Sym 1 n (fun k => al - g ((k:ℝ)/(n:ℝ))) (fun _ => al) V W := by
  have al0 := D.al0
  refine ⟨fun k _ => (h k).cV, fun k _ => (h k).cW, fun k _ => ?_, fun k _ => (h k).W0,
    fun k _ t ht => (h k).dV t ht, fun k _ t ht => (h k).dW t ht, fun k _ t ht => (h k).Z0 t ht⟩
  rw [(h k).V0]; field_simp

/-- **Lemma 2 and Lemma 3 together**: `Z_k >= y om_k`. -/
lemma Z_front (D : Data al 1 th0 th1 g) {n kap : ℕ} {V W : ℕ → ℝ → ℝ} (h : LvB al g n V W)
    (kap0 : 0 < kap) (low : ∀ k, k < kap → (k:ℝ)/(n:ℝ) ≤ th0) :
    ∀ k, ∀ t ∈ Icc (0:ℝ) 1, yf al t * om al kap k t ≤ W k t - V k t := by
  have al0 := D.al0
  set w : ℕ → ℝ → ℝ := fun k t => 1 - V k t/al with hw
  have z0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have dw : ∀ k, ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (w k)
      ((k:ℝ) * (W (k-1) t - V (k-1) t) * (w (k-1) t - w k t)) (Icc 0 1) t := by
    intro k t ht
    refine ((((h k).dV t ht).div_const al).const_sub 1).congr_deriv ?_
    simp only [hw]; field_simp; ring
  have w0 : ∀ k, w k 0 = g ((k:ℝ)/(n:ℝ))/al := by
    intro k
    simp only [hw, (h k).V0]
    field_simp; ring
  have main : ∀ k, ∀ t ∈ Icc (0:ℝ) 1, om al kap k t ≤ w k t := by
    intro k
    induction k with
    | zero =>
      intro t ht
      have c : w 0 t = w 0 0 := by
        have d : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (w 0) 0 (Icc 0 1) t := fun t ht => by
          simpa using dw 0 t ht
        have := integral_of_deriv d continuousOn_const ht
        simpa using this
      rw [c, w0, Nat.cast_zero, zero_div, D.low 0 D.th00.le, div_self al0.ne',
        om_low (al := al) kap0]
    | succ k ih =>
      have dk := dw (k+1)
      simp only [Nat.add_sub_cancel] at dk
      have Vm : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ w k t - w (k+1) t := by
        intro t ht
        have h1 := (h (k+1)).D0 t ht
        simp only [Nat.add_sub_cancel] at h1
        have e : w k t - w (k+1) t = (V (k+1) t - V k t)/al := by simp only [hw]; ring
        rw [e]; exact div_nonneg h1 al0.le
      have Zk : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ W k t - V k t := fun t ht => (h k).Z0 t ht
      by_cases c : k+1 < kap
      · have s : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ w (k+1) t - 1 := by
          refine nonneg_of_deriv (fun t ht => (dk t ht).sub_const 1) ?_ (fun t ht _ => ?_)
          · rw [w0, D.low _ (low _ c), div_self al0.ne', sub_self]
          · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Zk t ht)) (Vm t ht)
        intro t ht
        rw [om_low c]
        change (1:ℝ) ≤ w (k+1) t
        linarith [s t ht]
      have hc : kap ≤ k+1 := not_lt.1 c
      have dom := fun t => om_high_deriv al0 kap0 hc t
      simp only [Nat.add_sub_cancel] at dom
      have s : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ w (k+1) t - om al kap (k+1) t := by
        refine nonneg_of_deriv (fun t ht => (dk t ht).sub (dom t).hasDerivWithinAt) ?_
          (fun t ht neg => ?_)
        · rw [w0, om_high_zero al0 hc (Nat.succ_pos _), sub_zero]
          exact div_nonneg (D_nn D _) al0.le
        have y0 := (yf_pos al0 ht.1).le
        have z : yf al t * w k t ≤ W k t - V k t := by
          have h1 := (h k).h0 t ht
          have e : (W k t - V k t)/yf al t + V k t/al - 1 = (W k t - V k t)/yf al t - w k t := by
            simp only [hw]; ring
          rw [e, sub_nonneg, le_div_iff₀ (yf_pos al0 ht.1)] at h1
          linarith
        have P := (om_props al0 kap0 k).1 t ht
        have ab : om al kap k t ≤ w k t := ih t ht
        have wk := Vm t ht
        have k0 : (0:ℝ) ≤ ((k+1:ℕ):ℝ) := Nat.cast_nonneg _
        have h1 : ((k+1:ℕ):ℝ) * (yf al t * w k t) * (w k t - w (k+1) t)
            ≤ ((k+1:ℕ):ℝ) * (W k t - V k t) * (w k t - w (k+1) t) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z k0) wk
        have e : ((k+1:ℕ):ℝ) * (yf al t * w k t) * (w k t - w (k+1) t)
            - yc al t * ((k+1:ℕ):ℝ) * om al kap k t * (om al kap k t - om al kap (k+1) t)
            = ((k+1:ℕ):ℝ) * yf al t * ((w k t - om al kap k t)
                * (w k t + om al kap k t - w (k+1) t)
              + om al kap k t * -(w (k+1) t - om al kap (k+1) t)) := by
          rw [yc_id ht]; ring
        have pos : 0 ≤ ((k+1:ℕ):ℝ) * yf al t * ((w k t - om al kap k t)
              * (w k t + om al kap k t - w (k+1) t)
            + om al kap k t * -(w (k+1) t - om al kap (k+1) t)) := by
          refine mul_nonneg (mul_nonneg k0 y0) (add_nonneg (mul_nonneg (by linarith) ?_)
            (mul_nonneg P.1 (by linarith)))
          have := P.1
          linarith
        linarith
      intro t ht; linarith [s t ht]
  intro k t ht
  have h1 := (h k).h0 t ht
  have e : (W k t - V k t)/yf al t + V k t/al - 1 = (W k t - V k t)/yf al t - w k t := by
    simp only [hw]; ring
  rw [e, sub_nonneg, le_div_iff₀ (yf_pos al0 ht.1)] at h1
  have := mul_le_mul_of_nonneg_left (main k t ht) (yf_pos al0 ht.1).le
  linarith

/-! ### The share in game B -/

/-- The limit share of game B: `((1 + al (1-t)/2)/(1 + al/2))^2`, times `n0`. -/
noncomputable def qB (al t : ℝ) : ℝ := ((1 + al*(1-t)/2)/(1 + al/2))^2

lemma qB_deriv (al0 : 0 < al) {t : ℝ} (ht : t ≤ 1) :
    HasDerivAt (qB al) (-(yf al (1-t) * qB al t)) t := by
  have u0 : 0 < 1 + al*(1-t)/2 := by
    have := mul_nonneg al0.le (sub_nonneg.2 ht); linarith
  have w0 : (1 + al/2) ≠ 0 := by positivity
  have d : HasDerivAt (fun t => (1 + al*(1-t)/2)/(1 + al/2)) (-(al/2)/(1 + al/2)) t := by
    have := ((((hasDerivAt_id t).const_sub 1).const_mul al).div_const 2).const_add 1
    refine (this.div_const (1 + al/2)).congr_deriv ?_
    ring
  refine (d.pow 2).congr_deriv ?_
  unfold yf qB
  have := u0.ne'
  generalize 1 + al*(1-t)/2 = u at this ⊢
  generalize 1 + al/2 = v at w0 ⊢
  rw [show (2:ℕ)-1 = 1 from rfl]
  push_cast
  field_simp

section Share
variable {a : Fin N → ℝ → Cfg N → ℝ} (ha : ∀ i, Adm (a i))
  (ac : ∀ i y, Continuous (fun t => a i t y)) {x0 : Cfg N} {p : ℝ → Cfg N → ℝ}
  (hp : IsLaw 1 a x0 p) (Z : ℕ → ℝ → ℝ)
  (rate : ∀ j, ∀ t ∈ Icc (0:ℝ) 1, ∀ y, a j t y = if y j = true then Z (others y j) (1-t) else 0)

include ha ac hp rate

/-- **Both one-sided second moments are `O(N)`.**  `lam` is the exponent of the upper comparison
curve, `gam * N` its distance below the front. -/
theorem moments (al0 : 0 < al) (del gam : ℝ) (del0 : 0 < del) (delh : del ≤ 1/2) (gam0 : 0 < gam)
    (Zlo : ∀ k ≤ N - 1, ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ Z k (1-t))
    (Zhi : ∀ k ≤ N - 1, ∀ t ∈ Icc (0:ℝ) 1, Z k (1-t) ≤ yf al (1-t))
    (b : ℝ → ℝ) (Zwin : ∀ k ≤ N - 1, ∀ t ∈ Icc (0:ℝ) 1, (k:ℝ) ≤ b t →
      (1-del) * yf al (1-t) ≤ Z k (1-t))
    (room : ∀ t ∈ Icc (0:ℝ) 1, (ones x0 : ℝ) * qB al t ^ (1-del) + gam * N ≤ b t + 1) :
    ∀ t ∈ Icc (0:ℝ) 1,
      (∑ y, p t y * (max ((ones y:ℝ) - ones x0 * qB al t ^ (1-del)) 0)^2
        ≤ gam * N * Real.exp (2*al/gam)) ∧
      (∑ y, p t y * (max ((ones x0 : ℝ) * qB al t - (ones y:ℝ)) 0)^2 ≤ al * N) := by
  have nn := law_nonneg ha ac hp
  have sm := law_sum ac hp
  have sup := support ha ac hp Z rate Zlo
  set M0 : ℕ := ones x0 with hM0
  have M0N : (M0:ℝ) ≤ N := by exact_mod_cast ones_le x0
  have N0 : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have M00 : (0:ℝ) ≤ M0 := Nat.cast_nonneg _
  set q : ℝ → ℝ := qB al with hq
  have w0 : (0:ℝ) < 1 + al/2 := by positivity
  have qpos : ∀ t ∈ Icc (0:ℝ) 1, 0 < q t ∧ q t ≤ 1 := by
    intro t ht
    have u0 : 0 < 1 + al*(1-t)/2 := by
      have := mul_nonneg al0.le (sub_nonneg.2 ht.2); linarith
    have ule : 1 + al*(1-t)/2 ≤ 1 + al/2 := by
      have := mul_le_mul_of_nonneg_left (show 1 - t ≤ 1 by linarith [ht.1]) al0.le; linarith
    exact ⟨pow_pos (div_pos u0 w0) 2, pow_le_one₀ (div_pos u0 w0).le ((div_le_one w0).2 ule)⟩
  have q0 : q 0 = 1 := by
    simp only [hq, qB, sub_zero, mul_one]
    rw [div_self w0.ne', one_pow]
  have yy : ∀ t ∈ Icc (0:ℝ) 1, 0 < yf al (1-t) ∧ yf al (1-t) ≤ al := fun t ht =>
    ⟨yf_pos al0 (sub_nonneg.2 ht.2), yf_le al0 (sub_nonneg.2 ht.2)⟩
  set be : ℝ → ℝ := fun t => M0 * q t ^ (1-del) with hbe
  have br : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ be t ∧ be t ≤ N := by
    intro t ht
    have h1 := Real.rpow_le_one (qpos t ht).1.le (qpos t ht).2 (show 0 ≤ 1-del by linarith)
    exact ⟨mul_nonneg M00 (Real.rpow_nonneg (qpos t ht).1.le _),
      (mul_le_of_le_one_right M00 h1).trans M0N⟩
  have dbe : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt be (-((1-del) * yf al (1-t) * be t))
      (Icc 0 1) t := by
    intro t ht
    have qt := (qpos t ht).1
    have d := ((qB_deriv al0 ht.2).rpow_const (p := 1-del) (Or.inl qt.ne')).const_mul (M0:ℝ)
    refine d.hasDerivWithinAt.congr_deriv ?_
    have e : q t ^ (1-del-1) * q t = q t ^ (1-del) := by
      rw [Real.rpow_sub_one qt.ne', div_mul_cancel₀ _ qt.ne']
    simp only [hbe]
    rw [← e]; ring
  have cast : ∀ y : Cfg N, 0 < ones y → ((ones y - 1 : ℕ) : ℝ) = (ones y : ℝ) - 1 := fun y h => by
    rw [Nat.cast_sub h, Nat.cast_one]
  intro t1 ht1
  constructor
  · set G : ℝ → ℕ → ℝ := fun t m => (max ((m:ℝ) - be t) 0)^2 with hG
    have dG : ∀ (m : ℕ), ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun t => G t m)
        (2 * max ((m:ℝ) - be t) 0 * ((1-del) * yf al (1-t) * be t)) (Icc 0 1) t := by
      intro m t ht
      have inner := (dbe t ht).const_sub (m:ℝ)
      rw [neg_neg] at inner
      exact (dpos _).comp_hasDerivWithinAt t inner
    set C : ℝ := 2*al/gam with hC
    have C0 : 0 < C := div_pos (by linarith) gam0
    set E : ℝ → ℝ := fun t => ∑ y, p t y * G t (ones y) with hE
    have dE := fun t (ht : t ∈ Icc (0:ℝ) 1) =>
      E_deriv ac hp Z rate G
        (fun t m => 2 * max ((m:ℝ) - be t) 0 * ((1-del) * yf al (1-t) * be t)) dG ht
    have gen : ∀ t ∈ Icc (0:ℝ) 1, ∀ y : Cfg N, p t y *
        (2 * max ((ones y:ℝ) - be t) 0 * ((1-del) * yf al (1-t) * be t)
          + (ones y : ℝ) * Z (ones y - 1) (1-t) * (G t (ones y - 1) - G t (ones y)))
        ≤ p t y * (2 * al * N + C * G t (ones y)) := by
      intro t ht y
      rcases lt_or_ge M0 (ones y) with c | c
      · rw [sup t ht y c, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ (nn t ht y)
      set m := ones y with hm
      have hk : m - 1 ≤ N - 1 := Nat.sub_le_sub_right (ones_le y) 1
      have mN : (m:ℝ) ≤ N := by exact_mod_cast ones_le y
      obtain ⟨y0, yal⟩ := yy t ht
      obtain ⟨b0, bN⟩ := br t ht
      have CG : 0 ≤ C * G t m := mul_nonneg C0.le (sq_nonneg _)
      have alN : 0 ≤ al * (N:ℝ) := mul_nonneg al0.le N0
      set v := (1-del) * yf al (1-t) with hv
      have v0 : 0 ≤ v := mul_nonneg (by linarith) y0.le
      have val : v ≤ al := (mul_le_of_le_one_left y0.le (by linarith)).trans yal
      rcases le_or_gt (m:ℝ) (be t) with c1 | c1
      · have a1 : max ((m:ℝ) - be t) 0 = 0 := max_eq_right (by linarith)
        have h1 : (m:ℝ) * Z (m-1) (1-t) * (G t (m-1) - G t m) ≤ 0 := by
          refine mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (Nat.cast_nonneg _) (Zlo _ hk t ht)) (sub_nonpos.2 ?_)
          have le : ((m-1 : ℕ):ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
          simp only [hG]
          exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) 2
        rw [a1, mul_zero, zero_mul, zero_add]
        linarith
      have mpos : 0 < m := by
        have : (0:ℝ) < m := lt_of_le_of_lt b0 c1
        exact_mod_cast this
      have cm := cast y mpos
      rw [← hm] at cm
      have dec : G t (m-1) - G t m ≤ 0 := by
        simp only [hG, cm, sub_nonpos]
        exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) 2
      set x := (m:ℝ) - be t with hx
      have x0' : 0 < x := by rw [hx]; linarith
      have a1 : max x 0 = x := max_eq_left x0'.le
      rcases le_or_gt (((m-1 : ℕ)):ℝ) (b t) with c2 | c2
      · have low : (m:ℝ) * Z (m-1) (1-t) * (G t (m-1) - G t m)
            ≤ (m:ℝ) * v * (G t (m-1) - G t m) :=
          mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left (Zwin _ hk t ht c2)
            (Nat.cast_nonneg _)) dec
        refine le_trans (add_le_add le_rfl low) ?_
        have G1 : G t m = x^2 := by simp only [hG, ← hx, a1]
        have G2 : G t (m-1) = (max (x-1) 0)^2 := by
          simp only [hG, cm]; congr 2; rw [hx]; ring
        rw [a1, G2, G1]
        have key : 2 * x * (v * be t) + (m:ℝ) * v * ((max (x-1) 0)^2 - x^2) ≤ 2 * al * N := by
          rcases le_or_gt 1 x with c3 | c3
          · rw [max_eq_left (by linarith)]
            have e : 2 * x * (v * be t) + (m:ℝ) * v * ((x-1)^2 - x^2)
                = v * (m:ℝ) - v * (2 * x^2) := by rw [hx]; ring
            rw [e]
            have h1 : v * (m:ℝ) ≤ al * N := mul_le_mul val mN (Nat.cast_nonneg _) al0.le
            have h2 : 0 ≤ v * (2 * x^2) := mul_nonneg v0 (mul_nonneg zero_le_two (sq_nonneg _))
            linarith
          · rw [max_eq_right (by linarith)]
            have h1 : v * be t ≤ al * N := mul_le_mul val bN b0 al0.le
            have h2 : x * (v * be t) ≤ 1 * (al * N) :=
              mul_le_mul c3.le h1 (mul_nonneg v0 b0) zero_le_one
            have h3 : 0 ≤ (m:ℝ) * v * x^2 :=
              mul_nonneg (mul_nonneg (Nat.cast_nonneg _) v0) (sq_nonneg _)
            have e : (m:ℝ) * v * ((0:ℝ)^2 - x^2) = -((m:ℝ) * v * x^2) := by ring
            linarith
        have CG' : 0 ≤ C * x^2 := mul_nonneg C0.le (sq_nonneg _)
        linarith
      · have h1 : (m:ℝ) * Z (m-1) (1-t) * (G t (m-1) - G t m) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg _) (Zlo _ hk t ht)) dec
        have far : gam * N ≤ x := by
          have := room t ht
          rw [cm] at c2
          change be t + gam * N ≤ b t + 1 at this
          rw [hx]; linarith
        have G1 : G t m = x^2 := by simp only [hG, ← hx, a1]
        rw [a1, G1]
        have h2 : 2 * x * (v * be t) ≤ 2 * x * (al * N) :=
          mul_le_mul_of_nonneg_left (mul_le_mul val bN b0 al0.le) (by linarith)
        have h3 : 2 * x * (al * N) ≤ C * x^2 := by
          have e : C * x^2 = 2 * al * x * x / gam := by rw [hC]; ring
          rw [e, le_div_iff₀ gam0]
          have := mul_le_mul_of_nonneg_left far (show 0 ≤ 2 * al * x by positivity)
          linarith
        rw [G1] at h1
        linarith
    have E00 : E 0 = 0 := by
      have i : E 0 = G 0 M0 := by
        simp [hE, law_init ac hp _ zero_le_one, hM0]
      rw [i]
      simp [hG, hbe, q0]
    have bound : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ (2*al*N/C) * (Real.exp (C*t) - 1) - E t := by
      have d1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (2*al*N/C) * (Real.exp (C*t) - 1))
          ((2*al*N/C) * (Real.exp (C*t) * C)) t := fun t => by
        have := ((hasDerivAt_id t).const_mul C).exp
        rw [mul_one] at this
        exact (this.sub_const 1).const_mul _
      refine nonneg_of_lin C (fun t ht => (d1 t).hasDerivWithinAt.sub (dE t ht))
        (by rw [E00]; simp) (fun t ht _ => ?_)
      have h1 := Finset.sum_le_sum (s := Finset.univ) (fun y (_ : y ∈ Finset.univ) => gen t ht y)
      have e : ∑ y, p t y * (2 * al * N + C * G t (ones y)) = 2 * al * N + C * E t := by
        simp only [mul_add]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, sm t ht, one_mul, hE, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl (fun y _ => by ring)
      rw [e] at h1
      have h2 : (2*al*N/C) * (Real.exp (C*t) * C) = C * ((2*al*N/C) * (Real.exp (C*t) - 1))
          + 2*al*N := by
        have := C0.ne'; field_simp; ring
      linarith
    have h1 := bound t1 ht1
    have h2 : (2*al*N/C) = gam * N := by
      rw [hC]; have := gam0.ne'; have := al0.ne'; field_simp
    rw [h2] at h1
    have h3 : gam * N * (Real.exp (C*t1) - 1) ≤ gam * N * Real.exp C := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg gam0.le N0)
      have : Real.exp (C*t1) ≤ Real.exp C :=
        Real.exp_le_exp.2 (mul_le_of_le_one_right C0.le ht1.2)
      linarith
    change E t1 ≤ _
    linarith
  · set mu : ℝ → ℝ := fun t => M0 * q t with hmu
    set G : ℝ → ℕ → ℝ := fun t m => (max (mu t - (m:ℝ)) 0)^2 with hG
    have dmu : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt mu (-(yf al (1-t) * mu t)) (Icc 0 1) t := by
      intro t ht
      refine ((qB_deriv al0 ht.2).const_mul (M0:ℝ)).hasDerivWithinAt.congr_deriv ?_
      simp only [hmu, hq]; ring
    have dG : ∀ (m : ℕ), ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun t => G t m)
        (2 * max (mu t - (m:ℝ)) 0 * (-(yf al (1-t) * mu t))) (Icc 0 1) t := by
      intro m t ht
      exact (dpos _).comp_hasDerivWithinAt t ((dmu t ht).sub_const (m:ℝ))
    set E : ℝ → ℝ := fun t => ∑ y, p t y * G t (ones y) with hE
    have dE := fun t (ht : t ∈ Icc (0:ℝ) 1) =>
      E_deriv ac hp Z rate G
        (fun t m => 2 * max (mu t - (m:ℝ)) 0 * (-(yf al (1-t) * mu t))) dG ht
    have gen : ∀ t ∈ Icc (0:ℝ) 1, ∀ y : Cfg N, p t y *
        (2 * max (mu t - (ones y:ℝ)) 0 * (-(yf al (1-t) * mu t))
          + (ones y : ℝ) * Z (ones y - 1) (1-t) * (G t (ones y - 1) - G t (ones y)))
        ≤ p t y * (al * N) := by
      intro t ht y
      refine mul_le_mul_of_nonneg_left ?_ (nn t ht y)
      set m := ones y with hm
      have hk : m - 1 ≤ N - 1 := Nat.sub_le_sub_right (ones_le y) 1
      have mN : (m:ℝ) ≤ N := by exact_mod_cast ones_le y
      obtain ⟨y0, yal⟩ := yy t ht
      have mu0 : 0 ≤ mu t := mul_nonneg M00 (qpos t ht).1.le
      have alN : 0 ≤ al * (N:ℝ) := mul_nonneg al0.le N0
      rcases Nat.eq_zero_or_pos m with m0 | mpos
      · rw [m0]
        simp only [Nat.cast_zero, zero_mul, add_zero]
        have : 0 ≤ 2 * max (mu t - 0) 0 * (yf al (1-t) * mu t) :=
          mul_nonneg (mul_nonneg zero_le_two (le_max_right _ _)) (mul_nonneg y0.le mu0)
        linarith
      have cm := cast y mpos
      rw [← hm] at cm
      have inc : 0 ≤ G t (m-1) - G t m := by
        simp only [hG, cm, sub_nonneg]
        exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) 2
      have hi : (m:ℝ) * Z (m-1) (1-t) * (G t (m-1) - G t m)
          ≤ (m:ℝ) * yf al (1-t) * (G t (m-1) - G t m) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Zhi _ hk t ht)
          (Nat.cast_nonneg _)) inc
      refine le_trans (add_le_add le_rfl hi) ?_
      set x := mu t - (m:ℝ) with hx
      have G1 : G t m = (max x 0)^2 := rfl
      have G2 : G t (m-1) = (max (x+1) 0)^2 := by
        simp only [hG, cm]; congr 2; rw [hx]; ring
      rw [G1, G2]
      have ym : yf al (1-t) * (m:ℝ) ≤ al * N := mul_le_mul yal mN (Nat.cast_nonneg _) al0.le
      have ym0 : 0 ≤ yf al (1-t) * (m:ℝ) := mul_nonneg y0.le (Nat.cast_nonneg _)
      rcases le_or_gt 0 x with c1 | c1
      · rw [max_eq_left c1, max_eq_left (by linarith)]
        have e : 2 * x * (-(yf al (1-t) * mu t)) + (m:ℝ) * yf al (1-t) * ((x+1)^2 - x^2)
            = yf al (1-t) * (m:ℝ) - yf al (1-t) * (2 * x^2) := by rw [hx]; ring
        rw [e]
        have : 0 ≤ yf al (1-t) * (2 * x^2) :=
          mul_nonneg y0.le (mul_nonneg zero_le_two (sq_nonneg _))
        linarith
      · rw [max_eq_right c1.le]
        have h1 : (max (x+1) 0)^2 ≤ 1 :=
          pow_le_one₀ (le_max_right _ _) (max_le (by linarith) zero_le_one)
        have h2 := mul_le_mul_of_nonneg_left h1 ym0
        have e : (m:ℝ) * yf al (1-t) * ((max (x+1) 0)^2 - (0:ℝ)^2)
            = yf al (1-t) * (m:ℝ) * (max (x+1) 0)^2 := by ring
        linarith
    have E00 : E 0 = 0 := by
      have i : E 0 = G 0 M0 := by
        simp [hE, law_init ac hp _ zero_le_one, hM0]
      rw [i]
      simp [hG, hmu, q0]
    have bound : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ al * N * t - E t := by
      have d1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => al * N * t) (al * N) t := fun t => by
        simpa using (hasDerivAt_id t).const_mul (al * N)
      refine nonneg_of_deriv (fun t ht => (d1 t).hasDerivWithinAt.sub (dE t ht))
        (by rw [E00]; simp) (fun t ht _ => ?_)
      rw [sub_nonneg]
      refine (Finset.sum_le_sum (fun y _ => gen t ht y)).trans ?_
      rw [← Finset.sum_mul, sm t ht, one_mul]
    have h1 := bound t1 ht1
    have h2 := mul_le_of_le_one_right (mul_nonneg al0.le N0) ht1.2
    change E t1 ≤ _
    linarith

end Share

/-! ### The finite games of B -/

/-- **Game B for `N` large**: equilibrium, uniqueness, and convergence of the share to
`n0 ((1 + al(1-t)/2)/(1 + al/2))^2`. -/
theorem gameB (D : Data al 1 th0 th1 g) {n0 : ℝ} (hn0 : 0 ≤ n0) (up : n0 < th0 * (1 + al/2)) :
    (∀ N : ℕ, ∃ bstar : Fin N → ℝ → Cfg N → ℝ,
      IsMPE 1 (GexB g al) bstar ∧
      ∀ a, IsMPE 1 (GexB g al) a → ∀ i x,
        ∀ᵐ t ∂(volume.restrict (Icc 0 1)), a i t x = bstar i t x) ∧
    ∀ eps : ℝ, 0 < eps → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ x0 : Cfg N,
      |(ones x0 : ℝ)/N - n0| ≤ min (eps/2) ((th0 * (1 + al/2) - n0)/2) →
      ∀ a, IsMPE 1 (GexB g al) a → (∃ p, IsLaw 1 a x0 p) ∧ ∀ p, IsLaw 1 a x0 p →
        ∀ t ∈ Icc (0:ℝ) 1, (∀ y, 0 ≤ p t y) ∧ ∑ y, p t y = 1 ∧
          ∑ y ∈ Finset.univ.filter (fun y => eps < |(ones y : ℝ)/N - n0 * qB al t|), p t y
            < eps := by
  have al0 := D.al0
  have fin : ∀ N : ℕ, ∃ V W : ℕ → ℝ → ℝ, LvB al g (N-1) V W ∧
      IsMPE 1 (GexB (N := N) g al) (eqA 1 V W) ∧
      ∀ a : Fin N → ℝ → Cfg N → ℝ, IsMPE 1 (GexB g al) a → ∀ i x,
        ∀ᵐ t ∂(volume.restrict (Icc 0 1)), a i t x = eqA 1 V W i t x := by
    intro N
    obtain ⟨V, W, h⟩ := lvB_exists D (N-1)
    have s := symB D h
    have e : (fun i : Fin N => cost (fun k => al - g ((k:ℝ)/((N-1 : ℕ):ℝ))) (fun _ => al) i)
        = GexB g al := funext (fun i => (GexB_eq g al i).symm)
    have m := sym_mpe (N := N) zero_le_one s
    rw [e] at m
    refine ⟨V, W, h, m, fun a ha i x => ?_⟩
    rw [← e] at ha
    exact sym_unique zero_le_one s ha i x
  refine ⟨fun N => ?_, fun eps eps0 => ?_⟩
  · obtain ⟨V, W, _, m, u⟩ := fin N
    exact ⟨_, m, u⟩
  have w0 : (0:ℝ) < 1 + al/2 := by positivity
  set n1 : ℝ := (th0 * (1 + al/2) + n0)/2 with hn1
  set rho : ℝ := n1/(1 + al/2) with hrho
  have th00 := D.th00
  have n10 : 0 ≤ n1 := by
    have := mul_pos th00 w0; rw [hn1]; linarith
  have rho0 : 0 ≤ rho := div_nonneg n10 w0.le
  have rholt : rho < th0 := by
    rw [hrho, div_lt_iff₀ w0, hn1]; linarith
  set gam : ℝ := (th0 - rho)/2 with hgam
  have gam0 : 0 < gam := by rw [hgam]; linarith
  -- the exponent `del`
  have small : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d < 1/2 ∧ d < (th0 - rho)/(4*th0) ∧
      (1 + al/2) ^ (2*d) - 1 < eps/4 := by
    have h1 : ∀ᶠ d : ℝ in 𝓝 0, d < 1/2 := Iio_mem_nhds (by norm_num)
    have h2 : ∀ᶠ d : ℝ in 𝓝 0, d < (th0 - rho)/(4*th0) :=
      Iio_mem_nhds (div_pos (by linarith) (by linarith))
    have c : Continuous (fun d : ℝ => (1 + al/2) ^ (2*d) - 1) :=
      ((Real.continuous_const_rpow w0.ne').comp (continuous_const.mul continuous_id)).sub
        continuous_const
    have h3 : ∀ᶠ d : ℝ in 𝓝 0, (1 + al/2) ^ (2*d) - 1 < eps/4 := by
      refine c.continuousAt.eventually_lt_const ?_
      show (1 + al/2) ^ (2*(0:ℝ)) - 1 < eps/4
      rw [mul_zero, Real.rpow_zero, sub_self]; linarith
    refine eventually_mem_nhdsWithin.mp (Eventually.of_forall (fun _ h => h)) |>.and
      (((h1.and (h2.and h3)).filter_mono nhdsWithin_le_nhds)) |>.mono (fun d hd => ?_)
    exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2⟩
  obtain ⟨del, del0, delh, delr, delc⟩ := small.exists
  obtain ⟨kap0, hfront⟩ := front al0 del0 (show del < 1 by linarith)
  set C : ℝ := gam * Real.exp (2*al/gam) + al with hC
  have C0 : 0 < C := add_pos (mul_pos gam0 (Real.exp_pos _)) al0
  obtain ⟨N1, hN1⟩ := exists_nat_ge (max (max ((kap0:ℝ)/th0 + 2) (4*th0/(th0 - rho) + 2))
    (16*C/eps^3 + 1))
  refine ⟨N1, fun N hN x0 close a ha => ?_⟩
  have Nr : max (max ((kap0:ℝ)/th0 + 2) (4*th0/(th0 - rho) + 2)) (16*C/eps^3 + 1) ≤ (N:ℝ) :=
    hN1.trans (by exact_mod_cast hN)
  simp only [max_le_iff] at Nr
  obtain ⟨⟨Na, Nb⟩, Nc⟩ := Nr
  have k00 : (0:ℝ) ≤ kap0/th0 := div_nonneg (Nat.cast_nonneg _) th00.le
  have N2 : (2:ℝ) ≤ N := by linarith
  have N2' : 2 ≤ N := by exact_mod_cast N2
  have N0' : (0:ℝ) < N := by linarith
  set n := N - 1 with hn
  have nN : (N:ℝ) = n + 1 := by
    have : N = n + 1 := by omega
    exact_mod_cast this
  have n0' : (0:ℝ) < n := by linarith
  obtain ⟨V, W, h, _, uniq⟩ := fin N
  set astar : Fin N → ℝ → Cfg N → ℝ := eqA 1 V W with has
  set Z : ℕ → ℝ → ℝ := fun k t => W k t - V k t with hZ
  have adm : ∀ i, Adm (astar i) := fun i => by rw [has]; exact eqA_adm zero_le_one (symB D h) i
  have ac : ∀ i y, Continuous (fun t => astar i t y) := by
    intro i y
    have c : Continuous (fun t => clT 1 (1 - t)) :=
      (clT_cont 1).comp (continuous_const.sub continuous_id)
    simp only [has, eqA]
    split_ifs
    · exact (((h _).cW.comp c).sub ((h _).cV.comp c)).max continuous_const
    · exact continuous_const
  refine ⟨law_exists ha.1 zero_le_one x0, fun p hp => ?_⟩
  have hp' : IsLaw 1 astar x0 p := by
    refine ⟨hp.1, fun t ht y => ?_⟩
    rw [hp.2 t ht y]
    congr 1
    have all : ∀ᵐ u ∂(volume.restrict (Icc (0:ℝ) 1)), ∀ i x, a i u x = astar i u x := by
      rw [ae_all_iff]; intro i
      rw [ae_all_iff]; intro x
      exact uniq a ha i x
    refine intervalIntegral.integral_congr_ae
      (((ae_restrict_iff' measurableSet_Icc).1 all).mono (fun u hu m => ?_))
    rw [uIoc_of_le ht.1] at m
    have e := hu ⟨m.1.le, m.2.trans ht.2⟩
    exact Finset.sum_congr rfl (fun j _ => by rw [e j (flip j y), e j y])
  have rate : ∀ j, ∀ t ∈ Icc (0:ℝ) 1, ∀ y : Cfg N,
      astar j t y = if y j = true then Z (others y j) (1-t) else 0 := by
    intro j t ht y
    have m : 1 - t ∈ Icc (0:ℝ) 1 := refl_mem ht
    simp only [has, eqA, hZ]
    split_ifs
    · rw [clT_id m]
      exact max_eq_left ((h _).Z0 _ m)
    · rfl
  -- the front
  set kap : ℕ := ⌊th0 * n⌋₊ + 1 with hkap
  have thn0 : 0 ≤ th0 * (n:ℝ) := mul_nonneg th00.le (Nat.cast_nonneg _)
  have kapge : th0 * (n:ℝ) ≤ kap := by
    rw [hkap]; push_cast; exact (Nat.lt_floor_add_one _).le
  have kapk : kap0 ≤ kap := by
    have h1 : (kap0:ℝ)/th0 ≤ n := by linarith
    have h2 := (div_le_iff₀ th00).1 h1
    have : (kap0:ℝ) ≤ kap := by linarith
    exact_mod_cast this
  obtain ⟨kap_pos, hf⟩ := hfront kap kapk
  have low : ∀ k, k < kap → (k:ℝ)/(n:ℝ) ≤ th0 := by
    intro k hk
    have h1 : k ≤ ⌊th0 * n⌋₊ := by omega
    have h2 : (k:ℝ) ≤ th0 * n := (Nat.cast_le.2 h1).trans (Nat.floor_le thn0)
    exact (div_le_iff₀ n0').2 h2
  have ZF := Z_front D h kap_pos low
  set b : ℝ → ℝ := fun t => (1-del) * kap * (1 + al*(1-t)/2) with hb
  have e2 : |(ones x0 : ℝ)/N - n0| ≤ eps/2 := close.trans (min_le_left _ _)
  have M0up : (ones x0 : ℝ) ≤ n1 * N := by
    have h1 := (abs_le.1 (close.trans (min_le_right _ _))).2
    have h2 : (ones x0 : ℝ)/N ≤ n1 := by rw [hn1]; linarith
    exact (div_le_iff₀ N0').1 h2
  have vv : ∀ t ∈ Icc (0:ℝ) 1, 1 ≤ 1 + al*(1-t)/2 ∧ 1 + al*(1-t)/2 ≤ 1 + al/2 := by
    intro t ht
    have h1 := mul_nonneg al0.le (sub_nonneg.2 ht.2)
    have h2 := mul_le_mul_of_nonneg_left (show 1 - t ≤ 1 by linarith [ht.1]) al0.le
    constructor <;> linarith
  have room : ∀ t ∈ Icc (0:ℝ) 1, (ones x0 : ℝ) * qB al t ^ (1-del) + gam * N ≤ b t + 1 := by
    intro t ht
    obtain ⟨v1, v2⟩ := vv t ht
    set v := 1 + al*(1-t)/2 with hv
    set w := v/(1 + al/2) with hw
    have w1 : w ≤ 1 := (div_le_one w0).2 v2
    have wp : 0 < w := div_pos (by linarith) w0
    have qw : qB al t ^ (1-del) ≤ w := by
      have e : qB al t = w ^ (2:ℝ) := by
        rw [Real.rpow_two]; rfl
      rw [e, ← Real.rpow_mul wp.le]
      have := Real.rpow_le_rpow_of_exponent_ge wp w1 (show (1:ℝ) ≤ 2 * (1-del) by linarith)
      rwa [Real.rpow_one] at this
    have h1 : (ones x0 : ℝ) * qB al t ^ (1-del) ≤ n1 * N * w :=
      mul_le_mul M0up qw (Real.rpow_nonneg (sq_nonneg _) _) (mul_nonneg n10 N0'.le)
    have h2 : n1 * (N:ℝ) * w = rho * N * v := by rw [hrho, hw]; ring
    have h3 : gam * N ≤ (1-del) * kap - rho * N := by
      have d1 : del * (4*th0) ≤ th0 - rho := ((lt_div_iff₀ (by linarith)).1 delr).le
      have d2 := mul_le_mul_of_nonneg_right d1 N0'.le
      have N4 : 4*th0 ≤ (th0 - rho) * N := by
        have : 4*th0/(th0 - rho) ≤ N := by linarith
        have := (div_le_iff₀ (show 0 < th0 - rho by linarith)).1 this
        linarith
      have k1 : (1-del) * (th0 * ((N:ℝ) - 1)) ≤ (1-del) * kap := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        rw [nN, add_sub_cancel_right]; exact kapge
      have k2 : 0 ≤ del * th0 := mul_nonneg del0.le th00.le
      have e : (1-del) * (th0 * ((N:ℝ) - 1)) = th0 * N - del * (4*th0) * N / 4 - th0
          + del * th0 := by ring
      rw [hgam]
      linarith
    have h4 : (1-del) * kap - rho * N ≤ ((1-del) * kap - rho * N) * v :=
      le_mul_of_one_le_right (le_trans (mul_nonneg gam0.le N0'.le) h3) v1
    have e : b t = ((1-del) * kap - rho * N) * v + rho * N * v := by
      simp only [hb, ← hv]; ring
    linarith
  have mom := moments adm ac hp' Z rate al0 del gam del0 delh.le gam0
    (fun k _ t ht => (h k).Z0 _ (refl_mem ht))
    (fun k _ t ht => (h k).Zy _ (refl_mem ht))
    b (fun k _ t ht hk => by
      have m : 1 - t ∈ Icc (0:ℝ) 1 := refl_mem ht
      have f := hf (1-t) m k hk
      have z := ZF k (1-t) m
      have := mul_le_mul_of_nonneg_left f (yf_pos al0 m.1).le
      simp only [hZ]
      linarith) room
  intro t ht
  have nn := law_nonneg adm ac hp' t ht
  refine ⟨nn, law_sum ac hp' t ht, ?_⟩
  obtain ⟨up2, lo2⟩ := mom t ht
  set M0 : ℕ := ones x0 with hM0
  have M0N : (M0:ℝ) ≤ N := by exact_mod_cast ones_le x0
  set q : ℝ := qB al t with hq
  set bad := Finset.univ.filter (fun y : Cfg N => eps < |(ones y : ℝ)/N - n0 * q|) with hbad
  obtain ⟨v1, v2⟩ := vv t ht
  have qlo : (1 + al/2) ^ (-2:ℝ) ≤ q ∧ q ≤ 1 := by
    have e : q = ((1 + al*(1-t)/2)/(1 + al/2))^2 := rfl
    constructor
    · rw [e, Real.rpow_neg w0.le, Real.rpow_two, div_pow, ← one_div]
      exact div_le_div_of_nonneg_right (one_le_pow₀ v1) (sq_nonneg _)
    · rw [e]
      exact pow_le_one₀ (div_nonneg (by linarith) w0.le) ((div_le_one w0).2 v2)
  have qpos : 0 < q := lt_of_lt_of_le (Real.rpow_pos_of_pos w0 _) qlo.1
  have bm : (M0:ℝ) * q ^ (1-del) - M0 * q ≤ eps/4 * N := by
    have h1 : q ^ (-del) ≤ (1 + al/2) ^ (2*del) := by
      have := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos w0 (-2:ℝ)) qlo.1
        (show -del ≤ 0 by linarith)
      rw [← Real.rpow_mul w0.le] at this
      rwa [show (-2:ℝ) * -del = 2*del by ring] at this
    have h2 : q ^ (1-del) = q * q ^ (-del) := by
      rw [sub_eq_add_neg, Real.rpow_add qpos, Real.rpow_one]
    have h3 : q ^ (1-del) - q ≤ eps/4 := by
      have h4 : (1:ℝ) ≤ q ^ (-del) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos qpos qlo.2 (by linarith)
      have h5 : q * (q ^ (-del) - 1) ≤ q ^ (-del) - 1 :=
        mul_le_of_le_one_left (by linarith) qlo.2
      rw [h2]
      have e : q * q ^ (-del) - q = q * (q ^ (-del) - 1) := by ring
      linarith
    have h6 : 0 ≤ q ^ (1-del) - q := by
      have := Real.rpow_le_rpow_of_exponent_ge qpos qlo.2 (show 1 - del ≤ 1 by linarith)
      rw [Real.rpow_one] at this; linarith
    have h7 := mul_le_mul M0N h3 h6 N0'.le
    have e1 : (M0:ℝ) * q ^ (1-del) - M0 * q = M0 * (q ^ (1-del) - q) := by ring
    have e2' : eps/4 * (N:ℝ) = N * (eps/4) := by ring
    linarith
  have mk : (∑ y ∈ bad, p t y) * (eps * N / 4)^2 ≤ C * N := by
    have far : ∀ y ∈ bad, p t y * (eps * N / 4)^2
        ≤ p t y * (max ((ones y:ℝ) - M0 * q ^ (1-del)) 0)^2
          + p t y * (max ((M0:ℝ) * q - (ones y:ℝ)) 0)^2 := by
      intro y hy
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (nn y)
      rw [hbad, Finset.mem_filter] at hy
      have far := hy.2
      have split : (ones y : ℝ)/N - n0 * q
          = ((ones y : ℝ) - M0 * q)/N + ((M0 : ℝ)/N - n0) * q := by ring
      rw [split] at far
      have b1 : |((M0 : ℝ)/N - n0) * q| ≤ eps/2 := by
        rw [abs_mul, abs_of_pos qpos]
        exact (mul_le_of_le_one_right (abs_nonneg _) qlo.2).trans e2
      have c := far.trans_le (abs_add_le _ _)
      rw [abs_div, abs_of_pos N0'] at c
      have c' : eps/2 < |(ones y : ℝ) - M0 * q|/N := by linarith
      have big := (lt_div_iff₀ N0').1 c'
      have e0 : 0 ≤ eps * N / 4 := by positivity
      rcases le_total ((M0:ℝ) * q) (ones y) with c1 | c1
      · rw [abs_of_nonneg (by linarith)] at big
        have : eps * N / 4 ≤ max ((ones y:ℝ) - M0 * q ^ (1-del)) 0 :=
          le_trans (by linarith) (le_max_left _ _)
        exact (pow_le_pow_left₀ e0 this 2).trans (le_add_of_nonneg_right (sq_nonneg _))
      · rw [abs_of_nonpos (by linarith)] at big
        have : eps * N / 4 ≤ max ((M0:ℝ) * q - (ones y:ℝ)) 0 :=
          le_trans (by linarith) (le_max_left _ _)
        exact (pow_le_pow_left₀ e0 this 2).trans (le_add_of_nonneg_left (sq_nonneg _))
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum far).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun y _ _ => add_nonneg (mul_nonneg (nn y) (sq_nonneg _))
        (mul_nonneg (nn y) (sq_nonneg _)))).trans ?_
    rw [Finset.sum_add_distrib]
    have e : C * (N:ℝ) = gam * N * Real.exp (2*al/gam) + al * N := by rw [hC]; ring
    rw [e]
    exact add_le_add up2 lo2
  have pos : 0 < (eps * N / 4)^2 := by positivity
  have : (∑ y ∈ bad, p t y) * (eps * N / 4)^2 < eps * (eps * N / 4)^2 := by
    refine mk.trans_lt ?_
    have h1 : 16*C/eps^3 < N := by linarith
    have h2 := (div_lt_iff₀ (pow_pos eps0 3)).1 h1
    have h3 := mul_lt_mul_of_pos_right h2 N0'
    have e : eps * (eps * N / 4)^2 = (N:ℝ) * eps^3 * N / 16 := by ring
    linarith
  exact lt_of_mul_lt_mul_right this pos.le

/-! ## Theorem 1: two games with the same potential and different limits -/

/-- **The pair of games**, for `al = 2`, `T = 1`, the smooth `g = gs` (so `phi = 1 - gs/2`), and
every initial share `n0` in `(.32, .60)`.

Game A (`Gex`): `G(0,n) = 0`, `G(1,n) = g n`.  Game B (`GexB`): `G(0,n) = 2 - g n`, `G(1,n) = 2`.
Both have `G(1,.) - G(0,.) = g`.  For `N` large, from every initial state whose share is near `n0`:
in A nobody ever moves; in B the share follows `n0 qB 2 t = mflow 2 1 n0 t`, which ends at
`n0/4 < .30`. -/
theorem pair_of_games (n0 : ℝ) (lo : 32/100 < n0) (up : n0 < 60/100) :
    -- the same difference of the terminal costs
    (∀ (N : ℕ) (i : Fin N) (x y : Cfg N), x i = true → y i = false → others x i = others y i →
      GexB gs 2 i x - GexB gs 2 i y = Gex gs i x - Gex gs i y) ∧
    -- the limit of B is the flow of the potential problem ending at n0/4
    (∀ t ∈ Icc (0:ℝ) 1, n0 * qB 2 t = mflow 2 1 n0 t) ∧ n0 * qB 2 1 = n0/4 ∧
    -- both games have exactly one Markov perfect equilibrium for every N
    (∀ N : ℕ, (∃ astar : Fin N → ℝ → Cfg N → ℝ, IsMPE 1 (Gex gs) astar ∧
        ∀ a, IsMPE 1 (Gex gs) a → ∀ i x,
          ∀ᵐ t ∂(volume.restrict (Icc 0 1)), a i t x = astar i t x) ∧
      (∃ bstar : Fin N → ℝ → Cfg N → ℝ, IsMPE 1 (GexB gs 2) bstar ∧
        ∀ a, IsMPE 1 (GexB gs 2) a → ∀ i x,
          ∀ᵐ t ∂(volume.restrict (Icc 0 1)), a i t x = bstar i t x)) ∧
    -- the shares for N large
    ∀ eps : ℝ, 0 < eps → ∃ δ : ℝ, 0 < δ ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (∃ x0 : Cfg N, |(ones x0 : ℝ)/N - n0| ≤ δ) ∧
      ∀ x0 : Cfg N, |(ones x0 : ℝ)/N - n0| ≤ δ →
        (∀ a, IsMPE 1 (Gex gs) a →
          IsLaw 1 a x0 (fun _ y => if y = x0 then 1 else 0) ∧
          ∀ p, IsLaw 1 a x0 p → ∀ t ∈ Icc (0:ℝ) 1, ∀ y, p t y = if y = x0 then 1 else 0) ∧
        (32/100 < (ones x0 : ℝ)/N) ∧
        (∀ a, IsMPE 1 (GexB gs 2) a → (∃ p, IsLaw 1 a x0 p) ∧ ∀ p, IsLaw 1 a x0 p →
          (∀ t ∈ Icc (0:ℝ) 1, (∀ y, 0 ≤ p t y) ∧ ∑ y, p t y = 1 ∧
            ∑ y ∈ Finset.univ.filter (fun y => eps < |(ones y : ℝ)/N - n0 * qB 2 t|), p t y
              < eps) ∧
          ∑ y ∈ Finset.univ.filter (fun y => 30/100 ≤ (ones y : ℝ)/N), p 1 y < eps) := by
  have D := gs_data
  have n00 : 0 ≤ n0 := by linarith
  have up' : n0 < 30/100 * (1 + (2:ℝ)/2) := by norm_num; linarith
  obtain ⟨mpeB, convB⟩ := gameB D n00 up'
  have end4 : n0 * qB 2 1 = n0/4 := by unfold qB; norm_num; ring
  refine ⟨fun N i x y hx hy h => (same_difference gs 2 i x y hx hy h).1, fun t ht => ?_, end4,
    fun N => ?_, fun eps eps0 => ?_⟩
  · unfold qB mflow cc
    rw [clT_id ht]; ring
  · obtain ⟨astar, m, u, _⟩ := example_mpe D N
    exact ⟨⟨astar, m, u⟩, mpeB N⟩
  set e1 : ℝ := min eps (1/10) with he1
  have e10 : 0 < e1 := lt_min eps0 (by norm_num)
  set δ : ℝ := min (e1/2) (min ((n0 - 32/100)/2) ((60/100 - n0)/2)) with hδ
  have δ0 : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  obtain ⟨NB, hB⟩ := convB e1 e10
  obtain ⟨N1, h1⟩ := exists_nat_ge (max (1/δ) (2/(n0 - 32/100) + 1))
  refine ⟨δ, δ0, max NB (max 1 N1), fun N hN => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨hNa, hNb, hNc⟩ := hN
  have N0' : (0:ℝ) < N := by exact_mod_cast hNb
  have Nr : max (1/δ) (2/(n0 - 32/100) + 1) ≤ (N:ℝ) := h1.trans (by exact_mod_cast hNc)
  simp only [max_le_iff] at Nr
  refine ⟨?_, fun x0 close => ?_⟩
  · obtain ⟨x0, hx⟩ := start_exists (N := N) hNb n00 (show n0 ≤ 1 by linarith)
    refine ⟨x0, hx.trans ?_⟩
    rw [div_le_iff₀ N0']
    have := (div_le_iff₀ δ0).1 Nr.1
    linarith
  have c1 := (abs_le.1 (close.trans ((min_le_right _ _).trans (min_le_left _ _)))).1
  have share : (n0 + 32/100)/2 ≤ (ones x0 : ℝ)/N := by linarith
  have above : Above (32/100) x0 := by
    refine above_of_share (s := (n0 + 32/100)/2) (by norm_num) x0 ?_ ((le_div_iff₀ N0').1 share)
    have h2 : 2/(n0 - 32/100) < (N:ℝ) := by linarith [Nr.2]
    have h3 := (div_lt_iff₀ (show 0 < n0 - 32/100 by linarith)).1 h2
    have e : ((n0 + 32/100)/2 - 32/100) * (N:ℝ) = (N:ℝ) * (n0 - 32/100) / 2 := by ring
    linarith
  refine ⟨fun a ha => example_stays D ha x0 above, by linarith, fun a ha => ?_⟩
  have closeB : |(ones x0 : ℝ)/N - n0| ≤ min (e1/2) ((30/100 * (1 + (2:ℝ)/2) - n0)/2) := by
    refine close.trans (le_min (min_le_left _ _) ?_)
    refine (min_le_right _ _).trans ((min_le_right _ _).trans (le_of_eq ?_))
    norm_num
  obtain ⟨ex, all⟩ := hB N hNa x0 closeB a ha
  refine ⟨ex, fun p hp => ?_⟩
  have le1 : e1 ≤ eps := min_le_left _ _
  have le2 : e1 ≤ 1/10 := min_le_right _ _
  have main : ∀ t ∈ Icc (0:ℝ) 1, (∀ y, 0 ≤ p t y) ∧ ∑ y, p t y = 1 ∧
      ∑ y ∈ Finset.univ.filter (fun y => eps < |(ones y : ℝ)/N - n0 * qB 2 t|), p t y < eps := by
    intro t ht
    obtain ⟨nn, sm, b⟩ := all p hp t ht
    refine ⟨nn, sm, lt_of_le_of_lt ?_ (b.trans_le le1)⟩
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) (fun y _ _ => nn y)
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, le1.trans_lt hy.2⟩
  refine ⟨main, ?_⟩
  obtain ⟨nn, _, b⟩ := all p hp 1 ⟨zero_le_one, le_rfl⟩
  refine lt_of_le_of_lt ?_ (b.trans_le le1)
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) (fun y _ _ => nn y)
  rw [Finset.mem_filter] at hy ⊢
  refine ⟨hy.1, ?_⟩
  rw [end4]
  have := hy.2
  exact lt_of_lt_of_le (show e1 < (ones y : ℝ)/N - n0/4 by linarith) (le_abs_self _)

end B93

/-! # Part 4: the headline of Theorem 1 (appended) -/

/-! # B93: the headline of Theorem 1 (minimiser, mean field equilibria, threshold with `>=`) -/

open MeasureTheory Set Filter intervalIntegral
open scoped Topology NNReal

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace B93
open BL

variable {N : ℕ} {al T th0 th1 n0 : ℝ} {g : ℝ → ℝ}

/-! ## The minimiser of the potential problem, for general data -/

/-- The multiplier `al/(1 + al (T-t)/2)`. -/
noncomputable def Zd (al T t : ℝ) : ℝ := al / (1 + al*(T-t)/2)

lemma Zd_den (ha : 0 ≤ al) {t : ℝ} (ht : t ≤ T) : 1 ≤ 1 + al*(T-t)/2 := by
  have := mul_nonneg ha (sub_nonneg.2 ht); linarith

lemma Zd_mrate {t : ℝ} (ht : t ∈ Icc 0 T) : mrate al T t = Zd al T t := by
  unfold mrate Zd; rw [clT_id ht]

lemma Zd_pos (ha : 0 < al) {t : ℝ} (ht : t ≤ T) : 0 < Zd al T t :=
  div_pos ha (lt_of_lt_of_le one_pos (Zd_den ha.le ht))

lemma Zd_le (ha : 0 < al) {t : ℝ} (ht : t ≤ T) : Zd al T t ≤ al :=
  div_le_self ha.le (Zd_den ha.le ht)

lemma Zd_deriv (ha : 0 < al) {t : ℝ} (ht : t ≤ T) : HasDerivAt (Zd al T) (Zd al T t^2/2) t := by
  have d : HasDerivAt (fun t : ℝ => 1 + al*(T-t)/2) (-(al/2)) t := by
    have := ((((hasDerivAt_id t).const_sub T).const_mul al).div_const 2).const_add 1
    refine this.congr_deriv ?_
    ring
  have ne : 1 + al*(T-t)/2 ≠ 0 := (lt_of_lt_of_le one_pos (Zd_den ha.le ht)).ne'
  refine ((hasDerivAt_const t al).div d ne).congr_deriv ?_
  unfold Zd
  generalize 1 + al*(T-t)/2 = u at ne ⊢
  field_simp; ring

/-- The non-negative excess of a flow over the value. -/
noncomputable def Exd (al T : ℝ) (a0 a1 n : ℝ → ℝ) (t : ℝ) : ℝ :=
  n t * (a1 t - Zd al T t)^2/2 + (1 - n t) * a0 t * (a0 t/2 + Zd al T t)

/-- **Verification identity**: the running cost is `n0 al/(1+c) - al n(T) + excess`. -/
lemma kin_gen (ha : 0 < al) (hT : 0 < T) {a0 a1 n : ℝ → ℝ} (F : Flow T n0 a0 a1 n) :
    (∫ t in (0:ℝ)..T, (n t * (a1 t)^2 + (1 - n t) * (a0 t)^2)/2)
      = n0 * (al/(1 + cc al T)) - al * n T + ∫ t in (0:ℝ)..T, Exd al T a0 a1 n t ∧
    IntervalIntegrable (Exd al T a0 a1 n) volume 0 T ∧
    (∀ t ∈ Icc (0:ℝ) T, 0 ≤ Exd al T a0 a1 n t) := by
  have u01 : uIcc (0:ℝ) T = Icc 0 T := uIcc_of_le hT.le
  obtain ⟨C0, h0⟩ := F.b0
  obtain ⟨C1, h1⟩ := F.b1
  have z : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl, hT.le⟩
  have o : T ∈ Icc (0:ℝ) T := ⟨hT.le, le_rfl⟩
  set v : ℝ → ℝ := fun s => (1 - n s) * a0 s - n s * a1 s with hv
  have vm : Measurable v := by
    have := F.cont.measurable
    have := F.m0; have := F.m1
    simp only [hv]; fun_prop
  have vb : ∀ s ∈ Icc (0:ℝ) T, |v s| ≤ C0 + C1 := by
    intro s hs
    have n01 := F.mem s hs
    have p := h0 s
    have q := h1 s
    have a : 0 ≤ (1 - n s) * a0 s ∧ (1 - n s) * a0 s ≤ C0 :=
      ⟨mul_nonneg (by linarith) p.1, (mul_le_of_le_one_left p.1 (by linarith)).trans p.2⟩
    have b : 0 ≤ n s * a1 s ∧ n s * a1 s ≤ C1 :=
      ⟨mul_nonneg n01.1 q.1, (mul_le_of_le_one_left q.1 n01.2).trans q.2⟩
    simp only [hv]
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  have C00 : 0 ≤ C0 + C1 := (abs_nonneg _).trans (vb 0 z)
  have ii : ∀ (f : ℝ → ℝ) (M : ℝ), Measurable f → (∀ s ∈ Icc (0:ℝ) T, |f s| ≤ M) →
      ∀ a ∈ Icc (0:ℝ) T, ∀ b ∈ Icc (0:ℝ) T, IntervalIntegrable f volume a b := by
    intro f M fm fb a ha' b hb
    refine IntervalIntegrable.mono_fun' (g := fun _ => M) intervalIntegrable_const
      fm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_uIoc).2
        (Eventually.of_forall (fun s hs => ?_)))
    show ‖f s‖ ≤ M
    rw [Real.norm_eq_abs]
    refine fb s ?_
    exact (uIcc_subset_Icc ha' hb) (uIoc_subset_uIcc hs)
  set ñ : ℝ → ℝ := fun t => n0 + ∫ s in (0:ℝ)..t, v s with hñ
  have eqn : ∀ t ∈ Icc (0:ℝ) T, ñ t = n t := fun t ht => (F.eq t ht).symm
  have lipn : LipschitzOnWith (C0 + C1).toNNReal ñ (uIcc (0:ℝ) T) := by
    refine LipschitzOnWith.of_dist_le_mul (fun a ha' b hb => ?_)
    rw [u01] at ha' hb
    rw [Real.coe_toNNReal _ C00, Real.dist_eq, Real.dist_eq]
    have e : ñ a - ñ b = ∫ s in b..a, v s := by
      simp only [hñ]
      rw [add_sub_add_left_eq_sub]
      exact intervalIntegral.integral_interval_sub_left (ii v _ vm vb 0 z a ha')
        (ii v _ vm vb 0 z b hb)
    rw [e, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs => ?_)
    rw [Real.norm_eq_abs]
    exact vb s ((uIcc_subset_Icc hb ha') (uIoc_subset_uIcc hs))
  have lipz : LipschitzOnWith (al^2/2).toNNReal (Zd al T) (uIcc (0:ℝ) T) := by
    refine LipschitzOnWith.of_dist_le_mul (fun a ha' b hb => ?_)
    rw [u01] at ha' hb
    have a1' := Zd_den ha.le ha'.2
    have b1' := Zd_den ha.le hb.2
    have e : Zd al T a - Zd al T b
        = al^2/2 * (a - b) / ((1 + al*(T-a)/2) * (1 + al*(T-b)/2)) := by
      unfold Zd
      have := (lt_of_lt_of_le one_pos a1').ne'
      have := (lt_of_lt_of_le one_pos b1').ne'
      generalize hu : 1 + al*(T-a)/2 = u at *
      generalize hw : 1 + al*(T-b)/2 = w at *
      have key : al^2/2 * (a - b) = al * (w - u) := by rw [← hu, ← hw]; ring
      rw [key]; field_simp
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq, e, abs_div, abs_mul,
      abs_of_nonneg (show (0:ℝ) ≤ al^2/2 by positivity),
      abs_of_pos (mul_pos (lt_of_lt_of_le one_pos a1') (lt_of_lt_of_le one_pos b1'))]
    exact div_le_self (mul_nonneg (by positivity) (abs_nonneg _))
      (one_le_mul_of_one_le_of_one_le a1' b1')
  have ibp := AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub
    lipn.absolutelyContinuousOnInterval lipz.absolutelyContinuousOnInterval
  have dae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc (0:ℝ) T →
      deriv ñ t * Zd al T t + ñ t * deriv (Zd al T) t
        = v t * Zd al T t + n t * (Zd al T t^2/2) := by
    have h := (ii v _ vm vb 0 z T o).ae_hasDerivAt_integral
    refine h.mono (fun t ht m => ?_)
    have m' := uIoc_subset_uIcc m
    have mI : t ∈ Icc (0:ℝ) T := u01 ▸ m'
    have d : HasDerivAt ñ (v t) t := (ht m' 0 (u01 ▸ z)).const_add n0
    rw [d.deriv, (Zd_deriv ha mI.2).deriv, eqn t mI]
  rw [intervalIntegral.integral_congr_ae dae, eqn T o, eqn 0 z] at ibp
  have n00 : n 0 = n0 := by rw [F.eq 0 z, intervalIntegral.integral_same, add_zero]
  have Z1 : Zd al T T = al := by simp [Zd]
  have Z0 : Zd al T 0 = al/(1 + cc al T) := by unfold Zd cc; rw [sub_zero]
  rw [n00, Z1, Z0] at ibp
  have Zm : Measurable (Zd al T) := by unfold Zd; fun_prop
  have Zb : ∀ s ∈ Icc (0:ℝ) T, |Zd al T s| ≤ al := by
    intro s hs
    rw [abs_of_pos (Zd_pos ha hs.2)]
    exact Zd_le ha hs.2
  have nb : ∀ s ∈ Icc (0:ℝ) T, |n s| ≤ 1 := fun s hs => by
    rw [abs_of_nonneg (F.mem s hs).1]; exact (F.mem s hs).2
  have nm := F.cont.measurable
  have m0 := F.m0
  have m1 := F.m1
  have icon : IntervalIntegrable (fun t => v t * Zd al T t + n t * (Zd al T t^2/2)) volume 0 T := by
    refine ii _ ((C0+C1)*al + 1*(al^2/2)) (by fun_prop) (fun s hs => ?_) 0 z T o
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul (vb s hs) (Zb s hs) (abs_nonneg _) C00
    · rw [abs_mul]
      refine mul_le_mul (nb s hs) ?_ (abs_nonneg _) zero_le_one
      rw [abs_of_nonneg (by positivity)]
      have := pow_le_pow_left₀ (Zd_pos ha hs.2).le (Zd_le ha hs.2) 2
      linarith
  have iK : IntervalIntegrable (fun t => (n t * (a1 t)^2 + (1 - n t) * (a0 t)^2)/2) volume 0 T := by
    refine ii _ (C1^2 + C0^2) (by fun_prop) (fun s hs => ?_) 0 z T o
    have n01 := F.mem s hs
    have p := h0 s
    have q := h1 s
    have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q.1 q.2 2) n01.1
    have a' := mul_le_of_le_one_left (sq_nonneg C1) n01.2
    have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.1 p.2 2)
      (show 0 ≤ 1 - n s by linarith [n01.2])
    have b' := mul_le_of_le_one_left (sq_nonneg C0) (show 1 - n s ≤ 1 by linarith [n01.1])
    have c := mul_nonneg n01.1 (sq_nonneg (a1 s))
    have d := mul_nonneg (show 0 ≤ 1 - n s by linarith [n01.2]) (sq_nonneg (a0 s))
    rw [abs_of_nonneg (by linarith)]
    linarith [sq_nonneg C0, sq_nonneg C1]
  have split : ∀ t, Exd al T a0 a1 n t = (n t * (a1 t)^2 + (1 - n t) * (a0 t)^2)/2
      + (v t * Zd al T t + n t * (Zd al T t^2/2)) := fun t => by simp only [Exd, hv]; ring
  have iE : IntervalIntegrable (Exd al T a0 a1 n) volume 0 T := by
    have e : Exd al T a0 a1 n = fun t => (n t * (a1 t)^2 + (1 - n t) * (a0 t)^2)/2
      + (v t * Zd al T t + n t * (Zd al T t^2/2)) := funext split
    rw [e]; exact iK.add icon
  refine ⟨?_, iE, fun t ht => ?_⟩
  · have e : ∫ t in (0:ℝ)..T, Exd al T a0 a1 n t
        = (∫ t in (0:ℝ)..T, (n t * (a1 t)^2 + (1 - n t) * (a0 t)^2)/2)
          + ∫ t in (0:ℝ)..T, (v t * Zd al T t + n t * (Zd al T t^2/2)) := by
      rw [← intervalIntegral.integral_add iK icon]
      exact intervalIntegral.integral_congr (fun t _ => split t)
    rw [e, ibp]; ring
  · unfold Exd
    have n01 := F.mem t ht
    have p := (h0 t).1
    have Zp := Zd_pos ha ht.2
    exact add_nonneg (div_nonneg (mul_nonneg n01.1 (sq_nonneg _)) zero_le_two)
      (mul_nonneg (mul_nonneg (by linarith [n01.2]) p) (by linarith))

/-- **`mflow` is the minimiser of the potential problem**: its cost is `al n0/(1+c)`, every flow
costs at least that, and a flow that costs no more is `mflow` on `[0,T]`. -/
theorem minimiser_data (D : Data al T th0 th1 g) (n00 : 0 ≤ n0) (n01 : n0 ≤ 1)
    (up : n0 < th0 * (1 + cc al T)) :
    (Flow T n0 (fun _ => 0) (mrate al T) (mflow al T n0) ∧
      Jcost T g (fun _ => 0) (mrate al T) (mflow al T n0) = al * n0/(1 + cc al T)) ∧
    ∀ a0 a1 n, Flow T n0 a0 a1 n → al * n0/(1 + cc al T) ≤ Jcost T g a0 a1 n ∧
      (Jcost T g a0 a1 n ≤ al * n0/(1 + cc al T) →
        ∀ t ∈ Icc (0:ℝ) T, n t = mflow al T n0 t) := by
  have ha := D.al0
  have hT := D.T0
  obtain ⟨Fm, mT, Jm, lt⟩ := cost_flow D n00 n01 up
  refine ⟨⟨Fm, Jm⟩, fun a0 a1 n F => ?_⟩
  rcases le_or_gt th0 (n T) with h | h
  · have := lt.trans_le (cost_above D F h)
    exact ⟨this.le, fun c => absurd c (not_le.2 this)⟩
  obtain ⟨kin, iE, E0⟩ := kin_gen ha hT F
  have En : 0 ≤ ∫ t in (0:ℝ)..T, Exd al T a0 a1 n t := intervalIntegral.integral_nonneg hT.le E0
  have J : Jcost T g a0 a1 n = al * n0/(1 + cc al T) + ∫ t in (0:ℝ)..T, Exd al T a0 a1 n t := by
    have n1 := (F.mem T ⟨hT.le, le_rfl⟩).1
    unfold Jcost
    rw [kin, Phi_low D n1 h.le]; ring
  rw [J]
  refine ⟨by linarith, fun c t ht => ?_⟩
  have zero : ∫ t in (0:ℝ)..T, Exd al T a0 a1 n t = 0 := le_antisymm (by linarith) En
  have ae : ∀ᵐ t ∂(volume.restrict (Ioc (0:ℝ) T)), Exd al T a0 a1 n t = 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT.le
      (show 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) T)] Exd al T a0 a1 n from
        (ae_restrict_mem measurableSet_Ioc).mono (fun s hs => E0 s ⟨hs.1.le, hs.2⟩)) iE).1 zero
  have veq : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc (0:ℝ) T →
      (1 - n s) * a0 s - n s * a1 s = -(n s * Zd al T s) := by
    refine ((ae_restrict_iff' measurableSet_Ioc).1 ae).mono (fun s hs m => ?_)
    have m' : s ∈ Icc (0:ℝ) T := ⟨m.1.le, m.2⟩
    have h0 := hs m
    have n01' := F.mem s m'
    have Zp := Zd_pos ha m.2
    obtain ⟨C, hC⟩ := F.b0
    have p := (hC s).1
    unfold Exd at h0
    have A : 0 ≤ n s * (a1 s - Zd al T s)^2/2 :=
      div_nonneg (mul_nonneg n01'.1 (sq_nonneg _)) zero_le_two
    have B : 0 ≤ (1 - n s) * a0 s * (a0 s/2 + Zd al T s) :=
      mul_nonneg (mul_nonneg (by linarith [n01'.2]) p) (by linarith)
    have B0 : (1 - n s) * a0 s = 0 := by
      have : (1 - n s) * a0 s * (a0 s/2 + Zd al T s) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (by linarith : a0 s/2 + Zd al T s ≠ 0)
    have A0 : n s * (a1 s - Zd al T s) = 0 := by
      have : n s * (a1 s - Zd al T s)^2 = 0 := by linarith
      rcases mul_eq_zero.1 this with c | c
      · rw [c, zero_mul]
      · rw [(pow_eq_zero_iff two_ne_zero).1 c, mul_zero]
    linear_combination B0 - A0
  set Fz : ℝ → ℝ → ℝ := fun s x => -(x * Zd al T (clT T s)) with hFz
  have Zb : ∀ s, 0 ≤ Zd al T (clT T s) ∧ Zd al T (clT T s) ≤ al := by
    intro s
    have m := clT_mem hT.le s
    exact ⟨(Zd_pos ha m.2).le, Zd_le ha m.2⟩
  have car : Car Fz al.toNNReal 0 := by
    refine ⟨fun x => ?_, fun s => ?_, fun s => by simp [hFz]⟩
    · have : Measurable (fun s => Zd al T (clT T s)) := by
        have := (clT_cont T).measurable
        unfold Zd; fun_prop
      exact ((this.const_mul x).neg).stronglyMeasurable
    · refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
      rw [Real.coe_toNNReal al ha.le, Real.dist_eq, Real.dist_eq]
      have e : Fz s x - Fz s y = -((x - y) * Zd al T (clT T s)) := by simp only [hFz]; ring
      rw [e, abs_neg, abs_mul, abs_of_nonneg (Zb s).1, mul_comm]
      exact mul_le_mul_of_nonneg_right (Zb s).2 (abs_nonneg _)
  have sol : ∀ (b0 b1 m : ℝ → ℝ), Flow T n0 b0 b1 m →
      (∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc (0:ℝ) T →
        (1 - m s) * b0 s - m s * b1 s = -(m s * Zd al T s)) →
      ∀ t ∈ Icc (0:ℝ) T, m t = n0 + ∫ s in (0:ℝ)..t, Fz s (m s) := by
    intro b0 b1 m Fl v t ht
    rw [Fl.eq t ht]
    congr 1
    refine intervalIntegral.integral_congr_ae (v.mono (fun s hs ms => ?_))
    rw [uIoc_of_le ht.1] at ms
    have mm : s ∈ Ioc (0:ℝ) T := ⟨ms.1, ms.2.trans ht.2⟩
    rw [hs mm]
    simp only [hFz, clT_id (show s ∈ Icc (0:ℝ) T from ⟨mm.1.le, mm.2⟩)]
  have vm : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc (0:ℝ) T →
      (1 - mflow al T n0 s) * 0 - mflow al T n0 s * mrate al T s
        = -(mflow al T n0 s * Zd al T s) := by
    refine Eventually.of_forall (fun s m => ?_)
    rw [Zd_mrate ⟨m.1.le, m.2⟩]; ring
  exact car.unique hT.le F.cont Fm.cont (sol _ _ _ F veq) (sol _ _ _ Fm vm) t ht

/-! ## `mflow` and the constant path are mean field equilibria of both games -/

/-- Mean field equations of game B: terminal values `al - g(m(T))` in state 0 and `al` in state 1. -/
structure IsMFEB (T : ℝ) (g : ℝ → ℝ) (al n0 : ℝ) (m U0 U1 : ℝ → ℝ) : Prop where
  init : m 0 = n0
  end0 : U0 T = al - g (m T)
  end1 : U1 T = al
  hjb0 : ∀ t ∈ Icc 0 T, HasDerivWithinAt U0 ((max (U0 t - U1 t) 0)^2/2) (Icc 0 T) t
  hjb1 : ∀ t ∈ Icc 0 T, HasDerivWithinAt U1 ((max (U1 t - U0 t) 0)^2/2) (Icc 0 T) t
  kfp : ∀ t ∈ Icc 0 T, HasDerivWithinAt m
    ((1 - m t) * max (U0 t - U1 t) 0 - m t * max (U1 t - U0 t) 0) (Icc 0 T) t

/-- The path `mflow` with values `0` and `al/(1 + al (T-t)/2)` solves both mean field systems. -/
theorem mflow_mfe (D : Data al T th0 th1 g) (n00 : 0 ≤ n0) (up : n0 < th0 * (1 + cc al T)) :
    IsMFE T g n0 (mflow al T n0) (fun _ => 0) (Zd al T) ∧
    IsMFEB T g al n0 (mflow al T n0) (fun _ => 0) (Zd al T) := by
  have ha := D.al0
  have hT := D.T0
  have c0 := cc_pos ha hT
  have u1 : 1 ≤ 1 + cc al T := by linarith
  have u0 : 0 < 1 + cc al T := by linarith
  have z : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl, hT.le⟩
  have o : T ∈ Icc (0:ℝ) T := ⟨hT.le, le_rfl⟩
  have m0 : mflow al T n0 0 = n0 := by
    unfold mflow
    rw [clT_id z, sub_zero]
    have : 1 + al*T/2 = 1 + cc al T := rfl
    rw [this, div_self u0.ne', one_pow, mul_one]
  have mT : mflow al T n0 T = n0/(1 + cc al T)^2 := by
    unfold mflow
    rw [clT_id o, sub_self, mul_zero, zero_div, add_zero, div_pow, one_pow, mul_one_div]
  have low : mflow al T n0 T ≤ th0 := by
    rw [mT, div_le_iff₀ (pow_pos u0 2)]
    refine up.le.trans (mul_le_mul_of_nonneg_left ?_ D.th00.le)
    exact le_self_pow₀ u1 two_ne_zero
  have gm : g (mflow al T n0 T) = al := D.low _ low
  have ZT : Zd al T T = al := by simp [Zd]
  have pos : ∀ t ∈ Icc (0:ℝ) T, max (0 - Zd al T t) 0 = 0 ∧ max (Zd al T t - 0) 0 = Zd al T t := by
    intro t ht
    have p := Zd_pos ha ht.2
    exact ⟨max_eq_right (by linarith), by rw [sub_zero]; exact max_eq_left p.le⟩
  have h0 : ∀ t ∈ Icc (0:ℝ) T, HasDerivWithinAt (fun _ : ℝ => (0:ℝ))
      ((max (0 - Zd al T t) 0)^2/2) (Icc 0 T) t := fun t ht => by
    rw [(pos t ht).1]
    simpa using hasDerivWithinAt_const t (Icc (0:ℝ) T) (0:ℝ)
  have h1 : ∀ t ∈ Icc (0:ℝ) T, HasDerivWithinAt (Zd al T)
      ((max (Zd al T t - 0) 0)^2/2) (Icc 0 T) t := fun t ht => by
    rw [(pos t ht).2]; exact (Zd_deriv ha ht.2).hasDerivWithinAt
  have k : ∀ t ∈ Icc (0:ℝ) T, HasDerivWithinAt (mflow al T n0)
      ((1 - mflow al T n0 t) * max (0 - Zd al T t) 0
        - mflow al T n0 t * max (Zd al T t - 0) 0) (Icc 0 T) t := by
    intro t ht
    rw [(pos t ht).1, (pos t ht).2]
    set f : ℝ → ℝ := fun t => n0 * ((1 + al*(T-t)/2)/(1 + cc al T))^2 with hf
    have e : ∀ s ∈ Icc (0:ℝ) T, mflow al T n0 s = f s := fun s hs => by
      unfold mflow; rw [clT_id hs]
    have d : HasDerivAt (fun t : ℝ => (1 + al*(T-t)/2)/(1 + cc al T))
        (-(al/2)/(1 + cc al T)) t := by
      have := ((((hasDerivAt_id t).const_sub T).const_mul al).div_const 2).const_add 1
      refine (this.div_const (1 + cc al T)).congr_deriv ?_
      ring
    have df := (d.pow 2).const_mul n0
    refine (df.hasDerivWithinAt.congr e (e t ht)).congr_deriv ?_
    rw [e t ht]
    have ne : 1 + al*(T-t)/2 ≠ 0 := (lt_of_lt_of_le one_pos (Zd_den ha.le ht.2)).ne'
    simp only [hf, Zd]
    generalize 1 + al*(T-t)/2 = u at ne ⊢
    generalize 1 + cc al T = w at u0 ⊢
    have := u0.ne'
    rw [show (2:ℕ)-1 = 1 from rfl]
    push_cast
    field_simp
    ring
  refine ⟨⟨m0, rfl, by rw [gm, ZT], h0, h1, k⟩, ⟨m0, by rw [gm, sub_self], ZT, h0, h1, k⟩⟩

/-- The constant path solves the mean field equations of game B too (game A: `stay_mfe`). -/
theorem stay_mfeB (D : Data al T th0 th1 g) (lo : th1 < n0) :
    IsMFEB T g al n0 (fun _ => n0) (fun _ => al) (fun _ => al) := by
  refine ⟨rfl, by rw [D.high _ lo.le, sub_zero], rfl, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_⟩ <;>
    simp [hasDerivWithinAt_const]

/-! ## Game A above the threshold, with `>=` -/

/-- From a state with at least `1 + th1 (N-1)` players in state 1 nobody moves. -/
theorem example_mpe_ge (D : Data al T th0 th1 g) (N : ℕ) (N2 : 2 ≤ N) :
    ∃ astar : Fin N → ℝ → Cfg N → ℝ,
      IsMPE T (Gex g) astar ∧
      (∀ a, IsMPE T (Gex g) a → ∀ i x, ∀ᵐ t ∂(volume.restrict (Icc 0 T)), a i t x = astar i t x) ∧
      (∀ x : Cfg N, th1 * ((N-1 : ℕ):ℝ) + 1 ≤ (ones x : ℝ) → ∀ i t, astar i t x = 0) := by
  obtain ⟨W, h⟩ := wl_all D (N-1)
  have s := data_sym D (N-1) h
  have T0 := D.T0.le
  refine ⟨eqA T (fun _ _ => 0) W, sym_mpe T0 s, fun a ha i x => sym_unique T0 s ha i x,
    fun x hx i t => ?_⟩
  unfold eqA
  split_ifs with c
  swap
  · rfl
  have e := others_ones x i
  rw [ite_eq_left c] at e
  set n : ℕ := N-1 with hn
  have big : th1 * (n:ℝ) ≤ (others x i : ℝ) := by
    have : (ones x : ℝ) = (others x i : ℝ) + 1 := by exact_mod_cast e
    linarith
  have npos : (0:ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have z : g ((others x i : ℝ)/(n:ℝ)) = 0 := by
    refine D.high _ ?_
    rw [le_div_iff₀ npos]; exact big
  rw [(h (others x i)).zero z _ (clT_mem T0 _)]
  simp

/-- The law from such a state is the point mass, under every equilibrium. -/
theorem example_stays_ge (D : Data al T th0 th1 g) (N2 : 2 ≤ N) {a : Fin N → ℝ → Cfg N → ℝ}
    (h : IsMPE T (Gex g) a) (x0 : Cfg N) (hx : th1 * ((N-1 : ℕ):ℝ) + 1 ≤ (ones x0 : ℝ)) :
    IsLaw T a x0 (fun _ y => if y = x0 then 1 else 0) ∧
    ∀ p, IsLaw T a x0 p → ∀ t ∈ Icc 0 T, ∀ y, p t y = if y = x0 then 1 else 0 := by
  obtain ⟨astar, _, un, still⟩ := example_mpe_ge D N N2
  refine law_const h.adm D.T0.le x0 (fun j => ?_)
  exact (un a h j x0).mono (fun t ht => by rw [ht, still x0 hx])

/-! ## Theorem A for every admissible interaction -/

theorem theoremA_gen {g : ℝ → ℝ} (G : Gfun g) :
    (∀ m, HasDerivAt (Phi g) (g m) m) ∧
    ∀ n0 : ℝ, 18/10*th < n0 → n0 < 195/100*th →
      -- the control problem
      ((Flow 1 n0 (fun _ => 0) (mrate 2 1) (mflow 2 1 n0) ∧
          Jcost 1 g (fun _ => 0) (mrate 2 1) (mflow 2 1 n0) = n0 ∧ mflow 2 1 n0 1 = n0/4) ∧
        ∀ a0 a1 n, Flow 1 n0 a0 a1 n → n0 ≤ Jcost 1 g a0 a1 n ∧
          (Jcost 1 g a0 a1 n ≤ n0 → ∀ t ∈ Icc (0:ℝ) 1, n t = mflow 2 1 n0 t)) ∧
      -- the mean field equilibrium that is not the minimiser
      (IsMFEc 1 g n0 (fun t => n0 * qq t) (fun _ => -((n0 * qq 1) * ep))
          (fun t => -((n0 * qq 1) * ep) + ye (1-t)) ∧ th ≤ n0 * qq 1 ∧ n0/4 < n0 * qq 1) ∧
      -- the finite games
      ∀ eps : ℝ, 0 < eps → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
        (∃ x0 : Cfg N, |(ones x0 : ℝ)/N - n0|
            ≤ min (eps/2) (min (n0 - 18/10*th) (195/100*th - n0))) ∧
        ∃ astar : Fin N → ℝ → Cfg N → ℝ,
          IsMPE 1 (Gcen g) astar ∧
          (∀ a, IsMPE 1 (Gcen g) a → ∀ i x,
            ∀ᵐ t ∂(volume.restrict (Icc 0 1)), a i t x = astar i t x) ∧
          ∀ x0 : Cfg N, |(ones x0 : ℝ)/N - n0|
              ≤ min (eps/2) (min (n0 - 18/10*th) (195/100*th - n0)) →
            ∀ a, IsMPE 1 (Gcen g) a → (∃ p, IsLaw 1 a x0 p) ∧ ∀ p, IsLaw 1 a x0 p →
              ∀ t ∈ Icc (0:ℝ) 1, (∀ y, 0 ≤ p t y) ∧ ∑ y, p t y = 1 ∧
                ∑ y ∈ Finset.univ.filter (fun y => eps < |(ones y : ℝ)/N - n0 * qq t|), p t y
                  < eps := by
  have th0 : (0:ℝ) < th := by norm_num [th]
  refine ⟨fun m => (G.cont.integral_hasStrictDerivAt 0 m).hasDerivAt,
    fun n0 lo up => ?_⟩
  have n00 : 0 < n0 := lt_trans (by positivity) lo
  have big : th ≤ n0 * qq 1 := by
    have q := (qq_bounds (t := 1) ⟨zero_le_one, le_rfl⟩).1
    have h := mul_le_mul lo.le q (by norm_num [ep]) n00.le
    refine le_trans ?_ h
    norm_num [th, ep]
  refine ⟨minimiser G n00.le (by linarith), ⟨stay_mfec G lo.le, big, by linarith⟩,
    fun eps eps0 => ?_⟩
  obtain ⟨N0, hN0⟩ := game G eps eps0
  set δ : ℝ := min (eps/2) (min (n0 - 18/10*th) (195/100*th - n0)) with hδ
  have δ0 : 0 < δ := lt_min (by positivity) (lt_min (by linarith) (by linarith))
  obtain ⟨N1, h1⟩ := exists_nat_ge (1/δ)
  refine ⟨max N0 (max 1 N1), fun N hN => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨hNa, hNb, hNc⟩ := hN
  have N0' : (0:ℝ) < N := by exact_mod_cast hNb
  refine ⟨?_, ?_⟩
  · have n01 : n0 ≤ 1 := by
      have : th = 1/100000 := rfl
      rw [this] at up; linarith
    obtain ⟨x0, hx⟩ := start_exists (N := N) hNb n00.le n01
    refine ⟨x0, hx.trans ?_⟩
    have : 1/δ ≤ (N:ℝ) := h1.trans (by exact_mod_cast hNc)
    rw [div_le_iff₀ N0']
    rw [div_le_iff₀ δ0] at this
    linarith
  obtain ⟨astar, mpe, uniq, conv⟩ := hN0 N hNa
  exact ⟨astar, mpe, uniq, fun x0 close a ha => conv n0 lo up x0 close a ha⟩


/-! ## The headline of Theorem 1 -/

/-- **Theorem 1**, `al = 2`, `T = 1`, smooth `g = gs`, every initial share `n0` in `(.32, .60)`.

The constant path and `mflow` are both mean field equilibria of games A and B; `mflow` is the only
minimiser of the potential problem (cost `n0`), the constant path is not a minimiser; game A does not
move from a state with at least `1 + .32 (N-1)` players in state 1; and then everything in
`pair_of_games`: in B the share converges to `n0 qB 2 t = mflow 2 1 n0 t`. -/
theorem pair_of_games_full (n0 : ℝ) (lo : 32/100 < n0) (up : n0 < 60/100) :
    -- the constant path: an equilibrium of both mean field games, not a minimiser
    (IsMFE 1 gs n0 (fun _ => n0) (fun _ => 0) (fun _ => 0) ∧
      IsMFEB 1 gs 2 n0 (fun _ => n0) (fun _ => 2) (fun _ => 2) ∧
      Flow 1 n0 (fun _ => 0) (fun _ => 0) (fun _ => n0) ∧
      Jcost 1 gs (fun _ => 0) (mrate 2 1) (mflow 2 1 n0)
        < Jcost 1 gs (fun _ => 0) (fun _ => 0) (fun _ => n0)) ∧
    -- mflow: an equilibrium of both, and the unique minimiser
    (IsMFE 1 gs n0 (mflow 2 1 n0) (fun _ => 0) (Zd 2 1) ∧
      IsMFEB 1 gs 2 n0 (mflow 2 1 n0) (fun _ => 0) (Zd 2 1) ∧
      Flow 1 n0 (fun _ => 0) (mrate 2 1) (mflow 2 1 n0) ∧
      Jcost 1 gs (fun _ => 0) (mrate 2 1) (mflow 2 1 n0) = n0 ∧
      ∀ a0 a1 n, Flow 1 n0 a0 a1 n → n0 ≤ Jcost 1 gs a0 a1 n ∧
        (Jcost 1 gs a0 a1 n ≤ n0 → ∀ t ∈ Icc (0:ℝ) 1, n t = mflow 2 1 n0 t)) ∧
    -- game A from a state at or above the threshold
    (∀ N : ℕ, 2 ≤ N → ∀ x0 : Cfg N, 32/100 * ((N-1 : ℕ):ℝ) + 1 ≤ (ones x0 : ℝ) →
      ∀ a, IsMPE 1 (Gex gs) a → IsLaw 1 a x0 (fun _ y => if y = x0 then 1 else 0) ∧
        ∀ p, IsLaw 1 a x0 p → ∀ t ∈ Icc (0:ℝ) 1, ∀ y, p t y = if y = x0 then 1 else 0) ∧
    -- and the statement of `pair_of_games`
    (
    -- the same difference of the terminal costs
    (∀ (N : ℕ) (i : Fin N) (x y : Cfg N), x i = true → y i = false → others x i = others y i →
      GexB gs 2 i x - GexB gs 2 i y = Gex gs i x - Gex gs i y) ∧
    -- the limit of B is the flow of the potential problem ending at n0/4
    (∀ t ∈ Icc (0:ℝ) 1, n0 * qB 2 t = mflow 2 1 n0 t) ∧ n0 * qB 2 1 = n0/4 ∧
    -- both games have exactly one Markov perfect equilibrium for every N
    (∀ N : ℕ, (∃ astar : Fin N → ℝ → Cfg N → ℝ, IsMPE 1 (Gex gs) astar ∧
        ∀ a, IsMPE 1 (Gex gs) a → ∀ i x,
          ∀ᵐ t ∂(volume.restrict (Icc 0 1)), a i t x = astar i t x) ∧
      (∃ bstar : Fin N → ℝ → Cfg N → ℝ, IsMPE 1 (GexB gs 2) bstar ∧
        ∀ a, IsMPE 1 (GexB gs 2) a → ∀ i x,
          ∀ᵐ t ∂(volume.restrict (Icc 0 1)), a i t x = bstar i t x)) ∧
    -- the shares for N large
    ∀ eps : ℝ, 0 < eps → ∃ δ : ℝ, 0 < δ ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (∃ x0 : Cfg N, |(ones x0 : ℝ)/N - n0| ≤ δ) ∧
      ∀ x0 : Cfg N, |(ones x0 : ℝ)/N - n0| ≤ δ →
        (∀ a, IsMPE 1 (Gex gs) a →
          IsLaw 1 a x0 (fun _ y => if y = x0 then 1 else 0) ∧
          ∀ p, IsLaw 1 a x0 p → ∀ t ∈ Icc (0:ℝ) 1, ∀ y, p t y = if y = x0 then 1 else 0) ∧
        (32/100 < (ones x0 : ℝ)/N) ∧
        (∀ a, IsMPE 1 (GexB gs 2) a → (∃ p, IsLaw 1 a x0 p) ∧ ∀ p, IsLaw 1 a x0 p →
          (∀ t ∈ Icc (0:ℝ) 1, (∀ y, 0 ≤ p t y) ∧ ∑ y, p t y = 1 ∧
            ∑ y ∈ Finset.univ.filter (fun y => eps < |(ones y : ℝ)/N - n0 * qB 2 t|), p t y
              < eps) ∧
          ∑ y ∈ Finset.univ.filter (fun y => 30/100 ≤ (ones y : ℝ)/N), p 1 y < eps)) := by
  have D := gs_data
  have n00 : 0 ≤ n0 := by linarith
  have n01 : n0 ≤ 1 := by linarith
  have c1 : cc 2 1 = 1 := by norm_num [cc]
  have up' : n0 < 30/100 * (1 + cc 2 1) := by rw [c1]; linarith
  have e : 2 * n0/(1 + cc 2 1) = n0 := by rw [c1]; ring
  have md := minimiser_data D n00 n01 up'
  simp only [e] at md
  obtain ⟨⟨Fm, Jm⟩, all⟩ := md
  obtain ⟨mA, mB⟩ := mflow_mfe D n00 up'
  obtain ⟨lt, Fc, _⟩ := stay_not_optimal D lo n01 up'
  refine ⟨⟨stay_mfe D lo, stay_mfeB D lo, Fc, lt _ _ _ Fc (by linarith)⟩,
    ⟨mA, mB, Fm, Jm, all⟩, fun N N2 x0 hx a ha => example_stays_ge D N2 ha x0 hx,
    pair_of_games n0 lo up⟩

end B93
