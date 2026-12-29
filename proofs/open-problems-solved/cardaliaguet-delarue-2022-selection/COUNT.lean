/- COUNT.lean: the law of the number of players in state 0 in the N-player Nash system of the two-level
example (the barrier argument, sections 0, 1 and 3), and the comparison with the planner.
Imports Mathlib and EXIT.lean, EXITD.lean (lattice solution `Exit.lv`, flows `Exit.AdmD`).
The hypothesis `Bound M`, the upper bound for the lattice solution far behind the front, is
proved in COUNTJOIN.lean. -/
import EXITD

set_option linter.all false
set_option maxHeartbeats 800000

namespace COUNT

open Set Real Finset Filter MeasureTheory Exit
open scoped Topology

/-! ## 1. The data -/

/-- terminal cost: 14 on [0,1/24], linear from 14 to 2/7 on [1/24,1/18], 2/7 on [1/18,1] -/
noncomputable def g2 (y : ℝ) : ℝ := max (2/7) (min 14 (2/7 + (1/18 - y) * (14 - 2/7) / (1/72)))

/-- the reduced solution lam_n(t) for M other players, data g2(n/M) -/
noncomputable def lam (M n : ℕ) (t : ℝ) : ℝ := lv (fun n : ℕ => g2 ((n:ℝ)/M)) n t

/-- the explicit curve behind which the bound on lam is needed -/
noncomputable def front (t : ℝ) : ℝ := 799/1000 * ((7+t)/10) ^ ((17:ℝ)/8) - 1/100000

/-- **The hypothesis**: behind `front`, lam_n is at most b + 1/1000. -/
def Bound (M : ℕ) : Prop :=
  ∀ n ≤ M, ∀ t ∈ Icc (0:ℝ) 3, front t ≤ (n:ℝ)/M → lam M n t ≤ b t + 1/1000

/-- the front Y(t) of the barrier argument section 1: y1 (R(0)/R(t))^(17/8), y1 = 1/18 + 1/1000, R = ln(a/b) -/
noncomputable def Yf (t : ℝ) : ℝ := (1/18 + 1/1000) * (log (a 0 / b 0) / log (a t / b t)) ^ ((17:ℝ)/8)

lemma g2_pos (y : ℝ) : 0 < g2 y := lt_of_lt_of_le (by norm_num) (le_max_left _ _)

/-! ## 2. the barrier's front lies below `front` -/

lemma le_rpow178 {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (h : x^8 ≤ y^17) : x ≤ y ^ ((17:ℝ)/8) := by
  have e : (y ^ ((17:ℝ)/8))^8 = y^17 := by
    rw [← rpow_natCast, ← rpow_mul y0, ← rpow_natCast y 17]; norm_num
  exact (pow_le_pow_iff_left₀ x0 (rpow_nonneg y0 _) (by norm_num : (8:ℕ) ≠ 0)).1 (e ▸ h)

lemma rpow178_le {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (h : x^17 ≤ y^8) : x ^ ((17:ℝ)/8) ≤ y := by
  have e : (x ^ ((17:ℝ)/8))^8 = x^17 := by
    rw [← rpow_natCast, ← rpow_mul x0, ← rpow_natCast x 17]; norm_num
  exact (pow_le_pow_iff_left₀ (rpow_nonneg x0 _) y0 (by norm_num : (8:ℕ) ≠ 0)).1 (e ▸ h)

lemma ratio_ab {t : ℝ} (t0 : 0 ≤ t) : a t / b t = 7*(7+t)/(1+7*t) := by
  unfold a b
  have h1 : (1+7*t) ≠ 0 := by positivity
  have h2 : (7+t) ≠ 0 := by positivity
  have h3 : (1+t/7) ≠ 0 := by positivity
  field_simp
  ring

lemma ratio_gt {t : ℝ} (t0 : 0 ≤ t) (t3 : t ≤ 3) : 1 < a t / b t := by
  rw [ratio_ab t0, one_lt_div (by linarith)]; linarith

/-- (7+t) R(t) does not increase -/
lemma Rmono {t : ℝ} (t0 : 0 ≤ t) (t3 : t ≤ 3) : 10 * log (a 3 / b 3) ≤ (7+t) * log (a t / b t) := by
  set f : ℝ → ℝ := fun s => (7+s) * log (7*(7+s)/(1+7*s)) with hf
  have d : ∀ s, 0 ≤ s → HasDerivAt f (log (7*(7+s)/(1+7*s)) - 48/(1+7*s)) s := by
    intro s s0
    have h1 : (1+7*s) ≠ 0 := by positivity
    have h2 : (7+s) ≠ 0 := by positivity
    have q : 7*(7+s)/(1+7*s) ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) h2) h1
    have num : HasDerivAt (fun s : ℝ => 7*(7+s)) 7 s := by
      simpa using ((hasDerivAt_id s).const_add 7).const_mul (7:ℝ)
    have den : HasDerivAt (fun s : ℝ => 1+7*s) 7 s := by
      simpa using ((hasDerivAt_id s).const_mul (7:ℝ)).const_add 1
    have := (((hasDerivAt_id s).const_add 7).mul ((num.div den h1).log q))
    refine this.congr_deriv ?_
    simp only [Pi.div_apply, id_eq]
    field_simp
    ring
  have anti : AntitoneOn f (Icc 0 3) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 3)
      (fun s hs => (d s hs.1).continuousAt.continuousWithinAt)
      (f' := fun s => log (7*(7+s)/(1+7*s)) - 48/(1+7*s))
      (fun s hs => (d s (interior_subset hs).1).hasDerivWithinAt) (fun s hs => ?_)
    have s0 := (interior_subset hs : s ∈ Icc (0:ℝ) 3).1
    have p : 0 < 7*(7+s)/(1+7*s) := by positivity
    have h := log_le_sub_one_of_pos p
    have e : 7*(7+s)/(1+7*s) - 1 = 48/(1+7*s) := by
      have : (1+7*s) ≠ 0 := by positivity
      field_simp; ring
    linarith
  have := anti ⟨t0, t3⟩ (right_mem_Icc.2 (by norm_num : (0:ℝ) ≤ 3)) t3
  rw [ratio_ab t0, ratio_ab (by norm_num : (0:ℝ) ≤ 3)]
  simp only [hf] at this
  norm_num at this ⊢
  linarith

lemma log49 : log 49 ≤ 39/10 := by
  rw [log_le_iff_le_exp (by norm_num)]
  have h1 : exp (1/10) ≤ 10/9 := by
    have := exp_bound_div_one_sub_of_interval (x := 1/10) (by norm_num) (by norm_num)
    norm_num at this ⊢; linarith
  have h4 : exp 4 = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
  have e : exp (39/10) * exp (1/10) = exp 4 := by rw [← exp_add]; norm_num
  have h2 : (2.718:ℝ)^4 ≤ exp 1 ^ 4 :=
    pow_le_pow_left₀ (by norm_num) (by have := exp_one_gt_d9; linarith) 4
  have h3 := mul_le_mul_of_nonneg_left h1 (exp_pos (39/10)).le
  norm_num at h2
  linarith

lemma log3511 : 231/200 ≤ log (35/11) := by
  rw [le_log_iff_exp_le (by norm_num)]
  have h1 : exp (31/200) ≤ 1.1679 := by
    have := exp_bound' (x := 31/200) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢
    linarith
  have e : exp (231/200) = exp 1 * exp (31/200) := by rw [← exp_add]; norm_num
  have h2 : exp 1 ≤ 2.7182818286 := exp_one_lt_d9.le
  rw [e]
  have := mul_le_mul h2 h1 (exp_pos _).le (by norm_num : (0:ℝ) ≤ 2.7182818286)
  norm_num at this ⊢
  linarith

lemma base_low {s : ℝ} (h : 7/10 ≤ s) : 4631/10000 ≤ s ^ ((17:ℝ)/8) := by
  have h7 : (4631:ℝ)/10000 ≤ (7/10) ^ ((17:ℝ)/8) :=
    le_rpow178 (by norm_num) (by norm_num) (by norm_num)
  exact h7.trans (rpow_le_rpow (by norm_num) h (by norm_num))

theorem Yf_le_front {t : ℝ} (t0 : 0 ≤ t) (t3 : t ≤ 3) : Yf t + 1/100 ≤ front t := by
  have e0 : a 0 / b 0 = 49 := by rw [ratio_ab le_rfl]; norm_num
  have e3 : a 3 / b 3 = 35/11 := by rw [ratio_ab (by norm_num)]; norm_num
  have R0 : 0 ≤ log 49 := log_nonneg (by norm_num)
  have R3 : 0 < log (35/11) := log_pos (by norm_num)
  have Rt : 0 < log (a t / b t) := log_pos (ratio_gt t0 t3)
  have z0 : 0 ≤ (7+t)/10 := by positivity
  have mono := Rmono t0 t3
  rw [e3] at mono
  have r1 : log (a 0 / b 0) / log (a t / b t) ≤ (339/100) * ((7+t)/10) := by
    rw [e0, div_le_iff₀ Rt]
    have h1 := log3511
    have h2 := log49
    have h3 : (339/100) * (231/200) ≤ (339/100) * log (35/11) := mul_le_mul_of_nonneg_left h1 (by norm_num)
    linarith
  have r2 : (log (a 0 / b 0) / log (a t / b t)) ^ ((17:ℝ)/8)
      ≤ (339/100) ^ ((17:ℝ)/8) * ((7+t)/10) ^ ((17:ℝ)/8) := by
    rw [← mul_rpow (by norm_num) z0]
    exact rpow_le_rpow (div_nonneg (e0 ▸ R0) Rt.le) r1 (by norm_num)
  have c : (339/100 : ℝ) ^ ((17:ℝ)/8) ≤ 13437/1000 :=
    rpow178_le (by norm_num) (by norm_num) (by norm_num)
  have zl := base_low (s := (7+t)/10) (by linarith)
  have r3 := r2.trans (mul_le_mul_of_nonneg_right c (rpow_nonneg z0 _))
  unfold Yf front
  nlinarith

/-- bound in the form of the barrier argument implies `Bound`. -/
theorem bound_of_Yf {M : ℕ}
    (h : ∀ n ≤ M, ∀ t ∈ Icc (0:ℝ) 3, Yf t + 1/100 ≤ (n:ℝ)/M → lam M n t ≤ b t + 1/1000) : Bound M :=
  fun n nM t ht hf => h n nM t ht ((Yf_le_front ht.1 ht.2).trans hf)

/-! ## 3. Chains that move down one level at a time: existence -/

section Levels
variable {Ω : Type*} [Fintype Ω] (lev : Ω → ℕ) (B : ℕ) (w : Ω → Ω → ℝ → ℝ) (r : ℕ → ℝ → ℝ) (init : Ω → ℝ)

noncomputable def It (k : ℕ) (s : ℝ) : ℝ := ∫ u in (0:ℝ)..s, r k u

noncomputable def iter : ℕ → Ω → ℝ → ℝ
  | 0, x, s => exp (-(It r (lev x) s)) * init x
  | n+1, x, s => exp (-(It r (lev x) s)) *
      (init x + ∫ u in (0:ℝ)..s, exp (It r (lev x) u) * ∑ y, w y x u * iter n y u)

/-- p' x = -r(lev x) p x + sum_y w(y,x) p y has a solution with any initial value, if every transition
y -> x lowers the level by one -/
theorem exists_solution (rc : ∀ k, Continuous (r k)) (wc : ∀ y x, Continuous (w y x))
    (hlev : ∀ x, lev x ≤ B) (hw : ∀ y x, lev y ≠ lev x + 1 → ∀ s, w y x s = 0) :
    ∃ p : Ω → ℝ → ℝ, (∀ x, p x 0 = init x) ∧
      ∀ x s, HasDerivAt (p x) (-(r (lev x) s) * p x s + ∑ y, w y x s * p y s) s := by
  have Ic : ∀ k, Continuous (It r k) := fun k =>
    intervalIntegral.continuous_primitive (fun u v => (rc k).intervalIntegrable u v) 0
  have Id : ∀ k s, HasDerivAt (It r k) (r k s) s := fun k s =>
    ((rc k).integral_hasStrictDerivAt 0 s).hasDerivAt
  have gc : ∀ (q : Ω → ℝ → ℝ), (∀ y, Continuous (q y)) → ∀ x,
      Continuous fun u => exp (It r (lev x) u) * ∑ y, w y x u * q y u := fun q qc x =>
    (continuous_exp.comp (Ic _)).mul (continuous_finsetSum _ fun y _ => (wc y x).mul (qc y))
  have cont : ∀ n x, Continuous (iter lev w r init n x) := by
    intro n
    induction n with
    | zero => exact fun x => (continuous_exp.comp (Ic _).neg).mul continuous_const
    | succ n ih =>
      intro x
      exact (continuous_exp.comp (Ic _).neg).mul (continuous_const.add
        (intervalIntegral.continuous_primitive (fun u v => (gc _ ih x).intervalIntegrable u v) 0))
  have stab : ∀ n x, B ≤ n + lev x → ∀ s, iter lev w r init (n+1) x s = iter lev w r init n x s := by
    intro n
    induction n with
    | zero =>
      intro x hx s
      have z : ∀ u y, w y x u = 0 := fun u y => hw y x (by have := hlev y; have := hlev x; omega) u
      simp [iter, z]
    | succ n ih =>
      intro x hx s
      have e : ∀ u y, w y x u * iter lev w r init (n+1) y u = w y x u * iter lev w r init n y u := by
        intro u y
        by_cases h : lev y = lev x + 1
        · rw [ih y (by omega) u]
        · rw [hw y x h u, zero_mul, zero_mul]
      show exp _ * (_ + ∫ u in (0:ℝ)..s, exp _ * ∑ y, w y x u * iter lev w r init (n+1) y u)
        = exp _ * (_ + ∫ u in (0:ℝ)..s, exp _ * ∑ y, w y x u * iter lev w r init n y u)
      simp only [e]
  set p : Ω → ℝ → ℝ := iter lev w r init (B+1) with hp
  have fix : ∀ x s, p x s = exp (-(It r (lev x) s)) *
      (init x + ∫ u in (0:ℝ)..s, exp (It r (lev x) u) * ∑ y, w y x u * p y u) := by
    intro x s
    have e : ∀ u y, w y x u * p y u = w y x u * iter lev w r init B y u := by
      intro u y
      by_cases h : lev y = lev x + 1
      · rw [hp, stab B y (by omega) u]
      · rw [hw y x h u, zero_mul, zero_mul]
    simp only [e]
    rfl
  refine ⟨p, fun x => ?_, fun x s => ?_⟩
  · rw [fix]; simp [It]
  · have pc : ∀ y, Continuous (p y) := cont (B+1)
    have d1 := (Id (lev x) s).neg.exp
    have d2 := (((gc p pc x).integral_hasStrictDerivAt 0 s).hasDerivAt).const_add (init x)
    have d := d1.mul d2
    have f : p x = fun s => exp (-(It r (lev x) s)) *
        (init x + ∫ u in (0:ℝ)..s, exp (It r (lev x) u) * ∑ y, w y x u * p y u) := funext (fix x)
    have val := fix x s
    have key : exp (-(It r (lev x) s)) * exp (It r (lev x) s) = 1 := by
      rw [← exp_add]; simp
    have E : -(r (lev x) s) * p x s + ∑ y, w y x s * p y s
        = exp (-(It r (lev x) s)) * -(r (lev x) s) *
            (init x + ∫ u in (0:ℝ)..s, exp (It r (lev x) u) * ∑ y, w y x u * p y u)
          + exp (-(It r (lev x) s)) * (exp (It r (lev x) s) * ∑ y, w y x s * p y s) := by
      rw [← mul_assoc (exp (-(It r (lev x) s))), key, one_mul, val]; ring
    rw [E]
    conv => enter [1]; rw [f]
    exact d

end Levels

/-! ## 4. The pure death chain on {0, ..., K} -/

lemma mono_of_deriv {S : ℝ} {f f' : ℝ → ℝ} (hd : ∀ s ∈ Icc 0 S, HasDerivWithinAt f (f' s) (Icc 0 S) s)
    (h : ∀ s ∈ Icc 0 S, 0 ≤ f' s) : MonotoneOn f (Icc 0 S) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 S) (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).mono interior_subset) (fun s hs => h s (interior_subset hs))

/-- f' = -c f + q with q >= 0 and f 0 >= 0 gives f >= 0 -/
lemma scalar_nonneg {S : ℝ} {f q c : ℝ → ℝ} (cc : Continuous c)
    (hd : ∀ s ∈ Icc 0 S, HasDerivWithinAt f (-(c s) * f s + q s) (Icc 0 S) s)
    (hq : ∀ s ∈ Icc 0 S, 0 ≤ q s) (h0 : 0 ≤ f 0) : ∀ s ∈ Icc 0 S, 0 ≤ f s := by
  intro s hs
  set C : ℝ → ℝ := fun s => ∫ u in (0:ℝ)..s, c u with hC
  have Cd : ∀ s, HasDerivAt C (c s) s := fun s => (cc.integral_hasStrictDerivAt 0 s).hasDerivAt
  have d : ∀ u ∈ Icc 0 S, HasDerivWithinAt (fun u => f u * exp (C u)) (q u * exp (C u)) (Icc 0 S) u := by
    intro u hu
    refine ((hd u hu).mul (Cd u).exp.hasDerivWithinAt).congr_deriv ?_
    ring
  have m := mono_of_deriv d fun u hu => mul_nonneg (hq u hu) (exp_pos _).le
  have z : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl, hs.1.trans hs.2⟩
  have le := m z hs hs.1
  have c0 : C 0 = 0 := by simp [hC]
  simp only [c0, exp_zero, mul_one] at le
  exact nonneg_of_mul_nonneg_left (h0.trans le) (exp_pos _)

/-- forward equations of the chain with rate r k at level k, started at K0 -/
structure Fwd (K K0 : ℕ) (r L : ℕ → ℝ → ℝ) (S : ℝ) : Prop where
  eq : ∀ k ≤ K, ∀ s ∈ Icc 0 S,
    HasDerivWithinAt (L k) (-(r k s) * L k s + r (k+1) s * L (k+1) s) (Icc 0 S) s
  top : ∀ k, K < k → ∀ s, L k s = 0
  init : ∀ k ≤ K, L k 0 = if k = K0 then 1 else 0

section Chain
variable {K K0 : ℕ} {r L : ℕ → ℝ → ℝ} {S : ℝ}

/-- existence -/
theorem chain_exists (rc : ∀ k, Continuous (r k)) (r0 : ∀ s, r 0 s = 0) :
    ∃ L, Fwd K K0 r L S := by
  set w : Fin (K+1) → Fin (K+1) → ℝ → ℝ := fun y x s => if y.val = x.val + 1 then r y.val s else 0 with hw
  obtain ⟨p, p0, pd⟩ := exists_solution (Ω := Fin (K+1)) (fun x => x.val) K w r
    (fun x => if x.val = K0 then 1 else 0) rc
    (fun y x => by
      by_cases h : y.val = x.val + 1
      · simp only [hw, if_pos h]; exact rc _
      · simp only [hw, if_neg h]; exact continuous_const)
    (fun x => Nat.lt_succ_iff.1 x.isLt) (fun y x h s => by simp only [hw, if_neg h])
  set L : ℕ → ℝ → ℝ := fun k s => if h : k < K+1 then p ⟨k, h⟩ s else 0 with hL
  refine ⟨L, ?_, fun k hk s => ?_, fun k hk => ?_⟩
  · intro k hk s _
    have kl : k < K+1 := by omega
    have f : L k = p ⟨k, kl⟩ := funext fun s => by simp only [hL, dif_pos kl]
    have inflow : ∑ y, w y ⟨k, kl⟩ s * p y s = r (k+1) s * L (k+1) s := by
      by_cases h : k+1 < K+1
      · rw [sum_eq_single (⟨k+1, h⟩ : Fin (K+1))]
        · simp only [hw, hL, dif_pos h, if_true]
        · intro y _ hy
          have : y.val ≠ k+1 := fun e => hy (Fin.ext e)
          simp only [hw, if_neg this, zero_mul]
        · exact fun q => absurd (Finset.mem_univ _) q
      · have z : L (k+1) s = 0 := by simp only [hL, dif_neg h]
        rw [z, mul_zero]
        refine sum_eq_zero fun y _ => ?_
        have : y.val ≠ k+1 := fun e => h (e ▸ y.isLt)
        simp only [hw, if_neg this, zero_mul]
    have d := (pd ⟨k, kl⟩ s).hasDerivWithinAt (s := Icc 0 S)
    rw [inflow] at d
    rw [f]
    exact d
  · have : ¬ k < K+1 := by omega
    simp only [hL, dif_neg this]
  · have kl : k < K+1 := by omega
    simp only [hL, dif_pos kl, p0]

variable (h : Fwd K K0 r L S) (rc : ∀ k, Continuous (r k)) (rn : ∀ k, ∀ s ∈ Icc 0 S, 0 ≤ r k s)
include h

include rc rn in
/-- nonnegativity, for every solution -/
theorem chain_nonneg (k : ℕ) : ∀ s ∈ Icc 0 S, 0 ≤ L k s := by
  have main : ∀ d k, K < k + d → ∀ s ∈ Icc 0 S, 0 ≤ L k s := by
    intro d
    induction d with
    | zero => intro k hk s _; rw [h.top k (by omega)]
    | succ d ih =>
      intro k hk s hs
      by_cases kK : K < k
      · rw [h.top k kK]
      have kK : k ≤ K := by omega
      refine scalar_nonneg (rc k) (q := fun s => r (k+1) s * L (k+1) s) (h.eq k kK)
        (fun u hu => mul_nonneg (rn _ u hu) (ih (k+1) (by omega) u hu)) ?_ s hs
      rw [h.init k kK]; split <;> norm_num
  exact main (K+1) k (by omega)

/-- the generator identity: d/ds of sum L_k H_k = sum L_k (dH_k + r_k (H_{k-1} - H_k)) -/
theorem chain_deriv (r0 : ∀ s, r 0 s = 0) (H H' : ℕ → ℝ → ℝ) (hH : ∀ k, ∀ s ∈ Icc 0 S, HasDerivAt (H k) (H' k s) s) :
    ∀ s ∈ Icc 0 S, HasDerivWithinAt (fun s => ∑ k ∈ range (K+1), L k s * H k s)
      (∑ k ∈ range (K+1), L k s * (H' k s + r k s * (H (k-1) s - H k s))) (Icc 0 S) s := by
  intro s hs
  have d := HasDerivWithinAt.fun_sum (u := range (K+1)) (A := fun k s => L k s * H k s)
    (A' := fun k => (-(r k s) * L k s + r (k+1) s * L (k+1) s) * H k s + L k s * H' k s)
    (s := Icc 0 S) (x := s)
    (fun k hk => (h.eq k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) s hs).mul (hH k s hs).hasDerivWithinAt)
  refine d.congr_deriv ?_
  have tel := sum_range_sub (fun k => r k s * L k s * H (k-1) s) (K+1)
  have z : r (K+1) s * L (K+1) s * H (K+1-1) s - r 0 s * L 0 s * H (0-1) s = 0 := by
    rw [r0, h.top (K+1) (by omega)]; ring
  rw [z] at tel
  rw [← sub_eq_zero, ← sum_sub_distrib, ← tel]
  refine sum_congr rfl fun k _ => ?_
  simp only [Nat.add_sub_cancel]
  ring

/-- total mass one -/
theorem chain_mass (r0 : ∀ s, r 0 s = 0) (K0K : K0 ≤ K) : ∀ s ∈ Icc 0 S, ∑ k ∈ range (K+1), L k s = 1 := by
  intro s hs
  have d := chain_deriv h r0 (fun _ _ => 1) (fun _ _ => 0) (fun _ _ _ => hasDerivAt_const _ _)
  simp only [sub_self, mul_zero, add_zero, mul_one, sum_const_zero] at d
  have m1 := mono_of_deriv d (fun _ _ => le_rfl)
  have m2 := mono_of_deriv (fun u hu => (d u hu).neg) (fun _ _ => by norm_num)
  have z : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl, hs.1.trans hs.2⟩
  have e : ∑ k ∈ range (K+1), L k s = ∑ k ∈ range (K+1), L k 0 :=
    le_antisymm (neg_le_neg_iff.1 (m2 z hs hs.1)) (m1 z hs hs.1)
  rw [e, sum_congr rfl (fun k hk => h.init k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))),
    sum_ite_eq' (range (K+1)) K0, if_pos (Finset.mem_range.2 (by omega))]

end Chain

/-! ## 5. The test function -/

/-- the square of the positive part: convex, C^1 -/
noncomputable def sqp (y : ℝ) : ℝ := (max y 0)^2

lemma sqp_convex (y z : ℝ) : sqp y + 2 * max y 0 * (z - y) ≤ sqp z := by
  unfold sqp
  rcases le_total y 0 with hy | hy
  · rw [max_eq_right hy]; nlinarith [sq_nonneg (max z 0)]
  · rw [max_eq_left hy]
    have h1 := le_max_left z 0
    have := mul_le_mul_of_nonneg_left h1 hy
    nlinarith [sq_nonneg (max z 0 - y)]

lemma sqp_deriv (y : ℝ) : HasDerivAt sqp (2 * max y 0) y := by
  rw [hasDerivAt_iff_isLittleO]
  have big : (fun z => sqp z - sqp y - (z - y) • (2 * max y 0)) =O[𝓝 y] fun z => ‖z - y‖^2 := by
    refine Asymptotics.IsBigO.of_bound 2 (Eventually.of_forall fun z => ?_)
    have low := sqp_convex y z
    have up := sqp_convex z y
    have lip : |max z 0 - max y 0| ≤ |z - y| := abs_max_sub_max_le_abs z y 0
    have m : (max z 0 - max y 0) * (z - y) ≤ (z-y)^2 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, ← sq_abs (z-y), sq]
      exact mul_le_mul_of_nonneg_right lip (abs_nonneg _)
    rw [smul_eq_mul, norm_pow, norm_norm, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      abs_of_nonneg (by nlinarith)]
    nlinarith
  exact big.trans_isLittleO (Asymptotics.isLittleO_pow_sub_sub y one_lt_two)

/-- the lower path used in the penalty -/
noncomputable def qf (s : ℝ) : ℝ := 799/1000 * ((10-s)/10) ^ ((17:ℝ)/8)

lemma qf_deriv {s : ℝ} (s3 : s ≤ 3) : HasDerivAt qf (-((17/8) * qf s / (10-s))) s := by
  have p : (10-s)/10 ≠ 0 := by intro e; have : (10-s)/10 > 0 := by linarith
                               linarith
  have d : HasDerivAt (fun s : ℝ => (10-s)/10) (-1/10) s := by
    simpa using ((hasDerivAt_id s).const_sub 10).div_const 10
  have := (d.rpow_const (p := (17:ℝ)/8) (Or.inl p)).const_mul (799/1000 : ℝ)
  refine this.congr_deriv ?_
  have h10 : (10-s) ≠ 0 := by intro e; linarith
  rw [rpow_sub_one p]
  unfold qf
  field_simp

lemma qf_bounds {s : ℝ} (s0 : 0 ≤ s) (s3 : s ≤ 3) : 37/100 ≤ qf s ∧ qf s ≤ 799/1000 := by
  have z0 : 0 ≤ (10-s)/10 := by linarith
  have low := base_low (s := (10-s)/10) (by linarith)
  have up : ((10-s)/10) ^ ((17:ℝ)/8) ≤ 1 := rpow_le_one z0 (by linarith) (by norm_num)
  unfold qf
  constructor <;> linarith

lemma exp_big {x y : ℝ} (y0 : 0 ≤ y) (h : y ≤ x) : y^6/720 ≤ exp x := by
  have := pow_div_factorial_le_exp (x := y) y0 6
  norm_num [Nat.factorial] at this
  exact this.trans (exp_le_exp.2 h)

/-- **The bound on the count.** If the rate at level k is at most k (2/(10-s) + 1/1000) whenever
(k-1)/M is behind `front`, then with probability at least 0.999 the level at time 3 is at least 0.37 N. -/
theorem count_bound {M K0 : ℕ} (hM : 1000000 ≤ M) (K0low : 4*(M+1) ≤ 5*K0) (K0M : K0 ≤ M+1)
    {r L : ℕ → ℝ → ℝ} (h : Fwd (M+1) K0 r L 3) (rc : ∀ k, Continuous (r k)) (r0 : ∀ s, r 0 s = 0)
    (rn : ∀ k, ∀ s ∈ Icc (0:ℝ) 3, 0 ≤ r k s)
    (hr : ∀ k ≤ M+1, 1 ≤ k → ∀ s ∈ Icc (0:ℝ) 3, front (3-s) ≤ ((k-1 : ℕ):ℝ)/M →
      r k s ≤ k * (2/(10-s) + 1/1000)) :
    999/1000 ≤ ∑ k ∈ (range (M+2)).filter (fun k : ℕ => (37/100) * ((M:ℝ)+1) ≤ (k:ℝ)), L k 3 := by
  set N : ℝ := (M:ℝ)+1 with hN
  have Mr : (1000000:ℝ) ≤ M := by exact_mod_cast hM
  have N6 : (1000000:ℝ) ≤ N := by linarith
  have K0r : 4*N ≤ 5*(K0:ℝ) := by rw [hN]; exact_mod_cast K0low
  set lm : ℝ := N * exp (-(N/6000)) with hlm
  have lm0 : 0 ≤ lm := mul_nonneg (by linarith) (exp_pos _).le
  set P : ℕ → ℝ → ℝ := fun k s => exp (-((k:ℝ) - N * qf s)/64) with hP
  set F : ℕ → ℝ → ℝ := fun k s => 1 - P k s - lm * (3-s) with hF
  set F' : ℕ → ℝ → ℝ := fun k s => P k s * N * ((17/8) * qf s / (10-s)) / 64 + lm with hF'
  have Fd : ∀ k, ∀ s ∈ Icc (0:ℝ) 3, HasDerivAt (F k) (F' k s) s := by
    intro k s hs
    have d0 := ((((qf_deriv hs.2).const_mul N).const_sub (k:ℝ)).neg.div_const 64).exp
    have d1 : HasDerivAt (fun s : ℝ => lm * (3-s)) (lm * -1) s :=
      ((hasDerivAt_id s).const_sub 3).const_mul lm
    refine ((d0.const_sub 1).sub d1).congr_deriv ?_
    simp only [hF', hP, Pi.neg_apply]
    ring
  set H : ℕ → ℝ → ℝ := fun k s => sqp (F k s) with hH
  have Hd : ∀ k, ∀ s ∈ Icc (0:ℝ) 3, HasDerivAt (H k) (2 * max (F k s) 0 * F' k s) s := fun k s hs =>
    (sqp_deriv (F k s)).comp s (Fd k s hs)
  have gen : ∀ k ≤ M+1, ∀ s ∈ Icc (0:ℝ) 3,
      0 ≤ 2 * max (F k s) 0 * F' k s + r k s * (H (k-1) s - H k s) := by
    intro k kM s hs
    have conv := sqp_convex (F k s) (F (k-1) s)
    have conv' := mul_le_mul_of_nonneg_left (show 2 * max (F k s) 0 * (F (k-1) s - F k s)
        ≤ H (k-1) s - H k s by simp only [hH]; linarith) (rn k s hs)
    have fac : 0 ≤ 2 * max (F k s) 0 := by positivity
    have key : 0 < F k s → 0 ≤ F' k s + r k s * (F (k-1) s - F k s) := by
      intro Fpos
      have q := qf_bounds hs.1 hs.2
      have h10 : 0 < 10 - s := by linarith [hs.2]
      have P0 : 0 < P k s := exp_pos _
      have F'0 : 0 ≤ P k s * N * ((17/8) * qf s / (10-s)) / 64 := by
        have : 0 ≤ qf s := by linarith [q.1]
        have : 0 ≤ N := by linarith
        positivity
      rcases Nat.eq_zero_or_pos k with z | k1
      · subst z
        rw [r0, zero_mul, add_zero]
        simp only [hF']; linarith
      have P1 : P k s < 1 := by
        have : 0 ≤ lm * (3-s) := mul_nonneg lm0 (by linarith [hs.2])
        simp only [hF] at Fpos
        linarith
      have kq : N * qf s < k := by
        simp only [hP] at P1
        rw [exp_lt_one_iff] at P1
        linarith
      have kN : (k:ℝ) ≤ N := by rw [hN]; exact_mod_cast kM
      have cast1 : ((k-1 : ℕ):ℝ) = k - 1 := by rw [Nat.cast_sub k1, Nat.cast_one]
      have behind : front (3-s) ≤ ((k-1 : ℕ):ℝ)/M := by
        have e : front (3-s) = qf s - 1/100000 := by
          unfold front qf; rw [show 7+(3-s) = 10-s by ring]
        have M0 : (0:ℝ) < M := by linarith
        rw [e, cast1, le_div_iff₀ M0]
        have : (M:ℝ) = N - 1 := by rw [hN]; ring
        rw [this]
        nlinarith [q.1, q.2]
      have rate := hr k kM k1 s hs behind
      have shift : P (k-1) s = P k s * exp (1/64) := by
        simp only [hP]
        rw [← exp_add, cast1]; congr 1; ring
      have diff : F (k-1) s - F k s = -(P k s * (exp (1/64) - 1)) := by
        simp only [hF]; rw [shift]; ring
      set e := exp (1/64 : ℝ) - 1 with he
      have e0 : 0 ≤ e := by have := add_one_le_exp (1/64 : ℝ); linarith
      have e1 : e ≤ 65/4096 := by
        have := abs_exp_sub_one_sub_id_le (x := 1/64) (by rw [abs_of_nonneg] <;> norm_num)
        have := (abs_le.1 this).2
        norm_num at this ⊢; linarith
      set nu : ℝ := 2/(10-s) + 1/1000 with hnu
      have nu0 : 0 ≤ nu := by have := div_nonneg zero_le_two h10.le; simp only [hnu]; linarith
      have knu : 0 ≤ (k:ℝ) * nu := mul_nonneg (Nat.cast_nonneg _) nu0
      have step : -((k:ℝ) * nu * (P k s * e)) ≤ r k s * (F (k-1) s - F k s) := by
        rw [diff, mul_neg, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_right rate (mul_nonneg P0.le e0)
      have fin : (k:ℝ) * nu * (P k s * e) ≤ P k s * N * ((17/8) * qf s / (10-s)) / 64 + lm := by
        rcases le_or_gt (k:ℝ) ((33/32) * (N * qf s)) with c | c
        · have nu1 : nu ≤ (201/100) / (10-s) := by
            rw [le_div_iff₀ h10]
            have e2 : nu * (10-s) = 2 + (10-s)/1000 := by simp only [hnu]; field_simp
            rw [e2]; linarith [hs.1]
          have Nq : 0 ≤ N * qf s := mul_nonneg (by linarith) (by linarith [q.1])
          have h1 : (k:ℝ) * nu * e ≤ (33/32) * (N * qf s) * ((201/100)/(10-s)) * (65/4096) :=
            mul_le_mul (mul_le_mul c nu1 nu0 (by positivity)) e1 e0
              (mul_nonneg (by positivity) (div_nonneg (by norm_num) h10.le))
          have h2 : (33/32) * (N * qf s) * ((201/100)/(10-s)) * (65/4096)
              ≤ N * ((17/8) * qf s / (10-s)) / 64 := by
            have w : 0 ≤ N * qf s / (10-s) := div_nonneg Nq h10.le
            have l : (33/32) * (N * qf s) * ((201/100)/(10-s)) * (65/4096)
                = (33/32 * (201/100) * (65/4096)) * (N * qf s / (10-s)) := by ring
            have rr : N * ((17/8) * qf s / (10-s)) / 64 = (17/8/64) * (N * qf s / (10-s)) := by ring
            rw [l, rr]
            exact mul_le_mul_of_nonneg_right (by norm_num) w
          have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) P0.le
          have e3 : P k s * (N * ((17/8) * qf s / (10-s)) / 64)
              = P k s * N * ((17/8) * qf s / (10-s)) / 64 := by ring
          have e4 : (k:ℝ) * nu * (P k s * e) = P k s * ((k:ℝ) * nu * e) := by ring
          linarith
        · have Pb : P k s ≤ exp (-(N/6000)) := by
            simp only [hP]
            rw [exp_le_exp]
            have : N * (37/100) ≤ N * qf s := mul_le_mul_of_nonneg_left q.1 (by linarith)
            linarith
          have nu1 : nu ≤ 1 := by
            have : 2/(10-s) ≤ 2/7 := div_le_div_of_nonneg_left zero_le_two (by norm_num) (by linarith [hs.2])
            simp only [hnu]; linarith
          have h1 : (k:ℝ) * nu ≤ N := by
            have := mul_le_mul kN nu1 nu0 (by linarith : (0:ℝ) ≤ N)
            linarith
          have h2 : P k s * e ≤ exp (-(N/6000)) :=
            (mul_le_mul_of_nonneg_left (by linarith : e ≤ 1) P0.le).trans (by linarith)
          have h3 := mul_le_mul h1 h2 (mul_nonneg P0.le e0) (by linarith : (0:ℝ) ≤ N)
          simp only [hlm]
          linarith
      simp only [hF']
      linarith
    rcases le_or_gt (F k s) 0 with c | c
    · rw [max_eq_right c] at conv' ⊢
      simp only [mul_zero, zero_mul] at conv' ⊢
      linarith
    · have := mul_nonneg fac (key c)
      have e : 2 * max (F k s) 0 * (F' k s + r k s * (F (k-1) s - F k s))
          = 2 * max (F k s) 0 * F' k s + r k s * (2 * max (F k s) 0 * (F (k-1) s - F k s)) := by ring
      linarith
  have der := chain_deriv h r0 H (fun k s => 2 * max (F k s) 0 * F' k s) Hd
  have mono := mono_of_deriv der fun s hs => sum_nonneg fun k hk =>
    mul_nonneg (chain_nonneg h rc rn k s hs) (gen k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) s hs)
  have z : (0:ℝ) ∈ Icc (0:ℝ) 3 := ⟨le_rfl, by norm_num⟩
  have t3 : (3:ℝ) ∈ Icc (0:ℝ) 3 := ⟨by norm_num, le_rfl⟩
  have le := mono z t3 (by norm_num)
  have at0 : ∑ k ∈ range (M+1+1), L k 0 * H k 0 = H K0 0 := by
    rw [sum_eq_single K0]
    · rw [h.init K0 K0M, if_pos rfl, one_mul]
    · intro k hk ne
      rw [h.init k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), if_neg ne, zero_mul]
    · exact fun q => absurd (Finset.mem_range.2 (by omega)) q
  have start : 999/1000 ≤ H K0 0 := by
    have q0 : qf 0 = 799/1000 := by unfold qf; norm_num
    have P0 : P K0 0 ≤ 1/10000 := by
      simp only [hP, q0]
      rw [neg_div, exp_neg]
      have big : (10000:ℝ) ≤ exp (((K0:ℝ) - N * (799/1000))/64) := by
        refine le_trans ?_ (exp_big (y := 15) (by norm_num) (by linarith))
        norm_num
      rw [one_div]
      exact inv_anti₀ (by norm_num) big
    have L0 : lm ≤ 1/10000 := by
      simp only [hlm]
      rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
      have big := pow_div_factorial_le_exp (x := N/6000) (by positivity) 6
      norm_num [Nat.factorial] at big
      have N5 : (1000000:ℝ)^5 ≤ N^5 := pow_le_pow_left₀ (by norm_num) N6 5
      have N60 : N * 10000 ≤ (N/6000)^6/720 := by
        have e : (N/6000)^6/720 = N * (N^5 / (6000^6 * 720)) := by ring
        rw [e]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        rw [le_div_iff₀ (by positivity)]
        refine le_trans ?_ N5
        norm_num
      linarith
    have Fv : 999/1000 + 3/5000 ≤ F K0 0 := by
      simp only [hF, sub_zero]; linarith
    have : F K0 0 ≤ max (F K0 0) 0 := le_max_left _ _
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 999/1000 + 3/5000) (Fv.trans this) 2
    refine le_trans (by norm_num) this
  have finish : ∑ k ∈ range (M+1+1), L k 3 * H k 3
      ≤ ∑ k ∈ (range (M+2)).filter (fun k : ℕ => (37/100) * N ≤ (k:ℝ)), L k 3 := by
    rw [sum_filter]
    refine sum_le_sum fun k hk => ?_
    have Lk := chain_nonneg h rc rn k 3 t3
    have F1 : F k 3 ≤ 1 := by
      have : 0 < P k 3 := exp_pos _
      simp only [hF, sub_self, mul_zero, sub_zero]; linarith
    split
    · refine mul_le_of_le_one_right Lk ?_
      exact pow_le_one₀ (le_max_right _ _) (max_le F1 zero_le_one)
    · rename_i c
      push Not at c
      have q := (qf_bounds t3.1 t3.2).1
      have : N * (37/100) ≤ N * qf 3 := mul_le_mul_of_nonneg_left q (by linarith)
      have P1 : 1 ≤ P k 3 := by
        simp only [hP]
        exact one_le_exp (by linarith)
      have F0 : F k 3 ≤ 0 := by simp only [hF, sub_self, mul_zero, sub_zero]; linarith
      have : H k 3 = 0 := by simp only [hH, sqp, max_eq_right F0]; norm_num
      rw [this, mul_zero]
  simp only [at0] at le
  exact start.trans (le.trans finish)

/-! ## 6. The N-player Nash system with the two-level terminal cost
`sol_nashG` and `nash_uniqueG` are `sol_nashD` and `nash_uniqueD` with the terminal cost as a
parameter. -/

variable {m N : ℕ}

/-- the Nash system of EXITD.lean (`Exit.NashSysD`) with terminal cost gg; t = time to go -/
structure NashSysG (gg : ℝ → ℝ) (T : ℝ) (v : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ) : Prop where
  eq : ∀ i x, ∀ t ∈ Icc 0 T, HasDerivWithinAt (v i x)
    (-(∑ k, (rateD v i x k t)^2)/2
      + ∑ j ∈ univ.erase i, ∑ k, rateD v j x k t * (v i (Function.update x j k) t - v i x t)) (Icc 0 T) t
  init : ∀ i x, v i x 0 = if x i = 0 then gg ((othD x i : ℝ)/((N:ℝ)-1)) else 0

lemma sol_nashG {gg : ℝ → ℝ} {gm : ℕ → ℝ} (gp : ∀ n, 0 < gm n) (hg : ∀ n : ℕ, gm n = gg ((n:ℝ)/((N:ℝ)-1))) (T : ℝ) :
    NashSysG gg T (solD gm : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ) := by
  set E : Finset (Fin (m+1)) := univ.erase 0 with hE
  have Ec : (E.card : ℝ) = m := by rw [hE, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; simp
  constructor
  · intro i x t ht
    have mt : 0 ≤ (m:ℝ)*t := mul_nonneg (Nat.cast_nonneg _) ht.1
    have pos : ∀ n, 0 < lv gm n (m*t) := fun n => (lv_props gp n).2.1 _
    have nonneg : ∀ (j : Fin N) (y : Fin N → Fin (m+1)), 0 ≤ (solD gm : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ) j y t := by
      intro j y; unfold solD; split
      · exact (pos _).le
      · exact le_rfl
    by_cases hi : x i = 0
    · set n := othD x i with hn
      set l := lv gm n (m*t) with hl
      have ratej : ∀ j : Fin N, x j = 0 → ∀ k, rateD (solD gm) j x k t = if k = 0 then 0 else lv gm (othD x j) (m*t) := by
        intro j hj k
        unfold rateD solD
        rw [if_pos hj, Function.update_self]
        by_cases k0 : k = 0
        · rw [if_pos k0, if_pos k0, othD_update_self]
          simp
        · rw [if_neg k0, if_neg k0, sub_zero]
          exact max_eq_left (pos _).le
      have own : ∑ k, (rateD (solD gm) i x k t)^2 = m * l^2 := by
        have o : ∀ k : Fin (m+1), (rateD (solD gm) i x k t)^2 = if k = 0 then 0 else l^2 := fun k => by
          rw [ratej i hi k, ← hn, ← hl]; split <;> simp
        rw [sum_congr rfl fun k _ => o k, ← add_sum_erase univ (fun k : Fin (m+1) => if k = 0 then (0:ℝ) else l^2) (mem_univ 0),
          if_pos rfl, zero_add, sum_congr rfl (fun k hk => if_neg (ne_of_mem_erase hk)), sum_const,
          nsmul_eq_mul, ← hE, Ec]
      have others : ∀ j ∈ univ.erase i, ∑ k, rateD (solD gm) j x k t
            * (solD gm i (Function.update x j k) t - solD gm i x t)
          = if x j = 0 then (m:ℝ) * (l * (lv gm (n-1) (m*t) - l)) else 0 := by
        intro j hj
        have ji := ne_of_mem_erase hj
        by_cases hx : x j = 0
        · rw [if_pos hx]
          have o : ∀ k : Fin (m+1), rateD (solD gm) j x k t
                * (solD gm i (Function.update x j k) t - solD gm i x t)
              = if k = 0 then 0 else l * (lv gm (n-1) (m*t) - l) := fun k => by
            rw [ratej j hx k, othD_both hi hx, ← hn, ← hl]
            by_cases k0 : k = 0
            · rw [if_pos k0, if_pos k0, zero_mul]
            · rw [if_neg k0, if_neg k0]
              unfold solD
              rw [Function.update_of_ne ji.symm, if_pos hi, if_pos hi, othD_leave ji hx k0, ← hn, ← hl]
          rw [sum_congr rfl fun k _ => o k, ← add_sum_erase univ
              (fun k : Fin (m+1) => if k = 0 then (0:ℝ) else l * (lv gm (n-1) (m*t) - l)) (mem_univ 0),
            if_pos rfl, zero_add, sum_congr rfl (fun k hk => if_neg (ne_of_mem_erase hk)), sum_const,
            nsmul_eq_mul, ← hE, Ec]
        · rw [if_neg hx]
          refine sum_eq_zero fun k _ => ?_
          have z : rateD (solD gm) j x k t = 0 := by
            unfold rateD
            have z0 : (solD gm : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ) j x t = 0 := by
              unfold solD; rw [if_neg hx]
            rw [z0, zero_sub]
            exact max_eq_right (neg_nonpos.2 (nonneg _ _))
          rw [z, zero_mul]
      have S : ∑ j ∈ univ.erase i, ∑ k, rateD (solD gm) j x k t
            * (solD gm i (Function.update x j k) t - solD gm i x t)
          = (n:ℝ) * ((m:ℝ) * (l * (lv gm (n-1) (m*t) - l))) := by
        rw [sum_congr rfl others, ← sum_filter, sum_const, nsmul_eq_mul]
        rfl
      have f : (solD gm : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ) i x = fun s => lv gm n (m*s) := by
        funext s; unfold solD; rw [if_pos hi, ← hn]
      rw [own, S, f]
      have d := ((lv_props gp n).2.2.2 (m*t) mt)
      have inner : HasDerivWithinAt (fun s : ℝ => (m:ℝ)*s) (m*1) (Icc 0 T) t :=
        ((hasDerivAt_id t).const_mul (m:ℝ)).hasDerivWithinAt
      have c := d.comp t inner (fun s hs => mul_nonneg (Nat.cast_nonneg _) hs.1)
      refine c.congr_deriv ?_
      rw [← hl]; ring
    · have z : ∀ y : Fin N → Fin (m+1), y i = x i → (solD gm : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ) i y = fun _ => 0 := by
        intro y hy; funext s; unfold solD; rw [if_neg (by rw [hy]; exact hi)]
      have own : ∑ k, (rateD (solD gm) i x k t)^2 = 0 := by
        refine sum_eq_zero fun k _ => ?_
        have q : rateD (solD gm) i x k t = 0 := by
          unfold rateD
          rw [z x rfl, zero_sub]
          exact max_eq_right (neg_nonpos.2 (nonneg _ _))
        rw [q]; ring
      have others : ∑ j ∈ univ.erase i, ∑ k, rateD (solD gm) j x k t
          * (solD gm i (Function.update x j k) t - solD gm i x t) = 0 := by
        refine sum_eq_zero fun j hj => sum_eq_zero fun k _ => ?_
        rw [z x rfl, z (Function.update x j k) (by rw [Function.update_of_ne (ne_of_mem_erase hj).symm])]
        simp
      rw [own, others, z x rfl]
      simpa using (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt
  · intro i x
    unfold solD
    rw [mul_zero, (lv_props gp _).2.2.1, hg]

theorem nash_uniqueG {gg : ℝ → ℝ} {T : ℝ} {v v' : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ}
    (h : NashSysG gg T v) (h' : NashSysG gg T v') : ∀ i x, ∀ t ∈ Icc 0 T, v i x t = v' i x t := by
  set I := Fin N × (Fin N → Fin (m+1))
  have bnd : ∀ v : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ, NashSysG gg T v →
      ∃ B, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ‖(fun q : I => v q.1 q.2 t)‖ ≤ B := by
    intro v h
    have c : ContinuousOn (fun t => fun q : I => v q.1 q.2 t) (Icc 0 T) :=
      continuousOn_pi.2 fun q t ht => (h.eq q.1 q.2 t ht).continuousWithinAt
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn c
    exact ⟨max C 0, le_max_right _ _, fun t ht => (hC t ht).trans (le_max_left _ _)⟩
  obtain ⟨B, B0, hB⟩ := bnd v h
  obtain ⟨B', B0', hB'⟩ := bnd v' h'
  set S : Set (I → ℝ) := Metric.closedBall 0 (B + B') with hS
  set R : (I → ℝ) → Fin N → (Fin N → Fin (m+1)) → Fin (m+1) → ℝ := fun y i x k =>
    max (y (i, x) - y (i, Function.update x i k)) 0 with hR
  set F : (I → ℝ) → (I → ℝ) := fun y q =>
    (-1/2) * (∑ k, R y q.1 q.2 k * R y q.1 q.2 k)
      + ∑ j ∈ univ.erase q.1, ∑ k, R y j q.2 k * (y (q.1, Function.update q.2 j k) - y (q.1, q.2)) with hF
  have coord : ∀ p : I, BL S (fun y => y p) := by
    intro p
    refine ⟨⟨B + B', by linarith, fun y hy => ?_⟩, 1, zero_le_one, fun y _ z _ => ?_⟩
    · rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm y p).trans (by simpa [hS] using hy)
    · rw [one_mul, ← Real.norm_eq_abs]
      exact norm_le_pi_norm (y - z) p
  have rb : ∀ i x k, BL S (fun y => R y i x k) := fun i x k => ((coord _).sub (coord _)).max0
  have hBL : ∀ q, BL S (fun y => F y q) := fun q =>
    ((BL.const _).mul (BL.sum _ fun k _ => (rb _ _ k).mul (rb _ _ k))).add
      (BL.sum _ fun j _ => BL.sum _ fun k _ => (rb _ _ k).mul ((coord _).sub (coord _)))
  choose K K0 hK using fun q => (hBL q).2
  have lip : LipschitzOnWith (∑ q, K q).toNNReal F S := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    have s0 : 0 ≤ ∑ q, K q := sum_nonneg fun q _ => K0 q
    rw [Real.coe_toNNReal _ s0, dist_eq_norm, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg s0 (norm_nonneg _))).2 fun q => ?_
    rw [Real.norm_eq_abs]
    refine (hK q y hy z hz).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact single_le_sum (f := K) (fun q _ => K0 q) (mem_univ q)
  have d : ∀ v : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ, NashSysG gg T v →
      (∀ t ∈ Icc 0 T, (fun q : I => v q.1 q.2 t) ∈ S) →
      ContinuousOn (fun t => fun q : I => v q.1 q.2 t) (Icc 0 T) ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => fun q : I => v q.1 q.2 t) (F (fun q => v q.1 q.2 t)) (Ici t) t) ∧
      ∀ t ∈ Ico 0 T, (fun q : I => v q.1 q.2 t) ∈ S := by
    intro v h mem
    have h1 : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => fun q : I => v q.1 q.2 t)
        (F (fun q => v q.1 q.2 t)) (Icc 0 T) t := by
      intro t ht
      refine hasDerivWithinAt_pi.2 fun q => (h.eq q.1 q.2 t ht).congr_deriv ?_
      simp only [hF, hR, rateD, pow_two]; ring
    exact ⟨fun t ht => (h1 t ht).continuousWithinAt,
      fun t ht => (h1 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht),
      fun t ht => mem t (Ico_subset_Icc_self ht)⟩
  have m1 := d v h fun t ht => by simpa [hS] using (hB t ht).trans (by linarith)
  have m2 := d v' h' fun t ht => by simpa [hS] using (hB' t ht).trans (by linarith)
  have eq := ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => S) (a := 0) (b := T)
    (fun _ _ => lip) m1.1 m1.2.1 m1.2.2 m2.1 m2.2.1 m2.2.2
    (by funext q; rw [h.init, h'.init])
  intro i x t ht
  exact congrFun (eq ht) (i, x)

/-! ## 7. The law of the count in the N-player game -/

/-- number of players in state 0 -/
def lev (x : Fin N → Fin (m+1)) : ℕ := (univ.filter fun i => x i = 0).card

lemma lev_le (x : Fin N → Fin (m+1)) : lev x ≤ N := (card_filter_le _ _).trans (by simp)

lemma othD_lev {x : Fin N → Fin (m+1)} {j : Fin N} (hj : x j = 0) : othD x j = lev x - 1 := by
  unfold othD lev
  rw [filter_erase, card_erase_of_mem (show j ∈ univ.filter (fun i => x i = 0) by simp [hj])]

lemma lev_update {x : Fin N → Fin (m+1)} {j : Fin N} (hj : x j = 0) {k : Fin (m+1)} (k0 : k ≠ 0) :
    lev (Function.update x j k) = lev x - 1 := by
  have e : (univ.filter fun i => Function.update x j k i = 0) = (univ.filter fun i => x i = 0).erase j := by
    ext i
    by_cases hi : i = j
    · subst hi; simp [k0]
    · simp [hi, Function.update_of_ne hi]
  unfold lev
  rw [e, card_erase_of_mem (show j ∈ univ.filter (fun i => x i = 0) by simp [hj])]

/-- **The master equation** of the N-player Markov chain under the feedback strategies of the Nash
system v, in real time tau (time to go T - tau): from y, player j moves to k at rate rateD v j y k. -/
def Master (T : ℝ) (v : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ) (p : (Fin N → Fin (m+1)) → ℝ → ℝ) : Prop :=
  ∀ x, ∀ τ ∈ Icc 0 T, HasDerivWithinAt (p x)
    (∑ y, ∑ j, ∑ k, rateD v j y k (T-τ) * p y τ *
      ((if Function.update y j k = x then 1 else 0) - (if y = x then 1 else 0))) (Icc 0 T) τ

/-- the rates of the symmetric solution, with time written as s = m tau -/
noncomputable def Rt (gm : ℕ → ℝ) (y : Fin N → Fin (m+1)) (j : Fin N) (k : Fin (m+1)) (τ : ℝ) : ℝ :=
  if y j = 0 ∧ k ≠ 0 then lv gm (lev y - 1) (3 - m*τ) else 0

lemma rate_eq {gm : ℕ → ℝ} (gp : ∀ n, 0 < gm n) (y : Fin N → Fin (m+1)) (j : Fin N) (k : Fin (m+1)) (t : ℝ) :
    rateD (solD gm) j y k t = if y j = 0 ∧ k ≠ 0 then lv gm (lev y - 1) (m*t) else 0 := by
  have pos : ∀ n, 0 < lv gm n (m*t) := fun n => (lv_props gp n).2.1 _
  have nonneg : ∀ (j : Fin N) (y : Fin N → Fin (m+1)), 0 ≤ (solD gm : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ) j y t := by
    intro j y; unfold solD; split
    · exact (pos _).le
    · exact le_rfl
  by_cases hj : y j = 0
  · have own : (solD gm : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ) j y t = lv gm (lev y - 1) (m*t) := by
      unfold solD; rw [if_pos hj, othD_lev hj]
    by_cases k0 : k = 0
    · have e : Function.update y j k = y := by rw [k0, ← hj]; exact Function.update_eq_self _ _
      rw [if_neg (fun q => q.2 k0)]
      unfold rateD
      rw [e, sub_self, max_self]
    · have z : (solD gm : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ) j (Function.update y j k) t = 0 := by
        unfold solD; rw [if_neg (by rwa [Function.update_self])]
      rw [if_pos ⟨hj, k0⟩]
      unfold rateD
      rw [z, own, sub_zero]
      exact max_eq_left (pos _).le
  · rw [if_neg (fun q => hj q.1)]
    have z : (solD gm : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ) j y t = 0 := by unfold solD; rw [if_neg hj]
    unfold rateD
    rw [z, zero_sub]
    exact max_eq_right (neg_nonpos.2 (nonneg _ _))

/-- the total effect of all jumps from y on a function of the count -/
lemma jumps (gm : ℕ → ℝ) (y : Fin N → Fin (m+1)) (f : ℕ → ℝ) (τ : ℝ) :
    ∑ j, ∑ k, Rt gm y j k τ * (f (lev (Function.update y j k)) - f (lev y))
      = (lev y : ℝ) * m * lv gm (lev y - 1) (3 - m*τ) * (f (lev y - 1) - f (lev y)) := by
  set c := lv gm (lev y - 1) (3 - m*τ) * (f (lev y - 1) - f (lev y)) with hc
  have one : ∀ j, ∑ k, Rt gm y j k τ * (f (lev (Function.update y j k)) - f (lev y))
      = if y j = 0 then (m:ℝ) * c else 0 := by
    intro j
    by_cases hj : y j = 0
    · rw [if_pos hj]
      have o : ∀ k : Fin (m+1), Rt gm y j k τ * (f (lev (Function.update y j k)) - f (lev y))
          = if k = 0 then 0 else c := fun k => by
        unfold Rt
        by_cases k0 : k = 0
        · rw [if_neg (fun q => q.2 k0), if_pos k0, zero_mul]
        · rw [if_pos ⟨hj, k0⟩, if_neg k0, lev_update hj k0]
      rw [sum_congr rfl fun k _ => o k, ← add_sum_erase univ (fun k : Fin (m+1) => if k = 0 then (0:ℝ) else c)
        (Finset.mem_univ 0), if_pos rfl, zero_add, sum_congr rfl (fun k hk => if_neg (ne_of_mem_erase hk)),
        sum_const, nsmul_eq_mul, card_erase_of_mem (Finset.mem_univ _), card_univ, Fintype.card_fin,
        Nat.add_sub_cancel]
    · rw [if_neg hj]
      refine sum_eq_zero fun k _ => ?_
      unfold Rt
      rw [if_neg (fun q => hj q.1), zero_mul]
  rw [sum_congr rfl fun j _ => one j, ← sum_filter, sum_const, nsmul_eq_mul]
  show (lev y : ℝ) * ((m:ℝ) * c) = _
  rw [hc]; ring

/-- tested against f, the right side of the master equation is the expected effect of the jumps -/
lemma dual (R : (Fin N → Fin (m+1)) → Fin N → Fin (m+1) → ℝ) (q f : (Fin N → Fin (m+1)) → ℝ) :
    ∑ x, (∑ y, ∑ j, ∑ k, R y j k * q y *
        ((if Function.update y j k = x then 1 else 0) - (if y = x then 1 else 0))) * f x
      = ∑ y, q y * ∑ j, ∑ k, R y j k * (f (Function.update y j k) - f y) := by
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have e : ∀ x, R y j k * q y * ((if Function.update y j k = x then 1 else 0) - (if y = x then 1 else 0)) * f x
      = (if Function.update y j k = x then R y j k * q y * f x else 0)
        - (if y = x then R y j k * q y * f x else 0) := by
    intro x
    split <;> split <;> ring
  rw [sum_congr rfl fun x _ => e x, sum_sub_distrib, sum_ite_eq univ, sum_ite_eq univ,
    if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]
  ring

/-- existence of the law, its nonnegativity is proved below for every solution -/
theorem master_exists (m0 : 0 < m) {gg : ℝ → ℝ} {gm : ℕ → ℝ} (gp : ∀ n, 0 < gm n) {T : ℝ} (mT : (m:ℝ)*T = 3)
    {v : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ} (rates : ∀ j y k, ∀ τ ∈ Icc 0 T, rateD v j y k (T-τ) = Rt gm y j k τ)
    (init : (Fin N → Fin (m+1)) → ℝ) : ∃ p, (∀ x, p x 0 = init x) ∧ Master T v p := by
  set w : (Fin N → Fin (m+1)) → (Fin N → Fin (m+1)) → ℝ → ℝ :=
    fun y x τ => ∑ j, ∑ k, if Function.update y j k = x then Rt gm y j k τ else 0 with hw
  set r : ℕ → ℝ → ℝ := fun c τ => (c:ℝ) * m * lv gm (c-1) (3 - m*τ) with hr
  have lc : ∀ n, Continuous fun τ : ℝ => lv gm n (3 - m*τ) := fun n =>
    (lv_props gp n).1.comp (continuous_const.sub (continuous_const.mul continuous_id))
  obtain ⟨p, p0, pd⟩ := exists_solution (lev (m := m) (N := N)) N w r init
    (fun c => continuous_const.mul (lc _))
    (fun y x => continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ => by
      by_cases h : Function.update y j k = x
      · simp only [if_pos h]
        unfold Rt
        by_cases c : y j = 0 ∧ k ≠ 0
        · simp only [if_pos c]; exact lc _
        · simp only [if_neg c]; exact continuous_const
      · simp only [if_neg h]; exact continuous_const)
    lev_le (fun y x h s => by
      refine sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
      split
      · rename_i e
        unfold Rt
        refine if_neg fun c => h ?_
        have l := lev_update c.1 c.2
        have pos : 0 < lev y := card_pos.2 ⟨j, mem_filter.2 ⟨Finset.mem_univ _, c.1⟩⟩
        rw [e] at l
        omega
      · rfl)
  refine ⟨p, p0, fun x τ hτ => ?_⟩
  refine (pd x τ).hasDerivWithinAt.congr_deriv ?_
  have out : r (lev x) τ = ∑ j, ∑ k, Rt gm x j k τ := by
    have h := jumps gm x (fun c => if c = lev x then 0 else 1) τ
    simp only [hr]
    rcases Nat.eq_zero_or_pos (lev x) with z | z
    · have none : ∀ j, x j ≠ 0 := fun j hj => by
        have : 0 < lev x := card_pos.2 ⟨j, mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
        omega
      rw [z, Nat.cast_zero, zero_mul, zero_mul]
      refine (sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_).symm
      unfold Rt; rw [if_neg fun c => none j c.1]
    · have ne : lev x - 1 ≠ lev x := by omega
      simp only [if_neg ne, if_true, sub_zero, mul_one] at h
      rw [← h]
      refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      by_cases c : x j = 0 ∧ k ≠ 0
      · rw [lev_update c.1 c.2, if_neg ne, mul_one]
      · unfold Rt; rw [if_neg c, zero_mul]
  have rhs : ∑ y, ∑ j, ∑ k, rateD v j y k (T-τ) * p y τ *
        ((if Function.update y j k = x then 1 else 0) - (if y = x then 1 else 0))
      = (∑ y, w y x τ * p y τ) - ∑ y, (if y = x then p y τ * ∑ j, ∑ k, Rt gm y j k τ else 0) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    have e : (if y = x then p y τ * ∑ j, ∑ k, Rt gm y j k τ else 0)
        = ∑ j, ∑ k, (if y = x then p y τ * Rt gm y j k τ else 0) := by
      split
      · simp only [mul_sum]
      · simp only [sum_const_zero]
    rw [e]
    simp only [hw, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [rates j y k τ hτ]
    split <;> split <;> ring
  rw [rhs, sum_ite_eq' univ x, if_pos (Finset.mem_univ _), ← out]
  ring

/-- every solution of the master equation is nonnegative -/
theorem master_nonneg {gm : ℕ → ℝ} (gp : ∀ n, 0 < gm n) {T : ℝ}
    {v : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ} (rates : ∀ j y k, ∀ τ ∈ Icc 0 T, rateD v j y k (T-τ) = Rt gm y j k τ)
    (p : (Fin N → Fin (m+1)) → ℝ → ℝ) (p0 : ∀ x, 0 ≤ p x 0) (h : Master T v p) :
    ∀ x, ∀ τ ∈ Icc 0 T, 0 ≤ p x τ := by
  have lc : ∀ n, Continuous fun τ : ℝ => lv gm n (3 - m*τ) := fun n =>
    (lv_props gp n).1.comp (continuous_const.sub (continuous_const.mul continuous_id))
  have R0 : ∀ y j k τ, 0 ≤ Rt (m := m) (N := N) gm y j k τ := fun y j k τ => by
    unfold Rt; split
    · exact ((lv_props gp _).2.1 _).le
    · exact le_rfl
  have main : ∀ d (x : Fin N → Fin (m+1)), N < lev x + d → ∀ τ ∈ Icc 0 T, 0 ≤ p x τ := by
    intro d
    induction d with
    | zero => intro x hx; have := lev_le x; omega
    | succ d ih =>
      intro x hx
      set c : ℝ → ℝ := fun τ => ∑ j, ∑ k, Rt gm x j k τ * (if Function.update x j k = x then 0 else 1) with hc
      set q : ℝ → ℝ := fun τ => ∑ y, ∑ j, ∑ k,
        if Function.update y j k = x ∧ y ≠ x then Rt gm y j k τ * p y τ else 0 with hq
      have cc : Continuous c := continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ => by
        have rc : Continuous fun τ => Rt gm x j k τ := by
          by_cases cnd : x j = 0 ∧ k ≠ 0
          · have e : (fun τ => Rt gm x j k τ) = fun τ => lv gm (lev x - 1) (3 - m*τ) :=
              funext fun τ => if_pos cnd
            rw [e]; exact lc _
          · have e : (fun τ => Rt gm x j k τ) = fun _ => (0:ℝ) := funext fun τ => if_neg cnd
            rw [e]; exact continuous_const
        exact rc.mul continuous_const
      refine scalar_nonneg cc (q := q) (fun τ hτ => ?_) (fun τ hτ => ?_) (p0 x)
      · refine (h x τ hτ).congr_deriv ?_
        have split : ∀ y j k, rateD v j y k (T-τ) * p y τ *
              ((if Function.update y j k = x then 1 else 0) - (if y = x then 1 else 0))
            = (if Function.update y j k = x ∧ y ≠ x then Rt gm y j k τ * p y τ else 0)
              - (if y = x then Rt gm y j k τ * (if Function.update y j k = x then 0 else 1) * p y τ else 0) := by
          intro y j k
          rw [rates j y k τ hτ]
          by_cases a : Function.update y j k = x <;> by_cases b : y = x
          · simp only [if_pos a, if_neg (show ¬(Function.update y j k = x ∧ y ≠ x) from fun e => e.2 b), if_pos b]; ring
          · simp only [if_pos a, if_pos (show Function.update y j k = x ∧ y ≠ x from ⟨a, b⟩), if_neg b]; ring
          · simp only [if_neg a, if_neg (show ¬(Function.update y j k = x ∧ y ≠ x) from fun e => a e.1), if_pos b]; ring
          · simp only [if_neg a, if_neg (show ¬(Function.update y j k = x ∧ y ≠ x) from fun e => a e.1), if_neg b]; ring
        simp only [split, sum_sub_distrib]
        have own : ∑ y, ∑ j, ∑ k, (if y = x then
              Rt gm y j k τ * (if Function.update y j k = x then 0 else 1) * p y τ else 0) = c τ * p x τ := by
          rw [sum_eq_single x]
          · simp only [if_true, hc, sum_mul]
          · intro y _ ne
            exact sum_eq_zero fun j _ => sum_eq_zero fun k _ => if_neg ne
          · exact fun q => absurd (Finset.mem_univ _) q
        rw [own]
        simp only [hq]
        ring
      · refine sum_nonneg fun y _ => sum_nonneg fun j _ => sum_nonneg fun k _ => ?_
        split
        · rename_i e
          by_cases cnd : y j = 0 ∧ k ≠ 0
          · have l := lev_update cnd.1 cnd.2
            have pos : 0 < lev y := card_pos.2 ⟨j, mem_filter.2 ⟨Finset.mem_univ _, cnd.1⟩⟩
            rw [e.1] at l
            exact mul_nonneg (R0 _ _ _ _) (ih y (by omega) τ hτ)
          · have z : Rt gm y j k τ = 0 := by unfold Rt; rw [if_neg cnd]
            rw [z, zero_mul]
        · exact le_rfl
  intro x τ hτ
  exact main (N+1) x (by omega) τ hτ

/-- the law of the count, in the time s = m tau -/
noncomputable def Lc (m : ℕ) (p : (Fin N → Fin (m+1)) → ℝ → ℝ) (c : ℕ) (s : ℝ) : ℝ :=
  ∑ x, if lev x = c then p x (s/m) else 0

/-- **The count is a pure death chain** with rate c lam_{c-1}(3-s) at level c. -/
theorem count_law (m0 : 0 < m) {gm : ℕ → ℝ} {T : ℝ} (mT : (m:ℝ)*T = 3)
    {v : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ} (rates : ∀ j y k, ∀ τ ∈ Icc 0 T, rateD v j y k (T-τ) = Rt gm y j k τ)
    (x0 : Fin N → Fin (m+1)) (p : (Fin N → Fin (m+1)) → ℝ → ℝ) (p0 : ∀ x, p x 0 = if x = x0 then 1 else 0)
    (h : Master T v p) :
    Fwd N (lev x0) (fun c s => (c:ℝ) * lv gm (c-1) (3-s)) (Lc m p) 3 := by
  have mr : (0:ℝ) < m := by exact_mod_cast m0
  refine ⟨fun c _ s hs => ?_, fun c hc s => ?_, fun c _ => ?_⟩
  · have mem : MapsTo (fun s : ℝ => s/m) (Icc 0 3) (Icc 0 T) := by
      intro u hu
      refine ⟨div_nonneg hu.1 mr.le, ?_⟩
      rw [div_le_iff₀ mr, mul_comm, mT]; exact hu.2
    have τm := mem hs
    have ms : (m:ℝ) * (s/m) = s := mul_div_cancel₀ _ mr.ne'
    have d : HasDerivWithinAt (Lc m p c) (∑ x, (∑ y, ∑ j, ∑ k, rateD v j y k (T-s/m) * p y (s/m) *
        ((if Function.update y j k = x then 1 else 0) - (if y = x then 1 else 0)))
          * ((if lev x = c then 1 else 0) * (1/m))) (Icc 0 3) s := by
      have f : Lc m p c = fun s => ∑ x, if lev x = c then p x (s/m) else 0 := rfl
      rw [f]
      refine HasDerivWithinAt.fun_sum fun x _ => ?_
      have inner : HasDerivWithinAt (fun s : ℝ => s/m) (1/m) (Icc 0 3) s :=
        ((hasDerivAt_id s).div_const (m:ℝ)).hasDerivWithinAt
      have comp := (h x (s/m) τm).comp s inner mem
      by_cases q : lev x = c
      · simp only [if_pos q, one_mul]; exact comp
      · simp only [if_neg q, zero_mul, mul_zero]; exact hasDerivWithinAt_const _ _ _
    refine d.congr_deriv ?_
    rw [dual (fun y j k => rateD v j y k (T-s/m)) (fun y => p y (s/m))
      (fun x => (if lev x = c then 1 else 0) * (1/m))]
    set l := fun n => lv gm n (3-s) with hl
    have term : ∀ y : Fin N → Fin (m+1), p y (s/m) * (∑ j, ∑ k, rateD v j y k (T-s/m) *
          ((if lev (Function.update y j k) = c then 1 else 0) * (1/m) - (if lev y = c then 1 else 0) * (1/m)))
        = ((c+1 : ℕ):ℝ) * l c * (if lev y = c+1 then p y (s/m) else 0)
          - (c:ℝ) * l (c-1) * (if lev y = c then p y (s/m) else 0) := by
      intro y
      have e : ∑ j, ∑ k, rateD v j y k (T-s/m) *
            ((if lev (Function.update y j k) = c then 1 else 0) * (1/m) - (if lev y = c then 1 else 0) * (1/m))
          = (lev y : ℝ) * m * l (lev y - 1) *
              ((if lev y - 1 = c then 1 else 0) * (1/m) - (if lev y = c then 1 else 0) * (1/m)) := by
        have j := jumps gm y (fun n => (if n = c then 1 else 0) * (1/m)) (s/m)
        rw [ms] at j
        rw [← j]
        refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
        rw [rates j y k (s/m) τm]
      have m1 : (m:ℝ) ≠ 0 := mr.ne'
      have flat : (lev y : ℝ) * m * l (lev y - 1) *
              ((if lev y - 1 = c then 1 else 0) * (1/m) - (if lev y = c then 1 else 0) * (1/m))
          = (lev y : ℝ) * l (lev y - 1) * ((if lev y - 1 = c then 1 else 0) - (if lev y = c then 1 else 0)) := by
        field_simp
      have up : (lev y : ℝ) * l (lev y - 1) * (if lev y - 1 = c then 1 else 0)
          = ((c+1 : ℕ):ℝ) * l c * (if lev y = c+1 then 1 else 0) := by
        by_cases a : lev y = c+1
        · have b : lev y - 1 = c := by omega
          rw [if_pos a, if_pos b, b, a]
        · by_cases z : lev y = 0
          · rw [if_neg a, z]; simp
          · rw [if_neg a, if_neg (show lev y - 1 ≠ c by omega)]; ring
      have dn : (lev y : ℝ) * l (lev y - 1) * (if lev y = c then 1 else 0)
          = (c:ℝ) * l (c-1) * (if lev y = c then 1 else 0) := by
        by_cases a : lev y = c
        · rw [if_pos a, a]
        · rw [if_neg a]; ring
      have i1 : (if lev y = c+1 then p y (s/m) else 0) = p y (s/m) * (if lev y = c+1 then 1 else 0) := by
        split <;> simp
      have i2 : (if lev y = c then p y (s/m) else 0) = p y (s/m) * (if lev y = c then 1 else 0) := by
        split <;> simp
      rw [e, flat, mul_sub, up, dn, i1, i2]
      ring
    rw [sum_congr rfl fun y _ => term y, sum_sub_distrib, ← mul_sum, ← mul_sum]
    simp only [Lc, hl, Nat.add_sub_cancel]
    push_cast
    ring
  · exact sum_eq_zero fun x _ => if_neg (by have := lev_le x; omega)
  · simp only [Lc, zero_div, p0]
    by_cases q : c = lev x0
    · rw [if_pos q, sum_eq_single x0]
      · rw [if_pos q.symm, if_pos rfl]
      · intro x _ ne; rw [if_neg ne]; split <;> rfl
      · exact fun a => absurd (Finset.mem_univ _) a
    · rw [if_neg q]
      refine sum_eq_zero fun x _ => ?_
      by_cases a : x = x0
      · rw [a, if_neg (Ne.symm q)]
      · rw [if_neg a]; split <;> rfl

/-! ## 8. The planner -/

/-- the potential of the two-level cost -/
noncomputable def G2 (x : ℝ) : ℝ := ∫ y in (0:ℝ)..x, g2 y

/-- the planner's cost: `Exit.potCostD` with the potential G2 -/
noncomputable def cost2 (T : ℝ) (mu : ℝ → Fin (m+1) → ℝ) (al : ℝ → Fin (m+1) → Fin (m+1) → ℝ) : ℝ :=
  (∫ t in (0:ℝ)..T, (∑ i, mu t i * ∑ j ∈ univ.erase i, (al t i j)^2)/2) + G2 (mu T 0)

lemma g2_cont : Continuous g2 := by unfold g2; fun_prop

lemma g2_low {y : ℝ} (h : y ≤ 1/24) : g2 y = 14 := by
  unfold g2
  have : (14:ℝ) ≤ 2/7 + (1/18 - y) * (14 - 2/7) / (1/72) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by norm_num)]; linarith
  rw [min_eq_left this, max_eq_right (by norm_num)]

lemma g2_mid {y : ℝ} (h1 : 1/24 ≤ y) (h2 : y ≤ 1/18) : g2 y = 2/7 + (1/18 - y) * (14 - 2/7) / (1/72) := by
  unfold g2
  have e : (2/7 + (1/18 - y) * (14 - 2/7) / (1/72) : ℝ) = 2/7 + (1/18 - y) * (6912/7) := by ring
  rw [e, min_eq_right (by linarith), max_eq_right (by linarith)]

lemma g2_high {y : ℝ} (h : 1/18 ≤ y) : g2 y = 2/7 := by
  unfold g2
  have e : (2/7 + (1/18 - y) * (14 - 2/7) / (1/72) : ℝ) = 2/7 + (1/18 - y) * (6912/7) := by ring
  rw [e, min_eq_right (by linarith), max_eq_left (by linarith)]

lemma G2_mono {x y : ℝ} (h : x ≤ y) : G2 x ≤ G2 y := by
  unfold G2
  rw [← intervalIntegral.integral_add_adjacent_intervals (g2_cont.intervalIntegrable 0 x)
    (g2_cont.intervalIntegrable x y)]
  have : 0 ≤ ∫ u in x..y, g2 u := intervalIntegral.integral_nonneg h fun u _ => (g2_pos u).le
  linarith

lemma G2_low {x : ℝ} (x0 : 0 ≤ x) (h : x ≤ 1/24) : G2 x = 14*x := by
  unfold G2
  rw [intervalIntegral.integral_congr (g := fun _ => (14:ℝ)) fun y hy => by
    rw [Set.uIcc_of_le x0] at hy; exact g2_low (hy.2.trans h)]
  simp; ring

/-- G2(y) = 2y/7 + 2/3 for y >= 1/18 -/
lemma G2_high {x : ℝ} (h : 1/18 ≤ x) : G2 x = 2*x/7 + 2/3 := by
  have i := fun u v => g2_cont.intervalIntegrable (μ := volume) u v
  have a1 : ∫ y in (0:ℝ)..(1/24), g2 y = 7/12 := by
    have := G2_low (x := 1/24) (by norm_num) le_rfl
    unfold G2 at this; rw [this]; norm_num
  have a2 : ∫ y in (1/24:ℝ)..(1/18), g2 y = 25/252 := by
    rw [intervalIntegral.integral_congr (g := fun y => (2/7 + (1/18) * (6912/7)) - (6912/7) * y) fun y hy => by
      rw [Set.uIcc_of_le (by norm_num : (1:ℝ)/24 ≤ 1/18)] at hy
      rw [g2_mid hy.1 hy.2]; ring]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (intervalIntegral.intervalIntegrable_id.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    norm_num
  have a3 : ∫ y in (1/18:ℝ)..x, g2 y = (x - 1/18) * (2/7) := by
    rw [intervalIntegral.integral_congr (g := fun _ => (2/7:ℝ)) fun y hy => by
      rw [Set.uIcc_of_le h] at hy; exact g2_high hy.1]
    simp; ring
  unfold G2
  rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 (1/18)) (i (1/18) x),
    ← intervalIntegral.integral_add_adjacent_intervals (i 0 (1/24)) (i (1/24) (1/18)), a1, a2, a3]
  ring

/-- every flow that ends with a share of at least 0.37 in state 0 costs at least 0.772 -/
theorem planner_lower {T : ℝ} (T0 : 0 ≤ T) {mu0 : Fin (m+1) → ℝ} {mu al} (h : AdmD T mu0 mu al)
    (hx : 37/100 ≤ mu T 0) : 193/250 ≤ cost2 T mu al := by
  have run : 0 ≤ ∫ t in (0:ℝ)..T, (∑ i, mu t i * ∑ j ∈ univ.erase i, (al t i j)^2)/2 :=
    intervalIntegral.integral_nonneg T0 fun t ht => div_nonneg
      (sum_nonneg fun i _ => mul_nonneg ((h.simplex t ht).1 i) (sum_nonneg fun _ _ => sq_nonneg _)) two_pos.le
  have G := G2_mono hx
  rw [G2_high (by norm_num : (1:ℝ)/18 ≤ 37/100)] at G
  unfold cost2
  linarith

lemma path2 {T x0 sg : ℝ} (T0 : 0 < T) (h1 : x0 ≤ 1) (h0 : 0 ≤ x0) (sg0 : 0 < sg) (sgs : sg ≤ sqrt x0) :
    ∃ x al : ℝ → ℝ, Adm T x0 x al (fun _ => 0) ∧ x T = sg^2 ∧
      (∫ t in (0:ℝ)..T, (x t * (al t)^2 + (1 - x t) * (0:ℝ)^2)/2) = 2*(sqrt x0 - sg)^2/T := by
  set s := sqrt x0 with hs
  have ss : s^2 = x0 := sq_sqrt h0
  have s0 : 0 ≤ s := sqrt_nonneg _
  have s1 : s ≤ 1 := by have := sqrt_le_sqrt h1; rwa [sqrt_one] at this
  set r : ℝ → ℝ := fun t => s - (s - sg)*t/T with hr
  have rb : ∀ t ∈ Icc 0 T, sg ≤ r t ∧ r t ≤ s := by
    intro t ht
    have q0 : 0 ≤ t/T := div_nonneg ht.1 T0.le
    have q1 : t/T ≤ 1 := by rw [div_le_one T0]; exact ht.2
    have e : r t = s - (s-sg)*(t/T) := by simp only [hr]; ring
    have m1 := mul_le_mul_of_nonneg_left q1 (sub_nonneg.2 sgs)
    have m2 := mul_nonneg (sub_nonneg.2 sgs) q0
    rw [e]; constructor <;> linarith
  have rc : Continuous r := continuous_const.sub ((continuous_const.mul continuous_id).div_const T)
  have rd : ∀ t, HasDerivAt r (-((s-sg)/T)) t := by
    intro t
    refine ((((hasDerivAt_id t).const_mul (s-sg)).div_const T).const_sub s).congr_deriv ?_
    ring
  set x : ℝ → ℝ := fun t => (r t)^2 with hx
  set al : ℝ → ℝ := fun t => 2*(s-sg)/(T * r t) with hal
  have uI : uIcc (0:ℝ) T = Icc 0 T := Set.uIcc_of_le T0.le
  have alc : ContinuousOn al (uIcc 0 T) := by
    rw [uI]
    refine continuousOn_const.div (continuous_const.mul rc).continuousOn fun t ht => ?_
    exact (mul_pos T0 (lt_of_lt_of_le sg0 (rb t ht).1)).ne'
  have flux : ∀ t ∈ Icc 0 T, x t * al t = 2*(s-sg)/T * r t := by
    intro t ht
    have rp := (lt_of_lt_of_le sg0 (rb t ht).1).ne'
    have := T0.ne'
    simp only [hx, hal]; field_simp
  have adm : Adm T x0 x al (fun _ => 0) := by
    refine ⟨fun t ht => ?_, fun _ _ => le_rfl, alc.intervalIntegrable, intervalIntegrable_const,
      (alc.pow 2).intervalIntegrable, by simp, (rc.pow 2).continuousOn, fun t ht => ?_, fun t ht => ?_⟩
    · exact div_nonneg (by linarith) (mul_nonneg T0.le (le_trans sg0.le (rb t ht).1))
    · have q := rb t ht
      refine ⟨sq_nonneg _, ?_⟩
      exact pow_le_one₀ (le_trans sg0.le q.1) (q.2.trans s1)
    · have sub : uIcc 0 t ⊆ Icc 0 T := by
        rw [Set.uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2
      have i : ∫ u in (0:ℝ)..t, ((1 - x u) * 0 - x u * al u) = x t - x 0 := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => ?_) ?_
        · rw [mul_zero, zero_sub, flux u (sub hu)]
          refine ((rd u).pow 2).congr_deriv ?_
          simp; ring
        · refine ContinuousOn.intervalIntegrable ?_
          simp only [mul_zero, zero_sub]
          exact (((rc.pow 2).continuousOn).mul (alc.mono (by rw [uI]; exact sub))).neg
      have x00 : x 0 = x0 := by simp [hx, hr, ss]
      rw [i, x00]; ring
  refine ⟨x, al, adm, ?_⟩
  have run : ∫ t in (0:ℝ)..T, (x t * (al t)^2 + (1 - x t) * (0:ℝ)^2)/2 = 2*(s-sg)^2/T := by
    rw [intervalIntegral.integral_congr (g := fun _ => 2*(s-sg)^2/T^2) (fun t ht => by
      rw [uI] at ht
      have rp := (lt_of_lt_of_le sg0 (rb t ht).1).ne'
      have := T0.ne'
      simp only [hx, hal]; field_simp; ring)]
    have := T0.ne'
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp
  have xT : x T = sg^2 := by
    have : r T = sg := by simp only [hr]; rw [mul_div_cancel_right₀ _ T0.ne']; ring
    simp only [hx, this]
  exact ⟨xT, run⟩

lemma liftD (m0 : 0 < m) {T : ℝ} (T0 : 0 < T) {mu0 : Fin (m+1) → ℝ} (p0 : ∀ i, 0 ≤ mu0 i)
    (s0 : ∑ i, mu0 i = 1) {x al : ℝ → ℝ} (h : Adm ((m:ℝ)*T) (mu0 0) x al (fun _ => 0)) :
    ∃ mu be, AdmD T mu0 mu be ∧ mu T 0 = x (m*T) ∧
      (∫ t in (0:ℝ)..T, (∑ i, mu t i * ∑ j ∈ univ.erase i, (be t i j)^2)/2)
        = ∫ t in (0:ℝ)..((m:ℝ)*T), (x t * (al t)^2 + (1 - x t) * (0:ℝ)^2)/2 := by
  have mr : (0:ℝ) < m := by exact_mod_cast m0
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast m0
  have mT : (0:ℝ) < m*T := mul_pos mr T0
  have uI : uIcc (0:ℝ) T = Icc 0 T := uIcc_of_le T0.le
  set E : Finset (Fin (m+1)) := univ.erase 0 with hE
  have Ec : (E.card : ℝ) = m := by rw [hE, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; simp
  have mem : ∀ t ∈ Icc 0 T, (m:ℝ)*t ∈ Icc 0 ((m:ℝ)*T) := fun t ht =>
    ⟨mul_nonneg mr.le ht.1, mul_le_mul_of_nonneg_left ht.2 mr.le⟩
  have xc : ContinuousOn x (uIcc 0 ((m:ℝ)*T)) := by rw [uIcc_of_le mT.le]; exact h.cont
  have xal : IntervalIntegrable (fun s => x s * al s) volume 0 ((m:ℝ)*T) := h.al_int.continuousOn_mul xc
  -- x decreases
  have dec : ∀ s ∈ Icc 0 ((m:ℝ)*T), x s = mu0 0 - ∫ u in (0:ℝ)..s, x u * al u := by
    intro s hs
    have st := h.state s hs
    simp only [mul_zero, zero_sub] at st
    rw [intervalIntegral.integral_neg, ← sub_eq_add_neg] at st
    exact st
  have xle : ∀ s ∈ Icc 0 ((m:ℝ)*T), x s ≤ mu0 0 := by
    intro s hs
    have q : 0 ≤ ∫ u in (0:ℝ)..s, x u * al u :=
      intervalIntegral.integral_nonneg hs.1 fun u hu => by
        have uT : u ∈ Icc 0 ((m:ℝ)*T) := ⟨hu.1, hu.2.trans hs.2⟩
        exact mul_nonneg (h.share u uT).1 (h.al_nonneg u uT)
    rw [dec s hs]; linarith
  set mu : ℝ → Fin (m+1) → ℝ := fun t i => if i = 0 then x (m*t) else mu0 i + (mu0 0 - x (m*t))/m with hmu
  set be : ℝ → Fin (m+1) → Fin (m+1) → ℝ := fun t i j => if i = 0 ∧ j ≠ 0 then al (m*t) else 0 with hbe
  have scale : ∀ f : ℝ → ℝ, IntervalIntegrable f volume 0 ((m:ℝ)*T) →
      IntervalIntegrable (fun t => f (m*t)) volume 0 T := by
    intro f hf
    have := hf.comp_mul_left (c := (m:ℝ))
    have e : (m:ℝ)*T/m = T := by field_simp
    simpa only [zero_div, e] using this
  have ch : ∀ (f : ℝ → ℝ) (t : ℝ), ∫ s in (0:ℝ)..t, (m:ℝ) * f (m*s) = ∫ u in (0:ℝ)..(m*t), f u := by
    intro f t
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left f mr.ne',
      mul_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ mr.ne', one_mul]
  have m0' : ∀ i : Fin (m+1), i ∈ E ↔ i ≠ 0 := fun i => by simp [hE]
  have mu00 : ∀ t, mu t 0 = x (m*t) := fun t => by simp [hmu]
  have muj : ∀ t i, i ≠ 0 → mu t i = mu0 i + (mu0 0 - x (m*t))/m := fun t i hi => by simp [hmu, hi]
  have adm : AdmD T mu0 mu be := by
    refine ⟨fun t ht i j => ?_, fun i j => ?_, fun i j => ?_, fun i => ?_, fun t ht => ⟨fun i => ?_, ?_⟩,
      fun t ht i => ?_⟩
    · simp only [hbe]
      split
      · exact h.al_nonneg _ (mem t ht)
      · exact le_rfl
    · by_cases c : i = 0 ∧ j ≠ 0
      · simp only [hbe, if_pos c]; exact scale al h.al_int
      · simp only [hbe, if_neg c]; exact intervalIntegrable_const
    · by_cases c : i = 0 ∧ j ≠ 0
      · simp only [hbe, if_pos c]; exact scale (fun s => (al s)^2) h.al_sq
      · simp only [hbe, if_neg c]; exact intervalIntegrable_const
    · have cx : ContinuousOn (fun t => x (m*t)) (Icc 0 T) :=
        h.cont.comp (continuous_const.mul continuous_id).continuousOn mem
      by_cases c : i = 0
      · simp only [hmu, if_pos c]; exact cx
      · simp only [hmu, if_neg c]; exact continuousOn_const.add ((continuousOn_const.sub cx).div_const _)
    · by_cases c : i = 0
      · rw [c, mu00]; exact (h.share _ (mem t ht)).1
      · rw [muj t i c]
        exact add_nonneg (p0 i) (div_nonneg (sub_nonneg.2 (xle _ (mem t ht))) mr.le)
    · rw [← add_sum_erase univ (fun i => mu t i) (mem_univ 0), mu00,
        sum_congr rfl (fun i hi => muj t i (ne_of_mem_erase hi)), sum_add_distrib, sum_const, nsmul_eq_mul,
        ← hE, Ec]
      have r : mu0 0 + ∑ i ∈ E, mu0 i = 1 := by
        rw [hE, add_sum_erase univ mu0 (mem_univ 0)]; exact s0
      have e : (m:ℝ) * ((mu0 0 - x (m*t))/m) = mu0 0 - x (m*t) := by field_simp
      rw [e]; linarith
    · have d := dec _ (mem t ht)
      by_cases c : i = 0
      · have flux : ∀ s, ∑ j, (mu s j * be s j i - mu s i * be s i j)
            = -((m:ℝ) * (x (m*s) * al (m*s))) := by
          intro s
          have z : ∀ j, be s j 0 = 0 := fun j => by
            simp only [hbe]
            exact if_neg fun q => q.2 rfl
          rw [c, ← add_sum_erase univ (fun j => mu s j * be s j 0 - mu s 0 * be s 0 j) (mem_univ 0), ← hE]
          have o : ∀ j ∈ E, mu s j * be s j 0 - mu s 0 * be s 0 j = -(x (m*s) * al (m*s)) := by
            intro j hj
            rw [z j, mu00]
            simp only [hbe]
            rw [if_pos ⟨trivial, ne_of_mem_erase hj⟩]; ring
          rw [sum_congr rfl o, sum_const, nsmul_eq_mul, Ec]
          ring
        rw [c] at flux ⊢
        simp only [flux]
        rw [intervalIntegral.integral_neg, ch (fun u => x u * al u), mu00]
        linarith
      · have flux : ∀ s, ∑ j, (mu s j * be s j i - mu s i * be s i j) = x (m*s) * al (m*s) := by
          intro s
          rw [sum_eq_single (0 : Fin (m+1))]
          · have z : be s i 0 = 0 := by simp only [hbe]; exact if_neg fun q => c q.1
            rw [z, mu00]
            simp only [hbe]
            rw [if_pos ⟨trivial, c⟩]; ring
          · intro j _ j0
            have z1 : be s j i = 0 := by simp only [hbe]; exact if_neg fun q => j0 q.1
            have z2 : be s i j = 0 := by simp only [hbe]; exact if_neg fun q => c q.1
            rw [z1, z2]; ring
          · exact fun q => absurd (Finset.mem_univ _) q
        have q : ∫ s in (0:ℝ)..t, x (m*s) * al (m*s) = (mu0 0 - x (m*t))/m := by
          have k := ch (fun u => x u * al u) t
          rw [intervalIntegral.integral_const_mul] at k
          rw [eq_div_iff mr.ne', mul_comm, k]
          linarith
        rw [muj t i c]
        simp only [flux, q]
  refine ⟨mu, be, adm, mu00 T, ?_⟩
  set r : ℝ → ℝ := fun s => (x s * (al s)^2)/2 with hr
  have run : ∀ t, (∑ i, mu t i * ∑ j ∈ univ.erase i, (be t i j)^2)/2 = (m:ℝ) * r (m*t) := by
    intro t
    rw [sum_eq_single (0 : Fin (m+1))]
    · rw [mu00, ← hE]
      have o : ∀ j ∈ E, (be t 0 j)^2 = (al (m*t))^2 := fun j hj => by
        simp only [hbe]
        rw [if_pos ⟨trivial, ne_of_mem_erase hj⟩]
      rw [sum_congr rfl o, sum_const, nsmul_eq_mul, Ec]
      simp only [hr]; ring
    · intro i _ i0
      have o : ∀ j ∈ univ.erase i, (be t i j)^2 = 0 := fun j _ => by
        have z : be t i j = 0 := by simp only [hbe]; exact if_neg fun q => i0 q.1
        rw [z]; ring
      rw [sum_eq_zero o, mul_zero]
    · exact fun q => absurd (Finset.mem_univ _) q
  simp only [run]
  rw [ch r T]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [hr]; ring

/-- there is a flow of cost (7/11) mu0_0 (28/55 for mu0_0 = 0.8) -/
theorem planner_upper (m0 : 0 < m) {T : ℝ} (mT : (m:ℝ)*T = 3) {mu0 : Fin (m+1) → ℝ} (p0 : ∀ i, 0 ≤ mu0 i)
    (s0 : ∑ i, mu0 i = 1) (pos : 0 < mu0 0) :
    ∃ mu al, AdmD T mu0 mu al ∧ cost2 T mu al = 7/11 * mu0 0 := by
  have mr : (0:ℝ) < m := by exact_mod_cast m0
  have T0 : 0 < T := by
    by_contra c
    push Not at c
    have := mul_nonpos_of_nonneg_of_nonpos mr.le c
    linarith
  have h1 : mu0 0 ≤ 1 := by
    rw [← s0]; exact single_le_sum (fun i _ => p0 i) (Finset.mem_univ 0)
  set s := sqrt (mu0 0) with hs
  have s00 : 0 < s := sqrt_pos.2 pos
  have ss : s^2 = mu0 0 := sq_sqrt pos.le
  obtain ⟨x, al, adm, xT, run⟩ := path2 (T := 3) (x0 := mu0 0) (sg := s/22) (by norm_num) h1 pos.le
    (by positivity) (by rw [← hs]; linarith)
  rw [← mT] at adm xT run
  obtain ⟨mu, be, admD, muT, runD⟩ := liftD m0 T0 p0 s0 adm
  refine ⟨mu, be, admD, ?_⟩
  unfold cost2
  rw [runD, run, muT, xT, ← hs, G2_low (sq_nonneg _) (by rw [div_pow, ss]; linarith), mT, ← ss]
  ring

/-! ## 9. The theorem -/

/-- the Nash system with the two-level cost has a solution -/
theorem nash_exists (M : ℕ) (M0 : 0 < M) (T : ℝ) :
    ∃ v : Fin (M+1) → (Fin (M+1) → Fin (m+1)) → ℝ → ℝ, NashSysG g2 T v := by
  have NM : (((M+1 : ℕ)):ℝ) - 1 = M := by push_cast; ring
  exact ⟨_, sol_nashG (gg := g2) (gm := fun n : ℕ => g2 ((n:ℝ)/M)) (fun n => g2_pos _) (fun n => by rw [NM]) T⟩

/-- **Main theorem.** m+1 >= 2 states, M+1 >= 10^6+1 players, horizon T = 3/m, at least 80% of the players
in state 0 at the start. Given bound: for every solution v of the Nash system,
(a) the law p of the configuration exists and every solution of the master equation is a probability;
(b) with probability at least 0.999 at least 37% of the players are in state 0 at time T;
and for the planner started from mu0 with mu0_0 = 0.8:
(c) some flow costs 28/55, and every flow that ends with a share of at least 0.37 costs at least 0.772. -/
theorem main (m : ℕ) (m0 : 0 < m) (M : ℕ) (hM : 1000000 ≤ M) (hb : Bound M) (T : ℝ) (hT : T = 3/m)
    (v : Fin (M+1) → (Fin (M+1) → Fin (m+1)) → ℝ → ℝ) (hv : NashSysG g2 T v)
    (x0 : Fin (M+1) → Fin (m+1)) (hx0 : 4*(M+1) ≤ 5*lev x0) :
    (∃ p, (∀ x, p x 0 = if x = x0 then 1 else 0) ∧ Master T v p) ∧
    ∀ p, (∀ x, p x 0 = if x = x0 then 1 else 0) → Master T v p →
      (∀ x, ∀ τ ∈ Icc 0 T, 0 ≤ p x τ) ∧ (∑ x, p x T = 1) ∧
      999/1000 ≤ ∑ x ∈ univ.filter (fun x : Fin (M+1) → Fin (m+1) => (37/100) * ((M:ℝ)+1) ≤ (lev x : ℝ)), p x T := by
  have mr : (0:ℝ) < m := by exact_mod_cast m0
  have mT : (m:ℝ)*T = 3 := by rw [hT]; field_simp
  have T0 : 0 ≤ T := by rw [hT]; positivity
  have M0 : 0 < M := by omega
  have NM : (((M+1 : ℕ)):ℝ) - 1 = M := by push_cast; ring
  set gm : ℕ → ℝ := fun n => g2 ((n:ℝ)/M) with hgm
  have gp : ∀ n, 0 < gm n := fun n => g2_pos _
  have sv : NashSysG g2 T (solD gm : Fin (M+1) → (Fin (M+1) → Fin (m+1)) → ℝ → ℝ) :=
    sol_nashG gp (fun n => by rw [NM]) T
  have rates : ∀ j y k, ∀ τ ∈ Icc 0 T, rateD v j y k (T-τ) = Rt gm y j k τ := by
    intro j y k τ hτ
    have mem : T - τ ∈ Icc 0 T := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have e : rateD v j y k (T-τ) = rateD (solD gm) j y k (T-τ) := by
      unfold rateD
      rw [nash_uniqueG hv sv j y _ mem, nash_uniqueG hv sv j _ _ mem]
    rw [e, rate_eq gp]
    unfold Rt
    rw [show (m:ℝ)*(T-τ) = 3 - m*τ by rw [mul_sub, mT]]
  refine ⟨master_exists m0 (gg := g2) gp mT rates _, fun p p0 hp => ?_⟩
  have pn := master_nonneg gp rates p (fun x => by rw [p0]; split <;> norm_num) hp
  have law := count_law m0 mT rates x0 p p0 hp
  set r : ℕ → ℝ → ℝ := fun c s => (c:ℝ) * lv gm (c-1) (3-s) with hr
  have rc : ∀ k, Continuous (r k) := fun k =>
    continuous_const.mul ((lv_props gp _).1.comp (continuous_const.sub continuous_id))
  have r0 : ∀ s, r 0 s = 0 := fun s => by simp [hr]
  have rn : ∀ k, ∀ s ∈ Icc (0:ℝ) 3, 0 ≤ r k s := fun k s _ =>
    mul_nonneg (Nat.cast_nonneg _) ((lv_props gp _).2.1 _).le
  have s3 : (3:ℝ) ∈ Icc (0:ℝ) 3 := ⟨by norm_num, le_rfl⟩
  have T3 : (3:ℝ)/m = T := hT.symm
  have K0M : lev x0 ≤ M+1 := lev_le x0
  have level : ∀ k, Lc m p k 3 = ∑ x, if lev x = k then p x T else 0 := fun k => by
    unfold Lc; rw [T3]
  -- sums over levels are sums over configurations
  have regroup : ∀ S : Finset ℕ, ∑ k ∈ S, Lc m p k 3 = ∑ x ∈ univ.filter (fun x => lev x ∈ S), p x T := by
    intro S
    simp only [level]
    rw [sum_comm, sum_filter]
    exact sum_congr rfl fun x _ => sum_ite_eq S (lev x) fun _ => p x T
  refine ⟨pn, ?_, ?_⟩
  · have mass := chain_mass law r0 K0M 3 s3
    rw [regroup] at mass
    rwa [filter_true_of_mem fun x _ => Finset.mem_range.2 (Nat.lt_succ_of_le (lev_le x))] at mass
  · have key := count_bound hM hx0 K0M law rc r0 rn (fun k kM k1 s hs behind => by
      have t : 3 - s ∈ Icc (0:ℝ) 3 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have up := hb (k-1) (by omega) (3-s) t behind
      have eb : b (3-s) = 2/(10-s) := by
        unfold b
        have h1 : (10-s) ≠ 0 := by intro e; linarith [hs.2]
        have h2 : 1 + (3-s)/7 ≠ 0 := by intro e; linarith [hs.2]
        rw [div_eq_div_iff h2 h1]; ring
      rw [eb] at up
      exact mul_le_mul_of_nonneg_left up (Nat.cast_nonneg _))
    rw [regroup] at key
    refine key.trans (sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => ?_)
    · rw [mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, (mem_filter.1 hx.2).2⟩
    · exact pn x T ⟨T0, le_rfl⟩

/-- **The planner.** No flow from mu0_0 = 0.8 that ends with at least 37% in state 0 is a minimiser. -/
theorem not_minimiser (m : ℕ) (m0 : 0 < m) (T : ℝ) (hT : T = 3/m) (mu0 : Fin (m+1) → ℝ) (p0 : ∀ i, 0 ≤ mu0 i)
    (s0 : ∑ i, mu0 i = 1) (h8 : mu0 0 = 4/5) :
    (∃ mu al, AdmD T mu0 mu al ∧ cost2 T mu al = 28/55) ∧
    (∀ mu al, AdmD T mu0 mu al → 37/100 ≤ mu T 0 →
      193/250 ≤ cost2 T mu al ∧ ∃ mu' al', AdmD T mu0 mu' al' ∧ cost2 T mu' al' < cost2 T mu al) := by
  have mr : (0:ℝ) < m := by exact_mod_cast m0
  have mT : (m:ℝ)*T = 3 := by rw [hT]; field_simp
  have T0 : 0 ≤ T := by rw [hT]; positivity
  obtain ⟨mu', al', adm', c⟩ := planner_upper m0 mT p0 s0 (by rw [h8]; norm_num)
  have c' : cost2 T mu' al' = 28/55 := by rw [c, h8]; norm_num
  refine ⟨⟨mu', al', adm', c'⟩, fun mu al adm hx => ?_⟩
  have l := planner_lower T0 adm hx
  exact ⟨l, mu', al', adm', by rw [c']; linarith⟩

end COUNT

#print axioms COUNT.Yf_le_front
#print axioms COUNT.bound_of_Yf
#print axioms COUNT.chain_exists
#print axioms COUNT.chain_nonneg
#print axioms COUNT.chain_mass
#print axioms COUNT.count_bound
#print axioms COUNT.nash_exists
#print axioms COUNT.nash_uniqueG
#print axioms COUNT.master_exists
#print axioms COUNT.master_nonneg
#print axioms COUNT.count_law
#print axioms COUNT.planner_lower
#print axioms COUNT.planner_upper
#print axioms COUNT.main
#print axioms COUNT.not_minimiser
