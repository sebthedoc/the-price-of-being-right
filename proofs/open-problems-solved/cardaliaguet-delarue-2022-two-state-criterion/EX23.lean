/- EX23.lean: the hypothesis of JOIN23 (the planner has two minimisers) is met, and the failure of convergence
for the concrete game g(y) = exp(-4y).
1. A criterion (MAIN5.md, Lemma 9, "if" part): if t lambda(y) > 1 and X(y,t) < 1 for some y, then at some time
   t0 <= t and some x0 in (0,1) there are two different minimisers.  lambda(y) = -y g'(y) - g(y)/2,
   X(y,t) = y (1 + t g(y)/2)^2.
2. g(y) = exp(-4y) satisfies the data and, for every T > exp(3/2), the criterion at y = 3/8 before T.
3. The corollary on (0,T). -/
import JOIN23

set_option linter.all false
set_option maxHeartbeats 800000

namespace EX

open Set Real MeasureTheory Filter Exit
open scoped Topology

variable {g g' : ℝ → ℝ} {β : ℝ}

lemma chi_eq (t : ℝ) {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) : PLAN.chi g t r = r * (1 + t * g (r^2)/2) := by
  unfold PLAN.chi
  rw [PLAN.gc_eq ⟨sq_nonneg r, pow_le_one₀ r0 r1⟩]

/-- d chi / dr = 1 - t lambda(r^2) -/
lemma chi_der (d : FIN.Data g g') (t : ℝ) {r : ℝ} (r0 : 0 < r) (r1 : r < 1) :
    HasDerivAt (PLAN.chi g t) (1 - t * (-(r^2) * g' (r^2) - g (r^2)/2)) r := by
  have y0 : 0 < r^2 := pow_pos r0 2
  have y1 : r^2 < 1 := pow_lt_one₀ r0.le r1 two_ne_zero
  have hg : HasDerivAt g (g' (r^2)) (r^2) := (d.der _ ⟨y0.le, y1.le⟩).hasDerivAt (Icc_mem_nhds y0 y1)
  have hc : HasDerivAt (fun q => g (q^2)) (g' (r^2) * (2*r)) r := by
    have h := hg.comp r (hasDerivAt_pow 2 r)
    simpa [Function.comp_def] using h
  have h := (hasDerivAt_id r).mul (((hc.const_mul t).div_const 2).const_add 1)
  have e : PLAN.chi g t =ᶠ[𝓝 r] fun q => q * (1 + t * g (q^2)/2) := by
    filter_upwards [Ioo_mem_nhds r0 r1] with q hq
    exact chi_eq t hq.1.le hq.2.le
  refine (h.congr_of_eventuallyEq e).congr_deriv ?_
  simp only [id_eq]
  ring

/-- **Criterion for two minimisers** (MAIN5.md, Lemma 9, "if"): t lambda(y) > 1 and X(y,t) < 1 at some y give two
different minimisers at some time t0 <= t and some x0 in (0,1). -/
theorem two_minimisers (d : FIN.Data g g') {t y : ℝ} (t0 : 0 < t) (hy : y ∈ Icc (0:ℝ) 1)
    (lam : 1 < t * (-y * g' y - g y/2)) (X : y * (1 + t * g y/2)^2 < 1) :
    ∃ t0 x0 y1 y2 : ℝ, 0 < t0 ∧ t0 ≤ t ∧ 0 < x0 ∧ x0 < 1 ∧
      PLAN.IsMin g t0 x0 y1 ∧ PLAN.IsMin g t0 x0 y2 ∧ y1 ≠ y2 := by
  have C := JOIN.cost_of d
  have g0 : 0 < g 0 := d.pos 0 ⟨le_rfl, zero_le_one⟩
  have gy : 0 < g y := d.pos y hy
  -- y is inside (0,1)
  have yp : 0 < y := by
    refine lt_of_le_of_ne hy.1 fun e => ?_
    rw [← e] at lam
    have : 0 < t * g 0 := mul_pos t0 g0
    nlinarith
  have y1 : y < 1 := by
    refine lt_of_le_of_ne hy.2 fun e => ?_
    rw [e, one_mul] at X
    rw [e] at gy
    have : 0 < t * g 1 := mul_pos t0 gy
    nlinarith
  set a := sqrt y with ha
  have a0 : 0 < a := sqrt_pos.2 yp
  have a2 : a^2 = y := sq_sqrt yp.le
  have a1 : a < 1 := by
    have := sqrt_lt_sqrt yp.le y1
    rwa [sqrt_one] at this
  -- s* = chi(t,a) < 1
  set s := PLAN.chi g t a with hs
  have s1 : s < 1 := by
    have e : s = a * (1 + t * g y/2) := by rw [hs, chi_eq t a0.le a1.le, a2]
    have h : s^2 < 1 := by rw [e, mul_pow, a2]; exact X
    nlinarith
  have chi_mono : ∀ u v, u ≤ v → PLAN.chi g u a ≤ PLAN.chi g v a := fun u v h => by
    unfold PLAN.chi
    refine mul_le_mul_of_nonneg_left ?_ a0.le
    have := mul_le_mul_of_nonneg_right h (PLAN.gc_pos C (a^2)).le
    linarith
  have chi_pos : ∀ u, 0 ≤ u → 0 < PLAN.chi g u a := fun u u0 => a0.trans_le (PLAN.chi_ge C u0 a0.le)
  by_contra no
  -- hence a single minimiser at all times up to t
  have uniq : ∀ u, 0 < u → u ≤ t → ∀ q, 0 < q → q < 1 → PLAN.rmin g u q = PLAN.rmax g u q := by
    intro u u0 ut q q0 q1
    by_contra c
    have r0 : ∀ r, PLAN.Mn g u q r → 0 ≤ r := fun r m => m.1.1
    have m1 := PLAN.rmin_mn C u0 q
    have m2 := PLAN.rmax_mn C u0 q
    have q2 : sqrt (q^2) = q := sqrt_sq q0.le
    have x1 : q^2 < 1 := pow_lt_one₀ q0.le q1 two_ne_zero
    refine no ⟨u, q^2, (PLAN.rmin g u q)^2, (PLAN.rmax g u q)^2, u0, ut, pow_pos q0 2, x1,
      PLAN.mn_isMin C u0 (sq_nonneg q) x1.le (by rw [q2]; exact m1),
      PLAN.mn_isMin C u0 (sq_nonneg q) x1.le (by rw [q2]; exact m2), fun e => c ?_⟩
    exact (pow_left_inj₀ (r0 _ m1) (r0 _ m2) two_ne_zero).1 e
  -- a small time tau at which chi is increasing
  have lc : ContinuousOn (fun z => -z * g' z - g z/2) (Icc 0 1) :=
    (continuousOn_id.neg.mul d.dcont).sub (C.cont.div_const 2)
  obtain ⟨L, hL⟩ := isCompact_Icc.bddAbove_image lc
  set τ := min t (1/(|L| + 1)) with hτ
  have Lp : 0 < |L| + 1 := by positivity
  have τ0 : 0 < τ := lt_min t0 (div_pos one_pos Lp)
  have τt : τ ≤ t := min_le_left _ _
  have incr : StrictMonoOn (PLAN.chi g τ) (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (PLAN.chi_cont C τ).continuousOn fun r hr => ?_
    rw [interior_Icc] at hr
    rw [(chi_der d τ hr.1 hr.2).deriv]
    have lr : -(r^2) * g' (r^2) - g (r^2)/2 ≤ |L| :=
      (hL ⟨r^2, ⟨sq_nonneg r, pow_le_one₀ hr.1.le hr.2.le⟩, rfl⟩).trans (le_abs_self L)
    have h1 := mul_le_mul_of_nonneg_left lr τ0.le
    have h2 : τ * |L| < 1 := by
      have := (le_div_iff₀ Lp).1 (min_le_right t (1/(|L| + 1)))
      rw [← hτ] at this
      nlinarith
    linarith
  have start : PLAN.Mn g τ (PLAN.chi g τ a) a := by
    have sp := chi_pos τ τ0.le
    have sl : PLAN.chi g τ a ≤ 1 := (chi_mono τ t τt).trans s1.le
    have m := PLAN.rmin_mn C τ0 (PLAN.chi g τ a)
    have e := (PLAN.mn_int C τ0 sp sl m).2.2
    have : PLAN.rmin g τ (PLAN.chi g τ a) = a := incr.injOn m.1 ⟨a0.le, a1.le⟩ e
    rwa [this] at m
  -- follow the label a up to time t, by steps of fixed length
  set h := (1 - s)/g 0 with hh
  have h0 : 0 < h := div_pos (sub_pos.2 s1) g0
  have step : ∀ n : ℕ, ∀ u ∈ Icc τ t, u ≤ τ + n * h → PLAN.Mn g u (PLAN.chi g u a) a := by
    intro n
    induction n with
    | zero =>
      intro u hu le
      rw [Nat.cast_zero, zero_mul, add_zero] at le
      rw [le_antisymm le hu.1]; exact start
    | succ n ih =>
      intro u hu le
      by_cases c : u ≤ τ + n * h
      · exact ih u hu c
      push Not at c
      set u1 := τ + n * h with hu1
      have τu1 : τ ≤ u1 := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) h0.le)
      have u1t : u1 ≤ t := c.le.trans hu.2
      have u10 : 0 < u1 := τ0.trans_le τu1
      have m := ih u1 ⟨τu1, u1t⟩ le_rfl
      set S0 := PLAN.chi g u1 a with hS0
      have S00 : 0 < S0 := chi_pos u1 u10.le
      have S0s : S0 ≤ s := chi_mono u1 t u1t
      have S01 : S0 < 1 := S0s.trans_lt s1
      have mid : PLAN.Mid g u1 a S0 := ⟨⟨S00.le, S01.le⟩, PLAN.rmin_le C u10 m, PLAN.le_rmax C u10 m⟩
      obtain ⟨S, -, hS, -⟩ := PLAN.lemma7 C u10 a0 S00 S01 mid
      have le' : u ≤ u1 + (1 - S0)/g 0 := by
        have h1 : h ≤ (1 - S0)/g 0 := div_le_div_of_nonneg_right (by linarith) g0.le
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at le
        linarith
      obtain ⟨⟨S01', lo, hi⟩, Sle⟩ := hS u ⟨c.le, le'⟩
      have u0 : 0 < u := u10.trans c
      have Sp : 0 < S u := by
        refine lt_of_le_of_ne S01'.1 fun e => ?_
        rw [← e, PLAN.mn_zero C u0 (PLAN.rmax_mn C u0 0)] at hi
        linarith
      have Sl : S u < 1 := by linarith
      have eq := uniq u u0 hu.2 (S u) Sp Sl
      have ea : PLAN.rmin g u (S u) = a := le_antisymm lo (eq ▸ hi)
      have mm := PLAN.rmin_mn C u0 (S u)
      rw [ea] at mm
      rw [(PLAN.mn_int C u0 Sp Sl.le mm).2.2]
      exact mm
  obtain ⟨n, hn⟩ := exists_nat_ge ((t - τ)/h)
  have mt : PLAN.Mn g t s a := step n t ⟨τt, le_rfl⟩ (by
    have := (div_le_iff₀ h0).1 hn
    linarith)
  -- second order condition: chi decreases at a, so a is no minimiser
  have der := chi_der d t a0 a1
  rw [a2] at der
  have neg : 1 - t * (-y * g' y - g y/2) < 0 := by linarith
  have sl : ∀ᶠ r in 𝓝[>] a, slope (PLAN.chi g t) a r < 0 :=
    ((hasDerivAt_iff_tendsto_slope.1 der).mono_left (nhdsGT_le_nhdsNE a)).eventually_lt_const neg
  have below : ∀ᶠ r in 𝓝[>] a, PLAN.chi g t r < s ∧ r ≤ 1 := by
    filter_upwards [sl, Ioo_mem_nhdsGT a1, self_mem_nhdsWithin] with r h1 h2 h3
    refine ⟨?_, h2.2.le⟩
    have ar : a < r := h3
    rw [slope_def_field, div_neg_iff] at h1
    rcases h1 with h1 | h1
    · linarith [h1.2]
    · rw [hs]; linarith [h1.1]
  obtain ⟨u, au, hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 below
  have au' : a < u := au
  have anti := PLAN.Act_anti C (a := a) (b := u) (s := s) t0 fun r hr => (hu ⟨hr.1, hr.2.le⟩).1
  have lt := anti ⟨le_rfl, au'.le⟩ ⟨au'.le, le_rfl⟩ au'
  exact absurd (mt.2 u ⟨a0.le.trans au'.le, (hu ⟨au', le_rfl⟩).2⟩) (not_le.2 lt)

/-! ## the corollary on (0,T) -/

/-- if the planner has two minimisers at a time before T, the values do not converge to z in L^1((0,T) x (0,1)) -/
theorem no_convergence_0T (d : FIN.Data g g') (hβ : β = 0 ∨ 1/2 < β) {T t0 x0 y1 y2 : ℝ} (a0 : 0 < t0)
    (x00 : 0 < x0) (x01 : x0 < 1) (m1 : PLAN.IsMin g t0 x0 y1) (m2 : PLAN.IsMin g t0 x0 y2) (ne : y1 ≠ y2)
    (t0T : t0 < T) (M : ℕ → ℕ) (Mlim : Tendsto M atTop atTop) :
    (∀ n, ∃ v : Fin (M n + 1) → (Fin (M n + 1) → Fin (1+1)) → ℝ → ℝ, NashSysG (FIN.tsplit β g (M n)) T v) ∧
    ∀ v : (n : ℕ) → Fin (M n + 1) → (Fin (M n + 1) → Fin (1+1)) → ℝ → ℝ,
      (∀ n, NashSysG (FIN.tsplit β g (M n)) T (v n)) →
      ¬ Tendsto (fun n => ∫ t in (0:ℝ)..T, ∫ x in (0:ℝ)..1,
          |JOIN.gameP (v n) ⌊x * M n⌋₊ t - PLAN.zval g t x|) atTop (𝓝 0) := by
  have C := JOIN.cost_of d
  have β0 : 0 ≤ β := by rcases hβ with h | h <;> linarith
  have T0 : 0 ≤ T := by linarith
  have g0 : 0 < g 0 := d.pos 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨ex, no⟩ := JOIN.no_convergence_game d hβ a0 x00 x01 m1 m2 ne t0T le_rfl M Mlim
  refine ⟨ex, fun v hv conv => no v hv ?_⟩
  -- the error is integrable in t on (0,T)
  have mT : ((1:ℕ):ℝ) * T = T := by rw [Nat.cast_one, one_mul]
  have int : ∀ n, IntervalIntegrable (fun t => ∫ x in (0:ℝ)..1,
      |JOIN.gameP (v n) ⌊x * M n⌋₊ t - PLAN.zval g t x|) volume 0 T := by
    intro n
    have S0 : 0 ≤ ((1:ℕ):ℝ) * T := by rw [mT]; exact T0
    obtain ⟨V, W, sys⟩ := FIN.exists_sys d β0 S0 (M n)
    set f : ℕ → ℝ → ℝ := fun i => if i ≤ M n then FIN.ext (((1:ℕ):ℝ) * T) (FIN.pp V W i) else fun _ => 0 with hf
    set E : ℝ × ℝ → ℝ := fun q => |f (min ⌊q.2 * (M n)⌋₊ (M n)) q.1 - PLAN.zval g q.1 q.2| with hE
    have fc : ∀ i, Continuous (f i) := by
      intro i
      by_cases hi : i ≤ M n
      · simp only [hf, if_pos hi]
        exact FIN.ext_cont S0 (FIN.p_cont sys hi)
      · simp only [hf, if_neg hi]; exact continuous_const
    have Em : Measurable E := by
      have h : Measurable (fun p : ℝ × ℕ => f p.2 p.1) :=
        measurable_from_prod_countable_left fun i => (fc i).measurable
      have j : Measurable fun q : ℝ × ℝ => min ⌊q.2 * (M n)⌋₊ (M n) :=
        (Nat.measurable_floor.comp (measurable_snd.mul_const _)).min measurable_const
      have zm : Measurable fun q : ℝ × ℝ => PLAN.zval g q.1 q.2 := PLAN.zval_meas C
      exact ((h.comp (measurable_fst.prodMk j)).sub zm).norm
    have fe : ∀ i, i ≤ M n → ∀ t ∈ Icc 0 T, f i t = FIN.pp V W i t := fun i hi t ht => by
      simp only [hf, if_pos hi]; exact FIN.ext_eq _ (by rw [mT]; exact ht)
    have Ei : Integrable E (SHARP.mu 0 T) := by
      refine SHARP.mu_int (C := g 0 + g 0) Em fun q h1 _ => ?_
      have j : min ⌊q.2 * (M n)⌋₊ (M n) ≤ M n := min_le_right _ _
      have tS : q.1 ∈ Icc 0 (((1:ℕ):ℝ) * T) := by rw [mT]; exact h1
      have p := FIN.p_bounds d β0 sys le_rfl j tS
      simp only [hE, abs_abs]
      refine (abs_sub _ _).trans (add_le_add ?_ (PLAN.zval_bd C _ _))
      rw [fe _ j q.1 h1, abs_of_pos p.2.2]
      exact p.2.1.trans (FIN.Zt_le g0 tS.1)
    have it := Ei.integral_prod_left
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T0]
    refine it.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have tT : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have le : ⌊x * M n⌋₊ ≤ M n := by
      refine Nat.floor_le_of_le ?_
      have := mul_le_mul_of_nonneg_right hx.2 (Nat.cast_nonneg (α := ℝ) (M n))
      rwa [one_mul] at this
    have val := FIN.nash_reduced (m := 1) d β0 sys (hv n)
    have c0 : JOIN.conf (M n) ⌊x * M n⌋₊ 0 = 0 := by simp [JOIN.conf]
    have one : (1 : Fin (1+1)) ≠ 0 := by decide
    have e : JOIN.gameP (v n) ⌊x * M n⌋₊ t = FIN.pp V W ⌊x * M n⌋₊ t := by
      unfold JOIN.gameP FIN.pp
      rw [val 0 _ t tT, val 0 _ t tT, if_pos c0, Function.update_self, if_neg one, JOIN.othD_update,
        JOIN.othD_conf le, Nat.cast_one, one_mul]
    simp only [hE]
    rw [min_eq_left le, fe _ le t tT, e]
  refine squeeze_zero (fun n => ?_) (fun n => ?_) conv
  · exact intervalIntegral.integral_nonneg t0T.le fun t _ =>
      intervalIntegral.integral_nonneg zero_le_one fun x _ => abs_nonneg _
  · have i1 : IntervalIntegrable (fun t => ∫ x in (0:ℝ)..1,
        |JOIN.gameP (v n) ⌊x * M n⌋₊ t - PLAN.zval g t x|) volume 0 t0 :=
      (int n).mono_set (by
        rw [uIcc_of_le a0.le, uIcc_of_le T0]; exact Icc_subset_Icc le_rfl t0T.le)
    have i2 : IntervalIntegrable (fun t => ∫ x in (0:ℝ)..1,
        |JOIN.gameP (v n) ⌊x * M n⌋₊ t - PLAN.zval g t x|) volume t0 T :=
      (int n).mono_set (by
        rw [uIcc_of_le t0T.le, uIcc_of_le T0]; exact Icc_subset_Icc a0.le le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg a0.le fun t _ =>
      intervalIntegral.integral_nonneg zero_le_one fun x _ => abs_nonneg _)

/-! ## the example g(y) = exp(-4y) -/

noncomputable def ge (y : ℝ) : ℝ := exp (-4 * y)
noncomputable def ge' (y : ℝ) : ℝ := -4 * exp (-4 * y)

lemma ge_data : FIN.Data ge ge' := by
  refine ⟨fun y _ => exp_pos _, fun a _ b _ ab => exp_le_exp.2 (by linarith), fun y _ => ?_, ?_⟩
  · have h := ((hasDerivAt_id y).const_mul (-4 : ℝ)).exp
    have e : HasDerivAt ge (ge' y) y := by
      refine h.congr_deriv ?_
      unfold ge'; simp only [id_eq]; ring
    exact e.hasDerivWithinAt
  · exact (continuous_const.mul (continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn

/-- for every T > exp(3/2) the planner has two minimisers at some time before T -/
theorem ge_two_minimisers {T : ℝ} (hT : exp (3/2) < T) :
    ∃ t0 x0 y1 y2 : ℝ, 0 < t0 ∧ t0 < T ∧ 0 < x0 ∧ x0 < 1 ∧
      PLAN.IsMin ge t0 x0 y1 ∧ PLAN.IsMin ge t0 x0 y2 ∧ y1 ≠ y2 := by
  have E0 : 0 < exp (3/2) := exp_pos _
  set t := min ((exp (3/2) + T)/2) (6/5 * exp (3/2)) with ht
  have tl : exp (3/2) < t := lt_min (by linarith) (by linarith)
  have tT : t < T := (min_le_left _ _).trans_lt (by linarith)
  have t0 : 0 < t := E0.trans tl
  have ex : ge (3/8) = (exp (3/2))⁻¹ := by
    unfold ge; rw [← exp_neg]; norm_num
  set w := t * (exp (3/2))⁻¹ with hw
  have w1 : 1 < w := by
    have := mul_lt_mul_of_pos_right tl (inv_pos.2 E0)
    rwa [mul_inv_cancel₀ E0.ne'] at this
  have w2 : w ≤ 6/5 := by
    have := mul_le_mul_of_nonneg_right (min_le_right ((exp (3/2) + T)/2) (6/5 * exp (3/2)))
      (inv_pos.2 E0).le
    rwa [← ht, mul_assoc, mul_inv_cancel₀ E0.ne', mul_one] at this
  have lam : 1 < t * (-(3/8) * ge' (3/8) - ge (3/8)/2) := by
    have e : t * (-(3/8) * ge' (3/8) - ge (3/8)/2) = w := by
      have e' : ge' (3/8) = -4 * ge (3/8) := rfl
      rw [e', ex, hw]; ring
    rw [e]; exact w1
  have X : (3/8 : ℝ) * (1 + t * ge (3/8)/2)^2 < 1 := by
    rw [ex, ← hw]
    have : (1 + w/2)^2 ≤ (8/5)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  obtain ⟨u, x0, y1, y2, u0, ut, h⟩ := two_minimisers ge_data t0 (by norm_num : (3/8:ℝ) ∈ Icc (0:ℝ) 1) lam X
  exact ⟨u, x0, y1, y2, u0, ut.trans_lt tT, h⟩

/-- **The corollary.**  Two states, g(y) = exp(-4y), beta = 0 or beta > 1/2, T > exp(3/2): every game with
M_n + 1 players has a solution of its Nash system on [0,T], and for no sequence M_n -> infinity and no choice of
solutions do the value differences converge to the planner's z in L^1((0,T) x (0,1)). -/
theorem ge_no_convergence (hβ : β = 0 ∨ 1/2 < β) {T : ℝ} (hT : exp (3/2) < T)
    (M : ℕ → ℕ) (Mlim : Tendsto M atTop atTop) :
    (∀ n, ∃ v : Fin (M n + 1) → (Fin (M n + 1) → Fin (1+1)) → ℝ → ℝ, NashSysG (FIN.tsplit β ge (M n)) T v) ∧
    ∀ v : (n : ℕ) → Fin (M n + 1) → (Fin (M n + 1) → Fin (1+1)) → ℝ → ℝ,
      (∀ n, NashSysG (FIN.tsplit β ge (M n)) T (v n)) →
      ¬ Tendsto (fun n => ∫ t in (0:ℝ)..T, ∫ x in (0:ℝ)..1,
          |JOIN.gameP (v n) ⌊x * M n⌋₊ t - PLAN.zval ge t x|) atTop (𝓝 0) := by
  obtain ⟨t0, x0, y1, y2, a0, t0T, x00, x01, m1, m2, ne⟩ := ge_two_minimisers hT
  exact no_convergence_0T ge_data hβ a0 x00 x01 m1 m2 ne t0T M Mlim

end EX

#print axioms EX.two_minimisers
#print axioms EX.no_convergence_0T
#print axioms EX.ge_data
#print axioms EX.ge_two_minimisers
#print axioms EX.ge_no_convergence
