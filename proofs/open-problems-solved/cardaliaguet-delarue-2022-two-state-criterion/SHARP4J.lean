/- SHARP4J.lean: Theorem 1 (b) of MAIN9.md for 0 < beta < 1/2 (g in C^3, beta not in E_g) joined to the game, the
union with beta = 0 and beta >= 1/2, and the example g(y) = exp(-4y). -/
import SHARP4

set_option linter.all false
set_option maxHeartbeats 1000000

namespace SHARP4

open Set Real Finset MeasureTheory Filter Exit
open scoped Topology NNReal

variable {g g1 g2 g3 : ℝ → ℝ} {β S : ℝ}

/-- **section 5.8**, finite system: two minimisers at some time before T2 give failure on (0,T2) from the birth on -/
theorem finite_low (C : PLAN.C3 g g1 g2 g3) (β0 : 0 < β) (β2 : β < 1/2) (NE : NotExc β g g1 g2) {T2 t x ya yb : ℝ}
    (t0 : 0 < t) (tT : t < T2) (x0 : 0 < x) (x1 : x < 1) (ha : PLAN.IsMin g t x ya) (hb : PLAN.IsMin g t x yb)
    (ne : ya ≠ yb) :
    ∃ t0' : ℝ, 0 < t0' ∧ t0' < T2 ∧ ∀ u, t0' < u → u ≤ S → ∀ M : ℕ → ℕ, Tendsto M atTop atTop →
      ∀ V W : ℕ → ℕ → ℝ → ℝ, (∀ n, FIN.Sys β S g (M n) (V n) (W n)) →
      ¬ Tendsto (fun n => ∫ s in t0'..u, ∫ x in (0:ℝ)..1, |JOIN.pN (V n) (W n) (M n) s x - PLAN.zval g s x|)
        atTop (𝓝 0) := by
  obtain ⟨y0, t0', x0', d, B, sT⟩ := PLAN.lemma10 C.toC2 t0 tT x0 x1 ha hb ne
  exact ⟨t0', PLAN.Birth.t_pos B, sT, fun u h1 h2 M Ml V W sys => at_birth C B β0 β2 NE h1 h2 M Ml V W sys⟩

/-- convergence on (0,T) implies convergence on (t0,T) -/
lemma sub_window (d : FIN.Data g g1) (β0 : 0 ≤ β) {T t0 : ℝ} (a0 : 0 < t0) (t0T : t0 < T) (M : ℕ → ℕ)
    (v : (n : ℕ) → Fin (M n + 1) → (Fin (M n + 1) → Fin (1+1)) → ℝ → ℝ)
    (hv : ∀ n, NashSysG (FIN.tsplit β g (M n)) T (v n)) (V W : ℕ → ℕ → ℝ → ℝ)
    (sys : ∀ n, FIN.Sys β (((1:ℕ):ℝ) * T) g (M n) (V n) (W n))
    (conv : Tendsto (fun n => ∫ t in (0:ℝ)..T, ∫ x in (0:ℝ)..1,
      |JOIN.gameP (v n) ⌊x * M n⌋₊ t - PLAN.zval g t x|) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t in t0..T, ∫ x in (0:ℝ)..1, |JOIN.pN (V n) (W n) (M n) t x - PLAN.zval g t x|)
      atTop (𝓝 0) := by
  have C := JOIN.cost_of d
  have T0 : 0 ≤ T := by linarith
  have g0 : 0 < g 0 := d.pos 0 ⟨le_rfl, zero_le_one⟩
  have mT : ((1:ℕ):ℝ) * T = T := by rw [Nat.cast_one, one_mul]
  have same : ∀ n, ∀ t ∈ Icc 0 T, (∫ x in (0:ℝ)..1, |JOIN.gameP (v n) ⌊x * M n⌋₊ t - PLAN.zval g t x|)
      = ∫ x in (0:ℝ)..1, |JOIN.pN (V n) (W n) (M n) t x - PLAN.zval g t x| := by
    intro n t tT
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
    rw [Set.uIoc_of_le zero_le_one] at hx
    have le : ⌊x * M n⌋₊ ≤ M n := by
      refine Nat.floor_le_of_le ?_
      have := mul_le_mul_of_nonneg_right hx.2 (Nat.cast_nonneg (α := ℝ) (M n))
      rwa [one_mul] at this
    have val := FIN.nash_reduced (m := 1) d β0 (sys n) (hv n)
    have c0 : JOIN.conf (M n) ⌊x * M n⌋₊ 0 = 0 := by simp [JOIN.conf]
    have one : (1 : Fin (1+1)) ≠ 0 := by decide
    have e : JOIN.gameP (v n) ⌊x * M n⌋₊ t = JOIN.pN (V n) (W n) (M n) t x := by
      unfold JOIN.gameP JOIN.pN FIN.pp
      rw [val 0 _ t tT, val 0 _ t tT, if_pos c0, Function.update_self, if_neg one, JOIN.othD_update,
        JOIN.othD_conf le, Nat.cast_one, one_mul]
    rw [e]
  -- the error is integrable in t on (0,T)
  have int : ∀ n, IntervalIntegrable (fun t => ∫ x in (0:ℝ)..1,
      |JOIN.pN (V n) (W n) (M n) t x - PLAN.zval g t x|) volume 0 T := by
    intro n
    have S0 : 0 ≤ ((1:ℕ):ℝ) * T := by rw [mT]; exact T0
    set f : ℕ → ℝ → ℝ := fun i => if i ≤ M n then FIN.ext (((1:ℕ):ℝ) * T) (FIN.pp (V n) (W n) i)
      else fun _ => 0 with hf
    set E : ℝ × ℝ → ℝ := fun q => |f (min ⌊q.2 * (M n)⌋₊ (M n)) q.1 - PLAN.zval g q.1 q.2| with hE
    have fc : ∀ i, Continuous (f i) := by
      intro i
      by_cases hi : i ≤ M n
      · simp only [hf, if_pos hi]
        exact FIN.ext_cont S0 (FIN.p_cont (sys n) hi)
      · simp only [hf, if_neg hi]; exact continuous_const
    have Em : Measurable E := by
      have h : Measurable (fun p : ℝ × ℕ => f p.2 p.1) :=
        measurable_from_prod_countable_left fun i => (fc i).measurable
      have j : Measurable fun q : ℝ × ℝ => min ⌊q.2 * (M n)⌋₊ (M n) :=
        (Nat.measurable_floor.comp (measurable_snd.mul_const _)).min measurable_const
      have zm : Measurable fun q : ℝ × ℝ => PLAN.zval g q.1 q.2 := PLAN.zval_meas C
      exact ((h.comp (measurable_fst.prodMk j)).sub zm).norm
    have fe : ∀ i, i ≤ M n → ∀ t ∈ Icc 0 T, f i t = FIN.pp (V n) (W n) i t := fun i hi t ht => by
      simp only [hf, if_pos hi]; exact FIN.ext_eq _ (by rw [mT]; exact ht)
    have Ei : Integrable E (SHARP.mu 0 T) := by
      refine SHARP.mu_int (C := g 0 + g 0) Em fun q h1 _ => ?_
      have j : min ⌊q.2 * (M n)⌋₊ (M n) ≤ M n := min_le_right _ _
      have tS : q.1 ∈ Icc 0 (((1:ℕ):ℝ) * T) := by rw [mT]; exact h1
      have p := FIN.p_bounds d β0 (sys n) le_rfl j tS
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
    simp only [hE, JOIN.pN]
    rw [min_eq_left le, fe _ le t tT]
  have conv' : Tendsto (fun n => ∫ t in (0:ℝ)..T, ∫ x in (0:ℝ)..1,
      |JOIN.pN (V n) (W n) (M n) t x - PLAN.zval g t x|) atTop (𝓝 0) := by
    refine conv.congr fun n => intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le T0] at ht
    exact same n t ht
  refine squeeze_zero (fun n => ?_) (fun n => ?_) conv'
  · exact intervalIntegral.integral_nonneg t0T.le fun t _ =>
      intervalIntegral.integral_nonneg zero_le_one fun x _ => abs_nonneg _
  · have i1 : IntervalIntegrable (fun t => ∫ x in (0:ℝ)..1,
        |JOIN.pN (V n) (W n) (M n) t x - PLAN.zval g t x|) volume 0 t0 :=
      (int n).mono_set (by
        rw [uIcc_of_le a0.le, uIcc_of_le T0]; exact Icc_subset_Icc le_rfl t0T.le)
    have i2 : IntervalIntegrable (fun t => ∫ x in (0:ℝ)..1,
        |JOIN.pN (V n) (W n) (M n) t x - PLAN.zval g t x|) volume t0 T :=
      (int n).mono_set (by
        rw [uIcc_of_le t0T.le, uIcc_of_le T0]; exact Icc_subset_Icc a0.le le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg a0.le fun t _ =>
      intervalIntegral.integral_nonneg zero_le_one fun x _ => abs_nonneg _)

/-- **Theorem 1 (b) of MAIN9.md for 0 < beta < 1/2, for the game.**  g in C^3, beta not in E_g, two planner minimisers
at some time before T: every game with M_n + 1 players has a solution of its Nash system on [0,T], and for no choice
of solutions do the value differences converge to z in L^1((0,T) x (0,1)). -/
theorem no_convergence_game (C : PLAN.C3 g g1 g2 g3) (β0 : 0 < β) (β2 : β < 1/2) (NE : NotExc β g g1 g2)
    {T t x ya yb : ℝ} (t0 : 0 < t) (tT : t < T) (x0 : 0 < x) (x1 : x < 1) (ha : PLAN.IsMin g t x ya)
    (hb : PLAN.IsMin g t x yb) (ne : ya ≠ yb) (M : ℕ → ℕ) (Mlim : Tendsto M atTop atTop) :
    (∀ n, ∃ v : Fin (M n + 1) → (Fin (M n + 1) → Fin (1+1)) → ℝ → ℝ, NashSysG (FIN.tsplit β g (M n)) T v) ∧
    ∀ v : (n : ℕ) → Fin (M n + 1) → (Fin (M n + 1) → Fin (1+1)) → ℝ → ℝ,
      (∀ n, NashSysG (FIN.tsplit β g (M n)) T (v n)) →
      ¬ Tendsto (fun n => ∫ t in (0:ℝ)..T, ∫ x in (0:ℝ)..1,
          |JOIN.gameP (v n) ⌊x * M n⌋₊ t - PLAN.zval g t x|) atTop (𝓝 0) := by
  have d := fin_data C
  have T0 : 0 ≤ T := by linarith
  have mT : ((1:ℕ):ℝ) * T = T := by rw [Nat.cast_one, one_mul]
  have ex : ∀ n, ∃ V W, FIN.Sys β (((1:ℕ):ℝ) * T) g (M n) V W := fun n =>
    FIN.exists_sys d β0.le (by rw [mT]; exact T0) (M n)
  choose V W sys using ex
  refine ⟨fun n => ⟨_, FIN.red_nash (m := 1) d β0.le (sys n)⟩, fun v hv conv => ?_⟩
  obtain ⟨t0', a0, a1, no⟩ := finite_low (S := ((1:ℕ):ℝ) * T) C β0 β2 NE t0 tT x0 x1 ha hb ne
  exact no T a1 (by rw [mT]) M Mlim V W sys (sub_window d β0.le a0 a1 M v hv V W sys conv)

/-- **Theorem 1 (b) for every beta >= 0 outside E_g** (g in C^3) -/
theorem theorem1b (C : PLAN.C3 g g1 g2 g3) (β0 : 0 ≤ β) (NE : NotExc β g g1 g2) {T t x ya yb : ℝ} (t0 : 0 < t)
    (tT : t < T) (x0 : 0 < x) (x1 : x < 1) (ha : PLAN.IsMin g t x ya) (hb : PLAN.IsMin g t x yb) (ne : ya ≠ yb)
    (M : ℕ → ℕ) (Mlim : Tendsto M atTop atTop) :
    (∀ n, ∃ v : Fin (M n + 1) → (Fin (M n + 1) → Fin (1+1)) → ℝ → ℝ, NashSysG (FIN.tsplit β g (M n)) T v) ∧
    ∀ v : (n : ℕ) → Fin (M n + 1) → (Fin (M n + 1) → Fin (1+1)) → ℝ → ℝ,
      (∀ n, NashSysG (FIN.tsplit β g (M n)) T (v n)) →
      ¬ Tendsto (fun n => ∫ t in (0:ℝ)..T, ∫ x in (0:ℝ)..1,
          |JOIN.gameP (v n) ⌊x * M n⌋₊ t - PLAN.zval g t x|) atTop (𝓝 0) := by
  have d := fin_data C
  by_cases h : β = 0 ∨ 1/2 ≤ β
  · have T0 : 0 ≤ T := by linarith
    have mT : ((1:ℕ):ℝ) * T = T := by rw [Nat.cast_one, one_mul]
    have ex : ∀ n, ∃ V W, FIN.Sys β (((1:ℕ):ℝ) * T) g (M n) V W := fun n =>
      FIN.exists_sys d β0 (by rw [mT]; exact T0) (M n)
    choose V W sys using ex
    refine ⟨fun n => ⟨_, FIN.red_nash (m := 1) d β0 (sys n)⟩, fun v hv conv => ?_⟩
    exact HALF.theorem1b_high d h t0 x0 x1 ha hb ne tT (by rw [mT]) M Mlim V W sys
      (sub_window d β0 t0 tT M v hv V W sys conv)
  · rw [not_or, not_le] at h
    exact no_convergence_game C (lt_of_le_of_ne β0 (Ne.symm h.1)) h.2 NE t0 tT x0 x1 ha hb ne M Mlim

/-! ## the example g(y) = exp(-4y): E_g = {2/9} -/

noncomputable def ge2 (y : ℝ) : ℝ := 16 * exp (-4 * y)
noncomputable def ge3 (y : ℝ) : ℝ := -64 * exp (-4 * y)

lemma ge_C3 : PLAN.C3 EX.ge EX.ge' ge2 ge3 := by
  have d := EX.ge_data
  have e : ∀ (c y : ℝ), HasDerivAt (fun y => c * exp (-4 * y)) (c * (-4) * exp (-4 * y)) y := fun c y => by
    have h := (((hasDerivAt_id y).const_mul (-4 : ℝ)).exp).const_mul c
    refine h.congr_deriv ?_
    simp only [id_eq]; ring
  have k : ∀ c : ℝ, ContinuousOn (fun y => c * exp (-4 * y)) (Icc 0 1) := fun c =>
    (continuous_const.mul (continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have h1 : ∀ y, HasDerivAt EX.ge' (ge2 y) y := fun y => by
    refine (e (-4) y).congr_deriv ?_
    unfold ge2; ring
  have h2 : ∀ y, HasDerivAt ge2 (ge3 y) y := fun y => by
    refine (e 16 y).congr_deriv ?_
    unfold ge3; ring
  exact { cont := fun y hy => (d.der y hy).continuousWithinAt, anti := d.anti, pos := d.pos 1 ⟨zero_le_one, le_rfl⟩,
          der := d.der, cont1 := d.dcont, der2 := fun y _ => (h1 y).hasDerivWithinAt, cont2 := k 16,
          der3 := fun y _ => (h2 y).hasDerivWithinAt, cont3 := k (-64) }

lemma ge_not_exc (h : β ≠ 2/9) : NotExc β EX.ge EX.ge' ge2 := by
  intro y hy l l1 q
  have E : 0 < exp (-4 * y) := exp_pos _
  have y38 : y = 3/8 := by
    have e : PLAN.lam1 EX.ge' ge2 y = exp (-4 * y) * (6 - 16 * y) := by
      unfold PLAN.lam1 EX.ge' ge2; ring
    rw [e] at l1
    have := (mul_eq_zero.1 l1).resolve_left E.ne'
    linarith
  have el : PLAN.lam EX.ge EX.ge' y = EX.ge y := by
    unfold PLAN.lam EX.ge EX.ge'; rw [y38]; ring
  rw [el]
  have m : EX.ge y / (2 * EX.ge y) = 1/2 := by
    have : EX.ge y ≠ 0 := E.ne'
    field_simp
  rw [m]
  intro c
  apply h
  rw [c]; norm_num

/-- **the example**: two states, g(y) = exp(-4y), every beta >= 0 except 2/9, every T > exp(3/2) -/
theorem ge_theorem1b (β0 : 0 ≤ β) (h : β ≠ 2/9) {T : ℝ} (hT : exp (3/2) < T) (M : ℕ → ℕ)
    (Mlim : Tendsto M atTop atTop) :
    (∀ n, ∃ v : Fin (M n + 1) → (Fin (M n + 1) → Fin (1+1)) → ℝ → ℝ, NashSysG (FIN.tsplit β EX.ge (M n)) T v) ∧
    ∀ v : (n : ℕ) → Fin (M n + 1) → (Fin (M n + 1) → Fin (1+1)) → ℝ → ℝ,
      (∀ n, NashSysG (FIN.tsplit β EX.ge (M n)) T (v n)) →
      ¬ Tendsto (fun n => ∫ t in (0:ℝ)..T, ∫ x in (0:ℝ)..1,
          |JOIN.gameP (v n) ⌊x * M n⌋₊ t - PLAN.zval EX.ge t x|) atTop (𝓝 0) := by
  obtain ⟨t0, x0, y1, y2, a0, t0T, x00, x01, m1, m2, ne⟩ := EX.ge_two_minimisers hT
  exact theorem1b ge_C3 β0 (ge_not_exc h) a0 t0T x00 x01 m1 m2 ne M Mlim

end SHARP4

#print axioms SHARP4.at_birth
#print axioms SHARP4.finite_low
#print axioms SHARP4.no_convergence_game
#print axioms SHARP4.theorem1b
#print axioms SHARP4.ge_theorem1b
