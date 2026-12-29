/- JOIN23.lean: failure of convergence of the finite game to the planner where the planner has two minimisers,
for beta = 0 or beta > 1/2 (MAIN5.md, Theorem 1 (b), sections 5.1 to 5.7).
Joins FIN.lean (the finite system), PLAN.lean (the planner) and SHARP3.lean (the contradiction). -/
import FIN
import PLAN
import SHARP3

set_option linter.all false
set_option maxHeartbeats 800000

namespace JOIN

open Set Real Finset MeasureTheory Filter Exit
open scoped Topology NNReal

variable {g g' : ℝ → ℝ} {β S : ℝ}

/-- the finite side's data (g positive, nonincreasing, C^1) satisfy the planner's hypotheses -/
lemma cost_of (d : FIN.Data g g') : PLAN.Cost g :=
  ⟨fun y hy => (d.der y hy).continuousWithinAt, d.anti, d.pos 1 ⟨zero_le_one, le_rfl⟩⟩

/-- p_N(t,x) = p_i(t) for x in [i/M, (i+1)/M) -/
noncomputable def pN (V W : ℕ → ℝ → ℝ) (M : ℕ) (t x : ℝ) : ℝ := FIN.pp V W ⌊x * M⌋₊ t

/-- **Failure of convergence, for the finite system (1).**  Let g be positive, nonincreasing and C^1, beta = 0 or
beta > 1/2, and let the planner have two different minimisers at (t0,x0), t0 > 0, 0 < x0 < 1.  Then for every
t2 in (t0,S] and all solutions of the system with M_n -> infinity, p_N does not converge to the planner's z in
L^1((t0,t2) x (0,1)). -/
theorem no_convergence (d : FIN.Data g g') (hβ : β = 0 ∨ 1/2 < β) {t0 t2 x0 y1 y2 : ℝ} (a0 : 0 < t0)
    (x00 : 0 < x0) (x01 : x0 < 1) (m1 : PLAN.IsMin g t0 x0 y1) (m2 : PLAN.IsMin g t0 x0 y2) (ne : y1 ≠ y2)
    (tt : t0 < t2) (t2S : t2 ≤ S) (M : ℕ → ℕ) (Mlim : Tendsto M atTop atTop) (V W : ℕ → ℕ → ℝ → ℝ)
    (sys : ∀ n, FIN.Sys β S g (M n) (V n) (W n)) :
    ¬ Tendsto (fun n => ∫ t in t0..t2, ∫ x in (0:ℝ)..1, |pN (V n) (W n) (M n) t x - PLAN.zval g t x|)
      atTop (𝓝 0) := by
  intro conv
  have β0 : 0 ≤ β := by rcases hβ with h | h <;> linarith
  have C := cost_of d
  have g0 : 0 < g 0 := d.pos 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨t2', c0, σ, zl, zr, t02, t2m, c00, lip, -, rg, jumps, weak⟩ :=
    PLAN.jump_window C a0 x00 x01 m1 m2 ne (show t0 < (t0+t2)/2 by linarith)
  have S0 : 0 ≤ S := by linarith
  have inside : ∀ t ∈ Icc t0 t2', 0 < t ∧ t < S := fun t ht => ⟨lt_of_lt_of_le a0 ht.1, by linarith [ht.2]⟩
  have inS : ∀ t ∈ Icc t0 t2', t ∈ Icc 0 S := fun t ht => ⟨(inside t ht).1.le, (inside t ht).2.le⟩
  -- only sizes M >= 1
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (Mlim.eventually_ge_atTop 1)
  have shift : Tendsto (fun n : ℕ => n + N0) atTop atTop := tendsto_add_atTop_nat N0
  set M' : ℕ → ℕ := fun n => M (n + N0) with hM'
  set V' : ℕ → ℕ → ℝ → ℝ := fun n => V (n + N0) with hV'
  set W' : ℕ → ℕ → ℝ → ℝ := fun n => W (n + N0) with hW'
  have sys' : ∀ n, FIN.Sys β S g (M' n) (V' n) (W' n) := fun n => sys (n + N0)
  have M0 : ∀ n, 0 < M' n := fun n => hN0 (n + N0) (Nat.le_add_left _ _)
  have M'lim : Tendsto M' atTop atTop := Mlim.comp shift
  set K : ℝ := g 0 + β * g 0 with hK
  have βg : 0 ≤ β * g 0 := mul_nonneg β0 g0.le
  have K0 : 0 ≤ K := by rw [hK]; linarith
  set r : ℕ → ℕ → ℝ → ℝ := fun n i => if i < M' n then FIN.ext S (FIN.rv (V' n) (W' n) i) else fun _ => 0 with hr
  set a : ℕ → ℕ → ℝ → ℝ := fun n i => if i < M' n then FIN.ext S (FIN.av (V' n) i) else fun _ => 0 with ha
  have rv_eq : ∀ n i, i < M' n → ∀ t ∈ Icc 0 S, r n i t = FIN.rv (V' n) (W' n) i t := fun n i hi t ht => by
    simp only [hr, if_pos hi]; exact FIN.ext_eq _ ht
  have av_eq : ∀ n i, i < M' n → ∀ t ∈ Icc 0 S, a n i t = FIN.av (V' n) i t := fun n i hi t ht => by
    simp only [ha, if_pos hi]; exact FIN.ext_eq _ ht
  have Wc : ∀ n i, i ≤ M' n → ContinuousOn (W' n i) (Icc 0 S) := fun n i hi t ht =>
    ((sys' n).Weq i hi t ht).continuousWithinAt
  have pr : ∀ n i, i ≤ M' n → ∀ t ∈ Icc 0 S, 0 < FIN.pp (V' n) (W' n) i t ∧ FIN.pp (V' n) (W' n) i t ≤ g 0 := by
    intro n i hi t ht
    have h := FIN.p_bounds d β0 (sys' n) le_rfl hi ht
    exact ⟨h.2.2, h.2.1.trans (FIN.Zt_le g0 ht.1)⟩
  have ar : ∀ n i, i < M' n → ∀ t ∈ Icc 0 S, 0 ≤ FIN.av (V' n) i t ∧ FIN.av (V' n) i t ≤ β * g 0 :=
    fun n i hi t ht => ⟨FIN.a_nonneg d β0 (sys' n) hi ht, FIN.a_le d β0 (sys' n) hi ht⟩
  have F : ∀ n, SHARP.Fin2 t0 t2' K (M' n) (r n) (a n) := by
    intro n
    refine ⟨M0 n, fun i => ?_, fun i => ?_, fun i i1 iM t ht => ?_, fun i iM t ht => ?_, fun i iM t ht => ?_,
      fun t ht => ?_⟩
    · by_cases hi : i < M' n
      · simp only [hr, if_pos hi]
        exact FIN.ext_cont S0 ((Wc n i hi.le).sub (FIN.V_cont (sys' n) (i := i+1) hi))
      · simp only [hr, if_neg hi]; exact continuous_const
    · by_cases hi : i < M' n
      · simp only [ha, if_pos hi]
        exact FIN.ext_cont S0 ((FIN.V_cont (sys' n) (i := i+1) hi).sub (FIN.V_cont (sys' n) (i := i) hi.le))
      · simp only [ha, if_neg hi]; exact continuous_const
    · have tS := inside t ht
      have i1M : i - 1 < M' n := by omega
      have der := (FIN.eq2 (sys' n) iM (inS t ht)).hasDerivAt (Icc_mem_nhds tS.1 tS.2)
      have ev : r n i =ᶠ[𝓝 t] FIN.rv (V' n) (W' n) i := by
        filter_upwards [Ioo_mem_nhds tS.1 tS.2] with u hu
        exact rv_eq n i iM u (Ioo_subset_Icc_self hu)
      refine (der.congr_of_eventuallyEq ev).congr_deriv ?_
      rw [rv_eq n i iM t (inS t ht), rv_eq n (i-1) i1M t (inS t ht), av_eq n i iM t (inS t ht)]
      unfold FIN.cv FIN.ev
      ring
    · rw [rv_eq n i iM t (inS t ht)]
      have p := pr n i iM.le t (inS t ht)
      have q := ar n i iM t (inS t ht)
      have e : FIN.rv (V' n) (W' n) i t = FIN.pp (V' n) (W' n) i t - FIN.av (V' n) i t := by
        unfold FIN.rv FIN.pp FIN.av; ring
      rw [e, hK]
      exact abs_le.2 ⟨by linarith [p.1, q.2], by linarith [p.2, q.1]⟩
    · rw [av_eq n i iM t (inS t ht)]
      have q := ar n i iM t (inS t ht)
      exact ⟨q.1, by rw [hK]; linarith [q.2]⟩
    · rw [sum_congr rfl fun i hi => av_eq n i (Finset.mem_range.1 hi) t (inS t ht)]
      have e : ∑ i ∈ Finset.range (M' n), FIN.av (V' n) i t = V' n (M' n) t - V' n 0 t :=
        Finset.sum_range_sub (fun i => V' n i t) (M' n)
      have b := FIN.V_bounds d β0 (sys' n) le_rfl (inS t ht)
      rw [e, hK]
      linarith [(b.2 (M' n) le_rfl).2, (b.2 0 (Nat.zero_le _)).1]
  -- the convergence, in the form of SHARP3
  set f : ℕ → ℕ → ℝ → ℝ := fun n i => if i ≤ M' n then FIN.ext S (FIN.pp (V' n) (W' n) i) else fun _ => 0 with hf
  set E : ℕ → ℝ × ℝ → ℝ := fun n q => |f n (min ⌊q.2 * (M' n)⌋₊ (M' n)) q.1 - PLAN.zval g q.1 q.2| with hE
  have fc : ∀ n i, Continuous (f n i) := by
    intro n i
    by_cases hi : i ≤ M' n
    · simp only [hf, if_pos hi]
      exact FIN.ext_cont S0 (FIN.p_cont (sys' n) hi)
    · simp only [hf, if_neg hi]; exact continuous_const
  have fe : ∀ n i, i ≤ M' n → ∀ t ∈ Icc 0 S, f n i t = FIN.pp (V' n) (W' n) i t := fun n i hi t ht => by
    simp only [hf, if_pos hi]; exact FIN.ext_eq _ ht
  have zm : Measurable fun q : ℝ × ℝ => PLAN.zval g q.1 q.2 := PLAN.zval_meas C
  have Em : ∀ n, Measurable (E n) := by
    intro n
    have h : Measurable (fun p : ℝ × ℕ => f n p.2 p.1) :=
      measurable_from_prod_countable_left fun i => (fc n i).measurable
    have j : Measurable fun q : ℝ × ℝ => min ⌊q.2 * (M' n)⌋₊ (M' n) :=
      (Nat.measurable_floor.comp (measurable_snd.mul_const _)).min measurable_const
    exact ((h.comp (measurable_fst.prodMk j)).sub zm).norm
  have Ei : ∀ n, Integrable (E n) (SHARP.mu t0 t2) := by
    intro n
    refine SHARP.mu_int (C := g 0 + g 0) (Em n) fun q h1 _ => ?_
    have tS : q.1 ∈ Icc 0 S := ⟨by linarith [h1.1], h1.2.trans t2S⟩
    have j : min ⌊q.2 * (M' n)⌋₊ (M' n) ≤ M' n := min_le_right _ _
    simp only [hE, abs_abs]
    have p := pr n _ j q.1 tS
    refine (abs_sub _ _).trans (add_le_add ?_ (PLAN.zval_bd C _ _))
    rw [fe n _ j q.1 tS, abs_of_pos p.1]
    exact p.2
  have ne1 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by rw [ae_iff]; simp
  have floor_lt : ∀ (n : ℕ) (x : ℝ), 0 < x → x < 1 → ⌊x * (M' n)⌋₊ < M' n := by
    intro n x x0' x1
    have Mr : (0:ℝ) < M' n := by exact_mod_cast M0 n
    rw [Nat.floor_lt (mul_nonneg x0'.le Mr.le)]
    have := mul_lt_mul_of_pos_right x1 Mr
    rwa [one_mul] at this
  have iter : ∀ n, ∫ q, E n q ∂(SHARP.mu t0 t2)
      = ∫ t in t0..t2, ∫ x in (0:ℝ)..1, |pN (V' n) (W' n) (M' n) t x - PLAN.zval g t x| := by
    intro n
    rw [SHARP.mu_iter tt.le (Ei n)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le tt.le] at ht
    have tS : t ∈ Icc 0 S := ⟨by linarith [ht.1], ht.2.trans t2S⟩
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ne1] with x x1 hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    have lt := floor_lt n x hx.1 (lt_of_le_of_ne hx.2 x1)
    simp only [hE, pN]
    rw [min_eq_left lt.le, fe n _ lt.le t tS]
  have Data : SHARP.Data t0 t2' 0 1 K M' r a (PLAN.zval g) := by
    refine ⟨t02, K0, F, M'lim, PLAN.zval_meas C, fun t x => (PLAN.zval_bd C t x).trans (by rw [hK]; linarith), ?_⟩
    have sub : Ioc t0 t2' ×ˢ Ioc (0:ℝ) 1 ⊆ Ioc t0 t2 ×ˢ Ioc (0:ℝ) 1 :=
      Set.prod_mono (Ioc_subset_Ioc le_rfl (by linarith)) Subset.rfl
    have le : SHARP.mu t0 t2' ≤ SHARP.mu t0 t2 := by
      unfold SHARP.mu
      rw [Measure.prod_restrict, Measure.prod_restrict]
      exact Measure.restrict_mono sub le_rfl
    refine squeeze_zero (fun n => integral_nonneg fun q => Set.indicator_nonneg (fun _ _ => abs_nonneg _) q)
      (fun n => ?_) ((conv.comp shift).congr fun n => (iter n).symm)
    have E0 : 0 ≤ᵐ[SHARP.mu t0 t2] E n := Eventually.of_forall fun q => abs_nonneg _
    refine le_trans ?_ (integral_mono_measure le E0 (Ei n))
    refine integral_mono_of_nonneg
      (Eventually.of_forall fun q => Set.indicator_nonneg (fun _ _ => abs_nonneg _) q)
      ((Ei n).mono_measure le) ?_
    have ne2 : ∀ᵐ q ∂(SHARP.mu t0 t2'), q.2 ≠ 1 := by
      unfold SHARP.mu
      exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae ne1)
    filter_upwards [SHARP.mu_ae t0 t2', ne2] with q hq q1
    have tS := inS q.1 hq.1
    have lt := floor_lt n q.2 hq.2.1 (lt_of_le_of_ne hq.2.2 q1)
    have idx : SHARP.idx (M' n) q.2 = ⌊q.2 * (M' n)⌋₊ := min_eq_left (by omega)
    unfold SHARP.on
    rw [Set.indicator_of_mem (show q ∈ {q : ℝ × ℝ | q.2 ∈ Ioc (0:ℝ) 1} from hq.2)]
    simp only [SHARP.hat, hE, idx]
    rw [min_eq_left lt.le, fe n _ lt.le q.1 tS, rv_eq n _ lt q.1 tS, av_eq n _ lt q.1 tS]
    refine le_of_eq (congrArg abs ?_)
    unfold FIN.rv FIN.av FIN.pp; ring
  -- the sign of Lemma 3
  have Sg : SHARP.Sign t0 t2' M' r a := by
    refine SHARP.sign_of_lemma3 K0 F ?_
    rcases hβ with hb | hb
    · right
      intro n i i1 iM t ht
      have i1M : i - 1 < M' n := by omega
      rw [av_eq n i iM t (inS t ht), rv_eq n i iM t (inS t ht), rv_eq n (i-1) i1M t (inS t ht)]
      have q := ar n i iM t (inS t ht)
      rw [hb, zero_mul] at q
      exact ⟨le_antisymm q.2 q.1, FIN.lemma4_e_nonneg d β0 (by rw [hb]; norm_num) (sys' n) i1 iM (inS t ht)⟩
    · left
      set θ : ℝ := min β 1 with hθ
      have θh : 1/2 < θ := lt_min hb (by norm_num)
      set μ : ℕ → ℕ → ℝ → ℝ := fun n i t => if i ∈ Finset.Ico 1 (M' n) then
        max (-(FIN.av (V' n) i t - θ * FIN.ev (V' n) (W' n) i t)) 0 else 0 with hμ
      set ν : ℕ → ℕ → ℝ → ℝ := fun n i t => if i ∈ Finset.Ico 1 (M' n) then
        max (-(FIN.ev (V' n) (W' n) i t)) 0 else 0 with hν
      refine ⟨2*θ - 1, by linarith, μ, ν, fun n => β * FIN.eps g (M' n) + β * FIN.eps g (M' n), ?_,
        fun n i t => ?_, fun n t ht => ?_, fun n i i1 iM t ht => ?_⟩
      · have h := ((FIN.lemma4_data d).comp M'lim).const_mul β
        rw [mul_zero] at h
        have := h.add h
        rwa [add_zero] at this
      · simp only [hμ, hν]
        constructor <;> split <;> first | exact le_max_right _ _ | exact le_rfl
      · have sub : Finset.Ico 1 (M' n) ⊆ Finset.range (M' n) := fun i hi => Finset.mem_range.2 (Finset.mem_Ico.1 hi).2
        have e : ∀ w : ℕ → ℝ, ∑ i ∈ Finset.range (M' n), (if i ∈ Finset.Ico 1 (M' n) then w i else 0)
            = ∑ i ∈ Finset.Ico 1 (M' n), w i := fun w => by rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 sub]
        simp only [hμ, hν]
        rw [sum_add_distrib, e, e]
        exact add_le_add
          (FIN.lemma4_f d β0 (sys' n) (θ := θ) (by linarith) (min_le_left _ _) (min_le_right _ _) (inS t ht))
          (FIN.lemma4_e d β0 (sys' n) (inS t ht))
      · have i1M : i - 1 < M' n := by omega
        have mem : i ∈ Finset.Ico 1 (M' n) := Finset.mem_Ico.2 ⟨i1, iM⟩
        rw [av_eq n i iM t (inS t ht), rv_eq n i iM t (inS t ht), rv_eq n (i-1) i1M t (inS t ht)]
        simp only [hμ, hν, if_pos mem]
        have e : FIN.rv (V' n) (W' n) (i-1) t - FIN.rv (V' n) (W' n) i t = FIN.ev (V' n) (W' n) i t := rfl
        rw [e]
        have p := le_max_left (-(FIN.av (V' n) i t - θ * FIN.ev (V' n) (W' n) i t)) 0
        have q := le_max_left (-(FIN.ev (V' n) (W' n) i t)) 0
        exact ⟨by linarith, by linarith⟩
  exact SHARP.no_convergence_lip Data Sg c00 lip rg jumps weak

/-! ## the game itself: two states, M other players -/

/-- player 0 and the players 1..c are in state 0 (the state S), the others in state 1 -/
def conf (M c : ℕ) : Fin (M+1) → Fin (1+1) := fun j => if j.val ≤ c then 0 else 1

lemma othD_conf {M c : ℕ} (hc : c ≤ M) : othD (conf M c) 0 = c := by
  unfold othD conf
  have e : ((univ.erase (0 : Fin (M+1))).filter fun j => (if j.val ≤ c then (0 : Fin (1+1)) else 1) = 0)
      = (Finset.Iic (⟨c, by omega⟩ : Fin (M+1))).erase 0 := by
    ext j
    have h : ((if j.val ≤ c then (0 : Fin (1+1)) else 1) = 0) ↔ j.val ≤ c := by
      split
      · rename_i q; simp [q]
      · rename_i q; simp [q]
    simp only [mem_filter, mem_erase, Finset.mem_univ, and_true, Finset.mem_Iic, h]
    exact Iff.rfl
  rw [e, card_erase_of_mem (Finset.mem_Iic.2 (Fin.zero_le _)), Fin.card_Iic]
  simp

lemma othD_update {N m : ℕ} (x : Fin N → Fin (m+1)) (i : Fin N) (k : Fin (m+1)) :
    othD (Function.update x i k) i = othD x i := by
  unfold othD
  refine congrArg card (filter_congr fun j hj => ?_)
  rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-- the value difference of player 0 in state 0 who sees c others there: what it gains by being in state 1 -/
noncomputable def gameP {M : ℕ} (v : Fin (M+1) → (Fin (M+1) → Fin (1+1)) → ℝ → ℝ) (c : ℕ) (t : ℝ) : ℝ :=
  v 0 (conf M c) t - v 0 (Function.update (conf M c) 0 1) t

/-- **Theorem 1 (b) of MAIN5.md for beta = 0 or beta > 1/2, for the game.**  Every game with M_n + 1 players
has a solution of its Nash system on [0,T], and for no choice of solutions do the value differences converge to
the planner's z in L^1((t0,t2) x (0,1)). -/
theorem no_convergence_game (d : FIN.Data g g') (hβ : β = 0 ∨ 1/2 < β) {T t0 t2 x0 y1 y2 : ℝ} (a0 : 0 < t0)
    (x00 : 0 < x0) (x01 : x0 < 1) (m1 : PLAN.IsMin g t0 x0 y1) (m2 : PLAN.IsMin g t0 x0 y2) (ne : y1 ≠ y2)
    (tt : t0 < t2) (t2T : t2 ≤ T) (M : ℕ → ℕ) (Mlim : Tendsto M atTop atTop) :
    (∀ n, ∃ v : Fin (M n + 1) → (Fin (M n + 1) → Fin (1+1)) → ℝ → ℝ, NashSysG (FIN.tsplit β g (M n)) T v) ∧
    ∀ v : (n : ℕ) → Fin (M n + 1) → (Fin (M n + 1) → Fin (1+1)) → ℝ → ℝ,
      (∀ n, NashSysG (FIN.tsplit β g (M n)) T (v n)) →
      ¬ Tendsto (fun n => ∫ t in t0..t2, ∫ x in (0:ℝ)..1,
          |gameP (v n) ⌊x * M n⌋₊ t - PLAN.zval g t x|) atTop (𝓝 0) := by
  have β0 : 0 ≤ β := by rcases hβ with h | h <;> linarith
  have T0 : 0 ≤ T := by linarith
  have mT : ((1:ℕ):ℝ) * T = T := by rw [Nat.cast_one, one_mul]
  have ex : ∀ n, ∃ V W, FIN.Sys β (((1:ℕ):ℝ) * T) g (M n) V W := fun n =>
    FIN.exists_sys d β0 (by rw [mT]; exact T0) (M n)
  choose V W sys using ex
  refine ⟨fun n => ⟨_, FIN.red_nash (m := 1) d β0 (sys n)⟩, fun v hv conv => ?_⟩
  refine no_convergence d hβ a0 x00 x01 m1 m2 ne tt (by rw [mT]; exact t2T) M Mlim V W sys ?_
  refine conv.congr fun n => intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le tt.le] at ht
  have tT : t ∈ Icc 0 T := ⟨by linarith [ht.1], ht.2.trans t2T⟩
  refine intervalIntegral.integral_congr_ae ?_
  refine Eventually.of_forall fun x hx => ?_
  rw [Set.uIoc_of_le zero_le_one] at hx
  have le : ⌊x * M n⌋₊ ≤ M n := by
    refine Nat.floor_le_of_le ?_
    have := mul_le_mul_of_nonneg_right hx.2 (Nat.cast_nonneg (α := ℝ) (M n))
    rwa [one_mul] at this
  have val := FIN.nash_reduced (m := 1) d β0 (sys n) (hv n)
  have c0 : conf (M n) ⌊x * M n⌋₊ 0 = 0 := by simp [conf]
  have one : (1 : Fin (1+1)) ≠ 0 := by decide
  have e : gameP (v n) ⌊x * M n⌋₊ t = pN (V n) (W n) (M n) t x := by
    unfold gameP pN FIN.pp
    rw [val 0 _ t tT, val 0 _ t tT, if_pos c0, Function.update_self, if_neg one, othD_update, othD_conf le,
      Nat.cast_one, one_mul]
  rw [e]

end JOIN

#print axioms JOIN.no_convergence
#print axioms JOIN.no_convergence_game
