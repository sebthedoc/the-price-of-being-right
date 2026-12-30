/- THM1.lean: MAIN7 Theorem 1 (a): if the planner's z has no jump on (0,T) x (0,1), then p_N -> z in L^1.
The test (Lemma 9, the direction "no jump implies dX/dy > 0") is `LIMD.b_c`. -/
import L12
import LIMD

set_option linter.all false
set_option maxHeartbeats 800000

namespace L12

open Set Real Filter MeasureTheory FIN
open scoped Topology

variable {g g' : ℝ → ℝ}

/-- z has no jump in (0,T) x (0,1): the planner has one minimiser everywhere -/
def NoJump (g : ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ t ∈ Set.Ioo (0:ℝ) T, ∀ x ∈ Set.Ioo (0:ℝ) 1, ∀ y1 y2, PLAN.IsMin g t x y1 → PLAN.IsMin g t x y2 → y1 = y2

/-- **Lemma 9, "only if" read backwards**: with no jump, the hypothesis of Lemma 12 holds below T and 1 -/
theorem region_of_noJump (d : Data g g') {T s0 x1 : ℝ} (NJ : NoJump g T) (sT : s0 < T) (x11 : x1 < 1) :
    Region g g' s0 x1 := by
  have C := plan_cost d
  have G : LIM.Cost (PLAN.gc g) := ⟨PLAN.gc_cont C, PLAN.gc_anti C, PLAN.gc_pos C, fun y y1 => by
    unfold PLAN.gc
    rw [min_eq_right y1, min_self]⟩
  have gd : ∀ y ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (PLAN.gc g) (g' y) y := fun y hy => by
    have k := (d.der y (Ioo_subset_Icc_self hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2)
    refine k.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz using PLAN.gc_eq (Ioo_subset_Icc_self hz)
  have U : LIMD.Unique (PLAN.gc g) T := by
    intro t ht s hs a b ma mb
    have s2 : s^2 ∈ Set.Ioo (0:ℝ) 1 := ⟨by have := hs.1; positivity, by nlinarith [hs.1, hs.2]⟩
    have conv : ∀ r, LIMD.IsMin (LIMD.Fp (PLAN.gc g)) LIMD.Lp t s r → PLAN.IsMin g t (s^2) (r^2) := by
      intro r m
      have val : ∀ q ∈ Set.Icc 0 s, LIMD.act (LIMD.Fp (PLAN.gc g)) LIMD.Lp q t s = PLAN.Fy g t (s^2) (q^2) := by
        intro q hq
        have q1 : q^2 ∈ Set.Icc (0:ℝ) 1 := ⟨sq_nonneg _, by nlinarith [hq.1, hq.2, hs.2]⟩
        have e : LIMD.Gint (PLAN.gc g) (q^2) = PLAN.Gi g (q^2) := PLAN.Gc_eq q1
        unfold LIMD.act LIMD.Fp LIMD.Lp PLAN.Fy
        rw [e, sqrt_sq hs.1.le, sqrt_sq hq.1]
        have := ht.1.ne'
        field_simp
      refine ⟨⟨sq_nonneg _, by nlinarith [m.1.1, m.1.2]⟩, fun y hy => ?_⟩
      have q : sqrt y ∈ Set.Icc 0 s := ⟨sqrt_nonneg _, by
        rw [← sqrt_sq hs.1.le]; exact sqrt_le_sqrt hy.2⟩
      have k := m.2 _ q
      rw [val r m.1, val _ q, sq_sqrt hy.1] at k
      exact k
    have e := NJ t ht _ s2 _ _ (conv a ma) (conv b mb)
    exact (sq_eq_sq₀ ma.1.1 mb.1.1).1 e
  have CC := LIMD.b_c G gd U
  intro t ht y hy Xle
  by_contra bad
  have big : 1 ≤ t * lam g g' y := not_lt.1 bad
  have t0 : 0 < t := by
    rcases ht.1.eq_or_lt with c | c
    swap; · exact c
    rw [← c, zero_mul] at big; linarith
  have lp : 0 < lam g g' y := by
    by_contra c
    have := mul_nonpos_of_nonneg_of_nonpos t0.le (not_lt.1 c)
    linarith
  have y0 : 0 < y := by
    rcases hy.1.eq_or_lt with c | c
    swap; · exact c
    have := d.pos 0 ⟨le_rfl, zero_le_one⟩
    rw [← c] at lp
    unfold lam at lp; linarith
  have y1 : y < 1 := by
    rcases hy.2.eq_or_lt with c | c
    swap; · exact c
    have p := d.pos 1 ⟨zero_le_one, le_rfl⟩
    have : 1 ≤ X g y t := by
      have := mul_nonneg t0.le p.le
      unfold X; rw [c]; nlinarith
    linarith
  have gy : PLAN.gc g y = g y := PLAN.gc_eq hy
  have two : -PLAN.gc g y - 2*y*g' y = 2 * lam g g' y := by rw [gy]; unfold lam; ring
  have ty : 2/(-PLAN.gc g y - 2*y*g' y) = 1/lam g g' y := by
    rw [two]; field_simp
  have le : 1/lam g g' y ≤ t := by rw [div_le_iff₀ lp]; linarith
  refine CC ⟨y, ⟨y0, y1⟩, by linarith, ?_, ?_⟩
  · rw [ty]; exact lt_of_le_of_lt (le.trans ht.2) sT
  · rw [ty, gy]
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt Xle x11)
    have p := (d.pos y hy).le
    have a : 0 ≤ g y * (1/lam g g' y)/2 := by
      have : 0 ≤ 1/lam g g' y := (div_pos one_pos lp).le
      positivity
    have b : g y * (1/lam g g' y)/2 ≤ t * g y/2 := by
      have := mul_le_mul_of_nonneg_left le p; linarith
    unfold X
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) y0.le

/-- p_N(t,x) = p_[xM](t) -/
noncomputable def pN (V W : ℕ → ℝ → ℝ) (M : ℕ) (t x : ℝ) : ℝ := pp V W ⌊x * M⌋₊ t

/-- the integral of a constant plus a step -/
lemma step_int {a B c S : ℝ} (c0 : 0 ≤ c) (cS : c ≤ S) (B0 : 0 ≤ B) :
    IntervalIntegrable (fun t : ℝ => a + if c < t then B else 0) volume 0 S ∧
    ∫ t in (0:ℝ)..S, (a + if c < t then B else 0) = a * S + B * (S - c) := by
  have mono : Monotone (fun t : ℝ => a + if c < t then B else 0) := fun s t st => by
    simp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans_le st) h2
    · linarith
    · exact le_rfl
  refine ⟨mono.intervalIntegrable, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (mono.intervalIntegrable (a := 0) (b := c))
    (mono.intervalIntegrable (a := c) (b := S))]
  have l : ∫ t in (0:ℝ)..c, (a + if c < t then B else 0) = ∫ t in (0:ℝ)..c, a := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le c0] at ht
    simp only [if_neg (not_lt.2 ht.2), add_zero]
  have r : ∫ t in c..S, (a + if c < t then B else 0) = ∫ t in c..S, a + B := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le cS] at ht
    simp only [if_pos ht.1]
  rw [l, r, intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  ring

/-- **Theorem 1 (a)**, for every beta >= 0 and g in C^1: no jump implies p_N -> z in L^1((0,T) x (0,1)).
(V M, W M) is any solution of the system (1) with M+1 players on [0,T]. -/
theorem theorem1a (d : Data g g') {β T : ℝ} (β0 : 0 ≤ β) (T0 : 0 < T) (NJ : NoJump g T)
    (V W : ℕ → ℕ → ℝ → ℝ) (sys : ∀ M, Sys β T g M (V M) (W M)) :
    Tendsto (fun M => ∫ t in (0:ℝ)..T, ∫ x in (0:ℝ)..1, |pN (V M) (W M) M t x - PLAN.zval g t x|)
      atTop (𝓝 0) := by
  have C := plan_cost d
  have g0 := g0_pos d
  rw [Metric.tendsto_nhds]
  intro e e0
  set B := 2 * g 0 with hB
  have B0 : 0 < B := by linarith
  set κ := min (min (T/2) (1/2)) (e/(4*(B*(1+T)))) with hκ
  have κ0 : 0 < κ := lt_min (lt_min (by linarith) (by norm_num)) (div_pos e0 (by positivity))
  have κT : κ ≤ T/2 := (min_le_left _ _).trans (min_le_left _ _)
  have κ1 : κ ≤ 1/2 := (min_le_left _ _).trans (min_le_right _ _)
  have κe : κ * (B*(1+T)) ≤ e/4 := by
    have := (le_div_iff₀ (show (0:ℝ) < 4*(B*(1+T)) by positivity)).1 (min_le_right _ _ : κ ≤ e/(4*(B*(1+T))))
    linarith
  set s0 := T - κ with hs0
  set x1 := 1 - κ with hx1
  set a := e/(4*T) with ha
  have a0 : 0 < a := div_pos e0 (by linarith)
  have s00 : 0 ≤ s0 := by linarith
  have x10 : 0 ≤ x1 := by linarith
  have x11 : x1 ≤ 1 := by linarith
  have R : Region g g' s0 x1 := region_of_noJump d NJ (by linarith) (by linarith)
  filter_upwards [lemma12i_p d β0 s00 x10 x11 R a0] with M h
  have sys0 : Sys β s0 g M (V M) (W M) := by
    have sub : Set.Icc 0 s0 ⊆ Set.Icc 0 T := Icc_subset_Icc le_rfl (by linarith)
    exact ⟨fun i hi t ht => ((sys M).Veq i hi t (sub ht)).mono sub,
      fun i hi t ht => ((sys M).Weq i hi t (sub ht)).mono sub, (sys M).V0, (sys M).W0⟩
  -- the crude bound, everywhere
  have crude : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc (0:ℝ) 1, |pN (V M) (W M) M t x - PLAN.zval g t x| ≤ B := by
    intro t ht x hx
    have iM : ⌊x * M⌋₊ ≤ M := by
      have a1 : ((⌊x * M⌋₊ : ℕ) : ℝ) ≤ x * M := Nat.floor_le (mul_nonneg hx.1 (Nat.cast_nonneg _))
      have : ((⌊x * M⌋₊ : ℕ) : ℝ) ≤ M := a1.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hx.2)
      exact_mod_cast this
    have p := p_bounds d β0 (sys M) le_rfl iM ht
    have up : pp (V M) (W M) ⌊x * M⌋₊ t ≤ g 0 := p.2.1.trans (div_le_self g0.le (by
      have := mul_nonneg g0.le ht.1; linarith))
    have z := PLAN.zval_bd C t x
    unfold pN
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos p.2.2]; linarith
  set F : ℝ → ℝ := fun t => ∫ x in (0:ℝ)..1, |pN (V M) (W M) M t x - PLAN.zval g t x| with hF
  have F0 : ∀ t, 0 ≤ F t := fun t => intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
  have good : ∀ t ∈ Set.Ioc 0 s0, F t ≤ a + B * κ := by
    intro t ht
    obtain ⟨int, val⟩ := step_int (a := a) (B := B) (c := x1) (S := 1) x10 x11 B0.le
    have k : ‖F t‖ ≤ ∫ x in (0:ℝ)..1, (a + if x1 < x then B else 0) := by
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Eventually.of_forall fun x hx => ?_) int
      rw [Real.norm_eq_abs, abs_abs]
      split_ifs with c
      · have := crude t ⟨ht.1.le, ht.2.trans (by linarith)⟩ x ⟨hx.1.le, hx.2⟩
        linarith
      · have xI : x ∈ Set.Icc 0 x1 := ⟨hx.1.le, not_lt.1 c⟩
        have := h (V M) (W M) sys0 t ⟨ht.1.le, ht.2⟩ x xI
        rw [P_eq_zval d R x11 ht.1 ht.2 xI] at this
        unfold pN; linarith
    rw [val, Real.norm_of_nonneg (F0 t)] at k
    have : (1:ℝ) - x1 = κ := by rw [hx1]; ring
    rw [this] at k; linarith
  have all : ∀ t ∈ Set.Ioc 0 T, F t ≤ B := by
    intro t ht
    have k : ‖F t‖ ≤ B * |1 - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
      rw [uIoc_of_le zero_le_one] at hx
      rw [Real.norm_eq_abs, abs_abs]
      exact crude t ⟨ht.1.le, ht.2⟩ x ⟨hx.1.le, hx.2⟩
    rw [Real.norm_of_nonneg (F0 t)] at k
    simpa using k
  obtain ⟨int, val⟩ := step_int (a := a + B * κ) (B := B) (c := s0) (S := T) s00 (by linarith) B0.le
  have k : ‖∫ t in (0:ℝ)..T, F t‖ ≤ ∫ t in (0:ℝ)..T, ((a + B * κ) + if s0 < t then B else 0) := by
    refine intervalIntegral.norm_integral_le_of_norm_le T0.le (Eventually.of_forall fun t ht => ?_) int
    rw [Real.norm_of_nonneg (F0 t)]
    split_ifs with c
    · have := all t ht
      have : 0 ≤ B * κ := by positivity
      linarith
    · have := good t ⟨ht.1, not_lt.1 c⟩
      linarith
  rw [val] at k
  have e1 : T - s0 = κ := by rw [hs0]; ring
  have e2 : a * T = e/4 := by rw [ha]; field_simp
  rw [e1] at k
  rw [dist_zero_right]
  refine lt_of_le_of_lt k ?_
  nlinarith

end L12

#print axioms L12.region_of_noJump
#print axioms L12.theorem1a
