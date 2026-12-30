/- PATH.lean: MAIN9, Theorem 3, the part about shares.  If for almost every (t,x) the FINAL share of players in S, in
the game with horizon t started from floor(N x) players in S, converges in probability to the planner's final share
y(t,x), then p_N -> z in L^1((0,T) x (0,1)).  With the non-convergence theorem this gives Theorem 3.
N = M+1 players; the number of players in S is the pure death chain with rate k p_{k-1}(t-s) at level k. -/
import FIN
import PLAN
import COUNT

set_option linter.all false
set_option maxHeartbeats 1000000

namespace PATH

open Set Real Finset Filter MeasureTheory COUNT
open scoped Topology

/-! ## 1. The chain and its backward equation -/

/-- the rate of the chain at level k in the game with horizon t, at elapsed time s -/
noncomputable def rate (T : ℝ) (V W : ℕ → ℝ → ℝ) (M : ℕ) (t : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  (k:ℝ) * FIN.ext T (FIN.pp V W (min (k-1) M)) (t - s)

/-- the same as a function of the time to go -/
noncomputable def cr (T : ℝ) (V W : ℕ → ℝ → ℝ) (M k : ℕ) (τ : ℝ) : ℝ :=
  (k:ℝ) * FIN.ext T (FIN.pp V W (min (k-1) M)) τ

/-- the backward function with final data f, horizon τ, start k -/
noncomputable def bk (c : ℕ → ℝ → ℝ) (f : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => f 0
  | k+1 => FIN.lsol (c (k+1)) (fun τ => c (k+1) τ * bk c f k τ) (f (k+1))

structure Bwd (c w : ℕ → ℝ → ℝ) : Prop where
  eq : ∀ k τ, HasDerivAt (w k) (c k τ * (w (k-1) τ - w k τ)) τ

section back
variable {c : ℕ → ℝ → ℝ} (cc : ∀ k, Continuous (c k)) (c0 : ∀ τ, c 0 τ = 0)
include cc c0

lemma bk_zero (f : ℕ → ℝ) (k : ℕ) : bk c f k 0 = f k := by
  cases k with
  | zero => rfl
  | succ k => exact FIN.lsol_zero _ _ _

lemma bk_cont (f : ℕ → ℝ) : ∀ k, Continuous (bk c f k)
  | 0 => continuous_const
  | k+1 => continuous_iff_continuousAt.2 fun τ =>
      (FIN.lsol_der (cc (k+1)) ((cc (k+1)).mul (bk_cont f k)) (f (k+1)) τ).continuousAt

lemma bk_bwd (f : ℕ → ℝ) : Bwd c (bk c f) := by
  refine ⟨fun k τ => ?_⟩
  cases k with
  | zero => rw [c0, zero_mul]; exact hasDerivAt_const _ _
  | succ k =>
    have d := FIN.lsol_der (cc (k+1)) ((cc (k+1)).mul (bk_cont cc c0 f k)) (f (k+1)) τ
    refine d.congr_deriv ?_
    show _ = c (k+1) τ * (bk c f (k+1-1) τ - bk c f (k+1) τ)
    rw [Nat.add_sub_cancel, mul_sub]
    rfl

end back

/-- nonnegativity: a solution which starts nonnegative stays nonnegative -/
lemma bwd_nonneg {c w : ℕ → ℝ → ℝ} (cc : ∀ k, Continuous (c k)) (c0 : ∀ τ, c 0 τ = 0) {S : ℝ}
    (cn : ∀ k, ∀ τ ∈ Icc 0 S, 0 ≤ c k τ) (h : Bwd c w) (i : ∀ k, 0 ≤ w k 0) :
    ∀ k, ∀ τ ∈ Icc 0 S, 0 ≤ w k τ := by
  intro k
  induction k with
  | zero =>
    refine FIN.nonneg_of (y' := fun _ => 0) (Q := fun _ => 0) (fun τ _ => ?_) (i 0) continuousOn_const
      fun τ _ _ => by simp
    have := h.eq 0 τ
    rw [c0, zero_mul] at this
    exact this.hasDerivWithinAt
  | succ k ih =>
    refine FIN.nonneg_of (Q := c (k+1)) (fun τ _ => (h.eq (k+1) τ).hasDerivWithinAt) (i (k+1))
      (cc (k+1)).continuousOn fun τ hτ _ => ?_
    rw [Nat.add_sub_cancel]
    have := mul_nonneg (cn (k+1) τ hτ) (ih τ hτ)
    linarith [mul_sub (c (k+1) τ) (w k τ) (w (k+1) τ)]

/-- monotonicity in the start -/
lemma bwd_mono {c w : ℕ → ℝ → ℝ} (cc : ∀ k, Continuous (c k)) (c0 : ∀ τ, c 0 τ = 0) {S : ℝ}
    (cn : ∀ k, ∀ τ ∈ Icc 0 S, 0 ≤ c k τ) (h : Bwd c w) (i : ∀ k, w k 0 ≤ w (k+1) 0) :
    ∀ k, ∀ τ ∈ Icc 0 S, w k τ ≤ w (k+1) τ := by
  have main : ∀ k, ∀ τ ∈ Icc 0 S, 0 ≤ w (k+1) τ - w k τ := by
    intro k
    induction k with
    | zero =>
      refine FIN.nonneg_of (Q := c 1) (fun τ _ => (h.eq 1 τ).sub (h.eq 0 τ) |>.hasDerivWithinAt)
        (sub_nonneg.2 (i 0)) (cc 1).continuousOn fun τ _ _ => ?_
      rw [c0, zero_mul, sub_zero]
      exact le_of_eq (by simp only [Nat.sub_self, zero_add]; ring)
    | succ k ih =>
      refine FIN.nonneg_of (Q := c (k+2)) (fun τ _ => (h.eq (k+2) τ).sub (h.eq (k+1) τ) |>.hasDerivWithinAt)
        (sub_nonneg.2 (i (k+1))) (cc (k+2)).continuousOn fun τ hτ _ => ?_
      have := mul_nonneg (cn (k+1) τ hτ) (ih τ hτ)
      have e1 : k+2-1 = k+1 := rfl
      have e2 : k+1-1 = k := rfl
      rw [e1, e2]
      linarith [mul_sub (c (k+1) τ) (w k τ) (w (k+1) τ), mul_sub (c (k+1) τ) (w (k+1) τ) (w k τ),
        mul_sub (c (k+2) τ) (w (k+1) τ) (w (k+2) τ)]
  intro k τ hτ
  linarith [main k τ hτ]

/-- duality: the law at elapsed s against the backward function with the remaining horizon -/
lemma dual {c w : ℕ → ℝ → ℝ} {K K0 : ℕ} {r L : ℕ → ℝ → ℝ} {t : ℝ} (t0 : 0 ≤ t) (h : Fwd K K0 r L t)
    (hw : Bwd c w) (r0 : ∀ s, r 0 s = 0) (rc : ∀ k s, r k s = c k (t - s)) (K0K : K0 ≤ K) :
    ∀ s ∈ Icc 0 t, ∑ k ∈ range (K+1), L k s * w k (t - s) = w K0 t := by
  intro s hs
  have d := chain_deriv h r0 (fun k s => w k (t - s)) (fun k s => -(c k (t-s) * (w (k-1) (t-s) - w k (t-s))))
    (fun k u _ => by
      have := (hw.eq k (t-u)).comp u ((hasDerivAt_id u).const_sub t)
      refine this.congr_deriv ?_
      ring)
  have z : ∀ u, (∑ k ∈ range (K+1), L k u * (-(c k (t-u) * (w (k-1) (t-u) - w k (t-u)))
      + r k u * (w (k-1) (t-u) - w k (t-u)))) = 0 := fun u =>
    sum_eq_zero fun k _ => by rw [rc]; ring
  simp only [z] at d
  have z0 : (0:ℝ) ∈ Icc 0 t := ⟨le_rfl, t0⟩
  have m1 := mono_of_deriv d (fun _ _ => le_rfl)
  have m2 := mono_of_deriv (fun u hu => (d u hu).neg) (fun _ _ => by norm_num)
  have e : ∑ k ∈ range (K+1), L k s * w k (t - s) = ∑ k ∈ range (K+1), L k 0 * w k (t - 0) :=
    le_antisymm (neg_le_neg_iff.1 (m2 z0 hs hs.1)) (m1 z0 hs hs.1)
  rw [e, sub_zero]
  rw [sum_eq_single K0]
  · rw [h.init K0 K0K, if_pos rfl, one_mul]
  · intro k hk ne
    rw [h.init k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), if_neg ne, zero_mul]
  · exact fun q => absurd (Finset.mem_range.2 (by omega)) q

/-! ## 2. The finite system on [0,T] -/

section game
variable {g g' : ℝ → ℝ} {β T : ℝ} {M : ℕ} {V W : ℕ → ℝ → ℝ}
variable (d : FIN.Data g g') (β0 : 0 ≤ β) (T0 : 0 ≤ T) (h : FIN.Sys β T g M V W)
include d β0 T0 h

lemma ext_cl (τ : ℝ) : max 0 (min τ T) ∈ Icc 0 T := ⟨le_max_left _ _, max_le T0 (min_le_right _ _)⟩

lemma pe_rng {i : ℕ} (iM : i ≤ M) (τ : ℝ) :
    0 ≤ FIN.ext T (FIN.pp V W i) τ ∧ FIN.ext T (FIN.pp V W i) τ ≤ g 0 := by
  have m := ext_cl d β0 T0 h τ
  have b := FIN.p_bounds d β0 h le_rfl iM m
  have g0 : 0 < g 0 := d.pos 0 ⟨le_rfl, zero_le_one⟩
  exact ⟨b.2.2.le, b.2.1.trans (FIN.Zt_le g0 m.1)⟩

lemma pe_cont {i : ℕ} (iM : i ≤ M) : Continuous (FIN.ext T (FIN.pp V W i)) :=
  FIN.ext_cont T0 (FIN.p_cont h iM)

lemma pe_anti {i j : ℕ} (ij : i ≤ j) (jM : j ≤ M) (τ : ℝ) :
    FIN.ext T (FIN.pp V W j) τ ≤ FIN.ext T (FIN.pp V W i) τ := by
  have m := ext_cl d β0 T0 h τ
  have G := FIN.signs d β0 h le_rfl
  have : AntitoneOn (fun n => FIN.pp V W n (max 0 (min τ T))) (Set.Icc 0 M) := by
    refine antitoneOn_of_succ_le Set.ordConnected_Icc fun a _ _ ha => ?_
    have := ((G (a+1) ha.2 _ m).2 (by omega)).1
    simpa using this
  exact this ⟨Nat.zero_le _, ij.trans jM⟩ ⟨Nat.zero_le _, jM⟩ ij

lemma cr_cont (k : ℕ) : Continuous (cr T V W M k) :=
  continuous_const.mul (pe_cont d β0 T0 h (min_le_right _ _))

omit d β0 T0 h in
lemma cr_zero (τ : ℝ) : cr T V W M 0 τ = 0 := by simp [cr]

lemma cr_nn (k : ℕ) (τ : ℝ) : 0 ≤ cr T V W M k τ :=
  mul_nonneg (Nat.cast_nonneg _) (pe_rng d β0 T0 h (min_le_right _ _) τ).1

omit d β0 T0 h in
lemma rate_cr (t : ℝ) (k : ℕ) (s : ℝ) : rate T V W M t k s = cr T V W M k (t - s) := rfl

lemma rate_cont (t : ℝ) (k : ℕ) : Continuous (rate T V W M t k) :=
  (cr_cont d β0 T0 h k).comp (continuous_const.sub continuous_id)

omit d β0 T0 h in
lemma rate_zero (t s : ℝ) : rate T V W M t 0 s = 0 := by simp [rate]

end game

/-! ## 3. The planner -/

section planner
variable {g : ℝ → ℝ} (C : PLAN.Cost g)
include C

/-- the planner's path: share at remaining time τ with end value y -/
noncomputable def Xp (g : ℝ → ℝ) (y τ : ℝ) : ℝ := y * (1 + τ * g y/2)^2

omit C in
lemma Xp_eq (g : ℝ → ℝ) (y τ : ℝ) : Xp g y τ = y * (1 + τ * g y/2)^2 := rfl

lemma path_facts {t x : ℝ} (t0 : 0 < t) (x0 : 0 < x) (x1 : x < 1) :
    0 < PLAN.ymin g t x ∧ PLAN.ymin g t x < x ∧ x = Xp g (PLAN.ymin g t x) t ∧
    0 < g (PLAN.ymin g t x) ∧ g (PLAN.ymin g t x) ≤ g 0 ∧
    PLAN.zval g t x = g (PLAN.ymin g t x)/(1 + t * g (PLAN.ymin g t x)/2) := by
  have m := PLAN.isMin_ymin C t0 x0.le x1.le
  obtain ⟨a, b, e⟩ := PLAN.isMin_char C t0 x0 x1.le m
  have I : PLAN.ymin g t x ∈ Icc (0:ℝ) 1 := ⟨a.le, b.le.trans x1.le⟩
  have p := PLAN.gc_pos C (PLAN.ymin g t x)
  have q := PLAN.gc_le C (PLAN.ymin g t x)
  rw [PLAN.gc_eq I] at p q
  exact ⟨a, b, e, p, q, PLAN.zval_eq C t0 x0 x1.le⟩

/-- the drop of the path over the elapsed time s -/
lemma drop {t x s : ℝ} (t0 : 0 < t) (x0 : 0 < x) (x1 : x < 1) (s0 : 0 ≤ s) (st : s ≤ t) :
    x - Xp g (PLAN.ymin g t x) (t - s)
      = s * (x * PLAN.zval g t x) - PLAN.ymin g t x * (g (PLAN.ymin g t x))^2 * s^2/4 ∧
    0 ≤ x - Xp g (PLAN.ymin g t x) (t - s) ∧ x - Xp g (PLAN.ymin g t x) (t - s) ≤ s * g 0 ∧
    x * PLAN.zval g t x ≤ g 0 ∧ 0 ≤ x * PLAN.zval g t x := by
  obtain ⟨a, b, e, p, q, z⟩ := path_facts C t0 x0 x1
  set y := PLAN.ymin g t x with hy
  set v := g y with hv
  have d : (0:ℝ) < 1 + t * v/2 := by have := mul_pos t0 p; linarith
  have xz : x * PLAN.zval g t x = y * v * (1 + t * v/2) := by
    have d' : (2:ℝ) + t * v ≠ 0 := by have := mul_pos t0 p; linarith
    rw [z]
    conv_lhs => arg 1; rw [e, Xp_eq, ← hv]
    field_simp
  have E : x - Xp g y (t - s) = s * (x * PLAN.zval g t x) - y * v^2 * s^2/4 := by
    rw [xz]
    conv_lhs => arg 1; rw [e]
    simp only [Xp_eq, ← hv]; ring
  have zp : 0 ≤ x * PLAN.zval g t x := by
    rw [xz]; exact mul_nonneg (mul_nonneg a.le p.le) d.le
  have zv : x * PLAN.zval g t x ≤ v := by
    have h1 : PLAN.zval g t x ≤ v := by
      rw [z, div_le_iff₀ d]
      have := mul_nonneg p.le (mul_nonneg t0.le p.le)
      nlinarith
    have h0 : 0 ≤ PLAN.zval g t x := by rw [z]; exact div_nonneg p.le d.le
    have := mul_le_mul x1.le h1 h0 zero_le_one
    linarith
  refine ⟨E, ?_, ?_, zv.trans q, zp⟩
  · have mono : Xp g y (t - s) ≤ Xp g y t := by
      unfold Xp
      rw [← hv]
      have h0 : 0 ≤ (t - s) * v := mul_nonneg (by linarith) p.le
      have h1 : (t - s) * v ≤ t * v := mul_le_mul_of_nonneg_right (by linarith) p.le
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) a.le
    linarith
  · rw [E]
    have h1 := mul_le_mul_of_nonneg_left (zv.trans q) s0
    have h2 : 0 ≤ y * v^2 * s^2/4 := by have := a.le; positivity
    linarith

/-- the end value of the path is the minimiser seen from any intermediate point -/
lemma restart {t x τ : ℝ} (τ0 : 0 < τ) (τt : τ < t) (x0 : 0 < x) (x1 : x < 1) :
    0 < Xp g (PLAN.ymin g t x) τ ∧ Xp g (PLAN.ymin g t x) τ < x ∧
    PLAN.ymin g τ (Xp g (PLAN.ymin g t x) τ) = PLAN.ymin g t x := by
  have t0 := τ0.trans τt
  obtain ⟨a, b, e, p, q, z⟩ := path_facts C t0 x0 x1
  set y := PLAN.ymin g t x with hy
  have h0 : 0 ≤ τ * g y := mul_nonneg τ0.le p.le
  have X0 : 0 < Xp g y τ := mul_pos a (pow_pos (by linarith) 2)
  have Xlt : Xp g y τ < x := by
    conv_rhs => rw [e]
    have h1 : τ * g y < t * g y := mul_lt_mul_of_pos_right τt p
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero) a
  refine ⟨X0, Xlt, ?_⟩
  exact PLAN.lemma6y C τ0 τt x0 x1.le (PLAN.isMin_ymin C t0 x0.le x1.le)
    (PLAN.isMin_ymin C τ0 X0.le (Xlt.trans x1).le)

lemma ymin_lt {τ a b : ℝ} (τ0 : 0 < τ) (a0 : 0 < a) (ab : a < b) (b1 : b ≤ 1) :
    PLAN.ymin g τ a < PLAN.ymin g τ b :=
  PLAN.order C τ0 a0 ab b1 (PLAN.isMin_ymin C τ0 a0.le (ab.le.trans b1)) (PLAN.isMin_ymin C τ0 (a0.trans ab).le b1)

/-- for every t > 0 the minimiser is unique at all but countably many x -/
lemma countable_two {t : ℝ} (t0 : 0 < t) :
    {x | x ∈ Ioo (0:ℝ) 1 ∧ PLAN.ymin g t x ≠ PLAN.ymax g t x}.Countable := by
  set A := {x | x ∈ Ioo (0:ℝ) 1 ∧ PLAN.ymin g t x ≠ PLAN.ymax g t x} with hA
  have le : ∀ x ∈ A, PLAN.ymin g t x ≤ PLAN.ymax g t x := fun x hx =>
    (PLAN.isMin_range C t0 hx.1.1.le hx.1.2.le (PLAN.isMin_ymin C t0 hx.1.1.le hx.1.2.le)).2
  have lt : ∀ x ∈ A, PLAN.ymin g t x < PLAN.ymax g t x := fun x hx => lt_of_le_of_ne (le x hx) hx.2
  have key : ∀ a ∈ A, ∀ b ∈ A, a < b → PLAN.ymax g t a < PLAN.ymin g t b := fun a ha b hb ab =>
    PLAN.order C t0 ha.1.1 ab hb.1.2.le (PLAN.isMin_ymax C t0 ha.1.1.le ha.1.2.le)
      (PLAN.isMin_ymin C t0 hb.1.1.le hb.1.2.le)
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun x => Ioo (PLAN.ymin g t x) (PLAN.ymax g t x))
    (a := A) ?_ (fun _ _ => isOpen_Ioo) (fun x hx => nonempty_Ioo.2 (lt x hx))
  intro a ha b hb ne
  rw [Function.onFun, Set.disjoint_left]
  intro u hu hv
  rcases lt_or_gt_of_ne ne with h | h
  · have := key a ha b hb h
    exact absurd (hu.2.trans (this.trans hv.1)) (lt_irrefl u)
  · have := key b hb a ha h
    exact absurd (hv.2.trans (this.trans hu.1)) (lt_irrefl u)

/-- z is continuous where the minimiser is unique -/
lemma zval_cont {t x : ℝ} (t0 : 0 < t) (x0 : 0 < x) (x1 : x < 1) (u : PLAN.ymin g t x = PLAN.ymax g t x) :
    ContinuousAt (fun q : ℝ × ℝ => PLAN.zval g q.1 q.2) (t, x) := by
  set S := sqrt x with hS
  have uq : PLAN.rmin g t S = PLAN.rmax g t S := by
    have a := (PLAN.rmin_mn C t0 S).1.1
    have b := (PLAN.rmax_mn C t0 S).1.1
    unfold PLAN.ymin PLAN.ymax at u
    rw [← hS] at u
    exact (pow_left_inj₀ a b two_ne_zero).1 u
  have sxS : PLAN.sx x = S := PLAN.sx_of ⟨x0.le, x1.le⟩
  have pos : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, x), 0 < q.1 :=
    (continuous_fst.tendsto (t, x)).eventually_const_lt t0
  have sq : Tendsto (fun q : ℝ × ℝ => PLAN.sx q.2) (𝓝 (t, x)) (𝓝 S) := by
    rw [← sxS]; exact (PLAN.sx_cont.comp continuous_snd).tendsto (t, x)
  have r : Tendsto (fun q : ℝ × ℝ => PLAN.rmin g q.1 (PLAN.sx q.2)) (𝓝 (t, x)) (𝓝 (PLAN.rmin g t S)) := by
    refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt (s := Icc (0:ℝ) 1) ?_ fun r _ hr => ?_
    · filter_upwards [pos] with q hq using (PLAN.rmin_mn C hq _).1
    obtain ⟨U, Ul, hU⟩ := mapClusterPt_iff_ultrafilter.1 hr
    have m : PLAN.Mn g t S r := PLAN.mn_closed C t0 (T := fun q : ℝ × ℝ => q.1) (l := (U : Filter (ℝ × ℝ)))
      ((continuous_fst.tendsto (t, x)).mono_left Ul) (sq.mono_left Ul) hU
      (by filter_upwards [Ul pos] with q hq using PLAN.rmin_mn C hq _)
    exact le_antisymm ((PLAN.le_rmax C t0 m).trans_eq uq.symm) (PLAN.rmin_le C t0 m)
  have G : Tendsto (fun q : ℝ × ℝ => PLAN.gc g ((PLAN.rmin g q.1 (PLAN.sx q.2))^2)) (𝓝 (t, x))
      (𝓝 (PLAN.gc g ((PLAN.rmin g t S)^2))) := ((PLAN.gc_cont C).tendsto _).comp (r.pow 2)
  have d : (1 + t * PLAN.gc g ((PLAN.rmin g t S)^2)/2) ≠ 0 := by
    have := mul_pos t0 (PLAN.gc_pos C ((PLAN.rmin g t S)^2)); positivity
  have F := G.div ((((continuous_fst.tendsto (t, x)).mul G).div_const 2).const_add 1) d
  have v : PLAN.zval g t x = PLAN.gc g ((PLAN.rmin g t S)^2)/(1 + t * PLAN.gc g ((PLAN.rmin g t S)^2)/2) := by
    unfold PLAN.zval PLAN.Pv; rw [if_pos t0, sxS]
  show Tendsto _ _ (𝓝 (PLAN.zval g t x))
  rw [v]
  refine F.congr' ?_
  filter_upwards [pos] with q hq
  unfold PLAN.zval PLAN.Pv; rw [if_pos hq]; rfl

end planner

/-! ## 4. Limits -/

/-- eventually F_n <= G + eps a.e. gives the same for the integrals -/
lemma int_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {F : ℕ → α → ℝ} {G : α → ℝ}
    {B : ℝ} (Fm : ∀ n, AEStronglyMeasurable (F n) μ) (Fb : ∀ᶠ n in atTop, ∀ᵐ a ∂μ, |F n a| ≤ B)
    (Fi : ∀ᶠ n in atTop, Integrable (F n) μ) (Gi : Integrable G μ) (Gb : ∀ᵐ a ∂μ, |G a| ≤ B)
    (h : ∀ᵐ a ∂μ, ∀ ε > 0, ∀ᶠ n in atTop, F n a ≤ G a + ε) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∫ a, F n a ∂μ ≤ (∫ a, G a ∂μ) + ε := by
  intro ε ε0
  have lim : Tendsto (fun n => ∫ a, max (F n a - G a) 0 ∂μ) atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
      (F := fun n a => max (F n a - G a) 0) (f := fun _ => (0:ℝ)) (fun _ => B + B)
      (Eventually.of_forall fun n => ((Fm n).sub Gi.aestronglyMeasurable).sup aestronglyMeasurable_const)
      (by
        filter_upwards [Fb] with n hn
        filter_upwards [hn, Gb] with a ha hb
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        have h1 := abs_le.1 ha
        have h2 := abs_le.1 hb
        exact max_le (by linarith [h1.2, h2.1]) (by linarith [(abs_nonneg _).trans ha]))
      (integrable_const _)
      (by
        filter_upwards [h] with a ha
        refine Metric.tendsto_nhds.2 fun δ δ0 => ?_
        filter_upwards [ha (δ/2) (half_pos δ0)] with n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ _)]
        exact max_lt (by linarith) δ0)
    rwa [integral_zero] at this
  filter_upwards [lim.eventually_le_const ε0, Fi] with n hn hi
  have i : Integrable (fun a => max (F n a - G a) 0) μ := (hi.sub Gi).pos_part
  have := integral_mono hi (Gi.add i) fun a => by
    simp only [Pi.add_apply]
    have := le_max_left (F n a - G a) 0
    linarith
  rw [integral_add' Gi i] at this
  linarith

/-! ## 5. The theorem -/

section main
variable {g g' : ℝ → ℝ} {β T : ℝ} {M : ℕ → ℕ} {V W : ℕ → ℕ → ℝ → ℝ}

/-- p_N(t,x) = p_i(t) with i = floor(x M); N = M+1 -/
noncomputable def pN (T : ℝ) (M : ℕ → ℕ) (V W : ℕ → ℕ → ℝ → ℝ) (n : ℕ) (t x : ℝ) : ℝ :=
  FIN.ext T (FIN.pp (V n) (W n) (min ⌊x * M n⌋₊ (M n))) t

/-- the FINAL share, in the game with horizon t started from floor(N x) players in S, converges in probability to the
planner's final share -/
def Final (g : ℝ → ℝ) (T : ℝ) (M : ℕ → ℕ) (V W : ℕ → ℕ → ℝ → ℝ) (t x : ℝ) : Prop :=
  ∀ L : ℕ → ℕ → ℝ → ℝ,
    (∀ n, Fwd (M n + 1) ⌊x * (M n + 1)⌋₊ (rate T (V n) (W n) (M n) t) (L n) t) →
    ∀ ε > 0, Tendsto (fun n => ∑ k ∈ range (M n + 2),
      if ε < |(k:ℝ)/(M n + 1) - PLAN.ymin g t x| then L n k t else 0) atTop (𝓝 0)

variable (d : FIN.Data g g') (β0 : 0 ≤ β) (T0 : 0 < T) (sys : ∀ n, FIN.Sys β T g (M n) (V n) (W n))
  (Mlim : Tendsto M atTop atTop)
include d β0 T0 sys

omit T0 in
lemma cost : PLAN.Cost g :=
  ⟨fun y hy => (d.der y hy).continuousWithinAt, d.anti, d.pos 1 ⟨zero_le_one, le_rfl⟩⟩

lemma start {x : ℝ} (x1 : x < 1) (x0 : 0 ≤ x) (n : ℕ) : ⌊x * (M n + 1)⌋₊ ≤ M n + 1 := by
  refine Nat.floor_le_of_le ?_
  have := mul_le_mul_of_nonneg_right x1.le (by positivity : (0:ℝ) ≤ (M n:ℝ) + 1)
  push_cast; linarith

/-- the law of the count exists -/
lemma law (t x : ℝ) : ∃ L : ℕ → ℕ → ℝ → ℝ,
    ∀ n, Fwd (M n + 1) ⌊x * (M n + 1)⌋₊ (rate T (V n) (W n) (M n) t) (L n) t := by
  have : ∀ n, ∃ L, Fwd (M n + 1) ⌊x * (M n + 1)⌋₊ (rate T (V n) (W n) (M n) t) L t := fun n =>
    chain_exists (rate_cont d β0 T0.le (sys n) t) (rate_zero t)
  choose L hL using this
  exact ⟨L, hL⟩

/-- backward functions -/
noncomputable def bw (T : ℝ) (M : ℕ → ℕ) (V W : ℕ → ℕ → ℝ → ℝ) (n : ℕ) (f : ℕ → ℝ) : ℕ → ℝ → ℝ :=
  bk (cr T (V n) (W n) (M n)) f

lemma bw_bwd (n : ℕ) (f : ℕ → ℝ) : Bwd (cr T (V n) (W n) (M n)) (bw T M V W n f) :=
  bk_bwd (cr_cont d β0 T0.le (sys n)) cr_zero f

lemma bw_zero (n : ℕ) (f : ℕ → ℝ) (k : ℕ) : bw T M V W n f k 0 = f k :=
  bk_zero (cr_cont d β0 T0.le (sys n)) cr_zero f k

include Mlim in
/-- E |final share - y| -> 0, as a statement on the backward function -/
lemma bw_abs {t x : ℝ} (t0 : 0 < t) (x0 : 0 < x) (x1 : x < 1) (F : Final g T M V W t x) :
    Tendsto (fun n => bw T M V W n (fun k => |(k:ℝ)/(M n + 1) - PLAN.ymin g t x|) ⌊x * (M n + 1)⌋₊ t)
      atTop (𝓝 0) := by
  have C := cost d β0 sys
  obtain ⟨L, hL⟩ := law d β0 T0 sys t x
  have P := F L hL
  obtain ⟨a, b, _⟩ := path_facts C t0 x0 x1
  set y := PLAN.ymin g t x with hy
  have y1 : y ≤ 1 := (b.trans x1).le
  have K0 : ∀ n, ⌊x * (M n + 1)⌋₊ ≤ M n + 1 := start d β0 T0 sys x1 x0.le
  have val : ∀ n, bw T M V W n (fun k => |(k:ℝ)/(M n + 1) - y|) ⌊x * (M n + 1)⌋₊ t
      = ∑ k ∈ range (M n + 2), L n k t * |(k:ℝ)/(M n + 1) - y| := by
    intro n
    have := dual t0.le (hL n) (bw_bwd d β0 T0 sys n (fun k => |(k:ℝ)/(M n + 1) - y|)) (rate_zero t)
      (rate_cr t) (K0 n) t ⟨t0.le, le_rfl⟩
    rw [← this]
    exact sum_congr rfl fun k _ => by rw [sub_self, bw_zero d β0 T0 sys]
  have nn : ∀ n k, 0 ≤ L n k t := fun n k =>
    chain_nonneg (hL n) (rate_cont d β0 T0.le (sys n) t)
      (fun k s _ => cr_nn d β0 T0.le (sys n) k (t - s)) k t ⟨t0.le, le_rfl⟩
  have mass : ∀ n, ∑ k ∈ range (M n + 2), L n k t = 1 := fun n =>
    chain_mass (hL n) (rate_zero t) (K0 n) t ⟨t0.le, le_rfl⟩
  simp only [val]
  refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
  filter_upwards [(P (ε/2) (half_pos ε0)).eventually_lt_const (half_pos ε0)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sum_nonneg fun k _ => mul_nonneg (nn n k) (abs_nonneg _))]
  have le : ∑ k ∈ range (M n + 2), L n k t * |(k:ℝ)/(M n + 1) - y|
      ≤ ∑ k ∈ range (M n + 2), ((ε/2) * L n k t + if ε/2 < |(k:ℝ)/(M n + 1) - y| then L n k t else 0) := by
    refine sum_le_sum fun k hk => ?_
    have kN : (k:ℝ) ≤ M n + 1 := by
      have := Finset.mem_range.1 hk
      exact_mod_cast (show k ≤ M n + 1 by omega)
    have r1 : (k:ℝ)/(M n + 1) ≤ 1 := div_le_one_of_le₀ kN (by positivity)
    have r0 : 0 ≤ (k:ℝ)/(M n + 1) := by positivity
    split_ifs with c
    · have : |(k:ℝ)/(M n + 1) - y| ≤ 1 := abs_le.2 ⟨by linarith, by linarith [a]⟩
      have := mul_le_mul_of_nonneg_left this (nn n k)
      have := mul_nonneg (half_pos ε0).le (nn n k)
      linarith
    · have := mul_le_mul_of_nonneg_left (not_lt.1 c) (nn n k)
      linarith
  rw [sum_add_distrib, ← mul_sum, mass, mul_one] at le
  linarith

include Mlim in
/-- **paths from the final share**: at elapsed time s the share is close to the planner's path -/
lemma conc {t x s : ℝ} (s0 : 0 < s) (st : s < t) (tT : t ≤ T) (x0 : 0 < x) (x1 : x < 1)
    (F : Final g T M V W t x) (F' : ∀ᵐ a ∂volume.restrict (Ioo (0:ℝ) 1), Final g T M V W (t - s) a)
    (L : ℕ → ℕ → ℝ → ℝ) (hL : ∀ n, Fwd (M n + 1) ⌊x * (M n + 1)⌋₊ (rate T (V n) (W n) (M n) t) (L n) t)
    {δ : ℝ} (δ0 : 0 < δ) :
    Tendsto (fun n => ∑ k ∈ range (M n + 2),
      if δ < |(k:ℝ)/(M n + 1) - Xp g (PLAN.ymin g t x) (t - s)| then L n k s else 0) atTop (𝓝 0) := by
  have C := cost d β0 sys
  have t0 : 0 < t := s0.trans st
  set τ := t - s with hτ
  have τ0 : 0 < τ := sub_pos.2 st
  have τt : τ < t := by linarith
  have τT : τ ≤ T := by linarith
  obtain ⟨X0, Xx, Xy⟩ := restart C τ0 τt x0 x1
  set y := PLAN.ymin g t x with hy
  set X := Xp g y τ with hX
  have X1 : X < 1 := Xx.trans x1
  set e := min (δ/2) (min (X/2) ((1-X)/2)) with he
  have e0 : 0 < e := lt_min (half_pos δ0) (lt_min (by linarith) (by linarith))
  have e1 : e ≤ δ/2 := min_le_left _ _
  have e2 : e ≤ X/2 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : e ≤ (1-X)/2 := (min_le_right _ _).trans (min_le_right _ _)
  have pick : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ u ∈ Ioo a b, Final g T M V W τ u := by
    intro a b a0 ab b1
    by_contra c
    push Not at c
    have sub : Ioo a b ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo a0 b1
    have h := ae_restrict_of_ae_restrict_of_subset sub F'
    have : ∀ᵐ u ∂volume.restrict (Ioo a b), False := by
      filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with u hu mu using c u mu hu
    rw [eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero, Real.volume_Ioo,
      ENNReal.ofReal_eq_zero] at this
    linarith
  obtain ⟨a, ⟨a1, a2⟩, Fa⟩ := pick (X + e) (X + 2*e) (by linarith) (by linarith) (by linarith)
  obtain ⟨b, ⟨b1, b2⟩, Fb⟩ := pick (X - 2*e) (X - e) (by linarith) (by linarith) (by linarith)
  have a0 : 0 < a := by linarith
  have a11 : a < 1 := by linarith
  have b0 : 0 < b := by linarith
  have b11 : b < 1 := by linarith
  have ya : y < PLAN.ymin g τ a := by rw [← Xy]; exact ymin_lt C τ0 X0 (by linarith) a11.le
  have yb : PLAN.ymin g τ b < y := by rw [← Xy]; exact ymin_lt C τ0 b0 (by linarith) X1.le
  set ya' := PLAN.ymin g τ a with hya
  set yb' := PLAN.ymin g τ b with hyb
  set sh : ℕ → ℕ → ℝ := fun n k => (k:ℝ)/(M n + 1) with hsh
  set Φ : ℕ → ℕ → ℝ → ℝ := fun n => bw T M V W n (sh n) with hΦ
  set B : ℕ → ℕ → ℝ → ℝ := fun n => bw T M V W n (fun k => |sh n k - y|) with hB
  have Φb : ∀ n, Bwd (cr T (V n) (W n) (M n)) (Φ n) := fun n => bw_bwd d β0 T0 sys n _
  have Bb : ∀ n, Bwd (cr T (V n) (W n) (M n)) (B n) := fun n => bw_bwd d β0 T0 sys n _
  have ccn : ∀ n k, ∀ u ∈ Icc 0 T, 0 ≤ cr T (V n) (W n) (M n) k u := fun n k u _ => cr_nn d β0 T0.le (sys n) k u
  have τI : τ ∈ Icc 0 T := ⟨τ0.le, τT⟩
  -- |Phi - y| <= B
  have cmp : ∀ n k, |Φ n k τ - y| ≤ B n k τ := by
    intro n k
    have w1 : Bwd (cr T (V n) (W n) (M n)) (fun k u => B n k u - (Φ n k u - y)) := ⟨fun k u =>
      (((Bb n).eq k u).sub (((Φb n).eq k u).sub_const y)).congr_deriv (by ring)⟩
    have w2 : Bwd (cr T (V n) (W n) (M n)) (fun k u => B n k u + (Φ n k u - y)) := ⟨fun k u =>
      (((Bb n).eq k u).add (((Φb n).eq k u).sub_const y)).congr_deriv (by ring)⟩
    have i1 := bwd_nonneg (cr_cont d β0 T0.le (sys n)) cr_zero (ccn n) w1 (fun k => by
      simp only [hB, hΦ, bw_zero d β0 T0 sys]; exact sub_nonneg.2 (le_abs_self _)) k τ τI
    have i2 := bwd_nonneg (cr_cont d β0 T0.le (sys n)) cr_zero (ccn n) w2 (fun k => by
      simp only [hB, hΦ, bw_zero d β0 T0 sys]; linarith [neg_le_abs (sh n k - y)]) k τ τI
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have mono : ∀ n, Monotone fun k => Φ n k τ := fun n => by
    refine monotone_nat_of_le_succ fun k => ?_
    refine bwd_mono (cr_cont d β0 T0.le (sys n)) cr_zero (ccn n) (Φb n) (fun k => ?_) k τ τI
    simp only [hΦ, bw_zero d β0 T0 sys, hsh]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity)
  have K0 : ∀ n, ⌊x * (M n + 1)⌋₊ ≤ M n + 1 := start d β0 T0 sys x1 x0.le
  have sI : s ∈ Icc 0 t := ⟨s0.le, st.le⟩
  have nn : ∀ n k, 0 ≤ L n k s := fun n k =>
    chain_nonneg (hL n) (rate_cont d β0 T0.le (sys n) t) (fun k s _ => cr_nn d β0 T0.le (sys n) k (t - s)) k s sI
  have tot : Tendsto (fun n => ∑ k ∈ range (M n + 2), L n k s * B n k τ) atTop (𝓝 0) := by
    have := bw_abs d β0 T0 sys Mlim t0 x0 x1 F
    refine this.congr fun n => ?_
    exact (dual t0.le (hL n) (Bb n) (rate_zero t) (rate_cr t) (K0 n) s sI).symm
  -- the values at the two good points
  have near : ∀ u ∈ Ioo (0:ℝ) 1, Final g T M V W τ u →
      Tendsto (fun n => Φ n ⌊u * (M n + 1)⌋₊ τ) atTop (𝓝 (PLAN.ymin g τ u)) := by
    intro u hu Fu
    set z := PLAN.ymin g τ u with hz
    have h0 := bw_abs d β0 T0 sys Mlim τ0 hu.1 hu.2 Fu
    rw [← hz] at h0
    have le : ∀ n, |Φ n ⌊u * (M n + 1)⌋₊ τ - z| ≤ bw T M V W n (fun k => |sh n k - z|) ⌊u * (M n + 1)⌋₊ τ := by
      intro n
      set B' := bw T M V W n (fun k => |sh n k - z|) with hB'
      have Bb' : Bwd (cr T (V n) (W n) (M n)) B' := bw_bwd d β0 T0 sys n _
      have w1 : Bwd (cr T (V n) (W n) (M n)) (fun k w => B' k w - (Φ n k w - z)) := ⟨fun k w =>
        ((Bb'.eq k w).sub (((Φb n).eq k w).sub_const z)).congr_deriv (by ring)⟩
      have w2 : Bwd (cr T (V n) (W n) (M n)) (fun k w => B' k w + (Φ n k w - z)) := ⟨fun k w =>
        ((Bb'.eq k w).add (((Φb n).eq k w).sub_const z)).congr_deriv (by ring)⟩
      have i1 := bwd_nonneg (cr_cont d β0 T0.le (sys n)) cr_zero (ccn n) w1 (fun k => by
        simp only [hB', hΦ, bw_zero d β0 T0 sys]; exact sub_nonneg.2 (le_abs_self _)) ⌊u * (M n + 1)⌋₊ τ τI
      have i2 := bwd_nonneg (cr_cont d β0 T0.le (sys n)) cr_zero (ccn n) w2 (fun k => by
        simp only [hB', hΦ, bw_zero d β0 T0 sys]; linarith [neg_le_abs (sh n k - z)]) ⌊u * (M n + 1)⌋₊ τ τI
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have := squeeze_zero (fun n => abs_nonneg _) le h0
    exact tendsto_iff_norm_sub_tendsto_zero.2 this
  have na := near a ⟨a0, a11⟩ Fa
  have nb := near b ⟨b0, b11⟩ Fb
  rw [← hya] at na
  rw [← hyb] at nb
  set κ := min (ya' - y) (y - yb')/2 with hκ
  have κ0 : 0 < κ := by
    have := lt_min (sub_pos.2 ya) (sub_pos.2 yb); positivity
  have κ1 : κ ≤ (ya' - y)/2 := by
    have := min_le_left (ya' - y) (y - yb'); rw [hκ]; linarith
  have κ2 : κ ≤ (y - yb')/2 := by
    have := min_le_right (ya' - y) (y - yb'); rw [hκ]; linarith
  have ev : ∀ᶠ n in atTop, ∑ k ∈ range (M n + 2), (if δ < |sh n k - X| then L n k s else 0)
      ≤ (∑ k ∈ range (M n + 2), L n k s * B n k τ)/κ := by
    filter_upwards [na.eventually_const_lt (show y + κ < ya' by linarith),
      nb.eventually_lt_const (show yb' < y - κ by linarith)] with n h1 h2
    rw [le_div_iff₀ κ0, sum_mul]
    refine sum_le_sum fun k _ => ?_
    have Bnn : 0 ≤ B n k τ := (abs_nonneg _).trans (cmp n k)
    split_ifs with c
    swap
    · rw [zero_mul]; exact mul_nonneg (nn n k) Bnn
    refine mul_le_mul_of_nonneg_left ?_ (nn n k)
    have N0 : (0:ℝ) < (M n:ℝ) + 1 := by positivity
    rcases lt_abs.1 c with up | dn
    · have ka : ⌊a * (M n + 1)⌋₊ ≤ k := by
        refine Nat.floor_le_of_le ?_
        have : a ≤ sh n k := by linarith
        rwa [hsh, le_div_iff₀ N0] at this
      have m : Φ n ⌊a * (M n + 1)⌋₊ τ ≤ Φ n k τ := mono n ka
      have := (le_abs_self _).trans (cmp n k)
      linarith
    · have kb : k ≤ ⌊b * (M n + 1)⌋₊ := by
        refine Nat.le_floor ?_
        have : sh n k ≤ b := by linarith
        rwa [hsh, div_le_iff₀ N0] at this
      have m : Φ n k τ ≤ Φ n ⌊b * (M n + 1)⌋₊ τ := mono n kb
      have := (neg_le_abs _).trans (cmp n k)
      linarith
  have z := tot.div_const κ
  rw [zero_div] at z
  exact squeeze_zero' (Eventually.of_forall fun n => sum_nonneg fun k _ => by
    split_ifs
    exacts [nn n k, le_rfl]) ev z

/-! ### time regularity -/

omit Mlim T0 in
/-- sum over i < M of |p_i'| <= C M -/
lemma sum_der (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∑ i ∈ range (M n), |-(FIN.pp (V n) (W n) i t)^2/2
        + (i:ℝ) * FIN.pp (V n) (W n) i t * (W n (i-1) t - W n i t)
        - (i:ℝ) * FIN.pp (V n) (W n) (i-1) t * (V n (i-1) t - V n i t)|
      ≤ (g 0 * g 0/2 + g 0 * (g 0 + β * g 0)) * M n := by
  have g0 : 0 < g 0 := d.pos 0 ⟨le_rfl, zero_le_one⟩
  have βg : 0 ≤ β * g 0 := mul_nonneg β0 g0.le
  set p := fun i => FIN.pp (V n) (W n) i t with hp
  have pr : ∀ i ≤ M n, 0 ≤ p i ∧ p i ≤ g 0 := fun i iM => by
    have b := FIN.p_bounds d β0 (sys n) le_rfl iM ht
    exact ⟨b.2.2.le, b.2.1.trans (FIN.Zt_le g0 ht.1)⟩
  have G := FIN.signs d β0 (sys n) le_rfl
  have anti : ∀ i, 1 ≤ i → i ≤ M n → p i ≤ p (i-1) := fun i i1 iM => ((G i iM t ht).2 i1).1
  have each : ∀ i ∈ range (M n), |-(p i)^2/2 + (i:ℝ) * p i * (W n (i-1) t - W n i t)
      - (i:ℝ) * p (i-1) * (V n (i-1) t - V n i t)|
      ≤ g 0 * g 0/2 + (M n : ℝ) * (g 0 + β * g 0) * (p (i-1) - p i) := by
    intro i hi
    have iM := Finset.mem_range.1 hi
    have pi := pr i iM.le
    have half : |-(p i)^2/2| ≤ g 0 * g 0/2 := by
      rw [show -(p i)^2/2 = -(p i * p i/2) by ring, abs_neg,
        abs_of_nonneg (by have := mul_nonneg pi.1 pi.1; linarith)]
      have := mul_le_mul pi.2 pi.2 pi.1 g0.le
      linarith
    rcases Nat.eq_zero_or_pos i with z | i1
    · subst z
      simpa using half
    have pa := anti i i1 iM.le
    have a0 : 0 ≤ FIN.av (V n) (i-1) t := FIN.a_nonneg d β0 (sys n) (by omega) ht
    have a1 : FIN.av (V n) (i-1) t ≤ β * g 0 := FIN.a_le d β0 (sys n) (by omega) ht
    have e : i - 1 + 1 = i := by omega
    have av : FIN.av (V n) (i-1) t = V n i t - V n (i-1) t := by unfold FIN.av; rw [e]
    have Wd : W n (i-1) t - W n i t = p (i-1) - p i - FIN.av (V n) (i-1) t := by
      rw [av, hp]; unfold FIN.pp; ring
    have Vd : V n (i-1) t - V n i t = -FIN.av (V n) (i-1) t := by rw [av]; ring
    have eq : -(p i)^2/2 + (i:ℝ) * p i * (W n (i-1) t - W n i t)
        - (i:ℝ) * p (i-1) * (V n (i-1) t - V n i t)
        = -(p i)^2/2 + (i:ℝ) * (p (i-1) - p i) * (p i + FIN.av (V n) (i-1) t) := by
      rw [Wd, Vd]; ring
    rw [eq]
    refine (abs_add_le _ _).trans (add_le_add half ?_)
    have d0 : 0 ≤ p (i-1) - p i := sub_nonneg.2 pa
    have s0 : 0 ≤ p i + FIN.av (V n) (i-1) t := add_nonneg pi.1 a0
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) d0) s0)]
    have iR : (i:ℝ) ≤ M n := by exact_mod_cast iM.le
    have h1 := mul_le_mul iR (add_le_add pi.2 a1) s0 (Nat.cast_nonneg _)
    have := mul_le_mul_of_nonneg_right h1 d0
    nlinarith
  refine (sum_le_sum each).trans ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  have tel : ∑ i ∈ range (M n), (p (i-1) - p i) ≤ g 0 := by
    have : ∀ m, m ≤ M n + 1 → 1 ≤ m → ∑ i ∈ range m, (p (i-1) - p i) = p 0 - p (m-1) := by
      intro m _ m1
      induction m, m1 using Nat.le_induction with
      | base => simp
      | succ m m1 ih =>
        rw [sum_range_succ, ih (by omega), Nat.add_sub_cancel]; ring
    rcases Nat.eq_zero_or_pos (M n) with z | m1
    · rw [z]; simp [g0.le]
    rw [this (M n) (by omega) m1]
    have a := pr 0 (Nat.zero_le _)
    have b := pr (M n - 1) (by omega)
    linarith
  have h1 := mul_le_mul_of_nonneg_left tel
    (mul_nonneg (Nat.cast_nonneg (M n)) (add_nonneg g0.le βg) : (0:ℝ) ≤ (M n:ℝ) * (g 0 + β * g 0))
  nlinarith

omit Mlim in
lemma sum_lip (n : ℕ) {t t' : ℝ} (ht : t ∈ Icc 0 T) (ht' : t' ∈ Icc 0 T) :
    ∑ i ∈ range (M n), |FIN.pp (V n) (W n) i t - FIN.pp (V n) (W n) i t'|
      ≤ (g 0 * g 0/2 + g 0 * (g 0 + β * g 0)) * M n * |t - t'| := by
  set Cc := g 0 * g 0/2 + g 0 * (g 0 + β * g 0) with hC
  set D : ℕ → ℝ := fun i => FIN.pp (V n) (W n) i t - FIN.pp (V n) (W n) i t' with hD
  set σ : ℕ → ℝ := fun i => if 0 ≤ D i then 1 else -1 with hσ
  set F : ℝ → ℝ := fun u => ∑ i ∈ range (M n), σ i * FIN.pp (V n) (W n) i u with hF
  have der : ∀ u ∈ Icc 0 T, HasDerivWithinAt F (∑ i ∈ range (M n), σ i *
      (-(FIN.pp (V n) (W n) i u)^2/2 + (i:ℝ) * FIN.pp (V n) (W n) i u * (W n (i-1) u - W n i u)
        - (i:ℝ) * FIN.pp (V n) (W n) (i-1) u * (V n (i-1) u - V n i u))) (Icc 0 T) u := fun u hu =>
    HasDerivWithinAt.fun_sum fun i hi => (FIN.p_der (sys n) (Finset.mem_range.1 hi).le hu).const_mul _
  have σ1 : ∀ i, |σ i| = 1 := fun i => by rw [hσ]; dsimp only; split <;> simp
  have bound : ∀ u ∈ Icc 0 T, ‖∑ i ∈ range (M n), σ i *
      (-(FIN.pp (V n) (W n) i u)^2/2 + (i:ℝ) * FIN.pp (V n) (W n) i u * (W n (i-1) u - W n i u)
        - (i:ℝ) * FIN.pp (V n) (W n) (i-1) u * (V n (i-1) u - V n i u))‖ ≤ Cc * M n := by
    intro u hu
    rw [Real.norm_eq_abs]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (sum_der d β0 sys n hu)
    rw [abs_mul, σ1, one_mul]
  have mv := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le der bound ht' ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at mv
  have e : ∑ i ∈ range (M n), |D i| = F t - F t' := by
    rw [hF]; dsimp only
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have : σ i * D i = |D i| := by
      rw [hσ]; dsimp only
      split
      · rename_i h; rw [one_mul, abs_of_nonneg h]
      · rename_i h; rw [abs_of_neg (not_le.1 h)]; ring
    rw [← this, hD]; ring
  rw [e]
  exact (le_abs_self _).trans mv

omit d β0 T0 sys in
/-- the integral of a step function over (0,1) -/
lemma step_int {m : ℕ} (m0 : 0 < m) (f : ℕ → ℝ) :
    IntervalIntegrable (fun u : ℝ => f (min ⌊u * m⌋₊ m)) volume 0 1 ∧
    ∫ u in (0:ℝ)..1, f (min ⌊u * m⌋₊ m) = (∑ i ∈ range m, f i)/m := by
  have mr : (0:ℝ) < m := by exact_mod_cast m0
  set a : ℕ → ℝ := fun i => (i:ℝ)/m with ha
  have step : ∀ i < m, ∀ᵐ u ∂volume, u ∈ uIoc (a i) (a (i+1)) → f (min ⌊u * m⌋₊ m) = f i := by
    intro i im
    have ne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ a (i+1) := by rw [ae_iff]; simp
    filter_upwards [ne] with u ne hu
    have le : a i ≤ a (i+1) := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) mr.le
    rw [uIoc_of_le le] at hu
    have lt : u < a (i+1) := lt_of_le_of_ne hu.2 ne
    have h1 : (i:ℝ) < u * m := by have := hu.1; rwa [ha, div_lt_iff₀ mr] at this
    have h2 : u * m < (i:ℝ) + 1 := by
      have := lt; rw [ha, lt_div_iff₀ mr] at this; push_cast at this; linarith
    have fl : ⌊u * m⌋₊ = i := (Nat.floor_eq_iff ((Nat.cast_nonneg i).trans h1.le)).2 ⟨h1.le, h2⟩
    rw [fl, min_eq_left im.le]
  have ii : ∀ i < m, IntervalIntegrable (fun u : ℝ => f (min ⌊u * m⌋₊ m)) volume (a i) (a (i+1)) := by
    intro i im
    refine (intervalIntegrable_const (c := f i)).congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 ?_
    filter_upwards [step i im] with u hu m' using (hu m').symm
  have a0 : a 0 = 0 := by simp [ha]
  have am : a m = 1 := by rw [ha]; exact div_self mr.ne'
  refine ⟨?_, ?_⟩
  · have := IntervalIntegrable.trans_iterate (a := a) (n := m) ii
    rwa [a0, am] at this
  have := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := m) ii
  rw [a0, am] at this
  rw [← this, sum_div]
  refine sum_congr rfl fun i hi => ?_
  have im := Finset.mem_range.1 hi
  rw [intervalIntegral.integral_congr_ae (step i im), intervalIntegral.integral_const, smul_eq_mul]
  have : a (i+1) - a i = 1/m := by rw [ha]; push_cast; ring
  rw [this]; ring

omit Mlim in
lemma pN_rng (n : ℕ) (t x : ℝ) : 0 ≤ pN T M V W n t x ∧ pN T M V W n t x ≤ g 0 :=
  pe_rng d β0 T0.le (sys n) (min_le_right _ _) t

omit Mlim in
lemma pN_anti (n : ℕ) (t : ℝ) : Antitone (pN T M V W n t) := fun a b ab =>
  pe_anti d β0 T0.le (sys n) (min_le_min (Nat.floor_mono (mul_le_mul_of_nonneg_right ab (Nat.cast_nonneg _))) le_rfl)
    (min_le_right _ _) t

omit Mlim in
lemma pN_meas (n : ℕ) : Measurable fun q : ℝ × ℝ => pN T M V W n q.1 q.2 := by
  have h : Measurable (fun p : ℝ × ℕ => FIN.ext T (FIN.pp (V n) (W n) (min p.2 (M n))) p.1) :=
    measurable_from_prod_countable_left fun i => (pe_cont d β0 T0.le (sys n) (min_le_right _ _)).measurable
  have j : Measurable fun q : ℝ × ℝ => (q.1, ⌊q.2 * (M n)⌋₊) :=
    measurable_fst.prodMk (Nat.measurable_floor.comp (measurable_snd.mul_const _))
  exact h.comp j

omit Mlim in
lemma pN_ii (n : ℕ) (t a b : ℝ) : IntervalIntegrable (pN T M V W n t) volume a b :=
  (pN_anti d β0 T0 sys n t).intervalIntegrable

omit Mlim in
/-- p_N is Lipschitz in time in L^1(0,1), uniformly in N -/
lemma L1_lip (n : ℕ) (m0 : 0 < M n) {t t' a b : ℝ} (ht : t ∈ Icc 0 T) (ht' : t' ∈ Icc 0 T)
    (a0 : 0 ≤ a) (ab : a ≤ b) (b1 : b ≤ 1) :
    |(∫ u in a..b, pN T M V W n t u) - ∫ u in a..b, pN T M V W n t' u|
      ≤ (g 0 * g 0/2 + g 0 * (g 0 + β * g 0)) * |t - t'| := by
  have mr : (0:ℝ) < M n := by exact_mod_cast m0
  set f : ℕ → ℝ := fun i => |FIN.ext T (FIN.pp (V n) (W n) (min i (M n))) t
    - FIN.ext T (FIN.pp (V n) (W n) (min i (M n))) t'| with hf
  have h := step_int m0 f
  have e : (fun u : ℝ => f (min ⌊u * (M n)⌋₊ (M n))) = fun u => |pN T M V W n t u - pN T M V W n t' u| := by
    funext u; simp only [hf, pN, min_assoc, min_self]
  rw [e] at h
  rw [← intervalIntegral.integral_sub (pN_ii d β0 T0 sys n t a b) (pN_ii d β0 T0 sys n t' a b)]
  refine (intervalIntegral.abs_integral_le_integral_abs ab).trans ?_
  refine (intervalIntegral.integral_mono_interval a0 ab b1
    (Eventually.of_forall fun u => abs_nonneg _) h.1).trans ?_
  rw [h.2, div_le_iff₀ mr]
  have : ∑ i ∈ range (M n), f i = ∑ i ∈ range (M n), |FIN.pp (V n) (W n) i t - FIN.pp (V n) (W n) i t'| := by
    refine sum_congr rfl fun i hi => ?_
    simp only [hf, min_eq_left (Finset.mem_range.1 hi).le, FIN.ext_eq _ ht, FIN.ext_eq _ ht']
  rw [this]
  have := sum_lip d β0 T0 sys n ht ht'
  linarith

/-! ### the two bounds along a good point -/

/-- the average over elapsed times (0,h) of x p_N(t - s, x + c) -/
noncomputable def Av (T : ℝ) (M : ℕ → ℕ) (V W : ℕ → ℕ → ℝ → ℝ) (h c : ℝ) (n : ℕ) (t x : ℝ) : ℝ :=
  (∫ s in (0:ℝ)..h, x * pN T M V W n (t - s) (x + c))/h

omit d β0 T0 sys in
/-- the forward equation for the mean share -/
lemma mean {K K0 : ℕ} {r L : ℕ → ℝ → ℝ} {S N : ℝ} (hL : Fwd K K0 r L S) (r0 : ∀ s, r 0 s = 0) :
    ∀ s ∈ Icc 0 S, HasDerivWithinAt (fun s => ∑ k ∈ range (K+1), L k s * ((k:ℝ)/N))
      (-∑ k ∈ range (K+1), L k s * (r k s/N)) (Icc 0 S) s := by
  intro s hs
  have d := chain_deriv hL r0 (fun k _ => (k:ℝ)/N) (fun _ _ => 0) (fun _ _ _ => hasDerivAt_const _ _) s hs
  refine d.congr_deriv ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  rcases Nat.eq_zero_or_pos k with z | k1
  · subst z; simp [r0]
  · rw [Nat.cast_pred k1]; ring

include Mlim in
lemma two_sided {t x h δ : ℝ} (h0 : 0 < h) (ht : h < t) (tT : t ≤ T) (hv : h * g 0 ≤ δ) (δ0 : 0 < δ)
    (xl : 4 * δ < x) (xr : x + 4 * δ < 1) (F : Final g T M V W t x)
    (Fs : ∀ᵐ s ∂volume.restrict (Ioo 0 h), ∀ᵐ a ∂volume.restrict (Ioo (0:ℝ) 1), Final g T M V W (t - s) a)
    (Fh : ∀ᵐ a ∂volume.restrict (Ioo (0:ℝ) 1), Final g T M V W (t - h) a) :
    ∀ ε > 0, ∀ᶠ n in atTop,
      Av T M V W h (2*δ) n t x ≤ x * PLAN.zval g t x + 2 * δ * g 0 + ε ∧
      x * PLAN.zval g t x - h * g 0 * g 0/4 - δ * g 0 - ε ≤ Av T M V W h (-(3*δ)) n t x := by
  intro ε ε0
  have C := cost d β0 sys
  have t0 : 0 < t := h0.trans ht
  have x0 : 0 < x := by linarith
  have x1 : x < 1 := by linarith
  have g0 : 0 < g 0 := d.pos 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨L, hL⟩ := law d β0 T0 sys t x
  set y := PLAN.ymin g t x with hy
  set v := g 0 with hvv
  set m : ℕ → ℝ → ℝ := fun n s => ∑ k ∈ range (M n + 2), L n k s * ((k:ℝ)/(M n + 1)) with hm
  set E : ℕ → ℝ → ℝ := fun n s => ∑ k ∈ range (M n + 2), L n k s * (rate T (V n) (W n) (M n) t k s/(M n + 1))
    with hE
  set P : ℕ → ℝ → ℝ := fun n s => ∑ k ∈ range (M n + 2),
    if δ < |(k:ℝ)/(M n + 1) - Xp g y (t - s)| then L n k s else 0 with hP
  have K0 : ∀ n, ⌊x * (M n + 1)⌋₊ ≤ M n + 1 := start d β0 T0 sys x1 x0.le
  have sub : Icc 0 h ⊆ Icc 0 t := Icc_subset_Icc le_rfl ht.le
  have nn : ∀ n k, ∀ s ∈ Icc 0 t, 0 ≤ L n k s := fun n k =>
    chain_nonneg (hL n) (rate_cont d β0 T0.le (sys n) t) (fun k s _ => cr_nn d β0 T0.le (sys n) k (t - s)) k
  have mass : ∀ n, ∀ s ∈ Icc 0 t, ∑ k ∈ range (M n + 2), L n k s = 1 := fun n =>
    chain_mass (hL n) (rate_zero t) (K0 n)
  have Lc : ∀ n k, ContinuousOn (L n k) (Icc 0 t) := by
    intro n k
    by_cases kK : k ≤ M n + 1
    · exact fun s hs => ((hL n).eq k kK s hs).continuousWithinAt
    · exact continuousOn_const.congr fun s _ => (hL n).top k (by omega) s
  have Ec : ∀ n, ContinuousOn (E n) (Icc 0 h) := fun n =>
    continuousOn_finsetSum _ fun k _ =>
      ((Lc n k).mono sub).mul (((rate_cont d β0 T0.le (sys n) t k).div_const _).continuousOn)
  -- the integrated mean equation
  have ftc : ∀ n, m n 0 - m n h = ∫ s in (0:ℝ)..h, E n s := by
    intro n
    have der : ∀ s ∈ Icc 0 h, HasDerivWithinAt (m n) (-E n s) (Icc 0 h) s := fun s hs =>
      (mean (N := (M n:ℝ)+1) (hL n) (rate_zero t) s (sub hs)).mono sub
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0.le
      (fun s hs => (der s hs).continuousWithinAt)
      (fun s hs => (der s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      ((Ec n).neg.intervalIntegrable_of_Icc h0.le)
    rw [intervalIntegral.integral_neg] at this
    linarith
  have m0 : Tendsto (fun n => m n 0) atTop (𝓝 x) := by
    have val : ∀ n, m n 0 = (⌊x * (M n + 1)⌋₊ : ℝ)/(M n + 1) := by
      intro n
      simp only [hm]
      rw [sum_eq_single ⌊x * (M n + 1)⌋₊]
      · rw [(hL n).init _ (K0 n), if_pos rfl, one_mul]
      · intro k hk ne
        rw [(hL n).init k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), if_neg ne, zero_mul]
      · exact fun q => absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (K0 n))) q
    have N : Tendsto (fun n => (M n:ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp Mlim)
    exact ((tendsto_nat_floor_mul_div_atTop x0.le).comp N).congr fun n => (val n).symm
  have Plim : ∀ s ∈ Ioc 0 h, (∀ᵐ a ∂volume.restrict (Ioo (0:ℝ) 1), Final g T M V W (t - s) a) →
      Tendsto (fun n => P n s) atTop (𝓝 0) := fun s hs Fa =>
    conc d β0 T0 sys Mlim hs.1 (hs.2.trans_lt ht) tT x0 x1 F Fa L hL δ0
  have Pr : ∀ n, ∀ s ∈ Icc 0 t, 0 ≤ P n s ∧ P n s ≤ 1 := by
    intro n s hs
    refine ⟨sum_nonneg fun k _ => by split_ifs; exacts [nn n k s hs, le_rfl], ?_⟩
    rw [← mass n s hs]
    exact sum_le_sum fun k _ => by split_ifs; exacts [le_rfl, nn n k s hs]
  have Pm : ∀ n, AEStronglyMeasurable (P n) (volume.restrict (Ioc 0 h)) := by
    intro n
    have each : ∀ k : ℕ, AEMeasurable (fun s => if δ < |(k:ℝ)/(M n + 1) - Xp g y (t - s)| then L n k s else 0)
        (volume.restrict (Ioc 0 h)) := by
      intro k
      have set : MeasurableSet {s : ℝ | δ < |(k:ℝ)/(M n + 1) - Xp g y (t - s)|} := by
        refine (isOpen_lt continuous_const ?_).measurableSet
        unfold Xp; fun_prop
      have l : AEMeasurable (L n k) (volume.restrict (Ioc 0 h)) :=
        (((Lc n k).mono sub).mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
      refine (l.indicator set).congr (ae_of_all _ fun s => ?_)
      simp only [indicator_apply, mem_setOf_eq]
    exact (Finset.aemeasurable_fun_sum _ fun k _ => each k).aestronglyMeasurable
  have IP : Tendsto (fun n => ∫ s in (0:ℝ)..h, P n s) atTop (𝓝 0) := by
    simp only [intervalIntegral.integral_of_le h0.le]
    have := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc 0 h)) (F := P)
      (f := fun _ => (0:ℝ)) (fun _ => 1) Pm (integrable_const _)
      (fun n => (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs => by
        have p := Pr n s (sub (Ioc_subset_Icc_self hs))
        rw [Real.norm_eq_abs, abs_of_nonneg p.1]; exact p.2))
      (by
        have F1 : ∀ᵐ s ∂volume.restrict (Ioc 0 h), ∀ᵐ a ∂volume.restrict (Ioo (0:ℝ) 1),
            Final g T M V W (t - s) a := by
          have e := Measure.restrict_congr_set (μ := volume) (Ioo_ae_eq_Ioc (a := (0:ℝ)) (b := h))
          rwa [e] at Fs
        filter_upwards [F1, ae_restrict_mem measurableSet_Ioc] with s hs ms using Plim s ms hs)
    rwa [integral_zero] at this
  have Pi : ∀ n, IntervalIntegrable (P n) volume 0 h := fun n => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h0.le]
    refine IntegrableOn.of_bound measure_Ioc_lt_top (Pm n) 1 ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs => ?_)
    have p := Pr n s (sub (Ioc_subset_Icc_self hs))
    rw [Real.norm_eq_abs, abs_of_nonneg p.1]; exact p.2
  -- the sandwich
  have big : ∀ᶠ n in atTop, 1 ≤ δ * (M n : ℝ) :=
    ((tendsto_natCast_atTop_atTop.comp Mlim).const_mul_atTop δ0).eventually_ge_atTop 1
  have sand : ∀ n, 1 ≤ δ * (M n : ℝ) → ∀ s ∈ Icc 0 h,
      x * pN T M V W n (t - s) (x + 2*δ) - 2*δ*v - v * P n s ≤ E n s ∧
      E n s ≤ x * pN T M V W n (t - s) (x - 3*δ) + δ*v + v * P n s := by
    intro n big s hs
    have st : s ∈ Icc 0 t := sub hs
    have MR : (0:ℝ) < M n := by
      rcases Nat.eq_zero_or_pos (M n) with z | p
      · rw [z] at big; simp at big; linarith
      · exact_mod_cast p
    obtain ⟨_, d0, d1, _, _⟩ := drop C t0 x0 x1 hs.1 st.2
    rw [← hy, ← hvv] at d1
    rw [← hy] at d0
    have Xu : Xp g y (t - s) ≤ x := by linarith
    have Xl : x - δ ≤ Xp g y (t - s) := by
      have := mul_le_mul_of_nonneg_right hs.2 g0.le
      linarith
    set pp := pN T M V W n (t - s) (x + 2*δ) with hpp
    set pm := pN T M V W n (t - s) (x - 3*δ) with hpm
    have ppr := pN_rng d β0 T0 sys n (t - s) (x + 2*δ)
    have pmr := pN_rng d β0 T0 sys n (t - s) (x - 3*δ)
    rw [← hpp] at ppr
    rw [← hpm] at pmr
    have rk : ∀ k, rate T (V n) (W n) (M n) t k s/(M n + 1)
        = (k:ℝ)/(M n + 1) * FIN.ext T (FIN.pp (V n) (W n) (min (k-1) (M n))) (t - s) := fun k => by
      unfold rate; ring
    have each : ∀ k ∈ range (M n + 2),
        ((x - 2*δ) * pp) * (L n k s - if δ < |(k:ℝ)/(M n + 1) - Xp g y (t - s)| then L n k s else 0)
          ≤ L n k s * (rate T (V n) (W n) (M n) t k s/(M n + 1)) ∧
        L n k s * (rate T (V n) (W n) (M n) t k s/(M n + 1))
          ≤ (x + δ) * pm * L n k s + v * (if δ < |(k:ℝ)/(M n + 1) - Xp g y (t - s)| then L n k s else 0) := by
      intro k hk
      have l0 := nn n k s st
      have kN : k ≤ M n + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have r1 : (k:ℝ)/(M n + 1) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast kN) (by positivity)
      have r0 : 0 ≤ (k:ℝ)/(M n + 1) := by positivity
      have pe := pe_rng d β0 T0.le (sys n) (min_le_right (k-1) (M n)) (t - s)
      rw [rk]
      split_ifs with c
      · rw [sub_self, mul_zero]
        refine ⟨mul_nonneg l0 (mul_nonneg r0 pe.1), ?_⟩
        have h1 := mul_le_mul r1 pe.2 pe.1 zero_le_one
        rw [one_mul, ← hvv] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 l0
        have h3 : 0 ≤ (x + δ) * pm * L n k s := mul_nonneg (mul_nonneg (by linarith) pmr.1) l0
        linarith
      · rw [sub_zero, mul_zero, add_zero]
        have near := abs_le.1 (not_lt.1 c)
        have N0 : (0:ℝ) < (M n:ℝ) + 1 := by positivity
        have up : (k:ℝ)/(M n + 1) ≤ x + δ := by linarith [near.2]
        have lo : x - 2*δ ≤ (k:ℝ)/(M n + 1) := by linarith [near.1]
        have kup : (k:ℝ) ≤ (x + δ) * (M n + 1) := by rwa [div_le_iff₀ N0] at up
        have klo : (x - 2*δ) * (M n + 1) ≤ (k:ℝ) := by rwa [le_div_iff₀ N0] at lo
        have k1 : 1 ≤ k := by
          have : (0:ℝ) < k := lt_of_lt_of_le (mul_pos (by linarith) N0) klo
          exact_mod_cast this
        have cast : ((k-1 : ℕ):ℝ) = (k:ℝ) - 1 := Nat.cast_pred k1
        have i1 : min (k-1) (M n) ≤ min ⌊(x + 2*δ) * (M n)⌋₊ (M n) := by
          refine min_le_min (Nat.le_floor ?_) le_rfl
          rw [cast]
          nlinarith
        have i2 : min ⌊(x - 3*δ) * (M n)⌋₊ (M n) ≤ min (k-1) (M n) := by
          refine min_le_min (Nat.floor_le_of_le ?_) le_rfl
          rw [cast]
          nlinarith
        have h1 : pp ≤ FIN.ext T (FIN.pp (V n) (W n) (min (k-1) (M n))) (t - s) :=
          pe_anti d β0 T0.le (sys n) i1 (min_le_right _ _) (t - s)
        have h2 : FIN.ext T (FIN.pp (V n) (W n) (min (k-1) (M n))) (t - s) ≤ pm :=
          pe_anti d β0 T0.le (sys n) i2 (min_le_right _ _) (t - s)
        constructor
        · have := mul_le_mul lo h1 ppr.1 r0
          have := mul_le_mul_of_nonneg_left this l0
          linarith
        · have := mul_le_mul up h2 pe.1 (by linarith : (0:ℝ) ≤ x + δ)
          have := mul_le_mul_of_nonneg_left this l0
          linarith
    have Ps := Pr n s st
    have sum1 : ∑ k ∈ range (M n + 2),
        ((x - 2*δ) * pp) * (L n k s - if δ < |(k:ℝ)/(M n + 1) - Xp g y (t - s)| then L n k s else 0)
        = ((x - 2*δ) * pp) * (1 - P n s) := by
      rw [← mul_sum, sum_sub_distrib, mass n s st]
    have sum2 : ∑ k ∈ range (M n + 2),
        ((x + δ) * pm * L n k s + v * (if δ < |(k:ℝ)/(M n + 1) - Xp g y (t - s)| then L n k s else 0))
        = (x + δ) * pm + v * P n s := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, mass n s st, mul_one]
    constructor
    · have low := sum_le_sum fun k hk => (each k hk).1
      rw [sum1] at low
      refine le_trans ?_ low
      have a1 : (x - 2*δ) * pp ≤ v := by
        have := mul_le_mul (show x - 2*δ ≤ 1 by linarith) ppr.2 ppr.1 zero_le_one
        rwa [one_mul] at this
      have a2 := mul_le_mul_of_nonneg_right a1 Ps.1
      have a3 := mul_le_mul_of_nonneg_left ppr.2 (show 0 ≤ 2*δ by linarith)
      have e : (x - 2*δ) * pp * (1 - P n s) = x * pp - 2*δ*pp - (x - 2*δ) * pp * P n s := by ring
      linarith
    · have high := sum_le_sum fun k hk => (each k hk).2
      rw [sum2] at high
      refine high.trans ?_
      have a3 := mul_le_mul_of_nonneg_left pmr.2 δ0.le
      have e : (x + δ) * pm = x * pm + δ * pm := by ring
      linarith
  -- put together
  have mh : ∀ᶠ n in atTop, |m n h - Xp g y (t - h)| ≤ δ * 0 + h * ε/4 + v * P n h := by
    have N : Tendsto (fun n => (M n:ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp Mlim)
    have key : ∀ e > 0, Tendsto (fun n => ∑ k ∈ range (M n + 2),
        if e < |(k:ℝ)/(M n + 1) - Xp g y (t - h)| then L n k h else 0) atTop (𝓝 0) := fun e e0 =>
      conc d β0 T0 sys Mlim h0 ht tT x0 x1 F Fh L hL e0
    have he : (0:ℝ) < h * ε/8 := by positivity
    filter_upwards [(key _ he).eventually_le_const he] with n hn
    have hI : h ∈ Icc 0 t := ⟨h0.le, ht.le⟩
    have Xh : 0 ≤ Xp g y (t - h) ∧ Xp g y (t - h) ≤ 1 := by
      obtain ⟨a, _, _⟩ := restart C (sub_pos.2 ht) (show t - h < t by linarith) x0 x1
      obtain ⟨_, dd0, _⟩ := drop C t0 x0 x1 h0.le ht.le
      rw [← hy] at a dd0
      exact ⟨a.le, by linarith⟩
    have e : m n h - Xp g y (t - h) = ∑ k ∈ range (M n + 2), L n k h * ((k:ℝ)/(M n + 1) - Xp g y (t - h)) := by
      simp only [hm, mul_sub, sum_sub_distrib, ← sum_mul, mass n h hI, one_mul]
    have le : ∑ k ∈ range (M n + 2), L n k h * |(k:ℝ)/(M n + 1) - Xp g y (t - h)|
        ≤ ∑ k ∈ range (M n + 2), ((h*ε/8) * L n k h
          + if h*ε/8 < |(k:ℝ)/(M n + 1) - Xp g y (t - h)| then L n k h else 0) := by
      refine sum_le_sum fun k hk => ?_
      have l0 := nn n k h hI
      have kN : k ≤ M n + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have r1 : (k:ℝ)/(M n + 1) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast kN) (by positivity)
      have r0 : 0 ≤ (k:ℝ)/(M n + 1) := by positivity
      split_ifs with c
      · have : |(k:ℝ)/(M n + 1) - Xp g y (t - h)| ≤ 1 := abs_le.2 ⟨by linarith [Xh.2], by linarith [Xh.1]⟩
        have := mul_le_mul_of_nonneg_left this l0
        have := mul_nonneg he.le l0
        linarith
      · have := mul_le_mul_of_nonneg_left (not_lt.1 c) l0
        linarith
    rw [sum_add_distrib, ← mul_sum, mass n h hI, mul_one] at le
    rw [mul_zero, zero_add, e]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∑ k ∈ range (M n + 2), |L n k h * ((k:ℝ)/(M n + 1) - Xp g y (t - h))|
        = ∑ k ∈ range (M n + 2), L n k h * |(k:ℝ)/(M n + 1) - Xp g y (t - h)| :=
      sum_congr rfl fun k _ => by rw [abs_mul, abs_of_nonneg (nn n k h hI)]
    rw [this]
    have p := (Pr n h hI).1
    have := mul_nonneg g0.le p
    linarith
  have Ph : Tendsto (fun n => P n h) atTop (𝓝 0) :=
    conc d β0 T0 sys Mlim h0 ht tT x0 x1 F Fh L hL δ0
  have small : ∀ᶠ n in atTop, |m n 0 - x| + v * P n h + v * (∫ s in (0:ℝ)..h, P n s) ≤ h * ε/2 := by
    have a : Tendsto (fun n => |m n 0 - x|) atTop (𝓝 0) := by
      have := (m0.sub_const x).abs
      rwa [sub_self, abs_zero] at this
    have := (a.add (Ph.const_mul v)).add (IP.const_mul v)
    simp only [mul_zero, add_zero] at this
    exact this.eventually_le_const (by positivity)
  obtain ⟨ed, _, _, _, _⟩ := drop C t0 x0 x1 h0.le ht.le
  rw [← hy] at ed
  filter_upwards [big, mh, small] with n bn mhn sm
  have MR : (0:ℝ) < M n := by
    rcases Nat.eq_zero_or_pos (M n) with z | p
    · rw [z] at bn; simp at bn; linarith
    · exact_mod_cast p
  have Ic : ∀ c, IntervalIntegrable (fun s => x * pN T M V W n (t - s) c) volume 0 h := fun c =>
    Continuous.intervalIntegrable (continuous_const.mul
      ((pe_cont d β0 T0.le (sys n) (min_le_right _ _)).comp (continuous_const.sub continuous_id))) _ _
  have Ei : IntervalIntegrable (E n) volume 0 h := (Ec n).intervalIntegrable_of_Icc h0.le
  have lower : (∫ s in (0:ℝ)..h, x * pN T M V W n (t - s) (x + 2*δ)) - 2*δ*v*h - v * (∫ s in (0:ℝ)..h, P n s)
      ≤ ∫ s in (0:ℝ)..h, E n s := by
    have i1 : IntervalIntegrable (fun s => x * pN T M V W n (t - s) (x + 2*δ) - 2*δ*v) volume 0 h :=
      (Ic _).sub intervalIntegrable_const
    have i2 : IntervalIntegrable (fun s => v * P n s) volume 0 h := (Pi n).const_mul v
    have := intervalIntegral.integral_mono_on h0.le (i1.sub i2) Ei fun s hs => (sand n bn s hs).1
    rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_sub (Ic _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
    simp only [intervalIntegral.integral_const_mul] at this ⊢
    linarith
  have upper : ∫ s in (0:ℝ)..h, E n s
      ≤ (∫ s in (0:ℝ)..h, x * pN T M V W n (t - s) (x - 3*δ)) + δ*v*h + v * (∫ s in (0:ℝ)..h, P n s) := by
    have i1 : IntervalIntegrable (fun s => x * pN T M V W n (t - s) (x - 3*δ) + δ*v) volume 0 h :=
      (Ic _).add intervalIntegrable_const
    have i2 : IntervalIntegrable (fun s => v * P n s) volume 0 h := (Pi n).const_mul v
    have := intervalIntegral.integral_mono_on h0.le Ei (i1.add i2) fun s hs => (sand n bn s hs).2
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_add (Ic _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
    simp only [intervalIntegral.integral_const_mul] at this ⊢
    linarith
  rw [← ftc n] at lower upper
  have A := abs_le.1 (le_refl |m n 0 - x|)
  have B := abs_le.1 mhn
  have vP := mul_nonneg g0.le (Pr n h ⟨h0.le, ht.le⟩).1
  have IPn : 0 ≤ ∫ s in (0:ℝ)..h, P n s :=
    intervalIntegral.integral_nonneg h0.le fun s hs => (Pr n s (sub hs)).1
  have vIP := mul_nonneg g0.le IPn
  have yg : 0 ≤ y * (g y)^2 * h^2/4 ∧ y * (g y)^2 * h^2/4 ≤ h * (h * v * v/4) := by
    obtain ⟨a, b, _, p, q, _⟩ := path_facts C t0 x0 x1
    rw [← hy] at a b p q
    rw [← hvv] at q
    refine ⟨by have := a.le; positivity, ?_⟩
    have h1 := mul_le_mul (show y ≤ 1 by linarith) (pow_le_pow_left₀ p.le q 2) (sq_nonneg _) zero_le_one
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg h)
    nlinarith
  have hε : 0 ≤ h * ε := by positivity
  unfold Av
  constructor
  · rw [div_le_iff₀ h0]
    nlinarith
  · have e : x + -(3*δ) = x - 3*δ := by ring
    rw [le_div_iff₀ h0, e]
    nlinarith

/-! ### the box -/

attribute [local irreducible] pN

/-- the integral over the box of x p_N -/
noncomputable def box (T : ℝ) (M : ℕ → ℕ) (V W : ℕ → ℕ → ℝ → ℝ) (n : ℕ) (t1 t2 x1 x2 : ℝ) : ℝ :=
  ∫ t in t1..t2, ∫ x in x1..x2, x * pN T M V W n t x

omit T0 sys in
omit d β0 in
lemma iter_int {F : ℝ → ℝ → ℝ} (Fm : Measurable (Function.uncurry F)) {B x1 x2 : ℝ} (x12 : x1 ≤ x2)
    (b : ∀ t, ∀ x ∈ Ioc x1 x2, |F t x| ≤ B) :
    StronglyMeasurable (fun t => ∫ x in x1..x2, F t x) ∧ (∀ t, |∫ x in x1..x2, F t x| ≤ B * (x2 - x1)) ∧
    ∀ t, IntervalIntegrable (F t) volume x1 x2 := by
  refine ⟨?_, fun t => ?_, fun t => ?_⟩
  · simp only [intervalIntegral.integral_of_le x12]
    exact Fm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc x1 x2))
  · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x1) (b := x2) (C := B) (f := F t)
      fun x hx => by
        rw [uIoc_of_le x12] at hx
        rw [Real.norm_eq_abs]; exact b t x hx
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 x12)] at this
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le x12]
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      (Fm.comp measurable_prodMk_left).aestronglyMeasurable B ?_
    exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx => by
      rw [Real.norm_eq_abs]; exact b t x hx)

omit d β0 T0 sys in
/-- the same for both integrals: eventually F_n <= G + eps gives it for the box integrals -/
lemma box_le {F : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ} {B t1 t2 x1 x2 : ℝ} (t12 : t1 ≤ t2) (x12 : x1 ≤ x2)
    (Fm : ∀ n, Measurable (Function.uncurry (F n))) (Gm : Measurable (Function.uncurry G))
    (Fb : ∀ᶠ n in atTop, ∀ t, ∀ x ∈ Ioc x1 x2, |F n t x| ≤ B) (Gb : ∀ t, ∀ x ∈ Ioc x1 x2, |G t x| ≤ B)
    (h : ∀ᵐ t ∂volume.restrict (Ioc t1 t2), ∀ᵐ x ∂volume.restrict (Ioc x1 x2),
      ∀ ε > 0, ∀ᶠ n in atTop, F n t x ≤ G t x + ε) :
    ∀ ε > 0, ∀ᶠ n in atTop,
      (∫ t in t1..t2, ∫ x in x1..x2, F n t x) ≤ (∫ t in t1..t2, ∫ x in x1..x2, G t x) + ε := by
  have Gi := iter_int Gm x12 Gb
  have inner : ∀ᵐ t ∂volume.restrict (Ioc t1 t2), ∀ ε > 0, ∀ᶠ n in atTop,
      (∫ x in x1..x2, F n t x) ≤ (∫ x in x1..x2, G t x) + ε := by
    filter_upwards [h] with t ht
    simp only [intervalIntegral.integral_of_le x12]
    have bd : ∀ (f : ℝ → ℝ), (∀ x ∈ Ioc x1 x2, |f x| ≤ B) → ∀ᵐ x ∂volume.restrict (Ioc x1 x2), |f x| ≤ B :=
      fun f hf => (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hf)
    refine int_le (B := B) (fun n => ((Fm n).comp measurable_prodMk_left).aestronglyMeasurable) ?_ ?_
      ((Gi.2.2 t).1) (bd _ (Gb t)) ht
    · filter_upwards [Fb] with n hn using bd _ (hn t)
    · filter_upwards [Fb] with n hn
      exact Integrable.of_bound ((Fm n).comp measurable_prodMk_left).aestronglyMeasurable B
        (bd _ (hn t))
  intro ε ε0
  have bt : ∀ (f : ℝ → ℝ), (∀ t, |f t| ≤ B * (x2 - x1)) → ∀ᵐ t ∂volume.restrict (Ioc t1 t2),
      |f t| ≤ B * (x2 - x1) := fun f hf => ae_of_all _ hf
  have Gint : Integrable (fun t => ∫ x in x1..x2, G t x) (volume.restrict (Ioc t1 t2)) :=
    Integrable.of_bound Gi.1.aestronglyMeasurable (B * (x2 - x1)) (bt _ Gi.2.1)
  have key := int_le (μ := volume.restrict (Ioc t1 t2)) (F := fun n t => ∫ x in x1..x2, F n t x)
    (G := fun t => ∫ x in x1..x2, G t x) (B := B * (x2 - x1))
    (fun n => by
      have : StronglyMeasurable (fun t => ∫ x in x1..x2, F n t x) := by
        simp only [intervalIntegral.integral_of_le x12]
        exact (Fm n).stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc x1 x2))
      exact this.aestronglyMeasurable)
    (by
      filter_upwards [Fb] with n hn
      exact bt _ (iter_int (Fm n) x12 hn).2.1)
    (by
      filter_upwards [Fb] with n hn
      exact Integrable.of_bound (iter_int (Fm n) x12 hn).1.aestronglyMeasurable (B * (x2 - x1))
        (bt _ (iter_int (Fm n) x12 hn).2.1))
    Gint (bt _ Gi.2.1) inner ε ε0
  filter_upwards [key] with n hn
  simpa only [intervalIntegral.integral_of_le t12] using hn

include Mlim in
/-- **the box limit**: int x p_N -> int x z over every box -/
theorem box_lim (H : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), Final g T M V W t x)
    {t1 t2 x1 x2 : ℝ} (t10 : 0 < t1) (t12 : t1 ≤ t2) (t2T : t2 ≤ T) (x10 : 0 < x1) (x12 : x1 ≤ x2) (x21 : x2 < 1) :
    Tendsto (fun n => box T M V W n t1 t2 x1 x2) atTop (𝓝 (∫ t in t1..t2, ∫ x in x1..x2, x * PLAN.zval g t x)) := by
  have C := cost d β0 sys
  have g0 : 0 < g 0 := d.pos 0 ⟨le_rfl, zero_le_one⟩
  set v := g 0 with hv
  set Z := ∫ t in t1..t2, ∫ x in x1..x2, x * PLAN.zval g t x with hZ
  set Cc := v * v/2 + v * (v + β * v) with hCc
  have Cc0 : 0 ≤ Cc := by
    have := mul_nonneg β0 g0.le
    have := mul_nonneg g0.le (add_nonneg g0.le this)
    have := mul_nonneg g0.le g0.le
    linarith
  -- the good horizons, shifted
  have H0 : ∀ᵐ t : ℝ, t ∈ Ioo 0 T → ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), Final g T M V W t x :=
    (ae_restrict_iff' measurableSet_Ioo).1 H
  have shift : ∀ h : ℝ, 0 ≤ h → h < t1 → ∀ᵐ t ∂volume.restrict (Ioc t1 t2),
      ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), Final g T M V W (t - h) x := by
    intro h h0 ht
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    have := (measurePreserving_sub_right volume h).quasiMeasurePreserving.ae H0
    filter_upwards [this, show ∀ᵐ t : ℝ, t - h ≠ T by
      rw [ae_iff]; simp [sub_eq_iff_eq_add]] with t a ne m
    exact a ⟨by linarith [m.1], lt_of_le_of_ne (by linarith [m.2]) ne⟩
  have inner : ∀ h : ℝ, 0 < h → h < t1 → ∀ᵐ t ∂volume.restrict (Ioc t1 t2),
      ∀ᵐ s ∂volume.restrict (Ioo 0 h), ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), Final g T M V W (t - s) x := by
    intro h h0 ht
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t mt => ?_)
    refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
    have := (Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae H0
    filter_upwards [this] with s a ms
    exact a ⟨by linarith [mt.1, ms.2], by linarith [mt.2, ms.1]⟩
  -- the two estimates for fixed delta and h
  have est : ∀ δ h : ℝ, 0 < δ → 0 < h → h < t1 → h * v ≤ δ → 6 * δ < x1 → x2 + 6 * δ < 1 →
      ∀ ε > 0, ∀ᶠ n in atTop,
        box T M V W n t1 t2 x1 x2 ≤ Z + (t2 - t1) * (x2 - x1) * (2*δ*v) + (t2 - t1) * (Cc * h + 4*δ*v) + ε ∧
        Z - (t2 - t1) * (x2 - x1) * (h*v*v/4 + δ*v) - (t2 - t1) * (Cc * h + 6*δ*v) - ε
          ≤ box T M V W n t1 t2 x1 x2 := by
    intro δ h δ0 h0 ht hv' xl xr ε ε0
    have Am : ∀ c n, Measurable (Function.uncurry (Av T M V W h c n)) := by
      intro c n
      have J : Measurable fun q : (ℝ × ℝ) × ℝ => q.1.2 * pN T M V W n (q.1.1 - q.2) (q.1.2 + c) := by
        have e : Measurable fun q : (ℝ × ℝ) × ℝ => (q.1.1 - q.2, q.1.2 + c) :=
          ((measurable_fst.comp measurable_fst).sub measurable_snd).prodMk
            ((measurable_snd.comp measurable_fst).add_const c)
        exact (measurable_snd.comp measurable_fst).mul ((pN_meas d β0 T0 sys n).comp e)
      have := J.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 h))
      have e : Function.uncurry (Av T M V W h c n)
          = fun q => (∫ s, q.2 * pN T M V W n (q.1 - s) (q.2 + c) ∂volume.restrict (Ioc 0 h))/h := by
        funext q; simp only [Function.uncurry, Av, intervalIntegral.integral_of_le h0.le]
      rw [e]; exact (this.measurable).div_const h
    have Ab : ∀ c n t, ∀ x ∈ Ioc x1 x2, |Av T M V W h c n t x| ≤ v := by
      intro c n t x hx
      have x0 : 0 ≤ x := x10.le.trans hx.1.le
      have x1' : x ≤ 1 := hx.2.trans x21.le
      unfold Av
      rw [abs_div, abs_of_pos h0, div_le_iff₀ h0]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h) (C := v)
        (f := fun s => x * pN T M V W n (t - s) (x + c)) fun s _ => by
          have p := pN_rng d β0 T0 sys n (t - s) (x + c)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg x0 p.1)]
          have := mul_le_mul x1' p.2 p.1 zero_le_one
          rwa [one_mul, ← hv] at this
      rwa [Real.norm_eq_abs, sub_zero, abs_of_pos h0] at this
    have Zm : Measurable (Function.uncurry fun t x => x * PLAN.zval g t x) :=
      measurable_snd.mul (PLAN.zval_meas C)
    have Zb : ∀ t, ∀ x ∈ Ioc x1 x2, |x * PLAN.zval g t x| ≤ v := by
      intro t x hx
      have x0 : 0 ≤ x := x10.le.trans hx.1.le
      have z := PLAN.zval_bd C t x
      rw [abs_mul, abs_of_nonneg x0]
      have := mul_le_mul (hx.2.trans x21.le) z (abs_nonneg _) zero_le_one
      rwa [one_mul, ← hv] at this
    have pts : ∀ᵐ t ∂volume.restrict (Ioc t1 t2), ∀ᵐ x ∂volume.restrict (Ioc x1 x2), ∀ e > 0, ∀ᶠ n in atTop,
        Av T M V W h (2*δ) n t x ≤ x * PLAN.zval g t x + 2 * δ * v + e ∧
        x * PLAN.zval g t x - h * v * v/4 - δ * v - e ≤ Av T M V W h (-(3*δ)) n t x := by
      filter_upwards [shift 0 le_rfl (t10), shift h h0.le ht, inner h h0 ht,
        ae_restrict_mem measurableSet_Ioc] with t a b c mt
      rw [sub_zero] at a
      have sub : Ioc x1 x2 ⊆ Ioo (0:ℝ) 1 := fun u hu => ⟨x10.trans hu.1, hu.2.trans_lt x21⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset sub a, ae_restrict_mem measurableSet_Ioc] with x Fx mx
      exact two_sided d β0 T0 sys Mlim h0 (ht.trans mt.1) (mt.2.trans t2T) hv' δ0
        (by linarith [mx.1]) (by linarith [mx.2]) Fx c b
    -- integrate
    set area := (t2 - t1) * (x2 - x1) with harea
    have area0 : 0 ≤ area := mul_nonneg (sub_nonneg.2 t12) (sub_nonneg.2 x12)
    have vδ : 0 ≤ 2*δ*v := by have := mul_nonneg δ0.le g0.le; linarith
    have low0 : 0 ≤ h*v*v/4 + δ*v := by
      have := mul_nonneg (mul_nonneg h0.le g0.le) g0.le
      have := mul_nonneg δ0.le g0.le
      linarith
    have cint : ∀ (c t : ℝ), IntervalIntegrable (fun x => x * PLAN.zval g t x + c) volume x1 x2 := fun c t =>
      ((iter_int Zm x12 Zb).2.2 t).add intervalIntegrable_const
    have addc : ∀ c : ℝ, (∫ t in t1..t2, ∫ x in x1..x2, (x * PLAN.zval g t x + c)) = Z + area * c := by
      intro c
      have e : ∀ t, ∫ x in x1..x2, (x * PLAN.zval g t x + c)
          = (∫ x in x1..x2, x * PLAN.zval g t x) + (x2 - x1) * c := fun t => by
        rw [intervalIntegral.integral_add ((iter_int Zm x12 Zb).2.2 t) intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul]
      simp only [e]
      have i : IntervalIntegrable (fun t => ∫ x in x1..x2, x * PLAN.zval g t x) volume t1 t2 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t12]
        exact IntegrableOn.of_bound measure_Ioc_lt_top (iter_int Zm x12 Zb).1.aestronglyMeasurable
          (v * (x2 - x1)) (ae_of_all _ (iter_int Zm x12 Zb).2.1)
      rw [intervalIntegral.integral_add i intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul,
        ← hZ, harea]
      ring
    have up := box_le (F := fun n t x => Av T M V W h (2*δ) n t x) (G := fun t x => x * PLAN.zval g t x + 2*δ*v)
      (B := v + 2*δ*v) t12 x12 (Am _) (Zm.add_const _)
      (Eventually.of_forall fun n t x hx => (Ab _ n t x hx).trans (by linarith))
      (fun t x hx => (abs_add_le _ _).trans (add_le_add (Zb t x hx) (abs_of_nonneg vδ).le))
      (by
        filter_upwards [pts] with t ht'
        filter_upwards [ht'] with x hx
        intro e e0
        filter_upwards [hx e e0] with n hn using hn.1) ε ε0
    have dn := box_le (F := fun n t x => -Av T M V W h (-(3*δ)) n t x)
      (G := fun t x => -(x * PLAN.zval g t x + -(h*v*v/4 + δ*v)))
      (B := v + (h*v*v/4 + δ*v)) t12 x12 (fun n => (Am _ n).neg) (Zm.add_const _).neg
      (Eventually.of_forall fun n t x hx => by rw [abs_neg]; exact (Ab _ n t x hx).trans (by linarith))
      (fun t x hx => by
        rw [abs_neg]
        refine (abs_add_le _ _).trans (add_le_add (Zb t x hx) ?_)
        rw [abs_neg, abs_of_nonneg low0])
      (by
        filter_upwards [pts] with t ht'
        filter_upwards [ht'] with x hx
        intro e e0
        filter_upwards [hx e e0] with n hn
        have := hn.2
        linarith) ε ε0
    simp only [intervalIntegral.integral_neg] at dn
    rw [addc] at up dn
    have Mpos : ∀ᶠ n in atTop, 0 < M n := Mlim.eventually_gt_atTop 0
    filter_upwards [up, dn, Mpos] with n u1 u2 Mn
    -- replace p_N(t - s, x + c) by p_N(t, x + c), and remove the shift
    have key : ∀ c, x1 + c ≥ 0 → x2 + c ≤ 1 → ∀ t ∈ Ioc t1 t2,
        |(∫ x in x1..x2, Av T M V W h c n t x) - ∫ x in x1..x2, x * pN T M V W n t (x + c)| ≤ Cc * h := by
      intro c c1 c2 t mt
      have tI : t ∈ Icc 0 T := ⟨(t10.trans mt.1).le, mt.2.trans t2T⟩
      set G : ℝ → ℝ → ℝ := fun s x => x * pN T M V W n (t - s) (x + c) with hG
      have Gm : Measurable (Function.uncurry G) := by
        have e : Measurable fun q : ℝ × ℝ => (t - q.1, q.2 + c) :=
          (measurable_const.sub measurable_fst).prodMk (measurable_snd.add_const c)
        exact measurable_snd.mul ((pN_meas d β0 T0 sys n).comp e)
      have Gb : ∀ s, ∀ x ∈ Ioc x1 x2, |G s x| ≤ v := by
        intro s x hx
        have x0 : 0 ≤ x := x10.le.trans hx.1.le
        have p := pN_rng d β0 T0 sys n (t - s) (x + c)
        rw [hG, abs_of_nonneg (mul_nonneg x0 p.1)]
        have := mul_le_mul (hx.2.trans x21.le) p.2 p.1 zero_le_one
        rwa [one_mul, ← hv] at this
      have swap : ∫ x in x1..x2, Av T M V W h c n t x = (∫ s in (0:ℝ)..h, ∫ x in x1..x2, G s x)/h := by
        unfold Av
        rw [intervalIntegral.integral_div]
        congr 1
        simp only [intervalIntegral.integral_of_le h0.le]
        refine MeasureTheory.intervalIntegral_integral_swap (f := fun x s => G s x) ?_
        rw [uIoc_of_le x12, Measure.prod_restrict]
        refine IntegrableOn.of_bound (by
          rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top)
          (Gm.comp measurable_swap).aestronglyMeasurable v ?_
        refine (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).2 (ae_of_all _ fun q hq => ?_)
        rw [Real.norm_eq_abs]; exact Gb q.2 q.1 hq.1
      have J := iter_int Gm x12 Gb
      set J0 := ∫ x in x1..x2, x * pN T M V W n t (x + c) with hJ0
      have each : ∀ s ∈ Ioc 0 h, |(∫ x in x1..x2, G s x) - J0| ≤ Cc * h := by
        intro s hs
        have tsI : t - s ∈ Icc 0 T := ⟨by linarith [mt.1, hs.2], by linarith [mt.2, hs.1]⟩
        have i0 : IntervalIntegrable (fun x => x * pN T M V W n t (x + c)) volume x1 x2 := by
          have := J.2.2 0
          simpa only [hG, sub_zero] using this
        rw [hJ0, ← intervalIntegral.integral_sub (J.2.2 s) i0]
        have pa : ∀ τ, IntervalIntegrable (fun x => pN T M V W n τ (x + c)) volume x1 x2 := fun τ =>
          Antitone.intervalIntegrable fun a b ab => pN_anti d β0 T0 sys n τ (by linarith)
        have bnd : |∫ x in x1..x2, (G s x - x * pN T M V W n t (x + c))|
            ≤ ∫ x in x1..x2, |pN T M V W n (t - s) (x + c) - pN T M V W n t (x + c)| := by
          rw [← Real.norm_eq_abs]
          refine intervalIntegral.norm_integral_le_of_norm_le x12 (ae_of_all _ fun x hx => ?_)
            ((pa _).sub (pa _)).abs
          have x0 : 0 ≤ x := x10.le.trans hx.1.le
          rw [Real.norm_eq_abs, hG]
          dsimp only
          rw [← mul_sub, abs_mul, abs_of_nonneg x0]
          exact mul_le_of_le_one_left (abs_nonneg _) (hx.2.trans x21.le)
        refine bnd.trans ?_
        have mr : (0:ℝ) < M n := by exact_mod_cast Mn
        set f : ℕ → ℝ := fun i => |FIN.ext T (FIN.pp (V n) (W n) (min i (M n))) (t - s)
          - FIN.ext T (FIN.pp (V n) (W n) (min i (M n))) t| with hf
        have st := step_int Mn f
        have e : (fun u : ℝ => f (min ⌊u * (M n)⌋₊ (M n)))
            = fun u => |pN T M V W n (t - s) u - pN T M V W n t u| := by
          funext u; simp only [hf, pN, min_assoc, min_self]
        rw [e] at st
        rw [intervalIntegral.integral_comp_add_right
          (fun u => |pN T M V W n (t - s) u - pN T M V W n t u|) c]
        refine (intervalIntegral.integral_mono_interval (μ := volume) c1 (by linarith) c2
          (Eventually.of_forall fun u => abs_nonneg _) st.1).trans ?_
        rw [st.2, div_le_iff₀ mr]
        have : ∑ i ∈ range (M n), f i
            = ∑ i ∈ range (M n), |FIN.pp (V n) (W n) i (t - s) - FIN.pp (V n) (W n) i t| := by
          refine sum_congr rfl fun i hi => ?_
          simp only [hf, min_eq_left (Finset.mem_range.1 hi).le, FIN.ext_eq _ tsI, FIN.ext_eq _ tI]
        rw [this]
        have := sum_lip d β0 T0 sys n tsI tI
        have a : |t - s - t| = s := by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hs.1]
        rw [a] at this
        refine this.trans ?_
        have := mul_le_mul_of_nonneg_left hs.2 (mul_nonneg Cc0 mr.le)
        rw [← hv, ← hCc]; linarith
      rw [swap]
      have Is : IntervalIntegrable (fun s => ∫ x in x1..x2, G s x) volume 0 h := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h0.le]
        exact IntegrableOn.of_bound measure_Ioc_lt_top J.1.aestronglyMeasurable (v * (x2 - x1)) (ae_of_all _ J.2.1)
      have e : (∫ s in (0:ℝ)..h, ∫ x in x1..x2, G s x)/h - J0
          = (∫ s in (0:ℝ)..h, ((∫ x in x1..x2, G s x) - J0))/h := by
        rw [intervalIntegral.integral_sub Is intervalIntegrable_const, intervalIntegral.integral_const, sub_zero,
          smul_eq_mul]
        field_simp
      rw [e, abs_div, abs_of_pos h0, div_le_iff₀ h0]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h) (C := Cc * h)
        (f := fun s => (∫ x in x1..x2, G s x) - J0) fun s hs => by
          rw [uIoc_of_le h0.le] at hs
          rw [Real.norm_eq_abs]; exact each s hs
      rwa [Real.norm_eq_abs, sub_zero, abs_of_pos h0] at this
    -- removing the shift
    have pc : ∀ t c a b, IntervalIntegrable (fun x => (x + c) * pN T M V W n t x) volume a b := fun t c a b =>
      (pN_ii d β0 T0 sys n t a b).continuousOn_mul (continuous_id.add continuous_const).continuousOn
    have pc0 : ∀ t a b, IntervalIntegrable (fun x => x * pN T M V W n t x) volume a b := fun t a b => by
      simpa only [add_zero] using pc t 0 a b
    have moved : ∀ t c, ∫ x in x1..x2, x * pN T M V W n t (x + c)
        = (∫ u in (x1+c)..(x2+c), u * pN T M V W n t u) - c * ∫ u in (x1+c)..(x2+c), pN T M V W n t u := by
      intro t c
      have e : (fun x => x * pN T M V W n t (x + c)) = fun x => (fun u => (u + -c) * pN T M V W n t u) (x + c) := by
        funext x; dsimp only; rw [add_neg_cancel_right]
      rw [e, intervalIntegral.integral_comp_add_right (fun u => (u + -c) * pN T M V W n t u) c,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (pc0 t _ _)
          ((pN_ii d β0 T0 sys n t _ _).const_mul c)]
      exact intervalIntegral.integral_congr fun u _ => by ring
    have small : ∀ t a b, 0 ≤ a → a ≤ b → b ≤ 1 →
        (0 ≤ ∫ u in a..b, u * pN T M V W n t u) ∧ (∫ u in a..b, u * pN T M V W n t u) ≤ (b - a) * v ∧
        (0 ≤ ∫ u in a..b, pN T M V W n t u) ∧ (∫ u in a..b, pN T M V W n t u) ≤ (b - a) * v := by
      intro t a b a0 ab b1
      have p := fun u => pN_rng d β0 T0 sys n t u
      refine ⟨intervalIntegral.integral_nonneg ab fun u hu => mul_nonneg (a0.trans hu.1) (p u).1, ?_,
        intervalIntegral.integral_nonneg ab fun u _ => (p u).1, ?_⟩
      · have := intervalIntegral.integral_mono_on ab (pc0 t a b) intervalIntegrable_const (g := fun _ => v)
          fun u hu => by
            have := mul_le_mul (hu.2.trans b1) (p u).2 (p u).1 zero_le_one
            rwa [one_mul, ← hv] at this
        rwa [intervalIntegral.integral_const, smul_eq_mul] at this
      · have := intervalIntegral.integral_mono_on ab (pN_ii d β0 T0 sys n t a b) intervalIntegrable_const
          (g := fun _ => v) fun u _ => (p u).2
        rwa [intervalIntegral.integral_const, smul_eq_mul] at this
    have shiftU : ∀ t, (∫ x in x1..x2, x * pN T M V W n t x)
        ≤ (∫ x in x1..x2, x * pN T M V W n t (x + 2*δ)) + 4*δ*v := by
      intro t
      rw [moved]
      have a := small t x1 (x1 + 2*δ) x10.le (by linarith) (by linarith)
      have b := small t x2 (x2 + 2*δ) (by linarith) (by linarith) (by linarith)
      have c := small t (x1 + 2*δ) (x2 + 2*δ) (by linarith) (by linarith) (by linarith)
      have s1 := intervalIntegral.integral_add_adjacent_intervals (pc0 t x1 (x1+2*δ)) (pc0 t (x1+2*δ) (x2+2*δ))
      have s2 := intervalIntegral.integral_add_adjacent_intervals (pc0 t x1 x2) (pc0 t x2 (x2+2*δ))
      have len : (x2 + 2*δ) - (x1 + 2*δ) ≤ 1 := by linarith
      have q := mul_le_mul_of_nonneg_left (c.2.2.2.trans (mul_le_mul_of_nonneg_right len g0.le))
        (show 0 ≤ 2*δ by linarith)
      have r : (x1 + 2*δ - x1) * v = 2*δ*v := by ring
      linarith [a.2.1, b.1]
    have shiftD : ∀ t, (∫ x in x1..x2, x * pN T M V W n t (x + -(3*δ)))
        ≤ (∫ x in x1..x2, x * pN T M V W n t x) + 6*δ*v := by
      intro t
      rw [moved]
      have a := small t (x1 + -(3*δ)) x1 (by linarith) (by linarith) (by linarith)
      have b := small t (x2 + -(3*δ)) x2 (by linarith) (by linarith) (by linarith)
      have c := small t (x1 + -(3*δ)) (x2 + -(3*δ)) (by linarith) (by linarith) (by linarith)
      have s1 := intervalIntegral.integral_add_adjacent_intervals (pc0 t (x1 + -(3*δ)) x1) (pc0 t x1 (x2 + -(3*δ)))
      have s2 := intervalIntegral.integral_add_adjacent_intervals (pc0 t x1 (x2 + -(3*δ)))
        (pc0 t (x2 + -(3*δ)) x2)
      have len : (x2 + -(3*δ)) - (x1 + -(3*δ)) ≤ 1 := by linarith
      have q := mul_le_mul_of_nonneg_left (c.2.2.2.trans (mul_le_mul_of_nonneg_right len g0.le))
        (show 0 ≤ 3*δ by linarith)
      have r : (x1 - (x1 + -(3*δ))) * v = 3*δ*v := by ring
      have e : -(3*δ) * (∫ u in (x1 + -(3*δ))..(x2 + -(3*δ)), pN T M V W n t u)
          = -(3*δ * ∫ u in (x1 + -(3*δ))..(x2 + -(3*δ)), pN T M V W n t u) := by ring
      linarith [a.2.1, b.1]
    have xm : Measurable (Function.uncurry fun t x => x * pN T M V W n t x) :=
      measurable_snd.mul (pN_meas d β0 T0 sys n)
    have xb : ∀ t, ∀ x ∈ Ioc x1 x2, |x * pN T M V W n t x| ≤ v := by
      intro t x hx
      have x0 : 0 ≤ x := x10.le.trans hx.1.le
      have p := pN_rng d β0 T0 sys n t x
      rw [abs_of_nonneg (mul_nonneg x0 p.1)]
      have := mul_le_mul (hx.2.trans x21.le) p.2 p.1 zero_le_one
      rwa [one_mul, ← hv] at this
    have ti : ∀ (F : ℝ → ℝ → ℝ), Measurable (Function.uncurry F) → (∀ t, ∀ x ∈ Ioc x1 x2, |F t x| ≤ v) →
        IntervalIntegrable (fun t => ∫ x in x1..x2, F t x) volume t1 t2 := by
      intro F Fm Fb
      have i := iter_int Fm x12 Fb
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t12]
      exact IntegrableOn.of_bound measure_Ioc_lt_top i.1.aestronglyMeasurable (v * (x2 - x1)) (ae_of_all _ i.2.1)
    have iX := ti _ xm xb
    have iU := ti _ (Am (2*δ) n) (Ab (2*δ) n)
    have iD := ti _ (Am (-(3*δ)) n) (Ab (-(3*δ)) n)
    have U : box T M V W n t1 t2 x1 x2
        ≤ (∫ t in t1..t2, ∫ x in x1..x2, Av T M V W h (2*δ) n t x) + (t2 - t1) * (Cc * h + 4*δ*v) := by
      have := intervalIntegral.integral_mono_on_of_le_Ioo t12 iX (iU.add intervalIntegrable_const
          (g := fun _ => Cc * h + 4*δ*v)) fun t mt => by
        have k := abs_le.1 (key (2*δ) (by linarith) (by linarith) t (Ioo_subset_Ioc_self mt))
        have s := shiftU t
        linarith [k.1]
      rw [intervalIntegral.integral_add iU intervalIntegrable_const, intervalIntegral.integral_const,
        smul_eq_mul] at this
      exact this
    have D : (∫ t in t1..t2, ∫ x in x1..x2, Av T M V W h (-(3*δ)) n t x)
        ≤ box T M V W n t1 t2 x1 x2 + (t2 - t1) * (Cc * h + 6*δ*v) := by
      have := intervalIntegral.integral_mono_on_of_le_Ioo t12 iD (iX.add intervalIntegrable_const
          (g := fun _ => Cc * h + 6*δ*v)) fun t mt => by
        have k := abs_le.1 (key (-(3*δ)) (by linarith) (by linarith) t (Ioo_subset_Ioc_self mt))
        have s := shiftD t
        linarith [k.2]
      rw [intervalIntegral.integral_add iX intervalIntegrable_const, intervalIntegral.integral_const,
        smul_eq_mul] at this
      exact this
    have e1 : area * -(h*v*v/4 + δ*v) = -(area * (h*v*v/4 + δ*v)) := by ring
    constructor
    · linarith
    · linarith
  -- let delta, h -> 0
  refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
  set A := (t2 - t1) * (x2 - x1) with hA
  have A0 : 0 ≤ A := mul_nonneg (sub_nonneg.2 t12) (sub_nonneg.2 x12)
  set B := A * (2*v + v*v + v) + (t2 - t1) * (Cc + 6*v) + 1 with hB
  have B0 : 0 < B := by
    have h1 : 0 ≤ A * (2*v + v*v + v) := mul_nonneg A0 (by nlinarith [g0.le, mul_nonneg g0.le g0.le])
    have h2 : 0 ≤ (t2 - t1) * (Cc + 6*v) := mul_nonneg (sub_nonneg.2 t12) (by linarith [g0.le])
    linarith
  set δ := min (min (x1/7) ((1 - x2)/7)) (ε/(2*B)) with hδ
  have δ0 : 0 < δ := lt_min (lt_min (by linarith) (by linarith [x21])) (div_pos ε0 (by positivity))
  have δ1 : δ ≤ x1/7 := (min_le_left _ _).trans (min_le_left _ _)
  have δ2 : δ ≤ (1 - x2)/7 := (min_le_left _ _).trans (min_le_right _ _)
  have δ3 : δ ≤ ε/(2*B) := min_le_right _ _
  set h := min (min (t1/2) (δ/v)) δ with hh
  have h0 : 0 < h := lt_min (lt_min (half_pos t10) (div_pos δ0 g0)) δ0
  have h1 : h < t1 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have h2 : h * v ≤ δ := by
    have : h ≤ δ/v := (min_le_left _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ g0] at this
  have h3 : h ≤ δ := min_le_right _ _
  have Bδ : B * δ ≤ ε/2 := by
    have := mul_le_mul_of_nonneg_left δ3 B0.le
    have e : B * (ε/(2*B)) = ε/2 := by field_simp
    linarith
  filter_upwards [est δ h δ0 h0 h1 h2 (by linarith) (by linarith) (ε/4) (by linarith)] with n hn
  rw [Real.dist_eq, abs_lt]
  have q1 : h*v*v/4 ≤ δ*(v*v) := by
    have := mul_le_mul_of_nonneg_right h3 (mul_nonneg g0.le g0.le)
    have := mul_nonneg h0.le (mul_nonneg g0.le g0.le)
    nlinarith
  have q2 := mul_le_mul_of_nonneg_left h3 Cc0
  have P1 : A * (2*δ*v) ≤ A * (2*v + v*v + v) * δ := by
    have : 2*δ*v ≤ (2*v + v*v + v) * δ := by
      have := mul_nonneg (mul_nonneg g0.le g0.le) δ0.le
      have := mul_nonneg g0.le δ0.le
      nlinarith
    have := mul_le_mul_of_nonneg_left this A0
    linarith
  have P2 : A * (h*v*v/4 + δ*v) ≤ A * (2*v + v*v + v) * δ := by
    have : h*v*v/4 + δ*v ≤ (2*v + v*v + v) * δ := by
      have := mul_nonneg g0.le δ0.le
      nlinarith
    have := mul_le_mul_of_nonneg_left this A0
    linarith
  have P3 : (t2 - t1) * (Cc * h + 4*δ*v) ≤ (t2 - t1) * (Cc + 6*v) * δ := by
    have : Cc * h + 4*δ*v ≤ (Cc + 6*v) * δ := by
      have := mul_nonneg g0.le δ0.le
      nlinarith
    have := mul_le_mul_of_nonneg_left this (sub_nonneg.2 t12)
    linarith
  have P4 : (t2 - t1) * (Cc * h + 6*δ*v) ≤ (t2 - t1) * (Cc + 6*v) * δ := by
    have : Cc * h + 6*δ*v ≤ (Cc + 6*v) * δ := by nlinarith
    have := mul_le_mul_of_nonneg_left this (sub_nonneg.2 t12)
    linarith
  have tot : A * (2*v + v*v + v) * δ + (t2 - t1) * (Cc + 6*v) * δ ≤ ε/2 := by
    have e : B * δ = A * (2*v + v*v + v) * δ + (t2 - t1) * (Cc + 6*v) * δ + δ := by rw [hB]; ring
    linarith
  constructor
  · linarith [hn.2]
  · linarith [hn.1]

include Mlim in
/-- p_N -> z at every point where the planner's minimiser is unique -/
theorem pointwise (H : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), Final g T M V W t x)
    {t x : ℝ} (t0 : 0 < t) (tT : t < T) (x0 : 0 < x) (x1 : x < 1) (u : PLAN.ymin g t x = PLAN.ymax g t x) :
    Tendsto (fun n => pN T M V W n t x) atTop (𝓝 (PLAN.zval g t x)) := by
  have C := cost d β0 sys
  have g0 : 0 < g 0 := d.pos 0 ⟨le_rfl, zero_le_one⟩
  set v := g 0 with hv
  set z := PLAN.zval g t x with hz
  have z0 : 0 ≤ z := by rw [hz]; exact (PLAN.zval_pos C t0).le
  have zv : z ≤ v := by
    have := PLAN.zval_bd C t x
    rw [← hz, abs_of_nonneg z0] at this; exact this
  set Cc := v * v/2 + v * (v + β * v) with hCc
  have Cc0 : 0 ≤ Cc := by
    have := mul_nonneg β0 g0.le
    have := mul_nonneg g0.le (add_nonneg g0.le this)
    have := mul_nonneg g0.le g0.le
    linarith
  have cont : ContinuousAt (fun q : ℝ × ℝ => q.2 * PLAN.zval g q.1 q.2) (t, x) :=
    continuousAt_snd.mul (zval_cont C t0 x0 x1 u)
  refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
  -- choose the size of the box
  have pick : ∃ η > 0, η < t/2 ∧ η < x/2 ∧ x + η < 1 ∧ t + η < T ∧ η < 1 ∧
      (∀ a b : ℝ, |a - t| ≤ η → |b - x| ≤ η → |b * PLAN.zval g a b - x * z| ≤ ε * x/8) ∧
      (η * v ≤ ε * x/8) ∧ Cc * η ≤ ε/8 := by
    have he : 0 < ε * x/8 := by positivity
    obtain ⟨δ, δ0, h⟩ := Metric.continuousAt_iff.1 cont _ he
    set η := min (min (min (t/4) (x/4)) (min ((1-x)/2) ((T-t)/2)))
      (min (min (δ/2) (1/2)) (min (ε * x/(8*v)) (ε/(8*(Cc+1))))) with hη
    have η0 : 0 < η := lt_min (lt_min (lt_min (by linarith) (by linarith))
      (lt_min (by linarith) (by linarith))) (lt_min (lt_min (by linarith) (by norm_num))
      (lt_min (div_pos (mul_pos ε0 x0) (by positivity)) (div_pos ε0 (by positivity))))
    have a1 : η ≤ t/4 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have a2 : η ≤ x/4 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have a3 : η ≤ (1-x)/2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have a4 : η ≤ (T-t)/2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have a5 : η ≤ δ/2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have a6 : η ≤ 1/2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have a7 : η ≤ ε * x/(8*v) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have a8 : η ≤ ε/(8*(Cc+1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨η, η0, by linarith, by linarith, by linarith, by linarith, by linarith, fun a b ha hb => ?_, ?_, ?_⟩
    · have : dist (a, b) (t, x) < δ := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        exact ⟨by linarith, by linarith⟩
      have := h this
      rw [Real.dist_eq] at this
      exact this.le
    · rw [le_div_iff₀ (by positivity)] at a7
      linarith
    · rw [le_div_iff₀ (by positivity)] at a8
      nlinarith
  obtain ⟨η, η0, et, ex, ex1, eT, e1, near, ev, eC⟩ := pick
  have η2 : 0 < η^2 := pow_pos η0 2
  have η2η : η^2 ≤ η := by nlinarith
  have t1 : t - η^2 ≤ t := by linarith
  have t10 : 0 < t - η^2 := by linarith
  have tT' : t ≤ T := tT.le
  have L1 := box_lim d β0 T0 sys Mlim H t10 t1 tT' (show 0 < x - η by linarith) (show x - η ≤ x by linarith) x1
  have L2 := box_lim d β0 T0 sys Mlim H t10 t1 tT' x0 (show x ≤ x + η by linarith) ex1
  -- bounds of the limit boxes
  have Zm : Measurable (Function.uncurry fun a b => b * PLAN.zval g a b) := measurable_snd.mul (PLAN.zval_meas C)
  have lim : ∀ a b, x - η ≤ a → a ≤ b → b ≤ x + η → b - a = η →
      |(∫ s in (t - η^2)..t, ∫ y in a..b, y * PLAN.zval g s y) - η^2 * (η * (x * z))| ≤ η^2 * (η * (ε * x/8)) := by
    intro a b al ab bu len
    have Zb : ∀ s, ∀ y ∈ Ioc a b, |y * PLAN.zval g s y| ≤ v := by
      intro s y hy
      have y0 : 0 ≤ y := by linarith [hy.1]
      rw [abs_mul, abs_of_nonneg y0]
      have := mul_le_mul (show y ≤ 1 by linarith [hy.2]) (PLAN.zval_bd C s y) (abs_nonneg _) zero_le_one
      rwa [one_mul, ← hv] at this
    have i := iter_int Zm ab Zb
    have it : IntervalIntegrable (fun s => ∫ y in a..b, y * PLAN.zval g s y) volume (t - η^2) t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t1]
      exact IntegrableOn.of_bound measure_Ioc_lt_top i.1.aestronglyMeasurable (v * (b - a)) (ae_of_all _ i.2.1)
    have inner : ∀ s ∈ uIoc (t - η^2) t,
        ‖(∫ y in a..b, y * PLAN.zval g s y) - η * (x * z)‖ ≤ η * (ε * x/8) := by
      intro s hs
      rw [uIoc_of_le t1] at hs
      have e : (∫ y in a..b, y * PLAN.zval g s y) - η * (x * z)
          = ∫ y in a..b, (y * PLAN.zval g s y - x * z) := by
        rw [intervalIntegral.integral_sub (i.2.2 s) intervalIntegrable_const, intervalIntegral.integral_const,
          smul_eq_mul, len]
      rw [e]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := ε * x/8)
        (f := fun y => y * PLAN.zval g s y - x * z) fun y hy => by
          rw [uIoc_of_le ab] at hy
          rw [Real.norm_eq_abs]
          refine near s y (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
            (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      rwa [abs_of_nonneg (sub_nonneg.2 ab), len, mul_comm (ε * x/8)] at this
    have out := intervalIntegral.norm_integral_le_of_norm_le_const inner
    rw [intervalIntegral.integral_sub it intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul,
      Real.norm_eq_abs, sub_sub_cancel, abs_of_pos η2] at out
    linarith
  have l1 := abs_le.1 (lim (x - η) x le_rfl (by linarith) (by linarith) (by ring))
  have l2 := abs_le.1 (lim x (x + η) (by linarith) (by linarith) le_rfl (by ring))
  set m := η^2 * η with hm
  have m0 : 0 < m := mul_pos η2 η0
  have small : 0 < m * (ε * x/8) := by positivity
  filter_upwards [L1.eventually_lt_const (lt_add_of_pos_right _ small),
    L2.eventually_const_lt (sub_lt_self _ small), Mlim.eventually_gt_atTop 0] with n b1 b2 Mn
  set p := pN T M V W n t x with hp
  have pr := pN_rng d β0 T0 sys n t x
  rw [← hp, ← hv] at pr
  -- compare p with the box
  have boxi : ∀ a b, x - η ≤ a → a ≤ b → b ≤ x + η →
      IntervalIntegrable (fun s => ∫ y in a..b, y * pN T M V W n s y) volume (t - η^2) t ∧
      IntervalIntegrable (fun s => ∫ y in a..b, pN T M V W n s y) volume (t - η^2) t ∧
      ∀ s, (a * ∫ y in a..b, pN T M V W n s y) ≤ (∫ y in a..b, y * pN T M V W n s y) ∧
        (∫ y in a..b, y * pN T M V W n s y) ≤ b * ∫ y in a..b, pN T M V W n s y := by
    intro a b al ab bu
    have a0 : 0 ≤ a := by linarith
    have mk : ∀ F : ℝ → ℝ → ℝ, Measurable (Function.uncurry F) → (∀ s, ∀ y ∈ Ioc a b, |F s y| ≤ v) →
        IntervalIntegrable (fun s => ∫ y in a..b, F s y) volume (t - η^2) t := by
      intro F Fm Fb
      have i := iter_int Fm ab Fb
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t1]
      exact IntegrableOn.of_bound measure_Ioc_lt_top i.1.aestronglyMeasurable (v * (b - a)) (ae_of_all _ i.2.1)
    refine ⟨mk _ (measurable_snd.mul (pN_meas d β0 T0 sys n)) (fun s y hy => ?_),
      mk _ (pN_meas d β0 T0 sys n) (fun s y _ => ?_), fun s => ?_⟩
    · have y0 : 0 ≤ y := a0.trans hy.1.le
      have q := pN_rng d β0 T0 sys n s y
      rw [abs_of_nonneg (mul_nonneg y0 q.1)]
      have := mul_le_mul (show y ≤ 1 by linarith [hy.2]) q.2 q.1 zero_le_one
      rwa [one_mul, ← hv] at this
    · have q := pN_rng d β0 T0 sys n s y
      rw [abs_of_nonneg q.1]; exact q.2
    · have i1 := pN_ii d β0 T0 sys n s a b
      have i2 : IntervalIntegrable (fun y => y * pN T M V W n s y) volume a b :=
        i1.continuousOn_mul continuous_id.continuousOn
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      exact ⟨intervalIntegral.integral_mono_on ab (i1.const_mul a) i2 fun y hy =>
          mul_le_mul_of_nonneg_right hy.1 (pN_rng d β0 T0 sys n s y).1,
        intervalIntegral.integral_mono_on ab i2 (i1.const_mul b) fun y hy =>
          mul_le_mul_of_nonneg_right hy.2 (pN_rng d β0 T0 sys n s y).1⟩
  have lip : ∀ a b, x - η ≤ a → a ≤ b → b ≤ x + η → ∀ s ∈ Ioo (t - η^2) t,
      |(∫ y in a..b, pN T M V W n s y) - ∫ y in a..b, pN T M V W n t y| ≤ Cc * η^2 := by
    intro a b al ab bu s hs
    have h := L1_lip d β0 T0 sys n Mn (t := s) (t' := t) (a := a) (b := b)
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨t0.le, tT'⟩ (by linarith) ab (by linarith)
    refine h.trans ?_
    rw [← hv, ← hCc]
    refine mul_le_mul_of_nonneg_left ?_ Cc0
    rw [abs_sub_comm, abs_of_pos (by linarith [hs.2] : 0 < t - s)]
    linarith [hs.1]
  have upper : η^2 * (η * p) ≤ (∫ s in (t - η^2)..t, ∫ y in (x - η)..x, y * pN T M V W n s y)/(x - η)
      + η^2 * (Cc * η^2) := by
    obtain ⟨iy, ip, cmp⟩ := boxi (x - η) x le_rfl (by linarith) (by linarith)
    have at_t : η * p ≤ ∫ y in (x - η)..x, pN T M V W n t y := by
      have := intervalIntegral.integral_mono_on (show x - η ≤ x by linarith) (intervalIntegrable_const (c := p))
        (pN_ii d β0 T0 sys n t _ _) fun y hy => pN_anti d β0 T0 sys n t hy.2
      rwa [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at this
    have xe : 0 < x - η := by linarith
    have each : ∀ s ∈ Ioo (t - η^2) t, η * p ≤ (∫ y in (x - η)..x, y * pN T M V W n s y)/(x - η) + Cc * η^2 := by
      intro s hs
      have l := abs_le.1 (lip (x - η) x le_rfl (by linarith) (by linarith) s hs)
      have c := (cmp s).1
      have : (∫ y in (x - η)..x, pN T M V W n s y) ≤ (∫ y in (x - η)..x, y * pN T M V W n s y)/(x - η) := by
        rw [le_div_iff₀ xe, mul_comm]; exact c
      linarith [l.1]
    have := intervalIntegral.integral_mono_on_of_le_Ioo t1 (intervalIntegrable_const (c := η * p))
      ((iy.div_const (x - η)).add (intervalIntegrable_const (c := Cc * η^2))) each
    rw [intervalIntegral.integral_add (iy.div_const _) intervalIntegrable_const, intervalIntegral.integral_const,
      intervalIntegral.integral_const, intervalIntegral.integral_div, smul_eq_mul, smul_eq_mul,
      sub_sub_cancel] at this
    exact this
  have lower : (∫ s in (t - η^2)..t, ∫ y in x..(x + η), y * pN T M V W n s y)/(x + η)
      ≤ η^2 * (η * p) + η^2 * (Cc * η^2) := by
    obtain ⟨iy, ip, cmp⟩ := boxi x (x + η) (by linarith) (by linarith) le_rfl
    have at_t : ∫ y in x..(x + η), pN T M V W n t y ≤ η * p := by
      have := intervalIntegral.integral_mono_on (show x ≤ x + η by linarith) (pN_ii d β0 T0 sys n t _ _)
        (intervalIntegrable_const (c := p)) fun y hy => pN_anti d β0 T0 sys n t hy.1
      rwa [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at this
    have xe : 0 < x + η := by linarith
    have each : ∀ s ∈ Ioo (t - η^2) t, (∫ y in x..(x + η), y * pN T M V W n s y)/(x + η) ≤ η * p + Cc * η^2 := by
      intro s hs
      have l := abs_le.1 (lip x (x + η) (by linarith) (by linarith) le_rfl s hs)
      have c := (cmp s).2
      have : (∫ y in x..(x + η), y * pN T M V W n s y)/(x + η) ≤ ∫ y in x..(x + η), pN T M V W n s y := by
        rw [div_le_iff₀ xe, mul_comm]; exact c
      linarith [l.2]
    have := intervalIntegral.integral_mono_on_of_le_Ioo t1 (iy.div_const (x + η))
      (intervalIntegrable_const (c := η * p + Cc * η^2)) each
    rw [intervalIntegral.integral_const, intervalIntegral.integral_div, smul_eq_mul, sub_sub_cancel] at this
    linarith
  unfold box at b1 b2
  have xe : 0 < x - η := by linarith
  have xp : 0 < x + η := by linarith
  have U : η * p * (x - η) ≤ η * (x * z) + η * (ε * x/4) + Cc * η^2 * (x - η) := by
    set I := ∫ s in (t - η^2)..t, ∫ y in (x - η)..x, y * pN T M V W n s y with hI
    have h1 : η^2 * (η * p) * (x - η) ≤ I + η^2 * (Cc * η^2) * (x - η) := by
      have := mul_le_mul_of_nonneg_right upper xe.le
      rwa [add_mul, div_mul_cancel₀ _ xe.ne'] at this
    have h2 : I ≤ η^2 * (η * (x * z)) + η^2 * (η * (ε * x/4)) := by
      have e : m * (ε * x/8) = η^2 * (η * (ε * x/8)) := by rw [hm]; ring
      have e2 : η^2 * (η * (ε * x/4)) = η^2 * (η * (ε * x/8)) + η^2 * (η * (ε * x/8)) := by ring
      linarith [l1.2]
    refine le_of_mul_le_mul_left ?_ η2
    nlinarith
  have D : η * (x * z) - η * (ε * x/4) ≤ (η * p + Cc * η^2) * (x + η) := by
    set I := ∫ s in (t - η^2)..t, ∫ y in x..(x + η), y * pN T M V W n s y with hI
    have h1 : I ≤ (η^2 * (η * p) + η^2 * (Cc * η^2)) * (x + η) := by
      rwa [div_le_iff₀ xp] at lower
    have h2 : η^2 * (η * (x * z)) - η^2 * (η * (ε * x/4)) ≤ I := by
      have e : m * (ε * x/8) = η^2 * (η * (ε * x/8)) := by rw [hm]; ring
      have e2 : η^2 * (η * (ε * x/4)) = η^2 * (η * (ε * x/8)) + η^2 * (η * (ε * x/8)) := by ring
      linarith [l2.1]
    refine le_of_mul_le_mul_left ?_ η2
    nlinarith
  have U' : p * (x - η) ≤ x * z + ε * x/4 + Cc * η * (x - η) := by
    refine le_of_mul_le_mul_left ?_ η0
    nlinarith
  have D' : x * z - ε * x/4 ≤ (p + Cc * η) * (x + η) := by
    refine le_of_mul_le_mul_left ?_ η0
    nlinarith
  have pηv : p * η ≤ ε * x/8 := by
    have := mul_le_mul_of_nonneg_right pr.2 η0.le
    linarith
  have Cx : Cc * η * (x - η) ≤ ε * x/8 := by
    have := mul_le_mul eC (show x - η ≤ x by linarith) xe.le (by linarith : (0:ℝ) ≤ ε/8)
    linarith
  have Cx2 : Cc * η * (x + η) ≤ ε * x/4 := by
    have := mul_le_mul eC (show x + η ≤ 2*x by linarith) xp.le (by linarith : (0:ℝ) ≤ ε/8)
    linarith
  have εx : 0 < ε * x := mul_pos ε0 x0
  rw [Real.dist_eq, abs_lt]
  have e1' : (p - z) * x ≤ ε * x/2 := by nlinarith
  have e2' : -(ε * x * (5/8)) ≤ (p - z) * x := by nlinarith
  constructor
  · have : -ε * x < (p - z) * x := by linarith
    exact lt_of_mul_lt_mul_right this x0.le
  · have : (p - z) * x < ε * x := by linarith
    exact lt_of_mul_lt_mul_right this x0.le

include Mlim in
/-- **Theorem (paths)**: if for almost every (t,x) the final share converges in probability to the planner's, then
p_N -> z in L^1((0,T) x (0,1)) -/
theorem path_L1 (H : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), Final g T M V W t x) :
    Tendsto (fun n => ∫ t in (0:ℝ)..T, ∫ x in (0:ℝ)..1, |pN T M V W n t x - PLAN.zval g t x|) atTop (𝓝 0) := by
  have C := cost d β0 sys
  have g0 : 0 < g 0 := d.pos 0 ⟨le_rfl, zero_le_one⟩
  have Dm : ∀ n, Measurable (Function.uncurry fun t x => |pN T M V W n t x - PLAN.zval g t x|) := fun n =>
    ((pN_meas d β0 T0 sys n).sub (PLAN.zval_meas C)).norm
  have Db : ∀ n t x, |pN T M V W n t x - PLAN.zval g t x| ≤ g 0 + g 0 := fun n t x => by
    have p := pN_rng d β0 T0 sys n t x
    refine (abs_sub _ _).trans (add_le_add ?_ (PLAN.zval_bd C _ _))
    rw [abs_of_nonneg p.1]; exact p.2
  have Dbb : ∀ n t x, |(|pN T M V W n t x - PLAN.zval g t x|)| ≤ g 0 + g 0 := fun n t x => by
    rw [abs_abs]; exact Db n t x
  have inner : ∀ t, 0 < t → t < T →
      Tendsto (fun n => ∫ x in (0:ℝ)..1, |pN T M V W n t x - PLAN.zval g t x|) atTop (𝓝 0) := by
    intro t t0 tT
    have uq : ∀ᵐ x : ℝ, x ∈ Ioo (0:ℝ) 1 → PLAN.ymin g t x = PLAN.ymax g t x := by
      rw [ae_iff]
      refine measure_mono_null (fun x hx => ?_) ((countable_two C t0).measure_zero volume)
      rw [mem_setOf_eq, Classical.not_imp] at hx
      exact hx
    have ne1 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by rw [ae_iff]; simp
    have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume) (a := 0) (b := 1)
      (l := atTop) (F := fun n x => |pN T M V W n t x - PLAN.zval g t x|) (f := fun _ => (0:ℝ))
      (fun _ => g 0 + g 0)
      (Eventually.of_forall fun n => ((Dm n).comp measurable_prodMk_left).aestronglyMeasurable)
      (Eventually.of_forall fun n => ae_of_all _ fun x _ => by
        rw [Real.norm_eq_abs, abs_abs]; exact Db n t x)
      intervalIntegrable_const
      (by
        filter_upwards [uq, ne1] with x u x1 hx
        rw [uIoc_of_le zero_le_one] at hx
        have m : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1, lt_of_le_of_ne hx.2 x1⟩
        have p := pointwise d β0 T0 sys Mlim H t0 tT m.1 m.2 (u m)
        have := (p.sub_const (PLAN.zval g t x)).abs
        rwa [sub_self, abs_zero] at this)
    rwa [intervalIntegral.integral_zero] at this
  have neT : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ T := by rw [ae_iff]; simp
  have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume) (a := 0) (b := T)
    (l := atTop) (F := fun n t => ∫ x in (0:ℝ)..1, |pN T M V W n t x - PLAN.zval g t x|) (f := fun _ => (0:ℝ))
    (fun _ => (g 0 + g 0) * (1 - 0))
    (Eventually.of_forall fun n =>
      (iter_int (Dm n) zero_le_one fun t x _ => Dbb n t x).1.aestronglyMeasurable)
    (Eventually.of_forall fun n => ae_of_all _ fun t _ => by
      rw [Real.norm_eq_abs]
      exact (iter_int (Dm n) zero_le_one fun t x _ => Dbb n t x).2.1 t)
    intervalIntegrable_const
    (by
      filter_upwards [neT] with t ne ht
      rw [uIoc_of_le T0.le] at ht
      exact inner t ht.1 (lt_of_le_of_ne ht.2 ne))
  rwa [intervalIntegral.integral_zero] at this

end main

end PATH

#print axioms PATH.conc
#print axioms PATH.box_lim
#print axioms PATH.pointwise
#print axioms PATH.path_L1
