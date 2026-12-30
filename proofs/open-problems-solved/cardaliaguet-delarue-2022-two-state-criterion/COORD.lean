/- COORD.lean: SIGN.md, Theorem 1 (i) and Theorem 2: a cost difference which changes sign, players move both
ways. The finite game does not follow the planner. Imports L9's MZPLAN (planner) only; `touch` and `ode_global`
are copied from L21's OPENA.lean. -/
import MZPLAN

set_option linter.all false
set_option maxHeartbeats 1000000

namespace COORD

open Set Real Finset Filter MeasureTheory Exit
open scoped Topology NNReal

lemma touch {ι : Type*} [Finite ι] {T : ℝ} (f : ι → ℝ → ℝ) (cont : ∀ i, ContinuousOn (f i) (Icc 0 T))
    (h0 : ∀ i, 0 < f i 0)
    (step : ∀ t ∈ Ioc 0 T, ∀ i, f i t = 0 → (∀ j, 0 ≤ f j t) → ∃ D, 0 < D ∧ HasDerivWithinAt (f i) D (Iic t) t) :
    ∀ i, ∀ t ∈ Icc 0 T, 0 < f i t := by
  intro i1 t1 ht1
  by_contra bad
  set S : Set ℝ := ⋃ i, Icc 0 T ∩ f i ⁻¹' Iic 0 with hS
  have Sc : IsClosed S := isClosed_iUnion_of_finite fun i =>
    (cont i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have Sne : S.Nonempty := ⟨t1, mem_iUnion.2 ⟨i1, ht1, not_lt.1 bad⟩⟩
  have Sb : BddBelow S := ⟨0, fun u hu => by
    obtain ⟨i, hi, -⟩ := mem_iUnion.1 hu
    exact hi.1⟩
  obtain ⟨i, hI, hf⟩ := mem_iUnion.1 (Sc.csInf_mem Sne Sb)
  set t0 := sInf S with ht0
  have t0p : 0 < t0 := by
    refine lt_of_le_of_ne hI.1 fun e => ?_
    have h : f i t0 ≤ 0 := hf
    rw [← e] at h
    exact absurd h (not_le.2 (h0 i))
  have before : ∀ u ∈ Ico 0 t0, ∀ j, 0 < f j u := by
    intro u hu j
    by_contra h
    have : u ∈ S := mem_iUnion.2 ⟨j, ⟨hu.1, hu.2.le.trans hI.2⟩, not_lt.1 h⟩
    exact absurd (csInf_le Sb this) (not_le.2 hu.2)
  have nonneg : ∀ j, 0 ≤ f j t0 := by
    intro j
    have c : ContinuousWithinAt (f j) (Ico 0 t0) t0 :=
      ((cont j) t0 hI).mono fun u hu => ⟨hu.1, hu.2.le.trans hI.2⟩
    have ne : (𝓝[Ico 0 t0] t0).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico t0p.ne]
      exact ⟨t0p.le, le_rfl⟩
    exact ge_of_tendsto c (eventually_nhdsWithin_of_forall fun u hu => (before u hu j).le)
  have z : f i t0 = 0 := le_antisymm hf (nonneg i)
  obtain ⟨D, D0, hD⟩ := step t0 ⟨t0p, hI.2⟩ i z nonneg
  have sl := hasDerivWithinAt_iff_tendsto_slope.1 hD
  rw [Iic_diff_right] at sl
  have ev : ∀ᶠ u in 𝓝[<] t0, 0 < slope (f i) t0 u := sl.eventually (eventually_gt_nhds D0)
  have ev2 : ∀ᶠ u in 𝓝[<] t0, u ∈ Ioo 0 t0 := Ioo_mem_nhdsLT t0p
  obtain ⟨u, su, hu⟩ := (ev.and ev2).exists
  rw [slope_def_field, z, sub_zero] at su
  have neg : f i u < 0 := by
    by_contra h
    exact absurd su (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (not_lt.1 h) (by linarith [hu.2])))
  exact absurd (before u ⟨hu.1.le, hu.2⟩ i) (not_lt.2 neg.le)

/-- a derivative within [0,T] is a left derivative at every t in (0,T] -/
lemma left {f : ℝ → ℝ} {D T t : ℝ} (ht : t ∈ Ioc 0 T) (h : HasDerivWithinAt f D (Icc 0 T) t) :
    HasDerivWithinAt f D (Iic t) t :=
  h.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem ht)

/-- global solutions for a right side which is Lipschitz in y -/
theorem ode_global {ι : Type*} [Fintype ι] {T : ℝ} (T0 : 0 ≤ T) (F : ℝ → (ι → ℝ) → (ι → ℝ)) (K c : ℝ≥0)
    (lip : ∀ t ∈ Icc 0 T, LipschitzWith K (F t)) (cont : ∀ y, ContinuousOn (fun t => F t y) (Icc 0 T))
    (F0 : ∀ t ∈ Icc 0 T, ‖F t 0‖ ≤ c) (y0 : ι → ℝ) :
    ∃ y : ℝ → ι → ℝ, y 0 = y0 ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt y (F t (y t)) (Icc 0 T) t := by
  set R : ℝ := gronwallBound ‖y0‖ K c T + 1 with hR
  have gm : Monotone (gronwallBound ‖y0‖ (K:ℝ) c) := gronwallBound_mono (norm_nonneg _) c.2 K.2
  have g0 : 0 ≤ gronwallBound ‖y0‖ K c T := by
    have := gm T0
    rw [gronwallBound_x0] at this
    exact (norm_nonneg _).trans this
  have R0 : 0 ≤ R := by linarith
  set cl : (ι → ℝ) → (ι → ℝ) := fun y i => max (-R) (min R (y i)) with hcl
  have clip1 : ∀ a b : ℝ, |max (-R) (min R a) - max (-R) (min R b)| ≤ |a - b| := fun a b => by
    have h1 := abs_max_sub_max_le_max (-R) (min R a) (-R) (min R b)
    have h2 := abs_min_sub_min_le_max R a R b
    simp only [sub_self, abs_zero] at h1 h2
    rw [max_eq_right (abs_nonneg (min R a - min R b))] at h1
    rw [max_eq_right (abs_nonneg (a - b))] at h2
    exact h1.trans h2
  have cl1 : LipschitzWith 1 cl := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [NNReal.coe_one, one_mul]
    refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
    refine le_trans ?_ (dist_le_pi_dist a b i)
    rw [Real.dist_eq, Real.dist_eq]
    exact clip1 _ _
  have clR : ∀ y, ‖cl y‖ ≤ R := fun y => (pi_norm_le_iff_of_nonneg R0).2 fun i => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have cl0 : cl 0 = 0 := by
    funext i; simp only [hcl, Pi.zero_apply, min_eq_right R0, max_eq_right (neg_nonpos.2 R0)]
  have cln : ∀ y, ‖cl y‖ ≤ ‖y‖ := fun y => by
    have := cl1.dist_le_mul y 0
    rwa [cl0, dist_zero_right, NNReal.coe_one, one_mul, dist_zero_right] at this
  have gr : ∀ t ∈ Icc 0 T, ∀ y, ‖F t (cl y)‖ ≤ K * ‖cl y‖ + c := fun t ht y => by
    have h1 := (lip t ht).dist_le_mul (cl y) 0
    rw [dist_eq_norm, dist_zero_right] at h1
    have h2 := norm_le_norm_add_norm_sub' (F t (cl y)) (F t 0)
    linarith [F0 t ht]
  set B : ℝ≥0 := ⟨K * R + c, by positivity⟩ with hB
  have pl : IsPicardLindelof (fun t y => F t (cl y)) (tmin := 0) (tmax := T) ⟨0, le_rfl, T0⟩ y0
      (B * T.toNNReal) 0 B K := by
    refine ⟨fun t ht => ?_, fun x _ => cont _, fun t ht x _ => ?_, ?_⟩
    · exact (mul_one K ▸ (lip t ht).comp cl1).lipschitzOnWith
    · refine (gr t ht x).trans ?_
      show (K:ℝ) * ‖cl x‖ + c ≤ K * R + c
      gcongr
      exact clR x
    · simp [Real.coe_toNNReal _ T0, max_eq_left T0]
  obtain ⟨u, u0, ud⟩ := IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀ pl
  have bound : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ gronwallBound ‖y0‖ K c (t - 0) := by
    refine norm_le_gronwallBound_of_norm_deriv_right_le (f' := fun t => F t (cl (u t)))
      (fun t ht => (ud t ht).continuousWithinAt) (fun t ht => ?_) (by rw [u0]) (fun t ht => ?_)
    · exact (ud t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
    · refine (gr t (Ico_subset_Icc_self ht) _).trans ?_
      gcongr
      exact cln _
  refine ⟨u, u0, fun t ht => ?_⟩
  have le : ‖u t‖ ≤ R := by
    have h1 := bound t ht
    rw [sub_zero] at h1
    linarith [gm ht.2]
  have e : cl (u t) = u t := by
    funext i
    have h1 := (norm_le_pi_norm (u t) i).trans le
    rw [Real.norm_eq_abs, abs_le] at h1
    simp only [hcl, min_eq_right h1.2, max_eq_right h1.1]
  have d := ud t ht
  rwa [e] at d

/-! ## 1. The two-way system (N) -/

noncomputable def pos (a : ℝ) : ℝ := max a 0
lemma pos_nonneg (a : ℝ) : 0 ≤ pos a := le_max_right _ _
lemma pos_of_nonpos {a : ℝ} (h : a ≤ 0) : pos a = 0 := max_eq_right h
lemma pos_mono {a b : ℝ} (h : a ≤ b) : pos a ≤ pos b := max_le_max h le_rfl

/-- right side of (N) for V (a player in G seeing i others in S); v, w are the values at the sites -/
noncomputable def FV (M : ℕ) (v w : ℕ → ℝ) (i : ℕ) : ℝ :=
  -(pos (v i - w i))^2/2 + (i:ℝ) * pos (w (i-1) - v (i-1)) * (v (i-1) - v i)
    + ((M:ℝ) - i) * pos (v i - w i) * (v (i+1) - v i)
/-- the same for W (a player in S) -/
noncomputable def FW (M : ℕ) (v w : ℕ → ℝ) (i : ℕ) : ℝ :=
  -(pos (w i - v i))^2/2 + (i:ℝ) * pos (w i - v i) * (w (i-1) - w i)
    + ((M:ℝ) - i) * pos (v (i+1) - w (i+1)) * (w (i+1) - w i)

/-- value of the data at i/M -/
noncomputable def gi (g : ℝ → ℝ) (M i : ℕ) : ℝ := g ((i:ℝ)/M)

/-- a solution of (N) on [0,T] with the split beta: V_i(0) = -beta g(i/M), W_i(0) = (1-beta) g(i/M) -/
structure Red (β T : ℝ) (g : ℝ → ℝ) (M : ℕ) (V W : ℕ → ℝ → ℝ) : Prop where
  Veq : ∀ i ≤ M, ∀ t ∈ Icc 0 T, HasDerivWithinAt (V i) (FV M (fun n => V n t) (fun n => W n t) i) (Icc 0 T) t
  Weq : ∀ i ≤ M, ∀ t ∈ Icc 0 T, HasDerivWithinAt (W i) (FW M (fun n => V n t) (fun n => W n t) i) (Icc 0 T) t
  V0 : ∀ i ≤ M, V i 0 = -β * gi g M i
  W0 : ∀ i ≤ M, W i 0 = (1-β) * gi g M i

variable {β T B : ℝ} {g : ℝ → ℝ} {M : ℕ} {V W : ℕ → ℝ → ℝ}

lemma mem01 {n : ℕ} (nM : n ≤ M) : (n:ℝ)/M ∈ Icc (0:ℝ) 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast nM) (Nat.cast_nonneg _)⟩
lemma gi_anti (ga : AntitoneOn g (Icc 0 1)) {a b : ℕ} (ab : a ≤ b) (bM : b ≤ M) : gi g M b ≤ gi g M a :=
  ga (mem01 (ab.trans bM)) (mem01 bM) (div_le_div_of_nonneg_right (by exact_mod_cast ab) (Nat.cast_nonneg _))

/-- the bound of the data -/
noncomputable def Bd (β : ℝ) (g : ℝ → ℝ) : ℝ := (1-β) * max |g 0| |g 1|

lemma data_bounds (ga : AntitoneOn g (Icc 0 1)) (β0 : β ≤ 0) {i : ℕ} (iM : i ≤ M) :
    |-β * gi g M i| ≤ Bd β g ∧ |(1-β) * gi g M i| ≤ Bd β g := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have a : gi g M i ≤ g 0 := ga h0 (mem01 iM) (mem01 iM).1
  have b : g 1 ≤ gi g M i := ga (mem01 iM) h1 (mem01 iM).2
  have c : |gi g M i| ≤ max |g 0| |g 1| := by
    rw [abs_le]
    constructor
    · have := neg_abs_le (g 1); have := le_max_right |g 0| |g 1|; linarith
    · have := le_abs_self (g 0); have := le_max_left |g 0| |g 1|; linarith
  unfold Bd
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonpos β0, abs_of_pos (show (0:ℝ) < 1-β by linarith)]
  have m0 : 0 ≤ max |g 0| |g 1| := (abs_nonneg _).trans (le_max_left _ _)
  exact ⟨mul_le_mul (by linarith) c (abs_nonneg _) (by linarith),
    mul_le_mul_of_nonneg_left c (by linarith)⟩

lemma Bd_nonneg (β0 : β ≤ 0) : 0 ≤ Bd β g :=
  mul_nonneg (by linarith) ((abs_nonneg _).trans (le_max_left _ _))

/-- **existence** of (N) for every horizon, with |V|, |W| <= Bd -/
theorem exists_red (ga : AntitoneOn g (Icc 0 1)) (β0 : β ≤ 0) (T0 : 0 ≤ T) (M : ℕ) :
    ∃ V W, Red β T g M V W ∧ ∀ i ≤ M, ∀ t ∈ Icc 0 T, |V i t| ≤ Bd β g ∧ |W i t| ≤ Bd β g := by
  set B := Bd β g with hB
  have B0 : 0 ≤ B := Bd_nonneg β0
  have BB : -B ≤ B := by linarith
  set I := Fin (M+1) ⊕ Fin (M+1)
  set cl : ℝ → ℝ := fun a => max (-B) (min B a) with hcl
  have clb : ∀ a, -B ≤ cl a ∧ cl a ≤ B := fun a => ⟨le_max_left _ _, max_le BB (min_le_left _ _)⟩
  have idx : ∀ n, min n M < M+1 := fun n => by omega
  set cv : (I → ℝ) → ℕ → ℝ := fun y n => cl (y (Sum.inl ⟨min n M, idx n⟩)) with hcv
  set cw : (I → ℝ) → ℕ → ℝ := fun y n => cl (y (Sum.inr ⟨min n M, idx n⟩)) with hcw
  set G : (I → ℝ) → (I → ℝ) := fun y =>
    Sum.elim (fun i => FV M (cv y) (cw y) i.val) (fun i => FW M (cv y) (cw y) i.val) with hG
  have coord : ∀ p : I, BL Set.univ (fun y : I → ℝ => cl (y p)) := by
    intro p
    refine ⟨⟨B, B0, fun y _ => abs_le.2 ⟨(clb _).1, (clb _).2⟩⟩, 1, zero_le_one, fun y _ z _ => ?_⟩
    have h1 := abs_max_sub_max_le_max (-B) (min B (y p)) (-B) (min B (z p))
    have h2 := abs_min_sub_min_le_max B (y p) B (z p)
    simp only [sub_self, abs_zero] at h1 h2
    rw [max_eq_right (abs_nonneg (min B (y p) - min B (z p)))] at h1
    rw [max_eq_right (abs_nonneg (y p - z p))] at h2
    rw [one_mul]
    exact (h1.trans h2).trans (norm_le_pi_norm (y - z) p)
  have bv : ∀ n, BL Set.univ (fun y => cv y n) := fun n => coord _
  have bw : ∀ n, BL Set.univ (fun y => cw y n) := fun n => coord _
  have rate : ∀ {f : (I → ℝ) → ℝ}, BL Set.univ f → BL Set.univ (fun y => pos (f y)) := fun h => h.max0
  have sq : ∀ {f : (I → ℝ) → ℝ}, BL Set.univ f → BL Set.univ (fun y => -(f y)^2/2) := fun {f} h => by
    have e : (fun y => -(f y)^2/2) = fun y => (-1/2) * (f y * f y) := by funext y; ring
    rw [e]; exact (BL.const _).mul (h.mul h)
  have hBL : ∀ q, BL Set.univ (fun y => G y q) := by
    rintro (i | i)
    · exact ((sq (rate ((bv _).sub (bw _)))).add
        (((BL.const _).mul (rate ((bw _).sub (bv _)))).mul ((bv _).sub (bv _)))).add
        (((BL.const _).mul (rate ((bv _).sub (bw _)))).mul ((bv _).sub (bv _)))
    · exact ((sq (rate ((bw _).sub (bv _)))).add
        (((BL.const _).mul (rate ((bw _).sub (bv _)))).mul ((bw _).sub (bw _)))).add
        (((BL.const _).mul (rate ((bv _).sub (bw _)))).mul ((bw _).sub (bw _)))
  choose C C0 hC using fun q => (hBL q).1
  choose K K0 hK using fun q => (hBL q).2
  have sK : 0 ≤ ∑ q, K q := sum_nonneg fun q _ => K0 q
  have sC : 0 ≤ ∑ q, C q := sum_nonneg fun q _ => C0 q
  have lip : LipschitzWith (∑ q, K q).toNNReal G := by
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    rw [Real.coe_toNNReal _ sK, dist_eq_norm, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg sK (norm_nonneg _))).2 fun q => ?_
    rw [Real.norm_eq_abs]
    refine (hK q y (Set.mem_univ _) z (Set.mem_univ _)).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact single_le_sum (f := K) (fun q _ => K0 q) (Finset.mem_univ q)
  set y0 : I → ℝ := Sum.elim (fun i => -β * gi g M i.val) (fun i => (1-β) * gi g M i.val) with hy0
  have y0B : ∀ q, |y0 q| ≤ B := by
    rintro (i | i)
    · exact (data_bounds ga β0 (Nat.lt_succ_iff.1 i.2)).1
    · exact (data_bounds ga β0 (Nat.lt_succ_iff.1 i.2)).2
  obtain ⟨y, yi, yd⟩ := ode_global T0 (fun _ => G) (∑ q, K q).toNNReal (∑ q, C q).toNNReal
    (fun _ _ => lip) (fun _ => continuousOn_const)
    (fun _ _ => by
      rw [Real.coe_toNNReal _ sC]
      refine (pi_norm_le_iff_of_nonneg sC).2 fun q => ?_
      rw [Real.norm_eq_abs]
      exact (hC q 0 (Set.mem_univ _)).trans (single_le_sum (f := C) (fun q _ => C0 q) (Finset.mem_univ q)))
    y0
  have dq : ∀ q, ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => y t q) (G (y t) q) (Icc 0 T) t :=
    fun q t ht => hasDerivWithinAt_pi.1 (yd t ht) q
  have yc : ∀ q, ContinuousOn (fun t => y t q) (Icc 0 T) := fun q t ht => (dq q t ht).continuousWithinAt
  have init : ∀ q : I, y 0 q = y0 q := fun q => congrFun yi q
  have nM : ∀ i : Fin (M+1), (0:ℝ) ≤ (M:ℝ) - i.val := fun i => by
    have : (i.val:ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    linarith
  have self : ∀ i : Fin (M+1), (⟨min i.val M, idx i.val⟩ : Fin (M+1)) = i := fun i => by
    apply Fin.ext; exact min_eq_left (Nat.lt_succ_iff.1 i.2)
  -- the upper bound
  have up : ∀ q, ∀ t ∈ Icc 0 T, y t q ≤ B := by
    intro q t ht
    by_contra big
    have big' : B < y t q := not_le.1 big
    have t0 : 0 ≤ t := ht.1
    set κ : ℝ := (y t q - B)/(2*(1+t)) with hκ
    have κ0 : 0 < κ := div_pos (by linarith) (by positivity)
    have p := touch (T := T) (fun q t => B - y t q + κ*(1+t))
      (fun q => (continuousOn_const.sub (yc q)).add (by fun_prop))
      (fun q => by
        have := (abs_le.1 (y0B q)).2
        simp only [init, add_zero, mul_one]; linarith)
      (fun u hu q z _ => by
        have uI : u ∈ Icc 0 T := Ioc_subset_Icc_self hu
        have u0 : 0 ≤ u := uI.1
        have hov : B ≤ y u q := by
          have : 0 ≤ κ*(1+u) := by positivity
          linarith
        have top : cl (y u q) = B := by simp only [hcl, min_eq_left hov, max_eq_right BB]
        have d := ((dq q u uI).const_sub B).add
          ((((hasDerivAt_id u).const_add 1).const_mul κ).hasDerivWithinAt (s := Icc 0 T))
        refine ⟨_, ?_, left hu d⟩
        have key : G (y u) q ≤ 0 := by
          rcases q with i | i
          · have e : cv (y u) i.val = B := by simp only [hcv, self]; exact top
            have le : ∀ n, cv (y u) n ≤ B := fun n => (clb _).2
            have a : (i.val:ℝ) * pos (cw (y u) (i.val-1) - cv (y u) (i.val-1)) * (cv (y u) (i.val-1) - cv (y u) i.val) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg _) (pos_nonneg _)) (by rw [e]; linarith [le (i.val-1)])
            have b : ((M:ℝ) - i.val) * pos (cv (y u) i.val - cw (y u) i.val) * (cv (y u) (i.val+1) - cv (y u) i.val) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (nM i) (pos_nonneg _)) (by rw [e]; linarith [le (i.val+1)])
            simp only [hG, Sum.elim_inl, FV]
            linarith [sq_nonneg (pos (cv (y u) i.val - cw (y u) i.val))]
          · have e : cw (y u) i.val = B := by simp only [hcw, self]; exact top
            have le : ∀ n, cw (y u) n ≤ B := fun n => (clb _).2
            have a : (i.val:ℝ) * pos (cw (y u) i.val - cv (y u) i.val) * (cw (y u) (i.val-1) - cw (y u) i.val) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg _) (pos_nonneg _)) (by rw [e]; linarith [le (i.val-1)])
            have b : ((M:ℝ) - i.val) * pos (cv (y u) (i.val+1) - cw (y u) (i.val+1)) * (cw (y u) (i.val+1) - cw (y u) i.val) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (nM i) (pos_nonneg _)) (by rw [e]; linarith [le (i.val+1)])
            simp only [hG, Sum.elim_inr, FW]
            linarith [sq_nonneg (pos (cw (y u) i.val - cv (y u) i.val))]
        linarith)
      q t ht
    have e : κ*(1+t) = (y t q - B)/2 := by
      have : (1:ℝ)+t ≠ 0 := by positivity
      rw [hκ]; field_simp
    linarith
  -- the lower bound
  have down : ∀ q, ∀ t ∈ Icc 0 T, -B ≤ y t q := by
    intro q t ht
    by_contra small
    have small' : y t q < -B := not_le.1 small
    have t0 : 0 ≤ t := ht.1
    set κ : ℝ := (-B - y t q)/(2*(1+t)) with hκ
    have κ0 : 0 < κ := div_pos (by linarith) (by positivity)
    have p := touch (T := T) (fun q t => y t q - (-B) + κ*(1+t))
      (fun q => ((yc q).sub continuousOn_const).add (by fun_prop))
      (fun q => by
        have := (abs_le.1 (y0B q)).1
        simp only [init, add_zero, mul_one]; linarith)
      (fun u hu q z _ => by
        have uI : u ∈ Icc 0 T := Ioc_subset_Icc_self hu
        have u0 : 0 ≤ u := uI.1
        have hun : y u q ≤ -B := by
          have : 0 ≤ κ*(1+u) := by positivity
          linarith
        have bot : cl (y u q) = -B := by simp only [hcl, min_eq_right (hun.trans BB), max_eq_left hun]
        have d := ((dq q u uI).sub_const (-B)).add
          ((((hasDerivAt_id u).const_add 1).const_mul κ).hasDerivWithinAt (s := Icc 0 T))
        refine ⟨_, ?_, left hu d⟩
        have key : 0 ≤ G (y u) q := by
          rcases q with i | i
          · have e : cv (y u) i.val = -B := by simp only [hcv, self]; exact bot
            have ge : ∀ n, -B ≤ cv (y u) n := fun n => (clb _).1
            have z0 : pos (cv (y u) i.val - cw (y u) i.val) = 0 :=
              pos_of_nonpos (by rw [e]; linarith [(clb (y u (Sum.inr ⟨min i.val M, idx _⟩))).1])
            have a : 0 ≤ (i.val:ℝ) * pos (cw (y u) (i.val-1) - cv (y u) (i.val-1)) * (cv (y u) (i.val-1) - cv (y u) i.val) :=
              mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pos_nonneg _)) (by rw [e]; linarith [ge (i.val-1)])
            simp only [hG, Sum.elim_inl, FV, z0]
            simpa using a
          · have e : cw (y u) i.val = -B := by simp only [hcw, self]; exact bot
            have ge : ∀ n, -B ≤ cw (y u) n := fun n => (clb _).1
            have z0 : pos (cw (y u) i.val - cv (y u) i.val) = 0 :=
              pos_of_nonpos (by rw [e]; linarith [(clb (y u (Sum.inl ⟨min i.val M, idx _⟩))).1])
            have b : 0 ≤ ((M:ℝ) - i.val) * pos (cv (y u) (i.val+1) - cw (y u) (i.val+1)) * (cw (y u) (i.val+1) - cw (y u) i.val) :=
              mul_nonneg (mul_nonneg (nM i) (pos_nonneg _)) (by rw [e]; linarith [ge (i.val+1)])
            simp only [hG, Sum.elim_inr, FW, z0]
            simpa using b
        linarith)
      q t ht
    have e : κ*(1+t) = (-B - y t q)/2 := by
      have : (1:ℝ)+t ≠ 0 := by positivity
      rw [hκ]; field_simp
    linarith
  -- the clipping is not active
  set V : ℕ → ℝ → ℝ := fun n t => y t (Sum.inl ⟨min n M, idx n⟩) with hV
  set W : ℕ → ℝ → ℝ := fun n t => y t (Sum.inr ⟨min n M, idx n⟩) with hW
  have clid : ∀ q, ∀ t ∈ Icc 0 T, cl (y t q) = y t q := fun q t ht => by
    simp only [hcl, min_eq_right (up q t ht), max_eq_right (down q t ht)]
  have ev : ∀ t ∈ Icc 0 T, cv (y t) = fun n => V n t := fun t ht => by
    funext n; exact clid _ t ht
  have ew : ∀ t ∈ Icc 0 T, cw (y t) = fun n => W n t := fun t ht => by
    funext n; exact clid _ t ht
  have mn : ∀ (i : ℕ) (iM : i ≤ M) (h : min i M < M+1), (⟨min i M, h⟩ : Fin (M+1)) = ⟨i, Nat.lt_succ_of_le iM⟩ := fun i iM h => by
    apply Fin.ext; exact min_eq_left iM
  refine ⟨V, W, ⟨fun i iM t ht => ?_, fun i iM t ht => ?_, fun i iM => ?_, fun i iM => ?_⟩, fun i iM t ht => ?_⟩
  · have e : V i = fun t => y t (Sum.inl ⟨i, by omega⟩) := by funext s; simp only [hV]; rw [mn i iM]
    rw [e]
    refine (dq (Sum.inl ⟨i, by omega⟩) t ht).congr_deriv ?_
    simp only [hG, Sum.elim_inl, ev t ht, ew t ht]
  · have e : W i = fun t => y t (Sum.inr ⟨i, by omega⟩) := by funext s; simp only [hW]; rw [mn i iM]
    rw [e]
    refine (dq (Sum.inr ⟨i, by omega⟩) t ht).congr_deriv ?_
    simp only [hG, Sum.elim_inr, ev t ht, ew t ht]
  · simp only [hV]; rw [mn i iM, init]; simp only [hy0, Sum.elim_inl]
  · simp only [hW]; rw [mn i iM, init]; simp only [hy0, Sum.elim_inr]
  · exact ⟨abs_le.2 ⟨down _ t ht, up _ t ht⟩, abs_le.2 ⟨down _ t ht, up _ t ht⟩⟩

/-! ## 2. Theorem 1 (i): the invariant cone -/

/-- V_i and W_i are nonincreasing in i -/
theorem cone (ga : AntitoneOn g (Icc 0 1)) (β0 : β ≤ 0) (h : Red β T g M V W)
    (bd : ∀ i ≤ M, ∀ t ∈ Icc 0 T, |V i t| ≤ B ∧ |W i t| ≤ B) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ k < M, V (k+1) t ≤ V k t ∧ W (k+1) t ≤ W k t := by
  intro k0 kM
  have T0 : 0 ≤ T := ht.1.trans ht.2
  have B0 : 0 ≤ B := (abs_nonneg _).trans (bd 0 (Nat.zero_le _) t ht).1
  set R := 2*B with hR
  set C := 2*(M:ℝ)*R + 1 with hC
  have key : ∀ κ > 0, 0 < V k0 t - V (k0+1) t + κ * exp (C*t) ∧ 0 < W k0 t - W (k0+1) t + κ * exp (C*t) := by
    intro κ κ0
    set f : Fin M × Bool → ℝ → ℝ := fun q s =>
      (if q.2 then V q.1.val s - V (q.1.val+1) s else W q.1.val s - W (q.1.val+1) s) + κ * exp (C*s) with hf
    have fc : ∀ q, ContinuousOn (f q) (Icc 0 T) := by
      rintro ⟨⟨k, hk⟩, b⟩
      have c1 : ∀ n ≤ M, ContinuousOn (V n) (Icc 0 T) := fun n nM s hs => (h.Veq n nM s hs).continuousWithinAt
      have c2 : ∀ n ≤ M, ContinuousOn (W n) (Icc 0 T) := fun n nM s hs => (h.Weq n nM s hs).continuousWithinAt
      have e : ContinuousOn (fun s => κ * exp (C*s)) (Icc 0 T) := by fun_prop
      cases b
      · exact ((c2 k (by omega)).sub (c2 (k+1) (by omega))).add e
      · exact ((c1 k (by omega)).sub (c1 (k+1) (by omega))).add e
    have f0 : ∀ q, 0 < f q 0 := by
      rintro ⟨⟨k, hk⟩, b⟩
      have d := gi_anti ga (M := M) (Nat.le_succ k) (by omega : k+1 ≤ M)
      cases b
      · simp only [hf, Bool.false_eq_true, if_false, mul_zero, exp_zero, mul_one]
        rw [h.W0 k (by omega), h.W0 (k+1) (by omega)]
        have := mul_le_mul_of_nonneg_left d (show 0 ≤ 1-β by linarith)
        linarith
      · simp only [hf, if_true, mul_zero, exp_zero, mul_one]
        rw [h.V0 k (by omega), h.V0 (k+1) (by omega)]
        have := mul_le_mul_of_nonneg_left d (show 0 ≤ -β by linarith)
        linarith
    have step : ∀ u ∈ Ioc 0 T, ∀ q, f q u = 0 → (∀ j, 0 ≤ f j u) → ∃ D, 0 < D ∧ HasDerivWithinAt (f q) D (Iic u) u := by
      rintro u hu ⟨⟨k, hk⟩, b⟩ z nn
      have uI : u ∈ Icc 0 T := Ioc_subset_Icc_self hu
      set E := κ * exp (C*u) with hE
      have E0 : 0 < E := mul_pos κ0 (exp_pos _)
      have a : ∀ n < M, -E ≤ V n u - V (n+1) u := fun n nM => by
        have := nn (⟨n, nM⟩, true); simp only [hf, if_true, ← hE] at this; linarith
      have bb : ∀ n < M, -E ≤ W n u - W (n+1) u := fun n nM => by
        have := nn (⟨n, nM⟩, false); simp only [hf, Bool.false_eq_true, if_false, ← hE] at this; linarith
      have rate : ∀ n ≤ M, ∀ m ≤ M, pos (V n u - W m u) ≤ R ∧ pos (W n u - V m u) ≤ R := fun n nM m mM => by
        have h1 := abs_le.1 (bd n nM u uI).1
        have h2 := abs_le.1 (bd n nM u uI).2
        have h3 := abs_le.1 (bd m mM u uI).1
        have h4 := abs_le.1 (bd m mM u uI).2
        have R0 : 0 ≤ R := by positivity
        exact ⟨max_le (by rw [hR]; linarith [h1.2, h4.1]) R0, max_le (by rw [hR]; linarith [h2.2, h3.1]) R0⟩
      have kM' : k ≤ M := by omega
      have k1M : k+1 ≤ M := by omega
      have kr : (k:ℝ) ≤ M := by exact_mod_cast kM'
      have k1r : (k:ℝ) + 1 ≤ M := by exact_mod_cast k1M
      have ed : HasDerivAt (fun s => κ * exp (C*s)) (E * C) u := by
        have := (((hasDerivAt_id u).const_mul C).exp).const_mul κ
        refine this.congr_deriv ?_
        simp only [id_eq, hE]; ring
      -- the coefficient k of the left neighbour
      have castk : ((k+1-1 : ℕ):ℝ) = k := by rw [Nat.add_sub_cancel]
      cases b
      · simp only [hf, Bool.false_eq_true, if_false, ← hE] at z
        have d := ((h.Weq k kM' u uI).sub (h.Weq (k+1) k1M u uI)).add ed.hasDerivWithinAt
        refine ⟨_, ?_, left hu d⟩
        have ak := a k hk
        -- p_(k+1) >= p_k at the touching time
        have pm : pos (W k u - V k u) ≤ pos (W (k+1) u - V (k+1) u) := pos_mono (by linarith)
        have sqm : (pos (W k u - V k u))^2 ≤ (pos (W (k+1) u - V (k+1) u))^2 := pow_le_pow_left₀ (pos_nonneg _) pm 2
        have t1 : -(E * ((k:ℝ) * R)) ≤ (k:ℝ) * pos (W k u - V k u) * (W (k-1) u - W k u) := by
          rcases Nat.eq_zero_or_pos k with c | c
          · subst c; simp
          have b1 := bb (k-1) (by omega)
          rw [show k-1+1 = k by omega] at b1
          have p1 := (rate k kM' k kM').2
          have q0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (pos_nonneg (W k u - V k u))
          have x := mul_le_mul_of_nonneg_left b1 q0
          have y := mul_le_mul_of_nonneg_left p1 (mul_nonneg E0.le (Nat.cast_nonneg (α := ℝ) k))
          nlinarith
        have t2 : -(E * (((M:ℝ)-(k+1)) * R)) ≤ ((M:ℝ) - (k+1)) * pos (V (k+1+1) u - W (k+1+1) u) * (W (k+1) u - W (k+1+1) u) := by
          rcases Nat.eq_or_lt_of_le k1M with c | c
          · have e : (M:ℝ) - (k+1) = 0 := by rw [← c]; push_cast; ring
            rw [e]; simp
          have b1 := bb (k+1) c
          have p1 := (rate (k+1+1) (by omega) (k+1+1) (by omega)).1
          have m0 : (0:ℝ) ≤ (M:ℝ) - (k+1) := by linarith
          have q0 := mul_nonneg m0 (pos_nonneg (V (k+1+1) u - W (k+1+1) u))
          have x := mul_le_mul_of_nonneg_left b1 q0
          have y := mul_le_mul_of_nonneg_left p1 (mul_nonneg E0.le m0)
          nlinarith
        -- the two terms with the factor b_k = -E are nonnegative
        have n1 : 0 ≤ ((M:ℝ) - k) * pos (V (k+1) u - W (k+1) u) * E :=
          mul_nonneg (mul_nonneg (by linarith) (pos_nonneg _)) E0.le
        have n2 : 0 ≤ ((k:ℝ)+1) * pos (W (k+1) u - V (k+1) u) * E :=
          mul_nonneg (mul_nonneg (by positivity) (pos_nonneg _)) E0.le
        have eb : W k u - W (k+1) u = -E := by linarith
        have e : FW M (fun n => V n u) (fun n => W n u) k - FW M (fun n => V n u) (fun n => W n u) (k+1)
            = ((pos (W (k+1) u - V (k+1) u))^2 - (pos (W k u - V k u))^2)/2
              + (k:ℝ) * pos (W k u - V k u) * (W (k-1) u - W k u)
              + ((M:ℝ) - (k+1)) * pos (V (k+1+1) u - W (k+1+1) u) * (W (k+1) u - W (k+1+1) u)
              + ((M:ℝ) - k) * pos (V (k+1) u - W (k+1) u) * E
              + ((k:ℝ)+1) * pos (W (k+1) u - V (k+1) u) * E := by
          unfold FW
          simp only [Nat.add_sub_cancel]
          push_cast
          linear_combination (((M:ℝ) - k) * pos (V (k+1) u - W (k+1) u)
            + ((k:ℝ)+1) * pos (W (k+1) u - V (k+1) u)) * (-1) * eb
        rw [e]
        have big : E * ((k:ℝ) * R) + E * (((M:ℝ)-(k+1)) * R) < E * C := by
          rw [← mul_add]
          refine mul_lt_mul_of_pos_left ?_ E0
          have R0 : 0 ≤ R := by positivity
          have h1 := mul_le_mul_of_nonneg_right kr R0
          have h2 := mul_le_mul_of_nonneg_right (show (M:ℝ)-(k+1) ≤ M by linarith [Nat.cast_nonneg (α := ℝ) k]) R0
          rw [hC]; nlinarith
        linarith
      · simp only [hf, if_true, ← hE] at z
        have d := ((h.Veq k kM' u uI).sub (h.Veq (k+1) k1M u uI)).add ed.hasDerivWithinAt
        refine ⟨_, ?_, left hu d⟩
        have bk := bb k hk
        have qm : pos (V k u - W k u) ≤ pos (V (k+1) u - W (k+1) u) := pos_mono (by linarith)
        have sqm : (pos (V k u - W k u))^2 ≤ (pos (V (k+1) u - W (k+1) u))^2 := pow_le_pow_left₀ (pos_nonneg _) qm 2
        have t1 : -(E * ((k:ℝ) * R)) ≤ (k:ℝ) * pos (W (k-1) u - V (k-1) u) * (V (k-1) u - V k u) := by
          rcases Nat.eq_zero_or_pos k with c | c
          · subst c; simp
          have b1 := a (k-1) (by omega)
          rw [show k-1+1 = k by omega] at b1
          have p1 := (rate (k-1) (by omega) (k-1) (by omega)).2
          have q0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (pos_nonneg (W (k-1) u - V (k-1) u))
          have x := mul_le_mul_of_nonneg_left b1 q0
          have y := mul_le_mul_of_nonneg_left p1 (mul_nonneg E0.le (Nat.cast_nonneg (α := ℝ) k))
          nlinarith
        have t2 : -(E * (((M:ℝ)-(k+1)) * R)) ≤ ((M:ℝ) - (k+1)) * pos (V (k+1) u - W (k+1) u) * (V (k+1) u - V (k+1+1) u) := by
          rcases Nat.eq_or_lt_of_le k1M with c | c
          · have e : (M:ℝ) - (k+1) = 0 := by rw [← c]; push_cast; ring
            rw [e]; simp
          have b1 := a (k+1) c
          have p1 := (rate (k+1) k1M (k+1) k1M).1
          have m0 : (0:ℝ) ≤ (M:ℝ) - (k+1) := by linarith
          have q0 := mul_nonneg m0 (pos_nonneg (V (k+1) u - W (k+1) u))
          have x := mul_le_mul_of_nonneg_left b1 q0
          have y := mul_le_mul_of_nonneg_left p1 (mul_nonneg E0.le m0)
          nlinarith
        have n1 : 0 ≤ ((M:ℝ) - k) * pos (V k u - W k u) * E :=
          mul_nonneg (mul_nonneg (by linarith) (pos_nonneg _)) E0.le
        have n2 : 0 ≤ ((k:ℝ)+1) * pos (W k u - V k u) * E :=
          mul_nonneg (mul_nonneg (by positivity) (pos_nonneg _)) E0.le
        have ea : V k u - V (k+1) u = -E := by linarith
        have e : FV M (fun n => V n u) (fun n => W n u) k - FV M (fun n => V n u) (fun n => W n u) (k+1)
            = ((pos (V (k+1) u - W (k+1) u))^2 - (pos (V k u - W k u))^2)/2
              + (k:ℝ) * pos (W (k-1) u - V (k-1) u) * (V (k-1) u - V k u)
              + ((M:ℝ) - (k+1)) * pos (V (k+1) u - W (k+1) u) * (V (k+1) u - V (k+1+1) u)
              + ((M:ℝ) - k) * pos (V k u - W k u) * E
              + ((k:ℝ)+1) * pos (W k u - V k u) * E := by
          unfold FV
          simp only [Nat.add_sub_cancel]
          push_cast
          linear_combination (((M:ℝ) - k) * pos (V k u - W k u)
            + ((k:ℝ)+1) * pos (W k u - V k u)) * (-1) * ea
        rw [e]
        have big : E * ((k:ℝ) * R) + E * (((M:ℝ)-(k+1)) * R) < E * C := by
          rw [← mul_add]
          refine mul_lt_mul_of_pos_left ?_ E0
          have R0 : 0 ≤ R := by positivity
          have h1 := mul_le_mul_of_nonneg_right kr R0
          have h2 := mul_le_mul_of_nonneg_right (show (M:ℝ)-(k+1) ≤ M by linarith [Nat.cast_nonneg (α := ℝ) k]) R0
          rw [hC]; nlinarith
        linarith
    have p := touch (T := T) f fc f0 step
    have h1 := p (⟨k0, kM⟩, true) t ht
    have h2 := p (⟨k0, kM⟩, false) t ht
    simp only [hf, if_true, Bool.false_eq_true, if_false] at h1 h2
    exact ⟨h1, h2⟩
  have lim : ∀ x : ℝ, (∀ κ > 0, 0 < x + κ * exp (C*t)) → 0 ≤ x := by
    intro x hx
    by_contra c
    have c' : x < 0 := not_le.1 c
    have e := exp_pos (C*t)
    have := hx (-x/(2*exp (C*t))) (div_pos (by linarith) (by positivity))
    have e2 : -x/(2*exp (C*t)) * exp (C*t) = -x/2 := by field_simp
    linarith
  exact ⟨by linarith [lim _ fun κ κ0 => (key κ κ0).1], by linarith [lim _ fun κ κ0 => (key κ κ0).2]⟩

/-- **Theorem 1 (i)**: p_i <= 0 wherever g(i/M) <= 0 -/
theorem p_nonpos (ga : AntitoneOn g (Icc 0 1)) (β0 : β ≤ 0) (h : Red β T g M V W)
    (bd : ∀ i ≤ M, ∀ t ∈ Icc 0 T, |V i t| ≤ B ∧ |W i t| ≤ B) {i : ℕ} (iM : i ≤ M) (gn : gi g M i ≤ 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) : W i t - V i t ≤ 0 := by
  have T0 : 0 ≤ T := ht.1.trans ht.2
  have B0 : 0 ≤ B := (abs_nonneg _).trans (bd 0 (Nat.zero_le _) t ht).1
  refine MZ.le_zero_of_deriv (a := 0) (b := T) (C := (M:ℝ) * (2*B)) (v := fun s => W i s - V i s)
    (v' := fun s => FW M (fun n => V n s) (fun n => W n s) i - FV M (fun n => V n s) (fun n => W n s) i)
    (fun s hs => (h.Weq i iM s hs).sub (h.Veq i iM s hs)) (by rw [h.V0 i iM, h.W0 i iM]; linarith)
    (fun s hs pp => ?_) t ht
  have c := cone ga β0 h bd hs
  have qz : pos (V i s - W i s) = 0 := pos_of_nonpos (by linarith)
  have pe : pos (W i s - V i s) = W i s - V i s := max_eq_left pp.le
  have t1 : 0 ≤ (i:ℝ) * pos (W (i-1) s - V (i-1) s) * (V (i-1) s - V i s) := by
    rcases Nat.eq_zero_or_pos i with c0 | c0
    · subst c0; simp
    have := (c (i-1) (by omega)).1
    rw [show i-1+1 = i by omega] at this
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pos_nonneg _)) (by linarith)
  have t2 : ((M:ℝ) - i) * pos (V (i+1) s - W (i+1) s) * (W (i+1) s - W i s) ≤ 0 := by
    rcases Nat.eq_or_lt_of_le iM with c0 | c0
    · have e : (M:ℝ) - i = 0 := by rw [c0]; ring
      rw [e]; simp
    have := (c i c0).2
    have m0 : (0:ℝ) ≤ (M:ℝ) - i := by
      have : (i:ℝ) ≤ M := by exact_mod_cast iM
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg m0 (pos_nonneg _)) (by linarith)
  have t3 : (i:ℝ) * (W i s - V i s) * (W (i-1) s - W i s) ≤ (M:ℝ) * (2*B) * (W i s - V i s) := by
    have h1 := abs_le.1 (bd (i-1) (by omega) s hs).2
    have h2 := abs_le.1 (bd i iM s hs).2
    have ir : (i:ℝ) ≤ M := by exact_mod_cast iM
    have d : W (i-1) s - W i s ≤ 2*B := by linarith [h1.2, h2.1]
    have x := mul_le_mul_of_nonneg_left d (mul_nonneg (Nat.cast_nonneg (α := ℝ) i) pp.le)
    have y := mul_le_mul_of_nonneg_right ir (show 0 ≤ (W i s - V i s) * (2*B) from mul_nonneg pp.le (by linarith))
    nlinarith
  unfold FW FV
  simp only [qz, pe]
  nlinarith [sq_nonneg (W i s - V i s)]

/-! ## 3. The game: two states, N = M+1 players; state 0 is S, state 1 is G -/

abbrev St (M : ℕ) := Fin (M+1) → Fin 2

/-- cost (1-beta) g(mu) in S, -beta g(mu) in G, mu the share of the other M players in S -/
noncomputable def tsp (β : ℝ) (g : ℝ → ℝ) (M : ℕ) (i : Fin (M+1)) (x : St M) : ℝ :=
  if x i = 0 then (1-β) * gi g M (othD x i) else -β * gi g M (othD x i)

def red (V W : ℕ → ℝ → ℝ) (M : ℕ) : Fin (M+1) → St M → ℝ → ℝ :=
  fun i x t => if x i = 0 then W (othD x i) t else V (othD x i) t

lemma othD_le (x : St M) (i : Fin (M+1)) : othD x i ≤ M := by
  unfold othD
  refine (card_filter_le _ _).trans ?_
  rw [card_erase_of_mem (Finset.mem_univ _), card_univ, Fintype.card_fin]
  omega

/-- number of players in S -/
def inS (x : St M) : ℕ := (univ.filter fun j => x j = 0).card

lemma inS_zero {x : St M} {j : Fin (M+1)} (h : x j = 0) : othD x j + 1 = inS x := by
  unfold othD inS
  rw [filter_erase, card_erase_add_one]
  simp [h]

lemma inS_one {x : St M} {j : Fin (M+1)} (h : x j ≠ 0) : othD x j = inS x := by
  unfold othD inS
  rw [filter_erase, erase_eq_of_notMem]
  simp [h]

lemma fin2 (k : Fin 2) : k = 0 ∨ k = 1 := by omega

lemma othD_up (x : St M) (i : Fin (M+1)) (k : Fin 2) : othD (Function.update x i k) i = othD x i := by
  unfold othD
  congr 1
  refine filter_congr fun j hj => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-- another player j moves: the number seen by i changes by one -/
lemma othD_move {x : St M} {i j : Fin (M+1)} (ji : j ≠ i) :
    (x j = 0 → othD (Function.update x j 1) i + 1 = othD x i) ∧
    (x j = 1 → othD (Function.update x j 0) i = othD x i + 1) := by
  have jm : j ∈ univ.erase i := mem_erase.2 ⟨ji, Finset.mem_univ _⟩
  constructor
  · intro hj
    have e : ((univ.erase i).filter fun l => Function.update x j 1 l = 0)
        = ((univ.erase i).filter fun l => x l = 0).erase j := by
      ext l
      by_cases hl : l = j
      · subst hl; simp
      · simp [Function.update_of_ne hl, hl]
    unfold othD
    rw [e, card_erase_add_one (mem_filter.2 ⟨jm, hj⟩)]
  · intro hj
    have e : ((univ.erase i).filter fun l => Function.update x j 0 l = 0)
        = insert j ((univ.erase i).filter fun l => x l = 0) := by
      ext l
      by_cases hl : l = j
      · subst hl; simp [ji]
      · simp [Function.update_of_ne hl, hl]
    unfold othD
    rw [e, card_insert_of_notMem]
    simp [hj]

/-- the reduced profile solves the Nash system -/
theorem red_nash (h : Red β T g M V W) : NashSysG (tsp β g M) T (red V W M) := by
  constructor
  swap
  · intro i x
    unfold red tsp
    have := othD_le x i
    split
    · rw [h.W0 _ this]
    · rw [h.V0 _ this]
  intro i x t ht
  set v := red V W M with hv
  set n := othD x i with hn
  have nM : n ≤ M := othD_le x i
  have nr : (n:ℝ) ≤ M := by exact_mod_cast nM
  -- the rates
  have rS : ∀ (j : Fin (M+1)), x j = 0 → rateD v j x 0 t = 0 ∧
      rateD v j x 1 t = pos (W (othD x j) t - V (othD x j) t) := fun j hj => by
    constructor
    · unfold rateD
      rw [show Function.update x j 0 = x by rw [← hj]; exact Function.update_eq_self j x, sub_self, max_self]
    · unfold rateD pos
      rw [hv]; unfold red
      rw [if_pos hj, Function.update_self, othD_up, if_neg one_ne_zero]
  have rG : ∀ (j : Fin (M+1)), x j = 1 → rateD v j x 1 t = 0 ∧
      rateD v j x 0 t = pos (V (othD x j) t - W (othD x j) t) := fun j hj => by
    constructor
    · unfold rateD
      rw [show Function.update x j 1 = x by rw [← hj]; exact Function.update_eq_self j x, sub_self, max_self]
    · unfold rateD pos
      rw [hv]; unfold red
      rw [if_neg (by rw [hj]; exact one_ne_zero), Function.update_self, othD_up, if_pos rfl]
  have count0 : ((univ.erase i).filter fun j => x j = 0).card = n := rfl
  have count1 : (((univ.erase i).filter fun j => ¬ x j = 0).card : ℝ) = (M:ℝ) - n := by
    have := card_filter_add_card_filter_not (s := univ.erase i) (fun j => x j = 0)
    rw [count0, card_erase_of_mem (Finset.mem_univ _), card_univ, Fintype.card_fin] at this
    have e : ((univ.erase i).filter fun j => ¬ x j = 0).card = M - n := by omega
    rw [e, Nat.cast_sub nM]
  have split : ∀ (a b : ℝ) (f : Fin (M+1) → ℝ), (∀ j ∈ univ.erase i, x j = 0 → f j = a) →
      (∀ j ∈ univ.erase i, ¬ x j = 0 → f j = b) → ∑ j ∈ univ.erase i, f j = n * a + ((M:ℝ) - n) * b := by
    intro a b f ha hb
    rw [← sum_filter_add_sum_filter_not (univ.erase i) (fun j => x j = 0),
      sum_congr rfl (fun j hj => ha j (mem_filter.1 hj).1 (mem_filter.1 hj).2),
      sum_congr rfl (fun j hj => hb j (mem_filter.1 hj).1 (mem_filter.1 hj).2),
      sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, count0, count1]
  rcases fin2 (x i) with hi | hi
  · have f : v i x = W n := by funext s; rw [hv]; unfold red; rw [if_pos hi, ← hn]
    have own : ∑ k, (rateD v i x k t)^2 = (pos (W n t - V n t))^2 := by
      rw [Fin.sum_univ_two, (rS i hi).1, (rS i hi).2, ← hn]; ring
    have sm : ∑ j ∈ univ.erase i, ∑ k, rateD v j x k t * (v i (Function.update x j k) t - v i x t)
        = n * (pos (W n t - V n t) * (W (n-1) t - W n t))
          + ((M:ℝ) - n) * (pos (V (n+1) t - W (n+1) t) * (W (n+1) t - W n t)) := by
      refine split _ _ _ (fun j hj hx => ?_) (fun j hj hx => ?_)
      · have ji := ne_of_mem_erase hj
        have c : othD x j = n := by
          have h1 := inS_zero (x := x) (j := j) hx
          have h2 := inS_zero (x := x) (j := i) hi
          omega
        have m := (othD_move (x := x) ji).1 hx
        have m' : othD (Function.update x j 1) i = n-1 := by omega
        rw [Fin.sum_univ_two, (rS j hx).1, (rS j hx).2, c, zero_mul, zero_add, hv]
        unfold red
        rw [Function.update_of_ne ji.symm, if_pos hi, if_pos hi, m', ← hn]
      · have ji := ne_of_mem_erase hj
        have x1 : x j = 1 := (fin2 (x j)).resolve_left hx
        have c : othD x j = n+1 := by
          have h1 := inS_one (x := x) (j := j) hx
          have h2 := inS_zero (x := x) (j := i) hi
          omega
        have m := (othD_move (x := x) ji).2 x1
        rw [Fin.sum_univ_two, (rG j x1).1, (rG j x1).2, c, zero_mul, add_zero, hv]
        unfold red
        rw [Function.update_of_ne ji.symm, if_pos hi, if_pos hi, m, ← hn]
    rw [own, sm, f]
    refine (h.Weq n nM t ht).congr_deriv ?_
    unfold FW
    ring
  · have hi0 : ¬ x i = 0 := by rw [hi]; exact one_ne_zero
    have f : v i x = V n := by funext s; rw [hv]; unfold red; rw [if_neg hi0, ← hn]
    have own : ∑ k, (rateD v i x k t)^2 = (pos (V n t - W n t))^2 := by
      rw [Fin.sum_univ_two, (rG i hi).1, (rG i hi).2, ← hn]; ring
    have sm : ∑ j ∈ univ.erase i, ∑ k, rateD v j x k t * (v i (Function.update x j k) t - v i x t)
        = n * (pos (W (n-1) t - V (n-1) t) * (V (n-1) t - V n t))
          + ((M:ℝ) - n) * (pos (V n t - W n t) * (V (n+1) t - V n t)) := by
      refine split _ _ _ (fun j hj hx => ?_) (fun j hj hx => ?_)
      · have ji := ne_of_mem_erase hj
        have m := (othD_move (x := x) ji).1 hx
        have c : othD x j = n-1 := by
          have h1 := inS_zero (x := x) (j := j) hx
          have h2 := inS_one (x := x) (j := i) hi0
          omega
        have m' : othD (Function.update x j 1) i = n-1 := by omega
        rw [Fin.sum_univ_two, (rS j hx).1, (rS j hx).2, c, zero_mul, zero_add, hv]
        unfold red
        rw [Function.update_of_ne ji.symm, if_neg hi0, if_neg hi0, m', ← hn]
      · have ji := ne_of_mem_erase hj
        have x1 : x j = 1 := (fin2 (x j)).resolve_left hx
        have c : othD x j = n := by
          have h1 := inS_one (x := x) (j := j) hx
          have h2 := inS_one (x := x) (j := i) hi0
          omega
        have m := (othD_move (x := x) ji).2 x1
        rw [Fin.sum_univ_two, (rG j x1).1, (rG j x1).2, c, zero_mul, add_zero, hv]
        unfold red
        rw [Function.update_of_ne ji.symm, if_neg hi0, if_neg hi0, m, ← hn]
    rw [own, sm, f]
    refine (h.Veq n nM t ht).congr_deriv ?_
    unfold FV
    ring

/-! ## 4. The forward equation of the game -/

/-- player j changes state -/
def fl (x : St M) (j : Fin (M+1)) : St M := Function.update x j (x j + 1)

lemma fl_fl (x : St M) (j : Fin (M+1)) : fl (fl x j) j = x := by
  unfold fl
  rw [Function.update_self, Function.update_idem]
  have : x j + 1 + 1 = x j := by rcases fin2 (x j) with h | h <;> rw [h] <;> rfl
  rw [this, Function.update_eq_self]

/-- equilibrium rate at which j leaves its state, at forward time s (time to go T - s) -/
noncomputable def rho (v : Fin (M+1) → St M → ℝ → ℝ) (T : ℝ) (j : Fin (M+1)) (x : St M) (s : ℝ) : ℝ :=
  rateD v j x (x j + 1) (T - s)

/-- the law of the joint state under the equilibrium v, started at x0 -/
structure IsLaw (v : Fin (M+1) → St M → ℝ → ℝ) (T : ℝ) (x0 : St M) (P : St M → ℝ → ℝ) : Prop where
  init : ∀ x, P x 0 = if x = x0 then 1 else 0
  eq : ∀ x, ∀ s ∈ Icc 0 T, HasDerivWithinAt (P x)
    (∑ j, (P (fl x j) s * rho v T j (fl x j) s - P x s * rho v T j x s)) (Icc 0 T) s

section Law
variable {v : Fin (M+1) → St M → ℝ → ℝ} {x0 : St M}

lemma rho_nonneg (j : Fin (M+1)) (x : St M) (s : ℝ) : 0 ≤ rho v T j x s := le_max_right _ _

lemma rho_cont (h : NashSysG (tsp β g M) T v) (j : Fin (M+1)) (x : St M) : ContinuousOn (rho v T j x) (Icc 0 T) := by
  have c : ∀ y : St M, ContinuousOn (fun s => v j y (T - s)) (Icc 0 T) := fun y =>
    (show ContinuousOn (v j y) (Icc 0 T) from fun t ht => (h.eq j y t ht).continuousWithinAt).comp
      (continuousOn_const.sub continuousOn_id) fun s hs => ⟨sub_nonneg.2 hs.2, by simpa using hs.1⟩
  exact ((c x).sub (c _)).sup continuousOn_const

lemma rho_bound (h : NashSysG (tsp β g M) T v) :
    ∃ R, 0 ≤ R ∧ ∀ j x, ∀ s ∈ Icc 0 T, rho v T j x s ≤ R := by
  have : ∀ q : Fin (M+1) × St M, ∃ C, ∀ s ∈ Icc 0 T, ‖rho v T q.1 q.2 s‖ ≤ C := fun q =>
    isCompact_Icc.exists_bound_of_continuousOn (rho_cont h q.1 q.2)
  choose C hC using this
  refine ⟨∑ q, |C q|, sum_nonneg fun _ _ => abs_nonneg _, fun j x s hs => ?_⟩
  have h1 := hC (j, x) s hs
  rw [Real.norm_eq_abs] at h1
  exact ((le_abs_self _).trans (h1.trans (le_abs_self _))).trans
    (single_le_sum (f := fun q => |C q|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (j, x)))

/-- the law exists -/
theorem law_exists (h : NashSysG (tsp β g M) T v) (T0 : 0 ≤ T) (x0 : St M) : ∃ P, IsLaw v T x0 P := by
  obtain ⟨R, R0, hR⟩ := rho_bound h
  set cl : ℝ → ℝ := fun s => max 0 (min s T) with hcl
  have clI : ∀ s, cl s ∈ Icc 0 T := fun s => ⟨le_max_left _ _, max_le T0 (min_le_right _ _)⟩
  set F : ℝ → (St M → ℝ) → (St M → ℝ) := fun s y x =>
    ∑ j, (y (fl x j) * rho v T j (fl x j) (cl s) - y x * rho v T j x (cl s)) with hF
  set K : ℝ := (M+1 : ℕ) * (2*R) with hK
  have K0 : 0 ≤ K := by positivity
  have lip : ∀ s, LipschitzWith K.toNNReal (F s) := by
    intro s
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    rw [Real.coe_toNNReal _ K0, dist_eq_norm, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg K0 (norm_nonneg _))).2 fun x => ?_
    have e : (F s y - F s z) x = ∑ j : Fin (M+1), ((y - z) (fl x j) * rho v T j (fl x j) (cl s)
        - (y - z) x * rho v T j x (cl s)) := by
      simp only [hF, Pi.sub_apply]
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    have each : ∀ j ∈ (univ : Finset (Fin (M+1))), ‖(y - z) (fl x j) * rho v T j (fl x j) (cl s)
        - (y - z) x * rho v T j x (cl s)‖ ≤ 2*R*‖y - z‖ := by
      intro j _
      refine (norm_sub_le _ _).trans ?_
      have b : ∀ (a : St M) (r : ℝ), 0 ≤ r → r ≤ R → ‖(y - z) a * r‖ ≤ ‖y - z‖ * R := fun a r r0 rR => by
        rw [norm_mul, Real.norm_of_nonneg r0]
        exact mul_le_mul (norm_le_pi_norm (y - z) a) rR r0 (norm_nonneg _)
      have b1 := b (fl x j) _ (rho_nonneg (v := v) (T := T) j (fl x j) (cl s)) (hR _ _ _ (clI s))
      have b2 := b x _ (rho_nonneg (v := v) (T := T) j x (cl s)) (hR _ _ _ (clI s))
      linarith
    refine (sum_le_card_nsmul _ _ _ each).trans (le_of_eq ?_)
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul, hK]; ring
  have cont : ∀ y, ContinuousOn (fun s => F s y) (Icc 0 T) := by
    intro y
    refine continuousOn_pi.2 fun x => continuousOn_finsetSum _ fun j _ => ?_
    have c : ∀ a : St M, ContinuousOn (fun s => rho v T j a (cl s)) (Icc 0 T) := fun a =>
      (rho_cont h j a).comp (by simp only [hcl]; fun_prop) fun s _ => clI s
    exact (continuousOn_const.mul (c _)).sub (continuousOn_const.mul (c _))
  obtain ⟨P, P0, Pd⟩ := ode_global T0 F K.toNNReal 0 (fun s _ => lip s) cont
    (fun s _ => by
      have : F s 0 = 0 := by funext x; simp [hF]
      rw [this]; simp) (fun x => if x = x0 then 1 else 0)
  refine ⟨fun x s => P s x, fun x => congrFun P0 x, fun x s hs => ?_⟩
  have d := hasDerivWithinAt_pi.1 (Pd s hs) x
  have e : cl s = s := by simp only [hcl, min_eq_left hs.2, max_eq_right hs.1]
  refine d.congr_deriv ?_
  simp only [hF, e]

/-- total mass is 1 -/
theorem law_mass {P : St M → ℝ → ℝ} (L : IsLaw v T x0 P) {s : ℝ} (hs : s ∈ Icc 0 T) : ∑ x, P x s = 1 := by
  have d : ∀ u ∈ Icc 0 T, HasDerivWithinAt (fun u => ∑ x, P x u) 0 (Icc 0 T) u := by
    intro u hu
    refine (HasDerivWithinAt.fun_sum (u := univ) fun x _ => L.eq x u hu).congr_deriv ?_
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [sum_sub_distrib, sub_eq_zero]
    exact Fintype.sum_bijective (fun x => fl x j)
      (Function.Involutive.bijective fun x => fl_fl x j) _ _ fun x => rfl
  have T0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hs.1.trans hs.2⟩
  have c := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) d
    (fun _ _ => by simp) T0 hs
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at c
  rw [c]
  simp [L.init]

/-- the law is nonnegative -/
theorem law_nonneg (h : NashSysG (tsp β g M) T v) {P : St M → ℝ → ℝ} (L : IsLaw v T x0 P) {s : ℝ}
    (hs : s ∈ Icc 0 T) (x : St M) : 0 ≤ P x s := by
  obtain ⟨R, R0, hR⟩ := rho_bound h
  set C := (M+1 : ℕ) * R + 1 with hC
  have key : ∀ κ > 0, 0 < P x s + κ * exp (C*s) := by
    intro κ κ0
    refine touch (T := T) (fun x s => P x s + κ * exp (C*s)) (fun x => ?_) (fun x => ?_)
      (fun u hu x z nn => ?_) x s hs
    · exact (show ContinuousOn (P x) (Icc 0 T) from fun t ht => (L.eq x t ht).continuousWithinAt).add (by fun_prop)
    · rw [L.init, mul_zero, exp_zero, mul_one]; split <;> linarith
    have uI : u ∈ Icc 0 T := Ioc_subset_Icc_self hu
    set E := κ * exp (C*u) with hE
    have E0 : 0 < E := mul_pos κ0 (exp_pos _)
    have ed : HasDerivAt (fun s => κ * exp (C*s)) (E * C) u := by
      have := (((hasDerivAt_id u).const_mul C).exp).const_mul κ
      refine this.congr_deriv ?_
      simp only [id_eq, hE]; ring
    refine ⟨_, ?_, left hu ((L.eq x u uI).add ed.hasDerivWithinAt)⟩
    have each : ∀ j ∈ (univ : Finset (Fin (M+1))),
        -(E * R) ≤ P (fl x j) u * rho v T j (fl x j) u - P x u * rho v T j x u := by
      intro j _
      have px : P x u = -E := by linarith
      have h0 : 0 ≤ P (fl x j) u + E := nn (fl x j)
      have py : -E ≤ P (fl x j) u := by linarith
      have a := mul_le_mul_of_nonneg_right py (rho_nonneg (v := v) (T := T) j (fl x j) u)
      have b := mul_le_mul_of_nonneg_left (hR j (fl x j) u uI) E0.le
      have c := mul_nonneg E0.le (rho_nonneg (v := v) (T := T) j x u)
      rw [px]; linarith
    have s1 := card_nsmul_le_sum _ _ _ each
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at s1
    have e : E * C = ((M+1 : ℕ):ℝ) * (E * R) + E := by rw [hC]; ring
    have e2 : ((M+1 : ℕ):ℝ) * -(E * R) = -(((M+1 : ℕ):ℝ) * (E * R)) := by ring
    linarith
  by_contra c
  have c' : P x s < 0 := not_le.1 c
  have e := exp_pos (C*s)
  have := key (-(P x s)/(2*exp (C*s))) (div_pos (by linarith) (by positivity))
  have e2 : -(P x s)/(2*exp (C*s)) * exp (C*s) = -(P x s)/2 := by field_simp
  linarith

/-- **no state with fewer players in S is ever reached** when transitions into it have rate 0 -/
theorem law_stays (h : NashSysG (tsp β g M) T v) {P : St M → ℝ → ℝ} (L : IsLaw v T x0 P) {K : ℕ}
    (K0 : K ≤ inS x0) (no : ∀ x : St M, inS x < K → ∀ j, K ≤ inS (fl x j) → ∀ s ∈ Icc 0 T, rho v T j (fl x j) s = 0)
    {s : ℝ} (hs : s ∈ Icc 0 T) {x : St M} (hx : inS x < K) : P x s = 0 := by
  obtain ⟨R, R0, hR⟩ := rho_bound h
  set z : St M → ℝ → ℝ := fun x s => if inS x < K then P x s else 0 with hz
  -- the restricted system is closed
  have zd : ∀ x, ∀ u ∈ Icc 0 T, HasDerivWithinAt (z x)
      (if inS x < K then ∑ j, (z (fl x j) u * rho v T j (fl x j) u - z x u * rho v T j x u) else 0) (Icc 0 T) u := by
    intro x u hu
    by_cases c : inS x < K
    · have e : z x = P x := by funext t; simp only [hz, if_pos c]
      rw [if_pos c, e]
      refine (L.eq x u hu).congr_deriv (sum_congr rfl fun j _ => ?_)
      have q : P (fl x j) u * rho v T j (fl x j) u = z (fl x j) u * rho v T j (fl x j) u := by
        by_cases d : inS (fl x j) < K
        · simp only [hz, if_pos d]
        · rw [no x c j (not_lt.1 d) u hu, mul_zero, mul_zero]
      rw [q]
    · have e : z x = fun _ => 0 := by funext t; simp only [hz, if_neg c]
      rw [if_neg c, e]; exact hasDerivWithinAt_const u (Icc 0 T) (0:ℝ)
  set C : ℝ := 4 * (M+1 : ℕ) * R * Fintype.card (St M) with hC
  have sq : ∑ x, (z x s)^2 ≤ 0 := by
    refine MZ.le_zero_of_deriv (a := 0) (b := T) (C := C) (v := fun u => ∑ x, (z x u)^2)
      (v' := fun u => ∑ x, 2 * z x u *
        (if inS x < K then ∑ j, (z (fl x j) u * rho v T j (fl x j) u - z x u * rho v T j x u) else 0))
      (fun u hu => ?_) ?_ (fun u hu pp => ?_) s hs
    · refine HasDerivWithinAt.fun_sum fun x _ => ?_
      refine ((zd x u hu).fun_pow 2).congr_deriv ?_
      simp
    · refine le_of_eq (sum_eq_zero fun x _ => ?_)
      have : z x 0 = 0 := by
        simp only [hz]
        split
        · rename_i c
          rw [L.init, if_neg]
          intro e
          rw [e] at c
          omega
        · rfl
      rw [this]; ring
    · set S := ∑ x, (z x u)^2 with hS
      have S0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
      have le : ∀ x, (z x u)^2 ≤ S := fun x =>
        single_le_sum (f := fun x => (z x u)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
      have prod : ∀ a b : St M, |z a u| * |z b u| ≤ S := fun a b => by
        have h1 := le a
        have h2 := le b
        rw [← sq_abs] at h1 h2
        nlinarith [sq_nonneg (|z a u| - |z b u|)]
      have each : ∀ x ∈ (univ : Finset (St M)), 2 * z x u *
          (if inS x < K then ∑ j, (z (fl x j) u * rho v T j (fl x j) u - z x u * rho v T j x u) else 0)
          ≤ 4 * (M+1 : ℕ) * R * S := by
        intro x _
        split
        swap
        · rw [mul_zero]; positivity
        rw [mul_sum]
        have t : ∀ j ∈ (univ : Finset (Fin (M+1))),
            2 * z x u * (z (fl x j) u * rho v T j (fl x j) u - z x u * rho v T j x u) ≤ 4 * R * S := by
          intro j _
          have r1 := rho_nonneg (v := v) (T := T) j (fl x j) u
          have r2 := hR j (fl x j) u hu
          have r3 := rho_nonneg (v := v) (T := T) j x u
          have a1 : z x u * z (fl x j) u ≤ S :=
            (le_abs_self _).trans ((abs_mul _ _).le.trans (prod _ _))
          have a2 := mul_le_mul_of_nonneg_right a1 r1
          have a3 := mul_le_mul_of_nonneg_left r2 S0
          have a4 := mul_nonneg (mul_self_nonneg (z x u)) r3
          have a5 := mul_nonneg S0 R0
          nlinarith
        refine (sum_le_card_nsmul _ _ _ t).trans (le_of_eq ?_)
        rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      refine (sum_le_card_nsmul _ _ _ each).trans (le_of_eq ?_)
      rw [card_univ, nsmul_eq_mul, hC]; ring
  have one := single_le_sum (f := fun x => (z x s)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
  have : (z x s)^2 = 0 := le_antisymm (one.trans sq) (sq_nonneg _)
  have e : z x s = P x s := by simp only [hz, if_pos hx]
  rw [e] at this
  exact pow_eq_zero_iff two_ne_zero |>.1 this

end Law

/-- **the game**: with at least c M of the others in S, where g <= 0 from c on, a player in S does not leave;
so the number of players in S never falls below its initial value -/
theorem game_stays (ga : AntitoneOn g (Icc 0 1)) (β0 : β ≤ 0) (T0 : 0 ≤ T) (M0 : 0 < M)
    {v : Fin (M+1) → St M → ℝ → ℝ} (h : NashSysG (tsp β g M) T v) {x0 : St M} {c : ℝ}
    (gc : ∀ y ∈ Icc (0:ℝ) 1, c ≤ y → g y ≤ 0) (big : c * M ≤ (inS x0 : ℝ) - 1) :
    (∀ x : St M, inS x0 ≤ inS x → ∀ j, x j = 0 → ∀ s ∈ Icc 0 T, rho v T j x s = 0) ∧
    ∀ P, IsLaw v T x0 P → ∀ s ∈ Icc 0 T,
      (∀ x, 0 ≤ P x s) ∧ (∑ x, P x s = 1) ∧ (∀ x, inS x < inS x0 → P x s = 0) := by
  have Mr : (0:ℝ) < M := by exact_mod_cast M0
  obtain ⟨V, W, red, bd⟩ := exists_red ga β0 T0 M
  have eqv : ∀ i x, ∀ t ∈ Icc 0 T, v i x t = COORD.red V W M i x t :=
    nash_uniqueG h (red_nash red)
  have no : ∀ x : St M, inS x0 ≤ inS x → ∀ j, x j = 0 → ∀ s ∈ Icc 0 T, rho v T j x s = 0 := by
    intro x big2 j hj s hs
    have ts : T - s ∈ Icc 0 T := ⟨sub_nonneg.2 hs.2, by linarith [hs.1]⟩
    set i := othD x j with hi
    have iM : i ≤ M := othD_le x j
    have ci : c * M ≤ i := by
      have h1 := inS_zero hj
      have h2 : (inS x0 : ℝ) ≤ (i:ℝ) + 1 := by
        have : inS x0 ≤ i + 1 := by omega
        exact_mod_cast this
      linarith
    have gn : gi g M i ≤ 0 := by
      refine gc _ (mem01 iM) ?_
      rw [le_div_iff₀ Mr]; exact ci
    have p := p_nonpos ga β0 red bd iM gn ts
    unfold rho rateD
    have e1 : x j + 1 = 1 := by rw [hj]; rfl
    rw [e1, eqv j x _ ts, eqv j _ _ ts]
    unfold COORD.red
    rw [if_pos hj, Function.update_self, othD_up, if_neg one_ne_zero, ← hi]
    exact max_eq_right p
  refine ⟨no, fun P L s hs => ⟨fun x => law_nonneg h L hs x, law_mass L hs, fun x hx => ?_⟩⟩
  refine law_stays h L le_rfl (fun y hy j hj u hu => ?_) hs hx
  have y1 : (fl y j) j = 0 := by
    rcases fin2 (y j) with c0 | c1
    · exfalso
      have : fl y j = Function.update y j 1 := by unfold fl; rw [c0]; rfl
      have le : inS (fl y j) ≤ inS y := by
        rw [this]
        unfold inS
        refine card_le_card fun l hl => ?_
        rw [mem_filter] at hl ⊢
        by_cases e : l = j
        · subst e; rw [Function.update_self] at hl; exact absurd hl.2 one_ne_zero
        · rw [Function.update_of_ne e] at hl; exact hl
      omega
    · unfold fl; rw [Function.update_self, c1]; rfl
  exact no (fl y j) hj j y1 u hu

/-! ## 5. The planner -/

/-- G(y) = int_0^y g -/
noncomputable def Gp (g : ℝ → ℝ) (y : ℝ) : ℝ := ∫ z in (0:ℝ)..y, g z

/-- **the planner**: with G(1) > 0 and T > 2/G(1), from a share x in (c,1] the minimum is attained, and every
minimising flow ends with a share below c -/
theorem planner (ga : AntitoneOn g (Icc 0 1)) (gc : ContinuousOn g (Icc 0 1)) {c : ℝ} (c0 : 0 ≤ c)
    (gn : ∀ y ∈ Icc (0:ℝ) 1, c ≤ y → g y ≤ 0) (G1 : 0 < Gp g 1) (T0 : 0 < T) (TG : 2 / Gp g 1 < T)
    {mu0 : Fin 2 → ℝ} (p0 : ∀ i, 0 ≤ mu0 i) (s0 : ∑ i, mu0 i = 1) (xc : c < mu0 0) :
    (∃ w, IsLeast (costsG (m := 1) (Gp g) T mu0) w) ∧
    ∀ mu al, AdmD (m := 1) T mu0 mu al →
      (∀ w ∈ costsG (m := 1) (Gp g) T mu0, runD T mu al + Gp g (mu T 0) ≤ w) → mu T 0 < c := by
  set x := mu0 0 with hx
  have x0 : 0 < x := c0.trans_lt xc
  have x1 : x ≤ 1 := by rw [hx, ← s0]; exact single_le_sum (fun i _ => p0 i) (Finset.mem_univ 0)
  set s := sqrt x with hs
  have sp : 0 < s := sqrt_pos.2 x0
  have ss : s^2 = x := sq_sqrt x0.le
  have s1 : s ≤ 1 := by rw [hs, ← sqrt_one]; exact sqrt_le_sqrt x1
  have int : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, IntervalIntegrable g volume a b := fun a ha b hb =>
    (gc.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have I0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have I1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have Gc : ContinuousOn (Gp g) (Icc 0 1) := by
    have := intervalIntegral.continuousOn_primitive_interval (a := (0:ℝ)) (b := 1) (f := g) (μ := volume)
      (by rw [Set.uIcc_of_le zero_le_one]; exact gc.integrableOn_Icc)
    rwa [Set.uIcc_of_le zero_le_one] at this
  set F : ℝ → ℝ := fun r => Gp g (r^2) + 2*(s - r)^2/T with hF
  have sq01 : ∀ r ∈ Icc 0 s, r^2 ∈ Icc (0:ℝ) 1 := fun r hr =>
    ⟨sq_nonneg _, pow_le_one₀ hr.1 (hr.2.trans s1)⟩
  have Fc : ContinuousOn F (Icc 0 s) :=
    (Gc.comp (by fun_prop) sq01).add (by fun_prop)
  obtain ⟨r0, hr0, mn⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 sp.le) Fc
  have F0 : F 0 = 2*x/T := by simp [hF, Gp, ss]
  -- the minimiser is not 0
  have r00 : 0 < r0 := by
    rcases hr0.1.eq_or_lt with e | e
    swap; · exact e
    exfalso
    set k := |g 0| + 2/T with hk
    have k0 : 0 < k := by have := abs_nonneg (g 0); have := div_pos two_pos T0; linarith
    set r := min s (2*s/(T*k)) with hr
    have r0' : 0 < r := lt_min sp (by positivity)
    have rI : r ∈ Icc 0 s := ⟨r0'.le, min_le_left _ _⟩
    have le : Gp g (r^2) ≤ |g 0| * r^2 := by
      have i1 : ∫ z in (0:ℝ)..(r^2), g z ≤ ∫ _ in (0:ℝ)..(r^2), |g 0| := by
        refine intervalIntegral.integral_mono_on (sq_nonneg _) (int 0 I0 _ (sq01 r rI)) intervalIntegrable_const
          fun z hz => ?_
        have zI : z ∈ Icc (0:ℝ) 1 := ⟨hz.1, hz.2.trans (sq01 r rI).2⟩
        exact (ga I0 zI zI.1).trans (le_abs_self _)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at i1
      exact i1
    have m := mn rI
    simp only [mem_setOf_eq] at m
    rw [← e] at m
    have rk : r * (T*k) ≤ 2*s := by
      have := min_le_right s (2*s/(T*k))
      rw [← hr, le_div_iff₀ (mul_pos T0 k0)] at this
      exact this
    have eF : F r - F 0 = Gp g (r^2) + 2*r^2/T - 4*s*r/T := by
      rw [F0]; simp only [hF, ← ss]; ring
    have a1 : |g 0| * r^2 + 2*r^2/T = r^2 * k := by rw [hk]; ring
    have a2 : r^2 * k ≤ 2*s*r/T := by
      rw [le_div_iff₀ T0]
      have := mul_le_mul_of_nonneg_left rk r0'.le
      nlinarith
    have a3 : 2*s*r/T < 4*s*r/T :=
      div_lt_div_of_pos_right (by have := mul_pos sp r0'; linarith) T0
    linarith
  -- the flow which attains F r0
  have attain : ∃ mu al, AdmD (m := 1) T mu0 mu al ∧ mu T 0 = r0^2 ∧ runD T mu al = 2*(s - r0)^2/T := by
    obtain ⟨xs, a, adm, cost, xT⟩ := path_run T0 x1 x0.le r00 hr0.2
    have m1 : ((1:ℕ):ℝ)*T = T := by simp
    obtain ⟨mu, be, ad, mT, run⟩ := upperD_run (m := 1) one_pos T0 p0 s0 (x := xs) (al := a) (by rw [m1]; exact adm)
    refine ⟨mu, be, ad, by rw [mT, m1, xT], ?_⟩
    unfold runD
    rw [run, m1]
    have : ∫ u in (0:ℝ)..T, (xs u * (a u)^2)/2 = ∫ u in (0:ℝ)..T, (xs u * (a u)^2 + (1 - xs u) * (0:ℝ)^2)/2 := by
      congr 1; funext u; ring
    rw [this]; exact cost
  have big : F 0 < Gp g 1 := by
    rw [F0]
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith : 2*x ≤ 2) T0.le) ?_
    rw [div_lt_iff₀ T0, mul_comm]
    exact (div_lt_iff₀ G1).1 TG
  have Fr0 : F r0 ≤ F 0 := mn ⟨le_rfl, sp.le⟩
  -- beyond c the potential is at least G(1)
  have tail : ∀ y ∈ Icc (0:ℝ) 1, c ≤ y → Gp g 1 ≤ Gp g y := by
    intro y hy cy
    have e : Gp g 1 = Gp g y + ∫ z in y..1, g z := by
      unfold Gp
      rw [intervalIntegral.integral_add_adjacent_intervals (int 0 I0 y hy) (int y hy 1 I1)]
    have np : ∫ z in y..1, g z ≤ 0 := by
      have := intervalIntegral.integral_mono_on hy.2 (int y hy 1 I1)
        (intervalIntegrable_const (μ := volume) (c := (0:ℝ)))
        (fun z hz => gn z ⟨hy.1.trans hz.1, hz.2⟩ (cy.trans hz.1))
      simpa using this
    linarith
  have lower : ∀ mu al, AdmD (m := 1) T mu0 mu al → F r0 ≤ runD T mu al + Gp g (mu T 0) := by
    intro mu al ad
    have TI : T ∈ Icc 0 T := ⟨T0.le, le_rfl⟩
    set y := mu T 0 with hy
    have y0 : 0 ≤ y := (ad.simplex T TI).1 0
    have y1 : y ≤ 1 := by
      rw [hy, ← (ad.simplex T TI).2]
      exact single_le_sum (fun i _ => (ad.simplex T TI).1 i) (Finset.mem_univ 0)
    have run0 : 0 ≤ runD T mu al := by
      refine intervalIntegral.integral_nonneg T0.le fun u hu => div_nonneg (sum_nonneg fun i _ => ?_) two_pos.le
      exact mul_nonneg ((ad.simplex u hu).1 i) (sum_nonneg fun _ _ => sq_nonneg _)
    rcases le_or_gt y x with le | gt
    · have r := run_ge (m := 1) one_pos T0 p0 s0 ad (by rw [← hy, ← hx]; exact le)
      rw [← hy, ← hx, ← hs, Nat.cast_one, one_mul] at r
      have rI : sqrt y ∈ Icc 0 s := ⟨sqrt_nonneg _, sqrt_le_sqrt le⟩
      have m := mn rI
      simp only [mem_setOf_eq] at m
      have e : F (sqrt y) = Gp g y + 2*(s - sqrt y)^2/T := by simp only [hF]; rw [sq_sqrt y0]
      linarith
    · have := tail y ⟨y0, y1⟩ (xc.le.trans gt.le)
      linarith
  obtain ⟨mu1, al1, ad1, end1, run1⟩ := attain
  have val : runD T mu1 al1 + Gp g (mu1 T 0) = F r0 := by
    rw [end1, run1]; simp only [hF]; ring
  have least : IsLeast (costsG (m := 1) (Gp g) T mu0) (F r0) := by
    refine ⟨⟨mu1, al1, ad1, val.symm⟩, ?_⟩
    rintro w ⟨mu, al, ad, rfl⟩
    exact lower mu al ad
  refine ⟨⟨_, least⟩, fun mu al ad opt => ?_⟩
  by_contra bad
  have TI : T ∈ Icc 0 T := ⟨T0.le, le_rfl⟩
  have y0 : 0 ≤ mu T 0 := (ad.simplex T TI).1 0
  have y1 : mu T 0 ≤ 1 := by
    rw [← (ad.simplex T TI).2]
    exact single_le_sum (fun i _ => (ad.simplex T TI).1 i) (Finset.mem_univ 0)
  have run0 : 0 ≤ runD T mu al := by
    refine intervalIntegral.integral_nonneg T0.le fun u hu => div_nonneg (sum_nonneg fun i _ => ?_) two_pos.le
    exact mul_nonneg ((ad.simplex u hu).1 i) (sum_nonneg fun _ _ => sq_nonneg _)
  have t := tail (mu T 0) ⟨y0, y1⟩ (not_lt.1 bad)
  have o := opt (F r0) least.1
  linarith

/-! ## 6. The linear example g(y) = 2(1-2y) + c0, only players in S pay -/

noncomputable def glin (c0 y : ℝ) : ℝ := 2*(1-2*y) + c0

/-- **the example**, 0 < c0 < 2, c = (2+c0)/4, beta = 0 -/
theorem linear_example {c0 T : ℝ} (c00 : 0 < c0) (c02 : c0 < 2) (T0 : 0 < T) {M : ℕ} (M0 : 0 < M)
    (x0 : St M) (start : (2+c0)/4 * M ≤ (inS x0 : ℝ) - 1) :
    -- the game has exactly one solution of its Nash system
    (∃ v, NashSysG (tsp 0 (glin c0) M) T v) ∧
    (∀ v v', NashSysG (tsp 0 (glin c0) M) T v → NashSysG (tsp 0 (glin c0) M) T v' →
      ∀ i x, ∀ t ∈ Icc 0 T, v i x t = v' i x t) ∧
    -- the share of players in S never falls below its initial value
    (∀ v, NashSysG (tsp 0 (glin c0) M) T v →
      (∃ P, IsLaw v T x0 P) ∧ ∀ P, IsLaw v T x0 P → ∀ s ∈ Icc 0 T,
        (∀ x, 0 ≤ P x s) ∧ (∑ x, P x s = 1) ∧ (∀ x, inS x < inS x0 → P x s = 0)) ∧
    -- for T > 2/c0 the planner from the same share ends below c
    (2/c0 < T → ∀ mu0 : Fin 2 → ℝ, (∀ i, 0 ≤ mu0 i) → ∑ i, mu0 i = 1 → mu0 0 = (inS x0 : ℝ)/(M+1) →
      (2+c0)/4 < mu0 0 ∧
      (∃ w, IsLeast (costsG (m := 1) (Gp (glin c0)) T mu0) w) ∧
      ∀ mu al, AdmD (m := 1) T mu0 mu al →
        (∀ w ∈ costsG (m := 1) (Gp (glin c0)) T mu0, runD T mu al + Gp (glin c0) (mu T 0) ≤ w) →
        mu T 0 < (2+c0)/4) := by
  have ga : AntitoneOn (glin c0) (Icc 0 1) := fun a _ b _ ab => by unfold glin; linarith
  have gc : ContinuousOn (glin c0) (Icc 0 1) := by unfold glin; fun_prop
  have gn : ∀ y ∈ Icc (0:ℝ) 1, (2+c0)/4 ≤ y → glin c0 y ≤ 0 := fun y _ h => by unfold glin; linarith
  obtain ⟨V, W, rd, _⟩ := exists_red ga (β := 0) le_rfl T0.le M
  refine ⟨⟨_, red_nash rd⟩, fun v v' h h' => nash_uniqueG h h', fun v h => ?_, fun TG mu0 p0 s0 hx => ?_⟩
  · exact ⟨law_exists h T0.le x0, (game_stays ga le_rfl T0.le M0 h gn start).2⟩
  have G1 : Gp (glin c0) 1 = c0 := by
    unfold Gp glin
    have d : ∀ z ∈ uIcc (0:ℝ) 1, HasDerivAt (fun z => (2+c0)*z - 2*z^2) (2*(1-2*z) + c0) z := fun z _ => by
      have := ((hasDerivAt_id z).const_mul (2+c0)).sub ((hasDerivAt_pow 2 z).const_mul 2)
      refine this.congr_deriv ?_
      simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d
      ((show Continuous fun z : ℝ => 2*(1-2*z) + c0 by fun_prop).intervalIntegrable _ _)]
    ring
  have share : (2+c0)/4 < mu0 0 := by
    have Mr : (0:ℝ) < M := by exact_mod_cast M0
    rw [hx, lt_div_iff₀ (by positivity)]
    nlinarith
  have p := planner ga gc (c := (2+c0)/4) (by positivity) gn (by rw [G1]; exact c00) T0 (by rw [G1]; exact TG)
    p0 s0 share
  exact ⟨share, p.1, p.2⟩

end COORD

#print axioms COORD.exists_red
#print axioms COORD.cone
#print axioms COORD.p_nonpos
#print axioms COORD.red_nash
#print axioms COORD.law_exists
#print axioms COORD.game_stays
#print axioms COORD.planner
#print axioms COORD.linear_example
