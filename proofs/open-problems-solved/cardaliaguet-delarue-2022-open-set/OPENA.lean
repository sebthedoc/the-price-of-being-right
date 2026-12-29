/- OPENA.lean: sections O1 and O3 of the proof: the game with an arbitrary terminal cost vector near F0,
the linear equations for X, Gam_i and the energies, and facts (1) to (6).  Everything is a statement about
finite systems of differential equations on the configurations x : Fin (M+1) -> Fin (m+1).
t = real time to go in [0, 1/m]; s = m t. -/
import GENG

set_option linter.all false
set_option maxHeartbeats 800000

namespace OPEN

open Set Real Finset Filter Exit
open scoped Topology NNReal

/-! ## 1. Two tools: first touching, and global existence -/

/-- finitely many functions, positive at 0, with positive left derivative wherever one of them is the
first to vanish, stay positive -/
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

/-! ## 2. Configurations, costs, the Nash system -/

variable {m M : ℕ}

/-- a configuration of the N = M+1 players -/
abbrev Cfg (m M : ℕ) := Fin (M+1) → Fin (m+1)

/-- number of players in state k (zeta_k) -/
def cnt (x : Cfg m M) (k : Fin (m+1)) : ℕ := (univ.filter fun j => x j = k).card

/-- number of players other than j in state k -/
def others (j : Fin (M+1)) (x : Cfg m M) (k : Fin (m+1)) : ℕ := ((univ.erase j).filter fun i => x i = k).card

/-- terminal cost of player j for the cost vector F: F_{own state}(numbers of the others) -/
noncomputable def tc (F : Fin (m+1) → (Fin (m+1) → ℕ) → ℝ) (j : Fin (M+1)) (x : Cfg m M) : ℝ :=
  F (x j) (others j x)

/-- the base cost vector: mean-zero gradient of G(mu_0), G' = g; d = m+1 -/
noncomputable def F0 (g : ℝ → ℝ) (M : ℕ) (i : Fin (m+1)) (c : Fin (m+1) → ℕ) : ℝ :=
  (if i = 0 then g ((c 0 : ℝ)/M) else 0) - g ((c 0 : ℝ)/M)/((m:ℝ)+1)

/-- the base cost g of O1 (Lipschitz with constant 8 A^2 is all that is used of |g'| <= 8 A^2) -/
structure Base (A : ℝ) (g : ℝ → ℝ) : Prop where
  anti : AntitoneOn g (Icc 0 1)
  low : ∀ y ∈ Icc (0:ℝ) (1/(4*A)), g y = A
  high : ∀ y ∈ Icc (1/(2*A)) (1:ℝ), g y = 1
  lip : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |g x - g y| ≤ 8*A^2*|x - y|

/-- everything assumed about the data: m+1 >= 2 states, A large enough for facts (1)-(6), M large, and F
within 1/200 of F0 at every configuration of M others -/
structure Data (m M : ℕ) (A : ℝ) (g : ℝ → ℝ) (F : Fin (m+1) → (Fin (m+1) → ℕ) → ℝ) : Prop where
  m0 : 0 < m
  A2 : 2 ≤ A
  big : 1600 * A^2 ≤ M
  base : Base A g
  close : ∀ i c, ∑ k, c k = M → |F i c - F0 g M i c| ≤ 1/200

noncomputable def Jc (m : ℕ) (A : ℝ) : ℝ := (A-1)/((m:ℝ)+1)
noncomputable def Z (s v : ℝ) : ℝ := v/(1+v*s/2)

lemma sum_others (j : Fin (M+1)) (x : Cfg m M) : ∑ k, others j x k = M := by
  unfold others
  rw [← card_eq_sum_card_fiberwise (fun _ _ => mem_univ _), card_erase_of_mem (mem_univ j), card_univ,
    Fintype.card_fin, Nat.add_sub_cancel]

lemma others_le (j : Fin (M+1)) (x : Cfg m M) (k : Fin (m+1)) : others j x k ≤ M :=
  (single_le_sum (f := others j x) (fun _ _ => Nat.zero_le _) (mem_univ k)).trans (sum_others j x).le

/-- number of players in state 0 = that of the others, plus one if j is there -/
lemma cnt_others (j : Fin (M+1)) (x : Cfg m M) (k : Fin (m+1)) :
    cnt x k = others j x k + if x j = k then 1 else 0 := by
  unfold cnt others
  rw [filter_erase]
  by_cases h : x j = k
  · have mem : j ∈ univ.filter (fun i => x i = k) := mem_filter.2 ⟨mem_univ _, h⟩
    rw [if_pos h, card_erase_add_one mem]
  · have nm : j ∉ univ.filter (fun i => x i = k) := fun q => h (mem_filter.1 q).2
    rw [if_neg h, erase_eq_of_notMem nm, add_zero]

lemma cnt_le (x : Cfg m M) (k : Fin (m+1)) : cnt x k ≤ M+1 :=
  (card_filter_le _ _).trans (by simp)

/-- h(c) = (A - g(c/M))/(A-1), constant after M -/
noncomputable def hf (A : ℝ) (g : ℝ → ℝ) (M c : ℕ) : ℝ := (A - g ((min c M : ℕ)/(M:ℝ)))/(A-1)

section
variable {A : ℝ} {g : ℝ → ℝ} {F : Fin (m+1) → (Fin (m+1) → ℕ) → ℝ}

lemma Data.M0 (D : Data m M A g F) : (0:ℝ) < M := by nlinarith [D.big, D.A2]
lemma Data.d2 (D : Data m M A g F) : (2:ℝ) ≤ (m:ℝ)+1 := by
  have : (1:ℝ) ≤ m := by exact_mod_cast D.m0
  linarith
lemma Data.J0 (D : Data m M A g F) : 0 ≤ Jc m A :=
  div_nonneg (by linarith [D.A2]) (by positivity)

lemma Data.mem01 (D : Data m M A g F) {c : ℕ} (h : c ≤ M) : (c:ℝ)/M ∈ Icc (0:ℝ) 1 :=
  ⟨by positivity, (div_le_one D.M0).2 (by exact_mod_cast h)⟩

lemma Data.g_range (D : Data m M A g F) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : 1 ≤ g y ∧ g y ≤ A := by
  have A2 := D.A2
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have g0 : g 0 = A := D.base.low 0 ⟨le_rfl, by positivity⟩
  have g1 : g 1 = 1 := D.base.high 1 ⟨by rw [div_le_one (by linarith)]; linarith, le_rfl⟩
  exact ⟨g1 ▸ D.base.anti hy o hy.2, g0 ▸ D.base.anti z hy hy.1⟩

lemma Data.h_range (D : Data m M A g F) (c : ℕ) : 0 ≤ hf A g M c ∧ hf A g M c ≤ 1 := by
  have r := D.g_range (D.mem01 (min_le_right c M))
  have a : 0 < A - 1 := by linarith [D.A2]
  refine ⟨div_nonneg (by linarith [r.2]) a.le, (div_le_one a).2 (by linarith [r.1])⟩

lemma Data.h_mono (D : Data m M A g F) {a b : ℕ} (ab : a ≤ b) : hf A g M a ≤ hf A g M b := by
  have a1 : 0 < A - 1 := by linarith [D.A2]
  refine div_le_div_of_nonneg_right (sub_le_sub_left ?_ _) a1.le
  refine D.base.anti (D.mem01 (min_le_right a M)) (D.mem01 (min_le_right b M)) ?_
  exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_min_right M ab) D.M0.le

lemma Data.g_eq (D : Data m M A g F) {c : ℕ} (cM : c ≤ M) : g ((c:ℝ)/M) = A - (A-1) * hf A g M c := by
  have a1 : A - 1 ≠ 0 := by linarith [D.A2]
  unfold hf
  rw [min_eq_left cM]
  field_simp
  ring

/-- one step of h costs at most 8A^2/((A-1)M) -/
lemma Data.h_step (D : Data m M A g F) (c : ℕ) : hf A g M (c+1) - hf A g M c ≤ 8*A^2/((A-1)*M) := by
  have a1 : 0 < A - 1 := by linarith [D.A2]
  have M0 := D.M0
  have l := D.base.lip _ (D.mem01 (min_le_right c M)) _ (D.mem01 (min_le_right (c+1) M))
  have dist : |((min c M : ℕ):ℝ)/M - ((min (c+1) M : ℕ):ℝ)/M| ≤ 1/M := by
    have h1 : min c M ≤ min (c+1) M := by omega
    have h2 : min (c+1) M ≤ min c M + 1 := by omega
    have h1' : ((min c M : ℕ):ℝ) ≤ ((min (c+1) M : ℕ):ℝ) := by exact_mod_cast h1
    have h2' : ((min (c+1) M : ℕ):ℝ) ≤ ((min c M : ℕ):ℝ) + 1 := by exact_mod_cast h2
    rw [← sub_div, abs_div, abs_of_pos M0, div_le_div_iff_of_pos_right M0, abs_le]
    constructor <;> linarith
  have l2 := (le_abs_self _).trans (l.trans (mul_le_mul_of_nonneg_left dist (by positivity)))
  unfold hf
  rw [← sub_div, div_le_iff₀ a1]
  refine le_trans (by linarith) (l2.trans (le_of_eq ?_))
  field_simp

/-- J om <= 1/400, so eps1 = 1/200 + J om <= 1/100 -/
lemma Data.Jom (D : Data m M A g F) : Jc m A * (8*A^2/((A-1)*M)) ≤ 1/200 := by
  have a1 : A - 1 ≠ 0 := by linarith [D.A2]
  have M0 := D.M0
  have e : Jc m A * (8*A^2/((A-1)*M)) = 8*A^2/(((m:ℝ)+1)*M) := by
    unfold Jc; field_simp
  rw [e, div_le_iff₀ (mul_pos (by positivity) M0)]
  have := mul_le_mul_of_nonneg_right D.d2 M0.le
  nlinarith [D.big]

/-! ### bounds on the terminal cost -/

lemma Data.tc_bounds (D : Data m M A g F) (j : Fin (M+1)) (x : Cfg m M) :
    -(A/((m:ℝ)+1)) - 1/200 ≤ tc F j x ∧ tc F j x ≤ A - A/((m:ℝ)+1) + 1/200 ∧
    (x j ≠ 0 → tc F j x ≤ -(1/((m:ℝ)+1)) + 1/200) := by
  have c := abs_le.1 (D.close (x j) (others j x) (sum_others j x))
  have r := D.g_range (D.mem01 (others_le j x 0))
  have d2 := D.d2
  have d0 : (0:ℝ) < (m:ℝ)+1 := by positivity
  set y := g ((others j x 0 : ℝ)/M) with hy
  have q1 : y/((m:ℝ)+1) ≤ A/((m:ℝ)+1) := div_le_div_of_nonneg_right r.2 d0.le
  have q2 : 1/((m:ℝ)+1) ≤ y/((m:ℝ)+1) := div_le_div_of_nonneg_right r.1 d0.le
  have q3 : y - y/((m:ℝ)+1) ≤ A - A/((m:ℝ)+1) := by
    have h : 0 ≤ (A - y) * (1 - 1/((m:ℝ)+1)) := by
      refine mul_nonneg (by linarith [r.2]) (sub_nonneg.2 ?_)
      rw [div_le_one d0]; linarith
    have e : (A - y) * (1 - 1/((m:ℝ)+1)) = (A - A/((m:ℝ)+1)) - (y - y/((m:ℝ)+1)) := by ring
    linarith
  have q4 : y/((m:ℝ)+1) ≤ y := div_le_self (by linarith [r.1]) (by linarith)
  have q5 : 0 ≤ A - A/((m:ℝ)+1) := by
    have := div_le_self (show 0 ≤ A by linarith [D.A2]) (show (1:ℝ) ≤ (m:ℝ)+1 by linarith)
    linarith
  unfold tc
  unfold F0 at c
  rw [← hy] at c
  by_cases h : x j = 0
  · rw [if_pos h] at c
    have q6 : 0 ≤ A/((m:ℝ)+1) := div_nonneg (by linarith [D.A2]) d0.le
    exact ⟨by linarith [c.1], by linarith [c.2], fun q => absurd h q⟩
  · rw [if_neg h] at c
    exact ⟨by linarith [c.1], by linarith [c.2], fun _ => by linarith [c.2]⟩

end

/-! ### the open set O of potentials -/

/-- mean-zero gradient of a potential: d Phi/d mu_i minus the average over i -/
noncomputable def mzGrad (Φ : (Fin (m+1) → ℝ) → ℝ) (i : Fin (m+1)) (μ : Fin (m+1) → ℝ) : ℝ :=
  fderiv ℝ Φ μ (Pi.single i 1) - (∑ j, fderiv ℝ Φ μ (Pi.single j 1))/((m:ℝ)+1)

/-- O: C^1 potentials whose mean-zero gradient is within 1/200 of that of Phi0(mu) = G(mu_0) on the simplex -/
structure InO (g : ℝ → ℝ) (Φ : (Fin (m+1) → ℝ) → ℝ) : Prop where
  smooth : ContDiff ℝ 1 Φ
  close : ∀ μ ∈ stdSimplex ℝ (Fin (m+1)), ∀ i,
    |mzGrad Φ i μ - ((if i = 0 then g (μ 0) else 0) - g (μ 0)/((m:ℝ)+1))| ≤ 1/200

/-- the terminal cost vector of the game with potential Phi: the gradient at the empirical measure of the others -/
noncomputable def Fpot (Φ : (Fin (m+1) → ℝ) → ℝ) (M : ℕ) (i : Fin (m+1)) (c : Fin (m+1) → ℕ) : ℝ :=
  mzGrad Φ i (fun k => (c k : ℝ)/M)

lemma InO.close_F {g : ℝ → ℝ} {Φ : (Fin (m+1) → ℝ) → ℝ} (h : InO g Φ) {M : ℕ} (M0 : 0 < M)
    (i : Fin (m+1)) (c : Fin (m+1) → ℕ) (hc : ∑ k, c k = M) : |Fpot Φ M i c - F0 g M i c| ≤ 1/200 := by
  have Mr : (0:ℝ) < M := by exact_mod_cast M0
  have mem : (fun k => (c k : ℝ)/M) ∈ stdSimplex ℝ (Fin (m+1)) := by
    refine ⟨fun k => by positivity, ?_⟩
    rw [← sum_div, ← Nat.cast_sum, hc, div_self Mr.ne']
  exact h.close _ mem i

/-! ## 3. Linear backward equations along the equilibrium rates -/

/-- the generator of the chain under the rates of v, at time to go t -/
noncomputable def gen (v : Fin (M+1) → Cfg m M → ℝ → ℝ) (f : Cfg m M → ℝ → ℝ) (x : Cfg m M) (t : ℝ) : ℝ :=
  ∑ j, ∑ k, rateD v j x k t * (f (Function.update x j k) t - f x t)

/-- df/dt = gen f + c, f(.,0) = f0 -/
structure Lin (v : Fin (M+1) → Cfg m M → ℝ → ℝ) (T : ℝ) (c : Cfg m M → ℝ → ℝ) (f0 : Cfg m M → ℝ)
    (f : Cfg m M → ℝ → ℝ) : Prop where
  init : ∀ x, f x 0 = f0 x
  eq : ∀ x, ∀ t ∈ Icc 0 T, HasDerivWithinAt (f x) (gen v f x t + c x t) (Icc 0 T) t

section
variable {v : Fin (M+1) → Cfg m M → ℝ → ℝ} {T : ℝ} {c c' : Cfg m M → ℝ → ℝ} {f0 f0' : Cfg m M → ℝ}
  {f f' : Cfg m M → ℝ → ℝ}

lemma rate_nonneg (i : Fin (M+1)) (x : Cfg m M) (k : Fin (m+1)) (t : ℝ) : 0 ≤ rateD v i x k t :=
  le_max_right _ _

/-- a rate is zero, or the drop of the value -/
lemma rate_mul (i : Fin (M+1)) (x : Cfg m M) (k : Fin (m+1)) (t : ℝ) :
    rateD v i x k t * (v i (Function.update x i k) t - v i x t) = -(rateD v i x k t)^2 := by
  unfold rateD
  rcases le_total (v i x t - v i (Function.update x i k) t) 0 with h | h
  · rw [max_eq_right h]; ring
  · rw [max_eq_left h]; ring

lemma Lin.add (h : Lin v T c f0 f) (h' : Lin v T c' f0' f') :
    Lin v T (fun x t => c x t + c' x t) (fun x => f0 x + f0' x) (fun x t => f x t + f' x t) := by
  refine ⟨fun x => by rw [h.init, h'.init], fun x t ht => ((h.eq x t ht).add (h'.eq x t ht)).congr_deriv ?_⟩
  have e : gen v (fun x t => f x t + f' x t) x t = gen v f x t + gen v f' x t := by
    unfold gen
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [e]; ring

lemma Lin.smul (h : Lin v T c f0 f) (a : ℝ) :
    Lin v T (fun x t => a * c x t) (fun x => a * f0 x) (fun x t => a * f x t) := by
  refine ⟨fun x => by rw [h.init], fun x t ht => ((h.eq x t ht).const_mul a).congr_deriv ?_⟩
  have e : gen v (fun x t => a * f x t) x t = a * gen v f x t := by
    unfold gen
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [e]; ring

lemma Lin.sub (h : Lin v T c f0 f) (h' : Lin v T c' f0' f') :
    Lin v T (fun x t => c x t - c' x t) (fun x => f0 x - f0' x) (fun x t => f x t - f' x t) := by
  have := h.add (h'.smul (-1))
  simpa only [neg_one_mul, ← sub_eq_add_neg] using this

lemma Lin.const (a : ℝ) : Lin v T (fun _ _ => 0) (fun _ => a) (fun _ _ => a) :=
  ⟨fun _ => rfl, fun x t _ => (hasDerivAt_const t a).hasDerivWithinAt.congr_deriv (by simp [gen])⟩

lemma Lin.cont (h : Lin v T c f0 f) (x : Cfg m M) : ContinuousOn (f x) (Icc 0 T) :=
  fun t ht => (h.eq x t ht).continuousWithinAt

/-- maximum principle -/
theorem Lin.nonneg (h : Lin v T c f0 f) (c0 : ∀ x, ∀ t ∈ Icc 0 T, 0 ≤ c x t) (i0 : ∀ x, 0 ≤ f0 x) :
    ∀ x, ∀ t ∈ Icc 0 T, 0 ≤ f x t := by
  intro x t ht
  by_contra neg
  have neg' : f x t < 0 := not_le.1 neg
  have t0 : 0 ≤ t := ht.1
  set κ : ℝ := -(f x t)/(2*(1+t)) with hκ
  have κ0 : 0 < κ := div_pos (by linarith) (by positivity)
  have pos := touch (T := T) (fun x t => f x t + κ*(1+t))
    (fun x => (h.cont x).add (by fun_prop))
    (fun x => by simp only [h.init, add_zero, mul_one]; linarith [i0 x])
    (fun u hu x z all => by
      have uI : u ∈ Icc 0 T := Ioc_subset_Icc_self hu
      have d := (h.eq x u uI).add ((((hasDerivAt_id u).const_add 1).const_mul κ).hasDerivWithinAt (s := Icc 0 T))
      refine ⟨gen v f x u + c x u + κ*1, ?_, left hu d⟩
      have g0 : 0 ≤ gen v f x u := by
        refine sum_nonneg fun j _ => sum_nonneg fun k _ => mul_nonneg (rate_nonneg _ _ _ _) ?_
        have a := all (Function.update x j k)
        have z' : f x u + κ*(1+u) = 0 := z
        linarith
      linarith [c0 x u uI])
    x t ht
  have e : κ*(1+t) = -(f x t)/2 := by
    have : (1:ℝ)+t ≠ 0 := by positivity
    rw [hκ]; field_simp
  linarith

theorem Lin.le (h : Lin v T c f0 f) (h' : Lin v T c' f0' f') (cc : ∀ x, ∀ t ∈ Icc 0 T, c x t ≤ c' x t)
    (ii : ∀ x, f0 x ≤ f0' x) : ∀ x, ∀ t ∈ Icc 0 T, f x t ≤ f' x t := fun x t ht => by
  have := (h'.sub h).nonneg (fun x t ht => sub_nonneg.2 (cc x t ht)) (fun x => sub_nonneg.2 (ii x)) x t ht
  linarith

theorem Lin.unique (h : Lin v T c f0 f) (h' : Lin v T c f0 f') : ∀ x, ∀ t ∈ Icc 0 T, f x t = f' x t :=
  fun x t ht => le_antisymm (h.le h' (fun _ _ _ => le_rfl) (fun _ => le_rfl) x t ht)
    (h'.le h (fun _ _ _ => le_rfl) (fun _ => le_rfl) x t ht)

lemma rate_cont (vc : ∀ i x, ContinuousOn (v i x) (Icc 0 T)) (i : Fin (M+1)) (x : Cfg m M) (k : Fin (m+1)) :
    ContinuousOn (fun t => rateD v i x k t) (Icc 0 T) :=
  ((vc i x).sub (vc i _)).sup continuousOn_const

/-- every linear equation with continuous rates and source has a solution -/
theorem lin_exists (T0 : 0 ≤ T) (vc : ∀ i x, ContinuousOn (v i x) (Icc 0 T))
    (cc : ∀ x, ContinuousOn (c x) (Icc 0 T)) (f0 : Cfg m M → ℝ) : ∃ f, Lin v T c f0 f := by
  have bd : ∀ i x k, ∃ B : ℝ, ∀ t ∈ Icc 0 T, rateD v i x k t ≤ B := by
    intro i x k
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (rate_cont vc i x k)
    exact ⟨B, fun t ht => (le_abs_self _).trans (hB t ht)⟩
  choose B hB using bd
  have cb : ∀ x, ∃ B : ℝ, ∀ t ∈ Icc 0 T, |c x t| ≤ B := fun x =>
    isCompact_Icc.exists_bound_of_continuousOn (cc x)
  choose Bc hBc using cb
  have Bc0 : ∀ x, 0 ≤ Bc x := fun x => (abs_nonneg _).trans (hBc x 0 ⟨le_rfl, T0⟩)
  have B0 : ∀ i x k, 0 ≤ B i x k := fun i x k => (rate_nonneg _ _ _ _).trans (hB i x k 0 ⟨le_rfl, T0⟩)
  set F : ℝ → (Cfg m M → ℝ) → (Cfg m M → ℝ) := fun t y x =>
    (∑ j, ∑ k, rateD v j x k t * (y (Function.update x j k) - y x)) + c x t with hF
  set K : ℝ := ∑ x : Cfg m M, ∑ j, ∑ k, B j x k * 2 with hK
  have K0 : 0 ≤ K := sum_nonneg fun x _ => sum_nonneg fun j _ => sum_nonneg fun k _ =>
    mul_nonneg (B0 _ _ _) zero_le_two
  set Cc : ℝ := ∑ x, Bc x with hCc
  have C0 : 0 ≤ Cc := sum_nonneg fun x _ => Bc0 x
  have lip : ∀ t ∈ Icc 0 T, LipschitzWith K.toNNReal (F t) := by
    intro t ht
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    rw [Real.coe_toNNReal _ K0, dist_eq_norm, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg K0 (norm_nonneg _))).2 fun x => ?_
    have le : (∑ j, ∑ k, B j x k * 2) ≤ K :=
      single_le_sum (f := fun x => ∑ j, ∑ k, B j x k * 2)
        (fun x _ => sum_nonneg fun j _ => sum_nonneg fun k _ => mul_nonneg (B0 _ _ _) zero_le_two) (mem_univ x)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right le (norm_nonneg _))
    have e : (F t y - F t z) x
        = ∑ j, ∑ k, rateD v j x k t * ((y - z) (Function.update x j k) - (y - z) x) := by
      simp only [hF, Pi.sub_apply]
      rw [add_sub_add_right_eq_sub, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [e, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    rw [norm_mul, Real.norm_of_nonneg (rate_nonneg _ _ _ _), mul_assoc]
    refine mul_le_mul (hB j x k t ht) ?_ (norm_nonneg _) (B0 _ _ _)
    refine (norm_sub_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add (norm_le_pi_norm (y - z) _) (norm_le_pi_norm (y - z) _)
  obtain ⟨y, y0, yd⟩ := ode_global T0 F K.toNNReal Cc.toNNReal lip
    (fun y => continuousOn_pi.2 fun x => by
      show ContinuousOn (fun t => (∑ j, ∑ k, rateD v j x k t * (y (Function.update x j k) - y x)) + c x t) (Icc 0 T)
      have h1 : ∀ j k, ContinuousOn (fun t => rateD v j x k t * (y (Function.update x j k) - y x)) (Icc 0 T) :=
        fun j k => (rate_cont vc _ _ _).mul continuousOn_const
      exact (continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun k _ => h1 j k).add (cc x))
    (fun t ht => by
      rw [Real.coe_toNNReal _ C0]
      refine (pi_norm_le_iff_of_nonneg C0).2 fun x => ?_
      have e : F t 0 x = c x t := by simp [hF]
      rw [e, Real.norm_eq_abs]
      exact (hBc x t ht).trans (single_le_sum (f := Bc) (fun x _ => Bc0 x) (mem_univ x)))
    f0
  refine ⟨fun x t => y t x, fun x => congrFun y0 x, fun x t ht => ?_⟩
  exact hasDerivWithinAt_pi.1 (yd t ht) x

end

/-! ## 4. The Nash system with cost vector F: existence, uniqueness, bounds, symmetry -/

section
variable {A : ℝ} {g : ℝ → ℝ} {F : Fin (m+1) → (Fin (m+1) → ℕ) → ℝ} {T : ℝ}
  {v : Fin (M+1) → Cfg m M → ℝ → ℝ}

/-- the value of a player solves the linear equation with source his running cost -/
lemma nash_lin {tc0 : Fin (M+1) → Cfg m M → ℝ} (h : NashSysG tc0 T v) (i : Fin (M+1)) :
    Lin v T (fun x t => (∑ k, (rateD v i x k t)^2)/2) (tc0 i) (v i) := by
  refine ⟨h.init i, fun x t ht => (h.eq i x t ht).congr_deriv ?_⟩
  unfold gen
  rw [← add_sum_erase univ (fun j => ∑ k, rateD v j x k t * (v i (Function.update x j k) t - v i x t))
    (mem_univ i)]
  have e : ∑ k, rateD v i x k t * (v i (Function.update x i k) t - v i x t) = -∑ k, (rateD v i x k t)^2 := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun k _ => rate_mul _ _ _ _
  rw [e]; ring

lemma nash_cont {tc0 : Fin (M+1) → Cfg m M → ℝ} (h : NashSysG tc0 T v) (i : Fin (M+1)) (x : Cfg m M) :
    ContinuousOn (v i x) (Icc 0 T) := (nash_lin h i).cont x

/-- min F <= v <= max F, and a player in a target can stay there -/
theorem nash_bounds (D : Data m M A g F) (h : NashSysG (tc F) T v) (i : Fin (M+1)) (x : Cfg m M) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    -(A/((m:ℝ)+1)) - 1/200 ≤ v i x t ∧ v i x t ≤ A - A/((m:ℝ)+1) + 1/200 ∧
    (x i ≠ 0 → v i x t ≤ -(1/((m:ℝ)+1)) + 1/200) := by
  have low : ∀ i x, ∀ t ∈ Icc 0 T, -(A/((m:ℝ)+1)) - 1/200 ≤ v i x t := by
    intro i x t ht
    have l := (Lin.const (v := v) (T := T) (-(A/((m:ℝ)+1)) - 1/200)).le (nash_lin h i)
      (fun _ _ _ => by positivity) (fun x => (D.tc_bounds i x).1) x t ht
    exact l
  -- upper bounds on an index set closed under the moves of the other players
  have up : ∀ (P : Fin (M+1) × Cfg m M → Prop) (hi : ℝ), (∀ q, P q → tc F q.1 q.2 ≤ hi) →
      (∀ q, P q → ∀ j ∈ univ.erase q.1, ∀ k, P (q.1, Function.update q.2 j k)) →
      ∀ q, P q → ∀ t ∈ Icc 0 T, v q.1 q.2 t ≤ hi := by
    intro P hi init closed q hq t ht
    by_contra big
    have big' : hi < v q.1 q.2 t := not_le.1 big
    have t0 : 0 ≤ t := ht.1
    set κ : ℝ := (v q.1 q.2 t - hi)/(2*(1+t)) with hκ
    have κ0 : 0 < κ := div_pos (by linarith) (by positivity)
    have pos := touch (T := T) (ι := {q // P q}) (fun q t => hi - v q.1.1 q.1.2 t + κ*(1+t))
      (fun q => (continuousOn_const.sub (nash_cont h _ _)).add (by fun_prop))
      (fun q => by
        have := init q.1 q.2
        simp only [h.init, add_zero, mul_one]; linarith)
      (fun u hu q z all => by
        have uI : u ∈ Icc 0 T := Ioc_subset_Icc_self hu
        obtain ⟨⟨i, x⟩, hq⟩ := q
        dsimp only at z all ⊢
        have d := ((h.eq i x u uI).const_sub hi).add
          ((((hasDerivAt_id u).const_add 1).const_mul κ).hasDerivWithinAt (s := Icc 0 T))
        refine ⟨_, ?_, left hu d⟩
        have s0 : (∑ j ∈ univ.erase i, ∑ k, rateD v j x k u * (v i (Function.update x j k) u - v i x u)) ≤ 0 := by
          refine sum_nonpos fun j hj => sum_nonpos fun k _ =>
            mul_nonpos_of_nonneg_of_nonpos (rate_nonneg _ _ _ _) ?_
          have a := all ⟨(i, Function.update x j k), closed (i, x) hq j hj k⟩
          dsimp only at a
          linarith
        have r0 : 0 ≤ ∑ k, (rateD v i x k u)^2 := sum_nonneg fun k _ => sq_nonneg _
        linarith)
      ⟨q, hq⟩ t ht
    have e : κ*(1+t) = (v q.1 q.2 t - hi)/2 := by
      have : (1:ℝ)+t ≠ 0 := by positivity
      rw [hκ]; field_simp
    dsimp only at pos
    linarith
  refine ⟨low i x t ht, ?_, fun ne => ?_⟩
  · exact up (fun _ => True) _ (fun q _ => (D.tc_bounds q.1 q.2).2.1) (fun _ _ _ _ _ => trivial)
      (i, x) trivial t ht
  · refine up (fun q => q.2 q.1 ≠ 0) _ (fun q hq => (D.tc_bounds q.1 q.2).2.2 hq) (fun q hq j hj k => ?_)
      (i, x) ne t ht
    show Function.update q.2 j k q.1 ≠ 0
    rw [Function.update_of_ne (ne_of_mem_erase hj).symm]
    exact hq

/-- **existence** of a solution of the Nash system for every F within 1/200 of F0 -/
theorem nash_exists (D : Data m M A g F) (T0 : 0 ≤ T) :
    ∃ v : Fin (M+1) → Cfg m M → ℝ → ℝ, NashSysG (tc F) T v := by
  set lo : ℝ := -(A/((m:ℝ)+1)) - 1/200 with hlo
  set hi : ℝ := A - A/((m:ℝ)+1) + 1/200 with hhi
  have lohi : lo ≤ hi := (D.tc_bounds 0 (fun _ => 0)).1.trans (D.tc_bounds 0 (fun _ => 0)).2.1
  set I := Fin (M+1) × Cfg m M
  set cl : (I → ℝ) → I → ℝ := fun y q => max lo (min hi (y q)) with hcl
  set R : (I → ℝ) → Fin (M+1) → Cfg m M → Fin (m+1) → ℝ := fun y i x k =>
    max (cl y (i, x) - cl y (i, Function.update x i k)) 0 with hR
  set G : (I → ℝ) → (I → ℝ) := fun y q =>
    (-1/2) * (∑ k, R y q.1 q.2 k * R y q.1 q.2 k)
      + ∑ j ∈ univ.erase q.1, ∑ k, R y j q.2 k * (cl y (q.1, Function.update q.2 j k) - cl y (q.1, q.2)) with hG
  have clb : ∀ y q, lo ≤ cl y q ∧ cl y q ≤ hi := fun y q => ⟨le_max_left _ _, max_le lohi (min_le_left _ _)⟩
  have coord : ∀ p : I, BL Set.univ (fun y => cl y p) := by
    intro p
    refine ⟨⟨max |lo| |hi|, le_trans (abs_nonneg _) (le_max_left _ _), fun y _ => ?_⟩, 1, zero_le_one,
      fun y _ z _ => ?_⟩
    · exact abs_le_max_abs_abs (clb y p).1 (clb y p).2
    · have h1 := abs_max_sub_max_le_max lo (min hi (y p)) lo (min hi (z p))
      have h2 := abs_min_sub_min_le_max hi (y p) hi (z p)
      simp only [sub_self, abs_zero] at h1 h2
      rw [max_eq_right (abs_nonneg (min hi (y p) - min hi (z p)))] at h1
      rw [max_eq_right (abs_nonneg (y p - z p))] at h2
      rw [one_mul]
      exact (h1.trans h2).trans (norm_le_pi_norm (y - z) p)
  have rb : ∀ i x k, BL Set.univ (fun y => R y i x k) := fun i x k => ((coord _).sub (coord _)).max0
  have hBL : ∀ q, BL Set.univ (fun y => G y q) := fun q =>
    ((BL.const _).mul (BL.sum _ fun k _ => (rb _ _ k).mul (rb _ _ k))).add
      (BL.sum _ fun j _ => BL.sum _ fun k _ => (rb _ _ k).mul ((coord _).sub (coord _)))
  choose C C0 hC using fun q => (hBL q).1
  choose K K0 hK using fun q => (hBL q).2
  have sK : 0 ≤ ∑ q, K q := sum_nonneg fun q _ => K0 q
  have sC : 0 ≤ ∑ q, C q := sum_nonneg fun q _ => C0 q
  have lip : LipschitzWith (∑ q, K q).toNNReal G := by
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    rw [Real.coe_toNNReal _ sK, dist_eq_norm, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg sK (norm_nonneg _))).2 fun q => ?_
    rw [Real.norm_eq_abs]
    refine (hK q y (mem_univ _) z (mem_univ _)).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact single_le_sum (f := K) (fun q _ => K0 q) (mem_univ q)
  obtain ⟨y, y0, yd⟩ := ode_global T0 (fun _ => G) (∑ q, K q).toNNReal (∑ q, C q).toNNReal
    (fun _ _ => lip) (fun _ => continuousOn_const)
    (fun _ _ => by
      rw [Real.coe_toNNReal _ sC]
      refine (pi_norm_le_iff_of_nonneg sC).2 fun q => ?_
      rw [Real.norm_eq_abs]
      exact (hC q 0 (mem_univ _)).trans (single_le_sum (f := C) (fun q _ => C0 q) (mem_univ q)))
    (fun q => tc F q.1 q.2)
  have dq : ∀ q, ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => y t q) (G (y t) q) (Icc 0 T) t :=
    fun q t ht => hasDerivWithinAt_pi.1 (yd t ht) q
  have yc : ∀ q, ContinuousOn (fun t => y t q) (Icc 0 T) := fun q t ht => (dq q t ht).continuousWithinAt
  have init : ∀ q : I, y 0 q = tc F q.1 q.2 := fun q => congrFun y0 q
  have up : ∀ q, ∀ t ∈ Icc 0 T, y t q ≤ hi := by
    intro q t ht
    by_contra big
    have big' : hi < y t q := not_le.1 big
    have t0 : 0 ≤ t := ht.1
    set κ : ℝ := (y t q - hi)/(2*(1+t)) with hκ
    have κ0 : 0 < κ := div_pos (by linarith) (by positivity)
    have pos := touch (T := T) (fun q t => hi - y t q + κ*(1+t))
      (fun q => (continuousOn_const.sub (yc q)).add (by fun_prop))
      (fun q => by
        have := (D.tc_bounds q.1 q.2).2.1
        simp only [init, add_zero, mul_one]; linarith)
      (fun u hu q z _ => by
        have uI : u ∈ Icc 0 T := Ioc_subset_Icc_self hu
        have u0 : 0 ≤ u := uI.1
        have hov : hi ≤ y u q := by
          have : 0 ≤ κ*(1+u) := by positivity
          linarith
        have top : cl (y u) q = hi := by
          simp only [hcl, min_eq_left hov, max_eq_right lohi]
        have d := ((dq q u uI).const_sub hi).add
          ((((hasDerivAt_id u).const_add 1).const_mul κ).hasDerivWithinAt (s := Icc 0 T))
        refine ⟨_, ?_, left hu d⟩
        have s0 : (∑ j ∈ univ.erase q.1, ∑ k, R (y u) j q.2 k
            * (cl (y u) (q.1, Function.update q.2 j k) - cl (y u) (q.1, q.2))) ≤ 0 := by
          refine sum_nonpos fun j _ => sum_nonpos fun k _ =>
            mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) ?_
          rw [Prod.mk.eta, top]
          linarith [(clb (y u) (q.1, Function.update q.2 j k)).2]
        have r0 : 0 ≤ ∑ k, R (y u) q.1 q.2 k * R (y u) q.1 q.2 k := sum_nonneg fun k _ => mul_self_nonneg _
        have : G (y u) q ≤ 0 := by simp only [hG]; linarith
        linarith)
      q t ht
    have e : κ*(1+t) = (y t q - hi)/2 := by
      have : (1:ℝ)+t ≠ 0 := by positivity
      rw [hκ]; field_simp
    linarith
  have down : ∀ q, ∀ t ∈ Icc 0 T, lo ≤ y t q := by
    intro q t ht
    by_contra small
    have small' : y t q < lo := not_le.1 small
    have t0 : 0 ≤ t := ht.1
    set κ : ℝ := (lo - y t q)/(2*(1+t)) with hκ
    have κ0 : 0 < κ := div_pos (by linarith) (by positivity)
    have pos := touch (T := T) (fun q t => y t q - lo + κ*(1+t))
      (fun q => ((yc q).sub continuousOn_const).add (by fun_prop))
      (fun q => by
        have := (D.tc_bounds q.1 q.2).1
        simp only [init, add_zero, mul_one]; linarith)
      (fun u hu q z _ => by
        have uI : u ∈ Icc 0 T := Ioc_subset_Icc_self hu
        have u0 : 0 ≤ u := uI.1
        have hun : y u q ≤ lo := by
          have : 0 ≤ κ*(1+u) := by positivity
          linarith
        have bot : cl (y u) q = lo := by
          simp only [hcl, min_eq_right (hun.trans lohi), max_eq_left hun]
        have d := ((dq q u uI).sub_const lo).add
          ((((hasDerivAt_id u).const_add 1).const_mul κ).hasDerivWithinAt (s := Icc 0 T))
        refine ⟨_, ?_, left hu d⟩
        have own : ∑ k, R (y u) q.1 q.2 k * R (y u) q.1 q.2 k = 0 := by
          refine sum_eq_zero fun k _ => ?_
          have : R (y u) q.1 q.2 k = 0 := by
            simp only [hR, Prod.mk.eta, bot]
            exact max_eq_right (by linarith [(clb (y u) (q.1, Function.update q.2 q.1 k)).1])
          rw [this, mul_zero]
        have s0 : 0 ≤ ∑ j ∈ univ.erase q.1, ∑ k, R (y u) j q.2 k
            * (cl (y u) (q.1, Function.update q.2 j k) - cl (y u) (q.1, q.2)) := by
          refine sum_nonneg fun j _ => sum_nonneg fun k _ => mul_nonneg (le_max_right _ _) ?_
          rw [Prod.mk.eta, bot]
          linarith [(clb (y u) (q.1, Function.update q.2 j k)).1]
        have : 0 ≤ G (y u) q := by simp only [hG, own, mul_zero, zero_add]; exact s0
        linarith)
      q t ht
    have e : κ*(1+t) = (lo - y t q)/2 := by
      have : (1:ℝ)+t ≠ 0 := by positivity
      rw [hκ]; field_simp
    linarith
  refine ⟨fun i x t => y t (i, x), ?_, fun i x => init (i, x)⟩
  intro i x t ht
  refine (dq (i, x) t ht).congr_deriv ?_
  have same : ∀ p, cl (y t) p = y t p := fun p => by
    simp only [hcl, min_eq_right (up p t ht), max_eq_right (down p t ht)]
  simp only [hG, hR, same, rateD, pow_two]
  ring

/-! ### symmetry among the players -/

lemma update_perm (σ : Equiv.Perm (Fin (M+1))) (x : Cfg m M) (j : Fin (M+1)) (k : Fin (m+1)) :
    Function.update (x ∘ σ.symm) (σ j) k = (Function.update x j k) ∘ σ.symm := by
  funext i
  by_cases h : i = σ j
  · subst h; simp
  · have : σ.symm i ≠ j := fun e => h (by rw [← e, Equiv.apply_symm_apply])
    simp [Function.update_of_ne h, Function.update_of_ne this]

lemma others_perm (σ : Equiv.Perm (Fin (M+1))) (x : Cfg m M) (j : Fin (M+1)) :
    others (σ j) (x ∘ σ.symm) = others j x := by
  funext k
  unfold others
  refine (card_equiv σ fun i => ?_).symm
  simp [σ.injective.eq_iff]

theorem nash_sym (h : NashSysG (tc F) T v) (σ : Equiv.Perm (Fin (M+1))) (i : Fin (M+1)) (x : Cfg m M) {t : ℝ}
    (ht : t ∈ Icc 0 T) : v (σ i) (x ∘ σ.symm) t = v i x t := by
  set w : Fin (M+1) → Cfg m M → ℝ → ℝ := fun i x => v (σ i) (x ∘ σ.symm) with hw
  have rate : ∀ i x k t, rateD w i x k t = rateD v (σ i) (x ∘ σ.symm) k t := fun i x k t => by
    unfold rateD; rw [update_perm]
  have sol : NashSysG (tc F) T w := by
    refine ⟨fun i x t ht => (h.eq (σ i) (x ∘ σ.symm) t ht).congr_deriv ?_, fun i x => ?_⟩
    · congr 1
      · simp only [rate]
      · refine (sum_equiv σ (fun j => by simp [σ.injective.eq_iff]) fun j _ => ?_).symm
        refine sum_congr rfl fun k _ => ?_
        rw [rate]
        simp only [hw, update_perm]
    · show v (σ i) (x ∘ σ.symm) 0 = _
      rw [h.init]
      unfold tc
      rw [others_perm]
      simp
  exact (nash_uniqueG h sol i x t ht).symm

lemma rate_sym (h : NashSysG (tc F) T v) (σ : Equiv.Perm (Fin (M+1))) (i : Fin (M+1)) (x : Cfg m M)
    (k : Fin (m+1)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    rateD v (σ i) (x ∘ σ.symm) k t = rateD v i x k t := by
  unfold rateD
  rw [update_perm, nash_sym h σ i x ht, nash_sym h σ i _ ht]

lemma gen_sym (h : NashSysG (tc F) T v) (σ : Equiv.Perm (Fin (M+1))) (f : Cfg m M → ℝ → ℝ) (x : Cfg m M)
    {t : ℝ} (ht : t ∈ Icc 0 T) : gen v f (x ∘ σ.symm) t = gen v (fun y => f (y ∘ σ.symm)) x t := by
  unfold gen
  refine (sum_equiv σ (fun j => by simp) fun j _ => ?_).symm
  refine sum_congr rfl fun k _ => ?_
  rw [rate_sym h σ j x k ht, update_perm]

lemma Lin.sym (h : NashSysG (tc F) T v) (σ : Equiv.Perm (Fin (M+1))) {c f : Cfg m M → ℝ → ℝ}
    {f0 : Cfg m M → ℝ} (l : Lin v T c f0 f) :
    Lin v T (fun x => c (x ∘ σ.symm)) (fun x => f0 (x ∘ σ.symm)) (fun x => f (x ∘ σ.symm)) := by
  refine ⟨fun x => l.init _, fun x t ht => (l.eq (x ∘ σ.symm) t ht).congr_deriv ?_⟩
  rw [gen_sym h σ f x ht]

end

/-! ## 5. X, Gam_i, the energy W_i; facts (1) to (6) -/

/-- number of players in state 0 -/
abbrev K0 (x : Cfg m M) : ℕ := cnt x 0

/-- X = E h(K_T) -/
def IsX (A : ℝ) (g : ℝ → ℝ) (v : Fin (M+1) → Cfg m M → ℝ → ℝ) (T : ℝ) (X : Cfg m M → ℝ → ℝ) : Prop :=
  Lin v T (fun _ _ => 0) (fun x => hf A g M (K0 x)) X

/-- Gam_i = E [ int |a_i|^2/2 + 1_{z(T)=0} g(c'/M) ] -/
def IsGam (g : ℝ → ℝ) (v : Fin (M+1) → Cfg m M → ℝ → ℝ) (T : ℝ) (i : Fin (M+1)) (G : Cfg m M → ℝ → ℝ) : Prop :=
  Lin v T (fun x t => (∑ k, (rateD v i x k t)^2)/2)
    (fun x => if x i = 0 then g ((others i x 0 : ℝ)/M) else 0) G

/-- the energy of the player's own jumps: E int sum_k a_ik (jump of X)^2 -/
def IsW (v : Fin (M+1) → Cfg m M → ℝ → ℝ) (T : ℝ) (X : Cfg m M → ℝ → ℝ) (i : Fin (M+1))
    (W : Cfg m M → ℝ → ℝ) : Prop :=
  Lin v T (fun x t => ∑ k, rateD v i x k t * (X (Function.update x i k) t - X x t)^2) (fun _ => 0) W

section
variable {A : ℝ} {g : ℝ → ℝ} {F : Fin (m+1) → (Fin (m+1) → ℕ) → ℝ} {T : ℝ}
  {v : Fin (M+1) → Cfg m M → ℝ → ℝ} {X : Cfg m M → ℝ → ℝ} {G W : Cfg m M → ℝ → ℝ} {i : Fin (M+1)}

theorem X_exists (h : NashSysG (tc F) T v) (T0 : 0 ≤ T) : ∃ X, IsX A g v T X :=
  lin_exists T0 (nash_cont h) (fun _ => continuousOn_const) _

theorem Gam_exists (h : NashSysG (tc F) T v) (T0 : 0 ≤ T) (i : Fin (M+1)) : ∃ G, IsGam g v T i G :=
  lin_exists T0 (nash_cont h)
    (fun x => (continuousOn_finsetSum _ fun k _ => (rate_cont (nash_cont h) i x k).pow 2).div_const 2) _

theorem W_exists (h : NashSysG (tc F) T v) (T0 : 0 ≤ T) (hX : IsX A g v T X) (i : Fin (M+1)) :
    ∃ W, IsW v T X i W :=
  lin_exists T0 (nash_cont h)
    (fun x => continuousOn_finsetSum _ fun k _ => (rate_cont (nash_cont h) i x k).mul
      (((hX.cont _).sub (hX.cont _)).pow 2)) _

lemma X_range (D : Data m M A g F) (hX : IsX A g v T X) (x : Cfg m M) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 ≤ X x t ∧ X x t ≤ 1 :=
  ⟨(Lin.const (v := v) (T := T) 0).le hX (fun _ _ _ => le_rfl) (fun x => (D.h_range _).1) x t ht,
   hX.le (Lin.const (v := v) (T := T) 1) (fun _ _ _ => le_rfl) (fun x => (D.h_range _).2) x t ht⟩

lemma Gam_nonneg (D : Data m M A g F) (hG : IsGam g v T i G) (x : Cfg m M) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 ≤ G x t := by
  refine hG.nonneg (fun x t _ => ?_) (fun x => ?_) x t ht
  · exact div_nonneg (sum_nonneg fun k _ => sq_nonneg _) zero_le_two
  · split
    · have := (D.g_range (D.mem01 (others_le i x 0))).1
      linarith
    · exact le_rfl

lemma W_nonneg (hW : IsW v T X i W) (x : Cfg m M) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ W x t :=
  hW.nonneg (fun _ _ _ => sum_nonneg fun k _ => mul_nonneg (rate_nonneg _ _ _ _) (sq_nonneg _))
    (fun _ => le_rfl) x t ht

/-- **(1)** every equilibrium rate out of a target is at most J + 1 -/
theorem fact1 (D : Data m M A g F) (h : NashSysG (tc F) T v) (x : Cfg m M) (ne : x i ≠ 0) (k : Fin (m+1))
    {t : ℝ} (ht : t ∈ Icc 0 T) : rateD v i x k t ≤ Jc m A + 1 := by
  have a := (nash_bounds D h i x ht).2.2 ne
  have b := (nash_bounds D h i (Function.update x i k) ht).1
  refine max_le ?_ (by linarith [D.J0])
  have e : Jc m A = A/((m:ℝ)+1) - 1/((m:ℝ)+1) := by unfold Jc; rw [sub_div]
  linarith

/-- **(2)** v_i = -A/d + J X + Gam_i up to eps1 = 1/100, and Gam_i <= A+1 -/
theorem fact2 (D : Data m M A g F) (h : NashSysG (tc F) T v) (hX : IsX A g v T X) (hG : IsGam g v T i G)
    (x : Cfg m M) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |v i x t - (-(A/((m:ℝ)+1)) + Jc m A * X x t + G x t)| ≤ 1/100 ∧ G x t ≤ A + 1 := by
  have lw := ((nash_lin h i).sub hG).sub (hX.smul (Jc m A))
  have zero : ∀ x : Cfg m M, ∀ t : ℝ,
      (∑ k, (rateD v i x k t)^2)/2 - (∑ k, (rateD v i x k t)^2)/2 - Jc m A * 0 = 0 := fun _ _ => by ring
  have init : ∀ x : Cfg m M, |(tc F i x - (if x i = 0 then g ((others i x 0 : ℝ)/M) else 0)
      - Jc m A * hf A g M (K0 x)) + A/((m:ℝ)+1)| ≤ 1/100 := by
    intro x
    have c := abs_le.1 (D.close (x i) (others i x) (sum_others i x))
    set c' := others i x 0 with hc'
    have le : c' ≤ K0 x ∧ K0 x ≤ c' + 1 := by
      have := cnt_others i x 0
      rw [← hc'] at this
      unfold K0
      split at this <;> omega
    have h1 := D.h_mono le.1
    have h2 := (D.h_mono le.2).trans (by linarith [D.h_step c'] : hf A g M (c'+1) ≤ hf A g M c' + 8*A^2/((A-1)*M))
    have J0 := D.J0
    have q1 := mul_le_mul_of_nonneg_left h1 J0
    have q2 := mul_le_mul_of_nonneg_left h2 J0
    rw [mul_add] at q2
    have gq : g ((c':ℝ)/M)/((m:ℝ)+1) = A/((m:ℝ)+1) - Jc m A * hf A g M c' := by
      rw [D.g_eq (others_le i x 0)]
      unfold Jc; ring
    unfold F0 at c
    rw [← hc', gq] at c
    unfold tc
    rw [abs_le]
    have := D.Jom
    constructor <;> linarith [c.1, c.2]
  have bnd : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ x : Cfg m M, ∀ t ∈ Icc 0 T,
      s * (v i x t - G x t - Jc m A * X x t + A/((m:ℝ)+1)) ≤ 1/100 := by
    intro s hs x t ht
    have l := ((lw.add (Lin.const (A/((m:ℝ)+1)))).smul s).le (Lin.const (v := v) (T := T) (1/100))
      (fun x t _ => by rw [zero, add_zero, mul_zero])
      (fun x => by
        have a := abs_le.1 (init x)
        rcases hs with rfl | rfl <;> linarith [a.1, a.2]) x t ht
    exact l
  refine ⟨?_, ?_⟩
  · have a := bnd 1 (Or.inl rfl) x t ht
    have b := bnd (-1) (Or.inr rfl) x t ht
    rw [abs_le]
    constructor <;> linarith
  · have b := bnd (-1) (Or.inr rfl) x t ht
    have u := (nash_bounds D h i x ht).2.1
    have X0 := mul_nonneg D.J0 (X_range D hX x ht).1
    linarith

/-- **(3)** from state 0, for every B in [1, A]: Gam >= Z(s,B) - B X -/
theorem fact3 (D : Data m M A g F) (h : NashSysG (tc F) T v) (hX : IsX A g v T X) (hG : IsGam g v T i G)
    {B : ℝ} (B1 : 1 ≤ B) (BA : B ≤ A) (x : Cfg m M) (x0 : x i = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Z (m*t) B - B * X x t ≤ G x t ∧ Z (m*t) 1 ≤ G x t := by
  -- the comparison function, Z in state 0 and 0 in the targets
  have test : ∀ (B : ℝ), 0 ≤ B → ∀ (b : ℝ) (Y : Cfg m M → ℝ → ℝ) (y0 : Cfg m M → ℝ),
      Lin v T (fun _ _ => 0) y0 Y → (∀ x : Cfg m M, x i = 0 → B ≤ g ((others i x 0 : ℝ)/M) + b * y0 x) →
      (∀ x : Cfg m M, x i ≠ 0 → 0 ≤ b * y0 x) → Z (m*t) B ≤ G x t + b * Y x t := by
    intro B B0 b Y y0 hY i1 i2
    set φ : Cfg m M → ℝ → ℝ := fun x t => if x i = 0 then Z (m*t) B else 0 with hφ
    have lφ : Lin v T (fun x t => (if x i = 0 then -(m:ℝ) * (Z (m*t) B)^2/2 else 0) - gen v φ x t)
        (fun x => if x i = 0 then B else 0) φ := by
      refine ⟨fun x => by simp [hφ, Z], fun x t ht => ?_⟩
      have t0 : 0 ≤ t := ht.1
      have e : gen v φ x t + ((if x i = 0 then -(m:ℝ) * (Z (m*t) B)^2/2 else 0) - gen v φ x t)
          = if x i = 0 then -(m:ℝ) * (Z (m*t) B)^2/2 else 0 := by ring
      rw [e]
      by_cases hx : x i = 0
      · rw [if_pos hx]
        have f : φ x = fun t => Z (m*t) B := funext fun t => if_pos hx
        rw [f]
        have den : (1 + B*((m:ℝ)*t)/2) ≠ 0 := by
          have : 0 ≤ B*((m:ℝ)*t) := mul_nonneg B0 (mul_nonneg (Nat.cast_nonneg _) t0)
          intro z; linarith
        have d : HasDerivAt (fun t : ℝ => Z (m*t) B)
            ((0 * (1 + B*((m:ℝ)*t)/2) - B * (B*((m:ℝ)*1)/2)) / (1 + B*((m:ℝ)*t)/2)^2) t :=
          (hasDerivAt_const t B).div
            ((((hasDerivAt_id t).const_mul (m:ℝ)).const_mul B |>.div_const 2).const_add 1) den
        refine d.hasDerivWithinAt.congr_deriv ?_
        unfold Z
        rw [div_pow]
        ring
      · rw [if_neg hx]
        have f : φ x = fun _ => (0:ℝ) := funext fun t => if_neg hx
        rw [f]
        exact (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt
    have comp := lφ.le (hG.add (hY.smul b)) (fun x t ht => ?_) (fun x => ?_) x t ht
    · have e : φ x t = Z (m*t) B := if_pos x0
      rwa [e] at comp
    · -- the equation: drift of phi at most the running cost
      have t0 : 0 ≤ t := ht.1
      have Z0 : 0 ≤ Z (m*t) B := by
        unfold Z
        have : 0 ≤ B*((m:ℝ)*t) := mul_nonneg B0 (mul_nonneg (Nat.cast_nonneg _) t0)
        exact div_nonneg B0 (by linarith)
      have other : ∀ j, j ≠ i → ∀ k, φ (Function.update x j k) t = φ x t := fun j ji k => by
        simp only [hφ, Function.update_of_ne ji.symm]
      have gφ : gen v φ x t = ∑ k, rateD v i x k t * (φ (Function.update x i k) t - φ x t) := by
        unfold gen
        refine sum_eq_single i (fun j _ ji => sum_eq_zero fun k _ => by rw [other j ji, sub_self, mul_zero])
          (fun q => absurd (Finset.mem_univ i) q)
      have own : ∀ k, φ (Function.update x i k) t = if k = 0 then Z (m*t) B else 0 := fun k => by
        simp only [hφ, Function.update_self]
      simp only [mul_zero, add_zero]
      rw [gφ]
      by_cases hx : x i = 0
      · have px : φ x t = Z (m*t) B := if_pos hx
        rw [if_pos hx]
        set E : Finset (Fin (m+1)) := univ.erase 0 with hE
        have Ec : (E.card : ℝ) = m := by
          rw [hE, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; simp
        have d0 : rateD v i x 0 t = 0 := by
          unfold rateD
          rw [← hx, Function.update_eq_self, sub_self, max_self]
        have s1 : ∑ k, rateD v i x k t * (φ (Function.update x i k) t - φ x t)
            = -∑ k ∈ E, rateD v i x k t * Z (m*t) B := by
          rw [← add_sum_erase univ _ (mem_univ (0 : Fin (m+1))), d0, zero_mul, zero_add, ← sum_neg_distrib]
          refine sum_congr rfl fun k hk => ?_
          rw [own, if_neg (ne_of_mem_erase hk), px]; ring
        have s2 : ∑ k, (rateD v i x k t)^2 = ∑ k ∈ E, (rateD v i x k t)^2 := by
          rw [← add_sum_erase univ _ (mem_univ (0 : Fin (m+1))), d0]
          rw [zero_pow two_ne_zero, zero_add]
        have sq : ∑ k ∈ E, (rateD v i x k t * Z (m*t) B - (Z (m*t) B)^2/2)
            ≤ ∑ k ∈ E, (rateD v i x k t)^2/2 :=
          sum_le_sum fun k _ => by nlinarith [sq_nonneg (rateD v i x k t - Z (m*t) B)]
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, Ec, ← sum_div] at sq
        rw [s1, s2]
        linarith
      · have px : φ x t = 0 := if_neg hx
        rw [if_neg hx]
        have s0 : 0 ≤ ∑ k, rateD v i x k t * (φ (Function.update x i k) t - φ x t) := by
          refine sum_nonneg fun k _ => mul_nonneg (rate_nonneg _ _ _ _) ?_
          rw [own, px, sub_zero]; split
          · exact Z0
          · exact le_rfl
        have r0 : 0 ≤ ∑ k, (rateD v i x k t)^2 := sum_nonneg fun k _ => sq_nonneg _
        linarith
    · by_cases hx : x i = 0
      · simp only [if_pos hx]; exact i1 x hx
      · simp only [if_neg hx, zero_add]; exact i2 x hx
  constructor
  · have := test B (by linarith) B X _ hX (fun x hx => by
      have c' := others_le i x 0
      rw [D.g_eq c']
      have le : others i x 0 ≤ K0 x := by
        have := cnt_others i x 0
        unfold K0; omega
      have q := mul_le_mul_of_nonneg_left (D.h_mono le) (show 0 ≤ B by linarith)
      have r := D.h_range (others i x 0)
      nlinarith [mul_nonneg (sub_nonneg.2 BA) (sub_nonneg.2 r.2)])
      (fun x _ => mul_nonneg (by linarith) (D.h_range _).1)
    linarith
  · have := test 1 zero_le_one 0 X _ hX (fun x _ => by
      rw [zero_mul, add_zero]
      exact (D.g_range (D.mem01 (others_le i x 0))).1)
      (fun x _ => by rw [zero_mul])
    linarith

lemma Z_one {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) : 2/3 ≤ Z s 1 := by
  unfold Z
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- **(4)** rates out of 0, for every B in [1,A] -/
theorem fact4 (D : Data m M A g F) (h : NashSysG (tc F) T v) (hX : IsX A g v T X) (hG : IsGam g v T i G)
    {B : ℝ} (B1 : 1 ≤ B) (BA : B ≤ A) (x : Cfg m M) (x0 : x i = 0) (l : Fin (m+1)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Jc m A * (X x t - X (Function.update x i l) t) + Z (m*t) B - B * X x t - G (Function.update x i l) t - 1/50
      ≤ v i x t - v i (Function.update x i l) t := by
  have a := abs_le.1 (fact2 D h hX hG x ht).1
  have b := abs_le.1 (fact2 D h hX hG (Function.update x i l) ht).1
  have c := (fact3 D h hX hG B1 BA x x0 ht).1
  rw [mul_sub]
  linarith [a.1, b.2]

/-- **(5)** rates out of a target: to a target -/
theorem fact5a (D : Data m M A g F) (h : NashSysG (tc F) T v) (hX : IsX A g v T X) (hG : IsGam g v T i G)
    (x : Cfg m M) (k : Fin (m+1)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    rateD v i x k t ≤ max (Jc m A * (X x t - X (Function.update x i k) t) + G x t + 1/50) 0 := by
  refine max_le_max ?_ le_rfl
  have a := abs_le.1 (fact2 D h hX hG x ht).1
  have b := abs_le.1 (fact2 D h hX hG (Function.update x i k) ht).1
  have c := Gam_nonneg D hG (Function.update x i k) ht
  rw [mul_sub]
  linarith [a.2, b.1]

/-- **(5)** rates out of a target: back to 0 -/
theorem fact5b (D : Data m M A g F) (h : NashSysG (tc F) T v) (hX : IsX A g v T X) (hG : IsGam g v T i G)
    (x : Cfg m M) {t : ℝ} (ht : t ∈ Icc 0 T) (mt : (m:ℝ)*t ≤ 1) :
    rateD v i x 0 t ≤ max (Jc m A * (X x t - X (Function.update x i 0) t) + G x t + 1/50 - 2/3) 0 := by
  refine max_le_max ?_ le_rfl
  have a := abs_le.1 (fact2 D h hX hG x ht).1
  have b := abs_le.1 (fact2 D h hX hG (Function.update x i 0) ht).1
  have c := (fact3 D h hX hG (B := 1) le_rfl (by linarith [D.A2]) (Function.update x i 0)
    (Function.update_self i (0 : Fin (m+1)) x) ht).2
  have c' := Z_one (mul_nonneg (Nat.cast_nonneg m) ht.1) mt
  rw [mul_sub]
  linarith [a.2, b.1]

/-- **(6)** the energy of one player is at most 1/(4 zeta), zeta the number of players in his state -/
theorem fact6 (D : Data m M A g F) (h : NashSysG (tc F) T v) (T0 : 0 ≤ T) (hX : IsX A g v T X)
    (hW : IsW v T X i W) (x : Cfg m M) {t : ℝ} (ht : t ∈ Icc 0 T) : (cnt x (x i) : ℝ) * W x t ≤ 1/4 := by
  have ex : ∀ j, ∃ Wj, IsW v T X j Wj := fun j => W_exists h T0 hX j
  choose Wf hWf using ex
  obtain ⟨Y, hY⟩ := lin_exists (c := fun _ _ => 0) T0 (nash_cont h) (fun _ => continuousOn_const)
    (fun x : Cfg m M => (hf A g M (K0 x))^2)
  -- the sum of the energies is the variance
  have sumL : ∀ S : Finset (Fin (M+1)), Lin v T
      (fun x t => ∑ j ∈ S, ∑ k, rateD v j x k t * (X (Function.update x j k) t - X x t)^2)
      (fun _ => 0) (fun x t => ∑ j ∈ S, Wf j x t) := by
    intro S
    induction S using Finset.induction with
    | empty => simpa using (Lin.const (v := v) (T := T) 0)
    | insert a S ha ih =>
      simp only [sum_insert ha]
      have := (hWf a).add ih
      simpa only [add_zero] using this
  have var : Lin v T (fun x t => ∑ j, ∑ k, rateD v j x k t * (X (Function.update x j k) t - X x t)^2)
      (fun _ => 0) (fun x t => Y x t - (X x t)^2) := by
    refine ⟨fun x => by simp only [hY.init, hX.init, sub_self], fun x t ht => ?_⟩
    refine ((hY.eq x t ht).sub ((hX.eq x t ht).pow 2)).congr_deriv ?_
    have key : gen v Y x t - 2 * X x t * gen v X x t
        = gen v (fun x t => Y x t - (X x t)^2) x t
          + ∑ j, ∑ k, rateD v j x k t * (X (Function.update x j k) t - X x t)^2 := by
      unfold gen
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [add_zero, add_zero, ← key]
    push_cast
    ring
  have eq := (sumL univ).unique var x t ht
  have YX : Y x t ≤ X x t := hY.le hX (fun _ _ _ => le_rfl) (fun x => by
    have r := D.h_range (K0 x)
    nlinarith) x t ht
  have same : ∀ j ∈ univ.filter (fun j => x j = x i), Wf j x t = W x t := by
    intro j hj
    have xj : x j = x i := (mem_filter.1 hj).2
    set σ := Equiv.swap i j with hσ
    have fix : x ∘ σ.symm = x := by
      funext a
      rw [hσ, Equiv.symm_swap, Function.comp_apply, Equiv.swap_apply_def]
      split
      · rename_i e; rw [e, xj]
      · split
        · rename_i e; rw [e, xj]
        · rfl
    have σi : σ i = j := by simp [hσ]
    have Xs : ∀ y : Cfg m M, ∀ u ∈ Icc 0 T, X (y ∘ σ.symm) u = X y u := by
      intro y u hu
      refine (Lin.sym h σ hX).unique ?_ y u hu
      have e : (fun x : Cfg m M => hf A g M (K0 (x ∘ σ.symm))) = fun x => hf A g M (K0 x) := by
        funext y
        have : K0 (y ∘ σ.symm) = K0 y := by
          unfold K0 cnt
          exact card_equiv σ.symm fun a => by simp
        rw [this]
      rw [e]
      exact hX
    have l2 := Lin.sym h σ (hWf j)
    have l3 : IsW v T X i (fun y => Wf j (y ∘ σ.symm)) := by
      refine ⟨l2.init, fun y u hu => (l2.eq y u hu).congr_deriv (congrArg _ ?_)⟩
      refine sum_congr rfl fun k _ => ?_
      rw [← σi, rate_sym h σ i y k hu, update_perm, Xs _ u hu, Xs _ u hu]
    have := l3.unique hW x t ht
    rwa [fix] at this
  have le : ∑ j ∈ univ.filter (fun j => x j = x i), Wf j x t ≤ ∑ j, Wf j x t :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => W_nonneg (hWf j) x ht
  rw [sum_congr rfl same, sum_const, nsmul_eq_mul] at le
  unfold cnt
  nlinarith [sq_nonneg (X x t - 1/2)]

end

end OPEN

#print axioms OPEN.nash_exists
#print axioms OPEN.fact2
#print axioms OPEN.fact3
#print axioms OPEN.fact6
