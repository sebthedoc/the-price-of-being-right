import LIN

set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin

open Set Real Finset Filter MeasureTheory intervalIntegral
open scoped NNReal Topology

/-! ## The potential value function and the L1 form of Theorem 1 -/

/-- the value function of the potential problem (finite and attained from above by admissible
paths for n in [0,1], see `costs_nonempty` and `costs_bdd`) -/
noncomputable def uval (y T n : ℝ) : ℝ := sInf (costs y T n)

lemma run_nonneg {T n0 : ℝ} (T0 : 0 ≤ T) {n a0 a1 : ℝ → ℝ} (h : Adm T n0 n a0 a1) :
    0 ≤ ∫ t in (0:ℝ)..T, (n t * (a1 t)^2 + (1 - n t) * (a0 t)^2)/2 := by
  refine intervalIntegral.integral_nonneg T0 fun t ht => ?_
  have s := h.share t ht
  exact div_nonneg (add_nonneg (mul_nonneg s.1 (sq_nonneg _))
    (mul_nonneg (by linarith) (sq_nonneg _))) (by norm_num)

lemma costs_nonempty (y T : ℝ) {n : ℝ} (n0 : 0 ≤ n) (n1 : n ≤ 1) : (costs y T n).Nonempty :=
  ⟨_, _, _, _, adm_const n0 n1, rfl⟩

lemma costs_bdd {y T : ℝ} (T0 : 0 ≤ T) (y0 : 0 ≤ y) (n0 : ℝ) : BddBelow (costs y T n0) := by
  refine ⟨0, ?_⟩
  rintro c ⟨n, a0, a1, h, rfl⟩
  have r := run_nonneg T0 h
  have s := h.share T ⟨T0, le_rfl⟩
  have P : 0 ≤ Phi y (n T) := by
    have e : Phi y (n T) = 2 * n T * (1 + y - n T) := by unfold Phi; ring
    rw [e]; exact mul_nonneg (by linarith) (by linarith)
  unfold potCost; linarith

/-- the two states swapped -/
lemma Adm.swap {T n0 : ℝ} {n a0 a1 : ℝ → ℝ} (h : Adm T n0 n a0 a1) :
    Adm T (1 - n0) (fun t => 1 - n t) a1 a0 where
  a0_nonneg := h.a1_nonneg
  a1_nonneg := h.a0_nonneg
  int0 := h.int1
  int1 := h.int0
  sq0 := h.sq1
  sq1 := h.sq0
  cont := continuousOn_const.sub h.cont
  share t ht := by have := h.share t ht; constructor <;> linarith
  state t ht := by
    have e : (∫ s in (0:ℝ)..t, ((1 - (1 - n s)) * a1 s - (1 - n s) * a0 s))
        = -∫ s in (0:ℝ)..t, ((1 - n s) * a0 s - n s * a1 s) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun s _ => by ring
    rw [e, h.state t ht]; ring

lemma run_swap (T : ℝ) (n a0 a1 : ℝ → ℝ) :
    ∫ t in (0:ℝ)..T, ((1 - n t) * (a0 t)^2 + (1 - (1 - n t)) * (a1 t)^2)/2
      = ∫ t in (0:ℝ)..T, (n t * (a1 t)^2 + (1 - n t) * (a0 t)^2)/2 :=
  intervalIntegral.integral_congr fun t _ => by ring

/-- the optimal path for the terminal cost s n, s >= 0 -/
lemma opt_path {T s n0 : ℝ} (T0 : 0 ≤ T) (s0 : 0 ≤ s) (n00 : 0 ≤ n0) (n01 : n0 ≤ 1) :
    ∃ n a0 a1 : ℝ → ℝ, Adm T n0 n a0 a1 ∧
      (∫ t in (0:ℝ)..T, (n t * (a1 t)^2 + (1 - n t) * (a0 t)^2)/2) + s * n T
        = s/(1+s*T/2) * n0 := by
  have uI : Set.uIcc (0:ℝ) T = Set.Icc 0 T := Set.uIcc_of_le T0
  have B0 : 0 < 1 + s*T/2 := by
    have := mul_nonneg s0 T0; linarith
  set B := 1 + s*T/2 with hB
  set ns : ℝ → ℝ := fun t => n0 * ((1 + s*(T-t)/2)/B)^2 with hns
  have nd : ∀ t ∈ Set.Icc 0 T, HasDerivAt ns (-(ns t * pp T s t)) t := by
    intro t ht
    have h := pp_den s0 ht
    have d : HasDerivAt (fun t => 1 + s*(T-t)/2) (s * (-1)/2) t :=
      ((((hasDerivAt_id t).const_sub T).const_mul s).div_const 2).const_add 1
    have := ((d.div_const B).pow 2).const_mul n0
    refine this.congr_deriv ?_
    simp only [hns]
    unfold pp
    have := h.ne'
    have := B0.ne'
    push_cast
    field_simp
  have nc : ContinuousOn ns (Set.Icc 0 T) := fun t ht => (nd t ht).continuousAt.continuousWithinAt
  have pc : ContinuousOn (pp T s) (Set.Icc 0 T) := fun t ht =>
    (pp_deriv s0 ht).continuousAt.continuousWithinAt
  have share : ∀ t ∈ Set.Icc 0 T, 0 ≤ ns t ∧ ns t ≤ 1 := by
    intro t ht
    have h1 := pp_den s0 ht
    have h3 : (1 + s*(T-t)/2)/B ≤ 1 := by
      rw [div_le_one B0]
      have := mul_le_mul_of_nonneg_left (show T - t ≤ T by linarith [ht.1]) s0
      linarith
    have h4 : 0 ≤ (1 + s*(T-t)/2)/B := div_nonneg h1.le B0.le
    refine ⟨mul_nonneg n00 (sq_nonneg _), ?_⟩
    have h5 := pow_le_one₀ h4 h3 (n := 2)
    have := mul_le_of_le_one_right n00 h5
    simp only [hns]; linarith
  have ns0 : ns 0 = n0 := by
    simp only [hns, sub_zero, ← hB]
    rw [div_self B0.ne', one_pow, mul_one]
  have adm : Adm T n0 ns (fun _ => 0) (pp T s) := by
    refine ⟨fun _ _ => le_rfl, fun t ht => div_nonneg s0 (pp_den s0 ht).le, intervalIntegrable_const,
      ?_, by simp, ?_, nc, share, fun t ht => ?_⟩
    · exact (show ContinuousOn (pp T s) (Set.uIcc 0 T) by rw [uI]; exact pc).intervalIntegrable
    · exact (show ContinuousOn (fun t => (pp T s t)^2) (Set.uIcc 0 T) by
        rw [uI]; exact pc.pow 2).intervalIntegrable
    have sub : Set.uIcc 0 t ⊆ Set.Icc 0 T := by
      rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc le_rfl ht.2
    have ci : IntervalIntegrable (fun r => -(ns r * pp T s r)) volume 0 t :=
      (((nc.mul pc).neg).mono sub).intervalIntegrable
    have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := ns)
      (f' := fun r => -(ns r * pp T s r)) (a := 0) (b := t) (fun r hr => nd r (sub hr)) ci
    have e : (∫ r in (0:ℝ)..t, ((1 - ns r) * 0 - ns r * pp T s r))
        = ∫ r in (0:ℝ)..t, -(ns r * pp T s r) :=
      intervalIntegral.integral_congr fun r _ => by ring
    rw [e, ftc, ns0]; ring
  refine ⟨ns, _, _, adm, ?_⟩
  have run : (∫ t in (0:ℝ)..T, (ns t * (pp T s t)^2 + (1 - ns t) * (0:ℝ)^2)/2)
      = ∫ t in (0:ℝ)..T, n0 * s^2/(2*B^2) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uI] at ht
    have hA := (pp_den s0 ht).ne'
    have hB' := B0.ne'
    simp only [hns]
    unfold pp
    generalize 1 + s*(T-t)/2 = A at hA ⊢
    field_simp
    ring
  have nsT : ns T = n0 / B^2 := by
    simp only [hns, sub_self, mul_zero, zero_div, add_zero]
    rw [div_pow, one_pow]; ring
  rw [run, intervalIntegral.integral_const, smul_eq_mul, sub_zero, nsT]
  have := B0.ne'
  have e : s = (B - 1) * 2 / T ∨ T = 0 := by
    rcases eq_or_ne T 0 with h | h
    · exact Or.inr h
    · left; rw [hB]; field_simp; ring
  field_simp
  rw [hB]; ring

/-- the value for the terminal cost s n, s in [-2,4], is affine in n0 with slope at most 4 -/
lemma linear_value {T s : ℝ} (T0 : 0 ≤ T) (sl : -2 ≤ s) (su : s ≤ 4) :
    ∃ k b : ℝ, |k| ≤ 4 ∧
      (∀ n0 : ℝ, ∀ n a0 a1 : ℝ → ℝ, Adm T n0 n a0 a1 →
        k * n0 + b ≤ (∫ t in (0:ℝ)..T, (n t * (a1 t)^2 + (1 - n t) * (a0 t)^2)/2) + s * n T) ∧
      (∀ n0 : ℝ, 0 ≤ n0 → n0 ≤ 1 → ∃ n a0 a1 : ℝ → ℝ, Adm T n0 n a0 a1 ∧
        (∫ t in (0:ℝ)..T, (n t * (a1 t)^2 + (1 - n t) * (a0 t)^2)/2) + s * n T = k * n0 + b) := by
  have slope : ∀ r : ℝ, 0 ≤ r → 0 ≤ r/(1+r*T/2) ∧ r/(1+r*T/2) ≤ r := by
    intro r r0
    have := mul_nonneg r0 T0
    exact ⟨div_nonneg r0 (by linarith), div_le_self r0 (by linarith)⟩
  rcases le_total 0 s with s0 | s0
  · have sk := slope s s0
    refine ⟨s/(1+s*T/2), 0, ?_, ?_, ?_⟩
    · rw [abs_of_nonneg sk.1]; linarith
    · intro n0 n a0 a1 h
      rw [add_zero]; exact verif T0 h s0
    · intro n0 n00 n01
      obtain ⟨n, a0, a1, h, e⟩ := opt_path T0 s0 n00 n01
      exact ⟨n, a0, a1, h, by rw [add_zero]; exact e⟩
  · set r := -s with hr
    have r0 : 0 ≤ r := by rw [hr]; linarith
    have sr : s = -r := by rw [hr]; ring
    have sk := slope r r0
    set k := r/(1+r*T/2) with hk
    refine ⟨-k, k - r, ?_, ?_, ?_⟩
    · rw [abs_neg, abs_of_nonneg sk.1]; linarith
    · intro n0 n a0 a1 h
      have v := verif T0 h.swap r0
      rw [run_swap T n a0 a1, ← hk] at v
      have e1 : r * (1 - n T) = r - r * n T := by ring
      have e2 : k * (1 - n0) = k - k * n0 := by ring
      have e3 : s * n T = -(r * n T) := by rw [sr]; ring
      have e4 : -k * n0 = -(k * n0) := by ring
      linarith
    · intro n0 n00 n01
      obtain ⟨n, a0, a1, h, e⟩ := opt_path (n0 := 1 - n0) T0 r0 (by linarith) (by linarith)
      have h' := h.swap
      rw [sub_sub_cancel] at h'
      refine ⟨_, _, _, h', ?_⟩
      rw [run_swap T n a0 a1]
      rw [← hk] at e
      have e1 : s * (1 - n T) = r * n T - r := by rw [sr]; ring
      have e2 : k * (1 - n0) = k - k * n0 := by ring
      have e4 : -k * n0 = -(k * n0) := by ring
      linarith

/-- u(.,T) is Lipschitz with constant 4 on [0,1] -/
lemma uval_le {y T n n' : ℝ} (T0 : 0 ≤ T) (y0 : 0 ≤ y) (y1 : y ≤ 1) (h0 : 0 ≤ n) (h1 : n ≤ 1)
    (h0' : 0 ≤ n') (h1' : n' ≤ 1) : uval y T n ≤ uval y T n' + 4 * |n - n'| := by
  have key : ∀ c ∈ costs y T n', uval y T n - 4 * |n - n'| ≤ c := by
    rintro c ⟨p, a0, a1, h, rfl⟩
    have s := h.share T ⟨T0, le_rfl⟩
    set m := p T with hm
    set sl := 2*(1+y) - 4*m with hsl
    obtain ⟨k, b, hk, low, att⟩ := linear_value T0 (s := sl) (by rw [hsl]; linarith) (by rw [hsl]; linarith)
    obtain ⟨q, b0, b1, hq, e⟩ := att n h0 h1
    have l := low n' p a0 a1 h
    rw [← hm] at l
    set R := ∫ t in (0:ℝ)..T, (p t * (a1 t)^2 + (1 - p t) * (a0 t)^2)/2 with hR
    set R' := ∫ t in (0:ℝ)..T, (q t * (b1 t)^2 + (1 - q t) * (b0 t)^2)/2 with hR'
    have tangent : ∀ x, Phi y x = Phi y m + sl * (x - m) - 2*(x-m)^2 := fun x => by
      rw [hsl]; unfold Phi; ring
    have up : uval y T n ≤ potCost y T q b0 b1 :=
      csInf_le (costs_bdd T0 y0 n) ⟨q, b0, b1, hq, rfl⟩
    have pc : potCost y T q b0 b1 = R' + Phi y (q T) := rfl
    have pc' : potCost y T p a0 a1 = R + Phi y m := rfl
    have t := tangent (q T)
    have d : k * n - k * n' ≤ 4 * |n - n'| := by
      have e1 : k * n - k * n' = k * (n - n') := by ring
      rw [e1]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
    have e2 : sl * (q T - m) = sl * q T - sl * m := by ring
    have sq := sq_nonneg (q T - m)
    rw [pc']
    linarith
  have := le_csInf (costs_nonempty y T h0' h1') key
  unfold uval at this ⊢
  linarith

theorem uval_lipschitz {y T : ℝ} (T0 : 0 ≤ T) (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    LipschitzOnWith 4 (uval y T) (Set.Icc 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun n hn n' hn' => ?_
  have a := uval_le T0 y0 y1 hn.1 hn.2 hn'.1 hn'.2
  have b := uval_le T0 y0 y1 hn'.1 hn'.2 hn.1 hn.2
  rw [abs_sub_comm n' n] at b
  rw [Real.dist_eq, Real.dist_eq, show ((4:ℝ≥0):ℝ) = 4 by norm_num]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- du/dn exists almost everywhere on [0,1], is integrable, and integrates to u(1) - u(0) -/
theorem uval_integral {y T : ℝ} (T0 : 0 ≤ T) (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    (∀ᵐ n, n ∈ Set.Ioo (0:ℝ) 1 → DifferentiableAt ℝ (uval y T) n) ∧
    IntervalIntegrable (deriv (uval y T)) volume 0 1 ∧
    ∫ n in (0:ℝ)..1, deriv (uval y T) n = uval y T 1 - uval y T 0 := by
  have L := uval_lipschitz T0 y0 y1
  have ac : AbsolutelyContinuousOnInterval (uval y T) 0 1 := by
    have : Set.uIcc (0:ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
    exact (this ▸ L).absolutelyContinuousOnInterval
  refine ⟨?_, ac.intervalIntegrable_deriv, ac.integral_deriv_eq_sub⟩
  have := L.ae_differentiableWithinAt_of_mem (μ := volume)
  filter_upwards [this] with n hn hI
  exact (hn (Ioo_subset_Icc_self hI)).differentiableAt (Icc_mem_nhds hI.1 hI.2)

/-! ### Step functions -/

lemma step_integral (N : ℕ) (N0 : 0 < N) (Z : ℕ → ℝ) :
    IntervalIntegrable (fun n : ℝ => Z ⌊n * N⌋₊) volume 0 1 ∧
    ∫ n in (0:ℝ)..1, Z ⌊n * N⌋₊ = (∑ k ∈ range N, Z k)/N := by
  have Nr : (0:ℝ) < N := by exact_mod_cast N0
  set a : ℕ → ℝ := fun k => (k:ℝ)/N with ha
  have ae : ∀ k : ℕ, ∀ᵐ n, n ∈ Set.uIoc (a k) (a (k+1)) → Z ⌊n * N⌋₊ = Z k := by
    intro k
    have ne : ∀ᵐ n : ℝ, n ≠ a (k+1) := by
      rw [ae_iff]
      simp
    filter_upwards [ne] with n hn hI
    have le : a k ≤ a (k+1) := by
      simp only [ha]; push_cast; gcongr; linarith
    rw [Set.uIoc_of_le le] at hI
    have lt : n < a (k+1) := lt_of_le_of_ne hI.2 hn
    have l := hI.1
    simp only [ha] at l lt
    rw [div_lt_iff₀ Nr] at l
    rw [lt_div_iff₀ Nr] at lt
    have : ⌊n * N⌋₊ = k := by
      rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) l.le)]
      push_cast at lt
      exact ⟨l.le, lt⟩
    rw [this]
  have int : ∀ k : ℕ, IntervalIntegrable (fun n : ℝ => Z ⌊n * N⌋₊) volume (a k) (a (k+1)) := by
    intro k
    refine (intervalIntegrable_const (c := Z k)).congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 ?_
    filter_upwards [ae k] with n hn hI
    exact (hn hI).symm
  have val : ∀ k : ℕ, ∫ n in (a k)..(a (k+1)), Z ⌊n * N⌋₊ = Z k / N := by
    intro k
    rw [intervalIntegral.integral_congr_ae (ae k), intervalIntegral.integral_const, smul_eq_mul]
    have : a (k+1) - a k = 1/N := by
      simp only [ha]; push_cast; ring
    rw [this]; ring
  have e0 : a 0 = 0 := by simp [ha]
  have eN : a N = 1 := by simp only [ha]; exact div_self Nr.ne'
  have i := IntervalIntegrable.trans_iterate (a := a) (n := N) (fun k _ => int k)
  have s := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := N) (fun k _ => int k)
  rw [e0, eN] at i s
  refine ⟨i, ?_⟩
  rw [← s, sum_congr rfl (fun k _ => val k), sum_div]

/-! ### The bound on the values of the N-player game -/

/-- every solution of the Nash system with reward m + y, 0 <= y <= 1, is bounded by 2 -/
theorem nash_bound {y T : ℝ} {N : ℕ} (N2 : 2 ≤ N) (T0 : 0 ≤ T) (y0 : 0 ≤ y) (y1 : y ≤ 1)
    {v : Fin N → (Fin N → Bool) → ℝ → ℝ} (hv : NashSys (fun m => m + y) T N v) :
    ∀ i x, ∀ τ ∈ Set.Icc 0 T, |v i x τ| ≤ 2 := by
  obtain ⟨p⟩ := exists_Sol (N-1) (θ := (y+1)/2) (T := T) (by linarith) (by linarith) T0
  have yθ : y = 2*((y+1)/2) - 1 := by ring
  have sv := symv_nash yθ N2 p
  intro i x τ hτ
  rw [nash_unique hv sv i x τ hτ]
  unfold symv
  split
  · exact (p.bound τ hτ _).2
  · exact (p.bound τ hτ _).1

/-- hence every difference of values is bounded by 4 -/
theorem nash_diff_bound {y T : ℝ} {N : ℕ} (N2 : 2 ≤ N) (T0 : 0 ≤ T) (y0 : 0 ≤ y) (y1 : y ≤ 1)
    {v : Fin N → (Fin N → Bool) → ℝ → ℝ} (hv : NashSys (fun m => m + y) T N v) :
    ∀ i x x', ∀ τ ∈ Set.Icc 0 T, |v i x τ - v i x' τ| ≤ 4 := by
  intro i x x' τ hτ
  have a := abs_le.1 (nash_bound N2 T0 y0 y1 hv i x τ hτ)
  have b := abs_le.1 (nash_bound N2 T0 y0 y1 hv i x' τ hτ)
  exact abs_le.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩

/-! ### The conclusion -/

/-- Z_k of player j at time to go T, read at the state x k -/
def Zd {N : ℕ} (v : Fin N → (Fin N → Bool) → ℝ → ℝ) (T : ℝ) (j : Fin N) (x : ℕ → Fin N → Bool)
    (k : ℕ) : ℝ :=
  v j (Function.update (x k) j true) T - v j (Function.update (x k) j false) T

/-- u(0,T) = 0 and u(1,T) <= 2y, for all y >= 0 and T >= 0 -/
theorem uval_ends {y T : ℝ} (T0 : 0 ≤ T) (y0 : 0 ≤ y) : uval y T 0 = 0 ∧ uval y T 1 ≤ 2*y := by
  refine ⟨(pot_zero T0 y0).csInf_eq, ?_⟩
  refine csInf_le (costs_bdd T0 y0 1) ⟨_, _, _, adm_const zero_le_one le_rfl, ?_⟩
  rw [const_cost]; unfold Phi; ring

/-- if the average of Z is at least u(1,T) - u(0,T) + e, the L1 distance of the step function
Z_floor(nN) from du/dn is at least e -/
theorem L1_of_average {y T e : ℝ} (T0 : 0 ≤ T) (y0 : 0 ≤ y) (y1 : y ≤ 1) {N : ℕ} (N0 : 0 < N)
    (Z : ℕ → ℝ) (avg : uval y T 1 - uval y T 0 + e ≤ (∑ k ∈ range N, Z k)/N) :
    e ≤ ∫ n in (0:ℝ)..1, |Z ⌊n * N⌋₊ - deriv (uval y T) n| := by
  have st := step_integral N N0 Z
  obtain ⟨_, di, dint⟩ := uval_integral T0 y0 y1
  have diff : ∫ n in (0:ℝ)..1, (Z ⌊n * N⌋₊ - deriv (uval y T) n)
      = (∑ k ∈ range N, Z k)/N - (uval y T 1 - uval y T 0) := by
    rw [intervalIntegral.integral_sub st.1 di, st.2, dint]
  have a := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun n => Z ⌊n * N⌋₊ - deriv (uval y T) n) zero_le_one
  rw [diff] at a
  have b := (le_abs_self _).trans a
  linarith

/-- the same from a lower bound 2y + e of the average, which is what is proved for the game -/
theorem L1_of_average_2y {y T e : ℝ} (T0 : 0 ≤ T) (y0 : 0 ≤ y) (y1 : y ≤ 1) {N : ℕ} (N0 : 0 < N)
    (Z : ℕ → ℝ) (avg : 2*y + e ≤ (∑ k ∈ range N, Z k)/N) :
    e ≤ ∫ n in (0:ℝ)..1, |Z ⌊n * N⌋₊ - deriv (uval y T) n| := by
  have u := uval_ends T0 y0
  exact L1_of_average T0 y0 y1 N0 Z (by linarith [u.1, u.2])

/-- Theorem 1 in L1 form: the value differences of the N-player game stay away from the
derivative of the potential value function. Same quantifiers as `lin_main`. -/
theorem lin_L1 : ∃ h0 > (0:ℝ), ∃ c > (0:ℝ), ∀ K κ h : ℝ,
    1000000 ≤ K → K ≤ 2000000 → 1 ≤ κ → κ ≤ 2 → 0 < h → h ≤ h0 →
    ∀ y T : ℝ, y = 1 - 2*K*h^2 → T = 1/4 + κ*h →
      ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
        ∀ v : Fin N → (Fin N → Bool) → ℝ → ℝ, NashSys (fun m => m + y) T N v →
          ∀ (j : Fin N) (x : ℕ → Fin N → Bool), (∀ k < N, oth (x k) j = k) →
            c*h^4 ≤ (∫ n in (0:ℝ)..1, |Zd v T j x ⌊n * N⌋₊ - deriv (uval y T) n|) ∧
            c/16000000000000*(1-y)^2
              ≤ (∫ n in (0:ℝ)..1, |Zd v T j x ⌊n * N⌋₊ - deriv (uval y T) n|) := by
  obtain ⟨h0, h00, c, c0, H⟩ := lin_main
  refine ⟨min h0 (1/10000000), lt_min h00 (by norm_num), c, c0, ?_⟩
  intro K κ h K0 K1 k1 k2 hp hsm y T hy hT
  have h7 : h ≤ 1/10000000 := hsm.trans (min_le_right _ _)
  obtain ⟨_, _, N0, G⟩ := H K κ h K0 K1 k1 k2 hp (hsm.trans (min_le_left _ _)) y T hy hT
  have h2 : 0 < h^2 := pow_pos hp 2
  have hh : h^2 ≤ (1/10000000)^2 := pow_le_pow_left₀ hp.le h7 2
  have Kh2 : 1000000*h^2 ≤ K*h^2 := mul_le_mul_of_nonneg_right K0 h2.le
  have Kh2' : K*h^2 ≤ 2000000*h^2 := mul_le_mul_of_nonneg_right K1 h2.le
  have y1 : y ≤ 1 := by rw [hy]; linarith
  have y0 : 0 ≤ y := by rw [hy]; norm_num at hh; linarith
  have T0 : 0 ≤ T := by
    rw [hT]
    have := mul_nonneg (le_trans zero_le_one k1) hp.le
    linarith
  refine ⟨max N0 1, fun N hN v hv j x hx => ?_⟩
  have N1 : 0 < N := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hN)
  obtain ⟨_, _, low⟩ := G N (le_trans (le_max_left _ _) hN)
  have l := low v hv j x hx
  have main : c*h^4 ≤ ∫ n in (0:ℝ)..1, |Zd v T j x ⌊n * N⌋₊ - deriv (uval y T) n| :=
    L1_of_average_2y T0 y0 y1 N1 (Zd v T j x) l
  refine ⟨main, le_trans ?_ main⟩
  have q : (1-y)^2 ≤ 16000000000000 * h^4 := by
    have e : 1-y = 2*(K*h^2) := by rw [hy]; ring
    rw [e]
    have := pow_le_pow_left₀ (show 0 ≤ 2*(K*h^2) by linarith)
      (show 2*(K*h^2) ≤ 4000000*h^2 by linarith) 2
    have e2 : (4000000*h^2)^2 = 16000000000000 * h^4 := by ring
    linarith
  have := mul_le_mul_of_nonneg_left q c0.le
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0:ℝ) < 16000000000000)]
  linarith

end Lin

#print axioms Lin.nash_bound
#print axioms Lin.nash_diff_bound
#print axioms Lin.uval_lipschitz
#print axioms Lin.uval_integral
#print axioms Lin.uval_ends
#print axioms Lin.L1_of_average
#print axioms Lin.L1_of_average_2y
#print axioms Lin.lin_L1
