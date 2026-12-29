/- GENG.lean: the parts of EXIT/EXITD which do not depend on the cost. d = m+1 states, any m >= 1, any horizon.
`nash_uniqueG` (any terminal cost), `sol_nashG` (any positive g), `reduceG` and `lower_potential`
(potential problem, any nondecreasing G, in particular G' = g >= 0). -/
import EXITD

set_option linter.all false
set_option maxHeartbeats 1000000

namespace Exit

open Set Real Finset Filter MeasureTheory
open scoped Topology NNReal

variable {m N : ℕ}

/-- the N-player system with an arbitrary terminal cost `tc` -/
structure NashSysG (tc : Fin N → (Fin N → Fin (m+1)) → ℝ) (T : ℝ)
    (v : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ) : Prop where
  eq : ∀ i x, ∀ t ∈ Icc 0 T, HasDerivWithinAt (v i x)
    (-(∑ k, (rateD v i x k t)^2)/2
      + ∑ j ∈ univ.erase i, ∑ k, rateD v j x k t * (v i (Function.update x j k) t - v i x t)) (Icc 0 T) t
  init : ∀ i x, v i x 0 = tc i x

/-- terminal cost h(share of the others in state 0) in state 0, nothing elsewhere -/
noncomputable def termH (h : ℝ → ℝ) (i : Fin N) (x : Fin N → Fin (m+1)) : ℝ :=
  if x i = 0 then h ((othD x i : ℝ)/((N:ℝ)-1)) else 0

/-! ## Existence and uniqueness -/

theorem sol_nashG {h : ℝ → ℝ} (hp : ∀ n : ℕ, 0 < h ((n:ℝ)/((N:ℝ)-1))) (T : ℝ) {gm : ℕ → ℝ}
    (hg : ∀ n : ℕ, gm n = h ((n:ℝ)/((N:ℝ)-1))) :
    NashSysG (termH h) T (solD gm : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ) := by
  have gp : ∀ n, 0 < gm n := fun n => by rw [hg]; exact hp n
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
    unfold solD termH
    rw [mul_zero, (lv_props gp _).2.2.1, hg]

theorem nash_uniqueG {tc : Fin N → (Fin N → Fin (m+1)) → ℝ} {T : ℝ} {v v' : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ}
    (h : NashSysG tc T v) (h' : NashSysG tc T v') : ∀ i x, ∀ t ∈ Icc 0 T, v i x t = v' i x t := by
  set I := Fin N × (Fin N → Fin (m+1))
  have bnd : ∀ v : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ, NashSysG tc T v →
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
  have d : ∀ v : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ, NashSysG tc T v →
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

/-! ## The potential problem -/

/-- every admissible d-state path gives an admissible two-state path on [0, mT] with the same end and no larger cost -/
theorem reduceG (m0 : 0 < m) {T : ℝ} (T0 : 0 < T) {mu0 : Fin (m+1) → ℝ} (h0 : 0 ≤ mu0 0)
    {mu : ℝ → Fin (m+1) → ℝ} {al : ℝ → Fin (m+1) → Fin (m+1) → ℝ} (h : AdmD T mu0 mu al) :
    ∃ x a1 a0 : ℝ → ℝ, Adm ((m:ℝ)*T) (mu0 0) x a1 a0 ∧ x ((m:ℝ)*T) = mu T 0 ∧
      (∫ t in (0:ℝ)..((m:ℝ)*T), (x t * (a1 t)^2 + (1 - x t) * (a0 t)^2)/2)
        ≤ ∫ t in (0:ℝ)..T, (∑ i, mu t i * ∑ j ∈ univ.erase i, (al t i j)^2)/2 := by
  have mr : (0:ℝ) < m := by exact_mod_cast m0
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast m0
  have uI : uIcc (0:ℝ) T = Icc 0 T := uIcc_of_le T0.le
  set E : Finset (Fin (m+1)) := univ.erase 0 with hE
  have Ec : (E.card : ℝ) = m := by rw [hE, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; simp
  set x : ℝ → ℝ := fun t => mu t 0 with hx
  set A : ℝ → ℝ := fun t => ∑ j ∈ E, al t 0 j with hA
  set I : ℝ → ℝ := fun t => ∑ j ∈ E, mu t j * al t j 0 with hI
  set A2 : ℝ → ℝ := fun t => A t/m with hA2
  set be : ℝ → ℝ := fun t => I t/(1 - x t) with hbe
  have rest : ∀ t ∈ Icc 0 T, ∑ j ∈ E, mu t j = 1 - x t := fun t ht => by
    have s := (h.simplex t ht).2
    rw [← add_sum_erase univ (fun i => mu t i) (mem_univ 0)] at s
    simp only [hx, hE]; linarith
  have share : ∀ t ∈ Icc 0 T, 0 ≤ x t ∧ x t ≤ 1 := fun t ht => by
    have p := (h.simplex t ht).1
    have q : 0 ≤ ∑ j ∈ E, mu t j := sum_nonneg fun j _ => p j
    rw [rest t ht] at q
    exact ⟨p 0, by linarith⟩
  have le1 : ∀ t ∈ Icc 0 T, ∀ j ∈ E, mu t j ≤ 1 - x t := fun t ht j hj => by
    rw [← rest t ht]
    exact single_le_sum (f := fun j => mu t j) (fun k _ => (h.simplex t ht).1 k) hj
  have Ipos : ∀ t ∈ Icc 0 T, 0 ≤ I t := fun t ht =>
    sum_nonneg fun j _ => mul_nonneg ((h.simplex t ht).1 j) (h.nonneg t ht j 0)
  -- the inflow into state 0
  have flux : ∀ t ∈ Icc 0 T, (1 - x t) * be t = I t := by
    intro t ht
    by_cases c : 1 - x t = 0
    · have z : I t = 0 := sum_eq_zero fun j hj => by
        have p := (h.simplex t ht).1 j
        have q := le1 t ht j hj
        rw [show mu t j = 0 by linarith, zero_mul]
      rw [c, zero_mul, z]
    · simp only [hbe]; field_simp
  have CS : ∀ t ∈ Icc 0 T, (I t)^2 ≤ (1 - x t) * ∑ j ∈ E, mu t j * (al t j 0)^2 := by
    intro t ht
    rw [← rest t ht]
    refine sum_sq_le_sum_mul_sum_of_sq_eq_mul E (fun j _ => (h.simplex t ht).1 j)
      (fun j _ => mul_nonneg ((h.simplex t ht).1 j) (sq_nonneg _)) (fun j _ => ?_)
    ring
  have becost : ∀ t ∈ Icc 0 T, (1 - x t) * (be t)^2 ≤ ∑ j ∈ E, mu t j * (al t j 0)^2 := by
    intro t ht
    have S0 : 0 ≤ ∑ j ∈ E, mu t j * (al t j 0)^2 :=
      sum_nonneg fun j _ => mul_nonneg ((h.simplex t ht).1 j) (sq_nonneg _)
    rcases (sub_nonneg.2 (share t ht).2).eq_or_lt with c | c
    · rw [← c, zero_mul]; exact S0
    · have e : (1 - x t) * (be t)^2 = (I t)^2/(1 - x t) := by
        have := c.ne'
        simp only [hbe]; field_simp
      rw [e, div_le_iff₀ c, mul_comm]
      exact CS t ht
  have besq : ∀ t ∈ Icc 0 T, (be t)^2 ≤ ∑ j ∈ E, (al t j 0)^2 := by
    intro t ht
    have S0 : 0 ≤ ∑ j ∈ E, (al t j 0)^2 := sum_nonneg fun j _ => sq_nonneg _
    rcases (sub_nonneg.2 (share t ht).2).eq_or_lt with c | c
    · simp only [hbe, ← c, div_zero]; simpa using S0
    · have w : ∑ j ∈ E, mu t j * (al t j 0)^2 ≤ (1 - x t) * ∑ j ∈ E, (al t j 0)^2 := by
        rw [mul_sum]
        exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (le1 t ht j hj) (sq_nonneg _)
      exact le_of_mul_le_mul_left ((becost t ht).trans w) c
  have Asq : ∀ t, (A t)^2 ≤ m * ∑ j ∈ E, (al t 0 j)^2 := fun t => by
    have := sq_sum_le_card_mul_sum_sq (s := E) (f := fun j => al t 0 j)
    rwa [Ec] at this
  have Apos : ∀ t ∈ Icc 0 T, 0 ≤ A t := fun t ht => sum_nonneg fun j _ => h.nonneg t ht 0 j
  -- integrability
  have Aint : IntervalIntegrable A volume 0 T := by
    have := IntervalIntegrable.sum E (f := fun j t => al t 0 j) (μ := volume) (a := 0) (b := T)
      (fun j _ => h.int 0 j)
    simpa only [Finset.sum_fn] using this
  have A2int : IntervalIntegrable A2 volume 0 T := Aint.div_const _
  have xc : ContinuousOn x (uIcc 0 T) := by rw [uI]; exact h.cont 0
  have Iint : IntervalIntegrable I volume 0 T := by
    have := IntervalIntegrable.sum E (f := fun j t => mu t j * al t j 0) (μ := volume) (a := 0) (b := T)
      (fun j _ => (h.int j 0).continuousOn_mul (by rw [uI]; exact h.cont j))
    simpa only [Finset.sum_fn] using this
  have inI : ∀ᵐ t ∂(volume.restrict (uIoc 0 T)), t ∈ Icc (0:ℝ) T := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [← uI]; exact uIoc_subset_uIcc ht
  have sqint : ∀ (F : Finset (Fin (m+1))) (f : Fin (m+1) → ℝ → ℝ), (∀ j ∈ F, IntervalIntegrable (f j) volume 0 T) →
      IntervalIntegrable (fun t => ∑ j ∈ F, f j t) volume 0 T := fun F f hf => by
    have := IntervalIntegrable.sum F (f := f) (μ := volume) (a := 0) (b := T) hf
    simpa only [Finset.sum_fn] using this
  have bem : AEStronglyMeasurable be (volume.restrict (uIoc 0 T)) := by
    have i1 : AEStronglyMeasurable I (volume.restrict (uIoc 0 T)) := Iint.def'.aestronglyMeasurable
    have x1 : AEStronglyMeasurable x (volume.restrict (uIoc 0 T)) :=
      (xc.intervalIntegrable).def'.aestronglyMeasurable
    exact (i1.aemeasurable.div (aemeasurable_const.sub x1.aemeasurable)).aestronglyMeasurable
  have besqint : IntervalIntegrable (fun t => (be t)^2) volume 0 T := by
    refine (sqint E (fun j t => (al t j 0)^2) fun j _ => h.sq j 0).mono_fun' (bem.pow 2) ?_
    filter_upwards [inI] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact besq t ht
  have beint : IntervalIntegrable be volume 0 T := by
    refine ((besqint.add (intervalIntegrable_const (c := (1:ℝ))))).mono_fun' bem ?_
    filter_upwards [inI] with t ht
    rw [Real.norm_eq_abs]
    have s := sq_nonneg (|be t| - 1/2)
    have e : |be t|^2 = (be t)^2 := sq_abs _
    have z := abs_nonneg (be t)
    show |be t| ≤ (be t)^2 + 1
    nlinarith
  have A2sqint : IntervalIntegrable (fun t => (A2 t)^2) volume 0 T := by
    refine (sqint E (fun j t => (al t 0 j)^2) fun j _ => h.sq 0 j).mono_fun'
      (A2int.def'.aestronglyMeasurable.pow 2) ?_
    filter_upwards [inI] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have s := Asq t
    have S0 : 0 ≤ ∑ j ∈ E, (al t 0 j)^2 := sum_nonneg fun j _ => sq_nonneg _
    simp only [hA2]
    rw [div_pow, div_le_iff₀ (pow_pos mr 2)]
    refine s.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by rw [pow_two]; exact le_mul_of_one_le_left mr.le m1) S0
  -- the two-state path at time scale m
  have mem : ∀ s ∈ Icc 0 ((m:ℝ)*T), s/m ∈ Icc 0 T := fun s hs =>
    ⟨div_nonneg hs.1 mr.le, by rw [div_le_iff₀ mr, mul_comm]; exact hs.2⟩
  set f : ℝ → ℝ := fun t => (1 - x t) * be t - x t * (m * A2 t) with hf
  have adm : Adm ((m:ℝ)*T) (mu0 0) (fun s => x (s/m)) (fun s => A2 (s/m)) (fun s => be (s/m)/m) := by
    refine ⟨fun s hs => div_nonneg (Apos _ (mem s hs)) mr.le,
      fun s hs => div_nonneg (div_nonneg (Ipos _ (mem s hs)) (sub_nonneg.2 (share _ (mem s hs)).2)) mr.le,
      scale_int mr A2int, (scale_int mr beint).div_const _, scale_int mr A2sqint, ?_, ?_,
      fun s hs => share _ (mem s hs), fun s hs => ?_⟩
    · have := (scale_int mr besqint).div_const ((m:ℝ)^2)
      simpa only [div_pow] using this
    · exact (h.cont 0).comp (continuous_id.div_const _).continuousOn mem
    · have st := h.state (s/m) (mem s hs) 0
      have e : ∫ u in (0:ℝ)..(s/m), ∑ j, (mu u j * al u j 0 - mu u 0 * al u 0 j)
          = ∫ u in (0:ℝ)..(s/m), f u := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        have uT : u ∈ Icc 0 T := by
          rw [uIcc_of_le (mem s hs).1] at hu
          exact ⟨hu.1, hu.2.trans (mem s hs).2⟩
        have split : ∑ j, (mu u j * al u j 0 - mu u 0 * al u 0 j)
            = ∑ j ∈ E, (mu u j * al u j 0 - mu u 0 * al u 0 j) := by
          rw [hE]; exact (sum_erase _ (by ring)).symm
        show _ = f u
        rw [split, sum_sub_distrib, ← mul_sum]
        have v : (m:ℝ) * A2 u = A u := by simp only [hA2]; field_simp
        simp only [hf]
        rw [flux u uT, v]
      have c : ∫ u in (0:ℝ)..s, f (u/m) = m * ∫ u in (0:ℝ)..(s/m), f u := by
        rw [intervalIntegral.integral_comp_div f mr.ne', zero_div, smul_eq_mul]
      have g1 : ∫ u in (0:ℝ)..s, ((1 - x (u/m)) * (be (u/m)/m) - x (u/m) * A2 (u/m))
          = ∫ u in (0:ℝ)..(s/m), f u := by
        have q : ∀ u : ℝ, (1 - x (u/m)) * (be (u/m)/m) - x (u/m) * A2 (u/m) = f (u/m)/m := fun u => by
          simp only [hf]; field_simp
        simp only [q]
        rw [intervalIntegral.integral_div, c]
        field_simp
      show x (s/m) = _
      rw [g1, ← e]
      exact st
  have xT : x ((m:ℝ)*T/m) = mu T 0 := by
    have : (m:ℝ)*T/m = T := by field_simp
    rw [this]
  refine ⟨_, _, _, adm, xT, ?_⟩
  set r : ℝ → ℝ := fun t => (x t * (A2 t)^2 + (1 - x t) * (be t/m)^2)/2 with hr
  have c : ∫ s in (0:ℝ)..((m:ℝ)*T), r (s/m) = m * ∫ t in (0:ℝ)..T, r t := by
    have e : (m:ℝ)*T/m = T := by field_simp
    rw [intervalIntegral.integral_comp_div r mr.ne', zero_div, smul_eq_mul, e]
  show ∫ s in (0:ℝ)..((m:ℝ)*T), r (s/m) ≤ _
  rw [c, ← intervalIntegral.integral_const_mul]
  have rint : IntervalIntegrable r volume 0 T := by
    refine IntervalIntegrable.div_const (IntervalIntegrable.add (A2sqint.continuousOn_mul xc) ?_) _
    have := (besqint.div_const ((m:ℝ)^2)).continuousOn_mul (continuousOn_const.sub xc : ContinuousOn (fun t => 1 - x t) (uIcc 0 T))
    refine this.congr fun t _ => ?_
    simp only [Pi.sub_apply, div_pow]
    rfl
  have dint : IntervalIntegrable (fun t => (∑ i, mu t i * ∑ j ∈ univ.erase i, (al t i j)^2)/2) volume 0 T := by
    refine (sqint univ (fun i t => mu t i * ∑ j ∈ univ.erase i, (al t i j)^2) fun i _ => ?_).div_const _
    exact (sqint _ (fun j t => (al t i j)^2) fun j _ => h.sq i j).continuousOn_mul (by rw [uI]; exact h.cont i)
  refine intervalIntegral.integral_mono_on T0.le (rint.const_mul _) dint fun t ht => ?_
  have p := (h.simplex t ht).1
  have split : ∑ i, mu t i * ∑ j ∈ univ.erase i, (al t i j)^2
      = x t * ∑ j ∈ E, (al t 0 j)^2 + ∑ i ∈ E, mu t i * ∑ j ∈ univ.erase i, (al t i j)^2 := by
    rw [hE]; exact (add_sum_erase univ (fun i => mu t i * ∑ j ∈ univ.erase i, (al t i j)^2) (mem_univ 0)).symm
  have back : ∑ j ∈ E, mu t j * (al t j 0)^2 ≤ ∑ i ∈ E, mu t i * ∑ j ∈ univ.erase i, (al t i j)^2 := by
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (p i)
    have i0 : i ≠ 0 := ne_of_mem_erase hi
    exact single_le_sum (f := fun j => (al t i j)^2) (fun _ _ => sq_nonneg _)
      (mem_erase.2 ⟨i0.symm, mem_univ _⟩)
  have out : m * (x t * (A2 t)^2) ≤ x t * ∑ j ∈ E, (al t 0 j)^2 := by
    have e : m * (x t * (A2 t)^2) = x t * ((A t)^2/m) := by simp only [hA2]; field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (share t ht).1
    rw [div_le_iff₀ mr, mul_comm]; exact Asq t
  have inn : m * ((1 - x t) * (be t/m)^2) ≤ ∑ j ∈ E, mu t j * (al t j 0)^2 := by
    have e : m * ((1 - x t) * (be t/m)^2) = ((1 - x t) * (be t)^2)/m := by field_simp
    rw [e]
    refine le_trans (div_le_self ?_ m1) (becost t ht)
    exact mul_nonneg (sub_nonneg.2 (share t ht).2) (sq_nonneg _)
  show m * r t ≤ _
  simp only [hr]
  rw [split]
  linarith

/-- two states: running cost of any path is at least that of the cheapest way to its end point -/
theorem lower_two {G0 : ℝ → ℝ} (mono : MonotoneOn G0 (Icc 0 1)) {T x0 : ℝ} (T0 : 0 < T) (h0 : 0 ≤ x0)
    (h1 : x0 ≤ 1) {x al be : ℝ → ℝ} (h : Adm T x0 x al be) :
    ∃ y ∈ Icc 0 x0, G0 y + 2*(sqrt x0 - sqrt y)^2/T
      ≤ (∫ t in (0:ℝ)..T, (x t * (al t)^2 + (1 - x t) * (be t)^2)/2) + G0 (x T) := by
  have run0 := run_nonneg T0.le h
  set run := ∫ t in (0:ℝ)..T, (x t * (al t)^2 + (1 - x t) * (be t)^2)/2 with hrun
  have sT := h.share T ⟨T0.le, le_rfl⟩
  rcases le_or_gt x0 (x T) with c | c
  · refine ⟨x0, ⟨h0, le_rfl⟩, ?_⟩
    have := mono ⟨h0, h1⟩ ⟨sT.1, sT.2⟩ c
    have z : 2*(sqrt x0 - sqrt x0)^2/T = 0 := by simp
    linarith
  · refine ⟨x T, ⟨sT.1, c.le⟩, ?_⟩
    suffices 2*(sqrt x0 - sqrt (x T))^2/T ≤ run by linarith
    have x0p : 0 < x0 := lt_of_le_of_lt sT.1 c
    rcases sT.1.eq_or_lt with z | p
    · have e : 2*(sqrt x0 - sqrt (x T))^2/T = 2*x0/T := by
        rw [← z, sqrt_zero, sub_zero, sq_sqrt h0]
      rw [e]
      by_contra con
      push Not at con
      set δ := 2*x0/T - run with hδ
      have δp : 0 < δ := by linarith
      set A := (2/T) * ((2*x0/T)/δ) with hA
      have A0 : 0 ≤ A := by positivity
      have v := verif T0.le h A0
      rw [← hrun, ← z, mul_zero, add_zero] at v
      have den : 1 + A*T/2 = (2*x0/T)/δ + 1 := by rw [hA]; field_simp; ring
      have key : A / (1 + A*T/2) * x0 = 2*x0/T - (2*x0/T)/((2*x0/T)/δ + 1) := by
        rw [den, hA]
        have : (2*x0/T)/δ + 1 ≠ 0 := by positivity
        field_simp
        ring
      have small : (2*x0/T)/((2*x0/T)/δ + 1) < δ := by
        rw [div_lt_iff₀ (by positivity)]
        have : δ * ((2*x0/T)/δ + 1) = 2*x0/T + δ := by field_simp
        linarith
      linarith
    · set s := sqrt x0 with hs
      set r := sqrt (x T) with hr
      have rp : 0 < r := sqrt_pos.2 p
      have rs : r ≤ s := sqrt_le_sqrt c.le
      have es : x0 = s^2 := (sq_sqrt h0).symm
      have er : x T = r^2 := (sq_sqrt p.le).symm
      set A := 2*(s/r - 1)/T with hA
      have A0 : 0 ≤ A := by
        have : 1 ≤ s/r := (one_le_div rp).2 rs
        exact div_nonneg (by linarith) T0.le
      have v := verif T0.le h A0
      have den : 1 + A*T/2 = s/r := by rw [hA]; field_simp; ring
      have sp : 0 < s := lt_of_lt_of_le rp rs
      have key : A / (1 + A*T/2) * x0 - A * x T = 2*(s - r)^2/T := by
        rw [den, er, es, hA]; field_simp
      rw [← hrun] at v
      linarith

/-- **Lower bound for the potential problem**, d states, any nondecreasing G: the cost of every path is at least
`G y + 2 (sqrt mu_0 - sqrt y)^2/(mT)` for some end share y in [0, mu_0]. -/
theorem lower_potential (m0 : 0 < m) {G0 : ℝ → ℝ} (mono : MonotoneOn G0 (Icc 0 1)) {T : ℝ} (T0 : 0 < T)
    {mu0 : Fin (m+1) → ℝ} (p0 : ∀ i, 0 ≤ mu0 i) (s0 : ∑ i, mu0 i = 1)
    {mu : ℝ → Fin (m+1) → ℝ} {al : ℝ → Fin (m+1) → Fin (m+1) → ℝ} (h : AdmD T mu0 mu al) :
    ∃ y ∈ Icc 0 (mu0 0), G0 y + 2*(sqrt (mu0 0) - sqrt y)^2/((m:ℝ)*T)
      ≤ (∫ t in (0:ℝ)..T, (∑ i, mu t i * ∑ j ∈ univ.erase i, (al t i j)^2)/2) + G0 (mu T 0) := by
  have mT : (0:ℝ) < m*T := mul_pos (by exact_mod_cast m0) T0
  have h1 : mu0 0 ≤ 1 := by
    rw [← s0]; exact single_le_sum (fun i _ => p0 i) (mem_univ 0)
  obtain ⟨x, a1, a0, adm, xT, le⟩ := reduceG m0 T0 (p0 0) h
  obtain ⟨y, hy, k⟩ := lower_two mono mT (p0 0) h1 adm
  refine ⟨y, hy, k.trans ?_⟩
  rw [xT]; exact add_le_add le le_rfl

end Exit

#print axioms Exit.sol_nashG
#print axioms Exit.nash_uniqueG
#print axioms Exit.reduceG
#print axioms Exit.lower_two
#print axioms Exit.lower_potential
