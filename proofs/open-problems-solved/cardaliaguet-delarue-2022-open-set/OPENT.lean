/- OPENT.lean: Lemma T (section O4 of the proof) without probability: players in the targets hardly spend
anything.  The proof compares Gam_j with one barrier on the whole finite system, by first touching.
Imports OPENA.lean (definitions and facts (1)-(6)). -/
import OPENA

set_option linter.all false
set_option maxHeartbeats 1600000

namespace OPEN

open Set Real Finset Filter Exit
open scoped Topology NNReal

variable {m M : ℕ}

/-- a move of player i from state k lowers the number in k by one -/
lemma cnt_update_from (x : Cfg m M) (i : Fin (M+1)) {k k' : Fin (m+1)} (hi : x i = k) (ne : k' ≠ k) :
    cnt (Function.update x i k') k + 1 = cnt x k := by
  unfold cnt
  have e : (univ.filter fun j => Function.update x i k' j = k) = (univ.filter fun j => x j = k).erase i := by
    ext j
    by_cases h : j = i
    · subst h; simp [ne]
    · simp [h, Function.update_of_ne h]
  rw [e]
  exact card_erase_add_one (s := univ.filter fun j => x j = k) (a := i)
    (mem_filter.2 ⟨Finset.mem_univ _, hi⟩)

/-- a move of a player who is not in k does not lower the number in k -/
lemma cnt_update_other (x : Cfg m M) (i : Fin (M+1)) {k : Fin (m+1)} (hi : x i ≠ k) (k' : Fin (m+1)) :
    cnt x k ≤ cnt (Function.update x i k') k := by
  unfold cnt
  refine card_le_card fun j hj => ?_
  rw [mem_filter] at hj ⊢
  have h : j ≠ i := fun e => hi (e ▸ hj.2)
  exact ⟨Finset.mem_univ _, by rw [Function.update_of_ne h]; exact hj.2⟩

/-- the inequality for one move to a target: the energy pays for the rate above 1/4 -/
lemma target_move {r J Δ C : ℝ} (r0 : 0 ≤ r) (J0 : 0 ≤ J) (C0 : 0 ≤ C) (CJ : 16 * J^2 ≤ C)
    (h : r ≤ max (J * Δ + 1/12) 0) : -(1/32) ≤ C * (r * Δ^2) - r^2/2 := by
  have e0 : 0 ≤ C * (r * Δ^2) := mul_nonneg C0 (mul_nonneg r0 (sq_nonneg _))
  rcases le_or_gt r (1/4) with c | c
  · nlinarith
  · have h1 : r ≤ J * Δ + 1/12 := by
      rcases le_max_iff.1 h with q | q
      · exact q
      · linarith
    have h2 : (2/3) * r ≤ J * Δ := by linarith
    have h3 : ((2/3) * r)^2 ≤ (J * Δ)^2 := pow_le_pow_left₀ (by positivity) h2 2
    have h4 : 16 * (J*Δ)^2 ≤ C * Δ^2 := by
      have := mul_le_mul_of_nonneg_right CJ (sq_nonneg Δ)
      nlinarith
    have h5 : (64/9) * r^2 ≤ C * Δ^2 := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 r0
    have h7 : (1/4) * r^2 ≤ r^3 := by nlinarith [sq_nonneg r]
    nlinarith

/-- the inequality for the return to 0: a positive rate forces J Δ > 1/2, and the energy pays for all -/
lemma return_move {r J Δ A : ℝ} (r0 : 0 ≤ r) (J0 : 0 ≤ J) (A2 : 2 ≤ A)
    (h : r ≤ max (J * Δ + 1/12 - 2/3) 0) : 0 ≤ 16 * J^2 * (A+2) * (r * Δ^2) - (A+1) * r - r^2/2 := by
  rcases r0.lt_or_eq with rp | e
  · have h1 : r ≤ J * Δ + 1/12 - 2/3 := by
      rcases le_max_iff.1 h with q | q
      · exact q
      · linarith
    set u := J * Δ with hu
    have u0 : 1/2 ≤ u := by linarith
    have ru : r ≤ u := by linarith
    have key : A + 1 + r/2 ≤ 16 * (A+2) * u^2 := by
      have h2 : u/2 ≤ u^2 := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 16*(A+2) by linarith)
      nlinarith
    have := mul_le_mul_of_nonneg_left key r0
    have e : 16 * J^2 * (A+2) * (r * Δ^2) = r * (16 * (A+2) * u^2) := by rw [hu]; ring
    nlinarith
  · rw [← e]; simp

/-- **Lemma T** (statement). For given m, A and δ > 0 and all large M: for every data set,
every solution v of the Nash system and every player j in a target, if every target holds at least δ (M+1) players
then Gam_j <= 1/16 at all times. -/
theorem lemmaT {m : ℕ} (m0 : 0 < m) {A : ℝ} (A2 : 2 ≤ A) {δ : ℝ} (δ0 : 0 < δ) :
    ∀ᶠ M : ℕ in Filter.atTop, ∀ (g : ℝ → ℝ) (F) (D : Data m M A g F) (v) (hv : NashSysG (tc F) (1/m) v)
      (X) (hX : IsX A g v (1/m) X) (j : Fin (M+1)) (G) (hG : IsGam g v (1/m) j G) (x : Cfg m M), x j ≠ 0 →
      (∀ k, k ≠ 0 → δ * (M+1) ≤ cnt x k) → ∀ t ∈ Set.Icc (0:ℝ) (1/m), G x t ≤ 1/16 := by
  have mr : (0:ℝ) < m := by exact_mod_cast m0
  set J : ℝ := Jc m A with hJ
  have J0 : 0 ≤ J := div_nonneg (by linarith) (by positivity)
  set C : ℝ := 16 * J^2 * (A+2) with hC
  have C0 : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)
  set pm : ℝ := exp (-(J+2))/2 with hpm
  have pm0 : 0 < pm := div_pos (exp_pos _) two_pos
  set dp : ℝ := δ * pm with hdp
  have dp0 : 0 < dp := mul_pos δ0 pm0
  have pm1 : pm ≤ 1/2 := by
    have : exp (-(J+2)) ≤ 1 := exp_le_one_iff.2 (by linarith)
    rw [hpm]; linarith
  have dpd : dp ≤ δ := by
    rw [hdp]; exact mul_le_of_le_one_right δ0.le (by linarith)
  -- the conditions on N
  have big : ∀ a b : ℝ, 0 < a → ∀ᶠ N : ℕ in atTop, b ≤ a * ((N:ℝ)+1) := by
    intro a b a0
    have t : Tendsto (fun N : ℕ => a * ((N:ℝ)+1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop a0
    exact t.eventually_ge_atTop b
  have e1 := big (dp * (9/1000)) (C/4) (by positivity)
  have e2 := big (dp * pm * (9/1000)) ((J+1)^2/2 + (J+1)*(A+1) + 1) (by positivity)
  set c : ℝ := δ * pm * (1 - log 2) with hc
  have c0 : 0 < c := by
    have : log 2 < 1 := by have := log_two_lt_d9; linarith
    exact mul_pos (mul_pos δ0 pm0) (by linarith)
  have e3 : ∀ᶠ N : ℕ in atTop, (A+2) * m * exp (-(c * ((N:ℝ)+1))) ≤ 9/1000 := by
    have t : Tendsto (fun N : ℕ => c * ((N:ℝ)+1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop c0
    have t2 : Tendsto (fun N : ℕ => (A+2) * m * exp (-(c * ((N:ℝ)+1)))) atTop (𝓝 ((A+2) * m * 0)) :=
      (tendsto_exp_neg_atTop_nhds_zero.comp t).const_mul _
    rw [mul_zero] at t2
    exact t2.eventually_le_const (by norm_num)
  filter_upwards [e1, e2, e3] with M h1 h2 h3
  intro g F D v hv X hX j G hG x xj counts t ht
  set N : ℝ := (M:ℝ)+1 with hN
  have N0 : 0 < N := by positivity
  have T0 : (0:ℝ) ≤ 1/m := by positivity
  have mt1 : ∀ u ∈ Icc (0:ℝ) (1/m), (m:ℝ)*u ≤ 1 := fun u hu => by
    have := mul_le_mul_of_nonneg_left hu.2 mr.le
    rwa [mul_one_div_cancel mr.ne'] at this
  obtain ⟨W, hW⟩ := W_exists hv T0 hX j
  -- the barrier
  set p : ℝ → ℝ := fun t => exp (-((J+2) * (m*t)))/2 with hp
  set P : Fin (m+1) → Cfg m M → ℝ → ℝ := fun k y u => exp (dp * N * log 2 + (cnt y k : ℝ) * log (1 - p u)) with hP
  set base : Cfg m M → ℝ := fun y => if y j = 0 then A+1 else 0 with hbase
  set B : Cfg m M → ℝ → ℝ := fun y u => base y + 1/100 + (m*u)/30 + C * W y u + (A+2) * ∑ k ∈ univ.erase 0, P k y u
    with hB
  have prange : ∀ u ∈ Icc (0:ℝ) (1/m), pm ≤ p u ∧ p u ≤ 1/2 := by
    intro u hu
    have s0 : 0 ≤ (m:ℝ)*u := mul_nonneg mr.le hu.1
    have s1 := mt1 u hu
    have a1 : exp (-(J+2)) ≤ exp (-((J+2) * (m*u))) := exp_le_exp.2 (neg_le_neg (by
      have := mul_le_mul_of_nonneg_left s1 (show 0 ≤ J+2 by linarith)
      linarith))
    have a2 : exp (-((J+2) * (m*u))) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by linarith) s0))
    exact ⟨div_le_div_of_nonneg_right a1 two_pos.le, div_le_div_of_nonneg_right a2 two_pos.le⟩
  have P0 : ∀ k y u, 0 < P k y u := fun _ _ _ => exp_pos _
  have sumP : ∀ y u, 0 ≤ ∑ k ∈ univ.erase 0, P k y u := fun y u => sum_nonneg fun k _ => (P0 _ _ _).le
  have Gle : ∀ y, ∀ u ∈ Icc (0:ℝ) (1/m), G y u ≤ A+1 := fun y u hu => (fact2 D hv hX hG y hu).2
  -- G stays below the barrier
  have low : ∀ y u, u ∈ Icc (0:ℝ) (1/m) → 0 < B y u - G y u := by
    have main := touch (T := (1/m : ℝ)) (ι := Cfg m M) (fun y u => B y u - G y u) ?_ ?_ ?_
    · exact fun y u hu => main y u hu
    · intro y
      have pc : Continuous p := (continuous_exp.comp (continuous_const.mul
        (continuous_const.mul continuous_id)).neg).div_const _
      have Pc : ∀ k, ContinuousOn (P k y) (Icc 0 (1/m)) := fun k => by
        refine continuous_exp.comp_continuousOn (continuousOn_const.add (continuousOn_const.mul ?_))
        refine ContinuousOn.log (continuousOn_const.sub pc.continuousOn) fun u hu => ?_
        have := (prange u hu).2
        intro e; linarith
      have c1 : ContinuousOn (fun u : ℝ => base y + 1/100 + (m*u)/30) (Icc 0 (1/m)) :=
        (continuous_const.add ((continuous_const.mul continuous_id).div_const _)).continuousOn
      exact ((c1.add (continuousOn_const.mul (hW.cont y))).add
        (continuousOn_const.mul (continuousOn_finsetSum _ fun k _ => Pc k))).sub (hG.cont y)
    · intro y
      have W0 : W y 0 = 0 := hW.init y
      have G0 : G y 0 = if y j = 0 then g ((others j y 0 : ℝ)/M) else 0 := hG.init y
      have s0 := mul_nonneg (show 0 ≤ A+2 by linarith) (sumP y 0)
      simp only [hB, hbase, W0, G0, mul_zero, zero_div, add_zero]
      by_cases e : y j = 0
      · rw [if_pos e, if_pos e]
        have := (D.g_range (D.mem01 (others_le j y 0))).2
        linarith
      · rw [if_neg e, if_neg e]; linarith
    · intro u hu y zero all
      have uI : u ∈ Icc (0:ℝ) (1/m) := Ioc_subset_Icc_self hu
      have u0 : 0 ≤ u := uI.1
      have CW : 0 ≤ C * W y u := mul_nonneg C0 (W_nonneg hW y uI)
      have s0 := mul_nonneg (show 0 ≤ A+2 by linarith) (sumP y u)
      have mu0 : 0 ≤ (m:ℝ)*u := mul_nonneg mr.le u0
      have eqv : G y u = B y u := by linarith
      -- the player is in a target
      have yj : y j ≠ 0 := by
        intro e
        have := Gle y u uI
        have : A + 1 + 1/100 ≤ B y u := by
          simp only [hB, hbase, if_pos e]; linarith
        linarith
      have By : B y u = 1/100 + (m*u)/30 + C * W y u + (A+2) * ∑ k ∈ univ.erase 0, P k y u := by
        simp only [hB, hbase, if_neg yj, zero_add]
      -- every target holds more than dp N players
      have many : ∀ k : Fin (m+1), k ≠ 0 → dp * N < (cnt y k : ℝ) := by
        intro k k0
        by_contra few
        push Not at few
        have pr := prange u uI
        have l : log (1/2) ≤ log (1 - p u) := log_le_log (by norm_num) (by linarith)
        have l2 : log (1/2 : ℝ) = -log 2 := by rw [one_div, log_inv]
        have lg : 0 ≤ log 2 := log_nonneg (by norm_num)
        have P1 : 1 ≤ P k y u := by
          refine one_le_exp ?_
          have a := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (cnt y k) : (0:ℝ) ≤ cnt y k)
          rw [l2, mul_neg] at a
          have b := mul_le_mul_of_nonneg_right few lg
          linarith
        have S1 : 1 ≤ ∑ k ∈ univ.erase 0, P k y u :=
          P1.trans (single_le_sum (f := fun k => P k y u) (fun _ _ => (P0 _ _ _).le)
            (mem_erase.2 ⟨k0, Finset.mem_univ _⟩))
        have := mul_le_mul_of_nonneg_left S1 (show 0 ≤ A+2 by linarith)
        have := Gle y u uI
        linarith
      -- derivatives
      set e : ℝ := ∑ k, rateD v j y k u * (X (Function.update y j k) u - X y u)^2 with he
      set dP : Fin (m+1) → ℝ := fun k => (cnt y k : ℝ) * ((J+2) * m * p u / (1 - p u)) * P k y u with hdP
      have one : (1 - p u) ≠ 0 := by have := (prange u uI).2; intro q; linarith
      have pd : HasDerivAt p (-((J+2) * m) * p u) u := by
        have := ((((hasDerivAt_id u).const_mul (m:ℝ)).const_mul (J+2)).neg.exp).div_const 2
        refine this.congr_deriv ?_
        simp only [hp, id, Pi.neg_apply]; ring
      have Pd : ∀ k, HasDerivAt (P k y) (dP k) u := by
        intro k
        have := ((((pd.const_sub 1).log one).const_mul (cnt y k : ℝ)).const_add (dp * N * log 2)).exp
        refine this.congr_deriv ?_
        simp only [hdP, hP]; ring
      have Bd : HasDerivWithinAt (B y) ((m:ℝ)/30 + C * (gen v W y u + e) + (A+2) * ∑ k ∈ univ.erase 0, dP k)
          (Icc 0 (1/m)) u := by
        have d1 : HasDerivWithinAt (fun u : ℝ => (m*u)/30) ((m:ℝ)/30) (Icc 0 (1/m)) u := by
          have := (((hasDerivAt_id u).const_mul (m:ℝ)).div_const 30).hasDerivWithinAt (s := Icc (0:ℝ) (1/(m:ℝ)))
          simpa using this
        have d2 := (hW.eq y u uI).const_mul C
        have d3 := ((HasDerivAt.fun_sum (u := univ.erase 0) fun k _ => Pd k).const_mul (A+2)).hasDerivWithinAt
          (s := Icc (0:ℝ) (1/(m:ℝ)))
        exact ((d1.const_add (base y + 1/100)).add d2).add d3
      have Gd := hG.eq y u uI
      refine ⟨_, ?_, left hu (Bd.sub Gd)⟩
      -- the generator of G is at most that of B at a touching point
      have gGB : gen v G y u ≤ gen v B y u := by
        refine sum_le_sum fun i _ => sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left ?_ (rate_nonneg _ _ _ _)
        have := all (Function.update y i k)
        try dsimp only at this
        linarith
      have split : gen v B y u = (A+1) * rateD v j y 0 u + C * gen v W y u
          + (A+2) * ∑ k ∈ univ.erase 0, gen v (P k) y u := by
        have gb : ∑ i, ∑ k, rateD v i y k u * (base (Function.update y i k) - base y)
            = (A+1) * rateD v j y 0 u := by
          rw [sum_eq_single j]
          · rw [sum_eq_single (0 : Fin (m+1))]
            · simp only [hbase, Function.update_self, if_true, if_neg yj, sub_zero]; ring
            · intro k _ k0
              simp only [hbase, Function.update_self, if_neg k0, if_neg yj, sub_self, mul_zero]
            · exact fun q => absurd (Finset.mem_univ _) q
          · intro i _ ij
            refine sum_eq_zero fun k _ => ?_
            simp only [hbase, Function.update_of_ne ij.symm, sub_self, mul_zero]
          · exact fun q => absurd (Finset.mem_univ _) q
        have sw : ∑ k ∈ univ.erase 0, gen v (P k) y u
            = ∑ i, ∑ k', rateD v i y k' u * ∑ k ∈ univ.erase 0, (P k (Function.update y i k') u - P k y u) := by
          unfold gen
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun k' _ => (mul_sum _ _ _).symm
        rw [← gb, sw]
        unfold gen
        rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun k' _ => ?_
        rw [sum_sub_distrib]
        simp only [hB]
        ring
      -- the generator of P_k
      have pr := prange u uI
      have pp : 0 < p u := lt_of_lt_of_le pm0 pr.1
      have q0 : 0 < 1 - p u := by linarith [pr.2]
      have LP : ∀ k ∈ univ.erase (0 : Fin (m+1)), (cnt y k : ℝ) * m * P k y u * pm ≤ dP k - gen v (P k) y u := by
        intro k hk
        have k0 : k ≠ 0 := ne_of_mem_erase hk
        set K : ℝ := P k y u * (p u / (1 - p u)) with hK
        have K0' : 0 ≤ K := mul_nonneg (P0 _ _ _).le (div_nonneg pp.le q0.le)
        have each : ∀ i, ∑ k', rateD v i y k' u * (P k (Function.update y i k') u - P k y u)
            ≤ if y i = k then (m:ℝ) * ((J+1) * K) else 0 := by
          intro i
          by_cases yi : y i = k
          · rw [if_pos yi]
            have term : ∀ k', rateD v i y k' u * (P k (Function.update y i k') u - P k y u)
                ≤ if k' = k then 0 else (J+1) * K := by
              intro k'
              by_cases e : k' = k
              · have : Function.update y i k' = y := by rw [e, ← yi]; exact Function.update_eq_self _ _
                rw [if_pos e, this, sub_self, mul_zero]
              · rw [if_neg e]
                have n := cnt_update_from y i yi e
                have val : P k (Function.update y i k') u - P k y u = K := by
                  have c' : (cnt (Function.update y i k') k : ℝ) = (cnt y k : ℝ) - 1 := by
                    have : ((cnt (Function.update y i k') k : ℝ)) + 1 = (cnt y k : ℝ) := by exact_mod_cast n
                    linarith
                  have s : P k (Function.update y i k') u = P k y u * (1 - p u)⁻¹ := by
                    have il : (1 - p u)⁻¹ = exp (-log (1 - p u)) := by rw [exp_neg, exp_log q0]
                    simp only [hP]
                    rw [il, ← exp_add, c']; congr 1; ring
                  rw [s, hK]; field_simp; ring
                rw [val]
                exact mul_le_mul_of_nonneg_right (fact1 D hv y (by rw [yi]; exact k0) k' uI) K0'
            refine (sum_le_sum fun k' _ => term k').trans (le_of_eq ?_)
            rw [← add_sum_erase univ (fun k' : Fin (m+1) => if k' = k then (0:ℝ) else (J+1)*K) (Finset.mem_univ k),
              if_pos rfl, zero_add, sum_congr rfl (fun a ha => if_neg (ne_of_mem_erase ha)), sum_const,
              card_erase_of_mem (Finset.mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
          · rw [if_neg yi]
            refine sum_nonpos fun k' _ => mul_nonpos_of_nonneg_of_nonpos (rate_nonneg _ _ _ _) ?_
            have n := cnt_update_other y i yi k'
            have l : log (1 - p u) ≤ 0 := log_nonpos q0.le (by linarith)
            have : P k (Function.update y i k') u ≤ P k y u := by
              refine exp_le_exp.2 (add_le_add le_rfl ?_)
              exact mul_le_mul_of_nonpos_right (by exact_mod_cast n) l
            linarith
        have up : gen v (P k) y u ≤ (cnt y k : ℝ) * ((m:ℝ) * ((J+1) * K)) := by
          unfold gen
          refine (sum_le_sum fun i _ => each i).trans (le_of_eq ?_)
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          rfl
        have dPk : dP k = (cnt y k : ℝ) * ((m:ℝ) * ((J+2) * K)) := by
          simp only [hdP, hK]; ring
        have Kp : P k y u * pm ≤ K := by
          rw [hK]
          refine mul_le_mul_of_nonneg_left (pr.1.trans ?_) (P0 _ _ _).le
          rw [le_div_iff₀ q0]
          have := mul_nonneg pp.le pp.le
          linarith
        have := mul_le_mul_of_nonneg_left Kp (show (0:ℝ) ≤ (cnt y k : ℝ) * m from
          mul_nonneg (Nat.cast_nonneg _) mr.le)
        rw [dPk]
        linarith
      have LPsum : ∑ k ∈ univ.erase 0, (cnt y k : ℝ) * m * P k y u * pm
          ≤ ∑ k ∈ univ.erase 0, dP k - ∑ k ∈ univ.erase 0, gen v (P k) y u := by
        rw [← sum_sub_distrib]; exact sum_le_sum LP
      have LP0 : 0 ≤ ∑ k ∈ univ.erase 0, (cnt y k : ℝ) * m * P k y u * pm :=
        sum_nonneg fun k _ => mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) mr.le) (P0 _ _ _).le) pm0.le
      have src : (∑ k, (rateD v j y k u)^2)/2
          = (rateD v j y 0 u)^2/2 + ∑ k ∈ univ.erase 0, (rateD v j y k u)^2/2 := by
        rw [← add_sum_erase univ (fun k => (rateD v j y k u)^2) (Finset.mem_univ 0), add_div, sum_div]
      have eerg : e = rateD v j y 0 u * (X y u - X (Function.update y j 0) u)^2
          + ∑ k ∈ univ.erase 0, rateD v j y k u * (X y u - X (Function.update y j k) u)^2 := by
        rw [he, ← add_sum_erase univ _ (Finset.mem_univ (0 : Fin (m+1)))]
        congr 1
        · ring
        · exact sum_congr rfl fun k _ => by ring
      have Ec : ((univ.erase (0 : Fin (m+1))).card : ℝ) = m := by
        rw [card_erase_of_mem (Finset.mem_univ _), card_univ, Fintype.card_fin]; simp
      -- it is enough that the following is positive
      have goal : 0 < (m:ℝ)/30 + C * e - (A+1) * rateD v j y 0 u - (∑ k, (rateD v j y k u)^2)/2
          + (A+2) * (∑ k ∈ univ.erase 0, dP k - ∑ k ∈ univ.erase 0, gen v (P k) y u) := by
        rcases le_or_gt (G y u) (1/16) with small | large
        · have m1 : ∀ k ∈ univ.erase (0 : Fin (m+1)),
              -(1/32) ≤ C * (rateD v j y k u * (X y u - X (Function.update y j k) u)^2)
                - (rateD v j y k u)^2/2 := by
            intro k _
            refine target_move (J := J) (rate_nonneg _ _ _ _) J0 C0 ?_ ?_
            · have := mul_le_mul_of_nonneg_left (show 1 ≤ A+2 by linarith)
                (show 0 ≤ 16 * J^2 by positivity)
              rw [hC]; linarith
            · refine (fact5a D hv hX hG y k uI).trans (max_le_max ?_ le_rfl)
              rw [← hJ]; linarith
          have m2 := return_move (A := A) (J := J) (Δ := X y u - X (Function.update y j 0) u)
            (rate_nonneg j y 0 u) J0 A2
            (by
              refine (fact5b D hv hX hG y uI (mt1 u uI)).trans (max_le_max ?_ le_rfl)
              rw [← hJ]; linarith)
          rw [← hC] at m2
          have s1 := sum_le_sum m1
          rw [sum_const, nsmul_eq_mul, Ec, sum_sub_distrib, ← mul_sum] at s1
          have s2 := mul_nonneg (show 0 ≤ A+2 by linarith) (LP0.trans LPsum)
          rw [src, eerg, mul_add]
          linarith
        · have cw : C * W y u ≤ 9/1000 := by
            have f := fact6 D hv T0 hX hW y uI
            have W0 := W_nonneg hW y uI
            have h4 : dp * N * W y u ≤ 1/4 := (mul_le_mul_of_nonneg_right (many (y j) yj).le W0).trans f
            have h5 := mul_le_mul_of_nonneg_left h4 C0
            have h6 := mul_le_mul_of_nonneg_right h1 W0
            have dN : 0 < dp * N := mul_pos dp0 N0
            refine le_of_mul_le_mul_right ?_ dN
            nlinarith
          have SP : 9/1000 ≤ (A+2) * ∑ k ∈ univ.erase 0, P k y u := by
            have := mt1 u uI
            linarith
          have lower : dp * N * m * pm * (9/1000)
              ≤ (A+2) * ∑ k ∈ univ.erase 0, (cnt y k : ℝ) * m * P k y u * pm := by
            have each : ∀ k ∈ univ.erase (0 : Fin (m+1)), dp * N * m * pm * P k y u
                ≤ (cnt y k : ℝ) * m * P k y u * pm := by
              intro k hk
              have := mul_le_mul_of_nonneg_right (many k (ne_of_mem_erase hk)).le
                (show 0 ≤ (m:ℝ) * P k y u * pm from mul_nonneg (mul_nonneg mr.le (P0 _ _ _).le) pm0.le)
              linarith
            have s := mul_le_mul_of_nonneg_left (sum_le_sum each) (show 0 ≤ A+2 by linarith)
            rw [← mul_sum] at s
            have t := mul_le_mul_of_nonneg_left SP
              (show 0 ≤ dp * N * m * pm from mul_nonneg (mul_nonneg (mul_nonneg dp0.le N0.le) mr.le) pm0.le)
            nlinarith
          have big2 : (m:ℝ) * ((J+1)^2/2 + (J+1)*(A+1)) < dp * N * m * pm * (9/1000) := by
            have q : (J+1)^2/2 + (J+1)*(A+1) < dp * N * pm * (9/1000) := by
              have a0 : 0 ≤ dp * pm * N := mul_nonneg (mul_nonneg dp0.le pm0.le) N0.le
              nlinarith
            have := mul_lt_mul_of_pos_left q mr
            linarith
          have r0 := fact1 D hv y yj 0 uI
          rw [← hJ] at r0
          have src2 : (∑ k, (rateD v j y k u)^2)/2 ≤ m * ((J+1)^2/2) := by
            rw [sum_div, ← add_sum_erase univ (fun k => (rateD v j y k u)^2/2) (Finset.mem_univ (y j))]
            have z : rateD v j y (y j) u = 0 := by
              unfold rateD; rw [Function.update_eq_self, sub_self, max_self]
            have cy : ((univ.erase (y j)).card : ℝ) = m := by
              rw [card_erase_of_mem (Finset.mem_univ _), card_univ, Fintype.card_fin]; simp
            have le : ∑ k ∈ univ.erase (y j), (rateD v j y k u)^2/2 ≤ ∑ k ∈ univ.erase (y j), (J+1)^2/2 :=
              sum_le_sum fun k _ => div_le_div_of_nonneg_right
                (pow_le_pow_left₀ (rate_nonneg _ _ _ _) (fact1 D hv y yj k uI) 2) two_pos.le
            rw [sum_const, nsmul_eq_mul, cy] at le
            rw [z]
            linarith
          have ret : (A+1) * rateD v j y 0 u ≤ m * ((J+1)*(A+1)) := by
            have m1 : (1:ℝ) ≤ m := by exact_mod_cast m0
            have a := mul_le_mul_of_nonneg_left r0 (show 0 ≤ A+1 by linarith)
            have b := mul_le_mul_of_nonneg_right m1
              (show 0 ≤ (J+1)*(A+1) from mul_nonneg (by linarith) (by linarith))
            linarith
          have ce : 0 ≤ C * e := mul_nonneg C0 (sum_nonneg fun k _ =>
            mul_nonneg (rate_nonneg _ _ _ _) (sq_nonneg _))
          have s3 := mul_le_mul_of_nonneg_left LPsum (show 0 ≤ A+2 by linarith)
          have m30 : 0 ≤ (m:ℝ)/30 := by positivity
          linarith
      have := gGB
      rw [split] at this
      linarith
  -- conclusion
  have l := low x t ht
  have Bx : B x t = 1/100 + (m*t)/30 + C * W x t + (A+2) * ∑ k ∈ univ.erase 0, P k x t := by
    simp only [hB, hbase, if_neg xj, zero_add]
  have cw : C * W x t ≤ 9/1000 := by
    have f := fact6 D hv T0 hX hW x ht
    have W0 := W_nonneg hW x ht
    have ya := counts (x j) xj
    have h4 : dp * N * W x t ≤ 1/4 :=
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right dpd N0.le).trans ya) W0).trans f
    have h5 := mul_le_mul_of_nonneg_left h4 C0
    have h6 := mul_le_mul_of_nonneg_right h1 W0
    have dN : 0 < dp * N := mul_pos dp0 N0
    refine le_of_mul_le_mul_right ?_ dN
    nlinarith
  have PS : (A+2) * ∑ k ∈ univ.erase 0, P k x t ≤ 9/1000 := by
    have pr := prange t ht
    have q0 : 0 < 1 - p t := by linarith [pr.2]
    have each : ∀ k ∈ univ.erase (0 : Fin (m+1)), P k x t ≤ exp (-(c * N)) := by
      intro k hk
      refine exp_le_exp.2 ?_
      have l1 : log (1 - p t) ≤ -pm := (log_le_sub_one_of_pos q0).trans (by linarith [pr.1])
      have a := mul_le_mul_of_nonneg_left l1 (Nat.cast_nonneg (cnt x k) : (0:ℝ) ≤ cnt x k)
      have b := mul_le_mul_of_nonneg_right (counts k (ne_of_mem_erase hk)) pm0.le
      have e : -(c * N) = dp * N * log 2 - δ * N * pm := by rw [hc, hdp]; ring
      rw [e]
      linarith
    have s := sum_le_sum each
    have Ec : ((univ.erase (0 : Fin (m+1))).card : ℝ) = m := by
      rw [card_erase_of_mem (Finset.mem_univ _), card_univ, Fintype.card_fin]; simp
    rw [sum_const, nsmul_eq_mul, Ec] at s
    have := mul_le_mul_of_nonneg_left s (show 0 ≤ A+2 by linarith)
    linarith
  have := mt1 t ht
  linarith

end OPEN

#print axioms OPEN.lemmaT
