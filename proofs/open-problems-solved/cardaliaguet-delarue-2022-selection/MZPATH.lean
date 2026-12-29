/- MZPATH.lean: the paths (PROOF.md section 9). `Fwd` is the structure of COUNT.lean, word for word: the
forward equations of the pure death chain on {0, ..., K}. Main statements: `theorem2`, `paths_step`,
`paths_smooth` (the mass on k >= 0.3 k0 is at most exp(-k0/170) on elapsed time [1/2,1]) and `fwd_exists`. -/
import MZ

set_option linter.all false
set_option maxHeartbeats 800000

namespace MZ

open Set Real Finset

/-- forward equations of the chain with rate r k at level k, started at K0 -/
structure Fwd (K K0 : ℕ) (r L : ℕ → ℝ → ℝ) (S : ℝ) : Prop where
  eq : ∀ k ≤ K, ∀ s ∈ Icc 0 S,
    HasDerivWithinAt (L k) (-(r k s) * L k s + r (k+1) s * L (k+1) s) (Icc 0 S) s
  top : ∀ k, K < k → ∀ s, L k s = 0
  init : ∀ k ≤ K, L k 0 = if k = K0 then 1 else 0

variable {K K0 : ℕ} {r L : ℕ → ℝ → ℝ} {S : ℝ}

/-- nonnegativity, for every solution -/
lemma fwd_nonneg (h : Fwd K K0 r L S) (rc : ∀ k ≤ K, ContinuousOn (r k) (Icc 0 S))
    (rn : ∀ k ≤ K, ∀ s ∈ Icc 0 S, 0 ≤ r k s) (k : ℕ) : ∀ s ∈ Icc 0 S, 0 ≤ L k s := by
  have main : ∀ d k, K < k + d → ∀ s ∈ Icc 0 S, 0 ≤ L k s := by
    intro d
    induction d with
    | zero => intro k hk s _; rw [h.top k (by omega)]
    | succ d ih =>
      intro k hk s hs
      by_cases kK : K < k
      · rw [h.top k kK]
      have kK : k ≤ K := by omega
      refine nonneg_of (h.eq k kK) (by rw [h.init k kK]; split <;> norm_num) (rc k kK) (fun u hu _ => ?_) s hs
      have : 0 ≤ r (k+1) u * L (k+1) u := by
        by_cases c : K < k+1
        · rw [h.top (k+1) c, mul_zero]
        · exact mul_nonneg (rn _ (by omega) u hu) (ih (k+1) (by omega) u hu)
      linarith
  exact main (K+1) k (by omega)

/-- the generator identity: d/ds of sum L_k H_k = sum L_k (dH_k + r_k (H_{k-1} - H_k)) -/
lemma fwd_deriv (h : Fwd K K0 r L S) (r0 : ∀ s ∈ Icc 0 S, r 0 s = 0) (H H' : ℕ → ℝ → ℝ) {s : ℝ}
    (hs : s ∈ Icc 0 S) (hH : ∀ k, HasDerivWithinAt (H k) (H' k s) (Icc 0 S) s) :
    HasDerivWithinAt (fun s => ∑ k ∈ range (K+1), L k s * H k s)
      (∑ k ∈ range (K+1), L k s * (H' k s + r k s * (H (k-1) s - H k s))) (Icc 0 S) s := by
  have d := HasDerivWithinAt.fun_sum (u := range (K+1)) (A := fun k s => L k s * H k s)
    (A' := fun k => (-(r k s) * L k s + r (k+1) s * L (k+1) s) * H k s + L k s * H' k s)
    (s := Icc 0 S) (x := s)
    (fun k hk => (h.eq k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) s hs).mul (hH k))
  refine d.congr_deriv ?_
  have tel := sum_range_sub (fun k => r k s * L k s * H (k-1) s) (K+1)
  have z : r (K+1) s * L (K+1) s * H (K+1-1) s - r 0 s * L 0 s * H (0-1) s = 0 := by
    rw [r0 s hs, h.top (K+1) (by omega)]; ring
  rw [z] at tel
  rw [← sub_eq_zero, ← sum_sub_distrib, ← tel]
  refine sum_congr rfl fun k _ => ?_
  simp only [Nat.add_sub_cancel]
  ring

/-- the chain only falls: the mass at the levels >= c does not increase -/
lemma tail_anti (h : Fwd K K0 r L S) (r0 : ∀ s ∈ Icc 0 S, r 0 s = 0)
    (rc : ∀ k ≤ K, ContinuousOn (r k) (Icc 0 S)) (rn : ∀ k ≤ K, ∀ s ∈ Icc 0 S, 0 ≤ r k s)
    (P : ℕ → Prop) [DecidablePred P] (up : ∀ k, P k → P (k+1))
    {a b : ℝ} (ha : a ∈ Icc 0 S) (hb : b ∈ Icc 0 S) (ab : a ≤ b) :
    ∑ k ∈ range (K+1), (if P k then L k b else 0) ≤ ∑ k ∈ range (K+1), (if P k then L k a else 0) := by
  set H : ℕ → ℝ := fun k => if P k then 1 else 0 with hH
  have e : ∀ s, ∑ k ∈ range (K+1), (if P k then L k s else 0) = ∑ k ∈ range (K+1), L k s * H k := fun s =>
    sum_congr rfl fun k _ => by simp only [hH]; split <;> simp
  rw [e, e]
  have d := fun s (hs : s ∈ Icc 0 S) => fwd_deriv h r0 (fun k _ => H k) (fun _ _ => 0) hs
    (fun k => hasDerivWithinAt_const s (Icc 0 S) (H k))
  have := ge_init (S := S) (y := fun s => -∑ k ∈ range (K+1), L k s * H k) (fun s hs => (d s hs).neg)
    (fun s hs => by
      rw [neg_nonneg]
      refine sum_nonpos fun k hk => ?_
      have kK := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have m : H (k-1) ≤ H k := by
        rcases Nat.eq_zero_or_pos k with c | c
        · rw [c]
        simp only [hH]
        by_cases q : P (k-1)
        · have := up _ q
          rw [show k-1+1 = k by omega] at this
          rw [if_pos q, if_pos this]
        · rw [if_neg q]; split <;> norm_num
      have := mul_nonpos_of_nonneg_of_nonpos (rn k kK s hs) (sub_nonpos.2 m)
      exact mul_nonpos_of_nonneg_of_nonpos (fwd_nonneg h rc rn k s hs) (by linarith)) a ha b hb ab
  linarith

/-- the two numbers: (5/4)^(-0.3) (1 + p/4) <= exp(-1/170) for p <= 0.2512 -/
lemma numbers (k0 : ℕ) : (1.0628:ℝ)^k0 ≤ exp (-((k0:ℝ)/170)) * (5/4 : ℝ) ^ ((3/10 : ℝ) * k0) := by
  have a : exp (0.2231:ℝ) ≤ 5/4 := by
    refine (Real.exp_bound' (x := 0.2231) (by norm_num) (by norm_num) (n := 5) (by norm_num)).trans ?_
    norm_num [sum_range_succ, Nat.factorial]
  have b : (1.0628:ℝ) ≤ exp 0.061 := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (x := 0.061) (by norm_num) 4)
    norm_num [sum_range_succ, Nat.factorial]
  have c : 0.2231 ≤ log (5/4) := (Real.le_log_iff_exp_le (by norm_num)).2 a
  refine (pow_le_pow_left₀ (by norm_num) b k0).trans ?_
  rw [← exp_nat_mul, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 5/4), ← exp_add]
  refine exp_le_exp.2 ?_
  have k : (0:ℝ) ≤ k0 := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_right c (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/10) k)
  nlinarith

/-- **Theorem 2** for the chain: if the rates are k lam_{k-1}(1-s) with lam >= 0 and lam >= Z(., 999) on
[1/2,1], then from k0 the mass on k >= 0.3 k0 is at most exp(-k0/170) at every elapsed time in [1/2,1]. -/
theorem theorem2 {M : ℕ} {lam : ℕ → ℝ → ℝ} (lc : ∀ n ≤ M, ContinuousOn (lam n) (Icc 0 1))
    (ln : ∀ n ≤ M, ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ lam n s)
    (lv : ∀ n ≤ M, ∀ s ∈ Icc (1/2:ℝ) 1, Z s 999 ≤ lam n s)
    {K k0 : ℕ} (KM : K ≤ M+1) (kK : k0 ≤ K) {r L : ℕ → ℝ → ℝ} (h : Fwd K k0 r L 1)
    (hr : ∀ k ≤ K, ∀ s ∈ Icc (0:ℝ) 1, r k s = k * lam (k-1) (1-s)) :
    ∀ τ ∈ Icc (1/2:ℝ) 1,
      ∑ k ∈ range (K+1), (if 0.3 * (k0:ℝ) ≤ k then L k τ else 0) ≤ exp (-((k0:ℝ)/170)) := by
  intro τ hτ
  have flip : MapsTo (fun s : ℝ => 1-s) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨by have := hs.2; linarith, by have := hs.1; linarith⟩
  have nM : ∀ k ≤ K, k - 1 ≤ M := fun k hk => by omega
  have r0 : ∀ s ∈ Icc (0:ℝ) 1, r 0 s = 0 := fun s hs => by rw [hr 0 (Nat.zero_le _) s hs]; simp
  have rc : ∀ k ≤ K, ContinuousOn (r k) (Icc 0 1) := fun k hk =>
    (continuousOn_const.mul ((lc _ (nM k hk)).comp (continuous_const.sub continuous_id).continuousOn flip)).congr
      fun s hs => hr k hk s hs
  have rn : ∀ k ≤ K, ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ r k s := fun k hk s hs => by
    rw [hr k hk s hs]
    exact mul_nonneg (Nat.cast_nonneg _) (ln _ (nM k hk) _ (flip hs))
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hm : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have tm : τ ∈ Icc (0:ℝ) 1 := ⟨by have := hτ.1; linarith, hτ.2⟩
  refine (tail_anti h r0 rc rn (fun k => 0.3 * (k0:ℝ) ≤ k)
    (fun k hk => hk.trans (by exact_mod_cast Nat.le_succ k)) hm tm hτ.1).trans ?_
  -- the test function
  set w : ℝ → ℝ := fun t => 1 + 999*(1-t)/2 with hw
  set q : ℝ → ℝ := fun t => ((1 + 999/4) / w t)^2 with hq
  set H : ℕ → ℝ → ℝ := fun k t => (1 + q t/4)^k with hH
  set H' : ℕ → ℝ → ℝ := fun k t => (k:ℝ) * (1 + q t/4)^(k-1) * (Z (1-t) 999 * q t/4) with hH'
  have sub : Icc (0:ℝ) (1/2) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by norm_num)
  have wp : ∀ t ∈ Icc (0:ℝ) (1/2), 0 < w t := fun t ht => by
    have := ht.2
    simp only [hw]; linarith
  have Hd : ∀ t ∈ Icc (0:ℝ) (1/2), ∀ k, HasDerivAt (H k) (H' k t) t := by
    intro t ht k
    have w0 := (wp t ht).ne'
    have dw : HasDerivAt w (999 * (-1) / 2) t := by
      exact ((((hasDerivAt_id t).const_sub 1).const_mul 999).div_const 2).const_add 1
    have dq : HasDerivAt q (Z (1-t) 999 * q t) t := by
      refine (((hasDerivAt_const t (1 + 999/4 : ℝ)).div dw w0).pow 2).congr_deriv ?_
      have e : 1 + 999*(1-t)/2 = w t := rfl
      simp only [Z, hq, e, Pi.div_apply]
      generalize w t = x at w0 ⊢
      rw [show (2-1 : ℕ) = 1 from rfl, pow_one]
      push_cast
      field_simp
      ring
    refine (((dq.div_const 4).const_add 1).pow k).congr_deriv ?_
    simp only [hH']
  have h' : Fwd K k0 r L (1/2) := by
    refine ⟨fun k hk s hs => (h.eq k hk s (sub hs)).mono sub, h.top, h.init⟩
  have d := fun t (ht : t ∈ Icc (0:ℝ) (1/2)) => fwd_deriv h' (fun s hs => r0 s (sub hs)) H H' ht
    (fun k => (Hd t ht k).hasDerivWithinAt)
  have mono := ge_init (S := 1/2) (y := fun t => -∑ k ∈ range (K+1), L k t * H k t) (fun t ht => (d t ht).neg)
    (fun t ht => by
      rw [neg_nonneg]
      refine sum_nonpos fun k hk => ?_
      have kk := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      refine mul_nonpos_of_nonneg_of_nonpos (fwd_nonneg h rc rn k t (sub ht)) ?_
      rcases Nat.eq_zero_or_pos k with c | c
      · simp [hH', c, r0 t (sub ht)]
      have q0 : 0 ≤ q t := sq_nonneg _
      have step : H k t = H (k-1) t * (1 + q t/4) := by
        simp only [hH]
        rw [← pow_succ, show k-1+1 = k by omega]
      have lb : Z (1-t) 999 ≤ lam (k-1) (1-t) :=
        lv _ (nM k kk) _ ⟨by have := ht.2; linarith, by have := ht.1; linarith⟩
      have e : H' k t + r k t * (H (k-1) t - H k t)
          = (k:ℝ) * H (k-1) t * q t/4 * (Z (1-t) 999 - lam (k-1) (1-t)) := by
        rw [step, hr k kk t (sub ht)]
        simp only [hH', hH]
        ring
      rw [e]
      refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) q0)
        (by norm_num)) (sub_nonpos.2 lb)
      exact pow_nonneg (by linarith) _)
    0 ⟨le_rfl, by norm_num⟩ (1/2) ⟨by norm_num, le_rfl⟩ (by norm_num)
  have at0 : ∑ k ∈ range (K+1), L k 0 * H k 0 = (1 + q 0/4)^k0 := by
    have : ∀ k ∈ range (K+1), L k 0 * H k 0 = if k = k0 then H k 0 else 0 := fun k hk => by
      rw [h.init k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]; split <;> simp
    rw [sum_congr rfl this, sum_ite_eq' (range (K+1)) k0, if_pos (Finset.mem_range.2 (by omega))]
  have q12 : q (1/2) = 1 := by
    have : w (1/2) = 1 + 999/4 := by simp only [hw]; norm_num
    simp only [hq, this]; norm_num
  have q00 : q 0 ≤ 0.2512 := by
    have : w 0 = 1 + 999/2 := by simp only [hw]; norm_num
    simp only [hq, this]; norm_num
  have E : ∑ k ∈ range (K+1), L k (1/2) * (5/4 : ℝ)^k ≤ (1.0628:ℝ)^k0 := by
    have e : ∀ k, H k (1/2) = (5/4 : ℝ)^k := fun k => by simp only [hH, q12]; norm_num
    have le : ∑ k ∈ range (K+1), L k (1/2) * H k (1/2) ≤ ∑ k ∈ range (K+1), L k 0 * H k 0 := by linarith
    simp only [e] at le
    rw [at0] at le
    refine le.trans (pow_le_pow_left₀ ?_ ?_ k0)
    · have : 0 ≤ q 0 := sq_nonneg _
      linarith
    · have : q 0/4 ≤ 0.2512/4 := by linarith
      refine le_trans (add_le_add le_rfl this) (by norm_num)
  -- Markov
  set c : ℝ := (5/4 : ℝ) ^ ((3/10 : ℝ) * k0) with hc
  have c0 : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have Mk : (∑ k ∈ range (K+1), (if 0.3 * (k0:ℝ) ≤ k then L k (1/2) else 0)) * c
      ≤ ∑ k ∈ range (K+1), L k (1/2) * (5/4 : ℝ)^k := by
    rw [sum_mul]
    refine sum_le_sum fun k _ => ?_
    have Lk := fwd_nonneg h rc rn k (1/2) hm
    split
    · rename_i hk
      refine mul_le_mul_of_nonneg_left ?_ Lk
      rw [hc, ← Real.rpow_natCast (5/4 : ℝ) k]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      norm_num at hk ⊢
      linarith
    · rw [zero_mul]; exact mul_nonneg Lk (pow_nonneg (by norm_num) _)
  exact le_of_mul_le_mul_right (Mk.trans (E.trans (numbers k0))) c0

/-! ## The two costs -/

/-- **Paths, step cost** -/
theorem paths_step {d M : ℕ} (d2 : 2 ≤ d) (hM : 4 * Astep d ≤ M) {lam p : ℕ → ℝ → ℝ}
    (hs : Sys (1/d) 1 1 (gstep (Astep d)) M lam p) {K k0 : ℕ} (KM : K ≤ M+1) (kK : k0 ≤ K)
    {r L : ℕ → ℝ → ℝ} (h : Fwd K k0 r L 1) (hr : ∀ k ≤ K, ∀ s ∈ Icc (0:ℝ) 1, r k s = k * lam (k-1) (1-s)) :
    ∀ τ ∈ Icc (1/2:ℝ) 1,
      ∑ k ∈ range (K+1), (if 0.3 * (k0:ℝ) ≤ k then L k τ else 0) ≤ exp (-((k0:ℝ)/170)) := by
  have D := data_step (A := Astep d) (beta_d d2).1 (beta_d d2).2 (by linarith [Astep_ge d2])
  exact theorem2 (fun n nM => hs.lam_cont nM) (fun n nM s hs' => hs.lam_nonneg D nM hs')
    (fun n nM s hs' => values_step d2 hM hs n nM s hs') KM kK h hr

/-- **Paths, smooth cost** -/
theorem paths_smooth {d M : ℕ} (d2 : 2 ≤ d) (hM : 8 * Asm d ≤ M) {lam p : ℕ → ℝ → ℝ}
    (hs : Sys (1/d) 1 1 (gsm (Asm d)) M lam p) {K k0 : ℕ} (KM : K ≤ M+1) (kK : k0 ≤ K)
    {r L : ℕ → ℝ → ℝ} (h : Fwd K k0 r L 1) (hr : ∀ k ≤ K, ∀ s ∈ Icc (0:ℝ) 1, r k s = k * lam (k-1) (1-s)) :
    ∀ τ ∈ Icc (1/2:ℝ) 1,
      ∑ k ∈ range (K+1), (if 0.3 * (k0:ℝ) ≤ k then L k τ else 0) ≤ exp (-((k0:ℝ)/170)) := by
  have D := data_sm (A := Asm d) (beta_d d2).1 (beta_d d2).2 (by linarith [Asm_ge d2])
  exact theorem2 (fun n nM => hs.lam_cont nM) (fun n nM s hs' => hs.lam_nonneg D nM hs')
    (fun n nM s hs' => values_smooth d2 hM hs n nM s hs') KM kK h hr

/-! ## The chain exists, so the statements are not vacuous -/

/-- the solution, built from the top level K downwards (j = K - k) -/
noncomputable def topdown (K K0 : ℕ) (r : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => lsol (r K) (fun _ => 0) (if K = K0 then 1 else 0)
  | j+1 => lsol (r (K-(j+1))) (fun t => r (K-j) t * topdown K K0 r j t) (if K-(j+1) = K0 then 1 else 0)

theorem fwd_exists (K K0 : ℕ) (r : ℕ → ℝ → ℝ) (rc : ∀ k, Continuous (r k)) (S : ℝ) :
    ∃ L, Fwd K K0 r L S := by
  have tc : ∀ j, Continuous (topdown K K0 r j) := by
    intro j
    induction j with
    | zero => exact continuous_iff_continuousAt.2 fun t => (lsol_der (rc _) continuous_const _ t).continuousAt
    | succ j ih => exact continuous_iff_continuousAt.2 fun t => (lsol_der (rc _) ((rc _).mul ih) _ t).continuousAt
  refine ⟨fun k => if k ≤ K then topdown K K0 r (K-k) else fun _ => 0, fun k hk s _ => ?_,
    fun k hk s => ?_, fun k hk => ?_⟩
  · simp only [if_pos hk]
    rcases hk.eq_or_lt with c | c
    · have n : ¬ k+1 ≤ K := by omega
      rw [if_neg n, c, Nat.sub_self]
      refine (lsol_der (rc K) continuous_const _ s).hasDerivWithinAt.congr_deriv ?_
      simp only [topdown]; ring
    · have s1 : k+1 ≤ K := c
      obtain ⟨j, hj⟩ : ∃ j, K - k = j+1 := ⟨K-k-1, by omega⟩
      have a : K - (j+1) = k := by omega
      have b : K - j = k+1 := by omega
      have b' : K - (k+1) = j := by omega
      rw [if_pos s1, hj, b']
      refine (lsol_der (rc (K-(j+1))) ((rc (K-j)).mul (tc j)) _ s).hasDerivWithinAt.congr_deriv ?_
      simp only [topdown, a, b]
      have pm : (r (k+1) * topdown K K0 r j) = fun t => r (k+1) t * topdown K K0 r j t := rfl
      have e1 : 1 + k = k + 1 := add_comm _ _
      simp only [e1, pm, Pi.mul_apply]
      ring
  · have : ¬ k ≤ K := by omega
    simp only [if_neg this]
  · simp only [if_pos hk]
    rcases Nat.eq_zero_or_pos (K-k) with c | c
    · have : k = K := by omega
      rw [c, this]; simp only [topdown, lsol_zero]
    · obtain ⟨j, hj⟩ : ∃ j, K - k = j+1 := ⟨K-k-1, by omega⟩
      have a : K - (j+1) = k := by omega
      rw [hj]; simp only [topdown, lsol_zero, a]

/-- the rates of the game can be taken continuous everywhere -/
theorem paths_exists {M : ℕ} {lam : ℕ → ℝ → ℝ} (lc : ∀ n ≤ M, ContinuousOn (lam n) (Icc 0 1))
    {K k0 : ℕ} (KM : K ≤ M+1) :
    ∃ r L : ℕ → ℝ → ℝ, Fwd K k0 r L 1 ∧ ∀ k ≤ K, ∀ s ∈ Icc (0:ℝ) 1, r k s = k * lam (k-1) (1-s) := by
  set r : ℕ → ℝ → ℝ := fun k s => if k ≤ K then (k:ℝ) * ext 1 (lam (k-1)) (1-s) else 0 with hr
  have rc : ∀ k, Continuous (r k) := fun k => by
    simp only [hr]
    split
    · exact continuous_const.mul ((ext_cont zero_le_one (lc _ (by omega))).comp (continuous_const.sub continuous_id))
    · exact continuous_const
  obtain ⟨L, hL⟩ := fwd_exists K k0 r rc 1
  refine ⟨r, L, hL, fun k hk s hs => ?_⟩
  have m : 1-s ∈ Icc (0:ℝ) 1 := ⟨by have := hs.2; linarith, by have := hs.1; linarith⟩
  simp only [hr, if_pos hk]
  rw [ext_eq _ m]

end MZ

#print axioms MZ.theorem2
#print axioms MZ.paths_step
#print axioms MZ.paths_smooth
#print axioms MZ.paths_exists
