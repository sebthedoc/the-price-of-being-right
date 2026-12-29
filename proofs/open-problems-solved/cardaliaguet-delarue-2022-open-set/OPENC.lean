/- OPENC.lean: section O6 of the proof: the game part of Theorem O, (a) (Nash system), (b), (c).
Lemma T enters as the hypothesis `LemmaT m A` (proved in OPENT.lean; the join is OPENJOIN.lean). -/
import OPENB
import COUNT

set_option linter.all false
set_option maxHeartbeats 800000

namespace OPEN

open Set Real Finset Filter Exit
open scoped Topology NNReal

variable {m M : ℕ} {A : ℝ} {g : ℝ → ℝ} {F : Fin (m+1) → (Fin (m+1) → ℕ) → ℝ}
  {v : Fin (M+1) → Cfg m M → ℝ → ℝ} {X : Cfg m M → ℝ → ℝ}

/-- the statement of Lemma T, for all large M at once -/
def LemmaT (m : ℕ) (A : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ M : ℕ in atTop, ∀ (g : ℝ → ℝ) (F : Fin (m+1) → (Fin (m+1) → ℕ) → ℝ),
    Data m M A g F → ∀ v : Fin (M+1) → Cfg m M → ℝ → ℝ, NashSysG (tc F) (1/m) v →
    ∀ X : Cfg m M → ℝ → ℝ, IsX A g v (1/m) X → SmallG g v δ

/-! ## A base cost exists -/

noncomputable def gex (A y : ℝ) : ℝ := max 1 (min A (A - (A-1)*(4*A)*(y - 1/(4*A))))

lemma gex_base (A2 : 2 ≤ A) : Base A (gex A) := by
  have A0 : 0 < A := by linarith
  have sl : 0 ≤ (A-1)*(4*A) := mul_nonneg (by linarith) (by linarith)
  have mono : ∀ x y : ℝ, x ≤ y → A - (A-1)*(4*A)*(y - 1/(4*A)) ≤ A - (A-1)*(4*A)*(x - 1/(4*A)) :=
    fun x y xy => sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_right xy _) sl) _
  refine ⟨fun x _ y _ xy => max_le_max le_rfl (min_le_min le_rfl (mono x y xy)), fun y hy => ?_, fun y hy => ?_,
    fun x _ y _ => ?_⟩
  · have h1 := mono y (1/(4*A)) hy.2
    rw [sub_self, mul_zero, sub_zero] at h1
    unfold gex
    rw [min_eq_left h1, max_eq_right (by linarith)]
  · have h1 := mono (1/(2*A)) y hy.1
    have e : A - (A-1)*(4*A)*(1/(2*A) - 1/(4*A)) = 1 := by field_simp; ring
    rw [e] at h1
    unfold gex
    rw [max_eq_left ((min_le_right _ _).trans h1)]
  · have h1 := abs_max_sub_max_le_max (1:ℝ) (min A (A - (A-1)*(4*A)*(x - 1/(4*A)))) 1
      (min A (A - (A-1)*(4*A)*(y - 1/(4*A))))
    have h2 := abs_min_sub_min_le_max A (A - (A-1)*(4*A)*(x - 1/(4*A))) A (A - (A-1)*(4*A)*(y - 1/(4*A)))
    rw [sub_self, abs_zero] at h1 h2
    rw [max_eq_right (abs_nonneg (min A (A - (A-1)*(4*A)*(x - 1/(4*A)))
      - min A (A - (A-1)*(4*A)*(y - 1/(4*A)))))] at h1
    rw [max_eq_right (abs_nonneg ((A - (A-1)*(4*A)*(x - 1/(4*A))) - (A - (A-1)*(4*A)*(y - 1/(4*A)))))] at h2
    refine (h1.trans h2).trans ?_
    have e : (A - (A-1)*(4*A)*(x - 1/(4*A))) - (A - (A-1)*(4*A)*(y - 1/(4*A))) = (A-1)*(4*A)*(y - x) := by ring
    rw [e, abs_mul, abs_of_nonneg sl, abs_sub_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    nlinarith

/-! ## Sizes -/

lemma logJ (m0 : 0 < m) (hA : exp (300 * ((m:ℝ)+1)) ≤ A) : 297 * ((m:ℝ)+1) ≤ log (Jc m A / 12) := by
  have A1 := A_big hA
  have d2 : (2:ℝ) ≤ (m:ℝ)+1 := by
    have : (1:ℝ) ≤ m := by exact_mod_cast m0
    linarith
  have A0 : 0 < A := by linarith
  set d : ℝ := (m:ℝ)+1 with hd
  have d0 : 0 < d := by linarith
  have e : Jc m A / 12 = (A-1)/(12*d) := by unfold Jc; rw [← hd, div_div, mul_comm]
  rw [e, log_div (by linarith) (by positivity), log_mul (by norm_num) d0.ne']
  have l1 : 300 * d ≤ log A := (le_log_iff_exp_le A0).2 hA
  have l2 : log A - log 2 ≤ log (A-1) := by
    rw [← log_div A0.ne' two_ne_zero]
    exact log_le_log (by linarith) (by linarith)
  have l3 : log 2 ≤ 1 := by
    have := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  have l4 : log 12 ≤ 3 := by
    rw [log_le_iff_le_exp (by norm_num)]
    have h1 : (2.7:ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
    have h2 := pow_le_pow_left₀ (by norm_num) h1 3
    rw [← Real.exp_nat_mul] at h2
    norm_num at h2
    linarith
  have l5 := log_le_sub_one_of_pos d0
  linarith

lemma logz_big (m0 : 0 < m) (hA : exp (300 * ((m:ℝ)+1)) ≤ A) : 1188/10 * ((m:ℝ)+1) ≤ log (z1 m A) := by
  have J12 := J_big hA
  have q : 0 < Jc m A / 12 := by linarith
  have e : (s1 m A) ^ (-(2/5) : ℝ) = (Jc m A / 12) ^ ((2/5) : ℝ) := by
    unfold s1
    rw [rpow_neg (by positivity), ← inv_rpow (by positivity), inv_div]
  have le : (Jc m A / 12) ^ ((2/5) : ℝ) ≤ z1 m A := by unfold z1; rw [e]; linarith
  have := log_le_log (rpow_pos_of_pos q _) le
  rw [log_rpow q] at this
  linarith [logJ m0 hA]

lemma z1_le (m0 : 0 < m) (hA : exp (300 * ((m:ℝ)+1)) ≤ A) : z1 m A ≤ A := by
  have J12 := J_big hA
  have A1 := A_big hA
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast m0
  have q : 1 ≤ Jc m A / 12 := by linarith
  have e : (s1 m A) ^ (-(2/5) : ℝ) = (Jc m A / 12) ^ ((2/5) : ℝ) := by
    unfold s1
    rw [rpow_neg (by positivity), ← inv_rpow (by positivity), inv_div]
  have le := rpow_le_rpow_of_exponent_le q (show ((2/5) : ℝ) ≤ 1 by norm_num)
  rw [rpow_one] at le
  have J1 : Jc m A ≤ A - 1 := div_le_self (by linarith) (by linarith)
  unfold z1
  rw [e]
  linarith

/-- Gb at s = 1 is exponentially small -/
lemma Gb_end (m0 : 0 < m) (hA : exp (300 * ((m:ℝ)+1)) ≤ A) (big : 1600 * A^2 ≤ M) {c : ℕ} (cM : c ≤ M+1) :
    Gb m M A 1 c ≤ exp (-(147/10 * ((m:ℝ)+1) * M / A)) := by
  have A1 := A_big hA
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast m0
  have A0 : 0 < A := by linarith
  set d : ℝ := (m:ℝ)+1 with hd
  have d2 : 2 ≤ d := by linarith
  have M0 : (0:ℝ) < M := by nlinarith
  have th : theta m A 1 = s1 m A := by
    unfold theta
    split
    · rename_i h
      have e : s1 m A = 1 := le_antisymm (s1_le hA) h
      unfold z1
      rw [e, one_rpow]
      ring
    · rw [one_rpow, mul_one]
  have s1p := s1_pos (m := m) hA
  have p1 : (1 + theta m A 1)^c ≤ exp (((M:ℝ)+1) * s1 m A) := by
    rw [th]
    refine (pow_le_pow_left₀ (by linarith) (show 1 + s1 m A ≤ exp (s1 m A) by
      linarith [add_one_le_exp (s1 m A)]) c).trans ?_
    rw [← Real.exp_nat_mul]
    refine exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ s1p.le)
    exact_mod_cast cM
  unfold Gb
  rw [pow_n0 hA]
  refine (div_le_div_of_nonneg_right p1 (exp_pos _).le).trans ?_
  rw [← exp_sub]
  refine exp_le_exp.2 ?_
  -- L >= 29.4 d M / A
  have n0low : 99/100 * ((M:ℝ)/(4*A)) ≤ (n0 M A : ℝ) := by
    have f := Nat.lt_floor_add_one ((M:ℝ)/(4*A))
    have h400 : 100 ≤ (M:ℝ)/(4*A) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    unfold n0
    linarith
  have Llow : 294/10 * (d*M/A) ≤ Lx m M A := by
    have lz := logz_big m0 hA
    rw [← hd] at lz
    have h1 := mul_le_mul n0low lz (by positivity) (Nat.cast_nonneg _)
    unfold Lx
    refine le_trans ?_ h1
    have e : 99/100 * ((M:ℝ)/(4*A)) * (1188/10 * d) = 29403/1000 * (d*M/A) := by ring
    rw [e]
    have : 0 ≤ d*M/A := by positivity
    linarith
  have s1M : ((M:ℝ)+1) * s1 m A ≤ 121/10 * (d*M/A) := by
    have e : s1 m A = 12*d/(A-1) := by
      unfold s1 Jc
      rw [← hd, div_div_eq_mul_div]
    have M240 : 240 ≤ (M:ℝ) := by nlinarith
    have key : ((M:ℝ)+1) * 12 / (A-1) ≤ 121/10 * M / A := by
      rw [div_le_div_iff₀ (by linarith) A0]
      have h1 := mul_le_mul_of_nonneg_right (show A/2 ≤ A - 121 by linarith) M0.le
      have h2 := mul_le_mul_of_nonneg_left M240 (show 0 ≤ A/2 by linarith)
      nlinarith
    have := mul_le_mul_of_nonneg_left key (show 0 ≤ d by linarith)
    rw [e]
    calc ((M:ℝ)+1) * (12*d/(A-1)) = d * (((M:ℝ)+1) * 12 / (A-1)) := by ring
      _ ≤ d * (121/10 * M / A) := this
      _ = 121/10 * (d*M/A) := by ring
  have e : -(147/10 * d * M / A) = -(147/10 * (d*M/A)) := by ring
  have : 0 ≤ d*M/A := by positivity
  rw [e]
  linarith

lemma Pk_end (m0 : 0 < m) (hA : exp (300 * ((m:ℝ)+1)) ≤ A) {n : ℕ} (hn : ((M:ℝ)+1) * log A / A ≤ n) :
    Pk m M A 1 n ≤ exp (-(7/10 * del0 m A * ((M:ℝ)+1))) := by
  have A1 := A_big hA
  have m0' : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have A0 : 0 < A := by linarith
  have pr := pp_range (show (0:ℝ) ≤ 1 by norm_num)
  have q : 1 - pp 1 ≤ exp (-(6/10)) := by
    have h1 : (11:ℝ)/12 ≤ exp (-1/12) := by
      have := add_one_le_exp (-1/12 : ℝ)
      linarith
    have h2 : (98:ℝ)/100 ≤ exp (-(2/100)) := by
      have := add_one_le_exp (-(2/100) : ℝ)
      linarith
    have h3 := pow_le_pow_left₀ (by norm_num) h2 30
    rw [← Real.exp_nat_mul] at h3
    have e : ((30:ℕ):ℝ) * -(2/100) = -(6/10) := by norm_num
    rw [e] at h3
    refine le_trans ?_ h3
    have h4 : (13:ℝ)/24 ≤ (98/100)^30 := by norm_num
    refine le_trans ?_ h4
    unfold pp
    linarith
  have p1 := pow_le_pow_left₀ (show 0 ≤ 1 - pp 1 by linarith [pr.2]) q n
  rw [← Real.exp_nat_mul] at p1
  unfold Pk
  refine (mul_le_mul_of_nonneg_left p1 (exp_pos _).le).trans ?_
  rw [← exp_add]
  refine exp_le_exp.2 ?_
  have L := Lx_le (M := M) hA
  have dp := del0_pos (m := m) hA
  have N0 : (0:ℝ) ≤ (M:ℝ)+1 := by positivity
  have l2 : log 2 ≤ 6932/10000 := by linarith [log_two_lt_d9]
  have n4 : 4 * (del0 m A * ((M:ℝ)+1)) ≤ n := by
    refine le_trans ?_ hn
    have lz : log (z1 m A) ≤ log A := log_le_log (z1_pos hA) (z1_le m0 hA)
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left lz N0) A0.le
    refine le_trans (le_of_eq ?_) this
    unfold del0; field_simp
  have dN : 0 ≤ del0 m A * ((M:ℝ)+1) := mul_nonneg dp.le N0
  have h2 := mul_le_mul_of_nonneg_left l2 dN
  linarith

/-! ## The law of the configuration -/

lemma master_cont (vc : ∀ i x, ContinuousOn (v i x) (Icc 0 (1/m))) (j : Fin (M+1)) (y : Cfg m M)
    (k : Fin (m+1)) : ContinuousOn (fun τ => rateD v j y k (1/m - τ)) (Icc 0 (1/(m:ℝ))) := by
  refine (rate_cont vc j y k).comp (by fun_prop) fun τ hτ => ?_
  exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩

lemma master_ex (vc : ∀ i x, ContinuousOn (v i x) (Icc 0 (1/m))) (p0 : Cfg m M → ℝ) :
    ∃ p : Cfg m M → ℝ → ℝ, (∀ x, p x 0 = p0 x) ∧ COUNT.Master (1/m) v p := by
  have T0 : (0:ℝ) ≤ 1/m := by positivity
  have bd : ∀ j y k, ∃ B : ℝ, ∀ τ ∈ Icc (0:ℝ) (1/m), rateD v j y k (1/m - τ) ≤ B := by
    intro j y k
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (master_cont vc j y k)
    exact ⟨B, fun τ hτ => (le_abs_self _).trans (hB τ hτ)⟩
  choose B hB using bd
  have B0 : ∀ j y k, 0 ≤ B j y k := fun j y k =>
    (rate_nonneg _ _ _ _).trans (hB j y k 0 ⟨le_rfl, T0⟩)
  set e : Cfg m M → Fin (M+1) → Fin (m+1) → Cfg m M → ℝ := fun y j k x =>
    (if Function.update y j k = x then 1 else 0) - (if y = x then 1 else 0) with he
  have e1 : ∀ y j k x, |e y j k x| ≤ 1 := fun y j k x => by
    simp only [he]; split <;> split <;> norm_num
  set G : ℝ → (Cfg m M → ℝ) → (Cfg m M → ℝ) := fun τ p x =>
    ∑ y, ∑ j, ∑ k, rateD v j y k (1/m - τ) * p y * e y j k x with hG
  set K : ℝ := ∑ y : Cfg m M, ∑ j, ∑ k, B j y k with hK
  have K0 : 0 ≤ K := sum_nonneg fun y _ => sum_nonneg fun j _ => sum_nonneg fun k _ => B0 _ _ _
  have lip : ∀ τ ∈ Icc (0:ℝ) (1/m), LipschitzWith K.toNNReal (G τ) := by
    intro τ hτ
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    rw [Real.coe_toNNReal _ K0, dist_eq_norm, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg K0 (norm_nonneg _))).2 fun x => ?_
    have d : (G τ p - G τ q) x = ∑ y, ∑ j, ∑ k, rateD v j y k (1/m - τ) * (p - q) y * e y j k x := by
      simp only [hG, Pi.sub_apply, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
    rw [d, hK, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
    rw [sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (rate_nonneg _ _ _ _), Real.norm_eq_abs (e y j k x)]
    refine le_trans (mul_le_mul (mul_le_mul (hB j y k τ hτ) (norm_le_pi_norm (p - q) y) (norm_nonneg _)
      (B0 _ _ _)) (e1 y j k x) (abs_nonneg _) (mul_nonneg (B0 _ _ _) (norm_nonneg _))) (by rw [mul_one])
  obtain ⟨p, pinit, pd⟩ := ode_global T0 G K.toNNReal 0 lip
    (fun p => continuousOn_pi.2 fun x => by
      show ContinuousOn (fun τ => ∑ y, ∑ j, ∑ k, rateD v j y k (1/m - τ) * p y * e y j k x) (Icc 0 (1/(m:ℝ)))
      have h1 : ∀ y j k, ContinuousOn (fun τ => rateD v j y k (1/m - τ) * p y * e y j k x) (Icc 0 (1/(m:ℝ))) :=
        fun y j k => ((master_cont vc j y k).mul continuousOn_const).mul continuousOn_const
      exact continuousOn_finsetSum _ fun y _ => continuousOn_finsetSum _ fun j _ =>
        continuousOn_finsetSum _ fun k _ => h1 y j k)
    (fun τ _ => by
      have z : G τ 0 = 0 := by funext x; simp [hG]
      rw [z, norm_zero]; simp) p0
  refine ⟨fun x τ => p τ x, fun x => congrFun pinit x, fun x τ hτ => ?_⟩
  exact hasDerivWithinAt_pi.1 (pd τ hτ) x

lemma master_pos (vc : ∀ i x, ContinuousOn (v i x) (Icc 0 (1/m))) (p : Cfg m M → ℝ → ℝ)
    (p0 : ∀ x, 0 ≤ p x 0) (h : COUNT.Master (1/m) v p) : ∀ x, ∀ τ ∈ Icc (0:ℝ) (1/m), 0 ≤ p x τ := by
  intro x τ hτ
  have T0 : (0:ℝ) ≤ 1/m := by positivity
  have bd : ∀ j y k, ∃ B : ℝ, ∀ τ ∈ Icc (0:ℝ) (1/m), rateD v j y k (1/m - τ) ≤ B := by
    intro j y k
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (master_cont vc j y k)
    exact ⟨B, fun τ hτ => (le_abs_self _).trans (hB τ hτ)⟩
  choose B hB using bd
  have B0 : ∀ j y k, 0 ≤ B j y k := fun j y k =>
    (rate_nonneg _ _ _ _).trans (hB j y k 0 ⟨le_rfl, T0⟩)
  set K : ℝ := ∑ y : Cfg m M, ∑ j, ∑ k, B j y k with hK
  have K0 : 0 ≤ K := sum_nonneg fun y _ => sum_nonneg fun j _ => sum_nonneg fun k _ => B0 _ _ _
  by_contra neg
  have neg' : p x τ < 0 := not_le.1 neg
  set κ : ℝ := -(p x τ)/(2 * exp ((K+1)*τ)) with hκ
  have κ0 : 0 < κ := div_pos (by linarith) (by positivity)
  have pos := touch (T := 1/m) (fun x τ => p x τ + κ * exp ((K+1)*τ))
    (fun x => (show ContinuousOn (p x) (Icc 0 (1/(m:ℝ))) from
      fun u hu => (h x u hu).continuousWithinAt).add (by fun_prop))
    (fun x => by
      simp only [mul_zero, exp_zero, mul_one]
      linarith [p0 x])
    (fun u hu x z all => by
      have uI : u ∈ Icc (0:ℝ) (1/m) := Ioc_subset_Icc_self hu
      set E : ℝ := κ * exp ((K+1)*u) with hE
      have E0 : 0 < E := mul_pos κ0 (exp_pos _)
      have dk : HasDerivAt (fun τ => κ * exp ((K+1)*τ)) (E * (K+1)) u := by
        refine ((((hasDerivAt_id u).const_mul (K+1)).exp).const_mul κ).congr_deriv ?_
        rw [hE]; simp only [id]; ring
      have d := (h x u uI).add dk.hasDerivWithinAt
      refine ⟨_, ?_, left hu d⟩
      have px : p x u = -E := by
        have z' : p x u + E = 0 := z
        linarith
      have py : ∀ y, -E ≤ p y u := fun y => by
        have a : 0 ≤ p y u + E := all y
        linarith
      have low : -(E * K) ≤ ∑ y, ∑ j, ∑ k, rateD v j y k (1/m - u) * p y u *
          ((if Function.update y j k = x then 1 else 0) - (if y = x then 1 else 0)) := by
        rw [hK, mul_sum, ← sum_neg_distrib]
        refine sum_le_sum fun y _ => ?_
        rw [mul_sum, ← sum_neg_distrib]
        refine sum_le_sum fun j _ => ?_
        rw [mul_sum, ← sum_neg_distrib]
        refine sum_le_sum fun k _ => ?_
        have r0 := rate_nonneg (v := v) j y k (1/m - u)
        have rB := hB j y k u uI
        have EB : 0 ≤ E * B j y k := mul_nonneg E0.le (B0 _ _ _)
        by_cases yx : y = x
        · rw [if_pos yx, yx, px]
          have : 0 ≤ rateD v j x k (1/m - u) * E := mul_nonneg (rate_nonneg _ _ _ _) E0.le
          split
          · simp only [sub_self, mul_zero]
            rw [← yx]; linarith
          · rw [← yx]; rw [← yx] at this; linarith
        · rw [if_neg yx, sub_zero]
          split
          · rw [mul_one]
            have h1 := mul_le_mul_of_nonneg_left (py y) r0
            have h2 := mul_le_mul_of_nonneg_right rB E0.le
            linarith
          · rw [mul_zero]; linarith
      nlinarith)
    x τ hτ
  have e : κ * exp ((K+1)*τ) = -(p x τ)/2 := by
    have : exp ((K+1)*τ) ≠ 0 := (exp_pos _).ne'
    rw [hκ]; field_simp
  linarith

/-- sum_x p_x(tau) f(x, T - tau) is constant for every solution of the backward equation without source -/
lemma master_dual {f : Cfg m M → ℝ → ℝ} {f0 : Cfg m M → ℝ} (hf0 : Lin v (1/m) (fun _ _ => 0) f0 f)
    (p : Cfg m M → ℝ → ℝ) (h : COUNT.Master (1/m) v p) :
    ∑ x, p x (1/m) * f0 x = ∑ x, p x 0 * f x (1/m) := by
  have T0 : (0:ℝ) ≤ 1/m := by positivity
  have d : ∀ τ ∈ Icc (0:ℝ) (1/m), HasDerivWithinAt (fun τ => ∑ x, p x τ * f x (1/m - τ)) 0 (Icc 0 (1/m)) τ := by
    intro τ hτ
    have mem : (1/(m:ℝ) - τ) ∈ Icc (0:ℝ) (1/m) := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have each : ∀ x, HasDerivWithinAt (fun τ => f x (1/m - τ)) (-(gen v f x (1/m - τ))) (Icc 0 (1/m)) τ := by
      intro x
      have inner : HasDerivWithinAt (fun τ : ℝ => 1/(m:ℝ) - τ) (-1) (Icc 0 (1/m)) τ :=
        ((hasDerivAt_id τ).const_sub _).hasDerivWithinAt
      have := (hf0.eq x _ mem).comp τ inner (fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩)
      refine this.congr_deriv ?_
      rw [add_zero, mul_neg_one]
    have s := HasDerivWithinAt.fun_sum (u := univ) (A := fun x τ => p x τ * f x (1/m - τ))
      (fun x _ => (h x τ hτ).mul (each x))
    refine s.congr_deriv ?_
    rw [sum_add_distrib]
    have du := COUNT.dual (fun y j k => rateD v j y k (1/m - τ)) (fun y => p y τ) (fun x => f x (1/m - τ))
    rw [du]
    simp only [mul_neg, sum_neg_distrib, gen]
    exact add_neg_cancel _
  have m1 := COUNT.mono_of_deriv d (fun _ _ => le_rfl)
  have m2 := COUNT.mono_of_deriv (fun u hu => (d u hu).neg) (fun _ _ => by norm_num)
  have a : (0:ℝ) ∈ Icc (0:ℝ) (1/m) := ⟨le_rfl, T0⟩
  have b : (1/(m:ℝ)) ∈ Icc (0:ℝ) (1/m) := ⟨T0, le_rfl⟩
  have e : ∑ x, p x (1/m) * f x (1/m - 1/m) = ∑ x, p x 0 * f x (1/m - 0) :=
    le_antisymm (neg_le_neg_iff.1 (m2 a b T0)) (m1 a b T0)
  simpa only [sub_self, sub_zero, hf0.init] using e

/-! ## Theorem O, the game part -/

/-- every target holds at least N (ln A)/A players -/
def Spread (A : ℝ) (x : Cfg m M) : Prop := ∀ k, k ≠ 0 → ((M:ℝ)+1) * log A / A ≤ cnt x k

/-- **Theorem O (a)-(c).**  d = m+1 >= 2 states, A >= e^(300 d), N = M+1 players with M large (depending on d and
A only), ANY base cost g as in O1 and ANY terminal cost vector F within 1/200 of F0. -/
theorem theoremO_game (m : ℕ) (m0 : 0 < m) (A : ℝ) (hA : exp (300 * ((m:ℝ)+1)) ≤ A) (LT : LemmaT m A) :
    ∃ M0 : ℕ, ∀ M, M0 ≤ M → ∀ (g : ℝ → ℝ) (F : Fin (m+1) → (Fin (m+1) → ℕ) → ℝ), Base A g →
      (∀ i c, ∑ k, c k = M → |F i c - F0 g M i c| ≤ 1/200) →
      (∃ v : Fin (M+1) → Cfg m M → ℝ → ℝ, NashSysG (tc F) (1/m) v) ∧
      ∀ v : Fin (M+1) → Cfg m M → ℝ → ℝ, NashSysG (tc F) (1/m) v →
        (∀ v' : Fin (M+1) → Cfg m M → ℝ → ℝ, NashSysG (tc F) (1/m) v' →
          ∀ i x, ∀ t ∈ Set.Icc (0:ℝ) (1/m), v i x t = v' i x t) ∧
        (∀ (x : Cfg m M) (i : Fin (M+1)), x i = 0 → Spread A x → ∀ l, l ≠ 0 →
          19/10 ≤ v i x (1/m) - v i (Function.update x i l) (1/m)) ∧
        (∀ x0 : Cfg m M, Spread A x0 →
          (∃ p : Cfg m M → ℝ → ℝ, (∀ x, p x 0 = if x = x0 then 1 else 0) ∧ COUNT.Master (1/m) v p) ∧
          ∀ p : Cfg m M → ℝ → ℝ, (∀ x, p x 0 = if x = x0 then 1 else 0) → COUNT.Master (1/m) v p →
            (∀ x, ∀ τ ∈ Set.Icc (0:ℝ) (1/m), 0 ≤ p x τ) ∧ (∑ x, p x (1/m) = 1) ∧
            1 - 2 * exp (-(14 * ((m:ℝ)+1) * M / A))
              ≤ ∑ x ∈ univ.filter (fun x : Cfg m M => (cnt x 0 : ℝ) < M/(2*A)), p x (1/m)) := by
  have A1 := A_big hA
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast m0
  have mr : (0:ℝ) < m := by linarith
  have A0 : 0 < A := by linarith
  have T0 : (0:ℝ) ≤ 1/m := by positivity
  have mT : (m:ℝ) * (1/m) = 1 := mul_one_div_cancel mr.ne'
  have TI : (1/(m:ℝ)) ∈ Set.Icc (0:ℝ) (1/m) := ⟨T0, le_rfl⟩
  set d : ℝ := (m:ℝ)+1 with hd
  have d0 : 0 < d := by linarith
  have dp := del0_pos (m := m) hA
  have J0 : 0 ≤ Jc m A := by linarith [J_big hA]
  have expo : ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b → ∀ᶠ M : ℕ in atTop, exp (-(a * M)) ≤ b := by
    intro a a0 b b0
    have t := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop a0)
    exact t.eventually (eventually_le_nhds b0)
  have e1 : ∀ᶠ M : ℕ in atTop, 1600 * A^2 ≤ (M:ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have e2 := LT (del0 m A) dp
  have e3 := expo (7/10 * del0 m A) (by positivity) (1/m) (by positivity)
  have e4 := expo (147/10 * d / A) (by positivity) (1/(200 * (A + Jc m A))) (by
    have : 0 < A + Jc m A := by linarith
    positivity)
  obtain ⟨M0, hM0⟩ := eventually_atTop.1 (e1.and (e2.and (e3.and e4)))
  refine ⟨M0, fun M hM g F base close => ?_⟩
  obtain ⟨big, lt, q3, q4⟩ := hM0 M hM
  have A2 : 2 ≤ A := by linarith
  have D : Data m M A g F := ⟨m0, A2, big, base, close⟩
  refine ⟨nash_exists D T0, fun v hv => ?_⟩
  have vc := nash_cont hv
  obtain ⟨X, hX⟩ := X_exists (A := A) (g := g) hv T0
  have small := lt g F D v hv X hX
  set E : ℝ := exp (-(147/10 * d * M / A)) with hE
  have E0 : 0 < E := exp_pos _
  -- (9)
  have nine : ∀ x : Cfg m M, Spread A x → X x (1/m) ≤ 2 * E := by
    intro x sp
    have L := lemmaX D hA hv hX small x TI
    rw [mT] at L
    have R2 : Rr m M A 1 x ≤ 2 := by
      have each : ∀ k ∈ univ.erase (0 : Fin (m+1)), Pk m M A 1 (cnt x k) ≤ 1/m := by
        intro k hk
        refine (Pk_end m0 hA (sp k (ne_of_mem_erase hk))).trans (le_trans (exp_le_exp.2 ?_) q3)
        have : 0 ≤ 7/10 * del0 m A := by positivity
        linarith
      have s := sum_le_card_nsmul (univ.erase (0 : Fin (m+1))) (fun k => Pk m M A 1 (cnt x k)) _ each
      rw [card_erase_of_mem (Finset.mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel,
        nsmul_eq_mul, mul_one_div_cancel mr.ne'] at s
      unfold Rr
      linarith
    have G := Gb_end (M := M) m0 hA big (cnt_le x 0)
    rw [← hd, ← hE] at G
    have R0 : 0 ≤ Rr m M A 1 x := le_trans zero_le_one (Rr_one (by norm_num) x)
    have := mul_le_mul G R2 R0 E0.le
    linarith
  have AE : (A + Jc m A) * (2 * E) ≤ 1/100 := by
    have pos : 0 < A + Jc m A := by linarith
    have e : E = exp (-(147/10 * d / A * M)) := by rw [hE]; congr 1; ring
    have h1 := mul_le_mul_of_nonneg_left (e.le.trans q4) (show 0 ≤ (A + Jc m A) * 2 by linarith)
    have e2 : (A + Jc m A) * 2 * (1/(200 * (A + Jc m A))) = 1/100 := by
      field_simp
      norm_num
    rw [e2] at h1
    linarith
  refine ⟨fun v' hv' i x t ht => nash_uniqueG hv hv' i x t ht, fun x i x0i sp l l0 => ?_, fun x0 sp => ?_⟩
  · -- (c)
    set y := Function.update x i l with hy
    have mono : ∀ k, k ≠ 0 → cnt x k ≤ cnt y k := fun k k0 => by
      have := cnt_update x i l k
      rw [if_neg (show x i ≠ k from x0i ▸ k0.symm), ← hy] at this
      omega
    have spy : Spread A y := fun k k0 => (sp k k0).trans (by exact_mod_cast mono k k0)
    obtain ⟨Gi, hG⟩ := Gam_exists (g := g) hv T0 i
    have f4 := fact4 D hv hX hG (B := A) (by linarith) le_rfl x x0i l TI
    rw [mT, ← hy] at f4
    have yi : y i ≠ 0 := by rw [hy, Function.update_self]; exact l0
    have Gy : Gi y (1/m) ≤ 1/16 := by
      refine small i Gi hG y yi (fun k k0 => ?_) _ TI
      refine le_trans ?_ (spy k k0)
      have lz : log (z1 m A) ≤ log A := log_le_log (z1_pos hA) (z1_le m0 hA)
      have N0 : (0:ℝ) ≤ (M:ℝ)+1 := by positivity
      have lA : 0 ≤ log A := log_nonneg (by linarith)
      have h1 : del0 m A ≤ log A / A := by
        unfold del0
        exact (div_le_div_of_nonneg_right lz (by linarith)).trans
          (div_le_div_of_nonneg_left lA A0 (by linarith))
      have := mul_le_mul_of_nonneg_right h1 N0
      refine this.trans (le_of_eq (by ring))
    have Xx := nine x sp
    have Xy := nine y spy
    have Xy0 := (X_range D hX y TI).1
    have Xx0 := (X_range D hX x TI).1
    have Zv : 2 - 7/1000 ≤ Z 1 A := by
      unfold Z
      rw [le_div_iff₀ (by linarith)]
      linarith
    have h1 := mul_le_mul_of_nonneg_left Xy J0
    have h2 := mul_le_mul_of_nonneg_left Xx A0.le
    have h3 := mul_nonneg J0 Xx0
    rw [mul_sub] at f4
    linarith
  · -- (b)
    refine ⟨master_ex vc _, fun p pinit pm => ?_⟩
    have pos := master_pos vc p (fun x => by rw [pinit]; split <;> norm_num) pm
    have mass : ∑ x, p x (1/m) = 1 := by
      have := master_dual (Lin.const (v := v) (T := 1/(m:ℝ)) 1) p pm
      simp only [mul_one] at this
      rw [this, sum_congr rfl fun x _ => pinit x, sum_ite_eq' univ x0, if_pos (Finset.mem_univ _)]
    have ev : ∑ x, p x (1/m) * hf A g M (cnt x 0) = X x0 (1/m) := by
      have := master_dual hX p pm
      rw [this, sum_eq_single x0]
      · rw [pinit, if_pos rfl, one_mul]
      · intro y _ ne; rw [pinit, if_neg ne, zero_mul]
      · exact fun q => absurd (Finset.mem_univ _) q
    refine ⟨pos, mass, ?_⟩
    have split := sum_filter_add_sum_filter_not univ (fun x : Cfg m M => (cnt x 0 : ℝ) < M/(2*A))
      (fun x => p x (1/m))
    have rest : ∑ x ∈ univ.filter (fun x : Cfg m M => ¬(cnt x 0 : ℝ) < M/(2*A)), p x (1/m)
        ≤ ∑ x, p x (1/m) * hf A g M (cnt x 0) := by
      have h1 : ∀ x : Cfg m M, 0 ≤ p x (1/m) * hf A g M (cnt x 0) := fun x =>
        mul_nonneg (pos x _ TI) (D.h_range _).1
      refine le_trans (sum_le_sum fun x hx => ?_)
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => h1 x)
      have big' : (M:ℝ)/(2*A) ≤ cnt x 0 := not_lt.1 (mem_filter.1 hx).2
      have M0' := D.M0
      have one : hf A g M (cnt x 0) = 1 := by
        have le1 : ((min (cnt x 0) M : ℕ):ℝ)/M ≤ 1 :=
          (div_le_one M0').2 (by exact_mod_cast min_le_right _ _)
        have low : 1/(2*A) ≤ ((min (cnt x 0) M : ℕ):ℝ)/M := by
          rw [le_div_iff₀ M0', Nat.cast_min]
          refine le_min (le_trans (le_of_eq (by ring)) big') ?_
          have : 1/(2*A) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          have := mul_le_mul_of_nonneg_right this M0'.le
          linarith
        unfold hf
        rw [D.base.high _ ⟨low, le1⟩, div_self (by linarith : A - 1 ≠ 0)]
      rw [one, mul_one]
    have X9 := nine x0 sp
    have fin : E ≤ exp (-(14 * d * M / A)) := by
      refine exp_le_exp.2 (neg_le_neg ?_)
      have : 0 ≤ d * M / A := by positivity
      have e1 : 147/10 * d * M / A = 147/10 * (d * M / A) := by ring
      have e2 : 14 * d * M / A = 14 * (d * M / A) := by ring
      linarith
    linarith

/-- the same for the open set O of potentials (C^1, mean-zero gradient within 1/200 of that of G(mu_0)):
the hypothesis on F holds for the game with potential Phi -/
theorem potential_game {Φ : (Fin (m+1) → ℝ) → ℝ} (h : InO g Φ) (M0 : 0 < M) :
    ∀ i c, ∑ k, c k = M → |Fpot Φ M i c - F0 g M i c| ≤ 1/200 :=
  fun i c hc => h.close_F M0 i c hc

end OPEN

#print axioms OPEN.gex_base
#print axioms OPEN.theoremO_game
#print axioms OPEN.potential_game
