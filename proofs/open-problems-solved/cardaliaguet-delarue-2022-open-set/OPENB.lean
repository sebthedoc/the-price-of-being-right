/- OPENB.lean: section O5 of the proof: the supersolution and Lemma X.  Lemma T enters as the hypothesis
`SmallG` (it is proved separately).  s = m t = rescaled time to go. -/
import OPENA

set_option linter.all false
set_option maxHeartbeats 800000

namespace OPEN

open Set Real Finset Filter Exit
open scoped Topology

variable {m M : ℕ} {A : ℝ} {g : ℝ → ℝ} {F : Fin (m+1) → (Fin (m+1) → ℕ) → ℝ}
  {v : Fin (M+1) → Cfg m M → ℝ → ℝ} {X : Cfg m M → ℝ → ℝ}

/-! ## The constants of O5 -/

noncomputable def s1 (m : ℕ) (A : ℝ) : ℝ := 12 / Jc m A
noncomputable def z1 (m : ℕ) (A : ℝ) : ℝ := 1 + (s1 m A) ^ (-(2/5) : ℝ)
noncomputable def n0 (M : ℕ) (A : ℝ) : ℕ := ⌊(M:ℝ)/(4*A)⌋₊
noncomputable def Lx (m M : ℕ) (A : ℝ) : ℝ := n0 M A * log (z1 m A)
noncomputable def del0 (m : ℕ) (A : ℝ) : ℝ := log (z1 m A) / (4*A)
noncomputable def theta (m : ℕ) (A s : ℝ) : ℝ :=
  if s ≤ s1 m A then z1 m A - 1 else s1 m A * s ^ (-(7/5) : ℝ)
noncomputable def Gb (m M : ℕ) (A s : ℝ) (c : ℕ) : ℝ := (1 + theta m A s)^c / (z1 m A)^(n0 M A)
noncomputable def pp (s : ℝ) : ℝ := exp (-s/12) / 2
noncomputable def Pk (m M : ℕ) (A s : ℝ) (n : ℕ) : ℝ :=
  exp (Lx m M A + del0 m A * ((M:ℝ)+1) * log 2) * (1 - pp s)^n
noncomputable def Rr (m M : ℕ) (A s : ℝ) (x : Cfg m M) : ℝ :=
  1 + ∑ k ∈ univ.erase (0 : Fin (m+1)), Pk m M A s (cnt x k)

/-- the conclusion of Lemma T: players in the targets hardly spend anything -/
def SmallG (g : ℝ → ℝ) (v : Fin (M+1) → Cfg m M → ℝ → ℝ) (δ : ℝ) : Prop :=
  ∀ (j : Fin (M+1)) (G : Cfg m M → ℝ → ℝ), IsGam g v (1/m) j G → ∀ x : Cfg m M, x j ≠ 0 →
    (∀ k, k ≠ 0 → δ * ((M:ℝ)+1) ≤ cnt x k) → ∀ t ∈ Set.Icc (0:ℝ) (1/m), G x t ≤ 1/16

/-! ## Size facts -/

lemma A_big (hA : exp (300 * ((m:ℝ)+1)) ≤ A) : 300 * ((m:ℝ)+1) + 1 ≤ A :=
  (add_one_le_exp _).trans hA

lemma J_big (hA : exp (300 * ((m:ℝ)+1)) ≤ A) : 12 ≤ Jc m A := by
  have := A_big hA
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  unfold Jc
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma s1_pos (hA : exp (300 * ((m:ℝ)+1)) ≤ A) : 0 < s1 m A :=
  div_pos (by norm_num) (lt_of_lt_of_le (by norm_num) (J_big hA))

lemma s1_le (hA : exp (300 * ((m:ℝ)+1)) ≤ A) : s1 m A ≤ 1 := by
  unfold s1
  rw [div_le_one (lt_of_lt_of_le (by norm_num) (J_big hA))]
  exact J_big hA

lemma z1_gt (hA : exp (300 * ((m:ℝ)+1)) ≤ A) : 1 < z1 m A := by
  unfold z1
  have := rpow_pos_of_pos (s1_pos hA) (-(2/5) : ℝ)
  linarith

lemma z1_pos (hA : exp (300 * ((m:ℝ)+1)) ≤ A) : 0 < z1 m A := lt_trans one_pos (z1_gt hA)

lemma logz_pos (hA : exp (300 * ((m:ℝ)+1)) ≤ A) : 0 < log (z1 m A) := log_pos (z1_gt hA)

lemma del0_pos (hA : exp (300 * ((m:ℝ)+1)) ≤ A) : 0 < del0 m A := by
  have := A_big hA
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  exact div_pos (logz_pos hA) (by linarith)

lemma pow_n0 (hA : exp (300 * ((m:ℝ)+1)) ≤ A) : (z1 m A)^(n0 M A) = exp (Lx m M A) := by
  unfold Lx
  rw [Real.exp_nat_mul, exp_log (z1_pos hA)]

lemma Lx_le (hA : exp (300 * ((m:ℝ)+1)) ≤ A) : Lx m M A ≤ del0 m A * ((M:ℝ)+1) := by
  have := A_big hA
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have A0 : 0 < A := by linarith
  have f : (n0 M A : ℝ) ≤ (M:ℝ)/(4*A) := Nat.floor_le (by positivity)
  have h1 : (n0 M A : ℝ) ≤ ((M:ℝ)+1)/(4*A) :=
    f.trans (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have := mul_le_mul_of_nonneg_right h1 (logz_pos hA).le
  refine this.trans (le_of_eq ?_)
  unfold del0; ring

lemma pp_range {s : ℝ} (s0 : 0 ≤ s) : 0 < pp s ∧ pp s ≤ 1/2 := by
  unfold pp
  have h1 : exp (-s/12) ≤ 1 := exp_le_one_iff.2 (by linarith)
  exact ⟨by positivity, by linarith⟩

lemma theta_nonneg (hA : exp (300 * ((m:ℝ)+1)) ≤ A) {s : ℝ} (s0 : 0 ≤ s) : 0 ≤ theta m A s := by
  unfold theta
  split
  · linarith [z1_gt hA]
  · exact mul_nonneg (s1_pos hA).le (rpow_nonneg s0 _)

lemma Gb_pos (hA : exp (300 * ((m:ℝ)+1)) ≤ A) {s : ℝ} (s0 : 0 ≤ s) (c : ℕ) : 0 < Gb m M A s c := by
  have := theta_nonneg hA s0
  exact div_pos (pow_pos (by linarith) _) (pow_pos (z1_pos hA) _)

lemma Pk_pos {s : ℝ} (s0 : 0 ≤ s) (n : ℕ) : 0 < Pk m M A s n := by
  have := (pp_range s0).2
  exact mul_pos (exp_pos _) (pow_pos (by linarith) _)

lemma Pk_anti {s : ℝ} (s0 : 0 ≤ s) {a b : ℕ} (ab : a ≤ b) : Pk m M A s b ≤ Pk m M A s a := by
  have h1 := pp_range s0
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by linarith [h1.2]) (by linarith [h1.1]) ab) (exp_pos _).le

/-- P(n) - P(n+1) = P(n+1) p/(1-p) -/
lemma Pk_step {s : ℝ} (s0 : 0 ≤ s) (n : ℕ) :
    Pk m M A s n - Pk m M A s (n+1) = Pk m M A s (n+1) * (pp s / (1 - pp s)) := by
  have : (1 - pp s) ≠ 0 := by linarith [(pp_range s0).2]
  unfold Pk
  rw [pow_succ]
  field_simp
  ring

lemma Rr_one {s : ℝ} (s0 : 0 ≤ s) (x : Cfg m M) : 1 ≤ Rr m M A s x :=
  le_add_of_nonneg_right (sum_nonneg fun k _ => (Pk_pos s0 _).le)

/-- where Gb R < 1 every target holds more than del0 N players -/
lemma crowded (hA : exp (300 * ((m:ℝ)+1)) ≤ A) {s : ℝ} (s0 : 0 ≤ s) (x : Cfg m M)
    (lt : Gb m M A s (cnt x 0) * Rr m M A s x < 1) (k : Fin (m+1)) (k0 : k ≠ 0) :
    del0 m A * ((M:ℝ)+1) < cnt x k := by
  by_contra h
  have h' : (cnt x k : ℝ) ≤ del0 m A * ((M:ℝ)+1) := not_lt.1 h
  have pr := pp_range s0
  have l2 : (0:ℝ) < log 2 := log_pos one_lt_two
  have P1 : exp (Lx m M A) ≤ Pk m M A s (cnt x k) := by
    have q : exp (-((cnt x k : ℝ) * log 2)) ≤ (1 - pp s)^(cnt x k) := by
      have e : exp (-((cnt x k : ℝ) * log 2)) = (1/2 : ℝ)^(cnt x k) := by
        rw [← mul_neg, Real.exp_nat_mul, exp_neg, exp_log two_pos, one_div]
      rw [e]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [pr.2]) _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left q (exp_pos _).le)
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right h' l2.le
    linarith
  have R1 : Pk m M A s (cnt x k) ≤ Rr m M A s x := by
    have := single_le_sum (f := fun k => Pk m M A s (cnt x k)) (s := univ.erase (0 : Fin (m+1)))
      (fun k _ => (Pk_pos s0 _).le) (mem_erase.2 ⟨k0, Finset.mem_univ k⟩)
    unfold Rr
    linarith
  have G1 : 1 / exp (Lx m M A) ≤ Gb m M A s (cnt x 0) := by
    have th := theta_nonneg hA s0
    unfold Gb
    rw [pow_n0 hA]
    exact div_le_div_of_nonneg_right (one_le_pow₀ (by linarith)) (exp_pos _).le
  have := mul_le_mul G1 (P1.trans R1) (exp_pos _).le (Gb_pos hA s0 _).le
  rw [one_div_mul_cancel (exp_pos _).ne'] at this
  linarith

lemma cnt_update (x : Cfg m M) (j : Fin (M+1)) (k b : Fin (m+1)) :
    cnt (Function.update x j k) b + (if x j = b then 1 else 0) = cnt x b + (if k = b then 1 else 0) := by
  have h1 := cnt_others j (Function.update x j k) b
  have h2 := cnt_others j x b
  have e : others j (Function.update x j k) b = others j x b := by
    unfold others
    refine congrArg card (filter_congr fun i hi => ?_)
    rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [e, Function.update_self] at h1
  omega

/-! ## Derivatives in t of the profile (left derivative at t) -/

lemma Gb_deriv (hA : exp (300 * ((m:ℝ)+1)) ≤ A) (m0 : 0 < m) {t : ℝ} (t0 : 0 < t) (c : ℕ) :
    ∃ D : ℝ, HasDerivWithinAt (fun t => Gb m M A (m*t) c) ((m:ℝ) * D) (Iic t) t ∧
      (D = if (m:ℝ)*t ≤ s1 m A then 0
        else -(7/(5*((m:ℝ)*t))) * c * (Gb m M A (m*t) c - Gb m M A (m*t) (c-1))) := by
  have mr : (0:ℝ) < m := by exact_mod_cast m0
  by_cases h : (m:ℝ)*t ≤ s1 m A
  · refine ⟨0, ?_, (if_pos h).symm⟩
    rw [mul_zero]
    have c0 : HasDerivWithinAt (fun _ : ℝ => Gb m M A (m*t) c) 0 (Iic t) t :=
      (hasDerivAt_const _ _).hasDerivWithinAt
    refine c0.congr (fun u hu => ?_) rfl
    have hu' : (m:ℝ)*u ≤ s1 m A := (mul_le_mul_of_nonneg_left hu mr.le).trans h
    unfold Gb theta
    rw [if_pos hu', if_pos h]
  · have h' : s1 m A < (m:ℝ)*t := not_le.1 h
    have s0 : 0 < (m:ℝ)*t := mul_pos mr t0
    refine ⟨_, ?_, (if_neg h).symm⟩
    set th : ℝ → ℝ := fun u => s1 m A * ((m:ℝ)*u) ^ (-(7/5) : ℝ) with hth
    have dth : HasDerivAt th (-(7/5) * th t / t) t := by
      have d := ((((hasDerivAt_id t).const_mul (m:ℝ)).rpow_const (p := (-(7/5) : ℝ))
        (Or.inl s0.ne')).const_mul (s1 m A))
      refine d.congr_deriv ?_
      simp only [id, hth]
      rw [rpow_sub_one s0.ne']
      field_simp
    have dG : HasDerivAt (fun u => (1 + th u)^c / (z1 m A)^(n0 M A))
        ((c:ℝ) * (1 + th t)^(c-1) * (-(7/5) * th t / t) / (z1 m A)^(n0 M A)) t :=
      ((dth.const_add 1).pow c).div_const _
    have ev : (fun t => Gb m M A (m*t) c) =ᶠ[𝓝 t] fun u => (1 + th u)^c / (z1 m A)^(n0 M A) := by
      have o : ∀ᶠ u in 𝓝 t, s1 m A < (m:ℝ)*u :=
        (continuous_const.mul continuous_id).continuousAt.eventually (eventually_gt_nhds h')
      filter_upwards [o] with u hu
      unfold Gb theta
      rw [if_neg (not_le.2 hu)]
    refine ((dG.congr_of_eventuallyEq ev).congr_deriv ?_).hasDerivWithinAt
    have e1 : theta m A (m*t) = th t := by unfold theta; rw [if_neg h]
    unfold Gb
    rw [e1]
    have z0 : (z1 m A)^(n0 M A) ≠ 0 := (pow_pos (z1_pos hA) _).ne'
    rcases c with _ | c
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]
      field_simp
      ring

lemma Pk_deriv {t : ℝ} (t0 : 0 ≤ t) (n : ℕ) :
    HasDerivAt (fun t => Pk m M A ((m:ℝ)*t) n)
      ((m:ℝ) * ((n:ℝ) * Pk m M A (m*t) n * (pp (m*t) / (12 * (1 - pp (m*t)))))) t := by
  have s0 : 0 ≤ (m:ℝ)*t := mul_nonneg (Nat.cast_nonneg _) t0
  have ne : (1 - pp ((m:ℝ)*t)) ≠ 0 := by linarith [(pp_range s0).2]
  have dp : HasDerivAt (fun t : ℝ => pp ((m:ℝ)*t)) ((m:ℝ) * (-(pp (m*t))/12)) t := by
    have d := ((((hasDerivAt_id t).const_mul (m:ℝ)).neg.div_const 12).exp).div_const 2
    refine d.congr_deriv ?_
    simp only [id, pp, Pi.neg_apply]
    ring
  have d := ((dp.const_sub 1).pow n).const_mul (exp (Lx m M A + del0 m A * ((M:ℝ)+1) * log 2))
  refine d.congr_deriv ?_
  unfold Pk
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    field_simp

lemma Gb_cont (hA : exp (300 * ((m:ℝ)+1)) ≤ A) (c : ℕ) : ContinuousOn (fun t => Gb m M A ((m:ℝ)*t) c) (Ici 0) := by
  have s1p := s1_pos hA
  have e : z1 m A - 1 = s1 m A * (s1 m A) ^ (-(7/5) : ℝ) := by
    unfold z1
    rw [add_sub_cancel_left]
    conv_rhs => lhs; rw [← rpow_one (s1 m A)]
    rw [← rpow_add s1p]
    norm_num
  have th : ∀ s, theta m A s = s1 m A * (max s (s1 m A)) ^ (-(7/5) : ℝ) := fun s => by
    unfold theta
    split
    · rename_i h; rw [max_eq_right h, e]
    · rename_i h; rw [max_eq_left (not_le.1 h).le]
  have c1 : Continuous fun t : ℝ => theta m A ((m:ℝ)*t) := by
    simp only [th]
    refine continuous_const.mul (Continuous.rpow_const (by fun_prop) fun u => Or.inl ?_)
    exact (lt_of_lt_of_le s1p (le_max_right _ _)).ne'
  exact (((continuous_const.add c1).pow c).div_const _).continuousOn

/-! ## Lemma X -/

theorem lemmaX (D : Data m M A g F) (hA : exp (300 * ((m:ℝ)+1)) ≤ A) (h : NashSysG (tc F) (1/m) v)
    (hX : IsX A g v (1/m) X) (hT : SmallG g v (del0 m A)) (x : Cfg m M) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (1/m)) :
    X x t ≤ Gb m M A (m*t) (cnt x 0) * Rr m M A (m*t) x := by
  have m0 := D.m0
  have mr : (0:ℝ) < m := by exact_mod_cast m0
  have T0 : (0:ℝ) ≤ 1/m := by positivity
  have mT : ∀ u ∈ Set.Icc (0:ℝ) (1/m), (m:ℝ)*u ∈ Set.Icc (0:ℝ) 1 := fun u hu => by
    refine ⟨mul_nonneg mr.le hu.1, ?_⟩
    have := mul_le_mul_of_nonneg_left hu.2 mr.le
    rwa [mul_one_div_cancel mr.ne'] at this
  have A1 := A_big hA
  have mc : (0:ℝ) ≤ m := mr.le
  have A0 : 0 < A := by linarith
  have J12 := J_big hA
  have key : ∀ κ : ℝ, 0 < κ → κ ≤ 1/1000 → ∀ x, ∀ t ∈ Set.Icc (0:ℝ) (1/m),
      0 < Gb m M A (m*t) (cnt x 0) * Rr m M A (m*t) x + κ*(1 + m*t) - X x t := by
    intro κ κ0 κ1
    refine touch (fun x t => Gb m M A (m*t) (cnt x 0) * Rr m M A (m*t) x + κ*(1 + m*t) - X x t) ?_ ?_ ?_
    · intro x
      refine ((ContinuousOn.mul ((Gb_cont hA _).mono Icc_subset_Ici_self) ?_).add
        (by fun_prop)).sub (hX.cont x)
      intro u hu
      exact ((HasDerivAt.fun_sum (u := univ.erase (0 : Fin (m+1)))
        (A := fun k t => Pk m M A ((m:ℝ)*t) (cnt x k))
        (fun k _ => Pk_deriv hu.1 (cnt x k))).const_add 1).continuousAt.continuousWithinAt
    · intro x
      simp only [mul_zero, add_zero, mul_one, hX.init]
      have s00 : (0:ℝ) ≤ 0 := le_rfl
      have R1 := Rr_one (m := m) (M := M) (A := A) s00 x
      have G0 := Gb_pos (M := M) hA s00 (cnt x 0)
      have key : hf A g M (K0 x) ≤ Gb m M A 0 (cnt x 0) := by
        unfold K0
        by_cases c : cnt x 0 ≤ n0 M A
        · have z : hf A g M (cnt x 0) = 0 := by
            have M0 := D.M0
            have le : ((min (cnt x 0) M : ℕ):ℝ)/M ≤ 1/(4*A) := by
              have h1 : ((min (cnt x 0) M : ℕ):ℝ) ≤ (n0 M A : ℝ) := by
                exact_mod_cast (min_le_left _ _).trans c
              have h2 : (n0 M A : ℝ) ≤ (M:ℝ)/(4*A) := Nat.floor_le (by positivity)
              rw [div_le_iff₀ M0]
              refine (h1.trans h2).trans (le_of_eq (by ring))
            unfold hf
            rw [D.base.low _ ⟨by positivity, le⟩, sub_self, zero_div]
          rw [z]; exact G0.le
        · have le : 1 ≤ Gb m M A 0 (cnt x 0) := by
            have th : theta m A 0 = z1 m A - 1 := by unfold theta; rw [if_pos (s1_pos hA).le]
            unfold Gb
            rw [th, show 1 + (z1 m A - 1) = z1 m A by ring, one_le_div (pow_pos (z1_pos hA) _)]
            exact pow_le_pow_right₀ (z1_gt hA).le (by omega)
          exact (D.h_range _).2.trans le
      have := mul_le_mul_of_nonneg_left R1 G0.le
      rw [mul_one] at this
      linarith
    · intro u hu x z all
      have uI : u ∈ Set.Icc (0:ℝ) (1/m) := Ioc_subset_Icc_self hu
      have u0 : 0 < u := hu.1
      set s : ℝ := (m:ℝ)*u with hs
      have s0 : 0 < s := mul_pos mr u0
      have s01 : s ≤ 1 := (mT u uI).2
      have pr := pp_range s0.le
      have pr1 : (0:ℝ) < 1 - pp s := by linarith [pr.2]
      -- derivative of the barrier
      obtain ⟨Dg, dG, eDg⟩ := Gb_deriv (M := M) hA m0 u0 (cnt x 0)
      rw [← hs] at eDg
      set Dr : ℝ := ∑ k ∈ univ.erase (0 : Fin (m+1)),
        (cnt x k : ℝ) * Pk m M A s (cnt x k) * (pp s / (12 * (1 - pp s))) with hDr
      have dR : HasDerivAt (fun t => Rr m M A (m*t) x) ((m:ℝ) * Dr) u := by
        have d := (HasDerivAt.fun_sum (u := univ.erase (0 : Fin (m+1)))
          (A := fun k t => Pk m M A ((m:ℝ)*t) (cnt x k))
          (fun k _ => Pk_deriv u0.le (cnt x k))).const_add 1
        refine d.congr_deriv ?_
        rw [hDr, mul_sum]
      have dX := left hu (hX.eq x u uI)
      have dk : HasDerivAt (fun t : ℝ => κ*(1 + (m:ℝ)*t)) (κ * ((m:ℝ)*1)) u :=
        (((hasDerivAt_id u).const_mul (m:ℝ)).const_add 1).const_mul κ
      have dall := ((dG.mul dR.hasDerivWithinAt).add dk.hasDerivWithinAt).sub dX
      refine ⟨_, ?_, dall⟩
      simp only [add_zero, mul_one]
      rw [← hs]
      -- the drift of X is at most that of the barrier
      suffices main : gen v X x u ≤ (m:ℝ) * (Dg * Rr m M A s x + Gb m M A s (cnt x 0) * Dr) by
        have km : 0 < κ * (m:ℝ) := mul_pos κ0 mr
        have e : (m:ℝ) * Dg * Rr m M A s x + Gb m M A s (cnt x 0) * ((m:ℝ) * Dr)
            = (m:ℝ) * (Dg * Rr m M A s x + Gb m M A s (cnt x 0) * Dr) := by ring
        linarith
      -- facts at the touching point
      set c := cnt x 0 with hc
      set R := Rr m M A s x with hR
      set G := Gb m M A s c with hGdef
      have R1 : 1 ≤ R := Rr_one s0.le x
      have G0 : 0 < G := Gb_pos hA s0.le c
      have zz : X x u = G * R + κ*(1+s) := by
        have z' : G * R + κ*(1+s) - X x u = 0 := z
        linarith
      have le : ∀ y : Cfg m M, X y u ≤ Gb m M A s (cnt y 0) * Rr m M A s y + κ*(1+s) := fun y => by
        have a : 0 ≤ Gb m M A s (cnt y 0) * Rr m M A s y + κ*(1+s) - X y u := all y
        linarith
      have X1 := (X_range D hX x uI).2
      have GR1 : G * R < 1 := by
        have : 0 < κ*(1+s) := mul_pos κ0 (by linarith)
        linarith
      have cr := crowded hA s0.le x GR1
      have small : ∀ (j : Fin (M+1)) (Gj : Cfg m M → ℝ → ℝ), IsGam g v (1/m) j Gj → ∀ y : Cfg m M, y j ≠ 0 →
          (∀ k, k ≠ 0 → cnt x k ≤ cnt y k) → Gj y u ≤ 1/16 := fun j Gj hG y yj mono => by
        refine hT j Gj hG y yj (fun k k0 => ?_) u uI
        have : (cnt x k : ℝ) ≤ cnt y k := by exact_mod_cast mono k k0
        linarith [cr k k0]
      -- one player at a time
      have per : ∀ j, ∑ k, rateD v j x k u * (X (Function.update x j k) u - X x u)
          ≤ (m:ℝ) * (if x j = 0 then
                (if s ≤ s1 m A then 0 else -(7/(5*s)) * (G - Gb m M A s (c-1)) * R)
              else G * (Pk m M A s (cnt x (x j)) * (pp s / (12 * (1 - pp s))))) := by
        intro j
        obtain ⟨Gj, hG⟩ := Gam_exists h T0 j
        have restrict : ∀ (a : Fin (m+1)) (b : ℝ),
            (∀ k, k ≠ a → rateD v j x k u * (X (Function.update x j k) u - X x u) ≤ b) → x j = a →
            ∑ k, rateD v j x k u * (X (Function.update x j k) u - X x u) ≤ (m:ℝ) * b := by
          intro a b each ja
          have za : rateD v j x a u * (X (Function.update x j a) u - X x u) = 0 := by
            rw [← ja, Function.update_eq_self, sub_self, mul_zero]
          rw [← add_sum_erase univ _ (Finset.mem_univ a), za, zero_add]
          refine (sum_le_card_nsmul (univ.erase a) _ b fun k hk => each k (ne_of_mem_erase hk)).trans (le_of_eq ?_)
          rw [card_erase_of_mem (Finset.mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel,
            nsmul_eq_mul]
        by_cases hj : x j = 0
        · rw [if_pos hj]
          refine restrict 0 _ (fun k k0 => ?_) hj
          have cpos : 0 < c := card_pos.2 ⟨j, mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
          set y := Function.update x j k with hy
          have c0 : cnt y 0 = c - 1 := by
            have := cnt_update x j k 0
            rw [if_pos hj, if_neg k0, ← hy, ← hc] at this
            omega
          have mono : ∀ b, b ≠ 0 → cnt x b ≤ cnt y b := fun b b0 => by
            have := cnt_update x j k b
            rw [if_neg (show x j ≠ b from hj ▸ b0.symm), ← hy] at this
            omega
          have Ry : Rr m M A s y ≤ R := by
            rw [hR]
            exact add_le_add le_rfl (sum_le_sum fun b hb => Pk_anti s0.le (mono b (ne_of_mem_erase hb)))
          have Gm : 0 ≤ G - Gb m M A s (c-1) := by
            refine sub_nonneg.2 (div_le_div_of_nonneg_right ?_ (pow_pos (z1_pos hA) _).le)
            exact pow_le_pow_right₀ (by linarith [theta_nonneg hA s0.le]) (by omega)
          have gap : (G - Gb m M A s (c-1)) * R ≤ X x u - X y u := by
            have a := le y
            rw [c0] at a
            have b := mul_le_mul_of_nonneg_left Ry (Gb_pos (M := M) hA s0.le (c-1)).le
            rw [sub_mul, zz]
            linarith
          have gap0 : 0 ≤ (G - Gb m M A s (c-1)) * R := mul_nonneg Gm (by linarith)
          have r0 := rate_nonneg (v := v) j x k u
          split
          · exact mul_nonpos_of_nonneg_of_nonpos r0 (by linarith)
          · rename_i big
            have big' : s1 m A < s := not_le.1 big
            set B : ℝ := 6/s with hB
            have B1 : 1 ≤ B := by rw [hB, le_div_iff₀ s0]; linarith
            have JA : Jc m A ≤ A := by
              have d1 : (1:ℝ) ≤ (m:ℝ)+1 := by linarith
              exact (div_le_self (by linarith) d1).trans (by linarith)
            have sJ : 12 < s * Jc m A := by
              have := (div_lt_iff₀ (by linarith : (0:ℝ) < Jc m A)).1 big'
              linarith
            have BA : B ≤ A := by
              rw [hB, div_le_iff₀ s0]
              have := mul_le_mul_of_nonneg_left JA s0.le
              have := mul_comm s A
              linarith
            have f4 := fact4 D h hX hG B1 BA x hj k uI
            rw [← hy, ← hs] at f4
            have Gy := small j Gj hG y (by rw [hy, Function.update_self]; exact k0) mono
            have Zv : Z s B = 3/(2*s) := by
              unfold Z; rw [hB]
              field_simp
              ring
            -- J beta >= (6/s) Gb
            have Jbeta : B * G ≤ Jc m A * (G - Gb m M A s (c-1)) := by
              have th : theta m A s = s1 m A * s ^ (-(7/5) : ℝ) := by unfold theta; rw [if_neg big]
              have th0 := theta_nonneg hA s0.le
              have s1p := s1_pos (m := m) hA
              have rec1 : G - Gb m M A s (c-1) = G * (theta m A s / (1 + theta m A s)) := by
                have e : c = (c-1) + 1 := by omega
                have ne : 1 + theta m A s ≠ 0 := by positivity
                have zn : (z1 m A)^(n0 M A) ≠ 0 := (pow_pos (z1_pos hA) _).ne'
                rw [hGdef]
                unfold Gb
                conv_lhs => lhs; rw [e, pow_succ]
                conv_rhs => lhs; rw [e, pow_succ]
                field_simp
                ring
              have key : B * (1 + theta m A s) ≤ Jc m A * theta m A s := by
                have s1e : s1 m A * Jc m A = 12 := by
                  unfold s1
                  exact div_mul_cancel₀ _ (by linarith : (0:ℝ) < Jc m A).ne'
                rcases le_total (theta m A s) 1 with t1 | t1
                · -- theta <= 1
                  have r1 : s ^ (-(1:ℝ)) ≤ s ^ (-(7/5) : ℝ) :=
                    rpow_le_rpow_of_exponent_ge s0 s01 (by norm_num)
                  rw [rpow_neg_one] at r1
                  have r2 := mul_le_mul_of_nonneg_left r1 (show (0:ℝ) ≤ 12 by norm_num)
                  have e2 : Jc m A * theta m A s = 12 * s ^ (-(7/5) : ℝ) := by
                    rw [th, ← mul_assoc, mul_comm (Jc m A), s1e]
                  have e3 : (12:ℝ) * s⁻¹ = 2 * B := by rw [hB]; ring
                  have := mul_le_mul_of_nonneg_left t1 (show 0 ≤ B by linarith)
                  linarith
                · have h1 : 2 * B ≤ Jc m A := by
                    rw [hB, show 2 * (6/s) = 12/s by ring, div_le_iff₀ s0]
                    linarith
                  have h2 := mul_le_mul_of_nonneg_right h1 th0
                  have h3 := mul_le_mul_of_nonneg_left t1 (show 0 ≤ B by linarith)
                  linarith
              rw [rec1]
              have q : B ≤ Jc m A * (theta m A s / (1 + theta m A s)) := by
                rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
                exact key
              have := mul_le_mul_of_nonneg_left q G0.le
              linarith
            have J0 := D.J0
            have rate_big : 7/(5*s) ≤ rateD v j x k u := by
              refine le_trans ?_ (le_max_left _ _)
              rw [← hy]
              refine le_trans ?_ f4
              rw [Zv]
              have q1 := mul_le_mul_of_nonneg_left gap J0
              have q2 := mul_le_mul_of_nonneg_right Jbeta (show 0 ≤ R by linarith)
              have q3 : B * X x u ≤ B * (G * R + 2*κ) := by
                refine mul_le_mul_of_nonneg_left ?_ (by linarith)
                rw [zz]
                have := mul_le_mul_of_nonneg_left s01 κ0.le
                linarith
              have q4 : B * κ ≤ B * (1/1000) := mul_le_mul_of_nonneg_left κ1 (by linarith)
              have q5 : 7/(5*s) ≤ 3/(2*s) - B * (2/1000) - 1/16 - 1/50 := by
                have e : 3/(2*s) - B * (2/1000) - 1/16 - 1/50 - 7/(5*s)
                    = (1/10 - 12/1000 - (1/16 + 1/50) * s) / s := by
                  rw [hB]; field_simp; ring
                have : 0 ≤ (1/10 - 12/1000 - (1/16 + 1/50) * s) / s := div_nonneg (by linarith) s0.le
                linarith
              nlinarith
            have d1 : rateD v j x k u * (X y u - X x u)
                ≤ rateD v j x k u * (-((G - Gb m M A s (c-1)) * R)) :=
              mul_le_mul_of_nonneg_left (by linarith) r0
            have d2 := mul_le_mul_of_nonneg_right rate_big gap0
            refine d1.trans (le_of_eq_of_le (mul_neg _ _) ?_)
            have e : -(7/(5*s)) * (G - Gb m M A s (c-1)) * R = -(7/(5*s) * ((G - Gb m M A s (c-1)) * R)) := by ring
            rw [e]
            exact neg_le_neg d2
        · rw [if_neg hj]
          set a := x j with ha
          refine restrict a _ (fun k ka => ?_) ha.symm
          set y := Function.update x j k with hy
          have apos : 0 < cnt x a := card_pos.2 ⟨j, mem_filter.2 ⟨Finset.mem_univ _, ha.symm⟩⟩
          have b0 : 0 ≤ G * (Pk m M A s (cnt x a) * (pp s / (12 * (1 - pp s)))) :=
            mul_nonneg G0.le (mul_nonneg (Pk_pos s0.le _).le (div_nonneg pr.1.le (by linarith)))
          have r0 := rate_nonneg (v := v) j x k u
          by_cases up : X y u ≤ X x u
          · exact (mul_nonpos_of_nonneg_of_nonpos r0 (by linarith)).trans b0
          have up' : X x u < X y u := not_le.1 up
          have Gx := small j Gj hG x (ha ▸ hj) (fun _ _ => le_rfl)
          have JD : Jc m A * (X x u - X y u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos D.J0 (by linarith)
          by_cases k0 : k = 0
          · have f5 := fact5b D h hX hG x uI (by rw [← hs]; exact s01)
            rw [← k0, ← hy] at f5
            have : rateD v j x k u ≤ 0 := f5.trans (max_le (by linarith) le_rfl)
            rw [le_antisymm this r0, zero_mul]
            exact b0
          · have f5 := fact5a D h hX hG x k uI
            rw [← hy] at f5
            have r1 : rateD v j x k u ≤ 1/12 := f5.trans (max_le (by linarith) (by norm_num))
            have c0 : cnt y 0 = c := by
              have := cnt_update x j k 0
              rw [← ha, if_neg hj, if_neg k0, ← hy, ← hc] at this
              omega
            have ce : ∀ b, b ≠ 0 → b ≠ a → cnt x b ≤ cnt y b := fun b _ ba => by
              have := cnt_update x j k b
              rw [← ha, if_neg ba.symm, ← hy] at this
              omega
            have ca : cnt y a + 1 = cnt x a := by
              have := cnt_update x j k a
              rw [← ha, if_pos rfl, if_neg ka, ← hy] at this
              omega
            have amem : a ∈ univ.erase (0 : Fin (m+1)) := mem_erase.2 ⟨hj, Finset.mem_univ _⟩
            have Ry : Rr m M A s y - R ≤ Pk m M A s (cnt x a) * (pp s / (1 - pp s)) := by
              rw [hR, Rr, Rr, add_sub_add_left_eq_sub, ← sum_sub_distrib,
                ← add_sum_erase _ _ amem]
              have rest : (∑ b ∈ (univ.erase (0 : Fin (m+1))).erase a,
                  (Pk m M A s (cnt y b) - Pk m M A s (cnt x b))) ≤ 0 :=
                sum_nonpos fun b hb => sub_nonpos.2
                  (Pk_anti s0.le (ce b (ne_of_mem_erase (mem_of_mem_erase hb)) (ne_of_mem_erase hb)))
              have one : Pk m M A s (cnt y a) - Pk m M A s (cnt x a)
                  = Pk m M A s (cnt x a) * (pp s / (1 - pp s)) := by
                rw [← ca]; exact Pk_step s0.le _
              linarith
            have dX : X y u - X x u ≤ G * (Pk m M A s (cnt x a) * (pp s / (1 - pp s))) := by
              have a1 := le y
              rw [c0] at a1
              have a2 := mul_le_mul_of_nonneg_left Ry G0.le
              rw [mul_sub] at a2
              rw [zz]
              linarith
            refine (mul_le_mul r1 dX (by linarith) (by norm_num)).trans (le_of_eq ?_)
            field_simp
      -- add up
      have split : ∑ j, (m:ℝ) * (if x j = 0 then
              (if s ≤ s1 m A then 0 else -(7/(5*s)) * (G - Gb m M A s (c-1)) * R)
            else G * (Pk m M A s (cnt x (x j)) * (pp s / (12 * (1 - pp s)))))
          = (m:ℝ) * (Dg * R + G * Dr) := by
        rw [← mul_sum, sum_ite]
        congr 2
        · rw [sum_const, nsmul_eq_mul, eDg]
          show (c:ℝ) * _ = _
          split
          · ring
          · ring
        · rw [hDr, mul_sum]
          rw [← sum_fiberwise_of_maps_to (g := x) (t := univ.erase (0 : Fin (m+1)))
            (fun j hj => mem_erase.2 ⟨(mem_filter.1 hj).2, Finset.mem_univ _⟩)]
          refine sum_congr rfl fun k hk => ?_
          have k0 := ne_of_mem_erase hk
          have e : ((univ.filter fun j => ¬x j = 0).filter fun j => x j = k) = univ.filter fun j => x j = k := by
            rw [filter_filter]
            refine filter_congr fun j _ => ⟨fun q => q.2, fun q => ⟨q ▸ k0, q⟩⟩
          rw [e]
          rw [sum_congr rfl (fun j hj => by rw [(mem_filter.1 hj).2]), sum_const, nsmul_eq_mul]
          unfold cnt
          ring
      unfold gen
      exact (sum_le_sum fun j _ => per j).trans (le_of_eq split)
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  set κ : ℝ := min (1/1000) (ε/2) with hκ
  have κ0 : 0 < κ := lt_min (by norm_num) (by linarith)
  have a := key κ κ0 (min_le_left _ _) x t ht
  have b : κ*(1 + m*t) ≤ ε := by
    have h1 := mul_le_mul_of_nonneg_left (show 1 + (m:ℝ)*t ≤ 2 by linarith [(mT t ht).2]) κ0.le
    have h2 : κ ≤ ε/2 := min_le_right _ _
    linarith
  linarith

end OPEN

#print axioms OPEN.lemmaX
