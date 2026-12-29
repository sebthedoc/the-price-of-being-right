/- MZ.lean: the values of the mean-zero cost at finite M (FINITE.md, sections 1 to 4).
`Sys` is the finite system of section 1. Main statements: `lemma1` (the barrier), `boundP` (bound (P)),
`theorem1` (general form), `values_step`, `values_smooth`, `exists_sys` (the system has a solution).
Self-contained (Mathlib only). -/
import Mathlib

set_option linter.all false
set_option maxHeartbeats 800000

namespace MZ

open Set Real Finset MeasureTheory
open scoped NNReal Topology

/-! ## 0. Scalar comparison -/

lemma le_zero_of_deriv {a b C : ℝ} {v v' : ℝ → ℝ}
    (hv : ∀ t ∈ Icc a b, HasDerivWithinAt v (v' t) (Icc a b) t)
    (h0 : v a ≤ 0) (h : ∀ t ∈ Icc a b, 0 < v t → v' t ≤ C * v t) :
    ∀ t ∈ Icc a b, v t ≤ 0 := by
  intro t ht
  set u : ℝ → ℝ := fun s => v s * exp (-C*s) with hu
  set u' : ℝ → ℝ := fun s => (v' s - C * v s) * exp (-C*s) with hu'
  have hud : ∀ s ∈ Icc a b, HasDerivWithinAt u (u' s) (Icc a b) s := by
    intro s hs
    have he : HasDerivAt (fun s => exp (-C*s)) (exp (-C*s) * (-C)) s := by
      have := ((hasDerivAt_id s).const_mul (-C)).exp
      simpa using this
    have := (hv s hs).mul he.hasDerivWithinAt
    refine this.congr_deriv ?_
    simp only [hu']; ring
  have key : ∀ δ > 0, u t ≤ δ * (t - a + 1) := by
    intro δ hδ
    refine image_le_of_deriv_right_lt_deriv_boundary' (f := u) (f' := u') (a := a) (b := b)
      (B := fun s => δ * (s - a + 1)) (B' := fun _ => δ)
      (fun s hs => (hud s hs).continuousWithinAt) ?_ ?_ (by fun_prop) ?_ ?_ ht
    · intro s hs
      exact (hud s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
    · have : u a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 (exp_pos _).le
      nlinarith
    · intro s hs
      have := (((hasDerivAt_id s).sub_const a).add_const 1).const_mul δ
      simpa using this.hasDerivWithinAt
    · intro s hs hsB
      have h1 : 0 < δ * (s - a + 1) := mul_pos hδ (by linarith [hs.1])
      have h2 : 0 < v s := by
        have : 0 < v s * exp (-C*s) := by rw [show v s * exp (-C*s) = u s from rfl, hsB]; exact h1
        exact pos_of_mul_pos_left this (exp_pos _).le
      have h3 := h s (Ico_subset_Icc_self hs) h2
      have : u' s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_pos _).le
      linarith
  have hu0 : u t ≤ 0 := by
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    have hpos : 0 < t - a + 1 := by linarith [ht.1]
    have := key (ε/(t - a + 1)) (div_pos hε hpos)
    rw [div_mul_cancel₀ _ hpos.ne'] at this
    linarith
  exact nonpos_of_mul_nonpos_left hu0 (exp_pos _)

/-- y(0) >= 0 and y' >= -Q y where y < 0, with Q continuous, give y >= 0 -/
lemma nonneg_of {S : ℝ} {y y' Q : ℝ → ℝ} (hy : ∀ t ∈ Icc 0 S, HasDerivWithinAt y (y' t) (Icc 0 S) t)
    (h0 : 0 ≤ y 0) (hQ : ContinuousOn Q (Icc 0 S)) (h : ∀ t ∈ Icc 0 S, y t < 0 → -(Q t) * y t ≤ y' t) :
    ∀ t ∈ Icc 0 S, 0 ≤ y t := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hQ
  intro t ht
  have := le_zero_of_deriv (C := C) (v := fun t => -y t) (v' := fun t => -y' t)
    (fun s hs => (hy s hs).neg) (by linarith) (fun s hs p => by
      have p' : y s < 0 := by linarith
      have q := h s hs p'
      have b := hC s hs
      rw [Real.norm_eq_abs] at b
      have : -(Q s) ≤ C := (neg_le_abs _).trans b
      have := mul_le_mul_of_nonneg_right this (neg_nonneg.2 p'.le)
      linarith) t ht
  linarith

/-- nonnegative derivative: the function is at least its initial value -/
lemma ge_init {S : ℝ} {y y' : ℝ → ℝ} (hy : ∀ t ∈ Icc 0 S, HasDerivWithinAt y (y' t) (Icc 0 S) t)
    (h : ∀ t ∈ Icc 0 S, 0 ≤ y' t) : ∀ a ∈ Icc 0 S, ∀ b ∈ Icc 0 S, a ≤ b → y a ≤ y b := by
  intro a ha b hb hab
  have sub : Icc a b ⊆ Icc 0 S := Icc_subset_Icc ha.1 hb.2
  have := le_zero_of_deriv (a := a) (b := b) (C := 0) (v := fun s => y a - y s) (v' := fun s => -y' s)
    (fun s hs => ((hy s (sub hs)).mono sub).const_sub _) (by simp)
    (fun s hs _ => by have := h s (sub hs); linarith) b ⟨hab, le_rfl⟩
  linarith

/-! ## 1. The finite system -/

/-- the solution of z' = -z^2/2, z(0) = v -/
noncomputable def Z (s v : ℝ) : ℝ := v/(1+v*s/2)

lemma Z_mono {s v w : ℝ} (s0 : 0 ≤ s) (v0 : 0 ≤ v) (vw : v ≤ w) : Z s v ≤ Z s w := by
  have a : 0 < 1 + v*s/2 := by nlinarith
  have b : 0 < 1 + w*s/2 := by nlinarith
  unfold Z
  rw [div_le_div_iff₀ a b]
  nlinarith

/-- The finite system of FINITE.md section 1 on [0, S] (s = time to go). `p n` is pi_n, `J = beta (g 0 - B)`,
and b_n = lam_{n-1} - lam_n. The values p 0 are not used. -/
structure Sys (β B S : ℝ) (g : ℝ → ℝ) (M : ℕ) (lam p : ℕ → ℝ → ℝ) : Prop where
  lam_eq : ∀ n ≤ M, ∀ t ∈ Icc 0 S, HasDerivWithinAt (lam n)
    (-(lam n t)^2/2 + n * (lam (n-1) t - lam n t) * (lam n t + β * (g 0 - B) * p n t)) (Icc 0 S) t
  lam_init : ∀ n ≤ M, lam n 0 = g (n/M)
  p_eq : ∀ n, 1 ≤ n → n ≤ M → ∀ t ∈ Icc 0 S, HasDerivWithinAt (p n)
    (((n:ℝ)-1) * lam (n-2) t * p (n-1) t - n * lam (n-1) t * p n t) (Icc 0 S) t
  p_init : ∀ n, 1 ≤ n → n ≤ M → p n 0 = (g (((n:ℝ)-1)/M) - g (n/M))/(g 0 - B)

/-- the data: beta in (0,1], g nonincreasing on [0,1], 0 <= B <= g on [0,1], g 0 > B -/
structure Data (β B : ℝ) (g : ℝ → ℝ) : Prop where
  β0 : 0 < β
  β1 : β ≤ 1
  B0 : 0 ≤ B
  anti : AntitoneOn g (Icc 0 1)
  low : ∀ y ∈ Icc (0:ℝ) 1, B ≤ g y
  gap : B < g 0

variable {β B S : ℝ} {g : ℝ → ℝ} {M : ℕ} {lam p : ℕ → ℝ → ℝ}

lemma mem01 {n : ℕ} (nM : n ≤ M) : (n:ℝ)/M ∈ Icc (0:ℝ) 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast nM) (by positivity)⟩

lemma pred_cast {n : ℕ} (n1 : 1 ≤ n) : ((n-1 : ℕ):ℝ) = (n:ℝ) - 1 := by
  rw [Nat.cast_sub n1, Nat.cast_one]

namespace Sys

variable (h : Sys β B S g M lam p) (D : Data β B g)
include h

lemma lam_cont {n : ℕ} (nM : n ≤ M) : ContinuousOn (lam n) (Icc 0 S) :=
  fun t ht => (h.lam_eq n nM t ht).continuousWithinAt

lemma p_cont {n : ℕ} (n1 : 1 ≤ n) (nM : n ≤ M) : ContinuousOn (p n) (Icc 0 S) :=
  fun t ht => (h.p_eq n n1 nM t ht).continuousWithinAt

include D

lemma J0 : 0 ≤ β * (g 0 - B) := mul_nonneg D.β0.le (by linarith [D.gap])

lemma p_init_nonneg {n : ℕ} (n1 : 1 ≤ n) (nM : n ≤ M) : 0 ≤ p n 0 := by
  rw [h.p_init n n1 nM]
  refine div_nonneg (sub_nonneg.2 ?_) (by linarith [D.gap])
  rw [← pred_cast n1]
  exact D.anti (mem01 (by omega)) (mem01 nM)
    (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) (Nat.cast_nonneg _))

/-- **Signs**: pi_n >= 0, lam_n >= 0, lam_n <= lam_{n-1} -/
theorem signs : ∀ n ≤ M, ∀ t ∈ Icc 0 S,
    (1 ≤ n → 0 ≤ p n t) ∧ 0 ≤ lam n t ∧ lam n t ≤ lam (n-1) t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro nM
    have pn : 1 ≤ n → ∀ t ∈ Icc 0 S, 0 ≤ p n t := by
      intro n1
      refine nonneg_of (h.p_eq n n1 nM) (h.p_init_nonneg D n1 nM)
        (Q := fun t => n * lam (n-1) t) (continuousOn_const.mul (h.lam_cont (by omega))) (fun t ht _ => ?_)
      have src : 0 ≤ ((n:ℝ)-1) * lam (n-2) t * p (n-1) t := by
        rcases Nat.eq_or_lt_of_le n1 with c | c
        · rw [← c]; simp
        · have a := (ih (n-2) (by omega) (by omega) t ht).2.1
          have b := (ih (n-1) (by omega) (by omega) t ht).1 (by omega)
          have : (1:ℝ) ≤ n := by exact_mod_cast n1
          exact mul_nonneg (mul_nonneg (by linarith) a) b
      linarith
    have wpos : ∀ t ∈ Icc 0 S, 0 ≤ n * (β * (g 0 - B) * p n t) := by
      intro t ht
      rcases Nat.eq_zero_or_pos n with c | c
      · rw [c]; simp
      · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (h.J0 D) (pn c t ht))
    have pc : ContinuousOn (fun t => (n:ℝ) * (β * (g 0 - B) * p n t)) (Icc 0 S) := by
      rcases Nat.eq_zero_or_pos n with c | c
      · rw [c]; simp [continuousOn_const]
      · exact continuousOn_const.mul (continuousOn_const.mul (h.p_cont c nM))
    have lc := h.lam_cont nM
    have lc1 := h.lam_cont (n := n-1) (by omega)
    have ln : ∀ t ∈ Icc 0 S, 0 ≤ lam n t := by
      have i0 : 0 ≤ lam n 0 := by
        rw [h.lam_init n nM]; exact D.B0.trans (D.low _ (mem01 nM))
      refine nonneg_of (h.lam_eq n nM) i0
        (Q := fun t => lam n t/2 + (n * lam n t + n * (β * (g 0 - B) * p n t) - n * lam (n-1) t))
        ((lc.div_const _).add (((continuousOn_const.mul lc).add pc).sub (continuousOn_const.mul lc1)))
        (fun t ht _ => ?_)
      have src : 0 ≤ lam (n-1) t * (n * (β * (g 0 - B) * p n t)) := by
        rcases Nat.eq_zero_or_pos n with c | c
        · rw [c]; simp
        · exact mul_nonneg (ih (n-1) (by omega) (by omega) t ht).2.1 (wpos t ht)
      refine le_of_sub_nonneg (le_of_le_of_eq src ?_)
      ring
    have bn : ∀ t ∈ Icc 0 S, 0 ≤ lam (n-1) t - lam n t := by
      rcases Nat.eq_zero_or_pos n with c | c
      · intro t _; rw [c]; simp
      have n1M : n - 1 ≤ M := by omega
      have i0 : 0 ≤ lam (n-1) 0 - lam n 0 := by
        rw [h.lam_init n nM, h.lam_init (n-1) n1M]
        exact sub_nonneg.2 (D.anti (mem01 n1M) (mem01 nM)
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) (Nat.cast_nonneg _)))
      refine nonneg_of (fun t ht => (h.lam_eq (n-1) n1M t ht).sub (h.lam_eq n nM t ht)) i0
        (Q := fun t => (lam (n-1) t + lam n t)/2 + (n * lam n t + n * (β * (g 0 - B) * p n t)))
        (((lc1.add lc).div_const _).add ((continuousOn_const.mul lc).add pc))
        (fun t ht _ => ?_)
      have src : 0 ≤ ((n-1 : ℕ):ℝ) * (lam (n-1-1) t - lam (n-1) t)
          * (lam (n-1) t + β * (g 0 - B) * p (n-1) t) := by
        rcases Nat.eq_or_lt_of_le (show 1 ≤ n from c) with c1 | c1
        · rw [← c1]; simp
        · have a := ih (n-1) (by omega) n1M t ht
          exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 a.2.2))
            (add_nonneg a.2.1 (mul_nonneg (h.J0 D) (a.1 (by omega))))
      refine le_of_sub_nonneg (le_of_le_of_eq src ?_)
      ring
    exact fun t ht => ⟨fun n1 => pn n1 t ht, ln t ht, by have := bn t ht; linarith⟩

lemma p_nonneg {n : ℕ} (n1 : 1 ≤ n) (nM : n ≤ M) {t : ℝ} (ht : t ∈ Icc 0 S) : 0 ≤ p n t :=
  (h.signs D n nM t ht).1 n1
lemma lam_nonneg {n : ℕ} (nM : n ≤ M) {t : ℝ} (ht : t ∈ Icc 0 S) : 0 ≤ lam n t := (h.signs D n nM t ht).2.1
lemma lam_anti {n m : ℕ} (nm : n ≤ m) (mM : m ≤ M) {t : ℝ} (ht : t ∈ Icc 0 S) : lam m t ≤ lam n t := by
  induction nm with
  | refl => exact le_rfl
  | @step k _ ih => exact ((h.signs D (k+1) mM t ht).2.2).trans (ih (Nat.le_of_succ_le mM))

end Sys

/-- T_n = 1 - sum_{k=1}^n pi_k -/
noncomputable def T (p : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ := 1 - ∑ k ∈ range n, p (k+1) t

lemma T_succ (p : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) : T p (n+1) t = T p n t - p (n+1) t := by
  unfold T; rw [sum_range_succ]; ring

lemma T_zero (p : ℕ → ℝ → ℝ) (t : ℝ) : T p 0 t = 1 := by simp [T]

namespace Sys

variable (h : Sys β B S g M lam p) (D : Data β B g)
include h

lemma T_der {n : ℕ} (nM : n ≤ M) {t : ℝ} (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (T p n) (n * lam (n-1) t * p n t) (Icc 0 S) t := by
  induction n with
  | zero =>
    have : T p 0 = fun _ => (1:ℝ) := funext (T_zero p)
    rw [this]; simpa using (hasDerivWithinAt_const t (Icc 0 S) (1:ℝ))
  | succ n ih =>
    have : T p (n+1) = fun t => T p n t - p (n+1) t := funext (T_succ p n)
    rw [this]
    refine ((ih (by omega)).sub (h.p_eq (n+1) (by omega) nM t ht)).congr_deriv ?_
    rw [show n+1-1 = n by omega, show n+1-2 = n-1 by omega]
    push_cast; ring

include D

lemma T_init {n : ℕ} (nM : n ≤ M) : T p n 0 = (g (n/M) - B)/(g 0 - B) := by
  have d : g 0 - B ≠ 0 := by have := D.gap; intro c; linarith
  induction n with
  | zero => rw [T_zero]; simp [d]
  | succ n ih =>
    rw [T_succ, ih (by omega), h.p_init (n+1) (by omega) nM]
    have e : (((n+1 : ℕ):ℝ) - 1) = n := by push_cast; ring
    rw [e]; field_simp; ring

lemma T_init_nonneg {n : ℕ} (nM : n ≤ M) : 0 ≤ T p n 0 := by
  rw [h.T_init D nM]
  exact div_nonneg (sub_nonneg.2 (D.low _ (mem01 nM))) (by linarith [D.gap])

lemma T_mono {n : ℕ} (nM : n ≤ M) {a b : ℝ} (ha : a ∈ Icc 0 S) (hb : b ∈ Icc 0 S) (ab : a ≤ b) :
    T p n a ≤ T p n b := by
  refine ge_init (fun t ht => h.T_der nM ht) (fun t ht => ?_) a ha b hb ab
  rcases Nat.eq_zero_or_pos n with c | c
  · rw [c]; simp
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (h.lam_nonneg D (by omega) ht)) (h.p_nonneg D c nM ht)

lemma T_nonneg {n : ℕ} (nM : n ≤ M) {t : ℝ} (ht : t ∈ Icc 0 S) : 0 ≤ T p n t :=
  (h.T_init_nonneg D nM).trans (h.T_mono D nM ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)

lemma T_anti {n m : ℕ} (nm : n ≤ m) (mM : m ≤ M) {t : ℝ} (ht : t ∈ Icc 0 S) : T p m t ≤ T p n t := by
  induction nm with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine le_trans ?_ (ih (Nat.le_of_succ_le mM))
    rw [T_succ]
    exact sub_le_self _ (h.p_nonneg D (Nat.le_add_left 1 k) mM ht)

end Sys

/-! ## 2. The barrier -/

/-- algebra 1 and 2, with w = v + J p -/
lemma algebra' (n lam lamm v w s : ℝ) (a : 2 + v*s ≠ 0) (b : 2 + w*s ≠ 0) :
    -(lam)^2/2 + n * (lamm - lam) * (lam + (w-v))
      - ((n * lamm * (w-v) - (v/(1+v*s/2))^2 * (1+v*s/2)^2/2) / (1+v*s/2)^2)
    = (n * (lam + (w-v)*(1 - 1/(1+v*s/2)^2))) * (lamm - w/(1+w*s/2))
      - (n * (lam + (w-v)*(1 - 1/(1+v*s/2)^2)) + (lam + v/(1+v*s/2))/2
          + n * (w/(1+w*s/2) - v/(1+v*s/2)) * (w-v) * s/(2+v*s)) * (lam - v/(1+v*s/2))
      + n * (w/(1+w*s/2) - v/(1+v*s/2)) * (w-v) * (v*s)/(2+v*s) := by
  have e1 : 1 + v*s/2 = (2+v*s)/2 := by ring
  have e2 : 1 + w*s/2 = (2+w*s)/2 := by ring
  rw [e1, e2]
  field_simp
  ring

/-- the equation for D_n = lam_n - u_n -/
lemma algebra (n lam lamm p J v s : ℝ) (a : 0 < 1 + v*s/2) (b : 0 < 1 + (v + J*p)*s/2) :
    -(lam)^2/2 + n * (lamm - lam) * (lam + J * p)
      - ((n * lamm * p * J - (Z s v)^2 * (1+v*s/2)^2/2) / (1+v*s/2)^2)
    = (n * (lam + J*p*(1 - 1/(1+v*s/2)^2))) * (lamm - Z s (v + J*p))
      - (n * (lam + J*p*(1 - 1/(1+v*s/2)^2)) + (lam + Z s v)/2
          + n * p * (Z s (v+J*p) - Z s v) * J * s/(2+v*s)) * (lam - Z s v)
      + n * p * (Z s (v+J*p) - Z s v) * J * (v*s)/(2+v*s) := by
  have h := algebra' n lam lamm v (v+J*p) s (by intro c; linarith) (by intro c; linarith)
  rw [show v + J*p - v = J*p by ring] at h
  unfold Z
  rw [show n * lamm * p * J = n * lamm * (J*p) by ring, h]
  ring

/-- **Lemma 1** (the barrier) -/
theorem lemma1 (h : Sys β B S g M lam p) (D : Data β B g) :
    ∀ n ≤ M, ∀ s ∈ Icc 0 S, Z s (B + β * (g 0 - B) * T p n s) ≤ lam n s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro nM
    set J := β * (g 0 - B) with hJ
    have J0 : 0 ≤ J := h.J0 D
    set v : ℝ → ℝ := fun s => B + J * T p n s with hv
    have v0 : ∀ s ∈ Icc 0 S, 0 ≤ v s := fun s hs =>
      add_nonneg D.B0 (mul_nonneg J0 (h.T_nonneg D nM hs))
    have den : ∀ s ∈ Icc 0 S, 0 < 1 + v s * s/2 := fun s hs => by
      have := mul_nonneg (v0 s hs) hs.1
      linarith
    have vd : ∀ s ∈ Icc 0 S, HasDerivWithinAt v (J * (n * lam (n-1) s * p n s)) (Icc 0 S) s := fun s hs =>
      ((h.T_der nM hs).const_mul J).const_add B
    have vc : ContinuousOn v (Icc 0 S) := fun s hs => (vd s hs).continuousWithinAt
    have dc : ContinuousOn (fun s => 1 + v s * s/2) (Icc 0 S) :=
      continuousOn_const.add ((vc.mul continuousOn_id).div_const _)
    have uc : ContinuousOn (fun s => Z s (v s)) (Icc 0 S) := vc.div dc (fun s hs => (den s hs).ne')
    have ud : ∀ s ∈ Icc 0 S, HasDerivWithinAt (fun s => Z s (v s))
        (((n:ℝ) * lam (n-1) s * p n s * J - (Z s (v s))^2 * (1 + v s * s/2)^2/2) / (1 + v s * s/2)^2)
        (Icc 0 S) s := by
      intro s hs
      have d := (vd s hs).div ((((vd s hs).mul (hasDerivWithinAt_id s (Icc 0 S))).div_const 2).const_add 1)
        (den s hs).ne'
      refine d.congr_deriv ?_
      have := (den s hs).ne'
      simp only [Z, id_eq, Pi.mul_apply]
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 this)]
      ring
    have i0 : 0 ≤ lam n 0 - Z 0 (v 0) := by
      have d : g 0 - B ≠ 0 := by have := D.gap; intro c; linarith
      have e : v 0 = B + β * (g (n/M) - B) := by
        simp only [hv, hJ, h.T_init D nM]; field_simp
      rw [h.lam_init n nM]
      simp only [Z, mul_zero, zero_div, add_zero, div_one, e]
      have := mul_nonneg (sub_nonneg.2 D.β1) (sub_nonneg.2 (D.low _ (mem01 (M := M) nM)))
      linarith
    have res : ∀ s ∈ Icc 0 S, 0 ≤ lam n s - Z s (v s) := by
      have ld := fun s hs => (h.lam_eq n nM s hs).sub (ud s hs)
      rcases Nat.eq_zero_or_pos n with c | c
      · refine nonneg_of ld i0 (Q := fun s => (lam n s + Z s (v s))/2)
          (((h.lam_cont nM).add uc).div_const _) (fun s hs _ => le_of_eq ?_)
        have w0 := (den s hs).ne'
        have q : (0 - (Z s (v s))^2 * (1 + v s * s/2)^2/2) / (1 + v s * s/2)^2 = -(Z s (v s))^2/2 := by
          rw [div_eq_iff (pow_ne_zero 2 w0)]; ring
        have n0 : (n:ℝ) = 0 := by rw [c, Nat.cast_zero]
        simp only [n0, zero_mul]
        rw [q]; ring
      · have pc := h.p_cont c nM
        have lc := h.lam_cont nM
        have umc : ContinuousOn (fun s => Z s (v s + J * p n s)) (Icc 0 S) := by
          refine (vc.add (continuousOn_const.mul pc)).div
            (continuousOn_const.add (((vc.add (continuousOn_const.mul pc)).mul continuousOn_id).div_const _))
            (fun s hs => ?_)
          have := mul_nonneg (add_nonneg (v0 s hs) (mul_nonneg J0 (h.p_nonneg D c nM hs))) hs.1
          change (1 + (v s + J * p n s) * s/2) ≠ 0
          intro q; linarith
        set P : ℝ → ℝ := fun s => n * (lam n s + J * p n s * (1 - 1/(1 + v s * s/2)^2)) with hP
        have Pc : ContinuousOn P (Icc 0 S) := continuousOn_const.mul (lc.add ((continuousOn_const.mul pc).mul
          (continuousOn_const.sub (continuousOn_const.div (dc.pow 2) (fun s hs => (pow_pos (den s hs) 2).ne')))))
        refine nonneg_of ld i0 (Q := fun s => P s + (lam n s + Z s (v s))/2
          + n * p n s * (Z s (v s + J * p n s) - Z s (v s)) * J * s/(2 + v s * s)) ?_ (fun s hs _ => ?_)
        · refine (Pc.add ((lc.add uc).div_const _)).add (ContinuousOn.div ?_
            (continuousOn_const.add (vc.mul continuousOn_id)) (fun s hs => ?_))
          · exact (((continuousOn_const.mul pc).mul (umc.sub uc)).mul continuousOn_const).mul continuousOn_id
          · have := mul_nonneg (v0 s hs) hs.1
            change 2 + v s * s ≠ 0
            intro q; linarith
        · have p0 := h.p_nonneg D c nM hs
          have vs := v0 s hs
          have Jp : 0 ≤ J * p n s := mul_nonneg J0 p0
          have b : 0 < 1 + (v s + J * p n s) * s/2 := by
            have := mul_nonneg (add_nonneg vs Jp) hs.1
            linarith
          rw [algebra (n:ℝ) (lam n s) (lam (n-1) s) (p n s) J (v s) s (den s hs) b]
          have n1M : n - 1 ≤ M := by omega
          have vm : v s + J * p n s = B + J * T p (n-1) s := by
            have : T p n s = T p (n-1) s - p n s := by
              have := T_succ p (n-1) s
              rwa [show n-1+1 = n by omega] at this
            simp only [hv, this]; ring
          have Dm : 0 ≤ lam (n-1) s - Z s (v s + J * p n s) := by
            rw [vm]; exact sub_nonneg.2 (ih (n-1) (by omega) n1M s hs)
          have P0 : 0 ≤ P s := by
            have one : 1 ≤ (1 + v s * s/2)^2 := one_le_pow₀ (by have := mul_nonneg vs hs.1; linarith)
            have : 1/(1 + v s * s/2)^2 ≤ 1 := by rw [div_le_one (by positivity)]; exact one
            exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (h.lam_nonneg D nM hs)
              (mul_nonneg Jp (sub_nonneg.2 this)))
          have Δ : 0 ≤ Z s (v s + J * p n s) - Z s (v s) :=
            sub_nonneg.2 (Z_mono hs.1 vs (by linarith))
          have R : 0 ≤ (n:ℝ) * p n s * (Z s (v s + J * p n s) - Z s (v s)) * J * (v s * s)/(2 + v s * s) :=
            div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) p0) Δ) J0)
              (mul_nonneg vs hs.1)) (by have := mul_nonneg vs hs.1; linarith)
          have PD := mul_nonneg P0 Dm
          simp only [hP] at PD ⊢
          linarith
    exact fun s hs => sub_nonneg.1 (res s hs)

/-! ## 3. The chain has passed M -/

/-- the solution of y' = f - a y, y(0) = y0 -/
noncomputable def lsol (a f : ℝ → ℝ) (y0 t : ℝ) : ℝ :=
  exp (-∫ x in (0:ℝ)..t, a x) * (y0 + ∫ x in (0:ℝ)..t, exp (∫ z in (0:ℝ)..x, a z) * f x)

lemma lsol_zero (a f : ℝ → ℝ) (y0 : ℝ) : lsol a f y0 0 = y0 := by simp [lsol]

lemma lsol_der {a f : ℝ → ℝ} (ac : Continuous a) (fc : Continuous f) (y0 t : ℝ) :
    HasDerivAt (lsol a f y0) (f t - a t * lsol a f y0 t) t := by
  have A : ∀ x, HasDerivAt (fun t => ∫ z in (0:ℝ)..t, a z) (a x) x := fun x => (ac.integral_hasStrictDerivAt 0 x).hasDerivAt
  have Ac : Continuous (fun t => ∫ z in (0:ℝ)..t, a z) := continuous_iff_continuousAt.2 fun x => (A x).continuousAt
  have k : Continuous (fun x => exp (∫ z in (0:ℝ)..x, a z) * f x) := Ac.rexp.mul fc
  have I : HasDerivAt (fun t => ∫ x in (0:ℝ)..t, exp (∫ z in (0:ℝ)..x, a z) * f x)
      (exp (∫ z in (0:ℝ)..t, a z) * f t) t := (k.integral_hasStrictDerivAt 0 t).hasDerivAt
  refine ((A t).neg.exp.mul (I.const_add y0)).congr_deriv ?_
  have e : exp (-∫ z in (0:ℝ)..t, a z) * exp (∫ z in (0:ℝ)..t, a z) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  unfold lsol
  simp only [Pi.neg_apply]
  linear_combination f t * e

/-- the function that is f on [0,S], extended by constants -/
noncomputable def ext (S : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := f (max 0 (min t S))

lemma ext_eq {S t : ℝ} (f : ℝ → ℝ) (ht : t ∈ Icc 0 S) : ext S f t = f t := by
  unfold ext; rw [min_eq_left ht.2, max_eq_right ht.1]

lemma ext_cont {S : ℝ} (S0 : 0 ≤ S) {f : ℝ → ℝ} (h : ContinuousOn f (Icc 0 S)) : Continuous (ext S f) :=
  h.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
    fun t => ⟨le_max_left _ _, max_le S0 (min_le_right _ _)⟩

/-- qi: the pi equations above the level n1, with qi_{n1} = 0 (and 0 below) -/
noncomputable def qi (p lam : ℕ → ℝ → ℝ) (S : ℝ) (n1 : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | n+1 => if n1 < n+1 then
      lsol (fun t => ((n+1 : ℕ):ℝ) * ext S (lam n) t)
        (fun t => (n:ℝ) * ext S (lam (n-1)) t * qi p lam S n1 n t) (p (n+1) 0)
    else fun _ => 0

lemma qi_low {p lam : ℕ → ℝ → ℝ} {S : ℝ} {n1 n : ℕ} (h : n ≤ n1) : qi p lam S n1 n = fun _ => 0 := by
  cases n with
  | zero => rfl
  | succ n => simp only [qi]; rw [if_neg (by omega)]

namespace Sys

variable (h : Sys β B S g M lam p) (D : Data β B g)
include h

lemma qi_cont (S0 : 0 ≤ S) (n1 : ℕ) : ∀ n ≤ M, Continuous (qi p lam S n1 n) := by
  intro n
  induction n with
  | zero => intro _; exact continuous_const
  | succ n ih =>
    intro nM
    simp only [qi]
    split
    · have a : Continuous (fun t => ((n+1 : ℕ):ℝ) * ext S (lam n) t) :=
        continuous_const.mul (ext_cont S0 (h.lam_cont (by omega)))
      have f : Continuous (fun t => (n:ℝ) * ext S (lam (n-1)) t * qi p lam S n1 n t) :=
        (continuous_const.mul (ext_cont S0 (h.lam_cont (by omega)))).mul (ih (by omega))
      exact continuous_iff_continuousAt.2 fun t => (lsol_der a f _ t).continuousAt
    · exact continuous_const

lemma qi_der (S0 : 0 ≤ S) {n1 n : ℕ} (hn : n1 < n) (nM : n ≤ M) {t : ℝ} (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (qi p lam S n1 n) (((n:ℝ)-1) * lam (n-2) t * qi p lam S n1 (n-1) t
      - n * lam (n-1) t * qi p lam S n1 n t) (Icc 0 S) t := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  have a : Continuous (fun t => ((k+1 : ℕ):ℝ) * ext S (lam k) t) :=
    continuous_const.mul (ext_cont S0 (h.lam_cont (by omega)))
  have f : Continuous (fun t => (k:ℝ) * ext S (lam (k-1)) t * qi p lam S n1 k t) :=
    (continuous_const.mul (ext_cont S0 (h.lam_cont (by omega)))).mul (h.qi_cont S0 n1 k (by omega))
  have e : qi p lam S n1 (k+1) = lsol (fun t => ((k+1 : ℕ):ℝ) * ext S (lam k) t)
      (fun t => (k:ℝ) * ext S (lam (k-1)) t * qi p lam S n1 k t) (p (k+1) 0) := by
    simp only [qi]; rw [if_pos hn]
  rw [e]
  refine (lsol_der a f _ t).hasDerivWithinAt.congr_deriv ?_
  rw [← e, ext_eq _ ht, ext_eq _ ht, show k+1-1 = k by omega, show k+1-2 = k-1 by omega]
  push_cast; ring

lemma qi_init {n1 n : ℕ} (hn : n1 < n) : qi p lam S n1 n 0 = p n 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  simp only [qi]; rw [if_pos hn, lsol_zero]

include D

/-- 0 <= qi_n <= pi_n -/
lemma qi_bounds (S0 : 0 ≤ S) (n1 : ℕ) : ∀ n ≤ M, ∀ t ∈ Icc 0 S,
    0 ≤ qi p lam S n1 n t ∧ (1 ≤ n → qi p lam S n1 n t ≤ p n t) := by
  intro n
  induction n with
  | zero => intro _ t _; exact ⟨le_of_eq (by simp [qi]), fun c => by omega⟩
  | succ n ih =>
    intro nM
    rcases le_or_gt (n+1) n1 with c | c
    · intro t ht
      rw [qi_low c]
      exact ⟨le_rfl, fun _ => h.p_nonneg D (by omega) nM ht⟩
    have lc := h.lam_cont (n := n) (by omega)
    have d := fun t ht => h.qi_der S0 (n1 := n1) c nM (t := t) ht
    have src : ∀ t ∈ Icc 0 S, 0 ≤ (((n+1:ℕ):ℝ)-1) * lam (n+1-2) t * qi p lam S n1 (n+1-1) t := by
      intro t ht
      have a : (0:ℝ) ≤ ((n+1:ℕ):ℝ)-1 := by push_cast; simp
      exact mul_nonneg (mul_nonneg a (h.lam_nonneg D (by omega) ht)) (ih (by omega) t ht).1
    have q0 : ∀ t ∈ Icc 0 S, 0 ≤ qi p lam S n1 (n+1) t := by
      refine nonneg_of d (by rw [h.qi_init c]; exact h.p_init_nonneg D (by omega) nM)
        (Q := fun t => ((n+1:ℕ):ℝ) * lam (n+1-1) t)
        (continuousOn_const.mul (h.lam_cont (by omega))) (fun t ht _ => ?_)
      have := src t ht
      linarith
    have q1 : ∀ t ∈ Icc 0 S, 0 ≤ p (n+1) t - qi p lam S n1 (n+1) t := by
      refine nonneg_of (fun t ht => (h.p_eq (n+1) (by omega) nM t ht).sub (d t ht))
        (by rw [h.qi_init c, sub_self]) (Q := fun t => ((n+1:ℕ):ℝ) * lam (n+1-1) t)
        (continuousOn_const.mul (h.lam_cont (by omega))) (fun t ht _ => ?_)
      have le : (((n+1:ℕ):ℝ)-1) * lam (n+1-2) t * qi p lam S n1 (n+1-1) t
          ≤ (((n+1:ℕ):ℝ)-1) * lam (n+1-2) t * p (n+1-1) t := by
        rw [show n+1-1 = n by omega]
        rcases Nat.eq_zero_or_pos n with c0 | c0
        · rw [c0]; simp
        have a : (0:ℝ) ≤ ((n+1:ℕ):ℝ)-1 := by push_cast; simp
        exact mul_le_mul_of_nonneg_left ((ih (by omega) t ht).2 c0)
          (mul_nonneg a (h.lam_nonneg D (by omega) ht))
      linarith
    exact fun t ht => ⟨q0 t ht, fun _ => sub_nonneg.1 (q1 t ht)⟩

end Sys

/-- S_n = mu - sum_{n1 < k <= n} qi_k (the sum over all k <= n: the other terms vanish) -/
noncomputable def Sn (p lam : ℕ → ℝ → ℝ) (S : ℝ) (n1 n : ℕ) (t : ℝ) : ℝ :=
  T p n1 0 - ∑ k ∈ range n, qi p lam S n1 (k+1) t

lemma Sn_succ (p lam : ℕ → ℝ → ℝ) (S : ℝ) (n1 n : ℕ) (t : ℝ) :
    Sn p lam S n1 (n+1) t = Sn p lam S n1 n t - qi p lam S n1 (n+1) t := by
  unfold Sn; rw [sum_range_succ]; ring

lemma Sn_low (p lam : ℕ → ℝ → ℝ) (S : ℝ) {n1 n : ℕ} (h : n ≤ n1) (t : ℝ) : Sn p lam S n1 n t = T p n1 0 := by
  unfold Sn
  rw [sum_eq_zero fun k hk => ?_, sub_zero]
  rw [qi_low (show k+1 ≤ n1 by have := mem_range.1 hk; omega)]

namespace Sys

variable (h : Sys β B S g M lam p) (D : Data β B g)
include h

lemma Sn_der (S0 : 0 ≤ S) {n1 n : ℕ} (nM : n ≤ M) {t : ℝ} (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (Sn p lam S n1 n) (n * lam (n-1) t * qi p lam S n1 n t) (Icc 0 S) t := by
  induction n with
  | zero =>
    have : Sn p lam S n1 0 = fun _ => T p n1 0 := funext (Sn_low p lam S (Nat.zero_le _))
    rw [this]; simpa using (hasDerivWithinAt_const t (Icc 0 S) (T p n1 0))
  | succ n ih =>
    rcases le_or_gt (n+1) n1 with c | c
    · have : Sn p lam S n1 (n+1) = fun _ => T p n1 0 := funext (Sn_low p lam S c)
      rw [this, qi_low c]; simpa using (hasDerivWithinAt_const t (Icc 0 S) (T p n1 0))
    have : Sn p lam S n1 (n+1) = fun t => Sn p lam S n1 n t - qi p lam S n1 (n+1) t :=
      funext (Sn_succ p lam S n1 n)
    rw [this]
    refine ((ih (by omega)).sub (h.qi_der S0 c nM ht)).congr_deriv ?_
    rw [show n+1-1 = n by omega, show n+1-2 = n-1 by omega]
    push_cast; ring

lemma Sn_init {n1 n : ℕ} (hn : n1 ≤ n) : Sn p lam S n1 n 0 = T p n 0 := by
  induction hn with
  | refl => exact Sn_low p lam S le_rfl 0
  | @step k hk ih =>
    rw [Sn_succ, T_succ, ih, h.qi_init (Nat.lt_succ_of_le hk)]

include D

/-- 0 <= S_n <= T_n -/
lemma Sn_bounds (S0 : 0 ≤ S) {n1 n : ℕ} (n1M : n1 ≤ M) (nM : n ≤ M) {t : ℝ} (ht : t ∈ Icc 0 S) :
    0 ≤ Sn p lam S n1 n t ∧ Sn p lam S n1 n t ≤ T p n t := by
  have z : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl, S0⟩
  have der : ∀ t ∈ Icc 0 S, 0 ≤ (n:ℝ) * lam (n-1) t * qi p lam S n1 n t := fun t ht =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (h.lam_nonneg D (by omega) ht)) (h.qi_bounds D S0 n1 n nM t ht).1
  have mono := ge_init (fun t ht => h.Sn_der S0 (n1 := n1) nM ht) der 0 z t ht ht.1
  constructor
  · refine le_trans ?_ mono
    rcases le_total n n1 with c | c
    · rw [Sn_low p lam S c]; exact h.T_init_nonneg D n1M
    · rw [h.Sn_init c]; exact h.T_init_nonneg D nM
  · rcases le_or_gt n n1 with c | c
    · rw [Sn_low p lam S c]
      exact (h.T_anti D c n1M z).trans (h.T_mono D nM z ht ht.1)
    have := ge_init (y := fun t => T p n t - Sn p lam S n1 n t)
      (fun t ht => (h.T_der nM ht).sub (h.Sn_der S0 (n1 := n1) nM ht))
      (fun t ht => by
        have q := h.qi_bounds D S0 n1 n nM t ht
        have := mul_le_mul_of_nonneg_left (q.2 (by omega))
          (mul_nonneg (Nat.cast_nonneg n) (h.lam_nonneg D (n := n-1) (by omega) ht))
        linarith) 0 z t ht ht.1
    have i : Sn p lam S n1 n 0 = T p n 0 := h.Sn_init c.le
    linarith

end Sys

/-- the value of Z along B + J mu u, written so that it is continuous everywhere -/
noncomputable def Wc (B J mu t u : ℝ) : ℝ := (B + J*mu*|u|)/(1 + (B + J*mu*|u|) * |t|/2)

/-- Vbar(s) = int_0^1 Z(s, B + J mu u) du -/
noncomputable def Vb (B J mu t : ℝ) : ℝ := ∫ u in (0:ℝ)..1, Wc B J mu t u

section
variable {B J mu : ℝ}

lemma Wc_cont (B0 : 0 ≤ B) (J0 : 0 ≤ J) (m0 : 0 ≤ mu) : Continuous (Function.uncurry (Wc B J mu)) := by
  have nc : Continuous (fun q : ℝ × ℝ => B + J*mu*|q.2|) :=
    continuous_const.add (continuous_const.mul continuous_snd.abs)
  refine nc.div (continuous_const.add ((nc.mul continuous_fst.abs).div_const 2)) (fun q => ?_)
  have v : 0 ≤ B + J*mu*|q.2| := by positivity
  have := mul_nonneg v (abs_nonneg q.1)
  change (1 + (B + J*mu*|q.2|) * |q.1|/2) ≠ 0
  intro c; linarith

lemma Vb_cont (B0 : 0 ≤ B) (J0 : 0 ≤ J) (m0 : 0 ≤ mu) : Continuous (Vb B J mu) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (Wc_cont B0 J0 m0) 0 1

lemma Wc_eq {t u : ℝ} (t0 : 0 ≤ t) (u0 : 0 ≤ u) : Wc B J mu t u = Z t (B + J*mu*u) := by
  unfold Wc Z; rw [abs_of_nonneg t0, abs_of_nonneg u0]

lemma Z_int (B0 : 0 ≤ B) (J0 : 0 ≤ J) {s a b : ℝ} (s0 : 0 ≤ s) (a0 : 0 ≤ a) (ab : a ≤ b) :
    IntervalIntegrable (fun x => Z s (B + J*x)) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le ab]
  have nc : Continuous (fun x : ℝ => B + J*x) := continuous_const.add (continuous_const.mul continuous_id)
  refine nc.continuousOn.div (continuous_const.add ((nc.mul continuous_const).div_const 2)).continuousOn
    (fun x hx => ?_)
  have v : 0 ≤ B + J*x := add_nonneg B0 (mul_nonneg J0 (a0.trans hx.1))
  have := mul_nonneg v s0
  change (1 + (B + J*x) * s/2) ≠ 0
  intro c; linarith

/-- int_0^mu Z(s, B + J x) dx = mu Vbar(s) -/
lemma int_Vb {s : ℝ} (s0 : 0 ≤ s) (m0 : 0 < mu) : ∫ x in (0:ℝ)..mu, Z s (B + J*x) = mu * Vb B J mu s := by
  have e : Vb B J mu s = ∫ u in (0:ℝ)..1, Z s (B + J*(mu*u)) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    rw [Wc_eq s0 hu.1, mul_assoc]
  rw [e, intervalIntegral.integral_comp_mul_left (fun x => Z s (B + J*x)) m0.ne', mul_zero, mul_one,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ m0.ne', one_mul]

end

/-- Chebyshev's sum inequality with weights -/
lemma cheb (s : Finset ℕ) (w f g : ℕ → ℝ) (w0 : ∀ i ∈ s, 0 ≤ w i)
    (mono : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ (f i - f j) * (g i - g j)) :
    (∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i) ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * f i * g i := by
  have h : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * ((f i - f j) * (g i - g j)) :=
    sum_nonneg fun i hi => sum_nonneg fun j hj => mul_nonneg (mul_nonneg (w0 i hi) (w0 j hj)) (mono i hi j hj)
  have e : ∑ i ∈ s, ∑ j ∈ s, w i * w j * ((f i - f j) * (g i - g j))
      = 2 * ((∑ i ∈ s, w i) * (∑ i ∈ s, w i * f i * g i))
        - 2 * ((∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i)) := by
    have a : ∀ i j, w i * w j * ((f i - f j) * (g i - g j))
        = (w i * f i * g i) * w j + w i * (w j * f j * g j)
          - ((w i * f i) * (w j * g j) + (w i * g i) * (w j * f j)) := fun i j => by ring
    simp only [a, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
    ring
  linarith

/-- int_0^1 2 ln(1 + (B + J mu u) s/2) du >= 2 ln (J mu s/2) - 2, and this integral is int_0^s Vbar -/
lemma L_bound {B J mu s : ℝ} (B0 : 0 ≤ B) (J0 : 0 < J) (m0 : 0 < mu) (s0 : 0 < s) :
    2 * log (J*mu*s/2) - 2 ≤ ∫ t in (0:ℝ)..s, Vb B J mu t := by
  have Wcc := Wc_cont (mu := mu) B0 J0.le m0.le
  have swap : ∫ t in (0:ℝ)..s, Vb B J mu t = ∫ u in (0:ℝ)..1, ∫ t in (0:ℝ)..s, Wc B J mu t u := by
    unfold Vb
    simp only [intervalIntegral.integral_of_le (zero_le_one' ℝ)]
    refine intervalIntegral_integral_swap ?_
    rw [Set.uIoc_of_le s0.le, Measure.prod_restrict]
    exact (Wcc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have inner : ∀ u ∈ Icc (0:ℝ) 1, ∫ t in (0:ℝ)..s, Wc B J mu t u = 2 * log (1 + (B + J*mu*u)*s/2) := by
    intro u hu
    set v := B + J*mu*u with hv
    have v0 : 0 ≤ v := add_nonneg B0 (mul_nonneg (mul_pos J0 m0).le hu.1)
    have pos : ∀ t ∈ uIcc 0 s, 0 < 1 + v*t/2 := fun t ht => by
      rw [Set.uIcc_of_le s0.le] at ht
      have := mul_nonneg v0 ht.1; linarith
    have c : ContinuousOn (fun t => v/(1+v*t/2)) (uIcc 0 s) :=
      continuousOn_const.div (continuous_const.add ((continuous_const.mul continuous_id).div_const 2)).continuousOn
        (fun t ht => (pos t ht).ne')
    have e : ∫ t in (0:ℝ)..s, Wc B J mu t u = ∫ t in (0:ℝ)..s, v/(1+v*t/2) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le s0.le] at ht
      exact Wc_eq ht.1 hu.1
    rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => 2 * log (1+v*t/2)) (fun t ht => ?_)
      c.intervalIntegrable]
    · simp
    · have d : HasDerivAt (fun t => 1+v*t/2) (v/2) t := by
        simpa using (((hasDerivAt_id t).const_mul v).div_const 2).const_add 1
      refine ((d.log (pos t ht).ne').const_mul 2).congr_deriv ?_
      ring
  rw [swap, intervalIntegral.integral_congr (g := fun u => 2 * log (1 + (B + J*mu*u)*s/2))
    (fun u hu => inner u (by rwa [Set.uIcc_of_le zero_le_one] at hu))]
  set c := J*mu*s/2 with hc
  have c0 : 0 < c := by positivity
  have low : ∫ u in (0:ℝ)..1, 2 * (log c + log u) = 2 * log c - 2 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
      intervalIntegral.intervalIntegrable_log', intervalIntegral.integral_const, integral_log]
    simp; ring
  rw [← low]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    ((intervalIntegrable_const.add intervalIntegral.intervalIntegrable_log').const_mul 2) ?_ (fun u hu => ?_)
  · refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    have pos : ∀ u ∈ Icc (0:ℝ) 1, 0 < 1 + (B + J*mu*u)*s/2 := fun u hu => by
      have : 0 ≤ B + J*mu*u := add_nonneg B0 (mul_nonneg (mul_pos J0 m0).le hu.1)
      have := mul_nonneg this s0.le
      linarith
    exact continuousOn_const.mul (ContinuousOn.log (by fun_prop) (fun u hu => (pos u hu).ne'))
  · have u0 := hu.1
    rw [← log_mul c0.ne' u0.ne']
    refine mul_le_mul_of_nonneg_left (log_le_log (mul_pos c0 u0) ?_) (by norm_num)
    have : c*u = J*mu*u*s/2 := by rw [hc]; ring
    have := mul_nonneg B0 s0.le
    linarith

namespace Sys

variable (h : Sys β B S g M lam p) (D : Data β B g)
include h D

/-- **Lemma 2** -/
theorem lemma2 (S0 : 0 ≤ S) {n1 : ℕ} (n1M : n1 ≤ M) (mu0 : 0 < T p n1 0) {s : ℝ} (hs : s ∈ Icc 0 S) :
    (∑ n ∈ Finset.Ioc n1 M, qi p lam S n1 n s) * Vb B (β*(g 0 - B)) (T p n1 0) s
      ≤ ∑ n ∈ Finset.Ioc n1 M, qi p lam S n1 n s * lam (n-1) s := by
  set J := β*(g 0 - B) with hJ
  set mu := T p n1 0 with hmu
  have J0 : 0 ≤ J := h.J0 D
  set f : ℝ → ℝ := fun x => Z s (B + J*x) with hf
  have s0 := hs.1
  have mono : ∀ x y, 0 ≤ x → x ≤ y → f x ≤ f y := fun x y x0 xy =>
    Z_mono s0 (add_nonneg D.B0 (mul_nonneg J0 x0)) (by have := mul_le_mul_of_nonneg_left xy J0; linarith)
  have fi : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b := fun a b a0 ab => Z_int D.B0 J0 s0 a0 ab
  -- the sum up to m
  have key : ∀ m, n1 ≤ m → m ≤ M →
      (∫ x in (Sn p lam S n1 m s)..mu, f x) ≤ ∑ n ∈ Finset.Ioc n1 m, qi p lam S n1 n s * lam (n-1) s ∧
      mu - Sn p lam S n1 m s = ∑ n ∈ Finset.Ioc n1 m, qi p lam S n1 n s := by
    intro m hm
    induction hm with
    | refl =>
      intro _
      rw [Sn_low p lam S le_rfl, Ioc_self, sum_empty, sum_empty, ← hmu, intervalIntegral.integral_same, sub_self]
      exact ⟨le_rfl, rfl⟩
    | @step k hk ih =>
      intro kM
      have kM' : k ≤ M := Nat.le_of_succ_le kM
      obtain ⟨i1, i2⟩ := ih kM'
      have bk := h.Sn_bounds D S0 n1M kM' hs
      have bk1 := h.Sn_bounds D S0 n1M (n := k+1) kM hs
      have q0 := (h.qi_bounds D S0 n1 (k+1) kM s hs).1
      have step : Sn p lam S n1 (k+1) s = Sn p lam S n1 k s - qi p lam S n1 (k+1) s := Sn_succ p lam S n1 k s
      rw [sum_Ioc_succ_top hk, sum_Ioc_succ_top hk]
      refine ⟨?_, by rw [← i2, step]; ring⟩
      have le : Sn p lam S n1 (k+1) s ≤ Sn p lam S n1 k s := by linarith
      have mule : Sn p lam S n1 k s ≤ mu := by
        have : 0 ≤ ∑ n ∈ Finset.Ioc n1 k, qi p lam S n1 n s := sum_nonneg fun n hn =>
          (h.qi_bounds D S0 n1 n ((Finset.mem_Ioc.1 hn).2.trans kM') s hs).1
        linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals (fi _ _ bk1.1 le) (fi _ _ bk.1 mule), add_comm]
      refine add_le_add i1 ?_
      have c : ∫ x in (Sn p lam S n1 (k+1) s)..(Sn p lam S n1 k s), f x
          ≤ ∫ _ in (Sn p lam S n1 (k+1) s)..(Sn p lam S n1 k s), f (Sn p lam S n1 k s) :=
        intervalIntegral.integral_mono_on le (fi _ _ bk1.1 le) intervalIntegrable_const
          (fun x hx => mono x _ (bk1.1.trans hx.1) hx.2)
      rw [intervalIntegral.integral_const, smul_eq_mul, step, sub_sub_cancel, ← step] at c
      rw [show k+1-1 = k by omega]
      refine c.trans (mul_le_mul_of_nonneg_left ?_ q0)
      have l1 := lemma1 h D k kM' s hs
      refine le_trans (Z_mono s0 (add_nonneg D.B0 (mul_nonneg J0 bk.1)) ?_) l1
      have := mul_le_mul_of_nonneg_left bk.2 J0
      rw [← hJ]; linarith
  obtain ⟨k1, k2⟩ := key M n1M le_rfl
  have bM := h.Sn_bounds D S0 n1M (n := M) le_rfl hs
  set c := Sn p lam S n1 M s with hc
  have cmu : c ≤ mu := by
    have : 0 ≤ ∑ n ∈ Finset.Ioc n1 M, qi p lam S n1 n s := sum_nonneg fun n hn =>
      (h.qi_bounds D S0 n1 n (Finset.mem_Ioc.1 hn).2 s hs).1
    linarith
  rw [← k2]
  refine le_trans ?_ k1
  -- the average over the top part is at least the average over [0, mu]
  have c0 := bM.1
  have lo : ∫ x in (0:ℝ)..c, f x ≤ c * f c := by
    have := intervalIntegral.integral_mono_on c0 (fi _ _ le_rfl c0) intervalIntegrable_const
      (g := fun _ => f c) (fun x hx => mono x c hx.1 hx.2)
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
  have hi : (mu - c) * f c ≤ ∫ x in c..mu, f x := by
    have := intervalIntegral.integral_mono_on cmu intervalIntegrable_const (fi _ _ c0 cmu)
      (f := fun _ => f c) (fun x hx => mono c x c0 hx.1)
    rwa [intervalIntegral.integral_const, smul_eq_mul] at this
  have tot : mu * Vb B J mu s = (∫ x in (0:ℝ)..c, f x) + ∫ x in c..mu, f x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (fi _ _ le_rfl c0) (fi _ _ c0 cmu), int_Vb s0 mu0]
  refine le_of_mul_le_mul_left ?_ mu0
  have a := mul_le_mul_of_nonneg_left lo (sub_nonneg.2 cmu)
  have b := mul_le_mul_of_nonneg_left hi c0
  have e : mu * ((mu - c) * Vb B J mu s) = (mu - c) * (mu * Vb B J mu s) := by ring
  rw [e, tot]
  nlinarith [a, b]

/-- **Bound (P)**: the mass that is still below M + 1 -/
theorem boundP (S0 : 0 ≤ S) {n1 : ℕ} (n11 : 1 ≤ n1) (n1M : n1 < M) (mu0 : 0 < T p n1 0) {s : ℝ}
    (hs : s ∈ Icc 0 S) (s0 : 0 < s) :
    ∑ n ∈ Finset.Ioc n1 M, qi p lam S n1 n s
      ≤ T p n1 0 * (((M:ℝ)-1)/n1) * (2 * exp 1/(β*(g 0 - B) * T p n1 0 * s))^2 := by
  set J := β*(g 0 - B) with hJ
  set mu := T p n1 0 with hmu
  have J0 : 0 < J := mul_pos D.β0 (by linarith [D.gap])
  set Hf : ℝ → ℝ := fun t => ∑ n ∈ Finset.Ioc n1 M, qi p lam S n1 n t / ((n:ℝ)-1) with hH
  have nr : ∀ n ∈ Finset.Ioc n1 M, (0:ℝ) < (n:ℝ)-1 := fun n hn => by
    have : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by have := (Finset.mem_Ioc.1 hn).1; omega)
    linarith
  have q0 : ∀ t ∈ Icc 0 S, ∀ n ∈ Finset.Ioc n1 M, 0 ≤ qi p lam S n1 n t := fun t ht n hn =>
    (h.qi_bounds D S0 n1 n (Finset.mem_Ioc.1 hn).2 t ht).1
  -- the derivative of H
  have Hd : ∀ t ∈ Icc 0 S, HasDerivWithinAt Hf
      (-(lam (M-1) t * qi p lam S n1 M t)
        - ∑ n ∈ Finset.Ioc n1 M, qi p lam S n1 n t * lam (n-1) t * (1/((n:ℝ)-1))) (Icc 0 S) t := by
    intro t ht
    have d := HasDerivWithinAt.fun_sum (u := Finset.Ioc n1 M) fun n hn =>
      (h.qi_der S0 (Finset.mem_Ioc.1 hn).1 (Finset.mem_Ioc.1 hn).2 ht).div_const ((n:ℝ)-1)
    refine d.congr_deriv ?_
    set F : ℕ → ℝ := fun k => lam (k-1) t * qi p lam S n1 k t with hF
    have each : ∀ n ∈ Finset.Ioc n1 M, (((n:ℝ)-1) * lam (n-2) t * qi p lam S n1 (n-1) t
          - n * lam (n-1) t * qi p lam S n1 n t) / ((n:ℝ)-1)
        = (F (n-1) - F n) - qi p lam S n1 n t * lam (n-1) t * (1/((n:ℝ)-1)) := by
      intro n hn
      have := (nr n hn).ne'
      simp only [hF]
      rw [show n-1-1 = n-2 by omega]
      field_simp
      ring
    have tel : ∀ m, n1 ≤ m → ∑ n ∈ Finset.Ioc n1 m, (F (n-1) - F n) = F n1 - F m := by
      intro m hm
      induction hm with
      | refl => simp
      | @step k hk ih =>
        rw [sum_Ioc_succ_top hk, ih, show k+1-1 = k by omega]
        ring
    rw [sum_congr rfl each, sum_sub_distrib, tel M n1M.le]
    have z : F n1 = 0 := by simp only [hF, qi_low (le_refl n1), mul_zero]
    rw [z, zero_sub]
  have Hle : ∀ t ∈ Icc 0 S,
      -(lam (M-1) t * qi p lam S n1 M t)
        - ∑ n ∈ Finset.Ioc n1 M, qi p lam S n1 n t * lam (n-1) t * (1/((n:ℝ)-1))
      ≤ -(Vb B J mu t * Hf t) := by
    intro t ht
    have last : 0 ≤ lam (M-1) t * qi p lam S n1 M t :=
      mul_nonneg (h.lam_nonneg D (by omega) ht) (h.qi_bounds D S0 n1 M le_rfl t ht).1
    set m1 := ∑ n ∈ Finset.Ioc n1 M, qi p lam S n1 n t with hm1
    have m10 : 0 ≤ m1 := sum_nonneg (q0 t ht)
    have key : Vb B J mu t * Hf t ≤ ∑ n ∈ Finset.Ioc n1 M, qi p lam S n1 n t * lam (n-1) t * (1/((n:ℝ)-1)) := by
      have He : Hf t = ∑ n ∈ Finset.Ioc n1 M, qi p lam S n1 n t * (1/((n:ℝ)-1)) :=
        sum_congr rfl fun n _ => by rw [mul_one_div]
      rcases m10.eq_or_lt with c | c
      · have z : ∀ n ∈ Finset.Ioc n1 M, qi p lam S n1 n t = 0 :=
          (sum_eq_zero_iff_of_nonneg (q0 t ht)).1 c.symm
        rw [He, sum_eq_zero fun n hn => by rw [z n hn, zero_mul],
          sum_eq_zero fun n hn => by rw [z n hn, zero_mul, zero_mul], mul_zero]
      have l2 := h.lemma2 D S0 n1M.le mu0 ht
      rw [← hm1, ← hJ, ← hmu] at l2
      have ch := cheb (Finset.Ioc n1 M) (fun n => qi p lam S n1 n t) (fun n => lam (n-1) t)
        (fun n => 1/((n:ℝ)-1)) (q0 t ht) (fun i hi j hj => by
          have mono : ∀ i ∈ Finset.Ioc n1 M, ∀ j ∈ Finset.Ioc n1 M, i ≤ j →
              lam (j-1) t ≤ lam (i-1) t ∧ 1/((j:ℝ)-1) ≤ 1/((i:ℝ)-1) := by
            intro i hi j hj ij
            refine ⟨h.lam_anti D (by omega) (by have := (Finset.mem_Ioc.1 hj).2; omega) ht,
              one_div_le_one_div_of_le (nr i hi) ?_⟩
            have : (i:ℝ) ≤ j := by exact_mod_cast ij
            linarith
          rcases le_total i j with c | c
          · have := mono i hi j hj c
            exact mul_nonneg (sub_nonneg.2 this.1) (sub_nonneg.2 this.2)
          · have := mono j hj i hi c
            exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 this.1) (sub_nonpos.2 this.2))
      rw [← He, ← hm1] at ch
      have H0 : 0 ≤ Hf t := sum_nonneg fun n hn => div_nonneg (q0 t ht n hn) (nr n hn).le
      have := (mul_le_mul_of_nonneg_right l2 H0).trans ch
      rw [mul_assoc] at this
      exact le_of_mul_le_mul_left this c
    linarith
  -- integrate
  have Vc := Vb_cont (mu := mu) D.B0 J0.le mu0.le
  have Ld : ∀ t, HasDerivAt (fun t => ∫ x in (0:ℝ)..t, Vb B J mu x) (Vb B J mu t) t :=
    fun t => (Vc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have dec : Hf s * exp (∫ x in (0:ℝ)..s, Vb B J mu x) ≤ Hf 0 := by
    have der := fun t ht => (Hd t ht).mul (Ld t).exp.hasDerivWithinAt
    have := ge_init (y := fun t => -(Hf t * exp (∫ x in (0:ℝ)..t, Vb B J mu x)))
      (fun t ht => (der t ht).neg) (fun t ht => by
        have e := (exp_pos (∫ x in (0:ℝ)..t, Vb B J mu x)).le
        have := mul_le_mul_of_nonneg_right (Hle t ht) e
        nlinarith) 0 ⟨le_rfl, S0⟩ s hs s0.le
    simp only [intervalIntegral.integral_same, exp_zero, mul_one] at this
    linarith
  have H0 : Hf 0 ≤ mu / n1 := by
    have n1r : (0:ℝ) < n1 := by exact_mod_cast n11
    have a : ∀ n ∈ Finset.Ioc n1 M, qi p lam S n1 n 0 / ((n:ℝ)-1) ≤ qi p lam S n1 n 0 / n1 := fun n hn => by
      refine div_le_div_of_nonneg_left (q0 0 ⟨le_rfl, S0⟩ n hn) n1r ?_
      have : (n1:ℝ) + 1 ≤ n := by exact_mod_cast (Finset.mem_Ioc.1 hn).1
      linarith
    refine (sum_le_sum a).trans ?_
    rw [← sum_div]
    refine div_le_div_of_nonneg_right ?_ n1r.le
    have e : mu - Sn p lam S n1 M 0 = ∑ n ∈ Finset.Ioc n1 M, qi p lam S n1 n 0 := by
      have : ∀ m, n1 ≤ m → mu - Sn p lam S n1 m 0 = ∑ n ∈ Finset.Ioc n1 m, qi p lam S n1 n 0 := by
        intro m hm
        induction hm with
        | refl => simp [Sn_low p lam S le_rfl, hmu]
        | @step k hk ih => rw [Sn_succ, sum_Ioc_succ_top hk, ← ih]; ring
      exact this M n1M.le
    rw [← e]
    linarith [(h.Sn_bounds D S0 n1M.le (n := M) le_rfl ⟨le_rfl, S0⟩).1]
  have m1H : (∑ n ∈ Finset.Ioc n1 M, qi p lam S n1 n s) ≤ ((M:ℝ)-1) * Hf s := by
    rw [hH]; simp only; rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    have a := nr n hn
    have b : (n:ℝ) - 1 ≤ (M:ℝ) - 1 := by
      have : (n:ℝ) ≤ M := by exact_mod_cast (Finset.mem_Ioc.1 hn).2
      linarith
    have := mul_le_mul_of_nonneg_right b (div_nonneg (q0 s hs n hn) a.le)
    rwa [mul_div_cancel₀ _ a.ne'] at this
  have ex : exp (-∫ x in (0:ℝ)..s, Vb B J mu x) ≤ (2 * exp 1/(J * mu * s))^2 := by
    have c0 : 0 < J*mu*s/2 := by positivity
    have L := L_bound D.B0 J0 mu0 s0
    have e : (2 * exp 1/(J * mu * s))^2 = exp (2 - 2 * log (J*mu*s/2)) := by
      have a : exp 2 = (exp 1)^2 := by
        rw [← exp_nat_mul]; norm_num
      have b : exp (2 * log (J*mu*s/2)) = (J*mu*s/2)^2 := by
        have := exp_nat_mul (log (J*mu*s/2)) 2
        rw [exp_log c0] at this
        exact_mod_cast this
      rw [exp_sub, a, b]
      field_simp
    rw [e]
    exact exp_le_exp.2 (by linarith)
  have Hs : Hf s ≤ mu/n1 * (2 * exp 1/(J * mu * s))^2 := by
    have a : Hf s ≤ Hf 0 * exp (-∫ x in (0:ℝ)..s, Vb B J mu x) := by
      rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
      exact dec
    refine a.trans (mul_le_mul H0 ex (exp_pos _).le (div_nonneg mu0.le (Nat.cast_nonneg _)))
  have M1 : (0:ℝ) ≤ (M:ℝ)-1 := by
    have : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    linarith
  refine m1H.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left Hs M1) ?_)
  ring

end Sys

/-! ## 4. Theorem 1 -/

/-- **Theorem 1** (general form) -/
theorem theorem1 (h : Sys β B S g M lam p) (D : Data β B g) {y1 t1 : ℝ} (y10 : 0 < y1) (y12 : y1 ≤ 1/2)
    (mus : 0 < (g y1 - B)/(g 0 - B)) (t10 : 0 < t1)
    (hJ : 4 * exp 1/(t1 * sqrt y1) ≤ β*(g 0 - B) * ((g y1 - B)/(g 0 - B))) (hM : 2/y1 ≤ (M:ℝ)) :
    ∀ n ≤ M, ∀ s ∈ Icc t1 S, Z s (B + β*(g 0 - B) * ((g y1 - B)/(g 0 - B))/2) ≤ lam n s := by
  intro n nM s hs
  set J := β*(g 0 - B) with hJ'
  set ms := (g y1 - B)/(g 0 - B) with hms
  have J0 : 0 < J := mul_pos D.β0 (by linarith [D.gap])
  have S0 : 0 ≤ S := t10.le.trans (hs.1.trans hs.2)
  have t1m : t1 ∈ Icc 0 S := ⟨t10.le, hs.1.trans hs.2⟩
  have sm : s ∈ Icc 0 S := ⟨t10.le.trans hs.1, hs.2⟩
  have x2 : 2 ≤ y1 * M := by rw [div_le_iff₀ y10, mul_comm] at hM; exact hM
  set n1 := ⌊y1 * M⌋₊ with hn1
  have f1 : (n1:ℝ) ≤ y1 * M := Nat.floor_le (by linarith)
  have f2 : y1 * M < n1 + 1 := Nat.lt_floor_add_one _
  have n11 : 1 ≤ n1 := Nat.le_floor (by push_cast; linarith)
  have Mpos : (0:ℝ) < M := by
    rcases (Nat.cast_nonneg M : (0:ℝ) ≤ M).eq_or_lt with c | c
    · rw [← c, mul_zero] at x2; norm_num at x2
    · exact c
  have n1M : n1 < M := by
    have : (n1:ℝ) < M := by
      have := mul_le_mul_of_nonneg_right y12 Mpos.le
      linarith
    exact_mod_cast this
  have mem1 : y1 ∈ Icc (0:ℝ) 1 := ⟨y10.le, by linarith⟩
  have gd : (0:ℝ) < g 0 - B := by linarith [D.gap]
  set mu := T p n1 0 with hmu
  have mumu : ms ≤ mu := by
    rw [hmu, h.T_init D n1M.le, hms]
    refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) gd.le
    exact D.anti (mem01 n1M.le) mem1 (by rw [div_le_iff₀ Mpos]; exact f1)
  have mu0 : 0 < mu := mus.trans_le mumu
  have P := h.boundP D S0 n11 n1M (by rwa [← hmu]) t1m t10
  rw [← hJ', ← hmu] at P
  have ratio : ((M:ℝ)-1)/n1 ≤ 2/y1 := by
    have n1r : (0:ℝ) < n1 := by exact_mod_cast n11
    rw [div_le_div_iff₀ n1r y10]
    nlinarith
  have small : (2 * exp 1/(J * mu * t1))^2 ≤ y1/4 := by
    have sq : 0 < sqrt y1 := sqrt_pos.2 y10
    have a : 4 * exp 1/(t1 * sqrt y1) ≤ J * mu := hJ.trans (mul_le_mul_of_nonneg_left mumu J0.le)
    rw [div_le_iff₀ (mul_pos t10 sq)] at a
    have b : 2 * exp 1/(J * mu * t1) ≤ sqrt y1/2 := by
      rw [div_le_iff₀ (mul_pos (mul_pos J0 mu0) t10)]
      nlinarith
    have c : 0 ≤ 2 * exp 1/(J * mu * t1) :=
      div_nonneg (by positivity) (mul_pos (mul_pos J0 mu0) t10).le
    have := pow_le_pow_left₀ c b 2
    refine this.trans_eq ?_
    rw [div_pow, sq_sqrt y10.le]; norm_num
  have m1half : ∑ k ∈ Finset.Ioc n1 M, qi p lam S n1 k t1 ≤ mu/2 := by
    have n1r : (0:ℝ) ≤ n1 := Nat.cast_nonneg _
    have r0 : (0:ℝ) ≤ ((M:ℝ)-1)/n1 := by
      refine div_nonneg ?_ n1r
      have : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
      linarith
    have q := mul_le_mul ratio small (sq_nonneg _) (div_nonneg (by norm_num) y10.le)
    have e : 2/y1 * (y1/4) = 1/2 := by field_simp; ring
    rw [e] at q
    have := mul_le_mul_of_nonneg_left q mu0.le
    refine P.trans (le_of_eq_of_le ?_ (this.trans (le_of_eq ?_)))
    · ring
    · ring
  have SM : Sn p lam S n1 M t1 = mu - ∑ k ∈ Finset.Ioc n1 M, qi p lam S n1 k t1 := by
    have : ∀ m, n1 ≤ m → Sn p lam S n1 m t1 = mu - ∑ k ∈ Finset.Ioc n1 m, qi p lam S n1 k t1 := by
      intro m hm
      induction hm with
      | refl => simp [Sn_low p lam S le_rfl, hmu]
      | @step k hk ih => rw [Sn_succ, sum_Ioc_succ_top hk, ih]; ring
    exact this M n1M.le
  have TM : mu/2 ≤ T p M t1 := by
    have := (h.Sn_bounds D S0 n1M.le (n := M) le_rfl t1m).2
    rw [SM] at this
    linarith
  have Tn : ms/2 ≤ T p n s := by
    have a := h.T_mono D (n := M) le_rfl t1m sm hs.1
    have b := h.T_anti D nM le_rfl sm
    linarith
  refine le_trans (Z_mono sm.1 ?_ ?_) (lemma1 h D n nM s sm)
  · exact add_nonneg D.B0 (div_nonneg (mul_nonneg J0.le mus.le) (by norm_num))
  · have := mul_le_mul_of_nonneg_left Tn J0.le
    rw [← hJ']; linarith

/-! ## 5. The two costs -/

/-- A = 1000 d^2 -/
noncomputable def Astep (d : ℕ) : ℝ := 1000 * (d:ℝ)^2
/-- A = 6000 d^2 -/
noncomputable def Asm (d : ℕ) : ℝ := 6000 * (d:ℝ)^2
/-- the step cost: A on [0, 1/(2A)], 1 beyond -/
noncomputable def gstep (A y : ℝ) : ℝ := if y ≤ 1/(2*A) then A else 1
/-- the smooth cost: 1 + (A-1) exp(-2 A y) -/
noncomputable def gsm (A y : ℝ) : ℝ := 1 + (A-1) * exp (-(2*A*y))

lemma Astep_ge {d : ℕ} (d2 : 2 ≤ d) : 4000 ≤ Astep d := by
  have : (2:ℝ) ≤ d := by exact_mod_cast d2
  unfold Astep; nlinarith
lemma Asm_ge {d : ℕ} (d2 : 2 ≤ d) : 24000 ≤ Asm d := by
  have : (2:ℝ) ≤ d := by exact_mod_cast d2
  unfold Asm; nlinarith

lemma gstep_zero {A : ℝ} (A0 : 0 < A) : gstep A 0 = A := if_pos (by positivity)
lemma gsm_zero (A : ℝ) : gsm A 0 = A := by simp [gsm]

lemma data_step {β A : ℝ} (β0 : 0 < β) (β1 : β ≤ 1) (A1 : 1 < A) : Data β 1 (gstep A) := by
  have A0 : 0 < A := by linarith
  refine ⟨β0, β1, zero_le_one, fun x _ y _ xy => ?_, fun y _ => ?_, by rw [gstep_zero A0]; exact A1⟩
  · unfold gstep
    split
    · rw [if_pos (xy.trans (by assumption))]
    · split <;> linarith
  · unfold gstep; split <;> linarith

lemma data_sm {β A : ℝ} (β0 : 0 < β) (β1 : β ≤ 1) (A1 : 1 < A) : Data β 1 (gsm A) := by
  have A0 : 0 < A := by linarith
  refine ⟨β0, β1, zero_le_one, fun x _ y _ xy => ?_, fun y _ => ?_, by rw [gsm_zero]; exact A1⟩
  · unfold gsm
    have : -(2*A*y) ≤ -(2*A*x) := by
      have := mul_le_mul_of_nonneg_left xy (show 0 ≤ 2*A by linarith)
      linarith
    have := mul_le_mul_of_nonneg_left (exp_le_exp.2 this) (show 0 ≤ A-1 by linarith)
    linarith
  · unfold gsm
    have := mul_nonneg (show 0 ≤ A-1 by linarith) (exp_pos (-(2*A*y))).le
    linarith

lemma beta_d {d : ℕ} (d2 : 2 ≤ d) : (0:ℝ) < 1/d ∧ (1:ℝ)/d ≤ 1 := by
  have : (2:ℝ) ≤ d := by exact_mod_cast d2
  exact ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩

lemma Z_999 {s v : ℝ} (s0 : 0 ≤ s) (v0 : 999 ≤ v) : Z s 999 ≤ Z s v := Z_mono s0 (by norm_num) v0

lemma Z_one : (1.99:ℝ) ≤ Z 1 999 := by unfold Z; norm_num

/-- **Values, step cost**: d >= 2, A = 1000 d^2, M >= 4A -/
theorem values_step {d M : ℕ} (d2 : 2 ≤ d) (hM : 4 * Astep d ≤ M) {S : ℝ} {lam p : ℕ → ℝ → ℝ}
    (h : Sys (1/d) 1 S (gstep (Astep d)) M lam p) :
    ∀ n ≤ M, ∀ s ∈ Icc (1/2) S, Z s 999 ≤ lam n s := by
  set A := Astep d with hA
  have A4 : 4000 ≤ A := Astep_ge d2
  have A0 : 0 < A := by linarith
  have dr : (2:ℝ) ≤ d := by exact_mod_cast d2
  have D := data_step (A := A) (beta_d d2).1 (beta_d d2).2 (by linarith)
  set y1 := 1/(2*A) with hy
  have y10 : 0 < y1 := by positivity
  have y12 : y1 ≤ 1/2 := by
    rw [hy, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have g1 : gstep A y1 = A := if_pos le_rfl
  have mus : (gstep A y1 - 1)/(gstep A 0 - 1) = 1 := by
    rw [g1, gstep_zero A0, div_self (by intro c; linarith)]
  have J999 : 999 * (d:ℝ) ≤ 1/d * (gstep A 0 - 1) := by
    rw [gstep_zero A0, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith), hA]
    unfold Astep; nlinarith
  have sq : sqrt y1 = 1/sqrt (2*A) := by rw [hy, sqrt_div' _ (by positivity), sqrt_one]
  have root : sqrt (2*A) ≤ 44.73 * d := by
    refine (sqrt_le_left (by positivity)).2 ?_
    rw [hA]; unfold Astep; nlinarith
  have hJ : 4 * exp 1/(1/2 * sqrt y1) ≤ 1/d * (gstep A 0 - 1) * ((gstep A y1 - 1)/(gstep A 0 - 1)) := by
    rw [mus, mul_one]
    refine le_trans ?_ J999
    have r0 : 0 < sqrt (2*A) := sqrt_pos.2 (by positivity)
    have e : 4 * exp 1/(1/2 * sqrt y1) = 8 * exp 1 * sqrt (2*A) := by
      rw [sq]; field_simp; ring
    rw [e]
    have := exp_one_lt_d9
    have := mul_le_mul (show 8 * exp 1 ≤ 8 * 2.7182818286 by linarith) root r0.le (by norm_num)
    nlinarith
  have M2 : 2/y1 ≤ (M:ℝ) := by
    have : 2/y1 = 4*A := by rw [hy]; field_simp; ring
    rw [this]; exact hM
  intro n nM s hs
  have t := theorem1 h D y10 y12 (by rw [mus]; norm_num) (by norm_num) hJ M2 n nM s hs
  refine le_trans (Z_999 (by linarith [hs.1]) ?_) t
  rw [mus, mul_one]
  have := J999
  linarith

/-- **Values, smooth cost**: d >= 2, A = 6000 d^2, M >= 8A -/
theorem values_smooth {d M : ℕ} (d2 : 2 ≤ d) (hM : 8 * Asm d ≤ M) {S : ℝ} {lam p : ℕ → ℝ → ℝ}
    (h : Sys (1/d) 1 S (gsm (Asm d)) M lam p) :
    ∀ n ≤ M, ∀ s ∈ Icc (1/2) S, Z s 999 ≤ lam n s := by
  set A := Asm d with hA
  have A4 : 24000 ≤ A := Asm_ge d2
  have A0 : 0 < A := by linarith
  have dr : (2:ℝ) ≤ d := by exact_mod_cast d2
  have D := data_sm (A := A) (beta_d d2).1 (beta_d d2).2 (by linarith)
  set y1 := 1/(4*A) with hy
  have y10 : 0 < y1 := by positivity
  have y12 : y1 ≤ 1/2 := by
    rw [hy, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have mus : (gsm A y1 - 1)/(gsm A 0 - 1) = exp (-(1/2)) := by
    have e : 2*A*y1 = 1/2 := by rw [hy]; field_simp; ring
    have : A - 1 ≠ 0 := by intro c; linarith
    rw [gsm_zero]; unfold gsm; rw [e, add_sub_cancel_left, mul_div_cancel_left₀ _ this]
  have ex : (0.6:ℝ) ≤ exp (-(1/2)) := by
    have a : exp (1/2) ≤ 1.65 := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
      rw [← exp_nat_mul]
      have := exp_one_lt_d9
      norm_num at this ⊢
      linarith
    rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)]
    exact a.trans (by norm_num)
  have J999 : 5999 * (d:ℝ) ≤ 1/d * (gsm A 0 - 1) := by
    rw [gsm_zero, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith), hA]
    unfold Asm; nlinarith
  have JE : 3599 * (d:ℝ) ≤ 1/d * (gsm A 0 - 1) * exp (-(1/2)) := by
    have := mul_le_mul J999 ex (by norm_num) (le_trans (by positivity) J999)
    nlinarith
  have sq : sqrt y1 = 1/(2 * sqrt A) := by
    have : sqrt 4 = 2 := by rw [show (4:ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num)]
    rw [hy, sqrt_div' _ (by positivity), sqrt_one, sqrt_mul (by norm_num), this]
  have root : sqrt A ≤ 77.46 * d := by
    refine (sqrt_le_left (by positivity)).2 ?_
    rw [hA]; unfold Asm; nlinarith
  have hJ : 4 * exp 1/(1/2 * sqrt y1) ≤ 1/d * (gsm A 0 - 1) * ((gsm A y1 - 1)/(gsm A 0 - 1)) := by
    rw [mus]
    refine le_trans ?_ JE
    have r0 : 0 < sqrt A := sqrt_pos.2 A0
    have e : 4 * exp 1/(1/2 * sqrt y1) = 16 * exp 1 * sqrt A := by
      rw [sq]; field_simp; ring
    rw [e]
    have := exp_one_lt_d9
    have := mul_le_mul (show 16 * exp 1 ≤ 16 * 2.7182818286 by linarith) root r0.le (by norm_num)
    nlinarith
  have M2 : 2/y1 ≤ (M:ℝ) := by
    have : 2/y1 = 8*A := by rw [hy]; field_simp; ring
    rw [this]; exact hM
  intro n nM s hs
  have t := theorem1 h D y10 y12 (by rw [mus]; exact exp_pos _) (by norm_num) hJ M2 n nM s hs
  refine le_trans (Z_999 (by linarith [hs.1]) ?_) t
  rw [mus]
  linarith

/-! ## 6. The finite system has a solution -/

noncomputable def clip (A x : ℝ) : ℝ := max 0 (min x A)

lemma clip_nonneg (A x : ℝ) : 0 ≤ clip A x := le_max_left _ _
lemma clip_le {A : ℝ} (A0 : 0 ≤ A) (x : ℝ) : clip A x ≤ A := max_le A0 (min_le_right _ _)
lemma clip_neg {A x : ℝ} (h : x ≤ 0) : clip A x = 0 := max_eq_left ((min_le_left _ _).trans h)
lemma clip_top {A x : ℝ} (A0 : 0 ≤ A) (h : A ≤ x) : clip A x = A := by
  unfold clip; rw [min_eq_right h, max_eq_right A0]
lemma clip_id {A x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ A) : clip A x = x := by
  unfold clip; rw [min_eq_left h1, max_eq_right h0]

theorem exists_sys {β B : ℝ} {g : ℝ → ℝ} (D : Data β B g) (M : ℕ) {S : ℝ} (S0 : 0 ≤ S) :
    ∃ lam p : ℕ → ℝ → ℝ, Sys β B S g M lam p := by
  set A := g 0 with hA
  have A0 : 0 ≤ A := by linarith [D.gap, D.B0]
  set J := β * (A - B) with hJ
  have J0 : 0 ≤ J := mul_nonneg D.β0.le (by linarith [D.gap])
  set I := Fin (M+1) ⊕ Fin (M+1) with hI
  -- clipped coordinates
  set L : (I → ℝ) → ℕ → ℝ := fun y n => if h : n < M+1 then clip A (y (Sum.inl ⟨n, h⟩)) else 0 with hL
  set P : (I → ℝ) → ℕ → ℝ := fun y n => if h : n < M+1 then clip 1 (y (Sum.inr ⟨n, h⟩)) else 0 with hP
  set F : (I → ℝ) → I → ℝ := fun y => Sum.elim
    (fun i => -(L y i)^2/2 + (i:ℕ) * (L y (i-1) - L y i) * (L y i + J * P y i))
    (fun i => (((i:ℕ):ℝ)-1) * L y (i-2) * P y (i-1) - (i:ℕ) * L y (i-1) * P y i) with hF
  have clipBL : ∀ (a : ℝ), 0 ≤ a → ∀ i : I, ∃ K : ℝ≥0, LipschitzWith K (fun y : I → ℝ => clip a (y i)) := by
    intro a a0 i
    exact ⟨_, ((LipschitzWith.eval i).min_const a).const_max 0⟩
  -- the field is bounded and Lipschitz on boxes of clipped coordinates
  let BL : ((I → ℝ) → ℝ) → Prop := fun f => (∃ K : ℝ≥0, LipschitzWith K f) ∧ ∃ C, ∀ x, |f x| ≤ C
  have bc : ∀ c : ℝ, BL (fun _ => c) := fun c => ⟨⟨0, LipschitzWith.const c⟩, |c|, fun _ => le_rfl⟩
  have badd : ∀ f f', BL f → BL f' → BL (fun x => f x + f' x) := by
    rintro f f' ⟨⟨K, hK⟩, C, hC⟩ ⟨⟨K', hK'⟩, C', hC'⟩
    exact ⟨⟨_, hK.add hK'⟩, C+C', fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hC' x))⟩
  have bmul : ∀ f f', BL f → BL f' → BL (fun x => f x * f' x) := by
    rintro f f' ⟨⟨K, hK⟩, C, hC⟩ ⟨⟨K', hK'⟩, C', hC'⟩
    have C0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    have C0' : 0 ≤ C' := (abs_nonneg _).trans (hC' 0)
    refine ⟨⟨C.toNNReal * K' + C'.toNNReal * K, LipschitzWith.of_dist_le_mul fun x y => ?_⟩, C*C',
      fun x => by rw [abs_mul]; exact mul_le_mul (hC x) (hC' x) (abs_nonneg _) C0⟩
    have a := hK.dist_le_mul x y
    have b := hK'.dist_le_mul x y
    rw [Real.dist_eq] at a b ⊢
    have e : f x * f' x - f y * f' y = f x * (f' x - f' y) + f' y * (f x - f y) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have p := mul_le_mul (hC x) b (abs_nonneg _) C0
    have q := mul_le_mul (hC' y) a (abs_nonneg _) C0'
    push_cast
    rw [Real.coe_toNNReal _ C0, Real.coe_toNNReal _ C0']
    linarith
  have bsub : ∀ f f', BL f → BL f' → BL (fun x => f x - f' x) := fun f f' h h' => by
    have := badd _ _ h (bmul _ _ (bc (-1)) h')
    simpa only [neg_one_mul, ← sub_eq_add_neg] using this
  have bclip : ∀ (a : ℝ), 0 ≤ a → ∀ i : I, BL (fun y => clip a (y i)) := fun a a0 i =>
    ⟨clipBL a a0 i, a, fun y => by rw [abs_of_nonneg (clip_nonneg _ _)]; exact clip_le a0 _⟩
  have bL : ∀ n, BL (fun y => L y n) := fun n => by
    simp only [hL]; split
    · exact bclip A A0 _
    · exact bc 0
  have bP : ∀ n, BL (fun y => P y n) := fun n => by
    simp only [hP]; split
    · exact bclip 1 zero_le_one _
    · exact bc 0
  have bF : ∀ i, BL (fun y => F y i) := by
    rintro (i | i)
    · simp only [hF, Sum.elim_inl]
      refine badd _ _ ?_ (bmul _ _ (bmul _ _ (bc _) (bsub _ _ (bL _) (bL _)))
        (badd _ _ (bL _) (bmul _ _ (bc _) (bP _))))
      have := bmul _ _ (bc (-1/2)) (bmul _ _ (bL i) (bL i))
      convert this using 2 with y
      ring
    · simp only [hF, Sum.elim_inr]
      exact bsub _ _ (bmul _ _ (bmul _ _ (bc _) (bL _)) (bP _)) (bmul _ _ (bmul _ _ (bc _) (bL _)) (bP _))
  -- solve
  choose K hK using fun i => (bF i).1
  choose C hC using fun i => (bF i).2
  have Flip : LipschitzWith (∑ i, K i) F := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    refine (dist_pi_le_iff (by positivity)).2 fun i => ((hK i).dist_le_mul x y).trans ?_
    have le : K i ≤ ∑ j, K j := Finset.single_le_sum (f := K) (by intros; positivity) (Finset.mem_univ i)
    exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 le) dist_nonneg
  have C0 : ∀ i, 0 ≤ C i := fun i => (abs_nonneg _).trans (hC i 0)
  have Fb : ∀ y, ‖F y‖ ≤ (∑ i, C i).toNNReal := fun y => by
    rw [Real.coe_toNNReal _ (sum_nonneg fun i _ => C0 i)]
    refine (pi_norm_le_iff_of_nonneg (sum_nonneg fun i _ => C0 i)).2 fun i => ?_
    exact (hC i y).trans (single_le_sum (fun i _ => C0 i) (Finset.mem_univ i))
  set y0 : I → ℝ := Sum.elim (fun i => g ((i:ℕ)/M))
    (fun i => (g ((((i:ℕ):ℝ)-1)/M) - g ((i:ℕ)/M))/(A - B)) with hy0
  have pl : IsPicardLindelof (fun _ : ℝ => F) (tmin := 0) (tmax := S) ⟨0, le_rfl, S0⟩ y0
      ((∑ i, C i).toNNReal * S.toNNReal) 0 (∑ i, C i).toNNReal (∑ i, K i) := by
    refine ⟨fun t _ => Flip.lipschitzOnWith, fun x _ => continuousOn_const, fun t _ x _ => Fb x, ?_⟩
    simp [Real.coe_toNNReal _ S0, max_eq_left S0]
  obtain ⟨u, u0, ud⟩ := IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀ pl
  have ud' : ∀ i, ∀ t ∈ Icc 0 S, HasDerivWithinAt (fun t => u t i) (F (u t) i) (Icc 0 S) t :=
    fun i t ht => hasDerivWithinAt_pi.1 (ud t ht) i
  have z : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl, S0⟩
  have Ln : ∀ y n, 0 ≤ L y n := fun y n => by
    simp only [hL]; split
    · exact clip_nonneg _ _
    · exact le_rfl
  have Pn : ∀ y n, 0 ≤ P y n := fun y n => by
    simp only [hP]; split
    · exact clip_nonneg _ _
    · exact le_rfl
  have LA : ∀ y n, L y n ≤ A := fun y n => by
    simp only [hL]; split
    · exact clip_le A0 _
    · exact A0
  have Le : ∀ y (i : Fin (M+1)), L y i = clip A (y (Sum.inl i)) := fun y i => by simp only [hL, dif_pos i.2]
  have Pe : ∀ y (i : Fin (M+1)), P y i = clip 1 (y (Sum.inr i)) := fun y i => by simp only [hP, dif_pos i.2]
  have gm : ∀ i : Fin (M+1), (((i:ℕ):ℝ)/M) ∈ Icc (0:ℝ) 1 := fun i => mem01 (Nat.lt_succ_iff.1 i.2)
  have gA : ∀ i : Fin (M+1), 0 ≤ g ((i:ℕ)/M) ∧ g ((i:ℕ)/M) ≤ A := fun i =>
    ⟨D.B0.trans (D.low _ (gm i)), D.anti ⟨le_rfl, zero_le_one⟩ (gm i) (gm i).1⟩
  have gstepdown : ∀ n, 1 ≤ n → n ≤ M → g ((n:ℝ)/M) ≤ g (((n:ℝ)-1)/M) := fun n n1 nM => by
    rw [← pred_cast n1]
    exact D.anti (mem01 (by omega)) (mem01 nM)
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) (Nat.cast_nonneg _))
  -- bounds
  have lam0 : ∀ i : Fin (M+1), ∀ t ∈ Icc 0 S, 0 ≤ u t (Sum.inl i) := by
    intro i
    refine nonneg_of (Q := fun _ => 0) (ud' (Sum.inl i))
      (by rw [u0]; exact (gA i).1) continuousOn_const (fun t ht neg => ?_)
    have e : L (u t) i = 0 := by rw [Le]; exact clip_neg neg.le
    simp only [hF, Sum.elim_inl, neg_zero, zero_mul, e]
    have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (i:ℕ)) (Ln (u t) (i-1)))
      (mul_nonneg J0 (Pn (u t) i))
    linear_combination this
  have lamA : ∀ i : Fin (M+1), ∀ t ∈ Icc 0 S, 0 ≤ A - u t (Sum.inl i) := by
    intro i
    refine nonneg_of (Q := fun _ => 0) (fun t ht => (ud' (Sum.inl i) t ht).const_sub A)
      (by rw [u0]; exact sub_nonneg.2 (gA i).2) continuousOn_const (fun t ht neg => ?_)
    have e : L (u t) i = A := by rw [Le]; exact clip_top A0 (by linarith)
    simp only [hF, Sum.elim_inl, neg_zero, zero_mul, e]
    have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (i:ℕ)) (sub_nonneg.2 (LA (u t) (i-1))))
      (add_nonneg A0 (mul_nonneg J0 (Pn (u t) i)))
    nlinarith [sq_nonneg A]
  have pinit : ∀ i : Fin (M+1), 1 ≤ (i:ℕ) → 0 ≤ u 0 (Sum.inr i) := fun i i1 => by
    rw [u0]; simp only [hy0, Sum.elim_inr]
    exact div_nonneg (sub_nonneg.2 (gstepdown i i1 (Nat.lt_succ_iff.1 i.2))) (by linarith [D.gap])
  have p0 : ∀ i : Fin (M+1), 1 ≤ (i:ℕ) → ∀ t ∈ Icc 0 S, 0 ≤ u t (Sum.inr i) := by
    intro i i1
    refine nonneg_of (Q := fun _ => 0) (ud' (Sum.inr i)) (pinit i i1) continuousOn_const (fun t ht neg => ?_)
    have e : P (u t) i = 0 := by rw [Pe]; exact clip_neg neg.le
    simp only [hF, Sum.elim_inr, neg_zero, zero_mul, e, mul_zero, sub_zero]
    have a : (0:ℝ) ≤ ((i:ℕ):ℝ)-1 := by
      have : (1:ℝ) ≤ (i:ℕ) := by exact_mod_cast i1
      linarith
    exact mul_nonneg (mul_nonneg a (Ln _ _)) (Pn _ _)
  set lam : ℕ → ℝ → ℝ := fun n t => if h : n < M+1 then u t (Sum.inl ⟨n, h⟩) else 0 with hlam
  set p : ℕ → ℝ → ℝ := fun n t => if h : n < M+1 then u t (Sum.inr ⟨n, h⟩) else 0 with hp
  have Ll : ∀ t ∈ Icc 0 S, ∀ n ≤ M, L (u t) n = lam n t := fun t ht n nM => by
    have c : n < M+1 := by omega
    simp only [hL, hlam, dif_pos c]
    exact clip_id (lam0 ⟨n, c⟩ t ht) (by linarith [lamA ⟨n, c⟩ t ht])
  have p_nn : ∀ t ∈ Icc 0 S, ∀ n, 1 ≤ n → n ≤ M → 0 ≤ p n t := fun t ht n n1 nM => by
    have c : n < M+1 := by omega
    simp only [hp, dif_pos c]
    exact p0 ⟨n, c⟩ n1 t ht
  -- sum of p at most 1
  have pder : ∀ n, 1 ≤ n → n ≤ M → ∀ t ∈ Icc 0 S, HasDerivWithinAt (p n)
      (((n:ℝ)-1) * L (u t) (n-2) * P (u t) (n-1) - n * L (u t) (n-1) * P (u t) n) (Icc 0 S) t := by
    intro n n1 nM t ht
    have c : n < M+1 := by omega
    have e : p n = fun t => u t (Sum.inr ⟨n, c⟩) := by funext s; simp only [hp, dif_pos c]
    rw [e]
    exact ud' (Sum.inr ⟨n, c⟩) t ht
  have pi0 : ∀ n, 1 ≤ n → n ≤ M → p n 0 = (g (((n:ℝ)-1)/M) - g (n/M))/(A-B) := fun n n1 nM => by
    have c : n < M+1 := by omega
    simp only [hp, dif_pos c, u0, hy0, Sum.elim_inr]
  have Td : ∀ n ≤ M, ∀ t ∈ Icc 0 S, HasDerivWithinAt (T p n) (n * L (u t) (n-1) * P (u t) n) (Icc 0 S) t := by
    intro n
    induction n with
    | zero =>
      intro _ t _
      have : T p 0 = fun _ => (1:ℝ) := funext (T_zero p)
      rw [this]; simpa using (hasDerivWithinAt_const t (Icc 0 S) (1:ℝ))
    | succ n ih =>
      intro nM t ht
      have : T p (n+1) = fun t => T p n t - p (n+1) t := funext (T_succ p n)
      rw [this]
      refine ((ih (by omega) t ht).sub (pder (n+1) (by omega) nM t ht)).congr_deriv ?_
      rw [show n+1-1 = n by omega, show n+1-2 = n-1 by omega]
      push_cast; ring
  have T0 : ∀ n ≤ M, T p n 0 = (g (n/M) - B)/(A-B) := by
    have d : A - B ≠ 0 := by have := D.gap; intro c; linarith
    intro n
    induction n with
    | zero => intro _; rw [T_zero]; simp [← hA, d]
    | succ n ih =>
      intro nM
      rw [T_succ, ih (by omega), pi0 (n+1) (by omega) nM]
      have e : (((n+1 : ℕ):ℝ) - 1) = n := by push_cast; ring
      rw [e]; field_simp; ring
  have p1 : ∀ t ∈ Icc 0 S, ∀ n, 1 ≤ n → n ≤ M → p n t ≤ 1 := fun t ht n n1 nM => by
    have mono := ge_init (Td n nM) (fun s _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Ln _ _)) (Pn _ _))
      0 z t ht ht.1
    have i : 0 ≤ T p n 0 := by
      rw [T0 n nM]
      exact div_nonneg (sub_nonneg.2 (D.low _ (mem01 nM))) (by linarith [D.gap])
    have s : p n t ≤ ∑ k ∈ range n, p (k+1) t := by
      have := single_le_sum (f := fun k => p (k+1) t) (s := range n)
        (fun k hk => p_nn t ht (k+1) (by omega) (by have := mem_range.1 hk; omega))
        (mem_range.2 (show n-1 < n by omega))
      rwa [show n-1+1 = n by omega] at this
    have := i.trans mono
    unfold T at this
    linarith
  have Pp : ∀ t ∈ Icc 0 S, ∀ n, 1 ≤ n → n ≤ M → P (u t) n = p n t := fun t ht n n1 nM => by
    have c : n < M+1 := by omega
    have a := p_nn t ht n n1 nM
    have b := p1 t ht n n1 nM
    simp only [hp, dif_pos c] at a b ⊢
    simp only [hP, dif_pos c]
    exact clip_id a b
  refine ⟨lam, p, ⟨fun n nM t ht => ?_, fun n nM => ?_, fun n n1 nM t ht => ?_, pi0⟩⟩
  · have c : n < M+1 := by omega
    have e : lam n = fun t => u t (Sum.inl ⟨n, c⟩) := by funext s; simp only [hlam, dif_pos c]
    have d := ud' (Sum.inl ⟨n, c⟩) t ht
    rw [← e] at d
    refine d.congr_deriv ?_
    simp only [hF, Sum.elim_inl]
    rcases Nat.eq_zero_or_pos n with c0 | c0
    · subst c0
      simp only [Nat.cast_zero, zero_mul, add_zero, Ll t ht 0 (Nat.zero_le _)]
    · rw [Ll t ht n nM, Ll t ht (n-1) (by omega), Pp t ht n c0 nM, ← hA]
  · have c : n < M+1 := by omega
    simp only [hlam, dif_pos c, u0, hy0, Sum.elim_inl]
  · refine (pder n n1 nM t ht).congr_deriv ?_
    rw [Ll t ht (n-1) (by omega), Pp t ht n n1 nM]
    rcases Nat.eq_or_lt_of_le n1 with c | c
    · rw [← c]; simp
    · rw [Ll t ht (n-2) (by omega), Pp t ht (n-1) (by omega) (by omega)]

/-- **Values**, both costs, at s = 1, together with the existence of the solution -/
theorem values {d M : ℕ} (d2 : 2 ≤ d) :
    (4 * Astep d ≤ M →
      (∃ lam p : ℕ → ℝ → ℝ, Sys (1/d) 1 1 (gstep (Astep d)) M lam p) ∧
      ∀ lam p : ℕ → ℝ → ℝ, Sys (1/d) 1 1 (gstep (Astep d)) M lam p → ∀ n ≤ M, 1.99 ≤ lam n 1) ∧
    (8 * Asm d ≤ M →
      (∃ lam p : ℕ → ℝ → ℝ, Sys (1/d) 1 1 (gsm (Asm d)) M lam p) ∧
      ∀ lam p : ℕ → ℝ → ℝ, Sys (1/d) 1 1 (gsm (Asm d)) M lam p → ∀ n ≤ M, 1.99 ≤ lam n 1) := by
  have one : (1:ℝ) ∈ Icc (1/2:ℝ) 1 := ⟨by norm_num, le_rfl⟩
  refine ⟨fun hM => ⟨?_, fun lam p h n nM => ?_⟩, fun hM => ⟨?_, fun lam p h n nM => ?_⟩⟩
  · exact exists_sys (data_step (beta_d d2).1 (beta_d d2).2 (by linarith [Astep_ge d2])) M zero_le_one
  · exact Z_one.trans (values_step d2 hM h n nM 1 one)
  · exact exists_sys (data_sm (beta_d d2).1 (beta_d d2).2 (by linarith [Asm_ge d2])) M zero_le_one
  · exact Z_one.trans (values_smooth d2 hM h n nM 1 one)

end MZ

#print axioms MZ.lemma1
#print axioms MZ.Sys.boundP
#print axioms MZ.theorem1
#print axioms MZ.values_step
#print axioms MZ.values_smooth
#print axioms MZ.values
