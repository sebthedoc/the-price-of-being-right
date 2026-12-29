/- FIN.lean: MAIN5.md, sections 5.1 to 5.3 (finite M): Lemma 1 for the split cost with beta >= 0, the game,
equations (2), (3), Lemmas 2, 3, 4 and identity (4). Imports L9's GENG (the Nash system). -/
import GENG

set_option linter.all false
set_option maxHeartbeats 800000

namespace FIN

open Set Real Exit
open scoped Topology

/-! ## 0. Scalar tools -/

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

/-- nonpositive derivative: the function does not increase -/
lemma le_init {S : ℝ} {y y' : ℝ → ℝ} (hy : ∀ t ∈ Icc 0 S, HasDerivWithinAt y (y' t) (Icc 0 S) t)
    (h : ∀ t ∈ Icc 0 S, y' t ≤ 0) : ∀ t ∈ Icc 0 S, y t ≤ y 0 := by
  intro t ht
  have := le_zero_of_deriv (a := 0) (b := S) (C := 0) (v := fun s => y s - y 0) (v' := y')
    (fun s hs => (hy s hs).sub_const _) (by simp) (fun s hs _ => by simpa using h s hs) t ht
  linarith

/-- the function that is f on [0,S], extended by constants -/
noncomputable def ext (S : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := f (max 0 (min t S))

lemma ext_eq {S t : ℝ} (f : ℝ → ℝ) (ht : t ∈ Icc 0 S) : ext S f t = f t := by
  unfold ext; rw [min_eq_left ht.2, max_eq_right ht.1]

lemma ext_cont {S : ℝ} (S0 : 0 ≤ S) {f : ℝ → ℝ} (h : ContinuousOn f (Icc 0 S)) : Continuous (ext S f) :=
  h.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
    fun t => ⟨le_max_left _ _, max_le S0 (min_le_right _ _)⟩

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

/-- y' = -k y^2 + b y + s with k > 0, s >= 0, y(0) >= 0 has a solution on [0,S], and it is >= 0 -/
lemma riccati {k S y0 : ℝ} {b s : ℝ → ℝ} (k0 : 0 < k) (S0 : 0 ≤ S) (y00 : 0 ≤ y0) (bc : Continuous b)
    (sc : Continuous s) (sn : ∀ t, 0 ≤ s t) :
    ∃ y : ℝ → ℝ, y 0 = y0 ∧ ∀ t ∈ Icc 0 S, HasDerivWithinAt y (-k * (y t)^2 + b t * y t + s t) (Icc 0 S) t := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn bc.continuousOn (s := Icc 0 S)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn sc.continuousOn (s := Icc 0 S)
  have z : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl, S0⟩
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 z)
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 z)
  set K := y0 + 1 + (B + C)/k with hK
  have q0 : 0 ≤ (B+C)/k := div_nonneg (by linarith) k0.le
  have K1 : 1 ≤ K := by linarith
  have K0 : 0 ≤ K := by linarith
  set cl : ℝ → ℝ := fun y => max 0 (min y K) with hcl
  have cl0 : ∀ y, 0 ≤ cl y := fun y => le_max_left _ _
  have clK : ∀ y, cl y ≤ K := fun y => max_le K0 (min_le_right _ _)
  have cll : LipschitzWith 1 cl := (LipschitzWith.id.min_const K).const_max 0
  set F : ℝ → ℝ → ℝ := fun t y => -k * (cl y)^2 + b t * cl y + s t with hF
  set L := k * K^2 + B * K + C with hL
  have L0 : 0 ≤ L := by positivity
  have Fb : ∀ t ∈ Icc 0 S, ∀ y, ‖F t y‖ ≤ L := by
    intro t ht y
    have b1 := hB t ht
    have c1 := hC t ht
    rw [Real.norm_eq_abs] at b1 c1 ⊢
    have sq : (cl y)^2 ≤ K^2 := pow_le_pow_left₀ (cl0 y) (clK y) 2
    have h1 : |(-k) * (cl y)^2| ≤ k * K^2 := by
      rw [abs_mul, abs_neg, abs_of_pos k0, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left sq k0.le
    have h2 : |b t * cl y| ≤ B * K := by
      rw [abs_mul, abs_of_nonneg (cl0 y)]
      exact mul_le_mul b1 (clK y) (cl0 y) B0
    calc |F t y| ≤ |(-k) * (cl y)^2| + |b t * cl y| + |s t| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ L := by rw [hL]; linarith
  set Lp : ℝ := 2 * k * K + B with hLp
  have Lp0 : 0 ≤ Lp := by positivity
  have Fl : ∀ t ∈ Icc 0 S, LipschitzWith Lp.toNNReal (F t) := by
    intro t ht
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ Lp0, Real.dist_eq, Real.dist_eq]
    have d : |cl x - cl y| ≤ |x - y| := by
      have := cll.dist_le_mul x y
      rwa [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at this
    have e : F t x - F t y = (b t - k * (cl x + cl y)) * (cl x - cl y) := by simp only [hF]; ring
    rw [e, abs_mul]
    refine mul_le_mul ?_ d (abs_nonneg _) Lp0
    have b1 := hB t ht
    rw [Real.norm_eq_abs] at b1
    have a0 : 0 ≤ k * (cl x + cl y) := mul_nonneg k0.le (add_nonneg (cl0 x) (cl0 y))
    have a1 : k * (cl x + cl y) ≤ k * (K + K) := mul_le_mul_of_nonneg_left (add_le_add (clK x) (clK y)) k0.le
    rw [abs_le] at b1 ⊢
    rw [hLp]; constructor <;> linarith [b1.1, b1.2]
  have pl : IsPicardLindelof F (tmin := 0) (tmax := S) ⟨0, z⟩ y0 (L.toNNReal * S.toNNReal) 0 L.toNNReal
      Lp.toNNReal := by
    refine ⟨fun t ht => (Fl t ht).lipschitzOnWith, fun x _ => ?_, fun t ht x _ => ?_, ?_⟩
    · exact ((continuous_const.add (bc.mul continuous_const)).add sc).continuousOn
    · rw [Real.coe_toNNReal _ L0]; exact Fb t ht x
    · simp [Real.coe_toNNReal _ S0, max_eq_left S0]
  obtain ⟨u, u0, ud⟩ := IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀ pl
  have low : ∀ t ∈ Icc 0 S, 0 ≤ u t := by
    refine nonneg_of (Q := fun _ => 0) ud (by rw [u0]; exact y00) continuousOn_const (fun t ht neg => ?_)
    have e : cl (u t) = 0 := max_eq_left ((min_le_left _ _).trans neg.le)
    have := sn t
    simp only [hF, e, neg_zero, zero_mul]
    linarith
  have high : ∀ t ∈ Icc 0 S, u t ≤ K := by
    have := le_zero_of_deriv (a := 0) (b := S) (C := 0) (v := fun t => u t - K) (v' := fun t => F t (u t))
      (fun t ht => (ud t ht).sub_const K) (by rw [u0]; linarith) (fun t ht pos => ?_)
    · intro t ht; linarith [this t ht]
    have e : cl (u t) = K := by
      simp only [hcl]
      rw [min_eq_right (by linarith), max_eq_right K0]
    have b1 := hB t ht
    have c1 := hC t ht
    rw [Real.norm_eq_abs] at b1 c1
    have h1 : b t * K ≤ B * K := mul_le_mul_of_nonneg_right ((le_abs_self _).trans b1) K0
    have h2 : s t ≤ C * K := ((le_abs_self _).trans c1).trans (le_mul_of_one_le_right C0 K1)
    have h3 : B + C ≤ k * K := by
      have : k * ((B+C)/k) = B + C := by field_simp
      have := mul_le_mul_of_nonneg_left (show (B+C)/k ≤ K by linarith) k0.le
      linarith
    have h4 := mul_le_mul_of_nonneg_right h3 K0
    rw [zero_mul]
    simp only [hF, e]
    nlinarith
  refine ⟨u, u0, fun t ht => ?_⟩
  refine (ud t ht).congr_deriv ?_
  have e : cl (u t) = u t := by
    simp only [hcl]
    rw [min_eq_left (high t ht), max_eq_right (low t ht)]
  simp only [hF, e]

/-! ## 1. The data and the one-way system (1) -/

/-- g is positive, nonincreasing and C^1 on [0,1] -/
structure Data (g g' : ℝ → ℝ) : Prop where
  pos : ∀ y ∈ Icc (0:ℝ) 1, 0 < g y
  anti : AntitoneOn g (Icc 0 1)
  der : ∀ y ∈ Icc (0:ℝ) 1, HasDerivWithinAt g (g' y) (Icc 0 1) y
  dcont : ContinuousOn g' (Icc 0 1)

/-- g(x_i), x_i = i/M -/
noncomputable def gi (g : ℝ → ℝ) (M i : ℕ) : ℝ := g ((i:ℝ)/M)
/-- D_i = g(x_i) - g(x_(i+1)) -/
noncomputable def D (g : ℝ → ℝ) (M i : ℕ) : ℝ := gi g M i - gi g M (i+1)

/-- p_i = W_i - V_i -/
def pp (V W : ℕ → ℝ → ℝ) (i : ℕ) (t : ℝ) : ℝ := W i t - V i t

/-- the one-way system (1) on [0,S] for the indices i <= K, data g(i/M); i counts the OTHER players in state S -/
structure Part (β S : ℝ) (g : ℝ → ℝ) (M K : ℕ) (V W : ℕ → ℝ → ℝ) : Prop where
  Veq : ∀ i ≤ K, ∀ t ∈ Icc 0 S, HasDerivWithinAt (V i)
    ((i:ℝ) * pp V W (i-1) t * (V (i-1) t - V i t)) (Icc 0 S) t
  Weq : ∀ i ≤ K, ∀ t ∈ Icc 0 S, HasDerivWithinAt (W i)
    (-(pp V W i t)^2/2 + (i:ℝ) * pp V W i t * (W (i-1) t - W i t)) (Icc 0 S) t
  V0 : ∀ i ≤ K, V i 0 = -β * gi g M i
  W0 : ∀ i ≤ K, W i 0 = (1-β) * gi g M i

/-- the whole system (1) -/
abbrev Sys (β S : ℝ) (g : ℝ → ℝ) (M : ℕ) (V W : ℕ → ℝ → ℝ) : Prop := Part β S g M M V W

variable {β S : ℝ} {g g' : ℝ → ℝ} {M K : ℕ} {V W : ℕ → ℝ → ℝ}

lemma mem01 {n : ℕ} (nM : n ≤ M) : (n:ℝ)/M ∈ Icc (0:ℝ) 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast nM) (Nat.cast_nonneg _)⟩
lemma gi_pos (d : Data g g') {n : ℕ} (nM : n ≤ M) : 0 < gi g M n := d.pos _ (mem01 nM)
lemma gi_anti (d : Data g g') {a b : ℕ} (ab : a ≤ b) (bM : b ≤ M) : gi g M b ≤ gi g M a :=
  d.anti (mem01 (ab.trans bM)) (mem01 bM) (div_le_div_of_nonneg_right (by exact_mod_cast ab) (Nat.cast_nonneg _))
lemma D_nonneg (d : Data g g') {i : ℕ} (iM : i+1 ≤ M) : 0 ≤ D g M i := sub_nonneg.2 (gi_anti d (by omega) iM)

/-- the closed equation for p_i -/
lemma p_der (h : Part β S g M K V W) {i : ℕ} (iM : i ≤ K) {t : ℝ} (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (pp V W i) (-(pp V W i t)^2/2 + (i:ℝ) * pp V W i t * (W (i-1) t - W i t)
      - (i:ℝ) * pp V W (i-1) t * (V (i-1) t - V i t)) (Icc 0 S) t :=
  (h.Weq i iM t ht).sub (h.Veq i iM t ht)

lemma p_init (h : Part β S g M K V W) {i : ℕ} (iM : i ≤ K) : pp V W i 0 = gi g M i := by
  unfold pp; rw [h.V0 i iM, h.W0 i iM]; ring

lemma V_cont (h : Part β S g M K V W) {i : ℕ} (iM : i ≤ K) : ContinuousOn (V i) (Icc 0 S) :=
  fun t ht => (h.Veq i iM t ht).continuousWithinAt
lemma p_cont (h : Part β S g M K V W) {i : ℕ} (iM : i ≤ K) : ContinuousOn (pp V W i) (Icc 0 S) :=
  fun t ht => (p_der h iM ht).continuousWithinAt

/-- what is known at the index n: p_n >= Z(t, g(x_n)) > 0, p_n <= p_(n-1), a_(n-1) = V_n - V_(n-1) >= 0 -/
def Good (S : ℝ) (g : ℝ → ℝ) (M : ℕ) (V W : ℕ → ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ t ∈ Icc 0 S, Zt (gi g M n) t ≤ pp V W n t ∧ (1 ≤ n → pp V W n t ≤ pp V W (n-1) t ∧ V (n-1) t ≤ V n t)

lemma Zt_pos {v t : ℝ} (v0 : 0 < v) (t0 : 0 ≤ t) : 0 < Zt v t := by
  have := mul_nonneg v0.le t0
  exact div_pos v0 (by linarith)

lemma Good.pos (G : Good S g M V W n) (d : Data g g') (nM : n ≤ M) {t : ℝ} (ht : t ∈ Icc 0 S) :
    0 < pp V W n t := (Zt_pos (gi_pos d nM) ht.1).trans_le (G t ht).1

/-- a_(n-1) >= 0, from the signs below -/
lemma a_step (d : Data g g') (β0 : 0 ≤ β) (h : Part β S g M K V W) (KM : K ≤ M) {n : ℕ} (n1 : 1 ≤ n) (nK : n ≤ K)
    (ih : ∀ j < n, Good S g M V W j) : ∀ t ∈ Icc 0 S, V (n-1) t ≤ V n t := by
  have nM : n ≤ M := by omega
  have nm : n-1 ≤ K := by omega
  have cast : (((n-1 : ℕ)):ℝ) = (n:ℝ)-1 := by rw [Nat.cast_sub n1]; simp
  have := nonneg_of (y := fun t => V n t - V (n-1) t) (S := S)
    (y' := fun t => (n:ℝ) * pp V W (n-1) t * (V (n-1) t - V n t)
      - ((n-1 : ℕ):ℝ) * pp V W (n-1-1) t * (V (n-1-1) t - V (n-1) t))
    (Q := fun t => (n:ℝ) * pp V W (n-1) t)
    (fun t ht => (h.Veq n nK t ht).sub (h.Veq (n-1) nm t ht))
    (by
      rw [h.V0 n nK, h.V0 (n-1) nm]
      have := mul_le_mul_of_nonneg_left (gi_anti d (show n-1 ≤ n by omega) nM) β0
      linarith)
    (continuousOn_const.mul (p_cont h nm))
    (fun t ht _ => by
      have w : ((n-1 : ℕ):ℝ) * pp V W (n-1-1) t * (V (n-1-1) t - V (n-1) t) ≤ 0 := by
        rcases Nat.eq_or_lt_of_le n1 with c | c
        · rw [← c]; simp
        have p2 := ((ih (n-1-1) (by omega)).pos d (by omega : n-1-1 ≤ M) ht).le
        have a2 := ((ih (n-1) (by omega)) t ht).2 (by omega)
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg _) p2) (sub_nonpos.2 a2.2)
      linarith)
  intro t ht
  exact sub_nonneg.1 (this t ht)

lemma Zmax_cont {v S : ℝ} (v0 : 0 < v) : ContinuousOn (fun t => Zt v (max t 0)) (Icc 0 S) := by
  have c : Continuous (fun t : ℝ => Zt v (max t 0)) := by
    unfold Zt
    refine continuous_const.div ((continuous_const.add ((continuous_const.mul
      (continuous_id.max continuous_const)).div_const 2))) fun t => ?_
    have := mul_nonneg v0.le (le_max_right t 0)
    exact (show (0:ℝ) < 1 + v * max t 0/2 by linarith).ne'
  exact c.continuousOn

/-- **signs**, for every solution of (1) -/
theorem signs (d : Data g g') (β0 : 0 ≤ β) (h : Part β S g M K V W) (KM : K ≤ M) :
    ∀ n ≤ K, Good S g M V W n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro nK
    have nM : n ≤ M := by omega
    have ih : ∀ j < n, Good S g M V W j := fun j jn => IH j jn (by omega)
    rcases Nat.eq_zero_or_pos n with n0 | n1
    · subst n0
      intro t ht
      refine ⟨?_, fun c => absurd c (by omega)⟩
      have v0 := gi_pos d (M := M) (Nat.zero_le M)
      have := nonneg_of (y := fun t => pp V W 0 t - Zt (gi g M 0) t) (S := S)
        (y' := fun t => -(pp V W 0 t)^2/2 - (-(Zt (gi g M 0) t)^2/2))
        (Q := fun t => (pp V W 0 t + Zt (gi g M 0) (max t 0))/2)
        (fun t ht => by
          have a := p_der h (Nat.zero_le K) ht
          simp only [Nat.cast_zero, zero_mul, add_zero, sub_zero] at a
          exact a.sub ((Zt_deriv v0 ht.1).hasDerivWithinAt))
        (by simp [p_init h (Nat.zero_le K), Zt])
        (((p_cont h (Nat.zero_le K)).add (Zmax_cont v0)).div_const 2)
        (fun t ht _ => by
          refine le_of_eq ?_
          rw [max_eq_left ht.1]; ring)
      linarith [this t ht]
    have nm : n-1 ≤ K := by omega
    have a := a_step d β0 h KM n1 nK ih
    have pm : ∀ t ∈ Icc 0 S, 0 < pp V W (n-1) t := fun t ht => (ih (n-1) (by omega)).pos d (by omega) ht
    -- p_n >= 0
    have p0 : ∀ t ∈ Icc 0 S, 0 ≤ pp V W n t := by
      refine nonneg_of (y := pp V W n) (Q := fun t => ((n:ℝ)+1/2) * pp V W n t
          - (n:ℝ) * (pp V W (n-1) t - (V n t - V (n-1) t))) (fun t ht => p_der h nK ht)
        (by rw [p_init h nK]; exact (gi_pos d nM).le)
        ((continuousOn_const.mul (p_cont h nK)).sub
          (continuousOn_const.mul ((p_cont h nm).sub ((V_cont h nK).sub (V_cont h nm))))) (fun t ht _ => ?_)
      have w : 0 ≤ (n:ℝ) * pp V W (n-1) t * (V n t - V (n-1) t) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pm t ht).le) (sub_nonneg.2 (a t ht))
      refine le_of_sub_nonneg (le_of_le_of_eq w ?_)
      unfold pp; ring
    -- delta_n >= 0
    have cast : (((n-1 : ℕ)):ℝ) = (n:ℝ)-1 := by rw [Nat.cast_sub n1]; simp
    have dl : ∀ t ∈ Icc 0 S, pp V W n t ≤ pp V W (n-1) t := by
      have := nonneg_of (y := fun t => pp V W (n-1) t - pp V W n t) (S := S)
        (Q := fun t => (n:ℝ) * (pp V W n t + (V n t - V (n-1) t)) + (pp V W n t + pp V W (n-1) t)/2)
        (fun t ht => (p_der h nm ht).sub (p_der h nK ht))
        (by
          rw [p_init h nK, p_init h nm]
          exact sub_nonneg.2 (gi_anti d (by omega) nM))
        ((continuousOn_const.mul ((p_cont h nK).add ((V_cont h nK).sub (V_cont h nm)))).add
          (((p_cont h nK).add (p_cont h nm)).div_const 2))
        (fun t ht _ => by
          have w : 0 ≤ ((n-1 : ℕ):ℝ) * (pp V W (n-1-1) t - pp V W (n-1) t)
              * (pp V W (n-1) t + (V (n-1) t - V (n-1-1) t)) := by
            rcases Nat.eq_or_lt_of_le n1 with c | c
            · rw [← c]; simp
            have g1 := ((ih (n-1) (by omega)) t ht).2 (by omega)
            exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 g1.1))
              (add_nonneg (pm t ht).le (sub_nonneg.2 g1.2))
          refine le_of_sub_nonneg (le_of_le_of_eq w ?_)
          unfold pp; ring)
      intro t ht
      exact sub_nonneg.1 (this t ht)
    intro t ht
    refine ⟨?_, fun _ => ⟨dl t ht, a t ht⟩⟩
    have v0 := gi_pos d nM
    have Zc : ContinuousOn (fun t => Zt (gi g M n) (max t 0)) (Icc 0 S) := Zmax_cont v0
    have := nonneg_of (y := fun t => pp V W n t - Zt (gi g M n) t) (S := S)
      (Q := fun t => (pp V W n t + Zt (gi g M n) (max t 0))/2)
      (fun t ht => (p_der h nK ht).sub ((Zt_deriv v0 ht.1).hasDerivWithinAt))
      (by simp [p_init h nK, Zt])
      (((p_cont h nK).add Zc).div_const 2)
      (fun t ht _ => by
        have w : 0 ≤ (n:ℝ) * (pp V W (n-1) t - pp V W n t) * (pp V W n t + (V n t - V (n-1) t)) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (dl t ht)))
            (add_nonneg (p0 t ht) (sub_nonneg.2 (a t ht)))
        rw [max_eq_left ht.1]
        refine le_of_sub_nonneg (le_of_le_of_eq w ?_)
        unfold pp; ring)
    linarith [this t ht]

/-- **Lemma 1**, bounds: Z(t,g(1)) <= p_i <= p_0 = Z(t,g(0)) -/
theorem p_bounds (d : Data g g') (β0 : 0 ≤ β) (h : Part β S g M K V W) (KM : K ≤ M) {n : ℕ} (nK : n ≤ K) {t : ℝ}
    (ht : t ∈ Icc 0 S) : Zt (g 1) t ≤ pp V W n t ∧ pp V W n t ≤ Zt (g 0) t ∧ 0 < pp V W n t := by
  have G := signs d β0 h KM
  have nM : n ≤ M := by omega
  have g1 : 0 < g 1 := d.pos 1 ⟨zero_le_one, le_rfl⟩
  have le1 : g 1 ≤ gi g M n := d.anti (mem01 nM) ⟨zero_le_one, le_rfl⟩ (mem01 nM).2
  have low := (G n nK t ht).1
  have low1 : Zt (g 1) t ≤ Zt (gi g M n) t := by
    unfold Zt
    have v0 := gi_pos d nM
    have a := mul_nonneg g1.le ht.1
    have b := mul_nonneg v0.le ht.1
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  refine ⟨low1.trans low, ?_, (Zt_pos g1 ht.1).trans_le (low1.trans low)⟩
  have down : ∀ n ≤ K, pp V W n t ≤ pp V W 0 t := by
    intro n
    induction n with
    | zero => intro _; exact le_rfl
    | succ n ih =>
      intro nK
      have := ((G (n+1) nK t ht).2 (by omega)).1
      rw [Nat.add_sub_cancel] at this
      exact this.trans (ih (by omega))
  refine (down n nK).trans ?_
  -- p_0 = Z(t,g(0))
  have v0 := gi_pos d (M := M) (Nat.zero_le M)
  have e0 : gi g M 0 = g 0 := by simp [gi]
  have Zc : ContinuousOn (fun t => Zt (gi g M 0) (max t 0)) (Icc 0 S) := Zmax_cont v0
  have := nonneg_of (y := fun t => Zt (gi g M 0) t - pp V W 0 t) (S := S)
    (y' := fun t => -(Zt (gi g M 0) t)^2/2 - (-(pp V W 0 t)^2/2))
    (Q := fun t => (pp V W 0 t + Zt (gi g M 0) (max t 0))/2)
    (fun t ht => by
      have a := p_der h (Nat.zero_le K) ht
      simp only [Nat.cast_zero, zero_mul, add_zero, sub_zero] at a
      exact ((Zt_deriv v0 ht.1).hasDerivWithinAt).sub a)
    (by simp [p_init h (Nat.zero_le K), Zt])
    (((p_cont h (Nat.zero_le K)).add Zc).div_const 2)
    (fun t ht _ => by
      refine le_of_eq ?_
      rw [max_eq_left ht.1]; ring)
  have := this t ht
  rw [e0] at this
  linarith

/-- **Lemma 1**: V nondecreasing in i and -beta g(0) <= V_i <= 0 -/
theorem V_bounds (d : Data g g') (β0 : 0 ≤ β) (h : Part β S g M K V W) (KM : K ≤ M) {t : ℝ} (ht : t ∈ Icc 0 S) :
    (∀ i j, i ≤ j → j ≤ K → V i t ≤ V j t) ∧ ∀ i ≤ K, -(β * g 0) ≤ V i t ∧ V i t ≤ 0 := by
  have G := signs d β0 h KM
  have mono : ∀ i j, i ≤ j → j ≤ K → V i t ≤ V j t := by
    intro i j ij
    induction j, ij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j _ ih =>
      intro jM
      have := ((G (j+1) jM t ht).2 (by omega)).2
      rw [Nat.add_sub_cancel] at this
      exact (ih (by omega)).trans this
  have S0 : 0 ≤ S := ht.1.trans ht.2
  -- V_0 is constant
  have v0 : V 0 t = -β * g 0 := by
    have d0 : ∀ t ∈ Icc 0 S, HasDerivWithinAt (V 0) 0 (Icc 0 S) t := fun t ht => by
      have := h.Veq 0 (Nat.zero_le K) t ht
      simpa using this
    have a := le_init d0 (fun _ _ => le_rfl) t ht
    have b := le_init (y := fun t => -V 0 t) (y' := fun _ => 0) (fun t ht => by simpa using (d0 t ht).fun_neg)
      (fun _ _ => le_rfl) t ht
    have e := h.V0 0 (Nat.zero_le K)
    have e0 : gi g M 0 = g 0 := by simp [gi]
    rw [e0] at e
    linarith
  -- V_i <= 0
  have neg : ∀ i ≤ K, ∀ t ∈ Icc 0 S, V i t ≤ 0 := by
    intro i
    induction i with
    | zero =>
      intro _ t ht
      have d0 : ∀ t ∈ Icc 0 S, HasDerivWithinAt (V 0) 0 (Icc 0 S) t := fun t ht => by
        have := h.Veq 0 (Nat.zero_le K) t ht
        simpa using this
      have a := le_init d0 (fun _ _ => le_rfl) t ht
      rw [h.V0 0 (Nat.zero_le K)] at a
      have := mul_nonneg β0 (gi_pos d (M := M) (Nat.zero_le M)).le
      linarith
    | succ i ih =>
      intro iM
      have := le_zero_of_deriv (a := 0) (b := S) (C := 0) (v := V (i+1))
        (v' := fun t => ((i+1 : ℕ):ℝ) * pp V W i t * (V i t - V (i+1) t))
        (fun t ht => by simpa only [Nat.add_sub_cancel] using h.Veq (i+1) iM t ht)
        (by
          rw [h.V0 (i+1) iM]
          have := mul_nonneg β0 (gi_pos d (M := M) (show i+1 ≤ M by omega)).le
          linarith)
        (fun t ht pos => by
          rw [zero_mul]
          have p := (p_bounds d β0 h KM (show i ≤ K by omega) ht).2.2
          have v := ih (by omega) t ht
          exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg _) p.le) (by linarith))
      exact this
  refine ⟨mono, fun i iM => ⟨?_, neg i iM t ht⟩⟩
  have := mono 0 i (Nat.zero_le i) iM
  rw [v0] at this
  linarith

/-- **existence** of the solution of (1) -/
theorem exists_sys (d : Data g g') (β0 : 0 ≤ β) (S0 : 0 ≤ S) (M : ℕ) : ∃ V W, Sys β S g M V W := by
  have step : ∀ k ≤ M, ∃ V W : ℕ → ℝ → ℝ, Part β S g M k V W := by
    intro k
    induction k with
    | zero =>
      intro _
      have v0 := gi_pos d (M := M) (Nat.zero_le M)
      refine ⟨fun _ _ => -β * gi g M 0, fun _ t => -β * gi g M 0 + Zt (gi g M 0) t, ?_, ?_, ?_, ?_⟩
      · intro i hi t _
        rw [Nat.le_zero.1 hi]
        simpa using hasDerivWithinAt_const t (Icc 0 S) (-β * gi g M 0)
      · intro i hi t ht
        rw [Nat.le_zero.1 hi]
        have := (Zt_deriv v0 ht.1).hasDerivWithinAt.const_add (s := Icc 0 S) (-β * gi g M 0)
        refine this.congr_deriv ?_
        simp [pp]
      · intro i hi; rw [Nat.le_zero.1 hi]
      · intro i hi; rw [Nat.le_zero.1 hi]; simp [Zt]; ring
    | succ k ih =>
      intro kM
      obtain ⟨V, W, h⟩ := ih (by omega)
      have kk : k ≤ M := by omega
      set P := ext S (pp V W k) with hP
      set U := ext S (V k) with hU
      have Pc : Continuous P := ext_cont S0 (p_cont h le_rfl)
      have Uc : Continuous U := ext_cont S0 (V_cont h le_rfl)
      have Pe : ∀ t ∈ Icc 0 S, P t = pp V W k t := fun t ht => ext_eq _ ht
      have Ue : ∀ t ∈ Icc 0 S, U t = V k t := fun t ht => ext_eq _ ht
      have Pp : ∀ t ∈ Icc 0 S, 0 ≤ P t := fun t ht => by
        rw [Pe t ht]; exact (p_bounds d β0 h kk le_rfl ht).2.2.le
      set c : ℝ := ((k+1 : ℕ):ℝ) with hc
      have c0 : 0 ≤ c := Nat.cast_nonneg _
      set Q : ℝ → ℝ := fun t => max (P t) 0 with hQ
      have Qc : Continuous Q := Pc.max continuous_const
      have Qe : ∀ t ∈ Icc 0 S, Q t = pp V W k t := fun t ht => by
        rw [hQ]; simp only []; rw [max_eq_left (Pp t ht), Pe t ht]
      set Vn := lsol (fun t => c * Q t) (fun t => c * Q t * U t) (-β * gi g M (k+1)) with hVn
      have Vnd : ∀ t, HasDerivAt Vn (c * Q t * U t - c * Q t * Vn t) t := fun t =>
        lsol_der (continuous_const.mul Qc) ((continuous_const.mul Qc).mul Uc) _ t
      have Vnc : Continuous Vn := continuous_iff_continuousAt.2 fun t => (Vnd t).continuousAt
      have Vn0 : Vn 0 = -β * gi g M (k+1) := lsol_zero _ _ _
      -- a_k = V_(k+1) - V_k >= 0
      have an : ∀ t ∈ Icc 0 S, 0 ≤ Vn t - V k t := by
        refine nonneg_of (y := fun t => Vn t - V k t) (Q := fun t => c * Q t)
          (fun t ht => ((Vnd t).hasDerivWithinAt).sub (h.Veq k le_rfl t ht)) ?_
          (continuous_const.mul Qc).continuousOn (fun t ht _ => ?_)
        · rw [Vn0, h.V0 k le_rfl]
          have := mul_le_mul_of_nonneg_left (gi_anti d (M := M) (Nat.le_succ k) kM) β0
          linarith
        · have w : (k:ℝ) * pp V W (k-1) t * (V (k-1) t - V k t) ≤ 0 := by
            rcases Nat.eq_zero_or_pos k with c | c
            · rw [c]; simp
            have p2 := (p_bounds d β0 h kk (show k-1 ≤ k by omega) ht).2.2.le
            have a2 := ((signs d β0 h kk k le_rfl) t ht).2 c
            exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg _) p2) (sub_nonpos.2 a2.2)
          rw [Ue t ht]
          have e : c * Q t * V k t - c * Q t * Vn t = -(c * Q t) * (Vn t - V k t) := by ring
          linarith
      set a : ℝ → ℝ := fun t => max (Vn t - U t) 0 with ha
      have ac : Continuous a := (Vnc.sub Uc).max continuous_const
      have ae : ∀ t ∈ Icc 0 S, a t = Vn t - V k t := fun t ht => by
        rw [ha]; simp only []; rw [Ue t ht, max_eq_left (an t ht)]
      obtain ⟨y, y0, yd⟩ := riccati (k := c + 1/2) (S := S) (y0 := gi g M (k+1))
        (b := fun t => c * (Q t - a t)) (s := fun t => c * Q t * a t)
        (by linarith) S0 (gi_pos d kM).le (continuous_const.mul (Qc.sub ac))
        ((continuous_const.mul Qc).mul ac)
        (fun t => mul_nonneg (mul_nonneg c0 (le_max_right _ _)) (le_max_right _ _))
      set V' := Function.update V (k+1) Vn with hV'
      set W' := Function.update W (k+1) (fun t => y t + Vn t) with hW'
      have oV : ∀ i ≤ k, V' i = V i := fun i hi => Function.update_of_ne (by omega) _ _
      have oW : ∀ i ≤ k, W' i = W i := fun i hi => Function.update_of_ne (by omega) _ _
      have op : ∀ i ≤ k, ∀ t, pp V' W' i t = pp V W i t := fun i hi t => by
        unfold pp; rw [oV i hi, oW i hi]
      have nV : V' (k+1) = Vn := Function.update_self _ _ _
      have nW : W' (k+1) = fun t => y t + Vn t := Function.update_self _ _ _
      have np : ∀ t, pp V' W' (k+1) t = y t := fun t => by unfold pp; rw [nV, nW]; simp
      have split : ∀ i ≤ k+1, i ≤ k ∨ i = k+1 := fun i hi => by omega
      refine ⟨V', W', ?_, ?_, ?_, ?_⟩
      · intro i hi t ht
        rcases split i hi with c1 | c1
        · have e : (i:ℝ) * pp V' W' (i-1) t * (V' (i-1) t - V' i t)
              = (i:ℝ) * pp V W (i-1) t * (V (i-1) t - V i t) := by
            rw [op (i-1) (by omega), oV (i-1) (by omega), oV i c1]
          rw [e, oV i c1]; exact h.Veq i c1 t ht
        · subst c1
          rw [Nat.add_sub_cancel, op k le_rfl, oV k le_rfl, nV]
          refine ((Vnd t).hasDerivWithinAt).congr_deriv ?_
          rw [Qe t ht, Ue t ht, ← hc]; ring
      · intro i hi t ht
        rcases split i hi with c1 | c1
        · have e : -(pp V' W' i t)^2/2 + (i:ℝ) * pp V' W' i t * (W' (i-1) t - W' i t)
              = -(pp V W i t)^2/2 + (i:ℝ) * pp V W i t * (W (i-1) t - W i t) := by
            rw [op i c1, oW (i-1) (by omega), oW i c1]
          rw [e, oW i c1]; exact h.Weq i c1 t ht
        · subst c1
          rw [Nat.add_sub_cancel, np, oW k le_rfl, nW]
          refine ((yd t ht).add (Vnd t).hasDerivWithinAt).congr_deriv ?_
          have wk : W k t = pp V W k t + V k t := by unfold pp; ring
          simp only []
          rw [Qe t ht, ae t ht, Ue t ht, wk, ← hc]; ring
      · intro i hi
        rcases split i hi with c1 | c1
        · rw [oV i c1]; exact h.V0 i c1
        · subst c1; rw [nV, Vn0]
      · intro i hi
        rcases split i hi with c1 | c1
        · rw [oW i c1]; exact h.W0 i c1
        · subst c1; rw [nW]; simp only []; rw [y0, Vn0]; ring
  exact step M le_rfl

/-! ## 2. The equations (2), (3) and Lemma 2 -/

/-- a_i = V_(i+1) - V_i -/
def av (V : ℕ → ℝ → ℝ) (i : ℕ) (t : ℝ) : ℝ := V (i+1) t - V i t
/-- r_i = W_i - V_(i+1), 0 <= i < M -/
def rv (V W : ℕ → ℝ → ℝ) (i : ℕ) (t : ℝ) : ℝ := W i t - V (i+1) t
/-- e_i = r_(i-1) - r_i, 1 <= i < M -/
def ev (V W : ℕ → ℝ → ℝ) (i : ℕ) (t : ℝ) : ℝ := rv V W (i-1) t - rv V W i t
/-- delta_i = p_(i-1) - p_i -/
def dv (V W : ℕ → ℝ → ℝ) (i : ℕ) (t : ℝ) : ℝ := pp V W (i-1) t - pp V W i t
/-- c_i = 2 a_i - e_i -/
def cv (V W : ℕ → ℝ → ℝ) (i : ℕ) (t : ℝ) : ℝ := 2 * av V i t - ev V W i t
/-- pbar_i = (p_i + p_(i-1))/2 -/
noncomputable def pbar (V W : ℕ → ℝ → ℝ) (i : ℕ) (t : ℝ) : ℝ := (pp V W i t + pp V W (i-1) t)/2
/-- S_i of Lemma 2 -/
noncomputable def Sv (θ : ℝ) (V W : ℕ → ℝ → ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  av V (i-1) t * (pp V W (i-1) t - θ * dv V W i t/2) + av V i t * dv V W i t * (1-θ)/2

lemma r_der (h : Sys β S g M V W) {i : ℕ} (iM : i < M) {t : ℝ} (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (rv V W i)
      ((i:ℝ) * pp V W i t * ev V W i t + pp V W i t * av V i t - (pp V W i t)^2/2) (Icc 0 S) t := by
  refine ((h.Weq i iM.le t ht).sub (h.Veq (i+1) iM t ht)).congr_deriv ?_
  rcases Nat.eq_zero_or_pos i with c | c
  · subst c
    simp [ev, rv, av, pp]; ring
  obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
  simp only [Nat.add_sub_cancel, ev, rv, av, pp]
  push_cast; ring

/-- **equation (2)** -/
theorem eq2 (h : Sys β S g M V W) {i : ℕ} (iM : i < M) {t : ℝ} (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (rv V W i)
      ((i:ℝ)/2 * ((rv V W (i-1) t)^2 - (rv V W i t)^2) + (i:ℝ)/2 * cv V W i t * ev V W i t
        + ((av V i t)^2 - (rv V W i t)^2)/2) (Icc 0 S) t := by
  refine (r_der h iM ht).congr_deriv ?_
  have e : pp V W i t = rv V W i t + av V i t := by unfold pp rv av; ring
  unfold cv
  rw [e, show ev V W i t = rv V W (i-1) t - rv V W i t from rfl]
  ring

/-- **equation (3)** -/
theorem eq3 (h : Sys β S g M V W) {i : ℕ} (i1 : 1 ≤ i) (iM : i < M) {t : ℝ} (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (ev V W i)
      (((i:ℝ)-1) * pp V W (i-1) t * ev V W (i-1) t - ((i:ℝ) * pp V W i t + pbar V W i t) * ev V W i t
        + dv V W i t * (av V (i-1) t + av V i t)/2) (Icc 0 S) t := by
  refine ((r_der h (show i-1 < M by omega) ht).sub (r_der h iM ht)).congr_deriv ?_
  rcases Nat.eq_or_lt_of_le i1 with c | c
  · subst c
    simp only [Nat.sub_self, ev, rv, av, pp, pbar, dv, Nat.zero_sub]
    norm_num; ring
  obtain ⟨j, rfl⟩ : ∃ j, i = j+2 := ⟨i-2, by omega⟩
  have e1 : j+2-1 = j+1 := by omega
  simp only [e1, Nat.add_sub_cancel, ev, rv, av, pp, pbar, dv]
  push_cast; ring

lemma a_der (h : Sys β S g M V W) {i : ℕ} (iM : i < M) {t : ℝ} (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (av V i)
      (-(((i:ℝ)+1) * pp V W i t * av V i t) + (i:ℝ) * pp V W (i-1) t * av V (i-1) t) (Icc 0 S) t := by
  refine ((h.Veq (i+1) iM t ht).sub (h.Veq i iM.le t ht)).congr_deriv ?_
  rcases Nat.eq_zero_or_pos i with c | c
  · subst c; simp [av]; ring
  obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
  simp only [Nat.add_sub_cancel, av]
  push_cast; ring

/-- **Lemma 2** -/
theorem lemma2 (h : Sys β S g M V W) (θ : ℝ) {i : ℕ} (i1 : 1 ≤ i) (iM : i < M) {t : ℝ} (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun t => av V i t - θ * ev V W i t)
      (((i:ℝ)-1) * pp V W (i-1) t * (av V (i-1) t - θ * ev V W (i-1) t)
        - ((i:ℝ) * pp V W i t + pbar V W i t) * (av V i t - θ * ev V W i t) + Sv θ V W i t) (Icc 0 S) t := by
  refine ((a_der h iM ht).sub ((eq3 h i1 iM ht).const_mul θ)).congr_deriv ?_
  unfold Sv pbar dv
  ring

/-! ## 3. Bounds -/

lemma a_nonneg (d : Data g g') (β0 : 0 ≤ β) (h : Sys β S g M V W) {i : ℕ} (iM : i < M) {t : ℝ}
    (ht : t ∈ Icc 0 S) : 0 ≤ av V i t := by
  have := (V_bounds d β0 h le_rfl ht).1 i (i+1) (Nat.le_succ i) iM
  unfold av; linarith

lemma Zt_le {v t : ℝ} (v0 : 0 < v) (t0 : 0 ≤ t) : Zt v t ≤ v := by
  have := mul_nonneg v0.le t0
  exact div_le_self v0.le (by linarith)

/-- 0 < p_i <= g(0) and delta_i >= 0 -/
lemma p_range (d : Data g g') (β0 : 0 ≤ β) (h : Sys β S g M V W) {i : ℕ} (iM : i ≤ M) {t : ℝ}
    (ht : t ∈ Icc 0 S) : 0 < pp V W i t ∧ pp V W i t ≤ g 0 ∧ 0 ≤ dv V W i t := by
  have b := p_bounds d β0 h le_rfl iM ht
  have g0 := d.pos 0 ⟨le_rfl, zero_le_one⟩
  refine ⟨b.2.2, b.2.1.trans (Zt_le g0 ht.1), ?_⟩
  unfold dv
  rcases Nat.eq_zero_or_pos i with c | c
  · subst c; simp
  exact sub_nonneg.2 (((signs d β0 h le_rfl i iM t ht).2 c).1)

/-- a_i <= beta g(0) -/
lemma a_le (d : Data g g') (β0 : 0 ≤ β) (h : Sys β S g M V W) {i : ℕ} (iM : i < M) {t : ℝ}
    (ht : t ∈ Icc 0 S) : av V i t ≤ β * g 0 := by
  have b := V_bounds d β0 h le_rfl ht
  have h1 := (b.2 (i+1) iM).2
  have h2 := (b.2 i iM.le).1
  unfold av; linarith

/-- 0 <= S_i <= g(0) (a_(i-1) + a_i) for 0 <= th <= 1 -/
theorem S_bounds (d : Data g g') (β0 : 0 ≤ β) (h : Sys β S g M V W) {θ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1)
    {i : ℕ} (i1 : 1 ≤ i) (iM : i < M) {t : ℝ} (ht : t ∈ Icc 0 S) :
    0 ≤ Sv θ V W i t ∧ Sv θ V W i t ≤ g 0 * (av V (i-1) t + av V i t) := by
  have p1 := p_range d β0 h (show i-1 ≤ M by omega) ht
  have p2 := p_range d β0 h iM.le ht
  have a1 := a_nonneg d β0 h (show i-1 < M by omega) ht
  have a2 := a_nonneg d β0 h iM ht
  have dl : dv V W i t ≤ pp V W (i-1) t := by unfold dv; linarith [p2.1]
  have d0 := p2.2.2
  have th : θ * dv V W i t ≤ dv V W i t := by
    have := mul_le_mul_of_nonneg_right θ1 d0; rwa [one_mul] at this
  have th0 := mul_nonneg θ0 d0
  have q1 : 0 ≤ pp V W (i-1) t - θ * dv V W i t/2 := by linarith [p1.1]
  have q2 : pp V W (i-1) t - θ * dv V W i t/2 ≤ g 0 := by linarith [p1.2.1]
  have q3 : dv V W i t * (1-θ)/2 ≤ g 0 := by
    have e : dv V W i t * (1-θ) = dv V W i t - θ * dv V W i t := by ring
    linarith [p1.2.1, p1.1]
  have q4 : 0 ≤ dv V W i t * (1-θ)/2 := div_nonneg (mul_nonneg d0 (by linarith)) two_pos.le
  have e : Sv θ V W i t = av V (i-1) t * (pp V W (i-1) t - θ * dv V W i t/2)
      + av V i t * (dv V W i t * (1-θ)/2) := by unfold Sv; ring
  rw [e, mul_add, mul_comm (g 0), mul_comm (g 0)]
  exact ⟨add_nonneg (mul_nonneg a1 q1) (mul_nonneg a2 q4),
    add_le_add (mul_le_mul_of_nonneg_left q2 a1) (mul_le_mul_of_nonneg_left q3 a2)⟩

/-- the condition on M: beta D_i <= g(x_i) -/
def Large (β : ℝ) (g : ℝ → ℝ) (M : ℕ) : Prop := ∀ i < M, β * D g M i ≤ gi g M i

lemma large_eventually (d : Data g g') (β0 : 0 ≤ β) : ∀ᶠ M : ℕ in Filter.atTop, Large β g M := by
  have gc : ContinuousOn g (Icc 0 1) := fun y hy => (d.der y hy).continuousWithinAt
  have g1 : 0 < g 1 := d.pos 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨δ, δ0, hδ⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous gc) (g 1/(β+1)) (div_pos g1 (by linarith))
  have a : Filter.Tendsto (fun M : ℕ => 1/(M:ℝ)) Filter.atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 1
  filter_upwards [a.eventually (gt_mem_nhds δ0)] with M hM i iM
  have m1 := mem01 (M := M) iM.le
  have m2 := mem01 (M := M) (show i+1 ≤ M by omega)
  have dist1 : dist ((i:ℝ)/M) (((i+1 : ℕ):ℝ)/M) < δ := by
    have e : (i:ℝ)/M - ((i+1 : ℕ):ℝ)/M = -(1/M) := by push_cast; ring
    rw [Real.dist_eq, e, abs_neg, abs_of_nonneg (by positivity)]
    exact hM
  have := hδ _ m1 _ m2 dist1
  rw [Real.dist_eq] at this
  have Dle : D g M i ≤ g 1/(β+1) := (le_abs_self _).trans this.le
  have le1 : g 1 ≤ gi g M i := d.anti m1 ⟨zero_le_one, le_rfl⟩ m1.2
  have := mul_le_mul_of_nonneg_left Dle β0
  have : β * (g 1/(β+1)) ≤ g 1 := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- 0 <= r_i <= p_i <= g(0) once M is large -/
theorem r_bounds (d : Data g g') (β0 : 0 ≤ β) (h : Sys β S g M V W) (L : Large β g M) :
    ∀ i < M, ∀ t ∈ Icc 0 S, 0 ≤ rv V W i t ∧ rv V W i t ≤ pp V W i t := by
  intro i
  induction i with
  | zero =>
    intro iM t ht
    have up : rv V W 0 t ≤ pp V W 0 t := by
      have := a_nonneg d β0 h iM ht
      have e : rv V W 0 t = pp V W 0 t - av V 0 t := by unfold rv pp av; ring
      linarith
    refine ⟨?_, up⟩
    clear up
    revert t ht
    refine nonneg_of (y := rv V W 0) (Q := fun t => pp V W 0 t/2)
      (fun t ht => r_der h iM ht) ?_ ((p_cont h (Nat.zero_le M)).div_const 2) (fun t ht _ => ?_)
    · unfold rv; rw [h.W0 0 (Nat.zero_le M), h.V0 1 iM]
      have := L 0 iM
      unfold D at this; simp only [zero_add] at this
      linarith
    · have p := (p_range d β0 h (Nat.zero_le M) ht).1
      have a := a_nonneg d β0 h iM ht
      have e : rv V W 0 t = pp V W 0 t - av V 0 t := by unfold rv pp av; ring
      have w := mul_nonneg p.le a
      rw [e, Nat.cast_zero, zero_mul, zero_mul, zero_add]
      refine le_of_sub_nonneg (le_of_le_of_eq (div_nonneg w two_pos.le) ?_)
      ring
  | succ i ih =>
    intro iM t ht
    have up : rv V W (i+1) t ≤ pp V W (i+1) t := by
      have := a_nonneg d β0 h iM ht
      have e : rv V W (i+1) t = pp V W (i+1) t - av V (i+1) t := by unfold rv pp av; ring
      linarith
    refine ⟨?_, up⟩
    clear up
    revert t ht
    refine nonneg_of (y := rv V W (i+1)) (Q := fun t => (((i+1 : ℕ):ℝ) + 1/2) * pp V W (i+1) t)
      (fun t ht => r_der h iM ht) ?_ (continuousOn_const.mul (p_cont h iM.le)) (fun t ht _ => ?_)
    · unfold rv; rw [h.W0 (i+1) iM.le, h.V0 (i+1+1) iM]
      have := L (i+1) iM
      unfold D at this
      linarith
    · have p := (p_range d β0 h iM.le ht).1
      have a := a_nonneg d β0 h iM ht
      have rp := (ih (by omega) t ht).1
      have e : rv V W (i+1) t = pp V W (i+1) t - av V (i+1) t := by unfold rv pp av; ring
      have e2 : ev V W (i+1) t = rv V W i t - rv V W (i+1) t := by unfold ev; rw [Nat.add_sub_cancel]
      have w : 0 ≤ ((i+1 : ℕ):ℝ) * pp V W (i+1) t * rv V W i t + pp V W (i+1) t * av V (i+1) t/2 :=
        add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) p.le) rp)
          (div_nonneg (mul_nonneg p.le a) two_pos.le)
      refine le_of_sub_nonneg (le_of_le_of_eq w ?_)
      rw [e2, e]; ring

/-! ## 4. Lemma 3 -/

/-- the homogeneous one-way system, solved from the left -/
noncomputable def hsol (V W : ℕ → ℝ → ℝ) (S : ℝ) (y0 : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | n+1 => lsol (fun t => ((n+1 : ℕ):ℝ) * ext S (pp V W (n+1)) t + ext S (pbar V W (n+1)) t)
      (fun t => (n:ℝ) * ext S (pp V W n) t * hsol V W S y0 n t) (y0 (n+1))

/-- **Lemma 3**: with a nonnegative source, the sum of the negative parts does not increase -/
theorem lemma3 (d : Data g g') (β0 : 0 ≤ β) (h : Sys β S g M V W) {I : ℕ} (IM : I < M)
    (y s : ℕ → ℝ → ℝ)
    (yd : ∀ i, 1 ≤ i → i ≤ I → ∀ t ∈ Icc 0 S, HasDerivWithinAt (y i)
      (((i:ℝ)-1) * pp V W (i-1) t * y (i-1) t - ((i:ℝ) * pp V W i t + pbar V W i t) * y i t + s i t) (Icc 0 S) t)
    (sn : ∀ i, 1 ≤ i → i ≤ I → ∀ t ∈ Icc 0 S, 0 ≤ s i t) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ∑ i ∈ Finset.Icc 1 I, max (-(y i t)) 0 ≤ ∑ i ∈ Finset.Icc 1 I, max (-(y i 0)) 0 := by
  have S0 : 0 ≤ S := ht.1.trans ht.2
  set y0 : ℕ → ℝ := fun i => min (y i 0) 0 with hy0
  set z := hsol V W S y0 with hz
  have pc : ∀ n ≤ M, Continuous (ext S (pp V W n)) := fun n nM => ext_cont S0 (p_cont h nM)
  have bc : ∀ n, 1 ≤ n → n ≤ M → Continuous (ext S (pbar V W n)) := fun n n1 nM =>
    ext_cont S0 (((p_cont h nM).add (p_cont h (show n-1 ≤ M by omega))).div_const 2)
  have zc : ∀ n ≤ I, Continuous (z n) ∧ ∀ t ∈ Icc 0 S, HasDerivWithinAt (z n)
      (((n:ℝ)-1) * pp V W (n-1) t * z (n-1) t - ((n:ℝ) * pp V W n t + pbar V W n t) * z n t
        + (if n = 0 then pbar V W 0 t * z 0 t + ((0:ℝ)-1) * 0 else 0)) (Icc 0 S) t := by
    intro n
    induction n with
    | zero =>
      intro _
      have z0 : z 0 = fun _ => 0 := rfl
      refine ⟨by rw [z0]; exact continuous_const, fun t _ => ?_⟩
      rw [z0]
      simpa using hasDerivWithinAt_const t (Icc 0 S) (0:ℝ)
    | succ n ih =>
      intro nI
      have nM : n+1 ≤ M := by omega
      have ac : Continuous (fun t => ((n+1 : ℕ):ℝ) * ext S (pp V W (n+1)) t + ext S (pbar V W (n+1)) t) :=
        (continuous_const.mul (pc _ nM)).add (bc _ (by omega) nM)
      have fc : Continuous (fun t => (n:ℝ) * ext S (pp V W n) t * z n t) :=
        (continuous_const.mul (pc n (by omega))).mul (ih (by omega)).1
      have zd : ∀ t, HasDerivAt (z (n+1)) ((n:ℝ) * ext S (pp V W n) t * z n t
          - (((n+1 : ℕ):ℝ) * ext S (pp V W (n+1)) t + ext S (pbar V W (n+1)) t) * z (n+1) t) t :=
        fun t => lsol_der ac fc _ t
      refine ⟨continuous_iff_continuousAt.2 fun t => (zd t).continuousAt, fun t ht => ?_⟩
      refine (zd t).hasDerivWithinAt.congr_deriv ?_
      rw [ext_eq _ ht, ext_eq _ ht, ext_eq _ ht, if_neg (Nat.succ_ne_zero n), add_zero, Nat.add_sub_cancel]
      push_cast; ring
  have zd : ∀ n, 1 ≤ n → n ≤ I → ∀ t ∈ Icc 0 S, HasDerivWithinAt (z n)
      (((n:ℝ)-1) * pp V W (n-1) t * z (n-1) t - ((n:ℝ) * pp V W n t + pbar V W n t) * z n t) (Icc 0 S) t := by
    intro n n1 nI t ht
    refine ((zc n nI).2 t ht).congr_deriv ?_
    rw [if_neg (by omega), add_zero]
  have zinit : ∀ n, 1 ≤ n → z n 0 = y0 n := by
    intro n n1
    obtain ⟨j, rfl⟩ : ∃ j, n = j+1 := ⟨n-1, by omega⟩
    exact lsol_zero _ _ _
  have rate : ∀ n, 1 ≤ n → n ≤ M → ∀ t ∈ Icc 0 S, 0 ≤ pbar V W n t := fun n n1 nM t ht => by
    have a := (p_range d β0 h nM ht).1
    have b := (p_range d β0 h (show n-1 ≤ M by omega) ht).1
    unfold pbar; linarith
  have coef : ∀ n, 1 ≤ n → n ≤ I → ∀ t ∈ Icc 0 S, 0 ≤ ((n:ℝ)-1) * pp V W (n-1) t := fun n n1 nI t ht => by
    have : (1:ℝ) ≤ n := by exact_mod_cast n1
    exact mul_nonneg (by linarith) (p_range d β0 h (show n-1 ≤ M by omega) ht).1.le
  have Qc : ∀ n, 1 ≤ n → n ≤ M → ContinuousOn (fun t => (n:ℝ) * pp V W n t + pbar V W n t) (Icc 0 S) :=
    fun n n1 nM => (continuousOn_const.mul (p_cont h nM)).add
      (((p_cont h nM).add (p_cont h (show n-1 ≤ M by omega))).div_const 2)
  -- z <= 0
  have zn : ∀ n ≤ I, ∀ t ∈ Icc 0 S, z n t ≤ 0 := by
    intro n
    induction n with
    | zero => intro _ t _; exact le_rfl
    | succ n ih =>
      intro nI t ht
      have := nonneg_of (y := fun t => -z (n+1) t) (S := S)
        (Q := fun t => ((n+1 : ℕ):ℝ) * pp V W (n+1) t + pbar V W (n+1) t)
        (fun t ht => (zd (n+1) (by omega) nI t ht).neg)
        (by rw [zinit (n+1) (by omega)]; exact neg_nonneg.2 (min_le_right _ _))
        (Qc (n+1) (by omega) (by omega)) (fun t ht _ => by
          have c := coef (n+1) (by omega) nI t ht
          have q := ih (by omega) t ht
          rw [Nat.add_sub_cancel] at c ⊢
          have := mul_nonpos_of_nonneg_of_nonpos c q
          refine le_of_sub_nonneg (le_of_le_of_eq (neg_nonneg.2 this) ?_)
          ring) t ht
      linarith
  -- z <= y
  have zy : ∀ n, 1 ≤ n → n ≤ I → ∀ t ∈ Icc 0 S, z n t ≤ y n t := by
    intro n
    induction n with
    | zero => intro c; omega
    | succ n ih =>
      intro _ nI t ht
      have := nonneg_of (y := fun t => y (n+1) t - z (n+1) t) (S := S)
        (Q := fun t => ((n+1 : ℕ):ℝ) * pp V W (n+1) t + pbar V W (n+1) t)
        (fun t ht => (yd (n+1) (by omega) nI t ht).sub (zd (n+1) (by omega) nI t ht))
        (by rw [zinit (n+1) (by omega)]; exact sub_nonneg.2 (min_le_left _ _))
        (Qc (n+1) (by omega) (by omega)) (fun t ht _ => by
          have c := coef (n+1) (by omega) nI t ht
          have s0 := sn (n+1) (by omega) nI t ht
          have w : 0 ≤ (((n+1 : ℕ):ℝ)-1) * pp V W (n+1-1) t * (y (n+1-1) t - z (n+1-1) t) := by
            rcases Nat.eq_zero_or_pos n with c0 | c0
            · subst c0; simp
            rw [Nat.add_sub_cancel] at c ⊢
            exact mul_nonneg c (sub_nonneg.2 (ih c0 (by omega) t ht))
          refine le_of_sub_nonneg (le_of_le_of_eq (add_nonneg w s0) ?_)
          ring) t ht
      linarith
  -- the sum of z does not decrease
  have sum : ∀ t ∈ Icc 0 S, ∀ K ≤ I, -(∑ i ∈ Finset.Icc 1 K, (((i:ℝ) * pp V W i t + pbar V W i t) * z i t
      - ((i:ℝ)-1) * pp V W (i-1) t * z (i-1) t)) =
      -((K:ℝ) * pp V W K t * z K t) - ∑ i ∈ Finset.Icc 1 K, pbar V W i t * z i t := by
    intro t _ K _
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), neg_add, ih (by omega),
        Nat.add_sub_cancel]
      push_cast; ring
  have mono : ∑ i ∈ Finset.Icc 1 I, -(z i t) ≤ ∑ i ∈ Finset.Icc 1 I, -(z i 0) := by
    refine le_init (y := fun t => ∑ i ∈ Finset.Icc 1 I, -(z i t))
      (y' := fun t => ∑ i ∈ Finset.Icc 1 I, -(((i:ℝ)-1) * pp V W (i-1) t * z (i-1) t
        - ((i:ℝ) * pp V W i t + pbar V W i t) * z i t))
      (fun t ht => HasDerivWithinAt.fun_sum fun i hi => ?_) (fun t ht => ?_) t ht
    · rw [Finset.mem_Icc] at hi
      exact (zd i hi.1 hi.2 t ht).neg
    · have e : ∑ i ∈ Finset.Icc 1 I, -(((i:ℝ)-1) * pp V W (i-1) t * z (i-1) t
            - ((i:ℝ) * pp V W i t + pbar V W i t) * z i t)
          = ∑ i ∈ Finset.Icc 1 I, (((i:ℝ) * pp V W i t + pbar V W i t) * z i t
              - ((i:ℝ)-1) * pp V W (i-1) t * z (i-1) t) :=
        Finset.sum_congr rfl fun i _ => by ring
      have q := sum t ht I le_rfl
      have a : (I:ℝ) * pp V W I t * z I t ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg _) (p_range d β0 h IM.le ht).1.le)
          (zn I le_rfl t ht)
      have b : ∑ i ∈ Finset.Icc 1 I, pbar V W i t * z i t ≤ 0 := Finset.sum_nonpos fun i hi => by
        rw [Finset.mem_Icc] at hi
        exact mul_nonpos_of_nonneg_of_nonpos (rate i hi.1 (by omega) t ht) (zn i hi.2 t ht)
      -- the derivative of sum (-z) is <= 0
      have r : ∑ i ∈ Finset.Icc 1 I, (((i:ℝ) * pp V W i t + pbar V W i t) * z i t
          - ((i:ℝ)-1) * pp V W (i-1) t * z (i-1) t)
          = (I:ℝ) * pp V W I t * z I t + ∑ i ∈ Finset.Icc 1 I, pbar V W i t * z i t := by linarith
      rw [e, r]
      linarith
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) (mono.trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)))
  · rw [Finset.mem_Icc] at hi
    exact max_le (neg_le_neg (zy i hi.1 hi.2 t ht)) (neg_nonneg.2 (zn i hi.2 t ht))
  · rw [Finset.mem_Icc] at hi
    rw [zinit i hi.1, hy0]
    simp only []
    rcases le_total (y i 0) 0 with c | c
    · rw [min_eq_left c, max_eq_left (neg_nonneg.2 c)]
    · rw [min_eq_right c, max_eq_right (neg_nonpos.2 c), neg_zero]

/-! ## 5. Lemma 4 -/

/-- the total variation of the increments of the data -/
noncomputable def eps (g : ℝ → ℝ) (M : ℕ) : ℝ := ∑ i ∈ Finset.Ico 1 M, |D g M i - D g M (i-1)|

lemma eps_nonneg (g : ℝ → ℝ) (M : ℕ) : 0 ≤ eps g M := Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- the increments D_i vary little: the total variation tends to 0 (g is C^1) -/
theorem lemma4_data (d : Data g g') : Filter.Tendsto (eps g) Filter.atTop (𝓝 0) := by
  have gc : ContinuousOn g (Icc 0 1) := fun y hy => (d.der y hy).continuousWithinAt
  refine Metric.tendsto_nhds.2 fun e e0 => ?_
  obtain ⟨δ, δ0, hδ⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous d.dcont) (e/2) (by linarith)
  have a : Filter.Tendsto (fun M : ℕ => 2/(M:ℝ)) Filter.atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 2
  filter_upwards [a.eventually (gt_mem_nhds δ0), Filter.eventually_gt_atTop 0] with M hM M0
  have Mr : (0:ℝ) < M := by exact_mod_cast M0
  -- mean value theorem on each cell
  have mvt : ∀ i, i < M → ∃ ξ ∈ Ioo ((i:ℝ)/M) (((i:ℝ)+1)/M), D g M i = -(g' ξ)/M := by
    intro i iM
    have lt : (i:ℝ)/M < ((i:ℝ)+1)/M := div_lt_div_of_pos_right (by linarith) Mr
    have m1 := mem01 (M := M) iM.le
    have m2 := mem01 (M := M) (show i+1 ≤ M by omega)
    push_cast at m2
    have sub : Icc ((i:ℝ)/M) (((i:ℝ)+1)/M) ⊆ Icc 0 1 := Icc_subset_Icc m1.1 m2.2
    obtain ⟨ξ, hξ, q⟩ := exists_hasDerivAt_eq_slope g g' lt (gc.mono sub) fun y hy =>
      (d.der y (sub (Ioo_subset_Icc_self hy))).hasDerivAt
        (Icc_mem_nhds (m1.1.trans_lt hy.1) (hy.2.trans_le m2.2))
    refine ⟨ξ, hξ, ?_⟩
    have w : ((i:ℝ)+1)/M - (i:ℝ)/M = 1/M := by ring
    rw [w] at q
    unfold D gi
    push_cast
    rw [q]
    field_simp
    ring
  have each : ∀ i ∈ Finset.Ico 1 M, |D g M i - D g M (i-1)| ≤ e/2/M := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    obtain ⟨x, hx, qx⟩ := mvt i hi.2
    obtain ⟨y, hy, qy⟩ := mvt (i-1) (by omega)
    have c : (((i-1 : ℕ)):ℝ) = (i:ℝ)-1 := by rw [Nat.cast_sub hi.1]; simp
    rw [c, sub_add_cancel] at hy
    have m1 := mem01 (M := M) (show i-1 ≤ M by omega)
    rw [c] at m1
    have m2 := mem01 (M := M) (show i+1 ≤ M by omega)
    push_cast at m2
    have m0 := mem01 (M := M) hi.2.le
    have xm : x ∈ Icc (0:ℝ) 1 := ⟨m0.1.trans hx.1.le, hx.2.le.trans m2.2⟩
    have ym : y ∈ Icc (0:ℝ) 1 := ⟨m1.1.trans hy.1.le, hy.2.le.trans m0.2⟩
    have w : ((i:ℝ)+1)/M - ((i:ℝ)-1)/M = 2/M := by ring
    have dxy : dist x y < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have := hδ x xm y ym dxy
    rw [Real.dist_eq] at this
    rw [qx, qy, show -(g' x)/M - -(g' y)/M = -(g' x - g' y)/M by ring, abs_div, abs_neg, abs_of_pos Mr]
    exact div_le_div_of_nonneg_right this.le Mr.le
  have : eps g M ≤ e/2 := by
    refine (Finset.sum_le_card_nsmul _ _ _ each).trans ?_
    rw [Nat.card_Ico, nsmul_eq_mul]
    have c : ((M-1 : ℕ):ℝ) ≤ M := by exact_mod_cast Nat.sub_le M 1
    refine (mul_le_mul_of_nonneg_right c (by positivity)).trans (le_of_eq ?_)
    field_simp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (eps_nonneg _ _)]
  linarith

/-- the initial values of e and a - th e -/
theorem lemma4_init (h : Sys β S g M V W) (θ : ℝ) {i : ℕ} (i1 : 1 ≤ i) (iM : i < M) :
    ev V W i 0 = (1-β) * D g M (i-1) + β * D g M i ∧
    av V i 0 - θ * ev V W i 0 = (β-θ) * D g M (i-1) + β * (1-θ) * (D g M i - D g M (i-1)) := by
  have e : ev V W i 0 = (1-β) * D g M (i-1) + β * D g M i := by
    unfold ev rv D
    have c : i-1+1 = i := by omega
    rw [c, h.W0 (i-1) (by omega), h.W0 i iM.le, h.V0 i iM.le, h.V0 (i+1) iM]
    ring
  refine ⟨e, ?_⟩
  rw [e]
  unfold av D
  have c : i-1+1 = i := by omega
  rw [c, h.V0 i iM.le, h.V0 (i+1) iM]
  ring

/-- **Lemma 4**, negative parts of e: at all times at most beta eps -/
theorem lemma4_e (d : Data g g') (β0 : 0 ≤ β) (h : Sys β S g M V W) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ∑ i ∈ Finset.Ico 1 M, max (-(ev V W i t)) 0 ≤ β * eps g M := by
  rcases Nat.eq_zero_or_pos M with M0 | M0
  · subst M0; simp [eps]
  have I : Finset.Ico 1 M = Finset.Icc 1 (M-1) := by
    ext i; rw [Finset.mem_Ico, Finset.mem_Icc]; omega
  unfold eps
  rw [I, Finset.mul_sum]
  refine (lemma3 d β0 h (I := M-1) (by omega) (ev V W)
    (fun i t => dv V W i t * (av V (i-1) t + av V i t)/2)
    (fun i i1 iI t ht => eq3 h i1 (by omega) ht) (fun i i1 iI t ht => ?_) ht).trans
    (Finset.sum_le_sum fun i hi => ?_)
  · have iM : i < M := by omega
    exact div_nonneg (mul_nonneg (p_range d β0 h iM.le ht).2.2
      (add_nonneg (a_nonneg d β0 h (by omega) ht) (a_nonneg d β0 h iM ht))) two_pos.le
  · rw [Finset.mem_Icc] at hi
    have iM : i < M := by omega
    have S0 : 0 ≤ S := ht.1.trans ht.2
    rw [(lemma4_init h 0 hi.1 iM).1]
    refine max_le ?_ (mul_nonneg β0 (abs_nonneg _))
    have a := D_nonneg d (M := M) (show i-1+1 ≤ M by omega)
    have b := mul_le_mul_of_nonneg_left (neg_le_abs (D g M i - D g M (i-1))) β0
    linarith

/-- **Lemma 4**: for beta <= 1, e >= 0 at all times -/
theorem lemma4_e_nonneg (d : Data g g') (β0 : 0 ≤ β) (β1 : β ≤ 1) (h : Sys β S g M V W) {i : ℕ} (i1 : 1 ≤ i)
    (iM : i < M) {t : ℝ} (ht : t ∈ Icc 0 S) : 0 ≤ ev V W i t := by
  have S0 : 0 ≤ S := ht.1.trans ht.2
  have z : ∑ j ∈ Finset.Icc 1 (M-1), max (-(ev V W j 0)) 0 = 0 := Finset.sum_eq_zero fun j hj => by
    rw [Finset.mem_Icc] at hj
    have jM : j < M := by omega
    rw [(lemma4_init h 0 hj.1 jM).1]
    have a := mul_nonneg (show 0 ≤ 1-β by linarith) (D_nonneg d (M := M) (show j-1+1 ≤ M by omega))
    have b := mul_nonneg β0 (D_nonneg d (M := M) (show j+1 ≤ M by omega))
    exact max_eq_right (by linarith)
  have le := lemma3 d β0 h (I := M-1) (by omega) (ev V W)
    (fun i t => dv V W i t * (av V (i-1) t + av V i t)/2)
    (fun i i1 iI t ht => eq3 h i1 (by omega) ht) (fun j j1 jI t ht => by
      have jM : j < M := by omega
      exact div_nonneg (mul_nonneg (p_range d β0 h jM.le ht).2.2
        (add_nonneg (a_nonneg d β0 h (by omega) ht) (a_nonneg d β0 h jM ht))) two_pos.le) ht
  rw [z] at le
  have one := Finset.single_le_sum (f := fun j => max (-(ev V W j t)) 0) (s := Finset.Icc 1 (M-1))
    (fun _ _ => le_max_right _ _) (Finset.mem_Icc.2 ⟨i1, show i ≤ M-1 by omega⟩)
  have := (le_max_left (-(ev V W i t)) 0).trans (one.trans le)
  linarith

/-- **Lemma 4**, negative parts of a - th e, 0 <= th <= min(beta,1): at all times at most beta eps -/
theorem lemma4_f (d : Data g g') (β0 : 0 ≤ β) (h : Sys β S g M V W) {θ : ℝ} (θ0 : 0 ≤ θ) (θβ : θ ≤ β)
    (θ1 : θ ≤ 1) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ∑ i ∈ Finset.Ico 1 M, max (-(av V i t - θ * ev V W i t)) 0 ≤ β * eps g M := by
  rcases Nat.eq_zero_or_pos M with M0 | M0
  · subst M0; simp [eps]
  have I : Finset.Ico 1 M = Finset.Icc 1 (M-1) := by
    ext i; rw [Finset.mem_Ico, Finset.mem_Icc]; omega
  unfold eps
  rw [I, Finset.mul_sum]
  refine (lemma3 d β0 h (I := M-1) (by omega) (fun i t => av V i t - θ * ev V W i t) (Sv θ V W)
    (fun i i1 iI t ht => lemma2 h θ i1 (by omega) ht)
    (fun i i1 iI t ht => (S_bounds d β0 h θ0 θ1 i1 (by omega) ht).1) ht).trans
    (Finset.sum_le_sum fun i hi => ?_)
  rw [Finset.mem_Icc] at hi
  have iM : i < M := by omega
  rw [(lemma4_init h θ hi.1 iM).2]
  refine max_le ?_ (mul_nonneg β0 (abs_nonneg _))
  have a := mul_nonneg (show 0 ≤ β-θ by linarith) (D_nonneg d (M := M) (show i-1+1 ≤ M by omega))
  have c : 0 ≤ β * (1-θ) := mul_nonneg β0 (by linarith)
  have b := mul_le_mul_of_nonneg_left (neg_le_abs (D g M i - D g M (i-1))) c
  have e : β * (1-θ) * |D g M i - D g M (i-1)| ≤ β * |D g M i - D g M (i-1)| := by
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have := mul_nonneg β0 θ0
    linarith
  linarith

/-- **Lemma 4**, beta >= 1/2: the negative parts of c sum to at most 2 beta eps -/
theorem lemma4_c (d : Data g g') (β2 : 1/2 ≤ β) (h : Sys β S g M V W) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ∑ i ∈ Finset.Ico 1 M, max (-(cv V W i t)) 0 ≤ 2 * (β * eps g M) := by
  have β0 : 0 ≤ β := by linarith
  have q := lemma4_f d β0 h (θ := 1/2) (by norm_num) β2 (by norm_num) ht
  have e : ∀ i ∈ Finset.Ico 1 M, max (-(cv V W i t)) 0 = 2 * max (-(av V i t - 1/2 * ev V W i t)) 0 := by
    intro i _
    rw [mul_max_of_nonneg _ _ two_pos.le, mul_zero]
    congr 1
    unfold cv; ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left q two_pos.le

/-- **Lemma 4**, the sum of |e| is bounded -/
theorem lemma4_abs (d : Data g g') (β0 : 0 ≤ β) (h : Sys β S g M V W) (L : Large β g M) {t : ℝ}
    (ht : t ∈ Icc 0 S) : ∑ i ∈ Finset.Ico 1 M, |ev V W i t| ≤ g 0 + 2 * (β * eps g M) := by
  have g0 := d.pos 0 ⟨le_rfl, zero_le_one⟩
  have neg := lemma4_e d β0 h ht
  have e : ∀ i ∈ Finset.Ico 1 M, |ev V W i t| = ev V W i t + 2 * max (-(ev V W i t)) 0 := by
    intro i _
    rcases le_total (ev V W i t) 0 with c | c
    · rw [abs_of_nonpos c, max_eq_left (neg_nonneg.2 c)]; ring
    · rw [abs_of_nonneg c, max_eq_right (neg_nonpos.2 c)]; ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum]
  have tel : ∑ i ∈ Finset.Ico 1 M, ev V W i t ≤ g 0 := by
    rcases Nat.eq_zero_or_pos M with M0 | M0
    · subst M0; simpa using g0.le
    have q : ∀ K, ∑ i ∈ Finset.Ico 1 (K+1), ev V W i t = rv V W 0 t - rv V W K t := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_Ico_succ_top (by omega), ih]
        unfold ev; rw [Nat.add_sub_cancel]; ring
    have q' := q (M-1)
    rw [show M-1+1 = M by omega] at q'
    have a := (r_bounds d β0 h L 0 M0 t ht).2
    have b := (r_bounds d β0 h L (M-1) (by omega) t ht).1
    have c := (p_range d β0 h (Nat.zero_le M) ht).2.1
    rw [q']; linarith
  linarith

/-! ## 6. Identity (4) -/

/-- Q_K = (1/M) sum_(i<K) r_i -/
noncomputable def Qv (V W : ℕ → ℝ → ℝ) (M K : ℕ) (t : ℝ) : ℝ := (∑ i ∈ Finset.range K, rv V W i t)/M
/-- the right side of (4) -/
noncomputable def Qd (V W : ℕ → ℝ → ℝ) (M K : ℕ) (t : ℝ) : ℝ :=
  -((K:ℝ)/M * (rv V W (K-1) t)^2/2)
    + (∑ i ∈ Finset.range K, ((av V i t)^2 + (i:ℝ) * cv V W i t * ev V W i t))/(2*M)

/-- **identity (4)** -/
theorem identity4 (h : Sys β S g M V W) {K : ℕ} (KM : K ≤ M) {t : ℝ} (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (Qv V W M K) (Qd V W M K t) (Icc 0 S) t := by
  have s := HasDerivWithinAt.fun_sum (u := Finset.range K) (A := fun i => rv V W i)
    (fun i hi => eq2 h (i := i) (by have := Finset.mem_range.1 hi; omega) ht)
  refine (s.div_const (M:ℝ)).congr_deriv ?_
  have key : ∀ K, ∑ i ∈ Finset.range K, ((i:ℝ)/2 * ((rv V W (i-1) t)^2 - (rv V W i t)^2)
        + (i:ℝ)/2 * cv V W i t * ev V W i t + ((av V i t)^2 - (rv V W i t)^2)/2)
      = -((K:ℝ) * (rv V W (K-1) t)^2/2)
        + (∑ i ∈ Finset.range K, ((av V i t)^2 + (i:ℝ) * cv V W i t * ev V W i t))/2 := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Nat.add_sub_cancel]
      rcases Nat.eq_zero_or_pos K with c | c
      · subst c; simp; ring
      push_cast; ring
  rw [key K]
  unfold Qd
  ring

/-- Q_K' is bounded uniformly in K <= M, t and large M -/
theorem Qd_bound (d : Data g g') (β0 : 0 ≤ β) (h : Sys β S g M V W) (L : Large β g M) (M0 : 0 < M) {K : ℕ}
    (KM : K ≤ M) {t : ℝ} (ht : t ∈ Icc 0 S) :
    |Qd V W M K t| ≤ (g 0)^2/2 + (β * g 0)^2/2 + (2*β+1) * g 0 * (g 0 + 2 * (β * eps g M))/2 := by
  have g0 := d.pos 0 ⟨le_rfl, zero_le_one⟩
  have Mr : (0:ℝ) < M := by exact_mod_cast M0
  have E := lemma4_abs d β0 h L ht
  set B := g 0 + 2 * (β * eps g M) with hB
  have B0 : 0 ≤ B := by
    have := mul_nonneg β0 (eps_nonneg g M); linarith
  have rr : ∀ i < M, 0 ≤ rv V W i t ∧ rv V W i t ≤ g 0 := fun i iM =>
    ⟨(r_bounds d β0 h L i iM t ht).1, (r_bounds d β0 h L i iM t ht).2.trans (p_range d β0 h iM.le ht).2.1⟩
  have ee : ∀ i ∈ Finset.Ico 1 M, |ev V W i t| ≤ g 0 := fun i hi => by
    rw [Finset.mem_Ico] at hi
    have a := rr (i-1) (by omega)
    have b := rr i hi.2
    unfold ev; rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  -- first term
  have t1 : |(K:ℝ)/M * (rv V W (K-1) t)^2/2| ≤ (g 0)^2/2 := by
    have r := rr (K-1) (by omega)
    have k1 : (K:ℝ)/M ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast KM) Mr.le
    have sq : (rv V W (K-1) t)^2 ≤ (g 0)^2 := pow_le_pow_left₀ r.1 r.2 2
    rw [abs_of_nonneg (by positivity)]
    have := mul_le_mul k1 sq (sq_nonneg _) zero_le_one
    linarith
  -- the sum
  have t2 : |(∑ i ∈ Finset.range K, ((av V i t)^2 + (i:ℝ) * cv V W i t * ev V W i t))/(2*M)|
      ≤ (β * g 0)^2/2 + (2*β+1) * g 0 * B/2 := by
    have each : ∀ i ∈ Finset.range K, |(av V i t)^2 + (i:ℝ) * cv V W i t * ev V W i t|
        ≤ (β * g 0)^2 + (M:ℝ) * ((2*β+1) * g 0) * (if i = 0 then 0 else |ev V W i t|) := by
      intro i hi
      have iM : i < M := by have := Finset.mem_range.1 hi; omega
      have a0 := a_nonneg d β0 h iM ht
      have a1 := a_le d β0 h iM ht
      have sq : (av V i t)^2 ≤ (β * g 0)^2 := pow_le_pow_left₀ a0 a1 2
      refine (abs_add_le _ _).trans (add_le_add (by rwa [abs_of_nonneg (sq_nonneg _)]) ?_)
      rcases Nat.eq_zero_or_pos i with c | c
      · subst c; simp
      rw [if_neg (by omega), abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i)]
      have eb := ee i (Finset.mem_Ico.2 ⟨c, iM⟩)
      have cb : |cv V W i t| ≤ (2*β+1) * g 0 := by
        unfold cv
        rw [abs_le] at eb ⊢
        have e : (2*β+1) * g 0 = 2 * (β * g 0) + g 0 := by ring
        rw [e]; constructor <;> linarith [eb.1, eb.2, mul_nonneg β0 g0.le]
      have iM' : (i:ℝ) ≤ M := by exact_mod_cast iM.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul iM' cb (abs_nonneg _) Mr.le) (abs_nonneg _)
    have s1 := (Finset.abs_sum_le_sum_abs (fun i => (av V i t)^2 + (i:ℝ) * cv V W i t * ev V W i t)
      (Finset.range K)).trans (Finset.sum_le_sum each)
    have s0 : ∀ (c K' : ℝ) (f : ℕ → ℝ), ∑ i ∈ Finset.range K, (c + K' * f i) = K * c + K' * ∑ i ∈ Finset.range K, f i :=
      fun c K' f => by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum]
    replace s1 := s1.trans (le_of_eq (s0 _ _ _))
    have s2 : ∑ i ∈ Finset.range K, (if i = 0 then 0 else |ev V W i t|) ≤ B := by
      refine le_trans ?_ E
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun _ _ _ => abs_nonneg _)
      rw [Finset.mem_filter, Finset.mem_range] at hi
      rw [Finset.mem_Ico]; omega
    have c0 : 0 ≤ (M:ℝ) * ((2*β+1) * g 0) := by
      have := mul_nonneg β0 g0.le
      have : 0 ≤ (2*β+1) * g 0 := mul_nonneg (by linarith) g0.le
      positivity
    have s3 := mul_le_mul_of_nonneg_left s2 c0
    have k1 : (K:ℝ) * (β * g 0)^2 ≤ M * (β * g 0)^2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast KM) (sq_nonneg _)
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2*M by positivity), div_le_iff₀ (by positivity)]
    have e : ((β * g 0)^2/2 + (2*β+1) * g 0 * B/2) * (2*M)
        = M * (β * g 0)^2 + M * ((2*β+1) * g 0) * B := by ring
    rw [e]; linarith
  unfold Qd
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  linarith

/-! ## 7. The game -/

variable {m : ℕ}

/-- the split cost: (1-beta) g(mu) in state 0, -beta g(mu) in the other states, mu the share of the other M
players in state 0 -/
noncomputable def tsplit (β : ℝ) (g : ℝ → ℝ) (M : ℕ) (i : Fin (M+1)) (x : Fin (M+1) → Fin (m+1)) : ℝ :=
  if x i = 0 then (1-β) * gi g M (othD x i) else -β * gi g M (othD x i)

/-- the reduced profile: W_c(m t) in state 0, V_c(m t) elsewhere, c the number of others in state 0 -/
def red (V W : ℕ → ℝ → ℝ) (M : ℕ) : Fin (M+1) → (Fin (M+1) → Fin (m+1)) → ℝ → ℝ :=
  fun i x t => if x i = 0 then W (othD x i) (m*t) else V (othD x i) (m*t)

lemma othD_le {M : ℕ} (x : Fin (M+1) → Fin (m+1)) (i : Fin (M+1)) : othD x i ≤ M := by
  unfold othD
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

/-- a player outside state 0 counts one more than a player in state 0 -/
lemma othD_out {M : ℕ} {x : Fin (M+1) → Fin (m+1)} {i j : Fin (M+1)} (hi : x i ≠ 0) (hj : x j = 0) :
    othD x j + 1 = othD x i := by
  have e : othD x i = (Finset.univ.filter fun l => x l = 0).card := by
    unfold othD
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
    simp [hi]
  have f : othD x j + 1 = (Finset.univ.filter fun l => x l = 0).card := by
    unfold othD
    rw [Finset.filter_erase, Finset.card_erase_add_one]
    simp [hj]
  rw [e, f]

/-- **Lemma 1, the game**: the reduced profile solves the Nash system of the (m+1)-state game with M+1 players
(m = 1: two states; m = d-1: one source and d-1 targets) -/
theorem red_nash (d : Data g g') (β0 : 0 ≤ β) {T : ℝ} (h : Sys β (m*T) g M V W) :
    NashSysG (tsplit β g M) T (red V W M : Fin (M+1) → (Fin (M+1) → Fin (m+1)) → ℝ → ℝ) := by
  set E : Finset (Fin (m+1)) := Finset.univ.erase 0 with hE
  have Ec : (E.card : ℝ) = m := by
    rw [hE, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; simp
  have sumE : ∀ c : ℝ, ∑ k : Fin (m+1), (if k = 0 then 0 else c) = m * c := fun c => by
    rw [← Finset.add_sum_erase Finset.univ (fun k : Fin (m+1) => if k = 0 then (0:ℝ) else c) (Finset.mem_univ 0),
      if_pos rfl, zero_add, Finset.sum_congr rfl (fun k hk => if_neg (Finset.ne_of_mem_erase hk)),
      Finset.sum_const, nsmul_eq_mul, ← hE, Ec]
  constructor
  swap
  · intro i x
    unfold red tsplit
    rw [mul_zero]
    have := othD_le x i
    split
    · rw [h.W0 _ this]
    · rw [h.V0 _ this]
  intro i x t ht
  have mt : (m:ℝ)*t ∈ Set.Icc 0 ((m:ℝ)*T) :=
    ⟨mul_nonneg (Nat.cast_nonneg _) ht.1, mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg _)⟩
  set v : Fin (M+1) → (Fin (M+1) → Fin (m+1)) → ℝ → ℝ := red V W M with hv
  have pos : ∀ n ≤ M, 0 < pp V W n (m*t) := fun n nM => (p_range d β0 h nM mt).1
  have inner : HasDerivWithinAt (fun s : ℝ => (m:ℝ)*s) (m*1) (Set.Icc 0 T) t :=
    ((hasDerivAt_id t).const_mul (m:ℝ)).hasDerivWithinAt
  have maps : Set.MapsTo (fun s : ℝ => (m:ℝ)*s) (Set.Icc 0 T) (Set.Icc 0 ((m:ℝ)*T)) := fun s hs =>
    ⟨mul_nonneg (Nat.cast_nonneg _) hs.1, mul_le_mul_of_nonneg_left hs.2 (Nat.cast_nonneg _)⟩
  -- rates of a player in state 0: p to each other state
  have rate0 : ∀ (j : Fin (M+1)) (y : Fin (M+1) → Fin (m+1)), y j = 0 → ∀ k,
      rateD v j y k t = if k = 0 then 0 else pp V W (othD y j) (m*t) := by
    intro j y hj k
    unfold rateD
    rw [hv]; unfold red
    rw [if_pos hj, Function.update_self, othD_update_self]
    by_cases k0 : k = 0
    · rw [if_pos k0, if_pos k0]; simp
    · rw [if_neg k0, if_neg k0]
      exact max_eq_left (pos _ (othD_le _ _)).le
  -- a player elsewhere does not move
  have rate1 : ∀ (j : Fin (M+1)) (y : Fin (M+1) → Fin (m+1)), y j ≠ 0 → ∀ k, rateD v j y k t = 0 := by
    intro j y hj k
    unfold rateD
    rw [hv]; unfold red
    rw [if_neg hj, Function.update_self, othD_update_self]
    refine max_eq_right (sub_nonpos.2 ?_)
    split
    · have := pos (othD y j) (othD_le _ _)
      unfold pp at this; linarith
    · exact le_rfl
  have nM := othD_le x i
  by_cases hi : x i = 0
  · set n := othD x i with hn
    have own : ∑ k, (rateD v i x k t)^2 = m * (pp V W n (m*t))^2 := by
      rw [← sumE]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [rate0 i x hi k, ← hn]; split <;> simp
    have others : ∀ j ∈ Finset.univ.erase i, ∑ k, rateD v j x k t * (v i (Function.update x j k) t - v i x t)
        = if x j = 0 then (m:ℝ) * (pp V W n (m*t) * (W (n-1) (m*t) - W n (m*t))) else 0 := by
      intro j hj
      have ji := Finset.ne_of_mem_erase hj
      by_cases hx : x j = 0
      · rw [if_pos hx, ← sumE]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [rate0 j x hx k, othD_both hi hx, ← hn]
        by_cases k0 : k = 0
        · rw [if_pos k0, if_pos k0, zero_mul]
        · rw [if_neg k0, if_neg k0, hv]
          unfold red
          rw [Function.update_of_ne ji.symm, if_pos hi, if_pos hi, othD_leave ji hx k0, ← hn]
      · rw [if_neg hx]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [rate1 j x hx k, zero_mul]
    have sm : ∑ j ∈ Finset.univ.erase i, ∑ k, rateD v j x k t * (v i (Function.update x j k) t - v i x t)
        = (n:ℝ) * ((m:ℝ) * (pp V W n (m*t) * (W (n-1) (m*t) - W n (m*t)))) := by
      rw [Finset.sum_congr rfl others, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl
    have f : v i x = fun s => W n (m*s) := by
      funext s; rw [hv]; unfold red; rw [if_pos hi, ← hn]
    rw [own, sm, f]
    refine ((h.Weq n nM (m*t) mt).comp t inner maps).congr_deriv ?_
    ring
  · set n := othD x i with hn
    have own : ∑ k, (rateD v i x k t)^2 = 0 := Finset.sum_eq_zero fun k _ => by
      rw [rate1 i x hi k]; ring
    have others : ∀ j ∈ Finset.univ.erase i, ∑ k, rateD v j x k t * (v i (Function.update x j k) t - v i x t)
        = if x j = 0 then (m:ℝ) * (pp V W (n-1) (m*t) * (V (n-1) (m*t) - V n (m*t))) else 0 := by
      intro j hj
      have ji := Finset.ne_of_mem_erase hj
      by_cases hx : x j = 0
      · rw [if_pos hx, ← sumE]
        have q := othD_out hi hx
        have q' : othD x j = n-1 := by omega
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [rate0 j x hx k, q']
        by_cases k0 : k = 0
        · rw [if_pos k0, if_pos k0, zero_mul]
        · rw [if_neg k0, if_neg k0, hv]
          unfold red
          rw [Function.update_of_ne ji.symm, if_neg hi, if_neg hi, othD_leave ji hx k0, ← hn]
      · rw [if_neg hx]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [rate1 j x hx k, zero_mul]
    have count : ((Finset.univ.erase i).filter fun j => x j = 0).card = n := rfl
    have sm : ∑ j ∈ Finset.univ.erase i, ∑ k, rateD v j x k t * (v i (Function.update x j k) t - v i x t)
        = (n:ℝ) * ((m:ℝ) * (pp V W (n-1) (m*t) * (V (n-1) (m*t) - V n (m*t)))) := by
      rw [Finset.sum_congr rfl others, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, count]
    have f : v i x = fun s => V n (m*s) := by
      funext s; rw [hv]; unfold red; rw [if_neg hi, ← hn]
    rw [own, sm, f]
    refine ((h.Veq n nM (m*t) mt).comp t inner maps).congr_deriv ?_
    ring

/-- every solution of the Nash system is the reduced one -/
theorem nash_reduced (d : Data g g') (β0 : 0 ≤ β) {T : ℝ} (h : Sys β (m*T) g M V W)
    {v : Fin (M+1) → (Fin (M+1) → Fin (m+1)) → ℝ → ℝ} (hv : NashSysG (tsplit β g M) T v) :
    ∀ i x, ∀ t ∈ Set.Icc 0 T, v i x t = if x i = 0 then W (othD x i) (m*t) else V (othD x i) (m*t) :=
  fun i x t ht => nash_uniqueG hv (red_nash d β0 h) i x t ht

end FIN

#print axioms FIN.exists_sys
#print axioms FIN.signs
#print axioms FIN.eq2
#print axioms FIN.eq3
#print axioms FIN.lemma2
#print axioms FIN.lemma3
#print axioms FIN.lemma4_data
#print axioms FIN.lemma4_e
#print axioms FIN.lemma4_f
#print axioms FIN.lemma4_c
#print axioms FIN.lemma4_abs
#print axioms FIN.identity4
#print axioms FIN.Qd_bound
#print axioms FIN.r_bounds
#print axioms FIN.large_eventually
#print axioms FIN.red_nash
#print axioms FIN.nash_reduced
