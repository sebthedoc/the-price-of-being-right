import Mathlib

/-!
Dimitri Vayanos and Jean-Luc Vila, "A preferred-habitat model of the term structure of interest
rates", Econometrica 89 (2021) 77-112. Statement concerned: Theorem 1 (p.96, equilibrium existence), which needs a further condition.

Main results (end of file and of part 3):
  no_equilibrium, no_improper_equilibrium, no_equilibrium_all_improper
  theorem1_small_kappa_false, theorem1_product_false (and the _improper forms)
  satisfiable_without_risk_aversion (a = 0: the definitions are not contradictory)
-/

set_option linter.unusedVariables false

namespace VV1

open Set Filter Topology MeasureTheory intervalIntegral

/-! ## The model: one demand factor, diagonal Gamma and Sigma -/

/- State q = (r, beta). Gamma = diag(kr, kb), Sigma = diag(sr, sb), a is risk aversion, rbar the
mean short rate. alpha(tau) is the demand slope, theta(tau) the loading of habitat demand on the
demand factor (the loading on r is zero), theta0(tau) the constant of demand. -/
structure Params where
  kr : ℝ
  kb : ℝ
  sr : ℝ
  sb : ℝ
  a : ℝ
  rbar : ℝ
  alpha : ℝ → ℝ
  theta : ℝ → ℝ
  theta0 : ℝ → ℝ

/- (36), pp.94-95: "A'(tau) + M A(tau) - E = 0", with A(0) = 0, E = (1,0); and (37):
"M = Gamma' - a int_0^inf [Theta' A' - alpha A A'] dtau Sigma Sigma'".
u = A_r, v = A_beta. Theta_r = 0 and Theta_beta = theta. Each entry of the integrand in (37) is
required to be (absolutely) integrable on (0, inf). Nothing is assumed on the eigenvalues or
signs of M. -/
structure Loadings (p : Params) where
  u : ℝ → ℝ
  v : ℝ → ℝ
  m11 : ℝ
  m12 : ℝ
  m21 : ℝ
  m22 : ℝ
  u0 : u 0 = 0
  v0 : v 0 = 0
  du : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (1 - (m11 * u t + m12 * v t)) (Ici 0) t
  dv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt v (0 - (m21 * u t + m22 * v t)) (Ici 0) t
  i11 : IntegrableOn (fun t => 0 * u t - p.alpha t * (u t * u t)) (Ioi 0)
  i12 : IntegrableOn (fun t => 0 * v t - p.alpha t * (u t * v t)) (Ioi 0)
  i21 : IntegrableOn (fun t => p.theta t * u t - p.alpha t * (v t * u t)) (Ioi 0)
  i22 : IntegrableOn (fun t => p.theta t * v t - p.alpha t * (v t * v t)) (Ioi 0)
  e11 : m11 = p.kr - p.a * (∫ t in Ioi 0, (0 * u t - p.alpha t * (u t * u t))) * p.sr ^ 2
  e12 : m12 = 0 - p.a * (∫ t in Ioi 0, (0 * v t - p.alpha t * (u t * v t))) * p.sb ^ 2
  e21 : m21 = 0 - p.a * (∫ t in Ioi 0, (p.theta t * u t - p.alpha t * (v t * u t))) * p.sr ^ 2
  e22 : m22 = p.kb - p.a * (∫ t in Ioi 0, (p.theta t * v t - p.alpha t * (v t * v t))) * p.sb ^ 2

/- (41), pp.94-95: "C(tau) = [int_0^tau A du]' chi - (1/2) int_0^tau A' Sigma Sigma' A du". -/
noncomputable def Cfun (p : Params) (u v : ℝ → ℝ) (chir chib t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..t, u s) * chir + (∫ s in (0 : ℝ)..t, v s) * chib
    - (1 / 2) * ∫ s in (0 : ℝ)..t, (p.sr ^ 2 * u s ^ 2 + p.sb ^ 2 * v s ^ 2)

/- (42), pp.94-95: "chi = r Gamma E + a Sigma Sigma' int_0^inf [theta_0 - alpha C] A dtau".
Here the integral is absolutely convergent. -/
structure Equilibrium (p : Params) extends Loadings p where
  chir : ℝ
  chib : ℝ
  ir : IntegrableOn (fun t => (p.theta0 t - p.alpha t * Cfun p u v chir chib t) * u t) (Ioi 0)
  ib : IntegrableOn (fun t => (p.theta0 t - p.alpha t * Cfun p u v chir chib t) * v t) (Ioi 0)
  er : chir = p.rbar * p.kr + p.a * p.sr ^ 2 *
    ∫ t in Ioi 0, (p.theta0 t - p.alpha t * Cfun p u v chir chib t) * u t
  eb : chib = 0 + p.a * p.sb ^ 2 *
    ∫ t in Ioi 0, (p.theta0 t - p.alpha t * Cfun p u v chir chib t) * v t

/- The same with the integrals in (42) read as improper limits of int_0^T. -/
structure ImproperEquilibrium (p : Params) extends Loadings p where
  chir : ℝ
  chib : ℝ
  Jr : ℝ
  Jb : ℝ
  ir : Tendsto (fun T => ∫ t in (0 : ℝ)..T,
    (p.theta0 t - p.alpha t * Cfun p u v chir chib t) * u t) atTop (𝓝 Jr)
  ib : Tendsto (fun T => ∫ t in (0 : ℝ)..T,
    (p.theta0 t - p.alpha t * Cfun p u v chir chib t) * v t) atTop (𝓝 Jb)
  er : chir = p.rbar * p.kr + p.a * p.sr ^ 2 * Jr
  eb : chib = 0 + p.a * p.sb ^ 2 * Jb

/- Absolute integrability implies improper convergence to the same value. -/
noncomputable def Equilibrium.toImproper {p : Params} (e : Equilibrium p) :
    ImproperEquilibrium p where
  toLoadings := e.toLoadings
  chir := e.chir
  chib := e.chib
  Jr := _
  Jb := _
  ir := intervalIntegral_tendsto_integral_Ioi 0 e.ir tendsto_id
  ib := intervalIntegral_tendsto_integral_Ioi 0 e.ib tendsto_id
  er := e.er
  eb := e.eb

/-! ## Square integrable functions on (0, inf) -/

structure L2 (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Ici 0)
  sq : IntegrableOn (fun t => f t ^ 2) (Ioi 0)

lemma aesm_of_cont {f : ℝ → ℝ} (h : ContinuousOn f (Ici 0)) :
    AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
  (h.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi

lemma L2.mul {f g : ℝ → ℝ} (hf : L2 f) (hg : L2 g) :
    IntegrableOn (fun t => f t * g t) (Ioi 0) := by
  refine Integrable.mono' (hf.sq.add hg.sq)
    ((aesm_of_cont hf.cont).mul (aesm_of_cont hg.cont)) (ae_of_all _ fun t => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|f t| - |g t|), sq_abs (f t), sq_abs (g t), abs_nonneg (f t),
    abs_nonneg (g t)]

lemma L2.smul {f : ℝ → ℝ} (hf : L2 f) (c : ℝ) : L2 (fun t => c * f t) := by
  refine ⟨continuousOn_const.mul hf.cont, ?_⟩
  simp only [mul_pow]
  exact hf.sq.const_mul (c ^ 2)

lemma L2.add {f g : ℝ → ℝ} (hf : L2 f) (hg : L2 g) : L2 (fun t => f t + g t) := by
  refine ⟨hf.cont.add hg.cont, ?_⟩
  have h : (fun t => (f t + g t) ^ 2) = fun t => f t ^ 2 + 2 * (f t * g t) + g t ^ 2 := by
    funext t; ring
  rw [h]
  exact (hf.sq.add ((hf.mul hg).const_mul 2)).add hg.sq

lemma L2.sub {f g : ℝ → ℝ} (hf : L2 f) (hg : L2 g) : L2 (fun t => f t - g t) := by
  have h := hf.add (hg.smul (-1))
  simpa only [neg_one_mul, ← sub_eq_add_neg] using h

noncomputable def nsq (f : ℝ → ℝ) : ℝ := ∫ t in Ioi 0, f t ^ 2

lemma nsq_nonneg (f : ℝ → ℝ) : 0 ≤ nsq f := integral_nonneg fun t => sq_nonneg _

/- Cauchy-Schwarz. -/
lemma cs {f g : ℝ → ℝ} (hf : L2 f) (hg : L2 g) :
    |∫ t in Ioi 0, f t * g t| ≤ √(nsq f) * √(nsq g) := by
  have key : ∀ x : ℝ, 0 ≤ nsq f * (x * x) + (-2 * ∫ t in Ioi 0, f t * g t) * x + nsq g := by
    intro x
    have h : (fun t => (x * f t - g t) ^ 2)
        = fun t => x ^ 2 * f t ^ 2 - 2 * x * (f t * g t) + g t ^ 2 := by
      funext t; ring
    have h0 : 0 ≤ ∫ t in Ioi 0, (x * f t - g t) ^ 2 := integral_nonneg fun t => sq_nonneg _
    have i1 : IntegrableOn (fun t => x ^ 2 * f t ^ 2) (Ioi 0) := hf.sq.const_mul _
    have i2 : IntegrableOn (fun t => 2 * x * (f t * g t)) (Ioi 0) := (hf.mul hg).const_mul _
    have i3 : IntegrableOn (fun t => x ^ 2 * f t ^ 2 - 2 * x * (f t * g t)) (Ioi 0) := i1.sub i2
    rw [h, integral_add i3 hg.sq, integral_sub i1 i2, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul] at h0
    unfold nsq
    linarith
  have d := discrim_le_zero key
  unfold discrim at d
  have h2 : (∫ t in Ioi 0, f t * g t) ^ 2 ≤ nsq f * nsq g := by nlinarith
  rw [← Real.sqrt_mul (nsq_nonneg f)]
  exact Real.abs_le_sqrt h2

/-! ## Exponentials -/

noncomputable def ex (c t : ℝ) : ℝ := Real.exp (-(c * t))

lemma ex_pos (c t : ℝ) : 0 < ex c t := Real.exp_pos _
lemma ex_zero (c : ℝ) : ex c 0 = 1 := by simp [ex]
lemma ex_mul (c d t : ℝ) : ex c t * ex d t = ex (c + d) t := by
  unfold ex; rw [← Real.exp_add]; congr 1; ring
lemma ex_cont (c : ℝ) : Continuous (ex c) := by unfold ex; fun_prop
lemma ex_deriv (c t : ℝ) : HasDerivAt (ex c) (-c * ex c t) t := by
  have h := (((hasDerivAt_id t).const_mul c).neg).exp
  refine h.congr_deriv ?_
  simp only [ex, id, Pi.neg_apply]; ring

lemma ex_eq (c : ℝ) : ex c = fun t => Real.exp (-c * t) := by
  funext t; unfold ex; rw [neg_mul]

lemma ex_int {c : ℝ} (hc : 0 < c) : IntegrableOn (ex c) (Ioi 0) := by
  rw [ex_eq]; exact exp_neg_integrableOn_Ioi 0 hc

lemma ex_integral {c : ℝ} (hc : 0 < c) : ∫ t in Ioi 0, ex c t = 1 / c := by
  rw [ex_eq, integral_exp_mul_Ioi (neg_lt_zero.2 hc) 0, mul_zero, Real.exp_zero, neg_div_neg_eq]

lemma ex_L2 {c : ℝ} (hc : 0 < c) : L2 (ex c) := by
  refine ⟨(ex_cont c).continuousOn, ?_⟩
  have e : (fun t => ex c t ^ 2) = ex (c + c) := by funext t; rw [sq, ex_mul]
  rw [e]; exact ex_int (by linarith)

/-! ## The equation y' = g - n y, y(0) = 0 -/

/- A function with integrable derivative and integrable itself. -/
lemma ftc {f f' : ℝ → ℝ} (hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (f' t) (Ici 0) t)
    (hf' : IntegrableOn f' (Ioi 0)) (hf : IntegrableOn f (Ioi 0)) :
    (∫ t in Ioi 0, f' t = - f 0) ∧ Tendsto f atTop (𝓝 0) := by
  have hat : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t := fun t (ht : 0 < t) =>
    (hd t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have lim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hat hf' hf
  have hc : ContinuousWithinAt f (Ici 0) 0 := (hd 0 self_mem_Ici).continuousWithinAt
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc hat hf' lim
  exact ⟨by rw [h]; ring, lim⟩

structure Filt (n : ℝ) (y g : ℝ → ℝ) : Prop where
  y0 : y 0 = 0
  dy : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (g t - n * y t) (Ici 0) t
  y2 : L2 y
  g2 : L2 g

lemma Filt.energy {n : ℝ} {y g : ℝ → ℝ} (h : Filt n y g) :
    n * nsq y = ∫ t in Ioi 0, y t * g t := by
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s => y s ^ 2)
      (2 * (y t * g t) - 2 * n * y t ^ 2) (Ici 0) t := by
    intro t ht
    refine ((h.dy t ht).pow 2).congr_deriv ?_
    push_cast; ring
  have i1 : IntegrableOn (fun t => 2 * (y t * g t)) (Ioi 0) := (h.y2.mul h.g2).const_mul 2
  have i2 : IntegrableOn (fun t => 2 * n * y t ^ 2) (Ioi 0) := h.y2.sq.const_mul (2 * n)
  have i3 : IntegrableOn (fun t => 2 * (y t * g t) - 2 * n * y t ^ 2) (Ioi 0) := i1.sub i2
  have e := (ftc hd i3 h.y2.sq).1
  rw [integral_sub i1 i2, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, h.y0] at e
  unfold nsq
  linarith

lemma Filt.lim {n : ℝ} {y g : ℝ → ℝ} (h : Filt n y g) : Tendsto y atTop (𝓝 0) := by
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s => y s ^ 2)
      (2 * (y t * g t) - 2 * n * y t ^ 2) (Ici 0) t := by
    intro t ht
    refine ((h.dy t ht).pow 2).congr_deriv ?_
    push_cast; ring
  have i3 : IntegrableOn (fun t => 2 * (y t * g t) - 2 * n * y t ^ 2) (Ioi 0) :=
    ((h.y2.mul h.g2).const_mul 2).sub (h.y2.sq.const_mul (2 * n))
  have l := (ftc hd i3 h.y2.sq).2
  have l' := l.sqrt
  rw [Real.sqrt_zero] at l'
  simp only [Real.sqrt_sq_eq_abs] at l'
  exact (tendsto_zero_iff_abs_tendsto_zero y).2 l'

/- L^2 gain: |y| <= |g| / n. -/
lemma Filt.gain {n : ℝ} {y g : ℝ → ℝ} (h : Filt n y g) (hn : 0 ≤ n) :
    n * √(nsq y) ≤ √(nsq g) := by
  have e := h.energy
  have c := (le_abs_self _).trans (cs h.y2 h.g2)
  rcases (Real.sqrt_nonneg (nsq y)).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact Real.sqrt_nonneg _
  · have s : √(nsq y) * √(nsq y) = nsq y := Real.mul_self_sqrt (nsq_nonneg y)
    have : (n * √(nsq y)) * √(nsq y) ≤ √(nsq g) * √(nsq y) := by
      rw [mul_assoc, s, e, mul_comm (√(nsq g))]; exact c
    exact le_of_mul_le_mul_right this h0

/- Pairing with e^(-c tau). -/
lemma Filt.weighted {n c : ℝ} {y g : ℝ → ℝ} (h : Filt n y g) (hc : 0 < c) :
    (n + c) * ∫ t in Ioi 0, ex c t * y t = ∫ t in Ioi 0, ex c t * g t := by
  have i1 : IntegrableOn (fun t => ex c t * y t) (Ioi 0) := (ex_L2 hc).mul h.y2
  have i2 : IntegrableOn (fun t => ex c t * g t) (Ioi 0) := (ex_L2 hc).mul h.g2
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s => ex c s * y s)
      (ex c t * g t - (n + c) * (ex c t * y t)) (Ici 0) t := by
    intro t ht
    refine ((ex_deriv c t).hasDerivWithinAt.mul (h.dy t ht)).congr_deriv ?_
    ring
  have i4 : IntegrableOn (fun t => (n + c) * (ex c t * y t)) (Ioi 0) := i1.const_mul (n + c)
  have i3 : IntegrableOn (fun t => ex c t * g t - (n + c) * (ex c t * y t)) (Ioi 0) := i2.sub i4
  have e := (ftc hd i3 i1).1
  rw [integral_sub i2 i4, MeasureTheory.integral_const_mul, h.y0] at e
  linarith

/- Solutions of linear equations on [0, inf). -/
lemma lin_zero {y : ℝ → ℝ} {m : ℝ} (y0 : y 0 = 0)
    (dy : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (m * y t) (Ici 0) t) :
    ∀ t ∈ Ici (0 : ℝ), y t = 0 := by
  intro t (ht : 0 ≤ t)
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s => ex m s * y s) 0 (Ici 0) s := by
    intro s hs
    refine ((ex_deriv m s).hasDerivWithinAt.mul (dy s hs)).congr_deriv ?_
    ring
  have hcont : ContinuousOn (fun s => ex m s * y s) (Icc 0 t) := fun s hs =>
    ((hd s hs.1).continuousWithinAt).mono Icc_subset_Ici_self
  have k := constant_of_has_deriv_right_zero hcont
    (fun s hs => (hd s hs.1).mono (Ici_subset_Ici.2 hs.1)) t (right_mem_Icc.2 ht)
  rw [y0, mul_zero] at k
  exact (mul_eq_zero.1 k).resolve_left (ex_pos m t).ne'

lemma lin_sol {y : ℝ → ℝ} {c m : ℝ} (hm : m ≠ 0) (y0 : y 0 = 0)
    (dy : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (c + m * y t) (Ici 0) t) :
    ∀ t ∈ Ici (0 : ℝ), y t = c / m * (Real.exp (m * t) - 1) := by
  intro t ht
  have h := lin_zero (y := fun s => y s - c / m * (Real.exp (m * s) - 1)) (m := m)
    (by simp [y0]) (fun s hs => by
      have d := (((((hasDerivAt_id s).const_mul m).exp).sub_const 1).const_mul (c / m))
      refine ((dy s hs).sub d.hasDerivWithinAt).congr_deriv ?_
      simp only [id]; field_simp; ring) t ht
  linarith


/-! ## More on L^2 -/

lemma nsq_eq (f : ℝ → ℝ) : nsq f = ∫ t in Ioi 0, f t * f t := by
  unfold nsq; congr 1; funext t; ring

lemma L2.tri {f g : ℝ → ℝ} (hf : L2 f) (hg : L2 g) (c d : ℝ) :
    √(nsq (fun t => c * f t + d * g t)) ≤ |c| * √(nsq f) + |d| * √(nsq g) := by
  set h := fun t => c * f t + d * g t with hh
  have Lh : L2 h := (hf.smul c).add (hg.smul d)
  have e : nsq h = c * (∫ t in Ioi 0, f t * h t) + d * ∫ t in Ioi 0, g t * h t := by
    have i1 : IntegrableOn (fun t => c * (f t * h t)) (Ioi 0) := (hf.mul Lh).const_mul c
    have i2 : IntegrableOn (fun t => d * (g t * h t)) (Ioi 0) := (hg.mul Lh).const_mul d
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← integral_add i1 i2, nsq_eq]
    congr 1; funext t; simp only [hh]; ring
  have b1 : c * (∫ t in Ioi 0, f t * h t) ≤ |c| * (√(nsq f) * √(nsq h)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (cs hf Lh) (abs_nonneg _)
  have b2 : d * (∫ t in Ioi 0, g t * h t) ≤ |d| * (√(nsq g) * √(nsq h)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (cs hg Lh) (abs_nonneg _)
  rcases (Real.sqrt_nonneg (nsq h)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have s : √(nsq h) * √(nsq h) = nsq h := Real.mul_self_sqrt (nsq_nonneg h)
    refine le_of_mul_le_mul_right (a := √(nsq h)) ?_ h0
    rw [s]; nlinarith

/- |int w f| <= |f| when |w|^2 integrates to at most 1. -/
lemma cs1 {w f : ℝ → ℝ} (hw : L2 w) (hf : L2 f) (h1 : nsq w ≤ 1) :
    |∫ t in Ioi 0, w t * f t| ≤ √(nsq f) := by
  refine (cs hw hf).trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) ?_)
  exact Real.sqrt_le_one.2 h1

lemma nsq_ex {c : ℝ} (hc : 0 < c) : nsq (ex c) = 1 / (c + c) := by
  have e : (fun t => ex c t ^ 2) = ex (c + c) := by funext t; rw [sq, ex_mul]
  unfold nsq; rw [e, ex_integral (by linarith)]

lemma int_ex_ex {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ∫ t in Ioi 0, ex c t * ex d t = 1 / (c + d) := by
  simp only [ex_mul]; exact ex_integral (by linarith)

/-! ## The path b0' = e^(-t/2) - (3/2) b0 -/

noncomputable def b0 (t : ℝ) : ℝ := ex (1/2) t - ex (3/2) t

lemma b0_L2 : L2 b0 := (ex_L2 (by norm_num)).sub (ex_L2 (by norm_num))

lemma b0_filt : Filt (3/2) b0 (ex (1/2)) where
  y0 := by simp [b0, ex_zero]
  dy t _ := by
    refine (((ex_deriv (1/2) t).sub (ex_deriv (3/2) t)).hasDerivWithinAt).congr_deriv ?_
    unfold b0; ring
  y2 := b0_L2
  g2 := ex_L2 (by norm_num)

lemma int_ex_b0 {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi 0, ex c t * b0 t = 1 / (c + 1/2) - 1 / (c + 3/2) := by
  have i1 : IntegrableOn (fun t => ex c t * ex (1/2) t) (Ioi 0) :=
    (ex_L2 hc).mul (ex_L2 (by norm_num))
  have i2 : IntegrableOn (fun t => ex c t * ex (3/2) t) (Ioi 0) :=
    (ex_L2 hc).mul (ex_L2 (by norm_num))
  unfold b0
  simp only [mul_sub]
  rw [integral_sub i1 i2, int_ex_ex hc (by norm_num), int_ex_ex hc (by norm_num)]

/-! ## Divergence of the integral in (42) -/

lemma exp_big {c : ℝ} (hc : 0 < c) (M : ℝ) : ∀ᶠ t in atTop, M ≤ Real.exp (c * t) :=
  (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)).eventually_ge_atTop M

lemma int_exp {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    ∫ s in a..b, Real.exp (c * s) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  rw [integral_comp_mul_left (fun x => Real.exp x) hc, integral_exp, smul_eq_mul,
    inv_mul_eq_div]

lemma abs_int_le {f : ℝ → ℝ} {K l t : ℝ} (hl : 0 < l) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hf : ∀ s ∈ Ici (0 : ℝ), |f s| ≤ K * Real.exp (l * s)) :
    |∫ s in (0 : ℝ)..t, f s| ≤ K * Real.exp (l * t) / l := by
  have h : ‖∫ s in (0 : ℝ)..t, f s‖ ≤ ∫ s in (0 : ℝ)..t, K * Real.exp (l * s) :=
    norm_integral_le_of_norm_le ht (ae_of_all _ fun s hs => hf s hs.1.le)
      ((by fun_prop : Continuous fun s => K * Real.exp (l * s)).intervalIntegrable _ _)
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, int_exp hl.ne', mul_zero,
    Real.exp_zero, ← mul_div_assoc] at h
  refine h.trans (div_le_div_of_nonneg_right ?_ hl.le)
  exact mul_le_mul_of_nonneg_left (by linarith) hK

/- If v grows like q e^(l t) with q != 0 and 1/3 < l, and |u| <= K e^(l t), then
int_0^T alpha C v has no finite limit, whatever chi is. -/
lemma diverges {p : Params} {u v : ℝ → ℝ} {l q R K eps : ℝ}
    (hsr : p.sr = 1) (hsb : p.sb = 1) (h0 : ∀ t, p.theta0 t = 0)
    (hal : ∀ t, p.alpha t = eps * ex 1 t) (heps : 0 < eps)
    (hu : ContinuousOn u (Ici 0)) (hv : ContinuousOn v (Ici 0))
    (hl : 1/3 < l) (hq : q ≠ 0) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hvq : ∀ t ∈ Ici (0 : ℝ), |v t - q * Real.exp (l * t)| ≤ R)
    (huK : ∀ t ∈ Ici (0 : ℝ), |u t| ≤ K * Real.exp (l * t))
    (chir chib J : ℝ)
    (lim : Tendsto (fun T => ∫ t in (0 : ℝ)..T,
      (p.theta0 t - p.alpha t * Cfun p u v chir chib t) * v t) atTop (𝓝 J)) : False := by
  have hl0 : 0 < l := by linarith
  have hq2 : 0 < q ^ 2 := by positivity
  have hq0 : 0 < |q| := abs_pos.2 hq
  have hvK : ∀ s ∈ Ici (0 : ℝ), |v s| ≤ (|q| + R) * Real.exp (l * s) := by
    intro s hs
    have h1 : 1 ≤ Real.exp (l * s) := Real.one_le_exp (mul_nonneg hl0.le hs)
    have h2 := abs_sub_abs_le_abs_sub (v s) (q * Real.exp (l * s))
    rw [abs_mul, abs_of_pos (Real.exp_pos _)] at h2
    have := hvq s hs
    nlinarith
  -- v^2 is eventually at least q^2 e^(2 l t) / 4
  have hlow : ∀ᶠ t in atTop, q ^ 2 / 2 * Real.exp (l * t) ≤ q * v t := by
    filter_upwards [exp_big hl0 (2 * R / |q|), eventually_ge_atTop 0] with t h1 ht
    have h2 := hvq t ht
    have h3 : q * (q * Real.exp (l * t) - v t) ≤ |q| * R := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left h2 hq0.le
    have h4 : 2 * R ≤ |q| * Real.exp (l * t) := by
      rw [div_le_iff₀ hq0] at h1; linarith
    have h5 : |q| * (2 * R) ≤ |q| * (|q| * Real.exp (l * t)) :=
      mul_le_mul_of_nonneg_left h4 hq0.le
    have h6 : |q| * |q| = q ^ 2 := by rw [← sq, sq_abs]
    rw [← mul_assoc |q| |q|, h6] at h5
    nlinarith
  obtain ⟨T1, hT1⟩ := eventually_atTop.1 (hlow.and (eventually_ge_atTop 0))
  have hT10 : 0 ≤ T1 := (hT1 T1 le_rfl).2
  set L := (|chir| * K + |chib| * (|q| + R)) / l with hL
  set c := q ^ 2 / (64 * l) with hc
  have hc0 : 0 < c := by positivity
  -- integrability on finite intervals
  have icc : ∀ {f : ℝ → ℝ}, ContinuousOn f (Ici 0) → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      IntervalIntegrable f volume a b := by
    intro f hf a b ha hb
    refine (hf.mono fun x hx => ?_).intervalIntegrable
    exact le_trans (le_min ha hb) hx.1
  have hsq : ContinuousOn (fun s => p.sr ^ 2 * u s ^ 2 + p.sb ^ 2 * v s ^ 2) (Ici 0) :=
    (continuousOn_const.mul (hu.pow 2)).add (continuousOn_const.mul (hv.pow 2))
  have hC : ∀ᶠ t in atTop, Cfun p u v chir chib t ≤ -(c * Real.exp (l * t) ^ 2) := by
    filter_upwards [exp_big hl0 (L / c), exp_big hl0 (2 * Real.exp (l * T1) ^ 2),
      eventually_ge_atTop T1] with t h1 h2 ht
    have ht0 : 0 ≤ t := hT10.trans ht
    have Et : 1 ≤ Real.exp (l * t) := Real.one_le_exp (mul_nonneg hl0.le ht0)
    set E := Real.exp (l * t) with hE
    have a1 := abs_int_le hl0 hK ht0 huK
    have a2 := abs_int_le hl0 (by positivity : 0 ≤ |q| + R) ht0 hvK
    have a3 : q ^ 2 / (8 * l) * (E ^ 2 - Real.exp (l * T1) ^ 2)
        ≤ ∫ s in (0 : ℝ)..t, (p.sr ^ 2 * u s ^ 2 + p.sb ^ 2 * v s ^ 2) := by
      rw [← integral_add_adjacent_intervals (icc hsq 0 T1 le_rfl hT10) (icc hsq T1 t hT10 ht0)]
      have p1 : 0 ≤ ∫ s in (0 : ℝ)..T1, (p.sr ^ 2 * u s ^ 2 + p.sb ^ 2 * v s ^ 2) :=
        integral_nonneg hT10 fun s _ => by positivity
      have p2 : ∫ s in T1..t, q ^ 2 / 4 * Real.exp (2 * l * s)
          ≤ ∫ s in T1..t, (p.sr ^ 2 * u s ^ 2 + p.sb ^ 2 * v s ^ 2) := by
        refine integral_mono_on ht
          ((by fun_prop : Continuous fun s => q ^ 2 / 4 * Real.exp (2 * l * s)).intervalIntegrable
            _ _) (icc hsq T1 t hT10 ht0) fun s hs => ?_
        have hs1 := (hT1 s hs.1).1
        rw [hsr, hsb]
        have e2 : Real.exp (2 * l * s) = Real.exp (l * s) ^ 2 := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have hp : 0 ≤ q ^ 2 / 2 * Real.exp (l * s) := by positivity
        have h3 := pow_le_pow_left₀ hp hs1 2
        have h4 : q ^ 2 / 4 * Real.exp (l * s) ^ 2 ≤ v s ^ 2 := by
          refine le_of_mul_le_mul_left ?_ hq2
          linear_combination h3
        rw [e2]; nlinarith [sq_nonneg (u s)]
      have e3 : ∫ s in T1..t, q ^ 2 / 4 * Real.exp (2 * l * s)
          = q ^ 2 / (8 * l) * (E ^ 2 - Real.exp (l * T1) ^ 2) := by
        rw [intervalIntegral.integral_const_mul, int_exp (by positivity)]
        have e2 : ∀ s, Real.exp (2 * l * s) = Real.exp (l * s) ^ 2 := fun s => by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rw [e2, e2, ← hE]; field_simp; ring
      linarith
    unfold Cfun
    have b1 : (∫ s in (0 : ℝ)..t, u s) * chir ≤ |chir| * (K * E / l) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left a1 (abs_nonneg _)
    have b2 : (∫ s in (0 : ℝ)..t, v s) * chib ≤ |chib| * ((|q| + R) * E / l) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left a2 (abs_nonneg _)
    have b3 : |chir| * (K * E / l) + |chib| * ((|q| + R) * E / l) = L * E := by
      rw [hL]; ring
    have b4 : L * E ≤ c * E ^ 2 := by
      rw [div_le_iff₀ hc0] at h1
      nlinarith [mul_le_mul_of_nonneg_right h1 (Real.exp_pos (l * t)).le]
    have b5 : q ^ 2 / (8 * l) = 8 * c := by rw [hc]; field_simp; ring
    have b6 : 2 * Real.exp (l * T1) ^ 2 ≤ E ^ 2 := by
      refine h2.trans ?_
      nlinarith
    rw [b5] at a3
    have b7 := mul_le_mul_of_nonneg_left b6 hc0.le
    nlinarith
  -- the integrand times q is eventually bounded away from zero
  set f := fun t => (p.theta0 t - p.alpha t * Cfun p u v chir chib t) * v t with hf
  set d := eps * c * (q ^ 2 / 2) with hd
  have hd0 : 0 < d := by positivity
  have hfd : ∀ᶠ t in atTop, d ≤ q * f t := by
    filter_upwards [hC, hlow, eventually_ge_atTop 0] with t h1 h2 ht
    have Et : 1 ≤ Real.exp (l * t) := Real.one_le_exp (mul_nonneg hl0.le ht)
    set E := Real.exp (l * t) with hE
    have e1 : 1 ≤ ex 1 t * E ^ 3 := by
      unfold ex
      rw [hE, ← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.one_le_exp
      push_cast; nlinarith
    have e2 : c * E ^ 2 * (q ^ 2 / 2 * E) ≤ (-Cfun p u v chir chib t) * (q * v t) := by
      have hx : c * E ^ 2 ≤ -Cfun p u v chir chib t := by linarith
      exact mul_le_mul hx h2 (by positivity)
        ((show (0 : ℝ) ≤ c * E ^ 2 by positivity).trans hx)
    have e3 : q * f t = eps * ex 1 t * ((-Cfun p u v chir chib t) * (q * v t)) := by
      simp only [hf, h0, hal]; ring
    rw [e3]
    have e4 := mul_le_mul_of_nonneg_left e2
      (mul_nonneg heps.le (ex_pos 1 t).le : 0 ≤ eps * ex 1 t)
    refine le_trans ?_ e4
    have e5 := mul_le_mul_of_nonneg_left e1 hd0.le
    rw [mul_one] at e5
    refine e5.trans (le_of_eq ?_)
    rw [hd]; ring
  obtain ⟨T2, hT2⟩ := eventually_atTop.1 (hfd.and (eventually_ge_atTop 0))
  have hT20 : 0 ≤ T2 := (hT2 T2 le_rfl).2
  have hfc : ContinuousOn f (Ici 0) := by
    intro x (hx : 0 ≤ x)
    have mem : Icc 0 (x + 1) ∈ 𝓝[Ici 0] x := by
      rw [← Ici_inter_Iic]
      exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))
    have prim : ∀ {g : ℝ → ℝ}, ContinuousOn g (Ici 0) →
        ContinuousWithinAt (fun t => ∫ s in (0 : ℝ)..t, g s) (Ici 0) x := by
      intro g hg
      have h := continuousOn_primitive_interval' (icc hg 0 (x + 1) le_rfl (by linarith))
        (show (0 : ℝ) ∈ uIcc 0 (x + 1) from left_mem_uIcc)
      rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ x + 1)] at h
      exact (h x ⟨hx, by linarith⟩).mono_of_mem_nhdsWithin mem
    have hCc : ContinuousWithinAt (fun t => Cfun p u v chir chib t) (Ici 0) x := by
      unfold Cfun
      exact (((prim hu).mul continuousWithinAt_const).add
        ((prim hv).mul continuousWithinAt_const)).sub (continuousWithinAt_const.mul (prim hsq))
    have e : f = fun t => (0 - eps * ex 1 t * Cfun p u v chir chib t) * v t := by
      funext t; simp only [hf, h0, hal]
    rw [e]
    exact (continuousWithinAt_const.sub ((continuousWithinAt_const.mul
      (ex_cont 1).continuousWithinAt).mul hCc)).mul (hv x hx)
  have grow : ∀ T ≥ T2, q * (∫ t in (0 : ℝ)..T2, f t) + d * (T - T2)
      ≤ q * ∫ t in (0 : ℝ)..T, f t := by
    intro T hT
    have hT0 : 0 ≤ T := hT20.trans hT
    rw [← integral_add_adjacent_intervals (icc hfc 0 T2 le_rfl hT20) (icc hfc T2 T hT20 hT0),
      mul_add]
    have h1 : ∫ _ in T2..T, d ≤ ∫ t in T2..T, q * f t :=
      integral_mono_on hT intervalIntegrable_const ((icc hfc T2 T hT20 hT0).const_mul q)
        fun t ht => (hT2 t ht.1).1
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul] at h1
    linarith
  have top : Tendsto (fun T => q * ∫ t in (0 : ℝ)..T, f t) atTop atTop := by
    refine tendsto_atTop_mono' atTop (eventually_atTop.2 ⟨T2, grow⟩) ?_
    refine tendsto_atTop_add_const_left _ _ (Tendsto.const_mul_atTop hd0 ?_)
    exact tendsto_atTop_add_const_right _ (-T2) tendsto_id
  exact not_tendsto_nhds_of_tendsto_atTop top _ (lim.const_mul q)


/-! ## Theorem 1 -/

/- p.96: "Suppose that there is one demand factor, the matrices (Gamma, Sigma) are diagonal,
alpha(tau) = alpha e^(-delta_alpha tau), and theta(tau) = theta (e^(-delta_alpha tau) -
e^(-delta_theta tau)), where (alpha, theta, delta_alpha, delta_theta) are positive constants".
theta0 is set to zero. -/
noncomputable def thm1 (kr kb sr sb a rbar al th da dth : ℝ) : Params where
  kr := kr
  kb := kb
  sr := sr
  sb := sb
  a := a
  rbar := rbar
  alpha t := al * ex da t
  theta t := th * (ex da t - ex dth t)
  theta0 _ := 0

/- p.96: "... and delta_theta is large. An equilibrium exists under either of the sufficient
conditions: kappa_beta is close to zero; delta_alpha (delta_alpha + kappa_r)(delta_alpha +
kappa_beta) > 2 a theta sigma_r sigma_beta."
"delta_theta is large" is read as: there is a threshold T, which may depend on all the other
parameters; "kappa_beta is close to zero": there is a threshold eps, which may depend on all the
other parameters, delta_theta included. Ex is the meaning of "an equilibrium exists". -/
def Theorem1_small_kappa (Ex : Params → Prop) : Prop :=
  ∀ kr sr sb a rbar al th da : ℝ, 0 < kr → 0 < sr → 0 < sb → 0 < a → 0 < rbar → 0 < al →
    0 < th → 0 < da →
    ∃ T : ℝ, ∀ dth ≥ T, ∃ eps > 0, ∀ kb ∈ Ioo 0 eps, Ex (thm1 kr kb sr sb a rbar al th da dth)

def Theorem1_product (Ex : Params → Prop) : Prop :=
  ∀ kr kb sr sb a rbar al th da : ℝ, 0 < kr → 0 < kb → 0 < sr → 0 < sb → 0 < a → 0 < rbar →
    0 < al → 0 < th → 0 < da → da * (da + kr) * (da + kb) > 2 * a * th * sr * sb →
    ∃ T : ℝ, ∀ dth ≥ T, Ex (thm1 kr kb sr sb a rbar al th da dth)

/-! ## The example -/

/- delta_alpha = kappa_r = sigma_r = sigma_beta = theta = a = 1, theta0 = 0, alpha = 10^-6. -/
noncomputable def example1 (kb rbar dth : ℝ) : Params :=
  thm1 1 kb 1 1 1 rbar (1 / 10 ^ 6) 1 1 dth

/- The case of an eigenvalue of M near m22 <= -0.34: the slow mode enters A. -/
set_option maxHeartbeats 800000 in
lemma slow_false {p : Params} {eps : ℝ} (hsr : p.sr = 1) (hsb : p.sb = 1)
    (h0 : ∀ t, p.theta0 t = 0) (hal : ∀ t, p.alpha t = eps * ex 1 t) (heps0 : 0 < eps)
    {u v b1 b2 : ℝ → ℝ} {m11 m12 m21 m22 k : ℝ} (u0 : u 0 = 0) (v0 : v 0 = 0)
    (du : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (1 - (m11 * u t + m12 * v t)) (Ici 0) t)
    (dv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt v (0 - (m21 * u t + m22 * v t)) (Ici 0) t)
    (hk : m21 = -k) (hb1 : ∀ t, b1 t = ex (1/2) t * u t) (hb2 : ∀ t, b2 t = ex (1/2) t * v t)
    (lim1 : Tendsto b1 atTop (𝓝 0)) (lim2 : Tendsto b2 atTop (𝓝 0))
    (m11a : 1 ≤ m11) (m12b : |m12| ≤ 817/1000000) (kb1 : |k| ≤ 668/1000) (kne : k ≠ 0)
    (hm : m22 ≤ -(34/100)) (chir chib J : ℝ)
    (lim : Tendsto (fun T => ∫ t in (0 : ℝ)..T,
      (p.theta0 t - p.alpha t * Cfun p u v chir chib t) * v t) atTop (𝓝 J)) : False := by
  have cu : ContinuousOn u (Ici 0) := fun t ht => (du t ht).continuousWithinAt
  have cv : ContinuousOn v (Ici 0) := fun t ht => (dv t ht).continuousWithinAt
  have mk : |m12 * k| ≤ 546/1000000 := by
    rw [abs_mul]
    exact (mul_le_mul m12b kb1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨mk1, mk2⟩ := abs_le.1 mk
  set h : ℝ → ℝ := fun x => (m11 - x) * (m22 - x) + m12 * k with hh
  have hcont : ContinuousOn h (Icc (m22 - 1/1000) (m22 + 1/1000)) := by
    rw [hh]; fun_prop
  have ep : h (m22 + 1/1000) ≤ 0 := by simp only [hh]; nlinarith
  have em : 0 ≤ h (m22 - 1/1000) := by simp only [hh]; nlinarith
  obtain ⟨x, ⟨x1, x2⟩, hx⟩ := intermediate_value_Icc' (by linarith) hcont ⟨ep, em⟩
  simp only [hh] at hx
  set l := -x with hl
  have l13 : 1/3 < l := by linarith
  have gap : 133/100 ≤ m11 - x := by linarith
  have gap0 : 0 < m11 - x := by linarith
  set w1 := k / (m11 - x) with hw1
  have w10 : w1 ≠ 0 := div_ne_zero kne gap0.ne'
  have w1k : w1 * (m11 - x) = k := div_mul_cancel₀ _ gap0.ne'
  have w1b : |w1| ≤ 1/2 := by
    rw [hw1, abs_div, abs_of_pos gap0, div_le_iff₀ gap0]; linarith
  have e1 : x = w1 * m12 + m22 := by
    have : (m11 - x) * (x - (w1 * m12 + m22)) = 0 := by
      have e : (m11 - x) * (x - (w1 * m12 + m22))
          = (m11 - x) * (x - m22) - (w1 * (m11 - x)) * m12 := by ring
      rw [e, w1k]; linear_combination -hx
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' gap0.ne'
    · linarith
  have l0 : l ≠ 0 := by linarith
  have zsol : ∀ t ∈ Ici (0 : ℝ), w1 * u t + v t = w1 / l * (Real.exp (l * t) - 1) := by
    refine lin_sol (y := fun t => w1 * u t + v t) l0 (by simp [u0, v0]) fun t ht => ?_
    refine (((du t ht).const_mul w1).add (dv t ht)).congr_deriv ?_
    have h21 : m21 = -k := hk
    rw [h21, hl, ← w1k]; linear_combination (v t) * e1
  -- l < 1/2 because b is square integrable
  have l12 : l < 1/2 := by
    by_contra hl2
    push Not at hl2
    have lim : Tendsto (fun t => w1 * b1 t + b2 t) atTop (𝓝 0) := by
      have := (lim1.const_mul w1).add lim2
      simpa using this
    have la : 0 < |w1 / l| := abs_pos.2 (div_ne_zero w10 l0)
    have ev : ∀ᶠ t in atTop, |w1 / l| / 2 ≤ |w1 * b1 t + b2 t| := by
      filter_upwards [exp_big (by norm_num : (0:ℝ) < 1/2) 2, eventually_ge_atTop 0] with t h1 ht
      have e : w1 * b1 t + b2 t = ex (1/2) t * (w1 / l * (Real.exp (l * t) - 1)) := by
        rw [← zsol t ht]; simp only [hb1, hb2]; ring
      have h2 : Real.exp (1/2 * t) ≤ Real.exp (l * t) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hl2 ht)
      have h3 : 1/2 ≤ ex (1/2) t * (Real.exp (l * t) - 1) := by
        have i : ex (1/2) t * Real.exp (1/2 * t) = 1 := by
          unfold ex; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have j : ex (1/2) t ≤ 1/2 := by
          have := mul_le_mul_of_nonneg_left h1 (ex_pos (1/2) t).le
          rw [i] at this; linarith
        have := mul_le_mul_of_nonneg_left h2 (ex_pos (1/2) t).le
        rw [i] at this; nlinarith
      rw [e, mul_left_comm, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤
        ex (1/2) t * (Real.exp (l * t) - 1))]
      have := mul_le_mul_of_nonneg_left h3 la.le
      linarith
    have := ge_of_tendsto lim.abs ev
    rw [abs_zero] at this; linarith
  -- the other eigenvalue
  set y := m11 + m22 - x with hy
  have y0 : 99/100 ≤ y := by linarith
  have yp : 0 < y := by linarith
  set w2 := m12 / (m11 - x) with hw2
  have w2b : |w2| ≤ 1/1000 := by
    rw [hw2, abs_div, abs_of_pos gap0, div_le_iff₀ gap0]; linarith
  have w2g : w2 * (m11 - x) = m12 := div_mul_cancel₀ _ gap0.ne'
  have w2k : w2 * k = x - m22 := by
    have : w2 * k = w1 * m12 := by rw [← w1k, ← w2g]; ring
    linarith
  have z2sol : ∀ t ∈ Ici (0 : ℝ), u t + w2 * v t = 1 / (-y) * (Real.exp (-y * t) - 1) := by
    refine lin_sol (y := fun t => u t + w2 * v t) (by linarith : -y ≠ 0) (by simp [u0, v0])
      fun t ht => ?_
    refine ((du t ht).add ((dv t ht).const_mul w2)).congr_deriv ?_
    have h21 : m21 = -k := hk
    rw [h21, hy]; linear_combination (u t) * w2k + (v t) * w2g
  have z2b : ∀ t ∈ Ici (0 : ℝ), |u t + w2 * v t| ≤ 2 := by
    intro t (ht : 0 ≤ t)
    have h1 : Real.exp (-y * t) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith)
    have h2 := Real.exp_pos (-y * t)
    rw [z2sol t ht, one_div_mul_eq_div, abs_div, abs_neg, abs_of_pos yp, div_le_iff₀ yp,
      abs_le]
    constructor <;> linarith
  set D := 1 - w1 * w2 with hD
  have Db : 99/100 ≤ D := by
    have : |w1 * w2| ≤ 1/2 * (1/1000) := by
      rw [abs_mul]; exact mul_le_mul w1b w2b (abs_nonneg _) (by norm_num)
    have := (le_abs_self _).trans this
    linarith
  have D0 : 0 < D := by linarith
  set q := w1 / l / D with hq
  have q0 : q ≠ 0 := div_ne_zero (div_ne_zero w10 l0) D0.ne'
  set R := |q| + |w1| * 2 / D with hR
  have R0 : 0 ≤ R := by positivity
  have vq : ∀ t ∈ Ici (0 : ℝ), |v t - q * Real.exp (l * t)| ≤ R := by
    intro t ht
    have h : v t - q * Real.exp (l * t) = -q - w1 * (u t + w2 * v t) / D := by
      have hv : v t * D = (w1 * u t + v t) - w1 * (u t + w2 * v t) := by rw [hD]; ring
      rw [zsol t ht] at hv
      have : v t = (w1 / l * (Real.exp (l * t) - 1) - w1 * (u t + w2 * v t)) / D := by
        rw [eq_div_iff D0.ne']; exact hv
      rw [hq]
      linear_combination this
    rw [h]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, hR, abs_div (w1 * (u t + w2 * v t)), abs_mul, abs_of_pos D0]
    have := mul_le_mul_of_nonneg_left (z2b t ht) (abs_nonneg w1)
    linarith [div_le_div_of_nonneg_right this D0.le]
  set K := 2 + |w2| * (|q| + R) with hK
  have K0 : 0 ≤ K := by positivity
  have uK : ∀ t ∈ Ici (0 : ℝ), |u t| ≤ K * Real.exp (l * t) := by
    intro t ht
    have E1 : 1 ≤ Real.exp (l * t) := Real.one_le_exp (mul_nonneg (by linarith) ht)
    have vb : |v t| ≤ (|q| + R) * Real.exp (l * t) := by
      have h2 := abs_sub_abs_le_abs_sub (v t) (q * Real.exp (l * t))
      rw [abs_mul, abs_of_pos (Real.exp_pos _)] at h2
      have h3 := vq t ht
      have h4 := mul_le_mul_of_nonneg_left E1 R0
      rw [mul_one] at h4
      rw [add_mul]
      linarith
    have e : u t = (u t + w2 * v t) - w2 * v t := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, hK]
    have := mul_le_mul_of_nonneg_left vb (abs_nonneg w2)
    rw [add_mul, mul_assoc]
    linarith [z2b t ht]
  exact diverges (p := p) hsr hsb h0 hal heps0 cu cv l13 q0 R0 K0 vq uK
    chir chib J lim

set_option maxHeartbeats 2000000 in
theorem no_improper_equilibrium (kb rbar dth : ℝ) (hkb : kb ∈ Ioc (0 : ℝ) (1 / 100))
    (hd : 1000 ≤ dth) : IsEmpty (ImproperEquilibrium (example1 kb rbar dth)) := by
  refine ⟨fun E => ?_⟩
  obtain ⟨⟨u, v, m11, m12, m21, m22, u0, v0, du, dv, i11, i12, i21, i22, e11, e12, e21, e22⟩,
    chir, chib, Jr, Jb, ir, ib, er, eb⟩ := E
  dsimp only at ir ib
  clear er eb ir
  set eps : ℝ := 1 / 10 ^ 6 with heps
  have heps0 : 0 < eps := by rw [heps]; norm_num
  have hal : ∀ t, (example1 kb rbar dth).alpha t = eps * ex 1 t := fun t => rfl
  have hth : ∀ t, (example1 kb rbar dth).theta t = ex 1 t - ex dth t := fun t => one_mul _
  have h0 : ∀ t, (example1 kb rbar dth).theta0 t = 0 := fun t => rfl
  have hsr : (example1 kb rbar dth).sr = 1 := rfl
  have hsb : (example1 kb rbar dth).sb = 1 := rfl
  have ha : (example1 kb rbar dth).a = 1 := rfl
  have hkr : (example1 kb rbar dth).kr = 1 := rfl
  have hkbe : (example1 kb rbar dth).kb = kb := rfl
  simp only [hal, hth] at i11 i12 i21 i22 e11 e12 e21 e22
  rw [ha, hsr, hkr] at e11
  rw [ha, hsb] at e12
  rw [ha, hsr] at e21
  rw [ha, hsb, hkbe] at e22
  have cu : ContinuousOn u (Ici 0) := fun t ht => (du t ht).continuousWithinAt
  have cv : ContinuousOn v (Ici 0) := fun t ht => (dv t ht).continuousWithinAt
  set b1 := fun t => ex (1/2) t * u t with hb1
  set b2 := fun t => ex (1/2) t * v t with hb2
  have c1 : ContinuousOn b1 (Ici 0) := (ex_cont _).continuousOn.mul cu
  have c2 : ContinuousOn b2 (Ici 0) := (ex_cont _).continuousOn.mul cv
  have half : ∀ t, ex (1/2) t * ex (1/2) t = ex 1 t := fun t => by
    rw [ex_mul]; norm_num
  have pr : ∀ (f g : ℝ → ℝ) t, ex 1 t * (f t * g t) = (ex (1/2) t * f t) * (ex (1/2) t * g t) := by
    intro f g t; rw [← half]; ring
  -- psi = e^(t/2) theta
  have hdd : 0 < dth - 1/2 := by linarith
  set psi := fun t => ex (1/2) t - ex (dth - 1/2) t with hpsi
  have Lpsi : L2 psi := (ex_L2 (by norm_num)).sub (ex_L2 hdd)
  have thu : ∀ (f : ℝ → ℝ) t, (ex 1 t - ex dth t) * f t = psi t * (ex (1/2) t * f t) := by
    intro f t
    have h2 : ex (dth - 1/2) t * ex (1/2) t = ex dth t := by
      rw [ex_mul]; congr 1; ring
    simp only [hpsi]; rw [← half, ← h2]; ring
  -- b in L^2
  have L1 : L2 b1 := by
    refine ⟨c1, ?_⟩
    have h : IntegrableOn (fun t => (-(1 / eps)) * (0 * u t - eps * ex 1 t * (u t * u t)))
        (Ioi 0) := i11.const_mul _
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [hb1]; rw [sq, ← pr u u]; field_simp; ring
  have L2b : L2 b2 := by
    refine ⟨c2, ?_⟩
    have hg : IntegrableOn (fun t => 2 / eps * (psi t ^ 2 / (2 * eps)
        - ((ex 1 t - ex dth t) * v t - eps * ex 1 t * (v t * v t)))) (Ioi 0) :=
      ((Lpsi.sq.div_const _).sub i22).const_mul _
    refine Integrable.mono' hg ((aesm_of_cont c2).pow 2) (ae_of_all _ fun t => ?_)
    have e1 : (ex 1 t - ex dth t) * v t - eps * ex 1 t * (v t * v t)
        = psi t * b2 t - eps * b2 t ^ 2 := by
      rw [thu v t, mul_assoc eps, pr v v t]; simp only [hb2]; ring
    rw [e1, Real.norm_of_nonneg (sq_nonneg _)]
    have e2 : 2 / eps * (psi t ^ 2 / (2 * eps) - (psi t * b2 t - eps * b2 t ^ 2))
        = b2 t ^ 2 + (psi t / eps - b2 t) ^ 2 := by field_simp; ring
    rw [e2]; nlinarith [sq_nonneg (psi t / eps - b2 t)]
  set P12 := ∫ t in Ioi 0, b1 t * b2 t with hP12
  set Y1 := ∫ t in Ioi 0, psi t * b1 t with hY1
  set Y2 := ∫ t in Ioi 0, psi t * b2 t with hY2
  -- the four entries of (37)
  have m11e : m11 = 1 + eps * nsq b1 := by
    have h : (∫ t in Ioi 0, (0 * u t - eps * ex 1 t * (u t * u t)))
        = ∫ t in Ioi 0, (-eps) * b1 t ^ 2 := by
      congr 1; funext t; rw [mul_assoc eps, pr u u t]; simp only [hb1]; ring
    rw [e11, h, MeasureTheory.integral_const_mul]; unfold nsq; ring
  have m12e : m12 = eps * P12 := by
    have h : (∫ t in Ioi 0, (0 * v t - eps * ex 1 t * (u t * v t)))
        = ∫ t in Ioi 0, (-eps) * (b1 t * b2 t) := by
      congr 1; funext t; rw [mul_assoc eps, pr u v t]; simp only [hb1, hb2]; ring
    rw [e12, h, MeasureTheory.integral_const_mul]; ring
  have m21e : m21 = -(Y1 - eps * P12) := by
    have h : (∫ t in Ioi 0, ((ex 1 t - ex dth t) * u t - eps * ex 1 t * (v t * u t)))
        = ∫ t in Ioi 0, (psi t * b1 t - eps * (b1 t * b2 t)) := by
      congr 1; funext t; rw [thu u t, mul_assoc eps, pr v u t]; simp only [hb1, hb2]; ring
    have j1 : IntegrableOn (fun t => psi t * b1 t) (Ioi 0) := Lpsi.mul L1
    have j2 : IntegrableOn (fun t => eps * (b1 t * b2 t)) (Ioi 0) := (L1.mul L2b).const_mul _
    rw [e21, h, integral_sub j1 j2, MeasureTheory.integral_const_mul]; ring
  have m22e : m22 = kb - (Y2 - eps * nsq b2) := by
    have h : (∫ t in Ioi 0, ((ex 1 t - ex dth t) * v t - eps * ex 1 t * (v t * v t)))
        = ∫ t in Ioi 0, (psi t * b2 t - eps * b2 t ^ 2) := by
      congr 1; funext t; rw [thu v t, mul_assoc eps, pr v v t]; simp only [hb2]; ring
    have j1 : IntegrableOn (fun t => psi t * b2 t) (Ioi 0) := Lpsi.mul L2b
    have j2 : IntegrableOn (fun t => eps * b2 t ^ 2) (Ioi 0) := L2b.sq.const_mul _
    rw [e22, h, integral_sub j1 j2, MeasureTheory.integral_const_mul]; unfold nsq; ring
  set k := -m21 with hk
  have ke : k = Y1 - m12 := by rw [hk, m21e, m12e]; ring
  -- the two filters
  have f1 : Filt (m11 + 1/2) b1 (fun t => ex (1/2) t - m12 * b2 t) := by
    refine ⟨by simp [hb1, u0], fun t ht => ?_, L1,
      (ex_L2 (by norm_num)).sub (L2b.smul m12)⟩
    refine ((ex_deriv (1/2) t).hasDerivWithinAt.mul (du t ht)).congr_deriv ?_
    simp only [hb1, hb2]; ring
  have f2 : Filt (m22 + 1/2) b2 (fun t => k * b1 t) := by
    refine ⟨by simp [hb2, v0], fun t ht => ?_, L2b, L1.smul k⟩
    refine ((ex_deriv (1/2) t).hasDerivWithinAt.mul (dv t ht)).congr_deriv ?_
    simp only [hb1, hb2, hk]; ring
  -- bounds from the (1,1) entry
  set s := √(nsq b1) with hs
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have ss : s ^ 2 = nsq b1 := Real.sq_sqrt (nsq_nonneg _)
  have nhalf : nsq (ex (1/2)) = 1 := by rw [nsq_ex (by norm_num)]; norm_num
  have F : (3/2 + eps * s ^ 2) * s ^ 2 + eps * P12 ^ 2 ≤ s := by
    have en := f1.energy
    have j1 : IntegrableOn (fun t => ex (1/2) t * b1 t) (Ioi 0) := (ex_L2 (by norm_num)).mul L1
    have j2 : IntegrableOn (fun t => m12 * (b1 t * b2 t)) (Ioi 0) := (L1.mul L2b).const_mul _
    have h : (∫ t in Ioi 0, b1 t * (ex (1/2) t - m12 * b2 t))
        = (∫ t in Ioi 0, ex (1/2) t * b1 t) - m12 * P12 := by
      rw [hP12, ← MeasureTheory.integral_const_mul, ← integral_sub j1 j2]
      congr 1; funext t; ring
    rw [h] at en
    have c := (le_abs_self _).trans (cs1 (ex_L2 (by norm_num : (0:ℝ) < 1/2)) L1 nhalf.le)
    rw [← ss, m11e, ← ss, m12e] at en
    rw [← hs] at c
    nlinarith
  have s23 : s ≤ 2/3 := by
    by_contra h
    push Not at h
    have : 0 ≤ eps * s ^ 2 * s ^ 2 + eps * P12 ^ 2 := by positivity
    nlinarith
  have s2 : s ^ 2 ≤ 4/9 := by nlinarith
  have P1 : eps * P12 ^ 2 ≤ 2/3 := by
    have : 0 ≤ (3/2 + eps * s ^ 2) * s ^ 2 := by positivity
    linarith
  have m12b : |m12| ≤ 817/1000000 := by
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    have h : m12 ^ 2 = eps * (eps * P12 ^ 2) := by rw [m12e]; ring
    rw [h]
    exact (mul_le_mul_of_nonneg_left P1 heps0.le).trans (by rw [heps]; norm_num)
  have m11a : 1 ≤ m11 := by
    rw [m11e]; have := mul_nonneg heps0.le (nsq_nonneg b1); linarith
  have m11b : m11 ≤ 1 + eps * (4/9) := by
    rw [m11e, ← ss]; linarith [mul_le_mul_of_nonneg_left s2 heps0.le]
  have npsi : nsq psi ≤ 1 := by
    have h : ∫ t in Ioi 0, psi t ^ 2 ≤ ∫ t in Ioi 0, ex 1 t := by
      refine integral_mono_ae Lpsi.sq (ex_int one_pos) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 0 < t) => ?_)
      have h1 : ex (dth - 1/2) t ≤ ex (1/2) t := by
        unfold ex
        exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) ht.le))
      have h2 := ex_pos (dth - 1/2) t
      have h3 : psi t ^ 2 ≤ ex (1/2) t ^ 2 :=
        pow_le_pow_left₀ (by simp only [hpsi]; linarith) (by simp only [hpsi]; linarith) 2
      rwa [sq (ex (1/2) t), half] at h3
    rw [ex_integral one_pos] at h
    unfold nsq; linarith
  have Y1b : |Y1| ≤ 2/3 := (cs1 Lpsi L1 npsi).trans s23
  have kb1 : |k| ≤ 668/1000 := by
    rw [ke]
    refine (abs_sub _ _).trans ?_
    linarith
  -- k is not zero
  have kne : k ≠ 0 := by
    intro hk0
    have v00 : ∀ t ∈ Ici (0 : ℝ), v t = 0 := by
      refine lin_zero (m := -m22) v0 fun t ht => (dv t ht).congr_deriv ?_
      have : m21 = 0 := by rw [hk] at hk0; linarith
      rw [this]; ring
    have P0 : P12 = 0 := by
      rw [hP12]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t (ht : 0 < t) => ?_
      simp only [hb2]; rw [v00 t ht.le]; ring
    have m120 : m12 = 0 := by rw [m12e, P0, mul_zero]
    have Y10 : Y1 = 0 := by
      have := ke; rw [m120, sub_zero] at this; rw [← this]; exact hk0
    have W : ∀ c : ℝ, 0 < c → (m11 + 1/2 + c) * (∫ t in Ioi 0, ex c t * b1 t) = 1 / (c + 1/2) := by
      intro c hc
      rw [f1.weighted hc, m120]
      simp only [zero_mul, sub_zero]
      exact int_ex_ex hc (by norm_num)
    have A := W (1/2) (by norm_num)
    have B := W (dth - 1/2) hdd
    set X := ∫ t in Ioi 0, ex (1/2) t * b1 t with hX
    set Z := ∫ t in Ioi 0, ex (dth - 1/2) t * b1 t with hZ
    have XZ : Y1 = X - Z := by
      have j1 : IntegrableOn (fun t => ex (1/2) t * b1 t) (Ioi 0) := (ex_L2 (by norm_num)).mul L1
      have j2 : IntegrableOn (fun t => ex (dth - 1/2) t * b1 t) (Ioi 0) := (ex_L2 hdd).mul L1
      rw [hY1, hX, hZ, ← integral_sub j1 j2]
      congr 1; funext t; simp only [hpsi]; ring
    have XeZ : X = Z := by linarith
    rw [show (1/2 : ℝ) + 1/2 = 1 by norm_num, div_one] at A
    rw [show dth - 1/2 + 1/2 = dth by ring, ← XeZ] at B
    have h1 : (dth - 1 ) * X = 1 / dth - 1 := by linear_combination B - A
    have d0 : 0 < dth := by linarith
    have h2 : 1 / dth < 1 := by rw [div_lt_one d0]; linarith
    have Xpos : 0 < X := by
      have : 0 < m11 + 1/2 + 1/2 := by linarith
      refine pos_of_mul_pos_right (a := m11 + 1/2 + 1/2) ?_ this.le
      rw [A]; norm_num
    have : 0 < (dth - 1) * X := mul_pos (by linarith) Xpos
    linarith
  -- the case of a slow eigenvalue
  have m22a : -(34/100) < m22 := by
    by_contra hm
    push Not at hm
    exact slow_false (p := example1 kb rbar dth) hsr hsb h0 hal heps0 u0 v0 du dv
      (by rw [hk, neg_neg]) (fun t => rfl) (fun t => rfl) f1.lim f2.lim m11a m12b kb1 kne hm
      chir chib Jb ib
  -- the L^2 bounds in the remaining case
  set n := m22 + 1/2 with hn
  have n0 : 16/100 ≤ n := by linarith
  have t2 : √(nsq b2) ≤ 279/100 := by
    have g := f2.gain (by linarith : 0 ≤ n)
    have e : nsq (fun t => k * b1 t) = k ^ 2 * nsq b1 := by
      unfold nsq; rw [← MeasureTheory.integral_const_mul]; congr 1; funext t; ring
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, ← hs] at g
    have h1 : |k| * s ≤ 668/1000 * (2/3) := mul_le_mul kb1 s23 s0 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right n0 (Real.sqrt_nonneg (nsq b2))
    linarith
  have P22 : nsq b2 ≤ 779/100 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) t2 2
    rw [Real.sq_sqrt (nsq_nonneg _)] at h
    exact h.trans (by norm_num)
  set d := fun t => b1 t - b0 t with hd'
  have Ld : L2 d := L1.sub b0_L2
  set g := fun t => (-(m11 - 1)) * b1 t + (-m12) * b2 t with hg'
  have fd : Filt (3/2) d g := by
    refine ⟨by simp only [hd']; rw [f1.y0, b0_filt.y0, sub_zero], fun t ht => ?_, Ld,
      (L1.smul _).add (L2b.smul _)⟩
    refine ((f1.dy t ht).sub (b0_filt.dy t ht)).congr_deriv ?_
    simp only [hd', hg']; ring
  have gb : √(nsq g) ≤ 2295/1000000 := by
    refine (L2.tri L1 L2b _ _).trans ?_
    rw [abs_neg, abs_neg, ← hs, abs_of_nonneg (by linarith : 0 ≤ m11 - 1)]
    have h1 : (m11 - 1) * s ≤ eps * (4/9) * (2/3) :=
      mul_le_mul (by linarith) s23 s0 (by positivity)
    have h2 : |m12| * √(nsq b2) ≤ 817/1000000 * (279/100) :=
      mul_le_mul m12b t2 (Real.sqrt_nonneg _) (by norm_num)
    refine (add_le_add h1 h2).trans ?_
    rw [heps]; norm_num
  have db : √(nsq d) ≤ 153/100000 := by
    have := fd.gain (by norm_num)
    linarith
  -- k is close to I
  have Y1I : Y1 = (∫ t in Ioi 0, psi t * b0 t) + ∫ t in Ioi 0, psi t * d t := by
    have j1 : IntegrableOn (fun t => psi t * b0 t) (Ioi 0) := Lpsi.mul b0_L2
    have j2 : IntegrableOn (fun t => psi t * d t) (Ioi 0) := Lpsi.mul Ld
    rw [hY1, ← integral_add j1 j2]
    congr 1; funext t; simp only [hd']; ring
  set sig := 1 / dth - 1 / (dth + 1) with hsig
  have d0 : 0 < dth := by linarith
  have sig_e : sig = 1 / (dth * (dth + 1)) := by
    rw [hsig]; field_simp; ring
  have sig0 : 0 ≤ sig := by rw [sig_e]; positivity
  have sig1 : sig ≤ 1/1000000 := by
    rw [sig_e]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have eb0 : ∫ t in Ioi 0, ex (1/2) t * b0 t = 1/2 := by
    rw [int_ex_b0 (by norm_num)]; norm_num
  have ebd : ∫ t in Ioi 0, ex (dth - 1/2) t * b0 t = sig := by
    rw [int_ex_b0 hdd, hsig]; congr 2 <;> ring
  have Ie : ∫ t in Ioi 0, psi t * b0 t = 1/2 - sig := by
    have j1 : IntegrableOn (fun t => ex (1/2) t * b0 t) (Ioi 0) := (ex_L2 (by norm_num)).mul b0_L2
    have j2 : IntegrableOn (fun t => ex (dth - 1/2) t * b0 t) (Ioi 0) := (ex_L2 hdd).mul b0_L2
    rw [← eb0, ← ebd, ← integral_sub j1 j2]
    congr 1; funext t; simp only [hpsi]; ring
  have k497 : 497/1000 ≤ k := by
    have h := (abs_le.1 ((cs1 Lpsi Ld npsi).trans db)).1
    have h' := (abs_le.1 m12b).2
    rw [ke, Y1I, Ie]; linarith
  -- the (2,2) entry
  set X1 := ∫ t in Ioi 0, ex (1/2) t * b1 t with hX1
  set X2 := ∫ t in Ioi 0, ex (dth - 1/2) t * b1 t with hX2
  set e1 := ∫ t in Ioi 0, ex (1/2) t * d t with he1
  set e2 := ∫ t in Ioi 0, ex (dth - 1/2) t * d t with he2
  have X1e : X1 = 1/2 + e1 := by
    have j1 : IntegrableOn (fun t => ex (1/2) t * b0 t) (Ioi 0) := (ex_L2 (by norm_num)).mul b0_L2
    have j2 : IntegrableOn (fun t => ex (1/2) t * d t) (Ioi 0) := (ex_L2 (by norm_num)).mul Ld
    rw [← eb0, he1, ← integral_add j1 j2, hX1]
    congr 1; funext t; simp only [hd']; ring
  have X2e : X2 = sig + e2 := by
    have j1 : IntegrableOn (fun t => ex (dth - 1/2) t * b0 t) (Ioi 0) := (ex_L2 hdd).mul b0_L2
    have j2 : IntegrableOn (fun t => ex (dth - 1/2) t * d t) (Ioi 0) := (ex_L2 hdd).mul Ld
    rw [← ebd, he2, ← integral_add j1 j2, hX2]
    congr 1; funext t; simp only [hd']; ring
  have e1b : |e1| ≤ 153/100000 := (cs1 (ex_L2 (by norm_num)) Ld nhalf.le).trans db
  have e2b : |e2| ≤ 153/100000 := by
    refine (cs1 (ex_L2 hdd) Ld ?_).trans db
    rw [nsq_ex hdd, div_le_one (by linarith)]; linarith
  have np : 0 < m22 + 1 := by linarith
  have md : 0 < m22 + dth := by linarith
  have A1 : (m22 + 1) * (∫ t in Ioi 0, ex (1/2) t * b2 t) = k * X1 := by
    have h := f2.weighted (show (0:ℝ) < 1/2 by norm_num)
    simp only [mul_left_comm _ k] at h
    rw [MeasureTheory.integral_const_mul, ← hX1] at h
    rw [← h, hn]; ring
  have A2 : (m22 + dth) * (∫ t in Ioi 0, ex (dth - 1/2) t * b2 t) = k * X2 := by
    have h := f2.weighted hdd
    simp only [mul_left_comm _ k] at h
    rw [MeasureTheory.integral_const_mul, ← hX2] at h
    rw [← h, hn]; ring
  have Y2e : Y2 = k * (X1 / (m22 + 1) - X2 / (m22 + dth)) := by
    have j1 : IntegrableOn (fun t => ex (1/2) t * b2 t) (Ioi 0) := (ex_L2 (by norm_num)).mul L2b
    have j2 : IntegrableOn (fun t => ex (dth - 1/2) t * b2 t) (Ioi 0) := (ex_L2 hdd).mul L2b
    have h : Y2 = (∫ t in Ioi 0, ex (1/2) t * b2 t) - ∫ t in Ioi 0, ex (dth - 1/2) t * b2 t := by
      rw [hY2, ← integral_sub j1 j2]
      congr 1; funext t; simp only [hpsi]; ring
    have c1 : (∫ t in Ioi 0, ex (1/2) t * b2 t) = k * X1 / (m22 + 1) := by
      rw [eq_div_iff np.ne', mul_comm]; exact A1
    have c2 : (∫ t in Ioi 0, ex (dth - 1/2) t * b2 t) = k * X2 / (m22 + dth) := by
      rw [eq_div_iff md.ne', mul_comm]; exact A2
    rw [h, c1, c2]; ring
  -- contradiction
  set W := (1/2) / (m22 + 1) - sig / (m22 + dth) with hW
  set Er := e1 / (m22 + 1) - e2 / (m22 + dth) with hEr
  have Y2W : Y2 = k * (W + Er) := by rw [Y2e, X1e, X2e, hW, hEr]; ring
  have ErB : |Er| ≤ 234/100000 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos np, abs_of_pos md]
    have h1 : |e1| / (m22 + 1) ≤ (153/100000) / (66/100) :=
      div_le_div₀ (by norm_num) e1b (by norm_num) (by linarith)
    have h2 : |e2| / (m22 + dth) ≤ (153/100000) / 999 :=
      div_le_div₀ (by norm_num) e2b (by norm_num) (by linarith)
    exact (add_le_add h1 h2).trans (by norm_num)
  have Wlow : (1/2 - 1/1000000) / (m22 + 1) ≤ W := by
    have h1 : sig / (m22 + dth) ≤ (1/1000000) / (m22 + 1) :=
      div_le_div₀ (by norm_num) sig1 np (by linarith)
    rw [hW, sub_div]; linarith
  have W0 : 0 ≤ W := le_trans (div_nonneg (by norm_num) np.le) Wlow
  have kE : |k * Er| ≤ 668/1000 * (234/100000) := by
    rw [abs_mul]; exact mul_le_mul kb1 ErB (abs_nonneg _) (by norm_num)
  have eP : eps * nsq b2 ≤ eps * (779/100) := mul_le_mul_of_nonneg_left P22 heps0.le
  have kW : 497/1000 * ((1/2 - 1/1000000) / (m22 + 1)) ≤ k * W :=
    mul_le_mul k497 Wlow (div_nonneg (by norm_num) np.le) (by linarith)
  have main : m22 - kb + k * W = eps * nsq b2 - k * Er := by
    have h := m22e
    rw [Y2W] at h
    linear_combination h
  have last : (m22 + 1) - 101/100 + 497/1000 * (1/2 - 1/1000000) / (m22 + 1) ≤ 16/10000 := by
    have h1 := (abs_le.1 kE).1
    have h2 := hkb.2
    have h3 : eps * (779/100) ≤ 1/100000 := by rw [heps]; norm_num
    have h4 : eps * nsq b2 ≤ 1/100000 := eP.trans h3
    have h5 : m22 - 1/100 + 497/1000 * ((1/2 - 1/1000000) / (m22 + 1)) ≤ 16/10000 := by
      have alg : ∀ x y z w t c : ℝ, t ≤ w → x - y + w = z - c → -(668/1000 * (234/100000)) ≤ c →
          y ≤ 1/100 → z ≤ 1/100000 → x - 1/100 + t ≤ 16/10000 := by
        intros; linarith
      exact alg _ _ _ _ _ _ kW main h1 h2 h4
    rw [mul_div_assoc (497/1000 : ℝ)]
    linarith only [h5]
  have fin := mul_le_mul_of_nonneg_right last np.le
  rw [add_mul, div_mul_cancel₀ _ np.ne'] at fin
  nlinarith [sq_nonneg (m22 + 1 - 66/100)]

/- With (42) as an absolutely convergent integral. -/
theorem no_equilibrium (kb rbar dth : ℝ) (hkb : kb ∈ Ioc (0 : ℝ) (1 / 100)) (hd : 1000 ≤ dth) :
    IsEmpty (Equilibrium (example1 kb rbar dth)) :=
  ⟨fun e => (no_improper_equilibrium kb rbar dth hkb hd).false e.toImproper⟩

/-! ## The negation of Theorem 1 -/

theorem theorem1_small_kappa_false_improper :
    ¬ Theorem1_small_kappa (fun p => Nonempty (ImproperEquilibrium p)) := by
  intro h
  obtain ⟨T, hT⟩ := h 1 1 1 1 1 (1 / 10 ^ 6) 1 1 one_pos one_pos one_pos one_pos one_pos
    (by norm_num) one_pos one_pos
  obtain ⟨eps, heps, H⟩ := hT (max T 1000) (le_max_left _ _)
  set kb := min (eps / 2) (1 / 100) with hk
  have k0 : 0 < kb := lt_min (by linarith) (by norm_num)
  obtain ⟨E⟩ := H kb ⟨k0, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  exact (no_improper_equilibrium kb 1 _ ⟨k0, min_le_right _ _⟩ (le_max_right _ _)).false E

theorem theorem1_product_false_improper :
    ¬ Theorem1_product (fun p => Nonempty (ImproperEquilibrium p)) := by
  intro h
  obtain ⟨T, hT⟩ := h 1 (1 / 100) 1 1 1 1 (1 / 10 ^ 6) 1 1 one_pos (by norm_num) one_pos one_pos
    one_pos one_pos (by norm_num) one_pos one_pos (by norm_num)
  obtain ⟨E⟩ := hT (max T 1000) (le_max_left _ _)
  exact (no_improper_equilibrium (1 / 100) 1 _ ⟨by norm_num, le_rfl⟩ (le_max_right _ _)).false E

theorem theorem1_small_kappa_false :
    ¬ Theorem1_small_kappa (fun p => Nonempty (Equilibrium p)) := fun h =>
  theorem1_small_kappa_false_improper fun kr sr sb a rbar al th da h1 h2 h3 h4 h5 h6 h7 h8 => by
    obtain ⟨T, hT⟩ := h kr sr sb a rbar al th da h1 h2 h3 h4 h5 h6 h7 h8
    refine ⟨T, fun dth hd => ?_⟩
    obtain ⟨eps, heps, H⟩ := hT dth hd
    exact ⟨eps, heps, fun kb hkb => (H kb hkb).map Equilibrium.toImproper⟩

theorem theorem1_product_false :
    ¬ Theorem1_product (fun p => Nonempty (Equilibrium p)) := fun h =>
  theorem1_product_false_improper
    fun kr kb sr sb a rbar al th da h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by
      obtain ⟨T, hT⟩ := h kr kb sr sb a rbar al th da h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      exact ⟨T, fun dth hd => (hT dth hd).map Equilibrium.toImproper⟩


/-! ## (37) read as improper integrals too -/

/- Loadings and M where each integral in (37) is only the limit of int_0^T. -/
structure ImproperLoadings (p : Params) where
  u : ℝ → ℝ
  v : ℝ → ℝ
  m11 : ℝ
  m12 : ℝ
  m21 : ℝ
  m22 : ℝ
  u0 : u 0 = 0
  v0 : v 0 = 0
  du : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (1 - (m11 * u t + m12 * v t)) (Ici 0) t
  dv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt v (0 - (m21 * u t + m22 * v t)) (Ici 0) t
  J11 : ℝ
  J12 : ℝ
  J21 : ℝ
  J22 : ℝ
  i11 : Tendsto (fun T => ∫ t in (0 : ℝ)..T, (0 * u t - p.alpha t * (u t * u t))) atTop (𝓝 J11)
  i12 : Tendsto (fun T => ∫ t in (0 : ℝ)..T, (0 * v t - p.alpha t * (u t * v t))) atTop (𝓝 J12)
  i21 : Tendsto (fun T => ∫ t in (0 : ℝ)..T,
    (p.theta t * u t - p.alpha t * (v t * u t))) atTop (𝓝 J21)
  i22 : Tendsto (fun T => ∫ t in (0 : ℝ)..T,
    (p.theta t * v t - p.alpha t * (v t * v t))) atTop (𝓝 J22)
  e11 : m11 = p.kr - p.a * J11 * p.sr ^ 2
  e12 : m12 = 0 - p.a * J12 * p.sb ^ 2
  e21 : m21 = 0 - p.a * J21 * p.sr ^ 2
  e22 : m22 = p.kb - p.a * J22 * p.sb ^ 2

/- In the example the two readings of (37) agree. -/
lemma improper_loadings_integrable (kb rbar dth : ℝ) (hd : 1000 ≤ dth)
    (E : ImproperLoadings (example1 kb rbar dth)) :
    ∃ F : Loadings (example1 kb rbar dth), F.u = E.u ∧ F.v = E.v := by
  obtain ⟨u, v, m11, m12, m21, m22, u0, v0, du, dv, J11, J12, J21, J22, i11, i12, i21, i22,
    e11, e12, e21, e22⟩ := E
  dsimp only
  set eps : ℝ := 1 / 10 ^ 6 with heps
  have heps0 : 0 < eps := by rw [heps]; norm_num
  have hal : ∀ t, (example1 kb rbar dth).alpha t = eps * ex 1 t := fun t => rfl
  have hth : ∀ t, (example1 kb rbar dth).theta t = ex 1 t - ex dth t := fun t => one_mul _
  have cu : ContinuousOn u (Ici 0) := fun t ht => (du t ht).continuousWithinAt
  have cv : ContinuousOn v (Ici 0) := fun t ht => (dv t ht).continuousWithinAt
  set b1 := fun t => ex (1/2) t * u t with hb1
  set b2 := fun t => ex (1/2) t * v t with hb2
  have c1 : ContinuousOn b1 (Ici 0) := (ex_cont _).continuousOn.mul cu
  have c2 : ContinuousOn b2 (Ici 0) := (ex_cont _).continuousOn.mul cv
  have half : ∀ t, ex (1/2) t * ex (1/2) t = ex 1 t := fun t => by
    rw [ex_mul]; norm_num
  have pr : ∀ (f g : ℝ → ℝ) t, ex 1 t * (f t * g t) = (ex (1/2) t * f t) * (ex (1/2) t * g t) := by
    intro f g t; rw [← half]; ring
  have hdd : 0 < dth - 1/2 := by linarith
  set psi := fun t => ex (1/2) t - ex (dth - 1/2) t with hpsi
  have Lpsi : L2 psi := (ex_L2 (by norm_num)).sub (ex_L2 hdd)
  have thu : ∀ (f : ℝ → ℝ) t, (ex 1 t - ex dth t) * f t = psi t * (ex (1/2) t * f t) := by
    intro f t
    have h2 : ex (dth - 1/2) t * ex (1/2) t = ex dth t := by
      rw [ex_mul]; congr 1; ring
    simp only [hpsi]; rw [← half, ← h2]; ring
  have icc : ∀ {f : ℝ → ℝ}, ContinuousOn f (Ici 0) → ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable f volume 0 T := by
    intro f hf T hT
    refine (hf.mono fun x hx => ?_).intervalIntegrable
    rw [uIcc_of_le hT] at hx; exact hx.1
  -- bounded partial integrals of a square give a square integrable function
  have sqint : ∀ {f : ℝ → ℝ}, ContinuousOn f (Ici 0) → ∀ B : ℝ,
      (∀ᶠ T in atTop, ∫ t in (0 : ℝ)..T, f t ^ 2 ≤ B) → L2 f := by
    intro f hf B hB
    refine ⟨hf, ?_⟩
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (l := atTop) (b := id) B 0
      (fun T => ?_) tendsto_id ?_
    · have h : ContinuousOn (fun t => f t ^ 2) (Icc 0 (id T)) := (hf.pow 2).mono fun x hx => hx.1
      exact (h.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    · filter_upwards [hB] with T hT
      simpa only [Real.norm_of_nonneg (sq_nonneg _), id] using hT
  have L1 : L2 b1 := by
    refine sqint c1 (-J11 / eps + 1) ?_
    have lim := i11.neg.div_const eps
    filter_upwards [lim.eventually_le_const (by linarith : -J11 / eps < -J11 / eps + 1),
      eventually_ge_atTop 0] with T hT h0
    refine le_trans (le_of_eq ?_) hT
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_div]
    congr 1; funext t; rw [hal, mul_assoc eps, pr u u t]; simp only [hb1]; field_simp; ring
  have L2b : L2 b2 := by
    set G := ∫ t in Ioi 0, psi t ^ 2 with hG
    refine sqint c2 (2 / eps * (G / (2 * eps) - J22) + 1) ?_
    have lim := ((tendsto_const_nhds (x := G / (2 * eps))).sub i22).const_mul (2 / eps)
    filter_upwards [lim.eventually_le_const (lt_add_one _), eventually_ge_atTop 0] with T hT h0
    refine le_trans ?_ hT
    have cf : ContinuousOn (fun t => psi t * b2 t - eps * b2 t ^ 2) (Ici 0) :=
      (Lpsi.cont.mul c2).sub (continuousOn_const.mul (c2.pow 2))
    have e1 : (∫ t in (0 : ℝ)..T, ((example1 kb rbar dth).theta t * v t
          - (example1 kb rbar dth).alpha t * (v t * v t)))
        = ∫ t in (0 : ℝ)..T, (psi t * b2 t - eps * b2 t ^ 2) := by
      congr 1; funext t; rw [hth, hal, thu v t, mul_assoc eps, pr v v t]; simp only [hb2]; ring
    rw [e1]
    have ip : IntervalIntegrable (fun t => psi t ^ 2) volume 0 T := icc (Lpsi.cont.pow 2) T h0
    have ib : IntervalIntegrable (fun t => b2 t ^ 2) volume 0 T := icc (c2.pow 2) T h0
    have le1 : ∫ t in (0 : ℝ)..T, psi t ^ 2 ≤ G := by
      rw [integral_of_le h0]
      exact setIntegral_mono_set Lpsi.sq (ae_of_all _ fun t => sq_nonneg _)
        (ae_of_all _ fun t ht => ht.1)
    have mono : ∫ t in (0 : ℝ)..T, (eps / 2 * b2 t ^ 2)
        ≤ ∫ t in (0 : ℝ)..T, (psi t ^ 2 / (2 * eps) - (psi t * b2 t - eps * b2 t ^ 2)) := by
      refine integral_mono_on h0 (ib.const_mul _) ((ip.div_const _).sub (icc cf T h0))
        fun t _ => ?_
      have e : psi t ^ 2 / (2 * eps) - (psi t * b2 t - eps * b2 t ^ 2) - eps / 2 * b2 t ^ 2
          = (psi t - eps * b2 t) ^ 2 / (2 * eps) := by field_simp; ring
      have : 0 ≤ (psi t - eps * b2 t) ^ 2 / (2 * eps) := by positivity
      linarith
    rw [intervalIntegral.integral_const_mul, integral_sub (ip.div_const _) (icc cf T h0),
      intervalIntegral.integral_div] at mono
    have h2 := div_le_div_of_nonneg_right le1 (by positivity : (0:ℝ) ≤ 2 * eps)
    have h3 := mul_le_mul_of_nonneg_left (mono.trans (sub_le_sub_right h2 _))
      (by positivity : (0:ℝ) ≤ 2 / eps)
    refine le_trans (le_of_eq ?_) h3
    field_simp
  -- absolute integrability of the four entries
  have a11 : IntegrableOn (fun t => 0 * u t - (example1 kb rbar dth).alpha t * (u t * u t))
      (Ioi 0) := by
    refine IntegrableOn.congr_fun (L1.sq.const_mul (-eps)) (fun t _ => ?_) measurableSet_Ioi
    
    rw [hal, mul_assoc eps, pr u u t]; simp only [hb1]; ring
  have a12 : IntegrableOn (fun t => 0 * v t - (example1 kb rbar dth).alpha t * (u t * v t))
      (Ioi 0) := by
    refine IntegrableOn.congr_fun ((L1.mul L2b).const_mul (-eps)) (fun t _ => ?_) measurableSet_Ioi
    
    rw [hal, mul_assoc eps, pr u v t]; simp only [hb1, hb2]; ring
  have a21 : IntegrableOn (fun t => (example1 kb rbar dth).theta t * u t
      - (example1 kb rbar dth).alpha t * (v t * u t)) (Ioi 0) := by
    refine IntegrableOn.congr_fun ((Lpsi.mul L1).sub ((L2b.mul L1).const_mul eps)) (fun t _ => ?_)
      measurableSet_Ioi
    simp only [Pi.sub_apply]
    rw [hth, hal, thu u t, mul_assoc eps, pr v u t]
  have a22 : IntegrableOn (fun t => (example1 kb rbar dth).theta t * v t
      - (example1 kb rbar dth).alpha t * (v t * v t)) (Ioi 0) := by
    refine IntegrableOn.congr_fun ((Lpsi.mul L2b).sub ((L2b.mul L2b).const_mul eps)) (fun t _ => ?_)
      measurableSet_Ioi
    simp only [Pi.sub_apply]
    rw [hth, hal, thu v t, mul_assoc eps, pr v v t]
  have val : ∀ {f : ℝ → ℝ} {J : ℝ}, IntegrableOn f (Ioi 0) →
      Tendsto (fun T => ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 J) → J = ∫ t in Ioi 0, f t :=
    fun hf h => tendsto_nhds_unique h (intervalIntegral_tendsto_integral_Ioi 0 hf tendsto_id)
  rw [val a11 i11] at e11
  rw [val a12 i12] at e12
  rw [val a21 i21] at e21
  rw [val a22 i22] at e22
  exact ⟨⟨u, v, m11, m12, m21, m22, u0, v0, du, dv, a11, a12, a21, a22, e11, e12, e21, e22⟩,
    rfl, rfl⟩

/- No equilibrium when every integral, in (37) and in (42), is read as an improper limit. -/
theorem no_equilibrium_all_improper (kb rbar dth : ℝ) (hkb : kb ∈ Ioc (0 : ℝ) (1 / 100))
    (hd : 1000 ≤ dth) (E : ImproperLoadings (example1 kb rbar dth)) (chir chib Jr Jb : ℝ)
    (ir : Tendsto (fun T => ∫ t in (0 : ℝ)..T, ((example1 kb rbar dth).theta0 t
      - (example1 kb rbar dth).alpha t * Cfun (example1 kb rbar dth) E.u E.v chir chib t) * E.u t)
      atTop (𝓝 Jr))
    (ib : Tendsto (fun T => ∫ t in (0 : ℝ)..T, ((example1 kb rbar dth).theta0 t
      - (example1 kb rbar dth).alpha t * Cfun (example1 kb rbar dth) E.u E.v chir chib t) * E.v t)
      atTop (𝓝 Jb))
    (er : chir = (example1 kb rbar dth).rbar * (example1 kb rbar dth).kr
      + (example1 kb rbar dth).a * (example1 kb rbar dth).sr ^ 2 * Jr)
    (eb : chib = 0 + (example1 kb rbar dth).a * (example1 kb rbar dth).sb ^ 2 * Jb) : False := by
  obtain ⟨F, hu, hv⟩ := improper_loadings_integrable kb rbar dth hd E
  rw [← hu, ← hv] at ir ib
  exact (no_improper_equilibrium kb rbar dth hkb hd).false
    ⟨F, chir, chib, Jr, Jb, ir, ib, er, eb⟩

/-! ## The definitions can be satisfied -/

/- Without risk aversion (a = 0, outside Theorem 1) there is an equilibrium: a check that the
definitions of Loadings and Equilibrium are not contradictory. -/
theorem satisfiable_without_risk_aversion (kb rbar al th dth : ℝ) (hd : 1 ≤ dth) :
    Nonempty (Equilibrium (thm1 1 kb 1 1 0 rbar al th 1 dth)) := by
  set p := thm1 1 kb 1 1 0 rbar al th 1 dth with hp
  set u : ℝ → ℝ := fun t => 1 - ex 1 t with hu
  set v : ℝ → ℝ := fun _ => 0 with hv
  have hal : ∀ t, p.alpha t = al * ex 1 t := fun t => rfl
  have hth : ∀ t, p.theta t = th * (ex 1 t - ex dth t) := fun t => rfl
  have h0 : ∀ t, p.theta0 t = 0 := fun t => rfl
  have cu : Continuous u := continuous_const.sub (ex_cont 1)
  have ub : ∀ t ∈ Ioi (0 : ℝ), |u t| ≤ 1 := by
    intro t (ht : 0 < t)
    have h1 : ex 1 t ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 := ex_pos 1 t
    simp only [hu]; rw [abs_le]; constructor <;> linarith
  -- a function bounded by a multiple of e^(-t/2) is integrable
  have dom : ∀ (f : ℝ → ℝ) (K : ℝ), Continuous f → (∀ t ∈ Ioi (0 : ℝ), |f t| ≤ K * ex (1/2) t) →
      IntegrableOn f (Ioi 0) := by
    intro f K hf hb
    refine Integrable.mono' ((ex_int (by norm_num : (0:ℝ) < 1/2)).const_mul K)
      hf.aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => hb t ht)
  have e1h : ∀ t ∈ Ioi (0 : ℝ), ex 1 t ≤ ex (1/2) t := by
    intro t (ht : 0 < t)
    exact Real.exp_le_exp.2 (by linarith)
  have i1 : IntegrableOn (fun t => ex 1 t * (u t * u t)) (Ioi 0) := by
    refine dom _ 1 ((ex_cont 1).mul (cu.mul cu)) fun t ht => ?_
    rw [abs_mul, abs_of_pos (ex_pos 1 t), abs_mul, one_mul]
    have h1 := ub t ht
    refine le_trans (mul_le_of_le_one_right (ex_pos 1 t).le ?_) (e1h t ht)
    exact (mul_le_mul h1 h1 (abs_nonneg _) zero_le_one).trans (one_mul _).le
  have i2 : IntegrableOn (fun t => (ex 1 t - ex dth t) * u t) (Ioi 0) := by
    refine dom _ 2 (((ex_cont 1).sub (ex_cont dth)).mul cu) fun t ht => ?_
    have h1 := ub t ht
    have h2 : ex dth t ≤ ex 1 t := by
      have ht' : (0:ℝ) < t := ht
      exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hd ht'.le))
    have h3 := ex_pos dth t
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ ex 1 t - ex dth t)]
    refine le_trans (mul_le_of_le_one_right (by linarith) h1) ?_
    have := e1h t ht
    have := ex_pos (1/2) t
    linarith
  set chir : ℝ := rbar with hchir
  have Cc : Continuous (Cfun p u v chir 0) := by
    have hw : Continuous fun s => p.sr ^ 2 * u s ^ 2 + p.sb ^ 2 * v s ^ 2 :=
      (continuous_const.mul (cu.pow 2)).add (continuous_const.mul (continuous_const.pow 2))
    unfold Cfun
    exact (((continuous_primitive (fun a b => cu.intervalIntegrable a b) 0).mul
      continuous_const).add ((continuous_primitive
        (fun a b => (continuous_const : Continuous v).intervalIntegrable a b) 0).mul
      continuous_const)).sub (continuous_const.mul
        (continuous_primitive (fun a b => hw.intervalIntegrable a b) 0))
  have Cb : ∀ t ∈ Ioi (0 : ℝ), |Cfun p u v chir 0 t| ≤ (|chir| + 1) * t := by
    intro t (ht : 0 < t)
    have bnd : ∀ (f : ℝ → ℝ), (∀ s ∈ Ioi (0 : ℝ), |f s| ≤ 1) →
        |∫ s in (0 : ℝ)..t, f s| ≤ t := by
      intro f hf
      have := norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := 1) (f := f)
        (fun s hs => by rw [uIoc_of_le ht.le] at hs; exact hf s hs.1)
      simpa [Real.norm_eq_abs, abs_of_pos ht] using this
    have a1 := bnd u ub
    have a2 := bnd (fun s => p.sr ^ 2 * u s ^ 2 + p.sb ^ 2 * v s ^ 2) fun s hs => by
      have h1 := ub s hs
      have e : p.sr ^ 2 * u s ^ 2 + p.sb ^ 2 * v s ^ 2 = u s ^ 2 := by
        have s1 : p.sr = 1 := rfl
        have s2 : p.sb = 1 := rfl
        rw [s1, s2]; simp [hv]
      rw [e, abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_one_iff_abs_le_one (u s)).2 h1
    unfold Cfun
    rw [mul_zero, add_zero]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul _ chir, abs_mul (1/2 : ℝ), abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have a2' : |∫ s in (0 : ℝ)..t, (p.sr ^ 2 * u s ^ 2 + p.sb ^ 2 * v s ^ 2)| ≤ t := a2
    have := mul_le_mul_of_nonneg_right a1 (abs_nonneg chir)
    rw [add_mul, one_mul, mul_comm |chir| t]
    exact add_le_add this ((mul_le_mul_of_nonneg_left a2 (by norm_num : (0:ℝ) ≤ 1/2)).trans (by linarith only [ht]))
  have i3 : IntegrableOn (fun t => (p.theta0 t - p.alpha t * Cfun p u v chir 0 t) * u t)
      (Ioi 0) := by
    refine dom _ (|al| * (|chir| + 1) * 2) ?_ fun t ht => ?_
    · simp only [h0, hal]
      exact (continuous_const.sub ((continuous_const.mul (ex_cont 1)).mul Cc)).mul cu
    · have ht' : (0:ℝ) < t := ht
      have h1 := ub t ht
      have h2 := Cb t ht
      have h3 : ex 1 t * t ≤ 2 * ex (1/2) t := by
        have h4 := Real.add_one_le_exp (t / 2)
        have h5 : ex 1 t * Real.exp (t / 2) = ex (1/2) t := by
          unfold ex; rw [← Real.exp_add]; congr 1; ring
        have h6 : t ≤ 2 * Real.exp (t / 2) := by linarith
        have := mul_le_mul_of_nonneg_left h6 (ex_pos 1 t).le
        rw [← h5]; linarith
      rw [h0, hal, zero_sub, abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos (ex_pos 1 t)]
      have h7 : |al| * ex 1 t * |Cfun p u v chir 0 t| * |u t|
          ≤ |al| * ex 1 t * ((|chir| + 1) * t) := by
        refine le_trans (mul_le_of_le_one_right (by have := ex_pos 1 t; positivity) h1) ?_
        exact mul_le_mul_of_nonneg_left h2 (by have := ex_pos 1 t; positivity)
      refine h7.trans ?_
      have h8 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ |al| * (|chir| + 1))
      linarith
  have zv : (fun t => (p.theta0 t - p.alpha t * Cfun p u v chir 0 t) * v t) = fun _ => 0 := by
    funext t; simp only [hv, mul_zero]
  refine ⟨{
    u := u, v := v, m11 := 1, m12 := 0, m21 := 0, m22 := kb
    u0 := by simp [hu, ex_zero]
    v0 := rfl
    du := fun t _ => ?_
    dv := fun t _ => ?_
    i11 := ?_, i12 := ?_, i21 := ?_, i22 := ?_
    e11 := ?_, e12 := ?_, e21 := ?_, e22 := ?_
    chir := chir, chib := 0
    ir := i3
    ib := by rw [zv]; exact integrableOn_zero
    er := ?_, eb := ?_ }⟩
  · refine (((ex_deriv 1 t).const_sub 1).hasDerivWithinAt).congr_deriv ?_
    simp only [hu]; ring
  · refine (hasDerivWithinAt_const t (Ici 0) (0:ℝ)).congr_deriv ?_
    simp [hv]
  · have e : (fun t => 0 * u t - p.alpha t * (u t * u t))
        = fun t => (-al) * (ex 1 t * (u t * u t)) := by funext t; rw [hal]; ring
    rw [e]; exact i1.const_mul _
  · have e : (fun t => 0 * v t - p.alpha t * (u t * v t)) = fun _ => 0 := by
      funext t; simp [hv]
    rw [e]; exact integrableOn_zero
  · have e : (fun t => p.theta t * u t - p.alpha t * (v t * u t))
        = fun t => th * ((ex 1 t - ex dth t) * u t) := by funext t; rw [hth]; simp [hv]; ring
    rw [e]; exact i2.const_mul _
  · have e : (fun t => p.theta t * v t - p.alpha t * (v t * v t)) = fun _ => 0 := by
      funext t; simp [hv]
    rw [e]; exact integrableOn_zero
  · simp [hp, thm1]
  · simp [hp, thm1]
  · simp [hp, thm1]
  · simp [hp, thm1]
  · simp [hchir, hp, thm1]
  · simp [hp, thm1]

end VV1

#print axioms VV1.no_equilibrium
#print axioms VV1.no_improper_equilibrium
#print axioms VV1.no_equilibrium_all_improper
#print axioms VV1.theorem1_small_kappa_false
#print axioms VV1.theorem1_product_false
#print axioms VV1.theorem1_small_kappa_false_improper
#print axioms VV1.theorem1_product_false_improper
#print axioms VV1.satisfiable_without_risk_aversion
