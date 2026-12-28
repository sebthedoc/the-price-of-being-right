import Mathlib

/-!
Scheinkman and Xiong, "Overconfidence and Speculative Bubbles", Journal of Political Economy 111
(2003), 1183-1219. Page numbers below are journal pages.

Statement concerned, the last sentence of Proposition 4 (pp.1204-1205):
  "As c -> 0, dk*/dc -> infinity, but the derivatives of b, q(x), and eta(x) are always finite."

Result: for every parameter value db/dc, dq(x)/dc and deta(x)/dc tend to minus infinity as c -> 0+.
-/

namespace SX4

open Set Filter Topology MeasureTheory Real

/-! ## Parameters, pp.1188-1204 -/

/- r: discount rate (p.1190, r > 0). lam: mean reversion of the fundamental, "l ≥ 0" (p.1189).
phi: "0 < phi < 1" (p.1189). sigf = sigma_f > 0 (p.1189). iota_s = 1 / sigma_s > 0, the signal
precision (p.1189). iota_D = 1 / sigma_D ≥ 0; the value 0 is the paper's numerical case i_D = 0.
theta ≥ 0 is the Poisson rate of Section VII.E (pp.1203-1204); theta = 0 is the main text. -/
structure Params where
  r : ℝ
  lam : ℝ
  theta : ℝ
  phi : ℝ
  sigf : ℝ
  iotaS : ℝ
  iotaD : ℝ
  r_pos : 0 < r
  lam_nonneg : 0 ≤ lam
  theta_nonneg : 0 ≤ theta
  phi_mem : phi ∈ Ioo (0 : ℝ) 1
  sigf_pos : 0 < sigf
  iotaS_pos : 0 < iotaS
  iotaD_nonneg : 0 ≤ iotaD

variable (P : Params)

/- Proposition 1, p.1192. -/
noncomputable def rho : ℝ :=
  Real.sqrt ((P.lam + P.phi * P.sigf * P.iotaS) ^ 2 +
    (1 - P.phi ^ 2) * P.sigf ^ 2 * (2 * P.iotaS ^ 2 + P.iotaD ^ 2))

noncomputable def sig : ℝ := Real.sqrt 2 * P.phi * P.sigf

/- r + lambda, the capitalisation rate of the fundamental (eq. (14), p.1195). -/
def A : ℝ := P.r + P.lam

/- The discount rate of the option: r in (16), r + theta in Section VII.E. -/
def Rr : ℝ := P.r + P.theta

lemma A_pos : 0 < A P := by
  have h1 := P.r_pos; have h2 := P.lam_nonneg; unfold A; linarith

lemma Rr_pos : 0 < Rr P := by
  have h1 := P.r_pos; have h2 := P.theta_nonneg; unfold Rr; linarith

lemma sig_pos : 0 < sig P := by
  have h1 := P.phi_mem.1; have h2 := P.sigf_pos
  unfold sig; positivity

lemma rho_pos : 0 < rho P := by
  have h1 := P.phi_mem.1; have h2 := P.sigf_pos; have h3 := P.iotaS_pos
  have h4 := P.lam_nonneg
  have h5 : 0 ≤ 1 - P.phi ^ 2 := by
    have := P.phi_mem.2
    nlinarith
  unfold rho
  apply Real.sqrt_pos.mpr
  have h6 : 0 < P.lam + P.phi * P.sigf * P.iotaS := by
    have : 0 < P.phi * P.sigf * P.iotaS := by positivity
    linarith
  have h7 : 0 ≤ (1 - P.phi ^ 2) * P.sigf ^ 2 * (2 * P.iotaS ^ 2 + P.iotaD ^ 2) :=
    mul_nonneg (mul_nonneg h5 (sq_nonneg _)) (by positivity)
  have := pow_pos h6 2
  linarith

/-! ## Equation (16) and the function h -/

/- p.1195, eq. (16): (1/2) sigma_g^2 u'' - rho x u' - r u = 0, on all of R; and Proposition 2,
p.1196: "Any solution u(x) to equation (16) that is strictly positive and increasing in (-inf, 0)
must satisfy u(x) = beta_1 h(x)". Only these properties are asked (increasing in the weak sense),
so every theorem below holds for every such function, whatever its normalisation. -/
structure IsH (u : ℝ → ℝ) : Prop where
  d1 : ∀ x, HasDerivAt u (deriv u x) x
  d2 : ∀ x, HasDerivAt (deriv u) (deriv (deriv u) x) x
  ode : ∀ x, sig P ^ 2 / 2 * deriv (deriv u) x - rho P * x * deriv u x - Rr P * u x = 0
  pos : ∀ x < 0, 0 < u x
  mono : MonotoneOn u (Iio 0)

/-! ### The integral I(p, z) = int_0^inf t^(p-1) exp(-t^2/2 + z t) dt -/

noncomputable def kern (p z t : ℝ) : ℝ := t ^ (p - 1) * rexp (-t ^ 2 / 2 + z * t)

noncomputable def I (p z : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), kern p z t

lemma kern_meas (p z : ℝ) : Measurable (kern p z) := by
  unfold kern; fun_prop

lemma kern_nonneg (p z : ℝ) {t : ℝ} (ht : 0 < t) : 0 ≤ kern p z t := by
  unfold kern; positivity

lemma kern_int {p : ℝ} (hp : 0 < p) (z : ℝ) : IntegrableOn (kern p z) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 4) (by norm_num) (s := p - 1)
    (by linarith)
  refine Integrable.mono' (h.const_mul (rexp (z ^ 2)))
    (kern_meas p z).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_of_nonneg (kern_nonneg p z ht)]
  unfold kern
  have e : rexp (z ^ 2) * (t ^ (p - 1) * rexp (-(1 / 4) * t ^ 2))
      = t ^ (p - 1) * rexp (z ^ 2 + -(1 / 4) * t ^ 2) := by
    rw [Real.exp_add]; ring
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht.le _)
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (t / 2 - z)]

lemma I_pos {p : ℝ} (hp : 0 < p) (z : ℝ) : 0 < I p z := by
  unfold I
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ (kern_int hp z)]
  · have : Function.support (kern p z) ∩ Ioi 0 = Ioi 0 := by
      apply inter_eq_right.mpr
      intro t (ht : 0 < t)
      have : 0 < kern p z t := by unfold kern; positivity
      exact this.ne'
    rw [this, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact kern_nonneg p z ht

lemma kern_succ (p z : ℝ) {t : ℝ} (ht : 0 < t) : kern (p + 1) z t = kern p z t * t := by
  unfold kern
  have : t ^ (p + 1 - 1) = t ^ (p - 1) * t := by
    rw [show p + 1 - 1 = (p - 1) + 1 by ring, Real.rpow_add ht, Real.rpow_one]
  rw [this]; ring

lemma I_deriv {p : ℝ} (hp : 0 < p) (z : ℝ) : HasDerivAt (I p) (I (p + 1) z) z := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun z t => kern p z t)
    (F' := fun z t => kern (p + 1) z t) (x₀ := z) (s := Metric.ball z 1)
    (bound := fun t => kern (p + 1) (z + 1) t)
    (Metric.ball_mem_nhds z one_pos)
    (Eventually.of_forall fun x => (kern_meas p x).aestronglyMeasurable)
    (kern_int hp z) (kern_meas (p + 1) z).aestronglyMeasurable ?_
    (kern_int (by linarith) (z + 1)) ?_
  · exact h.2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    intro x hx
    rw [Real.norm_of_nonneg (kern_nonneg _ _ ht)]
    unfold kern
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht.le _)
    apply Real.exp_le_exp.mpr
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have := (abs_lt.mp hx).2
    nlinarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    intro x _
    have e1 : HasDerivAt (fun x : ℝ => -t ^ 2 / 2 + x * t) t x := by
      simpa using ((hasDerivAt_id x).mul_const t).const_add (-t ^ 2 / 2)
    have e2 := e1.exp.const_mul (t ^ (p - 1))
    rw [kern_succ p x ht]
    refine e2.congr_deriv ?_
    unfold kern; ring

/- Integration by parts. -/
lemma I_rec {p : ℝ} (hp : 0 < p) (z : ℝ) : p * I p z + z * I (p + 1) z - I (p + 2) z = 0 := by
  set f : ℝ → ℝ := fun t => t ^ p * rexp (-t ^ 2 / 2 + z * t) with hf
  set f' : ℝ → ℝ := fun t => p * kern p z t + z * kern (p + 1) z t - kern (p + 2) z t with hf'
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t := by
    intro t (ht : 0 < t)
    have e1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2 + z * t) (-t + z) t := by
      have a := ((hasDerivAt_pow 2 t).neg.div_const 2).add ((hasDerivAt_id t).const_mul z)
      refine a.congr_deriv ?_
      norm_num
      ring
    have e2 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')).mul e1.exp
    refine e2.congr_deriv ?_
    have k2 : kern (p + 2) z t = kern p z t * t * t := by
      rw [show p + 2 = (p + 1) + 1 by ring, kern_succ _ z ht, kern_succ p z ht]
    have tp : t ^ p = t ^ (p - 1) * t := by
      have := Real.rpow_add ht (p - 1) 1
      rw [Real.rpow_one, show p - 1 + 1 = p by ring] at this
      exact this
    simp only [hf']
    rw [k2, kern_succ p z ht]
    unfold kern
    rw [tp]; ring
  have hint : IntegrableOn f' (Ioi 0) := by
    exact ((Integrable.const_mul (kern_int hp z) p).add
      (Integrable.const_mul (kern_int (by linarith) z) z)).sub (kern_int (by linarith) z)
  have fint : IntegrableOn f (Ioi 0) := by
    have := kern_int (p := p + 1) (by linarith) z
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp [kern, hf]
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hderiv hint fint
  have hcont : ContinuousWithinAt f (Ici 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    exact (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).mul (by fun_prop)
  have key := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim
  have f0 : f 0 = 0 := by simp [hf, Real.zero_rpow hp.ne']
  rw [f0, sub_zero] at key
  have i1 := Integrable.const_mul (kern_int hp z) p
  have i2 := Integrable.const_mul (kern_int (p := p + 1) (by linarith) z) z
  have i3 := kern_int (p := p + 2) (by linarith) z
  simp only [hf'] at key
  have e := integral_sub (i1.add i2) i3
  simp only [Pi.add_apply] at e
  rw [e, integral_add i1 i2, integral_const_mul, integral_const_mul] at key
  exact key

/-! ### The solution h0(x) = I(R/rho, x sqrt(2 rho)/sigma_g) -/

noncomputable def nu : ℝ := Rr P / rho P
noncomputable def kap : ℝ := Real.sqrt (2 * rho P) / sig P

lemma nu_pos : 0 < nu P := div_pos (Rr_pos P) (rho_pos P)
lemma kap_pos : 0 < kap P :=
  div_pos (Real.sqrt_pos.mpr (by have := rho_pos P; linarith)) (sig_pos P)

noncomputable def D (n : ℕ) (x : ℝ) : ℝ := kap P ^ n * I (nu P + n) (kap P * x)

noncomputable def h0 : ℝ → ℝ := D P 0

lemma D_pos (n : ℕ) (x : ℝ) : 0 < D P n x := by
  have : 0 < nu P + n := by
    have := nu_pos P
    positivity
  exact mul_pos (pow_pos (kap_pos P) n) (I_pos this _)

lemma D_deriv (n : ℕ) (x : ℝ) : HasDerivAt (D P n) (D P (n + 1) x) x := by
  have hp : 0 < nu P + n := by
    have := nu_pos P
    positivity
  have h1 : HasDerivAt (fun y => kap P * y) (kap P) x := by
    simpa using (hasDerivAt_id x).const_mul (kap P)
  have h2 := ((I_deriv hp (kap P * x)).comp x h1).const_mul (kap P ^ n)
  refine h2.congr_deriv ?_
  unfold D
  rw [show nu P + ((n + 1 : ℕ) : ℝ) = nu P + n + 1 by push_cast; ring, pow_succ]
  ring

lemma deriv_D (n : ℕ) : deriv (D P n) = D P (n + 1) :=
  funext fun x => (D_deriv P n x).deriv

lemma D_ode (x : ℝ) :
    sig P ^ 2 / 2 * D P 2 x - rho P * x * D P 1 x - Rr P * D P 0 x = 0 := by
  have hr := rho_pos P
  have hs := sig_pos P
  have key := I_rec (nu_pos P) (kap P * x)
  have k2 : sig P ^ 2 / 2 * kap P ^ 2 = rho P := by
    unfold kap
    rw [div_pow, Real.sq_sqrt (by linarith)]
    field_simp
  have hR : Rr P = rho P * nu P := by unfold nu; field_simp
  unfold D
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, add_zero, pow_zero, one_mul, pow_one]
  rw [hR]
  linear_combination (I (nu P + 2) (kap P * x)) * k2 - rho P * key

/- Existence: there is a function with the properties of Proposition 2. -/
theorem isH_h0 : IsH P (h0 P) := by
  have d1 : deriv (h0 P) = D P 1 := deriv_D P 0
  have d2 : deriv (D P 1) = D P 2 := deriv_D P 1
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x _ => D_pos P 0 x, ?_⟩
  · rw [d1]; exact D_deriv P 0 x
  · rw [d1, d2]; exact D_deriv P 1 x
  · rw [d1, d2]; exact D_ode P x
  · have : StrictMono (h0 P) := strictMono_of_hasDerivAt_pos (D_deriv P 0) (D_pos P 1)
    exact this.monotone.monotoneOn _

/- Uniqueness up to a positive factor: the sentence of Proposition 2 quoted above. -/
theorem isH_eq_smul {u : ℝ → ℝ} (hu : IsH P u) : ∃ m > 0, ∀ x, u x = m * h0 P x := by
  have hs := sig_pos P
  have hr := rho_pos P
  set c := rho P / sig P ^ 2 with hc
  have hcpos : 0 < c := div_pos hr (pow_pos hs 2)
  set W : ℝ → ℝ := fun x => deriv u x * D P 0 x - u x * D P 1 x with hW
  have hWd : ∀ x, HasDerivAt (fun x => W x * rexp (-(c * x ^ 2))) 0 x := by
    intro x
    have w1 : HasDerivAt W (deriv (deriv u) x * D P 0 x - u x * D P 2 x) x := by
      have a := ((hu.d2 x).mul (D_deriv P 0 x)).sub ((hu.d1 x).mul (D_deriv P 1 x))
      refine a.congr_deriv ?_
      norm_num
      ring
    have w2 : deriv (deriv u) x * D P 0 x - u x * D P 2 x = c * (2 * x) * W x := by
      have o1 := hu.ode x
      have o2 := D_ode P x
      have : sig P ^ 2 / 2 * (deriv (deriv u) x * D P 0 x - u x * D P 2 x
          - c * (2 * x) * W x) = 0 := by
        have e : sig P ^ 2 / 2 * (c * (2 * x)) = rho P * x := by
          rw [hc]; field_simp
        simp only [hW]
        linear_combination (D P 0 x) * o1 - (u x) * o2 -
          (deriv u x * D P 0 x - u x * D P 1 x) * e
      have h2 : sig P ^ 2 / 2 ≠ 0 := by positivity
      have := (mul_eq_zero.mp this).resolve_left h2
      linarith
    have e1 : HasDerivAt (fun x : ℝ => -(c * x ^ 2)) (-(c * (2 * x))) x := by
      have a := ((hasDerivAt_pow 2 x).const_mul c).neg
      refine a.congr_deriv ?_
      norm_num
    refine (w1.mul e1.exp).congr_deriv ?_
    rw [w2]; ring
  have hconst : ∀ x, W x * rexp (-(c * x ^ 2)) = W 0 := by
    intro x
    have := is_const_of_deriv_eq_zero (fun y => (hWd y).differentiableAt)
      (fun y => (hWd y).deriv) x 0
    simpa using this
  have hWx : ∀ x, W x = W 0 * rexp (c * x ^ 2) := by
    intro x
    rw [← hconst x, mul_assoc, ← Real.exp_add]
    simp
  have hexp : ∀ x : ℝ, 1 ≤ rexp (c * x ^ 2) := fun x =>
    Real.one_le_exp (mul_nonneg hcpos.le (sq_nonneg x))
  have hmono0 : StrictMono (D P 0) := strictMono_of_hasDerivAt_pos (D_deriv P 0) (D_pos P 1)
  have udiff : Differentiable ℝ u := fun x => (hu.d1 x).differentiableAt
  have du_nonneg : ∀ x < 0, 0 ≤ deriv u x := by
    intro x hx
    have := hu.mono.derivWithin_nonneg (x := x)
    rwa [derivWithin_of_isOpen isOpen_Iio hx] at this
  -- a function on (-inf, 0) that is positive cannot have a derivative bounded below by m > 0
  have noslope : ∀ (f : ℝ → ℝ), Differentiable ℝ f → (∀ x < 0, 0 < f x) → ∀ m > 0,
      (∀ x < 0, m ≤ deriv f x) → False := by
    intro f hf fpos m hm hd
    have f1 : 0 < f (-1) := fpos _ (by norm_num)
    set y : ℝ := -1 - f (-1) / m with hy
    have hy1 : y < -1 := by
      have : 0 < f (-1) / m := div_pos f1 hm
      linarith
    have := (convex_Iio (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv hf.continuous.continuousOn
      hf.differentiableOn (C := m) (by
        intro x hx
        rw [interior_Iio] at hx
        exact hd x hx)
      y (show y < 0 by linarith) (-1) (show (-1 : ℝ) < 0 by norm_num) hy1.le
    have e : m * (-1 - y) = f (-1) := by rw [hy]; field_simp; ring
    have := fpos y (by linarith)
    linarith
  have W0 : W 0 = 0 := by
    rcases lt_trichotomy (W 0) 0 with hneg | h | hpos
    · exfalso
      have um : 0 < u (-1) := hu.pos _ (by norm_num)
      -- h0' is bounded below on (-inf, -1), so h0 would become negative
      have key : ∀ x < -1, -W 0 / u (-1) ≤ D P 1 x := by
        intro x hx
        have hx0 : x < 0 := by linarith
        have hle : u x ≤ u (-1) := hu.mono hx0 (show (-1 : ℝ) < 0 by norm_num) hx.le
        have w : W x ≤ W 0 := by
          rw [hWx x]; nlinarith [hexp x]
        have h1 : -W 0 ≤ u x * D P 1 x := by
          have : 0 ≤ deriv u x * D P 0 x := mul_nonneg (du_nonneg x hx0) (D_pos P 0 x).le
          simp only [hW] at w ⊢
          linarith
        rw [div_le_iff₀ um]
        nlinarith [D_pos P 1 x, mul_le_mul_of_nonneg_right hle (D_pos P 1 x).le]
      have m0 : 0 < -W 0 / u (-1) := div_pos (by linarith) um
      refine noslope (fun x => D P 0 (x - 1))
        (fun x => ((D_deriv P 0 (x - 1)).comp_sub_const x 1).differentiableAt)
        (fun x _ => D_pos P 0 _) _ m0 (fun x hx => ?_)
      rw [((D_deriv P 0 (x - 1)).comp_sub_const x 1).deriv]
      exact key _ (by linarith)
    · exact h
    · exfalso
      have m0 : 0 < W 0 / D P 0 0 := div_pos hpos (D_pos P 0 0)
      refine noslope u udiff hu.pos _ m0 (fun x hx => ?_)
      have w : W 0 ≤ W x := by
        rw [hWx x]; exact le_mul_of_one_le_right hpos.le (hexp x)
      have h1 : W 0 ≤ deriv u x * D P 0 x := by
        have : 0 ≤ u x * D P 1 x := mul_nonneg (hu.pos x hx).le (D_pos P 1 x).le
        simp only [hW] at w ⊢
        linarith
      rw [div_le_iff₀ (D_pos P 0 0)]
      exact h1.trans (mul_le_mul_of_nonneg_left (hmono0.monotone hx.le) (du_nonneg x hx))
  -- so u / h0 is constant
  have hq : ∀ x, HasDerivAt (fun x => u x / D P 0 x) 0 x := by
    intro x
    have := (hu.d1 x).div (D_deriv P 0 x) (D_pos P 0 x).ne'
    refine this.congr_deriv ?_
    have : W x = 0 := by rw [hWx x, W0, zero_mul]
    simp only [hW] at this
    rw [show (0 : ℕ) + 1 = 1 from rfl, this, zero_div]
  have hqc : ∀ x, u x / D P 0 x = u (-1) / D P 0 (-1) := fun x =>
    is_const_of_deriv_eq_zero (fun y => (hq y).differentiableAt) (fun y => (hq y).deriv) x (-1)
  refine ⟨u (-1) / D P 0 (-1), div_pos (hu.pos _ (by norm_num)) (D_pos P 0 _), fun x => ?_⟩
  rw [← hqc x]
  have := (D_pos P 0 x).ne'
  unfold h0
  field_simp

/-! ## The barrier k*, equation (20) -/

/- p.1196, eq. (20): [k* - c(r + lambda)][h'(k*) + h'(-k*)] - h(k*) + h(-k*) = 0. -/
def Eq20 (u : ℝ → ℝ) (c k : ℝ) : Prop :=
  (k - c * A P) * (deriv u k + deriv u (-k)) - u k + u (-k) = 0

noncomputable def H (k : ℝ) : ℝ := D P 0 k - D P 0 (-k)
noncomputable def S (k : ℝ) : ℝ := D P 1 k + D P 1 (-k)
noncomputable def S1 (k : ℝ) : ℝ := D P 2 k - D P 2 (-k)
noncomputable def F (k : ℝ) : ℝ := k - H P k / S P k

lemma S_pos (k : ℝ) : 0 < S P k := add_pos (D_pos P 1 k) (D_pos P 1 (-k))

lemma D_neg_deriv (n : ℕ) (k : ℝ) :
    HasDerivAt (fun y => D P n (-y)) (-D P (n + 1) (-k)) k := by
  have := (D_deriv P n (-k)).comp k (hasDerivAt_neg k)
  refine this.congr_deriv ?_
  ring

lemma H_deriv (k : ℝ) : HasDerivAt (H P) (S P k) k := by
  have := (D_deriv P 0 k).sub (D_neg_deriv P 0 k)
  refine this.congr_deriv ?_
  unfold S; norm_num

lemma S_deriv (k : ℝ) : HasDerivAt (S P) (S1 P k) k := by
  have := (D_deriv P 1 k).add (D_neg_deriv P 1 k)
  refine this.congr_deriv ?_
  unfold S1; norm_num; ring

lemma D_strictMono (n : ℕ) : StrictMono (D P n) :=
  strictMono_of_hasDerivAt_pos (D_deriv P n) (D_pos P (n + 1))

lemma H_pos {k : ℝ} (hk : 0 < k) : 0 < H P k := sub_pos.mpr (D_strictMono P 0 (by linarith))
lemma H_neg {k : ℝ} (hk : k < 0) : H P k < 0 := sub_neg.mpr (D_strictMono P 0 (by linarith))
lemma S1_pos {k : ℝ} (hk : 0 < k) : 0 < S1 P k := sub_pos.mpr (D_strictMono P 2 (by linarith))
lemma S1_neg {k : ℝ} (hk : k < 0) : S1 P k < 0 := sub_neg.mpr (D_strictMono P 2 (by linarith))

lemma F_deriv (k : ℝ) : HasDerivAt (F P) (H P k * S1 P k / S P k ^ 2) k := by
  have hS := (S_pos P k).ne'
  have := (hasDerivAt_id k).sub ((H_deriv P k).div (S_deriv P k) hS)
  refine this.congr_deriv ?_
  field_simp
  ring

lemma F_cont : Continuous (F P) :=
  continuous_iff_continuousAt.mpr fun k => (F_deriv P k).continuousAt

lemma F_zero : F P 0 = 0 := by simp [F, H]

lemma F_neg (k : ℝ) : F P (-k) = -F P k := by
  unfold F H S
  rw [neg_neg, add_comm (D P 1 (-k))]
  ring

lemma F_strictMono : StrictMono (F P) := by
  have pos : ∀ k : ℝ, k ≠ 0 → 0 < H P k * S1 P k / S P k ^ 2 := by
    intro k hk
    refine div_pos ?_ (pow_pos (S_pos P k) 2)
    rcases lt_or_gt_of_ne hk with h | h
    · exact mul_pos_of_neg_of_neg (H_neg P h) (S1_neg P h)
    · exact mul_pos (H_pos P h) (S1_pos P h)
  have m1 : StrictMonoOn (F P) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (F_cont P).continuousOn (fun k hk => ?_)
    rw [interior_Ici] at hk
    rw [(F_deriv P k).deriv]
    exact pos k (ne_of_gt hk)
  have m2 : StrictMonoOn (F P) (Iic 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Iic 0) (F_cont P).continuousOn (fun k hk => ?_)
    rw [interior_Iic] at hk
    rw [(F_deriv P k).deriv]
    exact pos k (ne_of_lt hk)
  exact m2.Iic_union_Ici m1

/- (20) has a root for every c ≥ 0. -/
lemma F_root {s : ℝ} (hs : 0 ≤ s) : ∃ k, F P k = s := by
  set l : ℝ → ℝ := fun k => (k - s) * S P k - H P k with hl
  have ld : ∀ k, HasDerivAt l ((k - s) * S1 P k) k := by
    intro k
    have := (((hasDerivAt_id k).sub_const s).mul (S_deriv P k)).sub (H_deriv P k)
    refine this.congr_deriv ?_
    simp
  have S1m : StrictMono (S1 P) := by
    have d : ∀ k, HasDerivAt (S1 P) (D P 3 k + D P 3 (-k)) k := by
      intro k
      have := (D_deriv P 2 k).sub (D_neg_deriv P 2 k)
      refine this.congr_deriv ?_
      norm_num
    exact strictMono_of_hasDerivAt_pos d fun k => add_pos (D_pos P 3 k) (D_pos P 3 (-k))
  set m := S1 P (s + 1) with hm
  have mpos : 0 < m := S1_pos P (by linarith)
  set K := s + 1 + |l (s + 1)| / m with hK
  have hK1 : s + 1 ≤ K := by
    have : 0 ≤ |l (s + 1)| / m := div_nonneg (abs_nonneg _) mpos.le
    linarith
  have lc : Continuous l := continuous_iff_continuousAt.mpr fun k => (ld k).continuousAt
  have lK : 0 ≤ l K := by
    have := (convex_Ici (s + 1)).mul_sub_le_image_sub_of_le_deriv lc.continuousOn
      (fun k _ => (ld k).differentiableAt.differentiableWithinAt) (C := m) (by
        intro k hk
        rw [interior_Ici] at hk
        have hk' : s + 1 < k := hk
        rw [(ld k).deriv]
        have h1 : m ≤ S1 P k := S1m.monotone hk'.le
        nlinarith)
      (s + 1) self_mem_Ici K hK1 hK1
    have e : m * (K - (s + 1)) = |l (s + 1)| := by
      rw [hK]; field_simp; ring
    have := neg_abs_le (l (s + 1))
    linarith
  have ls : l s ≤ 0 := by
    have : 0 ≤ H P s := by
      rcases hs.eq_or_lt with h | h
      · simp [H, ← h]
      · exact (H_pos P h).le
    simp only [hl, sub_self, zero_mul]
    linarith
  obtain ⟨k, _, hk⟩ := intermediate_value_Icc (by linarith : s ≤ K) lc.continuousOn ⟨ls, lK⟩
  refine ⟨k, ?_⟩
  have hS := (S_pos P k).ne'
  have : (k - s) * S P k = H P k := by
    simp only [hl] at hk; linarith
  unfold F
  rw [← this]
  field_simp
  ring

lemma F_surj : Function.Surjective (F P) := by
  intro s
  rcases le_total 0 s with h | h
  · exact F_root P h
  · obtain ⟨k, hk⟩ := F_root P (neg_nonneg.mpr h)
    exact ⟨-k, by rw [F_neg, hk, neg_neg]⟩

noncomputable def Fe : ℝ ≃o ℝ := (F_strictMono P).orderIsoOfSurjective (F P) (F_surj P)

/- The trading barrier k*(c). -/
noncomputable def kstar (c : ℝ) : ℝ := (Fe P).symm (c * A P)

lemma F_kstar (c : ℝ) : F P (kstar P c) = c * A P := (Fe P).apply_symm_apply (c * A P)

lemma kstar_cont : Continuous (kstar P) :=
  (Fe P).symm.continuous.comp (continuous_id.mul continuous_const)

lemma kstar_zero : kstar P 0 = 0 := by
  apply (F_strictMono P).injective
  rw [F_kstar, F_zero, zero_mul]

lemma kstar_pos {c : ℝ} (hc : 0 < c) : 0 < kstar P c := by
  apply (F_strictMono P).lt_iff_lt.mp
  rw [F_zero, F_kstar]
  exact mul_pos hc (A_pos P)

lemma kstar_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ kstar P c := by
  rcases hc.eq_or_lt with h | h
  · rw [← h, kstar_zero]
  · exact (kstar_pos P h).le

/- Equation (20) for any h of Proposition 2 says F(k) = c (r + lambda). -/
lemma eq20_iff {u : ℝ → ℝ} (hu : IsH P u) (c k : ℝ) : Eq20 P u c k ↔ F P k = c * A P := by
  obtain ⟨m, hm, e⟩ := isH_eq_smul P hu
  have eu : u = fun x => m * D P 0 x := funext e
  have ed : ∀ x, deriv u x = m * D P 1 x := fun x => by
    rw [eu]; exact ((D_deriv P 0 x).const_mul m).deriv
  have hS := (S_pos P k).ne'
  unfold Eq20
  rw [ed, ed, e k, e (-k)]
  unfold h0
  have key : (k - c * A P) * (m * D P 1 k + m * D P 1 (-k)) - m * D P 0 k + m * D P 0 (-k)
      = m * S P k * (F P k - c * A P) := by
    unfold F H
    field_simp
    unfold S
    ring
  rw [key, mul_eq_zero, sub_eq_zero]
  exact or_iff_right (mul_pos hm (S_pos P k)).ne'

/- Theorem 1, p.1197: for every c ≥ 0 (here every c) exactly one k solves (20). -/
theorem barrier_unique {u : ℝ → ℝ} (hu : IsH P u) (c : ℝ) :
    Eq20 P u c (kstar P c) ∧ ∀ k, Eq20 P u c k → k = kstar P c := by
  refine ⟨(eq20_iff P hu _ _).mpr (F_kstar P c), fun k hk => ?_⟩
  apply (F_strictMono P).injective
  rw [F_kstar]
  exact (eq20_iff P hu _ _).mp hk

theorem kstar_tendsto : Tendsto (kstar P) (𝓝[>] 0) (𝓝 0) := by
  have := (kstar_cont P).tendsto 0
  rw [kstar_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

lemma kstar_tendsto_gt : Tendsto (kstar P) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (kstar_tendsto P)
    (by filter_upwards [self_mem_nhdsWithin] with c hc using kstar_pos P hc)

noncomputable def dk (c : ℝ) : ℝ :=
  A P * S P (kstar P c) ^ 2 / (H P (kstar P c) * S1 P (kstar P c))

lemma kstar_deriv {c : ℝ} (hc : 0 < c) : HasDerivAt (kstar P) (dk P c) c := by
  have hk := kstar_pos P hc
  have hA := (A_pos P).ne'
  have hH := (H_pos P hk).ne'
  have hS1 := (S1_pos P hk).ne'
  have hS := (S_pos P (kstar P c)).ne'
  have f := (F_deriv P (kstar P c)).div_const (A P)
  have := HasDerivAt.of_local_left_inverse (kstar_cont P).continuousAt f
    (div_ne_zero (div_ne_zero (mul_ne_zero hH hS1) (pow_ne_zero 2 hS)) hA)
    (Eventually.of_forall fun y => by rw [F_kstar]; field_simp)
  refine this.congr_deriv ?_
  unfold dk
  field_simp

/- Limits as c -> 0+. -/
lemma tD (n : ℕ) : Tendsto (fun c => D P n (kstar P c)) (𝓝[>] 0) (𝓝 (D P n 0)) :=
  ((D_deriv P n 0).continuousAt.tendsto).comp (kstar_tendsto P)

lemma tDn (n : ℕ) : Tendsto (fun c => D P n (-kstar P c)) (𝓝[>] 0) (𝓝 (D P n 0)) := by
  have h := (kstar_tendsto P).neg
  rw [neg_zero] at h
  exact ((D_deriv P n 0).continuousAt.tendsto).comp h

lemma tH : Tendsto (fun c => H P (kstar P c)) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have := (tD P 0).sub (tDn P 0)
    rwa [sub_self] at this
  · filter_upwards [self_mem_nhdsWithin] with c hc using H_pos P (kstar_pos P hc)

lemma tHinv : Tendsto (fun c => (H P (kstar P c))⁻¹) (𝓝[>] 0) atTop :=
  tendsto_inv_nhdsGT_zero.comp (tH P)

/- The part of the sentence that is right: dk*/dc -> +infinity. -/
theorem dkstar_tendsto : Tendsto (deriv (kstar P)) (𝓝[>] 0) atTop := by
  have hev : (fun c => dk P c) =ᶠ[𝓝[>] 0] deriv (kstar P) := by
    filter_upwards [self_mem_nhdsWithin] with c hc using (kstar_deriv P hc).deriv.symm
  refine Tendsto.congr' hev ?_
  have hden : Tendsto (fun c => H P (kstar P c) * S1 P (kstar P c)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h1 := (tH P).mono_right nhdsWithin_le_nhds
      have h2 := (tD P 2).sub (tDn P 2)
      rw [sub_self] at h2
      have h3 := h1.mul h2
      rwa [mul_zero] at h3
    · filter_upwards [self_mem_nhdsWithin] with c hc
      exact mul_pos (H_pos P (kstar_pos P hc)) (S1_pos P (kstar_pos P hc))
  have hnum : Tendsto (fun c => A P * S P (kstar P c) ^ 2) (𝓝[>] 0)
      (𝓝 (A P * (D P 1 0 + D P 1 0) ^ 2)) :=
    (((tD P 1).add (tDn P 1)).pow 2).const_mul (A P)
  have pos : 0 < A P * (D P 1 0 + D P 1 0) ^ 2 :=
    mul_pos (A_pos P) (pow_pos (add_pos (D_pos P 1 0) (D_pos P 1 0)) 2)
  exact hnum.pos_mul_atTop pos (tendsto_inv_nhdsGT_zero.comp hden)

/-! ## The bubble, the trading-point value and the extra volatility -/

/- (19), p.1196. -/
noncomputable def beta1 (u : ℝ → ℝ) (k : ℝ) : ℝ := 1 / ((deriv u k + deriv u (-k)) * A P)

/- (18), p.1196, with k* = kstar c. -/
noncomputable def q (u : ℝ → ℝ) (x c : ℝ) : ℝ :=
  if x < kstar P c then beta1 P u (kstar P c) * u x
  else x / A P + beta1 P u (kstar P c) * u (-x) - c

/- (21), p.1197: b = q(-k*) = h(-k*) / ((r + lambda)(h'(k*) + h'(-k*))). -/
noncomputable def b (u : ℝ → ℝ) (c : ℝ) : ℝ :=
  1 / A P * (u (-kstar P c) / (deriv u (kstar P c) + deriv u (-kstar P c)))

/- (24), p.1198, stated there "for all x < k*". The definition is the formula; theorems about it
at c > 0 are relevant to the paper only where x < k*(c), which holds for every x ≤ 0. -/
noncomputable def eta (u : ℝ → ℝ) (x c : ℝ) : ℝ :=
  sig P / A P * (deriv u x / (deriv u (kstar P c) + deriv u (-kstar P c)))

/- (21): b is q at the point -k*. -/
lemma b_eq_q (u : ℝ → ℝ) {c : ℝ} (hc : 0 ≤ c) : b P u c = q P u (-kstar P c) c := by
  unfold q
  rcases hc.eq_or_lt with h | h
  · subst h
    simp only [kstar_zero, neg_zero, lt_irrefl, ite_false, zero_div, zero_add, sub_zero]
    unfold b beta1
    rw [kstar_zero, neg_zero]
    ring
  · have hk := kstar_pos P h
    rw [ite_eq_left (by linarith)]
    unfold b beta1
    field_simp

/- The four objects do not depend on the normalisation of h: they are the ones built from h0. -/
section scaling
variable {u : ℝ → ℝ} (hu : IsH P u)
include hu

lemma b_eq : b P u = fun c => D P 0 (-kstar P c) / S P (kstar P c) / A P := by
  obtain ⟨m, hm, e⟩ := isH_eq_smul P hu
  have eu : u = fun x => m * D P 0 x := funext e
  have ed : ∀ x, deriv u x = m * D P 1 x := fun x => by
    rw [eu]; exact ((D_deriv P 0 x).const_mul m).deriv
  funext c
  have hS := (S_pos P (kstar P c)).ne'
  have hA := (A_pos P).ne'
  have hm' := hm.ne'
  unfold b
  rw [ed, ed, e, ← mul_add]
  unfold h0
  change 1 / A P * (m * D P 0 (-kstar P c) / (m * S P (kstar P c))) = _
  field_simp

lemma beta_mul (x c : ℝ) :
    beta1 P u (kstar P c) * u x = D P 0 x / S P (kstar P c) / A P := by
  obtain ⟨m, hm, e⟩ := isH_eq_smul P hu
  have eu : u = fun x => m * D P 0 x := funext e
  have ed : ∀ x, deriv u x = m * D P 1 x := fun x => by
    rw [eu]; exact ((D_deriv P 0 x).const_mul m).deriv
  have hS := (S_pos P (kstar P c)).ne'
  have hA := (A_pos P).ne'
  have hm' := hm.ne'
  unfold beta1
  rw [ed, ed, e, ← mul_add]
  unfold h0
  change 1 / (m * S P (kstar P c) * A P) * (m * D P 0 x) = _
  field_simp

lemma eta_eq (x : ℝ) : eta P u x = fun c => sig P / A P * D P 1 x / S P (kstar P c) := by
  obtain ⟨m, hm, e⟩ := isH_eq_smul P hu
  have eu : u = fun x => m * D P 0 x := funext e
  have ed : ∀ x, deriv u x = m * D P 1 x := fun x => by
    rw [eu]; exact ((D_deriv P 0 x).const_mul m).deriv
  funext c
  have hS := (S_pos P (kstar P c)).ne'
  have hA := (A_pos P).ne'
  have hm' := hm.ne'
  unfold eta
  rw [ed, ed, ed, ← mul_add]
  change sig P / A P * (m * D P 1 x / (m * S P (kstar P c))) = _
  field_simp

/- x ≤ 0: q(x, c) = h(x) / ((r + lambda) S(k*)) for every c ≥ 0, including x = 0 at c = 0. -/
lemma q_nonpos {x c : ℝ} (hx : x ≤ 0) (hc : 0 ≤ c) :
    q P u x c = D P 0 x / S P (kstar P c) / A P := by
  unfold q
  split_ifs with h
  · exact beta_mul P hu x c
  · have hk := kstar_nonneg P hc
    have x0 : x = 0 := le_antisymm hx (by linarith)
    have k0 : kstar P c = 0 := le_antisymm (by linarith [not_lt.mp h]) hk
    have c0 : c = 0 := by
      rcases hc.eq_or_lt with hh | hh
      · exact hh.symm
      · exact absurd k0 (kstar_pos P hh).ne'
    rw [x0, neg_zero, beta_mul P hu, c0]
    ring

/- x > 0: for c near 0 the point x is beyond the barrier and (18) gives the second line. -/
lemma q_pos_eventually {x : ℝ} (hx : 0 < x) :
    ∀ᶠ c in 𝓝 (0 : ℝ), q P u x c = x / A P + D P 0 (-x) / S P (kstar P c) / A P - c := by
  have : ∀ᶠ c in 𝓝 (0 : ℝ), kstar P c < x := by
    have := (kstar_cont P).tendsto 0
    rw [kstar_zero] at this
    exact this.eventually_lt_const hx
  filter_upwards [this] with c hc
  unfold q
  rw [ite_eq_right (not_lt.mpr hc.le), beta_mul P hu]

end scaling

/-! ## The derivatives -/

/- d/dc of C / S(k*(c)) is -C (r + lambda) / H(k*). -/
lemma quot_deriv (C : ℝ) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (fun c => C / S P (kstar P c)) (-C * A P / H P (kstar P c)) c := by
  have hk := kstar_pos P hc
  have hS := (S_pos P (kstar P c)).ne'
  have hH := (H_pos P hk).ne'
  have hS1 := (S1_pos P hk).ne'
  have s := (S_deriv P (kstar P c)).comp c (kstar_deriv P hc)
  have := (hasDerivAt_const c C).div s hS
  refine this.congr_deriv ?_
  unfold dk
  simp only [Function.comp]
  field_simp
  ring

lemma quot_deriv_A (C : ℝ) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (fun c => C / S P (kstar P c) / A P) (-C / H P (kstar P c)) c := by
  have hA := (A_pos P).ne'
  have hH := (H_pos P (kstar_pos P hc)).ne'
  refine ((quot_deriv P C hc).div_const (A P)).congr_deriv ?_
  field_simp

lemma quot_cont (C : ℝ) : Continuous (fun c => C / S P (kstar P c)) := by
  have : Continuous (S P) := continuous_iff_continuousAt.mpr fun k => (S_deriv P k).continuousAt
  exact continuous_const.div (this.comp (kstar_cont P)) fun c => (S_pos P _).ne'

lemma neg_over_H (C : ℝ) (hC : 0 < C) :
    Tendsto (fun c => -C / H P (kstar P c)) (𝓝[>] 0) atBot := by
  have := (tHinv P).const_mul_atTop_of_neg (neg_lt_zero.mpr hC)
  refine this.congr fun c => ?_
  rw [div_eq_mul_inv]

/- The three derivatives, explicit for c > 0. -/
noncomputable def db (c : ℝ) : ℝ :=
  -(D P 1 (-kstar P c) * S P (kstar P c) / (H P (kstar P c) * S1 P (kstar P c)))
    - D P 0 (-kstar P c) / H P (kstar P c)

lemma db_deriv {c : ℝ} (hc : 0 < c) :
    HasDerivAt (fun c => D P 0 (-kstar P c) / S P (kstar P c) / A P) (db P c) c := by
  have hk := kstar_pos P hc
  have hS := (S_pos P (kstar P c)).ne'
  have hH := (H_pos P hk).ne'
  have hS1 := (S1_pos P hk).ne'
  have hA := (A_pos P).ne'
  have n := (D_neg_deriv P 0 (kstar P c)).comp c (kstar_deriv P hc)
  have s := (S_deriv P (kstar P c)).comp c (kstar_deriv P hc)
  have := (n.div s hS).div_const (A P)
  refine this.congr_deriv ?_
  unfold dk db
  simp only [Function.comp, zero_add]
  field_simp

lemma db_tendsto : Tendsto (db P) (𝓝[>] 0) atBot := by
  have key : Tendsto (fun c => -D P 0 (-kstar P c) / H P (kstar P c)) (𝓝[>] 0) atBot := by
    have h1 := (tDn P 0).neg
    have := h1.neg_mul_atTop (neg_lt_zero.mpr (D_pos P 0 0)) (tHinv P)
    refine this.congr fun c => ?_
    rw [div_eq_mul_inv]
  refine tendsto_atBot_mono' _ ?_ key
  filter_upwards [self_mem_nhdsWithin] with c hc
  have hk := kstar_pos P hc
  have : 0 ≤ D P 1 (-kstar P c) * S P (kstar P c) / (H P (kstar P c) * S1 P (kstar P c)) :=
    div_nonneg (mul_nonneg (D_pos P 1 _).le (S_pos P _).le)
      (mul_pos (H_pos P hk) (S1_pos P hk)).le
  unfold db
  rw [neg_div]
  linarith

/-! ## Main results -/

/- What is proved about a function f of the cost c. -/
structure Blows (f : ℝ → ℝ) : Prop where
  diff : ∀ᶠ c in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ f c
  deriv_bot : Tendsto (deriv f) (𝓝[>] 0) atBot
  cont : ContinuousWithinAt f (Ici 0) 0
  slope_bot : Tendsto (fun c => (f c - f 0) / c) (𝓝[>] 0) atBot

/- Reading 1 of "finite": the derivative stays bounded as c -> 0. False. -/
theorem Blows.not_bounded {f : ℝ → ℝ} (h : Blows f) :
    ¬ ∃ M : ℝ, ∀ᶠ c in 𝓝[>] (0 : ℝ), |deriv f c| ≤ M := by
  rintro ⟨M, hM⟩
  have := h.deriv_bot.eventually (eventually_lt_atBot (-M))
  obtain ⟨c, h1, h2⟩ := (hM.and this).exists
  have := neg_le_of_abs_le h1
  linarith

/- Reading 1': the derivative has a finite limit as c -> 0. False. -/
theorem Blows.no_limit {f : ℝ → ℝ} (h : Blows f) :
    ¬ ∃ L : ℝ, Tendsto (deriv f) (𝓝[>] 0) (𝓝 L) := by
  rintro ⟨L, hL⟩
  exact not_tendsto_nhds_of_tendsto_atBot h.deriv_bot L hL

/- Reading 2: the one-sided derivative at c = 0 exists and is finite. False. -/
theorem Blows.no_right_deriv {f : ℝ → ℝ} (h : Blows f) :
    ¬ ∃ L : ℝ, HasDerivWithinAt f L (Ioi 0) 0 := by
  rintro ⟨L, hL⟩
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi] at hL
  have : slope f 0 = fun c => (f c - f 0) / c := by
    funext c
    rw [slope_def_field, sub_zero]
  rw [this] at hL
  exact not_tendsto_nhds_of_tendsto_atBot h.slope_bot L hL

/- The same whatever value is given to f at c = 0. -/
theorem Blows.no_right_deriv_any {f : ℝ → ℝ} (h : Blows f) (v : ℝ) :
    ¬ ∃ L : ℝ, Tendsto (fun c => (f c - v) / c) (𝓝[>] 0) (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hc : Tendsto (fun c : ℝ => c) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 := hL.mul hc
  rw [mul_zero] at h1
  have h2 : Tendsto (fun c => f c - v) (𝓝[>] 0) (𝓝 0) := by
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
    exact div_mul_cancel₀ _ hc.ne'
  have h3 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := h.cont.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have h4 := h3.sub_const v
  have e : f 0 - v = 0 := tendsto_nhds_unique h4 h2
  have e' : v = f 0 := by linarith
  rw [e'] at hL
  exact not_tendsto_nhds_of_tendsto_atBot h.slope_bot L hL

lemma blows_of {f g g' : ℝ → ℝ} (hfg : ∀ᶠ c in 𝓝[≥] (0 : ℝ), f c = g c)
    (hg : ContinuousWithinAt g (Ici 0) 0) (hd : ∀ c > 0, HasDerivAt g (g' c) c)
    (hb : Tendsto g' (𝓝[>] 0) atBot) : Blows f := by
  have h0mem : f 0 = g 0 := hfg.self_of_nhdsWithin self_mem_Ici
  have hfg' : ∀ᶠ c in 𝓝[>] (0 : ℝ), f c = g c := nhdsWithin_mono _ Ioi_subset_Ici_self hfg
  obtain ⟨δ, δpos, hδ⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hfg
  have δ0 : (0 : ℝ) < δ := δpos
  have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), HasDerivAt f (g' c) c := by
    filter_upwards [Ioo_mem_nhdsGT δ0] with c hc
    refine (hd c hc.1).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hc.1 hc.2] with y hy
    exact hδ ⟨hy.1.le, hy.2⟩
  refine ⟨hev.mono fun c h => h.differentiableAt, ?_, ?_, ?_⟩
  · exact hb.congr' (hev.mono fun c h => h.deriv.symm)
  · exact hg.congr_of_eventuallyEq hfg h0mem
  · rw [tendsto_atBot]
    intro M
    obtain ⟨d, dpos, hd'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (hb.eventually (eventually_le_atBot M))
    have d0 : (0 : ℝ) < d := dpos
    filter_upwards [hfg', Ioo_mem_nhdsGT d0] with c e hc
    have c0 : (0 : ℝ) < c := hc.1
    have gc : ContinuousOn g (Icc 0 c) := by
      intro y hy
      rcases hy.1.eq_or_lt with h | h
      · subst h
        exact hg.mono Icc_subset_Ici_self
      · exact (hd y h).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, eq⟩ := exists_hasDerivAt_eq_slope g g' c0 gc (fun y hy => hd y hy.1)
    have : g' ξ ≤ M := hd' ⟨hξ.1, hξ.2.trans hc.2⟩
    rw [eq, sub_zero] at this
    rw [e, h0mem]
    exact this

/- (2) The bubble at the trading point. -/
theorem blows_b {u : ℝ → ℝ} (hu : IsH P u) : Blows (b P u) := by
  rw [b_eq P hu]
  refine blows_of (g' := db P) (Eventually.of_forall fun _ => rfl) ?_
    (fun c hc => db_deriv P hc) (db_tendsto P)
  have n : Continuous (fun c => D P 0 (-kstar P c)) :=
    (continuous_iff_continuousAt.mpr fun x => (D_deriv P 0 x).continuousAt).comp
      (kstar_cont P).neg
  have s : Continuous (S P) := continuous_iff_continuousAt.mpr fun k => (S_deriv P k).continuousAt
  exact ((n.div (s.comp (kstar_cont P)) fun c => (S_pos P _).ne').div_const _).continuousWithinAt

/- (3) q(x, c) at every fixed x: x ≤ 0 (below the barrier for every c > 0) and x > 0 (beyond the
barrier for small c, second line of (18)). -/
theorem blows_q {u : ℝ → ℝ} (hu : IsH P u) (x : ℝ) : Blows (fun c => q P u x c) := by
  rcases le_or_gt x 0 with hx | hx
  · refine blows_of (g := fun c => D P 0 x / S P (kstar P c) / A P)
      (g' := fun c => -D P 0 x / H P (kstar P c)) ?_
      ((quot_cont P _).div_const _).continuousWithinAt
      (fun c hc => quot_deriv_A P _ hc) (neg_over_H P _ (D_pos P 0 x))
    filter_upwards [self_mem_nhdsWithin] with c hc using q_nonpos P hu hx hc
  · refine blows_of (g := fun c => x / A P + D P 0 (-x) / S P (kstar P c) / A P - c)
      (g' := fun c => -D P 0 (-x) / H P (kstar P c) - 1) ?_
      (((continuous_const.add ((quot_cont P _).div_const _)).sub
        continuous_id).continuousWithinAt)
      (fun c hc => ((quot_deriv_A P _ hc).const_add _).sub (hasDerivAt_id c)) ?_
    · exact (q_pos_eventually P hu hx).filter_mono nhdsWithin_le_nhds
    · refine tendsto_atBot_mono' _ ?_ (neg_over_H P _ (D_pos P 0 (-x)))
      exact Eventually.of_forall fun c => by linarith

/- (3) eta(x, c) for every x. For x ≤ 0 this is the extra volatility of (24) at every c > 0.
For x > 0 the paper defines it only while x < k*(c), which fails for small c (`out_of_range`). -/
theorem blows_eta {u : ℝ → ℝ} (hu : IsH P u) (x : ℝ) : Blows (eta P u x) := by
  rw [eta_eq P hu x]
  have hC : 0 < sig P / A P * D P 1 x := mul_pos (div_pos (sig_pos P) (A_pos P)) (D_pos P 1 x)
  refine blows_of (g' := fun c => -(sig P * D P 1 x) / H P (kstar P c))
    (Eventually.of_forall fun _ => rfl) (quot_cont P _).continuousWithinAt
    (fun c hc => ?_) (neg_over_H P _ (mul_pos (sig_pos P) (D_pos P 1 x)))
  refine (quot_deriv P _ hc).congr_deriv ?_
  have := (A_pos P).ne'
  field_simp

lemma out_of_range {x : ℝ} (hx : 0 < x) : ∀ᶠ c in 𝓝[>] (0 : ℝ), ¬ x < kstar P c := by
  filter_upwards [(kstar_tendsto P).eventually_lt_const hx] with c hc
  exact not_lt.mpr hc.le

/- The display in the paper's own proof (p.1217): for x < k*(c),
deta(x)/dc = - sqrt2 phi sigma_f h'(x) / ([k* - c(r+lambda)][h'(k*) + h'(-k*)]).
It is correct; its limit is minus infinity, not finite. -/
theorem paper_display {u : ℝ → ℝ} (hu : IsH P u) (x : ℝ) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (eta P u x) (-(sig P * deriv u x) /
      ((kstar P c - c * A P) * (deriv u (kstar P c) + deriv u (-kstar P c)))) c := by
  obtain ⟨m, hm, e⟩ := isH_eq_smul P hu
  have eu : u = fun x => m * D P 0 x := funext e
  have ed : ∀ x, deriv u x = m * D P 1 x := fun x => by
    rw [eu]; exact ((D_deriv P 0 x).const_mul m).deriv
  rw [eta_eq P hu x]
  refine (quot_deriv P _ hc).congr_deriv ?_
  have hA := (A_pos P).ne'
  have hm' := hm.ne'
  have hS := (S_pos P (kstar P c)).ne'
  have hH := (H_pos P (kstar_pos P hc)).ne'
  have hk : kstar P c - c * A P = H P (kstar P c) / S P (kstar P c) := by
    rw [← F_kstar P c]; unfold F; ring
  rw [ed, ed, ed, ← mul_add, hk]
  change _ = -(sig P * (m * D P 1 x)) /
    (H P (kstar P c) / S P (kstar P c) * (m * S P (kstar P c)))
  field_simp

/- (4) The negation of the sentence, for every parameter value and every h of Proposition 2: none
of the derivatives of b, q(x), eta(x) is bounded near c = 0, and none of the one-sided derivatives
at c = 0 exists. -/
theorem sentence_false {u : ℝ → ℝ} (hu : IsH P u) (x : ℝ) :
    ∀ f ∈ [b P u, fun c => q P u x c, eta P u x],
      Tendsto (deriv f) (𝓝[>] 0) atBot ∧
      (¬ ∃ M : ℝ, ∀ᶠ c in 𝓝[>] (0 : ℝ), |deriv f c| ≤ M) ∧
      (¬ ∃ L : ℝ, HasDerivWithinAt f L (Ioi 0) 0) := by
  intro f hf
  have : Blows f := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact blows_b P hu
    · exact blows_q P hu x
    · exact blows_eta P hu x
  exact ⟨this.deriv_bot, this.not_bounded, this.no_right_deriv⟩

/- The assumptions can be met. -/
noncomputable def exampleParams : Params where
  r := 1 / 20
  lam := 0
  theta := 1 / 10
  phi := 7 / 10
  sigf := 1
  iotaS := 2
  iotaD := 0
  r_pos := by norm_num
  lam_nonneg := le_rfl
  theta_nonneg := by norm_num
  phi_mem := by constructor <;> norm_num
  sigf_pos := one_pos
  iotaS_pos := by norm_num
  iotaD_nonneg := le_rfl

theorem exists_h : ∃ u, IsH P u := ⟨h0 P, isH_h0 P⟩

/-! ## Separate: the constant in b at c = 0 (proof of Lemma 3, p.1214) -/

lemma I_zero {p : ℝ} (hp : 0 < p) : I p 0 = 2 ^ (p / 2 - 1) * Real.Gamma (p / 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := p - 1) (b := 1 / 2) two_pos
    (by linarith) (by norm_num)
  have e : I p 0 = ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * rexp (-(1 / 2) * t ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    unfold kern
    rw [Real.rpow_two]
    congr 2
    ring
  rw [e, h, show p - 1 + 1 = p by ring]
  have : (1 / 2 : ℝ) ^ (-p / 2) * (1 / 2) = 2 ^ (p / 2 - 1) := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
      show -(-p / 2) = p / 2 by ring, Real.rpow_sub_one two_ne_zero]
    ring
  rw [this]

/- b(0) = sigma_g Gamma(R/2rho) / (4 sqrt(rho) (r+lambda) Gamma(1/2 + R/2rho)). -/
theorem b_zero {u : ℝ → ℝ} (hu : IsH P u) :
    b P u 0 = sig P * Real.Gamma (Rr P / (2 * rho P)) /
      (4 * Real.sqrt (rho P) * A P * Real.Gamma (1 / 2 + Rr P / (2 * rho P))) := by
  have hn := nu_pos P
  have hr := rho_pos P
  have e1 : nu P / 2 = Rr P / (2 * rho P) := by unfold nu; ring
  have e2 : (nu P + 1) / 2 = 1 / 2 + Rr P / (2 * rho P) := by unfold nu; ring
  have d0 : D P 0 0 = 2 ^ (nu P / 2 - 1) * Real.Gamma (Rr P / (2 * rho P)) := by
    unfold D
    simp only [pow_zero, one_mul, Nat.cast_zero, add_zero, mul_zero]
    rw [I_zero hn, e1]
  have d1 : D P 1 0 = kap P * (2 ^ (nu P / 2 - 1) * Real.sqrt 2 *
      Real.Gamma (1 / 2 + Rr P / (2 * rho P))) := by
    unfold D
    simp only [pow_one, Nat.cast_one, mul_zero]
    rw [I_zero (by linarith), e2,
      show 1 / 2 + Rr P / (2 * rho P) - 1 = (nu P / 2 - 1) + 1 / 2 by rw [← e1]; ring,
      Real.rpow_add two_pos, ← Real.sqrt_eq_rpow]
  have G : 0 < Real.Gamma (1 / 2 + Rr P / (2 * rho P)) := by
    apply Real.Gamma_pos_of_pos
    have := div_pos (Rr_pos P) (mul_pos two_pos hr)
    linarith
  rw [b_eq P hu]
  simp only [kstar_zero, neg_zero]
  unfold S
  rw [neg_zero, d0, d1]
  unfold kap
  rw [Real.sqrt_mul zero_le_two]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have s2 : Real.sqrt 2 ≠ 0 := by positivity
  have sr : Real.sqrt (rho P) ≠ 0 := by positivity
  have w : (2 : ℝ) ^ (nu P / 2 - 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have := (A_pos P).ne'
  have := (sig_pos P).ne'
  have := G.ne'
  field_simp
  rw [h2]
  ring

/- The printed formula, sigma_g Gamma(R/2rho) / (2 sqrt(2 rho) (r+lambda) Gamma(1/2 + R/2rho)),
is sqrt 2 times the value of b at c = 0. -/
theorem printed_b0 {u : ℝ → ℝ} (hu : IsH P u) :
    sig P / (2 * Real.sqrt (2 * rho P) * A P) *
        (Real.Gamma (Rr P / (2 * rho P)) / Real.Gamma (1 / 2 + Rr P / (2 * rho P)))
      = Real.sqrt 2 * b P u 0 := by
  have hr := rho_pos P
  have G : 0 < Real.Gamma (1 / 2 + Rr P / (2 * rho P)) := by
    apply Real.Gamma_pos_of_pos
    have := div_pos (Rr_pos P) (mul_pos two_pos hr)
    linarith
  rw [b_zero P hu, Real.sqrt_mul zero_le_two]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have s2 : Real.sqrt 2 ≠ 0 := by positivity
  have sr : Real.sqrt (rho P) ≠ 0 := by positivity
  have := (A_pos P).ne'
  have := G.ne'
  field_simp
  rw [h2]
  ring

end SX4

#print axioms SX4.isH_h0
#print axioms SX4.isH_eq_smul
#print axioms SX4.exists_h
#print axioms SX4.barrier_unique
#print axioms SX4.kstar_tendsto
#print axioms SX4.dkstar_tendsto
#print axioms SX4.blows_b
#print axioms SX4.blows_q
#print axioms SX4.blows_eta
#print axioms SX4.Blows.not_bounded
#print axioms SX4.Blows.no_limit
#print axioms SX4.Blows.no_right_deriv
#print axioms SX4.Blows.no_right_deriv_any
#print axioms SX4.paper_display
#print axioms SX4.sentence_false
#print axioms SX4.b_eq_q
#print axioms SX4.b_zero
#print axioms SX4.printed_b0
#print axioms SX4.exampleParams
