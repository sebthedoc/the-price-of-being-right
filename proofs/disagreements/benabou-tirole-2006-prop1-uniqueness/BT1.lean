import Mathlib

/-!
Benabou and Tirole, "Incentives and Prosocial Behavior", American Economic Review 96(5) (2006),
1652-1678. Proposition 1 (p.1660): "There is a unique (differentiable-reputation) equilibrium".

The reward y is fixed throughout, as in the paper's proof (p.1674). Sections:
  1. the model and the definition of equilibrium, for all parameters;
  2. the regression property of the normal type distribution (proved, not assumed);
  3. for every zeta with zeta/mu >= 0 there is an equilibrium;
  4. Proposition 1 is false (explicit example with a continuum of equilibria);
  5. the wrong sign zeta/mu < 0;
  6. the repair: bounded marginal reputation gives formula (12).
-/

namespace BT1

open MeasureTheory ProbabilityTheory Filter Topology Set Real

/-! ## 1. The model, pp.1656-1660 -/

/- p.1656: "Each individual's preference type or 'identity' v = (va, vy) in R^2 is drawn
independently from a continuous distribution". p.1660 (7): (va, vy) is bivariate normal with
variances sigma_a^2, sigma_y^2, covariance sigma_ay, mean va of either sign and mean vy > 0.
p.1660: "Let actions vary continuously over A = R, with cost C(a) = k a^2 / 2." p.1656: "with
gamma_a >= 0 and gamma_y >= 0", mu = x gamma with x > 0, so mu_a, mu_y >= 0.
`sa`, `sy` are the variances and `say` the covariance; the covariance matrix is positive
definite. -/
structure Model where
  Ω : Type
  mΩ : MeasurableSpace Ω
  P : Measure Ω
  va : Ω → ℝ
  vy : Ω → ℝ
  va_meas : Measurable va
  vy_meas : Measurable vy
  y : ℝ
  k : ℝ
  mua : ℝ
  muy : ℝ
  vabar : ℝ
  vybar : ℝ
  sa : ℝ
  sy : ℝ
  say : ℝ
  k_pos : 0 < k
  mua_nonneg : 0 ≤ mua
  muy_nonneg : 0 ≤ muy
  vybar_pos : 0 < vybar
  sa_pos : 0 < sa
  sy_pos : 0 < sy
  posdef : say ^ 2 < sa * sy
  gauss : HasGaussianLaw (fun ω => (va ω, vy ω)) P
  mean_va : ∫ ω, va ω ∂P = vabar
  mean_vy : ∫ ω, vy ω ∂P = vybar
  var_va : Var[va; P] = sa
  var_vy : Var[vy; P] = sy
  cov_eq : cov[va, vy; P] = say

attribute [instance] Model.mΩ

namespace Model

variable (M : Model)

/-- The type as a random vector. -/
def V (ω : M.Ω) : ℝ × ℝ := (M.va ω, M.vy ω)

/-- What the first order condition reveals about a type: va + y vy (p.1658). -/
def w (v : ℝ × ℝ) : ℝ := v.1 + M.y * v.2

/- The payoff of problem (3), p.1656, with C(a) = k a^2/2; `Ea`, `Ey` are the reputations
E(va | a, y) and E(vy | a, y). -/
noncomputable def payoff (Ea Ey : ℝ → ℝ) (v : ℝ × ℝ) (a : ℝ) : ℝ :=
  (v.1 + v.2 * M.y) * a - M.k * a ^ 2 / 2 + M.mua * Ea a - M.muy * Ey a

end Model

/- A differentiable-reputation equilibrium. The paper has no numbered definition: p.1656
problem (3), p.1661 "an equilibrium corresponds to a pair of functions E(va|a, y) and
E(vy|a, y)", and footnote 17: "we focus attention on equilibria in which the reputation vector,
E(v|a, y), is differentiable in a". Here: a measurable strategy; every type maximises over all
of R; the reputations at the chosen action are versions of the conditional expectations given
the action (Bayes' rule). No regression formula is assumed. -/
structure Equilibrium (M : Model) where
  α : ℝ × ℝ → ℝ
  α_meas : Measurable α
  Ea : ℝ → ℝ
  Ey : ℝ → ℝ
  Ea_diff : Differentiable ℝ Ea
  Ey_diff : Differentiable ℝ Ey
  best : ∀ v a, M.payoff Ea Ey v a ≤ M.payoff Ea Ey v (α v)
  bayes_a : (fun ω => Ea (α (M.V ω))) =ᵐ[M.P]
    M.P[M.va | MeasurableSpace.comap (fun ω => α (M.V ω)) inferInstance]
  bayes_y : (fun ω => Ey (α (M.V ω))) =ᵐ[M.P]
    M.P[M.vy | MeasurableSpace.comap (fun ω => α (M.V ω)) inferInstance]

namespace Model

variable (M : Model)

/-! ### The quantities of formulas (11) and (12) -/

/-- Variance of va + y vy. -/
def s2 : ℝ := M.sa + 2 * M.y * M.say + M.y ^ 2 * M.sy
/-- rho(y), formula (11). -/
noncomputable def rho : ℝ := (M.sa + M.y * M.say) / M.s2
/-- chi(y); the paper defines it by y chi = 1 - rho (p.1660), see `rho_add_y_chi`. -/
noncomputable def chi : ℝ := (M.y * M.sy + M.say) / M.s2
/-- The paper's mu = mua rho - muy chi (p.1674). -/
noncomputable def mu : ℝ := M.mua * M.rho - M.muy * M.chi
def wbar : ℝ := M.vabar + M.y * M.vybar
/-- Formula (12), p.1660. -/
noncomputable def formula12 (v : ℝ × ℝ) : ℝ := (v.1 + v.2 * M.y) / M.k + M.mu

lemma s2_pos : 0 < M.s2 := by
  have h1 := M.sy_pos
  have h2 := M.posdef
  have h : 0 < M.s2 * M.sy := by
    unfold s2
    nlinarith [sq_nonneg (M.y * M.sy + M.say)]
  exact pos_of_mul_pos_left h h1.le

lemma rho_add_y_chi : M.rho + M.y * M.chi = 1 := by
  have h := M.s2_pos.ne'
  unfold rho chi
  field_simp
  unfold s2
  ring

/-! ## 2. The regression property -/

instance : IsProbabilityMeasure M.P := M.gauss.isProbabilityMeasure

lemma w_V_meas : Measurable (fun ω => M.w (M.V ω)) := by
  have := M.va_meas
  have := M.vy_meas
  unfold w V
  fun_prop

lemma va_memLp : MemLp M.va 2 M.P := M.gauss.fst.memLp_two
lemma vy_memLp : MemLp M.vy 2 M.P := M.gauss.snd.memLp_two

lemma w_memLp : MemLp (fun ω => M.w (M.V ω)) 2 M.P :=
  M.va_memLp.add (M.vy_memLp.const_mul M.y)

lemma w_gauss : HasGaussianLaw (fun ω => M.w (M.V ω)) M.P :=
  M.gauss.map_fun (ContinuousLinearMap.fst ℝ ℝ ℝ + M.y • ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma mean_w : ∫ ω, M.w (M.V ω) ∂M.P = M.wbar := by
  have h1 : Integrable M.va M.P := M.va_memLp.integrable one_le_two
  have h2 : Integrable M.vy M.P := M.vy_memLp.integrable one_le_two
  simp only [w, V, wbar]
  rw [integral_add h1 (h2.const_mul _), integral_const_mul, M.mean_va, M.mean_vy]

lemma var_w : Var[fun ω => M.w (M.V ω); M.P] = M.s2 := by
  have h : (fun ω => M.w (M.V ω)) = M.va + fun ω => M.y * M.vy ω := rfl
  rw [h, variance_add M.va_memLp (M.vy_memLp.const_mul _), variance_const_mul,
    covariance_const_mul_right, M.var_va, M.var_vy, M.cov_eq]
  unfold s2
  ring

/-- The law of va + y vy. -/
lemma map_w : M.P.map (fun ω => M.w (M.V ω)) = gaussianReal M.wbar M.s2.toNNReal := by
  rw [M.w_gauss.map_eq_gaussianReal, M.mean_w, M.var_w]

/-- Conditional expectation of a linear function of the type given va + y vy. -/
lemma condExp_linear (c d β : ℝ)
    (hβ : β * M.s2 = c * (M.sa + M.y * M.say) + d * (M.say + M.y * M.sy)) :
    M.P[fun ω => c * M.va ω + d * M.vy ω |
        MeasurableSpace.comap (fun ω => M.w (M.V ω)) inferInstance]
      =ᵐ[M.P] fun ω => c * M.vabar + d * M.vybar + β * (M.w (M.V ω) - M.wbar) := by
  set X : M.Ω → ℝ := fun ω => c * M.va ω + d * M.vy ω with hX
  set W : M.Ω → ℝ := fun ω => M.w (M.V ω) with hW
  set r : M.Ω → ℝ := fun ω => X ω - β * W ω with hr
  have hXm : MemLp X 2 M.P := (M.va_memLp.const_mul c).add (M.vy_memLp.const_mul d)
  have hWm : MemLp W 2 M.P := M.w_memLp
  have hrm : MemLp r 2 M.P := hXm.sub (hWm.const_mul β)
  have hXi : Integrable X M.P := hXm.integrable one_le_two
  have hWi : Integrable W M.P := hWm.integrable one_le_two
  have hri : Integrable r M.P := hrm.integrable one_le_two
  have hmeas_r : Measurable r := by
    have := M.va_meas
    have := M.vy_meas
    have := M.w_V_meas
    fun_prop
  -- the residual and W are jointly Gaussian
  have hjoint : HasGaussianLaw (fun ω => (r ω, W ω)) M.P := by
    let f := ContinuousLinearMap.fst ℝ ℝ ℝ
    let s := ContinuousLinearMap.snd ℝ ℝ ℝ
    have := M.gauss.map_fun ((c • f + d • s - β • (f + M.y • s)).prod (f + M.y • s))
    exact this
  -- and uncorrelated
  have hcovX : cov[X, W; M.P] = β * M.s2 := by
    have e1 : X = (fun ω => c * M.va ω) + fun ω => d * M.vy ω := rfl
    have e2 : W = M.va + fun ω => M.y * M.vy ω := rfl
    have ha := M.va_memLp
    have hy := M.vy_memLp
    rw [hβ, e1, covariance_add_left (ha.const_mul c) (hy.const_mul d) hWm,
      covariance_const_mul_left, covariance_const_mul_left, e2,
      covariance_add_right ha ha (hy.const_mul _), covariance_add_right hy ha (hy.const_mul _),
      covariance_const_mul_right, covariance_const_mul_right,
      covariance_self M.va_meas.aemeasurable, covariance_self M.vy_meas.aemeasurable,
      covariance_comm M.vy M.va, M.var_va, M.var_vy, M.cov_eq]
  have hcov : cov[r, W; M.P] = 0 := by
    have e : r = X - fun ω => β * W ω := rfl
    rw [e, covariance_sub_left hXm (hWm.const_mul β) hWm, covariance_const_mul_left,
      covariance_self M.w_V_meas.aemeasurable, hcovX, M.var_w, sub_self]
  have hind : IndepFun r W M.P := hjoint.indepFun_of_covariance_eq_zero hcov
  have hmle : MeasurableSpace.comap W inferInstance ≤ M.mΩ := M.w_V_meas.comap_le
  have h1 : M.P[r | MeasurableSpace.comap W inferInstance] =ᵐ[M.P] fun _ => ∫ ω, r ω ∂M.P :=
    condExp_indep_eq hmeas_r.comap_le hmle (comap_measurable r).stronglyMeasurable
      (IndepFun_iff_Indep _ _ _ |>.1 hind)
  have h2 : M.P[fun ω => β * W ω | MeasurableSpace.comap W inferInstance]
      = fun ω => β * W ω :=
    condExp_of_stronglyMeasurable hmle
      (((comap_measurable W).const_mul β).stronglyMeasurable) (hWi.const_mul β)
  have h3 : X = r + fun ω => β * W ω := by
    funext ω
    simp [hr]
  have h4 := condExp_add hri (hWi.const_mul β) (MeasurableSpace.comap W inferInstance)
  rw [← h3, h2] at h4
  have hmean : ∫ ω, r ω ∂M.P = c * M.vabar + d * M.vybar - β * M.wbar := by
    have ha : Integrable M.va M.P := M.va_memLp.integrable one_le_two
    have hy : Integrable M.vy M.P := M.vy_memLp.integrable one_le_two
    rw [hr, integral_sub hXi (hWi.const_mul β), integral_const_mul]
    rw [hW, M.mean_w, hX, integral_add (ha.const_mul c) (hy.const_mul d), integral_const_mul,
      integral_const_mul, M.mean_va, M.mean_vy]
  filter_upwards [h4, h1] with ω e4 e1
  rw [e4, Pi.add_apply, e1, hmean]
  ring

/-- Regression property for va: formula (9) read given va + y vy. -/
lemma regression_a :
    M.P[M.va | MeasurableSpace.comap (fun ω => M.w (M.V ω)) inferInstance]
      =ᵐ[M.P] fun ω => M.vabar + M.rho * (M.w (M.V ω) - M.wbar) := by
  have h := M.condExp_linear 1 0 M.rho (by
    unfold rho
    rw [div_mul_cancel₀ _ M.s2_pos.ne']
    ring)
  simpa using h

/-- Regression property for vy: formula (10). -/
lemma regression_y :
    M.P[M.vy | MeasurableSpace.comap (fun ω => M.w (M.V ω)) inferInstance]
      =ᵐ[M.P] fun ω => M.vybar + M.chi * (M.w (M.V ω) - M.wbar) := by
  have h := M.condExp_linear 0 1 M.chi (by
    unfold chi
    rw [div_mul_cancel₀ _ M.s2_pos.ne']
    ring)
  simpa using h

/-! ## 3. Every zeta with zeta/mu >= 0 gives an equilibrium -/

/-- The type va + y vy that chooses a when the marginal reputation is k(mu + zeta e^(-a/mu)),
the general solution on p.1674. -/
noncomputable def psi (ζ a : ℝ) : ℝ := M.k * (a - M.mu - ζ * exp (-a / M.mu))

/-- The conditions on the constant of integration: zero, or mu nonzero and zeta/mu >= 0. -/
def Good (ζ : ℝ) : Prop := ζ = 0 ∨ (M.mu ≠ 0 ∧ 0 ≤ ζ / M.mu)

lemma good_zero : M.Good 0 := Or.inl rfl

lemma psi_incr {ζ : ℝ} (hζ : M.Good ζ) {a b : ℝ} (hab : a ≤ b) :
    M.k * (b - a) ≤ M.psi ζ b - M.psi ζ a := by
  have key : ζ * exp (-b / M.mu) ≤ ζ * exp (-a / M.mu) := by
    rcases hζ with rfl | ⟨hμ, h⟩
    · simp
    rcases lt_or_gt_of_ne hμ with hneg | hpos
    · have hz : ζ ≤ 0 := by
        by_contra hc
        exact absurd h (not_le.2 (div_neg_of_pos_of_neg (not_le.1 hc) hneg))
      apply mul_le_mul_of_nonpos_left _ hz
      apply exp_le_exp.2
      exact div_le_div_of_nonpos_of_le hneg.le (by linarith)
    · have hz : 0 ≤ ζ := by
        have := mul_nonneg h hpos.le
        rwa [div_mul_cancel₀ _ hμ] at this
      apply mul_le_mul_of_nonneg_left _ hz
      apply exp_le_exp.2
      exact div_le_div_of_nonneg_right (by linarith) hpos.le
  have := mul_le_mul_of_nonneg_left key M.k_pos.le
  unfold psi
  nlinarith

lemma psi_strictMono {ζ : ℝ} (hζ : M.Good ζ) : StrictMono (M.psi ζ) := by
  intro a b hab
  have := M.psi_incr hζ hab.le
  have := mul_pos M.k_pos (sub_pos.2 hab)
  linarith

lemma psi_differentiable (ζ : ℝ) : Differentiable ℝ (M.psi ζ) := by
  unfold psi
  fun_prop

lemma psi_surj {ζ : ℝ} (hζ : M.Good ζ) : Function.Surjective (M.psi ζ) := by
  have hk := M.k_pos
  refine (M.psi_differentiable ζ).continuous.surjective ?_ ?_
  · have h : Tendsto (fun a => M.k * a + M.psi ζ 0) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hk)
    refine tendsto_atTop_mono' _ ?_ h
    filter_upwards [eventually_ge_atTop 0] with a ha
    have := M.psi_incr hζ ha
    linarith
  · have h : Tendsto (fun a => M.k * a + M.psi ζ 0) atBot atBot :=
      tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atBot hk)
    refine tendsto_atBot_mono' _ ?_ h
    filter_upwards [eventually_le_atBot 0] with a ha
    have := M.psi_incr hζ ha
    linarith

/-- The inverse of psi: the action of a type with va + y vy = t. -/
noncomputable def iso (ζ : ℝ) (hζ : M.Good ζ) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (M.psi ζ) (M.psi_strictMono hζ) (M.psi_surj hζ)

noncomputable def g (ζ : ℝ) (hζ : M.Good ζ) (t : ℝ) : ℝ := (M.iso ζ hζ).symm t

lemma psi_g {ζ : ℝ} (hζ : M.Good ζ) (t : ℝ) : M.psi ζ (M.g ζ hζ t) = t :=
  (M.iso ζ hζ).apply_symm_apply t

lemma g_meas {ζ : ℝ} (hζ : M.Good ζ) : Measurable (M.g ζ hζ) :=
  (M.iso ζ hζ).symm.continuous.measurable

/-- The reputations of the candidate zeta: formulas (9) and (10) with va + y vy = psi(a). -/
noncomputable def repA (ζ a : ℝ) : ℝ := M.vabar + M.rho * (M.psi ζ a - M.wbar)
noncomputable def repY (ζ a : ℝ) : ℝ := M.vybar + M.chi * (M.psi ζ a - M.wbar)

lemma repA_diff (ζ : ℝ) : Differentiable ℝ (M.repA ζ) := by
  unfold repA psi
  fun_prop

lemma repY_diff (ζ : ℝ) : Differentiable ℝ (M.repY ζ) := by
  unfold repY psi
  fun_prop

/-- The marginal net reputation of the candidate is k(mu + zeta e^(-a/mu)), as on p.1674. -/
lemma marginal_reputation (ζ a : ℝ) (hμ : M.mu ≠ 0) :
    HasDerivAt (fun a => M.mua * M.repA ζ a - M.muy * M.repY ζ a)
      (M.k * (M.mu + ζ * exp (-a / M.mu))) a := by
  have h1 : HasDerivAt (fun a => -a / M.mu) (-1 / M.mu) a := (hasDerivAt_neg a).div_const _
  have h2 : HasDerivAt (M.psi ζ) (M.k * (1 - ζ * (exp (-a / M.mu) * (-1 / M.mu)))) a :=
    (((hasDerivAt_id a).sub_const M.mu).sub (h1.exp.const_mul ζ)).const_mul M.k
  have h3 := ((((h2.sub_const M.wbar).const_mul M.rho).const_add M.vabar).const_mul M.mua).sub
    ((((h2.sub_const M.wbar).const_mul M.chi).const_add M.vybar).const_mul M.muy)
  refine h3.congr_deriv ?_
  have e : M.mua * M.rho - M.muy * M.chi = M.mu := rfl
  have : M.mu * (M.k * (1 - ζ * (exp (-a / M.mu) * (-1 / M.mu))))
      = M.k * (M.mu + ζ * exp (-a / M.mu)) := by
    field_simp
    ring
  rw [← this, ← e]
  ring

lemma payoff_rep (ζ : ℝ) (v : ℝ × ℝ) (a : ℝ) :
    M.payoff (M.repA ζ) (M.repY ζ) v a
      = M.w v * a - M.k * a ^ 2 / 2 + M.mu * (M.psi ζ a - M.wbar)
        + (M.mua * M.vabar - M.muy * M.vybar) := by
  unfold payoff repA repY mu w
  ring

lemma payoff_gap {ζ : ℝ} (hζ : M.Good ζ) (v : ℝ × ℝ) (a : ℝ) :
    M.payoff (M.repA ζ) (M.repY ζ) v a
      ≤ M.payoff (M.repA ζ) (M.repY ζ) v (M.g ζ hζ (M.w v)) := by
  set b := M.g ζ hζ (M.w v) with hb
  have hw : M.w v = M.psi ζ b := (M.psi_g hζ _).symm
  rw [M.payoff_rep, M.payoff_rep, hw]
  have hk := M.k_pos
  have key : 0 ≤ M.mu * (ζ * exp (-b / M.mu) - ζ * exp (-a / M.mu))
      * (-1) - ζ * exp (-b / M.mu) * (b - a) := by
    rcases hζ with rfl | ⟨hμ, h⟩
    · simp
    have hμζ : 0 ≤ M.mu * ζ := by
      have := mul_nonneg h (mul_self_nonneg M.mu)
      have e : ζ / M.mu * (M.mu * M.mu) = M.mu * ζ := by field_simp
      rwa [e] at this
    set t := (b - a) / M.mu with ht
    have hE : exp (-a / M.mu) = exp (-b / M.mu) * exp t := by
      rw [← exp_add]
      congr 1
      rw [ht]
      ring
    have hba : b - a = M.mu * t := by
      rw [ht]
      field_simp
    have : 0 ≤ M.mu * ζ * exp (-b / M.mu) * (exp t - 1 - t) := by
      have h1 := add_one_le_exp t
      exact mul_nonneg (mul_nonneg hμζ (exp_pos _).le) (by linarith)
    rw [hE, hba]
    linear_combination this
  have h2 : 0 ≤ M.k * ((b - a) ^ 2 / 2
      + (M.mu * (ζ * exp (-b / M.mu) - ζ * exp (-a / M.mu)) * (-1)
          - ζ * exp (-b / M.mu) * (b - a))) :=
    mul_nonneg hk.le (add_nonneg (by positivity) key)
  unfold psi
  linear_combination h2

lemma comap_g {ζ : ℝ} (hζ : M.Good ζ) :
    MeasurableSpace.comap (fun ω => M.g ζ hζ (M.w (M.V ω))) inferInstance
      = MeasurableSpace.comap (fun ω => M.w (M.V ω)) inferInstance := by
  have h : MeasurableSpace.comap (M.g ζ hζ) (borel ℝ) = borel ℝ := by
    rw [← BorelSpace.measurable_eq (α := ℝ)]
    exact
    ((M.iso ζ hζ).symm.toHomeomorph.toMeasurableEquiv).measurableEmbedding.comap_eq
  rw [← BorelSpace.measurable_eq (α := ℝ)] at h
  conv_rhs => rw [← h]
  rw [MeasurableSpace.comap_comp]
  rfl

/-- The equilibrium with constant of integration zeta. -/
noncomputable def eqm (ζ : ℝ) (hζ : M.Good ζ) : Equilibrium M where
  α v := M.g ζ hζ (M.w v)
  α_meas := (M.g_meas hζ).comp (by unfold w; fun_prop)
  Ea := M.repA ζ
  Ey := M.repY ζ
  Ea_diff := M.repA_diff ζ
  Ey_diff := M.repY_diff ζ
  best v a := M.payoff_gap hζ v a
  bayes_a := by
    rw [M.comap_g hζ]
    refine Filter.EventuallyEq.trans (Eventually.of_forall fun ω => ?_) M.regression_a.symm
    simp [repA, M.psi_g]
  bayes_y := by
    rw [M.comap_g hζ]
    refine Filter.EventuallyEq.trans (Eventually.of_forall fun ω => ?_) M.regression_y.symm
    simp [repY, M.psi_g]

/-- The action of the equilibrium zeta solves a - zeta e^(-a/mu) = (va + y vy)/k + mu. -/
lemma eqm_equation {ζ : ℝ} (hζ : M.Good ζ) (v : ℝ × ℝ) :
    (M.eqm ζ hζ).α v - ζ * exp (-(M.eqm ζ hζ).α v / M.mu) = M.formula12 v := by
  have h := M.psi_g hζ (M.w v)
  have hk := M.k_pos.ne'
  change M.g ζ hζ (M.w v) - ζ * exp (-M.g ζ hζ (M.w v) / M.mu) = M.formula12 v
  have e : v.1 + v.2 * M.y = M.w v := by unfold w; ring
  have e2 : M.formula12 v = M.w v / M.k + M.mu := by
    unfold formula12
    rw [e]
  unfold psi at h
  have h2 : M.w v / M.k = M.g ζ hζ (M.w v) - M.mu - ζ * exp (-M.g ζ hζ (M.w v) / M.mu) :=
    (div_eq_iff hk).2 (by rw [mul_comm]; exact h.symm)
  rw [e2, h2]
  ring

/-- zeta = 0 is the equilibrium of formula (12). -/
lemma eqm_zero (v : ℝ × ℝ) : (M.eqm 0 M.good_zero).α v = M.formula12 v := by
  simpa using M.eqm_equation M.good_zero v

/-- Different constants give different actions for EVERY type. -/
lemma eqm_ne {ζ₁ ζ₂ : ℝ} (h₁ : M.Good ζ₁) (h₂ : M.Good ζ₂) (h : ζ₁ ≠ ζ₂) (v : ℝ × ℝ) :
    (M.eqm ζ₁ h₁).α v ≠ (M.eqm ζ₂ h₂).α v := by
  intro he
  have e1 := M.eqm_equation h₁ v
  have e2 := M.eqm_equation h₂ v
  rw [he] at e1
  exact h (mul_right_cancel₀ (exp_pos _).ne' (by linarith : ζ₁ * _ = ζ₂ * _))

/-- A larger constant gives a larger action for every type. -/
lemma g_lt {ζ₁ ζ₂ : ℝ} (h₁ : M.Good ζ₁) (h₂ : M.Good ζ₂) (h : ζ₁ < ζ₂) (t : ℝ) :
    M.g ζ₁ h₁ t < M.g ζ₂ h₂ t := by
  apply (M.psi_strictMono h₂).lt_iff_lt.1
  rw [M.psi_g]
  conv_rhs => rw [← M.psi_g h₁ t]
  unfold psi
  apply mul_lt_mul_of_pos_left _ M.k_pos
  have := mul_lt_mul_of_pos_right h (exp_pos (-M.g ζ₁ h₁ t / M.mu))
  linarith

/-- The action differs from that of (12) by at most |zeta| e^(-((t/k)+mu)/mu). -/
lemma g_bound {ζ : ℝ} (hζ : M.Good ζ) (t : ℝ) :
    |M.g ζ hζ t - (t / M.k + M.mu)| ≤ |ζ| * exp (-(t / M.k + M.mu) / M.mu) := by
  have hk := M.k_pos.ne'
  have h := M.psi_g hζ t
  unfold psi at h
  have h2 : t / M.k = M.g ζ hζ t - M.mu - ζ * exp (-M.g ζ hζ t / M.mu) :=
    (div_eq_iff hk).2 (by rw [mul_comm]; exact h.symm)
  have e : M.g ζ hζ t - (t / M.k + M.mu) = ζ * exp (-M.g ζ hζ t / M.mu) := by
    rw [h2]
    ring
  generalize M.g ζ hζ t = u at e ⊢
  rcases hζ with h0 | ⟨hμ, hs⟩
  · rw [e, h0]
    simp
  rw [e, abs_mul, abs_of_pos (exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply exp_le_exp.2
  have : 0 ≤ (u - (t / M.k + M.mu)) / M.mu := by
    rw [e, mul_div_right_comm]
    exact mul_nonneg hs (exp_pos _).le
  rw [sub_div] at this
  rw [neg_div, neg_div]
  linarith

lemma integrable_exp_w (c d : ℝ) :
    Integrable (fun ω => exp (c * M.w (M.V ω) + d)) M.P := by
  have h : Integrable (fun t => exp (c * t + d)) (M.P.map (fun ω => M.w (M.V ω))) := by
    rw [M.map_w]
    simp_rw [exp_add]
    exact (integrable_exp_mul_gaussianReal c).mul_const _
  exact h.comp_measurable M.w_V_meas

lemma formula12_integrable : Integrable (fun ω => M.formula12 (M.V ω)) M.P := by
  have hW : Integrable (fun ω => M.w (M.V ω)) M.P := M.w_memLp.integrable one_le_two
  have e : (fun ω => M.formula12 (M.V ω)) = fun ω => M.w (M.V ω) / M.k + M.mu := by
    funext ω
    unfold formula12 w
    ring
  rw [e]
  exact (hW.div_const _).add (integrable_const _)

lemma exp_bound_integrable :
    Integrable (fun ω => exp (-(M.w (M.V ω) / M.k + M.mu) / M.mu)) M.P := by
  refine (M.integrable_exp_w (-1 / (M.k * M.mu)) (-M.mu / M.mu)).congr
    (Eventually.of_forall fun ω => ?_)
  dsimp only
  congr 1
  rw [neg_add, add_div]
  congr 1
  rw [div_mul_eq_mul_div, neg_one_mul, neg_div, neg_div, div_div]

lemma g_integrable {ζ : ℝ} (hζ : M.Good ζ) :
    Integrable (fun ω => M.g ζ hζ (M.w (M.V ω))) M.P := by
  have hW : Integrable (fun ω => M.w (M.V ω) / M.k + M.mu) M.P :=
    ((M.w_memLp.integrable one_le_two).div_const _).add (integrable_const _)
  have hdiff : Integrable
      (fun ω => M.g ζ hζ (M.w (M.V ω)) - (M.w (M.V ω) / M.k + M.mu)) M.P := by
    refine (M.exp_bound_integrable.const_mul |ζ|).mono' ?_ (Eventually.of_forall fun ω => ?_)
    · have := (M.g_meas hζ).comp M.w_V_meas
      have := M.w_V_meas
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · rw [Real.norm_eq_abs]
      exact M.g_bound hζ _
  refine (hdiff.add hW).congr (Eventually.of_forall fun ω => ?_)
  simp

/-- Expected contribution of an equilibrium. -/
noncomputable def supply (e : Equilibrium M) : ℝ := ∫ ω, e.α (M.V ω) ∂M.P

/-- Expected contributions are strictly increasing in the constant of integration. -/
lemma supply_strict {ζ₁ ζ₂ : ℝ} (h₁ : M.Good ζ₁) (h₂ : M.Good ζ₂) (h : ζ₁ < ζ₂) :
    M.supply (M.eqm ζ₁ h₁) < M.supply (M.eqm ζ₂ h₂) := by
  have i1 := M.g_integrable h₁
  have i2 := M.g_integrable h₂
  have hpos : 0 < ∫ ω, (M.g ζ₂ h₂ (M.w (M.V ω)) - M.g ζ₁ h₁ (M.w (M.V ω))) ∂M.P := by
    rw [integral_pos_iff_support_of_nonneg
      (fun ω => (sub_pos.2 (M.g_lt h₁ h₂ h _)).le) (i2.sub i1)]
    have : Function.support (fun ω => M.g ζ₂ h₂ (M.w (M.V ω)) - M.g ζ₁ h₁ (M.w (M.V ω)))
        = univ :=
      eq_univ_of_forall fun ω => (sub_pos.2 (M.g_lt h₁ h₂ h _)).ne'
    rw [this, measure_univ]
    exact one_pos
  rw [integral_sub i2 i1] at hpos
  exact sub_pos.1 hpos

end Model

/-! ## 4. Proposition 1 -/

/- p.1660: "PROPOSITION 1: Let all agents have the same image concern (mu_a, mu_y). There is a unique
(differentiable-reputation) equilibrium, in which an agent with preferences (va, vy) contributes
at the level (12)". The uniqueness part is stated in its weakest form: actions agree with (12)
almost surely. -/
def Proposition1 : Prop :=
  ∀ M : Model, (∃ e : Equilibrium M, ∀ v, e.α v = M.formula12 v) ∧
    ∀ e : Equilibrium M, ∀ᵐ ω ∂M.P, e.α (M.V ω) = M.formula12 (M.V ω)

/-- The existence part of Proposition 1 is right, for all parameters. -/
theorem formula12_is_equilibrium (M : Model) :
    ∃ e : Equilibrium M, ∀ v, e.α v = M.formula12 v :=
  ⟨M.eqm 0 M.good_zero, M.eqm_zero⟩

/-- For all parameters with mu nonzero, every zeta with zeta/mu >= 0 gives an equilibrium,
these differ for every type, and there is a continuum of them. -/
theorem continuum (M : Model) (hμ : M.mu ≠ 0) :
    ∃ e : {ζ : ℝ // 0 ≤ ζ / M.mu} → Equilibrium M,
      (∀ ζ v, (e ζ).α v - ζ.1 * exp (-(e ζ).α v / M.mu) = M.formula12 v) ∧
      (∀ ζ₁ ζ₂, ζ₁ ≠ ζ₂ → ∀ v, (e ζ₁).α v ≠ (e ζ₂).α v) ∧
      (∀ ζ₁ ζ₂, ζ₁.1 < ζ₂.1 → M.supply (e ζ₁) < M.supply (e ζ₂)) :=
  ⟨fun ζ => M.eqm ζ.1 (Or.inr ⟨hμ, ζ.2⟩), fun _ v => M.eqm_equation _ v,
    fun _ _ h v => M.eqm_ne _ _ (fun e => h (Subtype.ext e)) v,
    fun _ _ h => M.supply_strict _ _ h⟩

/-! ### The example -/

/-- va ~ N(0,1), vy ~ N(1,1), independent; k = 1, mua = 2, muy = 0; reward y. -/
noncomputable def ex (y : ℝ) : Model where
  Ω := ℝ × ℝ
  mΩ := inferInstance
  P := (gaussianReal 0 1).prod (gaussianReal 1 1)
  va := Prod.fst
  vy := Prod.snd
  va_meas := measurable_fst
  vy_meas := measurable_snd
  y := y
  k := 1
  mua := 2
  muy := 0
  vabar := 0
  vybar := 1
  sa := 1
  sy := 1
  say := 0
  k_pos := one_pos
  mua_nonneg := by norm_num
  muy_nonneg := le_rfl
  vybar_pos := one_pos
  sa_pos := one_pos
  sy_pos := one_pos
  posdef := by norm_num
  gauss := by
    have h : HasGaussianLaw (id : ℝ × ℝ → ℝ × ℝ) ((gaussianReal 0 1).prod (gaussianReal 1 1)) :=
      IsGaussian.hasGaussianLaw_id
    exact h
  mean_va := by
    rw [integral_fun_fst (fun x : ℝ => x)]
    simp
  mean_vy := by
    rw [integral_fun_snd (fun x : ℝ => x)]
    simp
  var_va := by
    have h := (measurePreserving_fst (μ := gaussianReal 0 1) (ν := gaussianReal 1 1)).variance_fun_comp
      (f := id) aemeasurable_id
    simp only [id] at h
    rw [h]
    simp
  var_vy := by
    have h := (measurePreserving_snd (μ := gaussianReal 0 1) (ν := gaussianReal 1 1)).variance_fun_comp
      (f := id) aemeasurable_id
    simp only [id] at h
    rw [h]
    simp
  cov_eq := by
    have h : IndepFun (fun p : ℝ × ℝ => p.1) (fun p : ℝ × ℝ => p.2)
        ((gaussianReal 0 1).prod (gaussianReal 1 1)) :=
      indepFun_prod (X := id) (Y := id) measurable_id measurable_id
    exact h.covariance_eq_zero
      ((memLp_id_gaussianReal 2).comp_fst _) ((memLp_id_gaussianReal 2).comp_snd _)

lemma ex_mu (y : ℝ) : (ex y).mu = 2 / (1 + y ^ 2) := by
  simp [Model.mu, Model.rho, Model.chi, Model.s2, ex]
  ring

lemma ex_mu_one : (ex 1).mu = 1 := by
  rw [ex_mu]
  norm_num

lemma ex_good {ζ : ℝ} (hζ : 0 ≤ ζ) : (ex 1).Good ζ :=
  Or.inr ⟨by rw [ex_mu_one]; exact one_ne_zero, by rwa [ex_mu_one, div_one]⟩

/-- y = 1, k = 1, mua = 2, muy = 0: for every zeta >= 0 the strategy solving
a - zeta e^(-a) = va + vy + 1 is an equilibrium; different zeta give different actions for
every type and different expected contributions. -/
theorem example_continuum :
    ∃ e : {ζ : ℝ // 0 ≤ ζ} → Equilibrium (ex 1),
      (∀ ζ v, (e ζ).α v - ζ.1 * exp (-(e ζ).α v) = v.1 + v.2 + 1) ∧
      (∀ ζ₁ ζ₂, ζ₁ ≠ ζ₂ → ∀ v, (e ζ₁).α v ≠ (e ζ₂).α v) ∧
      (∀ ζ₁ ζ₂, ζ₁.1 < ζ₂.1 → (ex 1).supply (e ζ₁) < (ex 1).supply (e ζ₂)) := by
  refine ⟨fun ζ => (ex 1).eqm ζ.1 (ex_good ζ.2), fun ζ v => ?_,
    fun _ _ h v => (ex 1).eqm_ne _ _ (fun e => h (Subtype.ext e)) v,
    fun _ _ h => (ex 1).supply_strict _ _ h⟩
  have h := (ex 1).eqm_equation (ex_good ζ.2) v
  rw [ex_mu_one, div_one] at h
  rw [h, Model.formula12, ex_mu_one]
  simp [ex]

/-- Proposition 1 is false. -/
theorem proposition1_false : ¬ Proposition1 := by
  intro h
  have hu := (h (ex 1)).2 ((ex 1).eqm 1 (ex_good zero_le_one))
  obtain ⟨ω, hω⟩ := hu.exists
  refine (ex 1).eqm_ne (ex_good zero_le_one) (ex 1).good_zero one_ne_zero ((ex 1).V ω) ?_
  rw [hω, (ex 1).eqm_zero]

/-! ## 5. The wrong sign -/

/- p.1674: "the objective function of every agent is not globally concave and is actually
maximized at a = +-infinity". True when zeta/mu < 0: the payoff is unbounded above for every
type, with the reputations (9), (10) that belong to zeta. -/
theorem wrong_sign_unbounded (M : Model) {ζ : ℝ} (h : ζ / M.mu < 0) (v : ℝ × ℝ) (B : ℝ) :
    ∃ a, B < M.payoff (M.repA ζ) (M.repY ζ) v a := by
  have hμ : M.mu ≠ 0 := by
    intro h0
    rw [h0, div_zero] at h
    exact lt_irrefl _ h
  have hμζ : M.mu * ζ < 0 := by
    have := mul_neg_of_neg_of_pos h (mul_self_pos.2 hμ)
    have e : ζ / M.mu * (M.mu * M.mu) = M.mu * ζ := by field_simp
    rwa [e] at this
  have hk := M.k_pos
  set c := -(M.k * (M.mu * ζ)) with hc
  have hcpos : 0 < c := by
    have := mul_neg_of_pos_of_neg hk hμζ
    linarith
  set p := (M.w v + M.k * M.mu) * M.mu with hp
  set q := M.k * M.mu ^ 2 / 2 with hq
  set C := -(M.k * M.mu ^ 2) - M.mu * M.wbar + (M.mua * M.vabar - M.muy * M.vybar) with hC
  have hq0 : 0 ≤ q := by positivity
  -- along a = -mu t the payoff is at least C - p t - q t^2 + c t^3/6
  have low : ∀ t : ℝ, 0 ≤ t →
      C - p * t - q * t ^ 2 + c * (t ^ 3 / 6)
        ≤ M.payoff (M.repA ζ) (M.repY ζ) v (-M.mu * t) := by
    intro t ht
    have he : t ^ 3 / 6 ≤ exp t := by
      have h3 := Real.sum_le_exp_of_nonneg ht 4
      simp [Finset.sum_range_succ, Nat.factorial] at h3
      nlinarith [sq_nonneg t]
    have earg : -(-M.mu * t) / M.mu = t := by field_simp
    have hpay : M.payoff (M.repA ζ) (M.repY ζ) v (-M.mu * t)
        = C - p * t - q * t ^ 2 + c * exp t := by
      rw [M.payoff_rep]
      unfold Model.psi
      rw [earg, hC, hp, hq, hc]
      ring
    rw [hpay]
    have := mul_le_mul_of_nonneg_left he hcpos.le
    linarith
  set t := 1 + 6 * (|p| + q + |C - B| + 1) / c with ht
  have ht1 : 1 ≤ t := by
    have : 0 ≤ 6 * (|p| + q + |C - B| + 1) / c := by positivity
    linarith
  refine ⟨-M.mu * t, lt_of_lt_of_le ?_ (low t (by linarith))⟩
  have hct : 6 * (|p| + q + |C - B| + 1) ≤ c * t := by
    have e : c * t = c + 6 * (|p| + q + |C - B| + 1) := by
      rw [ht]
      field_simp
    linarith
  have h2 : (|p| + q + |C - B| + 1) * t ^ 2 ≤ c * (t ^ 3 / 6) := by
    have := mul_le_mul_of_nonneg_right hct (sq_nonneg t)
    linear_combination this / 6
  have htt : t ≤ t ^ 2 := by nlinarith
  have h1t : 1 ≤ t ^ 2 := le_trans ht1 htt
  have a1 : p * t ≤ |p| * t ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self p) (by linarith))
      (mul_le_mul_of_nonneg_left htt (abs_nonneg p))
  have a2 : B - C ≤ |C - B| * t ^ 2 := by
    have : B - C ≤ |C - B| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact this.trans (le_mul_of_one_le_right (abs_nonneg _) h1t)
  nlinarith

/-- Hence no equilibrium has the reputations of a constant of the wrong sign. -/
theorem wrong_sign_no_equilibrium (M : Model) {ζ : ℝ} (h : ζ / M.mu < 0) :
    ¬ ∃ e : Equilibrium M, e.Ea = M.repA ζ ∧ e.Ey = M.repY ζ := by
  rintro ⟨e, ha, hy⟩
  obtain ⟨a, hlt⟩ := wrong_sign_unbounded M h (0, 0) (M.payoff e.Ea e.Ey (0, 0) (e.α (0, 0)))
  rw [← ha, ← hy] at hlt
  exact (e.best (0, 0) a).not_gt hlt

/-! ## 6. The repair: bounded marginal reputation -/

namespace Repair

variable {M : Model} (e : Equilibrium M)

/-- Net reputational payoff R(a). -/
noncomputable def R (a : ℝ) : ℝ := M.mua * e.Ea a - M.muy * e.Ey a

/-- k a - R'(a): the type that can choose a. -/
noncomputable def phi (a : ℝ) : ℝ := M.k * a - deriv (R e) a

/-- The action of the type (t, 0); by `best` it is optimal for every type with va + y vy = t. -/
def b (t : ℝ) : ℝ := e.α (t, 0)

noncomputable def U (t a : ℝ) : ℝ := t * a - M.k * a ^ 2 / 2 + R e a

def Opt (t a : ℝ) : Prop := ∀ x, U e t x ≤ U e t a

lemma payoff_U (v : ℝ × ℝ) (a : ℝ) : M.payoff e.Ea e.Ey v a = U e (M.w v) a := by
  unfold Model.payoff U R Model.w
  ring

lemma opt_α (v : ℝ × ℝ) : Opt e (M.w v) (e.α v) := by
  intro x
  rw [← payoff_U, ← payoff_U]
  exact e.best v x

lemma opt_b (t : ℝ) : Opt e t (b e t) := by
  have h := opt_α e (t, 0)
  have e0 : M.w (t, 0) = t := by simp [Model.w]
  rwa [e0] at h

lemma R_diff : Differentiable ℝ (R e) :=
  (e.Ea_diff.const_mul _).sub (e.Ey_diff.const_mul _)

/-- First order condition. -/
lemma foc {t a : ℝ} (h : Opt e t a) : phi e a = t := by
  have hd : HasDerivAt (U e t) (t * 1 - M.k * (↑2 * a ^ 1) / 2 + deriv (R e) a) a := by
    have h1 := (hasDerivAt_id a).const_mul t
    have h2 := ((hasDerivAt_pow 2 a).const_mul M.k).div_const 2
    exact (h1.sub h2).add (R_diff e a).hasDerivAt
  have hm : IsLocalMax (U e t) a := Eventually.of_forall h
  have h0 := hm.hasDerivAt_eq_zero hd
  unfold phi
  linear_combination -h0

/-- Single crossing. -/
lemma opt_mono {t₁ t₂ a₁ a₂ : ℝ} (h₁ : Opt e t₁ a₁) (h₂ : Opt e t₂ a₂) (ht : t₁ < t₂) :
    a₁ < a₂ := by
  have i1 := h₁ a₂
  have i2 := h₂ a₁
  unfold U at i1 i2
  have : 0 ≤ (t₂ - t₁) * (a₂ - a₁) := by linear_combination i1 + i2
  have hle : a₁ ≤ a₂ := by
    have := nonneg_of_mul_nonneg_right this (sub_pos.2 ht)
    linarith
  refine lt_of_le_of_ne hle fun heq => ?_
  have f1 := foc e h₁
  have f2 := foc e h₂
  rw [heq] at f1
  linarith

lemma b_strictMono : StrictMono (b e) := fun _ _ h => opt_mono e (opt_b e _) (opt_b e _) h

/-- Where b is continuous the optimal action is unique. -/
lemma unique_at_continuity {t a : ℝ} (hc : ContinuousAt (b e) t) (h : Opt e t a) : a = b e t := by
  apply le_antisymm
  · have : Tendsto (b e) (𝓝[>] t) (𝓝 (b e t)) := hc.continuousWithinAt
    exact ge_of_tendsto this (eventually_nhdsWithin_of_forall fun s hs =>
      (opt_mono e h (opt_b e s) hs).le)
  · have : Tendsto (b e) (𝓝[<] t) (𝓝 (b e t)) := hc.continuousWithinAt
    exact le_of_tendsto this (eventually_nhdsWithin_of_forall fun s hs =>
      (opt_mono e (opt_b e s) h hs).le)

/-- Almost every type takes the action b(va + y vy). -/
lemma ae_action : ∀ᵐ ω ∂M.P, e.α (M.V ω) = b e (M.w (M.V ω)) := by
  have hcount := (b_strictMono e).monotone.countable_not_continuousAt
  have hnull : (gaussianReal M.wbar M.s2.toNNReal) {t | ¬ContinuousAt (b e) t} = 0 := by
    have : NullSingletonClass (gaussianReal M.wbar M.s2.toNNReal) :=
      nullSingletonClass_gaussianReal (toNNReal_pos.2 M.s2_pos).ne'
    exact hcount.measure_zero _
  rw [← M.map_w] at hnull
  have h : ∀ᵐ ω ∂M.P, ContinuousAt (b e) (M.w (M.V ω)) := by
    rw [ae_iff]
    exact measure_mono_null (fun ω h => h)
      (nonpos_iff_eq_zero.1 ((Measure.le_map_apply M.w_V_meas.aemeasurable _).trans hnull.le))
  filter_upwards [h] with ω hω
  exact unique_at_continuity e hω (opt_α e _)

/-- Bayes' rule and the tower property: the reputation of b(t) is linear in t, a.e. -/
lemma ae_reputation (Er : ℝ → ℝ) (hEr : Differentiable ℝ Er) (X : M.Ω → ℝ) (c β : ℝ)
    (hbayes : (fun ω => Er (e.α (M.V ω))) =ᵐ[M.P]
      M.P[X | MeasurableSpace.comap (fun ω => e.α (M.V ω)) inferInstance])
    (hreg : M.P[X | MeasurableSpace.comap (fun ω => M.w (M.V ω)) inferInstance]
      =ᵐ[M.P] fun ω => c + β * (M.w (M.V ω) - M.wbar)) :
    ∀ᵐ ω ∂M.P, Er (b e (M.w (M.V ω))) = c + β * (M.w (M.V ω) - M.wbar) := by
  set W : M.Ω → ℝ := fun ω => M.w (M.V ω) with hW
  set A : M.Ω → ℝ := fun ω => e.α (M.V ω) with hA
  have hAm : Measurable A := by
    have h1 := e.α_meas
    have h2 := M.va_meas
    have h3 := M.vy_meas
    exact h1.comp (h2.prodMk h3)
  have hmeasR : Measurable (deriv (R e)) := measurable_deriv _
  have hphim : Measurable (phi e) := by
    unfold phi
    fun_prop
  have hWA : W = phi e ∘ A := by
    funext ω
    exact (foc e (opt_α e (M.V ω))).symm
  -- the action reveals va + y vy
  have hle : MeasurableSpace.comap W inferInstance
      ≤ MeasurableSpace.comap A inferInstance := by
    rw [hWA, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hphim.comap_le
  have htower := condExp_condExp_of_le (μ := M.P) (f := X) hle hAm.comap_le
  have hbm : Measurable (b e) := (b_strictMono e).monotone.measurable
  have haeq : (fun ω => Er (A ω)) =ᵐ[M.P] fun ω => Er (b e (W ω)) := by
    filter_upwards [ae_action e] with ω hω
    simp only [hA, hW, hω]
  have hsm : StronglyMeasurable[MeasurableSpace.comap W inferInstance]
      (fun ω => Er (b e (W ω))) :=
    ((hEr.continuous.measurable.comp hbm).comp (comap_measurable W)).stronglyMeasurable
  have hint : Integrable (fun ω => Er (b e (W ω))) M.P :=
    (integrable_condExp.congr hbayes.symm).congr haeq
  have h1 : M.P[fun ω => Er (b e (W ω)) | MeasurableSpace.comap W inferInstance]
      = fun ω => Er (b e (W ω)) :=
    condExp_of_stronglyMeasurable M.w_V_meas.comap_le hsm hint
  have h2 := condExp_congr_ae (m := MeasurableSpace.comap W inferInstance)
    (hbayes.symm.trans haeq)
  rw [h1] at h2
  filter_upwards [htower, h2, hreg] with ω a1 a2 a3
  rw [← a2, a1, a3]

/-- The linear function that R(b(t)) must equal. -/
noncomputable def L (M : Model) (t : ℝ) : ℝ :=
  M.mua * M.vabar - M.muy * M.vybar + M.mu * (t - M.wbar)

lemma dense_good : Dense {t | R e (b e t) = L M t} := by
  have h1 := ae_reputation e e.Ea e.Ea_diff M.va M.vabar M.rho e.bayes_a M.regression_a
  have h2 := ae_reputation e e.Ey e.Ey_diff M.vy M.vybar M.chi e.bayes_y M.regression_y
  have h : ∀ᵐ ω ∂M.P, R e (b e (M.w (M.V ω))) = L M (M.w (M.V ω)) := by
    filter_upwards [h1, h2] with ω a1 a2
    unfold R L Model.mu
    rw [a1, a2]
    ring
  have hbm : Measurable (b e) := (b_strictMono e).monotone.measurable
  have hRm : Measurable (R e) := (R_diff e).continuous.measurable
  have hset : MeasurableSet {t | R e (b e t) = L M t} :=
    measurableSet_eq_fun (hRm.comp hbm) (by unfold L; fun_prop)
  have hg : ∀ᵐ t ∂(gaussianReal M.wbar M.s2.toNNReal), R e (b e t) = L M t := by
    rw [← M.map_w]
    exact (ae_map_iff M.w_V_meas.aemeasurable hset).2 h
  have hv : ∀ᵐ t ∂(volume : Measure ℝ), R e (b e t) = L M t :=
    (gaussianReal_absolutelyContinuous' M.wbar (toNNReal_pos.2 M.s2_pos).ne').ae_le hg
  exact Measure.dense_of_ae hv

/-- One side of a point t: along good points the action tends to a limit `l`, which is then
optimal for t, has the on-path reputation, and pins down the sign of R'. -/
lemma side (t l : ℝ) (s : Set ℝ) (F : Filter ℝ) (hF : F = 𝓝[s] t) [F.NeBot]
    (hl : Tendsto (b e) F (𝓝 l))
    (hne : ∀ x ∈ s, x ≠ t ∧ (x - t) * (b e x - l) > 0)
    (hdense : (𝓝[s ∩ {x | R e (b e x) = L M x}] t).NeBot) :
    Opt e t l ∧ R e l = L M t ∧ 0 ≤ M.mu * deriv (R e) l ∧
      (M.mu = 0 → deriv (R e) l = 0) := by
  set G := 𝓝[s ∩ {x | R e (b e x) = L M x}] t with hG
  have hGF : G ≤ F := by
    rw [hF]
    exact nhdsWithin_mono _ inter_subset_left
  have hbG : Tendsto (b e) G (𝓝 l) := hl.mono_left hGF
  have htG : Tendsto (fun x : ℝ => x) G (𝓝 t) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hmem : ∀ᶠ x in G, x ∈ s ∩ {x | R e (b e x) = L M x} := self_mem_nhdsWithin
  have hRc := (R_diff e).continuous
  have hopt : Opt e t l := by
    intro x
    have h1 : Tendsto (fun z => U e z x) G (𝓝 (U e t x)) := by
      unfold U
      exact ((htG.mul_const _).sub_const _).add_const _
    have h2 : Tendsto (fun z => U e z (b e z)) G (𝓝 (U e t l)) := by
      unfold U
      exact ((htG.mul hbG).sub (((hbG.pow 2).const_mul _).div_const _)).add
        ((hRc.tendsto l).comp hbG)
    exact le_of_tendsto_of_tendsto' h1 h2 fun z => opt_b e z x
  have hRl : R e l = L M t := by
    have h1 : Tendsto (fun z => R e (b e z)) G (𝓝 (R e l)) := (hRc.tendsto l).comp hbG
    have h2 : Tendsto (fun z => R e (b e z)) G (𝓝 (L M t)) := by
      have : Tendsto (L M) G (𝓝 (L M t)) := by
        unfold L
        exact ((htG.sub_const _).const_mul _).const_add _
      refine this.congr' ?_
      filter_upwards [hmem] with z hz
      exact hz.2.symm
    exact tendsto_nhds_unique h1 h2
  -- the difference quotient of R along the used actions
  have hbne : Tendsto (b e) G (𝓝[≠] l) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hbG, ?_⟩
    filter_upwards [hmem] with z hz
    intro h
    have := (hne z hz.1).2
    rw [mem_singleton_iff.1 h] at this
    simp at this
  have hslope : Tendsto (fun z => slope (R e) l (b e z)) G (𝓝 (deriv (R e) l)) :=
    ((hasDerivAt_iff_tendsto_slope.1 (R_diff e l).hasDerivAt)).comp hbne
  have hq : ∀ᶠ z in G, slope (R e) l (b e z) = M.mu * ((z - t) / (b e z - l)) := by
    filter_upwards [hmem] with z hz
    have hz2 : R e (b e z) = L M z := hz.2
    rw [slope_def_field, hz2, hRl]
    unfold L
    ring
  have hpos : ∀ᶠ z in G, 0 ≤ (z - t) / (b e z - l) := by
    filter_upwards [hmem] with z hz
    have := (hne z hz.1).2
    rcases mul_pos_iff.1 this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (div_pos h1 h2).le
    · exact (div_pos_of_neg_of_neg h1 h2).le
  refine ⟨hopt, hRl, ?_, ?_⟩
  · refine ge_of_tendsto (hslope.const_mul M.mu) ?_
    filter_upwards [hq, hpos] with z h1 h2
    rw [h1, ← mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) h2
  · intro h0
    refine tendsto_nhds_unique hslope (tendsto_const_nhds.congr' ?_)
    filter_upwards [hq] with z h1
    rw [h1, h0, zero_mul]

/-- There is no jump: b is continuous and R(b t) = L t everywhere. -/
lemma no_gaps (t : ℝ) : ContinuousAt (b e) t ∧ R e (b e t) = L M t := by
  have hmono := (b_strictMono e).monotone
  have hsm := b_strictMono e
  set l := Function.leftLim (b e) t with hl
  set r := Function.rightLim (b e) t with hr
  have hlt : Tendsto (b e) (𝓝[<] t) (𝓝 l) := hmono.tendsto_leftLim t
  have hrt : Tendsto (b e) (𝓝[>] t) (𝓝 r) := hmono.tendsto_rightLim t
  have hD := dense_good e
  have neL : (𝓝[Iio t ∩ {x | R e (b e x) = L M x}] t).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    have h := hD.open_subset_closure_inter (isOpen_Iio (a := t))
    have := closure_mono h
    rw [closure_closure, closure_Iio] at this
    exact this self_mem_Iic
  have neR : (𝓝[Ioi t ∩ {x | R e (b e x) = L M x}] t).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    have h := hD.open_subset_closure_inter (isOpen_Ioi (a := t))
    have := closure_mono h
    rw [closure_closure, closure_Ioi] at this
    exact this self_mem_Ici
  -- b stays strictly on its side of each one-sided limit
  have hbelow : ∀ x < t, b e x < l := by
    intro x hx
    obtain ⟨z, h1, h2⟩ := exists_between hx
    exact (hsm h1).trans_le (hmono.le_leftLim h2)
  have habove : ∀ x, t < x → r < b e x := by
    intro x hx
    obtain ⟨z, h1, h2⟩ := exists_between hx
    exact (hmono.rightLim_le h1).trans_lt (hsm h2)
  have L1 := side e t l (Iio t) (𝓝[<] t) rfl hlt
    (fun x hx => ⟨ne_of_lt hx,
      mul_pos_of_neg_of_neg (sub_neg.2 hx) (sub_neg.2 (hbelow x hx))⟩) neL
  have R1 := side e t r (Ioi t) (𝓝[>] t) rfl hrt
    (fun x hx => ⟨ne_of_gt hx, mul_pos (sub_pos.2 hx) (sub_pos.2 (habove x hx))⟩) neR
  obtain ⟨oL, vL, sL, zL⟩ := L1
  obtain ⟨oR, vR, sR, zR⟩ := R1
  have hlb : l ≤ b e t := hmono.leftLim_le le_rfl
  have hbr : b e t ≤ r := hmono.le_rightLim le_rfl
  have hlr : l = r := by
    by_contra hne
    have hlt' : l < r := lt_of_le_of_ne (hlb.trans hbr) hne
    have h1 := oL r
    have h2 := oR l
    unfold U at h1 h2
    have heq : (r - l) * (t - M.k * (l + r) / 2) = 0 := by
      have hRR : R e l = R e r := by rw [vL, vR]
      linear_combination (le_antisymm h1 h2) + hRR
    have hmid : t = M.k * (l + r) / 2 := by
      rcases mul_eq_zero.1 heq with h | h
      · linarith
      · linarith
    have fL := foc e oL
    have fR := foc e oR
    unfold phi at fL fR
    have hk := mul_pos M.k_pos (sub_pos.2 hlt')
    have dL : deriv (R e) l < 0 := by linear_combination hk / 2 - fL - hmid
    have dR : 0 < deriv (R e) r := by linear_combination hk / 2 + fR + hmid
    by_cases h0 : M.mu = 0
    · exact dR.ne' (zR h0)
    · rcases lt_or_gt_of_ne h0 with hn | hp
      · exact absurd sR (not_le.2 (mul_neg_of_neg_of_pos hn dR))
      · exact absurd sL (not_le.2 (mul_neg_of_pos_of_neg hp dL))
  have h1 : b e t = l := le_antisymm (hbr.trans_eq hlr.symm) hlb
  refine ⟨?_, by rw [h1]; exact vL⟩
  rw [hmono.continuousAt_iff_leftLim_eq_rightLim]
  exact hlr

end Repair

open Repair in
/-- THE REPAIR. In every equilibrium whose marginal net reputation is bounded, every type takes
the action (12) and the reputational returns are rho k and chi k (Proposition 1). -/
theorem repair (M : Model) (e : Equilibrium M)
    (hb : ∃ B, ∀ a, |M.mua * deriv e.Ea a - M.muy * deriv e.Ey a| ≤ B) :
    (∀ v, e.α v = M.formula12 v) ∧
    (∀ a, M.mua * deriv e.Ea a - M.muy * deriv e.Ey a = M.k * M.mu) ∧
    (∀ a, deriv e.Ea a = M.rho * M.k) ∧ (∀ a, deriv e.Ey a = M.chi * M.k) := by
  obtain ⟨B, hB⟩ := hb
  have hk := M.k_pos
  have hdR : ∀ a, deriv (R e) a = M.mua * deriv e.Ea a - M.muy * deriv e.Ey a := by
    intro a
    exact (((e.Ea_diff a).hasDerivAt.const_mul _).sub
      ((e.Ey_diff a).hasDerivAt.const_mul _)).deriv
  have hbd : ∀ a, |deriv (R e) a| ≤ B := fun a => by rw [hdR]; exact hB a
  have hcont : Continuous (b e) := continuous_iff_continuousAt.2 fun t => (no_gaps e t).1
  have hfoc : ∀ t, M.k * b e t - deriv (R e) (b e t) = t := fun t => foc e (opt_b e t)
  have hsurj : Function.Surjective (b e) := by
    refine hcont.surjective ?_ ?_
    · have h : Tendsto (fun t : ℝ => (t + -B) / M.k) atTop atTop :=
        (tendsto_atTop_add_const_right _ _ tendsto_id).atTop_div_const hk
      refine tendsto_atTop_mono (fun t => ?_) h
      rw [div_le_iff₀ hk]
      have := (abs_le.1 (hbd (b e t))).1
      linarith [hfoc t]
    · have h : Tendsto (fun t : ℝ => (t + B) / M.k) atBot atBot :=
        (tendsto_atBot_add_const_right _ _ tendsto_id).atBot_div_const hk
      refine tendsto_atBot_mono (fun t => ?_) h
      rw [le_div_iff₀ hk]
      have := (abs_le.1 (hbd (b e t))).2
      linarith [hfoc t]
  -- the differential equation of p.1674 holds on all of R
  have hode : ∀ a, R e a = L M (M.k * a - deriv (R e) a) := by
    intro a
    obtain ⟨t, rfl⟩ := hsurj a
    rw [hfoc t]
    exact (no_gaps e t).2
  -- its only solution with bounded derivative
  have hR' : ∀ a, deriv (R e) a = M.k * M.mu := by
    by_cases hμ : M.mu = 0
    · intro a
      have : R e = fun _ => M.mua * M.vabar - M.muy * M.vybar := by
        funext x
        rw [hode x]
        unfold L
        rw [hμ]
        ring
      rw [this, hμ]
      simp
    set f : ℝ → ℝ := fun a => R e a - L M (M.k * a) + M.mu * M.k * M.mu with hf
    have hfR : ∀ a, f a = M.mu * (M.k * M.mu - deriv (R e) a) := by
      intro a
      have h := hode a
      simp only [hf]
      unfold L at h ⊢
      linear_combination h
    have hfd : ∀ a, HasDerivAt f (-(f a) / M.mu) a := by
      intro a
      have h1 : HasDerivAt (fun a => L M (M.k * a)) (M.mu * (M.k * 1)) a := by
        unfold L
        exact ((((hasDerivAt_id a).const_mul M.k).sub_const M.wbar).const_mul M.mu).const_add _
      have h2 := ((R_diff e a).hasDerivAt.sub h1).add_const (M.mu * M.k * M.mu)
      refine h2.congr_deriv ?_
      rw [hfR a]
      field_simp
      ring
    set C := f 0 with hC
    have hsol : ∀ a, f a = C * exp (-a / M.mu) := by
      have hd : ∀ a, HasDerivAt (fun a => f a * exp (a / M.mu)) 0 a := by
        intro a
        have h := (hfd a).mul ((hasDerivAt_id a).div_const M.mu).exp
        refine h.congr_deriv ?_
        simp only [id_eq]
        ring
      intro a
      have h := is_const_of_deriv_eq_zero (fun a => (hd a).differentiableAt)
        (fun a => (hd a).deriv) a 0
      simp only [zero_div, exp_zero, mul_one] at h
      rw [hC, ← h, mul_assoc, ← exp_add]
      have : a / M.mu + -a / M.mu = 0 := by ring
      rw [this, exp_zero, mul_one]
    have hC0 : C = 0 := by
      by_contra hne
      set D := |M.mu| * (|M.k * M.mu| + B) with hD
      have hbound : ∀ a, |C| * exp (-a / M.mu) ≤ D := by
        intro a
        rw [← abs_of_pos (exp_pos (-a / M.mu)), ← abs_mul, ← hsol, hfR, abs_mul, hD]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact (abs_sub _ _).trans (add_le_add le_rfl (hbd a))
      have hCpos : 0 < |C| := abs_pos.2 hne
      have h := hbound (-M.mu * (D / |C|))
      have earg : -(-M.mu * (D / |C|)) / M.mu = D / |C| := by field_simp
      rw [earg] at h
      have h2 := mul_le_mul_of_nonneg_left (add_one_le_exp (D / |C|)) hCpos.le
      have e2 : |C| * (D / |C| + 1) = D + |C| := by field_simp
      linarith
    intro a
    have h := hfR a
    rw [hsol a, hC0, zero_mul] at h
    rcases mul_eq_zero.1 h.symm with h' | h'
    · exact absurd h' hμ
    · linarith
  have hphi : ∀ v, M.k * e.α v - M.k * M.mu = M.w v := by
    intro v
    have h := foc e (opt_α e v)
    unfold phi at h
    rwa [hR'] at h
  have hα : ∀ v, e.α v = M.formula12 v := by
    intro v
    have h := hphi v
    have ew : v.1 + v.2 * M.y = M.w v := by unfold Model.w; ring
    unfold Model.formula12
    rw [ew, ← h]
    field_simp
    ring
  refine ⟨hα, fun a => by rw [← hdR]; exact hR' a, ?_⟩
  -- each reputation separately
  have hb' : ∀ t, b e t = t / M.k + M.mu := by
    intro t
    unfold b
    rw [hα]
    unfold Model.formula12
    simp
  have each : ∀ (Er : ℝ → ℝ), Differentiable ℝ Er → ∀ (c β : ℝ),
      (∀ᵐ ω ∂M.P, Er (b e (M.w (M.V ω))) = c + β * (M.w (M.V ω) - M.wbar)) →
      ∀ a, deriv Er a = β * M.k := by
    intro Er hEr c β h a
    have hbm : Continuous (fun t => Er (b e t)) := hEr.continuous.comp hcont
    have hg : ∀ᵐ t ∂(gaussianReal M.wbar M.s2.toNNReal),
        Er (b e t) = c + β * (t - M.wbar) := by
      rw [← M.map_w]
      exact (ae_map_iff M.w_V_meas.aemeasurable
        (measurableSet_eq_fun hbm.measurable (by fun_prop))).2 h
    have hv : (fun t => Er (b e t)) =ᵐ[volume] fun t => c + β * (t - M.wbar) :=
      (gaussianReal_absolutelyContinuous' M.wbar (toNNReal_pos.2 M.s2_pos).ne').ae_le hg
    have heq := hbm.ae_eq_iff_eq volume (by fun_prop) |>.1 hv
    have hE : Er = fun a => c + β * (M.k * (a - M.mu) - M.wbar) := by
      funext x
      have h1 := congrFun heq (M.k * (x - M.mu))
      have h2 : b e (M.k * (x - M.mu)) = x := by
        rw [hb']
        field_simp
        ring
      simpa [h2] using h1
    rw [hE]
    have hd : HasDerivAt (fun a => c + β * (M.k * (a - M.mu) - M.wbar)) (β * (M.k * 1)) a :=
      ((((hasDerivAt_id a).sub_const M.mu).const_mul M.k).sub_const M.wbar |>.const_mul β).const_add c
    rw [hd.deriv, mul_one]
  exact ⟨each e.Ea e.Ea_diff M.vabar M.rho
      (ae_reputation e e.Ea e.Ea_diff M.va M.vabar M.rho e.bayes_a M.regression_a),
    each e.Ey e.Ey_diff M.vybar M.chi
      (ae_reputation e e.Ey e.Ey_diff M.vy M.vybar M.chi e.bayes_y M.regression_y)⟩

/-- The same under linear reputation (the class of Proposition 4, p.1664). -/
theorem repair_linear (M : Model) (e : Equilibrium M) (p q r s : ℝ)
    (hA : ∀ a, e.Ea a = p + q * a) (hY : ∀ a, e.Ey a = r + s * a) :
    ∀ v, e.α v = M.formula12 v := by
  refine (repair M e ⟨|M.mua * q - M.muy * s|, fun a => ?_⟩).1
  have h1 : deriv e.Ea a = q := by
    rw [funext hA]
    simp
  have h2 : deriv e.Ey a = s := by
    rw [funext hY]
    simp
  rw [h1, h2]

/-- Existence and uniqueness in the bounded class: the statement that Proposition 1 becomes. -/
theorem proposition1_repaired (M : Model) :
    (∃ e : Equilibrium M,
      (∃ B, ∀ a, |M.mua * deriv e.Ea a - M.muy * deriv e.Ey a| ≤ B) ∧
      ∀ v, e.α v = M.formula12 v) ∧
    ∀ e : Equilibrium M,
      (∃ B, ∀ a, |M.mua * deriv e.Ea a - M.muy * deriv e.Ey a| ≤ B) →
      ∀ v, e.α v = M.formula12 v := by
  refine ⟨⟨M.eqm 0 M.good_zero, ⟨|M.mu * M.k|, fun a => ?_⟩, M.eqm_zero⟩,
    fun e h => (repair M e h).1⟩
  have hpsi : HasDerivAt (M.psi 0) M.k a := by
    have h : M.psi 0 = fun a => M.k * (a - M.mu) := by
      funext x
      simp [Model.psi]
    rw [h]
    simpa using ((hasDerivAt_id a).sub_const M.mu).const_mul M.k
  have h1 : deriv (M.repA 0) a = M.rho * M.k :=
    ((hpsi.sub_const M.wbar).const_mul M.rho |>.const_add M.vabar).deriv
  have h2 : deriv (M.repY 0) a = M.chi * M.k :=
    ((hpsi.sub_const M.wbar).const_mul M.chi |>.const_add M.vybar).deriv
  change |M.mua * deriv (M.repA 0) a - M.muy * deriv (M.repY 0) a| ≤ _
  rw [h1, h2]
  apply le_of_eq
  unfold Model.mu
  congr 1
  ring

end BT1

#print axioms BT1.proposition1_false
#print axioms BT1.example_continuum
#print axioms BT1.continuum
#print axioms BT1.formula12_is_equilibrium
#print axioms BT1.wrong_sign_unbounded
#print axioms BT1.wrong_sign_no_equilibrium
#print axioms BT1.repair
#print axioms BT1.repair_linear
#print axioms BT1.proposition1_repaired
