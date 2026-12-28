import Mathlib

/-! Theoretical Economics 20 (2025), 353-425, Theorem A.30 (p. 409): formalised statement and counterexample. -/

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace F10

/- p.356 (1) and p.384 (47): "Q_τ[W|Z=z] ≡ inf{w ∈ R : Pr[W ≤ w|Z=z] ≥ τ}", applied to the
random variable g(W) with W distributed as μ = K(z,·). -/
noncomputable def Q (τ : ℝ) (μ : Measure ℝ) (g : ℝ → ℝ) : ℝ :=
  sInf {α | ENNReal.ofReal τ ≤ μ {w | g w ≤ α}}

/- p.407, A.8.3: "Q*_τ[X] = sup{α ∈ R : Pr[X ≤ α] ≤ τ}". -/
noncomputable def Qstar (τ : ℝ) (μ : Measure ℝ) : ℝ :=
  sSup {α | μ (Iic α) ≤ ENNReal.ofReal τ}

/- The primitives: discount factor, quantile, CRRA parameter, the bound z̃, the shock space Z ⊂ R
and the Markov kernel K (a law on R concentrated on Z). -/
structure Model where
  β : ℝ
  τ : ℝ
  γ : ℝ
  zt : ℝ
  Z : Set ℝ
  K : ℝ → Measure ℝ

/- Assumption 1 (p.365), Assumption 5 (p.369) and Assumption 10 (p.375) with the modifications of
Theorem A.30 (p.409): X = R++, Z ⊂ R++, γ > 1, 0 < Q*_{1-τ}[w|z] ≤ z̃, β z̃^{1-γ} < 1. -/
structure Assumptions (M : Model) : Prop where
  beta : 0 < M.β ∧ M.β < 1
  tau : 0 < M.τ ∧ M.τ < 1
  gamma : 1 < M.γ
  -- Z ⊂ R++, a closed interval (Assumption 10(iii))
  Z_pos : M.Z ⊆ Ioi 0
  Z_closed : IsClosed M.Z
  Z_interval : M.Z.OrdConnected
  -- Assumption 1: Z connected or finite; K a Markov kernel on Z
  Z_connected : IsConnected M.Z ∨ M.Z.Finite
  prob : ∀ z ∈ M.Z, IsProbabilityMeasure (M.K z)
  concentrated : ∀ z ∈ M.Z, M.K z M.Zᶜ = 0
  measurable : Measurable fun z : M.Z => M.K z
  -- Assumption 1(i)
  tight : ∀ z ∈ M.Z, ∀ η : ℝ, 0 < η → η < 1 →
    ∃ C ⊆ M.Z, IsCompact C ∧ ENNReal.ofReal (1 - η) < M.K z C
  -- Assumption 1(ii)
  continuity : ∀ A ⊆ M.Z, IsCompact A → ContinuousOn (fun z => M.K z A) M.Z
  -- Assumption 1(iii)
  full_support : ∀ U : Set ℝ, IsOpen U → (M.Z ∩ U).Nonempty → ∀ z ∈ M.Z, 0 < M.K z (M.Z ∩ U)
  -- Assumption 5
  stoch_mono : ∀ h : ℝ → ℝ, MonotoneOn h M.Z → ∀ z ∈ M.Z, ∀ z' ∈ M.Z, z ≤ z' →
    ∫ w, h w ∂M.K z ≤ ∫ w, h w ∂M.K z'
  -- Assumption 10(vi), (vii) as modified
  zt_pos : 0 < M.zt
  qstar_bounds : ∀ z ∈ M.Z, 0 < Qstar (1 - M.τ) (M.K z) ∧ Qstar (1 - M.τ) (M.K z) ≤ M.zt
  discount : M.β * M.zt ^ (1 - M.γ) < 1

/- p.409 (108): r*_{τ,0} = 1, r*_{τ,s}(z) = r*_{τ,s-1}(Q*_{1-τ}[w|z]) · Q*_{1-τ}[w|z]. -/
noncomputable def r (M : Model) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | s + 1, z => r M s (Qstar (1 - M.τ) (M.K z)) * Qstar (1 - M.τ) (M.K z)

/- p.409 (109): R*(z) = Σ_{s≥1} β^{s/γ} r*_{τ,s}(z)^{(1-γ)/γ}. Index `s` here is s-1 there. -/
noncomputable def term (M : Model) (z : ℝ) (s : ℕ) : ℝ :=
  M.β ^ (((s + 1 : ℕ) : ℝ) / M.γ) * r M (s + 1) z ^ ((1 - M.γ) / M.γ)
noncomputable def Rstar (M : Model) (z : ℝ) : ℝ := ∑' s, term M z s
noncomputable def Sstar (M : Model) (z : ℝ) : ℝ := Rstar M z / (1 + Rstar M z)

/- p.409 (110). -/
noncomputable def vbar (M : Model) (x z : ℝ) : ℝ :=
  1 / (1 - M.γ) * (x * z) ^ (1 - M.γ) * (1 + Rstar M z) ^ M.γ

/- (25) p.374: U(c) = c^{1-γ}/(1-γ). -/
noncomputable def U (M : Model) (c : ℝ) : ℝ := c ^ (1 - M.γ) / (1 - M.γ)

/- (21) p.373: the objective U(c) + β Q_τ[v(x', w) | z], with (c, x') ∈ Γ(x,z) =
{(c,x') ∈ X² : c + x' ≤ xz}, X = R++. -/
noncomputable def objective (M : Model) (v : ℝ → ℝ → ℝ) (z c x' : ℝ) : ℝ :=
  U M c + M.β * Q M.τ (M.K z) (fun w => v x' w)

def values (M : Model) (v : ℝ → ℝ → ℝ) (x z : ℝ) : Set ℝ :=
  {a | ∃ c x', 0 < c ∧ 0 < x' ∧ c + x' ≤ x * z ∧ a = objective M v z c x'}

/- p.409, Theorem A.30: "v̄ is a fixed point of the transformation M defined in (21)", that is
v̄(x,z) = max over Γ(x,z). We require only that v̄(x,z) is the supremum (weaker), and assume the
series converges (weaker), so that refuting this is stronger. -/
def TheoremA30 : Prop :=
  ∀ M : Model, Assumptions M → (∀ z ∈ M.Z, Summable (term M z)) →
    ∀ x : ℝ, 0 < x → ∀ z ∈ M.Z, IsLUB (values M (vbar M) x z) (vbar M x z)

/-! ## Uniform shocks, i.i.d. -/

noncomputable def unif (a b : ℝ) : Measure ℝ := volume[|Icc a b]

lemma unif_prob {a b : ℝ} (hab : a < b) : IsProbabilityMeasure (unif a b) :=
  cond_isProbabilityMeasure_of_finite (by simp [hab]) (by simp)

lemma unif_apply (a b : ℝ) (s : Set ℝ) :
    unif a b s = (ENNReal.ofReal (b - a))⁻¹ * volume (Icc a b ∩ s) := by
  rw [unif, cond_apply measurableSet_Icc, Real.volume_Icc]

lemma ofReal_ratio {a b : ℝ} (hab : a < b) (x : ℝ) :
    (ENNReal.ofReal (b - a))⁻¹ * ENNReal.ofReal x = ENNReal.ofReal (x / (b - a)) := by
  rw [ENNReal.ofReal_div_of_pos (by linarith), ENNReal.div_eq_inv_mul]

lemma unif_Iic {a b t : ℝ} (hab : a < b) (htb : t ≤ b) :
    unif a b (Iic t) = ENNReal.ofReal ((t - a) / (b - a)) := by
  have : Icc a b ∩ Iic t = Icc a t := by
    ext w
    simp only [mem_inter_iff, mem_Icc, mem_Iic]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans htb⟩, h.2⟩⟩
  rw [unif_apply, this, Real.volume_Icc, ofReal_ratio hab]

lemma Qstar_unif {a b τ q : ℝ} (hab : a < b) (h0 : 0 < τ) (h1 : τ < 1)
    (hq : q = a + τ * (b - a)) : Qstar τ (unif a b) = q := by
  have hqa : a < q := by rw [hq]; nlinarith
  have hqb : q < b := by rw [hq]; nlinarith
  have hτ : (q - a) / (b - a) = τ := by
    rw [hq, div_eq_iff (by linarith : b - a ≠ 0)]; ring
  refine IsGreatest.csSup_eq ⟨?_, fun α hα => ?_⟩
  · show unif a b (Iic q) ≤ ENNReal.ofReal τ
    rw [unif_Iic hab hqb.le, hτ]
  · by_contra h
    have hlt : q < min α b := lt_min (not_le.1 h) hqb
    have h2 : unif a b (Iic (min α b)) ≤ ENNReal.ofReal τ :=
      (measure_mono (Iic_subset_Iic.2 (min_le_left _ _))).trans hα
    rw [unif_Iic hab (min_le_right _ _), ENNReal.ofReal_le_ofReal_iff h0.le, ← hτ,
      div_le_div_iff_of_pos_right (by linarith)] at h2
    linarith

/-- The τ-quantile of `-k/W` for W uniform on [a,b], a > 0. -/
lemma Q_unif {a b τ q k : ℝ} (ha : 0 < a) (hab : a < b) (h0 : 0 < τ) (h1 : τ < 1) (hk : 0 < k)
    (hq : q = a + τ * (b - a)) (g : ℝ → ℝ) (hg : ∀ w ∈ Icc a b, g w = -k / w) :
    Q τ (unif a b) g = -k / q := by
  have hqa : a < q := by rw [hq]; nlinarith
  have hqb : q < b := by rw [hq]; nlinarith
  have hq0 : 0 < q := ha.trans hqa
  have hτ : (q - a) / (b - a) = τ := by
    rw [hq, div_eq_iff (by linarith : b - a ≠ 0)]; ring
  refine IsLeast.csInf_eq ⟨?_, fun α hα => ?_⟩
  · show ENNReal.ofReal τ ≤ unif a b {w | g w ≤ -k / q}
    have hsub : Icc a b ∩ Iic q ⊆ Icc a b ∩ {w | g w ≤ -k / q} := by
      rintro w ⟨hw, hwq⟩
      refine ⟨hw, ?_⟩
      show g w ≤ -k / q
      rw [hg w hw, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hk.le (ha.trans_le hw.1) hwq
    calc ENNReal.ofReal τ = unif a b (Iic q) := by rw [unif_Iic hab hqb.le, hτ]
      _ ≤ _ := by
        rw [unif_apply, unif_apply]
        gcongr
  · by_contra h
    have hlt : α < -k / q := not_le.1 h
    have hα0 : α < 0 := hlt.trans (div_neg_of_neg_of_pos (by linarith) hq0)
    set w0 := k / (-α) with hw0
    have hw0q : w0 < q := by
      rw [neg_div] at hlt
      rw [hw0, div_lt_iff₀ (by linarith)]
      have : k / q < -α := by linarith
      rw [div_lt_iff₀ hq0] at this
      linarith
    have hsub : Icc a b ∩ {w | g w ≤ α} ⊆ Icc a b ∩ Iic (max a w0) := by
      rintro w ⟨hw, hwα⟩
      refine ⟨hw, show w ≤ max a w0 from le_max_of_le_right ?_⟩
      have hw' : 0 < w := ha.trans_le hw.1
      change g w ≤ α at hwα
      rw [hg w hw, div_le_iff₀ hw'] at hwα
      rw [hw0, le_div_iff₀ (by linarith)]
      linarith
    have hmax : max a w0 < q := max_lt hqa hw0q
    have h2 : ENNReal.ofReal τ ≤ unif a b (Iic (max a w0)) := by
      refine le_trans hα ?_
      rw [unif_apply, unif_apply]
      gcongr
    rw [unif_Iic hab (hmax.le.trans hqb.le),
      ENNReal.ofReal_le_ofReal_iff (div_nonneg (sub_nonneg.2 (le_max_left _ _)) (by linarith)),
      ← hτ, div_le_div_iff_of_pos_right (by linarith)] at h2
    linarith

noncomputable def iid (β τ γ zt a b : ℝ) : Model :=
  { β := β, τ := τ, γ := γ, zt := zt, Z := Icc a b, K := fun _ => unif a b }

/-- All assumptions of Theorem A.30 for i.i.d. uniform shocks on [a,b]. -/
lemma iid_assumptions (β τ γ zt a b q : ℝ) (hβ : 0 < β ∧ β < 1) (hτ : 0 < τ ∧ τ < 1)
    (hγ : 1 < γ) (ha : 0 < a) (hab : a < b) (hq : q = a + (1 - τ) * (b - a))
    (hzt : q ≤ zt) (hdisc : β * zt ^ (1 - γ) < 1) : Assumptions (iid β τ γ zt a b) := by
  have hP := unif_prob hab
  have hQ : Qstar (1 - τ) (unif a b) = q :=
    Qstar_unif hab (by linarith [hτ.2]) (by linarith [hτ.1]) hq
  have hq0 : 0 < q := by
    have : 0 ≤ (1 - τ) * (b - a) := mul_nonneg (by linarith [hτ.2]) (by linarith)
    linarith
  have := hP
  have hZ : unif a b (Icc a b) = 1 := by
    rw [unif_apply, inter_self, Real.volume_Icc]
    exact ENNReal.inv_mul_cancel (by simp [hab]) (by simp)
  exact
  { beta := hβ
    tau := hτ
    gamma := hγ
    Z_pos := fun w hw => ha.trans_le hw.1
    Z_closed := isClosed_Icc
    Z_interval := ordConnected_Icc
    Z_connected := Or.inl (isConnected_Icc hab.le)
    prob := fun _ _ => hP
    concentrated := fun _ _ => by
      show unif a b (Icc a b)ᶜ = 0
      exact (prob_compl_eq_zero_iff measurableSet_Icc).2 hZ
    measurable := measurable_const
    tight := fun _ _ η hη _ => ⟨Icc a b, Subset.rfl, isCompact_Icc, by
      show ENNReal.ofReal (1 - η) < unif a b (Icc a b)
      rw [hZ, ENNReal.ofReal_lt_one]; linarith⟩
    continuity := fun _ _ _ => continuousOn_const
    full_support := by
      rintro W hW ⟨w, hwZ, hwW⟩ _ _
      show 0 < unif a b (Icc a b ∩ W)
      have hpos : 0 < volume (Ioo a b ∩ W) := by
        refine (isOpen_Ioo.inter hW).measure_pos volume ?_
        have hwc : w ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact hwZ
        rw [inter_comm]
        exact mem_closure_iff.1 hwc W hW hwW
      have hpos' : 0 < volume (Icc a b ∩ (Icc a b ∩ W)) :=
        hpos.trans_le (measure_mono fun y hy =>
          ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.1, hy.2⟩)
      rw [unif_apply]
      exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) hpos'.ne'
    stoch_mono := fun _ _ _ _ _ _ _ => le_rfl
    zt_pos := hq0.trans_le hzt
    qstar_bounds := fun _ _ => by
      show 0 < Qstar (1 - τ) (unif a b) ∧ Qstar (1 - τ) (unif a b) ≤ zt
      rw [hQ]; exact ⟨hq0, hzt⟩
    discount := hdisc }

lemma r_const (M : Model) (q : ℝ) (h : ∀ z, Qstar (1 - M.τ) (M.K z) = q) :
    ∀ s z, r M s z = q ^ s := by
  intro s
  induction s with
  | zero => intro z; simp [r]
  | succ s ih => intro z; rw [r, h, ih, pow_succ]

/-! ### Main example: γ = 2, β = 1/2, τ = 1/4, w ~ U[1/3, 23/9], z̃ = 2 -/

noncomputable def ex : Model := iid (1/2) (1/4) 2 2 (1/3) (23/9)

lemma ex_assumptions : Assumptions ex := by
  refine iid_assumptions _ _ _ _ _ _ 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl ?_
  rw [show (1:ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]; norm_num

lemma ex_Qstar (z : ℝ) : Qstar (1 - ex.τ) (ex.K z) = 2 :=
  Qstar_unif (by norm_num) (by norm_num [ex, iid]) (by norm_num [ex, iid]) (by norm_num [ex, iid])

lemma ex_term (z : ℝ) (s : ℕ) : term ex z s = (1/2) ^ (s + 1) := by
  unfold term
  rw [r_const ex 2 ex_Qstar]
  have hβ : ex.β = 1/2 := rfl
  have hγ : ex.γ = 2 := rfl
  rw [hβ, hγ, ← Real.rpow_natCast (2:ℝ) (s+1), ← Real.rpow_mul (by norm_num),
    show (((s+1 : ℕ)) : ℝ) * ((1 - 2) / 2) = -(((s+1 : ℕ) : ℝ) / 2) by ring,
    Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), ← one_div,
    ← Real.rpow_add (by norm_num), add_halves, Real.rpow_natCast]

lemma ex_hasSum (z : ℝ) : HasSum (term ex z) 1 := by
  have h := (hasSum_geometric_two.mul_left (1/2 : ℝ))
  rw [show (1/2 : ℝ) * 2 = 1 by norm_num] at h
  refine h.congr_fun fun s => ?_
  rw [ex_term, pow_succ']

lemma ex_Rstar (z : ℝ) : Rstar ex z = 1 := (ex_hasSum z).tsum_eq

lemma ex_vbar (x z : ℝ) : vbar ex x z = -4 / (x * z) := by
  unfold vbar
  have hγ : ex.γ = 2 := rfl
  rw [ex_Rstar, hγ, show (1:ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_two]
  ring

/-- The continuation term uses Q_{1/4}[w] = 8/9, not Q*_{3/4}[w] = 2. -/
lemma ex_Q (z x' : ℝ) (hx : 0 < x') :
    Q ex.τ (ex.K z) (fun w => vbar ex x' w) = -(9 / (2 * x')) := by
  have h : Q (1/4) (unif (1/3) (23/9)) (fun w => vbar ex x' w) = -(4 / x') / (8/9) := by
    refine Q_unif (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity)
      (by norm_num) _ fun w _ => ?_
    rw [ex_vbar]; ring
  have e : -(4 / x') / (8/9) = -(9 / (2 * x')) := by ring
  rw [e] at h; exact h

lemma ex_objective (z c x' : ℝ) (hx : 0 < x') :
    objective ex (vbar ex) z c x' = -(1 / c + 9 / (4 * x')) := by
  unfold objective U
  have hγ : ex.γ = 2 := rfl
  have hβ : ex.β = 1/2 := rfl
  rw [ex_Q z x' hx, hγ, hβ, show (1:ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
  ring

/-- At x = z = 1 every feasible choice gives at most -25/4. -/
lemma ex_upper : (-25/4 : ℝ) ∈ upperBounds (values ex (vbar ex) 1 1) := by
  rintro a ⟨c, x', hc, hx, hsum, rfl⟩
  rw [ex_objective 1 c x' hx]
  have key : 25/4 ≤ 1 / c + 9 / (4 * x') := by
    rw [div_add_div _ _ hc.ne' (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (3 * c - 2 * x'), mul_pos hc hx]
  linarith

/-- The maximum is attained at c = 2/5, x' = 3/5. -/
lemma ex_max : IsGreatest (values ex (vbar ex) 1 1) (-25/4) :=
  ⟨⟨2/5, 3/5, by norm_num, by norm_num, by norm_num,
    by rw [ex_objective _ _ _ (by norm_num)]; norm_num⟩, ex_upper⟩

theorem ex_not_fixed_point : ¬ IsLUB (values ex (vbar ex) 1 1) (vbar ex 1 1) := by
  intro h
  have := h.2 ex_upper
  rw [ex_vbar] at this
  norm_num at this

theorem theoremA30_false : ¬ TheoremA30 := fun h =>
  ex_not_fixed_point (h ex ex_assumptions (fun z _ => (ex_hasSum z).summable) 1 (by norm_num) 1
    (show (1:ℝ) ∈ Icc (1/3) (23/9) by constructor <;> norm_num))

/-- The policy (111), x' = S*(z)·xz, is not optimal either. -/
theorem ex_policy_not_optimal :
    objective ex (vbar ex) 1 ((1 - Sstar ex 1) * (1 * 1)) (Sstar ex 1 * (1 * 1)) <
      objective ex (vbar ex) 1 (2/5) (3/5) := by
  have hS : Sstar ex 1 = 1/2 := by unfold Sstar; rw [ex_Rstar]; norm_num
  rw [hS, ex_objective _ _ _ (by norm_num), ex_objective _ _ _ (by norm_num)]
  norm_num

/-! ### Second example: the series defining R* need not converge -/

noncomputable def ex2 : Model := iid (1/2) (1/2) 2 10 (1/8) (3/8)

lemma ex2_assumptions : Assumptions ex2 := by
  refine iid_assumptions _ _ _ _ _ _ (1/4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  rw [show (1:ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]; norm_num

lemma ex2_Qstar (z : ℝ) : Qstar (1 - ex2.τ) (ex2.K z) = 1/4 :=
  Qstar_unif (by norm_num) (by norm_num [ex2, iid]) (by norm_num [ex2, iid])
    (by norm_num [ex2, iid])

lemma ex2_term_ge (z : ℝ) (s : ℕ) : 1 ≤ term ex2 z s := by
  unfold term
  rw [r_const ex2 (1/4) ex2_Qstar]
  have hβ : ex2.β = 1/2 := rfl
  have hγ : ex2.γ = 2 := rfl
  have e : ((1/4 : ℝ) ^ (s+1)) ^ (((1:ℝ) - 2) / 2) = (2:ℝ) ^ (((s+1 : ℕ)) : ℝ) := by
    rw [← Real.rpow_natCast (1/4 : ℝ) (s+1), ← Real.rpow_mul (by norm_num),
      show (((s+1 : ℕ)) : ℝ) * ((1 - 2) / 2) = -((1/2) * ((s+1 : ℕ) : ℝ)) by ring,
      Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num),
      Real.rpow_mul (by norm_num),
      show ((1/4 : ℝ)⁻¹) ^ (1/2 : ℝ) = 2 by
        rw [show (1/4 : ℝ)⁻¹ = 2 ^ (2:ℝ) by rw [Real.rpow_two]; norm_num,
          ← Real.rpow_mul (by norm_num)]
        norm_num]
  rw [hβ, hγ, e]
  have h1 : (1/2 : ℝ) ^ (((s+1 : ℕ) : ℝ) / 2) = (2:ℝ) ^ (-(((s+1 : ℕ) : ℝ) / 2)) := by
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
  rw [h1, ← Real.rpow_add (by norm_num)]
  refine Real.one_le_rpow (by norm_num) ?_
  have : (0:ℝ) ≤ ((s+1 : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

theorem ex2_not_summable (z : ℝ) : ¬ Summable (term ex2 z) := by
  intro h
  have := ge_of_tendsto' h.tendsto_atTop_zero (ex2_term_ge z)
  norm_num at this

end F10

end

#print axioms F10.theoremA30_false
#print axioms F10.ex_not_fixed_point
#print axioms F10.ex_policy_not_optimal
#print axioms F10.ex2_not_summable
