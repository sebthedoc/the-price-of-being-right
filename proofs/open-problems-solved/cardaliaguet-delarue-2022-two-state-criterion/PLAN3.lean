/- PLAN3.lean: what section 5.8 needs from Lemma 8, without BV theory: along any Lipschitz curve sigma the
dissipation integral is at least the integral of Phi sigma J^3/12 dt, J the jump of z across the curve. -/
import PLAN2

set_option linter.all false
set_option maxHeartbeats 1000000

namespace PLAN

open Set Real Filter MeasureTheory Convolution ContinuousLinearMap
open scoped Topology NNReal

variable {g : ℝ → ℝ}

/-- the dissipation integrand: z^2/2 dt Phi + x z^3/3 dx Phi - z^3/6 Phi -/
noncomputable def dint (g : ℝ → ℝ) (Φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (zval g q.1 q.2)^2/2 * fderiv ℝ Φ q (1,0) + q.2 * (zval g q.1 q.2)^3/3 * fderiv ℝ Φ q (0,1)
    - (zval g q.1 q.2)^3/6 * Φ q
noncomputable def Diss (g : ℝ → ℝ) (Φ : ℝ × ℝ → ℝ) : ℝ := ∫ q, dint g Φ q

/-- the jump of z across the curve -/
noncomputable def jump (g : ℝ → ℝ) (σ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Pv g t (ymin g t (σ t)) - Pv g t (ymax g t (σ t))

/-- test functions: Lipschitz, zero outside [t1,t2] x [c,1-c] -/
structure Test (Φ : ℝ × ℝ → ℝ) (L : ℝ≥0) (t1 t2 c : ℝ) : Prop where
  lip : LipschitzWith L Φ
  out : ∀ q, q ∉ Icc t1 t2 ×ˢ Icc c (1 - c) → Φ q = 0
  t1pos : 0 < t1
  t12 : t1 ≤ t2
  cpos : 0 < c
  chalf : c ≤ 1/2

namespace Test
variable {Φ : ℝ × ℝ → ℝ} {L : ℝ≥0} {t1 t2 c : ℝ} (T : Test Φ L t1 t2 c)
include T

lemma isC : IsCompact (Icc t1 t2 ×ˢ Icc c (1 - c)) := isCompact_Icc.prod isCompact_Icc

lemma comp : HasCompactSupport Φ := HasCompactSupport.intro T.isC T.out

lemma dzero {q : ℝ × ℝ} (h : q ∉ Icc t1 t2 ×ˢ Icc c (1 - c)) : fderiv ℝ Φ q = 0 := by
  have o : IsOpen (Icc t1 t2 ×ˢ Icc c (1 - c))ᶜ := (isClosed_Icc.prod isClosed_Icc).isOpen_compl
  have e : Φ =ᶠ[𝓝 q] fun _ => (0:ℝ) := by
    filter_upwards [o.mem_nhds h] with p hp using T.out p hp
  rw [e.fderiv_eq]; exact fderiv_const_apply 0

lemma bd : ∃ M, 0 ≤ M ∧ ∀ q, |Φ q| ≤ M := by
  obtain ⟨M, hM⟩ := T.lip.continuous.bounded_above_of_compact_support T.comp
  exact ⟨M, (norm_nonneg _).trans (hM 0), fun q => hM q⟩

lemma dbd (q v : ℝ × ℝ) : |fderiv ℝ Φ q v| ≤ L * ‖v‖ := by
  have := (fderiv ℝ Φ q).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ T.lip) v
  rwa [Real.norm_eq_abs] at this

lemma dbd1 (q : ℝ × ℝ) : |fderiv ℝ Φ q (1,0)| ≤ L := by
  have := T.dbd q (1,0); simpa [Prod.norm_def] using this
lemma dbd2 (q : ℝ × ℝ) : |fderiv ℝ Φ q (0,1)| ≤ L := by
  have := T.dbd q (0,1); simpa [Prod.norm_def] using this

end Test

/-- a bounded measurable function vanishing outside a compact set is integrable -/
lemma int_of {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α]
    {μ : Measure α} [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} {K : Set α} (Kc : IsCompact K)
    (m : AEStronglyMeasurable f μ) (B : ℝ) (b : ∀ x, |f x| ≤ B) (z : ∀ x ∉ K, f x = 0) : Integrable f μ := by
  refine (integrableOn_iff_integrable_of_support_subset (s := K) fun x hx => ?_).1 ?_
  · by_contra h; exact hx (z x h)
  exact IntegrableOn.of_bound Kc.measure_lt_top m.restrict B (ae_of_all _ fun x => b x)

section cost
variable (C : Cost g)
include C

omit C in
lemma Zm (C : Cost g) : Measurable fun q : ℝ × ℝ => zval g q.1 q.2 := zval_meas C

lemma Z_nn (t x : ℝ) : 0 ≤ zval g t x := by
  by_cases h : 0 < t
  · exact (zval_pos C h).le
  · unfold zval; rw [if_neg h]

lemma Z_le (t x : ℝ) : zval g t x ≤ g 0 := (le_abs_self _).trans (zval_bd C t x)

lemma Z_abs (t x : ℝ) : |zval g t x| = zval g t x := abs_of_nonneg (Z_nn C t x)

/-- z is nonincreasing in x, on the whole line -/
lemma Z_anti {t : ℝ} (t0 : 0 < t) : Antitone (zval g t) := by
  intro a b ab
  have mono : sx a ≤ sx b := sqrt_le_sqrt (max_le_max le_rfl (min_le_min ab le_rfl))
  have r : rmin g t (sx a) ≤ rmin g t (sx b) := by
    rcases eq_or_lt_of_le mono with e | lt
    · rw [e]
    exact (mn_order C t0 (sx_mem a).1 lt (sx_mem b).2 (rmin_mn C t0 _) (rmin_mn C t0 _)).le
  have r0 := (rmin_mn C t0 (sx a)).1.1
  unfold zval Pv
  rw [if_pos t0, if_pos t0]
  have h := gc_anti C (pow_le_pow_left₀ r0 r 2)
  have p := gc_pos C ((rmin g t (sx a))^2)
  have q := gc_pos C ((rmin g t (sx b))^2)
  have p' := mul_pos t0 p
  have q' := mul_pos t0 q
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

variable {Φ : ℝ × ℝ → ℝ} {L : ℝ≥0} {t1 t2 c : ℝ}

lemma dint_meas (T : Test Φ L t1 t2 c) : Measurable (dint g Φ) := by
  have z := Zm C
  have d1 := measurable_fderiv_apply_const ℝ Φ (1,0)
  have d2 := measurable_fderiv_apply_const ℝ Φ (0,1)
  have p := T.lip.continuous.measurable
  unfold dint
  exact ((((z.pow_const 2).div_const 2).mul d1).add (((measurable_snd.mul (z.pow_const 3)).div_const 3).mul d2)).sub
    (((z.pow_const 3).div_const 6).mul p)

lemma dint_out (T : Test Φ L t1 t2 c) {q : ℝ × ℝ} (h : q ∉ Icc t1 t2 ×ˢ Icc c (1 - c)) : dint g Φ q = 0 := by
  unfold dint; rw [T.dzero h, T.out q h]; simp

lemma dint_int (T : Test Φ L t1 t2 c) : Integrable (dint g Φ) := by
  obtain ⟨M, M0, hM⟩ := T.bd
  have v0 := v_pos C
  refine int_of T.isC (dint_meas C T).aestronglyMeasurable
    ((g 0)^2/2 * L + (g 0)^3/3 * L + (g 0)^3/6 * M) (fun q => ?_) fun q h => dint_out C T h
  by_cases h : q ∈ Icc t1 t2 ×ˢ Icc c (1 - c)
  swap
  · rw [dint_out C T h, abs_zero]
    have := L.coe_nonneg
    positivity
  have z0 := Z_nn C q.1 q.2
  have z1 := Z_le C q.1 q.2
  have q0 : 0 ≤ q.2 := T.cpos.le.trans h.2.1
  have q1 : q.2 ≤ 1 := h.2.2.trans (by linarith [T.cpos])
  unfold dint
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (zval g q.1 q.2)^2/2)]
    exact mul_le_mul (by gcongr) (T.dbd1 q) (abs_nonneg _) (by positivity)
  · rw [abs_mul, abs_of_nonneg (by have := mul_nonneg q0 (pow_nonneg z0 3); linarith :
      (0:ℝ) ≤ q.2 * (zval g q.1 q.2)^3/3)]
    refine mul_le_mul ?_ (T.dbd2 q) (abs_nonneg _) (by positivity)
    have h1 : (zval g q.1 q.2)^3 ≤ (g 0)^3 := pow_le_pow_left₀ z0 z1 3
    have h2 := mul_le_mul q1 h1 (pow_nonneg z0 3) zero_le_one
    linarith
  · rw [abs_mul, abs_of_nonneg (by have := pow_nonneg z0 3; linarith : (0:ℝ) ≤ (zval g q.1 q.2)^3/6)]
    exact mul_le_mul (by gcongr) (hM q) (abs_nonneg _) (by positivity)

omit C in
/-- integration by parts of a C^1 function against a Lipschitz function of compact support -/
lemma ibp {h Φ : ℝ × ℝ → ℝ} {L : ℝ≥0} (hh : ContDiff ℝ 1 h) (lip : LipschitzWith L Φ) {K : Set (ℝ × ℝ)}
    (Kc : IsCompact K) (out : ∀ q ∉ K, Φ q = 0) (dout : ∀ q ∉ K, fderiv ℝ Φ q = 0) (v : ℝ × ℝ) :
    ∫ q, h q * fderiv ℝ Φ q v = -∫ q, Φ q * fderiv ℝ h q v := by
  obtain ⟨R, R0, hR⟩ := Kc.isBounded.subset_ball_lt 0 (0 : ℝ × ℝ)
  let η : ContDiffBump (0 : ℝ × ℝ) := ⟨R+1, R+2, by linarith, by linarith⟩
  set k : ℝ × ℝ → ℝ := fun q => η q * h q with hk
  have kc : ContDiff ℝ 1 k := η.contDiff.mul hh
  have kcomp : HasCompactSupport k := η.hasCompactSupport.mul_right
  obtain ⟨Ck, klip⟩ := kc.lipschitzWith_of_hasCompactSupport kcomp one_ne_zero
  have comp : HasCompactSupport Φ := HasCompactSupport.intro Kc out
  have eq : ∀ q ∈ K, k =ᶠ[𝓝 q] h := by
    intro q hq
    have : Metric.ball (0 : ℝ × ℝ) (R+1) ∈ 𝓝 q :=
      Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) (hR hq))
    filter_upwards [this] with p hp
    have : η p = 1 := η.one_of_mem_closedBall (Metric.ball_subset_closedBall hp)
    simp only [hk, this, one_mul]
  have main := klip.integral_lineDeriv_mul_eq (μ := volume) lip comp v
  have e1 : ∫ q, lineDeriv ℝ k q v * Φ q = ∫ q, Φ q * fderiv ℝ h q v := by
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    by_cases hq : q ∈ K
    · have : lineDeriv ℝ k q v = fderiv ℝ h q v := by
        rw [((kc.differentiable one_ne_zero) q).lineDeriv_eq_fderiv, (eq q hq).fderiv_eq]
      simp only [this]; ring
    · simp only [out q hq]; ring
  have e2 : ∫ q, lineDeriv ℝ Φ q (-v) * k q = -∫ q, h q * fderiv ℝ Φ q v := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [lip.ae_differentiableAt (μ := volume)] with q dq
    rw [dq.lineDeriv_eq_fderiv, map_neg]
    by_cases hq : q ∈ K
    · rw [(eq q hq).self_of_nhds]; ring
    · rw [dout q hq]; simp
  rw [e1, e2] at main
  linarith

/-! ## Positivity of the dissipation -/

omit C in
lemma conv_eq (ρ : ContDiffBump (0 : ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] f) q = ∫ p, ρ.normed volume p * f (q - p) := rfl

omit C in
lemma conv_fderiv (ρ : ContDiffBump (0 : ℝ × ℝ)) {f : ℝ × ℝ → ℝ} (hf : LocallyIntegrable f) (q v : ℝ × ℝ) :
    fderiv ℝ (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] f) q v = ∫ p, fderiv ℝ (ρ.normed volume) p v * f (q - p) := by
  have hc : HasCompactSupport (ρ.normed volume) := ρ.hasCompactSupport_normed
  have h1 : ContDiff ℝ 1 (ρ.normed volume) := ρ.contDiff_normed
  have d := hc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) h1 hf q
  rw [d.fderiv, convolution_def, integral_apply]
  · rfl
  exact (hc.fderiv ℝ).convolutionExists_left ((lsmul ℝ ℝ).precompL (ℝ × ℝ)) (h1.continuous_fderiv one_ne_zero) hf q

omit C in
lemma conv_int (ρ : ContDiffBump (0 : ℝ × ℝ)) {f : ℝ × ℝ → ℝ} (hf : LocallyIntegrable f) (q : ℝ × ℝ) :
    Integrable fun p => ρ.normed volume p * f (q - p) := by
  have hc : HasCompactSupport (ρ.normed volume) := ρ.hasCompactSupport_normed
  exact hc.convolutionExists_left (lsmul ℝ ℝ) ρ.continuous_normed hf q

lemma Z_li : LocallyIntegrable fun q : ℝ × ℝ => zval g q.1 q.2 := by
  refine (locallyIntegrable_const (g 0)).mono (Zm C).aestronglyMeasurable (ae_of_all _ fun q => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (v_pos C)]
  exact zval_bd C _ _

lemma H_li : LocallyIntegrable fun q : ℝ × ℝ => q.2 * (zval g q.1 q.2)^2/2 := by
  have b : Continuous fun q : ℝ × ℝ => |q.2| * (g 0)^2 := by fun_prop
  refine (b.locallyIntegrable (μ := volume)).mono
    (((measurable_snd.mul ((Zm C).pow_const 2)).div_const 2).aestronglyMeasurable) (ae_of_all _ fun q => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg q.2) (sq_nonneg (g 0))),
    abs_div, abs_mul, abs_of_nonneg (sq_nonneg (zval g q.1 q.2)), abs_of_pos (two_pos (α := ℝ))]
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Z_nn C q.1 q.2) (Z_le C q.1 q.2) 2) (abs_nonneg q.2)
  have := mul_nonneg (abs_nonneg q.2) (sq_nonneg (g 0))
  linarith

theorem diss_nonneg (T : Test Φ L t1 t2 c) (nn : ∀ q, 0 ≤ Φ q) : 0 ≤ Diss g Φ := by
  have v0 := v_pos C
  have t10 := T.t1pos
  have c0 := T.cpos
  set Z : ℝ × ℝ → ℝ := fun q => zval g q.1 q.2 with hZ
  set H : ℝ × ℝ → ℝ := fun q => q.2 * (Z q)^2/2 with hH
  have Zli : LocallyIntegrable Z := Z_li C
  have Hli : LocallyIntegrable H := H_li C
  set δ0 := min (min (t1/4) (c/2)) 1 with hδ0
  have δ00 : 0 < δ0 := lt_min (lt_min (by linarith) (by linarith)) one_pos
  set δ : ℕ → ℝ := fun n => δ0/((n:ℝ)+1) with hδ
  have δp : ∀ n, 0 < δ n := fun n => div_pos δ00 (by positivity)
  have δle : ∀ n, δ n ≤ δ0 := fun n => by
    refine div_le_self δ00.le ?_
    have := Nat.cast_nonneg (α := ℝ) n; linarith
  have δlim : Tendsto δ atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ0
    rw [mul_zero] at this
    exact this.congr fun n => by rw [hδ]; ring
  set ρ : ℕ → ContDiffBump (0 : ℝ × ℝ) := fun n => ⟨δ n/2, δ n, half_pos (δp n), half_lt_self (δp n)⟩ with hρ
  set w : ℕ → ℝ × ℝ → ℝ := fun n => (ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] Z with hw
  set F : ℕ → ℝ × ℝ → ℝ := fun n => (ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] H with hF
  set R : ℕ → ℝ × ℝ → ℝ := fun n q => F n q - q.2 * (w n q)^2/2 with hR
  have wc : ∀ n, ContDiff ℝ 1 (w n) := fun n =>
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left (n := 1) _ (ρ n).contDiff_normed Zli
  have Fc : ∀ n, ContDiff ℝ 1 (F n) := fun n =>
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left (n := 1) _ (ρ n).contDiff_normed Hli
  have Rc : ∀ n, ContDiff ℝ 1 (R n) := fun n => (Fc n).sub ((contDiff_snd.mul ((wc n).pow 2)).div_const 2)
  set K := Icc t1 t2 ×ˢ Icc c (1 - c) with hK
  have Kc : IsCompact K := T.isC
  -- where the mollifier lives
  have supp : ∀ n p, (ρ n).normed volume p ≠ 0 → |p.1| < δ n ∧ |p.2| < δ n := by
    intro n p hp
    have : p ∈ Function.support ((ρ n).normed volume) := hp
    rw [(ρ n).support_normed_eq] at this
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at this
    exact this
  have wint : ∀ n q, w n q = ∫ p, (ρ n).normed volume p * Z (q - p) := fun n q => conv_eq _ _ _
  have rint : ∀ n q, Integrable fun p => (ρ n).normed volume p * Z (q - p) := fun n q => conv_int _ Zli q
  have w0 : ∀ n q, 0 ≤ w n q := fun n q => by
    rw [wint]
    exact integral_nonneg fun p => mul_nonneg ((ρ n).nonneg_normed p) (Z_nn C _ _)
  have w1 : ∀ n q, w n q ≤ g 0 := fun n q => by
    rw [wint]
    have h := integral_mono (rint n q) ((ρ n).integrable_normed.mul_const (g 0)) fun p =>
      mul_le_mul_of_nonneg_left (Z_le C _ _) ((ρ n).nonneg_normed p)
    rwa [integral_mul_const, (ρ n).integral_normed, one_mul] at h
  -- bounds for F on K
  have Fb : ∀ n, ∀ q ∈ K, (q.2 - δ n) * (w n q)^2/2 ≤ F n q ∧ 0 ≤ F n q ∧ F n q ≤ (g 0)^2 := by
    intro n q hq
    have dc : δ n ≤ c/2 := (δle n).trans ((min_le_left _ _).trans (min_le_right _ _))
    have q2 : δ n ≤ q.2 := dc.trans (le_trans (by linarith) hq.2.1)
    have Fi : F n q = ∫ p, (ρ n).normed volume p * H (q - p) := conv_eq _ _ _
    have Hi : Integrable fun p => (ρ n).normed volume p * H (q - p) := conv_int _ Hli q
    set m := w n q with hm
    have m0 : 0 ≤ m := w0 n q
    have sq : Integrable fun p => (ρ n).normed volume p * (Z (q - p))^2 := by
      refine ((rint n q).const_mul (g 0)).mono' ((ρ n).continuous_normed.aestronglyMeasurable.mul ?_)
        (ae_of_all _ fun p => ?_)
      · exact (((Zm C).comp (measurable_id.const_sub q)).pow_const 2).aestronglyMeasurable
      have z0 : 0 ≤ Z (q - p) := Z_nn C _ _
      have z1 : Z (q - p) ≤ g 0 := Z_le C _ _
      have r0 := (ρ n).nonneg_normed (μ := volume) p
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg r0 (sq_nonneg _))]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right z1 z0) r0
      rw [pow_two]; linarith
    have jensen : m^2 ≤ ∫ p, (ρ n).normed volume p * (Z (q - p))^2 := by
      have i0 : 0 ≤ ∫ p, (ρ n).normed volume p * (Z (q - p) - m)^2 :=
        integral_nonneg fun p => mul_nonneg ((ρ n).nonneg_normed p) (sq_nonneg _)
      have e : ∫ p, (ρ n).normed volume p * (Z (q - p) - m)^2
          = (∫ p, (ρ n).normed volume p * (Z (q - p))^2) - 2*m*m + m^2 := by
        have e1 : (fun p => (ρ n).normed volume p * (Z (q - p) - m)^2) = fun p =>
            ((ρ n).normed volume p * (Z (q - p))^2 - 2*m*((ρ n).normed volume p * Z (q - p)))
              + m^2 * (ρ n).normed volume p := by funext p; ring
        have i1 : Integrable fun p => (ρ n).normed volume p * (Z (q - p))^2 - 2*m*((ρ n).normed volume p * Z (q - p)) :=
          sq.sub ((rint n q).const_mul _)
        rw [e1, integral_add i1 ((ρ n).integrable_normed.const_mul _), integral_sub sq ((rint n q).const_mul _),
          integral_const_mul, integral_const_mul, (ρ n).integral_normed, ← wint, mul_one]
      nlinarith [i0, e]
    have low : (q.2 - δ n)/2 * (∫ p, (ρ n).normed volume p * (Z (q - p))^2) ≤ F n q := by
      rw [Fi, ← integral_const_mul]
      refine integral_mono (sq.const_mul _) Hi fun p => ?_
      by_cases hp : (ρ n).normed volume p = 0
      · simp only [hp, zero_mul, mul_zero, le_refl]
      have h2 := (abs_lt.1 (supp n p hp).2).2
      have : 0 ≤ (ρ n).normed volume p * (Z (q - p))^2 := mul_nonneg ((ρ n).nonneg_normed p) (sq_nonneg _)
      have := mul_nonneg this (show (0:ℝ) ≤ δ n - p.2 by linarith)
      simp only [hH, Prod.snd_sub]
      nlinarith
    have lo : (q.2 - δ n) * m^2/2 ≤ F n q := by
      have := mul_le_mul_of_nonneg_left jensen (show 0 ≤ (q.2 - δ n)/2 by linarith)
      linarith
    refine ⟨lo, ?_, ?_⟩
    · have := mul_nonneg (show 0 ≤ q.2 - δ n by linarith) (sq_nonneg m); linarith
    · have h := integral_mono Hi ((ρ n).integrable_normed.mul_const ((g 0)^2)) fun p => by
        by_cases hp : (ρ n).normed volume p = 0
        · simp only [hp, zero_mul, le_refl]
        refine mul_le_mul_of_nonneg_left ?_ ((ρ n).nonneg_normed p)
        have h1 := (abs_lt.1 (supp n p hp).2)
        have a : q.2 - p.2 ≤ 2 := by
          have := hq.2.2
          have : δ n ≤ 1 := (δle n).trans (min_le_right _ _)
          linarith [h1.1]
        have b : (Z (q - p))^2 ≤ (g 0)^2 := pow_le_pow_left₀ (Z_nn C _ _) (Z_le C _ _) 2
        have := mul_le_mul a b (sq_nonneg _) zero_le_two
        simp only [hH, Prod.snd_sub]
        linarith
      rw [integral_mul_const, (ρ n).integral_normed, one_mul] at h
      rw [Fi]; exact h
  -- the weak equation for the mollified functions
  have pde : ∀ n, ∀ q ∈ K, fderiv ℝ (w n) q (1,0) + fderiv ℝ (F n) q (0,1) = 0 := by
    intro n q hq
    have dc : δ n ≤ c/2 := (δle n).trans ((min_le_left _ _).trans (min_le_right _ _))
    have dt : δ n ≤ t1/2 := ((δle n).trans ((min_le_left _ _).trans (min_le_left _ _))).trans (by linarith)
    have d1 : δ n ≤ 1 := (δle n).trans (min_le_right _ _)
    set r := (ρ n).normed volume with hr
    have rc : ContDiff ℝ 1 r := (ρ n).contDiff_normed
    have rcomp : HasCompactSupport r := (ρ n).hasCompactSupport_normed
    obtain ⟨Cr, rl⟩ := rc.lipschitzWith_of_hasCompactSupport rcomp one_ne_zero
    set Ψ : ℝ × ℝ → ℝ := fun p => r (q - p) with hΨ
    have Ψl : LipschitzWith (Cr * 1) Ψ := by
      refine rl.comp (LipschitzWith.of_dist_le_mul fun a b => ?_)
      rw [NNReal.coe_one, one_mul, dist_sub_left]
    have Ψo : ∀ p, p ∉ Icc (t1/2) (t2+1) ×ˢ Icc (c/2) (1 - c/2) → Ψ p = 0 := by
      intro p hp
      by_contra h
      have s := supp n (q - p) h
      rw [Prod.fst_sub, Prod.snd_sub] at s
      have a := abs_lt.1 s.1
      have b := abs_lt.1 s.2
      have h1 := hq.1
      have h2 := hq.2
      exact hp ⟨⟨by linarith [a.2, h1.1], by linarith [a.1, h1.2]⟩, ⟨by linarith [b.2, h2.1], by linarith [b.1, h2.2]⟩⟩
    have t12 := T.t12
    have weq := weak_eq C (t1 := t1/2) (t2 := t2+1) (c := c/2) (Φ := Ψ) (L := Cr * 1) (by linarith) (by linarith)
      (by linarith) (by linarith [T.chalf]) Ψl Ψo
    have Ψd : ∀ p v, fderiv ℝ Ψ p v = -(fderiv ℝ r (q - p) v) := by
      intro p v
      have h1 : HasFDerivAt r (fderiv ℝ r (q - p)) (q - p) := (rc.differentiable one_ne_zero _).hasFDerivAt
      have h2 := h1.comp p ((hasFDerivAt_id p).const_sub q)
      have e : fderiv ℝ Ψ p = (fderiv ℝ r (q - p)).comp (-(ContinuousLinearMap.id ℝ (ℝ × ℝ))) := h2.fderiv
      rw [e]; simp
    -- the restriction of the measure does not matter
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at weq
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at weq
    swap
    · intro p hp
      have d0 : fderiv ℝ Ψ p = 0 := by
        have far : p ∉ Metric.closedBall q (δ n) := by
          intro h
          rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at h
          have a := abs_le.1 h.1
          have b := abs_le.1 h.2
          have h1 := hq.1
          have h2 := hq.2
          have dt4 : δ n ≤ t1/4 := (δle n).trans ((min_le_left _ _).trans (min_le_left _ _))
          exact hp ⟨⟨by linarith [a.1, h1.1], by linarith [a.2, h1.2]⟩,
            ⟨by linarith [b.1, h2.1], by linarith [b.2, h2.2]⟩⟩
        have e : Ψ =ᶠ[𝓝 p] fun _ => (0:ℝ) := by
          filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds far] with a ha
          by_contra h
          have s := supp n (q - a) h
          apply ha
          rw [Metric.mem_closedBall, dist_comm, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
          exact ⟨s.1.le, s.2.le⟩
        rw [e.fderiv_eq]; exact fderiv_const_apply 0
      rw [d0]; simp
    have shift : ∫ p, (Z p * fderiv ℝ Ψ p (1,0) + p.2 * (Z p)^2/2 * fderiv ℝ Ψ p (0,1))
        = ∫ p, (-(fderiv ℝ r p (1,0) * Z (q - p)) - fderiv ℝ r p (0,1) * H (q - p)) := by
      rw [← integral_sub_left_eq_self
        (fun p => -(fderiv ℝ r p (1,0) * Z (q - p)) - fderiv ℝ r p (0,1) * H (q - p)) volume q]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [Ψd, sub_sub_cancel, hH]; ring
    change ∫ p, (Z p * fderiv ℝ Ψ p (1,0) + p.2 * (Z p)^2/2 * fderiv ℝ Ψ p (0,1)) = 0 at weq
    rw [shift] at weq
    have dint' : ∀ (f : ℝ × ℝ → ℝ), LocallyIntegrable f → ∀ v, Integrable fun p => fderiv ℝ r p v * f (q - p) := by
      intro f hf v
      have h1 : HasCompactSupport fun p => fderiv ℝ r p v := rcomp.fderiv_apply ℝ v
      have h2 : Continuous fun p => fderiv ℝ r p v := (rc.continuous_fderiv one_ne_zero).clm_apply continuous_const
      exact h1.convolutionExists_left (lsmul ℝ ℝ) h2 hf q
    have i1 : Integrable fun p => -(fderiv ℝ r p (1,0) * Z (q - p)) := (dint' Z Zli _).neg
    rw [integral_sub i1 (dint' H Hli _), integral_neg] at weq
    have e1 : fderiv ℝ (w n) q (1,0) = ∫ p, fderiv ℝ r p (1,0) * Z (q - p) := conv_fderiv _ Zli _ _
    have e2 : fderiv ℝ (F n) q (0,1) = ∫ p, fderiv ℝ r p (0,1) * H (q - p) := conv_fderiv _ Hli _ _
    rw [e1, e2]; linarith
  -- z_n is nonincreasing in x near K
  have wx : ∀ n, ∀ q ∈ K, fderiv ℝ (w n) q (0,1) ≤ 0 := by
    intro n q hq
    have dt : δ n ≤ t1/2 := ((δle n).trans ((min_le_left _ _).trans (min_le_left _ _))).trans (by linarith)
    have anti : Antitone fun h : ℝ => w n (q + h • ((0:ℝ),(1:ℝ))) := by
      intro a b ab
      simp only [wint]
      refine integral_mono (rint n _) (rint n _) fun p => ?_
      by_cases hp : (ρ n).normed volume p = 0
      · simp only [hp, zero_mul, le_refl]
      refine mul_le_mul_of_nonneg_left ?_ ((ρ n).nonneg_normed p)
      have s := abs_lt.1 (supp n p hp).1
      have tp : 0 < q.1 - p.1 := by linarith [hq.1.1, s.2]
      simp only [hZ, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, mul_zero, mul_one, add_zero]
      exact Z_anti C tp (by linarith)
    have d : HasDerivAt (fun h : ℝ => w n (q + h • ((0:ℝ),(1:ℝ)))) (fderiv ℝ (w n) q (0,1)) 0 :=
      (((wc n).differentiable one_ne_zero q).hasFDerivAt).hasLineDerivAt (0,1)
    rw [← d.deriv]; exact anti.deriv_nonpos
  -- the identity
  have dz : ∀ q, q ∉ Icc t1 t2 ×ˢ Icc c (1 - c) → fderiv ℝ Φ q = 0 := fun q h => T.dzero h
  have Φc := T.lip.continuous
  have Φcomp := T.comp
  have ci : ∀ f : ℝ × ℝ → ℝ, Continuous f → ∀ v, Integrable fun q => f q * fderiv ℝ Φ q v := by
    intro f fc v
    obtain ⟨B, hB⟩ := Kc.exists_bound_of_continuousOn fc.continuousOn
    have B0 : 0 ≤ max B 0 := le_max_right _ _
    refine int_of Kc (fc.measurable.mul (measurable_fderiv_apply_const ℝ Φ v)).aestronglyMeasurable
      (max B 0 * (L * ‖v‖)) (fun q => ?_) fun q h => by rw [dz _ h]; simp
    by_cases h : q ∈ K
    · rw [abs_mul]
      exact mul_le_mul ((hB q h).trans (le_max_left _ _)) (T.dbd q v) (abs_nonneg _) B0
    · rw [dz _ h]
      simp only [_root_.zero_apply, mul_zero, abs_zero]
      exact mul_nonneg B0 (mul_nonneg L.coe_nonneg (norm_nonneg _))
  have cΦ : ∀ f : ℝ × ℝ → ℝ, Continuous f → Integrable fun q => Φ q * f q := fun f fc =>
    (Φc.mul fc).integrable_of_hasCompactSupport Φcomp.mul_right
  set Dn : ℕ → ℝ := fun n => ∫ q, ((w n q)^2/2 * fderiv ℝ Φ q (1,0) + q.2 * (w n q)^3/3 * fderiv ℝ Φ q (0,1)
    - (w n q)^3/6 * Φ q) with hDn
  have low : ∀ n, -(∫ q, R n q * w n q * fderiv ℝ Φ q (0,1))
      - δ n * (g 0)^2/2 * (∫ q, w n q * fderiv ℝ Φ q (0,1)) ≤ Dn n := by
    intro n
    have wcon := (wc n).continuous
    have Rcon := (Rc n).continuous
    have dw : ∀ v, Continuous fun q => fderiv ℝ (w n) q v := fun v =>
      ((wc n).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have dR : Continuous fun q => fderiv ℝ (R n) q (0,1) :=
      ((Rc n).continuous_fderiv one_ne_zero).clm_apply continuous_const
    set h1 : ℝ × ℝ → ℝ := fun q => (w n q)^2/2 with hh1
    set h2 : ℝ × ℝ → ℝ := fun q => q.2 * (w n q)^3/3 with hh2
    have h1c : ContDiff ℝ 1 h1 := ((wc n).pow 2).div_const 2
    have h2c : ContDiff ℝ 1 h2 := (contDiff_snd.mul ((wc n).pow 3)).div_const 3
    have p1 := ibp h1c T.lip Kc T.out (fun q h => dz q h) (1,0)
    have p2 := ibp h2c T.lip Kc T.out (fun q h => dz q h) (0,1)
    have p3 := ibp ((Rc n).mul (wc n)) T.lip Kc T.out (fun q h => dz q h) (0,1)
    have p4 := ibp (wc n) T.lip Kc T.out (fun q h => dz q h) (0,1)
    have d1 : ∀ q, fderiv ℝ h1 q (1,0) = w n q * fderiv ℝ (w n) q (1,0) := by
      intro q
      have a := ((wc n).differentiable one_ne_zero q).hasFDerivAt
      have b := (a.pow 2).mul_const (1/2 : ℝ)
      have e : h1 = fun q => (w n q)^2 * (1/2) := by funext q; rw [hh1]; ring
      have d : HasFDerivAt h1 ((1/2 : ℝ) • ((2 • w n q ^ (2-1)) • fderiv ℝ (w n) q)) q := by rw [e]; exact b
      rw [d.fderiv]; simp; ring
    have d2 : ∀ q, fderiv ℝ h2 q (0,1) = (w n q)^3/3 + q.2 * (w n q)^2 * fderiv ℝ (w n) q (0,1) := by
      intro q
      have a := ((wc n).differentiable one_ne_zero q).hasFDerivAt
      have s : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q := hasFDerivAt_snd
      have b := (s.mul (a.pow 3)).mul_const (1/3 : ℝ)
      have e : h2 = fun q => q.2 * (w n q)^3 * (1/3) := by funext q; rw [hh2]; ring
      have d : HasFDerivAt h2 ((1/3 : ℝ) • (q.2 • ((3 • w n q ^ (3-1)) • fderiv ℝ (w n) q)
          + (w n q)^3 • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by rw [e]; exact b
      rw [d.fderiv]; simp; ring
    have d3 : ∀ q, fderiv ℝ (fun q => R n q * w n q) q (0,1)
        = R n q * fderiv ℝ (w n) q (0,1) + w n q * fderiv ℝ (R n) q (0,1) := by
      intro q
      have a := ((wc n).differentiable one_ne_zero q).hasFDerivAt
      have b := ((Rc n).differentiable one_ne_zero q).hasFDerivAt
      have d : HasFDerivAt (fun q => R n q * w n q) (R n q • fderiv ℝ (w n) q + w n q • fderiv ℝ (R n) q) q :=
        b.mul a
      rw [d.fderiv]; simp
    have dRe : ∀ q, fderiv ℝ (R n) q (0,1)
        = fderiv ℝ (F n) q (0,1) - ((w n q)^2/2 + q.2 * w n q * fderiv ℝ (w n) q (0,1)) := by
      intro q
      have a := ((wc n).differentiable one_ne_zero q).hasFDerivAt
      have f := ((Fc n).differentiable one_ne_zero q).hasFDerivAt
      have s : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q := hasFDerivAt_snd
      have b := f.sub ((s.mul (a.pow 2)).mul_const (1/2 : ℝ))
      have e : R n = fun q => F n q - q.2 * (w n q)^2 * (1/2) := by funext q; rw [hR]; ring
      have d : HasFDerivAt (R n) (fderiv ℝ (F n) q - (1/2 : ℝ) • (q.2 • ((2 • w n q ^ (2-1)) • fderiv ℝ (w n) q)
          + (w n q)^2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by rw [e]; exact b
      rw [d.fderiv]; simp; ring
    -- integrability of everything
    have a1 := ci h1 h1c.continuous (1,0)
    have a2 := ci h2 h2c.continuous (0,1)
    have a3 : Integrable fun q => Φ q * ((w n q)^3/6) := cΦ _ ((wcon.pow 3).div_const 6)
    have b1 : Integrable fun q => Φ q * (w n q * fderiv ℝ (w n) q (1,0)) := cΦ _ (wcon.mul (dw _))
    have b2 : Integrable fun q => Φ q * ((w n q)^3/3 + q.2 * (w n q)^2 * fderiv ℝ (w n) q (0,1)) :=
      cΦ _ (((wcon.pow 3).div_const 3).add ((continuous_snd.mul (wcon.pow 2)).mul (dw _)))
    have b3 : Integrable fun q => Φ q * (R n q * fderiv ℝ (w n) q (0,1)) := cΦ _ (Rcon.mul (dw _))
    have b4 : Integrable fun q => Φ q * (w n q * fderiv ℝ (R n) q (0,1)) := cΦ _ (wcon.mul dR)
    have Dne : Dn n = (∫ q, h1 q * fderiv ℝ Φ q (1,0)) + (∫ q, h2 q * fderiv ℝ Φ q (0,1))
        - ∫ q, Φ q * ((w n q)^3/6) := by
      have a12 : Integrable fun q => h1 q * fderiv ℝ Φ q (1,0) + h2 q * fderiv ℝ Φ q (0,1) := a1.add a2
      rw [← integral_add a1 a2, ← integral_sub a12 a3, hDn]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      simp only [hh1, hh2]; ring
    have Dne2 : Dn n = ∫ q, Φ q * (w n q * fderiv ℝ (R n) q (0,1)) := by
      have e1 : ∫ q, Φ q * fderiv ℝ h1 q (1,0) = ∫ q, Φ q * (w n q * fderiv ℝ (w n) q (1,0)) :=
        integral_congr_ae (ae_of_all _ fun q => by simp only [d1])
      have e2 : ∫ q, Φ q * fderiv ℝ h2 q (0,1)
          = ∫ q, Φ q * ((w n q)^3/3 + q.2 * (w n q)^2 * fderiv ℝ (w n) q (0,1)) :=
        integral_congr_ae (ae_of_all _ fun q => by simp only [d2])
      rw [Dne, p1, p2, e1, e2]
      have i12 : Integrable fun q => -(Φ q * (w n q * fderiv ℝ (w n) q (1,0)))
          - Φ q * ((w n q)^3/3 + q.2 * (w n q)^2 * fderiv ℝ (w n) q (0,1)) := b1.neg.sub b2
      rw [← integral_neg, ← integral_neg, ← integral_add, ← integral_sub]
      rotate_left
      · exact b1.neg.add b2.neg
      · exact a3
      · exact b1.neg
      · exact b2.neg
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      dsimp only
      by_cases h : q ∈ K
      · have e := pde n q h
        have dt : fderiv ℝ (w n) q (1,0) = -fderiv ℝ (F n) q (0,1) := by linarith
        rw [dt, dRe q]; ring
      · rw [T.out q h]; ring
    have split : Dn n = -(∫ q, R n q * w n q * fderiv ℝ Φ q (0,1))
        + ∫ q, -(Φ q * (R n q * fderiv ℝ (w n) q (0,1))) := by
      have p3' : ∫ q, R n q * w n q * fderiv ℝ Φ q (0,1)
          = -((∫ q, Φ q * (R n q * fderiv ℝ (w n) q (0,1))) + ∫ q, Φ q * (w n q * fderiv ℝ (R n) q (0,1))) := by
        rw [← integral_add b3 b4]
        refine p3.trans (congrArg _ (integral_congr_ae (ae_of_all _ fun q => ?_)))
        dsimp only
        rw [d3 q]; ring
      rw [Dne2, p3', integral_neg]; ring
    have p4' : ∫ q, w n q * fderiv ℝ Φ q (0,1) = ∫ q, -(Φ q * fderiv ℝ (w n) q (0,1)) := by
      rw [p4, integral_neg]
    have mono : δ n * (g 0)^2/2 * (∫ q, Φ q * fderiv ℝ (w n) q (0,1))
        ≤ ∫ q, -(Φ q * (R n q * fderiv ℝ (w n) q (0,1))) := by
      rw [← integral_const_mul]
      refine integral_mono ((cΦ _ (dw _)).const_mul _) b3.neg fun q => ?_
      dsimp only
      by_cases h : q ∈ K
      swap
      · rw [T.out q h]; simp
      have Rlow : -(δ n * (g 0)^2/2) ≤ R n q := by
        have a := (Fb n q h).1
        have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (w0 n q) (w1 n q) 2) (δp n).le
        simp only [hR]
        linarith
      have m : 0 ≤ Φ q * (-fderiv ℝ (w n) q (0,1)) := mul_nonneg (nn q) (neg_nonneg.2 (wx n q h))
      have := mul_le_mul_of_nonneg_right Rlow m
      linarith
    rw [split, p4', integral_neg]
    linarith
  -- limits
  have aew : ∀ᵐ q : ℝ × ℝ, Tendsto (fun n => w n q) atTop (𝓝 (Z q)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume) (K := 2) (φ := ρ) δlim
      (Eventually.of_forall fun n => by show δ n ≤ 2 * (δ n/2); linarith) Zli
  have aeF : ∀ᵐ q : ℝ × ℝ, Tendsto (fun n => F n q) atTop (𝓝 (H q)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume) (K := 2) (φ := ρ) δlim
      (Eventually.of_forall fun n => by show δ n ≤ 2 * (δ n/2); linarith) Hli
  obtain ⟨M, M0, hM⟩ := T.bd
  have ind : ∀ B : ℝ, Integrable (K.indicator fun _ => B) := fun B =>
    (integrable_indicator_iff Kc.measurableSet).2 (integrableOn_const Kc.measure_lt_top.ne)
  have lim1 : Tendsto (fun n => ∫ q, R n q * w n q * fderiv ℝ Φ q (0,1)) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := volume)
      (F := fun n q => R n q * w n q * fderiv ℝ Φ q (0,1)) (f := fun _ => (0:ℝ))
      (K.indicator fun _ => ((g 0)^2 + (g 0)^2) * g 0 * L)
      (fun n => (ci _ (((Rc n).continuous).mul (wc n).continuous) (0,1)).aestronglyMeasurable) (ind _)
      (fun n => ae_of_all _ fun q => by
        by_cases h : q ∈ K
        swap
        · rw [dz _ h, indicator_of_notMem h]; simp
        rw [indicator_of_mem h, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (w0 n q)]
        refine mul_le_mul (mul_le_mul ?_ (w1 n q) (w0 n q) (by positivity)) (T.dbd2 q) (abs_nonneg _)
          (by positivity)
        have a := (Fb n q h).2
        have b : q.2 * (w n q)^2 ≤ 1 * (g 0)^2 :=
          mul_le_mul (h.2.2.trans (by linarith)) (pow_le_pow_left₀ (w0 n q) (w1 n q) 2) (sq_nonneg _) zero_le_one
        have b0 : 0 ≤ q.2 * (w n q)^2 := mul_nonneg (c0.le.trans h.2.1) (sq_nonneg _)
        simp only [hR]
        rw [abs_le]
        constructor <;> nlinarith [a.1, a.2, sq_nonneg (g 0)])
      (by
        filter_upwards [aew, aeF] with q a b
        have r : Tendsto (fun n => R n q) atTop (𝓝 (H q - q.2 * (Z q)^2/2)) :=
          b.sub (((a.pow 2).const_mul q.2).div_const 2)
        have := (r.mul a).mul_const (fderiv ℝ Φ q (0,1))
        rwa [show (H q - q.2 * (Z q)^2/2) = 0 by rw [hH]; ring, zero_mul, zero_mul] at this)
    rwa [integral_zero] at this
  have bdw : ∀ n, ‖∫ q, w n q * fderiv ℝ Φ q (0,1)‖ ≤ ∫ q, K.indicator (fun _ => g 0 * L) q := fun n => by
    refine norm_integral_le_of_norm_le (ind _) (ae_of_all _ fun q => ?_)
    by_cases h : q ∈ K
    swap
    · rw [dz _ h, indicator_of_notMem h]; simp
    rw [indicator_of_mem h, Real.norm_eq_abs, abs_mul, abs_of_nonneg (w0 n q)]
    exact mul_le_mul (w1 n q) (T.dbd2 q) (abs_nonneg _) v0.le
  have lim2 : Tendsto (fun n => δ n * (g 0)^2/2 * (∫ q, w n q * fderiv ℝ Φ q (0,1))) atTop (𝓝 0) := by
    have a : Tendsto (fun n => δ n * (g 0)^2/2) atTop (𝓝 0) := by
      simpa using (δlim.mul_const ((g 0)^2)).div_const 2
    exact a.zero_mul_isBoundedUnder_le (isBoundedUnder_of ⟨_, bdw⟩)
  have limD : Tendsto Dn atTop (𝓝 (Diss g Φ)) := by
    refine tendsto_integral_of_dominated_convergence
      (K.indicator fun _ => (g 0)^2/2 * L + (g 0)^3/3 * L + (g 0)^3/6 * M) (fun n => ?_) (ind _)
      (fun n => ae_of_all _ fun q => ?_) ?_
    · have wm := (wc n).continuous.measurable
      exact (((((wm.pow_const 2).div_const 2).mul (measurable_fderiv_apply_const ℝ Φ (1,0))).add
        (((measurable_snd.mul (wm.pow_const 3)).div_const 3).mul (measurable_fderiv_apply_const ℝ Φ (0,1)))).sub
        (((wm.pow_const 3).div_const 6).mul Φc.measurable)).aestronglyMeasurable
    · by_cases h : q ∈ K
      swap
      · rw [dz _ h, T.out q h, indicator_of_notMem h]; simp
      rw [indicator_of_mem h, Real.norm_eq_abs]
      have z0 := w0 n q
      have z1 := w1 n q
      have q0 : 0 ≤ q.2 := c0.le.trans h.2.1
      have q1 : q.2 ≤ 1 := h.2.2.trans (by linarith)
      refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (w n q)^2/2)]
        exact mul_le_mul (by gcongr) (T.dbd1 q) (abs_nonneg _) (by positivity)
      · rw [abs_mul, abs_of_nonneg (by have := mul_nonneg q0 (pow_nonneg z0 3); linarith :
          (0:ℝ) ≤ q.2 * (w n q)^3/3)]
        refine mul_le_mul ?_ (T.dbd2 q) (abs_nonneg _) (by positivity)
        have a : (w n q)^3 ≤ (g 0)^3 := pow_le_pow_left₀ z0 z1 3
        have b := mul_le_mul q1 a (pow_nonneg z0 3) zero_le_one
        linarith
      · rw [abs_mul, abs_of_nonneg (by have := pow_nonneg z0 3; linarith : (0:ℝ) ≤ (w n q)^3/6)]
        exact mul_le_mul (by gcongr) (hM q) (abs_nonneg _) (by positivity)
    · filter_upwards [aew] with q a
      unfold dint
      exact ((((a.pow 2).div_const 2).mul_const _).add ((((a.pow 3).const_mul q.2).div_const 3).mul_const _)).sub
        (((a.pow 3).div_const 6).mul_const _)
  have := le_of_tendsto_of_tendsto (lim1.neg.sub lim2) limD (Eventually.of_forall low)
  simpa using this

/-! ## Rankine-Hugoniot along a curve -/

theorem rh_ae {σ : ℝ → ℝ} {Kσ : ℝ≥0} (σl : LipschitzWith Kσ σ) {t1 t2 : ℝ} (t10 : 0 < t1) (t12 : t1 ≤ t2)
    (σm : ∀ t ∈ Icc t1 t2, σ t ∈ Ioo (0:ℝ) 1) :
    ∀ᵐ t, t ∈ Ioo t1 t2 → ymin g t (σ t) ≠ ymax g t (σ t) →
      deriv σ t = σ t * (Pv g t (ymin g t (σ t)) + Pv g t (ymax g t (σ t)))/2 := by
  obtain ⟨tm, tmI, mn⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 t12) σl.continuous.continuousOn
  set c := σ tm with hc
  have c0 : 0 < c := (σm tm tmI).1
  have c1 : c ≤ 1 := (σm tm tmI).2.le
  obtain ⟨K, Kl⟩ := U_lip C t10 t12 c0 c1
  obtain ⟨U, Ul, Ue⟩ : ∃ U : ℝ → ℝ, LipschitzWith (K * max 1 Kσ) U ∧ ∀ u, U u =
      Act g (max t1 (min u t2)) (sqrt (max c (min (σ u) 1)))
        (rmin g (max t1 (min u t2)) (sqrt (max c (min (σ u) 1)))) :=
    ⟨_, Kl.comp (LipschitzWith.id.prodMk σl), fun u => rfl⟩
  filter_upwards [Ul.ae_differentiableAt_real, σl.ae_differentiableAt_real] with t dU dσ ht ne
  have t0 : 0 < t := t10.trans ht.1
  have σt := σm t ⟨ht.1.le, ht.2.le⟩
  set S := sqrt (σ t) with hS
  have S0 : 0 < S := sqrt_pos.2 σt.1
  have S1 : S ≤ 1 := by
    calc sqrt (σ t) ≤ sqrt 1 := sqrt_le_sqrt σt.2.le
      _ = 1 := sqrt_one
  have dS : HasDerivAt (fun t => sqrt (σ t)) (deriv σ t/(2 * S)) t := dσ.hasDerivAt.sqrt σt.1.ne'
  have ev : ∀ᶠ u in 𝓝 t, max t1 (min u t2) = u ∧ max c (min (σ u) 1) = σ u ∧ 0 < u := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    have m := σm u ⟨hu.1.le, hu.2.le⟩
    have l : c ≤ σ u := mn ⟨hu.1.le, hu.2.le⟩
    exact ⟨by rw [min_eq_left hu.2.le, max_eq_right hu.1.le], by rw [min_eq_left m.2.le, max_eq_right l],
      t10.trans hu.1⟩
  have key : ∀ r, Mn g t S r → deriv U t = 4 * ((S - r)/t) * (deriv σ t/(2*S)) - 2 * ((S - r)/t)^2 := by
    intro r m
    set f : ℝ → ℝ := fun u => Act g u (sqrt (σ u)) r with hf
    have df : HasDerivAt f (4 * ((S - r)/t) * (deriv σ t/(2*S)) - 2 * ((S - r)/t)^2) t := by
      have h := ((((dS.sub_const r).pow 2).const_mul 2).div (hasDerivAt_id t) t0.ne').const_add (Gc g (r^2))
      refine h.congr_deriv ?_
      simp only [id_eq, ← hS, Pi.pow_apply]
      field_simp
      push_cast; ring
    have le : ∀ᶠ u in 𝓝 t, U u ≤ f u := by
      filter_upwards [ev] with u hu
      have mu := rmin_mn C hu.2.2 (sqrt (σ u))
      simp only [Ue, hf, hu.1, hu.2.1]
      exact mu.2 r m.1
    have eq : U t = f t := by
      have h := ev.self_of_nhds
      have mu := rmin_mn C t0 S
      simp only [Ue, hf, h.1, h.2.1, ← hS]
      exact le_antisymm (mu.2 r m.1) (m.2 _ mu.1)
    have lm : IsLocalMin (fun u => f u - U u) t := by
      filter_upwards [le] with u hu
      rw [eq, sub_self]; exact sub_nonneg.2 hu
    have := lm.hasDerivAt_eq_zero (df.sub dU.hasDerivAt)
    linarith
  have aval : ∀ r, Mn g t S r → (S - r)/t = S * Pv g t (r^2)/2 := by
    intro r m
    obtain ⟨_, _, ce⟩ := mn_int C t0 S0 S1 m
    unfold chi at ce
    have p := gc_pos C (r^2)
    have d : (0:ℝ) < 1 + t * gc g (r^2)/2 := by have := mul_pos t0 p; linarith
    have d' : (0:ℝ) < 2 + t * gc g (r^2) := by have := mul_pos t0 p; linarith
    unfold Pv
    rw [← ce]; field_simp; ring
  have ma := rmin_mn C t0 S
  have mb := rmax_mn C t0 S
  have ea := key _ ma
  have eb := key _ mb
  have ner : rmin g t S ≠ rmax g t S := fun e => ne (by unfold ymin ymax; rw [← hS, e])
  have nea : (S - rmin g t S)/t ≠ (S - rmax g t S)/t := fun e => by
    rw [div_left_inj' t0.ne'] at e; exact ner (by linarith)
  set a := (S - rmin g t S)/t with ha
  set b := (S - rmax g t S)/t with hb
  set s' := deriv σ t/(2*S) with hs'
  have prod : (a - b) * (4 * s' - 2 * (a + b)) = 0 := by
    have e := ea.symm.trans eb
    linear_combination e
  have s'e : 4 * s' = 2 * (a + b) := by
    have := (mul_eq_zero.1 prod).resolve_left (sub_ne_zero.2 nea); linarith
  have d : deriv σ t = 2 * S * s' := by rw [hs']; field_simp
  have S2 : S^2 = σ t := sq_sqrt σt.1.le
  unfold ymin ymax
  rw [← hS, d, ← S2]
  have va := aval _ ma
  have vb := aval _ mb
  rw [← ha] at va
  rw [← hb] at vb
  have : s' = (a + b)/2 := by linarith
  rw [this, va, vb]; ring

/-! ## One-sided limits of z along the curve -/

lemma Pv_cont {t : ℝ} (t0 : 0 < t) : Continuous fun r : ℝ => Pv g t (r^2) := by
  have G : Continuous fun r : ℝ => gc g (r^2) := (gc_cont C).comp (continuous_pow 2)
  unfold Pv
  refine G.div (by fun_prop) fun r => ?_
  have := mul_pos t0 (gc_pos C (r^2)); linarith

lemma Z_left {t x : ℝ} (t0 : 0 < t) (x0 : 0 < x) (x1 : x < 1) :
    Tendsto (zval g t) (𝓝[<] x) (𝓝 (Pv g t (ymin g t x))) := by
  have S0 : 0 < sqrt x := sqrt_pos.2 x0
  have S1 : sqrt x ≤ 1 := by
    calc sqrt x ≤ sqrt 1 := sqrt_le_sqrt x1.le
      _ = 1 := sqrt_one
  have s : Tendsto sx (𝓝[<] x) (𝓝[<] sqrt x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [← sx_of ⟨x0.le, x1.le⟩]; exact (sx_cont.tendsto x).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT x0] with y hy
      rw [sx_of ⟨hy.1.le, hy.2.le.trans x1.le⟩]; exact sqrt_lt_sqrt hy.1.le hy.2
  have h := ((Pv_cont C t0).tendsto _).comp ((lim_below C t0 S0 S1).comp s)
  refine h.congr fun y => ?_
  simp only [Function.comp, zval, if_pos t0]

lemma Z_right {t x : ℝ} (t0 : 0 < t) (x0 : 0 < x) (x1 : x < 1) :
    Tendsto (zval g t) (𝓝[>] x) (𝓝 (Pv g t (ymax g t x))) := by
  have S0 : 0 ≤ sqrt x := sqrt_nonneg x
  have S1 : sqrt x < 1 := by
    calc sqrt x < sqrt 1 := sqrt_lt_sqrt x0.le x1
      _ = 1 := sqrt_one
  have s : Tendsto sx (𝓝[>] x) (𝓝[>] sqrt x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [← sx_of ⟨x0.le, x1.le⟩]; exact (sx_cont.tendsto x).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT x1] with y hy
      rw [sx_of ⟨(x0.trans hy.1).le, hy.2.le⟩]; exact sqrt_lt_sqrt x0.le hy.1
  have h := ((Pv_cont C t0).tendsto _).comp
    ((lim_above C t0 S0 S1 (rmin g t) fun s => rmin_mn C t0 s).comp s)
  refine h.congr fun y => ?_
  simp only [Function.comp, zval, if_pos t0]

lemma jump_nonneg {σ : ℝ → ℝ} {t : ℝ} (t0 : 0 < t) : 0 ≤ jump g σ t := by
  unfold jump Pv ymin ymax
  have h := rmin_le_rmax C t0 (sqrt (σ t))
  have r0 := (rmin_mn C t0 (sqrt (σ t))).1.1
  have a := gc_anti C (pow_le_pow_left₀ r0 h 2)
  have p := gc_pos C ((rmin g t (sqrt (σ t)))^2)
  have q := gc_pos C ((rmax g t (sqrt (σ t)))^2)
  have p' := mul_pos t0 p
  have q' := mul_pos t0 q
  rw [sub_nonneg, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-! ## The tube -/

omit C in
lemma posSq_der (u : ℝ) : HasDerivAt (fun u : ℝ => (max 0 u)^2) (2 * max 0 u) u := by
  rcases lt_trichotomy u 0 with h | h | h
  · have e : (fun u : ℝ => (max 0 u)^2) =ᶠ[𝓝 u] fun _ => (0:ℝ) := by
      filter_upwards [Iio_mem_nhds h] with v hv
      rw [max_eq_left (le_of_lt hv)]; ring
    rw [max_eq_left h.le, mul_zero]
    exact (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq e
  · subst h
    rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    have o : (fun h : ℝ => h^2) =o[𝓝 0] fun h => h := by
      simpa using Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (m := 1) (n := 2) one_lt_two
    refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun v => ?_)) o
    rw [zero_add, max_self, smul_zero, sub_zero, one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have : (max 0 v)^2 ≤ v^2 := by
      rcases le_total v 0 with a | a
      · rw [max_eq_left a]; simpa using sq_nonneg v
      · rw [max_eq_right a]
    rw [show (0:ℝ)^2 = 0 by norm_num, sub_zero, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    exact this
  · have e : (fun u : ℝ => (max 0 u)^2) =ᶠ[𝓝 u] fun u => u^2 := by
      filter_upwards [Ioi_mem_nhds h] with v hv
      rw [max_eq_right (le_of_lt hv)]
    rw [max_eq_right h.le]
    have := (hasDerivAt_pow 2 u)
    simpa using this.congr_of_eventuallyEq e

/-- the cutoff and its derivative -/
noncomputable def chi2 (y : ℝ) : ℝ := (max 0 (1 - y^2))^2
noncomputable def dchi (y : ℝ) : ℝ := -4 * y * max 0 (1 - y^2)

omit C in
lemma chi2_der (y : ℝ) : HasDerivAt chi2 (dchi y) y := by
  have h := (posSq_der (1 - y^2)).comp y ((hasDerivAt_pow 2 y).const_sub 1)
  refine h.congr_deriv ?_
  unfold dchi; push_cast; ring

omit C in
lemma chi2_01 (y : ℝ) : 0 ≤ chi2 y ∧ chi2 y ≤ 1 := by
  refine ⟨sq_nonneg _, pow_le_one₀ (le_max_left _ _) (max_le zero_le_one ?_)⟩
  have := sq_nonneg y; linarith

omit C in
lemma dchi_out {y : ℝ} (h : 1 ≤ |y|) : dchi y = 0 ∧ chi2 y = 0 := by
  have : 1 ≤ y^2 := by rw [← sq_abs]; exact one_le_pow₀ h
  have e : max 0 (1 - y^2) = 0 := max_eq_left (by linarith)
  unfold dchi chi2; rw [e]; simp

omit C in
lemma dchi_bd (y : ℝ) : |dchi y| ≤ 4 := by
  rcases le_total 1 |y| with h | h
  · rw [(dchi_out h).1]; simp
  have y2 : y^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h
  have m : max 0 (1 - y^2) ≤ 1 := max_le zero_le_one (by have := sq_nonneg y; linarith)
  unfold dchi
  rw [abs_mul, abs_mul, abs_of_nonneg (le_max_left _ _ : (0:ℝ) ≤ max 0 (1 - y^2))]
  have := mul_le_mul h m (le_max_left _ _) zero_le_one
  have e : |(-4:ℝ)| = 4 := by norm_num
  rw [e]; nlinarith [abs_nonneg y, le_max_left (0:ℝ) (1 - y^2)]

omit C in
lemma chi2_lip : LipschitzWith 4 chi2 := by
  refine lipschitzWith_of_nnnorm_deriv_le (fun y => (chi2_der y).differentiableAt) fun y => ?_
  rw [(chi2_der y).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
  exact_mod_cast dchi_bd y

omit C in
lemma dchi_split (a b y : ℝ) : ∫ y, dchi y * (if y < 0 then a else b) = a - b := by
  have dc : Continuous dchi := by unfold dchi; fun_prop
  have e : (fun y => dchi y * (if y < 0 then a else b))
      = fun y => (Ioc (-1:ℝ) 0).indicator (fun y => a * dchi y) y + (Ioc (0:ℝ) 1).indicator (fun y => b * dchi y) y := by
    funext y
    rcases le_or_gt y (-1) with h | h
    · have : dchi y = 0 := (dchi_out (by rw [abs_of_nonpos (by linarith)]; linarith)).1
      rw [this, indicator_of_notMem (show y ∉ Ioc (-1:ℝ) 0 from fun m => not_lt.2 h m.1),
        indicator_of_notMem (show y ∉ Ioc (0:ℝ) 1 from fun m => by have := m.1; linarith)]
      simp
    rcases lt_trichotomy y 0 with l | l | l
    · rw [if_pos l, indicator_of_mem (show y ∈ Ioc (-1:ℝ) 0 from ⟨h, l.le⟩),
        indicator_of_notMem (show y ∉ Ioc (0:ℝ) 1 from fun m => by have := m.1; linarith)]; ring
    · have : dchi y = 0 := by rw [l]; simp [dchi]
      rw [indicator_of_mem (show y ∈ Ioc (-1:ℝ) 0 from ⟨h, l.le⟩),
        indicator_of_notMem (show y ∉ Ioc (0:ℝ) 1 from fun m => by have := m.1; linarith)]
      simp [this]
    · rw [if_neg (not_lt.2 l.le), indicator_of_notMem (show y ∉ Ioc (-1:ℝ) 0 from fun m => not_lt.2 m.2 l)]
      rcases le_or_gt y 1 with u | u
      · rw [indicator_of_mem (show y ∈ Ioc (0:ℝ) 1 from ⟨l, u⟩)]; ring
      · have : dchi y = 0 := (dchi_out (by rw [abs_of_pos l]; linarith)).1
        rw [this, indicator_of_notMem (show y ∉ Ioc (0:ℝ) 1 from fun m => not_lt.2 m.2 u)]; simp
  have i : ∀ (c p q : ℝ), Integrable ((Ioc p q).indicator fun y => c * dchi y) := fun c p q =>
    (integrable_indicator_iff measurableSet_Ioc).2
      (((continuous_const.mul dc).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
  rw [e, integral_add (i _ _ _) (i _ _ _), integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc,
    integral_const_mul, integral_const_mul, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 0),
    ← intervalIntegral.integral_of_le (zero_le_one' ℝ),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => chi2_der y) (dc.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => chi2_der y) (dc.intervalIntegrable _ _)]
  norm_num [chi2]
  ring

/-- **The dissipation lower bound** (replaces Lemma 8 in section 5.8): along any Lipschitz curve sigma in (0,1),
D(Phi) >= integral of Phi(t,sigma t) sigma t J(t)^3/12 dt -/
theorem diss_curve (T : Test Φ L t1 t2 c) (nn : ∀ q, 0 ≤ Φ q) {σ : ℝ → ℝ} {Kσ : ℝ≥0}
    (σl : LipschitzWith Kσ σ) (σm : ∀ t ∈ Icc t1 t2, σ t ∈ Ioo (0:ℝ) 1) :
    ∫ t in Ioc t1 t2, Φ (t, σ t) * σ t * (jump g σ t)^3/12 ≤ Diss g Φ := by
  have v0 := v_pos C
  have t10 := T.t1pos
  have c0 := T.cpos
  obtain ⟨M, M0, hM⟩ := T.bd
  have Φc := T.lip.continuous
  have dz : ∀ q, q ∉ Icc t1 t2 ×ˢ Icc c (1 - c) → fderiv ℝ Φ q = 0 := fun q h => T.dzero h
  set K := Icc t1 t2 ×ˢ Icc c (1 - c) with hK
  have Kc : IsCompact K := T.isC
  have σc := σl.continuous
  set ε : ℕ → ℝ := fun n => 1/((n:ℝ)+1) with hε
  have εp : ∀ n, 0 < ε n := fun n => by positivity
  have εle : ∀ n, ε n ≤ 1 := fun n => by
    rw [hε]; dsimp only
    rw [div_le_one (by positivity)]
    have := Nat.cast_nonneg (α := ℝ) n; linarith
  have εlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set X : ℕ → ℝ × ℝ → ℝ := fun n q => chi2 ((q.2 - σ q.1)/ε n) with hX
  set Ψ : ℕ → ℝ × ℝ → ℝ := fun n q => Φ q * X n q with hΨ
  have Xc : ∀ n, Continuous (X n) := fun n => by
    have h : Continuous chi2 := chi2_lip.continuous
    exact h.comp ((continuous_snd.sub (σc.comp continuous_fst)).div_const _)
  have X01 : ∀ n q, 0 ≤ X n q ∧ X n q ≤ 1 := fun n q => chi2_01 _
  -- the tube functions are test functions
  have Ψl : ∀ n, ∃ L', LipschitzWith L' (Ψ n) := fun n => by
    obtain ⟨Lq, lq⟩ : ∃ Lq : ℝ≥0, LipschitzWith Lq (fun q : ℝ × ℝ => (q.2 - σ q.1)/ε n) := by
      have h : LipschitzWith (1 + Kσ) (fun q : ℝ × ℝ => q.2 - σ q.1) := by
        have a : LipschitzWith 1 (fun q : ℝ × ℝ => q.2) := LipschitzWith.prod_snd
        have b := σl.comp (LipschitzWith.prod_fst (α := ℝ) (β := ℝ))
        have := a.sub b
        rwa [mul_one] at this
      have s : LipschitzWith (Real.toNNReal (1/ε n)) (fun u : ℝ => u/ε n) := by
        refine LipschitzWith.of_dist_le_mul fun a b => ?_
        rw [Real.coe_toNNReal _ (one_div_pos.2 (εp n)).le, Real.dist_eq, Real.dist_eq, ← sub_div, abs_div,
          abs_of_pos (εp n)]
        exact le_of_eq (by ring)
      exact ⟨_, s.comp h⟩
    have lx := chi2_lip.comp lq
    refine ⟨Real.toNNReal (L + M * (4 * Lq)), LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    rw [Real.coe_toNNReal _ (add_nonneg L.coe_nonneg (mul_nonneg M0 (mul_nonneg (by norm_num) Lq.coe_nonneg)))]
    have h1 := T.lip.dist_le_mul a b
    have h2 := lx.dist_le_mul a b
    rw [Real.dist_eq] at h1 h2 ⊢
    push_cast at h2
    have e : Ψ n a - Ψ n b = (Φ a - Φ b) * X n a + Φ b * (X n a - X n b) := by rw [hΨ]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (X01 n a).1, add_mul]
    refine add_le_add ?_ ?_
    · exact (mul_le_of_le_one_right (abs_nonneg _) (X01 n a).2).trans h1
    · rw [mul_assoc]; exact mul_le_mul (hM b) h2 (abs_nonneg _) M0
  have TΨ : ∀ n, ∃ L', Test (Ψ n) L' t1 t2 c := fun n => by
    obtain ⟨L', l⟩ := Ψl n
    exact ⟨L', l, fun q h => by rw [hΨ]; simp only [T.out q h, zero_mul], T.t1pos, T.t12, T.cpos, T.chalf⟩
  -- the two parts of D(Psi)
  set A : ℕ → ℝ × ℝ → ℝ := fun n q => X n q * dint g Φ q with hA
  set G : ℝ × ℝ → ℝ := fun q => q.2 * (zval g q.1 q.2)^3/3 - deriv σ q.1 * (zval g q.1 q.2)^2/2 with hG
  set B : ℕ → ℝ × ℝ → ℝ := fun n q => Φ q * dchi ((q.2 - σ q.1)/ε n)/ε n * G q with hB
  have dσm : Measurable fun q : ℝ × ℝ => deriv σ q.1 := (measurable_deriv σ).comp measurable_fst
  have Gm : Measurable G := by
    have z := Zm C
    exact ((measurable_snd.mul (z.pow_const 3)).div_const 3).sub ((dσm.mul (z.pow_const 2)).div_const 2)
  have dc : Continuous dchi := by unfold dchi; fun_prop
  have Gbd : ∀ q ∈ K, |G q| ≤ (g 0)^3/3 + Kσ * (g 0)^2/2 := by
    intro q h
    have z0 := Z_nn C q.1 q.2
    have z1 := Z_le C q.1 q.2
    have q0 : 0 ≤ q.2 := c0.le.trans h.2.1
    have q1 : q.2 ≤ 1 := h.2.2.trans (by linarith)
    have ds : |deriv σ q.1| ≤ Kσ := by
      have := norm_deriv_le_of_lipschitz (x₀ := q.1) σl
      rwa [Real.norm_eq_abs] at this
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (by have := mul_nonneg q0 (pow_nonneg z0 3); linarith)]
      have := mul_le_mul q1 (pow_le_pow_left₀ z0 z1 3) (pow_nonneg z0 3) zero_le_one
      linarith
    · rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (zval g q.1 q.2)), abs_of_pos (two_pos (α := ℝ))]
      have := mul_le_mul ds (pow_le_pow_left₀ z0 z1 2) (sq_nonneg _) Kσ.coe_nonneg
      linarith
  have Ai : ∀ n, Integrable (A n) := fun n => by
    refine (dint_int C T).bdd_mul (c := 1) (Xc n).aestronglyMeasurable (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (X01 n q).1]; exact (X01 n q).2
  have Bi : ∀ n, Integrable (B n) := fun n => by
    have m : Measurable (B n) := by
      have a : Continuous fun q : ℝ × ℝ => Φ q * dchi ((q.2 - σ q.1)/ε n)/ε n :=
        (Φc.mul (dc.comp ((continuous_snd.sub (σc.comp continuous_fst)).div_const _))).div_const _
      exact a.measurable.mul Gm
    refine int_of Kc m.aestronglyMeasurable (M * 4/ε n * ((g 0)^3/3 + Kσ * (g 0)^2/2)) (fun q => ?_) fun q h => by
      rw [hB]; simp only [T.out q h, zero_mul, zero_div]
    have nn' : 0 ≤ (g 0)^3/3 + Kσ * (g 0)^2/2 :=
      add_nonneg (by positivity) (div_nonneg (mul_nonneg Kσ.coe_nonneg (sq_nonneg _)) two_pos.le)
    by_cases h : q ∈ K
    swap
    · rw [hB]; simp only [T.out q h, zero_mul, zero_div, abs_zero]
      exact mul_nonneg (div_nonneg (mul_nonneg M0 (by norm_num)) (εp n).le) nn'
    rw [hB]
    dsimp only
    rw [abs_mul, abs_div, abs_mul, abs_of_pos (εp n)]
    refine mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul (hM q) (dchi_bd _) (abs_nonneg _) M0) (εp n).le)
      (Gbd q h) (abs_nonneg _) (div_nonneg (mul_nonneg M0 (by norm_num)) (εp n).le)
  have split : ∀ n, Diss g (Ψ n) = (∫ q, A n q) + ∫ q, B n q := by
    intro n
    rw [← integral_add (Ai n) (Bi n)]
    refine integral_congr_ae ?_
    have σd : ∀ᵐ q : ℝ × ℝ, DifferentiableAt ℝ σ q.1 := by
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_fst.ae σl.ae_differentiableAt_real
    filter_upwards [T.lip.ae_differentiableAt (μ := volume), σd] with q dΦ ds
    have d1 : HasFDerivAt (fun q : ℝ × ℝ => (q.2 - σ q.1)/ε n)
        ((ε n)⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ - deriv σ q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) q := by
      have a : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q := hasFDerivAt_snd
      have f : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q := hasFDerivAt_fst
      have b := ds.hasDerivAt.comp_hasFDerivAt q f
      have h := (a.sub b).mul_const (ε n)⁻¹
      have e : (fun q : ℝ × ℝ => (q.2 - σ q.1)/ε n) = fun q => (q.2 - σ q.1) * (ε n)⁻¹ := by
        funext p; rw [div_eq_mul_inv]
      rw [e]; exact h
    have d2 := (chi2_der ((q.2 - σ q.1)/ε n)).comp_hasFDerivAt q d1
    have d3 : HasFDerivAt (Ψ n) (Φ q • (dchi ((q.2 - σ q.1)/ε n) • ((ε n)⁻¹ •
        (ContinuousLinearMap.snd ℝ ℝ ℝ - deriv σ q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)))
        + X n q • fderiv ℝ Φ q) q := dΦ.hasFDerivAt.mul d2
    have e1 : fderiv ℝ (Ψ n) q (1,0)
        = Φ q * (dchi ((q.2 - σ q.1)/ε n) * ((ε n)⁻¹ * (-deriv σ q.1))) + X n q * fderiv ℝ Φ q (1,0) := by
      rw [d3.fderiv]; simp
    have e2 : fderiv ℝ (Ψ n) q (0,1)
        = Φ q * (dchi ((q.2 - σ q.1)/ε n) * (ε n)⁻¹) + X n q * fderiv ℝ Φ q (0,1) := by
      rw [d3.fderiv]; simp
    have e0 : Ψ n q = Φ q * X n q := rfl
    simp only [hA, hB, hG, dint, e1, e2, e0]
    ring
  have ge : ∀ n, (∫ q, A n q) + (∫ q, B n q) ≤ Diss g Φ := by
    intro n
    obtain ⟨L', Tn⟩ := TΨ n
    obtain ⟨Ld, ld⟩ : ∃ Ld, LipschitzWith Ld (fun q => Φ q - Ψ n q) := ⟨_, T.lip.sub Tn.lip⟩
    have Td : Test (fun q => Φ q - Ψ n q) Ld t1 t2 c :=
      ⟨ld, fun q h => by simp only [T.out q h, Tn.out q h, sub_zero], T.t1pos, T.t12, T.cpos, T.chalf⟩
    have nnd : ∀ q, 0 ≤ Φ q - Ψ n q := fun q => by
      rw [hΨ]; exact sub_nonneg.2 (mul_le_of_le_one_right (nn q) (X01 n q).2)
    have pos := diss_nonneg C Td nnd
    have lin : Diss g (fun q => Φ q - Ψ n q) = Diss g Φ - Diss g (Ψ n) := by
      unfold Diss
      rw [← integral_sub (dint_int C T) (dint_int C Tn)]
      refine integral_congr_ae ?_
      filter_upwards [T.lip.ae_differentiableAt (μ := volume), Tn.lip.ae_differentiableAt (μ := volume)]
        with q a b
      have e : fderiv ℝ (fun q => Φ q - Ψ n q) q = fderiv ℝ Φ q - fderiv ℝ (Ψ n) q := fderiv_sub a b
      unfold dint
      rw [e]; simp only [_root_.sub_apply]; ring
    rw [← split n]; linarith
  -- A tends to 0
  have limA : Tendsto (fun n => ∫ q, A n q) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := volume) (F := A) (f := fun _ => (0:ℝ))
      (fun q => |dint g Φ q|) (fun n => (Ai n).aestronglyMeasurable) (dint_int C T).abs
      (fun n => ae_of_all _ fun q => by
        rw [hA]; dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (X01 n q).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (X01 n q).2)
      (by
        have off : ∀ᵐ q : ℝ × ℝ, q.2 ≠ σ q.1 := by
          rw [ae_iff, Measure.volume_eq_prod]
          have e : {q : ℝ × ℝ | ¬q.2 ≠ σ q.1} = {q : ℝ × ℝ | q.2 = σ q.1} := by ext; simp
          have m : MeasurableSet {q : ℝ × ℝ | q.2 = σ q.1} :=
            (isClosed_eq continuous_snd (σc.comp continuous_fst)).measurableSet
          rw [e, Measure.prod_apply m]
          refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun t => ?_)
          have e2 : Prod.mk t ⁻¹' {q : ℝ × ℝ | q.2 = σ q.1} = {σ t} := by ext; simp
          simp only [e2, Pi.zero_apply, Real.volume_singleton]
        filter_upwards [off] with q h
        have d : 0 < |q.2 - σ q.1| := abs_pos.2 (sub_ne_zero.2 h)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [εlim.eventually_lt_const d] with n hn
        have : 1 ≤ |(q.2 - σ q.1)/ε n| := by
          rw [abs_div, abs_of_pos (εp n), le_div_iff₀ (εp n), one_mul]; exact hn.le
        rw [hA]; simp only [hX, (dchi_out this).2, zero_mul])
    rwa [integral_zero] at this
  -- B tends to the curve integral
  set Kk : ℕ → ℝ × ℝ → ℝ := fun n p =>
    Φ (p.1, σ p.1 + ε n * p.2) * dchi p.2 * G (p.1, σ p.1 + ε n * p.2) with hKk
  have Km : ∀ n, Measurable (Kk n) := fun n => by
    have a : Continuous fun p : ℝ × ℝ => (p.1, σ p.1 + ε n * p.2) :=
      continuous_fst.prodMk ((σc.comp continuous_fst).add (continuous_const.mul continuous_snd))
    exact (((Φc.comp a).mul (dc.comp continuous_snd)).measurable).mul (Gm.comp a.measurable)
  set Kbox := Icc t1 t2 ×ˢ Icc (-1:ℝ) 1 with hKbox
  have boxc : IsCompact Kbox := isCompact_Icc.prod isCompact_Icc
  set Bd := M * 4 * ((g 0)^3/3 + Kσ * (g 0)^2/2) with hBd
  have nnG : 0 ≤ (g 0)^3/3 + Kσ * (g 0)^2/2 :=
    add_nonneg (by positivity) (div_nonneg (mul_nonneg Kσ.coe_nonneg (sq_nonneg _)) two_pos.le)
  have Kz : ∀ n p, p ∉ Kbox → Kk n p = 0 := by
    intro n p h
    by_cases a : p.1 ∈ Icc t1 t2
    · have : 1 ≤ |p.2| := by
        by_contra c
        push Not at c
        exact h ⟨a, (abs_lt.1 c).1.le, (abs_lt.1 c).2.le⟩
      rw [hKk]; simp only [(dchi_out this).1, mul_zero, zero_mul]
    · have : Φ (p.1, σ p.1 + ε n * p.2) = 0 := T.out _ fun m => a m.1
      rw [hKk]; simp only [this, zero_mul]
  have Kb : ∀ n p, |Kk n p| ≤ Kbox.indicator (fun _ => Bd) p := by
    intro n p
    by_cases h : p ∈ Kbox
    swap
    · rw [Kz n p h, indicator_of_notMem h, abs_zero]
    rw [indicator_of_mem h, hKk, hBd]
    dsimp only
    by_cases m : (p.1, σ p.1 + ε n * p.2) ∈ K
    swap
    · rw [T.out _ m]; simp only [zero_mul, abs_zero]; exact mul_nonneg (mul_nonneg M0 (by norm_num)) nnG
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hM _) (dchi_bd _) (abs_nonneg _) M0) (Gbd _ m) (abs_nonneg _)
      (mul_nonneg M0 (by norm_num))
  have ind : Integrable (Kbox.indicator fun _ => Bd) :=
    (integrable_indicator_iff boxc.measurableSet).2 (integrableOn_const boxc.measure_lt_top.ne)
  have Ki : ∀ n, Integrable (Kk n) := fun n =>
    ind.mono' (Km n).aestronglyMeasurable (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact Kb n p)
  have sub : ∀ n, ∫ q, B n q = ∫ p, Kk n p := by
    intro n
    rw [Measure.volume_eq_prod, integral_prod _ (Measure.volume_eq_prod ℝ ℝ ▸ Bi n),
      integral_prod _ (Measure.volume_eq_prod ℝ ℝ ▸ Ki n)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    have e : (fun y => Kk n (t, y)) = fun y => (fun x => ε n * B n (t, x)) (σ t + ε n * y) := by
      funext y
      have : (σ t + ε n * y - σ t)/ε n = y := by field_simp [(εp n).ne']; ring
      simp only [hKk, hB, this]
      field_simp [(εp n).ne']
    rw [e, Measure.integral_comp_mul_left (fun z => (fun x => ε n * B n (t, x)) (σ t + z)) (ε n),
      integral_add_left_eq_self (fun x => ε n * B n (t, x)) (σ t), integral_const_mul,
      abs_of_pos (inv_pos.2 (εp n)), smul_eq_mul, inv_mul_cancel_left₀ (εp n).ne']
  set zl : ℝ → ℝ := fun t => Pv g t (ymin g t (σ t)) with hzl
  set zr : ℝ → ℝ := fun t => Pv g t (ymax g t (σ t)) with hzr
  set W : ℝ × ℝ → ℝ := fun p => if p.2 < 0 then zl p.1 else zr p.1 with hW
  set K0 : ℝ × ℝ → ℝ := fun p => Φ (p.1, σ p.1) * dchi p.2 *
    (σ p.1 * (W p)^3/3 - deriv σ p.1 * (W p)^2/2) with hK0
  have lim0 : ∀ᵐ p : ℝ × ℝ, Tendsto (fun n => Kk n p) atTop (𝓝 (K0 p)) := by
    have ne0 : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 := by
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_snd.ae
        (show ∀ᵐ y : ℝ, y ≠ 0 by rw [ae_iff]; simp)
    filter_upwards [ne0] with p hp
    obtain ⟨t, y⟩ := p
    have xl : Tendsto (fun n => σ t + ε n * y) atTop (𝓝 (σ t)) := by
      simpa using (εlim.mul_const y).const_add (σ t)
    have Φl : Tendsto (fun n => Φ (t, σ t + ε n * y)) atTop (𝓝 (Φ (t, σ t))) :=
      (Φc.tendsto _).comp (tendsto_const_nhds.prodMk_nhds xl)
    by_cases ht : t ∈ Icc t1 t2
    swap
    · have z : ∀ x, Φ (t, x) = 0 := fun x => T.out _ fun m => ht m.1
      have : K0 (t, y) = 0 := by rw [hK0]; simp only [z, zero_mul]
      rw [this]
      exact tendsto_const_nhds.congr fun n => by rw [hKk]; simp only [z, zero_mul]
    have tp : 0 < t := t10.trans_le ht.1
    have s := σm t ht
    have zlim : Tendsto (fun n => zval g t (σ t + ε n * y)) atTop (𝓝 (W (t, y))) := by
      rcases lt_or_gt_of_ne hp with h | h
      · have w : W (t, y) = zl t := by rw [hW]; exact if_pos h
        rw [w]
        refine (Z_left C tp s.1 s.2).comp (tendsto_nhdsWithin_iff.2 ⟨xl, Eventually.of_forall fun n => ?_⟩)
        have := mul_neg_of_pos_of_neg (εp n) h
        exact show σ t + ε n * y < σ t by linarith
      · have w : W (t, y) = zr t := by rw [hW]; exact if_neg (not_lt.2 h.le)
        rw [w]
        refine (Z_right C tp s.1 s.2).comp (tendsto_nhdsWithin_iff.2 ⟨xl, Eventually.of_forall fun n => ?_⟩)
        have := mul_pos (εp n) h
        exact show σ t < σ t + ε n * y by linarith
    exact (Φl.mul_const (dchi y)).mul (((xl.mul (zlim.pow 3)).div_const 3).sub
      (((zlim.pow 2).const_mul (deriv σ t)).div_const 2))
  have limB : Tendsto (fun n => ∫ q, B n q) atTop (𝓝 (∫ p, K0 p)) := by
    simp only [sub]
    exact tendsto_integral_of_dominated_convergence _ (fun n => (Km n).aestronglyMeasurable) ind
      (fun n => ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact Kb n p) lim0
  have K0i : Integrable K0 := by
    refine ind.mono' (aestronglyMeasurable_of_tendsto_ae atTop (fun n => (Km n).aestronglyMeasurable) lim0) ?_
    filter_upwards [lim0] with p h
    exact le_of_tendsto' h.norm fun n => by rw [Real.norm_eq_abs]; exact Kb n p
  have val : ∫ p, K0 p = ∫ t in Ioc t1 t2, Φ (t, σ t) * σ t * (jump g σ t)^3/12 := by
    rw [Measure.volume_eq_prod, integral_prod _ (Measure.volume_eq_prod ℝ ℝ ▸ K0i)]
    have inner : ∀ t, ∫ y, K0 (t, y) = Φ (t, σ t) * ((σ t * (zl t)^3/3 - deriv σ t * (zl t)^2/2)
        - (σ t * (zr t)^3/3 - deriv σ t * (zr t)^2/2)) := by
      intro t
      have e : (fun y => K0 (t, y)) = fun y => Φ (t, σ t) * (dchi y *
          (if y < 0 then σ t * (zl t)^3/3 - deriv σ t * (zl t)^2/2
            else σ t * (zr t)^3/3 - deriv σ t * (zr t)^2/2)) := by
        funext y
        simp only [hK0, hW]
        split_ifs <;> ring
      rw [e, integral_const_mul, dchi_split _ _ 0]
    simp only [inner]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc t1 t2) (fun t h => by
      rw [T.out (t, σ t) fun m => h m.1, zero_mul]), integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have ne2 : ∀ᵐ t : ℝ, t ≠ t2 := by rw [ae_iff]; simp
    filter_upwards [rh_ae C σl T.t1pos T.t12 σm, ne2] with t rh ne ht
    have ht' : t ∈ Ioo t1 t2 := ⟨ht.1, lt_of_le_of_ne ht.2 ne⟩
    have j : jump g σ t = zl t - zr t := rfl
    by_cases same : ymin g t (σ t) = ymax g t (σ t)
    · have e : zl t = zr t := by rw [hzl, hzr]; dsimp only; rw [same]
      rw [j, e]; ring
    have r := rh ht' same
    rw [j, r]; simp only [hzl, hzr]; ring
  rw [← val]
  have := le_of_tendsto' (limA.add limB) ge
  rwa [zero_add] at this

end cost

/-! ## The birth window: what section 5.8 starts from -/

theorem birth_window {g1 g2 g3 : ℝ → ℝ} (C : C3 g g1 g2 g3) {y0 t0 x0 d : ℝ} (B : Birth g g1 y0 t0 x0 d) :
    ∃ t2 c0 c1 : ℝ, ∃ σ : ℝ → ℝ, t0 < t2 ∧ 0 < c0 ∧ 0 < c1 ∧ LipschitzWith (g 0).toNNReal σ ∧ σ t0 = x0 ∧
      (∀ t ∈ Icc t0 t2, σ t ∈ Icc c0 (1 - c0)) ∧ (∀ t, x0 ≤ σ t) ∧
      (∀ t ∈ Ioc t0 t2, c1 * sqrt (t - t0) ≤ jump g σ t ∧
        Tendsto (zval g t) (𝓝[<] σ t) (𝓝 (Pv g t (ymin g t (σ t)))) ∧
        Tendsto (zval g t) (𝓝[>] σ t) (𝓝 (Pv g t (ymax g t (σ t))))) := by
  have C2' := C.toC2
  have C1' := C.toC1
  have Cc := C.toCost
  have tp := B.t_pos
  have v0 := v_pos Cc
  have x0p := B.x_pos C2'
  have x01 := B.x_lt C2'
  obtain ⟨S, Se, Sm, Sd⟩ := lemma11 C2' B
  obtain ⟨τ0, c1, τ00, c10, js⟩ := jump_size C B
  set s0 := sqrt x0 with hs0
  have s00 : 0 < s0 := sqrt_pos.2 x0p
  have s01 : s0 < 1 := by
    calc sqrt x0 < sqrt 1 := sqrt_lt_sqrt x0p.le x01
      _ = 1 := sqrt_one
  set T2 := t0 + (1 - s0)/g 0 with hT2
  have T2l : t0 < T2 := lt_add_of_pos_right _ (div_pos (by linarith) v0)
  set t2 := min T2 (t0 + τ0) with ht2
  have t2l : t0 < t2 := lt_min T2l (by linarith)
  have sub : ∀ t ∈ Icc t0 t2, t ∈ Icc t0 T2 := fun t ht => ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  set cl : ℝ → ℝ := fun t => max t0 (min t t2) with hcl
  have clm : ∀ t, cl t ∈ Icc t0 t2 := fun t => ⟨le_max_left _ _, max_le t2l.le (min_le_right _ _)⟩
  have clid : ∀ t ∈ Icc t0 t2, cl t = t := fun t ht => by
    simp only [hcl]; rw [min_eq_left ht.2, max_eq_right ht.1]
  have cll : LipschitzWith 1 cl := (LipschitzWith.id.min_const t2).const_max t0
  have Sr : ∀ t ∈ Icc t0 t2, s0 ≤ S t ∧ S t ≤ (1 + s0)/2 := by
    intro t ht
    have h := (Sd t0 ⟨le_rfl, T2l.le⟩ t (sub t ht) ht.1).1
    rw [Se] at h
    refine ⟨by linarith, ?_⟩
    rcases eq_or_lt_of_le ht.1 with e | l
    · rw [← e, Se]; linarith
    · exact (Sm t ⟨l, (sub t ht).2⟩).2.1
  set σ : ℝ → ℝ := fun t => (S (cl t))^2 with hσ
  set c0 := min x0 (1 - ((1 + s0)/2)^2) with hc0
  have h1 : ((1 + s0)/2)^2 < 1 := pow_lt_one₀ (by linarith) (by linarith) two_ne_zero
  have c00 : 0 < c0 := lt_min x0p (by linarith)
  have lo : ∀ t, x0 ≤ σ t := fun t => by
    have := pow_le_pow_left₀ s00.le (Sr _ (clm t)).1 2
    rwa [hs0, sq_sqrt x0p.le] at this
  have rng : ∀ t, σ t ∈ Icc c0 (1 - c0) := by
    intro t
    obtain ⟨a, b⟩ := Sr _ (clm t)
    have up : σ t ≤ ((1 + s0)/2)^2 := pow_le_pow_left₀ (s00.le.trans a) b 2
    exact ⟨(min_le_left _ _).trans (lo t), up.trans (by have := min_le_right x0 (1 - ((1 + s0)/2)^2); linarith)⟩
  have σl : LipschitzWith (g 0).toNNReal σ := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Real.coe_toNNReal _ v0.le, Real.dist_eq, Real.dist_eq]
    have key : ∀ p q, p ∈ Icc t0 t2 → q ∈ Icc t0 t2 → p ≤ q → |(S q)^2 - (S p)^2| ≤ g 0 * |q - p| := by
      intro p q hp hq pq
      obtain ⟨d0, d1⟩ := Sd p (sub p hp) q (sub q hq) pq
      have A := Sr p hp
      have B' := Sr q hq
      have sum : S q + S p ≤ 2 := by linarith [A.2, B'.2]
      have sum0 : 0 ≤ S q + S p := by linarith [A.1, B'.1]
      rw [sq_sub_sq, abs_mul, abs_of_nonneg sum0, abs_of_nonneg d0, abs_of_nonneg (sub_nonneg.2 pq)]
      have := mul_le_mul sum d1 d0 zero_le_two
      linarith
    have l := cll.dist_le_mul a b
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at l
    refine le_trans ?_ (mul_le_mul_of_nonneg_left l v0.le)
    rcases le_total (cl a) (cl b) with h | h
    · rw [abs_sub_comm, abs_sub_comm (cl a)]; exact key _ _ (clm a) (clm b) h
    · exact key _ _ (clm b) (clm a) h
  refine ⟨t2, c0, c1, σ, t2l, c00, c10, σl, ?_, fun t _ => rng t, lo, fun t ht => ?_⟩
  · have m : t0 ∈ Icc t0 t2 := ⟨le_rfl, t2l.le⟩
    simp only [hσ, clid t0 m, Se]; exact sq_sqrt x0p.le
  have m : t ∈ Icc t0 t2 := ⟨ht.1.le, ht.2⟩
  have tt : 0 < t := tp.trans ht.1
  have r := rng t
  have σ0 : 0 < σ t := c00.trans_le r.1
  have σ1 : σ t < 1 := r.2.trans_lt (by linarith)
  have e : σ t = (S t)^2 := by simp only [hσ, clid t m]
  obtain ⟨_, _, a, b⟩ := Sm t ⟨ht.1, (sub t m).2⟩
  rw [← e] at a b
  refine ⟨?_, Z_left Cc tt σ0 σ1, Z_right Cc tt σ0 σ1⟩
  have τp : 0 < t - t0 := sub_pos.2 ht.1
  have τle : t - t0 ≤ τ0 := by have := ht.2.trans (min_le_right T2 (t0 + τ0)); linarith
  exact js (t - t0) τp τle t ⟨by linarith, by linarith⟩ (σ t) σ0 σ1.le _ _ (isMin_ymin Cc tt σ0.le σ1.le)
    (isMin_ymax Cc tt σ0.le σ1.le) a b

end PLAN

#print axioms PLAN.diss_nonneg
#print axioms PLAN.rh_ae
#print axioms PLAN.diss_curve
#print axioms PLAN.birth_window
