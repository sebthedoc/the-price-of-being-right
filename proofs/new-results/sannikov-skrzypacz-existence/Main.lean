import Mathlib

/-!
# Stationary linear equilibria of the Sannikov-Skrzypacz trading model exist for every N >= 3

Source: Sannikov and Skrzypacz, "Dynamic Trading: Price Inertia and Front-Running",
version of 7 December 2016, equations (15) and (16), Proposition 3.

Main result: `exists_stationary_linear_equilibrium` at the end of the file. It gives `P`, `Q`, `A_i`
solving (15), (16) with `p_i < 0`, `q_ii > 0` and the spectral conditions, for every `r > 0`.
Proposition 3 of the article (such a solution is an equilibrium) is not formalised.

Parts: homotopy lemma; Stein inequality; a family of systems in `d in [0,1]` with (15), (16) at
`d = 0` and the static double auction at `d = 1`; identities at a zero; bounds; Lyapunov matrices;
closed description of the domain and compactness; the static end; existence.
-/

set_option linter.all false
noncomputable section
open Finset Matrix
open scoped ContDiff Topology
/-! ## The homotopy lemma

A replacement for the invariance of the Brouwer degree: the integral
`I(d) = ∫ χ(d,x) φ(F(d,x)) det D_x F(d,x) dx` does not depend on `d`. -/

section Homotopy

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

namespace B53Homotopy

variable {n : ℕ}

/-- The determinant as a continuous alternating form. -/
def detForm (n : ℕ) : (Fin n → ℝ) [⋀^Fin n]→L[ℝ] ℝ :=
  { toMultilinearMap := (Matrix.detRowAlternating (R := ℝ) (n := Fin n)).toMultilinearMap
    cont := by
      change Continuous fun v : Fin n → Fin n → ℝ => Matrix.det (Matrix.of v)
      exact Continuous.matrix_det (by
        refine continuous_matrix fun i j => ?_
        exact (continuous_apply j).comp (continuous_apply i))
    map_eq_zero_of_eq' := fun v i j h hij =>
      (Matrix.detRowAlternating (R := ℝ) (n := Fin n)).map_eq_zero_of_eq v h hij }

lemma detForm_apply (v : Fin n → Fin n → ℝ) : detForm n v = Matrix.det (Matrix.of v) := rfl

lemma detForm_clm (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    detForm n (fun j => L (Pi.single j 1)) = L.det := by
  have h : (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).det
      = (LinearMap.toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))).det :=
    (LinearMap.det_toMatrix' _).symm
  rw [ContinuousLinearMap.det, h, detForm_apply, ← Matrix.det_transpose]
  congr 1

/-- The `x`-derivative. -/
def Dx (F : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (z : ℝ × (Fin n → ℝ)) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ))

lemma hasFDerivAt_slice {F : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} (hF : ContDiff ℝ ∞ F) (d : ℝ)
    (x : Fin n → ℝ) : HasFDerivAt (fun x => F (d, x)) (Dx F (d, x)) x := by
  have h := ((hF.differentiable (by simp)) (d, x)).hasFDerivAt
  exact h.comp x (hasFDerivAt_prodMk_right d x)

/-- **The homotopy lemma.** `F` smooth, `U` open, the zeros of `F` in `U` with `d ∈ [0,1]` form a
compact set, at `d = 1` there is exactly one such zero and the `x`-derivative there is injective.
Then there is a zero in `U` at `d = 0`. -/
theorem exists_zero_at_zero (F : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (hF : ContDiff ℝ ∞ F)
    (U : Set (ℝ × (Fin n → ℝ))) (hU : IsOpen U)
    (hK : IsCompact {z | z ∈ U ∧ z.1 ∈ Icc (0:ℝ) 1 ∧ F z = 0})
    (x1 : Fin n → ℝ) (h1U : (1, x1) ∈ U) (h10 : F (1, x1) = 0)
    (huniq : ∀ x, (1, x) ∈ U → F (1, x) = 0 → x = x1)
    (hinj : Function.Injective (Dx F (1, x1))) :
    ∃ x, (0, x) ∈ U ∧ F (0, x) = 0 := by
  set K := {z | z ∈ U ∧ z.1 ∈ Icc (0:ℝ) 1 ∧ F z = 0} with hKdef
  -- cut-off function
  obtain ⟨L, hLc, hKL, hLU⟩ := exists_compact_between hK hU (fun z hz => hz.1)
  obtain ⟨χ, hχs, hχr, hχ⟩ : ∃ χ : ℝ × (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ χ ∧
      range χ ⊆ Icc 0 1 ∧ (tsupport χ ⊆ L ∧ χ =ᶠ[𝓝ˢ K] 1) := by
    obtain ⟨f, hf0, hf1, hf01⟩ := exists_contMDiffMap_zero_one_of_isClosed
      (modelWithCornersSelf ℝ (ℝ × (Fin n → ℝ))) (n := (⊤ : ℕ∞))
      (s := (interior L)ᶜ) (t := closure (thickening 0 K) ∪ K) (isOpen_interior.isClosed_compl)
      (isClosed_closure.union hK.isClosed) (by
        rw [thickening_of_nonpos le_rfl, closure_empty, empty_union]
        exact disjoint_compl_left_iff_subset.2 hKL)
    obtain ⟨V, hVo, hKV, hVc, hVL⟩ : ∃ V, IsOpen V ∧ K ⊆ V ∧ IsCompact (closure V) ∧
        closure V ⊆ interior L := by
      obtain ⟨M, hMc, hKM, hML⟩ := exists_compact_between hK isOpen_interior hKL
      refine ⟨interior M, isOpen_interior, hKM, ?_, ?_⟩
      · exact hMc.of_isClosed_subset isClosed_closure
          (closure_minimal interior_subset hMc.isClosed)
      · exact (closure_minimal interior_subset hMc.isClosed).trans hML
    obtain ⟨g, hg0, hg1, hg01⟩ := exists_contMDiffMap_zero_one_of_isClosed
      (modelWithCornersSelf ℝ (ℝ × (Fin n → ℝ))) (n := (⊤ : ℕ∞))
      (s := (interior L)ᶜ) (t := closure V) (isOpen_interior.isClosed_compl) isClosed_closure
      (disjoint_compl_left_iff_subset.2 hVL)
    refine ⟨g, contMDiff_iff_contDiff.1 g.contMDiff, ?_, ?_, ?_⟩
    · rintro _ ⟨z, rfl⟩; exact hg01 z
    · refine closure_minimal (fun z hz => ?_) hLc.isClosed
      by_contra h
      exact hz (hg0 (fun h' => h (interior_subset h')))
    · have : V ∈ 𝓝ˢ K := hVo.mem_nhdsSet.2 hKV
      filter_upwards [this] with z hz
      exact hg1 (subset_closure hz)
  obtain ⟨hχL, hχ1⟩ := hχ
  have hχc : HasCompactSupport χ := hLc.of_isClosed_subset (isClosed_tsupport _) hχL
  have hχU : tsupport χ ⊆ U := hχL.trans hLU
  -- `F` is bounded away from zero where `χ` varies
  set C := tsupport (fderiv ℝ χ) ∩ (Icc (0:ℝ) 1 ×ˢ (univ : Set (Fin n → ℝ))) with hC
  have hCc : IsCompact C :=
    (hχc.fderiv ℝ).isCompact.inter_right (isClosed_Icc.prod isClosed_univ)
  have hCF : ∀ z ∈ C, F z ≠ 0 := by
    rintro z ⟨hz, hzI, -⟩ h0
    have hzK : z ∈ K := ⟨hχU (tsupport_fderiv_subset ℝ hz), hzI, h0⟩
    have h1 : χ =ᶠ[𝓝 z] fun _ => (1:ℝ) := hχ1.filter_mono (nhds_le_nhdsSet hzK)
    have h2 : fderiv ℝ χ =ᶠ[𝓝 z] 0 := by
      filter_upwards [h1.eventuallyEq_nhds] with y hy
      rw [Filter.EventuallyEq.fderiv_eq hy, fderiv_const_apply]
      rfl
    exact (notMem_tsupport_iff_eventuallyEq.2 h2) hz
  obtain ⟨ε0, hε0, hε0C⟩ : ∃ ε0 > 0, ∀ z ∈ C, ε0 ≤ ‖F z‖ := by
    rcases C.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun z hz => by rw [h] at hz; exact hz.elim⟩
    · obtain ⟨z0, hz0, hmin⟩ := hCc.exists_isMinOn h hF.continuous.norm.continuousOn
      exact ⟨‖F z0‖, norm_pos_iff.2 (hCF z0 hz0), fun z hz => hmin hz⟩
  -- the local diffeomorphism at `d = 1`
  set f1 : (Fin n → ℝ) → (Fin n → ℝ) := fun x => F (1, x) with hf1
  have hf1s : ContDiff ℝ ∞ f1 := hF.comp (contDiff_const.prodMk contDiff_id)
  have hD : ∀ x, HasFDerivAt f1 (Dx F (1, x)) x := fun x => hasFDerivAt_slice hF 1 x
  have hDc : Continuous fun x => Dx F (1, x) := by
    have h := hf1s.continuous_fderiv (by simp)
    have e : fderiv ℝ f1 = fun x => Dx F (1, x) := funext fun x => (hD x).fderiv
    rwa [e] at h
  have hdet1 : (Dx F (1, x1)).det ≠ 0 := by
    intro h
    have := LinearMap.bot_lt_ker_of_det_eq_zero h
    rw [LinearMap.ker_eq_bot.2 (by exact hinj)] at this
    exact lt_irrefl _ this
  set e := (LinearEquiv.ofInjectiveEndo (Dx F (1, x1) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    hinj).toContinuousLinearEquiv with he
  have hstrict : HasStrictFDerivAt f1 (e : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) x1 := by
    have h := (hf1s.contDiffAt (x := x1)).hasStrictFDerivAt' (hD x1) (by simp)
    have h2 : (e : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = Dx F (1, x1) := by
      ext v; rfl
    rwa [h2]
  set Φ := hstrict.toOpenPartialHomeomorph f1 with hΦ
  have hΦf : (Φ : (Fin n → ℝ) → (Fin n → ℝ)) = f1 := hstrict.toOpenPartialHomeomorph_coe
  have hx1Φ : x1 ∈ Φ.source := hstrict.mem_toOpenPartialHomeomorph_source
  -- a ball around `x1` on which `χ(1,·) = 1` and the determinant keeps its sign
  have hchi : ∀ᶠ x in 𝓝 x1, χ (1, x) = 1 := by
    have hx1K : (1, x1) ∈ K := ⟨h1U, ⟨zero_le_one, le_rfl⟩, h10⟩
    have h1 : χ =ᶠ[𝓝 ((1:ℝ), x1)] fun _ => (1:ℝ) := hχ1.filter_mono (nhds_le_nhdsSet hx1K)
    exact (continuous_const.prodMk continuous_id).continuousAt.eventually h1
  have hsign : ∀ᶠ x in 𝓝 x1, 0 < (Dx F (1, x)).det * (Dx F (1, x1)).det := by
    have hc : Continuous fun x => (Dx F (1, x)).det * (Dx F (1, x1)).det :=
      (ContinuousLinearMap.continuous_det.comp hDc).mul continuous_const
    exact hc.continuousAt.eventually (lt_mem_nhds (mul_self_pos.2 hdet1))
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff_ball.1
    ((hchi.and hsign).and (Φ.open_source.eventually_mem hx1Φ))
  set V := ball x1 r with hV
  -- away from `V`, `F(1,·)` is bounded away from zero on the support of `χ`
  set C1 := {x | (1, x) ∈ tsupport χ ∧ x ∉ V} with hC1
  have hC1c : IsCompact C1 := by
    have h1 : IsCompact {x : Fin n → ℝ | (1, x) ∈ tsupport χ} := by
      refine (hχc.isCompact.image continuous_snd).of_isClosed_subset
        ((isClosed_tsupport χ).preimage (continuous_const.prodMk continuous_id)) ?_
      intro x hx
      exact ⟨(1, x), hx, rfl⟩
    exact h1.inter_right isOpen_ball.isClosed_compl
  obtain ⟨ε1, hε1, hε1C⟩ : ∃ ε1 > 0, ∀ x ∈ C1, ε1 ≤ ‖f1 x‖ := by
    rcases C1.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun z hz => by rw [h] at hz; exact hz.elim⟩
    · obtain ⟨z0, hz0, hmin⟩ := hC1c.exists_isMinOn h hf1s.continuous.norm.continuousOn
      refine ⟨‖f1 z0‖, norm_pos_iff.2 fun h0 => ?_, fun z hz => hmin hz⟩
      have := huniq z0 (hχU hz0.1) h0
      exact hz0.2 (this ▸ mem_ball_self hr)
  -- the image of `V` contains a ball around zero
  have himg : f1 '' V ∈ 𝓝 (0 : Fin n → ℝ) := by
    have h := Φ.image_mem_nhds hx1Φ (ball_mem_nhds x1 hr)
    rw [hΦf] at h
    have h0 : f1 x1 = 0 := h10
    rwa [h0] at h
  obtain ⟨ε2, hε2, hε2V⟩ := Metric.mem_nhds_iff.1 himg
  -- the proof for a given small `ε`
  have main : ∀ ε, 0 < ε → ε ≤ ε0 → ε ≤ ε1 → ε ≤ ε2 →
      ∃ x, (0, x) ∈ tsupport χ ∧ ‖F (0, x)‖ < ε := by
    intro ε hε h0 h1 h2
    let bump : ContDiffBump (0 : Fin n → ℝ) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
    set φ : (Fin n → ℝ) → ℝ := bump.normed volume with hφ
    have hφs : ContDiff ℝ ∞ φ := bump.contDiff_normed
    have hφ0 : ∀ y, φ y ≠ 0 → ‖y‖ < ε := by
      intro y hy
      have : y ∈ Function.support φ := hy
      rw [hφ, bump.support_normed_eq, mem_ball_zero_iff] at this
      exact this
    have hφ1 : ∫ y, φ y = 1 := bump.integral_normed
    -- the form and its pull-back
    set om : (Fin n → ℝ) → (Fin n → ℝ) [⋀^Fin n]→L[ℝ] ℝ := fun y => φ y • detForm n with hom
    have hωs : ContDiff ℝ ∞ om := hφs.smul contDiff_const
    have hom0 : ∀ y, extDeriv om y = 0 := by
      intro y
      ext v
      have hdep : ¬ LinearIndependent ℝ v := by
        intro h
        have := h.fintype_card_le_finrank
        simp at this
      simpa using (extDeriv om y).toAlternatingMap.map_linearDependent v hdep
    set η : ℝ × (Fin n → ℝ) → (ℝ × (Fin n → ℝ)) [⋀^Fin n]→L[ℝ] ℝ :=
      fun z => (om (F z)).compContinuousLinearMap (fderiv ℝ F z) with hη
    have hηd : ∀ z, extDeriv η z = 0 := by
      intro z
      have h := extDeriv_pullback (𝕜 := ℝ) (f := F) (x := z) (r := ∞)
        ((hωs.differentiable (by simp)) (F z)) hF.contDiffAt
        (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
      rw [hη, h, hom0]
      ext v
      simp
    set v : Fin (n+1) → ℝ × (Fin n → ℝ) :=
      Fin.cons (1, 0) (fun j => (0, Pi.single j 1)) with hv
    set g : Fin (n+1) → ℝ × (Fin n → ℝ) → ℝ := fun i z => η z (i.removeNth v) with hg
    have hval : ∀ z (w : Fin n → ℝ × (Fin n → ℝ)),
        η z w = φ (F z) * detForm n (fun j => fderiv ℝ F z (w j)) := by
      intro z w
      simp [hη, hom, ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def]
    have hdF : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
    have hdFs : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
    have hgs : ∀ i, ContDiff ℝ 1 (g i) := by
      intro i
      have e : g i = fun z => φ (F z) * detForm n (fun j => fderiv ℝ F z (i.removeNth v j)) :=
        funext fun z => hval z _
      rw [e]
      refine ((hφs.comp hF).of_le (by exact_mod_cast le_top)).mul ?_
      have : ContDiff ℝ 1 (fun z (j : Fin n) => fderiv ℝ F z (i.removeNth v j)) :=
        contDiff_pi.2 fun j => (hdFs.of_le (by exact_mod_cast le_top)).clm_apply contDiff_const
      exact ((detForm n).toContinuousMultilinearMap.contDiff (n := 1)).comp this
    -- the closedness of the pulled back form
    have hdiv : ∀ z, ∑ i : Fin (n+1), (-1 : ℝ) ^ i.val * fderiv ℝ (g i) z (v i) = 0 := by
      intro z
      have hηdiff : DifferentiableAt ℝ η z := by
        have h1 : DifferentiableAt ℝ (fun z => om (F z)) z :=
          ((hωs.differentiable (by simp)) (F z)).comp z ((hF.differentiable (by simp)) z)
        exact h1.continuousAlternatingMapCompContinuousLinearMap
          ((hdFs.differentiable (by simp)) z)
      have h := extDeriv_apply hηdiff v
      rw [hηd z] at h
      simpa using h.symm
    have h0n : ∀ z, g 0 z = φ (F z) * (Dx F z).det := by
      intro z
      have e : (0 : Fin (n+1)).removeNth v = fun j => (0, Pi.single j 1) := by
        funext j; simp [hv, Fin.removeNth]
      rw [hg]
      simp only [e, hval, ← detForm_clm]
      rfl
    have hg0 : ∀ i z, φ (F z) = 0 → g i z = 0 := by
      intro i z h
      simp only [hg, hval, h, zero_mul]
    -- the integral
    set I : ℝ → ℝ := fun d => ∫ x, χ (d, x) * g 0 (d, x) with hI
    have hχ1' : ContDiff ℝ 1 χ := hχs.of_le (by exact_mod_cast le_top)
    set h : ℝ × (Fin n → ℝ) → ℝ := fun z => χ z * g 0 z with hhdef
    have hhs : ContDiff ℝ 1 h := hχ1'.mul (hgs 0)
    have hhc : HasCompactSupport h := hχc.mul_right
    have slice : ∀ (f : ℝ × (Fin n → ℝ) → ℝ), Continuous f → HasCompactSupport f →
        ∀ d, Integrable fun x => f (d, x) := by
      intro f hf hfc d
      refine (hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact
        (hfc.isCompact.image continuous_snd) fun x hx => ?_
      exact ⟨(d, x), subset_tsupport _ hx, rfl⟩
    have hdh : Continuous fun z => fderiv ℝ h z ((1:ℝ), (0 : Fin n → ℝ)) :=
      (hhs.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hdhc : HasCompactSupport fun z => fderiv ℝ h z ((1:ℝ), (0 : Fin n → ℝ)) :=
      hhc.fderiv_apply ℝ _
    obtain ⟨Cb, hCb⟩ := hdh.bounded_above_of_compact_support hdhc
    have hIderiv : ∀ d, HasDerivAt I (∫ x, fderiv ℝ h (d, x) (1, 0)) d := by
      intro d
      set S := Prod.snd '' tsupport h with hS
      have hSc : IsCompact S := hhc.isCompact.image continuous_snd
      have hbound : Integrable (S.indicator fun _ => Cb) volume :=
        (integrable_indicator_iff hSc.isClosed.measurableSet).2
          (integrableOn_const hSc.measure_lt_top.ne)
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
        (F := fun d x => h (d, x)) (F' := fun d x => fderiv ℝ h (d, x) (1, 0))
        (bound := S.indicator fun _ => Cb) (x₀ := d) (s := univ) univ_mem ?_ ?_ ?_ ?_ hbound ?_).2
      · exact Eventually.of_forall fun d' =>
          (hhs.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · exact slice h hhs.continuous hhc d
      · exact (hdh.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · refine ae_of_all _ fun x d' _ => ?_
        by_cases hx : x ∈ S
        · rw [indicator_of_mem hx]; exact hCb _
        · have : (d', x) ∉ tsupport h := fun h' => hx ⟨_, h', rfl⟩
          rw [indicator_of_notMem hx, fderiv_of_notMem_tsupport ℝ this]
          simp
      · refine ae_of_all _ fun x d' _ => ?_
        have h1 := ((hhs.differentiable one_ne_zero) (d', x)).hasFDerivAt
        exact h1.comp_hasDerivAt d' ((hasDerivAt_id d').prodMk (hasDerivAt_const d' x))
    have hIzero : ∀ d ∈ Icc (0:ℝ) 1, ∫ x, fderiv ℝ h (d, x) (1, 0) = 0 := by
      intro d hd
      have hvan : ∀ x, fderiv ℝ χ (d, x) ≠ 0 → φ (F (d, x)) = 0 := by
        intro x hx
        by_contra hne
        have hC' : (d, x) ∈ C := ⟨subset_tsupport _ hx, hd, mem_univ _⟩
        have := hε0C _ hC'
        exact absurd (hφ0 _ hne) (not_lt.2 (h0.trans this))
      have hexp : ∀ x, fderiv ℝ h (d, x) (1, 0)
          = χ (d, x) * fderiv ℝ (g 0) (d, x) (1, 0) := by
        intro x
        have h1 := (hχ1'.differentiable one_ne_zero) (d, x)
        have h2 := ((hgs 0).differentiable one_ne_zero) (d, x)
        rw [hhdef, fderiv_fun_mul h1 h2]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
          smul_eq_mul]
        by_cases hx : fderiv ℝ χ (d, x) = 0
        · simp [hx]
        · rw [hg0 0 _ (hvan x hx), zero_mul, add_zero]
      -- integration by parts in the `x` directions
      have hparts : ∀ j : Fin n,
          ∫ x, χ (d, x) * fderiv ℝ (g j.succ) (d, x) (0, Pi.single j 1) = 0 := by
        intro j
        set a : (Fin n → ℝ) → ℝ := fun x => χ (d, x) with ha
        set b : (Fin n → ℝ) → ℝ := fun x => g j.succ (d, x) with hb
        have hincl : ContDiff ℝ 1 (fun x : Fin n → ℝ => ((d, x) : ℝ × (Fin n → ℝ))) :=
          contDiff_const.prodMk contDiff_id
        have has : ContDiff ℝ 1 a := hχ1'.comp hincl
        have hbs : ContDiff ℝ 1 b := (hgs _).comp hincl
        have hac : HasCompactSupport a := by
          refine HasCompactSupport.of_support_subset_isCompact
            (hχc.isCompact.image continuous_snd) fun x hx => ?_
          exact ⟨(d, x), subset_tsupport _ hx, rfl⟩
        have hda : ∀ x, fderiv ℝ a x (Pi.single j 1) = fderiv ℝ χ (d, x) (0, Pi.single j 1) := by
          intro x
          have h1 := ((hχ1'.differentiable one_ne_zero) (d, x)).hasFDerivAt
          rw [(show HasFDerivAt a _ x from h1.comp x (hasFDerivAt_prodMk_right d x)).fderiv]
          rfl
        have hdb : ∀ x, fderiv ℝ b x (Pi.single j 1)
            = fderiv ℝ (g j.succ) (d, x) (0, Pi.single j 1) := by
          intro x
          have h1 := (((hgs j.succ).differentiable one_ne_zero) (d, x)).hasFDerivAt
          rw [(show HasFDerivAt b _ x from h1.comp x (hasFDerivAt_prodMk_right d x)).fderiv]
          rfl
        have hzero : ∀ x, fderiv ℝ a x (Pi.single j 1) * b x = 0 := by
          intro x
          rw [hda]
          by_cases hx : fderiv ℝ χ (d, x) = 0
          · simp [hx]
          · simp only [hb, hg0 _ _ (hvan x hx), mul_zero]
        have i1 : Integrable (fun x => fderiv ℝ a x (Pi.single j 1) * b x) volume := by
          simp_rw [hzero]; exact integrable_zero _ _ _
        have i2 : Integrable (fun x => a x * fderiv ℝ b x (Pi.single j 1)) volume :=
          (has.continuous.mul ((hbs.continuous_fderiv one_ne_zero).clm_apply
            continuous_const)).integrable_of_hasCompactSupport hac.mul_right
        have i3 : Integrable (fun x => a x * b x) volume :=
          (has.continuous.mul hbs.continuous).integrable_of_hasCompactSupport hac.mul_right
        have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
          (v := Pi.single j 1) i1 i2 i3 (fun x _ => (has.differentiable one_ne_zero) x)
          (fun x _ => (hbs.differentiable one_ne_zero) x)
        simp_rw [hzero] at h1
        rw [integral_zero, neg_zero] at h1
        simp_rw [hdb] at h1
        exact h1
      have hsum : ∀ x, fderiv ℝ h (d, x) (1, 0)
          = - ∑ j : Fin n, (-1 : ℝ) ^ (j.val + 1)
              * (χ (d, x) * fderiv ℝ (g j.succ) (d, x) (0, Pi.single j 1)) := by
        intro x
        have h1 := hdiv (d, x)
        rw [Fin.sum_univ_succ] at h1
        have e0 : v 0 = (1, 0) := by simp [hv]
        have es : ∀ j : Fin n, v j.succ = (0, Pi.single j 1) := by intro j; simp [hv]
        simp only [Fin.val_zero, pow_zero, one_mul, e0, es, Fin.val_succ] at h1
        rw [hexp, eq_neg_of_add_eq_zero_left h1, mul_neg, mul_sum]
        exact congrArg _ (sum_congr rfl fun j _ => by ring)
      simp_rw [hsum]
      have hint : ∀ j : Fin n, Integrable (fun x => (-1 : ℝ) ^ (j.val + 1)
          * (χ (d, x) * fderiv ℝ (g j.succ) (d, x) (0, Pi.single j 1))) volume := by
        intro j
        refine Integrable.const_mul ?_ _
        have hc : Continuous fun z => χ z * fderiv ℝ (g j.succ) z (0, Pi.single j 1) :=
          hχs.continuous.mul (((hgs _).continuous_fderiv one_ne_zero).clm_apply continuous_const)
        exact slice _ hc hχc.mul_right d
      rw [integral_neg, integral_finsetSum _ fun j _ => hint j, neg_eq_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [integral_const_mul, hparts j, mul_zero]
    have hI01 : I 1 = I 0 := by
      have hc : ContinuousOn I (Icc 0 1) := fun d _ => (hIderiv d).continuousAt.continuousWithinAt
      refine constant_of_has_deriv_right_zero hc (fun d hd => ?_) 1 ⟨zero_le_one, le_rfl⟩
      have h1 := hIderiv d
      rw [hIzero d ⟨hd.1, hd.2.le⟩] at h1
      exact h1.hasDerivWithinAt
    -- the value at `d = 1`
    have hI1 : I 1 ≠ 0 := by
      have hsupp : ∀ x, x ∉ V → χ (1, x) * g 0 (1, x) = 0 := by
        intro x hx
        by_cases hχx : (1, x) ∈ tsupport χ
        · have h3 := hε1C x ⟨hχx, hx⟩
          have h4 : φ (F (1, x)) = 0 := by
            by_contra hne
            exact absurd (hφ0 _ hne) (not_lt.2 (h1.trans h3))
          rw [hg0 0 _ h4, mul_zero]
        · rw [image_eq_zero_of_notMem_tsupport hχx, zero_mul]
      have e1 : I 1 = ∫ x in V, φ (f1 x) * (Dx F (1, x)).det := by
        rw [hI]
        simp only
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
        refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
        rw [(hrb x hx).1.1, one_mul, h0n]
      have hinjV : InjOn f1 V := by
        intro a ha b hb hab
        exact Φ.injOn (hrb a ha).2 (hrb b hb).2 (by rw [hΦf]; exact hab)
      have e2 : ∫ x in V, |(Dx F (1, x)).det| • φ (f1 x) = 1 := by
        rw [← integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
          (fun x _ => (hD x).hasFDerivWithinAt) hinjV]
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero, hφ1]
        intro y hy
        by_contra hne
        have h3 := hφ0 y hne
        exact hy (hε2V (mem_ball_zero_iff.2 (lt_of_lt_of_le h3 h2)))
      set D1 := (Dx F (1, x1)).det with hD1
      have e3 : ∫ x in V, |(Dx F (1, x)).det| • φ (f1 x) = (|D1| / D1) * I 1 := by
        rw [e1, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
        have hs := (hrb x hx).1.2
        have : |(Dx F (1, x)).det| = |D1| / D1 * (Dx F (1, x)).det := by
          rcases lt_or_gt_of_ne hdet1 with h | h
          · have h5 : (Dx F (1, x)).det < 0 := by
              by_contra h6
              exact absurd hs (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (not_lt.1 h6) h.le))
            rw [abs_of_neg h5, abs_of_neg h, neg_div, div_self h.ne, neg_one_mul]
          · have h5 : 0 < (Dx F (1, x)).det := (pos_iff_pos_of_mul_pos hs).2 h
            rw [abs_of_pos h5, abs_of_pos h, div_self h.ne', one_mul]
        simp only [smul_eq_mul]
        rw [this]; ring
      intro h5
      rw [e3, h5, mul_zero] at e2
      exact zero_ne_one e2
    -- hence a zero of the integrand at `d = 0`
    have : ∃ x, χ (0, x) * g 0 (0, x) ≠ 0 := by
      by_contra h5
      push Not at h5
      apply hI1
      rw [hI01, hI]
      simp [h5]
    obtain ⟨x, hx⟩ := this
    refine ⟨x, subset_tsupport _ (left_ne_zero_of_mul hx), hφ0 _ fun h5 => ?_⟩
    exact right_ne_zero_of_mul hx (hg0 0 _ h5)
  -- let `ε` tend to zero
  set C0 := {x : Fin n → ℝ | (0, x) ∈ tsupport χ} with hC0
  have hC0c : IsCompact C0 := by
    refine (hχc.isCompact.image continuous_snd).of_isClosed_subset
      ((isClosed_tsupport χ).preimage (continuous_const.prodMk continuous_id)) fun x hx => ?_
    exact ⟨(0, x), hx, rfl⟩
  set ε3 := min ε0 (min ε1 ε2) with hε3
  have hε3p : 0 < ε3 := lt_min hε0 (lt_min hε1 hε2)
  have small : ∀ ε, 0 < ε → ε ≤ ε3 → ∃ x ∈ C0, ‖F (0, x)‖ < ε := by
    intro ε hε h
    exact main ε hε (h.trans (min_le_left _ _))
      (h.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (h.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hne : C0.Nonempty := by
    obtain ⟨x, hx, -⟩ := small ε3 hε3p le_rfl
    exact ⟨x, hx⟩
  obtain ⟨x0, hx0, hmin⟩ := hC0c.exists_isMinOn hne
    (hF.continuous.comp (continuous_const.prodMk continuous_id)).norm.continuousOn
  have h0 : F (0, x0) = 0 := by
    by_contra h
    have hpos := norm_pos_iff.2 h
    obtain ⟨x, hx, hlt⟩ := small (min ε3 ‖F (0, x0)‖) (lt_min hε3p hpos) (min_le_left _ _)
    exact absurd (lt_of_lt_of_le hlt (min_le_right _ _)) (not_lt.2 (hmin hx))
  exact ⟨x0, hχU hx0, h0⟩

end B53Homotopy
end Homotopy
/-! ## Quadratic forms, the Stein inequality -/

section Stein

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def qf (M : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ := v ⬝ᵥ (M *ᵥ v)

def PD (M : Matrix ι ι ℝ) : Prop := M.IsSymm ∧ ∀ v, v ≠ 0 → 0 < qf M v

lemma dot_tmul (K : Matrix ι ι ℝ) (u w : ι → ℝ) : u ⬝ᵥ (Kᵀ *ᵥ w) = (K *ᵥ u) ⬝ᵥ w := by
  rw [dotProduct_mulVec, vecMul_transpose]

lemma qf_conj (K X : Matrix ι ι ℝ) (v : ι → ℝ) : qf (Kᵀ * X * K) v = qf X (K *ᵥ v) := by
  simp only [qf, ← mulVec_mulVec]
  rw [dot_tmul]

lemma qf_add (A B : Matrix ι ι ℝ) (v : ι → ℝ) : qf (A + B) v = qf A v + qf B v := by
  simp [qf, add_mulVec, dotProduct_add]

lemma qf_sub (A B : Matrix ι ι ℝ) (v : ι → ℝ) : qf (A - B) v = qf A v - qf B v := by
  simp [qf, sub_mulVec, dotProduct_sub]

lemma qf_smul (a : ℝ) (A : Matrix ι ι ℝ) (v : ι → ℝ) : qf (a • A) v = a * qf A v := by
  simp [qf, smul_mulVec, dotProduct_smul]

lemma qf_neg (A : Matrix ι ι ℝ) (v : ι → ℝ) : qf (-A) v = - qf A v := by
  simp [qf, neg_mulVec, dotProduct_neg]

lemma qf_zero_vec (A : Matrix ι ι ℝ) : qf A 0 = 0 := by simp [qf]

lemma qf_smul_vec (a : ℝ) (A : Matrix ι ι ℝ) (v : ι → ℝ) : qf A (a • v) = a ^ 2 * qf A v := by
  simp [qf, mulVec_smul, dotProduct_smul, smul_dotProduct]; ring

lemma qf_vecMulVec (a c v : ι → ℝ) : qf (vecMulVec a c) v = (a ⬝ᵥ v) * (c ⬝ᵥ v) := by
  simp only [qf, dotProduct, mulVec, vecMulVec_apply]
  rw [Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, mul_sum]
  exact sum_congr rfl fun j _ => by ring

lemma qf_one (v : ι → ℝ) : qf 1 v = v ⬝ᵥ v := by simp [qf]

lemma continuous_qf (M : Matrix ι ι ℝ) : Continuous (qf M) := by
  unfold qf dotProduct mulVec dotProduct; fun_prop

/-- The quotient of two quadratic forms attains its minimum. -/
lemma exists_min_ratio [Nonempty ι] (Φ M : Matrix ι ι ℝ) (hΦ : PD Φ) :
    ∃ v0 : ι → ℝ, v0 ≠ 0 ∧ ∀ v, qf M v0 / qf Φ v0 * qf Φ v ≤ qf M v := by
  have hc : IsCompact (Metric.sphere (0 : ι → ℝ) 1) := isCompact_sphere _ _
  have hne : (Metric.sphere (0 : ι → ℝ) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  have h0 : ∀ v ∈ Metric.sphere (0 : ι → ℝ) 1, v ≠ 0 := by
    intro v hv h
    simp [h] at hv
  obtain ⟨v0, hv0, hmin⟩ := hc.exists_isMinOn hne (f := fun v => qf M v / qf Φ v)
    (ContinuousOn.div (continuous_qf M).continuousOn (continuous_qf Φ).continuousOn
      fun v hv => (hΦ.2 v (h0 v hv)).ne')
  refine ⟨v0, h0 v0 hv0, fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv, qf_zero_vec]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hmem : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : ι → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have h := hmin hmem
  simp only [Set.mem_setOf_eq, qf_smul_vec] at h
  rw [mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero hn))] at h
  exact (le_div_iff₀ (hΦ.2 v hv)).1 h

/-- Stein inequality: nonnegativity. -/
lemma stein_nonneg [Nonempty ι] (K Φ X : Matrix ι ι ℝ) (hΦ : PD Φ) (hΔ : PD (Φ - Kᵀ * Φ * K))
    (hX : ∀ v, 0 ≤ qf (X - Kᵀ * X * K) v) (v : ι → ℝ) : 0 ≤ qf X v := by
  obtain ⟨v0, hv0, hmin⟩ := exists_min_ratio Φ X hΦ
  set μ := qf X v0 / qf Φ v0 with hμ
  have hX0 : qf X v0 = μ * qf Φ v0 := (div_mul_cancel₀ _ (hΦ.2 v0 hv0).ne').symm
  have h1 := hX v0
  rw [qf_sub, qf_conj] at h1
  have h2 := hmin (K *ᵥ v0)
  have h3 := hΔ.2 v0 hv0
  rw [qf_sub, qf_conj] at h3
  have hμ0 : 0 ≤ μ := by
    by_contra h
    nlinarith [mul_neg_of_neg_of_pos (not_le.1 h) h3]
  refine le_trans ?_ (hmin v)
  rcases eq_or_ne v 0 with rfl | hv
  · simp [qf_zero_vec]
  · exact mul_nonneg hμ0 (hΦ.2 v hv).le

/-- Stein equation: uniqueness. -/
lemma stein_unique [Nonempty ι] (K Φ Z : Matrix ι ι ℝ) (hΦ : PD Φ) (hΔ : PD (Φ - Kᵀ * Φ * K))
    (hZ : Z = Kᵀ * Z * K) : Z = 0 := by
  obtain ⟨v1, hv1, h1⟩ := exists_min_ratio Φ (Φ - Kᵀ * Φ * K) hΦ
  obtain ⟨v2, hv2, h2⟩ := exists_min_ratio 1 Φ (ι := ι)
    ⟨isSymm_one, fun v hv => by
      rw [qf_one]
      exact lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg _)
        (Ne.symm (mt dotProduct_self_eq_zero.1 hv))⟩
  set δ := qf (Φ - Kᵀ * Φ * K) v1 / qf Φ v1 with hδ
  set ε := qf Φ v2 / qf 1 v2 with hε
  have hδ0 : 0 < δ := div_pos (hΔ.2 v1 hv1) (hΦ.2 v1 hv1)
  have hε0 : 0 < ε := by
    refine div_pos (hΦ.2 v2 hv2) ?_
    rw [qf_one]
    exact lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg _)
      (Ne.symm (mt dotProduct_self_eq_zero.1 hv2))
  have hΦ0 : ∀ v, 0 ≤ qf Φ v := by
    intro v
    rcases eq_or_ne v 0 with rfl | hv
    · simp [qf_zero_vec]
    · exact (hΦ.2 v hv).le
  set g := max (1 - δ) 0 with hg
  have hstep : ∀ v, qf Φ (K *ᵥ v) ≤ g * qf Φ v := by
    intro v
    have h := h1 v
    rw [qf_sub, qf_conj] at h
    have : (1 - δ) * qf Φ v ≤ g * qf Φ v := mul_le_mul_of_nonneg_right (le_max_left _ _) (hΦ0 v)
    nlinarith
  have hpow : ∀ (n : ℕ) v, qf Φ ((K ^ n) *ᵥ v) ≤ g ^ n * qf Φ v := by
    intro n
    induction n with
    | zero => intro v; simp
    | succ n ih =>
      intro v
      rw [pow_succ', ← mulVec_mulVec, pow_succ', mul_assoc]
      exact (hstep _).trans (mul_le_mul_of_nonneg_left (ih v) (le_max_right _ _))
  have hg1 : g < 1 := max_lt (by linarith) one_pos
  have htend : ∀ v i, Filter.Tendsto (fun n => ((K ^ n) *ᵥ v) i) Filter.atTop (nhds 0) := by
    intro v i
    have hb : ∀ n : ℕ, (((K ^ n) *ᵥ v) i) ^ 2 ≤ g ^ n * qf Φ v / ε := by
      intro n
      set w := (K ^ n) *ᵥ v with hw
      have h3 : w i ^ 2 ≤ qf 1 w := by
        rw [qf_one, sq]
        exact single_le_sum (f := fun j => w j * w j) (fun j _ => mul_self_nonneg _) (mem_univ i)
      rw [le_div_iff₀ hε0, mul_comm]
      exact (mul_le_mul_of_nonneg_left h3 hε0.le).trans ((h2 w).trans (hpow n v))
    have h4 : Filter.Tendsto (fun n => g ^ n * qf Φ v / ε) Filter.atTop (nhds 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_right _ _) hg1).mul_const
        (qf Φ v)).div_const ε
      simpa using this
    have h5 := squeeze_zero (fun n => sq_nonneg _) hb h4
    have h6 := h5.sqrt
    simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h6
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 h6
  have hZn : ∀ n : ℕ, Z = (K ^ n)ᵀ * Z * (K ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      conv_lhs => rw [ih]
      conv_lhs => rw [hZ]
      rw [pow_succ', transpose_mul]
      simp only [Matrix.mul_assoc]
  have hbil : ∀ u v : ι → ℝ, u ⬝ᵥ (Z *ᵥ v) = 0 := by
    intro u v
    have h3 : ∀ n : ℕ, u ⬝ᵥ (Z *ᵥ v) = ((K ^ n) *ᵥ u) ⬝ᵥ (Z *ᵥ ((K ^ n) *ᵥ v)) := by
      intro n
      conv_lhs => rw [hZn n]
      rw [← mulVec_mulVec, ← mulVec_mulVec, dot_tmul]
    have h4 : Filter.Tendsto (fun n : ℕ => ((K ^ n) *ᵥ u) ⬝ᵥ (Z *ᵥ ((K ^ n) *ᵥ v)))
        Filter.atTop (nhds (∑ i : ι, (0:ℝ) * ∑ j, Z i j * 0)) := by
      unfold dotProduct mulVec dotProduct
      exact tendsto_finsetSum _ fun i _ => (htend u i).mul
        (tendsto_finsetSum _ fun j _ => (htend v j).const_mul _)
    simp only [zero_mul, sum_const_zero] at h4
    exact tendsto_nhds_unique (tendsto_const_nhds.congr h3) h4
  ext i j
  have := hbil (Pi.single i 1) (Pi.single j 1)
  simpa [mulVec_single_one, single_one_dotProduct] using this

end Stein

/-! ## The one-parameter family -/

section Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Unk (ι : Type*) := (ι → ι → ℝ) × (ι → ι → ι → ℝ)

def Bs (b : ι → ℝ) : ℝ := ∑ i, (b i)⁻¹
def Pv (b : ι → ℝ) (x : Unk ι) : ι → ℝ := fun j => -(Bs b)⁻¹ + ∑ i, x.1 i j
def Qm (x : Unk ι) : Matrix ι ι ℝ := Matrix.of fun i j => x.1 i j - (∑ k, x.1 k j) / (Fintype.card ι)
def Am (x : Unk ι) (i : ι) : Matrix ι ι ℝ := Matrix.of (x.2 i)
def Mm (d : ℝ) (Q : Matrix ι ι ℝ) : Matrix ι ι ℝ := 1 - d • Q
def Sm (d : ℝ) (Q : Matrix ι ι ℝ) : Matrix ι ι ℝ := 1 + (1 - d) • Q
def Tm (d : ℝ) (Q : Matrix ι ι ℝ) : Matrix ι ι ℝ := Q * (Sm d Q)⁻¹
def Hm (b : ι → ℝ) (d : ℝ) (x : Unk ι) (i : ι) : Matrix ι ι ℝ :=
  (1 - d) • Am x i - (d * b i / 2) • Matrix.single i i 1
def Wm (b : ι → ℝ) (d : ℝ) (x : Unk ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => Qm x i i * Pv b x j + Pv b x i * Qm x i j
    - 2 * ((Qm x)ᵀ * Hm b d x i * Mm d (Qm x)) i j
def Lm (d : ℝ) (Q X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  X + (1 - d) • (Qᵀ * X + X * Q) - (d * (1 - d)) • (Qᵀ * X * Q)
def FAm (b : ι → ℝ) (d : ℝ) (x : Unk ι) (i : ι) : Matrix ι ι ℝ :=
  Lm d (Qm x) (Am x i)
    - (1/2 : ℝ) • (vecMulVec (Pv b x) (Qm x i) + vecMulVec (Qm x i) (Pv b x))
    + (b i / 2) • ((Mm d (Qm x))ᵀ * Matrix.single i i 1 * Mm d (Qm x))
def Fm (b : ι → ℝ) (z : ℝ × Unk ι) : Unk ι :=
  (fun i j => Wm b z.1 z.2 i j - (∑ k, Wm b z.1 z.2 i k * (b k)⁻¹) / Bs b
      + (∑ k, z.2.1 i k * (b k)⁻¹) / Bs b,
   fun i j k => FAm b z.1 z.2 i j k)

def Stab (d : ℝ) (Q : Matrix ι ι ℝ) : Prop :=
  (Sm d Q).det ≠ 0 ∧ ∃ Φ, PD Φ ∧ PD (Lm d Q Φ)

/-- The never-trade matrix. -/
def Qt (Q : Matrix ι ι ℝ) (i : ι) : Matrix ι ι ℝ :=
  Q - (Q i i)⁻¹ • vecMulVec (fun m => Q m i) (Q i)

def Udom : Set (ℝ × Unk ι) :=
  {z | ∀ i, 0 < Qm z.2 i i ∧ 0 < Tm z.1 (Qm z.2) i i ∧ Stab z.1 (Qm z.2)
    ∧ Stab z.1 (Qt (Qm z.2) i)}

/-! ### The Stein form of `L` -/

lemma Lm_eq (d : ℝ) (Q X : Matrix ι ι ℝ) :
    Lm d Q X = (Sm d Q)ᵀ * X * Sm d Q - (1 - d) • (Qᵀ * X * Q) := by
  simp only [Lm, Sm, transpose_add, transpose_one, transpose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
  module

lemma qf_Lm (d : ℝ) (Q X : Matrix ι ι ℝ) (v : ι → ℝ) :
    qf (Lm d Q X) v = qf X (Sm d Q *ᵥ v) - (1 - d) * qf X (Q *ᵥ v) := by
  rw [Lm_eq, qf_sub, qf_smul, qf_conj, qf_conj]

lemma Sm_mulVec (d : ℝ) (Q : Matrix ι ι ℝ) (v : ι → ℝ) :
    Sm d Q *ᵥ v = v + (1 - d) • (Q *ᵥ v) := by
  simp [Sm, add_mulVec, smul_mulVec]

lemma Lm_transpose (d : ℝ) (Q X : Matrix ι ι ℝ) : (Lm d Q X)ᵀ = Lm d Q Xᵀ := by
  simp only [Lm, transpose_sub, transpose_add, transpose_smul, transpose_mul, transpose_transpose,
    Matrix.mul_assoc]
  module

lemma Lm_sub (d : ℝ) (Q X Y : Matrix ι ι ℝ) : Lm d Q (X - Y) = Lm d Q X - Lm d Q Y := by
  simp only [Lm, Matrix.mul_sub, Matrix.sub_mul]
  module

variable {d : ℝ} {Q : Matrix ι ι ℝ}

lemma TS (h : (Sm d Q).det ≠ 0) : Tm d Q * Sm d Q = Q := by
  rw [Tm, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h), Matrix.mul_one]

lemma S_T (h : (Sm d Q).det ≠ 0) : Sm d Q * Tm d Q = Q := by
  have hc : Sm d Q * Q = Q * Sm d Q := by
    simp [Sm, Matrix.add_mul, Matrix.mul_add]
  rw [Tm, ← Matrix.mul_assoc, hc, Matrix.mul_assoc,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h), Matrix.mul_one]

/-- `R = 1 - (1-d) T`. -/
lemma Rinv (h : (Sm d Q).det ≠ 0) : (Sm d Q)⁻¹ = 1 - (1 - d) • Tm d Q := by
  have h1 : (1 - (1 - d) • Tm d Q) * Sm d Q = 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, TS h, Sm]
    abel
  have := congrArg (· * (Sm d Q)⁻¹) h1
  simp only [Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h), Matrix.mul_one,
    Matrix.one_mul] at this
  exact this.symm

lemma S_R (h : (Sm d Q).det ≠ 0) (v : ι → ℝ) : Sm d Q *ᵥ ((Sm d Q)⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h), one_mulVec]

lemma R_S (h : (Sm d Q).det ≠ 0) (v : ι → ℝ) : (Sm d Q)⁻¹ *ᵥ (Sm d Q *ᵥ v) = v := by
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h), one_mulVec]

lemma Q_R (h : (Sm d Q).det ≠ 0) (v : ι → ℝ) : Q *ᵥ ((Sm d Q)⁻¹ *ᵥ v) = Tm d Q *ᵥ v := by
  rw [mulVec_mulVec, ← Tm]

/-- The congruence that turns `L` into the Stein operator. -/
lemma R_L_R (h : (Sm d Q).det ≠ 0) (hd : d ≤ 1) (X : Matrix ι ι ℝ) (v : ι → ℝ) :
    qf (Lm d Q X) ((Sm d Q)⁻¹ *ᵥ v)
      = qf (X - (Real.sqrt (1 - d) • Tm d Q)ᵀ * X * (Real.sqrt (1 - d) • Tm d Q)) v := by
  rw [qf_Lm, S_R h, Q_R h, qf_sub, qf_conj, smul_mulVec, qf_smul_vec,
    Real.sq_sqrt (sub_nonneg.2 hd)]

lemma stab_data [Nonempty ι] (hs : Stab d Q) (hd : d ≤ 1) :
    ∃ Φ, PD Φ ∧ PD (Φ - (Real.sqrt (1 - d) • Tm d Q)ᵀ * Φ * (Real.sqrt (1 - d) • Tm d Q)) := by
  obtain ⟨h, Φ, hΦ, hL⟩ := hs
  refine ⟨Φ, hΦ, ?_, fun v hv => ?_⟩
  · have hsymm : Φᵀ = Φ := hΦ.1
    show _ᵀ = _
    simp only [transpose_sub, transpose_mul, transpose_transpose, hsymm, Matrix.mul_assoc]
  · rw [← R_L_R h hd]
    refine hL.2 _ fun h0 => hv ?_
    have := congrArg (Sm d Q *ᵥ ·) h0
    simpa [S_R h] using this

lemma L_nonneg [Nonempty ι] (hs : Stab d Q) (hd : d ≤ 1) (X : Matrix ι ι ℝ)
    (hX : ∀ v, 0 ≤ qf (Lm d Q X) v) (v : ι → ℝ) : 0 ≤ qf X v := by
  obtain ⟨Φ, hΦ, hΔ⟩ := stab_data hs hd
  refine stein_nonneg _ Φ X hΦ hΔ (fun w => ?_) v
  rw [← R_L_R hs.1 hd]
  exact hX _

lemma L_unique [Nonempty ι] (hs : Stab d Q) (hd : d ≤ 1) (Z : Matrix ι ι ℝ)
    (hZ : Lm d Q Z = 0) : Z = 0 := by
  obtain ⟨Φ, hΦ, hΔ⟩ := stab_data hs hd
  refine stein_unique _ Φ Z hΦ hΔ ?_
  rw [← sub_eq_zero]
  set K := Real.sqrt (1 - d) • Tm d Q with hK
  have key : Z - Kᵀ * Z * K = ((Sm d Q)⁻¹)ᵀ * Lm d Q Z * (Sm d Q)⁻¹ := by
    have h1 : Sm d Q * (Sm d Q)⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hs.1)
    have h2 : Q * (Sm d Q)⁻¹ = Tm d Q := rfl
    have e1 : ((Sm d Q)⁻¹)ᵀ * ((Sm d Q)ᵀ * Z * Sm d Q) * (Sm d Q)⁻¹ = Z := by
      have : ((Sm d Q)⁻¹)ᵀ * ((Sm d Q)ᵀ * Z * Sm d Q) * (Sm d Q)⁻¹
          = (Sm d Q * (Sm d Q)⁻¹)ᵀ * Z * (Sm d Q * (Sm d Q)⁻¹) := by
        simp only [transpose_mul, Matrix.mul_assoc]
      rw [this, h1, transpose_one, Matrix.one_mul, Matrix.mul_one]
    have e2 : ((Sm d Q)⁻¹)ᵀ * (Qᵀ * Z * Q) * (Sm d Q)⁻¹ = (Tm d Q)ᵀ * Z * Tm d Q := by
      rw [← h2]
      simp only [transpose_mul, Matrix.mul_assoc]
    have e3 : Kᵀ * Z * K = (1 - d) • ((Tm d Q)ᵀ * Z * Tm d Q) := by
      rw [hK, transpose_smul]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Real.mul_self_sqrt (sub_nonneg.2 hd)]
    rw [e3, Lm_eq, Matrix.mul_sub, Matrix.sub_mul, e1, Matrix.mul_smul, Matrix.smul_mul, e2]
  rw [key, hZ, Matrix.mul_zero, Matrix.zero_mul]

end Family
/-! ## Identities at a zero -/

section Zeros

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ι → ℝ} {d : ℝ} {x : Unk ι}

def iv (b : ι → ℝ) : ι → ℝ := fun i => (b i)⁻¹
def nb (b v : ι → ℝ) : ℝ := ∑ i, b i * v i ^ 2
def Gm (b : ι → ℝ) (x : Unk ι) (i : ι) : Matrix ι ι ℝ := Am x i + (b i / 2) • Matrix.single i i 1
def ei (i : ι) : ι → ℝ := Pi.single i 1
def tau (d : ℝ) (x : Unk ι) (i : ι) : ι → ℝ := Tm d (Qm x) i
def kc (x : Unk ι) (i : ι) : ι → ℝ := fun m => Qm x m i

lemma Bs_pos [Nonempty ι] (hb : ∀ i, 0 < b i) : 0 < Bs b :=
  sum_pos (fun i _ => inv_pos.2 (hb i)) univ_nonempty

lemma vmv (a c w : ι → ℝ) : vecMulVec a c *ᵥ w = (c ⬝ᵥ w) • a := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
  exact sum_congr rfl fun j _ => by ring

lemma single_mv (i : ι) (w : ι → ℝ) : Matrix.single i i (1:ℝ) *ᵥ w = w i • ei i := by
  ext j
  rcases eq_or_ne j i with rfl | h
  · simp [mulVec, dotProduct, Matrix.single_apply, ei]
  · simp [mulVec, dotProduct, Matrix.single_apply, ei, h, h.symm]

lemma ei_dot (i : ι) (w : ι → ℝ) : ei i ⬝ᵥ w = w i := by simp [ei]
lemma dot_ei (i : ι) (w : ι → ℝ) : w ⬝ᵥ ei i = w i := by simp [ei]
lemma mv_ei (M : Matrix ι ι ℝ) (i : ι) : M *ᵥ ei i = fun m => M m i := by
  ext m; simp [ei, mulVec_single_one]
lemma tmv_ei (M : Matrix ι ι ℝ) (i : ι) : Mᵀ *ᵥ ei i = M i := by
  rw [mv_ei]; rfl

lemma Mm_mv (d : ℝ) (Q : Matrix ι ι ℝ) (w : ι → ℝ) : Mm d Q *ᵥ w = w - d • (Q *ᵥ w) := by
  simp [Mm, sub_mulVec, smul_mulVec]
lemma Mm_tmv (d : ℝ) (Q : Matrix ι ι ℝ) (w : ι → ℝ) : (Mm d Q)ᵀ *ᵥ w = w - d • (Qᵀ *ᵥ w) := by
  simp [Mm, sub_mulVec, smul_mulVec, transpose_sub, transpose_smul]
lemma Mm_apply (d : ℝ) (Q : Matrix ι ι ℝ) (i j : ι) : Mm d Q i j = ei i j - d * Q i j := by
  simp [Mm, ei, Matrix.one_apply, Pi.single_apply, eq_comm]
lemma Sm_tmv (d : ℝ) (Q : Matrix ι ι ℝ) (w : ι → ℝ) :
    (Sm d Q)ᵀ *ᵥ w = w + (1 - d) • (Qᵀ *ᵥ w) := by
  simp [Sm, add_mulVec, smul_mulVec, transpose_add, transpose_smul]

lemma Lm_mv (d : ℝ) (Q X : Matrix ι ι ℝ) (w : ι → ℝ) :
    Lm d Q X *ᵥ w = X *ᵥ w + (1 - d) • (Qᵀ *ᵥ (X *ᵥ w) + X *ᵥ (Q *ᵥ w))
      - (d * (1 - d)) • (Qᵀ *ᵥ (X *ᵥ (Q *ᵥ w))) := by
  simp only [Lm, sub_mulVec, add_mulVec, smul_mulVec, mulVec_mulVec, Matrix.mul_assoc]

lemma Pv_dot [Nonempty ι] (hb : ∀ i, 0 < b i) (x : Unk ι) :
    Pv b x ⬝ᵥ iv b = -1 + ∑ i, ∑ k, x.1 i k * (b k)⁻¹ := by
  have hB := (Bs_pos hb).ne'
  have e : ∑ j, (-(Bs b)⁻¹) * (b j)⁻¹ = -1 := by
    rw [← mul_sum, ← Bs, neg_mul, inv_mul_cancel₀ hB]
  simp only [dotProduct, Pv, iv, add_mul, sum_add_distrib, e, sum_mul]
  rw [sum_comm]

lemma Qm_iv (x : Unk ι) (i : ι) : (Qm x *ᵥ iv b) i
    = (∑ k, x.1 i k * (b k)⁻¹) - (∑ m, ∑ k, x.1 m k * (b k)⁻¹) / Fintype.card ι := by
  simp only [mulVec, dotProduct, Qm, iv, Matrix.of_apply, sub_mul, sum_sub_distrib]
  congr 1
  simp only [div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]

lemma colsum [Nonempty ι] (x : Unk ι) (j : ι) : ∑ i, Qm x i j = 0 := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [Qm, Matrix.of_apply, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hN, sub_self]

/-- What `F = 0` says in the `Y` block. -/
lemma zero_basic [Nonempty ι] (hb : ∀ i, 0 < b i) (hF : Fm b (d, x) = 0) :
    Qm x *ᵥ iv b = 0 ∧ Pv b x ⬝ᵥ iv b = -1 ∧
      ∀ i j, Wm b d x i j = (Wm b d x *ᵥ iv b) i / Bs b := by
  have hB := (Bs_pos hb).ne'
  have h1 : ∀ i j, Wm b d x i j - (Wm b d x *ᵥ iv b) i / Bs b
      + (∑ k, x.1 i k * (b k)⁻¹) / Bs b = 0 := fun i j =>
    congrFun (congrFun (congrArg Prod.fst hF) i) j
  have hY : ∀ i, ∑ k, x.1 i k * (b k)⁻¹ = 0 := by
    intro i
    have h2 : ∑ j, (Wm b d x i j - (Wm b d x *ᵥ iv b) i / Bs b
        + (∑ k, x.1 i k * (b k)⁻¹) / Bs b) * (b j)⁻¹ = 0 := by
      simp [h1]
    simp only [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, ← mul_sum] at h2
    rw [← Bs, div_mul_cancel₀ _ hB, div_mul_cancel₀ _ hB] at h2
    have h3 : ∑ j, Wm b d x i j * (b j)⁻¹ = (Wm b d x *ᵥ iv b) i := rfl
    rw [h3, sub_self, zero_add] at h2
    exact h2
  refine ⟨?_, ?_, fun i j => ?_⟩
  · ext i
    rw [Qm_iv]
    simp [hY]
  · rw [Pv_dot hb]
    simp [hY]
  · have := h1 i j
    rw [hY i, zero_div, add_zero, sub_eq_zero] at this
    exact this

/-- Everything that follows from `F = 0` and the stability of `Q`. -/
lemma zero_A [Nonempty ι] (hb : ∀ i, 0 < b i) (hF : Fm b (d, x) = 0) (hS : Stab d (Qm x))
    (hd : d ≤ 1) (i : ι) :
    (Am x i)ᵀ = Am x i ∧ Am x i *ᵥ iv b = -(1/2 : ℝ) • ei i ∧
      ∀ j, Qm x i i * Pv b x j + Pv b x i * Qm x i j
        = 2 * ((Qm x)ᵀ * Hm b d x i * Mm d (Qm x)) i j := by
  obtain ⟨hQ, hP, hW⟩ := zero_basic hb hF
  have hbi := (hb i).ne'
  have hFA : FAm b d x i = 0 := by
    ext j k
    exact congrFun (congrFun (congrFun (congrArg Prod.snd hF) i) j) k
  have hsym : (Am x i)ᵀ = Am x i := by
    have h1 : (FAm b d x i)ᵀ = FAm b d x i - Lm d (Qm x) (Am x i) + Lm d (Qm x) (Am x i)ᵀ := by
      have e1 : ∀ a c : ι → ℝ, (vecMulVec a c)ᵀ = vecMulVec c a := fun a c => by
        ext; simp [vecMulVec_apply, mul_comm]
      simp only [FAm, transpose_add, transpose_sub, transpose_smul, Lm_transpose, e1,
        transpose_mul, transpose_transpose, Matrix.transpose_single, Matrix.mul_assoc]
      rw [add_comm (vecMulVec (Qm x i) (Pv b x))]
      abel
    rw [hFA, transpose_zero, zero_sub] at h1
    have h2 : Lm d (Qm x) ((Am x i)ᵀ - Am x i) = 0 := by
      rw [Lm_sub, sub_eq_add_neg, add_comm, ← h1]
    exact sub_eq_zero.1 (L_unique hS hd _ h2)
  have hMiv : Mm d (Qm x) *ᵥ iv b = iv b := by rw [Mm_mv, hQ, smul_zero, sub_zero]
  have hAb : ∀ m, Am x m *ᵥ iv b = -(1/2 : ℝ) • ei m := by
    intro m
    have hbm := (hb m).ne'
    have hFAm : FAm b d x m = 0 := by
      ext j k
      exact congrFun (congrFun (congrFun (congrArg Prod.snd hF) m) j) k
    have h := congrArg (· *ᵥ iv b) hFAm
    have eql : Qm x m ⬝ᵥ iv b = 0 := congrFun hQ m
    simp only [FAm, add_mulVec, sub_mulVec, smul_mulVec, Lm_mv, hQ, vmv, ← mulVec_mulVec,
      hMiv, single_mv, mulVec_smul, Mm_tmv, tmv_ei, eql, hP, mulVec_zero, smul_zero, add_zero,
      sub_zero, zero_smul, zero_add, zero_mulVec] at h
    have h2 : (Sm d (Qm x))ᵀ *ᵥ (Am x m *ᵥ iv b + (1/2 : ℝ) • ei m) = 0 := by
      rw [mulVec_add, mulVec_smul, Sm_tmv, Sm_tmv, tmv_ei]
      ext j
      have hj := congrFun h j
      have e : iv b m = (b m)⁻¹ := rfl
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, Pi.neg_apply,
        smul_eq_mul, e] at hj ⊢
      field_simp at hj ⊢
      linear_combination hj - Mm_apply d (Qm x) m j
    have h3 := eq_zero_of_mulVec_eq_zero (by rw [det_transpose]; exact hS.1) h2
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h3
  refine ⟨hsym, hAb i, ?_⟩
  have hHb : ∀ m, Hm b d x m *ᵥ iv b = -(1/2 : ℝ) • ei m := by
    intro m
    have hbm := (hb m).ne'
    have e : iv b m = (b m)⁻¹ := rfl
    rw [Hm, sub_mulVec, smul_mulVec, smul_mulVec, hAb m, single_mv, e]
    ext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hWb : Wm b d x *ᵥ iv b = 0 := by
    ext m
    have h1 : (Wm b d x *ᵥ iv b) m = Qm x m m * (Pv b x ⬝ᵥ iv b)
        + Pv b x m * (Qm x *ᵥ iv b) m
        - 2 * (((Qm x)ᵀ * Hm b d x m * Mm d (Qm x)) *ᵥ iv b) m := by
      simp only [mulVec, dotProduct, Wm, Matrix.of_apply, mul_sum, ← sum_add_distrib,
        ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [h1, hP, hQ, ← mulVec_mulVec, hMiv, ← mulVec_mulVec, hHb m, mulVec_smul]
    have h4 : ((Qm x)ᵀ *ᵥ ei m) m = Qm x m m := by rw [tmv_ei]
    simp only [Pi.smul_apply, smul_eq_mul, h4, Pi.zero_apply]
    ring
  intro j
  have h := hW i j
  rw [hWb, Pi.zero_apply, zero_div] at h
  simp only [Wm, Matrix.of_apply] at h
  linarith

/-- The identities of the never-trade analysis, for trader `i`. -/
lemma zero_ids [Nonempty ι] (hb : ∀ i, 0 < b i) (hF : Fm b (d, x) = 0) (hS : Stab d (Qm x))
    (hd : d ≤ 1) (i : ι) :
    (Gm b x i)ᵀ = Gm b x i ∧
    Gm b x i *ᵥ ei i = (b i / 2) • tau d x i ∧
    Qm x i i = tau d x i i + (1 - d) * (tau d x i ⬝ᵥ kc x i) ∧
    Pv b x i * Qm x i i = -(b i / 2) * tau d x i i + (d * b i / 2) * Qm x i i ^ 2
      - d * (1 - d) * qf (Gm b x i) (kc x i) ∧
    (∀ v, qf (Lm d (Qm x) (Gm b x i)) v
      = (Pv b x ⬝ᵥ v + b i * v i) * (Qm x i ⬝ᵥ v) - (d * b i / 2) * (Qm x i ⬝ᵥ v) ^ 2) ∧
    (Qm x i i • (Pv b x + b i • ei i)
      = (2 * (1 - d)) • ((Mm d (Qm x))ᵀ *ᵥ (Gm b x i *ᵥ kc x i))
        + (b i * d * Qm x i i - Pv b x i) • Qm x i) := by
  obtain ⟨hsym, -, hF'⟩ := zero_A hb hF hS hd i
  have hbi := (hb i).ne'
  set Q := Qm x with hQdef
  set P := Pv b x with hPdef
  set A := Am x i with hAdef
  have hGsym : (Gm b x i)ᵀ = Gm b x i := by
    rw [Gm, transpose_add, transpose_smul, Matrix.transpose_single, ← hAdef, hsym]
  have hHsym : (Hm b d x i)ᵀ = Hm b d x i := by
    rw [Hm, transpose_sub, transpose_smul, transpose_smul, Matrix.transpose_single, ← hAdef, hsym]
  have hk : kc x i = fun m => Q m i := rfl
  have hvec : Q i i • P + P i • Q i
      = (2:ℝ) • ((Mm d Q)ᵀ *ᵥ (Hm b d x i *ᵥ kc x i)) := by
    ext j
    have e : (Qᵀ * Hm b d x i * Mm d Q) i j
        = ((Mm d Q)ᵀ *ᵥ (Hm b d x i *ᵥ kc x i)) j := by
      have h1 : (Qᵀ * Hm b d x i * Mm d Q) i j
          = ei i ⬝ᵥ ((Qᵀ * Hm b d x i * Mm d Q) *ᵥ ei j) := by
        rw [ei_dot, mv_ei]
      have h2 : ((Mm d Q)ᵀ *ᵥ (Hm b d x i *ᵥ kc x i)) j
          = ei j ⬝ᵥ ((Mm d Q)ᵀ *ᵥ (Hm b d x i *ᵥ kc x i)) := by rw [ei_dot]
      have h3 : Q *ᵥ ei i = kc x i := by rw [mv_ei]; rfl
      rw [h1, h2, dot_tmul (Mm d Q), ← mulVec_mulVec, ← mulVec_mulVec, dot_tmul Q, h3]
      rw [dotProduct_mulVec, ← mulVec_transpose, hHsym, dotProduct_comm]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← e]
    exact hF' j
  have hHk : Hm b d x i *ᵥ kc x i
      = (1 - d) • (A *ᵥ kc x i) - (d * b i / 2 * Q i i) • ei i := by
    rw [Hm, sub_mulVec, smul_mulVec, smul_mulVec, single_mv, smul_smul]
    rfl
  have hFA : FAm b d x i = 0 := by
    ext j k
    exact congrFun (congrFun (congrFun (congrArg Prod.snd hF) i) j) k
  have hQe : Q *ᵥ ei i = kc x i := by rw [mv_ei]; rfl
  have hQte : Qᵀ *ᵥ ei i = Q i := tmv_ei _ _
  -- I1
  have hI1 : (Sm d Q)ᵀ *ᵥ (A *ᵥ ei i) = -(b i / 2) • (ei i - d • Q i) := by
    have h := congrArg (· *ᵥ ei i) hFA
    simp only [FAm, add_mulVec, sub_mulVec, smul_mulVec, Lm_mv, ← hQdef, ← hPdef, ← hAdef, vmv,
      zero_mulVec] at h
    have h1 : ((Mm d Q)ᵀ * Matrix.single i i 1 * Mm d Q) *ᵥ ei i
        = (1 - d * Q i i) • (ei i - d • Q i) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, single_mv, mulVec_smul, Mm_tmv, hQte]
      have : (Mm d Q *ᵥ ei i) i = 1 - d * Q i i := by
        rw [Mm_mv, hQe]
        simp [ei, kc, ← hQdef]
      rw [this]
    rw [h1, dot_ei, dot_ei, hQe] at h
    rw [Sm_tmv]
    ext j
    have hj := congrFun h j
    have hv := congrFun hvec j
    rw [Mm_tmv, hHk] at hv
    simp only [mulVec_sub, mulVec_smul, hQte, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul] at hj hv ⊢
    linear_combination hj + (1/2 : ℝ) * hv
  have htau : tau d x i = (Tm d Q)ᵀ *ᵥ ei i := by rw [tmv_ei]; rfl
  have hStau : (Sm d Q)ᵀ *ᵥ tau d x i = Q i := by
    rw [htau, mulVec_mulVec, ← transpose_mul, TS hS.1, hQte]
  have hAe : A *ᵥ ei i = -(b i / 2) • (ei i - tau d x i) := by
    have h : (Sm d Q)ᵀ *ᵥ (A *ᵥ ei i + (b i / 2) • (ei i - tau d x i)) = 0 := by
      rw [mulVec_add, mulVec_smul, mulVec_sub, hI1, hStau, Sm_tmv, hQte]
      module
    have := eq_zero_of_mulVec_eq_zero (by rw [det_transpose]; exact hS.1) h
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left this
  have hGe : Gm b x i *ᵥ ei i = (b i / 2) • tau d x i := by
    have : (ei i : ι → ℝ) i = 1 := by simp [ei]
    rw [Gm, add_mulVec, smul_mulVec, single_mv, ← hAdef, hAe, this]
    module
  have hq : Q i i = tau d x i i + (1 - d) * (tau d x i ⬝ᵥ kc x i) := by
    have h := congrFun (congrFun (TS (d := d) (Q := Q) hS.1) i) i
    rw [Sm, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul] at h
    exact h.symm
  have hAsym_dot : ∀ u w : ι → ℝ, u ⬝ᵥ (A *ᵥ w) = (A *ᵥ u) ⬝ᵥ w := by
    intro u w
    conv_lhs => rw [← hsym]
    rw [dot_tmul]
  have hqA : qf A (kc x i) = qf (Gm b x i) (kc x i) - b i / 2 * Q i i ^ 2 := by
    rw [Gm, qf_add, qf_smul, ← hAdef]
    have : qf (Matrix.single i i (1:ℝ)) (kc x i) = Q i i ^ 2 := by
      rw [qf, single_mv, dotProduct_smul, dot_ei, smul_eq_mul, sq]
      rfl
    rw [this]; ring
  have hpq : P i * Q i i = -(b i / 2) * tau d x i i + (d * b i / 2) * Q i i ^ 2
      - d * (1 - d) * qf (Gm b x i) (kc x i) := by
    have h := congrFun hvec i
    have h1 : ((Mm d Q)ᵀ *ᵥ (Hm b d x i *ᵥ kc x i)) i
        = (Hm b d x i *ᵥ kc x i) i - d * (kc x i ⬝ᵥ (Hm b d x i *ᵥ kc x i)) := by
      rw [Mm_tmv]
      rfl
    have h2 : (Hm b d x i *ᵥ kc x i) i
        = (1 - d) * (b i / 2 * (tau d x i ⬝ᵥ kc x i)) - b i / 2 * Q i i := by
      have h3 : (A *ᵥ kc x i) i = -(b i / 2) * (Q i i - tau d x i ⬝ᵥ kc x i) := by
        rw [← ei_dot i (A *ᵥ kc x i), hAsym_dot, hAe, smul_dotProduct, sub_dotProduct, ei_dot]
        rfl
      have h4 : (ei i : ι → ℝ) i = 1 := by simp [ei]
      rw [hHk]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h3, h4]
      ring
    have h5 : kc x i ⬝ᵥ (Hm b d x i *ᵥ kc x i)
        = (1 - d) * qf A (kc x i) - d * b i / 2 * Q i i ^ 2 := by
      rw [hHk, dotProduct_sub, dotProduct_smul, dotProduct_smul, dot_ei]
      simp only [smul_eq_mul, qf]
      have : kc x i i = Q i i := rfl
      rw [this]; ring
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [h1, h2, h5, hqA] at h
    have h6 : tau d x i ⬝ᵥ kc x i = tau d x i ⬝ᵥ kc x i := rfl
    linear_combination (1/2 : ℝ) * h - (b i / 2) * hq
  refine ⟨hGsym, hGe, hq, hpq, fun v => ?_, ?_⟩
  · have h := congrArg (fun M => qf M v) hFA
    have h1 : qf ((Mm d Q)ᵀ * Matrix.single i i 1 * Mm d Q) v
        = (v i - d * (Q i ⬝ᵥ v)) ^ 2 := by
      rw [qf_conj, qf, single_mv, dotProduct_smul, dot_ei, smul_eq_mul, sq, Mm_mv]
      rfl
    have h2 : qf (Lm d Q (Matrix.single i i 1)) v
        = (v i + (1 - d) * (Q i ⬝ᵥ v)) ^ 2 - (1 - d) * (Q i ⬝ᵥ v) ^ 2 := by
      have h3 : ∀ w : ι → ℝ, qf (Matrix.single i i (1:ℝ)) w = w i ^ 2 := by
        intro w
        rw [qf, single_mv, dotProduct_smul, dot_ei, smul_eq_mul, sq]
      rw [qf_Lm, h3, h3, Sm_mulVec]
      rfl
    have h4 : Lm d Q (Gm b x i)
        = Lm d Q A + (b i / 2) • Lm d Q (Matrix.single i i 1) := by
      simp only [Lm, Gm, ← hAdef, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul]
      module
    simp only [FAm, ← hQdef, ← hPdef, ← hAdef, qf_add, qf_sub, qf_smul, qf_vecMulVec] at h
    rw [h1] at h
    have h0 : qf (0 : Matrix ι ι ℝ) v = 0 := by simp [qf]
    rw [h0] at h
    rw [h4, qf_add, qf_smul, h2]
    linear_combination h
  · have hH : Hm b d x i = (1 - d) • Gm b x i - (b i / 2) • Matrix.single i i 1 := by
      rw [Hm, Gm, ← hAdef]
      module
    have hHk' : Hm b d x i *ᵥ kc x i
        = (1 - d) • (Gm b x i *ᵥ kc x i) - (b i / 2 * Q i i) • ei i := by
      rw [hH, sub_mulVec, smul_mulVec, smul_mulVec, single_mv, smul_smul]
      rfl
    ext j
    have h := congrFun hvec j
    rw [hHk', mulVec_sub, mulVec_smul, mulVec_smul, Mm_tmv d Q (ei i), hQte] at h
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    linear_combination h

/-- The never-trade matrix: `L_{Q~}(G)` has rank one. -/
lemma qf_L_Qt [Nonempty ι] (hb : ∀ i, 0 < b i) (hF : Fm b (d, x) = 0) (hS : Stab d (Qm x))
    (hd : d ≤ 1) (i : ι) (hq : Qm x i i ≠ 0) (v : ι → ℝ) :
    qf (Lm d (Qt (Qm x) i) (Gm b x i)) v
      = b i * tau d x i i / (2 * Qm x i i ^ 2) * (Qm x i ⬝ᵥ v) ^ 2 := by
  obtain ⟨hGsym, -, -, hpq, hL, hu⟩ := zero_ids hb hF hS hd i
  set G := Gm b x i with hG
  set Q := Qm x with hQ
  set k := kc x i with hk
  set q := Q i i with hqdef
  set l := Q i ⬝ᵥ v with hl
  have hQt : Qt Q i *ᵥ v = Q *ᵥ v - (l / q) • k := by
    rw [Qt, sub_mulVec, smul_mulVec, vmv, smul_smul, ← hqdef, ← hl]
    congr 2
    field_simp
  have hexp : ∀ (a : ι → ℝ) (s : ℝ),
      qf G (a - s • k) = qf G a - 2 * s * ((G *ᵥ k) ⬝ᵥ a) + s ^ 2 * qf G k := by
    intro a s
    have h1 : k ⬝ᵥ (G *ᵥ a) = (G *ᵥ k) ⬝ᵥ a := by
      conv_lhs => rw [← hGsym]
      rw [dot_tmul]
    have h2 : a ⬝ᵥ (G *ᵥ k) = (G *ᵥ k) ⬝ᵥ a := dotProduct_comm _ _
    simp only [qf, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, h1, h2]
    ring
  have hS1 : Sm d (Qt Q i) *ᵥ v = Sm d Q *ᵥ v - ((1 - d) * (l / q)) • k := by
    rw [Sm_mulVec, Sm_mulVec, hQt, smul_sub, smul_smul]
    abel
  have hMv : (G *ᵥ k) ⬝ᵥ (Sm d Q *ᵥ v) - (G *ᵥ k) ⬝ᵥ (Q *ᵥ v)
      = ((Mm d Q)ᵀ *ᵥ (G *ᵥ k)) ⬝ᵥ v := by
    rw [← dotProduct_sub, dotProduct_comm ((Mm d Q)ᵀ *ᵥ (G *ᵥ k)), dot_tmul, dotProduct_comm,
      Sm_mulVec, Mm_mv]
    congr 1
    module
  have hu' := congrArg (· ⬝ᵥ v) hu
  simp only [smul_dotProduct, add_dotProduct, smul_eq_mul, ei_dot] at hu'
  have hLv := hL v
  rw [qf_Lm, ← hl] at hLv
  rw [qf_Lm, hS1, hQt, hexp, hexp]
  have key : qf G (Sm d Q *ᵥ v) - 2 * ((1 - d) * (l / q)) * ((G *ᵥ k) ⬝ᵥ (Sm d Q *ᵥ v))
        + ((1 - d) * (l / q)) ^ 2 * qf G k
      - (1 - d) * (qf G (Q *ᵥ v) - 2 * (l / q) * ((G *ᵥ k) ⬝ᵥ (Q *ᵥ v)) + (l / q) ^ 2 * qf G k)
      = (qf G (Sm d Q *ᵥ v) - (1 - d) * qf G (Q *ᵥ v))
        - (l / q) * (2 * (1 - d) * (((Mm d Q)ᵀ *ᵥ (G *ᵥ k)) ⬝ᵥ v))
        - d * (1 - d) * (l / q) ^ 2 * qf G k := by
    rw [← hMv]; ring
  have h2 : 2 * (1 - d) * (((Mm d Q)ᵀ *ᵥ (G *ᵥ k)) ⬝ᵥ v)
      = q * (Pv b x ⬝ᵥ v + b i * v i) - (b i * d * q - Pv b x i) * l := by
    linear_combination -hu'
  rw [key, hLv, h2]
  field_simp
  linear_combination (-2 * l ^ 2) * hpq

end Zeros
/-! ## Bounds -/

section Bounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ι → ℝ} {d : ℝ} {x : Unk ι}

def gam [Nonempty ι] (b : ι → ℝ) : ℝ := univ.sup' univ_nonempty fun i => 1 - (b i)⁻¹ / Bs b

lemma gam_props [Nonempty ι] (hb : ∀ i, 0 < b i) : 0 ≤ gam b ∧ gam b < 1 ∧
    ∀ i, (b i)⁻¹ / Bs b ≤ 1 - 0 ∧ 1 - (b i)⁻¹ / Bs b ≤ gam b := by
  have hB := Bs_pos hb
  have h1 : ∀ i, (b i)⁻¹ / Bs b ≤ 1 := fun i => by
    rw [div_le_one hB]
    exact single_le_sum (f := fun i => (b i)⁻¹) (fun j _ => (inv_pos.2 (hb j)).le) (mem_univ i)
  have h2 : ∀ i, 1 - (b i)⁻¹ / Bs b ≤ gam b := fun i =>
    le_sup' (fun i => 1 - (b i)⁻¹ / Bs b) (mem_univ i)
  obtain ⟨i0⟩ := (inferInstance : Nonempty ι)
  refine ⟨le_trans (sub_nonneg.2 (h1 i0)) (h2 i0), ?_, fun i => ⟨by simpa using h1 i, h2 i⟩⟩
  rw [gam, sup'_lt_iff]
  intro i _
  have := div_pos (inv_pos.2 (hb i)) hB
  linarith

lemma qf_diag (v : ι → ℝ) : qf (diagonal b) v = nb b v := by
  simp only [qf, nb, dotProduct, mulVec_diagonal]
  exact sum_congr rfl fun i _ => by ring

lemma nb_nonneg (hb : ∀ i, 0 < b i) (v : ι → ℝ) : 0 ≤ nb b v :=
  sum_nonneg fun i _ => mul_nonneg (hb i).le (sq_nonneg _)

lemma nb_pos (hb : ∀ i, 0 < b i) (v : ι → ℝ) (hv : v ≠ 0) : 0 < nb b v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  exact sum_pos' (fun i _ => mul_nonneg (hb i).le (sq_nonneg _))
    ⟨i, mem_univ _, mul_pos (hb i) (by simpa using pow_two_pos_of_ne_zero hi)⟩

lemma le_nb (hb : ∀ i, 0 < b i) (v : ι → ℝ) (i : ι) : b i * v i ^ 2 ≤ nb b v :=
  single_le_sum (f := fun i => b i * v i ^ 2) (fun i _ => mul_nonneg (hb i).le (sq_nonneg _))
    (mem_univ i)

lemma nb_ei (i : ι) : nb b (ei i) = b i := by
  simp [nb, ei, Pi.single_apply, ite_pow]

lemma sum_sq_le (hb : ∀ i, 0 < b i) [Nonempty ι] (w : ι → ℝ) : (∑ i, w i) ^ 2 ≤ Bs b * nb b w := by
  have hB := Bs_pos hb
  set m := (∑ i, w i) / Bs b with hm
  have h : 0 ≤ ∑ i, b i * (w i - m * (b i)⁻¹) ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (hb i).le (sq_nonneg _)
  have e : ∑ i, b i * (w i - m * (b i)⁻¹) ^ 2
      = nb b w - 2 * m * (∑ i, w i) + m ^ 2 * Bs b := by
    rw [nb, Bs, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := (hb i).ne'
    field_simp
    ring
  rw [e] at h
  have e2 : (∑ i, w i) = m * Bs b := (div_mul_cancel₀ _ hB.ne').symm
  rw [e2] at h ⊢
  nlinarith [mul_nonneg hB.le h]

/-- Cauchy-Schwarz for a symmetric positive semidefinite matrix. -/
lemma psd_cs (G : Matrix ι ι ℝ) (hG : Gᵀ = G) (h : ∀ v, 0 ≤ qf G v) (u v : ι → ℝ) :
    (u ⬝ᵥ (G *ᵥ v)) ^ 2 ≤ qf G u * qf G v := by
  have h1 : v ⬝ᵥ (G *ᵥ u) = u ⬝ᵥ (G *ᵥ v) := by
    conv_lhs => rw [← hG]
    rw [dot_tmul, dotProduct_comm]
  have h2 : ∀ s : ℝ, 0 ≤ qf G v * (s * s) + (2 * (u ⬝ᵥ (G *ᵥ v))) * s + qf G u := by
    intro s
    have h3 := h (u + s • v)
    have e : qf G (u + s • v) = qf G v * (s * s) + (2 * (u ⬝ᵥ (G *ᵥ v))) * s + qf G u := by
      simp only [qf, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, h1]
      ring
    rwa [e] at h3
  have := discrim_le_zero h2
  unfold discrim at this
  nlinarith

lemma Phi0_bound [Nonempty ι] (hb : ∀ i, 0 < b i) (hF : Fm b (d, x) = 0) (hS : Stab d (Qm x))
    (hd : d ≤ 1) (v : ι → ℝ) :
    ∑ i, qf (Gm b x i) v ≤ (nb b v - (∑ i, v i) ^ 2 / Bs b) / 2 := by
  have hB := (Bs_pos hb).ne'
  set Q := Qm x with hQ
  set J : Matrix ι ι ℝ := vecMulVec (fun _ => 1) (fun _ => 1) with hJ
  set Φ0 : Matrix ι ι ℝ := (1/2 : ℝ) • (diagonal b - (Bs b)⁻¹ • J) with hΦ0
  have hqJ : ∀ w, qf J w = (∑ i, w i) ^ 2 := by
    intro w
    rw [hJ, qf_vecMulVec, sq]
    simp [dotProduct]
  have hqΦ : ∀ w, qf Φ0 w = (nb b w - (∑ i, w i) ^ 2 / Bs b) / 2 := by
    intro w
    rw [hΦ0, qf_smul, qf_sub, qf_smul, qf_diag, hqJ]
    ring
  have hsum : ∀ w, qf (∑ i, Gm b x i) w = ∑ i, qf (Gm b x i) w := by
    intro w
    simp only [qf, sum_mulVec, dotProduct_sum]
  have hLsum : Lm d Q (∑ i, Gm b x i) = ∑ i, Lm d Q (Gm b x i) := by
    simp only [Lm, Matrix.mul_sum, Matrix.sum_mul, sum_add_distrib, sum_sub_distrib, smul_add,
      smul_sum]
  have hqsum : ∀ (M : ι → Matrix ι ι ℝ) w, qf (∑ i, M i) w = ∑ i, qf (M i) w := by
    intro M w
    simp only [qf, sum_mulVec, dotProduct_sum]
  have hcol : ∀ w, ∑ i, (Q *ᵥ w) i = 0 := by
    intro w
    simp only [mulVec, dotProduct]
    rw [sum_comm]
    simp [← sum_mul, hQ, colsum]
  have key : ∀ w, 0 ≤ qf (Lm d Q (Φ0 - ∑ i, Gm b x i)) w := by
    intro w
    set lw := Q *ᵥ w with hlw
    have h1 : qf (Lm d Q (∑ i, Gm b x i)) w
        = (∑ i, b i * w i * lw i) - d / 2 * nb b lw := by
      rw [hLsum, hqsum]
      have h2 : ∀ i, qf (Lm d Q (Gm b x i)) w
          = (Pv b x ⬝ᵥ w) * lw i + (b i * w i * lw i - d / 2 * (b i * lw i ^ 2)) := by
        intro i
        obtain ⟨-, -, -, -, h, -⟩ := zero_ids hb hF hS hd i
        rw [h w]
        have : Qm x i ⬝ᵥ w = lw i := rfl
        rw [this]; ring
      rw [sum_congr rfl fun i _ => h2 i, sum_add_distrib, ← mul_sum, hcol, mul_zero, zero_add,
        sum_sub_distrib, nb, mul_sum]
    have h3 : qf (Lm d Q Φ0) w
        = ((nb b (w + (1 - d) • lw) - (∑ i, w i) ^ 2 / Bs b)
            - (1 - d) * nb b lw) / 2 := by
      have h4 : ∑ i, (w + (1 - d) • lw) i = ∑ i, w i := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
        rw [hlw, hcol, mul_zero, add_zero]
      rw [qf_Lm, Sm_mulVec, ← hlw, hqΦ, hqΦ, h4, hlw, hcol]
      ring
    have h5 : qf (Lm d Q (Φ0 - ∑ i, Gm b x i)) w
        = (nb b (w - d • lw) - (∑ i, w i) ^ 2 / Bs b) / 2 := by
      rw [Lm_sub, qf_sub, h3, h1]
      have e : nb b (w + (1 - d) • lw) - (1 - d) * nb b lw
          - 2 * (∑ i, b i * w i * lw i) + d * nb b lw = nb b (w - d • lw) := by
        simp only [nb, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [← e]; ring
    rw [h5]
    have h6 : ∑ i, (w - d • lw) i = ∑ i, w i := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum]
      rw [hlw, hcol, mul_zero, sub_zero]
    have h7 := sum_sq_le hb (w - d • lw)
    rw [h6] at h7
    have : (∑ i, w i) ^ 2 / Bs b ≤ nb b (w - d • lw) := by
      rw [div_le_iff₀ (Bs_pos hb), mul_comm]; exact h7
    linarith
  have h := L_nonneg hS hd _ key v
  rw [qf_sub, hqΦ, hsum] at h
  linarith

/-- The bounds that hold at every zero with `G_i ≥ 0`. -/
lemma bounds1 [Nonempty ι] (hb : ∀ i, 0 < b i) (hF : Fm b (d, x) = 0) (hS : Stab d (Qm x))
    (hd0 : 0 ≤ d) (hd : d ≤ 1) (hG : ∀ i v, 0 ≤ qf (Gm b x i) v) :
    (∀ i, 0 ≤ tau d x i i ∧ tau d x i i ≤ gam b) ∧
    (∀ i v, b i * (tau d x i ⬝ᵥ v) ^ 2 ≤ 2 * tau d x i i * qf (Gm b x i) v) ∧
    (∀ v, nb b (Tm d (Qm x) *ᵥ v) ≤ gam b * nb b v) ∧
    (∀ i, tau d x i i / (2 * Bs b) ≤ -(Pv b x i * Qm x i i)) := by
  have hB := Bs_pos hb
  have hsum := Phi0_bound hb hF hS hd
  have hGid : ∀ i, qf (Gm b x i) (ei i) = b i / 2 * tau d x i i := by
    intro i
    obtain ⟨-, hGe, -⟩ := zero_ids hb hF hS hd i
    rw [qf, hGe, dotProduct_smul, ei_dot, smul_eq_mul]
  have ht : ∀ i, 0 ≤ tau d x i i ∧ tau d x i i ≤ gam b := by
    intro i
    have hbi := hb i
    have h1 := hG i (ei i)
    rw [hGid] at h1
    have h2 : qf (Gm b x i) (ei i) ≤ ∑ j, qf (Gm b x j) (ei i) :=
      single_le_sum (f := fun j => qf (Gm b x j) (ei i)) (fun j _ => hG j _) (mem_univ i)
    have h3 := h2.trans (hsum (ei i))
    have h4 : ∑ j, (ei i : ι → ℝ) j = 1 := by simp [ei]
    rw [hGid, nb_ei, h4, one_pow] at h3
    refine ⟨nonneg_of_mul_nonneg_right h1 (by positivity), ?_⟩
    refine le_trans ?_ ((gam_props hb).2.2 i).2
    have e : b i * (1 - (b i)⁻¹ / Bs b) = b i - 1 / Bs b := by
      field_simp
    refine le_of_mul_le_mul_left ?_ hbi
    rw [e]
    linarith
  have hcs : ∀ i v, b i * (tau d x i ⬝ᵥ v) ^ 2 ≤ 2 * tau d x i i * qf (Gm b x i) v := by
    intro i v
    obtain ⟨hsym, hGe, -⟩ := zero_ids hb hF hS hd i
    have h := psd_cs (Gm b x i) hsym (hG i) v (ei i)
    rw [hGe, dotProduct_smul, smul_eq_mul, dotProduct_comm v, hGid] at h
    have hbi := hb i
    have : (b i / 2) * ((b i / 2) * (tau d x i ⬝ᵥ v) ^ 2)
        ≤ (b i / 2) * (tau d x i i * qf (Gm b x i) v) := by
      nlinarith
    have := le_of_mul_le_mul_left this (by positivity : 0 < b i / 2)
    linarith
  have hT : ∀ v, nb b (Tm d (Qm x) *ᵥ v) ≤ gam b * nb b v := by
    intro v
    have h1 : nb b (Tm d (Qm x) *ᵥ v) ≤ ∑ i, 2 * gam b * qf (Gm b x i) v := by
      refine sum_le_sum fun i _ => ?_
      have e : (Tm d (Qm x) *ᵥ v) i = tau d x i ⬝ᵥ v := rfl
      rw [e]
      exact (hcs i v).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ht i).2 zero_le_two) (hG i v))
    rw [← mul_sum] at h1
    have h2 : ∑ i, qf (Gm b x i) v ≤ nb b v / 2 := by
      refine (hsum v).trans ?_
      have : 0 ≤ (∑ i, v i) ^ 2 / Bs b := div_nonneg (sq_nonneg _) hB.le
      linarith
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two (gam_props hb).1)
    linarith
  refine ⟨ht, hcs, hT, fun i => ?_⟩
  obtain ⟨hsym, hGe, hq, hpq, -, -⟩ := zero_ids hb hF hS hd i
  set t := tau d x i i with htdef
  set q := Qm x i i with hqdef
  set s := tau d x i ⬝ᵥ kc x i with hsdef
  set κ := qf (Gm b x i) (kc x i) with hκ
  have hbi := hb i
  have hκ0 : 0 ≤ κ := hG i _
  rcases (ht i).1.eq_or_lt with h0 | h0
  all_goals rw [← htdef] at h0
  · have hτ : tau d x i = 0 := by
      ext j
      have h := hcs i (ei j)
      rw [← htdef, ← h0, mul_zero, zero_mul, dot_ei] at h
      have : tau d x i j ^ 2 ≤ 0 := by
        by_contra hc
        exact absurd h (not_le.2 (mul_pos hbi (not_le.1 hc)))
      simpa using pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
    have : q = 0 := by
      rw [hq, hsdef, hτ, zero_dotProduct, mul_zero, add_zero, ← h0]
    rw [this, ← h0]; simp
  have hs : b i / 2 * s ^ 2 ≤ t * κ := by
    have h := hcs i (kc x i)
    linarith
  have htg : t ≤ 1 - (b i)⁻¹ / Bs b := by
    have h1 := hG i (ei i)
    have h2 : qf (Gm b x i) (ei i) ≤ ∑ j, qf (Gm b x j) (ei i) :=
      single_le_sum (f := fun j => qf (Gm b x j) (ei i)) (fun j _ => hG j _) (mem_univ i)
    have h3 := h2.trans (hsum (ei i))
    have h4 : ∑ j, (ei i : ι → ℝ) j = 1 := by simp [ei]
    rw [hGid, nb_ei, h4, one_pow, ← htdef] at h3
    have e : b i * (1 - (b i)⁻¹ / Bs b) = b i - 1 / Bs b := by
      field_simp
    refine le_of_mul_le_mul_left ?_ hbi
    rw [e]
    linarith
  have hθ : 0 < (b i)⁻¹ / Bs b := div_pos (inv_pos.2 hbi) hB
  have ht1 : t < 1 := lt_of_le_of_lt htg (by linarith)
  set c := 1 - d with hc
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  have hc1 : c ≤ 1 := by rw [hc]; linarith
  set w := 1 - c * t with hw
  have hw0 : 0 < w := by
    have : c * t ≤ t := by nlinarith
    rw [hw]; linarith
  have hw1 : w ≤ 1 := by
    have := mul_nonneg hc0 h0.le
    rw [hw]; linarith
  set E := t ^ 2 - d * t * q ^ 2 + d * c * s ^ 2 with hE
  have hE1 : t ^ 2 * (1 - t) ≤ w * E := by
    have e : w * E = t ^ 2 * (1 - t) + d * c * (w * s - t ^ 2) ^ 2 := by
      have hd' : d = 1 - c := by rw [hc]; ring
      rw [hE, hq, hw, hd']; ring
    rw [e]
    have := mul_nonneg (mul_nonneg hd0 hc0) (sq_nonneg (w * s - t ^ 2))
    linarith
  have hE0 : 0 ≤ E := by
    have : 0 ≤ w * E := le_trans (mul_nonneg (sq_nonneg _) (by linarith)) hE1
    exact nonneg_of_mul_nonneg_right this hw0
  have hE2 : t ^ 2 * (1 - t) ≤ E := by
    have := mul_le_mul_of_nonneg_right hw1 hE0
    linarith
  have h5 : b i / 2 * E ≤ t * -(Pv b x i * q) := by
    have h6 := mul_le_mul_of_nonneg_left hs (mul_nonneg hd0 hc0)
    have e : t * -(Pv b x i * q)
        = b i / 2 * (t ^ 2 - d * t * q ^ 2) + d * c * (t * κ) := by
      rw [hpq]; ring
    rw [e, hE]
    linarith
  have h7 : t * (t / (2 * Bs b)) ≤ t * -(Pv b x i * q) := by
    refine le_trans ?_ h5
    have h8 : t ^ 2 * ((b i)⁻¹ / Bs b) ≤ E :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)) hE2
    have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : (0:ℝ) ≤ b i / 2)
    have e : b i / 2 * (t ^ 2 * ((b i)⁻¹ / Bs b)) = t * (t / (2 * Bs b)) := by
      have := hbi.ne'
      field_simp
    linarith
  exact le_of_mul_le_mul_left h7 h0

/-! ### Constants depending on `b` only -/

def Cq [Nonempty ι] (b : ι → ℝ) : ℝ := ∑ i, ∑ j, 2 * Real.sqrt (b j * (b i)⁻¹) / (1 - gam b)
def Cy (b : ι → ℝ) : ℝ := ∑ k, 2 * Real.sqrt (b k)⁻¹
def Cu (b : ι → ℝ) : ℝ := ∑ k, 4 * (b k * Real.sqrt (b k)⁻¹)
def Clam [Nonempty ι] (b : ι → ℝ) : ℝ :=
  ∑ i, Cy b * (Cu b + b i / 2 * Cq b * Cy b) / (1 - gam b)
def K3 [Nonempty ι] (b : ι → ℝ) : ℝ := 1 + Fintype.card ι * Cq b
def K5 [Nonempty ι] (b : ι → ℝ) : ℝ := ∑ i, ∑ k, 2 * (b i)⁻¹ * b k * Clam b
def KT [Nonempty ι] (b : ι → ℝ) : ℝ := K5 b * K3 b
def KL [Nonempty ι] (b : ι → ℝ) : ℝ := K5 b * K3 b ^ 2 + 1
def K6 [Nonempty ι] (b : ι → ℝ) : ℝ :=
  ∑ i, (b i / 2 * KL b + Clam b * KL b * (∑ j, b j) * Cq b
    + b i * (Fintype.card ι * KT b))
def qn (x : Unk ι) : ℝ := ‖(fun i => Qm x i : ι → ι → ℝ)‖

lemma const_nonneg [Nonempty ι] (hb : ∀ i, 0 < b i) :
    0 ≤ Cq b ∧ 0 ≤ Cy b ∧ 0 ≤ Cu b ∧ 0 ≤ Clam b ∧ 0 ≤ K3 b ∧ 0 ≤ K5 b ∧ 0 ≤ KT b
      ∧ 0 < KL b := by
  have hg : 0 < 1 - gam b := sub_pos.2 (gam_props hb).2.1
  have h1 : 0 ≤ Cq b := sum_nonneg fun i _ => sum_nonneg fun j _ =>
    div_nonneg (by positivity) hg.le
  have h2 : 0 ≤ Cy b := sum_nonneg fun i _ => by positivity
  have h3 : 0 ≤ Cu b := sum_nonneg fun i _ => by
    have := (hb i).le
    positivity
  have h4 : 0 ≤ Clam b := sum_nonneg fun i _ => by
    have := (hb i).le
    exact div_nonneg (by positivity) hg.le
  have h5 : 0 ≤ K3 b := by unfold K3; positivity
  have h6 : 0 ≤ K5 b := sum_nonneg fun i _ => sum_nonneg fun k _ => by
    have := (hb i).le; have := (hb k).le
    positivity
  have h7 : 0 ≤ KT b := mul_nonneg h6 h5
  have h8 : 0 < KL b := by
    have : 0 ≤ K5 b * K3 b ^ 2 := mul_nonneg h6 (sq_nonneg _)
    unfold KL; linarith
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Entry bound for `Q`, from the contraction property of `T`. -/
lemma Q_bound [Nonempty ι] (hb : ∀ i, 0 < b i) (hdet : (Sm d (Qm x)).det ≠ 0)
    (hd0 : 0 ≤ d) (hd : d ≤ 1)
    (hT : ∀ v, nb b (Tm d (Qm x) *ᵥ v) ≤ gam b * nb b v) (i j : ι) : |Qm x i j| ≤ Cq b := by
  obtain ⟨hg0, hg1, -⟩ := gam_props hb
  set Q := Qm x with hQ
  have key : ∀ v, nb b (Q *ᵥ v) ≤ 4 / (1 - gam b) ^ 2 * nb b v := by
    intro v
    have h1 := hT (Sm d Q *ᵥ v)
    rw [mulVec_mulVec, TS hdet] at h1
    have h2 : gam b * nb b (Sm d Q *ᵥ v)
        ≤ 2 / (1 - gam b) * nb b v + (1 + gam b) / 2 * nb b (Q *ᵥ v) := by
      simp only [nb, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun k _ => ?_
      rw [Sm_mulVec]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      set X := v k with hX
      set Y := (Q *ᵥ v) k with hY
      have h3 : gam b * (X + (1 - d) * Y) ^ 2
          ≤ 2 / (1 - gam b) * X ^ 2 + (1 + gam b) / 2 * Y ^ 2 := by
        set Z := (1 - d) * Y with hZ
        have hZ2 : Z ^ 2 ≤ Y ^ 2 := by
          rw [hZ, mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by linarith) (by linarith))
        have h4 : gam b * (X + Z) ^ 2
            ≤ 2 / (1 - gam b) * X ^ 2 + (1 + gam b) / 2 * Z ^ 2 := by
          have hg : 0 < 1 - gam b := by linarith
          rw [div_mul_eq_mul_div, div_add' _ _ _ hg.ne', le_div_iff₀ hg]
          nlinarith [sq_nonneg ((1 - gam b) * Z - 2 * gam b * X),
            mul_nonneg (mul_nonneg hg.le (by linarith : (0:ℝ) ≤ 2 + gam b)) (sq_nonneg X)]
        exact h4.trans (by
          have := mul_le_mul_of_nonneg_left hZ2 (by linarith : (0:ℝ) ≤ (1 + gam b) / 2)
          linarith)
      have := mul_le_mul_of_nonneg_left h3 (hb k).le
      linarith
    have h5 := h1.trans h2
    have h6 : (1 - gam b) / 2 * nb b (Q *ᵥ v) ≤ 2 / (1 - gam b) * nb b v := by linarith
    have hg : 0 < 1 - gam b := by linarith
    have e : 4 / (1 - gam b) ^ 2 * nb b v
        = (2 / (1 - gam b) * nb b v) / ((1 - gam b) / 2) := by
      field_simp
      ring
    rw [e, le_div_iff₀ (by positivity), mul_comm]
    exact h6
  have h1 := (le_nb hb (Q *ᵥ ei j) i).trans (key (ei j))
  rw [nb_ei, mv_ei] at h1
  simp only at h1
  have hg : 0 < 1 - gam b := by linarith
  have h2 : Q i j ^ 2 ≤ (2 * Real.sqrt (b j * (b i)⁻¹) / (1 - gam b)) ^ 2 := by
    have hbi := hb i
    rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg (hb j).le (inv_nonneg.2 hbi.le))]
    refine le_of_mul_le_mul_left ?_ hbi
    refine h1.trans (le_of_eq ?_)
    field_simp
    ring
  have h3 := abs_le_abs_of_nonneg (div_nonneg (by positivity) hg.le : (0:ℝ) ≤
    2 * Real.sqrt (b j * (b i)⁻¹) / (1 - gam b)) (le_refl _)
  have h4 := (sq_le_sq₀ (abs_nonneg (Q i j))
    (div_nonneg (by positivity) hg.le : (0:ℝ) ≤ 2 * Real.sqrt (b j * (b i)⁻¹) / (1 - gam b))).1
    (by rwa [sq_abs])
  refine h4.trans ?_
  unfold Cq
  refine le_trans ?_ (single_le_sum (fun a _ => sum_nonneg fun c _ =>
    div_nonneg (by positivity) hg.le) (mem_univ i))
  exact single_le_sum (f := fun j => 2 * Real.sqrt (b j * (b i)⁻¹) / (1 - gam b))
    (fun c _ => div_nonneg (by positivity) hg.le) (mem_univ j)

/-- The uniform bounds: `G ≤ C‖l‖` and `‖l‖ ≤ K t`. -/
lemma bounds2 [Nonempty ι] (hb : ∀ i, 0 < b i) (hF : Fm b (d, x) = 0) (hS : Stab d (Qm x))
    (hd0 : 0 ≤ d) (hd : d ≤ 1) (hG : ∀ i v, 0 ≤ qf (Gm b x i) v)
    (hP : ∀ i, |Pv b x i| ≤ b i) (i : ι) :
    (∀ v, qf (Gm b x i) v ≤ Clam b * ‖Qm x i‖ * nb b v) ∧
    ‖tau d x i‖ ≤ KT b * tau d x i i ∧ ‖Qm x i‖ ≤ KL b * tau d x i i := by
  obtain ⟨hg0, hg1, -⟩ := gam_props hb
  obtain ⟨hCq, hCy, hCu, hClam, hK3, hK5, hKT, hKL⟩ := const_nonneg hb
  obtain ⟨ht, hcs, hT, -⟩ := bounds1 hb hF hS hd0 hd hG
  obtain ⟨-, -, -, -, hL, -⟩ := zero_ids hb hF hS hd i
  have hQb := Q_bound hb hS.1 hd0 hd hT
  set l := Qm x i with hl
  set G := Gm b x i with hGdef
  have hg : 0 < 1 - gam b := by linarith
  have hlQ : ‖l‖ ≤ Cq b := (pi_norm_le_iff_of_nonneg hCq).2 fun j => by
    rw [Real.norm_eq_abs]; exact hQb i j
  have hlam : ∀ v, qf G v ≤ Clam b * ‖l‖ * nb b v := by
    have hPD : PD (diagonal b) := ⟨diagonal_transpose b, fun v hv => by
      rw [qf_diag]; exact nb_pos hb v hv⟩
    obtain ⟨v0, hv0, hmin⟩ := exists_min_ratio (diagonal b) (-G) hPD
    set lam := qf G v0 / nb b v0 with hlamdef
    have hn := nb_pos hb v0 hv0
    have hmax : ∀ v, qf G v ≤ lam * nb b v := by
      intro v
      have h := hmin v
      rw [qf_neg, qf_neg, qf_diag, qf_diag, neg_div, neg_mul] at h
      linarith
    have hlam0 : 0 ≤ lam := div_nonneg (hG i v0) hn.le
    have h0 : qf G v0 = lam * nb b v0 := (div_mul_cancel₀ _ hn.ne').symm
    set y := (Sm d (Qm x))⁻¹ *ᵥ v0 with hy
    have h1 : qf (Lm d (Qm x) G) y = qf G v0 - (1 - d) * qf G (Tm d (Qm x) *ᵥ v0) := by
      rw [hy, qf_Lm, S_R hS.1, Q_R hS.1]
    have h2 : (1 - d) * qf G (Tm d (Qm x) *ᵥ v0) ≤ lam * (gam b * nb b v0) := by
      have h3 := (hmax (Tm d (Qm x) *ᵥ v0)).trans (mul_le_mul_of_nonneg_left (hT v0) hlam0)
      exact (mul_le_of_le_one_left (hG i _) (by linarith)).trans h3
    have h4 : lam * ((1 - gam b) * nb b v0) ≤ qf (Lm d (Qm x) G) y := by
      rw [h1, h0]; linarith
    have hyk : ∀ k, |y k| ≤ 2 * Real.sqrt (b k)⁻¹ * Real.sqrt (nb b v0) := by
      intro k
      have hbk := hb k
      have e : y k = v0 k - (1 - d) * (Tm d (Qm x) *ᵥ v0) k := by
        rw [hy, Rinv hS.1, sub_mulVec, one_mulVec, smul_mulVec]
        rfl
      have h5 := le_nb hb v0 k
      have h6 := (le_nb hb (Tm d (Qm x) *ᵥ v0) k).trans (hT v0)
      have h7 : gam b * nb b v0 ≤ nb b v0 := mul_le_of_le_one_left hn.le hg1.le
      set X := v0 k
      set Y := (Tm d (Qm x) *ᵥ v0) k
      have h8 : y k ^ 2 ≤ (2 * Real.sqrt (b k)⁻¹ * Real.sqrt (nb b v0)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (inv_nonneg.2 hbk.le), Real.sq_sqrt hn.le, e]
        have h9 : (X - (1 - d) * Y) ^ 2 ≤ 2 * X ^ 2 + 2 * Y ^ 2 := by
          have h10 : ((1 - d) * Y) ^ 2 ≤ Y ^ 2 := by
            rw [mul_pow]
            exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by linarith) (by linarith))
          nlinarith [sq_nonneg (X + (1 - d) * Y)]
        refine h9.trans ?_
        have e2 : (2:ℝ) ^ 2 * (b k)⁻¹ * nb b v0 = (4 * nb b v0) / b k := by
          field_simp
          ring
        rw [e2, le_div_iff₀ hbk]
        linarith
      have := (sq_le_sq₀ (abs_nonneg (y k)) (by positivity : (0:ℝ) ≤
        2 * Real.sqrt (b k)⁻¹ * Real.sqrt (nb b v0))).1 (by rwa [sq_abs])
      exact this
    set sn := Real.sqrt (nb b v0) with hsn
    have hsn0 : 0 ≤ sn := Real.sqrt_nonneg _
    have hsn2 : sn * sn = nb b v0 := Real.mul_self_sqrt hn.le
    have hly : |l ⬝ᵥ y| ≤ ‖l‖ * (Cy b * sn) := by
      unfold dotProduct Cy
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [sum_mul, mul_sum]
      refine sum_le_sum fun k _ => ?_
      rw [abs_mul]
      exact mul_le_mul (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm l k) (hyk k)
        (abs_nonneg _) (norm_nonneg _)
    have huy : |Pv b x ⬝ᵥ y + b i * y i| ≤ Cu b * sn := by
      have h5 : |Pv b x ⬝ᵥ y| ≤ ∑ k, 2 * (b k * Real.sqrt (b k)⁻¹) * sn := by
        unfold dotProduct
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
        rw [abs_mul]
        exact (mul_le_mul (hP k) (hyk k) (abs_nonneg _) (hb k).le).trans (le_of_eq (by ring))
      have h6 : |b i * y i| ≤ ∑ k, 2 * (b k * Real.sqrt (b k)⁻¹) * sn := by
        refine le_trans ?_ (single_le_sum (f := fun k => 2 * (b k * Real.sqrt (b k)⁻¹) * sn)
          (fun k _ => by have := (hb k).le; positivity) (mem_univ i))
        rw [abs_mul, abs_of_pos (hb i)]
        exact (mul_le_mul_of_nonneg_left (hyk i) (hb i).le).trans (le_of_eq (by ring))
      refine (abs_add_le _ _).trans ((add_le_add h5 h6).trans (le_of_eq ?_))
      unfold Cu
      rw [sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    have h5 : qf (Lm d (Qm x) G) y ≤ ‖l‖ * (Cy b * (Cu b + b i / 2 * Cq b * Cy b)) * nb b v0 := by
      rw [hL y]
      have hbi := (hb i).le
      set A := Pv b x ⬝ᵥ y + b i * y i
      set B' := l ⬝ᵥ y
      have h6 : A * B' ≤ (Cu b * sn) * (‖l‖ * (Cy b * sn)) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul huy hly (abs_nonneg _) (mul_nonneg hCu hsn0)
      have h7 : -(d * b i / 2) * B' ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) (sq_nonneg _)
      have h8 : 0 ≤ ‖l‖ * (Cy b * (b i / 2 * Cq b * Cy b)) * nb b v0 := by
        have := norm_nonneg l
        have := hn.le
        positivity
      have e : ‖l‖ * (Cy b * (Cu b + b i / 2 * Cq b * Cy b)) * nb b v0
          = (Cu b * sn) * (‖l‖ * (Cy b * sn))
            + ‖l‖ * (Cy b * (b i / 2 * Cq b * Cy b)) * nb b v0 := by
        rw [← hsn2]; ring
      rw [e]
      linarith
    have h6 : lam * (1 - gam b) ≤ ‖l‖ * (Cy b * (Cu b + b i / 2 * Cq b * Cy b)) := by
      refine le_of_mul_le_mul_right ?_ hn
      rw [mul_assoc]
      exact h4.trans h5
    have h7 : lam ≤ Clam b * ‖l‖ := by
      have h8 : lam ≤ Cy b * (Cu b + b i / 2 * Cq b * Cy b) / (1 - gam b) * ‖l‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hg]
        linarith
      refine h8.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      unfold Clam
      exact single_le_sum (f := fun i => Cy b * (Cu b + b i / 2 * Cq b * Cy b) / (1 - gam b))
        (fun k _ => by
          have := (hb k).le
          exact div_nonneg (by positivity) hg.le) (mem_univ i)
    intro v
    exact (hmax v).trans (mul_le_mul_of_nonneg_right h7 (nb_nonneg hb v))
  set t := tau d x i i with htdef
  have ht0 := (ht i).1
  have hτk : ∀ k, (tau d x i k) ^ 2 ≤ K5 b * ‖l‖ * t := by
    intro k
    have hbi := hb i
    have h := hcs i (ei k)
    rw [dot_ei, ← htdef] at h
    have h1 := hlam (ei k)
    rw [nb_ei] at h1
    have h2 := h.trans (mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two ht0))
    have h3 : (tau d x i k) ^ 2 ≤ 2 * (b i)⁻¹ * b k * Clam b * (‖l‖ * t) := by
      refine le_of_mul_le_mul_left ?_ hbi
      refine h2.trans (le_of_eq ?_)
      have := hbi.ne'
      field_simp
    refine h3.trans ?_
    rw [mul_assoc (K5 b)]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) ht0)
    unfold K5
    refine le_trans ?_ (single_le_sum (fun a _ => sum_nonneg fun c _ => by
      have := (hb a).le; have := (hb c).le
      positivity) (mem_univ i))
    exact single_le_sum (f := fun k => 2 * (b i)⁻¹ * b k * Clam b)
      (fun c _ => by have := (hb c).le; positivity) (mem_univ k)
  have hlτ : ‖l‖ ≤ K3 b * ‖tau d x i‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK3 (norm_nonneg _))).2 fun j => ?_
    have e : l j = tau d x i j + (1 - d) * ∑ m, tau d x i m * Qm x m j := by
      have h := congrFun (congrFun (TS (d := d) (Q := Qm x) hS.1) i) j
      rw [Sm, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul] at h
      exact h.symm
    have hτn : ∀ m, |tau d x i m| ≤ ‖tau d x i‖ := fun m => by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ m
    have h1 : |∑ m, tau d x i m * Qm x m j| ≤ Fintype.card ι * (‖tau d x i‖ * Cq b) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum fun m _ => ?_).trans (le_of_eq (by rw [sum_const, card_univ, nsmul_eq_mul]))
      rw [abs_mul]
      exact mul_le_mul (hτn m) (hQb m j) (abs_nonneg _) (norm_nonneg _)
    rw [Real.norm_eq_abs, e]
    refine (abs_add_le _ _).trans ?_
    have h2 : |(1 - d) * ∑ m, tau d x i m * Qm x m j|
        ≤ Fintype.card ι * (‖tau d x i‖ * Cq b) := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - d)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans h1
    refine (add_le_add (hτn j) h2).trans (le_of_eq ?_)
    unfold K3; ring
  have hτt : ‖tau d x i‖ ≤ KT b * t := by
    have h1 : ‖tau d x i‖ ^ 2 ≤ K5 b * ‖l‖ * t := by
      have h0 : 0 ≤ K5 b * ‖l‖ * t := mul_nonneg (mul_nonneg hK5 (norm_nonneg _)) ht0
      have h2 : ‖tau d x i‖ ≤ Real.sqrt (K5 b * ‖l‖ * t) :=
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k => by
          rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (hτk k)
      exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (le_of_eq (Real.sq_sqrt h0))
    have h3 : ‖tau d x i‖ * ‖tau d x i‖ ≤ (KT b * t) * ‖tau d x i‖ := by
      rw [← sq]
      refine h1.trans ?_
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlτ hK5) ht0
      refine this.trans (le_of_eq ?_)
      unfold KT; ring
    rcases (norm_nonneg (tau d x i)).eq_or_lt with h | h
    · rw [← h]; exact mul_nonneg hKT ht0
    · exact le_of_mul_le_mul_right h3 h
  refine ⟨hlam, hτt, ?_⟩
  refine hlτ.trans ((mul_le_mul_of_nonneg_left hτt hK3).trans ?_)
  have e : K3 b * (KT b * t) = (K5 b * K3 b ^ 2) * t := by unfold KT; ring
  rw [e]
  unfold KL
  exact mul_le_mul_of_nonneg_right (by linarith) ht0

end Bounds
/-! ## Lyapunov matrices from eigenvalues -/

section Eigen

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma qf_rot (G : Matrix ι ι ℝ) (a c : ℝ) (v w : ι → ℝ) :
    qf G (a • v - c • w) + qf G (c • v + a • w) = (a ^ 2 + c ^ 2) * (qf G v + qf G w) := by
  simp only [qf, mulVec_add, mulVec_sub, mulVec_smul, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- `rho_d` of an eigenvalue `al + i be`. -/
def rho (d al be : ℝ) : ℝ :=
  (1 + (1 - d) * al) ^ 2 + ((1 - d) * be) ^ 2 - (1 - d) * (al ^ 2 + be ^ 2)

lemma eig_identity (d al be : ℝ) (N G : Matrix ι ι ℝ) (v w : ι → ℝ)
    (hv : N *ᵥ v = al • v - be • w) (hw : N *ᵥ w = be • v + al • w) :
    qf (Lm d N G) v + qf (Lm d N G) w = rho d al be * (qf G v + qf G w) := by
  have h1 : Sm d N *ᵥ v = (1 + (1 - d) * al) • v - ((1 - d) * be) • w := by
    rw [Sm_mulVec, hv]; module
  have h2 : Sm d N *ᵥ w = ((1 - d) * be) • v + (1 + (1 - d) * al) • w := by
    rw [Sm_mulVec, hw]; module
  have h3 := qf_rot G (1 + (1 - d) * al) ((1 - d) * be) v w
  have h4 := qf_rot G al be v w
  rw [qf_Lm, qf_Lm, h1, h2, hv, hw, rho]
  linear_combination h3 - (1 - d) * h4

section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- A real matrix whose complex eigenvalues all lie in the open unit disc has small powers. -/
lemma small_power [Nonempty ι] (K : Matrix ι ι ℝ)
    (h : ∀ (z : ℂ) (y : ι → ℂ), y ≠ 0 → K.map Complex.ofReal *ᵥ y = z • y → ‖z‖ < 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ v : ι → ℝ, ∀ i, |((K ^ n) *ᵥ v) i| ≤ ε * ‖v‖ := by
  set A : Matrix ι ι ℂ := K.map Complex.ofReal with hA
  have hrad : spectralRadius ℂ A < 1 := by
    have := spectrum.spectralRadius_lt_of_forall_lt (a := A) (r := 1) (fun z hz => by
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hz
      obtain ⟨y, hy, h0⟩ := exists_mulVec_eq_zero_iff.2 hz
      have h1 : A *ᵥ y = z • y := by
        rw [sub_mulVec, sub_eq_zero] at h0
        rw [← h0, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
      exact_mod_cast h z y hy h1)
    simpa using this
  obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hrad
  have hr1' : r < 1 := by exact_mod_cast hr2
  have hG := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius A
  have h1 := hG.eventually_lt_const hr1
  have h2 : ∀ᶠ n : ℕ in Filter.atTop, (r:ℝ) ^ n < ε :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg
      (by exact_mod_cast hr1')).eventually_lt_const hε
  obtain ⟨n, ⟨h3, h4⟩, h5⟩ := ((h1.and h2).and (Filter.eventually_gt_atTop 0)).exists
  refine ⟨n, h5, fun v i => ?_⟩
  have h6 : ‖A ^ n‖₊ ≤ r ^ n := by
    have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.2 h5.ne'
    have h7 := ENNReal.rpow_le_rpow h3.le (Nat.cast_nonneg (α := ℝ) n)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hn, ENNReal.rpow_one, ENNReal.rpow_natCast] at h7
    exact_mod_cast h7
  have h8 : ‖A ^ n‖ ≤ ε := le_trans (by exact_mod_cast h6) h4.le
  have hmap : A ^ n = (K ^ n).map Complex.ofReal :=
    (map_pow (Complex.ofRealHom.mapMatrix : Matrix ι ι ℝ →+* Matrix ι ι ℂ) K n).symm
  have h9 := linfty_opNorm_mulVec (A ^ n) (fun j => (v j : ℂ))
  have h10 : ‖fun j => (v j : ℂ)‖ ≤ ‖v‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by
      rw [Complex.norm_real]; exact norm_le_pi_norm v j
  have h11 : ((A ^ n) *ᵥ fun j => (v j : ℂ)) i = (((K ^ n) *ᵥ v) i : ℂ) := by
    rw [hmap]
    simp [mulVec, dotProduct]
  have h12 := (norm_le_pi_norm ((A ^ n) *ᵥ fun j => (v j : ℂ)) i).trans
    (h9.trans (mul_le_mul h8 h10 (norm_nonneg _) hε.le))
  rwa [h11, Complex.norm_real, Real.norm_eq_abs] at h12

end

lemma dot_self_pos (v : ι → ℝ) (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg _)
    (Ne.symm (mt dotProduct_self_eq_zero.1 hv))

/-- Stability from the eigenvalues. -/
lemma stab_of_eigen [Nonempty ι] (d : ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1) (N : Matrix ι ι ℝ)
    (h : ∀ (al be : ℝ) (v w : ι → ℝ), (v ≠ 0 ∨ w ≠ 0) → N *ᵥ v = al • v - be • w →
      N *ᵥ w = be • v + al • w → 0 < rho d al be) : Stab d N := by
  set c := 1 - d with hc
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  have hdet : (Sm d N).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, h1⟩ := exists_mulVec_eq_zero_iff.2 h0
    rw [Sm_mulVec, ← hc] at h1
    rcases hc0.eq_or_lt with h2 | h2
    · rw [← h2, zero_smul, add_zero] at h1
      exact hv h1
    have h3 : N *ᵥ v = (-c⁻¹) • v - (0:ℝ) • (0 : ι → ℝ) := by
      rw [zero_smul, sub_zero, neg_smul]
      have h4 : c • (N *ᵥ v) = -v := eq_neg_of_add_eq_zero_right h1
      have h5 := congrArg (c⁻¹ • ·) h4
      simpa [smul_smul, inv_mul_cancel₀ h2.ne', smul_neg] using h5
    have h6 := h (-c⁻¹) 0 v 0 (Or.inl hv) h3 (by simp)
    have e : rho d (-c⁻¹) 0 = -c⁻¹ := by
      rw [rho, ← hc]
      have := h2.ne'
      field_simp
      ring
    rw [e] at h6
    have := inv_pos.2 h2
    linarith
  refine ⟨hdet, ?_⟩
  set a := Real.sqrt c with ha
  have haa : a * a = c := Real.mul_self_sqrt hc0
  set K : Matrix ι ι ℝ := a • (N * (Sm d N)⁻¹) with hK
  have hev : ∀ (z : ℂ) (y : ι → ℂ), y ≠ 0 → K.map Complex.ofReal *ᵥ y = z • y → ‖z‖ < 1 := by
    intro z y hy hz
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    set φ : Matrix ι ι ℝ →+* Matrix ι ι ℂ := Complex.ofRealHom.mapMatrix with hφ
    set u := φ (Sm d N)⁻¹ *ᵥ y with hu
    have hSu : φ (Sm d N) *ᵥ u = y := by
      rw [hu, mulVec_mulVec, ← map_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), map_one,
        one_mulVec]
    have hS' : φ (Sm d N) = 1 + (c:ℂ) • φ N := by
      ext i j
      simp [hφ, Sm, Matrix.one_apply, apply_ite Complex.ofReal, hc]
    have hK' : K.map Complex.ofReal *ᵥ y = (a:ℂ) • (φ N *ᵥ u) := by
      have : K.map Complex.ofReal = (a:ℂ) • (φ N * φ (Sm d N)⁻¹) := by
        rw [← map_mul]
        ext i j
        change ((a * (N * (Sm d N)⁻¹) i j : ℝ) : ℂ) = (a:ℂ) * (((N * (Sm d N)⁻¹) i j : ℝ) : ℂ)
        exact Complex.ofReal_mul _ _
      rw [this, smul_mulVec, ← mulVec_mulVec]
    have h1 : (a:ℂ) • (φ N *ᵥ u) = z • (u + (c:ℂ) • (φ N *ᵥ u)) := by
      rw [← hK', hz, ← hSu, hS', add_mulVec, one_mulVec, smul_mulVec]
    have hu0 : u ≠ 0 := fun h0 => hy (by rw [← hSu, h0, mulVec_zero])
    have h2 : ((a:ℂ) * (1 - a * z)) • (φ N *ᵥ u) = z • u := by
      have h3 : ((a:ℂ) * (1 - a * z)) = a - z * c := by
        have : (c:ℂ) = (a:ℂ) * a := by rw [← Complex.ofReal_mul, haa]
        rw [this]; ring
      rw [h3, sub_smul, h1, smul_add, smul_smul]
      module
    have h4 : (a:ℂ) * (1 - a * z) ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at h2
      exact hu0 ((smul_eq_zero.1 h2.symm).resolve_left hz0)
    have ha0 : (a:ℂ) ≠ 0 := left_ne_zero_of_mul h4
    have haz : 1 - (a:ℂ) * z ≠ 0 := right_ne_zero_of_mul h4
    set μ : ℂ := z / ((a:ℂ) * (1 - a * z)) with hμ
    have h5 : φ N *ᵥ u = μ • u := by
      have h6 := congrArg (((a:ℂ) * (1 - a * z))⁻¹ • ·) h2
      simp only [smul_smul, inv_mul_cancel₀ h4, one_smul] at h6
      rw [h6, hμ, div_eq_inv_mul]
    have hre : ∀ i, ∑ j, N i j * (u j).re = μ.re * (u i).re - μ.im * (u i).im := by
      intro i
      have h6 := congrArg Complex.re (congrFun h5 i)
      simpa [mulVec, dotProduct, hφ, Complex.re_sum, Complex.mul_re] using h6
    have him : ∀ i, ∑ j, N i j * (u j).im = μ.im * (u i).re + μ.re * (u i).im := by
      intro i
      have h6 := congrArg Complex.im (congrFun h5 i)
      simp only [mulVec, dotProduct, hφ, Pi.smul_apply, smul_eq_mul, Complex.mul_im,
        Complex.im_sum, RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at h6
      rw [h6]; ring
    have h7 := h μ.re μ.im (fun i => (u i).re) (fun i => (u i).im) (by
      by_contra h0
      push Not at h0
      exact hu0 (funext fun i => Complex.ext (congrFun h0.1 i) (congrFun h0.2 i)))
      (funext hre) (funext him)
    have h8 : rho d μ.re μ.im = Complex.normSq (1 + (c:ℂ) * μ) - c * Complex.normSq μ := by
      rw [rho, ← hc]
      simp [Complex.normSq_apply]
      ring
    have h9 : 1 + (c:ℂ) * μ = (1 - a * z)⁻¹ := by
      have : (c:ℂ) = (a:ℂ) * a := by rw [← Complex.ofReal_mul, haa]
      rw [hμ, this]
      field_simp
      ring
    have h10 : c * Complex.normSq μ = Complex.normSq z * (Complex.normSq (1 - a * z))⁻¹ := by
      rw [hμ, Complex.normSq_div, Complex.normSq_mul, Complex.normSq_ofReal, haa]
      have hc' : c ≠ 0 := by
        rw [← haa]
        exact mul_ne_zero (by exact_mod_cast ha0) (by exact_mod_cast ha0)
      have := (Complex.normSq_pos.2 haz).ne'
      field_simp
    rw [h8, h9, h10, map_inv₀] at h7
    have h11 : 0 < (Complex.normSq (1 - a * z))⁻¹ := inv_pos.2 (Complex.normSq_pos.2 haz)
    have h12 : Complex.normSq z < 1 := by
      by_contra h13
      have := mul_le_mul_of_nonneg_right (not_lt.1 h13) h11.le
      linarith
    rw [Complex.normSq_eq_norm_sq] at h12
    exact (sq_lt_one_iff₀ (norm_nonneg _)).1 h12
  set Nn : ℝ := (Fintype.card ι : ℝ) with hNn
  have hN0 : 0 ≤ Nn := Nat.cast_nonneg _
  obtain ⟨n, hn, hb⟩ := small_power K hev (Nn + 1)⁻¹ (inv_pos.2 (by linarith))
  set Φ : Matrix ι ι ℝ := ∑ k ∈ range n, (K ^ k)ᵀ * K ^ k with hΦ
  have hΦsym : Φ.IsSymm := by
    show Φᵀ = Φ
    rw [hΦ, transpose_sum]
    exact sum_congr rfl fun k _ => by rw [transpose_mul, transpose_transpose]
  have hqs : ∀ v, qf Φ v = ∑ k ∈ range n, ((K ^ k) *ᵥ v) ⬝ᵥ ((K ^ k) *ᵥ v) := by
    intro v
    rw [hΦ, qf, sum_mulVec, dotProduct_sum]
    exact sum_congr rfl fun k _ => by rw [← mulVec_mulVec, dot_tmul]
  have hΦPD : PD Φ := by
    refine ⟨hΦsym, fun v hv => ?_⟩
    rw [hqs]
    refine sum_pos' (fun k _ => sum_nonneg fun i _ => mul_self_nonneg _) ⟨0, mem_range.2 hn, ?_⟩
    simpa using dot_self_pos v hv
  have hΔ : Φ - Kᵀ * Φ * K = 1 - (K ^ n)ᵀ * K ^ n := by
    have h1 : Kᵀ * Φ * K = ∑ k ∈ range n, (K ^ (k+1))ᵀ * K ^ (k+1) := by
      rw [hΦ, Matrix.mul_sum, Matrix.sum_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [pow_succ, transpose_mul]
      simp only [Matrix.mul_assoc]
    have h2 := sum_range_sub' (fun k => (K ^ k)ᵀ * K ^ k) n
    rw [sum_sub_distrib, ← h1, ← hΦ] at h2
    rw [h2, pow_zero, transpose_one, Matrix.one_mul]
  have hΔPD : PD (Φ - Kᵀ * Φ * K) := by
    refine ⟨?_, fun v hv => ?_⟩
    · show _ᵀ = _
      rw [hΔ, transpose_sub, transpose_one, transpose_mul, transpose_transpose]
    rw [hΔ, qf_sub, qf_one, qf, ← mulVec_mulVec, dot_tmul, sub_pos]
    have h1 : ‖v‖ ^ 2 ≤ v ⬝ᵥ v := by
      have h2 : ‖v‖ ≤ Real.sqrt (v ⬝ᵥ v) :=
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
          rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, sq]
          exact Real.sqrt_le_sqrt
            (single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _) (mem_univ i))
      exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans
        (le_of_eq (Real.sq_sqrt (dot_self_pos v hv).le))
    have h3 : ((K ^ n) *ᵥ v) ⬝ᵥ ((K ^ n) *ᵥ v) ≤ Nn * ((Nn + 1)⁻¹ * ‖v‖) ^ 2 := by
      refine (sum_le_sum fun i _ => ?_).trans (le_of_eq (by rw [sum_const, card_univ, nsmul_eq_mul]))
      rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb v i) 2
    have h4 : Nn * ((Nn + 1)⁻¹) ^ 2 < 1 := by
      have : Nn * ((Nn + 1)⁻¹) ^ 2 = Nn / (Nn + 1) ^ 2 := by rw [inv_pow]; rfl
      rw [this, div_lt_one (by positivity)]
      nlinarith
    refine lt_of_le_of_lt h3 (lt_of_lt_of_le ?_ h1)
    rw [mul_pow, ← mul_assoc]
    have h5 : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
    have := mul_lt_mul_of_pos_right h4 h5
    linarith
  refine ⟨Φ, hΦPD, ?_, fun w hw => ?_⟩
  · show _ᵀ = _
    rw [Lm_transpose, hΦsym.eq]
  · set v := Sm d N *ᵥ w with hv
    have hwv : w = (Sm d N)⁻¹ *ᵥ v := (R_S hdet w).symm
    have hv0 : v ≠ 0 := fun h0 => hw (by rw [hwv, h0, mulVec_zero])
    have e : Real.sqrt (1 - d) • Tm d N = K := by rw [hK, ha, hc]; rfl
    rw [hwv, R_L_R hdet hd, e]
    exact hΔPD.2 v hv0

end Eigen

/-! ## The domain: closed description, no trader drops out -/

section Domain

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {b : ι → ℝ} {d : ℝ} {x : Unk ι}

/-- Closed conditions that hold at the zeros in the domain and imply membership in it. -/
def Good (b : ι → ℝ) (d : ℝ) (x : Unk ι) : Prop :=
  0 ≤ d ∧ d ≤ 1 ∧ Fm b (d, x) = 0 ∧ (Sm d (Qm x)).det ≠ 0 ∧
  (∀ i v, 0 ≤ qf (Gm b x i) v) ∧ (∀ v, nb b (Tm d (Qm x) *ᵥ v) ≤ gam b * nb b v) ∧
  (∀ i, 0 ≤ Qm x i i ∧ Pv b x i ≤ -(1 / (2 * Bs b * KL b)) ∧
    ‖Qm x i‖ ≤ KL b * Tm d (Qm x) i i ∧ |Pv b x i + b i / 2| ≤ K6 b * qn x)

lemma P_bound (hb : ∀ i, 0 < b i) (hF : Fm b (d, x) = 0) (hP : ∀ i, Pv b x i < 0) (i : ι) :
    |Pv b x i| ≤ b i := by
  obtain ⟨-, h, -⟩ := zero_basic hb hF
  have hbi := hb i
  have h1 : -(Pv b x i * (b i)⁻¹) ≤ ∑ k, -(Pv b x k * (b k)⁻¹) :=
    single_le_sum (f := fun k => -(Pv b x k * (b k)⁻¹))
      (fun k _ => neg_nonneg.2
        (mul_nonpos_of_nonpos_of_nonneg (hP k).le (inv_nonneg.2 (hb k).le))) (mem_univ i)
  have h2 : ∑ k, -(Pv b x k * (b k)⁻¹) = 1 := by
    rw [sum_neg_distrib]
    have : ∑ k, Pv b x k * (b k)⁻¹ = -1 := h
    rw [this, neg_neg]
  rw [h2, ← div_eq_mul_inv, ← neg_div, div_le_one hbi] at h1
  rw [abs_of_neg (hP i)]
  exact h1

lemma qn_row (i : ι) : ‖Qm x i‖ ≤ qn x :=
  norm_le_pi_norm (fun i => Qm x i : ι → ι → ℝ) i

lemma good_of_zero (hb : ∀ i, 0 < b i) (hF : Fm b (d, x) = 0) (hU : (d, x) ∈ Udom)
    (hd0 : 0 ≤ d) (hd : d ≤ 1) : Good b d x := by
  obtain ⟨i0⟩ := (inferInstance : Nonempty ι)
  have hS : Stab d (Qm x) := (hU i0).2.2.1
  have hq : ∀ i, 0 < Qm x i i := fun i => (hU i).1
  have ht : ∀ i, 0 < tau d x i i := fun i => (hU i).2.1
  have hG : ∀ i v, 0 ≤ qf (Gm b x i) v := by
    intro i
    refine L_nonneg (hU i).2.2.2 hd _ fun v => ?_
    rw [qf_L_Qt hb hF hS hd i (hq i).ne']
    have hbi := (hb i).le
    have h1 := (ht i).le
    exact mul_nonneg (div_nonneg (mul_nonneg hbi h1) (mul_nonneg zero_le_two (sq_nonneg _)))
      (sq_nonneg _)
  obtain ⟨-, -, hT, hpq⟩ := bounds1 hb hF hS hd0 hd hG
  have hB := Bs_pos hb
  have hpq' : ∀ i, 0 < -(Pv b x i * Qm x i i) := fun i =>
    lt_of_lt_of_le (div_pos (ht i) (by positivity)) (hpq i)
  have hP : ∀ i, Pv b x i < 0 := by
    intro i
    by_contra h
    have := mul_nonneg (not_lt.1 h) (hq i).le
    linarith [hpq' i]
  have hPb := P_bound hb hF hP
  have h2 := fun i => bounds2 hb hF hS hd0 hd hG hPb i
  obtain ⟨hCq, hCy, hCu, hClam, hK3, hK5, hKT, hKL⟩ := const_nonneg hb
  have hQb := Q_bound hb hS.1 hd0 hd hT
  have hqn : qn x ≤ Cq b := (pi_norm_le_iff_of_nonneg hCq).2 fun i =>
    (pi_norm_le_iff_of_nonneg hCq).2 fun j => by rw [Real.norm_eq_abs]; exact hQb i j
  have hqn0 : 0 ≤ qn x := norm_nonneg _
  refine ⟨hd0, hd, hF, hS.1, hG, hT, fun i => ⟨(hq i).le, ?_, (h2 i).2.2, ?_⟩⟩
  · have h3 : Qm x i i ≤ KL b * tau d x i i :=
      (le_abs_self _).trans ((norm_le_pi_norm (Qm x i) i).trans (h2 i).2.2)
    have h4 := mul_le_mul_of_nonneg_left h3 (neg_nonneg.2 (hP i).le)
    have h5 : tau d x i i / (2 * Bs b) ≤ (-(Pv b x i) * KL b) * tau d x i i := by
      refine (hpq i).trans ?_
      rw [mul_assoc, ← neg_mul]
      exact h4
    have e : tau d x i i / (2 * Bs b) = (1 / (2 * Bs b)) * tau d x i i := by ring
    rw [e] at h5
    have h6 := le_of_mul_le_mul_right h5 (ht i)
    have h7 : 1 / (2 * Bs b * KL b) ≤ -(Pv b x i) := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at h6
      linarith
    linarith
  · obtain ⟨-, -, hqe, hpqe, -, -⟩ := zero_ids hb hF hS hd i
    set t := tau d x i i with htdef
    set q := Qm x i i with hqdef
    set s := tau d x i ⬝ᵥ kc x i with hsdef
    set κ := qf (Gm b x i) (kc x i) with hκ
    set p := Pv b x i with hpdef
    have htp : 0 < t := by rw [htdef]; exact ht i
    have hqp : 0 < q := hq i
    have hbi := hb i
    have hκ0 : 0 ≤ κ := hG i _
    have hl : ‖Qm x i‖ ≤ KL b * t := by rw [htdef]; exact (h2 i).2.2
    have hτ : ‖tau d x i‖ ≤ KT b * t := by rw [htdef]; exact (h2 i).2.1
    have hkc : ∀ m, |kc x i m| ≤ qn x := fun m => by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (Qm x m) i).trans (qn_row m)
    have hqK : q ≤ KL b * t := (le_abs_self _).trans ((norm_le_pi_norm (Qm x i) i).trans hl)
    have hqQ : q ≤ qn x := (le_abs_self _).trans ((norm_le_pi_norm (Qm x i) i).trans (qn_row i))
    have hs : |s| ≤ Fintype.card ι * ((KT b * t) * qn x) := by
      rw [hsdef]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum fun m _ => ?_).trans (le_of_eq (by rw [sum_const, card_univ, nsmul_eq_mul]))
      rw [abs_mul]
      exact mul_le_mul ((norm_le_pi_norm (tau d x i) m).trans hτ) (hkc m) (abs_nonneg _)
        (mul_nonneg hKT htp.le)
    have hκb : κ ≤ Clam b * KL b * (∑ j, b j) * Cq b * (t * qn x) := by
      have h3 := (h2 i).1 (kc x i)
      have h4 : nb b (kc x i) ≤ (∑ j, b j) * qn x ^ 2 := by
        rw [nb, sum_mul]
        refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hb j).le
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hkc j) 2
      have hsb : 0 ≤ ∑ j, b j := sum_nonneg fun j _ => (hb j).le
      have h5 : κ ≤ Clam b * (KL b * t) * ((∑ j, b j) * qn x ^ 2) :=
        h3.trans (mul_le_mul (mul_le_mul_of_nonneg_left hl hClam) h4 (nb_nonneg hb _)
          (mul_nonneg hClam (mul_nonneg hKL.le htp.le)))
      refine h5.trans ?_
      have h6 : qn x ^ 2 ≤ Cq b * qn x := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hqn hqn0
      have h7 : 0 ≤ Clam b * (KL b * t) * (∑ j, b j) :=
        mul_nonneg (mul_nonneg hClam (mul_nonneg hKL.le htp.le)) hsb
      have h8 := mul_le_mul_of_nonneg_left h6 h7
      linear_combination h8
    have key : (p + b i / 2) * t = d * b i / 2 * q ^ 2 - d * (1 - d) * κ - p * ((1 - d) * s) := by
      linear_combination hpqe - p * hqe
    have h9 : |(p + b i / 2) * t| ≤
        (b i / 2 * KL b + Clam b * KL b * (∑ j, b j) * Cq b
          + b i * (Fintype.card ι * KT b)) * (t * qn x) := by
      rw [key]
      have a1 : |d * b i / 2 * q ^ 2| ≤ b i / 2 * KL b * (t * qn x) := by
        rw [abs_of_nonneg (mul_nonneg (div_nonneg (mul_nonneg hd0 hbi.le) zero_le_two)
          (sq_nonneg _))]
        have h1 : q ^ 2 ≤ (KL b * t) * qn x := by
          rw [sq]; exact mul_le_mul hqK hqQ hqp.le (mul_nonneg hKL.le htp.le)
        have h2 : d * b i / 2 ≤ b i / 2 := by
          have := mul_le_of_le_one_left hbi.le hd
          linarith
        refine (mul_le_mul h2 h1 (sq_nonneg _) (by linarith)).trans (le_of_eq (by ring))
      have a2 : |d * (1 - d) * κ| ≤ Clam b * KL b * (∑ j, b j) * Cq b * (t * qn x) := by
        have h1 : 0 ≤ d * (1 - d) := mul_nonneg hd0 (by linarith)
        have h2 : d * (1 - d) ≤ 1 := by nlinarith
        rw [abs_of_nonneg (mul_nonneg h1 hκ0)]
        exact (mul_le_of_le_one_left hκ0 h2).trans hκb
      have a3 : |p * ((1 - d) * s)| ≤ b i * (Fintype.card ι * KT b) * (t * qn x) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - d)]
        have h1 : (1 - d) * |s| ≤ Fintype.card ι * ((KT b * t) * qn x) :=
          (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hs
        refine (mul_le_mul (hPb i) h1 (mul_nonneg (by linarith) (abs_nonneg _)) hbi.le).trans
          (le_of_eq (by ring))
      refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add a1 a2)) a3).trans
        (le_of_eq (by ring)))
    rw [abs_mul, abs_of_pos htp] at h9
    have h10 : |p + b i / 2| ≤ (b i / 2 * KL b + Clam b * KL b * (∑ j, b j) * Cq b
          + b i * (Fintype.card ι * KT b)) * qn x := by
      refine le_of_mul_le_mul_right ?_ htp
      refine h9.trans (le_of_eq (by ring))
    refine h10.trans (mul_le_mul_of_nonneg_right ?_ hqn0)
    unfold K6
    refine single_le_sum (f := fun i => b i / 2 * KL b + Clam b * KL b * (∑ j, b j) * Cq b
      + b i * (Fintype.card ι * KT b)) (fun k _ => ?_) (mem_univ i)
    have hbk := (hb k).le
    have hsb : 0 ≤ ∑ j, b j := sum_nonneg fun j _ => (hb j).le
    have := hKL.le
    positivity

lemma stab_of_contraction (hb : ∀ i, 0 < b i) (hdet : (Sm d (Qm x)).det ≠ 0) (hd0 : 0 ≤ d)
    (hd : d ≤ 1) (hT : ∀ v, nb b (Tm d (Qm x) *ᵥ v) ≤ gam b * nb b v) : Stab d (Qm x) := by
  obtain ⟨hg0, hg1, -⟩ := gam_props hb
  refine ⟨hdet, diagonal b, ⟨diagonal_transpose b, fun v hv => by
    rw [qf_diag]; exact nb_pos hb v hv⟩, ?_, fun w hw => ?_⟩
  · show _ᵀ = _
    rw [Lm_transpose, diagonal_transpose]
  · set v := Sm d (Qm x) *ᵥ w with hv
    have hwv : w = (Sm d (Qm x))⁻¹ *ᵥ v := (R_S hdet w).symm
    have hv0 : v ≠ 0 := fun h0 => hw (by rw [hwv, h0, mulVec_zero])
    rw [hwv, qf_Lm, S_R hdet, Q_R hdet, qf_diag, qf_diag]
    have h1 := hT v
    have h2 := nb_pos hb v hv0
    have h3 : (1 - d) * nb b (Tm d (Qm x) *ᵥ v) ≤ nb b (Tm d (Qm x) *ᵥ v) :=
      mul_le_of_le_one_left (nb_nonneg hb _) (by linarith)
    have h4 : gam b * nb b v < nb b v := mul_lt_of_lt_one_left h2 hg1
    linarith

/-- A vector in the kernel of `Q` against an active trader. -/
lemma kernel_claim (hb : ∀ i, 0 < b i) (hF : Fm b (d, x) = 0) (hS : Stab d (Qm x))
    (hd : d ≤ 1) (j : ι) (v : ι → ℝ) (hv : Qm x *ᵥ v = 0) :
    tau d x j j * (Pv b x ⬝ᵥ v + b j * v j) = 0 := by
  obtain ⟨hGsym, hGe, -⟩ := zero_ids hb hF hS hd j
  obtain ⟨hAsym, -, -⟩ := zero_A hb hF hS hd j
  have hFA : FAm b d x j = 0 := by
    ext a c
    exact congrFun (congrFun (congrFun (congrArg Prod.snd hF) j) a) c
  set t := tau d x j j with ht
  set A := Am x j with hA
  have hlv : Qm x j ⬝ᵥ v = 0 := congrFun hv j
  have hMv : Mm d (Qm x) *ᵥ v = v := by rw [Mm_mv, hv, smul_zero, sub_zero]
  have hSv : Sm d (Qm x) *ᵥ v = v := by rw [Sm_mulVec, hv, smul_zero, add_zero]
  have h1 : (Sm d (Qm x))ᵀ *ᵥ (A *ᵥ v) - ((Pv b x ⬝ᵥ v) / 2) • Qm x j
      + (b j / 2 * v j) • (ei j - d • Qm x j) = 0 := by
    have h := congrArg (· *ᵥ v) hFA
    simp only [FAm, add_mulVec, sub_mulVec, smul_mulVec, Lm_mv, hv, vmv, hlv, ← mulVec_mulVec,
      hMv, single_mv, mulVec_smul, Mm_tmv, mulVec_zero, smul_zero, add_zero, sub_zero,
      zero_smul, zero_add, zero_mulVec, ← hA] at h
    rw [tmv_ei] at h
    rw [Sm_tmv, ← h]
    module
  set r := (Sm d (Qm x))⁻¹ *ᵥ ei j with hr
  have hrS : ∀ u : ι → ℝ, r ⬝ᵥ ((Sm d (Qm x))ᵀ *ᵥ u) = u j := by
    intro u
    rw [dot_tmul, hr, S_R hS.1, ei_dot]
  have hlr : Qm x j ⬝ᵥ r = t := by
    have : (Qm x *ᵥ r) j = (Tm d (Qm x) *ᵥ ei j) j := by rw [hr, Q_R hS.1]
    refine this.trans ?_
    rw [mv_ei]
    rfl
  have hrj : r j = 1 - (1 - d) * t := by
    rw [hr, Rinv hS.1, mv_ei]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]
    rfl
  have h2 := congrArg (r ⬝ᵥ ·) h1
  simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, hrS, smul_eq_mul, dotProduct_zero,
    dot_ei, dotProduct_comm r (Qm x j), hlr, hrj] at h2
  have h3 : (A *ᵥ v) j = -(b j / 2) * v j := by
    have h4 : (A *ᵥ v) j = (A *ᵥ ei j) ⬝ᵥ v := by
      rw [← ei_dot j (A *ᵥ v)]
      conv_lhs => rw [← hAsym]
      rw [dot_tmul]
    have h5 : A *ᵥ ei j = (b j / 2) • tau d x j - (b j / 2) • ei j := by
      have h6 := hGe
      have h7 : (ei j : ι → ℝ) j = 1 := by simp [ei]
      rw [Gm, add_mulVec, smul_mulVec, single_mv, h7, one_smul] at h6
      exact eq_sub_of_add_eq h6
    have h8 : tau d x j ⬝ᵥ v = 0 := by
      have h9 : (Sm d (Qm x))⁻¹ *ᵥ v = v := by
        conv_lhs => rw [← hSv]
        exact R_S hS.1 v
      have h10 : Tm d (Qm x) *ᵥ v = 0 := by rw [← Q_R hS.1, h9, hv]
      exact congrFun h10 j
    rw [h4, h5, sub_dotProduct, smul_dotProduct, smul_dotProduct, h8, ei_dot, smul_zero,
      zero_sub, smul_eq_mul, neg_mul]
  rw [h3] at h2
  linear_combination (-2:ℝ) * h2

lemma active (hb : ∀ i, 0 < b i) (hN : 3 ≤ Fintype.card ι) (h : Good b d x) :
    Stab d (Qm x) ∧ ∀ i, 0 < tau d x i i ∧ 0 < Qm x i i ∧ Pv b x i < 0 := by
  obtain ⟨hd0, hd, hF, hdet, hG, hT, hi⟩ := h
  have hS := stab_of_contraction hb hdet hd0 hd hT
  obtain ⟨ht, -, -, hpq⟩ := bounds1 hb hF hS hd0 hd hG
  have hB := Bs_pos hb
  obtain ⟨-, -, -, -, -, -, -, hKL⟩ := const_nonneg hb
  have hP : ∀ i, Pv b x i < 0 := fun i => by
    refine lt_of_le_of_lt (hi i).2.1 (neg_lt_zero.2 (div_pos one_pos ?_))
    exact mul_pos (mul_pos two_pos hB) hKL
  have htp : ∀ i, 0 < tau d x i i := by
    by_contra hcon
    push Not at hcon
    obtain ⟨j0, hj0⟩ := hcon
    set Z := univ.filter (fun j => tau d x j j = 0) with hZ
    have hj0Z : j0 ∈ Z := mem_filter.2 ⟨mem_univ _, le_antisymm hj0 (ht j0).1⟩
    have hrow : ∀ j ∈ Z, Qm x j = 0 := by
      intro j hj
      have h1 := (hi j).2.2.1
      have h2 : tau d x j j = 0 := (mem_filter.1 hj).2
      have h3 : Tm d (Qm x) j j = 0 := h2
      rw [h3, mul_zero] at h1
      exact norm_le_zero_iff.1 h1
    by_cases hall : ∀ j, j ∈ Z
    · have hq0 : qn x = 0 := by
        have : (fun i => Qm x i : ι → ι → ℝ) = 0 := funext fun j => hrow j (hall j)
        rw [qn, this, norm_zero]
      have hp : ∀ j, Pv b x j = -(b j / 2) := by
        intro j
        have h1 := (hi j).2.2.2
        rw [hq0, mul_zero] at h1
        have h2 := abs_nonpos_iff.1 h1
        linarith
      have h3 : Pv b x ⬝ᵥ iv b = -1 := (zero_basic hb hF).2.1
      have h4 : Pv b x ⬝ᵥ iv b = -((Fintype.card ι : ℝ) / 2) := by
        have : ∀ j, Pv b x j * iv b j = -(1/2 : ℝ) := by
          intro j
          have := (hb j).ne'
          rw [hp j, iv]
          field_simp
        rw [dotProduct, sum_congr rfl fun j _ => this j, sum_const, card_univ, nsmul_eq_mul]
        ring
      have h5 : (3:ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
      linarith
    push Not at hall
    obtain ⟨m, hm⟩ := hall
    set R := Zᶜ.erase m with hR
    let f : (ι → ℝ) →ₗ[ℝ] (R → ℝ) × (Z → ℝ) :=
      LinearMap.prod
        (LinearMap.pi fun j : R => (LinearMap.proj (j:ι)).comp (Matrix.toLin' (Qm x)))
        (LinearMap.pi fun j : Z => LinearMap.proj (j:ι))
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have hv1 : ∀ j ∈ R, (Qm x *ᵥ v) j = 0 := fun j hj =>
        congrFun (congrArg Prod.fst hv) ⟨j, hj⟩
      have hv2 : ∀ j ∈ Z, v j = 0 := fun j hj => congrFun (congrArg Prod.snd hv) ⟨j, hj⟩
      have hv3 : ∀ j, j ≠ m → (Qm x *ᵥ v) j = 0 := by
        intro j hj
        by_cases hjZ : j ∈ Z
        · show Qm x j ⬝ᵥ v = 0
          rw [hrow j hjZ, zero_dotProduct]
        · exact hv1 j (mem_erase.2 ⟨hj, mem_compl.2 hjZ⟩)
      have hQv : Qm x *ᵥ v = 0 := by
        have h1 : ∑ j, (Qm x *ᵥ v) j = 0 := by
          simp only [mulVec, dotProduct]
          rw [sum_comm]
          simp [← sum_mul, colsum]
        rw [sum_eq_single m (fun j _ hj => hv3 j hj) (fun h => absurd (mem_univ _) h)] at h1
        funext j
        rcases eq_or_ne j m with rfl | hj
        · exact h1
        · exact hv3 j hj
      set Pvv := Pv b x ⬝ᵥ v with hPvv
      have hv4 : ∀ j, j ∉ Z → v j = -(Pvv * (b j)⁻¹) := by
        intro j hj
        have h1 := kernel_claim hb hF hS hd j v hQv
        have h2 : tau d x j j ≠ 0 := fun h => hj (mem_filter.2 ⟨mem_univ _, h⟩)
        have h3 := (mul_eq_zero.1 h1).resolve_left h2
        have hbj := (hb j).ne'
        rw [← hPvv] at h3
        rw [← div_eq_mul_inv, ← neg_div, eq_div_iff hbj, mul_comm]
        linarith
      have h5 : Pvv = -Pvv * ∑ j ∈ Zᶜ, Pv b x j * (b j)⁻¹ := by
        conv_lhs => rw [hPvv, dotProduct, ← sum_add_sum_compl Z]
        rw [sum_eq_zero (fun j hj => by rw [hv2 j hj, mul_zero]), zero_add, mul_sum]
        refine sum_congr rfl fun j hj => ?_
        rw [hv4 j (mem_compl.1 hj)]
        ring
      have h6 : Pv b x ⬝ᵥ iv b = -1 := (zero_basic hb hF).2.1
      have h7 : (∑ j ∈ Z, Pv b x j * (b j)⁻¹) + ∑ j ∈ Zᶜ, Pv b x j * (b j)⁻¹ = -1 := by
        rw [sum_add_sum_compl]; exact h6
      have h8 : ∑ j ∈ Z, Pv b x j * (b j)⁻¹ < 0 := by
        refine sum_neg (fun j _ => ?_) ⟨j0, hj0Z⟩
        exact mul_neg_of_neg_of_pos (hP j) (inv_pos.2 (hb j))
      have h9 : Pvv = 0 := by
        have : Pvv * ∑ j ∈ Z, Pv b x j * (b j)⁻¹ = 0 := by
          linear_combination Pvv * h7 - h5
        exact (mul_eq_zero.1 this).resolve_right h8.ne
      funext j
      by_cases hjZ : j ∈ Z
      · exact hv2 j hjZ
      · rw [hv4 j hjZ, h9, zero_mul, neg_zero, Pi.zero_apply]
    have h1 := LinearMap.finrank_le_finrank_of_injective hf
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_coe, Fintype.card_coe] at h1
    have h2 : m ∈ Zᶜ := mem_compl.2 hm
    have h3 := card_erase_add_one h2
    have h4 := card_add_card_compl Z
    rw [← hR] at h3
    omega
  refine ⟨hS, fun i => ⟨htp i, ?_, hP i⟩⟩
  have h1 := lt_of_lt_of_le (div_pos (htp i) (mul_pos two_pos hB)) (hpq i)
  refine lt_of_le_of_ne (hi i).1 fun h => ?_
  rw [← h, mul_zero, neg_zero] at h1
  exact lt_irrefl _ h1

lemma mem_of_good (hb : ∀ i, 0 < b i) (hN : 3 ≤ Fintype.card ι) (h : Good b d x) :
    (d, x) ∈ Udom := by
  obtain ⟨hS, ha⟩ := active hb hN h
  obtain ⟨hd0, hd, hF, hdet, hG, hT, hi⟩ := h
  obtain ⟨hg0, hg1, -⟩ := gam_props hb
  intro i
  obtain ⟨ht, hq, hp⟩ := ha i
  refine ⟨hq, ht, hS, stab_of_eigen d hd0 hd _ fun al be v w hvw hv hw => ?_⟩
  by_contra hr
  have hr' := not_lt.1 hr
  have h1 := eig_identity d al be _ (Gm b x i) v w hv hw
  rw [qf_L_Qt hb hF hS hd i hq.ne', qf_L_Qt hb hF hS hd i hq.ne'] at h1
  have hκ : 0 < b i * tau d x i i / (2 * Qm x i i ^ 2) :=
    div_pos (mul_pos (hb i) ht) (mul_pos two_pos (pow_pos hq 2))
  have h2 : rho d al be * (qf (Gm b x i) v + qf (Gm b x i) w) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hr' (add_nonneg (hG i v) (hG i w))
  rw [← h1, ← mul_add] at h2
  have h3 : (Qm x i ⬝ᵥ v) ^ 2 + (Qm x i ⬝ᵥ w) ^ 2 ≤ 0 := by
    by_contra h4
    exact absurd h2 (not_le.2 (mul_pos hκ (not_le.1 h4)))
  have hlv : Qm x i ⬝ᵥ v = 0 := by
    have : (Qm x i ⬝ᵥ v) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    exact (pow_eq_zero_iff two_ne_zero).1 this
  have hlw : Qm x i ⬝ᵥ w = 0 := by
    have : (Qm x i ⬝ᵥ w) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    exact (pow_eq_zero_iff two_ne_zero).1 this
  have hQt : ∀ u : ι → ℝ, Qm x i ⬝ᵥ u = 0 → Qt (Qm x) i *ᵥ u = Qm x *ᵥ u := by
    intro u hu
    rw [Qt, sub_mulVec, smul_mulVec, vmv, hu, zero_smul, smul_zero, sub_zero]
  rw [hQt v hlv] at hv
  rw [hQt w hlw] at hw
  have hcon : ∀ u, nb b (Qm x *ᵥ u) ≤ gam b * nb b (Sm d (Qm x) *ᵥ u) := by
    intro u
    have := hT (Sm d (Qm x) *ᵥ u)
    rwa [mulVec_mulVec, TS hdet] at this
  have h5 := add_le_add (hcon v) (hcon w)
  have hS1 : Sm d (Qm x) *ᵥ v = (1 + (1 - d) * al) • v - ((1 - d) * be) • w := by
    rw [Sm_mulVec, hv]; module
  have hS2 : Sm d (Qm x) *ᵥ w = ((1 - d) * be) • v + (1 + (1 - d) * al) • w := by
    rw [Sm_mulVec, hw]; module
  rw [hS1, hS2, hv, hw, ← mul_add] at h5
  simp only [← qf_diag] at h5
  rw [qf_rot, qf_rot] at h5
  simp only [qf_diag] at h5
  set n := nb b v + nb b w with hn
  have hn0 : 0 < n := by
    rcases hvw with h | h
    · exact add_pos_of_pos_of_nonneg (nb_pos hb v h) (nb_nonneg hb w)
    · exact add_pos_of_nonneg_of_pos (nb_nonneg hb v) (nb_pos hb w h)
  set m := al ^ 2 + be ^ 2 with hm
  set k := (1 + (1 - d) * al) ^ 2 + ((1 - d) * be) ^ 2 with hk
  have h6 : m ≤ gam b * k := by
    refine le_of_mul_le_mul_right ?_ hn0
    rw [mul_assoc]; exact h5
  have h7 : rho d al be = k - (1 - d) * m := rfl
  rw [h7] at hr'
  have hk0 : 0 ≤ k := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hm0 : 0 ≤ m := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h8 : (1 - d) * m ≤ gam b * k :=
    (mul_le_of_le_one_left hm0 (by linarith)).trans h6
  have hk1 : k = 0 := by
    by_contra h9
    have := mul_lt_of_lt_one_left (lt_of_le_of_ne hk0 (Ne.symm h9)) hg1
    linarith
  rw [hk1, mul_zero] at h6
  have hm1 : al ^ 2 + be ^ 2 = 0 := le_antisymm h6 hm0
  have hal : al = 0 := by
    have : al ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    exact (pow_eq_zero_iff two_ne_zero).1 this
  have hbe : be = 0 := by
    have : be ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    exact (pow_eq_zero_iff two_ne_zero).1 this
  rw [hk, hal, hbe] at hk1
  norm_num at hk1

end Domain
/-! ## Compactness -/

section Compact

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {b : ι → ℝ}

lemma cont_Pv : Continuous fun z : ℝ × Unk ι => Pv b z.2 := by unfold Pv; fun_prop
lemma cont_Qm : Continuous fun z : ℝ × Unk ι => Qm z.2 := by
  unfold Qm; exact continuous_matrix fun i j => by simp only [Matrix.of_apply]; fun_prop
lemma cont_Am (i : ι) : Continuous fun z : ℝ × Unk ι => Am z.2 i := by
  unfold Am; exact continuous_matrix fun j k => by simp only [Matrix.of_apply]; fun_prop

lemma cont_qf {X : Type*} [TopologicalSpace X] {M : X → Matrix ι ι ℝ} {v : X → ι → ℝ}
    (hM : Continuous M) (hv : Continuous v) : Continuous fun z => qf (M z) (v z) :=
  hv.dotProduct (hM.matrix_mulVec hv)

lemma contDiff_Fm : ContDiff ℝ ∞ (Fm b : ℝ × Unk ι → Unk ι) := by
  unfold Fm Wm FAm Lm Hm Mm Am Qm Pv
  refine ContDiff.prodMk ?_ ?_
  · refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    fun_prop
  · refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => contDiff_pi.2 fun k => ?_
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
    fun_prop

lemma zeros_compact (hb : ∀ i, 0 < b i) (hN : 3 ≤ Fintype.card ι) :
    IsCompact {z : ℝ × Unk ι | z ∈ Udom ∧ z.1 ∈ Set.Icc (0:ℝ) 1 ∧ Fm b z = 0} := by
  obtain ⟨hg0, hg1, -⟩ := gam_props hb
  obtain ⟨hCq, hCy, hCu, hClam, hK3, hK5, hKT, hKL⟩ := const_nonneg hb
  have hB := Bs_pos hb
  set CT : ℝ := ∑ i, ∑ j, Real.sqrt (b j * (b i)⁻¹) with hCT
  set Cx : ℝ := (∑ j, (Cq b + b j + (Bs b)⁻¹))
    + (∑ j, ∑ k, Clam b * Cq b * (b j + b k)) + ∑ i, b i with hCx
  set Z : Set ((ℝ × Unk ι) × (ι → ι → ℝ)) := {p |
    0 ≤ p.1.1 ∧ p.1.1 ≤ 1 ∧ Fm b p.1 = 0 ∧
    (1 - (1 - p.1.1) • Matrix.of p.2) * Sm p.1.1 (Qm p.1.2) = 1 ∧
    Matrix.of p.2 * Sm p.1.1 (Qm p.1.2) = Qm p.1.2 ∧
    (∀ i v, 0 ≤ qf (Gm b p.1.2 i) v) ∧
    (∀ v, nb b (Matrix.of p.2 *ᵥ v) ≤ gam b * nb b v) ∧
    (∀ i, 0 ≤ Qm p.1.2 i i) ∧ (∀ i, Pv b p.1.2 i ≤ -(1 / (2 * Bs b * KL b))) ∧
    (∀ i, ‖Qm p.1.2 i‖ ≤ KL b * p.2 i i) ∧
    (∀ i, |Pv b p.1.2 i + b i / 2| ≤ K6 b * qn p.1.2) ∧ ‖p.1.2‖ ≤ Cx ∧ ‖p.2‖ ≤ CT} with hZ
  have hQc : Continuous fun p : (ℝ × Unk ι) × (ι → ι → ℝ) => Qm p.1.2 :=
    cont_Qm.comp continuous_fst
  have hPc : Continuous fun p : (ℝ × Unk ι) × (ι → ι → ℝ) => Pv b p.1.2 :=
    cont_Pv.comp continuous_fst
  have hTc : Continuous fun p : (ℝ × Unk ι) × (ι → ι → ℝ) => (Matrix.of p.2 : Matrix ι ι ℝ) :=
    continuous_matrix fun i j => by simp only [Matrix.of_apply]; fun_prop
  have hdc : Continuous fun p : (ℝ × Unk ι) × (ι → ι → ℝ) => p.1.1 :=
    continuous_fst.comp continuous_fst
  have hSc : Continuous fun p : (ℝ × Unk ι) × (ι → ι → ℝ) => Sm p.1.1 (Qm p.1.2) := by
    unfold Sm
    exact continuous_const.add ((continuous_const.sub hdc).smul hQc)
  have hGc : ∀ i, Continuous fun p : (ℝ × Unk ι) × (ι → ι → ℝ) => Gm b p.1.2 i := by
    intro i
    unfold Gm
    exact ((cont_Am i).comp continuous_fst).add continuous_const
  have hqn : Continuous fun p : (ℝ × Unk ι) × (ι → ι → ℝ) => qn p.1.2 := by
    unfold qn
    exact (continuous_pi fun i => (continuous_apply i).comp hQc).norm
  have hPi : ∀ i, Continuous fun p : (ℝ × Unk ι) × (ι → ι → ℝ) => Pv b p.1.2 i := fun i =>
    (continuous_apply i).comp hPc
  have hnb : ∀ {f : (ℝ × Unk ι) × (ι → ι → ℝ) → ι → ℝ}, Continuous f →
      Continuous fun p => nb b (f p) := by
    intro f hf
    unfold nb
    exact continuous_finsetSum _ fun i _ => continuous_const.mul
      (((continuous_apply i).comp hf).pow 2)
  have hclosed : IsClosed Z := by
    simp only [hZ, Set.setOf_and, Set.setOf_forall]
    refine (isClosed_le continuous_const hdc).inter ?_
    refine (isClosed_le hdc continuous_const).inter ?_
    refine (isClosed_eq (contDiff_Fm.continuous.comp continuous_fst) continuous_const).inter ?_
    refine (isClosed_eq ((continuous_const.sub ((continuous_const.sub hdc).smul hTc)).matrix_mul
      hSc) continuous_const).inter ?_
    refine (isClosed_eq (hTc.matrix_mul hSc) hQc).inter ?_
    refine (isClosed_iInter fun i => isClosed_iInter fun v =>
      isClosed_le continuous_const (cont_qf (hGc i) continuous_const)).inter ?_
    refine (isClosed_iInter fun v => isClosed_le (hnb (hTc.matrix_mulVec continuous_const))
      continuous_const).inter ?_
    refine (isClosed_iInter fun i => isClosed_le continuous_const (hQc.matrix_elem i i)).inter ?_
    refine (isClosed_iInter fun i => isClosed_le (hPi i) continuous_const).inter ?_
    refine (isClosed_iInter fun i => isClosed_le
      (continuous_pi fun j => hQc.matrix_elem i j).norm
      (continuous_const.mul (by fun_prop))).inter ?_
    refine (isClosed_iInter fun i => isClosed_le ((hPi i).add continuous_const).abs
      (continuous_const.mul hqn)).inter ?_
    exact (isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le (by fun_prop) continuous_const)
  have hCx0 : 0 ≤ Cx := by
    refine add_nonneg (add_nonneg (sum_nonneg fun j _ => ?_) (sum_nonneg fun j _ =>
      sum_nonneg fun k _ => ?_)) (sum_nonneg fun i _ => (hb i).le)
    · have := (hb j).le
      positivity
    · have := (hb j).le; have := (hb k).le
      positivity
  have hCT0 : 0 ≤ CT := sum_nonneg fun i _ => sum_nonneg fun j _ => Real.sqrt_nonneg _
  have hZc : IsCompact Z := by
    refine (((isCompact_Icc : IsCompact (Set.Icc (0:ℝ) 1)).prod (isCompact_closedBall (0 : Unk ι) Cx)).prod
      (isCompact_closedBall (0 : ι → ι → ℝ) CT)).of_isClosed_subset hclosed ?_
    rintro p ⟨h1, h2, -, -, -, -, -, -, -, -, -, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, mem_closedBall_zero_iff.2 h3⟩, mem_closedBall_zero_iff.2 h4⟩
  have himg : {z : ℝ × Unk ι | z ∈ Udom ∧ z.1 ∈ Set.Icc (0:ℝ) 1 ∧ Fm b z = 0}
      = Prod.fst '' Z := by
    ext ⟨d, x⟩
    constructor
    · rintro ⟨hU, ⟨hd0, hd⟩, hF⟩
      have hg := good_of_zero hb hF hU hd0 hd
      obtain ⟨-, ha⟩ := active hb hN hg
      obtain ⟨-, -, -, hdet, hG, hT, hi⟩ := hg
      have hP : ∀ i, Pv b x i < 0 := fun i => (ha i).2.2
      have hPb := P_bound hb hF hP
      have hQb := Q_bound hb hdet hd0 hd hT
      have hS := stab_of_contraction hb hdet hd0 hd hT
      refine ⟨((d, x), fun i j => Tm d (Qm x) i j), ?_, rfl⟩
      have eT : Matrix.of (fun i j => Tm d (Qm x) i j) = Tm d (Qm x) := rfl
      refine ⟨hd0, hd, hF, ?_, ?_, hG, hT, fun i => (hi i).1, fun i => (hi i).2.1,
        fun i => (hi i).2.2.1, fun i => (hi i).2.2.2, ?_, ?_⟩
      · change (1 - (1 - d) • Tm d (Qm x)) * Sm d (Qm x) = 1
        rw [← Rinv hdet, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)]
      · change Tm d (Qm x) * Sm d (Qm x) = Qm x
        exact TS hdet
      · have hbs : ∀ j, 0 ≤ b j := fun j => (hb j).le
        have s1 : ∀ j, 0 ≤ Cq b + b j + (Bs b)⁻¹ := fun j => by have := hbs j; positivity
        have s2 : ∀ j k, 0 ≤ Clam b * Cq b * (b j + b k) := fun j k => by
          have := hbs j; have := hbs k
          positivity
        have S1 : 0 ≤ ∑ j, (Cq b + b j + (Bs b)⁻¹) := sum_nonneg fun j _ => s1 j
        have S2 : 0 ≤ ∑ j, ∑ k, Clam b * Cq b * (b j + b k) :=
          sum_nonneg fun j _ => sum_nonneg fun k _ => s2 j k
        have S3 : 0 ≤ ∑ i, b i := sum_nonneg fun j _ => hbs j
        have hY : ‖x.1‖ ≤ Cx := by
          refine (pi_norm_le_iff_of_nonneg hCx0).2 fun i =>
            (pi_norm_le_iff_of_nonneg hCx0).2 fun j => ?_
          have e : x.1 i j = Qm x i j + (Pv b x j + (Bs b)⁻¹) / Fintype.card ι := by
            have : Pv b x j + (Bs b)⁻¹ = ∑ k, x.1 k j := by simp [Pv]
            rw [this]
            simp [Qm]
          have h1 : |(Pv b x j + (Bs b)⁻¹) / (Fintype.card ι : ℝ)| ≤ b j + (Bs b)⁻¹ := by
            have hN1 : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
            rw [abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ Fintype.card ι)]
            refine (div_le_self (abs_nonneg _) hN1).trans ((abs_add_le _ _).trans ?_)
            rw [abs_of_nonneg (inv_nonneg.2 hB.le)]
            exact add_le_add (hPb j) le_rfl
          have h2 : |x.1 i j| ≤ Cq b + b j + (Bs b)⁻¹ := by
            rw [e]
            refine (abs_add_le _ _).trans ?_
            have := add_le_add (hQb i j) h1
            linarith
          have h3 := single_le_sum (f := fun j => Cq b + b j + (Bs b)⁻¹) (fun j _ => s1 j)
            (mem_univ j)
          rw [Real.norm_eq_abs, hCx]
          linarith
        have hA : ‖x.2‖ ≤ Cx := by
          refine (pi_norm_le_iff_of_nonneg hCx0).2 fun i =>
            (pi_norm_le_iff_of_nonneg hCx0).2 fun j =>
              (pi_norm_le_iff_of_nonneg hCx0).2 fun k => ?_
          have hlam : ∀ v, qf (Gm b x i) v ≤ Clam b * Cq b * nb b v := by
            intro v
            have h1 := (bounds2 hb hF hS hd0 hd hG hPb i).1 v
            have h2 : ‖Qm x i‖ ≤ Cq b := (pi_norm_le_iff_of_nonneg hCq).2 fun j => by
              rw [Real.norm_eq_abs]; exact hQb i j
            exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hClam)
              (nb_nonneg hb _))
          obtain ⟨hsym, -⟩ := zero_ids hb hF hS hd i
          have hcs := psd_cs (Gm b x i) hsym (hG i) (ei j) (ei k)
          have eG : ei j ⬝ᵥ (Gm b x i *ᵥ ei k) = Gm b x i j k := by
            rw [ei_dot, mv_ei]
          rw [eG] at hcs
          have h1 := hlam (ei j)
          have h2 := hlam (ei k)
          rw [nb_ei] at h1 h2
          have h3 : |Gm b x i j k| ≤ Clam b * Cq b * (b j + b k) := by
            refine (sq_le_sq₀ (abs_nonneg _) (s2 j k)).1 ?_
            rw [sq_abs]
            refine hcs.trans ?_
            have c0 : 0 ≤ Clam b * Cq b := mul_nonneg hClam hCq
            refine (mul_le_mul h1 h2 (hG i _) (mul_nonneg c0 (hbs j))).trans ?_
            rw [sq]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hbs k)) c0)
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hbs j)) c0)
              (mul_nonneg c0 (hbs k)) (s2 j k)
          have e : x.2 i j k = Gm b x i j k - b i / 2 * Matrix.single i i (1:ℝ) j k := by
            have : Gm b x i j k = x.2 i j k + b i / 2 * Matrix.single i i (1:ℝ) j k := rfl
            rw [this]; ring
          have h4 : |b i / 2 * Matrix.single i i (1:ℝ) j k| ≤ b i := by
            have hbi := hbs i
            rw [Matrix.single_apply]
            split
            · rw [mul_one, abs_of_nonneg (by linarith)]; linarith
            · rw [mul_zero, abs_zero]; exact hbi
          have h5 := single_le_sum (f := fun j => ∑ k, Clam b * Cq b * (b j + b k))
            (fun j _ => sum_nonneg fun k _ => s2 j k) (mem_univ j)
          have h6 := single_le_sum (f := fun k => Clam b * Cq b * (b j + b k))
            (fun k _ => s2 j k) (mem_univ k)
          have h7 := single_le_sum (f := b) (fun j _ => hbs j) (mem_univ i)
          rw [Real.norm_eq_abs, e, hCx]
          refine (abs_sub _ _).trans ?_
          linarith
        rw [Prod.norm_def]
        exact max_le hY hA
      · refine (pi_norm_le_iff_of_nonneg hCT0).2 fun i =>
          (pi_norm_le_iff_of_nonneg hCT0).2 fun j => ?_
        have h1 := (le_nb hb (Tm d (Qm x) *ᵥ ei j) i).trans (hT (ei j))
        rw [nb_ei, mv_ei] at h1
        simp only at h1
        have h2 : Tm d (Qm x) i j ^ 2 ≤ b j * (b i)⁻¹ := by
          have hbi := hb i
          rw [← div_eq_mul_inv, le_div_iff₀ hbi, mul_comm]
          exact h1.trans (mul_le_of_le_one_left (hb j).le hg1.le)
        rw [Real.norm_eq_abs]
        refine (Real.abs_le_sqrt h2).trans ?_
        refine le_trans ?_ (single_le_sum (fun a _ => sum_nonneg fun c _ => Real.sqrt_nonneg _)
          (mem_univ i))
        exact single_le_sum (f := fun j => Real.sqrt (b j * (b i)⁻¹))
          (fun c _ => Real.sqrt_nonneg _) (mem_univ j)
    · rintro ⟨⟨⟨d', x'⟩, T⟩, ⟨hd0, hd, hF, hR, hTS, hG, hT, hq, hp, hl, hp2, -, -⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have hdet : (Sm d' (Qm x')).det ≠ 0 := by
        have := congrArg Matrix.det hR
        rw [det_mul, det_one] at this
        exact right_ne_zero_of_mul_eq_one this
      have hTm : Tm d' (Qm x') = Matrix.of T := by
        have := congrArg (· * (Sm d' (Qm x'))⁻¹) hTS
        simp only [Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
          Matrix.mul_one] at this
        exact this.symm
      have hg : Good b d' x' := by
        refine ⟨hd0, hd, hF, hdet, hG, by rw [hTm]; exact hT, fun i => ⟨hq i, hp i, ?_, hp2 i⟩⟩
        rw [hTm]
        exact hl i
      exact ⟨mem_of_good hb hN hg, ⟨hd0, hd⟩, hF⟩
  rw [himg]
  exact hZc.image continuous_fst

lemma contOn_matmul {X : Type*} [TopologicalSpace X] {V : Set X} {f g : X → Matrix ι ι ℝ}
    (hf : ContinuousOn f V) (hg : ContinuousOn g V) : ContinuousOn (fun z => f z * g z) V := by
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
  simp only [Matrix.mul_apply]
  refine continuousOn_finsetSum _ fun k _ => ContinuousOn.mul ?_ ?_
  · exact (continuous_apply k).comp_continuousOn ((continuous_apply i).comp_continuousOn hf)
  · exact (continuous_apply j).comp_continuousOn ((continuous_apply k).comp_continuousOn hg)

lemma contAt_qf {X : Type*} [TopologicalSpace X] {M : X → Matrix ι ι ℝ} {v : X → ι → ℝ} {z : X}
    (hM : ContinuousAt M z) (hv : ContinuousAt v z) : ContinuousAt (fun z => qf (M z) (v z)) z := by
  have hve : ∀ i, ContinuousAt (fun z => v z i) z := fun i => (continuousAt_pi.1 hv) i
  have hMe : ∀ i j, ContinuousAt (fun z => M z i j) z := fun i j =>
    (continuous_id.matrix_elem i j).continuousAt.comp hM
  unfold qf dotProduct mulVec dotProduct
  exact tendsto_finsetSum _ fun i _ => (hve i).mul
    (tendsto_finsetSum _ fun j _ => (hMe i j).mul (hve j))

lemma isOpen_PD_family {X : Type*} [TopologicalSpace X] (U : Set X) (hU : IsOpen U)
    (M : X → Matrix ι ι ℝ) (hM : ContinuousOn M U) (hs : ∀ z, (M z)ᵀ = M z) :
    IsOpen {z | z ∈ U ∧ PD (M z)} := by
  rw [isOpen_iff_mem_nhds]
  rintro z0 ⟨hz0, hPD⟩
  have hc : IsCompact (Metric.sphere (0 : ι → ℝ) 1) := isCompact_sphere _ _
  have h1 : ∀ v ∈ Metric.sphere (0 : ι → ℝ) 1, ∀ᶠ p : X × (ι → ℝ) in 𝓝 z0 ×ˢ 𝓝 v,
      0 < qf (M p.1) p.2 := by
    intro v hv
    have hv0 : v ≠ 0 := fun h => by simp [h] at hv
    have hcM : ContinuousAt M z0 := hM.continuousAt (hU.mem_nhds hz0)
    have hcont : ContinuousAt (fun p : X × (ι → ℝ) => qf (M p.1) p.2) (z0, v) :=
      contAt_qf (ContinuousAt.comp (g := M) (f := Prod.fst) (x := (z0, v)) hcM continuousAt_fst)
        continuousAt_snd
    rw [← nhds_prod_eq]
    exact hcont.eventually (lt_mem_nhds (hPD.2 v hv0))
  have h2 : ∀ᶠ z in 𝓝 z0, ∀ v ∈ Metric.sphere (0 : ι → ℝ) 1, 0 < qf (M z) v :=
    hc.eventually_forall_of_forall_eventually (x₀ := z0)
      (P := fun z v => 0 < qf (M z) v) fun v hv => by
      rw [nhds_prod_eq]; exact h1 v hv
  filter_upwards [h2, hU.mem_nhds hz0] with z hz hzU
  refine ⟨hzU, hs z, fun v hv => ?_⟩
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have h3 := hz (‖v‖⁻¹ • v) (by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
  rw [qf_smul_vec] at h3
  exact pos_of_mul_pos_right h3 (sq_nonneg _)

lemma isOpen_Stab {X : Type*} [TopologicalSpace X] (U : Set X) (hU : IsOpen U)
    (dd : X → ℝ) (Q : X → Matrix ι ι ℝ) (hd : ContinuousOn dd U) (hQ : ContinuousOn Q U) :
    IsOpen {z | z ∈ U ∧ Stab (dd z) (Q z)} := by
  have hS : ContinuousOn (fun z => Sm (dd z) (Q z)) U := by
    unfold Sm
    exact continuousOn_const.add ((continuousOn_const.sub hd).smul hQ)
  set V := {z | z ∈ U ∧ (Sm (dd z) (Q z)).det ≠ 0} with hV
  have hVo : IsOpen V := by
    have h1 : ContinuousOn (fun z => (Sm (dd z) (Q z)).det) U :=
      (continuous_id.matrix_det).comp_continuousOn hS
    exact h1.isOpen_inter_preimage hU isOpen_compl_singleton
  have : {z | z ∈ U ∧ Stab (dd z) (Q z)}
      = ⋃ Φ : {Φ : Matrix ι ι ℝ // PD Φ}, {z | z ∈ V ∧ PD (Lm (dd z) (Q z) Φ.1)} := by
    ext z
    simp only [Stab, Set.mem_setOf_eq, Set.mem_iUnion, hV, Subtype.exists, exists_prop]
    constructor
    · rintro ⟨h1, h2, Φ, h3, h4⟩
      exact ⟨Φ, h3, ⟨h1, h2⟩, h4⟩
    · rintro ⟨Φ, h3, ⟨h1, h2⟩, h4⟩
      exact ⟨h1, h2, Φ, h3, h4⟩
  rw [this]
  refine isOpen_iUnion fun Φ => isOpen_PD_family V hVo _ ?_ fun z => ?_
  · have hQ' : ContinuousOn Q V := hQ.mono fun z hz => hz.1
    have hd' : ContinuousOn dd V := hd.mono fun z hz => hz.1
    have hQt : ContinuousOn (fun z => (Q z)ᵀ) V :=
      (continuous_id.matrix_transpose).comp_continuousOn hQ'
    unfold Lm
    exact (continuousOn_const.add ((continuousOn_const.sub hd').smul
      ((contOn_matmul hQt continuousOn_const).add (contOn_matmul continuousOn_const hQ')))).sub
      ((hd'.mul (continuousOn_const.sub hd')).smul
        (contOn_matmul (contOn_matmul hQt continuousOn_const) hQ'))
  · have h1 : (Φ.1)ᵀ = Φ.1 := Φ.2.1
    rw [Lm_transpose, h1]

def W1 (ι : Type*) [Fintype ι] [DecidableEq ι] : Set (ℝ × Unk ι) :=
  {z | z ∈ Set.univ ∧ Stab z.1 (Qm z.2)}
def W2 (i : ι) : Set (ℝ × Unk ι) := {z | z ∈ W1 ι ∧ 0 < Qm z.2 i i}
def W3 (i : ι) : Set (ℝ × Unk ι) := {z | z ∈ W2 i ∧ 0 < Tm z.1 (Qm z.2) i i}

lemma isOpen_W1 : IsOpen (W1 ι) :=
  isOpen_Stab (Set.univ : Set (ℝ × Unk ι)) isOpen_univ (fun z => z.1) (fun z => Qm z.2)
    continuous_fst.continuousOn cont_Qm.continuousOn

lemma isOpen_W2 (i : ι) : IsOpen (W2 i) :=
  IsOpen.and (isOpen_W1 (ι := ι)) (isOpen_lt continuous_const (cont_Qm.matrix_elem i i))

lemma isOpen_W3 (i : ι) : IsOpen (W3 i) := by
  have hd : Continuous fun z : ℝ × Unk ι => z.1 := continuous_fst
  have hQ : Continuous fun z : ℝ × Unk ι => Qm z.2 := cont_Qm
  have hc : ContinuousOn (fun z : ℝ × Unk ι => Tm z.1 (Qm z.2) i i) (W2 i) := by
    intro z hz
    have hdet : (Sm z.1 (Qm z.2)).det ≠ 0 := hz.1.2.1
    have hS : Continuous fun z : ℝ × Unk ι => Sm z.1 (Qm z.2) := by
      unfold Sm
      exact continuous_const.add ((continuous_const.sub hd).smul hQ)
    have hinv : ContinuousAt (fun z : ℝ × Unk ι => (Sm z.1 (Qm z.2))⁻¹) z := by
      refine ContinuousAt.comp (g := fun M : Matrix ι ι ℝ => M⁻¹) (continuousAt_matrix_inv _ ?_)
        hS.continuousAt
      have : (Ring.inverse : ℝ → ℝ) = Inv.inv := by ext; simp
      rw [this]
      exact continuousAt_inv₀ hdet
    have h4 : ContinuousAt (fun z : ℝ × Unk ι => Tm z.1 (Qm z.2) i i) z := by
      unfold Tm
      simp only [Matrix.mul_apply]
      refine tendsto_finsetSum _ fun k _ => Filter.Tendsto.mul ?_ ?_
      · exact (hQ.matrix_elem i k).continuousAt
      · exact (continuous_id.matrix_elem k i).continuousAt.comp hinv
    exact h4.continuousWithinAt
  exact hc.isOpen_inter_preimage (isOpen_W2 i) (isOpen_Ioi (a := (0:ℝ)))

lemma isOpen_Udom : IsOpen (Udom : Set (ℝ × Unk ι)) := by
  have hd : Continuous fun z : ℝ × Unk ι => z.1 := continuous_fst
  have hQ : Continuous fun z : ℝ × Unk ι => Qm z.2 := cont_Qm
  have e : (Udom : Set (ℝ × Unk ι))
      = ⋂ i, {z | z ∈ W3 i ∧ Stab z.1 (Qt (Qm z.2) i)} := by
    ext z
    rw [Set.mem_iInter]
    exact forall_congr' fun i => ⟨fun ⟨a, b, c, d⟩ => ⟨⟨⟨⟨trivial, c⟩, a⟩, b⟩, d⟩,
      fun ⟨⟨⟨⟨_, c⟩, a⟩, b⟩, d⟩ => ⟨a, b, c, d⟩⟩
  rw [e]
  refine isOpen_iInter_of_finite fun i => ?_
  refine isOpen_Stab (W3 i) (isOpen_W3 i) (fun z => z.1) (fun z => Qt (Qm z.2) i)
    hd.continuousOn ?_
  have hq : ∀ z ∈ W3 i, Qm z.2 i i ≠ 0 := fun z hz => hz.1.2.ne'
  unfold Qt
  refine hQ.continuousOn.sub (((hQ.matrix_elem i i).continuousOn.inv₀ hq).smul ?_)
  refine (continuous_matrix fun a c => ?_).continuousOn
  simp only [vecMulVec_apply]
  exact (hQ.matrix_elem a i).mul (hQ.matrix_elem i c)

end Compact
/-! ## The static end `d = 1` -/

section Static

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {b : ι → ℝ}

def wf (y : ℝ) : ℝ := 2 / (y + 2 + Real.sqrt (y ^ 2 + 4))

lemma wf_den {y : ℝ} (hy : 0 ≤ y) : 0 < y + 2 + Real.sqrt (y ^ 2 + 4) := by
  have := Real.sqrt_nonneg (y ^ 2 + 4)
  linarith

lemma wf_quad {y : ℝ} (hy : 0 ≤ y) : y * wf y ^ 2 - (y + 2) * wf y + 1 = 0 := by
  have h := wf_den hy
  have hs : Real.sqrt (y ^ 2 + 4) ^ 2 = y ^ 2 + 4 := Real.sq_sqrt (by positivity)
  unfold wf
  field_simp
  linear_combination hs

lemma wf_pos {y : ℝ} (hy : 0 ≤ y) : 0 < wf y := div_pos two_pos (wf_den hy)

lemma wf_lt_half {y : ℝ} (hy : 0 < y) : wf y < 1 / 2 := by
  have h := wf_den hy.le
  have h2 : (2:ℝ) ≤ Real.sqrt (y ^ 2 + 4) := Real.le_sqrt_of_sq_le (by nlinarith)
  unfold wf
  rw [div_lt_iff₀ h]; linarith

lemma wf_unique {y w : ℝ} (hy : 0 < y) (hw : w < 1 / 2) (h : y * w ^ 2 - (y + 2) * w + 1 = 0) :
    w = wf y := by
  have h1 := wf_quad hy.le
  have h2 := wf_lt_half hy
  have h3 : (w - wf y) * (y * (w + wf y) - y - 2) = 0 := by linear_combination h - h1
  have h4 : y * (w + wf y) - y - 2 < 0 := by
    have := mul_lt_mul_of_pos_left (show w + wf y < 1 by linarith) hy
    linarith
  exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right h4.ne)

lemma wf_anti {y z : ℝ} (hy : 0 ≤ y) (h : y < z) : wf z < wf y := by
  refine div_lt_div_of_pos_left two_pos (wf_den hy) ?_
  have : Real.sqrt (y ^ 2 + 4) ≤ Real.sqrt (z ^ 2 + 4) :=
    Real.sqrt_le_sqrt (by nlinarith)
  linarith

def Wsum (b : ι → ℝ) (K : ℝ) : ℝ := ∑ j, wf (K * b j)

lemma Wsum_anti (hb : ∀ i, 0 < b i) {K L : ℝ} (hK : 0 ≤ K) (h : K < L) :
    Wsum b L < Wsum b K :=
  sum_lt_sum_of_nonempty univ_nonempty fun j _ =>
    wf_anti (mul_nonneg hK (hb j).le) (mul_lt_mul_of_pos_right h (hb j))

lemma Wsum_exists (hb : ∀ i, 0 < b i) (hN : 3 ≤ Fintype.card ι) :
    ∃ K, 0 < K ∧ Wsum b K = 1 := by
  have hB := Bs_pos hb
  set K1 := 2 * Bs b + 1 with hK1
  have hK10 : 0 < K1 := by positivity
  have hcont : ContinuousOn (Wsum b) (Set.Icc 0 K1) := by
    refine continuousOn_finsetSum _ fun j _ => ?_
    unfold wf
    refine ContinuousOn.div continuousOn_const ?_ fun K hK => ?_
    · exact ((continuous_id.mul continuous_const).add continuous_const |>.add
        (((continuous_id.mul continuous_const).pow 2).add continuous_const).sqrt).continuousOn
    exact (wf_den (mul_nonneg hK.1 (hb j).le)).ne'
  have h0 : 1 < Wsum b 0 := by
    have : Wsum b 0 = (Fintype.card ι : ℝ) * (1/2) := by
      unfold Wsum wf
      have e : Real.sqrt 4 = 2 := by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      simp only [zero_mul, zero_pow two_ne_zero, zero_add, e]
      rw [sum_const, card_univ, nsmul_eq_mul]
      norm_num
    have h3 : (3:ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
    rw [this]; linarith
  have h1 : Wsum b K1 < 1 := by
    have h2 : Wsum b K1 ≤ ∑ j, 2 / K1 * (b j)⁻¹ := by
      refine sum_le_sum fun j _ => ?_
      have hbj := hb j
      have e : 2 / K1 * (b j)⁻¹ = 2 / (K1 * b j) := by
        field_simp
      rw [e]
      refine div_le_div_of_nonneg_left zero_le_two (mul_pos hK10 hbj) ?_
      have := Real.sqrt_nonneg ((K1 * b j) ^ 2 + 4)
      linarith
    rw [← mul_sum, ← Bs] at h2
    refine lt_of_le_of_lt h2 ?_
    rw [div_mul_eq_mul_div, div_lt_one hK10]
    linarith
  obtain ⟨K, hK, he⟩ := intermediate_value_Icc' hK10.le hcont ⟨h1.le, h0.le⟩
  refine ⟨K, lt_of_le_of_ne hK.1 fun h => ?_, he⟩
  rw [← h] at he
  linarith

/-! ### The candidate at `d = 1` -/

def P1 (b : ι → ℝ) (K : ℝ) : ι → ℝ := fun j => -(wf (K * b j) * b j)
def k1 (b : ι → ℝ) (K : ℝ) : ι → ℝ := fun i => wf (K * b i) * K
def Q1 (b : ι → ℝ) (K : ℝ) : ι → ι → ℝ := fun i j => k1 b K i * (b i * ei i j + P1 b K j)
def x1 (b : ι → ℝ) (K : ℝ) : Unk ι :=
  (fun i j => Q1 b K i j + (P1 b K j + (Bs b)⁻¹) / Fintype.card ι,
   fun i j k => (P1 b K j * Q1 b K i k + Q1 b K i j * P1 b K k) / 2
     - b i / 2 * (ei i j - Q1 b K i j) * (ei i k - Q1 b K i k))

lemma x1_Q (hb : ∀ i, 0 < b i) {K : ℝ} (hW : Wsum b K = 1) (j : ι) : ∑ i, Q1 b K i j = 0 := by
  have h1 : ∑ i, k1 b K i = K := by
    unfold k1
    rw [← sum_mul]
    change Wsum b K * K = K
    rw [hW, one_mul]
  have h2 : ∑ i, k1 b K i * (b i * ei i j) = k1 b K j * b j := by
    rw [sum_eq_single j]
    · simp [ei]
    · intro i _ hi
      simp [ei, hi.symm]
    · exact fun h => absurd (mem_univ _) h
  simp only [Q1, mul_add, sum_add_distrib]
  rw [h2, ← sum_mul, h1]
  unfold k1 P1
  ring

lemma x1_sum (hb : ∀ i, 0 < b i) {K : ℝ} (hW : Wsum b K = 1) (j : ι) :
    ∑ i, (x1 b K).1 i j = P1 b K j + (Bs b)⁻¹ := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [x1, sum_add_distrib, x1_Q hb hW, zero_add, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hN]

lemma x1_Pv (hb : ∀ i, 0 < b i) {K : ℝ} (hW : Wsum b K = 1) : Pv b (x1 b K) = P1 b K := by
  funext j
  rw [Pv, x1_sum hb hW]
  ring

lemma x1_Qm (hb : ∀ i, 0 < b i) {K : ℝ} (hW : Wsum b K = 1) :
    Qm (x1 b K) = Matrix.of (Q1 b K) := by
  ext i j
  simp only [Qm, Matrix.of_apply, x1_sum hb hW]
  simp [x1]

lemma sandwich (M N : Matrix ι ι ℝ) (i j k : ι) :
    (Mᵀ * Matrix.single i i (1:ℝ) * N) j k = M i j * N i k := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, sum_eq_single i]
  · rw [Matrix.single_mul_apply_same, one_mul, transpose_apply]
  · intro m _ hm
    rw [Matrix.single_mul_apply_of_ne (h := hm), mul_zero]
  · exact fun h => absurd (mem_univ _) h

lemma x1_zero (hb : ∀ i, 0 < b i) (hN : 3 ≤ Fintype.card ι) {K : ℝ} (hK : 0 < K)
    (hW : Wsum b K = 1) :
    Fm b (1, x1 b K) = 0 ∧ (1, x1 b K) ∈ Udom := by
  have hB := (Bs_pos hb).ne'
  have hwpos : ∀ i, 0 < wf (K * b i) := fun i => wf_pos (mul_pos hK (hb i)).le
  have hwlt : ∀ i, wf (K * b i) < 1/2 := fun i => wf_lt_half (mul_pos hK (hb i))
  have hPb : ∑ j, P1 b K j * (b j)⁻¹ = -1 := by
    have : ∀ j, P1 b K j * (b j)⁻¹ = -wf (K * b j) := fun j => by
      have := (hb j).ne'
      unfold P1; field_simp
    rw [sum_congr rfl fun j _ => this j, sum_neg_distrib]
    change -Wsum b K = -1
    rw [hW]
  have hQb : ∀ i, ∑ j, Q1 b K i j * (b j)⁻¹ = 0 := by
    intro i
    have e : ∀ j, Q1 b K i j * (b j)⁻¹
        = k1 b K i * (b i * ei i j * (b j)⁻¹) + k1 b K i * (P1 b K j * (b j)⁻¹) := fun j => by
      unfold Q1; ring
    rw [sum_congr rfl fun j _ => e j, sum_add_distrib, ← mul_sum, ← mul_sum, hPb]
    have : ∑ j, b i * ei i j * (b j)⁻¹ = 1 := by
      rw [sum_eq_single i]
      · simp [ei, mul_inv_cancel₀ (hb i).ne']
      · intro j _ hj; simp [ei, hj]
      · exact fun h => absurd (mem_univ _) h
    rw [this]; ring
  have hYb : ∀ i, ∑ k, (x1 b K).1 i k * (b k)⁻¹ = 0 := by
    intro i
    have e : ∀ k, (x1 b K).1 i k * (b k)⁻¹ = Q1 b K i k * (b k)⁻¹
        + (P1 b K k * (b k)⁻¹ + (Bs b)⁻¹ * (b k)⁻¹) / Fintype.card ι := fun k => by
      simp only [x1]; ring
    rw [sum_congr rfl fun k _ => e k, sum_add_distrib, hQb, ← sum_div, sum_add_distrib, hPb,
      ← mul_sum, ← Bs, inv_mul_cancel₀ hB]
    ring
  have hq : ∀ i, Q1 b K i i = 1 - 2 * wf (K * b i) := by
    intro i
    have h := wf_quad (mul_pos hK (hb i)).le
    have : (ei i : ι → ℝ) i = 1 := by simp [ei]
    simp only [Q1, k1, P1, this]
    linear_combination -h
  have hW0 : ∀ i j, Wm b 1 (x1 b K) i j = 0 := by
    intro i j
    have hH : Hm b 1 (x1 b K) i = -(b i / 2) • Matrix.single i i 1 := by
      rw [Hm]; module
    have h1 : ((Qm (x1 b K))ᵀ * Hm b 1 (x1 b K) i * Mm 1 (Qm (x1 b K))) i j
        = -(b i / 2) * Q1 b K i i * (ei i j - Q1 b K i j) := by
      rw [hH, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, sandwich,
        Mm_apply, x1_Qm hb hW]
      simp only [Matrix.of_apply]
      ring
    simp only [Wm, Matrix.of_apply, h1, x1_Pv hb hW]
    rw [x1_Qm hb hW]
    simp only [Matrix.of_apply]
    rw [hq]
    simp only [Q1, k1, P1]
    linear_combination (-(wf (K * b j) * b j) + b i * ei i j) * wf_quad (mul_pos hK (hb i)).le
  have hFA : ∀ i, FAm b 1 (x1 b K) i = 0 := by
    intro i
    have h1 : ∀ j k, ((Mm 1 (Qm (x1 b K)))ᵀ * Matrix.single i i (1:ℝ) * Mm 1 (Qm (x1 b K))) j k
        = (ei i j - Q1 b K i j) * (ei i k - Q1 b K i k) := by
      intro j k
      rw [sandwich, Mm_apply, Mm_apply, x1_Qm hb hW]
      simp
    have hL : Lm 1 (Qm (x1 b K)) (Am (x1 b K) i) = Am (x1 b K) i := by
      simp [Lm]
    ext j k
    simp only [FAm, hL, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h1,
      vecMulVec_apply, x1_Pv hb hW, Matrix.zero_apply]
    rw [x1_Qm hb hW]
    simp only [Am, Matrix.of_apply, x1]
    ring
  refine ⟨?_, fun i => ?_⟩
  · refine Prod.ext ?_ ?_
    · funext i j
      show Wm b 1 (x1 b K) i j - (∑ k, Wm b 1 (x1 b K) i k * (b k)⁻¹) / Bs b
        + (∑ k, (x1 b K).1 i k * (b k)⁻¹) / Bs b = 0
      simp [hW0, hYb]
    · funext i j k
      exact congrFun (congrFun (hFA i) j) k
  · have hqp : 0 < Qm (x1 b K) i i := by
      rw [x1_Qm hb hW, Matrix.of_apply, hq]
      linarith [hwlt i]
    have hS1 : ∀ Q : Matrix ι ι ℝ, Sm 1 Q = 1 := fun Q => by simp [Sm]
    have hstab : ∀ Q : Matrix ι ι ℝ, Stab 1 Q := by
      intro Q
      have h1 : PD (1 : Matrix ι ι ℝ) := ⟨isSymm_one, fun v hv => by
        rw [qf_one]; exact dot_self_pos v hv⟩
      have h2 : Lm 1 Q (1 : Matrix ι ι ℝ) = 1 := by simp [Lm]
      exact ⟨by rw [hS1, det_one]; exact one_ne_zero, 1, h1, by rw [h2]; exact h1⟩
    refine ⟨hqp, ?_, hstab _, hstab _⟩
    show 0 < (Qm (x1 b K) * (Sm 1 (Qm (x1 b K)))⁻¹) i i
    rw [hS1, inv_one, Matrix.mul_one]
    exact hqp

/-- At `d = 1` there is no other zero in the domain. -/
lemma static_unique (hb : ∀ i, 0 < b i) (hN : 3 ≤ Fintype.card ι) {K : ℝ} (hK : 0 < K)
    (hW : Wsum b K = 1) (x : Unk ι) (hU : (1, x) ∈ Udom) (hF : Fm b (1, x) = 0) :
    x = x1 b K := by
  have hg := good_of_zero hb hF hU zero_le_one le_rfl
  obtain ⟨hS, ha⟩ := active hb hN hg
  obtain ⟨-, -, -, hdet, hG, hT, hi⟩ := hg
  obtain ⟨ht, -, -, -⟩ := bounds1 hb hF hS zero_le_one le_rfl hG
  obtain ⟨hg0, hg1, -⟩ := gam_props hb
  have hTm : Tm 1 (Qm x) = Qm x := by simp [Tm, Sm]
  set q : ι → ℝ := fun i => Qm x i i with hqd
  set p : ι → ℝ := Pv b x with hpd
  set w : ι → ℝ := fun i => -(p i) / b i with hwd
  have htq : ∀ i, tau 1 x i i = q i := fun i => by
    show Tm 1 (Qm x) i i = q i
    rw [hTm]
  have hq0 : ∀ i, 0 < q i := fun i => (ha i).2.1
  have hq1 : ∀ i, q i < 1 := fun i => by
    rw [← htq i]; exact lt_of_le_of_lt (ht i).2 hg1
  have hpq : ∀ i, p i = -(b i / 2) * (1 - q i) := by
    intro i
    obtain ⟨-, -, -, h, -, -⟩ := zero_ids hb hF hS le_rfl i
    rw [htq i] at h
    have h' : p i * q i = -(b i / 2) * (1 - q i) * q i := by
      change p i * q i = -(b i / 2) * q i + 1 * b i / 2 * q i ^ 2
        - 1 * (1 - 1) * qf (Gm b x i) (kc x i) at h
      rw [h]; ring
    exact mul_right_cancel₀ (hq0 i).ne' h'
  have hwq : ∀ i, q i = 1 - 2 * w i ∧ p i = -(w i * b i) := by
    intro i
    have hbi := (hb i).ne'
    have h1 : w i = (1 - q i) / 2 := by
      simp only [hwd, hpq i]
      field_simp
    refine ⟨by rw [h1]; ring, ?_⟩
    simp only [hwd]
    field_simp
  have hw0 : ∀ i, 0 < w i := fun i => by
    have := (hwq i).1; have := hq1 i; linarith
  have hw2 : ∀ i, w i < 1/2 := fun i => by
    have := (hwq i).1; have := hq0 i; linarith
  set k : ι → ℝ := fun i => (1 - 2 * w i) / (b i * (1 - w i)) with hkd
  have hk0 : ∀ i, 0 < k i := fun i => by
    have h1 := hw2 i
    exact div_pos (by linarith) (mul_pos (hb i) (by linarith))
  have hQ : ∀ i j, Qm x i j = k i * (b i * ei i j + p j) := by
    intro i j
    obtain ⟨-, -, -, -, -, h⟩ := zero_ids hb hF hS le_rfl i
    have h1 := congrFun h j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_self, mul_zero, zero_smul,
      Pi.zero_apply, zero_add, mul_one] at h1
    change q i * (p j + b i * ei i j) = (b i * q i - p i) * Qm x i j at h1
    rw [(hwq i).1, (hwq i).2] at h1
    have hw' : 1 - w i ≠ 0 := by have := hw2 i; exact (by linarith : (0:ℝ) < 1 - w i).ne'
    have hbi := (hb i).ne'
    have e : b i * (1 - 2 * w i) - -(w i * b i) = b i * (1 - w i) := by ring
    rw [e] at h1
    simp only [hkd]
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hbi hw')]
    linear_combination -h1
  set K' := ∑ i, k i with hK'
  have hK'0 : 0 < K' := sum_pos (fun i _ => hk0 i) univ_nonempty
  have hwk : ∀ j, k j = w j * K' := by
    intro j
    have h1 := colsum x j
    simp only [hQ, mul_add, sum_add_distrib, ← sum_mul, ← hK'] at h1
    have h2 : ∑ i, k i * (b i * ei i j) = k j * b j := by
      rw [sum_eq_single j]
      · simp [ei]
      · intro i _ hi'
        simp [ei, hi'.symm]
      · exact fun h => absurd (mem_univ _) h
    rw [h2, (hwq j).2] at h1
    have h3 : b j * (k j - w j * K') = 0 := by linear_combination h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (hb j).ne')
  have hwf : ∀ j, w j = wf (K' * b j) := by
    intro j
    refine wf_unique (mul_pos hK'0 (hb j)) (hw2 j) ?_
    have h1 := hwk j
    simp only [hkd] at h1
    have hw' : 1 - w j ≠ 0 := by have := hw2 j; exact (by linarith : (0:ℝ) < 1 - w j).ne'
    have hbj := (hb j).ne'
    rw [div_eq_iff (mul_ne_zero hbj hw')] at h1
    linear_combination h1
  have hsumw : ∑ j, w j = 1 := by
    have h1 : p ⬝ᵥ iv b = -1 := (zero_basic hb hF).2.1
    have : ∀ j, p j * iv b j = -w j := fun j => by
      have := (hb j).ne'
      rw [(hwq j).2, iv]; field_simp
    rw [dotProduct, sum_congr rfl fun j _ => this j, sum_neg_distrib] at h1
    exact neg_inj.1 h1
  have hKK : K' = K := by
    have h1 : Wsum b K' = 1 := by
      unfold Wsum
      rw [← hsumw]
      exact sum_congr rfl fun j _ => (hwf j).symm
    rcases lt_trichotomy K' K with h | h | h
    · have := Wsum_anti hb hK'0.le h
      rw [hW, h1] at this; exact absurd this (lt_irrefl _)
    · exact h
    · have := Wsum_anti hb hK.le h
      rw [hW, h1] at this; exact absurd this (lt_irrefl _)
  have hP : p = P1 b K := by
    funext j
    rw [(hwq j).2, hwf j, hKK, P1]
  have hk : k = k1 b K := by
    funext j
    rw [hwk j, hwf j, hKK, k1]
  have hQQ : ∀ i j, Qm x i j = Q1 b K i j := by
    intro i j
    rw [hQ, hk, hP, Q1]
  have hY : x.1 = (x1 b K).1 := by
    funext i j
    have e : x.1 i j = Qm x i j + (p j + (Bs b)⁻¹) / Fintype.card ι := by
      have : p j + (Bs b)⁻¹ = ∑ m, x.1 m j := by simp [hpd, Pv]
      rw [this]
      simp [Qm]
    rw [e, hQQ, hP]
    rfl
  have hA : x.2 = (x1 b K).2 := by
    funext i j m
    have hFA : FAm b 1 x i j m = 0 :=
      congrFun (congrFun (congrFun (congrArg Prod.snd hF) i) j) m
    have h1 : ((Mm 1 (Qm x))ᵀ * Matrix.single i i (1:ℝ) * Mm 1 (Qm x)) j m
        = (ei i j - Qm x i j) * (ei i m - Qm x i m) := by
      rw [sandwich, Mm_apply, Mm_apply]
      simp
    have hL : Lm 1 (Qm x) (Am x i) = Am x i := by simp [Lm]
    simp only [FAm, hL, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h1,
      vecMulVec_apply, ← hpd] at hFA
    rw [hQQ, hQQ, hP] at hFA
    have e : Am x i j m = x.2 i j m := rfl
    rw [e] at hFA
    simp only [x1]
    linear_combination hFA
  exact Prod.ext hY hA

/-! ### Nondegeneracy -/

lemma quad_deriv {f : ℝ → ℝ} (a0 a1 a2 : ℝ) (h : ∀ s, f s = a0 + s * a1 + s ^ 2 * a2)
    (h0 : HasDerivAt f 0 0) : a1 = 0 := by
  have h1 : HasDerivAt f a1 0 := by
    have h2 : HasDerivAt (fun s : ℝ => a0 + s * a1 + s ^ 2 * a2) a1 0 := by
      have := (((hasDerivAt_id (0:ℝ)).mul_const a1).const_add a0).add
        (((hasDerivAt_id (0:ℝ)).pow 2).mul_const a2)
      simpa [Pi.add_def, Pi.pow_def] using this
    exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall h)
  exact h1.unique h0

lemma Pv_line (x δ : Unk ι) (s : ℝ) (j : ι) :
    Pv b (x + s • δ) j = Pv b x j + s * ∑ i, δ.1 i j := by
  simp only [Pv, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    sum_add_distrib, ← mul_sum]
  ring

lemma Qm_line (x δ : Unk ι) (s : ℝ) (i j : ι) :
    Qm (x + s • δ) i j = Qm x i j + s * Qm δ i j := by
  simp only [Qm, Matrix.of_apply, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, sum_add_distrib, ← mul_sum]
  ring

lemma nondeg (hb : ∀ i, 0 < b i) (hN : 3 ≤ Fintype.card ι) {K : ℝ} (hK : 0 < K)
    (hW : Wsum b K = 1) (δ : Unk ι)
    (h : HasDerivAt (fun s : ℝ => Fm b (1, x1 b K + s • δ)) 0 0) : δ = 0 := by
  have hB := (Bs_pos hb).ne'
  obtain ⟨hF, hU⟩ := x1_zero hb hN hK hW
  obtain ⟨hQiv, hPiv, hWW⟩ := zero_basic hb hF
  obtain ⟨hS, -⟩ := active hb hN (good_of_zero hb hF hU zero_le_one le_rfl)
  set x := x1 b K with hx
  set w : ι → ℝ := fun i => wf (K * b i) with hwd
  have hw0 : ∀ i, 0 < w i := fun i => wf_pos (mul_pos hK (hb i)).le
  have hw2 : ∀ i, w i < 1/2 := fun i => wf_lt_half (mul_pos hK (hb i))
  have hw1 : ∀ i, 1 - w i ≠ 0 := fun i => by
    have := hw2 i; exact (by linarith : (0:ℝ) < 1 - w i).ne'
  set p : ι → ℝ := fun i => -(w i * b i) with hpd
  set k : ι → ℝ := fun i => w i * K with hkd
  have hPx : Pv b x = p := by rw [hx, x1_Pv hb hW]; rfl
  have hQx : ∀ i j, Qm x i j = k i * (b i * ei i j + p j) := by
    intro i j
    rw [hx, x1_Qm hb hW]; rfl
  set q : ι → ℝ := fun i => 1 - 2 * w i with hqd
  have hqx : ∀ i, Qm x i i = q i := by
    intro i
    have h1 := wf_quad (mul_pos hK (hb i)).le
    have : (ei i : ι → ℝ) i = 1 := by simp [ei]
    rw [hQx]
    simp only [hkd, hpd, hqd, hwd, this]
    linear_combination -h1
  have hqk : ∀ i, q i = k i * (b i * (1 - w i)) := by
    intro i
    have h1 := wf_quad (mul_pos hK (hb i)).le
    simp only [hkd, hqd, hwd]
    linear_combination h1
  set dP : ι → ℝ := fun j => ∑ i, δ.1 i j with hdP
  set dQ : ι → ι → ℝ := fun i j => Qm δ i j with hdQ
  set dq : ι → ℝ := fun i => dQ i i with hdq
  have hQ0 : Wm b 1 x = 0 := by
    have hz : ∀ i, (Wm b 1 x *ᵥ iv b) i = 0 := by
      intro i
      obtain ⟨-, -, hF'⟩ := zero_A hb hF hS le_rfl i
      have : ∀ j, Wm b 1 x i j = 0 := fun j => by
        simp only [Wm, Matrix.of_apply]
        rw [hF' j]; ring
      simp [mulVec, dotProduct, this]
    ext i j
    rw [hWW i j, hz i, zero_div, Matrix.zero_apply]
  have hwm : ∀ (y : Unk ι) i j, Wm b 1 y i j = Qm y i i * Pv b y j + Pv b y i * Qm y i j
      + b i * Qm y i i * (ei i j - Qm y i j) := by
    intro y i j
    have hH : Hm b 1 y i = -(b i / 2) • Matrix.single i i 1 := by
      rw [Hm]; module
    have h1 : ((Qm y)ᵀ * Hm b 1 y i * Mm 1 (Qm y)) i j
        = -(b i / 2) * Qm y i i * (ei i j - Qm y i j) := by
      rw [hH, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, sandwich,
        Mm_apply]
      simp
      ring
    simp only [Wm, Matrix.of_apply, h1]
    ring
  set D : ι → ι → ℝ := fun i j => dq i * (p j + b i * ei i j) + q i * dP j
    + (dP i - b i * dq i) * Qm x i j + (p i - b i * q i) * dQ i j with hD
  set E : ι → ι → ℝ := fun i j => dq i * dP j + dP i * dQ i j - b i * dq i * dQ i j with hE
  have hWline : ∀ s i j, Wm b 1 (x + s • δ) i j = s * D i j + s ^ 2 * E i j := by
    intro s i j
    have h0 : Wm b 1 x i j = 0 := by rw [hQ0]; rfl
    rw [hwm] at h0 ⊢
    simp only [Qm_line, Pv_line]
    rw [hPx, hqx] at h0
    rw [hPx, hqx]
    simp only [hD, hE, hdq, hdQ, hdP]
    linear_combination h0
  have hYx : ∀ i, ∑ m, x.1 i m * (b m)⁻¹ = 0 := by
    intro i
    have h1 := congrFun (congrFun (congrArg Prod.fst hF) i) i
    have h2 : ∀ j, Wm b 1 x i j = 0 := fun j => by rw [hQ0]; rfl
    change Wm b 1 x i i - (∑ m, Wm b 1 x i m * (b m)⁻¹) / Bs b
      + (∑ m, x.1 i m * (b m)⁻¹) / Bs b = 0 at h1
    simp only [h2, zero_mul, sum_const_zero, zero_div, sub_zero, zero_add, div_eq_zero_iff,
      hB, or_false] at h1
    exact h1
  set dY : ι → ℝ := fun i => ∑ m, δ.1 i m * (b m)⁻¹ with hdY
  have hFYeq : ∀ i j, D i j - (∑ m, D i m * (b m)⁻¹) / Bs b + dY i / Bs b = 0 := by
    intro i j
    have h1 : HasDerivAt (fun s : ℝ => (Fm b (1, x + s • δ)).1 i j) 0 0 :=
      (hasDerivAt_pi.1 ((hasDerivAt_pi.1 h.fst) i)) j
    refine quad_deriv 0 _ (E i j - (∑ m, E i m * (b m)⁻¹) / Bs b) (fun s => ?_) h1
    show Wm b 1 (x + s • δ) i j - (∑ m, Wm b 1 (x + s • δ) i m * (b m)⁻¹) / Bs b
      + (∑ m, (x + s • δ).1 i m * (b m)⁻¹) / Bs b = _
    have h2 : ∑ m, Wm b 1 (x + s • δ) i m * (b m)⁻¹
        = s * (∑ m, D i m * (b m)⁻¹) + s ^ 2 * ∑ m, E i m * (b m)⁻¹ := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun m _ => by rw [hWline]; ring
    have h3 : ∑ m, (x + s • δ).1 i m * (b m)⁻¹ = s * dY i := by
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        sum_add_distrib, hYx, zero_add, hdY, mul_sum, mul_assoc]
    rw [h2, h3, hWline]
    ring
  have hdY0 : ∀ i, dY i = 0 := by
    intro i
    have h2 : ∑ j, (D i j - (∑ m, D i m * (b m)⁻¹) / Bs b + dY i / Bs b) * (b j)⁻¹ = 0 := by
      simp [hFYeq]
    simp only [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, ← mul_sum] at h2
    rw [← Bs, div_mul_cancel₀ _ hB, div_mul_cancel₀ _ hB, sub_self, zero_add] at h2
    exact h2
  have hDD : ∀ i j, D i j = 0 := by
    have hdPb : ∑ j, dP j * (b j)⁻¹ = 0 := by
      simp only [hdP, sum_mul]
      rw [sum_comm]
      exact sum_eq_zero fun i _ => hdY0 i
    have hdQb : ∀ i, ∑ j, dQ i j * (b j)⁻¹ = 0 := by
      intro i
      have h1 := Qm_iv (b := b) δ i
      change ∑ j, dQ i j * (b j)⁻¹ = dY i - (∑ m, dY m) / Fintype.card ι at h1
      rw [h1, hdY0, sum_eq_zero fun m _ => hdY0 m, zero_div, sub_zero]
    have hQb : ∀ i, ∑ j, Qm x i j * (b j)⁻¹ = 0 := fun i => congrFun hQiv i
    have hPb : ∑ j, p j * (b j)⁻¹ = -1 := by rw [← hPx]; exact hPiv
    have hDb : ∀ i, ∑ j, D i j * (b j)⁻¹ = 0 := by
      intro i
      have he : ∑ j, b i * ei i j * (b j)⁻¹ = 1 := by
        rw [sum_eq_single i]
        · simp [ei, mul_inv_cancel₀ (hb i).ne']
        · intro j _ hj; simp [ei, hj]
        · exact fun h => absurd (mem_univ _) h
      have e : ∑ j, D i j * (b j)⁻¹
          = dq i * (∑ j, p j * (b j)⁻¹ + ∑ j, b i * ei i j * (b j)⁻¹)
            + q i * (∑ j, dP j * (b j)⁻¹)
            + (dP i - b i * dq i) * (∑ j, Qm x i j * (b j)⁻¹)
            + (p i - b i * q i) * (∑ j, dQ i j * (b j)⁻¹) := by
        rw [← sum_add_distrib, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
          ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by simp only [hD]; ring
      rw [e, hPb, he, hdPb, hQb, hdQb]; ring
    intro i j
    have h1 := hFYeq i j
    rw [hDb, hdY0, zero_div, sub_zero, add_zero] at h1
    exact h1
  set dk : ι → ℝ := fun i => (dq i * (1 - b i * k i) + k i * dP i) / (b i * (1 - w i)) with hdk
  have hdQf : ∀ i j, dQ i j = k i * dP j + dk i * (p j + b i * ei i j) := by
    intro i j
    have h1 := hDD i j
    simp only [hD] at h1
    rw [hQx, hqk i] at h1
    have hbi := (hb i).ne'
    have hbw : b i * (1 - w i) ≠ 0 := mul_ne_zero hbi (hw1 i)
    have e : p i - b i * (k i * (b i * (1 - w i))) = -(b i * (1 - w i)) := by
      rw [← hqk i]; simp only [hpd, hqd]; ring
    rw [e] at h1
    have h2 : (b i * (1 - w i)) * dQ i j
        = (b i * (1 - w i)) * (k i * dP j) + (dq i * (1 - b i * k i) + k i * dP i)
          * (p j + b i * ei i j) := by
      linear_combination -h1
    refine mul_left_cancel₀ hbw ?_
    rw [h2]
    simp only [hdk]
    have hw1' := hw1 i
    field_simp
  have hbk : ∀ i, b i * k i = (1 - 2 * w i) / (1 - w i) := by
    intro i
    rw [eq_div_iff (hw1 i)]
    have := hqk i
    simp only [hqd] at this
    linear_combination -this
  have hdp : ∀ i, dP i = dk i * (b i ^ 2 * (1 - w i) ^ 2) := by
    intro i
    have h1 := hdQf i i
    have : (ei i : ι → ℝ) i = 1 := by simp [ei]
    rw [this] at h1
    have h2 : dq i = k i * dP i + dk i * (b i * (1 - w i)) := by
      have e : p i + b i * 1 = b i * (1 - w i) := by simp only [hpd]; ring
      rw [e] at h1
      exact h1
    have hbi := (hb i).ne'
    have h3 : dk i * (b i * (1 - w i)) = dq i * (1 - b i * k i) + k i * dP i := by
      simp only [hdk]
      rw [div_mul_cancel₀ _ (mul_ne_zero hbi (hw1 i))]
    have h4 : 1 - b i * k i = w i / (1 - w i) := by
      rw [hbk, eq_div_iff (hw1 i), sub_mul, div_mul_cancel₀ _ (hw1 i)]
      ring
    have h5 : k i = (1 - 2 * w i) / (b i * (1 - w i)) := by
      rw [eq_div_iff (mul_ne_zero hbi (hw1 i))]
      have := hqk i
      simp only [hqd] at this
      linear_combination -this
    rw [h4, h2, h5] at h3
    have h6 : (1 - 2 * w i) * (dP i - dk i * (b i ^ 2 * (1 - w i) ^ 2)) = 0 := by
      have hw1' := hw1 i
      field_simp at h3
      linear_combination -h3
    have h7 : 1 - 2 * w i ≠ 0 := by
      have := hw2 i
      exact (by linarith : (0:ℝ) < 1 - 2 * w i).ne'
    exact sub_eq_zero.1 ((mul_eq_zero.1 h6).resolve_left h7)
  set dK := ∑ i, dk i with hdK
  have hsumk : ∑ i, k i = K := by
    simp only [hkd, ← sum_mul]
    change Wsum b K * K = K
    rw [hW, one_mul]
  have hcol : ∀ j, K * dP j + dK * p j + dk j * b j = 0 := by
    intro j
    have h1 : ∑ i, dQ i j = 0 := colsum δ j
    simp only [hdQf, mul_add, sum_add_distrib, ← sum_mul, hsumk, ← hdK] at h1
    have h2 : ∑ i, dk i * (b i * ei i j) = dk j * b j := by
      rw [sum_eq_single j]
      · simp [ei]
      · intro i _ hi'
        simp [ei, hi'.symm]
      · exact fun h => absurd (mem_univ _) h
    rw [h2] at h1
    linear_combination h1
  set hh : ι → ℝ := fun j => K * b j * (1 - w j) ^ 2 with hhd
  have hh0 : ∀ j, 0 < hh j := fun j => by
    have h1 := hw2 j
    exact mul_pos (mul_pos hK (hb j)) (pow_pos (by linarith) 2)
  have hdkf : ∀ j, dk j = dK * (w j / (1 + hh j)) := by
    intro j
    have h1 := hcol j
    rw [hdp j] at h1
    simp only [hpd] at h1
    have h2 : b j * (dk j * (1 + hh j) - dK * w j) = 0 := by
      simp only [hhd]; linear_combination h1
    have h3 := sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (hb j).ne')
    have h4 : (1 + hh j) ≠ 0 := by have := hh0 j; positivity
    rw [← mul_div_assoc, eq_div_iff h4]
    exact h3
  have hdK0 : dK = 0 := by
    have h1 : dK = dK * ∑ j, w j / (1 + hh j) := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => hdkf j
    have h2 : ∑ j, w j / (1 + hh j) < 1 := by
      have h3 : ∑ j, w j = 1 := hW
      rw [← h3]
      refine sum_lt_sum_of_nonempty univ_nonempty fun j _ => ?_
      exact div_lt_self (hw0 j) (by linarith [hh0 j])
    have h4 : dK * (1 - ∑ j, w j / (1 + hh j)) = 0 := by linear_combination h1
    exact (mul_eq_zero.1 h4).resolve_right (by linarith)
  have hdk0 : ∀ j, dk j = 0 := fun j => by rw [hdkf, hdK0, zero_mul]
  have hdP0 : ∀ j, dP j = 0 := fun j => by rw [hdp, hdk0, zero_mul]
  have hdQ0 : ∀ i j, dQ i j = 0 := fun i j => by
    rw [hdQf, hdP0, hdk0, mul_zero, zero_mul, add_zero]
  have hδ1 : δ.1 = 0 := by
    funext i j
    have h1 : dQ i j = δ.1 i j - (∑ m, δ.1 m j) / Fintype.card ι := rfl
    have h2 : ∑ m, δ.1 m j = 0 := hdP0 j
    rw [hdQ0, h2, zero_div, sub_zero] at h1
    exact h1.symm
  have hδ2 : δ.2 = 0 := by
    funext i j m
    have h1 : HasDerivAt (fun s : ℝ => (Fm b (1, x + s • δ)).2 i j m) 0 0 :=
      (hasDerivAt_pi.1 ((hasDerivAt_pi.1 ((hasDerivAt_pi.1 h.snd) i)) j)) m
    refine quad_deriv 0 (δ.2 i j m) 0 (fun s => ?_) h1
    have hP' : Pv b (x + s • δ) = Pv b x := by
      funext a
      have h2 : ∑ c, δ.1 c a = 0 := hdP0 a
      rw [Pv_line, h2, mul_zero, add_zero]
    have hQ' : Qm (x + s • δ) = Qm x := by
      ext a c
      have h2 : Qm δ a c = 0 := hdQ0 a c
      rw [Qm_line, h2, mul_zero, add_zero]
    have hA' : Am (x + s • δ) i = Am x i + s • Am δ i := by
      ext a c
      simp [Am]
    have hL : ∀ (Q M : Matrix ι ι ℝ), Lm 1 Q M = M := fun Q M => by simp [Lm]
    have h3 : FAm b 1 (x + s • δ) i = FAm b 1 x i + s • Am δ i := by
      unfold FAm
      rw [hP', hQ', hA', hL, hL]
      abel
    have h4 : FAm b 1 x i = 0 := by
      ext a c
      exact congrFun (congrFun (congrFun (congrArg Prod.snd hF) i) a) c
    show FAm b 1 (x + s • δ) i j m = _
    rw [h3, h4, zero_add]
    simp [Am]
  exact Prod.ext hδ1 hδ2

end Static

/-! ## Existence -/

section Final

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ι → ℝ}

set_option maxHeartbeats 1000000 in
/-- A zero of the family at `d = 0` inside the domain. -/
theorem exists_zero_d0 [Nonempty ι] (hb : ∀ i, 0 < b i) (hN : 3 ≤ Fintype.card ι) :
    ∃ x : Unk ι, (0, x) ∈ Udom ∧ Fm b (0, x) = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ (Unk ι) = n := ⟨_, rfl⟩
  have e : (Fin n → ℝ) ≃L[ℝ] Unk ι :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_fin_fun, hn])
  obtain ⟨G, hG⟩ : ∃ G : ℝ × (Fin n → ℝ) → (Fin n → ℝ),
      G = fun z => e.symm (Fm b (z.1, e z.2)) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ × (Fin n → ℝ) → ℝ × Unk ι, E = fun z => (z.1, e z.2) := ⟨_, rfl⟩
  have hEc : Continuous E := by
    rw [hE]; exact continuous_fst.prodMk (e.continuous.comp continuous_snd)
  have hGs : ContDiff ℝ ∞ G := by
    rw [hG]
    exact e.symm.contDiff.comp
      (contDiff_Fm.comp (contDiff_fst.prodMk (e.contDiff.comp contDiff_snd)))
  have hE1 : ∀ z, E z = (z.1, e z.2) := fun z => by rw [hE]
  have hGz : ∀ z, G z = 0 ↔ Fm b (E z) = 0 := fun z => by
    simp only [hG, hE1]
    exact ⟨fun h => by simpa using congrArg e h, fun h => by rw [h, map_zero]⟩
  obtain ⟨K, hK, hW⟩ := Wsum_exists hb hN
  obtain ⟨hF1, hU1⟩ := x1_zero hb hN hK hW
  set y1 := e.symm (x1 b K) with hy1
  have he1 : e y1 = x1 b K := e.apply_symm_apply _
  have hcompact : IsCompact {z | z ∈ E ⁻¹' Udom ∧ z.1 ∈ Set.Icc (0:ℝ) 1 ∧ G z = 0} := by
    set h : (ℝ × Unk ι) → ℝ × (Fin n → ℝ) := fun w => (w.1, e.symm w.2) with hh
    have hc : Continuous h := continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)
    have himg : {z | z ∈ E ⁻¹' Udom ∧ z.1 ∈ Set.Icc (0:ℝ) 1 ∧ G z = 0}
        = h '' {z : ℝ × Unk ι | z ∈ Udom ∧ z.1 ∈ Set.Icc (0:ℝ) 1 ∧ Fm b z = 0} := by
      ext z
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨E z, ⟨h1, by rw [hE1]; exact h2, (hGz z).1 h3⟩, by simp [hh, hE1]⟩
      · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
        have hEh : E (h w) = w := by simp [hh, hE1]
        exact ⟨by rw [Set.mem_preimage, hEh]; exact h1, h2, (hGz _).2 (by rw [hEh]; exact h3)⟩
    rw [himg]
    exact (zeros_compact hb hN).image hc
  have huniq : ∀ y, (1, y) ∈ E ⁻¹' Udom → G (1, y) = 0 → y = y1 := by
    intro y hy h0
    have hy' : (1, e y) ∈ Udom := by simpa only [Set.mem_preimage, hE1] using hy
    have h0' : Fm b (1, e y) = 0 := by simpa only [hE1] using (hGz _).1 h0
    have := static_unique hb hN hK hW (e y) hy' h0'
    rw [hy1, ← this, e.symm_apply_apply]
  have hinj : Function.Injective (B53Homotopy.Dx G (1, y1)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 := B53Homotopy.hasFDerivAt_slice hGs 1 y1
    have hline : HasDerivAt (fun s : ℝ => y1 + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add y1
    have h2 : HasDerivAt (fun s : ℝ => G (1, y1 + s • v)) (B53Homotopy.Dx G (1, y1) v) 0 := by
      have h3 : HasFDerivAt (fun y => G (1, y)) (B53Homotopy.Dx G (1, y1))
          (y1 + (0:ℝ) • v) := by simpa using h1
      exact HasFDerivAt.comp_hasDerivAt (l := fun y => G (1, y))
        (f := fun s : ℝ => y1 + s • v) (0:ℝ) h3 hline
    rw [hv] at h2
    have h4 : HasDerivAt (fun s : ℝ => e (G (1, y1 + s • v))) 0 0 := by
      have := (e : (Fin n → ℝ) →L[ℝ] Unk ι).hasFDerivAt.comp_hasDerivAt (0:ℝ) h2
      simpa [Function.comp_def] using this
    have h5 : (fun s : ℝ => e (G (1, y1 + s • v)))
        = fun s : ℝ => Fm b (1, x1 b K + s • e v) := by
      funext s
      simp only [hG, ContinuousLinearEquiv.apply_symm_apply, map_add, map_smul, he1]
    rw [h5] at h4
    have h6 := nondeg hb hN hK hW (e v) h4
    simpa using congrArg e.symm h6
  obtain ⟨y, hyU, hy0⟩ := B53Homotopy.exists_zero_at_zero G hGs (E ⁻¹' Udom)
    (isOpen_Udom.preimage hEc) hcompact y1
    (show E (1, y1) ∈ Udom by rw [hE1]; simp only [he1]; exact hU1)
    ((hGz _).2 (by rw [hE1]; simp only [he1]; exact hF1)) huniq hinj
  refine ⟨e y, ?_, ?_⟩
  · simpa only [Set.mem_preimage, hE1] using hyU
  · simpa only [hE1] using (hGz _).1 hy0

/-- **Stationary linear equilibria of the Sannikov-Skrzypacz model exist** for every `N ≥ 3`, all
holding costs `b i > 0` and every `r > 0`: a solution of (15), (16) with the listed sign and
spectral conditions. `Q *ᵥ v` is `Q v`, `Q i` is row `i`, `fun k => Q k i` is column `i`. -/
theorem exists_stationary_linear_equilibrium (hN : 3 ≤ Fintype.card ι) (b : ι → ℝ)
    (hb : ∀ i, 0 < b i) (r : ℝ) (hr : 0 < r) :
    ∃ (P : ι → ℝ) (Q : Matrix ι ι ℝ) (A : ι → Matrix ι ι ℝ),
      -- (15)
      (∀ i j, P i * Q i j + Q i i * P j = 2 * (A i *ᵥ fun k => Q k i) j) ∧
      -- (16)
      (∀ i, r • A i + A i * Q + Qᵀ * A i
        = (1/2 : ℝ) • (vecMulVec P (Q i) + vecMulVec (Q i) P) - (b i / 2) • Matrix.single i i 1) ∧
      (∀ i, (A i).IsSymm) ∧
      -- signs
      (∀ i, P i < 0) ∧ (∀ i, 0 < Q i i) ∧
      -- market clearing and normalisation of the price
      (∀ j, ∑ i, Q i j = 0) ∧ (∑ i, P i * (b i)⁻¹ = -r⁻¹) ∧
      -- the kernel of `Q` is spanned by `1/b`; the eigenvalue zero is simple
      (∀ v : ι → ℝ, Q *ᵥ v = 0 ↔ ∃ c : ℝ, v = c • fun i => (b i)⁻¹) ∧
      (∀ v : ι → ℝ, Q *ᵥ (Q *ᵥ v) = 0 → Q *ᵥ v = 0) ∧
      -- all other eigenvalues of `Q` have positive real part
      (∀ (μ : ℂ) (y : ι → ℂ), y ≠ 0 → Q.map Complex.ofReal *ᵥ y = μ • y → μ ≠ 0 → 0 < μ.re) ∧
      -- the never-trade matrices
      (∀ i (μ : ℂ) (y : ι → ℂ), y ≠ 0 →
        (Q - (Q i i)⁻¹ • vecMulVec (fun k => Q k i) (Q i)).map Complex.ofReal *ᵥ y = μ • y →
        -(r / 2) < μ.re) := by
  haveI : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨x, hU, hF⟩ := exists_zero_d0 hb hN
  have hg := good_of_zero hb hF hU le_rfl zero_le_one
  obtain ⟨hS, ha⟩ := active hb hN hg
  obtain ⟨-, -, -, hdet, hG, hT, -⟩ := hg
  obtain ⟨hQiv, hPiv, -⟩ := zero_basic hb hF
  obtain ⟨-, -, hcontr, -⟩ := bounds1 hb hF hS le_rfl zero_le_one hG
  obtain ⟨hg0, hg1, -⟩ := gam_props hb
  set Q := Qm x with hQ
  set P := Pv b x with hP
  have hAs : ∀ i, (Am x i)ᵀ = Am x i := fun i => (zero_A hb hF hS zero_le_one i).1
  have h16 : ∀ i, Am x i + Am x i * Q + Qᵀ * Am x i
      = (1/2 : ℝ) • (vecMulVec P (Q i) + vecMulVec (Q i) P) - (b i / 2) • Matrix.single i i 1 := by
    intro i
    have h : FAm b 0 x i = 0 := by
      ext j k
      exact congrFun (congrFun (congrFun (congrArg Prod.snd hF) i) j) k
    have hM : Mm 0 Q = 1 := by simp [Mm]
    have hL : Lm 0 Q (Am x i) = Am x i + Am x i * Q + Qᵀ * Am x i := by
      simp only [Lm, sub_zero, one_smul, zero_mul, zero_smul]
      abel
    rw [FAm, ← hQ, ← hP, hM, hL, transpose_one, Matrix.one_mul, Matrix.mul_one] at h
    rw [← sub_eq_zero]
    refine Eq.trans ?_ h
    abel
  have h15 : ∀ i j, P i * Q i j + Q i i * P j = 2 * (Am x i *ᵥ fun k => Q k i) j := by
    intro i j
    obtain ⟨-, -, h⟩ := zero_A hb hF hS zero_le_one i
    have h1 := h j
    have hH : Hm b 0 x i = Am x i := by
      rw [Hm]; simp
    have hM : Mm 0 Q = 1 := by simp [Mm]
    rw [← hQ, ← hP, hH, hM, Matrix.mul_one] at h1
    have h2 : (Qᵀ * Am x i) i j = (Am x i *ᵥ fun k => Q k i) j := by
      rw [Matrix.mul_apply]
      refine sum_congr rfl fun m _ => ?_
      have : Am x i j m = Am x i m j := by
        conv_lhs => rw [← hAs i]
        rfl
      rw [transpose_apply]
      show Q m i * Am x i m j = Am x i j m * Q m i
      rw [this, mul_comm]
    rw [add_comm, ← h2]
    exact h1
  have hsum : ∑ i, P i * (b i)⁻¹ = -1 := hPiv
  have hker : ∀ v : ι → ℝ, Q *ᵥ v = 0 ↔ ∃ c : ℝ, v = c • fun i => (b i)⁻¹ := by
    intro v
    constructor
    · intro hv
      refine ⟨-(P ⬝ᵥ v), funext fun j => ?_⟩
      have h1 := kernel_claim hb hF hS zero_le_one j v hv
      have h2 := (mul_eq_zero.1 h1).resolve_left (ha j).1.ne'
      rw [← hP] at h2
      have hbj := (hb j).ne'
      rw [Pi.smul_apply, smul_eq_mul, ← div_eq_mul_inv, eq_div_iff hbj, mul_comm]
      linarith
    · rintro ⟨c, rfl⟩
      have e : (fun i => (b i)⁻¹) = iv b := rfl
      rw [e, mulVec_smul, hQiv, smul_zero]
  have hzsum : ∀ v : ι → ℝ, ∑ j, (Q *ᵥ v) j = 0 := by
    intro v
    simp only [mulVec, dotProduct]
    rw [sum_comm]
    simp [← sum_mul, hQ, colsum]
  have hcb : ∀ c : ℝ, (∑ i, c * (b i)⁻¹) = 0 → c = 0 := by
    intro c hc
    rw [← mul_sum, ← Bs] at hc
    exact (mul_eq_zero.1 hc).resolve_right (Bs_pos hb).ne'
  have hsimple : ∀ v : ι → ℝ, Q *ᵥ (Q *ᵥ v) = 0 → Q *ᵥ v = 0 := by
    intro v hv
    obtain ⟨c, hc⟩ := (hker _).1 hv
    have h1 : ∑ i, c * (b i)⁻¹ = 0 := by
      have := hzsum v
      rw [hc] at this
      exact this
    rw [hc, hcb c h1, zero_smul]
  have heig : ∀ (N : Matrix ι ι ℝ) (μ : ℂ) (y : ι → ℂ), y ≠ 0 →
      N.map Complex.ofReal *ᵥ y = μ • y →
      ∃ v w : ι → ℝ, (v ≠ 0 ∨ w ≠ 0) ∧ N *ᵥ v = μ.re • v - μ.im • w ∧
        N *ᵥ w = μ.im • v + μ.re • w ∧ v = (fun i => (y i).re) ∧ w = fun i => (y i).im := by
    intro N μ y hy h
    refine ⟨fun i => (y i).re, fun i => (y i).im, ?_, ?_, ?_, rfl, rfl⟩
    · by_contra h0
      push Not at h0
      exact hy (funext fun i => Complex.ext (congrFun h0.1 i) (congrFun h0.2 i))
    · funext i
      have h1 := congrArg Complex.re (congrFun h i)
      simpa [mulVec, dotProduct, Complex.re_sum, Complex.mul_re] using h1
    · funext i
      have h1 := congrArg Complex.im (congrFun h i)
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Complex.mul_im, Complex.im_sum,
        Matrix.map_apply, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at h1
      show ∑ j, N i j * (y j).im = μ.im * (y i).re + μ.re * (y i).im
      rw [h1]; ring
  have hpos : ∀ (μ : ℂ) (y : ι → ℂ), y ≠ 0 → Q.map Complex.ofReal *ᵥ y = μ • y → μ ≠ 0 →
      0 < μ.re := by
    intro μ y hy h hμ
    obtain ⟨v, w, hvw, hv, hw, -, -⟩ := heig Q μ y hy h
    set al := μ.re with hal
    set be := μ.im with hbe
    have hm : 0 < al ^ 2 + be ^ 2 := by
      have h1 := Complex.normSq_pos.2 hμ
      rw [Complex.normSq_apply, ← hal, ← hbe] at h1
      rw [sq, sq]; exact h1
    have hS0 : ∑ i, v i = 0 ∧ ∑ i, w i = 0 := by
      have h1 : al * (∑ i, v i) - be * (∑ i, w i) = 0 := by
        have := hzsum v
        rw [hv] at this
        simpa [sum_sub_distrib, ← mul_sum] using this
      have h2 : be * (∑ i, v i) + al * (∑ i, w i) = 0 := by
        have := hzsum w
        rw [hw] at this
        simpa [sum_add_distrib, ← mul_sum] using this
      have h3 : (al ^ 2 + be ^ 2) * (∑ i, v i) = 0 := by
        linear_combination al * h1 + be * h2
      have h4 : (al ^ 2 + be ^ 2) * (∑ i, w i) = 0 := by
        linear_combination al * h2 - be * h1
      exact ⟨(mul_eq_zero.1 h3).resolve_left hm.ne', (mul_eq_zero.1 h4).resolve_left hm.ne'⟩
    set n := nb b v + nb b w with hn
    have hn0 : 0 < n := by
      rcases hvw with h | h
      · exact add_pos_of_pos_of_nonneg (nb_pos hb v h) (nb_nonneg hb w)
      · exact add_pos_of_nonneg_of_pos (nb_nonneg hb v) (nb_pos hb w h)
    have hS1 : Sm 0 Q *ᵥ v = (1 + al) • v - be • w := by
      rw [Sm_mulVec, hv]; module
    have hS2 : Sm 0 Q *ᵥ w = be • v + (1 + al) • w := by
      rw [Sm_mulVec, hw]; module
    have hm1 : al ^ 2 + be ^ 2 ≤ gam b * ((1 + al) ^ 2 + be ^ 2) := by
      have hc : ∀ u, nb b (Q *ᵥ u) ≤ gam b * nb b (Sm 0 Q *ᵥ u) := by
        intro u
        have := hcontr (Sm 0 Q *ᵥ u)
        rwa [mulVec_mulVec, TS hdet] at this
      have h1 := add_le_add (hc v) (hc w)
      rw [hS1, hS2, hv, hw, ← mul_add] at h1
      simp only [← qf_diag] at h1
      rw [qf_rot, qf_rot] at h1
      simp only [qf_diag] at h1
      refine le_of_mul_le_mul_right ?_ hn0
      rw [mul_assoc]; exact h1
    have h2al : 0 < 1 + 2 * al := by
      have h1 : gam b * ((1 + al) ^ 2 + be ^ 2) ≤ (1 + al) ^ 2 + be ^ 2 :=
        mul_le_of_le_one_left (add_nonneg (sq_nonneg _) (sq_nonneg _)) hg1.le
      rcases (hm1.trans h1).eq_or_lt with h | h
      · have h3 : (1 + al) ^ 2 + be ^ 2 = 0 := by
          by_contra h4
          have := mul_lt_of_lt_one_left
            (lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm h4)) hg1
          linarith
        linarith
      · nlinarith
    set Φv := (∑ i, qf (Gm b x i) v) + ∑ i, qf (Gm b x i) w with hΦv
    have hΦ0 : 0 ≤ Φv := add_nonneg (sum_nonneg fun i _ => hG i v) (sum_nonneg fun i _ => hG i w)
    have hid : al * n = (1 + 2 * al) * Φv := by
      have hL : ∀ i u, qf (Lm 0 Q (Gm b x i)) u
          = (P ⬝ᵥ u) * (Q *ᵥ u) i + b i * u i * (Q *ᵥ u) i := by
        intro i u
        obtain ⟨-, -, -, -, h, -⟩ := zero_ids hb hF hS zero_le_one i
        rw [h u]
        have : Qm x i ⬝ᵥ u = (Q *ᵥ u) i := rfl
        rw [this, ← hP]; ring
      have hLs : ∀ u, ∑ i, qf (Lm 0 Q (Gm b x i)) u = ∑ i, b i * u i * (Q *ᵥ u) i := by
        intro u
        rw [sum_congr rfl fun i _ => hL i u, sum_add_distrib, ← mul_sum, hzsum, mul_zero,
          zero_add]
      have h1 : ∑ i, (qf (Lm 0 Q (Gm b x i)) v + qf (Lm 0 Q (Gm b x i)) w)
          = ∑ i, rho 0 al be * (qf (Gm b x i) v + qf (Gm b x i) w) :=
        sum_congr rfl fun i _ => eig_identity 0 al be Q _ v w hv hw
      rw [sum_add_distrib, hLs, hLs, ← mul_sum, sum_add_distrib, ← hΦv] at h1
      have h2 : rho 0 al be = 1 + 2 * al := by unfold rho; ring
      rw [h2] at h1
      rw [← h1, hn, hv, hw, nb, nb, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hal0 : 0 ≤ al := by
      have h1 := mul_nonneg h2al.le hΦ0
      rw [← hid] at h1
      exact nonneg_of_mul_nonneg_left h1 hn0
    refine lt_of_le_of_ne hal0 fun h0 => ?_
    have hΦz : Φv = 0 := by
      rw [← h0, zero_mul] at hid
      linarith
    have hGz : ∀ i, qf (Gm b x i) v = 0 ∧ qf (Gm b x i) w = 0 := by
      intro i
      have h1 : ∑ i, qf (Gm b x i) v = 0 ∧ ∑ i, qf (Gm b x i) w = 0 := by
        have a1 := sum_nonneg fun i (_ : i ∈ univ) => hG i v
        have a2 := sum_nonneg fun i (_ : i ∈ univ) => hG i w
        constructor <;> linarith
      exact ⟨(sum_eq_zero_iff_of_nonneg fun i _ => hG i v).1 h1.1 i (mem_univ _),
        (sum_eq_zero_iff_of_nonneg fun i _ => hG i w).1 h1.2 i (mem_univ _)⟩
    obtain ⟨-, hcs, -, -⟩ := bounds1 hb hF hS le_rfl zero_le_one hG
    have hτ : ∀ u : ι → ℝ, (∀ i, qf (Gm b x i) u = 0) → Q *ᵥ u = 0 := by
      intro u hu
      have h1 : Tm 0 Q *ᵥ u = 0 := by
        funext i
        have h2 := hcs i u
        rw [hu, mul_zero] at h2
        have h3 : (tau 0 x i ⬝ᵥ u) ^ 2 = 0 := by
          refine le_antisymm ?_ (sq_nonneg _)
          by_contra h4
          exact absurd h2 (not_le.2 (mul_pos (hb i) (not_le.1 h4)))
        exact (pow_eq_zero_iff two_ne_zero).1 h3
      rw [← S_T hdet, ← mulVec_mulVec, h1, mulVec_zero]
    have hz : ∀ u : ι → ℝ, Q *ᵥ u = 0 → ∑ i, u i = 0 → u = 0 := by
      intro u hu hsu
      obtain ⟨c, hc⟩ := (hker u).1 hu
      rw [hc] at hsu
      rw [hc, hcb c hsu, zero_smul]
    have hv0 := hz v (hτ v fun i => (hGz i).1) hS0.1
    have hw0 := hz w (hτ w fun i => (hGz i).2) hS0.2
    rcases hvw with h | h
    · exact h hv0
    · exact h hw0
  have hQt : ∀ i (μ : ℂ) (y : ι → ℂ), y ≠ 0 →
      (Q - (Q i i)⁻¹ • vecMulVec (fun k => Q k i) (Q i)).map Complex.ofReal *ᵥ y = μ • y →
      -(1 / 2) < μ.re := by
    intro i μ y hy h
    obtain ⟨v, w, hvw, hv, hw, -, -⟩ := heig _ μ y hy h
    obtain ⟨-, Φ, hΦ, hL⟩ := (hU i).2.2.2
    have h1 := eig_identity 0 μ.re μ.im _ Φ v w hv hw
    have h2 : rho 0 μ.re μ.im = 1 + 2 * μ.re := by unfold rho; ring
    have h0 : ∀ (M : Matrix ι ι ℝ), PD M → ∀ u, 0 ≤ qf M u := by
      intro M hM u
      rcases eq_or_ne u 0 with rfl | hu
      · simp [qf_zero_vec]
      · exact (hM.2 u hu).le
    have h3 : ∀ (M : Matrix ι ι ℝ), PD M → 0 < qf M v + qf M w := by
      intro M hM
      rcases hvw with h | h
      · exact add_pos_of_pos_of_nonneg (hM.2 v h) (h0 M hM w)
      · exact add_pos_of_nonneg_of_pos (h0 M hM v) (hM.2 w h)
    have h4 := h3 _ hL
    have h4' : 0 < rho 0 μ.re μ.im * (qf Φ v + qf Φ w) := lt_of_lt_of_eq h4 h1
    rw [h2] at h4'
    have h5 := pos_of_mul_pos_left h4' (h3 Φ hΦ).le
    linarith
  -- rescaling to a general interest rate
  refine ⟨r⁻¹ • P, r • Q, fun i => r⁻¹ • Am x i, fun i j => ?_, fun i => ?_, fun i => ?_,
    fun i => ?_, fun i => ?_, fun j => ?_, ?_, fun v => ?_, fun v hv => ?_, fun μ y hy h hμ => ?_,
    fun i μ y hy h => ?_⟩
  · have e : (fun k => (r • Q) k i) = r • fun k => Q k i := rfl
    rw [e, mulVec_smul, smul_mulVec, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have h1 := h15 i j
    simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    have := hr.ne'
    field_simp
    linear_combination h1
  · have e : ∀ a c : ι → ℝ, vecMulVec (r⁻¹ • a) (r • c) = vecMulVec a c := by
      intro a c
      ext j k
      have := hr.ne'
      simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
    have e' : ∀ a c : ι → ℝ, vecMulVec (r • c) (r⁻¹ • a) = vecMulVec c a := by
      intro a c
      ext j k
      have := hr.ne'
      simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
    have e1 : (r • Q) i = r • Q i := rfl
    rw [e1, e, e', transpose_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hr.ne',
      inv_mul_cancel₀ hr.ne', one_smul]
    exact h16 i
  · show _ᵀ = _
    rw [transpose_smul, hAs]
  · exact mul_neg_of_pos_of_neg (inv_pos.2 hr) (ha i).2.2
  · exact mul_pos hr (ha i).2.1
  · simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sum, hQ, colsum, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, hsum, mul_neg, mul_one]
  · rw [smul_mulVec, smul_eq_zero, or_iff_right hr.ne']
    exact hker v
  · simp only [smul_mulVec, mulVec_smul, smul_smul] at hv
    rw [smul_eq_zero, or_iff_right (mul_ne_zero hr.ne' hr.ne')] at hv
    rw [smul_mulVec, hsimple v hv, smul_zero]
  · have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have e : (r • Q).map Complex.ofReal = (r:ℂ) • Q.map Complex.ofReal := by
      ext j k
      simp
    have h1 : Q.map Complex.ofReal *ᵥ y = ((r:ℂ)⁻¹ * μ) • y := by
      rw [e, smul_mulVec] at h
      rw [← smul_smul, ← h, smul_smul, inv_mul_cancel₀ hr', one_smul]
    have h2 := hpos _ y hy h1 (mul_ne_zero (inv_ne_zero hr') hμ)
    rw [← Complex.ofReal_inv, Complex.re_ofReal_mul] at h2
    exact pos_of_mul_pos_right h2 (inv_nonneg.2 hr.le)
  · have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have e0 : (r • Q) - ((r • Q) i i)⁻¹ • vecMulVec (fun k => (r • Q) k i) ((r • Q) i)
        = r • (Q - (Q i i)⁻¹ • vecMulVec (fun k => Q k i) (Q i)) := by
      ext j k
      simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
      rw [mul_inv]
      have := hr.ne'
      field_simp
    set N := Q - (Q i i)⁻¹ • vecMulVec (fun k => Q k i) (Q i) with hNd
    have e : (r • N).map Complex.ofReal = (r:ℂ) • N.map Complex.ofReal := by
      ext j k
      simp
    have h1 : N.map Complex.ofReal *ᵥ y = ((r:ℂ)⁻¹ * μ) • y := by
      rw [e0, e, smul_mulVec] at h
      rw [← smul_smul, ← h, smul_smul, inv_mul_cancel₀ hr', one_smul]
    have h2 := hQt i _ y hy h1
    rw [← Complex.ofReal_inv, Complex.re_ofReal_mul] at h2
    have h3 := mul_lt_mul_of_pos_left h2 hr
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at h3
    linarith

end Final
