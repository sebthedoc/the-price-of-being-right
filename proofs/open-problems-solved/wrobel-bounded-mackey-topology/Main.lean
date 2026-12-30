/-
Conjecture 2.3 of A. J. Wrobel, "Bounded topologies on Banach spaces and some of their uses
in economic theory: a review", arXiv:2005.05202v4.
-/
import Mathlib

open Set Filter Topology MeasureTheory
open scoped ENNReal

set_option linter.style.haveILetI false

namespace BoundedMackey

/-! ## Definitions -/

section Defs

variable (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The weakly compact subsets of `P`. -/
def WC : Set (Set P) := {K | IsCompact (toWeakSpace ℝ P '' K)}

/-- The dual of `P` with the topology of uniform convergence on weakly compact sets.
This is the Mackey topology `m(P*, P)` (by Krein's theorem the closed absolutely convex hull of a
weakly compact set is weakly compact). -/
abbrev MackeyDual := UniformConvergenceCLM (RingHom.id ℝ) ℝ (WC P)

/-- The Mackey topology on the dual. -/
@[reducible] noncomputable def mTop : TopologicalSpace (StrongDual ℝ P) :=
  (inferInstance : TopologicalSpace (MackeyDual P))

/-- The bounded Mackey topology: the finest topology whose restriction to every ball is
coarser than the Mackey topology there. -/
@[reducible] noncomputable def bmTop : TopologicalSpace (StrongDual ℝ P) :=
  ⨆ n : ℕ, TopologicalSpace.coinduced
    (Subtype.val : Metric.closedBall (0 : StrongDual ℝ P) n → StrongDual ℝ P)
    (TopologicalSpace.induced Subtype.val (mTop P))

end Defs

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

lemma isOpen_bm (U : Set (StrongDual ℝ P)) :
    IsOpen[bmTop P] U ↔ ∀ n : ℕ, ∃ O : Set (StrongDual ℝ P), IsOpen[mTop P] O ∧
      ∀ f : StrongDual ℝ P, ‖f‖ ≤ n → (f ∈ O ↔ f ∈ U) := by
  unfold bmTop
  rw [isOpen_iSup_iff]
  refine forall_congr' fun n => ?_
  rw [isOpen_coinduced]
  letI := mTop P
  rw [isOpen_induced_iff]
  constructor
  · rintro ⟨O, hO, h⟩
    refine ⟨O, hO, fun f hf => ?_⟩
    have := Set.ext_iff.1 h ⟨f, by simpa using hf⟩
    simpa using this
  · rintro ⟨O, hO, h⟩
    refine ⟨O, hO, ?_⟩
    ext ⟨f, hf⟩
    exact h f (by simpa using hf)

lemma wc_nonempty : (WC P).Nonempty := ⟨∅, by simp [WC]⟩

lemma wc_directed : DirectedOn (· ⊆ ·) (WC P) := by
  intro a ha b hb
  refine ⟨a ∪ b, ?_, subset_union_left, subset_union_right⟩
  simp only [WC, mem_setOf_eq, image_union]
  exact IsCompact.union ha hb

/-- A weakly compact set is norm bounded (uniform boundedness). -/
lemma wc_bounded {K : Set P} (hK : K ∈ WC P) : ∃ C : ℝ, ∀ p ∈ K, ‖p‖ ≤ C := by
  have h : ∀ f : StrongDual ℝ P, ∃ C, ∀ p : K,
      ‖NormedSpace.inclusionInDoubleDual ℝ P p.1 f‖ ≤ C := by
    intro f
    have hc : Continuous fun w : WeakSpace ℝ P => f ((toWeakSpace ℝ P).symm w) :=
      WeakBilin.eval_continuous (topDualPairing ℝ P).flip f
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn hK hc.continuousOn
    refine ⟨C, fun p => ?_⟩
    have := hC _ (mem_image_of_mem (toWeakSpace ℝ P) p.2)
    simpa [NormedSpace.dual_def] using this
  obtain ⟨C, hC⟩ := banach_steinhaus h
  refine ⟨C, fun p hp => ?_⟩
  have h2 := hC ⟨p, hp⟩
  have : ‖NormedSpace.inclusionInDoubleDualLi ℝ (E := P) p‖ = ‖p‖ :=
    (NormedSpace.inclusionInDoubleDualLi ℝ (E := P)).norm_map p
  exact this ▸ h2

/-- Basic neighbourhoods of `0` for the Mackey topology. -/
lemma nhds_m_zero :
    (@nhds _ (mTop P) 0).HasBasis (fun Kε : Set P × ℝ => Kε.1 ∈ WC P ∧ 0 < Kε.2)
      (fun Kε => {f : StrongDual ℝ P | ∀ p ∈ Kε.1, ‖f p‖ < Kε.2}) := by
  have h := UniformConvergenceCLM.hasBasis_nhds_zero_of_basis
    (σ := RingHom.id ℝ) (E := P) (F := ℝ) (WC P) wc_nonempty wc_directed
    (Metric.nhds_basis_ball (x := (0 : ℝ)))
  simp only [mem_ball_zero_iff] at h
  exact h

lemma m_group : @IsTopologicalAddGroup (StrongDual ℝ P) (mTop P) _ :=
  inferInstanceAs (IsTopologicalAddGroup (MackeyDual P))

lemma nhds_m (z : StrongDual ℝ P) :
    (@nhds _ (mTop P) z).HasBasis (fun Kε : Set P × ℝ => Kε.1 ∈ WC P ∧ 0 < Kε.2)
      (fun Kε => {f : StrongDual ℝ P | ∀ p ∈ Kε.1, ‖f p - z p‖ < Kε.2}) := by
  letI := mTop P
  haveI := m_group (P := P)
  have h := (nhds_m_zero (P := P)).comap (fun f => f - z)
  have e : comap (fun f : StrongDual ℝ P => f - z) (𝓝 0) = 𝓝 z := by
    have := (Homeomorph.subRight z).comap_nhds_eq (0 : StrongDual ℝ P)
    simpa using this
  rw [e] at h
  simpa [preimage_setOf_eq] using h

lemma singleton_wc (p : P) : ({p} : Set P) ∈ WC P := by
  simp [WC]

lemma m_t2 : @T2Space (StrongDual ℝ P) (mTop P) := by
  letI := mTop P
  haveI := m_group (P := P)
  have : T1Space (StrongDual ℝ P) := by
    refine IsTopologicalAddGroup.t1Space _ ?_
    rw [← closure_subset_iff_isClosed]
    intro f hf
    rw [mem_singleton_iff]
    ext p
    by_contra hp
    have hp' : 0 < ‖f p‖ := by simpa using hp
    obtain ⟨g, hg, h0⟩ :=
      (mem_closure_iff_nhds_basis (nhds_m f)).1 hf ({p}, ‖f p‖) ⟨singleton_wc p, hp'⟩
    rw [mem_singleton_iff] at hg
    subst hg
    have := h0 p rfl
    simp at this
  infer_instance

/-- Scaled bounded families are small for the Mackey topology. -/
lemma small_of_bounded {U : Set (StrongDual ℝ P)} (hU : U ∈ @nhds _ (mTop P) 0) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ f : StrongDual ℝ P, ‖f‖ ≤ 1 → ((n : ℝ)⁻¹ • f) ∈ U := by
  obtain ⟨⟨K, ε⟩, ⟨hK, hε⟩, hsub⟩ := nhds_m_zero.mem_iff.1 hU
  obtain ⟨C, hC⟩ := wc_bounded hK
  obtain ⟨N, hN⟩ := exists_nat_gt (max C 0 / ε)
  refine ⟨N, fun n hn f hf => hsub fun p hp => ?_⟩
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (le_max_right _ _) hε.le) hN
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hN0 (by exact_mod_cast hn)
  have h1 : ‖f p‖ ≤ max C 0 := by
    calc ‖f p‖ ≤ ‖f‖ * ‖p‖ := f.le_opNorm p
      _ ≤ 1 * max C 0 :=
        mul_le_mul hf ((hC p hp).trans (le_max_left _ _)) (norm_nonneg _) zero_le_one
      _ = max C 0 := one_mul _
  have h2 : max C 0 < ε * n := by
    have : max C 0 / ε < n := hN.trans_le (by exact_mod_cast hn)
    rw [div_lt_iff₀ hε] at this
    linarith
  show ‖(n : ℝ)⁻¹ * f p‖ < ε
  rw [norm_mul, norm_inv, Real.norm_natCast, inv_mul_lt_iff₀ hn0]
  linarith

/-! ## The criterion: `bm` is not a vector topology -/

theorem not_continuousAdd (x y : ℕ → StrongDual ℝ P)
    (hx : ∀ k, ‖x k‖ ≤ 1)
    (hxc : ∀ z, ¬ @MapClusterPt _ (mTop P) _ z atTop x)
    (hy : ∀ j, ‖y j‖ = 1)
    (hy0 : Tendsto y atTop (@nhds _ (mTop P) 0)) :
    ¬ @ContinuousAdd (StrongDual ℝ P) (bmTop P) _ := by
  intro hadd
  letI := mTop P
  haveI := m_group (P := P)
  haveI := m_t2 (P := P)
  haveI : ContinuousConstSMul ℝ (StrongDual ℝ P) :=
    inferInstanceAs (ContinuousConstSMul ℝ (MackeyDual P))
  let D : ℕ → Set (StrongDual ℝ P) := fun m =>
    {z | ∃ j k, j ≤ k ∧ z = (m : ℝ)⁻¹ • x k + (m : ℝ) • y j}
  have hDclosed : ∀ m : ℕ, 2 ≤ m → IsClosed (D m) := by
    intro m hm
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    refine closure_subset_iff_isClosed.1 fun z hz => ?_
    -- a neighbourhood of `z` meets `D m` in a finite set
    have key : ∃ F : Set (StrongDual ℝ P), F.Finite ∧ F ⊆ D m ∧ ∃ U ∈ 𝓝 z, U ∩ D m ⊆ F := by
      have hxc' : ∀ w, ∃ U ∈ 𝓝 w, ∀ᶠ k in atTop, x k ∉ U := by
        intro w
        have := hxc w
        rw [mapClusterPt_iff_frequently] at this
        push Not at this
        exact this
      obtain ⟨U, hU, hUx⟩ := hxc' ((m : ℝ) • z)
      -- continuity of `(a, b) ↦ m • a - (m*m) • b` at `(z, 0)`
      have hcont : Continuous fun q : StrongDual ℝ P × StrongDual ℝ P =>
          (m : ℝ) • q.1 - ((m : ℝ) * m) • q.2 := by
        have h1 : Continuous fun q : StrongDual ℝ P × StrongDual ℝ P => (m : ℝ) • q.1 :=
          continuous_fst.const_smul (m : ℝ)
        have h2 : Continuous fun q : StrongDual ℝ P × StrongDual ℝ P => ((m : ℝ) * m) • q.2 :=
          continuous_snd.const_smul ((m : ℝ) * m)
        exact h1.sub h2
      have hU' : (fun q : StrongDual ℝ P × StrongDual ℝ P =>
          (m : ℝ) • q.1 - ((m : ℝ) * m) • q.2) ⁻¹' U ∈ 𝓝 (z, (0 : StrongDual ℝ P)) := by
        refine hcont.continuousAt.preimage_mem_nhds ?_
        simpa using hU
      rw [mem_nhds_prod_iff] at hU'
      obtain ⟨V, hV, W, hW, hVW⟩ := hU'
      obtain ⟨J, hJ⟩ := eventually_atTop.1 (hy0.eventually_mem hW)
      obtain ⟨K, hK⟩ := eventually_atTop.1 hUx
      have hfin : ∀ j, ∃ Vj ∈ 𝓝 z, ∃ N, ∀ k ≥ N, (m : ℝ)⁻¹ • x k + (m : ℝ) • y j ∉ Vj := by
        intro j
        obtain ⟨Uj, hUj, hUjx⟩ := hxc' ((m : ℝ) • (z - (m : ℝ) • y j))
        have hc : Continuous fun a : StrongDual ℝ P => (m : ℝ) • (a - (m : ℝ) • y j) := by
          have h1 : Continuous fun a : StrongDual ℝ P => a - (m : ℝ) • y j :=
            continuous_id.sub continuous_const
          exact h1.const_smul (m : ℝ)
        refine ⟨_, hc.continuousAt.preimage_mem_nhds hUj, ?_⟩
        obtain ⟨N, hN⟩ := eventually_atTop.1 hUjx
        refine ⟨N, fun k hk hmem => hN k hk ?_⟩
        simpa [smul_smul, hm0] using hmem
      choose Vj hVj N hN using hfin
      let M := max K ((Finset.range J).sup N)
      let F : Set (StrongDual ℝ P) :=
        (fun q : ℕ × ℕ => (m : ℝ)⁻¹ • x q.2 + (m : ℝ) • y q.1) ''
          {q | q.1 ≤ q.2 ∧ q.2 < M}
      refine ⟨F, ?_, ?_, V ∩ ⋂ j ∈ Finset.range J, Vj j, ?_, ?_⟩
      · refine Set.Finite.image _ (((finite_Iio M).prod (finite_Iio M)).subset ?_)
        rintro ⟨j, k⟩ ⟨h1, h2⟩
        exact ⟨lt_of_le_of_lt h1 h2, h2⟩
      · rintro _ ⟨⟨j, k⟩, ⟨h1, -⟩, rfl⟩
        exact ⟨j, k, h1, rfl⟩
      · exact inter_mem hV ((biInter_finset_mem _).2 fun j _ => hVj j)
      · rintro w ⟨⟨hwV, hwj⟩, j, k, hjk, rfl⟩
        refine ⟨(j, k), ⟨hjk, ?_⟩, rfl⟩
        by_contra hk
        push Not at hk
        rcases lt_or_ge j J with hj | hj
        · have hw : (m : ℝ)⁻¹ • x k + (m : ℝ) • y j ∈ Vj j :=
            mem_iInter₂.1 hwj j (Finset.mem_range.2 hj)
          exact hN j k (le_trans (le_trans (Finset.le_sup (Finset.mem_range.2 hj))
            (le_max_right _ _)) hk) hw
        · have hmem := hVW (mk_mem_prod hwV (hJ j hj))
          have heq : (m : ℝ) • ((m : ℝ)⁻¹ • x k + (m : ℝ) • y j) - ((m : ℝ) * m) • y j
              = x k := by
            rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hm0, one_smul,
              add_sub_cancel_right]
          rw [mem_preimage] at hmem
          simp only [heq] at hmem
          exact hK k (le_trans (le_max_left _ _) hk) hmem
    obtain ⟨F, hF, hFD, U, hU, hUF⟩ := key
    have : z ∈ closure F := by
      rw [mem_closure_iff_nhds]
      intro t ht
      obtain ⟨w, ⟨hwt, hwU⟩, hwD⟩ := mem_closure_iff_nhds.1 hz _ (inter_mem ht hU)
      exact ⟨w, hwt, hUF ⟨hwU, hwD⟩⟩
    rw [hF.isClosed.closure_eq] at this
    exact hFD this
  let C : Set (StrongDual ℝ P) := ⋃ m ∈ {m : ℕ | 2 ≤ m}, D m
  -- norm of the elements of `D m`
  have hnorm : ∀ m : ℕ, 2 ≤ m → ∀ z ∈ D m, (m : ℝ) - 1 / 2 ≤ ‖z‖ := by
    rintro m hm z ⟨j, k, -, rfl⟩
    have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have a : ‖(m : ℝ) • y j‖ = m := by
      rw [norm_smul, hy, mul_one, Real.norm_natCast]
    have b : ‖(m : ℝ)⁻¹ • x k‖ ≤ 1 / 2 := by
      rw [norm_smul, norm_inv, Real.norm_natCast, one_div]
      calc (m : ℝ)⁻¹ * ‖x k‖ ≤ (m : ℝ)⁻¹ * 1 := by gcongr; exact hx k
        _ ≤ 2⁻¹ := by rw [mul_one]; exact inv_anti₀ two_pos h2
    have c := norm_sub_le ((m : ℝ)⁻¹ • x k + (m : ℝ) • y j) ((m : ℝ)⁻¹ • x k)
    rw [add_sub_cancel_left, a] at c
    linarith
  have hCopen : IsOpen[bmTop P] Cᶜ := by
    rw [isOpen_bm]
    intro n
    let E : Set (StrongDual ℝ P) := ⋃ m ∈ Finset.Icc 2 (n + 1), D m
    refine ⟨Eᶜ, ?_, fun f hf => ?_⟩
    · exact (isClosed_biUnion_finset fun m hm => hDclosed m (Finset.mem_Icc.1 hm).1).isOpen_compl
    · refine not_congr ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨m, hm, hfm⟩ := mem_iUnion₂.1 h
        exact mem_iUnion₂.2 ⟨m, (Finset.mem_Icc.1 hm).1, hfm⟩
      · obtain ⟨m, hm, hfm⟩ := mem_iUnion₂.1 h
        refine mem_iUnion₂.2 ⟨m, Finset.mem_Icc.2 ⟨hm, ?_⟩, hfm⟩
        have h1 := hnorm m hm f hfm
        have : (m : ℝ) < (n : ℝ) + 2 := by linarith
        have : m < n + 2 := by exact_mod_cast this
        omega
  have h0 : (0 : StrongDual ℝ P) ∈ Cᶜ := by
    intro h
    obtain ⟨m, hm, hfm⟩ := mem_iUnion₂.1 h
    have h1 := hnorm m hm 0 hfm
    have : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m from hm)
    rw [norm_zero] at h1
    linarith
  -- a `bm`-neighbourhood `V` of `0` with `V + V ⊆ Cᶜ`
  have hV : ∃ V : Set (StrongDual ℝ P), IsOpen[bmTop P] V ∧ 0 ∈ V ∧
      ∀ a ∈ V, ∀ b ∈ V, a + b ∈ Cᶜ := by
    letI := bmTop P
    haveI := hadd
    have h1 : Cᶜ ∈ 𝓝 ((0 : StrongDual ℝ P) + 0) := by
      rw [add_zero]; exact hCopen.mem_nhds h0
    have h2 := (continuous_add.tendsto ((0 : StrongDual ℝ P), (0 : StrongDual ℝ P))) h1
    obtain ⟨V, W, hVo, h0V, hWo, h0W, hsub⟩ := mem_nhds_prod_iff'.1 h2
    exact ⟨V ∩ W, hVo.inter hWo, ⟨h0V, h0W⟩,
      fun a ha b hb => hsub (mk_mem_prod ha.1 hb.2)⟩
  obtain ⟨V, hVo, hV0, hVV⟩ := hV
  rw [isOpen_bm] at hVo
  obtain ⟨O1, hO1, h1⟩ := hVo 1
  have h0O1 : (0 : StrongDual ℝ P) ∈ O1 := (h1 0 (by simp)).2 hV0
  obtain ⟨N, hN⟩ := small_of_bounded (hO1.mem_nhds h0O1)
  set m := max N 2 with hm
  have hm2 : 2 ≤ m := le_max_right _ _
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_trans (by norm_num) hm2
  obtain ⟨Om, hOm, h2⟩ := hVo m
  have h0Om : (0 : StrongDual ℝ P) ∈ Om := (h2 0 (by simp)).2 hV0
  have hmy : Tendsto (fun j => (m : ℝ) • y j) atTop (𝓝 0) := by
    simpa using hy0.const_smul (m : ℝ)
  obtain ⟨j, hj⟩ := (hmy.eventually_mem (hOm.mem_nhds h0Om)).exists
  have ha : (m : ℝ)⁻¹ • x j ∈ V := by
    refine (h1 _ ?_).1 (hN m (le_max_left _ _) (x j) (hx j))
    rw [norm_smul, norm_inv, Real.norm_natCast, Nat.cast_one]
    calc (m : ℝ)⁻¹ * ‖x j‖ ≤ 1 * 1 := by
          gcongr
          · exact inv_le_one_of_one_le₀ hm1
          · exact hx j
      _ = 1 := one_mul _
  have hb : (m : ℝ) • y j ∈ V := by
    refine (h2 _ ?_).1 hj
    rw [norm_smul, hy, mul_one, Real.norm_natCast]
  exact hVV _ ha _ hb (mem_iUnion₂.2 ⟨m, hm2, j, j, le_rfl, rfl⟩)

/-- Consequently `bm` is not the Mackey topology. -/
theorem bm_ne_m_of_not_continuousAdd
    (h : ¬ @ContinuousAdd (StrongDual ℝ P) (bmTop P) _) : bmTop P ≠ mTop P := by
  intro e
  apply h
  rw [e]
  letI := mTop P
  haveI := m_group (P := P)
  infer_instance

/-- A sequence of functionals biorthogonal to a weakly null sequence has no Mackey cluster point. -/
lemma no_cluster_of_biorthogonal (x : ℕ → StrongDual ℝ P) (p : ℕ → P)
    (hp : Tendsto (fun n => toWeakSpace ℝ P (p n)) atTop (𝓝 0))
    (hxp : ∀ k, x k (p k) = 1) (hxp0 : ∀ k n, k ≠ n → x k (p n) = 0) :
    ∀ z, ¬ @MapClusterPt _ (mTop P) _ z atTop x := by
  intro z hz
  letI := mTop P
  have hK : insert 0 (range p) ∈ WC P := by
    have := hp.isCompact_insert_range
    simpa [WC, image_insert_eq, ← range_comp, Function.comp_def] using this
  have hfreq : ∃ᶠ k in atTop, x k ∈ {f : StrongDual ℝ P |
      ∀ q ∈ insert 0 (range p), ‖f q - z q‖ < 1 / 2} :=
    (mapClusterPt_iff_frequently.1 hz) _ ((nhds_m z).mem_of_mem
      (i := (insert 0 (range p), 1 / 2)) ⟨hK, by norm_num⟩)
  obtain ⟨k, -, hk⟩ := (frequently_atTop.1 hfreq) 0
  obtain ⟨l, hl, hl'⟩ := (frequently_atTop.1 hfreq) (k + 1)
  have hkl : l ≠ k := by omega
  have a := hk (p k) (Or.inr (mem_range_self k))
  have b := hl' (p k) (Or.inr (mem_range_self k))
  rw [hxp k] at a
  rw [hxp0 l k hkl, zero_sub, norm_neg] at b
  have := norm_sub_le (1 - z (p k)) (-z (p k))
  have e : (1 - z (p k)) - -z (p k) = 1 := by ring
  rw [e, norm_one, norm_neg] at this
  linarith

/-! ## Spaces whose weakly compact sets are norm compact: `bm = m` -/

/-- Banach–Dieudonné: a `bm`-neighbourhood of `0` contains the polar of a compact set. -/
lemma banach_dieudonne (U : Set (StrongDual ℝ P)) (h0 : (0 : StrongDual ℝ P) ∈ U)
    (hU : ∀ n : ℕ, ∃ O : Set (WeakDual ℝ P), IsOpen O ∧
      ∀ f : StrongDual ℝ P, ‖f‖ ≤ n → (StrongDual.toWeakDual f ∈ O ↔ f ∈ U)) :
    ∃ K : Set P, IsCompact K ∧ ∀ f : StrongDual ℝ P, (∀ p ∈ K, ‖f p‖ ≤ 1) → f ∈ U := by
  classical
  let good : ℕ → Set P → Prop := fun n S =>
    ∀ f : StrongDual ℝ P, ‖f‖ ≤ n → (∀ p ∈ S, ‖f p‖ ≤ 1) → f ∈ U
  have step : ∀ n : ℕ, ∀ S : Set P, good n S →
      ∃ T : Finset P, (∀ p ∈ T, (n : ℝ) * ‖p‖ ≤ 1) ∧ good (n + 1) (S ∪ T) := by
    intro n S hS
    by_contra hcon
    obtain ⟨O, hO, hOU⟩ := hU (n + 1)
    let Z : Finset P → Set (WeakDual ℝ P) := fun T =>
      {g | ‖WeakDual.toStrongDual g‖ ≤ (n : ℝ) + 1} ∩ Oᶜ ∩
      {g | ∀ p ∈ S, ‖g p‖ ≤ 1} ∩ {g | ∀ p ∈ T, (n : ℝ) * ‖p‖ ≤ 1 → ‖g p‖ ≤ 1}
    have hclosed : ∀ p : P, IsClosed {g : WeakDual ℝ P | ‖g p‖ ≤ 1} := fun p =>
      isClosed_le (WeakDual.eval_continuous p).norm continuous_const
    have hZc : ∀ T, IsClosed (Z T) := by
      intro T
      refine ((IsClosed.inter ?_ hO.isClosed_compl).inter ?_).inter ?_
      · have := WeakDual.isClosed_closedBall (𝕜 := ℝ) (E := P) 0 ((n : ℝ) + 1)
        convert this using 1
        ext g; simp
      · have : {g : WeakDual ℝ P | ∀ p ∈ S, ‖g p‖ ≤ 1} = ⋂ p ∈ S, {g | ‖g p‖ ≤ 1} := by
          ext g; simp
        rw [this]; exact isClosed_biInter fun p _ => hclosed p
      · have : {g : WeakDual ℝ P | ∀ p ∈ T, (n : ℝ) * ‖p‖ ≤ 1 → ‖g p‖ ≤ 1}
            = ⋂ p ∈ T, ⋂ (_ : (n : ℝ) * ‖p‖ ≤ 1), {g | ‖g p‖ ≤ 1} := by
          ext g; simp
        rw [this]
        exact isClosed_biInter fun p _ => isClosed_iInter fun _ => hclosed p
    have hZcomp : ∀ T, IsCompact (Z T) := by
      intro T
      have hb := WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := P) 0 ((n : ℝ) + 1)
      refine hb.of_isClosed_subset (hZc T) fun g hg => ?_
      simpa using hg.1.1.1
    have hZne : ∀ T, (Z T).Nonempty := by
      intro T
      have h : ¬ good (n + 1) (S ∪ ↑(T.filter fun p => (n : ℝ) * ‖p‖ ≤ 1)) := fun hT =>
        hcon ⟨T.filter fun p => (n : ℝ) * ‖p‖ ≤ 1, fun p hp => (Finset.mem_filter.1 hp).2, hT⟩
      simp only [good, not_forall, exists_prop] at h
      obtain ⟨f, hf, hfS, hfU⟩ := h
      push_cast at hf
      refine ⟨StrongDual.toWeakDual f, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · simpa using hf
      · intro hh
        exact hfU ((hOU f (by push_cast; exact hf)).1 hh)
      · intro p hp
        exact hfS p (Or.inl hp)
      · intro p hp hpn
        exact hfS p (Or.inr (by simp [hp, hpn]))
    have hdir : Directed (· ⊇ ·) Z := by
      intro a b
      refine ⟨a ∪ b, fun g hg => ?_, fun g hg => ?_⟩
      · exact ⟨hg.1, fun p hp => hg.2 p (Finset.mem_union_left _ hp)⟩
      · exact ⟨hg.1, fun p hp => hg.2 p (Finset.mem_union_right _ hp)⟩
    obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      Z hdir hZne hZcomp hZc
    have hg' := mem_iInter.1 hg
    set f := WeakDual.toStrongDual g with hf
    have hfn1 : ‖f‖ ≤ (n : ℝ) + 1 := (hg' ∅).1.1.1
    have hfO : g ∉ O := (hg' ∅).1.1.2
    have hfS : ∀ p ∈ S, ‖f p‖ ≤ 1 := (hg' ∅).1.2
    have hsmall : ∀ p : P, (n : ℝ) * ‖p‖ ≤ 1 → ‖f p‖ ≤ 1 := fun p hp =>
      (hg' {p}).2 p (Finset.mem_singleton_self _) hp
    have hfn : ‖f‖ ≤ n := by
      refine f.opNorm_le_bound (Nat.cast_nonneg n) fun p => ?_
      rcases eq_or_ne p 0 with hp | hp
      · simp [hp]
      have hp' : 0 < ‖p‖ := norm_pos_iff.2 hp
      rcases eq_or_ne n 0 with hn | hn
      · subst hn
        by_contra hc
        simp only [Nat.cast_zero, zero_mul, not_le] at hc
        have := hsmall ((2 / ‖f p‖) • p) (by simp)
        rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hc.ne'] at this
        norm_num at this
      · have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
        set c : ℝ := 1 / (n * ‖p‖) with hc
        have hc0 : 0 < c := by positivity
        have hcp : (n : ℝ) * ‖c • p‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg hc0.le, hc]
          apply le_of_eq; field_simp
        have := hsmall _ hcp
        rw [map_smul, norm_smul, Real.norm_of_nonneg hc0.le, hc, one_div,
          inv_mul_le_iff₀ (by positivity)] at this
        linarith
    exact hfO ((hOU f (by push_cast; exact hfn1)).2 (hS f hfn hfS))
  -- iterate the step
  have good0 : good 0 ∅ := by
    intro f hf _
    have : f = 0 := by simpa using hf
    exact this ▸ h0
  let G : (n : ℕ) → {S : Set P // good n S} := fun n =>
    Nat.rec (motive := fun n => {S : Set P // good n S}) ⟨∅, good0⟩
      (fun n S => ⟨S.1 ∪ (step n S.1 S.2).choose, (step n S.1 S.2).choose_spec.2⟩) n
  let T : ℕ → Finset P := fun n => (step n (G n).1 (G n).2).choose
  have hT : ∀ n, ∀ p ∈ T n, (n : ℝ) * ‖p‖ ≤ 1 := fun n =>
    (step n (G n).1 (G n).2).choose_spec.1
  have hGsub : ∀ n, (G n).1 ⊆ ⋃ i, (T i : Set P) := by
    intro n
    induction n with
    | zero => exact empty_subset _
    | succ n ih => exact union_subset ih (subset_iUnion (fun i => (T i : Set P)) n)
  refine ⟨insert 0 (⋃ i, (T i : Set P)), ?_, fun f hf => ?_⟩
  · refine isCompact_of_finite_subcover fun W hW hcov => ?_
    obtain ⟨i0, hi0⟩ := mem_iUnion.1 (hcov (mem_insert 0 _))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hW i0) 0 hi0
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have hfin : (⋃ i ∈ Finset.range (N + 1), (T i : Set P)).Finite :=
      (Finset.range (N + 1)).finite_toSet.biUnion fun i _ => (T i).finite_toSet
    have : ∀ p ∈ ⋃ i ∈ Finset.range (N + 1), (T i : Set P), ∃ i, p ∈ W i := by
      intro p hp
      obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 hp
      exact mem_iUnion.1 (hcov (Or.inr (mem_iUnion.2 ⟨i, hi⟩)))
    haveI hne : Nonempty _ := ⟨i0⟩
    choose! idx hidx using this
    refine ⟨insert i0 (hfin.toFinset.image idx), fun p hp => ?_⟩
    have hsmall : p ∈ Metric.ball (0 : P) ε → p ∈ ⋃ i ∈ insert i0 (hfin.toFinset.image idx), W i :=
      fun h => mem_iUnion₂.2 ⟨i0, Finset.mem_insert_self _ _, hball h⟩
    rcases hp with rfl | hp
    · exact hsmall (Metric.mem_ball_self hε)
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    by_cases hiN : i < N + 1
    · have hpF : p ∈ ⋃ i ∈ Finset.range (N + 1), (T i : Set P) :=
        mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hiN, hi⟩
      exact mem_iUnion₂.2 ⟨idx p, Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 hpF)), hidx p hpF⟩
    · refine hsmall ?_
      rw [mem_ball_zero_iff]
      have h1 := hT i p hi
      have h2 : 1 / ε < (i : ℝ) := hN.trans (by exact_mod_cast (by omega : N < i))
      rw [div_lt_iff₀ hε] at h2
      by_contra h3
      push Not at h3
      have : (i : ℝ) * ε ≤ i * ‖p‖ := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg i)
      linarith
  · obtain ⟨n, hn⟩ := exists_nat_ge ‖f‖
    exact (G n).2 f hn fun p hp => hf p (Or.inr (hGsub n hp))

/-- If all weakly compact subsets of `P` are norm compact (Schur spaces such as `ℓ¹`), then the
bounded Mackey topology is the Mackey topology. -/
theorem bm_eq_m_of_schur (hS : ∀ K ∈ WC P, IsCompact K) : bmTop P = mTop P := by
  apply le_antisymm
  · refine TopologicalSpace.le_def.2 fun U hU => ?_
    rw [isOpen_bm]
    exact fun n => ⟨U, hU, fun _ _ => Iff.rfl⟩
  refine TopologicalSpace.le_def.2 fun U hU => ?_
  rw [isOpen_bm] at hU
  letI := mTop P
  haveI := m_group (P := P)
  refine isOpen_iff_mem_nhds.2 fun f0 hf0 => ?_
  set V : Set (StrongDual ℝ P) := {f | f + f0 ∈ U} with hV
  have hBD := banach_dieudonne V (by simpa [hV] using hf0) (fun n => by
    refine ⟨⋃₀ {W : Set (WeakDual ℝ P) | IsOpen W ∧
      ∀ f : StrongDual ℝ P, ‖f‖ ≤ n → StrongDual.toWeakDual f ∈ W → f ∈ V},
      isOpen_sUnion fun W hW => hW.1, fun f hf => ⟨?_, fun hfV => ?_⟩⟩
    · rintro ⟨W, hW, hfW⟩
      exact hW.2 f hf hfW
    obtain ⟨m, hm⟩ := exists_nat_ge ((n : ℝ) + ‖f0‖)
    obtain ⟨O, hO, hOU⟩ := hU m
    have hbound : ∀ g : StrongDual ℝ P, ‖g‖ ≤ n → ‖g + f0‖ ≤ m := fun g hg =>
      (norm_add_le _ _).trans ((add_le_add hg le_rfl).trans hm)
    have hfO : f + f0 ∈ O := (hOU _ (hbound f hf)).2 hfV
    obtain ⟨⟨K, ε⟩, ⟨hK, hε⟩, hsub⟩ := (nhds_m (f + f0)).mem_iff.1 (hO.mem_nhds hfO)
    have hKc := hS K hK
    set R : ℝ := 2 * n + 1 with hR
    have hR0 : 0 < R := by positivity
    obtain ⟨F, hFK, hF, hcov⟩ := hKc.finite_cover_balls (e := ε / (2 * R)) (by positivity)
    let W : Set (WeakDual ℝ P) := ⋂ q ∈ F, {g | ‖g q - f q‖ < ε / 2}
    have hW : IsOpen W := hF.isOpen_biInter fun q _ =>
      isOpen_lt ((WeakDual.eval_continuous q).sub continuous_const).norm continuous_const
    refine ⟨W, ⟨hW, fun g hg hgW => ?_⟩, mem_iInter₂.2 fun q _ => ?_⟩
    swap
    · show ‖f q - f q‖ < ε / 2
      rw [sub_self, norm_zero]; positivity
    refine (hOU _ (hbound g hg)).1 (hsub fun p hp => ?_)
    obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (hcov hp)
    rw [Metric.mem_ball, dist_eq_norm] at hpq
    have h1 : ‖g q - f q‖ < ε / 2 := mem_iInter₂.1 hgW q hq
    have h2 : ‖(g - f) (p - q)‖ ≤ ε / 2 := by
      have hgf : ‖g - f‖ ≤ R := (norm_sub_le _ _).trans (by rw [hR]; linarith)
      calc ‖(g - f) (p - q)‖ ≤ ‖g - f‖ * ‖p - q‖ := (g - f).le_opNorm _
        _ ≤ R * (ε / (2 * R)) := mul_le_mul hgf hpq.le (norm_nonneg _) hR0.le
        _ = ε / 2 := by field_simp
    have e : (g + f0) p - (f + f0) p = (g - f) (p - q) + (g q - f q) := by
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, map_sub]
      ring
    show ‖(g + f0) p - (f + f0) p‖ < ε
    rw [e]
    exact lt_of_le_of_lt (norm_add_le _ _) (by linarith))
  obtain ⟨K, hK, hKV⟩ := hBD
  have hKw : K ∈ WC P := by
    have : Continuous (toWeakSpace ℝ P) := (toWeakSpaceCLM ℝ P).continuous
    exact hK.image this
  refine (nhds_m f0).mem_iff.2 ⟨(K, 1), ⟨hKw, one_pos⟩, fun f hf => ?_⟩
  have : f - f0 ∈ V := hKV _ fun p hp => (hf p hp).le
  simpa [hV] using this

/-! ## Sequential compactness of weakly compact sets -/

lemma weak_tendsto_apply {ι : Type*} {l : Filter ι} {q : ι → P} {p : P}
    (h : Tendsto (fun n => toWeakSpace ℝ P (q n)) l (𝓝 (toWeakSpace ℝ P p)))
    (f : StrongDual ℝ P) : Tendsto (fun n => f (q n)) l (𝓝 (f p)) := by
  have hc : Continuous fun w : WeakSpace ℝ P => f ((toWeakSpace ℝ P).symm w) :=
    WeakBilin.eval_continuous (topDualPairing ℝ P).flip f
  have := (hc.tendsto (toWeakSpace ℝ P p)).comp h
  simpa [Function.comp_def] using this

/-- If countably many functionals separate the points, a sequence in a weakly compact set has a
weakly convergent subsequence. -/
lemma weak_seq_compact (g : ℕ → StrongDual ℝ P) (hg : ∀ p q : P, (∀ i, g i p = g i q) → p = q)
    {K : Set P} (hK : K ∈ WC P) (q : ℕ → P) (hq : ∀ n, q n ∈ K) :
    ∃ p ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => toWeakSpace ℝ P (q (φ n))) atTop (𝓝 (toWeakSpace ℝ P p)) := by
  let K' := toWeakSpace ℝ P '' K
  haveI : CompactSpace K' := isCompact_iff_compactSpace.1 hK
  let Φ : K' → (ℕ → ℝ) := fun w i => g i ((toWeakSpace ℝ P).symm w.1)
  have hΦc : Continuous Φ := continuous_pi fun i =>
    (WeakBilin.eval_continuous (topDualPairing ℝ P).flip (g i)).comp continuous_subtype_val
  have hΦi : Function.Injective Φ := by
    intro a b h
    have := hg _ _ (fun i => congrFun h i)
    exact Subtype.ext ((toWeakSpace ℝ P).symm.injective this)
  haveI : TopologicalSpace.MetrizableSpace K' :=
    (hΦc.isClosedEmbedding hΦi).isEmbedding.metrizableSpace
  letI := TopologicalSpace.metrizableSpaceMetric K'
  let w : ℕ → K' := fun n => ⟨toWeakSpace ℝ P (q n), mem_image_of_mem _ (hq n)⟩
  obtain ⟨a, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq w
  obtain ⟨p, hp, hpa⟩ := a.2
  refine ⟨p, hp, φ, hφ, ?_⟩
  have := (continuous_subtype_val.tendsto a).comp hlim
  rw [hpa]
  exact this

/-! ## `ℓ¹`: the general part of the conjecture is false -/

abbrev ell1 := lp (fun _ : ℕ => ℝ) 1

lemma ell1_summable (p : ell1) : Summable fun i => ‖p i‖ := by
  have := (lp.memℓp p).summable (p := 1) (by simp)
  simpa using this

lemma ell1_norm (p : ell1) : ‖p‖ = ∑' i, ‖p i‖ := by
  have := lp.norm_eq_tsum_rpow (p := 1) (by simp) p
  simpa using this

lemma sig_le (σ : ℕ → Icc (-1 : ℝ) 1) (p : ell1) (i : ℕ) : ‖(σ i : ℝ) * p i‖ ≤ ‖p i‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 (σ i).2)

lemma sig_summable (σ : ℕ → Icc (-1 : ℝ) 1) (p : ell1) : Summable fun i => (σ i : ℝ) * p i :=
  Summable.of_norm_bounded (ell1_summable p) (sig_le σ p)

/-- The functional on `ℓ¹` given by a bounded sequence. -/
noncomputable def sig (σ : ℕ → Icc (-1 : ℝ) 1) : StrongDual ℝ ell1 :=
  LinearMap.mkContinuous
    { toFun := fun p => ∑' i, (σ i : ℝ) * p i
      map_add' := fun p q => by
        rw [← (sig_summable σ p).tsum_add (sig_summable σ q)]
        exact tsum_congr fun i => by rw [lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c p => by
        rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
        exact tsum_congr fun i => by
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring }
    1 (fun p => by
      rw [one_mul, ell1_norm]
      exact tsum_of_norm_bounded (ell1_summable p).hasSum (sig_le σ p))

lemma ell1_schur_seq (q : ℕ → ell1) (hq : ∀ f : StrongDual ℝ ell1,
    Tendsto (fun n => f (q n)) atTop (𝓝 0)) : Tendsto (fun n => ‖q n‖) atTop (𝓝 0) := by
  have hcoord : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 0) := fun i =>
    hq (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 i)
  rw [Metric.tendsto_atTop]
  intro ε hε
  haveI : Nonempty (Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  have hcont : ∀ n, Continuous fun σ : ℕ → Icc (-1 : ℝ) 1 => sig σ (q n) := by
    intro n
    show Continuous fun σ : ℕ → Icc (-1 : ℝ) 1 => ∑' i, (σ i : ℝ) * q n i
    exact continuous_tsum (fun i => (continuous_subtype_val.comp (continuous_apply i)).mul
      continuous_const) (ell1_summable (q n)) (fun i σ => sig_le σ (q n) i)
  let F : ℕ → Set (ℕ → Icc (-1 : ℝ) 1) := fun N => ⋂ n ≥ N, {σ | ‖sig σ (q n)‖ ≤ ε / 2}
  have hF : ∀ N, IsClosed (F N) := fun N =>
    isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_le (hcont n).norm continuous_const
  have hcov : ⋃ N, F N = univ := by
    refine eq_univ_of_forall fun σ => ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hq (sig σ)) (ε / 2) (by positivity)
    refine mem_iUnion.2 ⟨N, mem_iInter₂.2 fun n hn => ?_⟩
    have := hN n hn
    rw [dist_zero_right] at this
    exact this.le
  obtain ⟨N, σ0, hσ0⟩ := nonempty_interior_of_iUnion_of_closed hF hcov
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 isOpen_interior σ0 hσ0
  have hhead : Tendsto (fun n => ∑ i ∈ I, ‖q n i‖) atTop (𝓝 0) := by
    have := tendsto_finsetSum I fun i _ => (hcoord i).norm
    simpa using this
  obtain ⟨N', hN'⟩ := Metric.tendsto_atTop.1 hhead (ε / 8) (by positivity)
  refine ⟨max N N', fun n hn => ?_⟩
  have hsgn : ∀ a : ℝ, ∃ s : Icc (-1 : ℝ) 1, (s : ℝ) * a = ‖a‖ := by
    intro a
    rcases le_total 0 a with h | h
    · exact ⟨⟨1, by norm_num⟩, by simp [abs_of_nonneg h]⟩
    · exact ⟨⟨-1, by norm_num⟩, by simp [abs_of_nonpos h]⟩
  choose s hs using hsgn
  let σ : ℕ → Icc (-1 : ℝ) 1 := fun i => if i ∈ I then σ0 i else s (q n i)
  have hσ : σ ∈ F N := by
    refine interior_subset (hsub fun i hi => ?_)
    have : σ i = σ0 i := if_pos hi
    rw [this]; exact (hu i hi).2
  have h1 : ‖sig σ (q n)‖ ≤ ε / 2 := mem_iInter₂.1 hσ n (le_trans (le_max_left _ _) hn)
  have h2 : ‖q n‖ - sig σ (q n) ≤ 2 * ∑ i ∈ I, ‖q n i‖ := by
    have e : ‖q n‖ - sig σ (q n) = ∑' i, (‖q n i‖ - (σ i : ℝ) * q n i) := by
      rw [ell1_norm]
      exact ((ell1_summable (q n)).tsum_sub (sig_summable σ (q n))).symm
    rw [e, tsum_eq_sum (s := I), Finset.mul_sum]
    · refine Finset.sum_le_sum fun i _ => ?_
      have := sig_le σ (q n) i
      have := neg_abs_le ((σ i : ℝ) * q n i)
      rw [← Real.norm_eq_abs] at this
      linarith
    · intro i hi
      have : σ i = s (q n i) := if_neg hi
      rw [this, hs, sub_self]
  have h3 := hN' n (le_trans (le_max_right _ _) hn)
  rw [dist_zero_right, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h3
  have h4 := (le_abs_self (sig σ (q n))).trans (Real.norm_eq_abs _ ▸ h1)
  rw [dist_zero_right, norm_norm]
  linarith

/-- Schur's theorem in the form needed: weakly compact subsets of `ℓ¹` are norm compact. -/
theorem ell1_schur : ∀ K ∈ WC ell1, IsCompact K := by
  intro K hK
  refine IsSeqCompact.isCompact fun q hq => ?_
  have hsep : ∀ p r : ell1, (∀ i, lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 i p
      = lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 i r) → p = r := fun p r h => lp.ext (funext h)
  obtain ⟨p, hp, φ, hφ, hw⟩ := weak_seq_compact _ hsep hK q hq
  refine ⟨p, hp, φ, hφ, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine ell1_schur_seq _ fun f => ?_
  have := (weak_tendsto_apply hw f).sub_const (f p)
  simpa [map_sub] using this

/-- **The general part of Conjecture 2.3 is false**: for `P = ℓ¹`, `bm = m`. -/
theorem ell1_bm_eq_m : bmTop ell1 = mTop ell1 := bm_eq_m_of_schur ell1_schur

/-- `ℓ¹` is not reflexive: its closed unit ball is not weakly compact. -/
theorem ell1_not_reflexive : Metric.closedBall (0 : ell1) 1 ∉ WC ell1 := by
  intro h
  have hc := ell1_schur _ h
  let e : ℕ → ell1 := fun n => lp.single 1 n (1 : ℝ)
  have he : ∀ n, e n ∈ Metric.closedBall (0 : ell1) 1 := fun n => by
    rw [mem_closedBall_zero_iff]
    simp [e, lp.norm_single]
  obtain ⟨a, -, φ, hφ, hlim⟩ := hc.tendsto_subseq he
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq 1 one_pos
  have h1 := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne : φ N ≠ φ (N + 1) := (hφ (Nat.lt_succ_self N)).ne
  have h2 := lp.norm_apply_le_norm (p := 1) one_ne_zero (e (φ N) - e (φ (N + 1))) (φ N)
  rw [lp.coeFn_sub, Pi.sub_apply] at h2
  simp only [e, lp.single_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, sub_zero,
    norm_one] at h2
  rw [Function.comp_apply, Function.comp_apply, dist_eq_norm] at h1
  exact absurd h1 (not_lt.2 h2)

/-! ## `L¹[0,1]`: the main part of the conjecture is true -/

noncomputable def μ01 : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

instance : IsProbabilityMeasure μ01 := ⟨by simp [μ01]⟩

noncomputable abbrev L1 := Lp ℝ 1 μ01

/-- The functional `f ↦ ∫ h f` for bounded measurable `h`, `|h| ≤ 1`. -/
noncomputable def pairing (h : ℝ → ℝ) (hm : AEStronglyMeasurable h μ01)
    (hb : ∀ᵐ t ∂μ01, ‖h t‖ ≤ 1) : StrongDual ℝ L1 :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ t, h t * f t ∂μ01
      map_add' := fun f g => by
        rw [← integral_add ((L1.integrable_coeFn f).bdd_mul hm hb)
          ((L1.integrable_coeFn g).bdd_mul hm hb)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with t ht
        rw [ht, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with t ht
        rw [ht, Pi.smul_apply, smul_eq_mul]; ring }
    1 (fun f => by
      rw [one_mul, L1.norm_eq_integral_norm]
      refine norm_integral_le_of_norm_le (L1.integrable_coeFn f).norm ?_
      filter_upwards [hb] with t ht
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) ht)

lemma pairing_apply (h : ℝ → ℝ) (hm hb) (f : L1) :
    pairing h hm hb f = ∫ t, h t * f t ∂μ01 := rfl

lemma pairing_norm_le (h : ℝ → ℝ) (hm hb) : ‖pairing h hm hb‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-! ### The Rademacher-type family `cos (2πkt)` -/

noncomputable def cs (k : ℕ) (t : ℝ) : ℝ := Real.cos (2 * Real.pi * (k + 1) * t)

lemma cs_cont (k : ℕ) : Continuous (cs k) := by
  unfold cs; fun_prop

lemma cs_bdd (k : ℕ) : ∀ᵐ t ∂μ01, ‖cs k t‖ ≤ 1 :=
  Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _

lemma cs_mem (k : ℕ) (p : ℝ≥0∞) : MemLp (cs k) p μ01 :=
  MemLp.of_bound (cs_cont k).aestronglyMeasurable 1 (cs_bdd k)

lemma int_cos (n : ℤ) (hn : n ≠ 0) : ∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * n * t) = 0 := by
  have hc : (2 * Real.pi * n : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by exact_mod_cast hn)
  rw [intervalIntegral.integral_comp_mul_left (f := Real.cos) hc, integral_cos]
  have : Real.sin (2 * Real.pi * n) = 0 := by
    have := Real.sin_int_mul_pi (2 * n)
    push_cast at this
    rw [← this]; ring_nf
  simp [this]

lemma cs_orth (k n : ℕ) : ∫ t, cs k t * cs n t ∂μ01 = if k = n then 1 / 2 else 0 := by
  have e : ∀ t, cs k t * cs n t = (Real.cos (2 * Real.pi * ((k : ℤ) - n : ℤ) * t)
      + Real.cos (2 * Real.pi * ((k : ℤ) + n + 2 : ℤ) * t)) / 2 := by
    intro t
    have h1 := Real.cos_add (2 * Real.pi * (k + 1) * t) (2 * Real.pi * (n + 1) * t)
    have h2 := Real.cos_sub (2 * Real.pi * (k + 1) * t) (2 * Real.pi * (n + 1) * t)
    have a : 2 * Real.pi * ((k : ℤ) - n : ℤ) * t
        = 2 * Real.pi * (k + 1) * t - 2 * Real.pi * (n + 1) * t := by push_cast; ring
    have b : 2 * Real.pi * ((k : ℤ) + n + 2 : ℤ) * t
        = 2 * Real.pi * (k + 1) * t + 2 * Real.pi * (n + 1) * t := by push_cast; ring
    rw [a, b, h1, h2]; unfold cs; ring
  unfold μ01
  rw [← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), int_cos ((k : ℤ) + n + 2) (by omega)]
  split_ifs with h
  · subst h; simp
  · rw [int_cos _ (by omega)]; simp

noncomputable def xs (k : ℕ) : StrongDual ℝ L1 :=
  pairing (cs k) (cs_cont k).aestronglyMeasurable (cs_bdd k)

noncomputable def ps (k : ℕ) : L1 := (2 : ℝ) • (cs_mem k 1).toLp (cs k)

lemma xs_ps (k n : ℕ) : xs k (ps n) = if k = n then 1 else 0 := by
  have : xs k ((cs_mem n 1).toLp (cs n)) = ∫ t, cs k t * cs n t ∂μ01 := by
    refine integral_congr_ae ?_
    filter_upwards [(cs_mem n 1).coeFn_toLp] with t ht
    rw [ht]
  rw [ps, map_smul, this, cs_orth]
  split_ifs <;> norm_num

/-- The inclusion `L² → L¹`. -/
noncomputable def incl : Lp ℝ 2 μ01 →L[ℝ] L1 :=
  LinearMap.mkContinuous
    { toFun := fun f => ((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp f
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Lp.coeFn_add f g)
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Lp.coeFn_smul c f) }
    1 (fun f => by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)))

lemma ps_weak_null : Tendsto (fun n => toWeakSpace ℝ L1 (ps n)) atTop (𝓝 0) := by
  have key : ∀ f : StrongDual ℝ L1, Tendsto (fun n => f (ps n)) atTop (𝓝 0) := by
    intro f
    let e : ℕ → Lp ℝ 2 μ01 := fun n => Real.sqrt 2 • (cs_mem n 2).toLp (cs n)
    have hinner : ∀ k n, inner ℝ ((cs_mem k 2).toLp (cs k)) ((cs_mem n 2).toLp (cs n))
        = ∫ t, cs k t * cs n t ∂μ01 := by
      intro k n
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(cs_mem k 2).coeFn_toLp, (cs_mem n 2).coeFn_toLp] with t h1 h2
      rw [h1, h2]
      simp [mul_comm]
    have he : Orthonormal ℝ e := by
      rw [orthonormal_iff_ite]
      intro k n
      simp only [e, inner_smul_left, inner_smul_right, hinner, cs_orth, conj_trivial]
      split_ifs
      · rw [← mul_assoc, Real.mul_self_sqrt zero_le_two]; norm_num
      · simp
    let v := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ01)).symm (f.comp incl)
    have hv : ∀ n, inner ℝ v (e n) = f (incl (e n)) := fun n =>
      InnerProductSpace.toDual_symm_apply
    have h1 := (he.inner_products_summable v).tendsto_atTop_zero
    have h2 : Tendsto (fun n => ‖inner ℝ (e n) v‖) atTop (𝓝 0) := by
      have := h1.sqrt
      simpa [Real.sqrt_sq_eq_abs] using this
    have h3 : Tendsto (fun n => f (incl (e n))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine h2.congr fun n => ?_
      rw [← hv, real_inner_comm]
    have h4 : ∀ n, incl (e n) = Real.sqrt 2 • (cs_mem n 1).toLp (cs n) := by
      intro n
      simp only [e, map_smul]
      congr 1
      exact MemLp.toLp_congr
        ((Lp.memLp ((cs_mem n 2).toLp (cs n))).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
        (cs_mem n 1) (cs_mem n 2).coeFn_toLp
    have h5 := h3.const_mul (2 / Real.sqrt 2)
    rw [mul_zero] at h5
    refine h5.congr fun n => ?_
    have : Real.sqrt 2 ≠ 0 := by positivity
    rw [h4, ps, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      div_mul_cancel₀ _ this]
  exact (WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℝ L1).flip
    (fun a b h => (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2
      fun g => LinearMap.congr_fun h g)).2 fun g => by
      show Tendsto (fun i => g (ps i)) atTop (𝓝 (g 0))
      rw [map_zero]
      exact key g

/-! ### Indicators of shrinking intervals -/

noncomputable def A (j : ℕ) : Set ℝ := Ioc (0 : ℝ) (1 / (j + 1))

lemma mA (j : ℕ) : MeasurableSet (A j) := measurableSet_Ioc

lemma μA (j : ℕ) : μ01.real (A j) = 1 / (j + 1) := by
  have h1 : (1 : ℝ) / (j + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; simp
  have hs : A j ⊆ Ioc 0 1 := Ioc_subset_Ioc_right h1
  rw [μ01, measureReal_restrict_apply (mA j), inter_eq_self_of_subset_left hs, A,
    Real.volume_real_Ioc_of_le (by positivity), sub_zero]

noncomputable def ys (j : ℕ) : StrongDual ℝ L1 :=
  pairing ((A j).indicator 1) (aestronglyMeasurable_one.indicator (mA j))
    (Eventually.of_forall fun t => by
      refine (norm_indicator_le_norm_self _ _).trans ?_
      simp)

lemma ys_apply (j : ℕ) (f : L1) : ys j f = ∫ t in A j, f t ∂μ01 := by
  rw [ys, pairing_apply, ← integral_indicator (mA j)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases h : t ∈ A j <;> simp [h]

lemma ys_norm (j : ℕ) : ‖ys j‖ = 1 := by
  refine le_antisymm (pairing_norm_le _ _ _) ?_
  set c : ℝ := j + 1 with hc
  have hc0 : 0 < c := by positivity
  let f : L1 := indicatorConstLp 1 (mA j) (measure_ne_top μ01 _) c
  have hf : ‖f‖ = 1 := by
    rw [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top, μA, Real.norm_of_nonneg hc0.le]
    simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
    rw [← hc]; field_simp
  have hyf : ys j f = 1 := by
    rw [ys_apply, setIntegral_congr_ae (mA j)
      (g := fun _ => c) (indicatorConstLp_coeFn.mono fun t ht hA => by
        rw [ht, indicator_of_mem hA]),
      setIntegral_const, μA, smul_eq_mul, ← hc]
    field_simp
  have := (ys j).le_opNorm f
  rw [hyf, hf, mul_one, norm_one] at this
  exact this

lemma ys_fixed (f : L1) : Tendsto (fun j => ys j f) atTop (𝓝 0) := by
  have h : Tendsto (fun j => μ01 (A j)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => μ01.real (A j)) atTop (𝓝 0) := by
      simp_rw [μA]; exact tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := ENNReal.tendsto_ofReal h1
    rw [ENNReal.ofReal_zero] at h2
    exact h2.congr fun j => ofReal_measureReal (measure_ne_top _ _)
  simp_rw [ys_apply]
  exact (L1.integrable_coeFn f).tendsto_setIntegral_nhds_zero h

/-! ### Vitali–Hahn–Saks: a weakly null sequence in `L¹` is uniformly absolutely continuous -/

def Ind : Set L1 := {h | ∀ᵐ t ∂μ01, h t ∈ ({0, 1} : Set ℝ)}

lemma Ind_closed : IsClosed Ind := by
  refine isSeqClosed_iff_isClosed.1 fun h a hh hlim => ?_
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have : ∀ᵐ t ∂μ01, ∀ n, h n t ∈ ({0, 1} : Set ℝ) := ae_all_iff.2 hh
  filter_upwards [this, hae] with t h1 h2
  have hcl : IsClosed ({0, 1} : Set ℝ) := (Set.toFinite _).isClosed
  exact hcl.mem_of_tendsto h2 (Eventually.of_forall fun n => h1 (ns n))

lemma Ind_bdd (h : L1) (hh : h ∈ Ind) : ∀ᵐ t ∂μ01, ‖h t‖ ≤ 1 := by
  filter_upwards [hh] with t ht
  rcases ht with ht | ht
  · simp [ht]
  · rw [mem_singleton_iff] at ht; simp [ht]

noncomputable def φh (h : Ind) : StrongDual ℝ L1 :=
  pairing h.1 (Lp.aestronglyMeasurable _) (Ind_bdd _ h.2)

lemma φh_cont (g : L1) : Continuous fun h : Ind => φh h g := by
  refine continuous_iff_seqContinuous.2 fun h a hlim => ?_
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have h1 : Tendsto (fun n => (h (ns n)).1) atTop (𝓝 a.1) :=
    (continuous_subtype_val.tendsto a).comp (hlim.comp hns)
  obtain ⟨ms, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  refine tendsto_integral_of_dominated_convergence (fun t => ‖g t‖)
    (fun n => (Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _))
    (L1.integrable_coeFn g).norm (fun n => ?_) ?_
  · filter_upwards [Ind_bdd _ (h (ns (ms n))).2] with t ht
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ht
  · filter_upwards [hae] with t ht
    exact ht.mul_const _

lemma vhs (g : ℕ → L1) (hg : ∀ f : StrongDual ℝ L1, Tendsto (fun n => f (g n)) atTop (𝓝 0))
    (η : ℝ) (hη : 0 < η) : ∃ N : ℕ, ∃ δ > 0, ∀ E : Set ℝ, MeasurableSet E → μ01.real E < δ →
      ∀ n ≥ N, ‖∫ t in E, g n t ∂μ01‖ ≤ 2 * η := by
  haveI : CompleteSpace Ind := Ind_closed.completeSpace_coe
  have h01 : (0 : L1) ∈ Ind := by
    filter_upwards [Lp.coeFn_zero ℝ 1 μ01] with t ht
    rw [ht]; simp
  haveI : Nonempty Ind := ⟨⟨0, h01⟩⟩
  let F : ℕ → Set Ind := fun N => ⋂ n ≥ N, {h | ‖φh h (g n)‖ ≤ η}
  have hF : ∀ N, IsClosed (F N) := fun N =>
    isClosed_iInter fun n => isClosed_iInter fun _ =>
      isClosed_le (φh_cont (g n)).norm continuous_const
  have hcov : ⋃ N, F N = univ := by
    refine eq_univ_of_forall fun h => ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hg (φh h)) η hη
    refine mem_iUnion.2 ⟨N, mem_iInter₂.2 fun n hn => ?_⟩
    have := hN n hn
    rw [dist_zero_right] at this
    exact this.le
  obtain ⟨N, h0, hh0⟩ := nonempty_interior_of_iUnion_of_closed hF hcov
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior h0 hh0
  refine ⟨N, δ, hδ, fun E hE hμ n hn => ?_⟩
  set a : ℝ → ℝ := fun t => h0.1 t with ha
  have hai : Integrable a μ01 := L1.integrable_coeFn h0.1
  set a1 : ℝ → ℝ := E.indicator 1 + Eᶜ.indicator a with ha1
  set a2 : ℝ → ℝ := Eᶜ.indicator a with ha2
  have i2 : Integrable a2 μ01 := hai.indicator hE.compl
  have i1 : Integrable a1 μ01 := ((integrable_const (1 : ℝ)).indicator hE).add i2
  -- both functions are indicators close to `h0`
  have mk : ∀ b : ℝ → ℝ, ∀ ib : Integrable b μ01, (∀ᵐ t ∂μ01, b t ∈ ({0, 1} : Set ℝ)) →
      (∀ᵐ t ∂μ01, ‖b t - a t‖ ≤ E.indicator 1 t) →
      ∃ h : Ind, h ∈ F N ∧ ∀ f : L1, φh h f = ∫ t, b t * f t ∂μ01 := by
    intro b ib hb01 hba
    have ib' := memLp_one_iff_integrable.2 ib
    have hmem : ib'.toLp b ∈ Ind := by
      filter_upwards [ib'.coeFn_toLp, hb01] with t h1 h2
      rw [h1]; exact h2
    refine ⟨⟨_, hmem⟩, interior_subset (hball ?_), fun f => ?_⟩
    · rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, L1.norm_eq_integral_norm]
      refine lt_of_le_of_lt ?_ hμ
      rw [← integral_indicator_one hE]
      refine integral_mono_ae (L1.integrable_coeFn _).norm
        ((integrable_const (1 : ℝ)).indicator hE) ?_
      filter_upwards [Lp.coeFn_sub (ib'.toLp b) h0.1, ib'.coeFn_toLp, hba] with t h1 h2 h3
      rw [h1, Pi.sub_apply, h2]; exact h3
    · refine integral_congr_ae ?_
      filter_upwards [ib'.coeFn_toLp] with t ht
      rw [ht]
  have h01a : ∀ᵐ t ∂μ01, a t ∈ ({0, 1} : Set ℝ) := h0.2
  obtain ⟨b1, hb1, e1⟩ := mk a1 i1 (by
      filter_upwards [h01a] with t ht
      by_cases htE : t ∈ E
      · simp [ha1, ha2, htE]
      · simpa [ha1, ha2, htE] using ht) (by
      filter_upwards [h01a] with t ht
      by_cases htE : t ∈ E
      · have : ‖1 - a t‖ ≤ 1 := by
          rcases ht with ht | ht
          · simp [ht]
          · rw [mem_singleton_iff] at ht; simp [ht]
        simpa [ha1, ha2, htE] using this
      · simp [ha1, ha2, htE])
  obtain ⟨b2, hb2, e2⟩ := mk a2 i2 (by
      filter_upwards [h01a] with t ht
      by_cases htE : t ∈ E
      · simp [ha2, htE]
      · simpa [ha2, htE] using ht) (by
      filter_upwards [h01a] with t ht
      by_cases htE : t ∈ E
      · have : ‖a t‖ ≤ 1 := by
          rcases ht with ht | ht
          · simp [ht]
          · rw [mem_singleton_iff] at ht; simp [ht]
        simpa [ha2, htE] using this
      · simp [ha2, htE])
  have m1 : AEStronglyMeasurable a1 μ01 := i1.aestronglyMeasurable
  have hg' := L1.integrable_coeFn (g n)
  have j1 : Integrable (fun t => a1 t * g n t) μ01 := by
    refine hg'.bdd_mul (c := 2) m1 ?_
    filter_upwards [h01a] with t ht
    have : ‖a t‖ ≤ 1 := by
      rcases ht with ht | ht
      · simp [ht]
      · rw [mem_singleton_iff] at ht; simp [ht]
    by_cases htE : t ∈ E <;> simp [ha1, ha2, htE]
    exact this.trans one_le_two
  have j2 : Integrable (fun t => a2 t * g n t) μ01 := by
    refine hg'.bdd_mul (c := 1) i2.aestronglyMeasurable ?_
    filter_upwards [h01a] with t ht
    have : ‖a t‖ ≤ 1 := by
      rcases ht with ht | ht
      · simp [ht]
      · rw [mem_singleton_iff] at ht; simp [ht]
    by_cases htE : t ∈ E <;> simp [ha2, htE]
    exact this
  have key : ∫ t in E, g n t ∂μ01 = φh b1 (g n) - φh b2 (g n) := by
    rw [e1, e2, ← integral_sub j1 j2, ← integral_indicator hE]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases htE : t ∈ E <;> simp [ha1, ha2, htE]
  rw [key]
  have k1 : ‖φh b1 (g n)‖ ≤ η := mem_iInter₂.1 hb1 n hn
  have k2 : ‖φh b2 (g n)‖ ≤ η := mem_iInter₂.1 hb2 n hn
  exact (norm_sub_le _ _).trans (by linarith)

lemma ys_mackey_null : Tendsto ys atTop (@nhds _ (mTop L1) 0) := by
  letI := mTop L1
  refine (nhds_m_zero (P := L1)).tendsto_right_iff.2 ?_
  rintro ⟨K, ε⟩ ⟨hK, hε⟩
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨j, hj, hbad⟩ := extraction_of_frequently_atTop hcon
  simp only [mem_setOf_eq, not_forall, not_lt, exists_prop] at hbad
  choose q hqK hq using hbad
  haveI : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq L1
  have hsep : ∃ g : ℕ → StrongDual ℝ L1, ∀ p r : L1, (∀ i, g i p = g i r) → p = r := by
    have := fun i => exists_dual_vector'' ℝ (u i)
    choose g hg1 hg2 using this
    refine ⟨g, fun p r h => ?_⟩
    by_contra hpr
    have hpos : 0 < ‖p - r‖ := norm_pos_iff.2 (sub_ne_zero.2 hpr)
    obtain ⟨i, hi⟩ := hu.exists_dist_lt (p - r) (by positivity : 0 < ‖p - r‖ / 3)
    rw [dist_eq_norm] at hi
    have h0 : g i (p - r) = 0 := by rw [map_sub, h i, sub_self]
    have h1 : ‖u i‖ ≤ ‖p - r - u i‖ := by
      have e : g i (p - r - u i) = -‖u i‖ := by
        rw [map_sub, h0, hg2]; simp
      have := (g i).le_opNorm (p - r - u i)
      rw [e, norm_neg, norm_norm] at this
      exact this.trans (mul_le_of_le_one_left (norm_nonneg _) (hg1 i))
    have h2 := norm_le_norm_add_norm_sub' (p - r) (u i)
    linarith
  obtain ⟨g, hg⟩ := hsep
  obtain ⟨p, -, φ, hφ, hw⟩ := weak_seq_compact g hg hK q hqK
  have hnull : ∀ f : StrongDual ℝ L1, Tendsto (fun n => f (q (φ n) - p)) atTop (𝓝 0) := by
    intro f
    have := (weak_tendsto_apply hw f).sub_const (f p)
    simpa [map_sub] using this
  obtain ⟨N, δ, hδ, h⟩ := vhs (fun n => q (φ n) - p) hnull (ε / 8) (by positivity)
  have hjφ : Tendsto (fun n => j (φ n)) atTop atTop := (hj.comp hφ).tendsto_atTop
  have h1 : ∀ᶠ n in atTop, μ01.real (A (j (φ n))) < δ := by
    have : Tendsto (fun n => μ01.real (A (j (φ n)))) atTop (𝓝 0) := by
      simp_rw [μA]
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hjφ
    exact this.eventually_lt_const hδ
  have h2 : ∀ᶠ n in atTop, ‖ys (j (φ n)) p‖ < ε / 4 := by
    have := ((ys_fixed p).comp hjφ).norm
    rw [norm_zero] at this
    exact this.eventually_lt_const (by positivity)
  obtain ⟨n, hn1, hn2, hn3⟩ := (h1.and (h2.and (eventually_ge_atTop N))).exists
  have h3 := h _ (mA _) hn1 n hn3
  rw [← ys_apply, map_sub] at h3
  have h4 := hq (φ n)
  have h5 := norm_le_norm_add_norm_sub' (ys (j (φ n)) (q (φ n))) (ys (j (φ n)) p)
  linarith

/-- **The main part of Conjecture 2.3 is true**: on the dual of `L¹[0,1]` the bounded Mackey
topology is not a vector topology (addition is not continuous). -/
theorem L1_not_continuousAdd : ¬ @ContinuousAdd (StrongDual ℝ L1) (bmTop L1) _ := by
  refine not_continuousAdd xs ys (fun k => pairing_norm_le _ _ _) ?_ ys_norm ys_mackey_null
  refine no_cluster_of_biorthogonal xs ps ps_weak_null (fun k => ?_) (fun k n h => ?_)
  · rw [xs_ps, if_pos rfl]
  · rw [xs_ps, if_neg h]

/-- Hence `bm (L∞, L¹)` is different from (strictly finer than) the Mackey topology. -/
theorem L1_bm_ne_m : bmTop L1 ≠ mTop L1 := bm_ne_m_of_not_continuousAdd L1_not_continuousAdd

/-- "Strictly stronger": `bm` is strictly finer than `m` for `P = L¹[0,1]`. -/
theorem L1_bm_lt_m : bmTop L1 < mTop L1 := by
  refine lt_of_le_of_ne (TopologicalSpace.le_def.2 fun U hU => ?_) L1_bm_ne_m
  rw [isOpen_bm]
  exact fun n => ⟨U, hU, fun _ _ => Iff.rfl⟩

/-- Conjecture 2.3, settled: the `L¹[0,1]` part holds, and the extension to every non-reflexive
Banach space fails (at `ℓ¹`). -/
theorem conjecture_2_3 :
    (¬ @ContinuousAdd (StrongDual ℝ L1) (bmTop L1) _ ∧ bmTop L1 ≠ mTop L1) ∧
    (Metric.closedBall (0 : ell1) 1 ∉ WC ell1 ∧ bmTop ell1 = mTop ell1) :=
  ⟨⟨L1_not_continuousAdd, L1_bm_ne_m⟩, ell1_not_reflexive, ell1_bm_eq_m⟩

end BoundedMackey

#print axioms BoundedMackey.conjecture_2_3
#print axioms BoundedMackey.L1_bm_lt_m
#print axioms BoundedMackey.bm_eq_m_of_schur
#print axioms BoundedMackey.not_continuousAdd
