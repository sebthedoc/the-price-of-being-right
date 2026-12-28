import Mathlib

/-!
# When budget additivity needs acute angles

Devanur, Dudik, Huang, Pennock, "Budget Constraints in Prediction Markets", arXiv 1510.02045v1
("the article"). Page numbers are pages of that file.

Nothing from the article is assumed as a hypothesis or an axiom: what is needed of its Lemma 3.1,
Theorem 3.4, Proposition 4.2 and Proposition C.5a is proved here from the definitions.
The setting is that of Section 4 of the article (p. 7): `C` convex and differentiable on a finite
dimensional inner product space, finite loss, and `ri M` inside `ri dom C*`.
`M` need not be full dimensional and `dom C*` need not be the whole space.

Contents:
* `Market.acuteAnglesRI_of_additive` (Theorem 1): budget additivity implies the acute angle
  property along every arc of a perpendicular that stays in `ri M`.
* `Market.acuteAngles_of_additive`: Definition 5.1 as printed, under the named hypothesis
  `ArcsStayInside` (the arcs in question run through `ri M`).
* `Market.arcsStayInside_of_price_mem`: that property holds when every price lies in `ri M`.
* `LogPartition.market`, `LogPartition.acuteAngles_of_additive`: log-partition costs are markets in
  the sense of Section 4, and for them budget additivity implies Definition 5.1 as printed.
  `LogPartition.lmsr` and `lmsr_acuteAngles_of_additive` are the case of one paper per outcome.
* `Square.printed_condition_not_necessary`: a market on the square with additive budgets that
  fails Definition 5.1 as printed. No hypotheses.
* `Market.acuteAnglesM_of_additive`: if `C*` is differentiable on `ri dom C*`, then for a face
  whose outcomes span at most a line the property also holds along arcs that touch the edge of `M`.
* `Market.acuteAnglesM_of_additive_plane`: hence for every face when `M` is at most a plane.
Not settled here: arcs touching the edge of `M` for faces of affine dimension two or more.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace BudgetAdditivity

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Cost function, conjugate, utility -/

/-- The effective domain of the conjugate `C*`. -/
def domC (C : E → ℝ) : Set E := {ν | BddAbove (range fun q => ⟪q, ν⟫ - C q)}

/-- The conjugate `C*` (meaningful on `domC C`). -/
noncomputable def conj (C : E → ℝ) (ν : E) : ℝ := ⨆ q, (⟪q, ν⟫ - C q)

/-- A market: a convex differentiable cost with price map `p = ∇C`, and a finite set of outcomes,
with the three assumptions of Section 4 (p. 7). -/
structure Market (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] where
  C : E → ℝ
  p : E → E
  Ω : Finset E
  Ω_nonempty : Ω.Nonempty
  convex : ConvexOn ℝ univ C
  grad : ∀ q, HasGradientAt C (p q) q
  finite_loss : ∀ ω ∈ Ω, ω ∈ domC C
  ri_incl : intrinsicInterior ℝ (convexHull ℝ (Ω : Set E)) ⊆ intrinsicInterior ℝ (domC C)

namespace Market

variable (K : Market E)

/-- The set `M` of mean outcomes (p. 4). -/
def M : Set E := convexHull ℝ (K.Ω : Set E)

/-- Its relative interior. -/
def riM : Set E := intrinsicInterior ℝ K.M

/-- Expected utility `U(q', z; q)` of the move from `q` to `q'` (p. 4). -/
def U (q' z q : E) : ℝ := ⟪q' - q, z⟫ - K.C q' + K.C q

/-- The budget constraints of the convex program (2.1), p. 4. -/
def Feasible (q0 : E) (B : ℝ) (q : E) : Prop := ∀ ω ∈ K.Ω, -B ≤ K.U q ω q0

/-- `q ∈ Q̂(B; q0)` for the belief `μ` (Definition 2.1, p. 4). -/
def Choice (μ q0 : E) (B : ℝ) (q : E) : Prop :=
  K.Feasible q0 B q ∧ ∀ q', K.Feasible q0 B q' → K.U q' μ q0 ≤ K.U q μ q0

/-- Arbitrage-free initial state (Definition C.1, p. 12). -/
def ArbFree (μ q0 : E) : Prop := K.Choice μ q0 0 q0

/-- Budget additivity on `M0` (Definition 3.7, p. 5, with the arbitrage-free start of p. 12). -/
def AdditiveOn (M0 : Set E) : Prop :=
  ∀ μ ∈ M0, ∀ q0, K.p q0 ∈ M0 → K.ArbFree μ q0 → ∀ B B' : ℝ, 0 ≤ B → 0 ≤ B' → ∀ q q',
    K.Choice μ q0 B q → K.Choice μ q B' q' →
      K.p q ∈ M0 ∧ K.p q' ∈ M0 ∧ K.Choice μ q0 (B + B') q'

/-! ### Convex analysis of the cost -/

lemma continuous_C : Continuous K.C :=
  continuous_iff_continuousAt.2 fun q => (K.grad q).hasFDerivAt.continuousAt

lemma hasDerivAt_line (q d : E) (h : ℝ) :
    HasDerivAt (fun h : ℝ => K.C (q + h • d)) ⟪K.p (q + h • d), d⟫ h := by
  have h1 : HasDerivAt (fun h : ℝ => q + h • d) d h := by
    simpa using ((hasDerivAt_id h).smul_const d).const_add q
  have h2 := (K.grad (q + h • d)).hasFDerivAt.comp_hasDerivAt h h1
  simpa [InnerProductSpace.toDual_apply_apply, Function.comp_def] using h2

/-- The gradient inequality. -/
lemma grad_le (q q' : E) : K.C q + ⟪K.p q, q' - q⟫ ≤ K.C q' := by
  have hc : ConvexOn ℝ univ (fun h : ℝ => K.C (q + h • (q' - q))) := by
    have := K.convex.comp_affineMap (AffineMap.lineMap q q')
    simpa [Function.comp_def, AffineMap.lineMap_apply, add_comm] using this
  have hd := K.hasDerivAt_line q (q' - q) 0
  have := hc.le_slope_of_hasDerivAt (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) one_pos hd
  simp [slope_def_field] at this
  linarith

/-- A subgradient of `C` at `q` is the price at `q`. -/
lemma eq_p_of_subgrad {q g : E} (h : ∀ q', K.C q + ⟪g, q' - q⟫ ≤ K.C q') : g = K.p q := by
  have hmin : IsLocalMin (fun h : ℝ => K.C (q + h • (K.p q - g)) - h * ⟪g, K.p q - g⟫) 0 := by
    refine Eventually.of_forall fun t => ?_
    have := h (q + t • (K.p q - g))
    rw [add_sub_cancel_left, inner_smul_right] at this
    simp only [zero_smul, add_zero, zero_mul, sub_zero]
    linarith
  have hd := (K.hasDerivAt_line q (K.p q - g) 0).sub ((hasDerivAt_id (0 : ℝ)).mul_const
    ⟪g, K.p q - g⟫)
  have h0 := hmin.hasDerivAt_eq_zero hd
  simp only [zero_smul, add_zero, one_mul] at h0
  rw [← inner_sub_left] at h0
  exact (sub_eq_zero.1 (inner_self_eq_zero.1 h0)).symm

lemma continuous_p : Continuous K.p := by
  rw [continuous_iff_seqContinuous]
  intro x q hx
  have hlip : LocallyLipschitz K.C := K.convex.locallyLipschitz
  obtain ⟨L, t, ht, hL⟩ := hlip q
  have hbdd : ∀ᶠ n in atTop, K.p (x n) ∈ Metric.closedBall (0 : E) L := by
    have : ∀ᶠ y in 𝓝 q, t ∈ 𝓝 y := eventually_mem_nhds_iff.2 ht
    filter_upwards [hx.eventually this] with n hn
    have := (K.grad (x n)).hasFDerivAt.le_of_lipschitzOn hn hL
    rw [LinearIsometryEquiv.norm_map] at this
    simpa using this
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨g, _, φ, hφ, hg⟩ :=
    (isCompact_closedBall (0 : E) L).tendsto_subseq' (x := fun n => K.p (x (ns n)))
      ((hns.eventually hbdd).frequently)
  refine ⟨φ, ?_⟩
  have hxφ : Tendsto (fun n => x (ns (φ n))) atTop (𝓝 q) :=
    hx.comp (hns.comp hφ.tendsto_atTop)
  have : g = K.p q := by
    refine K.eq_p_of_subgrad fun q' => ?_
    refine le_of_tendsto_of_tendsto'
      (((K.continuous_C.tendsto q).comp hxφ).add (hg.inner (tendsto_const_nhds.sub hxφ)))
      tendsto_const_nhds fun n => ?_
    exact K.grad_le _ _
  rw [this] at hg
  exact hg

/-! ### The conjugate -/

lemma le_conj {ν : E} (hν : ν ∈ domC K.C) (q : E) : ⟪q, ν⟫ - K.C q ≤ conj K.C ν :=
  le_ciSup hν q

lemma p_le (q q' : E) : ⟪q', K.p q⟫ - K.C q' ≤ ⟪q, K.p q⟫ - K.C q := by
  have h := K.grad_le q q'
  rw [inner_sub_right, real_inner_comm q', real_inner_comm q] at h
  linarith

lemma p_mem_domC (q : E) : K.p q ∈ domC K.C :=
  ⟨⟪q, K.p q⟫ - K.C q, by rintro _ ⟨q', rfl⟩; exact K.p_le q q'⟩

lemma conj_p (q : E) : conj K.C (K.p q) = ⟪q, K.p q⟫ - K.C q :=
  le_antisymm (ciSup_le fun q' => K.p_le q q') (K.le_conj (K.p_mem_domC q) q)

lemma eq_p_of_conj {s ν : E} (hν : ν ∈ domC K.C) (h : conj K.C ν ≤ ⟪s, ν⟫ - K.C s) :
    ν = K.p s := by
  refine K.eq_p_of_subgrad fun q' => ?_
  have h1 := K.le_conj hν q'
  rw [inner_sub_right, real_inner_comm q', real_inner_comm s]
  linarith

lemma convexOn_conj : ConvexOn ℝ (domC K.C) (conj K.C) := by
  have key : ∀ x ∈ domC K.C, ∀ y ∈ domC K.C, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ q,
      ⟪q, a • x + b • y⟫ - K.C q ≤ a * conj K.C x + b * conj K.C y := by
    intro x hx y hy a b ha hb hab q
    have h1 := mul_le_mul_of_nonneg_left (K.le_conj hx q) ha
    have h2 := mul_le_mul_of_nonneg_left (K.le_conj hy q) hb
    have e : b = 1 - a := by linarith
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    subst e
    linarith
  refine ⟨fun x hx y hy a b ha hb hab => ?_, fun x hx y hy a b ha hb hab => ?_⟩
  · exact ⟨_, by rintro _ ⟨q, rfl⟩; exact key x hx y hy a b ha hb hab q⟩
  · exact ciSup_le (key x hx y hy a b ha hb hab)

/-! ### Directions -/

/-- Direction space of the affine hull of `dom C*`. -/
def L : Submodule ℝ E := vectorSpan ℝ (domC K.C)

/-- Direction space of the affine hull of `M`. -/
def VM : Submodule ℝ E := vectorSpan ℝ (K.Ω : Set E)

lemma VM_le_L : K.VM ≤ K.L := vectorSpan_mono ℝ fun ω hω => K.finite_loss ω hω

lemma M_subset_domC : K.M ⊆ domC K.C :=
  convexHull_min (fun ω hω => K.finite_loss ω hω) K.convexOn_conj.1

lemma sub_mem_VM {x y : E} (hx : x ∈ K.M) (hy : y ∈ K.M) : x - y ∈ K.VM := by
  have hx' := convexHull_subset_affineSpan (𝕜 := ℝ) (K.Ω : Set E) hx
  have hy' := convexHull_subset_affineSpan (𝕜 := ℝ) (K.Ω : Set E) hy
  have := AffineSubspace.vsub_mem_direction hx' hy'
  rwa [direction_affineSpan] at this

lemma sub_mem_L {x y : E} (hx : x ∈ domC K.C) (hy : y ∈ domC K.C) : x - y ∈ K.L :=
  vsub_mem_vectorSpan ℝ hx hy

/-- Moving a state orthogonally to `L` changes the cost linearly. -/
lemma C_add_orth {z v : E} (hz : z ∈ K.Lᗮ) (hv : v ∈ domC K.C) (q : E) :
    K.C (q + z) = K.C q + ⟪z, v⟫ := by
  have key : ∀ (q z : E), z ∈ K.Lᗮ → K.C q + ⟪z, v⟫ ≤ K.C (q + z) := by
    intro q z hz
    have h1 := K.le_conj (K.p_mem_domC q) (q + z)
    rw [K.conj_p] at h1
    have h2 : ⟪z, K.p q - v⟫ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (K.sub_mem_L (K.p_mem_domC q) hv) hz
    rw [inner_sub_right] at h2
    rw [inner_add_left] at h1
    linarith
  have h1 := key q z hz
  have h2 := key (q + z) (-z) (Submodule.neg_mem _ hz)
  rw [add_neg_cancel_right, inner_neg_left] at h2
  linarith

lemma p_add_orth {z : E} (hz : z ∈ K.Lᗮ) (q : E) : K.p (q + z) = K.p q := by
  refine (K.eq_p_of_subgrad fun q' => ?_).symm
  obtain ⟨v, hv⟩ : ∃ v, v ∈ domC K.C := ⟨K.p q, K.p_mem_domC q⟩
  have h := K.grad_le q (q' - z)
  have h1 := K.C_add_orth hz hv q
  have h2 := K.C_add_orth hz hv (q' - z)
  have h3 : ⟪z, K.p q - v⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (K.sub_mem_L (K.p_mem_domC q) hv) hz
  rw [sub_add_cancel] at h2
  rw [inner_sub_right, real_inner_comm v, real_inner_comm] at h3
  have e : q' - (q + z) = (q' - z) - q - 0 := by abel
  rw [e, sub_zero]
  linarith

lemma U_add_orth {z ω : E} (hz : z ∈ K.Lᗮ) (hω : ω ∈ domC K.C) (q q0 : E) :
    K.U (q + z) ω q0 = K.U q ω q0 := by
  unfold U
  rw [K.C_add_orth hz hω q, add_sub_right_comm, inner_add_left]
  ring

/-! ### Relative interiors -/

lemma ball_of_mem_ri {s : Set E} {x : E} (hx : x ∈ intrinsicInterior ℝ s) :
    x ∈ s ∧ ∃ r > 0, ∀ u ∈ vectorSpan ℝ s, ‖u‖ ≤ r → x + u ∈ s := by
  obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.1 hx
  refine ⟨(interior_subset hy : y ∈ Subtype.val ⁻¹' s), ?_⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
  refine ⟨r / 2, by linarith, fun u hu hur => ?_⟩
  have hmem : u +ᵥ (y : E) ∈ affineSpan ℝ s :=
    AffineSubspace.vadd_mem_of_mem_direction (by rwa [direction_affineSpan]) y.2
  have : (⟨u +ᵥ (y : E), hmem⟩ : affineSpan ℝ s) ∈ Metric.ball y r := by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
    simp only [vadd_eq_add, add_sub_cancel_right]
    linarith
  have := interior_subset (hsub this)
  simpa [vadd_eq_add, add_comm] using this

lemma mem_ri_of_ball {s : Set E} {x : E} (hx : x ∈ s) {r : ℝ} (hr : 0 < r)
    (h : ∀ u ∈ vectorSpan ℝ s, ‖u‖ < r → x + u ∈ s) : x ∈ intrinsicInterior ℝ s := by
  refine mem_intrinsicInterior.2 ⟨⟨x, subset_affineSpan ℝ s hx⟩, ?_, rfl⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨r, hr, fun z hz => ?_⟩
  have hd : (z : E) - x ∈ vectorSpan ℝ s := by
    have := AffineSubspace.vsub_mem_direction z.2 (subset_affineSpan ℝ s hx)
    rwa [direction_affineSpan] at this
  have : ‖(z : E) - x‖ < r := by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hz
    exact hz
  simpa using h _ hd this

lemma vectorSpan_M : vectorSpan ℝ K.M = K.VM := by
  rw [M, VM, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]

lemma riM_ball {x : E} (hx : x ∈ K.riM) :
    x ∈ K.M ∧ ∃ r > 0, ∀ u ∈ K.VM, ‖u‖ ≤ r → x + u ∈ K.M := by
  rw [← K.vectorSpan_M]
  exact ball_of_mem_ri hx

/-- Near a point of `ri M`, points of `aff M` are in `ri M`. -/
lemma riM_near {x : E} (hx : x ∈ K.riM) :
    ∃ r > 0, ∀ u ∈ K.VM, ‖u‖ < r → x + u ∈ K.riM := by
  obtain ⟨hxM, r, hr, h⟩ := K.riM_ball hx
  refine ⟨r / 2, by linarith, fun u hu hur => ?_⟩
  refine mem_ri_of_ball (h u hu (by linarith)) (r := r / 2) (by linarith) fun w hw hwr => ?_
  rw [K.vectorSpan_M] at hw
  rw [add_assoc]
  refine h _ (Submodule.add_mem _ hu hw) ?_
  linarith [norm_add_le u w]

lemma riM_ri_domC {ν : E} (hν : ν ∈ K.riM) : ν ∈ intrinsicInterior ℝ (domC K.C) :=
  K.ri_incl hν

/-- `C*` is bounded on a relative neighbourhood of a point of `ri dom C*`. -/
lemma conj_bounded {ν : E} (hν : ν ∈ intrinsicInterior ℝ (domC K.C)) :
    ∃ r > 0, ∃ B, ∀ u ∈ K.L, ‖u‖ ≤ r → ν + u ∈ domC K.C ∧ conj K.C (ν + u) ≤ B := by
  obtain ⟨hνd, r, hr, h⟩ := ball_of_mem_ri hν
  obtain ⟨Lc, t, ht, hlip⟩ := K.convexOn_conj.locallyLipschitzOn_intrinsicInterior hν
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 ht
  have hri : ∀ u ∈ K.L, ‖u‖ ≤ r / 2 → ν + u ∈ intrinsicInterior ℝ (domC K.C) := by
    intro u hu hur
    refine mem_ri_of_ball (h u hu (by linarith)) (r := r / 2) (by linarith) fun w hw hwr => ?_
    rw [add_assoc]
    exact h _ (Submodule.add_mem _ hu hw) (by linarith [norm_add_le u w])
  have hνt : ν ∈ t := hsub ⟨Metric.mem_ball_self hε, hν⟩
  refine ⟨min (r / 2) (ε / 2), lt_min (by linarith) (by linarith),
    conj K.C ν + Lc * (ε / 2), fun u hu hur => ?_⟩
  have h1 : ‖u‖ ≤ r / 2 := hur.trans (min_le_left _ _)
  have h2 : ‖u‖ ≤ ε / 2 := hur.trans (min_le_right _ _)
  have hri' := hri u hu h1
  have hmem : ν + u ∈ t := hsub ⟨by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith, hri'⟩
  refine ⟨intrinsicInterior_subset hri', ?_⟩
  have := hlip.dist_le_mul _ hmem _ hνt
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at this
  have := (le_abs_self _).trans this
  have h3 : (Lc : ℝ) * ‖u‖ ≤ Lc * (ε / 2) := mul_le_mul_of_nonneg_left h2 Lc.2
  linarith

/-- Coercivity: the key estimate. -/
lemma coercive {ν : E} (hν : ν ∈ intrinsicInterior ℝ (domC K.C)) (s : E) :
    ∃ r > 0, ∃ A, ∀ w ∈ K.L, ∀ ν', ‖ν' - ν‖ ≤ r → r * ‖w‖ + A ≤ K.C (s + w) - ⟪w, ν'⟫ := by
  obtain ⟨r, hr, B, h⟩ := K.conj_bounded hν
  refine ⟨r / 2, by linarith, ⟪s, ν⟫ - r * ‖s‖ - B, fun w hw ν' hν' => ?_⟩
  -- the best direction of length `r` in `L`
  obtain ⟨u, huL, hur, huw⟩ : ∃ u ∈ K.L, ‖u‖ ≤ r ∧ ⟪w, u⟫ = r * ‖w‖ := by
    rcases eq_or_ne w 0 with rfl | hw0
    · exact ⟨0, zero_mem _, by simpa using hr.le, by simp⟩
    have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
    refine ⟨(r / ‖w‖) • w, Submodule.smul_mem _ _ hw, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn]
    · rw [inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
  obtain ⟨hd, hB⟩ := h u huL hur
  have h1 := K.le_conj hd (s + w)
  rw [inner_add_left, inner_add_right, inner_add_right] at h1
  have h2 : -(r * ‖s‖) ≤ ⟪s, u⟫ := by
    have := abs_le.1 (abs_real_inner_le_norm s u)
    nlinarith [norm_nonneg s, norm_nonneg u, this.1]
  have h3 : ⟪w, ν'⟫ - ⟪w, ν⟫ ≤ (r / 2) * ‖w‖ := by
    rw [← inner_sub_right]
    refine (real_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hν' (norm_nonneg _)
  linarith

/-- Minimisers exist on every subspace of `L`. -/
lemma exists_min {ν : E} (hν : ν ∈ intrinsicInterior ℝ (domC K.C)) (s : E)
    {W : Submodule ℝ E} (hW : W ≤ K.L) :
    ∃ w ∈ W, ∀ w' ∈ W, K.C (s + w) - ⟪w, ν⟫ ≤ K.C (s + w') - ⟪w', ν⟫ := by
  obtain ⟨r, hr, A, h⟩ := K.coercive hν s
  have hcont : Continuous fun w : W => K.C (s + w) - ⟪(w : E), ν⟫ :=
    (K.continuous_C.comp (continuous_const.add continuous_subtype_val)).sub
      (continuous_subtype_val.inner continuous_const)
  have : Tendsto (fun w : W => K.C (s + w) - ⟪(w : E), ν⟫) (cocompact W) atTop := by
    refine tendsto_atTop_mono (f := fun w : W => r * ‖w‖ + A) (fun w => ?_) ?_
    · exact h w (hW w.2) ν (by simpa using hr.le)
    · exact tendsto_atTop_add_const_right _ _
        (tendsto_norm_cocompact_atTop.const_mul_atTop hr)
  obtain ⟨w, hw⟩ := hcont.exists_forall_le this
  exact ⟨w, w.2, fun w' hw' => hw ⟨w', hw'⟩⟩

/-- First order condition at such a minimiser. -/
lemma min_grad {ν s w : E} {W : Submodule ℝ E} (hw : w ∈ W)
    (h : ∀ w' ∈ W, K.C (s + w) - ⟪w, ν⟫ ≤ K.C (s + w') - ⟪w', ν⟫) :
    ∀ d ∈ W, ⟪K.p (s + w) - ν, d⟫ = 0 := by
  intro d hd
  have hmin : IsLocalMin (fun t : ℝ => K.C (s + w + t • d) - (⟪w, ν⟫ + t * ⟪d, ν⟫)) 0 := by
    refine Eventually.of_forall fun t => ?_
    have := h (w + t • d) (W.add_mem hw (W.smul_mem _ hd))
    rw [inner_add_left, real_inner_smul_left, ← add_assoc] at this
    simpa using this
  have hder := (K.hasDerivAt_line (s + w) d 0).sub
    (((hasDerivAt_id (0 : ℝ)).mul_const ⟪d, ν⟫).const_add ⟪w, ν⟫)
  have h0 := hmin.hasDerivAt_eq_zero hder
  simp only [zero_smul, add_zero, one_mul] at h0
  rw [inner_sub_left, real_inner_comm d ν]
  exact h0

/-! ### Faces, witness cones, perpendiculars -/

/-- `X` is the set of minimisers on `Ω` of a linear function (a face, p. 4). -/
def IsFace (X : Finset E) : Prop :=
  X ⊆ K.Ω ∧ ∃ m : E, ∃ c : ℝ, (∀ x ∈ X, ⟪m, x⟫ = c) ∧ ∀ ω ∈ K.Ω, ω ∉ X → c < ⟪m, ω⟫

/-- The witness cone `K(X)` of a non-empty face (Definition 3.2, p. 5). -/
def Cone (X : Finset E) : Set E := {u | ∀ x ∈ X, ∀ ω ∈ K.Ω, ⟪u, x⟫ ≤ ⟪u, ω⟫}

/-- Direction space of `aff X`. -/
def V (X : Finset E) : Submodule ℝ E := vectorSpan ℝ (X : Set E)

/-- A base point of `aff X` (the centroid). -/
noncomputable def x0 (X : Finset E) : E := X.centroid ℝ id

/-- `ν` lies in the parallel `A_l = aff X + l (μ - x0)` (p. 7). -/
def InSlice (X : Finset E) (μ : E) (l : ℝ) (ν : E) : Prop := ν - x0 X - l • (μ - x0 X) ∈ V X

/-- `ν` is the Bregman projection `ν_l` of the state `q` on `A_l` (Definition 4.1, p. 7): it
minimises `D(q, ·) = C(q) + C*(·) - ⟪q, ·⟫` over `A_l ∩ dom C*`. -/
def IsProj (X : Finset E) (μ q : E) (l : ℝ) (ν : E) : Prop :=
  InSlice X μ l ν ∧ ν ∈ domC K.C ∧
    ∀ ν', InSlice X μ l ν' → ν' ∈ domC K.C → conj K.C ν - ⟪q, ν⟫ ≤ conj K.C ν' - ⟪q, ν'⟫

lemma V_le_VM {X : Finset E} (hX : X ⊆ K.Ω) : V X ≤ K.VM :=
  vectorSpan_mono ℝ (by exact_mod_cast hX)

lemma cone_orth {X : Finset E} (hX : X ⊆ K.Ω) {u : E} (hu : u ∈ K.Cone X) : u ∈ (V X)ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro v hv
  unfold V vectorSpan at hv
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_vsub.1 hz
    have h1 := hu a ha b (hX hb)
    have h2 := hu b hb a (hX ha)
    rw [vsub_eq_sub, inner_sub_right]
    linarith
  | zero => simp
  | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
  | smul t a _ ha => rw [inner_smul_right, ha, mul_zero]

lemma cone_add {X : Finset E} {u v : E} (hu : u ∈ K.Cone X) (hv : v ∈ K.Cone X) :
    u + v ∈ K.Cone X := fun x hx ω hω => by
  rw [inner_add_left, inner_add_left]; exact add_le_add (hu x hx ω hω) (hv x hx ω hω)

lemma cone_add_orth {X : Finset E} (hX : X ⊆ K.Ω) {u z : E} (hu : u ∈ K.Cone X) (hz : z ∈ K.Lᗮ) :
    u + z ∈ K.Cone X := fun x hx ω hω => by
  have h : ⟪z, ω - x⟫ = 0 := Submodule.inner_left_of_mem_orthogonal
    (K.VM_le_L (vsub_mem_vectorSpan ℝ hω (hX hx))) hz
  rw [inner_sub_right] at h
  rw [inner_add_left, inner_add_left]
  linarith [hu x hx ω hω]

lemma isClosed_cone (X : Finset E) : IsClosed (K.Cone X) := by
  have : K.Cone X = ⋂ x ∈ X, ⋂ ω ∈ K.Ω, {u | ⟪u, x⟫ ≤ ⟪u, ω⟫} := by
    ext u; simp [Cone]
  rw [this]
  exact isClosed_biInter fun x _ => isClosed_biInter fun ω _ =>
    isClosed_le (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)

/-- Half of Proposition 4.2: a state orthogonal to `aff X` from `q` gives the projection. -/
lemma isProj_of_state {X : Finset E} {μ q s : E} {l : ℝ} (hs : s - q ∈ (V X)ᗮ)
    (h : InSlice X μ l (K.p s)) : K.IsProj X μ q l (K.p s) := by
  refine ⟨h, K.p_mem_domC s, fun ν' h' hd' => ?_⟩
  have h1 := K.le_conj hd' s
  have hv : ν' - K.p s ∈ V X := by
    have := Submodule.sub_mem (V X) h' h
    have e : ν' - K.p s = ν' - x0 X - l • (μ - x0 X) - (K.p s - x0 X - l • (μ - x0 X)) := by abel
    rwa [e]
  have h2 := Submodule.inner_left_of_mem_orthogonal hv hs
  rw [inner_sub_left, inner_sub_right, inner_sub_right] at h2
  rw [K.conj_p]
  linarith

/-- The projection is unique and equals the price of any such state. -/
lemma isProj_unique {X : Finset E} {μ q s ν : E} {l : ℝ} (hs : s - q ∈ (V X)ᗮ)
    (h : InSlice X μ l (K.p s)) (hν : K.IsProj X μ q l ν) : ν = K.p s := by
  obtain ⟨hA, hd, hmin⟩ := hν
  refine K.eq_p_of_conj hd ?_
  have h1 := hmin _ h (K.p_mem_domC s)
  have hv : ν - K.p s ∈ V X := by
    have := Submodule.sub_mem (V X) hA h
    have e : ν - K.p s = ν - x0 X - l • (μ - x0 X) - (K.p s - x0 X - l • (μ - x0 X)) := by abel
    rwa [e]
  have h2 := Submodule.inner_left_of_mem_orthogonal hv hs
  rw [inner_sub_left, inner_sub_right, inner_sub_right] at h2
  rw [K.conj_p] at h1
  linarith

/-- Minimising over the states orthogonal to `aff X` from `q`: every parallel `A_l` that meets
`ri dom C*` contains the price of such a state. -/
lemma exists_state_slice {X : Finset E} (hX : X ⊆ K.Ω) {μ q ν : E} {l : ℝ}
    (hν : InSlice X μ l ν) (hri : ν ∈ intrinsicInterior ℝ (domC K.C)) :
    ∃ s, InSlice X μ l (K.p s) ∧ K.p s - ν ∈ V X ∧ s - q ∈ (V X)ᗮ ∧ s - q ∈ K.L := by
  have hVL : V X ≤ K.L := (K.V_le_VM hX).trans K.VM_le_L
  set W := (V X)ᗮ ⊓ K.L with hWdef
  obtain ⟨w, hw, hmin⟩ := K.exists_min hri q (W := W) inf_le_right
  have hgrad := K.min_grad hw hmin
  have horth : K.p (q + w) - ν ∈ Wᗮ := (Submodule.mem_orthogonal' _ _).2 hgrad
  have hL : K.p (q + w) - ν ∈ K.L := K.sub_mem_L (K.p_mem_domC _) (intrinsicInterior_subset hri)
  have hV : K.p (q + w) - ν ∈ V X := by
    set d := K.p (q + w) - ν with hd
    have h1 : d - (V X).starProjection d ∈ W := by
      refine ⟨Submodule.sub_starProjection_mem_orthogonal _, ?_⟩
      exact Submodule.sub_mem _ hL (hVL (Submodule.starProjection_apply_mem _ _))
    have h2 : ⟪d, d - (V X).starProjection d⟫ = 0 :=
      Submodule.inner_left_of_mem_orthogonal h1 horth
    have h3 : ⟪(V X).starProjection d, d - (V X).starProjection d⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ _)
        (Submodule.sub_starProjection_mem_orthogonal _)
    have h4 : ⟪d - (V X).starProjection d, d - (V X).starProjection d⟫ = 0 := by
      rw [inner_sub_left, h2, h3, sub_zero]
    rw [sub_eq_zero.1 (inner_self_eq_zero.1 h4)]
    exact Submodule.starProjection_apply_mem _ _
  have hslice : InSlice X μ l (K.p (q + w)) := by
    have := Submodule.add_mem _ hV hν
    have e : K.p (q + w) - x0 X - l • (μ - x0 X)
        = K.p (q + w) - ν + (ν - x0 X - l • (μ - x0 X)) := by abel
    unfold InSlice
    rwa [e]
  refine ⟨q + w, hslice, hV, ?_, ?_⟩
  · rw [add_sub_cancel_left]; exact hw.1
  · rw [add_sub_cancel_left]; exact hw.2

/-- The other half of Proposition 4.2, at prices in `ri dom C*`. -/
lemma exists_state {X : Finset E} (hX : X ⊆ K.Ω) {μ q ν : E} {l : ℝ} (hν : K.IsProj X μ q l ν)
    (hri : ν ∈ intrinsicInterior ℝ (domC K.C)) :
    ∃ s, K.p s = ν ∧ s - q ∈ (V X)ᗮ ∧ s - q ∈ K.L := by
  obtain ⟨s, hslice, -, hs, hsL⟩ := K.exists_state_slice hX (q := q) hν.1 hri
  exact ⟨s, (K.isProj_unique hs hslice hν).symm, hs, hsL⟩

/-! ### Acute angles -/

/-- `M̃` (p. 7). -/
noncomputable def Mtilde : Set E :=
  open Classical in if K.M ⊆ intrinsicInterior ℝ (domC K.C) then K.M else K.riM

/-- Acute angles for the face `X` as printed (Definition 5.1, p. 8): every price of the
perpendicular after `p q`, inside `ri dom C*`, has a state in `q + K(X)`. -/
def AcuteAngles (X : Finset E) : Prop :=
  ∀ μ ∈ K.Mtilde, μ ∉ affineSpan ℝ (X : Set E) → ∀ q, K.p q ∈ K.Mtilde →
    ∀ a l : ℝ, K.IsProj X μ q a (K.p q) → a ≤ l → ∀ ν, K.IsProj X μ q l ν →
      ν ∈ intrinsicInterior ℝ (domC K.C) → ∃ q', K.p q' = ν ∧ q' - q ∈ K.Cone X

/-- The version for prices in `ri M`: along every arc of a perpendicular that stays in `ri M`. -/
def AcuteAnglesRI (X : Finset E) : Prop :=
  ∀ μ ∈ K.M, μ ∉ affineSpan ℝ (X : Set E) → ∀ q, ∀ a b : ℝ, a ≤ b → ∀ ν : ℝ → E,
    (∀ l ∈ Icc a b, K.IsProj X μ q l (ν l) ∧ ν l ∈ K.riM) → K.p q = ν a →
      ∃ q', K.p q' = ν b ∧ q' - q ∈ K.Cone X

/-! ### What is needed of Lemma 3.1 and Proposition C.5a -/

lemma U_affine (q' q0 z1 z2 : E) {a b : ℝ} (hab : a + b = 1) :
    K.U q' (a • z1 + b • z2) q0 = a * K.U q' z1 q0 + b * K.U q' z2 q0 := by
  have e : b = 1 - a := by linarith
  unfold U
  rw [inner_add_right, inner_smul_right, inner_smul_right, e]
  ring

lemma le_U_of_mem_convexHull {S : Set E} {q q0 z : E} {k : ℝ} (h : ∀ ω ∈ S, k ≤ K.U q ω q0)
    (hz : z ∈ convexHull ℝ S) : k ≤ K.U q z q0 := by
  have : Convex ℝ {z | k ≤ K.U q z q0} := by
    intro x hx y hy a b ha hb hab
    simp only [mem_setOf_eq] at hx hy ⊢
    rw [K.U_affine q q0 x y hab]
    have h1 := mul_le_mul_of_nonneg_left hx ha
    have h2 := mul_le_mul_of_nonneg_left hy hb
    have e : b = 1 - a := by linarith
    subst e; linarith
  exact convexHull_min (show S ⊆ {z | k ≤ K.U q z q0} from h) this hz

lemma U_le_of_mem_convexHull {S : Set E} {q q0 z : E} {k : ℝ} (h : ∀ ω ∈ S, K.U q ω q0 ≤ k)
    (hz : z ∈ convexHull ℝ S) : K.U q z q0 ≤ k := by
  have : Convex ℝ {z | K.U q z q0 ≤ k} := by
    intro x hx y hy a b ha hb hab
    simp only [mem_setOf_eq] at hx hy ⊢
    rw [K.U_affine q q0 x y hab]
    have h1 := mul_le_mul_of_nonneg_left hx ha
    have h2 := mul_le_mul_of_nonneg_left hy hb
    have e : b = 1 - a := by linarith
    subst e; linarith
  exact convexHull_min (show S ⊆ {z | K.U q z q0 ≤ k} from h) this hz

/-- The state `s` itself maximises `U(·, p s; q0)`. -/
lemma U_le_price (q s q0 : E) : K.U q (K.p s) q0 ≤ K.U s (K.p s) q0 := by
  have := K.p_le s q
  unfold U
  rw [inner_sub_left, inner_sub_left]
  linarith

/-- Sufficiency direction of Lemma 3.1. -/
lemma choice_of_tight {μ q0 q y : E} {B α : ℝ} {T : Set E} (hf : K.Feasible q0 B q)
    (hT : ∀ x ∈ T, K.U q x q0 = -B) (hTΩ : T ⊆ K.Ω) (hy : y ∈ convexHull ℝ T)
    (hα : 0 < α) (hα1 : α ≤ 1) (hp : K.p q = α • μ + (1 - α) • y) : K.Choice μ q0 B q := by
  refine ⟨hf, fun q' hq' => ?_⟩
  have h1 := K.U_le_price q' q q0
  rw [hp, K.U_affine _ _ _ _ (by ring), K.U_affine _ _ _ _ (by ring)] at h1
  have h2 : -B ≤ K.U q' y q0 := K.le_U_of_mem_convexHull (fun x hx => hq' x (hTΩ hx)) hy
  have h3 : K.U q y q0 ≤ -B := K.U_le_of_mem_convexHull (fun x hx => (hT x hx).le) hy
  have h4 : (1 - α) * K.U q y q0 ≤ (1 - α) * K.U q' y q0 :=
    mul_le_mul_of_nonneg_left (h3.trans h2) (by linarith)
  exact le_of_mul_le_mul_left (by linarith) hα

lemma hasDerivAt_U (q d z q0 : E) :
    HasDerivAt (fun t : ℝ => K.U (q + t • d) z q0) ⟪d, z - K.p q⟫ 0 := by
  have h1 : HasDerivAt (fun t : ℝ => ⟪q + t • d - q0, z⟫) ⟪d, z⟫ 0 := by
    have e : (fun t : ℝ => ⟪q + t • d - q0, z⟫) = fun t => ⟪q - q0, z⟫ + t * ⟪d, z⟫ := by
      funext t
      rw [← real_inner_smul_left, ← inner_add_left]
      congr 1; abel
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ⟪d, z⟫).const_add ⟪q - q0, z⟫
  have h2 := K.hasDerivAt_line q d 0
  simp only [zero_smul, add_zero] at h2
  have := (h1.sub h2).add_const (K.C q0)
  rw [inner_sub_right, real_inner_comm (K.p q) d]
  exact this

lemma eventually_gt_of_deriv_pos {f : ℝ → ℝ} {f' : ℝ} (h : HasDerivAt f f' 0) (hf : 0 < f') :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f 0 < f t := by
  have := h.tendsto_slope_zero_right
  filter_upwards [this.eventually (eventually_gt_nhds hf), self_mem_nhdsWithin] with t ht htpos
  rw [zero_add, smul_eq_mul] at ht
  have := pos_of_mul_pos_right ht (inv_nonneg.2 (le_of_lt htpos))
  linarith

/-- Necessity direction of Lemma 3.1 (condition (c)): the price of a choice is a mixture of the
belief and the outcomes whose budget constraint is tight. -/
lemma price_mem_of_choice {μ q0 q : E} {B : ℝ} (h : K.Choice μ q0 B q) :
    K.p q ∈ convexHull ℝ (insert μ {ω | ω ∈ K.Ω ∧ K.U q ω q0 = -B}) := by
  set T : Set E := {ω | ω ∈ K.Ω ∧ K.U q ω q0 = -B} with hT
  by_contra hn
  have hfin : (insert μ T).Finite :=
    (K.Ω.finite_toSet.subset (show T ⊆ (K.Ω : Set E) from fun ω hω => And.left hω)).insert μ
  obtain ⟨f, u, hfu, hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ (insert μ T))
    (hfin.isClosed_convexHull (𝕜 := ℝ)) hn
  set d := (InnerProductSpace.toDual ℝ E).symm f with hd
  have hdf : ∀ x, ⟪d, x⟫ = f x := fun x => InnerProductSpace.toDual_symm_apply
  have hpos : ∀ z ∈ insert μ T, 0 < ⟪d, z - K.p q⟫ := by
    intro z hz
    rw [inner_sub_right, hdf, hdf]
    have := hf z (subset_convexHull ℝ _ hz)
    linarith
  have hμ : ∀ᶠ t in 𝓝[>] (0 : ℝ), K.U q μ q0 < K.U (q + t • d) μ q0 := by
    have := eventually_gt_of_deriv_pos (K.hasDerivAt_U q d μ q0) (hpos μ (mem_insert _ _))
    simpa using this
  have hfeas : ∀ᶠ t in 𝓝[>] (0 : ℝ), K.Feasible q0 B (q + t • d) := by
    unfold Feasible
    rw [Finset.eventually_all]
    intro ω hω
    by_cases htight : K.U q ω q0 = -B
    · have := eventually_gt_of_deriv_pos (K.hasDerivAt_U q d ω q0)
        (hpos ω (mem_insert_of_mem _ ⟨hω, htight⟩))
      simp only [zero_smul, add_zero] at this
      filter_upwards [this] with t ht
      rw [htight] at ht; exact ht.le
    · have hlt : -B < K.U q ω q0 := lt_of_le_of_ne (h.1 ω hω) (Ne.symm htight)
      have hc := (K.hasDerivAt_U q d ω q0).continuousAt.tendsto
      simp only [zero_smul, add_zero] at hc
      filter_upwards [(hc.mono_left nhdsWithin_le_nhds).eventually (eventually_gt_nhds hlt)]
        with t ht
      exact ht.le
  obtain ⟨t, h1, h2⟩ := (hμ.and hfeas).exists
  exact absurd (h.2 _ h2) (not_le.2 h1)

/-- A point of `ri M` can be pushed a little away from any point of `M`. -/
lemma push {z w : E} (hz : z ∈ K.riM) (hw : w ∈ K.M) : ∃ ε > (0:ℝ), z + ε • (z - w) ∈ K.M := by
  obtain ⟨hzM, r, hr, h⟩ := K.riM_ball hz
  refine ⟨r / (‖z - w‖ + 1), by positivity, h _ (Submodule.smul_mem _ _ (K.sub_mem_VM hzM hw)) ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀
    (by positivity)]
  nlinarith [norm_nonneg (z - w)]

/-- A zero-budget move from a state with price in `ri M` gains nothing in any outcome. -/
lemma zero_budget {q0 q : E} (hp : K.p q0 ∈ K.riM) (hq : K.Feasible q0 0 q) :
    ∀ ω ∈ K.Ω, K.U q ω q0 = 0 := by
  intro ω hω
  have h0 : ∀ ω ∈ K.Ω, 0 ≤ K.U q ω q0 := fun ω hω => by simpa using hq ω hω
  have hle : K.U q (K.p q0) q0 ≤ 0 := by
    have := K.U_le_price q q0 q0
    have e : K.U q0 (K.p q0) q0 = 0 := by simp [U]
    linarith
  obtain ⟨ε, hε, hmem⟩ := K.push hp (subset_convexHull ℝ _ (show ω ∈ (K.Ω : Set E) from hω))
  set z := K.p q0 + ε • (K.p q0 - ω) with hz
  have hz0 : 0 ≤ K.U q z q0 := K.le_U_of_mem_convexHull (fun ω hω => h0 ω hω) hmem
  have hε1 : (0:ℝ) < 1 + ε := by linarith
  have e : K.p q0 = (1 + ε)⁻¹ • z + (ε / (1 + ε)) • ω := by
    have : (1 + ε) • K.p q0 = z + ε • ω := by rw [hz]; module
    rw [div_eq_inv_mul, mul_smul, ← smul_add, ← this, inv_smul_smul₀ hε1.ne']
  have hab : (1 + ε)⁻¹ + ε / (1 + ε) = 1 := by field_simp
  rw [e, K.U_affine q q0 z ω hab] at hle
  have h1 : 0 ≤ (1 + ε)⁻¹ * K.U q z q0 := mul_nonneg (inv_nonneg.2 hε1.le) hz0
  have h2 : (ε / (1 + ε)) * K.U q ω q0 ≤ 0 := by linarith
  have h3 : K.U q ω q0 ≤ 0 := by
    by_contra h
    exact absurd h2 (not_le.2 (mul_pos (div_pos hε hε1) (not_le.1 h)))
  exact le_antisymm h3 (h0 ω hω)

/-- Proposition C.5a. -/
lemma arbFree_of_ri {μ q0 : E} (hμ : μ ∈ K.M) (hp : K.p q0 ∈ K.riM) : K.ArbFree μ q0 := by
  refine ⟨fun ω _ => by simp [U], fun q hq => ?_⟩
  have h := K.zero_budget hp hq
  have e : K.U q0 μ q0 = 0 := by simp [U]
  rw [e]
  exact K.U_le_of_mem_convexHull (fun ω hω => (h ω hω).le) hμ

/-! ## Theorem 1: necessity on arcs in `ri M` -/

/-- What is used of budget additivity: beliefs and arbitrage-free starts with price in `ri M`. -/
def AdditiveRI : Prop :=
  ∀ μ ∈ K.riM, ∀ q0, K.p q0 ∈ K.riM → K.ArbFree μ q0 → ∀ B B' : ℝ, 0 ≤ B → 0 ≤ B' → ∀ q q',
    K.Choice μ q0 B q → K.Choice μ q B' q' → K.Choice μ q0 (B + B') q'

/-- Additivity in the sense of Definition 3.7 on any `M0` containing `ri M` (so on `M̃`). -/
lemma additiveRI_of_additiveOn {M0 : Set E} (h0 : K.riM ⊆ M0) (h : K.AdditiveOn M0) :
    K.AdditiveRI := fun μ hμ q0 hp ha B B' hB hB' q q' h1 h2 =>
  (h μ (h0 hμ) q0 (h0 hp) ha B B' hB hB' q q' h1 h2).2.2

lemma riM_subset_Mtilde : K.riM ⊆ K.Mtilde := by
  unfold Mtilde
  split_ifs
  · exact intrinsicInterior_subset
  · exact subset_rfl

/-- The second trader has a choice, which may be taken with `q - s` in `L`. -/
lemma exists_choice {s μ ν : E} (hμ : μ ∈ K.M) (hν : ν ∈ K.riM) (hs : K.p s = ν)
    {B : ℝ} (hB : 0 ≤ B) : ∃ q, K.Choice μ s B q ∧ q - s ∈ K.L := by
  obtain ⟨r, hr, A, hco⟩ := K.coercive (K.riM_ri_domC hν) s
  set F : Set E := {w | w ∈ K.L ∧ K.Feasible s B (s + w)} with hF
  have hcontU : ∀ z, Continuous fun w => K.U (s + w) z s := fun z =>
    ((((continuous_const.add continuous_id).sub continuous_const).inner continuous_const).sub
      (K.continuous_C.comp (continuous_const.add continuous_id))).add continuous_const
  have hclosed : IsClosed F := by
    have e : F = (K.L : Set E) ∩ ⋂ ω ∈ K.Ω, {w | -B ≤ K.U (s + w) ω s} := by
      ext w; simp [F, Feasible]
    rw [e]
    exact (Submodule.isClosed_of_finiteDimensional K.L).inter (isClosed_biInter fun ω _ =>
      isClosed_le continuous_const (hcontU ω))
  have hbdd : F ⊆ Metric.closedBall 0 ((B + K.C s - A) / r) := by
    rintro w ⟨hw, hf⟩
    have h1 : -B ≤ K.U (s + w) ν s :=
      K.le_U_of_mem_convexHull (fun ω hω => hf ω hω) (K.riM_ball hν).1
    have h2 := hco w hw ν (by simpa using hr.le)
    have h3 : K.U (s + w) ν s = ⟪w, ν⟫ - K.C (s + w) + K.C s := by
      unfold U; rw [add_sub_cancel_left]
    rw [mem_closedBall_zero_iff, le_div_iff₀ hr]
    linarith
  have hcpt : IsCompact F := (isCompact_closedBall _ _).of_isClosed_subset hclosed hbdd
  have h0 : (0 : E) ∈ F := ⟨zero_mem _, fun ω _ => by simpa [U] using hB⟩
  obtain ⟨w, hw, hmax⟩ := hcpt.exists_isMaxOn ⟨0, h0⟩ (hcontU μ).continuousOn
  refine ⟨s + w, ⟨hw.2, fun q' hq' => ?_⟩, by rw [add_sub_cancel_left]; exact hw.1⟩
  -- reduce `q'` to a state with `q' - s ∈ L`
  set w' := K.L.starProjection (q' - s) with hw'
  set z := q' - s - w' with hz
  have hzL : z ∈ K.Lᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have e : q' = s + w' + z := by rw [hz]; abel
  have hμd : μ ∈ domC K.C := K.M_subset_domC hμ
  have hw'F : w' ∈ F := by
    refine ⟨Submodule.starProjection_apply_mem _ _, fun ω hω => ?_⟩
    have := hq' ω hω
    rwa [e, K.U_add_orth hzL (K.finite_loss ω hω)] at this
  have := hmax hw'F
  rw [e, K.U_add_orth hzL hμd]
  exact this

theorem necessity_arc (hadd : K.AdditiveRI) {X : Finset E} (hX : K.IsFace X) (hXne : X.Nonempty)
    {μ : E} (hμM : μ ∈ K.M) (hμX : μ ∉ affineSpan ℝ (X : Set E)) {q : E} {a b : ℝ} (hab : a ≤ b)
    {ν : ℝ → E} (harc : ∀ l ∈ Icc a b, K.IsProj X μ q l (ν l) ∧ ν l ∈ K.riM)
    (hstart : K.p q = ν a) : ∃ q', K.p q' = ν b ∧ q' - q ∈ K.Cone X := by
  obtain ⟨hXΩ, m, c, hmX, hmO⟩ := hX
  -- the base point and the exposing functional
  have hx0X : x0 X ∈ convexHull ℝ (X : Set E) := by
    have := Finset.centroid_mem_convexHull (R := ℝ) X hXne
    exact this
  have hx0M : x0 X ∈ K.M := convexHull_mono (by exact_mod_cast hXΩ) hx0X
  have hmle : ∀ ω ∈ K.Ω, c ≤ ⟪m, ω⟫ := by
    intro ω hω
    by_cases h : ω ∈ X
    · exact (hmX ω h).ge
    · exact (hmO ω hω h).le
  have hmM : ∀ z ∈ K.M, c ≤ ⟪m, z⟫ := fun z hz =>
    convexHull_min (show (K.Ω : Set E) ⊆ {z | c ≤ ⟪m, z⟫} from fun ω hω => hmle ω hω)
      (convex_halfSpace_ge (innerₛₗ ℝ m).isLinear c) hz
  have hmx0 : ⟪m, x0 X⟫ = c :=
    convexHull_min (show (X : Set E) ⊆ {z | ⟪m, z⟫ = c} from fun x hx => hmX x hx)
      (convex_hyperplane (innerₛₗ ℝ m).isLinear c) hx0X
  have hx0A : x0 X ∈ affineSpan ℝ (X : Set E) := convexHull_subset_affineSpan _ hx0X
  have hmV : ∀ v ∈ V X, ⟪m, v⟫ = 0 := by
    intro v hv
    unfold V vectorSpan at hv
    induction hv using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_vsub.1 hz
      rw [vsub_eq_sub, inner_sub_right, hmX a ha, hmX b hb, sub_self]
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul t a _ ha => rw [inner_smul_right, ha, mul_zero]
  -- the belief is strictly above the face
  have hmμ : c < ⟪m, μ⟫ := by
    refine lt_of_le_of_ne (hmM μ hμM) fun h => hμX ?_
    have hμA : μ ∈ convexHull ℝ (K.Ω : Set E) := hμM
    rw [Finset.convexHull_eq] at hμA
    obtain ⟨wt, hw0, hw1, hwμ⟩ := hμA
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hwμ
    have hsum : ∑ ω ∈ K.Ω, wt ω * (⟪m, ω⟫ - c) = 0 := by
      have : ⟪m, μ⟫ = ∑ ω ∈ K.Ω, wt ω * ⟪m, ω⟫ := by
        rw [← hwμ, inner_sum]
        simp [inner_smul_right]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, ← this, ← h]
      ring
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun ω hω =>
      mul_nonneg (hw0 ω hω) (sub_nonneg.2 (hmle ω hω))).1 hsum
    have hsupp : ∀ ω ∈ K.Ω, wt ω ≠ 0 → ω ∈ X := by
      intro ω hω hne
      by_contra hn
      rcases mul_eq_zero.1 (hzero ω hω) with h' | h'
      · exact hne h'
      · have := hmO ω hω hn; linarith
    refine convexHull_subset_affineSpan (𝕜 := ℝ) (X : Set E) ?_
    rw [← hwμ, ← Finset.sum_subset hXΩ (fun ω hω hn => by
      have : wt ω = 0 := by_contra fun hne => hn (hsupp ω hω hne)
      simp [this])]
    refine (convex_convexHull ℝ _).sum_mem (fun x hx => hw0 x (hXΩ hx)) ?_
      (fun x hx => subset_convexHull ℝ _ hx)
    rw [Finset.sum_subset hXΩ (fun ω hω hn => by
      exact by_contra fun hne => hn (hsupp ω hω hne)), hw1]
  -- the parameter of a price of `A_l`
  have hlevel : ∀ l z, InSlice X μ l z → ⟪m, z⟫ = c + l * (⟪m, μ⟫ - c) := by
    intro l z hz
    have := hmV _ hz
    rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_sub_right, hmx0] at this
    linarith
  have hμx0L : μ - x0 X ∈ K.L := K.VM_le_L (K.sub_mem_VM hμM hx0M)
  have hVL : V X ≤ K.L := (K.V_le_VM hXΩ).trans K.VM_le_L
  -- prices of the arc are above the face
  have hpos : ∀ l ∈ Icc a b, 0 < l := by
    intro l hl
    obtain ⟨hproj, hri⟩ := harc l hl
    have h1 := hlevel l _ hproj.1
    have hge := hmM _ (K.riM_ball hri).1
    have hne : ⟪m, ν l⟫ ≠ c := by
      intro heq
      obtain ⟨ε, hε, hmem⟩ := K.push hri hμM
      have := hmM _ hmem
      rw [inner_add_right, inner_smul_right, inner_sub_right, heq] at this
      nlinarith
    have : 0 < l * (⟪m, μ⟫ - c) := by
      have := lt_of_le_of_ne hge (Ne.symm hne)
      linarith
    exact pos_of_mul_pos_left this (by linarith)
  -- the parameters that have a witness
  set R : Set ℝ := {l | l ∈ Icc a b ∧ ∃ s, K.p s = ν l ∧ s - q ∈ K.Cone X ∧ s - q ∈ K.L}
    with hR
  have haR : a ∈ R :=
    ⟨left_mem_Icc.2 hab, q, hstart, by rw [sub_self]; intro x _ ω _; simp, by simp⟩
  have hRclosed : IsClosed R := by
    refine IsSeqClosed.isClosed fun ln l hmem hlim => ?_
    have hl : l ∈ Icc a b := isClosed_Icc.mem_of_tendsto hlim
      (Eventually.of_forall fun n => (hmem n).1)
    choose sn hsp hsc hsL using fun n => (hmem n).2
    obtain ⟨hproj, hri⟩ := harc l hl
    obtain ⟨σ, hσp, hσV, -⟩ := K.exists_state hXΩ hproj (K.riM_ri_domC hri)
    obtain ⟨r, hr, A, hco⟩ := K.coercive (K.riM_ri_domC hri) q
    set ν' : ℕ → E := fun n => ν l + (ln n - l) • (μ - x0 X) with hν'
    have hν'lim : Tendsto (fun n => ‖ν' n - ν l‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => (ln n - l) • (μ - x0 X)) atTop (𝓝 ((l - l) • (μ - x0 X))) :=
        (hlim.sub_const l).smul_const _
      rw [sub_self, zero_smul] at h1
      simpa [ν'] using h1.norm
    have hbound : ∀ᶠ n in atTop, sn n - q ∈ Metric.closedBall (0 : E) ((K.C q - A) / r) := by
      filter_upwards [hν'lim.eventually (eventually_le_nhds hr)] with n hn
      have h1 := hco _ (hsL n) (ν' n) hn
      rw [add_sub_cancel] at h1
      have h2 := K.grad_le (sn n) q
      rw [hsp] at h2
      have h3 : ⟪ν (ln n) - ν' n, sn n - q⟫ = 0 := by
        have hv : ν (ln n) - ν' n ∈ V X := by
          have := Submodule.sub_mem (V X) (harc _ (hmem n).1).1.1 hproj.1
          have e : ν (ln n) - ν' n = ν (ln n) - x0 X - ln n • (μ - x0 X)
              - (ν l - x0 X - l • (μ - x0 X)) := by
            simp only [ν']; module
          rwa [e]
        exact Submodule.inner_right_of_mem_orthogonal hv (K.cone_orth hXΩ (hsc n))
      rw [inner_sub_left, sub_eq_zero] at h3
      have h4 : ⟪ν (ln n), q - sn n⟫ = -⟪sn n - q, ν' n⟫ := by
        rw [← neg_sub (sn n) q, inner_neg_right, h3, real_inner_comm]
      rw [mem_closedBall_zero_iff, le_div_iff₀ hr]
      linarith
    obtain ⟨w, -, φ, hφ, hw⟩ := (isCompact_closedBall (0 : E) ((K.C q - A) / r)).tendsto_subseq'
      (x := fun n => sn n - q) hbound.frequently
    have hsn : Tendsto (fun n => sn (φ n)) atTop (𝓝 (q + w)) := by
      have := hw.const_add q
      simpa [Function.comp_def] using this
    have hqw : q + w - q = w := by abel
    have hcone : w ∈ K.Cone X := (K.isClosed_cone X).mem_of_tendsto hw
      (Eventually.of_forall fun n => hsc _)
    have hwL : w ∈ K.L := (Submodule.isClosed_of_finiteDimensional K.L).mem_of_tendsto hw
      (Eventually.of_forall fun n => hsL _)
    have hpn : Tendsto (fun n => ν (ln (φ n))) atTop (𝓝 (K.p (q + w))) := by
      have := (K.continuous_p.tendsto _).comp hsn
      simpa [Function.comp_def, hsp] using this
    have hslice : InSlice X μ l (K.p (q + w)) := by
      refine (Submodule.isClosed_of_finiteDimensional (V X)).mem_of_tendsto
        (f := fun n => ν (ln (φ n)) - x0 X - ln (φ n) • (μ - x0 X)) (b := atTop) ?_
        (Eventually.of_forall fun n => (harc _ (hmem _).1).1.1)
      exact (hpn.sub_const _).sub ((hlim.comp hφ.tendsto_atTop).smul_const _)
    have hνl : ν l = K.p (q + w) :=
      K.isProj_unique (by rw [hqw]; exact K.cone_orth hXΩ hcone) hslice hproj
    exact ⟨hl, q + w, hνl.symm, by rwa [hqw], by rwa [hqw]⟩
  have hRbdd : BddAbove R := ⟨b, fun l hl => hl.1.2⟩
  have htR : sSup R ∈ R := hRclosed.csSup_mem ⟨a, haR⟩ hRbdd
  set t := sSup R with ht
  by_cases htb : t = b
  · obtain ⟨-, s, hs, hc, -⟩ := htR
    exact ⟨s, htb ▸ hs, hc⟩
  exfalso
  have htlt : t < b := lt_of_le_of_ne htR.1.2 htb
  obtain ⟨hproj, hri⟩ := harc t htR.1
  have ht0 : 0 < t := hpos t htR.1
  set v1 := ν t with hv1
  have hv1M : v1 ∈ K.M := (K.riM_ball hri).1
  -- the witness for `t` with the largest product with `μ - x0`
  obtain ⟨s, ⟨hsp, hsc, hsL⟩, hsmax⟩ : ∃ s, (K.p s = v1 ∧ s - q ∈ K.Cone X ∧ s - q ∈ K.L) ∧
      ∀ s', K.p s' = v1 → s' - q ∈ K.Cone X → s' - q ∈ K.L →
        ⟪s' - q, μ - x0 X⟫ ≤ ⟪s - q, μ - x0 X⟫ := by
    obtain ⟨r, hr, A, hco⟩ := K.coercive (K.riM_ri_domC hri) q
    set S : Set E := {w | K.p (q + w) = v1 ∧ w ∈ K.Cone X ∧ w ∈ K.L} with hS
    have hclosed : IsClosed S :=
      (isClosed_eq (K.continuous_p.comp (continuous_const.add continuous_id))
        continuous_const).inter ((K.isClosed_cone X).inter
          (Submodule.isClosed_of_finiteDimensional K.L))
    have hbdd : S ⊆ Metric.closedBall 0 ((K.C q - A) / r) := by
      rintro w ⟨hp, -, hwL⟩
      have h1 := hco w hwL v1 (by simpa using hr.le)
      have h2 := K.grad_le (q + w) q
      rw [hp] at h2
      have e : q - (q + w) = -w := by abel
      rw [e, inner_neg_right, real_inner_comm] at h2
      rw [mem_closedBall_zero_iff, le_div_iff₀ hr]
      linarith
    have hne : S.Nonempty := by
      obtain ⟨-, s, hs, hc, hL⟩ := htR
      refine ⟨s - q, ?_, hc, hL⟩
      rw [add_sub_cancel]; exact hs
    obtain ⟨w, hw, hmax⟩ := ((isCompact_closedBall _ _).of_isClosed_subset hclosed
      hbdd).exists_isMaxOn hne
        (f := fun w => ⟪w, μ - x0 X⟫) (continuous_id.inner continuous_const).continuousOn
    have e : q + w - q = w := by abel
    refine ⟨q + w, ⟨hw.1, by rw [e]; exact hw.2.1, by rw [e]; exact hw.2.2⟩,
      fun s' hp' hc' hL' => ?_⟩
    rw [e]
    exact hmax (show s' - q ∈ S from ⟨by rw [add_sub_cancel]; exact hp', hc', hL'⟩)
  -- a nearby belief
  obtain ⟨e, he, hμ'⟩ : ∃ e > (0:ℝ), v1 + e • (v1 - x0 X) ∈ K.riM := by
    obtain ⟨r, hr, h⟩ := K.riM_near hri
    refine ⟨r / (‖v1 - x0 X‖ + 1), by positivity,
      h _ (Submodule.smul_mem _ _ (K.sub_mem_VM hv1M hx0M)) ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀
      (by positivity)]
    nlinarith [norm_nonneg (v1 - x0 X)]
  set μ' := v1 + e • (v1 - x0 X) with hμ'def
  have hμ'M : μ' ∈ K.M := (K.riM_ball hμ').1
  set α := (1 + e)⁻¹ with hα
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hv1mix : v1 = α • μ' + (1 - α) • x0 X := by
    have h1 : (1 + e) ≠ 0 := by positivity
    have h2 : (1 + e) • v1 = μ' + e • x0 X := by rw [hμ'def]; module
    have h3 : 1 - α = α * e := by rw [hα]; field_simp; ring
    rw [h3, mul_smul, ← smul_add, ← h2, hα, inv_smul_smul₀ h1]
  have hmμ' : c < ⟪m, μ'⟫ := by
    have h1 := hlevel t v1 hproj.1
    rw [hμ'def, inner_add_right, inner_smul_right, inner_sub_right, hmx0, h1]
    have : 0 < t * (⟪m, μ⟫ - c) := mul_pos ht0 (by linarith)
    nlinarith
  have hv1ne : v1 ≠ μ' := by
    intro h
    have h1 : e • (v1 - x0 X) = 0 := by
      have : v1 + e • (v1 - x0 X) = v1 + 0 := by rw [add_zero]; exact h.symm
      exact add_left_cancel this
    rcases smul_eq_zero.1 h1 with h2 | h2
    · exact he.ne' h2
    · have h3 := hlevel t v1 hproj.1
      rw [sub_eq_zero.1 h2, hmx0] at h3
      have : 0 < t * (⟪m, μ⟫ - c) := mul_pos ht0 (by linarith)
      linarith
  -- faces that do not contain `X` miss `v1`
  have hface : ∀ (Y : Finset E), Y ⊆ K.Ω → ∀ (n : E) (cY : ℝ), (∀ y ∈ Y, ⟪n, y⟫ = cY) →
      (∀ ω ∈ K.Ω, cY ≤ ⟪n, ω⟫) → (∀ ω ∈ K.Ω, ω ∉ Y → cY < ⟪n, ω⟫) → ¬ X ⊆ Y →
      (∃ ω ∈ K.Ω, ω ∉ Y) → v1 ∉ convexHull ℝ (insert μ' (Y : Set E)) := by
    intro Y hYΩ n cY hnY hnle hnlt hXY ⟨ω0, hω0, hω0Y⟩ hmem
    have hnμ' : cY < ⟪n, μ'⟫ := by
      obtain ⟨ε, hε, hz⟩ := K.push hμ' (subset_convexHull ℝ _ (show ω0 ∈ (K.Ω : Set E) from hω0))
      have h1 : cY ≤ ⟪n, μ' + ε • (μ' - ω0)⟫ :=
        convexHull_min (show (K.Ω : Set E) ⊆ {z | cY ≤ ⟪n, z⟫} from fun ω hω => hnle ω hω)
          (convex_halfSpace_ge (innerₛₗ ℝ n).isLinear cY) hz
      rw [inner_add_right, inner_smul_right, inner_sub_right] at h1
      have h2 := hnlt ω0 hω0 hω0Y
      by_contra h
      have h3 : ε * (⟪n, μ'⟫ - ⟪n, ω0⟫) < 0 :=
        mul_neg_of_pos_of_neg hε (by linarith [not_lt.1 h])
      linarith [not_lt.1 h]
    rcases Y.eq_empty_or_nonempty with rfl | hYne
    · rw [Finset.coe_empty, insert_empty_eq, convexHull_singleton] at hmem
      exact hv1ne hmem
    rw [convexHull_insert (by exact_mod_cast hYne), convexJoin_singleton_left] at hmem
    simp only [mem_iUnion] at hmem
    obtain ⟨y, hy, hseg⟩ := hmem
    obtain ⟨β, β', hβ, hβ', hββ, hv⟩ := hseg
    have hβ'eq : β' = 1 - β := by linarith
    subst hβ'eq
    have hny : ⟪n, y⟫ = cY :=
      convexHull_min (show (Y : Set E) ⊆ {z | ⟪n, z⟫ = cY} from fun x hx => hnY x hx)
        (convex_hyperplane (innerₛₗ ℝ n).isLinear cY) hy
    have hmy : c ≤ ⟪m, y⟫ := hmM y (convexHull_mono (by exact_mod_cast hYΩ) hy)
    have hnx0 : cY < ⟪n, x0 X⟫ := by
      obtain ⟨x, hxX, hxY⟩ := Finset.not_subset.1 hXY
      have e1 : ⟪n, x0 X⟫ = ∑ z ∈ X, (X.card : ℝ)⁻¹ * ⟪n, z⟫ := by
        unfold x0
        rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
          (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ X hXne), inner_sum]
        simp [inner_smul_right]
      have e2 : cY = ∑ z ∈ X, (X.card : ℝ)⁻¹ * cY := by
        have : (X.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hXne).ne'
        rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel_left₀ this]
      have hc : (0:ℝ) < (X.card : ℝ)⁻¹ := by
        exact inv_pos.2 (by exact_mod_cast Finset.card_pos.2 hXne)
      rw [e1]
      refine lt_of_eq_of_lt e2 (Finset.sum_lt_sum (fun z hz => ?_) ⟨x, hxX, ?_⟩)
      · exact mul_le_mul_of_nonneg_left (hnle z (hXΩ hz)) hc.le
      · exact mul_lt_mul_of_pos_left (hnlt x (hXΩ hxX) hxY) hc
    have hn := congrArg (fun z => ⟪n, z⟫) (hv.trans hv1mix)
    have hm := congrArg (fun z => ⟪m, z⟫) (hv.trans hv1mix)
    simp only [inner_add_right, inner_smul_right, hny, hmx0] at hn hm
    have h1 : (β - α) * (⟪n, μ'⟫ - cY) = (1 - α) * (⟪n, x0 X⟫ - cY) := by linear_combination hn
    have h2 : 0 < β - α := by
      have : 0 < (β - α) * (⟪n, μ'⟫ - cY) := by
        rw [h1]; exact mul_pos (by linarith) (by linarith)
      exact pos_of_mul_pos_left this (by linarith)
    have h3 : (β - α) * (⟪m, μ'⟫ - c) ≤ 0 := by
      have := mul_le_mul_of_nonneg_left hmy (show (0:ℝ) ≤ 1 - β by linarith)
      linarith
    exact absurd h3 (not_le.2 (mul_pos h2 (by linarith)))
  -- the first trader
  set m1 := K.VM.starProjection m with hm1
  have hm1V : m1 ∈ K.VM := Submodule.starProjection_apply_mem _ _
  have hm1eq : ∀ y z, y ∈ K.M → z ∈ K.M → ⟪m1, y - z⟫ = ⟪m, y - z⟫ := by
    intro y z hy hz
    have h := Submodule.inner_left_of_mem_orthogonal (K.sub_mem_VM hy hz)
      (Submodule.sub_starProjection_mem_orthogonal (K := K.VM) m)
    rw [inner_sub_left, ← hm1] at h
    linarith
  obtain ⟨q0, δ, k, hδ, hkW, hq0, hpq0⟩ : ∃ (q0 : E) (δ : ℝ) (k : E), 0 < δ ∧ k ∈ K.VMᗮ ∧ q0 = s - δ • m1 + k ∧
      K.p q0 ∈ K.riM := by
    set W := K.VMᗮ ⊓ K.L with hW
    obtain ⟨r, hr, A, hco⟩ := K.coercive (K.riM_ri_domC hri) s
    set δ : ℕ → ℝ := fun n => 1 / (n + 1) with hδdef
    have hδpos : ∀ n, 0 < δ n := fun n => by positivity
    have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hex : ∀ n, ∃ k ∈ W, ∀ k' ∈ W, K.C (s - δ n • m1 + k) - ⟪k, v1⟫
        ≤ K.C (s - δ n • m1 + k') - ⟪k', v1⟫ := fun n =>
      K.exists_min (K.riM_ri_domC hri) _ inf_le_right
    choose k hkW hkmin using hex
    have hm1L : m1 ∈ K.L := K.VM_le_L hm1V
    set g : ℝ → ℝ := fun d => K.C (s - d • m1) - A - ⟪-(d • m1), v1⟫ with hg
    have hgc : Continuous g :=
      ((K.continuous_C.comp (continuous_const.sub (continuous_id.smul continuous_const))).sub
        continuous_const).sub ((continuous_id.smul continuous_const).neg.inner continuous_const)
    have hbound : ∀ᶠ n in atTop, k n ∈ Metric.closedBall (0 : E) ((g 0 + 1) / r + ‖m1‖) := by
      have hg' : Tendsto (fun n => g (δ n)) atTop (𝓝 (g 0)) := (hgc.tendsto 0).comp hδ0
      filter_upwards [hg'.eventually (eventually_le_nhds (lt_add_one _)),
        hδ0.eventually (eventually_le_nhds zero_lt_one)] with n hn hn1
      have h1 := hco (k n - δ n • m1)
        (Submodule.sub_mem _ (hkW n).2 (Submodule.smul_mem _ _ hm1L)) v1 (by simpa using hr.le)
      have e1 : s + (k n - δ n • m1) = s - δ n • m1 + k n := by abel
      have h2 := hkmin n 0 (zero_mem _)
      rw [add_zero, inner_zero_left, sub_zero] at h2
      have e2 : ⟪k n - δ n • m1, v1⟫ = ⟪k n, v1⟫ + ⟪-(δ n • m1), v1⟫ := by
        rw [← inner_add_left, ← sub_eq_add_neg]
      rw [e1, e2] at h1
      have h3 : r * ‖k n - δ n • m1‖ ≤ g 0 + 1 := by
        refine le_trans ?_ hn
        simp only [g]
        linarith
      have h4 : ‖k n‖ ≤ ‖k n - δ n • m1‖ + ‖m1‖ := by
        have h5 := norm_add_le (k n - δ n • m1) (δ n • m1)
        rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg (hδpos n).le] at h5
        have := mul_le_of_le_one_left (norm_nonneg m1) hn1
        linarith
      have h6 : ‖k n - δ n • m1‖ ≤ (g 0 + 1) / r := by
        rw [le_div_iff₀ hr]; linarith
      rw [mem_closedBall_zero_iff]
      linarith
    obtain ⟨kl, -, φ, hφ, hkl⟩ :=
      (isCompact_closedBall (0 : E) ((g 0 + 1) / r + ‖m1‖)).tendsto_subseq' (x := k)
        hbound.frequently
    have hklW : kl ∈ W := (Submodule.isClosed_of_finiteDimensional W).mem_of_tendsto hkl
      (Eventually.of_forall fun n => hkW _)
    have hqlim : Tendsto (fun n => s - δ (φ n) • m1 + k (φ n)) atTop (𝓝 (s + kl)) := by
      have h1 := (tendsto_const_nhds (x := s)).sub
        ((hδ0.comp hφ.tendsto_atTop).smul_const m1)
      rw [zero_smul, sub_zero] at h1
      exact h1.add hkl
    have hlimmin : K.C (s + kl) - ⟪kl, v1⟫ ≤ K.C s := by
      have h0 : Tendsto (fun n => K.C (s - δ (φ n) • m1)) atTop (𝓝 (K.C s)) := by
        have h1 := (tendsto_const_nhds (x := s)).sub
          ((hδ0.comp hφ.tendsto_atTop).smul_const m1)
        rw [zero_smul, sub_zero] at h1
        exact (K.continuous_C.tendsto s).comp h1
      refine le_of_tendsto_of_tendsto' (((K.continuous_C.tendsto _).comp hqlim).sub
        (hkl.inner tendsto_const_nhds)) h0 fun n => ?_
      have h2 := hkmin (φ n) 0 (zero_mem _)
      rwa [add_zero, inner_zero_left, sub_zero] at h2
    have hpkl : K.p (s + kl) = v1 := by
      have hv1d : v1 ∈ domC K.C := K.M_subset_domC hv1M
      refine (K.eq_p_of_conj hv1d ?_).symm
      rw [← hsp, K.conj_p, hsp, inner_add_left]
      linarith
    have hplim : Tendsto (fun n => K.p (s - δ (φ n) • m1 + k (φ n))) atTop (𝓝 v1) := by
      rw [← hpkl]
      exact (K.continuous_p.tendsto _).comp hqlim
    have hgrad : ∀ n, K.p (s - δ n • m1 + k n) - v1 ∈ K.VM := by
      intro n
      have horth : K.p (s - δ n • m1 + k n) - v1 ∈ Wᗮ :=
        (Submodule.mem_orthogonal' _ _).2 (K.min_grad (hkW n) (hkmin n))
      have hL : K.p (s - δ n • m1 + k n) - v1 ∈ K.L :=
        K.sub_mem_L (K.p_mem_domC _) (K.M_subset_domC hv1M)
      set d := K.p (s - δ n • m1 + k n) - v1 with hd
      have h1 : d - K.VM.starProjection d ∈ W :=
        ⟨Submodule.sub_starProjection_mem_orthogonal _,
          Submodule.sub_mem _ hL (K.VM_le_L (Submodule.starProjection_apply_mem _ _))⟩
      have h2 : ⟪d, d - K.VM.starProjection d⟫ = 0 :=
        Submodule.inner_left_of_mem_orthogonal h1 horth
      have h3 : ⟪K.VM.starProjection d, d - K.VM.starProjection d⟫ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ _)
          (Submodule.sub_starProjection_mem_orthogonal _)
      have h4 : ⟪d - K.VM.starProjection d, d - K.VM.starProjection d⟫ = 0 := by
        rw [inner_sub_left, h2, h3, sub_zero]
      rw [sub_eq_zero.1 (inner_self_eq_zero.1 h4)]
      exact Submodule.starProjection_apply_mem _ _
    obtain ⟨ρ, hρ, hnear⟩ := K.riM_near hri
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 hplim ρ hρ).exists
    rw [dist_eq_norm] at hn
    refine ⟨_, δ (φ n), k (φ n), hδpos _, (hkW _).1, rfl, ?_⟩
    have := hnear _ (hgrad (φ n)) hn
    rwa [add_sub_cancel] at this
  -- losses of the first move
  have hdiff : ∀ y z, y ∈ K.M → z ∈ K.M →
      K.U s y q0 - K.U s z q0 = δ * ⟪m, y - z⟫ := by
    intro y z hy hz
    have hk : ⟪k, y - z⟫ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (K.sub_mem_VM hy hz) hkW
    have e1 : s - q0 = δ • m1 - k := by rw [hq0]; abel
    have : K.U s y q0 - K.U s z q0 = ⟪s - q0, y - z⟫ := by
      unfold U; rw [inner_sub_right]; ring
    rw [this, e1, inner_sub_left, real_inner_smul_left, hm1eq y z hy hz, hk, sub_zero]
  have hmemM : ∀ ω ∈ K.Ω, ω ∈ K.M := fun ω hω => subset_convexHull ℝ _ hω
  obtain ⟨xa, hxa⟩ := hXne
  set B1 := -(K.U s xa q0) with hB1
  have htight : ∀ x ∈ X, K.U s x q0 = -B1 := by
    intro x hx
    have := hdiff x xa (hmemM x (hXΩ hx)) (hmemM xa (hXΩ hxa))
    rw [inner_sub_right, hmX x hx, hmX xa hxa, sub_self, mul_zero] at this
    rw [hB1]; linarith
  have hstrict : ∀ ω ∈ K.Ω, ω ∉ X → -B1 < K.U s ω q0 := by
    intro ω hω hn
    have h1 := hdiff ω xa (hmemM ω hω) (hmemM xa (hXΩ hxa))
    rw [inner_sub_right, hmX xa hxa] at h1
    have h2 := mul_pos hδ (sub_pos.2 (hmO ω hω hn))
    rw [hB1]; linarith
  have hfeas : K.Feasible q0 B1 s := by
    intro ω hω
    by_cases h : ω ∈ X
    · exact (htight ω h).ge
    · exact (hstrict ω hω h).le
  have hB10 : 0 ≤ B1 := by
    have h1 : -B1 ≤ K.U s (K.p q0) q0 :=
      K.le_U_of_mem_convexHull (fun ω hω => hfeas ω hω) (K.riM_ball hpq0).1
    have h2 := K.U_le_price s q0 q0
    have h3 : K.U q0 (K.p q0) q0 = 0 := by simp [U]
    linarith
  have hfirst : K.Choice μ' q0 B1 s :=
    K.choice_of_tight (T := (X : Set E)) hfeas (fun x hx => htight x hx) (by exact_mod_cast hXΩ)
      hx0X hα0 hα1.le (by rw [hsp]; exact hv1mix)
  have harb : K.ArbFree μ' q0 := K.arbFree_of_ri hμ'M hpq0
  -- the second trader
  set B2 : ℕ → ℝ := fun n => 1 / (n + 1) with hB2def
  have hB2pos : ∀ n, 0 < B2 n := fun n => by positivity
  have hB20 : Tendsto B2 atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose q2 hq2 hq2L using fun n => K.exists_choice hμ'M hri hsp (hB2pos n).le
  -- its price tends to `v1`
  have hp2 : Tendsto (fun n => K.p (q2 n)) atTop (𝓝 v1) := by
    obtain ⟨r, hr, A, hco⟩ := K.coercive (K.riM_ri_domC hri) s
    have hD : ∀ n, K.C (q2 n) - K.C s - ⟪q2 n - s, v1⟫ ≤ B2 n := by
      intro n
      have h1 : -(B2 n) ≤ K.U (q2 n) v1 s :=
        K.le_U_of_mem_convexHull (fun ω hω => (hq2 n).1 ω hω) hv1M
      unfold U at h1
      linarith
    have hbound : ∀ n, q2 n - s ∈ Metric.closedBall (0 : E) ((1 + K.C s - A) / r) := by
      intro n
      have h1 := hco _ (hq2L n) v1 (by simpa using hr.le)
      rw [add_sub_cancel] at h1
      have h2 := hD n
      have h3 : B2 n ≤ 1 := by
        simp only [B2]
        rw [div_le_one (by positivity)]
        have : (0:ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      rw [mem_closedBall_zero_iff, le_div_iff₀ hr]
      linarith
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨w, -, φ, hφ, hw⟩ :=
      (isCompact_closedBall (0 : E) ((1 + K.C s - A) / r)).tendsto_subseq
        (x := fun n => q2 (ns n) - s) (fun n => hbound _)
    refine ⟨φ, ?_⟩
    have hqlim : Tendsto (fun n => q2 (ns (φ n))) atTop (𝓝 (s + w)) := by
      have := hw.const_add s
      simpa [Function.comp_def] using this
    have hle : K.C (s + w) - K.C s - ⟪s + w - s, v1⟫ ≤ 0 :=
      le_of_tendsto_of_tendsto' ((((K.continuous_C.tendsto _).comp hqlim).sub_const _).sub
        ((hqlim.sub_const s).inner tendsto_const_nhds))
        (hB20.comp (hns.comp hφ.tendsto_atTop)) fun n => hD _
    have hpw : K.p (s + w) = v1 := by
      refine (K.eq_p_of_conj (K.M_subset_domC hv1M) ?_).symm
      rw [← hsp, K.conj_p, hsp]
      rw [add_sub_cancel_left] at hle
      rw [inner_add_left]
      linarith
    rw [← hpw]
    exact (K.continuous_p.tendsto _).comp hqlim
  -- it avoids the faces that do not contain `X`
  have havoid : ∀ᶠ n in atTop, ∀ Y ∈ K.Ω.powerset,
      v1 ∉ convexHull ℝ (insert μ' (Y : Set E)) →
      K.p (q2 n) ∉ convexHull ℝ (insert μ' (Y : Set E)) := by
    rw [Finset.eventually_all]
    intro Y _
    by_cases h : v1 ∈ convexHull ℝ (insert μ' (Y : Set E))
    · exact Eventually.of_forall fun n h' => (h' h).elim
    have hcl : IsClosed (convexHull ℝ (insert μ' (Y : Set E))) :=
      (Y.finite_toSet.insert μ').isClosed_convexHull (𝕜 := ℝ)
    filter_upwards [hp2.eventually (hcl.isOpen_compl.mem_nhds h)] with n hn _
    exact hn
  -- the parameter of its price
  set lam : ℝ → ℝ := fun y => (y - c) / (⟪m, μ⟫ - c) with hlam
  have hlev : ∀ᶠ n in atTop, lam ⟪m, K.p (q2 n)⟫ < b := by
    have h1 : Tendsto (fun n => lam ⟪m, K.p (q2 n)⟫) atTop (𝓝 (lam ⟪m, v1⟫)) :=
      ((tendsto_const_nhds.inner hp2).sub_const c).div_const _
    have h2 : lam ⟪m, v1⟫ = t := by
      simp only [lam]
      rw [hlevel t v1 hproj.1, add_sub_cancel_left,
        mul_div_cancel_right₀ _ (sub_pos.2 hmμ).ne']
    rw [h2] at h1
    exact h1.eventually (eventually_lt_nhds htlt)
  obtain ⟨n, hav, hlt⟩ := (havoid.and hlev).exists
  set q' := q2 n with hq'
  set v2 := K.p q' with hv2
  have hsecond : K.Choice μ' s (B2 n) q' := hq2 n
  have hboth : K.Choice μ' q0 (B1 + B2 n) q' :=
    hadd μ' hμ' q0 hpq0 harb B1 (B2 n) hB10 (hB2pos n).le s q' hfirst hsecond
  -- the combined move: its tight outcomes lie in `X`
  classical
  set Z := K.Ω.filter (fun ω => K.U q' ω q0 = -(B1 + B2 n)) with hZ
  have hZX : Z ⊆ X := by
    intro ω hω
    obtain ⟨hωΩ, hωt⟩ := Finset.mem_filter.1 hω
    by_contra hn
    have h1 := hstrict ω hωΩ hn
    have h2 := hsecond.1 ω hωΩ
    have h3 : K.U q' ω q0 = K.U q' ω s + K.U s ω q0 := by
      unfold U; simp only [inner_sub_left]; ring
    linarith
  have hv2Z : v2 ∈ convexHull ℝ (insert μ' (Z : Set E)) := by
    have := K.price_mem_of_choice hboth
    have e : {ω | ω ∈ K.Ω ∧ K.U q' ω q0 = -(B1 + B2 n)} = (Z : Set E) := by
      ext ω; simp [Z]
    rwa [e] at this
  have hv2X : v2 ∈ convexHull ℝ (insert μ' (X : Set E)) :=
    convexHull_mono (insert_subset_insert (by exact_mod_cast hZX)) hv2Z
  -- the second move lies in the cone of `X`
  set Y := K.Ω.filter (fun ω => K.U q' ω s = -(B2 n)) with hY
  have hv2Y : v2 ∈ convexHull ℝ (insert μ' (Y : Set E)) := by
    have := K.price_mem_of_choice hsecond
    have e : {ω | ω ∈ K.Ω ∧ K.U q' ω s = -(B2 n)} = (Y : Set E) := by
      ext ω; simp [Y]
    rwa [e] at this
  have hUd : ∀ y z : E, K.U q' y s - K.U q' z s = ⟪q' - s, y⟫ - ⟪q' - s, z⟫ := by
    intro y z; unfold U; ring
  have hcone : q' - s ∈ K.Cone X := by
    intro x hx ω hω
    have h0 := hUd x ω
    have hω' := hsecond.1 ω hω
    by_cases hXY : X ⊆ Y
    · have := (Finset.mem_filter.1 (hXY hx)).2
      linarith
    by_cases hall : ∃ ω ∈ K.Ω, ω ∉ Y
    · exfalso
      obtain ⟨ω0, hω0, hω0Y⟩ := hall
      set cY := ⟪q' - s, ω0⟫ - K.U q' ω0 s - B2 n with hcY
      have hval : ∀ ω ∈ K.Ω, ⟪q' - s, ω⟫ - cY = K.U q' ω s + B2 n := by
        intro ω _
        have := hUd ω ω0
        rw [hcY]; linarith
      refine hav Y (Finset.mem_powerset.2 (Finset.filter_subset _ _))
        (hface Y (Finset.filter_subset _ _) (q' - s) cY ?_ ?_ ?_ hXY ⟨ω0, hω0, hω0Y⟩) hv2Y
      · intro y hy
        obtain ⟨hyΩ, hyt⟩ := Finset.mem_filter.1 hy
        have := hval y hyΩ
        linarith
      · intro ω hω
        have := hval ω hω
        have := hsecond.1 ω hω
        linarith
      · intro ω hω hn
        have h1 := hval ω hω
        have h2 : -(B2 n) < K.U q' ω s := lt_of_le_of_ne (hsecond.1 ω hω)
          (fun h => hn (Finset.mem_filter.2 ⟨hω, h.symm⟩))
        linarith
    · push Not at hall
      have h1 := (Finset.mem_filter.1 (hall x (hXΩ hx))).2
      have h2 := (Finset.mem_filter.1 (hall ω hω)).2
      linarith
  have hcq : q' - q ∈ K.Cone X := by
    have := K.cone_add hcone hsc
    rwa [sub_add_sub_cancel] at this
  have hqL : q' - q ∈ K.L := by
    have := Submodule.add_mem _ (hq2L n) hsL
    rwa [sub_add_sub_cancel] at this
  -- its price is on the perpendicular, strictly further
  obtain ⟨α2, l2, hl2⟩ : ∃ α2 l2 : ℝ, InSlice X μ l2 v2 ∧ α2 = α2 := by
    rw [convexHull_insert ⟨xa, by exact_mod_cast hxa⟩, convexJoin_singleton_left] at hv2X
    simp only [mem_iUnion] at hv2X
    obtain ⟨y, hy, β, β', hβ, hβ', hββ, hv⟩ := hv2X
    refine ⟨0, β * (1 + e) * t, ?_, rfl⟩
    have hyV : y - x0 X ∈ V X := by
      have h1 := convexHull_subset_affineSpan (𝕜 := ℝ) (X : Set E) hy
      have := AffineSubspace.vsub_mem_direction h1 hx0A
      rwa [direction_affineSpan] at this
    have hβ'eq : β' = 1 - β := by linarith
    have hw := hproj.1
    unfold InSlice at hw ⊢
    have e1 : v2 - x0 X - (β * (1 + e) * t) • (μ - x0 X)
        = (β * (1 + e)) • (v1 - x0 X - t • (μ - x0 X)) + β' • (y - x0 X) := by
      rw [← hv, hμ'def, hβ'eq]; module
    rw [e1]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hw) (Submodule.smul_mem _ _ hyV)
  replace hl2 := hl2.1
  have hl2lam : l2 = lam ⟪m, v2⟫ := by
    simp only [lam]
    rw [hlevel l2 v2 hl2, add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_pos.2 hmμ).ne']
  -- the second trader gains
  have hgain : 0 < K.U q' μ' s := by
    have h1 := eventually_gt_of_deriv_pos (f' := ⟪μ' - v1, μ' - v1⟫)
      (f := fun τ => K.U (s + τ • (μ' - v1)) μ' s) (by
        have := K.hasDerivAt_U s (μ' - v1) μ' s
        rwa [hsp] at this)
      (real_inner_self_pos.2 (sub_ne_zero.2 hv1ne.symm))
    have h2 : ∀ᶠ τ in 𝓝[>] (0:ℝ), K.Feasible s (B2 n) (s + τ • (μ' - v1)) := by
      unfold Feasible
      rw [Finset.eventually_all]
      intro ω _
      have hc := (K.hasDerivAt_U s (μ' - v1) ω s).continuousAt.tendsto
      have h0 : K.U (s + (0:ℝ) • (μ' - v1)) ω s = 0 := by simp [U]
      rw [h0] at hc
      filter_upwards [(hc.mono_left nhdsWithin_le_nhds).eventually
        (eventually_gt_nhds (show -(B2 n) < 0 by linarith [hB2pos n]))] with τ hτ
      exact hτ.le
    obtain ⟨τ, h3, h4⟩ := (h1.and h2).exists
    have h5 : K.U (s + (0:ℝ) • (μ' - v1)) μ' s = 0 := by simp [U]
    rw [h5] at h3
    exact h3.trans_le (hsecond.2 _ h4)
  have hsq : ⟪q' - s, μ' - v1⟫ = e * t * ⟪q' - s, μ - x0 X⟫ := by
    have h1 : ⟪q' - s, v1 - x0 X - t • (μ - x0 X)⟫ = 0 :=
      Submodule.inner_left_of_mem_orthogonal hproj.1 (K.cone_orth hXΩ hcone)
    rw [inner_sub_right, inner_smul_right, sub_eq_zero] at h1
    have h2 : μ' - v1 = e • (v1 - x0 X) := by rw [hμ'def]; abel
    rw [h2, inner_smul_right, h1]; ring
  have hprod : 0 < ⟪q' - s, μ - x0 X⟫ := by
    have h1 := K.grad_le s q'
    rw [hsp] at h1
    have h2 : K.U q' μ' s ≤ ⟪q' - s, μ' - v1⟫ := by
      have h3 : ⟪v1, q' - s⟫ = ⟪q' - s, v1⟫ := real_inner_comm _ _
      unfold U
      rw [inner_sub_right]; linarith
    rw [hsq] at h2
    have h4 := hgain.trans_le h2
    exact pos_of_mul_pos_right h4 (mul_pos he ht0).le
  have hqs : q' - q - (s - q) = q' - s := by abel
  have hv2ne : v2 ≠ v1 := by
    intro h
    have h1 := hsmax q' h hcq hqL
    have h2 : ⟪q' - q, μ - x0 X⟫ = ⟪s - q, μ - x0 X⟫ + ⟪q' - s, μ - x0 X⟫ := by
      rw [← inner_add_left]; congr 1; abel
    linarith
  have hmono : 0 ≤ ⟪q' - s, v2 - v1⟫ := by
    have h1 := K.grad_le s q'
    have h2 := K.grad_le q' s
    rw [hsp] at h1
    rw [← neg_sub q' s, inner_neg_right, ← hv2] at h2
    rw [inner_sub_right, real_inner_comm v2, real_inner_comm v1]
    linarith
  have hdiffv : ⟪q' - s, v2 - v1⟫ = (l2 - t) * ⟪q' - s, μ - x0 X⟫ := by
    have h1 : ⟪q' - s, v1 - x0 X - t • (μ - x0 X)⟫ = 0 :=
      Submodule.inner_left_of_mem_orthogonal hproj.1 (K.cone_orth hXΩ hcone)
    have h2 : ⟪q' - s, v2 - x0 X - l2 • (μ - x0 X)⟫ = 0 :=
      Submodule.inner_left_of_mem_orthogonal hl2 (K.cone_orth hXΩ hcone)
    have e1 : v2 - v1 = (v2 - x0 X - l2 • (μ - x0 X)) - (v1 - x0 X - t • (μ - x0 X))
        + (l2 - t) • (μ - x0 X) := by module
    rw [e1, inner_add_right, inner_sub_right, h1, h2, inner_smul_right]; ring
  have horth : q' - q ∈ (V X)ᗮ := K.cone_orth hXΩ hcq
  have hl2t : t < l2 := by
    rw [hdiffv] at hmono
    have h1 : 0 ≤ l2 - t := nonneg_of_mul_nonneg_left hmono hprod
    refine lt_of_le_of_ne (by linarith) fun h => hv2ne ?_
    exact (K.isProj_unique horth (h ▸ hl2) hproj).symm
  have hl2b : l2 ∈ Icc a b := ⟨htR.1.1.trans hl2t.le, by rw [hl2lam]; exact hlt.le⟩
  have hν2 : ν l2 = v2 := K.isProj_unique horth hl2 (harc l2 hl2b).1
  have hl2R : l2 ∈ R := ⟨hl2b, q', hν2.symm, hcq, hqL⟩
  exact absurd (le_csSup hRbdd hl2R) (not_le.2 hl2t)

/-- Theorem 1: budget additivity implies acute angles along every arc in `ri M`. -/
theorem acuteAnglesRI_of_additiveRI (hadd : K.AdditiveRI) {X : Finset E} (hX : K.IsFace X)
    (hXne : X.Nonempty) : K.AcuteAnglesRI X :=
  fun _ hμ hμX _ _ _ hab _ harc hstart => K.necessity_arc hadd hX hXne hμ hμX hab harc hstart

/-- Theorem 1 from Definition 3.7 on `M̃`. -/
theorem acuteAnglesRI_of_additive (hadd : K.AdditiveOn K.Mtilde) {X : Finset E}
    (hX : K.IsFace X) (hXne : X.Nonempty) : K.AcuteAnglesRI X :=
  K.acuteAnglesRI_of_additiveRI (K.additiveRI_of_additiveOn K.riM_subset_Mtilde hadd) hX hXne

/-! ## When every printed pair is joined by an arc in `ri M`

For log-partition costs (LMSR included) the article has `dom C* = M` and the perpendiculars stay
in `ri M`. Here it is a named hypothesis,
`ArcsStayInside`; it is proved further down for prices in `ri M` (`arcsStayInside_of_price_mem`),
and so for log-partition costs. -/

def ArcsStayInside (X : Finset E) : Prop :=
  ∀ μ ∈ K.Mtilde, μ ∉ affineSpan ℝ (X : Set E) → ∀ q, K.p q ∈ K.Mtilde →
    ∀ a l : ℝ, K.IsProj X μ q a (K.p q) → a ≤ l → ∀ ν, K.IsProj X μ q l ν →
      ν ∈ intrinsicInterior ℝ (domC K.C) →
        ∃ γ : ℝ → E, γ a = K.p q ∧ γ l = ν ∧
          ∀ t ∈ Icc a l, K.IsProj X μ q t (γ t) ∧ γ t ∈ K.riM

/-- Under `ArcsStayInside`, budget additivity implies Definition 5.1 as printed. -/
theorem acuteAngles_of_additive (hadd : K.AdditiveOn K.Mtilde) {X : Finset E} (hX : K.IsFace X)
    (hXne : X.Nonempty) (harcs : K.ArcsStayInside X) : K.AcuteAngles X := by
  intro μ hμ hμX q hq a l ha hal ν hν hri
  obtain ⟨γ, hγa, hγl, hγ⟩ := harcs μ hμ hμX q hq a l ha hal ν hν hri
  have hμM : μ ∈ K.M := by
    unfold Mtilde at hμ
    split_ifs at hμ
    · exact hμ
    · exact intrinsicInterior_subset hμ
  have := K.acuteAnglesRI_of_additive hadd hX hXne μ hμM hμX q a l hal γ hγ hγa.symm
  rwa [hγl] at this

/-! ## Costs whose prices all lie in `ri M` -/

lemma convex_riM : Convex ℝ K.riM := by
  intro x hx y hy a b ha hb hab
  have hM : Convex ℝ K.M := convex_convexHull ℝ _
  rcases ha.eq_or_lt with h | h
  · subst h
    rw [zero_add] at hab
    subst hab
    simpa using hy
  rcases hb.eq_or_lt with h' | h'
  · subst h'
    rw [add_zero] at hab
    subst hab
    simpa using hx
  have hyc : y ∈ intrinsicClosure ℝ K.M := subset_intrinsicClosure (intrinsicInterior_subset hy)
  exact hM.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx hyc
    ⟨a, b, h, h', hab, rfl⟩

/-- If every price lies in `ri M`, the arcs that Definition 5.1 asks about stay in `ri M`. -/
theorem arcsStayInside_of_price_mem (hp : ∀ q, K.p q ∈ K.riM) {X : Finset E} (hX : K.IsFace X) :
    K.ArcsStayInside X := by
  intro μ _ _ q _ a l ha hal ν hν hri
  have hXΩ := hX.1
  have hνM : ν ∈ K.riM := by
    obtain ⟨s, hs, -⟩ := K.exists_state hXΩ hν hri
    rw [← hs]; exact hp s
  have hex : ∀ t ∈ Icc a l, ∃ y, K.IsProj X μ q t y ∧ y ∈ K.riM := by
    intro t ht
    obtain ⟨θ, hθ0, hθ1, rfl⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ t = (1 - θ) * a + θ * l := by
      rcases hal.eq_or_lt with h | h
      · refine ⟨0, le_rfl, zero_le_one, ?_⟩
        have := ht.1; have := ht.2
        linarith
      have h' : 0 < l - a := by linarith
      refine ⟨(t - a) / (l - a), div_nonneg (by linarith [ht.1]) h'.le,
        (div_le_one h').2 (by linarith [ht.2]), ?_⟩
      field_simp
      ring
    set y := (1 - θ) • K.p q + θ • ν with hy
    have hyM : y ∈ K.riM := K.convex_riM (hp q) hνM (by linarith) hθ0 (by ring)
    have hslice : InSlice X μ ((1 - θ) * a + θ * l) y := by
      have h1 := Submodule.smul_mem (V X) (1 - θ) ha.1
      have h2 := Submodule.smul_mem (V X) θ hν.1
      have e : y - x0 X - ((1 - θ) * a + θ * l) • (μ - x0 X)
          = (1 - θ) • (K.p q - x0 X - a • (μ - x0 X)) + θ • (ν - x0 X - l • (μ - x0 X)) := by
        rw [hy]; module
      unfold InSlice
      rw [e]
      exact Submodule.add_mem _ h1 h2
    obtain ⟨s, hs1, -, hs2, -⟩ := K.exists_state_slice hXΩ (q := q) hslice (K.riM_ri_domC hyM)
    exact ⟨K.p s, K.isProj_of_state hs2 hs1, hp s⟩
  classical
  refine ⟨fun t => if t = l then ν else if t = a then K.p q else
    if h : ∃ y, K.IsProj X μ q t y ∧ y ∈ K.riM then h.choose else 0, ?_, ?_, ?_⟩
  · dsimp only
    by_cases h : a = l
    · rw [if_pos h]
      subst h
      obtain ⟨s, hs, hs2, -⟩ := K.exists_state hXΩ hν hri
      have := K.isProj_unique (s := s) hs2 (by rw [hs]; exact hν.1) ha
      rw [this, hs]
    · rw [if_neg h, if_pos rfl]
  · exact if_pos rfl
  · intro t ht
    dsimp only
    split_ifs with h1 h2 h3
    · subst h1; exact ⟨hν, hνM⟩
    · subst h2; exact ⟨ha, hp q⟩
    · exact h3.choose_spec
    · exact (h3 (hex t ht)).elim

/-- Budget additivity implies Definition 5.1 as printed when every price lies in `ri M`. -/
theorem acuteAngles_of_additive_of_price_mem (hp : ∀ q, K.p q ∈ K.riM)
    (hadd : K.AdditiveOn K.Mtilde) {X : Finset E} (hX : K.IsFace X) (hXne : X.Nonempty) :
    K.AcuteAngles X :=
  K.acuteAngles_of_additive hadd hX hXne (K.arcsStayInside_of_price_mem hp hX)

end Market

/-! ## The square: Definition 5.1 as printed fails although budgets are additive

`C*(ν) = |ν|²/2 + max(ν₁ - ν₂ - 1, 0)³`, `C` its conjugate (written out below),
`Ω = {0,1}²`. -/

namespace Square

abbrev P := EuclideanSpace ℝ (Fin 2)

def pt (a b : ℝ) : P := !₂[a, b]

lemma inner_P (x y : P) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

def dir : P := pt 1 (-1)

/-- `y = max(t - 1, 0)`, where `t + 6 max(t - 1, 0)² = τ = q₁ - q₂`. -/
noncomputable def yy (τ : ℝ) : ℝ := (-1 + Real.sqrt (max 1 (24 * τ - 23))) / 12

lemma yy_nonneg (τ : ℝ) : 0 ≤ yy τ := by
  have : (1:ℝ) ≤ Real.sqrt (max 1 (24 * τ - 23)) := by
    rw [Real.one_le_sqrt]; exact le_max_left _ _
  unfold yy; linarith

lemma yy_eq (τ : ℝ) : 6 * yy τ ^ 2 + yy τ = max (τ - 1) 0 := by
  have h := Real.sq_sqrt (show 0 ≤ max 1 (24 * τ - 23) from le_trans zero_le_one (le_max_left _ _))
  have e : 6 * yy τ ^ 2 + yy τ = (Real.sqrt (max 1 (24 * τ - 23)) ^ 2 - 1) / 24 := by
    unfold yy; ring
  rw [e, h]
  rcases le_total τ 1 with hτ | hτ
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring

lemma yy_unique {τ y : ℝ} (hy : 0 ≤ y) (h : 6 * y ^ 2 + y = max (τ - 1) 0) : yy τ = y := by
  have h1 := yy_eq τ
  have h2 := yy_nonneg τ
  have : (yy τ - y) * (6 * (yy τ + y) + 1) = 0 := by linear_combination h1 - h
  rcases mul_eq_zero.1 this with h3 | h3
  · linarith
  · linarith

noncomputable def price (q : P) : P := q - (3 * yy (⟪dir, q⟫) ^ 2) • dir

noncomputable def Cs (ν : P) : ℝ := ‖ν‖ ^ 2 / 2 + max (⟪dir, ν⟫ - 1) 0 ^ 3

noncomputable def cost (q : P) : ℝ := ⟪q, price q⟫ - Cs (price q)

lemma dir_dir : ⟪dir, dir⟫ = 2 := by
  rw [inner_P]; simp [dir, pt]; norm_num

lemma max_price (q : P) : max (⟪dir, price q⟫ - 1) 0 = yy (⟪dir, q⟫) := by
  have h1 := yy_eq ⟪dir, q⟫
  have h2 := yy_nonneg ⟪dir, q⟫
  have e : ⟪dir, price q⟫ = ⟪dir, q⟫ - 6 * yy (⟪dir, q⟫) ^ 2 := by
    unfold price
    rw [inner_sub_right, inner_smul_right, dir_dir]; ring
  rw [e]
  rcases le_total ⟪dir, q⟫ 1 with hτ | hτ
  · rw [max_eq_right (by linarith : ⟪dir, q⟫ - 1 ≤ 0)] at h1
    have h3 : yy (⟪dir, q⟫) = 0 := by nlinarith
    rw [h3, max_eq_right (by nlinarith)]
  · rw [max_eq_left (by linarith : 0 ≤ ⟪dir, q⟫ - 1)] at h1
    rw [max_eq_left (by linarith)]; linarith

/-- Young's inequality, with equality at `price q`. -/
lemma young (q ν : P) : ⟪q, ν⟫ - Cs ν ≤ cost q := by
  have hm := max_price q
  set y := yy (⟪dir, q⟫) with hy
  set v := price q with hv
  have hq : q = v + (3 * y ^ 2) • dir := by rw [hv, hy]; unfold price; abel
  have h1 : ‖ν‖ ^ 2 = ‖v‖ ^ 2 + 2 * ⟪v, ν - v⟫ + ‖ν - v‖ ^ 2 := by
    have := norm_add_sq_real v (ν - v)
    rwa [add_sub_cancel] at this
  have h2 : ⟪q, ν - v⟫ = ⟪v, ν - v⟫ + 3 * y ^ 2 * (⟪dir, ν⟫ - ⟪dir, v⟫) := by
    conv_lhs => rw [hq]
    rw [inner_add_left, real_inner_smul_left, inner_sub_right dir]
  have h3 : 3 * y ^ 2 * (⟪dir, ν⟫ - ⟪dir, v⟫) ≤ max (⟪dir, ν⟫ - 1) 0 ^ 3 - y ^ 3 := by
    set A := max (⟪dir, ν⟫ - 1) 0 with hA
    have hA0 : 0 ≤ A := le_max_right _ _
    have hAa : ⟪dir, ν⟫ - 1 ≤ A := le_max_left _ _
    have hy0 : 0 ≤ y := yy_nonneg _
    have key : 3 * y ^ 2 * (A - y) ≤ A ^ 3 - y ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg (A - y)) (show 0 ≤ A + 2 * y by linarith)]
    refine le_trans ?_ key
    rcases hy0.eq_or_lt with h | h
    · rw [← h]; simp
    · have : y = ⟪dir, v⟫ - 1 := by
        rcases le_total (⟪dir, v⟫ - 1) 0 with h4 | h4
        · rw [max_eq_right h4] at hm; linarith
        · rw [max_eq_left h4] at hm; linarith
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 : ⟪q, ν⟫ = ⟪q, v⟫ + ⟪q, ν - v⟫ := by rw [inner_sub_right]; ring
  unfold cost Cs
  rw [← hv, hm, h1, h4, h2]
  nlinarith [sq_nonneg ‖ν - v‖]

lemma cost_grad_le (q q' : P) : cost q + ⟪price q, q' - q⟫ ≤ cost q' := by
  have := young q' (price q)
  unfold cost at this ⊢
  rw [inner_sub_right, real_inner_comm q' (price q), real_inner_comm q (price q)]
  linarith

lemma continuous_price : Continuous price := by
  unfold price yy
  exact continuous_id.sub ((continuous_const.mul (((continuous_const.add
    (continuous_const.max ((continuous_const.mul (continuous_const.inner continuous_id)).sub
      continuous_const)).sqrt).div_const _).pow 2)).smul continuous_const)

lemma hasGradient (q : P) : HasGradientAt cost (price q) q := by
  rw [hasGradientAt_iff_isLittleO]
  have h0 : (fun q' => price q' - price q) =o[𝓝 q] (fun _ => (1:ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).2 (by
      simpa using (continuous_price.tendsto q).sub_const (price q))
  have h1 : (fun q' => ‖price q' - price q‖ * ‖q' - q‖) =o[𝓝 q] (fun q' => q' - q) := by
    have := (Asymptotics.isLittleO_norm_left.2 h0).mul_isBigO
      (Asymptotics.isBigO_refl (fun q' : P => ‖q' - q‖) (𝓝 q))
    simp only [one_mul] at this
    exact Asymptotics.isLittleO_norm_right.1 this
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.isBigO_of_le _ fun q' => ?_) h1
  have h2 := cost_grad_le q q'
  have h3 := cost_grad_le q' q
  rw [← neg_sub q' q, inner_neg_right] at h3
  have h4 := real_inner_le_norm (price q' - price q) (q' - q)
  rw [inner_sub_left] at h4
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)]
  linarith

lemma convex_cost : ConvexOn ℝ univ cost := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  set z := a • x + b • y with hz
  have h1 := mul_le_mul_of_nonneg_left (cost_grad_le z x) ha
  have h2 := mul_le_mul_of_nonneg_left (cost_grad_le z y) hb
  have e : a * ⟪price z, x - z⟫ + b * ⟪price z, y - z⟫ = 0 := by
    rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right]
    have : a • (x - z) + b • (y - z) = 0 := by
      have : a • (x - z) + b • (y - z) = z - (a + b) • z := by rw [hz]; module
      rw [this, hab, one_smul, sub_self]
    rw [this, inner_zero_right]
  have e2 : a * cost z + b * cost z = cost z := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  linarith

noncomputable def state (ν : P) : P := ν + (3 * max (⟪dir, ν⟫ - 1) 0 ^ 2) • dir

lemma yy_state (ν : P) : yy (⟪dir, state ν⟫) = max (⟪dir, ν⟫ - 1) 0 := by
  refine yy_unique (le_max_right _ _) ?_
  have e : ⟪dir, state ν⟫ = ⟪dir, ν⟫ + 6 * max (⟪dir, ν⟫ - 1) 0 ^ 2 := by
    unfold state
    rw [inner_add_right, inner_smul_right, dir_dir]; ring
  rw [e]
  rcases le_total (⟪dir, ν⟫ - 1) 0 with h | h
  · rw [max_eq_right h]
    rw [max_eq_right (by nlinarith)]; ring
  · rw [max_eq_left h, max_eq_left (by nlinarith)]; ring

lemma price_state (ν : P) : price (state ν) = ν := by
  unfold price
  rw [yy_state]
  unfold state; abel

lemma state_price (q : P) : state (price q) = q := by
  unfold state
  rw [max_price]; unfold price; abel

noncomputable def corners : Finset P := by
  classical exact {pt 0 0, pt 1 0, pt 0 1, pt 1 1}

lemma mem_corners {ω : P} : ω ∈ corners ↔ ω = pt 0 0 ∨ ω = pt 1 0 ∨ ω = pt 0 1 ∨ ω = pt 1 1 := by
  simp [corners]

lemma mem_domC (ν : P) : ν ∈ domC cost :=
  ⟨Cs ν, by
    rintro _ ⟨q, rfl⟩
    have := young q ν
    linarith⟩

lemma domC_univ : domC cost = univ := eq_univ_of_forall mem_domC

lemma ri_univ : intrinsicInterior ℝ (domC cost) = univ := by
  rw [domC_univ]
  exact eq_univ_of_forall fun x =>
    Market.mem_ri_of_ball (mem_univ x) one_pos fun _ _ _ => mem_univ _

/-- The market on the square. All assumptions of Section 4 are proved here. -/
noncomputable def market : Market P where
  C := cost
  p := price
  Ω := corners
  Ω_nonempty := ⟨pt 0 0, mem_corners.2 (Or.inl rfl)⟩
  convex := convex_cost
  grad := hasGradient
  finite_loss := fun ω _ => mem_domC ω
  ri_incl := by rw [ri_univ]; exact subset_univ _

lemma box {z : P} (hz : z ∈ market.M) (i : Fin 2) : 0 ≤ z i ∧ z i ≤ 1 := by
  have h : Convex ℝ {z : P | 0 ≤ z i ∧ z i ≤ 1} := by
    intro x hx y hy a b ha hb hab
    simp only [mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    constructor
    · exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
    · have h1 := mul_le_mul_of_nonneg_left hx.2 ha
      have h2 := mul_le_mul_of_nonneg_left hy.2 hb
      linarith
  refine convexHull_min (fun ω hω => ?_) h hz
  have : ω ∈ corners := hω
  rcases mem_corners.1 this with rfl | rfl | rfl | rfl <;> fin_cases i <;> simp [pt]

lemma Mtilde_eq : market.Mtilde = market.M := by
  unfold Market.Mtilde
  rw [if_pos]
  change market.M ⊆ intrinsicInterior ℝ (domC cost)
  rw [ri_univ]; exact subset_univ _

/-- On prices in `M` the state is the price. -/
lemma state_eq_price {q : P} (h : price q ∈ market.M) : price q = q := by
  have h0 := box h 0
  have h1 := box h 1
  have : ⟪dir, price q⟫ - 1 ≤ 0 := by
    rw [inner_P]; simp only [dir, pt, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linarith
  have e := state_price q
  unfold state at e
  rw [max_eq_right this] at e
  simpa using e

/-! ### Definition 5.1 fails -/

noncomputable def belief : P := pt (9/10) (1/20)

lemma belief_mem : belief ∈ market.M := by
  have h00 : pt 0 0 ∈ market.M := subset_convexHull ℝ _ (mem_corners.2 (Or.inl rfl))
  have h10 : pt 1 0 ∈ market.M := subset_convexHull ℝ _ (mem_corners.2 (Or.inr (Or.inl rfl)))
  have h01 : pt 0 1 ∈ market.M :=
    subset_convexHull ℝ _ (mem_corners.2 (Or.inr (Or.inr (Or.inl rfl))))
  have hM : Convex ℝ market.M := convex_convexHull ℝ _
  have h := hM.sum_mem (t := (Finset.univ : Finset (Fin 3)))
    (w := ![1/20, 9/10, 1/20]) (z := ![pt 0 0, pt 1 0, pt 0 1])
    (fun i _ => by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num)
    (fun i _ => by fin_cases i <;> assumption)
  have e : belief = ∑ i : Fin 3, (![1/20, 9/10, 1/20] : Fin 3 → ℝ) i
      • (![pt 0 0, pt 1 0, pt 0 1] : Fin 3 → P) i := by
    rw [Fin.sum_univ_three]
    ext i; fin_cases i <;> simp [belief, pt]
  rwa [e]

lemma face_origin : market.IsFace {pt 0 0} := by
  refine ⟨?_, pt 1 1, 0, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton.1 hx]; exact mem_corners.2 (Or.inl rfl)
  · intro x hx
    rw [Finset.mem_singleton.1 hx, inner_P]; simp [pt]
  · intro ω hω hn
    rcases mem_corners.1 hω with rfl | rfl | rfl | rfl
    · exact (hn (Finset.mem_singleton_self _)).elim
    all_goals rw [inner_P]; simp [pt]

theorem not_acuteAngles : ¬ market.AcuteAngles {pt 0 0} := by
  intro h
  have hpt : pt 0 0 = 0 := by ext i; fin_cases i <;> simp [pt]
  have hx0 : Market.x0 ({pt 0 0} : Finset P) = 0 := by
    unfold Market.x0
    rw [hpt, Finset.centroid_singleton]; rfl
  have hV : Market.V ({pt 0 0} : Finset P) = ⊥ := by
    unfold Market.V
    rw [Finset.coe_singleton, vectorSpan_singleton]
  have hdt : ⟪dir, belief⟫ = 17/20 := by
    rw [inner_P]; simp [dir, belief, pt]; norm_num
  have hpb : price belief = belief := by
    have : state belief = belief := by
      unfold state; rw [hdt, max_eq_right (by norm_num)]; simp
    conv_lhs => rw [← this]
    exact price_state _
  have hslice : ∀ l : ℝ, Market.InSlice ({pt 0 0} : Finset P) belief l (l • belief) := by
    intro l
    unfold Market.InSlice
    rw [hx0, hV]; simp
  have horth : ∀ u : P, u ∈ (Market.V ({pt 0 0} : Finset P))ᗮ := by
    intro u; rw [hV, Submodule.bot_orthogonal_eq_top]; trivial
  have hproj : ∀ l : ℝ, market.IsProj {pt 0 0} belief belief l (l • belief) := by
    intro l
    have e : market.p (state (l • belief)) = l • belief := price_state _
    have := market.isProj_of_state (X := {pt 0 0}) (μ := belief) (q := belief)
      (s := state (l • belief)) (l := l) (horth _) (by rw [e]; exact hslice l)
    rwa [e] at this
  have hμX : belief ∉ affineSpan ℝ (({pt 0 0} : Finset P) : Set P) := by
    rw [Finset.coe_singleton, AffineSubspace.mem_affineSpan_singleton, hpt]
    intro h
    have := congrArg (fun z : P => z 0) h
    simp [belief, pt] at this
  have h1 := hproj 1
  rw [one_smul] at h1
  have hpb' : market.p belief = belief := hpb
  obtain ⟨q', hq', hc⟩ := h belief (by rw [Mtilde_eq]; exact belief_mem) hμX belief
    (by rw [hpb', Mtilde_eq]; exact belief_mem) 1 2 (by rw [hpb']; exact h1) (by norm_num)
    ((2:ℝ) • belief) (hproj 2) (by
      change _ ∈ intrinsicInterior ℝ (domC cost)
      rw [ri_univ]; trivial)
  have hq'' : q' = state ((2:ℝ) • belief) := by
    have : price q' = (2:ℝ) • belief := hq'
    rw [← this, state_price]
  have h2 := hc (pt 0 0) (Finset.mem_singleton_self _) (pt 0 1)
    (mem_corners.2 (Or.inr (Or.inr (Or.inl rfl))))
  have ht : ⟪dir, (2:ℝ) • belief⟫ = 17/10 := by
    rw [inner_smul_right, hdt]; norm_num
  rw [hq'', hpt, inner_zero_right] at h2
  unfold state at h2
  rw [ht, max_eq_left (by norm_num), inner_P] at h2
  simp [belief, dir, pt] at h2
  norm_num at h2

/-! ### Budgets are additive -/

/-- With budget and `p s ≠ μ` the trader gains. -/
lemma gain {μ s q : P} {B : ℝ} (hB : 0 < B) (hne : price s ≠ μ)
    (h : market.Choice μ s B q) : 0 < market.U q μ s := by
  have h1 := Market.eventually_gt_of_deriv_pos
    (f := fun τ => market.U (s + τ • (μ - price s)) μ s)
    (market.hasDerivAt_U s (μ - price s) μ s)
    (real_inner_self_pos.2 (sub_ne_zero.2 hne.symm))
  have h2 : ∀ᶠ τ in 𝓝[>] (0:ℝ), market.Feasible s B (s + τ • (μ - price s)) := by
    unfold Market.Feasible
    rw [Finset.eventually_all]
    intro ω _
    have hc := (market.hasDerivAt_U s (μ - price s) ω s).continuousAt.tendsto
    have h0 : market.U (s + (0:ℝ) • (μ - price s)) ω s = 0 := by simp [Market.U]
    rw [h0] at hc
    filter_upwards [(hc.mono_left nhdsWithin_le_nhds).eventually
      (eventually_gt_nhds (show -B < 0 by linarith))] with τ hτ
    exact hτ.le
  obtain ⟨τ, h3, h4⟩ := (h1.and h2).exists
  have h5 : market.U (s + (0:ℝ) • (μ - price s)) μ s = 0 := by simp [Market.U]
  rw [h5] at h3
  exact h3.trans_le (h.2 _ h4)

/-- A choice whose price is not the belief: its price is a mixture with positive room for tight
outcomes, and the belief has positive weight. -/
lemma mix {μ s q : P} {B : ℝ} (hB : 0 < B) (h : market.Choice μ s B q) (hne : price q ≠ μ) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ y ∈ convexHull ℝ {ω | ω ∈ corners ∧ market.U q ω s = -B},
      price q = α • μ + (1 - α) • y := by
  have hm := market.price_mem_of_choice h
  change price q ∈ convexHull ℝ (insert μ {ω | ω ∈ corners ∧ market.U q ω s = -B}) at hm
  set T := {ω | ω ∈ corners ∧ market.U q ω s = -B} with hT
  rcases T.eq_empty_or_nonempty with h0 | h0
  · rw [h0, insert_empty_eq, convexHull_singleton] at hm
    exact (hne hm).elim
  rw [convexHull_insert h0, convexJoin_singleton_left] at hm
  simp only [mem_iUnion] at hm
  obtain ⟨y, hy, α, β, hα, hβ, hab, hv⟩ := hm
  have hβ' : β = 1 - α := by linarith
  subst hβ'
  refine ⟨α, ?_, lt_of_le_of_ne (by linarith) ?_, y, hy, hv.symm⟩
  · refine lt_of_le_of_ne hα fun h0' => ?_
    subst h0'
    have e : price q = y := by rw [← hv]; simp
    have h1 : market.U q y s ≤ -B :=
      market.U_le_of_mem_convexHull (fun ω hω => (And.right hω).le) hy
    have h2 := market.U_le_price s q s
    have h3 : market.U s (market.p q) s = 0 := by simp [Market.U]
    have h4 : market.p q = y := e
    rw [h3] at h2
    rw [h4] at h2
    linarith
  · intro h1
    subst h1
    apply hne
    rw [← hv]; simp

lemma coord_const {T : Set P} {y : P} (hy : y ∈ convexHull ℝ T) (i : Fin 2) (k : ℝ)
    (h : ∀ ω ∈ T, ω i = k) : y i = k := by
  have hc : Convex ℝ {z : P | z i = k} := by
    intro x hx z hz a b _ _ hab
    simp only [mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hz ⊢
    rw [hx, hz, ← add_mul, hab, one_mul]
  exact convexHull_min (show T ⊆ {z : P | z i = k} from h) hc hy

/-- A tight outcome of a move from `s` to `q` has `ω i = 0` where the state rose and `ω i = 1`
where it fell. -/
lemma tight_coord {s q ω : P} {B : ℝ} (hf : market.Feasible s B q) (hω : ω ∈ corners)
    (ht : market.U q ω s = -B) (i : Fin 2) :
    (s i < q i → ω i = 0) ∧ (q i < s i → ω i = 1) := by
  have key : ∀ ω' ∈ corners, ⟪q - s, ω⟫ ≤ ⟪q - s, ω'⟫ := by
    intro ω' hω'
    have := hf ω' hω'
    rw [← ht] at this
    unfold Market.U at this
    linarith
  -- replace coordinate `i` of the corner
  have hc : ∀ k : ℝ, (k = 0 ∨ k = 1) → (q i - s i) * ω i ≤ (q i - s i) * k := by
    intro k hk
    have hω' : (if i = 0 then pt k (ω 1) else pt (ω 0) k) ∈ corners := by
      rcases mem_corners.1 hω with rfl | rfl | rfl | rfl <;> rcases hk with rfl | rfl <;>
        fin_cases i <;> simp [mem_corners, pt]
    have := key _ hω'
    rw [inner_P, inner_P] at this
    fin_cases i <;> simp [pt] at this ⊢ <;> linarith
  have hb : ω i = 0 ∨ ω i = 1 := by
    rcases mem_corners.1 hω with rfl | rfl | rfl | rfl <;> fin_cases i <;> simp [pt]
  constructor
  · intro h
    rcases hb with h0 | h1
    · exact h0
    · have := hc 0 (Or.inl rfl)
      rw [h1] at this; linarith
  · intro h
    rcases hb with h0 | h1
    · have := hc 1 (Or.inr rfl)
      rw [h0] at this; linarith
    · exact h1

theorem additive : market.AdditiveOn market.M := by
  intro μ hμ q0 hq0 _ B B' hB hB' q q' h1 h2
  have hmem : ∀ {s r : P} {b : ℝ}, market.Choice μ s b r → price r ∈ market.M := by
    intro s r b h
    have := market.price_mem_of_choice h
    exact convexHull_min (insert_subset hμ fun ω hω => subset_convexHull ℝ _ (And.left hω))
      (convex_convexHull ℝ _) this
  have hpq : price q ∈ market.M := hmem h1
  have hpq' : price q' ∈ market.M := hmem h2
  refine ⟨hpq, hpq', ?_⟩
  have eq0 : price q0 = q0 := state_eq_price hq0
  have eq1 : price q = q := state_eq_price hpq
  have eq2 : price q' = q' := state_eq_price hpq'
  have q0M : q0 ∈ market.M := eq0 ▸ hq0
  have qM : q ∈ market.M := eq1 ▸ hpq
  have hadd : ∀ r ω : P, market.U r ω q0 = market.U r ω q + market.U q ω q0 := by
    intro r ω
    unfold Market.U; simp only [inner_sub_left]; ring
  have hfeas : market.Feasible q0 (B + B') q' := by
    intro ω hω
    have a := h1.1 ω hω
    have b := h2.1 ω hω
    rw [hadd q' ω]; linarith
  -- if the second price is the belief, the state is globally best
  have hglobal : price q' = μ → market.Choice μ q0 (B + B') q' := by
    intro h
    refine ⟨hfeas, fun r _ => ?_⟩
    have := market.U_le_price r q' q0
    have e : market.p q' = μ := h
    rwa [e] at this
  rcases hB'.eq_or_lt with h0 | hB'pos
  · subst h0
    have hq : market.Feasible q 0 q := fun ω _ => by simp [Market.U]
    have h3 := h2.2 q hq
    have h4 : market.U q μ q = 0 := by simp [Market.U]
    refine ⟨hfeas, fun r hr => ?_⟩
    rw [add_zero] at hr
    have h5 := h1.2 r hr
    rw [hadd q' μ]
    linarith
  by_cases hμ' : price q' = μ
  · exact hglobal hμ'
  obtain ⟨β, hβ0, hβ1, y', hy', hv'⟩ := mix hB'pos h2 hμ'
  -- the first trader did not reach the belief
  have hqμ : price q ≠ μ := by
    intro h
    apply hμ'
    have hq : market.Feasible q B' q := fun ω _ => by simpa [Market.U] using hB'
    have h3 := h2.2 q hq
    have h4 : market.U q μ q = 0 := by simp [Market.U]
    have h5 := market.U_le_price q' q q
    have e : market.p q = μ := h
    rw [e, h4] at h5
    rw [h4] at h3
    have h6 : market.U q' μ q = 0 := le_antisymm h5 h3
    have h7 : conj market.C μ ≤ ⟪q', μ⟫ - market.C q' := by
      rw [← e, market.conj_p, e]
      unfold Market.U at h6
      rw [inner_sub_left] at h6
      linarith
    exact (market.eq_p_of_conj (market.M_subset_domC hμ) h7).symm
  have hgain := gain (μ := μ) (s := q) (q := q') hB'pos hqμ h2
  have hne : q' ≠ q := by
    intro h
    rw [h] at hgain
    simp [Market.U] at hgain
  rcases hB.eq_or_lt with h0 | hBpos
  · -- with no first budget the first trader stays at `q0`
    subst h0
    have h3 : 0 ≤ market.U q q0 q0 :=
      market.le_U_of_mem_convexHull (fun ω hω => by simpa using h1.1 ω hω) q0M
    have h4 := market.U_le_price q q0 q0
    have e : market.p q0 = q0 := eq0
    have h5 : market.U q0 q0 q0 = 0 := by simp [Market.U]
    rw [e, h5] at h4
    have h6 : conj market.C q0 ≤ ⟪q, q0⟫ - market.C q := by
      conv_lhs => rw [← e]
      rw [market.conj_p, e]
      have h7 : market.U q q0 q0 = 0 := le_antisymm h4 h3
      unfold Market.U at h7
      rw [inner_sub_left] at h7
      linarith
    have h8 : q0 = price q := market.eq_p_of_conj (market.M_subset_domC q0M) h6
    have h9 : q = q0 := eq1.symm.trans h8.symm
    rw [h9] at h2
    rw [zero_add]
    exact h2
  obtain ⟨α, hα0, hα1, y, hy, hv⟩ := mix hBpos h1 hqμ
  rw [eq2] at hv'
  rw [eq1] at hv
  -- the second price has more weight on the belief
  have hcoord : ∀ i, q' i = β * μ i + (1 - β) * y' i := fun i => by
    have := congrArg (fun z : P => z i) hv'
    simpa using this
  have hcoord1 : ∀ i, q i = α * μ i + (1 - α) * y i := fun i => by
    have := congrArg (fun z : P => z i) hv
    simpa using this
  have hyM : y ∈ market.M := convexHull_mono (fun ω hω => And.left hω) hy
  have hy'M : y' ∈ market.M := convexHull_mono (fun ω hω => And.left hω) hy'
  have hαβ : α < β := by
    obtain ⟨j, hj⟩ : ∃ j, q' j ≠ q j := by
      by_contra h
      push Not at h
      exact hne (by ext j; exact h j)
    have mj := box hμ j
    have yj := box hyM j
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have e : y' j = 1 := coord_const hy' j 1 fun ω hω =>
        (tight_coord h2.1 hω.1 hω.2 j).2 hlt
      have h3 := hcoord j
      rw [e] at h3
      have h4 := hcoord1 j
      have h5 : (1 - α) * y j ≤ (1 - α) * 1 := mul_le_mul_of_nonneg_left yj.2 (by linarith)
      have h6 : α * (1 - μ j) < β * (1 - μ j) := by linarith
      exact lt_of_mul_lt_mul_right h6 (by linarith [mj.2])
    · have e : y' j = 0 := coord_const hy' j 0 fun ω hω =>
        (tight_coord h2.1 hω.1 hω.2 j).1 hgt
      have h3 := hcoord j
      rw [e, mul_zero, add_zero] at h3
      have h4 := hcoord1 j
      have h5 : 0 ≤ (1 - α) * y j := mul_nonneg (by linarith) yj.1
      have h6 : α * μ j < β * μ j := by linarith
      exact lt_of_mul_lt_mul_right h6 mj.1
  -- so every coordinate moves on in the same direction
  have hsame : ∀ i, (q0 i < q i → q i < q' i) ∧ (q i < q0 i → q' i < q i) := by
    intro i
    have mi := box hμ i
    have q0i := box q0M i
    have y'i := box hy'M i
    constructor
    · intro h
      have e : y i = 0 := coord_const hy i 0 fun ω hω => (tight_coord h1.1 hω.1 hω.2 i).1 h
      have h4 := hcoord1 i
      rw [e, mul_zero, add_zero] at h4
      have hm : 0 < μ i := by
        refine pos_of_mul_pos_right (show 0 < α * μ i by linarith [q0i.1]) hα0.le
      have h5 := mul_lt_mul_of_pos_right hαβ hm
      have h6 : 0 ≤ (1 - β) * y' i := mul_nonneg (by linarith) y'i.1
      linarith [hcoord i]
    · intro h
      have e : y i = 1 := coord_const hy i 1 fun ω hω => (tight_coord h1.1 hω.1 hω.2 i).2 h
      have h4 := hcoord1 i
      rw [e, mul_one] at h4
      have hm : 0 < 1 - μ i := by
        refine pos_of_mul_pos_right (show 0 < α * (1 - μ i) by linarith [q0i.2]) hα0.le
      have h5 := mul_lt_mul_of_pos_right hαβ hm
      have h6 : (1 - β) * y' i ≤ (1 - β) * 1 := mul_le_mul_of_nonneg_left y'i.2 (by linarith)
      linarith [hcoord i]
  -- hence the second tight outcomes are tight in the first move
  set T := {ω | ω ∈ corners ∧ market.U q' ω q = -B'} with hT
  have hsub : ∀ ω ∈ T, market.U q' ω q0 = -(B + B') := by
    intro ω hω
    have hT1 : market.U q ω q0 = -B := by
      obtain ⟨x, hxω, hxt⟩ : ∃ x ∈ corners, market.U q x q0 = -B := by
        rcases Set.eq_empty_or_nonempty {ω | ω ∈ corners ∧ market.U q ω q0 = -B} with h0 | ⟨x, hx⟩
        · rw [h0, convexHull_empty] at hy
          exact hy.elim
        · exact ⟨x, hx.1, hx.2⟩
      have hval : ∀ i, (q i - q0 i) * ω i = (q i - q0 i) * x i := by
        intro i
        rcases lt_trichotomy (q0 i) (q i) with h | h | h
        · rw [(tight_coord h2.1 hω.1 hω.2 i).1 ((hsame i).1 h),
            (tight_coord h1.1 hxω hxt i).1 h]
        · rw [h, sub_self, zero_mul, zero_mul]
        · rw [(tight_coord h2.1 hω.1 hω.2 i).2 ((hsame i).2 h),
            (tight_coord h1.1 hxω hxt i).2 h]
      have e : ⟪q - q0, ω⟫ = ⟪q - q0, x⟫ := by
        rw [inner_P, inner_P]
        simp only [PiLp.sub_apply]
        rw [hval 0, hval 1]
      unfold Market.U at hxt ⊢
      rw [e]; exact hxt
    rw [hadd q' ω, hω.2, hT1]; ring
  exact market.choice_of_tight (T := T) (y := y') (α := β) hfeas hsub
    (fun ω hω => And.left hω) hy' hβ0 hβ1.le (by
      change price q' = _
      rw [eq2]; exact hv')

/-- Definition 5.1 as printed is not necessary for budget additivity. -/
theorem printed_condition_not_necessary :
    market.AdditiveOn market.Mtilde ∧ market.IsFace {pt 0 0} ∧ ¬ market.AcuteAngles {pt 0 0} :=
  ⟨by rw [Mtilde_eq]; exact additive, face_origin, not_acuteAngles⟩

end Square
/-! ## Log-partition costs, LMSR included

`C(q) = b log(∑_{ω ∈ Ω} exp(⟪q, ω⟫ / b))` with `b > 0` and a finite non-empty outcome set. -/

namespace LogPartition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (Ω : Finset E) (b : ℝ)

noncomputable def Z (q : E) : ℝ := ∑ ω ∈ Ω, Real.exp (⟪q, ω⟫ / b)

noncomputable def cost (q : E) : ℝ := b * Real.log (Z Ω b q)

noncomputable def wt (q ω : E) : ℝ := Real.exp (⟪q, ω⟫ / b) / Z Ω b q

noncomputable def price (q : E) : E := ∑ ω ∈ Ω, wt Ω b q ω • ω

variable {Ω b}

lemma Z_pos (hΩ : Ω.Nonempty) (q : E) : 0 < Z Ω b q :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) hΩ

lemma wt_pos (hΩ : Ω.Nonempty) (q ω : E) : 0 < wt Ω b q ω :=
  div_pos (Real.exp_pos _) (Z_pos hΩ q)

lemma wt_sum (hΩ : Ω.Nonempty) (q : E) : ∑ ω ∈ Ω, wt Ω b q ω = 1 := by
  unfold wt
  rw [← Finset.sum_div]
  exact div_self (Z_pos hΩ q).ne'

lemma grad_le (hΩ : Ω.Nonempty) (hb : 0 < b) (q q' : E) :
    cost Ω b q + ⟪price Ω b q, q' - q⟫ ≤ cost Ω b q' := by
  set d : E → ℝ := fun ω => (⟪q', ω⟫ - ⟪q, ω⟫) / b with hd
  have hJ := convexOn_exp.map_sum_le (t := Ω) (w := wt Ω b q) (p := d)
    (fun ω _ => (wt_pos hΩ q ω).le) (wt_sum hΩ q) (fun _ _ => mem_univ _)
  simp only [smul_eq_mul] at hJ
  have hr : ∑ ω ∈ Ω, wt Ω b q ω * Real.exp (d ω) = Z Ω b q' / Z Ω b q := by
    unfold wt Z
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    simp only [d]; ring
  rw [hr] at hJ
  have h1 := Real.log_le_log (Real.exp_pos _) hJ
  rw [Real.log_exp, Real.log_div (Z_pos hΩ q').ne' (Z_pos hΩ q).ne'] at h1
  have h2 : ⟪price Ω b q, q' - q⟫ = b * ∑ ω ∈ Ω, wt Ω b q ω * d ω := by
    unfold price
    rw [sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [real_inner_smul_left, inner_sub_right, real_inner_comm q' ω, real_inner_comm q ω]
    simp only [d]; field_simp
  have h3 := mul_le_mul_of_nonneg_left h1 hb.le
  unfold cost
  rw [h2]
  linarith

lemma continuous_price (hΩ : Ω.Nonempty) : Continuous (price Ω b) := by
  have h : ∀ ω : E, Continuous fun q : E => Real.exp (⟪q, ω⟫ / b) := fun ω =>
    Real.continuous_exp.comp ((continuous_id.inner continuous_const).div_const b)
  refine continuous_finsetSum _ fun ω _ => Continuous.smul ?_ continuous_const
  exact (h ω).div (continuous_finsetSum _ fun η _ => h η) fun q => (Z_pos hΩ q).ne'

/-- A continuous selection of subgradients on the whole space is the gradient. -/
lemma hasGradient_of_grad_le {C : E → ℝ} {p : E → E} (hp : Continuous p)
    (hle : ∀ q q', C q + ⟪p q, q' - q⟫ ≤ C q') (q : E) : HasGradientAt C (p q) q := by
  rw [hasGradientAt_iff_isLittleO]
  have h0 : (fun q' => p q' - p q) =o[𝓝 q] (fun _ => (1:ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).2 (by simpa using (hp.tendsto q).sub_const (p q))
  have h1 : (fun q' => ‖p q' - p q‖ * ‖q' - q‖) =o[𝓝 q] (fun q' => q' - q) := by
    have := (Asymptotics.isLittleO_norm_left.2 h0).mul_isBigO
      (Asymptotics.isBigO_refl (fun q' : E => ‖q' - q‖) (𝓝 q))
    simp only [one_mul] at this
    exact Asymptotics.isLittleO_norm_right.1 this
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.isBigO_of_le _ fun q' => ?_) h1
  have h2 := hle q q'
  have h3 := hle q' q
  rw [← neg_sub q' q, inner_neg_right] at h3
  have h4 := real_inner_le_norm (p q' - p q) (q' - q)
  rw [inner_sub_left] at h4
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)]
  linarith

lemma convex_of_grad_le {C : E → ℝ} {p : E → E} (hle : ∀ q q', C q + ⟪p q, q' - q⟫ ≤ C q') :
    ConvexOn ℝ univ C := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
  set z := s • x + t • y with hz
  have h1 := mul_le_mul_of_nonneg_left (hle z x) hs
  have h2 := mul_le_mul_of_nonneg_left (hle z y) ht
  have e : s * ⟪p z, x - z⟫ + t * ⟪p z, y - z⟫ = 0 := by
    rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right]
    have : s • (x - z) + t • (y - z) = 0 := by
      have : s • (x - z) + t • (y - z) = z - (s + t) • z := by rw [hz]; module
      rw [this, hst, one_smul, sub_self]
    rw [this, inner_zero_right]
  have e2 : s * C z + t * C z = C z := by rw [← add_mul, hst, one_mul]
  simp only [smul_eq_mul]
  linarith

lemma outcome_le_cost (hb : 0 < b) {ω : E} (hω : ω ∈ Ω) (q : E) : ⟪q, ω⟫ ≤ cost Ω b q := by
  have h : Real.exp (⟪q, ω⟫ / b) ≤ Z Ω b q :=
    Finset.single_le_sum (f := fun η => Real.exp (⟪q, η⟫ / b)) (fun _ _ => (Real.exp_pos _).le) hω
  have h1 := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp, div_le_iff₀ hb] at h1
  unfold cost
  linarith

lemma outcome_mem_domC (hb : 0 < b) {ω : E} (hω : ω ∈ Ω) : ω ∈ domC (cost Ω b) :=
  ⟨0, by
    rintro _ ⟨q, rfl⟩
    have := outcome_le_cost hb hω q
    linarith⟩

/-- `dom C*` is contained in the hull of the outcomes. -/
lemma domC_subset (hΩ : Ω.Nonempty) (hb : 0 < b) :
    domC (cost Ω b) ⊆ convexHull ℝ (Ω : Set E) := by
  intro ν ⟨B, hB⟩
  by_contra hn
  obtain ⟨f, u, hfu, hf⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (Ω : Set E))
    (Ω.finite_toSet.isClosed_convexHull (𝕜 := ℝ)) hn
  set d := (InnerProductSpace.toDual ℝ E).symm f with hd
  have hdf : ∀ x, ⟪d, x⟫ = f x := fun x => InnerProductSpace.toDual_symm_apply
  have hgap : 0 < f ν - u := by linarith
  have hcard : (0:ℝ) < Ω.card := by exact_mod_cast Finset.card_pos.2 hΩ
  set t := max 0 ((B + b * Real.log Ω.card) / (f ν - u)) + 1 with ht
  have ht0 : 0 ≤ t := by
    have := le_max_left (0:ℝ) ((B + b * Real.log Ω.card) / (f ν - u))
    linarith
  have hZ : Z Ω b (t • d) ≤ Ω.card * Real.exp (t * u / b) := by
    unfold Z
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun ω hω => Real.exp_le_exp.2 ?_
    have := hfu ω (subset_convexHull ℝ _ hω)
    rw [real_inner_smul_left, hdf]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this.le ht0) hb.le
  have hC : cost Ω b (t • d) ≤ b * Real.log Ω.card + t * u := by
    have h1 := Real.log_le_log (Z_pos hΩ _) hZ
    rw [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hb.le
    have e : b * (t * u / b) = t * u := by field_simp
    unfold cost
    rw [mul_add, e] at h2
    exact h2
  have h3 : ⟪t • d, ν⟫ - cost Ω b (t • d) ≤ B := hB ⟨t • d, rfl⟩
  rw [real_inner_smul_left, hdf] at h3
  have h4 : (B + b * Real.log Ω.card) / (f ν - u) < t := by
    have := le_max_right (0:ℝ) ((B + b * Real.log Ω.card) / (f ν - u))
    linarith
  rw [div_lt_iff₀ hgap] at h4
  linarith

lemma convex_domC (C : E → ℝ) : Convex ℝ (domC C) := by
  intro x ⟨A, hA⟩ y ⟨B, hB⟩ s t hs ht hst
  refine ⟨s * A + t * B, ?_⟩
  rintro _ ⟨q, rfl⟩
  have h1 := mul_le_mul_of_nonneg_left (hA ⟨q, rfl⟩) hs
  have h2 := mul_le_mul_of_nonneg_left (hB ⟨q, rfl⟩) ht
  have e : t = 1 - s := by linarith
  dsimp only at h1 h2 ⊢
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  subst e
  linarith

/-- The finite loss set of a log-partition cost is the hull of the outcomes. -/
lemma domC_eq (hΩ : Ω.Nonempty) (hb : 0 < b) : domC (cost Ω b) = convexHull ℝ (Ω : Set E) :=
  Subset.antisymm (domC_subset hΩ hb)
    (convexHull_min (fun _ hω => outcome_mem_domC hb hω) (convex_domC _))

/-- The log-partition market: all assumptions of Section 4 hold. -/
noncomputable def market (hΩ : Ω.Nonempty) (hb : 0 < b) : Market E where
  C := cost Ω b
  p := price Ω b
  Ω := Ω
  Ω_nonempty := hΩ
  convex := convex_of_grad_le (grad_le hΩ hb)
  grad := hasGradient_of_grad_le (continuous_price hΩ) (grad_le hΩ hb)
  finite_loss := fun _ hω => outcome_mem_domC hb hω
  ri_incl := by rw [domC_eq hΩ hb]

/-- A strictly positive mixture of the outcomes is in `ri M`; so every price is. -/
lemma price_mem_riM (hΩ : Ω.Nonempty) (hb : 0 < b) (q : E) :
    (market hΩ hb).p q ∈ (market hΩ hb).riM := by
  set K := market hΩ hb with hK
  have hM : Convex ℝ K.M := convex_convexHull ℝ _
  have hne : K.M.Nonempty := hΩ.coe_sort.elim fun ω => ⟨_, subset_convexHull ℝ _ ω.2⟩
  obtain ⟨z, hz⟩ := hne.intrinsicInterior hM
  have hzM : z ∈ convexHull ℝ (Ω : Set E) := intrinsicInterior_subset hz
  rw [Finset.convexHull_eq] at hzM
  obtain ⟨v, hv0, hv1, hvz⟩ := hzM
  rw [Finset.centerMass_eq_of_sum_1 _ _ hv1] at hvz
  simp only [id_eq] at hvz
  have hvle : ∀ ω ∈ Ω, v ω ≤ 1 := fun ω hω => by
    rw [← hv1]; exact Finset.single_le_sum hv0 hω
  -- the smallest price weight
  set m := Ω.inf' hΩ (wt Ω b q) with hm
  have hm0 : 0 < m := (Finset.lt_inf'_iff hΩ).2 fun ω _ => wt_pos hΩ q ω
  have hm1 : m ≤ 1 := by
    obtain ⟨ω, hω⟩ := hΩ
    refine (Finset.inf'_le _ hω).trans ?_
    rw [← wt_sum (b := b) ⟨ω, hω⟩ q]
    exact Finset.single_le_sum (fun η _ => (wt_pos ⟨ω, hω⟩ q η).le) hω
  set t := m / 2 with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by linarith
  have h1t : 0 < 1 - t := by linarith
  set y := (1 - t)⁻¹ • (price Ω b q - t • z) with hy
  have hyM : y ∈ K.M := by
    have e : y = ∑ ω ∈ Ω, ((1 - t)⁻¹ * (wt Ω b q ω - t * v ω)) • ω := by
      rw [hy, price, ← hvz, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
      exact Finset.sum_congr rfl fun ω _ => by module
    rw [e]
    refine (convex_convexHull ℝ _).sum_mem (fun ω hω => ?_) ?_
      (fun ω hω => subset_convexHull ℝ _ hω)
    · refine mul_nonneg (inv_nonneg.2 h1t.le) (sub_nonneg.2 ?_)
      have h2 : m ≤ wt Ω b q ω := Finset.inf'_le _ hω
      have h3 := mul_le_mul_of_nonneg_left (hvle ω hω) ht0.le
      linarith
    · rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, wt_sum hΩ, hv1, mul_one,
        inv_mul_cancel₀ h1t.ne']
  have e : price Ω b q = t • z + (1 - t) • y := by
    rw [hy, smul_inv_smul₀ h1t.ne']; abel
  show price Ω b q ∈ intrinsicInterior ℝ K.M
  rw [e]
  exact hM.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hz
    (subset_intrinsicClosure hyM) ⟨t, 1 - t, ht0, h1t, by ring, rfl⟩

/-- For every log-partition cost, budget additivity implies Definition 5.1 as printed. -/
theorem acuteAngles_of_additive (hΩ : Ω.Nonempty) (hb : 0 < b)
    (hadd : (market hΩ hb).AdditiveOn (market hΩ hb).Mtilde) {X : Finset E}
    (hX : (market hΩ hb).IsFace X) (hXne : X.Nonempty) : (market hΩ hb).AcuteAngles X :=
  (market hΩ hb).acuteAngles_of_additive_of_price_mem (price_mem_riM hΩ hb) hadd hX hXne

/-! ### LMSR: one paper for each outcome -/

variable {n : ℕ}

/-- The paper that pays on outcome `i`. -/
noncomputable def paper (i : Fin n) : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1

open Classical in
noncomputable def papers (n : ℕ) : Finset (EuclideanSpace ℝ (Fin n)) := Finset.univ.image paper

lemma papers_nonempty [NeZero n] : (papers n).Nonempty := by
  classical
  exact Finset.univ_nonempty.image _

lemma cost_papers (b : ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    cost (papers n) b q = b * Real.log (∑ i, Real.exp (q i / b)) := by
  classical
  unfold cost Z papers
  rw [Finset.sum_image]
  · congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [paper, EuclideanSpace.inner_single_right]
    simp
  · intro i _ j _ h
    by_contra hne
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) h
    simp [paper, hne] at this

/-- LMSR as a market. Its cost is `b log ∑ᵢ exp(qᵢ / b)` (`cost_papers`). -/
noncomputable def lmsr (n : ℕ) [NeZero n] (b : ℝ) (hb : 0 < b) : Market (EuclideanSpace ℝ (Fin n)) :=
  market (papers_nonempty (n := n)) hb

theorem lmsr_acuteAngles_of_additive (n : ℕ) [NeZero n] (b : ℝ) (hb : 0 < b)
    (hadd : (lmsr n b hb).AdditiveOn (lmsr n b hb).Mtilde)
    {X : Finset (EuclideanSpace ℝ (Fin n))} (hX : (lmsr n b hb).IsFace X) (hXne : X.Nonempty) :
    (lmsr n b hb).AcuteAngles X :=
  acuteAngles_of_additive _ hb hadd hX hXne

end LogPartition

end BudgetAdditivity

#print axioms BudgetAdditivity.Market.acuteAnglesRI_of_additive
#print axioms BudgetAdditivity.Market.acuteAngles_of_additive
#print axioms BudgetAdditivity.Square.printed_condition_not_necessary
#print axioms BudgetAdditivity.LogPartition.acuteAngles_of_additive
#print axioms BudgetAdditivity.LogPartition.lmsr_acuteAngles_of_additive

/-! ## Price paths that touch the edge of the outcome hull

For a face whose outcomes span at most a line, the acute angle property is necessary along every
arc of a perpendicular that stays in `M`, its relative boundary included, when `C*` is
differentiable on `ri dom C*`. The arc is pushed into `ri M` by moving the belief towards the
middle of `M` and the start state along the face, Theorem 1 is applied there, and limits are
taken. -/

namespace BudgetAdditivity

namespace Market

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (K : Market E)

/-- States with the same price in `ri dom C*` differ by a trivial direction, that is, `C*` is
differentiable there. -/
def UniquePriceState : Prop :=
  ∀ s t, K.p s = K.p t → K.p s ∈ intrinsicInterior ℝ (domC K.C) → s - t ∈ K.Lᗮ

/-- `u` is a state reached from `q` across `V X` whose price lies in the parallel through `z`. -/
def Sol (X : Finset E) (q z u : E) : Prop := u - q ∈ (V X)ᗮ ∧ K.p u - z ∈ V X

/-- The parallel through `z` meets `ri dom C*`. -/
def Good (X : Finset E) (z : E) : Prop := ∃ ν ∈ intrinsicInterior ℝ (domC K.C), ν - z ∈ V X

/-- Two states, one on each parallel, whose difference is in the witness cone. -/
def Rel (X : Finset E) (q z₁ z₂ : E) : Prop :=
  ∃ u v, K.Sol X q z₁ u ∧ K.Sol X q z₂ v ∧ v - u ∈ K.Cone X

lemma sol_exists {X : Finset E} (hX : X ⊆ K.Ω) {q z : E} (h : K.Good X z) :
    ∃ u, K.Sol X q z u := by
  obtain ⟨ν, hν, hνz⟩ := h
  have hslice : InSlice X ν 1 ν := by
    unfold InSlice
    rw [one_smul, sub_self]
    exact zero_mem _
  obtain ⟨s, -, hsν, hs, -⟩ := K.exists_state_slice hX (q := q) hslice hν
  refine ⟨s, hs, ?_⟩
  have := Submodule.add_mem _ hsν hνz
  rwa [sub_add_sub_cancel] at this

lemma mono_p (s t : E) : 0 ≤ ⟪K.p s - K.p t, s - t⟫ := by
  have h1 := K.grad_le s t
  have h2 := K.grad_le t s
  rw [inner_sub_right] at h1 h2
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  linarith

lemma sol_price {X : Finset E} {q z u u' : E} (h : K.Sol X q z u) (h' : K.Sol X q z u') :
    K.p u = K.p u' := by
  have hv : K.p u - K.p u' ∈ V X := by
    have := Submodule.sub_mem _ h.2 h'.2
    rwa [sub_sub_sub_cancel_right] at this
  have hw : u - u' ∈ (V X)ᗮ := by
    have := Submodule.sub_mem _ h.1 h'.1
    rwa [sub_sub_sub_cancel_right] at this
  have h0 := Submodule.inner_right_of_mem_orthogonal hv hw
  refine K.eq_p_of_subgrad fun t => ?_
  have h1 := K.grad_le u' u
  have h2 := K.grad_le u t
  have e : t - u' = (t - u) + (u - u') := by abel
  rw [inner_sub_left] at h0
  rw [e, inner_add_right]
  linarith

lemma sol_limit {X : Finset E} (hX : X ⊆ K.Ω) {q z : E} (hz : K.Good X z) {qs zs us : ℕ → E}
    (hq : Tendsto qs atTop (𝓝 q)) (hzs : Tendsto zs atTop (𝓝 z))
    (h : ∀ n, K.Sol X (qs n) (zs n) (us n)) :
    ∃ u, K.Sol X q z u ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => qs (φ n) + K.L.starProjection (us (φ n) - qs (φ n))) atTop (𝓝 u) := by
  have hVL : V X ≤ K.L := (K.V_le_VM hX).trans K.VM_le_L
  obtain ⟨ν, hν, hνz⟩ := hz
  have hνd : ν ∈ domC K.C := intrinsicInterior_subset hν
  set ws : ℕ → E := fun n => K.L.starProjection (us n - qs n) with hws
  set ts : ℕ → E := fun n => qs n + ws n with hts
  have hsol : ∀ n, K.Sol X (qs n) (zs n) (ts n) ∧ K.p (ts n) = K.p (us n) := by
    intro n
    have ho : ws n - (us n - qs n) ∈ K.Lᗮ := by
      have := Submodule.neg_mem _
        (Submodule.sub_starProjection_mem_orthogonal (K := K.L) (us n - qs n))
      rwa [neg_sub] at this
    have et : ts n = us n + (ws n - (us n - qs n)) := by simp only [hts]; abel
    have hp : K.p (ts n) = K.p (us n) := by rw [et, K.p_add_orth ho]
    refine ⟨⟨?_, by rw [hp]; exact (h n).2⟩, hp⟩
    have e : ts n - qs n = (us n - qs n) + (ws n - (us n - qs n)) := by
      simp only [hts]; abel
    rw [e]
    exact Submodule.add_mem _ (h n).1 (Submodule.orthogonal_le hVL ho)
  obtain ⟨r, hr, A, hco⟩ := K.coercive hν 0
  set as : ℕ → E := fun n => K.L.starProjection (qs n) with has
  set bs : ℕ → E := fun n => qs n - as n with hbs
  set B : ℕ → ℝ := fun n =>
    (K.C (qs n) - A - ⟪as n, ν + (zs n - z)⟫ - ⟪bs n, ν⟫) / r with hB
  have hbound : ∀ᶠ n in atTop, ‖as n + ws n‖ ≤ B n := by
    have hnear : ∀ᶠ n in atTop, ‖zs n - z‖ ≤ r := by
      have := (tendsto_iff_norm_sub_tendsto_zero.1 hzs).eventually_le_const hr
      exact this
    filter_upwards [hnear] with n hn
    have hb : bs n ∈ K.Lᗮ := Submodule.sub_starProjection_mem_orthogonal _
    have hwL : ws n ∈ K.L := Submodule.starProjection_apply_mem _ _
    have haL : as n ∈ K.L := Submodule.starProjection_apply_mem _ _
    have h1 := hco (as n + ws n) (Submodule.add_mem _ haL hwL) (ν + (zs n - z))
      (by rwa [add_sub_cancel_left])
    rw [zero_add] at h1
    have h2 : K.C (ts n) = K.C (as n + ws n) + ⟪bs n, ν⟫ := by
      have e : ts n = (as n + ws n) + bs n := by simp only [hts, hbs]; abel
      rw [e, K.C_add_orth hb hνd]
    have h3 := K.grad_le (ts n) (qs n)
    have e3 : qs n - ts n = -ws n := by simp only [hts]; abel
    rw [e3, inner_neg_right] at h3
    have h4 : ⟪K.p (ts n) - (ν + (zs n - z)), ws n⟫ = 0 := by
      have hv : K.p (ts n) - (ν + (zs n - z)) ∈ V X := by
        have := Submodule.sub_mem _ (hsol n).1.2 hνz
        have e : K.p (ts n) - (ν + (zs n - z)) = K.p (ts n) - zs n - (ν - z) := by abel
        rwa [e]
      have hw : ws n ∈ (V X)ᗮ := by
        have := (hsol n).1.1
        simpa only [hts, add_sub_cancel_left] using this
      exact Submodule.inner_right_of_mem_orthogonal hv hw
    rw [inner_sub_left, real_inner_comm (ws n) (ν + (zs n - z))] at h4
    rw [inner_add_left (𝕜 := ℝ) (as n) (ws n)] at h1
    simp only [hB]
    rw [le_div_iff₀ hr]
    linarith
  have hat : Tendsto as atTop (𝓝 (K.L.starProjection q)) :=
    (K.L.starProjection.continuous.tendsto q).comp hq
  have hbt : Tendsto bs atTop (𝓝 (q - K.L.starProjection q)) := hq.sub hat
  have hνt : Tendsto (fun n => ν + (zs n - z)) atTop (𝓝 (ν + (z - z))) :=
    tendsto_const_nhds.add (hzs.sub_const z)
  have hBt := ((((K.continuous_C.tendsto q).comp hq).sub_const A |>.sub (hat.inner hνt)).sub
    (hbt.inner (tendsto_const_nhds (x := ν)))).div_const r
  obtain ⟨M, hM⟩ := hBt.bddAbove_range
  have hbdd : ∀ᶠ n in atTop, as n + ws n ∈ Metric.closedBall (0 : E) M := by
    filter_upwards [hbound] with n hn
    rw [mem_closedBall_zero_iff]
    exact hn.trans (hM ⟨n, rfl⟩)
  obtain ⟨lim, -, φ, hφ, hlim⟩ :=
    (isCompact_closedBall (0 : E) M).tendsto_subseq' hbdd.frequently
  have htl : Tendsto (fun n => ts (φ n)) atTop (𝓝 (lim + (q - K.L.starProjection q))) := by
    refine (hlim.add (hbt.comp hφ.tendsto_atTop)).congr fun n => ?_
    simp only [Function.comp_apply, hts, hbs]
    abel
  refine ⟨_, ⟨?_, ?_⟩, φ, hφ, htl⟩
  · exact (V X).isClosed_orthogonal.mem_of_tendsto (htl.sub (hq.comp hφ.tendsto_atTop))
      (Eventually.of_forall fun n => (hsol (φ n)).1.1)
  · exact (Submodule.closed_of_finiteDimensional (V X)).mem_of_tendsto
      (((K.continuous_p.tendsto _).comp htl).sub (hzs.comp hφ.tendsto_atTop))
      (Eventually.of_forall fun n => (hsol (φ n)).1.2)

lemma rel_closed {X : Finset E} (hX : X ⊆ K.Ω) {q z₁ z₂ : E} (h1 : K.Good X z₁)
    (h2 : K.Good X z₂) {qs as bs : ℕ → E} (hq : Tendsto qs atTop (𝓝 q))
    (ha : Tendsto as atTop (𝓝 z₁)) (hb : Tendsto bs atTop (𝓝 z₂))
    (h : ∀ᶠ n in atTop, K.Rel X (qs n) (as n) (bs n)) : K.Rel X q z₁ z₂ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hsh := tendsto_add_atTop_nat N
  choose us vs hu hv hc using fun n => hN (n + N) (Nat.le_add_left _ _)
  obtain ⟨u, hus, φ, hφ, hut⟩ := K.sol_limit hX h1 (hq.comp hsh) (ha.comp hsh) hu
  obtain ⟨v, hvs, ψ, hψ, hvt⟩ := K.sol_limit hX h2 ((hq.comp hsh).comp hφ.tendsto_atTop)
    ((hb.comp hsh).comp hφ.tendsto_atTop) (fun n => hv (φ n))
  refine ⟨u, v, hus, hvs, ?_⟩
  refine (K.isClosed_cone X).mem_of_tendsto (hvt.sub (hut.comp hψ.tendsto_atTop))
    (Eventually.of_forall fun n => ?_)
  set i := φ (ψ n)
  simp only [Function.comp_apply]
  set Q := qs (i + N) with hQ
  have ho : ∀ y : E, K.L.starProjection y - y ∈ K.Lᗮ := fun y => by
    have := Submodule.neg_mem _ (Submodule.sub_starProjection_mem_orthogonal (K := K.L) y)
    rwa [neg_sub] at this
  have e : Q + K.L.starProjection (vs i - Q) - (Q + K.L.starProjection (us i - Q))
      = (vs i - us i) + ((K.L.starProjection (vs i - Q) - (vs i - Q))
        - (K.L.starProjection (us i - Q) - (us i - Q))) := by abel
  rw [e]
  exact K.cone_add_orth hX (hc i) (Submodule.sub_mem _ (ho _) (ho _))

/-- The price on the parallel through `z`, from the state `q`. -/
noncomputable def price (X : Finset E) (q z : E) : E :=
  open Classical in if h : ∃ u, K.Sol X q z u then K.p h.choose else 0

lemma price_eq {X : Finset E} {q z u : E} (h : K.Sol X q z u) : K.price X q z = K.p u := by
  have he : ∃ u, K.Sol X q z u := ⟨u, h⟩
  unfold price
  rw [dif_pos he]
  exact K.sol_price he.choose_spec h

lemma price_continuousAt {X : Finset E} (hX : X ⊆ K.Ω) {Y : Type*} [TopologicalSpace Y]
    [FirstCountableTopology Y] {f g : Y → E} {y : Y} (hf : ContinuousAt f y)
    (hg : ContinuousAt g y) (hgood : K.Good X (g y))
    (hex : ∀ᶠ y' in 𝓝 y, ∃ u, K.Sol X (f y') (g y') u) :
    ContinuousAt (fun y' => K.price X (f y') (g y')) y := by
  refine tendsto_nhds_iff_seq_tendsto.2 fun ys hys => ?_
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hy := hys.comp hns
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hy.eventually hex)
  have hsh := tendsto_add_atTop_nat N
  choose us hus using fun n => hN (n + N) (Nat.le_add_left _ _)
  obtain ⟨u, hu, φ, hφ, hut⟩ :=
    K.sol_limit hX hgood (hf.tendsto.comp (hy.comp hsh)) (hg.tendsto.comp (hy.comp hsh)) hus
  refine ⟨fun n => φ n + N, ?_⟩
  show Tendsto _ atTop (𝓝 (K.price X (f y) (g y)))
  rw [K.price_eq hu]
  refine ((K.continuous_p.tendsto _).comp hut).congr fun n => ?_
  simp only [Function.comp_apply]
  refine Eq.trans ?_ (K.price_eq (hus (φ n))).symm
  have ho : K.L.starProjection (us (φ n) - f (ys (ns (φ n + N))))
      - (us (φ n) - f (ys (ns (φ n + N)))) ∈ K.Lᗮ := by
    have := Submodule.neg_mem _ (Submodule.sub_starProjection_mem_orthogonal (K := K.L)
      (us (φ n) - f (ys (ns (φ n + N)))))
    rwa [neg_sub] at this
  rw [← K.p_add_orth ho (us (φ n))]
  congr 1
  abel

/-- The acute angle property for the face `X` along every arc of a perpendicular that stays in
`M`, its relative boundary included. -/
def AcuteAnglesM (X : Finset E) : Prop :=
  ∀ μ ∈ K.M, μ ∉ affineSpan ℝ (X : Set E) → ∀ q, ∀ a b : ℝ, a ≤ b → ∀ ν : ℝ → E,
    (∀ l ∈ Icc a b, K.IsProj X μ q l (ν l) ∧ ν l ∈ K.M ∧
      ν l ∈ intrinsicInterior ℝ (domC K.C)) → K.p q = ν a →
      ∃ q', K.p q' = ν b ∧ q' - q ∈ K.Cone X

theorem acuteAnglesM_of_additiveRI (hadd : K.AdditiveRI) (huniq : K.UniquePriceState)
    {X : Finset E} (hX : K.IsFace X) (hXne : X.Nonempty)
    (hdim : Module.finrank ℝ (V X) ≤ 1) : K.AcuteAnglesM X := by
  intro μ hμM hμX q a b hab ν harc hstart
  rcases hab.eq_or_lt with rfl | hab'
  · refine ⟨q, hstart, ?_⟩
    rw [sub_self]
    intro x _ ω _
    simp
  have hXΩ : X ⊆ K.Ω := hX.1
  obtain ⟨-, m, c, hmX, hmO⟩ := id hX
  have hx0X : x0 X ∈ convexHull ℝ (X : Set E) :=
    Finset.centroid_mem_convexHull (R := ℝ) X hXne
  have hx0M : x0 X ∈ K.M := convexHull_mono (by exact_mod_cast hXΩ) hx0X
  have hmle : ∀ ω ∈ K.Ω, c ≤ ⟪m, ω⟫ := by
    intro ω hω
    by_cases h : ω ∈ X
    · exact (hmX ω h).ge
    · exact (hmO ω hω h).le
  have hmM : ∀ z ∈ K.M, c ≤ ⟪m, z⟫ := fun z hz =>
    convexHull_min (show (K.Ω : Set E) ⊆ {z | c ≤ ⟪m, z⟫} from fun ω hω => hmle ω hω)
      (convex_halfSpace_ge (innerₛₗ ℝ m).isLinear c) hz
  have hmx0 : ⟪m, x0 X⟫ = c :=
    convexHull_min (show (X : Set E) ⊆ {z | ⟪m, z⟫ = c} from fun x hx => hmX x hx)
      (convex_hyperplane (innerₛₗ ℝ m).isLinear c) hx0X
  have hx0A : x0 X ∈ affineSpan ℝ (X : Set E) := convexHull_subset_affineSpan _ hx0X
  have hmV : ∀ v ∈ V X, ⟪m, v⟫ = 0 := by
    intro v hv
    unfold V vectorSpan at hv
    induction hv using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_vsub.1 hz
      rw [vsub_eq_sub, inner_sub_right, hmX a ha, hmX b hb, sub_self]
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul t a _ ha => rw [inner_smul_right, ha, mul_zero]
  -- the belief is strictly above the face
  have hmμ : c < ⟪m, μ⟫ := by
    refine lt_of_le_of_ne (hmM μ hμM) fun h => hμX ?_
    have hμA : μ ∈ convexHull ℝ (K.Ω : Set E) := hμM
    rw [Finset.convexHull_eq] at hμA
    obtain ⟨wt, hw0, hw1, hwμ⟩ := hμA
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hwμ
    have hsum : ∑ ω ∈ K.Ω, wt ω * (⟪m, ω⟫ - c) = 0 := by
      have : ⟪m, μ⟫ = ∑ ω ∈ K.Ω, wt ω * ⟪m, ω⟫ := by
        rw [← hwμ, inner_sum]
        simp [inner_smul_right]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, ← this, ← h]
      ring
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun ω hω =>
      mul_nonneg (hw0 ω hω) (sub_nonneg.2 (hmle ω hω))).1 hsum
    have hsupp : ∀ ω ∈ K.Ω, wt ω ≠ 0 → ω ∈ X := by
      intro ω hω hne
      by_contra hn
      rcases mul_eq_zero.1 (hzero ω hω) with h0 | h0
      · exact hne h0
      · exact absurd (hmO ω hω hn) (by linarith)
    have hsumX : ∑ ω ∈ X, wt ω = 1 := by
      rw [← hw1]
      exact Finset.sum_subset hXΩ fun ω hω hn => not_not.1 fun hne => hn (hsupp ω hω hne)
    have hμX' : ∑ ω ∈ X, wt ω • ω = μ := by
      rw [← hwμ]
      refine Finset.sum_subset hXΩ fun ω hω hn => ?_
      rw [show wt ω = 0 from not_not.1 fun hne => hn (hsupp ω hω hne), zero_smul]
    have : μ ∈ convexHull ℝ (X : Set E) := by
      rw [Finset.convexHull_eq]
      exact ⟨wt, fun ω hω => hw0 ω (hXΩ hω), hsumX, by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hsumX]; exact hμX'⟩
    exact convexHull_subset_affineSpan _ this
  -- the arc only goes away from the face
  have hlevel : ∀ l ∈ Icc a b, ⟪m, ν l⟫ = c + l * (⟪m, μ⟫ - c) := by
    intro l hl
    have h := hmV _ (harc l hl).1.1
    rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_sub_right, hmx0] at h
    linarith
  have hnonneg : ∀ l ∈ Icc a b, 0 ≤ l := by
    intro l hl
    have h1 := hmM _ (harc l hl).2.1
    rw [hlevel l hl] at h1
    exact nonneg_of_mul_nonneg_left (by linarith) (by linarith : 0 < ⟪m, μ⟫ - c)
  have ha0 : 0 ≤ a := hnonneg a (left_mem_Icc.2 hab)
  have hb0 : 0 < b := lt_of_le_of_lt ha0 hab'
  -- reparametrise so that the belief is the last price of the arc
  set μ' := ν b with hμ'
  have hμ'M : μ' ∈ K.M := (harc b (right_mem_Icc.2 hab)).2.1
  have hmμ' : c < ⟪m, μ'⟫ := by
    rw [hμ', hlevel b (right_mem_Icc.2 hab)]
    nlinarith [mul_pos hb0 (sub_pos.2 hmμ)]
  set α := a / b with hα
  have hα0 : 0 ≤ α := div_nonneg ha0 hb0.le
  have hα1 : α < 1 := (div_lt_one hb0).2 hab'
  set N : ℝ → E := fun r => ν (r * b) with hN
  have hrb : ∀ r ∈ Icc α 1, r * b ∈ Icc a b := by
    intro r hr
    refine ⟨?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right hr.1 hb0.le
      rwa [hα, div_mul_cancel₀ _ hb0.ne'] at this
    · have := mul_le_mul_of_nonneg_right hr.2 hb0.le
      rwa [one_mul] at this
  have hNα : N α = ν a := by
    simp only [hN, hα]
    rw [div_mul_cancel₀ _ hb0.ne']
  have hN1 : N 1 = μ' := by simp only [hN, one_mul, hμ']
  have hμ'slice : μ' - x0 X - b • (μ - x0 X) ∈ V X := (harc b (right_mem_Icc.2 hab)).1.1
  set z : ℝ → E := fun r => x0 X + r • (μ' - x0 X) with hz
  have hNz : ∀ r ∈ Icc α 1, N r - z r ∈ V X := by
    intro r hr
    have h1 : N r - x0 X - (r * b) • (μ - x0 X) ∈ V X := (harc _ (hrb r hr)).1.1
    have h2 := Submodule.sub_mem _ h1 (Submodule.smul_mem _ r hμ'slice)
    have e : N r - z r = (N r - x0 X - (r * b) • (μ - x0 X))
        - r • (μ' - x0 X - b • (μ - x0 X)) := by
      simp only [hz]
      module
    rwa [e]
  have hNri : ∀ r ∈ Icc α 1, N r ∈ intrinsicInterior ℝ (domC K.C) :=
    fun r hr => (harc _ (hrb r hr)).2.2
  have hNM : ∀ r ∈ Icc α 1, N r ∈ K.M := fun r hr => (harc _ (hrb r hr)).2.1
  have hgood : ∀ r ∈ Icc α 1, K.Good X (z r) := fun r hr => ⟨N r, hNri r hr, hNz r hr⟩
  have hsol : ∀ r ∈ Icc α 1, ∀ u, K.Sol X q (z r) u → K.p u = N r := by
    intro r hr u hu
    obtain ⟨s, hs, hsq, -⟩ := K.exists_state hXΩ (harc _ (hrb r hr)).1 (harc _ (hrb r hr)).2.2
    have hs' : K.Sol X q (z r) s := ⟨hsq, by rw [hs]; exact hNz r hr⟩
    exact (K.sol_price hu hs').trans hs
  have htrans : ∀ r ∈ Icc α 1, ∀ z₁ z₂, K.Rel X q z₁ (z r) → K.Rel X q (z r) z₂ →
      K.Rel X q z₁ z₂ := by
    rintro r hr z₁ z₂ ⟨u, v, hu, hv, huv⟩ ⟨u', v', hu', hv', huv'⟩
    refine ⟨u, v', hu, hv', ?_⟩
    have ho : u' - v ∈ K.Lᗮ :=
      huniq u' v ((hsol r hr u' hu').trans (hsol r hr v hv).symm)
        (by rw [hsol r hr u' hu']; exact hNri r hr)
    have e : v' - u = (v' - u') + (v - u) + (u' - v) := by abel
    rw [e]
    exact K.cone_add_orth hXΩ (K.cone_add huv' huv) ho
  -- a point in the middle of `M`
  have hMne : K.M.Nonempty := ⟨x0 X, hx0M⟩
  obtain ⟨w, hw⟩ := hMne.intrinsicInterior (convex_convexHull ℝ _)
  have hwri : w ∈ K.riM := hw
  have hwM : w ∈ K.M := intrinsicInterior_subset hw
  have hMc : Convex ℝ K.M := convex_convexHull ℝ _
  set mu : ℝ → E := fun d => μ' + d • (w - μ') with hmu
  set zd : ℝ → ℝ → E := fun d r => x0 X + r • (mu d - x0 X) with hzd
  have hzd0 : ∀ r, zd 0 r = z r := fun r => by simp [hzd, hmu, hz]
  -- the point of `ri M` next to the arc
  set A : ℝ → ℝ → E := fun d r => (1 - d) • N r + d • ((1 - r) • x0 X + r • w) with hA
  have hAri : ∀ d ∈ Ioo (0:ℝ) 1, ∀ r ∈ Ioo α 1, A d r ∈ K.riM := by
    intro d hd r hr
    have hr0 : 0 < r := lt_of_le_of_lt hα0 hr.1
    have hy : (1 - r) • x0 X + r • w ∈ K.riM :=
      hMc.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hw
        (subset_intrinsicClosure hx0M)
        ⟨r, 1 - r, hr0, by linarith [hr.2], by ring, by rw [add_comm]⟩
    have hNr : N r ∈ K.M := hNM r (Ioo_subset_Icc_self hr)
    exact hMc.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hy
      (subset_intrinsicClosure hNr)
      ⟨d, 1 - d, hd.1, by linarith [hd.2], by ring, by rw [add_comm]⟩
  have hAz : ∀ d r, r ∈ Icc α 1 → A d r - zd d r = (1 - d) • (N r - z r) := by
    intro d r _
    simp only [hA, hzd, hmu, hz]
    module
  have hzdgood : ∀ d ∈ Ico (0:ℝ) 1, ∀ r ∈ Ioo α 1, K.Good X (zd d r) := by
    intro d hd r hr
    have hr' := Ioo_subset_Icc_self hr
    rcases hd.1.eq_or_lt with h | h
    · rw [← h, hzd0]
      exact hgood r hr'
    · refine ⟨A d r, K.riM_ri_domC (hAri d ⟨h, hd.2⟩ r hr), ?_⟩
      rw [hAz d r hr']
      exact Submodule.smul_mem _ _ (hNz r hr')
  -- Theorem 1 on the pushed arc
  have hpush : ∀ d ∈ Ioo (0:ℝ) 1, ∀ s l l', α < l → l ≤ l' → l' < 1 →
      (∀ r ∈ Icc l l', K.price X s (zd d r) ∈ K.riM) → K.Rel X s (zd d l) (zd d l') := by
    intro d hd s l l' hl hll hl' hri
    have hI : ∀ r ∈ Icc l l', r ∈ Ioo α 1 := fun r hr =>
      ⟨lt_of_lt_of_le hl hr.1, lt_of_le_of_lt hr.2 hl'⟩
    have hex : ∀ r ∈ Icc l l', ∃ u, K.Sol X s (zd d r) u := fun r hr =>
      K.sol_exists hXΩ (hzdgood d ⟨hd.1.le, hd.2⟩ r (hI r hr))
    obtain ⟨u, hu⟩ := hex l (left_mem_Icc.2 hll)
    have hmuM : mu d ∈ K.M := hMc.add_smul_sub_mem hμ'M hwM ⟨hd.1.le, hd.2.le⟩
    have hmuX : mu d ∉ affineSpan ℝ (X : Set E) := by
      intro h
      have hv : mu d - x0 X ∈ V X := by
        have := AffineSubspace.vsub_mem_direction h hx0A
        rwa [direction_affineSpan] at this
      have h1 := hmV _ hv
      have h2 : c ≤ ⟪m, w⟫ := hmM w hwM
      simp only [hmu] at h1
      rw [inner_sub_right, inner_add_right, inner_smul_right, inner_sub_right, hmx0] at h1
      nlinarith [hd.1, hd.2, hmμ']
    have hstart' : K.p u = K.price X s (zd d l) := (K.price_eq hu).symm
    obtain ⟨v, hv, hcone⟩ := K.acuteAnglesRI_of_additiveRI hadd hX hXne (mu d) hmuM hmuX u l l'
      hll (fun r => K.price X s (zd d r)) (fun r hr => by
        obtain ⟨ur, hur⟩ := hex r hr
        refine ⟨?_, hri r hr⟩
        have horth : ur - u ∈ (V X)ᗮ := by
          have := Submodule.sub_mem _ hur.1 hu.1
          rwa [sub_sub_sub_cancel_right] at this
        rw [K.price_eq hur]
        exact K.isProj_of_state horth (by unfold InSlice; rw [sub_sub]; exact hur.2)) hstart'
    refine ⟨u, v, hu, ⟨?_, ?_⟩, hcone⟩
    · have := Submodule.add_mem _ (K.cone_orth hXΩ hcone) hu.1
      rwa [sub_add_sub_cancel] at this
    · obtain ⟨ur, hur⟩ := hex l' (right_mem_Icc.2 hll)
      rw [hv, K.price_eq hur]
      exact hur.2
  -- continuity of prices in the parameters
  have hcont : ∀ (f : ℝ → E), Continuous f → ∀ (g : ℝ × ℝ → ℝ), Continuous g →
      ∀ (k : ℝ × ℝ → ℝ), Continuous k → ∀ y : ℝ × ℝ, k y ∈ Ioo α 1 → |g y| < 1 →
      (∀ y' : ℝ × ℝ, |g y'| < 1 → k y' ∈ Ioo α 1 → K.Good X (zd |g y'| (k y'))) →
      ContinuousAt (fun y' => K.price X (f y'.1) (zd |g y'| (k y'))) y := by
    intro f hf g hg k hk y hky hgy hg'
    refine K.price_continuousAt hXΩ (hf.comp continuous_fst).continuousAt ?_
      (hg' y hgy hky) ?_
    · refine Continuous.continuousAt ?_
      simp only [hzd, hmu]
      fun_prop
    · filter_upwards [hg.abs.continuousAt.eventually_lt_const hgy,
        hk.continuousAt.eventually (isOpen_Ioo.mem_nhds hky)] with y' h1 h2
      exact K.sol_exists hXΩ (hg' y' h1 h2)
  have hzdgood' : ∀ d r : ℝ, |d| < 1 → r ∈ Ioo α 1 → K.Good X (zd |d| r) :=
    fun d r hd hr => hzdgood |d| ⟨abs_nonneg _, hd⟩ r hr
  -- the coordinate along the face
  obtain ⟨e, heV, hspan⟩ : ∃ e ∈ V X, ∀ v ∈ V X, ∃ t : ℝ, v = t • e := by
    obtain ⟨e, he⟩ := finrank_le_one_iff.1 hdim
    refine ⟨e, e.2, fun v hv => ?_⟩
    obtain ⟨t, ht⟩ := he ⟨v, hv⟩
    exact ⟨t, by simpa using (congrArg Subtype.val ht).symm⟩
  -- every compact piece of the open arc
  have hmain : ∀ α' β', α < α' → α' ≤ β' → β' < 1 → K.Rel X q (z α') (z β') := by
    intro α' β' hα' hαβ hβ'
    have hIoo : ∀ r ∈ Icc α' β', r ∈ Ioo α 1 := fun r hr =>
      ⟨lt_of_lt_of_le hα' hr.1, lt_of_le_of_lt hr.2 hβ'⟩
    rcases eq_or_ne e 0 with he0 | he0
    · -- the face is a single point: push the belief only
      have hbot : ∀ v ∈ V X, v = 0 := by
        intro v hv
        obtain ⟨t, rfl⟩ := hspan v hv
        rw [he0, smul_zero]
      set d : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 2) with hd
      have hdI : ∀ n, d n ∈ Ioo (0:ℝ) 1 := fun n => by
        have : (0:ℝ) ≤ n := n.cast_nonneg
        refine ⟨by positivity, ?_⟩
        simp only [hd]
        rw [div_lt_one (by positivity)]
        linarith
      have hdt : Tendsto d atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine this.congr fun n => ?_
        simp only [Function.comp_apply, hd]
        push_cast
        ring
      have hzt : ∀ r, Tendsto (fun n => zd (d n) r) atTop (𝓝 (z r)) := by
        intro r
        rw [← hzd0]
        have hc : Continuous fun t => zd t r := by
          simp only [hzd, hmu]; fun_prop
        exact (hc.tendsto 0).comp hdt
      refine K.rel_closed hXΩ (hgood _ (Ioo_subset_Icc_self (hIoo α' (left_mem_Icc.2 hαβ))))
        (hgood _ (Ioo_subset_Icc_self (hIoo β' (right_mem_Icc.2 hαβ))))
        (tendsto_const_nhds (x := q)) (hzt α') (hzt β') (Eventually.of_forall fun n => ?_)
      refine hpush (d n) (hdI n) q α' β' hα' hαβ hβ' fun r hr => ?_
      obtain ⟨u, hu⟩ := K.sol_exists hXΩ (q := q)
        (hzdgood (d n) ⟨(hdI n).1.le, (hdI n).2⟩ r (hIoo r hr))
      have h1 : K.p u - zd (d n) r = 0 := hbot _ hu.2
      have h2 : A (d n) r - zd (d n) r = 0 := by
        refine hbot _ ?_
        rw [hAz _ _ (Ioo_subset_Icc_self (hIoo r hr))]
        exact Submodule.smul_mem _ _ (hNz r (Ioo_subset_Icc_self (hIoo r hr)))
      rw [K.price_eq hu, sub_eq_zero.1 h1, ← sub_eq_zero.1 h2]
      exact hAri (d n) (hdI n) r (hIoo r hr)
    have hee : 0 < ⟪e, e⟫ := real_inner_self_pos.2 he0
    set co : E → ℝ := fun v => ⟪v, e⟫ / ⟪e, e⟫ with hco
    have hcoc : Continuous co := (continuous_id.inner continuous_const).div_const _
    have hcoe : ∀ v ∈ V X, v = co v • e := by
      intro v hv
      obtain ⟨t, rfl⟩ := hspan v hv
      simp only [hco]
      rw [real_inner_smul_left, mul_div_assoc, div_self hee.ne', mul_one]
    set tN : ℝ → ℝ := fun r => co (N r - z r) with htN
    have hNe : ∀ r ∈ Icc α 1, N r = z r + tN r • e := by
      intro r hr
      rw [htN]
      simp only
      rw [← hcoe _ (hNz r hr), add_sub_cancel]
    -- `N` is continuous on the open arc
    have htNc : ContinuousOn tN (Ioo α 1) := by
      have hNc : ∀ r ∈ Ioo α 1, ContinuousAt N r := by
        intro r hr
        have h := hcont (fun _ => q) continuous_const (fun _ => 0) continuous_const
          (fun y => y.2) continuous_snd (0, r) hr (by simp)
          (fun y' _ hy' => hzdgood' 0 y'.2 (by simp) hy')
        have h' := h.comp (f := fun r' : ℝ => ((0:ℝ), r'))
          (continuous_const.prodMk continuous_id).continuousAt
        refine h'.congr ?_
        filter_upwards [isOpen_Ioo.mem_nhds hr] with r' hr'
        obtain ⟨u, hu⟩ := K.sol_exists hXΩ (q := q) (hgood r' (Ioo_subset_Icc_self hr'))
        simp only [Function.comp_apply, abs_zero, hzd0]
        rw [K.price_eq hu, hsol r' (Ioo_subset_Icc_self hr') u hu]
      intro r hr
      refine (hcoc.continuousAt.comp ((hNc r hr).sub ?_)).continuousWithinAt
      refine Continuous.continuousAt ?_
      simp only [hz]; fun_prop
    -- one piece, with a fixed direction of push
    have hpiece : ∀ σ : ℝ, ∀ x ∈ X, σ ≠ 0 → ∀ l l', α < l → l ≤ l' → l' < 1 →
        (∀ r ∈ Icc l l', σ * tN r < σ * ((1 - r) * co (x - x0 X))) →
        K.Rel X q (z l) (z l') := by
      intro σ x hx hσ l l' hl hll hl' hcond
      set T := co (x - x0 X) with hT
      have hxV : x - x0 X ∈ V X := by
        have := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ (X : Set E) hx) hx0A
        rwa [direction_affineSpan] at this
      have hxe : x - x0 X = T • e := hcoe _ hxV
      have hI : ∀ r ∈ Icc l l', r ∈ Ioo α 1 := fun r hr =>
        ⟨lt_of_lt_of_le hl hr.1, lt_of_le_of_lt hr.2 hl'⟩
      set qk : ℝ → E := fun k => q + (k * σ) • e with hqk
      have hqkc : Continuous qk := by simp only [hqk]; fun_prop
      set tk : ℝ → ℝ → ℝ → ℝ := fun k d r => co (K.price X (qk k) (zd |d| r) - zd |d| r)
        with htk
      have hsolk : ∀ k d r, |d| < 1 → r ∈ Ioo α 1 → ∃ u, K.Sol X (qk k) (zd |d| r) u ∧
          K.p u = zd |d| r + tk k d r • e := by
        intro k d r hd hr
        obtain ⟨u, hu⟩ := K.sol_exists hXΩ (q := qk k) (hzdgood' d r hd hr)
        refine ⟨u, hu, ?_⟩
        simp only [htk]
        rw [K.price_eq hu, ← hcoe _ hu.2, add_sub_cancel]
      -- the push moves the price strictly in the direction `σ`
      have hstrict : ∀ k > 0, ∀ r ∈ Ioo α 1, σ * tN r < σ * tk k 0 r := by
        intro k hk r hr
        have hr' := Ioo_subset_Icc_self hr
        obtain ⟨u', hu', hpu'⟩ := hsolk k 0 r (by simp) hr
        rw [abs_zero, hzd0] at hu' hpu'
        obtain ⟨u, hu⟩ := K.sol_exists hXΩ (q := q) (hgood r hr')
        have hpu := hsol r hr' u hu
        have hdp : K.p u' - K.p u = (tk k 0 r - tN r) • e := by
          rw [hpu', hpu, hNe r hr']; module
        have hrest : (u' - qk k) - (u - q) ∈ (V X)ᗮ := Submodule.sub_mem _ hu'.1 hu.1
        have hdu : u' - u = (k * σ) • e + ((u' - qk k) - (u - q)) := by
          simp only [hqk]; abel
        have hmono := K.mono_p u' u
        have h0 : ⟪e, (u' - qk k) - (u - q)⟫ = 0 :=
          Submodule.inner_right_of_mem_orthogonal heV hrest
        rw [hdp, hdu, real_inner_smul_left, inner_add_right, real_inner_smul_right, h0,
          add_zero] at hmono
        have hsign : 0 ≤ (σ * (tk k 0 r - tN r)) := by
          have h1 : 0 ≤ (σ * (tk k 0 r - tN r)) * (k * ⟪e, e⟫) := by
            refine hmono.trans_eq ?_; ring
          exact nonneg_of_mul_nonneg_left h1 (mul_pos hk hee)
        have hne : tk k 0 r ≠ tN r := by
          intro h
          have hpp : K.p u' = K.p u := by
            rw [hpu', hpu, hNe r hr', h]
          have ho : u' - u ∈ K.Lᗮ :=
            huniq u' u hpp (by rw [hpp, hpu]; exact hNri r hr')
          have hVo : u' - u ∈ (V X)ᗮ :=
            Submodule.orthogonal_le ((K.V_le_VM hXΩ).trans K.VM_le_L) ho
          have h2 : (k * σ) • e ∈ (V X)ᗮ := by
            have := Submodule.sub_mem _ hVo hrest
            rwa [hdu, add_sub_cancel_right] at this
          have h3 := Submodule.inner_right_of_mem_orthogonal heV h2
          rw [real_inner_smul_right] at h3
          exact mul_ne_zero (mul_ne_zero hk.ne' hσ) hee.ne' h3
        have : σ * (tk k 0 r - tN r) ≠ 0 := mul_ne_zero hσ (sub_ne_zero.2 hne)
        have := lt_of_le_of_ne hsign this.symm
        rw [mul_sub] at this
        linarith
      -- continuity of the coordinate
      have htkc : ∀ (g k : ℝ × ℝ → ℝ), Continuous g → Continuous k → ∀ (f : ℝ → ℝ),
          Continuous f → ∀ y : ℝ × ℝ, |g y| < 1 → k y ∈ Ioo α 1 →
          ContinuousAt (fun y' => tk (f y'.1) (g y') (k y')) y := by
        intro g k hg hk f hf y hgy hky
        have h := hcont (fun t => qk (f t)) (hqkc.comp hf) g hg k hk y hky hgy
          (fun y' h1 h2 => hzdgood' _ _ h1 h2)
        refine hcoc.continuousAt.comp (h.sub (Continuous.continuousAt ?_))
        simp only [hzd, hmu]; fun_prop
      have htk0 : ∀ r ∈ Ioo α 1, tk 0 0 r = tN r := by
        intro r hr
        have hr' := Ioo_subset_Icc_self hr
        obtain ⟨u, hu, hpu⟩ := hsolk 0 0 r (by simp) hr
        have hq0 : qk 0 = q := by simp [hqk]
        rw [abs_zero, hzd0, hq0] at hu
        rw [abs_zero, hzd0, hsol r hr' u hu, hNe r hr'] at hpu
        exact (smul_left_injective ℝ he0 (add_left_cancel hpu)).symm
      -- small pushes keep the price before the end of the face
      have hsmall : ∀ᶠ k in 𝓝 (0:ℝ), ∀ r ∈ Icc l l',
          σ * tk k 0 r < σ * ((1 - r) * T) := by
        refine isCompact_Icc.eventually_forall_of_forall_eventually fun r hr => ?_
        have h1 := htkc (fun _ => 0) (fun y => y.2) continuous_const continuous_snd
          (fun t => t) continuous_id (0, r) (by simp) (hI r hr)
        have h2 : ContinuousAt (fun y : ℝ × ℝ => σ * ((1 - y.2) * T)) (0, r) :=
          Continuous.continuousAt (by fun_prop)
        refine (continuousAt_const.mul h1).eventually_lt h2 ?_
        show σ * tk 0 0 r < σ * ((1 - r) * T)
        rw [htk0 r (hI r hr)]
        exact hcond r hr
      have hpushed : ∀ k > 0, (∀ r ∈ Icc l l', σ * tk k 0 r < σ * ((1 - r) * T)) →
          K.Rel X (qk k) (z l) (z l') := by
        intro k hk hks
        have hd : ∀ᶠ d in 𝓝 (0:ℝ), ∀ r ∈ Icc l l', |d| < 1 ∧
            σ * ((1 - |d|) * tN r) < σ * tk k d r ∧ σ * tk k d r < σ * ((1 - r) * T) := by
          refine isCompact_Icc.eventually_forall_of_forall_eventually fun r hr => ?_
          have h1 := htkc (fun y => y.1) (fun y => y.2) continuous_fst continuous_snd
            (fun _ => k) continuous_const (0, r) (by simp) (hI r hr)
          have h2 : ContinuousAt (fun y : ℝ × ℝ => σ * ((1 - |y.1|) * tN y.2)) (0, r) := by
            have h5 : Continuous fun y : ℝ × ℝ => 1 - |y.1| :=
              continuous_const.sub continuous_fst.abs
            have h6 : ContinuousAt (fun y : ℝ × ℝ => tN y.2) (0, r) :=
              ContinuousAt.comp (g := tN) (f := Prod.snd) (x := ((0:ℝ), r))
                (htNc.continuousAt (isOpen_Ioo.mem_nhds (hI r hr))) continuousAt_snd
            exact continuousAt_const.mul (h5.continuousAt.mul h6)
          have h3 : ContinuousAt (fun y : ℝ × ℝ => σ * ((1 - y.2) * T)) (0, r) :=
            Continuous.continuousAt (by fun_prop)
          have h4 : ∀ᶠ y : ℝ × ℝ in 𝓝 (0, r), |y.1| < 1 :=
            (continuous_fst.abs.continuousAt).eventually_lt_const (by simp)
          refine h4.and ((h2.eventually_lt (continuousAt_const.mul h1) ?_).and
            ((continuousAt_const.mul h1).eventually_lt h3 ?_))
          · show σ * ((1 - |(0:ℝ)|) * tN r) < σ * tk k 0 r
            rw [abs_zero, sub_zero, one_mul]
            exact hstrict k hk r (hI r hr)
          · exact hks r hr
        set d : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 2) with hdn
        have hdI : ∀ n, d n ∈ Ioo (0:ℝ) 1 := fun n => by
          have : (0:ℝ) ≤ n := n.cast_nonneg
          refine ⟨by positivity, ?_⟩
          simp only [hdn]
          rw [div_lt_one (by positivity)]
          linarith
        have hdt : Tendsto d atTop (𝓝 0) := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_add_atTop_nat 1)
          refine this.congr fun n => ?_
          simp only [Function.comp_apply, hdn]
          push_cast
          ring
        have hzt : ∀ r, Tendsto (fun n => zd (d n) r) atTop (𝓝 (z r)) := by
          intro r
          rw [← hzd0]
          have hc : Continuous fun t => zd t r := by
            simp only [hzd, hmu]; fun_prop
          exact (hc.tendsto 0).comp hdt
        refine K.rel_closed hXΩ
          (hgood _ (Ioo_subset_Icc_self (hI l (left_mem_Icc.2 hll))))
          (hgood _ (Ioo_subset_Icc_self (hI l' (right_mem_Icc.2 hll))))
          (tendsto_const_nhds (x := qk k)) (hzt l) (hzt l') ?_
        filter_upwards [hdt.eventually hd] with n hn
        refine hpush (d n) (hdI n) (qk k) l l' hl hll hl' fun r hr => ?_
        have hr' := Ioo_subset_Icc_self (hI r hr)
        obtain ⟨h1, h2, h3⟩ := hn r hr
        have habs : |d n| = d n := abs_of_pos (hdI n).1
        obtain ⟨u, hu, hpu⟩ := hsolk k (d n) r h1 (hI r hr)
        rw [habs] at hu hpu h2
        rw [K.price_eq hu, hpu]
        set τ := tk k (d n) r
        set t0 := (1 - d n) * tN r with ht0
        set t1 := (1 - r) * T with ht1
        have hAe : A (d n) r = zd (d n) r + t0 • e := by
          have h := hAz (d n) r hr'
          rw [hNe r hr', add_sub_cancel_left, smul_smul, ← ht0] at h
          rw [← h, add_sub_cancel]
        have hBM : (1 - r) • x + r • mu (d n) ∈ K.M := by
          have hr0 : 0 ≤ r := le_trans hα0 hr'.1
          refine hMc (subset_convexHull ℝ _ (hXΩ hx))
            (hMc.add_smul_sub_mem hμ'M hwM ⟨(hdI n).1.le, (hdI n).2.le⟩)
            (by linarith [hr'.2]) hr0 (by ring)
        have hBe : (1 - r) • x + r • mu (d n) = zd (d n) r + t1 • e := by
          have : (1 - r) • x + r • mu (d n) = zd (d n) r + (1 - r) • (x - x0 X) := by
            simp only [hzd]; module
          rw [this, hxe, smul_smul]
        have hden : σ * (t1 - t0) > 0 := by rw [mul_sub]; linarith
        have hne : t1 - t0 ≠ 0 := by
          intro h
          rw [h, mul_zero] at hden
          exact lt_irrefl _ hden
        set θ := (τ - t0) / (t1 - t0) with hθ
        have hθe : θ = (σ * (τ - t0)) / (σ * (t1 - t0)) := by
          rw [mul_div_mul_left _ _ hσ]
        have hθ0 : 0 < θ := by
          rw [hθe]
          exact div_pos (by rw [mul_sub]; linarith) hden
        have hθ1 : θ < 1 := by
          rw [hθe, div_lt_one hden, mul_sub, mul_sub]
          linarith
        have hθm : θ * (t1 - t0) = τ - t0 := div_mul_cancel₀ _ hne
        refine hMc.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
          (hAri (d n) (hdI n) r (hI r hr)) (subset_intrinsicClosure hBM)
          ⟨1 - θ, θ, by linarith, hθ0, by ring, ?_⟩
        rw [hAe, hBe]
        have : τ = (1 - θ) * t0 + θ * t1 := by linear_combination -hθm
        rw [this]
        module
      -- let the push go to zero
      set k : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1) with hkn
      have hkt : Tendsto k atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hqt : Tendsto (fun n => qk (k n)) atTop (𝓝 q) := by
        have h0 : qk 0 = q := by simp [hqk]
        have := (hqkc.tendsto 0).comp hkt
        rwa [h0] at this
      refine K.rel_closed hXΩ
        (hgood _ (Ioo_subset_Icc_self (hI l (left_mem_Icc.2 hll))))
        (hgood _ (Ioo_subset_Icc_self (hI l' (right_mem_Icc.2 hll))))
        hqt tendsto_const_nhds tendsto_const_nhds ?_
      filter_upwards [hkt.eventually hsmall] with n hn
      exact hpushed (k n) (by positivity) hn
    -- the face has points on both sides of its centroid
    have hxV : ∀ x ∈ X, x - x0 X ∈ V X := by
      intro x hx
      have := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ (X : Set E) hx) hx0A
      rwa [direction_affineSpan] at this
    have hsum0 : ∑ x ∈ X, co (x - x0 X) = 0 := by
      have h1 : ∑ x ∈ X, (x - x0 X) = 0 := by
        have hc : (X.card : ℝ) ≠ 0 := by
          exact_mod_cast (Finset.card_pos.2 hXne).ne'
        have hw1 : ∑ _x ∈ X, (X.card : ℝ)⁻¹ = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc]
        have h2 : x0 X = (X.card : ℝ)⁻¹ • ∑ x ∈ X, x := by
          unfold x0
          rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
            (by simpa [Finset.centroidWeights] using hw1)]
          simp [Finset.centroidWeights, Finset.smul_sum]
        rw [Finset.sum_sub_distrib, Finset.sum_const, h2, ← Nat.cast_smul_eq_nsmul ℝ,
          smul_smul, mul_inv_cancel₀ hc, one_smul, sub_self]
      simp only [hco]
      rw [← Finset.sum_div, ← sum_inner, h1, inner_zero_left, zero_div]
    have hnz : ∃ x ∈ X, co (x - x0 X) ≠ 0 := by
      by_contra h
      push Not at h
      have hall : ∀ x ∈ X, x = x0 X := by
        intro x hx
        have := hcoe _ (hxV x hx)
        rw [h x hx, zero_smul] at this
        exact sub_eq_zero.1 this
      have : V X = ⊥ := by
        unfold V
        rw [vectorSpan_eq_bot_iff_subsingleton]
        intro a ha b hb
        rw [hall a ha, hall b hb]
      rw [this, Submodule.mem_bot] at heV
      exact he0 heV
    obtain ⟨xp, hxp, hTp⟩ : ∃ x ∈ X, 0 < co (x - x0 X) := by
      by_contra h
      push Not at h
      obtain ⟨y, hy, hne⟩ := hnz
      exact hne ((Finset.sum_eq_zero_iff_of_nonpos h).1 hsum0 y hy)
    obtain ⟨xm, hxm, hTm⟩ : ∃ x ∈ X, co (x - x0 X) < 0 := by
      by_contra h
      push Not at h
      obtain ⟨y, hy, hne⟩ := hnz
      exact hne ((Finset.sum_eq_zero_iff_of_nonneg h).1 hsum0 y hy)
    -- cut the arc into pieces
    set Up : Bool → Set ℝ := fun s => Ioo α 1 ∩
      (fun r => cond s 1 (-1) * ((1 - r) * co (cond s xp xm - x0 X) - tN r)) ⁻¹' Ioi 0 with hUp
    have hopen : ∀ s, IsOpen (Up s) := by
      intro s
      refine ContinuousOn.isOpen_inter_preimage ?_ isOpen_Ioo isOpen_Ioi
      refine continuousOn_const.mul (ContinuousOn.sub ?_ htNc)
      exact ((continuous_const.sub continuous_id).mul continuous_const).continuousOn
    have hcover : Icc α' β' ⊆ ⋃ s, Up s := by
      intro r hr
      have hr1 := hIoo r hr
      rw [mem_iUnion]
      by_cases h : tN r < (1 - r) * co (xp - x0 X)
      · refine ⟨true, hr1, ?_⟩
        simp only [mem_preimage, mem_Ioi, Bool.cond_true, one_mul]
        linarith
      · refine ⟨false, hr1, ?_⟩
        simp only [mem_preimage, mem_Ioi, Bool.cond_false]
        have h1r : 0 < 1 - r := by linarith [hr1.2]
        nlinarith [mul_pos h1r hTp, mul_neg_of_pos_of_neg h1r hTm]
    obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hopen hcover
    obtain ⟨n, hn⟩ := exists_nat_gt ((β' - α') / δ)
    have hn0 : (0:ℝ) < n := lt_of_le_of_lt (div_nonneg (by linarith) hδ.le) hn
    set h := (β' - α') / n with hh
    have hh0 : 0 ≤ h := div_nonneg (by linarith) hn0.le
    have hhδ : h < δ := by
      rw [hh, div_lt_iff₀ hn0]
      rw [div_lt_iff₀ hδ] at hn
      linarith
    set P : ℕ → ℝ := fun i => α' + i * h with hP
    have hPmem : ∀ i ≤ n, P i ∈ Icc α' β' := by
      intro i hi
      have hi' : (i:ℝ) ≤ n := by exact_mod_cast hi
      have h1 : (n:ℝ) * h = β' - α' := by rw [hh]; field_simp
      have h2 := mul_le_mul_of_nonneg_right hi' hh0
      have h3 : 0 ≤ (i:ℝ) * h := mul_nonneg i.cast_nonneg hh0
      exact ⟨by simp only [hP]; linarith, by simp only [hP]; linarith⟩
    have hchain : ∀ i ≤ n, K.Rel X q (z α') (z (P i)) := by
      intro i
      induction i with
      | zero =>
        intro _
        have hr := hIoo α' (left_mem_Icc.2 hαβ)
        have hr' := Ioo_subset_Icc_self hr
        obtain ⟨u, hu⟩ := K.sol_exists hXΩ (q := q) (hgood _ hr')
        have e0 : P 0 = α' := by simp [hP]
        rw [e0]
        refine ⟨u, u, hu, hu, ?_⟩
        rw [sub_self]
        intro x _ ω _
        simp
      | succ i ih =>
        intro hi
        have hi0 : i ≤ n := Nat.le_of_succ_le hi
        have h1 := hPmem i hi0
        have h2 := hPmem (i+1) hi
        have hstep : P (i+1) = P i + h := by simp only [hP]; push_cast; ring
        refine htrans (P i) (Ioo_subset_Icc_self (hIoo _ h1)) _ _ (ih hi0) ?_
        obtain ⟨s, hs⟩ := hleb (P i) h1
        have hin : ∀ r ∈ Icc (P i) (P (i+1)), r ∈ Up s := by
          intro r hr
          refine hs ?_
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]
          linarith [hr.2]
        have hσ : (cond s 1 (-1) : ℝ) ≠ 0 := by cases s <;> simp
        have hx : cond s xp xm ∈ X := by cases s <;> assumption
        refine hpiece _ _ hx hσ _ _ (hIoo _ h1).1 (by linarith) (hIoo _ h2).2 fun r hr => ?_
        have := (hin r hr).2
        simp only [mem_preimage, mem_Ioi] at this
        rw [mul_sub] at this
        linarith
    have hPn : P n = β' := by
      simp only [hP, hh]
      field_simp
      ring
    have := hchain n le_rfl
    rwa [hPn] at this
  -- the whole arc, by closedness
  set ε : ℕ → ℝ := fun n => (1 - α) * (1 / ((n:ℝ) + 3)) with hε
  have hεt : Tendsto ε atTop (𝓝 0) := by
    have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 2)).const_mul (1 - α)
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, hε]
    push_cast
    ring
  have hzc : Continuous z := by simp only [hz]; fun_prop
  have hall : K.Rel X q (z α) (z 1) := by
    refine K.rel_closed hXΩ (hgood α (left_mem_Icc.2 hα1.le))
      (hgood 1 (right_mem_Icc.2 hα1.le)) (tendsto_const_nhds (x := q))
      (as := fun n => z (α + ε n)) (bs := fun n => z (1 - ε n)) ?_ ?_
      (Eventually.of_forall fun n => ?_)
    · have := (hzc.tendsto (α + 0)).comp (hεt.const_add α)
      rwa [add_zero] at this
    · have := (hzc.tendsto (1 - 0)).comp (hεt.const_sub 1)
      rwa [sub_zero] at this
    · have h0 : (0:ℝ) ≤ n := n.cast_nonneg
      have h1 : 0 < ε n := mul_pos (by linarith) (by positivity)
      have h3 : 1 / ((n:ℝ) + 3) ≤ 1 / 3 := by
        apply one_div_le_one_div_of_le <;> linarith
      have h4 : ε n ≤ (1 - α) * (1 / 3) := mul_le_mul_of_nonneg_left h3 (by linarith)
      exact hmain _ _ (by linarith) (by linarith) (by linarith)
  obtain ⟨u, v, hu, hv, hcone⟩ := hall
  have hα' : α ∈ Icc α 1 := left_mem_Icc.2 hα1.le
  have h1' : (1:ℝ) ∈ Icc α 1 := right_mem_Icc.2 hα1.le
  have hpu : K.p u = K.p q := by rw [hsol α hα' u hu, hstart, hNα]
  have ho : u - q ∈ K.Lᗮ := huniq u q hpu (by rw [hsol α hα' u hu]; exact hNri α hα')
  refine ⟨v, by rw [hsol 1 h1' v hv, hN1], ?_⟩
  have e' : v - q = (v - u) + (u - q) := by abel
  rw [e']
  exact K.cone_add_orth hXΩ hcone ho

/-- Budget additivity on `M̃` gives acute angles up to the edge of `M`, for faces spanning at most
a line. -/
theorem acuteAnglesM_of_additive (hadd : K.AdditiveOn K.Mtilde) (huniq : K.UniquePriceState)
    {X : Finset E} (hX : K.IsFace X) (hXne : X.Nonempty)
    (hdim : Module.finrank ℝ (V X) ≤ 1) : K.AcuteAnglesM X :=
  K.acuteAnglesM_of_additiveRI (K.additiveRI_of_additiveOn K.riM_subset_Mtilde hadd) huniq hX hXne
    hdim

/-- When the outcomes span at most a plane (two securities, say), every non-empty face. -/
theorem acuteAnglesM_of_additive_plane (hadd : K.AdditiveOn K.Mtilde)
    (huniq : K.UniquePriceState) (hM : Module.finrank ℝ K.VM ≤ 2)
    {X : Finset E} (hX : K.IsFace X) (hXne : X.Nonempty) : K.AcuteAnglesM X := by
  intro μ hμ hμX
  have hle : V X ≤ K.VM := K.V_le_VM hX.1
  have hlt : V X < K.VM := by
    refine lt_of_le_of_ne hle fun h => hμX ?_
    obtain ⟨x, hx⟩ := hXne
    have hxM : x ∈ K.M := subset_convexHull ℝ _ (hX.1 hx)
    have hv : μ - x ∈ V X := h ▸ K.sub_mem_VM hμ hxM
    have hxA := subset_affineSpan ℝ (X : Set E) hx
    have := AffineSubspace.vadd_mem_of_mem_direction
      (by rw [direction_affineSpan]; exact hv) hxA
    simpa using this
  have := Submodule.finrank_lt_finrank_of_lt hlt
  exact K.acuteAnglesM_of_additive hadd huniq hX hXne (by omega) μ hμ hμX

/-- A strictly convex cost has a differentiable conjugate. -/
lemma uniquePriceState_of_strictConvex (h : StrictConvexOn ℝ univ K.C) : K.UniquePriceState := by
  intro s t hp _
  have : s = t := by
    by_contra hne
    have hmid := h.2 (mem_univ s) (mem_univ t) hne
      (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num)
      (show (1/2:ℝ) + 1/2 = 1 by norm_num)
    have h1 := K.grad_le s ((1/2 : ℝ) • s + (1/2 : ℝ) • t)
    have h2 := K.grad_le t ((1/2 : ℝ) • s + (1/2 : ℝ) • t)
    rw [← hp] at h2
    have e1 : (1/2 : ℝ) • s + (1/2 : ℝ) • t - s = (1/2 : ℝ) • (t - s) := by module
    have e2 : (1/2 : ℝ) • s + (1/2 : ℝ) • t - t = -((1/2 : ℝ) • (t - s)) := by module
    rw [e1] at h1
    rw [e2, inner_neg_right] at h2
    simp only [smul_eq_mul] at hmid
    linarith
  rw [this, sub_self]
  exact zero_mem _

end Market

end BudgetAdditivity

#print axioms BudgetAdditivity.Market.acuteAnglesM_of_additive
#print axioms BudgetAdditivity.Market.acuteAnglesM_of_additive_plane
#print axioms BudgetAdditivity.Market.uniquePriceState_of_strictConvex
