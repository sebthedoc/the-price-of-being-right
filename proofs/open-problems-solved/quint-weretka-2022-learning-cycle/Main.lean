import Mathlib

/-!
# Counterexample to Conjecture 1 of Quint and Weretka (2022)

Formalization of the 3-trader counterexample to Conjecture 1 ("Idea 1") of
Quint and Weretka (2022), *Slope-Takers in Anonymous Markets* (Jan 2022 draft /
GRAPE WP 64, Sec. 3.2, p. 10).

## Contents
1. **Model definitions**: linear residual-supply belief equilibrium, uniqueness,
   price-impact map `lambdabar_i = 1 / ∑_{j ≠ i} m_j`, log boxes, and learning orbit.
2. **Utility construction**: piecewise-linear curvature `v(x)` integrated twice to
   yield a globally `C^2`, strictly concave utility `u(x)` with `u''' ≥ 0` wherever
   it exists, strictly increasing on `(0, 9.1]`.
3. **3-trader counterexample**: two identical sellers with endowment `4` and one
   buyer with endowment `1`, generating the exact 2-period cycle
   `(3, 3, 6) → (3, 3, 2) → (3, 3, 6) → …` at prices `16` and `22` with holdings
   `(2, 2, 5)` and `(1, 1, 7)`.
4. **Local constancy & IV ratio**: inside explicit endowment/belief boxes around
   the cycle, the unique equilibrium stays in the constant-curvature regions, so
   `lambdabar_i(e)` is independent of `e`, and the linear-in-`e` IV regression ratio
   equals `constMap v lam i` with nonzero instrument slope.
5. **Log-space contraction**: in the maximum norm of `log λ`, each period contracts
   distance to the cycle by at least `4/5` on both boxes.
6. **Main theorem & nonvacuous witness**: from an open set of initial beliefs, the
   learning orbit approaches the 2-cycle and does not converge.
-/

open scoped BigOperators
open Set Filter Topology

namespace QuintWeretka2022

/-! ## Helper lemmas -/

private lemma hasDerivAt_of_left_right {f g₁ g₂ : ℝ → ℝ} {a d : ℝ}
    (h1 : HasDerivAt g₁ d a) (h2 : HasDerivAt g₂ d a)
    (heq1 : f =ᶠ[𝓝[≤] a] g₁) (heq2 : f =ᶠ[𝓝[≥] a] g₂)
    (hfa1 : f a = g₁ a) (hfa2 : f a = g₂ a) :
    HasDerivAt f d a := by
  have hL : HasDerivWithinAt f d (Iic a) a :=
    h1.hasDerivWithinAt.congr_of_eventuallyEq heq1 hfa1
  have hR : HasDerivWithinAt f d (Ici a) a :=
    h2.hasDerivWithinAt.congr_of_eventuallyEq heq2 hfa2
  have hU := hL.union hR
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hU

private lemma strictConcaveOn_univ_of_hasDerivAt_strictAnti {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hanti : StrictAnti f') :
    StrictConcaveOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  have hlt_or : x < y ∨ y < x := lt_or_gt_of_ne hxy
  suffices hmain : ∀ {u v : ℝ}, u < v → ∀ {p q : ℝ}, 0 < p → 0 < q → p + q = 1 →
      p * f u + q * f v < f (p * u + q * v) by
    rcases hlt_or with h | h
    · exact hmain h ha hb hab
    · have := hmain h hb ha (by linarith)
      simpa [add_comm] using this
  intro u v huv p q hp hq hpq
  set z := p * u + q * v
  have hzu : z - u = q * (v - u) := by
    calc z - u = p * u + q * v - (p + q) * u := by rw [hpq, one_mul]
      _ = q * (v - u) := by ring
  have hvz : v - z = p * (v - u) := by
    calc v - z = (p + q) * v - (p * u + q * v) := by rw [hpq, one_mul]
      _ = p * (v - u) := by ring
  have huz : u < z := by nlinarith
  have hzv : z < v := by nlinarith
  have hcont' : Continuous f :=
    continuous_iff_continuousAt.mpr fun t => (hf t).differentiableAt.continuousAt
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope f f' huz hcont'.continuousOn
    (fun t _ => hf t)
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope f f' hzv hcont'.continuousOn
    (fun t _ => hf t)
  have hf_lt : f' c₂ < f' c₁ := hanti (hc₁.2.trans hc₂.1)
  rw [hslope₁, hslope₂] at hf_lt
  have h1 : (f v - f z) / (v - z) * (v - z) < (f z - f u) / (z - u) * (v - z) :=
    mul_lt_mul_of_pos_right hf_lt (sub_pos.mpr hzv)
  rw [div_mul_cancel₀ _ (sub_pos.mpr hzv).ne'] at h1
  have h2 : (f v - f z) * (z - u) < (f z - f u) * (v - z) := by
    have := mul_lt_mul_of_pos_right h1 (sub_pos.mpr huz)
    calc (f v - f z) * (z - u)
        < (f z - f u) / (z - u) * (v - z) * (z - u) := this
      _ = (f z - f u) / (z - u) * (z - u) * (v - z) := by ring
      _ = (f z - f u) * (v - z) := by rw [div_mul_cancel₀ _ (sub_pos.mpr huz).ne']
  rw [hzu, hvz] at h2
  have hvu : 0 < v - u := sub_pos.mpr huv
  have h3 : (f v - f z) * q < (f z - f u) * p := by nlinarith
  have : p * f u + q * f v < (p + q) * f z := by linarith
  rwa [hpq, one_mul] at this

private lemma hasDerivAt_nonneg_of_monotone {f : ℝ → ℝ} {x d : ℝ}
    (hmono : Monotone f) (hd : HasDerivAt f d x) : 0 ≤ d := by
  have ht : Tendsto (fun t : ℝ => t⁻¹ • (f (x + t) - f x)) (𝓝[>] 0) (𝓝 d) :=
    hd.tendsto_slope_zero_right
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_pos : 0 < t := mem_Ioi.mp ht
  exact mul_nonneg (inv_nonneg.mpr ht_pos.le) (sub_nonneg.mpr (hmono (by linarith)))

private lemma exp_one_div_200_le : Real.exp (1 / 200 : ℝ) ≤ 101 / 100 := by
  have hb := Real.exp_bound (x := (1 / 200 : ℝ)) (n := 2) (by norm_num) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hb
  have hupper : Real.exp (1 / 200 : ℝ) - (1 + 1 / 200) ≤
      (1 / 200 : ℝ) ^ 2 * (3 / 4) := by
    have := (le_abs_self _).trans hb
    norm_num [Nat.factorial] at this ⊢
    exact this
  linarith

private lemma le_exp_neg_one_div_200 : (99 / 100 : ℝ) ≤ Real.exp (-(1 / 200 : ℝ)) := by
  have h := Real.add_one_le_exp (-(1 / 200 : ℝ))
  linarith

/-! ## 1. Model definitions -/

/-- A profile of holdings `x` and price `p` is an equilibrium for marginal utilities `u'`,
endowments `e`, and belief slopes `lam` if the market clears and each trader satisfies the
first-order condition `u'_i(x_i) = p + λ_i (x_i - e_i)` (eq. (1) of the paper). -/
def IsEquilibrium (u' : Fin 3 → ℝ → ℝ) (e lam x : Fin 3 → ℝ) (p : ℝ) : Prop :=
  (∑ i : Fin 3, x i = ∑ i : Fin 3, e i) ∧
  (∀ i : Fin 3, u' i (x i) = p + lam i * (x i - e i))

/-- Uniqueness of the clearing equilibrium when marginal utilities are strictly decreasing
and belief slopes are strictly positive. -/
theorem unique_equilibrium
    {u' : Fin 3 → ℝ → ℝ} (hu' : ∀ i, StrictAnti (u' i))
    {e lam x₁ x₂ : Fin 3 → ℝ} {p₁ p₂ : ℝ} (hlam : ∀ i, 0 < lam i)
    (h₁ : IsEquilibrium u' e lam x₁ p₁)
    (h₂ : IsEquilibrium u' e lam x₂ p₂) :
    x₁ = x₂ ∧ p₁ = p₂ := by
  have hp : p₁ = p₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpoint : ∀ i, x₂ i < x₁ i := by
        intro i
        by_contra hle
        push Not at hle
        have h1 := h₁.2 i
        have h2 := h₂.2 i
        have hanti : u' i (x₂ i) ≤ u' i (x₁ i) := (hu' i).antitone hle
        have hmul : lam i * (x₁ i - e i) ≤ lam i * (x₂ i - e i) :=
          mul_le_mul_of_nonneg_left (by linarith) (hlam i).le
        linarith
      have hsum : ∑ i : Fin 3, x₂ i < ∑ i : Fin 3, x₁ i :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hpoint i)
      linarith [h₁.1, h₂.1]
    · have hpoint : ∀ i, x₁ i < x₂ i := by
        intro i
        by_contra hle
        push Not at hle
        have h1 := h₁.2 i
        have h2 := h₂.2 i
        have hanti : u' i (x₁ i) ≤ u' i (x₂ i) := (hu' i).antitone hle
        have hmul : lam i * (x₂ i - e i) ≤ lam i * (x₁ i - e i) :=
          mul_le_mul_of_nonneg_left (by linarith) (hlam i).le
        linarith
      have hsum : ∑ i : Fin 3, x₁ i < ∑ i : Fin 3, x₂ i :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hpoint i)
      linarith [h₁.1, h₂.1]
  refine ⟨?_, hp⟩
  funext i
  have h1 := h₁.2 i
  have h2 := h₂.2 i
  subst hp
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := (hu' i) hlt
    have := mul_lt_mul_of_pos_left (sub_lt_sub_right hlt (e i)) (hlam i)
    linarith
  · have := (hu' i) hgt
    have := mul_lt_mul_of_pos_left (sub_lt_sub_right hgt (e i)) (hlam i)
    linarith

/-- Demand-schedule slope magnitude `m_i = 1 / (v_i(x_i) + λ_i)`. -/
noncomputable def mCoeff (v : Fin 3 → ℝ → ℝ) (lam x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  1 / (v i (x i) + lam i)

/-- True price impact `lambdabar_i = 1 / ∑_{j ≠ i} m_j` (eq. (2) of the paper). -/
noncomputable def trueImpact (v : Fin 3 → ℝ → ℝ) (lam x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  1 / (∑ j ∈ Finset.univ.erase i, mCoeff v lam x j)

/-- Price-impact map when curvatures are constant `v_j`. -/
noncomputable def constMap (v lam : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  1 / (∑ j ∈ Finset.univ.erase i, 1 / (v j + lam j))

/-- `constMap` expressed in log beliefs `y_i = log λ_i`. -/
noncomputable def logConstMap (v y : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  Real.log (constMap v (fun j => Real.exp (y j)) i)

lemma trueImpact_eq_constMap {v : Fin 3 → ℝ → ℝ} {vc lam x : Fin 3 → ℝ}
    (hv : ∀ i, v i (x i) = vc i) :
    trueImpact v lam x = constMap vc lam := by
  funext i
  simp only [trueImpact, constMap, mCoeff, hv]

lemma constMap_pos {v lam : Fin 3 → ℝ} (hv : ∀ i, 0 < v i) (hlam : ∀ i, 0 < lam i) (i : Fin 3) :
    0 < constMap v lam i := by
  apply div_pos one_pos
  apply Finset.sum_pos
  · intro j _
    exact div_pos one_pos (add_pos (hv j) (hlam j))
  · exact ⟨if i = 0 then 1 else 0, by simp [Finset.mem_erase]; fin_cases i <;> decide⟩

lemma logConstMap_log_eq {v lam : Fin 3 → ℝ} (hlam : ∀ i, 0 < lam i) :
    logConstMap v (fun j => Real.log (lam j)) = fun i => Real.log (constMap v lam i) := by
  funext i
  simp only [logConstMap]
  congr 2
  funext j
  simp [Real.exp_log (hlam j)]

/-- Closed box in log-belief space centered at `c` with half-width `η`. -/
def logBox (c : Fin 3 → ℝ) (η : ℝ) : Set (Fin 3 → ℝ) :=
  { y | ∀ i, |y i - c i| ≤ η }

/-- Closed box in positive belief space centered at `c` with log half-width `η`. -/
def beliefBox (c : Fin 3 → ℝ) (η : ℝ) : Set (Fin 3 → ℝ) :=
  { lam | (∀ i, 0 < lam i) ∧ ∀ i, |Real.log (lam i) - Real.log (c i)| ≤ η }

/-- Open box in positive belief space centered at `c` with log half-width `η`. -/
def openBeliefBox (c : Fin 3 → ℝ) (η : ℝ) : Set (Fin 3 → ℝ) :=
  { lam | (∀ i, 0 < lam i) ∧ ∀ i, |Real.log (lam i) - Real.log (c i)| < η }

/-- Closed box of endowments around `e0` with half-width `ε`. -/
def endowBox (e0 : Fin 3 → ℝ) (ε : ℝ) : Set (Fin 3 → ℝ) :=
  { e | ∀ i, |e i - e0 i| ≤ ε }

lemma isOpen_openBeliefBox (c : Fin 3 → ℝ) (η : ℝ) : IsOpen (openBeliefBox c η) := by
  have h2 : ∀ i : Fin 3,
      IsOpen { lam : Fin 3 → ℝ | 0 < lam i ∧ |Real.log (lam i) - Real.log (c i)| < η } := by
    intro i
    have hpos : IsOpen { lam : Fin 3 → ℝ | 0 < lam i } :=
      isOpen_lt continuous_const (continuous_apply i)
    refine Metric.isOpen_iff.mpr ?_
    intro lam ⟨hlpos, hdist⟩
    have hlog : ContinuousAt (fun z : Fin 3 → ℝ => Real.log (z i)) lam :=
      ContinuousAt.comp (g := Real.log) (f := fun z : Fin 3 → ℝ => z i)
        (Real.continuousAt_log hlpos.ne') (continuous_apply i).continuousAt
    have hcont : ContinuousAt (fun z : Fin 3 → ℝ => |Real.log (z i) - Real.log (c i)|) lam :=
      (hlog.sub continuousAt_const).abs
    have hev : ∀ᶠ z : Fin 3 → ℝ in 𝓝 lam,
        0 < z i ∧ |Real.log (z i) - Real.log (c i)| < η :=
      Filter.inter_mem (hpos.mem_nhds hlpos) (hcont.eventually (gt_mem_nhds hdist))
    exact Metric.eventually_nhds_iff.mp hev
  convert isOpen_iInter_of_finite h2 using 1
  ext lam
  simp [openBeliefBox, forall_and]

lemma openBeliefBox_subset_beliefBox (c : Fin 3 → ℝ) (η : ℝ) :
    openBeliefBox c η ⊆ beliefBox c η :=
  fun _ ⟨hpos, hlt⟩ => ⟨hpos, fun i => (hlt i).le⟩

lemma mem_openBeliefBox_self {c : Fin 3 → ℝ} (hc : ∀ i, 0 < c i) {η : ℝ} (hη : 0 < η) :
    c ∈ openBeliefBox c η :=
  ⟨hc, fun i => by simpa using hη⟩

lemma convex_logBox (c : Fin 3 → ℝ) (η : ℝ) : Convex ℝ (logBox c η) := by
  intro y hy z hz a b ha hb hab i
  have hcalc : a * y i + b * z i - c i = a * (y i - c i) + b * (z i - c i) := by
    calc a * y i + b * z i - c i
        = a * y i + b * z i - (a + b) * c i := by rw [hab, one_mul]
      _ = a * (y i - c i) + b * (z i - c i) := by ring
  show |a * y i + b * z i - c i| ≤ η
  rw [hcalc]
  calc |a * (y i - c i) + b * (z i - c i)|
      ≤ |a * (y i - c i)| + |b * (z i - c i)| := abs_add_le _ _
    _ = a * |y i - c i| + b * |z i - c i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * η + b * η := by
        gcongr
        · exact hy i
        · exact hz i
    _ = (a + b) * η := by ring
    _ = η := by rw [hab, one_mul]

/-! ## 2. Piecewise-linear curvature utility construction -/

/-- Piecewise-constant, piecewise-linear curvature `v(x) = -u''(x)`:
equal to `vl` for `x ≤ l`, linear from `vl` to `vr` on `[l, r]`, equal to `vr` for `x ≥ r`. -/
noncomputable def curv (l r vl vr x : ℝ) : ℝ :=
  vl + (vr - vl) * (max l (min r x) - l) / (r - l)

lemma curv_of_le_left {l r vl vr x : ℝ} (hx : x ≤ l) (hlr : l < r) :
    curv l r vl vr x = vl := by
  simp only [curv, min_eq_right (hx.trans hlr.le), max_eq_left hx, sub_self, mul_zero,
    zero_div, add_zero]

lemma curv_of_mem_Icc {l r vl vr x : ℝ} (hxl : l ≤ x) (hxr : x ≤ r) :
    curv l r vl vr x = vl + (vr - vl) * (x - l) / (r - l) := by
  simp only [curv, min_eq_right hxr, max_eq_right hxl]

lemma curv_of_right_le {l r vl vr x : ℝ} (hx : r ≤ x) (hlr : l < r) :
    curv l r vl vr x = vr := by
  have hne : r - l ≠ 0 := (sub_pos.mpr hlr).ne'
  simp only [curv, min_eq_left hx, max_eq_right hlr.le]
  field_simp [hne]
  ring

lemma continuous_curv (l r vl vr : ℝ) : Continuous (curv l r vl vr) := by
  unfold curv
  fun_prop

lemma curv_pos {l r vl vr x : ℝ} (hlr : l < r) (hvr : 0 < vr) (hvlr : vr ≤ vl) :
    0 < curv l r vl vr x := by
  have h2 : max l (min r x) ≤ r := max_le hlr.le (min_le_left _ _)
  have hfrac_le : (max l (min r x) - l) / (r - l) ≤ 1 := by
    rw [div_le_one (sub_pos.mpr hlr)]
    linarith
  have hneg : vr - vl ≤ 0 := by linarith
  have hge : vr ≤ curv l r vl vr x := by
    unfold curv
    have : (vr - vl) * ((max l (min r x) - l) / (r - l)) ≥ (vr - vl) * 1 :=
      mul_le_mul_of_nonpos_left hfrac_le hneg
    linarith [mul_div_assoc (vr - vl) (max l (min r x) - l) (r - l)]
  linarith

lemma antitone_curv {l r vl vr : ℝ} (hlr : l < r) (hvlr : vr ≤ vl) :
    Antitone (curv l r vl vr) := by
  intro x y hxy
  unfold curv
  have hmono : max l (min r x) ≤ max l (min r y) :=
    max_le_max_left l (min_le_min_left r hxy)
  have hsub : (max l (min r x) - l) / (r - l) ≤ (max l (min r y) - l) / (r - l) :=
    div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hlr).le
  have hmul := mul_le_mul_of_nonpos_left hsub (show vr - vl ≤ 0 by linarith)
  linarith [mul_div_assoc (vr - vl) (max l (min r x) - l) (r - l),
            mul_div_assoc (vr - vl) (max l (min r y) - l) (r - l)]

/-- Exact integral of `curv l r vl vr` from `x0` to `x`. -/
noncomputable def drop (x0 l r vl vr x : ℝ) : ℝ :=
  if x ≤ l then
    vl * (x - x0)
  else if x ≤ r then
    vl * (l - x0) + vl * (x - l) + (vr - vl) / (2 * (r - l)) * (x - l) ^ 2
  else
    vl * (l - x0) + (vl + vr) / 2 * (r - l) + vr * (x - r)

lemma hasDerivAt_drop {x0 l r vl vr : ℝ} (hlr : l < r) (x : ℝ) :
    HasDerivAt (drop x0 l r vl vr) (curv l r vl vr x) x := by
  have hne : r - l ≠ 0 := (sub_pos.mpr hlr).ne'
  let f1 : ℝ → ℝ := fun t => vl * (t - x0)
  let f2 : ℝ → ℝ := fun t => vl * (l - x0) + vl * (t - l) + (vr - vl) / (2 * (r - l)) * (t - l) ^ 2
  let f3 : ℝ → ℝ := fun t => vl * (l - x0) + (vl + vr) / 2 * (r - l) + vr * (t - r)
  have hf1 : ∀ t, HasDerivAt f1 vl t := fun t => by
    have := ((hasDerivAt_id t).sub_const x0).const_mul vl
    simpa [f1] using this
  have hf2 : ∀ t, HasDerivAt f2 (vl + (vr - vl) * (t - l) / (r - l)) t := fun t => by
    have h1 := ((hasDerivAt_id t).sub_const l).const_mul vl
    have h2 := (((hasDerivAt_id t).sub_const l).pow 2).const_mul ((vr - vl) / (2 * (r - l)))
    have h3 := (h1.const_add (vl * (l - x0))).add h2
    refine h3.congr_deriv ?_
    simp only [id_eq]
    field_simp [hne]
    ring
  have hf3 : ∀ t, HasDerivAt f3 vr t := fun t => by
    have := (((hasDerivAt_id t).sub_const r).const_mul vr).const_add
      (vl * (l - x0) + (vl + vr) / 2 * (r - l))
    simpa [f3] using this
  by_cases hxl : x < l
  · rw [curv_of_le_left hxl.le hlr]
    refine (hf1 x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hxl] with t ht
    simp [drop, f1, (mem_Iio.mp ht).le]
  · push Not at hxl
    by_cases hxr : x < r
    · rw [curv_of_mem_Icc hxl hxr.le]
      rcases eq_or_lt_of_le hxl with hxeq | hxl'
      · rw [← hxeq]
        have hd2 : HasDerivAt f2 vl l := by
          have := hf2 l
          simpa using this
        have hgoal : vl + (vr - vl) * (l - l) / (r - l) = vl := by simp
        rw [hgoal]
        refine hasDerivAt_of_left_right (hf1 l) hd2 ?_ ?_ ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with t ht
          simp [drop, f1, mem_Iic.mp ht]
        · have hmem : Ico l r ∈ 𝓝[≥] l := Ico_mem_nhdsGE hlr
          filter_upwards [hmem] with t ⟨htl, htr⟩
          rcases eq_or_lt_of_le htl with hteq | htl'
          · rw [← hteq]; simp [drop, f2]
          · simp [drop, f2, not_le.mpr htl', htr.le]
        · simp [drop, f1]
        · simp [drop, f2]
      · refine (hf2 x).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hxl' hxr] with t ⟨htl, htr⟩
        simp [drop, f2, not_le.mpr htl, htr.le]
    · push Not at hxr
      rw [curv_of_right_le hxr hlr]
      rcases eq_or_lt_of_le hxr with hxeq | hxr'
      · rw [← hxeq]
        have hd2 : HasDerivAt f2 vr r := by
          have := hf2 r
          refine this.congr_deriv ?_
          field_simp [hne]; ring
        refine hasDerivAt_of_left_right hd2 (hf3 r) ?_ ?_ ?_ ?_
        · have hmem : Ioc l r ∈ 𝓝[≤] r := Ioc_mem_nhdsLE hlr
          filter_upwards [hmem] with t ⟨htl, htr⟩
          simp [drop, f2, not_le.mpr htl, htr]
        · filter_upwards [self_mem_nhdsWithin] with t ht
          rcases eq_or_lt_of_le (mem_Ici.mp ht) with hteq | ht'
          · rw [← hteq]; simp [drop, f3, not_le.mpr hlr]; field_simp [hne]; ring
          · simp [drop, f3, not_le.mpr (hlr.trans ht'), not_le.mpr ht']
        · simp [drop, f2, not_le.mpr hlr]
        · simp [drop, f3, not_le.mpr hlr]; field_simp [hne]; ring
      · refine (hf3 x).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hxr'] with t ht
        have htr : r < t := mem_Ioi.mp ht
        simp [drop, f3, not_le.mpr (hlr.trans htr), not_le.mpr htr]

/-- Marginal utility `u'(x) = c - drop(x)`. -/
noncomputable def mu (x0 c l r vl vr x : ℝ) : ℝ :=
  c - drop x0 l r vl vr x

lemma hasDerivAt_mu {x0 c l r vl vr : ℝ} (hlr : l < r) (x : ℝ) :
    HasDerivAt (mu x0 c l r vl vr) (-curv l r vl vr x) x := by
  have h := (hasDerivAt_const x c).sub (hasDerivAt_drop (x0 := x0) (vl := vl) (vr := vr) hlr x)
  exact h.congr_deriv (by ring)

lemma strictAnti_mu {x0 c l r vl vr : ℝ} (hlr : l < r) (hvr : 0 < vr) (hvlr : vr ≤ vl) :
    StrictAnti (mu x0 c l r vl vr) := by
  apply strictAnti_of_deriv_neg (f := mu x0 c l r vl vr)
  intro x
  rw [(hasDerivAt_mu hlr x).deriv]
  linarith [curv_pos hlr hvr hvlr (x := x)]

/-- Utility `u(x)`: exact piecewise-cubic antiderivative of `mu`. -/
noncomputable def util (x0 c l r vl vr x : ℝ) : ℝ :=
  if x ≤ l then
    c * (x - x0) - vl / 2 * (x - x0) ^ 2
  else if x ≤ r then
    let u_l := c * (l - x0) - vl / 2 * (l - x0) ^ 2
    let m_l := c - vl * (l - x0)
    u_l + m_l * (x - l) - vl / 2 * (x - l) ^ 2 - (vr - vl) / (6 * (r - l)) * (x - l) ^ 3
  else
    let u_l := c * (l - x0) - vl / 2 * (l - x0) ^ 2
    let m_l := c - vl * (l - x0)
    let u_r := u_l + m_l * (r - l) - vl / 2 * (r - l) ^ 2 - (vr - vl) / (6 * (r - l)) * (r - l) ^ 3
    let m_r := c - (vl * (l - x0) + (vl + vr) / 2 * (r - l))
    u_r + m_r * (x - r) - vr / 2 * (x - r) ^ 2

lemma hasDerivAt_util {x0 c l r vl vr : ℝ} (hlr : l < r) (x : ℝ) :
    HasDerivAt (util x0 c l r vl vr) (mu x0 c l r vl vr x) x := by
  have hne : r - l ≠ 0 := (sub_pos.mpr hlr).ne'
  let u_l := c * (l - x0) - vl / 2 * (l - x0) ^ 2
  let m_l := c - vl * (l - x0)
  let u_r := u_l + m_l * (r - l) - vl / 2 * (r - l) ^ 2 - (vr - vl) / (6 * (r - l)) * (r - l) ^ 3
  let m_r := c - (vl * (l - x0) + (vl + vr) / 2 * (r - l))
  let g1 : ℝ → ℝ := fun t => c * (t - x0) - vl / 2 * (t - x0) ^ 2
  let g2 : ℝ → ℝ := fun t => u_l + m_l * (t - l) - vl / 2 * (t - l) ^ 2 -
    (vr - vl) / (6 * (r - l)) * (t - l) ^ 3
  let g3 : ℝ → ℝ := fun t => u_r + m_r * (t - r) - vr / 2 * (t - r) ^ 2
  have hg1 : ∀ t, HasDerivAt g1 (c - vl * (t - x0)) t := fun t => by
    have h1 := ((hasDerivAt_id t).sub_const x0).const_mul c
    have h2 := (((hasDerivAt_id t).sub_const x0).pow 2).const_mul (vl / 2)
    refine (h1.sub h2).congr_deriv ?_
    simp only [id_eq]; ring
  have hg2 : ∀ t, HasDerivAt g2
      (c - (vl * (l - x0) + vl * (t - l) + (vr - vl) / (2 * (r - l)) * (t - l) ^ 2)) t :=
    fun t => by
      have h1 := (((hasDerivAt_id t).sub_const l).const_mul m_l).const_add u_l
      have h2 := (((hasDerivAt_id t).sub_const l).pow 2).const_mul (vl / 2)
      have h3 := (((hasDerivAt_id t).sub_const l).pow 3).const_mul ((vr - vl) / (6 * (r - l)))
      refine ((h1.sub h2).sub h3).congr_deriv ?_
      simp only [id_eq, m_l]
      field_simp [hne]
      ring
  have hg3 : ∀ t, HasDerivAt g3
      (c - (vl * (l - x0) + (vl + vr) / 2 * (r - l) + vr * (t - r))) t := fun t => by
    have h1 := (((hasDerivAt_id t).sub_const r).const_mul m_r).const_add u_r
    have h2 := (((hasDerivAt_id t).sub_const r).pow 2).const_mul (vr / 2)
    refine (h1.sub h2).congr_deriv ?_
    simp only [id_eq, m_r]; ring
  by_cases hxl : x < l
  · have hmu : mu x0 c l r vl vr x = c - vl * (x - x0) := by simp [mu, drop, hxl.le]
    rw [hmu]
    refine (hg1 x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hxl] with t ht
    simp [util, g1, (mem_Iio.mp ht).le]
  · push Not at hxl
    by_cases hxr : x < r
    · rcases eq_or_lt_of_le hxl with hxeq | hxl'
      · rw [← hxeq]
        have hmu : mu x0 c l r vl vr l = c - vl * (l - x0) := by simp [mu, drop]
        rw [hmu]
        have hd2 : HasDerivAt g2 (c - vl * (l - x0)) l :=
          (hg2 l).congr_deriv (by ring)
        refine hasDerivAt_of_left_right (hg1 l) hd2 ?_ ?_ ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with t ht
          simp [util, g1, mem_Iic.mp ht]
        · have hmem : Ico l r ∈ 𝓝[≥] l := Ico_mem_nhdsGE hlr
          filter_upwards [hmem] with t ⟨htl, htr⟩
          rcases eq_or_lt_of_le htl with hteq | htl'
          · rw [← hteq]; simp [util, g2, u_l]
          · simp [util, g2, u_l, m_l, not_le.mpr htl', htr.le]
        · simp [util, g1]
        · simp [util, g2, u_l]
      · have hmu : mu x0 c l r vl vr x =
            c - (vl * (l - x0) + vl * (x - l) + (vr - vl) / (2 * (r - l)) * (x - l) ^ 2) := by
          simp [mu, drop, not_le.mpr hxl', hxr.le]
        rw [hmu]
        refine (hg2 x).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hxl' hxr] with t ⟨htl, htr⟩
        simp [util, g2, u_l, m_l, not_le.mpr htl, htr.le]
    · push Not at hxr
      rcases eq_or_lt_of_le hxr with hxeq | hxr'
      · rw [← hxeq]
        have hmu : mu x0 c l r vl vr r =
            c - (vl * (l - x0) + (vl + vr) / 2 * (r - l)) := by
          simp [mu, drop, not_le.mpr hlr]; field_simp [hne]; ring
        rw [hmu]
        have hd2 : HasDerivAt g2 (c - (vl * (l - x0) + (vl + vr) / 2 * (r - l))) r :=
          (hg2 r).congr_deriv (by field_simp [hne]; ring)
        have hd3 : HasDerivAt g3 (c - (vl * (l - x0) + (vl + vr) / 2 * (r - l))) r :=
          (hg3 r).congr_deriv (by ring)
        refine hasDerivAt_of_left_right hd2 hd3 ?_ ?_ ?_ ?_
        · have hmem : Ioc l r ∈ 𝓝[≤] r := Ioc_mem_nhdsLE hlr
          filter_upwards [hmem] with t ⟨htl, htr⟩
          simp [util, g2, u_l, m_l, not_le.mpr htl, htr]
        · filter_upwards [self_mem_nhdsWithin] with t ht
          rcases eq_or_lt_of_le (mem_Ici.mp ht) with hteq | ht'
          · rw [← hteq]; simp [util, g3, u_r, u_l, m_l, not_le.mpr hlr]
          · simp [util, g3, u_r, u_l, m_l, m_r, not_le.mpr (hlr.trans ht'), not_le.mpr ht']
        · simp [util, g2, u_l, m_l, not_le.mpr hlr]
        · simp [util, g3, u_r, u_l, m_l, not_le.mpr hlr]
      · have hmu : mu x0 c l r vl vr x =
            c - (vl * (l - x0) + (vl + vr) / 2 * (r - l) + vr * (x - r)) := by
          simp [mu, drop, not_le.mpr (hlr.trans hxr'), not_le.mpr hxr']
        rw [hmu]
        refine (hg3 x).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hxr'] with t ht
        have htr : r < t := mem_Ioi.mp ht
        simp [util, g3, u_r, u_l, m_l, m_r, not_le.mpr (hlr.trans htr), not_le.mpr htr]

lemma deriv_util_eq {x0 c l r vl vr : ℝ} (hlr : l < r) :
    deriv (util x0 c l r vl vr) = mu x0 c l r vl vr := by
  funext x; exact (hasDerivAt_util hlr x).deriv

lemma deriv_mu_eq {x0 c l r vl vr : ℝ} (hlr : l < r) :
    deriv (mu x0 c l r vl vr) = fun x => -curv l r vl vr x := by
  funext x; exact (hasDerivAt_mu hlr x).deriv

/-- `util` is globally twice continuously differentiable (`C^2`). -/
theorem contDiff_two_util {x0 c l r vl vr : ℝ} (hlr : l < r) :
    ContDiff ℝ 2 (util x0 c l r vl vr) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_util hlr x).differentiableAt, by simp, ?_⟩
  rw [deriv_util_eq hlr, show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_mu hlr x).differentiableAt, by simp, ?_⟩
  rw [deriv_mu_eq hlr, contDiff_zero]
  exact (continuous_curv l r vl vr).neg

/-- `util` is strictly concave on all of `ℝ`. -/
theorem strictConcaveOn_util {x0 c l r vl vr : ℝ}
    (hlr : l < r) (hvr : 0 < vr) (hvlr : vr ≤ vl) :
    StrictConcaveOn ℝ Set.univ (util x0 c l r vl vr) :=
  strictConcaveOn_univ_of_hasDerivAt_strictAnti
    (hasDerivAt_util hlr)
    (strictAnti_mu hlr hvr hvlr)

/-- `util` is strictly increasing on `(0, upper]` whenever `u'(upper) > 0`. -/
theorem strictMonoOn_util_Ioc {x0 c l r vl vr upper : ℝ}
    (hlr : l < r) (hvr : 0 < vr) (hvlr : vr ≤ vl) (hpos : 0 < mu x0 c l r vl vr upper) :
    StrictMonoOn (util x0 c l r vl vr) (Set.Ioc 0 upper) := by
  have hanti := strictAnti_mu (x0 := x0) (c := c) hlr hvr hvlr
  have hcont : Continuous (util x0 c l r vl vr) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_util hlr t).differentiableAt.continuousAt
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 upper) hcont.continuousOn ?_
  intro x hx
  rw [interior_Ioc] at hx
  rw [(hasDerivAt_util hlr x).deriv]
  exact lt_trans hpos (hanti hx.2)

/-- `u''' ≥ 0` wherever `u'''` exists (since `u'' = -curv` is monotone nondecreasing). -/
theorem third_deriv_nonneg_util {x0 c l r vl vr : ℝ}
    (hlr : l < r) (hvlr : vr ≤ vl) {x d : ℝ}
    (hd : HasDerivAt (deriv (deriv (util x0 c l r vl vr))) d x) :
    0 ≤ d := by
  rw [deriv_util_eq hlr, deriv_mu_eq hlr] at hd
  exact hasDerivAt_nonneg_of_monotone ((antitone_curv hlr hvlr).neg) hd

/-! ## 3. The 3-trader counterexample -/

/-- Seller's curvature `v_s`, marginal utility `u_s'`, and utility `u_s`. -/
noncomputable def vS : ℝ → ℝ := curv (11/10) (7/5) 9 1
noncomputable def muS : ℝ → ℝ := mu 1 13 (11/10) (7/5) 9 1
noncomputable def uS : ℝ → ℝ := util 1 13 (11/10) (7/5) 9 1

/-- Buyer's curvature `v_b`, marginal utility `u_b'`, and utility `u_b`. -/
noncomputable def vB : ℝ → ℝ := curv (51/10) (59/10) 6 2
noncomputable def muB : ℝ → ℝ := mu 5 40 (51/10) (59/10) 6 2
noncomputable def uB : ℝ → ℝ := util 5 40 (51/10) (59/10) 6 2

/-- The 3-trader profile: two identical sellers (0, 1) and one buyer (2). -/
noncomputable def vT : Fin 3 → ℝ → ℝ := ![vS, vS, vB]
noncomputable def muT : Fin 3 → ℝ → ℝ := ![muS, muS, muB]
noncomputable def uT : Fin 3 → ℝ → ℝ := ![uS, uS, uB]

/-- Mean endowment vector `(4, 4, 1)`. -/
def e0 : Fin 3 → ℝ := ![4, 4, 1]

/-- Cycle belief profiles `A = (3, 3, 6)` and `B = (3, 3, 2)`. -/
def lamA : Fin 3 → ℝ := ![3, 3, 6]
def lamB : Fin 3 → ℝ := ![3, 3, 2]

/-- Affine intercepts and constant curvatures in region A (`x_0, x_1 ≥ 1.4`, `x_2 ≤ 5.1`). -/
def aA : Fin 3 → ℝ := ![12, 12, 70]
def vA : Fin 3 → ℝ := ![1, 1, 6]

/-- Affine intercepts and constant curvatures in region B (`x_0, x_1 ≤ 1.1`, `x_2 ≥ 5.9`). -/
def aB : Fin 3 → ℝ := ![22, 22, 48]
def vBconst : Fin 3 → ℝ := ![9, 9, 2]

/-- Cycle holdings at `e0`. -/
def xA0 : Fin 3 → ℝ := ![2, 2, 5]
def xB0 : Fin 3 → ℝ := ![1, 1, 7]

lemma lamA_pos (i : Fin 3) : 0 < lamA i := by fin_cases i <;> norm_num [lamA]
lemma lamB_pos (i : Fin 3) : 0 < lamB i := by fin_cases i <;> norm_num [lamB]
lemma vA_pos (i : Fin 3) : 0 < vA i := by fin_cases i <;> norm_num [vA]
lemma vBconst_pos (i : Fin 3) : 0 < vBconst i := by fin_cases i <;> norm_num [vBconst]

lemma lamA_ne_lamB : lamA ≠ lamB := by
  intro h
  have := congrFun h 2
  norm_num [lamA, lamB] at this

/-! ### Regularity properties of the 3 utilities -/

theorem contDiff_two_uT (i : Fin 3) : ContDiff ℝ 2 (uT i) := by
  fin_cases i
  · exact contDiff_two_util (by norm_num)
  · exact contDiff_two_util (by norm_num)
  · exact contDiff_two_util (by norm_num)

theorem strictConcaveOn_uT (i : Fin 3) : StrictConcaveOn ℝ Set.univ (uT i) := by
  fin_cases i
  · exact strictConcaveOn_util (by norm_num) (by norm_num) (by norm_num)
  · exact strictConcaveOn_util (by norm_num) (by norm_num) (by norm_num)
  · exact strictConcaveOn_util (by norm_num) (by norm_num) (by norm_num)

theorem strictAnti_muT (i : Fin 3) : StrictAnti (muT i) := by
  fin_cases i
  · exact strictAnti_mu (by norm_num) (by norm_num) (by norm_num)
  · exact strictAnti_mu (by norm_num) (by norm_num) (by norm_num)
  · exact strictAnti_mu (by norm_num) (by norm_num) (by norm_num)

theorem strictMonoOn_uT (i : Fin 3) : StrictMonoOn (uT i) (Set.Ioc 0 (91/10)) := by
  fin_cases i
  · exact strictMonoOn_util_Ioc (by norm_num) (by norm_num) (by norm_num) (by norm_num [mu, drop])
  · exact strictMonoOn_util_Ioc (by norm_num) (by norm_num) (by norm_num) (by norm_num [mu, drop])
  · exact strictMonoOn_util_Ioc (by norm_num) (by norm_num) (by norm_num) (by norm_num [mu, drop])

theorem third_deriv_nonneg_uT (i : Fin 3) {x d : ℝ}
    (hd : HasDerivAt (deriv (deriv (uT i))) d x) : 0 ≤ d := by
  fin_cases i
  · exact third_deriv_nonneg_util (by norm_num) (by norm_num) hd
  · exact third_deriv_nonneg_util (by norm_num) (by norm_num) hd
  · exact third_deriv_nonneg_util (by norm_num) (by norm_num) hd

/-! ### Exact values on the constant-curvature regions -/

lemma muS_of_ge {x : ℝ} (hx : (7/5 : ℝ) ≤ x) : muS x = 12 - x := by
  unfold muS mu drop
  by_cases h1 : x ≤ 11/10
  · linarith
  · by_cases h2 : x ≤ 7/5
    · have : x = 7/5 := le_antisymm h2 hx
      subst this; norm_num
    · simp only [h1, h2, ↓reduceIte]; ring

lemma muS_of_le {x : ℝ} (hx : x ≤ (11/10 : ℝ)) : muS x = 22 - 9 * x := by
  unfold muS mu drop
  simp only [hx, ↓reduceIte]; ring

lemma muB_of_le {x : ℝ} (hx : x ≤ (51/10 : ℝ)) : muB x = 70 - 6 * x := by
  unfold muB mu drop
  simp only [hx, ↓reduceIte]; ring

lemma muB_of_ge {x : ℝ} (hx : (59/10 : ℝ) ≤ x) : muB x = 48 - 2 * x := by
  unfold muB mu drop
  by_cases h1 : x ≤ 51/10
  · linarith
  · by_cases h2 : x ≤ 59/10
    · have : x = 59/10 := le_antisymm h2 hx
      subst this; norm_num
    · simp only [h1, h2, ↓reduceIte]; ring

lemma vS_of_ge {x : ℝ} (hx : (7/5 : ℝ) ≤ x) : vS x = 1 :=
  curv_of_right_le hx (by norm_num)

lemma vS_of_le {x : ℝ} (hx : x ≤ (11/10 : ℝ)) : vS x = 9 :=
  curv_of_le_left hx (by norm_num)

lemma vB_of_le {x : ℝ} (hx : x ≤ (51/10 : ℝ)) : vB x = 6 :=
  curv_of_le_left hx (by norm_num)

lemma vB_of_ge {x : ℝ} (hx : (59/10 : ℝ) ≤ x) : vB x = 2 :=
  curv_of_right_le hx (by norm_num)

/-! ### Exact verification of the 2-period cycle at `e0 = (4, 4, 1)` -/

theorem isEquilibrium_A : IsEquilibrium muT e0 lamA xA0 16 := by
  refine ⟨?_, ?_⟩
  · simp [Fin.sum_univ_three, xA0, e0]; norm_num
  · intro i
    fin_cases i
    · simp [muT, e0, lamA, xA0]; rw [muS_of_ge (by norm_num)]; norm_num
    · simp [muT, e0, lamA, xA0]; rw [muS_of_ge (by norm_num)]; norm_num
    · simp [muT, e0, lamA, xA0]; rw [muB_of_le (by norm_num)]; norm_num

theorem isEquilibrium_B : IsEquilibrium muT e0 lamB xB0 22 := by
  refine ⟨?_, ?_⟩
  · simp [Fin.sum_univ_three, xB0, e0]; norm_num
  · intro i
    fin_cases i
    · simp [muT, e0, lamB, xB0]; rw [muS_of_le (by norm_num)]; norm_num
    · simp [muT, e0, lamB, xB0]; rw [muS_of_le (by norm_num)]; norm_num
    · simp [muT, e0, lamB, xB0]; rw [muB_of_ge (by norm_num)]; norm_num

theorem constMap_A_eq_B : constMap vA lamA = lamB := by
  funext i
  fin_cases i
  · simp [constMap, vA, lamA, lamB, Finset.sum_erase_eq_sub, Fin.sum_univ_three]; norm_num
  · simp [constMap, vA, lamA, lamB, Finset.sum_erase_eq_sub, Fin.sum_univ_three]; norm_num
  · simp [constMap, vA, lamA, lamB, Finset.sum_erase_eq_sub, Fin.sum_univ_three]; norm_num

theorem constMap_B_eq_A : constMap vBconst lamB = lamA := by
  funext i
  fin_cases i
  · simp [constMap, vBconst, lamA, lamB, Finset.sum_erase_eq_sub, Fin.sum_univ_three]; norm_num
  · simp [constMap, vBconst, lamA, lamB, Finset.sum_erase_eq_sub, Fin.sum_univ_three]; norm_num
  · simp [constMap, vBconst, lamA, lamB, Finset.sum_erase_eq_sub, Fin.sum_univ_three]; norm_num

theorem trueImpact_A0 : trueImpact vT lamA xA0 = lamB := by
  rw [trueImpact_eq_constMap (vc := vA)]
  · exact constMap_A_eq_B
  · intro i
    fin_cases i
    · exact vS_of_ge (by norm_num [xA0])
    · exact vS_of_ge (by norm_num [xA0])
    · exact vB_of_le (by norm_num [xA0])

theorem trueImpact_B0 : trueImpact vT lamB xB0 = lamA := by
  rw [trueImpact_eq_constMap (vc := vBconst)]
  · exact constMap_B_eq_A
  · intro i
    fin_cases i
    · exact vS_of_le (by norm_num [xB0])
    · exact vS_of_le (by norm_num [xB0])
    · exact vB_of_ge (by norm_num [xB0])

/-! ## 4. Closed-form constant-curvature equilibrium and IV ratio -/

/-- Closed-form clearing price when `u'_i(x_i) = a_i - v_i x_i`. -/
noncomputable def pLin (a v e lam : Fin 3 → ℝ) : ℝ :=
  (∑ i : Fin 3, (a i + lam i * e i) / (v i + lam i) - ∑ i : Fin 3, e i) /
    (∑ i : Fin 3, 1 / (v i + lam i))

/-- Closed-form equilibrium holding when `u'_i(x_i) = a_i - v_i x_i`. -/
noncomputable def xLin (a v e lam : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (a i + lam i * e i - pLin a v e lam) / (v i + lam i)

/-- Closed-form trade `q_i = x_i - e_i`. -/
noncomputable def qLin (a v e lam : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  xLin a v e lam i - e i

lemma sum_xLin {a v e lam : Fin 3 → ℝ} (hv : ∀ i, 0 < v i) (hlam : ∀ i, 0 < lam i) :
    ∑ i : Fin 3, xLin a v e lam i = ∑ i : Fin 3, e i := by
  have hSpos : 0 < ∑ i : Fin 3, 1 / (v i + lam i) :=
    Finset.sum_pos (fun i _ => div_pos one_pos (add_pos (hv i) (hlam i))) Finset.univ_nonempty
  have hSne : (∑ i : Fin 3, 1 / (v i + lam i)) ≠ 0 := hSpos.ne'
  have hsplit : ∑ i : Fin 3, xLin a v e lam i =
      (∑ i : Fin 3, (a i + lam i * e i) / (v i + lam i)) -
        pLin a v e lam * (∑ i : Fin 3, 1 / (v i + lam i)) := by
    simp only [xLin, sub_div, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro i _; ring
  rw [hsplit, pLin, div_mul_cancel₀ _ hSne]
  ring

lemma foc_xLin {a v e lam : Fin 3 → ℝ} (hv : ∀ i, 0 < v i) (hlam : ∀ i, 0 < lam i) (i : Fin 3) :
    a i - v i * xLin a v e lam i = pLin a v e lam + lam i * (xLin a v e lam i - e i) := by
  have hne : v i + lam i ≠ 0 := (add_pos (hv i) (hlam i)).ne'
  simp only [xLin]
  field_simp [hne]
  ring

/-- Exact IV slope identity (eq. (2) + Remark 3): in a constant-curvature region,
the derivative of price w.r.t. `e_i` equals `constMap v lam i` times the derivative of
own trade `q_i` w.r.t. `e_i`, and the instrument slope `∂q_i/∂e_i` is strictly negative. -/
theorem iv_slope_identity {v lam : Fin 3 → ℝ} (hv : ∀ i, 0 < v i) (hlam : ∀ i, 0 < lam i)
    (i : Fin 3) :
    let m : Fin 3 → ℝ := fun j => 1 / (v j + lam j)
    let S : ℝ := ∑ j : Fin 3, m j
    let S_minus : ℝ := ∑ j ∈ Finset.univ.erase i, m j
    let dp : ℝ := - v i * m i / S
    let dq : ℝ := - v i * m i * S_minus / S
    dq < 0 ∧ dp / dq = constMap v lam i := by
  intro m S S_minus dp dq
  have hm_pos : ∀ j, 0 < m j := fun j => div_pos one_pos (add_pos (hv j) (hlam j))
  have hS_pos : 0 < S := Finset.sum_pos (fun j _ => hm_pos j) Finset.univ_nonempty
  have hSm_pos : 0 < S_minus :=
    Finset.sum_pos (fun j _ => hm_pos j)
      ⟨if i = 0 then 1 else 0, by simp [Finset.mem_erase]; fin_cases i <;> decide⟩
  have hdq_neg : dq < 0 := by
    apply div_neg_of_neg_of_pos
    · have : 0 < v i * m i * S_minus := mul_pos (mul_pos (hv i) (hm_pos i)) hSm_pos
      linarith
    · exact hS_pos
  refine ⟨hdq_neg, ?_⟩
  have hne : v i * m i ≠ 0 := (mul_pos (hv i) (hm_pos i)).ne'
  simp only [dp, dq, constMap, m, S_minus]
  field_simp [hS_pos.ne', hSm_pos.ne', (hv i).ne', (add_pos (hv i) (hlam i)).ne']

/-! ### Explicit endowment/belief box radii -/

/-- Explicit endowment half-width `ε₀ = 1/100`. -/
noncomputable def eps0 : ℝ := 1 / 100

/-- Explicit log-belief half-width `η = 1/200`. -/
noncomputable def eta : ℝ := 1 / 200

lemma belief_bounds_of_mem {c lam : Fin 3 → ℝ} {i : Fin 3}
    (hc : 0 < c i) (hmem : lam ∈ beliefBox c eta) :
    (99 / 100 : ℝ) * c i ≤ lam i ∧ lam i ≤ (101 / 100 : ℝ) * c i := by
  have h := abs_le.mp (hmem.2 i)
  have hlo : Real.log (c i) - 1 / 200 ≤ Real.log (lam i) := by
    simp only [eta] at h; linarith
  have hhi : Real.log (lam i) ≤ Real.log (c i) + 1 / 200 := by
    simp only [eta] at h; linarith
  constructor
  · calc (99 / 100 : ℝ) * c i
        ≤ Real.exp (-(1 / 200 : ℝ)) * c i :=
          mul_le_mul_of_nonneg_right le_exp_neg_one_div_200 hc.le
      _ = Real.exp (Real.log (c i) - 1 / 200) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hc, mul_comm]
      _ ≤ Real.exp (Real.log (lam i)) := Real.exp_le_exp.mpr hlo
      _ = lam i := Real.exp_log (hmem.1 i)
  · calc lam i
        = Real.exp (Real.log (lam i)) := (Real.exp_log (hmem.1 i)).symm
      _ ≤ Real.exp (Real.log (c i) + 1 / 200) := Real.exp_le_exp.mpr hhi
      _ = Real.exp (1 / 200 : ℝ) * c i := by
          rw [Real.exp_add, Real.exp_log hc, mul_comm]
      _ ≤ (101 / 100 : ℝ) * c i :=
          mul_le_mul_of_nonneg_right exp_one_div_200_le hc.le

/-- In region A, for all `e ∈ endowBox e0 eps0` and `lam ∈ beliefBox lamA eta`,
the closed-form holdings stay strictly inside the quadratic region `(x_0, x_1 > 1.4, x_2 < 5.1)`. -/
theorem xLin_A_in_region {e lam : Fin 3 → ℝ}
    (he : e ∈ endowBox e0 eps0) (hlam : lam ∈ beliefBox lamA eta) :
    (7/5 : ℝ) < xLin aA vA e lam 0 ∧
    (7/5 : ℝ) < xLin aA vA e lam 1 ∧
    xLin aA vA e lam 2 < (51/10 : ℝ) := by
  have he0 := abs_le.mp (he 0)
  have he1 := abs_le.mp (he 1)
  have he2 := abs_le.mp (he 2)
  have hl0 := belief_bounds_of_mem (lamA_pos 0) hlam
  have hl1 := belief_bounds_of_mem (lamA_pos 1) hlam
  have hl2 := belief_bounds_of_mem (lamA_pos 2) hlam
  simp only [e0, eps0, lamA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at he0 he1 he2 hl0 hl1 hl2
  have hd0 : 0 < 1 + lam 0 := by linarith
  have hd1 : 0 < 1 + lam 1 := by linarith
  have hd2 : 0 < 6 + lam 2 := by linarith
  have hS_eq : ∑ i : Fin 3, 1 / (vA i + lam i) =
      1 / (1 + lam 0) + 1 / (1 + lam 1) + 1 / (6 + lam 2) := by
    rw [Fin.sum_univ_three]
    simp [vA]
  have hS_lo : (579 / 1000 : ℝ) ≤ ∑ i : Fin 3, 1 / (vA i + lam i) := by
    rw [hS_eq]
    have h0 : (100 / 403 : ℝ) ≤ 1 / (1 + lam 0) :=
      (div_le_div_iff₀ (by norm_num) hd0).mpr (by linarith)
    have h1 : (100 / 403 : ℝ) ≤ 1 / (1 + lam 1) :=
      (div_le_div_iff₀ (by norm_num) hd1).mpr (by linarith)
    have h2 : (100 / 1206 : ℝ) ≤ 1 / (6 + lam 2) :=
      (div_le_div_iff₀ (by norm_num) hd2).mpr (by linarith)
    linarith
  have hS_hi : ∑ i : Fin 3, 1 / (vA i + lam i) ≤ (588 / 1000 : ℝ) := by
    rw [hS_eq]
    have h0 : 1 / (1 + lam 0) ≤ (100 / 397 : ℝ) :=
      (div_le_div_iff₀ hd0 (by norm_num)).mpr (by linarith)
    have h1 : 1 / (1 + lam 1) ≤ (100 / 397 : ℝ) :=
      (div_le_div_iff₀ hd1 (by norm_num)).mpr (by linarith)
    have h2 : 1 / (6 + lam 2) ≤ (100 / 1194 : ℝ) :=
      (div_le_div_iff₀ hd2 (by norm_num)).mpr (by linarith)
    linarith
  have hS : (0 : ℝ) < ∑ i : Fin 3, 1 / (vA i + lam i) := by linarith
  have hnum_eq : ∑ i : Fin 3, (aA i + lam i * e i) / (vA i + lam i) - ∑ i : Fin 3, e i =
      (12 + lam 0 * e 0) / (1 + lam 0) + (12 + lam 1 * e 1) / (1 + lam 1) +
        (70 + lam 2 * e 2) / (6 + lam 2) - (e 0 + e 1 + e 2) := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp [aA, vA]
  have hnum_lo : (90 / 10 : ℝ) ≤
      ∑ i : Fin 3, (aA i + lam i * e i) / (vA i + lam i) - ∑ i : Fin 3, e i := by
    rw [hnum_eq]
    have h0 : (590 / 100 : ℝ) ≤ (12 + lam 0 * e 0) / (1 + lam 0) :=
      (le_div_iff₀ hd0).mpr (by nlinarith)
    have h1 : (590 / 100 : ℝ) ≤ (12 + lam 1 * e 1) / (1 + lam 1) :=
      (le_div_iff₀ hd1).mpr (by nlinarith)
    have h2 : (625 / 100 : ℝ) ≤ (70 + lam 2 * e 2) / (6 + lam 2) :=
      (le_div_iff₀ hd2).mpr (by nlinarith)
    linarith
  have hnum_hi :
      ∑ i : Fin 3, (aA i + lam i * e i) / (vA i + lam i) - ∑ i : Fin 3, e i ≤ (962 / 100 : ℝ) := by
    rw [hnum_eq]
    have h0 : (12 + lam 0 * e 0) / (1 + lam 0) ≤ (610 / 100 : ℝ) :=
      (div_le_iff₀ hd0).mpr (by nlinarith)
    have h1 : (12 + lam 1 * e 1) / (1 + lam 1) ≤ (610 / 100 : ℝ) :=
      (div_le_iff₀ hd1).mpr (by nlinarith)
    have h2 : (70 + lam 2 * e 2) / (6 + lam 2) ≤ (638 / 100 : ℝ) :=
      (div_le_iff₀ hd2).mpr (by nlinarith)
    linarith
  have hp_lo : (153 / 10 : ℝ) ≤ pLin aA vA e lam := by
    unfold pLin; rw [le_div_iff₀ hS]; nlinarith
  have hp_hi : pLin aA vA e lam ≤ (167 / 10 : ℝ) := by
    unfold pLin; rw [div_le_iff₀ hS]; nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have h : xLin aA vA e lam 0 = (12 + lam 0 * e 0 - pLin aA vA e lam) / (1 + lam 0) := rfl
    rw [h, lt_div_iff₀ hd0]; nlinarith
  · have h : xLin aA vA e lam 1 = (12 + lam 1 * e 1 - pLin aA vA e lam) / (1 + lam 1) := rfl
    rw [h, lt_div_iff₀ hd1]; nlinarith
  · have h : xLin aA vA e lam 2 = (70 + lam 2 * e 2 - pLin aA vA e lam) / (6 + lam 2) := rfl
    rw [h, div_lt_iff₀ hd2]; nlinarith

/-- In region B, for all `e ∈ endowBox e0 eps0` and `lam ∈ beliefBox lamB eta`,
the closed-form holdings stay strictly inside the quadratic region `(x_0, x_1 < 1.1, x_2 > 5.9)`. -/
theorem xLin_B_in_region {e lam : Fin 3 → ℝ}
    (he : e ∈ endowBox e0 eps0) (hlam : lam ∈ beliefBox lamB eta) :
    xLin aB vBconst e lam 0 < (11/10 : ℝ) ∧
    xLin aB vBconst e lam 1 < (11/10 : ℝ) ∧
    (59/10 : ℝ) < xLin aB vBconst e lam 2 := by
  have he0 := abs_le.mp (he 0)
  have he1 := abs_le.mp (he 1)
  have he2 := abs_le.mp (he 2)
  have hl0 := belief_bounds_of_mem (lamB_pos 0) hlam
  have hl1 := belief_bounds_of_mem (lamB_pos 1) hlam
  have hl2 := belief_bounds_of_mem (lamB_pos 2) hlam
  simp only [e0, eps0, lamB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at he0 he1 he2 hl0 hl1 hl2
  have hd0 : 0 < 9 + lam 0 := by linarith
  have hd1 : 0 < 9 + lam 1 := by linarith
  have hd2 : 0 < 2 + lam 2 := by linarith
  have hS_eq : ∑ i : Fin 3, 1 / (vBconst i + lam i) =
      1 / (9 + lam 0) + 1 / (9 + lam 1) + 1 / (2 + lam 2) := by
    rw [Fin.sum_univ_three]
    simp [vBconst]
  have hS_lo : (410 / 1000 : ℝ) ≤ ∑ i : Fin 3, 1 / (vBconst i + lam i) := by
    rw [hS_eq]
    have h0 : (100 / 1203 : ℝ) ≤ 1 / (9 + lam 0) :=
      (div_le_div_iff₀ (by norm_num) hd0).mpr (by linarith)
    have h1 : (100 / 1203 : ℝ) ≤ 1 / (9 + lam 1) :=
      (div_le_div_iff₀ (by norm_num) hd1).mpr (by linarith)
    have h2 : (100 / 402 : ℝ) ≤ 1 / (2 + lam 2) :=
      (div_le_div_iff₀ (by norm_num) hd2).mpr (by linarith)
    linarith
  have hS_hi : ∑ i : Fin 3, 1 / (vBconst i + lam i) ≤ (422 / 1000 : ℝ) := by
    rw [hS_eq]
    have h0 : 1 / (9 + lam 0) ≤ (100 / 1197 : ℝ) :=
      (div_le_div_iff₀ hd0 (by norm_num)).mpr (by linarith)
    have h1 : 1 / (9 + lam 1) ≤ (100 / 1197 : ℝ) :=
      (div_le_div_iff₀ hd1 (by norm_num)).mpr (by linarith)
    have h2 : 1 / (2 + lam 2) ≤ (100 / 398 : ℝ) :=
      (div_le_div_iff₀ hd2 (by norm_num)).mpr (by linarith)
    linarith
  have hS : (0 : ℝ) < ∑ i : Fin 3, 1 / (vBconst i + lam i) := by linarith
  have hnum_eq : ∑ i : Fin 3, (aB i + lam i * e i) / (vBconst i + lam i) - ∑ i : Fin 3, e i =
      (22 + lam 0 * e 0) / (9 + lam 0) + (22 + lam 1 * e 1) / (9 + lam 1) +
        (48 + lam 2 * e 2) / (2 + lam 2) - (e 0 + e 1 + e 2) := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp [aB, vBconst]
  have hnum_lo : (895 / 100 : ℝ) ≤
      ∑ i : Fin 3, (aB i + lam i * e i) / (vBconst i + lam i) - ∑ i : Fin 3, e i := by
    rw [hnum_eq]
    have h0 : (280 / 100 : ℝ) ≤ (22 + lam 0 * e 0) / (9 + lam 0) :=
      (le_div_iff₀ hd0).mpr (by nlinarith)
    have h1 : (280 / 100 : ℝ) ≤ (22 + lam 1 * e 1) / (9 + lam 1) :=
      (le_div_iff₀ hd1).mpr (by nlinarith)
    have h2 : (1240 / 100 : ℝ) ≤ (48 + lam 2 * e 2) / (2 + lam 2) :=
      (le_div_iff₀ hd2).mpr (by nlinarith)
    linarith
  have hnum_hi :
      ∑ i : Fin 3, (aB i + lam i * e i) / (vBconst i + lam i) - ∑ i : Fin 3, e i ≤ (94 / 10 : ℝ) := by
    rw [hnum_eq]
    have h0 : (22 + lam 0 * e 0) / (9 + lam 0) ≤ (286 / 100 : ℝ) :=
      (div_le_iff₀ hd0).mpr (by nlinarith)
    have h1 : (22 + lam 1 * e 1) / (9 + lam 1) ≤ (286 / 100 : ℝ) :=
      (div_le_iff₀ hd1).mpr (by nlinarith)
    have h2 : (48 + lam 2 * e 2) / (2 + lam 2) ≤ (1260 / 100 : ℝ) :=
      (div_le_iff₀ hd2).mpr (by nlinarith)
    linarith
  have hp_lo : (21 : ℝ) ≤ pLin aB vBconst e lam := by
    unfold pLin; rw [le_div_iff₀ hS]; nlinarith
  have hp_hi : pLin aB vBconst e lam ≤ (23 : ℝ) := by
    unfold pLin; rw [div_le_iff₀ hS]; nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have h : xLin aB vBconst e lam 0 = (22 + lam 0 * e 0 - pLin aB vBconst e lam) / (9 + lam 0) := rfl
    rw [h, div_lt_iff₀ hd0]; nlinarith
  · have h : xLin aB vBconst e lam 1 = (22 + lam 1 * e 1 - pLin aB vBconst e lam) / (9 + lam 1) := rfl
    rw [h, div_lt_iff₀ hd1]; nlinarith
  · have h : xLin aB vBconst e lam 2 = (48 + lam 2 * e 2 - pLin aB vBconst e lam) / (2 + lam 2) := rfl
    rw [h, lt_div_iff₀ hd2]; nlinarith

/-- On `endowBox e0 eps0 × beliefBox lamA eta`, `(xLin, pLin)` is the unique equilibrium
and its true price impact is `constMap vA lam`, completely independent of `e`. -/
theorem equilibrium_and_impact_A {e lam : Fin 3 → ℝ}
    (he : e ∈ endowBox e0 eps0) (hlam : lam ∈ beliefBox lamA eta) :
    IsEquilibrium muT e lam (xLin aA vA e lam) (pLin aA vA e lam) ∧
    (∀ x p, IsEquilibrium muT e lam x p →
      trueImpact vT lam x = constMap vA lam) := by
  obtain ⟨hx0, hx1, hx2⟩ := xLin_A_in_region he hlam
  have heq : IsEquilibrium muT e lam (xLin aA vA e lam) (pLin aA vA e lam) := by
    refine ⟨sum_xLin vA_pos hlam.1, fun i => ?_⟩
    have hfoc := foc_xLin (a := aA) (e := e) vA_pos hlam.1 i
    fin_cases i
    · change muS (xLin aA vA e lam 0) = pLin aA vA e lam + lam 0 * (xLin aA vA e lam 0 - e 0)
      rw [muS_of_ge hx0.le]; simpa [aA, vA] using hfoc
    · change muS (xLin aA vA e lam 1) = pLin aA vA e lam + lam 1 * (xLin aA vA e lam 1 - e 1)
      rw [muS_of_ge hx1.le]; simpa [aA, vA] using hfoc
    · change muB (xLin aA vA e lam 2) = pLin aA vA e lam + lam 2 * (xLin aA vA e lam 2 - e 2)
      rw [muB_of_le hx2.le]; simpa [aA, vA] using hfoc
  refine ⟨heq, fun x p hx => ?_⟩
  have ⟨hx_eq, _⟩ := unique_equilibrium (u' := muT) strictAnti_muT hlam.1 hx heq
  subst hx_eq
  refine trueImpact_eq_constMap (fun i => ?_)
  fin_cases i
  · exact vS_of_ge hx0.le
  · exact vS_of_ge hx1.le
  · exact vB_of_le hx2.le

/-- On `endowBox e0 eps0 × beliefBox lamB eta`, `(xLin, pLin)` is the unique equilibrium
and its true price impact is `constMap vBconst lam`, completely independent of `e`. -/
theorem equilibrium_and_impact_B {e lam : Fin 3 → ℝ}
    (he : e ∈ endowBox e0 eps0) (hlam : lam ∈ beliefBox lamB eta) :
    IsEquilibrium muT e lam (xLin aB vBconst e lam) (pLin aB vBconst e lam) ∧
    (∀ x p, IsEquilibrium muT e lam x p →
      trueImpact vT lam x = constMap vBconst lam) := by
  obtain ⟨hx0, hx1, hx2⟩ := xLin_B_in_region he hlam
  have heq : IsEquilibrium muT e lam (xLin aB vBconst e lam) (pLin aB vBconst e lam) := by
    refine ⟨sum_xLin vBconst_pos hlam.1, fun i => ?_⟩
    have hfoc := foc_xLin (a := aB) (e := e) vBconst_pos hlam.1 i
    fin_cases i
    · change muS (xLin aB vBconst e lam 0) = pLin aB vBconst e lam + lam 0 * (xLin aB vBconst e lam 0 - e 0)
      rw [muS_of_le hx0.le]; simpa [aB, vBconst] using hfoc
    · change muS (xLin aB vBconst e lam 1) = pLin aB vBconst e lam + lam 1 * (xLin aB vBconst e lam 1 - e 1)
      rw [muS_of_le hx1.le]; simpa [aB, vBconst] using hfoc
    · change muB (xLin aB vBconst e lam 2) = pLin aB vBconst e lam + lam 2 * (xLin aB vBconst e lam 2 - e 2)
      rw [muB_of_ge hx2.le]; simpa [aB, vBconst] using hfoc
  refine ⟨heq, fun x p hx => ?_⟩
  have ⟨hx_eq, _⟩ := unique_equilibrium (u' := muT) strictAnti_muT hlam.1 hx heq
  subst hx_eq
  refine trueImpact_eq_constMap (fun i => ?_)
  fin_cases i
  · exact vS_of_le hx0.le
  · exact vS_of_le hx1.le
  · exact vB_of_ge hx2.le

/-! ## 5. Contraction in the log max-norm (Step 2) -/

/-- Exact derivative of the path `t ↦ logConstMap v ((1 - t) y + t z) i`. -/
lemma hasDerivAt_logConstMap_line {v y z : Fin 3 → ℝ} (hv : ∀ j, 0 < v j)
    (i : Fin 3) (t : ℝ) :
    let w : ℝ → Fin 3 → ℝ := fun s j => (1 - s) * y j + s * z j
    let m : Fin 3 → ℝ := fun j => 1 / (v j + Real.exp (w t j))
    let S : ℝ := ∑ j ∈ Finset.univ.erase i, m j
    HasDerivAt (fun s => logConstMap v (w s) i)
      ((∑ j ∈ Finset.univ.erase i,
        m j * (Real.exp (w t j) / (v j + Real.exp (w t j))) * (z j - y j)) / S) t := by
  intro w m S
  have hden_pos : ∀ j, 0 < v j + Real.exp (w t j) := fun j => add_pos (hv j) (Real.exp_pos _)
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun j _ => div_pos one_pos (hden_pos j))
      ⟨if i = 0 then 1 else 0, by simp [Finset.mem_erase]; fin_cases i <;> decide⟩
  have hterm : ∀ j : Fin 3,
      HasDerivAt (fun s => 1 / (v j + Real.exp (w s j)))
        (- m j * (Real.exp (w t j) / (v j + Real.exp (w t j))) * (z j - y j)) t := by
    intro j
    have hw_deriv : HasDerivAt (fun s => w s j) (z j - y j) t := by
      have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (y j)
      have h2 := (hasDerivAt_id t).mul_const (z j)
      refine (h1.add h2).congr_deriv ?_
      ring
    have hexp : HasDerivAt (fun s => v j + Real.exp (w s j))
        (Real.exp (w t j) * (z j - y j)) t :=
      (hw_deriv.exp).const_add (v j)
    have hinv : HasDerivAt (fun s => (v j + Real.exp (w s j))⁻¹)
        (-(Real.exp (w t j) * (z j - y j)) / (v j + Real.exp (w t j)) ^ 2) t :=
      hexp.inv (hden_pos j).ne'
    have hinv' : HasDerivAt (fun s => 1 / (v j + Real.exp (w s j)))
        (-(Real.exp (w t j) * (z j - y j)) / (v j + Real.exp (w t j)) ^ 2) t := by
      simpa only [one_div] using hinv
    refine hinv'.congr_deriv ?_
    simp only [m]
    field_simp [(hden_pos j).ne']
  have hsum : HasDerivAt (fun s => ∑ j ∈ Finset.univ.erase i, 1 / (v j + Real.exp (w s j)))
      (∑ j ∈ Finset.univ.erase i,
        - m j * (Real.exp (w t j) / (v j + Real.exp (w t j))) * (z j - y j)) t :=
    HasDerivAt.fun_sum fun j _ => hterm j
  have hlog : HasDerivAt (fun s => - Real.log (∑ j ∈ Finset.univ.erase i, 1 / (v j + Real.exp (w s j))))
      (- ((∑ j ∈ Finset.univ.erase i,
        - m j * (Real.exp (w t j) / (v j + Real.exp (w t j))) * (z j - y j)) / S)) t :=
    (hsum.log hS_pos.ne').neg
  have hfun : (fun s => logConstMap v (w s) i) =
      (fun s => - Real.log (∑ j ∈ Finset.univ.erase i, 1 / (v j + Real.exp (w s j)))) := by
    funext s
    simp only [logConstMap, constMap, one_div, Real.log_inv]
  rw [hfun]
  refine hlog.congr_deriv ?_
  rw [← neg_div, ← Finset.sum_neg_distrib]
  congr 1; apply Finset.sum_congr rfl; intro j _; ring

/-- Max-norm Lipschitz bound for `logConstMap v` on a convex log box. -/
theorem logConstMap_lipschitz {v c y z : Fin 3 → ℝ} {η K d : ℝ}
    (hv : ∀ j, 0 < v j) (hK : 0 ≤ K) (_hd : 0 ≤ d)
    (hy : y ∈ logBox c η) (hz : z ∈ logBox c η)
    (hdist : ∀ j, |z j - y j| ≤ d)
    (hbound : ∀ w ∈ logBox c η, ∀ j, Real.exp (w j) / (v j + Real.exp (w j)) ≤ K)
    (i : Fin 3) :
    |logConstMap v z i - logConstMap v y i| ≤ K * d := by
  let w : ℝ → Fin 3 → ℝ := fun s j => (1 - s) * y j + s * z j
  let g : ℝ → ℝ := fun s => logConstMap v (w s) i
  have hg_end : g 1 = logConstMap v z i ∧ g 0 = logConstMap v y i := by
    constructor <;> (simp [g, w])
  have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (s := Icc (0 : ℝ) 1) (C := K * d)
    (f' := fun t =>
      (∑ j ∈ Finset.univ.erase i,
        (1 / (v j + Real.exp (w t j))) * (Real.exp (w t j) / (v j + Real.exp (w t j))) *
          (z j - y j)) /
        (∑ j ∈ Finset.univ.erase i, 1 / (v j + Real.exp (w t j))))
    (fun t _ => (hasDerivAt_logConstMap_line hv i t).hasDerivWithinAt)
    (fun t ht => by
      have hw_mem : w t ∈ logBox c η :=
        convex_logBox c η hy hz (by linarith [ht.2]) ht.1 (by ring)
      let m : Fin 3 → ℝ := fun j => 1 / (v j + Real.exp (w t j))
      have hm_pos : ∀ j, 0 < m j := fun j => div_pos one_pos (add_pos (hv j) (Real.exp_pos _))
      have hS_pos : 0 < ∑ j ∈ Finset.univ.erase i, m j :=
        Finset.sum_pos (fun j _ => hm_pos j)
          ⟨if i = 0 then 1 else 0, by simp [Finset.mem_erase]; fin_cases i <;> decide⟩
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hS_pos, div_le_iff₀ hS_pos]
      calc |∑ j ∈ Finset.univ.erase i,
              m j * (Real.exp (w t j) / (v j + Real.exp (w t j))) * (z j - y j)|
          ≤ ∑ j ∈ Finset.univ.erase i,
              |m j * (Real.exp (w t j) / (v j + Real.exp (w t j))) * (z j - y j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.univ.erase i, m j * (K * d) := by
            apply Finset.sum_le_sum; intro j _
            have hf_nn : 0 ≤ Real.exp (w t j) / (v j + Real.exp (w t j)) :=
              div_nonneg (Real.exp_pos _).le (add_pos (hv j) (Real.exp_pos _)).le
            rw [abs_mul, abs_mul, abs_of_pos (hm_pos j), abs_of_nonneg hf_nn, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (hbound (w t) hw_mem j) (hdist j) (abs_nonneg _) hK)
              (hm_pos j).le
        _ = K * d * ∑ j ∈ Finset.univ.erase i, m j := by
            rw [← Finset.sum_mul, mul_comm])
    (convex_Icc 0 1)
    ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩
  rw [hg_end.1, hg_end.2, Real.norm_eq_abs, Real.norm_eq_abs] at hnorm
  simpa using hnorm

/-- On the log box around `lamA`, the elasticity factor is at most `4/5`. -/
lemma factor_bound_A {w : Fin 3 → ℝ} (hw : w ∈ logBox (fun j => Real.log (lamA j)) eta) (j : Fin 3) :
    Real.exp (w j) / (vA j + Real.exp (w j)) ≤ (4 / 5 : ℝ) := by
  have hden : 0 < vA j + Real.exp (w j) := add_pos (vA_pos j) (Real.exp_pos _)
  rw [div_le_iff₀ hden]
  have hhi : w j ≤ Real.log (lamA j) + 1 / 200 := by
    have := (abs_le.mp (hw j)).2; simp only [eta] at this; linarith
  have hexp_le : Real.exp (w j) ≤ (101 / 100 : ℝ) * lamA j := by
    calc Real.exp (w j)
        ≤ Real.exp (Real.log (lamA j) + 1 / 200) := Real.exp_le_exp.mpr hhi
      _ = Real.exp (1 / 200 : ℝ) * lamA j := by
          rw [Real.exp_add, Real.exp_log (lamA_pos j), mul_comm]
      _ ≤ (101 / 100 : ℝ) * lamA j :=
          mul_le_mul_of_nonneg_right exp_one_div_200_le (lamA_pos j).le
  fin_cases j <;>
    (change Real.exp (w _) ≤ (4 / 5 : ℝ) * (vA _ + Real.exp (w _));
     norm_num [vA, lamA] at hexp_le ⊢; linarith)

/-- On the log box around `lamB`, the elasticity factor is at most `4/5`. -/
lemma factor_bound_B {w : Fin 3 → ℝ} (hw : w ∈ logBox (fun j => Real.log (lamB j)) eta) (j : Fin 3) :
    Real.exp (w j) / (vBconst j + Real.exp (w j)) ≤ (4 / 5 : ℝ) := by
  have hden : 0 < vBconst j + Real.exp (w j) := add_pos (vBconst_pos j) (Real.exp_pos _)
  rw [div_le_iff₀ hden]
  have hhi : w j ≤ Real.log (lamB j) + 1 / 200 := by
    have := (abs_le.mp (hw j)).2; simp only [eta] at this; linarith
  have hexp_le : Real.exp (w j) ≤ (101 / 100 : ℝ) * lamB j := by
    calc Real.exp (w j)
        ≤ Real.exp (Real.log (lamB j) + 1 / 200) := Real.exp_le_exp.mpr hhi
      _ = Real.exp (1 / 200 : ℝ) * lamB j := by
          rw [Real.exp_add, Real.exp_log (lamB_pos j), mul_comm]
      _ ≤ (101 / 100 : ℝ) * lamB j :=
          mul_le_mul_of_nonneg_right exp_one_div_200_le (lamB_pos j).le
  fin_cases j <;>
    (change Real.exp (w _) ≤ (4 / 5 : ℝ) * (vBconst _ + Real.exp (w _));
     norm_num [vBconst, lamB] at hexp_le ⊢; linarith)

/-- Contraction from `beliefBox lamA eta` into `beliefBox lamB eta` with factor `4/5`. -/
theorem contract_A_to_B {lam : Fin 3 → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hmem : lam ∈ beliefBox lamA eta)
    (hdist : ∀ j, |Real.log (lam j) - Real.log (lamA j)| ≤ d) :
    (∀ i, 0 < constMap vA lam i) ∧
    (∀ i, |Real.log (constMap vA lam i) - Real.log (lamB i)| ≤ (4 / 5 : ℝ) * d) := by
  refine ⟨constMap_pos vA_pos hmem.1, fun i => ?_⟩
  have h := logConstMap_lipschitz (v := vA) (c := fun j => Real.log (lamA j))
    (y := fun j => Real.log (lamA j)) (z := fun j => Real.log (lam j))
    (η := eta) (K := 4 / 5) (d := d)
    vA_pos (by norm_num) hd
    (fun j => by simp [eta])
    hmem.2
    hdist
    (fun w hw j => factor_bound_A hw j)
    i
  have hz : logConstMap vA (fun j => Real.log (lam j)) i = Real.log (constMap vA lam i) :=
    congrFun (logConstMap_log_eq hmem.1) i
  have hy : logConstMap vA (fun j => Real.log (lamA j)) i = Real.log (lamB i) := by
    rw [congrFun (logConstMap_log_eq lamA_pos) i, constMap_A_eq_B]
  rwa [hz, hy] at h

/-- Contraction from `beliefBox lamB eta` into `beliefBox lamA eta` with factor `4/5`. -/
theorem contract_B_to_A {lam : Fin 3 → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hmem : lam ∈ beliefBox lamB eta)
    (hdist : ∀ j, |Real.log (lam j) - Real.log (lamB j)| ≤ d) :
    (∀ i, 0 < constMap vBconst lam i) ∧
    (∀ i, |Real.log (constMap vBconst lam i) - Real.log (lamA i)| ≤ (4 / 5 : ℝ) * d) := by
  refine ⟨constMap_pos vBconst_pos hmem.1, fun i => ?_⟩
  have h := logConstMap_lipschitz (v := vBconst) (c := fun j => Real.log (lamB j))
    (y := fun j => Real.log (lamB j)) (z := fun j => Real.log (lam j))
    (η := eta) (K := 4 / 5) (d := d)
    vBconst_pos (by norm_num) hd
    (fun j => by simp [eta])
    hmem.2
    hdist
    (fun w hw j => factor_bound_B hw j)
    i
  have hz : logConstMap vBconst (fun j => Real.log (lam j)) i = Real.log (constMap vBconst lam i) :=
    congrFun (logConstMap_log_eq hmem.1) i
  have hy : logConstMap vBconst (fun j => Real.log (lamB j)) i = Real.log (lamA i) := by
    rw [congrFun (logConstMap_log_eq lamB_pos) i, constMap_B_eq_A]
  rwa [hz, hy] at h

/-! ## 6. Learning orbit, main theorem, and nonvacuous witness -/

open Classical in
/-- One period of the alternating learning map near the 2-cycle (matches `trueImpact`
at the unique equilibrium for every endowment in `endowBox e0 eps0`). -/
noncomputable def learningStep (lam : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if lam ∈ beliefBox lamA eta then constMap vA lam
  else if lam ∈ beliefBox lamB eta then constMap vBconst lam
  else lam

/-- Orbit of the learning process starting from initial beliefs `lam0`. -/
noncomputable def learningOrbit (lam0 : Fin 3 → ℝ) : ℕ → Fin 3 → ℝ
  | 0 => lam0
  | n + 1 => learningStep (learningOrbit lam0 n)

/-- On `beliefBox lamA eta`, `learningStep` agrees with the true price impact at the unique
equilibrium for EVERY endowment `e ∈ endowBox e0 eps0`. -/
theorem learningStep_on_A {e lam x : Fin 3 → ℝ} {p : ℝ}
    (he : e ∈ endowBox e0 eps0) (hlam : lam ∈ beliefBox lamA eta)
    (heq : IsEquilibrium muT e lam x p) :
    learningStep lam = trueImpact vT lam x := by
  simp only [learningStep, hlam, ↓reduceIte]
  exact ((equilibrium_and_impact_A he hlam).2 x p heq).symm

/-- On `beliefBox lamB eta`, `learningStep` agrees with the true price impact at the unique
equilibrium for EVERY endowment `e ∈ endowBox e0 eps0`. -/
theorem learningStep_on_B {e lam x : Fin 3 → ℝ} {p : ℝ}
    (he : e ∈ endowBox e0 eps0) (hlam : lam ∈ beliefBox lamB eta)
    (heq : IsEquilibrium muT e lam x p) :
    learningStep lam = trueImpact vT lam x := by
  have hnotA : lam ∉ beliefBox lamA eta := by
    intro hA
    have h2A := belief_bounds_of_mem (lamA_pos 2) hA
    have h2B := belief_bounds_of_mem (lamB_pos 2) hlam
    simp only [lamA, lamB, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2A h2B
    linarith
  simp only [learningStep, hnotA, hlam, ↓reduceIte]
  exact ((equilibrium_and_impact_B he hlam).2 x p heq).symm

/-- Geometric contraction to the 2-cycle `(lamA, lamB)` from any start in `beliefBox lamA eta`. -/
theorem orbit_contracts_to_cycle {lam0 : Fin 3 → ℝ} (h0 : lam0 ∈ beliefBox lamA eta) :
    ∀ n : ℕ,
      (Even n → learningOrbit lam0 n ∈ beliefBox lamA eta ∧
        ∀ i, |Real.log (learningOrbit lam0 n i) - Real.log (lamA i)| ≤ (4 / 5 : ℝ) ^ n * eta) ∧
      (Odd n → learningOrbit lam0 n ∈ beliefBox lamB eta ∧
        ∀ i, |Real.log (learningOrbit lam0 n i) - Real.log (lamB i)| ≤ (4 / 5 : ℝ) ^ n * eta) := by
  intro n
  have hη_nn : (0 : ℝ) ≤ eta := by norm_num [eta]
  induction n with
  | zero =>
    constructor
    · intro _; exact ⟨h0, fun i => by simpa [learningOrbit] using h0.2 i⟩
    · intro h; exact absurd h (by decide)
  | succ k ih =>
    have hpow_nn : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ k * eta :=
      mul_nonneg (pow_nonneg (by norm_num) k) hη_nn
    have hpow_le : (4 / 5 : ℝ) ^ (k + 1) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    constructor
    · intro hEven
      have hOdd : Odd k := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hEven)
      obtain ⟨hB, hdB⟩ := ih.2 hOdd
      have hnotA : learningOrbit lam0 k ∉ beliefBox lamA eta := by
        intro hA
        have h2A := belief_bounds_of_mem (lamA_pos 2) hA
        have h2B := belief_bounds_of_mem (lamB_pos 2) hB
        simp only [lamA, lamB, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2A h2B
        linarith
      have hstep : learningOrbit lam0 (k + 1) = constMap vBconst (learningOrbit lam0 k) := by
        simp only [learningOrbit, learningStep, hnotA, hB, ↓reduceIte]
      have ⟨hpos, hbound⟩ := contract_B_to_A hpow_nn hB hdB
      have hle : ∀ i, |Real.log (learningOrbit lam0 (k + 1) i) - Real.log (lamA i)| ≤
          (4 / 5 : ℝ) ^ (k + 1) * eta := by
        intro i; rw [hstep]
        calc |Real.log (constMap vBconst (learningOrbit lam0 k) i) - Real.log (lamA i)|
            ≤ (4 / 5 : ℝ) * ((4 / 5 : ℝ) ^ k * eta) := hbound i
          _ = (4 / 5 : ℝ) ^ (k + 1) * eta := by ring
      refine ⟨⟨by rwa [hstep], fun i => (hle i).trans (by nlinarith)⟩, hle⟩
    · intro hOdd
      have hEven : Even k := by
        rcases hOdd with ⟨m, hm⟩
        exact ⟨m, by omega⟩
      obtain ⟨hA, hdA⟩ := ih.1 hEven
      have hstep : learningOrbit lam0 (k + 1) = constMap vA (learningOrbit lam0 k) := by
        simp only [learningOrbit, learningStep, hA, ↓reduceIte]
      have ⟨hpos, hbound⟩ := contract_A_to_B hpow_nn hA hdA
      have hle : ∀ i, |Real.log (learningOrbit lam0 (k + 1) i) - Real.log (lamB i)| ≤
          (4 / 5 : ℝ) ^ (k + 1) * eta := by
        intro i; rw [hstep]
        calc |Real.log (constMap vA (learningOrbit lam0 k) i) - Real.log (lamB i)|
            ≤ (4 / 5 : ℝ) * ((4 / 5 : ℝ) ^ k * eta) := hbound i
          _ = (4 / 5 : ℝ) ^ (k + 1) * eta := by ring
      refine ⟨⟨by rwa [hstep], fun i => (hle i).trans (by nlinarith)⟩, hle⟩

/-- Even iterates converge to `lamA` and odd iterates converge to `lamB`,
so the learning orbit does NOT converge. -/
theorem orbit_not_convergent {lam0 : Fin 3 → ℝ} (h0 : lam0 ∈ beliefBox lamA eta) :
    (∀ i, Tendsto (fun k => learningOrbit lam0 (2 * k) i) atTop (𝓝 (lamA i))) ∧
    (∀ i, Tendsto (fun k => learningOrbit lam0 (2 * k + 1) i) atTop (𝓝 (lamB i))) ∧
    ¬ ∃ L : Fin 3 → ℝ, Tendsto (learningOrbit lam0) atTop (𝓝 L) := by
  have h2k : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k => by simp only [id_eq]; omega) tendsto_id
  have h2k1 : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => by simp only [id_eq]; omega) tendsto_id
  have hlogA : ∀ i, Tendsto (fun k => Real.log (learningOrbit lam0 (2 * k) i))
      atTop (𝓝 (Real.log (lamA i))) := by
    intro i
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun k => (4 / 5 : ℝ) ^ (2 * k) * eta)
      (fun k => norm_nonneg _) (fun k => ?_) ?_
    · rw [Real.norm_eq_abs]
      exact ((orbit_contracts_to_cycle h0 (2 * k)).1 ⟨k, by omega⟩).2 i
    · have hpow : Tendsto (fun k : ℕ => (4 / 5 : ℝ) ^ (2 * k)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp h2k
      simpa using hpow.mul_const eta
  have hlogB : ∀ i, Tendsto (fun k => Real.log (learningOrbit lam0 (2 * k + 1) i))
      atTop (𝓝 (Real.log (lamB i))) := by
    intro i
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun k => (4 / 5 : ℝ) ^ (2 * k + 1) * eta)
      (fun k => norm_nonneg _) (fun k => ?_) ?_
    · rw [Real.norm_eq_abs]
      exact ((orbit_contracts_to_cycle h0 (2 * k + 1)).2 ⟨k, rfl⟩).2 i
    · have hpow : Tendsto (fun k : ℕ => (4 / 5 : ℝ) ^ (2 * k + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp h2k1
      simpa using hpow.mul_const eta
  have htA : ∀ i, Tendsto (fun k => learningOrbit lam0 (2 * k) i) atTop (𝓝 (lamA i)) := by
    intro i
    have hexp := (Real.continuous_exp.tendsto (Real.log (lamA i))).comp (hlogA i)
    rw [Real.exp_log (lamA_pos i)] at hexp
    refine hexp.congr fun k => ?_
    exact Real.exp_log (((orbit_contracts_to_cycle h0 (2 * k)).1 ⟨k, by omega⟩).1.1 i)
  have htB : ∀ i, Tendsto (fun k => learningOrbit lam0 (2 * k + 1) i) atTop (𝓝 (lamB i)) := by
    intro i
    have hexp := (Real.continuous_exp.tendsto (Real.log (lamB i))).comp (hlogB i)
    rw [Real.exp_log (lamB_pos i)] at hexp
    refine hexp.congr fun k => ?_
    exact Real.exp_log (((orbit_contracts_to_cycle h0 (2 * k + 1)).2 ⟨k, rfl⟩).1.1 i)
  refine ⟨htA, htB, ?_⟩
  rintro ⟨L, hL⟩
  have hL2 := (continuous_apply (2 : Fin 3)).tendsto L |>.comp hL
  have hLA : Tendsto (fun k => learningOrbit lam0 (2 * k) 2) atTop (𝓝 (L 2)) :=
    hL2.comp h2k
  have hLB : Tendsto (fun k => learningOrbit lam0 (2 * k + 1) 2) atTop (𝓝 (L 2)) :=
    hL2.comp h2k1
  have h1 : lamA 2 = L 2 := tendsto_nhds_unique (htA 2) hLA
  have h2 : lamB 2 = L 2 := tendsto_nhds_unique (htB 2) hLB
  have : lamA 2 = lamB 2 := h1.trans h2.symm
  norm_num [lamA, lamB] at this

/-- **Main Theorem (Counterexample to Conjecture 1 of Quint and Weretka, 2022).**
There exist three traders with globally `C^2`, strictly concave utilities, strictly increasing
on `(0, 9.1]`, with `u''' ≥ 0` wherever it exists, and an explicit `eps0 > 0` and nonempty open
set of initial beliefs `U` such that:
1. For every `0 < ε ≤ eps0`, every endowment `e ∈ endowBox e0 ε`, and every belief profile in
   `beliefBox lamA eta` (resp. `beliefBox lamB eta`), there is a unique clearing equilibrium and
   its true price impact `trueImpact` equals `constMap vA lam` (resp. `constMap vBconst lam`),
   independent of `e` (so every weighted average / expectation / IV probability limit equals the
   same value).
2. Starting from ANY `lam0 ∈ U`, the learning orbit contracts geometrically (factor `4/5` per
   period in the log max-norm) to the 2-period cycle `(3, 3, 6) → (3, 3, 2) → (3, 3, 6) → …`,
   with even iterates converging to `(3, 3, 6)` and odd iterates converging to `(3, 3, 2)`.
3. Consequently, the learning process does NOT converge from any start in `U`. -/
theorem quint_weretka_2022_counterexample :
    (∀ i, ContDiff ℝ 2 (uT i)) ∧
    (∀ i, StrictConcaveOn ℝ Set.univ (uT i)) ∧
    (∀ i, StrictMonoOn (uT i) (Set.Ioc 0 (91/10))) ∧
    (∀ i x d, HasDerivAt (deriv (deriv (uT i))) d x → 0 ≤ d) ∧
    0 < eps0 ∧
    IsOpen (openBeliefBox lamA eta) ∧
    (openBeliefBox lamA eta).Nonempty ∧
    (lamA ≠ lamB) ∧
    (∀ ε, 0 < ε → ε ≤ eps0 →
      (∀ e ∈ endowBox e0 ε, ∀ lam ∈ beliefBox lamA eta,
        ∃! xp : (Fin 3 → ℝ) × ℝ,
          IsEquilibrium muT e lam xp.1 xp.2 ∧
          trueImpact vT lam xp.1 = constMap vA lam ∧
          learningStep lam = trueImpact vT lam xp.1) ∧
      (∀ e ∈ endowBox e0 ε, ∀ lam ∈ beliefBox lamB eta,
        ∃! xp : (Fin 3 → ℝ) × ℝ,
          IsEquilibrium muT e lam xp.1 xp.2 ∧
          trueImpact vT lam xp.1 = constMap vBconst lam ∧
          learningStep lam = trueImpact vT lam xp.1)) ∧
    (∀ lam0 ∈ openBeliefBox lamA eta,
      (∀ n, Even n → ∀ i,
        |Real.log (learningOrbit lam0 n i) - Real.log (lamA i)| ≤ (4 / 5 : ℝ) ^ n * eta) ∧
      (∀ n, Odd n → ∀ i,
        |Real.log (learningOrbit lam0 n i) - Real.log (lamB i)| ≤ (4 / 5 : ℝ) ^ n * eta) ∧
      (∀ i, Tendsto (fun k => learningOrbit lam0 (2 * k) i) atTop (𝓝 (lamA i))) ∧
      (∀ i, Tendsto (fun k => learningOrbit lam0 (2 * k + 1) i) atTop (𝓝 (lamB i))) ∧
      ¬ ∃ L : Fin 3 → ℝ, Tendsto (learningOrbit lam0) atTop (𝓝 L)) := by
  refine ⟨contDiff_two_uT, strictConcaveOn_uT, strictMonoOn_uT,
    fun i _ _ hd => third_deriv_nonneg_uT i hd,
    by norm_num [eps0],
    isOpen_openBeliefBox lamA eta,
    ⟨lamA, mem_openBeliefBox_self lamA_pos (by norm_num [eta])⟩,
    lamA_ne_lamB,
    ?_, ?_⟩
  · intro ε _ hε
    have hsub : endowBox e0 ε ⊆ endowBox e0 eps0 := fun e he i => (he i).trans hε
    constructor
    · intro e he lam hlam
      have ⟨heq, huniq⟩ := equilibrium_and_impact_A (hsub he) hlam
      refine ⟨(xLin aA vA e lam, pLin aA vA e lam),
        ⟨heq, huniq _ _ heq, learningStep_on_A (hsub he) hlam heq⟩, ?_⟩
      rintro ⟨x, p⟩ ⟨hxp, _, _⟩
      have ⟨hx, hp⟩ := unique_equilibrium strictAnti_muT hlam.1 hxp heq
      exact Prod.ext hx hp
    · intro e he lam hlam
      have ⟨heq, huniq⟩ := equilibrium_and_impact_B (hsub he) hlam
      refine ⟨(xLin aB vBconst e lam, pLin aB vBconst e lam),
        ⟨heq, huniq _ _ heq, learningStep_on_B (hsub he) hlam heq⟩, ?_⟩
      rintro ⟨x, p⟩ ⟨hxp, _, _⟩
      have ⟨hx, hp⟩ := unique_equilibrium strictAnti_muT hlam.1 hxp heq
      exact Prod.ext hx hp
  · intro lam0 hlam0
    have hbox := openBeliefBox_subset_beliefBox lamA eta hlam0
    have hnc := orbit_not_convergent hbox
    exact ⟨fun n hn => ((orbit_contracts_to_cycle hbox n).1 hn).2,
           fun n hn => ((orbit_contracts_to_cycle hbox n).2 hn).2,
           hnc.1, hnc.2.1, hnc.2.2⟩

/-- Strictly perturbed belief profile inside `openBeliefBox lamA eta`. -/
noncomputable def lamPert : Fin 3 → ℝ := ![301/100, 299/100, 601/100]

lemma lamPert_mem_openBeliefBox : lamPert ∈ openBeliefBox lamA eta := by
  have hlog_ub : ∀ {x : ℝ}, 0 < x → x < 1 / 200 → Real.log (1 + x) < 1 / 200 := by
    intro x hx hlt
    have h1 : Real.log (1 + x) ≤ x := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]
    linarith
  have hlog_lb : ∀ {x : ℝ}, 0 < x → x < 1 / 201 → -(1 / 200 : ℝ) < Real.log (1 - x) := by
    intro x hx hlt
    have hpos : 0 < 1 - x := by linarith
    have h1 : 1 - 1 / (1 - x) ≤ Real.log (1 - x) := by
      simpa [one_div] using Real.one_sub_inv_le_log_of_pos hpos
    have h2 : -(1 / 200 : ℝ) < 1 - 1 / (1 - x) := by
      have hdiv : x / (1 - x) < 1 / 200 := by
        rw [div_lt_iff₀ hpos]; linarith
      have heq : 1 - 1 / (1 - x) = -(x / (1 - x)) := by field_simp [hpos.ne']; ring
      linarith
    linarith
  refine ⟨fun i => by fin_cases i <;> norm_num [lamPert], fun i => ?_⟩
  simp only [eta]
  fin_cases i
  · change |Real.log (301 / 100 : ℝ) - Real.log 3| < 1 / 200
    have heq : Real.log (301 / 100 : ℝ) - Real.log 3 = Real.log (1 + 1 / 300) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; congr 1; norm_num
    rw [heq, abs_of_nonneg (Real.log_nonneg (by norm_num))]
    exact hlog_ub (by norm_num) (by norm_num)
  · change |Real.log (299 / 100 : ℝ) - Real.log 3| < 1 / 200
    have heq : Real.log (299 / 100 : ℝ) - Real.log 3 = Real.log (1 - 1 / 300) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; congr 1; norm_num
    rw [heq, abs_of_nonpos (Real.log_nonpos (by norm_num) (by norm_num))]
    linarith [hlog_lb (x := 1 / 300) (by norm_num) (by norm_num)]
  · change |Real.log (601 / 100 : ℝ) - Real.log 6| < 1 / 200
    have heq : Real.log (601 / 100 : ℝ) - Real.log 6 = Real.log (1 + 1 / 600) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; congr 1; norm_num
    rw [heq, abs_of_nonneg (Real.log_nonneg (by norm_num))]
    exact hlog_ub (by norm_num) (by norm_num)

/-- Concrete nonvacuous witness: starting at `lamPert = (301/100, 299/100, 601/100) ≠ lamA`
inside `openBeliefBox lamA eta` (and also at `lamA = (3, 3, 6)`), the learning orbit approaches
the 2-cycle and does not converge. -/
theorem nonvacuous_witness :
    lamPert ≠ lamA ∧
    lamPert ∈ openBeliefBox lamA eta ∧
    (¬ ∃ L : Fin 3 → ℝ, Tendsto (learningOrbit lamPert) atTop (𝓝 L)) ∧
    (∀ i, Tendsto (fun k => learningOrbit lamA (2 * k) i) atTop (𝓝 (lamA i))) ∧
    (∀ i, Tendsto (fun k => learningOrbit lamA (2 * k + 1) i) atTop (𝓝 (lamB i))) := by
  have hne : lamPert ≠ lamA := by
    intro h; have := congrFun h 0; norm_num [lamPert, lamA] at this
  have hmain := quint_weretka_2022_counterexample
  have hpert := hmain.2.2.2.2.2.2.2.2.2 lamPert lamPert_mem_openBeliefBox
  have hA := hmain.2.2.2.2.2.2.2.2.2 lamA (mem_openBeliefBox_self lamA_pos (by norm_num [eta]))
  exact ⟨hne, lamPert_mem_openBeliefBox, hpert.2.2.2.2, hA.2.2.1, hA.2.2.2.1⟩

end QuintWeretka2022

#print axioms QuintWeretka2022.quint_weretka_2022_counterexample
#print axioms QuintWeretka2022.nonvacuous_witness
#print axioms QuintWeretka2022.iv_slope_identity
