import Mathlib

/-!
Bartl--Tangpi, "Non-asymptotic convergence rates for the plug-in estimation of risk measures"
(arXiv 2003.10479v2), the question after Proposition 2.5: the worst-case error of the plug-in estimator of a
`q`-regular law-invariant convex risk measure is `O(N^(-min(1/q,1/2)))`, so Proposition 2.5 cannot hold
with `N^(-1/(2q))`.

The atomless probability space is `[0,1)` with Lebesgue measure `U`.
-/

namespace RiskRate
open MeasureTheory ProbabilityTheory Real Finset Filter

/-- uniform law on `[0,1)` -/
noncomputable def U : Measure ℝ := volume.restrict (Set.Ico 0 1)

instance : IsProbabilityMeasure U := ⟨by simp [U]⟩

/-- bounded measurable random variables on `[0,1)` -/
def Bdd (X : ℝ → ℝ) : Prop := Measurable X ∧ ∃ B, ∀ u, |X u| ≤ B

/-- a law-invariant convex risk measure (losses are positive) -/
structure IsRiskMeasure (ρ : (ℝ → ℝ) → ℝ) : Prop where
  mono : ∀ X Y, Bdd X → Bdd Y → (∀ u, X u ≤ Y u) → ρ X ≤ ρ Y
  cash : ∀ X (c : ℝ), Bdd X → ρ (fun u => X u + c) = ρ X + c
  convex : ∀ X Y (t : ℝ), Bdd X → Bdd Y → 0 ≤ t → t ≤ 1 →
    ρ (fun u => t * X u + (1 - t) * Y u) ≤ t * ρ X + (1 - t) * ρ Y
  law : ∀ X Y, Bdd X → Bdd Y → U.map X = U.map Y → ρ X = ρ Y

/-- the quantile function of the Pareto law with scale `1` and shape `q` -/
noncomputable def pareto (q u : ℝ) : ℝ := |1 - u| ^ (-(1 / q))

/-- `q`-regularity, Definition 2.1 (only the Pareto variable of scale one is needed) -/
def Regular (ρ : (ℝ → ℝ) → ℝ) (q : ℝ) : Prop :=
  ∃ C, ∀ n : ℕ, ρ (fun u => min (pareto q u) n) ≤ C

/-! ### Finitely many equal cells -/

/-- the cell of `u` among `n` equal cells of `[0,1)` -/
noncomputable def cell (n : ℕ) [NeZero n] (u : ℝ) : Fin n :=
  ⟨min ⌊u * n⌋₊ (n - 1), by have := NeZero.pos n; omega⟩

lemma measurable_cell (n : ℕ) [NeZero n] : Measurable (cell n) := by
  have h : Measurable fun u : ℝ => min ⌊u * n⌋₊ (n - 1) :=
    (Nat.measurable_floor.comp (measurable_id.mul_const _)).min measurable_const
  refine measurable_to_countable' fun i => ?_
  have : cell n ⁻¹' {i} = (fun u : ℝ => min ⌊u * n⌋₊ (n - 1)) ⁻¹' {i.val} := by
    ext u; simp [cell, Fin.ext_iff]
  rw [this]; exact h (measurableSet_singleton _)

lemma bdd_cell (n : ℕ) [NeZero n] (v : Fin n → ℝ) : Bdd (fun u => v (cell n u)) := by
  refine ⟨(measurable_of_countable v).comp (measurable_cell n), ∑ i, |v i|, fun u => ?_⟩
  exact single_le_sum (f := fun i => |v i|) (fun _ _ => abs_nonneg _) (mem_univ _)

lemma cell_eq_iff (n : ℕ) [NeZero n] (i : Fin n) (u : ℝ) (hu : u ∈ Set.Ico (0:ℝ) 1) :
    cell n u = i ↔ u ∈ Set.Ico ((i:ℝ) / n) (((i:ℝ) + 1) / n) := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have h0 : 0 ≤ u * n := mul_nonneg hu.1 hn.le
  have hlt : ⌊u * n⌋₊ < n := by
    rw [Nat.floor_lt h0]; nlinarith [hu.2]
  have : min ⌊u * n⌋₊ (n - 1) = ⌊u * n⌋₊ := min_eq_left (by omega)
  simp only [cell, Fin.ext_iff, this]
  rw [Nat.floor_eq_iff h0, Set.mem_Ico, div_le_iff₀ hn, lt_div_iff₀ hn]

lemma map_cell (n : ℕ) [NeZero n] (i : Fin n) : U.map (cell n) {i} = ENNReal.ofReal (1 / n) := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [Measure.map_apply (measurable_cell n) (measurableSet_singleton _), U,
    Measure.restrict_apply (measurable_cell n (measurableSet_singleton _))]
  have : cell n ⁻¹' {i} ∩ Set.Ico 0 1 = Set.Ico ((i:ℝ) / n) (((i:ℝ) + 1) / n) := by
    ext u
    constructor
    · rintro ⟨h1, h2⟩; exact (cell_eq_iff n i u h2).1 h1
    · intro h
      have hu : u ∈ Set.Ico (0:ℝ) 1 := by
        refine ⟨le_trans (by positivity) h.1, lt_of_lt_of_le h.2 ?_⟩
        rw [div_le_one hn]; exact_mod_cast i.isLt
      exact ⟨(cell_eq_iff n i u hu).2 h, hu⟩
  rw [this, Real.volume_Ico]; congr 1; ring

lemma map_cell_perm (n : ℕ) [NeZero n] (σ : Equiv.Perm (Fin n)) :
    U.map (fun u => σ (cell n u)) = U.map (cell n) := by
  refine Measure.ext_of_singleton fun i => ?_
  have h : U.map (fun u => σ (cell n u)) = (U.map (cell n)).map σ :=
    (Measure.map_map (measurable_of_countable _) (measurable_cell n)).symm
  rw [h, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have : σ ⁻¹' {i} = {σ.symm i} := by
    ext j; simp [Equiv.eq_symm_apply]
  rw [this, map_cell, map_cell]

variable {ρ : (ℝ → ℝ) → ℝ}

/-- `ρ` restricted to step functions on `n` cells -/
noncomputable def f (ρ : (ℝ → ℝ) → ℝ) (n : ℕ) [NeZero n] (v : Fin n → ℝ) : ℝ := ρ (fun u => v (cell n u))

variable (hρ : IsRiskMeasure ρ) (n : ℕ) [NeZero n]
include hρ

lemma f_mono {v w : Fin n → ℝ} (h : ∀ i, v i ≤ w i) : f ρ n v ≤ f ρ n w :=
  hρ.mono _ _ (bdd_cell n v) (bdd_cell n w) fun _ => h _

lemma f_cash (v : Fin n → ℝ) (c : ℝ) : f ρ n (fun i => v i + c) = f ρ n v + c :=
  hρ.cash _ c (bdd_cell n v)

lemma f_convex : ConvexOn ℝ Set.univ (f ρ n) := by
  refine ⟨convex_univ, fun v _ w _ a b ha hb hab => ?_⟩
  have hb' : b = 1 - a := by linarith
  subst hb'
  exact hρ.convex _ _ a (bdd_cell n v) (bdd_cell n w) ha (by linarith)

lemma f_perm (v : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : f ρ n (v ∘ σ) = f ρ n v := by
  refine hρ.law _ _ (bdd_cell n (v ∘ σ)) (bdd_cell n v) ?_
  have h1 : U.map (fun u => (v ∘ σ) (cell n u)) = (U.map (fun u => σ (cell n u))).map v :=
    (Measure.map_map (measurable_of_countable v)
      (show Measurable (fun u => σ (cell n u)) from
        (measurable_of_countable σ).comp (measurable_cell n))).symm
  have h2 : U.map (fun u => v (cell n u)) = (U.map (cell n)).map v :=
    (Measure.map_map (measurable_of_countable v) (measurable_cell n)).symm
  rw [h1, h2, map_cell_perm]

lemma f_lip (v w : Fin n → ℝ) : f ρ n v ≤ f ρ n w + ‖v - w‖ := by
  rw [← f_cash hρ n]
  refine f_mono hρ n fun i => ?_
  have := (le_abs_self _).trans (norm_le_pi_norm (v - w) i)
  simp only [Pi.sub_apply] at this
  linarith

lemma f_cont : Continuous (f ρ n) := by
  refine (LipschitzWith.of_le_add (f := f ρ n) fun v w => ?_).continuous
  rw [dist_eq_norm]; exact f_lip hρ n v w

/-- a subgradient at every point -/
lemma subgrad (w : Fin n → ℝ) :
    ∃ p : Fin n → ℝ, ∀ v, f ρ n w + ∑ i, p i * (v i - w i) ≤ f ρ n v := by
  let E : Set ((Fin n → ℝ) × ℝ) := {x | f ρ n x.1 < x.2}
  have hopen : IsOpen E := isOpen_lt ((f_cont hρ n).comp continuous_fst) continuous_snd
  have hconv : Convex ℝ E := by
    have := (f_convex hρ n).convex_strict_epigraph
    simpa [E] using this
  have hmem : (w, f ρ n w) ∉ E := lt_irrefl (f ρ n w)
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point hconv hopen hmem
  set c := φ (0, 1) with hc
  have hsplit : ∀ v t, φ (v, t) = φ (v, 0) + t * c := by
    intro v t
    have : ((v, t) : (Fin n → ℝ) × ℝ) = (v, 0) + t • (0, 1) := by ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
  have hcneg : c < 0 := by
    have := hφ (w, f ρ n w + 1) (show f ρ n w < f ρ n w + 1 by linarith)
    rw [hsplit w (f ρ n w + 1), hsplit w (f ρ n w)] at this
    linarith
  let L : (Fin n → ℝ) →L[ℝ] ℝ := φ.comp (ContinuousLinearMap.inl ℝ _ _)
  have hL : ∀ v, φ (v, 0) = L v := fun v => rfl
  have key : ∀ v, L v + f ρ n v * c ≤ L w + f ρ n w * c := by
    intro v
    have : ∀ δ > 0, L v + (f ρ n v + δ) * c < L w + f ρ n w * c := by
      intro δ hδ
      have := hφ (v, f ρ n v + δ) (show f ρ n v < f ρ n v + δ by linarith)
      rwa [hsplit v, hsplit w, hL, hL] at this
    by_contra h
    push Not at h
    have hc' : 0 < -c := by linarith
    set d := L v + f ρ n v * c - (L w + f ρ n w * c) with hd
    have hd0 : 0 < d := by linarith
    have := this (d / (-c)) (div_pos hd0 hc')
    have e : (f ρ n v + d / (-c)) * c = f ρ n v * c - d := by
      have : c ≠ 0 := hcneg.ne
      field_simp; ring
    rw [e] at this; linarith
  refine ⟨fun i => L (Pi.single i 1) / (-c), fun v => ?_⟩
  have hsum : ∑ i, L (Pi.single i 1) / (-c) * (v i - w i) = (L v - L w) / (-c) := by
    have : v - w = ∑ i, (v i - w i) • Pi.single (M := fun _ : Fin n => ℝ) i 1 := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [← map_sub, this, map_sum, Finset.sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]; ring
  rw [hsum]
  have hc' : 0 < -c := by linarith
  have : (L v - L w) / (-c) ≤ f ρ n v - f ρ n w := by
    rw [div_le_iff₀ hc']
    have := key v
    nlinarith
  linarith

/-- law invariance gives a *nondecreasing* subgradient at a nondecreasing point -/
lemma subgrad_mono (w : Fin n → ℝ) (hw : Monotone w) :
    ∃ p : Fin n → ℝ, Monotone p ∧ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      ∀ v, f ρ n w + ∑ i, p i * (v i - w i) ≤ f ρ n v := by
  obtain ⟨p₀, h₀⟩ := subgrad hρ n w
  set σ := Tuple.sort p₀ with hσ
  set p := p₀ ∘ σ with hp
  have hpm : Monotone p := Tuple.monotone_sort p₀
  have hre : ∑ i, p₀ i * w i ≤ ∑ i, p i * w i := by
    have := (hpm.monovary hw).sum_comp_perm_mul_le_sum_mul (σ := σ.symm)
    simpa [hp, Function.comp_def] using this
  have hsub : ∀ v, f ρ n w + ∑ i, p i * (v i - w i) ≤ f ρ n v := by
    intro v
    have h := h₀ (v ∘ σ.symm)
    rw [f_perm hρ] at h
    have e : ∑ i, p₀ i * (v ∘ σ.symm) i = ∑ i, p i * v i := by
      refine (Equiv.sum_comp σ (fun i => p₀ i * v (σ.symm i))).symm.trans ?_
      simp [hp]
    have e1 : ∑ i, p₀ i * ((v ∘ σ.symm) i - w i) = ∑ i, p i * v i - ∑ i, p₀ i * w i := by
      simp_rw [mul_sub]; rw [sum_sub_distrib, e]
    have e2 : ∑ i, p i * (v i - w i) = ∑ i, p i * v i - ∑ i, p i * w i := by
      simp_rw [mul_sub]; rw [sum_sub_distrib]
    rw [e1] at h; rw [e2]; linarith
  refine ⟨p, hpm, fun i => ?_, ?_, hsub⟩
  · have h := hsub (fun j => w j - if j = i then 1 else 0)
    have hm : f ρ n (fun j => w j - if j = i then 1 else 0) ≤ f ρ n w :=
      f_mono hρ n fun j => by split_ifs <;> linarith
    have e : ∑ j, p j * (w j - (if j = i then (1:ℝ) else 0) - w j) = - p i := by
      rw [sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    rw [e] at h; linarith
  · have h1 := hsub (fun j => w j + 1)
    have h2 := hsub (fun j => w j + (-1))
    rw [f_cash hρ] at h1 h2
    simp only [add_sub_cancel_left, mul_one] at h1
    simp only [add_sub_cancel_left, mul_neg, mul_one, sum_neg_distrib] at h2
    linarith

omit hρ [NeZero n] in
/-- number of the top `k` cells: their total weight -/
def tail (p : Fin n → ℝ) (k : ℕ) : ℝ := ∑ i : Fin n, if n - k ≤ (i:ℕ) then p i else 0

omit hρ [NeZero n] in
/-- for a nondecreasing weight, the tail is concave: its average is nonincreasing -/
lemma tail_avg (p : Fin n → ℝ) (hp : Monotone p) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    (a:ℝ) * tail n p b ≤ b * tail n p a := by
  set A := univ.filter (fun i : Fin n => n - a ≤ (i:ℕ)) with hA
  set D := univ.filter (fun i : Fin n => n - b ≤ (i:ℕ) ∧ ¬ n - a ≤ (i:ℕ)) with hD
  have hcard : ∀ c ≤ n, (univ.filter (fun i : Fin n => n - c ≤ (i:ℕ))).card = c := by
    intro c hc
    have : (univ.filter (fun i : Fin n => n - c ≤ (i:ℕ))).map Fin.valEmbedding = Finset.Ico (n - c) n := by
      ext x
      simp only [Finset.mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_Ico]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i.isLt⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
    have := congrArg Finset.card this
    rw [card_map, Nat.card_Ico] at this; omega
  have hsplit : univ.filter (fun i : Fin n => n - b ≤ (i:ℕ)) = A ∪ D := by
    ext i; simp only [hA, hD, mem_union, mem_filter, mem_univ, true_and]; omega
  have hdis : Disjoint A D := by
    rw [disjoint_left]; intro i h1 h2
    simp only [hA, hD, mem_filter, mem_univ, true_and] at h1 h2; exact h2.2 h1
  have hAc : A.card = a := hcard a (hab.trans hb)
  have hDc : D.card = b - a := by
    have := congrArg Finset.card hsplit
    rw [card_union_of_disjoint hdis, hcard b hb] at this; omega
  have htail : ∀ c, tail n p c = ∑ i ∈ univ.filter (fun i : Fin n => n - c ≤ (i:ℕ)), p i := by
    intro c; rw [tail, sum_filter]
  have htb : tail n p b = ∑ i ∈ A, p i + ∑ i ∈ D, p i := by
    rw [htail, hsplit, sum_union hdis]
  have hta : tail n p a = ∑ i ∈ A, p i := htail a
  have hcross : (a:ℝ) * ∑ i ∈ D, p i ≤ ((b - a : ℕ):ℝ) * ∑ i ∈ A, p i := by
    have h : ∑ i ∈ D, ∑ _j ∈ A, p i ≤ ∑ _i ∈ D, ∑ j ∈ A, p j := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => hp ?_
      simp only [hA, hD, mem_filter, mem_univ, true_and] at hi hj
      exact Fin.le_def.2 (by omega)
    simp only [sum_const, nsmul_eq_mul, hAc, hDc] at h
    rwa [← mul_sum] at h
  rw [htb, hta]
  rw [Nat.cast_sub hab] at hcross
  linarith

omit hρ [NeZero n] in
lemma tail_mono (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) : Monotone (tail n p) := by
  intro a b hab
  refine sum_le_sum fun i _ => ?_
  by_cases h : n - a ≤ (i:ℕ)
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h]; split_ifs
    · exact hp i
    · exact le_rfl

/-- the error bound for one level: true mass `p`, estimated mass `a` -/
noncomputable def phi (r p a : ℝ) : ℝ := if 0 < p then p ^ (r - 1) * |a - p| else a ^ r

omit hρ in
/-- the increment of a concave tail bounded by `K s^r` -/
lemma tail_incr (p : Fin n → ℝ) (hp : Monotone p) (h0 : ∀ i, 0 ≤ p i) (K r : ℝ) (hK : 0 ≤ K) (hr : 0 < r)
    (hb : ∀ k ≤ n, 0 < k → tail n p k ≤ K * ((k:ℝ)/n) ^ r)
    {a k : ℕ} (ha : a ≤ n) (hk : k ≤ n) :
    |tail n p a - tail n p k| ≤ K * phi r ((k:ℝ)/n) ((a:ℝ)/n) := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hz : tail n p 0 = 0 := by
    refine sum_eq_zero fun i _ => if_neg ?_
    have := i.isLt; omega
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp only [phi, Nat.cast_zero, zero_div, lt_irrefl, if_false, hz, sub_zero]
    rw [abs_of_nonneg (hz ▸ tail_mono n p h0 (Nat.zero_le a))]
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · rw [hz, Nat.cast_zero, zero_div, zero_rpow hr.ne', mul_zero]
    · exact hb a ha ha0
  · have hk' : (0:ℝ) < (k:ℝ)/n := div_pos (by exact_mod_cast hk0) hn
    have hkR : (0:ℝ) < k := by exact_mod_cast hk0
    rw [phi, if_pos hk']
    have hslope : tail n p k / k * |(a:ℝ) - k| ≤ K * (((k:ℝ)/n) ^ (r-1) * |(a:ℝ)/n - (k:ℝ)/n|) := by
      have h1 : tail n p k / k ≤ K * ((k:ℝ)/n) ^ (r-1) / n := by
        rw [div_le_iff₀ hkR]
        refine (hb k hk hk0).trans (le_of_eq ?_)
        rw [rpow_sub_one hk'.ne']; field_simp
      have h2 : |(a:ℝ)/n - (k:ℝ)/n| = |(a:ℝ) - k| / n := by
        rw [← sub_div, abs_div, abs_of_pos hn]
      rw [h2]
      refine (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans (le_of_eq ?_); ring
    refine le_trans ?_ hslope
    rw [div_mul_eq_mul_div, le_div_iff₀ hkR]
    rcases le_total a k with h | h
    · have m := tail_mono n p h0 h
      have c := tail_avg n p hp h hk
      have : (a:ℝ) ≤ k := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      nlinarith
    · have m := tail_mono n p h0 h
      have c := tail_avg n p hp h ha
      have : (k:ℝ) ≤ a := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      nlinarith

/-! ### Layered step functions -/

omit hρ [NeZero n] in
/-- the step function with `k j` top cells above level `j` -/
noncomputable def layers (ε : ℝ) {m : ℕ} (k : Fin m → ℕ) (i : Fin n) : ℝ :=
  ε * ∑ j, if n - k j ≤ (i:ℕ) then (1:ℝ) else 0

omit hρ [NeZero n] in
lemma sum_layers (p : Fin n → ℝ) (ε : ℝ) {m : ℕ} (k : Fin m → ℕ) :
    ∑ i : Fin n, p i * layers n ε k i = ε * ∑ j, tail n p (k j) := by
  unfold layers tail
  calc ∑ i : Fin n, p i * (ε * ∑ j, if n - k j ≤ (i:ℕ) then (1:ℝ) else 0)
      = ∑ i : Fin n, ∑ j, ε * (if n - k j ≤ (i:ℕ) then p i else 0) := by
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
    _ = _ := by rw [sum_comm, mul_sum]; exact sum_congr rfl fun j _ => by rw [mul_sum]

omit hρ [NeZero n] in
lemma layers_nonneg {ε : ℝ} (hε : 0 ≤ ε) {m : ℕ} (k : Fin m → ℕ) (i : Fin n) : 0 ≤ layers n ε k i :=
  mul_nonneg hε (sum_nonneg fun _ _ => by split_ifs <;> norm_num)

omit hρ [NeZero n] in
lemma layers_le {ε : ℝ} (hε : 0 ≤ ε) {m : ℕ} (k : Fin m → ℕ) (i : Fin n) : layers n ε k i ≤ ε * m := by
  refine mul_le_mul_of_nonneg_left ?_ hε
  refine (sum_le_sum (g := fun _ => (1:ℝ)) fun _ _ => by split_ifs <;> norm_num).trans (by simp)

omit hρ [NeZero n] in
lemma layers_mono {ε : ℝ} (hε : 0 ≤ ε) {m : ℕ} (k : Fin m → ℕ) : Monotone (layers n ε k) := by
  intro a b hab
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) hε
  have : (a:ℕ) ≤ b := hab
  by_cases h : n - k j ≤ (a:ℕ)
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h]; split_ifs <;> norm_num

/-- `q`-regularity bounds the tails of every such subgradient -/
lemma tail_le (q : ℝ) (hq : 1 < q) (C M : ℝ) (hC : ∀ N : ℕ, ρ (fun u => min (pareto q u) N) ≤ C)
    (w : Fin n → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hwM : ∀ i, w i ≤ M)
    (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hsub : ∀ v, f ρ n w + ∑ i, p i * (v i - w i) ≤ f ρ n v)
    (k : ℕ) (hk : k ≤ n) (hk0 : 0 < k) :
    tail n p k ≤ (C + M - f ρ n 0) * ((k:ℝ)/n) ^ (1/q) := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  set s : ℝ := (k:ℝ)/n with hs
  have hs0 : 0 < s := div_pos (by exact_mod_cast hk0) hn
  set lam : ℝ := s ^ (-(1/q)) with hlam
  have hlam0 : 0 < lam := rpow_pos_of_pos hs0 _
  have hr : 0 < 1/q := by positivity
  set v : Fin n → ℝ := fun i => if n - k ≤ (i:ℕ) then lam else 0 with hv
  -- the step function lies below a truncated Pareto variable
  have hbound : f ρ n v ≤ C := by
    obtain ⟨N, hN⟩ := exists_nat_ge lam
    set g : ℝ → ℝ := fun u => if u ∈ Set.Ico (0:ℝ) 1 then v (cell n u) else 0 with hg
    have hbg : Bdd g := by
      refine ⟨Measurable.ite measurableSet_Ico (bdd_cell n v).1 measurable_const, lam, fun u => ?_⟩
      simp only [hg, hv]; split_ifs <;> simp [abs_of_pos hlam0, hlam0.le]
    have hbp : Bdd (fun u => min (pareto q u) N) := by
      refine ⟨(Measurable.pow_const (measurable_const.sub measurable_id).norm _).min measurable_const,
        N, fun u => ?_⟩
      show |min (pareto q u) N| ≤ N
      unfold pareto
      rw [abs_of_nonneg (le_min (rpow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _))]
      exact min_le_right _ _
    have h1 : f ρ n v = ρ g := by
      refine hρ.law _ _ (bdd_cell n v) hbg (Measure.map_congr ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
      simp only [hg, if_pos hu]
    rw [h1]
    refine le_trans (hρ.mono _ _ hbg hbp fun u => ?_) (hC N)
    have hpos : 0 ≤ min (pareto q u) N := le_min (rpow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)
    simp only [hg]
    split_ifs with hu
    swap; · exact hpos
    simp only [hv]
    split_ifs with hi
    swap; · exact hpos
    refine le_min ?_ hN
    have h1 := (cell_eq_iff n (cell n u) u hu).1 rfl
    have h2 : (1:ℝ) - s ≤ u := by
      refine le_trans ?_ h1.1
      have : ((n - k : ℕ):ℝ) ≤ ((cell n u).val : ℝ) := by exact_mod_cast hi
      rw [Nat.cast_sub hk] at this
      rw [hs, le_div_iff₀ hn]
      have e : (1 - (k:ℝ)/n) * n = n - k := by field_simp
      rw [e]; exact this
    have h3 : 0 < 1 - u := by linarith [hu.2]
    rw [hlam, pareto, abs_of_pos h3]
    exact rpow_le_rpow_of_nonpos h3 (by linarith) (by linarith)
  have hsum : ∑ i, p i * (v i - w i) = lam * tail n p k - ∑ i, p i * w i := by
    simp_rw [mul_sub]; rw [sum_sub_distrib]; congr 1
    rw [tail, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [hv]; split_ifs <;> ring
  have h1 := hsub v
  rw [hsum] at h1
  have h2 : ∑ i, p i * w i ≤ M := by
    refine (sum_le_sum (g := fun i => p i * M) fun i _ => mul_le_mul_of_nonneg_left (hwM i) (hp0 i)).trans ?_
    rw [← sum_mul, hp1, one_mul]
  have h3 : f ρ n 0 ≤ f ρ n w := f_mono hρ n hw0
  have h4 : lam * tail n p k ≤ C + M - f ρ n 0 := by linarith
  have h5 : lam * s ^ (1/q) = 1 := by
    rw [hlam, ← rpow_add hs0]; simp
  have := mul_le_mul_of_nonneg_right h4 (rpow_nonneg hs0.le (1/q))
  calc tail n p k = lam * tail n p k * s ^ (1/q) := by
        rw [mul_right_comm, h5, one_mul]
    _ ≤ _ := this

/-! ### Comparing two layered laws -/

/-- `ρ` of the layered variable whose level `j` has mass `s j` (the top part of `[0,1)`) -/
noncomputable def step (ε : ℝ) {m : ℕ} (s : Fin m → ℝ) (u : ℝ) : ℝ :=
  ε * ∑ j, if 1 - s j ≤ u then (1:ℝ) else 0

omit hρ [NeZero n] in
lemma bdd_step (ε : ℝ) {m : ℕ} (s : Fin m → ℝ) : Bdd (step ε s) := by
  refine ⟨Measurable.const_mul (Finset.measurable_sum _ fun j _ =>
    Measurable.ite measurableSet_Ici measurable_const measurable_const) _, |ε| * m, fun u => ?_⟩
  rw [step, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_of_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num)]
  exact (sum_le_sum (g := fun _ => (1:ℝ)) fun _ _ => by split_ifs <;> norm_num).trans (by simp)

omit hρ [NeZero n] in
lemma step_mono {ε : ℝ} (hε : 0 ≤ ε) {m : ℕ} {s t : Fin m → ℝ} (h : ∀ j, s j ≤ t j) (u : ℝ) :
    step ε s u ≤ step ε t u := by
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) hε
  by_cases h1 : 1 - s j ≤ u
  · rw [if_pos h1, if_pos (by linarith [h j])]
  · rw [if_neg h1]; split_ifs <;> norm_num

lemma rho_step_grid (ε : ℝ) {m : ℕ} (k : Fin m → ℕ) (hk : ∀ j, k j ≤ n) :
    ρ (step ε fun j => (k j : ℝ) / n) = f ρ n (layers n ε k) := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  refine hρ.law _ _ (bdd_step ε _) (bdd_cell n _) (Measure.map_congr ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
  unfold step layers
  congr 1
  refine sum_congr rfl fun j _ => if_congr ?_ rfl rfl
  have h0 : 0 ≤ u * n := mul_nonneg hu.1 hn.le
  have hlt : ⌊u * n⌋₊ < n := by rw [Nat.floor_lt h0]; nlinarith [hu.2]
  have e : ((cell n u).val) = ⌊u * n⌋₊ := min_eq_left (show ⌊u * n⌋₊ ≤ n - 1 by omega)
  rw [e, Nat.le_floor_iff h0, Nat.cast_sub (hk j)]
  have e2 : (1 - (k j:ℝ)/n) * n = n - k j := by field_simp
  rw [← e2, mul_le_mul_iff_left₀ hn]

/-- the comparison on a grid of `n` cells -/
lemma grid_bound (q : ℝ) (hq : 1 < q) (C M : ℝ) (hC : ∀ N : ℕ, ρ (fun u => min (pareto q u) N) ≤ C)
    (hM : 0 ≤ M) (ε : ℝ) (hε : 0 ≤ ε) {m : ℕ} (hmε : ε * m ≤ M)
    (a k : Fin m → ℕ) (ha : ∀ j, a j ≤ n) (hk : ∀ j, k j ≤ n) :
    f ρ n (layers n ε a) - f ρ n (layers n ε k) ≤
      ε * ∑ j, (|C| + M + |f ρ n 0|) * phi (1/q) ((k j:ℝ)/n) ((a j:ℝ)/n) := by
  set w := layers n ε a with hw
  obtain ⟨p, hpm, hp0, hp1, hsub⟩ := subgrad_mono hρ n w (layers_mono n hε a)
  set K := |C| + M + |f ρ n 0| with hK
  have hK0 : 0 ≤ K := by positivity
  have htail : ∀ i ≤ n, 0 < i → tail n p i ≤ K * ((i:ℝ)/n) ^ (1/q) := by
    intro i hi hi0
    refine (tail_le hρ n q hq C M hC w (layers_nonneg n hε a) (fun j => (layers_le n hε a j).trans hmε)
      p hp0 hp1 hsub i hi hi0).trans (mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (by positivity) _))
    have := le_abs_self C
    have := neg_le_abs (f ρ n 0)
    linarith
  have h := hsub (layers n ε k)
  simp_rw [mul_sub] at h
  rw [sum_sub_distrib, sum_layers n p ε k, hw, sum_layers n p ε a, ← hw] at h
  have : ε * ∑ j, tail n p (a j) - ε * ∑ j, tail n p (k j)
      ≤ ε * ∑ j, K * phi (1/q) ((k j:ℝ)/n) ((a j:ℝ)/n) := by
    rw [← mul_sub, ← sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) hε
    exact (le_abs_self _).trans (tail_incr n p hpm hp0 K (1/q) hK0 (by positivity) htail (ha j) (hk j))
  linarith

omit hρ [NeZero n] in
lemma phi_nonneg (r p a : ℝ) (ha : 0 ≤ a) : 0 ≤ phi r p a := by
  unfold phi; split_ifs with h
  · exact mul_nonneg (rpow_nonneg h.le _) (abs_nonneg _)
  · exact rpow_nonneg ha _

omit [NeZero n] in
/-- the key estimate: two layered laws, one of them on the grid `1/N` -/
lemma key (q : ℝ) (hq : 1 < q) (C M : ℝ) (hC : ∀ N : ℕ, ρ (fun u => min (pareto q u) N) ≤ C)
    (hM : 0 ≤ M) (ε : ℝ) (hε : 0 ≤ ε) {m : ℕ} (hmε : ε * m ≤ M)
    (N : ℕ) (hN : 0 < N) (c : Fin m → ℕ) (hc : ∀ j, c j ≤ N)
    (s : Fin m → ℝ) (hs0 : ∀ j, 0 ≤ s j) (hs1 : ∀ j, s j ≤ 1) :
    |ρ (step ε fun j => (c j : ℝ) / N) - ρ (step ε s)| ≤
      ε * ∑ j, (|C| + M + |ρ (fun _ => 0)|) * phi (1/q) (s j) ((c j:ℝ)/N) := by
  set K := |C| + M + |ρ (fun _ => 0)| with hK
  set a : Fin m → ℝ := fun j => (c j : ℝ) / N with ha
  -- grid points below and above `s`
  set lo : ℕ → Fin m → ℝ := fun L j => (⌊s j * (N * (L+1) : ℕ)⌋₊ : ℝ) / (N * (L+1) : ℕ) with hlo
  set hi : ℕ → Fin m → ℝ := fun L j => (⌈s j * (N * (L+1) : ℕ)⌉₊ : ℝ) / (N * (L+1) : ℕ) with hhi
  have bound : ∀ L, |ρ (step ε a) - ρ (step ε s)| ≤
      ε * ∑ j, K * max (phi (1/q) (lo L j) (a j)) (phi (1/q) (hi L j) (a j)) := by
    intro L
    set n := N * (L+1) with hn
    have hn0 : 0 < n := Nat.mul_pos hN (Nat.succ_pos L)
    haveI : NeZero n := ⟨hn0.ne'⟩
    have hnR : (0:ℝ) < n := by exact_mod_cast hn0
    set cc : Fin m → ℕ := fun j => c j * (L+1) with hcc
    set kl : Fin m → ℕ := fun j => ⌊s j * n⌋₊ with hkl
    set kh : Fin m → ℕ := fun j => ⌈s j * n⌉₊ with hkh
    have hcc' : ∀ j, cc j ≤ n := fun j => Nat.mul_le_mul_right _ (hc j)
    have hsn : ∀ j, s j * n ≤ n := fun j => by nlinarith [hs1 j]
    have hkl' : ∀ j, kl j ≤ n := fun j => Nat.floor_le_of_le (hsn j)
    have hkh' : ∀ j, kh j ≤ n := fun j => Nat.ceil_le.2 (hsn j)
    have ea : a = fun j => (cc j : ℝ) / n := by
      funext j
      have hL : ((L:ℝ)+1) ≠ 0 := by positivity
      simp only [ha, hcc, hn]; push_cast
      rw [mul_div_mul_right _ _ hL]
    have el : lo L = fun j => (kl j : ℝ) / n := rfl
    have eh : hi L = fun j => (kh j : ℝ) / n := rfl
    have hsl : ρ (step ε (lo L)) ≤ ρ (step ε s) := by
      refine hρ.mono _ _ (bdd_step _ _) (bdd_step _ _) (step_mono hε fun j => ?_)
      rw [el]; exact (div_le_iff₀ hnR).2 (Nat.floor_le (mul_nonneg (hs0 j) hnR.le))
    have hsh : ρ (step ε s) ≤ ρ (step ε (hi L)) := by
      refine hρ.mono _ _ (bdd_step _ _) (bdd_step _ _) (step_mono hε fun j => ?_)
      rw [eh]; exact (le_div_iff₀ hnR).2 (Nat.le_ceil _)
    have two : ∀ k : Fin m → ℕ, (∀ j, k j ≤ n) →
        |ρ (step ε fun j => (cc j:ℝ)/n) - ρ (step ε fun j => (k j:ℝ)/n)| ≤
          ε * ∑ j, K * phi (1/q) ((k j:ℝ)/n) ((cc j:ℝ)/n) := by
      intro k hk
      have h0 : f ρ n 0 = ρ (fun _ => 0) := rfl
      have up := grid_bound hρ n q hq C M hC hM ε hε hmε cc k hcc' hk
      rw [h0, ← hK, ← rho_step_grid hρ n ε cc hcc', ← rho_step_grid hρ n ε k hk] at up
      refine abs_le.2 ⟨?_, up⟩
      have h : ρ (step ε fun j => (k j:ℝ)/n) - ρ (step ε fun j => (cc j:ℝ)/n)
            ≤ ε * ∑ j, K * phi (1/q) ((k j:ℝ)/n) ((cc j:ℝ)/n) := by
        -- the subgradient at the reference point gives the reverse inequality
        obtain ⟨p, hpm, hp0, hp1, hsub⟩ := subgrad_mono hρ n (layers n ε k) (layers_mono n hε k)
        have hK0 : 0 ≤ K := by positivity
        have htail : ∀ i ≤ n, 0 < i → tail n p i ≤ K * ((i:ℝ)/n) ^ (1/q) := by
          intro i hi' hi0
          refine (tail_le hρ n q hq C M hC _ (layers_nonneg n hε k) (fun j => (layers_le n hε k j).trans hmε)
            p hp0 hp1 hsub i hi' hi0).trans (mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (by positivity) _))
          have := le_abs_self C
          have := neg_le_abs (f ρ n 0)
          rw [hK, ← h0]; linarith
        have h := hsub (layers n ε cc)
        simp_rw [mul_sub] at h
        rw [sum_sub_distrib, sum_layers n p ε cc, sum_layers n p ε k] at h
        rw [rho_step_grid hρ n ε cc hcc', rho_step_grid hρ n ε k hk]
        have : ε * ∑ j, tail n p (k j) - ε * ∑ j, tail n p (cc j)
            ≤ ε * ∑ j, K * phi (1/q) ((k j:ℝ)/n) ((cc j:ℝ)/n) := by
          rw [← mul_sub, ← sum_sub_distrib]
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) hε
          refine (le_abs_self _).trans ?_
          rw [abs_sub_comm]
          exact tail_incr n p hpm hp0 K (1/q) hK0 (by positivity) htail (hcc' j) (hk j)
        linarith
      linarith
    have tl := two kl hkl'
    have th := two kh hkh'
    rw [← ea, ← el] at tl
    rw [← ea, ← eh] at th
    have l1 : ε * ∑ j, K * phi (1/q) (lo L j) (a j)
        ≤ ε * ∑ j, K * max (phi (1/q) (lo L j) (a j)) (phi (1/q) (hi L j) (a j)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) hε
    have l2 : ε * ∑ j, K * phi (1/q) (hi L j) (a j)
        ≤ ε * ∑ j, K * max (phi (1/q) (lo L j) (a j)) (phi (1/q) (hi L j) (a j)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) hε
    have e1 : ∀ j, (cc j:ℝ)/n = a j := fun j => (congrFun ea j).symm
    have e2 : ∀ j, (kl j:ℝ)/n = lo L j := fun _ => rfl
    have e3 : ∀ j, (kh j:ℝ)/n = hi L j := fun _ => rfl
    simp only [e1, e2] at tl
    simp only [e1, e3] at th
    rw [abs_le] at tl th ⊢
    constructor <;> linarith [tl.1, tl.2, th.1, th.2]
  -- let the grid become fine
  have htop : Tendsto (fun L : ℕ => ((N * (L+1) : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp ?_
    refine tendsto_atTop_mono (fun L => ?_) tendsto_id
    exact (Nat.le_succ L).trans (Nat.le_mul_of_pos_left _ hN)
  have lim : ∀ j, Tendsto (fun L => max (phi (1/q) (lo L j) (a j)) (phi (1/q) (hi L j) (a j))) atTop
      (nhds (phi (1/q) (s j) (a j))) := by
    intro j
    rcases (hs0 j).eq_or_lt with h | h
    · have : ∀ L, lo L j = s j ∧ hi L j = s j := by
        intro L; simp [hlo, hhi, ← h]
      simp only [(this _).1, (this _).2, max_self]
      exact tendsto_const_nhds
    · have t1 : Tendsto (fun L => lo L j) atTop (nhds (s j)) :=
        (tendsto_nat_floor_mul_div_atTop (hs0 j)).comp htop
      have t2 : Tendsto (fun L => hi L j) atTop (nhds (s j)) :=
        (tendsto_nat_ceil_mul_div_atTop (hs0 j)).comp htop
      have hcont : ContinuousAt (fun p => p ^ (1/q - 1) * |a j - p|) (s j) :=
        (continuousAt_rpow_const _ _ (Or.inl h.ne')).mul
          (continuousAt_const.sub continuousAt_id).abs
      have conv : ∀ g : ℕ → ℝ, Tendsto g atTop (nhds (s j)) →
          Tendsto (fun L => phi (1/q) (g L) (a j)) atTop (nhds (phi (1/q) (s j) (a j))) := by
        intro g hg
        have e : phi (1/q) (s j) (a j) = s j ^ (1/q - 1) * |a j - s j| := if_pos h
        rw [e]
        refine (hcont.tendsto.comp hg).congr' ?_
        filter_upwards [hg.eventually (eventually_gt_nhds h)] with L hL
        simp only [Function.comp, phi, if_pos hL]
      have := (conv _ t1).max (conv _ t2)
      rwa [max_self] at this
  have total : Tendsto (fun L => ε * ∑ j, K * max (phi (1/q) (lo L j) (a j)) (phi (1/q) (hi L j) (a j)))
      atTop (nhds (ε * ∑ j, K * phi (1/q) (s j) (a j))) :=
    (tendsto_finsetSum _ fun j _ => (lim j).const_mul K).const_mul ε
  exact ge_of_tendsto' total bound

/-! ### Rounding a general law to layers -/

omit hρ [NeZero n] in
/-- laws of counts of nested events are determined by the probabilities of the events -/
lemma map_count {m : ℕ} (A B : Fin m → Set ℝ) (hA : ∀ j, MeasurableSet (A j)) (hB : ∀ j, MeasurableSet (B j))
    (aA : Antitone A) (aB : Antitone B) (h : ∀ j, U (A j) = U (B j)) (ε : ℝ) :
    U.map (fun u => ε * ∑ j, (A j).indicator (fun _ => (1:ℝ)) u)
      = U.map (fun u => ε * ∑ j, (B j).indicator (fun _ => (1:ℝ)) u) := by
  classical
  have count : ∀ (A : Fin m → Set ℝ), Antitone A → ∀ (u : ℝ) (i : ℕ) (hi : i < m),
      (univ.filter fun j => u ∈ A j).card ≤ i ↔ u ∉ A ⟨i, hi⟩ := by
    intro A aA u i hi
    constructor
    · intro hc hu
      have : Finset.Iic (⟨i, hi⟩ : Fin m) ⊆ univ.filter fun j => u ∈ A j := by
        intro j hj
        rw [mem_filter]; exact ⟨mem_univ _, aA (Finset.mem_Iic.1 hj) hu⟩
      have := card_le_card this
      rw [Fin.card_Iic] at this
      simp at this; omega
    · intro hu
      have : (univ.filter fun j => u ∈ A j) ⊆ Finset.Iio (⟨i, hi⟩ : Fin m) := by
        intro j hj
        rw [Finset.mem_Iio]
        by_contra hc
        exact hu (aA (not_lt.1 hc) (mem_filter.1 hj).2)
      have := card_le_card this
      rwa [Fin.card_Iio] at this
  have meas : ∀ (A : Fin m → Set ℝ), (∀ j, MeasurableSet (A j)) →
      Measurable fun u => (univ.filter fun j => u ∈ A j).card := by
    intro A hA
    simp only [card_filter]
    exact Finset.measurable_sum _ fun j _ => Measurable.ite (hA j) measurable_const measurable_const
  have rep : ∀ (A : Fin m → Set ℝ), (∀ j, MeasurableSet (A j)) →
      U.map (fun u => ε * ∑ j, (A j).indicator (fun _ => (1:ℝ)) u)
        = (U.map fun u => (univ.filter fun j => u ∈ A j).card).map (fun c : ℕ => ε * c) := by
    intro A hA
    rw [Measure.map_map (measurable_of_countable _) (meas A hA)]
    congr 1; funext u
    simp only [Function.comp, Set.indicator_apply, card_filter, Nat.cast_sum]
    push_cast; rfl
  rw [rep A hA, rep B hB]
  congr 1
  haveI : IsProbabilityMeasure (U.map fun u => (univ.filter fun j => u ∈ A j).card) :=
    ⟨by rw [Measure.map_apply (meas A hA) MeasurableSet.univ]; simp⟩
  haveI : IsProbabilityMeasure (U.map fun u => (univ.filter fun j => u ∈ B j).card) :=
    ⟨by rw [Measure.map_apply (meas B hB) MeasurableSet.univ]; simp⟩
  refine Measure.ext_of_Iic _ _ fun i => ?_
  rw [Measure.map_apply (meas A hA) measurableSet_Iic, Measure.map_apply (meas B hB) measurableSet_Iic]
  by_cases hi : i < m
  · have e : ∀ (A : Fin m → Set ℝ), Antitone A →
        (fun u => (univ.filter fun j => u ∈ A j).card) ⁻¹' Set.Iic i = (A ⟨i, hi⟩)ᶜ := by
      intro A aA; ext u; exact count A aA u i hi
    rw [e A aA, e B aB, prob_compl_eq_one_sub (hA _), prob_compl_eq_one_sub (hB _), h]
  · have e : ∀ (A : Fin m → Set ℝ),
        (fun u => (univ.filter fun j => u ∈ A j).card) ⁻¹' Set.Iic i = Set.univ := by
      intro A; ext u
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
      exact (card_le_univ _).trans (by simp; omega)
    rw [e A, e B]

omit hρ [NeZero n] in
lemma U_top (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : U (Set.Ici (1 - p)) = ENNReal.ofReal p := by
  rw [U, Measure.restrict_apply measurableSet_Ici]
  have : Set.Ici (1 - p) ∩ Set.Ico (0:ℝ) 1 = Set.Ico (1-p) 1 := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ico]
    constructor
    · rintro ⟨a, _, c⟩; exact ⟨a, c⟩
    · rintro ⟨a, c⟩; exact ⟨a, by linarith, c⟩
  rw [this, Real.volume_Ico]; congr 1; ring

omit [NeZero n] in
/-- rounding: a variable with values in `[0,M]` is within `ε` of the layered variable -/
lemma rho_round (X : ℝ → ℝ) (hX : Bdd X) (M ε : ℝ) (hM : 0 ≤ M) (hε : 0 < ε)
    (hXM : ∀ᵐ u ∂U, X u ∈ Set.Icc 0 M) {m : ℕ} (hm : m = ⌊M/ε⌋₊) (s : Fin m → ℝ) (hs0 : ∀ j, 0 ≤ s j) (hs1 : ∀ j, s j ≤ 1)
    (hs : ∀ j : Fin m, U {u | ((j:ℕ)+1) * ε ≤ X u} = ENNReal.ofReal (s j)) :
    |ρ X - ρ (step ε s)| ≤ ε := by
  set X' : ℝ → ℝ := fun u => max 0 (min (X u) M) with hX'
  have hX'b : Bdd X' := by
    refine ⟨measurable_const.max (hX.1.min measurable_const), M, fun u => ?_⟩
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le hM (min_le_right _ _)
  have h1 : ρ X = ρ X' := by
    refine hρ.law _ _ hX hX'b (Measure.map_congr ?_)
    filter_upwards [hXM] with u hu
    simp only [hX', min_eq_left hu.2, max_eq_right hu.1]
  have hlev : ∀ j : Fin m, ((j:ℕ)+1) * ε ≤ M := by
    intro j
    have h2 : ((j:ℕ):ℝ) + 1 ≤ (m:ℝ) := by exact_mod_cast j.isLt
    have h3 : (m:ℝ) ≤ M/ε := hm ▸ Nat.floor_le (div_nonneg hM hε.le)
    have := (le_div_iff₀ hε).1 (h2.trans h3)
    linarith
  set A : Fin m → Set ℝ := fun j => {u | ((j:ℕ)+1) * ε ≤ X' u} with hA
  set Z : ℝ → ℝ := fun u => ε * ∑ j, (A j).indicator (fun _ => (1:ℝ)) u with hZ
  have hAm : ∀ j, MeasurableSet (A j) := fun j => measurableSet_le measurable_const hX'b.1
  have hAX : ∀ j : Fin m, A j = {u | ((j:ℕ)+1) * ε ≤ X u} := by
    intro j; ext u
    have hpos : 0 < (((j:ℕ):ℝ)+1) * ε := by positivity
    simp only [hA, hX', Set.mem_setOf_eq, le_max_iff, le_min_iff]
    constructor
    · rintro (h | ⟨h, _⟩)
      · linarith
      · exact h
    · intro h; exact Or.inr ⟨h, hlev j⟩
  -- `Z ≤ X' ≤ Z + ε`
  have hZ' : ∀ u, Z u ≤ X' u ∧ X' u ≤ Z u + ε := by
    intro u
    have hx0 : 0 ≤ X' u := le_max_left _ _
    have hxM : X' u ≤ M := max_le hM (min_le_right _ _)
    set t := ⌊X' u / ε⌋₊ with ht
    have htm : t ≤ m := hm ▸ Nat.floor_le_floor (div_le_div_of_nonneg_right hxM hε.le)
    have hsum : ∑ j, (A j).indicator (fun _ => (1:ℝ)) u = t := by
      have e : ∀ j : Fin m, (A j).indicator (fun _ => (1:ℝ)) u = if (j:ℕ) < t then 1 else 0 := by
        intro j
        rw [Set.indicator_apply]
        refine if_congr ?_ rfl rfl
        simp only [hA, Set.mem_setOf_eq]
        rw [Nat.lt_iff_add_one_le, ht, Nat.le_floor_iff (div_nonneg hx0 hε.le), le_div_iff₀ hε]
        push_cast; rfl
      simp_rw [e]
      rw [Fin.sum_univ_eq_sum_range (fun j => if j < t then (1:ℝ) else 0), ← sum_filter]
      have : (Finset.range m).filter (fun j => j < t) = Finset.range t := by
        ext j; simp only [mem_filter, mem_range]; omega
      rw [this]; simp
    have a1 := Nat.floor_le (div_nonneg hx0 hε.le)
    have a2 := Nat.lt_floor_add_one (X' u / ε)
    rw [← ht] at a1 a2
    rw [le_div_iff₀ hε] at a1
    rw [div_lt_iff₀ hε] at a2
    simp only [hZ, hsum]
    constructor <;> nlinarith
  have hZb : Bdd Z := by
    refine ⟨(Finset.measurable_sum _ fun j _ => measurable_const.indicator (hAm j)).const_mul _,
      M + ε, fun u => ?_⟩
    have h0 : 0 ≤ Z u := mul_nonneg hε.le (sum_nonneg fun _ _ => Set.indicator_nonneg (by simp) _)
    have : X' u ≤ M := max_le hM (min_le_right _ _)
    rw [abs_of_nonneg h0]; linarith [(hZ' u).1]
  have h2 : ρ Z ≤ ρ X' := hρ.mono _ _ hZb hX'b fun u => (hZ' u).1
  have h3 : ρ X' ≤ ρ Z + ε := by
    rw [← hρ.cash Z ε hZb]
    refine hρ.mono _ _ hX'b ?_ fun u => (hZ' u).2
    obtain ⟨hm1, B, hB⟩ := hZb
    exact ⟨hm1.add_const _, B + |ε|, fun u => (abs_add_le _ _).trans (by linarith [hB u])⟩
  -- same law as the step variable
  have h4 : ρ Z = ρ (step ε s) := by
    refine hρ.law _ _ hZb (bdd_step _ _) ?_
    have anti : Antitone s := by
      intro i j hij
      have : U {u | ((j:ℕ)+1) * ε ≤ X u} ≤ U {u | ((i:ℕ)+1) * ε ≤ X u} := by
        refine measure_mono fun u hu => le_trans ?_ (show ((j:ℕ)+1) * ε ≤ X u from hu)
        have : ((i:ℕ):ℝ) ≤ (j:ℕ) := by exact_mod_cast hij
        exact mul_le_mul_of_nonneg_right (by linarith) hε.le
      rw [hs, hs] at this
      exact (ENNReal.ofReal_le_ofReal_iff (hs0 i)).1 this
    have e : step ε s = fun u => ε * ∑ j, (Set.Ici (1 - s j)).indicator (fun _ => (1:ℝ)) u := by
      funext u; simp only [step, Set.indicator_apply, Set.mem_Ici]
    rw [e]
    refine map_count A _ hAm (fun _ => measurableSet_Ici) ?_ ?_ (fun j => ?_) ε
    · intro i j hij u hu
      refine le_trans ?_ (show ((j:ℕ)+1) * ε ≤ X' u from hu)
      have : ((i:ℕ):ℝ) ≤ (j:ℕ) := by exact_mod_cast hij
      exact mul_le_mul_of_nonneg_right (by linarith) hε.le
    · intro i j hij
      exact Set.Ici_subset_Ici.2 (by linarith [anti hij])
    · rw [hAX, hs, U_top _ (hs0 j) (hs1 j)]
  rw [h1, ← h4, abs_le]; constructor <;> linarith

/-! ### The binomial estimate and the main theorem -/

section Main
variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]

/-- empirical frequency of the set `A` -/
noncomputable def freq {N : ℕ} (A : Set α) (x : Fin N → α) : ℝ := (∑ i, A.indicator (fun _ => (1:ℝ)) (x i)) / N

omit hρ [NeZero n] in
lemma expect_phi (A : Set α) (hA : MeasurableSet A) (N : ℕ) (hN : 0 < N) (q : ℝ) (hq : 1 < q) :
    Integrable (fun x : Fin N → α => phi (1/q) (μ.real A) (freq A x)) (Measure.pi fun _ => μ) ∧
    ∫ x, phi (1/q) (μ.real A) (freq A x) ∂(Measure.pi fun _ : Fin N => μ)
      ≤ 2 * (N:ℝ) ^ (-(min (1/q) (1/2))) := by
  set P := Measure.pi fun _ : Fin N => μ with hP
  set p := μ.real A with hp
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := measureReal_le_one
  set g : α → ℝ := A.indicator (fun _ => (1:ℝ)) with hg
  have gm : Measurable g := measurable_const.indicator hA
  have gb : ∀ a, 0 ≤ g a ∧ g a ≤ 1 := by
    intro a; by_cases ha : a ∈ A <;> simp [hg, ha]
  have gLp : MemLp g 2 μ := MemLp.of_bound gm.aestronglyMeasurable 1
    (ae_of_all _ fun a => by rw [Real.norm_eq_abs, abs_of_nonneg (gb a).1]; exact (gb a).2)
  have gint : ∫ a, g a ∂μ = p := by rw [hg, integral_indicator_const _ hA]; simp [hp]
  have fm : Measurable fun x : Fin N → α => freq A x :=
    (Finset.measurable_sum _ fun i _ => gm.comp (measurable_pi_apply i)).div_const _
  have fb : ∀ x : Fin N → α, 0 ≤ freq A x ∧ freq A x ≤ 1 := by
    intro x
    refine ⟨div_nonneg (sum_nonneg fun i _ => (gb _).1) hNR.le, ?_⟩
    rw [freq, div_le_one hNR]
    exact (sum_le_sum (g := fun _ => (1:ℝ)) fun i _ => (gb (x i)).2).trans (by simp)
  have integ : ∀ h : (Fin N → α) → ℝ, Measurable h → (∃ B, ∀ x, |h x| ≤ B) → Integrable h P := by
    intro h hm ⟨B, hB⟩
    exact Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ hB)
  have fint : Integrable (fun x => freq A x) P :=
    integ _ fm ⟨1, fun x => by rw [abs_of_nonneg (fb x).1]; exact (fb x).2⟩
  have Ef : ∫ x, freq A x ∂P = p := by
    unfold freq
    rw [integral_div, integral_finsetSum]
    · have : ∀ i : Fin N, ∫ x, g (x i) ∂P = p := by
        intro i
        rw [hP, integral_comp_eval (μ := fun _ : Fin N => μ) gm.aestronglyMeasurable, gint]
      rw [sum_congr rfl fun i _ => this i]
      simp; field_simp
    · intro i _
      exact integ _ (gm.comp (measurable_pi_apply i))
        ⟨1, fun x => by rw [abs_of_nonneg (gb _).1]; exact (gb _).2⟩
  have zint : Integrable (fun x => |freq A x - p|) P := (fint.sub (integrable_const p)).abs
  -- second moment
  have var : ∫ x, (freq A x - p)^2 ∂P ≤ p / N := by
    have e1 : variance (fun x => freq A x) P = ∫ x, (freq A x - p)^2 ∂P := by
      rw [variance_eq_integral fm.aemeasurable, Ef]
    have e2 : (fun x : Fin N → α => freq A x) = fun x => (N:ℝ)⁻¹ * (∑ i, fun ω : Fin N → α => g (ω i)) x := by
      funext x; simp only [freq, Finset.sum_apply, hg]; ring
    have e3 : variance g μ ≤ p := by
      refine (variance_le_expectation_sq gm.aestronglyMeasurable).trans (le_of_eq ?_)
      rw [← gint]; refine integral_congr_ae (ae_of_all _ fun a => ?_)
      by_cases ha : a ∈ A <;> simp [hg, ha]
    rw [← e1, e2, variance_const_mul, hP,
      variance_sum_pi (μ := fun _ : Fin N => μ) (X := fun _ => g) (fun _ => gLp)]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ((N:ℝ)⁻¹)^2 * (N * variance g μ) = variance g μ / N := by field_simp
    rw [this]; exact div_le_div_of_nonneg_right e3 hNR.le
  have first1 : ∫ x, |freq A x - p| ∂P ≤ √(p / N) := by
    refine le_sqrt_of_sq_le ?_
    have m2 : MemLp (fun x => |freq A x - p|) 2 P := by
      refine MemLp.of_bound ((fm.sub_const p).norm.aestronglyMeasurable) 1 (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_abs, abs_le]
      constructor <;> linarith [(fb x).1, (fb x).2]
    have h := variance_eq_sub m2
    have h0 := variance_nonneg (fun x => |freq A x - p|) P
    have : ∫ x, ((fun x => |freq A x - p|)^2) x ∂P = ∫ x, (freq A x - p)^2 ∂P := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_); simp [sq_abs]
    rw [this] at h; linarith
  have first2 : ∫ x, |freq A x - p| ∂P ≤ 2 * p := by
    refine (integral_mono zint (fint.add (integrable_const p)) fun x => ?_).trans (le_of_eq ?_)
    · rw [Pi.add_apply, abs_le]; constructor <;> linarith [(fb x).1]
    · rw [integral_add' fint (integrable_const p), Ef]; simp; ring
  rcases hp0.eq_or_lt with h | h
  · -- `p = 0`
    have z : (fun x => freq A x) =ᵐ[P] 0 := by
      refine (integral_eq_zero_iff_of_nonneg (fun x => (fb x).1) fint).1 ?_
      rw [Ef, ← h]
    have z' : (fun x => phi (1/q) p (freq A x)) =ᵐ[P] fun _ => 0 := by
      filter_upwards [z] with x hx
      have hx' : freq A x = 0 := hx
      rw [phi, if_neg (by rw [← h]; exact lt_irrefl 0), hx', zero_rpow (by positivity)]
    refine ⟨(integrable_const (0:ℝ)).congr z'.symm, ?_⟩
    rw [integral_congr_ae z']
    simp only [integral_zero]; positivity
  · have e : (fun x : Fin N → α => phi (1/q) p (freq A x)) = fun x : Fin N → α => p ^ (1/q - 1) * |freq A x - p| := by
      funext x; rw [phi, if_pos h]
    refine ⟨e ▸ zint.const_mul _, ?_⟩
    rw [e, integral_const_mul]
    have hr : 0 < 1/q := by positivity
    have hr1 : 1/q ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hpp : 0 ≤ p ^ (1/q - 1) := rpow_nonneg hp0 _
    have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
    have mono : ∀ t, min (1/q) (1/2) ≤ t → (N:ℝ) ^ (-t) ≤ (N:ℝ) ^ (-(min (1/q) (1/2))) :=
      fun t ht => rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hpos : (0:ℝ) ≤ (N:ℝ) ^ (-(min (1/q) (1/2))) := rpow_nonneg hNR.le _
    rcases le_or_gt p (N:ℝ)⁻¹ with hs | hs
    · have : p ^ (1/q - 1) * (2*p) = 2 * p ^ (1/q) := by
        rw [rpow_sub_one h.ne']; field_simp
      refine (mul_le_mul_of_nonneg_left first2 hpp).trans (this ▸ ?_)
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine (rpow_le_rpow hp0 hs hr.le).trans ?_
      rw [inv_rpow hNR.le, ← rpow_neg hNR.le]
      exact mono _ (min_le_left _ _)
    · have e2 : p ^ (1/q - 1) * √(p / N) = p ^ (1/q - 1/2) * (N:ℝ) ^ (-(1/2):ℝ) := by
        have a1 : p ^ (1/q - 1/2) = p ^ (1/q - 1) * √p := by
          rw [sqrt_eq_rpow, ← rpow_add h]; congr 1; ring
        have a2 : (N:ℝ) ^ (-(1/2):ℝ) = (√(N:ℝ))⁻¹ := by rw [rpow_neg hNR.le, sqrt_eq_rpow]
        rw [sqrt_div hp0, a1, a2]; ring
      refine (mul_le_mul_of_nonneg_left first1 hpp).trans (e2 ▸ ?_)
      refine le_trans ?_ (le_mul_of_one_le_left hpos (by norm_num))
      rcases le_or_gt (1/2 : ℝ) (1/q) with hc | hc
      · have : p ^ (1/q - 1/2) ≤ 1 := rpow_le_one hp0 hp1 (by linarith)
        refine (mul_le_of_le_one_left (rpow_nonneg hNR.le _) this).trans ?_
        rw [min_eq_right hc]
      · have h1 : p ^ (1/q - 1/2) ≤ ((N:ℝ)⁻¹) ^ (1/q - 1/2) :=
          rpow_le_rpow_of_nonpos (inv_pos.2 hNR) hs.le (by linarith)
        refine (mul_le_mul_of_nonneg_right h1 (rpow_nonneg hNR.le _)).trans ?_
        rw [inv_rpow hNR.le, ← rpow_neg hNR.le, ← rpow_add hNR, min_eq_left hc.le]
        exact le_of_eq (by ring_nf)

omit [NeZero n] in
/-- **Main theorem.** For every `q`-regular law-invariant convex risk measure and every bounded `F` there is a
constant `Cst`, independent of the law `μ` and of `N`, such that the plug-in error is dominated by a
random variable of expectation at most `Cst * N ^ (-min (1/q) (1/2))`. -/
theorem plugin_rate (q : ℝ) (hq : 1 < q) (hreg : Regular ρ q) (F : α → ℝ) (hF : Measurable F)
    (B : ℝ) (hB : ∀ a, |F a| ≤ B) :
    ∃ Cst : ℝ, ∀ (μ : Measure α) [IsProbabilityMeasure μ] (N : ℕ), 0 < N →
      ∃ D : (Fin N → α) → ℝ, Integrable D (Measure.pi fun _ => μ) ∧
        ∫ x, D x ∂(Measure.pi fun _ => μ) ≤ Cst * (N:ℝ) ^ (-(min (1/q) (1/2))) ∧
        ∀ (x : Fin N → α) (X Y : ℝ → ℝ), Bdd X → Bdd Y → U.map X = μ.map F →
          U.map Y = (N:ENNReal)⁻¹ • ∑ i, Measure.dirac (F (x i)) → |ρ X - ρ Y| ≤ D x := by
  obtain ⟨C, hC⟩ := hreg
  set B' := |B| with hB'
  set M := 2 * B' with hM
  have hM0 : 0 ≤ M := by positivity
  set K := |C| + M + |ρ (fun _ => 0)| with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨2 + 2 * K * M, fun μ _ N hN => ?_⟩
  set r := min (1/q) (1/2) with hr
  set ε : ℝ := (N:ℝ) ^ (-r) with hε
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have hε0 : 0 < ε := rpow_pos_of_pos hNR _
  set m := ⌊M/ε⌋₊ with hm
  have hmε : ε * m ≤ M := by
    have : (m:ℝ) ≤ M/ε := Nat.floor_le (div_nonneg hM0 hε0.le)
    rw [le_div_iff₀ hε0] at this; linarith
  set G : α → ℝ := fun a => F a + B' with hG
  have hGm : Measurable G := hF.add_const _
  have hGr : ∀ a, G a ∈ Set.Icc 0 M := by
    intro a
    have := abs_le.1 ((hB a).trans (le_abs_self B))
    constructor <;> simp only [hG, hM, hB'] <;> linarith [this.1, this.2]
  set A : Fin m → Set α := fun j => {a | ((j:ℕ)+1) * ε ≤ G a} with hA
  have hAm : ∀ j, MeasurableSet (A j) := fun j => measurableSet_le measurable_const hGm
  set D : (Fin N → α) → ℝ := fun x =>
    2 * ε + ε * ∑ j, K * phi (1/q) (μ.real (A j)) (freq (A j) x) with hD
  have ei := fun j => expect_phi μ (A j) (hAm j) N hN q hq
  have sint : Integrable (fun x : Fin N → α => ∑ j, K * phi (1/q) (μ.real (A j)) (freq (A j) x))
      (Measure.pi fun _ => μ) := integrable_finsetSum _ fun j _ => (ei j).1.const_mul K
  refine ⟨D, (integrable_const _).add (sint.const_mul ε), ?_, ?_⟩
  · have h1 : ∫ x, D x ∂(Measure.pi fun _ : Fin N => μ) = 2 * ε + ε * ∑ j : Fin m,
        K * ∫ x, phi (1/q) (μ.real (A j)) (freq (A j) x) ∂(Measure.pi fun _ : Fin N => μ) := by
      simp only [hD]
      rw [integral_add (integrable_const _) (sint.const_mul ε), integral_const]
      simp only [integral_const_mul]
      rw [integral_finsetSum _ fun j _ => (ei j).1.const_mul K]
      simp [integral_const_mul]
    rw [h1]
    have h2 : ∑ j : Fin m, K * ∫ x, phi (1/q) (μ.real (A j)) (freq (A j) x) ∂(Measure.pi fun _ : Fin N => μ)
        ≤ m * (K * (2 * ε)) := by
      refine (sum_le_sum (g := fun _ => K * (2 * ε)) fun j _ =>
        mul_le_mul_of_nonneg_left (ei j).2 hK0).trans (by simp)
    have h3 := mul_le_mul_of_nonneg_left h2 hε0.le
    have h4 : ε * (m * (K * (2 * ε))) = (ε * m) * (2 * K * ε) := by ring
    have h5 := mul_le_mul_of_nonneg_right hmε (show 0 ≤ 2 * K * ε by positivity)
    nlinarith
  · intro x X Y hX hY lX lY
    have shift : ∀ Z : ℝ → ℝ, Bdd Z → Bdd (fun u => Z u + B') := by
      intro Z ⟨hZm, b, hb⟩
      exact ⟨hZm.add_const _, b + |B'|, fun u => (abs_add_le _ _).trans (by linarith [hb u])⟩
    have diff : ρ X - ρ Y = ρ (fun u => X u + B') - ρ (fun u => Y u + B') := by
      rw [hρ.cash X B' hX, hρ.cash Y B' hY]; ring
    have pre : ∀ (Z : ℝ → ℝ), Measurable Z → ∀ (η : Measure α), U.map Z = η.map F →
        ∀ S : Set ℝ, MeasurableSet S → U ((fun u => Z u + B') ⁻¹' S) = η (G ⁻¹' S) := by
      intro Z hZm η h S hS
      have hS' : MeasurableSet ((fun t : ℝ => t + B') ⁻¹' S) := measurable_add_const B' hS
      have := congrArg (fun ν : Measure ℝ => ν ((fun t => t + B') ⁻¹' S)) h
      simp only [Measure.map_apply hZm hS', Measure.map_apply hF hS'] at this
      exact this
    set e : Measure α := (N:ENNReal)⁻¹ • ∑ i, Measure.dirac (x i) with he
    have eY : U.map Y = e.map F := by
      rw [lY]
      refine Measure.ext fun S hS => ?_
      rw [he, Measure.map_apply hF hS]
      simp only [Measure.smul_apply, Measure.finsetSum_apply, Measure.dirac_apply' _ hS,
        Measure.dirac_apply' _ (hF hS)]
      rfl
    set cnt : Fin m → ℕ := fun j => (univ.filter fun i => x i ∈ A j).card with hcnt
    have hcnt' : ∀ j, cnt j ≤ N := fun j => (card_le_univ _).trans (by simp)
    have eA : ∀ j, e (A j) = ENNReal.ofReal ((cnt j : ℝ)/N) := by
      intro j
      classical
      rw [he, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul,
        ENNReal.ofReal_div_of_pos hNR, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
        ENNReal.div_eq_inv_mul]
      congr 1
      have : ∀ i, Measure.dirac (x i) (A j) = if x i ∈ A j then 1 else 0 := by
        intro i; rw [Measure.dirac_apply' _ (hAm j), Set.indicator_apply]; rfl
      simp_rw [this]
      rw [hcnt, sum_boole]
    have eF : ∀ j, freq (A j) x = (cnt j : ℝ)/N := by
      intro j
      classical
      unfold freq
      congr 1
      simp only [Set.indicator_apply, sum_boole, hcnt]
    have ae01 : ∀ (Z : ℝ → ℝ), Measurable Z → ∀ (η : Measure α), U.map Z = η.map F →
        ∀ᵐ u ∂U, Z u + B' ∈ Set.Icc 0 M := by
      intro Z hZm η h
      rw [ae_iff]
      have := pre Z hZm η h (Set.Icc 0 M)ᶜ measurableSet_Icc.compl
      have e0 : G ⁻¹' (Set.Icc 0 M)ᶜ = ∅ := by
        ext a; simpa using hGr a
      rw [e0, measure_empty] at this
      exact this
    have hs0 : ∀ j, 0 ≤ μ.real (A j) := fun _ => measureReal_nonneg
    have hs1 : ∀ j, μ.real (A j) ≤ 1 := fun _ => measureReal_le_one
    have a0 : ∀ j, 0 ≤ (cnt j : ℝ)/N := fun _ => by positivity
    have a1 : ∀ j, (cnt j : ℝ)/N ≤ 1 := fun j => by
      rw [div_le_one hNR]; exact_mod_cast hcnt' j
    have rX := rho_round hρ (fun u => X u + B') (shift X hX) M ε hM0 hε0 (ae01 X hX.1 μ lX)
      hm (fun j => μ.real (A j)) hs0 hs1 (fun j => by
        have h := pre X hX.1 μ lX (Set.Ici (((j:ℕ)+1) * ε)) measurableSet_Ici
        have h' : U {u | ((j:ℕ)+1) * ε ≤ X u + B'} = μ (A j) := h
        rw [h', ofReal_measureReal])
    have rY := rho_round hρ (fun u => Y u + B') (shift Y hY) M ε hM0 hε0 (ae01 Y hY.1 e eY)
      hm (fun j => (cnt j : ℝ)/N) a0 a1 (fun j => by
        have h := pre Y hY.1 e eY (Set.Ici (((j:ℕ)+1) * ε)) measurableSet_Ici
        have h' : U {u | ((j:ℕ)+1) * ε ≤ Y u + B'} = e (A j) := h
        rw [h', eA])
    have kk := key hρ q hq C M hC hM0 ε hε0.le hmε N hN cnt hcnt' (fun j => μ.real (A j)) hs0 hs1
    rw [diff]
    simp only [hD, eF]
    rw [abs_le] at rX rY kk ⊢
    constructor <;> linarith [rX.1, rX.2, rY.1, rY.2, kk.1, kk.2]

end Main

omit hρ [NeZero n] in
/-- **Proposition 2.5 cannot hold with `N^(-1/(2q))`**: if `ρ` is `p`-regular for some `p < 2q` (in particular if
it is `q`-regular, or `(q+ε)`-regular for every `ε > 0`, as in Proposition 2.5) and `F` is bounded, then no
`c > 0` satisfies `sup_μ E |ρ_μ(F) - ρ_{μ_N}(F)| ≥ c N^(-1/(2q))` for all `N ≥ 1`. -/
theorem not_half_rate {α : Type*} [MeasurableSpace α] (hρ : IsRiskMeasure ρ) (q p : ℝ) (hq : 1 < q)
    (hp : 1 < p) (hpq : p < 2 * q) (hreg : Regular ρ p) (F : α → ℝ) (hF : Measurable F) (B : ℝ) (hB : ∀ a, |F a| ≤ B)
    (c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, 0 < N ∧ ∀ (μ : Measure α) [IsProbabilityMeasure μ] (X : ℝ → ℝ) (Y : (Fin N → α) → ℝ → ℝ),
      Bdd X → (∀ x, Bdd (Y x)) → U.map X = μ.map F →
      (∀ x, U.map (Y x) = (N:ENNReal)⁻¹ • ∑ i, Measure.dirac (F (x i))) →
      ∫⁻ x, ENNReal.ofReal |ρ X - ρ (Y x)| ∂(Measure.pi fun _ => μ)
        < ENNReal.ofReal (c * (N:ℝ) ^ (-(1/(2*q)))) := by
  obtain ⟨Cst, h⟩ := plugin_rate (α := α) hρ p hp hreg F hF B hB
  set r := min (1/p) (1/2) with hr
  set d := r - 1/(2*q) with hd
  have hq0 : 0 < q := by linarith
  have hd0 : 0 < d := by
    have h1 : 1/(2*q) < 1/p := one_div_lt_one_div_of_lt (by linarith) hpq
    have h2 : 1/(2*q) < 1/2 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    have := lt_min h1 h2
    rw [hd, hr]; linarith
  have t : Tendsto (fun N : ℕ => Cst * (N:ℝ) ^ (-d)) atTop (nhds (Cst * 0)) :=
    ((tendsto_rpow_neg_atTop hd0).comp tendsto_natCast_atTop_atTop).const_mul _
  rw [mul_zero] at t
  obtain ⟨N, hN1, hN0⟩ := ((t.eventually (gt_mem_nhds hc)).and (eventually_gt_atTop 0)).exists
  refine ⟨N, hN0, fun μ _ X Y hX hY lX lY => ?_⟩
  obtain ⟨D, Di, DE, Db⟩ := h μ N hN0
  have hNR : (0:ℝ) < N := by exact_mod_cast hN0
  have D0 : ∀ x, 0 ≤ D x := fun x => (abs_nonneg _).trans (Db x X (Y x) hX (hY x) lX (lY x))
  have lt : Cst * (N:ℝ) ^ (-r) < c * (N:ℝ) ^ (-(1/(2*q))) := by
    have e : (N:ℝ) ^ (-r) = (N:ℝ) ^ (-d) * (N:ℝ) ^ (-(1/(2*q))) := by
      rw [← rpow_add hNR, hd]; congr 1; ring
    rw [e, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hN1 (rpow_pos_of_pos hNR _)
  calc ∫⁻ x, ENNReal.ofReal |ρ X - ρ (Y x)| ∂(Measure.pi fun _ => μ)
      ≤ ∫⁻ x, ENNReal.ofReal (D x) ∂(Measure.pi fun _ => μ) :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (Db x X (Y x) hX (hY x) lX (lY x))
    _ = ENNReal.ofReal (∫ x, D x ∂(Measure.pi fun _ => μ)) :=
        (ofReal_integral_eq_lintegral_ofReal Di (ae_of_all _ D0)).symm
    _ < _ := (ENNReal.ofReal_lt_ofReal_iff (mul_pos hc (rpow_pos_of_pos hNR _))).2 (DE.trans_lt lt)

/-! ### Non-vacuity of the laws -/

/-- every bounded `F` and law `μ` have a bounded random variable on `[0,1)` with the law of `F` -/
lemma exists_X {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (F : α → ℝ)
    (hF : Measurable F) (B : ℝ) (hB : ∀ a, |F a| ≤ B) : ∃ X, Bdd X ∧ U.map X = μ.map F := by
  haveI : IsProbabilityMeasure (μ.map F) :=
    ⟨by rw [Measure.map_apply hF MeasurableSet.univ]; simp⟩
  obtain ⟨g, hg, hmap⟩ := (μ.map F).exists_measurable_map_eq
  set h : ℝ → ℝ := fun u => max (-|B|) (min (g (Set.projIcc 0 1 zero_le_one u)) |B|) with hh
  have hm : Measurable h :=
    measurable_const.max ((hg.comp continuous_projIcc.measurable).min measurable_const)
  refine ⟨h, ⟨hm, |B|, fun u => abs_le.2 ⟨le_max_left _ _,
    max_le (by linarith [abs_nonneg B]) (min_le_right _ _)⟩⟩, ?_⟩
  -- the clamp does not change the law
  have hclamp : (fun t : ℝ => max (-|B|) (min t |B|)) =ᵐ[μ.map F] id := by
    refine (ae_map_iff hF.aemeasurable ?_).2 (ae_of_all _ fun a => ?_)
    · exact measurableSet_eq_fun (measurable_const.max (measurable_id.min measurable_const)) measurable_id
    · have := abs_le.1 ((hB a).trans (le_abs_self B))
      simp only [id, min_eq_left this.2, max_eq_right this.1]
  have hu : U.map (Set.projIcc (0:ℝ) 1 zero_le_one) = (volume : Measure unitInterval) := by
    have e : U = (volume : Measure unitInterval).map Subtype.val := by
      rw [unitInterval.volume_def, map_comap_subtype_coe measurableSet_Icc, U]
      exact Measure.restrict_congr_set Ico_ae_eq_Icc
    rw [e, Measure.map_map continuous_projIcc.measurable measurable_subtype_coe]
    have : Set.projIcc (0:ℝ) 1 zero_le_one ∘ Subtype.val = id := by
      funext x; exact Set.projIcc_val _ x
    rw [this, Measure.map_id]
  have hc : Measurable fun t : ℝ => max (-|B|) (min t |B|) :=
    measurable_const.max (measurable_id.min measurable_const)
  have s1 : U.map (g ∘ Set.projIcc (0:ℝ) 1 zero_le_one) = μ.map F := by
    rw [← Measure.map_map hg continuous_projIcc.measurable, hu, hmap]
  calc U.map h = (U.map (g ∘ Set.projIcc (0:ℝ) 1 zero_le_one)).map (fun t : ℝ => max (-|B|) (min t |B|)) :=
        (Measure.map_map hc (hg.comp continuous_projIcc.measurable)).symm
    _ = (μ.map F).map id := by rw [s1]; exact Measure.map_congr hclamp
    _ = μ.map F := Measure.map_id

/-- the empirical law of a sample is the law of a step variable on `[0,1)` -/
lemma exists_Y {α : Type*} [MeasurableSpace α] (F : α → ℝ) (N : ℕ) [NeZero N] (x : Fin N → α) :
    ∃ Y, Bdd Y ∧ U.map Y = (N:ENNReal)⁻¹ • ∑ i, Measure.dirac (F (x i)) := by
  refine ⟨fun u => F (x (cell N u)), bdd_cell N fun i => F (x i), ?_⟩
  have hm : Measurable fun i : Fin N => F (x i) := measurable_of_countable _
  have e : U.map (cell N) = (N:ENNReal)⁻¹ • ∑ i : Fin N, Measure.dirac i := by
    refine Measure.ext_of_singleton fun i => ?_
    have hN : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
    rw [map_cell, one_div, ENNReal.ofReal_inv_of_pos hN, ENNReal.ofReal_natCast]
    simp [Measure.dirac_apply, Set.indicator_apply]
  have h1 : U.map (fun u => F (x (cell N u))) = (U.map (cell N)).map (fun i => F (x i)) :=
    (Measure.map_map hm (measurable_cell N)).symm
  rw [h1, e]
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply hm hS]
  simp only [Measure.coe_smul, Pi.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply' _ hS, Measure.dirac_apply' _ (hm hS)]
  rfl

/-! ### Non-vacuity: the expectation is a `q`-regular risk measure -/

omit hρ [NeZero n] in
lemma integrable_bdd {X : ℝ → ℝ} (h : Bdd X) : Integrable X U := by
  obtain ⟨hm, B, hB⟩ := h
  exact Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ hB)

omit hρ [NeZero n] in
lemma expectation_regular (q : ℝ) (hq : 1 < q) : IsRiskMeasure (fun X => ∫ u, X u ∂U) ∧ Regular (fun X => ∫ u, X u ∂U) q := by
  refine ⟨⟨fun X Y hX hY h => integral_mono (integrable_bdd hX) (integrable_bdd hY) h,
    fun X c hX => ?_, fun X Y t hX hY _ _ => ?_, fun X Y hX hY h => ?_⟩, ?_⟩
  · rw [integral_add (integrable_bdd hX) (integrable_const c)]; simp
  · rw [integral_add ((integrable_bdd hX).const_mul t) ((integrable_bdd hY).const_mul (1-t)),
      integral_const_mul, integral_const_mul]
  · have a := integral_map (μ := U) hX.1.aemeasurable (f := fun t : ℝ => t) measurable_id.aestronglyMeasurable
    have b := integral_map (μ := U) hY.1.aemeasurable (f := fun t : ℝ => t) measurable_id.aestronglyMeasurable
    rw [← a, ← b, h]
  · have hr : 1/q < 1 := by rw [div_lt_one (by linarith)]; exact hq
    have pint : Integrable (pareto q) U := by
      have h1 : IntervalIntegrable (fun t : ℝ => t ^ (-(1/q))) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have h2 := (h1.comp_sub_left 1).symm
      simp only [sub_zero, sub_self] at h2
      rw [intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one] at h2
      refine h2.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
      rw [pareto, abs_of_pos (by linarith [hu.2])]
    refine ⟨∫ u, pareto q u ∂U, fun N => integral_mono ?_ pint fun u => min_le_left _ _⟩
    exact integrable_bdd ⟨(Measurable.pow_const (measurable_const.sub measurable_id).norm _).min
      measurable_const, N, fun u => by
        show |min (pareto q u) N| ≤ N
        unfold pareto
        rw [abs_of_nonneg (le_min (rpow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _))]
        exact min_le_right _ _⟩

/-! ### The matching lower bound: the exponent `min (1/q) (1/2)` is attained -/

section Lower

omit hρ n [NeZero n]

/-- average value at risk of the upper tail of mass `t` (Rockafellar--Uryasev formula) -/
noncomputable def avar (t : ℝ) (X : ℝ → ℝ) : ℝ := ⨅ m : ℝ, m + t⁻¹ * ∫ u, max (X u - m) 0 ∂U

/-- the risk measure of Proposition 2.5 of Bartl--Tangpi, written with `t = 1/x` -/
noncomputable def rhoBT (q : ℝ) (X : ℝ → ℝ) : ℝ :=
  ⨆ t : Set.Ioc (0:ℝ) 1, (1 - (t:ℝ) ^ (1/q)) * (∫ u, X u ∂U) + (t:ℝ) ^ (1/q) * avar t X

lemma bdd_pos {X : ℝ → ℝ} (h : Bdd X) (m : ℝ) : Integrable (fun u => max (X u - m) 0) U := by
  obtain ⟨hm, B, hB⟩ := h
  refine integrable_bdd ⟨(hm.sub_const m).max measurable_const, B + |m|, fun u => ?_⟩
  rw [abs_of_nonneg (le_max_right _ _)]
  have h1 := abs_le.1 (hB u)
  exact max_le (by linarith [neg_le_abs m]) (by linarith [abs_nonneg m, abs_nonneg (X u), hB u])

lemma mean_le_term {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {X : ℝ → ℝ} (hX : Bdd X) (m : ℝ) :
    ∫ u, X u ∂U ≤ m + t⁻¹ * ∫ u, max (X u - m) 0 ∂U := by
  have h1 : ∫ u, (X u - m) ∂U ≤ ∫ u, max (X u - m) 0 ∂U :=
    integral_mono ((integrable_bdd hX).sub (integrable_const m)) (bdd_pos hX m) fun u => le_max_left _ _
  rw [integral_sub (integrable_bdd hX) (integrable_const m)] at h1
  have h0 : 0 ≤ ∫ u, max (X u - m) 0 ∂U := integral_nonneg fun u => le_max_right _ _
  have h2 : ∫ u, max (X u - m) 0 ∂U ≤ t⁻¹ * ∫ u, max (X u - m) 0 ∂U :=
    le_mul_of_one_le_left h0 ((one_le_inv₀ ht0).2 ht1)
  simp at h1; linarith

lemma avar_bddBelow {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {X : ℝ → ℝ} (hX : Bdd X) :
    BddBelow (Set.range fun m : ℝ => m + t⁻¹ * ∫ u, max (X u - m) 0 ∂U) :=
  ⟨∫ u, X u ∂U, by rintro _ ⟨m, rfl⟩; exact mean_le_term ht0 ht1 hX m⟩

lemma avar_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {X : ℝ → ℝ} (hX : Bdd X) (m : ℝ) :
    avar t X ≤ m + t⁻¹ * ∫ u, max (X u - m) 0 ∂U := ciInf_le (avar_bddBelow ht0 ht1 hX) m

/-- the terms of `rhoBT` are bounded above by any bound of the variable -/
lemma term_le {q t B : ℝ} (hq : 0 < q) (ht0 : 0 < t) (ht1 : t ≤ 1) {X : ℝ → ℝ} (hX : Bdd X)
    (hB : ∀ u, X u ≤ B) : (1 - t ^ (1/q)) * (∫ u, X u ∂U) + t ^ (1/q) * avar t X ≤ B := by
  have a0 : 0 ≤ t ^ (1/q) := rpow_nonneg ht0.le _
  have a1 : t ^ (1/q) ≤ 1 := rpow_le_one ht0.le ht1 (by positivity)
  have h1 : ∫ u, X u ∂U ≤ B := by
    have := integral_mono (integrable_bdd hX) (integrable_const B) hB
    simpa using this
  have h2 : avar t X ≤ B := by
    refine (avar_le ht0 ht1 hX B).trans ?_
    have : (fun u => max (X u - B) 0) = fun _ => (0:ℝ) := by
      funext u; exact max_eq_right (by linarith [hB u])
    simp [this]
  nlinarith

lemma rhoBT_bddAbove {q : ℝ} (hq : 0 < q) {X : ℝ → ℝ} (hX : Bdd X) :
    BddAbove (Set.range fun t : Set.Ioc (0:ℝ) 1 =>
      (1 - (t:ℝ) ^ (1/q)) * (∫ u, X u ∂U) + (t:ℝ) ^ (1/q) * avar t X) := by
  obtain ⟨_, B, hB⟩ := id hX
  exact ⟨B, by rintro _ ⟨t, rfl⟩; exact term_le hq t.2.1 t.2.2 hX fun u => (abs_le.1 (hB u)).2⟩

instance : Nonempty (Set.Ioc (0:ℝ) 1) := ⟨⟨1, by simp⟩⟩

lemma le_rhoBT {q t : ℝ} (hq : 0 < q) (ht0 : 0 < t) (ht1 : t ≤ 1) {X : ℝ → ℝ} (hX : Bdd X) :
    (1 - t ^ (1/q)) * (∫ u, X u ∂U) + t ^ (1/q) * avar t X ≤ rhoBT q X :=
  le_ciSup (rhoBT_bddAbove hq hX) (⟨t, ht0, ht1⟩ : Set.Ioc (0:ℝ) 1)

lemma bdd_add {X : ℝ → ℝ} (hX : Bdd X) (c : ℝ) : Bdd (fun u => X u + c) := by
  obtain ⟨hm, B, hB⟩ := hX
  exact ⟨hm.add_const c, B + |c|, fun u => (abs_add_le _ _).trans (add_le_add (hB u) le_rfl)⟩

lemma bdd_comb {X Y : ℝ → ℝ} (hX : Bdd X) (hY : Bdd Y) (a b : ℝ) : Bdd (fun u => a * X u + b * Y u) := by
  obtain ⟨hm, B, hB⟩ := hX
  obtain ⟨hm', B', hB'⟩ := hY
  refine ⟨(hm.const_mul a).add (hm'.const_mul b), |a| * B + |b| * B', fun u => ?_⟩
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hB u) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hB' u) (abs_nonneg _))

theorem rhoBT_isRiskMeasure (q : ℝ) (hq : 0 < q) : IsRiskMeasure (rhoBT q) := by
  refine ⟨fun X Y hX hY h => ?_, fun X c hX => ?_, fun X Y s hX hY hs0 hs1 => ?_, fun X Y hX hY h => ?_⟩
  · refine ciSup_le fun t => le_trans ?_ (le_rhoBT hq t.2.1 t.2.2 hY)
    have a0 : 0 ≤ (t:ℝ) ^ (1/q) := rpow_nonneg t.2.1.le _
    have a1 : (t:ℝ) ^ (1/q) ≤ 1 := rpow_le_one t.2.1.le t.2.2 (by positivity)
    have h1 := integral_mono (integrable_bdd hX) (integrable_bdd hY) h
    have h2 : avar t X ≤ avar t Y := by
      refine le_ciInf fun m => (avar_le t.2.1 t.2.2 hX m).trans ?_
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 t.2.1.le))
      exact integral_mono (bdd_pos hX m) (bdd_pos hY m) fun u =>
        max_le_max (sub_le_sub_right (h u) m) le_rfl
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith)) (mul_le_mul_of_nonneg_left h2 a0)
  · have hI : ∫ u, (X u + c) ∂U = (∫ u, X u ∂U) + c := by
      rw [integral_add (integrable_bdd hX) (integrable_const c)]; simp
    have hA : ∀ t : Set.Ioc (0:ℝ) 1, avar t (fun u => X u + c) = avar t X + c := by
      intro t
      unfold avar
      rw [← (Equiv.addRight c).iInf_comp, ciInf_add (avar_bddBelow t.2.1 t.2.2 hX)]
      refine iInf_congr fun m => ?_
      simp only [Equiv.coe_addRight, add_sub_add_right_eq_sub]
      ring
    unfold rhoBT
    rw [ciSup_add (rhoBT_bddAbove hq hX)]
    refine iSup_congr fun t => ?_
    rw [hI, hA]; ring
  · have hs1' : 0 ≤ 1 - s := by linarith
    refine ciSup_le fun t => ?_
    have hZ := bdd_comb hX hY s (1 - s)
    have a0 : 0 ≤ (t:ℝ) ^ (1/q) := rpow_nonneg t.2.1.le _
    have hI : ∫ u, (s * X u + (1 - s) * Y u) ∂U = s * (∫ u, X u ∂U) + (1 - s) * ∫ u, Y u ∂U := by
      rw [integral_add ((integrable_bdd hX).const_mul s) ((integrable_bdd hY).const_mul (1-s)),
        integral_const_mul, integral_const_mul]
    have key : ∀ m k : ℝ, avar t (fun u => s * X u + (1 - s) * Y u) ≤
        s * (m + (t:ℝ)⁻¹ * ∫ u, max (X u - m) 0 ∂U) +
          (1 - s) * (k + (t:ℝ)⁻¹ * ∫ u, max (Y u - k) 0 ∂U) := by
      intro m k
      refine (avar_le t.2.1 t.2.2 hZ (s * m + (1 - s) * k)).trans ?_
      have h1 : ∫ u, max (s * X u + (1 - s) * Y u - (s * m + (1 - s) * k)) 0 ∂U ≤
          s * (∫ u, max (X u - m) 0 ∂U) + (1 - s) * ∫ u, max (Y u - k) 0 ∂U := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add ((bdd_pos hX m).const_mul s) ((bdd_pos hY k).const_mul (1-s))]
        refine integral_mono (bdd_pos hZ _)
          (((bdd_pos hX m).const_mul s).add ((bdd_pos hY k).const_mul (1-s))) fun u => ?_
        refine max_le ?_ (add_nonneg (mul_nonneg hs0 (le_max_right _ _))
          (mul_nonneg hs1' (le_max_right _ _)))
        have e1 := mul_le_mul_of_nonneg_left (le_max_left (X u - m) 0) hs0
        have e2 := mul_le_mul_of_nonneg_left (le_max_left (Y u - k) 0) hs1'
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 t.2.1.le)
      linarith
    have hav : avar t (fun u => s * X u + (1 - s) * Y u) ≤ s * avar t X + (1 - s) * avar t Y := by
      unfold avar at key ⊢
      rw [Real.mul_iInf_of_nonneg hs0, Real.mul_iInf_of_nonneg hs1']
      exact le_ciInf_add_ciInf key
    have e1 := mul_le_mul_of_nonneg_left (le_rhoBT hq t.2.1 t.2.2 hX) hs0
    have e2 := mul_le_mul_of_nonneg_left (le_rhoBT hq t.2.1 t.2.2 hY) hs1'
    have e3 := mul_le_mul_of_nonneg_left hav a0
    rw [hI]
    linarith
  · have im : ∀ (g : ℝ → ℝ), Measurable g → ∫ u, g (X u) ∂U = ∫ u, g (Y u) ∂U := by
      intro g hg
      rw [← integral_map (μ := U) hX.1.aemeasurable hg.aestronglyMeasurable,
        ← integral_map (μ := U) hY.1.aemeasurable hg.aestronglyMeasurable, h]
    have hI : ∫ u, X u ∂U = ∫ u, Y u ∂U := im id measurable_id
    have hA : ∀ t : ℝ, avar t X = avar t Y := fun t => by
      unfold avar
      refine iInf_congr fun m => ?_
      rw [im (fun s => max (s - m) 0) ((measurable_id.sub_const m).max measurable_const)]
    unfold rhoBT
    simp only [hI, hA]

lemma pareto_integrableOn (q : ℝ) (hq : 1 < q) : Integrable (pareto q) U ∧
    ∀ t : ℝ, 0 < t → t ≤ 1 → ∫ u, (Set.Ici (1 - t)).indicator (pareto q) u ∂U = t ^ (1 - 1/q) / (1 - 1/q) := by
  have hr : 1/q < 1 := by rw [div_lt_one (by linarith)]; exact hq
  have pint : Integrable (pareto q) U := by
    have h1 : IntervalIntegrable (fun t : ℝ => t ^ (-(1/q))) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h2 := (h1.comp_sub_left 1).symm
    simp only [sub_zero, sub_self] at h2
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one] at h2
    refine h2.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
    rw [pareto, abs_of_pos (by linarith [hu.2])]
  refine ⟨pint, fun t ht0 ht1 => ?_⟩
  have hset : Set.Ici (1 - t) ∩ Set.Ico (0:ℝ) 1 = Set.Ico (1 - t) 1 := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ico]
    constructor
    · rintro ⟨a, _, c⟩; exact ⟨a, c⟩
    · rintro ⟨a, c⟩; exact ⟨a, by linarith, c⟩
  rw [integral_indicator measurableSet_Ici, U, Measure.restrict_restrict measurableSet_Ici, hset,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have e : ∫ u in (1-t)..1, pareto q u = ∫ u in (1-t)..1, (fun s => s ^ (-(1/q))) (1 - u) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by linarith)] at hu
    simp only [pareto, abs_of_nonneg (by linarith [hu.2] : (0:ℝ) ≤ 1 - u)]
  rw [e, intervalIntegral.integral_comp_sub_left (fun s => s ^ (-(1/q))), sub_self, sub_sub_cancel,
    integral_rpow (Or.inl (by linarith))]
  have e1 : -(1/q) + 1 = 1 - 1/q := by ring
  rw [e1, zero_rpow (by linarith), sub_zero]

theorem rhoBT_regular (q : ℝ) (hq : 1 < q) : Regular (rhoBT q) q := by
  have hq0 : 0 < q := by linarith
  have hr : 1/q < 1 := by rw [div_lt_one hq0]; exact hq
  obtain ⟨pint, ptail⟩ := pareto_integrableOn q hq
  set I := ∫ u, pareto q u ∂U with hI
  have I0 : 0 ≤ I := integral_nonneg fun u => rpow_nonneg (abs_nonneg _) _
  refine ⟨I + 1 + 1 / (1 - 1/q), fun N => ciSup_le fun ⟨t, ht0, ht1⟩ => ?_⟩
  show (1 - t ^ (1/q)) * (∫ u, min (pareto q u) N ∂U) + t ^ (1/q) * avar t (fun u => min (pareto q u) N) ≤ _
  have hX : Bdd (fun u => min (pareto q u) N) :=
    ⟨(Measurable.pow_const (measurable_const.sub measurable_id).norm _).min measurable_const, N,
      fun u => by
        show |min (pareto q u) N| ≤ N
        unfold pareto
        rw [abs_of_nonneg (le_min (rpow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _))]
        exact min_le_right _ _⟩
  have a0 : 0 ≤ t ^ (1/q) := rpow_nonneg ht0.le _
  have a1 : t ^ (1/q) ≤ 1 := rpow_le_one ht0.le ht1 (by positivity)
  have h1 : ∫ u, min (pareto q u) N ∂U ≤ I :=
    integral_mono (integrable_bdd hX) pint fun u => min_le_left _ _
  have h1' : 0 ≤ ∫ u, min (pareto q u) N ∂U :=
    integral_nonneg fun u => le_min (rpow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)
  set m := t ^ (-(1/q)) with hm
  have m0 : 0 ≤ m := rpow_nonneg ht0.le _
  have h2 : ∫ u, max (min (pareto q u) N - m) 0 ∂U ≤ t ^ (1 - 1/q) / (1 - 1/q) := by
    rw [← ptail t ht0 ht1]
    refine integral_mono_ae (bdd_pos hX m) (pint.indicator measurableSet_Ici) ?_
    filter_upwards [show ∀ᵐ u ∂U, u ∈ Set.Ico (0:ℝ) 1 from ae_restrict_mem measurableSet_Ico] with u hu
    have p0 : 0 ≤ pareto q u := rpow_nonneg (abs_nonneg _) _
    by_cases h : 1 - t ≤ u
    · rw [Set.indicator_of_mem (show u ∈ Set.Ici (1-t) from h)]
      exact max_le (by linarith [min_le_left (pareto q u) (N:ℝ)]) p0
    · rw [Set.indicator_of_notMem (show u ∉ Set.Ici (1-t) from h)]
      refine max_le ?_ le_rfl
      have : pareto q u ≤ m := by
        unfold pareto
        rw [hm, abs_of_pos (by linarith [hu.2])]
        exact rpow_le_rpow_of_nonpos ht0 (by linarith [not_le.1 h])
          (neg_nonpos.2 (by positivity))
      linarith [min_le_left (pareto q u) (N:ℝ)]
  have h3 := (avar_le ht0 ht1 hX m).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 ht0.le)))
  have h4 : t ^ (1/q) * (m + t⁻¹ * (t ^ (1 - 1/q) / (1 - 1/q))) = 1 + 1 / (1 - 1/q) := by
    have e1 : t ^ (1/q) * m = 1 := by
      rw [hm, ← rpow_add ht0, add_neg_cancel, rpow_zero]
    have e2 : t ^ (1/q) * (t⁻¹ * t ^ (1 - 1/q)) = 1 := by
      rw [← rpow_neg_one t, ← rpow_add ht0, ← rpow_add ht0,
        show 1/q + (-1 + (1 - 1/q)) = 0 by ring, rpow_zero]
    have : t ^ (1/q) * (m + t⁻¹ * (t ^ (1 - 1/q) / (1 - 1/q)))
        = t ^ (1/q) * m + t ^ (1/q) * (t⁻¹ * t ^ (1 - 1/q)) / (1 - 1/q) := by ring
    rw [this, e1, e2]
  have h5 := mul_le_mul_of_nonneg_left h3 a0
  rw [h4] at h5
  have h6 : (1 - t ^ (1/q)) * (∫ u, min (pareto q u) N ∂U) ≤ I :=
    (mul_le_of_le_one_left h1' (by linarith)).trans h1
  linarith

/-- the two-point data: `F true = 1`, `F false = 0` -/
def bit (b : Bool) : ℝ := if b then 1 else 0

/-- the two-point law with mass `p` at `true` -/
noncomputable def bern (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

lemma bern_prob {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProbabilityMeasure (bern p) := by
  refine ⟨?_⟩
  simp only [bern, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]; simp

lemma bern_true {p : ℝ} : bern p {true} = ENNReal.ofReal p := by simp [bern]

lemma bern_false {p : ℝ} : bern p {false} = ENNReal.ofReal (1 - p) := by simp [bern]

lemma integral_bern_pi {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (N : ℕ) (g : (Fin N → Bool) → ℝ) :
    ∫ x, g x ∂(Measure.pi fun _ : Fin N => bern p) = ∑ x, (∏ i, if x i then p else 1 - p) * g x := by
  haveI := bern_prob h0 h1
  rw [integral_fintype Integrable.of_finite]
  refine sum_congr rfl fun x _ => ?_
  rw [smul_eq_mul, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  cases x i
  · rw [bern_false, ENNReal.toReal_ofReal (by linarith)]; simp
  · rw [bern_true, ENNReal.toReal_ofReal h0]; simp

/-- the first case: `q`-regular tail, `N^(-1/q)` from the sample that misses the rare point -/
lemma lower_tail (q : ℝ) (hq : 1 < q) (N : ℕ) (hN : 2 ≤ N) (X : ℝ → ℝ) (Y : (Fin N → Bool) → ℝ → ℝ)
    (hX : Bdd X) (hY : ∀ x, Bdd (Y x)) (lX : U.map X = (bern (1/N)).map bit)
    (lY : ∀ x, U.map (Y x) = (N:ENNReal)⁻¹ • ∑ i, Measure.dirac (bit (x i))) :
    1/6 * (N:ℝ) ^ (-(1/q)) ≤
      ∫ x, |rhoBT q X - rhoBT q (Y x)| ∂(Measure.pi fun _ : Fin N => bern (1/N)) := by
  have hq0 : 0 < q := by linarith
  have hNR : (2:ℝ) ≤ N := by exact_mod_cast hN
  set p : ℝ := 1/N with hp
  have p0 : 0 < p := by positivity
  have p2 : p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hNR
  have p1 : p ≤ 1 := by linarith
  have hρ := rhoBT_isRiskMeasure q hq0
  -- the value of the true law is at least `p^(1/q)`
  have hbit : Measurable bit := measurable_of_countable _
  have mX : ∀ g : ℝ → ℝ, Measurable g → ∫ u, g (X u) ∂U = p * g 1 + (1 - p) * g 0 := by
    intro g hg
    haveI := bern_prob p0.le p1
    rw [← integral_map (μ := U) hX.1.aemeasurable hg.aestronglyMeasurable, lX,
      integral_map hbit.aemeasurable hg.aestronglyMeasurable, integral_fintype Integrable.of_finite,
      Fintype.sum_bool, measureReal_def, measureReal_def, bern_true, bern_false,
      ENNReal.toReal_ofReal p0.le, ENNReal.toReal_ofReal (by linarith)]
    simp [bit]
  have hmean : ∫ u, X u ∂U = p := by
    have := mX id measurable_id
    simpa using this
  have hav : 1 ≤ avar p X := by
    refine le_ciInf fun m => ?_
    have := mX (fun s => max (s - m) 0) ((measurable_id.sub_const m).max measurable_const)
    rw [this]
    have h1 : 1 - m ≤ p⁻¹ * (p * max (1 - m) 0 + (1 - p) * max (0 - m) 0) := by
      rw [le_inv_mul_iff₀ p0]
      have e1 := mul_le_mul_of_nonneg_left (le_max_left (1 - m) 0) p0.le
      have e2 := mul_nonneg (sub_nonneg.2 p1) (le_max_right (0 - m) 0)
      linarith
    linarith
  have hρX : (N:ℝ) ^ (-(1/q)) ≤ rhoBT q X := by
    have e : (N:ℝ) ^ (-(1/q)) = p ^ (1/q) := by
      rw [hp, one_div (N:ℝ), inv_rpow (by positivity), rpow_neg (by positivity)]
    have a0 : 0 ≤ p ^ (1/q) := rpow_nonneg p0.le _
    have a1 : p ^ (1/q) ≤ 1 := rpow_le_one p0.le p1 (by positivity)
    refine le_trans ?_ (le_rhoBT hq0 p0 p1 hX)
    rw [hmean, e]
    nlinarith [mul_le_mul_of_nonneg_left hav a0]
  -- the sample without the rare point has value `0`
  set x0 : Fin N → Bool := fun _ => false with hx0
  have hb0 : Bdd (fun _ : ℝ => (0:ℝ)) := ⟨measurable_const, 0, fun _ => by simp⟩
  have hρ0 : rhoBT q (fun _ => 0) = 0 := by
    have hA : ∀ t : Set.Ioc (0:ℝ) 1, avar t (fun _ => (0:ℝ)) = 0 := by
      intro t
      refine le_antisymm ((avar_le t.2.1 t.2.2 hb0 0).trans (by simp)) ?_
      refine le_ciInf fun m => ?_
      have := mean_le_term t.2.1 t.2.2 hb0 m
      simpa using this
    simp [rhoBT, hA]
  have hY0 : rhoBT q (Y x0) = 0 := by
    refine (hρ.law _ _ (hY x0) hb0 ?_).trans hρ0
    have hNne : (N:ENNReal) ≠ 0 := by simp; omega
    rw [lY x0, Measure.map_const]
    simp only [hx0, sum_const, card_univ, Fintype.card_fin, measure_univ, one_smul]
    rw [← Nat.cast_smul_eq_nsmul ENNReal, smul_smul, ENNReal.inv_mul_cancel hNne (ENNReal.natCast_ne_top N), one_smul]
    simp [bit]
  -- its probability is at least `1/6`
  have hprob : 1/6 ≤ (1 - p) ^ N := by
    have hk : (0:ℝ) < (N:ℝ) - 1 := by linarith
    have h1 : Real.exp (-(1/((N:ℝ)-1))) ≤ 1 - p := by
      have h := add_one_le_exp (1/((N:ℝ)-1))
      rw [exp_neg]
      refine inv_le_of_inv_le₀ (by linarith) ?_
      have e : (1 - p)⁻¹ = 1/((N:ℝ)-1) + 1 := by
        have a : (N:ℝ) ≠ 0 := by positivity
        have b : (N:ℝ) - 1 ≠ 0 := hk.ne'
        rw [hp]; field_simp; ring
      rw [e]; exact h
    have h2 : Real.exp (-1) ≤ (1 - p) ^ (N - 1) := by
      have := pow_le_pow_left₀ (Real.exp_pos _).le h1 (N-1)
      rw [← Real.exp_nat_mul, Nat.cast_sub (by omega), Nat.cast_one] at this
      have e : ((N:ℝ) - 1) * -(1/((N:ℝ)-1)) = -1 := by
        have b : (N:ℝ) - 1 ≠ 0 := hk.ne'
        field_simp
      rwa [e] at this
    have h3 : (1:ℝ)/3 ≤ Real.exp (-1) := by
      rw [exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) Real.exp_one_lt_three.le
    have e : (1 - p) ^ N = (1 - p) ^ (N - 1) * (1 - p) := by
      rw [← pow_succ]; congr 1; omega
    rw [e]
    nlinarith
  rw [integral_bern_pi p0.le p1]
  refine le_trans ?_ (single_le_sum (fun x _ => mul_nonneg
    (prod_nonneg fun i _ => by split <;> linarith) (abs_nonneg _)) (mem_univ x0))
  have hw : (∏ i : Fin N, if x0 i then p else 1 - p) = (1 - p) ^ N := by simp [hx0]
  rw [hw, hY0, sub_zero]
  exact mul_le_mul hprob (hρX.trans (le_abs_self _)) (rpow_nonneg (Nat.cast_nonneg _) _)
    (pow_nonneg (by linarith) _)

/-- the sum of `N` signs -/
def walk {N : ℕ} (x : Fin N → Bool) : ℝ := ∑ i, if x i then (1:ℝ) else -1

lemma walk_cons {N : ℕ} (b : Bool) (x : Fin N → Bool) :
    walk (Fin.cons b x : Fin (N+1) → Bool) = (if b then (1:ℝ) else -1) + walk x := by
  unfold walk
  rw [Fin.sum_univ_succ]
  simp

lemma sum_cons {N : ℕ} (g : (Fin (N+1) → Bool) → ℝ) :
    ∑ x, g x = ∑ x : Fin N → Bool, (g (Fin.cons true x) + g (Fin.cons false x)) := by
  rw [← (Fin.consEquiv fun _ : Fin (N+1) => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    sum_add_distrib]
  rfl

lemma walk_moments (N : ℕ) : (∑ x : Fin N → Bool, walk x ^ 2 = N * 2 ^ N) ∧
    (∑ x : Fin N → Bool, walk x ^ 4 ≤ 3 * N ^ 2 * 2 ^ N) := by
  induction N with
  | zero => simp [walk]
  | succ N ih =>
    obtain ⟨h2, h4⟩ := ih
    have c : ∑ _x : Fin N → Bool, (1:ℝ) = 2 ^ N := by simp
    have e2 : ∑ x : Fin (N+1) → Bool, walk x ^ 2
        = 2 * ∑ x : Fin N → Bool, walk x ^ 2 + 2 * ∑ _x : Fin N → Bool, (1:ℝ) := by
      rw [sum_cons, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [walk_cons, walk_cons]; simp; ring
    have e4 : ∑ x : Fin (N+1) → Bool, walk x ^ 4
        = 2 * ∑ x : Fin N → Bool, walk x ^ 4 + 12 * ∑ x : Fin N → Bool, walk x ^ 2
          + 2 * ∑ _x : Fin N → Bool, (1:ℝ) := by
      rw [sum_cons, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [walk_cons, walk_cons]; simp; ring
    constructor
    · rw [e2, h2, c]; push_cast; ring
    · rw [e4, h2, c]
      have p : (0:ℝ) ≤ 2 ^ N := by positivity
      have n0 : (0:ℝ) ≤ N := Nat.cast_nonneg _
      push_cast
      rw [pow_succ (2:ℝ)]
      nlinarith [mul_nonneg n0 p]

/-- the second case: `N^(-1/2)` already for the expectation and a fair coin -/
lemma lower_coin (N : ℕ) (hN : 0 < N) :
    1/6 * (N:ℝ) ^ (-(1/2:ℝ)) ≤
      ∑ x : Fin N → Bool, (1/2:ℝ)^N * |1/2 - (∑ i, bit (x i)) / N| := by
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  set s := Real.sqrt N with hs
  have s0 : 0 < s := Real.sqrt_pos.2 hNR
  have s2 : s ^ 2 = N := Real.sq_sqrt hNR.le
  have e : (N:ℝ) ^ (-(1/2:ℝ)) = s⁻¹ := by
    rw [rpow_neg hNR.le, hs, Real.sqrt_eq_rpow]
  set b := 5/2 * s with hb
  have b0 : 0 < b := by positivity
  have pt : ∀ y : ℝ, 2/b * (y^2 - y^4/b^2) ≤ |y| := by
    intro y
    have key : ∀ z : ℝ, 0 ≤ z → 2 * (z^2 - z^4) ≤ z := by
      intro z hz
      have : 0 ≤ z * (1 - 2*z + 2*z^3) := by
        refine mul_nonneg hz ?_
        nlinarith [mul_nonneg hz (sq_nonneg (z - 3/5)), sq_nonneg (z - 1/2)]
      nlinarith
    have h := key (|y|/b) (div_nonneg (abs_nonneg _) b0.le)
    have e4 : |y|^4 = y^4 := by
      rw [show (4:ℕ) = 2*2 from rfl, pow_mul, pow_mul, sq_abs]
    rw [div_pow, div_pow, sq_abs, e4] at h
    have := mul_le_mul_of_nonneg_left h b0.le
    have l : b * (2 * (y^2/b^2 - y^4/b^4)) = 2/b * (y^2 - y^4/b^2) := by
      have := b0.ne'
      field_simp
    have r : b * (|y|/b) = |y| := by
      have := b0.ne'
      field_simp
    rwa [l, r] at this
  obtain ⟨h2, h4⟩ := walk_moments N
  have S : 2/b * ((N:ℝ) * 2^N - 3 * N^2 * 2^N / b^2) ≤ ∑ x : Fin N → Bool, |walk x| := by
    refine le_trans ?_ (sum_le_sum fun x _ => pt (walk x))
    rw [← mul_sum, sum_sub_distrib, ← sum_div, h2]
    refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (by positivity)
    exact div_le_div_of_nonneg_right h4 (sq_nonneg _)
  have val : 2/b * ((N:ℝ) * 2^N - 3 * N^2 * 2^N / b^2) = 52/125 * s * 2^N := by
    rw [← s2, hb]
    have := s0.ne'
    field_simp
    ring
  rw [val] at S
  have w : ∀ x : Fin N → Bool, |1/2 - (∑ i, bit (x i)) / N| = |walk x| / (2 * N) := by
    intro x
    have hw : walk x = 2 * (∑ i, bit (x i)) - N := by
      have : walk x = ∑ i, (2 * bit (x i) - 1) := by
        refine sum_congr rfl fun i _ => ?_
        unfold bit; split <;> norm_num
      rw [this, sum_sub_distrib, ← mul_sum]; simp
    have : 1/2 - (∑ i, bit (x i)) / N = -(walk x / (2 * N)) := by
      rw [hw]; have := hNR.ne'; field_simp; ring
    rw [this, abs_neg, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * N)]
  simp only [w]
  rw [← mul_sum, ← sum_div, e]
  have p : (0:ℝ) < 2^N := by positivity
  have h := div_le_div_of_nonneg_right S (show (0:ℝ) ≤ 2 * N by positivity)
  have h' := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ (1/2)^N by positivity)
  refine le_trans ?_ h'
  have : (1/2:ℝ)^N * (52/125 * s * 2^N / (2 * N)) = 26/125 * s⁻¹ := by
    rw [← s2, div_pow, one_pow]
    have := s0.ne'
    have := p.ne'
    field_simp
    ring
  rw [this]
  exact mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.2 s0.le)

/-- **Sharpness.** For every `q > 1` there are a `q`-regular law-invariant convex risk measure and `c > 0`
such that for every `N ≥ 2` some two-point law has expected plug-in error at least `c N^(-min(1/q,1/2))`. -/
theorem rate_sharp (q : ℝ) (hq : 1 < q) :
    ∃ ρ : (ℝ → ℝ) → ℝ, IsRiskMeasure ρ ∧ Regular ρ q ∧ ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N →
      ∃ μ : Measure Bool, IsProbabilityMeasure μ ∧
        ∀ (X : ℝ → ℝ) (Y : (Fin N → Bool) → ℝ → ℝ), Bdd X → (∀ x, Bdd (Y x)) → U.map X = μ.map bit →
          (∀ x, U.map (Y x) = (N:ENNReal)⁻¹ • ∑ i, Measure.dirac (bit (x i))) →
          c * (N:ℝ) ^ (-(min (1/q) (1/2))) ≤ ∫ x, |ρ X - ρ (Y x)| ∂(Measure.pi fun _ => μ) := by
  have hq0 : 0 < q := by linarith
  rcases lt_or_ge q 2 with h2 | h2
  · have hm : min (1/q) (1/2:ℝ) = 1/2 :=
      min_eq_right (one_div_lt_one_div_of_lt hq0 h2).le
    -- for `q < 2` the exponent is `1/2`, attained by the expectation
    refine ⟨fun X => ∫ u, X u ∂U, ?_⟩
    have ex := expectation_regular q hq
    refine ⟨ex.1, ex.2, 1/6, by norm_num, fun N hN => ?_⟩
    have hb := bern_prob (p := 1/2) (by norm_num) (by norm_num)
    refine ⟨bern (1/2), hb, fun X Y hX hY lX lY => ?_⟩
    have hN0 : 0 < N := by omega
    have hbit : Measurable bit := measurable_of_countable _
    have mX : ∫ u, X u ∂U = 1/2 := by
      have := integral_map (μ := U) hX.1.aemeasurable (f := fun t : ℝ => t) measurable_id.aestronglyMeasurable
      rw [← this, lX, integral_map (f := fun t : ℝ => t) hbit.aemeasurable
          measurable_id.aestronglyMeasurable, integral_fintype Integrable.of_finite,
        Fintype.sum_bool, measureReal_def, measureReal_def, bern_true, bern_false,
        ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
      simp [bit]
    have mY : ∀ x, ∫ u, Y x u ∂U = (∑ i, bit (x i)) / N := by
      intro x
      have := integral_map (μ := U) (hY x).1.aemeasurable (f := fun t : ℝ => t) measurable_id.aestronglyMeasurable
      rw [← this, lY x, integral_smul_measure,
        integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
      simp [ENNReal.toReal_inv, div_eq_inv_mul]
    rw [hm, integral_bern_pi (by norm_num) (by norm_num)]
    refine (lower_coin N hN0).trans_eq (sum_congr rfl fun x _ => ?_)
    have : (∏ i : Fin N, if x i then (1/2:ℝ) else 1 - 1/2) = (1/2)^N := by
      rw [prod_congr rfl (fun i _ => show (if x i then (1/2:ℝ) else 1 - 1/2) = 1/2 by split <;> norm_num), prod_const, card_univ, Fintype.card_fin]
    simp only [this, mX, mY]
  · have hm : min (1/q) (1/2:ℝ) = 1/q :=
      min_eq_left (one_div_le_one_div_of_le (by norm_num) h2)
    refine ⟨rhoBT q, rhoBT_isRiskMeasure q hq0, rhoBT_regular q hq, 1/6, by norm_num, fun N hN => ?_⟩
    have hNR : (2:ℝ) ≤ N := by exact_mod_cast hN
    have hb := bern_prob (p := 1/N) (by positivity) (by rw [div_le_one (by linarith)]; linarith)
    refine ⟨bern (1/N), hb, fun X Y hX hY lX lY => ?_⟩
    rw [hm]
    exact lower_tail q hq N hN X Y hX hY lX lY

end Lower

end RiskRate

#print axioms RiskRate.plugin_rate
#print axioms RiskRate.not_half_rate
#print axioms RiskRate.exists_X
#print axioms RiskRate.exists_Y
#print axioms RiskRate.rate_sharp
#print axioms RiskRate.rhoBT_isRiskMeasure
#print axioms RiskRate.rhoBT_regular
