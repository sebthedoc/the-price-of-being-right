/-
Chiappori, P. A. and Ekeland, I. (1999), "Aggregation and market demand: an exterior
differential calculus viewpoint", Econometrica 67(6), 1435-1457, Theorem 3.1.

The printed theorem lets the individual bundles at the base price be any vectors that
add up to aggregate demand. It fails when they are not linearly independent.
-/
import Mathlib

open Finset Matrix Topology

namespace ChiapporiEkelandAggregation

variable {n : ℕ}

/-- The conclusion of Theorem 3.1 at `(pbar, xbar)`, with the analyticity of the utilities,
demands and multipliers left out and multipliers not mentioned (so it is weaker than what
is printed): strictly concave utilities `U i` on convex neighbourhoods `C i` of `xbar i`,
and demands `x i` near `pbar` that satisfy the budget equation, maximise utility on the
budget set, add up to `X`, and pass through `xbar` at `pbar`. -/
def Decomposes (X : (Fin n → ℝ) → Fin n → ℝ) (pbar : Fin n → ℝ)
    (xbar : Fin n → Fin n → ℝ) : Prop :=
  ∃ (C : Fin n → Set (Fin n → ℝ)) (U : Fin n → (Fin n → ℝ) → ℝ)
    (x : Fin n → (Fin n → ℝ) → Fin n → ℝ) (W : Set (Fin n → ℝ)),
    W ∈ 𝓝 pbar ∧
    (∀ i, C i ∈ 𝓝 (xbar i) ∧ Convex ℝ (C i) ∧ StrictConcaveOn ℝ (C i) (U i)) ∧
    (∀ p ∈ W, (∀ i, p ⬝ᵥ x i p = 1 ∧ x i p ∈ C i ∧
        IsMaxOn (U i) {y | y ∈ C i ∧ p ⬝ᵥ y ≤ 1} (x i p)) ∧
      ∑ i, x i p = X p) ∧
    (∀ i, x i pbar = xbar i)

/-- Weak axiom of revealed preference, summed over consumers. -/
theorem aggregate_warp {X : (Fin n → ℝ) → Fin n → ℝ} {pbar : Fin n → ℝ}
    {xbar : Fin n → Fin n → ℝ} (h : Decomposes X pbar xbar) :
    ∀ᶠ p in 𝓝 pbar, (∀ i, p ⬝ᵥ xbar i = 1) → (p - pbar) ⬝ᵥ (X p - X pbar) ≤ 0 := by
  obtain ⟨C, U, x, W, hW, hC, hx, hbar⟩ := h
  have hpbarW : pbar ∈ W := mem_of_mem_nhds hW
  filter_upwards [hW] with p hp haff
  have hxbarC : ∀ i, xbar i ∈ C i := fun i => mem_of_mem_nhds (hC i).1
  have key : ∀ i, (p - pbar) ⬝ᵥ (x i p - xbar i) ≤ 0 := by
    intro i
    obtain ⟨hbud, hmem, hmax⟩ := (hx p hp).1 i
    obtain ⟨hbud0, _, hmax0⟩ := (hx pbar hpbarW).1 i
    rw [hbar i] at hbud0 hmax0
    have expand : (p - pbar) ⬝ᵥ (x i p - xbar i) = 1 - pbar ⬝ᵥ x i p := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hbud, haff i, hbud0]; ring
    rw [expand]
    by_contra hcon
    have hle : pbar ⬝ᵥ x i p ≤ 1 := by linarith
    have h1 : U i (xbar i) ≤ U i (x i p) := hmax ⟨hxbarC i, (haff i).le⟩
    have h2 : U i (x i p) ≤ U i (xbar i) := hmax0 ⟨hmem, hle⟩
    have heq : x i p = xbar i := by
      have hstrict : StrictConcaveOn ℝ {y | y ∈ C i ∧ pbar ⬝ᵥ y ≤ 1} (U i) := by
        refine (hC i).2.2.subset (fun y hy => hy.1) ?_
        exact (hC i).2.1.inter
          (convex_halfSpace_le (f := fun y => pbar ⬝ᵥ y)
            ⟨fun a b => dotProduct_add pbar a b, fun c a => dotProduct_smul c pbar a⟩ 1)
      have hmaxp : IsMaxOn (U i) {y | y ∈ C i ∧ pbar ⬝ᵥ y ≤ 1} (x i p) :=
        fun y hy => le_trans (hmax0 hy) h1
      exact hstrict.eq_of_isMaxOn hmaxp hmax0 ⟨hmem, hle⟩ ⟨hxbarC i, hbud0.le⟩
    rw [heq, hbud0] at hcon
    linarith
  have hsum : (p - pbar) ⬝ᵥ (X p - X pbar) = ∑ i, (p - pbar) ⬝ᵥ (x i p - xbar i) := by
    rw [← (hx p hp).2, ← (hx pbar hpbarW).2, ← Finset.sum_sub_distrib, dotProduct_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hbar i]
  rw [hsum]
  exact Finset.sum_nonpos fun i _ => key i

/-! ## The counterexample: every bundle equals `(1/n, ..., 1/n)` -/

/-- The equal bundle. -/
noncomputable def x0 (n : ℕ) : Fin n → ℝ := fun _ => (n : ℝ)⁻¹

/-- Aggregate demand. -/
noncomputable def Xc (n : ℕ) (p : Fin n → ℝ) : Fin n → ℝ := fun j =>
  1 / (p ⬝ᵥ x0 n) + (p j - 1) - (n : ℝ)⁻¹ * (p ⬝ᵥ (p - 1)) / (p ⬝ᵥ x0 n)

/-- The open positive orthant. -/
def Orthant (n : ℕ) : Set (Fin n → ℝ) := {p | ∀ i, 0 < p i}

lemma isOpen_orthant : IsOpen (Orthant n) := by
  have : Orthant n = ⋂ i, {p : Fin n → ℝ | 0 < p i} := by ext p; simp [Orthant]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

lemma dot_x0_pos (hn : 0 < n) {p : Fin n → ℝ} (hp : p ∈ Orthant n) : 0 < p ⬝ᵥ x0 n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Finset.sum_pos (fun i _ => mul_pos (hp i) (inv_pos.2 (by exact_mod_cast hn)))
    Finset.univ_nonempty

/-- Walras law: `p · X(p) = n`. -/
lemma walras (hn : 0 < n) {p : Fin n → ℝ} (hp : p ∈ Orthant n) : p ⬝ᵥ Xc n p = n := by
  have hs := (dot_x0_pos hn hp).ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set s := p ⬝ᵥ x0 n with hsdef
  set q := p ⬝ᵥ (p - 1) with hqdef
  have hsum : ∑ i, p i = n * s := by
    rw [hsdef]; simp only [dotProduct, x0, ← Finset.sum_mul]; field_simp
  have hq : ∑ i, p i * (p i - 1) = q := by
    rw [hqdef]; simp [dotProduct]
  have : p ⬝ᵥ Xc n p = (∑ i, p i) * (1 / s - (n : ℝ)⁻¹ * q / s)
      + ∑ i, p i * (p i - 1) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Xc, ← hsdef, ← hqdef]
    ring
  rw [this, hsum, hq]
  field_simp
  ring

lemma analytic_Xc (hn : 0 < n) : AnalyticOnNhd ℝ (Xc n) (Orthant n) := by
  intro p hp
  have hs := (dot_x0_pos hn hp).ne'
  have coord : ∀ i : Fin n, AnalyticAt ℝ (fun q : Fin n → ℝ => q i) p := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).analyticAt p
  have hS : AnalyticAt ℝ (fun q : Fin n → ℝ => q ⬝ᵥ x0 n) p := by
    unfold dotProduct
    exact Finset.analyticAt_fun_sum _ fun i _ => (coord i).mul analyticAt_const
  have hQ : AnalyticAt ℝ (fun q : Fin n → ℝ => q ⬝ᵥ (q - 1)) p := by
    unfold dotProduct
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      (coord i).mul ((coord i).sub analyticAt_const)
  refine AnalyticAt.pi fun j => ?_
  exact ((analyticAt_const.div hS hs).add ((coord j).sub analyticAt_const)).sub
    ((analyticAt_const.mul hQ).div hS hs)

lemma sum_bundles (hn : 0 < n) : ∑ _i : Fin n, x0 n = Xc n 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : (1 : Fin n → ℝ) ⬝ᵥ x0 n = 1 := by
    simp [dotProduct, x0, hn']
  funext j
  simp [Xc, h1, x0, hn']

/-- **Theorem 3.1 is false as printed**: for every `n ≥ 2` there are data satisfying all
its hypotheses (open set without the origin, analytic `X` with `p · X(p) = n`, bundles
adding up to `X(pbar)`) for which the asserted decomposition does not exist, whatever the
utilities and demands. The bundles here are strictly positive and on the budget line. -/
theorem theorem_3_1_false (n : ℕ) (hn : 2 ≤ n) :
    ∃ (O : Set (Fin n → ℝ)) (X : (Fin n → ℝ) → Fin n → ℝ) (pbar : Fin n → ℝ)
      (xbar : Fin n → Fin n → ℝ),
      IsOpen O ∧ (0 : Fin n → ℝ) ∉ O ∧ AnalyticOnNhd ℝ X O ∧ (∀ p ∈ O, p ⬝ᵥ X p = n) ∧
      pbar ∈ O ∧ ∑ i, xbar i = X pbar ∧ (∀ i j, 0 < xbar i j) ∧ (∀ i, pbar ⬝ᵥ xbar i = 1) ∧
      ¬ Decomposes X pbar xbar := by
  have hn0 : 0 < n := by omega
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  have h1 : (1 : Fin n → ℝ) ⬝ᵥ x0 n = 1 := by simp [dotProduct, x0, hn']
  refine ⟨Orthant n, Xc n, 1, fun _ => x0 n, isOpen_orthant, ?_, analytic_Xc hn0,
    fun p hp => walras hn0 hp, fun _ => one_pos, sum_bundles hn0,
    fun _ _ => inv_pos.2 (by exact_mod_cast hn0), fun _ => h1, ?_⟩
  · intro h; exact lt_irrefl _ (h ⟨0, hn0⟩)
  intro hdec
  set i0 : Fin n := ⟨0, by omega⟩ with hi0
  set i1 : Fin n := ⟨1, by omega⟩ with hi1
  have h01 : i0 ≠ i1 := by simp [hi0, hi1, Fin.ext_iff]
  set z : Fin n → ℝ := Pi.single i0 1 - Pi.single i1 1 with hz
  have hzx : z ⬝ᵥ x0 n = 0 := by simp [hz, sub_dotProduct, x0]
  have hzz : z ⬝ᵥ z = 2 := by
    simp [hz, sub_dotProduct, dotProduct_sub, h01, h01.symm]; norm_num
  have hz1 : z ⬝ᵥ (1 : Fin n → ℝ) = 0 := by simp [hz, sub_dotProduct]
  have hpath : Filter.Tendsto (fun t : ℝ => (1 : Fin n → ℝ) + t • z) (𝓝 0) (𝓝 1) := by
    have hc : Continuous (fun t : ℝ => (1 : Fin n → ℝ) + t • z) := by fun_prop
    simpa using hc.tendsto 0
  have hev := hpath.eventually
    ((aggregate_warp hdec).and (isOpen_orthant.mem_nhds (fun _ => one_pos)))
  obtain ⟨t, ⟨hw, hO⟩, ht⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioi 0)).exists
  set p := (1 : Fin n → ℝ) + t • z with hp
  have hps : p ⬝ᵥ x0 n = 1 := by
    rw [hp, add_dotProduct, smul_dotProduct, hzx, h1]; simp
  have hle := hw (fun _ => hps)
  have hd : p - 1 = t • z := by rw [hp]; abel
  have hX1 : Xc n 1 = 1 := by
    funext j; simp [Xc, h1]
  have hXp : Xc n p - Xc n 1 = t • z - ((n : ℝ)⁻¹ * (p ⬝ᵥ (p - 1))) • (1 : Fin n → ℝ) := by
    rw [hX1]; funext j
    have : p j - 1 = t * z j := by simpa using congrFun hd j
    simp only [Xc, hps, Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, div_one, this]
    ring
  rw [hd, hXp, hd] at hle
  have : t • z ⬝ᵥ (t • z - ((n : ℝ)⁻¹ * (p ⬝ᵥ t • z)) • (1 : Fin n → ℝ)) = t * t * 2 := by
    rw [dotProduct_sub, dotProduct_smul (((n : ℝ)⁻¹ * (p ⬝ᵥ t • z))), smul_dotProduct t z 1,
      hz1, smul_dotProduct, dotProduct_smul, hzz]
    simp [mul_assoc]
  rw [this] at hle
  have ht' : (0 : ℝ) < t := ht
  nlinarith [mul_pos ht' ht']

/-! ## Non-vacuity: `Decomposes` holds for suitable data (two Cobb-Douglas consumers) -/

/-- Cobb-Douglas utility with weight `a` on the first good. -/
noncomputable def cd (a : ℝ) (y : Fin 2 → ℝ) : ℝ := a * Real.log (y 0) + (1 - a) * Real.log (y 1)

/-- Its demand at income one. -/
noncomputable def cdDemand (a : ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ := ![a / p 0, (1 - a) / p 1]

lemma cd_strictConcave {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    StrictConcaveOn ℝ (Orthant 2) (cd a) := by
  have hconv : Convex ℝ (Orthant 2) := by
    intro y hy w hw s t hs ht hst i
    exact (convex_Ioi (0 : ℝ)) (hy i) (hw i) hs ht hst
  refine ⟨hconv, ?_⟩
  intro y hy w hw hne s t hs ht hst
  have hlog := strictConcaveOn_log_Ioi
  have weak : ∀ i : Fin 2, s * Real.log (y i) + t * Real.log (w i)
      ≤ Real.log (s * y i + t * w i) := fun i =>
    hlog.concaveOn.2 (hy i) (hw i) hs.le ht.le hst
  have strict : ∀ i : Fin 2, y i ≠ w i → s * Real.log (y i) + t * Real.log (w i)
      < Real.log (s * y i + t * w i) := fun i h => hlog.2 (hy i) (hw i) h hs ht hst
  have h1a : 0 < 1 - a := by linarith
  have : y 0 ≠ w 0 ∨ y 1 ≠ w 1 := by
    by_contra h
    push Not at h
    exact hne (funext fun i => by fin_cases i; exacts [h.1, h.2])
  simp only [cd, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  rcases this with h | h
  · nlinarith [mul_lt_mul_of_pos_left (strict 0 h) ha, mul_le_mul_of_nonneg_left (weak 1) h1a.le]
  · nlinarith [mul_le_mul_of_nonneg_left (weak 0) ha.le, mul_lt_mul_of_pos_left (strict 1 h) h1a]

lemma cdDemand_mem {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {p : Fin 2 → ℝ} (hp : p ∈ Orthant 2) :
    cdDemand a p ∈ Orthant 2 := by
  intro i; fin_cases i
  · exact div_pos ha (hp 0)
  · exact div_pos (by linarith) (hp 1)

lemma cdDemand_budget (a : ℝ) {p : Fin 2 → ℝ} (hp : p ∈ Orthant 2) : p ⬝ᵥ cdDemand a p = 1 := by
  have h0 := (hp 0).ne'; have h1 := (hp 1).ne'
  simp [dotProduct, cdDemand, Fin.sum_univ_two]; field_simp; ring

lemma cdDemand_max {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {p : Fin 2 → ℝ} (hp : p ∈ Orthant 2) :
    IsMaxOn (cd a) {y | y ∈ Orthant 2 ∧ p ⬝ᵥ y ≤ 1} (cdDemand a p) := by
  rintro y ⟨hy, hbud⟩
  have h1a : 0 < 1 - a := by linarith
  have hm := cdDemand_mem ha ha1 hp
  have key : ∀ i : Fin 2, Real.log (y i) - Real.log (cdDemand a p i)
      ≤ y i / cdDemand a p i - 1 := fun i => by
    rw [← Real.log_div (hy i).ne' (hm i).ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hy i) (hm i))
  have e0 : a * (y 0 / cdDemand a p 0) = p 0 * y 0 := by
    have := (hp 0).ne'; simp [cdDemand]; field_simp
  have e1 : (1 - a) * (y 1 / cdDemand a p 1) = p 1 * y 1 := by
    have := (hp 1).ne'; have := h1a.ne'; simp [cdDemand]; field_simp
  have hb : p 0 * y 0 + p 1 * y 1 ≤ 1 := by simpa [dotProduct, Fin.sum_univ_two] using hbud
  have k0 := mul_le_mul_of_nonneg_left (key 0) ha.le
  have k1 := mul_le_mul_of_nonneg_left (key 1) h1a.le
  show cd a y ≤ cd a (cdDemand a p)
  unfold cd
  nlinarith

/-- With linearly independent bundles the conclusion can hold, so `Decomposes` is not
contradictory: two Cobb-Douglas consumers with weights `1/3` and `2/3`. -/
example : Decomposes (fun p => ![1 / p 0, 1 / p 1]) (1 : Fin 2 → ℝ)
    ![![1/3, 2/3], ![2/3, 1/3]] := by
  have hw : ∀ i : Fin 2, (0 : ℝ) < ![1/3, 2/3] i ∧ (![1/3, 2/3] : Fin 2 → ℝ) i < 1 := by
    intro i; fin_cases i <;> norm_num
  have hbar : ∀ i : Fin 2, cdDemand (![1/3, 2/3] i) 1
      = (![![1/3, 2/3], ![2/3, 1/3]] : Fin 2 → Fin 2 → ℝ) i := by
    intro i; funext j; fin_cases i <;> fin_cases j <;> norm_num [cdDemand]
  have hone : (1 : Fin 2 → ℝ) ∈ Orthant 2 := fun _ => one_pos
  refine ⟨fun _ => Orthant 2, fun i => cd (![1/3, 2/3] i),
    fun i => cdDemand (![1/3, 2/3] i), Orthant 2, isOpen_orthant.mem_nhds hone, ?_, ?_, hbar⟩
  · intro i
    refine ⟨?_, (cd_strictConcave (hw i).1 (hw i).2).1, cd_strictConcave (hw i).1 (hw i).2⟩
    rw [← hbar i]
    exact isOpen_orthant.mem_nhds (cdDemand_mem (hw i).1 (hw i).2 hone)
  · intro p hp
    refine ⟨fun i => ⟨cdDemand_budget _ hp, cdDemand_mem (hw i).1 (hw i).2 hp,
      cdDemand_max (hw i).1 (hw i).2 hp⟩, ?_⟩
    funext j
    have := (hp 0).ne'; have := (hp 1).ne'
    fin_cases j <;> simp [Fin.sum_univ_two, cdDemand] <;> field_simp <;> ring

end ChiapporiEkelandAggregation

#print axioms ChiapporiEkelandAggregation.theorem_3_1_false
