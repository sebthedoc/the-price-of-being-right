import Mathlib

/-!
# Lagged weak null: the inequality, the e-process without blocks, and the block version

See NOTES.md for the mapping to PROOF.md.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal

namespace WeakNull

universe u

/-! ## Coefficients of `(1-z)^(-1/2)` -/

/-- `a_j = binom(2j, j) / 4^j`: the Taylor coefficients of `(1-z)^(-1/2)`. -/
noncomputable def coef (j : ℕ) : ℝ := (Nat.centralBinom j : ℝ) / 4 ^ j

lemma coef_zero : coef 0 = 1 := by simp [coef]
lemma coef_one : coef 1 = 1 / 2 := by
  norm_num [coef, Nat.centralBinom_eq_two_mul_choose]

lemma coef_nonneg (j : ℕ) : 0 ≤ coef j := by unfold coef; positivity

lemma coef_succ (n : ℕ) : ((n : ℝ) + 1) * coef (n + 1) = ((n : ℝ) + 1 / 2) * coef n := by
  have h : ((n : ℝ) + 1) * Nat.centralBinom (n + 1) = 2 * (2 * n + 1) * Nat.centralBinom n := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold coef
  rw [pow_succ]
  field_simp
  linear_combination 2 * h

/-- The coefficients of the square of `(1-z)^(-1/2)` are all `1`. -/
lemma coef_conv (n : ℕ) : ∑ p ∈ antidiagonal n, coef p.1 * coef p.2 = 1 := by
  induction n with
  | zero => simp [coef_zero]
  | succ n ih =>
    have sym : ∀ N : ℕ, 2 * ∑ p ∈ antidiagonal N, (p.1 : ℝ) * (coef p.1 * coef p.2)
        = N * ∑ p ∈ antidiagonal N, coef p.1 * coef p.2 := by
      intro N
      have hs : ∑ p ∈ antidiagonal N, (p.1 : ℝ) * (coef p.1 * coef p.2)
          = ∑ p ∈ antidiagonal N, (p.2 : ℝ) * (coef p.1 * coef p.2) := by
        conv_lhs => rw [← Finset.Nat.sum_antidiagonal_swap]
        exact sum_congr rfl fun p _ => by simp only [Prod.fst_swap, Prod.snd_swap]; ring
      rw [two_mul]
      nth_rewrite 2 [hs]
      rw [← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun p hp => ?_
      have : (p.1 : ℝ) + p.2 = N := by exact_mod_cast HasAntidiagonal.mem_antidiagonal.1 hp
      rw [← this]; ring
    have rec' : ∑ p ∈ antidiagonal (n + 1), (p.1 : ℝ) * (coef p.1 * coef p.2)
        = ∑ p ∈ antidiagonal n, ((p.1 : ℝ) + 1 / 2) * (coef p.1 * coef p.2) := by
      rw [Finset.Nat.sum_antidiagonal_succ]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      refine sum_congr rfl fun p _ => ?_
      push_cast
      rw [← mul_assoc, coef_succ, mul_assoc]
    have h1 := sym (n + 1)
    have h2 := sym n
    rw [rec'] at h1
    simp only [add_mul, sum_add_distrib, ← mul_sum, ih] at h1 h2
    push_cast at h1
    have h3 : ((n : ℝ) + 1) * ∑ p ∈ antidiagonal (n + 1), coef p.1 * coef p.2
        = ((n : ℝ) + 1) * 1 := by linear_combination -h1 + h2
    exact mul_left_cancel₀ (by positivity) h3

/-- The hypothesis on a coefficient sequence used by Theorem 1. -/
def IsHalfSeq (h : ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ k < h, ∑ p ∈ antidiagonal k, a p.1 * a p.2 = 1

lemma isHalfSeq_coef (h : ℕ) : IsHalfSeq h coef := fun k _ => coef_conv k

/-- `G = a_0^2 + ... + a_{h-1}^2`. -/
def Gs (h : ℕ) (a : ℕ → ℝ) : ℝ := ∑ j ∈ range h, a j ^ 2

lemma one_le_Gs {h : ℕ} {a : ℕ → ℝ} (hh : 1 ≤ h) (ha : IsHalfSeq h a) : 1 ≤ Gs h a := by
  have h0 := ha 0 hh
  simp only [Finset.Nat.antidiagonal_zero, sum_singleton, Prod.fst_zero, Prod.snd_zero] at h0
  calc (1 : ℝ) = a 0 ^ 2 := by rw [sq, h0]
    _ ≤ Gs h a := single_le_sum (f := fun j => a j ^ 2) (fun _ _ => sq_nonneg _)
          (mem_range.2 hh)

/-! ## Scores, `Z`, revisions -/

/-- The convention `X_i = 0` for `i ≤ 0` (indices are natural numbers, so only `i = 0`;
truncated subtraction `t - m` sends every nonpositive index to `0`). -/
def pad {M : Type*} [Zero M] (x : ℕ → M) (i : ℕ) : M := if i = 0 then 0 else x i

/-- `Z_t = Σ_{m<h} a_m X_{t-m}`. -/
def Zs (h : ℕ) (a : ℕ → ℝ) (x : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ m ∈ range h, a m * pad x (t - m)

section
variable {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) (𝒢 : Filtration ℕ m0)

/-- `C_s(i) = E[X_i | G_s]`, with `X_0 = 0`. -/
noncomputable def Cx (X : ℕ → Ω → ℝ) (s i : ℕ) : Ω → ℝ := μ[pad X i | 𝒢 s]

/-- The revision `Δ_s = Σ_{j<h} (E[X_{s-j} | G_s] - E[X_{s-j} | G_{s-1}])`. -/
noncomputable def rev (h : ℕ) (X : ℕ → Ω → ℝ) (s : ℕ) : Ω → ℝ := fun ω =>
  ∑ j ∈ range h, (Cx μ 𝒢 X s (s - j) ω - Cx μ 𝒢 X (s - 1) (s - j) ω)

/-- `M = Δ_{u+1} + ... + Δ_{u+L}`. -/
noncomputable def blockM (h : ℕ) (X : ℕ → Ω → ℝ) (u L : ℕ) : Ω → ℝ := fun ω =>
  ∑ s ∈ Ioc u (u + L), rev μ 𝒢 h X s ω

end

/-! ## Two general helpers -/

lemma condExp_le_of_setIntegral_le {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hm : m ≤ m0) {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (H : ∀ B, MeasurableSet[m] B → ∫ ω in B, f ω ∂μ ≤ ∫ ω in B, g ω ∂μ) :
    μ[f | m] ≤ᵐ[μ] μ[g | m] := by
  refine ae_le_of_ae_le_trim (hm := hm) ?_
  refine ae_le_of_forall_setIntegral_le (integrable_condExp.trim hm stronglyMeasurable_condExp)
    (integrable_condExp.trim hm stronglyMeasurable_condExp) fun s hs _ => ?_
  rw [← setIntegral_trim hm stronglyMeasurable_condExp hs,
    ← setIntegral_trim hm stronglyMeasurable_condExp hs,
    setIntegral_condExp hm hf hs, setIntegral_condExp hm hg hs]
  exact H s hs

/-- Grouping a double sum of coefficients by the total index. -/
lemma sum_conv {h : ℕ} {a : ℕ → ℝ} (ha : IsHalfSeq h a) (f : ℕ → ℝ) (hf : ∀ k, h ≤ k → f k = 0) :
    ∑ j ∈ range h, ∑ m ∈ range h, a j * a m * f (j + m) = ∑ k ∈ range h, f k := by
  have key : ∑ p ∈ range h ×ˢ range h with p.1 + p.2 < h, a p.1 * a p.2 * f (p.1 + p.2)
      = ∑ k ∈ range h, f k := by
    rw [← sum_fiberwise_of_maps_to (t := range h) (g := fun p : ℕ × ℕ => p.1 + p.2)
      (fun p hp => mem_range.2 (mem_filter.1 hp).2)]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    have hset : ((range h ×ˢ range h).filter fun p => p.1 + p.2 < h).filter
        (fun p => p.1 + p.2 = k) = antidiagonal k := by
      ext p
      simp only [mem_filter, mem_product, mem_range, HasAntidiagonal.mem_antidiagonal]
      omega
    rw [hset]
    calc ∑ p ∈ antidiagonal k, a p.1 * a p.2 * f (p.1 + p.2)
        = ∑ p ∈ antidiagonal k, a p.1 * a p.2 * f k :=
          sum_congr rfl fun p hp => by rw [HasAntidiagonal.mem_antidiagonal.1 hp]
      _ = f k := by rw [← sum_mul, ha k hk', one_mul]
  rw [← sum_product' (f := fun j m => a j * a m * f (j + m)), ← key]
  refine (sum_filter_of_ne fun p _ hp => ?_).symm
  by_contra hc
  exact hp (by rw [hf _ (not_lt.1 hc), mul_zero])

/-! ## Theorem 1 -/

section Thm1
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 : Filtration ℕ m0} {h : ℕ} {a : ℕ → ℝ} {X : ℕ → Ω → ℝ}

lemma pad_memLp (hL : ∀ i, 1 ≤ i → MemLp (X i) 2 μ) (i : ℕ) : MemLp (pad X i) 2 μ := by
  unfold pad
  split_ifs with hi
  · exact MemLp.zero
  · exact hL i (Nat.one_le_iff_ne_zero.2 hi)

lemma pad_sm (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i)) (i s : ℕ)
    (his : i ≠ 0 → i + h - 1 ≤ s) : StronglyMeasurable[𝒢 s] (pad X i) := by
  unfold pad
  split_ifs with hi
  · exact stronglyMeasurable_zero
  · exact (hX i (Nat.one_le_iff_ne_zero.2 hi)).mono (𝒢.mono (his hi))

lemma Cx_memLp (hL : ∀ i, 1 ≤ i → MemLp (X i) 2 μ) (s i : ℕ) : MemLp (Cx μ 𝒢 X s i) 2 μ :=
  (pad_memLp hL i).condExp one_le_two

lemma rev_memLp (hL : ∀ i, 1 ≤ i → MemLp (X i) 2 μ) (s : ℕ) : MemLp (rev μ 𝒢 h X s) 2 μ :=
  memLp_finsetSum _ fun j _ => (Cx_memLp hL s (s - j)).sub (Cx_memLp hL (s - 1) (s - j))

lemma rev_sm (s : ℕ) : StronglyMeasurable[𝒢 s] (rev μ 𝒢 h X s) := by
  refine Finset.stronglyMeasurable_fun_sum _ fun j _ => StronglyMeasurable.sub ?_ ?_
  · exact stronglyMeasurable_condExp
  · exact stronglyMeasurable_condExp.mono (𝒢.mono (Nat.sub_le _ _))

lemma condExp_rev (hL : ∀ i, 1 ≤ i → MemLp (X i) 2 μ) (s : ℕ) :
    μ[rev μ 𝒢 h X s | 𝒢 (s - 1)] =ᵐ[μ] 0 := by
  have hint : ∀ t i, Integrable (Cx μ 𝒢 X t i) μ := fun t i => (Cx_memLp hL t i).integrable one_le_two
  have e : rev μ 𝒢 h X s
      = ∑ j ∈ range h, (Cx μ 𝒢 X s (s - j) - Cx μ 𝒢 X (s - 1) (s - j)) := by
    funext ω; simp [rev, Finset.sum_apply]
  rw [e]
  refine (condExp_finsetSum (fun j _ => (hint _ _).sub (hint _ _)) _).trans ?_
  have : ∀ j ∈ range h, μ[Cx μ 𝒢 X s (s - j) - Cx μ 𝒢 X (s - 1) (s - j) | 𝒢 (s - 1)] =ᵐ[μ] 0 := by
    intro j _
    refine (condExp_sub (hint _ _) (hint _ _) _).trans ?_
    have h1 : μ[Cx μ 𝒢 X s (s - j) | 𝒢 (s - 1)] =ᵐ[μ] Cx μ 𝒢 X (s - 1) (s - j) :=
      condExp_condExp_of_le (𝒢.mono (Nat.sub_le _ _)) (𝒢.le _)
    have h2 : μ[Cx μ 𝒢 X (s - 1) (s - j) | 𝒢 (s - 1)] = Cx μ 𝒢 X (s - 1) (s - j) :=
      condExp_of_stronglyMeasurable (𝒢.le _) stronglyMeasurable_condExp (hint _ _)
    filter_upwards [h1] with ω hω
    simp [h2, hω]
  have hall := (ae_ball_iff (range h).countable_toSet).2 this
  filter_upwards [hall] with ω hω
  rw [Finset.sum_apply]
  exact sum_eq_zero fun j hj => hω j hj

/-- Pull-out on a set: `∫_B f g = ∫_B f E[g | m]` for `m`-measurable `f` and `B`. -/
lemma setIntegral_mul_condExp {m : MeasurableSpace Ω} (hm : m ≤ m0) {f g : Ω → ℝ}
    (hf : StronglyMeasurable[m] f) (hf2 : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {B : Set Ω} (hB : MeasurableSet[m] B) :
    ∫ ω in B, f ω * g ω ∂μ = ∫ ω in B, f ω * (μ[g | m]) ω ∂μ := by
  have hfg : Integrable (f * g) μ := hf2.integrable_mul hg
  have := setIntegral_condExp hm hfg hB
  change ∫ ω in B, (f * g) ω ∂μ = _
  rw [← this]
  refine setIntegral_congr_ae (hm _ hB) ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hf hfg (hg.integrable one_le_two)]
    with ω hω _
  exact hω

/-- A later revision is orthogonal, on every `B ∈ G_r`, to every `G_r`-measurable variable. -/
lemma orth (hL : ∀ i, 1 ≤ i → MemLp (X i) 2 μ) {r s : ℕ} (hrs : r < s) {f : Ω → ℝ}
    (hf : StronglyMeasurable[𝒢 r] f) (hf2 : MemLp f 2 μ) {B : Set Ω} (hB : MeasurableSet[𝒢 r] B) :
    ∫ ω in B, f ω * rev μ 𝒢 h X s ω ∂μ = 0 := by
  have hr : 𝒢 r ≤ 𝒢 (s - 1) := 𝒢.mono (by omega)
  rw [setIntegral_mul_condExp (𝒢.le (s - 1)) (hf.mono hr) hf2 (rev_memLp hL s) (hr _ hB)]
  refine setIntegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [condExp_rev (h := h) (𝒢 := 𝒢) hL s] with ω hω _
  simp [hω]

lemma integrable_mul_restrict {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (B : Set Ω) :
    Integrable (fun ω => f ω * g ω) (μ.restrict B) :=
  (hf.integrable_mul hg).restrict

lemma Zs_memLp (hL : ∀ i, 1 ≤ i → MemLp (X i) 2 μ) (t : ℕ) :
    MemLp (fun ω => Zs h a (fun i => X i ω) t) 2 μ := by
  refine memLp_finsetSum _ fun m _ => MemLp.const_mul ?_ _
  have : (fun ω => pad (fun i => X i ω) (t - m)) = pad X (t - m) := by
    funext ω; unfold pad; split_ifs <;> rfl
  rw [this]; exact pad_memLp hL _

/-- **Theorem 1, integrated form**: on every set `B ∈ G_u`,
`∫_B M^2 ≤ G * ∫_B Σ_{t=u-h+2}^{u+L} Z_t^2`.
(The terms with `t ≤ 0` vanish, so truncated subtraction in `u + 2 - h` is harmless.) -/
theorem theorem1_setIntegral (hh : 1 ≤ h) (ha : IsHalfSeq h a)
    (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i))
    (hL : ∀ i, 1 ≤ i → MemLp (X i) 2 μ)
    (u L : ℕ) {B : Set Ω} (hB : MeasurableSet[𝒢 u] B) :
    ∫ ω in B, (blockM μ 𝒢 h X u L ω) ^ 2 ∂μ
      ≤ Gs h a * ∫ ω in B, ∑ t ∈ Ico (u + 2 - h) (u + L + 1), (Zs h a (fun i => X i ω) t) ^ 2 ∂μ := by
  set blk := Ioc u (u + L) with hblk
  set T := Ico (u + 2 - h) (u + L + 1) with hT
  set R := rev μ 𝒢 h X with hR
  have hR2 : ∀ s, MemLp (R s) 2 μ := fun s => rev_memLp hL s
  have hY2 : ∀ i, MemLp (pad X i) 2 μ := pad_memLp hL
  have hZ2 : ∀ t, MemLp (fun ω => Zs h a (fun i => X i ω) t) 2 μ := Zs_memLp hL
  have hZ : ∀ t ω, Zs h a (fun i => X i ω) t = ∑ m ∈ range h, a m * pad X (t - m) ω := by
    intro t ω
    refine sum_congr rfl fun m _ => ?_
    unfold pad; split_ifs <;> rfl
  have hBu : ∀ s ∈ blk, ∀ r, u ≤ r → MeasurableSet[𝒢 r] B := fun _ _ r hr => 𝒢.mono hr _ hB
  set S := ∫ ω in B, ∑ s ∈ blk, R s ω ^ 2 ∂μ with hS
  have hRsq : ∀ s, Integrable (fun ω => R s ω ^ 2) (μ.restrict B) := fun s =>
    (hR2 s).integrable_sq.restrict
  have hS' : S = ∑ s ∈ blk, ∫ ω in B, R s ω ^ 2 ∂μ := integral_finsetSum _ fun s _ => hRsq s
  -- orthogonality of revisions in the block
  have horth : ∀ s ∈ blk, ∀ s' ∈ blk, s ≠ s' → ∫ ω in B, R s ω * R s' ω ∂μ = 0 := by
    intro s hs s' hs' hne
    have main : ∀ p q, u < p → p < q → ∫ ω in B, R p ω * R q ω ∂μ = 0 := fun p q hp hpq =>
      orth hL hpq (rev_sm p) (hR2 p) (𝒢.mono hp.le _ hB)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact main s s' (mem_Ioc.1 hs).1 hlt
    · simp only [mul_comm (R s _)]; exact main s' s (mem_Ioc.1 hs').1 hlt
  have hM : ∫ ω in B, (blockM μ 𝒢 h X u L ω) ^ 2 ∂μ = S := by
    have e : ∀ ω, (blockM μ 𝒢 h X u L ω) ^ 2 = ∑ s ∈ blk, ∑ s' ∈ blk, R s ω * R s' ω :=
      fun ω => by rw [sq]; exact sum_mul_sum _ _ _ _
    simp only [e]
    rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun s' _ =>
      integrable_mul_restrict (hR2 s) (hR2 s') B, hS']
    refine sum_congr rfl fun s hs => ?_
    rw [integral_finsetSum _ fun s' _ => integrable_mul_restrict (hR2 s) (hR2 s') B,
      sum_eq_single_of_mem s hs fun s' hs' hne => horth s hs s' hs' hne.symm]
    simp only [sq]
  -- (b): no correlation with scores older than `h`
  have hb : ∀ s ∈ blk, ∀ k, h ≤ k → ∫ ω in B, R s ω * pad X (s - k) ω ∂μ = 0 := by
    intro s hs k hk
    have hus := (mem_Ioc.1 hs).1
    simp only [mul_comm (R s _)]
    refine orth hL (r := s - 1) (by omega) (pad_sm hX (s - k) (s - 1) (by omega)) (hY2 _)
      (hBu s hs _ (by omega))
  -- (a)
  have haa : ∀ s ∈ blk, ∑ k ∈ range h, ∫ ω in B, R s ω * pad X (s - k) ω ∂μ
      = ∫ ω in B, R s ω ^ 2 ∂μ := by
    intro s hs
    have hus := (mem_Ioc.1 hs).1
    have hstep : ∀ k, ∫ ω in B, R s ω * pad X (s - k) ω ∂μ
        = ∫ ω in B, R s ω * (Cx μ 𝒢 X s (s - k) ω - Cx μ 𝒢 X (s - 1) (s - k) ω) ∂μ := by
      intro k
      have h1 : ∫ ω in B, R s ω * pad X (s - k) ω ∂μ
          = ∫ ω in B, R s ω * Cx μ 𝒢 X s (s - k) ω ∂μ :=
        setIntegral_mul_condExp (𝒢.le s) (rev_sm s) (hR2 s) (hY2 _) (hBu s hs _ hus.le)
      have h2 : ∫ ω in B, R s ω * Cx μ 𝒢 X (s - 1) (s - k) ω ∂μ = 0 := by
        simp only [mul_comm (R s _)]
        exact orth hL (r := s - 1) (by omega) stronglyMeasurable_condExp (Cx_memLp hL _ _)
          (hBu s hs _ (by omega))
      simp only [mul_sub]
      rw [integral_sub (integrable_mul_restrict (hR2 s) (Cx_memLp hL _ _) B)
        (integrable_mul_restrict (hR2 s) (Cx_memLp hL _ _) B), h1, h2, sub_zero]
    simp only [hstep]
    rw [← integral_finsetSum _ fun k _ => integrable_mul_restrict (hR2 s)
      (g := fun ω => Cx μ 𝒢 X s (s - k) ω - Cx μ 𝒢 X (s - 1) (s - k) ω)
      ((Cx_memLp hL _ _).sub (Cx_memLp hL _ _)) B]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    change ∑ k ∈ range h, R s ω * (Cx μ 𝒢 X s (s - k) ω - Cx μ 𝒢 X (s - 1) (s - k) ω) = R s ω ^ 2
    rw [← mul_sum, sq]
    rfl
  -- the test function `W_t`
  set R' : ℕ → Ω → ℝ := fun s => if s ∈ blk then R s else 0 with hR'
  have hR'2 : ∀ s, MemLp (R' s) 2 μ := fun s => by
    simp only [hR']; split_ifs
    exacts [hR2 s, MemLp.zero]
  set W : ℕ → Ω → ℝ := fun t ω => ∑ j ∈ range h, a j * R' (t + j) ω with hW
  have hW2 : ∀ t, MemLp (W t) 2 μ := fun t =>
    memLp_finsetSum _ fun j _ => (hR'2 (t + j)).const_mul _
  -- `Σ_t W_t Z_t = Σ_s Σ_j a_j R_s Z_{s-j}`
  have hre : ∀ ω, ∑ t ∈ T, W t ω * Zs h a (fun i => X i ω) t
      = ∑ j ∈ range h, ∑ s ∈ blk, a j * R s ω * Zs h a (fun i => X i ω) (s - j) := by
    intro ω
    simp only [hW, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    have Z0 : Zs h a (fun i => X i ω) 0 = 0 := by simp [Zs, pad]
    refine sum_bij_ne_zero (fun t _ _ => t + j) ?_ ?_ ?_ ?_
    · intro t _ hne
      by_contra hc
      exact hne (by simp [hR', ite_eq_right hc])
    · intro t₁ _ _ t₂ _ _ heq
      exact Nat.add_right_cancel heq
    · intro s hs hne
      have h0 : s - j ≠ 0 := fun hc => hne (by rw [hc, Z0, mul_zero])
      have hsj : s - j + j = s := by omega
      have hs' := mem_Ioc.1 hs
      refine ⟨s - j, ?_, ?_, hsj⟩
      · rw [hT, mem_Ico]; omega
      · simpa only [hsj, hR', ite_eq_left hs] using hne
    · intro t _ hne
      have hmem : t + j ∈ blk := by
        by_contra hc
        exact hne (by simp [hR', ite_eq_right hc])
      simp only [hR', ite_eq_left hmem, Nat.add_sub_cancel]
  have hint3 : ∀ j s, Integrable (fun ω => a j * R s ω * Zs h a (fun i => X i ω) (s - j))
      (μ.restrict B) := fun j s =>
    integrable_mul_restrict ((hR2 s).const_mul _) (hZ2 _) B
  have hWZ : ∫ ω in B, ∑ t ∈ T, W t ω * Zs h a (fun i => X i ω) t ∂μ = S := by
    simp only [hre]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun s _ => hint3 j s]
    simp only [integral_finsetSum _ fun s (_ : s ∈ blk) => hint3 _ s]
    rw [sum_comm, hS']
    refine sum_congr rfl fun s hs => ?_
    have hexp : ∀ j, ∫ ω in B, a j * R s ω * Zs h a (fun i => X i ω) (s - j) ∂μ
        = ∑ m ∈ range h, a j * a m * ∫ ω in B, R s ω * pad X (s - (j + m)) ω ∂μ := by
      intro j
      have e : ∀ ω, a j * R s ω * Zs h a (fun i => X i ω) (s - j)
          = ∑ m ∈ range h, a j * a m * (R s ω * pad X (s - (j + m)) ω) := by
        intro ω
        rw [hZ, mul_sum]
        refine sum_congr rfl fun m _ => ?_
        rw [Nat.sub_sub]; ring
      simp only [e]
      rw [integral_finsetSum _ fun m _ =>
        (integrable_mul_restrict (hR2 s) (hY2 _) B).const_mul _]
      simp only [integral_const_mul]
    simp only [hexp]
    rw [sum_conv ha (fun k => ∫ ω in B, R s ω * pad X (s - k) ω ∂μ) (hb s hs), haa s hs]
  -- `Σ_t ∫ W_t^2 ≤ G S`
  have hR'R' : ∀ s s', s ≠ s' → ∫ ω in B, R' s ω * R' s' ω ∂μ = 0 := by
    intro s s' hne
    by_cases hs : s ∈ blk
    · by_cases hs' : s' ∈ blk
      · simpa only [hR', ite_eq_left hs, ite_eq_left hs'] using horth s hs s' hs' hne
      · simp [hR', ite_eq_right hs']
    · simp [hR', ite_eq_right hs]
  have hWsq : ∀ t, ∫ ω in B, W t ω ^ 2 ∂μ = ∑ j ∈ range h, a j ^ 2 * ∫ ω in B, R' (t + j) ω ^ 2 ∂μ := by
    intro t
    have e : ∀ ω, W t ω ^ 2 = ∑ j ∈ range h, ∑ j' ∈ range h,
        a j * a j' * (R' (t + j) ω * R' (t + j') ω) := by
      intro ω
      rw [sq]
      simp only [hW, sum_mul_sum]
      exact sum_congr rfl fun j _ => sum_congr rfl fun j' _ => by ring
    have hi : ∀ j j', Integrable (fun ω => a j * a j' * (R' (t + j) ω * R' (t + j') ω))
        (μ.restrict B) := fun j j' => (integrable_mul_restrict (hR'2 _) (hR'2 _) B).const_mul _
    simp only [e]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun j' _ => hi j j']
    refine sum_congr rfl fun j hj => ?_
    rw [integral_finsetSum _ fun j' _ => hi j j',
      sum_eq_single_of_mem j hj fun j' _ hne => by
        rw [integral_const_mul, hR'R' _ _ (by omega), mul_zero]]
    rw [integral_const_mul]
    simp only [sq]
  have hshift : ∀ j, ∑ t ∈ T, ∫ ω in B, R' (t + j) ω ^ 2 ∂μ ≤ S := by
    intro j
    set ρ : ℕ → ℝ := fun s => ∫ ω in B, R' s ω ^ 2 ∂μ with hρ
    have hρ0 : ∀ s, 0 ≤ ρ s := fun s => integral_nonneg fun ω => sq_nonneg _
    have hρz : ∀ s, s ∉ blk → ρ s = 0 := fun s hs => by simp [hρ, hR', ite_eq_right hs]
    calc ∑ t ∈ T, ρ (t + j) = ∑ s ∈ T.map (addRightEmbedding j), ρ s := by
          rw [sum_map]; rfl
      _ = ∑ s ∈ T.map (addRightEmbedding j) with s ∈ blk, ρ s :=
          (sum_filter_of_ne fun s _ hs => by_contra fun hc => hs (hρz s hc)).symm
      _ ≤ ∑ s ∈ blk, ρ s :=
          sum_le_sum_of_subset_of_nonneg (fun s hs => (mem_filter.1 hs).2) fun s _ _ => hρ0 s
      _ = S := by
          rw [hS']
          exact sum_congr rfl fun s hs => by simp only [hρ, hR', ite_eq_left hs]
  have hWW : ∑ t ∈ T, ∫ ω in B, W t ω ^ 2 ∂μ ≤ Gs h a * S := by
    simp only [hWsq]
    rw [sum_comm, Gs, sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hshift j) (sq_nonneg _)
  -- Young's inequality instead of Cauchy-Schwarz
  have hg : 0 < Gs h a := lt_of_lt_of_le one_pos (one_le_Gs hh ha)
  set g := Gs h a with hgdef
  have hZZ : Integrable (fun ω => ∑ t ∈ T, Zs h a (fun i => X i ω) t ^ 2) (μ.restrict B) :=
    integrable_finsetSum _ fun t _ => (hZ2 t).integrable_sq.restrict
  have hWi : Integrable (fun ω => ∑ t ∈ T, W t ω ^ 2) (μ.restrict B) :=
    integrable_finsetSum _ fun t _ => (hW2 t).integrable_sq.restrict
  have hY : S ≤ (1 / (2 * g)) * (∑ t ∈ T, ∫ ω in B, W t ω ^ 2 ∂μ)
      + (g / 2) * ∫ ω in B, ∑ t ∈ T, Zs h a (fun i => X i ω) t ^ 2 ∂μ := by
    rw [← integral_finsetSum _ fun t _ => (hW2 t).integrable_sq.restrict, ← hWZ,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hWi.const_mul _) (hZZ.const_mul _)]
    refine integral_mono (integrable_finsetSum _ fun t _ =>
      integrable_mul_restrict (hW2 t) (hZ2 t) B) ((hWi.const_mul _).add (hZZ.const_mul _)) fun ω => ?_
    change _ ≤ 1 / (2 * g) * _ + g / 2 * _
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    have key : 1 / (2 * g) * W t ω ^ 2 + g / 2 * Zs h a (fun i => X i ω) t ^ 2
        - W t ω * Zs h a (fun i => X i ω) t
        = (W t ω - g * Zs h a (fun i => X i ω) t) ^ 2 / (2 * g) := by
      field_simp; ring
    have : 0 ≤ (W t ω - g * Zs h a (fun i => X i ω) t) ^ 2 / (2 * g) := by positivity
    linarith
  have h1 : (1 / (2 * g)) * (∑ t ∈ T, ∫ ω in B, W t ω ^ 2 ∂μ) ≤ S / 2 := by
    refine (mul_le_mul_of_nonneg_left hWW (by positivity)).trans_eq ?_
    field_simp
  rw [hM]
  linarith

/-- **Theorem 1, conditional form**: `E[M^2 | G_u] ≤ G * Σ_t E[Z_t^2 | G_u]` a.s. -/
theorem theorem1_condExp (hh : 1 ≤ h) (ha : IsHalfSeq h a)
    (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i))
    (hL : ∀ i, 1 ≤ i → MemLp (X i) 2 μ) (u L : ℕ) :
    μ[fun ω => (blockM μ 𝒢 h X u L ω) ^ 2 | 𝒢 u] ≤ᵐ[μ]
      fun ω => Gs h a * ∑ t ∈ Ico (u + 2 - h) (u + L + 1),
        (μ[fun ω' => (Zs h a (fun i => X i ω') t) ^ 2 | 𝒢 u]) ω := by
  set T := Ico (u + 2 - h) (u + L + 1)
  have hM : Integrable (fun ω => (blockM μ 𝒢 h X u L ω) ^ 2) μ :=
    (memLp_finsetSum _ fun s _ => rev_memLp hL s).integrable_sq
  have hZi : ∀ t, Integrable (fun ω => (Zs h a (fun i => X i ω) t) ^ 2) μ := fun t =>
    (Zs_memLp hL t).integrable_sq
  have hg : Integrable (fun ω => Gs h a * ∑ t ∈ T, (Zs h a (fun i => X i ω) t) ^ 2) μ :=
    (integrable_finsetSum _ fun t _ => hZi t).const_mul _
  refine (condExp_le_of_setIntegral_le (𝒢.le u) hM hg fun B hB => ?_).trans_eq ?_
  · rw [integral_const_mul]
    exact theorem1_setIntegral hh ha hX hL u L hB
  · have e : (fun ω => Gs h a * ∑ t ∈ T, (Zs h a (fun i => X i ω) t) ^ 2)
        = Gs h a • ∑ t ∈ T, fun ω => (Zs h a (fun i => X i ω) t) ^ 2 := by
      funext ω; simp [Finset.sum_apply]
    rw [e]
    filter_upwards [condExp_smul (μ := μ) (Gs h a)
        (∑ t ∈ T, fun ω => (Zs h a (fun i => X i ω) t) ^ 2) (𝒢 u),
      condExp_finsetSum (μ := μ) (s := T) (fun t _ => hZi t) (𝒢 u)] with ω h1 h2
    rw [h1, Pi.smul_apply, h2, Finset.sum_apply, smul_eq_mul]

end Thm1

/-! ## Parameters of the e-process -/

/-- `A = a_0 + ... + a_{h-1}`. -/
noncomputable def Ah (h : ℕ) : ℝ := ∑ j ∈ range h, coef j
/-- `G = a_0^2 + ... + a_{h-1}^2`. -/
noncomputable def Gh (h : ℕ) : ℝ := Gs h coef
/-- `qbar = (L+h-1) (A v)^2`. -/
noncomputable def qbar (h : ℕ) (v : ℝ) (L : ℕ) : ℝ := ((L : ℝ) + h - 1) * (Ah h * v) ^ 2
/-- `mbar = 2 v (L+h-1)`. -/
noncomputable def mbar (h : ℕ) (v : ℝ) (L : ℕ) : ℝ := 2 * v * ((L : ℝ) + h - 1)
/-- `kappa = G (1+eta)`. -/
noncomputable def kap (h : ℕ) (η : ℝ) : ℝ := Gh h * (1 + η)
/-- `b = lambda mbar + lambda^2 kappa qbar / 2`. -/
noncomputable def bb (h : ℕ) (v : ℝ) (L : ℕ) (η lam : ℝ) : ℝ :=
  lam * mbar h v L + lam ^ 2 * kap h η * qbar h v L / 2
/-- Condition (C), with `theta = eta/3`. -/
def CondC (h : ℕ) (v : ℝ) (L : ℕ) (η lam : ℝ) : Prop :=
  Real.exp (bb h v L η lam) *
      ((1 + η / 3) * Gh h + (1 + 1 / (η / 3)) * lam ^ 2 * kap h η ^ 2 * qbar h v L / 4)
    ≤ kap h η

/-- `Q` for the block `(u, u+L]`, as a function of the score sequence. -/
noncomputable def Qb (h : ℕ) (v : ℝ) (L u : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ t ∈ Ioc u (u + L + 1 - h), (Zs h coef x t) ^ 2 + 2 * ((h : ℝ) - 1) * (Ah h * v) ^ 2

/-- The process `F_t` of Theorem 2, a fixed functional of the score sequence `x`
(it does not depend on the law). `K = (t-(h-1)) / L` (natural subtraction and division),
`T = K L`; block number `k < K` here is block `k+1` of PROOF.md. -/
noncomputable def Fproc (h : ℕ) (v : ℝ) (L : ℕ) (η lam : ℝ) (t : ℕ) (x : ℕ → ℝ) : ℝ :=
  Real.exp (lam * ∑ i ∈ Icc 1 ((t - (h - 1)) / L * L), x i
    - lam ^ 2 * kap h η / 2 * ∑ k ∈ range ((t - (h - 1)) / L), Qb h v L (k * L) x
    - 2 * lam * v * ((h : ℝ) - 1) - 2 * bb h v L η lam)

lemma one_le_Gh {h : ℕ} (hh : 1 ≤ h) : 1 ≤ Gh h := one_le_Gs hh (isHalfSeq_coef h)

/-- Parameters satisfying (C) exist. -/
theorem exists_condC (h : ℕ) (hh : 1 ≤ h) (v : ℝ) (L : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ lam : ℝ, 0 < lam ∧ CondC h v L η lam := by
  set f : ℝ → ℝ := fun lam => Real.exp (bb h v L η lam) *
      ((1 + η / 3) * Gh h + (1 + 1 / (η / 3)) * lam ^ 2 * kap h η ^ 2 * qbar h v L / 4) with hf
  have hc : Continuous f := by
    simp only [hf, bb]; fun_prop
  have h0 : f 0 < kap h η := by
    have hG := one_le_Gh hh
    simp only [hf, bb, kap]
    norm_num
    nlinarith
  have hev : ∀ᶠ lam in nhdsWithin (0 : ℝ) (Set.Ioi 0), f lam < kap h η :=
    nhdsWithin_le_nhds (hc.continuousAt.eventually_lt continuousAt_const h0)
  obtain ⟨lam, h1, h2⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨lam, h2, h1.le⟩

lemma exp_le_quad (y : ℝ) : Real.exp y ≤ 1 + y + Real.exp |y| * y ^ 2 / 2 := by
  have hs : ∀ z : ℝ, HasSum (fun n => z ^ n / (n.factorial : ℝ)) (Real.exp z) := fun z => by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp z
  have h1 := (hasSum_nat_add_iff' 2).2 (hs y)
  have h2 := (hs |y|).mul_left (y ^ 2 / 2)
  have h3 : Real.exp y - ∑ i ∈ range 2, y ^ i / (i.factorial : ℝ)
      ≤ y ^ 2 / 2 * Real.exp |y| := by
    refine hasSum_le (fun n => ?_) h1 h2
    have hfac : (2 : ℝ) * n.factorial ≤ (n + 2).factorial := by
      have : 2 * n.factorial ≤ (n + 2).factorial := by
        rw [Nat.factorial_succ, Nat.factorial_succ, ← mul_assoc]
        exact Nat.mul_le_mul_right _
          (le_trans (by omega) (Nat.mul_le_mul (le_refl (n + 2)) (show 1 ≤ n + 1 by omega)))
      exact_mod_cast this
    calc y ^ (n + 2) / ((n + 2).factorial : ℝ)
        ≤ |y| ^ (n + 2) / ((n + 2).factorial : ℝ) := by
          exact div_le_div_of_nonneg_right ((le_abs_self _).trans (abs_pow y (n + 2)).le)
            (Nat.cast_nonneg _)
      _ ≤ |y| ^ (n + 2) / (2 * n.factorial) := by gcongr
      _ = y ^ 2 / 2 * (|y| ^ n / n.factorial) := by
          rw [pow_add, sq_abs]; ring
  simp [Finset.sum_range_succ] at h3
  linarith

/-! ## The bounded model: the Lemma and Theorem 2 -/

section Bounded
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 : Filtration ℕ m0} {h : ℕ} {X : ℕ → Ω → ℝ} {v : ℝ}

lemma pad_bdd (hv : 0 ≤ v) (hbd : ∀ i, 1 ≤ i → ∀ᵐ ω ∂μ, |X i ω| ≤ v) (i : ℕ) :
    ∀ᵐ ω ∂μ, |pad X i ω| ≤ v := by
  unfold pad
  split_ifs with hi
  · exact Eventually.of_forall fun _ => by simpa using hv
  · exact hbd i (Nat.one_le_iff_ne_zero.2 hi)

lemma Cx_bdd (hv : 0 ≤ v) (hbd : ∀ i, 1 ≤ i → ∀ᵐ ω ∂μ, |X i ω| ≤ v) :
    ∀ᵐ ω ∂μ, ∀ s i, |Cx μ 𝒢 X s i ω| ≤ v :=
  ae_all_iff.2 fun _ => ae_all_iff.2 fun i => ae_bdd_abs_condExp_of_ae_bdd_abs (pad_bdd hv hbd i)

lemma score_memLp (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i))
    (hbd : ∀ i, 1 ≤ i → ∀ᵐ ω ∂μ, |X i ω| ≤ v) (i : ℕ) (hi : 1 ≤ i) : MemLp (X i) 2 μ :=
  MemLp.of_bound ((hX i hi).mono (𝒢.le _)).aestronglyMeasurable v (hbd i hi)

/-- Once a score is settled its conditional expectation is the score itself. -/
lemma Cx_settled (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i))
    (hL : ∀ i, 1 ≤ i → MemLp (X i) 2 μ) (s i : ℕ) (his : i ≠ 0 → i + h - 1 ≤ s) :
    Cx μ 𝒢 X s i = pad X i :=
  condExp_of_stronglyMeasurable (𝒢.le s) (pad_sm hX i s his)
    ((pad_memLp hL i).integrable one_le_two)

lemma Cx_zero (s : ℕ) : Cx μ 𝒢 X s 0 = 0 := by simp [Cx, pad]

lemma sum_Ioc_telescope (f : ℕ → ℝ) (m n : ℕ) (hmn : m ≤ n) :
    ∑ s ∈ Ioc m n, (f s - f (s - 1)) = f n - f m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih => rw [sum_Ioc_succ_top hmn, ih, Nat.add_sub_cancel]; ring

/-- The sum of the revisions over a block, grouped by forecast. -/
lemma blockM_eq (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i))
    (hL : ∀ i, 1 ≤ i → MemLp (X i) 2 μ) (u L : ℕ) (ω : Ω) :
    blockM μ 𝒢 h X u L ω
      = ∑ i ∈ Icc 1 (u + L), (Cx μ 𝒢 X (u + L) i ω - Cx μ 𝒢 X (max u (i - 1)) i ω) := by
  set D : ℕ → ℕ → ℝ := fun i s => Cx μ 𝒢 X s i ω - Cx μ 𝒢 X (s - 1) i ω with hD
  have hrev : ∀ s, 1 ≤ s → rev μ 𝒢 h X s ω = ∑ i ∈ Icc 1 s, D i s := by
    intro s hs
    change ∑ j ∈ range h, D (s - j) s = _
    refine sum_bij_ne_zero (fun j _ _ => s - j) ?_ ?_ ?_ ?_
    · intro j _ hne
      have : s - j ≠ 0 := fun hc => hne (by simp [hD, hc, Cx_zero])
      rw [mem_Icc]; omega
    · intro j₁ _ h₁ j₂ _ h₂ heq
      have n1 : s - j₁ ≠ 0 := fun hc => h₁ (by simp [hD, hc, Cx_zero])
      have n2 : s - j₂ ≠ 0 := fun hc => h₂ (by simp [hD, hc, Cx_zero])
      omega
    · intro i hi hne
      have hi' := mem_Icc.1 hi
      have hsi : s - (s - i) = i := by omega
      refine ⟨s - i, ?_, ?_, hsi⟩
      · rw [mem_range]
        by_contra hc
        apply hne
        have e1 := Cx_settled (μ := μ) hX hL s i (by omega)
        have e2 := Cx_settled (μ := μ) hX hL (s - 1) i (by omega)
        simp [hD, e1, e2]
      · rwa [hsi]
    · intro j _ _; rfl
  unfold blockM
  rw [sum_congr rfl fun s hs => hrev s (by have := (mem_Ioc.1 hs).1; omega),
    sum_comm' (t' := Icc 1 (u + L)) (s' := fun i => Ioc (max u (i - 1)) (u + L))
      (by intro s i; simp only [mem_Ioc, mem_Icc]; omega)]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_Icc.1 hi
  exact sum_Ioc_telescope (fun s => Cx μ 𝒢 X s i ω) _ _ (by omega)

lemma blockM_bdd (hh : 1 ≤ h) (hv : 0 ≤ v)
    (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i))
    (hbd : ∀ i, 1 ≤ i → ∀ᵐ ω ∂μ, |X i ω| ≤ v) (u L : ℕ) :
    ∀ᵐ ω ∂μ, |blockM μ 𝒢 h X u L ω| ≤ mbar h v L := by
  have hL := score_memLp hX hbd
  filter_upwards [Cx_bdd (𝒢 := 𝒢) hv hbd] with ω hω
  rw [blockM_eq hX hL]
  set f := fun i => Cx μ 𝒢 X (u + L) i ω - Cx μ 𝒢 X (max u (i - 1)) i ω with hf
  have hres : ∑ i ∈ Icc 1 (u + L), f i = ∑ i ∈ Ioc (u + 1 - h) (u + L), f i := by
    refine (sum_subset (fun i hi => ?_) fun i hi hni => ?_).symm
    · simp only [mem_Ioc, mem_Icc] at hi ⊢; omega
    · simp only [mem_Ioc, mem_Icc, not_and, not_le] at hi hni
      have hle : i ≤ u + 1 - h := by
        by_contra hc; have := hni (by omega); omega
      have e1 := Cx_settled (μ := μ) hX hL (u + L) i (by omega)
      have e2 := Cx_settled (μ := μ) hX hL (max u (i - 1)) i (by omega)
      simp [hf, e1, e2]
  rw [hres]
  have hb : ∀ i ∈ Ioc (u + 1 - h) (u + L), |f i| ≤ 2 * v := fun i _ => by
    refine (abs_sub _ _).trans ?_
    have h1 := hω (u + L) i
    have h2 := hω (max u (i - 1)) i
    linarith
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ hb).trans ?_)
  rw [Nat.card_Ioc, nsmul_eq_mul]
  have hc : (((u + L - (u + 1 - h) : ℕ)) : ℝ) ≤ (L : ℝ) + h - 1 := by
    have : (u + L - (u + 1 - h)) + 1 ≤ L + h := by omega
    have : (((u + L - (u + 1 - h) : ℕ)) : ℝ) + 1 ≤ (L : ℝ) + h := by exact_mod_cast this
    linarith
  unfold mbar
  nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ 2 * v by positivity)]

lemma blockM_memLp (hL : ∀ i, 1 ≤ i → MemLp (X i) 2 μ) (u L : ℕ) :
    MemLp (blockM μ 𝒢 h X u L) 2 μ :=
  memLp_finsetSum _ fun s _ => rev_memLp hL s

lemma blockM_sm (u L : ℕ) : StronglyMeasurable[𝒢 (u + L)] (blockM μ 𝒢 h X u L) := by
  refine Finset.stronglyMeasurable_fun_sum _ fun s hs => ?_
  exact (rev_sm s).mono (𝒢.mono (mem_Ioc.1 hs).2)

/-- `E[M | G_u] = 0`, in integrated form. -/
lemma blockM_setIntegral (hL : ∀ i, 1 ≤ i → MemLp (X i) 2 μ) (u L : ℕ) {B : Set Ω}
    (hB : MeasurableSet[𝒢 u] B) : ∫ ω in B, blockM μ 𝒢 h X u L ω ∂μ = 0 := by
  unfold blockM
  rw [integral_finsetSum _ fun s _ => ((rev_memLp hL s).integrable one_le_two).restrict]
  refine sum_eq_zero fun s hs => ?_
  have hus := (mem_Ioc.1 hs).1
  have hB' : MeasurableSet[𝒢 (s - 1)] B := 𝒢.mono (by omega) _ hB
  rw [← setIntegral_condExp (𝒢.le (s - 1)) ((rev_memLp hL s).integrable one_le_two) hB']
  refine setIntegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [condExp_rev (h := h) (𝒢 := 𝒢) hL s] with ω hω _
  exact hω

lemma Zs_sm (hh : 1 ≤ h) (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i))
    (t s : ℕ) (hts : t + h - 1 ≤ s) :
    StronglyMeasurable[𝒢 s] (fun ω => Zs h coef (fun i => X i ω) t) := by
  refine Finset.stronglyMeasurable_fun_sum _ fun m _ => StronglyMeasurable.const_mul ?_ _
  have : (fun ω => pad (fun i => X i ω) (t - m)) = pad X (t - m) := by
    funext ω; unfold pad; split_ifs <;> rfl
  rw [this]; exact pad_sm hX _ _ (by omega)

lemma Zs_bdd (hv : 0 ≤ v) (hbd : ∀ i, 1 ≤ i → ∀ᵐ ω ∂μ, |X i ω| ≤ v) :
    ∀ᵐ ω ∂μ, ∀ t, (Zs h coef (fun i => X i ω) t) ^ 2 ≤ (Ah h * v) ^ 2 := by
  filter_upwards [ae_all_iff.2 (pad_bdd hv hbd)] with ω hω t
  have : |Zs h coef (fun i => X i ω) t| ≤ Ah h * v := by
    unfold Zs Ah
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
    rw [abs_mul, abs_of_nonneg (coef_nonneg m)]
    refine mul_le_mul_of_nonneg_left ?_ (coef_nonneg m)
    have e : pad (fun i => X i ω) (t - m) = pad X (t - m) ω := by
      unfold pad; split_ifs <;> rfl
    rw [e]; exact hω _
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) this 2

lemma Qb_sm (hh : 1 ≤ h) (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i))
    (L u s : ℕ) (hLh : h ≤ L) (hus : u + L ≤ s) :
    StronglyMeasurable[𝒢 s] (fun ω => Qb h v L u (fun i => X i ω)) := by
  unfold Qb
  refine StronglyMeasurable.add_const ?_ _
  refine Finset.stronglyMeasurable_fun_sum _ fun t ht => ?_
  have := (mem_Ioc.1 ht).2
  exact (Zs_sm hh hX t s (by omega)).pow 2

lemma Qb_nonneg (hh : 1 ≤ h) (L u : ℕ) (x : ℕ → ℝ) : 0 ≤ Qb h v L u x := by
  have : (1 : ℝ) ≤ h := by exact_mod_cast hh
  exact add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (by linarith) (sq_nonneg _))

/-- `Q ≤ qbar`, and the block form of Theorem 1's right side is at most `Q`. -/
lemma Qb_bounds (hh : 1 ≤ h) (hv : 0 ≤ v) (hbd : ∀ i, 1 ≤ i → ∀ᵐ ω ∂μ, |X i ω| ≤ v)
    (L u : ℕ) (hLh : h ≤ L) :
    ∀ᵐ ω ∂μ, Qb h v L u (fun i => X i ω) ≤ qbar h v L ∧
      ∑ t ∈ Ico (u + 2 - h) (u + L + 1), (Zs h coef (fun i => X i ω) t) ^ 2
        ≤ Qb h v L u (fun i => X i ω) := by
  filter_upwards [Zs_bdd (h := h) hv hbd] with ω hω
  set z := fun t => (Zs h coef (fun i => X i ω) t) ^ 2 with hz
  set I := Ioc u (u + L + 1 - h) with hI
  set T := Ico (u + 2 - h) (u + L + 1) with hT
  set c := (Ah h * v) ^ 2 with hc
  have hc0 : 0 ≤ c := sq_nonneg _
  have hIcard : (I.card : ℝ) = (L : ℝ) + 1 - h := by
    have : I.card + h = L + 1 := by rw [hI, Nat.card_Ioc]; omega
    have : (I.card : ℝ) + h = L + 1 := by exact_mod_cast this
    linarith
  have hsub : I ⊆ T := fun t ht => by
    simp only [hI, hT, mem_Ioc, mem_Ico] at ht ⊢; omega
  have hQ : Qb h v L u (fun i => X i ω) = ∑ t ∈ I, z t + 2 * ((h : ℝ) - 1) * c := rfl
  constructor
  · have := sum_le_card_nsmul I z c fun t _ => hω t
    rw [nsmul_eq_mul, hIcard] at this
    rw [hQ, qbar, ← hc]
    linarith
  · have hd : ((T \ I).card : ℝ) ≤ 2 * ((h : ℝ) - 1) := by
      have : (T \ I).card + 2 ≤ 2 * h := by
        have h1 := card_sdiff_add_card_eq_card hsub
        have h2 : T.card + 1 ≤ L + h := by rw [hT, Nat.card_Ico]; omega
        have h3 : I.card + h = L + 1 := by rw [hI, Nat.card_Ioc]; omega
        omega
      have : ((T \ I).card : ℝ) + 2 ≤ 2 * h := by exact_mod_cast this
      linarith
    have h1 := sum_le_card_nsmul (T \ I) z c fun t _ => hω t
    rw [nsmul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_right hd hc0
    rw [hQ, ← sum_sdiff hsub]
    linarith

/-- `e_k = exp(lambda M_k - lambda^2 kappa Q_k / 2)` for the block `(u, u+L]`. -/
noncomputable def eb (μ : Measure Ω) (𝒢 : Filtration ℕ m0) (h : ℕ) (X : ℕ → Ω → ℝ) (v : ℝ)
    (L : ℕ) (η lam : ℝ) (u : ℕ) : Ω → ℝ := fun ω =>
  Real.exp (lam * blockM μ 𝒢 h X u L ω - lam ^ 2 * kap h η / 2 * Qb h v L u (fun i => X i ω))

variable {L : ℕ} {η lam : ℝ}

lemma eb_sm (hh : 1 ≤ h) (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i))
    (hLh : h ≤ L) (u s : ℕ) (hus : u + L ≤ s) :
    StronglyMeasurable[𝒢 s] (eb μ 𝒢 h X v L η lam u) := by
  refine Real.continuous_exp.comp_stronglyMeasurable (StronglyMeasurable.sub ?_ ?_)
  · exact ((blockM_sm u L).mono (𝒢.mono hus)).const_mul _
  · exact (Qb_sm hh hX L u s hLh hus).const_mul _

lemma kap_nonneg (hh : 1 ≤ h) (hη : 0 < η) : 0 ≤ kap h η :=
  mul_nonneg (zero_le_one.trans (one_le_Gh hh)) (by linarith)

lemma eb_bounds (hh : 1 ≤ h) (hv : 0 ≤ v) (hLh : h ≤ L) (hη : 0 < η) (hlam : 0 < lam)
    (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i))
    (hbd : ∀ i, 1 ≤ i → ∀ᵐ ω ∂μ, |X i ω| ≤ v) (u : ℕ) :
    ∀ᵐ ω ∂μ, |lam * blockM μ 𝒢 h X u L ω
      - lam ^ 2 * kap h η / 2 * Qb h v L u (fun i => X i ω)| ≤ bb h v L η lam := by
  filter_upwards [blockM_bdd hh hv hX hbd u L, Qb_bounds hh hv hbd L u hLh] with ω hM hQ
  have hk := kap_nonneg hh hη
  have hc : 0 ≤ lam ^ 2 * kap h η / 2 := by positivity
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos hlam, abs_of_nonneg (mul_nonneg hc (Qb_nonneg hh _ _ _))]
  refine add_le_add (mul_le_mul_of_nonneg_left hM hlam.le) ?_
  refine (mul_le_mul_of_nonneg_left hQ.1 hc).trans_eq ?_
  ring

lemma eb_integrable (hh : 1 ≤ h) (hv : 0 ≤ v) (hLh : h ≤ L) (hη : 0 < η) (hlam : 0 < lam)
    (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i))
    (hbd : ∀ i, 1 ≤ i → ∀ᵐ ω ∂μ, |X i ω| ≤ v) (u : ℕ) :
    Integrable (eb μ 𝒢 h X v L η lam u) μ := by
  refine Integrable.of_bound ((eb_sm hh hX hLh u _ le_rfl).mono (𝒢.le _)).aestronglyMeasurable
    (Real.exp (bb h v L η lam)) ?_
  filter_upwards [eb_bounds hh hv hLh hη hlam hX hbd u] with ω hω
  rw [eb, Real.norm_eq_abs, Real.abs_exp]
  exact Real.exp_le_exp.2 ((le_abs_self _).trans hω)

/-- **The Lemma**: `E[e_k | G_u] ≤ 1`. -/
theorem lemma_block (hh : 1 ≤ h) (hv : 0 ≤ v) (hLh : h ≤ L) (hη : 0 < η) (hlam : 0 < lam)
    (hC : CondC h v L η lam)
    (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i))
    (hbd : ∀ i, 1 ≤ i → ∀ᵐ ω ∂μ, |X i ω| ≤ v) (u : ℕ) :
    μ[eb μ 𝒢 h X v L η lam u | 𝒢 u] ≤ᵐ[μ] fun _ => (1 : ℝ) := by
  have hL := score_memLp hX hbd
  have hei := eb_integrable hh hv hLh hη hlam hX hbd u
  refine (condExp_le_of_setIntegral_le (𝒢.le u) hei (integrable_const (1 : ℝ))
    fun B hB => ?_).trans_eq (by rw [condExp_const (𝒢.le u)])
  set M := blockM μ 𝒢 h X u L with hMdef
  set Q := fun ω => Qb h v L u (fun i => X i ω) with hQdef
  set k := kap h η with hk
  set b := bb h v L η lam with hb
  set q := qbar h v L with hq
  set θ := η / 3 with hθ
  set g := Gh h with hg
  have hθ0 : 0 < θ := by positivity
  have hk0 : 0 ≤ k := kap_nonneg hh hη
  have hbdd := Qb_bounds hh hv hbd L u hLh
  have hM2 : MemLp M 2 μ := blockM_memLp hL u L
  have hMi : Integrable M (μ.restrict B) := (hM2.integrable one_le_two).restrict
  have hMsq : Integrable (fun ω => M ω ^ 2) (μ.restrict B) := hM2.integrable_sq.restrict
  have hQm : AEStronglyMeasurable Q μ :=
    ((Qb_sm hh hX L u _ hLh le_rfl).mono (𝒢.le _)).aestronglyMeasurable
  have hQi : Integrable Q (μ.restrict B) := by
    refine (Integrable.of_bound hQm q ?_).restrict
    filter_upwards [hbdd] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ Q ω from Qb_nonneg hh _ _ _)]
    exact hω.1
  -- pointwise bound
  set c1 := lam ^ 2 * k / 2 with hc1
  set c2 := Real.exp b / 2 * ((1 + θ) * lam ^ 2) with hc2
  set c3 := Real.exp b / 2 * ((1 + 1 / θ) * (lam ^ 4 * k ^ 2 * q / 4)) with hc3
  have hpt : ∀ᵐ ω ∂μ, eb μ 𝒢 h X v L η lam u ω
      ≤ 1 + lam * M ω - c1 * Q ω + c2 * M ω ^ 2 + c3 * Q ω := by
    filter_upwards [eb_bounds hh hv hLh hη hlam hX hbd u, hbdd] with ω hY hQq
    have hQ0 : 0 ≤ Q ω := Qb_nonneg hh _ _ _
    have hQle : Q ω ≤ q := hQq.1
    set Y := lam * M ω - c1 * Q ω with hYdef
    have he : eb μ 𝒢 h X v L η lam u ω = Real.exp Y := by
      simp only [eb, hYdef, hc1, hMdef, hQdef, hk]
    have hY' : |Y| ≤ b := hY
    have hsq : Y ^ 2 ≤ (1 + θ) * (lam * M ω) ^ 2 + (1 + 1 / θ) * (c1 * Q ω) ^ 2 := by
      have key : (1 + θ) * (lam * M ω) ^ 2 + (1 + 1 / θ) * (c1 * Q ω) ^ 2 - Y ^ 2
          = (θ * (lam * M ω) + c1 * Q ω) ^ 2 / θ := by
        rw [hYdef]; field_simp; ring
      have : 0 ≤ (θ * (lam * M ω) + c1 * Q ω) ^ 2 / θ := by positivity
      linarith
    have hQQ : (c1 * Q ω) ^ 2 ≤ lam ^ 4 * k ^ 2 * q / 4 * Q ω := by
      have h1 : Q ω * Q ω ≤ q * Q ω := mul_le_mul_of_nonneg_right hQle hQ0
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ lam ^ 4 * k ^ 2 / 4 by positivity)
      calc (c1 * Q ω) ^ 2 = lam ^ 4 * k ^ 2 / 4 * (Q ω * Q ω) := by rw [hc1]; ring
        _ ≤ lam ^ 4 * k ^ 2 / 4 * (q * Q ω) := h2
        _ = _ := by ring
    have h3 : Y ^ 2 ≤ (1 + θ) * (lam * M ω) ^ 2
        + (1 + 1 / θ) * (lam ^ 4 * k ^ 2 * q / 4 * Q ω) :=
      hsq.trans (by gcongr)
    have h4 : Real.exp |Y| * Y ^ 2 / 2 ≤ Real.exp b * Y ^ 2 / 2 := by
      gcongr
    have h5 : Real.exp b * Y ^ 2 / 2 ≤ Real.exp b * ((1 + θ) * (lam * M ω) ^ 2
        + (1 + 1 / θ) * (lam ^ 4 * k ^ 2 * q / 4 * Q ω)) / 2 := by
      gcongr
    have h6 : Real.exp b * ((1 + θ) * (lam * M ω) ^ 2
        + (1 + 1 / θ) * (lam ^ 4 * k ^ 2 * q / 4 * Q ω)) / 2 = c2 * M ω ^ 2 + c3 * Q ω := by
      rw [hc2, hc3]; ring
    have h7 := exp_le_quad Y
    rw [he]
    have : 1 + Y = 1 + lam * M ω - c1 * Q ω := by rw [hYdef]; ring
    linarith
  have hi1 : Integrable (fun _ : Ω => (1 : ℝ)) (μ.restrict B) := integrable_const _
  have i1 : Integrable (fun ω => 1 + lam * M ω) (μ.restrict B) := hi1.add (hMi.const_mul lam)
  have i2 : Integrable (fun ω => 1 + lam * M ω - c1 * Q ω) (μ.restrict B) :=
    i1.sub (hQi.const_mul c1)
  have i3 : Integrable (fun ω => 1 + lam * M ω - c1 * Q ω + c2 * M ω ^ 2) (μ.restrict B) :=
    i2.add (hMsq.const_mul c2)
  have i4 : Integrable (fun ω => 1 + lam * M ω - c1 * Q ω + c2 * M ω ^ 2 + c3 * Q ω)
      (μ.restrict B) := i3.add (hQi.const_mul c3)
  have hint := integral_mono_ae hei.restrict i4 (ae_restrict_of_ae hpt)
  rw [integral_add i3 (hQi.const_mul c3), integral_add i2 (hMsq.const_mul c2),
    integral_sub i1 (hQi.const_mul c1), integral_add hi1 (hMi.const_mul lam)] at hint
  simp only [integral_const_mul] at hint
  have hM0 : ∫ ω in B, M ω ∂μ = 0 := blockM_setIntegral hL u L hB
  have hT := theorem1_setIntegral (a := coef) hh (isHalfSeq_coef h) hX hL u L hB
  have hZQ : ∫ ω in B, ∑ t ∈ Ico (u + 2 - h) (u + L + 1), (Zs h coef (fun i => X i ω) t) ^ 2 ∂μ
      ≤ ∫ ω in B, Q ω ∂μ := by
    refine integral_mono_ae
      (integrable_finsetSum _ fun t _ => (Zs_memLp hL t).integrable_sq.restrict) hQi
      (ae_restrict_of_ae ?_)
    filter_upwards [hbdd] with ω hω
    exact hω.2
  have hMQ : ∫ ω in B, M ω ^ 2 ∂μ ≤ g * ∫ ω in B, Q ω ∂μ :=
    hT.trans (mul_le_mul_of_nonneg_left hZQ (zero_le_one.trans (one_le_Gh hh)))
  set IQ := ∫ ω in B, Q ω ∂μ with hIQ
  have hIQ0 : 0 ≤ IQ := integral_nonneg fun ω => Qb_nonneg hh _ _ _
  have hc20 : 0 ≤ c2 := by positivity
  have h8 := mul_le_mul_of_nonneg_left hMQ hc20
  have hcoef : c2 * g + c3 - c1 ≤ 0 := by
    have e : c2 * g + c3 - c1 = lam ^ 2 / 2 *
        (Real.exp b * ((1 + θ) * g + (1 + 1 / θ) * lam ^ 2 * k ^ 2 * q / 4) - k) := by
      rw [hc1, hc2, hc3]; ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 hC)
  have h9 := mul_nonpos_of_nonpos_of_nonneg hcoef hIQ0
  rw [hM0, mul_zero, add_zero] at hint
  nlinarith [hint, h8, h9]

/-- The supermartingale of Theorem 2: product of the finished blocks times
`E[e_current | G_t]`. -/
noncomputable def Nproc (μ : Measure Ω) (𝒢 : Filtration ℕ m0) (h : ℕ) (X : ℕ → Ω → ℝ) (v : ℝ)
    (L : ℕ) (η lam : ℝ) (t : ℕ) : Ω → ℝ := fun ω =>
  (∏ k ∈ range (t / L), eb μ 𝒢 h X v L η lam (k * L) ω)
    * (μ[eb μ 𝒢 h X v L η lam (t / L * L) | 𝒢 t]) ω

lemma prod_sm (hh : 1 ≤ h) (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i))
    (hLh : h ≤ L) (n t : ℕ) (hn : n * L ≤ t) :
    StronglyMeasurable[𝒢 t] (fun ω => ∏ k ∈ range n, eb μ 𝒢 h X v L η lam (k * L) ω) := by
  refine Finset.stronglyMeasurable_fun_prod _ fun k hk => eb_sm hh hX hLh _ _ ?_
  have := Nat.mul_le_mul_right L (Nat.succ_le_of_lt (mem_range.1 hk))
  rw [Nat.succ_mul] at this
  omega

lemma prod_bdd (hh : 1 ≤ h) (hv : 0 ≤ v) (hLh : h ≤ L) (hη : 0 < η) (hlam : 0 < lam)
    (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i))
    (hbd : ∀ i, 1 ≤ i → ∀ᵐ ω ∂μ, |X i ω| ≤ v) (n : ℕ) :
    ∀ᵐ ω ∂μ, ‖∏ k ∈ range n, eb μ 𝒢 h X v L η lam (k * L) ω‖
      ≤ Real.exp (bb h v L η lam) ^ n := by
  filter_upwards [ae_all_iff.2 (eb_bounds (L := L) hh hv hLh hη hlam hX hbd)] with ω hω
  rw [Real.norm_eq_abs, abs_prod]
  simp only [eb, Real.abs_exp]
  rw [← Real.exp_sum, ← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have := sum_le_card_nsmul (range n) (fun k => lam * blockM μ 𝒢 h X (k * L) L ω
      - lam ^ 2 * kap h η / 2 * Qb h v L (k * L) (fun i => X i ω)) (bb h v L η lam)
    fun k _ => (le_abs_self _).trans (hω _)
  rwa [card_range, nsmul_eq_mul] at this

lemma Nproc_integrable (hh : 1 ≤ h) (hv : 0 ≤ v) (hLh : h ≤ L) (hη : 0 < η) (hlam : 0 < lam)
    (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i))
    (hbd : ∀ i, 1 ≤ i → ∀ᵐ ω ∂μ, |X i ω| ≤ v) (t : ℕ) :
    Integrable (Nproc μ 𝒢 h X v L η lam t) μ := by
  unfold Nproc
  exact Integrable.bdd_mul (c := Real.exp (bb h v L η lam) ^ (t / L)) integrable_condExp
    ((prod_sm hh hX hLh (t / L) t (Nat.div_mul_le_self _ _)).mono (𝒢.le _)).aestronglyMeasurable
    (prod_bdd hh hv hLh hη hlam hX hbd (t / L))

lemma Nproc_supermartingale (hh : 1 ≤ h) (hv : 0 ≤ v) (hLh : h ≤ L) (hη : 0 < η)
    (hlam : 0 < lam) (hC : CondC h v L η lam)
    (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i))
    (hbd : ∀ i, 1 ≤ i → ∀ᵐ ω ∂μ, |X i ω| ≤ v) :
    Supermartingale (Nproc μ 𝒢 h X v L η lam) 𝒢 μ := by
  set e := eb μ 𝒢 h X v L η lam with he
  have hei : ∀ u, Integrable (e u) μ := eb_integrable hh hv hLh hη hlam hX hbd
  have hNi := Nproc_integrable hh hv hLh hη hlam hX hbd
  refine supermartingale_nat (fun t => ?_) hNi fun t => ?_
  · exact (prod_sm hh hX hLh _ t (Nat.div_mul_le_self _ _)).mul stronglyMeasurable_condExp
  set n := t / L with hn
  set P : Ω → ℝ := fun ω => ∏ k ∈ range n, e (k * L) ω with hP
  have hPsm : StronglyMeasurable[𝒢 t] P := prod_sm hh hX hLh n t (Nat.div_mul_le_self _ _)
  have hNt : Nproc μ 𝒢 h X v L η lam t = P * μ[e (n * L) | 𝒢 t] := rfl
  have hle : 𝒢 t ≤ 𝒢 (t + 1) := 𝒢.mono (Nat.le_succ t)
  -- pulling the finished product out of a conditional expectation
  have pull : ∀ g : Ω → ℝ, Integrable g μ → Integrable (P * g) μ →
      μ[P * g | 𝒢 t] =ᵐ[μ] P * μ[g | 𝒢 t] := fun g hg hPg =>
    condExp_mul_of_stronglyMeasurable_left hPsm hPg hg
  have hPg : ∀ g : Ω → ℝ, Integrable g μ → Integrable (P * g) μ := fun g hg =>
    hg.bdd_mul (hPsm.mono (𝒢.le _)).aestronglyMeasurable (prod_bdd hh hv hLh hη hlam hX hbd n)
  by_cases hd : L ∣ t + 1
  · have hn1 : (t + 1) / L = n + 1 := Nat.succ_div_of_dvd hd
    have ht1 : (n + 1) * L = t + 1 := by rw [← hn1]; exact Nat.div_mul_cancel hd
    have hlem : μ[e ((n + 1) * L) | 𝒢 (t + 1)] ≤ᵐ[μ] fun _ => (1 : ℝ) := by
      rw [← ht1]
      exact lemma_block hh hv hLh hη hlam hC hX hbd _
    have hN1 : Nproc μ 𝒢 h X v L η lam (t + 1) ≤ᵐ[μ] P * e (n * L) := by
      filter_upwards [hlem] with ω hω
      change (∏ k ∈ range ((t + 1) / L), e (k * L) ω)
        * (μ[e ((t + 1) / L * L) | 𝒢 (t + 1)]) ω ≤ P ω * e (n * L) ω
      rw [hn1, prod_range_succ]
      refine (mul_le_mul_of_nonneg_left hω ?_).trans_eq (mul_one _)
      exact mul_nonneg (prod_nonneg fun _ _ => (Real.exp_pos _).le) (Real.exp_pos _).le
    have h2 := condExp_mono (m := 𝒢 t) (hNi (t + 1)) (hPg _ (hei (n * L))) hN1
    filter_upwards [h2, pull _ (hei (n * L)) (hPg _ (hei (n * L)))] with ω h3 h4
    rw [h4] at h3
    exact h3
  · have hn1 : (t + 1) / L = n := Nat.succ_div_of_not_dvd hd
    have hN1 : Nproc μ 𝒢 h X v L η lam (t + 1) = P * μ[e (n * L) | 𝒢 (t + 1)] := by
      funext ω
      change (∏ k ∈ range ((t + 1) / L), e (k * L) ω)
        * (μ[e ((t + 1) / L * L) | 𝒢 (t + 1)]) ω = _
      rw [hn1]; rfl
    rw [hN1, hNt]
    refine (pull _ integrable_condExp (hPg _ integrable_condExp)).le.trans ?_
    filter_upwards [condExp_condExp_of_le (μ := μ) (f := e (n * L)) hle (𝒢.le (t + 1))] with ω hω
    simp [hω]

lemma Fproc_le_Nproc (hh : 1 ≤ h) (hv : 0 ≤ v) (hLh : h ≤ L) (hη : 0 < η) (hlam : 0 < lam)
    (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i))
    (hbd : ∀ i, 1 ≤ i → ∀ᵐ ω ∂μ, |X i ω| ≤ v)
    (hnull : ∀ n, ∀ᵐ ω ∂μ, ∑ i ∈ Icc 1 n, (μ[X i | 𝒢 (i - 1)]) ω ≤ 0) (t : ℕ) :
    (fun ω => Fproc h v L η lam t (fun i => X i ω)) ≤ᵐ[μ] Nproc μ 𝒢 h X v L η lam t := by
  have hL := score_memLp hX hbd
  have hei := eb_integrable (L := L) hh hv hLh hη hlam hX hbd
  have hL0 : 0 < L := lt_of_lt_of_le hh hLh
  set e := eb μ 𝒢 h X v L η lam with he
  set b := bb h v L η lam with hb
  set K := (t - (h - 1)) / L with hK
  set n := t / L with hn
  have hKn : K ≤ n := Nat.div_le_div_right (Nat.sub_le _ _)
  have hnK : n ≤ K + 1 := by
    have : n ≤ (t - (h - 1) + L) / L := Nat.div_le_div_right (by omega)
    rwa [Nat.add_div_right _ hL0] at this
  set T := K * L with hT
  have hb0 : ∀ᵐ ω ∂μ, ∀ u, Real.exp (-b) ≤ e u ω := by
    filter_upwards [ae_all_iff.2 (eb_bounds (L := L) hh hv hLh hη hlam hX hbd)] with ω hω u
    exact Real.exp_le_exp.2 (neg_le_of_abs_le (hω u))
  have hcond : (fun _ => Real.exp (-b)) ≤ᵐ[μ] μ[e (n * L) | 𝒢 t] := by
    have := condExp_mono (m := 𝒢 t) (integrable_const (Real.exp (-b))) (hei (n * L))
      (show (fun _ => Real.exp (-b)) ≤ᵐ[μ] e (n * L) from hb0.mono fun ω hω => hω _)
    rwa [condExp_const (𝒢.le t)] at this
  filter_upwards [hb0, hcond, Cx_bdd (𝒢 := 𝒢) hv hbd, ae_all_iff.2 (pad_bdd hv hbd), hnull T]
    with ω h1 h2 h3 h4 h5
  -- the sum of the block sums
  have hsumM : ∑ k ∈ range K, blockM μ 𝒢 h X (k * L) L ω = blockM μ 𝒢 h X 0 T ω := by
    have : ∀ K : ℕ, ∑ k ∈ range K, blockM μ 𝒢 h X (k * L) L ω = blockM μ 𝒢 h X 0 (K * L) ω := by
      intro K
      induction K with
      | zero => simp [blockM]
      | succ K ih =>
        rw [sum_range_succ, ih]
        unfold blockM
        rw [zero_add, zero_add, Nat.succ_mul]
        exact sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.le_add_right _ _)
    exact this K
  have hM : (∑ i ∈ Icc 1 T, X i ω) - 2 * v * ((h : ℝ) - 1) ≤ blockM μ 𝒢 h X 0 T ω := by
    rw [blockM_eq hX hL, zero_add]
    have hsplit : ∑ i ∈ Icc 1 T, (Cx μ 𝒢 X T i ω - Cx μ 𝒢 X (max 0 (i - 1)) i ω)
        = (∑ i ∈ Icc 1 T, X i ω) - (∑ i ∈ Icc 1 T, (X i ω - Cx μ 𝒢 X T i ω))
          - ∑ i ∈ Icc 1 T, (μ[X i | 𝒢 (i - 1)]) ω := by
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      have hi0 : i ≠ 0 := by have := (mem_Icc.1 hi).1; omega
      have : Cx μ 𝒢 X (i - 1) i = μ[X i | 𝒢 (i - 1)] := by simp [Cx, pad, hi0]
      rw [Nat.zero_max, this]; ring
    have hR : ∑ i ∈ Icc 1 T, (X i ω - Cx μ 𝒢 X T i ω) ≤ 2 * v * ((h : ℝ) - 1) := by
      have hres : ∑ i ∈ Icc 1 T, (X i ω - Cx μ 𝒢 X T i ω)
          = ∑ i ∈ Ioc (T + 1 - h) T, (X i ω - Cx μ 𝒢 X T i ω) := by
        refine (sum_subset (fun i hi => ?_) fun i hi hni => ?_).symm
        · simp only [mem_Ioc, mem_Icc] at hi ⊢; omega
        · simp only [mem_Ioc, mem_Icc, not_and, not_le] at hi hni
          have hi0 : i ≠ 0 := by omega
          have hle : i ≤ T + 1 - h := by
            by_contra hc; have := hni (by omega); omega
          rw [Cx_settled hX hL T i (by omega)]
          simp [pad, hi0]
      rw [hres]
      have hb' : ∀ i ∈ Ioc (T + 1 - h) T, X i ω - Cx μ 𝒢 X T i ω ≤ 2 * v := fun i hi => by
        have hi0 : i ≠ 0 := by have := (mem_Ioc.1 hi).1; omega
        have a1 : |X i ω| ≤ v := by simpa [pad, hi0] using h4 i
        have a2 := h3 T i
        have := (abs_le.1 a1).2
        have := (abs_le.1 a2).1
        linarith
      refine (sum_le_card_nsmul _ _ _ hb').trans ?_
      rw [Nat.card_Ioc, nsmul_eq_mul]
      have hc : (((T - (T + 1 - h) : ℕ)) : ℝ) ≤ (h : ℝ) - 1 := by
        have : (T - (T + 1 - h)) + 1 ≤ h := by omega
        have : (((T - (T + 1 - h) : ℕ)) : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast this
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ 2 * v by positivity)]
    rw [hsplit]
    linarith
  have hF : Fproc h v L η lam t (fun i => X i ω)
      ≤ Real.exp (-(2 * b)) * ∏ k ∈ range K, e (k * L) ω := by
    have hprod : ∏ k ∈ range K, e (k * L) ω
        = Real.exp (lam * blockM μ 𝒢 h X 0 T ω
          - lam ^ 2 * kap h η / 2 * ∑ k ∈ range K, Qb h v L (k * L) (fun i => X i ω)) := by
      rw [← hsumM, mul_sum, mul_sum, ← sum_sub_distrib, Real.exp_sum]
      rfl
    rw [hprod, ← Real.exp_add, Fproc, ← hK, ← hT, ← hb]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hM hlam.le
    rw [mul_sub] at this
    linarith
  refine hF.trans ?_
  have hP0 : 0 ≤ ∏ k ∈ range K, e (k * L) ω := prod_nonneg fun _ _ => (Real.exp_pos _).le
  have h2b : Real.exp (-(2 * b)) = Real.exp (-b) * Real.exp (-b) := by
    rw [← Real.exp_add]; ring_nf
  have hbnn : 0 ≤ b := by
    have h6 := eb_bounds (L := L) hh hv hLh hη hlam hX hbd 0
    obtain ⟨_, hw⟩ := h6.exists
    exact (abs_nonneg _).trans hw
  have hexp1 : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hbnn)
  change _ ≤ (∏ k ∈ range n, e (k * L) ω) * (μ[e (n * L) | 𝒢 t]) ω
  rcases (show n = K ∨ n = K + 1 by omega) with hc | hc
  · rw [h2b, mul_comm, hc]
    rw [hc] at h2
    refine mul_le_mul_of_nonneg_left ?_ hP0
    exact (mul_le_of_le_one_left (Real.exp_pos _).le hexp1).trans h2
  · rw [h2b, mul_comm, hc, prod_range_succ, mul_assoc]
    rw [hc] at h2
    refine mul_le_mul_of_nonneg_left ?_ hP0
    exact mul_le_mul (h1 _) h2 (Real.exp_pos _).le (Real.exp_pos _).le

end Bounded

/-! ## From a dominating supermartingale to stopping times -/

lemma eprocess_stopping {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {𝒢 : Filtration ℕ m0} {F N : ℕ → Ω → ℝ} (hsup : Supermartingale N 𝒢 μ)
    (hF0 : ∀ t ω, 0 ≤ F t ω) (hFsm : ∀ t, StronglyMeasurable[𝒢 t] (F t))
    (hFN : ∀ t, F t ≤ᵐ[μ] N t) (hN1 : ∫ ω, N 0 ω ∂μ ≤ 1) :
    (∀ τ : Ω → WithTop ℕ, IsStoppingTime 𝒢 τ → (∃ n : ℕ, ∀ ω, τ ω ≤ n) →
      Integrable (stoppedValue F τ) μ ∧ ∫ ω, stoppedValue F τ ω ∂μ ≤ 1) ∧
    (∀ τ : Ω → WithTop ℕ, IsStoppingTime 𝒢 τ → (∀ᵐ ω ∂μ, τ ω ≠ ⊤) →
      ∫⁻ ω, ENNReal.ofReal (stoppedValue F τ ω) ∂μ ≤ 1) := by
  have hFi : ∀ t, Integrable (F t) μ := fun t => by
    refine (hsup.integrable t).mono' ((hFsm t).mono (𝒢.le _)).aestronglyMeasurable ?_
    filter_upwards [hFN t] with ω hω
    rwa [Real.norm_eq_abs, abs_of_nonneg (hF0 t ω)]
  have hbounded : ∀ τ : Ω → WithTop ℕ, IsStoppingTime 𝒢 τ → (∃ n : ℕ, ∀ ω, τ ω ≤ n) →
      Integrable (stoppedValue F τ) μ ∧ ∫ ω, stoppedValue F τ ω ∂μ ≤ 1 := by
    rintro τ hτ ⟨n, hn⟩
    have hiF : Integrable (stoppedValue F τ) μ := integrable_stoppedValue ℕ hτ hFi hn
    have hiN : Integrable (stoppedValue N τ) μ :=
      integrable_stoppedValue ℕ hτ hsup.integrable hn
    refine ⟨hiF, ?_⟩
    have h1 : ∫ ω, stoppedValue F τ ω ∂μ ≤ ∫ ω, stoppedValue N τ ω ∂μ := by
      refine integral_mono_ae hiF hiN ?_
      filter_upwards [ae_all_iff.2 hFN] with ω hω
      exact hω _
    have h2 := hsup.neg.expected_stoppedValue_mono (isStoppingTime_const 𝒢 0) hτ
      (fun ω => zero_le (a := τ ω)) hn
    have h3 : ∫ ω, -N 0 ω ∂μ ≤ ∫ ω, -stoppedValue N τ ω ∂μ := h2
    rw [integral_neg, integral_neg, neg_le_neg_iff] at h3
    exact h1.trans (h3.trans hN1)
  refine ⟨hbounded, fun τ hτ hfin => ?_⟩
  set τn : ℕ → Ω → WithTop ℕ := fun n ω => min (τ ω) (n : WithTop ℕ) with hτn
  have hτns : ∀ n, IsStoppingTime 𝒢 (τn n) := fun n => hτ.min_const n
  have hb := fun n => hbounded (τn n) (hτns n) ⟨n, fun ω => min_le_right _ _⟩
  have hlim : ∀ᵐ ω ∂μ, ENNReal.ofReal (stoppedValue F τ ω)
      = liminf (fun n => ENNReal.ofReal (stoppedValue F (τn n) ω)) atTop := by
    filter_upwards [hfin] with ω hω
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 hω
    refine (Tendsto.liminf_eq ?_).symm
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    have : τn n ω = τ ω := by
      simp only [hτn, ← hm]
      exact min_eq_left (WithTop.coe_le_coe.2 hn)
    simp only [stoppedValue, this]
  rw [lintegral_congr_ae hlim]
  refine (lintegral_liminf_le' fun n => (hb n).1.aemeasurable.ennreal_ofReal).trans ?_
  refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal (hb n).1 (Eventually.of_forall fun ω => hF0 _ _)]
  exact ENNReal.ofReal_le_one.2 (hb n).2

/-! ## Theorem 2 -/

/-- `F_t` depends only on the scores settled by time `t` (those `X_i`, `i ≥ 1`, with
`i + h - 1 ≤ t`). -/
theorem Fproc_settled (h : ℕ) (hh : 1 ≤ h) (v : ℝ) (L : ℕ) (hLh : h ≤ L) (η lam : ℝ) (t : ℕ)
    (x y : ℕ → ℝ) (hxy : ∀ i, 1 ≤ i → i + h - 1 ≤ t → x i = y i) :
    Fproc h v L η lam t x = Fproc h v L η lam t y := by
  set K := (t - (h - 1)) / L with hK
  have hKt : ∀ i, 1 ≤ i → i ≤ K * L → i + h - 1 ≤ t := by
    intro i h1 h2
    have := Nat.div_mul_le_self (t - (h - 1)) L
    rw [← hK] at this
    omega
  have hsum : ∑ i ∈ Icc 1 (K * L), x i = ∑ i ∈ Icc 1 (K * L), y i :=
    sum_congr rfl fun i hi => hxy i (mem_Icc.1 hi).1 (hKt i (mem_Icc.1 hi).1 (mem_Icc.1 hi).2)
  have hQ : ∑ k ∈ range K, Qb h v L (k * L) x = ∑ k ∈ range K, Qb h v L (k * L) y := by
    refine sum_congr rfl fun k hk => ?_
    unfold Qb
    congr 1
    refine sum_congr rfl fun s hs => ?_
    unfold Zs
    congr 1
    refine sum_congr rfl fun m _ => ?_
    unfold pad
    split_ifs with h0
    · rfl
    have hkK := Nat.mul_le_mul_right L (Nat.succ_le_of_lt (mem_range.1 hk))
    rw [Nat.succ_mul] at hkK
    have hs' := (mem_Ioc.1 hs).2
    rw [hxy (s - m) (by omega) (hKt _ (by omega) (by omega))]
  unfold Fproc
  rw [← hK, hsum, hQ]

/-- `F_t` is a measurable function of the score sequence. -/
theorem Fproc_measurable (h : ℕ) (v : ℝ) (L : ℕ) (η lam : ℝ) (t : ℕ) :
    Measurable (Fproc h v L η lam t) := by
  have hp : ∀ j, Measurable fun x : ℕ → ℝ => pad x j := fun j => by
    unfold pad
    split_ifs
    exacts [measurable_const, measurable_pi_apply j]
  unfold Fproc Qb Zs
  fun_prop

/-- **Theorem 2**: under every law of the weak null, `F` is an e-process. For every probability
space, filtration and scores: `F ≥ 0`; `F_t` is `G_t`-measurable; there is a nonnegative
supermartingale `N ≥ F` with `E N_0 ≤ 1`; `E F_τ ≤ 1` for bounded stopping times and for
almost surely finite ones. -/
theorem theorem2_eprocess
    (h L : ℕ) (hh : 1 ≤ h) (hLh : h ≤ L) (v η lam : ℝ) (hη : 0 < η) (hlam : 0 < lam)
    (hC : CondC h v L η lam)
    {Ω : Type u} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (𝒢 : Filtration ℕ m0) (X : ℕ → Ω → ℝ)
    (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i))
    (hbd : ∀ i, 1 ≤ i → ∀ᵐ ω ∂μ, |X i ω| ≤ v)
    (hnull : ∀ n, ∀ᵐ ω ∂μ, ∑ i ∈ Icc 1 n, (μ[X i | 𝒢 (i - 1)]) ω ≤ 0)
    (F : ℕ → Ω → ℝ) (hF : F = fun t ω => Fproc h v L η lam t (fun i => X i ω)) :
    (∀ t ω, 0 ≤ F t ω) ∧
    (∀ t, StronglyMeasurable[𝒢 t] (F t)) ∧
    (∃ N : ℕ → Ω → ℝ, Supermartingale N 𝒢 μ ∧ (∀ t, 0 ≤ᵐ[μ] N t) ∧ ∫ ω, N 0 ω ∂μ ≤ 1 ∧
      ∀ t, F t ≤ᵐ[μ] N t) ∧
    (∀ τ : Ω → WithTop ℕ, IsStoppingTime 𝒢 τ → (∃ n : ℕ, ∀ ω, τ ω ≤ n) →
      Integrable (stoppedValue F τ) μ ∧ ∫ ω, stoppedValue F τ ω ∂μ ≤ 1) ∧
    (∀ τ : Ω → WithTop ℕ, IsStoppingTime 𝒢 τ → (∀ᵐ ω ∂μ, τ ω ≠ ⊤) →
      ∫⁻ ω, ENNReal.ofReal (stoppedValue F τ ω) ∂μ ≤ 1) := by
  have hv : 0 ≤ v := by
    obtain ⟨ω, hω⟩ := (hbd 1 le_rfl).exists
    exact (abs_nonneg _).trans hω
  have hF0 : ∀ t ω, 0 ≤ F t ω := fun t ω => by rw [hF]; exact (Real.exp_pos _).le
  have hFsm : ∀ t, StronglyMeasurable[𝒢 t] (F t) := by
    intro t
    -- replace the unsettled scores by `0`
    set x' : Ω → ℕ → ℝ := fun ω i => if 1 ≤ i ∧ i + h - 1 ≤ t then X i ω else 0 with hx'
    have e : F t = fun ω => Fproc h v L η lam t (x' ω) := by
      rw [hF]; funext ω
      exact Fproc_settled h hh v L hLh η lam t _ _ fun i h1 h2 => by
        simp only [hx']; rw [ite_eq_left (And.intro h1 h2)]
    have hm : Measurable[𝒢 t] x' := by
      refine @measurable_pi_lambda _ _ _ (𝒢 t) _ _ fun i => ?_
      by_cases hc : 1 ≤ i ∧ i + h - 1 ≤ t
      · simp only [hx', ite_eq_left hc]
        exact ((hX i hc.1).mono (𝒢.mono hc.2)).measurable
      · simp only [hx', ite_eq_right hc]
        exact measurable_const
    rw [e]
    exact ((Fproc_measurable h v L η lam t).comp hm).stronglyMeasurable
  set N := Nproc μ 𝒢 h X v L η lam with hN
  have hsup : Supermartingale N 𝒢 μ := Nproc_supermartingale hh hv hLh hη hlam hC hX hbd
  have hN0 : ∀ t, 0 ≤ᵐ[μ] N t := by
    intro t
    have : 0 ≤ᵐ[μ] μ[eb μ 𝒢 h X v L η lam (t / L * L) | 𝒢 t] :=
      condExp_nonneg (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    filter_upwards [this] with ω hω
    exact mul_nonneg (prod_nonneg fun _ _ => (Real.exp_pos _).le) hω
  have hN1 : ∫ ω, N 0 ω ∂μ ≤ 1 := by
    have e : N 0 = μ[eb μ 𝒢 h X v L η lam 0 | 𝒢 0] := by
      funext ω; simp [hN, Nproc]
    rw [e]
    have h1 : μ[eb μ 𝒢 h X v L η lam 0 | 𝒢 0] ≤ᵐ[μ] fun _ => (1 : ℝ) :=
      lemma_block hh hv hLh hη hlam hC hX hbd 0
    refine (integral_mono_ae integrable_condExp (integrable_const (1 : ℝ)) h1).trans_eq (by simp)
  have hFN : ∀ t, F t ≤ᵐ[μ] N t := fun t => by
    rw [hF]; exact Fproc_le_Nproc hh hv hLh hη hlam hX hbd hnull t
  have hst := eprocess_stopping hsup hF0 hFsm hFN hN1
  exact ⟨hF0, hFsm, ⟨N, hsup, hN0, hN1, hFN⟩, hst.1, hst.2⟩

/-! ## The e-process without blocks (section 5 of the referee report) -/

/-- `psi(x) = -log(1-x) - x`. -/
noncomputable def psi (x : ℝ) : ℝ := -Real.log (1 - x) - x

/-- `y0 = 2 lambda A v (A + lambda kappa h A v)`. -/
noncomputable def y0 (h : ℕ) (v η lam : ℝ) : ℝ :=
  2 * lam * Ah h * v * (Ah h + lam * kap h η * h * Ah h * v)

/-- Condition (C'). (If `v = 0` then `y0 = 0` and the left side is `0`.) -/
def CondC' (h : ℕ) (v η lam : ℝ) : Prop :=
  (1 + lam * kap h η * Real.sqrt h * Ah h * v / Real.sqrt (Gh h)) ^ 2
      * (psi (y0 h v η lam) / (y0 h v η lam) ^ 2)
    ≤ (1 + η) / 2

/-- The process without blocks, a fixed functional of the score sequence. `n = t-(h-1)` in
natural subtraction is the number of settled scores. -/
noncomputable def F2 (h : ℕ) (v η lam : ℝ) (t : ℕ) (x : ℕ → ℝ) : ℝ :=
  Real.exp (lam * ∑ i ∈ Icc 1 (t - (h - 1)), x i - lam * ((h : ℝ) - 1) * v
    - lam ^ 2 * kap h η / 2 *
      (∑ s ∈ Icc 1 (t - (h - 1)), (Zs h coef x s) ^ 2 + ((h : ℝ) - 1) * (Ah h * v) ^ 2))

lemma psi_series {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ => x ^ (n + 2) / ((n : ℝ) + 2)) (psi x) := by
  have H := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rwa [abs_of_nonneg hx0])
  have H' := (hasSum_nat_add_iff' 1).2 H
  have e : -Real.log (1 - x) - ∑ i ∈ range 1, x ^ (i + 1) / ((i : ℝ) + 1) = psi x := by
    simp [psi]
  rw [e] at H'
  refine H'.congr_fun fun n => ?_
  push_cast; ring

lemma psi_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : psi x ≤ x ^ 2 / (2 * (1 - x)) := by
  have h2 := (hasSum_geometric_of_lt_one hx0 hx1).mul_left (x ^ 2 / 2)
  have : x ^ 2 / 2 * (1 - x)⁻¹ = x ^ 2 / (2 * (1 - x)) := by
    have : 1 - x ≠ 0 := by linarith
    field_simp
  rw [← this]
  refine hasSum_le (fun n => ?_) (psi_series hx0 hx1) h2
  rw [pow_add, div_mul_eq_mul_div, mul_comm (x ^ n)]
  gcongr
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Fan's inequality. -/
lemma fan {y c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hy : |y| ≤ c) :
    Real.exp (y - y ^ 2 * (psi c / c ^ 2)) ≤ 1 + y := by
  have hy' := abs_le.1 hy
  have h1y : 0 < 1 + y := by linarith
  rw [← Real.le_log_iff_exp_le h1y]
  have hhalf : 1 / 2 ≤ psi c / c ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have := le_hasSum (psi_series hc0.le hc1) 0 fun n _ => by positivity
    simp at this
    linarith
  rcases le_or_gt 0 y with h0 | h0
  · have h2 := Real.le_log_one_add_of_nonneg h0
    have h3 : y - y ^ 2 / 2 ≤ 2 * y / (y + 2) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [pow_nonneg h0 3]
    nlinarith [mul_le_mul_of_nonneg_left hhalf (sq_nonneg y)]
  · set x := -y with hx
    have hx0 : 0 ≤ x := by linarith
    have hxc : x ≤ c := by linarith
    have hx1 : x < 1 := lt_of_le_of_lt hxc hc1
    have key : psi x ≤ x ^ 2 * (psi c / c ^ 2) := by
      have h2 := (psi_series hc0.le hc1).mul_left (x ^ 2 / c ^ 2)
      have e : x ^ 2 / c ^ 2 * psi c = x ^ 2 * (psi c / c ^ 2) := by ring
      rw [← e]
      refine hasSum_le (fun n => ?_) (psi_series hx0 hx1) h2
      have e2 : x ^ 2 / c ^ 2 * (c ^ (n + 2) / ((n : ℝ) + 2)) = x ^ 2 * c ^ n / ((n : ℝ) + 2) := by
        rw [pow_add]; field_simp
      rw [e2, pow_add, mul_comm (x ^ n)]
      gcongr
    have e3 : Real.log (1 + y) = y - psi x := by
      unfold psi; rw [hx]; ring_nf
    have e4 : x ^ 2 = y ^ 2 := by rw [hx]; ring
    rw [e3, ← e4]
    linarith

/-- The coefficients satisfy the identity and `G, A` for `h = 2`. -/
lemma Ah_two : Ah 2 = 3 / 2 := by
  simp [Ah, Finset.sum_range_succ, coef_zero, coef_one]; norm_num

lemma Ah_nonneg (h : ℕ) : 0 ≤ Ah h := sum_nonneg fun j _ => coef_nonneg j

/-- All small enough `lambda > 0` satisfy (C') and `y0 < 1`. -/
theorem exists_condC' (h : ℕ) (hh : 1 ≤ h) (v η : ℝ) (hv : 0 ≤ v) (hη : 0 < η) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ lam, 0 < lam → lam < lam0 → y0 h v η lam < 1 ∧ CondC' h v η lam := by
  set B := kap h η * Real.sqrt h * Ah h * v / Real.sqrt (Gh h) with hB
  have hcy : Continuous fun lam => y0 h v η lam := by unfold y0; fun_prop
  have h1 : ∀ᶠ lam in nhds (0 : ℝ), y0 h v η lam < 1 :=
    hcy.continuousAt.eventually_lt continuousAt_const (by simp [y0])
  have h2 : ∀ᶠ lam in nhds (0 : ℝ), (1 + lam * B) ^ 2 < (1 + η) * (1 - y0 h v η lam) := by
    have c1 : Continuous fun lam => (1 + lam * B) ^ 2 := by fun_prop
    have c2 : Continuous fun lam => (1 + η) * (1 - y0 h v η lam) := by fun_prop
    exact c1.continuousAt.eventually_lt c2.continuousAt (by simp [y0, hη])
  obtain ⟨d, hd, H⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  refine ⟨d, hd, fun lam hl0 hl => ?_⟩
  obtain ⟨a1, a2⟩ := H (show dist lam 0 < d by rwa [Real.dist_0_eq_abs, abs_of_pos hl0])
  refine ⟨a1, ?_⟩
  have hA := Ah_nonneg h
  have hk : 0 ≤ kap h η := mul_nonneg (zero_le_one.trans (one_le_Gh hh)) (by linarith)
  have hy00 : 0 ≤ y0 h v η lam := by unfold y0; positivity
  have h1y : 0 < 1 - y0 h v η lam := by linarith
  have hratio : psi (y0 h v η lam) / (y0 h v η lam) ^ 2 ≤ 1 / (2 * (1 - y0 h v η lam)) := by
    rcases hy00.lt_or_eq with hp | hz
    · rw [div_le_iff₀ (by positivity)]
      refine (psi_le hy00 a1).trans_eq ?_
      ring
    · rw [← hz]; norm_num
  have e : lam * kap h η * Real.sqrt h * Ah h * v / Real.sqrt (Gh h) = lam * B := by
    rw [hB]; ring
  unfold CondC'
  rw [e]
  refine (mul_le_mul_of_nonneg_left hratio (sq_nonneg _)).trans ?_
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  nlinarith

section Blockless
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 : Filtration ℕ m0} {h : ℕ} {X : ℕ → Ω → ℝ} {v η lam : ℝ}

/-- `E[Z_s | G_t]`. -/
noncomputable def EZ (μ : Measure Ω) (𝒢 : Filtration ℕ m0) (h : ℕ) (X : ℕ → Ω → ℝ) (t s : ℕ) :
    Ω → ℝ := μ[fun ω => Zs h coef (fun i => X i ω) s | 𝒢 t]

/-- `r_j = E[Z_{t-j} | G_t] - E[Z_{t-j} | G_{t-1}]`. -/
noncomputable def rz (μ : Measure Ω) (𝒢 : Filtration ℕ m0) (h : ℕ) (X : ℕ → Ω → ℝ) (t j : ℕ) :
    Ω → ℝ := fun ω => EZ μ 𝒢 h X t (t - j) ω - EZ μ 𝒢 h X (t - 1) (t - j) ω

/-- **Pointwise identity**: `Delta_t = sum_{j<h} a_j r_j` almost surely. -/
theorem rev_eq_sum_coef (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i))
    (hL : ∀ i, 1 ≤ i → MemLp (X i) 2 μ) (t : ℕ) :
    ∀ᵐ ω ∂μ, rev μ 𝒢 h X t ω = ∑ j ∈ range h, coef j * rz μ 𝒢 h X t j ω := by
  have hlin : ∀ t' s, ∀ᵐ ω ∂μ, EZ μ 𝒢 h X t' s ω
      = ∑ m ∈ range h, coef m * Cx μ 𝒢 X t' (s - m) ω := by
    intro t' s
    have e : (fun ω => Zs h coef (fun i => X i ω) s)
        = ∑ m ∈ range h, coef m • pad X (s - m) := by
      funext ω
      rw [Finset.sum_apply]
      refine sum_congr rfl fun m _ => ?_
      unfold pad; split_ifs <;> rfl
    have H := condExp_finsetSum (μ := μ) (s := range h) (f := fun m => coef m • pad X (s - m))
      (fun m _ => ((pad_memLp hL _).integrable one_le_two).smul _) (𝒢 t')
    have H' := (ae_ball_iff (range h).countable_toSet).2 fun m (_ : m ∈ (range h : Set ℕ)) =>
      condExp_smul (μ := μ) (coef m) (pad X (s - m)) (𝒢 t')
    filter_upwards [H, H'] with ω h1 h2
    unfold EZ
    rw [e, h1, Finset.sum_apply]
    exact sum_congr rfl fun m hm => by rw [h2 m hm]; rfl
  filter_upwards [ae_all_iff.2 fun t' => ae_all_iff.2 (hlin t')] with ω hω
  set D : ℕ → ℝ := fun k => Cx μ 𝒢 X t (t - k) ω - Cx μ 𝒢 X (t - 1) (t - k) ω with hD
  have hDz : ∀ k, h ≤ k → D k = 0 := by
    intro k hk
    have e1 := Cx_settled (μ := μ) hX hL t (t - k) (by omega)
    have e2 := Cx_settled (μ := μ) hX hL (t - 1) (t - k) (by omega)
    simp [hD, e1, e2]
  have hr : ∀ j, rz μ 𝒢 h X t j ω = ∑ m ∈ range h, coef m * D (j + m) := by
    intro j
    unfold rz
    rw [hω t (t - j), hω (t - 1) (t - j), ← sum_sub_distrib]
    refine sum_congr rfl fun m _ => ?_
    simp only [hD, Nat.sub_sub, mul_sub]
  simp only [hr, mul_sum, ← mul_assoc]
  rw [sum_conv (isHalfSeq_coef h) D hDz]
  rfl

/-- `V_t = sum_{s<=t} E[Z_s | G_t]^2`. -/
noncomputable def Vp (μ : Measure Ω) (𝒢 : Filtration ℕ m0) (h : ℕ) (X : ℕ → Ω → ℝ) (t : ℕ) :
    Ω → ℝ := fun ω => ∑ s ∈ Ioc 0 t, (EZ μ 𝒢 h X t s ω) ^ 2

/-- `N_t = exp(lambda sum_{s<=t} Delta_s - lambda^2 kappa V_t / 2)`. -/
noncomputable def N2 (μ : Measure Ω) (𝒢 : Filtration ℕ m0) (h : ℕ) (X : ℕ → Ω → ℝ) (η lam : ℝ)
    (t : ℕ) : Ω → ℝ := fun ω =>
  Real.exp (lam * blockM μ 𝒢 h X 0 t ω - lam ^ 2 * kap h η / 2 * Vp μ 𝒢 h X t ω)

lemma Zs_zero (x : ℕ → ℝ) : Zs h coef x 0 = 0 := by simp [Zs, pad]

lemma EZ_settled (hh : 1 ≤ h) (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i))
    (hL : ∀ i, 1 ≤ i → MemLp (X i) 2 μ) (t s : ℕ) (hs : s ≠ 0 → s + h - 1 ≤ t) :
    EZ μ 𝒢 h X t s = fun ω => Zs h coef (fun i => X i ω) s := by
  refine condExp_of_stronglyMeasurable (𝒢.le t) ?_ ((Zs_memLp hL s).integrable one_le_two)
  by_cases h0 : s = 0
  · simp only [h0, Zs_zero]; exact stronglyMeasurable_const
  · exact Zs_sm hh hX s t (hs h0)

lemma EZ_bdd (hv : 0 ≤ v) (hbd : ∀ i, 1 ≤ i → ∀ᵐ ω ∂μ, |X i ω| ≤ v) :
    ∀ᵐ ω ∂μ, ∀ t s, |EZ μ 𝒢 h X t s ω| ≤ Ah h * v := by
  refine ae_all_iff.2 fun t => ae_all_iff.2 fun s => ae_bdd_abs_condExp_of_ae_bdd_abs ?_
  filter_upwards [Zs_bdd (h := h) hv hbd] with ω hω
  exact abs_le_of_sq_le_sq (hω s) (mul_nonneg (Ah_nonneg h) hv)

/-- The increment of `V` dominates `sum_{j<h} (2 z_j r_j + r_j^2)`. -/
lemma Vp_increment (hh : 1 ≤ h) (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i))
    (hL : ∀ i, 1 ≤ i → MemLp (X i) 2 μ) (t : ℕ) (ω : Ω) :
    ∑ j ∈ range h, (2 * EZ μ 𝒢 h X t (t + 1 - j) ω * rz μ 𝒢 h X (t + 1) j ω
        + rz μ 𝒢 h X (t + 1) j ω ^ 2)
      ≤ Vp μ 𝒢 h X (t + 1) ω - Vp μ 𝒢 h X t ω := by
  set d : ℕ → ℝ := fun s => EZ μ 𝒢 h X (t + 1) s ω ^ 2 - EZ μ 𝒢 h X t s ω ^ 2 with hd
  have hd0 : d 0 = 0 := by
    have e1 := EZ_settled (μ := μ) hh hX hL (t + 1) 0 (by simp)
    have e2 := EZ_settled (μ := μ) hh hX hL t 0 (by simp)
    simp [hd, e1, e2]
  have hsum : ∑ j ∈ range h, d (t + 1 - j) = ∑ s ∈ Ioc 0 (t + 1), d s := by
    refine sum_bij_ne_zero (fun j _ _ => t + 1 - j) ?_ ?_ ?_ ?_
    · intro j _ hne
      have : t + 1 - j ≠ 0 := fun hc => hne (by rw [hc, hd0])
      rw [mem_Ioc]; omega
    · intro j₁ _ h₁ j₂ _ h₂ heq
      have n1 : t + 1 - j₁ ≠ 0 := fun hc => h₁ (by rw [hc, hd0])
      have n2 : t + 1 - j₂ ≠ 0 := fun hc => h₂ (by rw [hc, hd0])
      omega
    · intro s hs hne
      have hs' := mem_Ioc.1 hs
      have hsi : t + 1 - (t + 1 - s) = s := by omega
      refine ⟨t + 1 - s, ?_, ?_, hsi⟩
      · rw [mem_range]
        by_contra hc
        apply hne
        have e1 := EZ_settled (μ := μ) hh hX hL (t + 1) s (by omega)
        have e2 := EZ_settled (μ := μ) hh hX hL t s (by omega)
        simp [hd, e1, e2]
      · rwa [hsi]
    · intro j _ _; rfl
  have hterm : ∀ j, 2 * EZ μ 𝒢 h X t (t + 1 - j) ω * rz μ 𝒢 h X (t + 1) j ω
      + rz μ 𝒢 h X (t + 1) j ω ^ 2 = d (t + 1 - j) := by
    intro j
    simp only [rz, hd, Nat.add_sub_cancel]; ring
  simp only [hterm]
  rw [hsum]
  simp only [hd, sum_sub_distrib]
  have htop := sum_Ioc_succ_top (Nat.zero_le t) (fun s => EZ μ 𝒢 h X t s ω ^ 2)
  unfold Vp
  linarith [sq_nonneg (EZ μ 𝒢 h X t (t + 1) ω)]

lemma N2_sm (t : ℕ) : StronglyMeasurable[𝒢 t] (N2 μ 𝒢 h X η lam t) := by
  have h1 : StronglyMeasurable[𝒢 t] (fun ω => lam * blockM μ 𝒢 h X 0 t ω) := by
    have := blockM_sm (μ := μ) (𝒢 := 𝒢) (h := h) (X := X) 0 t
    rw [zero_add] at this
    exact this.const_mul _
  have h2 : StronglyMeasurable[𝒢 t] (fun ω => Vp μ 𝒢 h X t ω) :=
    Finset.stronglyMeasurable_fun_sum _ fun s _ => stronglyMeasurable_condExp.pow 2
  exact Real.continuous_exp.comp_stronglyMeasurable
    (h1.sub (h2.const_mul (lam ^ 2 * kap h η / 2)))

lemma N2_integrable (hh : 1 ≤ h) (hv : 0 ≤ v) (hη : 0 < η) (hlam : 0 < lam)
    (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i))
    (hbd : ∀ i, 1 ≤ i → ∀ᵐ ω ∂μ, |X i ω| ≤ v) (t : ℕ) :
    Integrable (N2 μ 𝒢 h X η lam t) μ := by
  refine Integrable.of_bound ((N2_sm t).mono (𝒢.le _)).aestronglyMeasurable
    (Real.exp (lam * mbar h v t)) ?_
  filter_upwards [blockM_bdd hh hv hX hbd 0 t] with ω hω
  rw [N2, Real.norm_eq_abs, Real.abs_exp]
  refine Real.exp_le_exp.2 ?_
  have h1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hω) hlam.le
  have h2 : 0 ≤ lam ^ 2 * kap h η / 2 * Vp μ 𝒢 h X t ω := by
    have := kap_nonneg (h := h) hh hη
    have : 0 ≤ Vp μ 𝒢 h X t ω := sum_nonneg fun _ _ => sq_nonneg _
    positivity
  linarith

lemma N2_supermartingale (hh : 1 ≤ h) (hv : 0 ≤ v) (hη : 0 < η) (hlam : 0 < lam)
    (hy : y0 h v η lam < 1) (hC : CondC' h v η lam)
    (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i))
    (hbd : ∀ i, 1 ≤ i → ∀ᵐ ω ∂μ, |X i ω| ≤ v) :
    Supermartingale (N2 μ 𝒢 h X η lam) 𝒢 μ := by
  have hL := score_memLp hX hbd
  have hNi := N2_integrable (η := η) (lam := lam) hh hv hη hlam hX hbd
  refine supermartingale_nat (fun t => N2_sm t) hNi fun t => ?_
  set k := kap h η with hk
  have hk0 : 0 ≤ k := kap_nonneg hh hη
  have hA : 0 ≤ Ah h := Ah_nonneg h
  have hG : 0 < Gh h := lt_of_lt_of_le one_pos (one_le_Gh hh)
  set A := Ah h with hAdef
  set c : ℕ → Ω → ℝ := fun j ω => lam * coef j - lam ^ 2 * k * EZ μ 𝒢 h X t (t + 1 - j) ω with hc
  set r : ℕ → Ω → ℝ := fun j => rz μ 𝒢 h X (t + 1) j with hr
  have hri : ∀ j, Integrable (r j) μ := fun j => integrable_condExp.sub integrable_condExp
  have hr0 : ∀ j, μ[r j | 𝒢 t] =ᵐ[μ] 0 := by
    intro j
    have e : r j = EZ μ 𝒢 h X (t + 1) (t + 1 - j) - EZ μ 𝒢 h X t (t + 1 - j) := rfl
    have h1 : μ[EZ μ 𝒢 h X (t + 1) (t + 1 - j) | 𝒢 t] =ᵐ[μ] EZ μ 𝒢 h X t (t + 1 - j) :=
      condExp_condExp_of_le (𝒢.mono (Nat.le_succ t)) (𝒢.le _)
    have h2 : μ[EZ μ 𝒢 h X t (t + 1 - j) | 𝒢 t] = EZ μ 𝒢 h X t (t + 1 - j) :=
      condExp_of_stronglyMeasurable (𝒢.le _) stronglyMeasurable_condExp integrable_condExp
    have h3 := condExp_sub (μ := μ)
      (show Integrable (EZ μ 𝒢 h X (t + 1) (t + 1 - j)) μ from integrable_condExp)
      (show Integrable (EZ μ 𝒢 h X t (t + 1 - j)) μ from integrable_condExp) (𝒢 t)
    rw [e]
    filter_upwards [h1, h3] with ω a1 a3
    rw [a3, Pi.sub_apply, a1, h2, sub_self, Pi.zero_apply]
  have hcsm : ∀ j, StronglyMeasurable[𝒢 t] (c j) := fun j =>
    stronglyMeasurable_const.sub (stronglyMeasurable_condExp.const_mul _)
  -- `N_t c_j` is bounded and `G_t`-measurable
  set f : ℕ → Ω → ℝ := fun j => N2 μ 𝒢 h X η lam t * c j with hf
  have hfsm : ∀ j, StronglyMeasurable[𝒢 t] (f j) := fun j => (N2_sm t).mul (hcsm j)
  have hfr : ∀ j, Integrable (f j * r j) μ := by
    intro j
    have h1 : Integrable (c j * r j) μ := by
      refine (hri j).bdd_mul (c := |lam * coef j| + lam ^ 2 * k * (A * v))
        ((hcsm j).mono (𝒢.le _)).aestronglyMeasurable ?_
      filter_upwards [EZ_bdd (𝒢 := 𝒢) (h := h) hv hbd] with ω hω
      rw [Real.norm_eq_abs]
      change |lam * coef j - lam ^ 2 * k * EZ μ 𝒢 h X t (t + 1 - j) ω| ≤ _
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_nonneg (show 0 ≤ lam ^ 2 * k by positivity)]
      exact mul_le_mul_of_nonneg_left (hω _ _) (by positivity)
    have h2 : Integrable (N2 μ 𝒢 h X η lam t * (c j * r j)) μ := by
      refine h1.bdd_mul (c := Real.exp (lam * mbar h v t))
        ((N2_sm t).mono (𝒢.le _)).aestronglyMeasurable ?_
      filter_upwards [blockM_bdd hh hv hX hbd 0 t] with ω hω
      refine (Real.norm_eq_abs _).le.trans
        ((Real.abs_exp _).le.trans (Real.exp_le_exp.2 ?_))
      have a1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hω) hlam.le
      have a2 : 0 ≤ lam ^ 2 * kap h η / 2 * Vp μ 𝒢 h X t ω := by
        have : 0 ≤ Vp μ 𝒢 h X t ω := sum_nonneg fun _ _ => sq_nonneg _
        rw [← hk]; positivity
      linarith
    rw [hf]; simpa only [mul_assoc] using h2
  -- pointwise step
  have hstep : N2 μ 𝒢 h X η lam (t + 1)
      ≤ᵐ[μ] N2 μ 𝒢 h X η lam t + ∑ j ∈ range h, f j * r j := by
    filter_upwards [EZ_bdd (𝒢 := 𝒢) (h := h) hv hbd, rev_eq_sum_coef (𝒢 := 𝒢) hX hL (t + 1)]
      with ω hE hrev
    set y := ∑ j ∈ range h, c j ω * r j ω with hydef
    set R := ∑ j ∈ range h, r j ω ^ 2 with hR
    have hR0 : 0 ≤ R := sum_nonneg fun _ _ => sq_nonneg _
    have hrb : ∀ j, |r j ω| ≤ 2 * (A * v) := fun j => by
      refine (abs_sub _ _).trans ?_
      have a1 := hE (t + 1) (t + 1 - j)
      have a2 := hE t (t + 1 - j)
      simp only [Nat.add_sub_cancel]
      linarith
    have hcb : ∀ j, |c j ω| ≤ lam * coef j + lam ^ 2 * k * (A * v) := fun j => by
      change |lam * coef j - lam ^ 2 * k * EZ μ 𝒢 h X t (t + 1 - j) ω| ≤ _
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (mul_nonneg hlam.le (coef_nonneg j))]
      · rw [abs_mul, abs_of_nonneg (show 0 ≤ lam ^ 2 * k by positivity)]
        exact mul_le_mul_of_nonneg_left (hE _ _) (by positivity)
    have hyb : |y| ≤ y0 h v η lam := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ j ∈ range h, |c j ω * r j ω|
          ≤ (lam * coef j + lam ^ 2 * k * (A * v)) * (2 * (A * v)) := fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (hcb j) (hrb j) (abs_nonneg _)
          (add_nonneg (mul_nonneg hlam.le (coef_nonneg j)) (by positivity))
      refine (sum_le_sum this).trans_eq ?_
      rw [← sum_mul, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      have : ∑ j ∈ range h, coef j = A := rfl
      rw [this, y0, ← hAdef, ← hk]; ring
    -- `y^2 <= |c|^2 |r|^2`
    set B := lam * k * Real.sqrt h * A * v / Real.sqrt (Gh h) with hB
    have hy2 : y ^ 2 ≤ lam ^ 2 * Gh h * (1 + B) ^ 2 * R := by
      have hcs : y ^ 2 ≤ (∑ j ∈ range h, c j ω ^ 2) * R :=
        sum_mul_sq_le_sq_mul_sq (range h) (fun j => c j ω) (fun j => r j ω)
      refine hcs.trans (mul_le_mul_of_nonneg_right ?_ hR0)
      set p := lam ^ 2 * k * (A * v) with hp
      have hp0 : 0 ≤ p := by positivity
      have h1 : ∑ j ∈ range h, c j ω ^ 2 ≤ ∑ j ∈ range h, (lam * coef j + p) ^ 2 := by
        refine sum_le_sum fun j _ => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcb j) 2
      have hsG : 0 < Real.sqrt (Gh h) := Real.sqrt_pos.2 hG
      have hsG2 : Real.sqrt (Gh h) ^ 2 = Gh h := Real.sq_sqrt hG.le
      have hsh2 : Real.sqrt h ^ 2 = h := Real.sq_sqrt (Nat.cast_nonneg _)
      have hGsum : ∑ j ∈ range h, coef j ^ 2 = Gh h := rfl
      have hAG : A ≤ Real.sqrt h * Real.sqrt (Gh h) := by
        have := sum_mul_sq_le_sq_mul_sq (range h) (fun _ => (1 : ℝ)) coef
        simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at this
        rw [hGsum] at this
        refine (pow_le_pow_iff_left₀ hA (by positivity) two_ne_zero).1 ?_
        rw [mul_pow, hsh2, hsG2]
        exact this
      have h2 : ∑ j ∈ range h, (lam * coef j + p) ^ 2
          = lam ^ 2 * Gh h + 2 * lam * p * A + h * p ^ 2 := by
        have e : ∀ j, (lam * coef j + p) ^ 2
            = lam ^ 2 * coef j ^ 2 + 2 * lam * p * coef j + p ^ 2 := fun j => by ring
        simp only [e, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
        rfl
      have h3 : lam ^ 2 * Gh h * (1 + B) ^ 2
          = (lam * Real.sqrt (Gh h) + Real.sqrt h * p) ^ 2 := by
        have : lam * Real.sqrt (Gh h) * (1 + B) = lam * Real.sqrt (Gh h) + Real.sqrt h * p := by
          rw [hB, hp]; field_simp
        rw [← this, mul_pow, mul_pow, hsG2]
      refine h1.trans ?_
      rw [h2, h3]
      have h4 := mul_le_mul_of_nonneg_left hAG (show 0 ≤ 2 * lam * p by positivity)
      have e : (lam * Real.sqrt (Gh h) + Real.sqrt h * p) ^ 2
          = lam ^ 2 * Real.sqrt (Gh h) ^ 2 + 2 * lam * p * (Real.sqrt h * Real.sqrt (Gh h))
            + Real.sqrt h ^ 2 * p ^ 2 := by ring
      rw [e, hsG2, hsh2]
      linarith
    have hfan : Real.exp (y - lam ^ 2 * k / 2 * R) ≤ 1 + y := by
      have hy00 : 0 ≤ y0 h v η lam := (abs_nonneg _).trans hyb
      rcases hy00.lt_or_eq with hp | hz
      · refine le_trans (Real.exp_le_exp.2 ?_) (fan hp hy hyb)
        set q := psi (y0 h v η lam) / (y0 h v η lam) ^ 2 with hq
        have hq0 : 0 ≤ q := by
          have : 0 ≤ psi (y0 h v η lam) :=
            (psi_series hp.le hy).nonneg fun n => by positivity
          positivity
        have h1 := mul_le_mul_of_nonneg_right hy2 hq0
        have h2 : (1 + B) ^ 2 * q ≤ (1 + η) / 2 := hC
        have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ lam ^ 2 * Gh h * R by positivity)
        have e : lam ^ 2 * Gh h * R * ((1 + η) / 2) = lam ^ 2 * k / 2 * R := by
          rw [hk, kap]; ring
        nlinarith [h1, h3, e]
      · have hy0' : y = 0 := abs_nonpos_iff.1 (hz ▸ hyb)
        rw [hy0', zero_sub, add_zero]
        exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have hinc : lam * rev μ 𝒢 h X (t + 1) ω
        - lam ^ 2 * k / 2 * (Vp μ 𝒢 h X (t + 1) ω - Vp μ 𝒢 h X t ω)
        ≤ y - lam ^ 2 * k / 2 * R := by
      have hV := Vp_increment (μ := μ) hh hX hL t ω
      have h1 := mul_le_mul_of_nonneg_left hV (show 0 ≤ lam ^ 2 * k / 2 by positivity)
      have e : lam * rev μ 𝒢 h X (t + 1) ω - lam ^ 2 * k / 2 *
          ∑ j ∈ range h, (2 * EZ μ 𝒢 h X t (t + 1 - j) ω * rz μ 𝒢 h X (t + 1) j ω
            + rz μ 𝒢 h X (t + 1) j ω ^ 2) = y - lam ^ 2 * k / 2 * R := by
        rw [hrev, hydef, hR, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun j _ => ?_
        simp only [hc, hr]; ring
      linarith
    have hM : blockM μ 𝒢 h X 0 (t + 1) ω
        = blockM μ 𝒢 h X 0 t ω + rev μ 𝒢 h X (t + 1) ω := by
      unfold blockM
      rw [zero_add, zero_add, sum_Ioc_succ_top (Nat.zero_le t)]
    have hN : N2 μ 𝒢 h X η lam (t + 1) ω = N2 μ 𝒢 h X η lam t ω *
        Real.exp (lam * rev μ 𝒢 h X (t + 1) ω
          - lam ^ 2 * k / 2 * (Vp μ 𝒢 h X (t + 1) ω - Vp μ 𝒢 h X t ω)) := by
      unfold N2
      rw [← Real.exp_add, hM, ← hk]
      congr 1; ring
    have hsum : (∑ j ∈ range h, f j * r j) ω = N2 μ 𝒢 h X η lam t ω * y := by
      rw [Finset.sum_apply, hydef, mul_sum]
      exact sum_congr rfl fun j _ => by simp only [hf, Pi.mul_apply, mul_assoc]
    rw [Pi.add_apply, hsum, hN]
    have h9 := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 hinc).trans hfan)
      (show 0 ≤ N2 μ 𝒢 h X η lam t ω from (Real.exp_pos _).le)
    linarith
  have hsumi : Integrable (∑ j ∈ range h, f j * r j) μ := integrable_finsetSum' _ fun j _ => hfr j
  have h1 := condExp_mono (m := 𝒢 t) (hNi (t + 1)) ((hNi t).add hsumi) hstep
  have h2 := condExp_add (hNi t) hsumi (𝒢 t)
  have h3 : μ[N2 μ 𝒢 h X η lam t | 𝒢 t] = N2 μ 𝒢 h X η lam t :=
    condExp_of_stronglyMeasurable (𝒢.le _) (N2_sm t) (hNi t)
  have h4 := condExp_finsetSum (μ := μ) (s := range h) (f := fun j => f j * r j)
    (fun j _ => hfr j) (𝒢 t)
  have h5 : ∀ᵐ ω ∂μ, ∀ j ∈ (range h : Set ℕ), (μ[f j * r j | 𝒢 t]) ω = 0 := by
    refine (ae_ball_iff (range h).countable_toSet).2 fun j _ => ?_
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hfsm j) (hfr j) (hri j), hr0 j]
      with ω a1 a2
    rw [a1, Pi.mul_apply, a2, Pi.zero_apply, mul_zero]
  filter_upwards [h1, h2, h4, h5] with ω a1 a2 a4 a5
  rw [a2, Pi.add_apply, h3, a4, Finset.sum_apply, sum_eq_zero fun j hj => a5 j hj, add_zero] at a1
  exact a1

lemma F2_le_N2 (hh : 1 ≤ h) (hv : 0 ≤ v) (hη : 0 < η) (hlam : 0 < lam)
    (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i))
    (hbd : ∀ i, 1 ≤ i → ∀ᵐ ω ∂μ, |X i ω| ≤ v)
    (hnull : ∀ n, ∀ᵐ ω ∂μ, ∑ i ∈ Icc 1 n, (μ[X i | 𝒢 (i - 1)]) ω ≤ 0) (t : ℕ) :
    (fun ω => F2 h v η lam t (fun i => X i ω)) ≤ᵐ[μ] N2 μ 𝒢 h X η lam t := by
  have hL := score_memLp hX hbd
  filter_upwards [Cx_bdd (𝒢 := 𝒢) hv hbd, ae_all_iff.2 (pad_bdd hv hbd),
    EZ_bdd (𝒢 := 𝒢) (h := h) hv hbd, hnull t] with ω h3 h4 hE h5
  set n := t - (h - 1) with hn
  have hnt : n ≤ t := Nat.sub_le _ _
  have hcard : (((Ioc n t).card : ℕ) : ℝ) ≤ (h : ℝ) - 1 := by
    have : (Ioc n t).card + 1 ≤ h := by rw [Nat.card_Ioc]; omega
    have : ((Ioc n t).card : ℝ) + 1 ≤ h := by exact_mod_cast this
    linarith
  have hsplit : ∀ g : ℕ → ℝ, ∑ i ∈ Ioc 0 t, g i = ∑ i ∈ Ioc 0 n, g i + ∑ i ∈ Ioc n t, g i :=
    fun g => (sum_Ioc_consecutive g (Nat.zero_le _) hnt).symm
  have hIcc : Icc 1 n = Ioc 0 n := by
    ext i; simp only [mem_Icc, mem_Ioc]; omega
  have hIcct : Icc 1 t = Ioc 0 t := by
    ext i; simp only [mem_Icc, mem_Ioc]; omega
  have hsettled : ∀ i ∈ Ioc 0 n, i + h - 1 ≤ t := fun i hi => by
    have := mem_Ioc.1 hi; omega
  have hM : (∑ i ∈ Icc 1 n, X i ω) - ((h : ℝ) - 1) * v ≤ blockM μ 𝒢 h X 0 t ω := by
    rw [blockM_eq hX hL, zero_add]
    have e : ∑ i ∈ Icc 1 t, (Cx μ 𝒢 X t i ω - Cx μ 𝒢 X (max 0 (i - 1)) i ω)
        = ∑ i ∈ Ioc 0 t, Cx μ 𝒢 X t i ω - ∑ i ∈ Icc 1 t, (μ[X i | 𝒢 (i - 1)]) ω := by
      rw [sum_sub_distrib, hIcct]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      have hi0 : i ≠ 0 := by have := (mem_Ioc.1 hi).1; omega
      rw [Nat.zero_max]
      simp [Cx, pad, hi0]
    have e1 : ∑ i ∈ Ioc 0 n, Cx μ 𝒢 X t i ω = ∑ i ∈ Icc 1 n, X i ω := by
      rw [hIcc]
      refine sum_congr rfl fun i hi => ?_
      have hi0 : i ≠ 0 := by have := (mem_Ioc.1 hi).1; omega
      rw [Cx_settled hX hL t i fun _ => hsettled i hi]
      simp [pad, hi0]
    have e2 : -(((h : ℝ) - 1) * v) ≤ ∑ i ∈ Ioc n t, Cx μ 𝒢 X t i ω := by
      have := card_nsmul_le_sum (Ioc n t) (fun i => Cx μ 𝒢 X t i ω) (-v)
        fun i _ => (abs_le.1 (h3 t i)).1
      rw [nsmul_eq_mul] at this
      nlinarith [mul_le_mul_of_nonneg_right hcard hv]
    rw [e, hsplit, e1]
    linarith
  have hV : Vp μ 𝒢 h X t ω
      ≤ ∑ s ∈ Icc 1 n, (Zs h coef (fun i => X i ω) s) ^ 2 + ((h : ℝ) - 1) * (Ah h * v) ^ 2 := by
    unfold Vp
    rw [hsplit, hIcc]
    refine add_le_add (le_of_eq (sum_congr rfl fun s hs => ?_)) ?_
    · rw [EZ_settled hh hX hL t s fun _ => hsettled s hs]
    · have := sum_le_card_nsmul (Ioc n t) (fun s => EZ μ 𝒢 h X t s ω ^ 2) ((Ah h * v) ^ 2)
        fun s _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hE t s) 2
      rw [nsmul_eq_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_right hcard (sq_nonneg _))
  unfold F2 N2
  rw [← hn]
  refine Real.exp_le_exp.2 ?_
  have a1 := mul_le_mul_of_nonneg_left hM hlam.le
  have a2 := mul_le_mul_of_nonneg_left hV
    (show 0 ≤ lam ^ 2 * kap h η / 2 by have := kap_nonneg (h := h) hh hη; positivity)
  rw [mul_sub] at a1
  linarith

end Blockless

theorem F2_settled (h : ℕ) (hh : 1 ≤ h) (v η lam : ℝ) (t : ℕ) (x y : ℕ → ℝ)
    (hxy : ∀ i, 1 ≤ i → i + h - 1 ≤ t → x i = y i) :
    F2 h v η lam t x = F2 h v η lam t y := by
  have hsum : ∑ i ∈ Icc 1 (t - (h - 1)), x i = ∑ i ∈ Icc 1 (t - (h - 1)), y i :=
    sum_congr rfl fun i hi => by
      have := mem_Icc.1 hi
      exact hxy i this.1 (by omega)
  have hZ : ∑ s ∈ Icc 1 (t - (h - 1)), (Zs h coef x s) ^ 2
      = ∑ s ∈ Icc 1 (t - (h - 1)), (Zs h coef y s) ^ 2 := by
    refine sum_congr rfl fun s hs => ?_
    unfold Zs
    congr 1
    refine sum_congr rfl fun m _ => ?_
    unfold pad
    split_ifs with h0
    · rfl
    have := mem_Icc.1 hs
    rw [hxy (s - m) (by omega) (by omega)]
  unfold F2
  rw [hsum, hZ]

theorem F2_measurable (h : ℕ) (v η lam : ℝ) (t : ℕ) : Measurable (F2 h v η lam t) := by
  have hp : ∀ j, Measurable fun x : ℕ → ℝ => pad x j := fun j => by
    unfold pad
    split_ifs
    exacts [measurable_const, measurable_pi_apply j]
  unfold F2 Zs
  fun_prop

/-- **Main theorem (no blocks).** For every law and filtration in the bounded weak null, `F2`
is an e-process: nonnegative, adapted, dominated by a nonnegative supermartingale started
at most at `1`, and `E F2_tau ≤ 1` at bounded and at almost surely finite stopping times. -/
theorem blockless_eprocess
    (h : ℕ) (hh : 1 ≤ h) (v η lam : ℝ) (hη : 0 < η) (hlam : 0 < lam)
    (hy : y0 h v η lam < 1) (hC : CondC' h v η lam)
    {Ω : Type u} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (𝒢 : Filtration ℕ m0) (X : ℕ → Ω → ℝ)
    (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i))
    (hbd : ∀ i, 1 ≤ i → ∀ᵐ ω ∂μ, |X i ω| ≤ v)
    (hnull : ∀ n, ∀ᵐ ω ∂μ, ∑ i ∈ Icc 1 n, (μ[X i | 𝒢 (i - 1)]) ω ≤ 0)
    (F : ℕ → Ω → ℝ) (hF : F = fun t ω => F2 h v η lam t (fun i => X i ω)) :
    (∀ t ω, 0 ≤ F t ω) ∧
    (∀ t, StronglyMeasurable[𝒢 t] (F t)) ∧
    (∃ N : ℕ → Ω → ℝ, Supermartingale N 𝒢 μ ∧ (∀ t, 0 ≤ᵐ[μ] N t) ∧ ∫ ω, N 0 ω ∂μ ≤ 1 ∧
      ∀ t, F t ≤ᵐ[μ] N t) ∧
    (∀ τ : Ω → WithTop ℕ, IsStoppingTime 𝒢 τ → (∃ n : ℕ, ∀ ω, τ ω ≤ n) →
      Integrable (stoppedValue F τ) μ ∧ ∫ ω, stoppedValue F τ ω ∂μ ≤ 1) ∧
    (∀ τ : Ω → WithTop ℕ, IsStoppingTime 𝒢 τ → (∀ᵐ ω ∂μ, τ ω ≠ ⊤) →
      ∫⁻ ω, ENNReal.ofReal (stoppedValue F τ ω) ∂μ ≤ 1) := by
  have hv : 0 ≤ v := by
    obtain ⟨ω, hω⟩ := (hbd 1 le_rfl).exists
    exact (abs_nonneg _).trans hω
  have hF0 : ∀ t ω, 0 ≤ F t ω := fun t ω => by rw [hF]; exact (Real.exp_pos _).le
  have hFsm : ∀ t, StronglyMeasurable[𝒢 t] (F t) := by
    intro t
    set x' : Ω → ℕ → ℝ := fun ω i => if 1 ≤ i ∧ i + h - 1 ≤ t then X i ω else 0 with hx'
    have e : F t = fun ω => F2 h v η lam t (x' ω) := by
      rw [hF]; funext ω
      exact F2_settled h hh v η lam t _ _ fun i h1 h2 => by
        simp only [hx']; rw [ite_eq_left (And.intro h1 h2)]
    have hm : Measurable[𝒢 t] x' := by
      refine @measurable_pi_lambda _ _ _ (𝒢 t) _ _ fun i => ?_
      by_cases hc : 1 ≤ i ∧ i + h - 1 ≤ t
      · simp only [hx', ite_eq_left hc]
        exact ((hX i hc.1).mono (𝒢.mono hc.2)).measurable
      · simp only [hx', ite_eq_right hc]
        exact measurable_const
    rw [e]
    exact ((F2_measurable h v η lam t).comp hm).stronglyMeasurable
  set N := N2 μ 𝒢 h X η lam with hN
  have hsup : Supermartingale N 𝒢 μ := N2_supermartingale hh hv hη hlam hy hC hX hbd
  have hN0 : ∀ t, 0 ≤ᵐ[μ] N t := fun t => Eventually.of_forall fun _ => (Real.exp_pos _).le
  have hN1 : ∫ ω, N 0 ω ∂μ ≤ 1 := by
    have e : N 0 = fun _ => (1 : ℝ) := by
      funext ω; simp [hN, N2, blockM, Vp]
    rw [e]; simp
  have hFN : ∀ t, F t ≤ᵐ[μ] N t := fun t => by
    rw [hF]; exact F2_le_N2 hh hv hη hlam hX hbd hnull t
  have hst := eprocess_stopping hsup hF0 hFsm hFN hN1
  exact ⟨hF0, hFsm, ⟨N, hsup, hN0, hN1, hFN⟩, hst.1, hst.2⟩

/-! ## The instance `h = 2` -/

lemma Gh_two : Gh 2 = 5 / 4 := by
  simp [Gh, Gs, Finset.sum_range_succ, coef_zero, coef_one]; norm_num

lemma Zs_two (x : ℕ → ℝ) (t : ℕ) : Zs 2 coef x t = pad x t + 1 / 2 * pad x (t - 1) := by
  simp [Zs, Finset.sum_range_succ, coef_zero, coef_one]

/-- Theorem 1 for `h = 2`: the constant is `5/4`. -/
theorem theorem1_two {Ω : Type u} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (𝒢 : Filtration ℕ m0) (X : ℕ → Ω → ℝ)
    (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + 2 - 1)] (X i))
    (hL : ∀ i, 1 ≤ i → MemLp (X i) 2 μ) (u L : ℕ) :
    μ[fun ω => (blockM μ 𝒢 2 X u L ω) ^ 2 | 𝒢 u] ≤ᵐ[μ]
      fun ω => 5 / 4 * ∑ t ∈ Ico u (u + L + 1),
        (μ[fun ω' => (pad (fun i => X i ω') t + 1 / 2 * pad (fun i => X i ω') (t - 1)) ^ 2
          | 𝒢 u]) ω := by
  have H := theorem1_condExp (μ := μ) (a := coef) (h := 2) one_le_two (isHalfSeq_coef 2) hX hL u L
  have e : Gs 2 coef = 5 / 4 := Gh_two
  simpa only [e, Zs_two, Nat.add_sub_cancel] using H

/-! # Second stage: PROOF-WN.md sections 4 to 6, centring `gamma = 0` -/

/-! ## (1) Ville's inequality and the confidence sequence (Theorem 5) -/

/-- **Ville's inequality** for a nonnegative supermartingale indexed by `ℕ`. -/
theorem ville {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {𝒢 : Filtration ℕ m0} {N : ℕ → Ω → ℝ} (hsup : Supermartingale N 𝒢 μ)
    (h0 : ∀ t ω, 0 ≤ N t ω) {c : ℝ} (hc : 0 < c) :
    μ {ω | ∃ t, c ≤ N t ω} ≤ ENNReal.ofReal ((∫ ω, N 0 ω ∂μ) / c) := by
  set A : ℕ → Set Ω := fun n => {ω | ∃ t ≤ n, c ≤ N t ω} with hA
  have hmono : Monotone A := fun a b hab ω ⟨t, ht, h⟩ => ⟨t, ht.trans hab, h⟩
  have hU : {ω | ∃ t, c ≤ N t ω} = ⋃ n, A n := by
    ext ω
    simp only [hA, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨t, h⟩ => ⟨t, t, le_rfl, h⟩, fun ⟨_, t, _, h⟩ => ⟨t, h⟩⟩
  rw [hU, hmono.measure_iUnion]
  refine iSup_le fun n => ?_
  set π : Ω → WithTop ℕ := fun ω => (hittingBtwn N (Set.Ici c) 0 n ω : ℕ) with hπ
  have hπs : IsStoppingTime 𝒢 π :=
    hsup.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hπn : ∀ ω, π ω ≤ n := fun ω => WithTop.coe_le_coe.2 (hittingBtwn_le ω)
  have hint : Integrable (stoppedValue N π) μ := integrable_stoppedValue ℕ hπs hsup.integrable hπn
  have hle : ∫ ω, stoppedValue N π ω ∂μ ≤ ∫ ω, N 0 ω ∂μ := by
    have h2 := hsup.neg.expected_stoppedValue_mono (isStoppingTime_const 𝒢 0) hπs
      (fun ω => zero_le (a := π ω)) hπn
    have h3 : ∫ ω, -N 0 ω ∂μ ≤ ∫ ω, -stoppedValue N π ω ∂μ := h2
    rwa [integral_neg, integral_neg, neg_le_neg_iff] at h3
  have hsub : A n ⊆ {ω | c ≤ stoppedValue N π ω} := by
    rintro ω ⟨t, ht, h⟩
    exact stoppedValue_hittingBtwn_mem (u := N) (s := Set.Ici c) (n := 0) (m := n)
      ⟨t, ⟨Nat.zero_le _, ht⟩, h⟩
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Eventually.of_forall fun ω => h0 _ ω : 0 ≤ᵐ[μ] stoppedValue N π) hint c
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ hc, mul_comm]
  exact hM.trans hle

/-- `W_n = Z_1^2 + ... + Z_n^2`. -/
noncomputable def Wn (h : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ := ∑ s ∈ Icc 1 n, (Zs h coef x s) ^ 2

/-- `B_t(lambda) = 2(h-1)v + (lambda kappa / 2)(W_n + (h-1) A^2 v^2)`, `n = t-h+1`. -/
noncomputable def Bt (h : ℕ) (v η lam : ℝ) (t : ℕ) (x : ℕ → ℝ) : ℝ :=
  2 * ((h : ℝ) - 1) * v
    + lam * kap h η / 2 * (Wn h x (t - (h - 1)) + ((h : ℝ) - 1) * (Ah h * v) ^ 2)

lemma F2_eq (h : ℕ) (v η lam : ℝ) (t : ℕ) (x : ℕ → ℝ) :
    F2 h v η lam t x = Real.exp (lam * ∑ i ∈ Icc 1 (t - (h - 1)), x i - lam * ((h : ℝ) - 1) * v
      - lam ^ 2 * kap h η / 2 * (Wn h x (t - (h - 1)) + ((h : ℝ) - 1) * (Ah h * v) ^ 2)) := rfl

section CS
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 : Filtration ℕ m0} {h : ℕ} {X : ℕ → Ω → ℝ} {v η lam α : ℝ}

/-- `log N_t ≥ lambda (S_n - delta_1 - ... - delta_n) - lambda B_t`, without any null. -/
lemma log_N2_ge (hh : 1 ≤ h) (hv : 0 ≤ v) (hη : 0 < η) (hlam : 0 < lam)
    (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i))
    (hbd : ∀ i, 1 ≤ i → ∀ᵐ ω ∂μ, |X i ω| ≤ v) :
    ∀ᵐ ω ∂μ, ∀ t, Real.exp (lam * ((∑ i ∈ Icc 1 (t - (h - 1)), X i ω)
          - ∑ i ∈ Icc 1 (t - (h - 1)), (μ[X i | 𝒢 (i - 1)]) ω)
        - lam * Bt h v η lam t (fun i => X i ω)) ≤ N2 μ 𝒢 h X η lam t ω := by
  have hL := score_memLp hX hbd
  filter_upwards [Cx_bdd (𝒢 := 𝒢) hv hbd, EZ_bdd (𝒢 := 𝒢) (h := h) hv hbd] with ω h3 hE t
  set n := t - (h - 1) with hn
  have hnt : n ≤ t := Nat.sub_le _ _
  have hcard : (((Ioc n t).card : ℕ) : ℝ) ≤ (h : ℝ) - 1 := by
    have : (Ioc n t).card + 1 ≤ h := by rw [Nat.card_Ioc]; omega
    have : ((Ioc n t).card : ℝ) + 1 ≤ h := by exact_mod_cast this
    linarith
  have hsplit : ∀ g : ℕ → ℝ, ∑ i ∈ Ioc 0 t, g i = ∑ i ∈ Ioc 0 n, g i + ∑ i ∈ Ioc n t, g i :=
    fun g => (sum_Ioc_consecutive g (Nat.zero_le _) hnt).symm
  have hIcc : ∀ k, Icc 1 k = Ioc 0 k := fun k => by
    ext i; simp only [mem_Icc, mem_Ioc]; omega
  have hsettled : ∀ i ∈ Ioc 0 n, i + h - 1 ≤ t := fun i hi => by
    have := mem_Ioc.1 hi; omega
  set δ : ℕ → ℝ := fun i => (μ[X i | 𝒢 (i - 1)]) ω with hδ
  have hδC : ∀ i, 1 ≤ i → Cx μ 𝒢 X (i - 1) i ω = δ i := fun i hi => by
    have hi0 : i ≠ 0 := by omega
    simp [Cx, pad, hi0, hδ]
  have hM : (∑ i ∈ Icc 1 n, X i ω) - (∑ i ∈ Icc 1 n, δ i) - 2 * ((h : ℝ) - 1) * v
      ≤ blockM μ 𝒢 h X 0 t ω := by
    rw [blockM_eq hX hL, zero_add]
    have e : ∑ i ∈ Icc 1 t, (Cx μ 𝒢 X t i ω - Cx μ 𝒢 X (max 0 (i - 1)) i ω)
        = ∑ i ∈ Ioc 0 t, Cx μ 𝒢 X t i ω - ∑ i ∈ Ioc 0 t, δ i := by
      rw [sum_sub_distrib, hIcc]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [Nat.zero_max, hδC i (by have := (mem_Ioc.1 hi).1; omega)]
    have e1 : ∑ i ∈ Ioc 0 n, Cx μ 𝒢 X t i ω = ∑ i ∈ Ioc 0 n, X i ω := by
      refine sum_congr rfl fun i hi => ?_
      have hi0 : i ≠ 0 := by have := (mem_Ioc.1 hi).1; omega
      rw [Cx_settled hX hL t i fun _ => hsettled i hi]
      simp [pad, hi0]
    have e2 : -(((h : ℝ) - 1) * v) ≤ ∑ i ∈ Ioc n t, Cx μ 𝒢 X t i ω := by
      have := card_nsmul_le_sum (Ioc n t) (fun i => Cx μ 𝒢 X t i ω) (-v)
        fun i _ => (abs_le.1 (h3 t i)).1
      rw [nsmul_eq_mul] at this
      nlinarith [mul_le_mul_of_nonneg_right hcard hv]
    have e3 : ∑ i ∈ Ioc n t, δ i ≤ ((h : ℝ) - 1) * v := by
      have := sum_le_card_nsmul (Ioc n t) δ v fun i hi => by
        have hi1 : 1 ≤ i := by have := (mem_Ioc.1 hi).1; omega
        rw [← hδC i hi1]; exact (abs_le.1 (h3 _ _)).2
      rw [nsmul_eq_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_right hcard hv)
    rw [e, hsplit, hsplit, e1, hIcc]
    linarith
  have hV : Vp μ 𝒢 h X t ω
      ≤ Wn h (fun i => X i ω) n + ((h : ℝ) - 1) * (Ah h * v) ^ 2 := by
    unfold Vp Wn
    rw [hsplit, hIcc]
    refine add_le_add (le_of_eq (sum_congr rfl fun s hs => ?_)) ?_
    · rw [EZ_settled hh hX hL t s fun _ => hsettled s hs]
    · have := sum_le_card_nsmul (Ioc n t) (fun s => EZ μ 𝒢 h X t s ω ^ 2) ((Ah h * v) ^ 2)
        fun s _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hE t s) 2
      rw [nsmul_eq_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_right hcard (sq_nonneg _))
  unfold N2 Bt
  rw [← hn]
  refine Real.exp_le_exp.2 ?_
  have a1 := mul_le_mul_of_nonneg_left hM hlam.le
  have a2 := mul_le_mul_of_nonneg_left hV
    (show 0 ≤ lam ^ 2 * kap h η / 2 by have := kap_nonneg (h := h) hh hη; positivity)
  linear_combination a1 + a2

/-- One side of Theorem 5. -/
lemma cs_one_side (hh : 1 ≤ h) (hv : 0 ≤ v) (hη : 0 < η) (hlam : 0 < lam)
    (hy : y0 h v η lam < 1) (hC : CondC' h v η lam) (hα : 0 < α)
    (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i))
    (hbd : ∀ i, 1 ≤ i → ∀ᵐ ω ∂μ, |X i ω| ≤ v) :
    μ {ω | ∃ t, Bt h v η lam t (fun i => X i ω) + Real.log (2 / α) / lam
        < (∑ i ∈ Icc 1 (t - (h - 1)), X i ω)
          - ∑ i ∈ Icc 1 (t - (h - 1)), (μ[X i | 𝒢 (i - 1)]) ω}
      ≤ ENNReal.ofReal (α / 2) := by
  have hsup := N2_supermartingale (𝒢 := 𝒢) (μ := μ) hh hv hη hlam hy hC hX hbd
  have hV := ville hsup (fun _ _ => (Real.exp_pos _).le) (show 0 < 2 / α by positivity)
  have e : (∫ ω, N2 μ 𝒢 h X η lam 0 ω ∂μ) = 1 := by
    have : N2 μ 𝒢 h X η lam 0 = fun _ => (1 : ℝ) := by
      funext ω; simp [N2, blockM, Vp]
    rw [this]; simp
  rw [e] at hV
  have e2 : (1 : ℝ) / (2 / α) = α / 2 := by
    field_simp
  rw [e2] at hV
  refine (measure_mono_ae ?_).trans hV
  filter_upwards [log_N2_ge (𝒢 := 𝒢) hh hv hη hlam hX hbd] with ω hω
  rintro ⟨t, ht⟩
  refine ⟨t, le_trans ?_ (hω t)⟩
  rw [← Real.exp_log (show 0 < 2 / α by positivity)]
  refine Real.exp_le_exp.2 ?_
  have := mul_lt_mul_of_pos_left ht hlam
  rw [mul_add, mul_div_cancel₀ _ hlam.ne'] at this
  linarith

end CS

/-- **Theorem 5** (confidence sequence; no null assumed). With `n = t-h+1`, `S_n` the sum of the
first `n` scores and `Delta_n` the average of `delta_1, ..., delta_n`: the probability that
`|S_n/n - Delta_n| > [B_t + log(2/alpha)/lambda]/n` for SOME `t ≥ h` is at most `alpha`, and so
the bound holds for ALL `t ≥ h` with probability at least `1 - alpha`. -/
theorem confidence_sequence
    (h : ℕ) (hh : 1 ≤ h) (v η lam : ℝ) (hη : 0 < η) (hlam : 0 < lam)
    (hy : y0 h v η lam < 1) (hC : CondC' h v η lam) (α : ℝ) (hα : 0 < α)
    {Ω : Type u} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (𝒢 : Filtration ℕ m0) (X : ℕ → Ω → ℝ)
    (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i))
    (hbd : ∀ i, 1 ≤ i → ∀ᵐ ω ∂μ, |X i ω| ≤ v)
    (good : ℕ → Ω → Prop)
    (hgood : good = fun t ω =>
      |(∑ i ∈ Icc 1 (t - (h - 1)), X i ω) / (t - (h - 1) : ℕ)
          - (∑ i ∈ Icc 1 (t - (h - 1)), (μ[X i | 𝒢 (i - 1)]) ω) / (t - (h - 1) : ℕ)|
        ≤ (Bt h v η lam t (fun i => X i ω) + Real.log (2 / α) / lam) / (t - (h - 1) : ℕ)) :
    μ {ω | ∃ t, h ≤ t ∧ ¬ good t ω} ≤ ENNReal.ofReal α ∧
      ENNReal.ofReal (1 - α) ≤ μ {ω | ∀ t, h ≤ t → good t ω} := by
  have hv : 0 ≤ v := by
    obtain ⟨ω, hω⟩ := (hbd 1 le_rfl).exists
    exact (abs_nonneg _).trans hω
  have hX' : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] ((-X) i) := fun i hi => (hX i hi).neg
  have hbd' : ∀ i, 1 ≤ i → ∀ᵐ ω ∂μ, |(-X) i ω| ≤ v := fun i hi => by
    simpa only [Pi.neg_apply, abs_neg] using hbd i hi
  have h1 := cs_one_side (μ := μ) (𝒢 := 𝒢) hh hv hη hlam hy hC hα hX hbd
  have h2 := cs_one_side (μ := μ) (𝒢 := 𝒢) hh hv hη hlam hy hC hα hX' hbd'
  have hneg : ∀ᵐ ω ∂μ, ∀ i, (μ[(-X) i | 𝒢 (i - 1)]) ω = -(μ[X i | 𝒢 (i - 1)]) ω :=
    ae_all_iff.2 fun i => condExp_neg (X i) (𝒢 (i - 1))
  have hbad : μ {ω | ∃ t, h ≤ t ∧ ¬ good t ω} ≤ ENNReal.ofReal α := by
    have e : ENNReal.ofReal α = ENNReal.ofReal (α / 2) + ENNReal.ofReal (α / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    rw [e]
    refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans (add_le_add h1 h2))
    filter_upwards [hneg] with ω hω
    rintro ⟨t, ht, hb⟩
    have hn : (0 : ℝ) < (t - (h - 1) : ℕ) := by exact_mod_cast (show 0 < t - (h - 1) by omega)
    rw [hgood] at hb
    change ¬ |_| ≤ _ at hb
    rw [← sub_div, abs_div, abs_of_pos hn, div_le_div_iff_of_pos_right hn, not_le,
      lt_abs] at hb
    rcases hb with hb | hb
    · exact Or.inl ⟨t, hb⟩
    · refine Or.inr ⟨t, ?_⟩
      have eB : Bt h v η lam t (fun i => (-X) i ω) = Bt h v η lam t (fun i => X i ω) := by
        have eZ : ∀ s, Zs h coef (fun i => (-X) i ω) s = -Zs h coef (fun i => X i ω) s := by
          intro s
          unfold Zs
          rw [← sum_neg_distrib]
          refine sum_congr rfl fun m _ => ?_
          unfold pad; split_ifs <;> simp
        simp only [Bt, Wn, eZ, neg_sq]
      rw [eB, sum_congr rfl fun i (_ : i ∈ Icc 1 (t - (h - 1))) => hω i]
      simp only [Pi.neg_apply, sum_neg_distrib]
      linarith
  refine ⟨hbad, ?_⟩
  have hcover : (Set.univ : Set Ω) ⊆
      {ω | ∀ t, h ≤ t → good t ω} ∪ {ω | ∃ t, h ≤ t ∧ ¬ good t ω} := by
    intro ω _
    by_cases hc : ∀ t, h ≤ t → good t ω
    · exact Or.inl hc
    · push Not at hc
      exact Or.inr hc
  have := (measure_mono (μ := μ) hcover).trans (measure_union_le _ _)
  rw [measure_univ] at this
  rw [ENNReal.ofReal_sub _ hα.le, ENNReal.ofReal_one]
  exact tsub_le_iff_right.2 (this.trans (add_le_add le_rfl hbad))

/-! ## (2) The pooled splitting process (Proposition 1) and the average (Corollary 3) -/

/-- `g(y) = (-log(1-y) - y) / y^2`. (`g 0 = 0` in Lean; it only occurs when `v = 0`.) -/
noncomputable def gfun (y : ℝ) : ℝ := psi y / y ^ 2

/-- `c = g(lambda v) lambda^2`. -/
noncomputable def csp (v lam : ℝ) : ℝ := gfun (lam * v) * lam ^ 2

/-- `F^split_t = (1 - lambda v)^((h-1)/h) exp((lambda S_n - c (X_1^2+...+X_n^2)) / h)`,
`n = t-(h-1)`. -/
noncomputable def Fs (h : ℕ) (v lam : ℝ) (t : ℕ) (x : ℕ → ℝ) : ℝ :=
  (1 - lam * v) ^ (((h : ℝ) - 1) / h) *
    Real.exp ((lam * ∑ i ∈ Icc 1 (t - (h - 1)), x i
      - csp v lam * ∑ i ∈ Icc 1 (t - (h - 1)), (x i) ^ 2) / h)

/-- What "`F` is an e-process" means here (the five clauses of `blockless_eprocess`). -/
def IsEProcess {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) (𝒢 : Filtration ℕ m0)
    (F : ℕ → Ω → ℝ) : Prop :=
  (∀ t ω, 0 ≤ F t ω) ∧
  (∀ t, StronglyMeasurable[𝒢 t] (F t)) ∧
  (∃ N : ℕ → Ω → ℝ, Supermartingale N 𝒢 μ ∧ (∀ t, 0 ≤ᵐ[μ] N t) ∧ ∫ ω, N 0 ω ∂μ ≤ 1 ∧
    ∀ t, F t ≤ᵐ[μ] N t) ∧
  (∀ τ : Ω → WithTop ℕ, IsStoppingTime 𝒢 τ → (∃ n : ℕ, ∀ ω, τ ω ≤ n) →
    Integrable (stoppedValue F τ) μ ∧ ∫ ω, stoppedValue F τ ω ∂μ ≤ 1) ∧
  (∀ τ : Ω → WithTop ℕ, IsStoppingTime 𝒢 τ → (∀ᵐ ω ∂μ, τ ω ≠ ⊤) →
    ∫⁻ ω, ENNReal.ofReal (stoppedValue F τ ω) ∂μ ≤ 1)

lemma IsEProcess.of_dominated {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {𝒢 : Filtration ℕ m0} {F N : ℕ → Ω → ℝ}
    (hF0 : ∀ t ω, 0 ≤ F t ω) (hFsm : ∀ t, StronglyMeasurable[𝒢 t] (F t))
    (hsup : Supermartingale N 𝒢 μ) (hN0 : ∀ t, 0 ≤ᵐ[μ] N t) (hN1 : ∫ ω, N 0 ω ∂μ ≤ 1)
    (hFN : ∀ t, F t ≤ᵐ[μ] N t) : IsEProcess μ 𝒢 F := by
  have hst := eprocess_stopping hsup hF0 hFsm hFN hN1
  exact ⟨hF0, hFsm, ⟨N, hsup, hN0, hN1, hFN⟩, hst.1, hst.2⟩

/-- **Corollary 3**, first half: the average of two e-processes is an e-process. -/
theorem IsEProcess.average {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {𝒢 : Filtration ℕ m0} {F F' : ℕ → Ω → ℝ}
    (hF : IsEProcess μ 𝒢 F) (hF' : IsEProcess μ 𝒢 F') :
    IsEProcess μ 𝒢 (fun t ω => (F t ω + F' t ω) / 2) := by
  obtain ⟨p0, psm, ⟨N, ns, n0, n1, nd⟩, _⟩ := hF
  obtain ⟨q0, qsm, ⟨M, ms, m0', m1, md⟩, _⟩ := hF'
  have hs := (ns.add ms).smul_nonneg (c := (1 / 2 : ℝ)) (by norm_num)
  refine IsEProcess.of_dominated (N := (1 / 2 : ℝ) • (N + M))
    (fun t ω => by have := p0 t ω; have := q0 t ω; positivity)
    (fun t => by
      have := (((psm t).add (qsm t)).const_mul (1 / 2 : ℝ))
      refine (congrArg (StronglyMeasurable[𝒢 t]) ?_).mp this
      funext ω; simp only [Pi.add_apply]; ring)
    hs (fun t => ?_) ?_ (fun t => ?_)
  · filter_upwards [n0 t, m0' t] with ω a b
    change 0 ≤ (1 / 2 : ℝ) * (N t ω + M t ω)
    exact mul_nonneg (by norm_num) (add_nonneg a b)
  · have e : ∫ ω, ((1 / 2 : ℝ) • (N + M)) 0 ω ∂μ = (1 / 2) * (∫ ω, N 0 ω ∂μ + ∫ ω, M 0 ω ∂μ) := by
      change ∫ ω, (1 / 2 : ℝ) * (N 0 ω + M 0 ω) ∂μ = _
      rw [integral_const_mul, integral_add (ns.integrable 0) (ms.integrable 0)]
    rw [e]; linarith
  · filter_upwards [nd t, md t] with ω a b
    change _ ≤ (1 / 2 : ℝ) * (N t ω + M t ω)
    linarith

/-- **Corollary 3**, second half: the average loses at most `log 2` against the better one. -/
lemma log_average_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    max (Real.log a) (Real.log b) - Real.log 2 ≤ Real.log ((a + b) / 2) := by
  have hab : 0 < a + b := add_pos ha hb
  rw [Real.log_div hab.ne' two_ne_zero]
  exact sub_le_sub_right (max_le (Real.log_le_log ha (by linarith))
    (Real.log_le_log hb (by linarith))) _

lemma half_le_gfun {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) : 1 / 2 ≤ gfun c := by
  unfold gfun
  rw [le_div_iff₀ (by positivity)]
  have := le_hasSum (psi_series hc0.le hc1) 0 fun n _ => by positivity
  simp at this
  linarith

/-- The two-sided bounds on `exp(lambda x - c x^2)` for `|x| ≤ v`. -/
lemma split_factor {v lam x : ℝ} (hlam : 0 < lam) (hlv : lam * v < 1) (hx : |x| ≤ v) :
    Real.exp (lam * x - csp v lam * x ^ 2) ≤ 1 + lam * x ∧
      1 - lam * v ≤ Real.exp (lam * x - csp v lam * x ^ 2) := by
  have hv : 0 ≤ v := (abs_nonneg _).trans hx
  rcases hv.lt_or_eq with hv | hv
  swap
  · have : x = 0 := abs_nonpos_iff.1 (hv ▸ hx)
    subst this; simp [← hv]
  have hc0 : 0 < lam * v := mul_pos hlam hv
  have hy : |lam * x| ≤ lam * v := by
    rw [abs_mul, abs_of_pos hlam]; exact mul_le_mul_of_nonneg_left hx hlam.le
  have e : csp v lam * x ^ 2 = (lam * x) ^ 2 * (psi (lam * v) / (lam * v) ^ 2) := by
    unfold csp gfun; ring
  constructor
  · rw [e]; exact fan hc0 hlv hy
  · rw [← Real.log_le_iff_le_exp (by linarith)]
    have hg : 0 ≤ csp v lam :=
      mul_nonneg (le_trans (by norm_num) (half_le_gfun hc0 hlv)) (sq_nonneg _)
    have h1 : csp v lam * x ^ 2 ≤ csp v lam * v ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ hg
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have h2 : csp v lam * v ^ 2 = psi (lam * v) := by
      unfold csp gfun; field_simp
    have h3 := (abs_le.1 hy).1
    have h4 : psi (lam * v) = -Real.log (1 - lam * v) - lam * v := rfl
    linarith

section Split
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 : Filtration ℕ m0} {h : ℕ} {X : ℕ → Ω → ℝ} {v lam : ℝ}

/-- `ell_i = exp(lambda (X_i - delta_i) - c X_i^2)`. -/
noncomputable def ell (μ : Measure Ω) (𝒢 : Filtration ℕ m0) (X : ℕ → Ω → ℝ) (v lam : ℝ) (i : ℕ) :
    Ω → ℝ := fun ω =>
  Real.exp (lam * (X i ω - (μ[X i | 𝒢 (i - 1)]) ω) - csp v lam * (X i ω) ^ 2)

/-- `E[ell_i | G_t]`. -/
noncomputable def Eell (μ : Measure Ω) (𝒢 : Filtration ℕ m0) (X : ℕ → Ω → ℝ) (v lam : ℝ)
    (t i : ℕ) : Ω → ℝ := μ[ell μ 𝒢 X v lam i | 𝒢 t]

/-- The forecasts `i ≤ t` of stream `k`. -/
def stream (h k t : ℕ) : Finset ℕ := (Ioc 0 t).filter fun i => i % h = k

/-- The product for stream `k`. -/
noncomputable def Nk (μ : Measure Ω) (𝒢 : Filtration ℕ m0) (h : ℕ) (X : ℕ → Ω → ℝ) (v lam : ℝ)
    (k t : ℕ) : Ω → ℝ := fun ω => ∏ i ∈ stream h k t, Eell μ 𝒢 X v lam t i ω

/-- `Nbar = (N^0 + ... + N^{h-1}) / h`. -/
noncomputable def Nbar (μ : Measure Ω) (𝒢 : Filtration ℕ m0) (h : ℕ) (X : ℕ → Ω → ℝ) (v lam : ℝ)
    (t : ℕ) : Ω → ℝ := fun ω => (∑ k ∈ range h, Nk μ 𝒢 h X v lam k t ω) / h

variable (hh : 1 ≤ h) (hlam : 0 < lam) (hlv : lam * v < 1)
  (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i))
  (hbd : ∀ i, 1 ≤ i → ∀ᵐ ω ∂μ, |X i ω| ≤ v)

include hh hX in
lemma ell_sm (i s : ℕ) (hi : 1 ≤ i) (his : i + h - 1 ≤ s) :
    StronglyMeasurable[𝒢 s] (ell μ 𝒢 X v lam i) := by
  have h1 : StronglyMeasurable[𝒢 s] (X i) := (hX i hi).mono (𝒢.mono his)
  have h2 : StronglyMeasurable[𝒢 s] (μ[X i | 𝒢 (i - 1)]) :=
    stronglyMeasurable_condExp.mono (𝒢.mono (by omega))
  exact Real.continuous_exp.comp_stronglyMeasurable
    (((h1.sub h2).const_mul lam).sub ((h1.pow 2).const_mul (csp v lam)))

include hh hlam hlv hX hbd in
lemma ell_integrable (i : ℕ) (hi : 1 ≤ i) :
    Integrable (ell μ 𝒢 X v lam i) μ ∧
      ∀ᵐ ω ∂μ, |ell μ 𝒢 X v lam i ω| ≤ Real.exp (2 * lam * v) := by
  have hb : ∀ᵐ ω ∂μ, |ell μ 𝒢 X v lam i ω| ≤ Real.exp (2 * lam * v) := by
    filter_upwards [hbd i hi, ae_bdd_abs_condExp_of_ae_bdd_abs (m := 𝒢 (i - 1)) (hbd i hi)]
      with ω h1 h2
    have hv : 0 ≤ v := (abs_nonneg _).trans h1
    have hg : 0 ≤ csp v lam := by
      rcases hv.lt_or_eq with hv | hv
      · exact mul_nonneg (le_trans (by norm_num) (half_le_gfun (mul_pos hlam hv) hlv))
          (sq_nonneg _)
      · simp [csp, gfun, ← hv]
    rw [ell, Real.abs_exp]
    refine Real.exp_le_exp.2 ?_
    have a := (abs_le.1 h1).2
    have b := (abs_le.1 h2).1
    have := mul_le_mul_of_nonneg_left
      (show X i ω - (μ[X i | 𝒢 (i - 1)]) ω ≤ 2 * v by linarith) hlam.le
    have := mul_nonneg hg (sq_nonneg (X i ω))
    linarith
  refine ⟨Integrable.of_bound ((ell_sm hh hX i _ hi le_rfl).mono (𝒢.le _)).aestronglyMeasurable
    (Real.exp (2 * lam * v)) hb, hb⟩

include hh hlam hlv hX hbd in
/-- `E[ell_i | G_{i-1}] ≤ 1`. -/
lemma Eell_le_one (i : ℕ) (hi : 1 ≤ i) :
    Eell μ 𝒢 X v lam (i - 1) i ≤ᵐ[μ] fun _ => (1 : ℝ) := by
  set m := 𝒢 (i - 1) with hm
  set d := μ[X i | m] with hd
  have hXi : Integrable (X i) μ := (score_memLp hX hbd i hi).integrable one_le_two
  have hei := (ell_integrable hh hlam hlv hX hbd i hi).1
  set f : Ω → ℝ := fun ω => Real.exp (-(lam * d ω)) with hf
  set g : Ω → ℝ := (fun _ => (1 : ℝ)) + lam • X i with hg
  have hgi : Integrable g μ := (integrable_const _).add (hXi.smul lam)
  have hfsm : StronglyMeasurable[m] f :=
    Real.continuous_exp.comp_stronglyMeasurable (stronglyMeasurable_condExp.const_mul lam).neg
  have hfb : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ Real.exp (lam * v) := by
    filter_upwards [ae_bdd_abs_condExp_of_ae_bdd_abs (m := m) (hbd i hi)] with ω h2
    rw [hf, Real.norm_eq_abs, Real.abs_exp]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (abs_le.1 h2).1 hlam.le
    rw [← hd] at this
    linarith
  have hfg : Integrable (f * g) μ :=
    hgi.bdd_mul (c := Real.exp (lam * v)) (hfsm.mono (𝒢.le _)).aestronglyMeasurable hfb
  have hle : ell μ 𝒢 X v lam i ≤ᵐ[μ] f * g := by
    filter_upwards [hbd i hi] with ω h1
    have e : ell μ 𝒢 X v lam i ω
        = f ω * Real.exp (lam * X i ω - csp v lam * (X i ω) ^ 2) := by
      simp only [ell, hf]
      rw [← Real.exp_add, ← hm, ← hd]; congr 1; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (split_factor hlam hlv h1).1 (Real.exp_pos _).le
  have h1 := condExp_mono (m := m) hei hfg hle
  have h2 := condExp_mul_of_stronglyMeasurable_left hfsm hfg hgi
  have h3 := condExp_add (μ := μ) (integrable_const (1 : ℝ)) (hXi.smul lam) m
  have h4 := condExp_smul (μ := μ) lam (X i) m
  filter_upwards [h1, h2, h3, h4] with ω a1 a2 a3 a4
  unfold Eell
  rw [a2, Pi.mul_apply, hg, a3, Pi.add_apply, a4, condExp_const (𝒢.le _), Pi.smul_apply,
    ← hd, smul_eq_mul] at a1
  refine a1.trans ?_
  have := Real.add_one_le_exp (lam * d ω)
  have h5 := mul_le_mul_of_nonneg_left (show 1 + lam * d ω ≤ Real.exp (lam * d ω) by linarith)
    (Real.exp_pos (-(lam * d ω))).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h5
  exact h5

include hh hX hlam hlv hbd in
lemma Eell_settled (t i : ℕ) (hi : 1 ≤ i) (hit : i + h - 1 ≤ t) :
    Eell μ 𝒢 X v lam t i = ell μ 𝒢 X v lam i :=
  condExp_of_stronglyMeasurable (𝒢.le t) (ell_sm hh hX i t hi hit)
    (ell_integrable hh hlam hlv hX hbd i hi).1

include hh hX hlam hlv hbd in
lemma Eell_bdd : ∀ᵐ ω ∂μ, ∀ t i, 1 ≤ i →
    0 ≤ Eell μ 𝒢 X v lam t i ω ∧ Eell μ 𝒢 X v lam t i ω ≤ Real.exp (2 * lam * v) := by
  refine ae_all_iff.2 fun t => ae_all_iff.2 fun i => eventually_imp_distrib_left.2 fun hi => ?_
  have h1 := ae_bdd_abs_condExp_of_ae_bdd_abs (m := 𝒢 t)
    (ell_integrable hh hlam hlv hX hbd i hi).2
  have h2 : 0 ≤ᵐ[μ] Eell μ 𝒢 X v lam t i :=
    condExp_nonneg (Eventually.of_forall fun _ => (Real.exp_pos _).le)
  filter_upwards [h1, h2] with ω a b
  exact ⟨b, (abs_le.1 a).2⟩

lemma Nk_sm (k t : ℕ) : StronglyMeasurable[𝒢 t] (Nk μ 𝒢 h X v lam k t) :=
  Finset.stronglyMeasurable_fun_prod _ fun _ _ => stronglyMeasurable_condExp

include hh hX hlam hlv hbd in
lemma Nk_integrable (k t : ℕ) : Integrable (Nk μ 𝒢 h X v lam k t) μ := by
  refine Integrable.of_bound ((Nk_sm k t).mono (𝒢.le _)).aestronglyMeasurable
    (Real.exp (2 * lam * v) ^ (stream h k t).card) ?_
  filter_upwards [Eell_bdd hh hlam hlv hX hbd] with ω hω
  have hpos : ∀ i ∈ stream h k t, 1 ≤ i := fun i hi => (mem_Ioc.1 (mem_filter.1 hi).1).1
  rw [Nk, Real.norm_eq_abs, abs_prod, ← prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => ?_
  rw [abs_of_nonneg (hω t i (hpos i hi)).1]
  exact (hω t i (hpos i hi)).2

include hh hX hlam hlv hbd in
lemma Nk_step (k t : ℕ) : μ[Nk μ 𝒢 h X v lam k (t + 1) | 𝒢 t] ≤ᵐ[μ] Nk μ 𝒢 h X v lam k t := by
  have hh0 : 0 < h := hh
  have hint := Nk_integrable (μ := μ) (𝒢 := 𝒢) (v := v) (lam := lam) hh hlam hlv hX hbd
  have hpos : ∀ {s i}, i ∈ stream h k s → 1 ≤ i ∧ i ≤ s ∧ i % h = k := fun hi => by
    have h1 := mem_filter.1 hi
    have h2 := mem_Ioc.1 h1.1
    exact ⟨h2.1, h2.2, h1.2⟩
  have htower : ∀ i, μ[Eell μ 𝒢 X v lam (t + 1) i | 𝒢 t] =ᵐ[μ] Eell μ 𝒢 X v lam t i := fun i =>
    condExp_condExp_of_le (𝒢.mono (Nat.le_succ t)) (𝒢.le _)
  have hnn : ∀ᵐ ω ∂μ, 0 ≤ Nk μ 𝒢 h X v lam k t ω := by
    filter_upwards [Eell_bdd hh hlam hlv hX hbd] with ω hω
    exact prod_nonneg fun i hi => (hω t i (hpos hi).1).1
  by_cases hk : (t + 1) % h = k
  · have hset : stream h k (t + 1) = insert (t + 1) (stream h k t) := by
      unfold stream
      rw [← Finset.insert_Ioc_right_eq_Ioc_add_one (Nat.zero_le t), filter_insert, if_pos hk]
    have hnm : t + 1 ∉ stream h k t := fun hc => by have := (hpos hc).2.1; omega
    have hold : ∀ i ∈ stream h k t, i + h - 1 ≤ t := by
      intro i hi
      obtain ⟨_, h2, h3⟩ := hpos hi
      have hmod : (t + 1) % h = i % h := by rw [hk, h3]
      have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod))
      omega
    have hN : Nk μ 𝒢 h X v lam k (t + 1)
        = Nk μ 𝒢 h X v lam k t * Eell μ 𝒢 X v lam (t + 1) (t + 1) := by
      funext ω
      rw [Pi.mul_apply, Nk, hset, prod_insert hnm, mul_comm]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      rw [Eell_settled hh hlam hlv hX hbd _ i (hpos hi).1 ((hold i hi).trans (Nat.le_succ t)),
        Eell_settled hh hlam hlv hX hbd _ i (hpos hi).1 (hold i hi)]
    have hprod : Integrable (Nk μ 𝒢 h X v lam k t * Eell μ 𝒢 X v lam (t + 1) (t + 1)) μ :=
      hN ▸ hint k (t + 1)
    have h1 := condExp_mul_of_stronglyMeasurable_left (Nk_sm (μ := μ) (𝒢 := 𝒢) (v := v)
      (lam := lam) (X := X) (h := h) k t) hprod
      (show Integrable (Eell μ 𝒢 X v lam (t + 1) (t + 1)) μ from integrable_condExp)
    have h2 := Eell_le_one (μ := μ) (𝒢 := 𝒢) hh hlam hlv hX hbd (t + 1) (by omega)
    rw [Nat.add_sub_cancel] at h2
    rw [hN]
    filter_upwards [h1, htower (t + 1), h2, hnn] with ω a1 a2 a3 a4
    rw [a1, Pi.mul_apply, a2]
    exact (mul_le_mul_of_nonneg_left a3 a4).trans_eq (mul_one _)
  · have hset : stream h k (t + 1) = stream h k t := by
      unfold stream
      rw [← Finset.insert_Ioc_right_eq_Ioc_add_one (Nat.zero_le t), filter_insert, if_neg hk]
    set U := (stream h k t).filter fun i => ¬ i + h - 1 ≤ t with hU
    set P : Ω → ℝ := fun ω => ∏ i ∈ (stream h k t).filter (fun i => i + h - 1 ≤ t),
      ell μ 𝒢 X v lam i ω with hP
    have hsplit : ∀ s, t ≤ s → Nk μ 𝒢 h X v lam k s = fun ω =>
        (∏ i ∈ (stream h k s).filter (fun i => i + h - 1 ≤ t), Eell μ 𝒢 X v lam s i ω)
        * ∏ i ∈ (stream h k s).filter (fun i => ¬ i + h - 1 ≤ t), Eell μ 𝒢 X v lam s i ω :=
      fun s _ => funext fun ω => (prod_filter_mul_prod_filter_not _ _ _).symm
    have hPs : ∀ s, t ≤ s → ∀ ω,
        ∏ i ∈ (stream h k t).filter (fun i => i + h - 1 ≤ t), Eell μ 𝒢 X v lam s i ω = P ω := by
      intro s hs ω
      refine prod_congr rfl fun i hi => ?_
      have := mem_filter.1 hi
      rw [Eell_settled hh hlam hlv hX hbd s i (hpos this.1).1 (this.2.trans hs)]
    have hPsm : StronglyMeasurable[𝒢 t] P :=
      Finset.stronglyMeasurable_fun_prod _ fun i hi => by
        have := mem_filter.1 hi
        exact ell_sm hh hX i t (hpos this.1).1 this.2
    have e1 : Nk μ 𝒢 h X v lam k (t + 1)
        = fun ω => P ω * ∏ i ∈ U, Eell μ 𝒢 X v lam (t + 1) i ω := by
      rw [hsplit (t + 1) (Nat.le_succ t)]
      funext ω
      rw [hset, hPs (t + 1) (Nat.le_succ t)]
    have e0 : Nk μ 𝒢 h X v lam k t = fun ω => P ω * ∏ i ∈ U, Eell μ 𝒢 X v lam t i ω := by
      rw [hsplit t le_rfl]
      funext ω
      rw [hPs t le_rfl]
    have huniq : U = ∅ ∨ ∃ j, U = {j} := by
      rcases U.eq_empty_or_nonempty with he | ⟨j, hj⟩
      · exact Or.inl he
      refine Or.inr ⟨j, eq_singleton_iff_unique_mem.2 ⟨hj, fun i hi => ?_⟩⟩
      have key : ∀ a b, a ∈ U → b ∈ U → b ≤ a → a = b := by
        intro a b ha hb hab
        have a1 := mem_filter.1 ha
        have b1 := mem_filter.1 hb
        obtain ⟨_, a2, a3⟩ := hpos a1.1
        obtain ⟨_, _, b3⟩ := hpos b1.1
        have hmod : a % h = b % h := by rw [a3, b3]
        have hd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod)
        have hb4 := b1.2
        have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
        omega
      rcases le_total j i with hij | hij
      · exact key i j hi hj hij
      · exact (key j i hj hi hij).symm
    rcases huniq with he | ⟨j, hj⟩
    · have : Nk μ 𝒢 h X v lam k (t + 1) = Nk μ 𝒢 h X v lam k t := by
        rw [e1, e0, he]; simp
      rw [this, condExp_of_stronglyMeasurable (𝒢.le t) (Nk_sm k t) (hint k t)]
    · have e1' : Nk μ 𝒢 h X v lam k (t + 1) = P * Eell μ 𝒢 X v lam (t + 1) j := by
        rw [e1, hj]; funext ω; simp
      have e0' : Nk μ 𝒢 h X v lam k t = P * Eell μ 𝒢 X v lam t j := by
        rw [e0, hj]; funext ω; simp
      have h1 := condExp_mul_of_stronglyMeasurable_left hPsm (e1' ▸ hint k (t + 1))
        (show Integrable (Eell μ 𝒢 X v lam (t + 1) j) μ from integrable_condExp)
      rw [e1', e0']
      filter_upwards [h1, htower j] with ω a1 a2
      rw [a1, Pi.mul_apply, a2, Pi.mul_apply]

include hh hX hlam hlv hbd in
lemma Nbar_supermartingale : Supermartingale (Nbar μ 𝒢 h X v lam) 𝒢 μ := by
  have hint := Nk_integrable (μ := μ) (𝒢 := 𝒢) (v := v) (lam := lam) hh hlam hlv hX hbd
  have e : ∀ t, Nbar μ 𝒢 h X v lam t
      = (h : ℝ)⁻¹ • ∑ k ∈ range h, Nk μ 𝒢 h X v lam k t := by
    intro t; funext ω
    simp only [Nbar, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, div_eq_inv_mul]
  have hi : ∀ t, Integrable (Nbar μ 𝒢 h X v lam t) μ := fun t => by
    rw [e]; exact (integrable_finsetSum' _ fun k _ => hint k t).smul _
  refine supermartingale_nat (fun t => ?_) hi fun t => ?_
  · have : StronglyMeasurable[𝒢 t] (fun ω => (∑ k ∈ range h, Nk μ 𝒢 h X v lam k t ω) * (h : ℝ)⁻¹) :=
      (Finset.stronglyMeasurable_fun_sum _ fun k _ => Nk_sm k t).mul stronglyMeasurable_const
    unfold Nbar
    simp only [div_eq_mul_inv]
    exact this
  · rw [e, e]
    have h1 := condExp_smul (μ := μ) (h : ℝ)⁻¹ (∑ k ∈ range h, Nk μ 𝒢 h X v lam k (t + 1)) (𝒢 t)
    have h2 := condExp_finsetSum (μ := μ) (s := range h)
      (f := fun k => Nk μ 𝒢 h X v lam k (t + 1)) (fun k _ => hint k (t + 1)) (𝒢 t)
    have h3 := (ae_ball_iff (range h).countable_toSet).2 fun k (_ : k ∈ (range h : Set ℕ)) =>
      Nk_step (μ := μ) (𝒢 := 𝒢) (v := v) (lam := lam) hh hlam hlv hX hbd k t
    filter_upwards [h1, h2, h3] with ω a1 a2 a3
    rw [a1, Pi.smul_apply, a2, Pi.smul_apply, Finset.sum_apply, Finset.sum_apply]
    exact smul_le_smul_of_nonneg_left (sum_le_sum fun k hk => a3 k hk) (by positivity)

include hh hX hlam hlv hbd in
lemma Fs_le_Nbar (hnull : ∀ n, ∀ᵐ ω ∂μ, ∑ i ∈ Icc 1 n, (μ[X i | 𝒢 (i - 1)]) ω ≤ 0) (t : ℕ) :
    (fun ω => Fs h v lam t (fun i => X i ω)) ≤ᵐ[μ] Nbar μ 𝒢 h X v lam t := by
  have hh0 : 0 < h := hh
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh0
  have h1v : 0 < 1 - lam * v := by linarith
  set n := t - (h - 1) with hn
  have hnt : n ≤ t := Nat.sub_le _ _
  -- lower bound for an unsettled or settled factor
  have hopen : ∀ i, 1 ≤ i → i ≤ t → ∀ᵐ ω ∂μ,
      Real.exp (Real.log (1 - lam * v) - lam * (μ[X i | 𝒢 (i - 1)]) ω)
        ≤ Eell μ 𝒢 X v lam t i ω := by
    intro i hi hit
    set d := μ[X i | 𝒢 (i - 1)] with hd
    set f : Ω → ℝ := fun ω => (1 - lam * v) * Real.exp (-(lam * d ω)) with hf
    have hfsm : StronglyMeasurable[𝒢 t] f :=
      (Real.continuous_exp.comp_stronglyMeasurable
        ((stronglyMeasurable_condExp.mono (𝒢.mono (show i - 1 ≤ t by omega))).const_mul
          lam).neg).const_mul _
    have hle : f ≤ᵐ[μ] ell μ 𝒢 X v lam i := by
      filter_upwards [hbd i hi] with ω a
      have e : ell μ 𝒢 X v lam i ω
          = Real.exp (-(lam * d ω)) * Real.exp (lam * X i ω - csp v lam * (X i ω) ^ 2) := by
        simp only [ell]; rw [← Real.exp_add, ← hd]; congr 1; ring
      rw [e, hf]
      change (1 - lam * v) * _ ≤ _
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (split_factor hlam hlv a).2 (Real.exp_pos _).le
    have hfi : Integrable f μ := by
      refine Integrable.of_bound (hfsm.mono (𝒢.le _)).aestronglyMeasurable
        ((1 - lam * v) * Real.exp (lam * v)) ?_
      filter_upwards [ae_bdd_abs_condExp_of_ae_bdd_abs (m := 𝒢 (i - 1)) (hbd i hi)] with ω a
      rw [hf, Real.norm_eq_abs, abs_mul, abs_of_pos h1v, Real.abs_exp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h1v.le
      have := mul_le_mul_of_nonneg_left (abs_le.1 a).1 hlam.le
      rw [← hd] at this
      linarith
    have := condExp_mono (m := 𝒢 t) hfi (ell_integrable hh hlam hlv hX hbd i hi).1 hle
    rw [condExp_of_stronglyMeasurable (𝒢.le t) hfsm hfi] at this
    filter_upwards [this] with ω a
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log h1v]
    exact a
  set low : ℕ → Ω → ℝ := fun i ω => if i ≤ n then
      lam * (X i ω - (μ[X i | 𝒢 (i - 1)]) ω) - csp v lam * (X i ω) ^ 2
    else Real.log (1 - lam * v) - lam * (μ[X i | 𝒢 (i - 1)]) ω with hlow
  have hfac : ∀ᵐ ω ∂μ, ∀ i, 1 ≤ i → i ≤ t → Real.exp (low i ω) ≤ Eell μ 𝒢 X v lam t i ω := by
    refine ae_all_iff.2 fun i => eventually_imp_distrib_left.2 fun hi =>
      eventually_imp_distrib_left.2 fun hit => ?_
    by_cases hin : i ≤ n
    · rw [Eell_settled hh hlam hlv hX hbd t i hi (by omega)]
      exact Eventually.of_forall fun ω => by simp only [hlow, if_pos hin]; exact le_rfl
    · filter_upwards [hopen i hi hit] with ω a
      simpa only [hlow, if_neg hin] using a
  filter_upwards [hfac, Eell_bdd hh hlam hlv hX hbd, hnull t] with ω h2 h3 h5
  have hIoc : ∀ k, Icc 1 k = Ioc 0 k := fun k => by
    ext i; simp only [mem_Icc, mem_Ioc]; omega
  -- the product over all streams
  have hprod : ∏ k ∈ range h, Nk μ 𝒢 h X v lam k t ω = ∏ i ∈ Ioc 0 t, Eell μ 𝒢 X v lam t i ω :=
    prod_fiberwise_of_maps_to (fun i _ => mem_range.2 (Nat.mod_lt i hh0)) _
  have hsum : lam * ∑ i ∈ Icc 1 n, X i ω - csp v lam * ∑ i ∈ Icc 1 n, (X i ω) ^ 2
        + ((h : ℝ) - 1) * Real.log (1 - lam * v) ≤ ∑ i ∈ Ioc 0 t, low i ω := by
    have hlog : Real.log (1 - lam * v) ≤ 0 := by
      have hv : 0 ≤ lam * v := by
        have h6 := hbd 1 le_rfl
        obtain ⟨_, hw⟩ := h6.exists
        exact mul_nonneg hlam.le ((abs_nonneg _).trans hw)
      exact Real.log_nonpos h1v.le (by linarith)
    have hsp : ∑ i ∈ Ioc 0 t, low i ω = ∑ i ∈ Ioc 0 n, low i ω + ∑ i ∈ Ioc n t, low i ω :=
      (sum_Ioc_consecutive _ (Nat.zero_le _) hnt).symm
    have a1 : ∑ i ∈ Ioc 0 n, low i ω = lam * ∑ i ∈ Ioc 0 n, X i ω
        - csp v lam * ∑ i ∈ Ioc 0 n, (X i ω) ^ 2
        - lam * ∑ i ∈ Ioc 0 n, (μ[X i | 𝒢 (i - 1)]) ω := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      simp only [hlow, if_pos (mem_Ioc.1 hi).2]; ring
    have a2 : ∑ i ∈ Ioc n t, low i ω = ((Ioc n t).card : ℝ) * Real.log (1 - lam * v)
        - lam * ∑ i ∈ Ioc n t, (μ[X i | 𝒢 (i - 1)]) ω := by
      rw [← nsmul_eq_mul, ← sum_const, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      simp only [hlow, if_neg (not_le.2 (mem_Ioc.1 hi).1)]
    have hcard : (((Ioc n t).card : ℕ) : ℝ) ≤ (h : ℝ) - 1 := by
      have : (Ioc n t).card + 1 ≤ h := by rw [Nat.card_Ioc]; omega
      have : ((Ioc n t).card : ℝ) + 1 ≤ h := by exact_mod_cast this
      linarith
    have a3 := mul_le_mul_of_nonpos_right hcard hlog
    have a4 : ∑ i ∈ Ioc 0 n, (μ[X i | 𝒢 (i - 1)]) ω + ∑ i ∈ Ioc n t, (μ[X i | 𝒢 (i - 1)]) ω ≤ 0 := by
      rw [sum_Ioc_consecutive _ (Nat.zero_le _) hnt, ← hIoc]; exact h5
    have a5 := mul_le_mul_of_nonneg_left a4 hlam.le
    rw [mul_add, mul_zero] at a5
    rw [hIoc, hsp, a1, a2]
    linarith
  set E := lam * ∑ i ∈ Icc 1 n, X i ω - csp v lam * ∑ i ∈ Icc 1 n, (X i ω) ^ 2
        + ((h : ℝ) - 1) * Real.log (1 - lam * v) with hE
  have hF : Fs h v lam t (fun i => X i ω) = Real.exp (E / h) := by
    unfold Fs
    rw [← hn, Real.rpow_def_of_pos h1v, ← Real.exp_add, hE]
    congr 1; field_simp; ring
  have hNk0 : ∀ k ∈ range h, 0 ≤ Nk μ 𝒢 h X v lam k t ω := fun k _ =>
    prod_nonneg fun i hi => (h3 t i (mem_Ioc.1 (mem_filter.1 hi).1).1).1
  have hbig : Real.exp E ≤ ∏ k ∈ range h, Nk μ 𝒢 h X v lam k t ω := by
    rw [hprod]
    refine (Real.exp_le_exp.2 hsum).trans ?_
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i hi => ?_
    exact h2 i (mem_Ioc.1 hi).1 (mem_Ioc.1 hi).2
  have hamgm := Real.geom_mean_le_arith_mean_weighted (range h) (fun _ => (h : ℝ)⁻¹)
    (fun k => Nk μ 𝒢 h X v lam k t ω) (fun _ _ => by positivity)
    (by rw [sum_const, card_range, nsmul_eq_mul, mul_inv_cancel₀ hhr.ne']) hNk0
  rw [Real.finsetProd_rpow _ _ hNk0, ← mul_sum] at hamgm
  have hN : Nbar μ 𝒢 h X v lam t ω = (h : ℝ)⁻¹ * ∑ k ∈ range h, Nk μ 𝒢 h X v lam k t ω := by
    simp only [Nbar, div_eq_inv_mul]
  change Fs h v lam t (fun i => X i ω) ≤ Nbar μ 𝒢 h X v lam t ω
  rw [hF, hN]
  refine le_trans ?_ hamgm
  have := Real.rpow_le_rpow (Real.exp_pos _).le hbig (show 0 ≤ (h : ℝ)⁻¹ by positivity)
  rwa [← Real.exp_mul, ← div_eq_mul_inv] at this

end Split

theorem Fs_settled (h : ℕ) (hh : 1 ≤ h) (v lam : ℝ) (t : ℕ) (x y : ℕ → ℝ)
    (hxy : ∀ i, 1 ≤ i → i + h - 1 ≤ t → x i = y i) : Fs h v lam t x = Fs h v lam t y := by
  have he : ∀ i ∈ Icc 1 (t - (h - 1)), x i = y i := fun i hi => by
    have := mem_Icc.1 hi
    exact hxy i this.1 (by omega)
  unfold Fs
  have h1 : ∑ i ∈ Icc 1 (t - (h - 1)), x i = ∑ i ∈ Icc 1 (t - (h - 1)), y i := sum_congr rfl he
  have h2 : ∑ i ∈ Icc 1 (t - (h - 1)), (x i) ^ 2 = ∑ i ∈ Icc 1 (t - (h - 1)), (y i) ^ 2 :=
    sum_congr rfl fun i hi => by rw [he i hi]
  rw [h1, h2]

theorem Fs_measurable (h : ℕ) (v lam : ℝ) (t : ℕ) : Measurable (Fs h v lam t) := by
  unfold Fs
  fun_prop

/-- **Proposition 1**: the pooled splitting process is an e-process for the weak null. -/
theorem split_eprocess
    (h : ℕ) (hh : 1 ≤ h) (v lam : ℝ) (hlam : 0 < lam) (hlv : lam * v < 1)
    {Ω : Type u} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (𝒢 : Filtration ℕ m0) (X : ℕ → Ω → ℝ)
    (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i))
    (hbd : ∀ i, 1 ≤ i → ∀ᵐ ω ∂μ, |X i ω| ≤ v)
    (hnull : ∀ n, ∀ᵐ ω ∂μ, ∑ i ∈ Icc 1 n, (μ[X i | 𝒢 (i - 1)]) ω ≤ 0)
    (F : ℕ → Ω → ℝ) (hF : F = fun t ω => Fs h v lam t (fun i => X i ω)) :
    IsEProcess μ 𝒢 F := by
  have h1v : 0 < 1 - lam * v := by linarith
  have hF0 : ∀ t ω, 0 ≤ F t ω := fun t ω => by
    rw [hF]; exact mul_nonneg (Real.rpow_nonneg h1v.le _) (Real.exp_pos _).le
  have hFsm : ∀ t, StronglyMeasurable[𝒢 t] (F t) := by
    intro t
    set x' : Ω → ℕ → ℝ := fun ω i => if 1 ≤ i ∧ i + h - 1 ≤ t then X i ω else 0 with hx'
    have e : F t = fun ω => Fs h v lam t (x' ω) := by
      rw [hF]; funext ω
      exact Fs_settled h hh v lam t _ _ fun i h1 h2 => by
        simp only [hx']; rw [ite_eq_left (And.intro h1 h2)]
    have hm : Measurable[𝒢 t] x' := by
      refine @measurable_pi_lambda _ _ _ (𝒢 t) _ _ fun i => ?_
      by_cases hc : 1 ≤ i ∧ i + h - 1 ≤ t
      · simp only [hx', ite_eq_left hc]
        exact ((hX i hc.1).mono (𝒢.mono hc.2)).measurable
      · simp only [hx', ite_eq_right hc]
        exact measurable_const
    rw [e]
    exact ((Fs_measurable h v lam t).comp hm).stronglyMeasurable
  have hsup := Nbar_supermartingale (μ := μ) (𝒢 := 𝒢) hh hlam hlv hX hbd
  refine IsEProcess.of_dominated hF0 hFsm hsup (fun t => ?_) ?_ (fun t => ?_)
  · filter_upwards [Eell_bdd hh hlam hlv hX hbd] with ω hω
    exact div_nonneg (sum_nonneg fun k _ => prod_nonneg fun i hi =>
      (hω t i (mem_Ioc.1 (mem_filter.1 hi).1).1).1) (Nat.cast_nonneg _)
  · have e : Nbar μ 𝒢 h X v lam 0 = fun _ => (1 : ℝ) := by
      funext ω
      have : (h : ℝ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
      simp [Nbar, Nk, stream, this]
    rw [e]; simp
  · rw [hF]; exact Fs_le_Nbar hh hlam hlv hX hbd hnull t

/-- **Corollary 3**: `(F + F^split)/2` is an e-process (the two may use different `lambda`). -/
theorem average_eprocess
    (h : ℕ) (hh : 1 ≤ h) (v η lam lam' : ℝ) (hη : 0 < η) (hlam : 0 < lam)
    (hy : y0 h v η lam < 1) (hC : CondC' h v η lam) (hlam' : 0 < lam') (hlv : lam' * v < 1)
    {Ω : Type u} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (𝒢 : Filtration ℕ m0) (X : ℕ → Ω → ℝ)
    (hX : ∀ i, 1 ≤ i → StronglyMeasurable[𝒢 (i + h - 1)] (X i))
    (hbd : ∀ i, 1 ≤ i → ∀ᵐ ω ∂μ, |X i ω| ≤ v)
    (hnull : ∀ n, ∀ᵐ ω ∂μ, ∑ i ∈ Icc 1 n, (μ[X i | 𝒢 (i - 1)]) ω ≤ 0) :
    IsEProcess μ 𝒢 (fun t ω =>
      (F2 h v η lam t (fun i => X i ω) + Fs h v lam' t (fun i => X i ω)) / 2) :=
  IsEProcess.average
    (blockless_eprocess h hh v η lam hη hlam hy hC μ 𝒢 X hX hbd hnull _ rfl)
    (split_eprocess h hh v lam' hlam' hlv μ 𝒢 X hX hbd hnull _ rfl)

/-! ## (3) Limit rates (Corollary 2) and the comparison with splitting -/

/-- The limit of `log F_{n+h-1} / n`: `lambda mu - lambda^2 kappa s^2 / 2`. -/
noncomputable def wnRate (h : ℕ) (η lam μ1 s2 : ℝ) : ℝ := lam * μ1 - lam ^ 2 * kap h η * s2 / 2

/-- The limit of `log F^split_{n+h-1} / n`: `(lambda mu - g(lambda v) lambda^2 m2) / h`. -/
noncomputable def splitRate (h : ℕ) (v lam μ1 m2 : ℝ) : ℝ := (lam * μ1 - csp v lam * m2) / h

/-- **Corollary 2** for the process without blocks, as a statement about one score sequence. -/
theorem tendsto_log_F2 (h : ℕ) (v η lam μ1 s2 : ℝ) (x : ℕ → ℝ)
    (hS : Tendsto (fun n : ℕ => (∑ i ∈ Icc 1 n, x i) / n) atTop (nhds μ1))
    (hW : Tendsto (fun n : ℕ => Wn h x n / n) atTop (nhds s2)) :
    Tendsto (fun n : ℕ => Real.log (F2 h v η lam (n + (h - 1)) x) / n) atTop
      (nhds (wnRate h η lam μ1 s2)) := by
  set c1 := lam * ((h : ℝ) - 1) * v with hc1
  set c2 := ((h : ℝ) - 1) * (Ah h * v) ^ 2 with hc2
  have e : (fun n : ℕ => Real.log (F2 h v η lam (n + (h - 1)) x) / n) = fun n : ℕ =>
      lam * ((∑ i ∈ Icc 1 n, x i) / n) - c1 / n
        - lam ^ 2 * kap h η / 2 * (Wn h x n / n + c2 / n) := by
    funext n
    rw [F2_eq, Real.log_exp, Nat.add_sub_cancel, ← hc1, ← hc2]
    ring
  have l : wnRate h η lam μ1 s2 = lam * μ1 - 0 - lam ^ 2 * kap h η / 2 * (s2 + 0) := by
    unfold wnRate; ring
  rw [e, l]
  exact ((hS.const_mul lam).sub (tendsto_const_div_atTop_nhds_zero_nat c1)).sub
    ((hW.add (tendsto_const_div_atTop_nhds_zero_nat c2)).const_mul _)

/-- The same for the pooled splitting process. -/
theorem tendsto_log_Fs (h : ℕ) (v lam μ1 m2 : ℝ) (hlv : lam * v < 1) (x : ℕ → ℝ)
    (hS : Tendsto (fun n : ℕ => (∑ i ∈ Icc 1 n, x i) / n) atTop (nhds μ1))
    (hQ : Tendsto (fun n : ℕ => (∑ i ∈ Icc 1 n, (x i) ^ 2) / n) atTop (nhds m2)) :
    Tendsto (fun n : ℕ => Real.log (Fs h v lam (n + (h - 1)) x) / n) atTop
      (nhds (splitRate h v lam μ1 m2)) := by
  have h1v : 0 < 1 - lam * v := by linarith
  set c1 := Real.log ((1 - lam * v) ^ (((h : ℝ) - 1) / h)) with hc1
  have e : (fun n : ℕ => Real.log (Fs h v lam (n + (h - 1)) x) / n) = fun n : ℕ =>
      c1 / n + (lam * ((∑ i ∈ Icc 1 n, x i) / n)
        - csp v lam * ((∑ i ∈ Icc 1 n, (x i) ^ 2) / n)) / h := by
    funext n
    rw [Fs, Nat.add_sub_cancel, Real.log_mul (Real.rpow_pos_of_pos h1v _).ne'
      (Real.exp_pos _).ne', Real.log_exp, ← hc1]
    ring
  have l : splitRate h v lam μ1 m2 = 0 + (lam * μ1 - csp v lam * m2) / h := by
    unfold splitRate; ring
  rw [e, l]
  exact (tendsto_const_div_atTop_nhds_zero_nat c1).add
    (((hS.const_mul lam).sub (hQ.const_mul _)).div_const _)

/-- Every admissible `lambda` gives splitting a rate of at most `mu^2 / (2 h m2)`. -/
lemma splitRate_le (h : ℕ) (hh : 1 ≤ h) (v lam μ1 m2 : ℝ) (hv : 0 < v) (hlam : 0 < lam)
    (hlv : lam * v < 1) (hm : 0 < m2) : splitRate h v lam μ1 m2 ≤ μ1 ^ 2 / (2 * h * m2) := by
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have hg := half_le_gfun (mul_pos hlam hv) hlv
  have h1 : lam ^ 2 * m2 / 2 ≤ csp v lam * m2 := by
    unfold csp
    nlinarith [mul_le_mul_of_nonneg_right hg (show 0 ≤ lam ^ 2 * m2 by positivity)]
  have key : μ1 ^ 2 / (2 * h * m2) - (lam * μ1 - lam ^ 2 * m2 / 2) / h
      = (μ1 - lam * m2) ^ 2 / (2 * h * m2) := by
    field_simp; ring
  have : 0 ≤ (μ1 - lam * m2) ^ 2 / (2 * h * m2) := by positivity
  have h2 : splitRate h v lam μ1 m2 ≤ (lam * μ1 - lam ^ 2 * m2 / 2) / h :=
    div_le_div_of_nonneg_right (by linarith) hhr.le
  linarith

/-- The supremum of the splitting rate over all admissible `lambda`. -/
noncomputable def splitSup (h : ℕ) (v μ1 m2 : ℝ) : ℝ :=
  sSup ((fun lam => splitRate h v lam μ1 m2) '' {lam | 0 < lam ∧ lam * v < 1})

lemma splitSup_le (h : ℕ) (hh : 1 ≤ h) (v μ1 m2 : ℝ) (hv : 0 < v) (hm : 0 < m2) :
    splitSup h v μ1 m2 ≤ μ1 ^ 2 / (2 * h * m2) := by
  refine csSup_le ?_ ?_
  · refine Set.Nonempty.image _ ⟨1 / (2 * v), ?_, ?_⟩
    · positivity
    · have : 1 / (2 * v) * v = 1 / 2 := by field_simp
      rw [this]; norm_num
  · rintro r ⟨lam, ⟨h1, h2⟩, rfl⟩
    exact splitRate_le h hh v lam μ1 m2 hv h1 h2 hm

/-- With `lambda = mu / (kappa s^2)` the rate is `mu^2 / (2 (1+eta) G s^2)`, which beats
`mu^2 / (2 h m2)` as soon as `(1+eta) G s^2 < h m2`. -/
lemma lt_wnRate (h : ℕ) (hh : 1 ≤ h) (η μ1 s2 m2 : ℝ) (hη : 0 < η) (hμ : 0 < μ1) (hs : 0 < s2)
    (hlt : (1 + η) * Gh h * s2 < h * m2) :
    μ1 ^ 2 / (2 * h * m2) < wnRate h η (μ1 / (kap h η * s2)) μ1 s2 := by
  have hG : 0 < Gh h := lt_of_lt_of_le one_pos (one_le_Gh hh)
  have h1η : (0 : ℝ) < 1 + η := by linarith
  have hk : 0 < kap h η := mul_pos hG h1η
  have e : wnRate h η (μ1 / (kap h η * s2)) μ1 s2 = μ1 ^ 2 / (2 * ((1 + η) * Gh h * s2)) := by
    have : kap h η = (1 + η) * Gh h := by unfold kap; ring
    unfold wnRate; rw [this]
    have := hG.ne'; have := hs.ne'; have := h1η.ne'
    field_simp; ring
  rw [e]
  have h0 : 0 < 2 * ((1 + η) * Gh h * s2) := by positivity
  refine div_lt_div_of_pos_left (by positivity) h0 ?_
  nlinarith

/-- **More powerful than splitting.** Fix the limits `s2` of `W_n/n` and `m2` of the mean
square, with `G s2 < h m2`. For all small enough `mu > 0` there is an admissible
`(lambda, eta)` such that the limit rate of `F` is strictly larger than the supremum, over all
admissible `lambda'`, of the limit rate of `F^split`; and these are the limit rates on every
score sequence with these averages. -/
theorem more_powerful_than_splitting
    (h : ℕ) (hh : 1 ≤ h) (v s2 m2 : ℝ) (hv : 0 < v) (hs : 0 < s2) (hlt : Gh h * s2 < h * m2) :
    ∃ μ0 : ℝ, 0 < μ0 ∧ ∀ μ1, 0 < μ1 → μ1 < μ0 →
      ∃ lam η : ℝ, 0 < η ∧ 0 < lam ∧ y0 h v η lam < 1 ∧ CondC' h v η lam ∧
        splitSup h v μ1 m2 < wnRate h η lam μ1 s2 ∧
        ∀ x : ℕ → ℝ,
          Tendsto (fun n : ℕ => (∑ i ∈ Icc 1 n, x i) / n) atTop (nhds μ1) →
          Tendsto (fun n : ℕ => Wn h x n / n) atTop (nhds s2) →
          Tendsto (fun n : ℕ => (∑ i ∈ Icc 1 n, (x i) ^ 2) / n) atTop (nhds m2) →
          Tendsto (fun n : ℕ => Real.log (F2 h v η lam (n + (h - 1)) x) / n) atTop
              (nhds (wnRate h η lam μ1 s2)) ∧
            ∀ lam', 0 < lam' → lam' * v < 1 →
              Tendsto (fun n : ℕ => Real.log (Fs h v lam' (n + (h - 1)) x) / n) atTop
                  (nhds (splitRate h v lam' μ1 m2)) ∧
                splitRate h v lam' μ1 m2 < wnRate h η lam μ1 s2 := by
  have hG : 0 < Gh h := lt_of_lt_of_le one_pos (one_le_Gh hh)
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have hGs : 0 < Gh h * s2 := mul_pos hG hs
  have hm2 : 0 < m2 := by
    by_contra hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hhr.le (not_lt.1 hc)]
  set η := ((h : ℝ) * m2 / (Gh h * s2) - 1) / 2 with hη
  have hr : 1 < (h : ℝ) * m2 / (Gh h * s2) := by rwa [one_lt_div hGs]
  have hη0 : 0 < η := by rw [hη]; linarith
  have hlt' : (1 + η) * Gh h * s2 < h * m2 := by
    have : (1 + η) * Gh h * s2 = (h * m2 + Gh h * s2) / 2 := by
      have := hG.ne'; have := hs.ne'
      rw [hη]; field_simp; ring
    rw [this]; linarith
  obtain ⟨lam0, hl0, H⟩ := exists_condC' h hh v η hv.le hη0
  have hk : 0 < kap h η := mul_pos hG (by linarith)
  have hks : 0 < kap h η * s2 := mul_pos hk hs
  refine ⟨lam0 * (kap h η * s2), mul_pos hl0 hks, fun μ1 hμ hμ0 => ?_⟩
  set lam := μ1 / (kap h η * s2) with hlam
  have hlam0 : 0 < lam := div_pos hμ hks
  have hlam1 : lam < lam0 := by rwa [hlam, div_lt_iff₀ hks]
  obtain ⟨hy, hC⟩ := H lam hlam0 hlam1
  have hbeat := lt_wnRate h hh η μ1 s2 m2 hη0 hμ hs hlt'
  refine ⟨lam, η, hη0, hlam0, hy, hC,
    lt_of_le_of_lt (splitSup_le h hh v μ1 m2 hv hm2) hbeat, fun x hS hW hQ => ?_⟩
  refine ⟨tendsto_log_F2 h v η lam μ1 s2 x hS hW, fun lam' h1 h2 => ?_⟩
  exact ⟨tendsto_log_Fs h v lam' μ1 m2 h2 x hS hQ,
    lt_of_le_of_lt (splitRate_le h hh v lam' μ1 m2 hv h1 h2 hm2) hbeat⟩

/-! ### `G^2 < h` for `h ≥ 2` -/

lemma coef_sq_mul_le (j : ℕ) : coef j ^ 2 * (2 * (j : ℝ) + 1) ≤ 1 := by
  induction j with
  | zero => simp [coef_zero]
  | succ n ih =>
    have hn : (0 : ℝ) < n + 1 := by positivity
    have e : coef (n + 1) = ((n : ℝ) + 1 / 2) / (n + 1) * coef n := by
      have := coef_succ n
      field_simp
      linear_combination 2 * this
    refine le_trans ?_ ih
    have key : coef (n + 1) ^ 2 * (2 * ((n + 1 : ℕ) : ℝ) + 1)
        = coef n ^ 2 * (2 * n + 1)
          * (((2 * n + 1) * (2 * n + 3)) / (4 * ((n : ℝ) + 1) ^ 2)) := by
      rw [e]; push_cast; field_simp; ring
    rw [key]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]
    nlinarith

/-- `G^2 < h` for `h ≥ 2`; in particular `G < h`. -/
theorem Gh_sq_lt (h : ℕ) (hh : 2 ≤ h) : Gh h ^ 2 < h := by
  have hlt : Gh h < Real.sqrt h := by
    induction h, hh using Nat.le_induction with
    | base =>
      rw [Gh_two]
      exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    | succ n hn ih =>
      have e : Gh (n + 1) = Gh n + coef n ^ 2 := by simp [Gh, Gs, sum_range_succ]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      set a := Real.sqrt n with ha
      set b := Real.sqrt ((n + 1 : ℕ) : ℝ) with hb
      have a2 : a ^ 2 = n := Real.sq_sqrt (by positivity)
      have b2 : b ^ 2 = n + 1 := by rw [hb, Real.sq_sqrt (by positivity)]; push_cast; ring
      have a0 : 0 ≤ a := Real.sqrt_nonneg _
      have b0 : 0 ≤ b := Real.sqrt_nonneg _
      have hab : a + b ≤ 2 * n + 1 := by
        have h1 : a ≤ (n + 1) / 2 := by nlinarith [sq_nonneg (a - 1)]
        have h2 : b ≤ (n + 2) / 2 := by nlinarith [sq_nonneg (b - 1)]
        linarith
      have hc : coef n ^ 2 ≤ b - a := by
        have h1 := coef_sq_mul_le n
        have h2 : (b - a) * (a + b) = 1 := by nlinarith
        have h3 : coef n ^ 2 * (a + b) ≤ 1 :=
          (mul_le_mul_of_nonneg_left hab (sq_nonneg _)).trans h1
        have hpos : 0 < a + b := by
          have : 0 < b := Real.sqrt_pos.2 (by positivity)
          linarith
        exact le_of_mul_le_mul_right (by rw [h2]; exact h3) hpos
      rw [e]; linarith
  have h0 : 0 ≤ Gh h := by
    unfold Gh Gs; exact sum_nonneg fun _ _ => sq_nonneg _
  have := pow_lt_pow_left₀ hlt h0 two_ne_zero
  rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at this

lemma Gh_lt (h : ℕ) (hh : 2 ≤ h) : Gh h < h := by
  have h1 := Gh_sq_lt h hh
  have h2 := one_le_Gh (show 1 ≤ h by omega)
  nlinarith

/-! ## (4) Independent, identically distributed scores -/

/-- From averages over whole blocks of length `h`, starting at `h`, to plain averages. -/
lemma cesaro_blocks (h : ℕ) (hh : 1 ≤ h) (f : ℕ → ℝ) (B E : ℝ) (hf0 : ∀ s, 0 ≤ f s)
    (hfB : ∀ s, f s ≤ B)
    (H : Tendsto (fun K : ℕ => (∑ k ∈ range K, ∑ r ∈ range h, f ((k + 1) * h + r)) / K)
      atTop (nhds (h * E))) :
    Tendsto (fun n : ℕ => (∑ s ∈ Icc 1 n, f s) / n) atTop (nhds E) := by
  have hh0 : 0 < h := hh
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh0
  have hblock : ∀ K, ∑ k ∈ range K, ∑ r ∈ range h, f ((k + 1) * h + r)
      = ∑ s ∈ Ico h (h + K * h), f s := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      have e : h + (K + 1) * h = (h + K * h) + h := by rw [Nat.succ_mul]; omega
      rw [sum_range_succ, ih, e,
        ← sum_Ico_consecutive f (show h ≤ h + K * h by omega) (Nat.le_add_right _ h)]
      congr 1
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      refine sum_congr rfl fun r _ => ?_
      congr 1; rw [Nat.succ_mul]; omega
  set P : ℕ → ℝ := fun K => ∑ s ∈ Ico h (h + K * h), f s with hP
  have H' : Tendsto (fun K : ℕ => P K / K) atTop (nhds (h * E)) := by
    simpa only [hblock] using H
  have hK : Tendsto (fun n : ℕ => n / h) atTop atTop := Nat.tendsto_div_const_atTop hh0.ne'
  have h1 : Tendsto (fun n : ℕ => P (n / h) / ((n / h : ℕ) : ℝ)) atTop (nhds (h * E)) := H'.comp hK
  have h2 : Tendsto (fun n : ℕ => ((n / h : ℕ) : ℝ) / n) atTop (nhds (1 / h)) := by
    have := (tendsto_nat_floor_div_atTop (R := ℝ)).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const hhr)
    have := this.div_const (h : ℝ)
    refine this.congr fun n => ?_
    simp only [Function.comp, Nat.floor_div_eq_div]
    rcases eq_or_ne (n : ℝ) 0 with h0 | h0
    · simp [Nat.cast_eq_zero.1 h0]
    · field_simp
  have hbound : ∀ a b, b ≤ a + h → 0 ≤ ∑ s ∈ Ico a b, f s ∧ ∑ s ∈ Ico a b, f s ≤ h * B := by
    intro a b hab
    refine ⟨sum_nonneg fun s _ => hf0 s, ?_⟩
    have := sum_le_card_nsmul (Ico a b) f B fun s _ => hfB s
    rw [Nat.card_Ico, nsmul_eq_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show b - a ≤ h by omega))
      ((hf0 0).trans (hfB 0)))
  have h3 : Tendsto (fun n : ℕ => ((∑ s ∈ Icc 1 n, f s) - P (n / h)) / n) atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ => (h * B) / n) ?_
      (tendsto_const_div_atTop_nhds_zero_nat _)
    filter_upwards [eventually_ge_atTop h] with n hn
    rw [norm_div, Real.norm_natCast]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hdm := Nat.div_add_mod n h
    have hmod := Nat.mod_lt n hh0
    rw [mul_comm] at hdm
    have e1 : Icc 1 n = Ico 1 (n + 1) := by
      ext i; simp only [mem_Icc, mem_Ico]; omega
    have s1 := sum_Ico_consecutive f hh (show h ≤ n + 1 by omega)
    have s2 := sum_Ico_consecutive f (show h ≤ n + 1 by omega)
      (show n + 1 ≤ h + n / h * h by omega)
    have b1 := hbound 1 h (by omega)
    have b2 := hbound (n + 1) (h + n / h * h) (by omega)
    rw [Real.norm_eq_abs, abs_le, e1]
    simp only [hP]
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  have h4 := (h1.mul h2).add h3
  have e : h * E * (1 / h) + 0 = E := by field_simp; ring
  rw [e] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop h] with n hn
  have hq : ((n / h : ℕ) : ℝ) ≠ 0 := by
    have : 0 < n / h := Nat.div_pos hn hh0
    exact_mod_cast this.ne'
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [div_mul_div_cancel₀ hq]
  ring

/-- Independent, identically distributed, bounded scores: the three averages converge almost
surely. (`X 0` is one more copy; it is never used as a score.) -/
theorem iid_averages (h : ℕ) (hh : 1 ≤ h) (v m σ2 : ℝ)
    {Ω : Type u} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hbd : ∀ᵐ ω ∂μ, |X 0 ω| ≤ v)
    (hm : ∫ ω, X 0 ω ∂μ = m) (hvar : variance (X 0) μ = σ2) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => (∑ i ∈ Icc 1 n, X i ω) / n) atTop (nhds m) ∧
      Tendsto (fun n : ℕ => Wn h (fun i => X i ω) n / n) atTop
        (nhds (Gh h * σ2 + Ah h ^ 2 * m ^ 2)) ∧
      Tendsto (fun n : ℕ => (∑ i ∈ Icc 1 n, (X i ω) ^ 2) / n) atTop (nhds (σ2 + m ^ 2)) := by
  have hbdi : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ v := fun i =>
    (hid i).symm.ae_snd (p := fun x => |x| ≤ v)
      (measurableSet_le measurable_norm measurable_const) hbd
  have hv : 0 ≤ v := by
    obtain ⟨ω, hω⟩ := hbd.exists
    exact (abs_nonneg _).trans hω
  have hL : ∀ i, MemLp (X i) 2 μ := fun i =>
    MemLp.of_bound (hXm i).aestronglyMeasurable v (hbdi i)
  have hmi : ∀ i, ∫ ω, X i ω ∂μ = m := fun i => (hid i).integral_eq.trans hm
  have hvi : ∀ i, variance (X i) μ = σ2 := fun i => (hid i).variance_eq.trans hvar
  have hsq : ∫ ω, (X 0 ω) ^ 2 ∂μ = σ2 + m ^ 2 := by
    have := variance_eq_sub (hL 0)
    rw [hvar, hm] at this
    change σ2 = (∫ ω, (X 0 ω) ^ 2 ∂μ) - m ^ 2 at this
    linarith
  have hsum : ∀ (f : ℕ → ℝ) (n : ℕ), ∑ i ∈ range n, f (i + 1) = ∑ i ∈ Icc 1 n, f i := by
    intro f n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, sum_Icc_succ_top (by omega)]
  have hshift : ∀ φ : ℝ → ℝ, Measurable φ → Integrable (fun ω => φ (X 1 ω)) μ →
      ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Icc 1 n, φ (X i ω)) / n) atTop
        (nhds (∫ ω, φ (X 0 ω) ∂μ)) := by
    intro φ hφ hint
    have H := strong_law_ae_real (μ := μ) (fun i ω => φ (X (i + 1) ω)) hint
      (fun i j hij => (hind.indepFun (show i + 1 ≠ j + 1 by omega)).comp hφ hφ)
      (fun i => ((hid (i + 1)).trans (hid 1).symm).comp hφ)
    filter_upwards [H] with ω hω
    have e : ∫ ω, φ (X (0 + 1) ω) ∂μ = ∫ ω, φ (X 0 ω) ∂μ := ((hid 1).comp hφ).integral_eq
    rw [e] at hω
    exact hω.congr fun n => by rw [hsum (fun i => φ (X i ω))]
  have h1 := hshift id measurable_id ((hL 1).integrable one_le_two)
  have h2 := hshift (fun x => x ^ 2) (by fun_prop) (hL 1).integrable_sq
  simp only [id_eq] at h1
  rw [hm] at h1
  rw [hsq] at h2
  -- the squares of `Z`, one residue class at a time
  set Z : ℕ → Ω → ℝ := fun s ω => Zs h coef (fun i => X i ω) s with hZ
  set E := Gh h * σ2 + Ah h ^ 2 * m ^ 2 with hE
  set φ : (Fin h → ℝ) → ℝ := fun w => (∑ j : Fin h, coef j * w j) ^ 2 with hφ
  have hφm : Measurable φ := by
    rw [hφ]; fun_prop
  set V : ℕ → Ω → (Fin h → ℝ) := fun s ω j => X (s - j) ω with hV
  have hVm : ∀ s, Measurable (V s) := fun s => measurable_pi_iff.2 fun j => hXm _
  have hZV : ∀ s, h ≤ s → ∀ ω, Z s ω ^ 2 = φ (V s ω) := by
    intro s hs ω
    simp only [hZ, hφ, hV, Zs]
    rw [← Fin.sum_univ_eq_sum_range (fun j => coef j * pad (fun i => X i ω) (s - j))]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    have := j.isLt
    simp [pad, show s - (j : ℕ) ≠ 0 by omega]
  have hinj : ∀ s, h ≤ s → Function.Injective fun j : Fin h => s - (j : ℕ) := by
    intro s hs a b hab
    have := a.isLt
    have := b.isLt
    exact Fin.ext (by simp only at hab; omega)
  have hmap : ∀ s, h ≤ s → μ.map (V s) = Measure.pi (fun _ : Fin h => μ.map (X 0)) := by
    intro s hs
    have := (hind.precomp (hinj s hs)).map_fun_eq_pi_map (fun j => (hXm _).aemeasurable)
    rw [hV, this]
    exact congrArg Measure.pi (funext fun j => (hid _).map_eq)
  have hVid : ∀ s t, h ≤ s → h ≤ t → IdentDistrib (V s) (V t) μ μ := fun s t hs ht =>
    ⟨(hVm s).aemeasurable, (hVm t).aemeasurable, (hmap s hs).trans (hmap t ht).symm⟩
  have hZb : ∀ᵐ ω ∂μ, ∀ s, Z s ω ^ 2 ≤ (Ah h * v) ^ 2 :=
    Zs_bdd hv fun i _ => hbdi i
  have hmean : ∀ s, h ≤ s → ∫ ω, Z s ω ^ 2 ∂μ = E := by
    intro s hs
    set T : Ω → ℝ := ∑ j ∈ range h, fun ω => coef j * X (s - j) ω with hT
    have hTs : ∀ ω, T ω = Z s ω := by
      intro ω
      rw [hT, Finset.sum_apply]
      simp only [hZ, Zs]
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.1 hj
      simp [pad, show s - j ≠ 0 by omega]
    have hTm : ∀ j ∈ range h, MemLp (fun ω => coef j * X (s - j) ω) 2 μ := fun j _ =>
      (hL _).const_mul _
    have hvarT : variance T μ = Gh h * σ2 := by
      rw [hT, IndepFun.variance_sum hTm fun a ha b hb hab => ?_]
      · simp only [variance_const_mul, hvi, ← sum_mul]
        rfl
      · have a1 := mem_range.1 ha
        have b1 := mem_range.1 hb
        exact (hind.indepFun (show s - a ≠ s - b by omega)).comp
          (measurable_const_mul _) (measurable_const_mul _)
    have hmT : ∫ ω, T ω ∂μ = Ah h * m := by
      simp only [hT, Finset.sum_apply]
      rw [integral_finsetSum _ fun j hj => (hTm j hj).integrable one_le_two]
      simp only [integral_const_mul, hmi, ← sum_mul]
      rfl
    have hT2 : MemLp T 2 μ := memLp_finsetSum' _ hTm
    have := variance_eq_sub hT2
    rw [hvarT, hmT] at this
    change Gh h * σ2 = (∫ ω, T ω ^ 2 ∂μ) - (Ah h * m) ^ 2 at this
    simp only [hTs] at this
    rw [hE]; nlinarith
  have h3 : ∀ r ∈ range h, ∀ᵐ ω ∂μ,
      Tendsto (fun K : ℕ => (∑ k ∈ range K, Z ((k + 1) * h + r) ω ^ 2) / K) atTop (nhds E) := by
    intro r _
    have hidx : ∀ k, h ≤ (k + 1) * h + r := fun k => by rw [Nat.succ_mul]; omega
    set Y : ℕ → Ω → ℝ := fun k ω => φ (V ((k + 1) * h + r) ω) with hY
    have hYm : ∀ k, Measurable (Y k) := fun k => hφm.comp (hVm _)
    have hint : Integrable (Y 0) μ := by
      refine Integrable.of_bound (hYm 0).aestronglyMeasurable ((Ah h * v) ^ 2) ?_
      filter_upwards [hZb] with ω hω
      have e : Y 0 ω = Z ((0 + 1) * h + r) ω ^ 2 := (hZV _ (hidx 0) ω).symm
      rw [e, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hω _
    have hindep : Pairwise (fun a b => Y a ⟂ᵢ[μ] Y b) := by
      intro a b hab
      have key : ∀ a b : ℕ, a < b → Y a ⟂ᵢ[μ] Y b := by
        intro a b hlt
        set sa := (a + 1) * h + r with hsa
        set sb := (b + 1) * h + r with hsb
        have hgap : sa + h ≤ sb := by
          have := Nat.mul_le_mul_right h (show a + 1 + 1 ≤ b + 1 by omega)
          rw [Nat.succ_mul (a + 1)] at this
          omega
        set S := Ioc (sa - h) sa with hS
        set T := Ioc (sb - h) sb with hTT
        have hdis : Disjoint S T := by
          rw [Finset.disjoint_left]
          intro i hi hi'
          rw [hS, mem_Ioc] at hi
          rw [hTT, mem_Ioc] at hi'
          omega
        have hmemS : ∀ j : Fin h, sa - (j : ℕ) ∈ S := fun j => by
          have := j.isLt
          have := hidx a
          rw [hS, mem_Ioc]; omega
        have hmemT : ∀ j : Fin h, sb - (j : ℕ) ∈ T := fun j => by
          have := j.isLt
          have := hidx b
          rw [hTT, mem_Ioc]; omega
        have := hind.indepFun_finset S T hdis hXm
        exact this.comp
          (φ := fun w : S → ℝ => φ fun j => w ⟨sa - (j : ℕ), hmemS j⟩)
          (ψ := fun w : T → ℝ => φ fun j => w ⟨sb - (j : ℕ), hmemT j⟩)
          (hφm.comp (measurable_pi_iff.2 fun _ => measurable_pi_apply _))
          (hφm.comp (measurable_pi_iff.2 fun _ => measurable_pi_apply _))
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact key a b hlt
      · exact (key b a hlt).symm
    have H := strong_law_ae_real (μ := μ) Y hint hindep
      (fun k => (hVid _ _ (hidx k) (hidx 0)).comp hφm)
    have eI : ∫ ω, Y 0 ω ∂μ = E := by
      rw [← hmean _ (hidx 0)]
      exact integral_congr_ae (Eventually.of_forall fun ω => (hZV _ (hidx 0) ω).symm)
    filter_upwards [H] with ω hω
    rw [eI] at hω
    refine hω.congr fun K => ?_
    congr 1
    exact sum_congr rfl fun k _ => (hZV _ (hidx k) ω).symm
  have h3' := (ae_ball_iff (range h).countable_toSet).2 h3
  filter_upwards [h1, h2, h3', hZb] with ω a1 a2 a3 a4
  refine ⟨a1, ?_, a2⟩
  refine cesaro_blocks h hh (fun s => Z s ω ^ 2) ((Ah h * v) ^ 2) E (fun _ => sq_nonneg _) a4 ?_
  have H := tendsto_finsetSum (range h) fun r hr => a3 r hr
  rw [sum_const, card_range, nsmul_eq_mul] at H
  refine H.congr fun K => ?_
  rw [← sum_div, sum_comm]

/-- **The comparison for independent, identically distributed scores.** For `h ≥ 2`, a score
bound `v > 0` and a lower bound `σ0 > 0` on the standard deviation there is `m0 > 0` such that
for every iid law with mean `m` in `(0, m0)`: some admissible `(lambda, eta)` has a limit rate
above the supremum for splitting, and almost surely `log F_{n+h-1}/n` and
`log F^split_{n+h-1}/n` converge to these rates. -/
theorem iid_more_powerful_than_splitting
    (h : ℕ) (hh : 2 ≤ h) (v σ0 : ℝ) (hv : 0 < v) (hσ : 0 < σ0) :
    ∃ m0 : ℝ, 0 < m0 ∧ ∀ (m σ2 : ℝ), 0 < m → m < m0 → σ0 ^ 2 ≤ σ2 →
      ∃ lam η : ℝ, 0 < η ∧ 0 < lam ∧ y0 h v η lam < 1 ∧ CondC' h v η lam ∧
        splitSup h v m (σ2 + m ^ 2) < wnRate h η lam m (Gh h * σ2 + Ah h ^ 2 * m ^ 2) ∧
        ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
          (X : ℕ → Ω → ℝ), (∀ i, Measurable (X i)) → iIndepFun X μ →
          (∀ i, IdentDistrib (X i) (X 0) μ μ) → (∀ᵐ ω ∂μ, |X 0 ω| ≤ v) →
          ∫ ω, X 0 ω ∂μ = m → variance (X 0) μ = σ2 →
          ∀ᵐ ω ∂μ,
            Tendsto (fun n : ℕ => Real.log (F2 h v η lam (n + (h - 1)) (fun i => X i ω)) / n)
                atTop (nhds (wnRate h η lam m (Gh h * σ2 + Ah h ^ 2 * m ^ 2))) ∧
              ∀ lam', 0 < lam' → lam' * v < 1 →
                Tendsto (fun n : ℕ => Real.log (Fs h v lam' (n + (h - 1)) (fun i => X i ω)) / n)
                  atTop (nhds (splitRate h v lam' m (σ2 + m ^ 2))) := by
  have hh1 : 1 ≤ h := by omega
  have hG : 0 < Gh h := lt_of_lt_of_le one_pos (one_le_Gh hh1)
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh1
  have hG2 : 0 < Gh h ^ 2 := by positivity
  have hGh := Gh_sq_lt h hh
  have hA : 0 < Ah h := by
    have := single_le_sum (f := coef) (fun j _ => coef_nonneg j)
      (show (0 : ℕ) ∈ range h from mem_range.2 hh1)
    rw [coef_zero] at this
    exact lt_of_lt_of_le one_pos this
  set η := ((h : ℝ) / Gh h ^ 2 - 1) / 2 with hη
  have hr : 1 < (h : ℝ) / Gh h ^ 2 := by rwa [one_lt_div hG2]
  have hη0 : 0 < η := by rw [hη]; linarith
  have hηG : (1 + η) * Gh h ^ 2 = (h + Gh h ^ 2) / 2 := by
    have := hG.ne'
    rw [hη]; field_simp; ring
  obtain ⟨lam0, hl0, H⟩ := exists_condC' h hh1 v η hv.le hη0
  have h1η : 0 < 1 + η := by linarith
  have hk : 0 < kap h η := mul_pos hG h1η
  set K := ((h : ℝ) - Gh h ^ 2) * σ0 ^ 2 / (2 * ((1 + η) * Gh h * Ah h ^ 2)) with hK
  have hKd : 0 < 2 * ((1 + η) * Gh h * Ah h ^ 2) := by positivity
  have hK0 : 0 < K := div_pos (mul_pos (by linarith) (by positivity)) hKd
  set L := lam0 * (kap h η * (Gh h * σ0 ^ 2)) with hL
  have hL0 : 0 < L := by positivity
  refine ⟨min 1 (min K L), lt_min one_pos (lt_min hK0 hL0), fun m σ2 hm hm0 hσ2 => ?_⟩
  have hm1 : m < 1 := lt_of_lt_of_le hm0 (min_le_left _ _)
  have hmK : m < K := lt_of_lt_of_le hm0 ((min_le_right _ _).trans (min_le_left _ _))
  have hmL : m < L := lt_of_lt_of_le hm0 ((min_le_right _ _).trans (min_le_right _ _))
  have hσ0 : 0 < σ2 := lt_of_lt_of_le (by positivity) hσ2
  set s2 := Gh h * σ2 + Ah h ^ 2 * m ^ 2 with hs2
  set m2 := σ2 + m ^ 2 with hm2
  have hs : 0 < s2 := add_pos_of_pos_of_nonneg (mul_pos hG hσ0) (by positivity)
  have hm20 : 0 < m2 := add_pos_of_pos_of_nonneg hσ0 (sq_nonneg _)
  have hsG : Gh h * σ0 ^ 2 ≤ s2 :=
    (mul_le_mul_of_nonneg_left hσ2 hG.le).trans (le_add_of_nonneg_right (by positivity))
  have hlt : (1 + η) * Gh h * s2 < h * m2 := by
    have e : (1 + η) * Gh h * s2
        = (1 + η) * Gh h ^ 2 * σ2 + (1 + η) * Gh h * Ah h ^ 2 * m ^ 2 := by rw [hs2]; ring
    have h1 : m ^ 2 ≤ m := by nlinarith
    have h2 : m * (2 * ((1 + η) * Gh h * Ah h ^ 2)) < ((h : ℝ) - Gh h ^ 2) * σ0 ^ 2 := by
      rwa [hK, lt_div_iff₀ hKd] at hmK
    have h3 : (1 + η) * Gh h * Ah h ^ 2 * m ^ 2 ≤ (1 + η) * Gh h * Ah h ^ 2 * m :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : ((h : ℝ) - Gh h ^ 2) * σ0 ^ 2 ≤ ((h : ℝ) - Gh h ^ 2) * σ2 :=
      mul_le_mul_of_nonneg_left hσ2 (by linarith)
    have h5 : 0 ≤ (h : ℝ) * m ^ 2 := by positivity
    rw [e, hηG, hm2]
    nlinarith
  set lam := m / (kap h η * s2) with hlam
  have hks : 0 < kap h η * s2 := mul_pos hk hs
  have hlam0 : 0 < lam := div_pos hm hks
  have hlam1 : lam < lam0 := by
    rw [hlam, div_lt_iff₀ hks]
    exact lt_of_lt_of_le hmL (by rw [hL]; gcongr)
  obtain ⟨hy, hC⟩ := H lam hlam0 hlam1
  refine ⟨lam, η, hη0, hlam0, hy, hC, lt_of_le_of_lt (splitSup_le h hh1 v m m2 hv hm20)
    (lt_wnRate h hh1 η m s2 m2 hη0 hm hs hlt), ?_⟩
  intro Ω mΩ μ _ X hXm hind hid hbd hmean hvar
  filter_upwards [iid_averages h hh1 v m σ2 μ X hXm hind hid hbd hmean hvar] with ω hω
  exact ⟨tendsto_log_F2 h v η lam m s2 _ hω.1 hω.2.1,
    fun lam' _ h2 => tendsto_log_Fs h v lam' m m2 h2 _ hω.1 hω.2.2⟩

end WeakNull

#print axioms WeakNull.coef_conv
#print axioms WeakNull.theorem1_setIntegral
#print axioms WeakNull.theorem1_condExp
#print axioms WeakNull.lemma_block
#print axioms WeakNull.theorem2_eprocess
#print axioms WeakNull.exists_condC
#print axioms WeakNull.Fproc_settled
#print axioms WeakNull.Fproc_measurable
#print axioms WeakNull.theorem1_two
#print axioms WeakNull.rev_eq_sum_coef
#print axioms WeakNull.blockless_eprocess
#print axioms WeakNull.exists_condC'
#print axioms WeakNull.F2_settled
#print axioms WeakNull.F2_measurable
#print axioms WeakNull.Gh_two
#print axioms WeakNull.Ah_two
#print axioms WeakNull.ville
#print axioms WeakNull.confidence_sequence
#print axioms WeakNull.split_eprocess
#print axioms WeakNull.average_eprocess
#print axioms WeakNull.log_average_ge
#print axioms WeakNull.Fs_settled
#print axioms WeakNull.tendsto_log_F2
#print axioms WeakNull.tendsto_log_Fs
#print axioms WeakNull.splitSup_le
#print axioms WeakNull.more_powerful_than_splitting
#print axioms WeakNull.Gh_sq_lt
#print axioms WeakNull.Gh_lt
#print axioms WeakNull.iid_averages
#print axioms WeakNull.iid_more_powerful_than_splitting
