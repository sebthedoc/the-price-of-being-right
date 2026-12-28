import Mathlib

/-!
Global convergence in the search market with several assets and one pool of buyers
(Duffie, Garleanu, Pedersen; Belanger, Giroux, Moisan-Poisson; Belanger, Ndoune),
trade rate `lam i * x i * y i`, any finite set of assets.

`x i` buyers of asset `i`, `y i` sellers, `m i` supply, `z = A - ∑ x`, `A = 1 - ∑ m`.
-/

open Set Filter Topology
open scoped BigOperators

namespace SearchMarket

variable {ι : Type*} [Fintype ι]

structure Params (ι : Type*) [Fintype ι] where
  a : ι → ℝ
  b : ι → ℝ
  c : ι → ℝ
  d : ι → ℝ
  m : ι → ℝ
  lam : ι → ℝ
  ha : ∀ i, 0 < a i
  hb : ∀ i, 0 < b i
  hc : ∀ i, 0 < c i
  hd : ∀ i, 0 < d i
  hm : ∀ i, 0 < m i
  hlam : ∀ i, 0 < lam i
  hA : 0 < 1 - ∑ i, m i

abbrev St (ι : Type*) := (ι → ℝ) × (ι → ℝ)

variable (p : Params ι)

def A : ℝ := 1 - ∑ i, p.m i

def z (s : St ι) : ℝ := A p - ∑ i, s.1 i

/-- The vector field. -/
def F (s : St ι) : St ι :=
  (fun i => p.a i * z p s - p.b i * s.1 i - p.lam i * s.1 i * s.2 i,
   fun i => p.d i * p.m i - (p.c i + p.d i) * s.2 i - p.lam i * s.1 i * s.2 i)

/-- The state space. -/
def S : Set (St ι) :=
  {s | (∀ i, 0 ≤ s.1 i) ∧ (∑ i, s.1 i) ≤ A p ∧ ∀ i, 0 ≤ s.2 i ∧ s.2 i ≤ p.m i}

/-- A solution of the ODE on `[0, ∞)`. -/
def IsSol (s : ℝ → St ι) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt s (F p (s t)) (Ici 0) t

/-! ### Two comparison lemmas -/

lemma all_pos {κ : Type*} [Finite κ] (u u' : κ → ℝ → ℝ) (T : ℝ)
    (hu : ∀ j t, 0 ≤ t → HasDerivWithinAt (u j) (u' j t) (Ici 0) t)
    (h0 : ∀ j, 0 < u j 0)
    (hbd : ∀ j t, 0 < t → t ≤ T → u j t = 0 → (∀ k, 0 ≤ u k t) → 0 < u' j t) :
    ∀ t ∈ Icc 0 T, ∀ j, 0 < u j t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t1, ht1, j1, hj1⟩ := hcon
  set B : Set ℝ := ⋃ j, {t ∈ Icc 0 T | u j t ≤ 0} with hB
  have hcont : ∀ j, ContinuousOn (u j) (Icc 0 T) := fun j t ht =>
    ((hu j t ht.1).continuousWithinAt).mono (fun _ h => h.1)
  have hBc : IsCompact B := by
    have hcl : IsClosed B := by
      refine isClosed_iUnion_of_finite (fun j => ?_)
      exact (hcont j).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0:ℝ)))
    refine isCompact_Icc.of_isClosed_subset hcl (fun t ht => ?_) (s := Icc 0 T)
    obtain ⟨j, hj⟩ := mem_iUnion.1 ht
    exact hj.1
  have hBne : B.Nonempty := ⟨t1, mem_iUnion.2 ⟨j1, ht1, hj1⟩⟩
  obtain ⟨t0, ht0B, ht0min⟩ := hBc.exists_isLeast hBne
  obtain ⟨j, ht0I, hjle⟩ := mem_iUnion.1 ht0B
  have ht0pos : 0 < t0 := by
    rcases lt_or_eq_of_le ht0I.1 with h | h
    · exact h
    · rw [← h] at hjle
      exact absurd (h0 j) (not_lt.2 hjle)
  have hbefore : ∀ k, ∀ r ∈ Ico 0 t0, 0 < u k r := by
    intro k r hr
    by_contra h
    have : r ∈ B := mem_iUnion.2 ⟨k, ⟨hr.1, le_trans hr.2.le ht0I.2⟩, not_lt.1 h⟩
    exact absurd (ht0min this) (not_le.2 hr.2)
  have hne : (𝓝[Ico 0 t0] t0).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico (ne_of_lt ht0pos)]
    exact ⟨ht0pos.le, le_rfl⟩
  have hnonneg : ∀ k, 0 ≤ u k t0 := by
    intro k
    have h1 : Tendsto (u k) (𝓝[Ico 0 t0] t0) (𝓝 (u k t0)) :=
      ((hu k t0 ht0pos.le).continuousWithinAt).mono (fun _ h => h.1)
    refine ge_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hbefore k r hr).le
  have hzero : u j t0 = 0 := le_antisymm hjle (hnonneg j)
  have hder := hbd j t0 ht0pos ht0I.2 hzero hnonneg
  have h2 : HasDerivWithinAt (u j) (u' j t0) (Ico 0 t0) t0 :=
    (hu j t0 ht0pos.le).mono (fun _ h => h.1)
  rw [hasDerivWithinAt_iff_tendsto_slope] at h2
  have hset : Ico 0 t0 \ {t0} = Ico 0 t0 := by
    ext r
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, ne_of_lt h.2⟩
  rw [hset] at h2
  have : u' j t0 ≤ 0 := by
    refine le_of_tendsto h2 ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [slope_def_field, hzero, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hbefore j r hr).le (by linarith [hr.2])
  linarith

lemma lower_bound (u u' : ℝ → ℝ) (s q r : ℝ) (hq : 0 < q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hu : ∀ t, 0 ≤ t → HasDerivWithinAt u (u' t) (Ici 0) t)
    (hineq : ∀ t, s ≤ t → r - q * u t ≤ u' t) (h0 : 0 ≤ u s) :
    ∀ t, s + 1 / q ≤ t → r / (2 * q) ≤ u t := by
  intro t ht
  have hq1 : 0 < 1 / q := by positivity
  have hst : s ≤ t := by linarith
  set h : ℝ → ℝ := fun t => (u t - r / q) * Real.exp (q * t) with hh
  have hder : ∀ τ, 0 ≤ τ → HasDerivWithinAt h
      (u' τ * Real.exp (q * τ) + (u τ - r / q) * (Real.exp (q * τ) * q)) (Ici 0) τ := by
    intro τ hτ
    have h1 : HasDerivWithinAt (fun t => u t - r / q) (u' τ) (Ici 0) τ :=
      (hu τ hτ).sub_const _
    have h2 : HasDerivWithinAt (fun t => Real.exp (q * t)) (Real.exp (q * τ) * q) (Ici 0) τ := by
      have := ((hasDerivAt_id τ).const_mul q).exp
      simp only [id, mul_one] at this
      exact this.hasDerivWithinAt
    exact h1.mul h2
  have hmono : MonotoneOn h (Ici s) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici s)
      (fun τ hτ => ((hder τ (le_trans hs hτ)).continuousWithinAt).mono
        (Ici_subset_Ici.2 hs))
      (f' := fun τ => u' τ * Real.exp (q * τ) + (u τ - r / q) * (Real.exp (q * τ) * q))
      (fun τ hτ => ?_) (fun τ hτ => ?_)
    · rw [interior_Ici] at hτ ⊢
      exact (hder τ (le_trans hs (le_of_lt hτ))).mono
        (fun x hx => le_trans hs (le_of_lt hx))
    · rw [interior_Ici] at hτ
      have h1 := hineq τ (le_of_lt hτ)
      have h2 : u' τ * Real.exp (q * τ) + (u τ - r / q) * (Real.exp (q * τ) * q)
          = (u' τ + q * u τ - r) * Real.exp (q * τ) := by
        field_simp
        ring
      rw [h2]
      exact mul_nonneg (by linarith) (Real.exp_pos _).le
  have h3 : h s ≤ h t := hmono self_mem_Ici hst hst
  have hrq : 0 ≤ r / q := div_nonneg hr hq.le
  have h4 : -(r / q) * Real.exp (q * s) ≤ (u t - r / q) * Real.exp (q * t) := by
    refine le_trans ?_ h3
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have h5 : Real.exp (q * s) * 2 ≤ Real.exp (q * t) := by
    have h6 : q * s + 1 ≤ q * t := by
      have := mul_le_mul_of_nonneg_left ht hq.le
      rwa [mul_add, mul_one_div_cancel hq.ne'] at this
    have h7 : (2:ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1:ℝ)
      linarith
    calc Real.exp (q * s) * 2 ≤ Real.exp (q * s) * Real.exp 1 :=
          mul_le_mul_of_nonneg_left h7 (Real.exp_pos _).le
      _ = Real.exp (q * s + 1) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (q * t) := Real.exp_le_exp.2 h6
  have h8 : r / (2 * q) = r / q / 2 := by field_simp
  rw [h8]
  have h9 : 0 ≤ (u t - r / q / 2) * Real.exp (q * t) := by
    have := mul_le_mul_of_nonneg_left h5 hrq
    nlinarith
  have := nonneg_of_mul_nonneg_left h9 (Real.exp_pos _)
  linarith

/-! ### Components of a solution -/

variable {p}

lemma sol_x {s : ℝ → St ι} (h : IsSol p s) (i : ι) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => (s t).1 i) ((F p (s t)).1 i) (Ici 0) t :=
  hasDerivWithinAt_pi.1
    ((ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).hasFDerivAt.comp_hasDerivWithinAt t (h t ht)) i

lemma sol_y {s : ℝ → St ι} (h : IsSol p s) (i : ι) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => (s t).2 i) ((F p (s t)).2 i) (Ici 0) t :=
  hasDerivWithinAt_pi.1
    ((ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)).hasFDerivAt.comp_hasDerivWithinAt t (h t ht)) i

lemma sol_z {s : ℝ → St ι} (h : IsSol p s) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => z p (s t)) (-∑ i, (F p (s t)).1 i) (Ici 0) t := by
  unfold z
  exact (HasDerivWithinAt.fun_sum (fun i _ => sol_x h i t ht)).const_sub _

lemma sum_F1 (s : St ι) :
    -∑ i, (F p s).1 i = (∑ i, (p.b i + p.lam i * s.2 i) * s.1 i) - (∑ i, p.a i) * z p s := by
  simp only [F]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma bounded_on {g : ℝ → ℝ} {T : ℝ} (hg : ∀ t, 0 ≤ t → ContinuousWithinAt g (Ici 0) t) :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, |g t| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    (f := g) (fun t ht => (hg t ht.1).mono (fun _ h => h.1))
  refine ⟨max M 0, le_max_right _ _, fun t ht => ?_⟩
  have := hM t ht
  rw [Real.norm_eq_abs] at this
  exact le_trans this (le_max_left _ _)

/-! ### Invariance of `S` -/

lemma y_nonneg {s : ℝ → St ι} (h : IsSol p s) (h0 : s 0 ∈ S p) (i : ι) (T : ℝ) (hT : 0 ≤ T) :
    0 ≤ (s T).2 i := by
  obtain ⟨M, hM0, hM⟩ := bounded_on (g := fun t => (s t).1 i) (T := T)
    (fun t ht => (sol_x h i t ht).continuousWithinAt)
  have hD : 0 < p.d i * p.m i := mul_pos (p.hd i) (p.hm i)
  have key : ∀ ε, 0 < ε → ε * (p.lam i * M) < p.d i * p.m i → 0 < (s T).2 i + ε := by
    intro ε hε hsmall
    have := all_pos (κ := Unit) (fun _ t => (s t).2 i + ε) (fun _ t => (F p (s t)).2 i) T
      (fun _ t ht => (sol_y h i t ht).add_const ε)
      (fun _ => by have := (h0.2.2 i).1; linarith)
      (fun _ t ht htT hz _ => by
        have hy : (s t).2 i = -ε := by linarith
        have hx := abs_le.1 (hM t ⟨ht.le, htT⟩)
        simp only [F]
        rw [hy]
        have h1 : 0 ≤ (p.c i + p.d i) * ε := mul_nonneg (by linarith [p.hc i, p.hd i]) hε.le
        have h2 : 0 ≤ p.lam i * ε * (M + (s t).1 i) :=
          mul_nonneg (mul_nonneg (p.hlam i).le hε.le) (by linarith [hx.1])
        nlinarith)
    exact this T ⟨hT, le_rfl⟩ ()
  by_contra hneg
  push Not at hneg
  have hden : 0 < p.lam i * M + 1 := by
    have := mul_nonneg (p.hlam i).le hM0
    linarith
  set ε := min (-(s T).2 i) (p.d i * p.m i / (p.lam i * M + 1)) with hε
  have hεpos : 0 < ε := lt_min (by linarith) (div_pos hD hden)
  have hsmall : ε * (p.lam i * M) < p.d i * p.m i := by
    have h1 : ε * (p.lam i * M + 1) ≤ p.d i * p.m i :=
      (le_div_iff₀ hden).1 (min_le_right _ _)
    nlinarith
  have := key ε hεpos hsmall
  have := min_le_left (-(s T).2 i) (p.d i * p.m i / (p.lam i * M + 1))
  rw [← hε] at this
  linarith

lemma xz_nonneg {s : ℝ → St ι} (h : IsSol p s) (h0 : s 0 ∈ S p) (T : ℝ) (hT : 0 ≤ T) :
    (∀ i, 0 ≤ (s T).1 i) ∧ 0 ≤ z p (s T) := by
  have hyb : ∀ i, ∃ M, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, |(s t).2 i| ≤ M := fun i =>
    bounded_on (g := fun t => (s t).2 i) (fun t ht => (sol_y h i t ht).continuousWithinAt)
  choose M hM0 hM using hyb
  set C : ℝ := (∑ i, p.a i) + (∑ i, (p.b i + p.lam i * M i)) + 1 with hC
  have hsa : 0 ≤ ∑ i, p.a i := Finset.sum_nonneg (fun i _ => (p.ha i).le)
  have hcoef : ∀ i, 0 < p.b i + p.lam i * M i := fun i => by
    have := mul_nonneg (p.hlam i).le (hM0 i)
    linarith [p.hb i]
  have hsc : 0 ≤ ∑ i, (p.b i + p.lam i * M i) := Finset.sum_nonneg (fun i _ => (hcoef i).le)
  have key : ∀ ε, 0 < ε → (∀ i, 0 < (s T).1 i + ε * Real.exp (C * T)) ∧
      0 < z p (s T) + ε * Real.exp (C * T) := by
    intro ε hε
    have hexp : ∀ t : ℝ, HasDerivWithinAt (fun t => ε * Real.exp (C * t))
        (ε * (Real.exp (C * t) * C)) (Ici 0) t := by
      intro t
      have := (((hasDerivAt_id t).const_mul C).exp).const_mul ε
      simp only [id, mul_one] at this
      exact this.hasDerivWithinAt
    let u : Option ι → ℝ → ℝ := fun j t =>
      (j.elim (z p (s t)) (fun i => (s t).1 i)) + ε * Real.exp (C * t)
    let u' : Option ι → ℝ → ℝ := fun j t =>
      (j.elim (-∑ i, (F p (s t)).1 i) (fun i => (F p (s t)).1 i)) + ε * (Real.exp (C * t) * C)
    have hpos := all_pos u u' T
      (fun j t ht => by
        cases j with
        | none => exact (sol_z h t ht).add (hexp t)
        | some i => exact (sol_x h i t ht).add (hexp t))
      (fun j => by
        have he : 0 < ε * Real.exp (C * 0) := mul_pos hε (Real.exp_pos _)
        cases j with
        | none =>
          have hz : 0 ≤ z p (s 0) := by
            unfold z; linarith [h0.2.1]
          simp only [u, Option.elim]; linarith
        | some i =>
          simp only [u, Option.elim]; linarith [h0.1 i])
      (fun j t ht htT hzero hnn => by
        set E := ε * Real.exp (C * t) with hE
        have hEpos : 0 < E := mul_pos hε (Real.exp_pos _)
        have hE' : ε * (Real.exp (C * t) * C) = E * C := by rw [hE]; ring
        have hy0 : ∀ i, 0 ≤ (s t).2 i := fun i => y_nonneg h h0 i t ht.le
        have hyM : ∀ i, (s t).2 i ≤ M i := fun i => (abs_le.1 (hM i t ⟨ht.le, htT⟩)).2
        cases j with
        | none =>
          have hz : z p (s t) = -E := by
            simp only [u, Option.elim] at hzero; linarith
          have hx : ∀ i, -E ≤ (s t).1 i := fun i => by
            have := hnn (some i)
            simp only [u, Option.elim] at this; linarith
          show 0 < -(∑ i, (F p (s t)).1 i) + ε * (Real.exp (C * t) * C)
          rw [hE', sum_F1, hz]
          have h1 : -(∑ i, (p.b i + p.lam i * M i)) * E
              ≤ ∑ i, (p.b i + p.lam i * (s t).2 i) * (s t).1 i := by
            rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
            refine Finset.sum_le_sum (fun i _ => ?_)
            have h2 : 0 ≤ p.b i + p.lam i * (s t).2 i := by
              have := mul_nonneg (p.hlam i).le (hy0 i)
              linarith [p.hb i]
            have h3 : p.b i + p.lam i * (s t).2 i ≤ p.b i + p.lam i * M i := by
              have := mul_le_mul_of_nonneg_left (hyM i) (p.hlam i).le
              linarith
            have h4 := mul_le_mul_of_nonneg_left (hx i) h2
            have h5 := mul_le_mul_of_nonneg_right h3 hEpos.le
            linarith
          have h6 : 0 < E * ((∑ i, p.a i) + (∑ i, p.a i) + 1) :=
            mul_pos hEpos (by linarith)
          rw [hC]
          nlinarith
        | some i =>
          have hx : (s t).1 i = -E := by
            simp only [u, Option.elim] at hzero; linarith
          have hz : -E ≤ z p (s t) := by
            have := hnn none
            simp only [u, Option.elim] at this; linarith
          show 0 < (F p (s t)).1 i + ε * (Real.exp (C * t) * C)
          rw [hE']
          simp only [F]
          rw [hx]
          have h1 : p.a i ≤ ∑ j, p.a j :=
            Finset.single_le_sum (fun j _ => (p.ha j).le) (Finset.mem_univ i)
          have h2 := mul_le_mul_of_nonneg_left hz (p.ha i).le
          have h3 : 0 ≤ p.b i * E := mul_nonneg (p.hb i).le hEpos.le
          have h4 : 0 ≤ p.lam i * E * (s t).2 i :=
            mul_nonneg (mul_nonneg (p.hlam i).le hEpos.le) (hy0 i)
          have h5 : 0 < E * (C - p.a i) := by
            refine mul_pos hEpos ?_
            rw [hC]; linarith
          nlinarith)
    have hT' := hpos T ⟨hT, le_rfl⟩
    exact ⟨fun i => hT' (some i), hT' none⟩
  have limit : ∀ v : ℝ, (∀ ε, 0 < ε → 0 < v + ε * Real.exp (C * T)) → 0 ≤ v := by
    intro v hv
    by_contra hneg
    push Not at hneg
    have he := Real.exp_pos (C * T)
    have := hv (-v / Real.exp (C * T)) (div_pos (by linarith) he)
    rw [div_mul_cancel₀ _ he.ne'] at this
    linarith
  exact ⟨fun i => limit _ (fun ε hε => (key ε hε).1 i), limit _ (fun ε hε => (key ε hε).2)⟩

theorem invariant {s : ℝ → St ι} (h : IsSol p s) (h0 : s 0 ∈ S p) (t : ℝ) (ht : 0 ≤ t) :
    s t ∈ S p := by
  have hxz := xz_nonneg h h0 t ht
  refine ⟨hxz.1, ?_, fun i => ⟨y_nonneg h h0 i t ht, ?_⟩⟩
  · have := hxz.2; unfold z at this; linarith
  · have hpos : ∀ ε, 0 < ε → 0 < p.m i - (s t).2 i + ε := by
      intro ε hε
      have := all_pos (κ := Unit) (fun _ t => p.m i - (s t).2 i + ε)
        (fun _ t => -(F p (s t)).2 i) t
        (fun _ τ hτ => ((sol_y h i τ hτ).const_sub _).add_const ε)
        (fun _ => by have := (h0.2.2 i).2; linarith)
        (fun _ τ hτ _ hz _ => by
          have hy : (s τ).2 i = p.m i + ε := by linarith
          have hx := (xz_nonneg h h0 τ hτ.le).1 i
          simp only [F]
          rw [hy]
          have h1 : 0 < p.c i * p.m i := mul_pos (p.hc i) (p.hm i)
          have h2 : 0 ≤ (p.c i + p.d i) * ε := mul_nonneg (by linarith [p.hc i, p.hd i]) hε.le
          have h3 : 0 ≤ p.lam i * (s τ).1 i * (p.m i + ε) :=
            mul_nonneg (mul_nonneg (p.hlam i).le hx) (by linarith [p.hm i])
          nlinarith)
      exact this t ⟨ht, le_rfl⟩ ()
    by_contra hneg
    push Not at hneg
    have := hpos (((s t).2 i - p.m i) / 2) (by linarith)
    linarith

/-! ### Eventual lower bounds -/

lemma eventual_bounds {s : ℝ → St ι} (h : IsSol p s) (h0 : s 0 ∈ S p)
    (lx ly : ι → ℝ) (lz : ℝ)
    (hly : ∀ i, ly i = p.d i * p.m i / (2 * (p.c i + p.d i + p.lam i * A p)))
    (β : ℝ) (hβ : 0 < β) (hβb : ∀ i, β ≤ p.b i)
    (hlz : lz = β * A p / (2 * (β + ∑ i, p.a i)))
    (hlx : ∀ i, lx i = p.a i * lz / (2 * (p.b i + p.lam i * p.m i))) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t →
      (∀ i, lx i ≤ (s t).1 i) ∧ (∀ i, ly i ≤ (s t).2 i) ∧ lz ≤ z p (s t) := by
  have hApos : 0 < A p := p.hA
  have hsa : 0 ≤ ∑ i, p.a i := Finset.sum_nonneg (fun i _ => (p.ha i).le)
  have hin := fun t ht => invariant h h0 t ht
  have hqy : ∀ i, 0 < p.c i + p.d i + p.lam i * A p := fun i => by
    have := mul_pos (p.hlam i) hApos
    linarith [p.hc i, p.hd i]
  have hxA : ∀ t, 0 ≤ t → ∀ i, (s t).1 i ≤ A p := fun t ht i =>
    le_trans (Finset.single_le_sum (fun j _ => (hin t ht).1 j) (Finset.mem_univ i)) (hin t ht).2.1
  have hy : ∀ i t, 0 + 1 / (p.c i + p.d i + p.lam i * A p) ≤ t → ly i ≤ (s t).2 i := by
    intro i t ht
    rw [hly]
    refine lower_bound (fun t => (s t).2 i) (fun t => (F p (s t)).2 i) 0
      (p.c i + p.d i + p.lam i * A p) (p.d i * p.m i) (hqy i)
      (mul_pos (p.hd i) (p.hm i)).le le_rfl (fun τ hτ => sol_y h i τ hτ) (fun τ hτ => ?_)
      (h0.2.2 i).1 t ht
    have h1 := ((hin τ hτ).2.2 i).1
    have h2 := mul_nonneg (mul_nonneg (p.hlam i).le h1) (sub_nonneg.2 (hxA τ hτ i))
    simp only [F]
    nlinarith
  have hqz : 0 < β + ∑ i, p.a i := by linarith
  have hz : ∀ t, 0 + 1 / (β + ∑ i, p.a i) ≤ t → lz ≤ z p (s t) := by
    intro t ht
    rw [hlz]
    refine lower_bound (fun t => z p (s t)) (fun t => -∑ i, (F p (s t)).1 i) 0
      (β + ∑ i, p.a i) (β * A p) hqz (mul_pos hβ hApos).le le_rfl
      (fun τ hτ => sol_z h τ hτ) (fun τ hτ => ?_)
      (by have := h0.2.1; unfold z; linarith) t ht
    have h1 : β * (∑ i, (s τ).1 i) ≤ ∑ i, (p.b i + p.lam i * (s τ).2 i) * (s τ).1 i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      refine mul_le_mul_of_nonneg_right ?_ ((hin τ hτ).1 i)
      have := mul_nonneg (p.hlam i).le ((hin τ hτ).2.2 i).1
      linarith [hβb i]
    have h2 : (∑ i, (s τ).1 i) = A p - z p (s τ) := by unfold z; ring
    rw [h2] at h1
    rw [sum_F1]
    nlinarith
  have hlzpos : 0 < lz := by
    rw [hlz]; exact div_pos (mul_pos hβ hApos) (by linarith)
  have hqx : ∀ i, 0 < p.b i + p.lam i * p.m i := fun i => by
    have := mul_pos (p.hlam i) (p.hm i)
    linarith [p.hb i]
  set T1 : ℝ := 1 / (β + ∑ i, p.a i) with hT1
  have hT1pos : 0 < T1 := div_pos one_pos hqz
  have hx : ∀ i t, T1 + 1 / (p.b i + p.lam i * p.m i) ≤ t → lx i ≤ (s t).1 i := by
    intro i t ht
    rw [hlx]
    refine lower_bound (fun t => (s t).1 i) (fun t => (F p (s t)).1 i) T1
      (p.b i + p.lam i * p.m i) (p.a i * lz) (hqx i)
      (mul_pos (p.ha i) hlzpos).le hT1pos.le (fun τ hτ => sol_x h i τ hτ) (fun τ hτ => ?_)
      ((hin T1 hT1pos.le).1 i) t ht
    have hτ0 : 0 ≤ τ := le_trans hT1pos.le hτ
    have h1 := hz τ (by rw [zero_add]; exact hτ)
    have h2 := mul_le_mul_of_nonneg_left h1 (p.ha i).le
    have h3 := mul_nonneg (mul_nonneg (p.hlam i).le ((hin τ hτ0).1 i))
      (sub_nonneg.2 ((hin τ hτ0).2.2 i).2)
    simp only [F]
    nlinarith
  set T : ℝ := T1 + ∑ i, (1 / (p.c i + p.d i + p.lam i * A p) + 1 / (p.b i + p.lam i * p.m i))
    with hT
  have hterm : ∀ i, 0 ≤ 1 / (p.c i + p.d i + p.lam i * A p) + 1 / (p.b i + p.lam i * p.m i) :=
    fun i => add_nonneg (div_pos one_pos (hqy i)).le (div_pos one_pos (hqx i)).le
  have hsum : ∀ i, 1 / (p.c i + p.d i + p.lam i * A p) + 1 / (p.b i + p.lam i * p.m i)
      ≤ ∑ i, (1 / (p.c i + p.d i + p.lam i * A p) + 1 / (p.b i + p.lam i * p.m i)) :=
    fun i => Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ i)
  have hsum0 := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hterm i)
  refine ⟨T, by linarith, fun t ht => ⟨fun i => hx i t ?_, fun i => hy i t ?_, hz t ?_⟩⟩
  · have := hsum i
    have := (div_pos one_pos (hqy i)).le
    linarith
  · have := hsum i
    have := (div_pos one_pos (hqx i)).le
    linarith
  · rw [zero_add]; linarith

/-! ### The steady state -/

variable (p) in
/-- Positive root of `b x + lam D x / (g + lam x) = a w`. -/
noncomputable def xOf (i : ι) (w : ℝ) : ℝ :=
  (-(p.b i * (p.c i + p.d i) + p.lam i * (p.d i * p.m i) - p.a i * p.lam i * w) +
    Real.sqrt ((p.b i * (p.c i + p.d i) + p.lam i * (p.d i * p.m i) - p.a i * p.lam i * w) ^ 2
      + 4 * (p.b i * p.lam i) * (p.a i * w * (p.c i + p.d i)))) / (2 * (p.b i * p.lam i))

lemma xOf_spec (i : ι) (w : ℝ) (hw : 0 ≤ w) :
    0 ≤ xOf p i w ∧ p.a i * w - p.b i * xOf p i w
      - p.lam i * xOf p i w * (p.d i * p.m i / (p.c i + p.d i + p.lam i * xOf p i w)) = 0 := by
  have hg : 0 < p.c i + p.d i := by linarith [p.hc i, p.hd i]
  have hbl : 0 < p.b i * p.lam i := mul_pos (p.hb i) (p.hlam i)
  set B := p.b i * (p.c i + p.d i) + p.lam i * (p.d i * p.m i) - p.a i * p.lam i * w with hB
  set E := p.a i * w * (p.c i + p.d i) with hE
  have hE0 : 0 ≤ E := mul_nonneg (mul_nonneg (p.ha i).le hw) hg.le
  have hdisc : 0 ≤ B ^ 2 + 4 * (p.b i * p.lam i) * E :=
    add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hbl.le) hE0)
  set R := Real.sqrt (B ^ 2 + 4 * (p.b i * p.lam i) * E) with hR
  have hR2 : R ^ 2 = B ^ 2 + 4 * (p.b i * p.lam i) * E := Real.sq_sqrt hdisc
  have hRB : B ≤ R := by
    have h1 : |B| ≤ R := by
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hbl.le) hE0
      linarith
    exact le_trans (le_abs_self _) h1
  have hx : xOf p i w = (-B + R) / (2 * (p.b i * p.lam i)) := rfl
  set X := xOf p i w with hX
  have hX0 : 0 ≤ X := by
    rw [hx]; exact div_nonneg (by linarith) (by linarith)
  have hquad : p.b i * p.lam i * X ^ 2 + B * X - E = 0 := by
    have h1 : 2 * (p.b i * p.lam i) * X = -B + R := by
      rw [hx, mul_div_cancel₀]
      exact mul_ne_zero two_ne_zero hbl.ne'
    have h2 : (2 * (p.b i * p.lam i) * X + B) ^ 2 = B ^ 2 + 4 * (p.b i * p.lam i) * E := by
      rw [h1, ← hR2]; ring
    have h3 : 4 * (p.b i * p.lam i) * (p.b i * p.lam i * X ^ 2 + B * X - E) = 0 := by
      nlinarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 (by have := hbl; positivity)
    · exact h4
  refine ⟨hX0, ?_⟩
  have hden : 0 < p.c i + p.d i + p.lam i * X := by
    have := mul_nonneg (p.hlam i).le hX0
    linarith
  rw [hB, hE] at hquad
  have : p.a i * w - p.b i * X
      = p.lam i * X * (p.d i * p.m i) / (p.c i + p.d i + p.lam i * X) := by
    rw [eq_div_iff hden.ne']
    linear_combination -hquad
  rw [this]; ring

lemma exists_steady : ∃ e ∈ S p, F p e = 0 ∧ (∀ i, 0 ≤ e.1 i) := by
  have hcont : Continuous (fun w => w + ∑ i, xOf p i w) := by
    unfold xOf
    fun_prop
  have h00 : ∀ i, xOf p i 0 = 0 := by
    intro i
    have hB : 0 ≤ p.b i * (p.c i + p.d i) + p.lam i * (p.d i * p.m i) := by
      have h1 := mul_pos (p.hb i) (add_pos (p.hc i) (p.hd i))
      have h2 := mul_pos (p.hlam i) (mul_pos (p.hd i) (p.hm i))
      linarith
    simp [xOf, Real.sqrt_sq hB]
  have hApos : 0 < A p := p.hA
  have hmem : A p ∈ Icc ((fun w => w + ∑ i, xOf p i w) 0) ((fun w => w + ∑ i, xOf p i w) (A p)) := by
    constructor
    · simp [h00, hApos.le]
    · have := Finset.sum_nonneg (s := Finset.univ) (fun i _ => (xOf_spec (p := p) i (A p) hApos.le).1)
      simp only []
      linarith
  obtain ⟨w, hw, hweq⟩ := intermediate_value_Icc hApos.le hcont.continuousOn hmem
  simp only [] at hweq
  let e : St ι := (fun i => xOf p i w,
    fun i => p.d i * p.m i / (p.c i + p.d i + p.lam i * xOf p i w))
  have hz : z p e = w := by
    unfold z; simp only [e]; linarith
  have hden : ∀ i, 0 < p.c i + p.d i + p.lam i * xOf p i w := fun i => by
    have := mul_nonneg (p.hlam i).le (xOf_spec (p := p) i w hw.1).1
    linarith [p.hc i, p.hd i]
  have hx0 : ∀ i, 0 ≤ e.1 i := fun i => (xOf_spec (p := p) i w hw.1).1
  refine ⟨e, ⟨hx0, ?_, fun i => ⟨?_, ?_⟩⟩, ?_, hx0⟩
  · have := hz; unfold z at this; linarith [hw.1]
  · exact div_nonneg (mul_pos (p.hd i) (p.hm i)).le (hden i).le
  · show p.d i * p.m i / (p.c i + p.d i + p.lam i * xOf p i w) ≤ p.m i
    rw [div_le_iff₀ (hden i)]
    have h1 := mul_pos (p.hm i) (p.hc i)
    have h2 := mul_nonneg (p.hm i).le (mul_nonneg (p.hlam i).le (hx0 i))
    simp only [e] at h2
    nlinarith
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · show p.a i * z p e - p.b i * e.1 i - p.lam i * e.1 i * e.2 i = 0
      rw [hz]
      exact (xOf_spec (p := p) i w hw.1).2
    · show p.d i * p.m i - (p.c i + p.d i) * e.2 i - p.lam i * e.1 i * e.2 i = 0
      simp only [e]
      have := (hden i).ne'
      field_simp
      ring

/-- Two steady states with nonnegative buyer masses coincide. -/
lemma steady_unique (e e' : St ι) (hx : ∀ i, 0 ≤ e.1 i) (hx' : ∀ i, 0 ≤ e'.1 i)
    (h : F p e = 0) (h' : F p e' = 0) : e = e' := by
  have eqs : ∀ f : St ι, (∀ i, 0 ≤ f.1 i) → F p f = 0 → ∀ i,
      f.2 i = p.d i * p.m i / (p.c i + p.d i + p.lam i * f.1 i) ∧
      p.a i * z p f = p.b i * f.1 i +
        p.lam i * (p.d i * p.m i) * (f.1 i / (p.c i + p.d i + p.lam i * f.1 i)) := by
    intro f hf0 hf i
    have h1 : p.a i * z p f - p.b i * f.1 i - p.lam i * f.1 i * f.2 i = 0 :=
      congrFun (congrArg Prod.fst hf) i
    have h2 : p.d i * p.m i - (p.c i + p.d i) * f.2 i - p.lam i * f.1 i * f.2 i = 0 :=
      congrFun (congrArg Prod.snd hf) i
    have hden : 0 < p.c i + p.d i + p.lam i * f.1 i := by
      have := mul_nonneg (p.hlam i).le (hf0 i)
      linarith [p.hc i, p.hd i]
    have hy : f.2 i = p.d i * p.m i / (p.c i + p.d i + p.lam i * f.1 i) := by
      rw [eq_div_iff hden.ne']; linear_combination -h2
    refine ⟨hy, ?_⟩
    rw [hy] at h1
    have : p.lam i * (p.d i * p.m i) * (f.1 i / (p.c i + p.d i + p.lam i * f.1 i))
        = p.lam i * f.1 i * (p.d i * p.m i / (p.c i + p.d i + p.lam i * f.1 i)) := by ring
    rw [this]; linear_combination h1
  have mono : ∀ i (u v : ℝ), 0 ≤ u → u ≤ v →
      p.b i * u + p.lam i * (p.d i * p.m i) * (u / (p.c i + p.d i + p.lam i * u))
      ≤ p.b i * v + p.lam i * (p.d i * p.m i) * (v / (p.c i + p.d i + p.lam i * v)) := by
    intro i u v hu huv
    have hv : 0 ≤ v := le_trans hu huv
    have hg : 0 < p.c i + p.d i := by linarith [p.hc i, p.hd i]
    have hdu : 0 < p.c i + p.d i + p.lam i * u := by
      have := mul_nonneg (p.hlam i).le hu; linarith
    have hdv : 0 < p.c i + p.d i + p.lam i * v := by
      have := mul_nonneg (p.hlam i).le hv; linarith
    have h1 : u / (p.c i + p.d i + p.lam i * u) ≤ v / (p.c i + p.d i + p.lam i * v) := by
      rw [div_le_div_iff₀ hdu hdv]
      nlinarith [mul_le_mul_of_nonneg_right huv hg.le]
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_pos (p.hlam i) (mul_pos (p.hd i) (p.hm i))).le
    have h3 := mul_le_mul_of_nonneg_left huv (p.hb i).le
    linarith
  have lt_of : ∀ f g : St ι, (∀ i, 0 ≤ f.1 i) → (∀ i, 0 ≤ g.1 i) → F p f = 0 → F p g = 0 →
      ¬ z p f < z p g := by
    intro f g hf0 hg0 hf hg hlt
    have hle : ∀ i, f.1 i ≤ g.1 i := by
      intro i
      by_contra hc
      push Not at hc
      have h1 := mono i (g.1 i) (f.1 i) (hg0 i) hc.le
      rw [← (eqs f hf0 hf i).2, ← (eqs g hg0 hg i).2] at h1
      exact absurd (mul_lt_mul_of_pos_left hlt (p.ha i)) (not_lt.2 h1)
    have := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hle i)
    unfold z at hlt
    linarith
  have hz : z p e = z p e' :=
    le_antisymm (not_lt.1 (lt_of e' e hx' hx h' h)) (not_lt.1 (lt_of e e' hx hx' h h'))
  have hxe : e.1 = e'.1 := by
    funext i
    have key : ∀ f g : St ι, (∀ i, 0 ≤ f.1 i) → (∀ i, 0 ≤ g.1 i) → F p f = 0 → F p g = 0 →
        z p f = z p g → ¬ f.1 i < g.1 i := by
      intro f g hf0 hg0 hf hg hfg hlt
      have h1 := (eqs f hf0 hf i).2
      have h2 := (eqs g hg0 hg i).2
      rw [hfg, h2] at h1
      have hdf : 0 < p.c i + p.d i + p.lam i * f.1 i := by
        have := mul_nonneg (p.hlam i).le (hf0 i)
        linarith [p.hc i, p.hd i]
      have hdg : 0 < p.c i + p.d i + p.lam i * g.1 i := by
        have := mul_nonneg (p.hlam i).le (hg0 i)
        linarith [p.hc i, p.hd i]
      have h3 : f.1 i / (p.c i + p.d i + p.lam i * f.1 i)
          ≤ g.1 i / (p.c i + p.d i + p.lam i * g.1 i) := by
        rw [div_le_div_iff₀ hdf hdg]
        nlinarith [mul_le_mul_of_nonneg_right hlt.le (add_pos (p.hc i) (p.hd i)).le]
      have h4 := mul_le_mul_of_nonneg_left h3
        (mul_pos (p.hlam i) (mul_pos (p.hd i) (p.hm i))).le
      have h5 := mul_lt_mul_of_pos_left hlt (p.hb i)
      linarith
    exact le_antisymm (not_lt.1 (key e' e hx' hx h' h hz.symm)) (not_lt.1 (key e e' hx hx' h h' hz))
  refine Prod.ext hxe (funext fun i => ?_)
  rw [(eqs e hx h i).1, (eqs e' hx' h' i).1, congrFun hxe i]

/-! ### The Lyapunov function -/

variable (p) in
/-- `V = z ln z - z + ∑ [x ln (x (b + lam y) / a) - x - (D/b) ln y + (D/b + g/lam) ln (b + lam y)]` -/
noncomputable def V (s : St ι) : ℝ :=
  z p s * Real.log (z p s) - z p s +
  ∑ i, (s.1 i * Real.log (s.1 i * (p.b i + p.lam i * s.2 i) / p.a i) - s.1 i
    - p.d i * p.m i / p.b i * Real.log (s.2 i)
    + (p.d i * p.m i / p.b i + (p.c i + p.d i) / p.lam i) * Real.log (p.b i + p.lam i * s.2 i))

variable (p) in
/-- `-V'` -/
noncomputable def W (s : St ι) : ℝ :=
  ∑ i, ((s.1 i * (p.b i + p.lam i * s.2 i) - p.a i * z p s) *
        (Real.log (s.1 i * (p.b i + p.lam i * s.2 i)) - Real.log (p.a i * z p s))
    + ((F p s).2 i) ^ 2 / (s.2 i * (p.b i + p.lam i * s.2 i)))

/-- The open set where every mass is positive. -/
def Pos (p : Params ι) (s : St ι) : Prop := (∀ i, 0 < s.1 i) ∧ (∀ i, 0 < s.2 i) ∧ 0 < z p s

/-- The identity `V' = -W` along solutions. -/
theorem V_deriv {s : ℝ → St ι} (h : IsSol p s) (t : ℝ) (ht : 0 ≤ t) (hp : Pos p (s t)) :
    HasDerivWithinAt (fun t => V p (s t)) (-W p (s t)) (Ici 0) t := by
  obtain ⟨hx, hy, hz⟩ := hp
  have hZ := sol_z h t ht
  have h1 : HasDerivWithinAt (fun t => z p (s t) * Real.log (z p (s t)) - z p (s t))
      (-(∑ i, (F p (s t)).1 i) * Real.log (z p (s t))) (Ici 0) t := by
    refine ((hZ.mul (hZ.log hz.ne')).sub hZ).congr_deriv ?_
    field_simp
    ring
  have h2 : ∀ i, HasDerivWithinAt (fun t =>
      (s t).1 i * Real.log ((s t).1 i * (p.b i + p.lam i * (s t).2 i) / p.a i) - (s t).1 i
      - p.d i * p.m i / p.b i * Real.log ((s t).2 i)
      + (p.d i * p.m i / p.b i + (p.c i + p.d i) / p.lam i)
        * Real.log (p.b i + p.lam i * (s t).2 i))
      ((F p (s t)).1 i * Real.log ((s t).1 i * (p.b i + p.lam i * (s t).2 i) / p.a i)
        - ((F p (s t)).2 i) ^ 2 / ((s t).2 i * (p.b i + p.lam i * (s t).2 i))) (Ici 0) t := by
    intro i
    have hX := sol_x h i t ht
    have hY := sol_y h i t ht
    have hk : 0 < p.b i + p.lam i * (s t).2 i := by
      have := mul_pos (p.hlam i) (hy i)
      linarith [p.hb i]
    have hK : HasDerivWithinAt (fun t => p.b i + p.lam i * (s t).2 i)
        (p.lam i * (F p (s t)).2 i) (Ici 0) t := (hY.const_mul _).const_add _
    have hq : 0 < (s t).1 i * (p.b i + p.lam i * (s t).2 i) / p.a i :=
      div_pos (mul_pos (hx i) hk) (p.ha i)
    have hL := ((hX.mul hK).div_const (p.a i)).log hq.ne'
    refine ((((hX.mul hL).sub hX).sub ((hY.log (hy i).ne').const_mul _)).add
      ((hK.log hk.ne').const_mul _)).congr_deriv ?_
    have hxi := (hx i).ne'
    have hyi := (hy i).ne'
    have hai := (p.ha i).ne'
    have hbi := (p.hb i).ne'
    have hli := (p.hlam i).ne'
    have hki := hk.ne'
    have e2 : (F p (s t)).2 i = p.d i * p.m i - (p.c i + p.d i) * (s t).2 i
        - p.lam i * (s t).1 i * (s t).2 i := rfl
    simp only [Pi.mul_apply]
    rw [e2]
    generalize (F p (s t)).1 i = x'
    field_simp
    ring
  refine (h1.add (HasDerivWithinAt.fun_sum (fun i (_ : i ∈ Finset.univ) => h2 i))).congr_deriv ?_
  unfold W
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hk : 0 < p.b i + p.lam i * (s t).2 i := by
    have := mul_pos (p.hlam i) (hy i)
    linarith [p.hb i]
  rw [Real.log_div (mul_pos (hx i) hk).ne' (p.ha i).ne',
    Real.log_mul (p.ha i).ne' hz.ne']
  have e1 : (F p (s t)).1 i = p.a i * z p (s t)
      - (s t).1 i * (p.b i + p.lam i * (s t).2 i) := by
    simp only [F]; ring
  rw [e1]
  ring

lemma log_term_nonneg {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 ≤ (u - v) * (Real.log u - Real.log v) := by
  rcases le_total u v with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.2 (Real.log_le_log hu h))
  · exact mul_nonneg (by linarith) (sub_nonneg.2 (Real.log_le_log hv h))

lemma W_pos_or_steady (s : St ι) (hp : Pos p s) : 0 ≤ W p s ∧ (W p s = 0 → F p s = 0) := by
  obtain ⟨hx, hy, hz⟩ := hp
  have hk : ∀ i, 0 < p.b i + p.lam i * s.2 i := fun i => by
    have := mul_pos (p.hlam i) (hy i)
    linarith [p.hb i]
  have t1 : ∀ i, 0 ≤ (s.1 i * (p.b i + p.lam i * s.2 i) - p.a i * z p s) *
      (Real.log (s.1 i * (p.b i + p.lam i * s.2 i)) - Real.log (p.a i * z p s)) :=
    fun i => log_term_nonneg (mul_pos (hx i) (hk i)) (mul_pos (p.ha i) hz)
  have t2 : ∀ i, 0 ≤ ((F p s).2 i) ^ 2 / (s.2 i * (p.b i + p.lam i * s.2 i)) :=
    fun i => div_nonneg (sq_nonneg _) (mul_pos (hy i) (hk i)).le
  refine ⟨Finset.sum_nonneg (fun i _ => add_nonneg (t1 i) (t2 i)), fun h0 => ?_⟩
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => add_nonneg (t1 i) (t2 i))).1 h0
  have hzz : ∀ i, (s.1 i * (p.b i + p.lam i * s.2 i) - p.a i * z p s) *
      (Real.log (s.1 i * (p.b i + p.lam i * s.2 i)) - Real.log (p.a i * z p s)) = 0 ∧
      ((F p s).2 i) ^ 2 / (s.2 i * (p.b i + p.lam i * s.2 i)) = 0 := fun i =>
    (add_eq_zero_iff_of_nonneg (t1 i) (t2 i)).1 (hi i (Finset.mem_univ i))
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have h1 : s.1 i * (p.b i + p.lam i * s.2 i) = p.a i * z p s := by
      rcases mul_eq_zero.1 (hzz i).1 with h | h
      · linarith
      · exact Real.log_injOn_pos (mul_pos (hx i) (hk i)) (mul_pos (p.ha i) hz) (sub_eq_zero.1 h)
    show p.a i * z p s - p.b i * s.1 i - p.lam i * s.1 i * s.2 i = 0
    linear_combination -h1
  · rcases div_eq_zero_iff.1 (hzz i).2 with h | h
    · exact pow_eq_zero_iff (two_ne_zero) |>.1 h
    · exact absurd h (mul_pos (hy i) (hk i)).ne'

/-! ### Convergence -/

theorem converges (e : St ι) (he0 : ∀ i, 0 ≤ e.1 i) (he : F p e = 0)
    {s : ℝ → St ι} (h : IsSol p s) (h0 : s 0 ∈ S p) : Tendsto s atTop (𝓝 e) := by
  have hApos : 0 < A p := p.hA
  -- a common lower bound for the `b i`
  obtain ⟨β, hβ, hβb⟩ : ∃ β : ℝ, 0 < β ∧ ∀ i, β ≤ p.b i := by
    have hpos : 0 < 1 + ∑ i, 1 / p.b i := by
      have := Finset.sum_nonneg (s := Finset.univ) (fun i _ => (div_pos one_pos (p.hb i)).le)
      linarith
    refine ⟨1 / (1 + ∑ i, 1 / p.b i), div_pos one_pos hpos, fun i => ?_⟩
    have h1 : 1 / p.b i ≤ ∑ j, 1 / p.b j :=
      Finset.single_le_sum (fun j _ => (div_pos one_pos (p.hb j)).le) (Finset.mem_univ i)
    rw [div_le_iff₀ hpos]
    have h2 : p.b i * (1 / p.b i) = 1 := mul_one_div_cancel (p.hb i).ne'
    nlinarith [p.hb i, mul_le_mul_of_nonneg_left h1 (p.hb i).le]
  set ly : ι → ℝ := fun i => p.d i * p.m i / (2 * (p.c i + p.d i + p.lam i * A p)) with hly
  set lz : ℝ := β * A p / (2 * (β + ∑ i, p.a i)) with hlz
  set lx : ι → ℝ := fun i => p.a i * lz / (2 * (p.b i + p.lam i * p.m i)) with hlx
  have hsa : 0 ≤ ∑ i, p.a i := Finset.sum_nonneg (fun i _ => (p.ha i).le)
  have hlzpos : 0 < lz := by
    rw [hlz]; exact div_pos (mul_pos hβ hApos) (by linarith)
  have hlypos : ∀ i, 0 < ly i := fun i => by
    have h1 := mul_pos (p.hlam i) hApos
    exact div_pos (mul_pos (p.hd i) (p.hm i)) (by linarith [p.hc i, p.hd i])
  have hlxpos : ∀ i, 0 < lx i := fun i => by
    have h1 := mul_pos (p.hlam i) (p.hm i)
    exact div_pos (mul_pos (p.ha i) hlzpos) (by linarith [p.hb i])
  obtain ⟨T, hT0, hT⟩ := eventual_bounds h h0 lx ly lz (fun _ => rfl) β hβ hβb rfl (fun _ => rfl)
  -- the compact set in the interior
  set K : Set (St ι) := (Icc lx (fun _ => A p) ×ˢ Icc ly p.m) ∩ {q | lz ≤ z p q} with hK
  have hzc : Continuous (fun q : St ι => z p q) := by unfold z; fun_prop
  have hKc : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_const hzc)
  have hKpos : ∀ q ∈ K, Pos p q := by
    intro q hq
    exact ⟨fun i => lt_of_lt_of_le (hlxpos i) (hq.1.1.1 i),
      fun i => lt_of_lt_of_le (hlypos i) (hq.1.2.1 i), lt_of_lt_of_le hlzpos hq.2⟩
  have hsK : ∀ t, T ≤ t → s t ∈ K := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans hT0 ht
    have hin := invariant h h0 t ht0
    obtain ⟨b1, b2, b3⟩ := hT t ht
    refine ⟨⟨⟨b1, fun i => ?_⟩, ⟨b2, fun i => (hin.2.2 i).2⟩⟩, b3⟩
    exact le_trans (Finset.single_le_sum (fun j _ => hin.1 j) (Finset.mem_univ i)) hin.2.1
  have hFc : Continuous (F p) := by unfold F z; fun_prop
  have hkne : ∀ q ∈ K, ∀ i, p.b i + p.lam i * q.2 i ≠ 0 := fun q hq i => by
    have := mul_pos (p.hlam i) ((hKpos q hq).2.1 i)
    exact ne_of_gt (by linarith [p.hb i])
  have hVc : ContinuousOn (V p) K := by
    have hzne : ∀ q ∈ K, z p q ≠ 0 := fun q hq => (hKpos q hq).2.2.ne'
    unfold V
    refine ContinuousOn.add ?_ (continuousOn_finsetSum _ (fun i _ => ?_))
    · exact (hzc.continuousOn.mul (hzc.continuousOn.log hzne)).sub hzc.continuousOn
    · have c1 : Continuous (fun q : St ι => q.1 i) := by fun_prop
      have c2 : Continuous (fun q : St ι => q.2 i) := by fun_prop
      have c3 : Continuous (fun q : St ι => p.b i + p.lam i * q.2 i) := by fun_prop
      have c4 : Continuous (fun q : St ι => q.1 i * (p.b i + p.lam i * q.2 i) / p.a i) := by
        fun_prop
      refine (((c1.continuousOn.mul (c4.continuousOn.log (fun q hq => ?_))).sub
        c1.continuousOn).sub (continuousOn_const.mul (c2.continuousOn.log (fun q hq => ?_)))).add
        (continuousOn_const.mul (c3.continuousOn.log (fun q hq => hkne q hq i)))
      · exact (div_pos (mul_pos ((hKpos q hq).1 i) (lt_of_le_of_ne (by
          have := mul_pos (p.hlam i) ((hKpos q hq).2.1 i)
          linarith [p.hb i]) (Ne.symm (hkne q hq i)))) (p.ha i)).ne'
      · exact ((hKpos q hq).2.1 i).ne'
  have hWc : ContinuousOn (W p) K := by
    unfold W
    refine continuousOn_finsetSum _ (fun i _ => ?_)
    have c1 : Continuous (fun q : St ι => q.1 i * (p.b i + p.lam i * q.2 i)) := by fun_prop
    have c2 : Continuous (fun q : St ι => p.a i * z p q) := continuous_const.mul hzc
    have c3 : Continuous (fun q : St ι => q.2 i * (p.b i + p.lam i * q.2 i)) := by fun_prop
    have c4 : Continuous (fun q : St ι => (F p q).2 i) :=
      (continuous_apply i).comp (continuous_snd.comp hFc)
    have hkpos : ∀ q ∈ K, 0 < p.b i + p.lam i * q.2 i := fun q hq => by
      have := mul_pos (p.hlam i) ((hKpos q hq).2.1 i)
      linarith [p.hb i]
    refine (((c1.sub c2).continuousOn).mul ((c1.continuousOn.log (fun q hq => ?_)).sub
      (c2.continuousOn.log (fun q hq => ?_)))).add
      ((c4.pow 2).continuousOn.div c3.continuousOn (fun q hq => ?_))
    · exact (mul_pos ((hKpos q hq).1 i) (hkpos q hq)).ne'
    · exact (mul_pos (p.ha i) (hKpos q hq).2.2).ne'
    · exact (mul_pos ((hKpos q hq).2.1 i) (hkpos q hq)).ne'
  have hder : ∀ t, T ≤ t → HasDerivWithinAt (fun t => V p (s t)) (-W p (s t)) (Ici 0) t :=
    fun t ht => V_deriv h t (le_trans hT0 ht) (hKpos _ (hsK t ht))
  have hVanti : AntitoneOn (fun t => V p (s t)) (Ici T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T)
      (f' := fun t => -W p (s t))
      (fun t ht => ((hder t ht).continuousWithinAt).mono (Ici_subset_Ici.2 hT0))
      (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Ici] at ht ⊢
      exact (hder t (le_of_lt ht)).mono (fun x hx => le_trans hT0 (le_of_lt hx))
    · rw [interior_Ici] at ht
      have := (W_pos_or_steady (p := p) _ (hKpos _ (hsK t (le_of_lt ht)))).1
      linarith
  -- `V` has a limit
  obtain ⟨lb, hlb⟩ := hKc.bddBelow_image hVc
  set g : ℝ → ℝ := fun t => V p (s (max t T)) with hg
  have hganti : Antitone g := fun a b hab =>
    hVanti (le_max_right a T) (le_max_right b T) (max_le_max hab le_rfl)
  have hgbdd : BddBelow (range g) :=
    ⟨lb, by
      rintro _ ⟨t, rfl⟩
      exact hlb ⟨_, hsK _ (le_max_right _ _), rfl⟩⟩
  have hglim := tendsto_atTop_ciInf hganti hgbdd
  -- speed bound
  obtain ⟨L, hL⟩ := hKc.exists_bound_of_continuousOn hFc.continuousOn
  set L' : ℝ := max L 0 + 1 with hL'
  have hL'pos : 0 < L' := by
    have := le_max_right L 0
    linarith
  have hspeed : ∀ t u, T ≤ t → T ≤ u → ‖s u - s t‖ ≤ L' * ‖u - t‖ := by
    intro t u ht hu
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun τ => F p (s τ))
      (fun τ hτ => (h τ (le_trans hT0 hτ)).mono (Ici_subset_Ici.2 hT0))
      (fun τ hτ => ?_) (convex_Ici T) ht hu
    exact le_trans (hL _ (hsK τ hτ)) (by rw [hL']; linarith [le_max_left L 0])
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hcon
  push Not at hcon
  set C : Set (St ι) := K ∩ {q | ε / 2 ≤ dist q e} with hC
  have hCc : IsCompact C :=
    hKc.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hCne : C.Nonempty := by
    obtain ⟨t, ht, hd⟩ := hcon T
    exact ⟨s t, hsK t ht, le_trans (by linarith) hd⟩
  obtain ⟨q0, hq0, hmin⟩ := hCc.exists_isMinOn hCne (hWc.mono inter_subset_left)
  have hδ : 0 < W p q0 := by
    have hw := W_pos_or_steady (p := p) q0 (hKpos _ hq0.1)
    refine lt_of_le_of_ne hw.1 (fun h00 => ?_)
    have hq0e : q0 = e := steady_unique (p := p) q0 e
      (fun i => ((hKpos _ hq0.1).1 i).le) he0 (hw.2 h00.symm) he
    have h2 : ε / 2 ≤ dist q0 e := hq0.2
    rw [hq0e, dist_self] at h2
    linarith
  set τ : ℝ := ε / (2 * L') with hτ
  have hτpos : 0 < τ := div_pos hε (by linarith)
  have hτL : L' * τ = ε / 2 := by rw [hτ]; field_simp
  have hdrop : ∀ t, T ≤ t → ε ≤ dist (s t) e → W p q0 * τ ≤ g t - g (t + τ) := by
    intro t ht hd
    have hstay : ∀ u ∈ Icc t (t + τ), s u ∈ C := by
      intro u hu
      have hTu : T ≤ u := le_trans ht hu.1
      refine ⟨hsK u hTu, ?_⟩
      have h1 := hspeed t u ht hTu
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hu.1])] at h1
      have h2 : L' * (u - t) ≤ L' * τ :=
        mul_le_mul_of_nonneg_left (by linarith [hu.2]) hL'pos.le
      have h3 := dist_triangle (s t) (s u) e
      rw [dist_eq_norm (s t) (s u), norm_sub_rev] at h3
      show ε / 2 ≤ dist (s u) e
      linarith
    have hanti : AntitoneOn (fun u => V p (s u) + W p q0 * u) (Icc t (t + τ)) := by
      have hd' : ∀ u ∈ Icc t (t + τ), HasDerivWithinAt (fun u => V p (s u) + W p q0 * u)
          (-W p (s u) + W p q0) (Ici 0) u := by
        intro u hu
        have h1 := hder u (le_trans ht hu.1)
        have h2 : HasDerivWithinAt (fun u => W p q0 * u) (W p q0) (Ici 0) u := by
          have := (hasDerivAt_id u).const_mul (W p q0)
          simp only [id, mul_one] at this
          exact this.hasDerivWithinAt
        exact h1.add h2
      have hsub : Icc t (t + τ) ⊆ Ici 0 := fun u hu => le_trans hT0 (le_trans ht hu.1)
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (f' := fun u => -W p (s u) + W p q0)
        (fun u hu => ((hd' u hu).continuousWithinAt).mono hsub)
        (fun u hu => ?_) (fun u hu => ?_)
      · exact (hd' u (interior_subset hu)).mono (interior_subset.trans hsub)
      · have h1 : W p q0 ≤ W p (s u) := hmin (hstay u (interior_subset hu))
        linarith
    have h1 := hanti (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
      (by linarith : t ≤ t + τ)
    simp only [] at h1
    rw [hg]
    simp only [max_eq_left ht, max_eq_left (by linarith : T ≤ t + τ)]
    nlinarith
  have hdiff : Tendsto (fun t => g t - g (t + τ)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun t => g (t + τ)) atTop (𝓝 (⨅ i, g i)) :=
      hglim.comp (tendsto_atTop_add_const_right _ τ tendsto_id)
    simpa using hglim.sub h2
  have hev := (hdiff.eventually (gt_mem_nhds (mul_pos hδ hτpos))).and (eventually_ge_atTop T)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  obtain ⟨t, ht, hd⟩ := hcon (max N T)
  have h1 := hN t (le_trans (le_max_left _ _) ht)
  have h2 := hdrop t (le_trans (le_max_right _ _) ht) hd
  linarith [h1.1]

/-- There is exactly one steady state in `S`, and every solution on `[0, ∞)` that starts in `S`
converges to it. -/
theorem global_convergence (p : Params ι) :
    ∃ e ∈ S p, F p e = 0 ∧ (∀ e' ∈ S p, F p e' = 0 → e' = e) ∧
      ∀ s : ℝ → St ι, IsSol p s → s 0 ∈ S p → Tendsto s atTop (𝓝 e) := by
  obtain ⟨e, heS, he, he0⟩ := exists_steady (p := p)
  exact ⟨e, heS, he, fun e' he'S he' => steady_unique (p := p) e' e he'S.1 he0 he' he,
    fun s hs h0 => converges e he0 he hs h0⟩

/-- The hypotheses on solutions are not vacuous: the constant solution at the steady state. -/
theorem constant_solution (e : St ι) (he : F p e = 0) : IsSol p (fun _ => e) := by
  intro t _
  rw [he]
  exact hasDerivWithinAt_const _ _ _

end SearchMarket

#print axioms SearchMarket.global_convergence
#print axioms SearchMarket.invariant
#print axioms SearchMarket.V_deriv
