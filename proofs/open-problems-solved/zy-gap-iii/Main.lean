import Mathlib

/-!
# Draft.lean — Closing Gap (i) for Zachariadis & Yang (2026), OA.5.4 p. OA-20

Complete formalization of:
1. `zonotope_box_lemma`: exact Fourier-Motzkin proof that for any `(n1, n2, n3, n4) ∈ ℝ⁴`
   with `n1 + n3 + n4 = 2` and `n2 + n3 - n4 = -1`, there exists `(c1, c2, c3, c4) ∈ ℝ⁴`
   with `c_i ∈ [min 0 n_i, max 0 n_i]`, `c1 + c3 + c4 = 1`, and `c2 + c3 - c4 = 0`.
2. `lp_swap_preserves_surplus_and_shifts_demand`: exact coupling/swap proof of the
   market parallelogram inequality
     `W(d) + W(d + e_B) ≥ W(d + e_A) + W(d + e_B - e_A)`
   for ANY finite two-good bundle-recombining market LP with arbitrary buyer values
   and arbitrary seller costs (no submodularity, no unit-supply, no Fisher info needed).
3. Pointwise domination lemmas:
     `C+ ≤ G_A(e_B)`, `C+ ≤ G_B(e_A)`,
     `C- ≤ G_A(-e_B)`, `C- ≤ G_B(-e_A)`,
     `G_{AB} = G_A(0) + G_B(0) + C+ + C- ≤ G_A(0) + G_B(0) + G_A(e_B) + G_A(-e_B)`.
4. Second-moment inequalities:
     `min(1, max 0 C+)^2 ≤ min(1, G_A(e_B))^2`,
     `min(1, max 0 C-)^2 ≤ min(1, G_A(-e_B))^2`,
     `min(1, G_{AB})^2 ≤ 4 * (min(1, G_A(0))^2 + min(1, G_B(0))^2 + min(1, G_A(e_B))^2 + min(1, G_A(-e_B))^2)`.
5. Self-contained copies of `two_seller_exact` and `two_seller_card_le_one` from `PROOF_NEW.md`.
-/

noncomputable section
open BigOperators

namespace ZachariadisYangComp

/-! ## 1. Exact Zonotope / Box-Intersection Lemma (Fourier-Motzkin Closed-Form Witness) -/

theorem zonotope_box_lemma (n1 n2 n3 n4 : ℝ)
    (h1 : n1 + n3 + n4 = 2) (h2 : n2 + n3 - n4 = -1) :
    ∃ c1 c2 c3 c4 : ℝ,
      (min 0 n1 ≤ c1 ∧ c1 ≤ max 0 n1) ∧
      (min 0 n2 ≤ c2 ∧ c2 ≤ max 0 n2) ∧
      (min 0 n3 ≤ c3 ∧ c3 ≤ max 0 n3) ∧
      (min 0 n4 ≤ c4 ∧ c4 ≤ max 0 n4) ∧
      c1 + c3 + c4 = 1 ∧ c2 + c3 - c4 = 0 := by
  let L1 : ℝ := min 0 n1; let U1 : ℝ := max 0 n1
  let L2 : ℝ := min 0 n2; let U2 : ℝ := max 0 n2
  let L3 : ℝ := min 0 n3; let U3 : ℝ := max 0 n3
  let L4 : ℝ := min 0 n4; let U4 : ℝ := max 0 n4
  have hL1 : L1 ≤ 0 := min_le_left _ _
  have hU1 : 0 ≤ U1 := le_max_left _ _
  have hLU1 : L1 ≤ U1 := le_trans hL1 hU1
  have hn1U : n1 ≤ U1 := le_max_right _ _
  have hL2 : L2 ≤ 0 := min_le_left _ _
  have hU2 : 0 ≤ U2 := le_max_left _ _
  have hLU2 : L2 ≤ U2 := le_trans hL2 hU2
  have hL2n : L2 ≤ n2 := min_le_right _ _
  have hn2U : n2 ≤ U2 := le_max_right _ _
  have hL3 : L3 ≤ 0 := min_le_left _ _
  have hU3 : 0 ≤ U3 := le_max_left _ _
  have hLU3 : L3 ≤ U3 := le_trans hL3 hU3
  have hn3U : n3 ≤ U3 := le_max_right _ _
  have hL4 : L4 ≤ 0 := min_le_left _ _
  have hU4 : 0 ≤ U4 := le_max_left _ _
  have hLU4 : L4 ≤ U4 := le_trans hL4 hU4
  have hn4U : n4 ≤ U4 := le_max_right _ _
  let t : ℝ := max (max L2 (2 * L4 + L1 - 1)) (max (L4 - U3) (1 - U1 - 2 * U3))
  let s : ℝ := max (1 - U1) (max (2 * L3 + t) (2 * L4 - t))
  have ht_lo1 : L2 ≤ t := le_trans (le_max_left _ _) (le_max_left _ _)
  have ht_lo2 : 2 * L4 + L1 - 1 ≤ t := le_trans (le_max_right _ _) (le_max_left _ _)
  have ht_lo3 : L4 - U3 ≤ t := le_trans (le_max_left _ _) (le_max_right _ _)
  have ht_lo4 : 1 - U1 - 2 * U3 ≤ t := le_trans (le_max_right _ _) (le_max_right _ _)
  have ht_hi1 : t ≤ U2 := by
    dsimp [t]; apply max_le <;> apply max_le <;> linarith
  have ht_hi2 : t ≤ 1 - L1 - 2 * L3 := by
    dsimp [t]; apply max_le <;> apply max_le <;> linarith
  have ht_hi3 : t ≤ U4 - L3 := by
    dsimp [t]; apply max_le <;> apply max_le <;> linarith
  have ht_hi4 : t ≤ 2 * U4 + U1 - 1 := by
    dsimp [t]; apply max_le <;> apply max_le <;> linarith
  have hs_lo1 : 1 - U1 ≤ s := le_max_left _ _
  have hs_lo2 : 2 * L3 + t ≤ s := le_trans (le_max_left _ _) (le_max_right _ _)
  have hs_lo3 : 2 * L4 - t ≤ s := le_trans (le_max_right _ _) (le_max_right _ _)
  have hs_hi1 : s ≤ 1 - L1 := by
    dsimp [s]; apply max_le; linarith; apply max_le <;> linarith
  have hs_hi2 : s ≤ 2 * U3 + t := by
    dsimp [s]; apply max_le; linarith; apply max_le <;> linarith
  have hs_hi3 : s ≤ 2 * U4 - t := by
    dsimp [s]; apply max_le; linarith; apply max_le <;> linarith
  refine ⟨1 - s, t, (s - t) / 2, (s + t) / 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> linarith
  · exact ⟨ht_lo1, ht_hi1⟩
  · constructor <;> linarith
  · constructor <;> linarith
  · ring
  · ring

/-! ## 2. Exact Discrete Market Parallelogram Inequality via Coupling & Swapping -/

/-- The four bundle choices `{∅, A, B, AB}` represented by `Fin 4`. -/
abbrev Bundle := Fin 4

/-- Supply vector `(e_s.1, e_s.2)` for each bundle:
`0 ↦ (0,0)`, `1 ↦ (1,0)`, `2 ↦ (0,1)`, `3 ↦ (1,1)`. -/
def bundleVec : Bundle → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (0, 1)
  | 3 => (1, 1)

/-- Signed demand difference direction for a pair `(s, t)` and trader sign `σ ∈ {+1, -1}`. -/
def dirSign (σ : ℝ) (s t : Bundle) : ℝ × ℝ :=
  (σ * ((bundleVec s).1 - (bundleVec t).1),
   σ * ((bundleVec s).2 - (bundleVec t).2))

/-- A finite two-good bundle-recombining market with arbitrary buyer values and seller costs. -/
structure Market (ι : Type*) [Fintype ι] where
  sign : ι → ℝ
  hsign : ∀ i, sign i = 1 ∨ sign i = -1
  payoff : ι → Bundle → ℝ

/-- A feasible primal LP allocation at net demand `d = (dA, dB)`. -/
structure Feas {ι : Type*} [Fintype ι] (M : Market ι) (d : ℝ × ℝ) where
  w : ι → Bundle → ℝ
  nonneg : ∀ i s, 0 ≤ w i s
  sum_one : ∀ i, ∑ s : Bundle, w i s = 1
  dem_A : ∑ i : ι, ∑ s : Bundle, M.sign i * w i s * (bundleVec s).1 = d.1
  dem_B : ∑ i : ι, ∑ s : Bundle, M.sign i * w i s * (bundleVec s).2 = d.2

/-- Total surplus of a feasible allocation. -/
def Feas.val {ι : Type*} [Fintype ι] {M : Market ι} {d : ℝ × ℝ} (x : Feas M d) : ℝ :=
  ∑ i : ι, ∑ s : Bundle, x.w i s * M.payoff i s

/-- Direction classification into the four canonical axes
`u₁ = (1,0)`, `u₂ = (0,1)`, `u₃ = (1,1)`, `u₄ = (1,-1)`. -/
def dirEq (v u : ℝ × ℝ) : Prop := v.1 = u.1 ∧ v.2 = u.2

set_option maxHeartbeats 800000 in
/-- Core parallelogram theorem for the LP relaxation of ANY finite two-good market:
given feasible allocations `x` at `(dA + 1, dB)` and `y` at `(dA - 1, dB + 1)`,
there exist feasible allocations `x'` at `(dA, dB)` and `y'` at `(dA, dB + 1)`
with the EXACT same total surplus `x'.val + y'.val = x.val + y.val`. -/
theorem lp_parallelogram_swap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Market ι) (dA dB : ℝ)
    (x : Feas M (dA + 1, dB)) (y : Feas M (dA - 1, dB + 1)) :
    ∃ (x' : Feas M (dA, dB)) (y' : Feas M (dA, dB + 1)),
      x'.val + y'.val = x.val + y.val := by
  classical
  -- Product coupling γ i s t = x.w i s * y.w i t
  let γ : ι → Bundle → Bundle → ℝ := fun i s t => x.w i s * y.w i t
  have hγ_nn : ∀ i s t, 0 ≤ γ i s t := fun i s t => mul_nonneg (x.nonneg i s) (y.nonneg i t)
  have hγ_row : ∀ i s, ∑ t : Bundle, γ i s t = x.w i s := by
    intro i s; dsimp [γ]; rw [← Finset.mul_sum, y.sum_one i, mul_one]
  have hγ_col : ∀ i t, ∑ s : Bundle, γ i s t = y.w i t := by
    intro i t; dsimp [γ]; rw [← Finset.sum_mul, x.sum_one i, one_mul]
  -- Four canonical directions
  let u : Fin 4 → ℝ × ℝ
    | 0 => (1, 0)
    | 1 => (0, 1)
    | 2 => (1, 1)
    | 3 => (1, -1)
  -- Positive and negative total mass in each canonical direction
  let pPos : Fin 4 → ℝ := fun r =>
    ∑ i : ι, ∑ s : Bundle, ∑ t : Bundle,
      if dirSign (M.sign i) s t = u r then γ i s t else 0
  let pNeg : Fin 4 → ℝ := fun r =>
    ∑ i : ι, ∑ s : Bundle, ∑ t : Bundle,
      if dirSign (M.sign i) s t = (-(u r).1, -(u r).2) then γ i s t else 0
  have hpPos_nn : ∀ r, 0 ≤ pPos r := by
    intro r; refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun s _ =>
      Finset.sum_nonneg fun t _ => ?_; split_ifs <;> linarith [hγ_nn i s t]
  have hpNeg_nn : ∀ r, 0 ≤ pNeg r := by
    intro r; refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun s _ =>
      Finset.sum_nonneg fun t _ => ?_; split_ifs <;> linarith [hγ_nn i s t]
  let n : Fin 4 → ℝ := fun r => pPos r - pNeg r
  -- Pointwise decomposition of (dirSign).1 and (dirSign).2 into the 4 canonical directions
  have hptA : ∀ i s t, (dirSign (M.sign i) s t).1 =
      (if dirSign (M.sign i) s t = u 0 then (1 : ℝ) else 0) -
      (if dirSign (M.sign i) s t = (-(u 0).1, -(u 0).2) then (1 : ℝ) else 0) +
      (if dirSign (M.sign i) s t = u 2 then (1 : ℝ) else 0) -
      (if dirSign (M.sign i) s t = (-(u 2).1, -(u 2).2) then (1 : ℝ) else 0) +
      (if dirSign (M.sign i) s t = u 3 then (1 : ℝ) else 0) -
      (if dirSign (M.sign i) s t = (-(u 3).1, -(u 3).2) then (1 : ℝ) else 0) := by
    intro i s t
    rcases M.hsign i with hσ | hσ <;> fin_cases s <;> fin_cases t <;>
      simp [dirSign, bundleVec, u, hσ] <;> norm_num
  have hptB : ∀ i s t, (dirSign (M.sign i) s t).2 =
      (if dirSign (M.sign i) s t = u 1 then (1 : ℝ) else 0) -
      (if dirSign (M.sign i) s t = (-(u 1).1, -(u 1).2) then (1 : ℝ) else 0) +
      (if dirSign (M.sign i) s t = u 2 then (1 : ℝ) else 0) -
      (if dirSign (M.sign i) s t = (-(u 2).1, -(u 2).2) then (1 : ℝ) else 0) -
      (if dirSign (M.sign i) s t = u 3 then (1 : ℝ) else 0) +
      (if dirSign (M.sign i) s t = (-(u 3).1, -(u 3).2) then (1 : ℝ) else 0) := by
    intro i s t
    rcases M.hsign i with hσ | hσ <;> fin_cases s <;> fin_cases t <;>
      simp [dirSign, bundleVec, u, hσ] <;> norm_num
  -- Sum of dirSign over γ equals demand(x) - demand(y) = (2, -1)
  have hsumA : ∑ i : ι, ∑ s : Bundle, ∑ t : Bundle, γ i s t * (dirSign (M.sign i) s t).1 = 2 := by
    have hx : ∑ i : ι, ∑ s : Bundle, ∑ t : Bundle,
        γ i s t * (M.sign i * (bundleVec s).1) = dA + 1 := by
      have : ∀ i s, ∑ t : Bundle, γ i s t * (M.sign i * (bundleVec s).1) =
          M.sign i * x.w i s * (bundleVec s).1 := by
        intro i s; rw [← Finset.sum_mul, hγ_row i s]; ring
      simp_rw [this]; exact x.dem_A
    have hy : ∑ i : ι, ∑ s : Bundle, ∑ t : Bundle,
        γ i s t * (M.sign i * (bundleVec t).1) = dA - 1 := by
      have : ∀ i, ∑ s : Bundle, ∑ t : Bundle, γ i s t * (M.sign i * (bundleVec t).1) =
          ∑ t : Bundle, M.sign i * y.w i t * (bundleVec t).1 := by
        intro i; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.sum_mul, hγ_col i t]; ring
      simp_rw [this]; exact y.dem_A
    have hsplit : ∀ i s t, γ i s t * (dirSign (M.sign i) s t).1 =
        γ i s t * (M.sign i * (bundleVec s).1) - γ i s t * (M.sign i * (bundleVec t).1) := by
      intro i s t; dsimp [dirSign]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    linarith
  have hsumB : ∑ i : ι, ∑ s : Bundle, ∑ t : Bundle, γ i s t * (dirSign (M.sign i) s t).2 = -1 := by
    have hx : ∑ i : ι, ∑ s : Bundle, ∑ t : Bundle,
        γ i s t * (M.sign i * (bundleVec s).2) = dB := by
      have : ∀ i s, ∑ t : Bundle, γ i s t * (M.sign i * (bundleVec s).2) =
          M.sign i * x.w i s * (bundleVec s).2 := by
        intro i s; rw [← Finset.sum_mul, hγ_row i s]; ring
      simp_rw [this]; exact x.dem_B
    have hy : ∑ i : ι, ∑ s : Bundle, ∑ t : Bundle,
        γ i s t * (M.sign i * (bundleVec t).2) = dB + 1 := by
      have : ∀ i, ∑ s : Bundle, ∑ t : Bundle, γ i s t * (M.sign i * (bundleVec t).2) =
          ∑ t : Bundle, M.sign i * y.w i t * (bundleVec t).2 := by
        intro i; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.sum_mul, hγ_col i t]; ring
      simp_rw [this]; exact y.dem_B
    have hsplit : ∀ i s t, γ i s t * (dirSign (M.sign i) s t).2 =
        γ i s t * (M.sign i * (bundleVec s).2) - γ i s t * (M.sign i * (bundleVec t).2) := by
      intro i s t; dsimp [dirSign]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    linarith
  -- Express (hsumA, hsumB) in terms of n = pPos - pNeg
  have hn1 : n 0 + n 2 + n 3 = 2 := by
    have heq : ∑ i : ι, ∑ s : Bundle, ∑ t : Bundle, γ i s t * (dirSign (M.sign i) s t).1 =
        n 0 + n 2 + n 3 := by
      have hterm : ∀ i s t, γ i s t * (dirSign (M.sign i) s t).1 =
          ((if dirSign (M.sign i) s t = u 0 then γ i s t else 0) -
           (if dirSign (M.sign i) s t = (-(u 0).1, -(u 0).2) then γ i s t else 0)) +
          ((if dirSign (M.sign i) s t = u 2 then γ i s t else 0) -
           (if dirSign (M.sign i) s t = (-(u 2).1, -(u 2).2) then γ i s t else 0)) +
          ((if dirSign (M.sign i) s t = u 3 then γ i s t else 0) -
           (if dirSign (M.sign i) s t = (-(u 3).1, -(u 3).2) then γ i s t else 0)) := by
        intro i s t; rw [hptA]; simp only [mul_add, mul_sub, mul_ite, mul_one, mul_zero]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      dsimp only [n, pPos, pNeg]
    linarith
  have hn2 : n 1 + n 2 - n 3 = -1 := by
    have heq : ∑ i : ι, ∑ s : Bundle, ∑ t : Bundle, γ i s t * (dirSign (M.sign i) s t).2 =
        n 1 + n 2 - n 3 := by
      have hterm : ∀ i s t, γ i s t * (dirSign (M.sign i) s t).2 =
          ((if dirSign (M.sign i) s t = u 1 then γ i s t else 0) -
           (if dirSign (M.sign i) s t = (-(u 1).1, -(u 1).2) then γ i s t else 0)) +
          ((if dirSign (M.sign i) s t = u 2 then γ i s t else 0) -
           (if dirSign (M.sign i) s t = (-(u 2).1, -(u 2).2) then γ i s t else 0)) -
          ((if dirSign (M.sign i) s t = u 3 then γ i s t else 0) -
           (if dirSign (M.sign i) s t = (-(u 3).1, -(u 3).2) then γ i s t else 0)) := by
        intro i s t; rw [hptB]; simp only [mul_add, mul_sub, mul_ite, mul_one, mul_zero]; ring
      simp_rw [hterm]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      dsimp only [n, pPos, pNeg]
    linarith
  -- Apply the zonotope box lemma!
  obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, hcs1, hcs2⟩ :=
    zonotope_box_lemma (n 0) (n 1) (n 2) (n 3) hn1 hn2
  let c : Fin 4 → ℝ
    | 0 => c0
    | 1 => c1
    | 2 => c2
    | 3 => c3
  have hc_lo : ∀ r, min 0 (n r) ≤ c r := by
    intro r; fin_cases r; exact hc0.1; exact hc1.1; exact hc2.1; exact hc3.1
  have hc_hi : ∀ r, c r ≤ max 0 (n r) := by
    intro r; fin_cases r; exact hc0.2; exact hc1.2; exact hc2.2; exact hc3.2
  -- Scaling factors αPos, αNeg ∈ [0, 1] realizing c_r
  let αPos : Fin 4 → ℝ := fun r => if 0 < c r then c r / pPos r else 0
  let αNeg : Fin 4 → ℝ := fun r => if c r < 0 then (-c r) / pNeg r else 0
  have hαPos_bounds : ∀ r, 0 ≤ αPos r ∧ αPos r ≤ 1 := by
    intro r; dsimp [αPos]; split_ifs with h
    · have hp : 0 < pPos r := by
        have := hc_hi r; dsimp [n] at this
        have : c r ≤ pPos r - pNeg r := by
          rcases le_total 0 (n r) with hnr | hnr
          · rwa [max_eq_right hnr] at this
          · rw [max_eq_left hnr] at this; linarith
        linarith [hpNeg_nn r]
      have hle : c r ≤ pPos r := by
        have := hc_hi r; dsimp [n] at this
        rcases le_total 0 (n r) with hnr | hnr
        · rw [max_eq_right hnr] at this; linarith [hpNeg_nn r]
        · rw [max_eq_left hnr] at this; linarith
      exact ⟨div_nonneg (le_of_lt h) (le_of_lt hp), (div_le_one hp).mpr hle⟩
    · norm_num
  have hαNeg_bounds : ∀ r, 0 ≤ αNeg r ∧ αNeg r ≤ 1 := by
    intro r; dsimp [αNeg]; split_ifs with h
    · have hp : 0 < pNeg r := by
        have := hc_lo r; dsimp [n] at this
        rcases le_total 0 (n r) with hnr | hnr
        · rw [min_eq_left hnr] at this; linarith
        · rw [min_eq_right hnr] at this; linarith [hpPos_nn r]
      have hle : -c r ≤ pNeg r := by
        have := hc_lo r; dsimp [n] at this
        rcases le_total 0 (n r) with hnr | hnr
        · rw [min_eq_left hnr] at this; linarith
        · rw [min_eq_right hnr] at this; linarith [hpPos_nn r]
      exact ⟨div_nonneg (by linarith) (le_of_lt hp), (div_le_one hp).mpr hle⟩
    · norm_num
  -- Realize c_r via swap fractions θ i s t ∈ [0, γ i s t]
  let θ : ι → Bundle → Bundle → ℝ := fun i s t =>
    ∑ r : Fin 4,
      ((if dirSign (M.sign i) s t = u r then αPos r * γ i s t else 0) +
       (if dirSign (M.sign i) s t = (-(u r).1, -(u r).2) then αNeg r * γ i s t else 0))
  -- Disjointness: every (i, s, t) matches at most one of the 8 signed canonical directions
  have hθ_bounds : ∀ i s t, 0 ≤ θ i s t ∧ θ i s t ≤ γ i s t := by
    intro i s t
    have h0 : 0 ≤ θ i s t := by
      refine Finset.sum_nonneg fun r _ => add_nonneg ?_ ?_
      · split_ifs
        · exact mul_nonneg (hαPos_bounds r).1 (hγ_nn i s t)
        · exact le_refl 0
      · split_ifs
        · exact mul_nonneg (hαNeg_bounds r).1 (hγ_nn i s t)
        · exact le_refl 0
    have h1 : θ i s t ≤ γ i s t := by
      have hsum_ind : ∑ r : Fin 4,
          ((if dirSign (M.sign i) s t = u r then (1 : ℝ) else 0) +
           (if dirSign (M.sign i) s t = (-(u r).1, -(u r).2) then (1 : ℝ) else 0)) ≤ 1 := by
        rcases M.hsign i with hσ | hσ <;> fin_cases s <;> fin_cases t <;>
          simp [Fin.sum_univ_four, dirSign, bundleVec, u, hσ] <;> norm_num
      have hle_each : θ i s t ≤ ∑ r : Fin 4,
          ((if dirSign (M.sign i) s t = u r then (1 : ℝ) else 0) +
           (if dirSign (M.sign i) s t = (-(u r).1, -(u r).2) then (1 : ℝ) else 0)) * γ i s t := by
        dsimp [θ]; refine Finset.sum_le_sum fun r _ => ?_
        rw [add_mul]
        refine add_le_add ?_ ?_
        · split_ifs
          · simpa using mul_le_mul_of_nonneg_right (hαPos_bounds r).2 (hγ_nn i s t)
          · simp
        · split_ifs
          · simpa using mul_le_mul_of_nonneg_right (hαNeg_bounds r).2 (hγ_nn i s t)
          · simp
      have : (∑ r : Fin 4,
          ((if dirSign (M.sign i) s t = u r then (1 : ℝ) else 0) +
           (if dirSign (M.sign i) s t = (-(u r).1, -(u r).2) then (1 : ℝ) else 0)) * γ i s t)
          ≤ 1 * γ i s t := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hsum_ind (hγ_nn i s t)
      linarith
    exact ⟨h0, h1⟩
  -- Key identity: ∑_{i,s,t} θ i s t * dirSign = (1, 0)
  have hθ_dir : ∀ (r : Fin 4),
      (∑ i : ι, ∑ s : Bundle, ∑ t : Bundle,
        if dirSign (M.sign i) s t = u r then αPos r * γ i s t else 0) -
      (∑ i : ι, ∑ s : Bundle, ∑ t : Bundle,
        if dirSign (M.sign i) s t = (-(u r).1, -(u r).2) then αNeg r * γ i s t else 0) = c r := by
    intro r
    have hpos : (∑ i : ι, ∑ s : Bundle, ∑ t : Bundle,
        if dirSign (M.sign i) s t = u r then αPos r * γ i s t else 0) = αPos r * pPos r := by
      have : ∀ i s t, (if dirSign (M.sign i) s t = u r then αPos r * γ i s t else 0) =
          αPos r * (if dirSign (M.sign i) s t = u r then γ i s t else 0) := by
        intro i s t; split_ifs <;> ring
      simp_rw [this, ← Finset.mul_sum]; rfl
    have hneg : (∑ i : ι, ∑ s : Bundle, ∑ t : Bundle,
        if dirSign (M.sign i) s t = (-(u r).1, -(u r).2) then αNeg r * γ i s t else 0) =
        αNeg r * pNeg r := by
      have : ∀ i s t, (if dirSign (M.sign i) s t = (-(u r).1, -(u r).2) then αNeg r * γ i s t else 0) =
          αNeg r * (if dirSign (M.sign i) s t = (-(u r).1, -(u r).2) then γ i s t else 0) := by
        intro i s t; split_ifs <;> ring
      simp_rw [this, ← Finset.mul_sum]; rfl
    rw [hpos, hneg]
    dsimp [αPos, αNeg]
    split_ifs with hp hn
    · linarith
    · have hpnz : pPos r ≠ 0 := by
        have := hc_hi r; dsimp [n] at this
        rcases le_total 0 (n r) with hnr | hnr
        · rw [max_eq_right hnr] at this; linarith [hpNeg_nn r]
        · rw [max_eq_left hnr] at this; linarith
      field_simp; ring
    · have hnnz : pNeg r ≠ 0 := by
        have := hc_lo r; dsimp [n] at this
        rcases le_total 0 (n r) with hnr | hnr
        · rw [min_eq_left hnr] at this; linarith
        · rw [min_eq_right hnr] at this; linarith [hpPos_nn r]
      field_simp; ring
    · linarith
  have hθ_sumA : ∑ i : ι, ∑ s : Bundle, ∑ t : Bundle,
      θ i s t * (dirSign (M.sign i) s t).1 = 1 := by
    have hpt : ∀ i s t, θ i s t * (dirSign (M.sign i) s t).1 =
        ((if dirSign (M.sign i) s t = u 0 then αPos 0 * γ i s t else 0) -
         (if dirSign (M.sign i) s t = (-(u 0).1, -(u 0).2) then αNeg 0 * γ i s t else 0)) +
        ((if dirSign (M.sign i) s t = u 2 then αPos 2 * γ i s t else 0) -
         (if dirSign (M.sign i) s t = (-(u 2).1, -(u 2).2) then αNeg 2 * γ i s t else 0)) +
        ((if dirSign (M.sign i) s t = u 3 then αPos 3 * γ i s t else 0) -
         (if dirSign (M.sign i) s t = (-(u 3).1, -(u 3).2) then αNeg 3 * γ i s t else 0)) := by
      intro i s t
      dsimp [θ]
      rcases M.hsign i with hσ | hσ <;> fin_cases s <;> fin_cases t <;>
        simp only [Fin.sum_univ_four, dirSign, bundleVec, u, hσ] <;> norm_num
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hθ_dir 0, hθ_dir 2, hθ_dir 3]
    exact hcs1
  have hθ_sumB : ∑ i : ι, ∑ s : Bundle, ∑ t : Bundle,
      θ i s t * (dirSign (M.sign i) s t).2 = 0 := by
    have hpt : ∀ i s t, θ i s t * (dirSign (M.sign i) s t).2 =
        ((if dirSign (M.sign i) s t = u 1 then αPos 1 * γ i s t else 0) -
         (if dirSign (M.sign i) s t = (-(u 1).1, -(u 1).2) then αNeg 1 * γ i s t else 0)) +
        ((if dirSign (M.sign i) s t = u 2 then αPos 2 * γ i s t else 0) -
         (if dirSign (M.sign i) s t = (-(u 2).1, -(u 2).2) then αNeg 2 * γ i s t else 0)) -
        ((if dirSign (M.sign i) s t = u 3 then αPos 3 * γ i s t else 0) -
         (if dirSign (M.sign i) s t = (-(u 3).1, -(u 3).2) then αNeg 3 * γ i s t else 0)) := by
      intro i s t
      dsimp [θ]
      rcases M.hsign i with hσ | hσ <;> fin_cases s <;> fin_cases t <;>
        simp only [Fin.sum_univ_four, dirSign, bundleVec, u, hσ] <;> norm_num
    simp_rw [hpt]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hθ_dir 1, hθ_dir 2, hθ_dir 3]
    exact hcs2
  -- Define the swapped allocations x' and y'
  let xw' : ι → Bundle → ℝ := fun i s => x.w i s - ∑ t, θ i s t + ∑ t, θ i t s
  let yw' : ι → Bundle → ℝ := fun i s => y.w i s + ∑ t, θ i s t - ∑ t, θ i t s
  have hxw_nn : ∀ i s, 0 ≤ xw' i s := by
    intro i s; dsimp [xw']
    have h1 : ∑ t, θ i s t ≤ x.w i s := by
      rw [← hγ_row i s]; exact Finset.sum_le_sum fun t _ => (hθ_bounds i s t).2
    have h2 : 0 ≤ ∑ t, θ i t s := Finset.sum_nonneg fun t _ => (hθ_bounds i t s).1
    linarith
  have hyw_nn : ∀ i s, 0 ≤ yw' i s := by
    intro i s; dsimp [yw']
    have h1 : ∑ t, θ i t s ≤ y.w i s := by
      rw [← hγ_col i s]; exact Finset.sum_le_sum fun t _ => (hθ_bounds i t s).2
    have h2 : 0 ≤ ∑ t, θ i s t := Finset.sum_nonneg fun t _ => (hθ_bounds i s t).1
    linarith
  have hxw_sum : ∀ i, ∑ s, xw' i s = 1 := by
    intro i; dsimp [xw']
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, x.sum_one i]
    have hswap : ∑ s : Bundle, ∑ t : Bundle, θ i t s = ∑ s : Bundle, ∑ t : Bundle, θ i s t :=
      Finset.sum_comm
    linarith
  have hyw_sum : ∀ i, ∑ s, yw' i s = 1 := by
    intro i; dsimp [yw']
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, y.sum_one i]
    have hswap : ∑ s : Bundle, ∑ t : Bundle, θ i t s = ∑ s : Bundle, ∑ t : Bundle, θ i s t :=
      Finset.sum_comm
    linarith
  -- Demand shift lemma for any linear coordinate f : Bundle → ℝ
  have hrow_diff : ∀ (σ : ℝ) (f : Bundle → ℝ) (θi : Bundle → Bundle → ℝ),
      (∑ s : Bundle, σ * (∑ t, θi s t) * f s) - (∑ s : Bundle, σ * (∑ t, θi t s) * f s) =
      ∑ s : Bundle, ∑ t : Bundle, θi s t * (σ * (f s - f t)) := by
    intro σ f θi
    have h1 : ∑ s : Bundle, σ * (∑ t, θi s t) * f s =
        ∑ s : Bundle, ∑ t : Bundle, θi s t * (σ * f s) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => by ring
    have h2 : ∑ s : Bundle, σ * (∑ t, θi t s) * f s =
        ∑ s : Bundle, ∑ t : Bundle, θi s t * (σ * f t) := by
      have : ∑ s : Bundle, σ * (∑ t, θi t s) * f s =
          ∑ s : Bundle, ∑ t : Bundle, θi t s * (σ * f s) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [this, Finset.sum_comm]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  have hdem_shift_x : ∀ (f : Bundle → ℝ),
      ∑ i : ι, ∑ s : Bundle, M.sign i * xw' i s * f s =
      (∑ i : ι, ∑ s : Bundle, M.sign i * x.w i s * f s) -
      (∑ i : ι, ∑ s : Bundle, ∑ t : Bundle, θ i s t * (M.sign i * (f s - f t))) := by
    intro f; dsimp only [xw']
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsp : ∑ s : Bundle, M.sign i * (x.w i s - ∑ t, θ i s t + ∑ t, θ i t s) * f s =
        (∑ s, M.sign i * x.w i s * f s) - (∑ s, M.sign i * (∑ t, θ i s t) * f s) +
        (∑ s, M.sign i * (∑ t, θ i t s) * f s) := by
      have : ∀ s, M.sign i * (x.w i s - ∑ t, θ i s t + ∑ t, θ i t s) * f s =
          M.sign i * x.w i s * f s - M.sign i * (∑ t, θ i s t) * f s +
          M.sign i * (∑ t, θ i t s) * f s := fun s => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith [hrow_diff (M.sign i) f (θ i)]
  have hdem_shift_y : ∀ (f : Bundle → ℝ),
      ∑ i : ι, ∑ s : Bundle, M.sign i * yw' i s * f s =
      (∑ i : ι, ∑ s : Bundle, M.sign i * y.w i s * f s) +
      (∑ i : ι, ∑ s : Bundle, ∑ t : Bundle, θ i s t * (M.sign i * (f s - f t))) := by
    intro f; dsimp only [yw']
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsp : ∑ s : Bundle, M.sign i * (y.w i s + ∑ t, θ i s t - ∑ t, θ i t s) * f s =
        (∑ s, M.sign i * y.w i s * f s) + (∑ s, M.sign i * (∑ t, θ i s t) * f s) -
        (∑ s, M.sign i * (∑ t, θ i t s) * f s) := by
      have : ∀ s, M.sign i * (y.w i s + ∑ t, θ i s t - ∑ t, θ i t s) * f s =
          M.sign i * y.w i s * f s + M.sign i * (∑ t, θ i s t) * f s -
          M.sign i * (∑ t, θ i t s) * f s := fun s => by ring
      simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith [hrow_diff (M.sign i) f (θ i)]
  have hθ_sumA' : (∑ i : ι, ∑ s : Bundle, ∑ t : Bundle,
      θ i s t * (M.sign i * ((bundleVec s).1 - (bundleVec t).1))) = 1 := hθ_sumA
  have hθ_sumB' : (∑ i : ι, ∑ s : Bundle, ∑ t : Bundle,
      θ i s t * (M.sign i * ((bundleVec s).2 - (bundleVec t).2))) = 0 := hθ_sumB
  refine ⟨
    { w := xw', nonneg := hxw_nn, sum_one := hxw_sum,
      dem_A := by rw [hdem_shift_x (fun s => (bundleVec s).1), x.dem_A, hθ_sumA']; ring,
      dem_B := by rw [hdem_shift_x (fun s => (bundleVec s).2), x.dem_B, hθ_sumB']; ring },
    { w := yw', nonneg := hyw_nn, sum_one := hyw_sum,
      dem_A := by rw [hdem_shift_y (fun s => (bundleVec s).1), y.dem_A, hθ_sumA']; ring,
      dem_B := by rw [hdem_shift_y (fun s => (bundleVec s).2), y.dem_B, hθ_sumB']; ring },
    ?_⟩
  -- Exact surplus conservation: xw' + yw' = x.w + y.w pointwise!
  dsimp [Feas.val, xw', yw']
  simp_rw [← Finset.sum_add_distrib, ← add_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
  ring

/-! ## 3. Pointwise Domination of `C+`, `C-`, and `G_{AB}` by Shifted Single-Good Gaps -/

/-- `C+ := W(eA) + W(eB) - W(0) - W(eAB)` is bounded pointwise by `G_A(eB) = 2 W(eB) - W(eB-eA) - W(eAB)`. -/
theorem C_plus_le_gap_A_eB {W0 WpA WpB WpAB W_BmA : ℝ}
    (hpara : W0 + WpB ≥ WpA + W_BmA) :
    WpA + WpB - W0 - WpAB ≤ 2 * WpB - W_BmA - WpAB := by
  linarith

/-- Symmetric bound: `C+ ≤ G_B(eA)`. -/
theorem C_plus_le_gap_B_eA {W0 WpA WpB WpAB W_AmB : ℝ}
    (hpara : W0 + WpA ≥ WpB + W_AmB) :
    WpA + WpB - W0 - WpAB ≤ 2 * WpA - W_AmB - WpAB := by
  linarith

/-- `C- := W(-eA) + W(-eB) - W(0) - W(-eAB)` is bounded pointwise by `G_A(-eB) = 2 W(-eB) - W(-eAB) - W(eA-eB)`. -/
theorem C_minus_le_gap_A_meB {W0 WmA WmB WmAB W_AmB : ℝ}
    (hpara : W0 + WmB ≥ WmA + W_AmB) :
    WmA + WmB - W0 - WmAB ≤ 2 * WmB - WmAB - W_AmB := by
  linarith

/-- Symmetric bound: `C- ≤ G_B(-eA)`. -/
theorem C_minus_le_gap_B_meA {W0 WmA WmB WmAB W_BmA : ℝ}
    (hpara : W0 + WmA ≥ WmB + W_BmA) :
    WmA + WmB - W0 - WmAB ≤ 2 * WmA - WmAB - W_BmA := by
  linarith

/-- Exact algebraic decomposition `G_{AB} = G_A(0) + G_B(0) + C+ + C-`. -/
theorem gap_AB_decomp (W0 WpA WmA WpB WmB WpAB WmAB : ℝ) :
    (2 * W0 - WmAB - WpAB) =
    (2 * W0 - WmA - WpA) + (2 * W0 - WmB - WpB) +
    (WpA + WpB - W0 - WpAB) + (WmA + WmB - W0 - WmAB) := by
  ring

/-- Pointwise bound on `G_{AB}` by four shifted single-good gaps. -/
theorem gap_AB_le_four_single_gaps
    (W0 WpA WmA WpB WmB WpAB WmAB W_AmB W_BmA : ℝ)
    (hpara_plus : W0 + WpB ≥ WpA + W_BmA)
    (hpara_minus : W0 + WmB ≥ WmA + W_AmB) :
    2 * W0 - WmAB - WpAB ≤
    (2 * W0 - WmA - WpA) + (2 * W0 - WmB - WpB) +
    (2 * WpB - W_BmA - WpAB) + (2 * WmB - WmAB - W_AmB) := by
  linarith

/-- Monotonicity of `min 1 (max 0 x)^2` under pointwise domination. -/
theorem min_one_pos_sq_le {c g : ℝ} (hcg : c ≤ g) (hg : 0 ≤ g) :
    (min 1 (max 0 c)) ^ 2 ≤ (min 1 g) ^ 2 := by
  have h1 : 0 ≤ min 1 (max 0 c) := le_min (by norm_num) (le_max_left 0 c)
  have h2 : min 1 (max 0 c) ≤ min 1 g := min_le_min_left 1 (max_le hg hcg)
  nlinarith

/-- Four-term Cauchy-Schwarz bound for truncated squares. -/
theorem min_one_four_sum_sq_le {x1 x2 x3 x4 g : ℝ}
    (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4)
    (hg0 : 0 ≤ g) (hle : g ≤ x1 + x2 + x3 + x4) :
    (min 1 g) ^ 2 ≤
    4 * ((min 1 x1) ^ 2 + (min 1 x2) ^ 2 + (min 1 x3) ^ 2 + (min 1 x4) ^ 2) := by
  have hmin : min 1 g ≤ min 1 x1 + min 1 x2 + min 1 x3 + min 1 x4 := by
    by_cases a1 : 1 ≤ x1
    · rw [min_eq_left a1]
      have : 0 ≤ min 1 x2 := le_min (by norm_num) h2
      have : 0 ≤ min 1 x3 := le_min (by norm_num) h3
      have : 0 ≤ min 1 x4 := le_min (by norm_num) h4
      have : min 1 g ≤ 1 := min_le_left 1 g
      linarith
    · by_cases a2 : 1 ≤ x2
      · rw [min_eq_left a2]
        have : 0 ≤ min 1 x1 := le_min (by norm_num) h1
        have : 0 ≤ min 1 x3 := le_min (by norm_num) h3
        have : 0 ≤ min 1 x4 := le_min (by norm_num) h4
        have : min 1 g ≤ 1 := min_le_left 1 g
        linarith
      · by_cases a3 : 1 ≤ x3
        · rw [min_eq_left a3]
          have : 0 ≤ min 1 x1 := le_min (by norm_num) h1
          have : 0 ≤ min 1 x2 := le_min (by norm_num) h2
          have : 0 ≤ min 1 x4 := le_min (by norm_num) h4
          have : min 1 g ≤ 1 := min_le_left 1 g
          linarith
        · by_cases a4 : 1 ≤ x4
          · rw [min_eq_left a4]
            have : 0 ≤ min 1 x1 := le_min (by norm_num) h1
            have : 0 ≤ min 1 x2 := le_min (by norm_num) h2
            have : 0 ≤ min 1 x3 := le_min (by norm_num) h3
            have : min 1 g ≤ 1 := min_le_left 1 g
            linarith
          · push Not at a1 a2 a3 a4
            rw [min_eq_right (le_of_lt a1), min_eq_right (le_of_lt a2),
                min_eq_right (le_of_lt a3), min_eq_right (le_of_lt a4)]
            exact le_trans (min_le_right 1 g) hle
  have hgnn : 0 ≤ min 1 g := le_min (by norm_num) hg0
  nlinarith [sq_nonneg (min 1 x1 - min 1 x2), sq_nonneg (min 1 x1 - min 1 x3),
             sq_nonneg (min 1 x1 - min 1 x4), sq_nonneg (min 1 x2 - min 1 x3),
             sq_nonneg (min 1 x2 - min 1 x4), sq_nonneg (min 1 x3 - min 1 x4)]

/-! ## 4. Two-Seller Exchangeability Building Blocks (from PROOF_NEW.md) -/

/-- Four-way maximum evaluation for the two-seller enlarged market `M_{n+2}` at any base shift `d₀`. -/
theorem two_seller_exact
    (Wm3 Wm2 Wm1 W0 Wp1 Wp2 x1 x2 : ℝ)
    (hc1 : Wm3 - Wm2 ≤ Wm2 - Wm1)
    (hc2 : Wm2 - Wm1 ≤ Wm1 - W0)
    (hc3 : W0 - Wp1 ≤ Wp1 - Wp2)
    (hx1 : Wm1 - W0 < x1)
    (hx12 : x1 < x2)
    (hx2 : x2 < W0 - Wp1) :
    let Wm1' := max (max Wm1 (Wm2 - x1)) (max (Wm2 - x2) (Wm3 - x1 - x2))
    let W0'  := max (max W0  (Wm1 - x1)) (max (Wm1 - x2) (Wm2 - x1 - x2))
    let Wp1' := max (max Wp1 (W0  - x1)) (max (W0  - x2) (Wm1 - x1 - x2))
    let Wp2' := max (max Wp2 (Wp1 - x1)) (max (Wp1 - x2) (W0  - x1 - x2))
    Wm1' - W0' = Wm1 - W0 ∧ W0' - Wp1' = x1 ∧ Wp1' - Wp2' = x2 := by
  dsimp
  have hWm1' : max (max Wm1 (Wm2 - x1)) (max (Wm2 - x2) (Wm3 - x1 - x2)) = Wm1 := by
    apply le_antisymm
    · apply max_le
      · apply max_le <;> linarith
      · apply max_le <;> linarith
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hW0' : max (max W0 (Wm1 - x1)) (max (Wm1 - x2) (Wm2 - x1 - x2)) = W0 := by
    apply le_antisymm
    · apply max_le
      · apply max_le <;> linarith
      · apply max_le <;> linarith
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hWp1' : max (max Wp1 (W0 - x1)) (max (W0 - x2) (Wm1 - x1 - x2)) = W0 - x1 := by
    apply le_antisymm
    · apply max_le
      · apply max_le <;> linarith
      · apply max_le <;> linarith
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hWp2' : max (max Wp2 (Wp1 - x1)) (max (Wp1 - x2) (W0 - x1 - x2)) = W0 - x1 - x2 := by
    apply le_antisymm
    · apply max_le
      · apply max_le <;> linarith
      · apply max_le <;> linarith
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  rw [hWm1', hW0', hWp1', hWp2']
  refine ⟨rfl, by ring, by ring⟩

/-- At most one ordered pair `(j1, j2)` with `j1 ≠ j2` can match `(q1, q2)` when `a` is injective. -/
theorem two_seller_card_le_one {n : ℕ} (a : Fin n → ℝ) (ha : Function.Injective a) (q1 q2 : ℝ) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 ≠ p.2 ∧ a p.1 = q1 ∧ a p.2 = q2)).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro p hp r hr
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hr
  ext
  · exact congrArg Fin.val (ha (hp.2.1.trans hr.2.1.symm))
  · exact congrArg Fin.val (ha (hp.2.2.trans hr.2.2.symm))

/-! ## 5. Hellinger / Total-Variation / Expectation-Shift & Step 1–3 Aggregation -/

/-- Squared Hellinger distance on a finite sample space:
`H²(p, q) = (1/2) * ∑ i, (√(p i) - √(q i))²`. -/
def hellingerSq {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : α, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2

/-- Total variation distance on a finite sample space:
`TV(p, q) = (1/2) * ∑ i, |p i - q i|`. -/
def tvDist {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : α, |p i - q i|

/-- Squared Hellinger distance is always nonnegative. -/
theorem hellingerSq_nonneg {α : Type*} [Fintype α] (p q : α → ℝ) :
    0 ≤ hellingerSq p q := by
  dsimp [hellingerSq]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- Total variation distance is always nonnegative. -/
theorem tvDist_nonneg {α : Type*} [Fintype α] (p q : α → ℝ) :
    0 ≤ tvDist p q := by
  dsimp [tvDist]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => abs_nonneg _)

/-- Exact identity `H²(p, q) = 1 - ∑ √(p i * q i)` for probability distributions `p, q`. -/
theorem hellingerSq_eq_one_sub_bhattacharyya {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp1 : ∑ i : α, p i = 1) (hq1 : ∑ i : α, q i = 1) :
    hellingerSq p q = 1 - ∑ i : α, Real.sqrt (p i * q i) := by
  dsimp [hellingerSq]
  have hterm : ∀ i : α, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 =
      p i + q i - 2 * Real.sqrt (p i * q i) := by
    intro i
    have h1 : Real.sqrt (p i) ^ 2 = p i := Real.sq_sqrt (hp i)
    have h2 : Real.sqrt (q i) ^ 2 = q i := Real.sq_sqrt (hq i)
    have h3 : Real.sqrt (p i) * Real.sqrt (q i) = Real.sqrt (p i * q i) :=
      (Real.sqrt_mul (hp i) (q i)).symm
    nlinarith
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp1, hq1]
  ring

/-- Lower Le Cam inequality: `H²(p, q) ≤ TV(p, q)`. -/
theorem hellingerSq_le_tvDist {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    hellingerSq p q ≤ tvDist p q := by
  dsimp [hellingerSq, tvDist]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  have hsp : 0 ≤ Real.sqrt (p i) := Real.sqrt_nonneg _
  have hsq : 0 ≤ Real.sqrt (q i) := Real.sqrt_nonneg _
  have hdiff : |p i - q i| = |Real.sqrt (p i) - Real.sqrt (q i)| * (Real.sqrt (p i) + Real.sqrt (q i)) := by
    have : p i - q i = (Real.sqrt (p i) - Real.sqrt (q i)) * (Real.sqrt (p i) + Real.sqrt (q i)) := by
      nlinarith [Real.sq_sqrt (hp i), Real.sq_sqrt (hq i)]
    rw [this, abs_mul, abs_of_nonneg (add_nonneg hsp hsq)]
  rw [hdiff]
  have hsq_eq : (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 =
      |Real.sqrt (p i) - Real.sqrt (q i)| * |Real.sqrt (p i) - Real.sqrt (q i)| := by
    rw [← sq_abs]; ring
  rw [hsq_eq]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have : |Real.sqrt (p i) - Real.sqrt (q i)| ≤ Real.sqrt (p i) + Real.sqrt (q i) := by
    rw [abs_le]; constructor <;> linarith
  exact this

/-- Sharp upper Le Cam inequality: `TV(p, q)² ≤ H²(p, q) * (2 - H²(p, q))`. -/
theorem tvDist_sq_le_hellinger_sharp {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp1 : ∑ i : α, p i = 1) (hq1 : ∑ i : α, q i = 1) :
    (tvDist p q) ^ 2 ≤ hellingerSq p q * (2 - hellingerSq p q) := by
  have hsum_abs : ∑ i : α, |p i - q i| =
      ∑ i : α, |Real.sqrt (p i) - Real.sqrt (q i)| * (Real.sqrt (p i) + Real.sqrt (q i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have : p i - q i = (Real.sqrt (p i) - Real.sqrt (q i)) * (Real.sqrt (p i) + Real.sqrt (q i)) := by
      nlinarith [Real.sq_sqrt (hp i), Real.sq_sqrt (hq i)]
    rw [this, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun i => |Real.sqrt (p i) - Real.sqrt (q i)|)
    (fun i => Real.sqrt (p i) + Real.sqrt (q i))
  have hsum1 : ∑ i : α, |Real.sqrt (p i) - Real.sqrt (q i)| ^ 2 = 2 * hellingerSq p q := by
    simp_rw [sq_abs]; dsimp [hellingerSq]; ring
  have hsum2 : ∑ i : α, (Real.sqrt (p i) + Real.sqrt (q i)) ^ 2 = 4 - 2 * hellingerSq p q := by
    have hpt : ∀ i : α, (Real.sqrt (p i) + Real.sqrt (q i)) ^ 2 +
        (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 = 2 * (p i + q i) := by
      intro i; nlinarith [Real.sq_sqrt (hp i), Real.sq_sqrt (hq i)]
    have htot : (∑ i : α, (Real.sqrt (p i) + Real.sqrt (q i)) ^ 2) +
        (∑ i : α, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2) = 4 := by
      rw [← Finset.sum_add_distrib]
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, hp1, hq1]
      norm_num
    dsimp [hellingerSq] at *; linarith
  rw [hsum1, hsum2] at hcs
  dsimp [tvDist]
  rw [hsum_abs]
  nlinarith

/-- Standard upper Le Cam inequality: `TV(p, q) ≤ √2 * √(H²(p, q))`. -/
theorem tvDist_le_sqrt_two_hellinger {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp1 : ∑ i : α, p i = 1) (hq1 : ∑ i : α, q i = 1) :
    tvDist p q ≤ Real.sqrt 2 * Real.sqrt (hellingerSq p q) := by
  have hnn : 0 ≤ tvDist p q := tvDist_nonneg p q
  have hHnn : 0 ≤ hellingerSq p q := hellingerSq_nonneg p q
  have hsq : (tvDist p q) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt (hellingerSq p q)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hHnn]
    have := tvDist_sq_le_hellinger_sharp p q hp hq hp1 hq1
    nlinarith
  nlinarith [sq_nonneg (tvDist p q - Real.sqrt 2 * Real.sqrt (hellingerSq p q)),
             mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg (hellingerSq p q))]

/-- Product subadditivity lemma for Hellinger tensorization:
`1 - ∏_{i ∈ s} (1 - h i) ≤ ∑_{i ∈ s} h i` for `h i ∈ [0, 1]`. -/
theorem prod_one_sub_ge {α : Type*} (s : Finset α) (h : α → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ h i) (h1 : ∀ i ∈ s, h i ≤ 1) :
    1 - ∏ i ∈ s, (1 - h i) ≤ ∑ i ∈ s, h i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ h a := h0 a (Finset.mem_insert_self a s)
    have ha1 : h a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have ih' : 1 - ∏ i ∈ s, (1 - h i) ≤ ∑ i ∈ s, h i :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hprod_nn : 0 ≤ ∏ i ∈ s, (1 - h i) :=
      Finset.prod_nonneg fun i hi => by linarith [h1 i (Finset.mem_insert_of_mem hi)]
    have hprod_le1 : ∏ i ∈ s, (1 - h i) ≤ 1 := by
      have : ∀ (t : Finset α), (∀ i ∈ t, 0 ≤ h i) → (∀ i ∈ t, h i ≤ 1) →
          0 ≤ ∏ i ∈ t, (1 - h i) ∧ ∏ i ∈ t, (1 - h i) ≤ 1 := by
        intro t ht0 ht1
        induction t using Finset.induction_on with
        | empty => simp
        | insert b t hb iht =>
          rw [Finset.prod_insert hb]
          have hb0 := ht0 b (Finset.mem_insert_self b t)
          have hb1 := ht1 b (Finset.mem_insert_self b t)
          have ⟨ip0, ip1⟩ := iht (fun i hi => ht0 i (Finset.mem_insert_of_mem hi))
                                (fun i hi => ht1 i (Finset.mem_insert_of_mem hi))
          exact ⟨mul_nonneg (by linarith) ip0, by nlinarith⟩
      exact (this s (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
                    (fun i hi => h1 i (Finset.mem_insert_of_mem hi))).2
    nlinarith

/-- L² expectation-shift inequality via Hellinger distance:
`|∑ z_i (p_i - q_i)| ≤ 2 * √(H²(p, q)) * √(∑ z_i² p_i + ∑ z_i² q_i)`. -/
theorem expectation_shift_le_hellinger {α : Type*} [Fintype α]
    (p q z : α → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    |∑ i : α, z i * (p i - q i)| ≤
    2 * Real.sqrt (hellingerSq p q) *
      Real.sqrt ((∑ i : α, (z i) ^ 2 * p i) + (∑ i : α, (z i) ^ 2 * q i)) := by
  have hfac : ∑ i : α, z i * (p i - q i) =
      ∑ i : α, (Real.sqrt (p i) - Real.sqrt (q i)) *
        (z i * (Real.sqrt (p i) + Real.sqrt (q i))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdiff : p i - q i = (Real.sqrt (p i) - Real.sqrt (q i)) * (Real.sqrt (p i) + Real.sqrt (q i)) := by
      nlinarith [Real.sq_sqrt (hp i), Real.sq_sqrt (hq i)]
    rw [hdiff]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun i => Real.sqrt (p i) - Real.sqrt (q i))
    (fun i => z i * (Real.sqrt (p i) + Real.sqrt (q i)))
  have hterm1 : ∑ i : α, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 = 2 * hellingerSq p q := by
    dsimp [hellingerSq]; ring
  have hterm2 : ∑ i : α, (z i * (Real.sqrt (p i) + Real.sqrt (q i))) ^ 2 ≤
      2 * ((∑ i : α, (z i) ^ 2 * p i) + (∑ i : α, (z i) ^ 2 * q i)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsq : (Real.sqrt (p i) + Real.sqrt (q i)) ^ 2 ≤ 2 * (p i + q i) := by
      nlinarith [sq_nonneg (Real.sqrt (p i) - Real.sqrt (q i)),
                 Real.sq_sqrt (hp i), Real.sq_sqrt (hq i)]
    nlinarith [sq_nonneg (z i)]
  have hHnn : 0 ≤ hellingerSq p q := hellingerSq_nonneg p q
  have hZnn : 0 ≤ (∑ i : α, (z i) ^ 2 * p i) + (∑ i : α, (z i) ^ 2 * q i) :=
    add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hp i))
               (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hq i))
  have hsq_bound : (∑ i : α, z i * (p i - q i)) ^ 2 ≤
      (2 * Real.sqrt (hellingerSq p q) *
        Real.sqrt ((∑ i : α, (z i) ^ 2 * p i) + (∑ i : α, (z i) ^ 2 * q i))) ^ 2 := by
    rw [hfac]
    have h1 : (2 * Real.sqrt (hellingerSq p q) *
        Real.sqrt ((∑ i : α, (z i) ^ 2 * p i) + (∑ i : α, (z i) ^ 2 * q i))) ^ 2 =
        4 * hellingerSq p q *
          ((∑ i : α, (z i) ^ 2 * p i) + (∑ i : α, (z i) ^ 2 * q i)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hHnn, Real.sq_sqrt hZnn]; ring
    rw [h1]
    rw [hterm1] at hcs
    nlinarith
  have hrhs_nn : 0 ≤ 2 * Real.sqrt (hellingerSq p q) *
      Real.sqrt ((∑ i : α, (z i) ^ 2 * p i) + (∑ i : α, (z i) ^ 2 * q i)) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_iff.mpr ⟨hrhs_nn, hsq_bound⟩

/-- Combining Fisher-information Hellinger bound `H² ≤ (N * I_f / 8) * t²` with
Gap (i) second-moment bound `E_p[Z²], E_q[Z²] ≤ C_g / η²`. -/
theorem shift_bound_from_fisher {diff Hsq EZ2_p EZ2_q N If t Cg η : ℝ}
    (hHnn : 0 ≤ Hsq) (hZnn : 0 ≤ EZ2_p + EZ2_q) (hη : 0 < η)
    (hN : 0 ≤ N) (hIf : 0 ≤ If) (hCg : 0 ≤ Cg)
    (hshift : |diff| ≤ 2 * Real.sqrt Hsq * Real.sqrt (EZ2_p + EZ2_q))
    (hH : Hsq ≤ (N * If / 8) * t ^ 2)
    (hp : EZ2_p ≤ Cg / η ^ 2)
    (hq : EZ2_q ≤ Cg / η ^ 2) :
    |diff| ≤ Real.sqrt (N * If * Cg) * |t| / η := by
  have hsq : |diff| ^ 2 ≤ (Real.sqrt (N * If * Cg) * |t| / η) ^ 2 := by
    have h1 : |diff| ^ 2 ≤ 4 * Hsq * (EZ2_p + EZ2_q) := by
      have := mul_self_le_mul_self (abs_nonneg diff) hshift
      have hl : |diff| * |diff| = |diff| ^ 2 := by ring
      have hr : (2 * Real.sqrt Hsq * Real.sqrt (EZ2_p + EZ2_q)) *
          (2 * Real.sqrt Hsq * Real.sqrt (EZ2_p + EZ2_q)) = 4 * Hsq * (EZ2_p + EZ2_q) := by
        calc (2 * Real.sqrt Hsq * Real.sqrt (EZ2_p + EZ2_q)) *
              (2 * Real.sqrt Hsq * Real.sqrt (EZ2_p + EZ2_q))
            = 4 * (Real.sqrt Hsq * Real.sqrt Hsq) *
              (Real.sqrt (EZ2_p + EZ2_q) * Real.sqrt (EZ2_p + EZ2_q)) := by ring
          _ = 4 * Hsq * (EZ2_p + EZ2_q) := by
              rw [Real.mul_self_sqrt hHnn, Real.mul_self_sqrt hZnn]
      linarith
    have hsum : EZ2_p + EZ2_q ≤ 2 * Cg / η ^ 2 := by
      have : Cg / η ^ 2 + Cg / η ^ 2 = 2 * Cg / η ^ 2 := by ring
      linarith
    have h2 : 4 * Hsq * (EZ2_p + EZ2_q) ≤ 4 * ((N * If / 8) * t ^ 2) * (2 * Cg / η ^ 2) := by
      exact mul_le_mul (by linarith) hsum hZnn (by nlinarith [sq_nonneg t])
    have h3 : 4 * ((N * If / 8) * t ^ 2) * (2 * Cg / η ^ 2) =
        (Real.sqrt (N * If * Cg) * |t| / η) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), sq_abs]
      ring
    linarith
  have hrhs_nn : 0 ≤ Real.sqrt (N * If * Cg) * |t| / η := by positivity
  nlinarith [abs_nonneg diff]

/-- Algebraic upper bound on the local smoothly-weighted transport Fisher integrand:
for score `s = -φ' - φ * (f'/f)`, `s² * f ≤ 2 * φ'² * f + 2 * φ² * (f'² / f)`. -/
theorem local_transport_fisher_pointwise {f fp phi phip : ℝ} (hf : 0 < f) :
    (-phip - phi * (fp / f)) ^ 2 * f ≤
    2 * phip ^ 2 * f + 2 * phi ^ 2 * (fp ^ 2 / f) := by
  have h1 : (-phip - phi * (fp / f)) ^ 2 ≤ 2 * phip ^ 2 + 2 * (phi * (fp / f)) ^ 2 := by
    nlinarith [sq_nonneg (phip - phi * (fp / f))]
  have h2 : (phi * (fp / f)) ^ 2 * f = phi ^ 2 * (fp ^ 2 / f) := by
    field_simp
  nlinarith

/-- Step 1–3 aggregation theorem combining:
- Step 1: allocation-change near-tie bound `E_alloc ≤ 12 * f_max * E_G2`
- Step 2: Gap (i) four-term domination bound `E_G2 ≤ 32 / ((cM * fmin)² * (n+2)*(n+1)) + p_bad`
- Step 3: residual price-impact / shift bound `E_shift ≤ C_s / ((n+2)*(n+1))`
into the final `O(η⁻²)` net ex-ante gain bound. -/
theorem step123_net_gain_aggregation
    {E_net E_alloc E_shift E_G2 fmax fmin cM Cs p_bad n : ℝ}
    (hfmax : 0 ≤ fmax)
    (hdecomp : E_net ≤ E_alloc + E_shift)
    (hstep1 : E_alloc ≤ 12 * fmax * E_G2)
    (hstep2 : E_G2 ≤ 32 / ((cM * fmin) ^ 2 * (n + 2) * (n + 1)) + p_bad)
    (hstep3 : E_shift ≤ Cs / ((n + 2) * (n + 1))) :
    E_net ≤ (384 * fmax / (cM * fmin) ^ 2 + Cs) / ((n + 2) * (n + 1)) + 12 * fmax * p_bad := by
  have h1 : 12 * fmax * E_G2 ≤
      12 * fmax * (32 / ((cM * fmin) ^ 2 * (n + 2) * (n + 1)) + p_bad) :=
    mul_le_mul_of_nonneg_left hstep2 (by linarith)
  have h2 : 12 * fmax * (32 / ((cM * fmin) ^ 2 * (n + 2) * (n + 1)) + p_bad) +
      Cs / ((n + 2) * (n + 1)) =
      (384 * fmax / (cM * fmin) ^ 2 + Cs) / ((n + 2) * (n + 1)) + 12 * fmax * p_bad := by
    simp only [div_eq_mul_inv, mul_inv]
    ring
  linarith

end ZachariadisYangComp
