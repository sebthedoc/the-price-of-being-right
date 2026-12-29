import Mathlib

/-!
# Identical-goods subclass of Jin and Tao (2025): n = 2 existence and R1/R2/R3 lemmas

Formalisation of Sections 6 and 7 of `swarm6/jin-tao-efx/REPORT.md`:
1. Definitions of identical-goods bi-valued allocations `(x_i, y_i)`, utility
   `u_i = r_i * x_i + y_i`, `EFX`, `PO`, normalized utility `v_i = u_i / r_i`,
   `leximin`, and the PO-sufficient cap `noR1Cap`.
2. Universal PO sufficiency (`noR1Cap_implies_PO`) for all `n` and all positive ratios.
3. Complete constructive `n = 2` existence proof for ALL real ratios `r_1 ≥ r_2 > 1`
   (EFX + PO via the explicit 3-case formula, plus monotonicity `x_1 ≥ x_2` and `y_1 ≤ y_2`).
4. Universal Lemmas A, B, and C for integer ratios `r_1 ≥ ... ≥ r_n ≥ 2`.
5. Complete `n = 2` termination proof for the strict-priority repair algorithm
   `R1 > R2 > R3(r_1 ≥ r_2) > R3(r_2 < r_1)`.
6. Concrete non-vacuous examples.
-/

open scoped BigOperators

namespace JinTaoIdent

/-! ## 1. Core Definitions (general `n`, real ratios) -/

/-- An allocation of `nL` identical large items and `nS` identical small items
among `n` agents. -/
structure Alloc (n nL nS : ℕ) where
  x : Fin n → ℕ
  y : Fin n → ℕ
  sum_x : ∑ i, x i = nL
  sum_y : ∑ i, y i = nS

/-- Agent `i`'s utility for bundle `(x_j, y_j)` under real large-item value `r i`. -/
def util {n : ℕ} (r : Fin n → ℝ) (i : Fin n) (x y : ℕ) : ℝ :=
  r i * x + y

/-- Utility of agent `i` for agent `j`'s bundle in allocation `A`. -/
def bundleUtil {n nL nS : ℕ} (r : Fin n → ℝ) (A : Alloc n nL nS) (i j : Fin n) : ℝ :=
  util r i (A.x j) (A.y j)

/-- Agent `i` EFX-envies agent `j` in allocation `A` (real ratios `r i > 0`):
removing any single item from `j`'s bundle leaves `i` strictly better off than `A_i`.
Since `r i > 1`, the minimum-value item in `j`'s bundle is a small item if `y j ≥ 1`,
and a large item if `y j = 0` and `x j ≥ 1`. -/
def EFXEnvies {n nL nS : ℕ} (r : Fin n → ℝ) (A : Alloc n nL nS) (i j : Fin n) : Prop :=
  (A.y j ≥ 1 ∧ bundleUtil r A i i < bundleUtil r A i j - 1) ∨
  (A.y j = 0 ∧ A.x j ≥ 1 ∧ bundleUtil r A i i < bundleUtil r A i j - r i)

/-- Allocation `A` is EFX if no agent EFX-envies another. -/
def IsEFX {n nL nS : ℕ} (r : Fin n → ℝ) (A : Alloc n nL nS) : Prop :=
  ∀ i j : Fin n, ¬ EFXEnvies r A i j

/-- Allocation `B` Pareto-dominates allocation `A`. -/
def ParetoDominates {n nL nS : ℕ} (r : Fin n → ℝ) (B A : Alloc n nL nS) : Prop :=
  (∀ i : Fin n, bundleUtil r A i i ≤ bundleUtil r B i i) ∧
  (∃ i : Fin n, bundleUtil r A i i < bundleUtil r B i i)

/-- Allocation `A` is Pareto optimal (PO). -/
def IsPO {n nL nS : ℕ} (r : Fin n → ℝ) (A : Alloc n nL nS) : Prop :=
  ¬ ∃ B : Alloc n nL nS, ParetoDominates r B A

/-- Sufficient condition for PO (the R1/Type II cap): whenever `r k > r i`, either
agent `i` holds no large item or agent `k` holds fewer than `r i` small items. -/
def noR1Cap {n nL nS : ℕ} (r : Fin n → ℝ) (A : Alloc n nL nS) : Prop :=
  ∀ k i : Fin n, r i < r k → A.x i = 0 ∨ (A.y k : ℝ) < r i

/-- Universal sufficiency of `noR1Cap` for PO (all `n`, all real ratios). -/
theorem noR1Cap_implies_PO {n nL nS : ℕ} (r : Fin n → ℝ) (A : Alloc n nL nS)
    (hcap : noR1Cap r A) : IsPO r A := by
  rintro ⟨B, hle, ⟨i0, hlt⟩⟩
  let Δx : Fin n → ℝ := fun i => (B.x i : ℝ) - (A.x i : ℝ)
  let Δy : Fin n → ℝ := fun i => (B.y i : ℝ) - (A.y i : ℝ)
  have hsum_dx : ∑ i, Δx i = 0 := by
    simp only [Δx, Finset.sum_sub_distrib]
    have hxB : (∑ i, (B.x i : ℝ)) = (nL : ℝ) := by exact_mod_cast B.sum_x
    have hxA : (∑ i, (A.x i : ℝ)) = (nL : ℝ) := by exact_mod_cast A.sum_x
    linarith
  have hsum_dy : ∑ i, Δy i = 0 := by
    simp only [Δy, Finset.sum_sub_distrib]
    have hyB : (∑ i, (B.y i : ℝ)) = (nS : ℝ) := by exact_mod_cast B.sum_y
    have hyA : (∑ i, (A.y i : ℝ)) = (nS : ℝ) := by exact_mod_cast A.sum_y
    linarith
  have hineq : ∀ i, -Δy i ≤ r i * Δx i := by
    intro i
    have hi := hle i
    simp only [bundleUtil, util, Δx, Δy] at hi ⊢
    linarith
  have hstrict0 : -Δy i0 < r i0 * Δx i0 := by
    simp only [bundleUtil, util, Δx, Δy] at hlt ⊢
    linarith
  -- Let S_neg be agents with B.x i < A.x i (i.e. Δx i < 0).
  let S_neg : Finset (Fin n) := Finset.univ.filter (fun i => B.x i < A.x i)
  by_cases hne : S_neg.Nonempty
  · -- Pick b0 ∈ S_neg minimizing r.
    obtain ⟨b0, hb0_mem, hb0_min⟩ := S_neg.exists_min_image r hne
    have hb0_lt : B.x b0 < A.x b0 := (Finset.mem_filter.mp hb0_mem).2
    have hb0_pos : A.x b0 ≠ 0 := by omega
    -- Claim: for every i, -Δy i ≤ r b0 * Δx i.
    have hbound : ∀ i, -Δy i ≤ r b0 * Δx i := by
      intro i
      by_cases hdx : B.x i < A.x i
      · have hri : r b0 ≤ r i := hb0_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdx⟩)
        have hdxi : Δx i ≤ 0 := by
          have : (B.x i : ℝ) < (A.x i : ℝ) := by exact_mod_cast hdx
          linarith
        nlinarith [hineq i]
      · by_cases heq : B.x i = A.x i
        · have hdxi : Δx i = 0 := by simp [Δx, heq]
          rw [hdxi, mul_zero]
          have := hineq i
          rw [hdxi, mul_zero] at this
          exact this
        · have hgt : A.x i < B.x i := by omega
          have hdxi_ge : (1 : ℝ) ≤ Δx i := by
            have : A.x i + 1 ≤ B.x i := by omega
            have : (A.x i : ℝ) + 1 ≤ (B.x i : ℝ) := by exact_mod_cast this
            linarith
          by_cases hri : r i ≤ r b0
          · nlinarith [hineq i]
          · push_neg at hri
            have hyi : (A.y i : ℝ) < r b0 := by
              rcases hcap i b0 hri with h0 | hylt
              · exact absurd h0 hb0_pos
              · exact hylt
            have hneg_dy : -Δy i ≤ (A.y i : ℝ) := by
              have : (0 : ℝ) ≤ (B.y i : ℝ) := Nat.cast_nonneg _
              linarith
            have hb0_pos_r : 0 < r b0 := by
              have : (0 : ℝ) ≤ (A.y i : ℝ) := Nat.cast_nonneg _
              linarith
            nlinarith
    -- Check that strict inequality holds for i0.
    have hstrict_b0 : -Δy i0 < r b0 * Δx i0 := by
      by_cases hdx : B.x i0 < A.x i0
      · have hri : r b0 ≤ r i0 := hb0_min i0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdx⟩)
        have hdxi : Δx i0 ≤ 0 := by
          have : (B.x i0 : ℝ) < (A.x i0 : ℝ) := by exact_mod_cast hdx
          linarith
        nlinarith [hstrict0]
      · by_cases heq : B.x i0 = A.x i0
        · have hdxi : Δx i0 = 0 := by simp [Δx, heq]
          rw [hdxi, mul_zero]
          rw [hdxi, mul_zero] at hstrict0
          exact hstrict0
        · have hgt : A.x i0 < B.x i0 := by omega
          have hdxi_ge : (1 : ℝ) ≤ Δx i0 := by
            have : A.x i0 + 1 ≤ B.x i0 := by omega
            have : (A.x i0 : ℝ) + 1 ≤ (B.x i0 : ℝ) := by exact_mod_cast this
            linarith
          by_cases hri : r i0 ≤ r b0
          · nlinarith [hstrict0]
          · push_neg at hri
            have hyi : (A.y i0 : ℝ) < r b0 := by
              rcases hcap i0 b0 hri with h0 | hylt
              · exact absurd h0 hb0_pos
              · exact hylt
            have hneg_dy : -Δy i0 ≤ (A.y i0 : ℝ) := by
              have : (0 : ℝ) ≤ (B.y i0 : ℝ) := Nat.cast_nonneg _
              linarith
            have hb0_pos_r : 0 < r b0 := by
              have : (0 : ℝ) ≤ (A.y i0 : ℝ) := Nat.cast_nonneg _
              linarith
            nlinarith
    have hsum_lt : ∑ i, (-Δy i) < ∑ i, r b0 * Δx i :=
      Finset.sum_lt_sum (fun i _ => hbound i) ⟨i0, Finset.mem_univ i0, hstrict_b0⟩
    rw [Finset.sum_neg_distrib, hsum_dy, neg_zero, ← Finset.mul_sum, hsum_dx, mul_zero] at hsum_lt
    linarith
  · -- No agent has B.x i < A.x i. Since ∑ Δx = 0, all B.x i = A.x i.
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hge : ∀ i, A.x i ≤ B.x i := by
      intro i
      by_contra hlt'
      push_neg at hlt'
      have : i ∈ S_neg := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩
      rw [hne] at this
      exact absurd this (Finset.notMem_empty _)
    have hdx_eq : ∀ i, Δx i = 0 := by
      have hall : ∀ i ∈ (Finset.univ : Finset (Fin n)), (A.x i : ℝ) = (B.x i : ℝ) := by
        have hsum_eq : ∑ i ∈ (Finset.univ : Finset (Fin n)), (A.x i : ℝ) =
            ∑ i ∈ (Finset.univ : Finset (Fin n)), (B.x i : ℝ) := by
          have h1 : (∑ i, (A.x i : ℝ)) = (nL : ℝ) := by exact_mod_cast A.sum_x
          have h2 : (∑ i, (B.x i : ℝ)) = (nL : ℝ) := by exact_mod_cast B.sum_x
          linarith
        exact (Finset.sum_eq_sum_iff_of_le (fun i _ => by exact_mod_cast hge i)).mp hsum_eq
      intro i
      have := hall i (Finset.mem_univ i)
      simp [Δx, this]
    have hbound : ∀ i, -Δy i ≤ 0 := fun i => by simpa [hdx_eq i] using hineq i
    have hstrict_0 : -Δy i0 < 0 := by simpa [hdx_eq i0] using hstrict0
    have hsum_lt : ∑ i, (-Δy i) < ∑ _i : Fin n, (0 : ℝ) :=
      Finset.sum_lt_sum (fun i _ => hbound i) ⟨i0, Finset.mem_univ i0, hstrict_0⟩
    rw [Finset.sum_neg_distrib, hsum_dy, neg_zero, Finset.sum_const_zero] at hsum_lt
    linarith

/-! ## 2. Constructive `n = 2` Existence Theorem (ALL real ratios `r_1 ≥ r_2 > 1`) -/

/-- Helper to construct a 2-agent allocation. -/
def mkAlloc2 (nL nS x1 x2 y1 y2 : ℕ) (hx : x1 + x2 = nL) (hy : y1 + y2 = nS) :
    Alloc 2 nL nS where
  x := ![x1, x2]
  y := ![y1, y2]
  sum_x := by simp [Fin.sum_univ_two, hx]
  sum_y := by simp [Fin.sum_univ_two, hy]

/-- Utility vector for 2 agents: `r_0 ≥ r_1 > 1`. -/
def ratios2 (r1 r2 : ℝ) : Fin 2 → ℝ := ![r1, r2]

/-- A 2-agent allocation is monotone if agent 0 gets at least as many large items
and at most as many small items as agent 1. -/
def IsMonotone2 {nL nS : ℕ} (A : Alloc 2 nL nS) : Prop :=
  A.x 1 ≤ A.x 0 ∧ A.y 0 ≤ A.y 1

/-- Check `noR1Cap` for `n = 2` with `r_1 ≥ r_2`: suffices that `x_2 = 0` or `y_1 < r_2`. -/
lemma noR1Cap_two {nL nS : ℕ} (r1 r2 : ℝ) (hr : r2 ≤ r1) (A : Alloc 2 nL nS)
    (h : A.x 1 = 0 ∨ (A.y 0 : ℝ) < r2) : noR1Cap (ratios2 r1 r2) A := by
  intro k i hlt
  fin_cases k <;> fin_cases i
  · exact absurd hlt (lt_irrefl _)
  · simpa [ratios2] using h
  · simp [ratios2] at hlt; linarith
  · exact absurd hlt (lt_irrefl _)

/-- Self-envy is impossible for `r i > 0`. -/
lemma not_efx_envies_self {n nL nS : ℕ} (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (A : Alloc n nL nS) (i : Fin n) : ¬ EFXEnvies r A i i := by
  rintro (⟨_, h⟩ | ⟨_, _, h⟩)
  · linarith
  · linarith [hr i]

/-- Helper: EFX check for a monotone 2-agent allocation `A = mkAlloc2 ...`. -/
lemma isEFX_mkAlloc2 {nL nS x1 x2 y1 y2 : ℕ} {r1 r2 : ℝ}
    (hr2 : 1 < r2) (hr : r2 ≤ r1)
    (hx : x1 + x2 = nL) (hy : y1 + y2 = nS)
    (hmono_x : x2 ≤ x1)
    (h12 : y2 = 0 ∨ r1 * (x2 : ℝ) + y2 - 1 ≤ r1 * (x1 : ℝ) + y1)
    (h21 : (y1 ≥ 1 ∧ r2 * (x1 : ℝ) + y1 - 1 ≤ r2 * (x2 : ℝ) + y2) ∨
           (y1 = 0 ∧ (x1 = 0 ∨ r2 * (x1 : ℝ) + y1 - r2 ≤ r2 * (x2 : ℝ) + y2))) :
    IsEFX (ratios2 r1 r2) (mkAlloc2 nL nS x1 x2 y1 y2 hx hy) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact not_efx_envies_self (ratios2 r1 r2) (fun k => by fin_cases k <;> simp [ratios2] <;> linarith) _ 0
  · simp only [EFXEnvies, bundleUtil, util, mkAlloc2, ratios2, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Fin.zero_eta, Fin.mk_one]
    rintro (⟨hy2, hlt⟩ | ⟨hy2, _, hlt⟩)
    · rcases h12 with hy0 | hle
      · omega
      · linarith
    · have hx : (x2 : ℝ) ≤ (x1 : ℝ) := by exact_mod_cast hmono_x
      have hy1_nn : (0 : ℝ) ≤ (y1 : ℝ) := Nat.cast_nonneg _
      have hr1_pos : (0 : ℝ) < r1 := by linarith
      simp only [hy2, Nat.cast_zero, add_zero] at hlt
      nlinarith
  · simp only [EFXEnvies, bundleUtil, util, mkAlloc2, ratios2, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Fin.zero_eta, Fin.mk_one]
    rintro (⟨hy1, hlt⟩ | ⟨hy1, hx1, hlt⟩)
    · rcases h21 with ⟨_, hle⟩ | ⟨h0, _⟩
      · linarith
      · omega
    · rcases h21 with ⟨hge, _⟩ | ⟨_, hx0 | hle⟩
      · omega
      · omega
      · linarith
  · exact not_efx_envies_self (ratios2 r1 r2) (fun k => by fin_cases k <;> simp [ratios2] <;> linarith) _ 1

/-- In `D(nL) = {d ∈ ℕ : d ≤ nL ∧ d ≡ nL (mod 2)}`, there exists a largest element `d`
such that `d * r1 + 1 < nS`, provided the smallest element `d0 = nL % 2` satisfies it. -/
lemma exists_max_d (nL nS : ℕ) (r1 : ℝ)
    (h0 : ((nL % 2 : ℕ) : ℝ) * r1 + 1 < (nS : ℝ)) :
    ∃ d : ℕ, d ≤ nL ∧ d % 2 = nL % 2 ∧
      (d : ℝ) * r1 + 1 < (nS : ℝ) ∧
      (d + 2 ≤ nL → (nS : ℝ) ≤ ((d + 2 : ℕ) : ℝ) * r1 + 1) := by
  let S : Finset ℕ := (Finset.range (nL + 1)).filter
    (fun d => d % 2 = nL % 2 ∧ (d : ℝ) * r1 + 1 < (nS : ℝ))
  have hne : S.Nonempty := by
    refine ⟨nL % 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_, h0⟩⟩
    · have : nL % 2 ≤ nL := Nat.mod_le nL 2; omega
    · exact Nat.mod_mod nL 2
  refine ⟨S.max' hne, ?_, ?_, ?_, ?_⟩
  · have hm := Finset.mem_filter.mp (Finset.max'_mem S hne)
    have := Finset.mem_range.mp hm.1
    omega
  · exact (Finset.mem_filter.mp (Finset.max'_mem S hne)).2.1
  · exact (Finset.mem_filter.mp (Finset.max'_mem S hne)).2.2
  · intro hd2
    by_contra hlt
    push_neg at hlt
    have hmem : S.max' hne + 2 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, hlt⟩
      have hmod := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2.1
      omega
    have hle := Finset.le_max' S (S.max' hne + 2) hmem
    omega

/-- Main theorem of Section 6.1: For `n = 2`, any `nL, nS : ℕ`, and any real ratios
`r1 ≥ r2 > 1`, there exists a monotone allocation that is both EFX and PO. -/
theorem exists_efx_po_ident_n2 (nL nS : ℕ) (r1 r2 : ℝ) (hr2 : 1 < r2) (hr : r2 ≤ r1) :
    ∃ A : Alloc 2 nL nS,
      IsMonotone2 A ∧ IsEFX (ratios2 r1 r2) A ∧ IsPO (ratios2 r1 r2) A := by
  have hr1 : 1 < r1 := lt_of_lt_of_le hr2 hr
  -- Case 1: nS > nL * r1 + 1
  by_cases hcase1 : (nL : ℝ) * r1 + 1 < (nS : ℝ)
  · let t : ℝ := ((nS : ℝ) - (nL : ℝ) * r1 - 1) / 2
    have ht_pos : 0 < t := by dsimp [t]; linarith
    let y1 : ℕ := ⌈t⌉₊
    have hy1_pos : 1 ≤ y1 := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have : t ≤ (y1 : ℝ) := Nat.le_ceil t
      simp [h0] at this
      linarith)
    have ht_le_y1 : t ≤ (y1 : ℝ) := Nat.le_ceil t
    have hy1_lt_t1 : (y1 : ℝ) < t + 1 := Nat.ceil_lt_add_one (le_of_lt ht_pos)
    have hy1_le_nS : y1 ≤ nS := by
      have hle : (y1 : ℝ) < (nS : ℝ) + 1 := by
        have : 0 ≤ (nL : ℝ) * r1 := by positivity
        dsimp [t] at hy1_lt_t1
        linarith
      -- Actually prove y1 ≤ nS directly via nS - 2*y1 > nL*r1 - 1 > -1
      have hdiff : -1 < (nS : ℝ) - 2 * (y1 : ℝ) := by
        have : 0 ≤ (nL : ℝ) * r1 := by positivity
        dsimp [t] at hy1_lt_t1
        linarith
      have : 2 * (y1 : ℝ) < (nS : ℝ) + 1 := by linarith
      have : (2 * y1 : ℕ) < nS + 1 := by exact_mod_cast this
      omega
    let y2 : ℕ := nS - y1
    have hy : y1 + y2 = nS := by omega
    have hdiff_lo : (nL : ℝ) * r1 - 1 < (y2 : ℝ) - (y1 : ℝ) := by
      have : (y1 : ℝ) + (y2 : ℝ) = (nS : ℝ) := by exact_mod_cast hy
      dsimp [t] at hy1_lt_t1
      linarith
    have hdiff_hi : (y2 : ℝ) - (y1 : ℝ) ≤ (nL : ℝ) * r1 + 1 := by
      have : (y1 : ℝ) + (y2 : ℝ) = (nS : ℝ) := by exact_mod_cast hy
      dsimp [t] at ht_le_y1
      linarith
    have hy_mono : y1 ≤ y2 := by
      have : -1 < (y2 : ℝ) - (y1 : ℝ) := by
        have : 0 ≤ (nL : ℝ) * r1 := by positivity
        linarith
      have : (y1 : ℝ) < (y2 : ℝ) + 1 := by linarith
      have : y1 < y2 + 1 := by exact_mod_cast this
      omega
    let A := mkAlloc2 nL nS nL 0 y1 y2 (by omega) hy
    refine ⟨A, ?_, ?_, ?_⟩
    · exact ⟨Nat.zero_le nL, hy_mono⟩
    · apply isEFX_mkAlloc2 hr2 hr (by omega) hy (Nat.zero_le nL)
      · right; simp; linarith
      · left; refine ⟨hy1_pos, ?_⟩
        have : (nL : ℝ) * (r1 - r2) ≥ 0 := by
          have : 0 ≤ (nL : ℝ) := Nat.cast_nonneg _
          nlinarith
        simp; linarith
    · exact noR1Cap_implies_PO _ _ (noR1Cap_two r1 r2 hr A (Or.inl rfl))
  -- Case 2: ∃ d ∈ D, (d - 1) * r2 ≤ nS ≤ d * r1 + 1
  push_neg at hcase1
  by_cases hcase2 : ∃ d : ℕ, d ≤ nL ∧ d % 2 = nL % 2 ∧
      ((d : ℝ) - 1) * r2 ≤ (nS : ℝ) ∧ (nS : ℝ) ≤ (d : ℝ) * r1 + 1
  · obtain ⟨d, hd_le, hd_mod, hd_lo, hd_hi⟩ := hcase2
    let x1 : ℕ := (nL + d) / 2
    let x2 : ℕ := (nL - d) / 2
    have hx : x1 + x2 = nL := by omega
    have hdiff_x : (x1 : ℝ) - (x2 : ℝ) = (d : ℝ) := by
      have : x1 - x2 = d := by omega
      have hle : x2 ≤ x1 := by omega
      have : (x1 : ℝ) = (x2 : ℝ) + (d : ℝ) := by
        exact_mod_cast (by omega : x1 = x2 + d)
      linarith
    have hx_mono : x2 ≤ x1 := by omega
    let A := mkAlloc2 nL nS x1 x2 0 nS hx (by omega)
    refine ⟨A, ?_, ?_, ?_⟩
    · exact ⟨hx_mono, Nat.zero_le nS⟩
    · apply isEFX_mkAlloc2 hr2 hr hx (by omega) hx_mono
      · right; simp; nlinarith
      · right; refine ⟨rfl, ?_⟩
        by_cases hx1 : x1 = 0
        · exact Or.inl hx1
        · right; simp; nlinarith
    · exact noR1Cap_implies_PO _ _ (noR1Cap_two r1 r2 hr A (Or.inr (by simp [A, mkAlloc2]; linarith)))
  -- Case 3: Neither Case 1 nor Case 2 holds.
  have hd0_lt : ((nL % 2 : ℕ) : ℝ) * r1 + 1 < (nS : ℝ) := by
    by_contra hle
    push_neg at hle
    apply hcase2
    refine ⟨nL % 2, Nat.mod_le nL 2, Nat.mod_mod nL 2, ?_, hle⟩
    have hd0_le1 : ((nL % 2 : ℕ) : ℝ) ≤ 1 := by
      have : nL % 2 ≤ 1 := by omega
      exact_mod_cast this
    have : (0 : ℝ) ≤ (nS : ℝ) := Nat.cast_nonneg _
    nlinarith
  obtain ⟨d, hd_le, hd_mod, hd_lt, hd_max⟩ := exists_max_d nL nS r1 hd0_lt
  have hd_lt_nL : d < nL := by
    by_contra hge
    have : d = nL := by omega
    subst this
    linarith
  have hd2_le_nL : d + 2 ≤ nL := by omega
  have hnS_le_d2 : (nS : ℝ) ≤ ((d + 2 : ℕ) : ℝ) * r1 + 1 := hd_max hd2_le_nL
  have hnS_lt_d1 : (nS : ℝ) < ((d : ℝ) + 1) * r2 := by
    by_contra hge
    push_neg at hge
    apply hcase2
    refine ⟨d + 2, hd2_le_nL, by omega, ?_, hnS_le_d2⟩
    push_cast
    linarith
  let x1 : ℕ := (nL + d) / 2
  let x2 : ℕ := (nL - d) / 2
  have hx : x1 + x2 = nL := by omega
  have hdiff_x : (x1 : ℝ) - (x2 : ℝ) = (d : ℝ) := by
    have : (x1 : ℝ) = (x2 : ℝ) + (d : ℝ) := by
      exact_mod_cast (by omega : x1 = x2 + d)
    linarith
  have hx_mono : x2 ≤ x1 := by omega
  by_cases hd0 : d = 0
  · -- Subcase 3a: d = 0, so 1 < nS < r2, hence y1 = nS / 2 < r2.
    subst hd0
    have hnS_gt1 : 1 < (nS : ℝ) := by simpa using hd_lt
    have hnS_lt_r2 : (nS : ℝ) < r2 := by simpa using hnS_lt_d1
    let y1 : ℕ := nS / 2
    let y2 : ℕ := nS - y1
    have hy : y1 + y2 = nS := by omega
    have hy_mono : y1 ≤ y2 := by omega
    have hy_diff : y2 ≤ y1 + 1 := by omega
    have hy1_lt_r2 : (y1 : ℝ) < r2 := by
      have : (y1 : ℝ) ≤ (nS : ℝ) := by exact_mod_cast (by omega : y1 ≤ nS)
      linarith
    have hx_eq : x1 = x2 := by omega
    let A := mkAlloc2 nL nS x1 x2 y1 y2 hx hy
    refine ⟨A, ?_, ?_, ?_⟩
    · exact ⟨hx_mono, hy_mono⟩
    · apply isEFX_mkAlloc2 hr2 hr hx hy hx_mono
      · right
        have hy2_le : (y2 : ℝ) ≤ (y1 : ℝ) + 1 := by exact_mod_cast hy_diff
        have hxe : (x1 : ℝ) = (x2 : ℝ) := by exact_mod_cast hx_eq
        rw [hxe]; linarith
      · left
        have hy1_pos : 1 ≤ y1 := by
          have : 1 < nS := by exact_mod_cast hnS_gt1
          omega
        refine ⟨hy1_pos, ?_⟩
        have hy1_le : (y1 : ℝ) ≤ (y2 : ℝ) := by exact_mod_cast hy_mono
        have hxe : (x1 : ℝ) = (x2 : ℝ) := by exact_mod_cast hx_eq
        rw [hxe]; linarith
    · exact noR1Cap_implies_PO _ _ (noR1Cap_two r1 r2 hr A (Or.inr hy1_lt_r2))
  · -- Subcase 3b: d ≥ 1.
    have hd_pos : 1 ≤ d := by omega
    let t : ℝ := ((nS : ℝ) - (d : ℝ) * r1 - 1) / 2
    have ht_pos : 0 < t := by dsimp [t]; linarith
    let y1 : ℕ := ⌈t⌉₊
    have hy1_pos : 1 ≤ y1 := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have : t ≤ (y1 : ℝ) := Nat.le_ceil t
      simp [h0] at this
      linarith)
    have ht_le_y1 : t ≤ (y1 : ℝ) := Nat.le_ceil t
    have hy1_lt_t1 : (y1 : ℝ) < t + 1 := Nat.ceil_lt_add_one (le_of_lt ht_pos)
    have hy1_le_nS : y1 ≤ nS := by
      have hdiff : -1 < (nS : ℝ) - 2 * (y1 : ℝ) := by
        have : 0 ≤ (d : ℝ) * r1 := by positivity
        dsimp [t] at hy1_lt_t1
        linarith
      have : (2 * y1 : ℕ) < nS + 1 := by exact_mod_cast (by linarith : 2 * (y1 : ℝ) < (nS : ℝ) + 1)
      omega
    let y2 : ℕ := nS - y1
    have hy : y1 + y2 = nS := by omega
    have hdiff_lo : (d : ℝ) * r1 - 1 < (y2 : ℝ) - (y1 : ℝ) := by
      have : (y1 : ℝ) + (y2 : ℝ) = (nS : ℝ) := by exact_mod_cast hy
      dsimp [t] at hy1_lt_t1
      linarith
    have hdiff_hi : (y2 : ℝ) - (y1 : ℝ) ≤ (d : ℝ) * r1 + 1 := by
      have : (y1 : ℝ) + (y2 : ℝ) = (nS : ℝ) := by exact_mod_cast hy
      dsimp [t] at ht_le_y1
      linarith
    have hy_mono : y1 ≤ y2 := by
      have : 0 < (d : ℝ) * r1 - 1 := by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
        nlinarith
      have : (y1 : ℝ) < (y2 : ℝ) := by linarith
      have : y1 < y2 := by exact_mod_cast this
      omega
    -- PO bound: y1 < r2 directly from nS < (d+1) * r2 and r2 ≤ r1
    have hy1_lt_r2 : (y1 : ℝ) < r2 := by
      have hd_r_diff : 0 ≤ (d : ℝ) * (r1 - r2) := by
        have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
        nlinarith
      have ht_lt : t < (r2 - 1) / 2 := by
        dsimp [t]
        linarith
      have hy1_lt : (y1 : ℝ) < (r2 + 1) / 2 := by linarith
      -- Since 1 < r2, (r2 + 1) / 2 < r2!
      linarith
    let A := mkAlloc2 nL nS x1 x2 y1 y2 hx hy
    refine ⟨A, ?_, ?_, ?_⟩
    · exact ⟨hx_mono, hy_mono⟩
    · apply isEFX_mkAlloc2 hr2 hr hx hy hx_mono
      · right; simp; nlinarith
      · left; refine ⟨hy1_pos, ?_⟩
        have : 0 ≤ (d : ℝ) * (r1 - r2) := by
          have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
          nlinarith
        simp; nlinarith
    · exact noR1Cap_implies_PO _ _ (noR1Cap_two r1 r2 hr A (Or.inr hy1_lt_r2))

/-! ## 3. Integer-Ratio Model & Universal Lemmas A, B, C (Section 7.1) -/

/-- Natural-number utility for integer ratios `r : Fin n → ℕ`. -/
def utilN {n : ℕ} (r : Fin n → ℕ) (i : Fin n) (x y : ℕ) : ℕ :=
  r i * x + y

/-- Real-valued ratios cast from integer ratios. -/
def toRealR {n : ℕ} (r : Fin n → ℕ) : Fin n → ℝ := fun i => (r i : ℝ)

/-- Normalized utility `v_a = u_a / r_a = x_a + y_a / r_a` in `ℚ`. -/
def normUtil {n nL nS : ℕ} (r : Fin n → ℕ) (A : Alloc n nL nS) (a : Fin n) : ℚ :=
  (A.x a : ℚ) + (A.y a : ℚ) / (r a : ℚ)

/-- Agent `i`'s utility vector `u_a` in `ℕ`. -/
def ownUtil {n nL nS : ℕ} (r : Fin n → ℕ) (A : Alloc n nL nS) (a : Fin n) : ℕ :=
  utilN r a (A.x a) (A.y a)

/-- Weighted small-item potential `∑_a r_a * y_a`. -/
def smallPot {n nL nS : ℕ} (r : Fin n → ℕ) (A : Alloc n nL nS) : ℕ :=
  ∑ a, r a * A.y a

/-- Sorted (non-decreasing) vector of a function `Fin n → α` as a `List α`. -/
def sortedVec {n : ℕ} {α : Type*} [LinearOrder α] (f : Fin n → α) : List α :=
  (List.ofFn f).mergeSort (· ≤ ·)

/-- Leximin strict order on `Fin n → α`: compares sorted non-decreasing lists
lexicographically. -/
def LeximinLt {n : ℕ} {α : Type*} [LinearOrder α] (f g : Fin n → α) : Prop :=
  List.Lex (· < ·) (sortedVec f) (sortedVec g)

/-- Helper: If `f` and `g` agree outside `{i, j}` (`i ≠ j`), `min (f i) (f j) < min (g i) (g j)`,
and `f i ≤ f j`, `g i ≤ g j`... More generally, a strict pair improvement
`min (f i) (f j) < min (g i) (g j)` and `max (f i) (f j) ≤ max (g i) (g j)`
gives `LeximinLt f g`! We state this cleanly for `n = 2` directly and also prove the
general `n` pairwise-strict leximin helper. -/
lemma leximinLt_of_sorted_pair_two {α : Type*} [LinearOrder α] (f g : Fin 2 → α)
    (hmin : min (f 0) (f 1) < min (g 0) (g 1)) :
    LeximinLt f g := by
  have hsorted : ∀ h : Fin 2 → α, sortedVec h = [min (h 0) (h 1), max (h 0) (h 1)] := by
    intro h
    simp only [sortedVec, List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.succ_zero_eq_one]
    by_cases hle : h 0 ≤ h 1
    · simp [List.mergeSort, hle, min_eq_left hle, max_eq_right hle]
    · push_neg at hle
      have hge : h 1 ≤ h 0 := le_of_lt hle
      simp [List.mergeSort, not_le_of_gt hle, min_eq_right hge, max_eq_left hge]
  simp only [LeximinLt, hsorted f, hsorted g]
  exact List.Lex.rel hmin

/-- General-`n` rule predicates (Section 6.2 & 7.1). -/
def CanR1 {n nL nS : ℕ} (r : Fin n → ℕ) (A : Alloc n nL nS) (k i : Fin n) : Prop :=
  r i < r k ∧ 1 ≤ A.x i ∧ r i ≤ A.y k

def CanR2 {n nL nS : ℕ} (r : Fin n → ℕ) (A : Alloc n nL nS) (i j : Fin n) : Prop :=
  EFXEnvies (toRealR r) A i j ∧ A.x i < A.x j ∧ A.y j = 0

def CanR3 {n nL nS : ℕ} (r : Fin n → ℕ) (A : Alloc n nL nS) (i j : Fin n) : Prop :=
  EFXEnvies (toRealR r) A i j ∧ 1 ≤ A.y j

/-- Rule R1 move: transfer 1 large item `i → k` and `r i` small items `k → i`. -/
def applyR1 {n nL nS : ℕ} (r : Fin n → ℕ) (A : Alloc n nL nS) (k i : Fin n)
    (h : CanR1 r A k i) : Alloc n nL nS :=
  have hne : k ≠ i := fun heq => by subst heq; exact Nat.lt_irrefl _ h.1
  { x := fun a => if a = k then A.x k + 1 else if a = i then A.x i - 1 else A.x a
    y := fun a => if a = k then A.y k - r i else if a = i then A.y i + r i else A.y a
    sum_x := by
      have hx_i : 1 ≤ A.x i := h.2.1
      have : ∑ a, (if a = k then A.x k + 1 else if a = i then A.x i - 1 else A.x a) = ∑ a, A.x a := by
        have h1 : ∀ a, a ≠ k → a ≠ i →
            (if a = k then A.x k + 1 else if a = i then A.x i - 1 else A.x a) = A.x a := by
          intro a hk hi; simp [hk, hi]
        let s := ({k, i} : Finset (Fin n))
        rw [← Finset.sum_sdiff (Finset.subset_univ s), ← Finset.sum_sdiff (Finset.subset_univ s)]
        congr 1
        · apply Finset.sum_congr rfl
          intro a ha
          have ha' := (Finset.mem_sdiff.mp ha).2
          simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at ha'
          exact h1 a ha'.1 ha'.2
        · simp [s, Finset.sum_pair hne, hne.symm]; omega
      rw [this, A.sum_x]
    sum_y := by
      have hy_k : r i ≤ A.y k := h.2.2
      have : ∑ a, (if a = k then A.y k - r i else if a = i then A.y i + r i else A.y a) = ∑ a, A.y a := by
        let s := ({k, i} : Finset (Fin n))
        rw [← Finset.sum_sdiff (Finset.subset_univ s), ← Finset.sum_sdiff (Finset.subset_univ s)]
        congr 1
        · apply Finset.sum_congr rfl
          intro a ha
          have ha' := (Finset.mem_sdiff.mp ha).2
          simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at ha'
          simp [ha'.1, ha'.2]
        · simp [s, Finset.sum_pair hne, hne.symm]; omega
      rw [this, A.sum_y] }

/-- Rule R2 move: transfer 1 large item `j → i`. -/
def applyR2 {n nL nS : ℕ} (r : Fin n → ℕ) (A : Alloc n nL nS) (i j : Fin n)
    (h : CanR2 r A i j) : Alloc n nL nS :=
  have hne : i ≠ j := fun heq => by subst heq; exact Nat.lt_irrefl _ h.2.1
  { x := fun a => if a = i then A.x i + 1 else if a = j then A.x j - 1 else A.x a
    y := A.y
    sum_x := by
      have hx_j : 1 ≤ A.x j := Nat.one_le_of_lt h.2.1
      have : ∑ a, (if a = i then A.x i + 1 else if a = j then A.x j - 1 else A.x a) = ∑ a, A.x a := by
        let s := ({i, j} : Finset (Fin n))
        rw [← Finset.sum_sdiff (Finset.subset_univ s), ← Finset.sum_sdiff (Finset.subset_univ s)]
        congr 1
        · apply Finset.sum_congr rfl
          intro a ha
          have ha' := (Finset.mem_sdiff.mp ha).2
          simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at ha'
          simp [ha'.1, ha'.2]
        · simp [s, Finset.sum_pair hne, hne.symm]; omega
      rw [this, A.sum_x]
    sum_y := A.sum_y }

/-- Rule R3 move: transfer 1 small item `j → i`. -/
def applyR3 {n nL nS : ℕ} (r : Fin n → ℕ) (A : Alloc n nL nS) (i j : Fin n)
    (h : CanR3 r A i j) (hne : i ≠ j) : Alloc n nL nS :=
  { x := A.x
    y := fun a => if a = i then A.y i + 1 else if a = j then A.y j - 1 else A.y a
    sum_x := A.sum_x
    sum_y := by
      have hy_j : 1 ≤ A.y j := h.2
      have : ∑ a, (if a = i then A.y i + 1 else if a = j then A.y j - 1 else A.y a) = ∑ a, A.y a := by
        let s := ({i, j} : Finset (Fin n))
        rw [← Finset.sum_sdiff (Finset.subset_univ s), ← Finset.sum_sdiff (Finset.subset_univ s)]
        congr 1
        · apply Finset.sum_congr rfl
          intro a ha
          have ha' := (Finset.mem_sdiff.mp ha).2
          simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at ha'
          simp [ha'.1, ha'.2]
        · simp [s, Finset.sum_pair hne, hne.symm]; omega
      rw [this, A.sum_y] }

/-- **Lemma A** (all `n ≥ 2`): If no R1, R2, or R3 move applies, then `A` is both PO and EFX. -/
theorem lemma_A {n nL nS : ℕ} (r : Fin n → ℕ) (hr : ∀ i, 1 ≤ r i) (A : Alloc n nL nS)
    (hnoR1 : ∀ k i, ¬ CanR1 r A k i)
    (hnoR2 : ∀ i j, ¬ CanR2 r A i j)
    (hnoR3 : ∀ i j, ¬ CanR3 r A i j) :
    IsPO (toRealR r) A ∧ IsEFX (toRealR r) A := by
  constructor
  · apply noR1Cap_implies_PO
    intro k i hlt
    have hrlt : r i < r k := by dsimp [toRealR] at hlt; exact_mod_cast hlt
    by_contra h
    push_neg at h
    have hxi : 1 ≤ A.x i := Nat.one_le_iff_ne_zero.mpr h.1
    have hyk : r i ≤ A.y k := by
      have : (r i : ℝ) ≤ (A.y k : ℝ) := h.2
      exact_mod_cast this
    exact hnoR1 k i ⟨hrlt, hxi, hyk⟩
  · intro i j henv
    rcases henv with ⟨hyj, hlt⟩ | ⟨hyj, hxj, hlt⟩
    · exact hnoR3 i j ⟨Or.inl ⟨hyj, hlt⟩, hyj⟩
    · by_cases hx : A.x i < A.x j
      · exact hnoR2 i j ⟨Or.inr ⟨hyj, hxj, hlt⟩, hx, hyj⟩
      · push_neg at hx
        simp only [bundleUtil, util, toRealR, hyj, Nat.cast_zero, add_zero] at hlt
        have hxi_ge : (A.x j : ℝ) ≤ (A.x i : ℝ) := by exact_mod_cast hx
        have hri_pos : (0 : ℝ) < (r i : ℝ) := by exact_mod_cast hr i
        have hyi_nn : (0 : ℝ) ≤ (A.y i : ℝ) := Nat.cast_nonneg _
        nlinarith

/-- Integer-version of `EFXEnvies` for `y j ≥ 1`. -/
lemma efx_small_nat {n nL nS : ℕ} (r : Fin n → ℕ) (A : Alloc n nL nS) {i j : Fin n}
    (h : EFXEnvies (toRealR r) A i j) (hyj : 1 ≤ A.y j) :
    ownUtil r A i + 2 ≤ r i * A.x j + A.y j := by
  rcases h with ⟨_, hlt⟩ | ⟨hy0, _, _⟩
  · simp only [bundleUtil, util, toRealR] at hlt
    have hlt_n : (r i * A.x i + A.y i : ℕ) + 1 < r i * A.x j + A.y j := by
      have : ((r i * A.x i + A.y i : ℕ) : ℝ) + 1 < ((r i * A.x j + A.y j : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    simp only [ownUtil, utilN]; omega
  · omega

/-- Integer-version of `EFXEnvies` for `y j = 0, x j ≥ 1`. -/
lemma efx_large_nat {n nL nS : ℕ} (r : Fin n → ℕ) (A : Alloc n nL nS) {i j : Fin n}
    (h : EFXEnvies (toRealR r) A i j) (hyj : A.y j = 0) :
    ownUtil r A i + r i + 1 ≤ r i * A.x j := by
  rcases h with ⟨hy1, _⟩ | ⟨_, hxj, hlt⟩
  · omega
  · simp only [bundleUtil, util, toRealR, hyj, Nat.cast_zero, add_zero] at hlt
    have hlt_n : (r i * A.x i + A.y i : ℕ) + r i < r i * A.x j := by
      have : ((r i * A.x i + A.y i : ℕ) : ℝ) + (r i : ℝ) < ((r i * A.x j : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    simp only [ownUtil, utilN]; omega

/-- **Lemma B (pointwise inequalities, all `n ≥ 2`)**:
1. On R1(`k, i`): `v_k` strictly increases, `v_i` is unchanged, all others unchanged.
2. On R2(`i, j`): `v_i < min(v'_i, v'_j)` and `max(v'_i, v'_j) < v_j`, all others unchanged.
3. On R3(`i, j`) with `r_i ≥ r_j`: `v_i < min(v'_i, v'_j)` and `max(v'_i, v'_j) < v_j`, all others unchanged. -/
theorem lemma_B1_R1 {n nL nS : ℕ} (r : Fin n → ℕ) (hr : ∀ a, 1 ≤ r a)
    (A : Alloc n nL nS) (k i : Fin n) (h : CanR1 r A k i) :
    let B := applyR1 r A k i h
    normUtil r A k < normUtil r B k ∧
    normUtil r B i = normUtil r A i ∧
    (∀ a, a ≠ k → a ≠ i → normUtil r B a = normUtil r A a) := by
  have hne : k ≠ i := fun heq => by subst heq; exact Nat.lt_irrefl _ h.1
  have hrk : (0 : ℚ) < (r k : ℚ) := by exact_mod_cast hr k
  have hri : (0 : ℚ) < (r i : ℚ) := by exact_mod_cast hr i
  have hri_lt_rk : (r i : ℚ) < (r k : ℚ) := by exact_mod_cast h.1
  have hxi : 1 ≤ A.x i := h.2.1
  have hyk : r i ≤ A.y k := h.2.2
  refine ⟨?_, ?_, ?_⟩
  · simp only [normUtil, applyR1, ↓reduceIte]
    have hcast_y : ((A.y k - r i : ℕ) : ℚ) = (A.y k : ℚ) - (r i : ℚ) := by
      exact_mod_cast Nat.cast_sub (R := ℚ) hyk
    rw [hcast_y]
    push_cast
    have : (r i : ℚ) / (r k : ℚ) < 1 := (div_lt_one hrk).mpr hri_lt_rk
    ring_nf at this ⊢
    linarith
  · simp only [normUtil, applyR1, hne.symm, ↓reduceIte]
    have hcast_x : ((A.x i - 1 : ℕ) : ℚ) = (A.x i : ℚ) - 1 := by
      exact_mod_cast Nat.cast_sub (R := ℚ) hxi
    rw [hcast_x]
    push_cast
    field_simp
    ring
  · intro a hak hai
    simp [normUtil, applyR1, hak, hai]

theorem lemma_B2_R2 {n nL nS : ℕ} (r : Fin n → ℕ) (hr : ∀ a, 1 ≤ r a)
    (A : Alloc n nL nS) (i j : Fin n) (h : CanR2 r A i j) :
    let B := applyR2 r A i j h
    normUtil r A i < normUtil r B i ∧
    normUtil r A i < normUtil r B j ∧
    normUtil r B i < normUtil r A j ∧
    normUtil r B j < normUtil r A j ∧
    (∀ a, a ≠ i → a ≠ j → normUtil r B a = normUtil r A a) := by
  have hne : i ≠ j := fun heq => by subst heq; exact Nat.lt_irrefl _ h.2.1
  have hri : (0 : ℚ) < (r i : ℚ) := by exact_mod_cast hr i
  have hxj : 1 ≤ A.x j := Nat.one_le_of_lt h.2.1
  have hefx := efx_large_nat r A h.1 h.2.2
  simp only [ownUtil, utilN] at hefx
  have hefx_q : (A.x i : ℚ) + (A.y i : ℚ) / (r i : ℚ) + 1 < (A.x j : ℚ) := by
    have h1 : ((r i * A.x i + A.y i + r i : ℕ) : ℚ) < ((r i * A.x j : ℕ) : ℚ) := by
      exact_mod_cast (by omega : r i * A.x i + A.y i + r i < r i * A.x j)
    push_cast at h1
    have hdiv : ((r i : ℚ) * (A.x i : ℚ) + (A.y i : ℚ) + (r i : ℚ)) / (r i : ℚ) < (A.x j : ℚ) :=
      (div_lt_iff₀ hri).mpr (by linarith)
    have h2 : ((r i : ℚ) * (A.x i : ℚ) + (A.y i : ℚ) + (r i : ℚ)) / (r i : ℚ) =
        (A.x i : ℚ) + (A.y i : ℚ) / (r i : ℚ) + 1 := by field_simp
    linarith
  have hvj : normUtil r A j = (A.x j : ℚ) := by simp [normUtil, h.2.2]
  have hBvj : normUtil r (applyR2 r A i j h) j = (A.x j : ℚ) - 1 := by
    simp only [normUtil, applyR2, hne.symm, ↓reduceIte, h.2.2, Nat.cast_zero, zero_div, add_zero]
    exact_mod_cast Nat.cast_sub (R := ℚ) hxj
  have hBvi : normUtil r (applyR2 r A i j h) i = normUtil r A i + 1 := by
    simp [normUtil, applyR2]; ring
  refine ⟨by linarith, by rw [hBvj]; simp only [normUtil] at hefx_q ⊢; linarith,
          by rw [hBvi, hvj]; simp only [normUtil] at hefx_q ⊢; linarith,
          by rw [hBvj, hvj]; linarith,
          fun a hai haj => by simp [normUtil, applyR2, hai, haj]⟩

theorem lemma_B3_R3 {n nL nS : ℕ} (r : Fin n → ℕ) (hr : ∀ a, 1 ≤ r a)
    (A : Alloc n nL nS) (i j : Fin n) (h : CanR3 r A i j) (hrij : r j ≤ r i) :
    let hne : i ≠ j := fun heq => by
      subst heq
      exact not_efx_envies_self (toRealR r) (fun a => by dsimp [toRealR]; exact_mod_cast hr a) A i h.1
    let B := applyR3 r A i j h hne
    normUtil r A i < normUtil r B i ∧
    normUtil r A i < normUtil r B j ∧
    normUtil r B i < normUtil r A j ∧
    normUtil r B j < normUtil r A j ∧
    (∀ a, a ≠ i → a ≠ j → normUtil r B a = normUtil r A a) := by
  intro hne B
  have hri : (0 : ℚ) < (r i : ℚ) := by exact_mod_cast hr i
  have hrj : (0 : ℚ) < (r j : ℚ) := by exact_mod_cast hr j
  have hrij_q : (r j : ℚ) ≤ (r i : ℚ) := by exact_mod_cast hrij
  have hyj : 1 ≤ A.y j := h.2
  have hefx := efx_small_nat r A h.1 hyj
  simp only [ownUtil, utilN] at hefx
  have hmid1 : (A.x i : ℚ) + ((A.y i : ℚ) + 1) / (r i : ℚ) ≤
      (A.x j : ℚ) + ((A.y j : ℚ) - 1) / (r i : ℚ) := by
    have h1 : ((r i * A.x i + A.y i + 1 : ℕ) : ℚ) ≤ ((r i * A.x j + (A.y j - 1) : ℕ) : ℚ) := by
      exact_mod_cast (by omega : r i * A.x i + A.y i + 1 ≤ r i * A.x j + (A.y j - 1))
    push_cast at h1
    have hsub : ((A.y j - 1 : ℕ) : ℚ) = (A.y j : ℚ) - 1 := by exact_mod_cast Nat.cast_sub (R := ℚ) hyj
    rw [hsub] at h1
    have hdiv : ((r i : ℚ) * (A.x i : ℚ) + (A.y i : ℚ) + 1) / (r i : ℚ) ≤
        ((r i : ℚ) * (A.x j : ℚ) + ((A.y j : ℚ) - 1)) / (r i : ℚ) :=
      div_le_div_of_nonneg_right h1 (le_of_lt hri)
    have hl : ((r i : ℚ) * (A.x i : ℚ) + (A.y i : ℚ) + 1) / (r i : ℚ) =
        (A.x i : ℚ) + ((A.y i : ℚ) + 1) / (r i : ℚ) := by field_simp; ring
    have hr' : ((r i : ℚ) * (A.x j : ℚ) + ((A.y j : ℚ) - 1)) / (r i : ℚ) =
        (A.x j : ℚ) + ((A.y j : ℚ) - 1) / (r i : ℚ) := by field_simp
    linarith
  have hmid2 : ((A.y j : ℚ) - 1) / (r i : ℚ) ≤ ((A.y j : ℚ) - 1) / (r j : ℚ) := by
    have hnn : (0 : ℚ) ≤ (A.y j : ℚ) - 1 := by
      have : (1 : ℚ) ≤ (A.y j : ℚ) := by exact_mod_cast hyj
      linarith
    exact div_le_div_of_nonneg_left hnn hrj hrij_q
  have hBvi : normUtil r B i = (A.x i : ℚ) + ((A.y i : ℚ) + 1) / (r i : ℚ) := by
    simp [normUtil, B, applyR3]
  have hBvj : normUtil r B j = (A.x j : ℚ) + ((A.y j : ℚ) - 1) / (r j : ℚ) := by
    simp only [normUtil, B, applyR3, hne.symm, ↓reduceIte]
    have hsub : ((A.y j - 1 : ℕ) : ℚ) = (A.y j : ℚ) - 1 := by exact_mod_cast Nat.cast_sub (R := ℚ) hyj
    rw [hsub]
  have hinc_i : normUtil r A i < normUtil r B i := by
    rw [hBvi]; simp only [normUtil]
    have : (A.y i : ℚ) / (r i : ℚ) < ((A.y i : ℚ) + 1) / (r i : ℚ) :=
      div_lt_div_of_pos_right (by linarith) hri
    linarith
  have hdec_j : normUtil r B j < normUtil r A j := by
    rw [hBvj]; simp only [normUtil]
    have : ((A.y j : ℚ) - 1) / (r j : ℚ) < (A.y j : ℚ) / (r j : ℚ) :=
      div_lt_div_of_pos_right (by linarith) hrj
    linarith
  refine ⟨hinc_i, by rw [hBvj]; simp only [normUtil] at hinc_i hBvi ⊢; linarith,
          by rw [hBvi]; simp only [normUtil] at hdec_j hBvj ⊢; linarith,
          hdec_j,
          fun a hai haj => by simp [normUtil, B, applyR3, hai, haj]⟩

/-- **Lemma C** (all `n ≥ 2`): Structure of `R3(i, j)` with `r_i < r_j` when no R1 applies.
1. `x_i ≤ x_j`.
2. `u_i < u'_i ≤ u'_j < u_j` (so `leximin(u)` strictly increases).
3. `smallPot` strictly decreases by `r_j - r_i`.
4. After the move, agent `j` does not EFX-envy agent `i`. -/
theorem lemma_C {n nL nS : ℕ} (r : Fin n → ℕ) (hr : ∀ a, 1 ≤ r a)
    (A : Alloc n nL nS) (i j : Fin n)
    (hnoR1 : ∀ k a, ¬ CanR1 r A k a)
    (h : CanR3 r A i j) (hrij : r i < r j) :
    let hne : i ≠ j := fun heq => by subst heq; exact Nat.lt_irrefl _ hrij
    let B := applyR3 r A i j h hne
    A.x i ≤ A.x j ∧
    (ownUtil r A i < ownUtil r B i ∧ ownUtil r B i ≤ ownUtil r B j ∧ ownUtil r B j < ownUtil r A j) ∧
    smallPot r B + (r j - r i) = smallPot r A ∧
    ¬ EFXEnvies (toRealR r) B j i := by
  intro hne B
  have hyj : 1 ≤ A.y j := h.2
  have hefx := efx_small_nat r A h.1 hyj
  simp only [ownUtil, utilN] at hefx
  -- (1) x_i ≤ x_j
  have hxi_le : A.x i ≤ A.x j := by
    by_contra hgt
    push_neg at hgt
    have hxi_pos : 1 ≤ A.x i := by omega
    have hyj_lt : A.y j < r i := by
      by_contra hge
      push_neg at hge
      exact hnoR1 j i ⟨hrij, hxi_pos, hge⟩
    have : r i * (A.x j + 1) ≤ r i * A.x i := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  -- (2) ownUtil strict pair improvement
  have huB_i : ownUtil r B i = ownUtil r A i + 1 := by simp [ownUtil, utilN, B, applyR3]; omega
  have huB_j : ownUtil r B j = ownUtil r A j - 1 := by
    simp only [ownUtil, utilN, B, applyR3, hne.symm, ↓reduceIte]
    have : 1 ≤ r j * A.x j + A.y j := by omega
    omega
  have hu_le_j : ownUtil r A i + 2 ≤ ownUtil r A j := by
    have : r i * A.x j ≤ r j * A.x j := Nat.mul_le_mul_right _ (le_of_lt hrij)
    simp only [ownUtil, utilN]; omega
  have h2 : ownUtil r A i < ownUtil r B i ∧ ownUtil r B i ≤ ownUtil r B j ∧ ownUtil r B j < ownUtil r A j := by
    omega
  -- (3) smallPot decreases by r j - r i
  have h3 : smallPot r B + (r j - r i) = smallPot r A := by
    let s := ({i, j} : Finset (Fin n))
    simp only [smallPot]
    have hsplitB := (Finset.sum_sdiff (s₁ := s) (s₂ := Finset.univ) (f := fun a => r a * B.y a) (Finset.subset_univ s)).symm
    have hsplitA := (Finset.sum_sdiff (s₁ := s) (s₂ := Finset.univ) (f := fun a => r a * A.y a) (Finset.subset_univ s)).symm
    rw [hsplitB, hsplitA]
    have hsdiff : ∑ a ∈ Finset.univ \ s, r a * B.y a = ∑ a ∈ Finset.univ \ s, r a * A.y a := by
      apply Finset.sum_congr rfl
      intro a ha
      have ha' := (Finset.mem_sdiff.mp ha).2
      simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at ha'
      simp [B, applyR3, ha'.1, ha'.2]
    rw [hsdiff]
    have hpairB : ∑ a ∈ s, r a * B.y a = r i * (A.y i + 1) + r j * (A.y j - 1) := by
      simp [s, Finset.sum_pair hne, B, applyR3, hne.symm]
    have hpairA : ∑ a ∈ s, r a * A.y a = r i * A.y i + r j * A.y j := by
      simp [s, Finset.sum_pair hne]
    rw [hpairB, hpairA]
    have hmul : r j * (A.y j - 1) + r j = r j * A.y j := by
      have : (A.y j - 1) + 1 = A.y j := by omega
      calc r j * (A.y j - 1) + r j = r j * ((A.y j - 1) + 1) := by ring
        _ = r j * A.y j := by rw [this]
    have hmul_i : r i * (A.y i + 1) = r i * A.y i + r i := by ring
    omega
  -- (4) j does not EFX-envy i in B
  have h4 : ¬ EFXEnvies (toRealR r) B j i := by
    intro henv
    have hByi : 1 ≤ B.y i := by simp [B, applyR3]
    have hefx_ji := efx_small_nat r B henv hByi
    simp only [ownUtil, utilN, B, applyR3, hne.symm, ↓reduceIte] at hefx_ji
    have hsub_y : ((A.y j - 1 : ℕ) : ℝ) = (A.y j : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (R := ℝ) hyj
    have h1 : (r j : ℝ) * (A.x j : ℝ) + ((A.y j : ℝ) - 1) + 2 ≤ (r j : ℝ) * (A.x i : ℝ) + ((A.y i : ℝ) + 1) := by
      have : ((r j * A.x j + (A.y j - 1) + 2 : ℕ) : ℝ) ≤ ((r j * A.x i + (A.y i + 1) : ℕ) : ℝ) := by
        exact_mod_cast hefx_ji
      push_cast at this; linarith
    have h2' : (r i : ℝ) * (A.x i : ℝ) + (A.y i : ℝ) + 2 ≤ (r i : ℝ) * (A.x j : ℝ) + (A.y j : ℝ) := by
      exact_mod_cast hefx
    have hdiff_x : (0 : ℝ) ≤ (A.x j : ℝ) - (A.x i : ℝ) := by
      have : (A.x i : ℝ) ≤ (A.x j : ℝ) := by exact_mod_cast hxi_le
      linarith
    have hdiff_r : (0 : ℝ) < (r j : ℝ) - (r i : ℝ) := by
      have : (r i : ℝ) < (r j : ℝ) := by exact_mod_cast hrij
      linarith
    nlinarith
  exact ⟨hxi_le, h2, h3, h4⟩

/-! ## 4. Complete `n = 2` Termination of Priority Repair `R1 > R2 > R3(≥) > R3(<)` (Section 7.2) -/

/-- One priority step for `n = 2` with `r 0 ≥ r 1 ≥ 2`.
We encode the priority order `R1 > R2 > R3(0,1) > R3(1,0)` directly as a relation `PrioStep2`. -/
inductive PrioStep2 {nL nS : ℕ} (r : Fin 2 → ℕ) : Alloc 2 nL nS → Alloc 2 nL nS → Prop
  | r1 (A : Alloc 2 nL nS) (k i : Fin 2) (h : CanR1 r A k i) :
      PrioStep2 r A (applyR1 r A k i h)
  | r2 (A : Alloc 2 nL nS) (i j : Fin 2)
      (hnoR1 : ∀ k a, ¬ CanR1 r A k a)
      (h : CanR2 r A i j) :
      PrioStep2 r A (applyR2 r A i j h)
  | r3_ge (A : Alloc 2 nL nS) (hnoR1 : ∀ k a, ¬ CanR1 r A k a)
      (hnoR2 : ∀ i j, ¬ CanR2 r A i j)
      (h : CanR3 r A 0 1) :
      PrioStep2 r A (applyR3 r A 0 1 h (by decide))
  | r3_lt (A : Alloc 2 nL nS) (hr_lt : r 1 < r 0)
      (hnoR1 : ∀ k a, ¬ CanR1 r A k a)
      (hnoR2 : ∀ i j, ¬ CanR2 r A i j)
      (hnoR3_ge : ¬ CanR3 r A 0 1)
      (h : CanR3 r A 1 0) :
      PrioStep2 r A (applyR3 r A 1 0 h (by decide))

/-- Key macro-step lemma for `n = 2`: after an `R3(1, 0)` move (with `r 1 < r 0` and no
higher-priority rule enabled), the ONLY higher-priority rule that can become enabled
is `R2(1, 0)`, and in that case the compound step `R3(1, 0) + R2(1, 0)` strictly increases
`leximin(v)`! -/
lemma compound_macro_strict_leximin_n2 {nL nS : ℕ} (r : Fin 2 → ℕ) (hr : ∀ a, 1 ≤ r a)
    (hr_lt : r 1 < r 0) (A : Alloc 2 nL nS)
    (hnoR1 : ∀ k a, ¬ CanR1 r A k a)
    (hnoR2 : ∀ i j, ¬ CanR2 r A i j)
    (hnoR3_ge : ¬ CanR3 r A 0 1)
    (h3 : CanR3 r A 1 0) :
    let B := applyR3 r A 1 0 h3 (by decide)
    (∀ k a, ¬ CanR1 r B k a) ∧
    (¬ CanR3 r B 0 1) ∧
    (¬ CanR2 r B 0 1) ∧
    (∀ h2 : CanR2 r B 1 0, LeximinLt (normUtil r A) (normUtil r (applyR2 r B 1 0 h2))) := by
  intro B
  have hC := lemma_C r hr A 1 0 hnoR1 h3 hr_lt
  have hnoR1_B : ∀ k a, ¬ CanR1 r B k a := by
    intro k a h1
    fin_cases k <;> fin_cases a
    · exact Nat.lt_irrefl _ h1.1
    · have h1' : CanR1 r A 0 1 := ⟨h1.1, by simpa [B, applyR3] using h1.2.1,
        by have hy0B : B.y 0 = A.y 0 - 1 := by simp [B, applyR3]
           have hyk : r 1 ≤ B.y 0 := h1.2.2
           omega⟩
      exact hnoR1 0 1 h1'
    · have : r 1 < r 0 := hr_lt
      have : r 0 < r 1 := h1.1
      omega
    · exact Nat.lt_irrefl _ h1.1
  have hnoR3_01_B : ¬ CanR3 r B 0 1 := fun h => hC.2.2.2 h.1
  have hnoR2_01_B : ¬ CanR2 r B 0 1 := fun h => by
    have : B.y 1 = A.y 1 + 1 := by simp [B, applyR3]
    have := h.2.2
    omega
  refine ⟨hnoR1_B, hnoR3_01_B, hnoR2_01_B, ?_⟩
  intro h2
  let C := applyR2 r B 1 0 h2
  apply leximinLt_of_sorted_pair_two
  have hr0_q : (0 : ℚ) < (r 0 : ℚ) := by exact_mod_cast hr 0
  have hr1_q : (0 : ℚ) < (r 1 : ℚ) := by exact_mod_cast hr 1
  have hBy0 : B.y 0 = 0 := h2.2.2
  have hAy0 : A.y 0 = 1 := by
    have : B.y 0 = A.y 0 - 1 := by simp [B, applyR3]
    have : 1 ≤ A.y 0 := h3.2
    omega
  have hx0_pos : 1 ≤ A.x 0 := by
    have : B.x 1 < B.x 0 := h2.2.1
    simp [B, applyR3] at this
    omega
  have hefx := efx_large_nat r B h2.1 hBy0
  simp only [ownUtil, utilN, B, applyR3, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide] at hefx
  have hvA1_lt : normUtil r A 1 < (A.x 0 : ℚ) - 1 := by
    have h1 : ((r 1 * A.x 1 + (A.y 1 + 1) + r 1 : ℕ) : ℚ) < ((r 1 * A.x 0 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : r 1 * A.x 1 + (A.y 1 + 1) + r 1 < r 1 * A.x 0)
    push_cast at h1
    have hdiv : ((r 1 : ℚ) * (A.x 1 : ℚ) + ((A.y 1 : ℚ) + 1) + (r 1 : ℚ)) / (r 1 : ℚ) < (A.x 0 : ℚ) :=
      (div_lt_iff₀ hr1_q).mpr (by linarith)
    have hsimp : ((r 1 : ℚ) * (A.x 1 : ℚ) + ((A.y 1 : ℚ) + 1) + (r 1 : ℚ)) / (r 1 : ℚ) =
        (A.x 1 : ℚ) + (A.y 1 : ℚ) / (r 1 : ℚ) + 1 / (r 1 : ℚ) + 1 := by field_simp; ring
    have hpos : (0 : ℚ) < 1 / (r 1 : ℚ) := by positivity
    simp only [normUtil]; linarith
  have hvC0 : normUtil r C 0 = (A.x 0 : ℚ) - 1 := by
    simp only [normUtil, C, applyR2, B, applyR3, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte,
      hAy0, Nat.sub_self, Nat.cast_zero, zero_div, add_zero]
    exact_mod_cast Nat.cast_sub (R := ℚ) hx0_pos
  have hvC1_gt : normUtil r A 1 < normUtil r C 1 := by
    simp only [normUtil, C, applyR2, B, applyR3, ↓reduceIte]
    have : (A.y 1 : ℚ) / (r 1 : ℚ) < ((A.y 1 : ℚ) + 1) / (r 1 : ℚ) :=
      div_lt_div_of_pos_right (by linarith) hr1_q
    push_cast; linarith
  have hmin_le : min (normUtil r A 0) (normUtil r A 1) ≤ normUtil r A 1 := min_le_right _ _
  have hmin_lt : normUtil r A 1 < min (normUtil r C 0) (normUtil r C 1) := by
    rw [lt_min_iff]
    exact ⟨by rw [hvC0]; exact hvA1_lt, hvC1_gt⟩
  exact lt_of_le_of_lt hmin_le hmin_lt

/-- Helper: `LeximinLt` on `Fin 2 → α` is transitive and irreflexive. -/
lemma leximinLt_two_irrefl {α : Type*} [LinearOrder α] (f : Fin 2 → α) :
    ¬ LeximinLt f f := by
  intro h
  have hlt : ∀ l : List α, ¬ List.Lex (· < ·) l l := by
    intro l
    induction l with
    | nil => intro h'; cases h'
    | cons a t ih =>
      intro h'
      cases h' with
      | rel h => exact lt_irrefl a h
      | cons h => exact ih h
  exact hlt _ h

lemma leximinLt_two_trans {α : Type*} [LinearOrder α] {f g h : Fin 2 → α}
    (h1 : LeximinLt f g) (h2 : LeximinLt g h) : LeximinLt f h := by
  have htr : ∀ {l1 l2 l3 : List α}, List.Lex (· < ·) l1 l2 → List.Lex (· < ·) l2 l3 →
      List.Lex (· < ·) l1 l3 := by
    intro l1 l2 l3 a b
    induction a generalizing l3 with
    | nil =>
      cases b with
      | rel _ => exact List.Lex.nil
      | cons _ => exact List.Lex.nil
    | rel hab =>
      cases b with
      | rel hbc => exact List.Lex.rel (lt_trans hab hbc)
      | cons hbc => exact List.Lex.rel hab
    | cons _ ih =>
      cases b with
      | rel hbc => exact List.Lex.rel hbc
      | cons hbc => exact List.Lex.cons (ih hbc)
  exact htr h1 h2

/-- Helper: Lemma B implies `LeximinLt` on `normUtil` for `n = 2`. -/
lemma leximinLt_normUtil_of_R1_two {nL nS : ℕ} (r : Fin 2 → ℕ) (hr : ∀ a, 1 ≤ r a)
    (A : Alloc 2 nL nS) (k i : Fin 2) (h : CanR1 r A k i) :
    LeximinLt (normUtil r A) (normUtil r (applyR1 r A k i h)) := by
  have hB := lemma_B1_R1 r hr A k i h
  have hne : k ≠ i := fun heq => by subst heq; exact Nat.lt_irrefl _ h.1
  have hsorted : ∀ f : Fin 2 → ℚ, sortedVec f = [min (f 0) (f 1), max (f 0) (f 1)] := by
    intro f
    simp only [sortedVec, List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.succ_zero_eq_one]
    by_cases hle : f 0 ≤ f 1
    · simp [List.mergeSort, hle, min_eq_left hle, max_eq_right hle]
    · push_neg at hle
      simp [List.mergeSort, not_le_of_gt hle, min_eq_right (le_of_lt hle), max_eq_left (le_of_lt hle)]
  simp only [LeximinLt, hsorted]
  fin_cases k <;> fin_cases i
  · exact absurd rfl hne
  · -- k = 0, i = 1: v 0 strictly increases, v 1 unchanged
    change List.Lex (· < ·) [min (normUtil r A 0) (normUtil r A 1), max (normUtil r A 0) (normUtil r A 1)]
      [min (normUtil r (applyR1 r A 0 1 h) 0) (normUtil r (applyR1 r A 0 1 h) 1),
       max (normUtil r (applyR1 r A 0 1 h) 0) (normUtil r (applyR1 r A 0 1 h) 1)]
    have h0 : normUtil r A 0 < normUtil r (applyR1 r A 0 1 h) 0 := hB.1
    have h1 : normUtil r (applyR1 r A 0 1 h) 1 = normUtil r A 1 := hB.2.1
    rw [h1]
    rcases lt_trichotomy (normUtil r A 0) (normUtil r A 1) with hlt | heq | hgt
    · exact List.Lex.rel (by rw [min_eq_left (le_of_lt hlt)]; exact lt_min h0 hlt)
    · rw [heq, min_self, min_eq_right (le_of_lt (by rwa [← heq])),
          max_self, max_eq_left (le_of_lt (by rwa [← heq]))]
      exact List.Lex.cons (List.Lex.rel (by rwa [← heq]))
    · rw [min_eq_right (le_of_lt hgt), min_eq_right (le_of_lt (lt_trans hgt h0)),
          max_eq_left (le_of_lt hgt), max_eq_left (le_of_lt (lt_trans hgt h0))]
      exact List.Lex.cons (List.Lex.rel h0)
  · -- k = 1, i = 0: v 1 strictly increases, v 0 unchanged
    change List.Lex (· < ·) [min (normUtil r A 0) (normUtil r A 1), max (normUtil r A 0) (normUtil r A 1)]
      [min (normUtil r (applyR1 r A 1 0 h) 0) (normUtil r (applyR1 r A 1 0 h) 1),
       max (normUtil r (applyR1 r A 1 0 h) 0) (normUtil r (applyR1 r A 1 0 h) 1)]
    have h0 : normUtil r A 1 < normUtil r (applyR1 r A 1 0 h) 1 := hB.1
    have h1 : normUtil r (applyR1 r A 1 0 h) 0 = normUtil r A 0 := hB.2.1
    rw [h1]
    rcases lt_trichotomy (normUtil r A 1) (normUtil r A 0) with hlt | heq | hgt
    · exact List.Lex.rel (by rw [min_eq_right (le_of_lt hlt)]; exact lt_min hlt h0)
    · rw [heq, min_self, min_eq_left (le_of_lt (by rwa [← heq])),
          max_self, max_eq_right (le_of_lt (by rwa [← heq]))]
      exact List.Lex.cons (List.Lex.rel (by rwa [← heq]))
    · rw [min_eq_left (le_of_lt hgt), min_eq_left (le_of_lt (lt_trans hgt h0)),
          max_eq_right (le_of_lt hgt), max_eq_right (le_of_lt (lt_trans hgt h0))]
      exact List.Lex.cons (List.Lex.rel h0)
  · exact absurd rfl hne

lemma leximinLt_normUtil_of_R2_two {nL nS : ℕ} (r : Fin 2 → ℕ) (hr : ∀ a, 1 ≤ r a)
    (A : Alloc 2 nL nS) (i j : Fin 2) (h : CanR2 r A i j) :
    LeximinLt (normUtil r A) (normUtil r (applyR2 r A i j h)) := by
  have hB := lemma_B2_R2 r hr A i j h
  have hne : i ≠ j := fun heq => by subst heq; exact Nat.lt_irrefl _ h.2.1
  apply leximinLt_of_sorted_pair_two
  fin_cases i <;> fin_cases j
  · exact absurd rfl hne
  · exact lt_of_le_of_lt (min_le_left _ _) (lt_min hB.1 hB.2.1)
  · exact lt_of_le_of_lt (min_le_right _ _) (lt_min hB.2.1 hB.1)
  · exact absurd rfl hne

lemma leximinLt_normUtil_of_R3_two {nL nS : ℕ} (r : Fin 2 → ℕ) (hr : ∀ a, 1 ≤ r a)
    (A : Alloc 2 nL nS) (h : CanR3 r A 0 1) (hr_ord : r 1 ≤ r 0) :
    LeximinLt (normUtil r A) (normUtil r (applyR3 r A 0 1 h (by decide))) := by
  have hB := lemma_B3_R3 r hr A 0 1 h hr_ord
  apply leximinLt_of_sorted_pair_two
  exact lt_of_le_of_lt (min_le_left _ _) (lt_min hB.1 hB.2.1)

/-- After `R3(1, 0)` (with `x` unchanged and `y 1` non-decreasing), a subsequent
`R2(1, 0)` strictly increases `leximin(v)` relative to the starting state `A0`. -/
lemma r3_chain_then_r2_strict_leximin_n2 {nL nS : ℕ} (r : Fin 2 → ℕ) (hr : ∀ a, 1 ≤ r a)
    (A0 B : Alloc 2 nL nS) (hx : B.x = A0.x) (hy1 : A0.y 1 ≤ B.y 1)
    (h2 : CanR2 r B 1 0) :
    LeximinLt (normUtil r A0) (normUtil r (applyR2 r B 1 0 h2)) := by
  let C := applyR2 r B 1 0 h2
  apply leximinLt_of_sorted_pair_two
  have hB2 := lemma_B2_R2 r hr B 1 0 h2
  have hv1_le : normUtil r A0 1 ≤ normUtil r B 1 := by
    simp only [normUtil, hx]
    have hr1 : (0 : ℚ) < (r 1 : ℚ) := by exact_mod_cast hr 1
    have : (A0.y 1 : ℚ) ≤ (B.y 1 : ℚ) := by exact_mod_cast hy1
    linarith [div_le_div_of_nonneg_right this (le_of_lt hr1)]
  have hmin_B : normUtil r B 1 < min (normUtil r C 0) (normUtil r C 1) :=
    lt_min hB2.2.1 hB2.1
  exact lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt hv1_le hmin_B)

/-- Every `PrioStep2` sequence terminates for `n = 2` (Section 7.2). -/
theorem prioStep2_terminates {nL nS : ℕ} (r : Fin 2 → ℕ) (hr : ∀ a, 1 ≤ r a) (hr_ord : r 1 ≤ r 0) :
    WellFounded (fun B A : Alloc 2 nL nS => PrioStep2 r A B) := by
  have : Finite (Alloc 2 nL nS) := by
    let f : Alloc 2 nL nS → Fin (nL + 1) × Fin (nL + 1) × Fin (nS + 1) × Fin (nS + 1) :=
      fun A =>
        (⟨A.x 0, by have := A.sum_x; simp [Fin.sum_univ_two] at this; omega⟩,
         ⟨A.x 1, by have := A.sum_x; simp [Fin.sum_univ_two] at this; omega⟩,
         ⟨A.y 0, by have := A.sum_y; simp [Fin.sum_univ_two] at this; omega⟩,
         ⟨A.y 1, by have := A.sum_y; simp [Fin.sum_univ_two] at this; omega⟩)
    apply Finite.of_injective f
    intro A B h
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at h
    cases A; cases B
    congr 1
    · funext i; fin_cases i <;> simp_all
    · funext i; fin_cases i <;> simp_all
  -- Show there is no infinite execution sequence `seq : ℕ → Alloc 2 nL nS`.
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  intro ⟨seq, hseq⟩
  -- Helper: from any step `s` immediately following an `R3(1, 0)` move starting from `A0`,
  -- we eventually reach a state `t'` with `LeximinLt (normUtil r A0) (normUtil r (seq t'))`.
  have hchain : ∀ m : ℕ, ∀ (A0 : Alloc 2 nL nS) (s : ℕ),
      (seq s).y 0 = m →
      (seq s).x = A0.x →
      A0.y 1 ≤ (seq s).y 1 →
      (∀ k a, ¬ CanR1 r (seq s) k a) →
      (¬ CanR3 r (seq s) 0 1) →
      (¬ CanR2 r (seq s) 0 1) →
      ∃ t' : ℕ, s < t' ∧ LeximinLt (normUtil r A0) (normUtil r (seq t')) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro A0 s hm hx hy1 hnoR1 hnoR3_01 hnoR2_01
      have hstep' : ∃ B, B = seq (s + 1) ∧ PrioStep2 r (seq s) B := ⟨_, rfl, hseq s⟩
      obtain ⟨B, hB, hstep⟩ := hstep'
      cases hstep with
      | r1 k i h1 => exact absurd h1 (hnoR1 k i)
      | r2 i j _ h2 =>
        fin_cases i <;> fin_cases j
        · exact absurd h2.2.1 (Nat.lt_irrefl _)
        · exact absurd h2 hnoR2_01
        · exact ⟨s + 1, Nat.lt_succ_self s, by rw [← hB]; exact r3_chain_then_r2_strict_leximin_n2 r hr A0 (seq s) hx hy1 h2⟩
        · exact absurd h2.2.1 (Nat.lt_irrefl _)
      | r3_ge _ _ h3 => exact absurd h3 hnoR3_01
      | r3_lt hr_lt hnoR1' hnoR2' hnoR3_ge' h3 =>
        have hmac := compound_macro_strict_leximin_n2 r hr hr_lt (seq s) hnoR1' hnoR2' hnoR3_ge' h3
        have hy0_lt : (seq (s + 1)).y 0 < m := by
          rw [← hB]
          have : (applyR3 r (seq s) 1 0 h3 (by decide)).y 0 = (seq s).y 0 - 1 := by simp [applyR3]
          have : 1 ≤ (seq s).y 0 := h3.2
          omega
        have hx' : (seq (s + 1)).x = A0.x := by rw [← hB]; simp [applyR3, hx]
        have hy1' : A0.y 1 ≤ (seq (s + 1)).y 1 := by
          rw [← hB]
          have : (applyR3 r (seq s) 1 0 h3 (by decide)).y 1 = (seq s).y 1 + 1 := by simp [applyR3]
          omega
        obtain ⟨t', hlt', hlex'⟩ := ih _ hy0_lt A0 (s + 1) rfl hx' hy1'
          (by rw [← hB]; exact hmac.1) (by rw [← hB]; exact hmac.2.1) (by rw [← hB]; exact hmac.2.2.1)
        exact ⟨t', by omega, hlex'⟩
  -- Therefore, from ANY index `t`, there exists `t' > t` with strictly higher `leximin(v)`.
  have hnext : ∀ t : ℕ, ∃ t' : ℕ, t < t' ∧ LeximinLt (normUtil r (seq t)) (normUtil r (seq t')) := by
    intro t
    have hstep' : ∃ B, B = seq (t + 1) ∧ PrioStep2 r (seq t) B := ⟨_, rfl, hseq t⟩
    obtain ⟨B, hB, hstep⟩ := hstep'
    cases hstep with
    | r1 k i h1 =>
      exact ⟨t + 1, Nat.lt_succ_self t, by rw [← hB]; exact leximinLt_normUtil_of_R1_two r hr (seq t) k i h1⟩
    | r2 i j _ h2 =>
      exact ⟨t + 1, Nat.lt_succ_self t, by rw [← hB]; exact leximinLt_normUtil_of_R2_two r hr (seq t) i j h2⟩
    | r3_ge _ _ h3 =>
      exact ⟨t + 1, Nat.lt_succ_self t, by rw [← hB]; exact leximinLt_normUtil_of_R3_two r hr (seq t) h3 hr_ord⟩
    | r3_lt hr_lt hnoR1 hnoR2 hnoR3_ge h3 =>
      have hmac := compound_macro_strict_leximin_n2 r hr hr_lt (seq t) hnoR1 hnoR2 hnoR3_ge h3
      have hx' : (seq (t + 1)).x = (seq t).x := by rw [← hB]; simp [applyR3]
      have hy1' : (seq t).y 1 ≤ (seq (t + 1)).y 1 := by
        rw [← hB]
        have : (applyR3 r (seq t) 1 0 h3 (by decide)).y 1 = (seq t).y 1 + 1 := by simp [applyR3]
        omega
      obtain ⟨t', hlt', hlex'⟩ := hchain _ (seq t) (t + 1) rfl hx' hy1'
        (by rw [← hB]; exact hmac.1) (by rw [← hB]; exact hmac.2.1) (by rw [← hB]; exact hmac.2.2.1)
      exact ⟨t', by omega, hlex'⟩
  -- Build an infinite strictly increasing chain in `LeximinLt`.
  let idx : ℕ → ℕ := Nat.rec 0 (fun _ k => (hnext k).choose)
  have hidx_lex : ∀ a : ℕ, LeximinLt (normUtil r (seq (idx a))) (normUtil r (seq (idx (a + 1)))) :=
    fun a => (hnext (idx a)).choose_spec.2
  have hidx_lt : ∀ a b : ℕ, a < b → LeximinLt (normUtil r (seq (idx a))) (normUtil r (seq (idx b))) := by
    intro a b hab
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases h : a = b
      · subst h; exact hidx_lex a
      · exact leximinLt_two_trans (ih (by omega)) (hidx_lex b)
  -- `fun a => seq (idx a)` is injective, contradicting `Finite (Alloc 2 nL nS)`.
  have hinj : Function.Injective (fun a : ℕ => seq (idx a)) := by
    intro a b hab
    dsimp only at hab
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exfalso
      have := hidx_lt a b hlt
      rw [hab] at this
      exact leximinLt_two_irrefl _ this
    · exact heq
    · exfalso
      have := hidx_lt b a hgt
      rw [hab] at this
      exact leximinLt_two_irrefl _ this
  haveI : Finite ℕ := Finite.of_injective _ hinj
  exact not_finite ℕ

/-! ## 5. Concrete Non-Vacuous Examples -/

/-- Example 1: `n = 2`, `r = (5, 2)`, `nL = 1`, `nS = 6`.
The report notes (Section 6.2.3) that direct leximin(v) optimization fails EFX here,
returning `((1, 0), (3, 3))`. The constructive formula gives `((1, 0), (2, 4))`,
Wait: let's check `((1, 0), (2, 4))`:
- u1 = 5*1 + 2 = 7, u1(X2) - 1 = 4 - 1 = 3 ≤ 7 (EFX for 1)
- u2 = 2*0 + 4 = 4, u2(X1) - 1 = 2 + 2 - 1 = 3 ≤ 4 (EFX for 2)
- x2 = 0 (PO!) -/
example : ∃ A : Alloc 2 1 6,
    IsMonotone2 A ∧ IsEFX (ratios2 5 2) A ∧ IsPO (ratios2 5 2) A :=
  exists_efx_po_ident_n2 1 6 5 2 (by norm_num) (by norm_num)

/-- Example 2: Concrete explicit witness for `n = 2, r = (5, 2), nL = 1, nS = 6`. -/
def exampleAlloc : Alloc 2 1 6 :=
  mkAlloc2 1 6 1 0 2 4 (by norm_num) (by norm_num)

theorem exampleAlloc_isEFX_isPO :
    IsMonotone2 exampleAlloc ∧
    IsEFX (ratios2 5 2) exampleAlloc ∧
    IsPO (ratios2 5 2) exampleAlloc := by
  refine ⟨by simp [IsMonotone2, exampleAlloc, mkAlloc2], ?_, ?_⟩
  · apply isEFX_mkAlloc2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · right; norm_num
    · left; norm_num
  · exact noR1Cap_implies_PO _ _ (noR1Cap_two 5 2 (by norm_num) exampleAlloc (Or.inl rfl))

/-- Example 3: Fractional ratios `r = (7/2, 5/3)`, `nL = 2`, `nS = 5`. -/
example : ∃ A : Alloc 2 2 5,
    IsMonotone2 A ∧ IsEFX (ratios2 (7/2) (5/3)) A ∧ IsPO (ratios2 (7/2) (5/3)) A :=
  exists_efx_po_ident_n2 2 5 (7/2) (5/3) (by norm_num) (by norm_num)

end JinTaoIdent
