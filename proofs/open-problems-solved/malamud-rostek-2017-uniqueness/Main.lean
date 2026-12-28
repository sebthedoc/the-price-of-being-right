import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.Star.Real

/-!
# At most one equilibrium, singular price impacts included

The theorem to read is `global_uniqueness_pseudoinverse` near the end of this file: equation (15)
of Malamud and Rostek (2017, p. 3334), both inverses read as Moore-Penrose inverses (footnote 13),
has at most one positive semidefinite solution. The definitions it uses are `IsPInv`, `pinv`,
`assetMap`, `placeCov`, `IsSolution15`, and `lift`, `proj` from the first part.
The first part of the file is the earlier file on positive definite price impacts, unchanged.
`example_pseudoinverse_valid` is a market meeting all hypotheses, with singular price impacts.
`no_solution_four_exchanges` is a market with no solution.
-/

/-!
# Malamud & Rostek (2017): Global Uniqueness of Decentralized Exchange Equilibrium (eq. 15)

Source: Semyon Malamud and Marzena Rostek, *"Decentralized Exchange"*,
*American Economic Review* 107(11), 3320–3362 (Nov 2017), `doi:10.1257/aer.20140759`.
Open EPFL WP (May 3, 2017), p. 16, footnote 18 (referencing Theorem 1, eq. (15), p. 15):

> "While Theorem 1 only establishes the existence of an equilibrium, we conjecture that
> equilibrium is globally unique. This is true in all of the examples in the paper and is
> confirmed by extensive numerical simulations."

This file formalizes global uniqueness of positive-definite solutions to eq. (15)
for **all** finite trader sets `I`, **all** finite asset-exchange spaces `K`,
**all** arbitrary (possibly overlapping/partial) participation maps `N : I → Finset K`,
**all** `α_j > 0`, and **all** invertible positive-definite covariance matrices `V_j.PosDef`,
using pure Loewner-order strict subhomogeneity (following Thompson 1963; Krasnosel'skii 1964;
Lemmens & Nussbaum 2012). No `log`, `exp`, or spectral theorem is required.

Also included is a concrete non-vacuity witness (`example_K2_I3_valid`) with `K = Fin 2`,
`I = Fin 3`, `N i = Finset.univ`, `α i = 1`, `V i = 1`, and `Λ i = 1`.
-/

noncomputable section

namespace MalamudRostek2017

open Matrix Finset

section LoewnerHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Loewner partial order on real matrices: `A ≼ B` iff `B - A` is positive semidefinite. -/
def loewnerLE (A B : Matrix n n ℝ) : Prop :=
  (B - A).PosSemidef

omit [DecidableEq n] in
lemma loewnerLE_quad {A B : Matrix n n ℝ} (h : loewnerLE A B) (v : n → ℝ) :
    v ⬝ᵥ A *ᵥ v ≤ v ⬝ᵥ B *ᵥ v := by
  have h0 : 0 ≤ star v ⬝ᵥ (B - A) *ᵥ v := h.dotProduct_mulVec_nonneg v
  simp only [star_trivial, sub_mulVec, dotProduct_sub] at h0
  linarith

omit [DecidableEq n] in
lemma loewnerLE_of_quad {A B : Matrix n n ℝ} (hAs : A.IsHermitian) (hBs : B.IsHermitian)
    (hq : ∀ v : n → ℝ, v ⬝ᵥ A *ᵥ v ≤ v ⬝ᵥ B *ᵥ v) : loewnerLE A B := by
  unfold loewnerLE
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨hBs.sub hAs, fun v => ?_⟩
  simp only [star_trivial, sub_mulVec, dotProduct_sub]
  linarith [hq v]

omit [Fintype n] [DecidableEq n] in
lemma real_smul_isHermitian {A : Matrix n n ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (c • A).IsHermitian :=
  hA.smul (star_trivial c)

omit [DecidableEq n] in
lemma real_posDef_smul {A : Matrix n n ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) :
    (c • A).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨real_smul_isHermitian hA.1 c, fun v hv => ?_⟩
  simp only [star_trivial, smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hc (by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hv)

omit [DecidableEq n] in
lemma real_posDef_add {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (A + B).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hA.1.add hB.1, fun v hv => ?_⟩
  simp only [star_trivial, add_mulVec, dotProduct_add]
  exact add_pos (by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hv)
    (by simpa only [star_trivial] using hB.dotProduct_mulVec_pos hv)

omit [Fintype n] [DecidableEq n] in
lemma real_isHermitian_transpose {A : Matrix n n ℝ} (hA : A.IsHermitian) : Aᵀ = A := by
  simpa [conjTranspose_eq_transpose_of_trivial] using hA.eq

/-- Symmetric matrices satisfying `A ≼ B` and `B ≼ A` are equal. -/
lemma loewnerLE_antisymm {A B : Matrix n n ℝ} (hAs : A.IsHermitian) (hBs : B.IsHermitian)
    (h1 : loewnerLE A B) (h2 : loewnerLE B A) : A = B := by
  have hzero : ∀ v : n → ℝ, v ⬝ᵥ (B - A) *ᵥ v = 0 := by
    intro v
    have q1 := loewnerLE_quad h1 v
    have q2 := loewnerLE_quad h2 v
    rw [sub_mulVec, dotProduct_sub]; linarith
  have hBA_herm : (B - A).IsHermitian := hBs.sub hAs
  have hpair : ∀ a b : n, Pi.single a (1 : ℝ) ⬝ᵥ (B - A) *ᵥ Pi.single b (1 : ℝ) = (B - A) a b := by
    intro a b
    simp [dotProduct, mulVec, Pi.single_apply]
  have hBA_zero : B - A = 0 := by
    ext i j
    have hdiag : ∀ k, (B - A) k k = 0 := by
      intro k; rw [← hpair k k]; exact hzero (Pi.single k 1)
    have hsum : (B - A) i j + (B - A) j i = 0 := by
      have h := hzero (Pi.single i 1 + Pi.single j 1)
      rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
        hpair i i, hpair i j, hpair j i, hpair j j, hdiag i, hdiag j] at h
      linarith
    have hsym : (B - A) j i = (B - A) i j := by
      have := congrFun (congrFun hBA_herm.eq i) j
      simpa [conjTranspose_apply] using this
    change (B - A) i j = 0
    linarith
  exact (sub_eq_zero.mp hBA_zero).symm

/-- Cauchy–Schwarz for a real positive-definite quadratic form. -/
lemma posDef_cauchy_schwarz {A : Matrix n n ℝ} (hA : A.PosDef) (x y : n → ℝ) :
    (x ⬝ᵥ A *ᵥ y) ^ 2 ≤ (x ⬝ᵥ A *ᵥ x) * (y ⬝ᵥ A *ᵥ y) := by
  have hquad : ∀ t : ℝ, 0 ≤ (x + t • y) ⬝ᵥ A *ᵥ (x + t • y) := fun t => by
    have := hA.posSemidef.dotProduct_mulVec_nonneg (x + t • y)
    simpa only [star_trivial] using this
  have hsym : y ⬝ᵥ A *ᵥ x = x ⬝ᵥ A *ᵥ y := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, real_isHermitian_transpose hA.1]
  have hexp : ∀ t : ℝ, 0 ≤ (x ⬝ᵥ A *ᵥ x) + 2 * (x ⬝ᵥ A *ᵥ y) * t + (y ⬝ᵥ A *ᵥ y) * t ^ 2 := by
    intro t
    have h := hquad t
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hsym] at h
    linarith
  set a := x ⬝ᵥ A *ᵥ x
  set b := x ⬝ᵥ A *ᵥ y
  set c := y ⬝ᵥ A *ᵥ y
  by_cases hc : c = 0
  · have ha : 0 ≤ a := by simpa using hexp 0
    have hb : b = 0 := by
      by_contra hne
      have h1 := hexp (-(a + 1) / (2 * b))
      rw [hc] at h1
      have hmul : 2 * b * (-(a + 1) / (2 * b)) = -(a + 1) := by field_simp [hne]
      linarith
    simp [hb, hc]
  · have hc_pos : 0 < c := by
      have hc_nn : 0 ≤ c := by simpa [c] using hA.posSemidef.dotProduct_mulVec_nonneg y
      exact lt_of_le_of_ne hc_nn (Ne.symm hc)
    have h1 := hexp (-b / c)
    have hcalc : a + 2 * b * (-b / c) + c * (-b / c) ^ 2 = (a * c - b ^ 2) / c := by
      field_simp [hc_pos.ne']; ring
    rw [hcalc, div_nonneg_iff] at h1
    rcases h1 with ⟨hpos, _⟩ | ⟨_, hneg⟩ <;> linarith

/-- **Order reversal of matrix inversion (Cauchy–Schwarz proof):**
For positive-definite `A, B` and `s > 0`, `A ≼ s • B` implies `B⁻¹ ≼ s • A⁻¹`. -/
lemma posDef_inv_loewner_le {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {s : ℝ} (hs : 0 < s) (hAB : loewnerLE A (s • B)) :
    loewnerLE B⁻¹ (s • A⁻¹) := by
  have hAi : A⁻¹.PosDef := hA.inv
  have hBi : B⁻¹.PosDef := hB.inv
  refine loewnerLE_of_quad hBi.1 (real_smul_isHermitian hAi.1 s) fun v => ?_
  set w : n → ℝ := B⁻¹ *ᵥ v
  set u : n → ℝ := A⁻¹ *ᵥ v
  have hBw : B *ᵥ w = v := by
    change B *ᵥ (B⁻¹ *ᵥ v) = v
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv B ((isUnit_iff_isUnit_det B).mp hB.isUnit), one_mulVec]
  have hAu : A *ᵥ u = v := by
    change A *ᵥ (A⁻¹ *ᵥ v) = v
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
  have hvw_nn : 0 ≤ v ⬝ᵥ w := by simpa only [star_trivial, w] using hBi.posSemidef.dotProduct_mulVec_nonneg v
  have hvu_nn : 0 ≤ v ⬝ᵥ u := by simpa only [star_trivial, u] using hAi.posSemidef.dotProduct_mulVec_nonneg v
  have hcs := posDef_cauchy_schwarz hA u w
  have huAw : u ⬝ᵥ A *ᵥ w = v ⬝ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, real_isHermitian_transpose hA.1, hAu]
  have hAu_eq : u ⬝ᵥ A *ᵥ u = v ⬝ᵥ u := by rw [hAu, dotProduct_comm]
  rw [huAw, hAu_eq] at hcs
  have hwAw : w ⬝ᵥ A *ᵥ w ≤ s * (v ⬝ᵥ w) := by
    have hq := loewnerLE_quad hAB w
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, hBw, dotProduct_comm w v] at hq
    exact hq
  have hsq : (v ⬝ᵥ w) ^ 2 ≤ s * (v ⬝ᵥ u) * (v ⬝ᵥ w) := by
    calc (v ⬝ᵥ w) ^ 2
        ≤ (v ⬝ᵥ u) * (w ⬝ᵥ A *ᵥ w) := hcs
      _ ≤ (v ⬝ᵥ u) * (s * (v ⬝ᵥ w)) := mul_le_mul_of_nonneg_left hwAw hvu_nn
      _ = s * (v ⬝ᵥ u) * (v ⬝ᵥ w) := by ring
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  change v ⬝ᵥ w ≤ s * (v ⬝ᵥ u)
  by_cases h0 : v ⬝ᵥ w = 0
  · rw [h0]; exact mul_nonneg hs.le hvu_nn
  · have hpos : 0 < v ⬝ᵥ w := lt_of_le_of_ne hvw_nn (Ne.symm h0)
    nlinarith

/-- Existence of a positive constant `δ > 0` such that `δ • B ≼ A` for SPD `A, B`. -/
lemma exists_pos_smul_loewnerLE {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ loewnerLE (δ • B) A := by
  by_cases hne : Nonempty n
  · let e := EuclideanSpace.equiv n ℝ
    let S : Set (EuclideanSpace ℝ n) := Metric.sphere 0 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := by
      obtain ⟨i₀⟩ := hne
      refine ⟨e.symm (Pi.single i₀ 1), ?_⟩
      simp only [S, Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
      rw [show (e.symm (Pi.single i₀ 1)).ofLp = Pi.single i₀ 1 from rfl]
      simp [Pi.single_apply]
    let qA : EuclideanSpace ℝ n → ℝ := fun v => e v ⬝ᵥ A *ᵥ e v
    let qB : EuclideanSpace ℝ n → ℝ := fun v => e v ⬝ᵥ B *ᵥ e v
    have hqA_cont : Continuous qA :=
      e.continuous.dotProduct (continuous_const.matrix_mulVec e.continuous)
    have hqB_cont : Continuous qB :=
      e.continuous.dotProduct (continuous_const.matrix_mulVec e.continuous)
    obtain ⟨vA, hvA_mem, hvA_min⟩ := hS_comp.exists_isMinOn hS_ne hqA_cont.continuousOn
    obtain ⟨vB, hvB_mem, hvB_max⟩ := hS_comp.exists_isMaxOn hS_ne hqB_cont.continuousOn
    have hvA_ne : e vA ≠ 0 := by
      intro h0; have hv0 : vA = 0 := e.injective (by simpa using h0)
      simp [S, hv0] at hvA_mem
    have hvB_ne : e vB ≠ 0 := by
      intro h0; have hv0 : vB = 0 := e.injective (by simpa using h0)
      simp [S, hv0] at hvB_mem
    have hm_pos : 0 < qA vA := by simpa only [star_trivial, qA] using hA.dotProduct_mulVec_pos hvA_ne
    have hM_pos : 0 < qB vB := by simpa only [star_trivial, qB] using hB.dotProduct_mulVec_pos hvB_ne
    refine ⟨qA vA / qB vB, div_pos hm_pos hM_pos, ?_⟩
    refine loewnerLE_of_quad (real_smul_isHermitian hB.1 _) hA.1 fun v => ?_
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    by_cases hv : v = 0
    · simp [hv]
    · let u : EuclideanSpace ℝ n := e.symm v
      have hu_ne : u ≠ 0 := by intro h; exact hv (by simpa [u] using congrArg e h)
      have hn_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      let w : EuclideanSpace ℝ n := (‖u‖⁻¹) • u
      have hw_mem : w ∈ S := by
        simp [S, Metric.mem_sphere, dist_zero_right, w, norm_smul, inv_mul_cancel₀ hn_pos.ne']
      have hwA : qA vA ≤ qA w := hvA_min hw_mem
      have hwB : qB w ≤ qB vB := hvB_max hw_mem
      have hew : e w = (‖u‖⁻¹) • v := by simp [w, u, map_smul]
      have hqAw : qA w = (‖u‖⁻¹) ^ 2 * (v ⬝ᵥ A *ᵥ v) := by
        dsimp [qA]; rw [hew, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
      have hqBw : qB w = (‖u‖⁻¹) ^ 2 * (v ⬝ᵥ B *ᵥ v) := by
        dsimp [qB]; rw [hew, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
      have hc_pos : 0 < (‖u‖⁻¹) ^ 2 := by positivity
      rw [hqAw] at hwA
      rw [hqBw] at hwB
      rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
      nlinarith
  · exact ⟨1, one_pos, loewnerLE_of_quad (real_smul_isHermitian hB.1 _) hA.1 fun v => by
      have : v = 0 := funext fun i => (hne ⟨i⟩).elim
      simp [this]⟩

end LoewnerHelpers

section Equilibrium

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- Coordinate embedding `E_S : ℝ^S → ℝ^K` (zero-padding outside `S`). -/
def embed (S : Finset K) (w : S → ℝ) : K → ℝ :=
  fun k => if h : k ∈ S then w ⟨k, h⟩ else 0

/-- Coordinate restriction `E_Sᵀ : ℝ^K → ℝ^S`. -/
def restrict (S : Finset K) (v : K → ℝ) : S → ℝ :=
  fun k => v k.val

/-- Lifting (zero-padding outside `S`) a matrix on `S` to a matrix on `K`. -/
def lift (S : Finset K) (A : Matrix S S ℝ) : Matrix K K ℝ :=
  fun k l => if hk : k ∈ S then if hl : l ∈ S then A ⟨k, hk⟩ ⟨l, hl⟩ else 0 else 0

/-- Restricting (principal submatrix) a matrix on `K` to `S`. -/
def proj (S : Finset K) (M : Matrix K K ℝ) : Matrix S S ℝ :=
  fun k l => M k.val l.val

lemma lift_quad (S : Finset K) (A : Matrix S S ℝ) (v : K → ℝ) :
    v ⬝ᵥ lift S A *ᵥ v = restrict S v ⬝ᵥ A *ᵥ restrict S v := by
  simp only [dotProduct, mulVec, lift, restrict]
  have h1 : ∀ k : K,
      v k * ∑ l : K, (if hk : k ∈ S then if hl : l ∈ S then A ⟨k, hk⟩ ⟨l, hl⟩ else 0 else 0) * v l =
      if hk : k ∈ S then v k * ∑ l : S, A ⟨k, hk⟩ l * v l.val else 0 := by
    intro k
    by_cases hk : k ∈ S
    · simp only [dif_pos hk]; congr 1
      have : ∑ l : K, (if hl : l ∈ S then A ⟨k, hk⟩ ⟨l, hl⟩ else 0) * v l =
          ∑ l ∈ S, (if hl : l ∈ S then A ⟨k, hk⟩ ⟨l, hl⟩ else 0) * v l := by
        symm; exact Finset.sum_subset (Finset.subset_univ S) fun l _ hl => by simp [hl]
      rw [this, ← Finset.sum_coe_sort S]
      exact Finset.sum_congr rfl fun l _ => by simp [l.property]
    · simp [hk]
  simp_rw [h1]
  have : ∑ k : K, (if hk : k ∈ S then v k * ∑ l : S, A ⟨k, hk⟩ l * v l.val else 0) =
      ∑ k ∈ S, (if hk : k ∈ S then v k * ∑ l : S, A ⟨k, hk⟩ l * v l.val else 0) := by
    symm; exact Finset.sum_subset (Finset.subset_univ S) fun k _ hk => by simp [hk]
  rw [this, ← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun k _ => by simp [k.property]

lemma proj_quad (S : Finset K) (M : Matrix K K ℝ) (w : S → ℝ) :
    w ⬝ᵥ proj S M *ᵥ w = embed S w ⬝ᵥ M *ᵥ embed S w := by
  simp only [dotProduct, mulVec, proj, embed]
  symm
  have h1 : ∀ k : K,
      (if hk : k ∈ S then w ⟨k, hk⟩ else 0) *
        ∑ l : K, M k l * (if hl : l ∈ S then w ⟨l, hl⟩ else 0) =
      if hk : k ∈ S then w ⟨k, hk⟩ * ∑ l : S, M k l.val * w l else 0 := by
    intro k
    by_cases hk : k ∈ S
    · simp only [dif_pos hk]; congr 1
      have : ∑ l : K, M k l * (if hl : l ∈ S then w ⟨l, hl⟩ else 0) =
          ∑ l ∈ S, M k l * (if hl : l ∈ S then w ⟨l, hl⟩ else 0) := by
        symm; exact Finset.sum_subset (Finset.subset_univ S) fun l _ hl => by simp [hl]
      rw [this, ← Finset.sum_coe_sort S]
      exact Finset.sum_congr rfl fun l _ => by simp [l.property]
    · simp [hk]
  simp_rw [h1]
  have : ∑ k : K, (if hk : k ∈ S then w ⟨k, hk⟩ * ∑ l : S, M k l.val * w l else 0) =
      ∑ k ∈ S, (if hk : k ∈ S then w ⟨k, hk⟩ * ∑ l : S, M k l.val * w l else 0) := by
    symm; exact Finset.sum_subset (Finset.subset_univ S) fun k _ hk => by simp [hk]
  rw [this, ← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun k _ => by simp [k.property]

lemma lift_isHermitian (S : Finset K) {A : Matrix S S ℝ} (hA : A.IsHermitian) :
    (lift S A).IsHermitian := by
  ext k l
  simp only [conjTranspose_apply, lift]
  by_cases hk : k ∈ S <;> by_cases hl : l ∈ S <;> simp [hk, hl]
  have := congrFun (congrFun hA.eq ⟨k, hk⟩) ⟨l, hl⟩
  simpa [conjTranspose_apply] using this

lemma proj_isHermitian (S : Finset K) {M : Matrix K K ℝ} (hM : M.IsHermitian) :
    (proj S M).IsHermitian := by
  ext k l
  have := congrFun (congrFun hM.eq k.val) l.val
  simpa [conjTranspose_apply, proj] using this

lemma lift_loewnerLE (S : Finset K) {A B : Matrix S S ℝ}
    (hAs : A.IsHermitian) (hBs : B.IsHermitian) (h : loewnerLE A B) :
    loewnerLE (lift S A) (lift S B) := by
  refine loewnerLE_of_quad (lift_isHermitian S hAs) (lift_isHermitian S hBs) fun v => ?_
  rw [lift_quad, lift_quad]
  exact loewnerLE_quad h (restrict S v)

lemma proj_loewnerLE (S : Finset K) {A B : Matrix K K ℝ}
    (hAs : A.IsHermitian) (hBs : B.IsHermitian) (h : loewnerLE A B) :
    loewnerLE (proj S A) (proj S B) := by
  refine loewnerLE_of_quad (proj_isHermitian S hAs) (proj_isHermitian S hBs) fun w => ?_
  rw [proj_quad, proj_quad]
  exact loewnerLE_quad h (embed S w)

/-- Residual-supply precision sum `S_{-i}(Λ) = ∑_{j ≠ i} E_j (α_j V_j + Λ_j)⁻¹ E_jᵀ` (eq. 15). -/
def resPrec (N : I → Finset K) (α : I → ℝ)
    (V : ∀ i, Matrix (N i) (N i) ℝ) (Λ : ∀ i, Matrix (N i) (N i) ℝ) (i : I) : Matrix K K ℝ :=
  ∑ j ∈ Finset.univ.erase i, lift (N j) (α j • V j + Λ j)⁻¹

/-- An SPD equilibrium tuple satisfying Malamud & Rostek (2017) Theorem 1, eq. (15). -/
def IsMR17Eq (N : I → Finset K) (α : I → ℝ)
    (V : ∀ i, Matrix (N i) (N i) ℝ) (Λ : ∀ i, Matrix (N i) (N i) ℝ) : Prop :=
  (∀ i, (Λ i).PosDef) ∧
  (∀ i, (resPrec N α V Λ i).PosDef) ∧
  (∀ i, Λ i = proj (N i) (resPrec N α V Λ i)⁻¹)

/-- **Global uniqueness of Malamud & Rostek (2017) eq. (15) (fn. 18, p. 16)**
for all finite trader sets `I`, all finite asset-exchange spaces `K`,
all (possibly overlapping/partial) participation maps `N : I → Finset K`,
all `α_j > 0`, and all invertible positive-definite covariance matrices `V_j.PosDef`.

Follows directly from pure Loewner-order strict subhomogeneity
(Thompson 1963; Krasnosel'skii 1964; Lemmens & Nussbaum 2012). -/
theorem global_uniqueness
    (N : I → Finset K) (α : I → ℝ) (V : ∀ i, Matrix (N i) (N i) ℝ)
    (hα : ∀ i, 0 < α i)
    (hV : ∀ i, (V i).PosDef)
    {Λ Λ' : ∀ i, Matrix (N i) (N i) ℝ}
    (hΛ : IsMR17Eq N α V Λ) (hΛ' : IsMR17Eq N α V Λ') :
    Λ = Λ' := by
  by_cases hI : Nonempty I
  · let C : Set ℝ := {c : ℝ | 1 ≤ c ∧ ∀ i, loewnerLE (Λ i) (c • Λ' i) ∧ loewnerLE (Λ' i) (c • Λ i)}
    have hex_R : ∀ i : I, ∃ r : ℝ, 0 < r ∧ loewnerLE (Λ i) (r • Λ' i) ∧ loewnerLE (Λ' i) (r • Λ i) := by
      intro i
      obtain ⟨δ1, hδ1, h1⟩ := exists_pos_smul_loewnerLE (hΛ'.1 i) (hΛ.1 i)
      obtain ⟨δ2, hδ2, h2⟩ := exists_pos_smul_loewnerLE (hΛ.1 i) (hΛ'.1 i)
      refine ⟨max δ1⁻¹ δ2⁻¹, lt_of_lt_of_le (inv_pos.mpr hδ1) (le_max_left _ _), ?_, ?_⟩
      · refine loewnerLE_of_quad (hΛ.1 i).1 (real_smul_isHermitian (hΛ'.1 i).1 _) fun v => ?_
        have hq := loewnerLE_quad h1 v
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq ⊢
        have hnn : 0 ≤ v ⬝ᵥ Λ' i *ᵥ v := by simpa only [star_trivial] using (hΛ'.1 i).posSemidef.dotProduct_mulVec_nonneg v
        have hmul : v ⬝ᵥ Λ i *ᵥ v ≤ δ1⁻¹ * (v ⬝ᵥ Λ' i *ᵥ v) := by
          have := mul_le_mul_of_nonneg_left hq (inv_pos.mpr hδ1).le
          rwa [← mul_assoc, inv_mul_cancel₀ hδ1.ne', one_mul] at this
        exact le_trans hmul (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)
      · refine loewnerLE_of_quad (hΛ'.1 i).1 (real_smul_isHermitian (hΛ.1 i).1 _) fun v => ?_
        have hq := loewnerLE_quad h2 v
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq ⊢
        have hnn : 0 ≤ v ⬝ᵥ Λ i *ᵥ v := by simpa only [star_trivial] using (hΛ.1 i).posSemidef.dotProduct_mulVec_nonneg v
        have hmul : v ⬝ᵥ Λ' i *ᵥ v ≤ δ2⁻¹ * (v ⬝ᵥ Λ i *ᵥ v) := by
          have := mul_le_mul_of_nonneg_left hq (inv_pos.mpr hδ2).le
          rwa [← mul_assoc, inv_mul_cancel₀ hδ2.ne', one_mul] at this
        exact le_trans hmul (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn)
    choose r _ hr1 hr2 using hex_R
    have hC_ne : C.Nonempty := by
      let R : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty r)
      refine ⟨R, le_max_left _ _, fun i => ?_⟩
      have hri : r i ≤ R := le_trans (Finset.le_sup' r (Finset.mem_univ i)) (le_max_right _ _)
      constructor
      · refine loewnerLE_of_quad (hΛ.1 i).1 (real_smul_isHermitian (hΛ'.1 i).1 _) fun v => ?_
        have h1 := loewnerLE_quad (hr1 i) v
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 ⊢
        have hnn : 0 ≤ v ⬝ᵥ Λ' i *ᵥ v := by simpa only [star_trivial] using (hΛ'.1 i).posSemidef.dotProduct_mulVec_nonneg v
        exact le_trans h1 (mul_le_mul_of_nonneg_right hri hnn)
      · refine loewnerLE_of_quad (hΛ'.1 i).1 (real_smul_isHermitian (hΛ.1 i).1 _) fun v => ?_
        have h2 := loewnerLE_quad (hr2 i) v
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h2 ⊢
        have hnn : 0 ≤ v ⬝ᵥ Λ i *ᵥ v := by simpa only [star_trivial] using (hΛ.1 i).posSemidef.dotProduct_mulVec_nonneg v
        exact le_trans h2 (mul_le_mul_of_nonneg_right hri hnn)
    have hC_bdd : BddBelow C := ⟨1, fun _ hc => hc.1⟩
    set t : ℝ := sInf C
    have ht_ge1 : 1 ≤ t := le_csInf hC_ne fun _ hc => hc.1
    have ht_mem : t ∈ C := by
      refine ⟨ht_ge1, fun i => ⟨?_, ?_⟩⟩
      · refine loewnerLE_of_quad (hΛ.1 i).1 (real_smul_isHermitian (hΛ'.1 i).1 _) fun v => ?_
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
        have hnn : 0 ≤ v ⬝ᵥ Λ' i *ᵥ v := by simpa only [star_trivial] using (hΛ'.1 i).posSemidef.dotProduct_mulVec_nonneg v
        by_contra hlt; push Not at hlt
        by_cases h0 : v ⬝ᵥ Λ' i *ᵥ v = 0
        · obtain ⟨c, hc⟩ := hC_ne
          have hq := loewnerLE_quad (hc.2 i).1 v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul, h0, mul_zero] at hq
          rw [h0, mul_zero] at hlt
          linarith
        · have hpos : 0 < v ⬝ᵥ Λ' i *ᵥ v := lt_of_le_of_ne hnn (Ne.symm h0)
          obtain ⟨c, hc, hclt⟩ := exists_lt_of_csInf_lt hC_ne ((lt_div_iff₀ hpos).mpr hlt)
          have hq := loewnerLE_quad (hc.2 i).1 v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq
          have hle : c * (v ⬝ᵥ Λ' i *ᵥ v) < v ⬝ᵥ Λ i *ᵥ v := (lt_div_iff₀ hpos).mp hclt
          linarith
      · refine loewnerLE_of_quad (hΛ'.1 i).1 (real_smul_isHermitian (hΛ.1 i).1 _) fun v => ?_
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
        have hnn : 0 ≤ v ⬝ᵥ Λ i *ᵥ v := by simpa only [star_trivial] using (hΛ.1 i).posSemidef.dotProduct_mulVec_nonneg v
        by_contra hlt; push Not at hlt
        by_cases h0 : v ⬝ᵥ Λ i *ᵥ v = 0
        · obtain ⟨c, hc⟩ := hC_ne
          have hq := loewnerLE_quad (hc.2 i).2 v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul, h0, mul_zero] at hq
          rw [h0, mul_zero] at hlt
          linarith
        · have hpos : 0 < v ⬝ᵥ Λ i *ᵥ v := lt_of_le_of_ne hnn (Ne.symm h0)
          obtain ⟨c, hc, hclt⟩ := exists_lt_of_csInf_lt hC_ne ((lt_div_iff₀ hpos).mpr hlt)
          have hq := loewnerLE_quad (hc.2 i).2 v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq
          have hle : c * (v ⬝ᵥ Λ i *ᵥ v) < v ⬝ᵥ Λ' i *ᵥ v := (lt_div_iff₀ hpos).mp hclt
          linarith
    have ht_eq1 : t = 1 := by
      by_contra hne
      have ht_gt1 : 1 < t := lt_of_le_of_ne ht_ge1 (Ne.symm hne)
      have hex_δ : ∀ j : I, ∃ δ : ℝ, 0 < δ ∧
          loewnerLE (δ • Λ j) (α j • V j) ∧ loewnerLE (δ • Λ' j) (α j • V j) := by
        intro j
        have haV : (α j • V j).PosDef := real_posDef_smul (hV j) (hα j)
        obtain ⟨d1, hd1, h1⟩ := exists_pos_smul_loewnerLE haV (hΛ.1 j)
        obtain ⟨d2, hd2, h2⟩ := exists_pos_smul_loewnerLE haV (hΛ'.1 j)
        refine ⟨min d1 d2, lt_min hd1 hd2, ?_, ?_⟩
        · refine loewnerLE_of_quad (real_smul_isHermitian (hΛ.1 j).1 _) haV.1 fun v => ?_
          have hq := loewnerLE_quad h1 v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq ⊢
          have hnn : 0 ≤ v ⬝ᵥ Λ j *ᵥ v := by simpa only [star_trivial] using (hΛ.1 j).posSemidef.dotProduct_mulVec_nonneg v
          exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hnn) hq
        · refine loewnerLE_of_quad (real_smul_isHermitian (hΛ'.1 j).1 _) haV.1 fun v => ?_
          have hq := loewnerLE_quad h2 v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq ⊢
          have hnn : 0 ≤ v ⬝ᵥ Λ' j *ᵥ v := by simpa only [star_trivial] using (hΛ'.1 j).posSemidef.dotProduct_mulVec_nonneg v
          exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hnn) hq
      choose d hd_pos hd1 hd2 using hex_δ
      let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty d
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ => hd_pos j
      set s : ℝ := 1 + (t - 1) / (1 + δ)
      have hs_gt1 : 1 < s := by
        dsimp [s]; linarith [div_pos (sub_pos.mpr ht_gt1) (by linarith : 0 < 1 + δ)]
      have hs_lt_t : s < t := by
        dsimp [s]
        have : (t - 1) / (1 + δ) < t - 1 := by
          rw [div_lt_iff₀ (by linarith : 0 < 1 + δ)]; nlinarith
        linarith
      have hstep1 : ∀ j : I,
          loewnerLE (α j • V j + Λ j) (s • (α j • V j + Λ' j)) ∧
          loewnerLE (α j • V j + Λ' j) (s • (α j • V j + Λ j)) := by
        intro j
        have haV : (α j • V j).PosDef := real_posDef_smul (hV j) (hα j)
        have hδj : δ ≤ d j := Finset.inf'_le d (Finset.mem_univ j)
        have hs1 : s - 1 = (t - 1) / (1 + δ) := by dsimp [s]; ring
        have hts : t - s = δ * (t - 1) / (1 + δ) := by
          dsimp [s]; field_simp [(by linarith : (1 + δ) ≠ 0)]; ring
        constructor
        · refine loewnerLE_of_quad (haV.1.add (hΛ.1 j).1) (real_smul_isHermitian (haV.1.add (hΛ'.1 j).1) s) fun v => ?_
          have hL := loewnerLE_quad (ht_mem.2 j).1 v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hL
          have hVδ := loewnerLE_quad (hd2 j) v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hVδ
          have hnn : 0 ≤ v ⬝ᵥ Λ' j *ᵥ v := by simpa only [star_trivial] using (hΛ'.1 j).posSemidef.dotProduct_mulVec_nonneg v
          have hVδ' : δ * (v ⬝ᵥ Λ' j *ᵥ v) ≤ v ⬝ᵥ (α j • V j) *ᵥ v :=
            le_trans (mul_le_mul_of_nonneg_right hδj hnn) hVδ
          simp only [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul] at hVδ' ⊢
          have hdiff : s * (v ⬝ᵥ (α j • V j) *ᵥ v + v ⬝ᵥ Λ' j *ᵥ v) -
              (v ⬝ᵥ (α j • V j) *ᵥ v + v ⬝ᵥ Λ j *ᵥ v) =
              ((t - 1) / (1 + δ)) * (v ⬝ᵥ (α j • V j) *ᵥ v - δ * (v ⬝ᵥ Λ' j *ᵥ v)) +
              (t * (v ⬝ᵥ Λ' j *ᵥ v) - v ⬝ᵥ Λ j *ᵥ v) := by
            rw [show s = 1 + (t - 1) / (1 + δ) from rfl]
            field_simp [(by linarith : (1 + δ) ≠ 0)]
            ring
          have hcoef : 0 ≤ (t - 1) / (1 + δ) := div_nonneg (by linarith) (by linarith)
          linarith [mul_nonneg hcoef (sub_nonneg.mpr hVδ'), sub_nonneg.mpr hL, hdiff]
        · refine loewnerLE_of_quad (haV.1.add (hΛ'.1 j).1) (real_smul_isHermitian (haV.1.add (hΛ.1 j).1) s) fun v => ?_
          have hL := loewnerLE_quad (ht_mem.2 j).2 v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hL
          have hVδ := loewnerLE_quad (hd1 j) v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hVδ
          have hnn : 0 ≤ v ⬝ᵥ Λ j *ᵥ v := by simpa only [star_trivial] using (hΛ.1 j).posSemidef.dotProduct_mulVec_nonneg v
          have hVδ' : δ * (v ⬝ᵥ Λ j *ᵥ v) ≤ v ⬝ᵥ (α j • V j) *ᵥ v :=
            le_trans (mul_le_mul_of_nonneg_right hδj hnn) hVδ
          simp only [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul] at hVδ' ⊢
          have hdiff : s * (v ⬝ᵥ (α j • V j) *ᵥ v + v ⬝ᵥ Λ j *ᵥ v) -
              (v ⬝ᵥ (α j • V j) *ᵥ v + v ⬝ᵥ Λ' j *ᵥ v) =
              ((t - 1) / (1 + δ)) * (v ⬝ᵥ (α j • V j) *ᵥ v - δ * (v ⬝ᵥ Λ j *ᵥ v)) +
              (t * (v ⬝ᵥ Λ j *ᵥ v) - v ⬝ᵥ Λ' j *ᵥ v) := by
            rw [show s = 1 + (t - 1) / (1 + δ) from rfl]
            field_simp [(by linarith : (1 + δ) ≠ 0)]
            ring
          have hcoef : 0 ≤ (t - 1) / (1 + δ) := div_nonneg (by linarith) (by linarith)
          linarith [mul_nonneg hcoef (sub_nonneg.mpr hVδ'), sub_nonneg.mpr hL, hdiff]
      have hs_mem : s ∈ C := by
        refine ⟨hs_gt1.le, fun i => ?_⟩
        have hS1 : loewnerLE (resPrec N α V Λ' i) (s • resPrec N α V Λ i) := by
          refine loewnerLE_of_quad (hΛ'.2.1 i).1 (real_smul_isHermitian (hΛ.2.1 i).1 s) fun v => ?_
          unfold resPrec
          simp only [sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          have hA : (α j • V j + Λ j).PosDef := real_posDef_add (real_posDef_smul (hV j) (hα j)) (hΛ.1 j)
          have hB : (α j • V j + Λ' j).PosDef := real_posDef_add (real_posDef_smul (hV j) (hα j)) (hΛ'.1 j)
          have hinv := posDef_inv_loewner_le hA hB (by linarith : 0 < s) (hstep1 j).1
          have hlift := lift_loewnerLE (N j) hB.inv.1 (real_smul_isHermitian hA.inv.1 s) hinv
          have hq := loewnerLE_quad hlift v
          have hsmul_lift : lift (N j) (s • (α j • V j + Λ j)⁻¹) = s • lift (N j) (α j • V j + Λ j)⁻¹ := by
            ext k l
            change (if hk : k ∈ N j then if hl : l ∈ N j then s * (α j • V j + Λ j)⁻¹ ⟨k, hk⟩ ⟨l, hl⟩ else 0 else 0) =
              s * (if hk : k ∈ N j then if hl : l ∈ N j then (α j • V j + Λ j)⁻¹ ⟨k, hk⟩ ⟨l, hl⟩ else 0 else 0)
            split_ifs <;> ring
          rw [hsmul_lift, smul_mulVec, dotProduct_smul, smul_eq_mul] at hq
          exact hq
        have hS2 : loewnerLE (resPrec N α V Λ i) (s • resPrec N α V Λ' i) := by
          refine loewnerLE_of_quad (hΛ.2.1 i).1 (real_smul_isHermitian (hΛ'.2.1 i).1 s) fun v => ?_
          unfold resPrec
          simp only [sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          have hA : (α j • V j + Λ j).PosDef := real_posDef_add (real_posDef_smul (hV j) (hα j)) (hΛ.1 j)
          have hB : (α j • V j + Λ' j).PosDef := real_posDef_add (real_posDef_smul (hV j) (hα j)) (hΛ'.1 j)
          have hinv := posDef_inv_loewner_le hB hA (by linarith : 0 < s) (hstep1 j).2
          have hlift := lift_loewnerLE (N j) hA.inv.1 (real_smul_isHermitian hB.inv.1 s) hinv
          have hq := loewnerLE_quad hlift v
          have hsmul_lift : lift (N j) (s • (α j • V j + Λ' j)⁻¹) = s • lift (N j) (α j • V j + Λ' j)⁻¹ := by
            ext k l
            change (if hk : k ∈ N j then if hl : l ∈ N j then s * (α j • V j + Λ' j)⁻¹ ⟨k, hk⟩ ⟨l, hl⟩ else 0 else 0) =
              s * (if hk : k ∈ N j then if hl : l ∈ N j then (α j • V j + Λ' j)⁻¹ ⟨k, hk⟩ ⟨l, hl⟩ else 0 else 0)
            split_ifs <;> ring
          rw [hsmul_lift, smul_mulVec, dotProduct_smul, smul_eq_mul] at hq
          exact hq
        constructor
        · rw [hΛ.2.2 i, hΛ'.2.2 i]
          have hinv := posDef_inv_loewner_le (hΛ'.2.1 i) (hΛ.2.1 i) (by linarith : 0 < s) hS1
          have hproj := proj_loewnerLE (N i) (hΛ.2.1 i).inv.1 (real_smul_isHermitian (hΛ'.2.1 i).inv.1 s) hinv
          have hsmul_proj : proj (N i) (s • (resPrec N α V Λ' i)⁻¹) = s • proj (N i) (resPrec N α V Λ' i)⁻¹ := rfl
          rwa [hsmul_proj] at hproj
        · rw [hΛ.2.2 i, hΛ'.2.2 i]
          have hinv := posDef_inv_loewner_le (hΛ.2.1 i) (hΛ'.2.1 i) (by linarith : 0 < s) hS2
          have hproj := proj_loewnerLE (N i) (hΛ'.2.1 i).inv.1 (real_smul_isHermitian (hΛ.2.1 i).inv.1 s) hinv
          have hsmul_proj : proj (N i) (s • (resPrec N α V Λ i)⁻¹) = s • proj (N i) (resPrec N α V Λ i)⁻¹ := rfl
          rwa [hsmul_proj] at hproj
      exact absurd (csInf_le hC_bdd hs_mem) (not_le_of_gt hs_lt_t)
    funext i
    have h1 := (ht_mem.2 i).1
    have h2 := (ht_mem.2 i).2
    rw [ht_eq1, one_smul] at h1 h2
    exact loewnerLE_antisymm (hΛ.1 i).1 (hΛ'.1 i).1 h1 h2
  · funext i; exact (hI ⟨i⟩).elim

/-! ### Concrete Non-Vacuity Witness (`K = Fin 2, I = Fin 3, N i = univ, α = 1, V = I, Λ = I`) -/

private lemma real_posDef_one {n : Type*} [Fintype n] [DecidableEq n] :
    (1 : Matrix n n ℝ).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_one, fun v hv => ?_⟩
  simp only [star_trivial, one_mulVec, dotProduct]
  have hex : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
  obtain ⟨i, hi⟩ := hex
  exact lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i))

private def exN : Fin 3 → Finset (Fin 2) := fun _ => Finset.univ
private def exα : Fin 3 → ℝ := fun _ => 1
private def exV : ∀ i : Fin 3, Matrix (exN i) (exN i) ℝ := fun _ => 1
private def exΛ : ∀ i : Fin 3, Matrix (exN i) (exN i) ℝ := fun _ => 1

/-- Non-vacuity check: all hypotheses of `global_uniqueness` hold simultaneously on
`K = Fin 2, I = Fin 3, N i = univ, α i = 1, V i = I, Λ i = I`. -/
theorem example_K2_I3_valid :
    (∀ i, 0 < exα i) ∧
    (∀ i, (exV i).PosDef) ∧
    IsMR17Eq exN exα exV exΛ := by
  have hα : ∀ i, 0 < exα i := fun _ => one_pos
  have hV : ∀ i, (exV i).PosDef := fun _ => real_posDef_one
  have hres : ∀ i : Fin 3, resPrec exN exα exV exΛ i = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro i
    have hterm : ∀ j : Fin 3,
        lift (exN j) (exα j • exV j + exΛ j)⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      intro j
      have h2 : exα j • exV j + exΛ j = (2 : ℝ) • (1 : Matrix (exN j) (exN j) ℝ) := by
        unfold exα exV exΛ; rw [one_smul]
        ext a b
        change (1 : Matrix (exN j) (exN j) ℝ) a b + (1 : Matrix (exN j) (exN j) ℝ) a b =
          2 * (1 : Matrix (exN j) (exN j) ℝ) a b
        ring
      have hinv2 : ((2 : ℝ) • (1 : Matrix (exN j) (exN j) ℝ))⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (exN j) (exN j) ℝ) := by
        refine Matrix.inv_eq_right_inv ?_
        ext a b; simp [Matrix.mul_apply, Matrix.one_apply]
      rw [h2, hinv2]
      ext k l
      have hk : k ∈ exN j := Finset.mem_univ k
      have hl : l ∈ exN j := Finset.mem_univ l
      simp [lift, hk, hl, Matrix.one_apply, Subtype.ext_iff]
    unfold resPrec
    simp_rw [hterm]
    have hcard : (Finset.univ.erase i : Finset (Fin 3)).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; simp
    rw [Finset.sum_const, hcard]
    ext a b
    change (2 : ℕ) • ((1 / 2 : ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) a b) = (1 : Matrix (Fin 2) (Fin 2) ℝ) a b
    rw [nsmul_eq_mul]; push_cast; ring
  refine ⟨hα, hV, fun _ => real_posDef_one, ?_, ?_⟩
  · intro i; rw [hres i]; exact real_posDef_one
  · intro i; rw [hres i, inv_one]; ext a b
    change (1 : Matrix (exN i) (exN i) ℝ) a b = (1 : Matrix (Fin 2) (Fin 2) ℝ) a.val b.val
    by_cases h : a = b
    · subst h; simp
    · have hne : a.val ≠ b.val := fun he => h (Subtype.ext he)
      simp [h, hne]

#print axioms global_uniqueness
#print axioms example_K2_I3_valid

/-! ### Extension: Singular `V_{N(j)}` with Positive-Definite Price Impacts `Λ_i`

Formalizes the 6-step kernel/trace uniqueness proof from `STATEMENT_CHECK.md`
(Reader of statements 4, 26 December 2026) under the published *AER* standing
conditions: `V_j` positive semidefinite (may be singular, e.g., Example 1(ii)
replica assets across exchanges), `α_j > 0`, and at least 3 traders in every
asset-exchange coordinate `k ∈ K`.
-/

section SingularV

open scoped Matrix BigOperators

private lemma real_posSemidef_smul {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (c • A).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨real_smul_isHermitian hA.1 c, fun v => ?_⟩
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg hc (by simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg v)

private lemma real_posSemidef_add {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A + B).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨hA.1.add hB.1, fun v => ?_⟩
  rw [add_mulVec, dotProduct_add, star_trivial]
  have h1 : 0 ≤ v ⬝ᵥ A *ᵥ v := by simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg v
  have h2 : 0 ≤ v ⬝ᵥ B *ᵥ v := by simpa only [star_trivial] using hB.dotProduct_mulVec_nonneg v
  linarith

private lemma real_posDef_add_posSemidef {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosDef) :
    (A + B).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hA.1.add hB.1, fun v hv => ?_⟩
  rw [add_mulVec, dotProduct_add, star_trivial]
  have h1 : 0 ≤ v ⬝ᵥ A *ᵥ v := by simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg v
  have h2 : 0 < v ⬝ᵥ B *ᵥ v := by simpa only [star_trivial] using hB.dotProduct_mulVec_pos hv
  linarith

/-- For a real symmetric PSD matrix `A`, `x ⬝ᵥ A *ᵥ x = 0` implies `A *ᵥ x = 0`. -/
private lemma posSemidef_mulVec_eq_zero_of_quad_eq_zero {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) {x : n → ℝ} (hx : x ⬝ᵥ A *ᵥ x = 0) :
    A *ᵥ x = 0 := by
  have hsym : Aᵀ = A := real_isHermitian_transpose hA.1
  have horth : ∀ y : n → ℝ, y ⬝ᵥ A *ᵥ x = 0 := by
    intro y
    by_contra hne
    set b : ℝ := y ⬝ᵥ A *ᵥ x
    set a : ℝ := y ⬝ᵥ A *ᵥ y
    have ha : 0 ≤ a := by simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg y
    set c : ℝ := -b / (a + 1)
    have hq : 0 ≤ (x + c • y) ⬝ᵥ A *ᵥ (x + c • y) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (x + c • y)
    have hxy : x ⬝ᵥ A *ᵥ y = b := by
      calc x ⬝ᵥ A *ᵥ y
          = ∑ i, x i * ∑ j, A i j * y j := rfl
        _ = ∑ i, ∑ j, x i * (A i j * y j) := by simp_rw [Finset.mul_sum]
        _ = ∑ j, ∑ i, y j * (A j i * x i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            have hji : A j i = A i j := by
              have := congrFun (congrFun hsym i) j
              simpa [Matrix.transpose_apply] using this
            rw [hji]; ring
        _ = ∑ j, y j * ∑ i, A j i * x i := by simp_rw [Finset.mul_sum]
        _ = b := rfl
    have hexp : (x + c • y) ⬝ᵥ A *ᵥ (x + c • y) = 2 * c * b + c ^ 2 * a := by
      simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hx, hxy]
      dsimp only [a, b]
      ring
    rw [hexp] at hq
    have hpos_den : 0 < a + 1 := by linarith
    have hneg : 2 * c * b + c ^ 2 * a < 0 := by
      have heq : 2 * c * b + c ^ 2 * a = -(b ^ 2 * (a + 2)) / (a + 1) ^ 2 := by
        dsimp [c]; field_simp [hpos_den.ne']; ring
      rw [heq]
      have hnum : 0 < b ^ 2 * (a + 2) := mul_pos (sq_pos_of_ne_zero hne) (by linarith)
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) (sq_pos_of_pos hpos_den)
    linarith
  have h0 : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = 0 := horth (A *ᵥ x)
  funext i
  have hsum : ∑ j, (A *ᵥ x) j * (A *ᵥ x) j = 0 := h0
  have hle : (A *ᵥ x) i * (A *ᵥ x) i ≤ 0 := by
    calc (A *ᵥ x) i * (A *ᵥ x) i
        ≤ ∑ j, (A *ᵥ x) j * (A *ᵥ x) j :=
          Finset.single_le_sum (fun j _ => mul_self_nonneg ((A *ᵥ x) j)) (Finset.mem_univ i)
      _ = 0 := hsum
  exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _))

/-- If `A i ≺ t • B i` strictly on every nonzero vector for all `i`, then there exists `s < t`
with `A i ≼ s • B i` for all `i`. -/
private lemma exists_lt_smul_loewnerLE_of_strict {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]
    (N : I → Finset K) {A B : ∀ i, Matrix (N i) (N i) ℝ}
    (hA : ∀ i, (A i).PosDef) (hB : ∀ i, (B i).PosDef)
    {t : ℝ} (ht : 1 < t)
    (hstrict : ∀ i (w : N i → ℝ), w ≠ 0 → w ⬝ᵥ A i *ᵥ w < t * (w ⬝ᵥ B i *ᵥ w)) :
    ∃ s : ℝ, s < t ∧ ∀ i, loewnerLE (A i) (s • B i) := by
  have hper : ∀ i : I, ∃ s : ℝ, s < t ∧ loewnerLE (A i) (s • B i) := by
    intro i
    by_cases hne : Nonempty (N i)
    · let e := EuclideanSpace.equiv (N i) ℝ
      let S : Set (EuclideanSpace ℝ (N i)) := Metric.sphere 0 1
      have hS_comp : IsCompact S := isCompact_sphere 0 1
      have hS_ne : S.Nonempty := by
        obtain ⟨k₀⟩ := hne
        refine ⟨e.symm (Pi.single k₀ 1), ?_⟩
        simp only [S, Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
        rw [show (e.symm (Pi.single k₀ 1)).ofLp = Pi.single k₀ 1 from rfl]
        simp [Pi.single_apply]
      let f : EuclideanSpace ℝ (N i) → ℝ := fun v => (e v ⬝ᵥ A i *ᵥ e v) / (e v ⬝ᵥ B i *ᵥ e v)
      have hcont : ContinuousOn f S := by
        refine ContinuousOn.div
          (e.continuous.dotProduct (continuous_const.matrix_mulVec e.continuous)).continuousOn
          (e.continuous.dotProduct (continuous_const.matrix_mulVec e.continuous)).continuousOn ?_
        intro v hv
        have hv0 : e v ≠ 0 := by
          intro h0; have : v = 0 := e.injective (by simpa using h0)
          simp [S, this] at hv
        have hpos : 0 < e v ⬝ᵥ B i *ᵥ e v := by
          simpa only [star_trivial] using (hB i).dotProduct_mulVec_pos hv0
        exact hpos.ne'
      obtain ⟨v₀, hv₀_mem, hv₀_max⟩ := hS_comp.exists_isMaxOn hS_ne hcont
      have hv₀_ne : e v₀ ≠ 0 := by
        intro h0; have : v₀ = 0 := e.injective (by simpa using h0)
        simp [S, this] at hv₀_mem
      have hBpos₀ : 0 < e v₀ ⬝ᵥ B i *ᵥ e v₀ := by
        simpa only [star_trivial] using (hB i).dotProduct_mulVec_pos hv₀_ne
      refine ⟨f v₀, (div_lt_iff₀ hBpos₀).mpr (hstrict i (e v₀) hv₀_ne), ?_⟩
      refine loewnerLE_of_quad (hA i).1 (real_smul_isHermitian (hB i).1 _) fun w => ?_
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
      by_cases hw : w = 0
      · simp [hw]
      · have hn_pos : 0 < ‖e.symm w‖ := norm_pos_iff.mpr (by intro h0; exact hw (by simpa using congrArg e h0))
        let u : EuclideanSpace ℝ (N i) := (‖e.symm w‖)⁻¹ • e.symm w
        have hu_mem : u ∈ S := by
          simp [S, u, norm_smul, inv_mul_cancel₀ hn_pos.ne']
        have hle : f u ≤ f v₀ := hv₀_max hu_mem
        have hBu_pos : 0 < e u ⬝ᵥ B i *ᵥ e u := by
          have hu_ne : e u ≠ 0 := by
            intro h0; have : u = 0 := e.injective (by simpa using h0)
            simp [S, this] at hu_mem
          simpa only [star_trivial] using (hB i).dotProduct_mulVec_pos hu_ne
        have hquad_u : e u ⬝ᵥ A i *ᵥ e u ≤ f v₀ * (e u ⬝ᵥ B i *ᵥ e u) :=
          (div_le_iff₀ hBu_pos).mp hle
        have hscA : e u ⬝ᵥ A i *ᵥ e u = (‖e.symm w‖)⁻¹ ^ 2 * (w ⬝ᵥ A i *ᵥ w) := by
          have : e u = (‖e.symm w‖)⁻¹ • w := by simp [u]
          rw [this, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
        have hscB : e u ⬝ᵥ B i *ᵥ e u = (‖e.symm w‖)⁻¹ ^ 2 * (w ⬝ᵥ B i *ᵥ w) := by
          have : e u = (‖e.symm w‖)⁻¹ • w := by simp [u]
          rw [this, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
        rw [hscA, hscB] at hquad_u
        have hsq_pos : 0 < (‖e.symm w‖)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hn_pos)
        nlinarith
    · refine ⟨1, ht, ?_⟩
      refine loewnerLE_of_quad (hA i).1 (real_smul_isHermitian (hB i).1 _) fun w => ?_
      have hw : w = 0 := funext fun k => (hne ⟨k⟩).elim
      simp [hw]
  by_cases hI : Nonempty I
  · choose s hs_lt hs_le using hper
    let smax : ℝ := Finset.univ.sup' Finset.univ_nonempty s
    refine ⟨smax, (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ => hs_lt i, fun i => ?_⟩
    refine loewnerLE_of_quad (hA i).1 (real_smul_isHermitian (hB i).1 _) fun w => ?_
    have hq := loewnerLE_quad (hs_le i) w
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq ⊢
    have hnn : 0 ≤ w ⬝ᵥ B i *ᵥ w := by simpa only [star_trivial] using (hB i).posSemidef.dotProduct_mulVec_nonneg w
    exact le_trans hq (mul_le_mul_of_nonneg_right (Finset.le_sup' s (Finset.mem_univ i)) hnn)
  · refine ⟨1, ht, fun i => (hI ⟨i⟩).elim⟩

section VecLift

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Restriction of a vector on `K` to the subset `s`. -/
private def restrictVec (s : Finset K) (u : K → ℝ) : s → ℝ := fun k => u k.val

/-- Zero-padded lift of a vector on `s` to `K`. -/
private def liftVec (s : Finset K) (w : s → ℝ) : K → ℝ :=
  fun k => if hk : k ∈ s then w ⟨k, hk⟩ else 0

private def restrictVecLin (s : Finset K) : (K → ℝ) →ₗ[ℝ] (s → ℝ) where
  toFun := restrictVec s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def liftVecLin (s : Finset K) : (s → ℝ) →ₗ[ℝ] (K → ℝ) where
  toFun := liftVec s
  map_add' u v := by
    funext k; dsimp [liftVec]; split_ifs <;> simp
  map_smul' c u := by
    funext k; dsimp [liftVec]; split_ifs <;> simp

private lemma restrictVec_liftVec (s : Finset K) (w : s → ℝ) :
    restrictVec s (liftVec s w) = w := by
  funext ⟨k, hk⟩
  simp [restrictVec, liftVec, hk]

private lemma liftVec_injective (s : Finset K) : Function.Injective (liftVec s) := by
  intro u v h
  have := congrArg (restrictVec s) h
  simpa only [restrictVec_liftVec] using this

private lemma dotProduct_liftVec_left (s : Finset K) (w : s → ℝ) (u : K → ℝ) :
    liftVec s w ⬝ᵥ u = w ⬝ᵥ restrictVec s u := by
  simp only [dotProduct, liftVec, restrictVec]
  calc ∑ k : K, (if hk : k ∈ s then w ⟨k, hk⟩ else 0) * u k
      = ∑ k ∈ s, (if hk : k ∈ s then w ⟨k, hk⟩ else 0) * u k := by
          symm
          refine Finset.sum_subset (Finset.subset_univ s) fun k _ hk => ?_
          simp [hk]
    _ = ∑ k : s, w k * u k.val := by
          rw [← Finset.sum_attach s (fun k => (if hk : k ∈ s then w ⟨k, hk⟩ else 0) * u k)]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [k.property]

private lemma lift_mulVec (s : Finset K) (A : Matrix s s ℝ) (u : K → ℝ) :
    lift s A *ᵥ u = liftVec s (A *ᵥ restrictVec s u) := by
  funext k
  by_cases hk : k ∈ s
  · simp only [mulVec, dotProduct, lift, liftVec, restrictVec, hk, ↓reduceDIte]
    calc ∑ l : K, (if hl : l ∈ s then A ⟨k, hk⟩ ⟨l, hl⟩ else 0) * u l
        = ∑ l ∈ s, (if hl : l ∈ s then A ⟨k, hk⟩ ⟨l, hl⟩ else 0) * u l := by
            symm
            refine Finset.sum_subset (Finset.subset_univ s) fun l _ hl => ?_
            simp [hl]
      _ = ∑ l : s, A ⟨k, hk⟩ l * u l.val := by
            rw [← Finset.sum_attach s (fun l => (if hl : l ∈ s then A ⟨k, hk⟩ ⟨l, hl⟩ else 0) * u l)]
            refine Finset.sum_congr rfl fun l _ => ?_
            simp [l.property]
  · simp [mulVec, dotProduct, lift, liftVec, hk]

private lemma dotProduct_lift_mulVec (s : Finset K) (A : Matrix s s ℝ) (u : K → ℝ) :
    u ⬝ᵥ lift s A *ᵥ u = restrictVec s u ⬝ᵥ A *ᵥ restrictVec s u := by
  rw [lift_mulVec, dotProduct_comm, dotProduct_liftVec_left, dotProduct_comm]

private lemma proj_mulVec (s : Finset K) (B : Matrix K K ℝ) (w : s → ℝ) :
    proj s B *ᵥ w = restrictVec s (B *ᵥ liftVec s w) := by
  funext k
  simp only [mulVec, dotProduct, proj, restrictVec, liftVec]
  symm
  calc ∑ l : K, B k.val l * (if hl : l ∈ s then w ⟨l, hl⟩ else 0)
      = ∑ l ∈ s, B k.val l * (if hl : l ∈ s then w ⟨l, hl⟩ else 0) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ s) fun l _ hl => ?_
          simp [hl]
    _ = ∑ l : s, B k.val l.val * w l := by
          rw [← Finset.sum_attach s (fun l => B k.val l * (if hl : l ∈ s then w ⟨l, hl⟩ else 0))]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp [l.property]

end VecLift

/-- If `T : U →ₗ[ℝ] U` has range contained in `Z` and acts as `(1/2) • id` on `Z`,
then its trace equals `(1/2) * finrank ℝ Z`. -/
private lemma trace_eq_half_finrank_of_range_le {U : Type*} [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U] (T : U →ₗ[ℝ] U) (Z : Submodule ℝ U)
    (hrange : LinearMap.range T ≤ Z)
    (hact : ∀ z ∈ Z, T z = (1 / 2 : ℝ) • z) :
    LinearMap.trace ℝ U T = (1 / 2 : ℝ) * (Module.finrank ℝ Z : ℝ) := by
  obtain ⟨Z', hcomp⟩ := Submodule.exists_isCompl Z
  let e : (↥Z × ↥Z') ≃ₗ[ℝ] U := Submodule.prodEquivOfIsCompl Z Z' hcomp
  let S : (↥Z × ↥Z') →ₗ[ℝ] (↥Z × ↥Z') := e.symm.toLinearMap.comp (T.comp e.toLinearMap)
  have htr_eq : LinearMap.trace ℝ U T = LinearMap.trace ℝ (↥Z × ↥Z') S :=
    (LinearMap.trace_conj' T e.symm).symm
  rw [htr_eq]
  let bZ : Module.Basis (Fin (Module.finrank ℝ Z)) ℝ Z := Module.finBasis ℝ Z
  let bZ' : Module.Basis (Fin (Module.finrank ℝ Z')) ℝ Z' := Module.finBasis ℝ Z'
  let b : Module.Basis (Fin (Module.finrank ℝ Z) ⊕ Fin (Module.finrank ℝ Z')) ℝ (↥Z × ↥Z') := bZ.prod bZ'
  rw [LinearMap.trace_eq_matrix_trace ℝ b S]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  have hL : ∀ i, LinearMap.toMatrix b b S (Sum.inl i) (Sum.inl i) = (1 / 2 : ℝ) := by
    intro i
    have hev : S (b (Sum.inl i)) = (1 / 2 : ℝ) • b (Sum.inl i) := by
      have hb_inl : b (Sum.inl i) = (bZ i, (0 : Z')) := by simp [b]
      rw [hb_inl]
      change e.symm (T (e (bZ i, 0))) = (1 / 2 : ℝ) • (bZ i, 0)
      have he1 : e (bZ i, 0) = (bZ i : U) := by simp [e]
      rw [he1, hact (bZ i : U) (bZ i).property]
      rw [map_smul]
      congr 1
      exact e.symm_apply_eq.mpr he1.symm
    rw [LinearMap.toMatrix_apply, hev, map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self,
      Finsupp.single_eq_same, mul_one]
  have hR : ∀ j, LinearMap.toMatrix b b S (Sum.inr j) (Sum.inr j) = 0 := by
    intro j
    have hb_inr : b (Sum.inr j) = ((0 : Z), bZ' j) := by simp [b]
    have hmem : T (e (0, bZ' j)) ∈ Z := hrange ⟨e (0, bZ' j), rfl⟩
    have hS : S (b (Sum.inr j)) = (⟨T (e (0, bZ' j)), hmem⟩, (0 : Z')) := by
      rw [hb_inr]
      change e.symm (T (e (0, bZ' j))) = (⟨T (e (0, bZ' j)), hmem⟩, (0 : Z'))
      exact e.symm_apply_eq.mpr (by simp [e])
    rw [LinearMap.toMatrix_apply, hS]
    change (bZ.prod bZ').repr (⟨T (e (0, bZ' j)), hmem⟩, (0 : Z')) (Sum.inr j) = 0
    simp [Module.Basis.prod_repr_inr]
  simp_rw [hL, hR]
  simp [mul_comm]

/-- For any subspace `P ≤ (K → ℝ)` over a finite index set `K`, there exists a subset `J : Finset K`
of cardinality `finrank ℝ P` whose coordinate functionals are linearly independent on `P`. -/
private lemma exists_pivot_coords {K : Type*} [Fintype K] [DecidableEq K]
    (P : Submodule ℝ (K → ℝ)) :
    ∃ J : Finset K, J.card = Module.finrank ℝ P ∧
      LinearIndependent ℝ (fun k : J => (LinearMap.proj (R := ℝ) k.val).comp P.subtype) := by
  let eval : K → Module.Dual ℝ P := fun k => (LinearMap.proj (R := ℝ) k).comp P.subtype
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range eval) := by
    intro φ _
    have hsurj : Function.Surjective P.subtype.dualMap :=
      LinearMap.dualMap_surjective_of_injective (Submodule.subtype_injective P)
    obtain ⟨ψ, rfl⟩ := hsurj φ
    let bstd : Module.Basis K ℝ (K → ℝ) := Pi.basisFun ℝ K
    have hψ_eq : ψ = ∑ k : K, ψ (bstd k) • (LinearMap.proj (R := ℝ) k) := by
      refine LinearMap.ext fun v => ?_
      have hv : v = ∑ k : K, v k • bstd k := by
        funext j; simp [bstd, Pi.basisFun_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      simp [map_sum, map_smul, mul_comm]
    rw [hψ_eq, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℝ (Set.range eval)
  rw [← hs_span] at hspan
  have hs_fin : s.Finite := (Set.finite_range eval).subset hs_sub
  letI : Fintype s := hs_fin.fintype
  choose idx hidx using fun (x : s) => hs_sub x.property
  let J : Finset K := hs_fin.toFinset.attach.image (fun x => idx ⟨x.val, hs_fin.mem_toFinset.mp x.property⟩)
  have hidx_inj : Function.Injective (fun x : {y // y ∈ hs_fin.toFinset} => idx ⟨x.val, hs_fin.mem_toFinset.mp x.property⟩) := by
    intro a b hab
    dsimp only at hab
    have h1 := hidx ⟨a.val, hs_fin.mem_toFinset.mp a.property⟩
    have h2 := hidx ⟨b.val, hs_fin.mem_toFinset.mp b.property⟩
    exact Subtype.ext (by rw [← h1, ← h2, hab])
  have hJ_card : J.card = Module.finrank ℝ P := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_attach]
    let bDual : Module.Basis s ℝ (Module.Dual ℝ P) :=
      Module.Basis.mk hs_li (by simpa only [Subtype.range_coe_subtype, Set.setOf_mem_eq] using hspan)
    have hcard_s : Fintype.card s = Module.finrank ℝ (Module.Dual ℝ P) :=
      (Module.finrank_eq_card_basis bDual).symm
    have hdual_eq : Module.finrank ℝ (Module.Dual ℝ P) = Module.finrank ℝ P :=
      Subspace.dual_finrank_eq
    have hfin_eq : hs_fin.toFinset.card = Fintype.card s := by
      have : Fintype.card {x // x ∈ hs_fin.toFinset} = hs_fin.toFinset.card := Fintype.card_coe _
      rw [← this]
      exact Fintype.card_congr
        { toFun := fun x => ⟨x.val, hs_fin.mem_toFinset.mp x.property⟩
          invFun := fun x => ⟨x.val, hs_fin.mem_toFinset.mpr x.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hfin_eq, hcard_s, hdual_eq]
  have hJ_li : LinearIndependent ℝ (fun k : J => eval k.val) := by
    let g : J → s := fun k =>
      let hmem := Finset.mem_image.mp k.property
      ⟨(Classical.choose hmem).val, hs_fin.mem_toFinset.mp (Classical.choose hmem).property⟩
    have hg_inj : Function.Injective g := by
      intro a b hab
      have ha := Classical.choose_spec (Finset.mem_image.mp a.property)
      have hb := Classical.choose_spec (Finset.mem_image.mp b.property)
      have hval : (Classical.choose (Finset.mem_image.mp a.property)).val =
          (Classical.choose (Finset.mem_image.mp b.property)).val := by
        simpa only [g] using congrArg Subtype.val hab
      have hsub : Classical.choose (Finset.mem_image.mp a.property) =
          Classical.choose (Finset.mem_image.mp b.property) := Subtype.ext hval
      exact Subtype.ext (by rw [← ha.2, ← hb.2, hsub])
    have heq_fn : (fun k : J => eval k.val) = (fun x : s => x.val) ∘ g := by
      funext k
      have hk := Classical.choose_spec (Finset.mem_image.mp k.property)
      have hi := hidx ⟨(Classical.choose (Finset.mem_image.mp k.property)).val,
        hs_fin.mem_toFinset.mp (Classical.choose (Finset.mem_image.mp k.property)).property⟩
      rw [Function.comp_apply, ← hk.2]
      exact hi
    rw [heq_fn]
    exact hs_li.comp g hg_inj
  exact ⟨J, hJ_card, hJ_li⟩

/-- **Global uniqueness for singular `V_{N(j)}` with positive-definite price impacts `Λ_i`.**
Malamud & Rostek (*AER* 107(11), 2017, p. 3335, fn. 18, eq. (15)):
for any finite trader set `I`, finite asset-exchange coordinate set `K`, participation map
`N : I → Finset K` with at least three traders on every coordinate `k ∈ K`, positive risk
aversions `α_j > 0`, and positive-semidefinite (possibly singular) covariance matrices `V_{N(j)} ≽ 0`,
equation (15) has at most one solution with all `Λ_i` positive definite. -/
theorem global_uniqueness_singular_V {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K]
    (N : I → Finset K) (α : I → ℝ) (V : ∀ i, Matrix (N i) (N i) ℝ)
    (hα : ∀ i, 0 < α i) (hV : ∀ i, (V i).PosSemidef)
    (hdeg : ∀ k : K, 3 ≤ (Finset.univ.filter fun j : I => k ∈ N j).card)
    {Λ Λ' : ∀ i, Matrix (N i) (N i) ℝ}
    (hΛ : IsMR17Eq N α V Λ) (hΛ' : IsMR17Eq N α V Λ') :
    Λ = Λ' := by
  by_cases hI : Nonempty I
  · let C : Set ℝ := { r : ℝ | 1 ≤ r ∧ ∀ j : I,
        loewnerLE (Λ j) (r • Λ' j) ∧ loewnerLE (Λ' j) (r • Λ j) }
    have hC_ne : C.Nonempty := by
      have hex : ∀ j : I, ∃ r : ℝ, 1 ≤ r ∧
          loewnerLE (Λ j) (r • Λ' j) ∧ loewnerLE (Λ' j) (r • Λ j) := by
        intro j
        obtain ⟨d1, hd1, h1⟩ := exists_pos_smul_loewnerLE (hΛ'.1 j) (hΛ.1 j)
        obtain ⟨d2, hd2, h2⟩ := exists_pos_smul_loewnerLE (hΛ.1 j) (hΛ'.1 j)
        let r : ℝ := max 1 (max d1⁻¹ d2⁻¹)
        have hr1 : d1⁻¹ ≤ r := le_trans (le_max_left _ _) (le_max_right _ _)
        have hr2 : d2⁻¹ ≤ r := le_trans (le_max_right _ _) (le_max_right _ _)
        refine ⟨r, le_max_left _ _, ?_, ?_⟩
        · refine loewnerLE_of_quad (hΛ.1 j).1 (real_smul_isHermitian (hΛ'.1 j).1 r) fun v => ?_
          have hq := loewnerLE_quad h1 v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq ⊢
          have hnn : 0 ≤ v ⬝ᵥ Λ' j *ᵥ v := by simpa only [star_trivial] using (hΛ'.1 j).posSemidef.dotProduct_mulVec_nonneg v
          have hle1 : v ⬝ᵥ Λ j *ᵥ v ≤ d1⁻¹ * (v ⬝ᵥ Λ' j *ᵥ v) := by
            have := mul_le_mul_of_nonneg_left hq (inv_pos.mpr hd1).le
            rwa [← mul_assoc, inv_mul_cancel₀ hd1.ne', one_mul] at this
          exact le_trans hle1 (mul_le_mul_of_nonneg_right hr1 hnn)
        · refine loewnerLE_of_quad (hΛ'.1 j).1 (real_smul_isHermitian (hΛ.1 j).1 r) fun v => ?_
          have hq := loewnerLE_quad h2 v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq ⊢
          have hnn : 0 ≤ v ⬝ᵥ Λ j *ᵥ v := by simpa only [star_trivial] using (hΛ.1 j).posSemidef.dotProduct_mulVec_nonneg v
          have hle2 : v ⬝ᵥ Λ' j *ᵥ v ≤ d2⁻¹ * (v ⬝ᵥ Λ j *ᵥ v) := by
            have := mul_le_mul_of_nonneg_left hq (inv_pos.mpr hd2).le
            rwa [← mul_assoc, inv_mul_cancel₀ hd2.ne', one_mul] at this
          exact le_trans hle2 (mul_le_mul_of_nonneg_right hr2 hnn)
      choose r hr_ge hr1 hr2 using hex
      let R : ℝ := Finset.univ.sup' Finset.univ_nonempty r
      refine ⟨R, le_trans (hr_ge hI.some) (Finset.le_sup' r (Finset.mem_univ hI.some)), fun i => ⟨?_, ?_⟩⟩
      · have hri : r i ≤ R := Finset.le_sup' r (Finset.mem_univ i)
        refine loewnerLE_of_quad (hΛ.1 i).1 (real_smul_isHermitian (hΛ'.1 i).1 R) fun v => ?_
        have h1 := loewnerLE_quad (hr1 i) v
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 ⊢
        have hnn : 0 ≤ v ⬝ᵥ Λ' i *ᵥ v := by simpa only [star_trivial] using (hΛ'.1 i).posSemidef.dotProduct_mulVec_nonneg v
        exact le_trans h1 (mul_le_mul_of_nonneg_right hri hnn)
      · have hri : r i ≤ R := Finset.le_sup' r (Finset.mem_univ i)
        refine loewnerLE_of_quad (hΛ'.1 i).1 (real_smul_isHermitian (hΛ.1 i).1 R) fun v => ?_
        have h2 := loewnerLE_quad (hr2 i) v
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h2 ⊢
        have hnn : 0 ≤ v ⬝ᵥ Λ i *ᵥ v := by simpa only [star_trivial] using (hΛ.1 i).posSemidef.dotProduct_mulVec_nonneg v
        exact le_trans h2 (mul_le_mul_of_nonneg_right hri hnn)
    have hC_bdd : BddBelow C := ⟨1, fun _ hc => hc.1⟩
    set t : ℝ := sInf C
    have ht_ge1 : 1 ≤ t := le_csInf hC_ne fun _ hc => hc.1
    have ht_mem : t ∈ C := by
      refine ⟨ht_ge1, fun i => ⟨?_, ?_⟩⟩
      · refine loewnerLE_of_quad (hΛ.1 i).1 (real_smul_isHermitian (hΛ'.1 i).1 t) fun v => ?_
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
        have hnn : 0 ≤ v ⬝ᵥ Λ' i *ᵥ v := by simpa only [star_trivial] using (hΛ'.1 i).posSemidef.dotProduct_mulVec_nonneg v
        by_contra hlt; push Not at hlt
        by_cases h0 : v ⬝ᵥ Λ' i *ᵥ v = 0
        · obtain ⟨c, hc⟩ := hC_ne
          have hq := loewnerLE_quad (hc.2 i).1 v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul, h0, mul_zero] at hq
          rw [h0, mul_zero] at hlt
          linarith
        · have hpos : 0 < v ⬝ᵥ Λ' i *ᵥ v := lt_of_le_of_ne hnn (Ne.symm h0)
          obtain ⟨c, hc, hclt⟩ := exists_lt_of_csInf_lt hC_ne ((lt_div_iff₀ hpos).mpr hlt)
          have hq := loewnerLE_quad (hc.2 i).1 v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq
          have hle : c * (v ⬝ᵥ Λ' i *ᵥ v) < v ⬝ᵥ Λ i *ᵥ v := (lt_div_iff₀ hpos).mp hclt
          linarith
      · refine loewnerLE_of_quad (hΛ'.1 i).1 (real_smul_isHermitian (hΛ.1 i).1 t) fun v => ?_
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
        have hnn : 0 ≤ v ⬝ᵥ Λ i *ᵥ v := by simpa only [star_trivial] using (hΛ.1 i).posSemidef.dotProduct_mulVec_nonneg v
        by_contra hlt; push Not at hlt
        by_cases h0 : v ⬝ᵥ Λ i *ᵥ v = 0
        · obtain ⟨c, hc⟩ := hC_ne
          have hq := loewnerLE_quad (hc.2 i).2 v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul, h0, mul_zero] at hq
          rw [h0, mul_zero] at hlt
          linarith
        · have hpos : 0 < v ⬝ᵥ Λ i *ᵥ v := lt_of_le_of_ne hnn (Ne.symm h0)
          obtain ⟨c, hc, hclt⟩ := exists_lt_of_csInf_lt hC_ne ((lt_div_iff₀ hpos).mpr hlt)
          have hq := loewnerLE_quad (hc.2 i).2 v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq
          have hle : c * (v ⬝ᵥ Λ i *ᵥ v) < v ⬝ᵥ Λ' i *ᵥ v := (lt_div_iff₀ hpos).mp hclt
          linarith
    have ht_eq1 : t = 1 := by
      by_contra hne
      have ht_gt1 : 1 < t := lt_of_le_of_ne ht_ge1 (Ne.symm hne)
      -- Core contradiction helper: assume a tight direction exists with Λ ≤ t Λ'
      have hcontra : ∀ (L L' : ∀ i, Matrix (N i) (N i) ℝ),
          IsMR17Eq N α V L → IsMR17Eq N α V L' →
          (∀ j : I, loewnerLE (L j) (t • L' j)) →
          (∃ i₀ : I, ∃ w₀ : N i₀ → ℝ, w₀ ≠ 0 ∧ w₀ ⬝ᵥ L i₀ *ᵥ w₀ = t * (w₀ ⬝ᵥ L' i₀ *ᵥ w₀)) →
          False := by
        intro L L' hL hL' htle ⟨i₀, w₀, hw₀_ne, hw₀_eq⟩
        let M : ∀ j, Matrix (N j) (N j) ℝ := fun j => α j • V j + L j
        let M' : ∀ j, Matrix (N j) (N j) ℝ := fun j => α j • V j + L' j
        let X : ∀ j, Matrix (N j) (N j) ℝ := fun j => (M j)⁻¹
        let X' : ∀ j, Matrix (N j) (N j) ℝ := fun j => (M' j)⁻¹
        have hM_pd : ∀ j, (M j).PosDef := fun j =>
          real_posDef_add_posSemidef (real_posSemidef_smul (hV j) (hα j).le) (hL.1 j)
        have hM'_pd : ∀ j, (M' j).PosDef := fun j =>
          real_posDef_add_posSemidef (real_posSemidef_smul (hV j) (hα j).le) (hL'.1 j)
        let S : Matrix K K ℝ := ∑ j : I, lift (N j) (X j)
        have hS_eq : ∀ i : I, S = resPrec N α V L i + lift (N i) (X i) := fun i => by
          unfold S resPrec
          exact (Finset.sum_erase_add Finset.univ (fun j => lift (N j) (X j)) (Finset.mem_univ i)).symm
        have hS_pd : S.PosDef := by
          rw [hS_eq i₀, add_comm]
          have hlift_psd : (lift (N i₀) (X i₀)).PosSemidef := by
            rw [posSemidef_iff_dotProduct_mulVec]
            refine ⟨lift_isHermitian (N i₀) (hM_pd i₀).inv.1, fun u => ?_⟩
            simpa only [star_trivial, dotProduct_lift_mulVec] using
              (hM_pd i₀).inv.posSemidef.dotProduct_mulVec_nonneg (restrictVec (N i₀) u)
          exact real_posDef_add_posSemidef hlift_psd (hL.2.1 i₀)
        -- Step 1: M_j ≤ t M'_j, so t⁻¹ X'_j ≤ X_j
        have hX_le : ∀ j : I, loewnerLE (t⁻¹ • X' j) (X j) := by
          intro j
          have hM_le : loewnerLE (M j) (t • M' j) := by
            refine loewnerLE_of_quad (hM_pd j).1 (real_smul_isHermitian (hM'_pd j).1 t) fun v => ?_
            have hq := loewnerLE_quad (htle j) v
            rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq
            have hVn : 0 ≤ v ⬝ᵥ V j *ᵥ v := by simpa only [star_trivial] using (hV j).dotProduct_mulVec_nonneg v
            have hαV : 0 ≤ α j * (v ⬝ᵥ V j *ᵥ v) := mul_nonneg (hα j).le hVn
            simp only [M, M', add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
            nlinarith
          have hinv := posDef_inv_loewner_le (hM_pd j) (hM'_pd j) (by linarith : 0 < t) hM_le
          refine loewnerLE_of_quad (real_smul_isHermitian (hM'_pd j).inv.1 t⁻¹) (hM_pd j).inv.1 fun v => ?_
          have hq := loewnerLE_quad hinv v
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq ⊢
          have := mul_le_mul_of_nonneg_left hq (inv_pos.mpr (by linarith : 0 < t)).le
          rwa [← mul_assoc, inv_mul_cancel₀ (by linarith : t ≠ 0), one_mul] at this
        have hSmin_le : ∀ i : I, loewnerLE (t⁻¹ • resPrec N α V L' i) (resPrec N α V L i) := by
          intro i
          refine loewnerLE_of_quad (real_smul_isHermitian (hL'.2.1 i).1 t⁻¹) (hL.2.1 i).1 fun u => ?_
          unfold resPrec
          simp only [smul_mulVec, dotProduct_smul, smul_eq_mul, sum_mulVec, dotProduct_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          have hq := loewnerLE_quad (hX_le j) (restrictVec (N j) u)
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq
          simpa only [dotProduct_lift_mulVec] using hq
        have hSmin_inv_le : ∀ i : I, loewnerLE (resPrec N α V L i)⁻¹ (t • (resPrec N α V L' i)⁻¹) := by
          intro i
          have h1 : loewnerLE (resPrec N α V L' i) (t • resPrec N α V L i) := by
            refine loewnerLE_of_quad (hL'.2.1 i).1 (real_smul_isHermitian (hL.2.1 i).1 t) fun u => ?_
            have hq := loewnerLE_quad (hSmin_le i) u
            rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq ⊢
            have := mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ t)
            rwa [← mul_assoc, mul_inv_cancel₀ (by linarith : t ≠ 0), one_mul] at this
          exact posDef_inv_loewner_le (hL'.2.1 i) (hL.2.1 i) (by linarith : 0 < t) h1
        -- Kernel subspaces W_j = ker(t L'_j - L_j) ∩ ker(V_j)
        let W : ∀ j : I, Submodule ℝ (N j → ℝ) := fun j =>
          { carrier := { w | (t • L' j - L j) *ᵥ w = 0 ∧ V j *ᵥ w = 0 }
            add_mem' := fun ha hb => ⟨by rw [mulVec_add, ha.1, hb.1, add_zero],
              by rw [mulVec_add, ha.2, hb.2, add_zero]⟩
            zero_mem' := ⟨mulVec_zero _, mulVec_zero _⟩
            smul_mem' := fun c _ ha => ⟨by rw [mulVec_smul, ha.1, smul_zero],
              by rw [mulVec_smul, ha.2, smul_zero]⟩ }
        -- Steps 1 & 2 for ANY tight pair (i, w)
        have hstep12 : ∀ (i : I) (w : N i → ℝ),
            w ⬝ᵥ L i *ᵥ w = t * (w ⬝ᵥ L' i *ᵥ w) →
            let u := (resPrec N α V L i)⁻¹ *ᵥ liftVec (N i) w
            ∀ j ∈ Finset.univ.erase i, X j *ᵥ restrictVec (N j) u ∈ W j := by
          intro i w hweq u j hj
          have hdiff_psd : (t • (resPrec N α V L' i)⁻¹ - (resPrec N α V L i)⁻¹).PosSemidef := hSmin_inv_le i
          have hquad_ew : liftVec (N i) w ⬝ᵥ (t • (resPrec N α V L' i)⁻¹ - (resPrec N α V L i)⁻¹) *ᵥ liftVec (N i) w = 0 := by
            rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
            have h1 : liftVec (N i) w ⬝ᵥ (resPrec N α V L i)⁻¹ *ᵥ liftVec (N i) w = w ⬝ᵥ L i *ᵥ w := by
              rw [hL.2.2 i, dotProduct_liftVec_left, proj_mulVec]
            have h2 : liftVec (N i) w ⬝ᵥ (resPrec N α V L' i)⁻¹ *ᵥ liftVec (N i) w = w ⬝ᵥ L' i *ᵥ w := by
              rw [hL'.2.2 i, dotProduct_liftVec_left, proj_mulVec]
            rw [h1, h2, hweq, sub_self]
          have hker_u := posSemidef_mulVec_eq_zero_of_quad_eq_zero hdiff_psd hquad_ew
          rw [sub_mulVec, smul_mulVec, sub_eq_zero] at hker_u
          have hu_eq : u = t • ((resPrec N α V L' i)⁻¹ *ᵥ liftVec (N i) w) := hker_u.symm
          have hSu : resPrec N α V L i *ᵥ u = liftVec (N i) w := by
            dsimp [u]
            rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hL.2.1 i).isUnit), one_mulVec]
          have hS'u : t⁻¹ • (resPrec N α V L' i *ᵥ u) = liftVec (N i) w := by
            rw [hu_eq, mulVec_smul, mulVec_mulVec,
              Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hL'.2.1 i).isUnit),
              one_mulVec, smul_smul, inv_mul_cancel₀ (by linarith : t ≠ 0), one_smul]
          have hu_quad : u ⬝ᵥ (resPrec N α V L i - t⁻¹ • resPrec N α V L' i) *ᵥ u = 0 := by
            rw [sub_mulVec, dotProduct_sub, smul_mulVec, hSu, hS'u, sub_self]
          have hsum_eq : ∑ l ∈ Finset.univ.erase i,
              restrictVec (N l) u ⬝ᵥ (X l - t⁻¹ • X' l) *ᵥ restrictVec (N l) u = 0 := by
            have : u ⬝ᵥ (resPrec N α V L i - t⁻¹ • resPrec N α V L' i) *ᵥ u =
                ∑ l ∈ Finset.univ.erase i,
                  restrictVec (N l) u ⬝ᵥ (X l - t⁻¹ • X' l) *ᵥ restrictVec (N l) u := by
              rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
              unfold resPrec
              simp only [sum_mulVec, dotProduct_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun l _ => ?_
              simp only [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
                dotProduct_lift_mulVec, M, M', X, X']
            exact this.symm.trans hu_quad
          have hterm_nn : ∀ l ∈ Finset.univ.erase i,
              0 ≤ restrictVec (N l) u ⬝ᵥ (X l - t⁻¹ • X' l) *ᵥ restrictVec (N l) u := fun l _ =>
            by simpa only [star_trivial] using (hX_le l).dotProduct_mulVec_nonneg (restrictVec (N l) u)
          have hj_zero : restrictVec (N j) u ⬝ᵥ (X j - t⁻¹ • X' j) *ᵥ restrictVec (N j) u = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_eq j hj
          have hker_j := posSemidef_mulVec_eq_zero_of_quad_eq_zero (hX_le j) hj_zero
          rw [sub_mulVec, smul_mulVec, sub_eq_zero] at hker_j
          -- Step 2: q = X_j u_j = t⁻¹ X'_j u_j => M_j q = t M'_j q
          set q : N j → ℝ := X j *ᵥ restrictVec (N j) u
          have hMq : M j *ᵥ q = restrictVec (N j) u := by
            dsimp [q, X]
            rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hM_pd j).isUnit), one_mulVec]
          have hM'q : t • (M' j *ᵥ q) = restrictVec (N j) u := by
            have hq_eq : q = t⁻¹ • (X' j *ᵥ restrictVec (N j) u) := hker_j
            rw [hq_eq, mulVec_smul, mulVec_mulVec,
              Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hM'_pd j).isUnit),
              one_mulVec, smul_smul, mul_inv_cancel₀ (by linarith : t ≠ 0), one_smul]
          have heq_M : (L j - t • L' j) *ᵥ q = ((t - 1) * α j) • (V j *ᵥ q) := by
            have h12 : M j *ᵥ q = t • (M' j *ᵥ q) := hMq.trans hM'q.symm
            simp only [M, M', add_mulVec, smul_mulVec, smul_add, smul_smul] at h12
            funext k
            have hk := congrFun h12 k
            simp only [sub_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hk ⊢
            linarith
          have hq_lhs_le : q ⬝ᵥ (L j - t • L' j) *ᵥ q ≤ 0 := by
            have : 0 ≤ q ⬝ᵥ (t • L' j - L j) *ᵥ q := by
              simpa only [star_trivial] using (htle j).dotProduct_mulVec_nonneg q
            rw [show L j - t • L' j = -(t • L' j - L j) by abel, neg_mulVec, dotProduct_neg]
            linarith
          have hq_rhs_ge : 0 ≤ ((t - 1) * α j) * (q ⬝ᵥ V j *ᵥ q) :=
            mul_nonneg (mul_nonneg (by linarith) (hα j).le)
              (by simpa only [star_trivial] using (hV j).dotProduct_mulVec_nonneg q)
          have hq_eq_dot : q ⬝ᵥ (L j - t • L' j) *ᵥ q = ((t - 1) * α j) * (q ⬝ᵥ V j *ᵥ q) := by
            rw [heq_M, dotProduct_smul, smul_eq_mul]
          have hVq_quad : q ⬝ᵥ V j *ᵥ q = 0 := by
            have hprod0 : ((t - 1) * α j) * (q ⬝ᵥ V j *ᵥ q) = 0 := by linarith
            exact (mul_eq_zero.mp hprod0).resolve_left (mul_pos (by linarith) (hα j)).ne'
          have hLq_quad : q ⬝ᵥ (t • L' j - L j) *ᵥ q = 0 := by
            have : q ⬝ᵥ (L j - t • L' j) *ᵥ q = 0 := by linarith
            rw [show L j - t • L' j = -(t • L' j - L j) by abel, neg_mulVec, dotProduct_neg] at this
            linarith
          exact ⟨posSemidef_mulVec_eq_zero_of_quad_eq_zero (htle j) hLq_quad,
            posSemidef_mulVec_eq_zero_of_quad_eq_zero (hV j) hVq_quad⟩
        -- Define B_j = E_j X_j E_jᵀ S⁻¹ as linear map on K → ℝ
        let B : ∀ j : I, (K → ℝ) →ₗ[ℝ] (K → ℝ) := fun j =>
          (lift (N j) (X j) * S⁻¹).mulVecLin
        -- Step 3: For any i and w ∈ W i, B j (E_i w) ∈ E_j W_j for ALL j, and B i (E_i w) = (1/2) E_i w
        have hstep3 : ∀ (i : I) (w : N i → ℝ), w ∈ W i →
            (∀ j : I, B j (liftVec (N i) w) ∈ Submodule.map (liftVecLin (N j)) (W j)) ∧
            B i (liftVec (N i) w) = (1 / 2 : ℝ) • liftVec (N i) w := by
          intro i w hw
          have hweq : w ⬝ᵥ L i *ᵥ w = t * (w ⬝ᵥ L' i *ᵥ w) := by
            have h0 : (t • L' i - L i) *ᵥ w = 0 := hw.1
            have : w ⬝ᵥ (t • L' i - L i) *ᵥ w = 0 := by rw [h0, dotProduct_zero]
            rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul] at this
            linarith
          set u : K → ℝ := (resPrec N α V L i)⁻¹ *ᵥ liftVec (N i) w
          have hui : restrictVec (N i) u = L i *ᵥ w := by
            rw [hL.2.2 i, proj_mulVec]
          have hMiw : M i *ᵥ w = restrictVec (N i) u := by
            rw [hui]; simp only [M, add_mulVec, smul_mulVec, hw.2, smul_zero, zero_add]
          have hXiu : X i *ᵥ restrictVec (N i) u = w := by
            rw [← hMiw]; dsimp [X]
            rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (hM_pd i).isUnit), one_mulVec]
          have hSu : S *ᵥ u = (2 : ℝ) • liftVec (N i) w := by
            rw [hS_eq i, add_mulVec, lift_mulVec, hXiu]
            have hSminu : resPrec N α V L i *ᵥ u = liftVec (N i) w := by
              dsimp [u]
              rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hL.2.1 i).isUnit), one_mulVec]
            rw [hSminu]; funext k; simp; ring
          have hSinv_ew : S⁻¹ *ᵥ liftVec (N i) w = (1 / 2 : ℝ) • u := by
            have h1 : S⁻¹ *ᵥ (S *ᵥ u) = u := by
              rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hS_pd.isUnit), one_mulVec]
            rw [hSu, mulVec_smul] at h1
            have := congrArg (fun x : K → ℝ => (1 / 2 : ℝ) • x) h1
            simp only [smul_smul] at this
            norm_num at this
            exact this
          have hBj_eq : ∀ j : I, B j (liftVec (N i) w) = (1 / 2 : ℝ) • liftVec (N j) (X j *ᵥ restrictVec (N j) u) := by
            intro j
            change (lift (N j) (X j) * S⁻¹) *ᵥ liftVec (N i) w = _
            rw [← mulVec_mulVec, hSinv_ew, mulVec_smul, lift_mulVec]
          have hBi_eq : B i (liftVec (N i) w) = (1 / 2 : ℝ) • liftVec (N i) w := by
            rw [hBj_eq i, hXiu]
          refine ⟨fun j => ?_, hBi_eq⟩
          by_cases hji : j = i
          · subst hji; rw [hBi_eq]
            exact Submodule.smul_mem _ _ ⟨w, hw, rfl⟩
          · rw [hBj_eq j]
            have hmem := hstep12 i w hweq j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
            exact Submodule.smul_mem _ _ ⟨X j *ᵥ restrictVec (N j) u, hmem, rfl⟩
        -- Step 4: U = ⨆ j, E_j W_j, P = S⁻¹ U, d = finrank ℝ U > 0
        let EW : ∀ j : I, Submodule ℝ (K → ℝ) := fun j => Submodule.map (liftVecLin (N j)) (W j)
        let U : Submodule ℝ (K → ℝ) := ⨆ j : I, EW j
        have hEW_le : ∀ j : I, EW j ≤ U := fun j => le_iSup EW j
        have hB_maps_U : ∀ j : I, ∀ u ∈ U, B j u ∈ EW j := by
          intro j u hu
          refine Submodule.iSup_induction (motive := fun x => B j x ∈ EW j) EW hu
            (fun i x hx => ?_) (by simp) (fun _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
          obtain ⟨w, hw, rfl⟩ := hx
          exact (hstep3 i w hw).1 j
        have hB_act_EW : ∀ j : I, ∀ z ∈ EW j, B j z = (1 / 2 : ℝ) • z := by
          intro j z hz
          obtain ⟨w, hw, rfl⟩ := hz
          exact (hstep3 j w hw).2
        -- d > 0 from step 2 on (i₀, w₀)
        have hd_pos : 0 < Module.finrank ℝ U := by
          set u₀ : K → ℝ := (resPrec N α V L i₀)⁻¹ *ᵥ liftVec (N i₀) w₀
          have hSminu₀ : ∑ j ∈ Finset.univ.erase i₀, liftVec (N j) (X j *ᵥ restrictVec (N j) u₀) = liftVec (N i₀) w₀ := by
            have : resPrec N α V L i₀ *ᵥ u₀ = liftVec (N i₀) w₀ := by
              dsimp [u₀]
              rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hL.2.1 i₀).isUnit), one_mulVec]
            unfold resPrec at this
            rw [sum_mulVec] at this
            simpa only [lift_mulVec] using this
          have hex_nz : ∃ j ∈ Finset.univ.erase i₀, X j *ᵥ restrictVec (N j) u₀ ≠ 0 := by
            by_contra hall; push Not at hall
            have h0 : liftVec (N i₀) w₀ = 0 := by
              rw [← hSminu₀]
              refine Finset.sum_eq_zero fun j hj => ?_
              rw [hall j hj]; exact map_zero (liftVecLin (N j))
            exact hw₀_ne (liftVec_injective (N i₀) (h0.trans (map_zero (liftVecLin (N i₀))).symm))
          obtain ⟨j₁, hj₁, hq_ne⟩ := hex_nz
          have hq_mem : X j₁ *ᵥ restrictVec (N j₁) u₀ ∈ W j₁ := hstep12 i₀ w₀ hw₀_eq j₁ hj₁
          have hmemU : liftVec (N j₁) (X j₁ *ᵥ restrictVec (N j₁) u₀) ∈ U :=
            hEW_le j₁ ⟨X j₁ *ᵥ restrictVec (N j₁) u₀, hq_mem, rfl⟩
          have hneU : (⟨liftVec (N j₁) (X j₁ *ᵥ restrictVec (N j₁) u₀), hmemU⟩ : U) ≠ 0 := by
            intro h0
            have := congrArg Subtype.val h0
            exact hq_ne (liftVec_injective (N j₁) (this.trans (map_zero (liftVecLin (N j₁))).symm))
          exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, hneU⟩
        -- Step 5: Trace identity ∑_j finrank ℝ (W j) = 2 * finrank ℝ U
        let BU : ∀ j : I, U →ₗ[ℝ] U := fun j =>
          { toFun := fun u => ⟨B j u.val, hEW_le j (hB_maps_U j u.val u.property)⟩
            map_add' := fun a b => Subtype.ext (map_add (B j) a.val b.val)
            map_smul' := fun c a => Subtype.ext (map_smul (B j) c a.val) }
        have hsum_BU : ∑ j : I, BU j = LinearMap.id := by
          refine LinearMap.ext fun u => Subtype.ext ?_
          have hsum_val : ((∑ j : I, BU j) u).val = ∑ j : I, B j u.val := by
            rw [LinearMap.sum_apply, Submodule.coe_sum]
            rfl
          rw [hsum_val]
          change (∑ j : I, (lift (N j) (X j) * S⁻¹) *ᵥ u.val) = u.val
          rw [← sum_mulVec, ← Finset.sum_mul]
          change (S * S⁻¹) *ᵥ u.val = u.val
          rw [Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hS_pd.isUnit), one_mulVec]
        have htr_j : ∀ j : I, LinearMap.trace ℝ U (BU j) = (1 / 2 : ℝ) * (Module.finrank ℝ (W j) : ℝ) := by
          intro j
          let Zj : Submodule ℝ U := Submodule.comap U.subtype (EW j)
          have hrange : LinearMap.range (BU j) ≤ Zj := by
            rintro _ ⟨u, rfl⟩
            exact hB_maps_U j u.val u.property
          have hact : ∀ z ∈ Zj, BU j z = (1 / 2 : ℝ) • z := fun z hz =>
            Subtype.ext (hB_act_EW j z.val hz)
          have htr := trace_eq_half_finrank_of_range_le (BU j) Zj hrange hact
          have hdim_eq : Module.finrank ℝ Zj = Module.finrank ℝ (W j) := by
            have h1 : Module.finrank ℝ Zj = Module.finrank ℝ (EW j) := by
              let e : Zj ≃ₗ[ℝ] EW j :=
                { toFun := fun z => ⟨z.val.val, z.property⟩
                  invFun := fun y => ⟨⟨y.val, hEW_le j y.property⟩, y.property⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl
                  map_add' := fun _ _ => rfl
                  map_smul' := fun _ _ => rfl }
              exact e.finrank_eq
            have h2 : Module.finrank ℝ (EW j) = Module.finrank ℝ (W j) :=
              ((Submodule.equivMapOfInjective (liftVecLin (N j)) (liftVec_injective (N j)) (W j)).symm).finrank_eq
            exact h1.trans h2
          rw [htr, hdim_eq]
        have htrace_sum : ∑ j : I, Module.finrank ℝ (W j) = 2 * Module.finrank ℝ U := by
          have hreal : (Module.finrank ℝ U : ℝ) = (1 / 2 : ℝ) * ∑ j : I, (Module.finrank ℝ (W j) : ℝ) := by
            have h1 : LinearMap.trace ℝ U (LinearMap.id) = (Module.finrank ℝ U : ℝ) :=
              LinearMap.trace_id ℝ U
            rw [← hsum_BU, map_sum] at h1
            simp_rw [htr_j, ← Finset.mul_sum] at h1
            exact h1.symm
          have hcast : ((∑ j : I, Module.finrank ℝ (W j) : ℕ) : ℝ) = ((2 * Module.finrank ℝ U : ℕ) : ℝ) := by
            push_cast; linarith
          exact Nat.cast_injective hcast
        -- Step 6: Pivot coordinates J ⊆ K of size d = finrank ℝ U give ∑_j finrank ℝ W_j ≥ 3 d
        let P : Submodule ℝ (K → ℝ) := Submodule.map (S⁻¹).mulVecLin U
        have hSinv_inj : Function.Injective (S⁻¹).mulVecLin := by
          intro a b hab
          have := congrArg (fun x => S *ᵥ x) hab
          change S *ᵥ (S⁻¹ *ᵥ a) = S *ᵥ (S⁻¹ *ᵥ b) at this
          simpa only [mulVec_mulVec,
            Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hS_pd.isUnit), one_mulVec] using this
        have hP_dim : Module.finrank ℝ P = Module.finrank ℝ U :=
          (Submodule.equivMapOfInjective (S⁻¹).mulVecLin hSinv_inj U).symm.finrank_eq
        obtain ⟨J, hJ_card, hJ_li⟩ := exists_pivot_coords P
        have hdim_ge : ∀ j : I, (J.filter (fun k => k ∈ N j)).card ≤ Module.finrank ℝ (W j) := by
          intro j
          have hmap_mem : ∀ p ∈ P, X j *ᵥ restrictVec (N j) p ∈ W j := by
            intro p hp
            obtain ⟨u, hu, rfl⟩ := hp
            have hBu : B j u ∈ EW j := hB_maps_U j u hu
            obtain ⟨w, hw, hw_eq⟩ := hBu
            have heq : liftVec (N j) (X j *ᵥ restrictVec (N j) (S⁻¹ *ᵥ u)) = liftVec (N j) w := by
              rw [← lift_mulVec]
              change lift (N j) (X j) *ᵥ (S⁻¹ *ᵥ u) = liftVec (N j) w
              rw [mulVec_mulVec]
              exact hw_eq.symm
            exact (liftVec_injective (N j) heq) ▸ hw
          let Jj : Finset K := J.filter (fun k => k ∈ N j)
          let πj : P →ₗ[ℝ] (N j → ℝ) := (restrictVecLin (N j)).comp P.subtype
          have hsub_li : LinearIndependent ℝ (fun k : Jj =>
              (LinearMap.proj (R := ℝ) (⟨k.val, (Finset.mem_filter.mp k.property).2⟩ : N j)).comp (LinearMap.range πj).subtype) := by
            rw [Fintype.linearIndependent_iff]
            intro c hc
            have hcomp_zero : ∑ k : Jj, c k • ((LinearMap.proj (R := ℝ) k.val).comp P.subtype) = 0 := by
              refine LinearMap.ext fun p => ?_
              have hval := congrArg (fun f : Module.Dual ℝ (LinearMap.range πj) => f ⟨πj p, ⟨p, rfl⟩⟩) hc
              simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
                Submodule.coe_subtype, LinearMap.proj_apply, LinearMap.zero_apply, smul_eq_mul] at hval ⊢
              exact hval
            let cJ : J → ℝ := fun k =>
              if hk : k.val ∈ N j then c ⟨k.val, Finset.mem_filter.mpr ⟨k.property, hk⟩⟩ else 0
            have hsumJ : ∑ k : J, cJ k • ((LinearMap.proj (R := ℝ) k.val).comp P.subtype) = 0 := by
              rw [← hcomp_zero]
              refine LinearMap.ext fun p => ?_
              simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
                Submodule.coe_subtype, LinearMap.proj_apply, smul_eq_mul]
              let f : K → ℝ := fun k =>
                if hk : k ∈ N j then
                  if hJ : k ∈ J then c ⟨k, Finset.mem_filter.mpr ⟨hJ, hk⟩⟩ * p.val k else 0
                else 0
              have h1 : ∑ k : J, cJ k * p.val k.val = ∑ k ∈ J, f k := by
                rw [← Finset.sum_attach J f]
                refine Finset.sum_congr rfl fun k _ => ?_
                by_cases hk : k.val ∈ N j <;> simp [cJ, f, hk, k.property]
              have h2 : ∑ k : Jj, c k * p.val k.val = ∑ k ∈ Jj, f k := by
                rw [← Finset.sum_attach Jj f]
                refine Finset.sum_congr rfl fun k _ => ?_
                have hmem := Finset.mem_filter.mp k.property
                simp [f, hmem.1, hmem.2]
              rw [h1, h2]
              symm
              refine Finset.sum_subset (Finset.filter_subset _ J) fun k hk hnot => ?_
              have hkn : k ∉ N j := fun hmem => hnot (Finset.mem_filter.mpr ⟨hk, hmem⟩)
              simp [f, hkn]
            have hall0 := (Fintype.linearIndependent_iff.mp hJ_li) cJ hsumJ
            intro k
            have := hall0 ⟨k.val, (Finset.mem_filter.mp k.property).1⟩
            simpa [cJ, (Finset.mem_filter.mp k.property).2] using this
          have hcard_le_range : Jj.card ≤ Module.finrank ℝ (LinearMap.range πj) := by
            have := hsub_li.fintype_card_le_finrank
            simpa [Subspace.dual_finrank_eq] using this
          have hrange_le_W : Module.finrank ℝ (LinearMap.range πj) ≤ Module.finrank ℝ (W j) := by
            let ψ : LinearMap.range πj →ₗ[ℝ] W j :=
              { toFun := fun y => ⟨X j *ᵥ y.val, by
                  obtain ⟨p, hp⟩ := y.property
                  rw [← hp]; exact hmap_mem p.val p.property⟩
                map_add' := fun a b => Subtype.ext (mulVec_add _ _ _)
                map_smul' := fun c a => Subtype.ext (mulVec_smul _ _ _) }
            have hψ_inj : Function.Injective ψ := by
              intro a b hab
              have heq : X j *ᵥ a.val = X j *ᵥ b.val := congrArg Subtype.val hab
              have := congrArg (fun x => M j *ᵥ x) heq
              dsimp [X] at this
              rw [mulVec_mulVec, mulVec_mulVec,
                Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hM_pd j).isUnit),
                one_mulVec, one_mulVec] at this
              exact Subtype.ext this
            exact LinearMap.finrank_le_finrank_of_injective hψ_inj
          exact le_trans hcard_le_range hrange_le_W
        have hdouble : 3 * Module.finrank ℝ U ≤ ∑ j : I, (J.filter (fun k => k ∈ N j)).card := by
          calc 3 * Module.finrank ℝ U
              = 3 * J.card := by rw [hJ_card, hP_dim]
            _ = ∑ _k ∈ J, 3 := by simp [mul_comm]
            _ ≤ ∑ k ∈ J, (Finset.univ.filter fun j : I => k ∈ N j).card :=
                Finset.sum_le_sum fun k _ => hdeg k
            _ = ∑ k ∈ J, ∑ j : I, if k ∈ N j then 1 else 0 := by
                refine Finset.sum_congr rfl fun k _ => by rw [Finset.card_filter]
            _ = ∑ j : I, ∑ k ∈ J, if k ∈ N j then 1 else 0 := Finset.sum_comm
            _ = ∑ j : I, (J.filter (fun k => k ∈ N j)).card := by
                refine Finset.sum_congr rfl fun j _ => by rw [Finset.card_filter]
        have hge3d : 3 * Module.finrank ℝ U ≤ ∑ j : I, Module.finrank ℝ (W j) :=
          le_trans hdouble (Finset.sum_le_sum fun j _ => hdim_ge j)
        omega
      -- Either (Λ, Λ') or (Λ', Λ) has a tight direction at t
      by_contra _
      have hnot_all : ¬ ((∀ i (w : N i → ℝ), w ≠ 0 → w ⬝ᵥ Λ i *ᵥ w < t * (w ⬝ᵥ Λ' i *ᵥ w)) ∧
          (∀ i (w : N i → ℝ), w ≠ 0 → w ⬝ᵥ Λ' i *ᵥ w < t * (w ⬝ᵥ Λ i *ᵥ w))) := by
        rintro ⟨hs1, hs2⟩
        obtain ⟨s1, hs1_lt, hs1_le⟩ := exists_lt_smul_loewnerLE_of_strict N hΛ.1 hΛ'.1 ht_gt1 hs1
        obtain ⟨s2, hs2_lt, hs2_le⟩ := exists_lt_smul_loewnerLE_of_strict N hΛ'.1 hΛ.1 ht_gt1 hs2
        let s : ℝ := max 1 (max s1 s2)
        have hs_lt : s < t := max_lt ht_gt1 (max_lt hs1_lt hs2_lt)
        have hs_mem : s ∈ C := by
          refine ⟨le_max_left _ _, fun i => ⟨?_, ?_⟩⟩
          · have h1 : s1 ≤ s := le_trans (le_max_left _ _) (le_max_right _ _)
            refine loewnerLE_of_quad (hΛ.1 i).1 (real_smul_isHermitian (hΛ'.1 i).1 s) fun w => ?_
            have hq := loewnerLE_quad (hs1_le i) w
            rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq ⊢
            have hnn : 0 ≤ w ⬝ᵥ Λ' i *ᵥ w := by simpa only [star_trivial] using (hΛ'.1 i).posSemidef.dotProduct_mulVec_nonneg w
            exact le_trans hq (mul_le_mul_of_nonneg_right h1 hnn)
          · have h2 : s2 ≤ s := le_trans (le_max_right _ _) (le_max_right _ _)
            refine loewnerLE_of_quad (hΛ'.1 i).1 (real_smul_isHermitian (hΛ.1 i).1 s) fun w => ?_
            have hq := loewnerLE_quad (hs2_le i) w
            rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq ⊢
            have hnn : 0 ≤ w ⬝ᵥ Λ i *ᵥ w := by simpa only [star_trivial] using (hΛ.1 i).posSemidef.dotProduct_mulVec_nonneg w
            exact le_trans hq (mul_le_mul_of_nonneg_right h2 hnn)
        exact absurd (csInf_le hC_bdd hs_mem) (not_le_of_gt hs_lt)
      rw [not_and_or] at hnot_all
      rcases hnot_all with h1 | h2
      · push Not at h1
        obtain ⟨i₀, w₀, hw₀_ne, hw₀_ge⟩ := h1
        have hw₀_le := loewnerLE_quad (ht_mem.2 i₀).1 w₀
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hw₀_le
        exact hcontra Λ Λ' hΛ hΛ' (fun j => (ht_mem.2 j).1) ⟨i₀, w₀, hw₀_ne, le_antisymm hw₀_le hw₀_ge⟩
      · push Not at h2
        obtain ⟨i₀, w₀, hw₀_ne, hw₀_ge⟩ := h2
        have hw₀_le := loewnerLE_quad (ht_mem.2 i₀).2 w₀
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hw₀_le
        exact hcontra Λ' Λ hΛ' hΛ (fun j => (ht_mem.2 j).2) ⟨i₀, w₀, hw₀_ne, le_antisymm hw₀_le hw₀_ge⟩
    funext i
    have h1 := (ht_mem.2 i).1
    have h2 := (ht_mem.2 i).2
    rw [ht_eq1, one_smul] at h1 h2
    exact loewnerLE_antisymm (hΛ.1 i).1 (hΛ'.1 i).1 h1 h2
  · funext i; exact (hI ⟨i⟩).elim

/-! ### Concrete Singular-`V` Non-Vacuity Witness (1 replica asset, 2 exchanges, 1 linking + 4 local traders) -/

private def svN : Fin 5 → Finset (Fin 2)
  | 0 => Finset.univ
  | 1 => {0}
  | 2 => {0}
  | 3 => {1}
  | 4 => {1}

private def svα : Fin 5 → ℝ
  | 0 => 2
  | _ => 1

private def svV : ∀ i : Fin 5, Matrix (svN i) (svN i) ℝ := fun _ _ _ => 1

private def svΛ : ∀ i : Fin 5, Matrix (svN i) (svN i) ℝ := fun _ => 1

/-- Non-vacuity check for `global_uniqueness_singular_V`: trader 0 trades the same asset on both
exchanges (so `svV 0 = [[1, 1], [1, 1]]` is **singular**, rank 1, PSD), traders 1,2 trade exchange 0,
traders 3,4 trade exchange 1, `α = (2, 1, 1, 1, 1)`, `Λ_0 = I_2`, `Λ_{1..4} = [[1]]`. -/
theorem example_singular_V_valid :
    (∀ i, 0 < svα i) ∧
    (∀ i, (svV i).PosSemidef) ∧
    (∀ k : Fin 2, 3 ≤ (Finset.univ.filter fun j : Fin 5 => k ∈ svN j).card) ∧
    ¬ (svV 0).PosDef ∧
    IsMR17Eq svN svα svV svΛ := by
  have hα : ∀ i, 0 < svα i := by intro i; fin_cases i <;> norm_num [svα]
  have hV : ∀ i, (svV i).PosSemidef := by
    intro i
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext a b; rfl, fun v => ?_⟩
    have heq : v ⬝ᵥ svV i *ᵥ v = (∑ k : svN i, v k) ^ 2 := by
      simp only [dotProduct, mulVec, svV, one_mul, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    rw [star_trivial, heq]
    exact sq_nonneg (∑ k : svN i, v k)
  have hdeg : ∀ k : Fin 2, 3 ≤ (Finset.univ.filter fun j : Fin 5 => k ∈ svN j).card := by
    intro k; fin_cases k <;> decide
  have hV0_sing : ¬ (svV 0).PosDef := by
    intro hpd
    let v : svN 0 → ℝ := fun k => if k.val = 0 then 1 else -1
    have hv_ne : v ≠ 0 := by
      intro h0
      have := congrFun h0 ⟨0, Finset.mem_univ 0⟩
      norm_num [v] at this
    have hpos := hpd.dotProduct_mulVec_pos hv_ne
    have hzero : v ⬝ᵥ svV 0 *ᵥ v = 0 := by
      have heq : v ⬝ᵥ svV 0 *ᵥ v = (∑ k : svN 0, v k) ^ 2 := by
        simp only [dotProduct, mulVec, svV, one_mul, sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      rw [heq]
      have hsum : ∑ k : svN 0, v k = 0 := by
        rw [show (Finset.univ : Finset (svN 0)) = {⟨0, Finset.mem_univ 0⟩, ⟨1, Finset.mem_univ 1⟩} by decide]
        rw [Finset.sum_pair (by decide)]
        norm_num [v]
      rw [hsum]; norm_num
    rw [star_trivial, hzero] at hpos
    linarith
  have hX0 : lift (svN 0) (svα 0 • svV 0 + svΛ 0)⁻¹ =
      Matrix.of fun (a b : Fin 2) => if a = b then (3 / 5 : ℝ) else (-2 / 5 : ℝ) := by
    have hinv : (svα 0 • svV 0 + svΛ 0)⁻¹ =
        Matrix.of fun (a b : svN 0) => if a = b then (3 / 5 : ℝ) else (-2 / 5 : ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      ext ⟨a, ha⟩ ⟨b, hb⟩
      rw [Matrix.mul_apply]
      rw [show (Finset.univ : Finset (svN 0)) = {⟨0, Finset.mem_univ 0⟩, ⟨1, Finset.mem_univ 1⟩} by decide]
      rw [Finset.sum_pair (by decide)]
      simp only [Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply, svα, svV, svΛ, Subtype.mk.injEq]
      have ha_c : a = 0 ∨ a = 1 := by fin_cases a <;> simp
      have hb_c : b = 0 ∨ b = 1 := by fin_cases b <;> simp
      rcases ha_c with rfl | rfl <;> rcases hb_c with rfl | rfl <;> simp [Subtype.ext_iff] <;> norm_num
    rw [hinv]
    ext a b
    have hiff01 : ¬ ((⟨0, Finset.mem_univ 0⟩ : svN 0) = ⟨1, Finset.mem_univ 1⟩) := fun h => by
      have := congrArg (fun x : svN 0 => x.val.val) h; norm_num at this
    have hiff10 : ¬ ((⟨1, Finset.mem_univ 1⟩ : svN 0) = ⟨0, Finset.mem_univ 0⟩) := fun h => by
      have := congrArg (fun x : svN 0 => x.val.val) h; norm_num at this
    fin_cases a <;> fin_cases b
    · change (if (⟨0, Finset.mem_univ 0⟩ : svN 0) = ⟨0, Finset.mem_univ 0⟩ then (3 / 5 : ℝ) else -2 / 5) = 3 / 5; simp
    · change (if (⟨0, Finset.mem_univ 0⟩ : svN 0) = ⟨1, Finset.mem_univ 1⟩ then (3 / 5 : ℝ) else -2 / 5) = -2 / 5; simp [hiff01]
    · change (if (⟨1, Finset.mem_univ 1⟩ : svN 0) = ⟨0, Finset.mem_univ 0⟩ then (3 / 5 : ℝ) else -2 / 5) = -2 / 5; simp [hiff10]
    · change (if (⟨1, Finset.mem_univ 1⟩ : svN 0) = ⟨1, Finset.mem_univ 1⟩ then (3 / 5 : ℝ) else -2 / 5) = 3 / 5; simp
  have hX1 : ∀ j : Fin 5, j ≠ 0 →
      lift (svN j) (svα j • svV j + svΛ j)⁻¹ =
        Matrix.of fun (a b : Fin 2) =>
          if a = b ∧ a ∈ svN j then (1 / 2 : ℝ) else 0 := by
    intro j hj
    have hinv : (svα j • svV j + svΛ j)⁻¹ =
        Matrix.of fun (_ _ : svN j) => (1 / 2 : ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      ext ⟨a, ha⟩ ⟨b, hb⟩
      have hcard : ∀ (k : svN j), k = ⟨a, ha⟩ := by
        intro ⟨c, hc⟩
        apply Subtype.ext
        fin_cases j
        · exact (hj rfl).elim
        all_goals simp only [svN, Finset.mem_singleton] at ha hc; exact hc.trans ha.symm
      have hb_eq : (⟨b, hb⟩ : svN j) = ⟨a, ha⟩ := hcard ⟨b, hb⟩
      have hα1 : svα j = 1 := by fin_cases j <;> [exact (hj rfl).elim; rfl; rfl; rfl; rfl]
      have huniv : (Finset.univ : Finset (svN j)) = {⟨a, ha⟩} := by ext k; simp [hcard k]
      rw [Matrix.mul_apply, huniv, Finset.sum_singleton]
      have hab_eq : (⟨a, ha⟩ : svN j) = ⟨b, hb⟩ := hb_eq.symm
      rw [hab_eq]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hα1, svV, svΛ,
        Matrix.one_apply_eq, Matrix.of_apply]
      norm_num
    rw [hinv]
    ext a b
    fin_cases j
    · exact (hj rfl).elim
    all_goals fin_cases a <;> fin_cases b <;> simp [lift, svN, Matrix.of_apply] <;> rfl
  have hS : ∀ i : Fin 5, resPrec svN svα svV svΛ i =
      match i with
      | 0 => 1
      | 1 => Matrix.of ![![(11 / 10 : ℝ), -2 / 5], ![-2 / 5, 8 / 5]]
      | 2 => Matrix.of ![![(11 / 10 : ℝ), -2 / 5], ![-2 / 5, 8 / 5]]
      | 3 => Matrix.of ![![(8 / 5 : ℝ), -2 / 5], ![-2 / 5, 11 / 10]]
      | 4 => Matrix.of ![![(8 / 5 : ℝ), -2 / 5], ![-2 / 5, 11 / 10]] := by
    intro i
    unfold resPrec
    have he0 : Finset.univ.erase (0 : Fin 5) = {1, 2, 3, 4} := by decide
    have he1 : Finset.univ.erase (1 : Fin 5) = {0, 2, 3, 4} := by decide
    have he2 : Finset.univ.erase (2 : Fin 5) = {0, 1, 3, 4} := by decide
    have he3 : Finset.univ.erase (3 : Fin 5) = {0, 1, 2, 4} := by decide
    have he4 : Finset.univ.erase (4 : Fin 5) = {0, 1, 2, 3} := by decide
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by fin_cases i <;> simp
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · rw [he0, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      rw [hX1 1 (by decide), hX1 2 (by decide), hX1 3 (by decide), hX1 4 (by decide)]
      ext a b; fin_cases a <;> fin_cases b <;> simp [svN, Matrix.one_apply] <;> norm_num
    · rw [he1, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      rw [hX0, hX1 2 (by decide), hX1 3 (by decide), hX1 4 (by decide)]
      ext a b; fin_cases a <;> fin_cases b <;> simp [svN] <;> norm_num
    · rw [he2, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      rw [hX0, hX1 1 (by decide), hX1 3 (by decide), hX1 4 (by decide)]
      ext a b; fin_cases a <;> fin_cases b <;> simp [svN] <;> norm_num
    · rw [he3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      rw [hX0, hX1 1 (by decide), hX1 2 (by decide), hX1 4 (by decide)]
      ext a b; fin_cases a <;> fin_cases b <;> simp [svN] <;> norm_num
    · rw [he4, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      rw [hX0, hX1 1 (by decide), hX1 2 (by decide), hX1 3 (by decide)]
      ext a b; fin_cases a <;> fin_cases b <;> simp [svN] <;> norm_num
  have hres_pd : ∀ i : Fin 5, (resPrec svN svα svV svΛ i).PosDef := by
    intro i; rw [hS i]
    fin_cases i
    · exact real_posDef_one
    · rw [posDef_iff_dotProduct_mulVec]
      refine ⟨by ext a b; fin_cases a <;> fin_cases b <;> simp, fun v hv => ?_⟩
      have hq : v ⬝ᵥ Matrix.of ![![(11 / 10 : ℝ), -2 / 5], ![-2 / 5, 8 / 5]] *ᵥ v =
          (11 / 10 : ℝ) * (v 0 - (4 / 11 : ℝ) * v 1) ^ 2 + (16 / 11 : ℝ) * (v 1) ^ 2 := by
        simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
      rw [star_trivial, hq]
      by_cases h1 : v 1 = 0
      · have h0 : v 0 ≠ 0 := fun h0 => hv (funext fun k => by fin_cases k <;> assumption)
        rw [h1]; nlinarith [sq_pos_of_ne_zero h0]
      · nlinarith [sq_nonneg (v 0 - (4 / 11 : ℝ) * v 1), sq_pos_of_ne_zero h1]
    · rw [posDef_iff_dotProduct_mulVec]
      refine ⟨by ext a b; fin_cases a <;> fin_cases b <;> simp, fun v hv => ?_⟩
      have hq : v ⬝ᵥ Matrix.of ![![(11 / 10 : ℝ), -2 / 5], ![-2 / 5, 8 / 5]] *ᵥ v =
          (11 / 10 : ℝ) * (v 0 - (4 / 11 : ℝ) * v 1) ^ 2 + (16 / 11 : ℝ) * (v 1) ^ 2 := by
        simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
      rw [star_trivial, hq]
      by_cases h1 : v 1 = 0
      · have h0 : v 0 ≠ 0 := fun h0 => hv (funext fun k => by fin_cases k <;> assumption)
        rw [h1]; nlinarith [sq_pos_of_ne_zero h0]
      · nlinarith [sq_nonneg (v 0 - (4 / 11 : ℝ) * v 1), sq_pos_of_ne_zero h1]
    · rw [posDef_iff_dotProduct_mulVec]
      refine ⟨by ext a b; fin_cases a <;> fin_cases b <;> simp, fun v hv => ?_⟩
      have hq : v ⬝ᵥ Matrix.of ![![(8 / 5 : ℝ), -2 / 5], ![-2 / 5, 11 / 10]] *ᵥ v =
          (8 / 5 : ℝ) * (v 0 - (1 / 4 : ℝ) * v 1) ^ 2 + (1 : ℝ) * (v 1) ^ 2 := by
        simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
      rw [star_trivial, hq]
      by_cases h1 : v 1 = 0
      · have h0 : v 0 ≠ 0 := fun h0 => hv (funext fun k => by fin_cases k <;> assumption)
        rw [h1]; nlinarith [sq_pos_of_ne_zero h0]
      · nlinarith [sq_nonneg (v 0 - (1 / 4 : ℝ) * v 1), sq_pos_of_ne_zero h1]
    · rw [posDef_iff_dotProduct_mulVec]
      refine ⟨by ext a b; fin_cases a <;> fin_cases b <;> simp, fun v hv => ?_⟩
      have hq : v ⬝ᵥ Matrix.of ![![(8 / 5 : ℝ), -2 / 5], ![-2 / 5, 11 / 10]] *ᵥ v =
          (8 / 5 : ℝ) * (v 0 - (1 / 4 : ℝ) * v 1) ^ 2 + (1 : ℝ) * (v 1) ^ 2 := by
        simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
      rw [star_trivial, hq]
      by_cases h1 : v 1 = 0
      · have h0 : v 0 ≠ 0 := fun h0 => hv (funext fun k => by fin_cases k <;> assumption)
        rw [h1]; nlinarith [sq_pos_of_ne_zero h0]
      · nlinarith [sq_nonneg (v 0 - (1 / 4 : ℝ) * v 1), sq_pos_of_ne_zero h1]
  have hfp : ∀ i : Fin 5, svΛ i = proj (svN i) (resPrec svN svα svV svΛ i)⁻¹ := by
    intro i; rw [hS i]
    have hinvA : (Matrix.of ![![(11 / 10 : ℝ), -2 / 5], ![-2 / 5, 8 / 5]])⁻¹ =
        Matrix.of ![![(1 : ℝ), 1 / 4], ![1 / 4, 11 / 16]] := by
      refine Matrix.inv_eq_right_inv ?_
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] <;> norm_num
    have hinvB : (Matrix.of ![![(8 / 5 : ℝ), -2 / 5], ![-2 / 5, 11 / 10]])⁻¹ =
        Matrix.of ![![(11 / 16 : ℝ), 1 / 4], ![1 / 4, 1]] := by
      refine Matrix.inv_eq_right_inv ?_
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] <;> norm_num
    fin_cases i
    · rw [inv_one]; ext ⟨a, ha⟩ ⟨b, hb⟩
      fin_cases a <;> fin_cases b <;> simp [svΛ, proj, Matrix.one_apply]
    · rw [hinvA]; ext ⟨a, ha⟩ ⟨b, hb⟩
      simp only [svN, Finset.mem_singleton] at ha hb; subst ha hb
      simp [svΛ, proj, Matrix.one_apply]
    · rw [hinvA]; ext ⟨a, ha⟩ ⟨b, hb⟩
      simp only [svN, Finset.mem_singleton] at ha hb; subst ha hb
      simp [svΛ, proj, Matrix.one_apply]
    · rw [hinvB]; ext ⟨a, ha⟩ ⟨b, hb⟩
      simp only [svN, Finset.mem_singleton] at ha hb; subst ha hb
      simp [svΛ, proj, Matrix.one_apply]
    · rw [hinvB]; ext ⟨a, ha⟩ ⟨b, hb⟩
      simp only [svN, Finset.mem_singleton] at ha hb; subst ha hb
      simp [svΛ, proj, Matrix.one_apply]
  exact ⟨hα, hV, hdeg, hV0_sing, fun _ => real_posDef_one, hres_pd, hfp⟩

#print axioms global_uniqueness_singular_V
#print axioms example_singular_V_valid

end SingularV

end Equilibrium

/-! ## Singular price impacts: equation (15) with the Moore-Penrose inverse -/

section PseudoInverse

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- `B` is a Moore-Penrose inverse of `A`: the four Penrose equations. -/
def IsPInv (A B : Matrix n n ℝ) : Prop :=
  A * B * A = A ∧ B * A * B = B ∧ (A * B)ᵀ = A * B ∧ (B * A)ᵀ = B * A

/-- The Moore-Penrose inverse (footnote 13 of the article). -/
def pinv (A : Matrix n n ℝ) : Matrix n n ℝ :=
  open Classical in if h : ∃ B, IsPInv A B then h.choose else 0

lemma IsPInv.symm {A B : Matrix n n ℝ} (h : IsPInv A B) : IsPInv B A :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

lemma IsPInv.transpose {A B : Matrix n n ℝ} (h : IsPInv A B) : IsPInv Aᵀ Bᵀ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Matrix.mul_assoc] using congrArg Matrix.transpose h1
  · simpa [Matrix.mul_assoc] using congrArg Matrix.transpose h2
  · rw [← Matrix.transpose_mul, h4, h4]
  · rw [← Matrix.transpose_mul, h3, h3]

lemma IsPInv.unique {A B C : Matrix n n ℝ} (hB : IsPInv A B) (hC : IsPInv A C) : B = C := by
  obtain ⟨b1, b2, b3, b4⟩ := hB
  obtain ⟨c1, c2, c3, c4⟩ := hC
  have hAB : A * B = A * C := by
    have e1 : (A * C) * (A * B) = A * B := by
      rw [← Matrix.mul_assoc, c1]
    have e2 : (A * B) * (A * C) = A * C := by
      rw [← Matrix.mul_assoc, b1]
    have := congrArg Matrix.transpose e1
    rw [Matrix.transpose_mul, b3, c3, e2] at this
    exact this.symm
  have hBA : B * A = C * A := by
    have e1 : (B * A) * (C * A) = B * A := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, c1]
    have e2 : (C * A) * (B * A) = C * A := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, b1]
    have := congrArg Matrix.transpose e1
    rw [Matrix.transpose_mul, b4, c4, e2] at this
    exact this.symm
  calc B = B * A * B := b2.symm
    _ = B * (A * C) := by rw [Matrix.mul_assoc, hAB]
    _ = C * A * C := by rw [← Matrix.mul_assoc, hBA]
    _ = C := c2

lemma IsPInv.pinv_eq {A B : Matrix n n ℝ} (h : IsPInv A B) : pinv A = B := by
  have he : ∃ B, IsPInv A B := ⟨B, h⟩
  rw [pinv, dif_pos he]
  exact he.choose_spec.unique h

/-- Every real symmetric matrix has a Moore-Penrose inverse. -/
lemma exists_isPInv {A : Matrix n n ℝ} (hA : A.IsHermitian) : ∃ B, IsPInv A B := by
  set U : Matrix n n ℝ := ((Matrix.IsHermitian.eigenvectorUnitary hA) : Matrix n n ℝ) with hU
  have hUU : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self (Matrix.IsHermitian.eigenvectorUnitary hA)
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  set d : n → ℝ := Matrix.IsHermitian.eigenvalues hA with hd
  have hAeq : A = U * diagonal d * Uᵀ := by
    have h := Matrix.IsHermitian.spectral_theorem hA
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Function.comp_def, ← hU, ← hd] using h
  have key : ∀ a b : n → ℝ, (U * diagonal a * Uᵀ) * (U * diagonal b * Uᵀ)
      = U * diagonal (fun k => a k * b k) * Uᵀ := by
    intro a b
    calc (U * diagonal a * Uᵀ) * (U * diagonal b * Uᵀ)
        = U * diagonal a * (Uᵀ * U) * diagonal b * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (diagonal a * diagonal b) * Uᵀ := by
          rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [diagonal_mul_diagonal]
  have sym : ∀ a : n → ℝ, (U * diagonal a * Uᵀ)ᵀ = U * diagonal a * Uᵀ := by
    intro a
    simp [Matrix.transpose_mul, diagonal_transpose, Matrix.mul_assoc]
  refine ⟨U * diagonal (fun k => (d k)⁻¹) * Uᵀ, ?_, ?_, ?_, ?_⟩
  · rw [hAeq, key, key]
    congr 3
    funext k
    by_cases h : d k = 0 <;> simp [h]
  · rw [hAeq, key, key]
    congr 3
    funext k
    by_cases h : d k = 0 <;> simp [h]
  · rw [hAeq, key, sym]
  · rw [hAeq, key, sym]

lemma isPInv_pinv {A : Matrix n n ℝ} (hA : A.IsHermitian) : IsPInv A (pinv A) := by
  obtain ⟨B, hB⟩ := exists_isPInv hA
  rwa [hB.pinv_eq]

lemma isHermitian_iff_transpose {A : Matrix n n ℝ} : A.IsHermitian ↔ Aᵀ = A := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

lemma quad_nonneg {A : Matrix n n ℝ} (hA : A.PosSemidef) (x : n → ℝ) : 0 ≤ x ⬝ᵥ A *ᵥ x := by
  simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg x

lemma quad_zero {A : Matrix n n ℝ} (hA : A.PosSemidef) {x : n → ℝ} (h : x ⬝ᵥ A *ᵥ x = 0) :
    A *ᵥ x = 0 :=
  hA.dotProduct_mulVec_zero_iff.1 (by simpa only [star_trivial] using h)

lemma symm_dot {A : Matrix n n ℝ} (hA : Aᵀ = A) (x y : n → ℝ) :
    x ⬝ᵥ A *ᵥ y = (A *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA]

lemma psd_transpose {A : Matrix n n ℝ} (hA : A.PosSemidef) : Aᵀ = A :=
  isHermitian_iff_transpose.1 hA.1

/-- The facts on the Moore-Penrose inverse of a positive semidefinite matrix used below. -/
lemma pinv_facts {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    (pinv M)ᵀ = pinv M ∧ (pinv M).PosSemidef ∧ M * pinv M = pinv M * M ∧
    M * pinv M * M = M ∧ pinv M * M * pinv M = pinv M := by
  have hP := isPInv_pinv hM.1
  set X := pinv M
  have hMt := psd_transpose hM
  have hXt : Xᵀ = X := by
    have := hP.transpose
    rw [hMt] at this
    exact this.unique hP
  have hcomm : M * X = X * M := by
    have := hP.2.2.1
    rw [Matrix.transpose_mul, hXt, hMt] at this
    exact this.symm
  refine ⟨hXt, ?_, hcomm, hP.1, hP.2.1⟩
  have h := hM.conjTranspose_mul_mul_same X
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hXt, hP.2.1] at h

lemma pinv_mulVec_eq_zero {M : Matrix n n ℝ} (hM : M.PosSemidef) (x : n → ℝ) :
    pinv M *ᵥ x = 0 ↔ M *ᵥ x = 0 := by
  obtain ⟨-, -, hc, h1, h2⟩ := pinv_facts hM
  set X := pinv M
  constructor
  · intro h
    have e : M = M * (M * X) := by rw [hc, ← Matrix.mul_assoc, h1]
    rw [e, ← mulVec_mulVec, ← mulVec_mulVec, h, mulVec_zero, mulVec_zero]
  · intro h
    have e : X = X * (X * M) := by rw [← hc, ← Matrix.mul_assoc, h2]
    rw [e, ← mulVec_mulVec, ← mulVec_mulVec, h, mulVec_zero, mulVec_zero]

/-- A vector orthogonal to the kernel of `M` lies in the range of `M`. -/
lemma pinv_range {M : Matrix n n ℝ} (hM : M.PosSemidef) (v : n → ℝ)
    (hv : ∀ w, M *ᵥ w = 0 → v ⬝ᵥ w = 0) : M *ᵥ (pinv M *ᵥ v) = v := by
  obtain ⟨hXt, -, hc, h1, -⟩ := pinv_facts hM
  have hMt := psd_transpose hM
  set X := pinv M
  set r := v - M *ᵥ (X *ᵥ v) with hr
  have hMMX : M * M * X = M := by rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, h1]
  have hMr : M *ᵥ r = 0 := by
    rw [hr, mulVec_sub, mulVec_mulVec, mulVec_mulVec, hMMX, sub_self]
  have h2 : r ⬝ᵥ (M *ᵥ (X *ᵥ v)) = 0 := by
    rw [symm_dot hMt, hMr, zero_dotProduct]
  have h3 : r ⬝ᵥ v = 0 := by rw [dotProduct_comm]; exact hv r hMr
  have h4 : r ⬝ᵥ r = 0 := by
    conv_lhs => arg 2; rw [hr]
    rw [dotProduct_sub, h3, h2, sub_zero]
  have := dotProduct_self_eq_zero.1 h4
  exact (sub_eq_zero.1 this).symm

/-- Moore-Penrose inverse of a matrix transported along a partial isometry up to weights. -/
lemma isPInv_congr (B : Matrix n m ℝ) (R : Matrix m n ℝ) (N N' : Matrix m m ℝ)
    (hRB : R * B = 1) (hH : (B * R)ᵀ = B * R) (h1 : N * N' = 1) (h2 : N' * N = 1) :
    IsPInv (B * N * Bᵀ) (Rᵀ * N' * R) := by
  have hBR : Bᵀ * Rᵀ = 1 := by rw [← Matrix.transpose_mul, hRB, Matrix.transpose_one]
  have hMX : (B * N * Bᵀ) * (Rᵀ * N' * R) = B * R := by
    calc (B * N * Bᵀ) * (Rᵀ * N' * R) = B * N * (Bᵀ * Rᵀ) * N' * R := by
          simp only [Matrix.mul_assoc]
      _ = B * (N * N') * R := by rw [hBR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = B * R := by rw [h1, Matrix.mul_one]
  have hXM : (Rᵀ * N' * R) * (B * N * Bᵀ) = (B * R)ᵀ := by
    calc (Rᵀ * N' * R) * (B * N * Bᵀ) = Rᵀ * N' * (R * B) * N * Bᵀ := by
          simp only [Matrix.mul_assoc]
      _ = Rᵀ * (N' * N) * Bᵀ := by rw [hRB, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (B * R)ᵀ := by rw [h2, Matrix.mul_one, Matrix.transpose_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hMX]
    calc B * R * (B * N * Bᵀ) = B * (R * B) * N * Bᵀ := by simp only [Matrix.mul_assoc]
      _ = B * N * Bᵀ := by rw [hRB, Matrix.mul_one]
  · rw [hXM, hH]
    calc B * R * (Rᵀ * N' * R) = B * (R * Rᵀ) * N' * R := by simp only [Matrix.mul_assoc]
      _ = Rᵀ * N' * R := by
          have : B * (R * Rᵀ) = Rᵀ := by
            rw [← Matrix.mul_assoc, ← hH, Matrix.transpose_mul, Matrix.mul_assoc, hBR,
              Matrix.mul_one]
          rw [this]
  · rw [hMX, hH]
  · rw [hXM, Matrix.transpose_transpose, hH]

end PseudoInverse

section Singular

variable {I K A : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  [Fintype A] [DecidableEq A]

/-- The asset map `C`: the place `p` in `T` trades the asset `asset p`. -/
def assetMap (asset : K → A) (T : Finset K) : Matrix T A ℝ :=
  Matrix.of fun p a => if asset p.val = a then 1 else 0

/-- The covariance matrix `V_i = C_i Σ C_iᵀ` of the places in `T`. -/
def placeCov (asset : K → A) (Sig : Matrix A A ℝ) (T : Finset K) : Matrix T T ℝ :=
  assetMap asset T * Sig * (assetMap asset T)ᵀ

/-- A solution of equation (15): positive semidefinite price impacts, both inverses read as
Moore-Penrose inverses (footnote 13). -/
def IsSolution15 (N : I → Finset K) (α : I → ℝ) (V Λ : ∀ i, Matrix (N i) (N i) ℝ) : Prop :=
  (∀ i, (Λ i).PosSemidef) ∧
  (∀ i, Λ i = proj (N i) (pinv (∑ j ∈ Finset.univ.erase i,
      lift (N j) (pinv (α j • V j + Λ j)))))

lemma placeCov_apply (asset : K → A) (Sig : Matrix A A ℝ) (T : Finset K) (k l : T) :
    placeCov asset Sig T k l = Sig (asset k.val) (asset l.val) := by
  simp [placeCov, assetMap, Matrix.mul_apply, Finset.sum_mul]

lemma placeCov_posSemidef (asset : K → A) {Sig : Matrix A A ℝ} (hS : Sig.PosDef) (T : Finset K) :
    (placeCov asset Sig T).PosSemidef := by
  have h := hS.posSemidef.mul_mul_conjTranspose_same (assetMap asset T)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

lemma placeCov_quad_zero (asset : K → A) {Sig : Matrix A A ℝ} (hS : Sig.PosDef) (T : Finset K)
    (w : T → ℝ) (h : w ⬝ᵥ placeCov asset Sig T *ᵥ w = 0) : (assetMap asset T)ᵀ *ᵥ w = 0 := by
  by_contra hne
  have hp := hS.dotProduct_mulVec_pos hne
  rw [star_trivial] at hp
  have e : w ⬝ᵥ placeCov asset Sig T *ᵥ w
      = ((assetMap asset T)ᵀ *ᵥ w) ⬝ᵥ Sig *ᵥ ((assetMap asset T)ᵀ *ᵥ w) := by
    rw [placeCov, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  rw [e] at h
  exact hp.ne' h

lemma lift_posSemidef (T : Finset K) {M : Matrix T T ℝ} (hM : M.PosSemidef) :
    (lift T M).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨lift_isHermitian T hM.1, fun v => ?_⟩
  rw [star_trivial, lift_quad]
  exact quad_nonneg hM _

lemma embed_restrict_of_support (T : Finset K) (y : K → ℝ) (hy : ∀ p, p ∉ T → y p = 0) :
    embed T (restrict T y) = y := by
  funext p
  by_cases h : p ∈ T
  · simp [embed, restrict, h]
  · simp [embed, h, hy p h]

lemma restrict_embed (T : Finset K) (w : T → ℝ) : restrict T (embed T w) = w := by
  funext p
  simp [embed, restrict, p.property]

lemma dot_embed (T : Finset K) (v : K → ℝ) (w : T → ℝ) :
    v ⬝ᵥ embed T w = restrict T v ⬝ᵥ w := by
  simp only [dotProduct, restrict]
  rw [← Finset.sum_subset (Finset.subset_univ T) (fun p _ hp => by simp [embed, hp]),
    ← Finset.sum_coe_sort T]
  exact Finset.sum_congr rfl fun p _ => by simp [embed, p.property]

/-- The traders at a place. -/
private def traders (N : I → Finset K) (p : K) : Finset I :=
  Finset.univ.filter fun j => p ∈ N j

private lemma mem_traders {N : I → Finset K} {p : K} {j : I} : j ∈ traders N p ↔ p ∈ N j := by
  simp [traders]

/-- Places with the same traders and the same asset. -/
private def cls (N : I → Finset K) (asset : K → A) (p : K) : Finset I × A :=
  (traders N p, asset p)

/-- Keep the coordinates in `s`, put zero elsewhere. -/
private def mask (s : K → Prop) [DecidablePred s] (z : K → ℝ) : K → ℝ :=
  fun p => if s p then z p else 0

section TheoremA

variable (N : I → Finset K) (asset : K → A) (Sig : Matrix A A ℝ) (α : I → ℝ)
  (Λ : ∀ i, Matrix (N i) (N i) ℝ)

private abbrev Mm (j : I) : Matrix (N j) (N j) ℝ := α j • placeCov asset Sig (N j) + Λ j

private abbrev Sm (i : I) : Matrix K K ℝ :=
  ∑ j ∈ Finset.univ.erase i, lift (N j) (pinv (Mm N asset Sig α Λ j))

/-- Vectors on all places which no trader is charged for. -/
private def Zs (z : K → ℝ) : Prop := ∀ j, Mm N asset Sig α Λ j *ᵥ restrict (N j) z = 0

/-- Vectors which net to zero on every group of merged places. -/
private def Ts (z : K → ℝ) : Prop :=
  ∀ p, ∑ q, (if cls N asset q = cls N asset p then z q else 0) = 0

variable {N asset Sig α Λ}

private lemma Zs_add {y z : K → ℝ} (hy : Zs N asset Sig α Λ y) (hz : Zs N asset Sig α Λ z) :
    Zs N asset Sig α Λ (y + z) := fun j => by
  have : restrict (N j) (y + z) = restrict (N j) y + restrict (N j) z := rfl
  rw [this, mulVec_add, hy j, hz j, add_zero]

private lemma Zs_sub {y z : K → ℝ} (hy : Zs N asset Sig α Λ y) (hz : Zs N asset Sig α Λ z) :
    Zs N asset Sig α Λ (y - z) := fun j => by
  have : restrict (N j) (y - z) = restrict (N j) y - restrict (N j) z := rfl
  rw [this, mulVec_sub, hy j, hz j, sub_zero]

private lemma Zs_sum {β : Type*} (s : Finset β) (f : β → K → ℝ)
    (h : ∀ b ∈ s, Zs N asset Sig α Λ (f b)) : Zs N asset Sig α Λ (∑ b ∈ s, f b) := by
  refine Finset.sum_induction f (Zs N asset Sig α Λ) (fun a b => Zs_add) (fun j => ?_) h
  have : restrict (N j) (0 : K → ℝ) = 0 := rfl
  rw [this, mulVec_zero]

variable (hS : Sig.PosDef) (hα : ∀ i, 0 < α i)
  (hdeg : ∀ k : K, 3 ≤ (Finset.univ.filter fun j : I => k ∈ N j).card)
  (hΛ : ∀ i, (Λ i).PosSemidef)
  (heq : ∀ i, Λ i = proj (N i) (pinv (Sm N asset Sig α Λ i)))

include hS hα hΛ

private lemma Mm_psd (j : I) : (Mm N asset Sig α Λ j).PosSemidef :=
  ((placeCov_posSemidef asset hS (N j)).smul (hα j).le).add (hΛ j)

private lemma Sm_psd (i : I) : (Sm N asset Sig α Λ i).PosSemidef :=
  Matrix.posSemidef_sum _ fun j _ =>
    lift_posSemidef _ (pinv_facts (Mm_psd (asset := asset) hS hα hΛ j)).2.1

private lemma Sm_quad (i : I) (z : K → ℝ) :
    z ⬝ᵥ Sm N asset Sig α Λ i *ᵥ z = ∑ j ∈ Finset.univ.erase i,
      restrict (N j) z ⬝ᵥ pinv (Mm N asset Sig α Λ j) *ᵥ restrict (N j) z := by
  rw [Sm, sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun j _ => lift_quad _ _ _

private lemma Sm_term_nonneg (j : I) (z : K → ℝ) :
    0 ≤ restrict (N j) z ⬝ᵥ pinv (Mm N asset Sig α Λ j) *ᵥ restrict (N j) z :=
  quad_nonneg (pinv_facts (Mm_psd (asset := asset) hS hα hΛ j)).2.1 _

private lemma Sm_zero_others (i : I) (z : K → ℝ) (hz : Sm N asset Sig α Λ i *ᵥ z = 0)
    (j : I) (hj : j ≠ i) : Mm N asset Sig α Λ j *ᵥ restrict (N j) z = 0 := by
  have h0 : z ⬝ᵥ Sm N asset Sig α Λ i *ᵥ z = 0 := by rw [hz, dotProduct_zero]
  rw [Sm_quad hS hα hΛ] at h0
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Sm_term_nonneg hS hα hΛ j z).1 h0 j
    (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)
  exact (pinv_mulVec_eq_zero (Mm_psd (asset := asset) hS hα hΛ j) _).1
    (quad_zero (pinv_facts (Mm_psd (asset := asset) hS hα hΛ j)).2.1 this)

private lemma Zs_Sm (i : I) {z : K → ℝ} (hz : Zs N asset Sig α Λ z) :
    Sm N asset Sig α Λ i *ᵥ z = 0 := by
  refine quad_zero (Sm_psd (asset := asset) hS hα hΛ i) ?_
  rw [Sm_quad hS hα hΛ]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [(pinv_mulVec_eq_zero (Mm_psd (asset := asset) hS hα hΛ j) _).2 (hz j), dotProduct_zero]

private lemma Mm_zero_split (j : I) (u : N j → ℝ) (hu : Mm N asset Sig α Λ j *ᵥ u = 0) :
    u ⬝ᵥ placeCov asset Sig (N j) *ᵥ u = 0 ∧ u ⬝ᵥ Λ j *ᵥ u = 0 := by
  have h0 : u ⬝ᵥ Mm N asset Sig α Λ j *ᵥ u = 0 := by rw [hu, dotProduct_zero]
  rw [Mm, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul] at h0
  have h1 := quad_nonneg (placeCov_posSemidef asset hS (N j)) u
  have h2 := quad_nonneg (hΛ j) u
  have h3 := mul_nonneg (hα j).le h1
  have h4 : α j * (u ⬝ᵥ placeCov asset Sig (N j) *ᵥ u) = 0 := by linarith
  exact ⟨(mul_eq_zero.1 h4).resolve_left (hα j).ne', by linarith⟩

include heq

/-- Theorem A (a): a zero-cost order of one trader is free for everybody. -/
private lemma Zs_embed (i : I) (y : N i → ℝ) (hy : Mm N asset Sig α Λ i *ᵥ y = 0) :
    Zs N asset Sig α Λ (embed (N i) y) := by
  have h0 := (Mm_zero_split hS hα hΛ i y hy).2
  rw [heq i, proj_quad] at h0
  have hP := pinv_facts (Sm_psd (asset := asset) hS hα hΛ i)
  have h1 := quad_zero hP.2.1 h0
  have h2 := (pinv_mulVec_eq_zero (Sm_psd (asset := asset) hS hα hΛ i) _).1 h1
  intro j
  by_cases hj : j = i
  · subst hj
    rwa [restrict_embed]
  · exact Sm_zero_others hS hα hΛ i _ h2 j hj

private lemma Zs_mask_trader {z : K → ℝ} (hz : Zs N asset Sig α Λ z) (j : I) :
    Zs N asset Sig α Λ (mask (fun p => p ∈ N j) z) := by
  have : mask (fun p => p ∈ N j) z = embed (N j) (restrict (N j) z) := by
    funext p
    by_cases h : p ∈ N j <;> simp [mask, embed, restrict, h]
  rw [this]
  exact Zs_embed hS hα hΛ heq j _ (hz j)

private lemma Zs_mask_atom {z : K → ℝ} (hz : Zs N asset Sig α Λ z) (t : Finset I) :
    Zs N asset Sig α Λ (mask (fun p => traders N p = t) z) := by
  have key : ∀ s : Finset I,
      Zs N asset Sig α Λ (mask (fun p => ∀ j ∈ s, (p ∈ N j ↔ j ∈ t)) z) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      have : mask (fun p => ∀ j ∈ (∅ : Finset I), (p ∈ N j ↔ j ∈ t)) z = z := by
        funext p; simp [mask]
      rwa [this]
    | insert a s _ ih =>
      set w := mask (fun p => ∀ j ∈ s, (p ∈ N j ↔ j ∈ t)) z with hw
      have h1 := Zs_mask_trader hS hα hΛ heq ih a
      by_cases ha : a ∈ t
      · have : mask (fun p => ∀ j ∈ insert a s, (p ∈ N j ↔ j ∈ t)) z
            = mask (fun p => p ∈ N a) w := by
          funext p
          by_cases hp : p ∈ N a <;> simp [hw, mask, Finset.forall_mem_insert, hp, ha]
        rw [this]; exact h1
      · have : mask (fun p => ∀ j ∈ insert a s, (p ∈ N j ↔ j ∈ t)) z
            = w - mask (fun p => p ∈ N a) w := by
          funext p
          by_cases hp : p ∈ N a <;> simp [hw, mask, Finset.forall_mem_insert, hp, ha]
        rw [this]; exact Zs_sub ih h1
  have : mask (fun p => traders N p = t) z
      = mask (fun p => ∀ j ∈ (Finset.univ : Finset I), (p ∈ N j ↔ j ∈ t)) z := by
    have e : ∀ p, traders N p = t ↔ ∀ j ∈ (Finset.univ : Finset I), (p ∈ N j ↔ j ∈ t) := by
      intro p
      simp [Finset.ext_iff, mem_traders]
    funext p
    simp only [mask, e p]
  rw [this]
  exact key _

omit hS hα hΛ heq in
private lemma Zs_glue (z : K → ℝ)
    (h : ∀ t, Zs N asset Sig α Λ (mask (fun p => traders N p = t) z)) :
    Zs N asset Sig α Λ z := by
  have : z = ∑ t ∈ Finset.univ.image (traders N), mask (fun p => traders N p = t) z := by
    funext p
    rw [Finset.sum_apply]
    simp [mask, Finset.sum_ite_eq]
  rw [this]
  exact Zs_sum _ _ fun t _ => h t

/-- The kernel of `S_{-i}` consists of the vectors which are free for everybody. -/
private lemma Zs_of_Sm (i : I) (z : K → ℝ) (hz : Sm N asset Sig α Λ i *ᵥ z = 0)
    (h3 : ∀ k : K, 3 ≤ (Finset.univ.filter fun j : I => k ∈ N j).card) :
    Zs N asset Sig α Λ z := by
  refine Zs_glue z fun t => ?_
  by_cases ht : ∃ p, traders N p = t
  · obtain ⟨p0, hp0⟩ := ht
    have hc : 1 < t.card := by
      have h := h3 p0
      change 3 ≤ (traders N p0).card at h
      rw [hp0] at h; omega
    obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne hc i
    have hw := Zs_embed hS hα hΛ heq j _ (Sm_zero_others hS hα hΛ i z hz j hji)
    have : mask (fun p => traders N p = t) z
        = mask (fun p => traders N p = t) (embed (N j) (restrict (N j) z)) := by
      funext p
      by_cases hp : traders N p = t
      · have : p ∈ N j := mem_traders.1 (hp ▸ hj)
        simp [mask, hp, embed, restrict, this]
      · simp [mask, hp]
    rw [this]
    exact Zs_mask_atom hS hα hΛ heq hw t
  · have : mask (fun p => traders N p = t) z = 0 := by
      funext p
      have : traders N p ≠ t := fun h => ht ⟨p, h⟩
      simp [mask, this]
    rw [this]
    intro j
    have : restrict (N j) (0 : K → ℝ) = 0 := rfl
    rw [this, mulVec_zero]

omit hα hΛ heq in
private lemma asset_sum_zero {z : K → ℝ} (hz : Ts N asset z) (T : Finset K)
    (hsup : ∀ p, p ∉ T → z p = 0) : (assetMap asset T)ᵀ *ᵥ restrict T z = 0 := by
  funext a
  have h1 : ((assetMap asset T)ᵀ *ᵥ restrict T z) a = ∑ q, if asset q = a then z q else 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ T) (fun q _ hq => by simp [hsup q hq]),
      ← Finset.sum_coe_sort T]
    simp [mulVec, dotProduct, assetMap, restrict]
  rw [h1, Pi.zero_apply,
    ← Finset.sum_fiberwise_of_maps_to (g := cls N asset) (t := Finset.univ.image (cls N asset))
      (fun q _ => Finset.mem_image_of_mem _ (Finset.mem_univ q))]
  refine Finset.sum_eq_zero fun c hc => ?_
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hc
  rw [Finset.sum_filter]
  by_cases ha : asset p = a
  · refine Eq.trans ?_ (hz p)
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : cls N asset q = cls N asset p
    · have : asset q = a := by rw [← ha]; exact congrArg Prod.snd h
      simp [h, this]
    · simp [h]
  · refine Finset.sum_eq_zero fun q _ => ?_
    by_cases h : cls N asset q = cls N asset p
    · have : asset q ≠ a := by rw [show asset q = asset p from congrArg Prod.snd h]; exact ha
      simp [h, this]
    · simp [h]

omit heq in
/-- `V_i` vanishes on merged round trips. -/
private lemma V_zero_of_Ts {z : K → ℝ} (hz : Ts N asset z) (j : I)
    (hsup : ∀ p, p ∉ N j → z p = 0) :
    placeCov asset Sig (N j) *ᵥ restrict (N j) z = 0 := by
  rw [placeCov, ← mulVec_mulVec, asset_sum_zero hS hz _ hsup, mulVec_zero]

/-- The inequality at the heart of Theorem A, for two different traders. -/
private lemma key_le {i k : I} (hik : i ≠ k) {y : K → ℝ} (hT : Ts N asset y)
    (horth : ∀ w, Zs N asset Sig α Λ w → y ⬝ᵥ w = 0)
    (hi : ∀ p, p ∉ N i → y p = 0) (hk : ∀ p, p ∉ N k → y p = 0)
    (h3 : ∀ k : K, 3 ≤ (Finset.univ.filter fun j : I => k ∈ N j).card) :
    let z := pinv (Sm N asset Sig α Λ i) *ᵥ y
    let u := restrict (N i) y
    let v := restrict (N k) y
    let a := restrict (N k) z
    let X := pinv (Mm N asset Sig α Λ k)
    u ⬝ᵥ Λ i *ᵥ u = y ⬝ᵥ z ∧ u ⬝ᵥ Λ i *ᵥ u ≤ v ⬝ᵥ Λ k *ᵥ v ∧
      (u ⬝ᵥ Λ i *ᵥ u = v ⬝ᵥ Λ k *ᵥ v → y = 0) := by
  intro z u v a X
  set S := Sm N asset Sig α Λ i with hSm
  have hSpsd : S.PosSemidef := Sm_psd (asset := asset) hS hα hΛ i
  have hSz : S *ᵥ z = y := pinv_range hSpsd y fun w hw =>
    horth w (Zs_of_Sm hS hα hΛ heq i w hw h3)
  have horthz : ∀ w, Zs N asset Sig α Λ w → z ⬝ᵥ w = 0 := by
    intro w hw
    have hPw : pinv S *ᵥ w = 0 := (pinv_mulVec_eq_zero hSpsd w).2 (Zs_Sm hS hα hΛ i hw)
    have : z ⬝ᵥ w = y ⬝ᵥ (pinv S *ᵥ w) := by
      rw [symm_dot (pinv_facts hSpsd).1]
    rw [this, hPw, dotProduct_zero]
  have hrange : ∀ j : I, ∀ x : K → ℝ, (∀ w, Zs N asset Sig α Λ w → x ⬝ᵥ w = 0) →
      Mm N asset Sig α Λ j *ᵥ (pinv (Mm N asset Sig α Λ j) *ᵥ restrict (N j) x)
        = restrict (N j) x := by
    intro j x hx
    refine pinv_range (Mm_psd (asset := asset) hS hα hΛ j) _ fun w hw => ?_
    rw [← dot_embed]
    exact hx _ (Zs_embed hS hα hΛ heq j w hw)
  have hu : u ⬝ᵥ Λ i *ᵥ u = y ⬝ᵥ z := by
    rw [heq i, proj_quad]
    have : embed (N i) u = y := embed_restrict_of_support _ _ hi
    rw [this]
  have hv : Mm N asset Sig α Λ k *ᵥ (X *ᵥ v) = v := hrange k y horth
  have hVv : placeCov asset Sig (N k) *ᵥ v = 0 := V_zero_of_Ts hS hα hΛ hT k hk
  have hMv : v ⬝ᵥ Mm N asset Sig α Λ k *ᵥ v = v ⬝ᵥ Λ k *ᵥ v := by
    rw [Mm, add_mulVec, smul_mulVec, hVv, smul_zero, zero_add]
  have hMpsd := Mm_psd (asset := asset) hS hα hΛ k
  obtain ⟨hXt, hXpsd, hcomm, -, -⟩ := pinv_facts hMpsd
  have hXv : X *ᵥ (Mm N asset Sig α Λ k *ᵥ v) = v := by
    rw [mulVec_mulVec, ← hcomm, ← mulVec_mulVec]
    exact hv
  have hyz : y ⬝ᵥ z = v ⬝ᵥ a := by
    change y ⬝ᵥ z = restrict (N k) y ⬝ᵥ restrict (N k) z
    rw [dotProduct_comm (restrict (N k) y), ← dot_embed, dotProduct_comm z,
      embed_restrict_of_support _ _ hk]
  have hzSz : z ⬝ᵥ S *ᵥ z = y ⬝ᵥ z := by rw [hSz, dotProduct_comm]
  have hsq : (a - Mm N asset Sig α Λ k *ᵥ v) ⬝ᵥ X *ᵥ (a - Mm N asset Sig α Λ k *ᵥ v)
      = a ⬝ᵥ X *ᵥ a - 2 * (v ⬝ᵥ a) + v ⬝ᵥ Mm N asset Sig α Λ k *ᵥ v := by
    have e1 : a ⬝ᵥ X *ᵥ (Mm N asset Sig α Λ k *ᵥ v) = v ⬝ᵥ a := by
      rw [hXv, dotProduct_comm]
    have e2 : (Mm N asset Sig α Λ k *ᵥ v) ⬝ᵥ X *ᵥ a = v ⬝ᵥ a := by
      rw [symm_dot hXt, hXv]
    have e3 : (Mm N asset Sig α Λ k *ᵥ v) ⬝ᵥ v = v ⬝ᵥ Mm N asset Sig α Λ k *ᵥ v :=
      dotProduct_comm _ _
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, e1, e2, hXv, e3]
    ring
  have hnn := quad_nonneg hXpsd (a - Mm N asset Sig α Λ k *ᵥ v)
  have hsplit : z ⬝ᵥ S *ᵥ z = a ⬝ᵥ X *ᵥ a + ∑ j ∈ (Finset.univ.erase i).erase k,
      restrict (N j) z ⬝ᵥ pinv (Mm N asset Sig α Λ j) *ᵥ restrict (N j) z := by
    rw [hSm, Sm_quad hS hα hΛ]
    exact (Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hik.symm, Finset.mem_univ _⟩)).symm
  have hrest : 0 ≤ ∑ j ∈ (Finset.univ.erase i).erase k,
      restrict (N j) z ⬝ᵥ pinv (Mm N asset Sig α Λ j) *ᵥ restrict (N j) z :=
    Finset.sum_nonneg fun j _ => Sm_term_nonneg hS hα hΛ j z
  have hle : u ⬝ᵥ Λ i *ᵥ u ≤ v ⬝ᵥ Λ k *ᵥ v := by
    rw [hu, ← hMv]; linarith
  refine ⟨hu, hle, fun hEq => ?_⟩
  have hr0 : ∑ j ∈ (Finset.univ.erase i).erase k,
      restrict (N j) z ⬝ᵥ pinv (Mm N asset Sig α Λ j) *ᵥ restrict (N j) z = 0 := by
    rw [hu, ← hMv] at hEq; linarith
  have hsq0 : (a - Mm N asset Sig α Λ k *ᵥ v) ⬝ᵥ X *ᵥ (a - Mm N asset Sig α Λ k *ᵥ v) = 0 := by
    rw [hu, ← hMv] at hEq; linarith
  have hXa : X *ᵥ a = v := by
    have h := quad_zero hXpsd hsq0
    rw [mulVec_sub, hXv] at h
    exact sub_eq_zero.1 h
  have ha : a = Mm N asset Sig α Λ k *ᵥ v := by
    have h := hrange k z horthz
    change Mm N asset Sig α Λ k *ᵥ (X *ᵥ a) = a at h
    rw [hXa] at h
    exact h.symm
  have hzj : ∀ j, j ≠ i → j ≠ k → restrict (N j) z = 0 := by
    intro j hji hjk
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Sm_term_nonneg hS hα hΛ j z).1 hr0 j
      (Finset.mem_erase.2 ⟨hjk, Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩⟩)
    have hM0 := (pinv_mulVec_eq_zero (Mm_psd (asset := asset) hS hα hΛ j) _).1
      (quad_zero (pinv_facts (Mm_psd (asset := asset) hS hα hΛ j)).2.1 h0)
    have := horthz _ (Zs_embed hS hα hΛ heq j _ hM0)
    rw [dot_embed] at this
    exact dotProduct_self_eq_zero.1 this
  have ha0 : a = 0 := by
    funext p
    have hc : ({i, k} : Finset I).card < (traders N p.val).card :=
      lt_of_le_of_lt Finset.card_le_two (h3 p.val)
    obtain ⟨j, hj, hjn⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hjn
    have := congrFun (hzj j hjn.1 hjn.2) ⟨p.val, mem_traders.1 hj⟩
    exact this
  have hv0 : v = 0 := by rw [← hXa, ha0, mulVec_zero]
  rw [← embed_restrict_of_support (N k) y hk]
  change embed (N k) v = 0
  rw [hv0]
  funext p
  simp [embed]

include hdeg in
/-- Vectors which are free for everybody net to zero on every merged place. -/
private lemma Ts_of_Zs {w : K → ℝ} (hwZ : Zs N asset Sig α Λ w) : Ts N asset w := by
  intro p
  obtain ⟨j, hj⟩ : ∃ j, j ∈ traders N p := by
    refine Finset.card_pos.1 ?_
    have := hdeg p
    change 3 ≤ (traders N p).card at this
    omega
  have hmz := Zs_mask_atom hS hα hΛ heq hwZ (traders N p) j
  have h0 := (Mm_zero_split hS hα hΛ j _ hmz).1
  have h1 := congrFun (placeCov_quad_zero asset hS _ _ h0) (asset p)
  rw [Pi.zero_apply] at h1
  refine Eq.trans ?_ h1
  have e : ((assetMap asset (N j))ᵀ *ᵥ
        restrict (N j) (mask (fun q => traders N q = traders N p) w)) (asset p)
      = ∑ q ∈ N j, if asset q = asset p then
          mask (fun q => traders N q = traders N p) w q else 0 := by
    rw [← Finset.sum_coe_sort (N j)]
    simp [mulVec, dotProduct, assetMap, restrict]
  rw [e, Finset.sum_subset (Finset.subset_univ (N j))]
  · refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h1 : asset q = asset p <;> by_cases h2 : traders N q = traders N p <;>
      simp [cls, mask, h1, h2]
  · intro q _ hq
    have : traders N q ≠ traders N p := fun h => hq (mem_traders.1 (h ▸ hj))
    simp [mask, this]

include hdeg in
/-- Theorem A, the main part: merged round trips are free for everybody. -/
private lemma Zs_of_Ts {z : K → ℝ} (hz : Ts N asset z) : Zs N asset Sig α Λ z := by
  refine Zs_glue z fun t => ?_
  by_cases ht : ∃ p, traders N p = t
  swap
  · have : mask (fun p => traders N p = t) z = 0 := by
      funext p
      have : traders N p ≠ t := fun h => ht ⟨p, h⟩
      simp [mask, this]
    rw [this]
    intro j
    have : restrict (N j) (0 : K → ℝ) = 0 := rfl
    rw [this, mulVec_zero]
  obtain ⟨p0, hp0⟩ := ht
  have hc : 1 < t.card := by
    have h := hdeg p0
    change 3 ≤ (traders N p0).card at h
    rw [hp0] at h; omega
  obtain ⟨i, hi, k, hk, hik⟩ := Finset.one_lt_card.1 hc
  set y := mask (fun p => traders N p = t) z with hy
  have hyT : Ts N asset y := by
    intro p
    by_cases hp : traders N p = t
    · refine Eq.trans ?_ (hz p)
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h : cls N asset q = cls N asset p
      · have : traders N q = t := by rw [← hp]; exact congrArg Prod.fst h
        simp [h, hy, mask, this]
      · simp [h]
    · refine Finset.sum_eq_zero fun q _ => ?_
      by_cases h : cls N asset q = cls N asset p
      · have : traders N q ≠ t := by
          rw [show traders N q = traders N p from congrArg Prod.fst h]; exact hp
        simp [h, hy, mask, this]
      · simp [h]
  set S := Sm N asset Sig α Λ i with hSm
  have hSpsd : S.PosSemidef := Sm_psd (asset := asset) hS hα hΛ i
  obtain ⟨hPt, -, hcomm, hSPS, -⟩ := pinv_facts hSpsd
  set y' := S *ᵥ (pinv S *ᵥ y) with hy'
  set w := y - y' with hw
  have hwS : S *ᵥ w = 0 := by
    have e : S * (S * pinv S) = S := by rw [hcomm, ← Matrix.mul_assoc, hSPS]
    rw [hw, mulVec_sub, hy', mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, e, sub_self]
  have hwZ : Zs N asset Sig α Λ w := Zs_of_Sm hS hα hΛ heq i w hwS hdeg
  have horth : ∀ x, Zs N asset Sig α Λ x → y' ⬝ᵥ x = 0 := by
    intro x hx
    rw [dotProduct_comm, hy', symm_dot (psd_transpose hSpsd), Zs_Sm hS hα hΛ i hx,
      zero_dotProduct]
  have hsupp : ∀ p, traders N p ≠ t → y' p = 0 := by
    have hu : Zs N asset Sig α Λ (y' - mask (fun p => traders N p = t) y') := by
      have : y' - mask (fun p => traders N p = t) y'
          = mask (fun p => traders N p = t) w - w := by
        funext p
        by_cases hp : traders N p = t <;> simp [mask, hw, hy, hp]
      rw [this]
      exact Zs_sub (Zs_mask_atom hS hα hΛ heq hwZ t) hwZ
    have h0 := horth _ hu
    have e : y' ⬝ᵥ (y' - mask (fun p => traders N p = t) y')
        = ∑ p, if traders N p = t then 0 else y' p * y' p := by
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : traders N p = t <;> simp [mask, hp]
    rw [e] at h0
    intro p hp
    have := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => by
      split_ifs
      · exact le_rfl
      · exact mul_self_nonneg _).1 h0 p (Finset.mem_univ _)
    rw [if_neg hp] at this
    exact mul_self_eq_zero.1 this
  have hNi : ∀ j ∈ t, ∀ p, p ∉ N j → y' p = 0 := by
    intro j hj p hp
    exact hsupp p fun h => hp (mem_traders.1 (h ▸ hj))
  have hyT' : Ts N asset y' := by
    intro p
    have hZT : ∀ q, cls N asset q = cls N asset p → y' q = y q - w q := by
      intro q _; simp [hw]
    have hwT := Ts_of_Zs hS hα hdeg hΛ heq hwZ p
    calc ∑ q, (if cls N asset q = cls N asset p then y' q else 0)
        = ∑ q, ((if cls N asset q = cls N asset p then y q else 0)
            - (if cls N asset q = cls N asset p then w q else 0)) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          by_cases h : cls N asset q = cls N asset p
          · simp [h, hZT q h]
          · simp [h]
      _ = 0 := by rw [Finset.sum_sub_distrib, hyT p, hwT, sub_zero]
  have h1 := key_le hS hα hΛ heq hik hyT' horth (hNi i hi) (hNi k hk) hdeg
  have h2 := key_le hS hα hΛ heq hik.symm hyT' horth (hNi k hk) (hNi i hi) hdeg
  have hy0 : y' = 0 := h1.2.2 (le_antisymm h1.2.1 h2.2.1)
  have : y = w := by rw [hw, hy0, sub_zero]
  rw [this]
  exact hwZ

end TheoremA

/-- **At most one equilibrium, singular price impacts included.** Every place is traded by at
least three traders, `Sig` is positive definite, `V_i = C_i Sig C_iᵀ`, `α_i > 0`. Then equation
(15), with both inverses read as Moore-Penrose inverses, has at most one positive semidefinite
solution. -/
theorem global_uniqueness_pseudoinverse
    (N : I → Finset K) (asset : K → A) (Sig : Matrix A A ℝ) (hS : Sig.PosDef)
    (α : I → ℝ) (hα : ∀ i, 0 < α i)
    (hdeg : ∀ k : K, 3 ≤ (Finset.univ.filter fun j : I => k ∈ N j).card)
    {Λ Λ' : ∀ i, Matrix (N i) (N i) ℝ}
    (hΛ : IsSolution15 N α (fun i => placeCov asset Sig (N i)) Λ)
    (hΛ' : IsSolution15 N α (fun i => placeCov asset Sig (N i)) Λ') :
    Λ = Λ' := by
  classical
  -- the merged places
  let Q := {c // c ∈ Finset.univ.image (cls N asset)}
  let q : K → Q := fun p => ⟨cls N asset p, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩
  have hq : ∀ m : Q, ∃ p, q p = m := by
    rintro ⟨c, hc⟩
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨p, rfl⟩
  have hqN : ∀ p p' j, q p = q p' → (p ∈ N j ↔ p' ∈ N j) := by
    intro p p' j h
    have : traders N p = traders N p' := congrArg (fun c : Q => c.val.1) h
    simpa [mem_traders] using Finset.ext_iff.1 this j
  let Ns : I → Finset Q := fun i => (N i).image q
  have hNs : ∀ i p, q p ∈ Ns i ↔ p ∈ N i := by
    intro i p
    constructor
    · intro h
      obtain ⟨p', hp', e⟩ := Finset.mem_image.1 h
      exact (hqN p' p i e).1 hp'
    · exact fun h => Finset.mem_image_of_mem _ h
  let size : Q → ℝ := fun m => ((Finset.univ.filter fun p => q p = m).card : ℝ)
  have hsize : ∀ m, size m ≠ 0 := by
    intro m
    obtain ⟨p, hp⟩ := hq m
    have : 0 < (Finset.univ.filter fun p => q p = m).card :=
      Finset.card_pos.2 ⟨p, by simp [hp]⟩
    show ((Finset.univ.filter fun p => q p = m).card : ℝ) ≠ 0
    exact_mod_cast this.ne'
  let Bg : Matrix K Q ℝ := Matrix.of fun p m => if q p = m then 1 else 0
  let Rg : Matrix Q K ℝ := Matrix.of fun m p => if q p = m then (size m)⁻¹ else 0
  have hsum : ∀ (m m' : Q),
      ∑ p, Rg m p * Bg p m' = (1 : Matrix Q Q ℝ) m m' := by
    intro m m'
    by_cases h : m = m'
    · subst h
      have e : ∀ p, Rg m p * Bg p m = if q p = m then (size m)⁻¹ else 0 := by
        intro p; by_cases hp : q p = m <;> simp [Rg, Bg, hp]
      simp only [e, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, Matrix.one_apply_eq]
      exact mul_inv_cancel₀ (hsize m)
    · rw [Matrix.one_apply_ne h]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hp : q p = m
      · simp [Bg, hp, h]
      · simp [Rg, hp]
  have hHg : ∀ p p', (Bg * Rg) p p' = (Bg * Rg) p' p := by
    have e : ∀ p p', (Bg * Rg) p p' = if q p = q p' then (size (q p'))⁻¹ else 0 := by
      intro p p'
      rw [Matrix.mul_apply, Finset.sum_eq_single (q p)]
      · simp [Bg, Rg, eq_comm]
        split_ifs with h <;> simp [h]
      · intro m _ hm; simp [Bg, Ne.symm hm]
      · simp
    intro p p'
    rw [e, e]
    by_cases h : q p = q p'
    · rw [if_pos h, if_pos h.symm, h]
    · rw [if_neg h, if_neg (Ne.symm h)]
  have hRBg : Rg * Bg = 1 := by
    ext m m'
    rw [Matrix.mul_apply]; exact hsum m m'
  -- the local matrices
  let B : ∀ i, Matrix (N i) (Ns i) ℝ := fun i => Bg.submatrix Subtype.val Subtype.val
  let R : ∀ i, Matrix (Ns i) (N i) ℝ := fun i => Rg.submatrix Subtype.val Subtype.val
  have hRB : ∀ i, R i * B i = 1 := by
    intro i
    ext m m'
    have h1 : (R i * B i) m m' = ∑ p ∈ N i, Rg m.val p * Bg p m'.val := by
      rw [← Finset.sum_coe_sort (N i)]; rfl
    have h2 : ∑ p ∈ N i, Rg m.val p * Bg p m'.val = ∑ p, Rg m.val p * Bg p m'.val := by
      refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
      have : q p ≠ m.val := fun h => hp ((hNs i p).1 (h ▸ m.property))
      simp [Rg, this]
    rw [h1, h2, hsum]
    exact congrFun (congrFun (Matrix.submatrix_one _ Subtype.val_injective) m) m'
  have hH : ∀ i, (B i * R i)ᵀ = B i * R i := by
    intro i
    ext p p'
    have e : ∀ a b : N i, (B i * R i) a b = (Bg * Rg) a.val b.val := by
      intro a b
      have h1 : (B i * R i) a b = ∑ m ∈ Ns i, Bg a.val m * Rg m b.val := by
        rw [← Finset.sum_coe_sort (Ns i)]; rfl
      rw [h1, Matrix.mul_apply]
      refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_
      have : q a.val ≠ m := fun h => hm (h ▸ (hNs i a.val).2 a.property)
      simp [Bg, this]
    rw [Matrix.transpose_apply, e, e, hHg]
  let Vs : ∀ i, Matrix (Ns i) (Ns i) ℝ := fun i =>
    Sig.submatrix (fun m => m.val.val.2) (fun m => m.val.val.2)
  have hVs : ∀ i, (Vs i).PosSemidef := fun i => hS.posSemidef.submatrix _
  have hVB : ∀ i, placeCov asset Sig (N i) = B i * Vs i * (B i)ᵀ := by
    intro i
    ext k l
    have hkm : q k.val ∈ Ns i := (hNs i _).2 k.property
    have hlm : q l.val ∈ Ns i := (hNs i _).2 l.property
    have e : (B i * Vs i * (B i)ᵀ) k l = Vs i ⟨q k.val, hkm⟩ ⟨q l.val, hlm⟩ := by
      have eB : ∀ (a : N i) (ha : q a.val ∈ Ns i) (m : Ns i),
          B i a m = if m = ⟨q a.val, ha⟩ then 1 else 0 := by
        intro a ha m
        simp [B, Bg, Subtype.ext_iff, eq_comm]
      simp [Matrix.mul_apply, eB k hkm, eB l hlm]
    rw [e, placeCov_apply]
    rfl
  have hdegs : ∀ m : Q, 3 ≤ (Finset.univ.filter fun j : I => m ∈ Ns j).card := by
    intro m
    obtain ⟨p, rfl⟩ := hq m
    simp only [hNs]
    exact hdeg p
  -- Theorem B: every solution comes from a positive definite solution of the merged market
  have merged : ∀ Λ : ∀ i, Matrix (N i) (N i) ℝ,
      IsSolution15 N α (fun i => placeCov asset Sig (N i)) Λ →
      ∃ L : ∀ i, Matrix (Ns i) (Ns i) ℝ, IsMR17Eq Ns α Vs L ∧ ∀ i, Λ i = B i * L i * (B i)ᵀ := by
    intro Λ hsol
    obtain ⟨hΛ, heq⟩ := hsol
    let L : ∀ i, Matrix (Ns i) (Ns i) ℝ := fun i => R i * Λ i * (R i)ᵀ
    have hΛt : ∀ i, (Λ i)ᵀ = Λ i := fun i => psd_transpose (hΛ i)
    have hΛH : ∀ i, Λ i * (B i * R i) = Λ i := by
      intro i
      refine Matrix.ext_of_mulVec_single fun c => ?_
      set w : N i → ℝ := Pi.single c 1
      set x := w - (B i * R i) *ᵥ w with hx
      have hRx : R i *ᵥ x = 0 := by
        rw [hx, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, hRB, Matrix.one_mul, sub_self]
      have hxT : Ts N asset (embed (N i) x) := by
        intro p
        by_cases hp : p ∈ N i
        · have hm : q p ∈ Ns i := (hNs i p).2 hp
          have h0 := congrFun hRx ⟨q p, hm⟩
          have h1 : (R i *ᵥ x) ⟨q p, hm⟩ = ∑ p' ∈ N i, Rg (q p) p' * embed (N i) x p' := by
            rw [← Finset.sum_coe_sort (N i)]
            exact Finset.sum_congr rfl fun a _ => by simp [R, embed, a.property]
          have h2 : ∑ p' ∈ N i, Rg (q p) p' * embed (N i) x p'
              = (size (q p))⁻¹ * ∑ p', if cls N asset p' = cls N asset p
                  then embed (N i) x p' else 0 := by
            rw [Finset.mul_sum, Finset.sum_subset (Finset.subset_univ (N i))]
            · refine Finset.sum_congr rfl fun p' _ => ?_
              have : q p' = q p ↔ cls N asset p' = cls N asset p := Subtype.ext_iff
              by_cases h : q p' = q p
              · simp [Rg, h, this.1 h]
              · simp [Rg, h, mt this.2 h]
            · intro p' _ hp'
              simp [embed, hp']
          rw [h1, h2, Pi.zero_apply] at h0
          exact (mul_eq_zero.1 h0).resolve_left (inv_ne_zero (hsize _))
        · refine Finset.sum_eq_zero fun p' _ => ?_
          split_ifs with h
          · have : q p' = q p := Subtype.ext h
            have : p' ∉ N i := fun h' => hp ((hqN p' p i this).1 h')
            simp [embed, this]
          · rfl
      have hZ := Zs_of_Ts hS hα hdeg hΛ heq hxT
      have hM := hZ i
      rw [restrict_embed] at hM
      have h0 := quad_zero (hΛ i) (Mm_zero_split hS hα hΛ i x hM).2
      rw [hx, mulVec_sub, sub_eq_zero] at h0
      rw [← mulVec_mulVec]
      exact h0.symm
    have hBLB : ∀ i, B i * L i * (B i)ᵀ = Λ i := by
      intro i
      have h2 : (B i * R i) * Λ i = Λ i := by
        have := congrArg Matrix.transpose (hΛH i)
        rwa [Matrix.transpose_mul, hH, hΛt] at this
      calc B i * L i * (B i)ᵀ = (B i * R i) * Λ i * (B i * R i)ᵀ := by
            simp only [L, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Λ i := by rw [hH, h2, hΛH]
    have hLpsd : ∀ i, (L i).PosSemidef := by
      intro i
      have h := (hΛ i).mul_mul_conjTranspose_same (R i)
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    -- positive definiteness of the merged price impacts
    have hLpd : ∀ i, (L i).PosDef := by
      intro i
      refine Matrix.PosDef.of_dotProduct_mulVec_pos (hLpsd i).1 fun m hm => ?_
      rw [star_trivial]
      refine lt_of_le_of_ne (quad_nonneg (hLpsd i) m) fun h0 => hm ?_
      set y := (R i)ᵀ *ᵥ m with hy
      have hBy : (B i)ᵀ *ᵥ y = m := by
        rw [hy, mulVec_mulVec, ← Matrix.transpose_mul, hRB, Matrix.transpose_one, one_mulVec]
      have hy0 : y ⬝ᵥ Λ i *ᵥ y = 0 := by
        have e : m ⬝ᵥ L i *ᵥ m = y ⬝ᵥ Λ i *ᵥ y := by
          simp only [L]
          rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
        rw [← e, ← h0]
      set Ey := embed (N i) y with hEy
      have horth : ∀ w, Zs N asset Sig α Λ w → Ey ⬝ᵥ w = 0 := by
        intro w hw
        have hwT := Ts_of_Zs hS hα hdeg hΛ heq hw
        have hRw : Rg *ᵥ w = 0 := by
          funext c
          obtain ⟨p, rfl⟩ := hq c
          have h1 : (Rg *ᵥ w) (q p) = (size (q p))⁻¹ *
              ∑ p', if cls N asset p' = cls N asset p then w p' else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p' _ => ?_
            have : q p' = q p ↔ cls N asset p' = cls N asset p := Subtype.ext_iff
            by_cases h : q p' = q p
            · simp [Rg, h, this.1 h]
            · simp [Rg, h, mt this.2 h]
          rw [h1, hwT p, mul_zero, Pi.zero_apply]
        have hE : Ey = Rgᵀ *ᵥ embed (Ns i) m := by
          funext p
          have h1 : (Rgᵀ *ᵥ embed (Ns i) m) p = (size (q p))⁻¹ * embed (Ns i) m (q p) := by
            simp [mulVec, dotProduct, Rg]
          rw [h1]
          by_cases hp : p ∈ N i
          · have hm : q p ∈ Ns i := (hNs i p).2 hp
            have h2 : y ⟨p, hp⟩ = (size (q p))⁻¹ * m ⟨q p, hm⟩ := by
              have : ∀ c : Ns i, (R i)ᵀ ⟨p, hp⟩ c * m c
                  = if c = ⟨q p, hm⟩ then (size (q p))⁻¹ * m c else 0 := by
                intro c
                by_cases h : c = ⟨q p, hm⟩
                · subst h; simp [R, Rg]
                · have : q p ≠ c.val := fun e => h (Subtype.ext e.symm)
                  simp [R, Rg, h, this]
              rw [hy]
              simp only [mulVec, dotProduct, this]
              simp
            simp [hEy, embed, hp, hm, h2]
          · have hm : q p ∉ Ns i := fun h => hp ((hNs i p).1 h)
            simp [hEy, embed, hp, hm]
        rw [hE, mulVec_transpose, ← dotProduct_mulVec, hRw, dotProduct_zero]
      have hSpsd := Sm_psd (asset := asset) hS hα hΛ i
      have hPE : pinv (Sm N asset Sig α Λ i) *ᵥ Ey = 0 := by
        rw [heq i, proj_quad] at hy0
        exact quad_zero (pinv_facts hSpsd).2.1 hy0
      have hEy0 : Ey = 0 := by
        have h := pinv_range hSpsd Ey fun w hw =>
          horth w (Zs_of_Sm hS hα hΛ heq i w hw hdeg)
        rw [hPE, mulVec_zero] at h
        exact h.symm
      have : y = 0 := by
        rw [← restrict_embed (N i) y, ← hEy, hEy0]; rfl
      rw [← hBy, this, mulVec_zero]
    let Ss : I → Matrix Q Q ℝ := fun i => resPrec Ns α Vs L i
    have hN : ∀ j, (α j • Vs j + L j).PosDef := fun j =>
      Matrix.PosDef.posSemidef_add ((hVs j).smul (hα j).le) (hLpd j)
    have hSsum : ∀ i, Ss i = ∑ j ∈ Finset.univ.erase i, lift (Ns j) (α j • Vs j + L j)⁻¹ :=
      fun i => rfl
    have hSs : ∀ i, (Ss i).PosDef := by
      intro i
      have hpsd : ∀ j, (lift (Ns j) (α j • Vs j + L j)⁻¹).PosSemidef := fun j =>
        lift_posSemidef _ (hN j).inv.posSemidef
      have hSpsd : (Ss i).PosSemidef := by
        rw [hSsum]; exact Matrix.posSemidef_sum _ fun j _ => hpsd j
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hSpsd.1 fun v hv => ?_
      rw [star_trivial]
      obtain ⟨c, hc⟩ := Function.ne_iff.1 hv
      have h1 : 1 < (Finset.univ.filter fun j : I => c ∈ Ns j).card := by
        have := hdegs c; omega
      obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne h1 i
      have hcj : c ∈ Ns j := (Finset.mem_filter.1 hj).2
      have hne : restrict (Ns j) v ≠ 0 := fun h => hc (congrFun h ⟨c, hcj⟩)
      have hpos := (hN j).inv.dotProduct_mulVec_pos hne
      rw [star_trivial, ← lift_quad] at hpos
      rw [hSsum, sum_mulVec, dotProduct_sum]
      exact lt_of_lt_of_le hpos (Finset.single_le_sum
        (f := fun j => v ⬝ᵥ lift (Ns j) (α j • Vs j + L j)⁻¹ *ᵥ v)
        (fun j _ => quad_nonneg (hpsd j) v) (Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩))
    have hX : ∀ j, pinv (Mm N asset Sig α Λ j) = (R j)ᵀ * (α j • Vs j + L j)⁻¹ * R j := by
      intro j
      have hM : Mm N asset Sig α Λ j = B j * (α j • Vs j + L j) * (B j)ᵀ := by
        rw [Mm, hVB, Matrix.mul_add, Matrix.add_mul, hBLB, Matrix.mul_smul, Matrix.smul_mul]
      have hu : IsUnit (α j • Vs j + L j).det := (Matrix.isUnit_iff_isUnit_det _).1 (hN j).isUnit
      rw [hM]
      exact (isPInv_congr _ _ _ _ (hRB j) (hH j) (Matrix.mul_nonsing_inv _ hu)
        (Matrix.nonsing_inv_mul _ hu)).pinv_eq
    have hlift : ∀ (j : I) (W : Matrix (Ns j) (Ns j) ℝ),
        lift (N j) ((R j)ᵀ * W * R j) = Rgᵀ * lift (Ns j) W * Rg := by
      intro j W
      ext p p'
      have h1 : (Rgᵀ * lift (Ns j) W * Rg) p p'
          = (size (q p))⁻¹ * lift (Ns j) W (q p) (q p') * (size (q p'))⁻¹ := by
        simp [Matrix.mul_apply, Rg, ite_mul, mul_ite]
      rw [h1]
      by_cases hp : p ∈ N j
      swap
      · have hm : q p ∉ Ns j := fun h => hp ((hNs j p).1 h)
        simp [lift, hp, hm]
      by_cases hp' : p' ∈ N j
      swap
      · have hm : q p' ∉ Ns j := fun h => hp' ((hNs j p').1 h)
        simp [lift, hp', hm]
      have hm : q p ∈ Ns j := (hNs j p).2 hp
      have hm' : q p' ∈ Ns j := (hNs j p').2 hp'
      have eR : ∀ (a : K) (ha : a ∈ N j) (ha' : q a ∈ Ns j) (c : Ns j),
          R j c ⟨a, ha⟩ = if c = ⟨q a, ha'⟩ then (size (q a))⁻¹ else 0 := by
        intro a ha ha' c
        by_cases h : c = ⟨q a, ha'⟩
        · subst h; simp [R, Rg]
        · have : q a ≠ c.val := fun e => h (Subtype.ext e.symm)
          simp [R, Rg, h, this]
      simp only [lift, dif_pos hp, dif_pos hp', dif_pos hm, dif_pos hm']
      simp [Matrix.mul_apply, eR p hp hm, eR p' hp' hm', ite_mul, mul_ite]
    have hSm : ∀ i, Sm N asset Sig α Λ i = Rgᵀ * Ss i * Rg := by
      intro i
      rw [hSsum, Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [hX, hlift]
    have hP : ∀ i, pinv (Sm N asset Sig α Λ i) = Bg * (Ss i)⁻¹ * Bgᵀ := by
      intro i
      have hu : IsUnit (Ss i).det := (Matrix.isUnit_iff_isUnit_det _).1 (hSs i).isUnit
      have hHg' : (Bg * Rg)ᵀ = Bg * Rg := by
        ext p p'; exact hHg p' p
      rw [hSm]
      exact (isPInv_congr Bg Rg (Ss i)⁻¹ (Ss i) hRBg hHg' (Matrix.nonsing_inv_mul _ hu)
        (Matrix.mul_nonsing_inv _ hu)).symm.pinv_eq
    refine ⟨L, ⟨hLpd, hSs, fun i => ?_⟩, fun i => (hBLB i).symm⟩
    have hproj : proj (N i) (Bg * (Ss i)⁻¹ * Bgᵀ)
        = B i * proj (Ns i) (Ss i)⁻¹ * (B i)ᵀ := by
      ext k l
      have hk : q k.val ∈ Ns i := (hNs i _).2 k.property
      have hl : q l.val ∈ Ns i := (hNs i _).2 l.property
      have eB : ∀ (a : N i) (ha : q a.val ∈ Ns i) (c : Ns i),
          B i a c = if c = ⟨q a.val, ha⟩ then 1 else 0 := by
        intro a ha c
        simp [B, Bg, Subtype.ext_iff, eq_comm]
      have h1 : (Bg * (Ss i)⁻¹ * Bgᵀ) k.val l.val = (Ss i)⁻¹ (q k.val) (q l.val) := by
        simp [Matrix.mul_apply, Bg]
      simp [proj, h1, Matrix.mul_apply, eB k hk, eB l hl]
    have h : B i * L i * (B i)ᵀ = B i * proj (Ns i) (Ss i)⁻¹ * (B i)ᵀ := by
      rw [hBLB, ← hproj, ← hP]; exact heq i
    have cancel : ∀ W : Matrix (Ns i) (Ns i) ℝ, R i * (B i * W * (B i)ᵀ) * (R i)ᵀ = W := by
      intro W
      calc R i * (B i * W * (B i)ᵀ) * (R i)ᵀ = (R i * B i) * W * (R i * B i)ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = W := by rw [hRB, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have := congrArg (fun Z => R i * Z * (R i)ᵀ) h
    simpa only [cancel] using this
  obtain ⟨L, hL, hLe⟩ := merged Λ hΛ
  obtain ⟨L', hL', hLe'⟩ := merged Λ' hΛ'
  have : L = L' := global_uniqueness_singular_V Ns α Vs hα hVs hdegs hL hL'
  funext i
  rw [hLe i, hLe' i, this]

end Singular

/-! ## A market which meets all hypotheses -/

section Example

private abbrev J (n : Type*) : Matrix n n ℝ := Matrix.of fun _ _ => 1

private lemma J_posSemidef (n : Type*) [Fintype n] : (J n).PosSemidef := by
  have h := Matrix.posSemidef_vecMulVec_self_star (fun _ : n => (1 : ℝ))
  have e : J n = vecMulVec (fun _ : n => (1 : ℝ)) (star fun _ : n => (1 : ℝ)) := by
    ext; simp [vecMulVec_apply]
  rwa [e]

/-- One asset with variance 1, two exchanges, three traders who use both, `α_i = 1`. All
hypotheses of `global_uniqueness_pseudoinverse` hold, and the solution with all entries of every
price impact equal to 1 is singular. -/
theorem example_pseudoinverse_valid :
    let N : Fin 3 → Finset (Fin 2) := fun _ => Finset.univ
    let asset : Fin 2 → Fin 1 := fun _ => 0
    let Sig : Matrix (Fin 1) (Fin 1) ℝ := 1
    let α : Fin 3 → ℝ := fun _ => 1
    let Λ : ∀ i, Matrix (N i) (N i) ℝ := fun i => J (N i)
    Sig.PosDef ∧ (∀ i, 0 < α i) ∧
    (∀ k : Fin 2, 3 ≤ (Finset.univ.filter fun j : Fin 3 => k ∈ N j).card) ∧
    IsSolution15 N α (fun i => placeCov asset Sig (N i)) Λ ∧ ¬ (Λ 0).PosDef := by
  intro N asset Sig α Λ
  have hcard : Fintype.card (Finset.univ : Finset (Fin 2)) = 2 := by simp
  have hV : ∀ i, placeCov asset Sig (N i) = J (N i) := by
    intro i; ext k l; rw [placeCov_apply]; simp [Sig, asset]
  have hJJ : ∀ a b : ℝ, (a • J (Finset.univ : Finset (Fin 2))) * (b • J _)
      = (2 * a * b) • J _ := by
    intro a b
    ext k l
    simp [Matrix.mul_apply]
    ring
  have hJt : ∀ a : ℝ, (a • J (Finset.univ : Finset (Fin 2)))ᵀ = a • J _ := by
    intro a; ext; simp
  have hM : pinv ((2 : ℝ) • J (Finset.univ : Finset (Fin 2))) = (1 / 8 : ℝ) • J _ := by
    refine IsPInv.pinv_eq ⟨?_, ?_, ?_, ?_⟩
    all_goals simp only [hJJ, hJt]
    all_goals norm_num
  have hJJ2 : ∀ a b : ℝ, (a • J (Fin 2)) * (b • J (Fin 2)) = (2 * a * b) • J (Fin 2) := by
    intro a b
    ext k l
    simp [Matrix.mul_apply]
    ring
  have hJt2 : ∀ a : ℝ, (a • J (Fin 2))ᵀ = a • J (Fin 2) := by intro a; ext; simp
  have hS : pinv ((1 / 4 : ℝ) • J (Fin 2)) = (1 : ℝ) • J (Fin 2) := by
    refine IsPInv.pinv_eq ⟨?_, ?_, ?_, ?_⟩
    all_goals simp only [hJJ2, hJt2]
    all_goals norm_num
  have hsum : ∀ i : Fin 3, (∑ j ∈ Finset.univ.erase i,
      lift (N j) (pinv (α j • placeCov asset Sig (N j) + Λ j))) = (1 / 4 : ℝ) • J (Fin 2) := by
    intro i
    have e : ∀ j : Fin 3, lift (N j) (pinv (α j • placeCov asset Sig (N j) + Λ j))
        = (1 / 8 : ℝ) • J (Fin 2) := by
      intro j
      have : α j • placeCov asset Sig (N j) + Λ j = (2 : ℝ) • J (N j) := by
        rw [hV j]; ext; simp [α, Λ]; norm_num
      rw [this]
      change lift Finset.univ (pinv ((2 : ℝ) • J (Finset.univ : Finset (Fin 2)))) = _
      rw [hM]
      ext k l; simp [lift]
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i)]
    ext k l; simp; norm_num
  have hdeg : ∀ k : Fin 2, 3 ≤ (Finset.univ.filter fun j : Fin 3 => k ∈ N j).card := by
    intro k
    show 3 ≤ (Finset.univ.filter fun _ : Fin 3 => k ∈ (Finset.univ : Finset (Fin 2))).card
    simp
  refine ⟨Matrix.PosDef.one, fun _ => one_pos, hdeg, ⟨fun i => J_posSemidef _,
    fun i => ?_⟩, ?_⟩
  · rw [hsum, hS, one_smul]
    ext k l; simp [proj, Λ]
  · intro h
    let v : N 0 → ℝ := fun k => if k.val = 0 then 1 else -1
    have hv : v ≠ 0 := fun h => by
      have := congrFun h ⟨0, Finset.mem_univ _⟩
      simp [v] at this
    have h1 := h.dotProduct_mulVec_pos hv
    have h2 : Λ 0 *ᵥ v = 0 := by
      funext k
      have : ∑ q : (Finset.univ : Finset (Fin 2)), v q = 0 := by
        have := Finset.sum_coe_sort (Finset.univ : Finset (Fin 2))
          (fun q => if q = 0 then (1 : ℝ) else -1)
        rw [this]; simp [Fin.sum_univ_two]
      simp only [mulVec, dotProduct, Λ, Matrix.of_apply, one_mul, Pi.zero_apply]
      exact this
    rw [h2, dotProduct_zero] at h1
    exact lt_irrefl _ h1

end Example

/-! ## A market without a solution: four exchanges, one asset, one dealer for each pair -/

section Symmetry

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

private lemma IsPInv.submatrix' {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {A B : Matrix n n ℝ} (h : IsPInv A B) (e : m ≃ n) :
    IsPInv (A.submatrix e e) (B.submatrix e e) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [submatrix_mul_equiv, submatrix_mul_equiv, h1]
  · rw [submatrix_mul_equiv, submatrix_mul_equiv, h2]
  · rw [submatrix_mul_equiv, transpose_submatrix, h3]
  · rw [submatrix_mul_equiv, transpose_submatrix, h4]

/-- Relabelling places and traders of a solution of (15) gives a solution. -/
private lemma IsSolution15.relabel {N : I → Finset K} {α : I → ℝ}
    {V Λ : ∀ i, Matrix (N i) (N i) ℝ} (hsol : IsSolution15 N α V Λ)
    (hV : ∀ i, (V i).PosSemidef) (hα : ∀ i, 0 ≤ α i)
    (σ : Equiv.Perm K) (τ : Equiv.Perm I)
    (e : ∀ i, N i ≃ N (τ i)) (he : ∀ i p, (e i p).val = σ p.val)
    (hN : ∀ i p, σ p ∈ N (τ i) ↔ p ∈ N i)
    (hατ : ∀ i, α (τ i) = α i) (hVτ : ∀ i, V i = (V (τ i)).submatrix (e i) (e i)) :
    IsSolution15 N α V (fun i => (Λ (τ i)).submatrix (e i) (e i)) := by
  obtain ⟨hΛ, heq⟩ := hsol
  refine ⟨fun i => (hΛ _).submatrix _, fun i => ?_⟩
  set X : ∀ j, Matrix (N j) (N j) ℝ := fun j => pinv (α j • V j + Λ j)
  have hX : ∀ j, pinv (α j • V j + (Λ (τ j)).submatrix (e j) (e j))
      = (X (τ j)).submatrix (e j) (e j) := by
    intro j
    have hM : (α (τ j) • V (τ j) + Λ (τ j)).PosSemidef := ((hV _).smul (hα _)).add (hΛ _)
    have h1 := (isPInv_pinv hM.1).submatrix' (e j)
    have h2 : (α (τ j) • V (τ j) + Λ (τ j)).submatrix (e j) (e j)
        = α j • V j + (Λ (τ j)).submatrix (e j) (e j) := by
      rw [hατ, hVτ j]; rfl
    rw [h2] at h1
    exact h1.pinv_eq
  have hl : ∀ j, lift (N j) ((X (τ j)).submatrix (e j) (e j))
      = (lift (N (τ j)) (X (τ j))).submatrix σ σ := by
    intro j
    ext p p'
    by_cases hp : p ∈ N j
    swap
    · have := mt (hN j p).1 hp
      simp [lift, hp, this]
    by_cases hp' : p' ∈ N j
    swap
    · have := mt (hN j p').1 hp'
      simp [lift, hp', this]
    have h1 := (hN j p).2 hp
    have h2 := (hN j p').2 hp'
    have e1 : e j ⟨p, hp⟩ = ⟨σ p, h1⟩ := Subtype.ext (he _ _)
    have e2 : e j ⟨p', hp'⟩ = ⟨σ p', h2⟩ := Subtype.ext (he _ _)
    simp [lift, hp, hp', h1, h2, e1, e2]
  have hSum : (∑ j ∈ Finset.univ.erase i,
        lift (N j) (pinv (α j • V j + (Λ (τ j)).submatrix (e j) (e j))))
      = (∑ j ∈ Finset.univ.erase (τ i), lift (N j) (X j)).submatrix σ σ := by
    have h1 : ∑ j ∈ Finset.univ.erase (τ i), lift (N j) (X j)
        = ∑ j ∈ Finset.univ.erase i, lift (N (τ j)) (X (τ j)) := by
      refine (Finset.sum_equiv τ (fun j => ?_) (fun j _ => rfl)).symm
      simp [τ.injective.eq_iff]
    rw [h1]
    ext p p'
    simp only [submatrix_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hX, hl, submatrix_apply]
  have hP : (∑ j ∈ Finset.univ.erase (τ i), lift (N j) (X j)).PosSemidef :=
    Matrix.posSemidef_sum _ fun j _ =>
      lift_posSemidef _ (pinv_facts (((hV j).smul (hα j)).add (hΛ j))).2.1
  rw [hSum, ((isPInv_pinv hP.1).submatrix' σ).pinv_eq]
  change (Λ (τ i)).submatrix (e i) (e i) = _
  rw [heq (τ i)]
  ext k l
  simp [proj, he, X]

end Symmetry

section FourExchanges

/-- The six dealers: one for each pair of the four exchanges. -/
abbrev Pair := {s : Finset (Fin 4) // s.card = 2}

private abbrev N4 : Pair → Finset (Fin 4) := fun e => e.val

private abbrev V4 : ∀ e : Pair, Matrix (N4 e) (N4 e) ℝ :=
  fun e => placeCov (fun _ : Fin 4 => (0 : Fin 1)) 1 (N4 e)

private lemma V4_eq (e : Pair) : V4 e = J (N4 e) := by
  ext k l; rw [V4, placeCov_apply]; simp

set_option maxHeartbeats 800000 in
/-- Four exchanges for one asset with variance 1 and one dealer with `α = 1` for each of the six
pairs: every exchange has three traders, and equation (15) has no solution. -/
theorem no_solution_four_exchanges :
    (∀ k : Fin 4, 3 ≤ (Finset.univ.filter fun e : Pair => k ∈ e.val).card) ∧
    ¬ ∃ Λ : ∀ e : Pair, Matrix e.val e.val ℝ,
      IsSolution15 (fun e : Pair => e.val) (fun _ => 1)
        (fun e => placeCov (fun _ : Fin 4 => (0 : Fin 1)) 1 e.val) Λ := by
  have hdeg : ∀ k : Fin 4, 3 ≤ (Finset.univ.filter fun e : Pair => k ∈ N4 e).card := by decide
  refine ⟨hdeg, ?_⟩
  rintro ⟨Λ, hsol⟩
  have hsol : IsSolution15 N4 (fun _ => 1) V4 Λ := hsol
  have hΛ := hsol.1
  have hS : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hV : ∀ e, (V4 e).PosSemidef := fun e => placeCov_posSemidef _ hS _
  -- by uniqueness the solution is invariant under all permutations of the exchanges
  have inv : ∀ (σ : Equiv.Perm (Fin 4)) (e : Pair) (p p' : Fin 4) (hp : p ∈ e.val)
      (hp' : p' ∈ e.val), ∃ (f : Pair) (hq : σ p ∈ f.val) (hq' : σ p' ∈ f.val),
      f.val = e.val.image σ ∧ Λ e ⟨p, hp⟩ ⟨p', hp'⟩ = Λ f ⟨σ p, hq⟩ ⟨σ p', hq'⟩ := by
    intro σ e p p' hp hp'
    let τ : Equiv.Perm Pair := (Equiv.finsetCongr σ).subtypeEquiv fun s => by
      simp [Equiv.finsetCongr_apply]
    have hτ : ∀ f : Pair, (τ f).val = f.val.map σ.toEmbedding := fun f => rfl
    have hN : ∀ (f : Pair) p, σ p ∈ N4 (τ f) ↔ p ∈ N4 f := by
      intro f p; simp [N4, hτ]
    let eq : ∀ f : Pair, N4 f ≃ N4 (τ f) := fun f => σ.subtypeEquiv fun p => (hN f p).symm
    have h' := hsol.relabel hV (fun _ => zero_le_one) σ τ eq (fun _ _ => rfl) hN (fun _ => rfl)
      (fun f => by rw [V4_eq, V4_eq]; rfl)
    have huniq := global_uniqueness_pseudoinverse N4 (fun _ : Fin 4 => (0 : Fin 1)) 1 hS
      (fun _ => 1) (fun _ => one_pos) hdeg h' hsol
    refine ⟨τ e, (hN e p).2 hp, (hN e p').2 hp', by rw [hτ, Finset.map_eq_image]; rfl, ?_⟩
    exact (congrFun (congrFun (congrFun huniq e) ⟨p, hp⟩) ⟨p', hp'⟩).symm
  let e0 : Pair := ⟨{0, 1}, by decide⟩
  have h0 : (0 : Fin 4) ∈ e0.val := by decide
  have h1 : (1 : Fin 4) ∈ e0.val := by decide
  set a := Λ e0 ⟨0, h0⟩ ⟨0, h0⟩ with ha
  set b := Λ e0 ⟨0, h0⟩ ⟨1, h1⟩ with hb
  have entry : ∀ (e : Pair) (p p' : N4 e), Λ e p p' = if p = p' then a else b := by
    rintro e ⟨p, hp⟩ ⟨p', hp'⟩
    have move : ∀ c d : Fin 4, c ≠ d → ∃ σ : Equiv.Perm (Fin 4), σ 0 = c ∧ σ 1 = d := by
      decide
    have transfer : ∀ (c d : Fin 4) (hc : c ∈ e.val) (hd : d ∈ e.val), c ≠ d →
        Λ e ⟨c, hc⟩ ⟨c, hc⟩ = a ∧ Λ e ⟨c, hc⟩ ⟨d, hd⟩ = b := by
      intro c d hc hd hcd
      obtain ⟨σ, s0, s1⟩ := move c d hcd
      have himg : ∀ f : Pair, f.val = e0.val.image σ → f = e := by
        intro f hf
        have h2 : e.val = {c, d} := by
          symm
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · simp [Finset.insert_subset_iff, hc, hd]
          · rw [e.property, Finset.card_pair hcd]
        apply Subtype.ext
        rw [hf, h2]
        simp [e0, Finset.image_insert, s0, s1]
      constructor
      · obtain ⟨f, hq, hq', hf, h⟩ := inv σ e0 0 0 h0 h0
        obtain rfl := himg f hf
        rw [ha, h]; simp [s0]
      · obtain ⟨f, hq, hq', hf, h⟩ := inv σ e0 0 1 h0 h1
        obtain rfl := himg f hf
        rw [hb, h]; simp [s0, s1]
    obtain ⟨d, hd, hdp⟩ := Finset.exists_mem_ne (s := e.val) (by rw [e.property]; norm_num) p
    by_cases h : p = p'
    · subst h
      rw [if_pos rfl]
      exact (transfer p d hp hd hdp.symm).1
    · rw [if_neg (by simpa using h)]
      exact (transfer p p' hp hp' h).2
  have hcard : ∀ e : Pair, Fintype.card (N4 e) = 2 := fun e => by
    rw [Fintype.card_coe]; exact e.property
  have hform : ∀ e, Λ e = b • J (N4 e) + (a - b) • (1 : Matrix (N4 e) (N4 e) ℝ) := by
    intro e; ext p p'
    rw [entry]
    by_cases h : p = p' <;> simp [h]
  have hM : ∀ e, (1 : ℝ) • V4 e + Λ e
      = (1 + b) • J (N4 e) + (a - b) • (1 : Matrix (N4 e) (N4 e) ℝ) := by
    intro e
    rw [one_smul, V4_eq]
    conv_lhs => rw [hform]
    rw [add_smul, one_smul, add_assoc]
  -- the round trip of the dealer `{0, 1}`
  set w : Fin 4 → ℝ := ![1, -1, 0, 0] with hw
  set u := restrict (N4 e0) w with hu
  have huw : embed (N4 e0) u = w := by
    refine embed_restrict_of_support _ _ fun p hp => ?_
    fin_cases p
    · exact absurd h0 hp
    · exact absurd h1 hp
    · rfl
    · rfl
  have hJu : J (N4 e0) *ᵥ u = 0 := by
    funext p
    have : ∑ q : N4 e0, u q = 0 := by
      simp only [hu, restrict]
      rw [Finset.sum_coe_sort (N4 e0) w, show N4 e0 = {0, 1} from rfl]
      simp [hw]
    simpa [mulVec, dotProduct] using this
  have hune : u ≠ 0 := fun h => by
    have := congrFun h ⟨0, h0⟩
    simp [hu, restrict, hw] at this
  have hΛu : Λ e0 *ᵥ u = (a - b) • u := by
    conv_lhs => rw [hform]
    rw [add_mulVec, smul_mulVec, smul_mulVec, hJu, smul_zero, zero_add, one_mulVec]
  have hMu : ((1 : ℝ) • V4 e0 + Λ e0) *ᵥ u = (a - b) • u := by
    rw [add_mulVec, one_smul, V4_eq, hJu, zero_add, hΛu]
  have huu : 0 < u ⬝ᵥ u := lt_of_le_of_ne
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    fun h => hune (dotProduct_self_eq_zero.1 h.symm)
  have hd0 : 0 ≤ a - b := by
    have h := quad_nonneg (hΛ e0) u
    rw [hΛu, dotProduct_smul, smul_eq_mul] at h
    exact nonneg_of_mul_nonneg_left h huu
  have hd : 0 < a - b := by
    refine lt_of_le_of_ne hd0 fun h => hune ?_
    have hMu0 : Mm N4 (fun _ : Fin 4 => (0 : Fin 1)) 1 (fun _ => 1) Λ e0 *ᵥ u = 0 := by
      change ((1 : ℝ) • V4 e0 + Λ e0) *ᵥ u = 0
      rw [hMu, ← h, zero_smul]
    have hZ := Zs_embed (asset := fun _ : Fin 4 => (0 : Fin 1)) (Sig := 1) (α := fun _ => 1)
      hS (fun _ => one_pos) hΛ hsol.2 e0 u hMu0
    have hT := Ts_of_Zs hS (fun _ => one_pos) hdeg hΛ hsol.2 hZ
    have hsingle : ∀ p q : Fin 4, traders N4 q = traders N4 p → q = p := by
      have : ∀ p q : Fin 4, (∀ e : Pair, q ∈ e.val ↔ p ∈ e.val) → q = p := by decide
      intro p q h
      exact this p q fun e => by
        have := Finset.ext_iff.1 h e
        rwa [mem_traders, mem_traders] at this
    have hz : embed (N4 e0) u = 0 := by
      funext p
      have h := hT p
      rw [Finset.sum_eq_single p] at h
      · simpa using h
      · intro q _ hq
        exact if_neg fun hc => hq (hsingle p q (congrArg Prod.fst hc))
      · simp
    rw [← restrict_embed (N4 e0) u, hz]
    rfl
  have hs0 : 0 ≤ a + b := by
    have h := quad_nonneg (hΛ e0) (fun _ => (1 : ℝ))
    have hJ1 : J (N4 e0) *ᵥ (fun _ => (1 : ℝ)) = fun _ => 2 := by
      funext p; simp [mulVec, dotProduct, e0.property]
    have e : Λ e0 *ᵥ (fun _ => (1 : ℝ)) = fun _ => a + b := by
      conv_lhs => rw [hform]
      rw [add_mulVec, smul_mulVec, smul_mulVec, hJ1, one_mulVec]
      funext p
      simp
      ring
    rw [e] at h
    simp [dotProduct, e0.property] at h
    linarith
  -- the Moore-Penrose inverse of each dealer's matrix
  set x := ((2 + a + b)⁻¹ + (a - b)⁻¹) / 2 with hx
  set y := ((2 + a + b)⁻¹ - (a - b)⁻¹) / 2 with hy
  have hs : (0:ℝ) < 2 + a + b := by linarith
  have hX : ∀ e, pinv ((1 : ℝ) • V4 e + Λ e)
      = y • J (N4 e) + (x - y) • (1 : Matrix (N4 e) (N4 e) ℝ) := by
    intro e
    have hJJ : J (N4 e) * J (N4 e) = (2 : ℝ) • J (N4 e) := by
      ext p p'; simp [Matrix.mul_apply, e.property]
    have c1 : (1 + b) * y * 2 + (1 + b) * (x - y) + (a - b) * y = 0 := by
      rw [hx, hy]; field_simp; ring
    have c2 : (a - b) * (x - y) = 1 := by
      rw [hx, hy]; field_simp; ring
    have h1 : ((1 + b) • J (N4 e) + (a - b) • (1 : Matrix (N4 e) (N4 e) ℝ))
        * (y • J (N4 e) + (x - y) • 1) = 1 := by
      have : ((1 + b) • J (N4 e) + (a - b) • (1 : Matrix (N4 e) (N4 e) ℝ))
          * (y • J (N4 e) + (x - y) • 1)
          = ((1 + b) * y * 2 + (1 + b) * (x - y) + (a - b) * y) • J (N4 e)
            + ((a - b) * (x - y)) • 1 := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hJJ,
          Matrix.one_mul, Matrix.mul_one, smul_smul]
        module
      rw [this, c1, c2, zero_smul, zero_add, one_smul]
    have h2 := mul_eq_one_comm.1 h1
    rw [hM]
    refine IsPInv.pinv_eq ⟨?_, ?_, ?_, ?_⟩
    · rw [h1, Matrix.one_mul]
    · rw [h2, Matrix.one_mul]
    · rw [h1, Matrix.transpose_one]
    · rw [h2, Matrix.transpose_one]
  have hlift : ∀ (e : Pair) (p : Fin 4),
      (lift (N4 e) (pinv ((1 : ℝ) • V4 e + Λ e)) *ᵥ w) p
        = if p ∈ e.val then y * (∑ q ∈ e.val, w q) + (x - y) * w p else 0 := by
    intro e p
    rw [hX]
    by_cases hp : p ∈ e.val
    swap
    · simp [mulVec, dotProduct, lift, hp]
    rw [if_pos hp]
    have h1 : (lift (N4 e) (y • J (N4 e) + (x - y) • (1 : Matrix (N4 e) (N4 e) ℝ)) *ᵥ w) p
        = ∑ q ∈ e.val, (y * w q + if p = q then (x - y) * w q else 0) := by
      rw [mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ e.val)
        (fun q _ hq => by simp [lift, hq])]
      refine Finset.sum_congr rfl fun q hq => ?_
      by_cases h : p = q
      · subst h
        simp [lift, hp]
        ring
      · simp [lift, hp, hq, h]
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, if_pos hp]
  set S := ∑ j ∈ Finset.univ.erase e0, lift (N4 j) (pinv ((1 : ℝ) • V4 j + Λ j)) with hSdef
  have hSw : S *ᵥ w = (2 * x) • w := by
    have others : ∀ g : Finset (Fin 4) → ℝ, ∑ j ∈ Finset.univ.erase e0, g j.val
        = g {0, 2} + g {0, 3} + g {1, 2} + g {1, 3} + g {2, 3} := by
      intro g
      have h1 : (Finset.univ.erase e0).map (Function.Embedding.subtype _)
          = ({{0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} : Finset (Finset (Fin 4))) := by decide
      have h2 := Finset.sum_map (Finset.univ.erase e0) (Function.Embedding.subtype _) g
      rw [h1] at h2
      refine h2.symm.trans ?_
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    funext p
    rw [hSdef, sum_mulVec, Finset.sum_apply]
    simp only [hlift]
    rw [others (fun s => if p ∈ s then y * (∑ q ∈ s, w q) + (x - y) * w p else 0)]
    have p02 : ∑ q ∈ ({0, 2} : Finset (Fin 4)), w q = 1 := by
      rw [Finset.sum_pair (by decide)]; simp [hw]
    have p03 : ∑ q ∈ ({0, 3} : Finset (Fin 4)), w q = 1 := by
      rw [Finset.sum_pair (by decide)]; simp [hw]
    have p12 : ∑ q ∈ ({1, 2} : Finset (Fin 4)), w q = -1 := by
      rw [Finset.sum_pair (by decide)]; simp [hw]
    have p13 : ∑ q ∈ ({1, 3} : Finset (Fin 4)), w q = -1 := by
      rw [Finset.sum_pair (by decide)]; simp [hw]
    have p23 : ∑ q ∈ ({2, 3} : Finset (Fin 4)), w q = 0 := by
      rw [Finset.sum_pair (by decide)]; simp [hw]
    rw [p02, p03, p12, p13, p23]
    fin_cases p <;> simp [hw, Fin.ext_iff] <;> ring
  have hSpsd : S.PosSemidef := Matrix.posSemidef_sum _ fun j _ =>
    lift_posSemidef _ (pinv_facts (((hV j).smul zero_le_one).add (hΛ j))).2.1
  have hx0 : 0 < x := by
    have := inv_pos.2 hs
    have := inv_pos.2 hd
    rw [hx]; linarith
  have hPw : pinv S *ᵥ w = (2 * x)⁻¹ • w := by
    have h2x : (2 * x) ≠ 0 := by positivity
    obtain ⟨-, -, hc, hSPS, -⟩ := pinv_facts hSpsd
    have hPSS : pinv S * S * S = S := by rw [← hc, hSPS]
    have hPSw : (pinv S * S) *ᵥ w = w := by
      have := congrArg (fun Z => Z *ᵥ w) hPSS
      simp only [← mulVec_mulVec] at this
      rw [hSw, mulVec_smul, mulVec_smul] at this
      rw [← mulVec_mulVec]
      exact smul_right_injective _ h2x this
    rw [← mulVec_mulVec, hSw, mulVec_smul] at hPSw
    rw [eq_inv_smul_iff₀ h2x]
    exact hPSw
  have hfinal : Λ e0 *ᵥ u = (2 * x)⁻¹ • u := by
    have h := hsol.2 e0
    rw [← hSdef] at h
    funext k
    have h3 : (proj (N4 e0) (pinv S) *ᵥ u) k = (pinv S *ᵥ embed (N4 e0) u) k.val := by
      simp only [mulVec]
      rw [dot_embed]
      rfl
    rw [h, h3, huw, hPw]
    rfl
  rw [hΛu] at hfinal
  have hdx : a - b = (2 * x)⁻¹ := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hune
    exact mul_right_cancel₀ hk (congrFun hfinal k)
  have h1 : (a - b) * (2 * x) = 1 := by
    have h2x : (2 * x) ≠ 0 := by positivity
    conv_lhs => arg 1; rw [hdx]
    exact inv_mul_cancel₀ h2x
  have h2 : (a - b) * (2 * x) = (a - b) * (2 + a + b)⁻¹ + 1 := by
    have h3 : (a - b) * (a - b)⁻¹ = 1 := mul_inv_cancel₀ hd.ne'
    have h4 : 2 * x = (2 + a + b)⁻¹ + (a - b)⁻¹ := by rw [hx]; ring
    rw [h4, mul_add, h3]
  have h5 := mul_pos hd (inv_pos.2 hs)
  linarith

end FourExchanges

end MalamudRostek2017
end

#print axioms MalamudRostek2017.global_uniqueness_pseudoinverse
#print axioms MalamudRostek2017.example_pseudoinverse_valid
#print axioms MalamudRostek2017.no_solution_four_exchanges
#print axioms MalamudRostek2017.isPInv_pinv
#print axioms MalamudRostek2017.IsPInv.unique
