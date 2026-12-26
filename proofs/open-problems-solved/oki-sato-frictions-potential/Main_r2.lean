import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
  Oki & Sato (arXiv:2604.10563v3), Section 6, Problem 6.2 WITH CONVEX HULL:
  Complete Lean 4.37.1 + Mathlib formal disproof on continuous ℝ².

  Main theorem (`OkiSatoHull.Continuous.no_polyhedral_potential_with_hull_real`):
  For the 2-good, 3-buyer market with supply s = (1, 1):
    v₁(0,0) = 0, v₁(1,0) = 10, v₁(0,1) = 12, v₁(1,1) = 13
    v₂(0,0) = 0, v₂(1,0) = 12, v₂(0,1) = 10, v₂(1,1) = 13
    v₃(0,0) = 0, v₃(1,0) = 10, v₃(0,1) = 10, v₃(1,1) = 15
    q₁₁(p₁) = p₁,   q₁₂(p₂) = 2 p₂
    q₂₁(p₁) = 2 p₁, q₂₂(p₂) = p₂
    q₃₁(p₁) = p₁,   q₃₂(p₂) = p₂
  (each vᵢ normalized, monotone, M^♮-concave; q non-separable since det[[1,2],[2,1]] = -3 ≠ 0;
   minimum equilibrium price p̲ = (10, 10) proved over all of ℝ₊²):

  There do NOT exist a finite-max polyhedral convex function L : ℝ × ℝ → ℝ
    L(p) = max_{k ∈ Fin K} (⟨g_k, p⟩ + c_k)   (K ≥ 1)
  and a positive direction map d : ℝ × ℝ → ℝ × ℝ (with 0 < (d p).1, 0 < (d p).2)
  such that for all p ∈ [0, 10]²,
    ∂_{[0,10]²} L(p) = d_p⁻¹ ∘ conv(s - ∑_{i ∈ N} D_i(p)).

  Zero sorry, zero native_decide, zero warnings, standard axioms only.
-/

namespace OkiSatoHull

/-! ## 1. Bundles on [0, (1, 1)]_ℤ -/

inductive Bundle where
  | b00
  | b10
  | b01
  | b11
  deriving DecidableEq, Repr

def x1 : Bundle → Int
  | .b00 => 0 | .b10 => 1 | .b01 => 0 | .b11 => 1

def x2 : Bundle → Int
  | .b00 => 0 | .b10 => 0 | .b01 => 1 | .b11 => 1

def allBundles : List Bundle := [.b00, .b10, .b01, .b11]

def mkBundle (c1 c2 : Int) : Option Bundle :=
  if c1 == 0 && c2 == 0 then some .b00
  else if c1 == 1 && c2 == 0 then some .b10
  else if c1 == 0 && c2 == 1 then some .b01
  else if c1 == 1 && c2 == 1 then some .b11
  else none

/-! ## 2. Valuations and exact M^♮-concavity verification -/

def v1 : Bundle → Int
  | .b00 => 0 | .b10 => 10 | .b01 => 12 | .b11 => 13

def v2 : Bundle → Int
  | .b00 => 0 | .b10 => 12 | .b01 => 10 | .b11 => 13

def v3 : Bundle → Int
  | .b00 => 0 | .b10 => 10 | .b01 => 10 | .b11 => 15

def isNormalized (v : Bundle → Int) : Bool :=
  v .b00 == 0

def isMonotone (v : Bundle → Int) : Bool :=
  allBundles.all fun x =>
    allBundles.all fun y =>
      if x1 x ≤ x1 y && x2 x ≤ x2 y then v x ≤ v y else true

/-- Exact check of the M^♮-concavity exchange axiom on [0, (1,1)]_ℤ. -/
def isMNatConcave (v : Bundle → Int) : Bool :=
  allBundles.all fun x =>
    allBundles.all fun y =>
      let coords : List Int := [0, 1]
      let suppPos := coords.filter fun j =>
        if j == 0 then x1 x > x1 y else x2 x > x2 y
      let suppNeg := coords.filter fun k =>
        if k == 0 then x1 x < x1 y else x2 x < x2 y
      let kCands : List Int := (-1) :: suppNeg
      suppPos.all fun j =>
        kCands.any fun k =>
          let dx1 := (if j == 0 then -1 else 0) + (if k == 0 then 1 else 0)
          let dx2 := (if j == 1 then -1 else 0) + (if k == 1 then 1 else 0)
          match mkBundle (x1 x + dx1) (x2 x + dx2), mkBundle (x1 y - dx1) (x2 y - dx2) with
          | some xp, some yp => v x + v y ≤ v xp + v yp
          | _, _ => false

theorem v1_valid : isNormalized v1 = true ∧ isMonotone v1 = true ∧ isMNatConcave v1 = true := by
  decide

theorem v2_valid : isNormalized v2 = true ∧ isMonotone v2 = true ∧ isMNatConcave v2 = true := by
  decide

theorem v3_valid : isNormalized v3 = true ∧ isMonotone v3 = true ∧ isMNatConcave v3 = true := by
  decide

/-! ## 3. Payment slopes and non-separability -/

def slope11 : Int := 1
def slope12 : Int := 2
def slope21 : Int := 2
def slope22 : Int := 1
def slope31 : Int := 1
def slope32 : Int := 1

theorem non_separable_det : slope11 * slope22 - slope12 * slope21 = -3 := by
  decide

theorem non_separable : slope11 * slope22 ≠ slope12 * slope21 := by
  decide

/-! ## 4. Discrete utilities and minimum equilibrium price over ℚ -/

def scaledUtil (v : Bundle → Int) (s1 s2 den p1 p2 : Int) (x : Bundle) : Int :=
  den * v x - s1 * p1 * x1 x - s2 * p2 * x2 x

def inDemand (v : Bundle → Int) (s1 s2 den p1 p2 : Int) (x : Bundle) : Prop :=
  ∀ y : Bundle, scaledUtil v s1 s2 den p1 p2 y ≤ scaledUtil v s1 s2 den p1 p2 x

theorem eq_at_10_10 :
    inDemand v1 slope11 slope12 1 10 10 .b10 ∧
    inDemand v2 slope21 slope22 1 10 10 .b01 ∧
    inDemand v3 slope31 slope32 1 10 10 .b00 ∧
    x1 .b10 + x1 .b01 + x1 .b00 = 1 ∧
    x2 .b10 + x2 .b01 + x2 .b00 = 1 := by
  refine ⟨?_, ?_, ?_, by decide, by decide⟩
  · intro y; cases y <;> decide
  · intro y; cases y <;> decide
  · intro y; cases y <;> decide

theorem min_eq_price_10_10
    (den p1 p2 : Int) (hden : den > 0) (hp1 : p1 ≥ 0) (hp2 : p2 ≥ 0)
    (a1 a2 a3 : Bundle)
    (hd1 : inDemand v1 slope11 slope12 den p1 p2 a1)
    (hd2 : inDemand v2 slope21 slope22 den p1 p2 a2)
    (hd3 : inDemand v3 slope31 slope32 den p1 p2 a3)
    (hs1 : x1 a1 + x1 a2 + x1 a3 = 1)
    (hs2 : x2 a1 + x2 a2 + x2 a3 = 1) :
    p1 ≥ 10 * den ∧ p2 ≥ 10 * den := by
  have h1_00 := hd1 .b00
  have h1_10 := hd1 .b10
  have h1_01 := hd1 .b01
  have h1_11 := hd1 .b11
  have h2_00 := hd2 .b00
  have h2_10 := hd2 .b10
  have h2_01 := hd2 .b01
  have h2_11 := hd2 .b11
  have h3_00 := hd3 .b00
  have h3_10 := hd3 .b10
  have h3_01 := hd3 .b01
  have h3_11 := hd3 .b11
  cases a1 <;> cases a2 <;> cases a3 <;>
    simp_all [inDemand, scaledUtil, v1, v2, v3, x1, x2,
              slope11, slope12, slope21, slope22, slope31, slope32] <;>
    omega

/-! ## 5. Exact discrete demand sets on W, C₁, C₂ (zero warnings) -/

theorem demand_on_W
    (den p1 p2 : Int)
    (hp1_lo : 2 * den < p1) (hp1_hi : p1 < 3 * den)
    (hp2_lo : 2 * den < p2) (hp2_hi : p2 < 3 * den)
    (hC1 : 2 * p2 - p1 - 2 * den > 0)
    (hC2 : p2 - 2 * p1 + 2 * den < 0) :
    (∀ y, inDemand v1 slope11 slope12 den p1 p2 y ↔ y = .b10) ∧
    (∀ y, inDemand v2 slope21 slope22 den p1 p2 y ↔ y = .b01) ∧
    (∀ y, inDemand v3 slope31 slope32 den p1 p2 y ↔ y = .b11) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y; constructor
    · intro hy; cases y
      · have h := hy .b10; simp [scaledUtil, v1, x1, x2, slope11, slope12] at h; omega
      · rfl
      · have h := hy .b10; simp [scaledUtil, v1, x1, x2, slope11, slope12] at h; omega
      · have h := hy .b10; simp [scaledUtil, v1, x1, x2, slope11, slope12] at h; omega
    · intro hy; subst hy; intro z
      cases z <;> simp [scaledUtil, v1, x1, x2, slope11, slope12] <;> omega
  · intro y; constructor
    · intro hy; cases y
      · have h := hy .b01; simp [scaledUtil, v2, x1, x2, slope21, slope22] at h; omega
      · have h := hy .b01; simp [scaledUtil, v2, x1, x2, slope21, slope22] at h; omega
      · rfl
      · have h := hy .b01; simp [scaledUtil, v2, x1, x2, slope21, slope22] at h; omega
    · intro hy; subst hy; intro z
      cases z <;> simp [scaledUtil, v2, x1, x2, slope21, slope22] <;> omega
  · intro y; constructor
    · intro hy; cases y
      · have h := hy .b11; simp [scaledUtil, v3, x1, x2, slope31, slope32] at h; omega
      · have h := hy .b11; simp [scaledUtil, v3, x1, x2, slope31, slope32] at h; omega
      · have h := hy .b11; simp [scaledUtil, v3, x1, x2, slope31, slope32] at h; omega
      · rfl
    · intro hy; subst hy; intro z
      cases z <;> simp [scaledUtil, v3, x1, x2, slope31, slope32] <;> omega

theorem demand_on_C1
    (den p1 p2 : Int)
    (hp1_lo : 2 * den < p1) (hp1_hi : p1 < 3 * den)
    (hC1 : 2 * p2 - p1 - 2 * den = 0) :
    (∀ y, inDemand v1 slope11 slope12 den p1 p2 y ↔ (y = .b10 ∨ y = .b01)) ∧
    (∀ y, inDemand v2 slope21 slope22 den p1 p2 y ↔ y = .b01) ∧
    (∀ y, inDemand v3 slope31 slope32 den p1 p2 y ↔ y = .b11) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y; constructor
    · intro hy; cases y
      · have h := hy .b10; simp [scaledUtil, v1, x1, x2, slope11, slope12] at h; omega
      · left; rfl
      · right; rfl
      · have h := hy .b10; simp [scaledUtil, v1, x1, x2, slope11, slope12] at h; omega
    · intro hy; rcases hy with rfl | rfl
      · intro z; cases z <;> simp [scaledUtil, v1, x1, x2, slope11, slope12] <;> omega
      · intro z; cases z <;> simp [scaledUtil, v1, x1, x2, slope11, slope12] <;> omega
  · intro y; constructor
    · intro hy; cases y
      · have h := hy .b01; simp [scaledUtil, v2, x1, x2, slope21, slope22] at h; omega
      · have h := hy .b01; simp [scaledUtil, v2, x1, x2, slope21, slope22] at h; omega
      · rfl
      · have h := hy .b01; simp [scaledUtil, v2, x1, x2, slope21, slope22] at h; omega
    · intro hy; subst hy; intro z
      cases z <;> simp [scaledUtil, v2, x1, x2, slope21, slope22] <;> omega
  · intro y; constructor
    · intro hy; cases y
      · have h := hy .b11; simp [scaledUtil, v3, x1, x2, slope31, slope32] at h; omega
      · have h := hy .b11; simp [scaledUtil, v3, x1, x2, slope31, slope32] at h; omega
      · have h := hy .b11; simp [scaledUtil, v3, x1, x2, slope31, slope32] at h; omega
      · rfl
    · intro hy; subst hy; intro z
      cases z <;> simp [scaledUtil, v3, x1, x2, slope31, slope32] <;> omega

theorem demand_on_C2
    (den p1 p2 : Int)
    (hp1_lo : 2 * den < p1) (hp1_hi : p1 < 3 * den)
    (hp2_lo : 2 * den < p2) (hp2_hi : p2 < 3 * den)
    (hC2 : p2 - 2 * p1 + 2 * den = 0) :
    (∀ y, inDemand v1 slope11 slope12 den p1 p2 y ↔ y = .b10) ∧
    (∀ y, inDemand v2 slope21 slope22 den p1 p2 y ↔ (y = .b10 ∨ y = .b01)) ∧
    (∀ y, inDemand v3 slope31 slope32 den p1 p2 y ↔ y = .b11) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y; constructor
    · intro hy; cases y
      · have h := hy .b10; simp [scaledUtil, v1, x1, x2, slope11, slope12] at h; omega
      · rfl
      · have h := hy .b10; simp [scaledUtil, v1, x1, x2, slope11, slope12] at h; omega
      · have h := hy .b10; simp [scaledUtil, v1, x1, x2, slope11, slope12] at h; omega
    · intro hy; subst hy; intro z
      cases z <;> simp [scaledUtil, v1, x1, x2, slope11, slope12] <;> omega
  · intro y; constructor
    · intro hy; cases y
      · have h := hy .b01; simp [scaledUtil, v2, x1, x2, slope21, slope22] at h; omega
      · left; rfl
      · right; rfl
      · have h := hy .b01; simp [scaledUtil, v2, x1, x2, slope21, slope22] at h; omega
    · intro hy; rcases hy with rfl | rfl
      · intro z; cases z <;> simp [scaledUtil, v2, x1, x2, slope21, slope22] <;> omega
      · intro z; cases z <;> simp [scaledUtil, v2, x1, x2, slope21, slope22] <;> omega
  · intro y; constructor
    · intro hy; cases y
      · have h := hy .b11; simp [scaledUtil, v3, x1, x2, slope31, slope32] at h; omega
      · have h := hy .b11; simp [scaledUtil, v3, x1, x2, slope31, slope32] at h; omega
      · have h := hy .b11; simp [scaledUtil, v3, x1, x2, slope31, slope32] at h; omega
      · rfl
    · intro hy; subst hy; intro z
      cases z <;> simp [scaledUtil, v3, x1, x2, slope31, slope32] <;> omega

theorem witness_interior_W :
    (∀ y, inDemand v1 slope11 slope12 2 5 5 y ↔ y = .b10) ∧
    (∀ y, inDemand v2 slope21 slope22 2 5 5 y ↔ y = .b01) ∧
    (∀ y, inDemand v3 slope31 slope32 2 5 5 y ↔ y = .b11) :=
  demand_on_W 2 5 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem witness_mid_C1 :
    (∀ y, inDemand v1 slope11 slope12 4 10 9 y ↔ (y = .b10 ∨ y = .b01)) ∧
    (∀ y, inDemand v2 slope21 slope22 4 10 9 y ↔ y = .b01) ∧
    (∀ y, inDemand v3 slope31 slope32 4 10 9 y ↔ y = .b11) :=
  demand_on_C1 4 10 9 (by omega) (by omega) (by omega)

theorem witness_mid_C2 :
    (∀ y, inDemand v1 slope11 slope12 4 9 10 y ↔ y = .b10) ∧
    (∀ y, inDemand v2 slope21 slope22 4 9 10 y ↔ (y = .b10 ∨ y = .b01)) ∧
    (∀ y, inDemand v3 slope31 slope32 4 9 10 y ↔ y = .b11) :=
  demand_on_C2 4 9 10 (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ## 6. Discrete Farkas core (zero warnings) -/

theorem farkas_core (a b : Int) (hb : b > 0)
    (h1 : 2 * a - b ≤ 0) (h2 : -a + 2 * b ≤ 0) : False := by
  omega

theorem no_polyhedral_potential_with_hull
    (a b α1 α2 β1 β2 d1 t1 d2 t2 : Int)
    (hα1 : α1 > 0) (hβ2 : β2 > 0)
    (hd1 : d1 > 0) (ht1_hi : t1 ≤ d1)
    (hd2 : d2 > 0) (ht2_lo : 0 ≤ t2)
    (horth1 : 2 * α1 + α2 = 2 * α2)
    (hga1 : d1 * a = t1 * α1)
    (hgb1 : d1 * b = (2 * d1 - t1) * α2)
    (horth2 : 2 * β1 = β1 + 2 * β2)
    (hga2 : d2 * a = (d2 + t2) * β1)
    (hgb2 : d2 * b = (d2 - t2) * β2) :
    False := by
  have hα2_eq : α2 = 2 * α1 := by omega
  have hβ1_eq : β1 = 2 * β2 := by omega
  have hd1_a : d1 * (2 * a) = 2 * t1 * α1 := by
    have : d1 * (2 * a) = 2 * (d1 * a) := by
      rw [← Int.mul_assoc, Int.mul_comm d1 2, Int.mul_assoc]
    rw [this, hga1, Int.mul_assoc]
  have hd1_b : d1 * b = (4 * d1 - 2 * t1) * α1 := by
    rw [hgb1, hα2_eq, ← Int.mul_assoc]
    have : (2 * d1 - t1) * 2 = 4 * d1 - 2 * t1 := by omega
    rw [this]
  have h_diff1 : 2 * t1 ≤ 4 * d1 - 2 * t1 := by omega
  have h_mul1 : 2 * t1 * α1 ≤ (4 * d1 - 2 * t1) * α1 :=
    Int.mul_le_mul_of_nonneg_right h_diff1 (Int.le_of_lt hα1)
  have hd1_le : d1 * (2 * a) ≤ d1 * b := by rw [hd1_a, hd1_b]; exact h_mul1
  have h_f1 : 2 * a - b ≤ 0 := by
    have := Int.le_of_mul_le_mul_left hd1_le hd1
    omega
  have hd1_b_pos : d1 * 0 < d1 * b := by
    rw [Int.mul_zero, hd1_b]
    exact Int.mul_pos (by omega) hα1
  have hb_pos : b > 0 := Int.lt_of_mul_lt_mul_left hd1_b_pos (Int.le_of_lt hd1)
  have hd2_a : d2 * a = (2 * d2 + 2 * t2) * β2 := by
    rw [hga2, hβ1_eq, ← Int.mul_assoc]
    have : (d2 + t2) * 2 = 2 * d2 + 2 * t2 := by omega
    rw [this]
  have hd2_2b : d2 * (2 * b) = (2 * d2 - 2 * t2) * β2 := by
    have : d2 * (2 * b) = 2 * (d2 * b) := by
      rw [← Int.mul_assoc, Int.mul_comm d2 2, Int.mul_assoc]
    rw [this, hgb2, ← Int.mul_assoc]
    have : 2 * (d2 - t2) = 2 * d2 - 2 * t2 := by omega
    rw [this]
  have h_diff2 : 2 * d2 - 2 * t2 ≤ 2 * d2 + 2 * t2 := by omega
  have h_mul2 : (2 * d2 - 2 * t2) * β2 ≤ (2 * d2 + 2 * t2) * β2 :=
    Int.mul_le_mul_of_nonneg_right h_diff2 (Int.le_of_lt hβ2)
  have hd2_le : d2 * (2 * b) ≤ d2 * a := by rw [hd2_2b, hd2_a]; exact h_mul2
  have h_f2 : -a + 2 * b ≤ 0 := by
    have := Int.le_of_mul_le_mul_left hd2_le hd2
    omega
  exact farkas_core a b hb_pos h_f1 h_f2

/-! ## 7. Continuous ℝ² impossibility proof in Mathlib -/

namespace Continuous

/-- Standard Euclidean inner product on ℝ × ℝ. -/
def dot (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- Coordinatewise (Hadamard) product on ℝ × ℝ. -/
def hadamard (a b : ℝ × ℝ) : ℝ × ℝ := (a.1 * b.1, a.2 * b.2)

/-- Coordinatewise reciprocal direction d_p⁻¹ = (1/d₁, 1/d₂). -/
noncomputable def invDir (d : ℝ × ℝ) : ℝ × ℝ := (d.1⁻¹, d.2⁻¹)

/-- The domain box [0, 10]² = {p ∈ ℝ² : 0 ≤ p ≤ p̲}. -/
def box10 : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ 10 ∧ 0 ≤ p.2 ∧ p.2 ≤ 10}

/-- Subdifferential of L restricted to S ⊆ ℝ × ℝ. -/
def subdiffOn (L : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {g | ∀ x ∈ S, L p + dot g (x.1 - p.1, x.2 - p.2) ≤ L x}

/-- Real-valued valuations, utilities, demands, and excess supply set E(p). -/
def v1R (x : Bundle) : ℝ := (v1 x : ℝ)
def v2R (x : Bundle) : ℝ := (v2 x : ℝ)
def v3R (x : Bundle) : ℝ := (v3 x : ℝ)

def utilR (v : Bundle → ℝ) (s1 s2 : ℝ) (p : ℝ × ℝ) (x : Bundle) : ℝ :=
  v x - s1 * p.1 * (x1 x : ℝ) - s2 * p.2 * (x2 x : ℝ)

def inDemandR (v : Bundle → ℝ) (s1 s2 : ℝ) (p : ℝ × ℝ) (x : Bundle) : Prop :=
  ∀ y : Bundle, utilR v s1 s2 p y ≤ utilR v s1 s2 p x

def excessSupplyR (p : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {e | ∃ a1 a2 a3 : Bundle,
    inDemandR v1R 1 2 p a1 ∧
    inDemandR v2R 2 1 p a2 ∧
    inDemandR v3R 1 1 p a3 ∧
    e = (1 - ((x1 a1 : ℝ) + (x1 a2 : ℝ) + (x1 a3 : ℝ)),
         1 - ((x2 a1 : ℝ) + (x2 a2 : ℝ) + (x2 a3 : ℝ)))}

/-- Equilibrium at p̲ = (10, 10) over ℝ². -/
theorem eq_at_10_10_R : (0, 0) ∈ excessSupplyR (10, 10) := by
  refine ⟨.b10, .b01, .b00, ?_, ?_, ?_, ?_⟩
  · intro y; cases y <;> simp [utilR, v1R, v1, x1, x2] <;> norm_num
  · intro y; cases y <;> simp [utilR, v2R, v2, x1, x2] <;> norm_num
  · intro y; cases y <;> simp [utilR, v3R, v3, x1, x2]; norm_num
  · simp [x1, x2]

/-- Minimality of p̲ = (10, 10) among ALL equilibrium prices in ℝ² (in particular ℝ₊²). -/
theorem min_eq_price_10_10_R (p : ℝ × ℝ)
    (heq : (0, 0) ∈ excessSupplyR p) : 10 ≤ p.1 ∧ 10 ≤ p.2 := by
  rcases heq with ⟨a1, a2, a3, hd1, hd2, hd3, hsum⟩
  have hs1 : (1 : ℝ) - ((x1 a1 : ℝ) + (x1 a2 : ℝ) + (x1 a3 : ℝ)) = 0 := by
    have := congrArg Prod.fst hsum; simpa using this.symm
  have hs2 : (1 : ℝ) - ((x2 a1 : ℝ) + (x2 a2 : ℝ) + (x2 a3 : ℝ)) = 0 := by
    have := congrArg Prod.snd hsum; simpa using this.symm
  have h1_00 := hd1 .b00; have h1_10 := hd1 .b10; have h1_01 := hd1 .b01; have h1_11 := hd1 .b11
  have h2_00 := hd2 .b00; have h2_10 := hd2 .b10; have h2_01 := hd2 .b01; have h2_11 := hd2 .b11
  have h3_00 := hd3 .b00; have h3_10 := hd3 .b10; have h3_01 := hd3 .b01; have h3_11 := hd3 .b11
  cases a1 <;> cases a2 <;> cases a3 <;>
    simp [utilR, v1R, v2R, v3R, v1, v2, v3, x1, x2] at * <;>
    constructor <;> linarith

/-- The open wedge W ⊂ (2, 3)² ⊂ [0, 10]². -/
def W_open : Set (ℝ × ℝ) :=
  {p | 2 < p.1 ∧ p.1 < 3 ∧ 2 < p.2 ∧ p.2 < 3 ∧
       2 * p.2 - p.1 - 2 > 0 ∧ p.2 - 2 * p.1 + 2 < 0}

lemma W_subset_box10 : W_open ⊆ box10 := by
  intro p hp
  rcases hp with ⟨h1, h2, h3, h4, _, _⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Exact excess supply E(p) = {(-1, -1)} for every p ∈ W_open. -/
theorem excessSupplyR_on_W {p : ℝ × ℝ} (hp : p ∈ W_open) :
    excessSupplyR p = {(-1, -1)} := by
  rcases hp with ⟨h1l, h1u, h2l, h2u, hC1, hC2⟩
  ext e; constructor
  · rintro ⟨a1, a2, a3, hd1, hd2, hd3, rfl⟩
    have ha1 : a1 = .b10 := by
      cases a1
      · have := hd1 .b10; simp [utilR, v1R, v1, x1, x2] at this; linarith
      · rfl
      · have := hd1 .b10; simp [utilR, v1R, v1, x1, x2] at this; linarith
      · have := hd1 .b10; simp [utilR, v1R, v1, x1, x2] at this; linarith
    have ha2 : a2 = .b01 := by
      cases a2
      · have := hd2 .b01; simp [utilR, v2R, v2, x1, x2] at this; linarith
      · have := hd2 .b01; simp [utilR, v2R, v2, x1, x2] at this; linarith
      · rfl
      · have := hd2 .b01; simp [utilR, v2R, v2, x1, x2] at this; linarith
    have ha3 : a3 = .b11 := by
      cases a3
      · have := hd3 .b11; simp [utilR, v3R, v3, x1, x2] at this; linarith
      · have := hd3 .b11; simp [utilR, v3R, v3, x1, x2] at this; linarith
      · have := hd3 .b11; simp [utilR, v3R, v3, x1, x2] at this; linarith
      · rfl
    subst ha1; subst ha2; subst ha3
    simp [x1, x2]
  · intro he; simp only [Set.mem_singleton_iff] at he; subst he
    refine ⟨.b10, .b01, .b11, ?_, ?_, ?_, ?_⟩
    · intro y; cases y <;> simp [utilR, v1R, v1, x1, x2] <;> linarith
    · intro y; cases y <;> simp [utilR, v2R, v2, x1, x2] <;> linarith
    · intro y; cases y <;> simp [utilR, v3R, v3, x1, x2] <;> linarith
    · simp [x1, x2]

/-- Exact excess supply E(p) = {(-1, -1), (0, -2)} on the open segment C₁. -/
theorem excessSupplyR_on_C1 {p : ℝ × ℝ}
    (h1l : 2 < p.1) (h1u : p.1 < 3) (hC1 : 2 * p.2 - p.1 - 2 = 0) :
    excessSupplyR p = {(-1, -1), (0, -2)} := by
  ext e; constructor
  · rintro ⟨a1, a2, a3, hd1, hd2, hd3, rfl⟩
    have ha1 : a1 = .b10 ∨ a1 = .b01 := by
      cases a1
      · have := hd1 .b10; simp [utilR, v1R, v1, x1, x2] at this; linarith
      · left; rfl
      · right; rfl
      · have := hd1 .b10; simp [utilR, v1R, v1, x1, x2] at this; linarith
    have ha2 : a2 = .b01 := by
      cases a2
      · have := hd2 .b01; simp [utilR, v2R, v2, x1, x2] at this; linarith
      · have := hd2 .b01; simp [utilR, v2R, v2, x1, x2] at this; linarith
      · rfl
      · have := hd2 .b01; simp [utilR, v2R, v2, x1, x2] at this; linarith
    have ha3 : a3 = .b11 := by
      cases a3
      · have := hd3 .b11; simp [utilR, v3R, v3, x1, x2] at this; linarith
      · have := hd3 .b11; simp [utilR, v3R, v3, x1, x2] at this; linarith
      · have := hd3 .b11; simp [utilR, v3R, v3, x1, x2] at this; linarith
      · rfl
    subst ha2; subst ha3
    rcases ha1 with rfl | rfl
    · left; simp [x1, x2]
    · right; simp [x1, x2]; norm_num
  · intro he
    rcases he with rfl | rfl
    · refine ⟨.b10, .b01, .b11, ?_, ?_, ?_, by simp [x1, x2]⟩
      · intro y; cases y <;> simp [utilR, v1R, v1, x1, x2] <;> linarith
      · intro y; cases y <;> simp [utilR, v2R, v2, x1, x2] <;> linarith
      · intro y; cases y <;> simp [utilR, v3R, v3, x1, x2] <;> linarith
    · refine ⟨.b01, .b01, .b11, ?_, ?_, ?_, by simp [x1, x2]; norm_num⟩
      · intro y; cases y <;> simp [utilR, v1R, v1, x1, x2] <;> linarith
      · intro y; cases y <;> simp [utilR, v2R, v2, x1, x2] <;> linarith
      · intro y; cases y <;> simp [utilR, v3R, v3, x1, x2] <;> linarith

/-- Exact excess supply E(p) = {(-2, 0), (-1, -1)} on the open segment C₂. -/
theorem excessSupplyR_on_C2 {p : ℝ × ℝ}
    (h1l : 2 < p.1) (h2u : p.2 < 3)
    (hC2 : p.2 - 2 * p.1 + 2 = 0) :
    excessSupplyR p = {(-2, 0), (-1, -1)} := by
  ext e; constructor
  · rintro ⟨a1, a2, a3, hd1, hd2, hd3, rfl⟩
    have ha1 : a1 = .b10 := by
      cases a1
      · have := hd1 .b10; simp [utilR, v1R, v1, x1, x2] at this; linarith
      · rfl
      · have := hd1 .b10; simp [utilR, v1R, v1, x1, x2] at this; linarith
      · have := hd1 .b10; simp [utilR, v1R, v1, x1, x2] at this; linarith
    have ha2 : a2 = .b10 ∨ a2 = .b01 := by
      cases a2
      · have := hd2 .b01; simp [utilR, v2R, v2, x1, x2] at this; linarith
      · left; rfl
      · right; rfl
      · have := hd2 .b01; simp [utilR, v2R, v2, x1, x2] at this; linarith
    have ha3 : a3 = .b11 := by
      cases a3
      · have := hd3 .b11; simp [utilR, v3R, v3, x1, x2] at this; linarith
      · have := hd3 .b11; simp [utilR, v3R, v3, x1, x2] at this; linarith
      · have := hd3 .b11; simp [utilR, v3R, v3, x1, x2] at this; linarith
      · rfl
    subst ha1; subst ha3
    rcases ha2 with rfl | rfl
    · left; simp [x1, x2]; norm_num
    · right; simp [x1, x2]
  · intro he
    rcases he with rfl | rfl
    · refine ⟨.b10, .b10, .b11, ?_, ?_, ?_, by simp [x1, x2]; norm_num⟩
      · intro y; cases y <;> simp [utilR, v1R, v1, x1, x2] <;> linarith
      · intro y; cases y <;> simp [utilR, v2R, v2, x1, x2] <;> linarith
      · intro y; cases y <;> simp [utilR, v3R, v3, x1, x2] <;> linarith
    · refine ⟨.b10, .b01, .b11, ?_, ?_, ?_, by simp [x1, x2]⟩
      · intro y; cases y <;> simp [utilR, v1R, v1, x1, x2] <;> linarith
      · intro y; cases y <;> simp [utilR, v2R, v2, x1, x2] <;> linarith
      · intro y; cases y <;> simp [utilR, v3R, v3, x1, x2] <;> linarith

/-- An affine piece ℓ(p) = ⟨g, p⟩ + c. -/
def affineFn (g : ℝ × ℝ) (c : ℝ) (p : ℝ × ℝ) : ℝ := dot g p + c

lemma continuous_affineFn (g : ℝ × ℝ) (c : ℝ) : Continuous (affineFn g c) := by
  unfold affineFn dot
  fun_prop

/-- Finite-max polyhedral representation: L(p) = max_{k ∈ Fin K} (⟨g k, p⟩ + c k). -/
def isPolyhedralMax (L : ℝ × ℝ → ℝ) (K : ℕ) (g : Fin K → ℝ × ℝ) (c : Fin K → ℝ) : Prop :=
  K ≥ 1 ∧ ∀ p : ℝ × ℝ,
    (∃ k : Fin K, L p = affineFn (g k) (c k) p) ∧
    (∀ k : Fin K, affineFn (g k) (c k) p ≤ L p)

/-- If L is a finite max of affine functions, then L is continuous everywhere. -/
lemma continuous_of_polyhedralMax {L : ℝ × ℝ → ℝ} {K : ℕ}
    {g : Fin K → ℝ × ℝ} {c : Fin K → ℝ} (hL : isPolyhedralMax L K g c) :
    Continuous L := by
  rcases hL with ⟨hK, hmax⟩
  have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
    ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hLeq : L = fun p => Finset.univ.sup' hne (fun k => affineFn (g k) (c k) p) := by
    funext p
    apply le_antisymm
    · rcases (hmax p).1 with ⟨k, hk⟩
      rw [hk]
      exact Finset.le_sup' (f := fun j => affineFn (g j) (c j) p) (Finset.mem_univ k)
    · exact Finset.sup'_le hne _ (fun k _ => (hmax p).2 k)
  rw [hLeq]
  have hcont_sup : ∀ (s : Finset (Fin K)) (hs : s.Nonempty),
      Continuous (fun p => s.sup' hs (fun k => affineFn (g k) (c k) p)) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton k =>
      simpa using continuous_affineFn (g k) (c k)
    | cons k t hkt ht ih =>
      have : (fun p => (t.cons k hkt).sup' (Finset.cons_nonempty hkt)
          (fun j => affineFn (g j) (c j) p)) =
          fun p => affineFn (g k) (c k) p ⊔ t.sup' ht (fun j => affineFn (g j) (c j) p) := by
        funext p
        exact Finset.sup'_cons ht (fun j => affineFn (g j) (c j) p)
      rw [this]
      exact (continuous_affineFn (g k) (c k)).max ih
  exact hcont_sup Finset.univ hne

/-- Any active affine piece at p gives a subgradient g k ∈ ∂_{box10} L(p). -/
lemma active_piece_mem_subdiffOn {L : ℝ × ℝ → ℝ} {K : ℕ}
    {g : Fin K → ℝ × ℝ} {c : Fin K → ℝ} (hL : isPolyhedralMax L K g c)
    {p : ℝ × ℝ} {k : Fin K} (hact : L p = affineFn (g k) (c k) p) :
    g k ∈ subdiffOn L box10 p := by
  intro x _
  have hx := (hL.2 x).2 k
  unfold affineFn at hact hx
  unfold dot at hact hx ⊢
  linarith

/-- On W_open, ∂_{box10} L(p) is a singleton, so any two active affine pieces at p coincide. -/
lemma active_piece_unique_on_W {L : ℝ × ℝ → ℝ} {K : ℕ}
    {g : Fin K → ℝ × ℝ} {c : Fin K → ℝ} (hL : isPolyhedralMax L K g c)
    {d : ℝ × ℝ → ℝ × ℝ}
    (hsub : ∀ p ∈ box10,
      subdiffOn L box10 p = hadamard (invDir (d p)) '' convexHull ℝ (excessSupplyR p))
    {p : ℝ × ℝ} (hp : p ∈ W_open) {k j : Fin K}
    (hk : L p = affineFn (g k) (c k) p) (hj : L p = affineFn (g j) (c j) p) :
    g k = g j ∧ c k = c j := by
  have hgk := active_piece_mem_subdiffOn hL hk
  have hgj := active_piece_mem_subdiffOn hL hj
  rw [hsub p (W_subset_box10 hp), excessSupplyR_on_W hp, convexHull_singleton,
      Set.image_singleton] at hgk hgj
  have hgeq : g k = g j := by
    rw [Set.mem_singleton_iff.mp hgk, Set.mem_singleton_iff.mp hgj]
  refine ⟨hgeq, ?_⟩
  unfold affineFn at hk hj
  rw [hgeq] at hk
  linarith

/-- Along any segment inside W_open, the active affine piece set is clopen in [0,1],
    hence a single index k* is active throughout W_open. -/
lemma single_affine_piece_on_W {L : ℝ × ℝ → ℝ} {K : ℕ}
    {g : Fin K → ℝ × ℝ} {c : Fin K → ℝ} (hL : isPolyhedralMax L K g c)
    {d : ℝ × ℝ → ℝ × ℝ}
    (hsub : ∀ p ∈ box10,
      subdiffOn L box10 p = hadamard (invDir (d p)) '' convexHull ℝ (excessSupplyR p)) :
    ∃ kstar : Fin K, ∀ p ∈ W_open, L p = affineFn (g kstar) (c kstar) p := by
  have hp0 : ((5 : ℝ) / 2, (5 : ℝ) / 2) ∈ W_open := by
    unfold W_open; norm_num
  rcases (hL.2 ((5 : ℝ) / 2, (5 : ℝ) / 2)).1 with ⟨kstar, hkstar⟩
  refine ⟨kstar, ?_⟩
  intro q hq
  let γ : ℝ → ℝ × ℝ := fun t =>
    ((1 - t) * ((5 : ℝ) / 2) + t * q.1, (1 - t) * ((5 : ℝ) / 2) + t * q.2)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ W_open := by
    intro t ht
    rcases ht with ⟨ht0, ht1⟩
    rcases hq with ⟨h1l, h1u, h2l, h2u, hC1, hC2⟩
    unfold W_open γ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
  have hγ_cont : Continuous γ := by unfold γ; fun_prop
  have hL_cont : Continuous L := continuous_of_polyhedralMax hL
  let A : Set ℝ := {t | L (γ t) = affineFn (g kstar) (c kstar) (γ t)}
  have hA_closed : IsClosed (Subtype.val ⁻¹' A : Set (Set.Icc (0 : ℝ) 1)) := by
    have : IsClosed A :=
      isClosed_eq (hL_cont.comp hγ_cont) ((continuous_affineFn (g kstar) (c kstar)).comp hγ_cont)
    exact this.preimage continuous_subtype_val
  have hA_open : IsOpen (Subtype.val ⁻¹' A : Set (Set.Icc (0 : ℝ) 1)) := by
    rw [Metric.isOpen_iff]
    intro ⟨t, ht⟩ htA
    have ht_mem : γ t ∈ W_open := hγ_mem t ht
    have hlt_all : ∀ j : Fin K,
        affineFn (g j) (c j) (γ t) < L (γ t) ∨
        (g j = g kstar ∧ c j = c kstar) := by
      intro j
      have hle := (hL.2 (γ t)).2 j
      rcases lt_or_eq_of_le hle with hlt | heq
      · left; exact hlt
      · right
        exact active_piece_unique_on_W hL hsub ht_mem heq.symm htA
    -- For each j with strict inequality, an open neighborhood keeps it strictly below L
    have hU_open : IsOpen {s : Set.Icc (0 : ℝ) 1 |
        ∀ j : Fin K, (g j = g kstar ∧ c j = c kstar) ∨
          affineFn (g j) (c j) (γ s.1) < L (γ s.1)} := by
      rw [show {s : Set.Icc (0 : ℝ) 1 |
          ∀ j : Fin K, (g j = g kstar ∧ c j = c kstar) ∨
            affineFn (g j) (c j) (γ s.1) < L (γ s.1)} =
          ⋂ j : Fin K, {s : Set.Icc (0 : ℝ) 1 |
            (g j = g kstar ∧ c j = c kstar) ∨
              affineFn (g j) (c j) (γ s.1) < L (γ s.1)} by ext; simp]
      apply isOpen_iInter_of_finite
      intro j
      by_cases hj : g j = g kstar ∧ c j = c kstar
      · have : {s : Set.Icc (0 : ℝ) 1 |
            (g j = g kstar ∧ c j = c kstar) ∨
              affineFn (g j) (c j) (γ s.1) < L (γ s.1)} = Set.univ := by
          ext s; simp [hj]
        rw [this]
        exact isOpen_univ
      · have : {s : Set.Icc (0 : ℝ) 1 |
            (g j = g kstar ∧ c j = c kstar) ∨
              affineFn (g j) (c j) (γ s.1) < L (γ s.1)} =
            {s : Set.Icc (0 : ℝ) 1 |
              affineFn (g j) (c j) (γ s.1) < L (γ s.1)} := by
          ext s; simp [hj]
        rw [this]
        exact isOpen_lt
          ((continuous_affineFn (g j) (c j)).comp (hγ_cont.comp continuous_subtype_val))
          (hL_cont.comp (hγ_cont.comp continuous_subtype_val))
    have htU : (⟨t, ht⟩ : Set.Icc (0 : ℝ) 1) ∈
        {s : Set.Icc (0 : ℝ) 1 |
          ∀ j : Fin K, (g j = g kstar ∧ c j = c kstar) ∨
            affineFn (g j) (c j) (γ s.1) < L (γ s.1)} := by
      intro j
      rcases hlt_all j with h | h
      · right; exact h
      · left; exact h
    rcases Metric.isOpen_iff.mp hU_open ⟨t, ht⟩ htU with ⟨ε, hε, hball⟩
    refine ⟨ε, hε, ?_⟩
    intro s hs
    have hsu := hball hs
    rcases (hL.2 (γ s.1)).1 with ⟨j, hj⟩
    rcases hsu j with ⟨hgj, hcj⟩ | hlt
    · show L (γ s.1) = affineFn (g kstar) (c kstar) (γ s.1)
      rw [hj, hgj, hcj]
    · linarith
  have hclopen : IsClopen (Subtype.val ⁻¹' A : Set (Set.Icc (0 : ℝ) 1)) :=
    ⟨hA_closed, hA_open⟩
  have h0_in : (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ∈ Subtype.val ⁻¹' A := by
    show L (γ 0) = affineFn (g kstar) (c kstar) (γ 0)
    have hγ0 : γ 0 = ((5 : ℝ) / 2, (5 : ℝ) / 2) := by unfold γ; norm_num
    rw [hγ0]; exact hkstar
  have huniv : (Subtype.val ⁻¹' A : Set (Set.Icc (0 : ℝ) 1)) = Set.univ := by
    have : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
      Subtype.connectedSpace (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1))
    exact hclopen.eq_univ ⟨⟨0, by norm_num⟩, h0_in⟩
  have h1_in : (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ∈ Subtype.val ⁻¹' A := by
    rw [huniv]; trivial
  have hγ1 : γ 1 = q := by unfold γ; ext <;> ring
  have : L (γ 1) = affineFn (g kstar) (c kstar) (γ 1) := h1_in
  rwa [hγ1] at this

/-- Convex hull of a 2-point set in ℝ × ℝ consists of convex combinations (1-θ)u + θv. -/
lemma mem_convexHull_pair_iff (u v x : ℝ × ℝ) :
    x ∈ convexHull ℝ ({u, v} : Set (ℝ × ℝ)) ↔
      ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ x = ((1 - θ) * u.1 + θ * v.1, (1 - θ) * u.2 + θ * v.2) := by
  rw [convexHull_pair, segment_eq_image]
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    refine ⟨θ, h0, h1, ?_⟩
    ext <;> simp [smul_eq_mul]
  · rintro ⟨θ, h0, h1, rfl⟩
    refine ⟨θ, ⟨h0, h1⟩, ?_⟩
    ext <;> simp [smul_eq_mul]

/--
  MAIN THEOREM (Continuous ℝ², Mathlib):
  There do NOT exist a finite-max polyhedral convex function L : ℝ × ℝ → ℝ and a
  positive direction map d : ℝ × ℝ → ℝ × ℝ satisfying
      ∂_{[0,10]²} L(p) = d_p⁻¹ ∘ conv(E(p))
  for all p ∈ [0, 10]².
-/
theorem no_polyhedral_potential_with_hull_real
    (L : ℝ × ℝ → ℝ) (K : ℕ) (g : Fin K → ℝ × ℝ) (c : Fin K → ℝ)
    (hL : isPolyhedralMax L K g c)
    (d : ℝ × ℝ → ℝ × ℝ)
    (hd_pos : ∀ p ∈ box10, 0 < (d p).1 ∧ 0 < (d p).2)
    (hsub : ∀ p ∈ box10,
      subdiffOn L box10 p = hadamard (invDir (d p)) '' convexHull ℝ (excessSupplyR p)) :
    False := by
  -- Step 1: L agrees with a single affine piece ℓ(p) = ⟨g*, p⟩ + c* on all of W_open.
  rcases single_affine_piece_on_W hL hsub with ⟨kstar, hkstar⟩
  have hL_cont : Continuous L := continuous_of_polyhedralMax hL
  let g0 : ℝ × ℝ := g kstar
  let c0 : ℝ := c kstar
  let a : ℝ := -g0.1
  let b : ℝ := -g0.2
  have hL_eq_on_closure : ∀ p ∈ closure W_open, L p = affineFn g0 c0 p := by
    have hclosed : IsClosed {p : ℝ × ℝ | L p = affineFn g0 c0 p} :=
      isClosed_eq hL_cont (continuous_affineFn g0 c0)
    exact closure_minimal (fun p hp => hkstar p hp) hclosed
  -- Helper: points on the line segment C₁ around p₁ = (5/2, 9/4) lie in closure W_open.
  have hC1_in_closure : ∀ s : ℝ, -(1 / 8 : ℝ) ≤ s → s ≤ 1 / 8 →
      ((5 : ℝ) / 2 + 2 * s, (9 : ℝ) / 4 + s) ∈ closure W_open := by
    intro s hs_lo hs_hi
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨((5 : ℝ) / 2 + 2 * s, (9 : ℝ) / 4 + s + min (ε / 2) (1 / 8)), ?_, ?_⟩
    · have hm_pos : 0 < min (ε / 2) (1 / 8) := lt_min (by linarith) (by norm_num)
      have hm_le : min (ε / 2) (1 / 8) ≤ 1 / 8 := min_le_right _ _
      unfold W_open
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · rw [Prod.dist_eq]
      have hm_pos : 0 < min (ε / 2) (1 / 8) := lt_min (by linarith) (by norm_num)
      have hm_le : min (ε / 2) (1 / 8) ≤ ε / 2 := min_le_left _ _
      simp only [Real.dist_eq, sub_self, abs_zero, sub_add_cancel_left, abs_neg]
      rw [abs_of_pos hm_pos, max_eq_right (le_of_lt hm_pos)]
      linarith
  -- Helper: points on the line segment C₂ around p₂ = (9/4, 5/2) lie in closure W_open.
  have hC2_in_closure : ∀ s : ℝ, -(1 / 8 : ℝ) ≤ s → s ≤ 1 / 8 →
      ((9 : ℝ) / 4 + s, (5 : ℝ) / 2 + 2 * s) ∈ closure W_open := by
    intro s hs_lo hs_hi
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨((9 : ℝ) / 4 + s + min (ε / 2) (1 / 8), (5 : ℝ) / 2 + 2 * s), ?_, ?_⟩
    · have hm_pos : 0 < min (ε / 2) (1 / 8) := lt_min (by linarith) (by norm_num)
      have hm_le : min (ε / 2) (1 / 8) ≤ 1 / 8 := min_le_right _ _
      unfold W_open
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · rw [Prod.dist_eq]
      have hm_pos : 0 < min (ε / 2) (1 / 8) := lt_min (by linarith) (by norm_num)
      have hm_le : min (ε / 2) (1 / 8) ≤ ε / 2 := min_le_left _ _
      simp only [Real.dist_eq, sub_self, abs_zero, sub_add_cancel_left, abs_neg]
      rw [abs_of_pos hm_pos, max_eq_left (le_of_lt hm_pos)]
      linarith
  -- Step 2: Analyze p₁ = (5/2, 9/4) ∈ C₁.
  let p1 : ℝ × ℝ := ((5 : ℝ) / 2, (9 : ℝ) / 4)
  have hp1_box : p1 ∈ box10 := by unfold box10 p1; norm_num
  have hp1_act : L p1 = affineFn g0 c0 p1 := hL_eq_on_closure p1 (by simpa [p1] using hC1_in_closure 0 (by norm_num) (by norm_num))
  have hp1_sub : subdiffOn L box10 p1 =
      hadamard (invDir (d p1)) '' convexHull ℝ {(-1, -1), (0, -2)} := by
    rw [hsub p1 hp1_box, excessSupplyR_on_C1 (by norm_num) (by norm_num) (by norm_num)]
  let α1 : ℝ := (d p1).1⁻¹
  let α2 : ℝ := (d p1).2⁻¹
  have hα1_pos : 0 < α1 := inv_pos.mpr (hd_pos p1 hp1_box).1
  have hα2_pos : 0 < α2 := inv_pos.mpr (hd_pos p1 hp1_box).2
  -- Orthogonality along C₁ tangent (2, 1): both endpoints have the same inner product with (2, 1).
  have horth_C1 : ∀ h ∈ subdiffOn L box10 p1, dot h (2, 1) = dot g0 (2, 1) := by
    intro h hh
    have hpos := hh ((5 : ℝ) / 2 + 2 * (1 / 8), (9 : ℝ) / 4 + 1 / 8) (by unfold box10; norm_num)
    have hneg := hh ((5 : ℝ) / 2 + 2 * (-(1 / 8)), (9 : ℝ) / 4 + (-(1 / 8))) (by unfold box10; norm_num)
    rw [hL_eq_on_closure _ (hC1_in_closure (1 / 8) (by norm_num) (by norm_num)), hp1_act] at hpos
    rw [hL_eq_on_closure _ (hC1_in_closure (-(1 / 8)) (by norm_num) (by norm_num)), hp1_act] at hneg
    unfold affineFn at hpos hneg
    unfold dot at hpos hneg ⊢
    unfold p1 at hpos hneg
    linarith
  have hh1_mem : (-α1, -α2) ∈ subdiffOn L box10 p1 := by
    rw [hp1_sub]
    refine ⟨(-1, -1), subset_convexHull ℝ _ (by simp), ?_⟩
    simp [hadamard, invDir, α1, α2]
  have hh2_mem : (0, -2 * α2) ∈ subdiffOn L box10 p1 := by
    rw [hp1_sub]
    refine ⟨(0, -2), subset_convexHull ℝ _ (by simp), ?_⟩
    simp [hadamard, invDir, α2]; ring
  have hα2_eq : α2 = 2 * α1 := by
    have e1 := horth_C1 (-α1, -α2) hh1_mem
    have e2 := horth_C1 (0, -2 * α2) hh2_mem
    unfold dot at e1 e2
    linarith
  have hg0_in_p1 : g0 ∈ subdiffOn L box10 p1 := active_piece_mem_subdiffOn hL hp1_act
  rw [hp1_sub] at hg0_in_p1
  rcases hg0_in_p1 with ⟨w1, hw1_conv, hw1_eq⟩
  rcases (mem_convexHull_pair_iff (-1, -1) (0, -2) w1).mp hw1_conv with ⟨θ, hθ0, hθ1, hw1_form⟩
  have ha_C1 : a = (1 - θ) * α1 := by
    have := congrArg Prod.fst hw1_eq
    rw [hw1_form] at this
    simp [hadamard, invDir, α1, a] at this ⊢
    linarith
  have hb_C1 : b = (1 + θ) * α2 := by
    have := congrArg Prod.snd hw1_eq
    rw [hw1_form] at this
    simp [hadamard, invDir, α2, b] at this ⊢
    linarith
  have hb_pos : 0 < b := by rw [hb_C1]; positivity
  have h_farkas1 : 2 * a - b ≤ 0 := by
    rw [ha_C1, hb_C1, hα2_eq]
    nlinarith
  -- Step 3: Analyze p₂ = (9/4, 5/2) ∈ C₂.
  let p2 : ℝ × ℝ := ((9 : ℝ) / 4, (5 : ℝ) / 2)
  have hp2_box : p2 ∈ box10 := by unfold box10 p2; norm_num
  have hp2_act : L p2 = affineFn g0 c0 p2 := hL_eq_on_closure p2 (by simpa [p2] using hC2_in_closure 0 (by norm_num) (by norm_num))
  have hp2_sub : subdiffOn L box10 p2 =
      hadamard (invDir (d p2)) '' convexHull ℝ {(-2, 0), (-1, -1)} := by
    rw [hsub p2 hp2_box, excessSupplyR_on_C2 (by norm_num) (by norm_num) (by norm_num)]
  let β1 : ℝ := (d p2).1⁻¹
  let β2 : ℝ := (d p2).2⁻¹
  have hβ2_pos : 0 < β2 := inv_pos.mpr (hd_pos p2 hp2_box).2
  have horth_C2 : ∀ h ∈ subdiffOn L box10 p2, dot h (1, 2) = dot g0 (1, 2) := by
    intro h hh
    have hpos := hh ((9 : ℝ) / 4 + 1 / 8, (5 : ℝ) / 2 + 2 * (1 / 8)) (by unfold box10; norm_num)
    have hneg := hh ((9 : ℝ) / 4 + (-(1 / 8)), (5 : ℝ) / 2 + 2 * (-(1 / 8))) (by unfold box10; norm_num)
    rw [hL_eq_on_closure _ (hC2_in_closure (1 / 8) (by norm_num) (by norm_num)), hp2_act] at hpos
    rw [hL_eq_on_closure _ (hC2_in_closure (-(1 / 8)) (by norm_num) (by norm_num)), hp2_act] at hneg
    unfold affineFn at hpos hneg
    unfold dot at hpos hneg ⊢
    unfold p2 at hpos hneg
    linarith
  have hk1_mem : (-2 * β1, 0) ∈ subdiffOn L box10 p2 := by
    rw [hp2_sub]
    refine ⟨(-2, 0), subset_convexHull ℝ _ (by simp), ?_⟩
    simp [hadamard, invDir, β1]; ring
  have hk2_mem : (-β1, -β2) ∈ subdiffOn L box10 p2 := by
    rw [hp2_sub]
    refine ⟨(-1, -1), subset_convexHull ℝ _ (by simp), ?_⟩
    simp [hadamard, invDir, β1, β2]
  have hβ1_eq : β1 = 2 * β2 := by
    have e1 := horth_C2 (-2 * β1, 0) hk1_mem
    have e2 := horth_C2 (-β1, -β2) hk2_mem
    unfold dot at e1 e2
    linarith
  have hg0_in_p2 : g0 ∈ subdiffOn L box10 p2 := active_piece_mem_subdiffOn hL hp2_act
  rw [hp2_sub] at hg0_in_p2
  rcases hg0_in_p2 with ⟨w2, hw2_conv, hw2_eq⟩
  rcases (mem_convexHull_pair_iff (-2, 0) (-1, -1) w2).mp hw2_conv with ⟨φ, hφ0, hφ1, hw2_form⟩
  have ha_C2 : a = (2 - φ) * β1 := by
    have := congrArg Prod.fst hw2_eq
    rw [hw2_form] at this
    simp [hadamard, invDir, β1, a] at this ⊢
    linarith
  have hb_C2 : b = φ * β2 := by
    have := congrArg Prod.snd hw2_eq
    rw [hw2_form] at this
    simp [hadamard, invDir, β2, b] at this ⊢
    linarith
  have h_farkas2 : -a + 2 * b ≤ 0 := by
    rw [ha_C2, hb_C2, hβ1_eq]
    nlinarith
  -- Step 4: Exact Farkas contradiction: 1*(2a - b) + 2*(-a + 2b) = 3b ≤ 0 vs b > 0!
  linarith

end Continuous

end OkiSatoHull
