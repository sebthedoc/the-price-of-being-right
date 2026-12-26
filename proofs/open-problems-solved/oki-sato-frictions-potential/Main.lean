/-
  Pure Lean 4.36 Draft (zero imports, zero sorry, zero Mathlib)

  Counterexample to Oki & Sato (arXiv:2604.10563v3, Section 6, Problem 6.2)
  WITH THE CONVEX HULL included in condition (i):
      ∂L(p) = d_p^{-1} ∘ conv(s - ∑_{i ∈ N} D_i(p))   for all p ≤ p̲,
  where L : ℝ₊^M → ℝ₊ is a polyhedral convex function and d : ℝ₊^M → ℝ₊₊^M.

  Market instance (M = {1, 2}, supply s = (1, 1), buyers N = {1, 2, 3}):
    v₁(0,0) = 0, v₁(1,0) = 10, v₁(0,1) = 12, v₁(1,1) = 13
    v₂(0,0) = 0, v₂(1,0) = 12, v₂(0,1) = 10, v₂(1,1) = 13
    v₃(0,0) = 0, v₃(1,0) = 10, v₃(0,1) = 10, v₃(1,1) = 15

    q₁₁(p₁) = p₁,   q₁₂(p₂) = 2 p₂
    q₂₁(p₁) = 2 p₁, q₂₂(p₂) = p₂
    q₃₁(p₁) = p₁,   q₃₂(p₂) = p₂

  Note: q'_{ij} is non-separable since det [[1, 2], [2, 1]] = -3 ≠ 0.
  Minimum equilibrium price: p̲ = (10, 10).

  On the bounded open triangle
      W = int conv{(2,2), (3, 5/2), (5/2, 3)} ⊂ (2, 3)² ⊂ [0, 10]²:
    * For all p ∈ W:   E(p) = {(-1, -1)} (singleton)
    * On C₁ = ((2,2), (3, 5/2)):   p(s) = (2 + 2s, 2 + s),  E(p) = {(-1,-1), (0,-2)}
    * On C₂ = ((2,2), (5/2, 3)):   q(s) = (2 + s, 2 + 2s),  E(q) = {(-2,0), (-1,-1)}

  Since L is polyhedral and ∂L(p) is a singleton on the connected open triangle W,
  L is affine on W (and by continuity on closure(W)) with a single gradient g = (-a, -b).
  Exact 2-row Farkas contradiction on (a, b):
    * From C₁:  2a - b ≤ 0  (and b > 0)   [weight 1]
    * From C₂: -a + 2b ≤ 0                [weight 2]
    * Sum:      3b ≤ 0, contradicting b > 0.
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

/-! ## 4. Utilities and demand predicate (cleared denominator den > 0) -/

/-- Scaled utility den * u_i(x; p₁/den, p₂/den) = den * v_i(x) - s₁ * p₁ * x₁ - s₂ * p₂ * x₂. -/
def scaledUtil (v : Bundle → Int) (s1 s2 den p1 p2 : Int) (x : Bundle) : Int :=
  den * v x - s1 * p1 * x1 x - s2 * p2 * x2 x

def inDemand (v : Bundle → Int) (s1 s2 den p1 p2 : Int) (x : Bundle) : Prop :=
  ∀ y : Bundle, scaledUtil v s1 s2 den p1 p2 y ≤ scaledUtil v s1 s2 den p1 p2 x

def u1 (den p1 p2 : Int) (x : Bundle) : Int := scaledUtil v1 slope11 slope12 den p1 p2 x
def u2 (den p1 p2 : Int) (x : Bundle) : Int := scaledUtil v2 slope21 slope22 den p1 p2 x
def u3 (den p1 p2 : Int) (x : Bundle) : Int := scaledUtil v3 slope31 slope32 den p1 p2 x

/-! ## 5. Minimum equilibrium price p̲ = (10, 10) -/

/-- At p = (10, 10) (den = 1), (b10, b01, b00) is a Walrasian equilibrium allocation. -/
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

/-- Minimality: for ANY rational price (p1/den, p2/den) with den > 0, p1 ≥ 0, p2 ≥ 0
    that admits a Walrasian equilibrium allocation (a1, a2, a3), we must have
    p1 ≥ 10 * den ∧ p2 ≥ 10 * den. -/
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

/-! ## 6. Exact demand sets on W, C₁, C₂ (for ALL rational prices in (2, 3)²) -/

/-- For any rational price (p1/den, p2/den) strictly inside the open wedge W:
    2*den < p1 < 3*den, 2*den < p2 < 3*den, 2*p2 - p1 - 2*den > 0, p2 - 2*p1 + 2*den < 0,
    the demands are uniquely D₁ = {b10}, D₂ = {b01}, D₃ = {b11}, so E(p) = {(-1, -1)}. -/
theorem demand_on_W
    (den p1 p2 : Int) (hden : den > 0)
    (hp1_lo : 2 * den < p1) (hp1_hi : p1 < 3 * den)
    (hp2_lo : 2 * den < p2) (hp2_hi : p2 < 3 * den)
    (hC1 : 2 * p2 - p1 - 2 * den > 0)
    (hC2 : p2 - 2 * p1 + 2 * den < 0) :
    (∀ y, inDemand v1 slope11 slope12 den p1 p2 y ↔ y = .b10) ∧
    (∀ y, inDemand v2 slope21 slope22 den p1 p2 y ↔ y = .b01) ∧
    (∀ y, inDemand v3 slope31 slope32 den p1 p2 y ↔ y = .b11) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y
    constructor
    · intro hy
      cases y
      · have h := hy .b10; simp [scaledUtil, v1, x1, x2, slope11, slope12] at h; omega
      · rfl
      · have h := hy .b10; simp [scaledUtil, v1, x1, x2, slope11, slope12] at h; omega
      · have h := hy .b10; simp [scaledUtil, v1, x1, x2, slope11, slope12] at h; omega
    · intro hy; subst hy; intro z
      cases z <;> simp [scaledUtil, v1, x1, x2, slope11, slope12] <;> omega
  · intro y
    constructor
    · intro hy
      cases y
      · have h := hy .b01; simp [scaledUtil, v2, x1, x2, slope21, slope22] at h; omega
      · have h := hy .b01; simp [scaledUtil, v2, x1, x2, slope21, slope22] at h; omega
      · rfl
      · have h := hy .b01; simp [scaledUtil, v2, x1, x2, slope21, slope22] at h; omega
    · intro hy; subst hy; intro z
      cases z <;> simp [scaledUtil, v2, x1, x2, slope21, slope22] <;> omega
  · intro y
    constructor
    · intro hy
      cases y
      · have h := hy .b11; simp [scaledUtil, v3, x1, x2, slope31, slope32] at h; omega
      · have h := hy .b11; simp [scaledUtil, v3, x1, x2, slope31, slope32] at h; omega
      · have h := hy .b11; simp [scaledUtil, v3, x1, x2, slope31, slope32] at h; omega
      · rfl
    · intro hy; subst hy; intro z
      cases z <;> simp [scaledUtil, v3, x1, x2, slope31, slope32] <;> omega

/-- On the open segment C₁: 2*p2 - p1 - 2*den = 0 inside (2,3)²,
    D₁ = {b10, b01}, D₂ = {b01}, D₃ = {b11}, so E(p) = {(-1, -1), (0, -2)}. -/
theorem demand_on_C1
    (den p1 p2 : Int) (hden : den > 0)
    (hp1_lo : 2 * den < p1) (hp1_hi : p1 < 3 * den)
    (hp2_lo : 2 * den < p2) (hp2_hi : p2 < 3 * den)
    (hC1 : 2 * p2 - p1 - 2 * den = 0) :
    (∀ y, inDemand v1 slope11 slope12 den p1 p2 y ↔ (y = .b10 ∨ y = .b01)) ∧
    (∀ y, inDemand v2 slope21 slope22 den p1 p2 y ↔ y = .b01) ∧
    (∀ y, inDemand v3 slope31 slope32 den p1 p2 y ↔ y = .b11) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y
    constructor
    · intro hy
      cases y
      · have h := hy .b10; simp [scaledUtil, v1, x1, x2, slope11, slope12] at h; omega
      · left; rfl
      · right; rfl
      · have h := hy .b10; simp [scaledUtil, v1, x1, x2, slope11, slope12] at h; omega
    · intro hy
      rcases hy with rfl | rfl
      · intro z; cases z <;> simp [scaledUtil, v1, x1, x2, slope11, slope12] <;> omega
      · intro z; cases z <;> simp [scaledUtil, v1, x1, x2, slope11, slope12] <;> omega
  · intro y
    constructor
    · intro hy
      cases y
      · have h := hy .b01; simp [scaledUtil, v2, x1, x2, slope21, slope22] at h; omega
      · have h := hy .b01; simp [scaledUtil, v2, x1, x2, slope21, slope22] at h; omega
      · rfl
      · have h := hy .b01; simp [scaledUtil, v2, x1, x2, slope21, slope22] at h; omega
    · intro hy; subst hy; intro z
      cases z <;> simp [scaledUtil, v2, x1, x2, slope21, slope22] <;> omega
  · intro y
    constructor
    · intro hy
      cases y
      · have h := hy .b11; simp [scaledUtil, v3, x1, x2, slope31, slope32] at h; omega
      · have h := hy .b11; simp [scaledUtil, v3, x1, x2, slope31, slope32] at h; omega
      · have h := hy .b11; simp [scaledUtil, v3, x1, x2, slope31, slope32] at h; omega
      · rfl
    · intro hy; subst hy; intro z
      cases z <;> simp [scaledUtil, v3, x1, x2, slope31, slope32] <;> omega

/-- On the open segment C₂: p2 - 2*p1 + 2*den = 0 inside (2,3)²,
    D₁ = {b10}, D₂ = {b10, b01}, D₃ = {b11}, so E(q) = {(-2, 0), (-1, -1)}. -/
theorem demand_on_C2
    (den p1 p2 : Int) (hden : den > 0)
    (hp1_lo : 2 * den < p1) (hp1_hi : p1 < 3 * den)
    (hp2_lo : 2 * den < p2) (hp2_hi : p2 < 3 * den)
    (hC2 : p2 - 2 * p1 + 2 * den = 0) :
    (∀ y, inDemand v1 slope11 slope12 den p1 p2 y ↔ y = .b10) ∧
    (∀ y, inDemand v2 slope21 slope22 den p1 p2 y ↔ (y = .b10 ∨ y = .b01)) ∧
    (∀ y, inDemand v3 slope31 slope32 den p1 p2 y ↔ y = .b11) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y
    constructor
    · intro hy
      cases y
      · have h := hy .b10; simp [scaledUtil, v1, x1, x2, slope11, slope12] at h; omega
      · rfl
      · have h := hy .b10; simp [scaledUtil, v1, x1, x2, slope11, slope12] at h; omega
      · have h := hy .b10; simp [scaledUtil, v1, x1, x2, slope11, slope12] at h; omega
    · intro hy; subst hy; intro z
      cases z <;> simp [scaledUtil, v1, x1, x2, slope11, slope12] <;> omega
  · intro y
    constructor
    · intro hy
      cases y
      · have h := hy .b01; simp [scaledUtil, v2, x1, x2, slope21, slope22] at h; omega
      · left; rfl
      · right; rfl
      · have h := hy .b01; simp [scaledUtil, v2, x1, x2, slope21, slope22] at h; omega
    · intro hy
      rcases hy with rfl | rfl
      · intro z; cases z <;> simp [scaledUtil, v2, x1, x2, slope21, slope22] <;> omega
      · intro z; cases z <;> simp [scaledUtil, v2, x1, x2, slope21, slope22] <;> omega
  · intro y
    constructor
    · intro hy
      cases y
      · have h := hy .b11; simp [scaledUtil, v3, x1, x2, slope31, slope32] at h; omega
      · have h := hy .b11; simp [scaledUtil, v3, x1, x2, slope31, slope32] at h; omega
      · have h := hy .b11; simp [scaledUtil, v3, x1, x2, slope31, slope32] at h; omega
      · rfl
    · intro hy; subst hy; intro z
      cases z <;> simp [scaledUtil, v3, x1, x2, slope31, slope32] <;> omega

/-! ## 7. Explicit sample witness points strictly below p̲ = (10, 10) -/

theorem witness_interior_W :
    (∀ y, inDemand v1 slope11 slope12 2 5 5 y ↔ y = .b10) ∧
    (∀ y, inDemand v2 slope21 slope22 2 5 5 y ↔ y = .b01) ∧
    (∀ y, inDemand v3 slope31 slope32 2 5 5 y ↔ y = .b11) :=
  demand_on_W 2 5 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem witness_mid_C1 :
    (∀ y, inDemand v1 slope11 slope12 4 10 9 y ↔ (y = .b10 ∨ y = .b01)) ∧
    (∀ y, inDemand v2 slope21 slope22 4 10 9 y ↔ y = .b01) ∧
    (∀ y, inDemand v3 slope31 slope32 4 10 9 y ↔ y = .b11) :=
  demand_on_C1 4 10 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem witness_mid_C2 :
    (∀ y, inDemand v1 slope11 slope12 4 9 10 y ↔ y = .b10) ∧
    (∀ y, inDemand v2 slope21 slope22 4 9 10 y ↔ (y = .b10 ∨ y = .b01)) ∧
    (∀ y, inDemand v3 slope31 slope32 4 9 10 y ↔ y = .b11) :=
  demand_on_C2 4 9 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ## 8. Exact Farkas contradiction (no polyhedral convex L and positive d_p exist) -/

/--
  Core algebraic Farkas contradiction (stated with cleared denominators so it holds
  identically over ℤ, ℚ, and ℝ):

  Let g = (-a, -b) be the constant gradient of the polyhedral convex function L on W.
  1. Along C₁ (tangent (2, 1), E = {(-1,-1), (0,-2)}), orthogonality gives
       2*α₁ + α₂ = 2*α₂,
     and g ∈ conv{(-α₁, -α₂), (0, -2*α₂)} gives (with θ ∈ [0, 1], cleared denom d₁ > 0):
       d₁ * a = t₁ * α₁,   d₁ * b = (2*d₁ - t₁) * α₂   (0 ≤ t₁ ≤ d₁).
     Hence 2*a - b ≤ 0  (and b > 0).

  2. Along C₂ (tangent (1, 2), E = {(-2,0), (-1,-1)}), orthogonality gives
       2*β₁ = β₁ + 2*β₂,
     and g ∈ conv{(-2*β₁, 0), (-β₁, -β₂)} gives (with φ ∈ [0, 1], cleared denom d₂ > 0):
       d₂ * a = (d₂ + t₂) * β₁,   d₂ * b = (d₂ - t₂) * β₂   (0 ≤ t₂ ≤ d₂).
     Hence -a + 2*b ≤ 0.

  3. Exact Farkas combination with weights (1, 2):
       1*(2*a - b) + 2*(-a + 2*b) = 3*b ≤ 0,
     contradicting b > 0!
-/
theorem farkas_core (a b : Int) (hb : b > 0)
    (h1 : 2 * a - b ≤ 0) (h2 : -a + 2 * b ≤ 0) : False := by
  omega

/-- Full derivation of the Farkas contradiction from the convex-combination conditions
    on C₁ and C₂ (over cleared-denominator integers). -/
theorem no_polyhedral_potential_with_hull
    (a b α1 α2 β1 β2 d1 t1 d2 t2 : Int)
    (hα1 : α1 > 0) (hα2 : α2 > 0) (hβ1 : β1 > 0) (hβ2 : β2 > 0)
    (hd1 : d1 > 0) (ht1_lo : 0 ≤ t1) (ht1_hi : t1 ≤ d1)
    (hd2 : d2 > 0) (ht2_lo : 0 ≤ t2) (ht2_hi : t2 ≤ d2)
    -- Orthogonality on C₁: ⟨(-α1,-α2), (2,1)⟩ = ⟨(0,-2α2), (2,1)⟩
    (horth1 : 2 * α1 + α2 = 2 * α2)
    -- g = (-a,-b) ∈ conv{(-α1,-α2), (0,-2α2)}
    (hga1 : d1 * a = t1 * α1)
    (hgb1 : d1 * b = (2 * d1 - t1) * α2)
    -- Orthogonality on C₂: ⟨(-2β1,0), (1,2)⟩ = ⟨(-β1,-β2), (1,2)⟩
    (horth2 : 2 * β1 = β1 + 2 * β2)
    -- g = (-a,-b) ∈ conv{(-2β1,0), (-β1,-β2)}
    (hga2 : d2 * a = (d2 + t2) * β1)
    (hgb2 : d2 * b = (d2 - t2) * β2) :
    False := by
  have hα2_eq : α2 = 2 * α1 := by omega
  have hβ1_eq : β1 = 2 * β2 := by omega
  -- Prove 2 * a ≤ b via d1 * (2*a - b) ≤ 0
  have hd1_a : d1 * (2 * a) = 2 * t1 * α1 := by
    have : d1 * (2 * a) = 2 * (d1 * a) := by
      rw [← Int.mul_assoc, Int.mul_comm d1 2, Int.mul_assoc]
    rw [this, hga1, Int.mul_assoc]
  have hd1_b : d1 * b = (4 * d1 - 2 * t1) * α1 := by
    rw [hgb1, hα2_eq]
    rw [← Int.mul_assoc]
    have : (2 * d1 - t1) * 2 = 4 * d1 - 2 * t1 := by omega
    rw [this]
  have h_diff1 : 2 * t1 ≤ 4 * d1 - 2 * t1 := by omega
  have h_mul1 : 2 * t1 * α1 ≤ (4 * d1 - 2 * t1) * α1 :=
    Int.mul_le_mul_of_nonneg_right h_diff1 (Int.le_of_lt hα1)
  have hd1_le : d1 * (2 * a) ≤ d1 * b := by rw [hd1_a, hd1_b]; exact h_mul1
  have h_f1 : 2 * a - b ≤ 0 := by
    have := Int.le_of_mul_le_mul_left hd1_le hd1
    omega
  -- Prove b > 0 from d1 * b = (4*d1 - 2*t1) * α1 > 0
  have hd1_b_pos : d1 * 0 < d1 * b := by
    rw [Int.mul_zero, hd1_b]
    exact Int.mul_pos (by omega) hα1
  have hb_pos : b > 0 := Int.lt_of_mul_lt_mul_left hd1_b_pos (Int.le_of_lt hd1)
  -- Prove -a + 2*b ≤ 0 via d2 * (2*b - a) ≤ 0
  have hd2_a : d2 * a = (2 * d2 + 2 * t2) * β2 := by
    rw [hga2, hβ1_eq]
    rw [← Int.mul_assoc]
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
  -- Exact Farkas contradiction: 1*(2a - b) + 2*(-a + 2b) = 3b ≤ 0 vs b > 0
  exact farkas_core a b hb_pos h_f1 h_f2

end OkiSatoHull
