# b-conjecture-hereditary-convexity: what is proved in Lean

File: `BConj.lean` (imports only Mathlib, Lean v4.36.0). Namespace `BConj`, `Vec n = Fin n → ℝ`.
All 12 listed results use only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `admit`, `native_decide`, `axiom`.

## Prior work

Question 15 was answered earlier by others: Zhen Wang, "A smooth counterexample to hereditary convexity of even log-concave measures", Zenodo, doi:10.5281/zenodo.25739671, 29 December 2026, posted about 19 hours before our release. Question 15 is therefore not claimed here as newly solved. Further results here, for which the gate found no earlier source: the necessary condition through Ball's 1-body, the failure for every linear image, and the violation by conditioned measures on convex sets. That search (arXiv, Zenodo, DataCite, GitHub, web) did not cover MathSciNet, zbMATH, journal sites or citation databases.

## Verdict
No error found in Theorem 1, Corollary 2 or the ellipsoid part of the Remark. Both claims of Corollary 2 and Theorem 1 are fully proved.

## Mapping to the package claims
| Package claim | Lean |
|---|---|
| Theorem 1: HC ⇒ K₁(f) is a Euclidean ball | `theorem1` (Z(x) = c/|x|), `theorem1_ball` (K₁ = ball) |
| Theorem 1, second part: S_#μ HC ⇒ K₁(f) ellipsoid | `theorem1_linear` |
| Corollary 2, n = 2, all even p ≥ 4, ε ≥ 0, S ∈ GL₂ | `corollary2` with `n := 2` |
| Extension to every n ≥ 2 | `corollary2` (general `n`) |
| Question 15 has a negative answer | `question15_false` |
| Remark: smooth, full-support tilt ν_α | `theorem1_smooth`, `corollary2_smooth`, `corollary2_witness` |
| Remark and §6: conditioned measures on compact C^∞_+ symmetric convex bodies (ellipsoids) | `theorem1_ellipsoids`, `corollary2_ellipsoids`, `corollary2_witness_ellipsoid` |

## Fidelity to the source definition (checked against the arXiv:2506.16941v1 TeX, Definition `def:curvature`, `eq:x2`, `q:ce`; and arXiv:2602.23350v2)
- The source allows ν log-concave w.r.t. μ (possibly on a smaller convex support) and even smooth u with L_μ u ∈ L²(ν). Both witness families lie in this class; the Gaussian tilts even have a smooth positive log-concave density w.r.t. μ, the narrowest class the source mentions (the one used for the B-conjecture).
- The source's vanishing-denominator convention (ratio = 0) is not used: in `Violation` the denominator is strictly positive and all four integrals converge.
- ψ is an even quadratic polynomial; ψ ∈ C^∞ and L_μψ ∈ L²(ν) are proved.
- ν is normalised to a probability measure (`Admissible.prob`).
- Condition (i) of the source definition, ⟨∇W(z), z⟩ ≥ 0, is not part of `HereditarilyConvex`; it holds automatically for even convex W. So `HereditarilyConvex` is weaker than or equal to the source property, which makes both Theorem 1 and the disproof at least as strong.
- `Ineq` asks nothing when `gam W ψ` is not ν-integrable (the left side is then +∞; `gam_nonneg`). The witnesses have it integrable.

## Not formalised
1. Theorem 1 takes `W` itself (f = exp(-W)); `muW` is the normalised measure. The pushforward identity is `map_muW`.
2. The slab K_{δ,R} = {|q·x| ≤ δ, |u·x| ≤ R} of the Remark (only the ellipsoid variant is done). That the ellipsoids are compact C^∞_+ bodies is not stated as a lemma.
3. The numerical and rational witnesses of §4 (α = 10000, p = 6, 8; GL₂ grid; anisotropic Gaussian) and `verify_witnesses.py`. Corollary 2 does not depend on them.
4. That some measure IS hereditarily convex (radial log-concave measures, source Proposition) is not proved; so non-vacuity of the hypothesis of Theorem 1 is shown only for the potential and the class of test measures (two `example`s).
5. §1.4 / §6 context: strong dimensional Brunn–Minkowski is not refuted or proved; remarks on the (B)-conjecture and on hereditary convexity being strictly stronger than it rest on external results.

## Small wording point in the package
The Remark calls ν_α "strictly log-concave". For Theorem 1's general W (convex, not strictly) the density exp(-W - α|P x|²/2) need not be strictly log-concave. It is in Corollary 2 with strictly convex W. Nothing depends on it.

## Difference in method
The limit α → ∞ is taken after a change of variables by a reflection and a dilation. Positivity of the denominator for finite α (integration by parts in ℝⁿ in the paper) is not needed: it tends to n - 1.

## Headline statements (verbatim)
```lean
/-- **Theorem 1.** If `μ ∝ exp (-W)` is hereditarily convex then `Z(x) = c/|x|`. -/
theorem theorem1 {n : ℕ} (hn : 2 ≤ n) {W : Vec n → ℝ} (hW : GoodPotential W)
    (hH : HereditarilyConvex W) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Vec n, x ≠ 0 → Zfun W x = c / √(dot x x)

/-- **Theorem 1, geometric form:** `K₁` is a Euclidean ball centred at the origin. -/
theorem theorem1_ball {n : ℕ} (hn : 2 ≤ n) {W : Vec n → ℝ} (hW : GoodPotential W)
    (hH : HereditarilyConvex W) :
    ∃ r : ℝ, 0 < r ∧ K1 W = {x | ∑ i, x i ^ 2 ≤ r ^ 2}

/-- **Theorem 1, second part:** if a linear image of `μ` is hereditarily convex, then `K₁` is an
ellipsoid centred at the origin. -/
theorem theorem1_linear {n : ℕ} (hn : 2 ≤ n) {W : Vec n → ℝ} (hW : GoodPotential W)
    (S : Vec n ≃ₗ[ℝ] Vec n) (hH : HereditarilyConvex (fun y => W (S.symm y))) :
    (muW W).map S = muW (fun y => W (S.symm y)) ∧
    ∃ r : ℝ, 0 < r ∧ K1 W = {x | ∑ i, (S x i) ^ 2 ≤ r ^ 2}

/-- **Theorem 1, restricted to smooth positive densities.** -/
theorem theorem1_smooth {n : ℕ} (hn : 2 ≤ n) {W : Vec n → ℝ} (hW : GoodPotential W)
    (hH : HereditarilyConvexSmooth W) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Vec n, x ≠ 0 → Zfun W x = c / √(dot x x)

/-- **Theorem 1, restricted to conditioned measures on origin-centred ellipsoids.** -/
theorem theorem1_ellipsoids {n : ℕ} (hn : 2 ≤ n) {W : Vec n → ℝ} (hW : GoodPotential W)
    (hH : HereditarilyConvexEllipsoids W) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Vec n, x ≠ 0 → Zfun W x = c / √(dot x x)

/-- **Corollary 2.** For every `n ≥ 2`, even `p ≥ 4`, `ε ≥ 0` and `S ∈ GL_n(ℝ)`, the pushforward
by `S` of the measure with density proportional to `exp (-(ε/2)|x|² - Σ xᵢ^p)` has density
proportional to `exp (-W ∘ S⁻¹)` and is not hereditarily convex. -/
theorem corollary2 {n p : ℕ} (hn : 2 ≤ n) (hp : Even p) (hp4 : 4 ≤ p) {ε : ℝ} (hε : 0 ≤ ε)
    (S : Vec n ≃ₗ[ℝ] Vec n) :
    (muW (Wp n p ε)).map S = muW (fun y => Wp n p ε (S.symm y)) ∧
      ¬ HereditarilyConvex (fun y => Wp n p ε (S.symm y))

/-- **Corollary 2, smooth positive densities.** -/
theorem corollary2_smooth {n p : ℕ} (hn : 2 ≤ n) (hp : Even p) (hp4 : 4 ≤ p) {ε : ℝ} (hε : 0 ≤ ε)
    (S : Vec n ≃ₗ[ℝ] Vec n) : ¬ HereditarilyConvexSmooth (fun y => Wp n p ε (S.symm y))

/-- **Corollary 2, conditioned measures on ellipsoids.** -/
theorem corollary2_ellipsoids {n p : ℕ} (hn : 2 ≤ n) (hp : Even p) (hp4 : 4 ≤ p) {ε : ℝ}
    (hε : 0 ≤ ε) (S : Vec n ≃ₗ[ℝ] Vec n) :
    ¬ HereditarilyConvexEllipsoids (fun y => Wp n p ε (S.symm y))

/-- **Corollary 2, explicit form, with a smooth, positive, log-concave `dν/dμ`.** -/
theorem corollary2_witness {n p : ℕ} (hn : 2 ≤ n) (hp : Even p) (hp4 : 4 ≤ p) {ε : ℝ}
    (hε : 0 ≤ ε) (S : Vec n ≃ₗ[ℝ] Vec n) :
    ∃ ρ ψ : Vec n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ ∧ (∀ x, 0 < ρ x) ∧
      Violation (fun y => Wp n p ε (S.symm y)) ρ ψ

/-- **Corollary 2, explicit form, with `ν = μ` conditioned on an ellipsoid.** -/
theorem corollary2_witness_ellipsoid {n p : ℕ} (hn : 2 ≤ n) (hp : Even p) (hp4 : 4 ≤ p) {ε : ℝ}
    (hε : 0 ≤ ε) (S : Vec n ≃ₗ[ℝ] Vec n) :
    ∃ (N : Vec n ≃ₗ[ℝ] Vec n) (ψ : Vec n → ℝ),
      Violation (fun y => Wp n p ε (S.symm y))
        ((ellipsoid N).indicator fun _ =>
          ((muW (fun y => Wp n p ε (S.symm y))).real (ellipsoid N))⁻¹) ψ

/-- **Question `q:ce` / Question 15 has a negative answer.** -/
theorem question15_false : ¬ ∀ (n : ℕ) (W : Vec n → ℝ), 2 ≤ n → GoodPotential W →
    HereditarilyConvex W

lemma HereditarilyConvex.ellipsoids {W : Vec n → ℝ} (hW : Continuous W)
    (hi : Integrable fun x => rexp (-W x)) (h : HereditarilyConvex W) :
    HereditarilyConvexEllipsoids W
```

## Definitions they use (verbatim)
```lean
/-- Euclidean scalar product. -/
def dot (a x : Vec n) : ℝ := ∑ i, a i * x i

/-- `i`-th partial derivative. -/
def pd (i : Fin n) (f : Vec n → ℝ) (x : Vec n) : ℝ := fderiv ℝ f x (Pi.single i 1)

/-- `L_μ ψ = Δψ - ⟨∇W, ∇ψ⟩`. -/
def Lop (W ψ : Vec n → ℝ) (x : Vec n) : ℝ := ∑ i, (pd i (pd i ψ) x - pd i W x * pd i ψ x)

/-- `‖Hess ψ‖²_HS + ⟨Hess W ∇ψ, ∇ψ⟩`. -/
def gam (W ψ : Vec n → ℝ) (x : Vec n) : ℝ :=
  (∑ i, ∑ j, (pd i (pd j ψ) x) ^ 2) + ∑ i, ∑ j, pd i (pd j W) x * pd i ψ x * pd j ψ x

/-- `|x|²/2`. -/
def halfSq (x : Vec n) : ℝ := (∑ i, x i ^ 2) / 2

/-- The probability measure with density proportional to `exp (-W)`. -/
def muW (W : Vec n → ℝ) : Measure (Vec n) :=
  volume.withDensity fun x => ENNReal.ofReal (rexp (-W x) / ∫ y, rexp (-W y))

/-- Log-concave nonnegative function. -/
def LogConcaveFn (g : Vec n → ℝ) : Prop :=
  (∀ x, 0 ≤ g x) ∧ ∀ x y : Vec n, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    g x ^ a * g y ^ b ≤ g (a • x + b • y)

/-- The measure `ν` with `dν = ρ dμ`. -/
def nuOf (W ρ : Vec n → ℝ) : Measure (Vec n) :=
  (muW W).withDensity fun x => ENNReal.ofReal (ρ x)

/-- `ρ` is the density, with respect to `μ`, of an even probability measure that is log-concave
with respect to `μ`. -/
structure Admissible (W ρ : Vec n → ℝ) : Prop where
  meas : Measurable ρ
  logConcave : LogConcaveFn ρ
  even : ∀ x, ρ (-x) = ρ x
  prob : IsProbabilityMeasure (nuOf W ρ)

/-- The inequality (eq:x2) for one `ν` and one `ψ`. The left side of (eq:x2) is `+∞` when
`gam W ψ` is not `ν`-integrable (it is nonnegative for convex `W`), so nothing is asked then.
Division by zero is zero, as in the source's convention for a vanishing denominator. -/
def Ineq (W ψ : Vec n → ℝ) (ν : Measure (Vec n)) : Prop :=
  Integrable (gam W ψ) ν →
    (∫ x, Lop W ψ x ∂ν) ^ 2 / (∫ x, Lop W halfSq x ∂ν) ≤ ∫ x, gam W ψ x ∂ν

/-- (eq:x2) for the measure `dν = ρ dμ` and all even smooth `ψ` with `L_μ ψ ∈ L²(ν)`. -/
def HoldsFor (W ρ : Vec n → ℝ) : Prop :=
  ∀ ψ : Vec n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → (∀ x, ψ (-x) = ψ x) →
    MemLp (Lop W ψ) 2 (nuOf W ρ) → Ineq W ψ (nuOf W ρ)

/-- Hereditary convexity of the measure with density proportional to `exp (-W)`. -/
def HereditarilyConvex (W : Vec n → ℝ) : Prop := ∀ ρ, Admissible W ρ → HoldsFor W ρ

/-- The weaker property: only smooth, everywhere positive densities `dν/dμ`. -/
def HereditarilyConvexSmooth (W : Vec n → ℝ) : Prop :=
  ∀ ρ, Admissible W ρ → ContDiff ℝ (⊤ : ℕ∞) ρ → (∀ x, 0 < ρ x) → HoldsFor W ρ

/-- An origin-centred (solid) ellipsoid. -/
def ellipsoid (N : Vec n ≃ₗ[ℝ] Vec n) : Set (Vec n) := {x | ∑ i, (N x i) ^ 2 ≤ 1}

/-- The weaker property: only `ν = μ` conditioned on an origin-centred ellipsoid. -/
def HereditarilyConvexEllipsoids (W : Vec n → ℝ) : Prop :=
  ∀ N : Vec n ≃ₗ[ℝ] Vec n,
    HoldsFor W ((ellipsoid N).indicator fun _ => ((muW W).real (ellipsoid N))⁻¹)

/-- `Z(u) = ∫ exp (-W (t u)) dt`. -/
def Zfun (W : Vec n → ℝ) (u : Vec n) : ℝ := ∫ t : ℝ, rexp (-W (t • u))

/-- Ball's 1-body of `exp (-W)`. -/
def K1 (W : Vec n → ℝ) : Set (Vec n) :=
  {x | 1 ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (rexp (-W (t • x)))}

/-- The standing hypotheses of Theorem 1. -/
structure GoodPotential (W : Vec n → ℝ) : Prop where
  smooth : ContDiff ℝ 2 W
  convex : ConvexOn ℝ Set.univ W
  even : ∀ x, W (-x) = W x
  integrable : Integrable fun x => rexp (-W x)
  growth : ∃ C : ℝ, ∃ k : ℕ, ∀ x i,
    |pd i W x| ≤ C * (1 + ‖x‖) ^ k ∧ ∀ j, |pd i (pd j W) x| ≤ C * (1 + ‖x‖) ^ k

/-- `W(x) = (ε/2)|x|² + Σ xᵢ^p`. -/
def Wp (n p : ℕ) (ε : ℝ) (x : Vec n) : ℝ := ε / 2 * (∑ i, x i ^ 2) + ∑ i, x i ^ p

/-- A violation of (eq:x2) in which every integral is finite and the denominator is positive. -/
structure Violation (W ρ ψ : Vec n → ℝ) : Prop where
  admissible : Admissible W ρ
  smooth : ContDiff ℝ (⊤ : ℕ∞) ψ
  even : ∀ x, ψ (-x) = ψ x
  memLp : MemLp (Lop W ψ) 2 (nuOf W ρ)
  intLop : Integrable (Lop W ψ) (nuOf W ρ)
  intGam : Integrable (gam W ψ) (nuOf W ρ)
  intDen : Integrable (Lop W halfSq) (nuOf W ρ)
  denPos : 0 < ∫ x, Lop W halfSq x ∂(nuOf W ρ)
  violates : (∫ x, gam W ψ x ∂(nuOf W ρ))
    < (∫ x, Lop W ψ x ∂(nuOf W ρ)) ^ 2 / (∫ x, Lop W halfSq x ∂(nuOf W ρ))
```
