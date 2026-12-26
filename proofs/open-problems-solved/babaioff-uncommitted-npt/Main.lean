import Mathlib

/-!
# Formalization of BKL (EC 2012) Example 5.3 Results

Babaioff, Kleinberg, and Paes Leme, *"Optimal Mechanisms for Selling Information"*,
EC 2012, Example 5.3 (Open Problem 5.1):
- State, type, and action spaces: `Ω = Θ = A = {0, 1}`
- Joint prior: `μ(0,0) = 3/10`, `μ(0,1) = 2/10`, `μ(1,0) = 2/10`, `μ(1,1) = 3/10`
- Utilities: `u(θ, ω, 0) = ω`, `u(θ, ω, 1) = 1 - 9ω`
- Outside option at posterior `q = P(ω = 1)`: `v(q) = max(q, 1 - 9q)`

Contents:
1. Exact rational (`ℚ`) verification of the height-6 (`k = 2`) peeling protocol witness
   achieving `R = 47/100 = 0.47 > 7/15` (and comparison with BKL Fig. 2 baseline `7/15`).
   Every NPT, IC, and uncommitted-buyer IR constraint is checked over `ℚ` with a
   nonvacuous witness.
2. Analytical convex dual certificate
   `L_peel(a, b, ỹ) = sup_{ρ ∈ [0, ρ*]} (A(ρ)·a + (1/5)·b - s(ρ)·ỹ)`
   with proofs of:
   - existence and uniqueness of `ρ* ∈ (3/20, 1/6)` with `ỹ(ρ*) = 1/5`,
   - defining transcendental equation `exp((9/5)·x - 17/9) = x` for `x = 1 + 2ρ*/3 > 1`,
   - derivative identities `s(ρ)·ỹ'(ρ) = 9/5` and `A'(ρ) = s'(ρ)·ỹ(ρ) < 0` for `ρ > 0`,
   - convexity and positive homogeneity of degree 1 of `L_peel` (closure under all signal splits),
   - base case `L_peel(a, b, 0) = (3/10)·a + (1/5)·b = w₀(a, b)`,
   - tangent identity `ℓ_r(1, r, ỹ(r)) = (3 - 16r)/10 = v₀(1, r)` and payment-step closure,
   - root evaluation `7/10 - L_peel(1, 1, 1/5) = R* = 1/5 + (9/5)·ρ* ∈ (47/100, 1/2)`.
3. `#print axioms` on every main theorem (standard axioms only: `propext`,
   `Classical.choice`, `Quot.sound`).
-/

namespace BKL53

/-! ## Part 1: Exact Rational Verification over `ℚ` -/

/-- Joint prior entry `μ(0, 0) = 3/10`. -/
def mu00 : ℚ := 3 / 10
/-- Joint prior entry `μ(0, 1) = 2/10`. -/
def mu01 : ℚ := 2 / 10
/-- Joint prior entry `μ(1, 0) = 2/10`. -/
def mu10 : ℚ := 2 / 10
/-- Joint prior entry `μ(1, 1) = 3/10`. -/
def mu11 : ℚ := 3 / 10

/-- Remaining unrevealed probability mass for type `θ = 0` at peeling parameter `ρ`. -/
def w0 (ρ : ℚ) : ℚ := mu00 + mu01 * ρ

/-- Remaining unrevealed probability mass for type `θ = 1` at peeling parameter `ρ`. -/
def w1 (ρ : ℚ) : ℚ := mu10 + mu11 * ρ

/-- Posterior `P(ω = 1 | θ = 0, unrevealed at ρ)`. -/
def q0 (ρ : ℚ) : ℚ := (mu01 * ρ) / w0 ρ

/-- Posterior `P(ω = 1 | θ = 1, unrevealed at ρ)`. -/
def q1 (ρ : ℚ) : ℚ := (mu11 * ρ) / w1 ρ

/-- Outside option utility `v(q) = max(q, 1 - 9q)`. -/
def outsideOption (q : ℚ) : ℚ := max q (1 - 9 * q)

/-- Full-information optimal utility: `u(θ, 0, 1) = 1` and `u(θ, 1, 0) = 1`. -/
def fullInfoUtility : ℚ := 1

/-- Specification of a 2-step (height-6) pure `ω = 1` peeling protocol on Example 5.3. -/
structure PeelingProtocol2 where
  ρ1 : ℚ
  ρ2 : ℚ
  dt1 : ℚ
  dt2 : ℚ
  tL : ℚ

namespace PeelingProtocol2

/-- Type `θ = 1` continuation utility after paying `dt1` at stage 1 (`ρ1 → 0`). -/
def u1After1 (p : PeelingProtocol2) : ℚ :=
  ((w1 p.ρ1 - w1 0) * fullInfoUtility + w1 0 * fullInfoUtility) / w1 p.ρ1 - p.dt1

/-- Type `θ = 0` continuation utility after paying `dt1` at stage 1 (`ρ1 → 0`). -/
def u0After1 (p : PeelingProtocol2) : ℚ :=
  ((w0 p.ρ1 - w0 0) * fullInfoUtility + w0 0 * fullInfoUtility) / w0 p.ρ1 - p.dt1

/-- Type `θ = 0` optimal-stopping utility entering stage 1. -/
def u0Cont1 (p : PeelingProtocol2) : ℚ :=
  max (outsideOption (q0 p.ρ1)) p.u0After1

/-- Type `θ = 1` continuation utility after paying `dt2` at stage 2 (`ρ2 → ρ1`). -/
def u1After2 (p : PeelingProtocol2) : ℚ :=
  ((w1 p.ρ2 - w1 p.ρ1) * fullInfoUtility + w1 p.ρ1 * p.u1After1) / w1 p.ρ2 - p.dt2

/-- Type `θ = 0` continuation utility after paying `dt2` at stage 2 (`ρ2 → ρ1`). -/
def u0After2 (p : PeelingProtocol2) : ℚ :=
  ((w0 p.ρ2 - w0 p.ρ1) * fullInfoUtility + w0 p.ρ1 * p.u0Cont1) / w0 p.ρ2 - p.dt2

/-- Type `θ = 0` optimal-stopping utility entering stage 2. -/
def u0Cont2 (p : PeelingProtocol2) : ℚ :=
  max (outsideOption (q0 p.ρ2)) p.u0After2

/-- Type `θ = 1` expected utility on the Right branch at the root. -/
def u1R (p : PeelingProtocol2) : ℚ :=
  2 * (mu11 * (1 - p.ρ2) * fullInfoUtility + w1 p.ρ2 * p.u1After2)

/-- Type `θ = 0` expected utility on the Right branch at the root. -/
def u0R (p : PeelingProtocol2) : ℚ :=
  2 * (mu01 * (1 - p.ρ2) * fullInfoUtility + w0 p.ρ2 * p.u0Cont2)

/-- Type `θ = 0` expected utility on the Left branch at the root. -/
def u0L (p : PeelingProtocol2) : ℚ := fullInfoUtility - p.tL

/-- Type `θ = 1` expected utility on the Left branch at the root. -/
def u1L (p : PeelingProtocol2) : ℚ := fullInfoUtility - p.tL

/-- Expected seller revenue of the 2-step peeling protocol. -/
def revenue (p : PeelingProtocol2) : ℚ :=
  (1 / 2) * p.tL + w1 p.ρ1 * p.dt1 + w1 p.ρ2 * p.dt2

/-- Complete validity predicate: strict probability ordering, all NPT constraints,
    all uncommitted-buyer IR constraints (stages 1, 2, and root), and root IC for both types. -/
structure Valid (p : PeelingProtocol2) : Prop where
  ρ1_pos : 0 < p.ρ1
  ρ1_lt_ρ2 : p.ρ1 < p.ρ2
  ρ2_le_one : p.ρ2 ≤ 1
  npt_tL : 0 ≤ p.tL
  npt_dt1 : 0 ≤ p.dt1
  npt_dt2 : 0 ≤ p.dt2
  ir1_stage1 : outsideOption (q1 p.ρ1) ≤ p.u1After1
  ir1_stage2 : outsideOption (q1 p.ρ2) ≤ p.u1After2
  ir0_root : outsideOption (2 / 5) ≤ p.u0L
  ir1_root : outsideOption (3 / 5) ≤ p.u1R
  ic0_root : p.u0R ≤ p.u0L
  ic1_root : p.u1L ≤ p.u1R

end PeelingProtocol2

/-- The exact height-6 (`k = 2`) peeling protocol witness from `PROOF.md`. -/
def witness47 : PeelingProtocol2 :=
  { ρ1 := 3 / 40
    ρ2 := 3 / 20
    dt1 := 3 / 7
    dt2 := 293 / 686
    tL := 27 / 50 }

/-- Validity of the height-6 witness: every NPT, IC, and uncommitted-buyer IR constraint holds over `ℚ`. -/
theorem witness47_valid : witness47.Valid where
  ρ1_pos := by norm_num [witness47]
  ρ1_lt_ρ2 := by norm_num [witness47]
  ρ2_le_one := by norm_num [witness47]
  npt_tL := by norm_num [witness47]
  npt_dt1 := by norm_num [witness47]
  npt_dt2 := by norm_num [witness47]
  ir1_stage1 := by
    norm_num [witness47, PeelingProtocol2.u1After1, outsideOption, q1, w1, mu10, mu11, fullInfoUtility]
  ir1_stage2 := by
    norm_num [witness47, PeelingProtocol2.u1After2, PeelingProtocol2.u1After1,
      outsideOption, q1, w1, mu10, mu11, fullInfoUtility]
  ir0_root := by
    norm_num [witness47, PeelingProtocol2.u0L, outsideOption, fullInfoUtility]
  ir1_root := by
    norm_num [witness47, PeelingProtocol2.u1R, PeelingProtocol2.u1After2, PeelingProtocol2.u1After1,
      outsideOption, w1, mu10, mu11, fullInfoUtility]
  ic0_root := by
    norm_num [witness47, PeelingProtocol2.u0R, PeelingProtocol2.u0L,
      PeelingProtocol2.u0Cont2, PeelingProtocol2.u0After2,
      PeelingProtocol2.u0Cont1, PeelingProtocol2.u0After1,
      outsideOption, q0, w0, mu00, mu01, fullInfoUtility]
  ic1_root := by
    norm_num [witness47, PeelingProtocol2.u1R, PeelingProtocol2.u1L,
      PeelingProtocol2.u1After2, PeelingProtocol2.u1After1,
      w1, mu10, mu11, fullInfoUtility]

/-- Exact expected revenue of the height-6 witness is `47/100`. -/
theorem witness47_revenue : witness47.revenue = 47 / 100 := by
  norm_num [witness47, PeelingProtocol2.revenue, w1, mu10, mu11]

/-- The height-6 witness strictly beats the BKL Fig. 2 revenue `7/15`. -/
theorem witness47_gt_bkl : witness47.revenue > 7 / 15 := by
  rw [witness47_revenue]
  norm_num

/-- Nonvacuous existence theorem for the height-6 witness achieving `47/100 > 7/15`. -/
theorem exists_height6_witness_47_100 :
    ∃ p : PeelingProtocol2, p.Valid ∧ p.revenue = 47 / 100 ∧ p.revenue > 7 / 15 :=
  ⟨witness47, witness47_valid, witness47_revenue, witness47_gt_bkl⟩

/-- Exact verification of the BKL (2012) Fig. 2 height-4 (`k = 1`) baseline protocol achieving `7/15`. -/
structure PeelingProtocol1 where
  ρ1 : ℚ
  dt1 : ℚ
  tL : ℚ

namespace PeelingProtocol1

def u1After1 (p : PeelingProtocol1) : ℚ :=
  ((w1 p.ρ1 - w1 0) * fullInfoUtility + w1 0 * fullInfoUtility) / w1 p.ρ1 - p.dt1

def u0After1 (p : PeelingProtocol1) : ℚ :=
  ((w0 p.ρ1 - w0 0) * fullInfoUtility + w0 0 * fullInfoUtility) / w0 p.ρ1 - p.dt1

def u0Cont1 (p : PeelingProtocol1) : ℚ :=
  max (outsideOption (q0 p.ρ1)) p.u0After1

def u1R (p : PeelingProtocol1) : ℚ :=
  2 * (mu11 * (1 - p.ρ1) * fullInfoUtility + w1 p.ρ1 * p.u1After1)

def u0R (p : PeelingProtocol1) : ℚ :=
  2 * (mu01 * (1 - p.ρ1) * fullInfoUtility + w0 p.ρ1 * p.u0Cont1)

def u0L (p : PeelingProtocol1) : ℚ := fullInfoUtility - p.tL
def u1L (p : PeelingProtocol1) : ℚ := fullInfoUtility - p.tL

def revenue (p : PeelingProtocol1) : ℚ :=
  (1 / 2) * p.tL + w1 p.ρ1 * p.dt1

structure Valid (p : PeelingProtocol1) : Prop where
  ρ1_pos : 0 < p.ρ1
  ρ1_le_one : p.ρ1 ≤ 1
  npt_tL : 0 ≤ p.tL
  npt_dt1 : 0 ≤ p.dt1
  ir1_stage1 : outsideOption (q1 p.ρ1) ≤ p.u1After1
  ir0_root : outsideOption (2 / 5) ≤ p.u0L
  ir1_root : outsideOption (3 / 5) ≤ p.u1R
  ic0_root : p.u0R ≤ p.u0L
  ic1_root : p.u1L ≤ p.u1R

end PeelingProtocol1

def bklFig2 : PeelingProtocol1 :=
  { ρ1 := 1 / 6, dt1 := 4 / 5, tL := 8 / 15 }

theorem bklFig2_valid : bklFig2.Valid where
  ρ1_pos := by norm_num [bklFig2]
  ρ1_le_one := by norm_num [bklFig2]
  npt_tL := by norm_num [bklFig2]
  npt_dt1 := by norm_num [bklFig2]
  ir1_stage1 := by
    norm_num [bklFig2, PeelingProtocol1.u1After1, outsideOption, q1, w1, mu10, mu11, fullInfoUtility]
  ir0_root := by
    norm_num [bklFig2, PeelingProtocol1.u0L, outsideOption, fullInfoUtility]
  ir1_root := by
    norm_num [bklFig2, PeelingProtocol1.u1R, PeelingProtocol1.u1After1,
      outsideOption, w1, mu10, mu11, fullInfoUtility]
  ic0_root := by
    norm_num [bklFig2, PeelingProtocol1.u0R, PeelingProtocol1.u0L,
      PeelingProtocol1.u0Cont1, PeelingProtocol1.u0After1,
      outsideOption, q0, w0, mu00, mu01, fullInfoUtility]
  ic1_root := by
    norm_num [bklFig2, PeelingProtocol1.u1R, PeelingProtocol1.u1L,
      PeelingProtocol1.u1After1, w1, mu10, mu11, fullInfoUtility]

theorem bklFig2_revenue : bklFig2.revenue = 7 / 15 := by
  norm_num [bklFig2, PeelingProtocol1.revenue, w1, mu10, mu11]

/-! ## Part 2: Analytical Convex Dual Certificate `L_peel` -/

/-- Slope function `s(ρ) = (3 + 2ρ) / (2 + 3ρ)`. -/
noncomputable def s (ρ : ℝ) : ℝ := (3 + 2 * ρ) / (2 + 3 * ρ)

/-- Cumulative unconditional type-1 payment `ỹ(ρ) = (27/10)·ρ - (9/4)·ln(1 + 2ρ/3)`. -/
noncomputable def yTilde (ρ : ℝ) : ℝ :=
  (27 / 10) * ρ - (9 / 4) * Real.log (1 + 2 * ρ / 3)

/-- Coefficient `A(ρ) = 3/10 - (9/5)·ρ + s(ρ)·ỹ(ρ)`. -/
noncomputable def A (ρ : ℝ) : ℝ :=
  3 / 10 - (9 / 5) * ρ + s ρ * yTilde ρ

/-- Linear supporting functional `ℓ_ρ(a, b, y) = A(ρ)·a + (1/5)·b - s(ρ)·y`. -/
noncomputable def ell (ρ a b y : ℝ) : ℝ :=
  A ρ * a + (1 / 5) * b - s ρ * y

/-- Analytical convex dual certificate `L_peel(a, b, y) = sup_{ρ ∈ [0, ρ*]} ℓ_ρ(a, b, y)`. -/
noncomputable def Lpeel (ρ_star a b y : ℝ) : ℝ :=
  sSup ((fun ρ => ell ρ a b y) '' Set.Icc 0 ρ_star)

/-! ### Basic values and positivity -/

lemma s_pos {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 < s ρ := by
  unfold s
  positivity

lemma s_zero : s 0 = 3 / 2 := by
  norm_num [s]

lemma yTilde_zero : yTilde 0 = 0 := by
  simp [yTilde]

lemma A_zero : A 0 = 3 / 10 := by
  simp [A, yTilde_zero]

/-! ### Derivatives and ODE identities -/

/-- `s'(ρ) = -5 / (2 + 3ρ)²` whenever `2 + 3ρ ≠ 0`. -/
theorem hasDerivAt_s {ρ : ℝ} (h : 2 + 3 * ρ ≠ 0) :
    HasDerivAt s (-5 / (2 + 3 * ρ) ^ 2) ρ := by
  have hnum : HasDerivAt (fun t : ℝ => 3 + 2 * t) 2 ρ := by
    have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 ρ := by
      simpa using (hasDerivAt_id ρ).const_mul (2 : ℝ)
    exact h1.const_add (3 : ℝ)
  have hden : HasDerivAt (fun t : ℝ => 2 + 3 * t) 3 ρ := by
    have h1 : HasDerivAt (fun t : ℝ => 3 * t) 3 ρ := by
      simpa using (hasDerivAt_id ρ).const_mul (3 : ℝ)
    exact h1.const_add (2 : ℝ)
  have hd : HasDerivAt (fun t : ℝ => (3 + 2 * t) / (2 + 3 * t))
      ((2 * (2 + 3 * ρ) - (3 + 2 * ρ) * 3) / (2 + 3 * ρ) ^ 2) ρ :=
    hnum.div hden h
  refine hd.congr_deriv ?_
  field_simp [h]
  ring

lemma deriv_s_eq {ρ : ℝ} (h : 2 + 3 * ρ ≠ 0) :
    deriv s ρ = -5 / (2 + 3 * ρ) ^ 2 :=
  (hasDerivAt_s h).deriv

lemma deriv_s_neg {ρ : ℝ} (h : 2 + 3 * ρ ≠ 0) : deriv s ρ < 0 := by
  rw [deriv_s_eq h]
  have hpos : 0 < (2 + 3 * ρ) ^ 2 := sq_pos_of_ne_zero h
  exact div_neg_of_neg_of_pos (by norm_num) hpos

lemma strictAntiOn_s : StrictAntiOn s (Set.Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0)
  · intro ρ hρ
    exact (hasDerivAt_s (by linarith [Set.mem_Ici.mp hρ])).continuousAt.continuousWithinAt
  · intro ρ hρ
    have hρ' : 0 ≤ ρ := le_of_lt (by simpa [interior_Ici] using hρ)
    exact deriv_s_neg (by linarith)

/-- `ỹ'(ρ) = (9/5) · (2 + 3ρ)/(3 + 2ρ)` whenever `3 + 2ρ ≠ 0`. -/
theorem hasDerivAt_yTilde {ρ : ℝ} (h : 3 + 2 * ρ ≠ 0) :
    HasDerivAt yTilde ((9 / 5) * ((2 + 3 * ρ) / (3 + 2 * ρ))) ρ := by
  have harg : 1 + 2 * ρ / 3 ≠ 0 := by
    intro h0
    apply h
    linarith
  have hlin : HasDerivAt (fun t : ℝ => (27 / 10) * t) (27 / 10) ρ := by
    simpa using (hasDerivAt_id ρ).const_mul (27 / 10 : ℝ)
  have hinner : HasDerivAt (fun t : ℝ => 1 + 2 * t / 3) (2 / 3) ρ := by
    have h1 : HasDerivAt (fun t : ℝ => (2 / 3 : ℝ) * t) (2 / 3) ρ := by
      simpa using (hasDerivAt_id ρ).const_mul (2 / 3 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => (1 : ℝ) + (2 / 3) * t) (2 / 3) ρ :=
      h1.const_add (1 : ℝ)
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    ring
  have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + 2 * t / 3)) ((2 / 3) / (1 + 2 * ρ / 3)) ρ :=
    hinner.log harg
  have hlog' : HasDerivAt (fun t : ℝ => (9 / 4 : ℝ) * Real.log (1 + 2 * t / 3))
      ((9 / 4) * ((2 / 3) / (1 + 2 * ρ / 3))) ρ :=
    hlog.const_mul (9 / 4 : ℝ)
  have hd : HasDerivAt yTilde (27 / 10 - (9 / 4) * ((2 / 3) / (1 + 2 * ρ / 3))) ρ :=
    hlin.sub hlog'
  refine hd.congr_deriv ?_
  field_simp [h, harg]
  ring

lemma deriv_yTilde_eq {ρ : ℝ} (h : 3 + 2 * ρ ≠ 0) :
    deriv yTilde ρ = (9 / 5) * ((2 + 3 * ρ) / (3 + 2 * ρ)) :=
  (hasDerivAt_yTilde h).deriv

/-- Key ODE identity: `s(ρ) · ỹ'(ρ) = 9/5`. -/
theorem s_mul_deriv_yTilde {ρ : ℝ} (h1 : 2 + 3 * ρ ≠ 0) (h2 : 3 + 2 * ρ ≠ 0) :
    s ρ * deriv yTilde ρ = 9 / 5 := by
  rw [deriv_yTilde_eq h2]
  unfold s
  field_simp [h1, h2]

lemma deriv_yTilde_pos {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 < deriv yTilde ρ := by
  rw [deriv_yTilde_eq (by linarith)]
  positivity

lemma strictMonoOn_yTilde : StrictMonoOn yTilde (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · intro ρ hρ
    exact (hasDerivAt_yTilde (by linarith [Set.mem_Ici.mp hρ])).continuousAt.continuousWithinAt
  · intro ρ hρ
    have hρ' : 0 ≤ ρ := le_of_lt (by simpa [interior_Ici] using hρ)
    exact deriv_yTilde_pos hρ'

lemma yTilde_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < yTilde ρ := by
  rw [← yTilde_zero]
  exact strictMonoOn_yTilde (Set.mem_Ici.mpr le_rfl) (le_of_lt hρ) hρ

/-- Key ODE identity: `A'(ρ) = s'(ρ) · ỹ(ρ)`. -/
theorem hasDerivAt_A {ρ : ℝ} (h1 : 2 + 3 * ρ ≠ 0) (h2 : 3 + 2 * ρ ≠ 0) :
    HasDerivAt A (deriv s ρ * yTilde ρ) ρ := by
  have hs := hasDerivAt_s h1
  have hy := hasDerivAt_yTilde h2
  have hbase : HasDerivAt (fun t : ℝ => (3 / 10 : ℝ) - (9 / 5) * t) (-(9 / 5)) ρ := by
    have hm : HasDerivAt (fun t : ℝ => (9 / 5 : ℝ) * t) (9 / 5) ρ := by
      simpa using (hasDerivAt_id ρ).const_mul (9 / 5 : ℝ)
    exact hm.const_sub (3 / 10 : ℝ)
  have hprod : HasDerivAt (fun t : ℝ => s t * yTilde t)
      ((-5 / (2 + 3 * ρ) ^ 2) * yTilde ρ + s ρ * ((9 / 5) * ((2 + 3 * ρ) / (3 + 2 * ρ)))) ρ :=
    hs.mul hy
  have hd : HasDerivAt A
      (-(9 / 5) + ((-5 / (2 + 3 * ρ) ^ 2) * yTilde ρ +
        s ρ * ((9 / 5) * ((2 + 3 * ρ) / (3 + 2 * ρ))))) ρ :=
    hbase.add hprod
  refine hd.congr_deriv ?_
  rw [hs.deriv]
  unfold s
  field_simp [h1, h2]
  ring

lemma deriv_A_eq {ρ : ℝ} (h1 : 2 + 3 * ρ ≠ 0) (h2 : 3 + 2 * ρ ≠ 0) :
    deriv A ρ = deriv s ρ * yTilde ρ :=
  (hasDerivAt_A h1 h2).deriv

/-- `A'(ρ) < 0` for all `ρ > 0`. -/
theorem deriv_A_neg {ρ : ℝ} (hρ : 0 < ρ) : deriv A ρ < 0 := by
  have h1 : 2 + 3 * ρ ≠ 0 := by linarith
  have h2 : 3 + 2 * ρ ≠ 0 := by linarith
  rw [deriv_A_eq h1 h2]
  exact mul_neg_of_neg_of_pos (deriv_s_neg h1) (yTilde_pos hρ)

/-- `A` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_A : StrictAntiOn A (Set.Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0)
  · intro ρ hρ
    have hρ' : 0 ≤ ρ := Set.mem_Ici.mp hρ
    exact (hasDerivAt_A (by linarith) (by linarith)).continuousAt.continuousWithinAt
  · intro ρ hρ
    have hρ' : 0 < ρ := by simpa [interior_Ici] using hρ
    exact deriv_A_neg hρ'

lemma A_le_A_zero {ρ : ℝ} (hρ : 0 ≤ ρ) : A ρ ≤ 3 / 10 := by
  rw [← A_zero]
  exact strictAntiOn_A.antitoneOn (Set.mem_Ici.mpr le_rfl) hρ hρ

/-! ### Existence, uniqueness, and defining equation of `ρ*` -/

/-- Exact equivalence between `ỹ(ρ) = 1/5` and the transcendental equation
    `exp((9/5)·x - 17/9) = x` where `x = 1 + 2ρ/3`. -/
theorem yTilde_eq_fifth_iff_exp {ρ : ℝ} (hx : 0 < 1 + 2 * ρ / 3) :
    yTilde ρ = 1 / 5 ↔
      Real.exp ((9 / 5) * (1 + 2 * ρ / 3) - 17 / 9) = 1 + 2 * ρ / 3 := by
  set x : ℝ := 1 + 2 * ρ / 3 with hx_def
  have hρ_eq : ρ = (3 / 2) * (x - 1) := by linarith
  constructor
  · intro hy
    have hlog : Real.log x = (9 / 5) * x - 17 / 9 := by
      unfold yTilde at hy
      rw [← hx_def, hρ_eq] at hy
      linarith
    rw [← hlog, Real.exp_log hx]
  · intro hexp
    have hlog : Real.log x = (9 / 5) * x - 17 / 9 := by
      have := congrArg Real.log hexp
      rw [Real.log_exp] at this
      exact this.symm
    unfold yTilde
    rw [← hx_def, hρ_eq, hlog]
    ring

/-- Upper bound `ỹ(1/6) > 1/5` (from `ln(10/9) < 1/9`). -/
lemma yTilde_one_sixth_gt : (1 / 5 : ℝ) < yTilde (1 / 6) := by
  unfold yTilde
  have hlog : Real.log (1 + 2 * (1 / 6 : ℝ) / 3) < 1 + 2 * (1 / 6 : ℝ) / 3 - 1 :=
    Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
  linarith

/-- Lower bound `ln(x) ≥ (x - 1) - (x - 1)²/2` for `x ≥ 1`. -/
lemma log_ge_quad {x : ℝ} (hx : 1 ≤ x) :
    (x - 1) - (x - 1) ^ 2 / 2 ≤ Real.log x := by
  let f : ℝ → ℝ := fun t => Real.log t - (t - 1) + (t - 1) ^ 2 / 2
  have hf_deriv : ∀ t : ℝ, 0 < t → HasDerivAt f (t⁻¹ - 1 + (t - 1)) t := by
    intro t htpos
    have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log (ne_of_gt htpos)
    have h2 : HasDerivAt (fun u : ℝ => u - 1) 1 t := (hasDerivAt_id t).sub_const 1
    have h3 : HasDerivAt (fun u : ℝ => (u - 1) ^ 2 / 2) (t - 1) t := by
      have hsq : HasDerivAt (fun u : ℝ => (u - 1) ^ 2) (2 * (t - 1) ^ 1 * 1) t :=
        h2.pow 2
      exact (hsq.div_const 2).congr_deriv (by ring)
    exact (h1.sub h2).add h3
  have hmono : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · intro t ht
      exact (hf_deriv t (lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp ht))).continuousAt.continuousWithinAt
    · intro t ht
      exact (hf_deriv t (lt_of_lt_of_le zero_lt_one
        (Set.mem_Ici.mp (interior_subset ht)))).differentiableAt.differentiableWithinAt
    · intro t ht
      have htpos : 0 < t := lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp (interior_subset ht))
      rw [(hf_deriv t htpos).deriv]
      have hsq : 0 ≤ (t - 1) ^ 2 := sq_nonneg (t - 1)
      have heq : t⁻¹ - 1 + (t - 1) = (t - 1) ^ 2 / t := by
        field_simp [ne_of_gt htpos]
        ring
      rw [heq]
      exact div_nonneg hsq (le_of_lt htpos)
  have hle : f 1 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  have hf1 : f 1 = 0 := by simp [f]
  have hfx : 0 ≤ f x := by linarith
  dsimp [f] at hfx
  linarith

/-- Lower bound `ỹ(3/20) < 1/5`, proving `ρ* > 3/20` and `R* > 47/100`. -/
lemma yTilde_three_twentieths_lt : yTilde (3 / 20) < 1 / 5 := by
  unfold yTilde
  have hlog : ((1 + 2 * (3 / 20 : ℝ) / 3) - 1) - ((1 + 2 * (3 / 20 : ℝ) / 3) - 1) ^ 2 / 2 ≤
      Real.log (1 + 2 * (3 / 20 : ℝ) / 3) :=
    log_ge_quad (by norm_num)
  linarith

/-- Existence and uniqueness of `ρ* ∈ (3/20, 1/6)` satisfying `ỹ(ρ*) = 1/5`. -/
theorem exists_unique_rhoStar :
    ∃! ρ : ℝ, ρ ∈ Set.Ioo (3 / 20 : ℝ) (1 / 6) ∧ yTilde ρ = 1 / 5 := by
  have hcont : ContinuousOn yTilde (Set.Icc (3 / 20 : ℝ) (1 / 6)) := by
    intro ρ hρ
    exact (hasDerivAt_yTilde (by linarith [hρ.1])).continuousAt.continuousWithinAt
  have hmem : (1 / 5 : ℝ) ∈ Set.Icc (yTilde (3 / 20)) (yTilde (1 / 6)) :=
    ⟨le_of_lt yTilde_three_twentieths_lt, le_of_lt yTilde_one_sixth_gt⟩
  obtain ⟨ρ, hρ_mem, hρ_eq⟩ := intermediate_value_Icc (by norm_num) hcont hmem
  have hρ_gt : 3 / 20 < ρ := by
    rcases eq_or_lt_of_le hρ_mem.1 with h | h
    · exfalso; rw [← h] at hρ_eq; linarith [yTilde_three_twentieths_lt]
    · exact h
  have hρ_lt : ρ < 1 / 6 := by
    rcases eq_or_lt_of_le hρ_mem.2 with h | h
    · exfalso; rw [h] at hρ_eq; linarith [yTilde_one_sixth_gt]
    · exact h
  refine ⟨ρ, ⟨⟨hρ_gt, hρ_lt⟩, hρ_eq⟩, ?_⟩
  intro ρ' ⟨hρ'_mem, hρ'_eq⟩
  exact strictMonoOn_yTilde.injOn
    (show 0 ≤ ρ' by linarith [hρ'_mem.1])
    (show 0 ≤ ρ by linarith [hρ_gt])
    (by rw [hρ'_eq, hρ_eq])

/-- The canonical continuous peeling limit parameter `ρ*`. -/
noncomputable def rhoStar : ℝ := Classical.choose exists_unique_rhoStar.exists

theorem rhoStar_mem : rhoStar ∈ Set.Ioo (3 / 20 : ℝ) (1 / 6) :=
  (Classical.choose_spec exists_unique_rhoStar.exists).1

theorem rhoStar_pos : 0 < rhoStar := by linarith [rhoStar_mem.1]

theorem yTilde_rhoStar : yTilde rhoStar = 1 / 5 :=
  (Classical.choose_spec exists_unique_rhoStar.exists).2

/-- Defining equation for `x* = 1 + 2·ρ*/3 > 1`: `exp((9/5)·x* - 17/9) = x*`. -/
theorem rhoStar_exp_eq :
    Real.exp ((9 / 5) * (1 + 2 * rhoStar / 3) - 17 / 9) = 1 + 2 * rhoStar / 3 :=
  (yTilde_eq_fifth_iff_exp (by linarith [rhoStar_pos])).mp yTilde_rhoStar

/-- Continuous peeling limit revenue `R* = 1/5 + (9/5)·ρ*`. -/
noncomputable def RStar : ℝ := 1 / 5 + (9 / 5) * rhoStar

theorem RStar_bounds : (47 / 100 : ℝ) < RStar ∧ RStar < 1 / 2 := by
  unfold RStar
  constructor <;> linarith [rhoStar_mem.1, rhoStar_mem.2]

/-! ### Structural properties of `L_peel` -/

lemma continuousOn_ell (ρ_star a b y : ℝ) (_hρs : 0 ≤ ρ_star) :
    ContinuousOn (fun ρ => ell ρ a b y) (Set.Icc 0 ρ_star) := by
  intro ρ hρ
  have h1 : 2 + 3 * ρ ≠ 0 := by linarith [hρ.1]
  have h2 : 3 + 2 * ρ ≠ 0 := by linarith [hρ.1]
  have hA : ContinuousAt A ρ := (hasDerivAt_A h1 h2).continuousAt
  have hs : ContinuousAt s ρ := (hasDerivAt_s h1).continuousAt
  exact ((hA.mul_const a).add continuousAt_const |>.sub (hs.mul_const y)).continuousWithinAt

lemma bddAbove_ell_image {ρ_star : ℝ} (hρs : 0 ≤ ρ_star) (a b y : ℝ) :
    BddAbove ((fun ρ => ell ρ a b y) '' Set.Icc 0 ρ_star) :=
  (isCompact_Icc.image_of_continuousOn (continuousOn_ell ρ_star a b y hρs)).bddAbove

lemma ell_le_Lpeel {ρ_star ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 ρ_star) (a b y : ℝ) :
    ell ρ a b y ≤ Lpeel ρ_star a b y :=
  le_csSup (bddAbove_ell_image (le_trans hρ.1 hρ.2) a b y) ⟨ρ, hρ, rfl⟩

lemma Lpeel_le_of_forall {ρ_star a b y c : ℝ} (hρs : 0 ≤ ρ_star)
    (h : ∀ ρ ∈ Set.Icc 0 ρ_star, ell ρ a b y ≤ c) :
    Lpeel ρ_star a b y ≤ c := by
  apply csSup_le
  · exact ⟨ell 0 a b y, 0, ⟨le_rfl, hρs⟩, rfl⟩
  · rintro _ ⟨ρ, hρ, rfl⟩
    exact h ρ hρ

/-- Positive homogeneity of degree 1: `L_peel(c·a, c·b, c·y) = c · L_peel(a, b, y)` for `c ≥ 0`. -/
theorem Lpeel_pos_hom {ρ_star c : ℝ} (hρs : 0 ≤ ρ_star) (hc : 0 ≤ c) (a b y : ℝ) :
    Lpeel ρ_star (c * a) (c * b) (c * y) = c * Lpeel ρ_star a b y := by
  apply le_antisymm
  · apply Lpeel_le_of_forall hρs
    intro ρ hρ
    have hlin : ell ρ (c * a) (c * b) (c * y) = c * ell ρ a b y := by
      unfold ell; ring
    rw [hlin]
    exact mul_le_mul_of_nonneg_left (ell_le_Lpeel hρ a b y) hc
  · rcases eq_or_lt_of_le hc with rfl | hcpos
    · have h0 : ell 0 0 0 0 = 0 := by simp [ell]
      simpa [h0] using ell_le_Lpeel ⟨le_rfl, hρs⟩ 0 0 0
    · rw [← le_div_iff₀' hcpos]
      apply Lpeel_le_of_forall hρs
      intro ρ hρ
      rw [le_div_iff₀' hcpos]
      have hlin : c * ell ρ a b y = ell ρ (c * a) (c * b) (c * y) := by
        unfold ell; ring
      rw [hlin]
      exact ell_le_Lpeel hρ (c * a) (c * b) (c * y)

/-- Subadditivity of `L_peel` (closure under all signal splits). -/
theorem Lpeel_subadd {ρ_star : ℝ} (hρs : 0 ≤ ρ_star) (a₁ b₁ y₁ a₂ b₂ y₂ : ℝ) :
    Lpeel ρ_star (a₁ + a₂) (b₁ + b₂) (y₁ + y₂) ≤
      Lpeel ρ_star a₁ b₁ y₁ + Lpeel ρ_star a₂ b₂ y₂ := by
  apply Lpeel_le_of_forall hρs
  intro ρ hρ
  have hlin : ell ρ (a₁ + a₂) (b₁ + b₂) (y₁ + y₂) =
      ell ρ a₁ b₁ y₁ + ell ρ a₂ b₂ y₂ := by
    unfold ell; ring
  rw [hlin]
  exact add_le_add (ell_le_Lpeel hρ a₁ b₁ y₁) (ell_le_Lpeel hρ a₂ b₂ y₂)

/-- Convexity of `L_peel`. -/
theorem Lpeel_convex_comb {ρ_star α : ℝ} (hρs : 0 ≤ ρ_star)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (a₁ b₁ y₁ a₂ b₂ y₂ : ℝ) :
    Lpeel ρ_star (α * a₁ + (1 - α) * a₂) (α * b₁ + (1 - α) * b₂) (α * y₁ + (1 - α) * y₂) ≤
      α * Lpeel ρ_star a₁ b₁ y₁ + (1 - α) * Lpeel ρ_star a₂ b₂ y₂ := by
  calc
    Lpeel ρ_star (α * a₁ + (1 - α) * a₂) (α * b₁ + (1 - α) * b₂) (α * y₁ + (1 - α) * y₂)
        ≤ Lpeel ρ_star (α * a₁) (α * b₁) (α * y₁) +
          Lpeel ρ_star ((1 - α) * a₂) ((1 - α) * b₂) ((1 - α) * y₂) :=
          Lpeel_subadd hρs _ _ _ _ _ _
    _ = α * Lpeel ρ_star a₁ b₁ y₁ + (1 - α) * Lpeel ρ_star a₂ b₂ y₂ := by
          rw [Lpeel_pos_hom hρs hα0, Lpeel_pos_hom hρs (sub_nonneg.mpr hα1)]

/-- `L_peel` is antitone in `y` (since `s(ρ) > 0`). -/
theorem Lpeel_antitone_y {ρ_star : ℝ} (hρs : 0 ≤ ρ_star) (a b : ℝ) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    Lpeel ρ_star a b y₂ ≤ Lpeel ρ_star a b y₁ := by
  apply Lpeel_le_of_forall hρs
  intro ρ hρ
  have hle : ell ρ a b y₂ ≤ ell ρ a b y₁ := by
    unfold ell
    have hspos : 0 ≤ s ρ := le_of_lt (s_pos hρ.1)
    nlinarith
  exact le_trans hle (ell_le_Lpeel hρ a b y₁)

/-- Base case (`ỹ = 0`): `L_peel(a, b, 0) = (3/10)·a + (1/5)·b = w₀(a, b)` for `a ≥ 0`. -/
theorem Lpeel_base_case {ρ_star a b : ℝ} (hρs : 0 ≤ ρ_star) (ha : 0 ≤ a) :
    Lpeel ρ_star a b 0 = (3 / 10) * a + (1 / 5) * b := by
  apply le_antisymm
  · apply Lpeel_le_of_forall hρs
    intro ρ hρ
    unfold ell
    have hA : A ρ ≤ 3 / 10 := A_le_A_zero hρ.1
    nlinarith
  · have h0 := ell_le_Lpeel ⟨le_rfl, hρs⟩ a b 0
    simpa [ell, A_zero] using h0

/-! ### Tangent identity, maximizer characterization, and payment-step closure -/

/-- Derivative of `ρ ↦ ℓ_ρ(1, r, y)`: `∂_ρ ℓ_ρ(1, r, y) = s'(ρ) · (ỹ(ρ) - y)`. -/
theorem hasDerivAt_ell_rho {ρ r y : ℝ} (h1 : 2 + 3 * ρ ≠ 0) (h2 : 3 + 2 * ρ ≠ 0) :
    HasDerivAt (fun t => ell t 1 r y) (deriv s ρ * (yTilde ρ - y)) ρ := by
  have hA := hasDerivAt_A h1 h2
  have hs := hasDerivAt_s h1
  have hd : HasDerivAt (fun t => ell t 1 r y)
      (deriv s ρ * yTilde ρ * 1 + 0 - (-5 / (2 + 3 * ρ) ^ 2) * y) ρ :=
    ((hA.mul_const (1 : ℝ)).add (hasDerivAt_const ρ ((1 / 5) * r))).sub (hs.mul_const y)
  refine hd.congr_deriv ?_
  rw [← hs.deriv]
  ring

/-- Global maximizer property: for any `r ∈ [0, ρ*]`, `ρ = r` maximizes `ℓ_ρ(1, r, ỹ(r))`. -/
theorem ell_le_at_yTilde {ρ_star r ρ : ℝ} (hr : r ∈ Set.Icc 0 ρ_star) (hρ : ρ ∈ Set.Icc 0 ρ_star) :
    ell ρ 1 r (yTilde r) ≤ ell r 1 r (yTilde r) := by
  let f : ℝ → ℝ := fun t => ell t 1 r (yTilde r)
  have hf_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (deriv s t * (yTilde t - yTilde r)) t := by
    intro t ht
    exact hasDerivAt_ell_rho (by linarith) (by linarith)
  rcases le_total ρ r with hρr | hrρ
  · have hmono : MonotoneOn f (Set.Icc ρ r) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc ρ r)
      · intro t ht
        exact (hf_deriv t (le_trans hρ.1 ht.1)).continuousAt.continuousWithinAt
      · intro t ht
        exact (hf_deriv t (le_trans hρ.1 (interior_subset ht).1)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht_mem : t ∈ Set.Icc ρ r := interior_subset ht
        have ht0 : 0 ≤ t := le_trans hρ.1 ht_mem.1
        rw [(hf_deriv t ht0).deriv]
        have hsneg : deriv s t < 0 := deriv_s_neg (by linarith)
        have hyle : yTilde t ≤ yTilde r := strictMonoOn_yTilde.monotoneOn ht0 hr.1 ht_mem.2
        exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt hsneg) (sub_nonpos.mpr hyle)
    exact hmono ⟨le_rfl, hρr⟩ ⟨hρr, le_rfl⟩ hρr
  · have hanti : AntitoneOn f (Set.Icc r ρ) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc r ρ)
      · intro t ht
        exact (hf_deriv t (le_trans hr.1 ht.1)).continuousAt.continuousWithinAt
      · intro t ht
        exact (hf_deriv t (le_trans hr.1 (interior_subset ht).1)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht_mem : t ∈ Set.Icc r ρ := interior_subset ht
        have ht0 : 0 ≤ t := le_trans hr.1 ht_mem.1
        rw [(hf_deriv t ht0).deriv]
        have hsneg : deriv s t < 0 := deriv_s_neg (by linarith)
        have hyge : yTilde r ≤ yTilde t := strictMonoOn_yTilde.monotoneOn hr.1 ht0 ht_mem.1
        exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hsneg) (sub_nonneg.mpr hyge)
    exact hanti ⟨le_rfl, hrρ⟩ ⟨hrρ, le_rfl⟩ hrρ

/-- Exact tangent value: `L_peel(1, r, ỹ(r)) = ℓ_r(1, r, ỹ(r)) = (3 - 16r)/10 = v₀(1, r)`. -/
theorem Lpeel_at_yTilde {ρ_star r : ℝ} (hr : r ∈ Set.Icc 0 ρ_star) :
    Lpeel ρ_star 1 r (yTilde r) = (3 - 16 * r) / 10 := by
  have hval : ell r 1 r (yTilde r) = (3 - 16 * r) / 10 := by
    unfold ell A
    ring
  rw [← hval]
  apply le_antisymm
  · exact Lpeel_le_of_forall (le_trans hr.1 hr.2) (fun ρ hρ => ell_le_at_yTilde hr hρ)
  · exact ell_le_Lpeel hr 1 r (yTilde r)

/-- For any `y ≤ ỹ(r)` with `0 ≤ r ≤ ρ*`, the maximizer of `ℓ_ρ(1, r, y)` on `[0, ρ*]`
    lies in `[0, r]`: for any `ρ ∈ [r, ρ*]`, `ℓ_ρ(1, r, y) ≤ ℓ_r(1, r, y)`. -/
theorem ell_le_at_r_of_y_le {ρ_star r ρ y : ℝ} (hr : r ∈ Set.Icc 0 ρ_star)
    (hρ : ρ ∈ Set.Icc r ρ_star) (hy : y ≤ yTilde r) :
    ell ρ 1 r y ≤ ell r 1 r y := by
  let f : ℝ → ℝ := fun t => ell t 1 r y
  have hanti : AntitoneOn f (Set.Icc r ρ) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc r ρ)
    · intro t ht
      have ht0 : 0 ≤ t := le_trans hr.1 ht.1
      exact (hasDerivAt_ell_rho (by linarith) (by linarith)).continuousAt.continuousWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := le_trans hr.1 (interior_subset ht).1
      exact (hasDerivAt_ell_rho (by linarith) (by linarith)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht_mem : t ∈ Set.Icc r ρ := interior_subset ht
      have ht0 : 0 ≤ t := le_trans hr.1 ht_mem.1
      rw [(hasDerivAt_ell_rho (by linarith) (by linarith)).deriv]
      have hsneg : deriv s t < 0 := deriv_s_neg (by linarith)
      have hyge : y ≤ yTilde t := le_trans hy (strictMonoOn_yTilde.monotoneOn hr.1 ht0 ht_mem.1)
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hsneg) (sub_nonneg.mpr hyge)
  exact hanti ⟨le_rfl, hρ.1⟩ ⟨hρ.1, le_rfl⟩ hρ.1

/-- Payment-step closure (staying regime): if `0 ≤ r ≤ ρ*`, `Δ ≥ 0`, and `y + Δ ≤ ỹ(r)`,
    then `L_peel(1, r, y + Δ) ≤ L_peel(1, r, y) - s(r) · Δ`. -/
theorem Lpeel_payment_closure_stay {ρ_star r y Δ : ℝ}
    (hr : r ∈ Set.Icc 0 ρ_star) (hΔ : 0 ≤ Δ) (hy : y + Δ ≤ yTilde r) :
    Lpeel ρ_star 1 r (y + Δ) ≤ Lpeel ρ_star 1 r y - s r * Δ := by
  have hρs : 0 ≤ ρ_star := le_trans hr.1 hr.2
  apply Lpeel_le_of_forall hρs
  intro ρ hρ
  rcases le_total ρ r with hρr | hrρ
  · have hsr : s r ≤ s ρ := strictAntiOn_s.antitoneOn hρ.1 hr.1 hρr
    have hdiff : ell ρ 1 r (y + Δ) = ell ρ 1 r y - s ρ * Δ := by
      unfold ell; ring
    have hle1 : ell ρ 1 r y ≤ Lpeel ρ_star 1 r y := ell_le_Lpeel hρ 1 r y
    nlinarith
  · have hstep : ell ρ 1 r (y + Δ) ≤ ell r 1 r (y + Δ) :=
      ell_le_at_r_of_y_le hr ⟨hrρ, hρ.2⟩ hy
    have hdiff : ell r 1 r (y + Δ) = ell r 1 r y - s r * Δ := by
      unfold ell; ring
    have hle1 : ell r 1 r y ≤ Lpeel ρ_star 1 r y := ell_le_Lpeel hr 1 r y
    linarith

/-- Payment-step closure (exit regime): if `0 ≤ r ≤ ρ*` and `y ≥ ỹ(r)`,
    then `L_peel(1, r, y) ≤ (3 - 16r)/10 = v₀(1, r)`. -/
theorem Lpeel_payment_closure_exit {ρ_star r y : ℝ}
    (hr : r ∈ Set.Icc 0 ρ_star) (hy : yTilde r ≤ y) :
    Lpeel ρ_star 1 r y ≤ (3 - 16 * r) / 10 := by
  calc
    Lpeel ρ_star 1 r y ≤ Lpeel ρ_star 1 r (yTilde r) :=
      Lpeel_antitone_y (le_trans hr.1 hr.2) 1 r hy
    _ = (3 - 16 * r) / 10 := Lpeel_at_yTilde hr

/-- Root evaluation of `L_peel`: `L_peel(1, 1, 1/5) = 1/2 - (9/5)·ρ*`,
    hence `7/10 - L_peel(1, 1, 1/5) = R*`. -/
theorem Lpeel_root_eval :
    Lpeel rhoStar 1 1 (1 / 5) = 1 / 2 - (9 / 5) * rhoStar := by
  have hr : rhoStar ∈ Set.Icc 0 rhoStar := ⟨le_of_lt rhoStar_pos, le_rfl⟩
  have hval : ell rhoStar 1 1 (1 / 5) = 1 / 2 - (9 / 5) * rhoStar := by
    rw [← yTilde_rhoStar]
    unfold ell A
    ring
  rw [← hval]
  apply le_antisymm
  · apply Lpeel_le_of_forall (le_of_lt rhoStar_pos)
    intro ρ hρ
    have hdiff : ell ρ 1 1 (1 / 5) - ell rhoStar 1 1 (1 / 5) =
        ell ρ 1 rhoStar (yTilde rhoStar) - ell rhoStar 1 rhoStar (yTilde rhoStar) := by
      rw [yTilde_rhoStar]
      unfold ell
      ring
    linarith [ell_le_at_yTilde hr hρ]
  · exact ell_le_Lpeel hr 1 1 (1 / 5)

theorem dual_root_gives_RStar :
    (7 / 10 : ℝ) - Lpeel rhoStar 1 1 (1 / 5) = RStar := by
  rw [Lpeel_root_eval]
  unfold RStar
  ring

/-! ### Part 2b: Extended Dual Certificate `L_full` (Closure of Early-Exit / Partial-Info Leaves) -/

/-- Type-0 zero-info outside option weight `v₀(a, b) = max(b/5, (3a - 16b)/10)`. -/
noncomputable def v0 (a b : ℝ) : ℝ := max (b / 5) ((3 * a - 16 * b) / 10)

/-- Type-1 gross welfare shortfall at a zero-info early-exit leaf:
    `loss₁(a, b) = w₁(a, b) - v₁(a, b) = min(a/5, 27b/10)`. -/
noncomputable def loss1 (a b : ℝ) : ℝ := min (a / 5) (27 * b / 10)

/-- Extended dual certificate `L_full(a, b, y, ℓ₁) = L_peel(a, b, y + ℓ₁) - ℓ₁`. -/
noncomputable def Lfull (ρ_star a b y l1 : ℝ) : ℝ :=
  Lpeel ρ_star a b (y + l1) - l1

lemma s_gt_one {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 rhoStar) : 1 < s ρ := by
  unfold s
  have hlt1 : ρ < 1 := by linarith [hρ.2, rhoStar_mem.2]
  have hden : 0 < 2 + 3 * ρ := by linarith [hρ.1]
  rw [one_lt_div hden]
  linarith

lemma loss1_pos_hom {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) :
    loss1 (c * a) (c * b) = c * loss1 a b := by
  unfold loss1
  rw [show c * a / 5 = c * (a / 5) by ring,
      show 27 * (c * b) / 10 = c * (27 * b / 10) by ring,
      mul_min_of_nonneg _ _ hc]

lemma v0_pos_hom {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) :
    v0 (c * a) (c * b) = c * v0 a b := by
  unfold v0
  rw [show c * b / 5 = c * (b / 5) by ring,
      show (3 * (c * a) - 16 * (c * b)) / 10 = c * ((3 * a - 16 * b) / 10) by ring,
      mul_max_of_nonneg _ _ hc]

/-- **Lemma 1 (pointwise):** For all `r ≥ 0` and `ρ ∈ [0, ρ*]`,
    `v₀(1, r) - r/5 + (1 + s(ρ)) · loss₁(1, r) ≥ 3/10 ≥ A(ρ)`. -/
theorem lemma1_pointwise {r ρ : ℝ} (hr : 0 ≤ r) (hρ : ρ ∈ Set.Icc 0 rhoStar) :
    v0 1 r - r / 5 + (1 + s ρ) * loss1 1 r ≥ 3 / 10 ∧
      v0 1 r - r / 5 + (1 + s ρ) * loss1 1 r ≥ A ρ := by
  have hs1 : 1 < s ρ := s_gt_one hρ
  have hA : A ρ ≤ 3 / 10 := A_le_A_zero hρ.1
  have hmain : (3 / 10 : ℝ) ≤ v0 1 r - r / 5 + (1 + s ρ) * loss1 1 r := by
    by_cases hcase : (2 / 27 : ℝ) ≤ r
    · have hloss : loss1 1 r = 1 / 5 := by
        unfold loss1
        exact min_eq_left (by linarith)
      have hv : r / 5 ≤ v0 1 r := le_max_left _ _
      rw [hloss]
      nlinarith
    · push Not at hcase
      have hloss : loss1 1 r = 27 * r / 10 := by
        unfold loss1
        exact min_eq_right (by linarith)
      have hv : (3 * 1 - 16 * r) / 10 ≤ v0 1 r := le_max_right _ _
      rw [hloss]
      nlinarith
  exact ⟨hmain, le_trans hA hmain⟩

/-- **Lemma 1 (Zero-info early-exit leaf dominance):**
    For all `(a, b) ∈ ℝ≥0²`, `L_full(a, b, 0, loss₁(a, b)) ≤ v₀(a, b)`. -/
theorem Lfull_early_exit_leaf {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Lfull rhoStar a b 0 (loss1 a b) ≤ v0 a b := by
  unfold Lfull
  rw [zero_add]
  rcases eq_or_lt_of_le ha with rfl | hapos
  · have hloss0 : loss1 0 b = 0 := by
      unfold loss1
      rw [zero_div]
      exact min_eq_left (by linarith)
    rw [hloss0, sub_zero, Lpeel_base_case (le_of_lt rhoStar_pos) le_rfl]
    have hv : b / 5 ≤ v0 0 b := le_max_left _ _
    linarith
  · set r : ℝ := b / a
    have hr : 0 ≤ r := div_nonneg hb (le_of_lt hapos)
    have hmul_b : b = a * r := by
      dsimp [r]; field_simp [ne_of_gt hapos]
    have hmul_loss : loss1 a b = a * loss1 1 r := by
      rw [hmul_b, ← loss1_pos_hom (le_of_lt hapos) 1 r, mul_one]
    have hmul_v0 : v0 a b = a * v0 1 r := by
      rw [hmul_b, ← v0_pos_hom (le_of_lt hapos) 1 r, mul_one]
    rw [hmul_v0, hmul_loss]
    have hL : Lpeel rhoStar a b (a * loss1 1 r) = a * Lpeel rhoStar 1 r (loss1 1 r) := by
      rw [hmul_b, ← Lpeel_pos_hom (le_of_lt rhoStar_pos) (le_of_lt hapos) 1 r (loss1 1 r), mul_one]
    rw [hL]
    have hnorm : Lpeel rhoStar 1 r (loss1 1 r) - loss1 1 r ≤ v0 1 r := by
      have : Lpeel rhoStar 1 r (loss1 1 r) ≤ v0 1 r + loss1 1 r := by
        apply Lpeel_le_of_forall (le_of_lt rhoStar_pos)
        intro ρ hρ
        have hpt := (lemma1_pointwise hr hρ).2
        unfold ell
        linarith
      linarith
    nlinarith

/-- **Lemma 2a (Full-info leaf):** `L_full(a, b, 0, 0) = (3/10)·a + (1/5)·b` for `a ≥ 0`. -/
theorem Lfull_base_case {ρ_star a b : ℝ} (hρs : 0 ≤ ρ_star) (ha : 0 ≤ a) :
    Lfull ρ_star a b 0 0 = (3 / 10) * a + (1 / 5) * b := by
  unfold Lfull
  simp [Lpeel_base_case hρs ha]

/-- **Lemma 2b (Positive homogeneity of degree 1):**
    `L_full(c·a, c·b, c·y, c·ℓ₁) = c · L_full(a, b, y, ℓ₁)` for `c ≥ 0`. -/
theorem Lfull_pos_hom {ρ_star c : ℝ} (hρs : 0 ≤ ρ_star) (hc : 0 ≤ c) (a b y l1 : ℝ) :
    Lfull ρ_star (c * a) (c * b) (c * y) (c * l1) = c * Lfull ρ_star a b y l1 := by
  unfold Lfull
  rw [← mul_add c y l1, Lpeel_pos_hom hρs hc a b (y + l1)]
  ring

/-- **Lemma 2c (Subadditivity — closure under signal splits & randomized partial-info leaves):** -/
theorem Lfull_subadd {ρ_star : ℝ} (hρs : 0 ≤ ρ_star) (a₁ b₁ y₁ l1₁ a₂ b₂ y₂ l1₂ : ℝ) :
    Lfull ρ_star (a₁ + a₂) (b₁ + b₂) (y₁ + y₂) (l1₁ + l1₂) ≤
      Lfull ρ_star a₁ b₁ y₁ l1₁ + Lfull ρ_star a₂ b₂ y₂ l1₂ := by
  unfold Lfull
  have heq : (y₁ + y₂) + (l1₁ + l1₂) = (y₁ + l1₁) + (y₂ + l1₂) := by ring
  rw [heq]
  have hsub := Lpeel_subadd hρs a₁ b₁ (y₁ + l1₁) a₂ b₂ (y₂ + l1₂)
  linarith

/-- **Lemma 2d (Convexity of `L_full`):** -/
theorem Lfull_convex_comb {ρ_star α : ℝ} (hρs : 0 ≤ ρ_star)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (a₁ b₁ y₁ l1₁ a₂ b₂ y₂ l1₂ : ℝ) :
    Lfull ρ_star (α * a₁ + (1 - α) * a₂) (α * b₁ + (1 - α) * b₂)
      (α * y₁ + (1 - α) * y₂) (α * l1₁ + (1 - α) * l1₂) ≤
      α * Lfull ρ_star a₁ b₁ y₁ l1₁ + (1 - α) * Lfull ρ_star a₂ b₂ y₂ l1₂ := by
  calc
    Lfull ρ_star (α * a₁ + (1 - α) * a₂) (α * b₁ + (1 - α) * b₂)
      (α * y₁ + (1 - α) * y₂) (α * l1₁ + (1 - α) * l1₂)
        ≤ Lfull ρ_star (α * a₁) (α * b₁) (α * y₁) (α * l1₁) +
          Lfull ρ_star ((1 - α) * a₂) ((1 - α) * b₂) ((1 - α) * y₂) ((1 - α) * l1₂) :=
          Lfull_subadd hρs _ _ _ _ _ _ _ _
    _ = α * Lfull ρ_star a₁ b₁ y₁ l1₁ + (1 - α) * Lfull ρ_star a₂ b₂ y₂ l1₂ := by
          rw [Lfull_pos_hom hρs hα0, Lfull_pos_hom hρs (sub_nonneg.mpr hα1)]

/-- **Lemma 2e (Finite multi-way signal split subadditivity):** -/
theorem Lfull_finset_sum {ι : Type*} [DecidableEq ι] {ρ_star : ℝ} (hρs : 0 ≤ ρ_star)
    (t : Finset ι) (a b y l1 : ι → ℝ) :
    Lfull ρ_star (∑ i ∈ t, a i) (∑ i ∈ t, b i) (∑ i ∈ t, y i) (∑ i ∈ t, l1 i) ≤
      ∑ i ∈ t, Lfull ρ_star (a i) (b i) (y i) (l1 i) := by
  induction t using Finset.induction_on with
  | empty =>
    simp [Lfull_base_case hρs le_rfl]
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    have hsub := Lfull_subadd hρs (a j) (b j) (y j) (l1 j)
      (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, y i) (∑ i ∈ s, l1 i)
    linarith

/-- Staying-regime payment closure extended to all `r ≥ 0` (including `r > ρ*`). -/
lemma Lpeel_payment_closure_stay_any_r {r y Δ : ℝ}
    (hr : 0 ≤ r) (hΔ : 0 ≤ Δ) (hy : y + Δ ≤ yTilde r) :
    Lpeel rhoStar 1 r (y + Δ) ≤ Lpeel rhoStar 1 r y - s r * Δ := by
  by_cases hle : r ≤ rhoStar
  · exact Lpeel_payment_closure_stay ⟨hr, hle⟩ hΔ hy
  · push Not at hle
    apply Lpeel_le_of_forall (le_of_lt rhoStar_pos)
    intro ρ hρ
    have hρr : ρ ≤ r := le_trans hρ.2 (le_of_lt hle)
    have hsr : s r ≤ s ρ := strictAntiOn_s.antitoneOn hρ.1 hr hρr
    have hdiff : ell ρ 1 r (y + Δ) = ell ρ 1 r y - s ρ * Δ := by
      unfold ell; ring
    have hle1 : ell ρ 1 r y ≤ Lpeel rhoStar 1 r y := ell_le_Lpeel hρ 1 r y
    nlinarith

/-- **Lemma 3 (Payment closure with arbitrary `ℓ₁ ≥ 0`):**
    If `a, b, y, ℓ₁, Δ ≥ 0` satisfy type-1 IR `y + ℓ₁ + Δ ≤ loss₁(a, b)`, then
    `L_full(a, b, y + Δ, ℓ₁) ≤ max(v₀(a, b), L_full(a, b, y, ℓ₁) - s(a, b) · Δ)`. -/
theorem Lfull_payment_closure {a b y l1 Δ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (_hy : 0 ≤ y) (hl1 : 0 ≤ l1) (hΔ : 0 ≤ Δ)
    (hir : y + l1 + Δ ≤ loss1 a b) :
    Lfull rhoStar a b (y + Δ) l1 ≤
      max (v0 a b) (Lfull rhoStar a b y l1 - ((3 * a + 2 * b) / (2 * a + 3 * b)) * Δ) := by
  rcases eq_or_lt_of_le ha with rfl | hapos
  · have hloss0 : loss1 0 b = 0 := by
      unfold loss1
      rw [zero_div]
      exact min_eq_left (by linarith)
    have hΔ0 : Δ = 0 := by linarith
    subst hΔ0
    simp
  · set r : ℝ := b / a
    have hr : 0 ≤ r := div_nonneg hb (le_of_lt hapos)
    have hmul_b : b = a * r := by dsimp [r]; field_simp [ne_of_gt hapos]
    have hs_eq : (3 * a + 2 * b) / (2 * a + 3 * b) = s r := by
      unfold s
      rw [hmul_b]
      have hden : 2 + 3 * r ≠ 0 := by linarith
      field_simp [ne_of_gt hapos, hden]
    rw [hs_eq]
    set y' : ℝ := y / a
    set l1' : ℝ := l1 / a
    set Δ' : ℝ := Δ / a
    have hmul_y : y = a * y' := by dsimp [y']; field_simp [ne_of_gt hapos]
    have hmul_l1 : l1 = a * l1' := by dsimp [l1']; field_simp [ne_of_gt hapos]
    have hmul_Δ : Δ = a * Δ' := by dsimp [Δ']; field_simp [ne_of_gt hapos]
    have hl1'_nn : 0 ≤ l1' := div_nonneg hl1 (le_of_lt hapos)
    have hΔ'_nn : 0 ≤ Δ' := div_nonneg hΔ (le_of_lt hapos)
    have hloss_hom : loss1 a b = a * loss1 1 r := by
      rw [hmul_b, ← loss1_pos_hom (le_of_lt hapos) 1 r, mul_one]
    have hir' : (y' + l1') + Δ' ≤ loss1 1 r := by
      rw [hloss_hom, hmul_y, hmul_l1, hmul_Δ] at hir
      nlinarith
    have hloss_le : loss1 1 r ≤ 1 / 5 := min_le_left _ _
    have hz'_le : (y' + l1') + Δ' ≤ 1 / 5 := le_trans hir' hloss_le
    have hL_lhs : Lfull rhoStar a b (y + Δ) l1 = a * Lfull rhoStar 1 r (y' + Δ') l1' := by
      rw [hmul_b, hmul_y, hmul_l1, hmul_Δ, ← mul_add a y' Δ',
          ← Lfull_pos_hom (le_of_lt rhoStar_pos) (le_of_lt hapos) 1 r (y' + Δ') l1', mul_one]
    have hL_rhs : Lfull rhoStar a b y l1 = a * Lfull rhoStar 1 r y' l1' := by
      rw [hmul_b, hmul_y, hmul_l1,
          ← Lfull_pos_hom (le_of_lt rhoStar_pos) (le_of_lt hapos) 1 r y' l1', mul_one]
    have hv0_rhs : v0 a b = a * v0 1 r := by
      rw [hmul_b, ← v0_pos_hom (le_of_lt hapos) 1 r, mul_one]
    rw [hL_lhs, hL_rhs, hv0_rhs, hmul_Δ]
    by_cases hcase : (y' + l1') + Δ' ≤ yTilde r
    · have hstay := Lpeel_payment_closure_stay_any_r hr hΔ'_nn hcase
      have hsub : Lfull rhoStar 1 r (y' + Δ') l1' ≤ Lfull rhoStar 1 r y' l1' - s r * Δ' := by
        unfold Lfull
        rw [show (y' + Δ') + l1' = (y' + l1') + Δ' by ring]
        linarith
      exact le_trans (mul_le_mul_of_nonneg_left hsub (le_of_lt hapos))
        (by rw [mul_sub, show s r * (a * Δ') = a * (s r * Δ') by ring]; exact le_max_right _ _)
    · push Not at hcase
      have hr_lt : r < rhoStar := by
        by_contra hge
        push Not at hge
        have hyle : yTilde rhoStar ≤ yTilde r :=
          strictMonoOn_yTilde.monotoneOn (le_of_lt rhoStar_pos) hr hge
        rw [yTilde_rhoStar] at hyle
        linarith
      have hexit : Lpeel rhoStar 1 r ((y' + l1') + Δ') ≤ (3 - 16 * r) / 10 :=
        Lpeel_payment_closure_exit ⟨hr, le_of_lt hr_lt⟩ (le_of_lt hcase)
      have hv : (3 - 16 * r) / 10 ≤ v0 1 r := by
        unfold v0
        simp
      have hfull_exit : Lfull rhoStar 1 r (y' + Δ') l1' ≤ v0 1 r := by
        unfold Lfull
        rw [show (y' + Δ') + l1' = (y' + l1') + Δ' by ring]
        linarith
      exact le_trans (mul_le_mul_of_nonneg_left hfull_exit (le_of_lt hapos)) (le_max_left _ _)

/-- Monotonicity of `z ↦ z - L_peel(1, 1, z)` (since `s(ρ) > 1` on `[0, ρ*]`). -/
theorem sub_Lpeel_mono {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    z₁ - Lpeel rhoStar 1 1 z₁ ≤ z₂ - Lpeel rhoStar 1 1 z₂ := by
  have hle : Lpeel rhoStar 1 1 z₂ + (z₂ - z₁) ≤ Lpeel rhoStar 1 1 z₁ := by
    have : Lpeel rhoStar 1 1 z₂ ≤ Lpeel rhoStar 1 1 z₁ - (z₂ - z₁) := by
      apply Lpeel_le_of_forall (le_of_lt rhoStar_pos)
      intro ρ hρ
      have hs1 : 1 ≤ s ρ := le_of_lt (s_gt_one hρ)
      have hdiff : ell ρ 1 1 z₂ = ell ρ 1 1 z₁ - s ρ * (z₂ - z₁) := by
        unfold ell; ring
      have hsup : ell ρ 1 1 z₁ ≤ Lpeel rhoStar 1 1 z₁ := ell_le_Lpeel hρ 1 1 z₁
      nlinarith
    linarith
  linarith

/-- **Theorem 1 (Root revenue bound `R ≤ R*`):**
    For any root state satisfying type-1 IR (`y₁ + ℓ₁ ≤ 1/5`), the dual invariant
    (`L_full(1, 1, y₁, ℓ₁) ≤ g₀`), and type-0 IC (`y₀ ≤ 1/2 - g₀`),
    total expected revenue satisfies `y₀ + y₁ ≤ R*`. -/
theorem dual_root_bound_Lfull {y0 y1 l1 g0 : ℝ}
    (hir1 : y1 + l1 ≤ 1 / 5)
    (hinv : Lfull rhoStar 1 1 y1 l1 ≤ g0)
    (hic0 : y0 ≤ 1 / 2 - g0) :
    y0 + y1 ≤ RStar := by
  unfold Lfull at hinv
  have hmono := sub_Lpeel_mono hir1
  have hroot := dual_root_gives_RStar
  linarith

end BKL53

/-! ## Part 3: Axiom Audit -/

#print axioms BKL53.witness47_valid
#print axioms BKL53.witness47_revenue
#print axioms BKL53.witness47_gt_bkl
#print axioms BKL53.exists_height6_witness_47_100
#print axioms BKL53.bklFig2_valid
#print axioms BKL53.bklFig2_revenue
#print axioms BKL53.s_mul_deriv_yTilde
#print axioms BKL53.hasDerivAt_A
#print axioms BKL53.deriv_A_neg
#print axioms BKL53.strictAntiOn_A
#print axioms BKL53.yTilde_eq_fifth_iff_exp
#print axioms BKL53.exists_unique_rhoStar
#print axioms BKL53.rhoStar_exp_eq
#print axioms BKL53.RStar_bounds
#print axioms BKL53.Lpeel_pos_hom
#print axioms BKL53.Lpeel_subadd
#print axioms BKL53.Lpeel_convex_comb
#print axioms BKL53.Lpeel_base_case
#print axioms BKL53.Lpeel_at_yTilde
#print axioms BKL53.Lpeel_payment_closure_stay
#print axioms BKL53.Lpeel_payment_closure_exit
#print axioms BKL53.Lpeel_root_eval
#print axioms BKL53.dual_root_gives_RStar
#print axioms BKL53.lemma1_pointwise
#print axioms BKL53.Lfull_early_exit_leaf
#print axioms BKL53.Lfull_base_case
#print axioms BKL53.Lfull_pos_hom
#print axioms BKL53.Lfull_subadd
#print axioms BKL53.Lfull_convex_comb
#print axioms BKL53.Lfull_finset_sum
#print axioms BKL53.Lfull_payment_closure
#print axioms BKL53.sub_Lpeel_mono
#print axioms BKL53.dual_root_bound_Lfull
