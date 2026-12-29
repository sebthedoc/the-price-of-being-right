import Mathlib

/-!
# Formalisation of Elementary Results on BHH Conjecture 6.1

This file formalises the self-contained algebraic and geometric results from
`swarm6/bhh-triangulation/REPORT.md` concerning Burlacu, Hager, and Hildebrand
Conjecture 6.1 (arXiv:2604.04026v1):

1. Area formula in terms of edge products (`det2_sq_eq_areaSq4`).
2. Proposition 2: sharp linear-in-deviation upper bound for `++-` triangles with
   the exact perfect-square identity (`case1_exact_identity`, `case2_exact_identity`),
   uniqueness of equality (`prop2_plus_plus_minus_eq_iff`), concrete equality
   witness (`prop2_equality_witness`), and symmetric `--+` bound
   (`prop2_minus_minus_plus`).
3. Corollary 1: constant-deviation upper bound `Area(T) ≤ 8 * ε / √3` for arbitrary
   triangulation edge-sign patterns (`corollary1_const_dev`).
4. Remark 6.1 (Proposition 1): forced edge signs for LHH optimal general triangles
   (`lhh_sign_forced`), quadrant lemma (`lhh_same_quadrant`), and cyclic-neighbor
   consequence (`lhh_all_neighbors_same_quadrant`).
-/

namespace BhhXy

/-- Four times the squared area of a triangle expressed in edge products
`k₁ = k₁₂`, `k₂ = k₁₃`, `k₃ = k₂₃` (Lemma 5.5(i) of arXiv:2604.04026v1). -/
def areaSq4 (k₁ k₂ k₃ : ℝ) : ℝ :=
  (k₁ + k₂ - k₃) ^ 2 - 4 * k₁ * k₂

/-- Edge product of two planar points `(x₁, y₁)` and `(x₂, y₂)`. -/
def edgeProd (p q : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (q.2 - p.2)

/-- Signed double area of a planar triangle `(v₁, v₂, v₃)`. -/
def signedDoubleArea (v₁ v₂ v₃ : ℝ × ℝ) : ℝ :=
  (v₂.1 - v₁.1) * (v₃.2 - v₁.2) - (v₃.1 - v₁.1) * (v₂.2 - v₁.2)

/-- The squared double area equals `areaSq4` of the three edge products. -/
theorem det2_sq_eq_areaSq4 (v₁ v₂ v₃ : ℝ × ℝ) :
    (signedDoubleArea v₁ v₂ v₃) ^ 2 =
      areaSq4 (edgeProd v₁ v₂) (edgeProd v₁ v₃) (edgeProd v₂ v₃) := by
  unfold signedDoubleArea areaSq4 edgeProd
  ring

/-- `areaSq4` is invariant under simultaneous negation of all edge products. -/
theorem areaSq4_neg (k₁ k₂ k₃ : ℝ) :
    areaSq4 (-k₁) (-k₂) (-k₃) = areaSq4 k₁ k₂ k₃ := by
  unfold areaSq4
  ring

/-- `areaSq4` is symmetric in its first two arguments. -/
theorem areaSq4_swap12 (k₁ k₂ k₃ : ℝ) :
    areaSq4 k₂ k₁ k₃ = areaSq4 k₁ k₂ k₃ := by
  unfold areaSq4
  ring

/-- `areaSq4` is symmetric in `(k₁, k₂, k₃)` under cyclic shift. -/
theorem areaSq4_cycle (k₁ k₂ k₃ : ℝ) :
    areaSq4 k₃ k₁ k₂ = areaSq4 k₁ k₂ k₃ := by
  unfold areaSq4
  ring

/-- Slack `a_i = √(ε - d_i)`. -/
noncomputable def slackA (ε d : ℝ) : ℝ :=
  Real.sqrt (ε - d)

/-- Slack `b_i = √(ε + d_i)`. -/
noncomputable def slackB (ε d : ℝ) : ℝ :=
  Real.sqrt (ε + d)

theorem slackA_neg (ε d : ℝ) : slackA ε (-d) = slackB ε d := by
  simp [slackA, slackB, sub_neg_eq_add]

theorem slackB_neg (ε d : ℝ) : slackB ε (-d) = slackA ε d := by
  simp [slackA, slackB, sub_eq_add_neg]

theorem slackA_sq {ε d : ℝ} (hd : d ≤ ε) : (slackA ε d) ^ 2 = ε - d := by
  exact Real.sq_sqrt (sub_nonneg.mpr hd)

theorem slackB_sq {ε d : ℝ} (hd : -ε ≤ d) : (slackB ε d) ^ 2 = ε + d := by
  exact Real.sq_sqrt (by linarith)

/-- Upper bound on a positive edge product (Lemma 5.4). -/
def EdgeBoundPos (ε dᵢ dⱼ k : ℝ) : Prop :=
  k ≤ (slackA ε dᵢ + slackA ε dⱼ) ^ 2

/-- Upper bound on the magnitude of a negative edge product (Lemma 5.4). -/
def EdgeBoundNeg (ε dᵢ dⱼ k : ℝ) : Prop :=
  -k ≤ (slackB ε dᵢ + slackB ε dⱼ) ^ 2

/-- Combined edge bound predicate from Lemma 5.4. -/
def EdgeBound (ε dᵢ dⱼ k : ℝ) : Prop :=
  (0 < k → EdgeBoundPos ε dᵢ dⱼ k) ∧ (k < 0 → EdgeBoundNeg ε dᵢ dⱼ k)

theorem EdgeBound.neg {ε dᵢ dⱼ k : ℝ} (h : EdgeBound ε dᵢ dⱼ k) :
    EdgeBound ε (-dᵢ) (-dⱼ) (-k) := by
  constructor
  · intro hk
    have hk' : k < 0 := by linarith
    simpa [EdgeBoundPos, EdgeBoundNeg, slackA_neg] using h.2 hk'
  · intro hk
    have hk' : 0 < k := by linarith
    simpa [EdgeBoundNeg, EdgeBoundPos, slackB_neg] using h.1 hk'

theorem am_gm_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

theorem am_gm_sq_eq_iff (a b : ℝ) : (a + b) ^ 2 = 2 * (a ^ 2 + b ^ 2) ↔ a = b := by
  constructor
  · intro h
    have : (a - b) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
  · rintro rfl; ring

/-! ### Exact identities for Proposition 2 -/

/-- Exact perfect-square identity for Case (1) of Proposition 2, at vertex
`(P̂₁₂, P̂₁₃, Q)`. -/
theorem case1_exact_identity (ε d₁ b₂ b₃ : ℝ) :
    let d₂ := b₂ ^ 2 - ε
    let d₃ := b₃ ^ 2 - ε
    let Phat₁₂ := 2 * (2 * ε - d₁ - d₂)
    let Phat₁₃ := 2 * (2 * ε - d₁ - d₃)
    let Q := (b₂ + b₃) ^ 2
    let ΔQ := (b₂ - b₃) ^ 2
    let R := 8 * ε - 2 * d₁ + d₂ + d₃
    let u := ε - d₁ - (d₂ + d₃)
    (4 / 3 : ℝ) * R ^ 2 - areaSq4 Phat₁₂ Phat₁₃ (-Q) =
      (4 / 3 : ℝ) * (2 * u + (3 / 2 : ℝ) * ΔQ) ^ 2 := by
  dsimp only
  unfold areaSq4
  ring

/-- Exact completing-the-square identity for Case (2) of Proposition 2, at
`d₁ = ε` and vertex `(P̂₁₂, 0, Q)`. -/
theorem case2_exact_identity (ε b₂ b₃ : ℝ) :
    let c := 2 / Real.sqrt 3
    let d₂ := b₂ ^ 2 - ε
    let d₃ := b₃ ^ 2 - ε
    let Phat₁₂ := 2 * (2 * ε - ε - d₂)
    let Q := (b₂ + b₃) ^ 2
    let R := 8 * ε - 2 * ε + d₂ + d₃
    c * R - (Phat₁₂ + Q) =
      (c + 1) * (b₂ - b₃ / (c + 1)) ^ 2 +
        (2 / (3 * (c + 1))) * (2 * ε - b₃ ^ 2) := by
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc1_pos : (0 : ℝ) < 2 / Real.sqrt 3 + 1 := by positivity
  dsimp only
  field_simp [hc1_pos.ne']
  ring_nf
  rw [hs3]
  ring

/-- Helper: `2 / √3 > 1`. -/
private theorem two_div_sqrt3_gt_one : (1 : ℝ) < 2 / Real.sqrt 3 := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [one_lt_div hs3_pos]
  have : Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  norm_num at this
  exact this

/-- Elementary quadratic convexity on `[0, M]`: a quadratic `a*x^2 + b*x + c`
with `a ≥ 0` attains its maximum at an endpoint, strictly so if `a > 0` and
`0 < x < M`. -/
private theorem quad_le_max_endpoints {a b c M x : ℝ} (ha : 0 ≤ a)
    (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    a * x ^ 2 + b * x + c ≤ max c (a * M ^ 2 + b * M + c) := by
  rcases eq_or_lt_of_le hx0 with rfl | hx0'
  · simp
  rcases eq_or_lt_of_le hxM with rfl | hxM'
  · simp
  have hM : 0 < M := lt_trans hx0' hxM'
  have ht0 : 0 ≤ x / M := div_nonneg hx0 hM.le
  have ht1 : 0 ≤ 1 - x / M := by rw [sub_nonneg]; exact (div_le_one hM).mpr hxM
  have hcomb :
      a * x ^ 2 + b * x + c ≤ (1 - x / M) * c + (x / M) * (a * M ^ 2 + b * M + c) := by
    have : (1 - x / M) * c + (x / M) * (a * M ^ 2 + b * M + c) - (a * x ^ 2 + b * x + c) =
        a * x * (M - x) := by
      field_simp [hM.ne']; ring
    nlinarith [mul_nonneg (mul_nonneg ha hx0) (sub_nonneg.mpr hxM)]
  calc
    a * x ^ 2 + b * x + c
        ≤ (1 - x / M) * c + (x / M) * (a * M ^ 2 + b * M + c) := hcomb
    _ ≤ (1 - x / M) * max c (a * M ^ 2 + b * M + c) +
          (x / M) * max c (a * M ^ 2 + b * M + c) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
    _ = max c (a * M ^ 2 + b * M + c) := by ring

private theorem quad_lt_max_endpoints {a b c M x : ℝ} (ha : 0 < a)
    (hx0 : 0 < x) (hxM : x < M) :
    a * x ^ 2 + b * x + c < max c (a * M ^ 2 + b * M + c) := by
  have hM : 0 < M := lt_trans hx0 hxM
  have ht0 : 0 ≤ x / M := div_nonneg hx0.le hM.le
  have ht1 : 0 ≤ 1 - x / M := by rw [sub_nonneg]; exact (div_le_one hM).mpr hxM.le
  have hcomb :
      a * x ^ 2 + b * x + c < (1 - x / M) * c + (x / M) * (a * M ^ 2 + b * M + c) := by
    have : (1 - x / M) * c + (x / M) * (a * M ^ 2 + b * M + c) - (a * x ^ 2 + b * x + c) =
        a * x * (M - x) := by
      field_simp [hM.ne']; ring
    nlinarith [mul_pos (mul_pos ha hx0) (sub_pos.mpr hxM)]
  calc
    a * x ^ 2 + b * x + c
        < (1 - x / M) * c + (x / M) * (a * M ^ 2 + b * M + c) := hcomb
    _ ≤ (1 - x / M) * max c (a * M ^ 2 + b * M + c) +
          (x / M) * max c (a * M ^ 2 + b * M + c) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
    _ = max c (a * M ^ 2 + b * M + c) := by ring

/-- On the box `[0, P₁] × [0, P₂] × [0, Q]`, `areaSq4 k₁ k₂ (-w)` is bounded by
the maximum over the four top-face vertices `(0,0,Q)`, `(P₁,0,Q)`, `(0,P₂,Q)`,
`(P₁,P₂,Q)`. -/
private theorem areaSq4_neg3_box_le {k₁ k₂ w P₁ P₂ Q : ℝ}
    (hk₁0 : 0 ≤ k₁) (hk₁P : k₁ ≤ P₁)
    (hk₂0 : 0 ≤ k₂) (hk₂P : k₂ ≤ P₂)
    (hw0 : 0 ≤ w) (hwQ : w ≤ Q) :
    areaSq4 k₁ k₂ (-w) ≤
      max (max (Q ^ 2) ((P₁ + Q) ^ 2))
          (max ((P₂ + Q) ^ 2) (areaSq4 P₁ P₂ (-Q))) := by
  have hw_step : areaSq4 k₁ k₂ (-w) ≤ areaSq4 k₁ k₂ (-Q) := by
    unfold areaSq4
    nlinarith
  have hk₁_step :
      areaSq4 k₁ k₂ (-Q) ≤ max (areaSq4 0 k₂ (-Q)) (areaSq4 P₁ k₂ (-Q)) := by
    have hq := quad_le_max_endpoints (a := 1) (b := 2 * Q - 2 * k₂)
      (c := k₂ ^ 2 + Q ^ 2 + 2 * Q * k₂) (M := P₁) (x := k₁) (by norm_num) hk₁0 hk₁P
    convert hq using 1 <;> unfold areaSq4 <;> ring
  have hk₂_0 : areaSq4 0 k₂ (-Q) ≤ max (Q ^ 2) ((P₂ + Q) ^ 2) := by
    have hq := quad_le_max_endpoints (a := 1) (b := 2 * Q)
      (c := Q ^ 2) (M := P₂) (x := k₂) (by norm_num) hk₂0 hk₂P
    convert hq using 1 <;> (try unfold areaSq4) <;> ring
  have hk₂_P₁ : areaSq4 P₁ k₂ (-Q) ≤ max ((P₁ + Q) ^ 2) (areaSq4 P₁ P₂ (-Q)) := by
    have hq := quad_le_max_endpoints (a := 1) (b := 2 * Q - 2 * P₁)
      (c := P₁ ^ 2 + Q ^ 2 + 2 * Q * P₁) (M := P₂) (x := k₂) (by norm_num) hk₂0 hk₂P
    convert hq using 1 <;> unfold areaSq4 <;> ring
  calc
    areaSq4 k₁ k₂ (-w) ≤ areaSq4 k₁ k₂ (-Q) := hw_step
    _ ≤ max (areaSq4 0 k₂ (-Q)) (areaSq4 P₁ k₂ (-Q)) := hk₁_step
    _ ≤ max (max (Q ^ 2) ((P₂ + Q) ^ 2)) (max ((P₁ + Q) ^ 2) (areaSq4 P₁ P₂ (-Q))) :=
        max_le_max hk₂_0 hk₂_P₁
    _ = max (max (Q ^ 2) ((P₁ + Q) ^ 2)) (max ((P₂ + Q) ^ 2) (areaSq4 P₁ P₂ (-Q))) := by
        simp only [max_def]; split_ifs <;> linarith

/-- Case (2) inequality: `P̂₁₂ + Q ≤ (2/√3) * R`. -/
private theorem case2_ineq {ε d₁ d₂ d₃ : ℝ}
    (hd₁_hi : d₁ ≤ ε) (hd₂_lo : -ε ≤ d₂) (hd₃_lo : -ε ≤ d₃) (hd₃_hi : d₃ ≤ ε) :
    2 * (2 * ε - d₁ - d₂) + (slackB ε d₂ + slackB ε d₃) ^ 2 ≤
      (2 / Real.sqrt 3) * (8 * ε - 2 * d₁ + d₂ + d₃) := by
  set b₂ := slackB ε d₂
  set b₃ := slackB ε d₃
  set c := 2 / Real.sqrt 3
  have hb₂_sq : b₂ ^ 2 = ε + d₂ := slackB_sq hd₂_lo
  have hb₃_sq : b₃ ^ 2 = ε + d₃ := slackB_sq hd₃_lo
  have hc_gt : 1 < c := two_div_sqrt3_gt_one
  have hc1_pos : 0 < c + 1 := by linarith
  have hdiff :
      c * (8 * ε - 2 * d₁ + d₂ + d₃) - (2 * (2 * ε - d₁ - d₂) + (b₂ + b₃) ^ 2) =
      2 * (c - 1) * (ε - d₁) +
        (c * (8 * ε - 2 * ε + (b₂ ^ 2 - ε) + (b₃ ^ 2 - ε)) -
          (2 * (2 * ε - ε - (b₂ ^ 2 - ε)) + (b₂ + b₃) ^ 2)) := by
    have hd₂_eq : d₂ = b₂ ^ 2 - ε := by linarith
    have hd₃_eq : d₃ = b₃ ^ 2 - ε := by linarith
    rw [hd₂_eq, hd₃_eq]
    ring
  have hid := case2_exact_identity ε b₂ b₃
  dsimp only at hid
  rw [hid] at hdiff
  have hterm1 : 0 ≤ 2 * (c - 1) * (ε - d₁) := by nlinarith
  have hterm2 : 0 ≤ (c + 1) * (b₂ - b₃ / (c + 1)) ^ 2 := by positivity
  have hterm3 : 0 ≤ (2 / (3 * (c + 1))) * (2 * ε - b₃ ^ 2) := by
    apply mul_nonneg (by positivity)
    linarith
  linarith

/-- Proposition 2 (sharp linear-in-deviation upper bound for `++-` triangles). -/
theorem prop2_plus_plus_minus {ε d₁ d₂ d₃ k₁ k₂ k₃ A : ℝ}
    (hε : 0 < ε)
    (_hd₁_lo : -ε ≤ d₁) (hd₁_hi : d₁ ≤ ε)
    (hd₂_lo : -ε ≤ d₂) (hd₂_hi : d₂ ≤ ε)
    (hd₃_lo : -ε ≤ d₃) (hd₃_hi : d₃ ≤ ε)
    (hk₁_nonneg : 0 ≤ k₁) (hk₂_nonneg : 0 ≤ k₂) (hk₃_nonpos : k₃ ≤ 0)
    (hb₁ : EdgeBoundPos ε d₁ d₂ k₁)
    (hb₂ : EdgeBoundPos ε d₁ d₃ k₂)
    (hb₃ : EdgeBoundNeg ε d₂ d₃ k₃)
    (hA_nonneg : 0 ≤ A)
    (hA_sq : 4 * A ^ 2 = areaSq4 k₁ k₂ k₃) :
    A ≤ (8 * ε - 2 * d₁ + d₂ + d₃) / Real.sqrt 3 := by
  set P₁ := 2 * (2 * ε - d₁ - d₂)
  set P₂ := 2 * (2 * ε - d₁ - d₃)
  set Q := (slackB ε d₂ + slackB ε d₃) ^ 2
  set R := 8 * ε - 2 * d₁ + d₂ + d₃
  set c := 2 / Real.sqrt 3
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hc_sq : c ^ 2 = 4 / 3 := by
    change (2 / Real.sqrt 3) ^ 2 = 4 / 3
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hR_pos : 0 < R := by linarith
  have hk₁P : k₁ ≤ P₁ := calc
    k₁ ≤ (slackA ε d₁ + slackA ε d₂) ^ 2 := hb₁
    _ ≤ 2 * (slackA ε d₁ ^ 2 + slackA ε d₂ ^ 2) := am_gm_sq _ _
    _ = P₁ := by rw [slackA_sq hd₁_hi, slackA_sq hd₂_hi]; ring
  have hk₂P : k₂ ≤ P₂ := calc
    k₂ ≤ (slackA ε d₁ + slackA ε d₃) ^ 2 := hb₂
    _ ≤ 2 * (slackA ε d₁ ^ 2 + slackA ε d₃ ^ 2) := am_gm_sq _ _
    _ = P₂ := by rw [slackA_sq hd₁_hi, slackA_sq hd₃_hi]; ring
  have hP₁_nonneg : 0 ≤ P₁ := le_trans hk₁_nonneg hk₁P
  have hP₂_nonneg : 0 ≤ P₂ := le_trans hk₂_nonneg hk₂P
  have hQ_nonneg : 0 ≤ Q := sq_nonneg _
  have hw0 : 0 ≤ -k₃ := by linarith
  have hwQ : -k₃ ≤ Q := hb₃
  have hbox := areaSq4_neg3_box_le hk₁_nonneg hk₁P hk₂_nonneg hk₂P hw0 hwQ
  have hbox' : areaSq4 k₁ k₂ k₃ ≤
      max (max (Q ^ 2) ((P₁ + Q) ^ 2)) (max ((P₂ + Q) ^ 2) (areaSq4 P₁ P₂ (-Q))) := by
    simpa [neg_neg] using hbox
  have hcR_nonneg : 0 ≤ c * R := mul_nonneg (by positivity) hR_pos.le
  -- Bound each of the 4 top-face corners by (c * R)^2
  have hv2 : P₁ + Q ≤ c * R := case2_ineq hd₁_hi hd₂_lo hd₃_lo hd₃_hi
  have hv3 : P₂ + Q ≤ c * R := by
    have := case2_ineq hd₁_hi hd₃_lo hd₂_lo hd₂_hi
    linarith
  have hv0_sq : Q ^ 2 ≤ (c * R) ^ 2 := by
    have : Q ≤ c * R := by linarith
    nlinarith
  have hv2_sq : (P₁ + Q) ^ 2 ≤ (c * R) ^ 2 := by nlinarith
  have hv3_sq : (P₂ + Q) ^ 2 ≤ (c * R) ^ 2 := by nlinarith
  have hv1_sq : areaSq4 P₁ P₂ (-Q) ≤ (c * R) ^ 2 := by
    have hid := case1_exact_identity ε d₁ (slackB ε d₂) (slackB ε d₃)
    dsimp only at hid
    have hd₂_eq : slackB ε d₂ ^ 2 - ε = d₂ := by linarith [slackB_sq hd₂_lo]
    have hd₃_eq : slackB ε d₃ ^ 2 - ε = d₃ := by linarith [slackB_sq hd₃_lo]
    rw [hd₂_eq, hd₃_eq] at hid
    have hsq : 0 ≤ (4 / 3 : ℝ) * (2 * (ε - d₁ - (d₂ + d₃)) +
        (3 / 2 : ℝ) * (slackB ε d₂ - slackB ε d₃) ^ 2) ^ 2 := by positivity
    have : (c * R) ^ 2 = (4 / 3 : ℝ) * R ^ 2 := by rw [mul_pow, hc_sq]
    linarith
  have h4A_le : 4 * A ^ 2 ≤ (c * R) ^ 2 := by
    rw [hA_sq]
    exact le_trans hbox' (max_le (max_le hv0_sq hv2_sq) (max_le hv3_sq hv1_sq))
  have h2A_le : 2 * A ≤ c * R := by
    nlinarith only [h4A_le, hA_nonneg, hcR_nonneg]
  have hcR_eq : c * R = 2 * (R / Real.sqrt 3) := by
    change (2 / Real.sqrt 3) * R = 2 * (R / Real.sqrt 3)
    ring
  linarith

/-- Symmetric Proposition 2 for `--+` triangles (`k₁ ≤ 0, k₂ ≤ 0, k₃ ≥ 0`). -/
theorem prop2_minus_minus_plus {ε d₁ d₂ d₃ k₁ k₂ k₃ A : ℝ}
    (hε : 0 < ε)
    (hd₁_lo : -ε ≤ d₁) (hd₁_hi : d₁ ≤ ε)
    (hd₂_lo : -ε ≤ d₂) (hd₂_hi : d₂ ≤ ε)
    (hd₃_lo : -ε ≤ d₃) (hd₃_hi : d₃ ≤ ε)
    (hk₁_nonpos : k₁ ≤ 0) (hk₂_nonpos : k₂ ≤ 0) (hk₃_nonneg : 0 ≤ k₃)
    (hb₁ : EdgeBoundNeg ε d₁ d₂ k₁)
    (hb₂ : EdgeBoundNeg ε d₁ d₃ k₂)
    (hb₃ : EdgeBoundPos ε d₂ d₃ k₃)
    (hA_nonneg : 0 ≤ A)
    (hA_sq : 4 * A ^ 2 = areaSq4 k₁ k₂ k₃) :
    A ≤ (8 * ε + 2 * d₁ - d₂ - d₃) / Real.sqrt 3 := by
  have h := prop2_plus_plus_minus (ε := ε)
    (d₁ := -d₁) (d₂ := -d₂) (d₃ := -d₃)
    (k₁ := -k₁) (k₂ := -k₂) (k₃ := -k₃) (A := A)
    hε (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by simpa [EdgeBoundPos, EdgeBoundNeg, slackA_neg] using hb₁)
    (by simpa [EdgeBoundPos, EdgeBoundNeg, slackA_neg] using hb₂)
    (by simpa [EdgeBoundNeg, EdgeBoundPos, slackB_neg] using hb₃)
    hA_nonneg
    (by rw [areaSq4_neg]; exact hA_sq)
  convert h using 1
  ring

/-- Equality characterization in Proposition 2 for `++-` triangles. -/
theorem prop2_plus_plus_minus_eq_iff {ε d₁ d₂ d₃ k₁ k₂ k₃ A : ℝ}
    (hε : 0 < ε)
    (hd₁_lo : -ε ≤ d₁) (hd₁_hi : d₁ ≤ ε)
    (hd₂_lo : -ε ≤ d₂) (hd₂_hi : d₂ ≤ ε)
    (hd₃_lo : -ε ≤ d₃) (hd₃_hi : d₃ ≤ ε)
    (hk₁_nonneg : 0 ≤ k₁) (hk₂_nonneg : 0 ≤ k₂) (hk₃_nonpos : k₃ ≤ 0)
    (hb₁ : EdgeBoundPos ε d₁ d₂ k₁)
    (hb₂ : EdgeBoundPos ε d₁ d₃ k₂)
    (hb₃ : EdgeBoundNeg ε d₂ d₃ k₃)
    (hA_nonneg : 0 ≤ A)
    (hA_sq : 4 * A ^ 2 = areaSq4 k₁ k₂ k₃) :
    A = (8 * ε - 2 * d₁ + d₂ + d₃) / Real.sqrt 3 ↔
      d₁ = ε / 3 ∧ d₂ = ε / 3 ∧ d₃ = ε / 3 ∧
      k₁ = 8 * ε / 3 ∧ k₂ = 8 * ε / 3 ∧ k₃ = -16 * ε / 3 := by
  constructor
  · intro hEq
    set P₁ := 2 * (2 * ε - d₁ - d₂)
    set P₂ := 2 * (2 * ε - d₁ - d₃)
    set Q := (slackB ε d₂ + slackB ε d₃) ^ 2
    set R := 8 * ε - 2 * d₁ + d₂ + d₃
    set c := 2 / Real.sqrt 3
    have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hc_gt : 1 < c := two_div_sqrt3_gt_one
    have hc1_pos : 0 < c + 1 := by linarith
    have hc_sq : c ^ 2 = 4 / 3 := by
      change (2 / Real.sqrt 3) ^ 2 = 4 / 3
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hR_pos : 0 < R := by linarith
    have hk₁_am : k₁ ≤ (slackA ε d₁ + slackA ε d₂) ^ 2 := hb₁
    have hk₂_am : k₂ ≤ (slackA ε d₁ + slackA ε d₃) ^ 2 := hb₂
    have hk₁P : k₁ ≤ P₁ := le_trans hk₁_am <| by
      have := am_gm_sq (slackA ε d₁) (slackA ε d₂)
      rw [slackA_sq hd₁_hi, slackA_sq hd₂_hi] at this; linarith
    have hk₂P : k₂ ≤ P₂ := le_trans hk₂_am <| by
      have := am_gm_sq (slackA ε d₁) (slackA ε d₃)
      rw [slackA_sq hd₁_hi, slackA_sq hd₃_hi] at this; linarith
    have hw0 : 0 ≤ -k₃ := by linarith
    have hwQ : -k₃ ≤ Q := hb₃
    have h4A_eq : areaSq4 k₁ k₂ k₃ = (c * R) ^ 2 := by
      rw [← hA_sq, hEq]
      have : c * R = 2 * (R / Real.sqrt 3) := by
        change (2 / Real.sqrt 3) * R = 2 * (R / Real.sqrt 3); ring
      rw [this]; ring
    -- First show k₃ = -Q
    have hw_eq : -k₃ = Q := by
      by_contra hne
      have hwlt : -k₃ < Q := lt_of_le_of_ne hwQ hne
      have hstrict : areaSq4 k₁ k₂ k₃ < areaSq4 k₁ k₂ (-Q) := by
        unfold areaSq4; nlinarith
      have hv2 := case2_ineq hd₁_hi hd₂_lo hd₃_lo hd₃_hi
      have hv3 : P₂ + Q ≤ c * R := by
        have := case2_ineq hd₁_hi hd₃_lo hd₂_lo hd₂_hi; linarith
      have htop_le : areaSq4 k₁ k₂ (-Q) ≤ (c * R) ^ 2 := by
        have hQ_nn : 0 ≤ Q := sq_nonneg _
        have hb := areaSq4_neg3_box_le hk₁_nonneg hk₁P hk₂_nonneg hk₂P hQ_nn le_rfl
        have hv0_sq : Q ^ 2 ≤ (c * R) ^ 2 := by
          have : Q ≤ c * R := by linarith only [hv2, hk₁_nonneg, hk₁P]
          nlinarith only [this, hQ_nn, hv2, hk₁_nonneg, hk₁P]
        have hv2_sq : (P₁ + Q) ^ 2 ≤ (c * R) ^ 2 := by
          nlinarith only [hv2, hQ_nn, hk₁_nonneg, hk₁P]
        have hv3_sq : (P₂ + Q) ^ 2 ≤ (c * R) ^ 2 := by
          nlinarith only [hv3, hQ_nn, hk₂_nonneg, hk₂P]
        have hv1_sq : areaSq4 P₁ P₂ (-Q) ≤ (c * R) ^ 2 := by
          have hid := case1_exact_identity ε d₁ (slackB ε d₂) (slackB ε d₃)
          dsimp only at hid
          have hd₂_eq : slackB ε d₂ ^ 2 - ε = d₂ := by linarith only [slackB_sq hd₂_lo]
          have hd₃_eq : slackB ε d₃ ^ 2 - ε = d₃ := by linarith only [slackB_sq hd₃_lo]
          rw [hd₂_eq, hd₃_eq] at hid
          have hcR2 : (c * R) ^ 2 = (4 / 3 : ℝ) * R ^ 2 := by rw [mul_pow, hc_sq]
          have hsq_nn : 0 ≤ (4 / 3 : ℝ) * (2 * (ε - d₁ - (d₂ + d₃)) +
            (3 / 2 : ℝ) * (slackB ε d₂ - slackB ε d₃) ^ 2) ^ 2 := by positivity
          linarith only [hid, hcR2, hsq_nn]
        exact le_trans hb (max_le (max_le hv0_sq hv2_sq) (max_le hv3_sq hv1_sq))
      linarith only [hstrict, htop_le, h4A_eq]
    have hk₃_eq : k₃ = -Q := by linarith only [hw_eq]
    -- Helper: case (2) equality is impossible under AM-GM
    have case2_strict : ∀ {da db dc ka : ℝ},
        da ≤ ε → -ε ≤ db → db ≤ ε → -ε ≤ dc → dc ≤ ε →
        ka ≤ (slackA ε da + slackA ε db) ^ 2 →
        ka = 2 * (2 * ε - da - db) →
        2 * (2 * ε - da - db) + (slackB ε db + slackB ε dc) ^ 2 <
          c * (8 * ε - 2 * da + db + dc) := by
      intro da db dc ka hda_hi hdb_lo hdb_hi hdc_lo hdc_hi hka_am hka_eq
      by_contra hnot
      push Not at hnot
      have hle := case2_ineq hda_hi hdb_lo hdc_lo hdc_hi
      have heq_c2 :
          c * (8 * ε - 2 * da + db + dc) -
            (2 * (2 * ε - da - db) + (slackB ε db + slackB ε dc) ^ 2) = 0 := by
        linarith only [hnot, hle]
      set bb := slackB ε db
      set bc := slackB ε dc
      have hbb_sq : bb ^ 2 = ε + db := slackB_sq hdb_lo
      have hbc_sq : bc ^ 2 = ε + dc := slackB_sq hdc_lo
      have hdiff :
          c * (8 * ε - 2 * da + db + dc) -
            (2 * (2 * ε - da - db) + (bb + bc) ^ 2) =
          2 * (c - 1) * (ε - da) +
            ((c + 1) * (bb - bc / (c + 1)) ^ 2 +
              (2 / (3 * (c + 1))) * (2 * ε - bc ^ 2)) := by
        have hid := case2_exact_identity ε bb bc
        dsimp only at hid
        have hdb_eq : db = bb ^ 2 - ε := by linarith only [hbb_sq]
        have hdc_eq : dc = bc ^ 2 - ε := by linarith only [hbc_sq]
        rw [← hid, hdb_eq, hdc_eq]; ring
      rw [hdiff] at heq_c2
      have h1_nn : 0 ≤ 2 * (c - 1) * (ε - da) := by
        nlinarith only [hc_gt, hda_hi]
      have h2_nn : 0 ≤ (c + 1) * (bb - bc / (c + 1)) ^ 2 := by positivity
      have h3_nn : 0 ≤ (2 / (3 * (c + 1))) * (2 * ε - bc ^ 2) := by
        apply mul_nonneg (by positivity); linarith only [hbc_sq, hdc_hi]
      have hda_eq : da = ε := by
        have : 2 * (c - 1) * (ε - da) = 0 := by linarith only [heq_c2, h1_nn, h2_nn, h3_nn]
        nlinarith only [this, hc_gt, hda_hi]
      have hbc_eq : bc ^ 2 = 2 * ε := by
        have : (2 / (3 * (c + 1))) * (2 * ε - bc ^ 2) = 0 := by
          linarith only [heq_c2, h1_nn, h2_nn, h3_nn]
        have hpos : (0 : ℝ) < 2 / (3 * (c + 1)) := by positivity
        nlinarith only [this, hpos]
      have hbb_eq : bb = bc / (c + 1) := by
        have : (c + 1) * (bb - bc / (c + 1)) ^ 2 = 0 := by
          linarith only [heq_c2, h1_nn, h2_nn, h3_nn]
        have := (mul_eq_zero.mp this).resolve_left hc1_pos.ne'
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
      have hbc_pos : 0 < bc := by
        have hbc_nn : 0 ≤ bc := Real.sqrt_nonneg _
        nlinarith only [hbc_nn, hbc_eq, hε]
      have hbb_lt : bb < bc := by
        rw [hbb_eq]
        exact div_lt_self hbc_pos (by linarith only [hc_gt])
      have hdb_lt : db < ε := by
        have hbb_nn : 0 ≤ bb := Real.sqrt_nonneg _
        nlinarith only [hbb_nn, hbb_lt, hbb_sq, hbc_eq]
      have haa_eq : slackA ε da = 0 := by simp [slackA, hda_eq]
      have hab_pos : 0 < slackA ε db := Real.sqrt_pos.mpr (by linarith only [hdb_lt])
      have : (slackA ε da + slackA ε db) ^ 2 < 2 * (2 * ε - da - db) := by
        rw [haa_eq, zero_add, slackA_sq hdb_hi, hda_eq]
        linarith only [hdb_lt]
      linarith only [this, hka_am, hka_eq]
    -- Helper: corner (0, P₂, Q) and (P₁, 0, Q) and (0, 0, Q) are strictly below (c*R)^2
    have hP₁_eq : k₁ = P₁ := by
      have hv2 := case2_ineq hd₁_hi hd₂_lo hd₃_lo hd₃_hi
      have hv3 : P₂ + Q ≤ c * R := by
        have := case2_ineq hd₁_hi hd₃_lo hd₂_lo hd₂_hi; linarith
      have hQ_nn : 0 ≤ Q := sq_nonneg _
      have hv1_sq : areaSq4 P₁ P₂ (-Q) ≤ (c * R) ^ 2 := by
        have hid := case1_exact_identity ε d₁ (slackB ε d₂) (slackB ε d₃)
        dsimp only at hid
        have hd₂_eq : slackB ε d₂ ^ 2 - ε = d₂ := by linarith only [slackB_sq hd₂_lo]
        have hd₃_eq : slackB ε d₃ ^ 2 - ε = d₃ := by linarith only [slackB_sq hd₃_lo]
        rw [hd₂_eq, hd₃_eq] at hid
        have hcR2 : (c * R) ^ 2 = (4 / 3 : ℝ) * R ^ 2 := by rw [mul_pow, hc_sq]
        have hsq_nn : 0 ≤ (4 / 3 : ℝ) * (2 * (ε - d₁ - (d₂ + d₃)) +
          (3 / 2 : ℝ) * (slackB ε d₂ - slackB ε d₃) ^ 2) ^ 2 := by positivity
        linarith only [hid, hcR2, hsq_nn]
      -- k₁ cannot be strictly inside (0, P₁)
      have hk₁_bdry : k₁ = 0 ∨ k₁ = P₁ := by
        by_contra hnot
        push Not at hnot
        have h0lt : 0 < k₁ := lt_of_le_of_ne hk₁_nonneg (Ne.symm hnot.1)
        have hltP : k₁ < P₁ := lt_of_le_of_ne hk₁P hnot.2
        have hq := quad_lt_max_endpoints (a := 1) (b := 2 * Q - 2 * k₂)
          (c := k₂ ^ 2 + Q ^ 2 + 2 * Q * k₂) (M := P₁) (x := k₁) (by norm_num) h0lt hltP
        have hq' : areaSq4 k₁ k₂ (-Q) < max (areaSq4 0 k₂ (-Q)) (areaSq4 P₁ k₂ (-Q)) := by
          convert hq using 1 <;> unfold areaSq4 <;> ring
        have h0k₂ : areaSq4 0 k₂ (-Q) ≤ (c * R) ^ 2 := by
          have hqq := quad_le_max_endpoints (a := 1) (b := 2 * Q)
            (c := Q ^ 2) (M := P₂) (x := k₂) (by norm_num) hk₂_nonneg hk₂P
          have hqq' : areaSq4 0 k₂ (-Q) ≤ max (Q ^ 2) ((P₂ + Q) ^ 2) := by
            convert hqq using 1 <;> (try unfold areaSq4) <;> ring
          have h0 : Q ^ 2 ≤ (c * R) ^ 2 := by
            have : Q ≤ c * R := by linarith only [hv2, hk₁_nonneg, hk₁P]
            nlinarith only [this, hQ_nn]
          have h1 : (P₂ + Q) ^ 2 ≤ (c * R) ^ 2 := by
            nlinarith only [hv3, hQ_nn, hk₂_nonneg, hk₂P]
          exact le_trans hqq' (max_le h0 h1)
        have hPk₂ : areaSq4 P₁ k₂ (-Q) ≤ (c * R) ^ 2 := by
          have hqq := quad_le_max_endpoints (a := 1) (b := 2 * Q - 2 * P₁)
            (c := P₁ ^ 2 + Q ^ 2 + 2 * Q * P₁) (M := P₂) (x := k₂) (by norm_num) hk₂_nonneg hk₂P
          have hqq' : areaSq4 P₁ k₂ (-Q) ≤ max ((P₁ + Q) ^ 2) (areaSq4 P₁ P₂ (-Q)) := by
            convert hqq using 1 <;> unfold areaSq4 <;> ring
          have h1 : (P₁ + Q) ^ 2 ≤ (c * R) ^ 2 := by
            nlinarith only [hv2, hQ_nn, hk₁_nonneg, hk₁P]
          exact le_trans hqq' (max_le h1 hv1_sq)
        rw [hk₃_eq] at h4A_eq
        linarith only [hq', h4A_eq, max_le h0k₂ hPk₂]
      rcases hk₁_bdry with hk₁_0 | hk₁_eq
      · -- k₁ = 0: check k₂ = 0 or k₂ = P₂
        have hk₂_bdry : k₂ = 0 ∨ k₂ = P₂ := by
          by_contra hnot
          push Not at hnot
          have hq := quad_lt_max_endpoints (a := 1) (b := 2 * Q)
            (c := Q ^ 2) (M := P₂) (x := k₂) (by norm_num)
            (lt_of_le_of_ne hk₂_nonneg (Ne.symm hnot.1)) (lt_of_le_of_ne hk₂P hnot.2)
          have hq' : areaSq4 0 k₂ (-Q) < max (Q ^ 2) ((P₂ + Q) ^ 2) := by
            convert hq using 1 <;> (try unfold areaSq4) <;> ring
          rw [hk₁_0, hk₃_eq] at h4A_eq
          have h0 : Q ^ 2 ≤ (c * R) ^ 2 := by
            have : Q ≤ c * R := by linarith only [hv2, hk₁_nonneg, hk₁P]
            nlinarith only [this, hQ_nn]
          have h1 : (P₂ + Q) ^ 2 ≤ (c * R) ^ 2 := by
            nlinarith only [hv3, hQ_nn, hk₂_nonneg, hk₂P]
          linarith only [hq', h4A_eq, max_le h0 h1]
        rcases hk₂_bdry with hk₂_0 | hk₂_eq
        · -- (0, 0, Q): Q = c*R forces P₁ = 0 and P₂ = 0, contradicting case2_strict
          rw [hk₁_0, hk₂_0, hk₃_eq] at h4A_eq
          have hQ_eq : Q = c * R := by
            have ha : areaSq4 0 0 (-Q) = Q ^ 2 := by unfold areaSq4; ring
            rw [ha] at h4A_eq
            have hcR_nn : 0 ≤ c * R := by linarith only [hv2, hQ_nn, hk₁_nonneg, hk₁P]
            nlinarith only [h4A_eq, hQ_nn, hcR_nn]
          have hP₁_0 : P₁ = 0 := by linarith only [hv2, hQ_eq, hk₁_nonneg, hk₁P]
          have hlt := case2_strict hd₁_hi hd₂_lo hd₂_hi hd₃_lo hd₃_hi hk₁_am (by linarith only [hk₁_0, hP₁_0])
          linarith only [hlt, hP₁_0, hQ_eq]
        · -- (0, P₂, Q): contradicts case2_strict
          rw [hk₁_0, hk₂_eq, hk₃_eq] at h4A_eq
          have hP₂Q_eq : P₂ + Q = c * R := by
            have ha : areaSq4 0 P₂ (-Q) = (P₂ + Q) ^ 2 := by unfold areaSq4; ring
            rw [ha] at h4A_eq
            have hcR_nn : 0 ≤ c * R := by linarith only [hv3, hQ_nn, hk₂_nonneg, hk₂P]
            nlinarith only [h4A_eq, hQ_nn, hk₂_nonneg, hk₂P, hcR_nn]
          have hlt := case2_strict hd₁_hi hd₃_lo hd₃_hi hd₂_lo hd₂_hi hk₂_am hk₂_eq
          linarith only [hlt, hP₂Q_eq]
      · exact hk₁_eq
    have hP₂_eq : k₂ = P₂ := by
      have hv2 := case2_ineq hd₁_hi hd₂_lo hd₃_lo hd₃_hi
      have hQ_nn : 0 ≤ Q := sq_nonneg _
      have hv1_sq : areaSq4 P₁ P₂ (-Q) ≤ (c * R) ^ 2 := by
        have hid := case1_exact_identity ε d₁ (slackB ε d₂) (slackB ε d₃)
        dsimp only at hid
        have hd₂_eq : slackB ε d₂ ^ 2 - ε = d₂ := by linarith only [slackB_sq hd₂_lo]
        have hd₃_eq : slackB ε d₃ ^ 2 - ε = d₃ := by linarith only [slackB_sq hd₃_lo]
        rw [hd₂_eq, hd₃_eq] at hid
        have hcR2 : (c * R) ^ 2 = (4 / 3 : ℝ) * R ^ 2 := by rw [mul_pow, hc_sq]
        have hsq_nn : 0 ≤ (4 / 3 : ℝ) * (2 * (ε - d₁ - (d₂ + d₃)) +
          (3 / 2 : ℝ) * (slackB ε d₂ - slackB ε d₃) ^ 2) ^ 2 := by positivity
        linarith only [hid, hcR2, hsq_nn]
      have hk₂_bdry : k₂ = 0 ∨ k₂ = P₂ := by
        by_contra hnot
        push Not at hnot
        have hq := quad_lt_max_endpoints (a := 1) (b := 2 * Q - 2 * P₁)
          (c := P₁ ^ 2 + Q ^ 2 + 2 * Q * P₁) (M := P₂) (x := k₂) (by norm_num)
          (lt_of_le_of_ne hk₂_nonneg (Ne.symm hnot.1)) (lt_of_le_of_ne hk₂P hnot.2)
        have hq' : areaSq4 P₁ k₂ (-Q) < max ((P₁ + Q) ^ 2) (areaSq4 P₁ P₂ (-Q)) := by
          convert hq using 1 <;> unfold areaSq4 <;> ring
        rw [hP₁_eq, hk₃_eq] at h4A_eq
        have h1 : (P₁ + Q) ^ 2 ≤ (c * R) ^ 2 := by
          nlinarith only [hv2, hQ_nn, hk₁_nonneg, hk₁P]
        linarith only [hq', h4A_eq, max_le h1 hv1_sq]
      rcases hk₂_bdry with hk₂_0 | hk₂_eq
      · rw [hP₁_eq, hk₂_0, hk₃_eq] at h4A_eq
        have hP₁Q_eq : P₁ + Q = c * R := by
          have ha : areaSq4 P₁ 0 (-Q) = (P₁ + Q) ^ 2 := by unfold areaSq4; ring
          rw [ha] at h4A_eq
          have hcR_nn : 0 ≤ c * R := by linarith only [hv2, hQ_nn, hk₁_nonneg, hk₁P]
          nlinarith only [h4A_eq, hQ_nn, hk₁_nonneg, hk₁P, hcR_nn]
        have hlt := case2_strict hd₁_hi hd₂_lo hd₂_hi hd₃_lo hd₃_hi hk₁_am hP₁_eq
        linarith only [hlt, hP₁Q_eq]
      · exact hk₂_eq
    -- Now (k₁, k₂, k₃) = (P₁, P₂, -Q): extract AM-GM equality and case (1) square = 0
    have ham1_eq : (slackA ε d₁ + slackA ε d₂) ^ 2 =
        2 * (slackA ε d₁ ^ 2 + slackA ε d₂ ^ 2) := by
      have h1 := am_gm_sq (slackA ε d₁) (slackA ε d₂)
      rw [slackA_sq hd₁_hi, slackA_sq hd₂_hi] at h1 ⊢
      linarith
    have ham2_eq : (slackA ε d₁ + slackA ε d₃) ^ 2 =
        2 * (slackA ε d₁ ^ 2 + slackA ε d₃ ^ 2) := by
      have h2 := am_gm_sq (slackA ε d₁) (slackA ε d₃)
      rw [slackA_sq hd₁_hi, slackA_sq hd₃_hi] at h2 ⊢
      linarith
    have ha12 : slackA ε d₁ = slackA ε d₂ := (am_gm_sq_eq_iff _ _).mp ham1_eq
    have ha13 : slackA ε d₁ = slackA ε d₃ := (am_gm_sq_eq_iff _ _).mp ham2_eq
    have hd12 : d₁ = d₂ := by
      have := congrArg (fun x => x ^ 2) ha12
      simp only [slackA_sq hd₁_hi, slackA_sq hd₂_hi] at this
      linarith
    have hd13 : d₁ = d₃ := by
      have := congrArg (fun x => x ^ 2) ha13
      simp only [slackA_sq hd₁_hi, slackA_sq hd₃_hi] at this
      linarith
    have hid := case1_exact_identity ε d₁ (slackB ε d₂) (slackB ε d₃)
    dsimp only at hid
    have hd₂_eq : slackB ε d₂ ^ 2 - ε = d₂ := by linarith [slackB_sq hd₂_lo]
    have hd₃_eq : slackB ε d₃ ^ 2 - ε = d₃ := by linarith [slackB_sq hd₃_lo]
    rw [hd₂_eq, hd₃_eq] at hid
    rw [hP₁_eq, hP₂_eq, hk₃_eq] at h4A_eq
    have hsq_eq : (4 / 3 : ℝ) * R ^ 2 - areaSq4 P₁ P₂ (-Q) = 0 := by
      have : (c * R) ^ 2 = (4 / 3 : ℝ) * R ^ 2 := by rw [mul_pow, hc_sq]
      linarith
    rw [hsq_eq] at hid
    have hu_eq : ε - d₁ - (d₂ + d₃) = 0 := by
      have hb23 : slackB ε d₂ = slackB ε d₃ := by rw [← hd12, ← hd13]
      rw [hb23, sub_self] at hid
      have : (2 * (ε - d₁ - (d₂ + d₃))) ^ 2 = 0 := by linarith
      have := sq_eq_zero_iff.mp this
      linarith
    have hd₁_val : d₁ = ε / 3 := by linarith
    have hd₂_val : d₂ = ε / 3 := by linarith
    have hd₃_val : d₃ = ε / 3 := by linarith
    refine ⟨hd₁_val, hd₂_val, hd₃_val, ?_, ?_, ?_⟩
    · rw [hP₁_eq]; show 2 * (2 * ε - d₁ - d₂) = 8 * ε / 3; linarith
    · rw [hP₂_eq]; show 2 * (2 * ε - d₁ - d₃) = 8 * ε / 3; linarith
    · rw [hk₃_eq]
      show -((slackB ε d₂ + slackB ε d₃) ^ 2) = -16 * ε / 3
      rw [hd₂_val, hd₃_val]
      have : slackB ε (ε / 3) + slackB ε (ε / 3) = 2 * slackB ε (ε / 3) := by ring
      rw [this, mul_pow, slackB_sq (by linarith)]
      ring
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have h4 : areaSq4 (8 * ε / 3) (8 * ε / 3) (-16 * ε / 3) = 256 * ε ^ 2 / 3 := by
      unfold areaSq4; ring
    rw [h4] at hA_sq
    have hrhs_sq : ((8 * ε - 2 * (ε / 3) + ε / 3 + ε / 3) / Real.sqrt 3) ^ 2 =
        64 * ε ^ 2 / 3 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
    have hrhs_nn : 0 ≤ (8 * ε - 2 * (ε / 3) + ε / 3 + ε / 3) / Real.sqrt 3 := by
      apply div_nonneg (by linarith) (Real.sqrt_nonneg _)
    nlinarith only [hA_sq, hrhs_sq, hA_nonneg, hrhs_nn]

/-- Concrete equality witness for Proposition 2:
`d₁ = d₂ = d₃ = ε/3`, `k₁₂ = k₁₃ = 8ε/3`, `k₂₃ = -16ε/3`, `A = 8ε/√3`. -/
theorem prop2_equality_witness {ε : ℝ} (hε : 0 < ε) :
    let d := ε / 3
    let k₁ := 8 * ε / 3
    let k₂ := 8 * ε / 3
    let k₃ := -16 * ε / 3
    let A := 8 * ε / Real.sqrt 3
    (-ε ≤ d ∧ d ≤ ε) ∧
    (0 ≤ k₁ ∧ 0 ≤ k₂ ∧ k₃ ≤ 0) ∧
    EdgeBoundPos ε d d k₁ ∧
    EdgeBoundPos ε d d k₂ ∧
    EdgeBoundNeg ε d d k₃ ∧
    (0 ≤ A ∧ 4 * A ^ 2 = areaSq4 k₁ k₂ k₃) ∧
    A = (8 * ε - 2 * d + d + d) / Real.sqrt 3 := by
  dsimp only
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩, ?_, ?_, ?_, ?_, ?_⟩
  · unfold EdgeBoundPos
    have : slackA ε (ε / 3) + slackA ε (ε / 3) = 2 * slackA ε (ε / 3) := by ring
    rw [this, mul_pow, slackA_sq (by linarith)]; linarith
  · unfold EdgeBoundPos
    have : slackA ε (ε / 3) + slackA ε (ε / 3) = 2 * slackA ε (ε / 3) := by ring
    rw [this, mul_pow, slackA_sq (by linarith)]; linarith
  · unfold EdgeBoundNeg
    have : slackB ε (ε / 3) + slackB ε (ε / 3) = 2 * slackB ε (ε / 3) := by ring
    rw [this, mul_pow, slackB_sq (by linarith)]; linarith
  · constructor
    · exact div_nonneg (by linarith) (Real.sqrt_nonneg _)
    · rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      unfold areaSq4; ring
  · ring

/-! ### Corollary 1: constant deviation, arbitrary edge-sign pattern -/

private theorem four_eps_le_target {ε : ℝ} (hε : 0 < ε) :
    4 * ε ≤ 8 * ε / Real.sqrt 3 := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_le : Real.sqrt 3 ≤ 2 := by
    have : Real.sqrt 3 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
    norm_num at this; exact this
  rw [le_div_iff₀ hs3_pos]
  nlinarith

/-- Box bound for `+++` triangles: on `[0, M]^3`, `areaSq4 k₁ k₂ k₃ ≤ M^2`. -/
private theorem areaSq4_pos_box_le {k₁ k₂ k₃ M : ℝ}
    (hk₁0 : 0 ≤ k₁) (hk₁M : k₁ ≤ M)
    (hk₂0 : 0 ≤ k₂) (hk₂M : k₂ ≤ M)
    (hk₃0 : 0 ≤ k₃) (hk₃M : k₃ ≤ M) :
    areaSq4 k₁ k₂ k₃ ≤ M ^ 2 := by
  have hM : 0 ≤ M := le_trans hk₁0 hk₁M
  -- Step 1: maximize in k₃ over [0, M]
  have h3 : areaSq4 k₁ k₂ k₃ ≤ max (areaSq4 k₁ k₂ 0) (areaSq4 k₁ k₂ M) := by
    have hq := quad_le_max_endpoints (a := 1) (b := -2 * (k₁ + k₂))
      (c := (k₁ + k₂) ^ 2 - 4 * k₁ * k₂) (M := M) (x := k₃) (by norm_num) hk₃0 hk₃M
    convert hq using 1 <;> unfold areaSq4 <;> ring
  -- At k₃ = 0: (k₁ - k₂)^2 ≤ M^2
  have h3_0 : areaSq4 k₁ k₂ 0 ≤ M ^ 2 := by
    unfold areaSq4; nlinarith
  -- At k₃ = M: convex in k₁ and k₂; corners (0,0,M),(M,0,M),(0,M,M),(M,M,M) give ≤ M^2
  have h3_M : areaSq4 k₁ k₂ M ≤ M ^ 2 := by
    have h1 := quad_le_max_endpoints (a := 1) (b := -2 * k₂ - 2 * M)
      (c := (k₂ - M) ^ 2) (M := M) (x := k₁) (by norm_num) hk₁0 hk₁M
    have h1' : areaSq4 k₁ k₂ M ≤ max (areaSq4 0 k₂ M) (areaSq4 M k₂ M) := by
      convert h1 using 1 <;> unfold areaSq4 <;> ring
    have ha : areaSq4 0 k₂ M ≤ M ^ 2 := by unfold areaSq4; nlinarith
    have hb : areaSq4 M k₂ M ≤ M ^ 2 := by unfold areaSq4; nlinarith
    exact le_trans h1' (max_le ha hb)
  exact le_trans h3 (max_le h3_0 h3_M)

/-- Corollary 1: for constant vertex deviation `Δ ∈ [-ε, ε]` and arbitrary
edge-sign pattern, `Area(T) ≤ 8 * ε / √3`. -/
theorem corollary1_const_dev {ε Δ k₁ k₂ k₃ A : ℝ}
    (hε : 0 < ε) (hΔ_lo : -ε ≤ Δ) (hΔ_hi : Δ ≤ ε)
    (hb₁ : EdgeBound ε Δ Δ k₁)
    (hb₂ : EdgeBound ε Δ Δ k₂)
    (hb₃ : EdgeBound ε Δ Δ k₃)
    (hA_nonneg : 0 ≤ A)
    (hA_sq : 4 * A ^ 2 = areaSq4 k₁ k₂ k₃) :
    A ≤ 8 * ε / Real.sqrt 3 := by
  have hMp : (slackA ε Δ + slackA ε Δ) ^ 2 = 4 * (ε - Δ) := by
    have : slackA ε Δ + slackA ε Δ = 2 * slackA ε Δ := by ring
    rw [this, mul_pow, slackA_sq hΔ_hi]; ring
  have hMn : (slackB ε Δ + slackB ε Δ) ^ 2 = 4 * (ε + Δ) := by
    have : slackB ε Δ + slackB ε Δ = 2 * slackB ε Δ := by ring
    rw [this, mul_pow, slackB_sq hΔ_lo]; ring
  have hbound_zero : ∀ x y : ℝ, EdgeBound ε Δ Δ x → EdgeBound ε Δ Δ y →
      (x - y) ^ 2 ≤ (8 * ε) ^ 2 := by
    intro x y hx hy
    have hx_hi : x ≤ 4 * (ε - Δ) := by
      rcases le_or_gt x 0 with h | h
      · linarith
      · rw [← hMp]; exact hx.1 h
    have hx_lo : -4 * (ε + Δ) ≤ x := by
      rcases le_or_gt 0 x with h | h
      · linarith
      · have hneg : -x ≤ (slackB ε Δ + slackB ε Δ) ^ 2 := hx.2 h
        linarith [hneg, hMn]
    have hy_hi : y ≤ 4 * (ε - Δ) := by
      rcases le_or_gt y 0 with h | h
      · linarith
      · rw [← hMp]; exact hy.1 h
    have hy_lo : -4 * (ε + Δ) ≤ y := by
      rcases le_or_gt 0 y with h | h
      · linarith
      · have hneg : -y ≤ (slackB ε Δ + slackB ε Δ) ^ 2 := hy.2 h
        linarith [hneg, hMn]
    nlinarith
  have hzero_case : ∀ x y : ℝ, EdgeBound ε Δ Δ x → EdgeBound ε Δ Δ y →
      4 * A ^ 2 = (x - y) ^ 2 → A ≤ 8 * ε / Real.sqrt 3 := by
    intro x y hx hy hsq
    have := hbound_zero x y hx hy
    have h4A : A ≤ 4 * ε := by nlinarith
    exact le_trans h4A (four_eps_le_target hε)
  -- Case split on signs of k₁, k₂, k₃
  rcases lt_trichotomy k₁ 0 with hk₁n | rfl | hk₁p
  · rcases lt_trichotomy k₂ 0 with hk₂n | rfl | hk₂p
    · rcases lt_trichotomy k₃ 0 with hk₃n | rfl | hk₃p
      · -- (---)
        have h := areaSq4_pos_box_le (k₁ := -k₁) (k₂ := -k₂) (k₃ := -k₃) (M := 4 * (ε + Δ))
          (by linarith) (by rw [← hMn]; exact hb₁.2 hk₁n)
          (by linarith) (by rw [← hMn]; exact hb₂.2 hk₂n)
          (by linarith) (by rw [← hMn]; exact hb₃.2 hk₃n)
        rw [areaSq4_neg, ← hA_sq] at h
        exact le_trans (by nlinarith) (four_eps_le_target hε)
      · exact hzero_case k₁ k₂ hb₁ hb₂ (by rw [hA_sq]; unfold areaSq4; ring)
      · -- (--+)
        have h := prop2_minus_minus_plus hε hΔ_lo hΔ_hi hΔ_lo hΔ_hi hΔ_lo hΔ_hi
          hk₁n.le hk₂n.le hk₃p.le (hb₁.2 hk₁n) (hb₂.2 hk₂n) (hb₃.1 hk₃p) hA_nonneg hA_sq
        convert h using 1; ring
    · exact hzero_case k₁ k₃ hb₁ hb₃ (by rw [hA_sq]; unfold areaSq4; ring)
    · rcases lt_trichotomy k₃ 0 with hk₃n | rfl | hk₃p
      · -- (-+-)
        have h := prop2_minus_minus_plus (k₁ := k₁) (k₂ := k₃) (k₃ := k₂) hε
          hΔ_lo hΔ_hi hΔ_lo hΔ_hi hΔ_lo hΔ_hi hk₁n.le hk₃n.le hk₂p.le
          (hb₁.2 hk₁n) (hb₃.2 hk₃n) (hb₂.1 hk₂p) hA_nonneg
          (by rw [hA_sq]; unfold areaSq4; ring)
        convert h using 1; ring
      · exact hzero_case k₁ k₂ hb₁ hb₂ (by rw [hA_sq]; unfold areaSq4; ring)
      · -- (-++)
        have h := prop2_plus_plus_minus (k₁ := k₂) (k₂ := k₃) (k₃ := k₁) hε
          hΔ_lo hΔ_hi hΔ_lo hΔ_hi hΔ_lo hΔ_hi hk₂p.le hk₃p.le hk₁n.le
          (hb₂.1 hk₂p) (hb₃.1 hk₃p) (hb₁.2 hk₁n) hA_nonneg
          (by rw [hA_sq]; unfold areaSq4; ring)
        convert h using 1; ring
  · exact hzero_case k₂ k₃ hb₂ hb₃ (by rw [hA_sq]; unfold areaSq4; ring)
  · rcases lt_trichotomy k₂ 0 with hk₂n | rfl | hk₂p
    · rcases lt_trichotomy k₃ 0 with hk₃n | rfl | hk₃p
      · -- (+--)
        have h := prop2_minus_minus_plus (k₁ := k₂) (k₂ := k₃) (k₃ := k₁) hε
          hΔ_lo hΔ_hi hΔ_lo hΔ_hi hΔ_lo hΔ_hi hk₂n.le hk₃n.le hk₁p.le
          (hb₂.2 hk₂n) (hb₃.2 hk₃n) (hb₁.1 hk₁p) hA_nonneg
          (by rw [hA_sq]; unfold areaSq4; ring)
        convert h using 1; ring
      · exact hzero_case k₁ k₂ hb₁ hb₂ (by rw [hA_sq]; unfold areaSq4; ring)
      · -- (+-+)
        have h := prop2_plus_plus_minus (k₁ := k₁) (k₂ := k₃) (k₃ := k₂) hε
          hΔ_lo hΔ_hi hΔ_lo hΔ_hi hΔ_lo hΔ_hi hk₁p.le hk₃p.le hk₂n.le
          (hb₁.1 hk₁p) (hb₃.1 hk₃p) (hb₂.2 hk₂n) hA_nonneg
          (by rw [hA_sq]; unfold areaSq4; ring)
        convert h using 1; ring
    · exact hzero_case k₁ k₃ hb₁ hb₃ (by rw [hA_sq]; unfold areaSq4; ring)
    · rcases lt_trichotomy k₃ 0 with hk₃n | rfl | hk₃p
      · -- (++-)
        have h := prop2_plus_plus_minus hε hΔ_lo hΔ_hi hΔ_lo hΔ_hi hΔ_lo hΔ_hi
          hk₁p.le hk₂p.le hk₃n.le (hb₁.1 hk₁p) (hb₂.1 hk₂p) (hb₃.2 hk₃n) hA_nonneg hA_sq
        convert h using 1; ring
      · exact hzero_case k₁ k₂ hb₁ hb₂ (by rw [hA_sq]; unfold areaSq4; ring)
      · -- (+++)
        have h := areaSq4_pos_box_le (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (M := 4 * (ε - Δ))
          hk₁p.le (by rw [← hMp]; exact hb₁.1 hk₁p)
          hk₂p.le (by rw [← hMp]; exact hb₂.1 hk₂p)
          hk₃p.le (by rw [← hMp]; exact hb₃.1 hk₃p)
        rw [← hA_sq] at h
        exact le_trans (by nlinarith) (four_eps_le_target hε)

/-! ### Remark 6.1 (Proposition 1): LHH sign forcing and quadrant contradiction -/

/-- Separate-convexity box bound for `areaSq4` on `[a₁, b₁] × [a₂, b₂] × [a₃, b₃]`. -/
private theorem areaSq4_box_le_const {k₁ k₂ k₃ a₁ b₁ a₂ b₂ a₃ b₃ C : ℝ}
    (h1 : a₁ ≤ k₁ ∧ k₁ ≤ b₁) (h2 : a₂ ≤ k₂ ∧ k₂ ≤ b₂) (h3 : a₃ ≤ k₃ ∧ k₃ ≤ b₃)
    (c000 : areaSq4 a₁ a₂ a₃ ≤ C) (c001 : areaSq4 a₁ a₂ b₃ ≤ C)
    (c010 : areaSq4 a₁ b₂ a₃ ≤ C) (c011 : areaSq4 a₁ b₂ b₃ ≤ C)
    (c100 : areaSq4 b₁ a₂ a₃ ≤ C) (c101 : areaSq4 b₁ a₂ b₃ ≤ C)
    (c110 : areaSq4 b₁ b₂ a₃ ≤ C) (c111 : areaSq4 b₁ b₂ b₃ ≤ C) :
    areaSq4 k₁ k₂ k₃ ≤ C := by
  have step : ∀ {x y z u v : ℝ}, u ≤ x → x ≤ v →
      areaSq4 u y z ≤ C → areaSq4 v y z ≤ C → areaSq4 x y z ≤ C := by
    intro x y z u v hux hxv hu hv
    have hq := quad_le_max_endpoints (a := 1) (b := 2 * u - 2 * y - 2 * z)
      (c := (u + y - z) ^ 2 - 4 * u * y) (M := v - u) (x := x - u)
      (by norm_num) (by linarith) (by linarith)
    have hq' : areaSq4 x y z ≤ max (areaSq4 u y z) (areaSq4 v y z) := by
      convert hq using 1 <;> unfold areaSq4 <;> ring
    exact le_trans hq' (max_le hu hv)
  have step2 : ∀ {x y z u v : ℝ}, u ≤ y → y ≤ v →
      areaSq4 x u z ≤ C → areaSq4 x v z ≤ C → areaSq4 x y z ≤ C := by
    intro x y z u v huy hyv hu hv
    rw [← areaSq4_swap12]
    exact step huy hyv (by rwa [areaSq4_swap12]) (by rwa [areaSq4_swap12])
  have step3 : ∀ {x y z u v : ℝ}, u ≤ z → z ≤ v →
      areaSq4 x y u ≤ C → areaSq4 x y v ≤ C → areaSq4 x y z ≤ C := by
    intro x y z u v huz hzv hu hv
    rw [← areaSq4_cycle]
    exact step huz hzv (by rwa [areaSq4_cycle]) (by rwa [areaSq4_cycle])
  apply step h1.1 h1.2
  · apply step2 h2.1 h2.2
    · exact step3 h3.1 h3.2 c000 c001
    · exact step3 h3.1 h3.2 c010 c011
  · apply step2 h2.1 h2.2
    · exact step3 h3.1 h3.2 c100 c101
    · exact step3 h3.1 h3.2 c110 c111

/-- For `ε = 1`, every LHH triangle (`d₁ = -1, d₂ = d₃ = 7/9`) attaining the
optimal general area `A_gen* = 32√3/9` satisfies `k₁₂ > 0`, `k₁₃ > 0`, `k₂₃ < 0`. -/
theorem lhh_sign_forced {k₁ k₂ k₃ : ℝ}
    (hb₁ : EdgeBound 1 (-1) (7 / 9) k₁)
    (hb₂ : EdgeBound 1 (-1) (7 / 9) k₂)
    (hb₃ : EdgeBound 1 (7 / 9) (7 / 9) k₃)
    (hopt : areaSq4 k₁ k₂ k₃ = 4 * (32 * Real.sqrt 3 / 9) ^ 2) :
    0 < k₁ ∧ 0 < k₂ ∧ k₃ < 0 := by
  have hopt_val : areaSq4 k₁ k₂ k₃ = 4096 / 27 := by
    rw [hopt, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have ha12_sq : (slackA 1 (-1) + slackA 1 (7 / 9)) ^ 2 = 32 / 9 := by
    have h1 : slackA 1 (-1) = Real.sqrt 2 := by norm_num [slackA]
    have h2 : slackA 1 (7 / 9) = Real.sqrt 2 / 3 := by
      have : (1 : ℝ) - 7 / 9 = 2 / 9 := by norm_num
      rw [slackA, this, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h1, h2]
    have : Real.sqrt 2 + Real.sqrt 2 / 3 = (4 / 3) * Real.sqrt 2 := by ring
    rw [this, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hb12_sq : (slackB 1 (-1) + slackB 1 (7 / 9)) ^ 2 = 16 / 9 := by
    have h1 : slackB 1 (-1) = 0 := by norm_num [slackB]
    have h2 : slackB 1 (7 / 9) = 4 / 3 := by
      have : (1 : ℝ) + 7 / 9 = (4 / 3) ^ 2 := by norm_num
      rw [slackB, this, Real.sqrt_sq (by norm_num)]
    rw [h1, h2]; norm_num
  have ha23_sq : (slackA 1 (7 / 9) + slackA 1 (7 / 9)) ^ 2 = 8 / 9 := by
    have h2 : slackA 1 (7 / 9) = Real.sqrt 2 / 3 := by
      have : (1 : ℝ) - 7 / 9 = 2 / 9 := by norm_num
      rw [slackA, this, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h2]
    have : Real.sqrt 2 / 3 + Real.sqrt 2 / 3 = (2 / 3) * Real.sqrt 2 := by ring
    rw [this, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hb23_sq : (slackB 1 (7 / 9) + slackB 1 (7 / 9)) ^ 2 = 64 / 9 := by
    have h2 : slackB 1 (7 / 9) = 4 / 3 := by
      have : (1 : ℝ) + 7 / 9 = (4 / 3) ^ 2 := by norm_num
      rw [slackB, this, Real.sqrt_sq (by norm_num)]
    rw [h2]; norm_num
  have hk₁_lo : -16 / 9 ≤ k₁ := by
    rcases le_or_gt 0 k₁ with h | h
    · linarith
    · have hb : -k₁ ≤ (slackB 1 (-1) + slackB 1 (7 / 9)) ^ 2 := hb₁.2 h
      linarith [hb, hb12_sq]
  have hk₁_hi : k₁ ≤ 32 / 9 := by
    rcases le_or_gt k₁ 0 with h | h
    · linarith
    · have hb : k₁ ≤ (slackA 1 (-1) + slackA 1 (7 / 9)) ^ 2 := hb₁.1 h
      linarith [hb, ha12_sq]
  have hk₂_lo : -16 / 9 ≤ k₂ := by
    rcases le_or_gt 0 k₂ with h | h
    · linarith
    · have hb : -k₂ ≤ (slackB 1 (-1) + slackB 1 (7 / 9)) ^ 2 := hb₂.2 h
      linarith [hb, hb12_sq]
  have hk₂_hi : k₂ ≤ 32 / 9 := by
    rcases le_or_gt k₂ 0 with h | h
    · linarith
    · have hb : k₂ ≤ (slackA 1 (-1) + slackA 1 (7 / 9)) ^ 2 := hb₂.1 h
      linarith [hb, ha12_sq]
  have hk₃_lo : -64 / 9 ≤ k₃ := by
    rcases le_or_gt 0 k₃ with h | h
    · linarith
    · have hb : -k₃ ≤ (slackB 1 (7 / 9) + slackB 1 (7 / 9)) ^ 2 := hb₃.2 h
      linarith [hb, hb23_sq]
  have hk₃_hi : k₃ ≤ 8 / 9 := by
    rcases le_or_gt k₃ 0 with h | h
    · linarith
    · have hb : k₃ ≤ (slackA 1 (7 / 9) + slackA 1 (7 / 9)) ^ 2 := hb₃.1 h
      linarith [hb, ha23_sq]
  refine ⟨?_, ?_, ?_⟩
  · by_contra hnot; push Not at hnot
    have hle := areaSq4_box_le_const (C := 1024 / 9)
      ⟨hk₁_lo, hnot⟩ ⟨hk₂_lo, hk₂_hi⟩ ⟨hk₃_lo, hk₃_hi⟩
      (by unfold areaSq4; norm_num) (by unfold areaSq4; norm_num)
      (by unfold areaSq4; norm_num) (by unfold areaSq4; norm_num)
      (by unfold areaSq4; norm_num) (by unfold areaSq4; norm_num)
      (by unfold areaSq4; norm_num) (by unfold areaSq4; norm_num)
    linarith
  · by_contra hnot; push Not at hnot
    have hle := areaSq4_box_le_const (C := 1024 / 9)
      ⟨hk₁_lo, hk₁_hi⟩ ⟨hk₂_lo, hnot⟩ ⟨hk₃_lo, hk₃_hi⟩
      (by unfold areaSq4; norm_num) (by unfold areaSq4; norm_num)
      (by unfold areaSq4; norm_num) (by unfold areaSq4; norm_num)
      (by unfold areaSq4; norm_num) (by unfold areaSq4; norm_num)
      (by unfold areaSq4; norm_num) (by unfold areaSq4; norm_num)
    linarith
  · by_contra hnot; push Not at hnot
    have hle := areaSq4_box_le_const (C := 1024 / 9)
      ⟨hk₁_lo, hk₁_hi⟩ ⟨hk₂_lo, hk₂_hi⟩ ⟨hnot, hk₃_hi⟩
      (by unfold areaSq4; norm_num) (by unfold areaSq4; norm_num)
      (by unfold areaSq4; norm_num) (by unfold areaSq4; norm_num)
      (by unfold areaSq4; norm_num) (by unfold areaSq4; norm_num)
      (by unfold areaSq4; norm_num) (by unfold areaSq4; norm_num)
    linarith

/-- Two neighbors of the origin in `Q₁ ∪ Q₃` with negative connecting edge
product must lie in the same strict quadrant. -/
theorem lhh_same_quadrant {h h' : ℝ × ℝ}
    (hh : 0 < h.1 * h.2) (hh' : 0 < h'.1 * h'.2)
    (he : edgeProd h h' < 0) :
    (0 < h.1 ∧ 0 < h.2 ∧ 0 < h'.1 ∧ 0 < h'.2) ∨
      (h.1 < 0 ∧ h.2 < 0 ∧ h'.1 < 0 ∧ h'.2 < 0) := by
  unfold edgeProd at he
  rcases mul_pos_iff.mp hh with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rcases mul_pos_iff.mp hh' with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
    · exact Or.inl ⟨hx, hy, hx', hy'⟩
    · exfalso; nlinarith
  · rcases mul_pos_iff.mp hh' with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
    · exfalso; nlinarith
    · exact Or.inr ⟨hx, hy, hx', hy'⟩

/-- Remark 6.1 (cyclic-neighbor form): if a sequence of neighbors around the
origin all lie in `Q₁ ∪ Q₃` and every consecutive pair has negative edge
product, then all neighbors lie in `Q₁` or all lie in `Q₃`. -/
theorem lhh_all_neighbors_same_quadrant {n : ℕ} (hn : 0 < n) (nbr : ℕ → ℝ × ℝ)
    (hquad : ∀ i, i < n → 0 < (nbr i).1 * (nbr i).2)
    (hconn : ∀ i, i + 1 < n → edgeProd (nbr i) (nbr (i + 1)) < 0) :
    (∀ i, i < n → 0 < (nbr i).1 ∧ 0 < (nbr i).2) ∨
      (∀ i, i < n → (nbr i).1 < 0 ∧ (nbr i).2 < 0) := by
  rcases mul_pos_iff.mp (hquad 0 hn) with h0p | h0n
  · left
    intro i hi
    induction i with
    | zero => exact h0p
    | succ k ih =>
      have hk := ih (by omega)
      rcases lhh_same_quadrant (hquad k (by omega)) (hquad (k + 1) hi) (hconn k hi) with h | h
      · exact ⟨h.2.2.1, h.2.2.2⟩
      · linarith [hk.1, h.1]
  · right
    intro i hi
    induction i with
    | zero => exact h0n
    | succ k ih =>
      have hk := ih (by omega)
      rcases lhh_same_quadrant (hquad k (by omega)) (hquad (k + 1) hi) (hconn k hi) with h | h
      · linarith [hk.1, h.1]
      · exact ⟨h.2.2.1, h.2.2.2⟩

/-! ### Axiom audit -/
#print axioms det2_sq_eq_areaSq4
#print axioms case1_exact_identity
#print axioms case2_exact_identity
#print axioms prop2_plus_plus_minus
#print axioms prop2_minus_minus_plus
#print axioms prop2_plus_plus_minus_eq_iff
#print axioms prop2_equality_witness
#print axioms corollary1_const_dev
#print axioms lhh_sign_forced
#print axioms lhh_same_quadrant
#print axioms lhh_all_neighbors_same_quadrant

end BhhXy
