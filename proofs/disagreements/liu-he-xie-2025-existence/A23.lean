import Mathlib

/-!
Liu, He and Xie, "In the shadow of shadow banking: A liquidity perspective",
Theoretical Economics 20 (2025), 131-168.

Statements concerned: the sentence "there is always a unique equilibrium" (p.145), Proposition 1
(p.145) in its parts (ii) and (iii), and Proposition 3 (p.149). Definition 1 (pp.141-142) is
formalised for all parameters and utilities. For probability of being impatient 1/2, liquidation
value 1/2, R = 2, a-bar = 1/4 and U(c) = -1/c no equilibrium exists for any liquidity requirement
in (2/3, 1]. The second part (patient consumers may store at d12 = 1) is NOT the paper's
definition and is labelled so. See A23-NOTES.md.
-/

namespace A23

open Set Filter Topology

/-! ## The model, pp.136-141 -/

/- p.136: "U(·) is a twice continuously differentiable, strictly increasing, and strictly concave
function, and it satisfies Inada conditions; that is, U'(·) > 0, U''(·) < 0, U'(0) = +∞, and
U'(∞) = 0. ... we assume that the relative risk aversion is greater than 1". Consumption is
positive, so the conditions are imposed on (0, ∞). -/
structure IsUtility (U : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 U (Ioi 0)
  deriv_pos : ∀ c > 0, 0 < deriv U c
  deriv2_neg : ∀ c > 0, deriv (deriv U) c < 0
  inada_zero : Tendsto (deriv U) (𝓝[>] 0) atTop
  inada_top : Tendsto (deriv U) atTop (𝓝 0)
  rra : ∀ c > 0, 1 < -(deriv (deriv U) c) * c / deriv U c

/- pp.136-138: λ probability of being impatient, ν liquidation value (0 < ν < 1; it enters no
equation of the model), R > 1 long return, a-bar the probability that a trader meets a buyer.
a-bar is restricted to (0, 1), a sub-case of the paper's [0, 1], which only weakens the
existence statements that are refuted below. -/
structure Prim where
  lam : ℝ
  nu : ℝ
  R : ℝ
  abar : ℝ
  U : ℝ → ℝ
  lam_mem : lam ∈ Ioo (0 : ℝ) 1
  nu_mem : nu ∈ Ioo (0 : ℝ) 1
  R_gt : 1 < R
  abar_mem : abar ∈ Ioo (0 : ℝ) 1
  util : IsUtility U

/- The deposit contract (d01, d02), the bank's liquidity ratio ℓ and the fraction β of deposits
that patient consumers withdraw early. -/
structure Contract where
  d01 : ℝ
  d02 : ℝ
  ell : ℝ
  beta : ℝ

/- Problem (4), p.140: consumption of the impatient and of the patient (who consumes 0 at date 1)
when the share y is deposited. -/
noncomputable def cI (P : Prim) (c : Contract) (d12 y : ℝ) : ℝ := c.d01 * y + P.R * P.abar * (1 - y) / d12
def cP (P : Prim) (c : Contract) (y : ℝ) : ℝ := c.d02 * y + P.R * (1 - y)
noncomputable def W (P : Prim) (c : Contract) (d12 y : ℝ) : ℝ :=
  P.lam * P.U (cI P c d12 y) + (1 - P.lam) * P.U (cP P c y)

/- "A consumer chooses x to solve problem (4)": the whole problem, not a first-order condition. -/
def SolvesConsumer (P : Prim) (c : Contract) (d12 x : ℝ) : Prop :=
  x ∈ Icc (0 : ℝ) 1 ∧ ∀ y ∈ Icc (0 : ℝ) 1, W P c d12 y ≤ W P c d12 x

/- The constraints of problem (5), p.140, with liquidity requirement q (the paper's script l):
d01 ≥ 1, d02 ≥ 1, d01 = d02/d12, the two budget equalities and ℓ ≥ q. -/
structure BankFeasible (P : Prim) (q d12 : ℝ) (c : Contract) : Prop where
  d01_ge : 1 ≤ c.d01
  d02_ge : 1 ≤ c.d02
  noarb : c.d01 = c.d02 / d12
  budget1 : (P.lam + (1 - P.lam) * c.beta) * c.d01 = c.ell
  budget2 : (1 - P.lam) * (1 - c.beta) * c.d02 = P.R * (1 - c.ell)
  requirement : q ≤ c.ell

/- Problem (5) "Given β, d12, and a-bar" (Definition 1(i)): the contract is feasible and no other
feasible (d01, d02, ℓ) with the same β, with consumers choosing optimally, gives more utility. -/
def SolvesBank (P : Prim) (q d12 : ℝ) (c : Contract) (x : ℝ) : Prop :=
  BankFeasible P q d12 c ∧ ∀ c' : Contract, c'.beta = c.beta → BankFeasible P q d12 c' →
    ∀ y, SolvesConsumer P c' d12 y → W P c' d12 y ≤ W P c d12 x

/- Everything that Definition 1 asks except optimality of the bank's choice. -/
structure Candidate (P : Prim) (q : ℝ) where
  c : Contract
  x : ℝ
  d12 : ℝ
  feasible : BankFeasible P q d12 c
  consumer : SolvesConsumer P c d12 x
  beta_mem : c.beta ∈ Icc (0 : ℝ) 1
  -- (3), p.138
  clearing : P.lam * (1 - x) * P.abar * (P.R / d12) = (1 - P.lam) * x * c.beta * c.d01

/- Definition 1, pp.141-142, with the floor d12 ≥ 1 of p.139. p.137: "Since all agents can store
goods without losses, d12 should be greater than 1 in any equilibrium." The allocations of
Definition 1 are cI, 0 and cP. -/
structure Equilibrium (P : Prim) (q : ℝ) extends Candidate P q where
  bank : SolvesBank P q d12 c x
  floor : 1 ≤ d12

/-! ## The published statements -/

/- p.145: "we conclude that there is always a unique equilibrium". Requirement in [0, 1]. -/
def AlwaysUniqueEquilibrium : Prop :=
  ∀ (P : Prim), ∀ q ∈ Icc (0 : ℝ) 1, ∃ e : Equilibrium P q, ∀ e' : Equilibrium P q,
    e'.c = e.c ∧ e'.x = e.x ∧ e'.d12 = e.d12

/- Proposition 1, p.145, parts (ii) and (iii), reduced to what they say about existence: "Given
a-bar < 1, there exists a threshold lhat > λ" such that for λ ≤ q < lhat there is the equilibrium
with x = 1 and for q ≥ lhat the one with x < 1. The printed formulas are dropped, which only
weakens the statement. -/
def Proposition1 : Prop :=
  ∀ P : Prim, ∃ lhat : ℝ, P.lam < lhat ∧ ∀ q ≤ 1,
    (P.lam ≤ q → q < lhat → ∃ e : Equilibrium P q, e.x = 1) ∧
    (lhat ≤ q → ∃ e : Equilibrium P q, e.x < 1)

/-! ## The example -/

noncomputable def U0 (c : ℝ) : ℝ := -c⁻¹

lemma deriv_U0 : deriv U0 = fun c => (c ^ 2)⁻¹ := by
  funext c
  have h : deriv U0 c = -deriv (fun y : ℝ => y⁻¹) c := deriv.neg
  rw [h, deriv_inv, neg_neg]

lemma deriv2_U0 {c : ℝ} (hc : 0 < c) : deriv (deriv U0) c = -(2 * c) / (c ^ 2) ^ 2 := by
  rw [deriv_U0]
  have h := (hasDerivAt_pow 2 c).inv (by positivity : c ^ 2 ≠ 0)
  have e : (fun c : ℝ => (c ^ 2)⁻¹) = (fun x : ℝ => x ^ 2)⁻¹ := rfl
  rw [e, h.deriv]
  norm_num

lemma isUtility_U0 : IsUtility U0 where
  smooth := by
    have : ContDiffOn ℝ 2 (fun c : ℝ => c⁻¹) (Ioi 0) :=
      contDiffOn_inv ℝ |>.mono (fun c (hc : 0 < c) => by simpa using hc.ne')
    exact this.neg
  deriv_pos c hc := by rw [deriv_U0]; positivity
  deriv2_neg c hc := by
    rw [deriv2_U0 hc]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  inada_zero := by
    rw [deriv_U0]
    have h : Tendsto (fun c : ℝ => c ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have : Tendsto (fun c : ℝ => c ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
        rw [zero_pow two_ne_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
        exact pow_pos hc 2
    exact tendsto_inv_nhdsGT_zero.comp h
  inada_top := by
    rw [deriv_U0]
    exact (tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop
  rra c hc := by
    have h2 : -(deriv (deriv U0) c) * c / deriv U0 c = 2 := by
      rw [deriv2_U0 hc, deriv_U0]
      have : c ≠ 0 := hc.ne'
      field_simp
    rw [h2]; norm_num

/- λ = 1/2, ν = 1/2, R = 2, U = -1/c, a-bar = a. The example of the refutation has a = 1/4. -/
noncomputable def ex (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) : Prim where
  lam := 1 / 2
  nu := 1 / 2
  R := 2
  abar := a
  U := U0
  lam_mem := by constructor <;> norm_num
  nu_mem := by constructor <;> norm_num
  R_gt := by norm_num
  abar_mem := ha
  util := isUtility_U0

lemma quarter_mem : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num

noncomputable def ex0 : Prim := ex (1 / 4) quarter_mem

/- What the constraints of (5) imply when λ = 1/2 and R = 2. -/
lemma bank_facts {a : ℝ} {ha : a ∈ Ioo (0 : ℝ) 1} {q d : ℝ} {c : Contract}
    (h : BankFeasible (ex a ha) q d c) (hb : c.beta ∈ Icc (0 : ℝ) 1) :
    0 < d ∧ c.d02 = d * c.d01 ∧ c.d01 * d = c.ell * d + 2 * (1 - c.ell) ∧ c.ell ≤ 1 := by
  have h01 := h.d01_ge
  have h02 := h.d02_ge
  have hn := h.noarb
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [div_zero] at hn
    linarith
  have hd : 0 < d := by
    rcases lt_or_gt_of_ne hd0 with hneg | hpos
    · have : c.d02 / d < 0 := div_neg_of_pos_of_neg (by linarith) hneg
      linarith
    · exact hpos
  have e : c.d02 = d * c.d01 := by rw [hn]; field_simp
  have b1 := h.budget1
  have b2 := h.budget2
  simp only [ex] at b1 b2
  refine ⟨hd, e, ?_, ?_⟩
  · rw [e] at b2
    linear_combination d * b1 + b2
  · have : 0 ≤ (1 - 1 / 2) * (1 - c.beta) * c.d02 := by
      have := hb.2
      exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    linarith

/- The inequality behind the refutation: with b actual reserves and d = d12, the consumer who
holds the market-clearing share of deposits gains by depositing everything. -/
lemma key_poly {b d : ℝ} (hb : 2 / 3 < b) (hb1 : b ≤ 1) (hd : d ≤ 2 ∨ b = 1)
    (hcase : 1 ≤ d ∨ (19 / 20 ≤ b ∧ 18 / 19 ≤ d)) :
    2 * b * (1 + d) * (5 * b * d + 6 * b - 6) <
      (2 * b * d + 4 * b - 3) * (b * d + 2 - 2 * b) * (5 * b * d + 8 * b - 6) := by
  rcases hd with hd | rfl
  · rcases hcase with h1 | ⟨h2, h3⟩
    · obtain ⟨s, rfl⟩ : ∃ s, d = 1 + s := ⟨d - 1, by ring⟩
      obtain ⟨t, rfl⟩ : ∃ t, b = 2 / 3 + t := ⟨b - 2 / 3, by ring⟩
      have ht : 0 < t := by linarith
      have ht1 : t ≤ 1 / 3 := by linarith
      have hs : 0 ≤ s := by linarith
      nlinarith [mul_nonneg hs ht.le, mul_nonneg (mul_nonneg hs hs) ht.le,
        mul_nonneg (mul_nonneg hs ht.le) ht.le, mul_nonneg hs hs,
        pow_nonneg hs 3, mul_pos ht ht, pow_pos ht 3,
        mul_nonneg (mul_nonneg ht.le ht.le) (by linarith : (0 : ℝ) ≤ 1 / 3 - t),
        mul_nonneg (pow_nonneg hs 3) (pow_nonneg ht.le 3)]
    · obtain ⟨s, rfl⟩ : ∃ s, d = 18 / 19 + s := ⟨d - 18 / 19, by ring⟩
      obtain ⟨t, rfl⟩ : ∃ t, b = 19 / 20 + t := ⟨b - 19 / 20, by ring⟩
      have ht : 0 ≤ t := by linarith
      have hs : 0 ≤ s := by linarith
      nlinarith [mul_nonneg hs ht, mul_nonneg (mul_nonneg hs hs) ht,
        mul_nonneg (mul_nonneg hs ht) ht, mul_nonneg hs hs,
        pow_nonneg hs 3, mul_nonneg ht ht, pow_nonneg ht 3,
        mul_nonneg (pow_nonneg hs 3) (pow_nonneg ht 3)]
  · have h1 : 18 / 19 ≤ d := by
      rcases hcase with h | ⟨_, h⟩ <;> linarith
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d - 18 / 19) (by linarith : (0 : ℝ) ≤ d),
      pow_nonneg (by linarith : (0 : ℝ) ≤ d - 18 / 19) 3]

/- No allocation satisfies the constraints of (5), consumer optimality and market clearing (3)
when the requirement q is in (2/3, 1] and d12 ≥ 1, or q in [19/20, 1] without that floor. -/
theorem no_candidate {q : ℝ} (hq : 2 / 3 < q) (e : Candidate ex0 q)
    (hcase : 1 ≤ e.d12 ∨ 19 / 20 ≤ q) : False := by
  obtain ⟨c, x, d, hf, hcons, hbeta, hclear⟩ := e
  obtain ⟨hd, h02, h01, hb1⟩ := bank_facts hf hbeta
  have h01g := hf.d01_ge
  have h02g := hf.d02_ge
  have hreq := hf.requirement
  have b1 := hf.budget1
  simp only [ex0, ex] at b1 hclear
  obtain ⟨b, hbdef⟩ : ∃ b, b = c.ell := ⟨_, rfl⟩
  rw [← hbdef] at h01 hb1 hreq b1
  have hb : 2 / 3 < b := by linarith
  have hE : c.d02 = b * d + 2 - 2 * b := by rw [h02]; linear_combination h01
  have h01' : c.d01 = (b * d + 2 - 2 * b) / d := by
    rw [← hE, h02]; field_simp
  have hE1 : 1 ≤ b * d + 2 - 2 * b := hE ▸ h02g
  have hd2 : d ≤ 2 ∨ b = 1 := by
    rcases eq_or_lt_of_le hb1 with h | h
    · exact Or.inr h
    · refine Or.inl ?_
      have : d ≤ b * d + 2 * (1 - b) := by
        have := mul_le_mul_of_nonneg_right h01g hd.le
        linarith
      by_contra h2
      nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - b) (by linarith : (0 : ℝ) < d - 2)]
  have hcase' : 1 ≤ d ∨ (19 / 20 ≤ b ∧ 18 / 19 ≤ d) := by
    rcases hcase with h | h
    · exact Or.inl h
    · have hb' : 19 / 20 ≤ b := le_trans h hreq
      refine Or.inr ⟨hb', ?_⟩
      by_contra h2
      nlinarith [mul_le_mul_of_nonneg_left (not_le.mp h2).le (by linarith : (0 : ℝ) ≤ b)]
  have hD : 1 < 2 * b * d + 4 * b - 3 := by
    rcases hcase' with h | ⟨h, h'⟩
    · nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ b)]
    · nlinarith [mul_le_mul_of_nonneg_left h' (by linarith : (0 : ℝ) ≤ b)]
  -- market clearing gives the share of deposits
  have hx : x * (2 * b * d + 4 * b - 3) = 1 := by
    have h1 : (1 - x) / (4 * d) = x * (b - c.d01 / 2) := by
      have : (1 - 1 / 2) * x * c.beta * c.d01 = x * (b - c.d01 / 2) := by
        linear_combination x * b1
      rw [← this, ← hclear]; ring
    rw [h01'] at h1
    field_simp at h1
    linear_combination (-1 / 2 : ℝ) * h1
  obtain ⟨D, hDdef⟩ : ∃ D, D = 2 * b * d + 4 * b - 3 := ⟨_, rfl⟩
  have hDpos : 0 < D := by rw [hDdef]; linarith
  have hxD : x = 1 / D := by
    rw [eq_div_iff hDpos.ne', hDdef]; exact hx
  have hopt := hcons.2 1 ⟨by norm_num, le_rfl⟩
  have hI1 : cI ex0 c d 1 = (b * d + 2 - 2 * b) / d := by
    simp [cI, ex0, ex, h01']
  have hP1 : cP ex0 c 1 = b * d + 2 - 2 * b := by simp [cP, ex0, ex, hE]
  have hIx : cI ex0 c d x = 2 * b / D := by
    have : cI ex0 c d x = 2 * b * x := by
      have h3 : cI ex0 c d x - 2 * b * x = (1 - x * (2 * b * d + 4 * b - 3)) / (2 * d) := by
        simp only [cI, ex0, ex, h01']
        field_simp
        ring
      rw [hx, sub_self, zero_div] at h3
      linarith
    rw [this, hxD]; ring
  have hPx : cP ex0 c x = (5 * b * d + 6 * b - 6) / D := by
    simp only [cP, ex0, ex, hE]
    rw [hxD]
    field_simp
    rw [hDdef]; ring
  have h5 : 0 < 5 * b * d + 6 * b - 6 := by
    rcases hcase' with h | ⟨h, h'⟩
    · nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ b)]
    · nlinarith [mul_le_mul_of_nonneg_left h' (by linarith : (0 : ℝ) ≤ b)]
  have hEpos : 0 < b * d + 2 - 2 * b := by linarith
  have hb0 : 0 < b := by linarith
  have key := key_poly hb hb1 hd2 hcase'
  rw [← hDdef] at key
  have hgt : W ex0 c d x < W ex0 c d 1 := by
    have l1 : ex0.lam = 1 / 2 := rfl
    have l2 : ex0.U = U0 := rfl
    simp only [W, l1, l2, U0, hI1, hP1, hIx, hPx, inv_div]
    have : (d + 1) / (b * d + 2 - 2 * b) < D / (2 * b) + D / (5 * b * d + 6 * b - 6) := by
      rw [div_add_div _ _ (by positivity) h5.ne', div_lt_div_iff₀ hEpos (by positivity)]
      linear_combination key
    have e1 : d / (b * d + 2 - 2 * b) + (b * d + 2 - 2 * b)⁻¹
        = (d + 1) / (b * d + 2 - 2 * b) := by ring
    linarith
  exact absurd hopt (not_le.mpr hgt)

/-- The example: no equilibrium for any requirement in (2/3, 1]. -/
theorem no_equilibrium (q : ℝ) (hq : 2 / 3 < q) : IsEmpty (Equilibrium ex0 q) :=
  ⟨fun e => no_candidate hq e.toCandidate (Or.inl e.floor)⟩

/-- On [19/20, 1] the floor d12 ≥ 1 and bank optimality are not needed. -/
theorem no_candidate_high (q : ℝ) (hq : 19 / 20 ≤ q) : IsEmpty (Candidate ex0 q) :=
  ⟨fun e => no_candidate (by linarith) e (Or.inr hq)⟩

theorem alwaysUniqueEquilibrium_false : ¬ AlwaysUniqueEquilibrium := by
  intro h
  obtain ⟨e, _⟩ := h ex0 1 ⟨by norm_num, le_rfl⟩
  exact (no_equilibrium 1 (by norm_num)).false e

theorem proposition1_false : ¬ Proposition1 := by
  intro h
  obtain ⟨lhat, _, h⟩ := h ex0
  have hempty := no_equilibrium 1 (by norm_num)
  by_cases hc : 1 < lhat
  · have hl : ex0.lam ≤ 1 := by norm_num [ex0, ex]
    obtain ⟨e, _⟩ := (h 1 le_rfl).1 hl hc
    exact hempty.false e
  · obtain ⟨e, _⟩ := (h 1 le_rfl).2 (not_lt.mp hc)
    exact hempty.false e

/- Sanity check that the definition can be satisfied: at q = λ = 1/2 in the same economy the
allocation of Proposition 1 with x = 1 and d12 = R is an equilibrium. -/
theorem equilibrium_at_half : Nonempty (Equilibrium ex0 (1 / 2)) := by
  let c : Contract := ⟨1, 2, 1 / 2, 0⟩
  have hf : BankFeasible ex0 (1 / 2) 2 c := by
    constructor <;> norm_num [c, ex0, ex]
  have hcons : SolvesConsumer ex0 c 2 1 := by
    refine ⟨⟨by norm_num, le_rfl⟩, fun y hy => ?_⟩
    have hI : cI ex0 c 2 y = (3 * y + 1) / 4 := by simp [cI, c, ex0, ex]; ring
    have hP : cP ex0 c y = 2 := by simp [cP, c, ex0, ex]; ring
    have hI1 : cI ex0 c 2 1 = 1 := by simp [cI, c, ex0, ex]
    have hP1 : cP ex0 c 1 = 2 := by simp [cP, c, ex0, ex]
    have hy0 := hy.1
    have hy1 := hy.2
    have l1 : ex0.U = U0 := rfl
    have l2 : ex0.lam = 1 / 2 := rfl
    simp only [W, l1, l2, U0, hI, hP, hI1, hP1]
    have : (1 : ℝ)⁻¹ ≤ ((3 * y + 1) / 4)⁻¹ := by
      apply inv_anti₀ (by linarith) (by linarith)
    linarith
  refine ⟨⟨⟨c, 1, 2, hf, hcons, ⟨le_rfl, by norm_num [c]⟩, by norm_num [c, ex0, ex]⟩,
    ⟨hf, fun c' hb hf' y hy => ?_⟩, by norm_num⟩⟩
  -- with β = 0 and d12 = 2 the budgets leave one contract
  have n := hf'.noarb
  have b1 := hf'.budget1
  have b2 := hf'.budget2
  have hb' : c'.beta = 0 := hb
  simp only [ex0, ex, hb'] at b1 b2
  have h1 : c'.d01 = 1 := by linarith
  have h2 : c'.d02 = 2 := by linarith
  have : W ex0 c' 2 y = W ex0 c 2 y := by simp [W, cI, cP, h1, h2, c]
  rw [this]
  exact hcons.2 y hy.1

/-! ## Second part: a completion with storage. NOT the paper's definition.

p.136: "All agents have access to the storage technology". p.139 nevertheless says the patient
consumer "will use all consumption goods he has at date 1 to buy claims".
At d12 = 1 they are indifferent between that and storing. In this completion they may store, so
(3) becomes "demand ≤ supply, with equality if d12 > 1". The bank chooses β together with
(d01, d02, ℓ), as in the proof of Lemma 2 (p.158): with d12 < R it sets ℓ to the requirement. -/

structure StorageEq (P : Prim) (q : ℝ) where
  c : Contract
  x : ℝ
  d12 : ℝ
  feasible : BankFeasible P q d12 c
  beta_mem : c.beta ∈ Icc (0 : ℝ) 1
  consumer : SolvesConsumer P c d12 x
  bank : ∀ c' : Contract, c'.beta ∈ Icc (0 : ℝ) 1 → BankFeasible P q d12 c' →
    ∀ y, SolvesConsumer P c' d12 y → W P c' d12 y ≤ W P c d12 x
  floor : 1 ≤ d12
  clearing_le : P.lam * (1 - x) * P.abar * (P.R / d12) ≤ (1 - P.lam) * x * c.beta * c.d01
  clearing_eq : 1 < d12 →
    P.lam * (1 - x) * P.abar * (P.R / d12) = (1 - P.lam) * x * c.beta * c.d01

section
variable {a : ℝ} {ha : a ∈ Ioo (0 : ℝ) 1} {c : Contract} {d x : ℝ}

lemma cons_pos (hd : 0 < d) (h1 : 1 ≤ c.d01) (h2 : 1 ≤ c.d02) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    0 < cI (ex a ha) c d y ∧ 0 < cP (ex a ha) c y := by
  have ha0 := ha.1
  obtain ⟨y0, y1⟩ := hy
  simp only [cI, cP, ex]
  rcases eq_or_lt_of_le y0 with rfl | y0'
  · constructor
    · have : 0 < 2 * a * (1 - 0) / d := by rw [sub_zero, mul_one]; positivity
      linarith
    · norm_num
  · constructor
    · have : 0 ≤ 2 * a * (1 - y) / d := by
        have : 0 ≤ 1 - y := by linarith
        positivity
      nlinarith
    · nlinarith

lemma W_eq (y : ℝ) : W (ex a ha) c d y =
    -(cI (ex a ha) c d y)⁻¹ / 2 - (cP (ex a ha) c y)⁻¹ / 2 := by
  have l1 : (ex a ha).lam = 1 / 2 := rfl
  have l2 : (ex a ha).U = U0 := rfl
  simp only [W, l1, l2, U0]; ring

/- The first-order expression of problem (4) for U = -1/c (twice the derivative of W). -/
noncomputable def F (P : Prim) (c : Contract) (d y : ℝ) : ℝ :=
  (c.d01 - P.R * P.abar / d) / cI P c d y ^ 2 + (c.d02 - P.R) / cP P c y ^ 2

lemma W_sub (hd : 0 < d) (h1 : 1 ≤ c.d01) (h2 : 1 ≤ c.d02) {y z : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (0 : ℝ) 1) :
    W (ex a ha) c d z - W (ex a ha) c d y = (z - y) / 2 *
      ((c.d01 - 2 * a / d) / (cI (ex a ha) c d y * cI (ex a ha) c d z)
        + (c.d02 - 2) / (cP (ex a ha) c y * cP (ex a ha) c z)) := by
  obtain ⟨p1, p2⟩ := cons_pos (ha := ha) hd h1 h2 hy
  obtain ⟨p3, p4⟩ := cons_pos (ha := ha) hd h1 h2 hz
  have e1 : cI (ex a ha) c d z - cI (ex a ha) c d y = (z - y) * (c.d01 - 2 * a / d) := by
    simp only [cI, ex]; ring
  have e2 : cP (ex a ha) c z - cP (ex a ha) c y = (z - y) * (c.d02 - 2) := by
    simp only [cP, ex]; ring
  have inv_sub : ∀ u v : ℝ, 0 < u → 0 < v → u⁻¹ - v⁻¹ = (v - u) / (u * v) := by
    intro u v hu hv
    have := hu.ne'
    have := hv.ne'
    field_simp
  have k1 := inv_sub _ _ p1 p3
  have k2 := inv_sub _ _ p2 p4
  rw [e1] at k1
  rw [e2] at k2
  rw [W_eq, W_eq]
  linear_combination (1 / 2 : ℝ) * k1 + (1 / 2 : ℝ) * k2

/- An optimal interior share has F = 0; at the corners F has the expected sign. -/
lemma foc_le (hd : 0 < d) (h1 : 1 ≤ c.d01) (h2 : 1 ≤ c.d02)
    (h : SolvesConsumer (ex a ha) c d x) (hx : x < 1) : F (ex a ha) c d x ≤ 0 := by
  by_contra hF
  rw [not_le] at hF
  obtain ⟨p1, p2⟩ := cons_pos (ha := ha) hd h1 h2 h.1
  let g : ℝ → ℝ := fun z => (c.d01 - 2 * a / d) / (cI (ex a ha) c d x * cI (ex a ha) c d z)
    + (c.d02 - 2) / (cP (ex a ha) c x * cP (ex a ha) c z)
  have hcI : Continuous (fun z => cI (ex a ha) c d z) := by unfold cI; fun_prop
  have hcP : Continuous (fun z => cP (ex a ha) c z) := by unfold cP; fun_prop
  have hg : ContinuousAt g x := by
    apply ContinuousAt.add
    · exact continuousAt_const.div (continuousAt_const.mul hcI.continuousAt) (mul_pos p1 p1).ne'
    · exact continuousAt_const.div (continuousAt_const.mul hcP.continuousAt) (mul_pos p2 p2).ne'
  have hgx : 0 < g x := by
    have : g x = F (ex a ha) c d x := by simp only [g, F, ex, sq]
    rw [this]; exact hF
  have ev : ∀ᶠ z in 𝓝[>] x, 0 < g z ∧ z < 1 ∧ x < z := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ self_mem_nhdsWithin)
    · exact nhdsWithin_le_nhds (hg.eventually_const_lt hgx)
    · exact nhdsWithin_le_nhds (eventually_lt_nhds hx)
  obtain ⟨z, hz, hz1, hzx⟩ := ev.exists
  have hzm : z ∈ Icc (0 : ℝ) 1 := ⟨le_trans h.1.1 hzx.le, hz1.le⟩
  have hsub := W_sub (ha := ha) hd h1 h2 h.1 hzm
  have : 0 < (z - x) / 2 * g z := mul_pos (by linarith) hz
  have := h.2 z hzm
  simp only [g] at *
  linarith

lemma foc_ge (hd : 0 < d) (h1 : 1 ≤ c.d01) (h2 : 1 ≤ c.d02)
    (h : SolvesConsumer (ex a ha) c d x) (hx : 0 < x) : 0 ≤ F (ex a ha) c d x := by
  by_contra hF
  rw [not_le] at hF
  obtain ⟨p1, p2⟩ := cons_pos (ha := ha) hd h1 h2 h.1
  let g : ℝ → ℝ := fun z => (c.d01 - 2 * a / d) / (cI (ex a ha) c d x * cI (ex a ha) c d z)
    + (c.d02 - 2) / (cP (ex a ha) c x * cP (ex a ha) c z)
  have hcI : Continuous (fun z => cI (ex a ha) c d z) := by unfold cI; fun_prop
  have hcP : Continuous (fun z => cP (ex a ha) c z) := by unfold cP; fun_prop
  have hg : ContinuousAt g x := by
    apply ContinuousAt.add
    · exact continuousAt_const.div (continuousAt_const.mul hcI.continuousAt) (mul_pos p1 p1).ne'
    · exact continuousAt_const.div (continuousAt_const.mul hcP.continuousAt) (mul_pos p2 p2).ne'
  have hgx : g x < 0 := by
    have : g x = F (ex a ha) c d x := by simp only [g, F, ex, sq]
    rw [this]; exact hF
  have ev : ∀ᶠ z in 𝓝[<] x, g z < 0 ∧ 0 < z ∧ z < x := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ self_mem_nhdsWithin)
    · exact nhdsWithin_le_nhds (hg.eventually_lt_const hgx)
    · exact nhdsWithin_le_nhds (eventually_gt_nhds hx)
  obtain ⟨z, hz, hz0, hzx⟩ := ev.exists
  have hzm : z ∈ Icc (0 : ℝ) 1 := ⟨hz0.le, le_trans hzx.le h.1.2⟩
  have hsub := W_sub (ha := ha) hd h1 h2 h.1 hzm
  have : 0 < (z - x) / 2 * g z := mul_pos_of_neg_of_neg (by linarith) hz
  have := h.2 z hzm
  simp only [g] at *
  linarith

/- Sufficiency of F = 0, by concavity of -1/c. -/
lemma foc_suff (hd : 0 < d) (h1 : 1 ≤ c.d01) (h2 : 1 ≤ c.d02) (hx : x ∈ Icc (0 : ℝ) 1)
    (hF : F (ex a ha) c d x = 0) : SolvesConsumer (ex a ha) c d x := by
  refine ⟨hx, fun y hy => ?_⟩
  obtain ⟨p1, p2⟩ := cons_pos (ha := ha) hd h1 h2 hx
  obtain ⟨p3, p4⟩ := cons_pos (ha := ha) hd h1 h2 hy
  have e1 : cI (ex a ha) c d y - cI (ex a ha) c d x = (y - x) * (c.d01 - 2 * a / d) := by
    simp only [cI, ex]; ring
  have e2 : cP (ex a ha) c y - cP (ex a ha) c x = (y - x) * (c.d02 - 2) := by
    simp only [cP, ex]; ring
  have conc : ∀ u v : ℝ, 0 < u → 0 < v → u⁻¹ - v⁻¹ ≤ (v - u) / u ^ 2 := by
    intro u v hu hv
    have := hu.ne'
    have := hv.ne'
    have : (v - u) / u ^ 2 - (u⁻¹ - v⁻¹) = (v - u) ^ 2 / (u ^ 2 * v) := by field_simp
    have : 0 ≤ (v - u) ^ 2 / (u ^ 2 * v) := by positivity
    linarith
  have k1 := conc _ _ p1 p3
  have k2 := conc _ _ p2 p4
  rw [e1] at k1
  rw [e2] at k2
  have s : (y - x) * (c.d01 - 2 * a / d) / cI (ex a ha) c d x ^ 2
      + (y - x) * (c.d02 - 2) / cP (ex a ha) c x ^ 2 = (y - x) * F (ex a ha) c d x := by
    simp only [F, ex]; ring
  rw [hF, mul_zero] at s
  rw [W_eq, W_eq]
  linarith

lemma exists_opt (hd : 0 < d) (h1 : 1 ≤ c.d01) (h2 : 1 ≤ c.d02) :
    ∃ y, SolvesConsumer (ex a ha) c d y := by
  have hcI : Continuous (fun z => cI (ex a ha) c d z) := by unfold cI; fun_prop
  have hcP : Continuous (fun z => cP (ex a ha) c z) := by unfold cP; fun_prop
  have hW : ContinuousOn (fun z => W (ex a ha) c d z) (Icc 0 1) := by
    simp only [W_eq]
    exact ((hcI.continuousOn.inv₀ (fun z hz => (cons_pos hd h1 h2 hz).1.ne')).neg.div_const 2).sub
      ((hcP.continuousOn.inv₀ (fun z hz => (cons_pos hd h1 h2 hz).2.ne')).div_const 2)
  obtain ⟨y, hy, hm⟩ := (isCompact_Icc).exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hW
  exact ⟨y, hy, fun z hz => hm hz⟩

end

/- At d12 > 1 the share that clears the market with equality leaves F > 0. -/
lemma storage_poly {a b d : ℝ} (ha : 0 < a) (ha1 : a ≤ 3 / 10) (hb : 3 / 4 ≤ b) (hb1 : b ≤ 1)
    (hd : 1 ≤ d) :
    d * (2 - d) * b * (4 * b * a) ^ 2 <
      (b * d + 2 - 2 * b - 2 * a) * (2 * a * (b * d + 2 - 2 * b) + 2 * b * d - 4 + 4 * b) ^ 2 := by
  have hbd : b ≤ b * d := le_mul_of_one_le_right (by linarith) hd
  have h1 : 2 - b - 2 * a ≤ b * d + 2 - 2 * b - 2 * a := by linarith
  have h1' : 0 < 2 - b - 2 * a := by linarith
  have h2 : 2 * (a * (2 - b) + 3 * b - 2) ≤ 2 * a * (b * d + 2 - 2 * b) + 2 * b * d - 4 + 4 * b := by
    have := mul_le_mul_of_nonneg_left (by linarith : 2 - b ≤ b * d + 2 - 2 * b)
      (by linarith : (0 : ℝ) ≤ 2 * a)
    linarith
  have h2' : 0 ≤ 2 * (a * (2 - b) + 3 * b - 2) := by
    have := mul_nonneg ha.le (by linarith : (0 : ℝ) ≤ 2 - b)
    linarith
  have h3 : d * (2 - d) ≤ 1 := by nlinarith [sq_nonneg (d - 1)]
  have core : 4 * b ^ 3 * a ^ 2 < (2 - b - 2 * a) * (a * (2 - b) + 3 * b - 2) ^ 2 := by
    obtain ⟨t, rfl⟩ : ∃ t, b = 3 / 4 + t := ⟨b - 3 / 4, by ring⟩
    obtain ⟨s, rfl⟩ : ∃ s, a = 3 / 10 - s := ⟨3 / 10 - a, by ring⟩
    have ht : 0 ≤ t := by linarith
    have ht1 : t ≤ 1 / 4 := by linarith
    have hs : 0 ≤ s := by linarith
    have hs1 : s ≤ 3 / 10 := by linarith
    nlinarith [mul_nonneg ht hs, mul_nonneg (mul_nonneg ht ht) hs, mul_nonneg (mul_nonneg ht hs) hs,
      mul_nonneg ht ht, mul_nonneg hs hs, mul_nonneg (mul_nonneg hs hs) (by linarith : (0:ℝ) ≤ 3 / 10 - s),
      mul_nonneg (mul_nonneg ht ht) (by linarith : (0:ℝ) ≤ 1 / 4 - t),
      mul_nonneg (mul_nonneg ht hs) (by linarith : (0:ℝ) ≤ 1 / 4 - t),
      mul_nonneg (mul_nonneg ht hs) (by linarith : (0:ℝ) ≤ 3 / 10 - s)]
  have left : d * (2 - d) * b * (4 * b * a) ^ 2 ≤ 16 * b ^ 3 * a ^ 2 := by
    have : 0 ≤ 16 * b ^ 3 * a ^ 2 := by
      have : (0 : ℝ) ≤ b := by linarith
      positivity
    have := mul_le_mul_of_nonneg_right h3 this
    linear_combination this
  have right := mul_le_mul h1 (pow_le_pow_left₀ h2' h2 2) (sq_nonneg _) (le_trans h1'.le h1)
  linear_combination left + 4 * core + right

/- Every storage equilibrium with q > 3/4 and 1-q < a-bar ≤ 3/10 has d12 = 1, ℓ = q and an
interior share that solves the first-order condition. -/
theorem storage_form {a q : ℝ} {ha : a ∈ Ioo (0 : ℝ) 1} (hq : 3 / 4 < q) (hq1 : q ≤ 1)
    (hlo : 1 - q < a) (hhi : a ≤ 3 / 10) (e : StorageEq (ex a ha) q) :
    e.d12 = 1 ∧ e.c.ell = q ∧ e.x ∈ Ioo (0 : ℝ) 1 ∧
      (2 - q - 2 * a) * (2 - q * e.x) ^ 2 = q * ((2 - q) * e.x + 2 * a * (1 - e.x)) ^ 2 := by
  obtain ⟨c, x, d, hf, hbeta, hcons, hbank, hfloor, hle, heq⟩ := e
  dsimp only
  obtain ⟨hd, h02, h01, hb1⟩ := bank_facts hf hbeta
  have h01g := hf.d01_ge
  have h02g := hf.d02_ge
  have hreq := hf.requirement
  have b1 := hf.budget1
  simp only [ex] at b1 hle heq
  have ha0 := ha.1
  obtain ⟨b, hbdef⟩ : ∃ b, b = c.ell := ⟨_, rfl⟩
  rw [← hbdef] at h01 hb1 hreq b1 ⊢
  have hb : 3 / 4 < b := by linarith
  have hsup : (1 - 1 / 2) * x * c.beta * c.d01 = x * (b - c.d01 / 2) := by
    linear_combination x * b1
  have hx0 : 0 < x := by
    rcases eq_or_lt_of_le hcons.1.1 with h | h
    · exfalso
      rw [← h] at hle
      simp only [sub_zero, mul_one, mul_zero, zero_mul] at hle
      have : 0 < 1 / 2 * a * (2 / d) := by positivity
      linarith
    · exact h
  have hE : c.d02 = b * d + 2 - 2 * b := by rw [h02]; linear_combination h01
  have h01' : c.d01 = (b * d + 2 - 2 * b) / d := by
    rw [← hE, h02]; field_simp
  have hd1 : d = 1 := by
    by_contra hne
    have hdgt : 1 < d := lt_of_le_of_ne hfloor (Ne.symm hne)
    have hcl := heq hdgt
    rw [hsup, h01'] at hcl
    have hx : x * (2 * a + b * d - 2 + 2 * b) = 2 * a := by
      field_simp at hcl
      linear_combination -hcl
    have hbd : b ≤ b * d := le_mul_of_one_le_right (by linarith) hfloor
    obtain ⟨D, hDdef⟩ : ∃ D, D = 2 * a + b * d - 2 + 2 * b := ⟨_, rfl⟩
    have hDa : 2 * a < D := by rw [hDdef]; linarith
    have hD : 0 < D := by linarith
    have hxD : x = 2 * a / D := by rw [eq_div_iff hD.ne', hDdef]; exact hx
    have hx1 : x < 1 := by rw [hxD, div_lt_one hD]; exact hDa
    have hI : cI (ex a ha) c d x = 4 * b * a / D := by
      have : cI (ex a ha) c d x = 2 * b * x := by
        have h3 : cI (ex a ha) c d x - 2 * b * x
            = (2 * a - x * (2 * a + b * d - 2 + 2 * b)) / d := by
          simp only [cI, ex, h01']
          field_simp
          ring
        rw [hx, sub_self, zero_div] at h3
        linarith
      rw [this, hxD]; ring
    have hP : cP (ex a ha) c x
        = (2 * a * (b * d + 2 - 2 * b) + 2 * b * d - 4 + 4 * b) / D := by
      simp only [cP, ex, hE]
      rw [hxD]
      field_simp
      rw [hDdef]; ring
    have hF := foc_le (ha := ha) hd h01g h02g hcons hx1
    have poly := storage_poly ha0 hhi hb.le hb1 hfloor
    have hs1 : c.d01 - 2 * a / d = (b * d + 2 - 2 * b - 2 * a) / d := by rw [h01']; ring
    have hs2 : c.d02 - 2 = -(b * (2 - d)) := by rw [hE]; ring
    obtain ⟨u, hu⟩ : ∃ u, u = 4 * b * a := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = 2 * a * (b * d + 2 - 2 * b) + 2 * b * d - 4 + 4 * b := ⟨_, rfl⟩
    have hb0 : 0 < b := by linarith
    have hupos : 0 < u := by rw [hu]; positivity
    have hvpos : 0 < v := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * a) (by linarith : (0 : ℝ) ≤ b * d + 2 - 2 * b)
      rw [hv]; linarith
    have : 0 < F (ex a ha) c d x := by
      have l1 : (ex a ha).R = 2 := rfl
      have l2 : (ex a ha).abar = a := rfl
      simp only [F, l1, l2, hI, hP, hs1, hs2, ← hu, ← hv]
      have key : (b * (2 - d)) / (v / D) ^ 2 < ((b * d + 2 - 2 * b - 2 * a) / d) / (u / D) ^ 2 := by
        rw [div_pow, div_pow, div_div_eq_mul_div, div_div_eq_mul_div,
          div_lt_div_iff₀ (by positivity) (by positivity), div_mul_eq_mul_div,
          div_mul_eq_mul_div, lt_div_iff₀ hd]
        have := mul_lt_mul_of_pos_right poly (pow_pos hD 2)
        rw [← hu, ← hv] at this
        linear_combination this
      rw [neg_div]; linarith
    linarith
  subst hd1
  have h01'' : c.d01 = 2 - b := by rw [h01']; ring
  have h02'' : c.d02 = 2 - b := by rw [hE]; ring
  have hbq : b = q := by
    by_contra hne
    have hlt : q < b := lt_of_le_of_ne hreq (Ne.symm hne)
    have h2q : (0 : ℝ) < 2 - q := by linarith
    let c' : Contract := ⟨2 - q, 2 - q, q, (3 * q - 2) / (2 - q)⟩
    have hb' : c'.beta ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (by linarith) h2q.le, ?_⟩
      show (3 * q - 2) / (2 - q) ≤ 1
      rw [div_le_one h2q]; linarith
    have hf' : BankFeasible (ex a ha) q 1 c' := by
      refine ⟨?_, ?_, ?_, ?_, ?_, le_rfl⟩
      · show (1 : ℝ) ≤ 2 - q
        linarith
      · show (1 : ℝ) ≤ 2 - q
        linarith
      · show 2 - q = (2 - q) / 1
        rw [div_one]
      · show (1 / 2 + (1 - 1 / 2) * ((3 * q - 2) / (2 - q))) * (2 - q) = q
        field_simp
        ring
      · show (1 - 1 / 2) * (1 - (3 * q - 2) / (2 - q)) * (2 - q) = 2 * (1 - q)
        field_simp
        ring
    obtain ⟨y, hy⟩ := exists_opt (ha := ha) (c := c') (d := 1) one_pos hf'.d01_ge hf'.d02_ge
    have h1 := hbank c' hb' hf' y hy
    have h2 := hy.2 x hcons.1
    have h3 : W (ex a ha) c 1 x < W (ex a ha) c' 1 x := by
      obtain ⟨p1, p2⟩ := cons_pos (ha := ha) one_pos h01g h02g hcons.1
      have i1 : cI (ex a ha) c 1 x < cI (ex a ha) c' 1 x := by
        simp only [cI, ex, h01'', c']
        have := mul_lt_mul_of_pos_right (by linarith : 2 - b < 2 - q) hx0
        linarith
      have i2 : cP (ex a ha) c x < cP (ex a ha) c' x := by
        simp only [cP, ex, h02'', c']
        have := mul_lt_mul_of_pos_right (by linarith : 2 - b < 2 - q) hx0
        linarith
      have j1 := inv_strictAnti₀ p1 i1
      have j2 := inv_strictAnti₀ p2 i2
      rw [W_eq, W_eq]
      linarith
    linarith
  subst hbq
  have l1 : (ex a ha).R = 2 := rfl
  have l2 : (ex a ha).abar = a := rfl
  have hIx : cI (ex a ha) c 1 x = (2 - b) * x + 2 * a * (1 - x) := by
    simp only [cI, l1, l2, h01'', div_one]
  have hPx : cP (ex a ha) c x = 2 - b * x := by simp only [cP, l1, h02'']; ring
  have hx1 : x < 1 := by
    rcases eq_or_lt_of_le hcons.1.2 with h | h
    · exfalso
      have hF := foc_ge (ha := ha) one_pos h01g h02g hcons hx0
      have e1 : cI (ex a ha) c 1 x = 2 - b := by rw [hIx, h]; ring
      have e2 : cP (ex a ha) c x = 2 - b := by rw [hPx, h]; ring
      have : F (ex a ha) c 1 x = (2 - 2 * b - 2 * a) / (2 - b) ^ 2 := by
        simp only [F, l1, l2, e1, e2, h01'', h02'', div_one]; ring
      rw [this] at hF
      have : (2 - 2 * b - 2 * a) / (2 - b) ^ 2 < 0 :=
        div_neg_of_neg_of_pos (by linarith) (pow_pos (by linarith) 2)
      linarith
    · exact h
  refine ⟨rfl, rfl, ⟨hx0, hx1⟩, ?_⟩
  have hF0 : F (ex a ha) c 1 x = 0 :=
    le_antisymm (foc_le one_pos h01g h02g hcons hx1) (foc_ge one_pos h01g h02g hcons hx0)
  obtain ⟨p1, p2⟩ := cons_pos (ha := ha) one_pos h01g h02g hcons.1
  rw [hIx] at p1
  rw [hPx] at p2
  simp only [F, l1, l2, hIx, hPx, h01'', h02'', div_one] at hF0
  have m2 : (2 - b - 2) = -b := by ring
  rw [m2, div_add_div _ _ (pow_pos p1 2).ne' (pow_pos p2 2).ne', div_eq_zero_iff] at hF0
  rcases hF0 with h | h
  · linear_combination h
  · exact absurd h (mul_pos (pow_pos p1 2) (pow_pos p2 2)).ne'

/- Such equilibria exist. -/
theorem storage_exists {a q : ℝ} {ha : a ∈ Ioo (0 : ℝ) 1} (hq : 3 / 4 < q) (hq1 : q ≤ 1)
    (hlo : 1 - q < a) (hhi : a ≤ 3 / 10) : Nonempty (StorageEq (ex a ha) q) := by
  have ha0 := ha.1
  have hq0 : 0 < q := by linarith
  have h2q : (0 : ℝ) < 2 - q := by linarith
  obtain ⟨m, hm⟩ : ∃ m, m = 2 - q - 2 * a := ⟨_, rfl⟩
  have hm0 : 0 < m := by linarith
  obtain ⟨k, hk⟩ : ∃ k, k = Real.sqrt (q / m) := ⟨_, rfl⟩
  have hk2 : k ^ 2 = q / m := by rw [hk, Real.sq_sqrt (div_nonneg hq0.le hm0.le)]
  have hkm : k ^ 2 * m = q := by rw [hk2]; field_simp
  have hk0 : 0 ≤ k := by rw [hk]; exact Real.sqrt_nonneg _
  have hk1 : 1 < k := by
    have : 1 < k ^ 2 := by rw [hk2, one_lt_div hm0]; linarith
    nlinarith
  have hak : a * k < 1 := by
    have h1 : (a * k) ^ 2 < 1 := by
      have e : (a * k) ^ 2 = a ^ 2 * q / m := by rw [mul_pow, hk2]; ring
      rw [e, div_lt_one hm0, hm]
      nlinarith [mul_le_mul hhi hhi ha0.le (by norm_num : (0:ℝ) ≤ 3 / 10)]
    nlinarith [mul_nonneg ha0.le hk0]
  have hden : 0 < q + k * m := by
    have := mul_nonneg hk0 hm0.le
    linarith
  obtain ⟨x, hx⟩ : ∃ x, x = (2 - 2 * a * k) / (q + k * m) := ⟨_, rfl⟩
  have hxe : x * (q + k * m) = 2 - 2 * a * k := by rw [hx]; field_simp
  have hx0 : 0 < x := by rw [hx]; exact div_pos (by linarith) hden
  have hx1 : x < 1 := by
    rw [hx, div_lt_one hden]
    have : k * (m + 2 * a) = k * (2 - q) := by rw [hm]; ring
    have := mul_lt_mul_of_pos_right hk1 h2q
    nlinarith
  have hxm : x ∈ Icc (0 : ℝ) 1 := ⟨hx0.le, hx1.le⟩
  let c : Contract := ⟨2 - q, 2 - q, q, (3 * q - 2) / (2 - q)⟩
  have hbeta : c.beta ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by linarith) h2q.le, ?_⟩
    show (3 * q - 2) / (2 - q) ≤ 1
    rw [div_le_one h2q]; linarith
  have hf : BankFeasible (ex a ha) q 1 c := by
    refine ⟨?_, ?_, ?_, ?_, ?_, le_rfl⟩
    · show (1 : ℝ) ≤ 2 - q
      linarith
    · show (1 : ℝ) ≤ 2 - q
      linarith
    · show 2 - q = (2 - q) / 1
      rw [div_one]
    · show (1 / 2 + (1 - 1 / 2) * ((3 * q - 2) / (2 - q))) * (2 - q) = q
      field_simp
      ring
    · show (1 - 1 / 2) * (1 - (3 * q - 2) / (2 - q)) * (2 - q) = 2 * (1 - q)
      field_simp
      ring
  have l1 : (ex a ha).R = 2 := rfl
  have l2 : (ex a ha).abar = a := rfl
  have hIx : cI (ex a ha) c 1 x = (2 - q) * x + 2 * a * (1 - x) := by
    simp only [cI, l1, l2, c, div_one]
  have hPx : cP (ex a ha) c x = 2 - q * x := by simp only [cP, l1, c]; ring
  have hrel : 2 - q * x = k * ((2 - q) * x + 2 * a * (1 - x)) := by
    have : (2 - q) * x + 2 * a * (1 - x) = m * x + 2 * a := by rw [hm]; ring
    rw [this]
    have e : k * (m * x + 2 * a) = x * (k * m) + 2 * a * k := by ring
    rw [e]
    linear_combination -hxe
  have hF : F (ex a ha) c 1 x = 0 := by
    obtain ⟨p1, _⟩ := cons_pos (ha := ha) one_pos hf.d01_ge hf.d02_ge hxm
    rw [hIx] at p1
    obtain ⟨u, hu⟩ : ∃ u, u = (2 - q) * x + 2 * a * (1 - x) := ⟨_, rfl⟩
    rw [← hu] at p1 hrel hIx
    have s1 : c.d01 - 2 * a / 1 = m := by simp only [c, div_one]; rw [hm]
    have s2 : c.d02 - 2 = -q := by simp only [c]; ring
    simp only [F, l1, l2, hIx, hPx, s1, s2, hrel]
    have := p1.ne'
    have : k ≠ 0 := by linarith
    field_simp
    linear_combination hkm
  have hcons := foc_suff (ha := ha) one_pos hf.d01_ge hf.d02_ge hxm hF
  have hsup : (1 - 1 / 2) * x * c.beta * c.d01 = x * (3 * q - 2) / 2 := by
    simp only [c]; field_simp; ring
  refine ⟨⟨c, x, 1, hf, hbeta, hcons, ?_, le_rfl, ?_, fun h => absurd h (lt_irrefl 1)⟩⟩
  · intro c' hb' hf' y hy
    obtain ⟨_, _, h01, _⟩ := bank_facts hf' hb'
    have h02 : c'.d02 = c'.d01 := by
      rw [hf'.noarb, div_one]
    have hle : c'.d01 ≤ 2 - q := by
      have := hf'.requirement
      linarith
    have h1 := hcons.2 y hy.1
    have h2 : W (ex a ha) c' 1 y ≤ W (ex a ha) c 1 y := by
      obtain ⟨p1, p2⟩ := cons_pos (ha := ha) one_pos hf'.d01_ge hf'.d02_ge hy.1
      have m1 := mul_le_mul_of_nonneg_right hle hy.1.1
      have i1 : cI (ex a ha) c' 1 y ≤ cI (ex a ha) c 1 y := by
        simp only [cI, l1, l2, c]; linarith
      have i2 : cP (ex a ha) c' y ≤ cP (ex a ha) c y := by
        simp only [cP, l1, c, h02]; linarith
      have j1 := inv_anti₀ p1 i1
      have j2 := inv_anti₀ p2 i2
      rw [W_eq, W_eq]
      linarith
    linarith
  · show 1 / 2 * (1 - x) * a * (2 / 1) ≤ (1 - 1 / 2) * x * c.beta * c.d01
    rw [hsup]
    -- clearing holds because F > 0 at the share that clears with equality
    have hD : 0 < 2 * a + 3 * q - 2 := by linarith
    have : 2 * a ≤ x * (2 * a + 3 * q - 2) := by
      by_contra hcon
      rw [not_le] at hcon
      obtain ⟨x0, hx0'⟩ : ∃ x0, x0 = 2 * a / (2 * a + 3 * q - 2) := ⟨_, rfl⟩
      have hxx : x < x0 := by rw [hx0', lt_div_iff₀ hD]; exact hcon
      have poly := storage_poly (d := 1) ha0 hhi hq.le hq1 le_rfl
      -- compare the first-order condition at x and at x0
      obtain ⟨D, hDdef⟩ : ∃ D, D = 2 * a + 3 * q - 2 := ⟨_, rfl⟩
      have hDn : D ≠ 0 := by rw [hDdef]; exact hD.ne'
      have hDp : 0 < D := by rw [hDdef]; exact hD
      rw [← hDdef] at hx0'
      have hu : (2 - q) * x0 + 2 * a * (1 - x0) = 4 * q * a / D := by
        rw [hx0']; field_simp; rw [hDdef]; ring
      have hv : 2 - q * x0 = (2 * a * (2 - q) - 4 + 6 * q) / D := by
        rw [hx0']; field_simp; rw [hDdef]; ring
      have hgt : q * ((2 - q) * x0 + 2 * a * (1 - x0)) ^ 2 < m * (2 - q * x0) ^ 2 := by
        rw [hu, hv, div_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc,
          div_lt_div_iff_of_pos_right (pow_pos hDp 2), hm]
        linear_combination poly
      have mono1 : (2 - q) * x + 2 * a * (1 - x) ≤ (2 - q) * x0 + 2 * a * (1 - x0) := by
        have := mul_le_mul_of_nonneg_left hxx.le (by linarith : (0 : ℝ) ≤ m)
        rw [hm] at this
        linarith
      have mono2 : 2 - q * x0 ≤ 2 - q * x := by
        have := mul_le_mul_of_nonneg_left hxx.le hq0.le
        linarith
      have hx01 : x0 < 1 := by rw [hx0', div_lt_one hDp, hDdef]; linarith
      have v0 : 0 ≤ 2 - q * x0 := by
        have := mul_le_mul_of_nonneg_left hx01.le hq0.le
        linarith
      have u0 : 0 ≤ (2 - q) * x + 2 * a * (1 - x) := by
        have := mul_nonneg h2q.le hx0.le
        have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * a) (by linarith : (0 : ℝ) ≤ 1 - x)
        linarith
      have eqx : m * (2 - q * x) ^ 2 = q * ((2 - q) * x + 2 * a * (1 - x)) ^ 2 := by
        rw [hrel, mul_pow]
        linear_combination ((2 - q) * x + 2 * a * (1 - x)) ^ 2 * hkm
      have c1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v0 mono2 2) hm0.le
      have c2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u0 mono1 2) hq0.le
      -- m v(x)^2 ≥ m v(x0)^2 > q u(x0)^2 ≥ q u(x)^2 = m v(x)^2
      linarith
    have e : 1 / 2 * (1 - x) * a * (2 / 1) = a * (1 - x) := by ring
    rw [e]
    linarith

/- Second part, result: the share of deposits and liquidity provision L = ℓx fall as a-bar rises,
for every requirement above 3/4 and 1-q < a < a' ≤ 3/10. -/
theorem storage_falls {a a' q : ℝ} {ha : a ∈ Ioo (0 : ℝ) 1} {ha' : a' ∈ Ioo (0 : ℝ) 1}
    (hq : 3 / 4 < q) (hq1 : q ≤ 1) (hlo : 1 - q < a) (haa : a < a') (hhi : a' ≤ 3 / 10)
    (e : StorageEq (ex a ha) q) (e' : StorageEq (ex a' ha') q) :
    e'.x < e.x ∧ e'.c.ell * e'.x < e.c.ell * e.x := by
  obtain ⟨_, hl, hx, hfoc⟩ := storage_form hq hq1 hlo (by linarith) e
  obtain ⟨_, hl', hx', hfoc'⟩ := storage_form hq hq1 (by linarith) hhi e'
  have hq0 : 0 < q := by linarith
  have key : e'.x < e.x := by
    by_contra hcon
    rw [not_lt] at hcon
    obtain ⟨x, hxd⟩ : ∃ x, x = e.x := ⟨_, rfl⟩
    obtain ⟨y, hyd⟩ : ∃ y, y = e'.x := ⟨_, rfl⟩
    rw [← hxd] at hcon hx hfoc
    rw [← hyd] at hcon hx' hfoc'
    have ha0 := ha.1
    have hm : 0 < 2 - q - 2 * a' := by linarith
    have u0 : 0 ≤ (2 - q) * x + 2 * a * (1 - x) := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - q) hx.1.le
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * a) (by linarith [hx.2] : (0 : ℝ) ≤ 1 - x)
      linarith
    have mono1 : (2 - q) * x + 2 * a * (1 - x) ≤ (2 - q) * y + 2 * a' * (1 - y) := by
      have h1 := mul_le_mul_of_nonneg_left hcon (by linarith : (0 : ℝ) ≤ 2 - q - 2 * a)
      have h2 := mul_le_mul_of_nonneg_right haa.le (by linarith [hx'.2] : (0 : ℝ) ≤ 1 - y)
      linarith
    have v0 : 0 ≤ 2 - q * y := by
      have := mul_le_mul_of_nonneg_left hx'.2.le hq0.le
      linarith
    have mono2 : 2 - q * y ≤ 2 - q * x := by
      have := mul_le_mul_of_nonneg_left hcon hq0.le
      linarith
    have vpos : 0 < 2 - q * x := by
      have := mul_le_mul_of_nonneg_left hx.2.le hq0.le
      linarith
    have c1 : (2 - q - 2 * a') * (2 - q * y) ^ 2 < (2 - q - 2 * a) * (2 - q * x) ^ 2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v0 mono2 2) hm.le)
        (mul_lt_mul_of_pos_right (by linarith) (pow_pos vpos 2))
    have c2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u0 mono1 2) hq0.le
    linarith
  refine ⟨key, ?_⟩
  rw [hl, hl']
  exact mul_lt_mul_of_pos_left key hq0

/- Proposition 3(ii) as it reads in the completion, restricted to the example's family:
"when ℓ is sufficiently large, x and L increase with a-bar" (p.149). NOT about Definition 1. -/
def Proposition3ii_storage : Prop :=
  ∃ q0 < (1 : ℝ), ∀ q, q0 < q → q ≤ 1 → ∀ (a a' : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1)
    (ha' : a' ∈ Ioo (0 : ℝ) 1), 1 - q < a → a < a' → a' ≤ 3 / 10 →
    ∀ (e : StorageEq (ex a ha) q) (e' : StorageEq (ex a' ha') q), e.x ≤ e'.x

theorem proposition3ii_storage_false : ¬ Proposition3ii_storage := by
  rintro ⟨q0, hq0, h⟩
  have ha : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := quarter_mem
  have ha' : (3 / 10 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have h1 : (1 : ℝ) - 1 < 1 / 4 := by norm_num
  obtain ⟨e⟩ := storage_exists (ha := ha) (q := 1) (by norm_num) le_rfl h1 (by norm_num)
  obtain ⟨e'⟩ := storage_exists (ha := ha') (q := 1) (by norm_num) le_rfl
    (by norm_num) le_rfl
  have l := storage_falls (ha := ha) (ha' := ha') (q := 1) (by norm_num) le_rfl h1
    (by norm_num) le_rfl e e'
  have := h 1 hq0 le_rfl _ _ ha ha' h1 (by norm_num) le_rfl e e'
  linarith [l.1]

/-! ## Proposition 1(ii)-(iii) with its printed d12, read in the storage completion -/

/- p.145, part (ii): x = 1 and d12 = λR(1-q)/((1-λ)q). Part (iii): x < 1 and
d12 = R[λ(1-q)x + a-bar λ(1-x)]/[q(1-λ)x]. The other printed formulas are dropped, which only
weakens the statement. The liquidity requirement is q. -/
def Proposition1_storage : Prop :=
  ∀ P : Prim, ∃ lhat : ℝ, P.lam < lhat ∧ ∀ q ≤ 1,
    (P.lam ≤ q → q < lhat → ∃ e : StorageEq P q,
      e.x = 1 ∧ e.d12 = P.lam * P.R * (1 - q) / ((1 - P.lam) * q)) ∧
    (lhat ≤ q → ∃ e : StorageEq P q, e.x < 1 ∧
      e.d12 = P.R * (P.lam * (1 - q) * e.x + P.abar * P.lam * (1 - e.x))
        / (q * (1 - P.lam) * e.x))

/- In the completion, (3) never holds with equality in the example when q > 3/4. -/
theorem no_storage_clearing_eq (q : ℝ) (hq : 3 / 4 < q) (e : StorageEq ex0 q) :
    ex0.lam * (1 - e.x) * ex0.abar * (ex0.R / e.d12)
      ≠ (1 - ex0.lam) * e.x * e.c.beta * e.c.d01 := by
  intro h
  exact no_candidate (q := q) (by linarith)
    ⟨e.c, e.x, e.d12, e.feasible, e.consumer, e.beta_mem, h⟩ (Or.inl e.floor)

/- Part (ii): the printed d12 is below 1. -/
theorem no_storage_printed_ii (q : ℝ) (hq : 3 / 4 < q) (e : StorageEq ex0 q) :
    e.d12 ≠ ex0.lam * ex0.R * (1 - q) / ((1 - ex0.lam) * q) := by
  intro h
  have hf := e.floor
  rw [h] at hf
  have l1 : ex0.lam = 1 / 2 := rfl
  have l2 : ex0.R = 2 := rfl
  rw [l1, l2, le_div_iff₀ (by linarith)] at hf
  linarith

/- Part (iii): at d12 = 1 the printed d12 is the same as (3) with equality. -/
theorem no_storage_printed_iii (q : ℝ) (hq : 3 / 4 < q) (hq1 : q ≤ 1) (e : StorageEq ex0 q) :
    e.d12 ≠ ex0.R * (ex0.lam * (1 - q) * e.x + ex0.abar * ex0.lam * (1 - e.x))
      / (q * (1 - ex0.lam) * e.x) := by
  intro h
  obtain ⟨hd, hl, hx, _⟩ := storage_form (a := 1 / 4) (ha := quarter_mem) hq hq1
    (by linarith) (by norm_num) e
  have l1 : ex0.lam = 1 / 2 := rfl
  have l2 : ex0.R = 2 := rfl
  have l3 : ex0.abar = 1 / 4 := rfl
  obtain ⟨_, _, h01, _⟩ := bank_facts (a := 1 / 4) (ha := quarter_mem) e.feasible e.beta_mem
  have b1 := e.feasible.budget1
  change (ex0.lam + (1 - ex0.lam) * e.c.beta) * e.c.d01 = e.c.ell at b1
  apply no_storage_clearing_eq q hq e
  have hden : q * (1 - 1 / 2) * e.x ≠ 0 :=
    (mul_pos (mul_pos (by linarith) (by norm_num)) hx.1).ne'
  rw [l1, l2, l3, hd, eq_div_iff hden] at h
  rw [hd, hl] at h01
  rw [l1, hl] at b1
  rw [l1, l2, l3, hd]
  linear_combination (-1 : ℝ) * h - e.x * b1 + (e.x / 2) * h01

theorem proposition1_storage_false : ¬ Proposition1_storage := by
  intro hP
  obtain ⟨lhat, _, h⟩ := hP ex0
  by_cases hc : 1 < lhat
  · have hl : ex0.lam ≤ 1 := by norm_num [ex0, ex]
    obtain ⟨e, _, hd⟩ := (h 1 le_rfl).1 hl hc
    exact no_storage_printed_ii 1 (by norm_num) e hd
  · obtain ⟨e, _, hd⟩ := (h 1 le_rfl).2 (not_lt.mp hc)
    exact no_storage_printed_iii 1 (by norm_num) le_rfl e hd

end A23

#print axioms A23.no_equilibrium
#print axioms A23.no_candidate_high
#print axioms A23.alwaysUniqueEquilibrium_false
#print axioms A23.proposition1_false
#print axioms A23.equilibrium_at_half
#print axioms A23.storage_form
#print axioms A23.storage_exists
#print axioms A23.storage_falls
#print axioms A23.proposition3ii_storage_false
#print axioms A23.no_storage_clearing_eq
#print axioms A23.no_storage_printed_ii
#print axioms A23.no_storage_printed_iii
#print axioms A23.proposition1_storage_false
