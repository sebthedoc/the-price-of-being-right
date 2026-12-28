import Mathlib

/-! Theoretical Economics 20 (2025), 1135-1153, Proposition 4 (p. 1144): formalised statement and counterexample. -/

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-! # F7. Finster, Goldberg, Lock, "Competitive and revenue-optimal pricing with budgets",
pp. 1135-1153. Proposition 4, p. 1144. -/
namespace F7

/- p.1142: "We have m buyers [m] ..., n divisible goods [n] ...". "The seller is endowed with a
supply bundle s ∈ R^n_+". "Each buyer i ∈ [m] has a budget β_i and a valuation v_i mapping every
bundle x to a value v_i(x) ∈ R_+." A bundle is "an n-dimensional vector of nonnegative reals". -/
structure Market (m n : ℕ) where
  s : Fin n → ℝ
  β : Fin m → ℝ
  v : Fin m → (Fin n → ℝ) → ℝ

/-- p.1142: the set of bundles, R^n_+. -/
def bundles (n : ℕ) : Set (Fin n → ℝ) := Ici 0

/-- p.1142: the dot product p · x. -/
def cost {n : ℕ} (p x : Fin n → ℝ) : ℝ := ∑ j, p j * x j

variable {m n : ℕ}

/- p.1142: "We assume that v^i is concave and monotone increasing." Here "increasing" weak. -/
structure Assumptions (M : Market m n) : Prop where
  supply_nonneg : ∀ j, 0 ≤ M.s j
  budget_nonneg : ∀ i, 0 ≤ M.β i
  value_nonneg : ∀ i, ∀ x ∈ bundles n, 0 ≤ M.v i x
  concave : ∀ i, ConcaveOn ℝ (bundles n) (M.v i)
  monotone : ∀ i, MonotoneOn (M.v i) (bundles n)

/- The strongest reading: strictly increasing values, positive supply and budgets. -/
structure StrictAssumptions (M : Market m n) : Prop extends Assumptions M where
  supply_pos : ∀ j, 0 < M.s j
  budget_pos : ∀ i, 0 < M.β i
  strictMono : ∀ i, StrictMonoOn (M.v i) (bundles n)

/- p.1142: "D^i(p) := arg max_{x ∈ R^n_+, p·x ≤ β_i} (v^i(x) − p·x)". -/
def Demands (M : Market m n) (i : Fin m) (p x : Fin n → ℝ) : Prop :=
  x ∈ bundles n ∧ cost p x ≤ M.β i ∧
    ∀ y ∈ bundles n, cost p y ≤ M.β i → M.v i y - cost p y ≤ M.v i x - cost p x

/- p.1143, Definition 1: "A market outcome (p, (x^i)) is feasible if (i) the aggregate allocation
of each good j does not exceed its supply ... (ii) each buyer demands his allocation at p".
Prices are nonnegative (p.1142: "nonnegative market prices p ∈ R^n_+"). -/
def Feasible (M : Market m n) (p : Fin n → ℝ) (x : Fin m → Fin n → ℝ) : Prop :=
  (∀ j, 0 ≤ p j) ∧ (∀ j, ∑ i, x i j ≤ M.s j) ∧ ∀ i, Demands M i p (x i)

/- p.1143, Definition 3: "competitive equilibrium if it is feasible and clears the market for all
positively priced goods, so Σ_i x^i_j = s_j for all goods j with p_j > 0." -/
def IsCE (M : Market m n) (p : Fin n → ℝ) (x : Fin m → Fin n → ℝ) : Prop :=
  Feasible M p x ∧ ∀ j, 0 < p j → ∑ i, x i j = M.s j

/- p.1143: "The social welfare of an allocation (x^i) is Σ_i v^i(x^i)". -/
def welfare (M : Market m n) (x : Fin m → Fin n → ℝ) : ℝ := ∑ i, M.v i (x i)

/- p.1144, Definition 4: "constrained (utilitarian) efficient if it is feasible and maximizes
social welfare ... among all feasible outcomes." -/
def IsCEff (M : Market m n) (p : Fin n → ℝ) (x : Fin m → Fin n → ℝ) : Prop :=
  Feasible M p x ∧ ∀ q y, Feasible M q y → welfare M y ≤ welfare M x

/- p.1144, Proposition 4: "A market outcome is a competitive equilibrium if and only if it is
constrained efficient." -/
def Proposition4 : Prop :=
  ∀ (m n : ℕ) (M : Market m n), Assumptions M → ∀ p x, IsCE M p x ↔ IsCEff M p x

/-- The same statement restricted to strictly increasing values (weaker than `Proposition4`). -/
def Proposition4Strict : Prop :=
  ∀ (m n : ℕ) (M : Market m n), StrictAssumptions M → ∀ p x, IsCE M p x ↔ IsCEff M p x

/-! ## The example. `ε = 0` is the Leontief example, `ε = 1/100` the strictly increasing one. -/

def v1 (ε : ℝ) (x : Fin 2 → ℝ) : ℝ := 100 * min (x 0 / 2) (x 1) + ε * (x 0 + x 1)
def v2 (ε : ℝ) (x : Fin 2 → ℝ) : ℝ := 10 * min (x 0) (x 1 / 2) + ε * (x 0 + x 1)

def ex (ε : ℝ) : Market 2 2 where
  s := ![1, 1]
  β := ![1, 1]
  v := ![v1 ε, v2 ε]

lemma mem_bundles {x : Fin 2 → ℝ} : x ∈ bundles 2 ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  simp [bundles, Pi.le_def, Fin.forall_fin_two]

lemma cost_two (p x : Fin 2 → ℝ) : cost p x = p 0 * x 0 + p 1 * x 1 := by
  simp [cost, Fin.sum_univ_two]

lemma min_concave (c d a b x y z w : ℝ) (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    c * (a * min x y + b * min z w) + d ≤ c * min (a * x + b * z) (a * y + b * w) + d := by
  have : a * min x y + b * min z w ≤ min (a * x + b * z) (a * y + b * w) :=
    le_min (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hb))
      (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hb))
  nlinarith [mul_le_mul_of_nonneg_left this hc]

lemma ex_concave (ε : ℝ) : ∀ i, ConcaveOn ℝ (bundles 2) ((ex ε).v i) := by
  intro i
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · refine ⟨convex_Ici _, fun x _ y _ a b ha hb _ => ?_⟩
    have h := min_concave 100 (ε * (a * (x 0 + x 1) + b * (y 0 + y 1))) a b
      (x 0 / 2) (x 1) (y 0 / 2) (y 1) (by norm_num) ha hb
    have e : a * (x 0 / 2) + b * (y 0 / 2) = (a * x 0 + b * y 0) / 2 := by ring
    rw [e] at h
    simp only [ex, v1, Matrix.cons_val_zero, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    linarith
  · refine ⟨convex_Ici _, fun x _ y _ a b ha hb _ => ?_⟩
    have h := min_concave 10 (ε * (a * (x 0 + x 1) + b * (y 0 + y 1))) a b
      (x 0) (x 1 / 2) (y 0) (y 1 / 2) (by norm_num) ha hb
    have e : a * (x 1 / 2) + b * (y 1 / 2) = (a * x 1 + b * y 1) / 2 := by ring
    rw [e] at h
    simp only [ex, v2, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul, Pi.add_apply,
      Pi.smul_apply]
    linarith

lemma ex_monotone (ε : ℝ) (hε : 0 ≤ ε) : ∀ i, MonotoneOn ((ex ε).v i) (bundles 2) := by
  intro i
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> intro x _ y _ h <;>
    simp only [ex, v1, v2, Matrix.cons_val_one, Matrix.cons_val_zero] <;>
    have h0 := h 0 <;> have h1 := h 1 <;> gcongr

lemma ex_strictMono (ε : ℝ) (hε : 0 < ε) : ∀ i, StrictMonoOn ((ex ε).v i) (bundles 2) := by
  intro i x _ y _ h
  obtain ⟨hle, j, hj⟩ := Pi.lt_def.1 h
  have h0 := hle 0
  have h1 := hle 1
  have hsum : x 0 + x 1 < y 0 + y 1 := by
    revert hj
    revert j
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> intro hj <;> linarith
  have hm := mul_lt_mul_of_pos_left hsum hε
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
    simp only [ex, v1, v2, Matrix.cons_val_one, Matrix.cons_val_zero] <;>
    refine add_lt_add_of_le_of_lt ?_ hm <;> gcongr

lemma ex_value_nonneg (ε : ℝ) (hε : 0 ≤ ε) : ∀ i, ∀ x ∈ bundles 2, 0 ≤ (ex ε).v i x := by
  intro i x hx
  obtain ⟨h0, h1⟩ := mem_bundles.1 hx
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
    simp only [ex, v1, v2, Matrix.cons_val_one, Matrix.cons_val_zero] <;>
    refine add_nonneg (mul_nonneg (by norm_num) (le_min ?_ ?_)) (mul_nonneg hε ?_) <;>
    linarith

lemma ex_assumptions (ε : ℝ) (hε : 0 ≤ ε) : Assumptions (ex ε) where
  supply_nonneg := Fin.forall_fin_two.2 (by norm_num [ex])
  budget_nonneg := Fin.forall_fin_two.2 (by norm_num [ex])
  value_nonneg := ex_value_nonneg ε hε
  concave := ex_concave ε
  monotone := ex_monotone ε hε

lemma ex_strictAssumptions : StrictAssumptions (ex (1/100)) where
  toAssumptions := ex_assumptions _ (by norm_num)
  supply_pos := Fin.forall_fin_two.2 (by norm_num [ex])
  budget_pos := Fin.forall_fin_two.2 (by norm_num [ex])
  strictMono := ex_strictMono _ (by norm_num)

/-- Demand of buyer 1 over the whole budget set. -/
lemma demand1 (ε t : ℝ) (q : Fin 2 → ℝ) (hε : 0 ≤ ε) (h0 : ε ≤ q 0) (h1 : ε ≤ q 1) (ht : 0 ≤ t)
    (hq : (2 * q 0 + q 1) * t = 1) (hb : 2 * q 0 + q 1 ≤ 100 + 3 * ε) :
    Demands (ex ε) 0 q ![2 * t, t] := by
  have hβ : (ex ε).β 0 = 1 := rfl
  have hv : (ex ε).v 0 = v1 ε := rfl
  have hx : min (2 * t / 2) t = t := by rw [show 2 * t / 2 = t by ring, min_self]
  have hc : cost q ![2 * t, t] = 1 := by
    rw [cost_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination hq
  refine ⟨mem_bundles.2 (by simp; linarith), by rw [hc, hβ], fun y hy hyc => ?_⟩
  obtain ⟨hy0, hy1⟩ := mem_bundles.1 hy
  rw [hc, hv]
  rw [hβ, cost_two] at hyc
  simp only [v1, Matrix.cons_val_zero, Matrix.cons_val_one, hx, cost_two]
  set k := min (y 0 / 2) (y 1) with hk
  have k0 : 0 ≤ k := le_min (by linarith) hy1
  have k1 : 2 * k ≤ y 0 := by have := min_le_left (y 0 / 2) (y 1); linarith
  have k2 : k ≤ y 1 := min_le_right _ _
  have A : (q 0 - ε) * (2 * k) + (q 1 - ε) * k ≤ (q 0 - ε) * y 0 + (q 1 - ε) * y 1 :=
    add_le_add (mul_le_mul_of_nonneg_left k1 (by linarith))
      (mul_le_mul_of_nonneg_left k2 (by linarith))
  have B : q 0 * (2 * k) + q 1 * k ≤ q 0 * y 0 + q 1 * y 1 :=
    add_le_add (mul_le_mul_of_nonneg_left k1 (by linarith))
      (mul_le_mul_of_nonneg_left k2 (by linarith))
  have hpos : 0 < 2 * q 0 + q 1 := by
    rcases lt_or_ge 0 (2 * q 0 + q 1) with h | h
    · exact h
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg h ht]
  have kt : k ≤ t := by
    by_contra h
    have := mul_lt_mul_of_pos_left (not_le.1 h) hpos
    nlinarith
  have C := mul_le_mul_of_nonneg_left kt
    (show 0 ≤ 100 + 3 * ε - (2 * q 0 + q 1) by linarith)
  nlinarith

/-- Demand of buyer 2 over the whole budget set. -/
lemma demand2 (ε t : ℝ) (q : Fin 2 → ℝ) (hε : 0 ≤ ε) (h0 : ε ≤ q 0) (h1 : ε ≤ q 1) (ht : 0 ≤ t)
    (hq : (q 0 + 2 * q 1) * t = 1) (hb : q 0 + 2 * q 1 ≤ 10 + 3 * ε) :
    Demands (ex ε) 1 q ![t, 2 * t] := by
  have hβ : (ex ε).β 1 = 1 := rfl
  have hv : (ex ε).v 1 = v2 ε := rfl
  have hx : min t (2 * t / 2) = t := by rw [show 2 * t / 2 = t by ring, min_self]
  have hc : cost q ![t, 2 * t] = 1 := by
    rw [cost_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination hq
  refine ⟨mem_bundles.2 (by simp; linarith), by rw [hc, hβ], fun y hy hyc => ?_⟩
  obtain ⟨hy0, hy1⟩ := mem_bundles.1 hy
  rw [hc, hv]
  rw [hβ, cost_two] at hyc
  simp only [v2, Matrix.cons_val_zero, Matrix.cons_val_one, hx, cost_two]
  set k := min (y 0) (y 1 / 2) with hk
  have k0 : 0 ≤ k := le_min hy0 (by linarith)
  have k1 : k ≤ y 0 := min_le_left _ _
  have k2 : 2 * k ≤ y 1 := by have := min_le_right (y 0) (y 1 / 2); linarith
  have A : (q 0 - ε) * k + (q 1 - ε) * (2 * k) ≤ (q 0 - ε) * y 0 + (q 1 - ε) * y 1 :=
    add_le_add (mul_le_mul_of_nonneg_left k1 (by linarith))
      (mul_le_mul_of_nonneg_left k2 (by linarith))
  have B : q 0 * k + q 1 * (2 * k) ≤ q 0 * y 0 + q 1 * y 1 :=
    add_le_add (mul_le_mul_of_nonneg_left k1 (by linarith))
      (mul_le_mul_of_nonneg_left k2 (by linarith))
  have hpos : 0 < q 0 + 2 * q 1 := by
    rcases lt_or_ge 0 (q 0 + 2 * q 1) with h | h
    · exact h
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg h ht]
  have kt : k ≤ t := by
    by_contra h
    have := mul_lt_mul_of_pos_left (not_le.1 h) hpos
    nlinarith
  have C := mul_le_mul_of_nonneg_left kt
    (show 0 ≤ 10 + 3 * ε - (q 0 + 2 * q 1) by linarith)
  nlinarith

def pE : Fin 2 → ℝ := ![1, 1]
def xE : Fin 2 → Fin 2 → ℝ := ![![2/3, 1/3], ![1/3, 2/3]]

lemma ex_CE (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : IsCE (ex ε) pE xE := by
  have d1 : Demands (ex ε) 0 pE ![2 * (1/3), 1/3] :=
    demand1 ε (1/3) pE h0 (by simpa [pE]) (by simpa [pE]) (by norm_num) (by norm_num [pE])
      (by norm_num [pE]; linarith)
  have d2 : Demands (ex ε) 1 pE ![1/3, 2 * (1/3)] :=
    demand2 ε (1/3) pE h0 (by simpa [pE]) (by simpa [pE]) (by norm_num) (by norm_num [pE])
      (by norm_num [pE]; linarith)
  refine ⟨⟨Fin.forall_fin_two.2 (by norm_num [pE]),
    Fin.forall_fin_two.2 (by norm_num [Fin.sum_univ_two, xE, ex]),
    Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩,
    fun j _ => by revert j; exact Fin.forall_fin_two.2 (by norm_num [Fin.sum_univ_two, xE, ex])⟩
  · have e : xE 0 = ![2 * (1/3), 1/3] := by norm_num [xE]
    rw [e]; exact d1
  · have e : xE 1 = ![1/3, 2 * (1/3)] := by norm_num [xE]
    rw [e]; exact d2

lemma outcome_feasible (ε t u : ℝ) (q : Fin 2 → ℝ) (hε : 0 ≤ ε)
    (h0 : ε ≤ q 0) (h1 : ε ≤ q 1) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hqt : (2 * q 0 + q 1) * t = 1) (hqu : (q 0 + 2 * q 1) * u = 1)
    (hb1 : 2 * q 0 + q 1 ≤ 100 + 3 * ε) (hb2 : q 0 + 2 * q 1 ≤ 10 + 3 * ε)
    (s1 : 2 * t + u ≤ 1) (s2 : t + 2 * u ≤ 1) :
    Feasible (ex ε) q ![![2 * t, t], ![u, 2 * u]] := by
  refine ⟨Fin.forall_fin_two.2 ⟨by linarith, by linarith⟩,
    Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · simpa [Fin.sum_univ_two, ex] using s1
  · simpa [Fin.sum_univ_two, ex] using s2
  · simpa using demand1 ε t q hε h0 h1 ht hqt hb1
  · simpa using demand2 ε u q hε h0 h1 hu hqu hb2

/- Strictly increasing case: prices (1/50, 129/50). -/
def qS : Fin 2 → ℝ := ![1/50, 129/50]
def yS : Fin 2 → Fin 2 → ℝ := ![![2 * (50/131), 50/131], ![50/259, 2 * (50/259)]]

lemma yS_feasible : Feasible (ex (1/100)) qS yS :=
  outcome_feasible _ (50/131) (50/259) qS (by norm_num) (by norm_num [qS]) (by norm_num [qS])
    (by norm_num) (by norm_num) (by norm_num [qS]) (by norm_num [qS]) (by norm_num [qS])
    (by norm_num [qS]) (by norm_num) (by norm_num)

/- Weakly increasing case: prices (0, 5/2). -/
def qW : Fin 2 → ℝ := ![0, 5/2]
def yW : Fin 2 → Fin 2 → ℝ := ![![2 * (2/5), 2/5], ![1/5, 2 * (1/5)]]

lemma yW_feasible : Feasible (ex 0) qW yW :=
  outcome_feasible _ (2/5) (1/5) qW (by norm_num) (by norm_num [qW]) (by norm_num [qW])
    (by norm_num) (by norm_num) (by norm_num [qW]) (by norm_num [qW]) (by norm_num [qW])
    (by norm_num [qW]) (by norm_num) (by norm_num)

lemma welfare_two (ε : ℝ) (x : Fin 2 → Fin 2 → ℝ) :
    welfare (ex ε) x = v1 ε (x 0) + v2 ε (x 1) := by
  simp [welfare, Fin.sum_univ_two, ex]

lemma welfare_CE (ε : ℝ) : welfare (ex ε) xE = 110/3 + 2 * ε := by
  rw [welfare_two]; norm_num [v1, v2, xE]; ring

lemma welfare_yS : welfare (ex (1/100)) yS = 1361085/33929 := by
  rw [welfare_two]; norm_num [v1, v2, yS]

lemma welfare_yW : welfare (ex 0) yW = 42 := by
  rw [welfare_two]; norm_num [v1, v2, yW]

/-- Strictly increasing values: a competitive equilibrium that is not constrained efficient. -/
theorem strict_CE_not_CEff : IsCE (ex (1/100)) pE xE ∧ ¬ IsCEff (ex (1/100)) pE xE := by
  refine ⟨ex_CE _ (by norm_num) (by norm_num), fun h => ?_⟩
  have := h.2 qS yS yS_feasible
  rw [welfare_yS, welfare_CE] at this
  norm_num at this

theorem proposition4Strict_false : ¬ Proposition4Strict := fun h =>
  strict_CE_not_CEff.2 ((h 2 2 _ ex_strictAssumptions pE xE).1 strict_CE_not_CEff.1)

theorem proposition4_false : ¬ Proposition4 := fun h =>
  proposition4Strict_false fun m n M hM => h m n M hM.toAssumptions

/-! ### Both directions fail in the Leontief case `ε = 0` -/

/-- Every feasible outcome has welfare at most 42. -/
lemma welfare_le_42 (q : Fin 2 → ℝ) (y : Fin 2 → Fin 2 → ℝ) (h : Feasible (ex 0) q y) :
    welfare (ex 0) y ≤ 42 := by
  obtain ⟨hq, hs, hd⟩ := h
  have q0 := hq 0
  have q1 := hq 1
  obtain ⟨n1, c1, -⟩ := hd 0
  obtain ⟨n2, c2, o2⟩ := hd 1
  obtain ⟨y00, y01⟩ := mem_bundles.1 n1
  obtain ⟨y10, y11⟩ := mem_bundles.1 n2
  have hβ1 : (ex 0).β 0 = 1 := rfl
  have hβ2 : (ex 0).β 1 = 1 := rfl
  have hv2 : (ex 0).v 1 = v2 0 := rfl
  rw [hβ1, cost_two] at c1
  rw [hβ2, cost_two] at c2
  have s0 : y 0 0 + y 1 0 ≤ 1 := by simpa [Fin.sum_univ_two, ex] using hs 0
  have s1 : y 0 1 + y 1 1 ≤ 1 := by simpa [Fin.sum_univ_two, ex] using hs 1
  rw [welfare_two]
  simp only [v1, v2, zero_mul, add_zero]
  set m1 := min (y 0 0 / 2) (y 0 1) with hm1
  set m2 := min (y 1 0) (y 1 1 / 2) with hm2
  have a0 : 0 ≤ m1 := le_min (by linarith) y01
  have b0 : 0 ≤ m2 := le_min y10 (by linarith)
  have a1 : 2 * m1 ≤ y 0 0 := by have := min_le_left (y 0 0 / 2) (y 0 1); linarith
  have a2 : m1 ≤ y 0 1 := min_le_right _ _
  have b1 : m2 ≤ y 1 0 := min_le_left _ _
  have b2 : 2 * m2 ≤ y 1 1 := by have := min_le_right (y 1 0) (y 1 1 / 2); linarith
  have A1 : (2 * q 0 + q 1) * m1 ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left a1 q0, mul_le_mul_of_nonneg_left a2 q1]
  have B1 : (q 0 + 2 * q 1) * m2 ≤ q 0 * y 1 0 + q 1 * y 1 1 := by
    nlinarith [mul_le_mul_of_nonneg_left b1 q0, mul_le_mul_of_nonneg_left b2 q1]
  -- `b` is the price of one Leontief unit of buyer 2.
  have bpos : 0 < q 0 + 2 * q 1 := by
    by_contra hb
    have z0 : q 0 = 0 := by linarith
    have z1 : q 1 = 0 := by linarith
    have := o2 ![m2 + 1, 2 * (m2 + 1)] (mem_bundles.2 (by simp; linarith))
      (by rw [cost_two, z0, z1, hβ2]; simp)
    rw [hv2] at this
    simp only [v2, zero_mul, add_zero, cost_two, z0, z1, Matrix.cons_val_zero,
      Matrix.cons_val_one, ← hm2, sub_zero] at this
    rw [show 2 * (m2 + 1) / 2 = m2 + 1 by ring, min_self] at this
    linarith
  rcases lt_or_ge (q 0 + 2 * q 1) 10 with hb | hb
  · set t := (q 0 + 2 * q 1)⁻¹ with ht
    have bt : (q 0 + 2 * q 1) * t = 1 := mul_inv_cancel₀ bpos.ne'
    have t0 : 0 ≤ t := inv_nonneg.2 bpos.le
    have hct : cost q ![t, 2 * t] = 1 := by
      rw [cost_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination bt
    have := o2 ![t, 2 * t] (mem_bundles.2 (by simp; linarith)) (by rw [hct, hβ2])
    rw [hv2, hct] at this
    simp only [v2, zero_mul, add_zero, cost_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← hm2] at this
    rw [show 2 * t / 2 = t by ring, min_self] at this
    have m2t : t ≤ m2 := by
      by_contra hlt
      have := mul_lt_mul_of_pos_left (not_le.1 hlt) (show 0 < 10 - (q 0 + 2 * q 1) by linarith)
      nlinarith
    have half : m1 ≤ 2 * m2 := by
      by_contra hlt
      have h1 : (q 0 + 2 * q 1) * m1 ≤ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right
          (show q 0 + 2 * q 1 ≤ 2 * (2 * q 0 + q 1) by linarith) a0]
      have h2 := mul_lt_mul_of_pos_left (show 2 * t < m1 by linarith [not_le.1 hlt]) bpos
      nlinarith
    linarith
  · have h1 : m2 ≤ 1 / 10 := by
      nlinarith [mul_le_mul_of_nonneg_right hb b0]
    have h2 : m1 ≤ 1 / 5 := by
      have : 5 ≤ 2 * q 0 + q 1 := by linarith
      nlinarith [mul_le_mul_of_nonneg_right this a0]
    linarith

/-- Weakly increasing values: a constrained efficient outcome that is not an equilibrium. -/
theorem weak_CEff_not_CE : IsCEff (ex 0) qW yW ∧ ¬ IsCE (ex 0) qW yW := by
  refine ⟨⟨yW_feasible, fun q y h => ?_⟩, fun h => ?_⟩
  · rw [welfare_yW]; exact welfare_le_42 q y h
  · have := h.2 1 (by norm_num [qW])
    norm_num [Fin.sum_univ_two, yW, ex] at this

theorem weak_CE_not_CEff : IsCE (ex 0) pE xE ∧ ¬ IsCEff (ex 0) pE xE := by
  refine ⟨ex_CE _ le_rfl (by norm_num), fun h => ?_⟩
  have := h.2 qW yW yW_feasible
  rw [welfare_yW, welfare_CE] at this
  norm_num at this

end F7

end

#print axioms F7.proposition4_false
#print axioms F7.proposition4Strict_false
#print axioms F7.strict_CE_not_CEff
#print axioms F7.weak_CE_not_CEff
#print axioms F7.weak_CEff_not_CE
