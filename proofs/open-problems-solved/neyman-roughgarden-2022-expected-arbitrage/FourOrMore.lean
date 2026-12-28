import Mathlib

/-!
# Paying four or more experts without expected arbitrage: two partial results

Definitions follow Neyman and Roughgarden, Strictly Proper Contract Functions Can Be
Arbitrage-Free, arXiv:2109.01308, Section 5. The question for four or more experts, with
reports ranging over the whole simplex, is not answered here.

* `exists_free_on_finite_report_set`: if reports (and hence beliefs) are restricted to a finite
  set `X`, then for every number of experts and outcomes there is a payment rule that is
  strictly proper on `X` and admits no expected arbitrage within `X`.
* `linearRule_admits_expected_arbitrage`: for four or more experts, no strictly proper rule
  `Π i = ∑ l, A i l * brier (p l)` is free of expected arbitrage, whatever the signs and sums
  of the weights `A i l`.
-/

open scoped BigOperators

namespace NeymanRoughgarden

/-- The probability simplex `Δ_n`. -/
def Simplex (n : ℕ) := { p : Fin n → ℝ // (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 }

/-- A multi-expert contract function `Π : (Δ_n)^m × [n] → ℝ^m`. -/
abbrev ContractFunction (m n : ℕ) := (Fin m → Simplex n) → Fin n → Fin m → ℝ

/-- A single-expert scoring rule `s : Δ_n × [n] → ℝ` is strictly proper if reporting the true
belief uniquely maximizes expected score on `Δ_n`. -/
def StrictlyProperRule {n : ℕ} (s : Simplex n → Fin n → ℝ) : Prop :=
  ∀ (b x : Simplex n), x ≠ b →
    ∑ j, b.val j * s x j < ∑ j, b.val j * s b j

/-- Weak inequality corollary of strict propriety. -/
lemma StrictlyProperRule.le {n : ℕ} {s : Simplex n → Fin n → ℝ}
    (hs : StrictlyProperRule s) (b x : Simplex n) :
    ∑ j, b.val j * s x j ≤ ∑ j, b.val j * s b j := by
  by_cases h : x = b
  · subst h; exact le_rfl
  · exact le_of_lt (hs b x h)

/-- A contract function `Π` is strictly proper if each expert `i`'s reward uniquely maximizes
expert `i`'s expected score at their true belief `b`, for any fixed reports `p_{-i}` of others. -/
def StrictlyProper {m n : ℕ} (cf : ContractFunction m n) : Prop :=
  ∀ (i : Fin m) (b x : Simplex n) (P : Fin m → Simplex n),
    x ≠ b →
    ∑ j, b.val j * cf (Function.update P i x) j i <
      ∑ j, b.val j * cf (Function.update P i b) j i

/-- Definition 5.1 (Neyman & Roughgarden 2022): `cf` admits expected arbitrage if some coalition
`C ⊆ [m]` can deviate from `P` to `Q` (agreeing outside `C`) so that every `i ∈ C` weakly
expects at least as large a coalition total reward, and some `i ∈ C` strictly does. -/
def AdmitsExpectedArbitrage {m n : ℕ} (cf : ContractFunction m n) : Prop :=
  ∃ (C : Finset (Fin m)) (P Q : Fin m → Simplex n),
    (∀ i, i ∉ C → P i = Q i) ∧
    (∀ i ∈ C,
      ∑ j, (P i).val j * ∑ k ∈ C, cf P j k ≤
      ∑ j, (P i).val j * ∑ k ∈ C, cf Q j k) ∧
    (∃ i ∈ C,
      ∑ j, (P i).val j * ∑ k ∈ C, cf P j k <
      ∑ j, (P i).val j * ∑ k ∈ C, cf Q j k)

/-- `cf` is free of expected arbitrage if it does not admit expected arbitrage. -/
def FreeOfExpectedArbitrage {m n : ℕ} (cf : ContractFunction m n) : Prop :=
  ¬ AdmitsExpectedArbitrage cf

/-! ### The quadratic (Brier) scoring rule -/

/-- The quadratic (Brier) scoring rule `s_quad(p; j) = 2 p_j - ∑ l, p_l^2`. -/
def brier (n : ℕ) (p : Simplex n) (j : Fin n) : ℝ :=
  2 * p.val j - ∑ l, (p.val l) ^ 2

/-- Exact expected-score gap identity for the Brier scoring rule. -/
lemma brier_expected_diff {n : ℕ} (b x : Simplex n) :
    ∑ j, b.val j * (brier n b j - brier n x j) =
      ∑ j, (b.val j - x.val j) ^ 2 := by
  have hb : ∑ j, b.val j = 1 := b.property.2
  calc
    ∑ j, b.val j * (brier n b j - brier n x j)
        = ∑ j, b.val j * (2 * b.val j - 2 * x.val j -
            ∑ l, (b.val l) ^ 2 + ∑ l, (x.val l) ^ 2) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [brier]; ring
    _ = 2 * ∑ j, (b.val j) ^ 2 - 2 * ∑ j, b.val j * x.val j -
          (∑ j, b.val j) * (∑ l, (b.val l) ^ 2) +
          (∑ j, b.val j) * (∑ l, (x.val l) ^ 2) := by
          simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          have h1 : ∑ j, b.val j * (2 * b.val j) = 2 * ∑ j, (b.val j) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          have h2 : ∑ j, b.val j * (2 * x.val j) = 2 * ∑ j, b.val j * x.val j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          have h3 : ∑ j, b.val j * ∑ l, (b.val l) ^ 2 = (∑ j, b.val j) * ∑ l, (b.val l) ^ 2 := by
            rw [Finset.sum_mul]
          have h4 : ∑ j, b.val j * ∑ l, (x.val l) ^ 2 = (∑ j, b.val j) * ∑ l, (x.val l) ^ 2 := by
            rw [Finset.sum_mul]
          rw [h1, h2, h3, h4]
    _ = ∑ j, (b.val j) ^ 2 - 2 * ∑ j, b.val j * x.val j + ∑ j, (x.val j) ^ 2 := by
          rw [hb]; ring
    _ = ∑ j, (b.val j - x.val j) ^ 2 := by
          have : ∀ j : Fin n, (b.val j - x.val j) ^ 2 =
              (b.val j) ^ 2 - 2 * (b.val j * x.val j) + (x.val j) ^ 2 := fun j => by ring
          simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- The Brier scoring rule is strictly proper on `Δ_n` for every `n`. -/
theorem brier_strictlyProperRule (n : ℕ) : StrictlyProperRule (brier n) := by
  intro b x hne
  have hdiff : ∑ j, b.val j * brier n b j - ∑ j, b.val j * brier n x j =
      ∑ j, (b.val j - x.val j) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    simpa [mul_sub] using brier_expected_diff b x
  have hpos : 0 < ∑ j, (b.val j - x.val j) ^ 2 := by
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (b.val j - x.val j) ^ 2 :=
      fun j _ => sq_nonneg _
    have hle : 0 ≤ ∑ j, (b.val j - x.val j) ^ 2 := Finset.sum_nonneg hnonneg
    refine lt_of_le_of_ne hle (fun hzero => hne ?_)
    have hzero' : ∑ j, (b.val j - x.val j) ^ 2 = 0 := hzero.symm
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero'
    apply Subtype.ext
    funext j
    have hj := hall j (Finset.mem_univ j)
    have hsub : b.val j - x.val j = 0 := sq_eq_zero_iff.mp hj
    linarith
  linarith

/-- The point `(t, 1 - t)` of the binary simplex. -/
def binPt (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Simplex 2 :=
  ⟨fun j => if j = 0 then t else 1 - t,
   fun j => by fin_cases j <;> simp <;> linarith,
   by simp [Fin.sum_univ_two]⟩

/-! ## Finitely many possible reports -/

/-- Strict propriety when all reports and beliefs lie in `X`. -/
def StrictlyProperOn {m n : ℕ} (X : Finset (Simplex n)) (cf : ContractFunction m n) : Prop :=
  ∀ (i : Fin m) (b x : Simplex n) (P : Fin m → Simplex n),
    b ∈ X → x ∈ X → (∀ k, P k ∈ X) → x ≠ b →
    ∑ j, b.val j * cf (Function.update P i x) j i <
      ∑ j, b.val j * cf (Function.update P i b) j i

/-- Expected arbitrage when all reports and beliefs lie in `X`. -/
def AdmitsExpectedArbitrageOn {m n : ℕ} (X : Finset (Simplex n))
    (cf : ContractFunction m n) : Prop :=
  ∃ (C : Finset (Fin m)) (P Q : Fin m → Simplex n),
    (∀ k, P k ∈ X) ∧ (∀ k, Q k ∈ X) ∧
    (∀ i, i ∉ C → P i = Q i) ∧
    (∀ i ∈ C,
      ∑ j, (P i).val j * ∑ k ∈ C, cf P j k ≤
      ∑ j, (P i).val j * ∑ k ∈ C, cf Q j k) ∧
    (∃ i ∈ C,
      ∑ j, (P i).val j * ∑ k ∈ C, cf P j k <
      ∑ j, (P i).val j * ∑ k ∈ C, cf Q j k)

/-- A direction `w` whose inner product separates the finitely many points of `X`. -/
lemma exists_separating {n : ℕ} (X : Finset (Simplex n)) :
    ∃ w : Fin n → ℝ, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∑ j, w j * x.val j ≠ ∑ j, w j * y.val j := by
  classical
  let poly : Simplex n → Polynomial ℝ := fun x => ∑ j : Fin n, Polynomial.monomial j.val (x.val j)
  have hinj : ∀ x y, poly x = poly y → x = y := by
    intro x y h
    apply Subtype.ext
    funext j
    have hc : ∀ z : Simplex n, (poly z).coeff j.val = z.val j := by
      intro z
      show (∑ i : Fin n, Polynomial.monomial i.val (z.val i)).coeff j.val = z.val j
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
      · exact Polynomial.coeff_monomial_same _ _
      · intro i _ hi
        exact Polynomial.coeff_monomial_of_ne _ (fun e => hi (Fin.val_injective e.symm))
      · simp
    rw [← hc x, ← hc y, h]
  let bad : Polynomial ℝ := ∏ z ∈ X.offDiag, (poly z.1 - poly z.2)
  have hbad : bad ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun z hz h => ?_
    exact (Finset.mem_offDiag.mp hz).2.2 (hinj _ _ (sub_eq_zero.mp h))
  obtain ⟨t, ht⟩ := Polynomial.exists_eval_ne_zero_of_natDegree_lt_card bad hbad
    (lt_of_lt_of_le Cardinal.natCast_lt_aleph0 (Cardinal.aleph0_le_mk ℝ))
  refine ⟨fun j => t ^ j.val, fun x hx y hy hxy h => ht ?_⟩
  have heval : ∀ z : Simplex n, (poly z).eval t = ∑ j, t ^ j.val * z.val j := by
    intro z
    show (∑ i : Fin n, Polynomial.monomial i.val (z.val i)).eval t = _
    rw [Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.eval_monomial, mul_comm]
  show (∏ z ∈ X.offDiag, (poly z.1 - poly z.2)).eval t = 0
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (i := (x, y)) (Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩) ?_
  simp [heval, h]

/-- A finite set of reals has a positive lower bound for its strict differences and an upper
bound for all its differences. -/
lemma exists_gap_and_bound (S : Finset ℝ) :
    ∃ g M : ℝ, 0 < g ∧ 0 ≤ M ∧ (∀ a ∈ S, ∀ b ∈ S, a < b → g ≤ b - a) ∧
      (∀ a ∈ S, ∀ b ∈ S, b - a ≤ M) := by
  classical
  let D : Finset ℝ := (S ×ˢ S).image fun z => z.2 - z.1
  have hD : ∀ a ∈ S, ∀ b ∈ S, b - a ∈ D := fun a ha b hb =>
    Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  let G : Finset ℝ := insert 1 (D.filter fun d => 0 < d)
  have hG : G.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨G.min' hG, ∑ d ∈ D, |d|, ?_, Finset.sum_nonneg fun d _ => abs_nonneg d, ?_, ?_⟩
  · have h := G.min'_mem hG
    rcases Finset.mem_insert.mp h with h | h
    · rw [h]; norm_num
    · exact (Finset.mem_filter.mp h).2
  · intro a ha b hb hab
    exact G.min'_le _ (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨hD a ha b hb, sub_pos.mpr hab⟩))
  · intro a ha b hb
    exact le_trans (le_abs_self _)
      (Finset.single_le_sum (f := fun d => |d|) (fun d _ => abs_nonneg d) (hD a ha b hb))

/-- Expert `i` is paid `exp (lam * ∑ l, w · p l) * (w j - w · p i + δ)` on outcome `j`. -/
noncomputable def expRule {m n : ℕ} (w : Fin n → ℝ) (lam δ : ℝ) : ContractFunction m n :=
  fun P j i => Real.exp (lam * ∑ l, ∑ t, w t * (P l).val t) *
    (w j - ∑ t, w t * (P i).val t + δ)

/-- Expected total of a coalition under `expRule`, by a member with belief `b`. -/
lemma expRule_expected {m n : ℕ} (w : Fin n → ℝ) (lam δ : ℝ) (C : Finset (Fin m))
    (R : Fin m → Simplex n) (b : Simplex n) :
    ∑ j, b.val j * ∑ k ∈ C, expRule w lam δ R j k =
      Real.exp (lam * ∑ l, ∑ t, w t * (R l).val t) *
        ∑ k ∈ C, ((∑ t, w t * b.val t) - (∑ t, w t * (R k).val t) + δ) := by
  have hb : ∑ j, b.val j = 1 := b.property.2
  have h1 : ∀ k, ∑ j, b.val j * expRule w lam δ R j k =
      Real.exp (lam * ∑ l, ∑ t, w t * (R l).val t) *
        ((∑ t, w t * b.val t) - (∑ t, w t * (R k).val t) + δ) := by
    intro k
    set E := Real.exp (lam * ∑ l, ∑ t, w t * (R l).val t) with hE
    set r := ∑ t, w t * (R k).val t with hr
    have : ∀ j, b.val j * expRule w lam δ R j k =
        E * (w j * b.val j) + E * (δ - r) * b.val j := by
      intro j; simp only [expRule, ← hE, ← hr]; ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hb]
    ring
  refine (Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _).trans ?_
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (Finset.mul_sum _ _ _).symm
  exact Finset.sum_congr rfl fun k _ => h1 k

/-- With finitely many possible reports there is, for any number of experts and outcomes, a rule
that is strictly proper and admits no expected arbitrage. -/
theorem exists_free_on_finite_report_set (m n : ℕ) (X : Finset (Simplex n)) :
    ∃ cf : ContractFunction m n, StrictlyProperOn X cf ∧ ¬ AdmitsExpectedArbitrageOn X cf := by
  classical
  obtain ⟨w, hw⟩ := exists_separating X
  let v : Simplex n → ℝ := fun x => ∑ t, w t * x.val t
  obtain ⟨g₁, M, hg₁, hM, hgap₁, hbd⟩ := exists_gap_and_bound (X.image v)
  let K : Finset ℝ :=
    (Fintype.piFinset fun _ : Fin m => X).image fun R => ∑ l, v (R l)
  obtain ⟨g₂, _, hg₂, -, hgap₂, -⟩ := exists_gap_and_bound K
  -- a gap that serves both single reports and totals
  obtain ⟨g₃, _, hg₃, -, hgap₃, -⟩ := exists_gap_and_bound
    ((Finset.range (m + 1)).biUnion fun _ => K)
  let δ : ℝ := g₃ / (2 * (m + 1))
  have hδ : 0 < δ := by positivity
  let B : ℝ := 2 * (m + 1) * (M + δ) / g₃ + (M + δ) / δ + 1
  have hB1 : (M + δ) / δ < B := by
    have : 0 ≤ 2 * (m + 1) * (M + δ) / g₃ := by positivity
    simp only [B]; linarith
  have hB2 : 2 * (m + 1) * (M + δ) / g₃ < B := by
    have : 0 ≤ (M + δ) / δ := by positivity
    simp only [B]; linarith
  have hBpos : 0 < B := lt_of_le_of_lt (by positivity) hB1
  let lam : ℝ := B / g₂
  have hlam : 0 < lam := by positivity
  have hK : ∀ R : Fin m → Simplex n, (∀ k, R k ∈ X) → (∑ l, v (R l)) ∈ K := fun R hR =>
    Finset.mem_image.mpr ⟨R, Fintype.mem_piFinset.mpr hR, rfl⟩
  have hK' : ∀ R : Fin m → Simplex n, (∀ k, R k ∈ X) →
      (∑ l, v (R l)) ∈ (Finset.range (m + 1)).biUnion fun _ => K := fun R hR =>
    Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos m), hK R hR⟩
  -- the exponential factor separates different totals
  have hexp : ∀ s t : ℝ, s ∈ K → t ∈ K → s < t →
      B * Real.exp (lam * s) < Real.exp (lam * t) := by
    intro s t hs ht hst
    have h1 : B ≤ lam * (t - s) := by
      have h := mul_le_mul_of_nonneg_left (hgap₂ s hs t ht hst) hlam.le
      have e : lam * g₂ = B := div_mul_cancel₀ B hg₂.ne'
      linarith
    have h2 : B < Real.exp (lam * (t - s)) := by
      have := Real.add_one_le_exp (lam * (t - s)); linarith
    have h3 : Real.exp (lam * t) = Real.exp (lam * (t - s)) * Real.exp (lam * s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h3]
    exact mul_lt_mul_of_pos_right h2 (Real.exp_pos _)
  -- some member of the coalition strictly loses whenever the total of reports changes
  have key : ∀ (C : Finset (Fin m)) (P Q : Fin m → Simplex n), (∀ k, P k ∈ X) → (∀ k, Q k ∈ X) →
      (∀ i, i ∉ C → P i = Q i) → (∑ l, v (P l)) ≠ (∑ l, v (Q l)) →
      ∃ i ∈ C, ∑ j, (P i).val j * ∑ k ∈ C, expRule w lam δ Q j k <
        ∑ j, (P i).val j * ∑ k ∈ C, expRule w lam δ P j k := by
    intro C P Q hP hQ hPQ hne
    have hdiff : (∑ l, v (Q l)) - (∑ l, v (P l)) = ∑ k ∈ C, (v (Q k) - v (P k)) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.sum_subset (Finset.subset_univ C) fun i _ hi => ?_).symm
      rw [hPQ i hi, sub_self]
    have hC : C.Nonempty := by
      rcases C.eq_empty_or_nonempty with h | h
      · rw [h, Finset.sum_empty] at hdiff
        exact absurd (sub_eq_zero.mp hdiff).symm hne
      · exact h
    have hcard1 : (1 : ℝ) ≤ C.card := by exact_mod_cast hC.card_pos
    have hcardm : (C.card : ℝ) ≤ m := by
      have h := Finset.card_le_univ C
      rw [Fintype.card_fin] at h
      exact_mod_cast h
    have hvX : ∀ x ∈ X, v x ∈ X.image v := fun x hx => Finset.mem_image_of_mem v hx
    have hsum : ∀ (i : Fin m) (R : Fin m → Simplex n),
        ∑ j, (P i).val j * ∑ k ∈ C, expRule w lam δ R j k =
          Real.exp (lam * ∑ l, v (R l)) * ∑ k ∈ C, (v (P i) - v (R k) + δ) :=
      fun i R => expRule_expected w lam δ C R (P i)
    have hupper : ∀ (i : Fin m) (R : Fin m → Simplex n), (∀ k, R k ∈ X) →
        ∑ k ∈ C, (v (P i) - v (R k) + δ) ≤ C.card * (M + δ) := by
      intro i R hR
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul C _ _ fun k _ => ?_
      have := hbd _ (hvX _ (hR k)) _ (hvX _ (hP i))
      linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- the total rises: the member with the lowest report loses
      obtain ⟨a, haC, ha⟩ := Finset.exists_min_image C (fun i => v (P i)) hC
      refine ⟨a, haC, ?_⟩
      rw [hsum, hsum]
      have hg : g₃ ≤ (∑ l, v (Q l)) - (∑ l, v (P l)) :=
        hgap₃ _ (hK' P hP) _ (hK' Q hQ) hlt
      have hPa : (C.card : ℝ) * v (P a) ≤ ∑ k ∈ C, v (P k) := by
        rw [← nsmul_eq_mul]
        exact Finset.card_nsmul_le_sum C _ _ fun k hk => ha k hk
      have hQv : ∑ k ∈ C, (v (P a) - v (Q k) + δ) ≤ -(g₃ / 2) := by
        have e : ∑ k ∈ C, (v (P a) - v (Q k) + δ) =
            C.card * v (P a) - (∑ k ∈ C, v (Q k)) + C.card * δ := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            nsmul_eq_mul]
        rw [Finset.sum_sub_distrib] at hdiff
        have hcδ : (C.card : ℝ) * δ ≤ g₃ / 2 := by
          have h1 : (C.card : ℝ) * δ ≤ (m + 1) * δ :=
            mul_le_mul_of_nonneg_right (by linarith) hδ.le
          have h2 : ((m : ℝ) + 1) * δ = g₃ / 2 := by
            simp only [δ]; field_simp
          linarith
        rw [e]; linarith
      have hPv : -(C.card * (M + δ)) ≤ ∑ k ∈ C, (v (P a) - v (P k) + δ) := by
        rw [← mul_neg, ← nsmul_eq_mul]
        refine Finset.card_nsmul_le_sum C _ _ fun k _ => ?_
        have := hbd _ (hvX _ (hP a)) _ (hvX _ (hP k))
        linarith
      have he := hexp _ _ (hK P hP) (hK Q hQ) hlt
      set EP := Real.exp (lam * ∑ l, v (P l)) with hEP
      set EQ := Real.exp (lam * ∑ l, v (Q l)) with hEQ
      have hEPpos : 0 < EP := Real.exp_pos _
      have hEQpos : 0 < EQ := Real.exp_pos _
      have h1 : EQ * ∑ k ∈ C, (v (P a) - v (Q k) + δ) ≤ EQ * -(g₃ / 2) :=
        mul_le_mul_of_nonneg_left hQv hEQpos.le
      have h2 : EP * -(C.card * (M + δ)) ≤ EP * ∑ k ∈ C, (v (P a) - v (P k) + δ) :=
        mul_le_mul_of_nonneg_left hPv hEPpos.le
      have h3 : (C.card : ℝ) * (M + δ) ≤ (m + 1) * (M + δ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h4 : (m + 1) * (M + δ) < B * (g₃ / 2) := by
        rw [div_lt_iff₀ hg₃] at hB2
        linarith
      have h5 : EP * ((m + 1) * (M + δ)) < EQ * (g₃ / 2) := by
        calc EP * ((m + 1) * (M + δ)) < EP * (B * (g₃ / 2)) :=
              mul_lt_mul_of_pos_left h4 hEPpos
          _ = (B * EP) * (g₃ / 2) := by ring
          _ ≤ EQ * (g₃ / 2) := mul_le_mul_of_nonneg_right he.le (by positivity)
      have h6 : EP * (C.card * (M + δ)) ≤ EP * ((m + 1) * (M + δ)) :=
        mul_le_mul_of_nonneg_left h3 hEPpos.le
      linarith
    · -- the total falls: the member with the highest report loses
      obtain ⟨a, haC, ha⟩ := Finset.exists_max_image C (fun i => v (P i)) hC
      refine ⟨a, haC, ?_⟩
      rw [hsum, hsum]
      have hPa : ∑ k ∈ C, v (P k) ≤ (C.card : ℝ) * v (P a) := by
        rw [← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul C _ _ fun k hk => ha k hk
      have hPv : (C.card : ℝ) * δ ≤ ∑ k ∈ C, (v (P a) - v (P k) + δ) := by
        have e : ∑ k ∈ C, (v (P a) - v (P k) + δ) =
            C.card * v (P a) - (∑ k ∈ C, v (P k)) + C.card * δ := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            nsmul_eq_mul]
        rw [e]; linarith
      have he := hexp _ _ (hK Q hQ) (hK P hP) hgt
      set EP := Real.exp (lam * ∑ l, v (P l)) with hEP
      set EQ := Real.exp (lam * ∑ l, v (Q l)) with hEQ
      have hEPpos : 0 < EP := Real.exp_pos _
      have hEQpos : 0 < EQ := Real.exp_pos _
      have h1 : EQ * ∑ k ∈ C, (v (P a) - v (Q k) + δ) ≤ EQ * (C.card * (M + δ)) :=
        mul_le_mul_of_nonneg_left (hupper a Q hQ) hEQpos.le
      have h2 : EP * (C.card * δ) ≤ EP * ∑ k ∈ C, (v (P a) - v (P k) + δ) :=
        mul_le_mul_of_nonneg_left hPv hEPpos.le
      have h4 : M + δ < B * δ := by
        rw [div_lt_iff₀ hδ] at hB1; exact hB1
      have h5 : EQ * (M + δ) < EP * δ := by
        calc EQ * (M + δ) < EQ * (B * δ) := mul_lt_mul_of_pos_left h4 hEQpos
          _ = (B * EQ) * δ := by ring
          _ ≤ EP * δ := mul_le_mul_of_nonneg_right he.le hδ.le
      have h6 : (C.card : ℝ) * (EQ * (M + δ)) < C.card * (EP * δ) :=
        mul_lt_mul_of_pos_left h5 (by linarith)
      linarith
  refine ⟨expRule w lam δ, ?_, ?_⟩
  · intro i b x P hb hx hP hxb
    have hupd : ∀ y ∈ X, ∀ k, Function.update P i y k ∈ X := by
      intro y hy k
      rcases eq_or_ne k i with h | h
      · subst h; simpa using hy
      · simpa [Function.update_of_ne h] using hP k
    have htot : (∑ l, v (Function.update P i b l)) ≠ (∑ l, v (Function.update P i x l)) := by
      intro h
      have hd : (∑ l, v (Function.update P i b l)) - (∑ l, v (Function.update P i x l)) =
          v b - v x := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [Function.update_of_ne hk]
        · simp
      rw [h, sub_self] at hd
      exact hw x hx b hb hxb (show v x = v b by linarith)
    obtain ⟨k, hk, hlt⟩ := key {i} (Function.update P i b) (Function.update P i x)
      (hupd b hb) (hupd x hx)
      (fun k hk => by
        have : k ≠ i := by simpa using hk
        simp [Function.update_of_ne this]) htot
    rw [Finset.mem_singleton] at hk
    subst hk
    simpa using hlt
  · rintro ⟨C, P, Q, hP, hQ, hPQ, hall, a, haC, hstrict⟩
    by_cases htot : (∑ l, v (P l)) = (∑ l, v (Q l))
    · have hC : ∑ k ∈ C, v (P k) = ∑ k ∈ C, v (Q k) := by
        have h1 := Finset.sum_add_sum_compl C fun l => v (P l)
        have h2 := Finset.sum_add_sum_compl C fun l => v (Q l)
        have h3 : ∑ l ∈ Cᶜ, v (P l) = ∑ l ∈ Cᶜ, v (Q l) :=
          Finset.sum_congr rfl fun l hl => by rw [hPQ l (Finset.mem_compl.mp hl)]
        linarith
      have e1 := expRule_expected w lam δ C P (P a)
      have e2 := expRule_expected w lam δ C Q (P a)
      have hsame : ∑ k ∈ C, (v (P a) - v (P k) + δ) = ∑ k ∈ C, (v (P a) - v (Q k) + δ) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hC]
      simp only [v] at hsame htot
      rw [← htot, ← hsame] at e2
      rw [e1, e2] at hstrict
      exact lt_irrefl _ hstrict
    · obtain ⟨k, hk, hlt⟩ := key C P Q hP hQ hPQ htot
      exact absurd (hall k hk) (not_le.mpr hlt)

/-! ## Linear mixtures of quadratic scores, any weights -/

/-- Expert `i` is paid `∑ l, A i l * brier (p l)`. -/
def linearRule {m : ℕ} (A : Fin m → Fin m → ℝ) : ContractFunction m 2 :=
  fun P j i => ∑ l, A i l * brier 2 (P l) j

/-- Expected quadratic score of report `(q, 1-q)` under belief `(p, 1-p)`, up to a term that
depends on `p` only. -/
lemma brier2_value (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∑ j : Fin 2, (binPt p hp0 hp1).val j * brier 2 (binPt q hq0 hq1) j =
      (p ^ 2 + (1 - p) ^ 2) - 2 * (p - q) ^ 2 := by
  simp [Fin.sum_univ_two, brier, binPt]; ring

/-- Expected coalition total under a linear rule. -/
lemma linearRule_expected {m : ℕ} (A : Fin m → Fin m → ℝ) (C : Finset (Fin m))
    (R : Fin m → Simplex 2) (b : Simplex 2) :
    ∑ j, b.val j * ∑ k ∈ C, linearRule A R j k =
      ∑ l, (∑ k ∈ C, A k l) * ∑ j, b.val j * brier 2 (R l) j := by
  simp only [linearRule]
  have : ∀ j, ∑ k ∈ C, ∑ l, A k l * brier 2 (R l) j =
      ∑ l, (∑ k ∈ C, A k l) * brier 2 (R l) j := by
    intro j
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => (Finset.sum_mul _ _ _).symm
  simp_rw [this, Finset.mul_sum, mul_left_comm (b.val _)]
  rw [Finset.sum_comm]

/-- In a coalition of a rule free of expected arbitrage, no member's report enters the coalition
total with a negative weight. -/
lemma column_nonneg_of_free {m : ℕ} {A : Fin m → Fin m → ℝ}
    (hfree : ¬ AdmitsExpectedArbitrage (linearRule A))
    (C : Finset (Fin m)) (l : Fin m) (hl : l ∈ C) : 0 ≤ ∑ k ∈ C, A k l := by
  classical
  by_contra hneg
  rw [not_le] at hneg
  apply hfree
  let p : Simplex 2 := binPt (1/2) (by norm_num) (by norm_num)
  let q : Simplex 2 := binPt 0 le_rfl (by norm_num)
  let P : Fin m → Simplex 2 := fun _ => p
  let Q : Fin m → Simplex 2 := Function.update P l q
  have hgain : ∀ i : Fin m,
      ∑ j, (P i).val j * ∑ k ∈ C, linearRule A P j k <
      ∑ j, (P i).val j * ∑ k ∈ C, linearRule A Q j k := by
    intro i
    rw [linearRule_expected, linearRule_expected, ← sub_pos, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single l]
    · have hQl : Q l = q := by simp [Q]
      have hPl : P l = p := rfl
      rw [hQl, hPl]
      simp only [p, q]
      rw [brier2_value, brier2_value]
      nlinarith
    · intro k _ hk
      have : Q k = P k := by simp [Q, Function.update_of_ne hk]
      rw [this, sub_self]
    · simp
  refine ⟨C, P, Q, ?_, fun i _ => (hgain i).le, l, hl, hgain l⟩
  intro i hi
  have : i ≠ l := fun h => hi (h ▸ hl)
  simp [Q, Function.update_of_ne this]

/-- In a two-member coalition of a rule free of expected arbitrage, the two weights cannot both
be positive. -/
lemma not_both_pos_of_free {m : ℕ} {A : Fin m → Fin m → ℝ}
    (hfree : ¬ AdmitsExpectedArbitrage (linearRule A)) {a b : Fin m} (hne : a ≠ b)
    (ha : 0 < ∑ k ∈ {a, b}, A k a) (hb : 0 < ∑ k ∈ {a, b}, A k b) : False := by
  classical
  apply hfree
  set ca := ∑ k ∈ {a, b}, A k a with hca
  set cb := ∑ k ∈ {a, b}, A k b with hcb
  let ε : ℝ := min ca cb / (ca + cb)
  have hsum : 0 < ca + cb := by linarith
  have hε : 0 < ε := div_pos (lt_min ha hb) hsum
  have hεsum : ε * (ca + cb) = min ca cb := div_mul_cancel₀ _ hsum.ne'
  have hε1 : ε ≤ 1 := by
    rw [div_le_one hsum]
    exact le_trans (min_le_left _ _) (by linarith)
  have h1ε : 0 ≤ 1 - ε := by linarith
  have h1ε' : 1 - ε ≤ 1 := by linarith
  let p0 : Simplex 2 := binPt 0 le_rfl (by norm_num)
  let p1 : Simplex 2 := binPt 1 (by norm_num) le_rfl
  let q0 : Simplex 2 := binPt ε hε.le hε1
  let q1 : Simplex 2 := binPt (1 - ε) h1ε h1ε'
  let P : Fin m → Simplex 2 := fun i => if i = b then p1 else p0
  let Q : Fin m → Simplex 2 := Function.update (Function.update P a q0) b q1
  have hPa : P a = p0 := by simp [P, hne]
  have hPb : P b = p1 := by simp [P]
  have hQa : Q a = q0 := by simp [Q, Function.update_of_ne hne]
  have hQb : Q b = q1 := by simp [Q]
  have hQo : ∀ i, i ≠ a → i ≠ b → Q i = P i := fun i h1 h2 => by
    simp [Q, Function.update_of_ne h1, Function.update_of_ne h2]
  have hdiff : ∀ i : Fin m,
      ∑ j, (P i).val j * ∑ k ∈ {a, b}, linearRule A Q j k -
        ∑ j, (P i).val j * ∑ k ∈ {a, b}, linearRule A P j k =
      ca * (∑ j, (P i).val j * brier 2 q0 j - ∑ j, (P i).val j * brier 2 p0 j) +
      cb * (∑ j, (P i).val j * brier 2 q1 j - ∑ j, (P i).val j * brier 2 p1 j) := by
    intro i
    rw [linearRule_expected, linearRule_expected, ← Finset.sum_sub_distrib,
      ← Finset.sum_subset (Finset.subset_univ {a, b})]
    · rw [Finset.sum_pair hne, ← hca, ← hcb, hQa, hQb, hPa, hPb]; ring
    · intro k _ hk
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [hQo k hk.1 hk.2, sub_self]
  have hmin1 : min ca cb ≤ ca := min_le_left _ _
  have hmin2 : min ca cb ≤ cb := min_le_right _ _
  have hmin0 : 0 < min ca cb := lt_min ha hb
  have hsmall : ε * (ca + cb) < 2 * ca ∧ ε * (ca + cb) < 2 * cb := by
    rw [hεsum]; constructor <;> linarith
  have hgain_a : ∑ j, (P a).val j * ∑ k ∈ {a, b}, linearRule A P j k <
      ∑ j, (P a).val j * ∑ k ∈ {a, b}, linearRule A Q j k := by
    rw [← sub_pos, hdiff, hPa]
    simp only [p0, p1, q0, q1]
    rw [brier2_value, brier2_value, brier2_value, brier2_value]
    have := mul_pos hε (show 0 < 4 * cb - 2 * (ε * (ca + cb)) by linarith [hsmall.2])
    nlinarith
  have hgain_b : ∑ j, (P b).val j * ∑ k ∈ {a, b}, linearRule A P j k <
      ∑ j, (P b).val j * ∑ k ∈ {a, b}, linearRule A Q j k := by
    rw [← sub_pos, hdiff, hPb]
    simp only [p0, p1, q0, q1]
    rw [brier2_value, brier2_value, brier2_value, brier2_value]
    have := mul_pos hε (show 0 < 4 * ca - 2 * (ε * (ca + cb)) by linarith [hsmall.1])
    nlinarith
  refine ⟨{a, b}, P, Q, ?_, ?_, a, by simp, hgain_a⟩
  · intro i hi
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact (hQo i hi.1 hi.2).symm
  · intro i hi
    rw [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h | h <;> subst h
    · exact hgain_a.le
    · exact hgain_b.le

/-- For four or more experts, every strictly proper linear mixture of quadratic scores admits
expected arbitrage. No sign or sum condition is put on the weights. -/
theorem linearRule_admits_expected_arbitrage {m : ℕ} (hm : 4 ≤ m) (A : Fin m → Fin m → ℝ)
    (hsp : StrictlyProper (linearRule A)) : AdmitsExpectedArbitrage (linearRule A) := by
  classical
  by_contra hfree
  -- strict propriety makes every diagonal weight positive
  have hdiag : ∀ i, 0 < A i i := by
    intro i
    let p : Simplex 2 := binPt 0 le_rfl (by norm_num)
    let q : Simplex 2 := binPt 1 (by norm_num) le_rfl
    have hqp : q ≠ p := by
      intro h
      have := congrArg (fun x : Simplex 2 => x.val 0) h
      simp [p, q, binPt] at this
    have h := hsp i p q (fun _ => p) hqp
    have key : ∀ R : Fin m → Simplex 2,
        ∑ j, p.val j * linearRule A R j i = ∑ l, A i l * ∑ j, p.val j * brier 2 (R l) j := by
      intro R
      simpa using linearRule_expected A {i} R p
    rw [key, key, ← sub_pos, ← Finset.sum_sub_distrib, Finset.sum_eq_single i] at h
    · simp only [Function.update_self] at h
      simp only [p, q] at h
      rw [brier2_value, brier2_value] at h
      nlinarith
    · intro k _ hk
      simp [Function.update_of_ne hk]
    · simp
  let N : Finset (Fin m × Fin m) :=
    Finset.univ.offDiag.filter fun z => A z.1 z.2 + A z.2 z.2 = 0
  -- each pair needs one of its two cross weights to cancel a diagonal weight
  have hpair : ∀ a b : Fin m, a ≠ b → (a, b) ∈ N ∨ (b, a) ∈ N := by
    intro a b hab
    have h1 := column_nonneg_of_free hfree {a, b} a (by simp)
    have h2 := column_nonneg_of_free hfree {a, b} b (by simp)
    rcases eq_or_lt_of_le h1 with h1 | h1
    · right
      rw [Finset.sum_pair hab] at h1
      simp only [N, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
      exact ⟨hab.symm, by linarith⟩
    rcases eq_or_lt_of_le h2 with h2 | h2
    · left
      rw [Finset.sum_pair hab] at h2
      simp only [N, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
      exact ⟨hab, by linarith⟩
    exact (not_both_pos_of_free hfree hab h1 h2).elim
  -- but each column can hold only one such cancellation
  have hinj : Set.InjOn Prod.snd (N : Set (Fin m × Fin m)) := by
    rintro ⟨k, l⟩ h ⟨k', l'⟩ h' (hll : l = l')
    subst hll
    simp only [N, Finset.coe_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at h h'
    by_contra hne
    have hkk : k ≠ k' := fun e => hne (by rw [e])
    have := column_nonneg_of_free hfree {l, k, k'} l (by simp)
    rw [Finset.sum_insert (by simp [h.1.symm, h'.1.symm]), Finset.sum_pair hkk] at this
    linarith [h.2, h'.2, hdiag l]
  have hN : N.card ≤ m := by
    have := Finset.card_le_card_of_injOn (t := Finset.univ) Prod.snd (fun _ _ => Finset.mem_univ _) hinj
    simpa using this
  have hcover : (Finset.univ : Finset (Fin m)).offDiag ⊆ N ∪ N.image Prod.swap := by
    rintro ⟨a, b⟩ h
    rw [Finset.mem_offDiag] at h
    rcases hpair a b h.2.2 with h' | h'
    · exact Finset.mem_union_left _ h'
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(b, a), h', rfl⟩)
  have hcount := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have himg := Finset.card_image_le (s := N) (f := Prod.swap)
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at hcount
  have h4 : 4 * m ≤ m * m := Nat.mul_le_mul_right m hm
  omega

end NeymanRoughgarden

#print axioms NeymanRoughgarden.exists_free_on_finite_report_set
#print axioms NeymanRoughgarden.linearRule_admits_expected_arbitrage
