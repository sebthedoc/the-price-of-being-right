/-
Tight `1 + 1/e` when only the minimum seller value of the beneficial support is shared by several
buyer types (deterministic BIC, ex-post IR bilateral trade with a finite joint distribution).

* `shared_min_upper` : in this class some BIC mechanism has `opt ≤ (1 + e⁻¹) * welfare`.
* `lshape_upper`     : the same bound for L-shaped distributions.
* `shared_min_sharp` : the constant cannot be improved inside the class (instance of `BicGap`).

The model is that of `BicGap.lean` with arbitrary finite type sets; `isBIC_iff_bicGap`,
`opt_eq_bicGap`, `welfare_eq_bicGap` identify the two on `Fin n` / `Fin (n+1)`.
Masses are unnormalised (they need not sum to one).
-/
import BicGap

namespace BicShared

open Finset

noncomputable section

open scoped Classical

variable {σ β : Type*} [Fintype σ] [Fintype β]

/-- deterministic, ex-post IR, BIC mechanism: `x` says whether there is trade, `p` the price the buyer
pays to the seller on trade. `v` seller values, `w` buyer values, `μ` joint mass. -/
structure IsBIC (v : σ → ℝ) (w : β → ℝ) (μ : σ → β → ℝ) (x : σ → β → Bool) (p : σ → β → ℝ) :
    Prop where
  ir : ∀ j i, x j i = true → v j ≤ p j i ∧ p j i ≤ w i
  seller : ∀ j j', ∑ i, μ j i * (if x j' i then p j' i - v j else 0)
      ≤ ∑ i, μ j i * (if x j i then p j i - v j else 0)
  buyer : ∀ i i', ∑ j, μ j i * (if x j i' then w i - p j i' else 0)
      ≤ ∑ j, μ j i * (if x j i then w i - p j i else 0)

def welfare (v : σ → ℝ) (w : β → ℝ) (μ : σ → β → ℝ) (x : σ → β → Bool) : ℝ :=
  ∑ j, ∑ i, μ j i * (if x j i then w i else v j)

def opt (v : σ → ℝ) (w : β → ℝ) (μ : σ → β → ℝ) : ℝ :=
  ∑ j, ∑ i, μ j i * max (v j) (w i)

/-- a profile in the support with strictly beneficial trade -/
def Active (v : σ → ℝ) (w : β → ℝ) (μ : σ → β → ℝ) (j : σ) (i : β) : Prop :=
  0 < μ j i ∧ v j < w i

/-- every seller value of the beneficial support except the minimum one has a single buyer partner -/
def SharedOnlyMin (v : σ → ℝ) (w : β → ℝ) (μ : σ → β → ℝ) : Prop :=
  ∀ j i i', Active v w μ j i → Active v w μ j i' →
    (∃ j' i'', Active v w μ j' i'' ∧ v j' < v j) → i = i'

variable {v : σ → ℝ} {w : β → ℝ} {μ : σ → β → ℝ}

/-- It suffices to check the incentive constraints on the active profiles. -/
lemma isBIC_of_active
    (hμ : ∀ j i, 0 ≤ μ j i) {x : σ → β → Bool} {p : σ → β → ℝ}
    (hx : ∀ j i, x j i = true → Active v w μ j i)
    (ir : ∀ j i, x j i = true → v j ≤ p j i ∧ p j i ≤ w i)
    (seller : ∀ j j',
      ∑ i, (if Active v w μ j i then μ j i * (if x j' i then p j' i - v j else 0) else 0)
      ≤ ∑ i, (if Active v w μ j i then μ j i * (if x j i then p j i - v j else 0) else 0))
    (buyer : ∀ i i',
      ∑ j, (if Active v w μ j i then μ j i * (if x j i' then w i - p j i' else 0) else 0)
      ≤ ∑ j, (if Active v w μ j i then μ j i * (if x j i then w i - p j i else 0) else 0)) :
    IsBIC v w μ x p := by
  have notx : ∀ j i, ¬ Active v w μ j i → x j i = false := by
    intro j i h
    cases hc : x j i
    · rfl
    · exact absurd (hx j i hc) h
  have zero : ∀ j i, ¬ Active v w μ j i → μ j i = 0 ∨ w i ≤ v j := by
    intro j i h
    rcases (hμ j i).lt_or_eq with h0 | h0
    · exact Or.inr (not_lt.mp fun hlt => h ⟨h0, hlt⟩)
    · exact Or.inl h0.symm
  refine ⟨ir, fun j j' => ?_, fun i i' => ?_⟩
  · have split : ∀ a, ∑ i, μ j i * (if x a i then p a i - v j else 0)
        = (∑ i, if Active v w μ j i then μ j i * (if x a i then p a i - v j else 0) else 0)
          + ∑ i, if Active v w μ j i then 0 else μ j i * (if x a i then p a i - v j else 0) := by
      intro a
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [split j', split j]
    refine add_le_add (seller j j') (sum_le_sum fun i _ => ?_)
    by_cases h : Active v w μ j i
    · simp [h]
    rw [ite_eq_right h, ite_eq_right h, notx j i h]
    simp only [Bool.false_eq_true, ite_false, mul_zero]
    rcases zero j i h with h0 | h0
    · simp [h0]
    refine mul_nonpos_of_nonneg_of_nonpos (hμ j i) ?_
    split_ifs with hc
    · linarith [(ir j' i hc).2]
    · exact le_rfl
  · have split : ∀ a, ∑ j, μ j i * (if x j a then w i - p j a else 0)
        = (∑ j, if Active v w μ j i then μ j i * (if x j a then w i - p j a else 0) else 0)
          + ∑ j, if Active v w μ j i then 0 else μ j i * (if x j a then w i - p j a else 0) := by
      intro a
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [split i', split i]
    refine add_le_add (buyer i i') (sum_le_sum fun j _ => ?_)
    by_cases h : Active v w μ j i
    · simp [h]
    rw [ite_eq_right h, ite_eq_right h, notx j i h]
    simp only [Bool.false_eq_true, ite_false, mul_zero]
    rcases zero j i h with h0 | h0
    · simp [h0]
    refine mul_nonpos_of_nonneg_of_nonpos (hμ j i) ?_
    split_ifs with hc
    · linarith [(ir j i' hc).1]
    · exact le_rfl

/-! ### The analytic core -/

open intervalIntegral MeasureTheory

/-- the mass of a step placed at `c` -/
lemma step_integral {c y : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hy : 0 ≤ y) :
    ∫ z in (0:ℝ)..1, (if c < z then y else 0) = y * (1 - c) := by
  have mono : Monotone (fun z : ℝ => if c < z then y else 0) := by
    intro a b hab
    try dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 hab) h2
    · exact hy
    · exact le_rfl
  rw [← integral_add_adjacent_intervals (b := c) mono.intervalIntegrable mono.intervalIntegrable]
  have h1 : ∫ z in (0:ℝ)..c, (if c < z then y else 0) = ∫ _ in (0:ℝ)..c, (0:ℝ) := by
    apply integral_congr
    intro z hz
    rw [Set.uIcc_of_le hc0] at hz
    exact ite_eq_right (not_lt.mpr hz.2)
  have h2 : ∫ z in c..1, (if c < z then y else 0) = ∫ _ in c..1, y := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall fun z hz => ?_
    rw [Set.uIoc_of_le hc1] at hz
    exact ite_eq_left hz.1
  rw [h1, h2]
  simp [mul_comm]

lemma q_bounds : 0 ≤ 1 - Real.exp (-1) ∧ 1 - Real.exp (-1) < 1 := by
  have h1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have h2 := Real.exp_pos (-1)
  exact ⟨by linarith, by linarith⟩

lemma inv_cont : ContinuousOn (fun z : ℝ => (1 - z)⁻¹) (Set.uIcc 0 (1 - Real.exp (-1))) := by
  apply ContinuousOn.inv₀
  · exact (continuous_const.sub continuous_id).continuousOn
  · intro z hz
    rw [Set.uIcc_of_le q_bounds.1] at hz
    have := q_bounds.2
    have := hz.2
    have h0 : (0:ℝ) < 1 - z := by linarith
    exact h0.ne'

lemma inv_integral : ∫ z in (0:ℝ)..(1 - Real.exp (-1)), (1 - z)⁻¹ = 1 := by
  rw [integral_comp_sub_left (fun u : ℝ => u⁻¹) 1]
  have e : (1:ℝ) - (1 - Real.exp (-1)) = Real.exp (-1) := by ring
  rw [e, sub_zero, integral_inv_of_pos (Real.exp_pos _) one_pos, one_div, Real.log_inv, Real.log_exp]
  ring

lemma mono_div_integrable {D : ℝ → ℝ} (hD : Monotone D) :
    IntervalIntegrable (fun z => D z * (1 - z)⁻¹) volume 0 (1 - Real.exp (-1)) :=
  hD.intervalIntegrable.mul_continuousOn inv_cont

/-! ### The columns -/

section Column

variable {ι : Type*} (S : Finset ι) (ξ y : ι → ℝ) (a : ℝ)

/-- cumulative positive mass through normalised seller `z` -/
def Yf (z : ℝ) : ℝ := ∑ j ∈ S, if ξ j ≤ z then y j else 0

/-- the normalised positive sellers together with `0` -/
def grid : Finset ℝ := insert 0 (S.image ξ)

def val (x : ℝ) : ℝ := min (a * x) ((1 - x) * Yf S ξ y x)

def Rf (t : ℝ) : ℝ :=
  (grid S ξ).sup' (insert_nonempty _ _) fun x => if a * x ≤ t then val S ξ y a x else 0

variable {S ξ y a}

lemma Yf_nonneg (hy : ∀ j ∈ S, 0 ≤ y j) (z : ℝ) : 0 ≤ Yf S ξ y z :=
  sum_nonneg fun j hj => by split_ifs <;> simp [hy j hj]

lemma Yf_mono (hy : ∀ j ∈ S, 0 ≤ y j) : Monotone (Yf S ξ y) := by
  intro z z' h
  refine sum_le_sum fun j hj => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (le_trans h1 h) h2
  · exact hy j hj
  · exact le_rfl

lemma grid_bounds (hξ : ∀ j ∈ S, 0 < ξ j ∧ ξ j < 1) {x : ℝ} (hx : x ∈ grid S ξ) :
    0 ≤ x ∧ x < 1 := by
  rcases mem_insert.mp hx with h | h
  · rw [h]; norm_num
  · obtain ⟨j, hj, rfl⟩ := mem_image.mp h
    exact ⟨(hξ j hj).1.le, (hξ j hj).2⟩

lemma val_nonneg (hξ : ∀ j ∈ S, 0 < ξ j ∧ ξ j < 1) (hy : ∀ j ∈ S, 0 ≤ y j) (ha : 0 ≤ a)
    {x : ℝ} (hx : x ∈ grid S ξ) : 0 ≤ val S ξ y a x := by
  have h := grid_bounds hξ hx
  exact le_min (mul_nonneg ha h.1) (mul_nonneg (by linarith) (Yf_nonneg hy x))

lemma val_le_Rf {x t : ℝ} (hx : x ∈ grid S ξ) (ht : a * x ≤ t) : val S ξ y a x ≤ Rf S ξ y a t := by
  refine le_trans ?_ (le_sup' (fun x => if a * x ≤ t then val S ξ y a x else 0) hx)
  try dsimp only
  rw [ite_eq_left ht]

lemma Yf_zero (hξ : ∀ j ∈ S, 0 < ξ j ∧ ξ j < 1) : Yf S ξ y 0 = 0 :=
  sum_eq_zero fun j hj => ite_eq_right (not_le.mpr (hξ j hj).1)

lemma Rf_nonneg (hξ : ∀ j ∈ S, 0 < ξ j ∧ ξ j < 1) (hy : ∀ j ∈ S, 0 ≤ y j) (ha : 0 ≤ a) (t : ℝ) :
    0 ≤ Rf S ξ y a t := by
  have h0 : (0:ℝ) ∈ grid S ξ := mem_insert_self _ _
  refine le_trans ?_ (le_sup' (fun x => if a * x ≤ t then val S ξ y a x else 0) h0)
  try dsimp only
  split_ifs
  · exact val_nonneg hξ hy ha h0
  · exact le_rfl

lemma Rf_mono (hξ : ∀ j ∈ S, 0 < ξ j ∧ ξ j < 1) (hy : ∀ j ∈ S, 0 ≤ y j) (ha : 0 ≤ a) :
    Monotone (Rf S ξ y a) := by
  intro t t' h
  refine sup'_le _ _ fun x hx => ?_
  split_ifs with h1
  · exact val_le_Rf hx (le_trans h1 h)
  · exact Rf_nonneg hξ hy ha t'

/-- the maximum defining `R` is attained at an admissible grid point -/
lemma Rf_attained (hξ : ∀ j ∈ S, 0 < ξ j ∧ ξ j < 1) {t : ℝ} (ht : 0 ≤ t) :
    ∃ x ∈ grid S ξ, a * x ≤ t ∧ Rf S ξ y a t = val S ξ y a x := by
  obtain ⟨x, hx, e⟩ := exists_mem_eq_sup' (insert_nonempty 0 (S.image ξ))
    (fun x => if a * x ≤ t then val S ξ y a x else 0)
  by_cases h : a * x ≤ t
  · exact ⟨x, hx, h, by unfold Rf grid; rw [e, ite_eq_left h]⟩
  · refine ⟨0, mem_insert_self _ _, by simpa using ht, ?_⟩
    have v0 : val S ξ y a 0 = 0 := by simp [val, Yf_zero hξ]
    unfold Rf grid; rw [e, ite_eq_right h, v0]

/-- `R` only depends on which grid points are admissible -/
lemma Rf_congr {t g : ℝ} (h : ∀ x ∈ grid S ξ, a * x ≤ t ↔ a * x ≤ g) :
    Rf S ξ y a t = Rf S ξ y a g := by
  unfold Rf
  refine sup'_congr _ rfl fun x hx => ?_
  by_cases hc : a * x ≤ t
  · rw [ite_eq_left hc, ite_eq_left ((h x hx).mp hc)]
  · rw [ite_eq_right hc, ite_eq_right (mt (h x hx).mpr hc)]

end Column

/-! ### The pooled estimate -/

section Pool

variable {κ ι : Type*} (I : Finset κ) (S : κ → Finset ι) (ξ y : κ → ι → ℝ) (a : κ → ℝ)

/-- Abstract form of the second mechanism: there are normalised cutoffs `xs i` (one per column),
all charged at most `T ≤ Σ cᵢ` to a deviating zero seller, losing at most `(P + M) / e`. -/
theorem cutoffs (hξ : ∀ i ∈ I, ∀ j ∈ S i, 0 < ξ i j ∧ ξ i j < 1)
    (hy : ∀ i ∈ I, ∀ j ∈ S i, 0 ≤ y i j) (ha : ∀ i ∈ I, 0 < a i)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ i ∈ I, a i ≤ M) :
    ∃ xs c : κ → ℝ,
      (∀ i ∈ I, xs i ∈ grid (S i) (ξ i)) ∧
      (∀ i ∈ I, c i = min (a i * xs i) ((1 - xs i) * Yf (S i) (ξ i) (y i) (xs i))) ∧
      (∀ i ∈ I, a i * xs i ≤ ∑ k ∈ I, c k) ∧
      ∑ i ∈ I, ∑ j ∈ S i, (if xs i < ξ i j then y i j * (1 - ξ i j) else 0)
        ≤ ((∑ i ∈ I, ∑ j ∈ S i, y i j) + M) * Real.exp (-1) := by
  classical
  obtain ⟨R, hR⟩ : ∃ R : ℝ → ℝ, ∀ t, R t = ∑ i ∈ I, Rf (S i) (ξ i) (y i) (a i) t :=
    ⟨_, fun _ => rfl⟩
  set Gr : Finset ℝ := insert 0 (I.biUnion fun i => (grid (S i) (ξ i)).image (a i * ·)) with hGr
  have mem_Gr : ∀ i ∈ I, ∀ x ∈ grid (S i) (ξ i), a i * x ∈ Gr := fun i hi x hx =>
    mem_insert_of_mem (mem_biUnion.mpr ⟨i, hi, mem_image_of_mem _ hx⟩)
  have Gr_nonneg : ∀ g ∈ Gr, 0 ≤ g := by
    intro g hg
    rcases mem_insert.mp hg with h | h
    · rw [h]
    · obtain ⟨i, hi, h⟩ := mem_biUnion.mp h
      obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      exact mul_nonneg (ha i hi).le (grid_bounds (hξ i hi) hx).1
  have R_nonneg : ∀ t, 0 ≤ R t := fun t => by
    rw [hR]; exact sum_nonneg fun i hi => Rf_nonneg (hξ i hi) (hy i hi) (ha i hi).le t
  -- the budget `T`
  have ne : (Gr.filter fun g => g ≤ R g).Nonempty :=
    ⟨0, mem_filter.mpr ⟨mem_insert_self _ _, R_nonneg 0⟩⟩
  obtain ⟨T, Tmem, Tmax⟩ : ∃ T ∈ Gr.filter (fun g => g ≤ R g),
      ∀ g ∈ Gr.filter (fun g => g ≤ R g), g ≤ T :=
    ⟨_, max'_mem _ ne, fun g hg => le_max' _ g hg⟩
  rw [mem_filter] at Tmem
  have T0 : 0 ≤ T := Gr_nonneg T Tmem.1
  have above : ∀ g ∈ Gr, T < g → R g < g := by
    intro g hg h
    by_contra hc
    exact absurd (Tmax g (mem_filter.mpr ⟨hg, not_lt.mp hc⟩)) (not_le.mpr h)
  have incr : ∀ t, T ≤ t → R t - R T ≤ t := by
    intro t ht
    have t0 : 0 ≤ t := le_trans T0 ht
    have ne' : (Gr.filter fun g => g ≤ t).Nonempty :=
      ⟨0, mem_filter.mpr ⟨mem_insert_self _ _, t0⟩⟩
    obtain ⟨g, gmem, gmax⟩ : ∃ g ∈ Gr.filter (fun g => g ≤ t),
        ∀ g' ∈ Gr.filter (fun g => g ≤ t), g' ≤ g :=
      ⟨_, max'_mem _ ne', fun g hg => le_max' _ g hg⟩
    rw [mem_filter] at gmem
    have Tg : T ≤ g := gmax _ (mem_filter.mpr ⟨Tmem.1, ht⟩)
    have Rtg : R t = R g := by
      rw [hR, hR]
      refine sum_congr rfl fun i hi => Rf_congr fun x hx => ?_
      exact ⟨fun h => gmax _ (mem_filter.mpr ⟨mem_Gr i hi x hx, h⟩),
        fun h => le_trans h gmem.2⟩
    rcases Tg.lt_or_eq with h | h
    · have := above g gmem.1 h
      have := R_nonneg T
      linarith [gmem.2]
    · rw [Rtg, ← h]; linarith
  -- the cutoffs
  have att : ∀ i, ∃ x, i ∈ I → x ∈ grid (S i) (ξ i) ∧ a i * x ≤ T ∧
      Rf (S i) (ξ i) (y i) (a i) T = val (S i) (ξ i) (y i) (a i) x := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨x, h1, h2, h3⟩ := Rf_attained (y := y i) (a := a i) (hξ i hi) T0
      exact ⟨x, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose xs hxs using att
  set c : κ → ℝ := fun i => Rf (S i) (ξ i) (y i) (a i) T with hc
  have sumc : ∑ k ∈ I, c k = R T := (hR T).symm
  refine ⟨xs, c, fun i hi => (hxs i hi).1, fun i hi => (hxs i hi).2.2, fun i hi => ?_, ?_⟩
  · rw [sumc]; exact le_trans (hxs i hi).2.1 Tmem.2
  -- the welfare loss
  set q : ℝ := 1 - Real.exp (-1) with hq
  have q0 : 0 ≤ q := q_bounds.1
  have q1 : q < 1 := q_bounds.2
  set D : κ → ℝ → ℝ := fun i t => Rf (S i) (ξ i) (y i) (a i) (max t T) - c i with hD
  have D_mono : ∀ i ∈ I, Monotone (D i) := by
    intro i hi t t' h
    exact sub_le_sub_right (Rf_mono (hξ i hi) (hy i hi) (ha i hi).le (max_le_max h le_rfl)) _
  have D_nonneg : ∀ i ∈ I, ∀ t, 0 ≤ D i t := by
    intro i hi t
    exact sub_nonneg.mpr (Rf_mono (hξ i hi) (hy i hi) (ha i hi).le (le_max_right _ _))
  have D_sum : ∀ t, 0 ≤ t → ∑ i ∈ I, D i t ≤ t := by
    intro t t0
    have e : ∑ i ∈ I, D i t = R (max t T) - R T := by
      simp only [hD, sum_sub_distrib, hc, hR]
    rw [e]
    rcases le_total t T with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; exact incr t h
  set E : κ → ℝ → ℝ := fun i b => ∫ z in (0:ℝ)..q, D i (b * z) * (1 - z)⁻¹ with hE
  have Dz_mono : ∀ i ∈ I, ∀ b : ℝ, 0 ≤ b → Monotone (fun z => D i (b * z)) :=
    fun i hi b hb z z' h => D_mono i hi (mul_le_mul_of_nonneg_left h hb)
  have E_int : ∀ i ∈ I, ∀ b : ℝ, 0 ≤ b →
      IntervalIntegrable (fun z => D i (b * z) * (1 - z)⁻¹) volume 0 q :=
    fun i hi b hb => mono_div_integrable (Dz_mono i hi b hb)
  have loss : ∀ i ∈ I, ∑ j ∈ S i, (if xs i < ξ i j then y i j * (1 - ξ i j) else 0)
      ≤ (∑ j ∈ S i, y i j) * Real.exp (-1) + E i (a i) := by
    intro i hi
    obtain ⟨hx1, hx2, hx3⟩ := hxs i hi
    have xs_b := grid_bounds (hξ i hi) hx1
    set Y := Yf (S i) (ξ i) (y i) with hY
    set P := ∑ j ∈ S i, y i j with hP
    have Ym : Monotone Y := Yf_mono (hy i hi)
    have cY : c i ≤ Y (xs i) := by
      have h1 : c i ≤ (1 - xs i) * Y (xs i) := by
        rw [show c i = _ from hx3]; exact min_le_right _ _
      have h2 : 0 ≤ Y (xs i) := Yf_nonneg (hy i hi) _
      nlinarith [xs_b.1]
    have c0 : 0 ≤ c i := Rf_nonneg (hξ i hi) (hy i hi) (ha i hi).le T
    set f : ℝ → ℝ := fun z => ∑ j ∈ S i, if xs i < ξ i j then (if ξ i j < z then y i j else 0) else 0
      with hf
    have f_mono : Monotone f := by
      intro z z' h
      refine sum_le_sum fun j hj => ?_
      have := hy i hi j hj
      split_ifs with h1 h2 h3
      · exact le_rfl
      · exact absurd (lt_of_lt_of_le h2 h) h3
      · exact this
      · exact le_rfl
      · exact le_rfl
    have f_int : ∀ u v : ℝ, IntervalIntegrable f volume u v := fun _ _ => f_mono.intervalIntegrable
    have loss_eq : ∑ j ∈ S i, (if xs i < ξ i j then y i j * (1 - ξ i j) else 0)
        = ∫ z in (0:ℝ)..1, f z := by
      simp only [hf]
      rw [intervalIntegral.integral_finsetSum]
      · refine sum_congr rfl fun j hj => ?_
        split_ifs with h
        · exact (step_integral (hξ i hi j hj).1.le (hξ i hi j hj).2.le (hy i hi j hj)).symm
        · simp
      · intro j hj
        apply Monotone.intervalIntegrable
        intro z z' h
        have := hy i hi j hj
        try dsimp only
        split_ifs with h1 h2 h3
        · exact le_rfl
        · exact absurd (lt_of_lt_of_le h2 h) h3
        · exact this
        · exact le_rfl
        · exact le_rfl
    have f_total : ∀ z, f z ≤ P - Y (xs i) := by
      intro z
      have e : P - Y (xs i) = ∑ j ∈ S i, if xs i < ξ i j then y i j else 0 := by
        rw [hP, hY]; unfold Yf; rw [← sum_sub_distrib]
        refine sum_congr rfl fun j _ => ?_
        by_cases h : ξ i j ≤ xs i
        · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), sub_self]
        · rw [ite_eq_right h, ite_eq_left (not_le.mp h), sub_zero]
      rw [e]
      refine sum_le_sum fun j hj => ?_
      have := hy i hi j hj
      split_ifs <;> first | exact le_rfl | exact this
    -- the key inequality
    have key : ∀ z, 0 ≤ z → z < 1 → f z ≤ (c i + D i (a i * z)) * (1 - z)⁻¹ - c i := by
      intro z z0 z1
      have h1z : 0 < 1 - z := by linarith
      have Dn := D_nonneg i hi (a i * z)
      have rhs0 : 0 ≤ (c i + D i (a i * z)) * (1 - z)⁻¹ - c i := by
        rw [sub_nonneg, ← div_eq_mul_inv, le_div_iff₀ h1z]
        nlinarith
      have fzero : z ≤ xs i → f z = 0 := by
        intro h
        refine sum_eq_zero fun j _ => ?_
        split_ifs with h1 h2
        · linarith
        · rfl
        · rfl
      rcases le_or_gt z (xs i) with hz | hz
      · rw [fzero hz]; exact rhs0
      have fle : f z ≤ Y z - Y (xs i) := by
        rw [hY]; unfold Yf; rw [← sum_sub_distrib]
        refine sum_le_sum fun j hj => ?_
        have := hy i hi j hj
        split_ifs <;> linarith
      rcases le_or_gt (Y z) (Y (xs i)) with hYz | hYz
      · linarith
      -- the last normalised seller below `z`
      have Fne : ((S i).filter fun j => ξ i j ≤ z).Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro h
        have : Y z = 0 := by
          rw [hY]; unfold Yf; rw [← sum_filter, h, sum_empty]
        have : 0 ≤ Y (xs i) := Yf_nonneg (hy i hi) _
        linarith
      obtain ⟨j, hj, hmax⟩ := exists_max_image _ (ξ i) Fne
      rw [mem_filter] at hj
      set x := ξ i j with hx
      have xgrid : x ∈ grid (S i) (ξ i) := mem_insert_of_mem (mem_image_of_mem _ hj.1)
      have Yx : Y z = Y x := by
        rw [hY]; unfold Yf
        refine sum_congr rfl fun k hk => ?_
        by_cases h : ξ i k ≤ z
        · rw [ite_eq_left h, ite_eq_left (hmax k (mem_filter.mpr ⟨hk, h⟩))]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h (le_trans h' hj.2))]
      have xxs : xs i < x := by
        by_contra h
        have := Ym (not_lt.mp h)
        linarith
      have big : (1 - x) * Y x ≤ c i + D i (a i * z) := by
        have axz : a i * x ≤ a i * z := mul_le_mul_of_nonneg_left hj.2 (ha i hi).le
        rcases le_or_gt (a i * x) T with h | h
        · have h1 : val (S i) (ξ i) (y i) (a i) x ≤ c i := val_le_Rf xgrid h
          have h2 : c i < a i * x := by
            have : c i ≤ a i * xs i := by
              rw [show c i = _ from hx3]; exact min_le_left _ _
            exact lt_of_le_of_lt this (mul_lt_mul_of_pos_left xxs (ha i hi))
          have h3 : (1 - x) * Y x ≤ c i := by
            unfold val at h1
            rcases min_le_iff.mp h1 with h4 | h4
            · linarith
            · exact h4
          linarith
        · have h1 : R (a i * x) < a i * x := above _ (mem_Gr i hi x xgrid) h
          have h2 : Rf (S i) (ξ i) (y i) (a i) (a i * x) ≤ R (a i * x) := by
            rw [hR]
            exact single_le_sum (f := fun k => Rf (S k) (ξ k) (y k) (a k) (a i * x))
              (fun k hk => Rf_nonneg (hξ k hk) (hy k hk) (ha k hk).le _) hi
          have h3 : val (S i) (ξ i) (y i) (a i) x ≤ Rf (S i) (ξ i) (y i) (a i) (a i * x) :=
            val_le_Rf xgrid le_rfl
          have h4 : (1 - x) * Y x ≤ Rf (S i) (ξ i) (y i) (a i) (a i * x) := by
            unfold val at h3
            rcases min_le_iff.mp h3 with h5 | h5
            · linarith
            · exact h5
          have h5 : Rf (S i) (ξ i) (y i) (a i) (a i * x)
              ≤ Rf (S i) (ξ i) (y i) (a i) (max (a i * z) T) :=
            Rf_mono (hξ i hi) (hy i hi) (ha i hi).le (le_trans axz (le_max_left _ _))
          have e : c i + D i (a i * z) = Rf (S i) (ξ i) (y i) (a i) (max (a i * z) T) := by
            simp only [hD]; ring
          linarith
      have : Y z ≤ (c i + D i (a i * z)) * (1 - z)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ h1z, Yx]
        have : (1 - z) * Y x ≤ (1 - x) * Y x :=
          mul_le_mul_of_nonneg_right (by linarith [hj.2]) (Yf_nonneg (hy i hi) _)
        nlinarith
      linarith
    have int1 : IntervalIntegrable (fun z => c i * (1 - z)⁻¹) volume 0 q :=
      (inv_cont.const_smul (c i)).intervalIntegrable
    have int2 := E_int i hi (a i) (ha i hi).le
    have low : ∫ z in (0:ℝ)..q, f z ≤ c i + E i (a i) - q * c i := by
      have h1 : ∫ z in (0:ℝ)..q, f z
          ≤ ∫ z in (0:ℝ)..q, (c i * (1 - z)⁻¹ + D i (a i * z) * (1 - z)⁻¹ - c i) := by
        refine integral_mono_on q0 (f_int _ _) ((int1.add int2).sub intervalIntegrable_const)
          fun z hz => ?_
        have := key z hz.1 (lt_of_le_of_lt hz.2 q1)
        linarith
      rw [integral_sub (int1.add int2) intervalIntegrable_const, integral_add int1 int2,
        intervalIntegral.integral_const_mul, hq, inv_integral, intervalIntegral.integral_const,
        ← hq] at h1
      simpa [hE, mul_comm] using h1
    have high : ∫ z in q..1, f z ≤ (1 - q) * (P - Y (xs i)) := by
      have := integral_mono_on q1.le (f_int _ _) intervalIntegrable_const
        (fun z _ => f_total z)
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      exact this
    rw [loss_eq, ← integral_add_adjacent_intervals (f_int 0 q) (f_int q 1)]
    have e : 1 - q = Real.exp (-1) := by rw [hq]; ring
    have e' : q = 1 - Real.exp (-1) := hq
    rw [e] at high
    have : 0 ≤ Real.exp (-1) * (Y (xs i) - c i) :=
      mul_nonneg (Real.exp_pos _).le (by linarith)
    rw [e'] at low ⊢
    rw [e'] at high
    linarith
  have pool : ∑ i ∈ I, E i (a i) ≤ M * Real.exp (-1) := by
    have h1 : ∑ i ∈ I, E i (a i) ≤ ∑ i ∈ I, E i M := by
      refine sum_le_sum fun i hi => ?_
      refine integral_mono_on q0 (E_int i hi _ (ha i hi).le) (E_int i hi _ hM0) fun z hz => ?_
      refine mul_le_mul_of_nonneg_right
        (D_mono i hi (mul_le_mul_of_nonneg_right (hM i hi) hz.1)) ?_
      have := hz.2
      exact inv_nonneg.mpr (by linarith)
    have h2 : ∑ i ∈ I, E i M ≤ ∫ z in (0:ℝ)..q, (M * (1 - z)⁻¹ - M) := by
      simp only [hE]
      rw [← intervalIntegral.integral_finsetSum (fun i hi => E_int i hi M hM0)]
      have int3 : IntervalIntegrable (fun z => M * (1 - z)⁻¹) volume 0 q :=
        (inv_cont.const_smul M).intervalIntegrable
      refine integral_mono_on q0 ?_ (int3.sub intervalIntegrable_const) fun z hz => ?_
      · have := IntervalIntegrable.sum (μ := volume) (a := 0) (b := q) I
          (f := fun i z => D i (M * z) * (1 - z)⁻¹) (fun i hi => E_int i hi M hM0)
        simpa only [Finset.sum_fn] using this
      have h1z : 0 < 1 - z := by linarith [hz.2]
      rw [← sum_mul]
      have := D_sum (M * z) (mul_nonneg hM0 hz.1)
      have e : M * (1 - z)⁻¹ - M = (M * z) * (1 - z)⁻¹ := by
        field_simp
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_right this (inv_nonneg.mpr h1z.le)
    have int3 : IntervalIntegrable (fun z => M * (1 - z)⁻¹) volume 0 q :=
      (inv_cont.const_smul M).intervalIntegrable
    have h3 : ∫ z in (0:ℝ)..q, (M * (1 - z)⁻¹ - M) = M * Real.exp (-1) := by
      rw [integral_sub int3 intervalIntegrable_const, intervalIntegral.integral_const_mul, hq,
        inv_integral, intervalIntegral.integral_const]
      simp
      ring
    linarith
  calc _ ≤ ∑ i ∈ I, ((∑ j ∈ S i, y i j) * Real.exp (-1) + E i (a i)) := sum_le_sum loss
    _ = (∑ i ∈ I, ∑ j ∈ S i, y i j) * Real.exp (-1) + ∑ i ∈ I, E i (a i) := by
        rw [sum_add_distrib, sum_mul]
    _ ≤ _ := by rw [add_mul]; linarith

end Pool

/-! ### The two mechanisms -/

theorem shared_min_upper (hμ : ∀ j i, 0 ≤ μ j i) (hv0 : ∀ j, 0 ≤ v j)
    (hv : Function.Injective v) (hs : SharedOnlyMin v w μ) :
    ∃ x p, IsBIC v w μ x p ∧ opt v w μ ≤ (1 + Real.exp (-1)) * welfare v w μ x := by
  classical
  have e0 := Real.exp_pos (-1)
  have wel : ∀ x : σ → β → Bool, welfare v w μ x
      = (∑ j, ∑ i, μ j i * v j) + ∑ j, ∑ i, (if x j i then μ j i * (w i - v j) else 0) := by
    intro x
    unfold welfare
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have base0 : 0 ≤ ∑ j, ∑ i, μ j i * v j :=
    sum_nonneg fun j _ => sum_nonneg fun i _ => mul_nonneg (hμ j i) (hv0 j)
  have opt_eq : opt v w μ
      = (∑ j, ∑ i, μ j i * v j) + ∑ j, ∑ i, (if Active v w μ j i then μ j i * (w i - v j) else 0) := by
    unfold opt
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [max_eq_right h.2.le]; ring
    · rcases (hμ j i).lt_or_eq with h0 | h0
      · have : w i ≤ v j := not_lt.mp fun hlt => h ⟨h0, hlt⟩
        rw [max_eq_left this]; ring
      · rw [← h0]; ring
  by_cases hne : ∃ j i, Active v w μ j i
  swap
  · -- no beneficial trade at all
    refine ⟨fun _ _ => false, fun _ _ => 0, ⟨fun j i h => by simp at h, fun _ _ => by simp,
      fun _ _ => by simp⟩, ?_⟩
    have z : ∑ j, ∑ i, (if Active v w μ j i then μ j i * (w i - v j) else 0) = 0 :=
      sum_eq_zero fun j _ => sum_eq_zero fun i _ => ite_eq_right fun h => hne ⟨j, i, h⟩
    rw [opt_eq, z, wel]
    simp only [Bool.false_eq_true, ite_false, sum_const_zero, add_zero]
    nlinarith
  -- the minimum active seller `j0`
  obtain ⟨j0, hj0, hmin⟩ : ∃ j0, (∃ i, Active v w μ j0 i) ∧
      ∀ j i, Active v w μ j i → v j0 ≤ v j := by
    obtain ⟨j1, i1, h1⟩ := hne
    obtain ⟨j0, hj0, hmin⟩ := exists_min_image (univ.filter fun j => ∃ i, Active v w μ j i) v
      ⟨j1, mem_filter.mpr ⟨mem_univ _, i1, h1⟩⟩
    exact ⟨j0, (mem_filter.mp hj0).2,
      fun j i h => hmin j (mem_filter.mpr ⟨mem_univ _, i, h⟩)⟩
  set m := v j0 with hm
  have m0 : 0 ≤ m := hv0 j0
  set I : Finset β := univ.filter fun i => Active v w μ j0 i with hI
  set S : β → Finset σ := fun i => univ.filter fun j => j ≠ j0 ∧ Active v w μ j i with hS
  set ξ : β → σ → ℝ := fun i j => (v j - m) / (w i - m) with hξ
  set y : β → σ → ℝ := fun i j => μ j i * (w i - m) with hy
  set a : β → ℝ := fun i => μ j0 i * (w i - m) with ha
  have memI : ∀ i, i ∈ I ↔ Active v w μ j0 i := fun i => by simp [hI]
  have memS : ∀ i j, j ∈ S i ↔ j ≠ j0 ∧ Active v w μ j i := fun i j => by simp [hS]
  have gt_min : ∀ j i, j ≠ j0 → Active v w μ j i → m < v j := fun j i hj h =>
    lt_of_le_of_ne (hmin j i h) fun e => hj (hv e.symm)
  have uniq : ∀ j i i', j ≠ j0 → Active v w μ j i → Active v w μ j i' → i = i' := by
    intro j i i' hj h h'
    obtain ⟨i0, h0⟩ := hj0
    exact hs j i i' h h' ⟨j0, i0, h0, gt_min j i hj h⟩
  have width : ∀ i ∈ I, 0 < w i - m := fun i hi => sub_pos.mpr ((memI i).mp hi).2
  have ha0 : ∀ i ∈ I, 0 < a i := fun i hi => mul_pos ((memI i).mp hi).1 (width i hi)
  have hξ01 : ∀ i ∈ I, ∀ j ∈ S i, 0 < ξ i j ∧ ξ i j < 1 := by
    intro i hi j hj
    obtain ⟨h1, h2⟩ := (memS i j).mp hj
    have := gt_min j i h1 h2
    refine ⟨div_pos (by linarith) (width i hi), ?_⟩
    rw [hξ]
    try dsimp only
    rw [div_lt_one (width i hi)]
    linarith [h2.2]
  have hy0 : ∀ i ∈ I, ∀ j ∈ S i, 0 ≤ y i j := fun i hi j _ => mul_nonneg (hμ j i) (width i hi).le
  -- the largest column
  have Ine : I.Nonempty := by
    obtain ⟨i0, h0⟩ := hj0
    exact ⟨i0, (memI i0).mpr h0⟩
  obtain ⟨k, hk, hkmax⟩ := exists_max_image I a Ine
  set M := a k with hMk
  have M0 : 0 ≤ M := (ha0 k hk).le
  set P := ∑ i ∈ I, ∑ j ∈ S i, y i j with hP
  obtain ⟨xs, c, hgrid, hcdef, hbudget, hloss⟩ :=
    cutoffs I S ξ y a hξ01 hy0 ha0 M M0 hkmax
  have xs_b : ∀ i ∈ I, 0 ≤ xs i ∧ xs i < 1 := fun i hi => grid_bounds (hξ01 i hi) (hgrid i hi)
  have c0 : ∀ i ∈ I, 0 ≤ c i := by
    intro i hi
    rw [hcdef i hi]
    exact val_nonneg (hξ01 i hi) (hy0 i hi) (ha0 i hi).le (hgrid i hi)
  have ca : ∀ i ∈ I, c i / a i ≤ xs i := by
    intro i hi
    rw [div_le_iff₀ (ha0 i hi), hcdef i hi, mul_comm (xs i)]
    exact min_le_left _ _
  have v_of : ∀ i ∈ I, ∀ j, v j - m = (w i - m) * ξ i j := by
    intro i hi j
    have := (width i hi).ne'
    rw [hξ]; field_simp
  have sumI : ∀ f : β → ℝ, (∑ i, if Active v w μ j0 i then f i else 0) = ∑ i ∈ I, f i :=
    fun f => by rw [hI, sum_filter]
  ----- first mechanism: all beneficial trades, except zero seller below the offer `h`
  set h := w k with hh
  have hm' : m < h := by have := width k hk; linarith
  set x1 : σ → β → Bool := fun j i => decide (Active v w μ j i ∧ (j = j0 → h ≤ w i)) with hx1
  set p1 : σ → β → ℝ := fun j i => if j = j0 then h else w i with hp1
  have x1t : ∀ j i, x1 j i = true ↔ Active v w μ j i ∧ (j = j0 → h ≤ w i) := fun j i => by
    rw [hx1]; exact decide_eq_true_iff
  have ir1 : ∀ j i, x1 j i = true → v j ≤ p1 j i ∧ p1 j i ≤ w i := by
    intro j i ht
    obtain ⟨hA, hz⟩ := (x1t j i).mp ht
    by_cases hj : j = j0
    · simp only [hp1, ite_eq_left hj]
      exact ⟨by rw [hj]; exact hm'.le, hz hj⟩
    · simp only [hp1, ite_eq_right hj]
      exact ⟨hA.2.le, le_rfl⟩
  have BIC1 : IsBIC v w μ x1 p1 := by
    refine isBIC_of_active hμ (fun j i ht => ((x1t j i).mp ht).1) ir1 (fun j j' => ?_)
      (fun i i' => ?_)
    · by_cases hj : j = j0
      swap
      · refine sum_le_sum fun i _ => ?_
        split_ifs with hA ht' ht ht
        · refine mul_le_mul_of_nonneg_left ?_ (hμ j i)
          have h1 := (ir1 j' i ht').2
          have h2 : p1 j i = w i := by simp only [hp1, ite_eq_right hj]
          rw [h2]; linarith
        · exact absurd ((x1t j i).mpr ⟨hA, fun e => absurd e hj⟩) ht
        · refine mul_le_mul_of_nonneg_left ?_ (hμ j i)
          have h2 : p1 j i = w i := by simp only [hp1, ite_eq_right hj]
          rw [h2]; linarith [hA.2]
        · exact le_rfl
        · exact le_rfl
      subst hj
      by_cases hj' : j' = j
      · rw [hj']
      rw [sumI (fun i => μ j i * (if x1 j' i then p1 j' i - v j else 0)),
        sumI (fun i => μ j i * (if x1 j i then p1 j i - v j else 0))]
      have truth0 : ∀ i ∈ I, 0 ≤ μ j i * (if x1 j i then p1 j i - v j else 0) := by
        intro i _
        refine mul_nonneg (hμ j i) ?_
        split_ifs with ht
        · linarith [(ir1 j i ht).1]
        · exact le_rfl
      have truthk : M ≤ μ j k * (if x1 j k then p1 j k - v j else 0) := by
        have : x1 j k = true := (x1t j k).mpr ⟨(memI k).mp hk, fun _ => le_rfl⟩
        rw [ite_eq_left this]
        simp only [hp1, ite_true]
        exact le_of_eq rfl
      refine le_trans ?_ (le_trans truthk (single_le_sum truth0 hk))
      by_cases hdev : ∃ i ∈ I, x1 j' i = true
      swap
      · rw [sum_eq_zero fun i hi => ?_]
        · exact M0
        rw [ite_eq_right (fun ht => hdev ⟨i, hi, ht⟩), mul_zero]
      obtain ⟨i1, hi1, ht1⟩ := hdev
      rw [sum_eq_single_of_mem i1 hi1]
      · rw [ite_eq_left ht1]
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (hμ j i1)) (hkmax i1 hi1)
        linarith [(ir1 j' i1 ht1).2]
      · intro i _ hne'
        rw [ite_eq_right, mul_zero]
        intro ht
        exact hne' (uniq j' i i1 hj' ((x1t j' i).mp ht).1 ((x1t j' i1).mp ht1).1)
    · refine sum_le_sum fun j _ => ?_
      split_ifs with hA ht' ht ht
      · refine mul_le_mul_of_nonneg_left ?_ (hμ j i)
        by_cases hj : j = j0
        · have e1 : p1 j i' = h := by simp only [hp1, ite_eq_left hj]
          have e2 : p1 j i = h := by simp only [hp1, ite_eq_left hj]
          rw [e1, e2]
        · have := uniq j i i' hj hA ((x1t j i').mp ht').1
          rw [this]
      · by_cases hj : j = j0
        · have : ¬ h ≤ w i := fun hw => ht ((x1t j i).mpr ⟨hA, fun _ => hw⟩)
          have e1 : p1 j i' = h := by simp only [hp1, ite_eq_left hj]
          rw [e1]
          exact mul_le_mul_of_nonneg_left (by linarith [not_le.mp this]) (hμ j i)
        · exact absurd ((x1t j i).mpr ⟨hA, fun e => absurd e hj⟩) ht
      · refine mul_le_mul_of_nonneg_left ?_ (hμ j i)
        linarith [(ir1 j i ht).2]
      · exact le_rfl
      · exact le_rfl
  ----- second mechanism: cutoffs
  set x2 : σ → β → Bool := fun j i =>
    decide (Active v w μ j i ∧ (j ≠ j0 → i ∈ I → ξ i j ≤ xs i)) with hx2
  set p2 : σ → β → ℝ := fun j i =>
    if i ∈ I then (if j = j0 then m + (w i - m) * (c i / a i) else m + (w i - m) * xs i)
    else w i with hp2
  have x2t : ∀ j i, x2 j i = true ↔ Active v w μ j i ∧ (j ≠ j0 → i ∈ I → ξ i j ≤ xs i) :=
    fun j i => by rw [hx2]; exact decide_eq_true_iff
  have ir2 : ∀ j i, x2 j i = true → v j ≤ p2 j i ∧ p2 j i ≤ w i := by
    intro j i ht
    obtain ⟨hA, hz⟩ := (x2t j i).mp ht
    by_cases hi : i ∈ I
    swap
    · simp only [hp2, ite_eq_right hi]
      exact ⟨hA.2.le, le_rfl⟩
    have W := width i hi
    have X := xs_b i hi
    by_cases hj : j = j0
    · simp only [hp2, ite_eq_left hi, ite_eq_left hj]
      have h1 : 0 ≤ c i / a i := div_nonneg (c0 i hi) (ha0 i hi).le
      have h2 : c i / a i ≤ 1 := le_trans (ca i hi) X.2.le
      have h3 := mul_nonneg W.le h1
      have h4 := mul_le_mul_of_nonneg_left h2 W.le
      exact ⟨by rw [hj, ← hm]; linarith, by linarith⟩
    · simp only [hp2, ite_eq_left hi, ite_eq_right hj]
      have h1 := mul_le_mul_of_nonneg_left (hz hj hi) W.le
      have h2 := mul_le_mul_of_nonneg_left X.2.le W.le
      have := v_of i hi j
      exact ⟨by linarith, by linarith⟩
  have truth2 : ∀ i ∈ I, ∀ j, j ≠ j0 → Active v w μ j i →
      (if x2 j i then p2 j i - v j else 0)
        = if ξ i j ≤ xs i then (w i - m) * (xs i - ξ i j) else 0 := by
    intro i hi j hj hA
    have e : (x2 j i = true) ↔ ξ i j ≤ xs i := by
      rw [x2t]; exact ⟨fun t => t.2 hj hi, fun t => ⟨hA, fun _ _ => t⟩⟩
    have pe : p2 j i - v j = (w i - m) * (xs i - ξ i j) := by
      simp only [hp2, ite_eq_left hi, ite_eq_right hj]
      have := v_of i hi j
      linarith
    by_cases ht : ξ i j ≤ xs i
    · rw [ite_eq_left ht, ite_eq_left (e.mpr ht), pe]
    · rw [ite_eq_right ht, ite_eq_right (mt e.mp ht)]
  have zero2 : ∀ i ∈ I, x2 j0 i = true ∧ p2 j0 i = m + (w i - m) * (c i / a i) := by
    intro i hi
    refine ⟨(x2t j0 i).mpr ⟨(memI i).mp hi, fun e => absurd rfl e⟩, ?_⟩
    simp only [hp2, ite_eq_left hi, ite_true]
  have BIC2 : IsBIC v w μ x2 p2 := by
    refine isBIC_of_active hμ (fun j i ht => ((x2t j i).mp ht).1) ir2 (fun j j' => ?_)
      (fun i i' => ?_)
    · by_cases hj : j = j0
      swap
      · refine sum_le_sum fun i _ => ?_
        split_ifs with hA ht' ht ht
        rotate_right
        · exact le_rfl
        all_goals by_cases hi : i ∈ I
        -- deviation trades, truth trades
        · refine mul_le_mul_of_nonneg_left ?_ (hμ j i)
          have e := truth2 i hi j hj hA
          rw [ite_eq_left ht] at e
          rw [e]
          have W := width i hi
          have ve := v_of i hi j
          have le : p2 j' i - v j ≤ (w i - m) * (xs i - ξ i j) := by
            by_cases hj' : j' = j0
            · rw [hj', (zero2 i hi).2]
              have := mul_le_mul_of_nonneg_left (ca i hi) W.le
              linarith
            · have hz := ((x2t j' i).mp ht').2 hj' hi
              simp only [hp2, ite_eq_left hi, ite_eq_right hj']
              linarith
          split_ifs at e ⊢ with hc
          · exact le
          · exact absurd (((x2t j i).mp ht).2 hj hi) hc
        · refine mul_le_mul_of_nonneg_left ?_ (hμ j i)
          have h1 := (ir2 j' i ht').2
          have h2 : p2 j i = w i := by simp only [hp2, ite_eq_right hi]
          rw [h2]; linarith
        -- deviation trades, truth does not
        · refine mul_le_mul_of_nonneg_left ?_ (hμ j i)
          have hc : ¬ ξ i j ≤ xs i := fun hc => ht ((x2t j i).mpr ⟨hA, fun _ _ => hc⟩)
          have W := width i hi
          have ve := v_of i hi j
          have big := mul_lt_mul_of_pos_left (not_le.mp hc) W
          by_cases hj' : j' = j0
          · rw [hj', (zero2 i hi).2]
            have := mul_le_mul_of_nonneg_left (ca i hi) W.le
            linarith
          · have hz := ((x2t j' i).mp ht').2 hj' hi
            simp only [hp2, ite_eq_left hi, ite_eq_right hj']
            linarith
        · exact absurd ((x2t j i).mpr ⟨hA, fun _ h => absurd h hi⟩) ht
        -- deviation does not trade, truth does
        · refine mul_le_mul_of_nonneg_left ?_ (hμ j i)
          linarith [(ir2 j i ht).1]
        · refine mul_le_mul_of_nonneg_left ?_ (hμ j i)
          linarith [(ir2 j i ht).1]
        · exact le_rfl
        · exact le_rfl
      subst hj
      by_cases hj' : j' = j
      · rw [hj']
      rw [sumI (fun i => μ j i * (if x2 j' i then p2 j' i - v j else 0)),
        sumI (fun i => μ j i * (if x2 j i then p2 j i - v j else 0))]
      have truth : ∑ i ∈ I, μ j i * (if x2 j i then p2 j i - v j else 0) = ∑ i ∈ I, c i := by
        refine sum_congr rfl fun i hi => ?_
        rw [ite_eq_left (zero2 i hi).1, (zero2 i hi).2, ← hm]
        have e : μ j i * (m + (w i - m) * (c i / a i) - m) = a i * (c i / a i) := by
          rw [ha]; ring
        rw [e, mul_div_cancel₀ _ (ha0 i hi).ne']
      rw [truth]
      by_cases hdev : ∃ i ∈ I, x2 j' i = true
      swap
      · rw [sum_eq_zero fun i hi => ?_]
        · exact sum_nonneg c0
        rw [ite_eq_right (fun ht => hdev ⟨i, hi, ht⟩), mul_zero]
      obtain ⟨i1, hi1, ht1⟩ := hdev
      rw [sum_eq_single_of_mem i1 hi1]
      · rw [ite_eq_left ht1]
        have e : μ j i1 * (p2 j' i1 - v j) = a i1 * xs i1 := by
          simp only [hp2, ite_eq_left hi1, ite_eq_right hj']
          rw [← hm, ha]; ring
        rw [e]
        exact hbudget i1 hi1
      · intro i _ hne'
        rw [ite_eq_right, mul_zero]
        intro ht
        exact hne' (uniq j' i i1 hj' ((x2t j' i).mp ht).1 ((x2t j' i1).mp ht1).1)
    · by_cases hii : i' = i
      · rw [hii]
      -- a different report trades only with the minimum seller
      have dev : ∀ j, j ≠ j0 →
          (if Active v w μ j i then μ j i * (if x2 j i' then w i - p2 j i' else 0) else 0) = 0 := by
        intro j hj
        split_ifs with hA ht
        · exact absurd (uniq j i i' hj hA ((x2t j i').mp ht).1).symm hii
        · simp
        · rfl
      have devsum : ∑ j, (if Active v w μ j i then μ j i * (if x2 j i' then w i - p2 j i' else 0) else 0)
          = (if Active v w μ j0 i then μ j0 i * (if x2 j0 i' then w i - p2 j0 i' else 0) else 0) :=
        sum_eq_single_of_mem j0 (mem_univ _) (fun j _ hj => dev j hj)
      rw [devsum]
      have truth0 : ∀ j, 0 ≤ (if Active v w μ j i then μ j i * (if x2 j i then w i - p2 j i else 0)
          else 0) := by
        intro j
        split_ifs with hA ht
        · exact mul_nonneg (hμ j i) (by linarith [(ir2 j i ht).2])
        · simp
        · exact le_rfl
      by_cases hA : Active v w μ j0 i
      swap
      · rw [ite_eq_right hA]; exact sum_nonneg fun j _ => truth0 j
      have hi : i ∈ I := (memI i).mpr hA
      have W := width i hi
      have X := xs_b i hi
      have dev_le : (if Active v w μ j0 i then μ j0 i * (if x2 j0 i' then w i - p2 j0 i' else 0)
          else 0) ≤ a i := by
        rw [ite_eq_left hA, ha]
        try dsimp only
        refine mul_le_mul_of_nonneg_left ?_ (hμ j0 i)
        split_ifs with ht
        · have := (ir2 j0 i' ht).1
          rw [← hm] at this
          linarith
        · exact W.le
      refine le_trans dev_le ?_
      have split : ∑ j, (if Active v w μ j i then μ j i * (if x2 j i then w i - p2 j i else 0) else 0)
          = μ j0 i * (w i - p2 j0 i)
            + ∑ j ∈ S i, μ j i * (if x2 j i then w i - p2 j i else 0) := by
        rw [← sum_filter]
        have e : (univ.filter fun j => Active v w μ j i) = insert j0 (S i) := by
          ext j
          simp only [mem_filter, mem_univ, true_and, mem_insert, memS]
          by_cases hj : j = j0
          · simp [hj, hA]
          · simp [hj]
        have nm : j0 ∉ S i := fun hc => ((memS i j0).mp hc).1 rfl
        rw [e, sum_insert nm, ite_eq_left (zero2 i hi).1]
      rw [split, (zero2 i hi).2]
      have z : μ j0 i * (w i - (m + (w i - m) * (c i / a i))) = a i - c i := by
        have e : μ j0 i * (w i - (m + (w i - m) * (c i / a i))) = a i - a i * (c i / a i) := by
          rw [ha]; ring
        rw [e, mul_div_cancel₀ _ (ha0 i hi).ne']
      have pos : ∑ j ∈ S i, μ j i * (if x2 j i then w i - p2 j i else 0)
          = (1 - xs i) * Yf (S i) (ξ i) (y i) (xs i) := by
        unfold Yf
        rw [mul_sum]
        refine sum_congr rfl fun j hj => ?_
        obtain ⟨h1, h2⟩ := (memS i j).mp hj
        have e : (x2 j i = true) ↔ ξ i j ≤ xs i := by
          rw [x2t]; exact ⟨fun t => t.2 h1 hi, fun t => ⟨h2, fun _ _ => t⟩⟩
        have pe : p2 j i = m + (w i - m) * xs i := by
          simp only [hp2, ite_eq_left hi, ite_eq_right h1]
        by_cases ht : ξ i j ≤ xs i
        · rw [ite_eq_left ht, ite_eq_left (e.mpr ht), pe, hy]; ring
        · rw [ite_eq_right ht, ite_eq_right (mt e.mp ht), mul_zero, mul_zero]
      rw [z, pos]
      have : c i ≤ (1 - xs i) * Yf (S i) (ξ i) (y i) (xs i) := by
        rw [hcdef i hi]; exact min_le_right _ _
      linarith
  ----- welfare of the two mechanisms
  have W1 : P + M ≤ welfare v w μ x1 := by
    set Q : σ → β → ℝ := fun j i =>
      (if i ∈ I then (if j ∈ S i then y i j else 0) else 0)
        + (if i = k then (if j = j0 then M else 0) else 0) with hQ
    have sumQ : ∑ j, ∑ i, Q j i = P + M := by
      simp only [hQ, sum_add_distrib]
      congr 1
      · rw [sum_comm, hP]
        have e : ∀ i, (∑ j, if i ∈ I then (if j ∈ S i then y i j else 0) else 0)
            = if i ∈ I then ∑ j ∈ S i, y i j else 0 := by
          intro i
          split_ifs
          · rw [sum_ite_mem, univ_inter]
          · simp
        simp only [e]
        rw [sum_ite_mem, univ_inter]
      · simp
    rw [← sumQ]
    refine sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
    have nonneg : 0 ≤ μ j i * (if x1 j i then w i else v j) := by
      refine mul_nonneg (hμ j i) ?_
      split_ifs with ht
      · have := ir1 j i ht
        linarith [hv0 j]
      · exact hv0 j
    by_cases hj : j = j0
    · have nS : j ∉ S i := fun hc => ((memS i j).mp hc).1 hj
      have e1 : Q j i = if i = k then M else 0 := by
        simp only [hQ, ite_eq_right nS, ite_self, zero_add, ite_eq_left hj]
      rw [e1]
      split_ifs with hik ht ht
      · have : M = μ j i * (w i - m) := by rw [hj, hik]
        rw [this]
        exact mul_le_mul_of_nonneg_left (by linarith) (hμ j i)
      · exact absurd ((x1t j i).mpr ⟨by rw [hj, hik]; exact (memI k).mp hk,
          fun _ => by rw [hik]⟩) ht
      · rwa [ite_eq_left ht] at nonneg
      · rwa [ite_eq_right ht] at nonneg
    · have e1 : Q j i = if i ∈ I then (if j ∈ S i then y i j else 0) else 0 := by
        simp only [hQ, ite_eq_right hj, ite_self, add_zero]
      rw [e1]
      split_ifs with hi hjS ht ht ht ht
      · rw [hy]
        exact mul_le_mul_of_nonneg_left (by linarith) (hμ j i)
      · exact absurd ((x1t j i).mpr ⟨((memS i j).mp hjS).2, fun e => absurd e hj⟩) ht
      · rwa [ite_eq_left ht] at nonneg
      · rwa [ite_eq_right ht] at nonneg
      · rwa [ite_eq_left ht] at nonneg
      · rwa [ite_eq_right ht] at nonneg
  have W2 : opt v w μ - welfare v w μ x2 ≤ (P + M) * Real.exp (-1) := by
    refine le_trans (le_of_eq ?_) hloss
    have e : opt v w μ - welfare v w μ x2 = ∑ j, ∑ i,
        (if i ∈ I then (if j ∈ S i then
          (if xs i < ξ i j then y i j * (1 - ξ i j) else 0) else 0) else 0) := by
      rw [opt_eq, wel, add_sub_add_left_eq_sub, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases hA : Active v w μ j i
      swap
      · have nx : ¬ x2 j i = true := fun ht => hA ((x2t j i).mp ht).1
        have nS : j ∉ S i := fun hc => hA ((memS i j).mp hc).2
        rw [ite_eq_right hA, ite_eq_right nx, ite_eq_right nS]; simp
      rw [ite_eq_left hA]
      by_cases ht : x2 j i = true
      · rw [ite_eq_left ht, sub_self]
        split_ifs with hi hjS hlt
        · have := ((x2t j i).mp ht).2 ((memS i j).mp hjS).1 hi
          linarith
        all_goals rfl
      · rw [ite_eq_right ht, sub_zero]
        have h' : j ≠ j0 ∧ i ∈ I ∧ ¬ ξ i j ≤ xs i := by
          by_contra hc
          exact ht ((x2t j i).mpr ⟨hA, fun h1 h2 => by_contra fun h3 => hc ⟨h1, h2, h3⟩⟩)
        obtain ⟨h1, h2, h3⟩ := h'
        rw [ite_eq_left h2, ite_eq_left ((memS i j).mpr ⟨h1, hA⟩), ite_eq_left (not_le.mp h3), hy]
        have := v_of i h2 j
        have ev : v j = m + (w i - m) * ξ i j := by linarith
        try dsimp only
        rw [ev]; ring
    rw [e, sum_comm]
    have e2 : ∀ i, (∑ j, if i ∈ I then (if j ∈ S i then
          (if xs i < ξ i j then y i j * (1 - ξ i j) else 0) else 0) else 0)
        = if i ∈ I then ∑ j ∈ S i, (if xs i < ξ i j then y i j * (1 - ξ i j) else 0) else 0 := by
      intro i
      split_ifs with hi
      · rw [sum_ite_mem, univ_inter]
      · simp
    simp only [e2]
    rw [sum_ite_mem, univ_inter]
  ----- the better of the two
  have PM : P + M ≤ welfare v w μ x1 := W1
  have key : (P + M) * Real.exp (-1) ≤ welfare v w μ x1 * Real.exp (-1) :=
    mul_le_mul_of_nonneg_right PM e0.le
  rcases le_total (welfare v w μ x2) (welfare v w μ x1) with hle | hle
  · exact ⟨x1, p1, BIC1, by nlinarith⟩
  · refine ⟨x2, p2, BIC2, ?_⟩
    have := mul_le_mul_of_nonneg_right hle e0.le
    nlinarith

/-! ### L-shaped distributions -/

/-- Every beneficial profile has seller value `0` or buyer value `H`. -/
theorem lshape_upper (hμ : ∀ j i, 0 ≤ μ j i) (hv0 : ∀ j, 0 ≤ v j)
    (hv : Function.Injective v) (hw : Function.Injective w) (H : ℝ)
    (hL : ∀ j i, Active v w μ j i → v j = 0 ∨ w i = H) :
    ∃ x p, IsBIC v w μ x p ∧ opt v w μ ≤ (1 + Real.exp (-1)) * welfare v w μ x := by
  refine shared_min_upper hμ hv0 hv fun j i i' h h' ⟨j', _, _, hlt⟩ => hw ?_
  have vj : v j ≠ 0 := by
    have := hv0 j'
    intro e; linarith
  rw [(hL j i h).resolve_left vj, (hL j i' h').resolve_left vj]

/-! ### Sharpness: the instance of `BicGap` belongs to the class -/

section Sharp

variable (n : ℕ)

def gv (j : Fin n) : ℝ := BicGap.sv n j
def gw (i : Fin (n + 1)) : ℝ := BicGap.bv n i
def gμ (j : Fin n) (i : Fin (n + 1)) : ℝ := BicGap.μ n j i

lemma opt_eq_bicGap : opt (gv n) (gw n) (gμ n) = BicGap.opt n := by
  unfold opt BicGap.opt gv gw gμ
  rw [← Fin.sum_univ_eq_sum_range
    (fun j => ∑ i ∈ range (n + 1), BicGap.μ n j i * max (BicGap.sv n j) (BicGap.bv n i))]
  refine sum_congr rfl fun j _ => ?_
  exact Fin.sum_univ_eq_sum_range
    (fun i => BicGap.μ n j i * max (BicGap.sv n j) (BicGap.bv n i)) (n + 1)

lemma welfare_eq_bicGap (x : ℕ → ℕ → Bool) :
    welfare (gv n) (gw n) (gμ n) (fun j i => x j i) = BicGap.welfare n x := by
  unfold welfare BicGap.welfare gv gw gμ
  rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ range (n + 1),
    BicGap.μ n j i * (if x j i then BicGap.bv n i else BicGap.sv n j))]
  refine sum_congr rfl fun j _ => ?_
  exact Fin.sum_univ_eq_sum_range
    (fun i => BicGap.μ n j i * (if x j i then BicGap.bv n i else BicGap.sv n j)) (n + 1)

lemma isBIC_iff_bicGap (x : ℕ → ℕ → Bool) (p : ℕ → ℕ → ℝ) :
    IsBIC (gv n) (gw n) (gμ n) (fun j i => x j i) (fun j i => p j i) ↔ BicGap.IsBIC n x p := by
  have S : ∀ f : ℕ → ℝ, ∑ i : Fin (n + 1), f i = ∑ i ∈ range (n + 1), f i :=
    fun f => Fin.sum_univ_eq_sum_range f (n + 1)
  have T : ∀ f : ℕ → ℝ, ∑ j : Fin n, f j = ∑ j ∈ range n, f j :=
    fun f => Fin.sum_univ_eq_sum_range f n
  constructor
  · intro M
    refine ⟨fun j hj i hi h => M.ir ⟨j, hj⟩ ⟨i, hi⟩ h, fun j hj j' hj' => ?_,
      fun i hi i' hi' => ?_⟩
    · rw [← S, ← S]; exact M.seller ⟨j, hj⟩ ⟨j', hj'⟩
    · rw [← T, ← T]; exact M.buyer ⟨i, hi⟩ ⟨i', hi'⟩
  · intro M
    refine ⟨fun j i h => M.ir j j.2 i i.2 h, fun j j' => ?_, fun i i' => ?_⟩
    · have := M.seller j j.2 j' j'.2
      rwa [← S, ← S] at this
    · have := M.buyer i i.2 i' i'.2
      rwa [← T, ← T] at this

end Sharp

end

end BicShared

/-! `BicGap.main`, restated so that the size bound `10 ≤ n` of the instance is kept
(same limit argument, built from the lemmas of `BicGap.lean`). -/
namespace BicGap

open Finset Filter Topology

noncomputable section

lemma main_large (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 10 ≤ n ∧ 0 < opt n ∧
      ∀ x p, IsBIC n x p → (1 + Real.exp (-1) - ε) * welfare n x ≤ opt n := by
  have lim : Tendsto (fun n => D n - Real.exp (D n / (1 - 2 * τ n)) * (Real.exp (-1) - ε)
      - τ n * (Real.exp (-1) - ε)) atTop (𝓝 (1 - Real.exp 1 * (Real.exp (-1) - ε) - 0 * (Real.exp (-1) - ε))) := by
    have hq : Tendsto (fun n => D n / (1 - 2 * τ n)) atTop (𝓝 1) := by
      have hb : Tendsto (fun n => 1 - 2 * τ n) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (τ_tendsto.const_mul (2:ℝ))
      have := D_tendsto.div hb one_ne_zero
      rw [div_one] at this
      exact this
    have he : Tendsto (fun n => Real.exp (D n / (1 - 2 * τ n))) atTop (𝓝 (Real.exp 1)) :=
      (Real.continuous_exp.tendsto 1).comp hq
    exact (D_tendsto.sub (he.mul_const _)).sub (τ_tendsto.mul_const _)
  have pos : 0 < 1 - Real.exp 1 * (Real.exp (-1) - ε) - 0 * (Real.exp (-1) - ε) := by
    have e : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add]; simp
    have : 0 < Real.exp 1 * ε := mul_pos (Real.exp_pos _) hε
    nlinarith
  obtain ⟨n, hlim, hn⟩ := ((lim.eventually_const_lt pos).and (eventually_ge_atTop 10)).exists
  have hn0 : 0 < n := by omega
  have hDn := D_nonneg hn
  have hWpos : 0 < W n := by
    rw [W_eq hn]
    have h1 := Fc_pos hn (show n - 1 < n by omega)
    have h2 := b_le hn (n-1)
    have h3 := τ_pos hn
    linarith
  refine ⟨n, hn, by rw [opt_eq hn]; linarith, fun x p M => ?_⟩
  have hw := welfare_nonneg hn x
  have hle := welfare_le hn M
  have hWE : W n ≤ Real.exp (D n / (1 - 2 * τ n)) + τ n := by
    rw [W_eq hn]
    have := Fc_le hn
    have := (b_pos hn (n-1)).le
    linarith
  have key : W n * (Real.exp (-1) - ε) ≤ D n := by
    by_cases h : 0 ≤ Real.exp (-1) - ε
    · have := mul_le_mul_of_nonneg_right hWE h
      nlinarith
    · have : W n * (Real.exp (-1) - ε) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hWpos.le (le_of_not_ge h)
      linarith
  rw [opt_eq hn]
  by_cases h : 0 ≤ 1 + Real.exp (-1) - ε
  · have := mul_le_mul_of_nonneg_left hle h
    nlinarith
  · have : (1 + Real.exp (-1) - ε) * welfare n x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hw
    linarith


end

end BicGap

namespace BicShared

open Finset

/-- **Sharpness.** For every `ε > 0` there is an instance satisfying the hypotheses of
`shared_min_upper` (and of `lshape_upper`) on which every BIC mechanism has ratio at least
`1 + e⁻¹ - ε`. -/
theorem shared_min_sharp (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, (∀ j i, 0 ≤ gμ n j i) ∧ (∀ j, 0 ≤ gv n j) ∧ Function.Injective (gv n) ∧
      Function.Injective (gw n) ∧ SharedOnlyMin (gv n) (gw n) (gμ n) ∧
      (∀ j i, Active (gv n) (gw n) (gμ n) j i → gv n j = 0 ∨ gw n i = 1) ∧
      0 < opt (gv n) (gw n) (gμ n) ∧
      (∃ x p, IsBIC (gv n) (gw n) (gμ n) x p) ∧
      ∀ x p, IsBIC (gv n) (gw n) (gμ n) x p →
        (1 + Real.exp (-1) - ε) * welfare (gv n) (gw n) (gμ n) x ≤ opt (gv n) (gw n) (gμ n) := by
  obtain ⟨n, hn, hopt, hbound⟩ := BicGap.main_large ε hε
  have hμ : ∀ j i, 0 ≤ gμ n j i := fun j i => BicGap.μ_nonneg hn j.2
  have hv0 : ∀ j, 0 ≤ gv n j := by
    intro j
    unfold gv BicGap.sv
    split_ifs
    · exact le_rfl
    · exact le_trans (BicGap.t_pos hn 0).le (BicGap.s_ge hn j j.2)
  have hv : Function.Injective (gv n) := by
    intro a b h
    have m := (BicGap.values_distinct hn).1
    rcases lt_trichotomy a.1 b.1 with h' | h' | h'
    · exact absurd h (m _ _ h' b.2).ne
    · exact Fin.ext h'
    · exact absurd h (m _ _ h' a.2).ne'
  have hw : Function.Injective (gw n) := by
    intro a b h
    have m := (BicGap.values_distinct hn).2
    rcases lt_trichotomy a.1 b.1 with h' | h' | h'
    · exact absurd h (m _ _ h' b.2).ne
    · exact Fin.ext h'
    · exact absurd h (m _ _ h' a.2).ne'
  have hL : ∀ j i, Active (gv n) (gw n) (gμ n) j i → gv n j = 0 ∨ gw n i = 1 := by
    intro j i h
    by_cases hj : j.1 = 0
    · exact Or.inl (by simp [gv, BicGap.sv, hj])
    refine Or.inr ?_
    by_cases hi : i.1 < n
    · have : gμ n j i = 0 := by simp [gμ, BicGap.μ, hj, hi]
      exact absurd h.1 (by rw [this]; exact lt_irrefl 0)
    · simp [gw, BicGap.bv, hi]
  have hs : SharedOnlyMin (gv n) (gw n) (gμ n) := by
    intro j i i' h h' ⟨j', _, _, hlt⟩
    have vj : gv n j ≠ 0 := by
      have := hv0 j'
      intro e; linarith
    exact hw (by rw [(hL j i h).resolve_left vj, (hL j i' h').resolve_left vj])
  refine ⟨n, hμ, hv0, hv, hw, hs, hL, by rwa [opt_eq_bicGap], ?_, fun x' p' M => ?_⟩
  · obtain ⟨x, p, M⟩ := BicGap.exists_BIC hn
    exact ⟨_, _, (isBIC_iff_bicGap n x p).mpr M⟩
  set x : ℕ → ℕ → Bool := fun j i =>
    if h : j < n ∧ i < n + 1 then x' ⟨j, h.1⟩ ⟨i, h.2⟩ else false with hx
  set p : ℕ → ℕ → ℝ := fun j i =>
    if h : j < n ∧ i < n + 1 then p' ⟨j, h.1⟩ ⟨i, h.2⟩ else 0 with hp
  have ex : (fun (j : Fin n) (i : Fin (n + 1)) => x j i) = x' := by
    funext j i; simp [hx, j.2, Nat.le_of_lt_succ i.2]
  have ep : (fun (j : Fin n) (i : Fin (n + 1)) => p j i) = p' := by
    funext j i; simp [hp, j.2, Nat.le_of_lt_succ i.2]
  have M' : BicGap.IsBIC n x p := (isBIC_iff_bicGap n x p).mp (by rw [ex, ep]; exact M)
  have := hbound x p M'
  rw [← opt_eq_bicGap, ← welfare_eq_bicGap, ex] at this
  exact this

end BicShared

#print axioms BicShared.shared_min_upper
#print axioms BicShared.lshape_upper
#print axioms BicShared.shared_min_sharp
