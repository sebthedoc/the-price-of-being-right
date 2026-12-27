import Mathlib

/-!
S. Janson, "Thresholds quantifying proportionality criteria for election methods",
arXiv:1810.06377v1, Conjecture 7.19 (Problem 7.20):

  π_PJR^Th-add(ℓ,S) = π_same^Th-add(ℓ,S) = ℓ / (ℓ + α_{S+1-ℓ}),   1 ≤ ℓ ≤ S,

where Th-add is Thiele's addition method (sequential PAV) and α_n is the value of the
linear programme (7.32).  Proved here: `Janson719.conjecture_7_19`.
-/

namespace Janson719

open Finset
open scoped Nat

/-! ### Definitions -/

variable {C : Type} [Fintype C] [DecidableEq C]

/-- Thiele score of candidate `c` when the set `E` is already elected; `v T` is the
(weighted) number of ballots approving exactly the set `T`. -/
def score (v : Finset C → ℚ) (E : Finset C) (c : C) : ℚ :=
  ∑ T, if c ∈ T then v T / (1 + ((T ∩ E).card : ℚ)) else 0

/-- The candidates elected before step `k`. -/
def pre {S : ℕ} (L : Fin S → C) (k : Fin S) : Finset C := (Iio k).image L

/-- `L` is a possible outcome (in order) of Thiele's addition method, any tie-breaking. -/
def IsRun {S : ℕ} (v : Finset C → ℚ) (L : Fin S → C) : Prop :=
  Function.Injective L ∧ ∀ k : Fin S, ∀ c ∉ pre L k, score v (pre L k) c ≤ score v (pre L k) (L k)

/-- Totals of the LP (7.32): ballots on `n` candidates such that they are elected in the
order `0, 1, …, n-1`, each with score at least 1. -/
def alphaSet (n : ℕ) : Set ℝ :=
  {t | ∃ x : Finset (Fin n) → ℚ, (∀ T, 0 ≤ x T) ∧ IsRun x id ∧
    (∀ k, 1 ≤ score x (pre id k) k) ∧ t = ((∑ T, x T : ℚ) : ℝ)}

/-- `α_n` of (7.32). -/
noncomputable def alpha (n : ℕ) : ℝ := sInf (alphaSet n)

/-- Proportion `|W|/|V|`: `w` are the ballots of `W`, `o` those of the other voters. -/
noncomputable def ratio (w o : Finset C → ℚ) : ℝ :=
  ((∑ T, w T : ℚ) : ℝ) / (((∑ T, w T) + ∑ T, o T : ℚ) : ℝ)

/-- Proportions with a bad outcome in the scenario PJR (Definition 6.1). -/
def pjrSet (ℓ S : ℕ) : Set ℝ :=
  {r | ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (w o : Finset C → ℚ)
      (A : Finset C) (L : Fin S → C),
    (∀ T, 0 ≤ w T) ∧ (∀ T, 0 ≤ o T) ∧ 0 < (∑ T, w T) + (∑ T, o T) ∧
    ℓ ≤ A.card ∧ (∀ T, w T ≠ 0 → A ⊆ T) ∧ IsRun (fun T => w T + o T) L ∧
    (univ.image L ∩ (univ.filter fun T => w T ≠ 0).biUnion id).card < ℓ ∧
    r = ratio w o}

/-- Proportions with a bad outcome in the scenario same (Definition 5.1). -/
def sameSet (ℓ S : ℕ) : Set ℝ :=
  {r | ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (w o : Finset C → ℚ)
      (A : Finset C) (L : Fin S → C),
    (∀ T, 0 ≤ w T) ∧ (∀ T, 0 ≤ o T) ∧ 0 < (∑ T, w T) + (∑ T, o T) ∧
    ℓ ≤ A.card ∧ (∀ T, w T ≠ 0 → T = A) ∧ IsRun (fun T => w T + o T) L ∧
    (univ.image L ∩ A).card < ℓ ∧
    r = ratio w o}

/-- `π_PJR(ℓ,S)` (Definition 2.4). -/
noncomputable def piPJR (ℓ S : ℕ) : ℝ := sSup (pjrSet ℓ S)

/-- `π_same(ℓ,S)` (Definition 2.4). -/
noncomputable def piSame (ℓ S : ℕ) : ℝ := sSup (sameSet ℓ S)

/-! ### The mixing weights -/

/-- Weight of the sub-ballot `Z ⊆ R`: each element of `R` kept with probability `q`,
where `q` has density `(N+1) q^N`. -/
def mix (N : ℕ) (R Z : Finset C) : ℚ :=
  (N + 1) * (N + Z.card)! * (R.card - Z.card)! / (N + R.card + 1)!

lemma mix_nonneg (N : ℕ) (R Z : Finset C) : 0 ≤ mix N R Z := by
  unfold mix; positivity

lemma mix_split (N : ℕ) {d : C} {R Z : Finset C} (hd : d ∉ R) (hZ : Z ⊆ R) :
    mix N (insert d R) Z + mix N (insert d R) (insert d Z) = mix N R Z := by
  have hdZ : d ∉ Z := fun h => hd (hZ h)
  have hle := card_le_card hZ
  unfold mix
  rw [card_insert_of_notMem hd, card_insert_of_notMem hdZ]
  have e1 : R.card + 1 - Z.card = (R.card - Z.card) + 1 := by omega
  have e2 : R.card + 1 - (Z.card + 1) = R.card - Z.card := by omega
  have e3 : N + (Z.card + 1) = (N + Z.card) + 1 := by omega
  have e4 : N + (R.card + 1) + 1 = (N + R.card + 1) + 1 := by omega
  rw [e1, e2, e3, e4, Nat.factorial_succ (R.card - Z.card), Nat.factorial_succ (N + Z.card),
    Nat.factorial_succ (N + R.card + 1)]
  have h5 : ((N + R.card + 1)! : ℚ) ≠ 0 := by positivity
  have h6 : (N : ℚ) + R.card + 1 + 1 ≠ 0 := by positivity
  push_cast [Nat.cast_sub hle]
  field_simp
  ring

/-- Elements on which the integrand does not depend can be marginalised out. -/
lemma mix_marginal (N : ℕ) (g : Finset C → ℚ) (R D : Finset C) (hD : Disjoint R D)
    (hg : ∀ d ∈ D, ∀ Z, g (insert d Z) = g Z) :
    ∑ Z ∈ (R ∪ D).powerset, mix N (R ∪ D) Z * g Z = ∑ Z ∈ R.powerset, mix N R Z * g Z := by
  induction D using Finset.induction with
  | empty => simp
  | @insert d D hdD ih =>
    rw [disjoint_insert_right] at hD
    have hd : d ∉ R ∪ D := by simp [hD.1, hdD]
    rw [union_insert, sum_powerset_insert hd, ← sum_add_distrib,
      ← ih hD.2 (fun e he => hg e (mem_insert_of_mem he))]
    refine sum_congr rfl fun Z hZ => ?_
    rw [mem_powerset] at hZ
    rw [hg d (mem_insert_self _ _), ← add_mul, mix_split N hd hZ]

lemma mix_sum (N : ℕ) (R : Finset C) : ∑ Z ∈ R.powerset, mix N R Z = 1 := by
  have h := mix_marginal (C := C) N (fun _ => 1) ∅ R (disjoint_empty_left _) (by simp)
  simp only [empty_union, mul_one, powerset_empty, sum_singleton] at h
  rw [h]
  unfold mix
  simp only [card_empty, add_zero, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one]
  rw [Nat.factorial_succ]
  have : (N ! : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- The key identity: mixing over sub-ballots imitates one extra unit of load. -/
lemma mix_key (N : ℕ) {c : C} {R P : Finset C} (hc : c ∈ R) (hP : P ⊆ R) (hcP : c ∉ P) :
    ∑ Z ∈ R.powerset, mix N R Z * (if c ∈ Z then 1 / (1 + (N : ℚ) + (Z ∩ P).card) else 0)
      = 1 / ((N : ℚ) + 2 + P.card) := by
  have hsub : insert c P ⊆ R := insert_subset hc hP
  have hR : R = insert c P ∪ (R \ insert c P) := (union_sdiff_of_subset hsub).symm
  have hmar := mix_marginal N
    (fun Z => if c ∈ Z then 1 / (1 + (N : ℚ) + (Z ∩ P).card) else 0)
    (insert c P) (R \ insert c P) disjoint_sdiff (by
      intro d hd Z
      rw [mem_sdiff, mem_insert, not_or] at hd
      have h1 : c ∈ insert d Z ↔ c ∈ Z := by
        rw [mem_insert]; exact or_iff_right (Ne.symm hd.2.1)
      simp only [h1, insert_inter_of_notMem hd.2.2])
  rw [← hR] at hmar
  rw [hmar, sum_powerset_insert hcP]
  have h0 : ∀ Z ∈ P.powerset, mix N (insert c P) Z *
      (if c ∈ Z then 1 / (1 + (N : ℚ) + (Z ∩ P).card) else 0) = 0 := by
    intro Z hZ
    rw [mem_powerset] at hZ
    rw [if_neg (fun h => hcP (hZ h)), mul_zero]
  have h1 : ∀ Z ∈ P.powerset, mix N (insert c P) (insert c Z) *
      (if c ∈ insert c Z then 1 / (1 + (N : ℚ) + (insert c Z ∩ P).card) else 0)
      = mix N P Z * (1 / ((N : ℚ) + 2 + P.card)) := by
    intro Z hZ
    rw [mem_powerset] at hZ
    have hcZ : c ∉ Z := fun h => hcP (hZ h)
    have hle := card_le_card hZ
    rw [if_pos (mem_insert_self _ _), insert_inter_of_notMem hcP, inter_eq_left.2 hZ]
    unfold mix
    rw [card_insert_of_notMem hcP, card_insert_of_notMem hcZ]
    have e2 : P.card + 1 - (Z.card + 1) = P.card - Z.card := by omega
    have e3 : N + (Z.card + 1) = (N + Z.card) + 1 := by omega
    have e4 : N + (P.card + 1) + 1 = (N + P.card + 1) + 1 := by omega
    rw [e2, e3, e4, Nat.factorial_succ (N + Z.card), Nat.factorial_succ (N + P.card + 1)]
    have h5 : ((N + P.card + 1)! : ℚ) ≠ 0 := by positivity
    have hN : (0 : ℚ) ≤ N := Nat.cast_nonneg _
    have hP0 : (0 : ℚ) ≤ P.card := Nat.cast_nonneg _
    have hZ0 : (0 : ℚ) ≤ Z.card := Nat.cast_nonneg _
    have h6 : (N : ℚ) + P.card + 1 + 1 ≠ 0 := by intro h; linarith
    have h7 : (N : ℚ) + 2 + P.card ≠ 0 := by intro h; linarith
    have h8 : (1 : ℚ) + N + Z.card ≠ 0 := by intro h; linarith
    push_cast
    field_simp
    ring
  rw [sum_congr rfl h0, sum_congr rfl h1, sum_const_zero, zero_add, ← sum_mul, mix_sum,
    one_mul]

/-! ### Removing loads -/

/-- Score contribution at step `i` of one ballot `T` carrying the extra load `a i`. -/
def lsc {n : ℕ} (T : Finset (Fin n)) (a : Fin n → ℕ) (i c : Fin n) : ℚ :=
  if c ∈ T then 1 / (1 + ((T ∩ Iio i).card : ℚ) + a i) else 0

/-- A loaded ballot can be replaced by plain ballots of the same total weight that give
the candidate `i` the same score at step `i` and later candidates no more. -/
lemma unload {n : ℕ} (T : Finset (Fin n)) (a : Fin n → ℕ) (ha : Monotone a) :
    ∃ y : Finset (Fin n) → ℚ, (∀ U, 0 ≤ y U) ∧ ∑ U, y U = 1 ∧
      (∀ i, ∑ U, y U * lsc U 0 i i = lsc T a i i) ∧
      (∀ i c, i ≤ c → ∑ U, y U * lsc U 0 i c ≤ lsc T a i c) := by
  induction hm : ∑ i, a i using Nat.strong_induction_on generalizing T a with
  | _ m ih =>
  by_cases hz : ∀ i, a i = 0
  · have h0 : a = 0 := funext hz
    have hs : ∀ i c, ∑ U, (if U = T then (1 : ℚ) else 0) * lsc U 0 i c = lsc T a i c := by
      intro i c
      simp [h0, ite_mul]
    exact ⟨fun U => if U = T then 1 else 0, fun U => by dsimp only; split <;> norm_num, by simp,
      fun i => hs i i, fun i c _ => le_of_eq (hs i c)⟩
  push Not at hz
  obtain ⟨i0, hi0⟩ := hz
  obtain ⟨imax, -, hmax⟩ := exists_max_image univ a ⟨i0, mem_univ _⟩
  set M := a imax with hM
  have hMpos : 0 < M := lt_of_lt_of_le (Nat.pos_of_ne_zero hi0) (hmax i0 (mem_univ _))
  have hne : (univ.filter fun i => a i = M).Nonempty := ⟨imax, by simp [hM]⟩
  set t := (univ.filter fun i => a i = M).min' hne with ht
  have hat : a t = M := (mem_filter.1 (min'_mem _ hne)).2
  have hlt : ∀ i, i < t → a i < M := by
    intro i hi
    refine lt_of_le_of_ne (hmax i (mem_univ _)) fun h => ?_
    exact absurd (min'_le (univ.filter fun i => a i = M) i (by simp [h])) (not_le.2 hi)
  have hge : ∀ i, t ≤ i → a i = M := fun i hi =>
    le_antisymm (hmax i (mem_univ _)) (hat ▸ ha hi)
  set a' : Fin n → ℕ := fun i => if i < t then a i else M - 1 with ha'
  have ha'mono : Monotone a' := by
    intro i j hij
    simp only [ha']
    by_cases hj : j < t
    · rw [if_pos hj, if_pos (lt_of_le_of_lt hij hj)]; exact ha hij
    · rw [if_neg hj]
      split
      · rename_i hi
        have := hlt i hi
        omega
      · exact le_rfl
  have hsum : ∑ i, a' i < m := by
    rw [← hm]
    refine sum_lt_sum (fun i _ => ?_) ⟨t, mem_univ _, ?_⟩
    · simp only [ha']
      split
      · exact le_rfl
      · rename_i hi
        rw [hge i (not_lt.1 hi)]; omega
    · simp only [ha', if_neg (lt_irrefl t), hat]; omega
  set F := T.filter (· < t) with hF
  set R := T.filter (fun c => ¬ c < t) with hR
  set N := F.card + (M - 1) with hN
  choose y hy0 hy1 hyeq hyle using fun Z : Finset (Fin n) =>
    ih _ hsum (F ∪ Z) a' ha'mono rfl
  have hstep : ∀ i c, ∑ U, (∑ Z ∈ R.powerset, mix N R Z * y Z U) * lsc U 0 i c
      = ∑ Z ∈ R.powerset, mix N R Z * ∑ U, y Z U * lsc U 0 i c := by
    intro i c
    simp only [sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  have hFZ : ∀ i Z, i < t → Z ⊆ R → (F ∪ Z) ∩ Iio i = T ∩ Iio i := by
    intro i Z hi hZ
    ext b
    simp only [mem_inter, mem_union, mem_Iio, hF, mem_filter]
    constructor
    · rintro ⟨h | h, hb⟩
      · exact ⟨h.1, hb⟩
      · exact ⟨(mem_filter.1 (hZ h)).1, hb⟩
    · rintro ⟨h, hb⟩
      exact ⟨Or.inl ⟨h, lt_trans hb hi⟩, hb⟩
  -- before the last increase of the load
  have hearly : ∀ i c, i < t →
      ∑ Z ∈ R.powerset, mix N R Z * lsc (F ∪ Z) a' i c ≤ lsc T a i c ∧
      (c < t → ∑ Z ∈ R.powerset, mix N R Z * lsc (F ∪ Z) a' i c = lsc T a i c) := by
    intro i c hi
    have hval : ∀ Z ∈ R.powerset, lsc (F ∪ Z) a' i c
        = if c ∈ F ∪ Z then 1 / (1 + ((T ∩ Iio i).card : ℚ) + a i) else 0 := by
      intro Z hZ
      rw [mem_powerset] at hZ
      simp only [lsc, hFZ i Z hi hZ, ha', if_pos hi]
    constructor
    · calc ∑ Z ∈ R.powerset, mix N R Z * lsc (F ∪ Z) a' i c
          ≤ ∑ Z ∈ R.powerset, mix N R Z * lsc T a i c := by
            refine sum_le_sum fun Z hZ => mul_le_mul_of_nonneg_left ?_ (mix_nonneg _ _ _)
            rw [hval Z hZ]
            rw [mem_powerset] at hZ
            by_cases hc : c ∈ F ∪ Z
            · have hcT : c ∈ T := by
                rcases mem_union.1 hc with h | h
                · exact (mem_filter.1 h).1
                · exact (mem_filter.1 (hZ h)).1
              simp only [lsc, if_pos hc, if_pos hcT, le_refl]
            · rw [if_neg hc]
              unfold lsc
              split <;> positivity
        _ = lsc T a i c := by rw [← sum_mul, mix_sum, one_mul]
    · intro hct
      have : ∀ Z ∈ R.powerset, mix N R Z * lsc (F ∪ Z) a' i c = mix N R Z * lsc T a i c := by
        intro Z hZ
        rw [hval Z hZ]
        rw [mem_powerset] at hZ
        have hiff : c ∈ F ∪ Z ↔ c ∈ T := by
          rw [mem_union]
          constructor
          · rintro (h | h)
            · exact (mem_filter.1 h).1
            · exact (mem_filter.1 (hZ h)).1
          · intro h
            exact Or.inl (mem_filter.2 ⟨h, hct⟩)
        simp only [lsc, hiff]
      rw [sum_congr rfl this, ← sum_mul, mix_sum, one_mul]
  -- after it
  have hlate : ∀ i c, t ≤ i → i ≤ c →
      ∑ Z ∈ R.powerset, mix N R Z * lsc (F ∪ Z) a' i c = lsc T a i c := by
    intro i c hi hic
    have hcF : c ∉ F := fun h => not_lt.2 (le_trans hi hic) (mem_filter.1 h).2
    set P := R ∩ Iio i with hP
    have hTP : T ∩ Iio i = F ∪ P := by
      ext b
      simp only [mem_inter, mem_union, mem_Iio, hF, hP, hR, mem_filter]
      constructor
      · rintro ⟨h, hb⟩
        by_cases hbt : b < t
        · exact Or.inl ⟨h, hbt⟩
        · exact Or.inr ⟨⟨h, hbt⟩, hb⟩
      · rintro (⟨h, hbt⟩ | ⟨⟨h, _⟩, hb⟩)
        · exact ⟨h, lt_of_lt_of_le hbt hi⟩
        · exact ⟨h, hb⟩
    have hdisj : ∀ Z, Z ⊆ R → Disjoint F Z := by
      intro Z hZ
      rw [disjoint_left]
      intro b hb hbZ
      exact (mem_filter.1 (hZ hbZ)).2 (mem_filter.1 hb).2
    have hval : ∀ Z ∈ R.powerset, lsc (F ∪ Z) a' i c
        = if c ∈ Z then 1 / (1 + (N : ℚ) + (Z ∩ P).card) else 0 := by
      intro Z hZ
      rw [mem_powerset] at hZ
      have h1 : (F ∪ Z) ∩ Iio i = F ∪ (Z ∩ P) := by
        have hFi : F ∩ Iio i = F := inter_eq_left.2 fun b hb =>
          mem_Iio.2 (lt_of_lt_of_le (mem_filter.1 hb).2 hi)
        rw [union_inter_distrib_right, hFi, hP, ← inter_assoc, inter_eq_left.2 hZ]
      have h2 : (F ∪ (Z ∩ P)).card = F.card + (Z ∩ P).card :=
        card_union_of_disjoint ((hdisj Z hZ).mono_right inter_subset_left)
      have h3 : c ∈ F ∪ Z ↔ c ∈ Z := by
        rw [mem_union]; exact or_iff_right hcF
      simp only [lsc, h1, h2, h3, ha', if_neg (not_lt.2 hi), hN]
      congr 1
      push_cast
      ring
    rw [sum_congr rfl fun Z hZ => by rw [hval Z hZ]]
    by_cases hcT : c ∈ T
    · have hcR : c ∈ R := mem_filter.2 ⟨hcT, not_lt.2 (le_trans hi hic)⟩
      have hcP : c ∉ P := fun h => not_lt.2 hic (mem_Iio.1 (mem_inter.1 h).2)
      rw [mix_key N hcR (hP ▸ inter_subset_left) hcP]
      have h4 : (F ∪ P).card = F.card + P.card :=
        card_union_of_disjoint (hdisj P (hP ▸ inter_subset_left))
      simp only [lsc, if_pos hcT, hTP, h4, hge i hi, hN]
      congr 1
      push_cast [Nat.cast_sub (show 1 ≤ M by omega)]
      ring
    · have : ∀ Z ∈ R.powerset,
          mix N R Z * (if c ∈ Z then 1 / (1 + (N : ℚ) + (Z ∩ P).card) else 0) = 0 := by
        intro Z hZ
        rw [mem_powerset] at hZ
        rw [if_neg (fun h => hcT (mem_filter.1 (hZ h)).1), mul_zero]
      rw [sum_eq_zero this, lsc, if_neg hcT]
  refine ⟨fun U => ∑ Z ∈ R.powerset, mix N R Z * y Z U, ?_, ?_, ?_, ?_⟩
  · exact fun U => sum_nonneg fun Z _ => mul_nonneg (mix_nonneg _ _ _) (hy0 Z U)
  · rw [sum_comm]
    simp only [← mul_sum, hy1, mul_one]
    exact mix_sum _ _
  · intro i
    rw [hstep]
    simp only [hyeq]
    by_cases hi : i < t
    · exact (hearly i i hi).2 hi
    · exact hlate i i (not_lt.1 hi) le_rfl
  · intro i c hic
    rw [hstep]
    refine le_trans (sum_le_sum fun Z _ =>
      mul_le_mul_of_nonneg_left (hyle Z i c hic) (mix_nonneg _ _ _)) ?_
    by_cases hi : i < t
    · exact (hearly i c hi).1
    · exact le_of_eq (hlate i c (not_lt.1 hi) hic)

/-! ### Basic facts on `α_n` -/

lemma alphaSet_bdd (n : ℕ) : BddBelow (alphaSet n) := by
  refine ⟨0, ?_⟩
  rintro t ⟨x, hx, -, -, rfl⟩
  exact_mod_cast sum_nonneg fun T _ => hx T

/-- One voter per candidate is feasible. -/
lemma alphaSet_singletons (n : ℕ) : (n : ℝ) ∈ alphaSet n := by
  set x : Finset (Fin n) → ℚ := fun T => ∑ j, if T = {j} then 1 else 0 with hx
  have hsc : ∀ (k c : Fin n), c ∉ Iio k → score x (Iio k) c = 1 := by
    intro k c hc
    unfold score
    have : ∀ T : Finset (Fin n), (if c ∈ T then x T / (1 + ((T ∩ Iio k).card : ℚ)) else 0)
        = if T = {c} then 1 else 0 := by
      intro T
      by_cases hT : T = {c}
      · subst hT
        rw [if_pos (mem_singleton_self c), if_pos rfl, singleton_inter_of_notMem hc]
        have hxc : x {c} = 1 := by simp [hx, singleton_inj, filter_eq]
        rw [hxc]
        simp
      · rw [if_neg hT]
        split
        · rename_i hcT
          have : x T = 0 := by
            refine sum_eq_zero fun j _ => if_neg fun h => hT ?_
            rw [h, mem_singleton] at hcT
            rw [h, hcT]
          rw [this, zero_div]
        · rfl
    rw [sum_congr rfl fun T _ => this T]
    simp
  have hpre : ∀ k : Fin n, pre id k = Iio k := fun k => image_id
  refine ⟨x, fun T => sum_nonneg fun j _ => by split <;> norm_num,
    ⟨Function.injective_id, fun k c hc => ?_⟩, fun k => ?_, ?_⟩
  · rw [hpre] at hc ⊢
    rw [hsc k c hc, id, hsc k k (by simp)]
  · rw [hpre, hsc k k (by simp)]
  · have : ∑ T, x T = (n : ℚ) := by
      simp only [hx]
      rw [sum_comm]
      simp
    rw [this]; norm_cast

lemma alpha_nonneg (n : ℕ) : 0 ≤ alpha n := by
  refine le_csInf ⟨_, alphaSet_singletons n⟩ ?_
  rintro t ⟨x, hx, -, -, rfl⟩
  exact_mod_cast sum_nonneg fun T _ => hx T

/-! ### Upper bound -/

/-- If `n` candidates `B` are elected (in this order, at the times when `E i` was already
elected) with score at least `s > 0`, then the ballots weigh at least `s * α_n`. -/
lemma weight_bound {n : ℕ} (o : Finset C → ℚ) (ho : ∀ T, 0 ≤ o T)
    (B : Fin n → C) (hB : Function.Injective B) (E : Fin n → Finset C) (hE : Monotone E)
    (hmem : ∀ i j, B j ∈ E i ↔ j < i) (s : ℚ) (hs : 0 < s)
    (hscore : ∀ i, s ≤ score o (E i) (B i))
    (hgreedy : ∀ i c, i ≤ c → score o (E i) (B c) ≤ score o (E i) (B i)) :
    (s : ℝ) * alpha n ≤ ((∑ T, o T : ℚ) : ℝ) := by
  set pull : Finset C → Finset (Fin n) := fun T => univ.filter fun j => B j ∈ T with hpull
  set load : Finset C → Fin n → ℕ := fun T i => (T ∩ (E i \ univ.image B)).card with hload
  have hmono : ∀ T, Monotone (load T) := fun T i j hij =>
    card_le_card (inter_subset_inter_left (sdiff_subset_sdiff (hE hij) le_rfl))
  have hlsc : ∀ T i c, lsc (pull T) (load T) i c
      = if B c ∈ T then 1 / (1 + ((T ∩ E i).card : ℚ)) else 0 := by
    intro T i c
    have h1 : c ∈ pull T ↔ B c ∈ T := by simp [hpull]
    have h2 : (T ∩ E i).card = (pull T ∩ Iio i).card + load T i := by
      have hsplit : T ∩ E i = (pull T ∩ Iio i).image B ∪ (T ∩ (E i \ univ.image B)) := by
        ext b
        simp only [mem_union, mem_image, mem_inter, mem_sdiff, hpull, mem_filter, mem_univ,
          true_and, mem_Iio]
        constructor
        · rintro ⟨hbT, hbE⟩
          by_cases h : ∃ j, B j = b
          · obtain ⟨j, rfl⟩ := h
            exact Or.inl ⟨j, ⟨hbT, (hmem i j).1 hbE⟩, rfl⟩
          · exact Or.inr ⟨hbT, hbE, h⟩
        · rintro (⟨j, ⟨hj, hji⟩, rfl⟩ | ⟨hbT, hbE, -⟩)
          · exact ⟨hj, (hmem i j).2 hji⟩
          · exact ⟨hbT, hbE⟩
      rw [hsplit, card_union_of_disjoint, card_image_of_injective _ hB]
      rw [disjoint_left]
      intro b hb hb'
      obtain ⟨j, -, rfl⟩ := mem_image.1 hb
      exact (mem_sdiff.1 (mem_inter.1 hb').2).2 (mem_image_of_mem _ (mem_univ _))
    simp only [lsc, h1, h2]
    congr 1
    push_cast
    ring
  choose y hy0 hy1 hyeq hyle using fun T => unload (pull T) (load T) (hmono T)
  set x : Finset (Fin n) → ℚ := fun U => (∑ T, o T * y T U) / s with hx
  have hxsc : ∀ i c, score x (Iio i) c = (∑ T, o T * ∑ U, y T U * lsc U 0 i c) / s := by
    intro i c
    have : ∀ U : Finset (Fin n), (if c ∈ U then x U / (1 + ((U ∩ Iio i).card : ℚ)) else 0)
        = (∑ T, o T * (y T U * lsc U 0 i c)) / s := by
      intro U
      simp only [← mul_assoc, ← sum_mul]
      unfold lsc
      split
      · simp only [hx, Pi.zero_apply, Nat.cast_zero, add_zero]
        ring
      · simp
    unfold score
    rw [sum_congr rfl fun U _ => this U, ← sum_div, sum_comm]
    simp only [mul_sum]
  have ho_sc : ∀ i c, score o (E i) (B c) = ∑ T, o T * lsc (pull T) (load T) i c := by
    intro i c
    unfold score
    refine sum_congr rfl fun T _ => ?_
    rw [hlsc]
    split <;> ring
  have heq : ∀ i, score x (Iio i) i = score o (E i) (B i) / s := by
    intro i
    rw [hxsc, ho_sc]
    simp only [hyeq]
  have hle : ∀ i c, i ≤ c → score x (Iio i) c ≤ score o (E i) (B c) / s := by
    intro i c hic
    rw [hxsc, ho_sc]
    exact div_le_div_of_nonneg_right
      (sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hyle T i c hic) (ho T)) hs.le
  have hpre : ∀ k : Fin n, pre id k = Iio k := fun k => image_id
  have htot : ∑ U, x U = (∑ T, o T) / s := by
    simp only [hx, ← sum_div]
    rw [sum_comm]
    simp only [← mul_sum, hy1, mul_one]
  have hfeas : (((∑ T, o T) / s : ℚ) : ℝ) ∈ alphaSet n := by
    refine ⟨x, fun U => div_nonneg (sum_nonneg fun T _ => mul_nonneg (ho T) (hy0 T U)) hs.le,
      ⟨Function.injective_id, fun i c hc => ?_⟩, fun i => ?_, by rw [htot]⟩
    · rw [hpre] at hc ⊢
      have hic : i ≤ c := not_lt.1 fun h => hc (mem_Iio.2 h)
      rw [id, heq]
      exact le_trans (hle i c hic) (div_le_div_of_nonneg_right (hgreedy i c hic) hs.le)
    · rw [hpre, heq, le_div_iff₀ hs, one_mul]
      exact hscore i
  have h := csInf_le (alphaSet_bdd n) hfeas
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  change alpha n ≤ _ at h
  rw [Rat.cast_div, le_div_iff₀ hs'] at h
  rwa [mul_comm]

lemma score_add (w o : Finset C → ℚ) (E : Finset C) (c : C) :
    score (fun T => w T + o T) E c = score w E c + score o E c := by
  unfold score
  rw [← sum_add_distrib]
  refine sum_congr rfl fun T _ => ?_
  split <;> ring

theorem upper {ℓ S : ℕ} (hℓ : 1 ≤ ℓ) (hℓS : ℓ ≤ S) {r : ℝ} (hr : r ∈ pjrSet ℓ S) :
    r ≤ ℓ / (ℓ + alpha (S + 1 - ℓ)) := by
  obtain ⟨C, _, _, w, o, A, L, hw, ho, hpos, hA, hsup, hrun, hbad, rfl⟩ := hr
  set n := S + 1 - ℓ with hn
  set Astar := (univ.filter fun T => w T ≠ 0).biUnion id with hAs
  set W := ∑ T, w T with hW
  set O := ∑ T, o T with hO
  have hW0 : 0 ≤ W := sum_nonneg fun T _ => hw T
  have hO0 : 0 ≤ O := sum_nonneg fun T _ => ho T
  have hα := alpha_nonneg n
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  unfold ratio
  rw [← hW, ← hO]
  rcases hW0.eq_or_lt with h0 | hWpos
  · rw [← h0, Rat.cast_zero, zero_div]
    positivity
  have hsubA : ∀ T, w T ≠ 0 → T ⊆ Astar := fun T hT b hb =>
    mem_biUnion.2 ⟨T, mem_filter.2 ⟨mem_univ _, hT⟩, hb⟩
  have hAAs : A ⊆ Astar := by
    obtain ⟨T, -, hT⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_gt hWpos)
    exact (hsup T hT).trans (hsubA T hT)
  obtain ⟨a, haA, haL⟩ : ∃ a ∈ A, a ∉ univ.image L := by
    by_contra h
    push Not at h
    have : A ⊆ univ.image L ∩ Astar := fun b hb => mem_inter.2 ⟨h b hb, hAAs hb⟩
    exact absurd (le_trans hA (card_le_card this)) (not_le.2 hbad)
  -- the positions of the elected candidates outside `A*`
  set P := univ.filter fun k => L k ∉ Astar with hP
  have hPcard : n ≤ P.card := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin S)))
      (fun k => L k ∈ Astar)
    have h2 : (univ.filter fun k => L k ∈ Astar).card ≤ (univ.image L ∩ Astar).card := by
      rw [← card_image_of_injective _ hrun.1]
      refine card_le_card fun b hb => ?_
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hb
      exact mem_inter.2 ⟨mem_image_of_mem _ (mem_univ _), (mem_filter.1 hk).2⟩
    rw [card_univ, Fintype.card_fin] at h1
    rw [hP, hn]
    omega
  set p : Fin n → Fin S := fun i => P.orderEmbOfFin rfl (Fin.castLE hPcard i) with hp
  have hpmono : StrictMono p := fun i j hij =>
    (P.orderEmbOfFin rfl).strictMono (by exact hij)
  have hpP : ∀ i, L (p i) ∉ Astar := fun i =>
    (mem_filter.1 (orderEmbOfFin_mem P rfl (Fin.castLE hPcard i))).2
  set B : Fin n → C := fun i => L (p i) with hB
  have hBinj : Function.Injective B := hrun.1.comp hpmono.injective
  set E : Fin n → Finset C := fun i => pre L (p i) with hE
  have hEmono : Monotone E := fun i j hij =>
    image_subset_image (Iio_subset_Iio (hpmono.monotone hij))
  have hmem : ∀ i j, B j ∈ E i ↔ j < i := by
    intro i j
    simp only [hB, hE, pre, mem_image, mem_Iio]
    constructor
    · rintro ⟨k, hk, hkj⟩
      rw [hrun.1 hkj] at hk
      exact hpmono.lt_iff_lt.1 hk
    · exact fun h => ⟨p j, hpmono h, rfl⟩
  have hwB : ∀ (i : Fin n) (E' : Finset C), score w E' (B i) = 0 := by
    intro i E'
    refine sum_eq_zero fun T _ => ?_
    split
    · rename_i h
      have : w T = 0 := by
        by_contra hT
        exact hpP i (hsubA T hT h)
      rw [this, zero_div]
    · rfl
  have htot : ∀ (i : Fin n) (E' : Finset C),
      score (fun T => w T + o T) E' (B i) = score o E' (B i) := by
    intro i E'
    rw [score_add, hwB, zero_add]
  have hfresh : ∀ (i c : Fin n), i ≤ c → B c ∉ pre L (p i) := by
    intro i c hic h
    exact absurd ((hmem i c).1 h) (not_lt.2 hic)
  have hgreedy : ∀ i c, i ≤ c → score o (E i) (B c) ≤ score o (E i) (B i) := by
    intro i c hic
    have := hrun.2 (p i) (B c) (hfresh i c hic)
    rwa [htot, show L (p i) = B i from rfl, htot] at this
  have hsc : ∀ i, W / ℓ ≤ score o (E i) (B i) := by
    intro i
    have ha' : a ∉ pre L (p i) := fun h => by
      obtain ⟨k, -, hk⟩ := mem_image.1 h
      exact haL (mem_image.2 ⟨k, mem_univ _, hk⟩)
    have h1 := hrun.2 (p i) a ha'
    rw [show L (p i) = B i from rfl, htot, score_add] at h1
    have h2 : W / ℓ ≤ score w (E i) a := by
      rw [hW, sum_div]
      refine sum_le_sum fun T _ => ?_
      by_cases hT : w T = 0
      · simp [hT]
      rw [if_pos (hsup T hT haA)]
      have h3 : (T ∩ E i).card < ℓ := by
        refine lt_of_le_of_lt (card_le_card fun b hb => ?_) hbad
        obtain ⟨hbT, hbE⟩ := mem_inter.1 hb
        obtain ⟨k, -, hk⟩ := mem_image.1 hbE
        exact mem_inter.2 ⟨mem_image.2 ⟨k, mem_univ _, hk⟩, hsubA T hT hbT⟩
      have h4 : (1 : ℚ) + (T ∩ E i).card ≤ ℓ := by exact_mod_cast (by omega : 1 + _ ≤ ℓ)
      exact div_le_div_of_nonneg_left (hw T) (by positivity) h4
    have h5 : 0 ≤ score o (E i) a := by
      refine sum_nonneg fun T _ => ?_
      split
      · exact div_nonneg (ho T) (by positivity)
      · exact le_rfl
    change score w (E i) a + score o (E i) a ≤ _ at h1
    linarith
  have hsW : (0 : ℚ) < W / ℓ := div_pos hWpos (by exact_mod_cast hℓ)
  have key := weight_bound o ho B hBinj E hEmono hmem (W / ℓ) hsW hsc hgreedy
  rw [← hO] at key
  have hWr : (0 : ℝ) < W := by exact_mod_cast hWpos
  have hOr : (0 : ℝ) ≤ O := by exact_mod_cast hO0
  push_cast at key ⊢
  rw [div_mul_eq_mul_div, div_le_iff₀ hℓ'] at key
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-! ### Lower bound (the example of Theorem 7.18) -/

theorem lower {ℓ S : ℕ} (hℓ : 1 ≤ ℓ) (hℓS : ℓ ≤ S) {t : ℝ} (ht : t ∈ alphaSet (S + 1 - ℓ)) :
    (ℓ : ℝ) / (ℓ + t) ∈ sameSet ℓ S := by
  set n := S + 1 - ℓ with hn
  obtain ⟨x, hx0, hxrun, hx1, rfl⟩ := ht
  let D := Fin ℓ ⊕ Fin n
  set A : Finset D := univ.image Sum.inl with hA
  set w : Finset D → ℚ := fun T => if T = A then (ℓ : ℚ) else 0 with hw
  set o : Finset D → ℚ := fun T => ∑ U, if T = U.image Sum.inr then x U else 0 with ho
  have hAcard : A.card = ℓ := by
    rw [hA, card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin]
  have hWtot : ∑ T, w T = (ℓ : ℚ) := by simp [hw]
  have hOtot : ∑ T, o T = ∑ U, x U := by
    simp only [ho]
    rw [sum_comm]
    simp
  have hsw : ∀ (E : Finset D) (c : D),
      score w E c = if c ∈ A then (ℓ : ℚ) / (1 + (A ∩ E).card) else 0 := by
    intro E c
    unfold score
    rw [sum_eq_single A]
    · simp [hw]
    · intro T _ hT
      simp [hw, hT]
    · simp
  have hso : ∀ (E : Finset D) (c : D), score o E c
      = ∑ U, if c ∈ U.image Sum.inr then x U / (1 + ((U.image Sum.inr ∩ E).card : ℚ)) else 0 := by
    intro E c
    unfold score
    have : ∀ T : Finset D, (if c ∈ T then o T / (1 + ((T ∩ E).card : ℚ)) else 0)
        = ∑ U, if T = U.image Sum.inr then
          (if c ∈ U.image Sum.inr then x U / (1 + ((U.image Sum.inr ∩ E).card : ℚ)) else 0)
          else 0 := by
      intro T
      simp only [ho]
      split
      · rename_i hc
        rw [sum_div]
        refine sum_congr rfl fun U _ => ?_
        by_cases h : T = U.image Sum.inr
        · rw [if_pos h, if_pos h, if_pos (h ▸ hc), h]
        · rw [if_neg h, if_neg h, zero_div]
      · rename_i hc
        refine (sum_eq_zero fun U _ => ?_).symm
        by_cases h : T = U.image Sum.inr
        · rw [if_pos h, if_neg (h ▸ hc)]
        · rw [if_neg h]
    rw [sum_congr rfl fun T _ => this T, sum_comm]
    exact sum_congr rfl fun U _ => by simp
  have hsoA : ∀ (E : Finset D) (a : Fin ℓ), score o E (Sum.inl a) = 0 := by
    intro E a
    rw [hso]
    exact sum_eq_zero fun U _ => if_neg (by simp)
  -- the state after electing `i` candidates of `A` and the first `j` of the others
  set st : ℕ → ℕ → Finset D := fun i j =>
    (univ.filter fun a : Fin ℓ => a.val < i).image Sum.inl ∪
      (univ.filter fun b : Fin n => b.val < j).image Sum.inr with hst
  have hmL : ∀ i j (a : Fin ℓ), Sum.inl a ∈ st i j ↔ a.val < i := by
    intro i j a; simp [hst]
  have hmR : ∀ i j (b : Fin n), Sum.inr b ∈ st i j ↔ b.val < j := by
    intro i j b; simp [hst]
  have hstA : ∀ i j, i ≤ ℓ → (A ∩ st i j).card = i := by
    intro i j hi
    have h1 : A ∩ st i j = (univ.filter fun a : Fin ℓ => a.val < i).image Sum.inl := by
      ext b
      rcases b with b | b <;> simp [hA, hst]
    rw [h1, card_image_of_injective _ Sum.inl_injective, Fin.card_filter_val_lt]
    omega
  have hsoB : ∀ i (j : ℕ) (hj : j < n) (b : Fin n),
      score o (st i j) (Sum.inr b) = score x (Iio ⟨j, hj⟩) b := by
    intro i j hj b
    rw [hso]
    unfold score
    refine sum_congr rfl fun U _ => ?_
    have h1 : U.image Sum.inr ∩ st i j = (U ∩ Iio (⟨j, hj⟩ : Fin n)).image (Sum.inr (α := Fin ℓ)) := by
      ext c
      rcases c with c | c
      · simp [hmL]
      · simp [hmR, Fin.lt_def]
    rw [h1, card_image_of_injective _ Sum.inr_injective]
    have h2 : (∃ a ∈ U, (Sum.inr a : D) = Sum.inr b) ↔ b ∈ U :=
      ⟨fun ⟨a, ha, h⟩ => Sum.inr_injective h ▸ ha, fun h => ⟨b, h, rfl⟩⟩
    simp only [mem_image, h2]
  have hpreid : ∀ k : Fin n, pre id k = Iio k := fun k => image_id
  have hinv : ∀ k ≤ S, ∃ L : Fin k → D, IsRun (fun T => w T + o T) L ∧
      ∃ i j, i + j = k ∧ i ≤ ℓ - 1 ∧ j ≤ n ∧ univ.image L = st i j := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun i => i.elim0, ⟨fun a => a.elim0, fun a => a.elim0⟩, 0, 0, rfl, by omega,
        by omega, ?_⟩
      simp [hst]
    | succ k ih =>
      intro hk
      obtain ⟨L, hL, i, j, hij, hi, hj, himg⟩ := ih (by omega)
      -- the next candidate
      obtain ⟨d, i', j', hsum, hi', hj', hd, hins, hbest⟩ : ∃ (d : D) (i' j' : ℕ),
          i' + j' = k + 1 ∧ i' ≤ ℓ - 1 ∧ j' ≤ n ∧ d ∉ st i j ∧ insert d (st i j) = st i' j' ∧
          ∀ c ∉ st i j, score (fun T => w T + o T) (st i j) c
            ≤ score (fun T => w T + o T) (st i j) d := by
        have hiℓ : i < ℓ := by omega
        have hA_sc : ∀ a : Fin ℓ, score (fun T => w T + o T) (st i j) (Sum.inl a)
            = (ℓ : ℚ) / (1 + i) := by
          intro a
          rw [score_add, hsw, hsoA, add_zero, if_pos (by simp [hA]), hstA i j hiℓ.le]
        have hB_sc : ∀ b : Fin n, score (fun T => w T + o T) (st i j) (Sum.inr b)
            = score o (st i j) (Sum.inr b) := by
          intro b
          rw [score_add, hsw, if_neg (by simp [hA]), zero_add]
        have hinsA : insert (Sum.inl ⟨i, hiℓ⟩) (st i j) = st (i + 1) j := by
          ext c
          rcases c with c | c
          · rw [mem_insert, hmL, hmL, Sum.inl.injEq, Fin.ext_iff]
            dsimp only
            omega
          · rw [mem_insert, hmR, hmR]
            simp
        have hnotA : Sum.inl ⟨i, hiℓ⟩ ∉ st i j := by rw [hmL]; exact lt_irrefl i
        have hfreeA : ∀ a : Fin ℓ, (ℓ : ℚ) / (1 + i)
            ≤ score (fun T => w T + o T) (st i j) (Sum.inl ⟨i, hiℓ⟩) := fun a => (hA_sc _).ge
        by_cases hjn : j < n
        · set jf : Fin n := ⟨j, hjn⟩ with hjf
          have hbj : score (fun T => w T + o T) (st i j) (Sum.inr jf) = score x (Iio jf) jf := by
            rw [hB_sc, hsoB i j hjn]
          have h1 : 1 ≤ score x (Iio jf) jf := by
            have := hx1 jf
            rwa [hpreid] at this
          have hothers : ∀ b : Fin n, Sum.inr b ∉ st i j →
              score (fun T => w T + o T) (st i j) (Sum.inr b) ≤ score x (Iio jf) jf := by
            intro b hb
            rw [hB_sc, hsoB i j hjn]
            have hb' : b ∉ pre id jf := by
              rw [hpreid]
              intro h
              apply hb
              have : b.val < j := by simpa [hjf, Fin.lt_def] using h
              simp [hst, this]
            have := hxrun.2 jf b hb'
            rwa [hpreid] at this
          by_cases hcmp : (ℓ : ℚ) / (1 + i) ≤ score x (Iio jf) jf
          · have hinsB : insert (Sum.inr jf) (st i j) = st i (j + 1) := by
              ext c
              rcases c with c | c
              · rw [mem_insert, hmL, hmL]
                simp
              · rw [mem_insert, hmR, hmR, Sum.inr.injEq, Fin.ext_iff]
                simp only [hjf]
                omega
            refine ⟨Sum.inr jf, i, j + 1, by omega, hi, by omega, by rw [hmR]; exact lt_irrefl j, hinsB, ?_⟩
            intro c hc
            rw [hbj]
            rcases c with a | b
            · rw [hA_sc]; exact hcmp
            · exact hothers b hc
          · rw [not_le] at hcmp
            have hi1 : i + 1 < ℓ := by
              have h2 : (1 : ℚ) < ℓ / (1 + i) := lt_of_le_of_lt h1 hcmp
              rw [one_lt_div (by positivity)] at h2
              have : 1 + i < ℓ := by exact_mod_cast h2
              omega
            refine ⟨Sum.inl ⟨i, hiℓ⟩, i + 1, j, by omega, by omega, hj, hnotA, hinsA, ?_⟩
            intro c hc
            rw [hA_sc]
            rcases c with a | b
            · rw [hA_sc]
            · exact le_trans (hothers b hc) hcmp.le
        · have hjn' : j = n := by omega
          refine ⟨Sum.inl ⟨i, hiℓ⟩, i + 1, j, by omega, by omega, hj, hnotA, hinsA, ?_⟩
          intro c hc
          rcases c with a | b
          · rw [hA_sc, hA_sc]
          · exact absurd (by simp [hst, hjn', b.isLt]) hc
      -- append it
      have hpre_lt : ∀ m : Fin k, pre (Fin.snoc L d : Fin (k + 1) → D) m.castSucc = pre L m := by
        intro m
        unfold pre
        rw [← Fin.map_castSuccEmb_Iio, map_eq_image, image_image]
        refine image_congr fun a _ => ?_
        simp
      have hpre_last : pre (Fin.snoc L d : Fin (k + 1) → D) (Fin.last k) = st i j := by
        unfold pre
        rw [Fin.Iio_last_eq_map, map_eq_image, image_image, ← himg]
        refine image_congr fun a _ => ?_
        simp
      have hdL : d ∉ Set.range L := by
        rintro ⟨a, ha⟩
        exact hd (himg ▸ mem_image.2 ⟨a, mem_univ _, ha⟩)
      refine ⟨Fin.snoc L d, ⟨Fin.snoc_injective_of_injective hL.1 hdL, ?_⟩,
        i', j', hsum, hi', hj', ?_⟩
      · intro m
        induction m using Fin.lastCases with
        | last =>
          rw [hpre_last, Fin.snoc_last]
          exact hbest
        | cast m =>
          rw [hpre_lt, Fin.snoc_castSucc]
          exact hL.2 m
      · rw [← hins, ← himg]
        ext c
        simp only [mem_image, mem_univ, true_and, mem_insert, Fin.exists_fin_succ',
          Fin.snoc_castSucc, Fin.snoc_last]
        rw [or_comm, eq_comm]
  obtain ⟨L, hL, i, j, -, hi, -, himg⟩ := hinv S le_rfl
  have hX : 0 ≤ ∑ U, x U := sum_nonneg fun U _ => hx0 U
  refine ⟨D, inferInstance, inferInstance, w, o, A, L, ?_, ?_, ?_, hAcard.ge, ?_, hL, ?_, ?_⟩
  · intro T; simp only [hw]; split <;> positivity
  · intro T
    exact sum_nonneg fun U _ => by
      split
      · exact hx0 U
      · exact le_rfl
  · rw [hWtot, hOtot]
    have : (0 : ℚ) < ℓ := by exact_mod_cast hℓ
    linarith
  · intro T hT
    by_contra h
    exact hT (if_neg h)
  · rw [himg, inter_comm, hstA i j (by omega)]
    omega
  · unfold ratio
    rw [hWtot, hOtot]
    push_cast
    rfl

/-! ### The conjecture -/

/-- **Janson, Conjecture 7.19.** -/
theorem conjecture_7_19 (ℓ S : ℕ) (hℓ : 1 ≤ ℓ) (hℓS : ℓ ≤ S) :
    piPJR ℓ S = ℓ / (ℓ + alpha (S + 1 - ℓ)) ∧
    piSame ℓ S = ℓ / (ℓ + alpha (S + 1 - ℓ)) := by
  set n := S + 1 - ℓ with hn
  set v : ℝ := ℓ / (ℓ + alpha n) with hv
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hsub : sameSet ℓ S ⊆ pjrSet ℓ S := by
    rintro r ⟨C, i1, i2, w, o, A, L, hw, ho, hpos, hA, hsup, hrun, hbad, hr⟩
    refine ⟨C, i1, i2, w, o, A, L, hw, ho, hpos, hA, fun T hT => (hsup T hT).ge, hrun, ?_, hr⟩
    refine lt_of_le_of_lt (card_le_card (inter_subset_inter_left fun b hb => ?_)) hbad
    obtain ⟨T, hT, hbT⟩ := mem_biUnion.1 hb
    rw [id, hsup T (mem_filter.1 hT).2] at hbT
    exact hbT
  have hup : ∀ r ∈ pjrSet ℓ S, r ≤ v := fun r hr => upper hℓ hℓS hr
  have hne : (sameSet ℓ S).Nonempty := ⟨_, lower hℓ hℓS (alphaSet_singletons n)⟩
  have hbdd : BddAbove (pjrSet ℓ S) := ⟨v, hup⟩
  have hbdds : BddAbove (sameSet ℓ S) := hbdd.mono hsub
  have h1 : piSame ℓ S ≤ piPJR ℓ S := csSup_le_csSup hbdd hne hsub
  have h2 : piPJR ℓ S ≤ v := csSup_le (hne.mono hsub) hup
  have h3 : v ≤ piSame ℓ S := by
    by_contra h
    rw [not_le] at h
    have hmemn := le_csSup hbdds (lower hℓ hℓS (alphaSet_singletons n))
    change _ ≤ piSame ℓ S at hmemn
    set s := piSame ℓ S with hs
    have hs0 : 0 < s := lt_of_lt_of_le (div_pos hℓ' (by positivity)) hmemn
    have hα := alpha_nonneg n
    have h4 : alpha n < ℓ / s - ℓ := by
      rw [hv, lt_div_iff₀ (by positivity)] at h
      rw [lt_sub_iff_add_lt, lt_div_iff₀ hs0]
      linarith
    obtain ⟨t, ht, htlt⟩ := exists_lt_of_csInf_lt ⟨_, alphaSet_singletons n⟩ h4
    have ht0 : 0 ≤ t := le_trans hα (csInf_le (alphaSet_bdd n) ht)
    have h5 : (ℓ : ℝ) / (ℓ + t) ≤ s := le_csSup hbdds (lower hℓ hℓS ht)
    rw [div_le_iff₀ (by positivity)] at h5
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hs0] at htlt
    linarith
  exact ⟨le_antisymm h2 (h3.trans h1), le_antisymm (h1.trans h2) h3⟩

/-! ### Non-vacuity -/

/-- `α_2 = 2` (Example 7.10). -/
theorem alpha_two : alpha 2 = 2 := by
  refine le_antisymm (by exact_mod_cast csInf_le (alphaSet_bdd 2) (alphaSet_singletons 2)) ?_
  refine le_csInf ⟨_, alphaSet_singletons 2⟩ ?_
  rintro t ⟨x, hx, hrun, h1, rfl⟩
  have e : (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have h01 : ({0, 1} : Finset (Fin 2)) ∩ {0} = {0} := by decide
  have h10 : ({1} : Finset (Fin 2)) ∩ {0} = ∅ := by decide
  have h00 : ({0} : Finset (Fin 2)) ∩ {0} = {0} := by decide
  have p1 : pre (id : Fin 2 → Fin 2) 1 = {0} := by decide
  have a := h1 1
  have b : score x (pre id 0) 1 ≤ score x (pre id 0) 0 := hrun.2 0 1 (by decide)
  have c := h1 0
  have p0 : pre (id : Fin 2 → Fin 2) 0 = ∅ := by decide
  rw [p0] at b c
  rw [p1] at a
  unfold score at a b c
  rw [e] at a b c
  have n1 : (∅ : Finset (Fin 2)) ≠ {0} := by decide
  have n2 : (∅ : Finset (Fin 2)) ≠ {1} := by decide
  have n3 : (∅ : Finset (Fin 2)) ≠ {0, 1} := by decide
  have n4 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  have n5 : ({0} : Finset (Fin 2)) ≠ {0, 1} := by decide
  have n6 : ({1} : Finset (Fin 2)) ≠ {0, 1} := by decide
  simp [sum_insert, n1, n2, n3, n4, n5, n6, h01, h10, h00] at a b c
  have : (2 : ℚ) ≤ ∑ T, x T := by
    rw [e]
    simp [sum_insert, n1, n2, n3, n4, n5, n6]
    have := hx ∅
    linarith
  exact_mod_cast this

/-- With `S = 3` seats, a group needs more than half of the votes to be sure of 2 seats. -/
example : piPJR 2 3 = 1 / 2 ∧ piSame 2 3 = 1 / 2 := by
  have h := conjecture_7_19 2 3 (by norm_num) (by norm_num)
  rw [show 3 + 1 - 2 = 2 from rfl, alpha_two] at h
  norm_num at h ⊢
  exact h

end Janson719


/-! ### Gate addition: the LP (7.32) over the reals has the same value -/
namespace Janson719
open Finset

noncomputable def rscore {n : ℕ} (v : Finset (Fin n) → ℝ) (E : Finset (Fin n)) (c : Fin n) : ℝ :=
  ∑ T, if c ∈ T then v T / (1 + ((T ∩ E).card : ℝ)) else 0

/-- The feasible totals of (7.32) with real vote numbers. -/
def alphaSetR (n : ℕ) : Set ℝ :=
  {t | ∃ x : Finset (Fin n) → ℝ, (∀ T, 0 ≤ x T) ∧
    (∀ k : Fin n, ∀ c ∉ pre (id : Fin n → Fin n) k,
      rscore x (pre id k) c ≤ rscore x (pre id k) k) ∧
    (∀ k, 1 ≤ rscore x (pre id k) k) ∧ t = ∑ T, x T}

lemma rscore_cast {n : ℕ} (x : Finset (Fin n) → ℚ) (E : Finset (Fin n)) (c : Fin n) :
    rscore (fun T => (x T : ℝ)) E c = ((score x E c : ℚ) : ℝ) := by
  unfold rscore score
  rw [Rat.cast_sum]
  refine sum_congr rfl fun T _ => ?_
  split <;> push_cast <;> rfl

lemma sub_R (n : ℕ) : alphaSet n ⊆ alphaSetR n := by
  rintro t ⟨x, hx, hrun, h1, rfl⟩
  refine ⟨fun T => (x T : ℝ), fun T => by dsimp only; exact_mod_cast hx T, fun k c hc => ?_,
    fun k => ?_, by push_cast; rfl⟩
  · rw [rscore_cast, rscore_cast]
    exact_mod_cast hrun.2 k c hc
  · rw [rscore_cast]; exact_mod_cast h1 k

lemma approx (n : ℕ) {t ε : ℝ} (ht : t ∈ alphaSetR n) (hε : 0 < ε) :
    ∃ s ∈ alphaSet n, s ≤ t + ε * (n * n + 1) := by
  obtain ⟨x, hx, hrun, h1, rfl⟩ := ht
  set w : Finset (Fin n) → ℝ :=
    fun T => ∑ k : Fin n, if T = {k} then ((n : ℝ) - k.val) else 0 with hw
  have hkn : ∀ k : Fin n, (0 : ℝ) ≤ (n : ℝ) - k.val := fun k => by
    have : (k.val : ℝ) ≤ n := by exact_mod_cast k.isLt.le
    linarith
  have hw0 : ∀ T, 0 ≤ w T := fun T => sum_nonneg fun k _ => by
    split
    · exact hkn k
    · exact le_rfl
  set N : ℝ := (Fintype.card (Finset (Fin n)) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set δ := ε / (N + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hNδ : N * δ ≤ ε := by
    have e : (N + 1) * δ = ε := by rw [hδ]; field_simp
    nlinarith
  have ch : ∀ T, ∃ q : ℚ, x T + ε * w T < q ∧ (q : ℝ) < x T + ε * w T + δ :=
    fun T => exists_rat_btwn (by linarith)
  choose q hq1 hq2 using ch
  set y : Finset (Fin n) → ℝ := fun T => x T + ε * w T with hy
  have hq0 : ∀ T, 0 ≤ q T := fun T => by
    have : (0 : ℝ) ≤ q T := le_of_lt (lt_of_le_of_lt
      (add_nonneg (hx T) (mul_nonneg hε.le (hw0 T))) (hq1 T))
    exact_mod_cast this
  -- the score of the added singletons
  have sw : ∀ (k c : Fin n), c ∉ pre (id : Fin n → Fin n) k →
      rscore w (pre id k) c = (n : ℝ) - c.val := by
    intro k c hc
    have e : ∀ T : Finset (Fin n),
        (if c ∈ T then w T / (1 + ((T ∩ pre (id : Fin n → Fin n) k).card : ℝ)) else 0)
          = if T = {c} then (n : ℝ) - c.val else 0 := by
      intro T
      by_cases hT : T = {c}
      · subst hT
        have : ({c} : Finset (Fin n)) ∩ pre id k = ∅ := by
          rw [singleton_inter_of_notMem hc]
        rw [if_pos rfl, if_pos (mem_singleton_self c), this, hw]
        simp [singleton_inj]
      · rw [if_neg hT]
        split
        · rename_i hcT
          have : w T = 0 := sum_eq_zero fun j _ => by
            rw [if_neg]
            intro e
            rw [e, mem_singleton] at hcT
            exact hT (by rw [e, hcT])
          rw [this, zero_div]
        · rfl
    unfold rscore
    rw [sum_congr rfl fun T _ => e T, sum_ite_eq' univ ({c} : Finset (Fin n))]
    simp
  have sy : ∀ (E : Finset (Fin n)) c, rscore y E c = rscore x E c + ε * rscore w E c := by
    intro E c
    unfold rscore
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun T _ => ?_
    simp only [hy]
    split
    · ring
    · ring
  have lo : ∀ (E : Finset (Fin n)) c, rscore y E c ≤ ((score q E c : ℚ) : ℝ) := by
    intro E c
    rw [← rscore_cast]
    refine sum_le_sum fun T _ => ?_
    split
    · exact div_le_div_of_nonneg_right (hq1 T).le (by positivity)
    · exact le_rfl
  have hi : ∀ (E : Finset (Fin n)) c, ((score q E c : ℚ) : ℝ) ≤ rscore y E c + ε := by
    intro E c
    rw [← rscore_cast]
    refine le_trans ?_ (add_le_add le_rfl hNδ)
    have : N * δ = ∑ _T : Finset (Fin n), δ := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    rw [this]
    unfold rscore
    rw [← sum_add_distrib]
    refine sum_le_sum fun T _ => ?_
    split
    · have d1 : (1 : ℝ) ≤ 1 + ((T ∩ E).card : ℝ) := by
        have : (0 : ℝ) ≤ ((T ∩ E).card : ℝ) := Nat.cast_nonneg _
        linarith
      have d0 : (0 : ℝ) < 1 + ((T ∩ E).card : ℝ) := by linarith
      rw [div_le_iff₀ d0, add_mul, div_mul_cancel₀ _ d0.ne']
      have := le_mul_of_one_le_right hδ0.le d1
      have := (hq2 T).le
      simp only [hy]
      linarith
    · linarith [hδ0]
  have notin : ∀ k : Fin n, k ∉ pre (id : Fin n → Fin n) k := by
    intro k; simp [pre]
  refine ⟨((∑ T, q T : ℚ) : ℝ), ⟨q, hq0, ⟨Function.injective_id, fun k c hc => ?_⟩, fun k => ?_,
    rfl⟩, ?_⟩
  · by_cases hck : c = k
    · simp [hck]
    have hkc : k.val < c.val := by
      have h' : ¬ c < k := fun h => hc (by simpa [pre] using h)
      exact Fin.lt_def.1 (lt_of_le_of_ne (not_lt.1 h') (Ne.symm hck))
    have gap : (c.val : ℝ) ≥ k.val + 1 := by exact_mod_cast hkc
    have a := hi (pre id k) c
    have b := lo (pre id k) k
    rw [sy, sw k c hc] at a
    rw [sy, sw k k (notin k)] at b
    have r := hrun k c hc
    have : ((score q (pre id k) c : ℚ) : ℝ) ≤ ((score q (pre id k) k : ℚ) : ℝ) := by
      nlinarith
    exact_mod_cast this
  · have b := lo (pre id k) k
    rw [sy, sw k k (notin k)] at b
    have := h1 k
    have : (1 : ℝ) ≤ ((score q (pre id k) k : ℚ) : ℝ) := by
      nlinarith [mul_nonneg hε.le (hkn k)]
    exact_mod_cast this
  · have tot : ∑ T, w T ≤ (n : ℝ) * n := by
      simp only [hw]
      rw [sum_comm]
      have : ∀ k : Fin n, ∑ T : Finset (Fin n), (if T = {k} then ((n : ℝ) - k.val) else 0)
          ≤ n := by
        intro k
        rw [sum_ite_eq' univ ({k} : Finset (Fin n))]
        simp
      refine (sum_le_sum fun k _ => this k).trans (le_of_eq ?_)
      simp
    push_cast
    calc ∑ T, ((q T : ℚ) : ℝ) ≤ ∑ T, (x T + ε * w T + δ) := sum_le_sum fun T _ => (hq2 T).le
      _ = ∑ T, x T + ε * ∑ T, w T + N * δ := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
      _ ≤ ∑ T, x T + ε * (n * n + 1) := by nlinarith [mul_le_mul_of_nonneg_left tot hε.le]

theorem alpha_eq_real (n : ℕ) : sInf (alphaSetR n) = alpha n := by
  have neR : (alphaSetR n).Nonempty := ⟨_, sub_R n (alphaSet_singletons n)⟩
  have bddR : BddBelow (alphaSetR n) := ⟨0, by
    rintro t ⟨x, hx, -, -, rfl⟩; exact sum_nonneg fun T _ => hx T⟩
  refine le_antisymm (csInf_le_csInf bddR ⟨_, alphaSet_singletons n⟩ (sub_R n)) ?_
  refine le_csInf neR fun t ht => le_of_forall_pos_le_add fun η hη => ?_
  have hm : (0 : ℝ) < n * n + 1 := by positivity
  obtain ⟨s, hs, le⟩ := approx n ht (div_pos hη hm)
  rw [div_mul_cancel₀ _ hm.ne'] at le
  exact (csInf_le (alphaSet_bdd n) hs).trans le

/-- Conjecture 7.19 with `α_n` the value of the real linear programme (7.32). -/
theorem conjecture_7_19_real (ℓ S : ℕ) (hℓ : 1 ≤ ℓ) (hℓS : ℓ ≤ S) :
    piPJR ℓ S = ℓ / (ℓ + sInf (alphaSetR (S + 1 - ℓ))) ∧
    piSame ℓ S = ℓ / (ℓ + sInf (alphaSetR (S + 1 - ℓ))) := by
  rw [alpha_eq_real]; exact conjecture_7_19 ℓ S hℓ hℓS

end Janson719

open Finset
namespace Janson716

open Finset

variable {C : Type} [Fintype C] [DecidableEq C]

/-- Thiele score of candidate `c` when the set `E` is already elected; `v T` is the
(weighted) number of ballots approving exactly the set `T`. -/
def score (v : Finset C → ℚ) (E : Finset C) (c : C) : ℚ :=
  ∑ T, if c ∈ T then v T / (1 + ((T ∩ E).card : ℚ)) else 0

/-- The candidates elected before step `k`. -/
def pre {S : ℕ} (L : Fin S → C) (k : Fin S) : Finset C := (Iio k).image L

/-- `L` is a possible outcome (in order) of Thiele's addition method, any tie-breaking. -/
def IsRun {S : ℕ} (v : Finset C → ℚ) (L : Fin S → C) : Prop :=
  Function.Injective L ∧ ∀ k : Fin S, ∀ c ∉ pre L k, score v (pre L k) c ≤ score v (pre L k) (L k)

/-- Totals of the LP (7.32): ballots on `n` candidates such that they are elected in the
order `0, 1, …, n-1`, each with score at least 1. -/
def alphaSet (n : ℕ) : Set ℝ :=
  {t | ∃ x : Finset (Fin n) → ℚ, (∀ T, 0 ≤ x T) ∧ IsRun x id ∧
    (∀ k, 1 ≤ score x (pre id k) k) ∧ t = ((∑ T, x T : ℚ) : ℝ)}

/-- `α_n` of (7.32). -/
noncomputable def alpha (n : ℕ) : ℝ := sInf (alphaSet n)

/-- One voter per candidate is feasible, so the LP is never empty and `α_n ≤ n`. -/
lemma alphaSet_singletons (n : ℕ) : (n : ℝ) ∈ alphaSet n := by
  set x : Finset (Fin n) → ℚ := fun T => ∑ j, if T = {j} then 1 else 0 with hx
  have hsc : ∀ (k c : Fin n), c ∉ Iio k → score x (Iio k) c = 1 := by
    intro k c hc
    unfold score
    have : ∀ T : Finset (Fin n), (if c ∈ T then x T / (1 + ((T ∩ Iio k).card : ℚ)) else 0)
        = if T = {c} then 1 else 0 := by
      intro T
      by_cases hT : T = {c}
      · subst hT
        rw [if_pos (mem_singleton_self c), if_pos rfl, singleton_inter_of_notMem hc]
        have hxc : x {c} = 1 := by simp [hx, singleton_inj, filter_eq]
        rw [hxc]
        simp
      · rw [if_neg hT]
        split
        · rename_i hcT
          have : x T = 0 := by
            refine sum_eq_zero fun j _ => if_neg fun h => hT ?_
            rw [h, mem_singleton] at hcT
            rw [h, hcT]
          rw [this, zero_div]
        · rfl
    rw [sum_congr rfl fun T _ => this T]
    simp
  have hpre : ∀ k : Fin n, pre id k = Iio k := fun k => image_id
  refine ⟨x, fun T => sum_nonneg fun j _ => by split <;> norm_num,
    ⟨Function.injective_id, fun k c hc => ?_⟩, fun k => ?_, ?_⟩
  · rw [hpre] at hc ⊢
    rw [hsc k c hc, id, hsc k k (by simp)]
  · rw [hpre, hsc k k (by simp)]
  · have : ∑ T, x T = (n : ℚ) := by
      simp only [hx]
      rw [sum_comm]
      simp
    rw [this]; norm_cast

/-! ### The dual certificate -/

/-- Harmonic numbers. -/
noncomputable def H (p : ℕ) : ℝ := ∑ j ∈ range p, 1 / ((j : ℝ) + 1)

lemma H_succ (p : ℕ) : H (p + 1) = H p + 1 / ((p : ℝ) + 1) := sum_range_succ _ _

lemma H_sub_le {p m : ℕ} (hpm : p ≤ m) :
    H m - H p ≤ Real.log (((m : ℝ) + 1) / ((p : ℝ) + 1)) + 1 / ((p : ℝ) + 1)
      - 1 / ((m : ℝ) + 1) := by
  induction m, hpm using Nat.le_induction with
  | base =>
    rw [div_self (by positivity), Real.log_one]
    linarith
  | succ m _ ih =>
    have h1 := Real.one_sub_inv_le_log_of_pos
      (show (0 : ℝ) < ((m : ℝ) + 2) / ((m : ℝ) + 1) by positivity)
    have h2 : 1 - (((m : ℝ) + 2) / ((m : ℝ) + 1))⁻¹ = 1 / ((m : ℝ) + 2) := by
      field_simp
      ring
    rw [h2] at h1
    have h3 : Real.log ((((m + 1 : ℕ) : ℝ) + 1) / ((p : ℝ) + 1))
        = Real.log (((m : ℝ) + 1) / ((p : ℝ) + 1)) + Real.log (((m : ℝ) + 2) / ((m : ℝ) + 1)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp
      ring
    have h4 : (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 := by push_cast; ring
    rw [H_succ, h3, h4]
    linarith

lemma term_le {p m : ℕ} (hpm : p ≤ m) {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) :
    H m - H p - g * (((m : ℝ) - p) / (1 + p)) ≤ 1 - Real.log g := by
  set u : ℝ := ((m : ℝ) + 1) / ((p : ℝ) + 1) with hu
  have hu0 : 0 < u := by positivity
  have h1 : ((m : ℝ) - p) / (1 + p) = u - 1 := by
    rw [hu]
    field_simp
    ring
  have h2 := Real.log_le_sub_one_of_pos (mul_pos hg hu0)
  rw [Real.log_mul hg.ne' hu0.ne'] at h2
  have h3 := H_sub_le hpm
  rw [← hu] at h3
  have h4 : 1 / ((p : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    linarith
  have h5 : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
  rw [h1]
  nlinarith

lemma abel (p : ℕ → ℕ) (hp : p 0 = 0) (h : ℕ) :
    ∑ k ∈ range h, ((k : ℝ) + 1) * (H (p (k + 1)) - H (p k))
      = h * H (p h) - ∑ k ∈ range h, H (p k) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    push_cast
    ring

/-- `Σ_{k<h} log (n/(k+1)) ≤ h (log (n/h) + 1)`. -/
lemma sum_log_le (n h : ℕ) (hn : 0 < n) (hh : 0 < h) :
    ∑ k ∈ range h, Real.log ((n : ℝ) / ((k : ℝ) + 1)) ≤ h * (Real.log ((n : ℝ) / h) + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have h1 : ∀ j : ℕ, ∑ k ∈ range j, Real.log ((n : ℝ) / ((k : ℝ) + 1))
      = j * Real.log n - Real.log (j.factorial) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hf : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
      rw [sum_range_succ, ih, Real.log_div hn'.ne' (by positivity), Nat.factorial_succ]
      push_cast
      rw [Real.log_mul (by positivity) hf.ne']
      ring
  have h2 := Real.pow_div_factorial_le_exp (h : ℝ) hh'.le h
  have hf : (0 : ℝ) < h.factorial := by exact_mod_cast h.factorial_pos
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_exp, Real.log_div (by positivity) hf.ne', Real.log_pow] at h3
  rw [h1, Real.log_div hn'.ne' hh'.ne']
  nlinarith

/-- Every single ballot has value at most 2 in the certificate. `b k` says whether the
ballot contains candidate `k`, and `p k` counts its candidates before `k`. -/
lemma ballot_le (n : ℕ) (hn : 2 ≤ n) (b : ℕ → ℕ) (p : ℕ → ℕ) (hb : ∀ k, b k ≤ 1)
    (hp0 : p 0 = 0) (hps : ∀ k, p (k + 1) = p k + b k) :
    (∑ k ∈ range (n / 2), (((k : ℝ) + 1) / (n * (n - k))) *
        ((n - k) * ((b k : ℝ) / (1 + p k)) - ((p n : ℝ) - p k) / (1 + p k)))
      + ∑ k ∈ Ico (n / 2) n, (((n / 2 : ℕ) : ℝ) / n) * ((b k : ℝ) / (1 + p k)) ≤ 2 := by
  set h := n / 2 with hh
  set m := p n with hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hhn : h ≤ n := by omega
  have hh0 : 0 < h := by omega
  have hmono : Monotone p := monotone_nat_of_le_succ fun k => by rw [hps]; omega
  have hstep : ∀ k, (b k : ℝ) / (1 + p k) = H (p (k + 1)) - H (p k) := by
    intro k
    rw [hps]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hb k) with h0 | h0
    · simp [h0]
    · rw [h0, H_succ]
      push_cast
      ring
  have hsecond : ∑ k ∈ Ico h n, ((h : ℝ) / n) * ((b k : ℝ) / (1 + p k))
      = (h / n) * (H m - H (p h)) := by
    rw [← mul_sum, sum_congr rfl fun k _ => hstep k,
      sum_Ico_sub (fun k => H (p k)) hhn]
  have hfirst : ∑ k ∈ range h, (((k : ℝ) + 1) / (n * (n - k))) *
        ((n - k) * ((b k : ℝ) / (1 + p k)) - ((m : ℝ) - p k) / (1 + p k))
      = (1 / n) * (h * H (p h) - ∑ k ∈ range h, H (p k))
        - (1 / n) * ∑ k ∈ range h, (((k : ℝ) + 1) / (n - k)) * (((m : ℝ) - p k) / (1 + p k)) := by
    rw [← abel p hp0 h, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    have : (k : ℝ) < n := by exact_mod_cast (by omega : k < n)
    have h1 : (n : ℝ) - k ≠ 0 := by
      intro hc; linarith
    rw [hstep]
    field_simp
  have hsum : ∑ k ∈ range h, (H m - H (p k) - (((k : ℝ) + 1) / (n - k)) *
        (((m : ℝ) - p k) / (1 + p k)))
      ≤ ∑ k ∈ range h, (1 + Real.log ((n : ℝ) / ((k : ℝ) + 1))) := by
    refine sum_le_sum fun k hk => ?_
    rw [mem_range] at hk
    have hk1 : (k : ℝ) + 1 ≤ (n : ℝ) - k := by
      have : ((2 * k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * k + 1 ≤ n)
      push_cast at this
      linarith
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hnk : (0 : ℝ) < n - k := by linarith
    have hg : (0 : ℝ) < ((k : ℝ) + 1) / (n - k) := div_pos (by positivity) hnk
    have hg1 : ((k : ℝ) + 1) / (n - k) ≤ 1 := (div_le_one hnk).2 hk1
    have hpk : p k ≤ m := hmono (by omega)
    refine le_trans (term_le hpk hg hg1) ?_
    have h1 : ((k : ℝ) + 1) / n ≤ ((k : ℝ) + 1) / (n - k) :=
      div_le_div_of_nonneg_left (by positivity) hnk (by linarith)
    have h2 := Real.log_le_log (by positivity) h1
    have h3 : Real.log ((n : ℝ) / ((k : ℝ) + 1)) = - Real.log (((k : ℝ) + 1) / n) := by
      rw [← Real.log_inv, inv_div]
    linarith
  have hlog := sum_log_le n h (by omega) hh0
  have hlog3 : Real.log ((n : ℝ) / h) ≤ 2 := by
    have h1 : (n : ℝ) / h ≤ 3 := by
      rw [div_le_iff₀ (by exact_mod_cast hh0)]
      exact_mod_cast (by omega : n ≤ 3 * h)
    have h2 := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (n : ℝ) / h from div_pos hn0 (by exact_mod_cast hh0))
    linarith
  have h2h : (2 : ℝ) * h ≤ n := by exact_mod_cast (by omega : 2 * h ≤ n)
  have hh' : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have htot : ∑ k ∈ range h, (H m - H (p k) - (((k : ℝ) + 1) / (n - k)) *
        (((m : ℝ) - p k) / (1 + p k))) ≤ 2 * n := by
    refine le_trans hsum ?_
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
    nlinarith
  rw [hfirst, hsecond]
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at htot
  have key : (1 / (n : ℝ)) * (h * H (p h) - ∑ k ∈ range h, H (p k))
        - (1 / n) * ∑ k ∈ range h, (((k : ℝ) + 1) / (n - k)) * (((m : ℝ) - p k) / (1 + p k))
        + (h / n) * (H m - H (p h))
      = (h * H m - ∑ k ∈ range h, H (p k)
          - ∑ k ∈ range h, (((k : ℝ) + 1) / (n - k)) * (((m : ℝ) - p k) / (1 + p k))) / n := by
    ring
  rw [key, div_le_iff₀ hn0]
  exact htot

/-! ### The lower bound -/

theorem le_of_mem {n : ℕ} {t : ℝ} (ht : t ∈ alphaSet n) : (n : ℝ) / 12 ≤ t := by
  obtain ⟨x, hx0, hrun, h1, rfl⟩ := ht
  have hpre : ∀ k : Fin n, pre id k = Iio k := fun k => image_id
  have hxr : ∀ T, (0 : ℝ) ≤ x T := fun T => by exact_mod_cast hx0 T
  rw [Rat.cast_sum]
  -- the scores, over ℝ
  have hsc : ∀ (E : Finset (Fin n)) (c : Fin n),
      ((score x E c : ℚ) : ℝ) = ∑ T, (x T : ℝ) * (if c ∈ T then 1 / (1 + ((T ∩ E).card : ℝ)) else 0) := by
    intro E c
    unfold score
    rw [Rat.cast_sum]
    refine sum_congr rfl fun T _ => ?_
    split
    · push_cast; ring
    · simp
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n
    · rw [Nat.cast_zero, zero_div]
      exact sum_nonneg fun T _ => hxr T
    · have h := h1 0
      have h' : (1 : ℝ) ≤ ((score x (pre id 0) 0 : ℚ) : ℝ) := by exact_mod_cast h
      rw [hsc] at h'
      have : ∑ T, (x T : ℝ) * (if (0 : Fin 1) ∈ T then 1 / (1 + ((T ∩ pre id 0).card : ℝ)) else 0)
          ≤ ∑ T, (x T : ℝ) := by
        refine sum_le_sum fun T _ => mul_le_of_le_one_right (hxr T) ?_
        split
        · rw [div_le_one (by positivity)]
          exact le_add_of_nonneg_right (Nat.cast_nonneg _)
        · exact zero_le_one
      norm_num
      linarith
  set h := n / 2 with hh
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  -- membership indicators and prefix counts
  set b : Finset (Fin n) → ℕ → ℕ := fun T k =>
    if hk : k < n then (if (⟨k, hk⟩ : Fin n) ∈ T then 1 else 0) else 0 with hbdef
  set p : Finset (Fin n) → ℕ → ℕ := fun T j => ∑ k ∈ range j, b T k with hpdef
  have hcount : ∀ T (k : Fin n), (T ∩ Iio k).card = p T k.val := by
    intro T k
    have : ∀ j, j ≤ n → p T j = (T.filter fun c => c.val < j).card := by
      intro j
      induction j with
      | zero =>
        intro _
        rw [filter_false_of_mem fun c _ => Nat.not_lt_zero c.val, card_empty]
        exact sum_range_zero _
      | succ j ih =>
        intro hj
        have hj' : j < n := by omega
        have hsplit : (T.filter fun c => c.val < j + 1)
            = (T.filter fun c => c.val < j) ∪ (T.filter fun c => c = ⟨j, hj'⟩) := by
          rw [← filter_or]
          refine filter_congr fun c _ => ?_
          rw [Fin.ext_iff]
          dsimp only
          omega
        have hdis : Disjoint (T.filter fun c => c.val < j) (T.filter fun c => c = ⟨j, hj'⟩) := by
          refine disjoint_filter.2 fun c _ hc hcj => ?_
          subst hcj
          exact lt_irrefl j hc
        have hbj : b T j = (T.filter fun c => c = ⟨j, hj'⟩).card := by
          simp only [hbdef, dif_pos hj', filter_eq']
          split <;> simp
        rw [hsplit, card_union_of_disjoint hdis, ← ih hj'.le, ← hbj]
        exact sum_range_succ _ _
    rw [this k.val k.isLt.le]
    refine congrArg card (Finset.ext fun c => ?_)
    rw [mem_inter, mem_Iio, mem_filter, Fin.lt_def]
  have htotal : ∀ T, p T n = T.card := by
    intro T
    have : p T n = ∑ k : Fin n, if k ∈ T then 1 else 0 := by
      simp only [hpdef]
      rw [← Fin.sum_univ_eq_sum_range (b T)]
      exact sum_congr rfl fun k _ => by simp [hbdef]
    rw [this]
    simp
  have hmem : ∀ T (k : Fin n), (if k ∈ T then 1 / (1 + ((T ∩ Iio k).card : ℝ)) else 0)
      = (b T k.val : ℝ) / (1 + p T k.val) := by
    intro T k
    rw [hcount]
    have : b T k.val = if k ∈ T then 1 else 0 := by simp [hbdef]
    rw [this]
    split <;> simp
  -- the two families of constraints
  have hlate : ∀ k : Fin n, (1 : ℝ) ≤ ∑ T, (x T : ℝ) * ((b T k.val : ℝ) / (1 + p T k.val)) := by
    intro k
    have h' : (1 : ℝ) ≤ ((score x (pre id k) k : ℚ) : ℝ) := by exact_mod_cast h1 k
    rw [hsc, hpre] at h'
    simpa only [hmem] using h'
  have havg : ∀ k : Fin n, 0 ≤ ∑ T, (x T : ℝ) *
      (((n : ℝ) - k.val) * ((b T k.val : ℝ) / (1 + p T k.val))
        - ((p T n : ℝ) - p T k.val) / (1 + p T k.val)) := by
    intro k
    have hle : ∀ c ∈ Ici k, ((score x (Iio k) c : ℚ) : ℝ) ≤ ((score x (Iio k) k : ℚ) : ℝ) := by
      intro c hc
      have := hrun.2 k c (by rw [hpre, mem_Iio, not_lt]; exact mem_Ici.1 hc)
      rw [hpre] at this
      exact_mod_cast this
    have hs := sum_le_sum hle
    rw [sum_const, Fin.card_Ici, nsmul_eq_mul, Nat.cast_sub k.isLt.le] at hs
    have hl : ∑ c ∈ Ici k, ((score x (Iio k) c : ℚ) : ℝ)
        = ∑ T, (x T : ℝ) * (((p T n : ℝ) - p T k.val) / (1 + p T k.val)) := by
      simp only [hsc]
      rw [sum_comm]
      refine sum_congr rfl fun T _ => ?_
      rw [← mul_sum, sum_ite_mem, sum_const, nsmul_eq_mul, hcount]
      have hc : (Ici k ∩ T).card + p T k.val = p T n := by
        rw [htotal, ← hcount, ← card_union_of_disjoint]
        · congr 1
          ext c
          simp only [mem_union, mem_inter, mem_Ici, mem_Iio]
          constructor
          · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact h
          · intro h
            rcases le_or_gt k c with h' | h'
            · exact Or.inl ⟨h', h⟩
            · exact Or.inr ⟨h, h'⟩
        · rw [disjoint_left]
          intro c hc hc'
          exact not_lt.2 (mem_Ici.1 (mem_inter.1 hc).1) (mem_Iio.1 (mem_inter.1 hc').2)
      have hc' : ((Ici k ∩ T).card : ℝ) = (p T n : ℝ) - p T k.val := by
        rw [← hc]; push_cast; ring
      rw [hc']
      ring
    rw [hl, hsc] at hs
    simp only [hmem] at hs
    rw [mul_sum] at hs
    have : ∑ T, (x T : ℝ) * (((n : ℝ) - k.val) * ((b T k.val : ℝ) / (1 + p T k.val))
          - ((p T n : ℝ) - p T k.val) / (1 + p T k.val))
        = (∑ T, ((n : ℝ) - k.val) * ((x T : ℝ) * ((b T k.val : ℝ) / (1 + p T k.val))))
          - ∑ T, (x T : ℝ) * (((p T n : ℝ) - p T k.val) / (1 + p T k.val)) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun T _ => by ring
    rw [this]
    linarith
  -- weigh the constraints with the certificate
  have hlow : ((n - h : ℕ) : ℝ) * ((h : ℝ) / n) ≤ ∑ T, (x T : ℝ) *
      ((∑ k ∈ range h, (((k : ℝ) + 1) / (n * (n - k))) *
          ((n - k) * ((b T k : ℝ) / (1 + p T k)) - ((p T n : ℝ) - p T k) / (1 + p T k)))
        + ∑ k ∈ Ico h n, ((h : ℝ) / n) * ((b T k : ℝ) / (1 + p T k))) := by
    simp only [mul_add, mul_sum, sum_add_distrib]
    rw [sum_comm, sum_comm (s := univ) (t := Ico h n)]
    have hA : 0 ≤ ∑ k ∈ range h, ∑ T, (x T : ℝ) * ((((k : ℝ) + 1) / (n * (n - k))) *
          ((n - k) * ((b T k : ℝ) / (1 + p T k)) - ((p T n : ℝ) - p T k) / (1 + p T k))) := by
      refine sum_nonneg fun k hk => ?_
      rw [mem_range] at hk
      have hkn : k < n := by omega
      have hk' : (k : ℝ) < n := by exact_mod_cast hkn
      have hz : (0 : ℝ) ≤ ((k : ℝ) + 1) / (n * (n - k)) :=
        div_nonneg (by positivity) (mul_nonneg hn0.le (by linarith))
      have := mul_nonneg hz (havg ⟨k, hkn⟩)
      rw [mul_sum] at this
      exact le_trans this (le_of_eq (sum_congr rfl fun T _ => by ring))
    have hB : ((n - h : ℕ) : ℝ) * ((h : ℝ) / n)
        ≤ ∑ k ∈ Ico h n, ∑ T, (x T : ℝ) * (((h : ℝ) / n) * ((b T k : ℝ) / (1 + p T k))) := by
      rw [← Nat.card_Ico, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun k hk => ?_
      rw [mem_Ico] at hk
      have := mul_le_mul_of_nonneg_left (hlate ⟨k, hk.2⟩)
        (show (0 : ℝ) ≤ (h : ℝ) / n by positivity)
      rw [mul_one, mul_sum] at this
      exact le_trans this (le_of_eq (sum_congr rfl fun T _ => by ring))
    linarith
  have hup : ∑ T, (x T : ℝ) *
      ((∑ k ∈ range h, (((k : ℝ) + 1) / (n * (n - k))) *
          ((n - k) * ((b T k : ℝ) / (1 + p T k)) - ((p T n : ℝ) - p T k) / (1 + p T k)))
        + ∑ k ∈ Ico h n, ((h : ℝ) / n) * ((b T k : ℝ) / (1 + p T k)))
      ≤ (∑ T, (x T : ℝ)) * 2 := by
    rw [sum_mul]
    refine sum_le_sum fun T _ => mul_le_mul_of_nonneg_left ?_ (hxr T)
    refine ballot_le n hn (b T) (p T) (fun k => ?_) (by simp [hpdef])
      (fun k => by simp only [hpdef, sum_range_succ])
    simp only [hbdef]
    split
    · split <;> omega
    · omega
  have hfin : (n : ℝ) / 6 ≤ ((n - h : ℕ) : ℝ) * ((h : ℝ) / n) := by
    have h3 : (n : ℝ) ≤ 3 * h := by exact_mod_cast (by omega : n ≤ 3 * h)
    have h2 : (n : ℝ) ≤ 2 * ((n - h : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ 2 * (n - h))
    rw [mul_div_assoc', le_div_iff₀ hn0]
    have := mul_le_mul h2 h3 hn0.le (by positivity)
    nlinarith
  linarith

/-- **Janson's sequence grows linearly.** -/
theorem alpha_ge (n : ℕ) : (n : ℝ) / 12 ≤ alpha n :=
  le_csInf ⟨_, alphaSet_singletons n⟩ fun _ ht => le_of_mem ht

theorem alpha_le (n : ℕ) : alpha n ≤ n :=
  csInf_le ⟨(n : ℝ) / 12, fun _ ht => le_of_mem ht⟩ (alphaSet_singletons n)

/-- **Problem 7.16: the conjecture `α_n / n → 0` is false.** -/
theorem problem_7_16 : ¬ Filter.Tendsto (fun n => alpha n / n) Filter.atTop (nhds 0) := by
  intro h
  have h' : (1 : ℝ) / 12 ≤ 0 := by
    refine ge_of_tendsto h ?_
    refine Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hn']
    have := alpha_ge n
    linarith
  norm_num at h'

/-- Non-vacuity: `α_1 = 1` lies between the bounds, and the LP is feasible for every `n`. -/
example : (1 : ℝ) / 12 ≤ alpha 1 ∧ alpha 1 ≤ 1 := by
  exact ⟨by exact_mod_cast alpha_ge 1, by exact_mod_cast alpha_le 1⟩

end Janson716


/-! ### Gate addition: the same bound for the real LP (7.32) -/
open Finset
namespace Janson716

theorem alpha_eq_719 (n : ℕ) : alpha n = Janson719.alpha n := rfl

theorem alpha_ge_real (n : ℕ) : (n : ℝ) / 12 ≤ sInf (Janson719.alphaSetR n) := by
  rw [Janson719.alpha_eq_real, ← alpha_eq_719]; exact alpha_ge n

end Janson716

#print axioms Janson716.alpha_ge_real
