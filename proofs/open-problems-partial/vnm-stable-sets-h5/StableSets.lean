import Mathlib
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-!
# Von Neumann–Morgenstern stable sets of finite TU games

Definitions, general lemmas, the two final statements (as `Prop`s, not claimed), a test on the
three-player constant-sum game, and Doi's nine-player game without a stable set.
-/

set_option autoImplicit false

open Finset

namespace VNM

variable {N : Type*} [Fintype N] [DecidableEq N]

/-! ## Definitions

A game on the finite player set `N` is a function `v : Finset N → ℝ`; `v ∅ = 0` is stated as a
hypothesis where it is needed. -/

def Superadditive (v : Finset N → ℝ) : Prop :=
  ∀ S T : Finset N, Disjoint S T → v S + v T ≤ v (S ∪ T)

def ConstantSum (v : Finset N → ℝ) : Prop := ∀ S : Finset N, v S + v Sᶜ = v univ

def ZeroNormalised (v : Finset N → ℝ) : Prop := ∀ i, v {i} = 0

def Essential (v : Finset N → ℝ) : Prop := ∑ i, v {i} < v univ

def imputations (v : Finset N → ℝ) : Set (N → ℝ) :=
  {x | ∑ i, x i = v univ ∧ ∀ i, v {i} ≤ x i}

/-- `x` dominates `y`. -/
def Dominates (v : Finset N → ℝ) (x y : N → ℝ) : Prop :=
  ∃ S : Finset N, S.Nonempty ∧ ∑ i ∈ S, x i ≤ v S ∧ ∀ i ∈ S, y i < x i

/-- `K` is a von Neumann–Morgenstern stable set: `K ⊆ I` and `K = I \ Dom K`. -/
def IsStable (v : Finset N → ℝ) (K : Set (N → ℝ)) : Prop :=
  K ⊆ imputations v ∧ ∀ y ∈ imputations v, (y ∈ K ↔ ¬ ∃ x ∈ K, Dominates v x y)

def Solvable (v : Finset N → ℝ) : Prop := ∃ K, IsStable v K

def core (v : Finset N → ℝ) : Set (N → ℝ) :=
  {x | x ∈ imputations v ∧ ∀ S : Finset N, v S ≤ ∑ i ∈ S, x i}

/-- Restriction of the game to the coalition `K`, as a game on the players of `K`. -/
def restrict (v : Finset N → ℝ) (K : Finset N) : Finset K → ℝ :=
  fun S => v (S.map (Function.Embedding.subtype _))

/-- Extension of a payoff vector on `K` by zeros. -/
def extend (K : Finset N) (z : K → ℝ) : N → ℝ :=
  fun i => if h : i ∈ K then z ⟨i, h⟩ else 0

/-- Constant-sum extension by one player (the new player is `none`). -/
def csExt (v : Finset N → ℝ) : Finset (Option N) → ℝ :=
  fun S => if none ∈ S then v univ - v S.eraseNoneᶜ else v S.eraseNone

/-! ## General facts -/

lemma IsStable.internal {v : Finset N → ℝ} {K : Set (N → ℝ)} (h : IsStable v K)
    {x y : N → ℝ} (hx : x ∈ K) (hy : y ∈ K) (hd : Dominates v x y) : False :=
  (h.2 y (h.1 hy)).1 hy ⟨x, hx, hd⟩

lemma IsStable.external {v : Finset N → ℝ} {K : Set (N → ℝ)} (h : IsStable v K)
    {y : N → ℝ} (hy : y ∈ imputations v) (hn : y ∉ K) : ∃ x ∈ K, Dominates v x y :=
  not_not.1 fun hc => hn ((h.2 y hy).2 hc)

/-- To be stable it is enough to be internally and externally stable. -/
lemma isStable_of {v : Finset N → ℝ} {K : Set (N → ℝ)} (hsub : K ⊆ imputations v)
    (hint : ∀ x ∈ K, ∀ y ∈ K, ¬ Dominates v x y)
    (hext : ∀ y ∈ imputations v, y ∉ K → ∃ x ∈ K, Dominates v x y) : IsStable v K := by
  refine ⟨hsub, fun y hy => ⟨fun hyK ⟨x, hx, hd⟩ => hint x hx y hyK hd, fun h => ?_⟩⟩
  by_contra hn
  exact h (hext y hy hn)

lemma core_not_dominated {v : Finset N → ℝ} {x y : N → ℝ} (hx : x ∈ core v) :
    ¬ Dominates v y x := by
  rintro ⟨S, hS, hle, hlt⟩
  have h1 : ∑ i ∈ S, x i < ∑ i ∈ S, y i := sum_lt_sum_of_nonempty hS hlt
  have h2 := hx.2 S
  linarith

lemma core_subset_stable {v : Finset N → ℝ} {K : Set (N → ℝ)} (hK : IsStable v K) :
    core v ⊆ K := by
  intro x hx
  by_contra hn
  obtain ⟨y, _, hd⟩ := hK.external hx.1 hn
  exact core_not_dominated hx hd

/-- A game without imputations has the empty stable set. -/
lemma solvable_of_imputations_empty {v : Finset N → ℝ} (h : imputations v = ∅) : Solvable v :=
  ⟨∅, by simp, fun y hy => by simp [h] at hy⟩

/-- The core of an essential constant-sum game is empty. -/
theorem core_eq_empty_of_essential_constantSum (v : Finset N → ℝ) (hcs : ConstantSum v)
    (hess : Essential v) : core v = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have h1 : ∀ i, x i ≤ v {i} := by
    intro i
    have h2 := hx.2 ({i}ᶜ)
    have h3 := hcs {i}
    have h4 := sum_add_sum_compl {i} x
    rw [sum_singleton, hx.1.1] at h4
    linarith
  have h5 : ∑ i, x i ≤ ∑ i, v {i} := sum_le_sum fun i _ => h1 i
  rw [hx.1.1] at h5
  exact absurd hess (not_lt.2 h5)

/-! ## The deletion lemma -/

section Deletion

variable (v : Finset N → ℝ) (K : Finset N)

lemma univ_map_subtype : (univ : Finset K).map (Function.Embedding.subtype _) = K := by
  ext i; simp

lemma restrict_univ : restrict v K univ = v K := by
  rw [restrict, univ_map_subtype]

lemma restrict_singleton (j : K) : restrict v K {j} = v {j.1} := by
  simp [restrict]

@[simp] lemma extend_coe (z : K → ℝ) (j : K) : extend K z j.1 = z j := by
  simp [extend, j.2]

lemma extend_notMem (z : K → ℝ) {i : N} (hi : i ∉ K) : extend K z i = 0 := by
  simp [extend, hi]

lemma sum_map_extend (z : K → ℝ) (S : Finset K) :
    ∑ i ∈ S.map (Function.Embedding.subtype _), extend K z i = ∑ j ∈ S, z j := by
  rw [sum_map]; exact sum_congr rfl fun j _ => extend_coe K z j

lemma sum_K_extend (z : K → ℝ) : ∑ i ∈ K, extend K z i = ∑ j, z j := by
  have h := sum_map_extend K z univ
  rwa [univ_map_subtype] at h

lemma sum_univ_extend (z : K → ℝ) : ∑ i, extend K z i = ∑ j, z j := by
  rw [← sum_K_extend K z]
  exact (sum_subset (subset_univ K) fun i _ hi => extend_notMem K z hi).symm

variable {v K}

lemma extend_mem_imputations (h0 : ∀ i ∉ K, v {i} = 0) (hK : v K = v univ) (z : K → ℝ) :
    extend K z ∈ imputations v ↔ z ∈ imputations (restrict v K) := by
  simp only [imputations, Set.mem_setOf_eq, sum_univ_extend, restrict_univ, restrict_singleton, hK]
  refine and_congr_right' ⟨fun h j => by simpa using h j.1, fun h i => ?_⟩
  by_cases hi : i ∈ K
  · simpa [extend, hi] using h ⟨i, hi⟩
  · rw [extend_notMem K z hi, h0 i hi]

lemma dominates_extend (a b : K → ℝ) :
    Dominates v (extend K a) (extend K b) ↔ Dominates (restrict v K) a b := by
  constructor
  · rintro ⟨S, hS, hle, hlt⟩
    have hSK : ∀ i ∈ S, i ∈ K := by
      intro i hi
      by_contra hn
      have := hlt i hi
      rw [extend_notMem K a hn, extend_notMem K b hn] at this
      exact lt_irrefl _ this
    have hmap : (S.subtype (· ∈ K)).map (Function.Embedding.subtype _) = S :=
      subtype_map_of_mem hSK
    refine ⟨S.subtype (· ∈ K), ?_, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := hS
      exact ⟨⟨i, hSK i hi⟩, by simpa using hi⟩
    · rw [← sum_map_extend K a, restrict, hmap]; exact hle
    · intro j hj
      simpa using hlt j.1 (by simpa using hj)
  · rintro ⟨S, hS, hle, hlt⟩
    refine ⟨S.map (Function.Embedding.subtype _), hS.map, ?_, ?_⟩
    · rw [sum_map_extend]; exact hle
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
      simpa using hlt j hj

/-- An imputation that gives `K` the whole worth vanishes outside `K`. -/
lemma eq_extend_of_face (h0 : ∀ i ∉ K, v {i} = 0) {y : N → ℝ} (hy : y ∈ imputations v)
    (hf : ∑ i ∈ K, y i = v univ) : y = extend K (fun j => y j.1) := by
  funext i
  by_cases hi : i ∈ K
  · simp [extend, hi]
  · rw [extend_notMem K _ hi]
    have hnn : ∀ j ∈ Kᶜ, 0 ≤ y j := fun j hj => by
      rw [mem_compl] at hj
      rw [← h0 j hj]; exact hy.2 j
    have h4 := sum_add_sum_compl K y
    rw [hy.1, hf] at h4
    have h5 : ∑ j ∈ Kᶜ, y j = 0 := by linarith
    exact (sum_eq_zero_iff_of_nonneg hnn).1 h5 i (mem_compl.2 hi)

/-- **Deletion lemma, first direction**: a stable set of the restriction to a full-worth
coalition, extended by zeros, is a stable set of the game. -/
theorem stable_extend (hv : v ∅ = 0) (h0 : ∀ i ∉ K, v {i} = 0) (hK : v K = v univ)
    {W : Set (K → ℝ)} (hW : IsStable (restrict v K) W) : IsStable v (extend K '' W) := by
  apply isStable_of
  · rintro _ ⟨z, hz, rfl⟩
    exact (extend_mem_imputations h0 hK z).2 (hW.1 hz)
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hd
    exact hW.internal ha hb ((dominates_extend a b).1 hd)
  · intro y hy hn
    have hnn : ∀ j ∈ Kᶜ, 0 ≤ y j := fun j hj => by
      rw [mem_compl] at hj
      rw [← h0 j hj]; exact hy.2 j
    have h4 := sum_add_sum_compl K y
    rw [hy.1] at h4
    have h5 : 0 ≤ ∑ j ∈ Kᶜ, y j := sum_nonneg hnn
    rcases (show ∑ i ∈ K, y i ≤ v univ by linarith).lt_or_eq with hlt | heq
    swap
    · -- `y` is on the face: it is the extension of its restriction
      have hy' := eq_extend_of_face h0 hy heq
      have hz : (fun j : K => y j.1) ∈ imputations (restrict v K) :=
        (extend_mem_imputations h0 hK _).1 (hy' ▸ hy)
      have hzW : (fun j : K => y j.1) ∉ W := fun h => hn ⟨_, h, hy'.symm⟩
      obtain ⟨w, hw, hd⟩ := hW.external hz hzW
      refine ⟨_, ⟨w, hw, rfl⟩, ?_⟩
      rw [hy']; exact (dominates_extend w _).2 hd
    · -- `K` is underpaid: distribute the shortfall
      have hne : K.Nonempty := by
        rcases K.eq_empty_or_nonempty with h | h
        · rw [h] at hlt hK
          rw [sum_empty, ← hK, hv] at hlt
          exact absurd hlt (lt_irrefl _)
        · exact h
      have hcard : (0 : ℝ) < K.card := by exact_mod_cast hne.card_pos
      set d : ℝ := (v univ - ∑ i ∈ K, y i) / K.card with hd
      have hdpos : 0 < d := div_pos (by linarith) hcard
      set z : K → ℝ := fun j => y j.1 + d with hz
      have hzsum : ∑ j, z j = v univ := by
        have h1 : ∑ j : K, y j.1 = ∑ i ∈ K, y i := by
          rw [univ_eq_attach]; exact sum_attach K y
        rw [hz, sum_add_distrib, h1, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, hd]
        field_simp
        ring
      have hzI : z ∈ imputations (restrict v K) := by
        refine ⟨by rw [restrict_univ, hK]; exact hzsum, fun j => ?_⟩
        rw [restrict_singleton]
        have := hy.2 j.1
        show _ ≤ y j.1 + d
        linarith
      by_cases hzW : z ∈ W
      · refine ⟨_, ⟨z, hzW, rfl⟩, K, hne, ?_, fun i hi => ?_⟩
        · rw [sum_K_extend, hzsum, hK]
        · have : extend K z i = y i + d := extend_coe K z ⟨i, hi⟩
          linarith
      · obtain ⟨w, hw, S, hS, hle, hlt'⟩ := hW.external hzI hzW
        refine ⟨_, ⟨w, hw, rfl⟩, S.map (Function.Embedding.subtype _), hS.map, ?_, ?_⟩
        · rw [sum_map_extend]; exact hle
        · intro i hi
          obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
          have h1 := hlt' j hj
          have h2 : z j = y j.1 + d := rfl
          show y j.1 < extend K w j.1
          rw [extend_coe]; linarith

/-- **Deletion lemma, second direction**: a stable set of the game supported on the face
`x(K) = v(N)` is the zero extension of a stable set of the restriction. -/
theorem stable_restrict (h0 : ∀ i ∉ K, v {i} = 0) (hK : v K = v univ)
    {L : Set (N → ℝ)} (hL : IsStable v L) (hface : ∀ x ∈ L, ∑ i ∈ K, x i = v univ) :
    ∃ W : Set (K → ℝ), IsStable (restrict v K) W ∧ L = extend K '' W := by
  refine ⟨extend K ⁻¹' L, ?_, ?_⟩
  · apply isStable_of
    · intro z hz
      exact (extend_mem_imputations h0 hK z).1 (hL.1 hz)
    · intro a ha b hb hd
      exact hL.internal ha hb ((dominates_extend a b).2 hd)
    · intro z hz hn
      obtain ⟨x, hx, hd⟩ := hL.external ((extend_mem_imputations h0 hK z).2 hz) hn
      have hx' := eq_extend_of_face h0 (hL.1 hx) (hface x hx)
      rw [hx'] at hx hd
      exact ⟨_, hx, (dominates_extend _ z).1 hd⟩
  · refine (Set.image_preimage_eq_of_subset fun x hx => ?_).symm
    exact ⟨_, (eq_extend_of_face h0 (hL.1 hx) (hface x hx)).symm⟩

/-- The two directions together: zero extension is a bijection between the stable sets of the
restriction and the stable sets of the game lying on the face `x(K) = v(N)`. -/
theorem deletion_iff (hv : v ∅ = 0) (h0 : ∀ i ∉ K, v {i} = 0) (hK : v K = v univ)
    (W : Set (K → ℝ)) :
    IsStable (restrict v K) W ↔ IsStable v (extend K '' W) := by
  refine ⟨stable_extend hv h0 hK, fun h => ?_⟩
  have hinj : Function.Injective (extend K) := fun a b hab => by
    funext j; simpa using congrFun hab j.1
  have hface : ∀ x ∈ extend K '' W, ∑ i ∈ K, x i = v univ := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 := (h.1 ⟨z, hz, rfl⟩ : extend K z ∈ imputations v).1
    rw [sum_univ_extend] at h1
    rw [sum_K_extend]; exact h1
  obtain ⟨W', hW', he⟩ := stable_restrict h0 hK h hface
  rwa [(Set.image_injective.2 hinj) he]

/-- A full-worth coalition with a solvable restriction makes the game solvable. -/
theorem solvable_of_restrict (hv : v ∅ = 0) (h0 : ∀ i ∉ K, v {i} = 0) (hK : v K = v univ)
    (h : Solvable (restrict v K)) : Solvable v :=
  h.elim fun _ hW => ⟨_, stable_extend hv h0 hK hW⟩

end Deletion

/-! ## Full-worth coalitions whose proper subsets are worth zero; simple games -/

/-- If `v K = v N`, every proper subset of `K` is worth `0` and the players outside `K` are worth
`0`, then all imputations vanishing outside `K` form a stable set. -/
theorem stable_of_minimal_fullWorth (v : Finset N → ℝ) (K : Finset N) (hv : v ∅ = 0)
    (h0 : ∀ i ∉ K, v {i} = 0) (hK : v K = v univ) (hsub : ∀ T ⊂ K, v T = 0) :
    IsStable v {x | x ∈ imputations v ∧ ∀ i ∉ K, x i = 0} := by
  have hsum : ∀ x : N → ℝ, x ∈ imputations v → (∀ i ∉ K, x i = 0) → ∑ i ∈ K, x i = v univ := by
    intro x hx h
    rw [← hx.1]; exact sum_subset (subset_univ K) fun i _ hi => h i hi
  apply isStable_of
  · exact fun x hx => hx.1
  · rintro x ⟨hx, hx0⟩ y ⟨hy, hy0⟩ ⟨S, hS, hle, hlt⟩
    have hSK : S ⊆ K := by
      intro i hi
      by_contra hn
      have := hlt i hi
      rw [hx0 i hn, hy0 i hn] at this
      exact lt_irrefl _ this
    have hgt : ∑ i ∈ S, y i < ∑ i ∈ S, x i := sum_lt_sum_of_nonempty hS hlt
    by_cases hEq : S = K
    · subst hEq
      rw [hsum x hx hx0, hsum y hy hy0] at hgt
      exact lt_irrefl _ hgt
    · have hss : S ⊂ K := hSK.ssubset_of_ne hEq
      have hy_nn : 0 ≤ ∑ i ∈ S, y i := by
        refine sum_nonneg fun i hi => ?_
        have h1 : ({i} : Finset N) ⊂ K :=
          lt_of_le_of_lt (show ({i} : Finset N) ≤ S by simpa using hi) hss
        rw [← hsub _ h1]; exact hy.2 i
      rw [hsub S hss] at hle
      linarith
  · intro y hy hn
    have hnn : ∀ j ∈ Kᶜ, 0 ≤ y j := fun j hj => by
      rw [mem_compl] at hj
      rw [← h0 j hj]; exact hy.2 j
    have h4 := sum_add_sum_compl K y
    rw [hy.1] at h4
    have h5 : 0 ≤ ∑ j ∈ Kᶜ, y j := sum_nonneg hnn
    rcases (show ∑ i ∈ K, y i ≤ v univ by linarith).lt_or_eq with hlt | heq
    swap
    · exfalso
      apply hn
      refine ⟨hy, fun i hi => ?_⟩
      have := eq_extend_of_face h0 hy heq
      rw [this, extend_notMem K _ hi]
    have hne : K.Nonempty := by
      rcases K.eq_empty_or_nonempty with h | h
      · rw [h] at hlt hK
        rw [sum_empty, ← hK, hv] at hlt
        exact absurd hlt (lt_irrefl _)
      · exact h
    have hcard : (0 : ℝ) < K.card := by exact_mod_cast hne.card_pos
    set d : ℝ := (v univ - ∑ i ∈ K, y i) / K.card with hd
    have hdpos : 0 < d := div_pos (by linarith) hcard
    set x : N → ℝ := fun i => if i ∈ K then y i + d else 0 with hx
    have hxK : ∑ i ∈ K, x i = v univ := by
      have h1 : ∑ i ∈ K, x i = ∑ i ∈ K, (y i + d) :=
        sum_congr rfl fun i hi => by simp [hx, hi]
      rw [h1, sum_add_distrib, sum_const, nsmul_eq_mul, hd]
      field_simp
      ring
    have hx0 : ∀ i ∉ K, x i = 0 := fun i hi => by simp [hx, hi]
    have hxI : x ∈ imputations v := by
      refine ⟨?_, fun i => ?_⟩
      · rw [← hxK]; exact (sum_subset (subset_univ K) fun i _ hi => hx0 i hi).symm
      · by_cases hi : i ∈ K
        · have h1 : x i = y i + d := by simp [hx, hi]
          have := hy.2 i
          linarith
        · rw [hx0 i hi, h0 i hi]
    refine ⟨x, ⟨hxI, hx0⟩, K, hne, by rw [hxK, hK], fun i hi => ?_⟩
    have h1 : x i = y i + d := by simp [hx, hi]
    linarith

/-- Every game with worths `0` and `1` and `v N = 1` has a stable set. -/
theorem solvable_of_zero_one (v : Finset N → ℝ) (hv : v ∅ = 0) (hN : v univ = 1)
    (h01 : ∀ S, v S = 0 ∨ v S = 1) : Solvable v := by
  by_cases htwo : ∃ d e : N, d ≠ e ∧ v {d} = 1 ∧ v {e} = 1
  · obtain ⟨d, e, hde, hd, he⟩ := htwo
    apply solvable_of_imputations_empty
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hnn : ∀ i, 0 ≤ x i := fun i =>
      le_trans (by rcases h01 {i} with h | h <;> rw [h]; norm_num) (hx.2 i)
    have h1 : ∑ i ∈ ({d, e} : Finset N), x i ≤ ∑ i, x i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hnn i
    rw [sum_pair hde, hx.1, hN] at h1
    have h2 := hx.2 d
    have h3 := hx.2 e
    linarith
  · obtain ⟨K, hK, hmin⟩ : ∃ K, v K = 1 ∧ (∀ T ⊂ K, v T = 0) ∧ (∀ i ∉ K, v {i} = 0) := by
      have hsingle : ∀ i, v {i} = 0 ∨ v {i} = 1 := fun i => h01 _
      by_cases hone : ∃ d : N, v {d} = 1
      · obtain ⟨d, hd⟩ := hone
        refine ⟨{d}, hd, fun T hT => ?_, fun i hi => ?_⟩
        · rw [ssubset_singleton_iff.1 hT, hv]
        · rcases hsingle i with h | h
          · exact h
          · exact absurd ⟨d, i, by simpa [eq_comm] using hi, hd, h⟩ htwo
      · obtain ⟨K, hK, hmin⟩ := exists_min_image
          (univ.filter fun S : Finset N => v S = 1) card ⟨univ, by simp [hN]⟩
        rw [mem_filter] at hK
        refine ⟨K, hK.2, fun T hT => ?_, fun i _ => ?_⟩
        · rcases h01 T with h | h
          · exact h
          · have := hmin T (by simp [h])
            exact absurd (card_lt_card hT) (not_lt.2 this)
        · rcases hsingle i with h | h
          · exact h
          · exact absurd ⟨i, h⟩ hone
    exact ⟨_, stable_of_minimal_fullWorth v K hv hmin.2 (by rw [hK, hN]) hmin.1⟩

/-- A simple game: worths `0` or `1`, the empty coalition loses, the grand coalition wins. -/
def Simple (v : Finset N → ℝ) : Prop :=
  v ∅ = 0 ∧ v univ = 1 ∧ (∀ S, v S = 0 ∨ v S = 1) ∧ Monotone v

/-- Every constant-sum simple game has a stable set (neither constant sum nor monotonicity is
used in the proof). -/
theorem solvable_of_simple_constantSum (v : Finset N → ℝ) (h : Simple v) (_ : ConstantSum v) :
    Solvable v :=
  solvable_of_zero_one v h.1 h.2.1 h.2.2.1

/-! ## The constant-sum extension by one player -/

section CSExt

variable (v : Finset N → ℝ)

lemma csExt_none {S : Finset (Option N)} (h : none ∈ S) :
    csExt v S = v univ - v S.eraseNoneᶜ := if_pos h

lemma csExt_some {S : Finset (Option N)} (h : none ∉ S) : csExt v S = v S.eraseNone := if_neg h

lemma csExt_univ (hv : v ∅ = 0) : csExt v univ = v univ := by
  have h : (univ : Finset (Option N)).eraseNone = univ := by ext; simp
  rw [csExt_none v (mem_univ _), h, compl_univ, hv, sub_zero]

theorem csExt_empty (hv : v ∅ = 0) : csExt v ∅ = 0 := by
  have h : (∅ : Finset (Option N)).eraseNone = ∅ := by ext; simp
  rw [csExt_some v (notMem_empty _), h, hv]

theorem csExt_constantSum (hv : v ∅ = 0) : ConstantSum (csExt v) := by
  intro S
  have h : Sᶜ.eraseNone = S.eraseNoneᶜ := by ext; simp
  rw [csExt_univ v hv]
  by_cases hn : none ∈ S
  · rw [csExt_none v hn, csExt_some v (by simpa using hn), h]; ring
  · rw [csExt_some v hn, csExt_none v (by simpa using hn), h, compl_compl]; ring

theorem csExt_superadditive (hsa : Superadditive v) : Superadditive (csExt v) := by
  have key : ∀ S T : Finset (Option N), Disjoint S T → none ∈ S →
      csExt v S + csExt v T ≤ csExt v (S ∪ T) := by
    intro S T hd hn
    have hT : none ∉ T := fun h => disjoint_left.1 hd hn h
    have hd' : Disjoint S.eraseNone T.eraseNone := by
      rw [disjoint_left]
      intro i hi hj
      rw [mem_eraseNone] at hi hj
      exact disjoint_left.1 hd hi hj
    have hU : (S ∪ T).eraseNone = S.eraseNone ∪ T.eraseNone := by ext; simp
    rw [csExt_none v hn, csExt_some v hT, csExt_none v (mem_union_left _ hn), hU]
    have h1 : Disjoint (S.eraseNone ∪ T.eraseNone)ᶜ T.eraseNone :=
      disjoint_compl_left.mono_right subset_union_right
    have h2 : (S.eraseNone ∪ T.eraseNone)ᶜ ∪ T.eraseNone = S.eraseNoneᶜ := by
      ext i
      have h3 : i ∈ T.eraseNone → i ∉ S.eraseNone := fun h h' => disjoint_left.1 hd' h' h
      simp only [mem_union, mem_compl]
      tauto
    have h4 := hsa _ _ h1
    rw [h2] at h4
    linarith
  intro S T hd
  by_cases hS : none ∈ S
  · exact key S T hd hS
  by_cases hT : none ∈ T
  · rw [add_comm, union_comm]; exact key T S hd.symm hT
  have hd' : Disjoint S.eraseNone T.eraseNone := by
    rw [disjoint_left]
    intro i hi hj
    rw [mem_eraseNone] at hi hj
    exact disjoint_left.1 hd hi hj
  have hU : (S ∪ T).eraseNone = S.eraseNone ∪ T.eraseNone := by ext; simp
  rw [csExt_some v hS, csExt_some v hT, csExt_some v (by simp [hS, hT]), hU]
  exact hsa _ _ hd'

theorem csExt_zeroNormalised (hv : v ∅ = 0) (h0 : ZeroNormalised v) :
    ZeroNormalised (csExt v) := by
  intro i
  cases i with
  | none =>
    have h : ({none} : Finset (Option N)).eraseNone = ∅ := by ext; simp
    rw [csExt_none v (mem_singleton_self _), h, compl_empty, sub_self]
  | some i =>
    have h : ({some i} : Finset (Option N)).eraseNone = {i} := by ext; simp
    rw [csExt_some v (by simp), h, h0]

end CSExt

/-! ## The two final statements (not claimed) -/

/-- Positive answer: every superadditive constant-sum game has a stable set. -/
def EveryConstantSumGameSolvable : Prop :=
  ∀ (n : ℕ) (v : Finset (Fin n) → ℝ), v ∅ = 0 → Superadditive v → ConstantSum v → Solvable v

/-- What a counterexample must satisfy: one explicit game. -/
def IsCounterexample {n : ℕ} (v : Finset (Fin n) → ℝ) : Prop :=
  v ∅ = 0 ∧ Superadditive v ∧ ConstantSum v ∧ ∀ K, ¬ IsStable v K

/-- The negative answer for an explicit rational game. -/
def IsRationalCounterexample {n : ℕ} (w : Finset (Fin n) → ℚ) : Prop :=
  IsCounterexample fun S => (w S : ℝ)

theorem not_every_iff_counterexample :
    ¬ EveryConstantSumGameSolvable ↔
      ∃ (n : ℕ) (v : Finset (Fin n) → ℝ), IsCounterexample v := by
  simp only [EveryConstantSumGameSolvable, IsCounterexample, Solvable, not_forall, not_exists,
    exists_prop]

/-! ## Test: the three-player constant-sum game -/

def three : Finset (Fin 3) → ℝ := fun S => if 2 ≤ S.card then 1 else 0

noncomputable def threeSet : Set (Fin 3 → ℝ) :=
  {![1/2, 1/2, 0], ![1/2, 0, 1/2], ![0, 1/2, 1/2]}

lemma three_constantSum : ConstantSum three := by
  intro S
  have h := card_add_card_compl S
  rw [Fintype.card_fin] at h
  unfold three
  rw [card_univ, Fintype.card_fin]
  split_ifs <;> first | omega | norm_num

lemma three_superadditive : Superadditive three := by
  intro S T hd
  have h := card_union_of_disjoint hd
  have h3 := card_le_univ (S ∪ T)
  rw [Fintype.card_fin] at h3
  unfold three
  split_ifs <;> first | omega | norm_num

lemma three_single (i : Fin 3) : three {i} = 0 := by simp [three]

lemma three_imputations (y : Fin 3 → ℝ) :
    y ∈ imputations three ↔ y 0 + y 1 + y 2 = 1 ∧ 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 := by
  have h : three univ = 1 := by simp [three]
  simp only [imputations, Set.mem_setOf_eq, three_single, h, Fin.sum_univ_three,
    Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  rfl

lemma three_dom {x y : Fin 3 → ℝ} {i j : Fin 3} (hij : i ≠ j) (hle : x i + x j ≤ 1)
    (hi : y i < x i) (hj : y j < x j) : Dominates three x y := by
  refine ⟨{i, j}, insert_nonempty _ _, ?_, ?_⟩
  · rw [sum_pair hij]; simpa [three, card_pair hij] using hle
  · intro k hk
    rcases mem_insert.1 hk with rfl | hk
    · exact hi
    · rw [mem_singleton.1 hk]; exact hj

theorem three_stable : IsStable three threeSet := by
  apply isStable_of
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> rw [three_imputations] <;> simp <;> norm_num
  · rintro x hx y hy ⟨S, hS, hle, hlt⟩
    have hcard : 2 ≤ S.card := by
      by_contra hc
      have h1 : S.card = 1 := by have := hS.card_pos; omega
      obtain ⟨i, rfl⟩ := card_eq_one.1 h1
      have h2 := hlt i (mem_singleton_self _)
      rw [sum_singleton, three_single] at hle
      have h3 : 0 ≤ y i := by
        rcases hy with rfl | rfl | rfl <;> fin_cases i <;> simp
      linarith
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 hcard
    have h1 := hlt i hi
    have h2 := hlt j hj
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      fin_cases i <;> fin_cases j <;> simp at h1 h2 hij <;> linarith
  · intro y hy hn
    rw [three_imputations] at hy
    obtain ⟨hs, h0, h1, h2⟩ := hy
    have hvec : ∀ a b c : ℝ, y 0 = a → y 1 = b → y 2 = c → y = ![a, b, c] := by
      intro a b c ha hb hc
      funext i; fin_cases i <;> simpa
    by_cases c01 : y 0 < 1/2 ∧ y 1 < 1/2
    · refine ⟨![1/2, 1/2, 0], Or.inl rfl, three_dom (i := 0) (j := 1) (by decide) ?_ ?_ ?_⟩
      · norm_num
      · simpa using c01.1
      · simpa using c01.2
    by_cases c02 : y 0 < 1/2 ∧ y 2 < 1/2
    · refine ⟨![1/2, 0, 1/2], Or.inr (Or.inl rfl),
        three_dom (i := 0) (j := 2) (by decide) ?_ ?_ ?_⟩
      · norm_num
      · simpa using c02.1
      · simpa using c02.2
    by_cases c12 : y 1 < 1/2 ∧ y 2 < 1/2
    · refine ⟨![0, 1/2, 1/2], Or.inr (Or.inr rfl),
        three_dom (i := 1) (j := 2) (by decide) ?_ ?_ ?_⟩
      · norm_num
      · simpa using c12.1
      · simpa using c12.2
    exfalso
    apply hn
    rw [not_and_or, not_lt, not_lt] at c01 c02 c12
    rcases c01 with a | a
    · rcases c12 with b | b
      · exact Or.inl (hvec _ _ _ (by linarith) (by linarith) (by linarith))
      · exact Or.inr (Or.inl (hvec _ _ _ (by linarith) (by linarith) (by linarith)))
    · rcases c02 with b | b
      · exact Or.inl (hvec _ _ _ (by linarith) (by linarith) (by linarith))
      · exact Or.inr (Or.inr (hvec _ _ _ (by linarith) (by linarith) (by linarith)))

theorem three_core_empty : core three = ∅ := by
  apply core_eq_empty_of_essential_constantSum _ three_constantSum
  simp [Essential, three_single]
  simp [three]

/-! ## Reusable tool 1: the superadditive cover keeps the dominance relation -/

section Cover

variable (v : Finset N → ℝ)

open Classical in
/-- Families of pairwise disjoint coalitions inside `S`. -/
noncomputable def packings (S : Finset N) : Finset (Finset (Finset N)) :=
  S.powerset.powerset.filter fun A => (A : Set (Finset N)).PairwiseDisjoint id

lemma mem_packings {S : Finset N} {A : Finset (Finset N)} :
    A ∈ packings S ↔ (∀ T ∈ A, T ⊆ S) ∧ (A : Set (Finset N)).PairwiseDisjoint id := by
  classical
  simp only [packings, mem_filter, mem_powerset]
  exact and_congr_left' ⟨fun h T hT => mem_powerset.1 (h hT),
    fun h T hT => mem_powerset.2 (h T hT)⟩

lemma packings_nonempty (S : Finset N) : (packings S).Nonempty :=
  ⟨∅, mem_packings.2 (by simp)⟩

/-- The superadditive cover. -/
noncomputable def cover (S : Finset N) : ℝ :=
  (packings S).sup' (packings_nonempty S) fun A => ∑ T ∈ A, v T

lemma le_cover (S : Finset N) : v S ≤ cover v S := by
  have h : ({S} : Finset (Finset N)) ∈ packings S := mem_packings.2 (by simp)
  exact le_trans (sum_singleton v S).ge (le_sup' (fun A => ∑ T ∈ A, v T) h)

lemma exists_cover (S : Finset N) :
    ∃ A ∈ packings S, cover v S = ∑ T ∈ A, v T :=
  exists_mem_eq_sup' _ _

theorem cover_superadditive (hv : v ∅ = 0) : Superadditive (cover v) := by
  intro S T hd
  obtain ⟨A, hA, hAe⟩ := exists_cover v S
  obtain ⟨B, hB, hBe⟩ := exists_cover v T
  rw [mem_packings] at hA hB
  have hAB : A ∪ B ∈ packings (S ∪ T) := by
    rw [mem_packings]
    refine ⟨fun U hU => ?_, ?_⟩
    · rcases mem_union.1 hU with h | h
      · exact (hA.1 U h).trans subset_union_left
      · exact (hB.1 U h).trans subset_union_right
    · rw [coe_union, Set.pairwiseDisjoint_union]
      exact ⟨hA.2, hB.2, fun a ha b hb _ => hd.mono (hA.1 a ha) (hB.1 b hb)⟩
  have hI : ∑ U ∈ A ∩ B, v U = 0 := by
    refine sum_eq_zero fun U hU => ?_
    rw [mem_inter] at hU
    have : U = ∅ := by
      rw [← subset_empty, ← disjoint_iff_inter_eq_empty.1 hd]
      exact subset_inter (hA.1 U hU.1) (hB.1 U hU.2)
    rw [this, hv]
  have h1 := sum_union_inter (s₁ := A) (s₂ := B) (f := v)
  have h2 := le_sup' (fun A => ∑ T ∈ A, v T) hAB
  rw [hAe, hBe]
  unfold cover
  linarith

lemma sum_packing_le {S : Finset N} {A : Finset (Finset N)} (hA : A ∈ packings S)
    {y : N → ℝ} (hy : ∀ i, 0 ≤ y i) : ∑ T ∈ A, ∑ i ∈ T, y i ≤ ∑ i ∈ S, y i := by
  rw [mem_packings] at hA
  have h := sum_biUnion (f := y) hA.2
  simp only [id_eq] at h
  rw [← h]
  exact sum_le_sum_of_subset_of_nonneg (biUnion_subset.2 hA.1) fun i _ _ => hy i

variable {v}

/-- With zero singletons and a nonempty core, passing to the superadditive cover changes neither
the imputations nor the dominance relation, hence not the stable sets or the core point. -/
theorem cover_spec (h0 : ZeroNormalised v) {c : N → ℝ} (hc : c ∈ core v) :
    ZeroNormalised (cover v) ∧ cover v univ = v univ ∧ imputations (cover v) = imputations v ∧
      c ∈ core (cover v) ∧ (∀ K, IsStable (cover v) K ↔ IsStable v K) := by
  have hc0 : ∀ i, 0 ≤ c i := fun i => h0 i ▸ hc.1.2 i
  have hle : ∀ S, cover v S ≤ ∑ i ∈ S, c i := by
    intro S
    refine sup'_le _ _ fun A hA => ?_
    exact le_trans (sum_le_sum fun T _ => hc.2 T) (sum_packing_le hA hc0)
  have hN : cover v univ = v univ :=
    le_antisymm (hc.1.1 ▸ hle univ) (le_cover v univ)
  have hz : ZeroNormalised (cover v) := fun i =>
    le_antisymm (sup'_le _ _ fun A hA => sum_nonpos fun T hT => by
      rcases subset_singleton_iff.1 ((mem_packings.1 hA).1 T hT) with rfl | rfl
      · simpa using hc.2 ∅
      · exact (h0 i).le) (h0 i ▸ le_cover v {i})
  have hI : imputations (cover v) = imputations v := by
    ext x
    simp only [imputations, Set.mem_setOf_eq, hN, hz _, h0 _]
  have hcore : c ∈ core (cover v) := ⟨hI ▸ hc.1, hle⟩
  have hdom : ∀ x ∈ imputations v, ∀ y ∈ imputations v,
      (Dominates (cover v) y x ↔ Dominates v y x) := by
    intro x hx y hy
    constructor
    · rintro ⟨S, hS, hbud, hlt⟩
      have hx0 : ∀ i, 0 ≤ x i := fun i => h0 i ▸ hx.2 i
      have hy0 : ∀ i, 0 ≤ y i := fun i => h0 i ▸ hy.2 i
      obtain ⟨A, hA, hAe⟩ := exists_cover v S
      by_contra hno
      have hblock : ∀ T ∈ A, T.Nonempty → v T < ∑ i ∈ T, y i := by
        intro T hT hne
        by_contra h
        exact hno ⟨T, hne, not_lt.1 h,
          fun i hi => hlt i ((mem_packings.1 hA).1 T hT hi)⟩
      have hSpos : 0 < ∑ i ∈ S, y i :=
        sum_pos (fun i hi => lt_of_le_of_lt (hx0 i) (hlt i hi)) hS
      have hv0 : v ∅ ≤ 0 := by
        have := le_trans (le_cover v ∅) (hle ∅)
        simpa using this
      have hall : ∀ T ∈ A, v T ≤ ∑ i ∈ T, y i := by
        intro T hT
        rcases T.eq_empty_or_nonempty with rfl | hne
        · simpa using hv0
        · exact (hblock T hT hne).le
      have h1 := sum_packing_le hA hy0
      by_cases hex : ∃ T ∈ A, T.Nonempty
      · obtain ⟨T, hT, hne⟩ := hex
        have h2 : ∑ T ∈ A, v T < ∑ T ∈ A, ∑ i ∈ T, y i :=
          sum_lt_sum hall ⟨T, hT, hblock T hT hne⟩
        linarith
      · have h2 : ∑ T ∈ A, v T ≤ 0 := by
          refine sum_nonpos fun T hT => ?_
          rcases T.eq_empty_or_nonempty with rfl | hne
          · exact hv0
          · exact absurd ⟨T, hT, hne⟩ hex
        linarith
    · rintro ⟨S, hS, hbud, hlt⟩
      exact ⟨S, hS, hbud.trans (le_cover v S), hlt⟩
  refine ⟨hz, hN, hI, hcore, fun K => ?_⟩
  unfold IsStable
  rw [hI]
  refine and_congr_right fun hK => forall₂_congr fun x hx => iff_congr Iff.rfl (not_congr ?_)
  exact exists_congr fun y => and_congr_right fun hy => hdom x hx y (hK hy)

end Cover

/-! ## Reusable tool 2: a cycle of three families excludes stable sets -/

theorem not_stable_of_three_cycle {α β : Type*} (dom : α → α → Prop) (I K : Set α)
    (hsub : K ⊆ I) (hstab : ∀ y ∈ I, (y ∈ K ↔ ¬ ∃ x ∈ K, dom x y))
    (E : ZMod 3 → ℝ → β → α) (Δ : Set β) (lt : β → β → Prop)
    (lt_trans' : ∀ p q r, lt p q → lt q r → lt p r)
    (A : ℝ → Prop) (V : ℝ → β → Prop)
    (hI : ∀ i a p, A a → p ∈ Δ → E i a p ∈ I)
    (hclass : ∀ i a p y, A a → p ∈ Δ → y ∈ K → dom y (E i a p) →
      ∃ b q, y = E (i + 1) b q ∧ lt p q ∧ V b q)
    (hsuff : ∀ i a p b q, A a → p ∈ Δ → lt p q → V b q → dom (E (i + 1) b q) (E i a p))
    (hV : ∀ b q, V b q → q ∈ Δ ∧ A b)
    (hroom : ∀ p ∈ Δ, ∃ b q, lt p q ∧ V b q)
    (hΔ : Δ.Nonempty) (hA : ∃ a, A a) : False := by
  have internal : ∀ x ∈ K, ∀ y ∈ K, ¬ dom x y := fun x hx y hy hd =>
    (hstab y (hsub hy)).1 hy ⟨x, hx, hd⟩
  have external : ∀ y ∈ I, y ∉ K → ∃ x ∈ K, dom x y := fun y hy hn =>
    not_not.1 fun hc => hn ((hstab y hy).2 hc)
  obtain ⟨i, a0, p0, ha0, hp0, hx0⟩ : ∃ i a0 p0, A a0 ∧ p0 ∈ Δ ∧ E i a0 p0 ∈ K := by
    obtain ⟨p, hp⟩ := hΔ
    obtain ⟨a, ha⟩ := hA
    by_cases h : E 0 a p ∈ K
    · exact ⟨0, a, p, ha, hp, h⟩
    · obtain ⟨y, hy, hd⟩ := external _ (hI 0 a p ha hp) h
      obtain ⟨b, q, rfl, _, hbq⟩ := hclass 0 a p y ha hp hy hd
      exact ⟨_, b, q, (hV b q hbq).2, (hV b q hbq).1, hy⟩
  have step2 : ∀ a p, A a → p ∈ Δ → lt p0 p → E i a p ∈ K := by
    intro a p ha hp hlt
    by_contra hn
    obtain ⟨y, hy, hd⟩ := external _ (hI i a p ha hp) hn
    obtain ⟨b, q, rfl, hpq, hbq⟩ := hclass i a p y ha hp hy hd
    exact internal _ hy _ hx0 (hsuff i a0 p0 b q ha0 hp0 (lt_trans' _ _ _ hlt hpq) hbq)
  have step3 : ∀ a p, A a → p ∈ Δ → lt p0 p → E (i - 1) a p ∉ K := by
    intro a p ha hp hlt hin
    obtain ⟨b, q, hpq, hbq⟩ := hroom p hp
    have h1 := step2 b q (hV b q hbq).2 (hV b q hbq).1 (lt_trans' _ _ _ hlt hpq)
    have h2 := hsuff (i - 1) a p b q ha hp hpq hbq
    rw [sub_add_cancel] at h2
    exact internal _ h1 _ hin h2
  have step4 : ∀ a p, A a → p ∈ Δ → lt p0 p → E (i + 1) a p ∈ K := by
    intro a p ha hp hlt
    by_contra hn
    obtain ⟨y, hy, hd⟩ := external _ (hI (i + 1) a p ha hp) hn
    obtain ⟨b, q, rfl, hpq, hbq⟩ := hclass (i + 1) a p y ha hp hy hd
    have h3 : ∀ j : ZMod 3, j + 1 + 1 = j - 1 := by decide
    rw [h3] at hy
    exact step3 b q (hV b q hbq).2 (hV b q hbq).1 (lt_trans' _ _ _ hlt hpq) hy
  obtain ⟨b, q, hpq, hbq⟩ := hroom p0 hp0
  have h1 := step4 b q (hV b q hbq).2 (hV b q hbq).1 hpq
  exact internal _ h1 _ hx0 (hsuff i a0 p0 b q ha0 hp0 hpq hbq)

/-! ## Doi's nine-player game

Players `1..9` of the paper are `0..8` here. -/

namespace Doi

/-- The worth table of the preprint. -/
def v : Finset (Fin 9) → ℝ := fun S =>
  if S = univ then 11
  else if S = {0, 1, 8} then 2
  else if S = {1, 8} then 1
  else if S = {2, 3} then 1
  else if S = {4, 5} then 4
  else if S = {6, 7} then 4
  else if S = {0, 1, 4, 6} then 4
  else if S = {0, 2, 4, 6} then 3
  else if S = {0, 4, 6, 8} then 2
  else if S = {1, 3, 4, 6} then 2
  else if S = {1, 2, 4, 6} then 3
  else 0

lemma v_univ : v univ = 11 := by simp [v]
lemma v_empty : v ∅ = 0 := by
  unfold v; repeat' rw [if_neg (by decide)]
lemma v_single (i : Fin 9) : v {i} = 0 := by
  unfold v
  repeat' rw [if_neg (by revert i; decide)]
lemma v129 : v {0, 1, 8} = 2 := by
  unfold v; rw [if_neg (by decide), if_pos rfl]
lemma v29 : v {1, 8} = 1 := by
  unfold v; iterate 2 rw [if_neg (by decide)]
  rw [if_pos rfl]
lemma v34 : v {2, 3} = 1 := by
  unfold v; iterate 3 rw [if_neg (by decide)]
  rw [if_pos rfl]
lemma v56 : v {4, 5} = 4 := by
  unfold v; iterate 4 rw [if_neg (by decide)]
  rw [if_pos rfl]
lemma v78 : v {6, 7} = 4 := by
  unfold v; iterate 5 rw [if_neg (by decide)]
  rw [if_pos rfl]
lemma v1257 : v {0, 1, 4, 6} = 4 := by
  unfold v; iterate 6 rw [if_neg (by decide)]
  rw [if_pos rfl]
lemma v1357 : v {0, 2, 4, 6} = 3 := by
  unfold v; iterate 7 rw [if_neg (by decide)]
  rw [if_pos rfl]
lemma v1579 : v {0, 4, 6, 8} = 2 := by
  unfold v; iterate 8 rw [if_neg (by decide)]
  rw [if_pos rfl]
lemma v2457 : v {1, 3, 4, 6} = 2 := by
  unfold v; iterate 9 rw [if_neg (by decide)]
  rw [if_pos rfl]
lemma v2357 : v {1, 2, 4, 6} = 3 := by
  unfold v; iterate 10 rw [if_neg (by decide)]
  rw [if_pos rfl]

lemma s2 (x : Fin 9 → ℝ) (a b : Fin 9) (h : a ≠ b) : ∑ i ∈ {a, b}, x i = x a + x b :=
  sum_pair h
lemma s129 (x : Fin 9 → ℝ) : ∑ i ∈ ({0, 1, 8} : Finset (Fin 9)), x i = x 0 + x 1 + x 8 := by
  rw [sum_insert (by decide), sum_pair (by decide), add_assoc]
lemma s4 (x : Fin 9 → ℝ) (a b c d : Fin 9) (h1 : a ∉ ({b, c, d} : Finset (Fin 9)))
    (h2 : b ∉ ({c, d} : Finset (Fin 9))) (h3 : c ≠ d) :
    ∑ i ∈ {a, b, c, d}, x i = x a + x b + x c + x d := by
  rw [sum_insert h1, sum_insert h2, sum_pair h3]; ring

lemma mem_I (x : Fin 9 → ℝ) : x ∈ imputations v ↔ ∑ i, x i = 11 ∧ ∀ i, 0 ≤ x i := by
  simp only [imputations, Set.mem_setOf_eq, v_univ, v_single]

/-- A coalition of positive worth other than `N` is one of the ten listed. -/
lemma listed (S : Finset (Fin 9)) :
    S = univ ∨ S = {0, 1, 8} ∨ S = {1, 8} ∨ S = {2, 3} ∨ S = {4, 5} ∨ S = {6, 7} ∨
      S = {0, 1, 4, 6} ∨ S = {0, 2, 4, 6} ∨ S = {0, 4, 6, 8} ∨ S = {1, 3, 4, 6} ∨
      S = {1, 2, 4, 6} ∨ v S = 0 := by
  refine (em _).imp_right fun h1 => ?_
  refine (em _).imp_right fun h2 => ?_
  refine (em _).imp_right fun h3 => ?_
  refine (em _).imp_right fun h4 => ?_
  refine (em _).imp_right fun h5 => ?_
  refine (em _).imp_right fun h6 => ?_
  refine (em _).imp_right fun h7 => ?_
  refine (em _).imp_right fun h8 => ?_
  refine (em _).imp_right fun h9 => ?_
  refine (em _).imp_right fun h10 => ?_
  refine (em _).imp_right fun h11 => ?_
  unfold v
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11]

lemma core_of (x : Fin 9 → ℝ) (hx : x ∈ imputations v)
    (c1 : 2 ≤ x 0 + x 1 + x 8) (c2 : 1 ≤ x 1 + x 8) (c3 : 1 ≤ x 2 + x 3)
    (c4 : 4 ≤ x 4 + x 5) (c5 : 4 ≤ x 6 + x 7) (c6 : 4 ≤ x 0 + x 1 + x 4 + x 6)
    (c7 : 3 ≤ x 0 + x 2 + x 4 + x 6) (c8 : 2 ≤ x 0 + x 4 + x 6 + x 8)
    (c9 : 2 ≤ x 1 + x 3 + x 4 + x 6) (c10 : 3 ≤ x 1 + x 2 + x 4 + x 6) : x ∈ core v := by
  refine ⟨hx, fun S => ?_⟩
  rcases listed S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · rw [hx.1]
  · rw [v129, s129]; exact c1
  · rw [v29, s2 _ _ _ (by decide)]; exact c2
  · rw [v34, s2 _ _ _ (by decide)]; exact c3
  · rw [v56, s2 _ _ _ (by decide)]; exact c4
  · rw [v78, s2 _ _ _ (by decide)]; exact c5
  · rw [v1257, s4 _ _ _ _ _ (by decide) (by decide) (by decide)]; exact c6
  · rw [v1357, s4 _ _ _ _ _ (by decide) (by decide) (by decide)]; exact c7
  · rw [v1579, s4 _ _ _ _ _ (by decide) (by decide) (by decide)]; exact c8
  · rw [v2457, s4 _ _ _ _ _ (by decide) (by decide) (by decide)]; exact c9
  · rw [v2357, s4 _ _ _ _ _ (by decide) (by decide) (by decide)]; exact c10
  · rw [h]; exact sum_nonneg fun i _ => ((mem_I x).1 hx).2 i

/-- The coordinates `X(p,q,r;t,u)` of the preprint. -/
def X (p q r t u : ℝ) : Fin 9 → ℝ := ![1 - p, 1 + p - q, 1 - r, r, t, 4 - t, u, 4 - u, q]

section
variable (p q r t u : ℝ)
@[simp] lemma X0 : X p q r t u 0 = 1 - p := rfl
@[simp] lemma X1 : X p q r t u 1 = 1 + p - q := rfl
@[simp] lemma X2 : X p q r t u 2 = 1 - r := rfl
@[simp] lemma X3 : X p q r t u 3 = r := rfl
@[simp] lemma X4 : X p q r t u 4 = t := rfl
@[simp] lemma X5 : X p q r t u 5 = 4 - t := rfl
@[simp] lemma X6 : X p q r t u 6 = u := rfl
@[simp] lemma X7 : X p q r t u 7 = 4 - u := rfl
@[simp] lemma X8 : X p q r t u 8 = q := rfl
end

structure Box (p q r t u : ℝ) : Prop where
  p0 : 0 ≤ p
  p1 : p ≤ 1
  q0 : 0 ≤ q
  q1 : q ≤ 1 + p
  r0 : 0 ≤ r
  r1 : r ≤ 1
  t0 : 0 ≤ t
  t1 : t ≤ 4
  u0 : 0 ≤ u
  u1 : u ≤ 4

lemma X_mem_I {p q r t u : ℝ} (h : Box p q r t u) : X p q r t u ∈ imputations v := by
  obtain ⟨p0, p1, q0, q1, r0, r1, t0, t1, u0, u1⟩ := h
  rw [mem_I]
  refine ⟨?_, fun i => ?_⟩
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    ring
  · fin_cases i <;> simp [X] <;> linarith

lemma X_core {p q r t u : ℝ} (h : Box p q r t u) (hz : 4 ≤ t + u) : X p q r t u ∈ core v := by
  have hI := X_mem_I h
  obtain ⟨p0, p1, q0, q1, r0, r1, t0, t1, u0, u1⟩ := h
  apply core_of _ hI <;> simp <;> linarith

/-- The set `H`. -/
def H : Set (Fin 9 → ℝ) :=
  {x | x ∈ imputations v ∧ x 0 + x 1 + x 8 = 2 ∧ 1 ≤ x 1 + x 8 ∧ x 2 + x 3 = 1 ∧
    x 4 + x 5 = 4 ∧ x 6 + x 7 = 4}

lemma X_H {p q r t u : ℝ} (h : Box p q r t u) : X p q r t u ∈ H := by
  refine ⟨X_mem_I h, ?_⟩
  have := h.p0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith

lemma H_repr {x : Fin 9 → ℝ} (hx : x ∈ H) :
    ∃ p q r t u, Box p q r t u ∧ x = X p q r t u := by
  obtain ⟨hI, h1, h2, h3, h4, h5⟩ := hx
  have n := ((mem_I x).1 hI).2
  refine ⟨1 - x 0, x 8, x 3, x 4, x 6, ?_, ?_⟩
  · constructor <;> linarith [n 0, n 1, n 2, n 3, n 4, n 5, n 6, n 7, n 8]
  · funext i
    fin_cases i <;> simp [X] <;> linarith

/-- A gain through a coalition. -/
lemma dom_via {x y : Fin 9 → ℝ} (S : Finset (Fin 9)) (hS : S.Nonempty)
    (hle : ∑ i ∈ S, y i ≤ v S) (h : ∀ i ∈ S, x i < y i) : Dominates v y x := ⟨S, hS, hle, h⟩

/-- **Lemma 1**: every imputation outside `H` is dominated by a core imputation. -/
lemma lemma1 {x : Fin 9 → ℝ} (hx : x ∈ imputations v) (hn : x ∉ H) :
    ∃ y ∈ core v, Dominates v y x := by
  have n := ((mem_I x).1 hx).2
  have hsum := ((mem_I x).1 hx).1
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hsum
  change x 0 + (x 1 + (x 2 + (x 3 + (x 4 + (x 5 + (x 6 + (x 7 + x 8))))))) = 11 at hsum
  have n0 := n 0; have n1 := n 1; have n2 := n 2; have n3 := n 3; have n4 := n 4
  have n5 := n 5; have n6 := n 6; have n7 := n 7; have n8 := n 8
  by_cases c34 : x 2 + x 3 < 1
  · set d := (1 - x 2 - x 3) / 2 with hd
    have hb : Box 0 0 (x 3 + d) 4 4 := by constructor <;> linarith
    refine ⟨_, X_core hb (by norm_num), dom_via {2, 3} (insert_nonempty _ _) ?_ ?_⟩
    · rw [v34, s2 _ _ _ (by decide)]; simp
    · intro i hi
      rcases mem_insert.1 hi with rfl | hi
      · simp; linarith
      · rw [mem_singleton.1 hi]; simp; linarith
  by_cases c56 : x 4 + x 5 < 4
  · set d := (4 - x 4 - x 5) / 2 with hd
    have hb : Box 0 0 0 (x 4 + d) 4 := by constructor <;> linarith
    refine ⟨_, X_core hb (by linarith), dom_via {4, 5} (insert_nonempty _ _) ?_ ?_⟩
    · rw [v56, s2 _ _ _ (by decide)]; simp
    · intro i hi
      rcases mem_insert.1 hi with rfl | hi
      · simp; linarith
      · rw [mem_singleton.1 hi]; simp; linarith
  by_cases c78 : x 6 + x 7 < 4
  · set d := (4 - x 6 - x 7) / 2 with hd
    have hb : Box 0 0 0 4 (x 6 + d) := by constructor <;> linarith
    refine ⟨_, X_core hb (by linarith), dom_via {6, 7} (insert_nonempty _ _) ?_ ?_⟩
    · rw [v78, s2 _ _ _ (by decide)]; simp
    · intro i hi
      rcases mem_insert.1 hi with rfl | hi
      · simp; linarith
      · rw [mem_singleton.1 hi]; simp; linarith
  by_cases c29 : x 1 + x 8 < 1
  · set d := (1 - x 1 - x 8) / 2 with hd
    have hb : Box 0 (x 8 + d) 0 4 4 := by constructor <;> linarith
    refine ⟨_, X_core hb (by norm_num), dom_via {1, 8} (insert_nonempty _ _) ?_ ?_⟩
    · rw [v29, s2 _ _ _ (by decide)]; simp
    · intro i hi
      rcases mem_insert.1 hi with rfl | hi
      · simp; linarith
      · rw [mem_singleton.1 hi]; simp; linarith
  rw [not_lt] at c34 c56 c78 c29
  have h129 : x 0 + x 1 + x 8 ≤ 2 := by linarith
  have hlt : x 0 + x 1 + x 8 < 2 := by
    refine lt_of_le_of_ne h129 fun he => hn ⟨hx, he, c29, ?_, ?_, ?_⟩ <;> linarith
  set d := (2 - x 0 - x 1 - x 8) / 3 with hd
  have hb : Box (1 - (x 0 + d)) (x 8 + d) 0 4 4 := by constructor <;> linarith
  refine ⟨_, X_core hb (by norm_num), dom_via {0, 1, 8} (insert_nonempty _ _) ?_ ?_⟩
  · rw [v129, s129]; simp; linarith
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> simp <;> linarith

/-- Inside `H` only the five coalitions containing players 5 and 7 can dominate. -/
lemma dom_H {x y : Fin 9 → ℝ} (hx : x ∈ H) (hy : y ∈ H) (hd : Dominates v y x) :
    (y 0 + y 1 + y 4 + y 6 ≤ 4 ∧ x 0 < y 0 ∧ x 1 < y 1 ∧ x 4 < y 4 ∧ x 6 < y 6) ∨
    (y 0 + y 2 + y 4 + y 6 ≤ 3 ∧ x 0 < y 0 ∧ x 2 < y 2 ∧ x 4 < y 4 ∧ x 6 < y 6) ∨
    (y 0 + y 4 + y 6 + y 8 ≤ 2 ∧ x 0 < y 0 ∧ x 8 < y 8 ∧ x 4 < y 4 ∧ x 6 < y 6) ∨
    (y 1 + y 3 + y 4 + y 6 ≤ 2 ∧ x 1 < y 1 ∧ x 3 < y 3 ∧ x 4 < y 4 ∧ x 6 < y 6) ∨
    (y 1 + y 2 + y 4 + y 6 ≤ 3 ∧ x 1 < y 1 ∧ x 2 < y 2 ∧ x 4 < y 4 ∧ x 6 < y 6) := by
  obtain ⟨S, hS, hle, hlt⟩ := hd
  obtain ⟨hxI, hx1, hx2, hx3, hx4, hx5⟩ := hx
  obtain ⟨hyI, hy1, hy2, hy3, hy4, hy5⟩ := hy
  have hgt : ∑ i ∈ S, x i < ∑ i ∈ S, y i := sum_lt_sum_of_nonempty hS hlt
  rcases listed S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · rw [hxI.1, hyI.1] at hgt; exact absurd hgt (lt_irrefl _)
  · rw [s129, s129, hx1, hy1] at hgt; exact absurd hgt (lt_irrefl _)
  · rw [v29, s2 _ _ _ (by decide)] at hle
    rw [s2 _ _ _ (by decide), s2 _ _ _ (by decide)] at hgt
    linarith
  · rw [s2 _ _ _ (by decide), s2 _ _ _ (by decide), hx3, hy3] at hgt
    exact absurd hgt (lt_irrefl _)
  · rw [s2 _ _ _ (by decide), s2 _ _ _ (by decide), hx4, hy4] at hgt
    exact absurd hgt (lt_irrefl _)
  · rw [s2 _ _ _ (by decide), s2 _ _ _ (by decide), hx5, hy5] at hgt
    exact absurd hgt (lt_irrefl _)
  · rw [v1257, s4 _ _ _ _ _ (by decide) (by decide) (by decide)] at hle
    exact Or.inl ⟨hle, hlt _ (by decide), hlt _ (by decide), hlt _ (by decide),
      hlt _ (by decide)⟩
  · rw [v1357, s4 _ _ _ _ _ (by decide) (by decide) (by decide)] at hle
    exact Or.inr (Or.inl ⟨hle, hlt _ (by decide), hlt _ (by decide), hlt _ (by decide),
      hlt _ (by decide)⟩)
  · rw [v1579, s4 _ _ _ _ _ (by decide) (by decide) (by decide)] at hle
    exact Or.inr (Or.inr (Or.inl ⟨hle, hlt _ (by decide), hlt _ (by decide),
      hlt _ (by decide), hlt _ (by decide)⟩))
  · rw [v2457, s4 _ _ _ _ _ (by decide) (by decide) (by decide)] at hle
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hle, hlt _ (by decide), hlt _ (by decide),
      hlt _ (by decide), hlt _ (by decide)⟩)))
  · rw [v2357, s4 _ _ _ _ _ (by decide) (by decide) (by decide)] at hle
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hle, hlt _ (by decide), hlt _ (by decide),
      hlt _ (by decide), hlt _ (by decide)⟩)))
  · rw [h] at hle
    have h0 : 0 ≤ ∑ i ∈ S, x i := sum_nonneg fun i _ => ((mem_I x).1 hxI).2 i
    linarith

/-- The two boundary families `B₂`, `B₃`. -/
def B : Set (Fin 9 → ℝ) :=
  {x | ∃ d t u : ℝ, 0 ≤ d ∧ d ≤ 1 ∧ 0 ≤ t ∧ 0 ≤ u ∧ t + u = 1 + d ∧
    (x = X 0 d 0 t u ∨ x = X 0 0 d t u)}

lemma B_box {d t u : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hz : t + u = 1 + d) : Box 0 d 0 t u ∧ Box 0 0 d t u := by
  constructor <;> constructor <;> linarith

lemma B_H {x : Fin 9 → ℝ} (hx : x ∈ B) : x ∈ H := by
  obtain ⟨d, t, u, h0, h1, ht, hu, hz, rfl | rfl⟩ := hx
  · exact X_H (B_box h0 h1 ht hu hz).1
  · exact X_H (B_box h0 h1 ht hu hz).2

/-- **Lemma 2**: no point of `H` dominates a point of `B`. -/
lemma lemma2 {x y : Fin 9 → ℝ} (hx : x ∈ B) (hy : y ∈ H) : ¬ Dominates v y x := by
  intro hd
  have h := dom_H (B_H hx) hy hd
  obtain ⟨P, Q, R, t', u', hb, rfl⟩ := H_repr hy
  obtain ⟨p0, p1, q0, q1, r0, r1, t0, t1, u0, u1⟩ := hb
  obtain ⟨d, t, u, d0, d1, ht, hu, hz, rfl | rfl⟩ := hx <;>
    (simp only [X0, X1, X2, X3, X4, X6, X8] at h
     rcases h with ⟨b, a1, a2, a3, a4⟩ | ⟨b, a1, a2, a3, a4⟩ | ⟨b, a1, a2, a3, a4⟩ |
       ⟨b, a1, a2, a3, a4⟩ | ⟨b, a1, a2, a3, a4⟩ <;> linarith)

/-- **Lemma 3**: three exclusions. -/
lemma lemma3 {p q r t u : ℝ} (hb : Box p q r t u)
    (hc : (0 < p ∧ 0 < q ∧ t + u < 2) ∨ (p = 0 ∧ 0 < q ∧ 0 < r ∧ t + u < 1 + q) ∨
      (0 < p ∧ 0 < r ∧ t + u < 1 + r)) :
    ∃ w, (w ∈ core v ∨ w ∈ B) ∧ Dominates v w (X p q r t u) := by
  obtain ⟨p0, p1, q0, q1, r0, r1, t0, t1, u0, u1⟩ := hb
  rcases hc with ⟨hp, hq, hz⟩ | ⟨hp, hq, hr, hz⟩ | ⟨hp, hr, hz⟩
  · obtain ⟨e, e0, ep, eq, e1⟩ : ∃ e : ℝ, 0 < e ∧ e < p ∧ 2 * e < q ∧ e < 1 := by
      have hm : 0 < min p (min (q / 2) 1) := lt_min hp (lt_min (by linarith) one_pos)
      have h1 := min_le_left p (min (q / 2) 1)
      have h2 := le_trans (min_le_right p (min (q / 2) 1)) (min_le_left _ _)
      have h3 := le_trans (min_le_right p (min (q / 2) 1)) (min_le_right _ _)
      exact ⟨min p (min (q / 2) 1) / 2, by linarith, by linarith, by linarith, by linarith⟩
    set g := (2 + e - (t + u)) / 2 with hg
    have hw : Box (p - e) e 0 (t + g) (u + g) := by constructor <;> linarith
    refine ⟨X (p - e) e 0 (t + g) (u + g), Or.inl ?_,
      dom_via {0, 1, 4, 6} (insert_nonempty _ _) ?_ ?_⟩
    · apply core_of _ (X_mem_I hw) <;> simp <;> linarith
    · rw [v1257, s4 _ _ _ _ _ (by decide) (by decide) (by decide)]; simp; linarith
    · intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> simp <;> linarith
  · have hq1 : q ≤ 1 := by linarith
    obtain ⟨d, d0, dz, dq⟩ : ∃ d : ℝ, 0 < d ∧ t + u - 1 < d ∧ d < q := by
      have hm : max 0 (t + u - 1) < q := max_lt hq (by linarith)
      have h1 := le_max_left 0 (t + u - 1)
      have h2 := le_max_right 0 (t + u - 1)
      exact ⟨(max 0 (t + u - 1) + q) / 2, by linarith, by linarith, by linarith⟩
    set g := (1 + d - (t + u)) / 2 with hg
    have d1 : d ≤ 1 := by linarith
    have ht' : 0 ≤ t + g := by linarith
    have hu' : 0 ≤ u + g := by linarith
    have hz' : (t + g) + (u + g) = 1 + d := by linarith
    refine ⟨X 0 d 0 (t + g) (u + g),
      Or.inr ⟨d, _, _, d0.le, d1, ht', hu', hz', Or.inl rfl⟩,
      dom_via {1, 2, 4, 6} (insert_nonempty _ _) ?_ ?_⟩
    · rw [v2357, s4 _ _ _ _ _ (by decide) (by decide) (by decide)]; simp; linarith
    · intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> simp <;> linarith
  · obtain ⟨d, d0, dz, dr⟩ : ∃ d : ℝ, 0 < d ∧ t + u - 1 < d ∧ d < r := by
      have hm : max 0 (t + u - 1) < r := max_lt hr (by linarith)
      have h1 := le_max_left 0 (t + u - 1)
      have h2 := le_max_right 0 (t + u - 1)
      exact ⟨(max 0 (t + u - 1) + r) / 2, by linarith, by linarith, by linarith⟩
    set g := (1 + d - (t + u)) / 2 with hg
    have d1 : d ≤ 1 := by linarith
    have ht' : 0 ≤ t + g := by linarith
    have hu' : 0 ≤ u + g := by linarith
    have hz' : (t + g) + (u + g) = 1 + d := by linarith
    refine ⟨X 0 0 d (t + g) (u + g),
      Or.inr ⟨d, _, _, d0.le, d1, ht', hu', hz', Or.inr rfl⟩,
      dom_via {0, 2, 4, 6} (insert_nonempty _ _) ?_ ?_⟩
    · rw [v1357, s4 _ _ _ _ _ (by decide) (by decide) (by decide)]; simp; linarith
    · intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> simp <;> linarith

/-- The three families `E₁, E₂, E₃`, indexed by `ZMod 3`. -/
def E (i : ZMod 3) (a : ℝ) (s : ℝ × ℝ) : Fin 9 → ℝ :=
  ![X a 0 0 s.1 s.2, X 0 a 0 s.1 s.2, X 0 0 a s.1 s.2] i

def Δ : Set (ℝ × ℝ) := {s | 0 ≤ s.1 ∧ 0 ≤ s.2 ∧ s.1 + s.2 < 1}

lemma E0 (a : ℝ) (s : ℝ × ℝ) : E 0 a s = X a 0 0 s.1 s.2 := rfl
lemma E1 (a : ℝ) (s : ℝ × ℝ) : E 1 a s = X 0 a 0 s.1 s.2 := rfl
lemma E2 (a : ℝ) (s : ℝ × ℝ) : E 2 a s = X 0 0 a s.1 s.2 := rfl

lemma three_cases (i : ZMod 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

lemma E_H (i : ZMod 3) {a : ℝ} {s : ℝ × ℝ} (ha : 0 < a ∧ a ≤ 1) (hs : s ∈ Δ) : E i a s ∈ H := by
  obtain ⟨a0, a1⟩ := ha
  obtain ⟨s1, s2, s3⟩ := hs
  rcases three_cases i with rfl | rfl | rfl
  · rw [E0]; apply X_H; constructor <;> linarith
  · rw [E1]; apply X_H; constructor <;> linarith
  · rw [E2]; apply X_H; constructor <;> linarith

/-- **Lemma 4, sufficiency.** -/
lemma lemma4_suff (i : ZMod 3) {a b : ℝ} {s s' : ℝ × ℝ} (ha : 0 < a ∧ a ≤ 1)
    (h1 : s.1 < s'.1) (h2 : s.2 < s'.2) (hb : 0 < b) (hb' : b ≤ 1 - s'.1 - s'.2) :
    Dominates v (E (i + 1) b s') (E i a s) := by
  obtain ⟨a0, a1⟩ := ha
  rcases three_cases i with rfl | rfl | rfl
  · rw [show (0 : ZMod 3) + 1 = 1 by decide, E0, E1]
    refine dom_via {0, 4, 6, 8} (insert_nonempty _ _) ?_ ?_
    · rw [v1579, s4 _ _ _ _ _ (by decide) (by decide) (by decide)]; simp; linarith
    · intro j hj
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> simp <;> linarith
  · rw [show (1 : ZMod 3) + 1 = 2 by decide, E1, E2]
    refine dom_via {1, 3, 4, 6} (insert_nonempty _ _) ?_ ?_
    · rw [v2457, s4 _ _ _ _ _ (by decide) (by decide) (by decide)]; simp; linarith
    · intro j hj
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> simp <;> linarith
  · rw [show (2 : ZMod 3) + 1 = 0 by decide, E2, E0]
    refine dom_via {1, 2, 4, 6} (insert_nonempty _ _) ?_ ?_
    · rw [v2357, s4 _ _ _ _ _ (by decide) (by decide) (by decide)]; simp; linarith
    · intro j hj
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> simp <;> linarith

/-- **Lemma 4, necessity.** -/
lemma lemma4_nec (i : ZMod 3) {a : ℝ} {s : ℝ × ℝ} (ha : 0 < a ∧ a ≤ 1) (hs : s ∈ Δ)
    {y : Fin 9 → ℝ} (hyH : y ∈ H) (hyD : ∀ w, w ∈ core v ∨ w ∈ B → ¬ Dominates v w y)
    (hd : Dominates v y (E i a s)) :
    ∃ b s', y = E (i + 1) b s' ∧ (s.1 < s'.1 ∧ s.2 < s'.2) ∧
      (s'.1 ∈ Set.Ici (0 : ℝ) ∧ 0 ≤ s'.2 ∧ 0 < b ∧ b ≤ 1 - s'.1 - s'.2) := by
  have h := dom_H (E_H i ha hs) hyH hd
  obtain ⟨P, Q, R, t', u', hb, rfl⟩ := H_repr hyH
  have ex : ¬ ((0 < P ∧ 0 < Q ∧ t' + u' < 2) ∨ (P = 0 ∧ 0 < Q ∧ 0 < R ∧ t' + u' < 1 + Q) ∨
      (0 < P ∧ 0 < R ∧ t' + u' < 1 + R)) := fun hc => by
    obtain ⟨w, hw, hwd⟩ := lemma3 hb hc
    exact hyD w hw hwd
  rw [not_or, not_or] at ex
  obtain ⟨exa, exb, exc⟩ := ex
  obtain ⟨p0, p1, q0, q1, r0, r1, t0, t1, u0, u1⟩ := hb
  obtain ⟨a0, a1⟩ := ha
  obtain ⟨s1, s2, s3⟩ := hs
  -- coalition 1579: only for `i = 0`
  have key1579 : ∀ s1' s2' : ℝ, 0 ≤ s1' → 0 ≤ s2' → P ≤ 1 →
      (1 - P) + t' + u' + Q ≤ 2 → 0 < Q → s1' < t' → s2' < u' →
      P = 0 ∧ R = 0 ∧ Q ≤ 1 - t' - u' := by
    intro s1' s2' _ _ _ hbud hQ _ _
    have hP : P = 0 := by
      rcases p0.lt_or_eq with hP | hP
      · exact absurd ⟨hP, hQ, by linarith⟩ exa
      · exact hP.symm
    have hR : R = 0 := by
      rcases r0.lt_or_eq with hR | hR
      · exact absurd ⟨hP, hQ, hR, by linarith⟩ exb
      · exact hR.symm
    exact ⟨hP, hR, by linarith⟩
  have key2457 : (1 + P - Q) + R + t' + u' ≤ 2 → 0 < 1 + P - Q → 0 < R →
      0 < t' + u' → P = 0 ∧ Q = 0 ∧ R ≤ 1 - t' - u' := by
    intro hbud h2 hR _
    have hz : t' + u' < 2 := by linarith
    have hP : P = 0 := by
      rcases p0.lt_or_eq with hP | hP
      · have hQ : Q = 0 := by
          rcases q0.lt_or_eq with hQ | hQ
          · exact absurd ⟨hP, hQ, hz⟩ exa
          · exact hQ.symm
        exact absurd ⟨hP, hR, by linarith⟩ exc
      · exact hP.symm
    have hQ : Q = 0 := by
      rcases q0.lt_or_eq with hQ | hQ
      · exact absurd ⟨hP, hQ, hR, by linarith⟩ exb
      · exact hQ.symm
    exact ⟨hP, hQ, by linarith⟩
  have key2357 : (1 + P - Q) + (1 - R) + t' + u' ≤ 3 → 1 < 1 + P - Q →
      Q = 0 ∧ R = 0 ∧ 0 < P ∧ P ≤ 1 - t' - u' := by
    intro hbud h2
    have hP : 0 < P := by linarith
    have hz : t' + u' < 2 := by linarith
    have hQ : Q = 0 := by
      rcases q0.lt_or_eq with hQ | hQ
      · exact absurd ⟨hP, hQ, hz⟩ exa
      · exact hQ.symm
    have hR : R = 0 := by
      rcases r0.lt_or_eq with hR | hR
      · exact absurd ⟨hP, hR, by linarith⟩ exc
      · exact hR.symm
    exact ⟨hQ, hR, hP, by linarith⟩
  rcases three_cases i with rfl | rfl | rfl
  · simp only [E0, X0, X1, X2, X3, X4, X6, X8] at h
    rcases h with ⟨b, a1', a2, a3, a4⟩ | ⟨b, a1', a2, a3, a4⟩ | ⟨b, a1', a2, a3, a4⟩ |
      ⟨b, a1', a2, a3, a4⟩ | ⟨b, a1', a2, a3, a4⟩
    · linarith
    · linarith
    · obtain ⟨hP, hR, hQ⟩ := key1579 s.1 s.2 s1 s2 p1 (by linarith) a2 a3 a4
      refine ⟨Q, (t', u'), ?_, ⟨a3, a4⟩, t0, u0, a2, hQ⟩
      rw [show (0 : ZMod 3) + 1 = 1 by decide, E1, hP, hR]
    · obtain ⟨_, hQ, _⟩ := key2457 b (by linarith) a2 (by linarith)
      linarith
    · linarith
  · simp only [E1, X0, X1, X2, X3, X4, X6, X8] at h
    rcases h with ⟨b, a1', a2, a3, a4⟩ | ⟨b, a1', a2, a3, a4⟩ | ⟨b, a1', a2, a3, a4⟩ |
      ⟨b, a1', a2, a3, a4⟩ | ⟨b, a1', a2, a3, a4⟩
    · linarith
    · linarith
    · linarith
    · obtain ⟨hP, hQ, hR⟩ := key2457 b (by linarith) a2 (by linarith)
      refine ⟨R, (t', u'), ?_, ⟨a3, a4⟩, t0, u0, a2, hR⟩
      rw [show (1 : ZMod 3) + 1 = 2 by decide, E2, hP, hQ]
    · linarith
  · simp only [E2, X0, X1, X2, X3, X4, X6, X8] at h
    rcases h with ⟨b, a1', a2, a3, a4⟩ | ⟨b, a1', a2, a3, a4⟩ | ⟨b, a1', a2, a3, a4⟩ |
      ⟨b, a1', a2, a3, a4⟩ | ⟨b, a1', a2, a3, a4⟩
    · linarith
    · linarith
    · linarith
    · obtain ⟨_, hQ, _⟩ := key2457 b (by linarith) (by linarith) (by linarith)
      linarith
    · obtain ⟨hQ, hR, hP, hP'⟩ := key2357 b (by linarith)
      refine ⟨P, (t', u'), ?_, ⟨a3, a4⟩, t0, u0, hP, hP'⟩
      rw [show (2 : ZMod 3) + 1 = 0 by decide, E0, hQ, hR]

/-- The nine-player game of the preprint (before taking the cover) has no stable set. -/
theorem no_stable (K : Set (Fin 9 → ℝ)) : ¬ IsStable v K := by
  intro hK
  have hCK : core v ⊆ K := core_subset_stable hK
  have hKH : K ⊆ H := by
    intro x hx
    by_contra hn
    obtain ⟨y, hy, hd⟩ := lemma1 (hK.1 hx) hn
    exact hK.internal (hCK hy) hx hd
  have hBK : B ⊆ K := by
    intro x hx
    by_contra hn
    obtain ⟨y, hy, hd⟩ := hK.external (B_H hx).1 hn
    exact lemma2 hx (hKH hy) hd
  have hD : ∀ y ∈ K, ∀ w, w ∈ core v ∨ w ∈ B → ¬ Dominates v w y := by
    intro y hy w hw hd
    exact hK.internal (hw.elim (fun h => hCK h) (fun h => hBK h)) hy hd
  refine not_stable_of_three_cycle (β := ℝ × ℝ) (Dominates v) (imputations v) K hK.1 hK.2
    E Δ (fun s s' => s.1 < s'.1 ∧ s.2 < s'.2)
    (fun p q r h h' => ⟨h.1.trans h'.1, h.2.trans h'.2⟩)
    (fun a => 0 < a ∧ a ≤ 1)
    (fun b s => s.1 ∈ Set.Ici (0 : ℝ) ∧ 0 ≤ s.2 ∧ 0 < b ∧ b ≤ 1 - s.1 - s.2)
    (fun i a p ha hp => (E_H i ha hp).1)
    (fun i a p y ha hp hy hd => lemma4_nec i ha hp (hKH hy) (hD y hy) hd)
    (fun i a p b q ha _ hpq hbq => lemma4_suff i ha hpq.1 hpq.2 hbq.2.2.1 hbq.2.2.2)
    ?_ ?_ ⟨(0, 0), by simp [Δ]⟩ ⟨1, one_pos, le_rfl⟩
  · rintro b q ⟨h1, h2, h3, h4⟩
    rw [Set.mem_Ici] at h1
    exact ⟨⟨h1, h2, by linarith⟩, h3, by linarith⟩
  · rintro ⟨t, u⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    set d := (1 - t - u) / 4 with hd
    refine ⟨2 * d, (t + d, u + d), ⟨by simp; linarith, by simp; linarith⟩,
      by simp; linarith, by simp; linarith, by linarith, by simp; linarith⟩

lemma corePoint : X 0 0 0 4 4 ∈ core v :=
  X_core (by constructor <;> norm_num) (by norm_num)

/-- **Doi's theorem**: the superadditive cover of the table is a superadditive nine-player game
with zero singletons, grand worth `11`, a nonempty core and no stable set. -/
theorem doi :
    cover v ∅ = 0 ∧ Superadditive (cover v) ∧ ZeroNormalised (cover v) ∧ cover v univ = 11 ∧
      (core (cover v)).Nonempty ∧ ∀ K, ¬ IsStable (cover v) K := by
  obtain ⟨hz, hN, _, hc, hst⟩ := cover_spec (v := v) v_single corePoint
  refine ⟨?_, cover_superadditive v v_empty, hz, by rw [hN, v_univ], ⟨_, hc⟩,
    fun K h => no_stable K ((hst K).1 h)⟩
  have h : packings (∅ : Finset (Fin 9)) = {∅, {∅}} := by
    ext A
    rw [mem_packings]
    simp only [mem_insert, mem_singleton, subset_empty]
    constructor
    · rintro ⟨h, _⟩
      rcases A.eq_empty_or_nonempty with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr (eq_singleton_iff_nonempty_unique_mem.2 ⟨hne, h⟩)
    · rintro (rfl | rfl) <;> simp
  refine le_antisymm (sup'_le _ _ fun A hA => ?_) (by simpa [v_empty] using le_cover v ∅)
  rw [h, mem_insert, mem_singleton] at hA
  rcases hA with rfl | rfl <;> simp [v_empty]

end Doi

end VNM

#print axioms VNM.core_eq_empty_of_essential_constantSum
#print axioms VNM.stable_extend
#print axioms VNM.stable_restrict
#print axioms VNM.deletion_iff
#print axioms VNM.solvable_of_restrict
#print axioms VNM.stable_of_minimal_fullWorth
#print axioms VNM.solvable_of_simple_constantSum
#print axioms VNM.csExt_superadditive
#print axioms VNM.csExt_constantSum
#print axioms VNM.csExt_zeroNormalised
#print axioms VNM.not_every_iff_counterexample
#print axioms VNM.three_stable
#print axioms VNM.three_core_empty
#print axioms VNM.cover_spec
#print axioms VNM.cover_superadditive
#print axioms VNM.not_stable_of_three_cycle
#print axioms VNM.Doi.no_stable
#print axioms VNM.Doi.doi
