import Mathlib

/-!
# Formalisation of Lemmas 0, 1, 2 and the m = 3, 4, n = 2 Corollary
for Panda, Pramanik, and Saxena (arXiv:2507.00913v3)

This file formalises:
- The model of strict linear orders, adjacent swaps, top-connected components (TCC),
  minimal richness, connected with distinct neighbours (CDN), unanimity,
  local strategy-proofness, tops-onlyness, and L-tops-onlyness for n = 2 voters,
  matching Definitions 2, 3, 6, 7, 8, and 9 of arXiv:2507.00913v3.
- The adjacent-swap rule (`adj_swap_rule`).
- Lemma 0 (`lemma0_top_entry_left`, `lemma0_top_entry_right`): Top-entry barrier.
- Lemma 1 (`lemma1_edge_component`): Edge-component theorem.
- Lemma 2 (`lemma2_two_path`): Two-path / four-cycle theorem.
- Corollary for m = 3, n = 2 (`corollary_m3_n2`).
- Corollary for m = 4, n = 2 (`corollary_m4_n2`).

Source proof: `swarm6/panda-pramanik/REPORT.md`.
-/

namespace PandaPramanik

section Model

variable {A : Type*} {m : ℕ}

/-- A strict linear order over `A` with `m` alternatives, given as a bijection
from ranks `0, 1, ..., m - 1` to `A`. -/
abbrev Pref (A : Type*) (m : ℕ) := Fin m ≃ A

/-- The top-ranked alternative `r_1(P)`. -/
def top (hm : 0 < m) (P : Pref A m) : A := P ⟨0, hm⟩

/-- The second-ranked alternative `r_2(P)`. -/
def second (hm : 1 < m) (P : Pref A m) : A := P ⟨1, hm⟩

/-- `x` is strictly preferred to `y` under `P`. -/
def prefers (P : Pref A m) (x y : A) : Prop := P.symm x < P.symm y

/-- `U` and `V` differ by swapping consecutively ranked alternatives `(x, y)`
with `x` immediately above `y` in `U` and `y` immediately above `x` in `V`. -/
def adjSwap (U V : Pref A m) (x y : A) : Prop :=
  ∃ (k : ℕ) (hk : k + 1 < m),
    U ⟨k, Nat.lt_of_succ_lt hk⟩ = x ∧
    U ⟨k + 1, hk⟩ = y ∧
    V = (Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩).trans U

/-- Two strict linear orders are adjacent (`U ~ V`) if they differ by a single
swap of two consecutively ranked alternatives. -/
def Adj (U V : Pref A m) : Prop := ∃ x y, adjSwap U V x y

lemma adjSwap_symm {U V : Pref A m} {x y : A} (h : adjSwap U V x y) :
    adjSwap V U y x := by
  rcases h with ⟨k, hk, hUx, hUy, hV⟩
  refine ⟨k, hk, ?_, ?_, ?_⟩
  · subst hV; simp [hUy]
  · subst hV; simp [hUx]
  · subst hV; ext i; simp [Equiv.swap_apply_self]

lemma Adj_symm {U V : Pref A m} (h : Adj U V) : Adj V U := by
  rcases h with ⟨x, y, hxy⟩
  exact ⟨y, x, adjSwap_symm hxy⟩

lemma adjSwap_ne {U V : Pref A m} {x y : A} (h : adjSwap U V x y) : x ≠ y := by
  rcases h with ⟨k, hk, hUx, hUy, _⟩
  intro heq
  have : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin m) = ⟨k + 1, hk⟩ :=
    U.injective (hUx.trans (heq.trans hUy.symm))
  simp [Fin.ext_iff] at this

lemma adjSwap_top_eq_not_mem {hm : 0 < m} {U V : Pref A m} {x y : A}
    (h : adjSwap U V x y) (ht : top hm U = top hm V) :
    top hm U ≠ x ∧ top hm U ≠ y := by
  rcases h with ⟨k, hk, hUx, hUy, hV⟩
  have hkpos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    have hV0 : V ⟨0, hm⟩ = U ⟨1, hk⟩ := by
      subst hV; simp
    have : (⟨0, hm⟩ : Fin m) = ⟨1, hk⟩ :=
      U.injective (ht.trans hV0)
    simp [Fin.ext_iff] at this
  constructor
  · intro heq
    have : (⟨0, hm⟩ : Fin m) = ⟨k, Nat.lt_of_succ_lt hk⟩ :=
      U.injective (heq.trans hUx.symm)
    have : 0 = k := congrArg Fin.val this
    omega
  · intro heq
    have : (⟨0, hm⟩ : Fin m) = ⟨k + 1, hk⟩ :=
      U.injective (heq.trans hUy.symm)
    have : 0 = k + 1 := congrArg Fin.val this
    omega

lemma adjSwap_top_ne {hm : 0 < m} {U V : Pref A m} {x y : A}
    (h : adjSwap U V x y) (ht : top hm U ≠ top hm V) :
    x = top hm U ∧ y = top hm V := by
  rcases h with ⟨k, hk, hUx, hUy, hV⟩
  have hk0 : k = 0 := by
    by_contra hne
    have h0k : (⟨0, hm⟩ : Fin m) ≠ ⟨k, Nat.lt_of_succ_lt hk⟩ := by
      intro heq; apply hne; exact (congrArg Fin.val heq).symm
    have h0k1 : (⟨0, hm⟩ : Fin m) ≠ ⟨k + 1, hk⟩ := by
      intro heq; have hval : 0 = k + 1 := congrArg Fin.val heq; omega
    have hV0 : V ⟨0, hm⟩ = U ⟨0, hm⟩ := by
      subst hV
      simp [Equiv.swap_apply_of_ne_of_ne h0k h0k1]
    exact ht hV0.symm
  subst hk0
  refine ⟨hUx.symm, ?_⟩
  subst hV
  simp [top, hUy]

lemma adjSwap_second_eq_top {hm : 1 < m} {U V : Pref A m}
    (h : Adj U V) (ht : top (by omega) U ≠ top (by omega) V) :
    second hm U = top (by omega) V := by
  rcases h with ⟨x, y, hxy⟩
  have ⟨hx, hy⟩ := adjSwap_top_ne (hm := by omega) hxy ht
  rcases hxy with ⟨k, hk, hUx, hUy, hV⟩
  have hk0 : k = 0 := by
    by_contra hne
    have h0k : (⟨0, by omega⟩ : Fin m) ≠ ⟨k, Nat.lt_of_succ_lt hk⟩ := by
      intro heq; apply hne; exact (congrArg Fin.val heq).symm
    have h0k1 : (⟨0, by omega⟩ : Fin m) ≠ ⟨k + 1, hk⟩ := by
      intro heq; have hval : 0 = k + 1 := congrArg Fin.val heq; omega
    have hV0 : V ⟨0, by omega⟩ = U ⟨0, by omega⟩ := by
      subst hV; simp [Equiv.swap_apply_of_ne_of_ne h0k h0k1]
    exact ht hV0.symm
  subst hk0
  change U ⟨1, hm⟩ = top (by omega) V
  exact hUy.trans hy

/-- A preference domain `D` over `A` (with `|A| = m`). -/
abbrev Domain (A : Type*) (m : ℕ) := Set (Pref A m)

/-- Same-top adjacency inside `D` with top alternative `a`. -/
def SameTopAdj (D : Domain A m) (hm : 0 < m) (a : A) (U V : Pref A m) : Prop :=
  U ∈ D ∧ V ∈ D ∧ top hm U = a ∧ top hm V = a ∧ Adj U V

/-- Top-connected component (closure) `D^{TCC}(P₀)` of `P₀` in `D` (Definition 7). -/
def TCC (D : Domain A m) (hm : 0 < m) (P₀ : Pref A m) : Set (Pref A m) :=
  {Q | Q ∈ D ∧ top hm Q = top hm P₀ ∧ Relation.ReflTransGen (SameTopAdj D hm (top hm P₀)) P₀ Q}

/-- Predicate stating that `C` is a top-connected component of `D` with top `a`. -/
def IsTCC (D : Domain A m) (hm : 0 < m) (a : A) (C : Set (Pref A m)) : Prop :=
  ∃ P₀ ∈ D, top hm P₀ = a ∧ C = TCC D hm P₀

lemma IsTCC.mem_domain {D : Domain A m} {hm : 0 < m} {a : A} {C : Set (Pref A m)}
    (hC : IsTCC D hm a C) {P : Pref A m} (hP : P ∈ C) : P ∈ D := by
  rcases hC with ⟨P₀, _, _, rfl⟩
  exact hP.1

lemma IsTCC.top_eq {D : Domain A m} {hm : 0 < m} {a : A} {C : Set (Pref A m)}
    (hC : IsTCC D hm a C) {P : Pref A m} (hP : P ∈ C) : top hm P = a := by
  rcases hC with ⟨P₀, _, rfl, rfl⟩
  exact hP.2.1

lemma IsTCC.nonempty {D : Domain A m} {hm : 0 < m} {a : A} {C : Set (Pref A m)}
    (hC : IsTCC D hm a C) : C.Nonempty := by
  rcases hC with ⟨P₀, hP₀, _, rfl⟩
  exact ⟨P₀, hP₀, rfl, Relation.ReflTransGen.refl⟩

lemma sameTopAdj_symm {D : Domain A m} {hm : 0 < m} {a : A} {U V : Pref A m}
    (h : SameTopAdj D hm a U V) : SameTopAdj D hm a V U :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, Adj_symm h.2.2.2.2⟩

private lemma reflTransGen_symm {α : Type*} {r : α → α → Prop}
    (hsym : ∀ {x y}, r x y → r y x) {x y : α}
    (h : Relation.ReflTransGen r x y) : Relation.ReflTransGen r y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single (hsym hstep)).trans ih

lemma IsTCC.connected {D : Domain A m} {hm : 0 < m} {a : A} {C : Set (Pref A m)}
    (hC : IsTCC D hm a C) {U V : Pref A m} (hU : U ∈ C) (hV : V ∈ C) :
    Relation.ReflTransGen (fun X Y => X ∈ C ∧ Y ∈ C ∧ Adj X Y) U V := by
  rcases hC with ⟨P₀, _, _, rfl⟩
  have hsym : Relation.ReflTransGen (SameTopAdj D hm (top hm P₀)) U P₀ :=
    reflTransGen_symm (fun h => sameTopAdj_symm h) hU.2.2
  have hpath : Relation.ReflTransGen (SameTopAdj D hm (top hm P₀)) U V :=
    hsym.trans hV.2.2
  have hlift : ∀ {X Y}, Relation.ReflTransGen (SameTopAdj D hm (top hm P₀)) X Y →
      X ∈ TCC D hm P₀ →
      Relation.ReflTransGen (fun X Y => X ∈ TCC D hm P₀ ∧ Y ∈ TCC D hm P₀ ∧ Adj X Y) X Y := by
    intro X Y hXY hX
    induction hXY with
    | refl => exact Relation.ReflTransGen.refl
    | @tail W Z hXW hstep ih =>
      have hP0W : Relation.ReflTransGen (SameTopAdj D hm (top hm P₀)) P₀ W :=
        hX.2.2.trans hXW
      have hW_mem : W ∈ TCC D hm P₀ := ⟨hstep.1, hstep.2.2.1, hP0W⟩
      have hZ_mem : Z ∈ TCC D hm P₀ :=
        ⟨hstep.2.1, hstep.2.2.2.1, hP0W.tail hstep⟩
      exact ih.tail ⟨hW_mem, hZ_mem, hstep.2.2.2.2⟩
  exact hlift hpath hU

lemma IsTCC.closed_sameTopAdj {D : Domain A m} {hm : 0 < m} {a : A} {C : Set (Pref A m)}
    (hC : IsTCC D hm a C) {U V : Pref A m} (hU : U ∈ C) (hV : V ∈ D)
    (ht : top hm V = a) (hadj : Adj U V) : V ∈ C := by
  rcases hC with ⟨P₀, _, rfl, rfl⟩
  exact ⟨hV, ht, hU.2.2.tail ⟨hU.1, hV, hU.2.1, ht, hadj⟩⟩

/-- Minimal richness (Definition 6 of arXiv:2507.00913v3). -/
def MinimallyRich (D : Domain A m) (hm : 0 < m) : Prop :=
  ∀ a : A, ∃ P ∈ D, top hm P = a

/-- Connected with distinct neighbours (Definition 7 of arXiv:2507.00913v3). -/
structure CDN (D : Domain A m) (hm : 0 < m) : Prop where
  connected : ∀ U ∈ D, ∀ V ∈ D,
    Relation.ReflTransGen (fun X Y => X ∈ D ∧ Y ∈ D ∧ Adj X Y) U V
  distinct_neighbours : ∀ P ∈ D,
    ∃ Q₁ ∈ TCC D hm P, ∃ R₁ ∈ D, ∃ Q₂ ∈ TCC D hm P, ∃ R₂ ∈ D,
      Adj Q₁ R₁ ∧ Adj Q₂ R₂ ∧
      top hm R₁ ≠ top hm P ∧ top hm R₂ ≠ top hm P ∧
      top hm R₁ ≠ top hm R₂

/-- Unanimity for a 2-voter social choice function (Definition 2). -/
def Unanimous (D : Domain A m) (hm : 0 < m) (f : Pref A m → Pref A m → A) : Prop :=
  ∀ (a : A) (P₁ P₂ : Pref A m), P₁ ∈ D → P₂ ∈ D →
    top hm P₁ = a → top hm P₂ = a → f P₁ P₂ = a

/-- Local strategy-proofness for a 2-voter social choice function (Definition 3). -/
def LocallySP (D : Domain A m) (f : Pref A m → Pref A m → A) : Prop :=
  (∀ U V P₂, U ∈ D → V ∈ D → P₂ ∈ D → Adj U V → ¬ prefers U (f V P₂) (f U P₂)) ∧
  (∀ P₁ U V, P₁ ∈ D → U ∈ D → V ∈ D → Adj U V → ¬ prefers U (f P₁ V) (f P₁ U))

/-- Tops-onlyness for a 2-voter social choice function (Definition 8). -/
def TopsOnly (D : Domain A m) (hm : 0 < m) (f : Pref A m → Pref A m → A) : Prop :=
  ∀ P₁ P₂ P₁' P₂', P₁ ∈ D → P₂ ∈ D → P₁' ∈ D → P₂' ∈ D →
    top hm P₁ = top hm P₁' → top hm P₂ = top hm P₂' → f P₁ P₂ = f P₁' P₂'

/-- L-tops-onlyness for `n = 2` voters (Definition 9). -/
def LTopsOnly2 (D : Domain A m) (hm : 0 < m) : Prop :=
  ∀ f : Pref A m → Pref A m → A, Unanimous D hm f → LocallySP D f → TopsOnly D hm f

end Model

section SwapRule

variable {A : Type*} {m : ℕ}

/-- Exact adjacent-swap rule: if `U ~ V` swaps consecutively ranked `(x, y)`
with `x >_U y` and `y >_V x`, and `f(U) ≥_U f(V)` and `f(V) ≥_V f(U)`,
then either `f(U) = f(V)` or `(f(U), f(V)) = (x, y)`. -/
lemma adj_swap_rule {U V : Pref A m} {x y a b : A}
    (hswap : adjSwap U V x y)
    (h1 : ¬ prefers U b a) (h2 : ¬ prefers V a b) :
    a = b ∨ (a = x ∧ b = y) := by
  by_cases hab : a = b
  · exact Or.inl hab
  · right
    rcases hswap with ⟨k, hk, hUx, hUy, hV⟩
    simp only [prefers, not_lt] at h1 h2
    have hUa_lt : U.symm a < U.symm b :=
      lt_of_le_of_ne h1 (fun h => hab (U.symm.injective h))
    have hVb_lt : V.symm b < V.symm a :=
      lt_of_le_of_ne h2 (fun h => hab (V.symm.injective h).symm)
    have hVsymm : ∀ z : A, V.symm z = Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ (U.symm z) := by
      intro z
      subst hV
      simp [Equiv.symm_swap]
    rw [hVsymm b, hVsymm a] at hVb_lt
    have hUa_val : (U.symm a).val = k := by
      by_contra hne
      by_cases h1k : (U.symm a).val = k + 1
      · have hUa_eq : U.symm a = ⟨k + 1, hk⟩ := Fin.ext h1k
        have hVb_eq : Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ (U.symm a) = ⟨k, Nat.lt_of_succ_lt hk⟩ := by
          rw [hUa_eq]; simp
        rw [hVb_eq] at hVb_lt
        have hbne1 : U.symm b ≠ ⟨k, Nat.lt_of_succ_lt hk⟩ := by
          intro hb; rw [hb, hUa_eq] at hUa_lt
          exact Nat.lt_irrefl _ (lt_trans hUa_lt (by simp))
        have hbne2 : U.symm b ≠ ⟨k + 1, hk⟩ := by
          intro hb; rw [hb, hUa_eq] at hUa_lt; exact lt_irrefl _ hUa_lt
        rw [Equiv.swap_apply_of_ne_of_ne hbne1 hbne2] at hVb_lt
        have : (U.symm b).val < k := hVb_lt
        have : k + 1 < (U.symm b).val := h1k ▸ hUa_lt
        omega
      · have hane1 : U.symm a ≠ ⟨k, Nat.lt_of_succ_lt hk⟩ := by
          intro ha; exact hne (congrArg Fin.val ha)
        have hane2 : U.symm a ≠ ⟨k + 1, hk⟩ := by
          intro ha; exact h1k (congrArg Fin.val ha)
        rw [Equiv.swap_apply_of_ne_of_ne hane1 hane2] at hVb_lt
        by_cases hb1 : U.symm b = ⟨k, Nat.lt_of_succ_lt hk⟩
        · rw [hb1] at hVb_lt hUa_lt; simp at hVb_lt
          have : (U.symm a).val < k := hUa_lt
          have : k + 1 < (U.symm a).val := hVb_lt
          omega
        · by_cases hb2 : U.symm b = ⟨k + 1, hk⟩
          · rw [hb2] at hVb_lt hUa_lt; simp at hVb_lt
            have : (U.symm a).val < k + 1 := hUa_lt
            have : k < (U.symm a).val := hVb_lt
            omega
          · rw [Equiv.swap_apply_of_ne_of_ne hb1 hb2] at hVb_lt
            exact lt_asymm hUa_lt hVb_lt
    have hUb_val : (U.symm b).val = k + 1 := by
      have hUa_eq : U.symm a = ⟨k, Nat.lt_of_succ_lt hk⟩ := Fin.ext hUa_val
      rw [hUa_eq] at hVb_lt hUa_lt; simp at hVb_lt
      by_contra hne
      have hbne1 : U.symm b ≠ ⟨k, Nat.lt_of_succ_lt hk⟩ := by
        intro hb; rw [hb] at hUa_lt; exact lt_irrefl _ hUa_lt
      have hbne2 : U.symm b ≠ ⟨k + 1, hk⟩ := by
        intro hb; exact hne (congrArg Fin.val hb)
      rw [Equiv.swap_apply_of_ne_of_ne hbne1 hbne2] at hVb_lt
      have : (U.symm b).val < k + 1 := hVb_lt
      have : k < (U.symm b).val := hUa_lt
      omega
    constructor
    · have : U (U.symm a) = U ⟨k, Nat.lt_of_succ_lt hk⟩ :=
        congrArg U (Fin.ext hUa_val)
      simpa [hUx] using this
    · have : U (U.symm b) = U ⟨k + 1, hk⟩ :=
        congrArg U (Fin.ext hUb_val)
      simpa [hUy] using this

lemma adj_swap_preserve_other {U V : Pref A m} {x y a b z : A}
    (hswap : adjSwap U V x y)
    (h1 : ¬ prefers U b a) (h2 : ¬ prefers V a b)
    (hzx : z ≠ x) (hzy : z ≠ y) :
    a = z ↔ b = z := by
  rcases adj_swap_rule hswap h1 h2 with rfl | ⟨rfl, rfl⟩
  · rfl
  · constructor
    · intro h; exact absurd h.symm hzx
    · intro h; exact absurd h.symm hzy

end SwapRule

section Lemmas012

variable {A : Type*} {m : ℕ} {hm : 0 < m}
variable {D : Domain A m} {f : Pref A m → Pref A m → A}

/-- Helper: value invariance for voter 1 along a single adjacent step in `C`. -/
lemma lsp_left_eq_iff (hL : LocallySP D f) {U V P₂ : Pref A m}
    (hU : U ∈ D) (hV : V ∈ D) (hP₂ : P₂ ∈ D) (hadj : Adj U V)
    {z : A} (ht : top hm U = top hm V) (hz : z = top hm U) :
    f U P₂ = z ↔ f V P₂ = z := by
  rcases hadj with ⟨x, y, hxy⟩
  have ⟨hx, hy⟩ := adjSwap_top_eq_not_mem hxy ht
  subst hz
  exact adj_swap_preserve_other hxy
    (hL.1 U V P₂ hU hV hP₂ ⟨x, y, hxy⟩)
    (hL.1 V U P₂ hV hU hP₂ (Adj_symm ⟨x, y, hxy⟩))
    hx hy

/-- Helper: value invariance for voter 2 along a single adjacent step in `C`. -/
lemma lsp_right_eq_iff (hL : LocallySP D f) {P₁ U V : Pref A m}
    (hP₁ : P₁ ∈ D) (hU : U ∈ D) (hV : V ∈ D) (hadj : Adj U V)
    {z : A} (ht : top hm U = top hm V) (hz : z = top hm U) :
    f P₁ U = z ↔ f P₁ V = z := by
  rcases hadj with ⟨x, y, hxy⟩
  have ⟨hx, hy⟩ := adjSwap_top_eq_not_mem hxy ht
  subst hz
  exact adj_swap_preserve_other hxy
    (hL.2 P₁ U V hP₁ hU hV ⟨x, y, hxy⟩)
    (hL.2 P₁ V U hP₁ hV hU (Adj_symm ⟨x, y, hxy⟩))
    hx hy

/-- **Lemma 0 (Top-entry barrier), voter 1.**
For any TCC `C_a` of top `a`, any `P₂ ∈ D`, and any `P₁, P₁' ∈ C_a`,
`f(P₁, P₂) = a ↔ f(P₁', P₂) = a`. -/
theorem lemma0_top_entry_left (hL : LocallySP D f) {a : A} {C_a : Set (Pref A m)}
    (hCa : IsTCC D hm a C_a) {P₁ P₁' P₂ : Pref A m}
    (hP₁ : P₁ ∈ C_a) (hP₁' : P₁' ∈ C_a) (hP₂ : P₂ ∈ D) :
    f P₁ P₂ = a ↔ f P₁' P₂ = a := by
  have hpath := hCa.connected hP₁ hP₁'
  induction hpath with
  | refl => rfl
  | @tail U V _ hstep ih =>
    have hstep_iff := lsp_left_eq_iff (hm := hm) hL
      (hCa.mem_domain hstep.1) (hCa.mem_domain hstep.2.1) hP₂ hstep.2.2
      (z := a) ((hCa.top_eq hstep.1).trans (hCa.top_eq hstep.2.1).symm)
      (hCa.top_eq hstep.1).symm
    exact (ih hstep.1).trans hstep_iff

/-- **Lemma 0 (Top-entry barrier), voter 2.**
For any TCC `C_b` of top `b`, any `P₁ ∈ D`, and any `P₂, P₂' ∈ C_b`,
`f(P₁, P₂) = b ↔ f(P₁, P₂') = b`. -/
theorem lemma0_top_entry_right (hL : LocallySP D f) {b : A} {C_b : Set (Pref A m)}
    (hCb : IsTCC D hm b C_b) {P₁ P₂ P₂' : Pref A m}
    (hP₁ : P₁ ∈ D) (hP₂ : P₂ ∈ C_b) (hP₂' : P₂' ∈ C_b) :
    f P₁ P₂ = b ↔ f P₁ P₂' = b := by
  have hpath := hCb.connected hP₂ hP₂'
  induction hpath with
  | refl => rfl
  | @tail U V _ hstep ih =>
    have hstep_iff := lsp_right_eq_iff (hm := hm) hL
      hP₁ (hCb.mem_domain hstep.1) (hCb.mem_domain hstep.2.1) hstep.2.2
      (z := b) ((hCb.top_eq hstep.1).trans (hCb.top_eq hstep.2.1).symm)
      (hCb.top_eq hstep.1).symm
    exact (ih hstep.1).trans hstep_iff

/-- Along an edge `U ~ V` in `C_b` (with top `b`), if `f(P₁, U) ∈ {a, b}`, then
`f(P₁, U) = f(P₁, V)`. -/
private lemma right_const_on_tcc_mem_pair (hL : LocallySP D f) {a b : A} (hab : a ≠ b)
    {C_b : Set (Pref A m)} (hCb : IsTCC D hm b C_b) {P₁ : Pref A m} (hP₁ : P₁ ∈ D)
    (hmem : ∀ Q₂ ∈ C_b, f P₁ Q₂ = a ∨ f P₁ Q₂ = b)
    {Q₂ Q₂' : Pref A m} (hQ₂ : Q₂ ∈ C_b) (hQ₂' : Q₂' ∈ C_b) :
    f P₁ Q₂ = f P₁ Q₂' := by
  have hpath := hCb.connected hQ₂ hQ₂'
  induction hpath with
  | refl => rfl
  | @tail U V _ hstep ih =>
    have hb_iff := lsp_right_eq_iff (hm := hm) hL
      hP₁ (hCb.mem_domain hstep.1) (hCb.mem_domain hstep.2.1) hstep.2.2
      (z := b) ((hCb.top_eq hstep.1).trans (hCb.top_eq hstep.2.1).symm)
      (hCb.top_eq hstep.1).symm
    have hUV : f P₁ U = f P₁ V := by
      rcases hmem U hstep.1 with hUa | hUb <;> rcases hmem V hstep.2.1 with hVa | hVb
      · exact hUa.trans hVa.symm
      · exact absurd (hUa.symm.trans (hb_iff.mpr hVb)) hab
      · exact absurd (hVa.symm.trans (hb_iff.mp hUb)) hab
      · exact hUb.trans hVb.symm
    exact (ih hstep.1).trans hUV

/-- Symmetric helper for voter 1 along `C_a`. -/
private lemma left_const_on_tcc_mem_pair (hL : LocallySP D f) {a b : A} (hab : a ≠ b)
    {C_a : Set (Pref A m)} (hCa : IsTCC D hm a C_a) {P₂ : Pref A m} (hP₂ : P₂ ∈ D)
    (hmem : ∀ Q₁ ∈ C_a, f Q₁ P₂ = a ∨ f Q₁ P₂ = b)
    {Q₁ Q₁' : Pref A m} (hQ₁ : Q₁ ∈ C_a) (hQ₁' : Q₁' ∈ C_a) :
    f Q₁ P₂ = f Q₁' P₂ := by
  have hpath := hCa.connected hQ₁ hQ₁'
  induction hpath with
  | refl => rfl
  | @tail U V _ hstep ih =>
    have ha_iff := lsp_left_eq_iff (hm := hm) hL
      (hCa.mem_domain hstep.1) (hCa.mem_domain hstep.2.1) hP₂ hstep.2.2
      (z := a) ((hCa.top_eq hstep.1).trans (hCa.top_eq hstep.2.1).symm)
      (hCa.top_eq hstep.1).symm
    have hUV : f U P₂ = f V P₂ := by
      rcases hmem U hstep.1 with hUa | hUb <;> rcases hmem V hstep.2.1 with hVa | hVb
      · exact hUa.trans hVa.symm
      · exact absurd ((ha_iff.mp hUa).symm.trans hVb) hab
      · exact absurd ((ha_iff.mpr hVa).symm.trans hUb) hab
      · exact hUb.trans hVb.symm
    exact (ih hstep.1).trans hUV

/-- **Lemma 1 (Edge-component theorem).**
If `C_a` (top `a`) and `C_b` (top `b`, `a ≠ b`) are TCCs of `D` connected by an edge
`Q₁ ~ R₁` with `Q₁ ∈ C_a` and `R₁ ∈ C_b`, then `f` is constant on `C_a × C_b`
with value in `{a, b}`. -/
theorem lemma1_edge_component (hU : Unanimous D hm f) (hL : LocallySP D f)
    {a b : A} (hab : a ≠ b) {C_a C_b : Set (Pref A m)}
    (hCa : IsTCC D hm a C_a) (hCb : IsTCC D hm b C_b)
    {Q₁ R₁ : Pref A m} (hQ₁ : Q₁ ∈ C_a) (hR₁ : R₁ ∈ C_b) (hadj : Adj Q₁ R₁) :
    ∃ v, (v = a ∨ v = b) ∧ ∀ P₁ ∈ C_a, ∀ P₂ ∈ C_b, f P₁ P₂ = v := by
  rcases hadj with ⟨x, y, hxy⟩
  have ⟨hx, hy⟩ := adjSwap_top_ne (hm := hm) hxy
    ((hCa.top_eq hQ₁).symm ▸ (hCb.top_eq hR₁).symm ▸ hab)
  have hx_a : x = a := hx.trans (hCa.top_eq hQ₁)
  have hy_b : y = b := hy.trans (hCb.top_eq hR₁)
  rw [hx_a, hy_b] at hxy
  -- For every Q₂ ∈ C_b, f(Q₁, Q₂) ∈ {a, b}.
  have hQ₁_mem : ∀ Q₂ ∈ C_b, f Q₁ Q₂ = a ∨ f Q₁ Q₂ = b := by
    intro Q₂ hQ₂
    have hfR : f R₁ Q₂ = b :=
      hU b R₁ Q₂ (hCb.mem_domain hR₁) (hCb.mem_domain hQ₂) (hCb.top_eq hR₁) (hCb.top_eq hQ₂)
    have hrule := adj_swap_rule hxy
      (hL.1 Q₁ R₁ Q₂ (hCa.mem_domain hQ₁) (hCb.mem_domain hR₁) (hCb.mem_domain hQ₂) ⟨a, b, hxy⟩)
      (hL.1 R₁ Q₁ Q₂ (hCb.mem_domain hR₁) (hCa.mem_domain hQ₁) (hCb.mem_domain hQ₂) (Adj_symm ⟨a, b, hxy⟩))
    rcases hrule with heq | ⟨ha, _⟩
    · exact Or.inr (heq.trans hfR)
    · exact Or.inl ha
  rcases hQ₁_mem R₁ hR₁ with hQR_a | hQR_b
  · refine ⟨a, Or.inl rfl, ?_⟩
    intro P₁ hP₁ P₂ hP₂
    have hQ₁P₂ : f Q₁ P₂ = a :=
      (right_const_on_tcc_mem_pair (hm := hm) hL hab hCb (hCa.mem_domain hQ₁) hQ₁_mem hP₂ hR₁).trans hQR_a
    exact (lemma0_top_entry_left (hm := hm) hL hCa hP₁ hQ₁ (hCb.mem_domain hP₂)).mpr hQ₁P₂
  · refine ⟨b, Or.inr rfl, ?_⟩
    -- Symmetrically, for every P₁ ∈ C_a, f(P₁, R₁) ∈ {a, b}.
    have hR₁_mem : ∀ P₁ ∈ C_a, f P₁ R₁ = a ∨ f P₁ R₁ = b := by
      intro P₁ hP₁
      have hfQ : f P₁ Q₁ = a :=
        hU a P₁ Q₁ (hCa.mem_domain hP₁) (hCa.mem_domain hQ₁) (hCa.top_eq hP₁) (hCa.top_eq hQ₁)
      have hrule := adj_swap_rule (adjSwap_symm hxy)
        (hL.2 P₁ R₁ Q₁ (hCa.mem_domain hP₁) (hCb.mem_domain hR₁) (hCa.mem_domain hQ₁) (Adj_symm ⟨a, b, hxy⟩))
        (hL.2 P₁ Q₁ R₁ (hCa.mem_domain hP₁) (hCa.mem_domain hQ₁) (hCb.mem_domain hR₁) ⟨a, b, hxy⟩)
      rcases hrule with heq | ⟨hb, _⟩
      · exact Or.inl (heq.trans hfQ)
      · exact Or.inr hb
    intro P₁ hP₁ P₂ hP₂
    have hP₁R₁ : f P₁ R₁ = b :=
      (left_const_on_tcc_mem_pair (hm := hm) hL hab hCa (hCb.mem_domain hR₁) hR₁_mem hP₁ hQ₁).trans hQR_b
    exact (lemma0_top_entry_right (hm := hm) hL hCb (hCa.mem_domain hP₁) hP₂ hR₁).mpr hP₁R₁

/-- Helper for Lemma 2: if along every edge of `C`, `f(Q, ·)` preserves membership in `S`
unless the edge swaps `{a, b}`, and `f(Q', ·)` preserves it unless the edge swaps `{a, d}`,
with `b ≠ d`, then membership in `S` is constant across `C`. -/
private lemma unique_swap_dichotomy_right (hL : LocallySP D f)
    {a b d : A} (hbd : b ≠ d)
    {C_a C_c : Set (Pref A m)} {c : A}
    (hCa : IsTCC D hm a C_a) (hCc : IsTCC D hm c C_c)
    {Q₁ Q₁' : Pref A m} (hQ₁ : Q₁ ∈ C_a) (hQ₁' : Q₁' ∈ C_a)
    (hmem₁ : ∀ P₂ ∈ C_c, f Q₁ P₂ = a ∨ f Q₁ P₂ = b)
    (hmem₂ : ∀ P₂ ∈ C_c, f Q₁' P₂ = a ∨ f Q₁' P₂ = d)
    {P₂ P₂' : Pref A m} (hP₂ : P₂ ∈ C_c) (hP₂' : P₂' ∈ C_c) :
    f Q₁ P₂ = a ↔ f Q₁ P₂' = a := by
  have hpath := hCc.connected hP₂ hP₂'
  induction hpath with
  | refl => rfl
  | @tail U V _ hstep ih =>
    have hstep_iff : f Q₁ U = a ↔ f Q₁ V = a := by
      have hL0U := lemma0_top_entry_left (hm := hm) hL hCa hQ₁ hQ₁' (hCc.mem_domain hstep.1)
      have hL0V := lemma0_top_entry_left (hm := hm) hL hCa hQ₁ hQ₁' (hCc.mem_domain hstep.2.1)
      rcases hstep.2.2 with ⟨x, y, hxy⟩
      constructor
      · intro hUa
        by_contra hVa
        have hVb : f Q₁ V = b := (hmem₁ V hstep.2.1).resolve_left hVa
        have hU'a : f Q₁' U = a := hL0U.mp hUa
        have hV'a : f Q₁' V ≠ a := mt hL0V.mpr hVa
        have hV'd : f Q₁' V = d := (hmem₂ V hstep.2.1).resolve_left hV'a
        have hr1 := adj_swap_rule hxy
          (hL.2 Q₁ U V (hCa.mem_domain hQ₁) (hCc.mem_domain hstep.1) (hCc.mem_domain hstep.2.1) ⟨x, y, hxy⟩)
          (hL.2 Q₁ V U (hCa.mem_domain hQ₁) (hCc.mem_domain hstep.2.1) (hCc.mem_domain hstep.1) (Adj_symm ⟨x, y, hxy⟩))
        have hr2 := adj_swap_rule hxy
          (hL.2 Q₁' U V (hCa.mem_domain hQ₁') (hCc.mem_domain hstep.1) (hCc.mem_domain hstep.2.1) ⟨x, y, hxy⟩)
          (hL.2 Q₁' V U (hCa.mem_domain hQ₁') (hCc.mem_domain hstep.2.1) (hCc.mem_domain hstep.1) (Adj_symm ⟨x, y, hxy⟩))
        have hby : b = y := by
          rcases hr1 with heq | ⟨_, hy⟩
          · exact absurd (heq.symm.trans hUa) (by intro h; exact hVa (hVb.symm ▸ h))
          · exact hVb.symm.trans hy
        have hdy : d = y := by
          rcases hr2 with heq | ⟨_, hy⟩
          · exact absurd (heq.symm.trans hU'a) (by intro h; exact hV'a (hV'd.symm ▸ h))
          · exact hV'd.symm.trans hy
        exact hbd (hby.trans hdy.symm)
      · intro hVa
        by_contra hUa
        have hUb : f Q₁ U = b := (hmem₁ U hstep.1).resolve_left hUa
        have hV'a : f Q₁' V = a := hL0V.mp hVa
        have hU'a : f Q₁' U ≠ a := mt hL0U.mpr hUa
        have hU'd : f Q₁' U = d := (hmem₂ U hstep.1).resolve_left hU'a
        have hr1 := adj_swap_rule hxy
          (hL.2 Q₁ U V (hCa.mem_domain hQ₁) (hCc.mem_domain hstep.1) (hCc.mem_domain hstep.2.1) ⟨x, y, hxy⟩)
          (hL.2 Q₁ V U (hCa.mem_domain hQ₁) (hCc.mem_domain hstep.2.1) (hCc.mem_domain hstep.1) (Adj_symm ⟨x, y, hxy⟩))
        have hr2 := adj_swap_rule hxy
          (hL.2 Q₁' U V (hCa.mem_domain hQ₁') (hCc.mem_domain hstep.1) (hCc.mem_domain hstep.2.1) ⟨x, y, hxy⟩)
          (hL.2 Q₁' V U (hCa.mem_domain hQ₁') (hCc.mem_domain hstep.2.1) (hCc.mem_domain hstep.1) (Adj_symm ⟨x, y, hxy⟩))
        have hbx : b = x := by
          rcases hr1 with heq | ⟨hx, _⟩
          · exact absurd (heq.trans hVa) (by intro h; exact hUa (hUb.symm ▸ h))
          · exact hUb.symm.trans hx
        have hdx : d = x := by
          rcases hr2 with heq | ⟨hx, _⟩
          · exact absurd (heq.trans hV'a) (by intro h; exact hU'a (hU'd.symm ▸ h))
          · exact hU'd.symm.trans hx
        exact hbd (hbx.trans hdx.symm)
    exact (ih hstep.1).trans hstep_iff

/-- Symmetric helper for Lemma 2 (voter 1). -/
private lemma unique_swap_dichotomy_left (hL : LocallySP D f)
    {c b d : A} (hbd : b ≠ d)
    {C_a C_c : Set (Pref A m)} {a : A}
    (hCa : IsTCC D hm a C_a) (hCc : IsTCC D hm c C_c)
    {S₂ S₂' : Pref A m} (hS₂ : S₂ ∈ C_c) (hS₂' : S₂' ∈ C_c)
    (hmem₁ : ∀ P₁ ∈ C_a, f P₁ S₂ = b ∨ f P₁ S₂ = c)
    (hmem₂ : ∀ P₁ ∈ C_a, f P₁ S₂' = d ∨ f P₁ S₂' = c)
    {P₁ P₁' : Pref A m} (hP₁ : P₁ ∈ C_a) (hP₁' : P₁' ∈ C_a) :
    f P₁ S₂ = c ↔ f P₁' S₂ = c := by
  have hpath := hCa.connected hP₁ hP₁'
  induction hpath with
  | refl => rfl
  | @tail U V _ hstep ih =>
    have hstep_iff : f U S₂ = c ↔ f V S₂ = c := by
      have hL0U := lemma0_top_entry_right (hm := hm) hL hCc (hCa.mem_domain hstep.1) hS₂ hS₂'
      have hL0V := lemma0_top_entry_right (hm := hm) hL hCc (hCa.mem_domain hstep.2.1) hS₂ hS₂'
      rcases hstep.2.2 with ⟨x, y, hxy⟩
      constructor
      · intro hUc
        by_contra hVc
        have hVb : f V S₂ = b := (hmem₁ V hstep.2.1).resolve_right hVc
        have hU'c : f U S₂' = c := hL0U.mp hUc
        have hV'c : f V S₂' ≠ c := mt hL0V.mpr hVc
        have hV'd : f V S₂' = d := (hmem₂ V hstep.2.1).resolve_right hV'c
        have hr1 := adj_swap_rule hxy
          (hL.1 U V S₂ (hCa.mem_domain hstep.1) (hCa.mem_domain hstep.2.1) (hCc.mem_domain hS₂) ⟨x, y, hxy⟩)
          (hL.1 V U S₂ (hCa.mem_domain hstep.2.1) (hCa.mem_domain hstep.1) (hCc.mem_domain hS₂) (Adj_symm ⟨x, y, hxy⟩))
        have hr2 := adj_swap_rule hxy
          (hL.1 U V S₂' (hCa.mem_domain hstep.1) (hCa.mem_domain hstep.2.1) (hCc.mem_domain hS₂') ⟨x, y, hxy⟩)
          (hL.1 V U S₂' (hCa.mem_domain hstep.2.1) (hCa.mem_domain hstep.1) (hCc.mem_domain hS₂') (Adj_symm ⟨x, y, hxy⟩))
        have hby : b = y := by
          rcases hr1 with heq | ⟨_, hy⟩
          · exact absurd (heq.symm.trans hUc) (by intro h; exact hVc (hVb.symm ▸ h))
          · exact hVb.symm.trans hy
        have hdy : d = y := by
          rcases hr2 with heq | ⟨_, hy⟩
          · exact absurd (heq.symm.trans hU'c) (by intro h; exact hV'c (hV'd.symm ▸ h))
          · exact hV'd.symm.trans hy
        exact hbd (hby.trans hdy.symm)
      · intro hVc
        by_contra hUc
        have hUb : f U S₂ = b := (hmem₁ U hstep.1).resolve_right hUc
        have hV'c : f V S₂' = c := hL0V.mp hVc
        have hU'c : f U S₂' ≠ c := mt hL0U.mpr hUc
        have hU'd : f U S₂' = d := (hmem₂ U hstep.1).resolve_right hU'c
        have hr1 := adj_swap_rule hxy
          (hL.1 U V S₂ (hCa.mem_domain hstep.1) (hCa.mem_domain hstep.2.1) (hCc.mem_domain hS₂) ⟨x, y, hxy⟩)
          (hL.1 V U S₂ (hCa.mem_domain hstep.2.1) (hCa.mem_domain hstep.1) (hCc.mem_domain hS₂) (Adj_symm ⟨x, y, hxy⟩))
        have hr2 := adj_swap_rule hxy
          (hL.1 U V S₂' (hCa.mem_domain hstep.1) (hCa.mem_domain hstep.2.1) (hCc.mem_domain hS₂') ⟨x, y, hxy⟩)
          (hL.1 V U S₂' (hCa.mem_domain hstep.2.1) (hCa.mem_domain hstep.1) (hCc.mem_domain hS₂') (Adj_symm ⟨x, y, hxy⟩))
        have hbx : b = x := by
          rcases hr1 with heq | ⟨hx, _⟩
          · exact absurd (heq.trans hVc) (by intro h; exact hUc (hUb.symm ▸ h))
          · exact hUb.symm.trans hx
        have hdx : d = x := by
          rcases hr2 with heq | ⟨hx, _⟩
          · exact absurd (heq.trans hV'c) (by intro h; exact hU'c (hU'd.symm ▸ h))
          · exact hU'd.symm.trans hx
        exact hbd (hbx.trans hdx.symm)
    exact (ih hstep.1).trans hstep_iff

/-- **Lemma 2 (Two-path / four-cycle theorem).**
If `C_a, C_b, C_c, C_d` are four TCCs with pairwise distinct tops `a, b, c, d`
such that `C_a` has edges to both `C_b` and `C_d`, and `C_c` has edges to both
`C_b` and `C_d`, then `f` is constant on `C_a × C_c` with value in `{a, c}`. -/
theorem lemma2_two_path (hU : Unanimous D hm f) (hL : LocallySP D f)
    {a b c d : A}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {C_a C_b C_c C_d : Set (Pref A m)}
    (hCa : IsTCC D hm a C_a) (hCb : IsTCC D hm b C_b)
    (hCc : IsTCC D hm c C_c) (hCd : IsTCC D hm d C_d)
    {Q₁ R₁ Q₁' R₁' S₂ T₂ S₂' T₂' : Pref A m}
    (hQ₁ : Q₁ ∈ C_a) (hR₁ : R₁ ∈ C_b) (hadj₁ : Adj Q₁ R₁)
    (hQ₁' : Q₁' ∈ C_a) (hR₁' : R₁' ∈ C_d) (hadj₂ : Adj Q₁' R₁')
    (hS₂ : S₂ ∈ C_c) (hT₂ : T₂ ∈ C_b) (hadj₃ : Adj S₂ T₂)
    (hS₂' : S₂' ∈ C_c) (hT₂' : T₂' ∈ C_d) (hadj₄ : Adj S₂' T₂') :
    ∃ v, (v = a ∨ v = c) ∧ ∀ P₁ ∈ C_a, ∀ P₂ ∈ C_c, f P₁ P₂ = v := by
  -- Extract explicit swapped pairs for the four boundary edges.
  rcases hadj₁ with ⟨x₁, y₁, hxy₁⟩
  have ⟨hx₁, hy₁⟩ := adjSwap_top_ne (hm := hm) hxy₁
    (by rw [hCa.top_eq hQ₁, hCb.top_eq hR₁]; exact hab)
  rw [hx₁, hCa.top_eq hQ₁, hy₁, hCb.top_eq hR₁] at hxy₁

  rcases hadj₂ with ⟨x₂, y₂, hxy₂⟩
  have ⟨hx₂, hy₂⟩ := adjSwap_top_ne (hm := hm) hxy₂
    (by rw [hCa.top_eq hQ₁', hCd.top_eq hR₁']; exact had)
  rw [hx₂, hCa.top_eq hQ₁', hy₂, hCd.top_eq hR₁'] at hxy₂

  rcases hadj₃ with ⟨x₃, y₃, hxy₃⟩
  have ⟨hx₃, hy₃⟩ := adjSwap_top_ne (hm := hm) hxy₃
    (by rw [hCc.top_eq hS₂, hCb.top_eq hT₂]; exact hbc.symm)
  rw [hx₃, hCc.top_eq hS₂, hy₃, hCb.top_eq hT₂] at hxy₃

  rcases hadj₄ with ⟨x₄, y₄, hxy₄⟩
  have ⟨hx₄, hy₄⟩ := adjSwap_top_ne (hm := hm) hxy₄
    (by rw [hCc.top_eq hS₂', hCd.top_eq hT₂']; exact hcd)
  rw [hx₄, hCc.top_eq hS₂', hy₄, hCd.top_eq hT₂'] at hxy₄

  -- Apply Lemma 1 to the four edges.
  obtain ⟨v_ab, hv_ab, hconst_ab⟩ := lemma1_edge_component hU hL hab hCa hCb hQ₁ hR₁ ⟨a, b, hxy₁⟩
  obtain ⟨v_ad, hv_ad, hconst_ad⟩ := lemma1_edge_component hU hL had hCa hCd hQ₁' hR₁' ⟨a, d, hxy₂⟩
  obtain ⟨v_bc, hv_bc, hconst_bc⟩ := lemma1_edge_component hU hL hbc hCb hCc hT₂ hS₂ (Adj_symm ⟨c, b, hxy₃⟩)
  obtain ⟨v_dc, hv_dc, hconst_dc⟩ := lemma1_edge_component hU hL hcd.symm hCd hCc hT₂' hS₂' (Adj_symm ⟨c, d, hxy₄⟩)

  -- Four cases on (v_bc, v_dc).
  rcases hv_bc with hv_bc_b | hv_bc_c <;> rcases hv_dc with hv_dc_d | hv_dc_c
  · -- Case 1: (v_bc, v_dc) = (b, d).
    have hmem₁ : ∀ P₂ ∈ C_c, f Q₁ P₂ = a ∨ f Q₁ P₂ = b := by
      intro P₂ hP₂
      have hfR : f R₁ P₂ = b := (hconst_bc R₁ hR₁ P₂ hP₂).trans hv_bc_b
      have hr := adj_swap_rule hxy₁
        (hL.1 Q₁ R₁ P₂ (hCa.mem_domain hQ₁) (hCb.mem_domain hR₁) (hCc.mem_domain hP₂) ⟨a, b, hxy₁⟩)
        (hL.1 R₁ Q₁ P₂ (hCb.mem_domain hR₁) (hCa.mem_domain hQ₁) (hCc.mem_domain hP₂) (Adj_symm ⟨a, b, hxy₁⟩))
      rcases hr with heq | ⟨ha, _⟩
      · exact Or.inr (heq.trans hfR)
      · exact Or.inl ha
    have hmem₂ : ∀ P₂ ∈ C_c, f Q₁' P₂ = a ∨ f Q₁' P₂ = d := by
      intro P₂ hP₂
      have hfR' : f R₁' P₂ = d := (hconst_dc R₁' hR₁' P₂ hP₂).trans hv_dc_d
      have hr := adj_swap_rule hxy₂
        (hL.1 Q₁' R₁' P₂ (hCa.mem_domain hQ₁') (hCd.mem_domain hR₁') (hCc.mem_domain hP₂) ⟨a, d, hxy₂⟩)
        (hL.1 R₁' Q₁' P₂ (hCd.mem_domain hR₁') (hCa.mem_domain hQ₁') (hCc.mem_domain hP₂) (Adj_symm ⟨a, d, hxy₂⟩))
      rcases hr with heq | ⟨ha, _⟩
      · exact Or.inr (heq.trans hfR')
      · exact Or.inl ha
    have hQ₁S₂_a : f Q₁ S₂ = a := by
      by_contra hne
      have hQ₁'S₂_ne : f Q₁' S₂ ≠ a :=
        mt (lemma0_top_entry_left (hm := hm) hL hCa hQ₁ hQ₁' (hCc.mem_domain hS₂)).mpr hne
      have hQ₁'S₂_d : f Q₁' S₂ = d := (hmem₂ S₂ hS₂).resolve_left hQ₁'S₂_ne
      rcases hv_ab with hv_ab_a | hv_ab_b
      · have hfQ₁T₂ : f Q₁ T₂ = a := (hconst_ab Q₁ hQ₁ T₂ hT₂).trans hv_ab_a
        have hpres := adj_swap_preserve_other hxy₃
          (hL.2 Q₁ S₂ T₂ (hCa.mem_domain hQ₁) (hCc.mem_domain hS₂) (hCb.mem_domain hT₂) ⟨c, b, hxy₃⟩)
          (hL.2 Q₁ T₂ S₂ (hCa.mem_domain hQ₁) (hCb.mem_domain hT₂) (hCc.mem_domain hS₂) (Adj_symm ⟨c, b, hxy₃⟩))
          hac hab
        exact hne (hpres.mpr hfQ₁T₂)
      · have hfQ₁'T₂ : f Q₁' T₂ = b := (hconst_ab Q₁' hQ₁' T₂ hT₂).trans hv_ab_b
        have hr := adj_swap_rule hxy₃
          (hL.2 Q₁' S₂ T₂ (hCa.mem_domain hQ₁') (hCc.mem_domain hS₂) (hCb.mem_domain hT₂) ⟨c, b, hxy₃⟩)
          (hL.2 Q₁' T₂ S₂ (hCa.mem_domain hQ₁') (hCb.mem_domain hT₂) (hCc.mem_domain hS₂) (Adj_symm ⟨c, b, hxy₃⟩))
        rcases hr with heq | ⟨hc, _⟩
        · exact hbd (hfQ₁'T₂.symm.trans (heq.symm.trans hQ₁'S₂_d))
        · exact hcd (hc.symm.trans hQ₁'S₂_d)
    refine ⟨a, Or.inl rfl, ?_⟩
    intro P₁ hP₁ P₂ hP₂
    have hQ₁P₂ : f Q₁ P₂ = a :=
      (unique_swap_dichotomy_right hL hbd hCa hCc hQ₁ hQ₁' hmem₁ hmem₂ hP₂ hS₂).mpr hQ₁S₂_a
    exact (lemma0_top_entry_left (hm := hm) hL hCa hP₁ hQ₁ (hCc.mem_domain hP₂)).mpr hQ₁P₂

  · -- Case 2: (v_bc, v_dc) = (b, c). Contradiction.
    exfalso
    have hmem₁ : ∀ P₂ ∈ C_c, f Q₁ P₂ = a ∨ f Q₁ P₂ = b := by
      intro P₂ hP₂
      have hfR : f R₁ P₂ = b := (hconst_bc R₁ hR₁ P₂ hP₂).trans hv_bc_b
      have hr := adj_swap_rule hxy₁
        (hL.1 Q₁ R₁ P₂ (hCa.mem_domain hQ₁) (hCb.mem_domain hR₁) (hCc.mem_domain hP₂) ⟨a, b, hxy₁⟩)
        (hL.1 R₁ Q₁ P₂ (hCb.mem_domain hR₁) (hCa.mem_domain hQ₁) (hCc.mem_domain hP₂) (Adj_symm ⟨a, b, hxy₁⟩))
      rcases hr with heq | ⟨ha, _⟩
      · exact Or.inr (heq.trans hfR)
      · exact Or.inl ha
    have hfQ₁'S₂' : f Q₁' S₂' = c := by
      have hfR' : f R₁' S₂' = c := (hconst_dc R₁' hR₁' S₂' hS₂').trans hv_dc_c
      have hpres := adj_swap_preserve_other hxy₂
        (hL.1 Q₁' R₁' S₂' (hCa.mem_domain hQ₁') (hCd.mem_domain hR₁') (hCc.mem_domain hS₂') ⟨a, d, hxy₂⟩)
        (hL.1 R₁' Q₁' S₂' (hCd.mem_domain hR₁') (hCa.mem_domain hQ₁') (hCc.mem_domain hS₂') (Adj_symm ⟨a, d, hxy₂⟩))
        hac.symm hcd
      exact hpres.mpr hfR'
    rcases hv_ad with hv_ad_a | hv_ad_d
    · have hfQ₁T₂' : f Q₁ T₂' = a := (hconst_ad Q₁ hQ₁ T₂' hT₂').trans hv_ad_a
      have hpres := adj_swap_preserve_other hxy₄
        (hL.2 Q₁ S₂' T₂' (hCa.mem_domain hQ₁) (hCc.mem_domain hS₂') (hCd.mem_domain hT₂') ⟨c, d, hxy₄⟩)
        (hL.2 Q₁ T₂' S₂' (hCa.mem_domain hQ₁) (hCd.mem_domain hT₂') (hCc.mem_domain hS₂') (Adj_symm ⟨c, d, hxy₄⟩))
        hac had
      have hfQ₁S₂' : f Q₁ S₂' = a := hpres.mpr hfQ₁T₂'
      have := (lemma0_top_entry_left (hm := hm) hL hCa hQ₁ hQ₁' (hCc.mem_domain hS₂')).mp hfQ₁S₂'
      exact hac (this.symm.trans hfQ₁'S₂')
    · have hfQ₁T₂' : f Q₁ T₂' = d := (hconst_ad Q₁ hQ₁ T₂' hT₂').trans hv_ad_d
      have hr := adj_swap_rule hxy₄
        (hL.2 Q₁ S₂' T₂' (hCa.mem_domain hQ₁) (hCc.mem_domain hS₂') (hCd.mem_domain hT₂') ⟨c, d, hxy₄⟩)
        (hL.2 Q₁ T₂' S₂' (hCa.mem_domain hQ₁) (hCd.mem_domain hT₂') (hCc.mem_domain hS₂') (Adj_symm ⟨c, d, hxy₄⟩))
      rcases hmem₁ S₂' hS₂' with ha | hb
      · rcases hr with heq | ⟨hc, _⟩
        · exact had (ha.symm.trans (heq.trans hfQ₁T₂'))
        · exact hac (ha.symm.trans hc)
      · rcases hr with heq | ⟨hc, _⟩
        · exact hbd (hb.symm.trans (heq.trans hfQ₁T₂'))
        · exact hbc (hb.symm.trans hc)

  · -- Case 3: (v_bc, v_dc) = (c, d). Symmetric to Case 2. Contradiction.
    exfalso
    have hmem₂ : ∀ P₂ ∈ C_c, f Q₁' P₂ = a ∨ f Q₁' P₂ = d := by
      intro P₂ hP₂
      have hfR' : f R₁' P₂ = d := (hconst_dc R₁' hR₁' P₂ hP₂).trans hv_dc_d
      have hr := adj_swap_rule hxy₂
        (hL.1 Q₁' R₁' P₂ (hCa.mem_domain hQ₁') (hCd.mem_domain hR₁') (hCc.mem_domain hP₂) ⟨a, d, hxy₂⟩)
        (hL.1 R₁' Q₁' P₂ (hCd.mem_domain hR₁') (hCa.mem_domain hQ₁') (hCc.mem_domain hP₂) (Adj_symm ⟨a, d, hxy₂⟩))
      rcases hr with heq | ⟨ha, _⟩
      · exact Or.inr (heq.trans hfR')
      · exact Or.inl ha
    have hfQ₁S₂ : f Q₁ S₂ = c := by
      have hfR : f R₁ S₂ = c := (hconst_bc R₁ hR₁ S₂ hS₂).trans hv_bc_c
      have hpres := adj_swap_preserve_other hxy₁
        (hL.1 Q₁ R₁ S₂ (hCa.mem_domain hQ₁) (hCb.mem_domain hR₁) (hCc.mem_domain hS₂) ⟨a, b, hxy₁⟩)
        (hL.1 R₁ Q₁ S₂ (hCb.mem_domain hR₁) (hCa.mem_domain hQ₁) (hCc.mem_domain hS₂) (Adj_symm ⟨a, b, hxy₁⟩))
        hac.symm hbc.symm
      exact hpres.mpr hfR
    rcases hv_ab with hv_ab_a | hv_ab_b
    · have hfQ₁'T₂ : f Q₁' T₂ = a := (hconst_ab Q₁' hQ₁' T₂ hT₂).trans hv_ab_a
      have hpres := adj_swap_preserve_other hxy₃
        (hL.2 Q₁' S₂ T₂ (hCa.mem_domain hQ₁') (hCc.mem_domain hS₂) (hCb.mem_domain hT₂) ⟨c, b, hxy₃⟩)
        (hL.2 Q₁' T₂ S₂ (hCa.mem_domain hQ₁') (hCb.mem_domain hT₂) (hCc.mem_domain hS₂) (Adj_symm ⟨c, b, hxy₃⟩))
        hac hab
      have hfQ₁'S₂ : f Q₁' S₂ = a := hpres.mpr hfQ₁'T₂
      have := (lemma0_top_entry_left (hm := hm) hL hCa hQ₁' hQ₁ (hCc.mem_domain hS₂)).mp hfQ₁'S₂
      exact hac (this.symm.trans hfQ₁S₂)
    · have hfQ₁'T₂ : f Q₁' T₂ = b := (hconst_ab Q₁' hQ₁' T₂ hT₂).trans hv_ab_b
      have hr := adj_swap_rule hxy₃
        (hL.2 Q₁' S₂ T₂ (hCa.mem_domain hQ₁') (hCc.mem_domain hS₂) (hCb.mem_domain hT₂) ⟨c, b, hxy₃⟩)
        (hL.2 Q₁' T₂ S₂ (hCa.mem_domain hQ₁') (hCb.mem_domain hT₂) (hCc.mem_domain hS₂) (Adj_symm ⟨c, b, hxy₃⟩))
      rcases hmem₂ S₂ hS₂ with ha | hd
      · rcases hr with heq | ⟨hc, _⟩
        · exact hab (ha.symm.trans (heq.trans hfQ₁'T₂))
        · exact hac (ha.symm.trans hc)
      · rcases hr with heq | ⟨hc, _⟩
        · exact hbd (hfQ₁'T₂.symm.trans (heq.symm.trans hd))
        · exact hcd (hc.symm.trans hd)

  · -- Case 4: (v_bc, v_dc) = (c, c).
    have hfQ₁S₂ : f Q₁ S₂ = c := by
      have hfR : f R₁ S₂ = c := (hconst_bc R₁ hR₁ S₂ hS₂).trans hv_bc_c
      have hpres := adj_swap_preserve_other hxy₁
        (hL.1 Q₁ R₁ S₂ (hCa.mem_domain hQ₁) (hCb.mem_domain hR₁) (hCc.mem_domain hS₂) ⟨a, b, hxy₁⟩)
        (hL.1 R₁ Q₁ S₂ (hCb.mem_domain hR₁) (hCa.mem_domain hQ₁) (hCc.mem_domain hS₂) (Adj_symm ⟨a, b, hxy₁⟩))
        hac.symm hbc.symm
      exact hpres.mpr hfR
    have hv_ab_b : v_ab = b := by
      rcases hv_ab with hv_ab_a | hv_ab_b
      · exfalso
        have hfQ₁T₂ : f Q₁ T₂ = a := (hconst_ab Q₁ hQ₁ T₂ hT₂).trans hv_ab_a
        have hpres := adj_swap_preserve_other hxy₃
          (hL.2 Q₁ S₂ T₂ (hCa.mem_domain hQ₁) (hCc.mem_domain hS₂) (hCb.mem_domain hT₂) ⟨c, b, hxy₃⟩)
          (hL.2 Q₁ T₂ S₂ (hCa.mem_domain hQ₁) (hCb.mem_domain hT₂) (hCc.mem_domain hS₂) (Adj_symm ⟨c, b, hxy₃⟩))
          hac hab
        exact hac ((hpres.mpr hfQ₁T₂).symm.trans hfQ₁S₂)
      · exact hv_ab_b
    have hv_ad_d : v_ad = d := by
      rcases hv_ad with hv_ad_a | hv_ad_d
      · exfalso
        have hfQ₁'S₂' : f Q₁' S₂' = c := by
          have hfR' : f R₁' S₂' = c := (hconst_dc R₁' hR₁' S₂' hS₂').trans hv_dc_c
          have hpres := adj_swap_preserve_other hxy₂
            (hL.1 Q₁' R₁' S₂' (hCa.mem_domain hQ₁') (hCd.mem_domain hR₁') (hCc.mem_domain hS₂') ⟨a, d, hxy₂⟩)
            (hL.1 R₁' Q₁' S₂' (hCd.mem_domain hR₁') (hCa.mem_domain hQ₁') (hCc.mem_domain hS₂') (Adj_symm ⟨a, d, hxy₂⟩))
            hac.symm hcd
          exact hpres.mpr hfR'
        have hfQ₁'T₂' : f Q₁' T₂' = a := (hconst_ad Q₁' hQ₁' T₂' hT₂').trans hv_ad_a
        have hpres := adj_swap_preserve_other hxy₄
          (hL.2 Q₁' S₂' T₂' (hCa.mem_domain hQ₁') (hCc.mem_domain hS₂') (hCd.mem_domain hT₂') ⟨c, d, hxy₄⟩)
          (hL.2 Q₁' T₂' S₂' (hCa.mem_domain hQ₁') (hCd.mem_domain hT₂') (hCc.mem_domain hS₂') (Adj_symm ⟨c, d, hxy₄⟩))
          hac had
        exact hac ((hpres.mpr hfQ₁'T₂').symm.trans hfQ₁'S₂')
      · exact hv_ad_d
    have hmem₁ : ∀ P₁ ∈ C_a, f P₁ S₂ = b ∨ f P₁ S₂ = c := by
      intro P₁ hP₁
      have hfT : f P₁ T₂ = b := (hconst_ab P₁ hP₁ T₂ hT₂).trans hv_ab_b
      have hr := adj_swap_rule hxy₃
        (hL.2 P₁ S₂ T₂ (hCa.mem_domain hP₁) (hCc.mem_domain hS₂) (hCb.mem_domain hT₂) ⟨c, b, hxy₃⟩)
        (hL.2 P₁ T₂ S₂ (hCa.mem_domain hP₁) (hCb.mem_domain hT₂) (hCc.mem_domain hS₂) (Adj_symm ⟨c, b, hxy₃⟩))
      rcases hr with heq | ⟨hc, _⟩
      · exact Or.inl (heq.trans hfT)
      · exact Or.inr hc
    have hmem₂ : ∀ P₁ ∈ C_a, f P₁ S₂' = d ∨ f P₁ S₂' = c := by
      intro P₁ hP₁
      have hfT' : f P₁ T₂' = d := (hconst_ad P₁ hP₁ T₂' hT₂').trans hv_ad_d
      have hr := adj_swap_rule hxy₄
        (hL.2 P₁ S₂' T₂' (hCa.mem_domain hP₁) (hCc.mem_domain hS₂') (hCd.mem_domain hT₂') ⟨c, d, hxy₄⟩)
        (hL.2 P₁ T₂' S₂' (hCa.mem_domain hP₁) (hCd.mem_domain hT₂') (hCc.mem_domain hS₂') (Adj_symm ⟨c, d, hxy₄⟩))
      rcases hr with heq | ⟨hc, _⟩
      · exact Or.inl (heq.trans hfT')
      · exact Or.inr hc
    refine ⟨c, Or.inr rfl, ?_⟩
    intro P₁ hP₁ P₂ hP₂
    have hP₁S₂ : f P₁ S₂ = c :=
      (unique_swap_dichotomy_left hL hbd hCa hCc hS₂ hS₂' hmem₁ hmem₂ hP₁ hQ₁).mpr hfQ₁S₂
    exact (lemma0_top_entry_right (hm := hm) hL hCc (hCa.mem_domain hP₁) hP₂ hS₂).mpr hP₁S₂

end Lemmas012

section Corollaries

/-- Every TCC of a CDN domain has at least two orders with distinct second-ranked alternatives. -/
private lemma cdn_tcc_two_seconds {A : Type*} {m : ℕ} (hm : 1 < m)
    {D : Domain A m} (hCDN : CDN D (by omega))
    {a : A} {C : Set (Pref A m)} (hC : IsTCC D (by omega) a C) :
    ∃ Q₁ ∈ C, ∃ Q₂ ∈ C, second hm Q₁ ≠ second hm Q₂ := by
  rcases hC with ⟨P₀, hP₀, rfl, rfl⟩
  obtain ⟨Q₁, hQ₁, R₁, hR₁, Q₂, hQ₂, R₂, hR₂, hadj₁, hadj₂, ht₁, ht₂, hne⟩ :=
    hCDN.distinct_neighbours P₀ hP₀
  refine ⟨Q₁, hQ₁, Q₂, hQ₂, ?_⟩
  have h1 := adjSwap_second_eq_top (hm := hm) hadj₁ (by rw [hQ₁.2.1]; exact ht₁.symm)
  have h2 := adjSwap_second_eq_top (hm := hm) hadj₂ (by rw [hQ₂.2.1]; exact ht₂.symm)
  rw [h1, h2]
  exact hne

/-- **Corollary (m = 3, n = 2).**
Every minimally rich CDN domain on `m = 3` alternatives is L-tops-only for `n = 2` voters. -/
theorem corollary_m3_n2 {D : Domain (Fin 3) 3}
    (_hMR : MinimallyRich D (by omega)) (hCDN : CDN D (by omega)) :
    LTopsOnly2 D (by omega) := by
  intro f hU hL P₁ P₂ P₁' P₂' hP₁ hP₂ hP₁' hP₂' ht₁ ht₂
  -- On m = 3, each top has only 2 linear orders, which are adjacent to each other.
  have huniq : ∀ P Q : Pref (Fin 3) 3, P ∈ D → Q ∈ D →
      top (by omega) P = top (by omega) Q → Q ∈ TCC D (by omega) P := by
    intro P Q hP hQ ht
    by_cases hPQ : P = Q
    · subst hPQ; exact ⟨hP, rfl, Relation.ReflTransGen.refl⟩
    · -- Since P and Q agree on index 0 and differ, they swap indices 1 and 2.
      have hswap : adjSwap P Q (P ⟨1, by omega⟩) (P ⟨2, by omega⟩) := by
        refine ⟨1, by omega, rfl, rfl, Equiv.ext fun i => ?_⟩
        have h0 : P ⟨0, by omega⟩ = Q ⟨0, by omega⟩ := ht
        have hQ1_ne0 : Q ⟨1, by omega⟩ ≠ P ⟨0, by omega⟩ := by
          rw [h0]; exact fun h => by have := Q.injective h; simp [Fin.ext_iff] at this
        have hQ2_ne0 : Q ⟨2, by omega⟩ ≠ P ⟨0, by omega⟩ := by
          rw [h0]; exact fun h => by have := Q.injective h; simp [Fin.ext_iff] at this
        have hQ1_cases : Q ⟨1, by omega⟩ = P ⟨1, by omega⟩ ∨ Q ⟨1, by omega⟩ = P ⟨2, by omega⟩ := by
          have : P.symm (Q ⟨1, by omega⟩) ≠ ⟨0, by omega⟩ := by
            intro h; apply hQ1_ne0; simpa using congrArg P h
          have hfin : P.symm (Q ⟨1, by omega⟩) = ⟨1, by omega⟩ ∨ P.symm (Q ⟨1, by omega⟩) = ⟨2, by omega⟩ := by
            match hidx : P.symm (Q ⟨1, by omega⟩) with
            | ⟨0, _⟩ => exact absurd hidx this
            | ⟨1, _⟩ => left; rfl
            | ⟨2, _⟩ => right; rfl
          rcases hfin with h1 | h2
          · left; simpa using congrArg P h1
          · right; simpa using congrArg P h2
        have hQ2_cases : Q ⟨2, by omega⟩ = P ⟨1, by omega⟩ ∨ Q ⟨2, by omega⟩ = P ⟨2, by omega⟩ := by
          have : P.symm (Q ⟨2, by omega⟩) ≠ ⟨0, by omega⟩ := by
            intro h; apply hQ2_ne0; simpa using congrArg P h
          have hfin : P.symm (Q ⟨2, by omega⟩) = ⟨1, by omega⟩ ∨ P.symm (Q ⟨2, by omega⟩) = ⟨2, by omega⟩ := by
            match hidx : P.symm (Q ⟨2, by omega⟩) with
            | ⟨0, _⟩ => exact absurd hidx this
            | ⟨1, _⟩ => left; rfl
            | ⟨2, _⟩ => right; rfl
          rcases hfin with h1 | h2
          · left; simpa using congrArg P h1
          · right; simpa using congrArg P h2
        have hQ1_eq2 : Q ⟨1, by omega⟩ = P ⟨2, by omega⟩ := by
          rcases hQ1_cases with h1 | h2
          · exfalso; apply hPQ; apply Equiv.ext; intro j; fin_cases j
            · exact h0
            · exact h1.symm
            · rcases hQ2_cases with h21 | h22
              · exfalso
                have : (⟨2, by omega⟩ : Fin 3) = ⟨1, by omega⟩ := Q.injective (h21.trans h1.symm)
                simp at this
              · exact h22.symm
          · exact h2
        have hQ2_eq1 : Q ⟨2, by omega⟩ = P ⟨1, by omega⟩ := by
          rcases hQ2_cases with h21 | h22
          · exact h21
          · exfalso
            have : (⟨1, by omega⟩ : Fin 3) = ⟨2, by omega⟩ := Q.injective (hQ1_eq2.trans h22.symm)
            simp [Fin.ext_iff] at this
        fin_cases i
        · exact h0.symm
        · exact hQ1_eq2
        · exact hQ2_eq1
      exact ⟨hQ, ht.symm, Relation.ReflTransGen.single ⟨hP, hQ, rfl, ht.symm, ⟨_, _, hswap⟩⟩⟩
  set a := top (by omega) P₁
  set b := top (by omega) P₂
  by_cases hab : a = b
  · rw [hU a P₁ P₂ hP₁ hP₂ rfl hab.symm,
        hU a P₁' P₂' hP₁' hP₂' ht₁.symm (ht₂.symm.trans hab.symm)]
  · have hP₁'_in : P₁' ∈ TCC D (by omega) P₁ := huniq P₁ P₁' hP₁ hP₁' ht₁
    have hP₂'_in : P₂' ∈ TCC D (by omega) P₂ := huniq P₂ P₂' hP₂ hP₂' ht₂
    -- Find an edge between TCC(P₁) and TCC(P₂).
    obtain ⟨Q₁, hQ₁, R₁, hR₁, Q₂, hQ₂, R₂, hR₂, hadj₁, hadj₂, ht₁R, ht₂R, hneR⟩ :=
      hCDN.distinct_neighbours P₁ hP₁
    have hR_hit : top (by omega) R₁ = b ∨ top (by omega) R₂ = b := by
      have hpigeon : ∀ x y r₁ r₂ : Fin 3, x ≠ y → r₁ ≠ x → r₂ ≠ x → r₁ ≠ r₂ → r₁ = y ∨ r₂ = y := by
        decide
      exact hpigeon a b (top (by omega) R₁) (top (by omega) R₂) hab ht₁R ht₂R hneR
    rcases hR_hit with hR₁b | hR₂b
    · have hR₁_in : R₁ ∈ TCC D (by omega) P₂ := huniq P₂ R₁ hP₂ hR₁ hR₁b.symm
      obtain ⟨v, _, hconst⟩ := lemma1_edge_component hU hL hab
        ⟨P₁, hP₁, rfl, rfl⟩ ⟨P₂, hP₂, rfl, rfl⟩ hQ₁ hR₁_in hadj₁
      rw [hconst P₁ ⟨hP₁, rfl, Relation.ReflTransGen.refl⟩ P₂ ⟨hP₂, rfl, Relation.ReflTransGen.refl⟩,
          hconst P₁' hP₁'_in P₂' hP₂'_in]
    · have hR₂_in : R₂ ∈ TCC D (by omega) P₂ := huniq P₂ R₂ hP₂ hR₂ hR₂b.symm
      obtain ⟨v, _, hconst⟩ := lemma1_edge_component hU hL hab
        ⟨P₁, hP₁, rfl, rfl⟩ ⟨P₂, hP₂, rfl, rfl⟩ hQ₂ hR₂_in hadj₂
      rw [hconst P₁ ⟨hP₁, rfl, Relation.ReflTransGen.refl⟩ P₂ ⟨hP₂, rfl, Relation.ReflTransGen.refl⟩,
          hconst P₁' hP₁'_in P₂' hP₂'_in]

/-! ### Helper for the m = 4 6-cycle of orders with a fixed top -/

/-- The 6-cycle index of a linear order on `Fin 4` with fixed top `a`, given the three
remaining alternatives `(b, c, d)` in cyclic order `(b, b, d, d, c, c)` for the second rank.
The 6 orders are:
- `0`: `[a, b, c, d]`
- `1`: `[a, b, d, c]`  (swap 2,3 from `0`)
- `2`: `[a, d, b, c]`  (swap 1,2 from `1`)
- `3`: `[a, d, c, b]`  (swap 2,3 from `2`)
- `4`: `[a, c, d, b]`  (swap 1,2 from `3`)
- `5`: `[a, c, b, d]`  (swap 2,3 from `4`; swap 1,2 to `0`). -/
private noncomputable def cycleOrder {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (i : Fin 6) : Pref (Fin 4) 4 :=
  let v : Fin 4 → Fin 4 :=
    match i.val with
    | 0 => fun k => match k.val with | 0 => a | 1 => b | 2 => c | _ => d
    | 1 => fun k => match k.val with | 0 => a | 1 => b | 2 => d | _ => c
    | 2 => fun k => match k.val with | 0 => a | 1 => d | 2 => b | _ => c
    | 3 => fun k => match k.val with | 0 => a | 1 => d | 2 => c | _ => b
    | 4 => fun k => match k.val with | 0 => a | 1 => c | 2 => d | _ => b
    | _ => fun k => match k.val with | 0 => a | 1 => c | 2 => b | _ => d
  Equiv.ofBijective v <| by
    refine (Finite.injective_iff_bijective).mp ?_
    intro x y hxy
    fin_cases i <;> fin_cases x <;> fin_cases y <;> simp_all [v]

private lemma cycleOrder_top {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (i : Fin 6) : top (by omega) (cycleOrder hab hac had hbc hbd hcd i) = a := by
  fin_cases i <;> rfl

private lemma cycleOrder_second_div2 {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (i j : Fin 6)
    (hsec : second (by omega) (cycleOrder hab hac had hbc hbd hcd i) =
            second (by omega) (cycleOrder hab hac had hbc hbd hcd j)) :
    i.val / 2 = j.val / 2 := by
  fin_cases i <;> fin_cases j <;> simp [second, cycleOrder, Equiv.ofBijective] at hsec ⊢ <;>
    first | exact absurd hsec hbd | exact absurd hsec hbd.symm |
            exact absurd hsec hbc | exact absurd hsec hbc.symm |
            exact absurd hsec hcd | exact absurd hsec hcd.symm

private lemma cycleOrder_adj_succ {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (i : Fin 6) :
    Adj (cycleOrder hab hac had hbc hbd hcd i)
        (cycleOrder hab hac had hbc hbd hcd (i + 1)) := by
  fin_cases i
  · exact ⟨c, d, 2, by omega, rfl, rfl, by ext k; fin_cases k <;> rfl⟩
  · refine ⟨b, d, 1, by omega, rfl, rfl, ?_⟩; ext k; fin_cases k <;> rfl
  · refine ⟨b, c, 2, by omega, rfl, rfl, ?_⟩; ext k; fin_cases k <;> rfl
  · refine ⟨d, c, 1, by omega, rfl, rfl, ?_⟩; ext k; fin_cases k <;> rfl
  · refine ⟨d, b, 2, by omega, rfl, rfl, ?_⟩; ext k; fin_cases k <;> rfl
  · refine ⟨c, b, 1, by omega, rfl, rfl, ?_⟩; ext k; fin_cases k <;> rfl

private lemma fin4_cover (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (x : Fin 4) : x = a ∨ x = b ∨ x = c ∨ x = d := by
  have h : ∀ p q r s y : Fin 4,
      p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
      y = p ∨ y = q ∨ y = r ∨ y = s := by
    decide
  exact h a b c d x hab hac had hbc hbd hcd

private lemma fin4_rest (a : Fin 4) :
    ∃ b c d : Fin 4, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  fin_cases a
  · exact ⟨1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩

private lemma cycleOrder_surj {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (P : Pref (Fin 4) 4) (ht : top (by omega) P = a) :
    ∃ i : Fin 6, cycleOrder hab hac had hbc hbd hcd i = P := by
  have hmem := fin4_cover a b c d hab hac had hbc hbd hcd
  have h0 : P ⟨0, by omega⟩ = a := ht
  have h1ne : P ⟨1, by omega⟩ ≠ a := fun h => by
    have := P.injective (h.trans h0.symm); simp [Fin.ext_iff] at this
  have h2ne : P ⟨2, by omega⟩ ≠ a := fun h => by
    have := P.injective (h.trans h0.symm); simp [Fin.ext_iff] at this
  have h3ne : P ⟨3, by omega⟩ ≠ a := fun h => by
    have := P.injective (h.trans h0.symm); simp [Fin.ext_iff] at this
  have h12 : P ⟨1, by omega⟩ ≠ P ⟨2, by omega⟩ := fun h => by
    have := P.injective h; simp [Fin.ext_iff] at this
  have h13 : P ⟨1, by omega⟩ ≠ P ⟨3, by omega⟩ := fun h => by
    have := P.injective h; simp [Fin.ext_iff] at this
  have h23 : P ⟨2, by omega⟩ ≠ P ⟨3, by omega⟩ := fun h => by
    have := P.injective h; simp [Fin.ext_iff] at this
  rcases hmem (P ⟨1, by omega⟩) with h1a | h1b | h1c | h1d
  · exact absurd h1a h1ne
  · rcases hmem (P ⟨2, by omega⟩) with h2a | h2b | h2c | h2d
    · exact absurd h2a h2ne
    · exact absurd (h1b.trans h2b.symm) h12
    · rcases hmem (P ⟨3, by omega⟩) with h3a | h3b | h3c | h3d
      · exact absurd h3a h3ne
      · exact absurd (h1b.trans h3b.symm) h13
      · exact absurd (h2c.trans h3c.symm) h23
      · refine ⟨0, Equiv.ext fun k => ?_⟩; fin_cases k
        · exact h0.symm
        · exact h1b.symm
        · exact h2c.symm
        · exact h3d.symm
    · rcases hmem (P ⟨3, by omega⟩) with h3a | h3b | h3c | h3d
      · exact absurd h3a h3ne
      · exact absurd (h1b.trans h3b.symm) h13
      · refine ⟨1, Equiv.ext fun k => ?_⟩; fin_cases k
        · exact h0.symm
        · exact h1b.symm
        · exact h2d.symm
        · exact h3c.symm
      · exact absurd (h2d.trans h3d.symm) h23
  · rcases hmem (P ⟨2, by omega⟩) with h2a | h2b | h2c | h2d
    · exact absurd h2a h2ne
    · rcases hmem (P ⟨3, by omega⟩) with h3a | h3b | h3c | h3d
      · exact absurd h3a h3ne
      · exact absurd (h2b.trans h3b.symm) h23
      · exact absurd (h1c.trans h3c.symm) h13
      · refine ⟨5, Equiv.ext fun k => ?_⟩; fin_cases k
        · exact h0.symm
        · exact h1c.symm
        · exact h2b.symm
        · exact h3d.symm
    · exact absurd (h1c.trans h2c.symm) h12
    · rcases hmem (P ⟨3, by omega⟩) with h3a | h3b | h3c | h3d
      · exact absurd h3a h3ne
      · refine ⟨4, Equiv.ext fun k => ?_⟩; fin_cases k
        · exact h0.symm
        · exact h1c.symm
        · exact h2d.symm
        · exact h3b.symm
      · exact absurd (h1c.trans h3c.symm) h13
      · exact absurd (h2d.trans h3d.symm) h23
  · rcases hmem (P ⟨2, by omega⟩) with h2a | h2b | h2c | h2d
    · exact absurd h2a h2ne
    · rcases hmem (P ⟨3, by omega⟩) with h3a | h3b | h3c | h3d
      · exact absurd h3a h3ne
      · exact absurd (h2b.trans h3b.symm) h23
      · refine ⟨2, Equiv.ext fun k => ?_⟩; fin_cases k
        · exact h0.symm
        · exact h1d.symm
        · exact h2b.symm
        · exact h3c.symm
      · exact absurd (h1d.trans h3d.symm) h13
    · rcases hmem (P ⟨3, by omega⟩) with h3a | h3b | h3c | h3d
      · exact absurd h3a h3ne
      · refine ⟨3, Equiv.ext fun k => ?_⟩; fin_cases k
        · exact h0.symm
        · exact h1d.symm
        · exact h2c.symm
        · exact h3b.symm
      · exact absurd (h2c.trans h3c.symm) h23
      · exact absurd (h1d.trans h3d.symm) h13
    · exact absurd (h1d.trans h2d.symm) h12

/-- Pure combinatorial lemma for the 6-cycle `Fin 6` with block labels `i ↦ i / 2`:
two disjoint nonempty subsets with no edge between them cannot both contain
two elements with distinct `i / 2` values. -/
private lemma six_cycle_no_two_blocks (S₁ S₂ : Fin 6 → Prop)
    (hdisj : ∀ i, ¬ (S₁ i ∧ S₂ i))
    (hnoedge : ∀ i, ¬ (S₁ i ∧ S₂ (i + 1)) ∧ ¬ (S₂ i ∧ S₁ (i + 1)))
    (h1 : ∃ i j, S₁ i ∧ S₁ j ∧ i.val / 2 ≠ j.val / 2)
    (h2 : ∃ i j, S₂ i ∧ S₂ j ∧ i.val / 2 ≠ j.val / 2) : False := by
  rcases h1 with ⟨i₁, j₁, hi₁, hj₁, hne₁⟩
  rcases h2 with ⟨i₂, j₂, hi₂, hj₂, hne₂⟩
  -- Brute-force over the 4 indices using `decide` on a pure Fin 6 predicate.
  have hcheck : ∀ a b c d : Fin 6,
      a.val / 2 ≠ b.val / 2 → c.val / 2 ≠ d.val / 2 →
      a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      (a = c + 1 ∨ c = a + 1 ∨ a = d + 1 ∨ d = a + 1 ∨
       b = c + 1 ∨ c = b + 1 ∨ b = d + 1 ∨ d = b + 1) := by
    decide
  have hac : i₁ ≠ i₂ := fun h => hdisj i₁ ⟨hi₁, h ▸ hi₂⟩
  have had : i₁ ≠ j₂ := fun h => hdisj i₁ ⟨hi₁, h ▸ hj₂⟩
  have hbc : j₁ ≠ i₂ := fun h => hdisj j₁ ⟨hj₁, h ▸ hi₂⟩
  have hbd : j₁ ≠ j₂ := fun h => hdisj j₁ ⟨hj₁, h ▸ hj₂⟩
  rcases hcheck i₁ j₁ i₂ j₂ hne₁ hne₂ hac had hbc hbd with
    h | h | h | h | h | h | h | h
  · exact (hnoedge i₂).2 ⟨hi₂, h ▸ hi₁⟩
  · exact (hnoedge i₁).1 ⟨hi₁, h ▸ hi₂⟩
  · exact (hnoedge j₂).2 ⟨hj₂, h ▸ hi₁⟩
  · exact (hnoedge i₁).1 ⟨hi₁, h ▸ hj₂⟩
  · exact (hnoedge i₂).2 ⟨hi₂, h ▸ hj₁⟩
  · exact (hnoedge j₁).1 ⟨hj₁, h ▸ hi₂⟩
  · exact (hnoedge j₂).2 ⟨hj₂, h ▸ hj₁⟩
  · exact (hnoedge j₁).1 ⟨hj₁, h ▸ hj₂⟩

/-- Every fixed top `a ∈ Fin 4` in a CDN domain has a unique TCC. -/
private lemma m4_unique_tcc {D : Domain (Fin 4) 4} (hCDN : CDN D (by omega))
    {P Q : Pref (Fin 4) 4} (hP : P ∈ D) (hQ : Q ∈ D)
    (ht : top (by omega) P = top (by omega) Q) :
    Q ∈ TCC D (by omega) P := by
  by_contra hnot
  set a := top (by omega) P
  -- Pick the three remaining alternatives b, c, d ≠ a.
  obtain ⟨b, c, d, hab, hac, had, hbc, hbd, hcd⟩ := fin4_rest a
  let φ := cycleOrder hab hac had hbc hbd hcd
  let C₁ := TCC D (by omega) P
  let C₂ := TCC D (by omega) Q
  have hC₁ : IsTCC D (by omega) a C₁ := ⟨P, hP, rfl, rfl⟩
  have hC₂ : IsTCC D (by omega) a C₂ := ⟨Q, hQ, ht.symm, rfl⟩
  have hdisj_C : ∀ R, ¬ (R ∈ C₁ ∧ R ∈ C₂) := by
    intro R ⟨hR1, hR2⟩
    apply hnot
    have hsym : Relation.ReflTransGen (SameTopAdj D (by omega) a) R Q := by
      have : Relation.ReflTransGen (SameTopAdj D (by omega) (top (by omega) Q)) R Q :=
        reflTransGen_symm (fun h => sameTopAdj_symm h) hR2.2.2
      simpa [ht.symm] using this
    exact ⟨hQ, ht.symm, hR1.2.2.trans hsym⟩
  let S₁ : Fin 6 → Prop := fun i => φ i ∈ C₁
  let S₂ : Fin 6 → Prop := fun i => φ i ∈ C₂
  have hdisj : ∀ i, ¬ (S₁ i ∧ S₂ i) := fun i h => hdisj_C (φ i) h
  have hnoedge : ∀ i, ¬ (S₁ i ∧ S₂ (i + 1)) ∧ ¬ (S₂ i ∧ S₁ (i + 1)) := by
    intro i
    have hadj := cycleOrder_adj_succ hab hac had hbc hbd hcd i
    constructor
    · intro ⟨h1, h2⟩
      exact hdisj_C (φ (i + 1)) ⟨hC₁.closed_sameTopAdj h1 (hC₂.mem_domain h2) (hC₂.top_eq h2) hadj, h2⟩
    · intro ⟨h1, h2⟩
      exact hdisj_C (φ i) ⟨hC₁.closed_sameTopAdj h2 (hC₂.mem_domain h1) (hC₂.top_eq h1) (Adj_symm hadj), h1⟩
  obtain ⟨U₁, hU₁, V₁, hV₁, hsec₁⟩ := cdn_tcc_two_seconds (by omega) hCDN hC₁
  obtain ⟨U₂, hU₂, V₂, hV₂, hsec₂⟩ := cdn_tcc_two_seconds (by omega) hCDN hC₂
  obtain ⟨i₁, hi₁⟩ := cycleOrder_surj hab hac had hbc hbd hcd U₁ (hC₁.top_eq hU₁)
  obtain ⟨j₁, hj₁⟩ := cycleOrder_surj hab hac had hbc hbd hcd V₁ (hC₁.top_eq hV₁)
  obtain ⟨i₂, hi₂⟩ := cycleOrder_surj hab hac had hbc hbd hcd U₂ (hC₂.top_eq hU₂)
  obtain ⟨j₂, hj₂⟩ := cycleOrder_surj hab hac had hbc hbd hcd V₂ (hC₂.top_eq hV₂)
  have h1 : ∃ i j, S₁ i ∧ S₁ j ∧ i.val / 2 ≠ j.val / 2 := by
    refine ⟨i₁, j₁, by simpa [S₁, φ, hi₁] using hU₁, by simpa [S₁, φ, hj₁] using hV₁, ?_⟩
    intro heq
    have hsec_eq : second (by omega) (φ i₁) = second (by omega) (φ j₁) := by
      have hdiv : ∀ p q : Fin 6, p.val / 2 = q.val / 2 →
          second (by omega) (φ p) = second (by omega) (φ q) := by
        intro p q hpq
        fin_cases p <;> fin_cases q <;> first | rfl | (simp at hpq)
      exact hdiv i₁ j₁ heq
    exact hsec₁ (by rw [← hi₁, ← hj₁]; exact hsec_eq)
  have h2 : ∃ i j, S₂ i ∧ S₂ j ∧ i.val / 2 ≠ j.val / 2 := by
    refine ⟨i₂, j₂, by simpa [S₂, φ, hi₂] using hU₂, by simpa [S₂, φ, hj₂] using hV₂, ?_⟩
    intro heq
    have hsec_eq : second (by omega) (φ i₂) = second (by omega) (φ j₂) := by
      have hdiv : ∀ p q : Fin 6, p.val / 2 = q.val / 2 →
          second (by omega) (φ p) = second (by omega) (φ q) := by
        intro p q hpq
        fin_cases p <;> fin_cases q <;> first | rfl | (simp at hpq)
      exact hdiv i₂ j₂ heq
    exact hsec₂ (by rw [← hi₂, ← hj₂]; exact hsec_eq)
  exact six_cycle_no_two_blocks S₁ S₂ hdisj hnoedge h1 h2

/-- Helper: in `Fin 4`, any two distinct elements leave two distinct remaining elements. -/
private lemma fin4_complement_pair (a c : Fin 4) (hac : a ≠ c) :
    ∃ b d : Fin 4,
      a ≠ b ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      (∀ x : Fin 4, x ≠ a → x ≠ c → x = b ∨ x = d) := by
  fin_cases a <;> fin_cases c
  · exact absurd rfl hac
  · exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd rfl hac
  · exact ⟨0, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd rfl hac
  · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd rfl hac

/-- **Corollary (m = 4, n = 2).**
Every minimally rich CDN domain on `m = 4` alternatives is L-tops-only for `n = 2` voters. -/
theorem corollary_m4_n2 {D : Domain (Fin 4) 4}
    (hMR : MinimallyRich D (by omega)) (hCDN : CDN D (by omega)) :
    LTopsOnly2 D (by omega) := by
  intro f hU hL P₁ P₂ P₁' P₂' hP₁ hP₂ hP₁' hP₂' ht₁ ht₂
  set a := top (by omega) P₁
  set c := top (by omega) P₂
  by_cases hac : a = c
  · rw [hU a P₁ P₂ hP₁ hP₂ rfl hac.symm,
        hU a P₁' P₂' hP₁' hP₂' ht₁.symm (ht₂.symm.trans hac.symm)]
  · have hP₁'_in : P₁' ∈ TCC D (by omega) P₁ := m4_unique_tcc hCDN hP₁ hP₁' ht₁
    have hP₂'_in : P₂' ∈ TCC D (by omega) P₂ := m4_unique_tcc hCDN hP₂ hP₂' ht₂
    have hCa : IsTCC D (by omega) a (TCC D (by omega) P₁) := ⟨P₁, hP₁, rfl, rfl⟩
    have hCc : IsTCC D (by omega) c (TCC D (by omega) P₂) := ⟨P₂, hP₂, rfl, rfl⟩
    -- Either there is an edge between C_a and C_c (Lemma 1),
    -- or both C_a and C_c are adjacent to the two remaining tops b, d (Lemma 2).
    by_cases hedge : ∃ Q₁ ∈ TCC D (by omega) P₁, ∃ R₁ ∈ TCC D (by omega) P₂, Adj Q₁ R₁
    · obtain ⟨Q₁, hQ₁, R₁, hR₁, hadj⟩ := hedge
      obtain ⟨v, _, hconst⟩ := lemma1_edge_component hU hL hac hCa hCc hQ₁ hR₁ hadj
      rw [hconst P₁ ⟨hP₁, rfl, Relation.ReflTransGen.refl⟩ P₂ ⟨hP₂, rfl, Relation.ReflTransGen.refl⟩,
          hconst P₁' hP₁'_in P₂' hP₂'_in]
    · -- Let b, d be the two remaining alternatives in Fin 4 \ {a, c}.
      obtain ⟨b, d, hab, had, hbc, hbd, hcd, hcov⟩ := fin4_complement_pair a c hac
      obtain ⟨Pb, hPb, hPb_top⟩ := hMR b
      obtain ⟨Pd, hPd, hPd_top⟩ := hMR d
      have hCb : IsTCC D (by omega) b (TCC D (by omega) Pb) := ⟨Pb, hPb, hPb_top, rfl⟩
      have hCd : IsTCC D (by omega) d (TCC D (by omega) Pd) := ⟨Pd, hPd, hPd_top, rfl⟩
      -- Extract the two distinct neighbours of C_a: must be {b, d}.
      obtain ⟨Q₁, hQ₁, R₁, hR₁, Q₂, hQ₂, R₂, hR₂, hadj₁, hadj₂, ht₁a, ht₂a, hne₁₂⟩ :=
        hCDN.distinct_neighbours P₁ hP₁
      have hR₁_nc : top (by omega) R₁ ≠ c := fun h =>
        hedge ⟨Q₁, hQ₁, R₁, m4_unique_tcc hCDN hP₂ hR₁ h.symm, hadj₁⟩
      have hR₂_nc : top (by omega) R₂ ≠ c := fun h =>
        hedge ⟨Q₂, hQ₂, R₂, m4_unique_tcc hCDN hP₂ hR₂ h.symm, hadj₂⟩
      have hR_pair_a :
          (∃ Q ∈ TCC D (by omega) P₁, ∃ R ∈ TCC D (by omega) Pb, Adj Q R) ∧
          (∃ Q ∈ TCC D (by omega) P₁, ∃ R ∈ TCC D (by omega) Pd, Adj Q R) := by
        rcases hcov (top (by omega) R₁) ht₁a hR₁_nc with h1b | h1d <;>
        rcases hcov (top (by omega) R₂) ht₂a hR₂_nc with h2b | h2d
        · exact absurd (h1b.trans h2b.symm) hne₁₂
        · exact ⟨⟨Q₁, hQ₁, R₁, m4_unique_tcc hCDN hPb hR₁ (hPb_top.trans h1b.symm), hadj₁⟩,
                 ⟨Q₂, hQ₂, R₂, m4_unique_tcc hCDN hPd hR₂ (hPd_top.trans h2d.symm), hadj₂⟩⟩
        · exact ⟨⟨Q₂, hQ₂, R₂, m4_unique_tcc hCDN hPb hR₂ (hPb_top.trans h2b.symm), hadj₂⟩,
                 ⟨Q₁, hQ₁, R₁, m4_unique_tcc hCDN hPd hR₁ (hPd_top.trans h1d.symm), hadj₁⟩⟩
        · exact absurd (h1d.trans h2d.symm) hne₁₂
      -- Extract the two distinct neighbours of C_c: must be {b, d}.
      obtain ⟨S₁, hS₁, T₁, hT₁, S₂, hS₂, T₂, hT₂, hadj₃, hadj₄, ht₁c, ht₂c, hne₃₄⟩ :=
        hCDN.distinct_neighbours P₂ hP₂
      have hT₁_na : top (by omega) T₁ ≠ a := fun h =>
        hedge ⟨T₁, m4_unique_tcc hCDN hP₁ hT₁ h.symm, S₁, hS₁, Adj_symm hadj₃⟩
      have hT₂_na : top (by omega) T₂ ≠ a := fun h =>
        hedge ⟨T₂, m4_unique_tcc hCDN hP₁ hT₂ h.symm, S₂, hS₂, Adj_symm hadj₄⟩
      have hT_pair_c :
          (∃ S ∈ TCC D (by omega) P₂, ∃ T ∈ TCC D (by omega) Pb, Adj S T) ∧
          (∃ S ∈ TCC D (by omega) P₂, ∃ T ∈ TCC D (by omega) Pd, Adj S T) := by
        rcases hcov (top (by omega) T₁) hT₁_na ht₁c with h1b | h1d <;>
        rcases hcov (top (by omega) T₂) hT₂_na ht₂c with h2b | h2d
        · exact absurd (h1b.trans h2b.symm) hne₃₄
        · exact ⟨⟨S₁, hS₁, T₁, m4_unique_tcc hCDN hPb hT₁ (hPb_top.trans h1b.symm), hadj₃⟩,
                 ⟨S₂, hS₂, T₂, m4_unique_tcc hCDN hPd hT₂ (hPd_top.trans h2d.symm), hadj₄⟩⟩
        · exact ⟨⟨S₂, hS₂, T₂, m4_unique_tcc hCDN hPb hT₂ (hPb_top.trans h2b.symm), hadj₄⟩,
                 ⟨S₁, hS₁, T₁, m4_unique_tcc hCDN hPd hT₁ (hPd_top.trans h1d.symm), hadj₃⟩⟩
        · exact absurd (h1d.trans h2d.symm) hne₃₄
      obtain ⟨⟨Qa, hQa, Rb, hRb, hadj_ab⟩, ⟨Qa', hQa', Rd, hRd, hadj_ad⟩⟩ := hR_pair_a
      obtain ⟨⟨Sc, hSc, Tb, hTb, hadj_cb⟩, ⟨Sc', hSc', Td, hTd, hadj_cd⟩⟩ := hT_pair_c
      obtain ⟨v, _, hconst⟩ := lemma2_two_path hU hL hab hac had hbc hbd hcd
        hCa hCb hCc hCd hQa hRb hadj_ab hQa' hRd hadj_ad hSc hTb hadj_cb hSc' hTd hadj_cd
      rw [hconst P₁ ⟨hP₁, rfl, Relation.ReflTransGen.refl⟩ P₂ ⟨hP₂, rfl, Relation.ReflTransGen.refl⟩,
          hconst P₁' hP₁'_in P₂' hP₂'_in]

end Corollaries

#print axioms PandaPramanik.lemma0_top_entry_left
#print axioms PandaPramanik.lemma0_top_entry_right
#print axioms PandaPramanik.lemma1_edge_component
#print axioms PandaPramanik.lemma2_two_path
#print axioms PandaPramanik.corollary_m3_n2
#print axioms PandaPramanik.corollary_m4_n2

end PandaPramanik
