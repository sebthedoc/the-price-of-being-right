/-
Malik and Mishra, "Pareto efficient combinatorial auctions: dichotomous preferences without
quasilinearity" (arXiv:2009.12114v1), Remark 1: what happens with three bidders and more than
two objects.

`no_desirable_wp` (the main statement): `R0` has objects `a`, `c` with
`0 < WP(a, 0) < WP(c, 0) = WP(all objects, 0)` and strict positive income effect between `a` and `c`
(`WP(X, 0)` is the willingness to pay for `X` at payment 0). Then no desirable mechanism exists for
three bidders and at least three objects. This covers every preference that is unit demand in the
article's sense (a condition on willingness to pay at nonnegative utility levels only) and meets the
article's other conditions. `no_desirable_of_zero_level` is the same result in a slightly more general
form.

`necessary_balance`: for any `R0` with two goods `a`, `b` whose bundle has willingness to pay below
the sum of the two, a desirable mechanism can only exist if `R0` is indifferent between two particular
outcomes.

`no_desirable_of_enough` and `no_desirable_unit_demand` are weaker special cases. The latter assumes
that a bundle is worth as much as its best object at every payment, which is more than the article's
notion of unit demand asks.

The conjecture of Remark 1 for three bidders is not settled here.
-/
import Mathlib

set_option autoImplicit false

namespace ThreeBidders

variable {M : Type} [Fintype M] [DecidableEq M]

/-- A preference of a bidder. `dich B v`: any bundle containing `B` is worth `v`, any other is
worthless, and utility is quasilinear. `r0`: the one further preference. -/
inductive Ty (M : Type) where
  | dich (B : Finset M) (v : ℝ) (hB : B.Nonempty) (hv : 0 < v)
  | r0

/-- A classical preference: `u X t` is the utility of bundle `X` at payment `t`. The empty bundle
is normalised to `-t`. -/
structure Pref (M : Type) where
  u : Finset M → ℝ → ℝ
  empty : ∀ t, u ∅ t = -t
  anti : ∀ X, StrictAnti (u X)
  surj : ∀ X, Function.Surjective (u X)
  mono : ∀ X Y : Finset M, X ⊆ Y → ∀ t, u X t ≤ u Y t

/-- The utility of a bidder with preference `T` from bundle `X` at payment `t`. -/
def util (R : Pref M) : Ty M → Finset M → ℝ → ℝ
  | .dich B v _ _, X, t => (if B ⊆ X then v else 0) - t
  | .r0, X, t => R.u X t

/-- No object is given twice. -/
def Feasible (g : Fin 3 → Finset M) : Prop := ∀ i j, i ≠ j → Disjoint (g i) (g j)

structure Mech (M : Type) where
  f : (Fin 3 → Ty M) → Fin 3 → Finset M
  p : (Fin 3 → Ty M) → Fin 3 → ℝ

/-- The four properties of the article. -/
structure Desirable (R : Pref M) (μ : Mech M) : Prop where
  feas : ∀ θ, Feasible (μ.f θ)
  dsic : ∀ θ i (T : Ty M),
    util R (θ i) (μ.f (Function.update θ i T) i) (μ.p (Function.update θ i T) i)
      ≤ util R (θ i) (μ.f θ i) (μ.p θ i)
  ir : ∀ θ i, util R (θ i) ∅ 0 ≤ util R (θ i) (μ.f θ i) (μ.p θ i)
  nosub : ∀ θ i, 0 ≤ μ.p θ i
  pareto : ∀ θ (g : Fin 3 → Finset M) (q : Fin 3 → ℝ), Feasible g →
    (∀ i, util R (θ i) (μ.f θ i) (μ.p θ i) ≤ util R (θ i) (g i) (q i)) →
    ∑ i, q i ≤ ∑ i, μ.p θ i

variable {R : Pref M} {μ : Mech M}

def prof (x y z : Ty M) : Fin 3 → Ty M := ![x, y, z]

lemma update0 (x x' y z : Ty M) : Function.update (prof x y z) 0 x' = prof x' y z := by
  funext i; fin_cases i <;> simp [prof, Function.update]

lemma update1 (x y y' z : Ty M) : Function.update (prof x y z) 1 y' = prof x y' z := by
  funext i; fin_cases i <;> simp [prof, Function.update]

lemma update2 (x y z z' : Ty M) : Function.update (prof x y z) 2 z' = prof x y z' := by
  funext i; fin_cases i <;> simp [prof, Function.update]

lemma feasible3 (A B C : Finset M) (h1 : Disjoint A B) (h2 : Disjoint A C) (h3 : Disjoint B C) :
    Feasible (M := M) ![A, B, C] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [disjoint_comm]

/-- A dichotomous bidder pays at most the value, and pays nothing when not served. -/
lemma dich_pay (h : Desirable R μ) (θ : Fin 3 → Ty M) (i : Fin 3) (B : Finset M) (v : ℝ)
    (hB : B.Nonempty) (hv : 0 < v) (hθ : θ i = .dich B v hB hv) :
    (B ⊆ μ.f θ i → μ.p θ i ≤ v) ∧ (¬ B ⊆ μ.f θ i → μ.p θ i = 0) := by
  have hir := h.ir θ i
  have hns := h.nosub θ i
  have h0 : ¬ B ⊆ (∅ : Finset M) := by
    intro hc
    exact hB.ne_empty (Finset.subset_empty.mp hc)
  rw [hθ] at hir
  simp only [util, if_neg h0] at hir
  constructor
  · intro hs; rw [if_pos hs] at hir; linarith
  · intro hs; rw [if_neg hs] at hir; linarith

/-- Among three dichotomous bidders the allocation maximises the total value. -/
lemma welfare (h : Desirable R μ) (θ : Fin 3 → Ty M) (hθ : ∀ i, θ i ≠ .r0)
    (g : Fin 3 → Finset M) (hg : Feasible g) :
    ∑ i, util R (θ i) (g i) 0 ≤ ∑ i, util R (θ i) (μ.f θ i) 0 := by
  have key : ∀ (T : Ty M), T ≠ .r0 → ∀ X t, util R T X t = util R T X 0 - t := by
    intro T hT X t
    cases T with
    | dich B v hB hv => simp [util]
    | r0 => exact absurd rfl hT
  have := h.pareto θ g
    (fun i => μ.p θ i + (util R (θ i) (g i) 0 - util R (θ i) (μ.f θ i) 0)) hg (by
      intro i
      rw [key _ (hθ i) (g i), key _ (hθ i) (μ.f θ i) (μ.p θ i)]
      linarith)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at this
  linarith

/-- `welfare`, written out for three reports. -/
lemma welfare3 (h : Desirable R μ) (x y z : Ty M) (hx : x ≠ .r0) (hy : y ≠ .r0)
    (hz : z ≠ .r0) (A B C : Finset M) (h1 : Disjoint A B) (h2 : Disjoint A C)
    (h3 : Disjoint B C) :
    util R x A 0 + util R y B 0 + util R z C 0
      ≤ util R x (μ.f (prof x y z) 0) 0 + util R y (μ.f (prof x y z) 1) 0
        + util R z (μ.f (prof x y z) 2) 0 := by
  have := welfare h (prof x y z) (by
    intro i; fin_cases i <;> assumption) ![A, B, C] (feasible3 _ _ _ h1 h2 h3)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at this
  exact this

/-! ### Reporting `R0` and reporting a dichotomous preference

`θ1`, `θ2` are fixed dichotomous reports of bidders 1 and 2 (or 0 and 2). -/

/-- Bidder `i` reports `R0` and gets `X` at price `t`. If a dichotomous bidder wanting `B ⊆ X`
with value `v` in that place is never served, then `v ≤ t`. -/
lemma price_ge (h : Desirable R μ) (θ : Fin 3 → Ty M) (i : Fin 3) (hθ : θ i = .r0)
    (B : Finset M) (hB : B.Nonempty) (hsub : B ⊆ μ.f θ i) (L : ℝ) (hL : 0 ≤ μ.p θ i)
    (hlose : ∀ v (hv : 0 < v), v < L →
      ¬ B ⊆ μ.f (Function.update θ i (.dich B v hB hv)) i) :
    L ≤ μ.p θ i := by
  by_contra hc
  push Not at hc
  obtain ⟨v, hv1, hv2⟩ := exists_between hc
  have hv : 0 < v := lt_of_le_of_lt hL hv1
  set θ' := Function.update θ i (.dich B v hB hv) with hθ'
  have hi : θ' i = .dich B v hB hv := by simp [hθ']
  have hd := h.dsic θ' i .r0
  have hback : Function.update θ' i Ty.r0 = θ := by
    rw [hθ', Function.update_idem, ← hθ, Function.update_eq_self]
  rw [hback, hi] at hd
  have hl : ¬ B ⊆ μ.f θ' i := hlose v hv hv2
  have h0 := (dich_pay h θ' i B v hB hv hi).2 hl
  simp only [util, if_pos hsub, if_neg hl, h0] at hd
  linarith

/-- If a dichotomous bidder wanting `B` in place `i` is served whenever the value exceeds `L`,
then an `R0` bidder in that place is at least as well off as with `B` at price `L`. -/
lemma menu_ge (h : Desirable R μ) (θ : Fin 3 → Ty M) (i : Fin 3) (hθ : θ i = .r0)
    (B : Finset M) (hB : B.Nonempty) (L : ℝ) (hL : 0 ≤ L)
    (hwin : ∀ v (hv : 0 < v), L < v →
      B ⊆ μ.f (Function.update θ i (.dich B v hB hv)) i) :
    R.u B L ≤ R.u (μ.f θ i) (μ.p θ i) := by
  have hv1 : 0 < L + 1 := by linarith
  set θ1 := Function.update θ i (.dich B (L + 1) hB hv1) with hθ1
  have hi1 : θ1 i = .dich B (L + 1) hB hv1 := by simp [hθ1]
  have hw1 := hwin (L + 1) hv1 (by linarith)
  -- the price paid by the winner is at most `L`
  have hp : μ.p θ1 i ≤ L := by
    by_contra hc
    push Not at hc
    obtain ⟨v, hv3, hv4⟩ := exists_between (lt_min hc (by linarith : L < L + 1))
    have hv : 0 < v := lt_of_le_of_lt hL hv3
    have hd := h.dsic θ1 i (.dich B v hB hv)
    have e : Function.update θ1 i (.dich B v hB hv)
        = Function.update θ i (.dich B v hB hv) := by
      rw [hθ1, Function.update_idem]
    rw [e, hi1] at hd
    have hw := hwin v hv hv3
    have hq := (dich_pay h (Function.update θ i (.dich B v hB hv)) i B v hB hv
      (by simp)).1 hw
    have hw1' : B ⊆ μ.f θ1 i := hw1
    simp only [util, if_pos hw, if_pos hw1'] at hd
    have := lt_of_lt_of_le hv4 (min_le_left _ _)
    linarith
  have hd := h.dsic θ i (.dich B (L + 1) hB hv1)
  rw [hθ, ← hθ1] at hd
  simp only [util] at hd
  calc R.u B L ≤ R.u (μ.f θ1 i) L := R.mono _ _ hw1 L
    _ ≤ R.u (μ.f θ1 i) (μ.p θ1 i) := (R.anti _).antitone hp
    _ ≤ R.u (μ.f θ i) (μ.p θ i) := hd

/-! ### Theorem A -/

/-- Strict positive income effect between the objects `a` and `c`, as in Definition 9 of the
article, in the direction that is used. -/
def IncomeEffect (R : Pref M) (a c : M) : Prop :=
  ∀ t t' δ : ℝ, t < t' → R.u {c} t' = R.u {a} t → 0 < δ → R.u {a} (t - δ) < R.u {c} (t' - δ)

theorem no_desirable_of_enough (R : Pref M) (a c b : M) (hac : a ≠ c) (hba : b ≠ a)
    (hbc : b ≠ c)
    (henough : ∀ X : Finset M, c ∈ X → ∀ t, 0 < t → R.u X t = R.u {c} t)
    (hworse : R.u {a} 0 < R.u {c} 0) (hgood : 0 < R.u {a} 0)
    (hinc : IncomeEffect R a c) :
    ¬ ∃ μ : Mech M, Desirable R μ := by
  rintro ⟨μ, h⟩
  -- `q`: what `c` costs to be as good as `a` for free
  obtain ⟨q, hq⟩ := R.surj {c} (R.u {a} 0)
  have hq0 : 0 < q := by
    by_contra hc
    have := (R.anti {c}).antitone (not_lt.mp hc)
    linarith
  obtain ⟨γ, hγ⟩ := R.surj {c} 0
  have hqγ : q < γ := by
    by_contra hc
    have := (R.anti {c}).antitone (not_lt.mp hc)
    linarith
  obtain ⟨V, hqV, hVγ⟩ := exists_between hqγ
  have hV : 0 < V := lt_trans hq0 hqV
  set lam := R.u {c} V with hlam
  have hlam0 : 0 < lam := by have := R.anti {c} hVγ; linarith
  have hlama : lam < R.u {a} 0 := by have := R.anti {c} hqV; linarith
  obtain ⟨pa, hpa⟩ := R.surj {a} lam
  have hpa0 : 0 < pa := by
    by_contra hc
    have := (R.anti {a}).antitone (not_lt.mp hc)
    linarith
  -- the income effect
  have hkey : V - q < pa := by
    have h1 : R.u {c} (q + pa) < lam := by
      by_contra hc
      push Not at hc
      obtain ⟨r, hr⟩ := R.surj {c} (R.u {a} pa)
      have hr1 : q + pa ≤ r := by
        by_contra hc'
        have := R.anti {c} (not_le.mp hc')
        linarith
      have := hinc pa r pa (by linarith) hr hpa0
      rw [sub_self] at this
      have := (R.anti {c}).antitone (show q ≤ r - pa by linarith)
      linarith
    by_contra hc
    have := (R.anti {c}).antitone (show q + pa ≤ V by linarith)
    linarith
  have hVq : 0 < V - q := by linarith
  obtain ⟨w, hw1, hw2⟩ := exists_between (lt_min hkey (show V - q < V by linarith))
  obtain ⟨w', hw'1, hw'2⟩ := exists_between hw1
  have hwpa : w < pa := lt_of_lt_of_le hw2 (min_le_left _ _)
  have hwV : w < V := lt_of_lt_of_le hw2 (min_le_right _ _)
  have hw : 0 < w := by linarith
  have hw' : 0 < w' := by linarith
  -- the bundles
  set K : Finset M := Finset.univ.erase a with hK
  set Y : Finset M := Finset.univ.erase c with hY
  have hKne : K.Nonempty := ⟨c, by simp [hK, Ne.symm hac]⟩
  have hYne : Y.Nonempty := ⟨a, by simp [hY, hac]⟩
  have haY : a ∈ Y := by simp [hY, hac]
  have hcK : c ∈ K := by simp [hK, Ne.symm hac]
  have hbK : b ∈ K := by simp [hK, hba]
  have hbY : b ∈ Y := by simp [hY, hbc]
  have hsa : ({a} : Finset M).Nonempty := Finset.singleton_nonempty _
  have hsc : ({c} : Finset M).Nonempty := Finset.singleton_nonempty _
  set d1 : Ty M := .dich K V hKne hV with hd1
  set d2 : Ty M := .dich {a} w hsa hw with hd2
  set d2' : Ty M := .dich Y w' hYne hw' with hd2'
  -- Step A: against `K : V` and `{a} : w`, the R0 bidder gets `a` alone
  have stepA : a ∈ μ.f (prof .r0 d1 d2) 0 := by
    set θ := prof (M := M) .r0 d1 d2 with hθ
    have h0 : θ 0 = .r0 := rfl
    have hmenu : R.u {a} w ≤ R.u (μ.f θ 0) (μ.p θ 0) := by
      refine menu_ge h θ 0 h0 {a} hsa w hw.le ?_
      intro v hv hwv
      rw [hθ, update0]
      by_contra hc
      have hc' : a ∉ μ.f (prof (.dich {a} v hsa hv) d1 d2) 0 := by simpa using hc
      have hK0 : ¬ K ⊆ (∅ : Finset M) := fun hh => by simpa using hh hcK
      have hf := h.feas (prof (.dich {a} v hsa hv) d1 d2)
      have w1 := welfare3 h (.dich {a} v hsa hv) d1 d2 (by simp) (by simp [hd1])
        (by simp [hd2]) {a} ∅ ∅ (by simp) (by simp) (by simp)
      have w2 := welfare3 h (.dich {a} v hsa hv) d1 d2 (by simp) (by simp [hd1])
        (by simp [hd2]) {a} K ∅ (by simp [hK]) (by simp) (by simp)
      simp only [hd1, hd2, util, Finset.singleton_subset_iff, Finset.mem_singleton,
        Finset.notMem_empty, hK0, if_true, if_false, sub_zero,
        Finset.Subset.refl] at w1 w2 hc' hf
      simp only [hc', if_false] at w1 w2
      split_ifs at w1 w2 <;> linarith
    have hlev : lam < R.u (μ.f θ 0) (μ.p θ 0) := by
      have := R.anti {a} hwpa
      linarith
    by_contra hna
    -- the bundle held does not contain `a`
    set X := μ.f θ 0 with hX
    by_cases hXe : X = ∅
    · rw [hXe, R.empty] at hlev
      have := h.nosub θ 0
      linarith
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hXe
    have hXne : X.Nonempty := ⟨x, hx⟩
    have hxa : x ≠ a := fun e => hna (e ▸ hx)
    have hXK : X ⊆ K := fun y hy => by
      have : y ≠ a := fun e => hna (e ▸ hy)
      simp [hK, this]
    have hpV : V ≤ μ.p θ 0 := by
      refine price_ge h θ 0 h0 X hXne (by rw [← hX]) V (h.nosub θ 0) ?_
      intro v hv hvV
      rw [hθ, update0]
      intro hc
      set θ' := prof (.dich X v hXne hv) d1 d2 with hθ'
      have hwel := welfare h θ' (by
        intro i; fin_cases i <;> simp [hθ', prof, hd1, hd2]) ![∅, K, {a}]
        (feasible3 _ _ _ (by simp) (by simp) (by simp [hK]))
      have hf := h.feas θ'
      have hxK : x ∈ K := hXK hx
      have h1 : ¬ K ⊆ μ.f θ' 1 := fun hh =>
        Finset.disjoint_left.mp (hf 0 1 (by decide)) (hc hx) (hh hxK)
      have hXe' : ¬ X ⊆ ∅ := fun hh => hXe (Finset.subset_empty.mp hh)
      rw [hθ'] at h1 hc
      simp [prof, hd1, hd2] at h1 hc
      simp [Fin.sum_univ_three, hθ', prof, util, hd1, hd2, hXe', h1, hc] at hwel
      split_ifs at hwel <;> linarith
    have h1 : R.u X (μ.p θ 0) ≤ R.u X V := (R.anti X).antitone hpV
    have h2 : R.u X V ≤ R.u K V := R.mono _ _ hXK V
    have h3 : R.u K V = lam := henough K hcK V hV
    linarith
  -- so bidder 2, who wants `a`, is not served and pays nothing
  have hlose : ¬ ({a} : Finset M) ⊆ μ.f (prof .r0 d1 d2) 2 := by
    rw [Finset.singleton_subset_iff]
    exact Finset.disjoint_left.mp (h.feas _ 0 2 (by decide)) stepA
  -- Step B: against `K : V` and `Y : w'`, bidder 2 is served
  have stepB : Y ⊆ μ.f (prof .r0 d1 d2') 2 := by
    set θ := prof (M := M) .r0 d1 d2' with hθ
    have h0 : θ 0 = .r0 := rfl
    have hVw : 0 ≤ V - w' := by linarith
    have hmenu : R.u {c} (V - w') ≤ R.u (μ.f θ 0) (μ.p θ 0) := by
      refine menu_ge h θ 0 h0 {c} hsc (V - w') hVw ?_
      intro v hv hwv
      rw [hθ, update0]
      by_contra hc
      set θ' := prof (.dich {c} v hsc hv) d1 d2' with hθ'
      have hwel := welfare h θ' (by
        intro i; fin_cases i <;> simp [hθ', prof, hd1, hd2']) ![{c}, ∅, Y]
        (feasible3 _ _ _ (by simp) (by simp [hY]) (by simp))
      have hK0 : ¬ K ⊆ (∅ : Finset M) := fun hc' => by simpa using hc' hcK
      rw [hθ'] at hc
      rw [Finset.singleton_subset_iff] at hc
      simp [prof, hd1, hd2'] at hc
      simp [Fin.sum_univ_three, hθ', prof, util, hd1, hd2', hK0, hc] at hwel
      have both : K ⊆ μ.f θ' 1 → Y ⊆ μ.f θ' 2 → False := fun h1 h2 =>
        Finset.disjoint_left.mp (h.feas θ' 1 2 (by decide)) (h1 hbK) (h2 hbY)
      simp only [hθ', prof, hd1, hd2'] at both
      split_ifs at hwel with h1 h2 h2
      · exact both h1 h2
      all_goals linarith
    have hlev : R.u {a} 0 < R.u (μ.f θ 0) (μ.p θ 0) := by
      have := R.anti {c} (show V - w' < q by linarith)
      linarith
    set X := μ.f θ 0 with hX
    have hXc : X ⊆ {c} := by
      by_contra hXc
      have hXe : X ≠ ∅ := fun e => hXc (e ▸ Finset.empty_subset _)
      have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hXe
      by_cases hXa : X ⊆ {a}
      · have h1 : R.u X (μ.p θ 0) ≤ R.u X 0 := (R.anti X).antitone (h.nosub θ 0)
        have h2 : R.u X 0 ≤ R.u {a} 0 := R.mono _ _ hXa 0
        linarith
      have hpV : V ≤ μ.p θ 0 := by
        refine price_ge h θ 0 h0 X hXne (by rw [← hX]) V (h.nosub θ 0) ?_
        intro v hv hvV
        rw [hθ, update0]
        intro hcon
        set θ' := prof (.dich X v hXne hv) d1 d2' with hθ'
        have hwel := welfare h θ' (by
          intro i; fin_cases i <;> simp [hθ', prof, hd1, hd2']) ![∅, K, ∅]
          (feasible3 _ _ _ (by simp) (by simp) (by simp))
        have hf := h.feas θ'
        have h1 : ¬ K ⊆ μ.f θ' 1 := by
          intro hh
          apply hXa
          intro y hy
          rw [Finset.mem_singleton]
          by_contra hya
          exact Finset.disjoint_left.mp (hf 0 1 (by decide)) (hcon hy)
            (hh (by simp [hK, hya]))
        have h2 : ¬ Y ⊆ μ.f θ' 2 := by
          intro hh
          apply hXc
          intro y hy
          rw [Finset.mem_singleton]
          by_contra hyc
          exact Finset.disjoint_left.mp (hf 0 2 (by decide)) (hcon hy)
            (hh (by simp [hY, hyc]))
        have hXe' : ¬ X ⊆ ∅ := fun hh => hXe (Finset.subset_empty.mp hh)
        have hY0 : ¬ Y ⊆ (∅ : Finset M) := fun hh => by simpa using hh haY
        rw [hθ'] at h1 h2 hcon
        simp [prof, hd1, hd2'] at h1 h2 hcon
        simp [Fin.sum_univ_three, hθ', prof, util, hd1, hd2', hXe', hY0, h1, h2, hcon] at hwel
        linarith
      have h1 : R.u X (μ.p θ 0) ≤ R.u X V := (R.anti X).antitone hpV
      have h2 : R.u X V ≤ R.u (insert c X) V := R.mono _ _ (Finset.subset_insert _ _) V
      have h3 : R.u (insert c X) V = lam := henough _ (Finset.mem_insert_self _ _) V hV
      linarith
    have hcX : X = {c} := by
      rcases Finset.subset_singleton_iff.mp hXc with e | e
      · rw [e, R.empty] at hlev
        have := h.nosub θ 0
        linarith
      · exact e
    by_contra hns
    have hf := h.feas θ
    have hK1 : ¬ K ⊆ μ.f θ 1 := fun hh =>
      Finset.disjoint_left.mp (hf 0 1 (by decide)) (show c ∈ X by simp [hcX]) (hh hcK)
    have hp1 : μ.p θ 1 = 0 := (dich_pay h θ 1 K V hKne hV rfl).2 hK1
    have hp2 : μ.p θ 2 = 0 := (dich_pay h θ 2 Y w' hYne hw' rfl).2 hns
    -- give `Y` to bidder 2 for the price `w'`
    have := h.pareto θ ![X, ∅, Y] ![μ.p θ 0, 0, w']
      (feasible3 _ _ _ (by simp) (by simp [hcX, hY]) (by simp)) (by
        have hK0 : ¬ K ⊆ (∅ : Finset M) := fun hc' => by simpa using hc' hcK
        intro i
        fin_cases i
        · simp [hθ, prof, util, hX]
        · show util R d1 (μ.f θ 1) (μ.p θ 1) ≤ util R d1 ∅ 0
          simp [hd1, util, hK1, hK0, hp1]
        · show util R d2' (μ.f θ 2) (μ.p θ 2) ≤ util R d2' Y w'
          simp [hd2', util, hns, hp2])
    simp [Fin.sum_univ_three, hp1, hp2] at this
    linarith
  -- bidder 2 with `{a} : w` gains by reporting `Y : w'`
  have hd := h.dsic (prof .r0 d1 d2) 2 d2'
  rw [update2] at hd
  have hp0 : μ.p (prof .r0 d1 d2) 2 = 0 := (dich_pay h _ 2 {a} w hsa hw rfl).2 hlose
  have hp' : μ.p (prof .r0 d1 d2') 2 ≤ w' := (dich_pay h _ 2 Y w' hYne hw' rfl).1 stepB
  have haf : ({a} : Finset M) ⊆ μ.f (prof .r0 d1 d2') 2 := by
    rw [Finset.singleton_subset_iff]; exact stepB haY
  have e : (prof (M := M) .r0 d1 d2) 2 = d2 := rfl
  rw [e, hd2] at hd
  simp only [util, if_pos haf] at hd
  rw [if_neg hlose, hp0] at hd
  linarith

/-! ### Theorem A' -/

/-- Like `no_desirable_of_enough`, but the only thing asked of the whole set of objects is that at
the payment where `c` is worth 0 the set of all objects is worth 0 too. Nothing is assumed at
payments where the level is positive. -/
theorem no_desirable_of_zero_level (R : Pref M) (a c b : M) (hac : a ≠ c) (hba : b ≠ a)
    (hbc : b ≠ c)
    (henough : ∀ t, R.u {c} t = 0 → R.u Finset.univ t = 0)
    (hworse : R.u {a} 0 < R.u {c} 0) (hgood : 0 < R.u {a} 0)
    (hinc : IncomeEffect R a c) :
    ¬ ∃ μ : Mech M, Desirable R μ := by
  rintro ⟨μ, h⟩
  -- `q`: what `c` costs to be as good as `a` for free
  obtain ⟨q, hq⟩ := R.surj {c} (R.u {a} 0)
  have hq0 : 0 < q := by
    by_contra hc
    have := (R.anti {c}).antitone (not_lt.mp hc)
    linarith
  obtain ⟨γ, hγ⟩ := R.surj {c} 0
  have hqγ : q < γ := by
    by_contra hc
    have := (R.anti {c}).antitone (not_lt.mp hc)
    linarith
  obtain ⟨V, hVdef⟩ : ∃ V, V = γ := ⟨γ, rfl⟩
  have hqV : q < V := hVdef ▸ hqγ
  have hV : 0 < V := lt_trans hq0 hqV
  set lam := R.u {c} V with hlam
  have hlam0 : lam = 0 := by rw [hlam, hVdef, hγ]
  have hlama : lam < R.u {a} 0 := by linarith
  have htop : ∀ X : Finset M, R.u X V ≤ lam := by
    intro X
    have h1 := R.mono X _ (Finset.subset_univ X) V
    have h2 := henough V (by rw [← hlam]; exact hlam0)
    linarith
  obtain ⟨pa, hpa⟩ := R.surj {a} lam
  have hpa0 : 0 < pa := by
    by_contra hc
    have := (R.anti {a}).antitone (not_lt.mp hc)
    linarith
  -- the income effect
  have hkey : V - q < pa := by
    have h1 : R.u {c} (q + pa) < lam := by
      by_contra hc
      push Not at hc
      obtain ⟨r, hr⟩ := R.surj {c} (R.u {a} pa)
      have hr1 : q + pa ≤ r := by
        by_contra hc'
        have := R.anti {c} (not_le.mp hc')
        linarith
      have := hinc pa r pa (by linarith) hr hpa0
      rw [sub_self] at this
      have := (R.anti {c}).antitone (show q ≤ r - pa by linarith)
      linarith
    by_contra hc
    have := (R.anti {c}).antitone (show q + pa ≤ V by linarith)
    linarith
  have hVq : 0 < V - q := by linarith
  obtain ⟨w, hw1, hw2⟩ := exists_between (lt_min hkey (show V - q < V by linarith))
  obtain ⟨w', hw'1, hw'2⟩ := exists_between hw1
  have hwpa : w < pa := lt_of_lt_of_le hw2 (min_le_left _ _)
  have hwV : w < V := lt_of_lt_of_le hw2 (min_le_right _ _)
  have hw : 0 < w := by linarith
  have hw' : 0 < w' := by linarith
  -- the bundles
  set K : Finset M := Finset.univ.erase a with hK
  set Y : Finset M := Finset.univ.erase c with hY
  have hKne : K.Nonempty := ⟨c, by simp [hK, Ne.symm hac]⟩
  have hYne : Y.Nonempty := ⟨a, by simp [hY, hac]⟩
  have haY : a ∈ Y := by simp [hY, hac]
  have hcK : c ∈ K := by simp [hK, Ne.symm hac]
  have hbK : b ∈ K := by simp [hK, hba]
  have hbY : b ∈ Y := by simp [hY, hbc]
  have hsa : ({a} : Finset M).Nonempty := Finset.singleton_nonempty _
  have hsc : ({c} : Finset M).Nonempty := Finset.singleton_nonempty _
  set d1 : Ty M := .dich K V hKne hV with hd1
  set d2 : Ty M := .dich {a} w hsa hw with hd2
  set d2' : Ty M := .dich Y w' hYne hw' with hd2'
  -- Step A: against `K : V` and `{a} : w`, the R0 bidder gets `a` alone
  have stepA : a ∈ μ.f (prof .r0 d1 d2) 0 := by
    set θ := prof (M := M) .r0 d1 d2 with hθ
    have h0 : θ 0 = .r0 := rfl
    have hmenu : R.u {a} w ≤ R.u (μ.f θ 0) (μ.p θ 0) := by
      refine menu_ge h θ 0 h0 {a} hsa w hw.le ?_
      intro v hv hwv
      rw [hθ, update0]
      by_contra hc
      have hc' : a ∉ μ.f (prof (.dich {a} v hsa hv) d1 d2) 0 := by simpa using hc
      have hK0 : ¬ K ⊆ (∅ : Finset M) := fun hh => by simpa using hh hcK
      have hf := h.feas (prof (.dich {a} v hsa hv) d1 d2)
      have w1 := welfare3 h (.dich {a} v hsa hv) d1 d2 (by simp) (by simp [hd1])
        (by simp [hd2]) {a} ∅ ∅ (by simp) (by simp) (by simp)
      have w2 := welfare3 h (.dich {a} v hsa hv) d1 d2 (by simp) (by simp [hd1])
        (by simp [hd2]) {a} K ∅ (by simp [hK]) (by simp) (by simp)
      simp only [hd1, hd2, util, Finset.singleton_subset_iff, Finset.mem_singleton,
        Finset.notMem_empty, hK0, if_true, if_false, sub_zero,
        Finset.Subset.refl] at w1 w2 hc' hf
      simp only [hc', if_false] at w1 w2
      split_ifs at w1 w2 <;> linarith
    have hlev : lam < R.u (μ.f θ 0) (μ.p θ 0) := by
      have := R.anti {a} hwpa
      linarith
    by_contra hna
    -- the bundle held does not contain `a`
    set X := μ.f θ 0 with hX
    by_cases hXe : X = ∅
    · rw [hXe, R.empty] at hlev
      have := h.nosub θ 0
      linarith
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hXe
    have hXne : X.Nonempty := ⟨x, hx⟩
    have hxa : x ≠ a := fun e => hna (e ▸ hx)
    have hXK : X ⊆ K := fun y hy => by
      have : y ≠ a := fun e => hna (e ▸ hy)
      simp [hK, this]
    have hpV : V ≤ μ.p θ 0 := by
      refine price_ge h θ 0 h0 X hXne (by rw [← hX]) V (h.nosub θ 0) ?_
      intro v hv hvV
      rw [hθ, update0]
      intro hc
      set θ' := prof (.dich X v hXne hv) d1 d2 with hθ'
      have hwel := welfare h θ' (by
        intro i; fin_cases i <;> simp [hθ', prof, hd1, hd2]) ![∅, K, {a}]
        (feasible3 _ _ _ (by simp) (by simp) (by simp [hK]))
      have hf := h.feas θ'
      have hxK : x ∈ K := hXK hx
      have h1 : ¬ K ⊆ μ.f θ' 1 := fun hh =>
        Finset.disjoint_left.mp (hf 0 1 (by decide)) (hc hx) (hh hxK)
      have hXe' : ¬ X ⊆ ∅ := fun hh => hXe (Finset.subset_empty.mp hh)
      rw [hθ'] at h1 hc
      simp [prof, hd1, hd2] at h1 hc
      simp [Fin.sum_univ_three, hθ', prof, util, hd1, hd2, hXe', h1, hc] at hwel
      split_ifs at hwel <;> linarith
    have h1 : R.u X (μ.p θ 0) ≤ R.u X V := (R.anti X).antitone hpV
    have h2 := htop X
    linarith
  -- so bidder 2, who wants `a`, is not served and pays nothing
  have hlose : ¬ ({a} : Finset M) ⊆ μ.f (prof .r0 d1 d2) 2 := by
    rw [Finset.singleton_subset_iff]
    exact Finset.disjoint_left.mp (h.feas _ 0 2 (by decide)) stepA
  -- Step B: against `K : V` and `Y : w'`, bidder 2 is served
  have stepB : Y ⊆ μ.f (prof .r0 d1 d2') 2 := by
    set θ := prof (M := M) .r0 d1 d2' with hθ
    have h0 : θ 0 = .r0 := rfl
    have hVw : 0 ≤ V - w' := by linarith
    have hmenu : R.u {c} (V - w') ≤ R.u (μ.f θ 0) (μ.p θ 0) := by
      refine menu_ge h θ 0 h0 {c} hsc (V - w') hVw ?_
      intro v hv hwv
      rw [hθ, update0]
      by_contra hc
      set θ' := prof (.dich {c} v hsc hv) d1 d2' with hθ'
      have hwel := welfare h θ' (by
        intro i; fin_cases i <;> simp [hθ', prof, hd1, hd2']) ![{c}, ∅, Y]
        (feasible3 _ _ _ (by simp) (by simp [hY]) (by simp))
      have hK0 : ¬ K ⊆ (∅ : Finset M) := fun hc' => by simpa using hc' hcK
      rw [hθ'] at hc
      rw [Finset.singleton_subset_iff] at hc
      simp [prof, hd1, hd2'] at hc
      simp [Fin.sum_univ_three, hθ', prof, util, hd1, hd2', hK0, hc] at hwel
      have both : K ⊆ μ.f θ' 1 → Y ⊆ μ.f θ' 2 → False := fun h1 h2 =>
        Finset.disjoint_left.mp (h.feas θ' 1 2 (by decide)) (h1 hbK) (h2 hbY)
      simp only [hθ', prof, hd1, hd2'] at both
      split_ifs at hwel with h1 h2 h2
      · exact both h1 h2
      all_goals linarith
    have hlev : R.u {a} 0 < R.u (μ.f θ 0) (μ.p θ 0) := by
      have := R.anti {c} (show V - w' < q by linarith)
      linarith
    set X := μ.f θ 0 with hX
    have hXc : X ⊆ {c} := by
      by_contra hXc
      have hXe : X ≠ ∅ := fun e => hXc (e ▸ Finset.empty_subset _)
      have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hXe
      by_cases hXa : X ⊆ {a}
      · have h1 : R.u X (μ.p θ 0) ≤ R.u X 0 := (R.anti X).antitone (h.nosub θ 0)
        have h2 : R.u X 0 ≤ R.u {a} 0 := R.mono _ _ hXa 0
        linarith
      have hpV : V ≤ μ.p θ 0 := by
        refine price_ge h θ 0 h0 X hXne (by rw [← hX]) V (h.nosub θ 0) ?_
        intro v hv hvV
        rw [hθ, update0]
        intro hcon
        set θ' := prof (.dich X v hXne hv) d1 d2' with hθ'
        have hwel := welfare h θ' (by
          intro i; fin_cases i <;> simp [hθ', prof, hd1, hd2']) ![∅, K, ∅]
          (feasible3 _ _ _ (by simp) (by simp) (by simp))
        have hf := h.feas θ'
        have h1 : ¬ K ⊆ μ.f θ' 1 := by
          intro hh
          apply hXa
          intro y hy
          rw [Finset.mem_singleton]
          by_contra hya
          exact Finset.disjoint_left.mp (hf 0 1 (by decide)) (hcon hy)
            (hh (by simp [hK, hya]))
        have h2 : ¬ Y ⊆ μ.f θ' 2 := by
          intro hh
          apply hXc
          intro y hy
          rw [Finset.mem_singleton]
          by_contra hyc
          exact Finset.disjoint_left.mp (hf 0 2 (by decide)) (hcon hy)
            (hh (by simp [hY, hyc]))
        have hXe' : ¬ X ⊆ ∅ := fun hh => hXe (Finset.subset_empty.mp hh)
        have hY0 : ¬ Y ⊆ (∅ : Finset M) := fun hh => by simpa using hh haY
        rw [hθ'] at h1 h2 hcon
        simp [prof, hd1, hd2'] at h1 h2 hcon
        simp [Fin.sum_univ_three, hθ', prof, util, hd1, hd2', hXe', hY0, h1, h2, hcon] at hwel
        linarith
      have h1 : R.u X (μ.p θ 0) ≤ R.u X V := (R.anti X).antitone hpV
      have h2 := htop X
      linarith
    have hcX : X = {c} := by
      rcases Finset.subset_singleton_iff.mp hXc with e | e
      · rw [e, R.empty] at hlev
        have := h.nosub θ 0
        linarith
      · exact e
    by_contra hns
    have hf := h.feas θ
    have hK1 : ¬ K ⊆ μ.f θ 1 := fun hh =>
      Finset.disjoint_left.mp (hf 0 1 (by decide)) (show c ∈ X by simp [hcX]) (hh hcK)
    have hp1 : μ.p θ 1 = 0 := (dich_pay h θ 1 K V hKne hV rfl).2 hK1
    have hp2 : μ.p θ 2 = 0 := (dich_pay h θ 2 Y w' hYne hw' rfl).2 hns
    -- give `Y` to bidder 2 for the price `w'`
    have := h.pareto θ ![X, ∅, Y] ![μ.p θ 0, 0, w']
      (feasible3 _ _ _ (by simp) (by simp [hcX, hY]) (by simp)) (by
        have hK0 : ¬ K ⊆ (∅ : Finset M) := fun hc' => by simpa using hc' hcK
        intro i
        fin_cases i
        · simp [hθ, prof, util, hX]
        · show util R d1 (μ.f θ 1) (μ.p θ 1) ≤ util R d1 ∅ 0
          simp [hd1, util, hK1, hK0, hp1]
        · show util R d2' (μ.f θ 2) (μ.p θ 2) ≤ util R d2' Y w'
          simp [hd2', util, hns, hp2])
    simp [Fin.sum_univ_three, hp1, hp2] at this
    linarith
  -- bidder 2 with `{a} : w` gains by reporting `Y : w'`
  have hd := h.dsic (prof .r0 d1 d2) 2 d2'
  rw [update2] at hd
  have hp0 : μ.p (prof .r0 d1 d2) 2 = 0 := (dich_pay h _ 2 {a} w hsa hw rfl).2 hlose
  have hp' : μ.p (prof .r0 d1 d2') 2 ≤ w' := (dich_pay h _ 2 Y w' hYne hw' rfl).1 stepB
  have haf : ({a} : Finset M) ⊆ μ.f (prof .r0 d1 d2') 2 := by
    rw [Finset.singleton_subset_iff]; exact stepB haY
  have e : (prof (M := M) .r0 d1 d2) 2 = d2 := rfl
  rw [e, hd2] at hd
  simp only [util, if_pos haf] at hd
  rw [if_neg hlose, hp0] at hd
  linarith


/-- Theorem A' in terms of willingness to pay at payment 0 only: `wa`, `wc` are the willingness to
pay for `a` and `c`, `a` is a good, `wa < wc`, and the whole set of objects is worth no more than
`c`. The last condition is not an assumption of the article; unit demand implies it. -/
theorem no_desirable_wp (R : Pref M) (a c b : M) (hba : b ≠ a) (hbc : b ≠ c)
    (wa wc : ℝ) (hwa : R.u {a} wa = 0) (hwc : R.u {c} wc = 0) (hwM : R.u Finset.univ wc = 0)
    (hgood : 0 < wa) (hlt : wa < wc) (hinc : IncomeEffect R a c) :
    ¬ ∃ μ : Mech M, Desirable R μ := by
  have hac : a ≠ c := by
    intro e; rw [e] at hwa
    have := (R.anti {c}).injective (hwa.trans hwc.symm); linarith
  have hgood' : 0 < R.u {a} 0 := by have := R.anti {a} hgood; linarith
  have hworse : R.u {a} 0 < R.u {c} 0 := by
    obtain ⟨r, hr⟩ := R.surj {c} (R.u {a} wa)
    have hrc : r = wc := (R.anti {c}).injective (by rw [hr, hwa, hwc])
    have := hinc wa r wa (by linarith) hr hgood
    rw [sub_self, hrc] at this
    have := R.anti {c} (show (0:ℝ) < wc - wa by linarith)
    linarith
  refine no_desirable_of_zero_level R a c b hac hba hbc ?_ hworse hgood' hinc
  intro t ht
  have : t = wc := (R.anti {c}).injective (by rw [ht, hwc])
  rw [this]; exact hwM

/-! ### Theorem B -/

/-- Take any `R0` and two objects `a`, `b`, besides which there is a third one, where both are goods
and `WP({a,b}) < WP(a) + WP(b)` at payment 0. If a desirable
mechanism exists, then `R0` is indifferent between `a` at price `ea` and `b` at price `eb`, where
`ea` is the price at which `{a,b}` is as good as `b` for free, and `eb` the price at which `{a,b}`
is as good as `a` for free. -/
theorem necessary_balance (R : Pref M) (a b z : M) (hab : a ≠ b) (hza : z ≠ a) (hzb : z ≠ b)
    (ha : 0 < R.u {a} 0) (hb : 0 < R.u {b} 0)
    (wa wb wab ea eb : ℝ) (hwa : R.u {a} wa = 0) (hwb : R.u {b} wb = 0)
    (hwab : R.u {a, b} wab = 0) (hsub : wab < wa + wb)
    (hea : R.u {a, b} ea = R.u {b} 0) (heb : R.u {a, b} eb = R.u {a} 0)
    (hex : ∃ μ : Mech M, Desirable R μ) :
    R.u {a} ea = R.u {b} eb := by
  obtain ⟨μ, h⟩ := hex
  have le_of : ∀ (X : Finset M) (s t : ℝ), R.u X t ≤ R.u X s → s ≤ t := by
    intro X s t hst
    by_contra hc
    have := R.anti X (not_le.mp hc)
    linarith
  have lt_of : ∀ (X : Finset M) (s t : ℝ), R.u X t < R.u X s → s < t := by
    intro X s t hst
    by_contra hc
    have := (R.anti X).antitone (not_lt.mp hc)
    linarith
  have asub : ({a} : Finset M) ⊆ {a, b} := by simp
  have bsub : ({b} : Finset M) ⊆ {a, b} := by simp
  have wa0 : 0 < wa := lt_of {a} 0 wa (by linarith)
  have wb0 : 0 < wb := lt_of {b} 0 wb (by linarith)
  have wab0 : 0 < wab := lt_of {a, b} 0 wab (by
    have := R.mono _ _ asub 0; linarith)
  have ea0 : 0 ≤ ea := le_of {a, b} 0 ea (by
    have := R.mono _ _ bsub 0; linarith)
  have eb0 : 0 ≤ eb := le_of {a, b} 0 eb (by
    have := R.mono _ _ asub 0; linarith)
  -- the third bidder wants everything else, at a very high value
  set Z : Finset M := Finset.univ \ {a, b} with hZ
  have hZne : Z.Nonempty := ⟨z, by simp [hZ, hza, hzb]⟩
  set top : ℝ := R.u Finset.univ 0 with htop
  obtain ⟨tm, htm⟩ := R.surj Finset.univ 0
  have top0 : 0 ≤ top := by
    have h1 := R.mono _ _ (Finset.empty_subset (Finset.univ : Finset M)) 0
    rw [R.empty] at h1; linarith
  have tm0 : 0 ≤ tm := le_of Finset.univ 0 tm (by rw [htm, ← htop]; exact top0)
  set V : ℝ := 2 * (tm + top) + 1 with hVdef
  have hV : 0 < V := by positivity
  set d3 : Ty M := .dich Z V hZne hV with hd3
  have dZ : Disjoint ({a, b} : Finset M) Z := by rw [hZ]; exact Finset.disjoint_sdiff
  -- the bidder wanting `Z` always gets it
  have zserved : ∀ x y : Ty M,
      (x = .r0 ∨ ∃ Y v hY hv, x = .dich Y v hY hv ∧ Y ⊆ {a, b}) →
      (y = .r0 ∨ ∃ Y v hY hv, y = .dich Y v hY hv ∧ Y ⊆ {a, b}) →
      Z ⊆ μ.f (prof x y d3) 2 := by
    intro x y hx hy
    by_contra hcon
    set θ := prof x y d3 with hθ
    have key : ∀ k : Fin 3, (θ k = .r0 ∨ ∃ Y v hY hv, θ k = .dich Y v hY hv ∧ Y ⊆ {a, b}) →
        ∃ s : ℝ, util R (θ k) (μ.f θ k) (μ.p θ k) ≤ util R (θ k) (μ.f θ k ∩ {a, b}) s ∧
          μ.p θ k - (tm + top) ≤ s := by
      intro k hk
      rcases hk with hk | ⟨Y, v, hY, hv, hk, hYs⟩
      · set X := μ.f θ k with hX
        have hir := h.ir θ k
        rw [hk] at hir
        simp only [util] at hir
        rw [R.empty, neg_zero, ← hX] at hir
        have hp := h.nosub θ k
        obtain ⟨s, hs⟩ := R.surj (X ∩ {a, b}) (R.u X (μ.p θ k))
        have ptm : μ.p θ k ≤ tm := le_of Finset.univ (μ.p θ k) tm (by
          have := R.mono X _ (Finset.subset_univ _) (μ.p θ k)
          linarith)
        have levtop : R.u X (μ.p θ k) ≤ top :=
          le_trans ((R.anti X).antitone hp) (R.mono _ _ (Finset.subset_univ _) 0)
        have sge : -top ≤ s := by
          by_contra hc
          have h1 := R.anti (X ∩ {a, b}) (not_le.mp hc)
          have h2 := R.mono _ _ (Finset.empty_subset (X ∩ {a, b})) (-top)
          rw [R.empty, neg_neg] at h2
          linarith
        refine ⟨s, ?_, by linarith⟩
        rw [hk]; simp only [util]; exact hs.ge
      · refine ⟨μ.p θ k, ?_, by linarith⟩
        rw [hk]
        simp only [util]
        have : Y ⊆ μ.f θ k → Y ⊆ μ.f θ k ∩ {a, b} := fun hh => Finset.subset_inter hh hYs
        by_cases hh : Y ⊆ μ.f θ k
        · rw [if_pos hh, if_pos (this hh)]
        · rw [if_neg hh]
          split_ifs <;> linarith
    obtain ⟨s0, u0, l0⟩ := key 0 hx
    obtain ⟨s1, u1, l1⟩ := key 1 hy
    have e2 : θ 2 = d3 := rfl
    have p2 : μ.p θ 2 = 0 := (dich_pay h θ 2 Z V hZne hV e2).2 hcon
    have hf := h.feas θ
    have := h.pareto θ ![μ.f θ 0 ∩ {a, b}, μ.f θ 1 ∩ {a, b}, Z] ![s0, s1, V]
      (feasible3 _ _ _
        (Finset.disjoint_of_subset_left Finset.inter_subset_left
          (Finset.disjoint_of_subset_right Finset.inter_subset_left (hf 0 1 (by decide))))
        (Finset.disjoint_of_subset_left Finset.inter_subset_right dZ)
        (Finset.disjoint_of_subset_left Finset.inter_subset_right dZ)) (by
      intro i
      fin_cases i
      · exact u0
      · exact u1
      · show util R (θ 2) (μ.f θ 2) (μ.p θ 2) ≤ util R (θ 2) Z V
        rw [e2, hd3, p2]
        simp [util, hcon])
    simp [Fin.sum_univ_three, p2] at this
    rw [hVdef] at this
    linarith
  -- hence the other two only hold `a` and `b`
  have inab : ∀ x y : Ty M,
      (x = .r0 ∨ ∃ Y v hY hv, x = .dich Y v hY hv ∧ Y ⊆ {a, b}) →
      (y = .r0 ∨ ∃ Y v hY hv, y = .dich Y v hY hv ∧ Y ⊆ {a, b}) →
      ∀ k : Fin 3, k ≠ 2 → μ.f (prof x y d3) k ⊆ {a, b} := by
    intro x y hx hy k hk w hw
    by_contra hwab'
    have hwZ : w ∈ Z := by rw [hZ]; simp [Finset.mem_sdiff, hwab']
    exact Finset.disjoint_left.mp (h.feas _ k 2 hk) hw (zserved x y hx hy hwZ)
  have isd : ∀ (Y : Finset M) (v : ℝ) (hY : Y.Nonempty) (hv : 0 < v), Y ⊆ {a, b} →
      ((Ty.dich Y v hY hv : Ty M) = .r0 ∨ ∃ Y' v' hY' hv',
        (Ty.dich Y v hY hv : Ty M) = .dich Y' v' hY' hv' ∧ Y' ⊆ {a, b}) :=
    fun Y v hY hv hs => Or.inr ⟨Y, v, hY, hv, rfl, hs⟩
  have isr : ((Ty.r0 : Ty M) = .r0 ∨ ∃ Y v hY hv,
      (Ty.r0 : Ty M) = .dich Y v hY hv ∧ Y ⊆ {a, b}) := Or.inl rfl
  -- one dichotomous bidder `i`, one `R0` bidder `j`, and `Z : V`
  have mixed : ∀ (i j : Fin 3), (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) →
      ∀ (Y : Finset M) (hY : Y.Nonempty), Y = {a} ∨ Y = {b} ∨ Y = {a, b} →
      ∀ (e : ℝ), (Y = {a} → e = ea) → (Y = {b} → e = eb) → (Y = {a, b} → e = wab) →
      ∀ (v : ℝ) (hv : 0 < v),
      let θ := Function.update (prof .r0 .r0 d3) i (.dich Y v hY hv)
      (e < v → Y ⊆ μ.f θ i) ∧ (v < e → ¬ Y ⊆ μ.f θ i) := by
    intro i j hij Y hY hYc e he1 he2 he3 v hv θ
    have hne : j ≠ i := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hi2 : i ≠ 2 := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hj2 : j ≠ 2 := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hYs : Y ⊆ {a, b} := by
      rcases hYc with rfl | rfl | rfl
      · exact asub
      · exact bsub
      · exact subset_rfl
    have ei : θ i = .dich Y v hY hv := by simp [θ]
    have ej : θ j = .r0 := by
      simp only [θ]; rw [Function.update_of_ne hne]
      rcases hij with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    have e2 : θ 2 = d3 := by
      simp only [θ]; rw [Function.update_of_ne (Ne.symm hi2)]; rfl
    have all3 : ∀ k : Fin 3, k = i ∨ k = j ∨ k = 2 := by
      intro k
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases k <;> simp
    have hjab : μ.f θ j ⊆ {a, b} := by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have : θ = prof (.dich Y v hY hv) .r0 d3 := update0 _ _ _ _
        rw [this]; exact inab _ _ (isd Y v hY hv hYs) isr 1 (by decide)
      · have : θ = prof .r0 (.dich Y v hY hv) d3 := update1 _ _ _ _
        rw [this]; exact inab _ _ isr (isd Y v hY hv hYs) 0 (by decide)
    -- the profiles with a second dichotomous bidder `B : w` in place `j`
    have two : ∀ (B : Finset M) (hB : B.Nonempty), B ⊆ {a, b} → ∀ (w : ℝ) (hw : 0 < w),
        (Disjoint Y B ∨ v < w) →
        B ⊆ μ.f (Function.update θ j (.dich B w hB hw)) j := by
      intro B hB hBs w hw hcase
      set θ' := Function.update θ j (.dich B w hB hw) with hθ'
      have ei' : θ' i = .dich Y v hY hv := by
        rw [hθ', Function.update_of_ne (Ne.symm hne), ei]
      have ej' : θ' j = .dich B w hB hw := by rw [hθ', Function.update_self]
      have e2' : θ' 2 = d3 := by rw [hθ', Function.update_of_ne (Ne.symm hj2), e2]
      have hall : ∀ k, θ' k ≠ .r0 := by
        intro k
        rcases all3 k with rfl | rfl | rfl
        · rw [ei']; simp
        · rw [ej']; simp
        · rw [e2', hd3]; simp
      have dBZ : Disjoint B Z := Finset.disjoint_of_subset_left hBs dZ
      have dYZ : Disjoint Y Z := Finset.disjoint_of_subset_left hYs dZ
      have hf := h.feas θ' i j (Ne.symm hne)
      -- an allocation serving `Z`, `B` and possibly `Y`
      have alloc : ∀ A : Finset M, Disjoint A B → Disjoint A Z →
          util R (θ' i) A 0 + util R (θ' j) B 0 + util R (θ' 2) Z 0
          ≤ util R (θ' i) (μ.f θ' i) 0 + util R (θ' j) (μ.f θ' j) 0
            + util R (θ' 2) (μ.f θ' 2) 0 := by
        intro A dAB dAZ
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have := welfare h θ' hall ![A, B, Z] (feasible3 _ _ _ dAB dAZ dBZ)
          rw [Fin.sum_univ_three, Fin.sum_univ_three] at this
          exact this
        · have := welfare h θ' hall ![B, A, Z] (feasible3 _ _ _ dAB.symm dBZ dAZ)
          rw [Fin.sum_univ_three, Fin.sum_univ_three] at this
          have this' : util R (θ' 0) B 0 + util R (θ' 1) A 0 + util R (θ' 2) Z 0
              ≤ util R (θ' 0) (μ.f θ' 0) 0 + util R (θ' 1) (μ.f θ' 1) 0
                + util R (θ' 2) (μ.f θ' 2) 0 := this
          linarith
      by_contra hc
      rcases hcase with hd | hvw
      · have := alloc Y hd dYZ
        rw [ei', ej', e2', hd3] at this
        simp only [util, if_neg hc, Finset.Subset.refl, if_true, sub_zero] at this
        split_ifs at this <;> linarith
      · have := alloc ∅ (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
        rw [ei', ej', e2', hd3] at this
        have h0 : ¬ Y ⊆ (∅ : Finset M) := fun hh => hY.ne_empty (Finset.subset_empty.mp hh)
        simp only [util, if_neg hc, if_neg h0, Finset.Subset.refl, if_true, sub_zero] at this
        split_ifs at this <;> linarith
    constructor
    · intro hev
      by_contra hns
      have hpi : μ.p θ i = 0 := (dich_pay h θ i Y v hY hv ei).2 hns
      -- the `R0` bidder leaves `Y` alone
      have hdisj : Disjoint (μ.f θ j) Y ∧ (Y = {a, b} → μ.f θ j = ∅) := by
        set X := μ.f θ j with hX
        have costly : ∀ (B : Finset M), B.Nonempty → B ⊆ X → ¬ Disjoint Y B →
            v ≤ μ.p θ j := by
          intro B hB hBX hBY
          refine price_ge h θ j ej B hB (by rw [← hX]; exact hBX) v (h.nosub θ j) ?_
          intro w hw hwv hcon
          apply hBY
          have hBs : B ⊆ {a, b} := hBX.trans hjab
          set θ' := Function.update θ j (.dich B w hB hw) with hθ'
          have ei' : θ' i = .dich Y v hY hv := by
            rw [hθ', Function.update_of_ne (Ne.symm hne), ei]
          have ej' : θ' j = .dich B w hB hw := by rw [hθ', Function.update_self]
          have e2' : θ' 2 = d3 := by rw [hθ', Function.update_of_ne (Ne.symm hj2), e2]
          have hall : ∀ k, θ' k ≠ .r0 := by
            intro k
            rcases all3 k with rfl | rfl | rfl
            · rw [ei']; simp
            · rw [ej']; simp
            · rw [e2', hd3]; simp
          have dYZ : Disjoint Y Z := Finset.disjoint_of_subset_left hYs dZ
          by_contra hYB
          have hns' : ¬ Y ⊆ μ.f θ' i := by
            intro hh
            apply hYB
            exact Finset.disjoint_of_subset_left hh
              (Finset.disjoint_of_subset_right hcon (h.feas θ' i j (Ne.symm hne)))
          have h0 : ¬ Y ⊆ (∅ : Finset M) := fun hh => hY.ne_empty (Finset.subset_empty.mp hh)
          have alloc : util R (θ' i) Y 0 + util R (θ' j) ∅ 0 + util R (θ' 2) Z 0
              ≤ util R (θ' i) (μ.f θ' i) 0 + util R (θ' j) (μ.f θ' j) 0
                + util R (θ' 2) (μ.f θ' 2) 0 := by
            rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have := welfare h θ' hall ![Y, ∅, Z] (feasible3 _ _ _ (by simp) dYZ (by simp))
              rw [Fin.sum_univ_three, Fin.sum_univ_three] at this
              exact this
            · have := welfare h θ' hall ![∅, Y, Z] (feasible3 _ _ _ (by simp) (by simp) dYZ)
              rw [Fin.sum_univ_three, Fin.sum_univ_three] at this
              have this' : util R (θ' 0) ∅ 0 + util R (θ' 1) Y 0 + util R (θ' 2) Z 0
                  ≤ util R (θ' 0) (μ.f θ' 0) 0 + util R (θ' 1) (μ.f θ' 1) 0
                    + util R (θ' 2) (μ.f θ' 2) 0 := this
              linarith
          have hB0 : ¬ B ⊆ (∅ : Finset M) := fun hh => hB.ne_empty (Finset.subset_empty.mp hh)
          rw [ei', ej', e2', hd3] at alloc
          simp only [util, if_neg hns', if_neg hB0, if_pos hcon, Finset.Subset.refl, if_true,
            sub_zero] at alloc
          split_ifs at alloc <;> linarith
        have hir := h.ir θ j
        rw [ej] at hir
        simp only [util] at hir
        rw [R.empty, neg_zero, ← hX] at hir
        have menu : ∀ (B : Finset M) (hB : B.Nonempty), B ⊆ {a, b} → Disjoint Y B →
            R.u B 0 ≤ R.u X (μ.p θ j) :=
          fun B hB hBs hd => menu_ge h θ j ej B hB 0 le_rfl
            (fun w hw _ => two B hB hBs w hw (Or.inl hd))
        rcases hYc with hYa | hYb | hYab
        · have hee := he1 hYa
          have hd : Disjoint X Y := by
            rw [hYa, Finset.disjoint_singleton_right]
            intro haX
            have hc := costly {a} (Finset.singleton_nonempty _) (by simpa using haX)
              (by rw [hYa]; simp)
            have h1 := menu {b} (Finset.singleton_nonempty _) bsub (by rw [hYa]; simpa using hab)
            have h2 := (R.anti X).antitone hc
            have h3 := R.mono X _ hjab v
            have h4 := R.anti {a, b} (show ea < v by linarith)
            linarith
          refine ⟨hd, fun hh => ?_⟩
          have : b ∈ Y := by rw [hh]; simp
          rw [hYa, Finset.mem_singleton] at this
          exact absurd this hab.symm
        · have hee := he2 hYb
          have hd : Disjoint X Y := by
            rw [hYb, Finset.disjoint_singleton_right]
            intro hbX
            have hc := costly {b} (Finset.singleton_nonempty _) (by simpa using hbX)
              (by rw [hYb]; simp)
            have h1 := menu {a} (Finset.singleton_nonempty _) asub
              (by rw [hYb]; simpa using hab.symm)
            have h2 := (R.anti X).antitone hc
            have h3 := R.mono X _ hjab v
            have h4 := R.anti {a, b} (show eb < v by linarith)
            linarith
          refine ⟨hd, fun hh => ?_⟩
          have : a ∈ Y := by rw [hh]; simp
          rw [hYb, Finset.mem_singleton] at this
          exact absurd this hab
        · have hee := he3 hYab
          have hXe : X = ∅ := by
            by_contra hXe
            have hXne := Finset.nonempty_iff_ne_empty.mpr hXe
            have hc := costly X hXne subset_rfl (by
              rw [hYab, Finset.not_disjoint_iff]
              obtain ⟨x, hx⟩ := hXne
              exact ⟨x, hjab hx, hx⟩)
            have h2 := (R.anti X).antitone hc
            have h3 := R.mono X _ hjab v
            have h4 := R.anti {a, b} (show wab < v by linarith)
            linarith
          exact ⟨by rw [hXe]; exact Finset.disjoint_empty_left _, fun _ => hXe⟩
      -- so `Y` can be given to bidder `i` at price `v`
      have e2Z : Z ⊆ μ.f θ 2 := by
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have : θ = prof (.dich Y v hY hv) .r0 d3 := update0 _ _ _ _
          rw [this]; exact zserved _ _ (isd Y v hY hv hYs) isr
        · have : θ = prof .r0 (.dich Y v hY hv) d3 := update1 _ _ _ _
          rw [this]; exact zserved _ _ isr (isd Y v hY hv hYs)
      have dXZ : Disjoint (μ.f θ j) Z := Finset.disjoint_of_subset_left hjab dZ
      have dYZ : Disjoint Y Z := Finset.disjoint_of_subset_left hYs dZ
      have hZ0 : util R (θ 2) (μ.f θ 2) (μ.p θ 2) ≤ util R (θ 2) Z (μ.p θ 2) := by
        rw [e2, hd3]
        simp only [util, Finset.Subset.refl, if_true, if_pos e2Z, le_refl]
      have h0 : ¬ Y ⊆ (∅ : Finset M) := fun hh => hY.ne_empty (Finset.subset_empty.mp hh)
      have hYi : util R (θ i) (μ.f θ i) (μ.p θ i) ≤ util R (θ i) Y v := by
        rw [ei, hpi]
        simp only [util, if_neg hns, Finset.Subset.refl, if_true, sub_zero, sub_self, le_refl]
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := h.pareto θ ![Y, μ.f θ 1, Z] ![v, μ.p θ 1, μ.p θ 2]
          (feasible3 _ _ _ hdisj.1.symm dYZ dXZ) (by
            intro k
            fin_cases k
            · exact hYi
            · exact le_rfl
            · exact hZ0)
        simp [Fin.sum_univ_three, hpi] at this
        linarith
      · have := h.pareto θ ![μ.f θ 0, Y, Z] ![μ.p θ 0, v, μ.p θ 2]
          (feasible3 _ _ _ hdisj.1 dXZ dYZ) (by
            intro k
            fin_cases k
            · exact le_rfl
            · exact hYi
            · exact hZ0)
        simp [Fin.sum_univ_three, hpi] at this
        linarith
    · intro hve hs
      have hir := h.ir θ j
      rw [ej] at hir
      simp only [util] at hir
      rw [R.empty, neg_zero] at hir
      have dij := h.feas θ i j (Ne.symm hne)
      have menu : R.u {a, b} v ≤ R.u (μ.f θ j) (μ.p θ j) :=
        menu_ge h θ j ej {a, b} ⟨a, by simp⟩ v hv.le
          (fun w hw hvw => two {a, b} ⟨a, by simp⟩ subset_rfl w hw (Or.inr hvw))
      have dXY : Disjoint Y (μ.f θ j) := Finset.disjoint_of_subset_left hs dij
      have hp := h.nosub θ j
      have low : ∀ c : M, (∀ x ∈ μ.f θ j, x = c) → R.u (μ.f θ j) (μ.p θ j) ≤ R.u {c} 0 := by
        intro c hc
        have h1 := (R.anti (μ.f θ j)).antitone hp
        have h2 := R.mono (μ.f θ j) {c} (fun x hx => by simpa using hc x hx) 0
        linarith
      have mem2 : ∀ x ∈ μ.f θ j, x = a ∨ x = b := fun x hx => by simpa using hjab hx
      have h4 := R.anti {a, b} hve
      rcases hYc with hYa | hYb | hYab
      · rw [he1 hYa, hea] at h4
        have := low b (fun x hx => (mem2 x hx).resolve_left (fun hxa => by
          exact Finset.disjoint_left.mp dXY (show a ∈ Y by simp [hYa]) (hxa ▸ hx)))
        linarith
      · rw [he2 hYb, heb] at h4
        have := low a (fun x hx => (mem2 x hx).resolve_right (fun hxb => by
          exact Finset.disjoint_left.mp dXY (show b ∈ Y by simp [hYb]) (hxb ▸ hx)))
        linarith
      · rw [he3 hYab, hwab] at h4
        have hXe : μ.f θ j = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          exact Finset.disjoint_left.mp dXY (show x ∈ Y by rw [hYab]; exact hjab hx) hx
        rw [hXe, R.empty] at menu
        linarith
  -- both `R0` bidders, and `Z : V`
  set θ := prof (M := M) .r0 .r0 d3 with hθ
  have facts : ∀ i : Fin 3, i = 0 ∨ i = 1 →
      ∀ (Y : Finset M) (hY : Y.Nonempty), Y = {a} ∨ Y = {b} ∨ Y = {a, b} →
      ∀ (e : ℝ), 0 ≤ e → (Y = {a} → e = ea) → (Y = {b} → e = eb) → (Y = {a, b} → e = wab) →
      R.u Y e ≤ R.u (μ.f θ i) (μ.p θ i) ∧ (Y ⊆ μ.f θ i → e ≤ μ.p θ i) := by
    intro i hi Y hY hYc e e0 he1 he2 he3
    have hθi : θ i = .r0 := by rcases hi with rfl | rfl <;> rfl
    obtain ⟨j, hij⟩ : ∃ j : Fin 3, (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
      rcases hi with rfl | rfl
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    have m := mixed i j hij Y hY hYc e he1 he2 he3
    constructor
    · exact menu_ge h θ i hθi Y hY e e0 (fun v hv hev => (m v hv).1 hev)
    · intro hs
      exact price_ge h θ i hθi Y hY hs e (h.nosub θ i) (fun v hv hve => (m v hv).2 hve)
  have sa : ({a} : Finset M).Nonempty := Finset.singleton_nonempty _
  have sb : ({b} : Finset M).Nonempty := Finset.singleton_nonempty _
  have sab : ({a, b} : Finset M).Nonempty := ⟨a, by simp⟩
  have A := fun i hi => facts i hi {a} sa (Or.inl rfl) ea ea0 (fun _ => rfl)
    (fun hh => absurd (Finset.singleton_injective hh) hab)
    (fun hh => absurd (show b ∈ ({a} : Finset M) by rw [hh]; simp) (by simpa using hab.symm))
  have B := fun i hi => facts i hi {b} sb (Or.inr (Or.inl rfl)) eb eb0
    (fun hh => absurd (Finset.singleton_injective hh) hab.symm) (fun _ => rfl)
    (fun hh => absurd (show a ∈ ({b} : Finset M) by rw [hh]; simp) (by simpa using hab))
  have C := fun i hi => facts i hi {a, b} sab (Or.inr (Or.inr rfl)) wab wab0.le
    (fun hh => absurd (show b ∈ ({a} : Finset M) by rw [← hh]; simp) (by simpa using hab.symm))
    (fun hh => absurd (show a ∈ ({b} : Finset M) by rw [← hh]; simp) (by simpa using hab))
    (fun _ => rfl)
  have hsubab : ∀ k : Fin 3, k ≠ 2 → μ.f θ k ⊆ {a, b} := inab _ _ isr isr
  have s0 := hsubab 0 (by decide)
  have s1 := hsubab 1 (by decide)
  have d01 := h.feas θ 0 1 (by decide)
  have hZ2 : Z ⊆ μ.f θ 2 := zserved _ _ isr isr
  have e2 : θ 2 = d3 := rfl
  have e0 : θ 0 = .r0 := rfl
  have e1 : θ 1 = .r0 := rfl
  have hZ0 : util R (θ 2) (μ.f θ 2) (μ.p θ 2) ≤ util R (θ 2) Z (μ.p θ 2) := by
    rw [e2, hd3]
    simp only [util, Finset.Subset.refl, if_true, if_pos hZ2, le_refl]
  -- an allocation of `a` and `b` that costs the two `R0` bidders nothing in utility
  have improve : ∀ (X0 X1 : Finset M) (q0 q1 : ℝ), Disjoint X0 X1 → X0 ⊆ {a, b} →
      X1 ⊆ {a, b} → R.u (μ.f θ 0) (μ.p θ 0) ≤ R.u X0 q0 →
      R.u (μ.f θ 1) (μ.p θ 1) ≤ R.u X1 q1 → q0 + q1 ≤ μ.p θ 0 + μ.p θ 1 := by
    intro X0 X1 q0 q1 hd h0 h1 u0 u1
    have := h.pareto θ ![X0, X1, Z] ![q0, q1, μ.p θ 2]
      (feasible3 _ _ _ hd (Finset.disjoint_of_subset_left h0 dZ)
        (Finset.disjoint_of_subset_left h1 dZ)) (by
        intro k
        fin_cases k
        · exact u0
        · exact u1
        · exact hZ0)
    simp [Fin.sum_univ_three] at this
    linarith
  -- an `R0` bidder with nothing pays nothing
  have nothing : ∀ i : Fin 3, i = 0 ∨ i = 1 → μ.f θ i = ∅ →
      μ.p θ i = 0 ∧ R.u (μ.f θ i) (μ.p θ i) = 0 := by
    intro i hi he
    have hir := h.ir θ i
    have hθi : θ i = .r0 := by rcases hi with rfl | rfl <;> rfl
    rw [hθi] at hir
    simp only [util] at hir
    rw [he, R.empty, neg_zero, R.empty] at hir
    have := h.nosub θ i
    have h0 : μ.p θ i = 0 := by linarith
    exact ⟨h0, by rw [he, R.empty, h0, neg_zero]⟩
  -- an `R0` bidder with both pays `wab`
  have both : ∀ i : Fin 3, i = 0 ∨ i = 1 → μ.f θ i = {a, b} →
      μ.p θ i = wab ∧ R.u (μ.f θ i) (μ.p θ i) = 0 := by
    intro i hi he
    have h1 := (C i hi).2 (by rw [he])
    have hir := h.ir θ i
    have hθi : θ i = .r0 := by rcases hi with rfl | rfl <;> rfl
    rw [hθi] at hir
    simp only [util] at hir
    rw [R.empty, neg_zero, he] at hir
    have h2 : μ.p θ i ≤ wab := le_of {a, b} _ _ (by linarith)
    have h3 : μ.p θ i = wab := le_antisymm h2 h1
    exact ⟨h3, by rw [he, h3, hwab]⟩
  have sub2 : ∀ X : Finset M, X ⊆ {a, b} → X = ∅ ∨ X = {a} ∨ X = {b} ∨ X = {a, b} := by
    intro X hX
    by_cases h1 : a ∈ X <;> by_cases h2 : b ∈ X
    · refine Or.inr (Or.inr (Or.inr (Finset.Subset.antisymm hX ?_)))
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h1
      · rw [Finset.mem_singleton] at hx; exact hx ▸ h2
    · refine Or.inr (Or.inl (Finset.Subset.antisymm ?_ (by simpa using h1)))
      intro x hx
      rcases Finset.mem_insert.mp (hX hx) with rfl | h'
      · simp
      · rw [Finset.mem_singleton] at h'; exact absurd (h' ▸ hx) h2
    · refine Or.inr (Or.inr (Or.inl (Finset.Subset.antisymm ?_ (by simpa using h2))))
      intro x hx
      rcases Finset.mem_insert.mp (hX hx) with rfl | h'
      · exact absurd hx h1
      · exact h'
    · left
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rcases Finset.mem_insert.mp (hX hx) with rfl | h'
      · exact h1 hx
      · rw [Finset.mem_singleton] at h'; exact h2 (h' ▸ hx)
  have dab : Disjoint ({a} : Finset M) {b} := by simpa using hab
  have nonempty0 : ∀ i j : Fin 3, (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) → μ.f θ i ≠ ∅ := by
    intro i j hij he
    have hi : i = 0 ∨ i = 1 := by rcases hij with ⟨h', _⟩ | ⟨h', _⟩ <;> simp [h']
    have hj : j = 0 ∨ j = 1 := by rcases hij with ⟨_, h'⟩ | ⟨_, h'⟩ <;> simp [h']
    obtain ⟨pi0, ui0⟩ := nothing i hi he
    have hsj : μ.f θ j ⊆ {a, b} := by
      rcases hj with rfl | rfl
      · exact s0
      · exact s1
    -- give one object to bidder `i`, so that bidder `j` keeps the level
    have go : ∀ (Xi Xj : Finset M) (qi qj : ℝ), Disjoint Xi Xj → Xi ⊆ {a, b} →
        Xj ⊆ {a, b} → 0 ≤ R.u Xi qi → R.u (μ.f θ j) (μ.p θ j) ≤ R.u Xj qj →
        μ.p θ j < qi + qj → False := by
      intro Xi Xj qi qj hd h1 h2 u1 u2 hlt
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := improve Xi Xj qi qj hd h1 h2 (by rw [ui0]; exact u1) u2
        linarith
      · have := improve Xj Xi qj qi hd.symm h2 h1 u2 (by rw [ui0]; exact u1)
        linarith
    rcases sub2 _ hsj with hje | hja | hjb | hjab'
    · obtain ⟨pj0, uj0⟩ := nothing j hj hje
      exact go {a} {b} wa wb dab asub bsub hwa.ge (by rw [uj0, hwb]) (by linarith)
    · exact go {b} (μ.f θ j) wb (μ.p θ j) (by rw [hja]; exact dab.symm) bsub hsj hwb.ge le_rfl
        (by linarith)
    · exact go {a} (μ.f θ j) wa (μ.p θ j) (by rw [hjb]; exact dab) asub hsj hwa.ge le_rfl
        (by linarith)
    · obtain ⟨pj, uj⟩ := both j hj hjab'
      exact go {a} {b} wa wb dab asub bsub hwa.ge (by rw [uj, hwb]) (by linarith)
  have n0 := nonempty0 0 1 (by simp)
  have n1 := nonempty0 1 0 (by simp)
  -- so one holds `a` and the other `b`
  have final : ∀ i j : Fin 3, i = 0 ∨ i = 1 → j = 0 ∨ j = 1 → μ.f θ i = {a} → μ.f θ j = {b} →
      R.u {a} ea = R.u {b} eb := by
    intro i j hi hj fi fj
    have pa1 := (A i hi).2 (by rw [fi])
    have pb1 := (B j hj).2 (by rw [fj])
    have pa2 := (A i hi).1
    have pb2 := (B j hj).1
    rw [fi] at pa2
    rw [fj] at pb2
    have ea1 : μ.p θ i = ea := le_antisymm (le_of {a} _ _ pa2) pa1
    have eb1 : μ.p θ j = eb := le_antisymm (le_of {b} _ _ pb2) pb1
    have c1 := (B i hi).1
    have c2 := (A j hj).1
    rw [fi, ea1] at c1
    rw [fj, eb1] at c2
    exact le_antisymm c2 c1
  have nb : ∀ X : Finset M, X ⊆ {a, b} → X ≠ ∅ → X = {a, b} → ∀ Y : Finset M, Y ⊆ {a, b} →
      Y ≠ ∅ → ¬ Disjoint X Y := by
    intro X _ _ hX Y hY hYe hd
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hYe
    exact Finset.disjoint_left.mp hd (hX ▸ hY hx) hx
  rcases sub2 _ s0 with h0 | h0 | h0 | h0
  · exact absurd h0 n0
  · rcases sub2 _ s1 with h1 | h1 | h1 | h1
    · exact absurd h1 n1
    · rw [h0, h1] at d01; simp at d01
    · exact final 0 1 (by simp) (by simp) h0 h1
    · exact absurd d01.symm (nb _ s1 n1 h1 _ s0 n0)
  · rcases sub2 _ s1 with h1 | h1 | h1 | h1
    · exact absurd h1 n1
    · exact final 1 0 (by simp) (by simp) h1 h0
    · rw [h0, h1] at d01; simp at d01
    · exact absurd d01.symm (nb _ s1 n1 h1 _ s0 n0)
  · exact absurd d01 (nb _ s0 n0 h0 _ s1 n1)

/-! ### The assumptions of theorem A can be met

The preference used on the public site for two bidders: only the object `c` is worth extra, with
`k t = (3t - √(t² + 2)) / 2`; `u(X,t) = 1 - k t` if `c ∈ X`, `1 - t` for every other nonempty
bundle. -/

noncomputable def k (t : ℝ) : ℝ := (3 * t - Real.sqrt (t ^ 2 + 2)) / 2

lemma sqrt_lip {x y : ℝ} (h : x < y) :
    Real.sqrt (y ^ 2 + 2) - Real.sqrt (x ^ 2 + 2) < y - x := by
  have hx := Real.sq_sqrt (show 0 ≤ x ^ 2 + 2 by positivity)
  have hy := Real.sq_sqrt (show 0 ≤ y ^ 2 + 2 by positivity)
  have hx0 := Real.sqrt_nonneg (x ^ 2 + 2)
  have hy0 := Real.sqrt_nonneg (y ^ 2 + 2)
  have ax : |x| < Real.sqrt (x ^ 2 + 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have ay : |y| < Real.sqrt (y ^ 2 + 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have h1 := le_abs_self x
  have h2 := le_abs_self y
  nlinarith

lemma k_step {x y : ℝ} (h : x < y) : y - x < k y - k x := by
  have := sqrt_lip h
  unfold k; linarith

lemma k_mono : StrictMono k := fun x y h => by have := k_step h; linarith

lemma k_le (t : ℝ) : k t ≤ t := by
  have h : t ≤ Real.sqrt (t ^ 2 + 2) := by
    have : |t| ≤ Real.sqrt (t ^ 2 + 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    exact le_trans (le_abs_self t) this
  unfold k; linarith

lemma k_surj (s : ℝ) : k ((3 * s + Real.sqrt (s ^ 2 + 4)) / 4) = s := by
  set r := Real.sqrt (s ^ 2 + 4) with hr
  have hr2 : r ^ 2 = s ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrs : |s| ≤ r := by
    rw [hr, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have hpos : 0 ≤ s + 3 * r := by have := neg_abs_le s; linarith [abs_nonneg s]
  have : Real.sqrt (((3 * s + r) / 4) ^ 2 + 2) = (s + 3 * r) / 4 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by linarith)]
    nlinarith
  unfold k; rw [this]; ring

noncomputable def siteU (c : M) (X : Finset M) (t : ℝ) : ℝ :=
  if c ∈ X then 1 - k t else if X.Nonempty then 1 - t else -t

lemma siteU_c (c : M) {X : Finset M} (h : c ∈ X) (t : ℝ) : siteU c X t = 1 - k t := by
  simp [siteU, h]

noncomputable def sitePref (c : M) : Pref M where
  u := siteU c
  empty t := by simp [siteU]
  anti X x y h := by
    unfold siteU
    have := k_mono h
    split_ifs <;> linarith
  surj X s := by
    unfold siteU
    by_cases h1 : c ∈ X
    · exact ⟨(3 * (1 - s) + Real.sqrt ((1 - s) ^ 2 + 4)) / 4, by
        simp only [if_pos h1, k_surj]; ring⟩
    by_cases h2 : X.Nonempty
    · exact ⟨1 - s, by simp only [if_neg h1, if_pos h2]; ring⟩
    · exact ⟨-s, by simp only [if_neg h1, if_neg h2]; ring⟩
  mono X Y h t := by
    have hk := k_le t
    unfold siteU
    by_cases h1 : c ∈ X
    · simp [h1, h h1]
    by_cases h2 : X.Nonempty
    · have h3 : Y.Nonempty := h2.mono h
      simp only [if_neg h1, if_pos h2, if_pos h3]
      split_ifs <;> linarith
    · simp only [if_neg h1, if_neg h2]
      split_ifs <;> linarith

/-- With that preference there is no desirable mechanism for three bidders and three or more
objects. -/
theorem site_preference_fails_three (a b c : M) (hac : a ≠ c) (hba : b ≠ a) (hbc : b ≠ c) :
    ¬ ∃ μ : Mech M, Desirable (sitePref c) μ := by
  have hc : ∀ t, (sitePref c).u {c} t = 1 - k t := fun t => siteU_c c (by simp) t
  have ha : ∀ t, (sitePref c).u {a} t = 1 - t := fun t => by
    simp [sitePref, siteU, Ne.symm hac]
  have hk0 : k 0 < 0 := by
    have h2 : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have : k 0 = -(Real.sqrt 2) / 2 := by simp [k]
    rw [this]; linarith
  refine no_desirable_of_enough (sitePref c) a c b hac hba hbc ?_ ?_ ?_ ?_
  · intro X hX t _
    rw [hc]; exact siteU_c c hX t
  · rw [ha, hc]; linarith
  · rw [ha]; norm_num
  · intro t t' δ htt heq hδ
    rw [hc, ha] at heq
    rw [hc, ha]
    have := k_step (show t' - δ < t' by linarith)
    linarith

/-! ### A special case: utility is the maximum over the objects at every payment -/

/-- A special case, with a stronger assumption than the article's unit demand: at every payment a
bundle is worth as much as the best object in it. Every object is a good,
two objects differ in their willingness to pay at payment zero, and there is strict positive
income effect between any two objects. With at least three objects there is then no desirable
mechanism for three bidders. -/
theorem no_desirable_unit_demand (R : Pref M) (hcard : 3 ≤ Fintype.card M)
    (hunit : ∀ X : Finset M, ∀ hX : X.Nonempty, ∀ t,
      R.u X t = X.sup' hX (fun x => R.u {x} t))
    (hgood : ∀ x : M, 0 < R.u {x} 0)
    (hhet : ∃ x y : M, R.u {x} 0 ≠ R.u {y} 0)
    (hinc : ∀ x y : M, x ≠ y → IncomeEffect R x y) :
    ¬ ∃ μ : Mech M, Desirable R μ := by
  have : Nonempty M := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ (fun x => R.u {x} 0)
    Finset.univ_nonempty
  obtain ⟨x, y, hxy⟩ := hhet
  obtain ⟨a, ha⟩ : ∃ a : M, R.u {a} 0 < R.u {c} 0 := by
    by_contra h
    push Not at h
    exact hxy (le_antisymm (le_trans (hc x (Finset.mem_univ _)) (h y))
      (le_trans (hc y (Finset.mem_univ _)) (h x)))
  have hac : a ≠ c := fun e => by rw [e] at ha; exact lt_irrefl _ ha
  obtain ⟨b, hb⟩ : (Finset.univ \ {a, c} : Finset M).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_pair hac, Finset.card_univ]
    omega
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hb
  -- the best object at payment zero is the best at every positive payment
  have top : ∀ z : M, ∀ t, 0 < t → R.u {z} t ≤ R.u {c} t := by
    intro z t ht
    by_cases hzc : z = c
    · rw [hzc]
    by_contra h
    push Not at h
    obtain ⟨π, hπ⟩ := R.surj {c} (R.u {z} t)
    have hπt : π < t := by
      by_contra h'
      have := (R.anti {c}).antitone (not_lt.mp h')
      linarith
    have hz0 := hc z (Finset.mem_univ _)
    have h0 : 0 < π := by
      by_contra h'
      have h1 := (R.anti {c}).antitone (not_lt.mp h')
      have h2 := R.anti {z} ht
      linarith
    have := hinc c z (Ne.symm hzc) π t π hπt hπ.symm h0
    rw [sub_self] at this
    have h3 := R.anti {z} (show (0:ℝ) < t - π by linarith)
    linarith
  refine no_desirable_of_enough R a c b hac hb.1 hb.2 ?_ ha (hgood a) (hinc a c hac)
  intro X hX t ht
  rw [hunit X ⟨c, hX⟩]
  exact le_antisymm (Finset.sup'_le _ _ (fun z _ => top z t ht))
    (Finset.le_sup' (fun x => R.u {x} t) hX)

end ThreeBidders

#print axioms ThreeBidders.no_desirable_of_zero_level
#print axioms ThreeBidders.no_desirable_wp
#print axioms ThreeBidders.no_desirable_of_enough
#print axioms ThreeBidders.necessary_balance
#print axioms ThreeBidders.site_preference_fails_three
#print axioms ThreeBidders.no_desirable_unit_demand
