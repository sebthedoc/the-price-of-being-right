import Cover
import Qslope

/-! # A change of type: two branches, two monotone switching quantities, one of them is admissible -/

open Set

namespace IA

variable {n : ℕ}

/-- The slopes of the solution along the branch, as one kernel check. -/
def sec1 (P : Progs n) (B : BoxData n) (m ρ : Fin n → Int) : Bool :=
  match run (n + 2) P.eq (in1 (vIn B)) with
  | some RV => outsOK RV P.eqOut && secOK B (fun i => (slot RV (P.eqOut i)).g) m ρ
  | none => false

/-- A positivity output at one box. -/
def posOK (P : Progs n) (B : BoxData n) (o : Nat) : Bool :=
  match run 0 P.cond (in0 (vIn B)) with
  | some R => allPos R [o]
  | none => false

lemma posOK_sound {P : Progs n} {B : BoxData n} {o : Nat} (h : posOK P B o = true) {x y : ℝ}
    (hx : InX B x) (hy : InY B y) {v : Fin n → ℝ} (t : Tube B y v) : 0 < evalAt P.cond o v y x := by
  unfold posOK at h
  split at h
  swap
  · cases h
  rename_i R hR
  obtain ⟨hlen, hpos⟩ := allPos_mem h o (List.mem_singleton.2 rfl)
  exact pos_of_Has (val_sound hR (slot_eq hlen) _
    (fun j => Has_snoc2 (vIv_of_tube hy t) (Has_yIv hy) (Has_xIv hx) j)) hpos

/-- The switching quantity is Lipschitz along the branch. -/
lemma q_lip {P : Progs n} {B : BoxData n} {m ρ : Fin n → Int} {o : Nat} {dec : Bool}
    (hs : sec1 P B m ρ = true) (hq : qOK P B m ρ o dec = true) :
    ∃ K : ℝ, ∀ x y1 y2 : ℝ, InX B x → InY B y1 → InY B y2 → y1 < y2 →
      ∀ a b : Fin n → ℝ, Tube B y1 a → Tube B y2 b → Fv P a y1 x = 0 → Fv P b y2 x = 0 →
      |evalAt P.cond o b y2 x - evalAt P.cond o a y1 x| ≤ K * (y2 - y1) := by
  have hS := S_pos
  unfold sec1 at hs
  split at hs
  swap
  · cases hs
  rename_i RV hV
  rw [Bool.and_eq_true] at hs
  obtain ⟨hout, hsec⟩ := hs
  unfold qOK at hq
  split at hq
  swap
  · cases hq
  rename_i R hR
  rw [Bool.and_eq_true, decide_eq_true_eq] at hq
  obtain ⟨hlen, -⟩ := hq
  set I := slopeIv B (slot R o).g m ρ with hI
  refine ⟨(|(I.lo : ℝ)| + |(I.hi : ℝ)|) / S, fun x y1 y2 hx h1 h2 h12 a b ha hb fa fb => ?_⟩
  have sec := secant P B RV m ρ hV hout hsec x y1 y2 hx h1 h2 h12 a b ha hb fa fb
  set base : Fin (n + 2) → ℝ := snoc2 a y1 x with hbase
  set dir : Fin (n + 2) → ℝ := snoc2 (b - a) (y2 - y1) 0 with hdir
  set f : ℝ → ℝ := fun t => (rrun P.cond (List.ofFn fun k => base k + t * dir k)).getD o 0 with hf
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, ∃ g : List ℝ, HasL (slot R o).g g ∧ g.length = n + 2 ∧
      HasDerivAt f (dot g (List.ofFn dir)) t := fun t ht =>
    grad_sound hR (slot_eq hlen) base dir t (seg_in B x y1 y2 hx h1 h2 a b ha hb t ht)
  choose! g hg hl hd' using hd
  obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope f (fun t => dot (g t) (List.ofFn dir))
    zero_lt_one (fun t ht => (hd' t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd' t (Ioo_subset_Icc_self ht))
  have htI := Ioo_subset_Icc_self ht
  have f1 : f 1 = evalAt P.cond o b y2 x := by
    have e : (fun k => base k + 1 * dir k) = snoc2 b y2 x := by
      funext k
      refine Fin.lastCases ?_ (fun k => ?_) k
      · simp [hbase, hdir, snoc2]
      · refine Fin.lastCases ?_ (fun i => ?_) k
        · simp [hbase, hdir, snoc2]
        · simp [hbase, hdir, snoc2]
    simp only [hf, e]; rfl
  have f0 : f 0 = evalAt P.cond o a y1 x := by
    have e : (fun k => base k + 0 * dir k) = snoc2 a y1 x := by
      funext k; simp [hbase]
    simp only [hf, e]; rfl
  set Δ : ℝ := y2 - y1 with hΔ
  have Δ0 : 0 < Δ := by linarith
  set s : Fin n → ℝ := fun k => (b k - a k) / Δ with hsdef
  set Q : ℝ := (∑ k : Fin n, (g t).getD k 0 * s k) + (g t).getD n 0 with hQ
  have HQ : I.Has Q := by
    refine Has_add (Has_isum _ _ fun k => Has_mul (HasL_getD (hg t htI) k) ?_)
      (HasL_getD (hg t htI) n)
    have := abs_le.1 (sec k)
    have e1 : ((m k : ℝ) / S - (ρ k : ℝ) / S) = ((m k - ρ k : Int) : ℝ) / S := by push_cast; ring
    have e2 : ((m k : ℝ) / S + (ρ k : ℝ) / S) = ((m k + ρ k : Int) : ℝ) / S := by push_cast; ring
    have l : ((m k - ρ k : Int) : ℝ) / S ≤ s k := by rw [← e1]; simp only [hsdef]; linarith [this.1]
    have u : s k ≤ ((m k + ρ k : Int) : ℝ) / S := by rw [← e2]; simp only [hsdef]; linarith [this.2]
    exact ⟨(div_le_iff₀ hS).1 l, (le_div_iff₀ hS).1 u⟩
  have eQ : dot (g t) (List.ofFn dir) = Δ * Q := by
    rw [ofFn_getD (g t) (hl t htI), dot_ofFn, sum_snoc2]
    simp only [Pi.sub_apply, mul_zero, add_zero]
    rw [hQ, mul_add, Finset.mul_sum, mul_comm Δ ((g t).getD n 0)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : ((List.ofFn fun k : Fin (n + 2) => (g t).getD k 0).getD k 0) = (g t).getD k 0 := by
      rw [← ofFn_getD (g t) (hl t htI)]
    simp only [e, hsdef]
    field_simp
  have val : evalAt P.cond o b y2 x - evalAt P.cond o a y1 x = Δ * Q := by
    rw [← f1, ← f0, ← eQ, heq]; simp
  rw [val, abs_mul, abs_of_pos Δ0, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ Δ0.le
  rw [le_div_iff₀ hS, ← abs_of_pos hS, ← abs_mul]
  have h1' := HQ.1
  have h2' := HQ.2
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (I.lo : ℝ), abs_nonneg (I.hi : ℝ)]
  · linarith [le_abs_self (I.hi : ℝ), abs_nonneg (I.lo : ℝ)]

/-- One change of type.  `L` is valid where its switching quantity `q` is nonnegative, `R` where `r` is;
`q` decreases, `r` increases, and where `q = 0` the solution of `L` solves the equations of `R` with `r = 0`. -/
theorem switch_good {nL nR : ℕ} (PL : Progs nL) (BL : BoxData nL) (PR : Progs nR) (BR : BoxData nR)
    (E : BoxData nL) (qo ro : Nat) (mL ρL : Fin nL → Int) (mR ρR : Fin nR → Int)
    (eL : eqOK PL BL = true) (eR : eqOK PR BR = true)
    (sL : sec1 PL BL mL ρL = true) (sR : sec1 PR BR mR ρR = true)
    (qL : qOK PL BL mL ρL qo true = true) (qR : qOK PR BR mR ρR ro false = true)
    (hy0 : BL.y0 = BR.y0) (hhy : BL.hy = BR.hy) (hx0 : BL.x0 = BR.x0) (hhx : BL.hx = BR.hx)
    (hE : inclOK BL E (BL.y0 - BL.hy) E.y0 = true) (hE0 : E.y0 = BL.y0 - BL.hy) (hEy : E.hy = 0)
    (hEx : E.x0 = BL.x0) (hEh : E.hx = BL.hx) (pos : posOK PL E qo = true) (hBy : 0 ≤ BL.hy)
    (x : ℝ) (hx : InX BL x) (G : ℝ → Prop)
    (gL : ∀ y, InY BL y → ∀ v, Tube BL y v → Fv PL v y x = 0 → 0 ≤ evalAt PL.cond qo v y x → G y)
    (gR : ∀ y, InY BR y → ∀ v, Tube BR y v → Fv PR v y x = 0 → 0 < evalAt PR.cond ro v y x → G y)
    (ident : ∀ y, InY BL y → ∀ v, Tube BL y v → Fv PL v y x = 0 → evalAt PL.cond qo v y x = 0 →
      ∃ w, Tube BR y w ∧ Fv PR w y x = 0 ∧ evalAt PR.cond ro w y x = 0) :
    ∀ y, InY BL y → G y := by
  have hS := S_pos
  intro y hy
  have hxR : InX BR x := by unfold InX at hx ⊢; rw [← hx0, ← hhx]; exact hx
  have toR : ∀ z, InY BL z → InY BR z := fun z hz => by
    unfold InY at hz ⊢; rw [← hy0, ← hhy]; exact hz
  have sp : ∀ z, InY BL z → Tube BL z (sol PL BL x z) ∧ Fv PL (sol PL BL x z) z x = 0 :=
    fun z hz => sol_spec eL (x := x) (y := z) hx hz
  set q : ℝ → ℝ := fun z => evalAt PL.cond qo (sol PL BL x z) z x with hq
  by_cases h : 0 ≤ q y
  · exact gL y hy _ (sp y hy).1 (sp y hy).2 h
  rw [not_le] at h
  set a : ℝ := yLo BL with ha
  have aE : a = ((E.y0 : Int) : ℝ) / S := by rw [ha, yLo, hE0]; push_cast; ring
  have yI := (InY_iff BL y).1 hy
  have aI : InY BL a := (InY_iff _ _).2 ⟨le_rfl, le_trans yI.1 yI.2⟩
  have qa : 0 < q a := by
    have tE : Tube E a (sol PL BL x a) := by
      have t : Tube BL (((BL.y0 - BL.hy : Int)) / S) (sol PL BL x a) := by
        have : (((BL.y0 - BL.hy : Int)) : ℝ) / S = a := by rw [ha, yLo]; push_cast; ring
        rw [this]; exact (sp a aI).1
      have := inclOK_sound hE t
      rw [← aE] at this
      exact this
    have yE : InY E a := by unfold InY; rw [hEy, aE]; simp
    have xE : InX E x := by unfold InX at hx ⊢; rw [hEx, hEh]; exact hx
    exact posOK_sound pos xE yE tE
  have sub : ∀ z ∈ Icc a y, InY BL z := fun z hz =>
    (InY_iff _ _).2 ⟨hz.1, le_trans hz.2 yI.2⟩
  have cont : ContinuousOn q (Icc a y) := by
    obtain ⟨K, hK⟩ := q_lip sL qL
    have key : ∀ u ∈ Icc a y, ∀ w ∈ Icc a y, u < w → |q w - q u| ≤ |K| * (w - u) := by
      intro u hu w hw huw
      have := hK x u w hx (sub u hu) (sub w hw) huw _ _ (sp u (sub u hu)).1 (sp w (sub w hw)).1
        (sp u (sub u hu)).2 (sp w (sub w hw)).2
      exact le_trans this (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
    refine (LipschitzOnWith.of_dist_le_mul (K := (|K|).toNNReal) fun u hu w hw => ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (abs_nonneg _)]
    rcases lt_trichotomy u w with c | c | c
    · rw [abs_sub_comm, abs_sub_comm u w, abs_of_pos (sub_pos.2 c)]
      exact key u hu w hw c
    · rw [c]; simp
    · rw [abs_of_pos (sub_pos.2 c)]
      exact key w hw u hu c
  obtain ⟨k, hk, q0⟩ := intermediate_value_Icc' yI.1 cont ⟨h.le, qa.le⟩
  have kI := sub k hk
  obtain ⟨w, tw, fw, rw0⟩ := ident k kI _ (sp k kI).1 (sp k kI).2 q0
  have spR : ∀ z, InY BR z → Tube BR z (sol PR BR x z) ∧ Fv PR (sol PR BR x z) z x = 0 :=
    fun z hz => sol_spec eR (x := x) (y := z) hxR hz
  have wk : w = sol PR BR x k := sol_unique eR hxR (toR k kI) tw fw
  have ky : k < y := by
    rcases lt_or_eq_of_le hk.2 with c | c
    · exact c
    · rw [c] at q0; linarith
  have yR := toR y hy
  unfold sec1 at sR
  split at sR
  swap
  · cases sR
  rename_i RV hV
  rw [Bool.and_eq_true] at sR
  have mono := qslope PR BR RV mR ρR hV sR.1 sR.2 ro false qR x k y hxR (toR k kI) yR ky _ _
    (spR k (toR k kI)).1 (spR y yR).1 (spR k (toR k kI)).2 (spR y yR).2
  simp only [Bool.false_eq_true, if_false] at mono
  rw [← wk, rw0] at mono
  exact gR y yR _ (spR y yR).1 (spR y yR).2 mono

end IA

#print axioms IA.switch_good
