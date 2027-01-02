import Levels

/-! # Monotonicity of a switching quantity along the solution branch -/

open Set

namespace IA

variable {n : ℕ}

/-- `s` runs over the certified secant slopes. -/
def slopeIv (B : BoxData n) (g : List Iv) (m ρ : Fin n → Int) : Iv :=
  (isum fun k : Fin n => (gget g k).mul ⟨m k - ρ k, m k + ρ k⟩).add (gget g n)

/-- Sign of `d/dy` of output `o` of `P.cond` (`dec`: negative, otherwise positive). -/
def qOK (P : Progs n) (B : BoxData n) (m ρ : Fin n → Int) (o : Nat) (dec : Bool) : Bool :=
  match run (n + 2) P.cond (in1 (vIn B)) with
  | some R => decide (o < R.length) &&
      (if dec then decide ((slopeIv B (slot R o).g m ρ).hi < 0)
       else decide (0 < (slopeIv B (slot R o).g m ρ).lo))
  | none => false

/-- The segment between two points of the tube stays inside the box enclosure. -/
lemma seg_in (B : BoxData n) (x y1 y2 : ℝ) (hx : InX B x) (h1 : InY B y1) (h2 : InY B y2)
    (a b : Fin n → ℝ) (ha : Tube B y1 a) (hb : Tube B y2 b) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (k) :
    (vIn B k).Has (snoc2 a y1 x k + t * snoc2 (b - a) (y2 - y1) 0 k) := by
  have e1 : snoc2 a y1 x k + t * snoc2 (b - a) (y2 - y1) 0 k
      = snoc2 (a + t • (b - a)) (y1 + t * (y2 - y1)) x k := by
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simp [snoc2]
    · refine Fin.lastCases ?_ (fun i => ?_) k
      · simp [snoc2]
      · simp [snoc2]
  rw [e1]
  have t0 := ht.1
  have t1 : 0 ≤ 1 - t := by linarith [ht.2]
  have Hx : (xIv B).Has x := by
    have := Has_add (Has_pt B.x0) (Has_ivPm hx); rwa [add_sub_cancel] at this
  have hy : InY B (y1 + t * (y2 - y1)) := by
    unfold InY at h1 h2 ⊢
    rw [abs_le] at h1 h2 ⊢
    have p1 := add_le_add (mul_le_mul_of_nonneg_left h1.1 t1) (mul_le_mul_of_nonneg_left h2.1 t0)
    have p2 := add_le_add (mul_le_mul_of_nonneg_left h1.2 t1) (mul_le_mul_of_nonneg_left h2.2 t0)
    constructor <;> linarith
  have Hy : (yIv B).Has (y1 + t * (y2 - y1)) := by
    have := Has_add (Has_pt B.y0) (Has_ivPm hy); rwa [add_sub_cancel] at this
  refine Has_snoc2 (fun j => ?_) Hy Hx k
  have tube : |(a + t • (b - a)) j - cen B (y1 + t * (y2 - y1)) j| ≤ rad B j := by
    have q1 := abs_le.1 (ha j)
    have q2 := abs_le.1 (hb j)
    have e : (a + t • (b - a)) j - cen B (y1 + t * (y2 - y1)) j
        = (1 - t) * (a j - cen B y1 j) + t * (b j - cen B y2 j) := by
      simp only [cen, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [e, abs_le]
    have p1 := add_le_add (mul_le_mul_of_nonneg_left q1.1 t1) (mul_le_mul_of_nonneg_left q2.1 t0)
    have p2 := add_le_add (mul_le_mul_of_nonneg_left q1.2 t1) (mul_le_mul_of_nonneg_left q2.2 t0)
    constructor <;> linarith
  have Hp : (pIv B j).Has (cen B (y1 + t * (y2 - y1)) j) :=
    Has_add (Has_pt _) (Has_mul (Has_pt _) (Has_ivPm hy))
  have := Has_add Hp (Has_ivPm tube)
  rwa [add_sub_cancel] at this

/-- Along the branch, the output `o` of `P.cond` decreases (`dec`) or increases. -/
lemma qslope (P : Progs n) (B : BoxData n) (RV : List Dual) (m ρ : Fin n → Int)
    (hV : run (n + 2) P.eq (in1 (vIn B)) = some RV) (hout : outsOK RV P.eqOut = true)
    (hsec : secOK B (fun i => (slot RV (P.eqOut i)).g) m ρ = true)
    (o : Nat) (dec : Bool) (hq : qOK P B m ρ o dec = true)
    (x y1 y2 : ℝ) (hx : InX B x) (h1 : InY B y1) (h2 : InY B y2) (h12 : y1 < y2)
    (a b : Fin n → ℝ) (ha : Tube B y1 a) (hb : Tube B y2 b)
    (fa : Fv P a y1 x = 0) (fb : Fv P b y2 x = 0) :
    if dec then evalAt P.cond o b y2 x < evalAt P.cond o a y1 x
    else evalAt P.cond o a y1 x < evalAt P.cond o b y2 x := by
  have hS := S_pos
  have sec := secant P B RV m ρ hV hout hsec x y1 y2 hx h1 h2 h12 a b ha hb fa fb
  unfold qOK at hq
  split at hq
  swap
  · cases hq
  rename_i R hR
  rw [Bool.and_eq_true, decide_eq_true_eq] at hq
  obtain ⟨hlen, hsign⟩ := hq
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
  set s : Fin n → ℝ := fun k => (b k - a k) / Δ with hs
  set Q : ℝ := (∑ k : Fin n, (g t).getD k 0 * s k) + (g t).getD n 0 with hQ
  have HQ : (slopeIv B (slot R o).g m ρ).Has Q := by
    refine Has_add (Has_isum _ _ fun k => Has_mul (HasL_getD (hg t htI) k) ?_)
      (HasL_getD (hg t htI) n)
    have := abs_le.1 (sec k)
    have e1 : ((m k : ℝ) / S - (ρ k : ℝ) / S) = ((m k - ρ k : Int) : ℝ) / S := by push_cast; ring
    have e2 : ((m k : ℝ) / S + (ρ k : ℝ) / S) = ((m k + ρ k : Int) : ℝ) / S := by push_cast; ring
    have l : ((m k - ρ k : Int) : ℝ) / S ≤ s k := by rw [← e1]; simp only [hs]; linarith [this.1]
    have u : s k ≤ ((m k + ρ k : Int) : ℝ) / S := by rw [← e2]; simp only [hs]; linarith [this.2]
    exact ⟨(div_le_iff₀ hS).1 l, (le_div_iff₀ hS).1 u⟩
  have eQ : dot (g t) (List.ofFn dir) = Δ * Q := by
    rw [ofFn_getD (g t) (hl t htI), dot_ofFn, sum_snoc2]
    simp only [Pi.sub_apply, mul_zero, add_zero]
    rw [hQ, mul_add, Finset.mul_sum, mul_comm Δ ((g t).getD n 0)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : ((List.ofFn fun k : Fin (n + 2) => (g t).getD k 0).getD k 0) = (g t).getD k 0 := by
      rw [← ofFn_getD (g t) (hl t htI)]
    simp only [e, hs]
    field_simp
  have val : evalAt P.cond o b y2 x - evalAt P.cond o a y1 x = Δ * Q := by
    rw [← f1, ← f0, ← eQ, heq]; simp
  cases dec with
  | true =>
    simp only [if_true, decide_eq_true_eq] at hsign ⊢
    have hi : Q * S < 0 := lt_of_le_of_lt HQ.2 (by exact_mod_cast hsign)
    have : Q < 0 := by nlinarith
    nlinarith [mul_neg_of_pos_of_neg Δ0 this]
  | false =>
    simp only [Bool.false_eq_true, if_false, decide_eq_true_eq] at hsign ⊢
    have lo : 0 < Q * S := lt_of_lt_of_le (by exact_mod_cast hsign) HQ.1
    have : 0 < Q := pos_of_mul_pos_left lo hS.le
    nlinarith [mul_pos Δ0 this]

end IA

#print axioms IA.qslope
