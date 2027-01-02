import Box

/-! # Derivatives of solution branches without second-derivative interval operations

`tang` turns a program into one that computes also the derivative of every slot in the direction
`(v, y, x)' = (w, 1, 0)`; it uses only the existing operations, because
`d/dk J02 = B J02 - J01`, `J01 = (e^{kL}/(B-L) - 1/B - J02)/k` and
`2 J03 = e^{kL}/(B-L)^2 - 1/B^2 - k J02`. -/

open MeasureTheory Set

namespace IA

/-! ## Identities for the integrals -/

lemma fn_cont (n : Nat) (k B l : ℝ) (h0 : 0 ≤ l) (hl : l < B) :
    ContinuousOn (fn n k B) (uIcc 0 l) := by
  intro s hs
  rw [uIcc_of_le h0] at hs
  have : B - s ≠ 0 := by have := hs.2; intro h; linarith
  exact (fn_hasDeriv n k B s this).continuousAt.continuousWithinAt

lemma J_step (n : Nat) (k B l : ℝ) (h0 : 0 ≤ l) (hl : l < B) :
    k * J 0 n k l B + n * J 0 (n + 1) k l B = fn n k B l - fn n k B 0 := by
  have hd : ∀ s ∈ uIcc 0 l, HasDerivAt (fn n k B) (k * fn n k B s + n * fn (n + 1) k B s) s := by
    intro s hs
    rw [uIcc_of_le h0] at hs
    have hne : B - s ≠ 0 := by have := hs.2; intro h; linarith
    refine (fn_hasDeriv n k B s hne).congr_deriv ?_
    simp only [fn, pow_succ]
    field_simp
  have i1 : IntervalIntegrable (fn n k B) volume 0 l := (fn_cont n k B l h0 hl).intervalIntegrable
  have i2 : IntervalIntegrable (fn (n + 1) k B) volume 0 l :=
    (fn_cont (n + 1) k B l h0 hl).intervalIntegrable
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((i1.const_mul k).add (i2.const_mul n))
  rw [intervalIntegral.integral_add (i1.const_mul k) (i2.const_mul n),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at this
  simpa [J] using this

lemma J12_eq (k B l : ℝ) (h0 : 0 ≤ l) (hl : l < B) :
    J 1 2 k l B = B * J 0 2 k l B - J 0 1 k l B := by
  have i1 : IntervalIntegrable (fn 1 k B) volume 0 l := (fn_cont 1 k B l h0 hl).intervalIntegrable
  have i2 : IntervalIntegrable (fn 2 k B) volume 0 l := (fn_cont 2 k B l h0 hl).intervalIntegrable
  unfold J
  simp only [pow_zero, one_mul, pow_one]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (i2.const_mul B) i1]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le h0] at hs
  have hne : B - s ≠ 0 := by have := hs.2; intro h; linarith
  simp only [fn, pow_one]
  field_simp
  ring

/-! ## Programs: appending and domains -/

lemma rrun_append : ∀ (a b : List Op) (s : List ℝ), rrun (a ++ b) s = rrun b (rrun a s)
  | [], _, _ => rfl
  | _ :: a, b, _ => by simp only [List.cons_append, rrun]; rw [rrun_append a b]

lemma rrun_prefix : ∀ (a : List Op) (s : List ℝ), ∃ e : List ℝ, rrun a s = s ++ e ∧ e.length = a.length
  | [], s => ⟨[], by simp [rrun]⟩
  | op :: a, s => by
    obtain ⟨e, h, l⟩ := rrun_prefix a (s ++ [rstep s op])
    exact ⟨rstep s op :: e, by simp [rrun, h], by simp [l]⟩

lemma rrun_length (a : List Op) (s : List ℝ) : (rrun a s).length = s.length + a.length := by
  obtain ⟨e, h, l⟩ := rrun_prefix a s
  rw [h, List.length_append, l]

lemma rrun_getD (a : List Op) (s : List ℝ) {i : Nat} (h : i < s.length) :
    (rrun a s).getD i 0 = s.getD i 0 := by
  obtain ⟨e, he, -⟩ := rrun_prefix a s
  rw [he, List.getD_append _ _ _ _ h]

def opDom (s : List ℝ) : Op → Prop
  | .inv a => s.getD a 0 ≠ 0
  | .int _ L B => 0 ≤ s.getD L 0 ∧ s.getD L 0 < s.getD B 0
  | _ => True

def Dom : List Op → List ℝ → Prop
  | [], _ => True
  | op :: rest, s => opDom s op ∧ Dom rest (s ++ [rstep s op])

lemma Dom_append : ∀ (a b : List Op) (s : List ℝ), Dom (a ++ b) s ↔ Dom a s ∧ Dom b (rrun a s)
  | [], _, _ => by simp [Dom, rrun]
  | _ :: a, b, _ => by simp only [List.cons_append, Dom, rrun]; rw [Dom_append a b]; tauto

lemma opDom_of_step {Ds : List Dual} {fs : List (ℝ → ℝ)} (hI : Inv [] 0 Ds fs) {op : Op} {D : Dual}
    (h : step 0 Ds op = some D) : opDom (fs.map fun f => f 0) op := by
  have get : ∀ a (x : Dual), Ds[a]? = some x → x.v.Has ((fs.map fun f => f 0).getD a 0) := by
    intro a x hx
    obtain ⟨f, hf, G⟩ := Inv_get hI a x hx
    rw [getD_map fs a f hf 0]; exact G.1
  cases op with
  | inv a =>
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, r, hr, -⟩ := h
    exact (Has_inv hr (get a x hx)).2
  | int k L B =>
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, w, hw, v, hv, -⟩ := h
    exact (Has_iJ hv (get k x hx) (get L y hy) (get B w hw)).2
  | _ => trivial

lemma Dom_of_run : ∀ (prog : List Op) (Ds R : List Dual) (fs : List (ℝ → ℝ)), Inv [] 0 Ds fs →
    run 0 prog Ds = some R → Dom prog (fs.map fun f => f 0)
  | [], _, _, _, _, _ => trivial
  | op :: rest, Ds, R, fs, hI, h => by
    unfold run at h
    split at h
    swap
    · cases h
    rename_i D hD
    refine ⟨opDom_of_step hI hD, ?_⟩
    have := Dom_of_run rest _ R _ (Inv_append hI (step_sound (d := 0) (γ' := []) rfl hI hD)) h
    simpa using this

lemma Dom_of_box {m : ℕ} {I : Fin m → Iv} {prog : List Op} {R : List Dual}
    (hr : run 0 prog (in0 I) = some R) (a : Fin m → ℝ) (ha : ∀ k, (I k).Has (a k)) :
    Dom prog (List.ofFn a) := by
  have hi : Inv [] 0 (in0 I) (List.ofFn fun k (_ : ℝ) => a k) := by
    refine Inv_ofFn _ _ _ _ fun k => ⟨ha k, [], trivial, rfl, ?_⟩
    simpa [dot] using hasDerivAt_const (0 : ℝ) (a k)
  have := Dom_of_run prog _ R _ hi hr
  rw [List.map_ofFn] at this
  exact this

/-! ## The tangent program -/

/-- The operations for one operation of the original, placed from slot `m` on; with the slots of the
value and of the derivative.  Slot `N` holds `0`. -/
def tblock (N m : Nat) (pm tm : List Nat) : Op → List Op × Nat × Nat
  | .rat n q => ([.rat n q], m, N)
  | .add a b => ([.add (pm.getD a 0) (pm.getD b 0), .add (tm.getD a 0) (tm.getD b 0)], m, m + 1)
  | .sub a b => ([.sub (pm.getD a 0) (pm.getD b 0), .sub (tm.getD a 0) (tm.getD b 0)], m, m + 1)
  | .mul a b => ([.mul (pm.getD a 0) (pm.getD b 0), .mul (tm.getD a 0) (pm.getD b 0),
      .mul (pm.getD a 0) (tm.getD b 0), .add (m + 1) (m + 2)], m, m + 3)
  | .inv a => ([.inv (pm.getD a 0), .mul m m, .mul (m + 1) (tm.getD a 0), .sub N (m + 2)], m, m + 3)
  | .exp a => ([.exp (pm.getD a 0), .mul m (tm.getD a 0)], m, m + 1)
  | .int k L B =>
    let pk := pm.getD k 0; let pl := pm.getD L 0; let pb := pm.getD B 0
    ([.int pk pl pb,              -- 0  V
      .mul pk pl,                 -- 1
      .exp (m + 1),               -- 2  e
      .sub pb pl,                 -- 3
      .inv (m + 3),               -- 4  1/(B-L)
      .mul (m + 2) (m + 4),       -- 5  e/(B-L)
      .inv pb,                    -- 6  1/B
      .sub (m + 5) (m + 6),       -- 7
      .sub (m + 7) m,             -- 8
      .inv pk,                    -- 9
      .mul (m + 8) (m + 9),       -- 10 J01
      .mul pb m,                  -- 11
      .sub (m + 11) (m + 10),     -- 12 J12
      .mul (m + 4) (m + 4),       -- 13
      .mul (m + 2) (m + 13),      -- 14 e/(B-L)^2
      .mul (m + 6) (m + 6),       -- 15
      .sub (m + 14) (m + 15),     -- 16
      .mul pk m,                  -- 17
      .sub (m + 16) (m + 17),     -- 18 2 J03
      .sub N (m + 18),            -- 19
      .mul (m + 12) (tm.getD k 0), -- 20
      .mul (m + 14) (tm.getD L 0), -- 21
      .mul (m + 19) (tm.getD B 0), -- 22
      .add (m + 20) (m + 21),     -- 23
      .add (m + 23) (m + 22)],    -- 24
      m, m + 24)

structure TSt where
  ops : List Op
  pm : List Nat
  tm : List Nat

def tstep (N : Nat) (s : TSt) (op : Op) : TSt :=
  let b := tblock N (N + s.ops.length) s.pm s.tm op
  ⟨s.ops ++ b.1, s.pm ++ [b.2.1], s.tm ++ [b.2.2]⟩

/-- Inputs of the new program: `v` (n slots), `w` (n slots), `y`, `x`. -/
def tinit (n : Nat) : TSt :=
  ⟨[.rat 0 1, .rat 1 1],
    (List.range n) ++ [n + n, n + n + 1],
    (List.range n).map (n + ·) ++ [n + n + 2 + 1, n + n + 2]⟩

def tang (n : Nat) (P : List Op) : TSt := P.foldl (tstep (n + n + 2)) (tinit n)

def opRefs : Op → List Nat
  | .rat _ _ => []
  | .add a b => [a, b]
  | .sub a b => [a, b]
  | .mul a b => [a, b]
  | .inv a => [a]
  | .exp a => [a]
  | .int a b c => [a, b, c]

/-- Every operation refers to earlier slots only. -/
def wf : Nat → List Op → Bool
  | _, [] => true
  | k, op :: rest => (opRefs op).all (· < k) && wf (k + 1) rest

/-- What the new program knows about the first `len` slots of the original, along the path `O`. -/
structure TInv (N len : Nat) (O : ℝ → List ℝ) (V : List ℝ) (pm tm : List Nat) : Prop where
  z : V.getD N 0 = 0
  o : V.getD (N + 1) 0 = 1
  two : N + 1 < V.length
  lO : ∀ h, (O h).length = len
  lp : pm.length = len
  lt : tm.length = len
  bp : ∀ i < len, pm.getD i 0 < V.length
  bt : ∀ i < len, tm.getD i 0 < V.length
  val : ∀ i < len, V.getD (pm.getD i 0) 0 = (O 0).getD i 0
  der : ∀ i < len, HasDerivAt (fun h => (O h).getD i 0) (V.getD (tm.getD i 0) 0) 0

lemma TInv_push {N len : Nat} {O : ℝ → List ℝ} {V : List ℝ} {pm tm : List Nat}
    (I : TInv N len O V pm tm) (f : ℝ → ℝ) (blk : List Op) (p t : Nat)
    (hp : p < V.length + blk.length ∨ p < V.length) (ht : t < V.length + blk.length ∨ t < V.length)
    (hv : (rrun blk V).getD p 0 = f 0) (hd : HasDerivAt f ((rrun blk V).getD t 0) 0) :
    TInv N (len + 1) (fun h => O h ++ [f h]) (rrun blk V) (pm ++ [p]) (tm ++ [t]) := by
  have hl := rrun_length blk V
  have keep : ∀ i < V.length, (rrun blk V).getD i 0 = V.getD i 0 := fun i hi => rrun_getD blk V hi
  have newO : ∀ h, (O h ++ [f h]).getD len 0 = f h := by
    intro h
    rw [List.getD_append_right _ _ _ _ (by rw [I.lO])]
    simp [I.lO]
  have oldO : ∀ h i, i < len → (O h ++ [f h]).getD i 0 = (O h).getD i 0 := fun h i hi =>
    List.getD_append _ _ _ _ (by rw [I.lO]; exact hi)
  have newm : ∀ (l : List Nat) (q : Nat), l.length = len → (l ++ [q]).getD len 0 = q := by
    intro l q h
    rw [List.getD_append_right _ _ _ _ (by rw [h])]
    simp [h]
  have oldm : ∀ (l : List Nat) (q i : Nat), l.length = len → i < len →
      (l ++ [q]).getD i 0 = l.getD i 0 := fun l q i h hi => List.getD_append _ _ _ _ (by omega)
  have two := I.two
  refine
    { z := by rw [keep _ (by omega)]; exact I.z
      o := by rw [keep _ (by omega)]; exact I.o
      two := by omega
      lO := fun h => by simp [I.lO]
      lp := by simp [I.lp]
      lt := by simp [I.lt]
      bp := fun i hi => ?_
      bt := fun i hi => ?_
      val := fun i hi => ?_
      der := fun i hi => ?_ }
  all_goals rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
  · rw [oldm _ _ _ I.lp h, hl]; have := I.bp i h; omega
  · rw [h, newm _ _ I.lp, hl]; omega
  · rw [oldm _ _ _ I.lt h, hl]; have := I.bt i h; omega
  · rw [h, newm _ _ I.lt, hl]; omega
  · rw [oldm _ _ _ I.lp h, oldO _ _ h, keep _ (I.bp i h)]; exact I.val i h
  · rw [h, newm _ _ I.lp, newO]; exact hv
  · rw [oldm _ _ _ I.lt h, keep _ (I.bt i h)]
    have e : (fun h => (O h ++ [f h]).getD i 0) = fun h' => (O h').getD i 0 := by
      funext h'; exact oldO h' i ‹_›
    rw [e]; exact I.der i ‹_›
  · rw [h, newm _ _ I.lt]
    have e : (fun h => (O h ++ [f h]).getD len 0) = f := by funext h'; exact newO h'
    rw [e]; exact hd

lemma getD_at (V l : List ℝ) (j : Nat) : (V ++ l).getD (V.length + j) 0 = l.getD j 0 := by
  rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

lemma getD_at0 (V l : List ℝ) : (V ++ l).getD V.length 0 = l.getD 0 0 := getD_at V l 0

lemma getD_old (V l : List ℝ) {i : Nat} (h : i < V.length) : (V ++ l).getD i 0 = V.getD i 0 :=
  List.getD_append _ _ _ _ h

lemma tblock_sound {N len : Nat} {O : ℝ → List ℝ} {V : List ℝ} {pm tm : List Nat}
    (I : TInv N len O V pm tm) (op : Op) (href : ∀ a ∈ opRefs op, a < len)
    (hdom : Dom (tblock N V.length pm tm op).1 V) :
    TInv N (len + 1) (fun h => O h ++ [rstep (O h) op])
      (rrun (tblock N V.length pm tm op).1 V)
      (pm ++ [(tblock N V.length pm tm op).2.1]) (tm ++ [(tblock N V.length pm tm op).2.2]) := by
  have two := I.two
  have hN : N < V.length := by omega
  have hN1 : N + 1 < V.length := two
  cases op with
  | rat n q =>
    refine TInv_push I _ _ _ _ (by left; simp [tblock]) (by right; exact hN) ?_ ?_
    · simp [tblock, rrun, rstep]
    · simp only [tblock, rrun, rstep]
      rw [getD_old _ _ hN, I.z]
      exact hasDerivAt_const _ _
  | add a b =>
    have ha : a < len := href a (by simp [opRefs])
    have hb : b < len := href b (by simp [opRefs])
    have pa := I.bp a ha; have pb := I.bp b hb; have ta := I.bt a ha; have tb := I.bt b hb
    refine TInv_push I _ _ _ _ (by left; simp [tblock]) (by left; simp [tblock]) ?_ ?_
    · simp only [tblock, rrun, rstep, List.append_assoc, List.cons_append, List.nil_append,
        getD_at0, getD_at, getD_old, pa, pb, ta, tb, List.getD_cons_zero, List.getD_cons_succ]
      rw [I.val a ha, I.val b hb]
    · simp only [tblock, rrun, rstep, List.append_assoc, List.cons_append, List.nil_append,
        getD_at0, getD_at, getD_old, pa, pb, ta, tb, List.getD_cons_zero, List.getD_cons_succ]
      exact (I.der a ha).add (I.der b hb)
  | sub a b =>
    have ha : a < len := href a (by simp [opRefs])
    have hb : b < len := href b (by simp [opRefs])
    have pa := I.bp a ha; have pb := I.bp b hb; have ta := I.bt a ha; have tb := I.bt b hb
    refine TInv_push I _ _ _ _ (by left; simp [tblock]) (by left; simp [tblock]) ?_ ?_
    · simp only [tblock, rrun, rstep, List.append_assoc, List.cons_append, List.nil_append,
        getD_at0, getD_at, getD_old, pa, pb, ta, tb, List.getD_cons_zero, List.getD_cons_succ]
      rw [I.val a ha, I.val b hb]
    · simp only [tblock, rrun, rstep, List.append_assoc, List.cons_append, List.nil_append,
        getD_at0, getD_at, getD_old, pa, pb, ta, tb, List.getD_cons_zero, List.getD_cons_succ]
      exact (I.der a ha).sub (I.der b hb)
  | mul a b =>
    have ha : a < len := href a (by simp [opRefs])
    have hb : b < len := href b (by simp [opRefs])
    have pa := I.bp a ha; have pb := I.bp b hb; have ta := I.bt a ha; have tb := I.bt b hb
    refine TInv_push I _ _ _ _ (by left; simp [tblock]) (by left; simp [tblock]) ?_ ?_
    · simp only [tblock, rrun, rstep, List.append_assoc, List.cons_append, List.nil_append,
        getD_at0, getD_at, getD_old, pa, pb, ta, tb, List.getD_cons_zero, List.getD_cons_succ]
      rw [I.val a ha, I.val b hb]
    · simp only [tblock, rrun, rstep, List.append_assoc, List.cons_append, List.nil_append,
        getD_at0, getD_at, getD_old, pa, pb, ta, tb, List.getD_cons_zero, List.getD_cons_succ]
      refine ((I.der a ha).mul (I.der b hb)).congr_deriv ?_
      rw [I.val a ha, I.val b hb]
  | inv a =>
    have ha : a < len := href a (by simp [opRefs])
    have pa := I.bp a ha; have ta := I.bt a ha
    have h0 : (O 0).getD a 0 ≠ 0 := by
      have := hdom.1
      change V.getD (pm.getD a 0) 0 ≠ 0 at this
      rwa [I.val a ha] at this
    refine TInv_push I _ _ _ _ (by left; simp [tblock]) (by left; simp [tblock]) ?_ ?_
    · simp only [tblock, rrun, rstep, List.append_assoc, List.cons_append, List.nil_append,
        getD_at0, getD_at, getD_old, pa, ta, hN, List.getD_cons_zero, List.getD_cons_succ]
      rw [I.val a ha]
    · simp only [tblock, rrun, rstep, List.append_assoc, List.cons_append, List.nil_append,
        getD_at0, getD_at, getD_old, pa, ta, hN, List.getD_cons_zero, List.getD_cons_succ]
      refine ((I.der a ha).inv h0).congr_deriv ?_
      rw [I.z, I.val a ha]
      field_simp
      ring
  | exp a =>
    have ha : a < len := href a (by simp [opRefs])
    have pa := I.bp a ha; have ta := I.bt a ha
    refine TInv_push I _ _ _ _ (by left; simp [tblock]) (by left; simp [tblock]) ?_ ?_
    · simp only [tblock, rrun, rstep, List.append_assoc, List.cons_append, List.nil_append,
        getD_at0, getD_at, getD_old, pa, ta, List.getD_cons_zero, List.getD_cons_succ]
      rw [I.val a ha]
    · simp only [tblock, rrun, rstep, List.append_assoc, List.cons_append, List.nil_append,
        getD_at0, getD_at, getD_old, pa, ta, List.getD_cons_zero, List.getD_cons_succ]
      refine (I.der a ha).exp.congr_deriv ?_
      rw [I.val a ha]
  | int k L B =>
    have hk : k < len := href k (by simp [opRefs])
    have hL : L < len := href L (by simp [opRefs])
    have hB : B < len := href B (by simp [opRefs])
    have pk := I.bp k hk; have pl := I.bp L hL; have pb := I.bp B hB
    have tk := I.bt k hk; have tl := I.bt L hL; have tb := I.bt B hB
    have facts : (0 ≤ (O 0).getD L 0 ∧ (O 0).getD L 0 < (O 0).getD B 0) ∧ (O 0).getD k 0 ≠ 0 := by
      simp only [tblock, Dom, opDom, rrun, rstep, List.append_assoc, List.cons_append, List.nil_append,
        getD_at0, getD_at, getD_old, pk, pl, pb, List.getD_cons_zero, List.getD_cons_succ,
        true_and, and_true] at hdom
      rw [I.val k hk, I.val L hL, I.val B hB] at hdom
      exact ⟨hdom.1, hdom.2.2.2⟩
    obtain ⟨⟨h0, hlb⟩, hk0⟩ := facts
    refine TInv_push I _ _ _ _ (by left; simp [tblock]) (by left; simp [tblock]) ?_ ?_
    · simp only [tblock, rrun, rstep, List.append_assoc, List.cons_append, List.nil_append,
        getD_at0, getD_at, getD_old, pk, pl, pb, List.getD_cons_zero, List.getD_cons_succ]
      rw [I.val k hk, I.val L hL, I.val B hB]
    · simp only [tblock, rrun, rstep, List.append_assoc, List.cons_append, List.nil_append,
        getD_at0, getD_at, getD_old, pk, pl, pb, tk, tl, tb, hN, List.getD_cons_zero,
        List.getD_cons_succ]
      rw [I.z, I.val k hk, I.val L hL, I.val B hB]
      have key := (J_hasFDeriv ((O 0).getD k 0) ((O 0).getD L 0) ((O 0).getD B 0) h0 hlb).comp_hasDerivAt
        (0 : ℝ) ((I.der k hk).prodMk ((I.der L hL).prodMk (I.der B hB)))
      refine key.congr_deriv ?_
      simp only [Jd, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      set kk := (O 0).getD k 0
      set ll := (O 0).getD L 0
      set bb := (O 0).getD B 0
      have hb0 : bb ≠ 0 := by intro h; linarith
      have hbl : bb - ll ≠ 0 := sub_ne_zero.2 hlb.ne'
      have f1 : fn 1 kk bb ll = Real.exp (kk * ll) * (bb - ll)⁻¹ := by simp [fn, div_eq_mul_inv]
      have f10 : fn 1 kk bb 0 = bb⁻¹ := by simp [fn]
      have f2 : fn 2 kk bb ll = Real.exp (kk * ll) * ((bb - ll)⁻¹ * (bb - ll)⁻¹) := by
        simp only [fn]; field_simp
      have f20 : fn 2 kk bb 0 = bb⁻¹ * bb⁻¹ := by
        simp only [fn, mul_zero, Real.exp_zero, sub_zero]; field_simp
      have s1 := J_step 1 kk bb ll h0 hlb
      have s2 := J_step 2 kk bb ll h0 hlb
      rw [f1, f10] at s1
      rw [f2, f20] at s2
      norm_num at s1 s2
      have e01 : J 0 1 kk ll bb
          = (Real.exp (kk * ll) * (bb - ll)⁻¹ - bb⁻¹ - J 0 2 kk ll bb) * kk⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq₀ hk0]; linarith
      have e03 : -2 * J 0 3 kk ll bb = 0 - (Real.exp (kk * ll) * ((bb - ll)⁻¹ * (bb - ll)⁻¹)
          - bb⁻¹ * bb⁻¹ - kk * J 0 2 kk ll bb) := by linarith
      have ee : Real.exp (kk * ll) / (bb - ll) ^ 2
          = Real.exp (kk * ll) * ((bb - ll)⁻¹ * (bb - ll)⁻¹) := by field_simp
      rw [J12_eq kk bb ll h0 hlb, e01, e03, ee]

lemma tang_inv (n : Nat) (v w : Fin n → ℝ) (y x : ℝ) :
    ∀ (P Q : List Op) (s : TSt) (V : List ℝ) (O : ℝ → List ℝ),
      TInv (n + n + 2) (n + 2 + Q.length) O V s.pm s.tm →
      V = rrun s.ops (List.ofFn (snoc2 (Fin.append v w) y x)) →
      (∀ h, O h = rrun Q (List.ofFn (snoc2 (v + h • w) (y + h) x))) →
      wf (n + 2 + Q.length) P = true →
      Dom (P.foldl (tstep (n + n + 2)) s).ops (List.ofFn (snoc2 (Fin.append v w) y x)) →
      TInv (n + n + 2) (n + 2 + (Q ++ P).length)
        (fun h => rrun (Q ++ P) (List.ofFn (snoc2 (v + h • w) (y + h) x)))
        (rrun (P.foldl (tstep (n + n + 2)) s).ops (List.ofFn (snoc2 (Fin.append v w) y x)))
        (P.foldl (tstep (n + n + 2)) s).pm (P.foldl (tstep (n + n + 2)) s).tm
  | [], Q, s, V, O, I, hV, hO, _, _ => by
    have e : O = fun h => rrun Q (List.ofFn (snoc2 (v + h • w) (y + h) x)) := funext hO
    subst hV e
    simpa using I
  | op :: P, Q, s, V, O, I, hV, hO, hw, hdom => by
    rw [wf, Bool.and_eq_true, List.all_eq_true] at hw
    have hm : n + n + 2 + s.ops.length = V.length := by
      rw [hV, rrun_length, List.length_ofFn]
    have hs : tstep (n + n + 2) s op
        = ⟨s.ops ++ (tblock (n + n + 2) V.length s.pm s.tm op).1,
           s.pm ++ [(tblock (n + n + 2) V.length s.pm s.tm op).2.1],
           s.tm ++ [(tblock (n + n + 2) V.length s.pm s.tm op).2.2]⟩ := by
      rw [← hm]; rfl
    have pref : ∀ (P : List Op) (s : TSt), ∃ e, (P.foldl (tstep (n + n + 2)) s).ops = s.ops ++ e := by
      intro P
      induction P with
      | nil => exact fun s => ⟨[], by simp⟩
      | cons op P ih =>
        intro s
        obtain ⟨e, he⟩ := ih (tstep (n + n + 2) s op)
        refine ⟨(tblock (n + n + 2) (n + n + 2 + s.ops.length) s.pm s.tm op).1 ++ e, ?_⟩
        rw [List.foldl_cons, he, ← List.append_assoc]
        rfl
    have hd1 : Dom (tblock (n + n + 2) V.length s.pm s.tm op).1 V := by
      obtain ⟨e, he⟩ := pref P (tstep (n + n + 2) s op)
      rw [List.foldl_cons, he, hs] at hdom
      have := ((Dom_append _ _ _).1 ((Dom_append _ _ _).1 hdom).1).2
      rwa [← hV] at this
    have J := tblock_sound I op (fun a ha => by simpa using hw.1 a ha) hd1
    have := tang_inv n v w y x P (Q ++ [op]) (tstep (n + n + 2) s op)
      (rrun (tblock (n + n + 2) V.length s.pm s.tm op).1 V) (fun h => O h ++ [rstep (O h) op])
      (by rw [hs]; simpa [Nat.add_assoc] using J)
      (by rw [hs]; simp only; rw [rrun_append, ← hV])
      (fun h => by rw [rrun_append, ← hO h]; rfl)
      (by simpa [Nat.add_assoc] using hw.2)
      (by simpa using hdom)
    simpa [List.foldl_cons, List.append_assoc] using this

lemma getD_ofFn {m : ℕ} (f : Fin m → ℝ) (i : Nat) (h : i < m) : (List.ofFn f).getD i 0 = f ⟨i, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

lemma snoc2_cast {α : Type*} {n : ℕ} (f : Fin n → α) (a b : α) (i : Fin n) :
    snoc2 f a b i.castSucc.castSucc = f i := by simp [snoc2]
lemma snoc2_y {α : Type*} {n : ℕ} (f : Fin n → α) (a b : α) : snoc2 f a b (Fin.last n).castSucc = a := by
  simp [snoc2]
lemma snoc2_x {α : Type*} {n : ℕ} (f : Fin n → α) (a b : α) : snoc2 f a b (Fin.last (n + 1)) = b := by
  simp [snoc2]

lemma getD_snoc2 {n : ℕ} (f : Fin n → ℝ) (a b : ℝ) :
    (∀ i (h : i < n), (List.ofFn (snoc2 f a b)).getD i 0 = f ⟨i, h⟩) ∧
    (List.ofFn (snoc2 f a b)).getD n 0 = a ∧ (List.ofFn (snoc2 f a b)).getD (n + 1) 0 = b := by
  refine ⟨fun i h => ?_, ?_, ?_⟩
  · rw [getD_ofFn _ _ (by omega)]
    exact snoc2_cast f a b ⟨i, h⟩
  · rw [getD_ofFn _ _ (by omega)]; exact snoc2_y f a b
  · rw [getD_ofFn _ _ (by omega)]; exact snoc2_x f a b

/-- **Soundness of the tangent program.** -/
theorem tang_sound (n : Nat) (P : List Op) (hw : wf (n + 2) P = true) (v w : Fin n → ℝ) (y x : ℝ)
    (hdom : Dom (tang n P).ops (List.ofFn (snoc2 (Fin.append v w) y x))) :
    TInv (n + n + 2) (n + 2 + P.length)
      (fun h => rrun P (List.ofFn (snoc2 (v + h • w) (y + h) x)))
      (rrun (tang n P).ops (List.ofFn (snoc2 (Fin.append v w) y x))) (tang n P).pm (tang n P).tm := by
  set inp := List.ofFn (snoc2 (Fin.append v w) y x) with hinp
  have len : inp.length = n + n + 2 := by simp [hinp]
  have hV : rrun (tinit n).ops inp = inp ++ [0, 1] := by
    simp [tinit, rrun, rstep]
  obtain ⟨g1, g2, g3⟩ := getD_snoc2 (Fin.append v w) y x
  rw [← hinp] at g1 g2 g3
  have z0 : (inp ++ [0, 1]).getD (n + n + 2) 0 = 0 := by
    rw [← len, getD_at0]; rfl
  have o1 : (inp ++ [0, 1]).getD (n + n + 2 + 1) 0 = 1 := by
    rw [← len, getD_at]; rfl
  have I : TInv (n + n + 2) (n + 2 + ([] : List Op).length)
      (fun h => List.ofFn (snoc2 (v + h • w) (y + h) x)) (inp ++ [0, 1]) (tinit n).pm (tinit n).tm := by
    have lenV : (inp ++ [(0:ℝ), 1]).length = n + n + 4 := by simp [len]
    have pmv : ∀ i (h : i < n + 2), (tinit n).pm.getD i 0 = if i < n then i else n + i := by
      intro i h
      simp only [tinit]
      split_ifs with hi
      · rw [List.getD_append _ _ _ _ (by simpa using hi)]
        simp [List.getD_eq_getElem?_getD, hi]
      · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
        rcases (by omega : i = n ∨ i = n + 1) with rfl | rfl
        · simp
        · simp; omega
    have tmv : ∀ i (h : i < n + 2), (tinit n).tm.getD i 0
        = if i < n then n + i else if i = n then n + n + 3 else n + n + 2 := by
      intro i h
      simp only [tinit]
      split_ifs with hi he
      · rw [List.getD_append _ _ _ _ (by simpa using hi)]
        simp [List.getD_eq_getElem?_getD, hi]
      · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
        simp [he]
      · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
        have : i = n + 1 := by omega
        simp [this]
    have old : ∀ i < n + n + 2, (inp ++ [(0:ℝ), 1]).getD i 0 = inp.getD i 0 := fun i hi =>
      getD_old _ _ (by omega)
    have Ov : ∀ h i (hi : i < n), (List.ofFn (snoc2 (v + h • w) (y + h) x)).getD i 0
        = v ⟨i, hi⟩ + h * w ⟨i, hi⟩ := by
      intro h i hi
      rw [(getD_snoc2 _ _ _).1 i hi]; rfl
    have Oy : ∀ h, (List.ofFn (snoc2 (v + h • w) (y + h) x)).getD n 0 = y + h :=
      fun h => (getD_snoc2 _ _ _).2.1
    have Ox : ∀ h, (List.ofFn (snoc2 (v + h • w) (y + h) x)).getD (n + 1) 0 = x :=
      fun h => (getD_snoc2 _ _ _).2.2
    have vv : ∀ i (hi : i < n), inp.getD i 0 = v ⟨i, hi⟩ := by
      intro i hi
      rw [g1 i (by omega)]
      exact Fin.append_left v w ⟨i, hi⟩
    have ww : ∀ i (hi : i < n), inp.getD (n + i) 0 = w ⟨i, hi⟩ := by
      intro i hi
      rw [g1 (n + i) (by omega)]
      exact Fin.append_right v w ⟨i, hi⟩
    refine
      { z := z0, o := o1, two := by omega, lO := fun h => by simp,
        lp := by simp [tinit], lt := by simp [tinit], bp := ?_, bt := ?_, val := ?_, der := ?_ }
    · intro i hi
      simp only [List.length_nil, Nat.add_zero] at hi
      rw [pmv i hi, lenV]; split_ifs <;> omega
    · intro i hi
      simp only [List.length_nil, Nat.add_zero] at hi
      rw [tmv i hi, lenV]; split_ifs <;> omega
    · intro i hi
      simp only [List.length_nil, Nat.add_zero] at hi
      rw [pmv i hi]
      split_ifs with h
      · rw [old _ (by omega), vv i h, Ov 0 i h]; ring
      · rcases (by omega : i = n ∨ i = n + 1) with rfl | rfl
        · rw [old _ (by omega), g2, Oy 0, add_zero]
        · rw [old _ (by omega), show n + (n + 1) = n + n + 1 by omega, g3, Ox 0]
    · intro i hi
      simp only [List.length_nil, Nat.add_zero] at hi
      rw [tmv i hi]
      split_ifs with h h'
      · rw [old _ (by omega), ww i h]
        have e : (fun s => (List.ofFn (snoc2 (v + s • w) (y + s) x)).getD i 0)
            = fun s => v ⟨i, h⟩ + s * w ⟨i, h⟩ := funext fun s => Ov s i h
        rw [e]
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const (w ⟨i, h⟩)).const_add (v ⟨i, h⟩)
      · rw [h', show n + n + 3 = n + n + 2 + 1 by omega, o1]
        have e : (fun s => (List.ofFn (snoc2 (v + s • w) (y + s) x)).getD n 0) = fun s => y + s :=
          funext Oy
        rw [e]
        simpa using (hasDerivAt_id (0:ℝ)).const_add y
      · have hi1 : i = n + 1 := by omega
        rw [hi1, z0]
        have e : (fun s => (List.ofFn (snoc2 (v + s • w) (y + s) x)).getD (n + 1) 0) = fun _ => x :=
          funext Ox
        rw [e]
        exact hasDerivAt_const _ _
  have := tang_inv n v w y x P [] (tinit n) (inp ++ [0, 1])
    (fun h => List.ofFn (snoc2 (v + h • w) (y + h) x)) I hV.symm (fun h => rfl) (by simpa using hw) hdom
  rw [List.nil_append] at this
  unfold tang
  exact this

#print axioms IA.tang_sound
/-! ## Krawczyk with uniqueness, and derivatives of the solution branch -/

noncomputable def cen {n : ℕ} (B : BoxData n) (y : ℝ) (i : Fin n) : ℝ :=
  (B.v0 i : ℝ) / S + (B.sl i : ℝ) / S * (y - (B.y0 : ℝ) / S)
noncomputable def rad {n : ℕ} (B : BoxData n) (i : Fin n) : ℝ := (B.r i : ℝ) / S
def Tube {n : ℕ} (B : BoxData n) (y : ℝ) (v : Fin n → ℝ) : Prop := ∀ i, |v i - cen B y i| ≤ rad B i
def InY {n : ℕ} (B : BoxData n) (y : ℝ) : Prop := |y - (B.y0 : ℝ) / S| ≤ (B.hy : ℝ) / S
def InX {n : ℕ} (B : BoxData n) (x : ℝ) : Prop := |x - (B.x0 : ℝ) / S| ≤ (B.hx : ℝ) / S
noncomputable def Fv {n : ℕ} (P : Progs n) (v : Fin n → ℝ) (y x : ℝ) : Fin n → ℝ :=
  fun i => evalAt P.eq (P.eqOut i) v y x

/-- What `eqOK` gives at a point `(y, x)` of the box, with data `C, M, e` that do not depend on it. -/
structure Kraw {n : ℕ} (P : Progs n) (B : BoxData n) (y x : ℝ)
    (C M : Matrix (Fin n) (Fin n) ℝ) (e : Fin n → ℝ) : Prop where
  rpos : ∀ i, 0 < rad B i
  hder : ∀ a b : Fin n → ℝ, Tube B y a → Tube B y b →
    ∀ t ∈ Icc (0 : ℝ) 1, ∃ J : Matrix (Fin n) (Fin n) ℝ, (∀ i j, |(1 - C * J) i j| ≤ M i j) ∧
      ∀ i, HasDerivAt (fun t => Fv P (a + t • (b - a)) y x i) (J.mulVec (b - a) i) t
  he : ∀ i, |C.mulVec (Fv P (cen B y) y x) i| ≤ e i
  hlt : ∀ i, e i + ∑ j, M i j * rad B j < rad B i

lemma kraw_of_eqOK {n : ℕ} (P : Progs n) (B : BoxData n) (heq : eqOK P B = true) :
    ∃ (C M : Matrix (Fin n) (Fin n) ℝ) (e : Fin n → ℝ), ∀ y x, InY B y → InX B x →
      Kraw P B y x C M e := by
  classical
  have hS := S_pos
  have hS := S_pos
  unfold eqOK at heq
  split at heq
  swap
  · cases heq
  rename_i R0 RP RV h0 hP hV
  simp only [Bool.and_eq_true] at heq
  obtain ⟨⟨⟨o0, oP⟩, oV⟩, hk⟩ := heq
  have outs : ∀ (R : List Dual), outsOK R P.eqOut = true → ∀ i, R[P.eqOut i]? = some (slot R (P.eqOut i)) := by
    intro R hR i
    refine slot_eq ?_
    have := List.all_eq_true.1 hR _ (List.mem_ofFn.2 ⟨i, rfl⟩)
    simpa using this
  set r : Fin n → ℝ := fun i => (B.r i : ℝ) / S with hr
  set C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (B.C i j : ℝ) / S with hC
  set M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    ((mIv B (fun r => (slot RV (P.eqOut r)).g) i j).mag : ℝ) / S with hM
  set e : Fin n → ℝ := fun i =>
    ((eIv B (fun r => (slot R0 (P.eqOut r)).v) (fun r => (slot RP (P.eqOut r)).g) i).mag : ℝ) / S
    with he
  refine ⟨C, M, e, fun y x hy hx => ?_⟩
  unfold InY at hy
  unfold InX at hx
  set dy := y - (B.y0 : ℝ) / S with hdy
  set dx := x - (B.x0 : ℝ) / S with hdx
  set s : Fin n → ℝ := fun i => (B.sl i : ℝ) / S with hs
  set c : Fin n → ℝ := fun i => (B.v0 i : ℝ) / S + s i * dy with hc
  set F : (Fin n → ℝ) → (Fin n → ℝ) := fun v i => evalAt P.eq (P.eqOut i) v y x with hF
  have Hdy : (ivPm B.hy).Has dy := Has_ivPm hy
  have Hdx : (ivPm B.hx).Has dx := Has_ivPm hx
  have Hy : (yIv B).Has y := by
    have := Has_add (Has_pt B.y0) Hdy
    rwa [hdy, add_sub_cancel] at this
  have Hx : (xIv B).Has x := by
    have := Has_add (Has_pt B.x0) Hdx
    rwa [hdx, add_sub_cancel] at this
  have KOK : ∀ i : Fin n, 0 < B.r i ∧
      (eIv B (fun r => (slot R0 (P.eqOut r)).v) (fun r => (slot RP (P.eqOut r)).g) i).mag * S
      + (List.ofFn fun j => (mIv B (fun r => (slot RV (P.eqOut r)).g) i j).mag * B.r j).foldr
          (· + ·) 0 < B.r i * S := by
    intro i
    have := List.all_eq_true.1 hk _ (List.mem_ofFn.2 ⟨i, rfl⟩)
    simpa using this
  have hr0 : ∀ i, 0 < r i := fun i => div_pos (by exact_mod_cast (KOK i).1) hS
  have hfold : ∀ {m : ℕ} (f : Fin m → Int), ((List.ofFn f).foldr (· + ·) 0 : Int) = ∑ k, f k := by
    intro m f
    rw [← List.sum_ofFn]; rfl
  have hlt : ∀ i, e i + ∑ j, M i j * r j < r i := by
    intro i
    have h1 := (KOK i).2
    rw [hfold] at h1
    set E := (eIv B (fun r => (slot R0 (P.eqOut r)).v) (fun r => (slot RP (P.eqOut r)).g) i).mag
    set m : Fin n → Int := fun j => (mIv B (fun r => (slot RV (P.eqOut r)).g) i j).mag
    have h2 : (E : ℝ) * S + ∑ j, (m j : ℝ) * B.r j < B.r i * S := by exact_mod_cast h1
    have e1 : e i + ∑ j, M i j * r j = ((E : ℝ) * S + ∑ j, (m j : ℝ) * B.r j) / (S * S) := by
      rw [add_div, Finset.sum_div]
      congr 1
      · simp only [he, E]; rw [mul_div_mul_right _ _ S_ne]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hM, hr, Matrix.of_apply, m]
        rw [div_mul_div_comm]
    have e2 : r i = (B.r i : ℝ) * S / (S * S) := by
      rw [mul_div_mul_right _ _ S_ne]
    rw [e1, e2]
    exact div_lt_div_of_pos_right h2 (mul_pos hS hS)
  have HC : ∀ i j, (Iv.pt (B.C i j)).Has (C i j) := fun i j => by
    simpa [hC] using Has_pt (B.C i j)
  have Hs : ∀ i, (Iv.pt (B.sl i)).Has (s i) := fun i => Has_pt _
  have Hc : ∀ i, (pIv B i).Has (c i) := fun i => Has_add (Has_pt _) (Has_mul (Hs i) Hdy)
  have Hbox : ∀ v : Fin n → ℝ, (∀ i, |v i - c i| ≤ r i) → ∀ i, (vIv B i).Has (v i) := by
    intro v hv i
    have := Has_add (Hc i) (Has_ivPm (hv i))
    rwa [add_sub_cancel] at this
  -- derivative along segments
  have hder : ∀ a b : Fin n → ℝ, (∀ i, |a i - c i| ≤ r i) → (∀ i, |b i - c i| ≤ r i) →
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ J : Matrix (Fin n) (Fin n) ℝ, (∀ i j, |(1 - C * J) i j| ≤ M i j) ∧
        ∀ i, HasDerivAt (fun t => F (a + t • (b - a)) i) (J.mulVec (b - a) i) t := by
    intro a b ha hb t ht
    have hseg : ∀ i, |(a i + t * (b i - a i)) - c i| ≤ r i := by
      intro i
      have h1 := abs_le.1 (ha i)
      have h2 := abs_le.1 (hb i)
      have t0 := ht.1
      have t1 : 0 ≤ 1 - t := by linarith [ht.2]
      have e1 : a i + t * (b i - a i) - c i = (1 - t) * (a i - c i) + t * (b i - c i) := by ring
      rw [e1, abs_le]
      have p1 := add_le_add (mul_le_mul_of_nonneg_left h1.1 t1) (mul_le_mul_of_nonneg_left h2.1 t0)
      have p2 := add_le_add (mul_le_mul_of_nonneg_left h1.2 t1) (mul_le_mul_of_nonneg_left h2.2 t0)
      constructor <;> linarith
    set base : Fin (n + 2) → ℝ := snoc2 a y x with hbase
    set dir : Fin (n + 2) → ℝ := snoc2 (b - a) 0 0 with hdir
    have hline : ∀ s : ℝ, (fun k => base k + s * dir k) = snoc2 (a + s • (b - a)) y x := by
      intro s
      funext k
      refine Fin.lastCases ?_ (fun k => ?_) k
      · simp [hbase, hdir, snoc2]
      · refine Fin.lastCases ?_ (fun i => ?_) k
        · simp [hbase, hdir, snoc2]
        · simp [hbase, hdir, snoc2]
    have hin : ∀ k, (vIn B k).Has (base k + t * dir k) := by
      intro k
      have e1 := congrFun (hline t) k
      have e2 : base k + t * dir k = snoc2 (a + t • (b - a)) y x k := e1
      rw [e2]
      refine Has_snoc2 (fun i => Hbox _ (fun j => ?_) i) Hy Hx k
      simpa using hseg j
    have main := fun i : Fin n => grad_sound hV (outs RV oV i) base dir t hin
    choose g hg hl hd using main
    refine ⟨Matrix.of fun i j => (g i).getD j 0, fun i j => ?_, fun i => ?_⟩
    · have H : (mIv B (fun r => (slot RV (P.eqOut r)).g) i j).Has
          ((1 - C * Matrix.of fun i j : Fin n => (g i).getD j 0 : Matrix (Fin n) (Fin n) ℝ) i j) := by
        have e1 : (1 - C * Matrix.of fun i j : Fin n => (g i).getD j 0 : Matrix (Fin n) (Fin n) ℝ) i j
            = (if i = j then (1:ℝ) else 0) - ∑ r, C i r * (g r).getD j 0 := by
          simp [Matrix.one_apply, Matrix.mul_apply]
        rw [e1]
        refine Has_sub ?_ (Has_isum _ _ fun r => Has_mul (HC i r) (HasL_getD (hg r) j))
        split_ifs
        · have := Has_int 1
          simpa using this
        · simp [Iv.Has, Iv.pt]
      simpa [hM] using Has_mag H
    · have e1 : dot (g i) (List.ofFn dir)
          = (Matrix.of fun i j : Fin n => (g i).getD j 0).mulVec (b - a) i := by
        rw [ofFn_getD (g i) (hl i), dot_ofFn, sum_snoc2]
        simp [Matrix.mulVec, dotProduct]
      have e2 : (fun s => (rrun P.eq (List.ofFn fun k => base k + s * dir k)).getD (P.eqOut i) 0)
          = fun s => F (a + s • (b - a)) i := by
        funext s
        rw [hline s]
        rfl
      have := hd i
      rwa [e1, e2] at this
  -- the value on the centre line
  have hce : ∀ i, |C.mulVec (F c) i| ≤ e i := by
    intro i
    set base : Fin (n + 2) → ℝ := snoc2 (fun i => (B.v0 i : ℝ) / S) ((B.y0 : ℝ) / S)
      ((B.x0 : ℝ) / S) with hbase
    set dir : Fin (n + 2) → ℝ := snoc2 (fun i => s i * dy) dy dx with hdir
    have hline : ∀ t : ℝ, (fun k => base k + t * dir k)
        = snoc2 (fun i => (B.v0 i : ℝ) / S + t * (s i * dy)) ((B.y0 : ℝ) / S + t * dy)
          ((B.x0 : ℝ) / S + t * dx) := by
      intro t
      funext k
      refine Fin.lastCases ?_ (fun k => ?_) k
      · simp [hbase, hdir, snoc2]
      · refine Fin.lastCases ?_ (fun i => ?_) k
        · simp [hbase, hdir, snoc2]
        · simp [hbase, hdir, snoc2]
    have shrink : ∀ t ∈ Icc (0 : ℝ) 1, ∀ {u : ℝ} {q : Int}, |u| ≤ (q : ℝ) / S → |t * u| ≤ (q : ℝ) / S := by
      intro t ht u q hu
      rw [abs_mul, abs_of_nonneg ht.1]
      exact le_trans (mul_le_of_le_one_left (abs_nonneg _) ht.2) hu
    have hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, (pIn B k).Has (base k + t * dir k) := by
      intro t ht k
      have e1 := congrFun (hline t) k
      have e2 : base k + t * dir k = snoc2 (fun i => (B.v0 i : ℝ) / S + t * (s i * dy))
        ((B.y0 : ℝ) / S + t * dy) ((B.x0 : ℝ) / S + t * dx) k := e1
      rw [e2]
      have Hty : (ivPm B.hy).Has (t * dy) := Has_ivPm (shrink t ht hy)
      have Htx : (ivPm B.hx).Has (t * dx) := Has_ivPm (shrink t ht hx)
      refine Has_snoc2 (fun i => ?_) (Has_add (Has_pt _) Hty) (Has_add (Has_pt _) Htx) k
      have := Has_add (Has_pt (B.v0 i)) (Has_mul (Hs i) Hty)
      have e2 : (B.v0 i : ℝ) / S + t * (s i * dy) = (B.v0 i : ℝ) / S + s i * (t * dy) := by ring
      rw [e2]; exact this
    have mvt : ∀ j : Fin n, ∃ g : List ℝ, HasL (slot RP (P.eqOut j)).g g ∧ g.length = n + 2 ∧
        F c j = evalAt P.eq (P.eqOut j) (fun i => (B.v0 i : ℝ) / S) ((B.y0 : ℝ) / S) ((B.x0 : ℝ) / S)
          + dot g (List.ofFn dir) := by
      intro j
      set f : ℝ → ℝ := fun t =>
        (rrun P.eq (List.ofFn fun k => base k + t * dir k)).getD (P.eqOut j) 0 with hf
      have hd : ∀ t ∈ Icc (0 : ℝ) 1, ∃ g : List ℝ, HasL (slot RP (P.eqOut j)).g g ∧
          g.length = n + 2 ∧ HasDerivAt f (dot g (List.ofFn dir)) t := fun t ht =>
        grad_sound hP (outs RP oP j) base dir t (hin t ht)
      choose! g hg hl hd' using hd
      obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope f (fun t => dot (g t) (List.ofFn dir))
        zero_lt_one (fun t ht => (hd' t ht).continuousAt.continuousWithinAt)
        (fun t ht => hd' t (Ioo_subset_Icc_self ht))
      refine ⟨g t, hg t (Ioo_subset_Icc_self ht), hl t (Ioo_subset_Icc_self ht), ?_⟩
      have f1 : f 1 = F c j := by
        simp only [hf, hline, one_mul]
        have a1 : (fun i => (B.v0 i : ℝ) / S + s i * dy) = c := rfl
        have a2 : (B.y0 : ℝ) / S + dy = y := by rw [hdy]; ring
        have a3 : (B.x0 : ℝ) / S + dx = x := by rw [hdx]; ring
        rw [a1, a2, a3]
        rfl
      have f0 : f 0 = evalAt P.eq (P.eqOut j) (fun i => (B.v0 i : ℝ) / S) ((B.y0 : ℝ) / S)
          ((B.x0 : ℝ) / S) := by
        simp only [hf, hline, zero_mul, add_zero]
        rfl
      rw [f1, f0] at heq
      rw [sub_zero, div_one] at heq
      linarith
    choose g hg hl hFc using mvt
    have H0 : ∀ j : Fin n, (slot R0 (P.eqOut j)).v.Has
        (evalAt P.eq (P.eqOut j) (fun i => (B.v0 i : ℝ) / S) ((B.y0 : ℝ) / S) ((B.x0 : ℝ) / S)) :=
      fun j => val_sound h0 (outs R0 o0 j) _ (Has_snoc2 (fun i => Has_pt _) (Has_pt _) (Has_pt _))
    have H : (eIv B (fun r => (slot R0 (P.eqOut r)).v) (fun r => (slot RP (P.eqOut r)).g) i).Has
        (C.mulVec (F c) i) := by
      simp only [Matrix.mulVec, dotProduct]
      refine Has_isum _ _ fun j => Has_mul (HC i j) ?_
      have e1 : F c j = (evalAt P.eq (P.eqOut j) (fun i => (B.v0 i : ℝ) / S) ((B.y0 : ℝ) / S)
          ((B.x0 : ℝ) / S) + ((∑ k : Fin n, (g j).getD k 0 * s k) + (g j).getD n 0) * dy)
          + (g j).getD (n + 1) 0 * dx := by
        rw [hFc j]
        conv_lhs => rw [ofFn_getD (g j) (hl j), dot_ofFn, sum_snoc2]
        have : ∑ k : Fin n, (g j).getD k 0 * (s k * dy) = (∑ k : Fin n, (g j).getD k 0 * s k) * dy := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [this]; ring
      rw [e1]
      refine Has_add (Has_add (H0 j) (Has_mul ?_ Hdy)) (Has_mul (HasL_getD (hg j) _) Hdx)
      exact Has_add (Has_isum _ _ fun k => Has_mul (HasL_getD (hg j) _) (Hs k)) (HasL_getD (hg j) _)
    exact Has_mag H
  exact ⟨hr0, hder, hce, hlt⟩

/-! ## The solution and its derivative -/

variable {m : ℕ}

lemma Kraw.lip {P : Progs m} {B : BoxData m} {y x : ℝ} {C M : Matrix (Fin m) (Fin m) ℝ}
    (hder : ∀ a b : Fin m → ℝ, Tube B y a → Tube B y b →
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ J : Matrix (Fin m) (Fin m) ℝ, (∀ i j, |(1 - C * J) i j| ≤ M i j) ∧
        ∀ i, HasDerivAt (fun t => Fv P (a + t • (b - a)) y x i) (J.mulVec (b - a) i) t)
    {a b : Fin m → ℝ} (ha : Tube B y a) (hb : Tube B y b) (d : Fin m → ℝ)
    (hd : ∀ j, |b j - a j| ≤ d j) (i : Fin m) :
    |(b i - C.mulVec (Fv P b y x) i) - (a i - C.mulVec (Fv P a y x) i)| ≤ ∑ j, M i j * d j := by
  have hD : ∀ t ∈ Icc (0 : ℝ) 1, ∃ dv : ℝ,
      HasDerivAt (fun t => (a + t • (b - a)) i - C.mulVec (Fv P (a + t • (b - a)) y x) i) dv t ∧
        ‖dv‖ ≤ ∑ j, M i j * d j := by
    intro t ht
    obtain ⟨J, hJ, hF⟩ := hder a b ha hb t ht
    refine ⟨((1 - C * J).mulVec (b - a)) i, ?_, ?_⟩
    · have h1 : HasDerivAt (fun t : ℝ => (a + t • (b - a)) i) ((b - a) i) t := by
        have := ((hasDerivAt_id t).mul_const ((b - a) i)).const_add (a i)
        simpa using this
      have h2 : HasDerivAt (fun t => C.mulVec (Fv P (a + t • (b - a)) y x) i)
          (C.mulVec (J.mulVec (b - a)) i) t := by
        simp only [Matrix.mulVec, dotProduct]
        exact HasDerivAt.fun_sum fun j _ => (hF j).const_mul (C i j)
      refine (h1.sub h2).congr_deriv ?_
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
      rfl
    · simp only [Matrix.mulVec, dotProduct]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      exact mul_le_mul (hJ i j) (hd j) (norm_nonneg _) (le_trans (abs_nonneg _) (hJ i j))
  choose! dv hdv hbd using hD
  have := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t => (a + t • (b - a)) i - C.mulVec (Fv P (a + t • (b - a)) y x) i)
    (C := ∑ j, M i j * d j)
    (fun t ht => (hdv t ht).hasDerivWithinAt) (fun t ht => hbd t ⟨ht.1, ht.2.le⟩)
  simpa [Real.norm_eq_abs] using this

variable {C M : Matrix (Fin m) (Fin m) ℝ} {e : Fin m → ℝ}

lemma cen_tube {P : Progs m} {B : BoxData m} {y x : ℝ} (K : Kraw P B y x C M e) : Tube B y (cen B y) :=
  fun i => by simpa using (K.rpos i).le

lemma Kraw.exists_unique {P : Progs m} {B : BoxData m} {y x : ℝ} (K : Kraw P B y x C M e) :
    ∃! v : Fin m → ℝ, Tube B y v ∧ Fv P v y x = 0 := by
  exact krawczyk (fun v => Fv P v y x) (cen B y) (rad B) e C M K.rpos K.hder K.he K.hlt

lemma Kraw.strict {P : Progs m} {B : BoxData m} {y x : ℝ} (K : Kraw P B y x C M e) {v : Fin m → ℝ}
    (hv : Tube B y v) (h0 : Fv P v y x = 0) (i : Fin m) : |v i - cen B y i| < rad B i := by
  have hder := K.hder; have he := K.he; have hlt := K.hlt
  have h := Kraw.lip hder (cen_tube K) hv (rad B) (fun j => hv j) i
  rw [h0, Matrix.mulVec_zero, Pi.zero_apply, sub_zero] at h
  have e1 : v i - cen B y i = (v i - (cen B y i - C.mulVec (Fv P (cen B y) y x) i))
      - C.mulVec (Fv P (cen B y) y x) i := by ring
  have := hlt i
  have h2 := he i
  rw [e1]
  exact lt_of_le_of_lt (le_trans (abs_sub _ _) (add_le_add h h2)) (by linarith)

/-- The derivative of a solution branch: `w` is the derivative if the residual along `(v + h w, y + h)`
vanishes to first order. -/
theorem branch_deriv {P : Progs m} {B : BoxData m} {x : ℝ} (z : ℝ → Fin m → ℝ)
    (K : ∀ y, InY B y → Kraw P B y x C M e)
    (hz : ∀ y, InY B y → Tube B y (z y) ∧ Fv P (z y) y x = 0)
    (y1 : ℝ) (h1 : InY B y1) (w : Fin m → ℝ)
    (hw : ∀ j, HasDerivAt (fun h => Fv P (z y1 + h • w) (y1 + h) x j) 0 0) (i : Fin m) :
    HasDerivWithinAt (fun y => z y i) (w i) {y | InY B y} y1 := by
  have K1 := K y1 h1
  set a : ℝ → Fin m → ℝ := fun y => z y1 + (y - y1) • w with ha
  have a1 : a y1 = z y1 := by simp [ha]
  have strict := K1.strict (hz y1 h1).1 (hz y1 h1).2
  have near : ∀ᶠ y in nhds y1, Tube B y (a y) := by
    unfold Tube
    refine Filter.eventually_all.2 fun j => ?_
    have c : Continuous fun y => |a y j - cen B y j| := by
      simp only [ha, cen, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    have : |a y1 j - cen B y1 j| < rad B j := by rw [a1]; exact strict j
    exact (c.continuousAt.eventually_lt_const this).mono fun y h => h.le
  have res : ∀ j, (fun y => Fv P (a y) y x j) =o[nhds y1] fun y => y - y1 := by
    intro j
    have h := hasDerivAt_iff_isLittleO_nhds_zero.1 (hw j)
    simp only [smul_zero, sub_zero, zero_add, zero_smul, add_zero] at h
    have e0 : Fv P (z y1) y1 x j = 0 := by rw [(hz y1 h1).2]; rfl
    simp only [e0, sub_zero] at h
    have t : Filter.Tendsto (fun y => y - y1) (nhds y1) (nhds 0) := by
      have : Continuous fun y : ℝ => y - y1 := by fun_prop
      simpa using this.tendsto y1
    have := h.comp_tendsto t
    refine this.congr_left fun y => ?_
    simp [ha, Function.comp]
  set q : ℝ := ‖fun j => (∑ k, M j k * rad B k) / rad B j‖ with hq
  have hq1 : q < 1 := by
    refine (pi_norm_lt_iff one_pos).2 fun j => ?_
    have hr := K1.rpos j
    have h0 : 0 ≤ e j := le_trans (abs_nonneg _) (K1.he j)
    obtain ⟨J, hJ, -⟩ := K1.hder _ _ (cen_tube K1) (cen_tube K1) 0 ⟨le_rfl, zero_le_one⟩
    have s0 : 0 ≤ ∑ k, M j k * rad B k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (le_trans (abs_nonneg _) (hJ j k)) (K1.rpos k).le
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg s0 hr.le), div_lt_one hr]
    linarith [K1.hlt j]
  set ε : ℝ → ℝ := fun y => ‖fun j => C.mulVec (Fv P (a y) y x) j / rad B j‖ with hε
  have εo : ε =o[nhds y1] fun y => y - y1 := by
    refine Asymptotics.IsLittleO.norm_left ?_
    refine Asymptotics.isLittleO_pi.2 fun j => ?_
    have h1 : (fun y => C.mulVec (Fv P (a y) y x) j) =o[nhds y1] fun y => y - y1 := by
      simp only [Matrix.mulVec, dotProduct]
      exact Asymptotics.IsLittleO.fun_sum fun k _ => (res k).const_mul_left (C j k)
    refine (h1.const_mul_left (rad B j)⁻¹).congr_left fun y => ?_
    rw [div_eq_inv_mul]
  have bound : ∀ᶠ y in nhdsWithin y1 {y | InY B y},
      ‖z y i - z y1 i - (y - y1) * w i‖ ≤ rad B i / (1 - q) * ‖ε y‖ := by
    filter_upwards [self_mem_nhdsWithin, near.filter_mono nhdsWithin_le_nhds] with y hy hay
    have Ky := K y hy
    set Δ : Fin m → ℝ := z y - a y with hΔ
    set l : ℝ := ‖fun j => Δ j / rad B j‖ with hl
    have hl0 : 0 ≤ l := norm_nonneg _
    have dle : ∀ j, |Δ j| ≤ l * rad B j := by
      intro j
      have := norm_le_pi_norm (fun j => Δ j / rad B j) j
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (K1.rpos j), div_le_iff₀ (K1.rpos j)] at this
      exact this
    have key : l ≤ q * l + ε y := by
      refine (pi_norm_le_iff_of_nonneg (add_nonneg (mul_nonneg (norm_nonneg _) hl0)
        (norm_nonneg _))).2 fun j => ?_
      have hr := K1.rpos j
      have h := Kraw.lip Ky.hder hay (hz y hy).1 (fun k => l * rad B k) (fun k => dle k) j
      rw [(hz y hy).2, Matrix.mulVec_zero, Pi.zero_apply, sub_zero] at h
      have h1 : |Δ j| ≤ ∑ k, M j k * (l * rad B k) + |C.mulVec (Fv P (a y) y x) j| := by
        have e1 : Δ j = (z y j - (a y j - C.mulVec (Fv P (a y) y x) j))
            - C.mulVec (Fv P (a y) y x) j := by simp [hΔ]; ring
        rw [e1]
        exact le_trans (abs_sub _ _) (add_le_add h le_rfl)
      have h2 : ∑ k, M j k * (l * rad B k) = (∑ k, M j k * rad B k) * l := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
      have q1 : (∑ k, M j k * rad B k) / rad B j ≤ q :=
        le_trans (le_abs_self _) (norm_le_pi_norm (fun j => (∑ k, M j k * rad B k) / rad B j) j)
      have q2 : |C.mulVec (Fv P (a y) y x) j| / rad B j ≤ ε y := by
        have := norm_le_pi_norm (fun j => C.mulVec (Fv P (a y) y x) j / rad B j) j
        rwa [Real.norm_eq_abs, abs_div, abs_of_pos hr] at this
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hr]
      calc |Δ j| / rad B j ≤ ((∑ k, M j k * rad B k) * l + |C.mulVec (Fv P (a y) y x) j|) / rad B j :=
            div_le_div_of_nonneg_right (h2 ▸ h1) hr.le
        _ = (∑ k, M j k * rad B k) / rad B j * l + |C.mulVec (Fv P (a y) y x) j| / rad B j := by ring
        _ ≤ q * l + ε y := add_le_add (mul_le_mul_of_nonneg_right q1 hl0) q2
    have lb : l ≤ ε y / (1 - q) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have e2 : z y i - z y1 i - (y - y1) * w i = Δ i := by simp [hΔ, ha]; ring
    have en : ‖ε y‖ = ε y := Real.norm_of_nonneg (norm_nonneg _)
    rw [e2, Real.norm_eq_abs, en]
    refine le_trans (dle i) (le_trans (mul_le_mul_of_nonneg_right lb (K1.rpos i).le) (le_of_eq ?_))
    ring
  rw [hasDerivWithinAt_iff_isLittleO]
  simp only [smul_eq_mul]
  exact (Asymptotics.IsBigO.of_bound _ bound).trans_isLittleO (εo.mono nhdsWithin_le_nhds)

#print axioms IA.branch_deriv
end IA
