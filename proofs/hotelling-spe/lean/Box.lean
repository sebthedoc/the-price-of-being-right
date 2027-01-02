import Interval
open Set MeasureTheory
/-! # The box checker -/

open MeasureTheory Set intervalIntegral

namespace IA

def unit (d k : Nat) : List Iv := (List.range d).map fun j => if j = k then Iv.pt S else Iv.pt 0

lemma HasL_ofFn : ∀ {n : ℕ} (I : Fin n → Iv) (a : Fin n → ℝ), (∀ k, (I k).Has (a k)) →
    HasL (List.ofFn I) (List.ofFn a)
  | 0, _, _, _ => by simp [HasL]
  | n + 1, I, a, h => by
    rw [List.ofFn_succ, List.ofFn_succ]
    exact ⟨h 0, HasL_ofFn _ _ fun k => h k.succ⟩

lemma dot_ofFn : ∀ {n : ℕ} (g b : Fin n → ℝ), dot (List.ofFn g) (List.ofFn b) = ∑ k, g k * b k
  | 0, _, _ => by simp [dot]
  | n + 1, g, b => by
    rw [List.ofFn_succ, List.ofFn_succ, Fin.sum_univ_succ]
    simp only [dot]
    rw [dot_ofFn]

lemma Inv_ofFn (γ' : List ℝ) (t : ℝ) : ∀ {n : ℕ} (D : Fin n → Dual) (f : Fin n → ℝ → ℝ),
    (∀ k, Good γ' t (D k) (f k)) → Inv γ' t (List.ofFn D) (List.ofFn f)
  | 0, _, _, _ => by simp [Inv]
  | n + 1, D, f, h => by
    rw [List.ofFn_succ, List.ofFn_succ]
    exact ⟨h 0, Inv_ofFn γ' t _ _ fun k => h k.succ⟩

/-- Inputs without derivatives. -/
def in0 {m : ℕ} (I : Fin m → Iv) : List Dual := List.ofFn fun k => ⟨I k, []⟩
/-- Inputs with unit gradients. -/
def in1 {m : ℕ} (I : Fin m → Iv) : List Dual := List.ofFn fun k => ⟨I k, unit m k⟩

lemma val_sound {m : ℕ} {I : Fin m → Iv} {prog : List Op} {R : List Dual} {o : Nat} {D : Dual}
    (hr : run 0 prog (in0 I) = some R) (ho : R[o]? = some D) (a : Fin m → ℝ)
    (ha : ∀ k, (I k).Has (a k)) : D.v.Has ((rrun prog (List.ofFn a)).getD o 0) := by
  have hi : Inv [] 0 (in0 I) (List.ofFn fun k (_ : ℝ) => a k) := by
    refine Inv_ofFn _ _ _ _ fun k => ⟨ha k, [], trivial, rfl, ?_⟩
    simpa [dot] using hasDerivAt_const (0 : ℝ) (a k)
  have h := run_sound (d := 0) (γ' := []) (t := 0) rfl _ _ _ _ hi hr
  obtain ⟨f, hf, hg⟩ := Inv_get h o D ho
  have e := paths_apply 0 prog (List.ofFn fun k (_ : ℝ) => a k)
  rw [List.map_ofFn] at e
  have : (rrun prog (List.ofFn a)).getD o 0 = f 0 := by
    have e' : (List.ofFn ((fun f => f 0) ∘ fun k (_ : ℝ) => a k)) = List.ofFn a := rfl
    rw [e'] at e
    rw [← e, getD_map _ _ _ hf]
  rw [this]; exact hg.1

lemma grad_sound {m : ℕ} {I : Fin m → Iv} {prog : List Op} {R : List Dual} {o : Nat} {D : Dual}
    (hr : run m prog (in1 I) = some R) (ho : R[o]? = some D) (a b : Fin m → ℝ) (t : ℝ)
    (ha : ∀ k, (I k).Has (a k + t * b k)) :
    ∃ g, HasL D.g g ∧ g.length = m ∧
      HasDerivAt (fun s => (rrun prog (List.ofFn fun k => a k + s * b k)).getD o 0)
        (dot g (List.ofFn b)) t := by
  have hi : Inv (List.ofFn b) t (in1 I) (List.ofFn fun k (s : ℝ) => a k + s * b k) := by
    refine Inv_ofFn _ _ _ _ fun k => ⟨ha k, List.ofFn fun j => if j = k then 1 else 0, ?_, by simp, ?_⟩
    · have : unit m k = List.ofFn fun j : Fin m => if j = k then Iv.pt S else Iv.pt 0 := by
        unfold unit
        refine List.ext_getElem (by simp) fun i h1 h2 => ?_
        simp [Fin.ext_iff]
      show HasL (unit m k) _
      rw [this]
      refine HasL_ofFn _ _ fun j => ?_
      split_ifs <;> simp [Iv.Has, Iv.pt]
    · rw [dot_ofFn]
      have : ∑ j, (if j = k then (1 : ℝ) else 0) * b j = b k := by simp
      rw [this]
      have := ((hasDerivAt_id t).mul_const (b k)).const_add (a k)
      simpa using this
  have h := run_sound (d := m) (γ' := List.ofFn b) (t := t) (by simp) _ _ _ _ hi hr
  obtain ⟨f, hf, -, g, hg, hl, hd⟩ := Inv_get h o D ho
  refine ⟨g, hg, by simpa using hl, ?_⟩
  have e : (fun s => (rrun prog (List.ofFn fun k => a k + s * b k)).getD o 0) = f := by
    funext s
    have e := paths_apply s prog (List.ofFn fun k (s : ℝ) => a k + s * b k)
    rw [List.map_ofFn] at e
    have e' : (List.ofFn ((fun f => f s) ∘ fun k (s : ℝ) => a k + s * b k))
        = List.ofFn fun k => a k + s * b k := rfl
    rw [e'] at e
    rw [← e, getD_map _ _ _ hf]
  rw [e]; exact hd

/-- The `j`-th entry of an interval gradient. -/
def gget (g : List Iv) (j : Nat) : Iv := g.getD j (Iv.pt 0)

lemma HasL_getD : ∀ {G : List Iv} {g : List ℝ}, HasL G g → ∀ j, (gget G j).Has (g.getD j 0)
  | [], [], _, j => by simp [gget, Iv.Has, Iv.pt]
  | [], _ :: _, h, _ => absurd h (by simp [HasL])
  | _ :: _, [], h, _ => absurd h (by simp [HasL])
  | _ :: _, _ :: _, h, 0 => by simpa [gget] using h.1
  | _ :: _, _ :: _, h, j + 1 => by simpa [gget] using HasL_getD h.2 j

lemma ofFn_getD {m : ℕ} (g : List ℝ) (h : g.length = m) : g = List.ofFn fun k : Fin m => g.getD k 0 := by
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => ?_
  simp [List.getD_eq_getElem?_getD, h1]

def isum {n : ℕ} (f : Fin n → Iv) : Iv := (List.ofFn f).foldr Iv.add (Iv.pt 0)

lemma Has_isum : ∀ {n : ℕ} (f : Fin n → Iv) (x : Fin n → ℝ), (∀ k, (f k).Has (x k)) →
    (isum f).Has (∑ k, x k)
  | 0, _, _, _ => by simp [isum, Iv.Has, Iv.pt]
  | n + 1, f, x, h => by
    unfold isum
    rw [List.ofFn_succ, List.foldr_cons, Fin.sum_univ_succ]
    exact Has_add (h 0) (Has_isum _ _ fun k => h k.succ)

/-- The slot `o` of a run. -/
def slot (R : List Dual) (o : Nat) : Dual := R.getD o ⟨Iv.pt 0, []⟩

lemma slot_eq {R : List Dual} {o : Nat} (h : o < R.length) : R[o]? = some (slot R o) := by
  simp [slot, List.getD_eq_getElem?_getD, h]

/-- All listed slots exist and have positive lower bound. -/
def allPos (R : List Dual) : List Nat → Bool
  | [] => true
  | o :: os => decide (o < R.length) && decide (0 < (slot R o).v.lo) && allPos R os

lemma allPos_mem {R : List Dual} : ∀ {os : List Nat}, allPos R os = true → ∀ o ∈ os,
    o < R.length ∧ 0 < (slot R o).v.lo
  | [], _, o, h => by simp at h
  | a :: os, h, o, ho => by
    simp only [allPos, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 ho with rfl | ho
    · exact h.1
    · exact allPos_mem h.2 o ho

lemma pos_of_Has {I : Iv} {x : ℝ} (h : I.Has x) (hl : 0 < I.lo) : 0 < x := by
  have : (0 : ℝ) < x * S := lt_of_lt_of_le (by exact_mod_cast hl) h.1
  exact pos_of_mul_pos_left this S_pos.le

/-- Data of one box: centre `v0 + sl (y - y0)`, radius `r`, preconditioner `C` (all scaled by `S`). -/
structure BoxData (n : ℕ) where
  v0 : Fin n → Int
  sl : Fin n → Int
  r : Fin n → Int
  C : Fin n → Fin n → Int
  y0 : Int
  hy : Int
  x0 : Int
  hx : Int

structure Progs (n : ℕ) where
  eq : List Op
  eqOut : Fin n → Nat
  cond : List Op
  condOut : List Nat
  iii : List Op
  iiiOut : List Nat
  subs : Nat

variable {n : ℕ}

def snoc2 {α : Type*} (f : Fin n → α) (a b : α) : Fin (n + 2) → α := Fin.snoc (Fin.snoc f a) b

def ivPm (r : Int) : Iv := ⟨-r, r⟩

def ptIn (B : BoxData n) : Fin (n + 2) → Iv :=
  snoc2 (fun i => Iv.pt (B.v0 i)) (Iv.pt B.y0) (Iv.pt B.x0)
def yIv (B : BoxData n) : Iv := (Iv.pt B.y0).add (ivPm B.hy)
def xIv (B : BoxData n) : Iv := (Iv.pt B.x0).add (ivPm B.hx)
def pIv (B : BoxData n) (i : Fin n) : Iv := (Iv.pt (B.v0 i)).add ((Iv.pt (B.sl i)).mul (ivPm B.hy))
def pIn (B : BoxData n) : Fin (n + 2) → Iv := snoc2 (pIv B) (yIv B) (xIv B)
def vIv (B : BoxData n) (i : Fin n) : Iv := (pIv B i).add (ivPm (B.r i))
def vIn (B : BoxData n) : Fin (n + 2) → Iv := snoc2 (vIv B) (yIv B) (xIv B)

/-- `δ_ij - Σ_r C_ir J_rj` -/
def mIv (B : BoxData n) (J : Fin n → List Iv) (i j : Fin n) : Iv :=
  (Iv.pt (if i = j then S else 0)).sub (isum fun r => (Iv.pt (B.C i r)).mul (gget (J r) j))

/-- Total derivative in `y` along the centre line, equation `r`. -/
def dIv (B : BoxData n) (JP : Fin n → List Iv) (r : Fin n) : Iv :=
  (isum fun c : Fin n => (gget (JP r) c).mul (Iv.pt (B.sl c))).add (gget (JP r) n)

def eIv (B : BoxData n) (F0 : Fin n → Iv) (JP : Fin n → List Iv) (i : Fin n) : Iv :=
  isum fun r => (Iv.pt (B.C i r)).mul
    (((F0 r).add ((dIv B JP r).mul (ivPm B.hy))).add ((gget (JP r) (n + 1)).mul (ivPm B.hx)))

def krawOK (B : BoxData n) (F0 : Fin n → Iv) (JP JV : Fin n → List Iv) : Bool :=
  (List.ofFn fun i : Fin n =>
    decide (0 < B.r i) &&
    decide ((eIv B F0 JP i).mag * S
      + (List.ofFn fun j => (mIv B JV i j).mag * B.r j).foldr (· + ·) 0 < B.r i * S)).all id

def outsOK (R : List Dual) (o : Fin n → Nat) : Bool :=
  (List.ofFn fun i => decide (o i < R.length)).all id

def uIv (k N : Nat) : Iv := ⟨fdiv (k * S) N, cdiv ((k + 1) * S) N⟩

/-- Positivity of all outputs on `u ∈ [k/N, (k+1)/N]` by one interval evaluation. -/
def iiiLeaf (P : Progs n) (B : BoxData n) (k N : Nat) : Bool :=
  match run 0 P.iii (in0 (Fin.snoc (vIn B) (uIv k N))) with
  | some R => allPos R P.iiiOut
  | none => false

/-- Adaptive bisection in `u`, at most `f` levels below `[k/N, (k+1)/N]`. -/
def iiiRec (P : Progs n) (B : BoxData n) : Nat → Nat → Nat → Bool
  | 0, k, N => iiiLeaf P B k N
  | f + 1, k, N =>
    iiiLeaf P B k N || (iiiRec P B f (2 * k) (2 * N) && iiiRec P B f (2 * k + 1) (2 * N))

/-- `P.subs` is the maximal depth of the bisection. -/
def iiiOK (P : Progs n) (B : BoxData n) : Bool := iiiRec P B P.subs 0 1

def condOK (P : Progs n) (B : BoxData n) : Bool :=
  match run 0 P.cond (in0 (vIn B)) with
  | some R => allPos R P.condOut
  | none => false

def eqOK (P : Progs n) (B : BoxData n) : Bool :=
  match run 0 P.eq (in0 (ptIn B)), run (n + 2) P.eq (in1 (pIn B)), run (n + 2) P.eq (in1 (vIn B)) with
  | some R0, some RP, some RV =>
    outsOK R0 P.eqOut && outsOK RP P.eqOut && outsOK RV P.eqOut &&
      krawOK B (fun i => (slot R0 (P.eqOut i)).v) (fun i => (slot RP (P.eqOut i)).g)
        (fun i => (slot RV (P.eqOut i)).g)
  | _, _, _ => false

def checkBox (P : Progs n) (B : BoxData n) : Bool :=
  decide (0 ≤ B.hy) && decide (0 ≤ B.hx) && eqOK P B && condOK P B && iiiOK P B

/-- Value of slot `o` at the unknowns `v` and parameters `y, x`. -/
noncomputable def evalAt (prog : List Op) (o : Nat) (v : Fin n → ℝ) (y x : ℝ) : ℝ :=
  (rrun prog (List.ofFn (snoc2 v y x))).getD o 0

lemma Has_ivPm {r : Int} {t : ℝ} (h : |t| ≤ (r : ℝ) / S) : (ivPm r).Has t := Has_of_abs h

lemma snoc2_forall {α : Type*} {p : Fin (n + 2) → α → Prop} {f : Fin n → α} {a b : α}
    (h1 : ∀ i : Fin n, p i.castSucc.castSucc (f i)) (h2 : p (Fin.last n).castSucc a)
    (h3 : p (Fin.last (n + 1)) b) : ∀ k, p k (snoc2 f a b k) := by
  intro k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simpa [snoc2] using h3
  · refine Fin.lastCases ?_ (fun i => ?_) k
    · simpa [snoc2] using h2
    · simpa [snoc2] using h1 i

lemma Has_snoc2 {I : Fin n → Iv} {a b : Iv} {v : Fin n → ℝ} {y x : ℝ} (h1 : ∀ i, (I i).Has (v i))
    (h2 : a.Has y) (h3 : b.Has x) : ∀ k, (snoc2 I a b k).Has (snoc2 v y x k) := by
  intro k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simpa [snoc2] using h3
  · refine Fin.lastCases ?_ (fun i => ?_) k
    · simpa [snoc2] using h2
    · simpa [snoc2] using h1 i

lemma sum_snoc2 (g : List ℝ) (f : Fin n → ℝ) (a b : ℝ) :
    ∑ k : Fin (n + 2), g.getD k 0 * snoc2 f a b k
      = (∑ c : Fin n, g.getD c 0 * f c) + g.getD n 0 * a + g.getD (n + 1) 0 * b := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp [snoc2]

lemma iiiLeaf_sound (P : Progs n) (B : BoxData n) {v : Fin n → ℝ} {y x : ℝ}
    (hv : ∀ i, (vIv B i).Has (v i)) (hy : (yIv B).Has y) (hx : (xIv B).Has x) (k N : Nat)
    (hN : 0 < N) (h : iiiLeaf P B k N = true) (u : ℝ)
    (hu : u ∈ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N)) (o : Nat) (ho : o ∈ P.iiiOut) :
    0 < (rrun P.iii (List.ofFn (Fin.snoc (snoc2 v y x) u))).getD o 0 := by
  have hS := S_pos
  have Hu : (uIv k N).Has u := by
    have hNi : ((N : Int)) ≠ 0 := by omega
    constructor
    · refine le_trans (fdiv_le _ hNi) ?_
      have := mul_le_mul_of_nonneg_right hu.1 hS.le
      push_cast
      rwa [mul_div_right_comm]
    · refine le_trans ?_ (le_cdiv _ hNi)
      have := mul_le_mul_of_nonneg_right hu.2 hS.le
      push_cast
      rwa [mul_div_right_comm]
  unfold iiiLeaf at h
  split at h
  swap
  · cases h
  rename_i R hR
  obtain ⟨hlen, hpos⟩ := allPos_mem h o ho
  refine pos_of_Has (val_sound hR (slot_eq hlen) _ (fun j => ?_)) hpos
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simpa using Hu
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact Has_snoc2 hv hy hx j

lemma iiiRec_sound (P : Progs n) (B : BoxData n) {v : Fin n → ℝ} {y x : ℝ}
    (hv : ∀ i, (vIv B i).Has (v i)) (hy : (yIv B).Has y) (hx : (xIv B).Has x) :
    ∀ (f k N : Nat), 0 < N → iiiRec P B f k N = true →
      ∀ u ∈ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N), ∀ o ∈ P.iiiOut,
        0 < (rrun P.iii (List.ofFn (Fin.snoc (snoc2 v y x) u))).getD o 0
  | 0, k, N, hN, h, u, hu, o, ho => iiiLeaf_sound P B hv hy hx k N hN h u hu o ho
  | f + 1, k, N, hN, h, u, hu, o, ho => by
    rw [iiiRec, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact iiiLeaf_sound P B hv hy hx k N hN h u hu o ho
    have hN2 : 0 < 2 * N := by omega
    have e1 : (((2 * k : Nat)) : ℝ) / ((2 * N : Nat) : ℝ) = (k : ℝ) / N := by
      push_cast; rw [mul_div_mul_left _ _ two_ne_zero]
    have e2 : ((((2 * k + 1 : Nat)) : ℝ) + 1) / ((2 * N : Nat) : ℝ) = ((k : ℝ) + 1) / N := by
      push_cast
      rw [show (2 : ℝ) * k + 1 + 1 = 2 * ((k : ℝ) + 1) by ring, mul_div_mul_left _ _ two_ne_zero]
    have e3 : ((((2 * k : Nat)) : ℝ) + 1) / ((2 * N : Nat) : ℝ)
        = (((2 * k + 1 : Nat)) : ℝ) / ((2 * N : Nat) : ℝ) := by push_cast; ring
    rcases le_total u ((((2 * k + 1 : Nat)) : ℝ) / ((2 * N : Nat) : ℝ)) with hm | hm
    · exact iiiRec_sound P B hv hy hx f (2 * k) (2 * N) hN2 h1 u
        ⟨e1 ▸ hu.1, e3 ▸ hm⟩ o ho
    · exact iiiRec_sound P B hv hy hx f (2 * k + 1) (2 * N) hN2 h2 u ⟨hm, e2 ▸ hu.2⟩ o ho

theorem checkBox_sound (P : Progs n) (B : BoxData n) (h : checkBox P B = true) (y x : ℝ)
    (hy : |y - (B.y0 : ℝ) / S| ≤ (B.hy : ℝ) / S) (hx : |x - (B.x0 : ℝ) / S| ≤ (B.hx : ℝ) / S) :
    ∃ v : Fin n → ℝ, (∀ i, evalAt P.eq (P.eqOut i) v y x = 0) ∧
      (∀ o ∈ P.condOut, 0 < evalAt P.cond o v y x) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ o ∈ P.iiiOut,
        0 < (rrun P.iii (List.ofFn (Fin.snoc (snoc2 v y x) u))).getD o 0) := by
  classical
  simp only [checkBox, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_, _⟩, heq⟩, hcond⟩, hiii⟩ := h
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
  set dy := y - (B.y0 : ℝ) / S with hdy
  set dx := x - (B.x0 : ℝ) / S with hdx
  set s : Fin n → ℝ := fun i => (B.sl i : ℝ) / S with hs
  set c : Fin n → ℝ := fun i => (B.v0 i : ℝ) / S + s i * dy with hc
  set r : Fin n → ℝ := fun i => (B.r i : ℝ) / S with hr
  set C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (B.C i j : ℝ) / S with hC
  set F : (Fin n → ℝ) → (Fin n → ℝ) := fun v i => evalAt P.eq (P.eqOut i) v y x with hF
  set M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    ((mIv B (fun r => (slot RV (P.eqOut r)).g) i j).mag : ℝ) / S with hM
  set e : Fin n → ℝ := fun i =>
    ((eIv B (fun r => (slot R0 (P.eqOut r)).v) (fun r => (slot RP (P.eqOut r)).g) i).mag : ℝ) / S
    with he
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
  obtain ⟨v, ⟨hv, hFv⟩, -⟩ := krawczyk F c r e C M hr0 hder hce hlt
  refine ⟨v, fun i => congrFun hFv i, fun o ho => ?_, fun u hu o ho => ?_⟩
  · unfold condOK at hcond
    split at hcond
    swap
    · cases hcond
    rename_i R hR
    obtain ⟨hlen, hpos⟩ := allPos_mem hcond o ho
    exact pos_of_Has (val_sound hR (slot_eq hlen) _ (Has_snoc2 (Hbox v hv) Hy Hx)) hpos
  · exact iiiRec_sound P B (Hbox v hv) Hy Hx P.subs 0 1 one_pos hiii u
      (by simpa using hu) o ho

/-- Lets the two halves of a bisection be checked as separate declarations. -/
lemma iiiRec_node (P : Progs n) (B : BoxData n) (f k N : Nat) (h1 : iiiRec P B f (2 * k) (2 * N) = true)
    (h2 : iiiRec P B f (2 * k + 1) (2 * N) = true) : iiiRec P B (f + 1) k N = true := by
  rw [iiiRec, h1, h2, Bool.and_self, Bool.or_true]

lemma checkBox_intro (P : Progs n) (B : BoxData n) (h0 : (decide (0 ≤ B.hy) && decide (0 ≤ B.hx)) = true)
    (h1 : eqOK P B = true) (h2 : condOK P B = true) (h3 : iiiOK P B = true) : checkBox P B = true := by
  simp only [checkBox, h0, h1, h2, h3, Bool.and_self]

end IA

#print axioms IA.checkBox_sound
