import Concave
import WT1c

/-! # Generic lemmas for the window: tube inclusions, continuity on the diagonal, symmetry -/

open MeasureTheory Set

namespace IA

variable {n : ℕ}

/-- Tube of `A` at `y = ya / S` lies in the tube of `B` at `y = yb / S`. -/
def inclOK (A B : BoxData n) (ya yb : Int) : Bool :=
  (List.ofFn fun i : Fin n =>
    decide (((A.v0 i * S + A.sl i * (ya - A.y0)) - (B.v0 i * S + B.sl i * (yb - B.y0))).natAbs
      + A.r i * S ≤ B.r i * S)).all id

lemma cen_int (A : BoxData n) (ya : Int) (i : Fin n) :
    cen A ((ya : ℝ) / S) i = ((A.v0 i * S + A.sl i * (ya - A.y0) : Int) : ℝ) / S / S := by
  have hS := S_pos
  unfold cen
  push_cast
  field_simp

lemma inclOK_cen {A B : BoxData n} {ya yb : Int} (h : inclOK A B ya yb = true) (i : Fin n) :
    |cen A ((ya : ℝ) / S) i - cen B ((yb : ℝ) / S) i| + rad A i ≤ rad B i := by
  have hS := S_pos
  have h1 := List.all_eq_true.1 h _ (List.mem_ofFn.2 ⟨i, rfl⟩)
  simp only [id_eq, decide_eq_true_eq] at h1
  rw [cen_int, cen_int, ← sub_div, ← sub_div, ← Int.cast_sub]
  unfold rad
  set d : Int := (A.v0 i * S + A.sl i * (ya - A.y0)) - (B.v0 i * S + B.sl i * (yb - B.y0))
    with hd
  have h2 : |(d : ℝ)| + (A.r i : ℝ) * (S : ℝ) ≤ (B.r i : ℝ) * (S : ℝ) := by
    have : ((d.natAbs : Int)) + A.r i * S ≤ B.r i * S := h1
    rw [Int.natCast_natAbs] at this
    exact_mod_cast this
  rw [abs_div, abs_div, abs_of_pos hS, div_div,
    show (A.r i : ℝ) / S = (A.r i : ℝ) * S / (S * S) by field_simp,
    show (B.r i : ℝ) / S = (B.r i : ℝ) * S / (S * S) by field_simp, ← add_div]
  exact div_le_div_of_nonneg_right h2 (mul_pos hS hS).le

lemma inclOK_sound {A B : BoxData n} {ya yb : Int} (h : inclOK A B ya yb = true)
    {v : Fin n → ℝ} (t : Tube A ((ya : ℝ) / S) v) : Tube B ((yb : ℝ) / S) v := by
  intro i
  have h1 := inclOK_cen h i
  have h2 := t i
  have := abs_sub_le (v i) (cen A ((ya : ℝ) / S) i) (cen B ((yb : ℝ) / S) i)
  linarith

/-- The same over a whole stretch of `y`, for a tube `A` that does not move with `y`. -/
lemma inclOK_range {A B : BoxData n} {ya y1 y2 : Int} (h1 : inclOK A B ya y1 = true)
    (h2 : inclOK A B ya y2 = true) (hsl : ∀ i, A.sl i = 0) {y y' : ℝ}
    (hy : y ∈ Icc ((y1 : ℝ) / S) ((y2 : ℝ) / S)) {v : Fin n → ℝ} (t : Tube A y' v) :
    Tube B y v := by
  intro i
  have c : ∀ u w : ℝ, cen A u i = cen A w i := fun u w => by simp [cen, hsl i]
  have a := inclOK_cen h1 i
  have b := inclOK_cen h2 i
  have t' := t i
  rw [c y' ((ya : ℝ) / S)] at t'
  set p := cen A ((ya : ℝ) / S) i
  have key : |p - cen B y i| ≤ rad B i - rad A i := by
    have a' := abs_le.1 (show |p - cen B ((y1 : ℝ) / S) i| ≤ rad B i - rad A i by linarith)
    have b' := abs_le.1 (show |p - cen B ((y2 : ℝ) / S) i| ≤ rad B i - rad A i by linarith)
    unfold cen at a' b' ⊢
    rw [abs_le]
    rcases le_total 0 ((B.sl i : ℝ) / S) with s | s
    · have q1 := mul_le_mul_of_nonneg_left (sub_le_sub_right hy.1 ((B.y0 : ℝ) / S)) s
      have q2 := mul_le_mul_of_nonneg_left (sub_le_sub_right hy.2 ((B.y0 : ℝ) / S)) s
      constructor <;> linarith [a'.1, a'.2, b'.1, b'.2]
    · have q1 := mul_le_mul_of_nonpos_left (sub_le_sub_right hy.1 ((B.y0 : ℝ) / S)) s
      have q2 := mul_le_mul_of_nonpos_left (sub_le_sub_right hy.2 ((B.y0 : ℝ) / S)) s
      constructor <;> linarith [a'.1, a'.2, b'.1, b'.2]
  have := abs_sub_le (v i) p (cen B y i)
  linarith

/-- Inclusion at both ends of a stretch of `y` gives inclusion along it; both tubes may move with `y`. -/
lemma inclOK_range2 {A B : BoxData n} {y1 y2 : Int} (h1 : inclOK A B y1 y1 = true)
    (h2 : inclOK A B y2 y2 = true) {y : ℝ} (hy : y ∈ Icc ((y1 : ℝ) / S) ((y2 : ℝ) / S))
    {v : Fin n → ℝ} (t : Tube A y v) : Tube B y v := by
  intro i
  have a := inclOK_cen h1 i
  have b := inclOK_cen h2 i
  have key : |cen A y i - cen B y i| ≤ rad B i - rad A i := by
    have a' := abs_le.1 (show |cen A ((y1 : ℝ) / S) i - cen B ((y1 : ℝ) / S) i| ≤ rad B i - rad A i by
      linarith)
    have b' := abs_le.1 (show |cen A ((y2 : ℝ) / S) i - cen B ((y2 : ℝ) / S) i| ≤ rad B i - rad A i by
      linarith)
    have lin : ∀ u : ℝ, cen A u i - cen B u i = (cen A 0 i - cen B 0 i)
        + ((A.sl i : ℝ) / S - (B.sl i : ℝ) / S) * u := fun u => by unfold cen; ring
    rw [lin] at a' b'
    rw [lin, abs_le]
    rcases le_total 0 ((A.sl i : ℝ) / S - (B.sl i : ℝ) / S) with s | s
    · have q1 := mul_le_mul_of_nonneg_left hy.1 s
      have q2 := mul_le_mul_of_nonneg_left hy.2 s
      constructor <;> linarith [a'.1, a'.2, b'.1, b'.2]
    · have q1 := mul_le_mul_of_nonpos_left hy.1 s
      have q2 := mul_le_mul_of_nonpos_left hy.2 s
      constructor <;> linarith [a'.1, a'.2, b'.1, b'.2]
  have := abs_sub_le (v i) (cen A y i) (cen B y i)
  have := t i
  linarith

lemma vIv_of_tube {B : BoxData n} {y : ℝ} (hy : InY B y) {v : Fin n → ℝ} (t : Tube B y v) :
    ∀ k, (vIv B k).Has (v k) := by
  intro k
  have Hp : (pIv B k).Has (cen B y k) := Has_add (Has_pt _) (Has_mul (Has_pt _) (Has_ivPm hy))
  have := Has_add Hp (Has_ivPm (t k))
  rwa [add_sub_cancel] at this

lemma Has_yIv {B : BoxData n} {y : ℝ} (hy : InY B y) : (yIv B).Has y := by
  have := Has_add (Has_pt B.y0) (Has_ivPm hy); rwa [add_sub_cancel] at this

lemma Has_xIv {B : BoxData n} {x : ℝ} (hx : InX B x) : (xIv B).Has x := by
  have := Has_add (Has_pt B.x0) (Has_ivPm hx); rwa [add_sub_cancel] at this

/-- The positivity conditions hold everywhere in the tube. -/
lemma conds_of_tube {P : Progs n} {B : BoxData n} (hc : condOK P B = true)
    (hi : iiiOK P B = true) {x y : ℝ} (hx : InX B x) (hy : InY B y) {v : Fin n → ℝ}
    (t : Tube B y v) :
    (∀ o ∈ P.condOut, 0 < evalAt P.cond o v y x) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ o ∈ P.iiiOut,
      0 < (rrun P.iii (List.ofFn (Fin.snoc (snoc2 v y x) u))).getD o 0) := by
  have Hv := vIv_of_tube hy t
  constructor
  · intro o ho
    unfold condOK at hc
    split at hc
    swap
    · cases hc
    rename_i R hR
    obtain ⟨hlen, hpos⟩ := allPos_mem hc o ho
    exact pos_of_Has (val_sound hR (slot_eq hlen) _
      (fun j => Has_snoc2 Hv (Has_yIv hy) (Has_xIv hx) j)) hpos
  · intro u hu o ho
    refine iiiRec_sound P B Hv (Has_yIv hy) (Has_xIv hx) P.subs 0 1 one_pos hi u ?_ o ho
    simpa using hu

/-! ## Continuity of the solution on the diagonal `y = x` -/

lemma F_lip {P : Progs n} {B : BoxData n} (h : eqOK P B = true) :
    ∃ K : Fin n → ℝ, ∀ v : Fin n → ℝ, ∀ y1 x1 y2 x2 : ℝ, InY B y1 → InX B x1 → InY B y2 →
      InX B x2 → (∀ k, (vIv B k).Has (v k)) → ∀ j,
      |Fv P v y2 x2 j - Fv P v y1 x1 j| ≤ K j * (|y2 - y1| + |x2 - x1|) := by
  have hS := S_pos
  unfold eqOK at h
  split at h
  swap
  · cases h
  rename_i R0 RP RV h0 hP hV
  simp only [Bool.and_eq_true] at h
  have oV := h.1.2
  have outs : ∀ i, RV[P.eqOut i]? = some (slot RV (P.eqOut i)) := by
    intro i
    refine slot_eq ?_
    have := List.all_eq_true.1 oV _ (List.mem_ofFn.2 ⟨i, rfl⟩)
    simpa using this
  refine ⟨fun j => ∑ k : Fin (n + 2), ((gget (slot RV (P.eqOut j)).g k).mag : ℝ) / S,
    fun v y1 x1 y2 x2 hy1 hx1 hy2 hx2 Hv j => ?_⟩
  set base : Fin (n + 2) → ℝ := snoc2 v y1 x1 with hbase
  set dir : Fin (n + 2) → ℝ := snoc2 (fun _ => 0) (y2 - y1) (x2 - x1) with hdir
  have hline : ∀ t : ℝ, (fun k => base k + t * dir k)
      = snoc2 v (y1 + t * (y2 - y1)) (x1 + t * (x2 - x1)) := by
    intro t
    funext k
    simp only [hbase, hdir, snoc2]
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simp
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simp
    · simp
  have between : ∀ (I : Iv) (a b t : ℝ), I.Has a → I.Has b → t ∈ Icc (0 : ℝ) 1 →
      I.Has (a + t * (b - a)) := by
    intro I a b t ha hb ht
    have hu : a + t * (b - a) ≤ max a b := by
      nlinarith [ht.1, ht.2, le_max_left a b, le_max_right a b]
    have hl : min a b ≤ a + t * (b - a) := by
      nlinarith [ht.1, ht.2, min_le_left a b, min_le_right a b]
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right hl hS.le)
      rcases le_total a b with c | c
      · rw [min_eq_left c]; exact ha.1
      · rw [min_eq_right c]; exact hb.1
    · refine le_trans (mul_le_mul_of_nonneg_right hu hS.le) ?_
      rcases le_total a b with c | c
      · rw [max_eq_right c]; exact hb.2
      · rw [max_eq_left c]; exact ha.2
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, (vIn B k).Has (base k + t * dir k) := by
    intro t ht k
    rw [show base k + t * dir k = (fun k => base k + t * dir k) k from rfl, hline]
    exact Has_snoc2 Hv (between _ _ _ _ (Has_yIv hy1) (Has_yIv hy2) ht)
      (between _ _ _ _ (Has_xIv hx1) (Has_xIv hx2) ht) k
  set f : ℝ → ℝ := fun t =>
    (rrun P.eq (List.ofFn fun k => base k + t * dir k)).getD (P.eqOut j) 0 with hf
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, ∃ g : List ℝ, HasL (slot RV (P.eqOut j)).g g ∧
      g.length = n + 2 ∧ HasDerivAt f (dot g (List.ofFn dir)) t := fun t ht =>
    grad_sound hV (outs j) base dir t (hin t ht)
  choose! g hg hl hd' using hd
  obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope f (fun t => dot (g t) (List.ofFn dir))
    zero_lt_one (fun t ht => (hd' t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd' t (Ioo_subset_Icc_self ht))
  have tI := Ioo_subset_Icc_self ht
  have f1 : f 1 = Fv P v y2 x2 j := by
    simp only [hf, hline, one_mul, add_sub_cancel]; rfl
  have f0 : f 0 = Fv P v y1 x1 j := by
    simp only [hf, hline, zero_mul, add_zero]; rfl
  rw [f1, f0, sub_zero, div_one] at heq
  rw [← heq, ofFn_getD (m := n + 2) (g t) (hl t tI), dot_ofFn]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [abs_mul]
  refine mul_le_mul (Has_mag (HasL_getD (hg t tI) k)) ?_ (abs_nonneg _)
    (le_trans (abs_nonneg _) (Has_mag (HasL_getD (hg t tI) k)))
  simp only [hdir, snoc2]
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simp
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simp
  · simp only [Fin.snoc_castSucc, abs_zero]
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- A coordinate of the solution depends continuously on `x` along `y = x`. -/
lemma diag_cont {P : Progs n} {B : BoxData n} (h : eqOK P B = true) (hsl : ∀ i, B.sl i = 0)
    {a b : ℝ} (hab : ∀ x ∈ Icc a b, InY B x ∧ InX B x) (i : Fin n) :
    ContinuousOn (fun x => sol P B x x i) (Icc a b) := by
  classical
  obtain ⟨C, M, e, K⟩ := kraw_of_eqOK P B h
  obtain ⟨L, hL⟩ := F_lip h
  have c : ∀ (u w : ℝ) (v : Fin n → ℝ), Tube B u v → Tube B w v := by
    intro u w v t k
    have : cen B w k = cen B u k := by simp [cen, hsl k]
    rw [this]; exact t k
  rcases (Icc a b).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
  · rw [he]; exact continuousOn_empty _
  have K0 := K x0 x0 (hab x0 hx0).1 (hab x0 hx0).2
  have M0 : ∀ i j, 0 ≤ M i j := by
    intro i j
    obtain ⟨J, hJ, -⟩ := K0.hder _ _ (cen_tube K0) (cen_tube K0) 0 ⟨le_rfl, zero_le_one⟩
    exact le_trans (abs_nonneg _) (hJ i j)
  set r := rad B with hr
  set q : ℝ := ‖fun j => (∑ k, M j k * r k) / r j‖ with hq
  have hq1 : q < 1 := by
    refine (pi_norm_lt_iff one_pos).2 fun j => ?_
    have rj := K0.rpos j
    have h0 : 0 ≤ e j := le_trans (abs_nonneg _) (K0.he j)
    have h1 := K0.hlt j
    have h2 : 0 ≤ ∑ k, M j k * r k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (M0 j k) (K0.rpos k).le
    rw [Real.norm_of_nonneg (div_nonneg h2 rj.le), div_lt_one rj]
    linarith
  set cst : Fin n → ℝ := fun j => (∑ k, |C j k| * L k) * 2 with hcst
  set N : ℝ := ‖fun j => cst j / r j‖ with hN
  have key : ∀ x1 ∈ Icc a b, ∀ x2 ∈ Icc a b, ∀ j,
      |sol P B x2 x2 j - sol P B x1 x1 j| ≤ r j * (N / (1 - q)) * |x2 - x1| := by
    intro x1 h1 x2 h2 j
    have s1 := sol_spec h (x := x1) (y := x1) (hab x1 h1).2 (hab x1 h1).1
    have s2 := sol_spec h (x := x2) (y := x2) (hab x2 h2).2 (hab x2 h2).1
    set z1 := sol P B x1 x1 with hz1
    set z2 := sol P B x2 x2 with hz2
    have K2 := K x2 x2 (hab x2 h2).1 (hab x2 h2).2
    set d : Fin n → ℝ := fun k => z2 k - z1 k with hd
    set D : ℝ := ‖fun k => d k / r k‖ with hD
    have dD : ∀ k, |d k| ≤ r k * D := by
      intro k
      have := norm_le_pi_norm (fun k => d k / r k) k
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (K0.rpos k), div_le_iff₀ (K0.rpos k)] at this
      rw [mul_comm]; exact this
    have D0 : 0 ≤ D := norm_nonneg _
    have Fb : ∀ k, |Fv P z1 x2 x2 k| ≤ L k * (|x2 - x1| + |x2 - x1|) := by
      intro k
      have := hL z1 x1 x1 x2 x2 (hab x1 h1).1 (hab x1 h1).2 (hab x2 h2).1 (hab x2 h2).2
        (vIv_of_tube (hab x1 h1).1 s1.1) k
      rwa [show Fv P z1 x1 x1 k = 0 from by rw [s1.2]; rfl, sub_zero] at this
    have step : ∀ k, |d k| ≤ r k * (q * D) + cst k * |x2 - x1| := by
      intro k
      have l := Kraw.lip K2.hder (c x1 x2 z1 s1.1) s2.1 (fun m => |d m|) (fun m => le_rfl) k
      rw [s2.2] at l
      simp only [Matrix.mulVec_zero, Pi.zero_apply, sub_zero] at l
      have cF : |C.mulVec (Fv P z1 x2 x2) k| ≤ cst k * |x2 - x1| := by
        simp only [Matrix.mulVec, dotProduct, hcst]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun m _ => ?_
        rw [abs_mul]
        refine le_trans (mul_le_mul_of_nonneg_left (Fb m) (abs_nonneg _)) (le_of_eq (by ring))
      have Md : ∑ m, M k m * |d m| ≤ r k * (q * D) := by
        have e1 : ∑ m, M k m * |d m| ≤ (∑ m, M k m * r m) * D := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun m _ => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (dD m) (M0 k m)
        have e2 : (∑ m, M k m * r m) ≤ r k * q := by
          have := norm_le_pi_norm (fun j => (∑ k, M j k * r k) / r j) k
          rw [Real.norm_eq_abs] at this
          have := le_trans (le_abs_self _) this
          rw [div_le_iff₀ (K0.rpos k)] at this
          rw [mul_comm]; exact this
        calc _ ≤ (∑ m, M k m * r m) * D := e1
          _ ≤ (r k * q) * D := mul_le_mul_of_nonneg_right e2 D0
          _ = r k * (q * D) := by ring
      have tri : |d k| ≤ |z2 k - (z1 k - C.mulVec (Fv P z1 x2 x2) k)|
          + |C.mulVec (Fv P z1 x2 x2) k| := by
        have := abs_sub (z2 k - (z1 k - C.mulVec (Fv P z1 x2 x2) k))
          (C.mulVec (Fv P z1 x2 x2) k)
        refine le_trans (le_of_eq ?_) this
        simp only [hd]
        congr 1; ring
      linarith
    have hD2 : D ≤ q * D + N * |x2 - x1| := by
      have q0 : 0 ≤ q := norm_nonneg _
      have N0 : 0 ≤ N := norm_nonneg _
      refine (pi_norm_le_iff_of_nonneg (add_nonneg (mul_nonneg q0 D0)
        (mul_nonneg N0 (abs_nonneg _)))).2 fun k => ?_
      have rk := K0.rpos k
      rw [Real.norm_eq_abs, abs_div, abs_of_pos rk, div_le_iff₀ rk]
      have cN : cst k ≤ r k * N := by
        have := norm_le_pi_norm (fun j => cst j / r j) k
        rw [Real.norm_eq_abs] at this
        have := le_trans (le_abs_self _) this
        rw [div_le_iff₀ rk] at this
        rw [mul_comm]; exact this
      have := mul_le_mul_of_nonneg_right cN (abs_nonneg (x2 - x1))
      have := step k
      linarith
    have hD3 : D ≤ N / (1 - q) * |x2 - x1| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      linarith
    have := mul_le_mul_of_nonneg_left hD3 (K0.rpos j).le
    calc |d j| ≤ r j * D := dD j
      _ ≤ r j * (N / (1 - q) * |x2 - x1|) := this
      _ = _ := by ring
  refine (LipschitzOnWith.of_dist_le_mul (K := (r i * (N / (1 - q))).toNNReal)
    fun u hu w hw => ?_).continuousOn
  rw [Real.dist_eq, Real.dist_eq]
  exact le_trans (key w hw u hu i)
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _))

end IA

/-! ## The symmetric point of the system T1c -/

namespace Cert.T1c
open IA Hotelling Cert

attribute [local irreducible] IA.evalAt IA.rrun IA.J

def sig : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]

lemma lemma_D_sym {x z E a b : ℝ} (h : Side x x z E a (b - z) (a + z) b) :
    ∃ μ : Measure ℝ, PriceEq x x z μ μ ∧ value x z μ μ = E := by
  set μ := h.pw.μ h.atom_nonneg with hμ
  have s : IsStrategy μ := h.pw.strategy _ h.ha.le h.hb3
  have v : value x z μ μ = E := by
    have := s.prob
    refine value_of_ae ?_
    filter_upwards [h.pw.ae_supp h.atom_nonneg] with p hp
    refine h.payoff_supp ?_
    rcases hp with ⟨p1, p2⟩ | ⟨p1, p2⟩
    · have q1 : a ≤ p := p1
      have q2 : p < b - z := p2
      exact Or.inl ⟨by linarith, q2⟩
    · have q1 : a + z ≤ p := p1
      have q2 : p ≤ b := p2
      exact Or.inr ⟨q1, by linarith⟩
  exact ⟨μ, ⟨s, s, fun p hp => v.symm ▸ h.payoff_le hp, fun p hp => v.symm ▸ h.payoff_le hp⟩, v⟩

/-- Swapping the two firms permutes the equations at `y = x`, so it maps zeros to zeros. -/
lemma F_sig (v : Fin 6 → ℝ) (x : ℝ) (h : Fv (progs 1) v x x = 0) :
    Fv (progs 1) (fun i => v (sig i)) x x = 0 := by
  have h' : ∀ k, evalAt (progs 0).eq ((progs 0).eqOut k) v x x = 0 := fun k => congrFun h k
  funext k
  show evalAt (progs 0).eq ((progs 0).eqOut k) (fun i => v (sig i)) x x = 0
  fin_cases k
  · show evalAt (progs 0).eq ((progs 0).eqOut 0) (fun i => v (sig i)) x x = 0
    rw [eq0]; exact (eq3 v x x).symm.trans (h' 3)
  · show evalAt (progs 0).eq ((progs 0).eqOut 1) (fun i => v (sig i)) x x = 0
    rw [eq1]; exact (eq4 v x x).symm.trans (h' 4)
  · show evalAt (progs 0).eq ((progs 0).eqOut 2) (fun i => v (sig i)) x x = 0
    rw [eq2]; exact (eq5 v x x).symm.trans (h' 5)
  · show evalAt (progs 0).eq ((progs 0).eqOut 3) (fun i => v (sig i)) x x = 0
    rw [eq3]; exact (eq0 v x x).symm.trans (h' 0)
  · show evalAt (progs 0).eq ((progs 0).eqOut 4) (fun i => v (sig i)) x x = 0
    rw [eq4]; exact (eq1 v x x).symm.trans (h' 1)
  · show evalAt (progs 0).eq ((progs 0).eqOut 5) (fun i => v (sig i)) x x = 0
    rw [eq5]; exact (eq2 v x x).symm.trans (h' 2)

end Cert.T1c
