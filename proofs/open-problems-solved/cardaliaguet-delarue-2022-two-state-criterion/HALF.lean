/- HALF.lean: beta = 1/2 (MAIN9.md, section 5.7), and the lemmas on transport of signs that section 5.8 uses too.
Lemma 12 (ii) (L21, L12B.lean) is taken as the hypothesis `Lemma12ii`, in its exact form. -/
import JOIN23
import L12

set_option linter.all false
set_option maxHeartbeats 800000

namespace HALF

open Set Real Finset MeasureTheory Filter Exit
open scoped Topology NNReal

variable {g g' : ℝ → ℝ} {β S : ℝ}

/-- the statement of L12.lemma12ii, L12B.lean -/
def Lemma12ii (β : ℝ) (g g' : ℝ → ℝ) : Prop :=
  ∀ (s0 x1 : ℝ), 0 ≤ s0 → 0 ≤ x1 → x1 ≤ 1 → L12.Region g g' s0 x1 → ∀ e : ℝ, 0 < e →
    ∀ᶠ M : ℕ in atTop, ∀ V W : ℕ → ℝ → ℝ, FIN.Sys β s0 g M V W → ∀ t ∈ Icc 0 s0,
      (∀ i < M, (i:ℝ)/M ≤ x1 → |(M:ℝ) * (V (i+1) t - V i t) - L12.Vx β g g' t ((i:ℝ)/M)| ≤ e) ∧
      (∀ i, 1 ≤ i → i ≤ M → (i:ℝ)/M ≤ x1 → |(M:ℝ) * (W (i-1) t - W i t) - (-(L12.Wx β g g' t ((i:ℝ)/M)))| ≤ e)

lemma sys_mono {s0 : ℝ} (le : s0 ≤ S) {M : ℕ} {V W : ℕ → ℝ → ℝ} (h : FIN.Sys β S g M V W) : FIN.Sys β s0 g M V W := by
  have sub : Icc (0:ℝ) s0 ⊆ Icc 0 S := Icc_subset_Icc_right le
  exact ⟨fun i hi t ht => (h.Veq i hi t (sub ht)).mono sub, fun i hi t ht => (h.Weq i hi t (sub ht)).mono sub,
    h.V0, h.W0⟩

/-! ## transport of positive parts, with weights -/

/-- summation by parts for the one-way transport -/
lemma by_parts (w q : ℕ → ℝ) (I : ℕ) :
    ∑ i ∈ Finset.Icc 1 I, (w i * (((i:ℝ)-1) * q (i-1)) - w i * ((i:ℝ) * q i))
      = (∑ i ∈ Finset.Ico 1 I, (i:ℝ) * q i * (w (i+1) - w i)) - w I * ((I:ℝ) * q I) := by
  induction I with
  | zero => simp
  | succ I ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ I+1), ih, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos I with h | h
    · subst h; simp
    · rw [Finset.sum_Ico_succ_top h]; push_cast; ring

/-- **positive parts**: under (i-1) p_(i-1) f_(i-1) - (i p_i + pb_i) f_i + S_i, a weighted sum of the positive parts
grows at most by the sources, if the weights satisfy wd_i + i p_i (w_(i+1) - w_i) <= 0 -/
lemma transport_pos {s u B C : ℝ} {I : ℕ} (p pb f Sr w wd : ℕ → ℝ → ℝ) (B0 : 0 ≤ B)
    (pn : ∀ i ≤ I, ∀ t ∈ Icc s u, 0 ≤ p i t ∧ p i t ≤ B)
    (pbn : ∀ i, 1 ≤ i → i ≤ I → ∀ t ∈ Icc s u, 0 ≤ pb i t ∧ pb i t ≤ B)
    (fd : ∀ i, 1 ≤ i → i ≤ I → ∀ t ∈ Icc s u, HasDerivWithinAt (f i)
      (((i:ℝ)-1) * p (i-1) t * f (i-1) t - ((i:ℝ) * p i t + pb i t) * f i t + Sr i t) (Icc s u) t)
    (wder : ∀ i, 1 ≤ i → i ≤ I → ∀ t ∈ Icc s u, HasDerivWithinAt (w i) (wd i t) (Icc s u) t)
    (wr : ∀ i, 1 ≤ i → i ≤ I → ∀ t ∈ Icc s u, 0 ≤ w i t ∧ w i t ≤ 1)
    (mono : ∀ i, 1 ≤ i → i < I → ∀ t ∈ Icc s u, wd i t + (i:ℝ) * p i t * (w (i+1) t - w i t) ≤ 0)
    (top : 1 ≤ I → ∀ t ∈ Icc s u, wd I t ≤ 0)
    (src : ∀ t ∈ Icc s u, ∑ i ∈ Finset.Icc 1 I, w i t * max (Sr i t) 0 ≤ C)
    {t : ℝ} (ht : t ∈ Icc s u) :
    ∑ i ∈ Finset.Icc 1 I, w i t * max (f i t) 0
      ≤ (∑ i ∈ Finset.Icc 1 I, w i s * max (f i s) 0) + C * (t - s) := by
  have su : s ≤ u := ht.1.trans ht.2
  have sI : s ∈ Icc s u := ⟨le_rfl, su⟩
  refine le_of_forall_pos_le_add fun e e0 => ?_
  set A : ℝ := (I:ℝ)/2 + (2*(I:ℝ)+1) * B * I * (u - s) with hA
  have A0 : 0 ≤ A := by
    have h1 : 0 ≤ u - s := sub_nonneg.2 su
    positivity
  set δ := e/(A+1) with hδ
  have δ0 : 0 < δ := div_pos e0 (by linarith)
  set r : ℝ → ℝ := fun y => sqrt (y^2 + δ^2) with hr
  set φ : ℝ → ℝ := fun y => (y + r y)/2 with hφ
  set φ' : ℝ → ℝ := fun y => (1 + y/r y)/2 with hφ'
  have rp : ∀ y, 0 < r y := fun y => sqrt_pos.2 (by positivity)
  have r2 : ∀ y, r y ^ 2 = y^2 + δ^2 := fun y => sq_sqrt (by positivity)
  have absr : ∀ y, |y| ≤ r y := fun y => by
    refine abs_le_of_sq_le_sq ?_ (rp y).le
    rw [r2]; nlinarith
  have rle : ∀ y, r y ≤ |y| + δ := fun y => by
    refine (sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    have : 0 ≤ |y| * δ := mul_nonneg (abs_nonneg _) δ0.le
    nlinarith [sq_abs y]
  have φd : ∀ y, HasDerivAt φ (φ' y) y := fun y => by
    have h1 : HasDerivAt (fun y => y^2 + δ^2) (2*y) y := by
      simpa using (hasDerivAt_pow 2 y).add_const (δ^2)
    have h2 := h1.sqrt (show y^2 + δ^2 ≠ 0 by positivity)
    refine (((hasDerivAt_id y).add h2).div_const 2).congr_deriv ?_
    have := (rp y).ne'
    simp only [hφ', hr] at this ⊢
    field_simp
  have φ'r : ∀ y, 0 ≤ φ' y ∧ φ' y ≤ 1 := fun y => by
    have h := abs_le.1 (absr y)
    have a : y/r y ≤ 1 := (div_le_one (rp y)).2 h.2
    have b : -1 ≤ y/r y := (le_div_iff₀ (rp y)).2 (by linarith)
    simp only [hφ']; constructor <;> linarith
  have φlo : ∀ y, max y 0 ≤ φ y := fun y => by
    have h := abs_le.1 (absr y)
    simp only [hφ]; exact max_le (by linarith) (by linarith)
  have φhi : ∀ y, φ y ≤ max y 0 + δ/2 := fun y => by
    have h := rle y
    simp only [hφ]
    rcases le_total 0 y with c | c
    · rw [abs_of_nonneg c] at h; rw [max_eq_left c]; linarith
    · rw [abs_of_nonpos c] at h; rw [max_eq_right c]; linarith
  -- convexity
  have conv : ∀ a b, φ' b * (a - b) ≤ φ a - φ b := fun a b => by
    have key : a * b + δ^2 ≤ r a * r b := by
      have h : (a*b + δ^2)^2 ≤ (r a * r b)^2 := by
        rw [mul_pow, r2, r2]; nlinarith [mul_nonneg (sq_nonneg δ) (sq_nonneg (a - b))]
      exact (le_abs_self _).trans (abs_le_of_sq_le_sq h (mul_pos (rp a) (rp b)).le |>.trans le_rfl)
    have e : φ a - φ b - φ' b * (a - b) = (r a * r b - (a*b + δ^2))/(2 * r b) := by
      have h := (rp b).ne'
      have q := r2 b
      simp only [hφ, hφ']
      field_simp
      linear_combination (-1) * q
    have : 0 ≤ (r a * r b - (a*b + δ^2))/(2 * r b) := div_nonneg (by linarith) (by linarith [rp b])
    linarith
  have defect : ∀ y, 0 ≤ φ y - φ' y * y ∧ φ y - φ' y * y ≤ δ/2 := fun y => by
    have h := (rp y).ne'
    have e : φ y - φ' y * y = δ^2/(2 * r y) := by
      have q := r2 y
      simp only [hφ, hφ']
      field_simp
      linear_combination q
    rw [e]
    have dr : δ ≤ r y := by
      have := sqrt_le_sqrt (show δ^2 ≤ y^2 + δ^2 by nlinarith [sq_nonneg y])
      rwa [sqrt_sq δ0.le] at this
    refine ⟨div_nonneg (sq_nonneg _) (by linarith [rp y]), (div_le_iff₀ (by linarith [rp y])).2 ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left dr δ0.le]
  set G : ℝ → ℝ := fun t => ∑ i ∈ Finset.Icc 1 I, w i t * φ (f i t) with hG
  set K : ℝ := C + δ * ((2*(I:ℝ)+1) * B * I) with hK
  set Gd : ℝ → ℝ := fun t => ∑ i ∈ Finset.Icc 1 I, (wd i t * φ (f i t) + w i t * (φ' (f i t) *
    (((i:ℝ)-1) * p (i-1) t * f (i-1) t - ((i:ℝ) * p i t + pb i t) * f i t + Sr i t))) with hGd
  have Gder : ∀ t ∈ Icc s u, HasDerivWithinAt G (Gd t) (Icc s u) t := fun t ht => by
    refine HasDerivWithinAt.fun_sum fun i hi => ?_
    have h := Finset.mem_Icc.1 hi
    exact (wder i h.1 h.2 t ht).mul ((φd _).comp_hasDerivWithinAt t (fd i h.1 h.2 t ht))
  have Gle : ∀ t ∈ Icc s u, Gd t ≤ K := fun t ht => by
    set q : ℕ → ℝ := fun i => p i t * φ (f i t) with hq
    have one : ∀ i ∈ Finset.Icc 1 I, wd i t * φ (f i t) + w i t * (φ' (f i t) *
        (((i:ℝ)-1) * p (i-1) t * f (i-1) t - ((i:ℝ) * p i t + pb i t) * f i t + Sr i t))
        ≤ wd i t * φ (f i t) + (w i t * (((i:ℝ)-1) * q (i-1)) - w i t * ((i:ℝ) * q i))
          + w i t * max (Sr i t) 0 + δ * ((2*(I:ℝ)+1) * B) := by
      intro i hi
      have h := Finset.mem_Icc.1 hi
      have w01 := wr i h.1 h.2 t ht
      have p1 := pn (i-1) (by omega) t ht
      have p2 := pn i h.2 t ht
      have b := pbn i h.1 h.2 t ht
      have i1 : (1:ℝ) ≤ i := by exact_mod_cast h.1
      have iI : (i:ℝ) ≤ I := by exact_mod_cast h.2
      have d' := φ'r (f i t)
      set c1 := ((i:ℝ)-1) * p (i-1) t with hc1
      set c2 := (i:ℝ) * p i t + pb i t with hc2
      have c10 : 0 ≤ c1 := mul_nonneg (by linarith) p1.1
      have c20 : 0 ≤ c2 := add_nonneg (mul_nonneg (by linarith) p2.1) b.1
      have c1u : c1 ≤ I * B := mul_le_mul (by linarith) p1.2 p1.1 (Nat.cast_nonneg _)
      have c2u : c2 ≤ I * B + B := add_le_add (mul_le_mul iI p2.2 p2.1 (Nat.cast_nonneg _)) b.2
      have A1 : φ' (f i t) * f (i-1) t * c1
          ≤ (φ (f (i-1) t) - φ (f i t) + φ' (f i t) * f i t) * c1 := by
        refine mul_le_mul_of_nonneg_right ?_ c10
        have := conv (f (i-1) t) (f i t)
        linarith
      have df := defect (f i t)
      have A2 : (φ (f i t) - φ' (f i t) * f i t) * (c2 - c1) ≤ δ * ((2*(I:ℝ)+1) * B) := by
        have h1 : (φ (f i t) - φ' (f i t) * f i t) * (c2 - c1)
            ≤ (φ (f i t) - φ' (f i t) * f i t) * ((2*(I:ℝ)+1) * B) := by
          refine mul_le_mul_of_nonneg_left ?_ df.1
          have : (2*(I:ℝ)+1) * B = (I*B + B) + I*B := by ring
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [df.2])
          (mul_nonneg (by positivity) B0))
      have A3 : φ' (f i t) * Sr i t ≤ max (Sr i t) 0 := by
        refine (mul_le_mul_of_nonneg_left (le_max_left (Sr i t) 0) d'.1).trans ?_
        exact mul_le_of_le_one_left (le_max_right _ _) d'.2
      have inner : φ' (f i t) * (c1 * f (i-1) t - c2 * f i t + Sr i t)
          ≤ c1 * φ (f (i-1) t) - c2 * φ (f i t) + max (Sr i t) 0 + δ * ((2*(I:ℝ)+1) * B) := by
        nlinarith [A1, A2, A3]
      have e1 : c1 * φ (f (i-1) t) = ((i:ℝ)-1) * q (i-1) := by simp only [hc1, hq]; ring
      have e2 : (i:ℝ) * q i ≤ c2 * φ (f i t) := by
        have : 0 ≤ pb i t * φ (f i t) := mul_nonneg b.1 ((le_max_right _ _).trans (φlo _))
        have e : c2 * φ (f i t) = (i:ℝ) * q i + pb i t * φ (f i t) := by simp only [hc2, hq]; ring
        linarith
      have m := mul_le_mul_of_nonneg_left inner w01.1
      have m2 := mul_le_mul_of_nonneg_left e2 w01.1
      have d0 : 0 ≤ δ * ((2*(I:ℝ)+1) * B) := mul_nonneg δ0.le (mul_nonneg (by positivity) B0)
      have m3 := mul_le_of_le_one_left d0 w01.2
      rw [e1] at m
      nlinarith [m, m2, m3]
    refine (sum_le_sum one).trans ?_
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, by_parts (fun i => w i t) q I, sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul]
    have main : (∑ i ∈ Finset.Icc 1 I, wd i t * φ (f i t))
        + ((∑ i ∈ Finset.Ico 1 I, (i:ℝ) * q i * (w (i+1) t - w i t)) - w I t * ((I:ℝ) * q I)) ≤ 0 := by
      rcases Nat.eq_zero_or_pos I with h | h
      · subst h; simp
      have split : ∑ i ∈ Finset.Icc 1 I, wd i t * φ (f i t)
          = (∑ i ∈ Finset.Ico 1 I, wd i t * φ (f i t)) + wd I t * φ (f I t) := by
        rw [← Finset.Ico_insert_right h, sum_insert Finset.right_notMem_Ico, add_comm]
      have φ0 : ∀ i, 0 ≤ φ (f i t) := fun i => (le_max_right _ _).trans (φlo _)
      have a : (∑ i ∈ Finset.Ico 1 I, wd i t * φ (f i t))
          + (∑ i ∈ Finset.Ico 1 I, (i:ℝ) * q i * (w (i+1) t - w i t)) ≤ 0 := by
        rw [← sum_add_distrib]
        refine sum_nonpos fun i hi => ?_
        have hh := Finset.mem_Ico.1 hi
        have e : wd i t * φ (f i t) + (i:ℝ) * q i * (w (i+1) t - w i t)
            = (wd i t + (i:ℝ) * p i t * (w (i+1) t - w i t)) * φ (f i t) := by simp only [hq]; ring
        rw [e]
        exact mul_nonpos_of_nonpos_of_nonneg (mono i hh.1 hh.2 t ht) (φ0 i)
      have b : wd I t * φ (f I t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (top h t ht) (φ0 I)
      have c : 0 ≤ w I t * ((I:ℝ) * q I) :=
        mul_nonneg (wr I h le_rfl t ht).1 (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (pn I le_rfl t ht).1 (φ0 I)))
      rw [split]; linarith
    have s' := src t ht
    have e : (I:ℝ) * (δ * ((2*(I:ℝ)+1) * B)) = δ * ((2*(I:ℝ)+1) * B * I) := by ring
    rw [hK, e]; linarith
  have anti : AntitoneOn (fun t => G t - K * t) (Icc s u) := by
    have der : ∀ t ∈ Icc s u, HasDerivWithinAt (fun t => G t - K * t) (Gd t - K) (Icc s u) t := fun t ht => by
      have h := (Gder t ht).sub ((hasDerivWithinAt_id t (Icc s u)).const_mul K)
      rw [mul_one] at h
      exact h
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => Gd t - K) (convex_Icc s u)
      (fun t ht => (der t ht).continuousWithinAt)
      (fun t ht => (der t (interior_subset ht)).mono interior_subset)
      (fun t ht => sub_nonpos.2 (Gle t (interior_subset ht)))
  have step := anti sI ht ht.1
  have lo : ∑ i ∈ Finset.Icc 1 I, w i t * max (f i t) 0 ≤ G t :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (φlo _)
      (wr i (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2 t ht).1
  have hi' : G s ≤ (∑ i ∈ Finset.Icc 1 I, w i s * max (f i s) 0) + (I:ℝ) * (δ/2) := by
    have : ∀ i ∈ Finset.Icc 1 I, w i s * φ (f i s) ≤ w i s * max (f i s) 0 + δ/2 := by
      intro i hi
      have w01 := wr i (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2 s sI
      have := mul_le_mul_of_nonneg_left (φhi (f i s)) w01.1
      have h2 := mul_le_of_le_one_left (show 0 ≤ δ/2 by linarith) w01.2
      rw [mul_add] at this
      linarith
    refine (sum_le_sum this).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have fin : (I:ℝ) * (δ/2) + δ * ((2*(I:ℝ)+1) * B * I) * (t - s) ≤ e := by
    have h1 : δ * ((2*(I:ℝ)+1) * B * I) * (t - s) ≤ δ * ((2*(I:ℝ)+1) * B * I) * (u - s) :=
      mul_le_mul_of_nonneg_left (by linarith [ht.2])
        (mul_nonneg δ0.le (mul_nonneg (mul_nonneg (by positivity) B0) (Nat.cast_nonneg _)))
    have h2 : (I:ℝ) * (δ/2) + δ * ((2*(I:ℝ)+1) * B * I) * (u - s) = δ * A := by rw [hA]; ring
    have h3 : δ * A ≤ e := by
      have h4 : δ * (A+1) = e := by rw [hδ]; field_simp
      nlinarith
    linarith
  have eK : K * t - K * s = C * (t - s) + δ * ((2*(I:ℝ)+1) * B * I) * (t - s) := by rw [hK]; ring
  linarith

/-! ## Lemma 12 (ii) at a time s gives the sign of a - theta e from s on -/

/-- V*_x <= ... : the derivative of g(y(t,x)) in x is nonpositive in the region -/
lemma Gx_nonpos (d : FIN.Data g g') {s x1 : ℝ} (s0 : 0 ≤ s) (x11 : x1 ≤ 1) (R : L12.Region g g' s x1) {x : ℝ}
    (x0 : 0 ≤ x) (xx : x ≤ x1) : L12.Gx g g' s x ≤ 0 := by
  obtain ⟨y01, yx⟩ := L12.Y_spec d s0 x0 (xx.trans x11)
  set y := L12.Y g s x with hy
  have l := R s ⟨s0, le_rfl⟩ y y01 (yx ▸ xx)
  have q : 0 < 1 + s * g y/2 := L12.D_pos d s0 y01
  have Xp : 0 < L12.Xy g g' s y := by unfold L12.Xy; exact mul_pos q (sub_pos.2 l)
  have gn : g' y ≤ 0 := by
    have h := d.anti.derivWithin_nonpos (x := y)
    rwa [(d.der y y01).derivWithin (uniqueDiffOn_Icc_zero_one y y01)] at h
  unfold L12.Gx
  rw [← hy]
  exact mul_nonpos_of_nonpos_of_nonneg gn (inv_nonneg.2 Xp.le)

/-- the sum over i <= I, x_I <= x1, of the negative parts of a - theta e is small from time s on -/
lemma neg_small (h12 : Lemma12ii β g g') (d : FIN.Data g g') (β0 : 0 ≤ β) {s x1 θ : ℝ} (s0 : 0 ≤ s) (sS : s ≤ S)
    (x10 : 0 ≤ x1) (x11 : x1 ≤ 1) (R : L12.Region g g' s x1) (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1)
    (κ : ∀ x ∈ Icc 0 x1, θ ≤ β * (1 + s * L12.G g s x/2)^2) {e : ℝ} (e0 : 0 < e) :
    ∀ᶠ M : ℕ in atTop, ∀ V W : ℕ → ℝ → ℝ, FIN.Sys β S g M V W → ∀ t ∈ Icc s S, ∀ I < M, (I:ℝ)/M ≤ x1 →
      ∑ i ∈ Finset.Icc 1 I, max (-(FIN.av V i t - θ * FIN.ev V W i t)) 0 ≤ e := by
  have g0 : 0 < g 0 := d.pos 0 ⟨le_rfl, zero_le_one⟩
  filter_upwards [h12 s x1 s0 x10 x11 R (e/3) (by linarith), eventually_gt_atTop 0] with M hM M0 V W sys t ht I IM Ix
  have Mr : (0:ℝ) < M := by exact_mod_cast M0
  obtain ⟨A, B⟩ := hM V W (sys_mono sS sys) s ⟨s0, le_rfl⟩
  have sub : Icc s S ⊆ Icc 0 S := Icc_subset_Icc_left s0
  have xi : ∀ i, i ≤ I → (i:ℝ)/M ≤ x1 := fun i hi =>
    (div_le_div_of_nonneg_right (by exact_mod_cast hi) Mr.le).trans Ix
  -- at time s
  have init : ∀ i ∈ Finset.Icc 1 I, max (-(FIN.av V i s - θ * FIN.ev V W i s)) 0 ≤ e / M := by
    intro i hi
    have h := Finset.mem_Icc.1 hi
    have iM : i < M := lt_of_le_of_lt h.2 IM
    refine max_le ?_ (div_nonneg e0.le Mr.le)
    set x := (i:ℝ)/M with hx
    have xx := xi i h.2
    have x0 : 0 ≤ x := by rw [hx]; positivity
    have a1 := abs_le.1 (A i iM xx)
    have b1 := abs_le.1 (B i h.1 iM.le xx)
    rw [← hx] at a1 b1
    have gn := Gx_nonpos d s0 x11 R x0 xx
    have k := κ x ⟨x0, xx⟩
    have qp : 0 < 1 + s * L12.G g s x/2 := by
      unfold L12.G
      exact L12.D_pos d s0 (L12.Y_spec d s0 x0 (xx.trans x11)).1
    set q := 1 + s * L12.G g s x/2 with hq
    set γ := L12.Gx g g' s x with hγ
    have eV : L12.Vx β g g' s x = -β * γ := rfl
    have eW : L12.Wx β g g' s x = -β * γ + γ / q^2 := rfl
    rw [eV] at a1
    rw [eW] at b1
    have ee : FIN.ev V W i s = (W (i-1) s - W i s) + (V (i+1) s - V i s) := by
      unfold FIN.ev FIN.rv
      rw [Nat.sub_add_cancel h.1]; ring
    have ea : FIN.av V i s = V (i+1) s - V i s := rfl
    have main : 0 ≤ -γ * (β - θ/q^2) := by
      refine mul_nonneg (by linarith) (sub_nonneg.2 ((div_le_iff₀ (pow_pos qp 2)).2 k))
    have key : -e ≤ (M:ℝ) * (FIN.av V i s - θ * FIN.ev V W i s) := by
      rw [ee, ea]
      set a := V (i+1) s - V i s with haa
      set w := W (i-1) s - W i s with hww
      have h1 : θ * ((M:ℝ) * w + M * a) ≤ θ * (-(-β * γ + γ / q^2) + (-β * γ) + 2*(e/3)) :=
        mul_le_mul_of_nonneg_left (by linarith [a1.2, b1.2]) θ0
      have h2 : θ * (2*(e/3)) ≤ 2*(e/3) := mul_le_of_le_one_left (by linarith) θ1
      have h3 : -γ * (β - θ/q^2) = -β * γ + θ * (γ / q^2) := by ring
      have h4 : θ * (-(-β * γ + γ / q^2) + (-β * γ) + 2*(e/3)) = -(θ * (γ / q^2)) + θ * (2*(e/3)) := by ring
      have h5 : (M:ℝ) * (a - θ * (w + a)) = M * a - θ * (M * w + M * a) := by ring
      rw [h5]
      linarith [a1.1]
    rw [le_div_iff₀ Mr]
    nlinarith
  have at_s : ∑ i ∈ Finset.Icc 1 I, max (-(FIN.av V i s - θ * FIN.ev V W i s)) 0 ≤ e := by
    refine (sum_le_sum init).trans ?_
    rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ Mr, mul_comm e]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast IM.le) e0.le
  have tr := transport_pos (s := s) (u := S) (B := g 0) (C := 0) (I := I) (FIN.pp V W) (FIN.pbar V W)
    (fun i t => -(FIN.av V i t - θ * FIN.ev V W i t)) (fun i t => -(FIN.Sv θ V W i t)) (fun _ _ => 1) (fun _ _ => 0)
    g0.le
    (fun i hi t ht => by
      have p := FIN.p_range d β0 sys (le_of_lt (lt_of_le_of_lt hi IM)) (sub ht)
      exact ⟨p.1.le, p.2.1⟩)
    (fun i i1 hi t ht => by
      have p := FIN.p_range d β0 sys (le_of_lt (lt_of_le_of_lt hi IM)) (sub ht)
      have q := FIN.p_range d β0 sys (show i-1 ≤ M by omega) (sub ht)
      unfold FIN.pbar
      exact ⟨by linarith [p.1, q.1], by linarith [p.2.1, q.2.1]⟩)
    (fun i i1 hi t ht => by
      have h := ((FIN.lemma2 sys θ i1 (lt_of_le_of_lt hi IM) (sub ht)).mono sub).neg
      refine h.congr_deriv ?_
      ring)
    (fun i _ _ t _ => hasDerivWithinAt_const t _ _)
    (fun i _ _ t _ => ⟨zero_le_one, le_rfl⟩)
    (fun i _ _ t _ => by simp)
    (fun _ t _ => le_rfl)
    (fun t ht => by
      refine le_of_eq (sum_eq_zero fun i hi => ?_)
      have h := Finset.mem_Icc.1 hi
      have sb := (FIN.S_bounds d β0 sys θ0 θ1 h.1 (lt_of_le_of_lt h.2 IM) (sub ht)).1
      rw [one_mul, max_eq_right (neg_nonpos.2 sb)])
    ht
  simp only [one_mul, zero_mul, add_zero] at tr
  exact tr.trans at_s

/-- a small positive time before the planner's first fold -/
lemma small_time (d : FIN.Data g g') {t0 : ℝ} (a0 : 0 < t0) :
    ∃ s, 0 < s ∧ s < t0 ∧ ∀ x1 : ℝ, L12.Region g g' s x1 := by
  have lc : ContinuousOn (fun y => -y * g' y - g y/2) (Icc 0 1) :=
    (continuousOn_id.neg.mul d.dcont).sub ((JOIN.cost_of d).cont.div_const 2)
  obtain ⟨L, hL⟩ := isCompact_Icc.bddAbove_image lc
  have Lp : 0 < |L| + 1 := by positivity
  set s := min (t0/2) (1/(|L| + 1)) with hs
  have sp : 0 < s := lt_min (half_pos a0) (div_pos one_pos Lp)
  refine ⟨s, sp, (min_le_left _ _).trans_lt (by linarith), fun x1 t ht y hy _ => ?_⟩
  have l : L12.lam g g' y ≤ |L| := (hL ⟨y, hy, rfl⟩).trans (le_abs_self L)
  have h1 := mul_le_mul_of_nonneg_left l ht.1
  have h2 := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg L)
  have h3 : s * |L| < 1 := by
    have := (le_div_iff₀ Lp).1 (min_le_right (t0/2) (1/(|L| + 1)))
    rw [← hs] at this
    nlinarith
  linarith

theorem no_convergence_half (h12 : Lemma12ii β g g') (d : FIN.Data g g') (hβ : β = 1/2) {t0 t2 x0 y1 y2 : ℝ} (a0 : 0 < t0)
    (x00 : 0 < x0) (x01 : x0 < 1) (m1 : PLAN.IsMin g t0 x0 y1) (m2 : PLAN.IsMin g t0 x0 y2) (ne : y1 ≠ y2)
    (tt : t0 < t2) (t2S : t2 ≤ S) (M : ℕ → ℕ) (Mlim : Tendsto M atTop atTop) (V W : ℕ → ℕ → ℝ → ℝ)
    (sys : ∀ n, FIN.Sys β S g (M n) (V n) (W n)) :
    ¬ Tendsto (fun n => ∫ t in t0..t2, ∫ x in (0:ℝ)..1, |JOIN.pN (V n) (W n) (M n) t x - PLAN.zval g t x|)
      atTop (𝓝 0) := by
  intro conv
  have β0 : 0 ≤ β := by rw [hβ]; norm_num
  have C := JOIN.cost_of d
  have g0 : 0 < g 0 := d.pos 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨t2', c0, σ, zl, zr, t02, t2m, c00, lip, -, rg, jumps, weak⟩ :=
    PLAN.jump_window C a0 x00 x01 m1 m2 ne (show t0 < (t0+t2)/2 by linarith)
  have S0 : 0 ≤ S := by linarith
  have inside : ∀ t ∈ Icc t0 t2', 0 < t ∧ t < S := fun t ht => ⟨lt_of_lt_of_le a0 ht.1, by linarith [ht.2]⟩
  have inS : ∀ t ∈ Icc t0 t2', t ∈ Icc 0 S := fun t ht => ⟨(inside t ht).1.le, (inside t ht).2.le⟩
  -- only sizes M >= 1
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (Mlim.eventually_ge_atTop 1)
  have shift : Tendsto (fun n : ℕ => n + N0) atTop atTop := tendsto_add_atTop_nat N0
  set M' : ℕ → ℕ := fun n => M (n + N0) with hM'
  set V' : ℕ → ℕ → ℝ → ℝ := fun n => V (n + N0) with hV'
  set W' : ℕ → ℕ → ℝ → ℝ := fun n => W (n + N0) with hW'
  have sys' : ∀ n, FIN.Sys β S g (M' n) (V' n) (W' n) := fun n => sys (n + N0)
  have M0 : ∀ n, 0 < M' n := fun n => hN0 (n + N0) (Nat.le_add_left _ _)
  have M'lim : Tendsto M' atTop atTop := Mlim.comp shift
  set K : ℝ := g 0 + β * g 0 with hK
  have βg : 0 ≤ β * g 0 := mul_nonneg β0 g0.le
  have K0 : 0 ≤ K := by rw [hK]; linarith
  set r : ℕ → ℕ → ℝ → ℝ := fun n i => if i < M' n then FIN.ext S (FIN.rv (V' n) (W' n) i) else fun _ => 0 with hr
  set a : ℕ → ℕ → ℝ → ℝ := fun n i => if i < M' n then FIN.ext S (FIN.av (V' n) i) else fun _ => 0 with ha
  have rv_eq : ∀ n i, i < M' n → ∀ t ∈ Icc 0 S, r n i t = FIN.rv (V' n) (W' n) i t := fun n i hi t ht => by
    simp only [hr, if_pos hi]; exact FIN.ext_eq _ ht
  have av_eq : ∀ n i, i < M' n → ∀ t ∈ Icc 0 S, a n i t = FIN.av (V' n) i t := fun n i hi t ht => by
    simp only [ha, if_pos hi]; exact FIN.ext_eq _ ht
  have Wc : ∀ n i, i ≤ M' n → ContinuousOn (W' n i) (Icc 0 S) := fun n i hi t ht =>
    ((sys' n).Weq i hi t ht).continuousWithinAt
  have pr : ∀ n i, i ≤ M' n → ∀ t ∈ Icc 0 S, 0 < FIN.pp (V' n) (W' n) i t ∧ FIN.pp (V' n) (W' n) i t ≤ g 0 := by
    intro n i hi t ht
    have h := FIN.p_bounds d β0 (sys' n) le_rfl hi ht
    exact ⟨h.2.2, h.2.1.trans (FIN.Zt_le g0 ht.1)⟩
  have ar : ∀ n i, i < M' n → ∀ t ∈ Icc 0 S, 0 ≤ FIN.av (V' n) i t ∧ FIN.av (V' n) i t ≤ β * g 0 :=
    fun n i hi t ht => ⟨FIN.a_nonneg d β0 (sys' n) hi ht, FIN.a_le d β0 (sys' n) hi ht⟩
  have F : ∀ n, SHARP.Fin2 t0 t2' K (M' n) (r n) (a n) := by
    intro n
    refine ⟨M0 n, fun i => ?_, fun i => ?_, fun i i1 iM t ht => ?_, fun i iM t ht => ?_, fun i iM t ht => ?_,
      fun t ht => ?_⟩
    · by_cases hi : i < M' n
      · simp only [hr, if_pos hi]
        exact FIN.ext_cont S0 ((Wc n i hi.le).sub (FIN.V_cont (sys' n) (i := i+1) hi))
      · simp only [hr, if_neg hi]; exact continuous_const
    · by_cases hi : i < M' n
      · simp only [ha, if_pos hi]
        exact FIN.ext_cont S0 ((FIN.V_cont (sys' n) (i := i+1) hi).sub (FIN.V_cont (sys' n) (i := i) hi.le))
      · simp only [ha, if_neg hi]; exact continuous_const
    · have tS := inside t ht
      have i1M : i - 1 < M' n := by omega
      have der := (FIN.eq2 (sys' n) iM (inS t ht)).hasDerivAt (Icc_mem_nhds tS.1 tS.2)
      have ev : r n i =ᶠ[𝓝 t] FIN.rv (V' n) (W' n) i := by
        filter_upwards [Ioo_mem_nhds tS.1 tS.2] with u hu
        exact rv_eq n i iM u (Ioo_subset_Icc_self hu)
      refine (der.congr_of_eventuallyEq ev).congr_deriv ?_
      rw [rv_eq n i iM t (inS t ht), rv_eq n (i-1) i1M t (inS t ht), av_eq n i iM t (inS t ht)]
      unfold FIN.cv FIN.ev
      ring
    · rw [rv_eq n i iM t (inS t ht)]
      have p := pr n i iM.le t (inS t ht)
      have q := ar n i iM t (inS t ht)
      have e : FIN.rv (V' n) (W' n) i t = FIN.pp (V' n) (W' n) i t - FIN.av (V' n) i t := by
        unfold FIN.rv FIN.pp FIN.av; ring
      rw [e, hK]
      exact abs_le.2 ⟨by linarith [p.1, q.2], by linarith [p.2, q.1]⟩
    · rw [av_eq n i iM t (inS t ht)]
      have q := ar n i iM t (inS t ht)
      exact ⟨q.1, by rw [hK]; linarith [q.2]⟩
    · rw [sum_congr rfl fun i hi => av_eq n i (Finset.mem_range.1 hi) t (inS t ht)]
      have e : ∑ i ∈ Finset.range (M' n), FIN.av (V' n) i t = V' n (M' n) t - V' n 0 t :=
        Finset.sum_range_sub (fun i => V' n i t) (M' n)
      have b := FIN.V_bounds d β0 (sys' n) le_rfl (inS t ht)
      rw [e, hK]
      linarith [(b.2 (M' n) le_rfl).2, (b.2 0 (Nat.zero_le _)).1]
  -- the convergence, in the form of SHARP3
  set f : ℕ → ℕ → ℝ → ℝ := fun n i => if i ≤ M' n then FIN.ext S (FIN.pp (V' n) (W' n) i) else fun _ => 0 with hf
  set E : ℕ → ℝ × ℝ → ℝ := fun n q => |f n (min ⌊q.2 * (M' n)⌋₊ (M' n)) q.1 - PLAN.zval g q.1 q.2| with hE
  have fc : ∀ n i, Continuous (f n i) := by
    intro n i
    by_cases hi : i ≤ M' n
    · simp only [hf, if_pos hi]
      exact FIN.ext_cont S0 (FIN.p_cont (sys' n) hi)
    · simp only [hf, if_neg hi]; exact continuous_const
  have fe : ∀ n i, i ≤ M' n → ∀ t ∈ Icc 0 S, f n i t = FIN.pp (V' n) (W' n) i t := fun n i hi t ht => by
    simp only [hf, if_pos hi]; exact FIN.ext_eq _ ht
  have zm : Measurable fun q : ℝ × ℝ => PLAN.zval g q.1 q.2 := PLAN.zval_meas C
  have Em : ∀ n, Measurable (E n) := by
    intro n
    have h : Measurable (fun p : ℝ × ℕ => f n p.2 p.1) :=
      measurable_from_prod_countable_left fun i => (fc n i).measurable
    have j : Measurable fun q : ℝ × ℝ => min ⌊q.2 * (M' n)⌋₊ (M' n) :=
      (Nat.measurable_floor.comp (measurable_snd.mul_const _)).min measurable_const
    exact ((h.comp (measurable_fst.prodMk j)).sub zm).norm
  have Ei : ∀ n, Integrable (E n) (SHARP.mu t0 t2) := by
    intro n
    refine SHARP.mu_int (C := g 0 + g 0) (Em n) fun q h1 _ => ?_
    have tS : q.1 ∈ Icc 0 S := ⟨by linarith [h1.1], h1.2.trans t2S⟩
    have j : min ⌊q.2 * (M' n)⌋₊ (M' n) ≤ M' n := min_le_right _ _
    simp only [hE, abs_abs]
    have p := pr n _ j q.1 tS
    refine (abs_sub _ _).trans (add_le_add ?_ (PLAN.zval_bd C _ _))
    rw [fe n _ j q.1 tS, abs_of_pos p.1]
    exact p.2
  have ne1 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by rw [ae_iff]; simp
  have floor_lt : ∀ (n : ℕ) (x : ℝ), 0 < x → x < 1 → ⌊x * (M' n)⌋₊ < M' n := by
    intro n x x0' x1
    have Mr : (0:ℝ) < M' n := by exact_mod_cast M0 n
    rw [Nat.floor_lt (mul_nonneg x0'.le Mr.le)]
    have := mul_lt_mul_of_pos_right x1 Mr
    rwa [one_mul] at this
  have iter : ∀ n, ∫ q, E n q ∂(SHARP.mu t0 t2)
      = ∫ t in t0..t2, ∫ x in (0:ℝ)..1, |JOIN.pN (V' n) (W' n) (M' n) t x - PLAN.zval g t x| := by
    intro n
    rw [SHARP.mu_iter tt.le (Ei n)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le tt.le] at ht
    have tS : t ∈ Icc 0 S := ⟨by linarith [ht.1], ht.2.trans t2S⟩
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ne1] with x x1 hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    have lt := floor_lt n x hx.1 (lt_of_le_of_ne hx.2 x1)
    simp only [hE, JOIN.pN]
    rw [min_eq_left lt.le, fe n _ lt.le t tS]
  have Data : SHARP.Data t0 t2' 0 1 K M' r a (PLAN.zval g) := by
    refine ⟨t02, K0, F, M'lim, PLAN.zval_meas C, fun t x => (PLAN.zval_bd C t x).trans (by rw [hK]; linarith), ?_⟩
    have sub : Ioc t0 t2' ×ˢ Ioc (0:ℝ) 1 ⊆ Ioc t0 t2 ×ˢ Ioc (0:ℝ) 1 :=
      Set.prod_mono (Ioc_subset_Ioc le_rfl (by linarith)) Subset.rfl
    have le : SHARP.mu t0 t2' ≤ SHARP.mu t0 t2 := by
      unfold SHARP.mu
      rw [Measure.prod_restrict, Measure.prod_restrict]
      exact Measure.restrict_mono sub le_rfl
    refine squeeze_zero (fun n => integral_nonneg fun q => Set.indicator_nonneg (fun _ _ => abs_nonneg _) q)
      (fun n => ?_) ((conv.comp shift).congr fun n => (iter n).symm)
    have E0 : 0 ≤ᵐ[SHARP.mu t0 t2] E n := Eventually.of_forall fun q => abs_nonneg _
    refine le_trans ?_ (integral_mono_measure le E0 (Ei n))
    refine integral_mono_of_nonneg
      (Eventually.of_forall fun q => Set.indicator_nonneg (fun _ _ => abs_nonneg _) q)
      ((Ei n).mono_measure le) ?_
    have ne2 : ∀ᵐ q ∂(SHARP.mu t0 t2'), q.2 ≠ 1 := by
      unfold SHARP.mu
      exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae ne1)
    filter_upwards [SHARP.mu_ae t0 t2', ne2] with q hq q1
    have tS := inS q.1 hq.1
    have lt := floor_lt n q.2 hq.2.1 (lt_of_le_of_ne hq.2.2 q1)
    have idx : SHARP.idx (M' n) q.2 = ⌊q.2 * (M' n)⌋₊ := min_eq_left (by omega)
    unfold SHARP.on
    rw [Set.indicator_of_mem (show q ∈ {q : ℝ × ℝ | q.2 ∈ Ioc (0:ℝ) 1} from hq.2)]
    simp only [SHARP.hat, hE, idx]
    rw [min_eq_left lt.le, fe n _ lt.le q.1 tS, rv_eq n _ lt q.1 tS, av_eq n _ lt q.1 tS]
    refine le_of_eq (congrArg abs ?_)
    unfold FIN.rv FIN.av FIN.pp; ring
  -- beta = 1/2: a sign from a small positive time s on
  obtain ⟨s, sp, st, R⟩ := small_time d a0
  have g1 : 0 < g 1 := d.pos 1 ⟨zero_le_one, le_rfl⟩
  set θ : ℝ := min 1 ((1 + s * g 1/2)^2/2) with hθ
  have θh : 1/2 < θ := by
    have h : 0 < s * g 1 := mul_pos sp g1
    exact lt_min (by norm_num) (by nlinarith)
  have sS : s ≤ S := by linarith
  have κ : ∀ x ∈ Icc (0:ℝ) 1, θ ≤ β * (1 + s * L12.G g s x/2)^2 := by
    intro x hx
    have y01 := (L12.Y_spec d sp.le hx.1 hx.2).1
    have gg : g 1 ≤ L12.G g s x := d.anti y01 ⟨zero_le_one, le_rfl⟩ y01.2
    have h : (1 + s * g 1/2)^2 ≤ (1 + s * L12.G g s x/2)^2 := by
      have := mul_le_mul_of_nonneg_left gg sp.le
      have q : 0 ≤ 1 + s * g 1/2 := by have := mul_pos sp g1; linarith
      exact pow_le_pow_left₀ q (by linarith) 2
    refine (min_le_right _ _).trans ?_
    rw [hβ]; linarith
  have ts : ∀ t ∈ Icc t0 t2', t ∈ Icc s S := fun t ht => ⟨by linarith [ht.1], (inS t ht).2⟩
  set μ : ℕ → ℕ → ℝ → ℝ := fun n i t => if i ∈ Finset.Ico 1 (M' n) then
    max (-(FIN.av (V' n) i t - θ * FIN.ev (V' n) (W' n) i t)) 0 else 0 with hμ
  have sub : ∀ n, Finset.Ico 1 (M' n) ⊆ Finset.range (M' n) := fun n i hi =>
    Finset.mem_range.2 (Finset.mem_Ico.1 hi).2
  have sumμ : ∀ n t, ∑ i ∈ Finset.range (M' n), μ n i t
      = ∑ i ∈ Finset.Icc 1 (M' n - 1), max (-(FIN.av (V' n) i t - θ * FIN.ev (V' n) (W' n) i t)) 0 := by
    intro n t
    have I : Finset.Ico 1 (M' n) = Finset.Icc 1 (M' n - 1) := by
      have := M0 n
      ext i; rw [Finset.mem_Ico, Finset.mem_Icc]; omega
    simp only [hμ]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (sub n), I]
  set dd : ℕ → ℝ := fun n => ⨆ t : Icc t0 t2', ∑ i ∈ Finset.range (M' n), μ n i t with hdd
  have μ0 : ∀ n i t, 0 ≤ μ n i t := fun n i t => by
    simp only [hμ]; split
    · exact le_max_right _ _
    · exact le_rfl
  have small : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ t ∈ Icc t0 t2', ∑ i ∈ Finset.range (M' n), μ n i t ≤ e := by
    intro e e0
    have h := neg_small (S := S) h12 d β0 sp.le sS zero_le_one le_rfl (R 1) (θ := θ) (by linarith)
      (min_le_left _ _) κ e0
    filter_upwards [M'lim.eventually h] with n hn t ht
    rw [sumμ]
    have := M0 n
    refine hn _ _ (sys' n) t (ts t ht) (M' n - 1) (by omega) ?_
    have Mr : (0:ℝ) < M' n := by exact_mod_cast M0 n
    rw [div_le_one Mr]
    exact_mod_cast Nat.sub_le _ _
  have bdd : ∀ n, BddAbove (Set.range fun t : Icc t0 t2' => ∑ i ∈ Finset.range (M' n), μ n i t) := by
    intro n
    have c : ContinuousOn (fun t => ∑ i ∈ Finset.Icc 1 (M' n - 1),
        max (-(FIN.av (V' n) i t - θ * FIN.ev (V' n) (W' n) i t)) 0) (Icc s S) := by
      refine continuousOn_finsetSum _ fun i hi => ?_
      have h := Finset.mem_Icc.1 hi
      have iM : i < M' n := by have := M0 n; omega
      have cd : ContinuousOn (fun t => FIN.av (V' n) i t - θ * FIN.ev (V' n) (W' n) i t) (Icc s S) := fun t ht =>
        ((FIN.lemma2 (sys' n) θ h.1 iM (Icc_subset_Icc_left sp.le ht)).mono
          (Icc_subset_Icc_left sp.le)).continuousWithinAt
      exact cd.neg.sup continuousOn_const
    obtain ⟨b, hb⟩ := isCompact_Icc.bddAbove_image c
    refine ⟨b, ?_⟩
    rintro _ ⟨t, rfl⟩
    simp only [sumμ]
    exact hb ⟨t, ts t t.2, rfl⟩
  have ddl : Tendsto dd atTop (𝓝 0) := by
    have ne : Nonempty (Icc t0 t2') := ⟨⟨t0, le_rfl, t02.le⟩⟩
    refine Metric.tendsto_nhds.2 fun e e0 => ?_
    filter_upwards [small (e/2) (half_pos e0)] with n hn
    have lo : 0 ≤ dd n := Real.iSup_nonneg fun t => sum_nonneg fun i _ => μ0 n i t
    have hi : dd n ≤ e/2 := ciSup_le fun t => hn t t.2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg lo]
    linarith
  have Sg : SHARP.Sign t0 t2' M' r a := by
    refine SHARP.sign_of_lemma3 K0 F (Or.inl ⟨2*θ - 1, by linarith, μ, fun _ _ _ => 0, dd, ddl,
      fun n i t => ⟨μ0 n i t, le_rfl⟩, fun n t ht => ?_, fun n i i1 iM t ht => ?_⟩)
    · simp only [add_zero]
      exact le_ciSup (bdd n) ⟨t, ht⟩
    · have i1M : i - 1 < M' n := by omega
      have mem : i ∈ Finset.Ico 1 (M' n) := Finset.mem_Ico.2 ⟨i1, iM⟩
      rw [av_eq n i iM t (inS t ht), rv_eq n i iM t (inS t ht), rv_eq n (i-1) i1M t (inS t ht)]
      simp only [hμ, if_pos mem]
      have e : FIN.rv (V' n) (W' n) (i-1) t - FIN.rv (V' n) (W' n) i t = FIN.ev (V' n) (W' n) i t := rfl
      rw [e]
      have p := le_max_left (-(FIN.av (V' n) i t - θ * FIN.ev (V' n) (W' n) i t)) 0
      have q := FIN.lemma4_e_nonneg d β0 (by rw [hβ]; norm_num) (sys' n) i1 iM (inS t ht)
      exact ⟨by linarith, by linarith⟩
  exact SHARP.no_convergence_lip Data Sg c00 lip rg jumps weak

/-! ## the game, and all beta = 0 or beta >= 1/2 -/

/-- **Theorem 1 (b) of MAIN9.md for beta = 0 or beta >= 1/2**, for the finite system -/
theorem no_convergence (h12 : β = 1/2 → Lemma12ii β g g') (d : FIN.Data g g') (hβ : β = 0 ∨ 1/2 ≤ β)
    {t0 t2 x0 y1 y2 : ℝ} (a0 : 0 < t0) (x00 : 0 < x0) (x01 : x0 < 1) (m1 : PLAN.IsMin g t0 x0 y1)
    (m2 : PLAN.IsMin g t0 x0 y2) (ne : y1 ≠ y2) (tt : t0 < t2) (t2S : t2 ≤ S) (M : ℕ → ℕ)
    (Mlim : Tendsto M atTop atTop) (V W : ℕ → ℕ → ℝ → ℝ) (sys : ∀ n, FIN.Sys β S g (M n) (V n) (W n)) :
    ¬ Tendsto (fun n => ∫ t in t0..t2, ∫ x in (0:ℝ)..1, |JOIN.pN (V n) (W n) (M n) t x - PLAN.zval g t x|)
      atTop (𝓝 0) := by
  by_cases h : β = 1/2
  · exact no_convergence_half (h12 h) d h a0 x00 x01 m1 m2 ne tt t2S M Mlim V W sys
  · refine JOIN.no_convergence d ?_ a0 x00 x01 m1 m2 ne tt t2S M Mlim V W sys
    rcases hβ with c | c
    · exact Or.inl c
    · exact Or.inr (lt_of_le_of_ne c (Ne.symm h))

/-- **Theorem 1 (b) of MAIN9.md for beta = 0 or beta >= 1/2, for the game.**  Every game with M_n + 1 players
has a solution of its Nash system on [0,T], and for no choice of solutions do the value differences converge to
the planner's z in L^1((t0,t2) x (0,1)). -/
theorem no_convergence_game (h12 : β = 1/2 → Lemma12ii β g g') (d : FIN.Data g g') (hβ : β = 0 ∨ 1/2 ≤ β) {T t0 t2 x0 y1 y2 : ℝ} (a0 : 0 < t0)
    (x00 : 0 < x0) (x01 : x0 < 1) (m1 : PLAN.IsMin g t0 x0 y1) (m2 : PLAN.IsMin g t0 x0 y2) (ne : y1 ≠ y2)
    (tt : t0 < t2) (t2T : t2 ≤ T) (M : ℕ → ℕ) (Mlim : Tendsto M atTop atTop) :
    (∀ n, ∃ v : Fin (M n + 1) → (Fin (M n + 1) → Fin (1+1)) → ℝ → ℝ, NashSysG (FIN.tsplit β g (M n)) T v) ∧
    ∀ v : (n : ℕ) → Fin (M n + 1) → (Fin (M n + 1) → Fin (1+1)) → ℝ → ℝ,
      (∀ n, NashSysG (FIN.tsplit β g (M n)) T (v n)) →
      ¬ Tendsto (fun n => ∫ t in t0..t2, ∫ x in (0:ℝ)..1,
          |JOIN.gameP (v n) ⌊x * M n⌋₊ t - PLAN.zval g t x|) atTop (𝓝 0) := by
  have β0 : 0 ≤ β := by rcases hβ with h | h <;> linarith
  have T0 : 0 ≤ T := by linarith
  have mT : ((1:ℕ):ℝ) * T = T := by rw [Nat.cast_one, one_mul]
  have ex : ∀ n, ∃ V W, FIN.Sys β (((1:ℕ):ℝ) * T) g (M n) V W := fun n =>
    FIN.exists_sys d β0 (by rw [mT]; exact T0) (M n)
  choose V W sys using ex
  refine ⟨fun n => ⟨_, FIN.red_nash (m := 1) d β0 (sys n)⟩, fun v hv conv => ?_⟩
  refine no_convergence h12 d hβ a0 x00 x01 m1 m2 ne tt (by rw [mT]; exact t2T) M Mlim V W sys ?_
  refine conv.congr fun n => intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le tt.le] at ht
  have tT : t ∈ Icc 0 T := ⟨by linarith [ht.1], ht.2.trans t2T⟩
  refine intervalIntegral.integral_congr_ae ?_
  refine Eventually.of_forall fun x hx => ?_
  rw [Set.uIoc_of_le zero_le_one] at hx
  have le : ⌊x * M n⌋₊ ≤ M n := by
    refine Nat.floor_le_of_le ?_
    have := mul_le_mul_of_nonneg_right hx.2 (Nat.cast_nonneg (α := ℝ) (M n))
    rwa [one_mul] at this
  have val := FIN.nash_reduced (m := 1) d β0 (sys n) (hv n)
  have c0 : JOIN.conf (M n) ⌊x * M n⌋₊ 0 = 0 := by simp [JOIN.conf]
  have one : (1 : Fin (1+1)) ≠ 0 := by decide
  have e : JOIN.gameP (v n) ⌊x * M n⌋₊ t = JOIN.pN (V n) (W n) (M n) t x := by
    unfold JOIN.gameP JOIN.pN FIN.pp
    rw [val 0 _ t tT, val 0 _ t tT, if_pos c0, Function.update_self, if_neg one, JOIN.othD_update, JOIN.othD_conf le,
      Nat.cast_one, one_mul]
  rw [e]

end HALF

#print axioms HALF.transport_pos
#print axioms HALF.neg_small
#print axioms HALF.no_convergence_half
#print axioms HALF.no_convergence
#print axioms HALF.no_convergence_game
