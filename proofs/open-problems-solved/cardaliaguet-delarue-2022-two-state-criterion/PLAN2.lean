/- PLAN2.lean: MAIN5 section 5.4, group 2: the fibre lemma F, Lemmas 9, 10, 11, the size of the jump, and
(in place of Lemma 8's measure) a lower bound for the dissipation integral along any Lipschitz curve. -/
import PLAN

set_option linter.all false
set_option maxHeartbeats 800000

namespace PLAN

open Set Real Filter MeasureTheory
open scoped Topology NNReal

/-- g in C^1 on [0,1] -/
structure C1 (g g1 : ℝ → ℝ) : Prop extends Cost g where
  der : ∀ y ∈ Icc (0:ℝ) 1, HasDerivWithinAt g (g1 y) (Icc 0 1) y
  cont1 : ContinuousOn g1 (Icc 0 1)
/-- g in C^2 -/
structure C2 (g g1 g2 : ℝ → ℝ) : Prop extends C1 g g1 where
  der2 : ∀ y ∈ Icc (0:ℝ) 1, HasDerivWithinAt g1 (g2 y) (Icc 0 1) y
  cont2 : ContinuousOn g2 (Icc 0 1)
/-- g in C^3 -/
structure C3 (g g1 g2 g3 : ℝ → ℝ) : Prop extends C2 g g1 g2 where
  der3 : ∀ y ∈ Icc (0:ℝ) 1, HasDerivWithinAt g2 (g3 y) (Icc 0 1) y
  cont3 : ContinuousOn g3 (Icc 0 1)

/-- lambda(y) = -y g'(y) - g(y)/2 -/
noncomputable def lam (g g1 : ℝ → ℝ) (y : ℝ) : ℝ := -y * g1 y - g y/2
/-- its derivative -/
noncomputable def lam1 (g1 g2 : ℝ → ℝ) (y : ℝ) : ℝ := -(3/2) * g1 y - y * g2 y
/-- the characteristic with label y -/
noncomputable def X (g : ℝ → ℝ) (y t : ℝ) : ℝ := y * (1 + t * g y/2)^2
/-- the share at which the characteristic folds -/
noncomputable def qf (g g1 : ℝ → ℝ) (y : ℝ) : ℝ := X g y (1/lam g g1 y)

variable {g g1 g2 g3 : ℝ → ℝ}

section c1
variable (C : C1 g g1)
include C

lemma g_pos {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : 0 < g y := by
  have := gc_pos C.toCost y
  rwa [gc_eq hy] at this

lemma g_le {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : g y ≤ g 0 := C.anti ⟨le_rfl, zero_le_one⟩ hy hy.1

lemma lam_cont : ContinuousOn (lam g g1) (Icc 0 1) :=
  (continuousOn_id.neg.mul C.cont1).sub (C.cont.div_const _)

omit C in
lemma lam_zero (C : C1 g g1) : lam g g1 0 < 0 := by
  have := g_pos C (y := 0) ⟨le_rfl, zero_le_one⟩
  simp [lam]; linarith

lemma lam_pos_y {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (l : 0 < lam g g1 y) : 0 < y := by
  refine lt_of_le_of_ne hy.1 fun e => ?_
  rw [← e] at l; exact absurd (lam_zero C) (not_lt.2 l.le)

lemma g1_neg {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (l : 0 < lam g g1 y) : g1 y < 0 := by
  have y0 := lam_pos_y C hy l
  have gp := g_pos C hy
  unfold lam at l
  by_contra c
  push Not at c
  nlinarith [mul_nonneg y0.le c]

lemma X_der (t : ℝ) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun y => X g y t) ((1 + t * g y/2) * (1 - t * lam g g1 y)) (Icc 0 1) y := by
  have h := (hasDerivWithinAt_id y (Icc (0:ℝ) 1)).mul ((((C.der y hy).const_mul t).div_const 2).const_add 1 |>.pow 2)
  refine h.congr_deriv ?_
  simp only [id_eq, Pi.pow_apply]; unfold lam; push_cast; ring

lemma X_cont (t : ℝ) : ContinuousOn (fun y => X g y t) (Icc 0 1) :=
  fun y hy => (X_der C t hy).continuousWithinAt

lemma X_mono_t {y s t : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (s0 : 0 ≤ s) (st : s ≤ t) : X g y s ≤ X g y t := by
  have gp := (g_pos C hy).le
  unfold X
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have := mul_nonneg s0 gp; linarith) ?_ 2) hy.1
  have := mul_le_mul_of_nonneg_right st gp; linarith

omit C in
lemma X_cont_t (y : ℝ) : Continuous (fun t => X g y t) := by unfold X; fun_prop

lemma X_one {t : ℝ} (t0 : 0 ≤ t) : 1 ≤ X g 1 t := by
  have gp := (g_pos C (y := 1) ⟨zero_le_one, le_rfl⟩).le
  unfold X; rw [one_mul]
  exact one_le_pow₀ (by have := mul_nonneg t0 gp; linarith)

lemma X_pos {t y : ℝ} (t0 : 0 ≤ t) (y0 : 0 < y) (y1 : y ≤ 1) : 0 < X g y t := by
  have gp := (g_pos C ⟨y0.le, y1⟩).le
  have : 0 ≤ t * g y := mul_nonneg t0 gp
  exact mul_pos y0 (pow_pos (by linarith) 2)

/-- chi in terms of X -/
lemma chi_sqrt {t y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : chi g t (sqrt y) = sqrt y * (1 + t * g y/2) := by
  unfold chi; rw [sq_sqrt hy.1, gc_eq hy]

lemma sqrt_X {t y : ℝ} (t0 : 0 ≤ t) (hy : y ∈ Icc (0:ℝ) 1) : sqrt (X g y t) = chi g t (sqrt y) := by
  have gp := (g_pos C hy).le
  have : 0 ≤ t * g y := mul_nonneg t0 gp
  rw [chi_sqrt C hy, X, sqrt_mul hy.1, sqrt_sq (by linarith)]

/-- **minimisers are not folded**: t lambda(y) <= 1 -/
lemma min_tlam {t x y : ℝ} (t0 : 0 < t) (x0 : 0 < x) (x1 : x ≤ 1) (h : IsMin g t x y) : t * lam g g1 y ≤ 1 := by
  have Cc := C.toCost
  obtain ⟨y0, yx, ex⟩ := isMin_char Cc t0 x0 x1 h
  have yI : y ∈ Icc (0:ℝ) 1 := ⟨y0.le, yx.le.trans x1⟩
  have m := isMin_mn Cc t0 x0.le x1 h
  have s1 : sqrt x ≤ 1 := by
    calc sqrt x ≤ sqrt 1 := sqrt_le_sqrt x1
      _ = 1 := sqrt_one
  obtain ⟨rp, rs, ce⟩ := mn_int Cc t0 (sqrt_pos.2 x0) s1 m
  set r := sqrt y with hr
  have r1 : r < 1 := rs.trans_le s1
  have r2 : r^2 = y := sq_sqrt y0.le
  by_contra c
  push Not at c
  have yl : y < 1 := yx.trans_le x1
  have gd : HasDerivAt g (g1 y) y := (C.der y yI).hasDerivAt (Icc_mem_nhds y0 yl)
  have d : HasDerivAt (fun q => q * (1 + t * g (q^2)/2)) (1 - t * lam g g1 y) r := by
    have gd' : HasDerivAt g (g1 y) (r^2) := by rw [r2]; exact gd
    have h1 := gd'.comp r (hasDerivAt_pow 2 r)
    have h2 := (hasDerivAt_id r).mul (((h1.const_mul t).div_const 2).const_add 1)
    refine h2.congr_deriv ?_
    simp only [id_eq, Function.comp_apply, r2]; unfold lam; push_cast; rw [← r2]; ring
  have neg : 1 - t * lam g g1 y < 0 := by linarith
  have val : r * (1 + t * g (r^2)/2) = sqrt x := by
    have := ce; unfold chi at this
    rwa [gc_eq (show r^2 ∈ Icc (0:ℝ) 1 by rw [r2]; exact yI)] at this
  have ev : ∀ᶠ q in 𝓝[>] r, q * (1 + t * g (q^2)/2) < sqrt x := by
    have sl := (hasDerivAt_iff_tendsto_slope.1 d).mono_left
      (nhdsWithin_mono r (show Ioi r ⊆ {r}ᶜ from fun q hq => ne_of_gt hq))
    filter_upwards [sl.eventually_lt_const neg, self_mem_nhdsWithin] with q hq qr
    rw [slope_def_field, div_neg_iff] at hq
    rcases hq with ⟨_, b⟩ | ⟨a, _⟩
    · exact absurd b (not_lt.2 (sub_nonneg.2 (le_of_lt qr)))
    · rw [val] at a; linarith
  obtain ⟨u, ru, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ev
  set b := min ((r + u)/2) 1 with hb
  have rb : r < b := lt_min (by have := mem_Ioi.1 ru; linarith) r1
  have an := Act_anti Cc (a := r) (b := b) (s := sqrt x) t0 fun q hq => by
    have qu : q < u := by
      have := hq.2.trans_le (min_le_left ((r + u)/2) 1); linarith [mem_Ioi.1 ru]
    have := hu ⟨hq.1, qu⟩
    have q1 : q ≤ 1 := hq.2.le.trans (min_le_right _ _)
    have q0 : 0 ≤ q := rp.le.trans hq.1.le
    have qI : q^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _, pow_le_one₀ q0 q1⟩
    unfold chi
    rw [gc_eq qI]; exact this
  have := an ⟨le_rfl, rb.le⟩ ⟨rb.le, le_rfl⟩ rb
  exact absurd (m.2 b ⟨rp.le.trans rb.le, min_le_right _ _⟩) (not_le.2 this)

/-- where no label with X <= c is folded, the labels with X <= c form an initial interval on which X increases -/
lemma init {t c : ℝ} (t0 : 0 ≤ t) (h : ∀ y ∈ Icc (0:ℝ) 1, X g y t ≤ c → t * lam g g1 y < 1)
    {a b : ℝ} (a0 : 0 ≤ a) (ab : a < b) (b1 : b ≤ 1) (hb : X g b t ≤ c) : X g a t < X g b t := by
  have pos : ∀ y ∈ Icc (0:ℝ) 1, X g y t ≤ c → 0 < (1 + t * g y/2) * (1 - t * lam g g1 y) := fun y hy hx => by
    have : 0 ≤ t * g y := mul_nonneg t0 (g_pos C hy).le
    exact mul_pos (by linarith) (sub_pos.2 (h y hy hx))
  have all : ∀ a, 0 ≤ a → a ≤ b → X g a t ≤ c := by
    intro a a0 ab
    set K := Icc a b ∩ (fun y => X g y t) ⁻¹' Iic c with hK
    have sub : Icc a b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc a0 b1
    have Kc : IsCompact K := by
      have : IsClosed K := ((X_cont C t).mono sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      exact isCompact_Icc.of_isClosed_subset this inter_subset_left
    have Kne : K.Nonempty := ⟨b, ⟨ab, le_rfl⟩, hb⟩
    have m := Kc.sInf_mem Kne
    set μ := sInf K with hμ
    have μI : μ ∈ Icc (0:ℝ) 1 := sub m.1
    rcases eq_or_lt_of_le m.1.1 with e | lt
    · rw [e]; exact m.2
    exfalso
    have d := pos μ μI m.2
    have sl := hasDerivWithinAt_iff_tendsto_slope.1 (X_der C t μI)
    have sub2 : Ioo a μ ⊆ Icc (0:ℝ) 1 \ {μ} := fun y hy =>
      ⟨⟨a0.trans hy.1.le, hy.2.le.trans μI.2⟩, ne_of_lt hy.2⟩
    have ev : ∀ᶠ y in 𝓝[<] μ, 0 < slope (fun y => X g y t) μ y ∧ y ∈ Ioo a μ := by
      refine Filter.Eventually.and ?_ (Ioo_mem_nhdsLT lt)
      have le : 𝓝[<] μ ≤ 𝓝[Icc (0:ℝ) 1 \ {μ}] μ := by
        rw [← nhdsWithin_Ioo_eq_nhdsLT lt]; exact nhdsWithin_mono μ sub2
      exact (sl.mono_left le).eventually_const_lt d
    obtain ⟨y, s, hy⟩ := ev.exists
    rw [slope_def_field, div_pos_iff] at s
    have lt' : X g y t < X g μ t := by
      rcases s with ⟨_, q⟩ | ⟨p, _⟩
      · linarith [hy.2]
      · linarith
    have yK : y ∈ K := ⟨⟨hy.1.le, hy.2.le.trans m.1.2⟩, lt'.le.trans m.2⟩
    exact absurd (csInf_le Kc.bddBelow yK) (not_le.2 hy.2)
  have sub : Icc a b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc a0 b1
  have mono : StrictMonoOn (fun y => X g y t) (Icc a b) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun y => (1 + t * g y/2) * (1 - t * lam g g1 y))
      (convex_Icc a b) ((X_cont C t).mono sub) (fun y hy => ?_) fun y hy => ?_
    · exact (X_der C t (sub (interior_subset hy))).mono (interior_subset.trans sub)
    · rw [interior_Icc] at hy
      exact pos y (sub ⟨hy.1.le, hy.2.le⟩) (all y (a0.trans hy.1.le) hy.2.le)
  exact mono ⟨le_rfl, ab.le⟩ ⟨ab.le, le_rfl⟩ ab

/-- then there is only one label at x <= c -/
lemma label_unique {t c : ℝ} (t0 : 0 ≤ t) (h : ∀ y ∈ Icc (0:ℝ) 1, X g y t ≤ c → t * lam g g1 y < 1)
    {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (e : X g a t = X g b t) (le : X g b t ≤ c) : a = b := by
  rcases lt_trichotomy a b with l | l | l
  · exact absurd (init C t0 h ha.1 l hb.2 le) (by rw [e]; exact lt_irrefl _)
  · exact l
  · exact absurd (init C t0 h hb.1 l ha.2 (e.le.trans le)) (by rw [e]; exact lt_irrefl _)

/-- and it is the minimiser -/
lemma min_of_label {t c y : ℝ} (t0 : 0 < t) (h : ∀ y ∈ Icc (0:ℝ) 1, X g y t ≤ c → t * lam g g1 y < 1)
    (y0 : 0 < y) (y1 : y ≤ 1) (le : X g y t ≤ c) (l1 : X g y t ≤ 1) : IsMin g t (X g y t) y := by
  have Cc := C.toCost
  have xp := X_pos C t0.le y0 y1
  have m := isMin_ymin Cc t0 xp.le l1
  obtain ⟨p, q, e⟩ := isMin_char Cc t0 xp l1 m
  have mI : ymin g t (X g y t) ∈ Icc (0:ℝ) 1 := ⟨p.le, q.le.trans l1⟩
  have eq : ymin g t (X g y t) = y := label_unique C t0.le h mI ⟨y0.le, y1⟩ e.symm le
  rwa [eq] at m

/-- the labels that stay minimisers: closedness in t -/
lemma min_closed {l : Filter ℝ} [l.NeBot] {τ y : ℝ} (τ0 : 0 < τ) (y0 : 0 < y) (y1 : y ≤ 1) (le : l ≤ 𝓝 τ)
    (ev : ∀ᶠ t in l, 0 < t ∧ X g y t ≤ 1 ∧ IsMin g t (X g y t) y) : Mn g τ (chi g τ (sqrt y)) (sqrt y) := by
  have Cc := C.toCost
  have yI : y ∈ Icc (0:ℝ) 1 := ⟨y0.le, y1⟩
  have cc : Continuous (fun t => chi g t (sqrt y)) := by unfold chi; fun_prop
  refine mn_closed Cc (l := l) τ0 (tendsto_id'.2 le) ((cc.tendsto τ).mono_left le) tendsto_const_nhds ?_
  filter_upwards [ev] with t ht
  have := isMin_mn Cc ht.1 (X_pos C ht.1.le y0 y1).le ht.2.1 ht.2.2
  rwa [sqrt_X C ht.1.le yI] at this

/-- **Lemma 9 (the test), if**: a label which folds before T below share 1 gives two minimisers -/
theorem test_if {T y0 : ℝ} (hy : y0 ∈ Ioo (0:ℝ) 1) (l : 0 < lam g g1 y0) (q : qf g g1 y0 < 1)
    (lt : 1/lam g g1 y0 < T) :
    ∃ t x ya yb, 0 < t ∧ t < T ∧ 0 < x ∧ x < 1 ∧ IsMin g t x ya ∧ IsMin g t x yb ∧ ya < yb := by
  have Cc := C.toCost
  have yI : y0 ∈ Icc (0:ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  set tf := 1/lam g g1 y0 with htf
  have tf0 : 0 < tf := one_div_pos.2 l
  obtain ⟨t1, ⟨t11, t1T⟩, t1x⟩ : ∃ t1, (tf < t1 ∧ t1 < T) ∧ X g y0 t1 < 1 := by
    have ev : ∀ᶠ t in 𝓝[>] tf, X g y0 t < 1 :=
      nhdsWithin_le_nhds ((X_cont_t y0).continuousAt.eventually_lt_const q)
    obtain ⟨t, a, b⟩ := (ev.and (Ioo_mem_nhdsGT lt)).exists
    exact ⟨t, ⟨b.1, b.2⟩, a⟩
  have t10 : 0 < t1 := tf0.trans t11
  have Xle : ∀ t, 0 ≤ t → t ≤ t1 → X g y0 t < 1 := fun t t0 le => (X_mono_t C yI t0 le).trans_lt t1x
  set A := {t | 0 < t ∧ t ≤ t1 ∧ IsMin g t (X g y0 t) y0} with hA
  have Ane : A.Nonempty := by
    obtain ⟨Λ, hΛ⟩ := isCompact_Icc.exists_bound_of_continuousOn (lam_cont C)
    have Λ0 : 0 ≤ Λ := (norm_nonneg _).trans (hΛ 0 ⟨le_rfl, zero_le_one⟩)
    set t := min t1 (1/(Λ+1)) with ht
    have t0 : 0 < t := lt_min t10 (by positivity)
    have h : ∀ y ∈ Icc (0:ℝ) 1, X g y t ≤ X g y0 t → t * lam g g1 y < 1 := fun y hy _ => by
      have le : lam g g1 y ≤ Λ := (le_abs_self _).trans (hΛ y hy)
      have : t * (Λ+1) ≤ 1 := by
        have := min_le_right t1 (1/(Λ+1))
        rw [← ht, le_div_iff₀ (by positivity)] at this; exact this
      nlinarith [mul_le_mul_of_nonneg_left le t0.le]
    exact ⟨t, t0, min_le_left _ _, min_of_label C t0 h hy.1 hy.2.le le_rfl (Xle t t0.le (min_le_left _ _)).le⟩
  have bdd : BddAbove A := ⟨t1, fun t h => h.2.1⟩
  set τ := sSup A with hτ
  have τ0 : 0 < τ := by
    obtain ⟨a, ha⟩ := Ane
    exact ha.1.trans_le (le_csSup bdd ha)
  have τ1 : τ ≤ t1 := csSup_le Ane fun t h => h.2.1
  have τf : τ ≤ tf := csSup_le Ane fun t h => by
    have := min_tlam C h.1 (X_pos C h.1.le hy.1 hy.2.le) (Xle t h.1.le h.2.1).le h.2.2
    rw [htf, le_div_iff₀ l]; exact this
  set r0 := sqrt y0 with hr0
  have r00 : 0 < r0 := sqrt_pos.2 hy.1
  have mτ : Mn g τ (chi g τ r0) r0 := by
    haveI : (𝓝[A] τ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (csSup_mem_closure Ane bdd)
    refine min_closed C (l := 𝓝[A] τ) τ0 hy.1 hy.2.le nhdsWithin_le_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ⟨ht.1, (Xle t ht.1.le ht.2.1).le, ht.2.2⟩
  set S0 := chi g τ r0 with hS0
  have S0e : S0 = sqrt (X g y0 τ) := (sqrt_X C τ0.le yI).symm
  have S00 : 0 < S0 := by rw [S0e]; exact sqrt_pos.2 (X_pos C τ0.le hy.1 hy.2.le)
  have S01 : S0 < 1 := by
    rw [S0e]
    calc sqrt (X g y0 τ) < sqrt 1 := sqrt_lt_sqrt (X_pos C τ0.le hy.1 hy.2.le).le (Xle τ τ0.le τ1)
      _ = 1 := sqrt_one
  have mid : Mid g τ r0 S0 := ⟨⟨S00.le, S01.le⟩, rmin_le Cc τ0 mτ, le_rmax Cc τ0 mτ⟩
  obtain ⟨S, Se, Sm, _⟩ := lemma7 Cc τ0 r00 S00 S01 mid
  have v0 := v_pos Cc
  have τt : τ < t1 := τf.trans_lt t11
  set t := min t1 (τ + (1 - S0)/g 0) with ht
  have τlt : τ < t := lt_min τt (lt_add_of_pos_right _ (div_pos (by linarith) v0))
  have t0 : 0 < t := τ0.trans τlt
  have tm : t ∈ Icc τ (τ + (1 - S0)/g 0) := ⟨τlt.le, min_le_right _ _⟩
  obtain ⟨M, Sb⟩ := Sm t tm
  set s := S t with hs
  have s1 : s < 1 := by linarith
  have s0 : 0 < s := by
    refine lt_of_le_of_ne M.1.1 fun e => ?_
    have h := M.2.2
    rw [← e, mn_zero Cc t0 (rmax_mn Cc t0 0)] at h
    linarith
  have two : rmin g t s < rmax g t s := by
    refine lt_of_le_of_ne (rmin_le_rmax Cc t0 s) fun e => ?_
    have e1 : rmin g t s = r0 := le_antisymm M.2.1 (e ▸ M.2.2)
    have m : Mn g t s r0 := e1 ▸ rmin_mn Cc t0 s
    have ce := (mn_int Cc t0 s0 s1.le m).2.2
    have Xe : X g y0 t = s^2 := by
      have h : sqrt (X g y0 t) = s := by rw [sqrt_X C t0.le yI]; exact ce
      rw [← h, sq_sqrt (X_pos C t0.le hy.1 hy.2.le).le]
    have tA : t ∈ A := by
      refine ⟨t0, min_le_left _ _, ?_⟩
      have m' : Mn g t (sqrt (s^2)) r0 := by rwa [sqrt_sq s0.le]
      have := mn_isMin Cc t0 (sq_nonneg s) (pow_le_one₀ s0.le s1.le) m'
      rwa [hr0, sq_sqrt hy.1.le, ← Xe] at this
    exact absurd (le_csSup bdd tA) (not_le.2 τlt)
  have s21 : s^2 ≤ 1 := pow_le_one₀ s0.le s1.le
  have s2l : s^2 < 1 := pow_lt_one₀ s0.le s1 two_ne_zero
  have ss : sqrt (s^2) = s := sqrt_sq s0.le
  have ma : Mn g t (sqrt (s^2)) (rmin g t s) := by rw [ss]; exact rmin_mn Cc t0 s
  have mb : Mn g t (sqrt (s^2)) (rmax g t s) := by rw [ss]; exact rmax_mn Cc t0 s
  refine ⟨t, s^2, (rmin g t s)^2, (rmax g t s)^2, t0, (min_le_left _ _).trans_lt t1T, pow_pos s0 2, s2l,
    mn_isMin Cc t0 (sq_nonneg s) s21 ma, mn_isMin Cc t0 (sq_nonneg s) s21 mb,
    pow_lt_pow_left₀ two (rmin_mn Cc t0 s).1.1 two_ne_zero⟩

/-- **Lemma 9, only if** -/
theorem test_only_if {T t x ya yb : ℝ} (t0 : 0 < t) (tT : t < T) (x0 : 0 < x) (x1 : x < 1)
    (ha : IsMin g t x ya) (hb : IsMin g t x yb) (ne : ya ≠ yb) :
    ∃ y ∈ Ioo (0:ℝ) 1, 0 < lam g g1 y ∧ qf g g1 y < 1 ∧ 1/lam g g1 y < T := by
  by_contra none
  push Not at none
  have Cc := C.toCost
  have h : ∀ y ∈ Icc (0:ℝ) 1, X g y t ≤ x → t * lam g g1 y < 1 := by
    intro y hy le
    by_contra c
    push Not at c
    have l : 0 < lam g g1 y := by
      by_contra d
      push Not at d
      nlinarith [mul_nonpos_of_nonneg_of_nonpos t0.le d]
    have y0 := lam_pos_y C hy l
    have y1 : y < 1 := by
      refine lt_of_le_of_ne hy.2 fun e => ?_
      rw [e] at le
      linarith [X_one C t0.le]
    have ft : 1/lam g g1 y ≤ t := by rw [div_le_iff₀ l]; exact c
    have q : qf g g1 y < 1 := ((X_mono_t C hy (one_div_pos.2 l).le ft).trans le).trans_lt x1
    have := none y ⟨y0, y1⟩ l q
    linarith
  obtain ⟨a0, ax, ea⟩ := isMin_char Cc t0 x0 x1.le ha
  obtain ⟨b0, bx, eb⟩ := isMin_char Cc t0 x0 x1.le hb
  exact ne (label_unique C t0.le h ⟨a0.le, ax.le.trans x1.le⟩ ⟨b0.le, bx.le.trans x1.le⟩
    (show X g ya t = X g yb t from ea.symm.trans eb) (le_of_eq eb.symm))

end c1

/-! ## Births -/

/-- a birth at the label y0: it folds at time t0 at the share x0 < 1, and nothing below x0 + d folds earlier -/
structure Birth (g g1 : ℝ → ℝ) (y0 t0 x0 d : ℝ) : Prop where
  y : y0 ∈ Ioo (0:ℝ) 1
  l : 0 < lam g g1 y0
  t : t0 = 1/lam g g1 y0
  x : x0 = X g y0 t0
  d0 : 0 < d
  d1 : x0 + d < 1
  before : ∀ y ∈ Icc (0:ℝ) 1, ∀ s ∈ Ico 0 t0, X g y s ≤ x0 + d → s * lam g g1 y < 1

/-- the fibre of the birth -/
def Fib (g : ℝ → ℝ) (t0 x0 : ℝ) : Set ℝ := {y | y ∈ Icc (0:ℝ) 1 ∧ X g y t0 = x0}

section births
variable {y0 t0 x0 d : ℝ}

lemma Birth.t_pos (B : Birth g g1 y0 t0 x0 d) : 0 < t0 := by rw [B.t]; exact one_div_pos.2 B.l
lemma Birth.tl (B : Birth g g1 y0 t0 x0 d) : t0 * lam g g1 y0 = 1 := by rw [B.t, one_div_mul_cancel B.l.ne']
lemma Birth.mem (B : Birth g g1 y0 t0 x0 d) : y0 ∈ Fib g t0 x0 := ⟨⟨B.y.1.le, B.y.2.le⟩, B.x.symm⟩

variable (C : C2 g g1 g2) (B : Birth g g1 y0 t0 x0 d)
include C B

lemma Birth.x_pos : 0 < x0 := by rw [B.x]; exact X_pos C.toC1 B.t_pos.le B.y.1 B.y.2.le
lemma Birth.x_lt : x0 < 1 := by linarith [B.d0, B.d1]

/-- **Lemma F (ii)**: between two labels of the fibre there are only labels of the fibre -/
lemma fib_between {a b y : ℝ} (ha : a ∈ Fib g t0 x0) (hb : b ∈ Fib g t0 x0) (ay : a ≤ y) (yb : y ≤ b) :
    y ∈ Fib g t0 x0 := by
  have C1' := C.toC1
  have yI : y ∈ Icc (0:ℝ) 1 := ⟨ha.1.1.trans ay, yb.trans hb.1.2⟩
  refine ⟨yI, ?_⟩
  have tp := B.t_pos
  have ev : ∀ s ∈ Ioo 0 t0, X g a s ≤ X g y s ∧ X g y s ≤ X g b s := by
    intro s hs
    have h : ∀ y ∈ Icc (0:ℝ) 1, X g y s ≤ x0 + d → s * lam g g1 y < 1 :=
      fun y hy le => B.before y hy s ⟨hs.1.le, hs.2⟩ le
    have lb : X g b s ≤ x0 + d := by
      have h1 := X_mono_t C1' hb.1 hs.1.le hs.2.le
      rw [hb.2] at h1; linarith [B.d0]
    have le : ∀ a c : ℝ, 0 ≤ a → a ≤ c → c ≤ 1 → X g c s ≤ x0 + d → X g a s ≤ X g c s := by
      intro a c a0 ac c1 hc
      rcases eq_or_lt_of_le ac with e | lt
      · rw [e]
      exact (init C1' hs.1.le h a0 lt c1 hc).le
    have ly : X g y s ≤ x0 + d := (le y b yI.1 yb hb.1.2 lb).trans lb
    exact ⟨le a y ha.1.1 ay yI.2 ly, le y b yI.1 yb hb.1.2 lb⟩
  have m : Ioo 0 t0 ∈ 𝓝[<] t0 := Ioo_mem_nhdsLT tp
  have lim : ∀ w, Tendsto (fun s => X g w s) (𝓝[<] t0) (𝓝 (X g w t0)) := fun w =>
    ((X_cont_t w).tendsto t0).mono_left nhdsWithin_le_nhds
  have l1 := le_of_tendsto_of_tendsto (lim a) (lim y) (by filter_upwards [m] with s hs using (ev s hs).1)
  have l2 := le_of_tendsto_of_tendsto (lim y) (lim b) (by filter_upwards [m] with s hs using (ev s hs).2)
  rw [ha.2] at l1
  rw [hb.2] at l2
  linarith

omit B in
lemma lam_der {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) : HasDerivAt (lam g g1) (lam1 g1 g2 y) y := by
  have yI : y ∈ Icc (0:ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  have n := Icc_mem_nhds hy.1 hy.2
  have d0 := (C.der y yI).hasDerivAt n
  have d1 := (C.der2 y yI).hasDerivAt n
  have h := ((hasDerivAt_id y).neg.mul d1).sub (d0.div_const 2)
  refine h.congr_deriv ?_
  simp only [id_eq, Pi.neg_apply]; unfold lam1; ring

omit B in
lemma lam1_cont : ContinuousOn (lam1 g1 g2) (Icc 0 1) :=
  (continuousOn_const.mul C.cont1).sub (continuousOn_id.mul C.cont2)

/-- **Lemma F (iii)**: the fibre is a compact subset of (0,1) on which lambda = 1/t0, lambda' = 0, qf = x0 -/
theorem lemmaF : IsCompact (Fib g t0 x0) ∧ ∀ y ∈ Fib g t0 x0,
    y ∈ Ioo (0:ℝ) 1 ∧ lam g g1 y = 1/t0 ∧ lam1 g1 g2 y = 0 ∧ qf g g1 y = x0 := by
  have C1' := C.toC1
  have tp := B.t_pos
  have x0p := B.x_pos C
  have x01 := B.x_lt C
  have inI : ∀ y ∈ Fib g t0 x0, y ∈ Ioo (0:ℝ) 1 := fun y hy => by
    refine ⟨lt_of_le_of_ne hy.1.1 fun e => ?_, lt_of_le_of_ne hy.1.2 fun e => ?_⟩
    · have h := hy.2; rw [← e] at h; simp [X] at h; linarith
    · have h := hy.2; rw [e] at h; linarith [X_one C1' tp.le]
  have comp : IsCompact (Fib g t0 x0) := by
    have e : Fib g t0 x0 = Icc (0:ℝ) 1 ∩ (fun y => X g y t0) ⁻¹' {x0} := rfl
    rw [e]
    exact isCompact_Icc.of_isClosed_subset
      ((X_cont C1' t0).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have val : (∀ y ∈ Fib g t0 x0, lam g g1 y = 1/t0 ∧ lam1 g1 g2 y = 0) := by
    by_cases two : ∃ a ∈ Fib g t0 x0, ∃ b ∈ Fib g t0 x0, a < b
    · obtain ⟨a, ha, b, hb, ab⟩ := two
      set m1 := sInf (Fib g t0 x0) with hm1
      set m2 := sSup (Fib g t0 x0) with hm2
      have ne : (Fib g t0 x0).Nonempty := ⟨a, ha⟩
      have f1 : m1 ∈ Fib g t0 x0 := comp.sInf_mem ne
      have f2 : m2 ∈ Fib g t0 x0 := comp.sSup_mem ne
      have m12 : m1 < m2 := lt_of_le_of_lt (csInf_le comp.bddBelow ha)
        (ab.trans_le (le_csSup comp.bddAbove hb))
      have sub : Icc m1 m2 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc f1.1.1 f2.1.2
      have inner : ∀ y ∈ Ioo m1 m2, lam g g1 y = 1/t0 := by
        intro y hy
        have yF := fib_between C B f1 f2 hy.1.le hy.2.le
        have yI := inI y yF
        have d := (X_der C1' t0 yF.1).hasDerivAt (Icc_mem_nhds yI.1 yI.2)
        have c : (fun w => X g w t0) =ᶠ[𝓝 y] fun _ => x0 := by
          filter_upwards [Ioo_mem_nhds hy.1 hy.2] with w hw
          exact (fib_between C B f1 f2 hw.1.le hw.2.le).2
        have z := d.unique ((hasDerivAt_const y x0).congr_of_eventuallyEq c)
        have gp : 0 < 1 + t0 * g y/2 := by
          have := mul_pos tp (g_pos C1' yF.1); linarith
        have := (mul_eq_zero.1 z).resolve_left gp.ne'
        rw [eq_div_iff tp.ne', mul_comm]; linarith
      have lamI : ∀ y ∈ Icc m1 m2, lam g g1 y = 1/t0 := by
        have cl : closure (Ioo m1 m2) = Icc m1 m2 := closure_Ioo m12.ne
        have := Set.EqOn.of_subset_closure (s := Ioo m1 m2) (t := Icc m1 m2) (f := lam g g1)
          (g := fun _ => 1/t0) inner ((lam_cont C1').mono sub) continuousOn_const
          Ioo_subset_Icc_self (cl ▸ Subset.rfl)
        exact this
      have d0 : ∀ y ∈ Ioo m1 m2, lam1 g1 g2 y = 0 := by
        intro y hy
        have yF := fib_between C B f1 f2 hy.1.le hy.2.le
        have d := lam_der C (inI y yF)
        have c : lam g g1 =ᶠ[𝓝 y] fun _ => 1/t0 := by
          filter_upwards [Ioo_mem_nhds hy.1 hy.2] with w hw using inner w hw
        exact d.unique ((hasDerivAt_const y (1/t0)).congr_of_eventuallyEq c)
      have d0I : ∀ y ∈ Icc m1 m2, lam1 g1 g2 y = 0 := by
        have cl : closure (Ioo m1 m2) = Icc m1 m2 := closure_Ioo m12.ne
        exact Set.EqOn.of_subset_closure (s := Ioo m1 m2) (t := Icc m1 m2) (f := lam1 g1 g2)
          (g := fun _ => (0:ℝ)) d0 ((lam1_cont C).mono sub) continuousOn_const
          Ioo_subset_Icc_self (cl ▸ Subset.rfl)
      intro y hy
      have yI : y ∈ Icc m1 m2 := ⟨csInf_le comp.bddBelow hy, le_csSup comp.bddAbove hy⟩
      exact ⟨lamI y yI, d0I y yI⟩
    · push Not at two
      intro y hy
      have e : y = y0 := le_antisymm (two y0 B.mem y hy) (two y hy y0 B.mem)
      rw [e]
      have l0 : lam g g1 y0 = 1/t0 := by rw [B.t, one_div_one_div]
      refine ⟨l0, ?_⟩
      have mx : IsLocalMax (lam g g1) y0 := by
        have c : ∀ᶠ w in 𝓝 y0, ∀ᶠ w' in 𝓝 w, True := by simp
        have near : ∀ᶠ w in 𝓝 y0, w ∈ Ioo (0:ℝ) 1 ∧ X g w t0 < x0 + d := by
          refine Filter.Eventually.and (Ioo_mem_nhds B.y.1 B.y.2) ?_
          have ct : ContinuousAt (fun w => X g w t0) y0 :=
            (X_cont C1' t0).continuousAt (Icc_mem_nhds B.y.1 B.y.2)
          refine ct.eventually_lt_const ?_
          show X g y0 t0 < x0 + d
          rw [← B.x]; linarith [B.d0]
        filter_upwards [near] with w hw
        have wI : w ∈ Icc (0:ℝ) 1 := ⟨hw.1.1.le, hw.1.2.le⟩
        have lt : ∀ s ∈ Ioo 0 t0, s * lam g g1 w < 1 := fun s hs =>
          B.before w wI s ⟨hs.1.le, hs.2⟩ ((X_mono_t C1' wI hs.1.le hs.2.le).trans hw.2.le)
        have lim : Tendsto (fun s => s * lam g g1 w) (𝓝[<] t0) (𝓝 (t0 * lam g g1 w)) :=
          ((continuous_id.mul continuous_const).tendsto t0).mono_left nhdsWithin_le_nhds
        have le : t0 * lam g g1 w ≤ 1 := le_of_tendsto lim (by
          filter_upwards [Ioo_mem_nhdsLT tp] with s hs using (lt s hs).le)
        rw [l0, le_div_iff₀ tp, mul_comm]; exact le
      exact mx.hasDerivAt_eq_zero (lam_der C B.y)
  refine ⟨comp, fun y hy => ⟨inI y hy, (val y hy).1, (val y hy).2, ?_⟩⟩
  unfold qf
  rw [(val y hy).1, one_div_one_div]; exact hy.2

/-- **Lemma 11**: at a birth there is a curve from (t0,x0), and after t0 the minimisers on it are on both sides of
y0. S = sqrt sigma. -/
theorem lemma11 : ∃ S : ℝ → ℝ, S t0 = sqrt x0 ∧
    (∀ t ∈ Ioc t0 (t0 + (1 - sqrt x0)/g 0), Mid g t (sqrt y0) (S t) ∧ S t ≤ (1 + sqrt x0)/2 ∧
      ymin g t ((S t)^2) < y0 ∧ y0 < ymax g t ((S t)^2)) ∧
    ∀ t ∈ Icc t0 (t0 + (1 - sqrt x0)/g 0), ∀ t' ∈ Icc t0 (t0 + (1 - sqrt x0)/g 0), t ≤ t' →
      0 ≤ S t' - S t ∧ S t' - S t ≤ (t' - t) * g 0/2 := by
  have C1' := C.toC1
  have Cc := C.toCost
  have tp := B.t_pos
  have yI : y0 ∈ Icc (0:ℝ) 1 := ⟨B.y.1.le, B.y.2.le⟩
  set r0 := sqrt y0 with hr0
  have r00 : 0 < r0 := sqrt_pos.2 B.y.1
  have S0e : chi g t0 r0 = sqrt x0 := by rw [B.x, sqrt_X C1' tp.le yI]
  have m0 : Mn g t0 (sqrt x0) r0 := by
    rw [← S0e]
    refine min_closed C1' (l := 𝓝[<] t0) tp B.y.1 B.y.2.le nhdsWithin_le_nhds ?_
    filter_upwards [Ioo_mem_nhdsLT tp] with s hs
    have h : ∀ y ∈ Icc (0:ℝ) 1, X g y s ≤ x0 + d → s * lam g g1 y < 1 :=
      fun y hy le => B.before y hy s ⟨hs.1.le, hs.2⟩ le
    have le : X g y0 s ≤ x0 := by rw [B.x]; exact X_mono_t C1' yI hs.1.le hs.2.le
    have le1 : X g y0 s ≤ 1 := le.trans (B.x_lt C).le
    exact ⟨hs.1, le1, min_of_label C1' hs.1 h B.y.1 B.y.2.le (le.trans (by linarith [B.d0])) le1⟩
  have S00 : 0 < sqrt x0 := sqrt_pos.2 (B.x_pos C)
  have S01 : sqrt x0 < 1 := by
    calc sqrt x0 < sqrt 1 := sqrt_lt_sqrt (B.x_pos C).le (B.x_lt C)
      _ = 1 := sqrt_one
  have mid : Mid g t0 r0 (sqrt x0) := ⟨⟨S00.le, S01.le⟩, rmin_le Cc tp m0, le_rmax Cc tp m0⟩
  obtain ⟨S, Se, Sm, Sd⟩ := lemma7 Cc tp r00 S00 S01 mid
  refine ⟨S, Se, fun t ht => ?_, Sd⟩
  have t0' : 0 < t := tp.trans ht.1
  obtain ⟨M, Sb⟩ := Sm t ⟨ht.1.le, ht.2⟩
  set s := S t with hs
  have s1 : s < 1 := by linarith
  have s0 : 0 < s := by
    refine lt_of_le_of_ne M.1.1 fun e => ?_
    have h := M.2.2
    rw [← e, mn_zero Cc t0' (rmax_mn Cc t0' 0)] at h
    linarith
  have ss : sqrt (s^2) = s := sqrt_sq s0.le
  have s21 : s^2 ≤ 1 := pow_le_one₀ s0.le s1.le
  have not : ¬ Mn g t s r0 := fun m => by
    have m' : Mn g t (sqrt (s^2)) r0 := by rwa [ss]
    have im := mn_isMin Cc t0' (sq_nonneg s) s21 m'
    rw [hr0, sq_sqrt B.y.1.le] at im
    have := min_tlam C1' t0' (pow_pos s0 2) s21 im
    have h1 := mul_lt_mul_of_pos_right ht.1 B.l
    rw [B.tl] at h1
    linarith
  have a : rmin g t s < r0 := lt_of_le_of_ne M.2.1 fun e => not (e ▸ rmin_mn Cc t0' s)
  have b : r0 < rmax g t s := lt_of_le_of_ne M.2.2 fun e => not (e ▸ rmax_mn Cc t0' s)
  refine ⟨M, Sb, ?_, ?_⟩
  · unfold ymin; rw [ss]
    have := pow_lt_pow_left₀ a (rmin_mn Cc t0' s).1.1 two_ne_zero
    rwa [hr0, sq_sqrt B.y.1.le] at this
  · unfold ymax; rw [ss]
    have := pow_lt_pow_left₀ b r00.le two_ne_zero
    rwa [hr0, sq_sqrt B.y.1.le] at this

end births

/-! ## Lemma 10: a jump gives a birth -/

/-- **Lemma 10** (g in C^2 suffices) -/
theorem lemma10 (C : C2 g g1 g2) {T t x ya yb : ℝ} (t0 : 0 < t) (tT : t < T) (x0 : 0 < x) (x1 : x < 1)
    (ha : IsMin g t x ya) (hb : IsMin g t x yb) (ne : ya ≠ yb) :
    ∃ y0 s0 z0 d, Birth g g1 y0 s0 z0 d ∧ s0 < T := by
  have C1' := C.toC1
  obtain ⟨y1, y1I, l1, q1, f1⟩ := test_only_if C1' t0 tT x0 x1 ha hb ne
  -- critical values of qf
  set Z := {y | y ∈ Ioo (0:ℝ) 1 ∧ 0 < lam g g1 y ∧ lam1 g1 g2 y = 0} with hZ
  have qd : ∀ y ∈ Ioo (0:ℝ) 1, 0 < lam g g1 y →
      HasDerivAt (qf g g1) (y^2 * g1 y * g y * lam1 g1 g2 y/(lam g g1 y)^3) y := by
    intro y hy l
    have yI : y ∈ Icc (0:ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    have n := Icc_mem_nhds hy.1 hy.2
    have dg1 := (C.der2 y yI).hasDerivAt n
    have dl := lam_der C hy
    have h := ((hasDerivAt_pow 3 y).mul (dg1.pow 2)).div (dl.pow 2) (pow_ne_zero 2 l.ne')
    have e : qf g g1 =ᶠ[𝓝 y] fun w => w^3 * (g1 w)^2 / (lam g g1 w)^2 := by
      have cl : ∀ᶠ w in 𝓝 y, 0 < lam g g1 w := dl.continuousAt.eventually_const_lt l
      filter_upwards [cl] with w lw
      have key : g w = -2 * (w * g1 w) - 2 * lam g g1 w := by unfold lam; ring
      unfold qf X
      have e1 : 1 + 1/lam g g1 w * g w/2 = -(w * g1 w)/lam g g1 w := by
        rw [key]; field_simp; ring
      rw [e1]; ring
    refine (h.congr_of_eventuallyEq e).congr_deriv ?_
    have l0 := l.ne'
    have g2e : y * g2 y = -(3/2) * g1 y - lam1 g1 g2 y := by unfold lam1; ring
    have ge : g y = -2 * (y * g1 y) - 2 * lam g g1 y := by unfold lam; ring
    simp only [Pi.pow_apply, Pi.mul_apply]
    field_simp
    rw [ge]
    push_cast
    linear_combination (2 * g1 y * y^2 * (lam g g1 y)^2) * g2e
  have null : volume (qf g g1 '' Z) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => (0 : ℝ →L[ℝ] ℝ))
      (fun y hy => ?_) fun y hy => ?_
    · have h := (qd y hy.1 hy.2.1).hasDerivWithinAt (s := Z)
      rw [hy.2.2, mul_zero, zero_div] at h
      have h' := h.hasFDerivWithinAt
      simpa using h'
    · simp [ContinuousLinearMap.det]
  obtain ⟨xb, ⟨xb1, xb2⟩, xbn⟩ : ∃ xb, (qf g g1 y1 < xb ∧ xb < 1) ∧ xb ∉ qf g g1 '' Z := by
    by_contra c
    push Not at c
    have sub : Ioo (qf g g1 y1) 1 ⊆ qf g g1 '' Z := fun w hw => c w ⟨hw.1, hw.2⟩
    have := measure_mono_null sub null
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
    linarith
  have y1I' : y1 ∈ Icc (0:ℝ) 1 := ⟨y1I.1.le, y1I.2.le⟩
  have xbp : 0 < xb := by
    have : 0 < qf g g1 y1 := X_pos C1' (one_div_pos.2 l1).le y1I.1 y1I.2.le
    linarith
  -- the compact set of labels folding below xb
  set A := {y | y ∈ Icc (0:ℝ) 1 ∧ 0 ≤ lam g g1 y ∧ y * (2 * lam g g1 y + g y)^2 ≤ 4 * xb * (lam g g1 y)^2} with hA
  have Ac : IsCompact A := by
    have c1 := lam_cont C1'
    have h1 : IsClosed (Icc (0:ℝ) 1 ∩ lam g g1 ⁻¹' Ici 0) :=
      c1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have c2 : ContinuousOn (fun y => y * (2 * lam g g1 y + g y)^2 - 4 * xb * (lam g g1 y)^2)
        (Icc (0:ℝ) 1 ∩ lam g g1 ⁻¹' Ici 0) :=
      ((continuousOn_id.mul (((continuousOn_const.mul c1).add C.cont).pow 2)).sub
        (continuousOn_const.mul (c1.pow 2))).mono inter_subset_left
    have h2 := c2.preimage_isClosed_of_isClosed h1 isClosed_Iic (t := Iic 0)
    have e : A = (Icc (0:ℝ) 1 ∩ lam g g1 ⁻¹' Ici 0) ∩
        (fun y => y * (2 * lam g g1 y + g y)^2 - 4 * xb * (lam g g1 y)^2) ⁻¹' Iic 0 := by
      ext y; simp only [hA, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Ici, mem_Iic, sub_nonpos, and_assoc]
    rw [e]
    exact isCompact_Icc.of_isClosed_subset h2 (inter_subset_left.trans inter_subset_left)
  have lpos : ∀ y ∈ A, 0 < lam g g1 y := by
    intro y hy
    refine lt_of_le_of_ne hy.2.1 fun e => ?_
    have h := hy.2.2
    rw [← e] at h
    have gp := g_pos C1' hy.1
    have y0 : y = 0 := by
      have h' : y * (g y)^2 ≤ 0 := by simpa using h
      have := pow_pos gp 2
      have := hy.1.1
      nlinarith
    rw [y0] at e
    exact absurd (lam_zero C1') (by rw [← e]; exact lt_irrefl _)
  have inA : ∀ y ∈ Icc (0:ℝ) 1, 0 < lam g g1 y → (y ∈ A ↔ qf g g1 y ≤ xb) := by
    intro y hy l
    have e : qf g g1 y = y * (2 * lam g g1 y + g y)^2 / (4 * (lam g g1 y)^2) := by
      unfold qf X; field_simp; ring
    have d : 0 < 4 * (lam g g1 y)^2 := by positivity
    rw [e, div_le_iff₀ d]
    constructor
    · intro h; have := h.2.2; linarith
    · intro h; exact ⟨hy, l.le, by linarith⟩
  have y1A : y1 ∈ A := (inA y1 y1I' l1).2 xb1.le
  obtain ⟨y0, y0A, mx⟩ := Ac.exists_isMaxOn ⟨y1, y1A⟩ ((lam_cont C1').mono fun y hy => hy.1)
  have l0 := lpos y0 y0A
  have l01 : lam g g1 y1 ≤ lam g g1 y0 := mx y1A
  have y00 := lam_pos_y C1' y0A.1 l0
  have q0 : qf g g1 y0 ≤ xb := (inA y0 y0A.1 l0).1 y0A
  have y01 : y0 < 1 := by
    refine lt_of_le_of_ne y0A.1.2 fun e => ?_
    have l1' : 0 < lam g g1 1 := e ▸ l0
    have := X_one C1' (g := g) (t := 1/lam g g1 1) (one_div_pos.2 l1').le
    rw [e] at q0
    unfold qf at q0
    linarith
  have y0I : y0 ∈ Ioo (0:ℝ) 1 := ⟨y00, y01⟩
  have dl := lam_der C y0I
  have nb : ∀ᶠ w in 𝓝 y0, w ∈ Ioo (0:ℝ) 1 ∧ 0 < lam g g1 w :=
    Filter.Eventually.and (Ioo_mem_nhds y00 y01) (dl.continuousAt.eventually_const_lt l0)
  have strict : qf g g1 y0 < xb := by
    refine lt_of_le_of_ne q0 fun e => ?_
    by_cases z : lam1 g1 g2 y0 = 0
    · exact xbn ⟨y0, ⟨y0I, l0, z⟩, e⟩
    -- move where lambda increases; qf decreases there
    have dq := qd y0 y0I l0
    have gn := g1_neg C1' y0A.1 l0
    have gp := g_pos C1' y0A.1
    have prod : lam1 g1 g2 y0 * (y0^2 * g1 y0 * g y0 * lam1 g1 g2 y0/(lam g g1 y0)^3) < 0 := by
      have e2 : lam1 g1 g2 y0 * (y0^2 * g1 y0 * g y0 * lam1 g1 g2 y0/(lam g g1 y0)^3)
          = (lam1 g1 g2 y0 * y0)^2 * g1 y0 * g y0/(lam g g1 y0)^3 := by ring
      rw [e2]
      have s : 0 < (lam1 g1 g2 y0 * y0)^2 := by have := mul_ne_zero z y00.ne'; positivity
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg s gn) gp) (pow_pos l0 3)
    have sl1 := hasDerivAt_iff_tendsto_slope.1 dl
    have sl2 := hasDerivAt_iff_tendsto_slope.1 dq
    have ev := (sl1.mul sl2).eventually_lt_const prod
    have ev1 : ∀ᶠ w in 𝓝[≠] y0, 0 < slope (lam g g1) y0 w * lam1 g1 g2 y0 := by
      have := (sl1.mul_const (lam1 g1 g2 y0)).eventually_const_lt
        (show 0 < lam1 g1 g2 y0 * lam1 g1 g2 y0 from mul_self_pos.2 z)
      exact this
    have key : ∃ w, w ∈ Ioo (0:ℝ) 1 ∧ 0 < lam g g1 w ∧ lam g g1 y0 < lam g g1 w ∧ qf g g1 w < qf g g1 y0 := by
      have side : ∀ (l : Filter ℝ) [l.NeBot], l ≤ 𝓝[≠] y0 → (∀ᶠ w in l, 0 < (w - y0) * lam1 g1 g2 y0) →
          ∃ w, w ∈ Ioo (0:ℝ) 1 ∧ 0 < lam g g1 w ∧ lam g g1 y0 < lam g g1 w ∧ qf g g1 w < qf g g1 y0 := by
        intro l _ le dir
        obtain ⟨w, ⟨⟨a, b⟩, c⟩, dd⟩ :=
          ((((ev.filter_mono le).and (ev1.filter_mono le)).and
            (nb.filter_mono (le.trans nhdsWithin_le_nhds))).and dir).exists
        have ne : w - y0 ≠ 0 := fun h => by rw [h, zero_mul] at dd; exact lt_irrefl _ dd
        have s1 : slope (lam g g1) y0 w = (lam g g1 w - lam g g1 y0)/(w - y0) := slope_def_field _ _ _
        have s2 : slope (qf g g1) y0 w = (qf g g1 w - qf g g1 y0)/(w - y0) := slope_def_field _ _ _
        have sq : 0 < (w - y0)^2 := by positivity
        have inc : 0 < lam g g1 w - lam g g1 y0 := by
          have e3 : lam g g1 w - lam g g1 y0 = slope (lam g g1) y0 w * (w - y0) := by rw [s1]; field_simp
          have : 0 < (slope (lam g g1) y0 w * lam1 g1 g2 y0) * ((w - y0) * lam1 g1 g2 y0) := mul_pos b dd
          have e4 : (slope (lam g g1) y0 w * lam1 g1 g2 y0) * ((w - y0) * lam1 g1 g2 y0)
              = (lam g g1 w - lam g g1 y0) * (lam1 g1 g2 y0)^2 := by rw [e3]; ring
          rw [e4] at this
          exact pos_of_mul_pos_left this (sq_nonneg _)
        have dec : qf g g1 w - qf g g1 y0 < 0 := by
          have e5 : slope (lam g g1) y0 w * slope (qf g g1) y0 w
              = (lam g g1 w - lam g g1 y0) * (qf g g1 w - qf g g1 y0)/(w - y0)^2 := by
            rw [s1, s2, div_mul_div_comm, ← pow_two]
          rw [e5, div_neg_iff] at a
          rcases a with ⟨_, h⟩ | ⟨h, _⟩
          · exact absurd h (not_lt.2 sq.le)
          · by_contra h'
            exact absurd h (not_lt.2 (mul_nonneg inc.le (not_lt.1 h')))
        exact ⟨w, c.1, c.2, by linarith, by linarith⟩
      rcases lt_or_gt_of_ne z with n | p
      · refine side (𝓝[<] y0) (nhdsWithin_mono y0 fun w hw => ne_of_lt hw) ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact mul_pos_of_neg_of_neg (sub_neg.2 hw) n
      · refine side (𝓝[>] y0) (nhdsWithin_mono y0 fun w hw => ne_of_gt hw) ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact mul_pos (sub_pos.2 hw) p
    obtain ⟨w, wI, wl, more, less⟩ := key
    have wA : w ∈ A := (inA w ⟨wI.1.le, wI.2.le⟩ wl).2 (by linarith)
    exact absurd (mx wA) (not_le.2 more)
  have s0T : 1/lam g g1 y0 < T :=
    lt_of_le_of_lt (one_div_le_one_div_of_le l1 l01) f1
  refine ⟨y0, 1/lam g g1 y0, qf g g1 y0, xb - qf g g1 y0, ?_, s0T⟩
  refine ⟨y0I, l0, rfl, rfl, by linarith, by linarith, fun y hy s hs le => ?_⟩
  by_contra c
  push Not at c
  have ly : 0 < lam g g1 y := by
    by_contra h
    push Not at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.1 h]
  have sp : 0 < s := by
    rcases eq_or_lt_of_le hs.1 with e | h
    · rw [← e, zero_mul] at c; linarith
    · exact h
  have fy : 1/lam g g1 y ≤ s := by rw [div_le_iff₀ ly]; exact c
  have qy : qf g g1 y ≤ xb := by
    have := X_mono_t C1' hy (one_div_pos.2 ly).le fy
    unfold qf
    linarith
  have yA : y ∈ A := (inA y hy ly).2 qy
  have le0 : lam g g1 y ≤ lam g g1 y0 := mx yA
  have : 1/lam g g1 y0 ≤ 1/lam g g1 y := one_div_le_one_div_of_le ly le0
  exact absurd (hs.2.trans_le (this.trans fy)) (lt_irrefl _)

/-! ## The size of the jump after a birth -/

/-- at times t0 + tau .. t0 + 2 tau, minimisers on the two sides of y0 give values of z differing by c1 sqrt tau -/
theorem jump_size (C : C3 g g1 g2 g3) {y0 t0 x0 d : ℝ} (B : Birth g g1 y0 t0 x0 d) :
    ∃ τ0 c1 : ℝ, 0 < τ0 ∧ 0 < c1 ∧ ∀ τ, 0 < τ → τ ≤ τ0 → ∀ t ∈ Icc (t0 + τ) (t0 + 2*τ), ∀ x, 0 < x → x ≤ 1 →
      ∀ ya yb, IsMin g t x ya → IsMin g t x yb → ya < y0 → y0 < yb → c1 * sqrt τ ≤ Pv g t ya - Pv g t yb := by
  have C2' := C.toC2
  have C1' := C.toC1
  have Cc := C.toCost
  have tp := B.t_pos
  have v0 := v_pos Cc
  have l0e : lam g g1 y0 = 1/t0 := by rw [B.t, one_div_one_div]
  have y0I : y0 ∈ Icc (0:ℝ) 1 := ⟨B.y.1.le, B.y.2.le⟩
  have z1 : lam1 g1 g2 y0 = 0 := ((lemmaF C2' B).2 y0 B.mem).2.2.1
  -- lambda1 is Lipschitz
  obtain ⟨K, hK⟩ : ∃ K, 0 ≤ K ∧ ∀ y ∈ Icc (0:ℝ) 1, |lam1 g1 g2 y| ≤ K * |y - y0| := by
    set f' : ℝ → ℝ := fun y => -(5/2) * g2 y - y * g3 y with hf'
    have fc : ContinuousOn f' (Icc 0 1) := (continuousOn_const.mul C.cont2).sub (continuousOn_id.mul C.cont3)
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn fc
    have K0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, zero_le_one⟩)
    refine ⟨K, K0, fun y hy => ?_⟩
    have der : ∀ w ∈ Icc (0:ℝ) 1, HasDerivWithinAt (lam1 g1 g2) (f' w) (Icc 0 1) w := fun w hw => by
      have h := ((C.der2 w hw).const_mul (-(3/2))).sub ((hasDerivWithinAt_id w _).mul (C.der3 w hw))
      refine h.congr_deriv ?_
      simp only [id_eq, hf']; ring
    have := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le der hK y0I hy
    rwa [z1, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at this
  obtain ⟨K0, hK⟩ := hK
  have quad : ∀ y ∈ Icc (0:ℝ) 1, lam g g1 y0 - K * (y - y0)^2 ≤ lam g g1 y := by
    intro y hy
    have sub : uIcc y0 y ⊆ Icc (0:ℝ) 1 := ordConnected_Icc.uIcc_subset y0I hy
    have der : ∀ w ∈ uIcc y0 y, HasDerivWithinAt (lam g g1) (lam1 g1 g2 w) (uIcc y0 y) w := fun w hw => by
      have wI := sub hw
      have n0 := C.der w wI
      have n1 := C.der2 w wI
      have h := ((hasDerivWithinAt_id w (Icc (0:ℝ) 1)).neg.mul n1).sub (n0.div_const 2)
      have h' : HasDerivWithinAt (lam g g1) (lam1 g1 g2 w) (Icc 0 1) w := by
        refine h.congr_deriv ?_
        simp only [id_eq, Pi.neg_apply]; unfold lam1; ring
      exact h'.mono sub
    have bd : ∀ w ∈ uIcc y0 y, ‖lam1 g1 g2 w‖ ≤ K * |y - y0| := fun w hw => by
      rw [Real.norm_eq_abs]
      refine (hK w (sub hw)).trans (mul_le_mul_of_nonneg_left ?_ K0)
      exact abs_sub_left_of_mem_uIcc hw
    have := (convex_uIcc y0 y).norm_image_sub_le_of_norm_hasDerivWithin_le der bd left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    have h := (abs_le.1 this).1
    have e : K * |y - y0| * |y - y0| = K * (y - y0)^2 := by
      rw [mul_assoc, ← abs_mul, ← pow_two, abs_of_nonneg (sq_nonneg _)]
    linarith
  -- g1 stays away from 0 near y0
  have gn := g1_neg C1' y0I B.l
  obtain ⟨η, η0, hη⟩ : ∃ η > 0, ∀ w, |w - y0| ≤ η → w ∈ Icc (0:ℝ) 1 ∧ g1 w ≤ g1 y0/2 := by
    have c : ContinuousAt g1 y0 := C.cont1.continuousAt (Icc_mem_nhds B.y.1 B.y.2)
    have ev : ∀ᶠ w in 𝓝 y0, w ∈ Ioo (0:ℝ) 1 ∧ g1 w < g1 y0/2 :=
      Filter.Eventually.and (Ioo_mem_nhds B.y.1 B.y.2) (c.eventually_lt_const (by linarith))
    obtain ⟨e, e0, h⟩ := Metric.eventually_nhds_iff.1 ev
    refine ⟨e/2, half_pos e0, fun w hw => ?_⟩
    have := h (show dist w y0 < e by rw [Real.dist_eq]; linarith)
    exact ⟨⟨this.1.1.le, this.1.2.le⟩, this.2.le⟩
  set μ := -(g1 y0)/2 with hμ
  have μ0 : 0 < μ := by rw [hμ]; linarith
  set D := t0 * (t0 + 2) * (K + 1) with hD
  have D0 : 0 < D := by have := tp; positivity
  set V := 1 + (t0 + 2) * g 0/2 with hV
  have V0 : 0 < V := by have := mul_pos (show 0 < t0 + 2 by linarith) v0; rw [hV]; linarith
  set τ0 := min 1 (η^2 * D) with hτ0
  have τ00 : 0 < τ0 := lt_min one_pos (mul_pos (pow_pos η0 2) D0)
  refine ⟨τ0, 2 * μ/(sqrt D * V^2), τ00, div_pos (by linarith) (mul_pos (sqrt_pos.2 D0) (pow_pos V0 2)),
    fun τ τp τle t ht x x0 x1 ya yb ha hb a0 b0 => ?_⟩
  have τ1 : τ ≤ 1 := τle.trans (min_le_left _ _)
  have tt : 0 < t := tp.trans_le (by linarith [ht.1])
  set k := sqrt τ / sqrt D with hk
  have k0 : 0 < k := div_pos (sqrt_pos.2 τp) (sqrt_pos.2 D0)
  have k2 : k^2 = τ/D := by rw [hk, div_pow, sq_sqrt τp.le, sq_sqrt D0.le]
  have kη : k ≤ η := by
    have : k^2 ≤ η^2 := by
      rw [k2, div_le_iff₀ D0]; exact τle.trans (min_le_right _ _)
    exact (abs_le_of_sq_le_sq' this η0.le).2
  have folded : ∀ y ∈ Icc (0:ℝ) 1, |y - y0| ≤ k → 1 < t * lam g g1 y := by
    intro y hy near
    have y2 : (y - y0)^2 ≤ τ/D := by
      rw [← k2, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) near 2
    have l1 : 1/t0 - K * (τ/D) ≤ lam g g1 y := by
      have := quad y hy
      rw [l0e] at this
      have := mul_le_mul_of_nonneg_left y2 K0
      linarith
    have key : K * (τ/D) * (t0 + 2) < τ/t0 := by
      have e : K * (τ/D) * (t0 + 2) = τ/t0 * (K/(K+1)) := by
        rw [hD]; field_simp
      rw [e]
      exact mul_lt_of_lt_one_right (div_pos τp tp) ((div_lt_one (by linarith)).2 (by linarith))
    have t2 : t ≤ t0 + 2 := by linarith [ht.2]
    have p : 0 ≤ K * (τ/D) := mul_nonneg K0 (div_nonneg τp.le D0.le)
    have h1 : (t0 + τ)/t0 ≤ t/t0 := div_le_div_of_nonneg_right ht.1 tp.le
    have h2 := mul_le_mul_of_nonneg_left l1 tt.le
    have h3 := mul_le_mul_of_nonneg_left t2 p
    have e : t * (1/t0 - K * (τ/D)) = t/t0 - K * (τ/D) * t := by ring
    have e2 : (t0 + τ)/t0 = 1 + τ/t0 := by field_simp
    linarith
  have ka : ya ≤ y0 - k := by
    by_contra c
    push Not at c
    have aI : ya ∈ Icc (0:ℝ) 1 := ⟨ha.1.1, ha.1.2.trans x1⟩
    have := folded ya aI (by rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith)
    exact absurd (min_tlam C1' tt x0 x1 ha) (not_le.2 this)
  have kb : y0 + k ≤ yb := by
    by_contra c
    push Not at c
    have bI : yb ∈ Icc (0:ℝ) 1 := ⟨hb.1.1, hb.1.2.trans x1⟩
    have := folded yb bI (by rw [abs_of_pos (by linarith)]; linarith)
    exact absurd (min_tlam C1' tt x0 x1 hb) (not_le.2 this)
  have aI : ya ∈ Icc (0:ℝ) 1 := ⟨ha.1.1, ha.1.2.trans x1⟩
  have bI : yb ∈ Icc (0:ℝ) 1 := ⟨hb.1.1, hb.1.2.trans x1⟩
  have m1 := hη (y0 - k) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos k0]; exact kη)
  have m2 := hη (y0 + k) (by rw [add_sub_cancel_left, abs_of_pos k0]; exact kη)
  have gap : 2 * μ * k ≤ g ya - g yb := by
    have h1 := C.anti aI m1.1 ka
    have h2 := C.anti m2.1 bI kb
    have sub : Icc (y0 - k) (y0 + k) ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc m1.1.1 m2.1.2
    have mv : g (y0 + k) - g (y0 - k) ≤ -μ * ((y0 + k) - (y0 - k)) := by
      refine (convex_Icc (y0 - k) (y0 + k)).image_sub_le_mul_sub_of_deriv_le (C.cont.mono sub)
        (fun w hw => ?_) (fun w hw => ?_) _ (left_mem_Icc.2 (by linarith)) _ (right_mem_Icc.2 (by linarith))
        (by linarith)
      · rw [interior_Icc] at hw
        have wI : w ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_lt m1.1.1 hw.1, lt_of_lt_of_le hw.2 m2.1.2⟩
        exact (((C.der w ⟨wI.1.le, wI.2.le⟩).hasDerivAt (Icc_mem_nhds wI.1 wI.2)).differentiableAt).differentiableWithinAt
      · rw [interior_Icc] at hw
        have wI : w ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_lt m1.1.1 hw.1, lt_of_lt_of_le hw.2 m2.1.2⟩
        rw [((C.der w ⟨wI.1.le, wI.2.le⟩).hasDerivAt (Icc_mem_nhds wI.1 wI.2)).deriv]
        have near : |w - y0| ≤ η := by
          refine le_trans (abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩) kη
        have := (hη w near).2
        rw [hμ]; linarith
    have e : -μ * ((y0 + k) - (y0 - k)) = -(2 * μ * k) := by ring
    linarith
  have ga := g_pos C1' aI
  have gb := g_pos C1' bI
  have tle : t ≤ t0 + 2 := by linarith [ht.2]
  have bnd : ∀ y ∈ Icc (0:ℝ) 1, 0 < 1 + t * g y/2 ∧ 1 + t * g y/2 ≤ V := fun y hy => by
    have := mul_pos tt (g_pos C1' hy)
    have := mul_le_mul tle (g_le C1' hy) (g_pos C1' hy).le (by linarith : (0:ℝ) ≤ t0 + 2)
    exact ⟨by linarith, by rw [hV]; linarith⟩
  have da := bnd ya aI
  have db := bnd yb bI
  have diff : Pv g t ya - Pv g t yb = (g ya - g yb)/((1 + t * g ya/2) * (1 + t * g yb/2)) := by
    have d1 := da.1.ne'
    have d2 := db.1.ne'
    unfold Pv
    rw [gc_eq aI, gc_eq bI, div_sub_div _ _ d1 d2]
    congr 1; ring
  rw [diff, le_div_iff₀ (mul_pos da.1 db.1)]
  have prod : (1 + t * g ya/2) * (1 + t * g yb/2) ≤ V^2 := by
    rw [pow_two]; exact mul_le_mul da.2 db.2 db.1.le V0.le
  have e : 2 * μ/(sqrt D * V^2) * sqrt τ = 2 * μ * k/V^2 := by rw [hk]; field_simp
  rw [e]
  have nn : 0 ≤ 2 * μ * k/V^2 := div_nonneg (mul_nonneg (by linarith) k0.le) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left prod nn).trans ?_
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 V0.ne')]
  exact gap

end PLAN

#print axioms PLAN.test_if
#print axioms PLAN.test_only_if
#print axioms PLAN.lemmaF
#print axioms PLAN.lemma10
#print axioms PLAN.lemma11
#print axioms PLAN.jump_size
