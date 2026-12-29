/- L12.lean: MAIN7 Lemma 12 (i) for the one-way system (1) of L20's FIN.lean, with the planner of L9's PLAN.lean.
Deterministic proof: first touching for the errors on the sites below x1. -/
import FIN
import PLAN

set_option linter.all false
set_option maxHeartbeats 800000

namespace L12

open Set Real Filter Exit FIN
open scoped Topology

/-- the characteristic with label y -/
noncomputable def X (g : ℝ → ℝ) (y t : ℝ) : ℝ := y*(1+t*g y/2)^2
noncomputable def lam (g g' : ℝ → ℝ) (y : ℝ) : ℝ := -y*g' y - g y/2
/-- dX/dy -/
noncomputable def Xy (g g' : ℝ → ℝ) (t y : ℝ) : ℝ := (1+t*g y/2)*(1 - t*lam g g' y)
/-- the hypothesis of Lemma 12 -/
def Region (g g' : ℝ → ℝ) (s0 x1 : ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) s0, ∀ y ∈ Icc (0:ℝ) 1, X g y t ≤ x1 → t * lam g g' y < 1

/-- first touching for a finite family -/
lemma barrier {ι : Type*} [Finite ι] {S : ℝ} (u u' : ι → ℝ → ℝ)
    (der : ∀ k, ∀ t ∈ Icc 0 S, HasDerivWithinAt (u k) (u' k t) (Icc 0 S) t) (init : ∀ k, u k 0 < 0)
    (touch : ∀ k, ∀ t ∈ Icc 0 S, 0 < t → (∀ j, u j t ≤ 0) → u k t = 0 → u' k t < 0) :
    ∀ k, ∀ t ∈ Icc 0 S, u k t < 0 := by
  intro k1 t1 ht1
  by_contra bad
  set Z : Set ℝ := ⋃ k, Icc 0 S ∩ (u k) ⁻¹' Ici 0 with hZ
  have Zc : IsClosed Z := isClosed_iUnion_of_finite fun k =>
    (show ContinuousOn (u k) (Icc 0 S) from fun t ht => (der k t ht).continuousWithinAt).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  have Zne : Z.Nonempty := ⟨t1, mem_iUnion.2 ⟨k1, ht1, not_lt.1 bad⟩⟩
  have Zb : BddBelow Z := ⟨0, fun t ht => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 ht; exact hk.1.1⟩
  obtain ⟨k, τS, kτ⟩ := mem_iUnion.1 (Zc.csInf_mem Zne Zb)
  set τ := sInf Z with hτ
  have τ0 : 0 < τ := by
    rcases τS.1.eq_or_lt with c | c
    swap; · exact c
    rw [← c] at kτ
    exact absurd kτ (not_le.2 (init k))
  have sub : Ico 0 τ ⊆ Icc 0 S := fun t ht => ⟨ht.1, ht.2.le.trans τS.2⟩
  have nb : (𝓝[Ico 0 τ] τ).NeBot := right_nhdsWithin_Ico_neBot τ0
  have before : ∀ j, ∀ t ∈ Ico 0 τ, u j t < 0 := fun j t ht => by
    by_contra c
    have m : t ∈ Z := mem_iUnion.2 ⟨j, sub ht, not_lt.1 c⟩
    exact absurd (csInf_le Zb m) (not_le.2 ht.2)
  have le : ∀ j, u j τ ≤ 0 := fun j => by
    refine le_of_tendsto ((der j τ τS).continuousWithinAt.mono sub) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using (before j t ht).le
  have z : u k τ = 0 := le_antisymm (le k) kτ
  have d := touch k τ τS τ0 le z
  have sl := hasDerivWithinAt_iff_tendsto_slope.1 (der k τ τS)
  have sl' : Tendsto (slope (u k) τ) (𝓝[Ico 0 τ] τ) (𝓝 (u' k τ)) :=
    sl.mono_left (nhdsWithin_mono _ fun t ht => ⟨sub ht, ne_of_lt ht.2⟩)
  have ev := sl'.eventually (eventually_lt_nhds d)
  obtain ⟨t, neg, ht⟩ := (ev.and self_mem_nhdsWithin).exists
  rw [slope_def_field, z, sub_zero] at neg
  have := before k t ht
  have : 0 < u k t / (t - τ) := div_pos_of_neg_of_neg this (sub_neg.2 ht.2)
  linarith

variable {g g' : ℝ → ℝ} {s0 x1 : ℝ}

lemma gcont (d : Data g g') : ContinuousOn g (Icc 0 1) := fun y hy => (d.der y hy).continuousWithinAt

lemma g_le (d : Data g g') {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : g y ≤ g 0 :=
  d.anti ⟨le_rfl, zero_le_one⟩ hy hy.1

lemma g0_pos (d : Data g g') : 0 < g 0 := d.pos 0 ⟨le_rfl, zero_le_one⟩

lemma D_pos (d : Data g g') {t y : ℝ} (t0 : 0 ≤ t) (hy : y ∈ Icc (0:ℝ) 1) : 0 < 1 + t*g y/2 := by
  have := mul_nonneg t0 (d.pos y hy).le; linarith

lemma X_der (d : Data g g') (t : ℝ) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun y => X g y t) (Xy g g' t y) (Icc 0 1) y := by
  have k := (hasDerivWithinAt_id y (Icc (0:ℝ) 1)).mul
    (((((d.der y hy).const_mul t).div_const 2).const_add 1).pow 2)
  refine k.congr_deriv ?_
  unfold Xy lam; simp only [id_eq, Pi.pow_apply]; push_cast; ring

lemma X_cont (d : Data g g') : ContinuousOn (fun p : ℝ × ℝ => X g p.2 p.1) (univ ×ˢ Icc 0 1) := by
  have gc : ContinuousOn (fun p : ℝ × ℝ => g p.2) (univ ×ˢ Icc 0 1) :=
    (gcont d).comp continuousOn_snd fun p hp => hp.2
  exact continuousOn_snd.mul ((continuousOn_const.add ((continuousOn_fst.mul gc).div_const 2)).pow 2)

lemma Xy_cont (d : Data g g') : ContinuousOn (fun p : ℝ × ℝ => Xy g g' p.1 p.2) (univ ×ˢ Icc 0 1) := by
  have gc : ContinuousOn (fun p : ℝ × ℝ => g p.2) (univ ×ˢ Icc 0 1) :=
    (gcont d).comp continuousOn_snd fun p hp => hp.2
  have gd : ContinuousOn (fun p : ℝ × ℝ => g' p.2) (univ ×ˢ Icc 0 1) :=
    d.dcont.comp continuousOn_snd fun p hp => hp.2
  have l : ContinuousOn (fun p : ℝ × ℝ => lam g g' p.2) (univ ×ˢ Icc 0 1) :=
    (continuousOn_snd.neg.mul gd).sub (gc.div_const 2)
  exact (continuousOn_const.add ((continuousOn_fst.mul gc).div_const 2)).mul
    (continuousOn_const.sub (continuousOn_fst.mul l))

/-- dX/dy is bounded below on the region -/
lemma kappa (d : Data g g') (R : Region g g' s0 x1) :
    ∃ κ > 0, ∀ t ∈ Icc (0:ℝ) s0, ∀ y ∈ Icc (0:ℝ) 1, X g y t ≤ x1 → κ ≤ Xy g g' t y := by
  set B : Set (ℝ × ℝ) := Icc 0 s0 ×ˢ Icc 0 1 with hB
  have sub : B ⊆ univ ×ˢ Icc 0 1 := fun p hp => ⟨mem_univ _, hp.2⟩
  set K : Set (ℝ × ℝ) := B ∩ (fun p => X g p.2 p.1) ⁻¹' Iic x1 with hK
  have Kc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (((X_cont d).mono sub).preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_Iic)
    inter_subset_left
  have pos : ∀ p ∈ K, 0 < Xy g g' p.1 p.2 := fun p hp => by
    have r := R p.1 hp.1.1 p.2 hp.1.2 hp.2
    unfold Xy; exact mul_pos (D_pos d hp.1.1.1 hp.1.2) (by linarith)
  rcases K.eq_empty_or_nonempty with e | ne
  · refine ⟨1, one_pos, fun t ht y hy h => ?_⟩
    have : (t, y) ∈ K := ⟨⟨ht, hy⟩, h⟩
    rw [e] at this; exact this.elim
  · obtain ⟨p, pK, mn⟩ := Kc.exists_isMinOn ne ((Xy_cont d).mono (inter_subset_left.trans sub))
    exact ⟨Xy g g' p.1 p.2, pos p pK, fun t ht y hy h => isMinOn_iff.1 mn (t, y) ⟨⟨ht, hy⟩, h⟩⟩

attribute [irreducible] X Xy

/-- X is increasing up to every label whose characteristic is below x1 -/
lemma X_lt (d : Data g g') (R : Region g g' s0 x1) {t z y : ℝ} (ht : t ∈ Icc 0 s0) (z0 : 0 ≤ z) (zy : z < y)
    (y1 : y ≤ 1) (c1 : X g y t ≤ x1) : X g z t < X g y t := by
  obtain ⟨κ, κ0, k⟩ := kappa d R
  set c := X g y t with hc
  have cont : ContinuousOn (fun y => X g y t) (Icc 0 1) := fun w hw => (X_der d t hw).continuousWithinAt
  have le : ∀ z ∈ Icc 0 y, X g z t ≤ c := by
    intro z hz
    by_contra bad
    have sub : Icc z y ⊆ Icc 0 1 := Icc_subset_Icc hz.1 y1
    set W := Icc z y ∩ (fun w => X g w t) ⁻¹' Iic c with hW
    have Wc : IsClosed W := (cont.mono sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have Wne : W.Nonempty := ⟨y, ⟨hz.2, le_rfl⟩, le_refl c⟩
    have Wb : BddBelow W := ⟨z, fun w hw => hw.1.1⟩
    have mW := Wc.csInf_mem Wne Wb
    set m := sInf W with hm
    have zm : z < m := by
      rcases mW.1.1.eq_or_lt with e | e
      swap; · exact e
      have := mW.2
      rw [← e] at this
      exact absurd this bad
    have m01 := sub mW.1
    have before : ∀ w ∈ Ico z m, c < X g w t := fun w hw => by
      by_contra h
      have : w ∈ W := ⟨⟨hw.1, hw.2.le.trans mW.1.2⟩, not_lt.1 h⟩
      exact absurd (csInf_le Wb this) (not_le.2 hw.2)
    have sub2 : Ico z m ⊆ Icc 0 1 := fun w hw => sub ⟨hw.1, hw.2.le.trans mW.1.2⟩
    have nb : (𝓝[Ico z m] m).NeBot := right_nhdsWithin_Ico_neBot zm
    have ge : c ≤ X g m t := by
      refine ge_of_tendsto ((cont m m01).mono sub2) ?_
      filter_upwards [self_mem_nhdsWithin] with w hw using (before w hw).le
    have e : X g m t = c := le_antisymm mW.2 ge
    have sl := hasDerivWithinAt_iff_tendsto_slope.1 (X_der d t m01)
    have sl' := sl.mono_left (nhdsWithin_mono m (show Ico z m ⊆ Icc 0 1 \ {m} from
      fun w hw => ⟨sub2 hw, ne_of_lt hw.2⟩))
    have np : Xy g g' t m ≤ 0 := by
      refine le_of_tendsto sl' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [slope_def_field, e]
      exact (div_neg_of_pos_of_neg (sub_pos.2 (before w hw)) (sub_neg.2 hw.2)).le
    have := k t ht m m01 (e.le.trans c1)
    linarith
  refine lt_of_le_of_ne (le z ⟨z0, zy.le⟩) fun e => ?_
  have z01 : z ∈ Icc (0:ℝ) 1 := ⟨z0, zy.le.trans y1⟩
  have sl := hasDerivWithinAt_iff_tendsto_slope.1 (X_der d t z01)
  have sl' := sl.mono_left (nhdsWithin_mono z (show Ioc z y ⊆ Icc 0 1 \ {z} from
    fun w hw => ⟨⟨z0.trans hw.1.le, hw.2.trans y1⟩, ne_of_gt hw.1⟩))
  have nb : (𝓝[Ioc z y] z).NeBot := left_nhdsWithin_Ioc_neBot zy
  have dpos : 0 < Xy g g' t z := κ0.trans_le (k t ht z z01 (e.le.trans c1))
  obtain ⟨w, p, hw⟩ := ((sl'.eventually (eventually_gt_nhds dpos)).and self_mem_nhdsWithin).exists
  rw [slope_def_field, e] at p
  have a := le w ⟨z0.trans hw.1.le, hw.2⟩
  have : (X g w t - c)/(w - z) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.2 hw.1.le)
  linarith

/-- the label through (t,x) -/
noncomputable def Y (g : ℝ → ℝ) (t x : ℝ) : ℝ := Classical.epsilon (fun y => y ∈ Icc (0:ℝ) 1 ∧ X g y t = x)

lemma Y_spec (d : Data g g') {t x : ℝ} (t0 : 0 ≤ t) (x0 : 0 ≤ x) (xle : x ≤ 1) :
    Y g t x ∈ Icc (0:ℝ) 1 ∧ X g (Y g t x) t = x := by
  refine Classical.epsilon_spec (p := fun y => y ∈ Icc (0:ℝ) 1 ∧ X g y t = x) ?_
  have cont : ContinuousOn (fun y => X g y t) (Icc 0 1) := fun w hw => (X_der d t hw).continuousWithinAt
  have a : X g 0 t = 0 := by simp [X]
  have b : 1 ≤ X g 1 t := by
    have := mul_nonneg t0 (d.pos 1 ⟨zero_le_one, le_rfl⟩).le
    unfold X; nlinarith
  obtain ⟨y, hy, e⟩ := intermediate_value_Icc zero_le_one cont ⟨a.le.trans x0, xle.trans b⟩
  exact ⟨y, hy, e⟩

lemma Y_unique (d : Data g g') (R : Region g g' s0 x1) {t x y : ℝ} (ht : t ∈ Icc 0 s0) (x0 : 0 ≤ x)
    (xx : x ≤ x1) (x11 : x1 ≤ 1) (hy : y ∈ Icc (0:ℝ) 1) (e : X g y t = x) : y = Y g t x := by
  obtain ⟨m, e'⟩ := Y_spec d ht.1 x0 (xx.trans x11)
  rcases lt_trichotomy y (Y g t x) with c | c | c
  · have := X_lt d R ht hy.1 c m.2 (e'.le.trans xx)
    rw [e, e'] at this; exact absurd this (lt_irrefl _)
  · exact c
  · have := X_lt d R ht m.1 c hy.2 (e.le.trans xx)
    rw [e, e'] at this; exact absurd this (lt_irrefl _)

attribute [irreducible] Y

/-- the region in (t,x) -/
def K (s0 x1 : ℝ) : Set (ℝ × ℝ) := Icc 0 s0 ×ˢ Icc 0 x1

lemma Y_cont (d : Data g g') (R : Region g g' s0 x1) (x11 : x1 ≤ 1) :
    ContinuousOn (fun p : ℝ × ℝ => Y g p.1 p.2) (K s0 x1) := by
  intro p hp
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  have ul : Tendsto u atTop (𝓝 p) := hu.mono_right nhdsWithin_le_nhds
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually self_mem_nhdsWithin)
  have sp : ∀ n, Y g (u (n+N)).1 (u (n+N)).2 ∈ Icc (0:ℝ) 1 ∧
      X g (Y g (u (n+N)).1 (u (n+N)).2) (u (n+N)).1 = (u (n+N)).2 := fun n => by
    have m := hN (n+N) (Nat.le_add_left _ _)
    exact Y_spec d m.1.1 m.2.1 (m.2.2.trans x11)
  obtain ⟨a, am, φ, φm, al⟩ := isCompact_Icc.tendsto_subseq (fun n => (sp n).1)
  have vl : Tendsto (fun n => u (φ n + N)) atTop (𝓝 p) := ul.comp ((tendsto_add_atTop_nat N).comp φm.tendsto_atTop)
  have pl : Tendsto (fun n => ((u (φ n + N)).1, Y g (u (φ n + N)).1 (u (φ n + N)).2)) atTop
      (𝓝[univ ×ˢ Icc 0 1] (p.1, a)) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_fst.tendsto _).comp vl).prodMk_nhds al,
      Eventually.of_forall fun n => ⟨mem_univ _, (sp (φ n)).1⟩⟩
  have l1 := (X_cont d (p.1, a) ⟨mem_univ _, am⟩).tendsto.comp pl
  have l2 : Tendsto (fun n => (u (φ n + N)).2) atTop (𝓝 (X g a p.1)) := l1.congr fun n => (sp (φ n)).2
  have e : X g a p.1 = p.2 := tendsto_nhds_unique l2 ((continuous_snd.tendsto _).comp vl)
  have ae := Y_unique d R hp.1 hp.2.1 hp.2.2 x11 am e
  refine ⟨fun n => φ n + N, ?_⟩
  show Tendsto _ atTop (𝓝 (Y g p.1 p.2))
  rw [← ae]; exact al

/-- mean value theorem in the label -/
lemma X_mvt (d : Data g g') (t : ℝ) {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    ∃ η ∈ Icc (0:ℝ) 1, |η - a| ≤ |b - a| ∧ X g b t - X g a t = Xy g g' t η * (b - a) := by
  have key : ∀ a b : ℝ, a ∈ Icc (0:ℝ) 1 → b ∈ Icc (0:ℝ) 1 → a < b →
      ∃ η ∈ Ioo a b, X g b t - X g a t = Xy g g' t η * (b - a) := by
    intro a b ha hb ab
    have sub : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha.1 hb.2
    obtain ⟨η, hη, e⟩ := exists_hasDerivAt_eq_slope (fun y => X g y t) (Xy g g' t) ab
      (fun w hw => (X_der d t (sub hw)).continuousWithinAt.mono sub)
      (fun w hw => (X_der d t (sub (Ioo_subset_Icc_self hw))).hasDerivAt
        (Icc_mem_nhds (ha.1.trans_lt hw.1) (hw.2.trans_le hb.2)))
    refine ⟨η, hη, ?_⟩
    rw [e, div_mul_cancel₀ _ (sub_ne_zero.2 ab.ne')]
  rcases lt_trichotomy a b with c | c | c
  · obtain ⟨η, hη, e⟩ := key a b ha hb c
    refine ⟨η, ⟨ha.1.trans hη.1.le, hη.2.le.trans hb.2⟩, ?_, e⟩
    rw [abs_of_pos (sub_pos.2 hη.1), abs_of_pos (sub_pos.2 c)]; linarith [hη.2]
  · exact ⟨a, ha, by simp, by rw [c]; ring⟩
  · obtain ⟨η, hη, e⟩ := key b a hb ha c
    refine ⟨η, ⟨hb.1.trans hη.1.le, hη.2.le.trans ha.2⟩, ?_, by linear_combination -e⟩
    rw [abs_of_neg (sub_neg.2 hη.2), abs_of_neg (sub_neg.2 c)]; linarith [hη.1]

section deriv
variable (d : Data g g') (R : Region g g' s0 x1) (x11 : x1 ≤ 1)
include d R x11

lemma Xy_pos {t x : ℝ} (ht : t ∈ Icc 0 s0) (hx : x ∈ Icc 0 x1) : 0 < Xy g g' t (Y g t x) := by
  obtain ⟨κ, κ0, k⟩ := kappa d R
  obtain ⟨m, e⟩ := Y_spec d ht.1 hx.1 (hx.2.trans x11)
  exact κ0.trans_le (k t ht _ m (e.le.trans hx.2))

lemma Y_dx {t x : ℝ} (ht : t ∈ Icc 0 s0) (hx : x ∈ Icc 0 x1) :
    HasDerivWithinAt (fun x => Y g t x) (Xy g g' t (Y g t x))⁻¹ (Icc 0 x1) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have sp : ∀ x' ∈ Icc 0 x1, Y g t x' ∈ Icc (0:ℝ) 1 ∧ X g (Y g t x') t = x' := fun x' h =>
    Y_spec d ht.1 h.1 (h.2.trans x11)
  have ex : ∀ x' : ℝ, ∃ η : ℝ, x' ∈ Icc 0 x1 → η ∈ Icc (0:ℝ) 1 ∧ |η - Y g t x| ≤ |Y g t x' - Y g t x| ∧
      x' - x = Xy g g' t η * (Y g t x' - Y g t x) := fun x' => by
    by_cases h : x' ∈ Icc 0 x1
    · obtain ⟨η, m, le, e⟩ := X_mvt d t (sp x hx).1 (sp x' h).1
      rw [(sp x hx).2, (sp x' h).2] at e
      exact ⟨η, fun _ => ⟨m, le, e⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose η hη using ex
  have mem : ∀ᶠ x' in 𝓝[Icc 0 x1 \ {x}] x, x' ∈ Icc 0 x1 ∧ x' ≠ x := by
    filter_upwards [self_mem_nhdsWithin] with x' h using ⟨h.1, h.2⟩
  have Yl : Tendsto (fun x' => Y g t x') (𝓝[Icc 0 x1 \ {x}] x) (𝓝 (Y g t x)) := by
    have c := (Y_cont d R x11).comp (s := Icc 0 x1) (f := fun x' => (t, x'))
      (continuous_const.prodMk continuous_id).continuousOn (fun x' h => ⟨ht, h⟩)
    exact (c x hx).mono_left (nhdsWithin_mono _ diff_subset)
  have ηl : Tendsto η (𝓝[Icc 0 x1 \ {x}] x) (𝓝[Icc 0 1] (Y g t x)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, mem.mono fun x' h => (hη x' h.1).1⟩
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (mem.mono fun x' h => (hη x' h.1).2.1) ?_)
    have := tendsto_iff_norm_sub_tendsto_zero.1 Yl
    simpa only [Real.norm_eq_abs] using this
  have cont : ContinuousWithinAt (Xy g g' t) (Icc 0 1) (Y g t x) := by
    have c := (Xy_cont d).comp (s := Icc 0 1) (f := fun y => (t, y))
      (continuous_const.prodMk continuous_id).continuousOn (fun y h => ⟨mem_univ _, h⟩)
    exact c _ (sp x hx).1
  have pos := Xy_pos d R x11 ht hx
  have Dl := cont.tendsto.comp ηl
  refine (Dl.inv₀ pos.ne').congr' ?_
  filter_upwards [mem, Dl.eventually (eventually_gt_nhds pos)] with x' h p
  have e := (hη x' h.1).2.2
  have ne : Y g t x' - Y g t x ≠ 0 := fun z => sub_ne_zero.2 h.2 (by rw [e, z, mul_zero])
  simp only [Function.comp, slope_def_field] at p ⊢
  rw [e]; field_simp

lemma Y_dt {t x : ℝ} (ht : t ∈ Icc 0 s0) (hx : x ∈ Icc 0 x1) :
    HasDerivWithinAt (fun t => Y g t x)
      (-(Y g t x * g (Y g t x) * (1 + t * g (Y g t x)/2)) / Xy g g' t (Y g t x)) (Icc 0 s0) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have sp : ∀ t' ∈ Icc 0 s0, Y g t' x ∈ Icc (0:ℝ) 1 ∧ X g (Y g t' x) t' = x := fun t' h =>
    Y_spec d h.1 hx.1 (hx.2.trans x11)
  set y := Y g t x with hy
  have ex : ∀ t' : ℝ, ∃ η : ℝ, t' ∈ Icc 0 s0 → η ∈ Icc (0:ℝ) 1 ∧ |η - y| ≤ |Y g t' x - y| ∧
      -((t' - t) * (y * g y * (1 + g y * (t+t')/4))) = Xy g g' t' η * (Y g t' x - y) := fun t' => by
    by_cases h : t' ∈ Icc 0 s0
    · obtain ⟨η, m, le, e⟩ := X_mvt d t' (sp t ht).1 (sp t' h).1
      rw [(sp t' h).2, ← hy] at e
      refine ⟨η, fun _ => ⟨m, le, ?_⟩⟩
      rw [← e, ← (sp t ht).2, ← hy]
      unfold X; ring
    · exact ⟨0, fun h' => absurd h' h⟩
  choose η hη using ex
  have mem : ∀ᶠ t' in 𝓝[Icc 0 s0 \ {t}] t, t' ∈ Icc 0 s0 ∧ t' ≠ t := by
    filter_upwards [self_mem_nhdsWithin] with t' h using ⟨h.1, h.2⟩
  have tl : Tendsto (fun t' : ℝ => t') (𝓝[Icc 0 s0 \ {t}] t) (𝓝 t) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have Yl : Tendsto (fun t' => Y g t' x) (𝓝[Icc 0 s0 \ {t}] t) (𝓝 y) := by
    have c := (Y_cont d R x11).comp (s := Icc 0 s0) (f := fun t' => (t', x))
      (continuous_id.prodMk continuous_const).continuousOn (fun t' h => ⟨h, hx⟩)
    exact (c t ht).mono_left (nhdsWithin_mono _ diff_subset)
  have ηl : Tendsto η (𝓝[Icc 0 s0 \ {t}] t) (𝓝 y) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (mem.mono fun t' h => (hη t' h.1).2.1) ?_)
    have := tendsto_iff_norm_sub_tendsto_zero.1 Yl
    simpa only [Real.norm_eq_abs] using this
  have pl : Tendsto (fun t' => (t', η t')) (𝓝[Icc 0 s0 \ {t}] t) (𝓝[univ ×ˢ Icc 0 1] (t, y)) :=
    tendsto_nhdsWithin_iff.2 ⟨tl.prodMk_nhds ηl, mem.mono fun t' h => ⟨mem_univ _, (hη t' h.1).1⟩⟩
  have Dl : Tendsto (fun t' => Xy g g' t' (η t')) (𝓝[Icc 0 s0 \ {t}] t) (𝓝 (Xy g g' t y)) :=
    (Xy_cont d (t, y) ⟨mem_univ _, (sp t ht).1⟩).tendsto.comp pl
  have pos : 0 < Xy g g' t y := Xy_pos d R x11 ht hx
  have num : Tendsto (fun t' => -(y * g y * (1 + g y * (t+t')/4))) (𝓝[Icc 0 s0 \ {t}] t)
      (𝓝 (-(y * g y * (1 + t * g y/2)))) := by
    have k := (((((tl.const_add t).const_mul (g y)).div_const 4).const_add 1).const_mul (y * g y)).neg
    convert k using 3; ring
  refine (num.div Dl pos.ne').congr' ?_
  filter_upwards [mem, Dl.eventually (eventually_gt_nhds pos)] with t' h p
  have e := (hη t' h.1).2.2
  have ne : t' - t ≠ 0 := sub_ne_zero.2 h.2
  simp only [Pi.div_apply, slope_def_field, ← hy]
  rw [div_eq_div_iff p.ne' ne]
  linear_combination e

end deriv

/-! ### the planner's branch -/

noncomputable def G (g : ℝ → ℝ) (t x : ℝ) : ℝ := g (Y g t x)
noncomputable def Gx (g g' : ℝ → ℝ) (t x : ℝ) : ℝ := g' (Y g t x) * (Xy g g' t (Y g t x))⁻¹
/-- p*(t,x) = P(t, y(t,x)) -/
noncomputable def P (g : ℝ → ℝ) (t x : ℝ) : ℝ := G g t x / (1 + t * G g t x/2)
noncomputable def Vs (β : ℝ) (g : ℝ → ℝ) (t x : ℝ) : ℝ := -β * G g t x
noncomputable def Ws (β : ℝ) (g : ℝ → ℝ) (t x : ℝ) : ℝ := Vs β g t x + P g t x
noncomputable def Vx (β : ℝ) (g g' : ℝ → ℝ) (t x : ℝ) : ℝ := -β * Gx g g' t x
noncomputable def Wx (β : ℝ) (g g' : ℝ → ℝ) (t x : ℝ) : ℝ := Vx β g g' t x + Gx g g' t x / (1 + t * G g t x/2)^2

section branch
variable (d : Data g g') (R : Region g g' s0 x1) (x11 : x1 ≤ 1)
include d R x11

omit R in
lemma Y_mem {t x : ℝ} (ht : t ∈ Icc 0 s0) (hx : x ∈ Icc 0 x1) : Y g t x ∈ Icc (0:ℝ) 1 :=
  (Y_spec d ht.1 hx.1 (hx.2.trans x11)).1

lemma G_dx {t x : ℝ} (ht : t ∈ Icc 0 s0) (hx : x ∈ Icc 0 x1) :
    HasDerivWithinAt (fun x => G g t x) (Gx g g' t x) (Icc 0 x1) x :=
  (d.der _ (Y_mem d x11 ht hx)).comp x (Y_dx d R x11 ht hx) (fun x' h => Y_mem d x11 ht h)

lemma G_dt {t x : ℝ} (ht : t ∈ Icc 0 s0) (hx : x ∈ Icc 0 x1) :
    HasDerivWithinAt (fun t => G g t x) (-(x * P g t x) * Gx g g' t x) (Icc 0 s0) t := by
  have k := (d.der _ (Y_mem d x11 ht hx)).comp t (Y_dt d R x11 ht hx) (fun t' h => Y_mem d x11 h hx)
  refine k.congr_deriv ?_
  have m := Y_spec d ht.1 hx.1 (hx.2.trans x11)
  have D := (D_pos d ht.1 m.1).ne'
  have e := m.2
  unfold X at e
  unfold P G Gx
  set y := Y g t x
  have key : x * (g y / (1 + t * g y/2)) = y * g y * (1 + t * g y/2) := by
    rw [← e]; field_simp
  rw [key]; ring

lemma Vs_dx (β : ℝ) {t x : ℝ} (ht : t ∈ Icc 0 s0) (hx : x ∈ Icc 0 x1) :
    HasDerivWithinAt (fun x => Vs β g t x) (Vx β g g' t x) (Icc 0 x1) x :=
  (G_dx d R x11 ht hx).const_mul (-β)

lemma Ws_dx (β : ℝ) {t x : ℝ} (ht : t ∈ Icc 0 s0) (hx : x ∈ Icc 0 x1) :
    HasDerivWithinAt (fun x => Ws β g t x) (Wx β g g' t x) (Icc 0 x1) x := by
  have D : 1 + t * G g t x/2 ≠ 0 := (D_pos d ht.1 (Y_mem d x11 ht hx)).ne'
  have k := G_dx d R x11 ht hx
  have q := k.div (((k.const_mul t).div_const 2).const_add 1) D
  refine (Vs_dx d R x11 β ht hx).add (q.congr_deriv ?_)
  field_simp; ring

lemma Vs_dt (β : ℝ) {t x : ℝ} (ht : t ∈ Icc 0 s0) (hx : x ∈ Icc 0 x1) :
    HasDerivWithinAt (fun t => Vs β g t x) (-(x * P g t x) * Vx β g g' t x) (Icc 0 s0) t :=
  ((G_dt d R x11 ht hx).const_mul (-β)).congr_deriv (by unfold Vx; ring)

lemma Ws_dt (β : ℝ) {t x : ℝ} (ht : t ∈ Icc 0 s0) (hx : x ∈ Icc 0 x1) :
    HasDerivWithinAt (fun t => Ws β g t x)
      (-(x * P g t x) * Wx β g g' t x - (P g t x)^2/2) (Icc 0 s0) t := by
  have D : 1 + t * G g t x/2 ≠ 0 := (D_pos d ht.1 (Y_mem d x11 ht hx)).ne'
  have k := G_dt d R x11 ht hx
  have q := k.div ((((hasDerivWithinAt_id t (Icc 0 s0)).mul k).div_const 2).const_add 1) D
  have q' : HasDerivWithinAt (fun t => P g t x)
      (-(x * P g t x) * Gx g g' t x / (1 + t * G g t x/2)^2 - (P g t x)^2/2) (Icc 0 s0) t := by
    refine q.congr_deriv ?_
    have e : P g t x = G g t x / (1 + t * G g t x/2) := rfl
    simp only [Pi.mul_apply, id_eq]
    rw [e]
    set u := G g t x with hu
    set b := Gx g g' t x with hb
    set w := 1 + t * u/2 with hw
    have key : (-(x * (u / w)) * b * w - u * ((1 * u + t * (-(x * (u / w)) * b)) / 2)) / w ^ 2
        = (-(x * (u / w)) * b / w ^ 2 - (u / w) ^ 2 / 2) + (x*u*b/w^3) * (t*u/2 + 1 - w) := by
      field_simp; ring
    rw [key, show t*u/2 + 1 - w = 0 by rw [hw]; ring, mul_zero, add_zero]
  refine ((Vs_dt d R x11 β ht hx).add q').congr_deriv ?_
  unfold Wx; ring

lemma Gx_cont : ContinuousOn (fun p : ℝ × ℝ => Gx g g' p.1 p.2) (K s0 x1) := by
  have yc := Y_cont d R x11
  have gd : ContinuousOn (fun p : ℝ × ℝ => g' (Y g p.1 p.2)) (K s0 x1) :=
    d.dcont.comp yc fun p hp => Y_mem d x11 hp.1 hp.2
  have xc : ContinuousOn (fun p : ℝ × ℝ => Xy g g' p.1 (Y g p.1 p.2)) (K s0 x1) :=
    (Xy_cont d).comp (continuousOn_fst.prodMk yc) fun p hp => ⟨mem_univ _, Y_mem d x11 hp.1 hp.2⟩
  exact gd.mul (xc.inv₀ fun p hp => (Xy_pos d R x11 hp.1 hp.2).ne')

lemma G_cont : ContinuousOn (fun p : ℝ × ℝ => G g p.1 p.2) (K s0 x1) :=
  (gcont d).comp (Y_cont d R x11) fun p hp => Y_mem d x11 hp.1 hp.2

lemma P_cont : ContinuousOn (fun p : ℝ × ℝ => P g p.1 p.2) (K s0 x1) := by
  have gc := G_cont d R x11
  exact gc.div (continuousOn_const.add ((continuousOn_fst.mul gc).div_const 2))
    fun p hp => (D_pos d hp.1.1 (Y_mem d x11 hp.1 hp.2)).ne'

lemma Vx_cont (β : ℝ) : ContinuousOn (fun p : ℝ × ℝ => Vx β g g' p.1 p.2) (K s0 x1) :=
  continuousOn_const.mul (Gx_cont d R x11)

lemma Wx_cont (β : ℝ) : ContinuousOn (fun p : ℝ × ℝ => Wx β g g' p.1 p.2) (K s0 x1) := by
  have gc := G_cont d R x11
  refine (Vx_cont d R x11 β).add ((Gx_cont d R x11).div
    ((continuousOn_const.add ((continuousOn_fst.mul gc).div_const 2)).pow 2) fun p hp => ?_)
  exact pow_ne_zero 2 (D_pos d hp.1.1 (Y_mem d x11 hp.1 hp.2)).ne'

omit R in
lemma P_range {t x : ℝ} (ht : t ∈ Icc 0 s0) (hx : x ∈ Icc 0 x1) : 0 ≤ P g t x ∧ P g t x ≤ g 0 := by
  have m := Y_mem d x11 ht hx
  have D : 1 ≤ 1 + t * g (Y g t x)/2 := by
    have := mul_nonneg ht.1 (d.pos _ m).le; linarith
  exact ⟨div_nonneg (d.pos _ m).le (zero_le_one.trans D), (div_le_self (d.pos _ m).le D).trans (g_le d m)⟩

end branch

/-- a uniform modulus on the region -/
lemma unif {s0 x1 : ℝ} {f : ℝ → ℝ → ℝ} (h : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (K s0 x1)) {ρ : ℝ}
    (ρ0 : 0 < ρ) : ∃ δ > 0, ∀ t ∈ Icc 0 s0, ∀ a ∈ Icc 0 x1, ∀ b ∈ Icc 0 x1, |a - b| < δ → |f t a - f t b| ≤ ρ := by
  obtain ⟨δ, δ0, H⟩ := Metric.uniformContinuousOn_iff_le.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous h) ρ ρ0
  refine ⟨δ, δ0, fun t ht a ha b hb ab => ?_⟩
  have := H (t, a) ⟨ht, ha⟩ (t, b) ⟨ht, hb⟩ (by
    rw [Prod.dist_eq]; simp only [dist_self, Real.dist_eq]; rw [max_eq_right (abs_nonneg _)]; exact ab.le)
  simpa only [Real.dist_eq] using this

/-- a bound on the region -/
lemma bnd {s0 x1 : ℝ} {f : ℝ → ℝ → ℝ} (h : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (K s0 x1)) :
    ∃ B, 0 ≤ B ∧ ∀ t ∈ Icc 0 s0, ∀ a ∈ Icc 0 x1, |f t a| ≤ B := by
  obtain ⟨B, H⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn h
  refine ⟨max B 0, le_max_right _ _, fun t ht a ha => ?_⟩
  have := H (t, a) ⟨ht, ha⟩
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

/-- mean value theorem in x -/
lemma slope_x {x1 a b : ℝ} {f f' : ℝ → ℝ} (der : ∀ x ∈ Icc 0 x1, HasDerivWithinAt f (f' x) (Icc 0 x1) x)
    (a0 : 0 ≤ a) (ab : a < b) (bx : b ≤ x1) : ∃ ξ ∈ Ioo a b, f b - f a = f' ξ * (b - a) := by
  have sub : Icc a b ⊆ Icc 0 x1 := Icc_subset_Icc a0 bx
  obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope f f' ab
    (fun w hw => (der w (sub hw)).continuousWithinAt.mono sub)
    (fun w hw => (der w (sub (Ioo_subset_Icc_self hw))).hasDerivAt
      (Icc_mem_nhds (a0.trans_lt hw.1) (hw.2.trans_le bx)))
  exact ⟨ξ, hξ, by rw [e, div_mul_cancel₀ _ (sub_ne_zero.2 ab.ne')]⟩

/-- **Lemma 12 (i)** -/
theorem lemma12i (d : Data g g') {β : ℝ} (β0 : 0 ≤ β) (s00 : 0 ≤ s0) (x10 : 0 ≤ x1) (x11 : x1 ≤ 1)
    (R : Region g g' s0 x1) {e : ℝ} (e0 : 0 < e) :
    ∀ᶠ M : ℕ in atTop, ∀ V W : ℕ → ℝ → ℝ, Sys β s0 g M V W → ∀ i ≤ M, (i:ℝ)/M ≤ x1 → ∀ t ∈ Icc 0 s0,
      |V i t - Vs β g t ((i:ℝ)/M)| ≤ e ∧ |W i t - Ws β g t ((i:ℝ)/M)| ≤ e := by
  have g0 := g0_pos d
  obtain ⟨B1, B10, hB1⟩ := bnd (f := Vx β g g') (Vx_cont d R x11 β)
  obtain ⟨B2, B20, hB2⟩ := bnd (f := Wx β g g') (Wx_cont d R x11 β)
  set C := B1 + B2 + g 0 with hC
  have C0 : 0 < C := by linarith
  set Kc := 2*C + 1 with hKc
  set η := e * exp (-(Kc * s0)) with hη
  have η0 : 0 < η := mul_pos e0 (exp_pos _)
  set ρ := η/(2*C) with hρ
  have ρ0 : 0 < ρ := div_pos η0 (by linarith)
  have Cρ : C * ρ < η := by
    have : C * ρ = η/2 := by rw [hρ]; field_simp
    linarith
  obtain ⟨δ1, δ10, u1⟩ := unif (f := Vx β g g') (Vx_cont d R x11 β) ρ0
  obtain ⟨δ2, δ20, u2⟩ := unif (f := Wx β g g') (Wx_cont d R x11 β) ρ0
  obtain ⟨δ3, δ30, u3⟩ := unif (f := P g) (P_cont d R x11) ρ0
  set δ := min δ1 (min δ2 δ3) with hδ
  have δ0 : 0 < δ := lt_min δ10 (lt_min δ20 δ30)
  have big : ∀ᶠ M : ℕ in atTop, 1/δ < (M:ℝ) := tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [big, eventually_gt_atTop 0] with M hM M0 V W h i0 i0M i0x t0 ht0
  have Mr : (0:ℝ) < M := by exact_mod_cast M0
  have Mδ : 1/(M:ℝ) < δ := by
    rw [div_lt_iff₀ Mr]; rw [div_lt_iff₀ δ0] at hM; linarith
  let I := {i : Fin (M+1) // ((i:ℕ):ℝ)/M ≤ x1}
  set x : ℕ → ℝ := fun i => (i:ℝ)/M with hx
  have xI : ∀ i : I, x (i.1:ℕ) ∈ Icc 0 x1 := fun i => ⟨by positivity, i.2⟩
  have iM : ∀ i : I, (i.1:ℕ) ≤ M := fun i => Nat.lt_succ_iff.1 i.1.2
  set eV : ℕ → ℝ → ℝ := fun i t => V i t - Vs β g t (x i) with heV
  set eW : ℕ → ℝ → ℝ := fun i t => W i t - Ws β g t (x i) with heW
  set E : Bool → ℕ → ℝ → ℝ := fun w i t => if w then eW i t else eV i t with hE
  set F : Bool → ℕ → ℝ → ℝ := fun w i t => if w then
      (-(pp V W i t)^2/2 + (i:ℝ) * pp V W i t * (W (i-1) t - W i t))
        - (-(x i * P g t (x i)) * Wx β g g' t (x i) - (P g t (x i))^2/2)
    else (i:ℝ) * pp V W (i-1) t * (V (i-1) t - V i t) - (-(x i * P g t (x i)) * Vx β g g' t (x i)) with hF
  set sg : Bool → ℝ := fun b => if b then 1 else -1 with hsg
  have Fd : ∀ (w : Bool) (i : I), ∀ t ∈ Icc 0 s0,
      HasDerivWithinAt (E w (i.1:ℕ)) (F w (i.1:ℕ) t) (Icc 0 s0) t := by
    intro w i t ht
    cases w
    · exact (h.Veq _ (iM i) t ht).sub (Vs_dt d R x11 β ht (xI i))
    · exact (h.Weq _ (iM i) t ht).sub (Ws_dt d R x11 β ht (xI i))
  have init : ∀ (w : Bool) (i : I), E w (i.1:ℕ) 0 = 0 := by
    intro w i
    have zero : (0:ℝ) ∈ Icc 0 s0 := ⟨le_rfl, s00⟩
    have x01 : x (i.1:ℕ) ∈ Icc (0:ℝ) 1 := ⟨(xI i).1, (xI i).2.trans x11⟩
    have Y0 : Y g 0 (x (i.1:ℕ)) = x (i.1:ℕ) :=
      (Y_unique d R zero (xI i).1 (xI i).2 x11 x01 (by simp [X])).symm
    cases w
    · show V (i.1:ℕ) 0 - Vs β g 0 (x (i.1:ℕ)) = 0
      rw [h.V0 _ (iM i)]; unfold Vs G gi; rw [Y0, hx]; ring
    · show W (i.1:ℕ) 0 - Ws β g 0 (x (i.1:ℕ)) = 0
      rw [h.W0 _ (iM i)]; unfold Ws Vs P G gi; rw [Y0, hx]; simp; ring
  -- the barrier
  have main := barrier (S := s0) (ι := Bool × Bool × I)
    (fun k t => sg k.1 * E k.2.1 (k.2.2.1:ℕ) t - η * exp (Kc * t))
    (fun k t => sg k.1 * F k.2.1 (k.2.2.1:ℕ) t - η * (exp (Kc * t) * Kc))
    (fun k t ht => by
      have ex : HasDerivAt (fun t => η * exp (Kc * t)) (η * (exp (Kc * t) * Kc)) t := by
        have := (((hasDerivAt_id t).const_mul Kc).exp).const_mul η
        simpa only [id_eq, mul_one] using this
      exact ((Fd _ _ t ht).const_mul _).sub ex.hasDerivWithinAt)
    (fun k => by
      show sg k.1 * E k.2.1 (k.2.2.1:ℕ) 0 - η * exp (Kc * 0) < 0
      rw [init, mul_zero, mul_zero, exp_zero]; linarith)
    (fun k t ht tp all z => by
      obtain ⟨b, w, i⟩ := k
      simp only at all z ⊢
      set Bd := η * exp (Kc * t) with hBd
      have ηB : η ≤ Bd := le_mul_of_one_le_right η0.le (one_le_exp (by have := ht.1; positivity))
      have Bd0 : 0 < Bd := η0.trans_le ηB
      have err : ∀ (w : Bool) (j : I), |E w (j.1:ℕ) t| ≤ Bd := fun w j => by
        have a := all (true, w, j)
        have c := all (false, w, j)
        simp only [hsg, if_true, Bool.false_eq_true, if_false] at a c
        rw [abs_le]; constructor <;> linarith
      have sgabs : |sg b| = 1 := by cases b <;> simp [hsg]
      have key : sg b * F w (i.1:ℕ) t < Bd * Kc := by
        set n := (i.1:ℕ) with hn
        have nM : n ≤ M := iM i
        have xn := xI i
        rcases Nat.eq_zero_or_pos n with n0 | n0
        · have x0 : x n = 0 := by simp [hx, n0]
          have p0 : pp V W n t = P g t 0 → True := fun _ => trivial
          have x00 : x 0 = 0 := by simp [hx]
          have : F w n t = -((pp V W n t)^2 - (P g t 0)^2)/2 * (if w then 1 else 0) := by
            cases w <;> simp [hF, n0, x00] <;> ring
          rw [this]
          cases w
          · simp only [Bool.false_eq_true, if_false, mul_zero]
            exact mul_pos Bd0 (by linarith)
          · simp only [if_true, mul_one]
            have pp0 := (p_bounds d β0 h le_rfl nM ht).2
            have pup : pp V W n t ≤ g 0 := pp0.1.trans (div_le_self g0.le (by
              have := mul_nonneg g0.le ht.1; linarith))
            have Pr := P_range d x11 ht (show (0:ℝ) ∈ Icc 0 x1 from ⟨le_rfl, x10⟩)
            have PW : Ws β g t 0 = Vs β g t 0 + P g t 0 := rfl
            have dp : |pp V W n t - P g t 0| ≤ 2*Bd := by
              have a := err true i
              have c := err false i
              have id : pp V W n t - P g t 0 = E true n t - E false n t := by
                simp only [hE, if_true, Bool.false_eq_true, if_false, heV, heW, x0, PW, pp]; ring
              rw [id]; exact (abs_sub _ _).trans (by rw [← hn] at a c; linarith)
            have sum : |(pp V W n t + P g t 0)/2| ≤ g 0 := by
              rw [abs_le]; constructor <;> linarith [pp0.2, Pr.1, Pr.2]
            have q : |-((pp V W n t)^2 - (P g t 0)^2)/2| ≤ g 0 * (2*Bd) := by
              have id : -((pp V W n t)^2 - (P g t 0)^2)/2
                  = -((pp V W n t + P g t 0)/2 * (pp V W n t - P g t 0)) := by ring
              rw [id, abs_neg, abs_mul]
              exact mul_le_mul sum dp (abs_nonneg _) g0.le
            have q2 : sg b * (-((pp V W n t)^2 - (P g t 0)^2)/2) ≤ g 0 * (2*Bd) := by
              refine (le_abs_self _).trans ?_
              rw [abs_mul, sgabs, one_mul]; exact q
            have : g 0 * (2*Bd) < Bd * Kc := by
              have : 2 * g 0 < Kc := by linarith
              nlinarith
            linarith
        · have n1 : n - 1 ≤ M := by omega
          have xm : x (n-1) = x n - 1/M := by
            simp only [hx]; rw [Nat.cast_sub n0, Nat.cast_one, sub_div]
          have xm0 : 0 ≤ x (n-1) := by positivity
          have xlt : x (n-1) < x n := by
            have : 0 < 1/(M:ℝ) := by positivity
            linarith
          have xm1 : x (n-1) ∈ Icc 0 x1 := ⟨xm0, xlt.le.trans xn.2⟩
          have j : ∃ j : I, (j.1:ℕ) = n - 1 := ⟨⟨⟨n-1, by omega⟩, xm1.2⟩, rfl⟩
          obtain ⟨j, hj⟩ := j
          have gap : x n - x (n-1) = 1/M := by rw [xm]; ring
          have nx : (n:ℝ) * (1/M) = x n := by simp only [hx]; ring
          have xn1 : x n ≤ 1 := xn.2.trans x11
          have pb : ∀ k ≤ M, 0 ≤ pp V W k t ∧ pp V W k t ≤ g 0 := fun k kM => by
            have q := p_bounds d β0 h le_rfl kM ht
            exact ⟨q.2.2.le, q.2.1.trans (div_le_self g0.le (by
              have := mul_nonneg g0.le ht.1; linarith))⟩
          have Pr := P_range d x11 ht xn
          have close : |x (n-1) - x n| < δ := by
            rw [abs_sub_comm, gap, abs_of_pos (by positivity : (0:ℝ) < 1/M)]; exact Mδ
          have sgT : ∀ (w : Bool), sg b * E w n t = Bd → sg b * (E w (n-1) t - E w n t) ≤ 0 := by
            intro w at_
            have a := err w j
            rw [hj] at a
            have : sg b * E w (n-1) t ≤ Bd := by
              refine (le_abs_self _).trans ?_
              rw [abs_mul, sgabs, one_mul]; exact a
            rw [mul_sub]; linarith
          have zE : sg b * E w n t = Bd := by linarith
          have sgle : ∀ s : ℝ, |s| ≤ 2*C*Bd + C*ρ → sg b * s < Bd * Kc := fun s hs => by
            refine lt_of_le_of_lt ((le_abs_self _).trans ?_) (show 2*C*Bd + C*ρ < Bd * Kc by
              rw [hKc]; linarith)
            rw [abs_mul, sgabs, one_mul]; exact hs
          cases w
          · obtain ⟨ξ, hξ, mv⟩ := slope_x (f := fun x => Vs β g t x) (f' := fun x => Vx β g g' t x)
              (fun y hy => Vs_dx d R x11 β ht hy) xm0 xlt xn.2
            have ξm : ξ ∈ Icc 0 x1 := ⟨xm0.trans hξ.1.le, hξ.2.le.trans xn.2⟩
            have ρV : |Vx β g g' t ξ - Vx β g g' t (x n)| ≤ ρ := by
              refine u1 t ht ξ ξm (x n) xn (lt_of_le_of_lt ?_ (Mδ.trans_le (min_le_left _ _)))
              rw [abs_sub_comm, abs_of_pos (sub_pos.2 hξ.2)]; linarith [hξ.1]
            have ρP : |P g t (x (n-1)) - P g t (x n)| ≤ ρ :=
              u3 t ht _ xm1 _ xn (close.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
            have dp : |P g t (x n) - pp V W (n-1) t| ≤ ρ + 2*Bd := by
              have a := err true j
              have c := err false j
              rw [hj] at a c
              have PW : Ws β g t (x (n-1)) = Vs β g t (x (n-1)) + P g t (x (n-1)) := rfl
              have id : P g t (x n) - pp V W (n-1) t
                  = -(P g t (x (n-1)) - P g t (x n)) - (E true (n-1) t - E false (n-1) t) := by
                simp only [hE, if_true, Bool.false_eq_true, if_false, heV, heW, PW, pp]; ring
              rw [id]
              refine (abs_sub _ _).trans ?_
              rw [abs_neg]
              have := abs_sub (E true (n-1) t) (E false (n-1) t)
              linarith
            set p := pp V W (n-1) t with hp
            set s := x n * Vx β g g' t (x n) * (P g t (x n) - p)
              - x n * p * (Vx β g g' t ξ - Vx β g g' t (x n)) with hs
            have eF : F false n t = (n:ℝ) * p * (E false (n-1) t - E false n t) + s := by
              have mv' : Vs β g t (x (n-1)) = Vs β g t (x n) - Vx β g g' t ξ * (1/M) := by
                rw [← gap]; linarith
              simp only [hF, hE, Bool.false_eq_true, if_false, heV, hs, ← hp]
              rw [mv', ← nx]; ring
            have bs : |s| ≤ 2*C*Bd + C*ρ := by
              have a1 : |x n * Vx β g g' t (x n) * (P g t (x n) - p)| ≤ B1 * (ρ + 2*Bd) := by
                rw [abs_mul, abs_mul, abs_of_nonneg xn.1]
                refine mul_le_mul ?_ dp (abs_nonneg _) B10
                exact (mul_le_of_le_one_left (abs_nonneg _) xn1).trans (hB1 t ht _ xn)
              have a2 : |x n * p * (Vx β g g' t ξ - Vx β g g' t (x n))| ≤ g 0 * ρ := by
                rw [abs_mul, abs_mul, abs_of_nonneg xn.1, abs_of_nonneg (pb _ n1).1]
                refine mul_le_mul ?_ ρV (abs_nonneg _) g0.le
                exact (mul_le_of_le_one_left (pb _ n1).1 xn1).trans (pb _ n1).2
              refine (abs_sub _ _).trans ((add_le_add a1 a2).trans ?_)
              have h1 : B1 * ρ + g 0 * ρ ≤ C * ρ := by
                rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) ρ0.le
              have h2 : B1 * (2*Bd) ≤ C * (2*Bd) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
              nlinarith
            have tr : sg b * ((n:ℝ) * p * (E false (n-1) t - E false n t)) ≤ 0 := by
              have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg n) (pb _ n1).1)
                (sgT false zE)
              linarith [show sg b * ((n:ℝ) * p * (E false (n-1) t - E false n t))
                = (n:ℝ) * p * (sg b * (E false (n-1) t - E false n t)) by ring]
            rw [eF, mul_add]
            have := sgle s bs
            linarith
          · obtain ⟨ξ, hξ, mv⟩ := slope_x (f := fun x => Ws β g t x) (f' := fun x => Wx β g g' t x)
              (fun y hy => Ws_dx d R x11 β ht hy) xm0 xlt xn.2
            have ξm : ξ ∈ Icc 0 x1 := ⟨xm0.trans hξ.1.le, hξ.2.le.trans xn.2⟩
            have ρW : |Wx β g g' t ξ - Wx β g g' t (x n)| ≤ ρ := by
              refine u2 t ht ξ ξm (x n) xn (lt_of_le_of_lt ?_
                (Mδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
              rw [abs_sub_comm, abs_of_pos (sub_pos.2 hξ.2)]; linarith [hξ.1]
            have dp : |pp V W n t - P g t (x n)| ≤ 2*Bd := by
              have a := err true i
              have c := err false i
              rw [← hn] at a c
              have PW : Ws β g t (x n) = Vs β g t (x n) + P g t (x n) := rfl
              have id : pp V W n t - P g t (x n) = E true n t - E false n t := by
                simp only [hE, if_true, Bool.false_eq_true, if_false, heV, heW, PW, pp]; ring
              rw [id]; exact (abs_sub _ _).trans (by linarith)
            set p := pp V W n t with hp
            set s := x n * Wx β g g' t (x n) * (P g t (x n) - p)
              - x n * p * (Wx β g g' t ξ - Wx β g g' t (x n))
              - (p + P g t (x n))/2 * (p - P g t (x n)) with hs
            have eF : F true n t = (n:ℝ) * p * (E true (n-1) t - E true n t) + s := by
              have mv' : Ws β g t (x (n-1)) = Ws β g t (x n) - Wx β g g' t ξ * (1/M) := by
                rw [← gap]; linarith
              simp only [hF, hE, if_true, heW, hs, ← hp]
              rw [mv', ← nx]; ring
            have bs : |s| ≤ 2*C*Bd + C*ρ := by
              have a1 : |x n * Wx β g g' t (x n) * (P g t (x n) - p)| ≤ B2 * (2*Bd) := by
                rw [abs_mul, abs_mul, abs_of_nonneg xn.1, abs_sub_comm (P g t (x n))]
                refine mul_le_mul ?_ dp (abs_nonneg _) B20
                exact (mul_le_of_le_one_left (abs_nonneg _) xn1).trans (hB2 t ht _ xn)
              have a2 : |x n * p * (Wx β g g' t ξ - Wx β g g' t (x n))| ≤ g 0 * ρ := by
                rw [abs_mul, abs_mul, abs_of_nonneg xn.1, abs_of_nonneg (pb _ nM).1]
                refine mul_le_mul ?_ ρW (abs_nonneg _) g0.le
                exact (mul_le_of_le_one_left (pb _ nM).1 xn1).trans (pb _ nM).2
              have a3 : |(p + P g t (x n))/2 * (p - P g t (x n))| ≤ g 0 * (2*Bd) := by
                rw [abs_mul]
                refine mul_le_mul ?_ dp (abs_nonneg _) g0.le
                rw [abs_le]
                constructor <;> linarith [(pb _ nM).1, (pb _ nM).2, Pr.1, Pr.2]
              refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add a1 a2)) a3).trans ?_)
              have h1 : g 0 * ρ ≤ C * ρ := mul_le_mul_of_nonneg_right (by linarith) ρ0.le
              have h2 : (B2 + g 0) * (2*Bd) ≤ C * (2*Bd) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
              nlinarith
            have tr : sg b * ((n:ℝ) * p * (E true (n-1) t - E true n t)) ≤ 0 := by
              have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg n) (pb _ nM).1)
                (sgT true zE)
              linarith [show sg b * ((n:ℝ) * p * (E true (n-1) t - E true n t))
                = (n:ℝ) * p * (sg b * (E true (n-1) t - E true n t)) by ring]
            rw [eF, mul_add]
            have := sgle s bs
            linarith
      have : η * (exp (Kc * t) * Kc) = Bd * Kc := by rw [hBd]; ring
      linarith)
  -- conclusion
  have bound : η * exp (Kc * t0) ≤ e := by
    rw [hη, mul_assoc, ← exp_add]
    refine mul_le_of_le_one_right e0.le (exp_le_one_iff.2 ?_)
    have : Kc * t0 ≤ Kc * s0 := mul_le_mul_of_nonneg_left ht0.2 (by linarith)
    linarith
  set i : I := ⟨⟨i0, Nat.lt_succ_iff.2 i0M⟩, i0x⟩ with hi
  have both : ∀ w, |E w i0 t0| ≤ e := fun w => by
    have a : sg true * E w i0 t0 - η * exp (Kc * t0) < 0 := main (true, w, i) t0 ht0
    have c : sg false * E w i0 t0 - η * exp (Kc * t0) < 0 := main (false, w, i) t0 ht0
    simp only [hsg, if_true, Bool.false_eq_true, if_false] at a c
    rw [abs_le]; constructor <;> linarith
  exact ⟨both false, both true⟩

/-- **Lemma 12 (i)** for p_N(t,x) = p_[xM](t) -/
theorem lemma12i_p (d : Data g g') {β : ℝ} (β0 : 0 ≤ β) (s00 : 0 ≤ s0) (x10 : 0 ≤ x1) (x11 : x1 ≤ 1)
    (R : Region g g' s0 x1) {e : ℝ} (e0 : 0 < e) :
    ∀ᶠ M : ℕ in atTop, ∀ V W : ℕ → ℝ → ℝ, Sys β s0 g M V W → ∀ t ∈ Icc 0 s0, ∀ x ∈ Icc 0 x1,
      |pp V W ⌊x * M⌋₊ t - P g t x| ≤ e := by
  obtain ⟨δ, δ0, u⟩ := unif (f := P g) (P_cont d R x11) (show 0 < e/3 by linarith)
  have big : ∀ᶠ M : ℕ in atTop, 1/δ < (M:ℝ) := tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [lemma12i d β0 s00 x10 x11 R (show 0 < e/3 by linarith), big, eventually_gt_atTop 0]
    with M h hM M0 V W sys t ht x hx
  have Mr : (0:ℝ) < M := by exact_mod_cast M0
  have Mδ : 1/(M:ℝ) < δ := by
    rw [div_lt_iff₀ Mr]; rw [div_lt_iff₀ δ0] at hM; linarith
  set i := ⌊x * M⌋₊ with hi
  have a : (i:ℝ) ≤ x * M := Nat.floor_le (mul_nonneg hx.1 Mr.le)
  have b : x * M < i + 1 := Nat.lt_floor_add_one _
  have xi : (i:ℝ)/M ≤ x := (div_le_iff₀ Mr).2 a
  have xI : (i:ℝ)/M ∈ Icc 0 x1 := ⟨by positivity, xi.trans hx.2⟩
  have iM : i ≤ M := by
    have : (i:ℝ) ≤ M := a.trans (mul_le_of_le_one_left Mr.le (hx.2.trans x11))
    exact_mod_cast this
  obtain ⟨eV, eW⟩ := h V W sys i iM xI.2 t ht
  have near : |(i:ℝ)/M - x| < δ := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 xi)]
    refine lt_trans ?_ Mδ
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ Mr]; linarith
  have pu := u t ht _ xI x hx near
  have id : pp V W i t - P g t x = (W i t - Ws β g t ((i:ℝ)/M)) - (V i t - Vs β g t ((i:ℝ)/M))
      + (P g t ((i:ℝ)/M) - P g t x) := by unfold pp Ws; ring
  rw [id]
  refine (abs_add_le _ _).trans ?_
  have := abs_sub (W i t - Ws β g t ((i:ℝ)/M)) (V i t - Vs β g t ((i:ℝ)/M))
  linarith

/-! ### p* is the planner's z of PLAN.lean -/

lemma plan_cost (d : Data g g') : PLAN.Cost g := ⟨gcont d, d.anti, d.pos 1 ⟨zero_le_one, le_rfl⟩⟩

theorem P_eq_zval (d : Data g g') (R : Region g g' s0 x1) (x11 : x1 ≤ 1) {t x : ℝ} (t0 : 0 < t)
    (ts : t ≤ s0) (hx : x ∈ Icc 0 x1) : P g t x = PLAN.zval g t x := by
  have C := plan_cost d
  have ht : t ∈ Icc 0 s0 := ⟨t0.le, ts⟩
  have x1' : x ≤ 1 := hx.2.trans x11
  have m := PLAN.isMin_ymin C t0 hx.1 x1'
  set y := PLAN.ymin g t x with hy
  have y01 : y ∈ Icc (0:ℝ) 1 := ⟨m.1.1, m.1.2.trans x1'⟩
  have e : X g y t = x := by
    rcases hx.1.eq_or_lt with c | c
    · have : y = 0 := le_antisymm (by rw [c]; exact m.1.2) m.1.1
      rw [this, ← c]; simp [X]
    · unfold X; exact (PLAN.isMin_char C t0 c x1' m).2.2.symm
  have yY := Y_unique d R ht hx.1 hx.2 x11 y01 e
  have z : PLAN.zval g t x = PLAN.Pv g t y := by
    unfold PLAN.zval
    rw [if_pos t0, hy]; unfold PLAN.ymin
    rw [PLAN.sx_of ⟨hx.1, x1'⟩]
  rw [z]
  unfold P G PLAN.Pv
  rw [← yY, PLAN.gc_eq y01]

end L12

#print axioms L12.lemma12i
#print axioms L12.lemma12i_p
#print axioms L12.P_eq_zval
