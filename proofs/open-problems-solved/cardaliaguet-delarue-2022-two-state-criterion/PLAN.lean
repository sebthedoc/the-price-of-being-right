/- PLAN.lean: the planner part of MAIN5 (sections 2.2, 2.5, 5.4), group 1: minimisers, order, Lemmas 6, 7,
and the first half of Lemma 8, ending in `PLAN.jump_window`, the planner facts that section 5.7 needs.
Only continuity of g is used. -/
import Mathlib

set_option linter.all false
set_option maxHeartbeats 800000

namespace PLAN

open Set Real Filter MeasureTheory
open scoped Topology NNReal

structure Cost (g : ℝ → ℝ) : Prop where
  cont : ContinuousOn g (Icc 0 1)
  anti : AntitoneOn g (Icc 0 1)
  pos : 0 < g 1

noncomputable def Gi (g : ℝ → ℝ) (y : ℝ) : ℝ := ∫ z in (0:ℝ)..y, g z
/-- the function minimised in section 2.2 -/
noncomputable def Fy (g : ℝ → ℝ) (t x y : ℝ) : ℝ := Gi g y + 2*(sqrt x - sqrt y)^2/t
def IsMin (g : ℝ → ℝ) (t x y : ℝ) : Prop := y ∈ Icc 0 x ∧ ∀ y' ∈ Icc 0 x, Fy g t x y ≤ Fy g t x y'

/-- g with its argument clamped to [0,1] -/
noncomputable def gc (g : ℝ → ℝ) (y : ℝ) : ℝ := g (max 0 (min y 1))
noncomputable def Gc (g : ℝ → ℝ) (y : ℝ) : ℝ := ∫ z in (0:ℝ)..y, gc g z
/-- the same in the square root variables s = sqrt x, r = sqrt y -/
noncomputable def Act (g : ℝ → ℝ) (t s r : ℝ) : ℝ := Gc g (r^2) + 2*(s - r)^2/t
noncomputable def chi (g : ℝ → ℝ) (t r : ℝ) : ℝ := r * (1 + t * gc g (r^2)/2)
def Mn (g : ℝ → ℝ) (t s r : ℝ) : Prop := r ∈ Icc (0:ℝ) 1 ∧ ∀ q ∈ Icc (0:ℝ) 1, Act g t s r ≤ Act g t s q
noncomputable def rmin (g : ℝ → ℝ) (t s : ℝ) : ℝ := sInf {r | Mn g t s r}
noncomputable def rmax (g : ℝ → ℝ) (t s : ℝ) : ℝ := sSup {r | Mn g t s r}

variable {g : ℝ → ℝ}

/-! ## 1. The clamped cost -/

lemma clamp_mem (y : ℝ) : max 0 (min y 1) ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma clamp_id {y : ℝ} (h : y ∈ Icc (0:ℝ) 1) : max 0 (min y 1) = y := by
  rw [min_eq_left h.2, max_eq_right h.1]

lemma gc_eq {y : ℝ} (h : y ∈ Icc (0:ℝ) 1) : gc g y = g y := by rw [gc, clamp_id h]

section cost
variable (C : Cost g)
include C

lemma gc_cont : Continuous (gc g) :=
  C.cont.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) clamp_mem

lemma gc_anti : Antitone (gc g) := fun a b h =>
  C.anti (clamp_mem a) (clamp_mem b) (max_le_max le_rfl (min_le_min h le_rfl))

lemma gc_pos (y : ℝ) : 0 < gc g y :=
  C.pos.trans_le (C.anti (clamp_mem y) ⟨zero_le_one, le_rfl⟩ (clamp_mem y).2)

lemma gc_le (y : ℝ) : gc g y ≤ g 0 := C.anti ⟨le_rfl, zero_le_one⟩ (clamp_mem y) (clamp_mem y).1

lemma v_pos : 0 < g 0 := (gc_pos C 0).trans_le (gc_le C 0)

lemma Gc_der (y : ℝ) : HasDerivAt (Gc g) (gc g y) y := (gc_cont C).integral_hasStrictDerivAt 0 y |>.hasDerivAt

lemma Gc_cont : Continuous (Gc g) := continuous_iff_continuousAt.2 fun y => (Gc_der C y).continuousAt

omit C in
lemma Gc_eq {y : ℝ} (h : y ∈ Icc (0:ℝ) 1) : Gc g y = Gi g y := by
  refine intervalIntegral.integral_congr fun z hz => ?_
  rw [Set.uIcc_of_le h.1] at hz
  exact gc_eq ⟨hz.1, hz.2.trans h.2⟩

/-! ## 2. Minimisers -/

lemma Act_der (t s r : ℝ) (t0 : t ≠ 0) : HasDerivAt (Act g t s) (4/t * (chi g t r - s)) r := by
  have h1 : HasDerivAt (fun r => Gc g (r^2)) (gc g (r^2) * (2*r)) r := by
    have h := (Gc_der C (r^2)).comp r (hasDerivAt_pow 2 r)
    simpa [Function.comp_def] using h
  have h2 : HasDerivAt (fun r => 2*(s - r)^2/t) (2*(2*(s-r)*(-1))/t) r := by
    have h := ((((hasDerivAt_id r).const_sub s).pow 2).const_mul 2).div_const t
    refine h.congr_deriv ?_
    simp
  refine (h1.add h2).congr_deriv ?_
  unfold chi; field_simp; ring

lemma chi_cont (t : ℝ) : Continuous (chi g t) :=
  continuous_id.mul (continuous_const.add ((continuous_const.mul
    ((gc_cont C).comp (continuous_pow 2))).div_const _))

lemma chi_ge {t r : ℝ} (t0 : 0 ≤ t) (r0 : 0 ≤ r) : r ≤ chi g t r :=
  le_mul_of_one_le_right r0 (by have := mul_nonneg t0 (gc_pos C (r^2)).le; linarith)

lemma Act_cont {t : ℝ} (t0 : t ≠ 0) (s : ℝ) : Continuous (Act g t s) :=
  continuous_iff_continuousAt.2 fun r => (Act_der C t s r t0).continuousAt

lemma mn_ex {t : ℝ} (t0 : 0 < t) (s : ℝ) : ∃ r, Mn g t s r := by
  obtain ⟨r, hr, m⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one' ℝ))
    (Act_cont C t0.ne' s).continuousOn
  exact ⟨r, hr, fun q hq => m hq⟩

/-- Act increases where chi > s, decreases where chi < s -/
lemma Act_mono {t s a b : ℝ} (t0 : 0 < t) (h : ∀ r ∈ Ioo a b, s < chi g t r) :
    StrictMonoOn (Act g t s) (Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) (Act_cont C t0.ne' s).continuousOn fun r hr => ?_
  rw [interior_Icc] at hr
  rw [(Act_der C t s r t0.ne').deriv]
  exact mul_pos (div_pos four_pos t0) (sub_pos.2 (h r hr))

lemma Act_anti {t s a b : ℝ} (t0 : 0 < t) (h : ∀ r ∈ Ioo a b, chi g t r < s) :
    StrictAntiOn (Act g t s) (Icc a b) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc a b) (Act_cont C t0.ne' s).continuousOn fun r hr => ?_
  rw [interior_Icc] at hr
  rw [(Act_der C t s r t0.ne').deriv]
  exact mul_neg_of_pos_of_neg (div_pos four_pos t0) (sub_neg.2 (h r hr))

lemma mn_le {t s r : ℝ} (t0 : 0 < t) (s0 : 0 ≤ s) (h : Mn g t s r) : r ≤ s := by
  by_contra c
  push Not at c
  have m := Act_mono C (a := s) (b := r) (s := s) t0 fun q hq =>
    hq.1.trans_le (chi_ge C t0.le (s0.trans hq.1.le))
  have := m ⟨le_rfl, c.le⟩ ⟨c.le, le_rfl⟩ c
  exact absurd (h.2 s ⟨s0, c.le.trans h.1.2⟩) (not_le.2 this)

lemma mn_zero {t r : ℝ} (t0 : 0 < t) (h : Mn g t 0 r) : r = 0 :=
  le_antisymm (mn_le C t0 le_rfl h) h.1.1

/-- interior minimisers and the characteristic equation -/
lemma mn_int {t s r : ℝ} (t0 : 0 < t) (s0 : 0 < s) (s1 : s ≤ 1) (h : Mn g t s r) :
    0 < r ∧ r < s ∧ chi g t r = s := by
  have le := mn_le C t0 s0.le h
  have rpos : 0 < r := by
    refine lt_of_le_of_ne h.1.1 fun e => ?_
    have e0 : chi g t 0 = 0 := by simp [chi]
    have : ∀ᶠ q in 𝓝 (0:ℝ), chi g t q < s :=
      (chi_cont C t).continuousAt.eventually_lt_const (by rw [e0]; exact s0)
    obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 this
    set d := min (δ/2) 1 with hd
    have d0 : 0 < d := lt_min (half_pos δ0) one_pos
    have an := Act_anti C (a := 0) (b := d) (s := s) t0 fun q hq => hδ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hq.1]
      exact hq.2.trans_le ((min_le_left _ _).trans (by linarith)))
    have := an ⟨le_rfl, d0.le⟩ ⟨d0.le, le_rfl⟩ d0
    rw [e] at this
    exact absurd (h.2 d ⟨d0.le, min_le_right _ _⟩) (not_le.2 this)
  have rlt : r < s := by
    refine lt_of_le_of_ne le fun e => ?_
    have cs : s < chi g t s := by
      unfold chi
      have : 0 < s * (t * gc g (s^2)/2) := mul_pos s0 (div_pos (mul_pos t0 (gc_pos C _)) two_pos)
      nlinarith
    have : ∀ᶠ q in 𝓝 s, s < chi g t q := (chi_cont C t).continuousAt.eventually_const_lt cs
    obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 this
    set d := max (s - δ/2) 0 with hd
    have ds : d < s := max_lt (by linarith) s0
    have mo := Act_mono C (a := d) (b := s) (s := s) t0 fun q hq => hδ (by
      have h1 : s - δ/2 < q := lt_of_le_of_lt (le_max_left _ _) hq.1
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [hq.2])]; linarith)
    have := mo ⟨le_rfl, ds.le⟩ ⟨ds.le, le_rfl⟩ ds
    rw [e] at h
    exact absurd (h.2 d ⟨le_max_right _ _, ds.le.trans s1⟩) (not_le.2 this)
  refine ⟨rpos, rlt, ?_⟩
  have loc : IsLocalMin (Act g t s) r := by
    filter_upwards [Ioo_mem_nhds rpos (rlt.trans_le s1)] with q hq
    exact h.2 q ⟨hq.1.le, hq.2.le⟩
  have := loc.hasDerivAt_eq_zero (Act_der C t s r t0.ne')
  have h4 : (4:ℝ)/t ≠ 0 := (div_pos four_pos t0).ne'
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h4)

/-- **Order**: a larger share has only larger minimisers -/
lemma mn_order {t s1 s2 r1 r2 : ℝ} (t0 : 0 < t) (a0 : 0 ≤ s1) (lt : s1 < s2) (s2le : s2 ≤ 1)
    (h1 : Mn g t s1 r1) (h2 : Mn g t s2 r2) : r1 < r2 := by
  have s20 : 0 < s2 := a0.trans_lt lt
  obtain ⟨p2, _, c2⟩ := mn_int C t0 s20 s2le h2
  rcases eq_or_lt_of_le a0 with e | s10
  · rw [← e] at h1
    rw [mn_zero C t0 h1]; exact p2
  have c1 := (mn_int C t0 s10 (lt.le.trans s2le) h1).2.2
  have a := h1.2 r2 h2.1
  have b := h2.2 r1 h1.1
  unfold Act at a b
  have key : (s1 - r1)^2 + (s2 - r2)^2 ≤ (s1 - r2)^2 + (s2 - r1)^2 := by
    have : 2*(s1 - r1)^2/t + 2*(s2 - r2)^2/t ≤ 2*(s1 - r2)^2/t + 2*(s2 - r1)^2/t := by linarith
    rw [← add_div, ← add_div, div_le_div_iff_of_pos_right t0] at this
    linarith
  have le : r1 ≤ r2 := by
    by_contra c
    push Not at c
    nlinarith [mul_pos (sub_pos.2 lt) (sub_pos.2 c)]
  refine lt_of_le_of_ne le fun e => ?_
  rw [e, c2] at c1
  exact lt.ne c1.symm

/-! ## 3. Extreme minimisers and limits -/

lemma mn_closed_set {t : ℝ} (t0 : 0 < t) (s : ℝ) : IsCompact {r | Mn g t s r} := by
  have e : {r | Mn g t s r} = Icc (0:ℝ) 1 ∩ ⋂ q ∈ Icc (0:ℝ) 1, {r | Act g t s r ≤ Act g t s q} := by
    ext r; simp [Mn]
  rw [e]
  exact isCompact_Icc.inter_right (isClosed_biInter fun q _ => isClosed_le (Act_cont C t0.ne' s) continuous_const)

lemma rmin_mn {t : ℝ} (t0 : 0 < t) (s : ℝ) : Mn g t s (rmin g t s) :=
  (mn_closed_set C t0 s).sInf_mem (mn_ex C t0 s)

lemma rmax_mn {t : ℝ} (t0 : 0 < t) (s : ℝ) : Mn g t s (rmax g t s) :=
  (mn_closed_set C t0 s).sSup_mem (mn_ex C t0 s)

lemma rmin_le {t : ℝ} (t0 : 0 < t) {s r : ℝ} (h : Mn g t s r) : rmin g t s ≤ r :=
  csInf_le (mn_closed_set C t0 s).bddBelow h

lemma le_rmax {t : ℝ} (t0 : 0 < t) {s r : ℝ} (h : Mn g t s r) : r ≤ rmax g t s :=
  le_csSup (mn_closed_set C t0 s).bddAbove h

/-- **closed graph** -/
lemma mn_closed {ι : Type*} {l : Filter ι} [l.NeBot] {T S R : ι → ℝ} {t s r : ℝ} (t0 : 0 < t)
    (hT : Tendsto T l (𝓝 t)) (hS : Tendsto S l (𝓝 s)) (hR : Tendsto R l (𝓝 r))
    (h : ∀ᶠ i in l, Mn g (T i) (S i) (R i)) : Mn g t s r := by
  have r01 : r ∈ Icc (0:ℝ) 1 := isClosed_Icc.mem_of_tendsto hR (h.mono fun i hi => hi.1)
  refine ⟨r01, fun q hq => ?_⟩
  have G := Gc_cont C
  have lim : ∀ (R : ι → ℝ) (r : ℝ), Tendsto R l (𝓝 r) →
      Tendsto (fun i => Act g (T i) (S i) (R i)) l (𝓝 (Act g t s r)) := fun R r hR => by
    unfold Act
    exact ((G.tendsto _).comp (hR.pow 2)).add ((((hS.sub hR).pow 2).const_mul 2).div hT t0.ne')
  exact le_of_tendsto_of_tendsto (lim R r hR) (lim _ q tendsto_const_nhds) (h.mono fun i hi => hi.2 q hq)

/-- limits of minimisers from below and from above -/
lemma lim_below {t S : ℝ} (t0 : 0 < t) (S0 : 0 < S) (S1 : S ≤ 1) :
    Tendsto (rmin g t) (𝓝[<] S) (𝓝 (rmin g t S)) := by
  have ev : ∀ᶠ s in 𝓝[<] S, s ∈ Ioo 0 S := Ioo_mem_nhdsLT S0
  refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun s => (rmin_mn C t0 s).1) fun r _ hr => ?_
  obtain ⟨U, Ul, hU⟩ := mapClusterPt_iff_ultrafilter.1 hr
  have m : Mn g t S r := mn_closed C t0 tendsto_const_nhds
    ((tendsto_id'.2 (Ul.trans nhdsWithin_le_nhds))) hU (Eventually.of_forall fun s => rmin_mn C t0 s)
  refine le_antisymm (le_of_tendsto hU (Ul (ev.mono fun s hs => ?_))) (rmin_le C t0 m)
  exact (mn_order C t0 hs.1.le hs.2 S1 (rmin_mn C t0 s) (rmin_mn C t0 S)).le

lemma lim_above {t S : ℝ} (t0 : 0 < t) (S0 : 0 ≤ S) (S1 : S < 1) (f : ℝ → ℝ)
    (hf : ∀ s, Mn g t s (f s)) : Tendsto f (𝓝[>] S) (𝓝 (rmax g t S)) := by
  have ev : ∀ᶠ s in 𝓝[>] S, s ∈ Ioo S 1 := Ioo_mem_nhdsGT S1
  refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun s => (hf s).1) fun r _ hr => ?_
  obtain ⟨U, Ul, hU⟩ := mapClusterPt_iff_ultrafilter.1 hr
  have m : Mn g t S r := mn_closed C t0 tendsto_const_nhds
    ((tendsto_id'.2 (Ul.trans nhdsWithin_le_nhds))) hU (Eventually.of_forall fun s => hf s)
  refine le_antisymm (le_rmax C t0 m) (ge_of_tendsto hU (Ul (ev.mono fun s hs => ?_)))
  exact (mn_order C t0 S0 hs.1 hs.2.le (rmax_mn C t0 S) (hf s)).le

/-! ## 4. Lemma 6 -/

/-- **Lemma 6**: a minimiser at time t2 is the only minimiser at every earlier time on its characteristic -/
lemma lemma6 {t t2 s r q : ℝ} (t0 : 0 < t) (tt : t < t2) (s0 : 0 < s) (s1 : s ≤ 1) (h : Mn g t2 s r)
    (hq : Mn g t (r + t/t2 * (s - r)) q) : q = r := by
  have t20 : 0 < t2 := t0.trans tt
  obtain ⟨rp, rs, _⟩ := mn_int C t20 s0 s1 h
  by_contra ne
  set s' := r + t/t2 * (s - r) with hs'
  have le := hq.2 r h.1
  have min := h.2 q hq.1
  unfold Act at le min
  set b := (s - r)/t2 with hb
  set w := (s' - q)/t with hw
  have e1 : s - q = t*w + (t2 - t)*b := by rw [hw, hb, hs']; field_simp; ring
  have e2 : s - r = t2*b := by rw [hb]; field_simp
  have e3 : s' - r = t*b := by rw [hs', hb]; field_simp; ring
  have e4 : s' - q = t*w := by rw [hw]; field_simp
  have wb : w ≠ b := fun c => ne (by rw [c] at e4; linarith)
  have d : 0 < t2 - t := sub_pos.2 tt
  have strict : 2*(s - q)^2/t2 < 2*(s' - q)^2/t + 2*(t2 - t)*b^2 := by
    have a1 : 2*(s' - q)^2/t = 2*t*w^2 := by rw [e4]; field_simp
    rw [a1, e1, div_lt_iff₀ t20]
    have : 0 < t*(t2 - t)*(w - b)^2 := mul_pos (mul_pos t0 d) (by
      have := sub_ne_zero.2 wb
      positivity)
    nlinarith
  have same : 2*(s - r)^2/t2 = 2*(s' - r)^2/t + 2*(t2 - t)*b^2 := by
    rw [e2, e3]; field_simp; ring
  linarith

/-! ## 5. Lemma 7: the curve through a given label -/

/-- s is a point where r0 lies between the extreme minimisers -/
def Mid (g : ℝ → ℝ) (t r0 s : ℝ) : Prop := s ∈ Icc (0:ℝ) 1 ∧ rmin g t s ≤ r0 ∧ r0 ≤ rmax g t s

lemma rmin_le_rmax {t : ℝ} (t0 : 0 < t) (s : ℝ) : rmin g t s ≤ rmax g t s := rmin_le C t0 (rmax_mn C t0 s)

lemma mid_unique {t r0 s1 s2 : ℝ} (t0 : 0 < t) (h1 : Mid g t r0 s1) (h2 : Mid g t r0 s2) : s1 = s2 := by
  have key : ∀ a b, Mid g t r0 a → Mid g t r0 b → ¬ a < b := by
    intro a b ha hb c
    have := mn_order C t0 ha.1.1 c hb.1.2 (rmax_mn C t0 a) (rmin_mn C t0 b)
    linarith [ha.2.2, hb.2.1]
  exact le_antisymm (not_lt.1 (key _ _ h2 h1)) (not_lt.1 (key _ _ h1 h2))

lemma mid_exists {t r0 b : ℝ} (t0 : 0 < t) (r00 : 0 < r0) (b0 : 0 ≤ b) (b1 : b ≤ 1) (hb : r0 ≤ rmax g t b) :
    ∃ s ≤ b, Mid g t r0 s := by
  set A := {s | s ∈ Icc (0:ℝ) 1 ∧ rmax g t s < r0} with hA
  have zA : (0:ℝ) ∈ A := ⟨⟨le_rfl, zero_le_one⟩, by rw [mn_zero C t0 (rmax_mn C t0 0)]; exact r00⟩
  have down : ∀ a c, c ∈ A → 0 ≤ a → a < c → a ∈ A := fun a c hc a0 ac =>
    ⟨⟨a0, ac.le.trans hc.1.2⟩, (mn_order C t0 a0 ac hc.1.2 (rmax_mn C t0 a) (rmin_mn C t0 c)).trans_le
      ((rmin_le_rmax C t0 c).trans hc.2.le)⟩
  have bnA : b ∉ A := fun h => absurd h.2 (not_lt.2 hb)
  have ub : ∀ a ∈ A, a ≤ b := fun a ha => by
    by_contra c
    push Not at c
    exact bnA (down b a ha b0 c)
  have bdd : BddAbove A := ⟨b, ub⟩
  set S := sSup A with hS
  have S0 : 0 ≤ S := le_csSup bdd zA
  have Sb : S ≤ b := csSup_le ⟨0, zA⟩ ub
  have S1 : S ≤ 1 := Sb.trans b1
  refine ⟨S, Sb, ⟨S0, S1⟩, ?_, ?_⟩
  · rcases eq_or_lt_of_le S0 with e | Sp
    · rw [← e, mn_zero C t0 (rmin_mn C t0 0)]; exact r00.le
    refine le_of_tendsto (lim_below C t0 Sp S1) ?_
    filter_upwards [Ioo_mem_nhdsLT Sp] with s hs
    obtain ⟨a, ha, sa⟩ := exists_lt_of_lt_csSup ⟨0, zA⟩ hs.2
    have sA := down s a ha hs.1.le sa
    exact (rmin_le_rmax C t0 s).trans sA.2.le
  · by_contra c
    push Not at c
    have SA : S ∈ A := ⟨⟨S0, S1⟩, c⟩
    have Sltb : S < b := lt_of_le_of_ne Sb fun e => bnA (e ▸ SA)
    have Sl1 : S < 1 := Sltb.trans_le b1
    have lim := lim_above C t0 S0 Sl1 (rmax g t) (rmax_mn C t0)
    obtain ⟨s, hs1, hs2⟩ := ((lim.eventually_lt_const c).and (Ioo_mem_nhdsGT Sl1)).exists
    have sA : s ∈ A := ⟨⟨S0.trans hs2.1.le, hs2.2.le⟩, hs1⟩
    exact absurd (le_csSup bdd sA) (not_le.2 hs2.1)

/-- existence of the curve point after t0, at least while S0 + (t - t0) v/2 <= 1 -/
lemma mid_later {t0 t r0 S0 : ℝ} (a0 : 0 < t0) (tt : t0 ≤ t) (r00 : 0 < r0) (S00 : 0 < S0)
    (h0 : Mid g t0 r0 S0) (b1 : S0 + (t - t0) * g 0/2 ≤ 1) :
    ∃ s ≤ S0 + (t - t0) * g 0/2, Mid g t r0 s := by
  have v0 := v_pos C
  have t0' : 0 < t := a0.trans_le tt
  rcases eq_or_lt_of_le tt with e | tt'
  · subst e
    exact ⟨S0, by simp, h0⟩
  set b := S0 + (t - t0) * g 0/2 with hb
  have bS : S0 ≤ b := by
    have := mul_nonneg (sub_nonneg.2 tt) v0.le; rw [hb]; linarith
  have bp : 0 < b := S00.trans_le bS
  refine mid_exists C t0' r00 bp.le b1 ?_
  by_contra c
  push Not at c
  set r := rmax g t b with hr
  have m := rmax_mn C t0' b
  rw [← hr] at m
  obtain ⟨rp, rb, ce⟩ := mn_int C t0' bp b1 m
  set q := r + t0/t * (b - r) with hq
  have qe : q = chi g t0 r := by
    rw [hq, ← ce]; unfold chi; field_simp; ring
  have qp : 0 < q := by rw [qe]; exact rp.trans_le (chi_ge C a0.le rp.le)
  have qlt : q < S0 := by
    by_contra d
    push Not at d
    have only : ∀ p, Mn g t0 q p → p = r := fun p hp => lemma6 C a0 tt' bp b1 m hp
    have m1 := only _ (rmin_mn C a0 q)
    rcases eq_or_lt_of_le d with e | lt
    · have m2 := only _ (rmax_mn C a0 q)
      rw [← e] at m2
      linarith [h0.2.2]
    · have q1 : q ≤ 1 := by
        have : t0/t * (b - r) ≤ b - r :=
          mul_le_of_le_one_left (sub_nonneg.2 rb.le) ((div_le_one t0').2 tt)
        rw [hq]; linarith
      have := mn_order C a0 S00.le lt q1 (rmax_mn C a0 S0) (rmin_mn C a0 q)
      rw [m1] at this
      linarith [h0.2.2]
  have diff : b - q ≤ (t - t0) * g 0/2 := by
    have e : b - q = (t - t0) * (r * gc g (r^2))/2 := by
      rw [qe, ← ce]; unfold chi; ring
    rw [e]
    have : r * gc g (r^2) ≤ g 0 := by
      have := mul_le_mul m.1.2 (gc_le C (r^2)) (gc_pos C (r^2)).le zero_le_one
      linarith
    have := mul_le_mul_of_nonneg_left this (sub_nonneg.2 tt)
    linarith
  linarith

/-- the two comparisons along the curve -/
lemma curve_step {t t' r0 p S : ℝ} (t0 : 0 < t) (tt : t < t') (r00 : 0 < r0) (h : Mid g t r0 S)
    (h' : Mid g t' r0 p) :
    p - S ≤ (t' - t) * (rmin g t' p * gc g ((rmin g t' p)^2))/2 ∧
    (t' - t) * (rmax g t' p * gc g ((rmax g t' p)^2))/2 ≤ p - S ∧ 0 < p := by
  have t0' : 0 < t' := t0.trans tt
  have pp : 0 < p := by
    refine lt_of_le_of_ne h'.1.1 fun e => ?_
    have := h'.2.2
    rw [← e, mn_zero C t0' (rmax_mn C t0' 0)] at this
    linarith
  have one : ∀ r, Mn g t' p r → p - (t' - t) * (r * gc g (r^2))/2 = r + t/t' * (p - r) ∧
      (∀ q, Mn g t (r + t/t' * (p - r)) q → q = r) ∧ 0 ≤ r + t/t' * (p - r) ∧ r + t/t' * (p - r) ≤ 1 := by
    intro r m
    obtain ⟨rp, rs, ce⟩ := mn_int C t0' pp h'.1.2 m
    have le1 : t/t' * (p - r) ≤ p - r := mul_le_of_le_one_left (sub_nonneg.2 rs.le) ((div_le_one t0').2 tt.le)
    have nn : 0 ≤ t/t' * (p - r) := mul_nonneg (div_nonneg t0.le t0'.le) (sub_nonneg.2 rs.le)
    refine ⟨?_, fun q hq => lemma6 C t0 tt pp h'.1.2 m hq, by linarith, by linarith [h'.1.2]⟩
    rw [← ce]; unfold chi; field_simp; ring
  refine ⟨?_, ?_, pp⟩
  · obtain ⟨e, only, q0, q1⟩ := one _ (rmin_mn C t0' p)
    set r := rmin g t' p with hr
    have : r + t/t' * (p - r) ≤ S := by
      by_contra c
      push Not at c
      have := mn_order C t0 h.1.1 c q1 (rmax_mn C t0 S) (rmin_mn C t0 _)
      rw [only _ (rmin_mn C t0 _)] at this
      linarith [h.2.2, h'.2.1]
    linarith
  · obtain ⟨e, only, q0, q1⟩ := one _ (rmax_mn C t0' p)
    set r := rmax g t' p with hr
    have : S ≤ r + t/t' * (p - r) := by
      by_contra c
      push Not at c
      have := mn_order C t0 q0 c h.1.2 (rmax_mn C t0 _) (rmin_mn C t0 S)
      rw [only _ (rmax_mn C t0 _)] at this
      linarith [h.2.1, h'.2.2]
    linarith

/-- **Lemma 7**: the curve S (= sqrt sigma) through a label r0 at (t0,x0) -/
theorem lemma7 {t0 r0 S0 : ℝ} (a0 : 0 < t0) (r00 : 0 < r0) (S00 : 0 < S0) (S01 : S0 < 1) (h0 : Mid g t0 r0 S0) :
    ∃ S : ℝ → ℝ, S t0 = S0 ∧ (∀ t ∈ Icc t0 (t0 + (1 - S0)/g 0), Mid g t r0 (S t) ∧ S t ≤ (1 + S0)/2) ∧
      ∀ t ∈ Icc t0 (t0 + (1 - S0)/g 0), ∀ t' ∈ Icc t0 (t0 + (1 - S0)/g 0), t ≤ t' →
        0 ≤ S t' - S t ∧ S t' - S t ≤ (t' - t) * g 0/2 := by
  have v0 := v_pos C
  have bnd : ∀ t ∈ Icc t0 (t0 + (1 - S0)/g 0), S0 + (t - t0) * g 0/2 ≤ (1 + S0)/2 := fun t ht => by
    have : t - t0 ≤ (1 - S0)/g 0 := by linarith [ht.2]
    have := (le_div_iff₀ v0).1 this
    linarith
  have ex : ∀ t, ∃ s, t ∈ Icc t0 (t0 + (1 - S0)/g 0) → Mid g t r0 s ∧ s ≤ (1 + S0)/2 := fun t => by
    by_cases ht : t ∈ Icc t0 (t0 + (1 - S0)/g 0)
    · obtain ⟨s, sb, m⟩ := mid_later C a0 ht.1 r00 S00 h0 ((bnd t ht).trans (by linarith))
      exact ⟨s, fun _ => ⟨m, sb.trans (bnd t ht)⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose S hS using ex
  have mem0 : t0 ∈ Icc t0 (t0 + (1 - S0)/g 0) := ⟨le_rfl, le_add_of_nonneg_right (div_nonneg (by linarith) v0.le)⟩
  refine ⟨S, mid_unique C a0 (hS t0 mem0).1 h0, hS, fun t ht t' ht' le => ?_⟩
  rcases eq_or_lt_of_le le with e | lt
  · subst e; simp
  have tp : 0 < t := a0.trans_le ht.1
  obtain ⟨u, l, pp⟩ := curve_step C tp lt r00 (hS t ht).1 (hS t' ht').1
  have tp' : 0 < t' := tp.trans lt
  have d : 0 ≤ t' - t := by linarith
  constructor
  · refine le_trans ?_ l
    have := mul_nonneg d (mul_nonneg (rmax_mn C tp' (S t')).1.1 (gc_pos C ((rmax g t' (S t'))^2)).le)
    linarith
  · refine u.trans ?_
    have h1 : rmin g t' (S t') * gc g ((rmin g t' (S t'))^2) ≤ g 0 := by
      have m := rmin_mn C tp' (S t')
      have := mul_le_mul m.1.2 (gc_le C ((rmin g t' (S t'))^2)) (gc_pos C _).le zero_le_one
      linarith
    have := mul_le_mul_of_nonneg_left h1 d
    linarith

/-- two curves from two labels which are both minimisers at (t0,S0) coincide -/
lemma curves_eq {t0 t r1 r2 S0 s1 s2 : ℝ} (a0 : 0 < t0) (tt : t0 ≤ t) (r10 : 0 < r1) (r12 : r1 < r2)
    (h1 : Mid g t0 r1 S0) (h2 : Mid g t0 r2 S0) (m1 : Mid g t r1 s1) (m2 : Mid g t r2 s2) : s1 = s2 := by
  have tp : 0 < t := a0.trans_le tt
  rcases eq_or_lt_of_le tt with e | lt
  · subst e
    rw [mid_unique C a0 m1 h1, mid_unique C a0 m2 h2]
  have le : s1 ≤ s2 := by
    by_contra c
    push Not at c
    have := mn_order C tp m2.1.1 c m1.1.2 (rmax_mn C tp s2) (rmin_mn C tp s1)
    linarith [m2.2.2, m1.2.1]
  refine le_antisymm le (not_lt.1 fun c => ?_)
  obtain ⟨u2, _, p2⟩ := curve_step C a0 lt (r10.trans r12) h2 m2
  obtain ⟨_, l1, p1⟩ := curve_step C a0 lt r10 h1 m1
  set a := rmin g t s2 with ha
  set b := rmax g t s1 with hb
  have ord : b < a := mn_order C tp m1.1.1 c m2.1.2 (rmax_mn C tp s1) (rmin_mn C tp s2)
  have ea := (mn_int C tp p2 m2.1.2 (rmin_mn C tp s2)).2.2
  have eb := (mn_int C tp p1 m1.1.2 (rmax_mn C tp s1)).2.2
  rw [← ha] at ea
  rw [← hb] at eb
  unfold chi at ea eb
  have d : 0 < t - t0 := sub_pos.2 lt
  have key : (s2 - s1) * t ≤ (t - t0) * ((s2 - s1) - (a - b)) := by
    have h : s2 - s1 ≤ (t - t0) * (a * gc g (a^2))/2 - (t - t0) * (b * gc g (b^2))/2 := by linarith
    have e : ((t - t0) * (a * gc g (a^2))/2 - (t - t0) * (b * gc g (b^2))/2) * t
        = (t - t0) * ((s2 - s1) - (a - b)) := by
      rw [← ea, ← eb]; ring
    rw [← e]
    exact mul_le_mul_of_nonneg_right h tp.le
  have : 0 < (s2 - s1) * t0 := mul_pos (sub_pos.2 c) a0
  have : 0 < (t - t0) * (a - b) := mul_pos d (sub_pos.2 ord)
  nlinarith

/-! ## 6. The planner's z -/

end cost

noncomputable def sx (x : ℝ) : ℝ := sqrt (max 0 (min x 1))
noncomputable def Pv (g : ℝ → ℝ) (t y : ℝ) : ℝ := gc g y/(1 + t * gc g y/2)
/-- the planner's z = du/dx, taken at the least minimiser; 0 for t <= 0 -/
noncomputable def zval (g : ℝ → ℝ) (t x : ℝ) : ℝ := if 0 < t then Pv g t ((rmin g t (sx x))^2) else 0

lemma sx_mem (x : ℝ) : sx x ∈ Icc (0:ℝ) 1 := ⟨sqrt_nonneg _, by
  unfold sx
  calc sqrt (max 0 (min x 1)) ≤ sqrt 1 := sqrt_le_sqrt (clamp_mem x).2
    _ = 1 := sqrt_one⟩

lemma sx_cont : Continuous sx := continuous_sqrt.comp (continuous_const.max (continuous_id.min continuous_const))

lemma sx_of {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : sx x = sqrt x := by rw [sx, clamp_id h]

section cost2
variable (C : Cost g)
include C

lemma Pv_range {t : ℝ} (t0 : 0 ≤ t) (y : ℝ) : 0 < Pv g t y ∧ Pv g t y ≤ g 0 := by
  have p := gc_pos C y
  have d : 1 ≤ 1 + t * gc g y/2 := by have := mul_nonneg t0 p.le; linarith
  exact ⟨div_pos p (by linarith), (div_le_self p.le d).trans (gc_le C y)⟩

lemma zval_bd (t x : ℝ) : |zval g t x| ≤ g 0 := by
  unfold zval
  split
  · rename_i h
    obtain ⟨a, b⟩ := Pv_range C h.le ((rmin g t (sx x))^2)
    rw [abs_of_pos a]; exact b
  · rw [abs_zero]; exact (v_pos C).le

/-- the least minimiser is lower semicontinuous -/
lemma rmin_lsc {τ : ℝ} (τ0 : 0 < τ) : LowerSemicontinuous (fun q : ℝ × ℝ => rmin g (max q.1 τ) (sx q.2)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  refine IsSeqClosed.isClosed fun u q hu uq => ?_
  have tp : ∀ q : ℝ × ℝ, 0 < max q.1 τ := fun q => τ0.trans_le (le_max_right _ _)
  obtain ⟨r, _, φ, φm, hr⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n => rmin g (max (u n).1 τ) (sx (u n).2)) fun n => (rmin_mn C (tp _) _).1
  have uq' := uq.comp φm.tendsto_atTop
  have m : Mn g (max q.1 τ) (sx q.2) r :=
    mn_closed C (l := atTop) (tp q) (((continuous_fst.max continuous_const).tendsto q).comp uq')
      (((sx_cont.comp continuous_snd).tendsto q).comp uq') hr
      (Eventually.of_forall fun n => rmin_mn C (tp _) _)
  refine (rmin_le C (tp q) m).trans (le_of_tendsto' hr fun n => ?_)
  exact hu (φ n)

lemma zval_meas : Measurable (Function.uncurry (zval g)) := by
  set τ : ℕ → ℝ := fun n => 1/((n:ℝ)+1) with hτ
  have τ0 : ∀ n, 0 < τ n := fun n => by positivity
  set Z : ℕ → ℝ × ℝ → ℝ := fun n q =>
    if 0 < q.1 then Pv g (max q.1 (τ n)) ((rmin g (max q.1 (τ n)) (sx q.2))^2) else 0 with hZ
  have Zm : ∀ n, Measurable (Z n) := fun n => by
    have r := (rmin_lsc C (τ0 n)).measurable
    have G : Measurable fun q : ℝ × ℝ => gc g ((rmin g (max q.1 (τ n)) (sx q.2))^2) :=
      (gc_cont C).measurable.comp (r.pow_const 2)
    have m : Measurable fun q : ℝ × ℝ => max q.1 (τ n) := measurable_fst.max measurable_const
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      (G.div (measurable_const.add ((m.mul G).div_const _))) measurable_const
  refine measurable_of_tendsto_metrizable Zm (tendsto_pi_nhds.2 fun q => ?_)
  refine tendsto_const_nhds.congr' ?_
  by_cases h : 0 < q.1
  · have : ∀ᶠ n in atTop, τ n ≤ q.1 :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const h)
    filter_upwards [this] with n hn
    simp only [hZ, Function.uncurry, zval, if_pos h, max_eq_left hn]
  · refine Eventually.of_forall fun n => ?_
    simp only [hZ, Function.uncurry, zval, if_neg h]

/-! ## 7. The weak equation -/

/-- the value in square root variables -/
lemma U_lip {t1 t2 c : ℝ} (t10 : 0 < t1) (t12 : t1 ≤ t2) (c0 : 0 < c) (c1 : c ≤ 1) :
    ∃ K : ℝ≥0, LipschitzWith K (fun q : ℝ × ℝ =>
      Act g (max t1 (min q.1 t2)) (sqrt (max c (min q.2 1)))
        (rmin g (max t1 (min q.1 t2)) (sqrt (max c (min q.2 1))))) := by
  set A := 4/t1 with hA
  set B := 2/t1^2 with hB
  have A0 : 0 ≤ A := by positivity
  have B0 : 0 ≤ B := by positivity
  have sc : 0 < sqrt c := sqrt_pos.2 c0
  set K : ℝ := B + A/sqrt c with hK
  have K0 : 0 ≤ K := by positivity
  refine ⟨⟨2*K, by positivity⟩, LipschitzWith.of_le_add_mul _ fun a b => ?_⟩
  set ta := max t1 (min a.1 t2) with hta
  set tb := max t1 (min b.1 t2) with htb
  set sa := sqrt (max c (min a.2 1)) with hsa
  set sb := sqrt (max c (min b.2 1)) with hsb
  have tam : t1 ≤ ta := le_max_left _ _
  have tbm : t1 ≤ tb := le_max_left _ _
  have tap : 0 < ta := t10.trans_le tam
  have tbp : 0 < tb := t10.trans_le tbm
  have s01 : ∀ x : ℝ, sqrt c ≤ sqrt (max c (min x 1)) ∧ sqrt (max c (min x 1)) ≤ 1 := fun x =>
    ⟨sqrt_le_sqrt (le_max_left _ _), by
      calc sqrt (max c (min x 1)) ≤ sqrt 1 := sqrt_le_sqrt (max_le c1 (min_le_right _ _))
        _ = 1 := sqrt_one⟩
  have mb := rmin_mn C tbp sb
  set r := rmin g tb sb with hr
  have le := (rmin_mn C tap sa).2 r mb.1
  refine le.trans ?_
  unfold Act
  have r01 := mb.1
  have sa01 := s01 a.2
  have sb01 := s01 b.2
  rw [← hsa] at sa01
  rw [← hsb] at sb01
  have d1 : |sa - r| ≤ 1 := abs_le.2 ⟨by linarith [r01.2, sc.le.trans sa01.1], by linarith [r01.1, sa01.2]⟩
  have d2 : |sb - r| ≤ 1 := abs_le.2 ⟨by linarith [r01.2, sc.le.trans sb01.1], by linarith [r01.1, sb01.2]⟩
  have e : 2*(sa - r)^2/ta - 2*(sb - r)^2/tb
      = 2*((sa - r)^2 - (sb - r)^2)/ta + 2*(sb - r)^2 * (tb - ta)/(ta*tb) := by
    field_simp; ring
  have h1 : 2*((sa - r)^2 - (sb - r)^2)/ta ≤ A * |sa - sb| := by
    have f : (sa - r)^2 - (sb - r)^2 = (sa - sb) * ((sa - r) + (sb - r)) := by ring
    have s2 : |(sa - r) + (sb - r)| ≤ 2 := (abs_add_le _ _).trans (by linarith)
    have g1 : (sa - r)^2 - (sb - r)^2 ≤ |sa - sb| * 2 := by
      rw [f]; refine (le_abs_self _).trans ?_
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left s2 (abs_nonneg _)
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left g1 two_pos.le) tap.le).trans ?_
    refine (div_le_div_of_nonneg_left (by positivity) t10 tam).trans (le_of_eq ?_)
    rw [hA]; ring
  have h2 : 2*(sb - r)^2 * (tb - ta)/(ta*tb) ≤ B * |ta - tb| := by
    have q : (sb - r)^2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) d2
    have n : 2*(sb - r)^2 * (tb - ta) ≤ 2 * |ta - tb| := by
      rw [abs_sub_comm]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    refine (div_le_div_of_nonneg_right n (mul_pos tap tbp).le).trans ?_
    have : t1^2 ≤ ta*tb := by rw [pow_two]; exact mul_le_mul tam tbm t10.le tap.le
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) this).trans (le_of_eq ?_)
    rw [hB]; ring
  have lt : |ta - tb| ≤ dist a b := by
    refine le_trans ?_ (le_max_left (dist a.1 b.1) (dist a.2 b.2))
    rw [hta, htb, Real.dist_eq]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl (by simp))
  have ls : |sa - sb| ≤ dist a b / sqrt c := by
    have m : |max c (min a.2 1) - max c (min b.2 1)| ≤ dist a b := by
      refine le_trans ?_ (le_max_right (dist a.1 b.1) (dist a.2 b.2))
      rw [Real.dist_eq]
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
      exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl (by simp))
    rw [le_div_iff₀ sc]
    refine le_trans ?_ m
    have x0 : 0 ≤ max c (min a.2 1) := c0.le.trans (le_max_left _ _)
    have y0 : 0 ≤ max c (min b.2 1) := c0.le.trans (le_max_left _ _)
    have f : max c (min a.2 1) - max c (min b.2 1) = (sa - sb) * (sa + sb) := by
      rw [hsa, hsb]; nlinarith [sq_sqrt x0, sq_sqrt y0]
    rw [f, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_nonneg (by linarith [sc.le.trans sa01.1, sc.le.trans sb01.1])]
    linarith [sa01.1, sc.le.trans sb01.1]
  have tot : 2*(sa - r)^2/ta - 2*(sb - r)^2/tb ≤ K * dist a b := by
    rw [e, hK]
    have a1 := h1.trans (mul_le_mul_of_nonneg_left ls A0)
    have a2 := h2.trans (mul_le_mul_of_nonneg_left lt B0)
    have : A * (dist a b / sqrt c) = A/sqrt c * dist a b := by ring
    linarith
  show Gc g (r^2) + 2*(sa - r)^2/ta ≤ Gc g (r^2) + 2*(sb - r)^2/tb + (2*K) * dist a b
  have : 0 ≤ K * dist a b := mul_nonneg K0 dist_nonneg
  linarith

/-- **Lemma 8, the weak equation** z_t + (x z^2/2)_x = 0 against Lipschitz test functions -/
theorem weak_eq {t1 t2 c : ℝ} (t10 : 0 < t1) (t12 : t1 ≤ t2) (c0 : 0 < c) (c1 : c ≤ 1/2)
    {Φ : ℝ × ℝ → ℝ} {L : ℝ≥0} (lip : LipschitzWith L Φ) (out : ∀ q, q ∉ Icc t1 t2 ×ˢ Icc c (1 - c) → Φ q = 0) :
    ∫ q, (zval g q.1 q.2 * fderiv ℝ Φ q (1,0) + q.2 * (zval g q.1 q.2)^2/2 * fderiv ℝ Φ q (0,1))
      ∂((volume.restrict (Ioc t1 t2)).prod (volume.restrict (Ioc (0:ℝ) 1))) = 0 := by
  have c2 : c/2 ≤ 1 := by linarith
  have c20 : 0 < c/2 := by linarith
  set V : ℝ × ℝ → ℝ := fun q => Act g (max t1 (min q.1 t2)) (sqrt (max (c/2) (min q.2 1)))
        (rmin g (max t1 (min q.1 t2)) (sqrt (max (c/2) (min q.2 1)))) with hV
  obtain ⟨K, Vl⟩ := U_lip C t10 t12 c20 c2
  change LipschitzWith K V at Vl
  set R : Set (ℝ × ℝ) := Icc t1 t2 ×ˢ Icc c (1 - c) with hR
  set Ro : Set (ℝ × ℝ) := Ioo t1 t2 ×ˢ Ioo c (1 - c) with hRo
  -- derivatives of the value
  have dV : ∀ q ∈ Ro, DifferentiableAt ℝ V q →
      fderiv ℝ V q (0,1) = zval g q.1 q.2 ∧ fderiv ℝ V q (1,0) = -(q.2 * (zval g q.1 q.2)^2/2) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩ d
    have tp : 0 < t := t10.trans ht.1
    have xp : 0 < x := c0.trans hx.1
    have x1 : x < 1 := by linarith [hx.2]
    have sp : 0 < sqrt x := sqrt_pos.2 xp
    have s1 : sqrt x ≤ 1 := by
      calc sqrt x ≤ sqrt 1 := sqrt_le_sqrt x1.le
        _ = 1 := sqrt_one
    have m := rmin_mn C tp (sqrt x)
    set r := rmin g t (sqrt x) with hr
    obtain ⟨rp, rs, ce⟩ := mn_int C tp sp s1 m
    have sxe : sx x = sqrt x := sx_of ⟨xp.le, x1.le⟩
    have G0 := gc_pos C (r^2)
    have den : 0 < 1 + t * gc g (r^2)/2 := by have := mul_pos tp G0; linarith
    have ze : zval g t x = r * gc g (r^2)/sqrt x := by
      unfold zval Pv
      rw [if_pos tp, sxe, ← hr, ← ce]; unfold chi; field_simp
    have diff : sqrt x - r = r * t * gc g (r^2)/2 := by rw [← ce]; unfold chi; ring
    have val : ∀ t' ∈ Ioo t1 t2, ∀ x' ∈ Ioo c (1 - c), V (t', x') ≤ Act g t' (sqrt x') r ∧
        V (t, x) = Act g t (sqrt x) r := by
      intro t' ht' x' hx'
      have e1 : max t1 (min t' t2) = t' := by rw [min_eq_left ht'.2.le, max_eq_right ht'.1.le]
      have e2 : max (c/2) (min x' 1) = x' := by
        rw [min_eq_left (by linarith [hx'.2]), max_eq_right (by linarith [hx'.1])]
      have e3 : max t1 (min t t2) = t := by rw [min_eq_left ht.2.le, max_eq_right ht.1.le]
      have e4 : max (c/2) (min x 1) = x := by
        rw [min_eq_left x1.le, max_eq_right (by linarith [hx.1])]
      constructor
      · simp only [hV, e1, e2]; exact (rmin_mn C (t10.trans ht'.1) _).2 r m.1
      · simp only [hV, e3, e4, ← hr]
    have dF := d.hasFDerivAt
    constructor
    · have l : HasDerivAt (fun x' : ℝ => (t, x')) ((0:ℝ), (1:ℝ)) x :=
        (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
      have d1 : HasDerivAt (fun x' => V (t, x')) (fderiv ℝ V (t,x) (0,1)) x := dF.comp_hasDerivAt x l
      have d2 : HasDerivAt (fun x' => Act g t (sqrt x') r) (2*(2*(sqrt x - r)*(1/(2*sqrt x)))/t) x := by
        have h := ((((Real.hasDerivAt_sqrt xp.ne').sub_const r).pow 2).const_mul 2).div_const t
        have h' := h.const_add (Gc g (r^2))
        refine h'.congr_deriv ?_
        simp
      have mn : IsLocalMin (fun x' => Act g t (sqrt x') r - V (t, x')) x := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with x' hx'
        have a := val t ht x' hx'
        rw [a.2, sub_self]; exact sub_nonneg.2 a.1
      have z := mn.hasDerivAt_eq_zero (d2.sub d1)
      rw [ze, ← sub_eq_zero.1 z, diff]; field_simp
    · have l : HasDerivAt (fun t' : ℝ => (t', x)) ((1:ℝ), (0:ℝ)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      have d1 : HasDerivAt (fun t' => V (t', x)) (fderiv ℝ V (t,x) (1,0)) t := by
        have := dF.comp_hasDerivAt t l
        exact this
      have d2 : HasDerivAt (fun t' => Act g t' (sqrt x) r) (-(2*(sqrt x - r)^2)/t^2) t := by
        have h := (hasDerivAt_const t (2*(sqrt x - r)^2)).div (hasDerivAt_id t) tp.ne'
        have h' := h.const_add (Gc g (r^2))
        refine h'.congr_deriv ?_
        simp
      have mn : IsLocalMin (fun t' => Act g t' (sqrt x) r - V (t', x)) t := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t' ht'
        have a := val t' ht' x hx
        rw [a.2, sub_self]; exact sub_nonneg.2 a.1
      have z := mn.hasDerivAt_eq_zero (d2.sub d1)
      have e : x = (sqrt x)^2 := (sq_sqrt xp.le).symm
      rw [ze, ← sub_eq_zero.1 z, diff]
      conv_rhs => rw [e, sqrt_sq sp.le]
      field_simp
  -- difference quotients
  set ex : ℝ × ℝ := (0,1) with hex
  set et : ℝ × ℝ := (1,0) with het
  set h : ℕ → ℝ := fun n => 1/((n:ℝ)+1) with hh
  have h0 : ∀ n, 0 < h n := fun n => by positivity
  have h1 : ∀ n, h n ≤ 1 := fun n => by
    rw [hh]; simp only
    rw [div_le_one (by positivity)]
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  have hl : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set DQ : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ → ℝ × ℝ → ℝ := fun f e a q => (f (q + a • e) - f q)/a with hDQ
  have Vc := Vl.continuous
  have Φc := lip.continuous
  have Φs : HasCompactSupport Φ := HasCompactSupport.intro (isCompact_Icc.prod isCompact_Icc) out
  have ne1 : ‖ex‖ = 1 := by simp [hex, Prod.norm_def]
  have ne2 : ‖et‖ = 1 := by simp [het, Prod.norm_def]
  have dq_bd : ∀ (f : ℝ × ℝ → ℝ) (M : ℝ≥0), LipschitzWith M f → ∀ e, ‖e‖ = 1 → ∀ a ≠ (0:ℝ), ∀ q,
      ‖DQ f e a q‖ ≤ M := by
    intro f M lf e ne a a0 q
    have := lf.dist_le_mul (q + a • e) q
    rw [dist_self_add_left, norm_smul, ne, mul_one, Real.dist_eq, Real.norm_eq_abs] at this
    rw [hDQ]
    simp only
    rw [Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.2 a0)]
    exact this
  -- the exact identity
  have ident : ∀ a ≠ (0:ℝ), ∫ q, DQ V ex a q * DQ Φ et a q = ∫ q, DQ V et (-a) q * DQ Φ ex (-a) q := by
    intro a a0
    have int : ∀ u w : ℝ × ℝ, Integrable fun q => V (q + u) * Φ (q + w) := fun u w => by
      refine Continuous.integrable_of_hasCompactSupport
        ((Vc.comp (continuous_id.add continuous_const)).mul (Φc.comp (continuous_id.add continuous_const))) ?_
      exact (Φs.comp_homeomorph (Homeomorph.addRight w)).mul_left
    have sh : ∀ u w v : ℝ × ℝ, (∫ q, V (q + u) * Φ (q + w)) = ∫ q, V (q + (u + v)) * Φ (q + (w + v)) := by
      intro u w v
      rw [← integral_add_right_eq_self (fun q => V (q + u) * Φ (q + w)) v]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      simp only [add_assoc, add_comm v]
    have expand : ∀ u w : ℝ × ℝ, (∫ q, (V (q + u) - V q) * (Φ (q + w) - Φ q))
        = (∫ q, V (q + u) * Φ (q + w)) - (∫ q, V (q + u) * Φ (q + 0))
          - (∫ q, V (q + 0) * Φ (q + w)) + (∫ q, V (q + 0) * Φ (q + 0)) := by
      intro u w
      rw [← integral_sub (int u w) (int u 0), ← integral_sub, ← integral_add]
      · refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        simp only [add_zero]; ring
      · exact ((int u w).sub (int u 0)).sub (int 0 w)
      · exact int 0 0
      · exact (int u w).sub (int u 0)
      · exact int 0 w
    have L : ∀ (e f : ℝ × ℝ) (b : ℝ), ∫ q, DQ V e b q * DQ Φ f b q
        = (∫ q, (V (q + b • e) - V q) * (Φ (q + b • f) - Φ q))/(b*b) := by
      intro e f b
      rw [← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      simp only [hDQ, div_mul_div_comm]
    rw [L, L, neg_mul_neg]
    congr 1
    rw [expand, expand]
    set u := a • ex with hu
    set w := a • et with hw
    have n1 : (-a) • et = -w := by rw [hw, neg_smul]
    have n2 : (-a) • ex = -u := by rw [hu, neg_smul]
    rw [n1, n2]
    have A : (∫ q, V (q + -w) * Φ (q + -u)) = ∫ q, V (q + u) * Φ (q + w) := by
      have e1 : -w + (u + w) = u := by abel
      have e2 : -u + (u + w) = w := by abel
      rw [sh (-w) (-u) (u + w), e1, e2]
    have B : (∫ q, V (q + -w) * Φ (q + 0)) = ∫ q, V (q + 0) * Φ (q + w) := by
      rw [sh (-w) 0 w, neg_add_cancel, zero_add]
    have D : (∫ q, V (q + 0) * Φ (q + -u)) = ∫ q, V (q + u) * Φ (q + 0) := by
      rw [sh 0 (-u) u, zero_add, neg_add_cancel]
    rw [A, B, D]; ring
  -- the limit
  set box : Set (ℝ × ℝ) := Icc (t1 - 1) (t2 + 1) ×ˢ Icc (c - 1) (1 - c + 1) with hbox
  have boxm : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
  have boxfin : volume box < ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have supp : ∀ e : ℝ × ℝ, ‖e‖ = 1 → ∀ a : ℝ, |a| ≤ 1 → ∀ q, q ∉ box → DQ Φ e a q = 0 := by
    intro e ne a a1 q qb
    have near : ∀ p : ℝ × ℝ, ‖p - q‖ ≤ 1 → Φ p = 0 := by
      intro p pq
      refine out p fun pR => qb ?_
      have d1 : |p.1 - q.1| ≤ 1 := (le_max_left _ _ |>.trans_eq (Prod.norm_def (p - q)).symm).trans pq
      have d2 : |p.2 - q.2| ≤ 1 := (le_max_right _ _ |>.trans_eq (Prod.norm_def (p - q)).symm).trans pq
      have a1 := abs_le.1 d1
      have a2 := abs_le.1 d2
      exact ⟨⟨by linarith [pR.1.1], by linarith [pR.1.2]⟩, ⟨by linarith [pR.2.1], by linarith [pR.2.2]⟩⟩
    have z1 : Φ (q + a • e) = 0 := near _ (by rw [add_sub_cancel_left, norm_smul, ne, mul_one]; exact a1)
    have z2 : Φ q = 0 := near q (by simp)
    simp only [hDQ, z1, z2, sub_self, zero_div]
  have conv : ∀ (e f : ℝ × ℝ), ‖e‖ = 1 → ‖f‖ = 1 → ∀ a : ℕ → ℝ, (∀ n, a n ≠ 0) → (∀ n, |a n| ≤ 1) →
      Tendsto a atTop (𝓝 0) →
      Tendsto (fun n => ∫ q, DQ V e (a n) q * DQ Φ f (a n) q) atTop (𝓝 (∫ q, fderiv ℝ V q e * fderiv ℝ Φ q f)) := by
    intro e f ne nf a a0 a1 al
    refine tendsto_integral_of_dominated_convergence (box.indicator fun _ => (K:ℝ) * L) (fun n => ?_)
      ((integrable_indicator_iff boxm).2 (integrableOn_const boxfin.ne)) (fun n => Eventually.of_forall fun q => ?_) ?_
    · have c1 : Continuous fun q => DQ V e (a n) q :=
        ((Vc.comp (continuous_id.add continuous_const)).sub Vc).div_const _
      have c2 : Continuous fun q => DQ Φ f (a n) q :=
        ((Φc.comp (continuous_id.add continuous_const)).sub Φc).div_const _
      exact (c1.mul c2).aestronglyMeasurable
    · by_cases qb : q ∈ box
      · rw [indicator_of_mem qb, norm_mul]
        exact mul_le_mul (dq_bd V K Vl e ne _ (a0 n) q) (dq_bd Φ L lip f nf _ (a0 n) q) (norm_nonneg _) K.2
      · rw [indicator_of_notMem qb, supp f nf _ (a1 n) q qb, mul_zero, norm_zero]
    · filter_upwards [Vl.ae_differentiableAt (μ := volume), lip.ae_differentiableAt (μ := volume)] with q dv dp
      have lim : ∀ (F : ℝ × ℝ → ℝ) (v : ℝ × ℝ), DifferentiableAt ℝ F q →
          Tendsto (fun n => DQ F v (a n) q) atTop (𝓝 (fderiv ℝ F q v)) := by
        intro F v d
        have l := d.hasFDerivAt.hasLineDerivAt v
        have := l.tendsto_slope_zero
        have an : Tendsto a atTop (𝓝[≠] 0) :=
          tendsto_nhdsWithin_iff.2 ⟨al, Eventually.of_forall a0⟩
        refine (this.comp an).congr fun n => ?_
        simp only [Function.comp_def, hDQ, smul_eq_mul, div_eq_inv_mul]
      exact (lim V e dv).mul (lim Φ f dp)
  have A := conv ex et ne1 ne2 h (fun n => (h0 n).ne') (fun n => by rw [abs_of_pos (h0 n)]; exact h1 n) hl
  have B := conv et ex ne2 ne1 (fun n => -h n) (fun n => neg_ne_zero.2 (h0 n).ne')
    (fun n => by rw [abs_neg, abs_of_pos (h0 n)]; exact h1 n) (by simpa using hl.neg)
  have eq : (∫ q, fderiv ℝ V q ex * fderiv ℝ Φ q et) = ∫ q, fderiv ℝ V q et * fderiv ℝ Φ q ex :=
    tendsto_nhds_unique (A.congr fun n => ident (h n) (h0 n).ne') B
  -- integrability of the two products
  have Rm : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have dz : ∀ q, q ∉ R → fderiv ℝ Φ q = 0 := by
    intro q qR
    have : Φ =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [(isClosed_Icc.prod isClosed_Icc).isOpen_compl.mem_nhds qR] with p hp
      exact out p hp
    rw [this.fderiv_eq]; simp
  have fdm : ∀ (F : ℝ × ℝ → ℝ) (v : ℝ × ℝ), Measurable fun q => fderiv ℝ F q v :=
    fun F v => measurable_fderiv_apply_const ℝ F v
  have intP : ∀ e f : ℝ × ℝ, ‖e‖ = 1 → ‖f‖ = 1 →
      Integrable fun q => fderiv ℝ V q e * fderiv ℝ Φ q f := by
    intro e f ne nf
    refine Integrable.mono' (g := R.indicator fun _ => (K:ℝ) * L)
      ((integrable_indicator_iff Rm).2 (integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne))
      ((fdm V e).mul (fdm Φ f)).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    by_cases qR : q ∈ R
    · rw [indicator_of_mem qR, norm_mul]
      have b1 := (fderiv ℝ V q).le_opNorm e
      have b2 := (fderiv ℝ Φ q).le_opNorm f
      rw [ne, mul_one] at b1
      rw [nf, mul_one] at b2
      exact mul_le_mul (b1.trans (norm_fderiv_le_of_lipschitz ℝ Vl)) (b2.trans (norm_fderiv_le_of_lipschitz ℝ lip))
        (norm_nonneg _) K.2
    · rw [indicator_of_notMem qR, dz q qR]; simp
  have zero : ∫ q, (fderiv ℝ V q ex * fderiv ℝ Φ q et - fderiv ℝ V q et * fderiv ℝ Φ q ex) = 0 := by
    rw [integral_sub (intP ex et ne1 ne2) (intP et ex ne2 ne1), eq, sub_self]
  -- restrict to the window
  rw [Measure.prod_restrict, ← integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc)]
  refine Eq.trans (integral_congr_ae ?_) zero
  have line : ∀ᵐ q : ℝ × ℝ, q.1 ≠ t1 ∧ q.1 ≠ t2 ∧ q.2 ≠ c ∧ q.2 ≠ 1 - c := by
    have h1 : ∀ a : ℝ, ∀ᵐ q : ℝ × ℝ, q.1 ≠ a := fun a => by
      refine (ae_iff).2 ?_
      have e : {q : ℝ × ℝ | ¬q.1 ≠ a} = {a} ×ˢ univ := by ext q; simp
      rw [e, Measure.volume_eq_prod, Measure.prod_prod]; simp
    have h2 : ∀ a : ℝ, ∀ᵐ q : ℝ × ℝ, q.2 ≠ a := fun a => by
      refine (ae_iff).2 ?_
      have e : {q : ℝ × ℝ | ¬q.2 ≠ a} = univ ×ˢ {a} := by ext q; simp
      rw [e, Measure.volume_eq_prod, Measure.prod_prod]; simp
    filter_upwards [h1 t1, h1 t2, h2 c, h2 (1 - c)] with q a b d e using ⟨a, b, d, e⟩
  filter_upwards [line, Vl.ae_differentiableAt (μ := volume)] with q ⟨n1, n2, n3, n4⟩ dv
  by_cases qR : q ∈ R
  · have qo : q ∈ Ro := ⟨⟨lt_of_le_of_ne qR.1.1 (Ne.symm n1), lt_of_le_of_ne qR.1.2 n2⟩,
      ⟨lt_of_le_of_ne qR.2.1 (Ne.symm n3), lt_of_le_of_ne qR.2.2 n4⟩⟩
    have qI : q ∈ Ioc t1 t2 ×ˢ Ioc (0:ℝ) 1 :=
      ⟨⟨qo.1.1, qo.1.2.le⟩, ⟨c0.trans qo.2.1, by linarith [qo.2.2]⟩⟩
    obtain ⟨dx, dt⟩ := dV q qo dv
    rw [indicator_of_mem qI, dx, dt]; ring
  · have z := dz q qR
    simp [indicator, z]

/-! ## 8. What section 5.7 needs -/

/-- the minimisers of section 2.2 (variable y) are the squares of those in r = sqrt y -/
lemma isMin_mn {t x y : ℝ} (t0 : 0 < t) (x0 : 0 ≤ x) (x1 : x ≤ 1) (h : IsMin g t x y) : Mn g t (sqrt x) (sqrt y) := by
  have s0 := sqrt_nonneg x
  have s1 : sqrt x ≤ 1 := by
    calc sqrt x ≤ sqrt 1 := sqrt_le_sqrt x1
      _ = 1 := sqrt_one
  have y0 := h.1.1
  have y1 : y ≤ 1 := h.1.2.trans x1
  have eq : ∀ r ∈ Icc 0 (sqrt x), Act g t (sqrt x) r = Fy g t x (r^2) := fun r hr => by
    have r2 : r^2 ≤ x := by
      have := pow_le_pow_left₀ hr.1 hr.2 2
      rwa [sq_sqrt x0] at this
    unfold Act Fy
    rw [Gc_eq ⟨sq_nonneg r, r2.trans x1⟩, sqrt_sq hr.1]
  have m := rmin_mn C t0 (sqrt x)
  have mle := mn_le C t0 s0 m
  have sy : sqrt y ∈ Icc 0 (sqrt x) := ⟨sqrt_nonneg _, sqrt_le_sqrt h.1.2⟩
  refine ⟨⟨sqrt_nonneg _, sy.2.trans s1⟩, fun q hq => ?_⟩
  refine le_trans ?_ (m.2 q hq)
  have mm : rmin g t (sqrt x) ∈ Icc 0 (sqrt x) := ⟨m.1.1, mle⟩
  rw [eq _ sy, eq _ mm, sq_sqrt y0]
  refine h.2 _ ⟨sq_nonneg _, ?_⟩
  have := pow_le_pow_left₀ m.1.1 mle 2
  rwa [sq_sqrt x0] at this

lemma mn_isMin {t x r : ℝ} (t0 : 0 < t) (x0 : 0 ≤ x) (x1 : x ≤ 1) (h : Mn g t (sqrt x) r) : IsMin g t x (r^2) := by
  have s0 := sqrt_nonneg x
  have s1 : sqrt x ≤ 1 := by
    calc sqrt x ≤ sqrt 1 := sqrt_le_sqrt x1
      _ = 1 := sqrt_one
  have rs := mn_le C t0 s0 h
  have r2 : r^2 ≤ x := by
    have := pow_le_pow_left₀ h.1.1 rs 2
    rwa [sq_sqrt x0] at this
  refine ⟨⟨sq_nonneg _, r2⟩, fun y hy => ?_⟩
  unfold Fy
  have y1 : y ≤ 1 := hy.2.trans x1
  have sy1 : sqrt y ≤ 1 := by
    calc sqrt y ≤ sqrt 1 := sqrt_le_sqrt y1
      _ = 1 := sqrt_one
  have := h.2 (sqrt y) ⟨sqrt_nonneg _, sy1⟩
  unfold Act at this
  rw [Gc_eq ⟨sq_nonneg r, r2.trans x1⟩, sq_sqrt hy.1, Gc_eq ⟨hy.1, y1⟩] at this
  rwa [sqrt_sq h.1.1]

/-- **The planner facts for section 5.7.** Two minimisers at (t0,x0), 0 < x0 < 1: a curve through (t0,x0) on a
window [t0,t2'], along which z has a left limit larger than its right limit, and z solves z_t + (x z^2/2)_x = 0. -/
theorem jump_window {t0 x0 y1 y2 t2 : ℝ} (a0 : 0 < t0) (x00 : 0 < x0) (x01 : x0 < 1)
    (m1 : IsMin g t0 x0 y1) (m2 : IsMin g t0 x0 y2) (ne : y1 ≠ y2) (tt : t0 < t2) :
    ∃ t2' c0 : ℝ, ∃ σ zl zr : ℝ → ℝ, t0 < t2' ∧ t2' ≤ t2 ∧ 0 < c0 ∧
      LipschitzWith (g 0).toNNReal σ ∧ σ t0 = x0 ∧ (∀ t ∈ Icc t0 t2', σ t ∈ Icc c0 (1 - c0)) ∧
      (∀ t ∈ Icc t0 t2', Tendsto (zval g t) (𝓝[<] σ t) (𝓝 (zl t)) ∧ Tendsto (zval g t) (𝓝[>] σ t) (𝓝 (zr t))
        ∧ zr t < zl t) ∧
      (∀ (Φ : ℝ × ℝ → ℝ) (L : ℝ≥0) (c : ℝ), 0 < c → c ≤ 1/2 → LipschitzWith L Φ →
        (∀ q, q ∉ Icc t0 t2' ×ˢ Icc c (1 - c) → Φ q = 0) →
        ∫ q, (zval g q.1 q.2 * fderiv ℝ Φ q (1,0) + q.2 * (zval g q.1 q.2)^2/2 * fderiv ℝ Φ q (0,1))
          ∂((volume.restrict (Ioc t0 t2')).prod (volume.restrict (Ioc (0:ℝ) 1))) = 0) := by
  have v0 := v_pos C
  set S0 := sqrt x0 with hS0
  have S00 : 0 < S0 := sqrt_pos.2 x00
  have S01 : S0 < 1 := by
    calc S0 < sqrt 1 := sqrt_lt_sqrt x00.le x01
      _ = 1 := sqrt_one
  -- two labels r1 < r2
  obtain ⟨r1, r2, r12, n1, n2⟩ : ∃ r1 r2, r1 < r2 ∧ Mn g t0 S0 r1 ∧ Mn g t0 S0 r2 := by
    have a := isMin_mn C a0 x00.le x01.le m1
    have b := isMin_mn C a0 x00.le x01.le m2
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨_, _, sqrt_lt_sqrt m1.1.1 h, a, b⟩
    · exact ⟨_, _, sqrt_lt_sqrt m2.1.1 h, b, a⟩
  have r10 := (mn_int C a0 S00 S01.le n1).1
  have mid : ∀ r, Mn g t0 S0 r → Mid g t0 r S0 := fun r m =>
    ⟨⟨S00.le, S01.le⟩, rmin_le C a0 m, le_rmax C a0 m⟩
  obtain ⟨S, Se, Sm, Sd⟩ := lemma7 C a0 r10 S00 S01 (mid r1 n1)
  obtain ⟨S2, Se2, Sm2, _⟩ := lemma7 C a0 (r10.trans r12) S00 S01 (mid r2 n2)
  set T := min t2 (t0 + (1 - S0)/g 0) with hT
  have tT : t0 < T := lt_min tt (lt_add_of_pos_right _ (div_pos (by linarith) v0))
  have sub : ∀ t ∈ Icc t0 T, t ∈ Icc t0 (t0 + (1 - S0)/g 0) := fun t ht => ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
  have S_ge : ∀ t ∈ Icc t0 T, S0 ≤ S t ∧ S t ≤ (1 + S0)/2 := fun t ht => by
    have h := (Sd t0 (sub _ ⟨le_rfl, tT.le⟩) t (sub t ht) ht.1).1
    rw [Se] at h
    exact ⟨by linarith, (Sm t (sub t ht)).2⟩
  set cl : ℝ → ℝ := fun t => max t0 (min t T) with hcl
  have clm : ∀ t, cl t ∈ Icc t0 T := fun t => ⟨le_max_left _ _, max_le tT.le (min_le_right _ _)⟩
  have clid : ∀ t ∈ Icc t0 T, cl t = t := fun t ht => by rw [hcl]; simp only; rw [min_eq_left ht.2, max_eq_right ht.1]
  set σ : ℝ → ℝ := fun t => (S (cl t))^2 with hσ
  set c0 := min x0 (1 - ((1 + S0)/2)^2) with hc0
  have half : ((1 + S0)/2)^2 < 1 := by nlinarith
  have c00 : 0 < c0 := lt_min x00 (by linarith)
  have σr : ∀ t ∈ Icc t0 T, σ t ∈ Icc c0 (1 - c0) := fun t ht => by
    obtain ⟨a, b⟩ := S_ge t ht
    have e : σ t = (S t)^2 := by rw [hσ]; simp only; rw [clid t ht]
    rw [e]
    constructor
    · refine (min_le_left _ _).trans ?_
      have := pow_le_pow_left₀ S00.le a 2
      rwa [hS0, sq_sqrt x00.le] at this
    · have h1 := pow_le_pow_left₀ (S00.le.trans a) b 2
      have h2 := min_le_right x0 (1 - ((1 + S0)/2)^2)
      rw [← hc0] at h2
      linarith
  have lipσ : LipschitzWith (g 0).toNNReal σ := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Real.coe_toNNReal _ v0.le, Real.dist_eq, Real.dist_eq]
    have key : ∀ a b : ℝ, a ≤ b → |σ a - σ b| ≤ g 0 * |a - b| := by
      intro a b ab
      have mono : cl a ≤ cl b := max_le_max le_rfl (min_le_min ab le_rfl)
      obtain ⟨d0, d1⟩ := Sd _ (sub _ (clm a)) _ (sub _ (clm b)) mono
      have dc : cl b - cl a ≤ b - a := by
        have h := (abs_max_sub_max_le_max t0 (min b T) t0 (min a T))
        have h' := abs_min_sub_min_le_max b T a T
        rw [sub_self, abs_zero] at h h'
        rw [max_eq_left (abs_nonneg (b - a))] at h'
        rw [max_eq_right (abs_nonneg (min b T - min a T))] at h
        have := (le_abs_self (cl b - cl a)).trans (h.trans h')
        rwa [abs_of_nonneg (sub_nonneg.2 ab)] at this
      have Sa := S_ge _ (clm a)
      have Sb := S_ge _ (clm b)
      have s2 : S (cl a) + S (cl b) ≤ 2 := by linarith [Sa.2, Sb.2]
      have e : σ b - σ a = (S (cl b) - S (cl a)) * (S (cl a) + S (cl b)) := by rw [hσ]; ring
      have nn : 0 ≤ σ b - σ a := by
        rw [e]; exact mul_nonneg d0 (by linarith [S00.le.trans Sa.1, S00.le.trans Sb.1])
      rw [abs_sub_comm, abs_of_nonneg nn, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ab), e]
      have := mul_le_mul d1 s2 (by linarith [S00.le.trans Sa.1, S00.le.trans Sb.1])
        (mul_nonneg (mul_nonneg (sub_nonneg.2 mono) v0.le) (by norm_num : (0:ℝ) ≤ 1/2)|>.trans_eq (by ring))
      have m := mul_le_mul_of_nonneg_left dc v0.le
      linarith
    rcases le_total a b with h | h
    · exact key a b h
    · rw [abs_sub_comm, abs_sub_comm a]; exact key b a h
  refine ⟨T, c0, σ, fun t => Pv g t ((rmin g t (S (cl t)))^2), fun t => Pv g t ((rmax g t (S (cl t)))^2),
    tT, min_le_left _ _, c00, lipσ, ?_, σr, fun t ht => ?_, fun Φ L c cp ch lp out =>
      weak_eq C a0 tT.le cp ch lp out⟩
  · rw [hσ]; simp only; rw [clid t0 ⟨le_rfl, tT.le⟩, Se, hS0, sq_sqrt x00.le]
  have tp : 0 < t := a0.trans_le ht.1
  have e : S (cl t) = S t := by rw [clid t ht]
  obtain ⟨sa, sb⟩ := S_ge t ht
  set s := S t with hs
  have s0 : 0 < s := S00.trans_le sa
  have s1 : s < 1 := by linarith
  have σe : σ t = s^2 := by rw [hσ]; simp only; rw [e]
  have σ0 : 0 < σ t := by rw [σe]; positivity
  have σ1 : σ t < 1 := by rw [σe]; nlinarith
  have ssig : sqrt (σ t) = s := by rw [σe, sqrt_sq s0.le]
  -- both labels are between the extreme minimisers at (t, s)
  have M1 : Mid g t r1 s := (Sm t (sub t ht)).1
  have M2 : Mid g t r2 s := by
    have m2' := (Sm2 t (sub t ht)).1
    have := curves_eq C a0 ht.1 r10 r12 (mid r1 n1) (mid r2 n2) M1 m2'
    rw [this]; exact m2'
  have lt : rmin g t s < rmax g t s := lt_of_le_of_lt M1.2.1 (r12.trans_le M2.2.2)
  have zr : Pv g t ((rmax g t s)^2) < Pv g t ((rmin g t s)^2) := by
    obtain ⟨p, _, ca⟩ := mn_int C tp s0 s1.le (rmin_mn C tp s)
    obtain ⟨_, _, cb⟩ := mn_int C tp s0 s1.le (rmax_mn C tp s)
    set a := rmin g t s
    set b := rmax g t s
    have G : gc g (b^2) < gc g (a^2) := by
      refine lt_of_not_ge fun h => ?_
      unfold chi at ca cb
      have h1 : 1 + t * gc g (a^2)/2 ≤ 1 + t * gc g (b^2)/2 := by
        have := mul_le_mul_of_nonneg_left h tp.le; linarith
      have d : 0 < 1 + t * gc g (a^2)/2 := by have := mul_pos tp (gc_pos C (a^2)); linarith
      have := mul_lt_mul lt h1 d (p.trans lt).le
      linarith
    unfold Pv
    have da : 0 < 1 + t * gc g (a^2)/2 := by have := mul_pos tp (gc_pos C (a^2)); linarith
    have db : 0 < 1 + t * gc g (b^2)/2 := by have := mul_pos tp (gc_pos C (b^2)); linarith
    rw [div_lt_div_iff₀ db da]
    nlinarith
  have Pc : ∀ r : ℝ, Tendsto (fun q => Pv g t (q^2)) (𝓝 r) (𝓝 (Pv g t (r^2))) := by
    intro r
    have G : Continuous fun q : ℝ => gc g (q^2) := (gc_cont C).comp (continuous_pow 2)
    refine ContinuousAt.tendsto (G.continuousAt.div
      (continuousAt_const.add ((continuousAt_const.mul G.continuousAt).div_const _)) ?_)
    have := mul_pos tp (gc_pos C (r^2))
    positivity
  have zf : ∀ x, zval g t x = Pv g t ((rmin g t (sx x))^2) := fun x => if_pos tp
  have sxc : Tendsto sx (𝓝 (σ t)) (𝓝 s) := by
    have := sx_cont.tendsto (σ t)
    rwa [sx_of ⟨σ0.le, σ1.le⟩, ssig] at this
  refine ⟨?_, ?_, by simpa only [e] using zr⟩
  · have tw : Tendsto sx (𝓝[<] σ t) (𝓝[<] s) := by
      refine tendsto_nhdsWithin_iff.2 ⟨sxc.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT σ0] with x hx
      rw [sx_of ⟨hx.1.le, (hx.2.trans σ1).le⟩, mem_Iio, ← ssig]
      exact sqrt_lt_sqrt hx.1.le hx.2
    have := (Pc (rmin g t s)).comp ((lim_below C tp s0 s1.le).comp tw)
    simp only [e]
    exact this.congr fun x => (zf x).symm
  · have tw : Tendsto sx (𝓝[>] σ t) (𝓝[>] s) := by
      refine tendsto_nhdsWithin_iff.2 ⟨sxc.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT σ1] with x hx
      rw [sx_of ⟨(σ0.trans hx.1).le, hx.2.le⟩, mem_Ioi, ← ssig]
      exact sqrt_lt_sqrt σ0.le hx.1
    have := (Pc (rmax g t s)).comp ((lim_above C tp s0.le s1 (rmin g t) (rmin_mn C tp)).comp tw)
    simp only [e]
    exact this.congr fun x => (zf x).symm

end cost2

/-! ## 9. The same facts in the variable y -/

noncomputable def ymin (g : ℝ → ℝ) (t x : ℝ) : ℝ := (rmin g t (sqrt x))^2
noncomputable def ymax (g : ℝ → ℝ) (t x : ℝ) : ℝ := (rmax g t (sqrt x))^2
/-- the planner's value u(t,x) = min over 0 <= y <= x of F -/
noncomputable def uval (g : ℝ → ℝ) (t x : ℝ) : ℝ := Fy g t x (ymin g t x)

section cost3
variable (C : Cost g)
include C

lemma isMin_ymin {t x : ℝ} (t0 : 0 < t) (x0 : 0 ≤ x) (x1 : x ≤ 1) : IsMin g t x (ymin g t x) :=
  mn_isMin C t0 x0 x1 (rmin_mn C t0 _)

lemma isMin_ymax {t x : ℝ} (t0 : 0 < t) (x0 : 0 ≤ x) (x1 : x ≤ 1) : IsMin g t x (ymax g t x) :=
  mn_isMin C t0 x0 x1 (rmax_mn C t0 _)

lemma isMin_range {t x y : ℝ} (t0 : 0 < t) (x0 : 0 ≤ x) (x1 : x ≤ 1) (h : IsMin g t x y) :
    ymin g t x ≤ y ∧ y ≤ ymax g t x := by
  have m := isMin_mn C t0 x0 x1 h
  have a := pow_le_pow_left₀ (rmin_mn C t0 (sqrt x)).1.1 (rmin_le C t0 m) 2
  have b := pow_le_pow_left₀ (sqrt_nonneg y) (le_rmax C t0 m) 2
  rw [sq_sqrt h.1.1] at a b
  exact ⟨a, b⟩

lemma uval_isLeast {t x : ℝ} (t0 : 0 < t) (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    IsLeast (Fy g t x '' Icc 0 x) (uval g t x) := by
  have m := isMin_ymin C t0 x0 x1
  refine ⟨⟨_, m.1, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact m.2 y hy

/-- every minimiser is interior and lies on a characteristic: x = y (1 + t g(y)/2)^2 -/
lemma isMin_char {t x y : ℝ} (t0 : 0 < t) (x0 : 0 < x) (x1 : x ≤ 1) (h : IsMin g t x y) :
    0 < y ∧ y < x ∧ x = y * (1 + t * g y/2)^2 := by
  have m := isMin_mn C t0 x0.le x1 h
  have s1 : sqrt x ≤ 1 := by
    calc sqrt x ≤ sqrt 1 := sqrt_le_sqrt x1
      _ = 1 := sqrt_one
  obtain ⟨rp, rs, ce⟩ := mn_int C t0 (sqrt_pos.2 x0) s1 m
  have y0 : 0 < y := sqrt_pos.1 rp
  have yx : y < x := (sqrt_lt_sqrt_iff y0.le).1 rs
  refine ⟨y0, yx, ?_⟩
  unfold chi at ce
  rw [sq_sqrt y0.le, gc_eq ⟨y0.le, yx.le.trans x1⟩] at ce
  have := congrArg (fun a => a^2) ce
  simp only [mul_pow, sq_sqrt y0.le, sq_sqrt x0.le] at this
  exact this.symm

/-- **Order** -/
theorem order {t x1 x2 y1 y2 : ℝ} (t0 : 0 < t) (a0 : 0 < x1) (lt : x1 < x2) (b1 : x2 ≤ 1)
    (h1 : IsMin g t x1 y1) (h2 : IsMin g t x2 y2) : y1 < y2 := by
  have s1 : sqrt x2 ≤ 1 := by
    calc sqrt x2 ≤ sqrt 1 := sqrt_le_sqrt b1
      _ = 1 := sqrt_one
  have := mn_order C t0 (sqrt_nonneg x1) (sqrt_lt_sqrt a0.le lt) s1
    (isMin_mn C t0 a0.le (lt.le.trans b1) h1) (isMin_mn C t0 (a0.trans lt).le b1 h2)
  exact (sqrt_lt_sqrt_iff h1.1.1).1 this

/-- **Lemma 6** -/
theorem lemma6y {t t2 x y y' : ℝ} (t0 : 0 < t) (tt : t < t2) (x0 : 0 < x) (x1 : x ≤ 1) (h : IsMin g t2 x y)
    (h' : IsMin g t (y * (1 + t * g y/2)^2) y') : y' = y := by
  have t20 : 0 < t2 := t0.trans tt
  have m := isMin_mn C t20 x0.le x1 h
  have s1 : sqrt x ≤ 1 := by
    calc sqrt x ≤ sqrt 1 := sqrt_le_sqrt x1
      _ = 1 := sqrt_one
  obtain ⟨rp, rs, ce⟩ := mn_int C t20 (sqrt_pos.2 x0) s1 m
  obtain ⟨y0, yx, _⟩ := isMin_char C t20 x0 x1 h
  set r := sqrt y with hr
  have gy : gc g (r^2) = g y := by rw [hr, sq_sqrt y0.le, gc_eq ⟨y0.le, yx.le.trans x1⟩]
  have gp : 0 < g y := by rw [← gy]; exact gc_pos C _
  set q := r + t/t2 * (sqrt x - r) with hq
  have qe : q = r * (1 + t * g y/2) := by
    rw [hq, ← ce]; unfold chi; rw [gy]; field_simp; ring
  have q0 : 0 < q := by rw [qe]; have := mul_pos t0 gp; positivity
  have q1 : q ≤ 1 := by
    have : t/t2 * (sqrt x - r) ≤ sqrt x - r :=
      mul_le_of_le_one_left (sub_nonneg.2 rs.le) ((div_le_one t20).2 tt.le)
    rw [hq]; linarith
  have e : y * (1 + t * g y/2)^2 = q^2 := by rw [qe, mul_pow, hr, sq_sqrt y0.le]
  rw [e] at h'
  have q21 : q^2 ≤ 1 := pow_le_one₀ q0.le q1
  have m' := isMin_mn C t0 (sq_nonneg q) q21 h'
  rw [sqrt_sq q0.le] at m'
  have := lemma6 C t0 tt (sqrt_pos.2 x0) s1 m m'
  have := congrArg (fun a => a^2) this
  simp only [sq_sqrt h'.1.1] at this
  rwa [hr, sq_sqrt y0.le] at this

lemma zval_eq {t x : ℝ} (t0 : 0 < t) (x0 : 0 < x) (x1 : x ≤ 1) :
    zval g t x = g (ymin g t x)/(1 + t * g (ymin g t x)/2) := by
  obtain ⟨y0, yx, _⟩ := isMin_char C t0 x0 x1 (isMin_ymin C t0 x0.le x1)
  unfold zval Pv
  rw [if_pos t0, sx_of ⟨x0.le, x1⟩]
  unfold ymin at y0 yx ⊢
  rw [gc_eq ⟨y0.le, yx.le.trans x1⟩]

lemma zval_pos {t x : ℝ} (t0 : 0 < t) : 0 < zval g t x := by
  unfold zval; rw [if_pos t0]; exact (Pv_range C t0.le _).1

lemma zval_anti {t : ℝ} (t0 : 0 < t) : AntitoneOn (zval g t) (Ioc 0 1) := by
  intro a ha b hb ab
  rcases eq_or_lt_of_le ab with e | lt
  · rw [e]
  unfold zval Pv
  rw [if_pos t0, if_pos t0, sx_of ⟨ha.1.le, ha.2⟩, sx_of ⟨hb.1.le, hb.2⟩]
  have s1 : sqrt b ≤ 1 := by
    calc sqrt b ≤ sqrt 1 := sqrt_le_sqrt hb.2
      _ = 1 := sqrt_one
  have o := mn_order C t0 (sqrt_nonneg a) (sqrt_lt_sqrt ha.1.le lt) s1 (rmin_mn C t0 _) (rmin_mn C t0 _)
  have G : gc g ((rmin g t (sqrt b))^2) ≤ gc g ((rmin g t (sqrt a))^2) :=
    gc_anti C (pow_le_pow_left₀ (rmin_mn C t0 (sqrt a)).1.1 o.le 2)
  set p := gc g ((rmin g t (sqrt b))^2)
  set q := gc g ((rmin g t (sqrt a))^2)
  have p0 : 0 < p := gc_pos C _
  have q0 : 0 < q := gc_pos C _
  have d1 : 0 < 1 + t * p/2 := by have := mul_pos t0 p0; linarith
  have d2 : 0 < 1 + t * q/2 := by have := mul_pos t0 q0; linarith
  rw [div_le_div_iff₀ d1 d2]
  nlinarith

end cost3

end PLAN

#print axioms PLAN.lemma6
#print axioms PLAN.lemma7
#print axioms PLAN.weak_eq
#print axioms PLAN.zval_meas
#print axioms PLAN.jump_window
#print axioms PLAN.order
#print axioms PLAN.lemma6y
#print axioms PLAN.uval_isLeast
#print axioms PLAN.isMin_char
#print axioms PLAN.zval_anti
#print axioms PLAN.zval_eq
