/- LIMD.lean: WIDE-L, sections L5 and L7: the actions Phi_f, (M1)-(M5), and Theorem D (ii).
Pure analysis: no lattice is solved here; the link with the game is Theorem F, a hypothesis.
t = two-state time to go, s = sqrt x. Definitions Cost, Fc, Lq, lam are L20's (LIM.lean). -/
import LIM

set_option linter.all false
set_option maxHeartbeats 800000

namespace LIMD

open Set Real Filter MeasureTheory Finset LIM
open scoped Topology

variable {g f L F : ℝ → ℝ}

/-! ## 1. Actions Phi_f -/

/-- f strictly increasing, L' = f, and F(r) = int_0^r f(w(v)/2) dv with w(v) = v g(v^2) -/
structure Flux (g f L F : ℝ → ℝ) : Prop where
  mono : StrictMonoOn f (Ioi 0)
  Lc : Continuous L
  Ld : ∀ q, 0 < q → HasDerivAt L (f q) q
  Fc : Continuous F
  Fd : ∀ r, 0 < r → HasDerivAt F (f (r * g (r^2)/2)) r

/-- the action of the label r at (t,s) -/
noncomputable def act (F L : ℝ → ℝ) (r t s : ℝ) : ℝ := F r + t * L ((s-r)/t)
def IsMin (F L : ℝ → ℝ) (t s r : ℝ) : Prop := r ∈ Icc 0 s ∧ ∀ r' ∈ Icc 0 s, act F L r t s ≤ act F L r' t s
/-- Phi_f(t,s) -/
noncomputable def PhiF (F L : ℝ → ℝ) (t s : ℝ) : ℝ := sInf ((fun r => act F L r t s) '' Icc 0 s)
/-- the characteristic X(t,r) -/
noncomputable def Xc (g : ℝ → ℝ) (t r : ℝ) : ℝ := r * (1 + t * g (r^2)/2)

/-! ### the game and the planner -/

noncomputable def fg (q : ℝ) : ℝ := log (2*q)
noncomputable def fp (q : ℝ) : ℝ := 4*q
noncomputable def Lp (q : ℝ) : ℝ := 2*q^2
noncomputable def Gint (g : ℝ → ℝ) (y : ℝ) : ℝ := ∫ z in (0:ℝ)..y, g z
noncomputable def Fp (g : ℝ → ℝ) (r : ℝ) : ℝ := Gint g (r^2)

lemma flux_game (G : Cost g) : Flux g fg Lq (LIM.Fc g) := by
  refine ⟨fun a ha b hb ab => ?_, ?_, fun q q0 => ?_, Fc_cont G, fun r r0 => ?_⟩
  · have a0 : (0:ℝ) < a := ha
    exact log_lt_log (by positivity) (by linarith)
  · have e : Lq = fun q => (2*q * log (2*q))/2 - q := by funext q; unfold Lq; ring
    rw [e]
    exact ((continuous_mul_log.comp (continuous_const.mul continuous_id)).div_const 2).sub continuous_id
  · have a : HasDerivAt (fun q : ℝ => log (2*q)) (2/(2*q)) q := by
      have := ((hasDerivAt_id q).const_mul 2).log (by simp only [id_eq]; positivity)
      simpa using this
    refine (((hasDerivAt_id q).mul a).sub (hasDerivAt_id q)).congr_deriv ?_
    have := q0.ne'
    simp only [id_eq, fg]; field_simp; ring
  · refine (Fc_der G r0).congr_deriv ?_
    unfold fg
    congr 1; ring

lemma flux_plan (G : Cost g) : Flux g fp Lp (Fp g) := by
  have d : ∀ y, HasDerivAt (Gint g) (g y) y := fun y => (G.cont.integral_hasStrictDerivAt 0 y).hasDerivAt
  have gc : Continuous (Gint g) := continuous_iff_continuousAt.2 fun y => (d y).continuousAt
  refine ⟨fun a _ b _ ab => by unfold fp; linarith, continuous_const.mul (continuous_pow 2),
    fun q _ => ?_, gc.comp (continuous_pow 2), fun r _ => ?_⟩
  · refine ((hasDerivAt_pow 2 q).const_mul 2).congr_deriv ?_
    unfold fp; push_cast; ring
  · refine ((d (r^2)).comp r (hasDerivAt_pow 2 r)).congr_deriv ?_
    unfold fp; push_cast; ring

/-! ### existence, closed graph -/

lemma act_cont (h : Flux g f L F) (t s : ℝ) : Continuous fun r => act F L r t s :=
  h.Fc.add (continuous_const.mul (h.Lc.comp ((continuous_const.sub continuous_id).div_const _)))

lemma act_tendsto (h : Flux g f L F) {α : Type*} {l : Filter α} {rn tn sn : α → ℝ} {r t s : ℝ} (t0 : t ≠ 0)
    (hr : Tendsto rn l (𝓝 r)) (ht : Tendsto tn l (𝓝 t)) (hs : Tendsto sn l (𝓝 s)) :
    Tendsto (fun a => act F L (rn a) (tn a) (sn a)) l (𝓝 (act F L r t s)) :=
  ((h.Fc.tendsto _).comp hr).add (ht.mul ((h.Lc.tendsto _).comp ((hs.sub hr).div ht t0)))

lemma isMin_limit (h : Flux g f L F) {α : Type*} {l : Filter α} [l.NeBot] {rn tn sn : α → ℝ} {r t s : ℝ}
    (t0 : t ≠ 0) (hr : Tendsto rn l (𝓝 r)) (ht : Tendsto tn l (𝓝 t)) (hs : Tendsto sn l (𝓝 s))
    (m : ∀ᶠ a in l, IsMin F L (tn a) (sn a) (rn a)) : IsMin F L t s r := by
  have r0 : 0 ≤ r := ge_of_tendsto hr (m.mono fun a h => h.1.1)
  have rs : r ≤ s := le_of_tendsto_of_tendsto hr hs (m.mono fun a h => h.1.2)
  refine ⟨⟨r0, rs⟩, fun r' hr' => ?_⟩
  have c : Tendsto (fun a => Min.min r' (sn a)) l (𝓝 r') := by
    have := (tendsto_const_nhds (x := r') (f := l)).min hs
    rwa [min_eq_left hr'.2] at this
  refine le_of_tendsto_of_tendsto (act_tendsto h t0 hr ht hs) (act_tendsto h t0 c ht hs) (m.mono fun a q => ?_)
  exact q.2 _ ⟨le_min hr'.1 (q.1.1.trans q.1.2), min_le_right _ _⟩

lemma exists_min (h : Flux g f L F) (t : ℝ) {s : ℝ} (s0 : 0 ≤ s) : ∃ r, IsMin F L t s r := by
  obtain ⟨r, hr, m⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 s0) (act_cont h t s).continuousOn
  exact ⟨r, hr, fun r' hr' => m hr'⟩

lemma PhiF_eq (h : Flux g f L F) {t s r : ℝ} (m : IsMin F L t s r) : PhiF F L t s = act F L r t s :=
  IsLeast.csInf_eq ⟨⟨r, m.1, rfl⟩, by rintro _ ⟨r', hr', rfl⟩; exact m.2 r' hr'⟩

lemma PhiF_le (h : Flux g f L F) {t s r : ℝ} (hr : r ∈ Icc 0 s) : PhiF F L t s ≤ act F L r t s := by
  obtain ⟨r0, m⟩ := exists_min h t (hr.1.trans hr.2)
  rw [PhiF_eq h m]; exact m.2 r hr

/-! ### (M1) to (M3) -/

lemma act_der (h : Flux g f L F) {r t s : ℝ} (t0 : 0 < t) (r0 : 0 < r) (rs : r < s) :
    HasDerivAt (fun r => act F L r t s) (f (r * g (r^2)/2) - f ((s-r)/t)) r := by
  have q : HasDerivAt (fun r => (s-r)/t) (-1/t) r := by
    simpa using ((hasDerivAt_id r).const_sub s).div_const t
  refine ((h.Fd r r0).add (((h.Ld _ (div_pos (sub_pos.2 rs) t0)).comp r q).const_mul t)).congr_deriv ?_
  have := t0.ne'
  field_simp
  ring

/-- **(M1)** a minimiser lies in (0,s) and s = X(t,r): the critical labels do not depend on f -/
theorem M1 (h : Flux g f L F) (G : Cost g) {r t s : ℝ} (t0 : 0 < t) (s0 : 0 < s) (m : IsMin F L t s r) :
    0 < r ∧ r < s ∧ s = Xc g t r := by
  have g0 := G.pos 0
  have cont := act_cont h t s
  have n0 : 0 < r := by
    rcases m.1.1.eq_or_lt with c | c
    swap; · exact c
    exfalso
    set a := Min.min (s/2) (s/(t * g 0)) with ha
    have a0 : 0 < a := lt_min (by positivity) (by positivity)
    have as : a < s := (min_le_left _ _).trans_lt (by linarith)
    have anti : StrictAntiOn (fun r => act F L r t s) (Icc 0 a) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) cont.continuousOn fun v hv => ?_
      rw [interior_Icc] at hv
      have vs : v < s := hv.2.trans as
      rw [(act_der h t0 hv.1 vs).deriv, sub_neg]
      refine h.mono (div_pos (mul_pos hv.1 (G.pos _)) two_pos) (div_pos (sub_pos.2 vs) t0) ?_
      have v1 : v < s/2 := hv.2.trans_le (min_le_left _ _)
      have v2 : v < s/(t * g 0) := hv.2.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (mul_pos t0 g0)] at v2
      have gv : g (v^2) ≤ g 0 := G.anti (sq_nonneg _)
      have k := mul_le_mul_of_nonneg_left gv hv.1.le
      show v * g (v^2) / 2 < (s - v) / t
      rw [lt_div_iff₀ t0]
      have := mul_le_mul_of_nonneg_right k t0.le
      nlinarith
    have := anti ⟨le_rfl, a0.le⟩ ⟨a0.le, le_rfl⟩ a0
    have k := m.2 a ⟨a0.le, as.le⟩
    rw [← c] at k
    exact absurd this (not_lt.2 k)
  have ns : r < s := by
    rcases m.1.2.eq_or_lt with c | c
    swap; · exact c
    exfalso
    have gs := G.pos (s^2)
    set e := Min.min (s/2) (t * (s * g (s^2))/8) with he
    have e0 : 0 < e := lt_min (by positivity) (by positivity)
    have es : e < s := (min_le_left _ _).trans_lt (by linarith)
    have mono : StrictMonoOn (fun r => act F L r t s) (Icc (s-e) s) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) cont.continuousOn fun v hv => ?_
      rw [interior_Icc] at hv
      have e2 : e ≤ s/2 := min_le_left _ _
      have v0 : 0 < v := by have := hv.1; linarith
      rw [(act_der h t0 v0 hv.2).deriv, sub_pos]
      refine h.mono (div_pos (sub_pos.2 hv.2) t0) (div_pos (mul_pos v0 (G.pos _)) two_pos) ?_
      have zz : s - v < t * (s * g (s^2))/8 := by
        have := hv.1
        have : e ≤ t * (s * g (s^2))/8 := min_le_right _ _
        linarith
      have gv : g (s^2) ≤ g (v^2) := G.anti (pow_le_pow_left₀ v0.le hv.2.le 2)
      have vh : s/2 ≤ v := by have := hv.1; linarith
      have k : s/2 * g (s^2) ≤ v * g (v^2) := mul_le_mul vh gv gs.le v0.le
      show (s - v) / t < v * g (v^2) / 2
      rw [div_lt_iff₀ t0]
      have := mul_le_mul_of_nonneg_right k t0.le
      have := mul_pos (mul_pos s0 gs) t0
      nlinarith
    have := mono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (show s - e < s by linarith)
    have k := m.2 (s-e) ⟨by linarith, by linarith⟩
    rw [c] at k
    exact absurd this (not_lt.2 k)
  refine ⟨n0, ns, ?_⟩
  have loc : IsLocalMin (fun r => act F L r t s) r := by
    filter_upwards [Ioo_mem_nhds n0 ns] with v hv
    exact m.2 v ⟨hv.1.le, hv.2.le⟩
  have d := loc.hasDerivAt_eq_zero (act_der h t0 n0 ns)
  have e := h.mono.injOn (div_pos (mul_pos n0 (G.pos _)) two_pos) (div_pos (sub_pos.2 ns) t0) (sub_eq_zero.1 d)
  have e' : r * g (r^2) / 2 = (s - r) / t := e
  unfold Xc
  rw [eq_div_iff t0.ne'] at e'
  linear_combination -e'

lemma M1_low (h : Flux g f L F) (G : Cost g) {r t s : ℝ} (t0 : 0 < t) (s0 : 0 ≤ s) (m : IsMin F L t s r) :
    s ≤ r * (1 + t * g 0/2) := by
  rcases s0.eq_or_lt with c | c
  · rw [← c]
    have := G.pos 0
    exact mul_nonneg m.1.1 (by positivity)
  obtain ⟨r0, _, e⟩ := M1 h G t0 c m
  have gv : g (r^2) ≤ g 0 := G.anti (sq_nonneg _)
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left gv t0.le) r0.le
  calc s = Xc g t r := e
    _ ≤ r * (1 + t * g 0/2) := by unfold Xc; nlinarith

lemma sconv (h : Flux g f L F) : StrictConvexOn ℝ (Ici 0) L := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) h.Lc.continuousOn ?_
  rw [interior_Ici]
  intro a ha b hb ab
  rw [(h.Ld a ha).deriv, (h.Ld b hb).deriv]
  exact h.mono ha hb ab

/-- **(M2)** minimisers are strictly ordered -/
theorem M2 (h : Flux g f L F) (G : Cost g) {t s1 s2 r1 r2 : ℝ} (t0 : 0 < t) (s0 : 0 ≤ s1) (s12 : s1 < s2)
    (m1 : IsMin F L t s1 r1) (m2 : IsMin F L t s2 r2) : r1 < r2 := by
  have s20 : 0 < s2 := lt_of_le_of_lt s0 s12
  have p2 := M1 h G t0 s20 m2
  rcases s0.eq_or_lt with c | s10
  · have : r1 = 0 := le_antisymm (c ▸ m1.1.2) m1.1.1
    rw [this]; exact p2.1
  have p1 := M1 h G t0 s10 m1
  by_contra bad
  have le : r2 ≤ r1 := not_lt.1 bad
  rcases le.eq_or_lt with c | lt
  · rw [c] at p2
    linarith [p1.2.2, p2.2.2]
  have e1 := m1.2 r2 ⟨p2.1.le, lt.le.trans m1.1.2⟩
  have e2 := m2.2 r1 ⟨p1.1.le, m1.1.2.trans s12.le⟩
  set a := (s1-r1)/t with ha
  set b := (s1-r2)/t with hb
  set c := (s2-r1)/t with hc
  set d := (s2-r2)/t with hd
  have a0 : 0 ≤ a := div_nonneg (sub_nonneg.2 m1.1.2) t0.le
  have ab : a < b := div_lt_div_of_pos_right (by linarith) t0
  have bd : b < d := div_lt_div_of_pos_right (by linarith) t0
  have ad : 0 < d - a := by linarith
  set w := (d-b)/(d-a) with hw
  have w0 : 0 < w := div_pos (by linarith) ad
  have w1 : 0 < 1 - w := by
    rw [sub_pos, hw, div_lt_one ad]; linarith
  have eb : w * a + (1-w) * d = b := by rw [hw]; field_simp; ring
  have abcd : a + d = b + c := by rw [ha, hb, hc, hd]; ring
  have ec : (1-w) * a + w * d = c := by linear_combination abcd - eb
  have d0 : 0 ≤ d := by linarith
  have v1 := (sconv h).2 (mem_Ici.2 a0) (mem_Ici.2 d0) (by linarith : a ≠ d) w0 w1 (by ring)
  have v2 := (sconv h).2 (mem_Ici.2 a0) (mem_Ici.2 d0) (by linarith : a ≠ d) w1 w0 (by ring)
  simp only [smul_eq_mul] at v1 v2
  rw [eb] at v1
  rw [ec] at v2
  have v : L b + L c < L a + L d := by linear_combination v1 + v2
  have := mul_lt_mul_of_pos_left v t0
  unfold act at e1 e2
  rw [← ha, ← hb] at e1
  rw [← hd, ← hc] at e2
  linarith

/-- **(M3)** along the segment from (t,s) down to (0,r) the minimiser r is the only one -/
theorem M3 (h : Flux g f L F) {t t' s r ρ : ℝ} (t0 : 0 < t') (tt : t' < t) (m : IsMin F L t s r)
    (le : act F L ρ t' (r + t'/t*(s-r)) ≤ act F L r t' (r + t'/t*(s-r))) (hρ : ρ ∈ Icc 0 (r + t'/t*(s-r))) :
    ρ = r := by
  have tp : 0 < t := t0.trans tt
  by_contra ne
  set s' := r + t'/t*(s-r) with hs'
  set v := (s-r)/t with hv
  have v0 : 0 ≤ v := div_nonneg (sub_nonneg.2 m.1.2) tp.le
  have vs : (s'-r)/t' = v := by rw [hs', hv]; field_simp; ring
  have s's : s' ≤ s := by
    have : t'/t ≤ 1 := (div_le_one tp).2 tt.le
    have := mul_le_mul_of_nonneg_right this (sub_nonneg.2 m.1.2)
    rw [hs']; linarith
  set u := (s'-ρ)/t' with hu
  have u0 : 0 ≤ u := div_nonneg (sub_nonneg.2 hρ.2) t0.le
  have uv : u ≠ v := fun e => by
    rw [← vs, hu] at e
    have := (div_left_inj' t0.ne').1 e
    exact ne (by linarith)
  set w := t'/t with hw
  have w0 : 0 < w := div_pos t0 tp
  have w1 : 0 < 1 - w := by rw [sub_pos, hw, div_lt_one tp]; exact tt
  have comb : w * u + (1-w) * v = (s-ρ)/t := by
    rw [hu, hv, hw, hs', hw]
    have := t0.ne'
    field_simp
    ring
  have sc := (sconv h).2 (mem_Ici.2 u0) (mem_Ici.2 v0) uv w0 w1 (by ring)
  simp only [smul_eq_mul] at sc
  rw [comb] at sc
  have k := mul_lt_mul_of_pos_left sc tp
  have e : t * (w * L u + (1-w) * L v) = t' * L u + (t - t') * L v := by
    rw [hw]; field_simp
  rw [e] at k
  have low := m.2 ρ ⟨hρ.1, hρ.2.trans s's⟩
  unfold act at le low
  rw [vs, ← hu] at le
  rw [← hv] at low
  linarith

lemma M3' (h : Flux g f L F) {t t' s r ρ : ℝ} (t0 : 0 < t') (tt : t' < t) (m : IsMin F L t s r)
    (mρ : IsMin F L t' (r + t'/t*(s-r)) ρ) : ρ = r := by
  have tp : 0 < t := t0.trans tt
  refine M3 h t0 tt m (mρ.2 r ⟨m.1.1, ?_⟩) mρ.1
  have := mul_nonneg (div_pos t0 tp).le (sub_nonneg.2 m.1.2)
  linarith

/-- the minimiser r itself does minimise there -/
lemma M3_min (h : Flux g f L F) {t t' s r : ℝ} (t0 : 0 < t') (tt : t' < t) (m : IsMin F L t s r) :
    IsMin F L t' (r + t'/t*(s-r)) r := by
  have tp : 0 < t := t0.trans tt
  have q := mul_nonneg (div_pos t0 tp).le (sub_nonneg.2 m.1.2)
  obtain ⟨ρ, mρ⟩ := exists_min h t' (s := r + t'/t*(s-r)) (by linarith [m.1.1])
  rwa [M3' h t0 tt m mρ] at mρ

/-! ### extreme minimisers, (M4) -/

noncomputable def rmin (F L : ℝ → ℝ) (t s : ℝ) : ℝ := sInf {r | IsMin F L t s r}
noncomputable def rmax (F L : ℝ → ℝ) (t s : ℝ) : ℝ := sSup {r | IsMin F L t s r}

lemma min_compact (h : Flux g f L F) {t s : ℝ} (t0 : t ≠ 0) : IsCompact {r | IsMin F L t s r} := by
  refine isCompact_Icc.of_isClosed_subset (IsSeqClosed.isClosed fun u r hu lim => ?_) (show {r | IsMin F L t s r} ⊆ Icc 0 s from fun r hr => hr.1)
  exact isMin_limit h t0 lim tendsto_const_nhds tendsto_const_nhds (Eventually.of_forall hu)

lemma rmin_min (h : Flux g f L F) {t s : ℝ} (t0 : t ≠ 0) (s0 : 0 ≤ s) : IsMin F L t s (rmin F L t s) :=
  (min_compact h t0).sInf_mem (exists_min h t s0)
lemma rmax_min (h : Flux g f L F) {t s : ℝ} (t0 : t ≠ 0) (s0 : 0 ≤ s) : IsMin F L t s (rmax F L t s) :=
  (min_compact h t0).sSup_mem (exists_min h t s0)
lemma rmin_le (h : Flux g f L F) {t s r : ℝ} (t0 : t ≠ 0) (m : IsMin F L t s r) : rmin F L t s ≤ r :=
  csInf_le (min_compact h t0).bddBelow m
lemma le_rmax (h : Flux g f L F) {t s r : ℝ} (t0 : t ≠ 0) (m : IsMin F L t s r) : r ≤ rmax F L t s :=
  le_csSup (min_compact h t0).bddAbove m

/-- r lies between two minimisers at (t,s) -/
def Btw (F L : ℝ → ℝ) (t s r : ℝ) : Prop :=
  0 < s ∧ (∃ a, IsMin F L t s a ∧ a ≤ r) ∧ (∃ b, IsMin F L t s b ∧ r ≤ b)

lemma min_closed (h : Flux g f L F) {t s : ℝ} (t0 : t ≠ 0) (s0 : 0 < s) (P : Set ℝ) (Pc : IsClosed P)
    (cl : s ∈ closure {u : ℝ | 0 < u ∧ ∃ ρ, IsMin F L t u ρ ∧ ρ ∈ P}) : ∃ ρ, IsMin F L t s ρ ∧ ρ ∈ P := by
  obtain ⟨u, hu, lim⟩ := mem_closure_iff_seq_limit.1 cl
  choose up ρ m mP using hu
  obtain ⟨B, hB⟩ := lim.bddAbove_range
  have mem : ∀ n, ρ n ∈ Icc 0 B := fun n => ⟨(m n).1.1, (m n).1.2.trans (hB ⟨n, rfl⟩)⟩
  obtain ⟨a, _, φ, φm, tl⟩ := isCompact_Icc.tendsto_subseq mem
  exact ⟨a, isMin_limit h t0 tl tendsto_const_nhds (lim.comp φm.tendsto_atTop)
    (Eventually.of_forall fun n => m (φ n)), Pc.mem_of_tendsto tl (Eventually.of_forall fun n => mP (φ n))⟩

/-- **(M4)** for every r > 0 and t > 0 there is exactly one s with r between two minimisers at (t,s) -/
theorem M4 (h : Flux g f L F) (G : Cost g) {t r : ℝ} (t0 : 0 < t) (r0 : 0 < r) : ∃! s, Btw F L t s r := by
  have g0 := G.pos 0
  set D := {u : ℝ | 0 < u ∧ ∃ ρ, IsMin F L t u ρ ∧ ρ ∈ Iic r} with hD
  set U := {u : ℝ | 0 < u ∧ ∃ ρ, IsMin F L t u ρ ∧ ρ ∈ Ici r} with hU
  have cover : Ioi (0:ℝ) ⊆ closure D ∪ closure U := fun u hu => by
    obtain ⟨ρ, m⟩ := exists_min h t (le_of_lt hu)
    rcases le_total ρ r with c | c
    · exact Or.inl (subset_closure ⟨hu, ρ, m, c⟩)
    · exact Or.inr (subset_closure ⟨hu, ρ, m, c⟩)
  have Dne : (Ioi (0:ℝ) ∩ closure D).Nonempty := by
    obtain ⟨ρ, m⟩ := exists_min h t r0.le
    exact ⟨r, r0, subset_closure ⟨r0, ρ, m, m.1.2⟩⟩
  have Une : (Ioi (0:ℝ) ∩ closure U).Nonempty := by
    set u := r * (1 + t * g 0/2) with hu
    have u0 : 0 < u := mul_pos r0 (by positivity)
    obtain ⟨ρ, m⟩ := exists_min h t u0.le
    refine ⟨u, u0, subset_closure ⟨u0, ρ, m, ?_⟩⟩
    exact le_of_mul_le_mul_right (M1_low h G t0 u0.le m) (show 0 < 1 + t * g 0/2 by positivity)
  obtain ⟨s, s0, sD, sU⟩ := isPreconnected_closed_iff.1 isPreconnected_Ioi _ _ isClosed_closure
    isClosed_closure cover Dne Une
  have B : Btw F L t s r := ⟨s0, min_closed h t0.ne' s0 _ isClosed_Iic sD, min_closed h t0.ne' s0 _ isClosed_Ici sU⟩
  refine ⟨s, B, fun s' B' => ?_⟩
  have key : ∀ a b, Btw F L t a r → Btw F L t b r → ¬ a < b := by
    rintro a b ⟨a0, _, c, mc, rc⟩ ⟨_, ⟨d, md, dr⟩, _⟩ ab
    have := M2 h G t0 a0.le ab mc md
    linarith
  exact le_antisymm (not_lt.1 (key _ _ B B')) (not_lt.1 (key _ _ B' B))

/-- S_r(t) -/
noncomputable def Sr (F L : ℝ → ℝ) (r t : ℝ) : ℝ := Classical.epsilon (fun s => Btw F L t s r)

lemma Sr_btw (h : Flux g f L F) (G : Cost g) {t r : ℝ} (t0 : 0 < t) (r0 : 0 < r) : Btw F L t (Sr F L r t) r :=
  Classical.epsilon_spec (M4 h G t0 r0).exists

lemma Sr_eq (h : Flux g f L F) (G : Cost g) {t r s : ℝ} (t0 : 0 < t) (r0 : 0 < r) (B : Btw F L t s r) :
    Sr F L r t = s := (M4 h G t0 r0).unique (Sr_btw h G t0 r0) B

lemma Sr_bounds (h : Flux g f L F) (G : Cost g) {t r : ℝ} (t0 : 0 < t) (r0 : 0 < r) :
    r ≤ Sr F L r t ∧ Sr F L r t ≤ r * (1 + t * g 0/2) := by
  obtain ⟨s0, ⟨a, ma, ar⟩, b, mb, rb⟩ := Sr_btw h G t0 r0
  refine ⟨rb.trans mb.1.2, (M1_low h G t0 s0.le ma).trans (mul_le_mul_of_nonneg_right ar ?_)⟩
  have := G.pos 0
  positivity

/-- the two inequalities behind (I) -/
lemma Sr_step (h : Flux g f L F) (G : Cost g) {t t' r a b : ℝ} (t0 : 0 < t) (tt : t < t') (r0 : 0 < r)
    (ma : IsMin F L t' (Sr F L r t') a) (ar : a ≤ r) (mb : IsMin F L t' (Sr F L r t') b) (rb : r ≤ b) :
    a + t/t' * (Sr F L r t' - a) ≤ Sr F L r t ∧ Sr F L r t ≤ b + t/t' * (Sr F L r t' - b) := by
  have tp : 0 < t' := t0.trans tt
  obtain ⟨s0, ⟨c, mc, cr⟩, d, md, rd⟩ := Sr_btw h G t0 r0
  set p := Sr F L r t' with hp
  constructor
  · by_contra bad
    have lt := not_le.1 bad
    have m := M3_min h t0 tt ma
    have q := M2 h G t0 s0.le lt md m
    linarith
  · by_contra bad
    have lt := not_le.1 bad
    have m := M3_min h t0 tt mb
    have q0 : 0 ≤ b + t/t' * (p - b) := by
      have := mul_nonneg (div_pos t0 tp).le (sub_nonneg.2 mb.1.2)
      linarith [mb.1.1]
    have q := M2 h G t0 q0 lt m mc
    linarith

/-- S_r is Lipschitz away from 0 -/
lemma Sr_lip (h : Flux g f L F) (G : Cost g) {r a : ℝ} (r0 : 0 < r) (a0 : 0 < a) :
    LipschitzOnWith (r * (1/a + g 0/2)).toNNReal (Sr F L r) (Ici a) := by
  have g0 := G.pos 0
  have K0 : 0 ≤ r * (1/a + g 0/2) := by positivity
  have one : ∀ t t', a ≤ t → t < t' → |Sr F L r t' - Sr F L r t| ≤ r * (1/a + g 0/2) * (t' - t) := by
    intro t t' at' tt
    have t0 : 0 < t := a0.trans_le at'
    have tp : 0 < t' := t0.trans tt
    obtain ⟨p0, ⟨c, mc, cr⟩, d, md, rd⟩ := Sr_btw h G tp r0
    have s := Sr_step h G t0 tt r0 mc cr md rd
    have B := (Sr_bounds h G tp r0).2
    set p := Sr F L r t' with hp
    have q : p/t' ≤ r * (1/a + g 0/2) := by
      rw [div_le_iff₀ tp]
      refine B.trans ?_
      have h1 : 1 ≤ t'/a := (one_le_div a0).2 (at'.trans tt.le)
      have e : r * (1/a + g 0/2) * t' = r * (t'/a + t' * g 0/2) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (by linarith) r0.le
    have w : 0 ≤ 1 - t/t' := sub_nonneg.2 ((div_le_one tp).2 tt.le)
    have e : (t' - t) * (p/t') = (1 - t/t') * p := by field_simp
    have k := mul_le_mul_of_nonneg_left q (sub_nonneg.2 tt.le)
    rw [e] at k
    have u1 := mul_le_mul_of_nonneg_left (show p - c ≤ p by linarith [mc.1.1]) w
    have u2 := mul_nonneg w (sub_nonneg.2 md.1.2)
    have v1 : p - (c + t/t' * (p - c)) = (1 - t/t') * (p - c) := by ring
    have v2 : p - (d + t/t' * (p - d)) = (1 - t/t') * (p - d) := by ring
    rw [abs_le]
    constructor
    · have : 0 ≤ r * (1/a + g 0/2) * (t' - t) := mul_nonneg K0 (sub_nonneg.2 tt.le)
      linarith [s.2]
    · rw [mul_comm]; linarith [s.1]
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.coe_toNNReal _ K0, Real.dist_eq, Real.dist_eq]
  rcases lt_trichotomy x y with c | c | c
  · rw [abs_sub_comm, abs_sub_comm x, abs_of_pos (sub_pos.2 c)]
    exact one x y hx c
  · rw [c]; simp
  · rw [abs_of_pos (sub_pos.2 c)]
    exact one y x hy c

/-- **(I)** where S_r is differentiable: t S' lies in [S - r_+(t,S), S - r_-(t,S)] -/
theorem M4_I (h : Flux g f L F) (G : Cost g) {t r D : ℝ} (t0 : 0 < t) (r0 : 0 < r) (hD : HasDerivAt (Sr F L r) D t) :
    t * D ∈ Icc (Sr F L r t - rmax F L t (Sr F L r t)) (Sr F L r t - rmin F L t (Sr F L r t)) := by
  obtain ⟨p0, ⟨c, mc, cr⟩, d, md, rd⟩ := Sr_btw h G t0 r0
  set p := Sr F L r t with hp
  have ma := rmin_min h t0.ne' p0.le
  have mb := rmax_min h t0.ne' p0.le
  have ar := (rmin_le h t0.ne' mc).trans cr
  have rb := rd.trans (le_rmax h t0.ne' md)
  have sl := hasDerivAt_iff_tendsto_slope.1 hD
  have left : Tendsto (slope (Sr F L r) t) (𝓝[<] t) (𝓝 D) :=
    sl.mono_left (nhdsWithin_mono _ fun u hu => ne_of_lt hu)
  have ev : ∀ᶠ u in 𝓝[<] t, slope (Sr F L r) t u ∈ Icc ((p - rmax F L t p)/t) ((p - rmin F L t p)/t) := by
    filter_upwards [Ioo_mem_nhdsLT t0] with u hu
    have s := Sr_step h G hu.1 hu.2 r0 ma ar mb rb
    rw [← hp] at s
    have tu : 0 < t - u := sub_pos.2 hu.2
    have e : slope (Sr F L r) t u = (p - Sr F L r u)/(t-u) := by
      rw [slope_def_field, ← hp, ← neg_sub p, ← neg_sub t u, neg_div_neg_eq]
    have id : ∀ a : ℝ, (p - a)/t * (t-u) = p - (a + u/t * (p - a)) := fun a => by field_simp; ring
    rw [e]
    constructor
    · rw [le_div_iff₀ tu, id]; linarith [s.2]
    · rw [div_le_iff₀ tu, id]; linarith [s.1]
  have k := isClosed_Icc.mem_of_tendsto left ev
  constructor
  · have := (div_le_iff₀ t0).1 k.1; linarith
  · have := (le_div_iff₀ t0).1 k.2; linarith

/-- **(M5)** solutions of (I) are unique forward from every positive time -/
theorem M5 (h : Flux g f L F) (G : Cost g) {t0 T : ℝ} (t00 : 0 < t0) {S1 S2 : ℝ → ℝ} {K1 K2 : NNReal}
    (l1 : LipschitzOnWith K1 S1 (Icc t0 T)) (l2 : LipschitzOnWith K2 S2 (Icc t0 T))
    (p1 : ∀ t ∈ Icc t0 T, 0 ≤ S1 t) (p2 : ∀ t ∈ Icc t0 T, 0 ≤ S2 t)
    (I1 : ∀ t ∈ Ioo t0 T, ∀ D, HasDerivAt S1 D t →
      t * D ∈ Icc (S1 t - rmax F L t (S1 t)) (S1 t - rmin F L t (S1 t)))
    (I2 : ∀ t ∈ Ioo t0 T, ∀ D, HasDerivAt S2 D t →
      t * D ∈ Icc (S2 t - rmax F L t (S2 t)) (S2 t - rmin F L t (S2 t)))
    (eq : S1 t0 = S2 t0) : ∀ t ∈ Icc t0 T, S1 t = S2 t := by
  have main : ∀ (S1 S2 : ℝ → ℝ) (K1 K2 : NNReal), LipschitzOnWith K1 S1 (Icc t0 T) →
      LipschitzOnWith K2 S2 (Icc t0 T) → (∀ t ∈ Icc t0 T, 0 ≤ S2 t) → (∀ t ∈ Icc t0 T, 0 ≤ S1 t) →
      (∀ t ∈ Ioo t0 T, ∀ D, HasDerivAt S1 D t →
        t * D ∈ Icc (S1 t - rmax F L t (S1 t)) (S1 t - rmin F L t (S1 t))) →
      (∀ t ∈ Ioo t0 T, ∀ D, HasDerivAt S2 D t →
        t * D ∈ Icc (S2 t - rmax F L t (S2 t)) (S2 t - rmin F L t (S2 t))) →
      S1 t0 = S2 t0 → ∀ t ∈ Icc t0 T, S1 t ≤ S2 t := by
    intro S1 S2 K1 K2 l1 l2 p2 p1 I1 I2 eq t1 ht1
    by_contra bad
    have big : S2 t1 < S1 t1 := not_le.1 bad
    set δ : ℝ → ℝ := fun t => S1 t - S2 t with hδ
    have dc : ContinuousOn δ (Icc t0 t1) :=
      (l1.continuousOn.sub l2.continuousOn).mono (Icc_subset_Icc le_rfl ht1.2)
    set Z := Icc t0 t1 ∩ δ ⁻¹' Iic 0 with hZ
    have Zc : IsClosed Z := dc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have Zne : Z.Nonempty := ⟨t0, ⟨le_rfl, ht1.1⟩, by simp [hδ, eq]⟩
    have Zb : BddAbove Z := ⟨t1, fun u hu => hu.1.2⟩
    set a := sSup Z with ha
    have aZ : a ∈ Z := Zc.csSup_mem Zne Zb
    have a0 : 0 < a := t00.trans_le aZ.1.1
    have at1 : a ≤ t1 := aZ.1.2
    have pos : ∀ t ∈ Ioc a t1, 0 < δ t := fun t ht => by
      by_contra c
      exact absurd (le_csSup Zb (show t ∈ Z from ⟨⟨aZ.1.1.trans ht.1.le, ht.2⟩, not_lt.1 c⟩)) (not_le.2 ht.1)
    set u : ℝ → ℝ := fun t => δ t * t⁻¹ with hu
    have sub : Icc a t1 ⊆ Icc t0 T := Icc_subset_Icc aZ.1.1 ht1.2
    have dl : LipschitzOnWith (K1 + K2) δ (Icc a t1) := (l1.mono sub).sub (l2.mono sub)
    have il : LipschitzOnWith (a⁻¹^2).toNNReal (fun t : ℝ => t⁻¹) (Icc a t1) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      have x0 : 0 < x := a0.trans_le hx.1
      have y0 : 0 < y := a0.trans_le hy.1
      rw [Real.coe_toNNReal _ (sq_nonneg _), Real.dist_eq, Real.dist_eq, inv_sub_inv x0.ne' y0.ne', abs_div,
        abs_mul, abs_of_pos x0, abs_of_pos y0, abs_sub_comm, div_le_iff₀ (mul_pos x0 y0)]
      have k : 1 ≤ a⁻¹^2 * (x*y) := by
        have h1 := mul_le_mul hx.1 hy.1 a0.le x0.le
        have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg a⁻¹)
        have e : a⁻¹^2 * (a*a) = 1 := by field_simp
        linarith
      have := mul_le_mul_of_nonneg_right k (abs_nonneg (x-y))
      nlinarith
    have uac : AbsolutelyContinuousOnInterval u a t1 := by
      have I : uIcc a t1 = Icc a t1 := uIcc_of_le at1
      have x : AbsolutelyContinuousOnInterval δ a t1 := (I ▸ dl).absolutelyContinuousOnInterval
      have y : AbsolutelyContinuousOnInterval (fun t : ℝ => t⁻¹) a t1 := (I ▸ il).absolutelyContinuousOnInterval
      exact x.fun_mul y
    have ftc := uac.integral_deriv_eq_sub
    have np : ∫ x in a..t1, deriv u x ≤ 0 := by
      rw [intervalIntegral.integral_of_le at1, integral_Ioc_eq_integral_Ioo]
      have ad := (l1.mono sub).ae_differentiableWithinAt_of_mem_real
      refine integral_nonpos_of_ae ((ae_restrict_iff' measurableSet_Ioo).2 ?_)
      filter_upwards [ad] with t adt ht
      show deriv u t ≤ 0
      by_cases du : DifferentiableAt ℝ u t
      swap
      · rw [deriv_zero_of_not_differentiableAt du]
      have tp : 0 < t := a0.trans ht.1
      have tI : t ∈ Ioo t0 T := ⟨aZ.1.1.trans_lt ht.1, ht.2.trans_le ht1.2⟩
      have dd : DifferentiableAt ℝ δ t := by
        have k : DifferentiableAt ℝ (fun x => u x * x) t := du.mul differentiableAt_id
        refine k.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds tp] with x (hx : 0 < x)
        show δ x = δ x * x⁻¹ * x
        rw [inv_mul_cancel_right₀ hx.ne']
      have nhds : Icc a t1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      have nT : Icc t0 T ∈ 𝓝 t := Icc_mem_nhds tI.1 tI.2
      have dpos : 0 < δ t := pos t ⟨ht.1, ht.2.le⟩
      -- both derivatives exist
      have q1 : S2 t < S1 t := by have := dpos; simp only [hδ] at this; linarith
      have mb := rmin_min h tp.ne' (p1 t (Ioo_subset_Icc_self tI))
      have md := rmax_min h tp.ne' (p2 t (Ioo_subset_Icc_self tI))
      have order := M2 h G tp (p2 t (Ioo_subset_Icc_self tI)) q1 md mb
      -- derivative of delta
      have key : t * deriv δ t ≤ δ t := by
        have d1 : DifferentiableAt ℝ S1 t := (adt ⟨ht.1.le, ht.2.le⟩).differentiableAt nhds
        have d2 : DifferentiableAt ℝ S2 t := by
          have : S2 = fun x => S1 x - δ x := funext fun x => by simp [hδ]
          rw [this]; exact d1.sub dd
        have e : deriv δ t = deriv S1 t - deriv S2 t := deriv_sub d1 d2
        have a1 := (I1 t tI _ d1.hasDerivAt).2
        have a2 := (I2 t tI _ d2.hasDerivAt).1
        rw [e, mul_sub]
        simp only [hδ]
        linarith
      have e : deriv u t = (deriv δ t * t - δ t)/t^2 := by
        have k := dd.hasDerivAt.mul (hasDerivAt_inv tp.ne')
        rw [show u = fun x => δ x * x⁻¹ from rfl]
        refine k.deriv.trans ?_
        field_simp
        ring
      rw [e]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    have ua : u a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg aZ.2 (inv_nonneg.2 a0.le)
    have ub : 0 < u t1 := by
      refine mul_pos (by simp only [hδ]; linarith) (inv_pos.2 (a0.trans_le at1))
    linarith
  intro t ht
  exact le_antisymm (main S1 S2 K1 K2 l1 l2 p2 p1 I1 I2 eq t ht) (main S2 S1 K2 K1 l2 l1 p1 p2 I2 I1 eq.symm t ht)

/-! ## 2. Theorem D -/

/-- the minimising label (the smallest one); at t <= 0 the label of s is s -/
noncomputable def lab (F L : ℝ → ℝ) (t s : ℝ) : ℝ := if t ≤ 0 then s else rmin F L t s
/-- the value difference of the label chosen at (t,x): Z(t, g(r^2)) -/
noncomputable def val (g F L : ℝ → ℝ) (t x : ℝ) : ℝ :=
  g ((lab F L t (sqrt x))^2) / (1 + t * g ((lab F L t (sqrt x))^2)/2)

/-- the limit of the game, lam(t,x) -/
noncomputable def lamX (g : ℝ → ℝ) (t x : ℝ) : ℝ := val g (LIM.Fc g) Lq t x
/-- the planner's z(t,x) = du_2/dx -/
noncomputable def zX (g : ℝ → ℝ) (t x : ℝ) : ℝ := val g (Fp g) Lp t x

lemma lab_nonneg (h : Flux g f L F) (t : ℝ) {s : ℝ} (s0 : 0 ≤ s) : 0 ≤ lab F L t s := by
  unfold lab
  split
  · exact s0
  · rename_i c
    exact (rmin_min h (not_le.1 c).ne' s0).1.1

lemma lab_mono (h : Flux g f L F) (G : Cost g) (t : ℝ) : MonotoneOn (lab F L t) (Ici 0) := by
  intro a ha b hb ab
  unfold lab
  split
  · exact ab
  rename_i c
  have t0 := not_le.1 c
  rcases ab.eq_or_lt with e | e
  · rw [e]
  exact (M2 h G t0 ha e (rmin_min h t0.ne' ha) (rmin_min h t0.ne' hb)).le

lemma val_range (G : Cost g) {t v : ℝ} (t0 : 0 ≤ t) :
    0 ≤ g v / (1 + t * g v/2) ∧ (0 ≤ v → g v / (1 + t * g v/2) ≤ g 0) := by
  have p := G.pos v
  have d : 1 ≤ 1 + t * g v/2 := by have := mul_nonneg t0 p.le; linarith
  exact ⟨div_nonneg p.le (by linarith), fun v0 => (div_le_self p.le d).trans (G.anti v0)⟩

lemma Z_le {t a b : ℝ} (t0 : 0 ≤ t) (a0 : 0 < a) (ab : a ≤ b) : a/(1+t*a/2) ≤ b/(1+t*b/2) := by
  have b0 : 0 < b := a0.trans_le ab
  have p := mul_nonneg t0 a0.le
  have q := mul_nonneg t0 b0.le
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma Z_inj {t a b : ℝ} (t0 : 0 ≤ t) (a0 : 0 < a) (b0 : 0 < b) (e : a/(1+t*a/2) = b/(1+t*b/2)) : a = b := by
  have p := mul_nonneg t0 a0.le
  have q := mul_nonneg t0 b0.le
  have p' : (0:ℝ) < 1+t*a/2 := by linarith
  have q' : (0:ℝ) < 1+t*b/2 := by linarith
  rw [div_eq_div_iff p'.ne' q'.ne'] at e
  linear_combination e

lemma val_bounds (h : Flux g f L F) (G : Cost g) {t : ℝ} (t0 : 0 ≤ t) (x : ℝ) :
    0 ≤ val g F L t x ∧ val g F L t x ≤ g 0 :=
  ⟨(val_range G t0).1, (val_range G t0).2 (sq_nonneg _)⟩

lemma val_anti (h : Flux g f L F) (G : Cost g) {t : ℝ} (t0 : 0 ≤ t) : Antitone (val g F L t) := by
  intro a b ab
  have s := sqrt_le_sqrt ab
  have l := lab_mono h G t (sqrt_nonneg a) (sqrt_nonneg b) s
  have l0 := lab_nonneg h t (sqrt_nonneg a)
  unfold val
  exact Z_le t0 (G.pos _) (G.anti (pow_le_pow_left₀ l0 l 2))

lemma lab_meas (h : Flux g f L F) {s : ℝ} (s0 : 0 ≤ s) : Measurable fun t => lab F L t s := by
  refine measurable_of_restrict_of_restrict_compl (s := Iic (0:ℝ)) measurableSet_Iic ?_ ?_
  · have e : (fun t : Iic (0:ℝ) => lab F L t s) = fun _ => s := by
      funext t
      exact if_pos (mem_Iic.1 t.2)
    show Measurable (fun t : Iic (0:ℝ) => lab F L t s)
    rw [e]; exact measurable_const
  · have pos : ∀ t : ((Iic (0:ℝ))ᶜ : Set ℝ), 0 < (t:ℝ) := fun t => not_le.1 t.2
    have e : (fun t : ((Iic (0:ℝ))ᶜ : Set ℝ) => lab F L t s) = fun t : ((Iic (0:ℝ))ᶜ : Set ℝ) => rmin F L (t:ℝ) s := by
      funext t
      exact if_neg (not_le.2 (pos t))
    show Measurable (fun t : ((Iic (0:ℝ))ᶜ : Set ℝ) => lab F L t s)
    rw [e]
    refine LowerSemicontinuous.measurable (lowerSemicontinuous_iff_isClosed_preimage.2 fun c => ?_)
    refine IsSeqClosed.isClosed fun u t hu lim => ?_
    have tl : Tendsto (fun n => ((u n : ((Iic (0:ℝ))ᶜ : Set ℝ)) : ℝ)) atTop (𝓝 (t:ℝ)) :=
      (continuous_subtype_val.tendsto _).comp lim
    have m : ∀ n, IsMin F L (u n) s (rmin F L (u n) s) := fun n => rmin_min h (pos _).ne' s0
    obtain ⟨a, _, φ, φm, al⟩ := isCompact_Icc.tendsto_subseq (fun n => (m n).1)
    have ma : IsMin F L t s a := isMin_limit h (pos t).ne' al (tl.comp φm.tendsto_atTop) tendsto_const_nhds
      (Eventually.of_forall fun n => m (φ n))
    have ac : a ≤ c := le_of_tendsto al (Eventually.of_forall fun n => hu (φ n))
    exact (rmin_le h (pos t).ne' ma).trans ac

lemma val_meas (h : Flux g f L F) (G : Cost g) (x : ℝ) : Measurable fun t => val g F L t x := by
  have l := lab_meas h (sqrt_nonneg x)
  have gl : Measurable fun t => g ((lab F L t (sqrt x))^2) := G.cont.measurable.comp (l.pow_const 2)
  exact gl.div ((measurable_const.add ((measurable_id.mul gl).div_const 2)))

/-! ### the error on the lattice -/

/-- (1/N) sum_n |lam_n(t) - z(t,n/M)| -/
noncomputable def err (g : ℝ → ℝ) (M : ℕ) (t : ℝ) : ℝ :=
  (∑ n ∈ range (M+1), |LIM.lam g M n t - zX g t ((n:ℝ)/M)|)/((M:ℝ)+1)
/-- int_0^1 |lam(t,x) - z(t,x)| dx -/
noncomputable def gapX (g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x in (0:ℝ)..1, |lamX g t x - zX g t x|

/-- **Theorem F** (L20): the lattice converges to lam(t,x) in L^1(0,1), uniformly for t <= T -/
def ThmF (g : ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∀ᶠ M : ℕ in atTop, ∀ t ∈ Icc 0 T,
    ∫ x in (0:ℝ)..1, |LIM.lam g M ⌊x * M⌋₊ t - lamX g t x| ≤ e

lemma int_floor {M : ℕ} (M0 : 0 < M) (φ : ℕ → ℝ) :
    IntervalIntegrable (fun x : ℝ => φ ⌊x * M⌋₊) volume 0 1 ∧
    ∫ x in (0:ℝ)..1, φ ⌊x * M⌋₊ = (∑ n ∈ range M, φ n)/M := by
  have Mr : (0:ℝ) < M := by exact_mod_cast M0
  set a : ℕ → ℝ := fun k => (k:ℝ)/M with ha
  have le : ∀ k, a k ≤ a (k+1) := fun k => by
    simp only [ha]; push_cast; exact div_le_div_of_nonneg_right (by linarith) Mr.le
  have ae : ∀ k, ∀ᵐ x, x ∈ uIoc (a k) (a (k+1)) → φ ⌊x * M⌋₊ = φ k := by
    intro k
    have ne : ∀ᵐ x : ℝ, x ≠ a (k+1) := by
      rw [ae_iff]; simp
    filter_upwards [ne] with x xne hx
    rw [uIoc_of_le (le k)] at hx
    have x2 : x < a (k+1) := lt_of_le_of_ne hx.2 xne
    have h1 : (k:ℝ) < x * M := by
      have := hx.1; simp only [ha] at this
      rwa [div_lt_iff₀ Mr] at this
    have h2 : x * M < k+1 := by
      simp only [ha] at x2; push_cast at x2
      rwa [lt_div_iff₀ Mr] at x2
    rw [(Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) h1.le)).2 ⟨h1.le, h2⟩]
  have ii : ∀ k < M, IntervalIntegrable (fun x : ℝ => φ ⌊x * M⌋₊) volume (a k) (a (k+1)) := fun k _ => by
    refine (intervalIntegrable_const (c := φ k)).congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 ?_
    filter_upwards [ae k] with x hx m
    exact (hx m).symm
  have each : ∀ k, ∫ x in (a k)..(a (k+1)), φ ⌊x * M⌋₊ = φ k / M := fun k => by
    rw [intervalIntegral.integral_congr_ae (ae k), intervalIntegral.integral_const, smul_eq_mul]
    simp only [ha]; push_cast; field_simp; ring
  have a0 : a 0 = 0 := by simp [ha]
  have aM : a M = 1 := by simp [ha, Mr.ne']
  refine ⟨?_, ?_⟩
  · have := IntervalIntegrable.trans_iterate (a := a) (n := M) ii
    rwa [a0, aM] at this
  · have := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := M) ii
    rw [a0, aM] at this
    rw [← this, sum_congr rfl (fun k _ => each k), ← sum_div]

lemma lam_range (G : Cost g) (M n : ℕ) {t : ℝ} (t0 : 0 ≤ t) : 0 ≤ LIM.lam g M n t ∧ LIM.lam g M n t ≤ g 0 := by
  refine ⟨(lam_pos G M n t).le, (lam_le G M n t0).trans ?_⟩
  have p := (G.pos 0).le
  unfold Exit.Zt
  refine div_le_self p ?_
  have := mul_nonneg p t0
  linarith

lemma lamF_anti (G : Cost g) (M : ℕ) {t : ℝ} (t0 : 0 ≤ t) : Antitone fun x : ℝ => LIM.lam g M ⌊x * M⌋₊ t :=
  fun a b ab => lam_anti G M (Nat.floor_le_floor (mul_le_mul_of_nonneg_right ab (Nat.cast_nonneg _))) t0

lemma err_bounds (G : Cost g) (M : ℕ) {t : ℝ} (t0 : 0 ≤ t) : 0 ≤ err g M t ∧ err g M t ≤ g 0 := by
  have h := flux_plan G
  have N0 : (0:ℝ) < (M:ℝ)+1 := by positivity
  refine ⟨div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) N0.le, ?_⟩
  unfold err
  rw [div_le_iff₀ N0]
  have each : ∀ n ∈ range (M+1), |LIM.lam g M n t - zX g t ((n:ℝ)/M)| ≤ g 0 := fun n _ => by
    have a := lam_range G M n t0
    have b : 0 ≤ zX g t ((n:ℝ)/M) ∧ zX g t ((n:ℝ)/M) ≤ g 0 := val_bounds h G t0 _
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  refine (sum_le_card_nsmul _ _ _ each).trans (le_of_eq ?_)
  rw [card_range, nsmul_eq_mul]; push_cast; ring

/-- under Theorem F the lattice error tends to int |lam - z|, uniformly in t -/
lemma err_lim (G : Cost g) {T : ℝ} (F_ : ThmF g T) {e : ℝ} (e0 : 0 < e) :
    ∀ᶠ M : ℕ in atTop, ∀ t ∈ Icc 0 T, |err g M t - gapX g t| ≤ e := by
  have hp := flux_plan G
  have hg := flux_game G
  have g0 := G.pos 0
  have big : ∀ᶠ M : ℕ in atTop, 4 * g 0 / e ≤ (M:ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [F_ (e/2) (by linarith), big, eventually_gt_atTop 0] with M hF hM M0 t ht
  have t0 : 0 ≤ t := ht.1
  have Mr : (0:ℝ) < M := by exact_mod_cast M0
  have gM : g 0 / M ≤ e/4 := by
    rw [div_le_iff₀ Mr]
    rw [div_le_iff₀ e0] at hM
    linarith
  set c : ℕ → ℝ := fun n => |LIM.lam g M n t - zX g t ((n:ℝ)/M)| with hc
  have cb : ∀ n, 0 ≤ c n ∧ c n ≤ g 0 := fun n => by
    refine ⟨abs_nonneg _, ?_⟩
    have a := lam_range G M n t0
    have b : 0 ≤ zX g t ((n:ℝ)/M) ∧ zX g t ((n:ℝ)/M) ≤ g 0 := val_bounds hp G t0 _
    simp only [hc]
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  -- (M+1) against M
  have s1 : |err g M t - (∑ n ∈ range M, c n)/M| ≤ e/4 := by
    set S := ∑ n ∈ range M, c n with hS
    have S0 : 0 ≤ S := sum_nonneg fun n _ => (cb n).1
    have SM : S ≤ M * g 0 := by
      refine (sum_le_card_nsmul _ _ _ fun n _ => (cb n).2).trans (le_of_eq ?_)
      rw [card_range, nsmul_eq_mul]
    have ee : err g M t - S/M = (M * c M - S)/(M*((M:ℝ)+1)) := by
      unfold err
      rw [sum_range_succ, ← hS]
      field_simp
      simp only [hc, div_self Mr.ne']
      try ring
    have num : |(M:ℝ) * c M - S| ≤ M * g 0 := by
      have a := mul_le_mul_of_nonneg_left (cb M).2 Mr.le
      have b := mul_nonneg Mr.le (cb M).1
      rw [abs_le]; constructor <;> linarith
    rw [ee, abs_div, abs_of_pos (show (0:ℝ) < M*((M:ℝ)+1) by positivity), div_le_iff₀ (by positivity)]
    refine num.trans ?_
    have h1 : g 0 ≤ e/4 * ((M:ℝ)+1) := by
      rw [div_le_iff₀ Mr] at gM
      have : e/4 * M ≤ e/4 * ((M:ℝ)+1) := by
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have := mul_le_mul_of_nonneg_left h1 Mr.le
    linarith
  -- the sum is the integral of the step function
  obtain ⟨ic, vc⟩ := int_floor M0 c
  set z : ℝ → ℝ := fun x => zX g t x with hz
  have zanti : Antitone z := val_anti hp G t0
  have lanti : Antitone fun x => lamX g t x := val_anti hg G t0
  set zs : ℝ → ℝ := fun x => z ((⌊x * M⌋₊ : ℝ)/M) with hzs
  obtain ⟨izs, _⟩ := int_floor M0 (fun n => z ((n:ℝ)/M))
  obtain ⟨iz1, vz1⟩ := int_floor M0 (fun n => z ((n:ℝ)/M) - z (((n:ℝ)+1)/M))
  have iL : IntervalIntegrable (fun x : ℝ => LIM.lam g M ⌊x * M⌋₊ t) volume 0 1 := (lamF_anti G M t0).intervalIntegrable
  have il : IntervalIntegrable (fun x => lamX g t x) volume 0 1 := lanti.intervalIntegrable
  have iz : IntervalIntegrable z volume 0 1 := zanti.intervalIntegrable
  have d1 : IntervalIntegrable (fun x : ℝ => |LIM.lam g M ⌊x * M⌋₊ t - lamX g t x|) volume 0 1 := (iL.sub il).abs
  have d2 : IntervalIntegrable (fun x => |zs x - z x|) volume 0 1 := (izs.sub iz).abs
  have d3 : IntervalIntegrable (fun x => |lamX g t x - z x|) volume 0 1 := (il.sub iz).abs
  have s2 : ∫ x in (0:ℝ)..1, |zs x - z x| ≤ g 0 / M := by
    have le : ∫ x in (0:ℝ)..1, |zs x - z x|
        ≤ ∫ x in (0:ℝ)..1, (fun n : ℕ => z ((n:ℝ)/M) - z (((n:ℝ)+1)/M)) ⌊x * M⌋₊ := by
      refine intervalIntegral.integral_mono_on zero_le_one d2 iz1 fun x hx => ?_
      have x0 : 0 ≤ x * M := mul_nonneg hx.1 Mr.le
      have f1 : (⌊x * M⌋₊ : ℝ)/M ≤ x := by
        rw [div_le_iff₀ Mr]; exact Nat.floor_le x0
      have f2 : x ≤ ((⌊x * M⌋₊ : ℝ)+1)/M := by
        rw [le_div_iff₀ Mr]; exact (Nat.lt_floor_add_one _).le
      have a := zanti f1
      have b := zanti f2
      simp only [hzs]
      rw [abs_of_nonneg (by linarith)]
      linarith
    rw [vz1] at le
    refine le.trans (div_le_div_of_nonneg_right ?_ Mr.le)
    have tel : ∑ n ∈ range M, (z ((n:ℝ)/M) - z (((n:ℝ)+1)/M)) = z 0 - z 1 := by
      have := sum_range_sub' (fun n => z ((n:ℝ)/M)) M
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div, div_self Mr.ne'] at this
      exact this
    have a : z 0 ≤ g 0 := (val_bounds hp G t0 0).2
    have b : 0 ≤ z 1 := (val_bounds hp G t0 1).1
    rw [tel]; linarith
  have s3 : |(∑ n ∈ range M, c n)/M - gapX g t| ≤ e/2 + g 0 / M := by
    rw [← vc]
    unfold gapX
    rw [← intervalIntegral.integral_sub ic d3]
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    have le : ∫ x in (0:ℝ)..1, abs (c ⌊x * M⌋₊ - abs (lamX g t x - z x))
        ≤ ∫ x in (0:ℝ)..1, (|LIM.lam g M ⌊x * M⌋₊ t - lamX g t x| + |zs x - z x|) := by
      refine intervalIntegral.integral_mono_on zero_le_one (ic.sub d3).abs (d1.add d2) fun x _ => ?_
      simp only [hc, hzs, hz]
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
      have e : LIM.lam g M ⌊x * M⌋₊ t - zX g t ((⌊x * M⌋₊ : ℝ)/M) - (lamX g t x - zX g t x)
          = (LIM.lam g M ⌊x * M⌋₊ t - lamX g t x) - (zX g t ((⌊x * M⌋₊ : ℝ)/M) - zX g t x) := by ring
      rw [e]
      exact abs_sub _ _
    rw [intervalIntegral.integral_add d1 d2] at le
    have := hF t ht
    linarith
  have := abs_sub_le (err g M t) ((∑ n ∈ range M, c n)/M) (gapX g t)
  linarith

lemma err_meas (G : Cost g) (M : ℕ) : Measurable fun t => err g M t :=
  (Finset.measurable_sum _ fun n _ => ((lam_cont G M n).measurable.sub
    (val_meas (flux_plan G) G _)).abs).div_const _

/-- (a) holds iff int_0^T int_0^1 |lam - z| = 0 -/
lemma err_tendsto (G : Cost g) {T : ℝ} (T0 : 0 < T) (F_ : ThmF g T) :
    IntervalIntegrable (gapX g) volume 0 T ∧
    Tendsto (fun M => ∫ t in (0:ℝ)..T, err g M t) atTop (𝓝 (∫ t in (0:ℝ)..T, gapX g t)) := by
  have I : uIoc (0:ℝ) T = Ioc 0 T := uIoc_of_le T0.le
  have pt : ∀ t ∈ Ioc 0 T, Tendsto (fun M => err g M t) atTop (𝓝 (gapX g t)) := by
    intro t ht
    refine Metric.tendsto_nhds.2 fun e e0 => ?_
    filter_upwards [err_lim G F_ (half_pos e0)] with M h
    rw [Real.dist_eq]
    exact (h t (Ioc_subset_Icc_self ht)).trans_lt (half_lt_self e0)
  have am : AEStronglyMeasurable (gapX g) (volume.restrict (Ioc 0 T)) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun M => (err_meas G M).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall pt))
  have bd : ∀ t ∈ Ioc 0 T, ‖gapX g t‖ ≤ g 0 := by
    intro t ht
    have nonneg : 0 ≤ gapX g t := intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
    rw [Real.norm_of_nonneg nonneg]
    exact le_of_tendsto (pt t ht) (Eventually.of_forall fun M => (err_bounds G M ht.1.le).2)
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff, I]
    exact Integrable.mono' (integrable_const (g 0)) am ((ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall bd))
  · refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => g 0)
      (Eventually.of_forall fun M => (err_meas G M).aestronglyMeasurable)
      (Eventually.of_forall fun M => Eventually.of_forall fun t ht => ?_)
      intervalIntegrable_const (Eventually.of_forall fun t ht => pt t (I ▸ ht))
    rw [I] at ht
    have a := err_bounds G M ht.1.le
    rw [Real.norm_of_nonneg a.1]; exact a.2

/-! ### (c): one critical label -/

/-- the condition (c): no y in (0,1) where the characteristics cross before T below share one -/
def CondC (g g' : ℝ → ℝ) (T : ℝ) : Prop :=
  ¬ ∃ y ∈ Ioo (0:ℝ) 1, g y + 2*y*g' y < 0 ∧ 2/(-g y - 2*y*g' y) < T ∧
    y * (1 + g y * (2/(-g y - 2*y*g' y))/2)^2 < 1

/-- (b): the planner has one minimiser everywhere in (0,T) x (share in (0,1)); z is then continuous -/
def Unique (g : ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ t ∈ Ioo 0 T, ∀ s ∈ Ioo (0:ℝ) 1, ∀ a b, IsMin (Fp g) Lp t s a → IsMin (Fp g) Lp t s b → a = b

lemma Xc_der {g' : ℝ → ℝ} (gd : ∀ y ∈ Ioo (0:ℝ) 1, HasDerivAt g (g' y) y) (t : ℝ) {ρ : ℝ} (r0 : 0 < ρ)
    (r1 : ρ < 1) : HasDerivAt (Xc g t) (1 + t * (g (ρ^2) + 2*ρ^2*g' (ρ^2))/2) ρ := by
  have y : ρ^2 ∈ Ioo (0:ℝ) 1 := ⟨by positivity, by nlinarith⟩
  have d := (gd _ y).comp ρ (hasDerivAt_pow 2 ρ)
  have k := (hasDerivAt_id ρ).mul (((d.const_mul t).div_const 2).const_add 1)
  refine k.congr_deriv ?_
  simp only [id_eq, Function.comp]; push_cast; ring

lemma one_label {g' : ℝ → ℝ} (G : Cost g) (gd : ∀ y ∈ Ioo (0:ℝ) 1, HasDerivAt g (g' y) y) {T : ℝ}
    (C : CondC g g' T) {t s r1 r2 : ℝ} (ht : t ∈ Ioo 0 T) (s1 : s < 1) (p1 : 0 < r1) (p2 : 0 < r2)
    (e1 : Xc g t r1 = s) (e2 : Xc g t r2 = s) : r1 = r2 := by
  have cont : Continuous (Xc g t) := continuous_id.mul (continuous_const.add
    ((continuous_const.mul (G.cont.comp (continuous_pow 2))).div_const 2))
  have le : ∀ r : ℝ, 0 < r → r ≤ Xc g t r := fun r r0 => by
    have := mul_nonneg ht.1.le (G.pos (r^2)).le
    unfold Xc
    exact le_mul_of_one_le_right r0.le (by linarith)
  have dpos : ∀ ρ, 0 < ρ → ρ < 1 → Xc g t ρ = s → 0 < 1 + t * (g (ρ^2) + 2*ρ^2*g' (ρ^2))/2 := by
    intro ρ r0 r1 eq
    by_cases c : 0 ≤ g (ρ^2) + 2*ρ^2*g' (ρ^2)
    · have := mul_nonneg ht.1.le c; linarith
    have c' := not_le.1 c
    have y : ρ^2 ∈ Ioo (0:ℝ) 1 := ⟨by positivity, by nlinarith⟩
    set ty := 2/(-g (ρ^2) - 2*ρ^2*g' (ρ^2)) with hty
    have den : 0 < -g (ρ^2) - 2*ρ^2*g' (ρ^2) := by linarith
    by_cases lt : t < ty
    · rw [hty, lt_div_iff₀ den] at lt
      linarith
    exfalso
    have le' := not_lt.1 lt
    refine C ⟨ρ^2, y, c', lt_of_le_of_lt le' ht.2, ?_⟩
    have X1 : Xc g ty ρ < 1 := by
      refine lt_of_le_of_lt ?_ (eq ▸ s1 : Xc g t ρ < 1)
      unfold Xc
      have := mul_le_mul_of_nonneg_right le' (G.pos (ρ^2)).le
      exact mul_le_mul_of_nonneg_left (by linarith) r0.le
    have ty0 : 0 ≤ ty := (div_pos two_pos den).le
    have X0 : 0 ≤ Xc g ty ρ := by
      have := mul_nonneg ty0 (G.pos (ρ^2)).le
      exact mul_nonneg r0.le (by linarith)
    have sq : Xc g ty ρ ^ 2 < 1 := by nlinarith
    have e : ρ^2 * (1 + g (ρ^2) * ty/2)^2 = Xc g ty ρ ^ 2 := by unfold Xc; ring
    rw [← hty, e]; exact sq
  have no : ∀ a b : ℝ, 0 < a → 0 < b → Xc g t a = s → Xc g t b = s → ¬ a < b := by
    intro a b a0 b0 ea eb ab
    have a1 : a < 1 := (le a a0).trans_lt (ea ▸ s1)
    have b1 : b < 1 := (le b b0).trans_lt (eb ▸ s1)
    have sl := hasDerivAt_iff_tendsto_slope.1 (Xc_der gd t a0 a1)
    have right : ∀ᶠ u in 𝓝[>] a, s < Xc g t u := by
      have h1 := (sl.mono_left (nhdsWithin_mono a (show Ioi a ⊆ {a}ᶜ from fun u hu => ne_of_gt hu))).eventually
        (eventually_gt_nhds (dpos a a0 a1 ea))
      filter_upwards [h1, self_mem_nhdsWithin] with u hu (au : a < u)
      rw [slope_def_field, ea] at hu
      have := (div_pos_iff_of_pos_right (sub_pos.2 au)).1 hu
      linarith
    obtain ⟨u, au, hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 right
    have au' : a < u := au
    have ub : u < b := by
      by_contra c
      have : s < Xc g t b := hu ⟨ab, not_lt.1 c⟩
      linarith
    set Zs := Icc u b ∩ Xc g t ⁻¹' Iic s with hZ
    have Zc : IsClosed Zs := isClosed_Icc.inter (isClosed_Iic.preimage cont)
    have Zne : Zs.Nonempty := ⟨b, ⟨ub.le, le_rfl⟩, eb.le⟩
    have Zb : BddBelow Zs := ⟨u, fun v hv => hv.1.1⟩
    set c := sInf Zs with hc
    have cZ : c ∈ Zs := Zc.csInf_mem Zne Zb
    have ac : a < c := au'.trans_le cZ.1.1
    have before : ∀ v ∈ Ioo a c, s < Xc g t v := by
      intro v hv
      by_cases q : v ≤ u
      · exact hu ⟨hv.1, q⟩
      by_contra d
      have : v ∈ Zs := ⟨⟨(not_le.1 q).le, hv.2.le.trans cZ.1.2⟩, not_lt.1 d⟩
      exact absurd (csInf_le Zb this) (not_le.2 hv.2)
    have ec : Xc g t c = s := by
      refine le_antisymm cZ.2 ?_
      have ne : (𝓝[Ioo a c] c).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo ac.ne]
        exact ⟨ac.le, le_rfl⟩
      exact ge_of_tendsto (cont.continuousWithinAt (s := Ioo a c) (x := c))
        (eventually_nhdsWithin_of_forall fun v hv => (before v hv).le)
    have c0 : 0 < c := a0.trans ac
    have c1 : c < 1 := (le c c0).trans_lt (ec ▸ s1)
    have sl2 := hasDerivAt_iff_tendsto_slope.1 (Xc_der gd t c0 c1)
    have h2 := (sl2.mono_left (nhdsWithin_mono c (show Iio c ⊆ {c}ᶜ from fun v hv => ne_of_lt hv))).eventually
      (eventually_gt_nhds (dpos c c0 c1 ec))
    obtain ⟨v, hv, vI⟩ := (h2.and (Ioo_mem_nhdsLT ac)).exists
    rw [slope_def_field, ec] at hv
    have neg : v - c < 0 := sub_neg.2 vI.2
    have := (div_pos_iff.1 hv)
    rcases this with ⟨_, k⟩ | ⟨k, _⟩
    · linarith
    · linarith [before v vI]
  exact le_antisymm (not_lt.1 (no _ _ p2 p1 e2 e1)) (not_lt.1 (no _ _ p1 p2 e1 e2))

/-- under (c) the game and the planner choose the same label -/
lemma same_label {g' : ℝ → ℝ} (G : Cost g) (gd : ∀ y ∈ Ioo (0:ℝ) 1, HasDerivAt g (g' y) y) {T : ℝ}
    (C : CondC g g' T) {t s a b : ℝ} (ht : t ∈ Ioo 0 T) (s0 : 0 < s) (s1 : s < 1)
    {f1 L1 F1 f2 L2 F2 : ℝ → ℝ} (h1 : Flux g f1 L1 F1) (h2 : Flux g f2 L2 F2) (ma : IsMin F1 L1 t s a)
    (mb : IsMin F2 L2 t s b) : a = b := by
  have p := M1 h1 G ht.1 s0 ma
  have q := M1 h2 G ht.1 s0 mb
  exact one_label G gd C ht s1 p.1 q.1 p.2.2.symm q.2.2.symm

theorem c_b {g' : ℝ → ℝ} (G : Cost g) (gd : ∀ y ∈ Ioo (0:ℝ) 1, HasDerivAt g (g' y) y) {T : ℝ}
    (C : CondC g g' T) : Unique g T := fun t ht s hs a b ma mb =>
  same_label G gd C ht hs.1 hs.2 (flux_plan G) (flux_plan G) ma mb

theorem c_gap {g' : ℝ → ℝ} (G : Cost g) (gd : ∀ y ∈ Ioo (0:ℝ) 1, HasDerivAt g (g' y) y) {T : ℝ}
    (C : CondC g g' T) {t : ℝ} (t0 : 0 ≤ t) (tT : t < T) : gapX g t = 0 := by
  have hg := flux_game G
  have hp := flux_plan G
  have eq : ∀ x ∈ Ioo (0:ℝ) 1, lamX g t x = zX g t x := by
    intro x hx
    have e : lab (LIM.Fc g) Lq t (sqrt x) = lab (Fp g) Lp t (sqrt x) := by
      unfold lab
      split
      · rfl
      rename_i c
      have tp := not_le.1 c
      have s0 : 0 < sqrt x := sqrt_pos.2 hx.1
      have s1 : sqrt x < 1 := by
        rw [← sqrt_one]; exact sqrt_lt_sqrt hx.1.le hx.2
      exact same_label G gd C ⟨tp, tT⟩ s0 s1 hg hp (rmin_min hg tp.ne' s0.le) (rmin_min hp tp.ne' s0.le)
    unfold lamX zX val
    rw [e]
  unfold gapX
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
  rw [eq x hx, sub_self, abs_zero]

/-! ### (b) implies (c) -/

theorem b_c {g' : ℝ → ℝ} (G : Cost g) (gd : ∀ y ∈ Ioo (0:ℝ) 1, HasDerivAt g (g' y) y) {T : ℝ}
    (U : Unique g T) : CondC g g' T := by
  rintro ⟨y, hy, neg, tyT, sh⟩
  have h := flux_plan G
  set ty := 2/(-g y - 2*y*g' y) with hty
  have den : 0 < -g y - 2*y*g' y := by linarith
  have ty0 : 0 < ty := div_pos two_pos den
  set r := sqrt y with hr
  have r0 : 0 < r := sqrt_pos.2 hy.1
  have r1 : r < 1 := by rw [← sqrt_one]; exact sqrt_lt_sqrt hy.1.le hy.2
  have r2 : r^2 = y := sq_sqrt hy.1.le
  have Xty : Xc g ty r < 1 := by
    have e : y * (1 + g y * ty/2)^2 = Xc g ty r ^ 2 := by
      unfold Xc; rw [r2, ← r2]; ring
    rw [e] at sh
    have : 0 ≤ Xc g ty r := by
      have := mul_nonneg ty0.le (G.pos (r^2)).le
      exact mul_nonneg r0.le (by linarith)
    nlinarith
  have Xt : Continuous fun t => Xc g t r := continuous_const.mul (continuous_const.add
    ((continuous_id.mul continuous_const).div_const 2))
  obtain ⟨t1, ⟨X1, t1T⟩, tt1⟩ : ∃ t1, (Xc g t1 r < 1 ∧ t1 < T) ∧ ty < t1 := by
    have a : ∀ᶠ t in 𝓝[>] ty, Xc g t r < 1 ∧ t < T :=
      nhdsWithin_le_nhds ((Xt.continuousAt.eventually (eventually_lt_nhds Xty)).and (eventually_lt_nhds tyT))
    exact (a.and self_mem_nhdsWithin).exists
  have t10 : 0 < t1 := ty0.trans tt1
  have Xr : ∀ t : ℝ, 0 ≤ t → r ≤ Xc g t r := fun t t0 => by
    have := mul_nonneg t0 (G.pos (r^2)).le
    exact le_mul_of_one_le_right r0.le (by linarith)
  -- r is not a minimiser at t1
  have notmin : ¬ IsMin (Fp g) Lp t1 (Xc g t1 r) r := by
    intro m
    set s := Xc g t1 r with hs
    have rs : r < s := (M1 h G t10 (r0.trans_le (Xr t1 t10.le)) m).2.1
    have dneg : 1 + t1 * (g (r^2) + 2*r^2*g' (r^2))/2 < 0 := by
      rw [r2]
      have := mul_lt_mul_of_pos_right tt1 den
      have e : ty * (-g y - 2*y*g' y) = 2 := by rw [hty]; exact div_mul_cancel₀ _ den.ne'
      linarith
    have sl := hasDerivAt_iff_tendsto_slope.1 (Xc_der gd t1 r0 r1)
    have right : ∀ᶠ u in 𝓝[>] r, Xc g t1 u < s ∧ u < s := by
      have h1 := (sl.mono_left (nhdsWithin_mono r (show Ioi r ⊆ {r}ᶜ from fun u hu => ne_of_gt hu))).eventually
        (eventually_lt_nhds dneg)
      filter_upwards [h1, self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds rs)] with u hu (au : r < u) us
      rw [slope_def_field, ← hs] at hu
      have := (div_neg_iff.1 hu)
      rcases this with ⟨_, k⟩ | ⟨k, _⟩
      · linarith
      · exact ⟨by linarith, us⟩
    obtain ⟨u, ru, hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 right
    have ru' : r < u := ru
    have us : u < s := (hu ⟨ru', le_rfl⟩).2
    have anti : StrictAntiOn (fun ρ => act (Fp g) Lp ρ t1 s) (Icc r u) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (act_cont h t1 s).continuousOn fun v hv => ?_
      rw [interior_Icc] at hv
      have v0 : 0 < v := r0.trans hv.1
      have vs : v < s := hv.2.trans us
      rw [(act_der h t10 v0 vs).deriv, sub_neg]
      refine h.mono (div_pos (mul_pos v0 (G.pos _)) two_pos) (div_pos (sub_pos.2 vs) t10) ?_
      have k := (hu ⟨hv.1, hv.2.le⟩).1
      show v * g (v^2) / 2 < (s - v) / t1
      rw [lt_div_iff₀ t10]
      unfold Xc at k
      linarith
    have k := anti ⟨le_rfl, ru'.le⟩ ⟨ru'.le, le_rfl⟩ ru'
    exact absurd (m.2 u ⟨(r0.trans ru').le, us.le⟩) (not_le.2 k)
  set Bs := {t : ℝ | t ∈ Ioc 0 t1 ∧ IsMin (Fp g) Lp t (Xc g t r) r} with hB
  have down : ∀ t ∈ Bs, ∀ t', 0 < t' → t' < t → t' ∈ Bs := by
    intro t ht t' t'0 tt
    refine ⟨⟨t'0, tt.le.trans ht.1.2⟩, ?_⟩
    have k := M3_min h t'0 tt ht.2
    have e : r + t'/t * (Xc g t r - r) = Xc g t' r := by
      have := ht.1.1.ne'
      unfold Xc; field_simp; ring
    rwa [e] at k
  have t1B : t1 ∉ Bs := fun q => notmin q.2
  set τ := sSup (insert 0 Bs) with hτ
  have bdd : BddAbove (insert 0 Bs) := ⟨t1, by
    rintro u (rfl | hu)
    · exact t10.le
    · exact hu.1.2⟩
  have τ0 : 0 ≤ τ := le_csSup bdd (mem_insert _ _)
  have τ1 : τ ≤ t1 := csSup_le (insert_nonempty _ _) (by
    rintro u (rfl | hu)
    · exact t10.le
    · exact hu.1.2)
  have key : ∀ᶠ t in 𝓝[>] τ, Sr (Fp g) Lp r t < 1 ∧ t < t1 := by
    have τt1 : τ < t1 := by
      refine lt_of_le_of_ne τ1 fun e => notmin ?_
      -- if tau = t1 then r minimises at t1 by closedness
      have cl : τ ∈ closure Bs := by
        have k := csSup_mem_closure (insert_nonempty (0:ℝ) Bs) bdd
        rw [← hτ, Set.insert_eq, closure_union, closure_singleton] at k
        rcases k with k | k
        · exact absurd (mem_singleton_iff.1 k) (e ▸ t10.ne')
        · exact k
      have ne : (𝓝[Bs] τ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 cl
      have := isMin_limit h (l := 𝓝[Bs] τ) (rn := fun _ => r) (tn := id) (sn := fun t => Xc g t r)
        (r := r) (t := τ) (s := Xc g τ r) (e ▸ t10.ne') tendsto_const_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
        (Xt.continuousAt.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun t ht => ht.2)
      rwa [e] at this
    have lt1 : ∀ᶠ t in 𝓝[>] τ, t < t1 := nhdsWithin_le_nhds (eventually_lt_nhds τt1)
    refine Eventually.and ?_ lt1
    rcases τ0.eq_or_lt with c | c
    · rw [← c]
      have lim : Tendsto (fun t : ℝ => r * (1 + t * g 0/2)) (𝓝[>] 0) (𝓝 r) := by
        have k : Continuous fun t : ℝ => r * (1 + t * g 0/2) :=
          continuous_const.mul (continuous_const.add ((continuous_id.mul continuous_const).div_const 2))
        have := k.tendsto 0
        simp only [zero_mul, zero_div, add_zero, mul_one] at this
        exact this.mono_left nhdsWithin_le_nhds
      filter_upwards [lim.eventually (eventually_lt_nhds r1), self_mem_nhdsWithin] with t a (t0 : 0 < t)
      exact (Sr_bounds h G t0 r0).2.trans_lt a
    · have τB : IsMin (Fp g) Lp τ (Xc g τ r) r := by
        have cl : τ ∈ closure Bs := by
          have k := csSup_mem_closure (insert_nonempty (0:ℝ) Bs) bdd
          rw [← hτ, Set.insert_eq, closure_union, closure_singleton] at k
          rcases k with k | k
          · exact absurd (mem_singleton_iff.1 k) c.ne'
          · exact k
        have ne : (𝓝[Bs] τ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 cl
        exact isMin_limit h (l := 𝓝[Bs] τ) (rn := fun _ => r) (tn := id) (sn := fun t => Xc g t r)
          (r := r) (t := τ) (s := Xc g τ r) c.ne' tendsto_const_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
          (Xt.continuousAt.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun t ht => ht.2)
      have Sτ : Sr (Fp g) Lp r τ = Xc g τ r :=
        Sr_eq h G c r0 ⟨r0.trans_le (Xr τ τ0), ⟨r, τB, le_rfl⟩, r, τB, le_rfl⟩
      have lt : Sr (Fp g) Lp r τ < 1 := by
        rw [Sτ]
        refine lt_of_le_of_lt ?_ X1
        unfold Xc
        have := mul_le_mul_of_nonneg_right τ1 (G.pos (r^2)).le
        exact mul_le_mul_of_nonneg_left (by linarith) r0.le
      have cont : ContinuousAt (Sr (Fp g) Lp r) τ :=
        (Sr_lip h G r0 (half_pos c)).continuousOn.continuousAt (Ici_mem_nhds (half_lt_self c))
      exact nhdsWithin_le_nhds (cont.eventually (eventually_lt_nhds lt))
  obtain ⟨t, ⟨S1, tt⟩, (τt : τ < t)⟩ := (key.and self_mem_nhdsWithin).exists
  have t0 : 0 < t := τ0.trans_lt τt
  have tB : t ∉ Bs := fun q => absurd (le_csSup bdd (mem_insert_of_mem _ q)) (not_le.2 τt)
  obtain ⟨S0, ⟨a, ma, ar⟩, b, mb, rb⟩ := Sr_btw h G t0 r0
  have ab := U t ⟨t0, tt.trans t1T⟩ _ ⟨S0, S1⟩ a b ma mb
  have ar' : a = r := le_antisymm ar (ab ▸ rb)
  rw [ar'] at ma
  have e := (M1 h G t0 S0 ma).2.2
  rw [e] at ma
  exact tB ⟨⟨t0, tt.le⟩, ma⟩

/-! ### a jump of z: the two limit functions differ -/

/-- if lam(t,.) = z(t,.) a.e., the extreme labels of the planner also minimise for the game -/
lemma both_min (G : Cost g) {t s : ℝ} (t0 : 0 < t) (s0 : 0 < s) (s1 : s < 1)
    (ae : ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), lamX g t x = zX g t x) :
    IsMin (LIM.Fc g) Lq t s (rmin (Fp g) Lp t s) ∧ IsMin (LIM.Fc g) Lq t s (rmax (Fp g) Lp t s) := by
  have hg := flux_game G
  have hp := flux_plan G
  -- good points in every interval of shares
  have good : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ u ∈ Ioo a b,
      IsMin (LIM.Fc g) Lq t u (rmin (Fp g) Lp t u) := by
    intro a b a0 ab b1
    have sub : Ioo (a^2) (b^2) ⊆ Ioo (0:ℝ) 1 := fun x hx =>
      ⟨lt_of_le_of_lt (sq_nonneg a) hx.1, hx.2.trans_le (by nlinarith)⟩
    have ne : volume (Ioo (a^2) (b^2)) ≠ 0 := by
      rw [Real.volume_Ioo, Ne, ENNReal.ofReal_eq_zero, not_le]
      nlinarith
    obtain ⟨x, hx, e⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae ne (ae_restrict_of_ae_restrict_of_subset sub ae)
    have x0 : 0 < x := (sub hx).1
    set u := sqrt x with hu
    have u0 : 0 < u := sqrt_pos.2 x0
    have au : a < u := by
      have := sqrt_lt_sqrt (sq_nonneg a) hx.1
      rwa [sqrt_sq a0] at this
    have ub : u < b := by
      have := sqrt_lt_sqrt x0.le hx.2
      rwa [sqrt_sq (a0.trans ab.le)] at this
    refine ⟨u, ⟨au, ub⟩, ?_⟩
    have mg := rmin_min hg t0.ne' u0.le
    have mp := rmin_min hp t0.ne' u0.le
    have lg : lab (LIM.Fc g) Lq t u = rmin (LIM.Fc g) Lq t u := if_neg (not_le.2 t0)
    have lp : lab (Fp g) Lp t u = rmin (Fp g) Lp t u := if_neg (not_le.2 t0)
    unfold lamX zX val at e
    rw [← hu, lg, lp] at e
    have ge := Z_inj t0.le (G.pos _) (G.pos _) e
    have c1 := (M1 hg G t0 u0 mg).2.2
    have c2 := (M1 hp G t0 u0 mp).2.2
    unfold Xc at c1 c2
    have pos : 0 < 1 + t * g ((rmin (Fp g) Lp t u)^2)/2 := by
      have := mul_nonneg t0.le (G.pos ((rmin (Fp g) Lp t u)^2)).le
      linarith
    rw [ge] at c1
    have eq := mul_right_cancel₀ pos.ne' (c1.symm.trans c2)
    rwa [eq] at mg
  -- approach s from one side and pass to the limit
  have lim : ∀ (u : ℕ → ℝ), Tendsto u atTop (𝓝 s) → (∀ n, 0 < u n ∧ u n < 1) →
      (∀ n, IsMin (LIM.Fc g) Lq t (u n) (rmin (Fp g) Lp t (u n))) →
      ∀ c : ℝ, (∀ a, (∃ φ : ℕ → ℕ, Tendsto (fun n => rmin (Fp g) Lp t (u (φ n))) atTop (𝓝 a)) →
        IsMin (Fp g) Lp t s a → a = c) → IsMin (LIM.Fc g) Lq t s c := by
    intro u ul ub um c uniq
    have mem : ∀ n, rmin (Fp g) Lp t (u n) ∈ Icc (0:ℝ) 1 := fun n => by
      have m := (rmin_min hp t0.ne' (ub n).1.le).1
      exact ⟨m.1, m.2.trans (ub n).2.le⟩
    obtain ⟨a, _, φ, φm, al⟩ := isCompact_Icc.tendsto_subseq mem
    have mp : IsMin (Fp g) Lp t s a := isMin_limit hp t0.ne' al tendsto_const_nhds (ul.comp φm.tendsto_atTop)
      (Eventually.of_forall fun n => rmin_min hp t0.ne' (ub (φ n)).1.le)
    have mg : IsMin (LIM.Fc g) Lq t s a := isMin_limit hg t0.ne' al tendsto_const_nhds (ul.comp φm.tendsto_atTop)
      (Eventually.of_forall fun n => um (φ n))
    rw [← uniq a ⟨φ, al⟩ mp]; exact mg
  have d0 : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  constructor
  · have ex : ∀ n : ℕ, ∃ u ∈ Ioo (Max.max 0 (s - 1/((n:ℝ)+1))) s,
        IsMin (LIM.Fc g) Lq t u (rmin (Fp g) Lp t u) := fun n => by
      have p : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
      exact good _ _ (le_max_left _ _) (max_lt s0 (by linarith)) s1.le
    choose u hu um using ex
    have u0 : ∀ n, 0 < u n := fun n => lt_of_le_of_lt (le_max_left _ _) (hu n).1
    have ul : Tendsto u atTop (𝓝 s) := by
      have low : Tendsto (fun n : ℕ => s - 1/((n:ℝ)+1)) atTop (𝓝 s) := by
        simpa using d0.const_sub s
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds
        (fun n => le_trans (le_max_right _ _) (hu n).1.le) (fun n => (hu n).2.le)
    refine lim u ul (fun n => ⟨u0 n, (hu n).2.trans s1⟩) um _ fun a ⟨φ, al⟩ ma => ?_
    refine le_antisymm (le_of_tendsto al (Eventually.of_forall fun n => ?_)) (rmin_le hp t0.ne' ma)
    exact (M2 hp G t0 (u0 _).le (hu _).2 (rmin_min hp t0.ne' (u0 _).le) (rmin_min hp t0.ne' s0.le)).le
  · have ex : ∀ n : ℕ, ∃ u ∈ Ioo s (Min.min 1 (s + 1/((n:ℝ)+1))),
        IsMin (LIM.Fc g) Lq t u (rmin (Fp g) Lp t u) := fun n => by
      have p : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
      exact good _ _ s0.le (lt_min s1 (by linarith)) (min_le_left _ _)
    choose u hu um using ex
    have u1 : ∀ n, u n < 1 := fun n => (hu n).2.trans_le (min_le_left _ _)
    have u0 : ∀ n, 0 < u n := fun n => s0.trans (hu n).1
    have ul : Tendsto u atTop (𝓝 s) := by
      have up : Tendsto (fun n : ℕ => s + 1/((n:ℝ)+1)) atTop (𝓝 s) := by
        simpa using d0.const_add s
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up
        (fun n => (hu n).1.le) (fun n => (hu n).2.le.trans (min_le_right _ _))
    refine lim u ul (fun n => ⟨u0 n, u1 n⟩) um _ fun a ⟨φ, al⟩ ma => ?_
    refine le_antisymm (le_rmax hp t0.ne' ma) (ge_of_tendsto al (Eventually.of_forall fun n => ?_))
    exact (M2 hp G t0 s0.le (hu _).1 (rmax_min hp t0.ne' s0.le) (rmin_min hp t0.ne' (u0 _).le)).le

/-- Phi_f is Lipschitz along a curve on a short interval -/
lemma Phi_lip (h : Flux g f L F) (G : Cost g) {t0 t1 K c : ℝ} (t00 : 0 < t0) (t01 : t0 ≤ t1) (c0 : 0 < c)
    (K0 : 0 ≤ K) {S : ℝ → ℝ} (lS : ∀ u ∈ Icc t0 t1, ∀ v ∈ Icc t0 t1, |S v - S u| ≤ K * |v - u|)
    (S01 : ∀ u ∈ Icc t0 t1, c * (1 + u * g 0/2) ≤ S u ∧ S u < 1)
    (short : (K + g 0/2)/t0 * (t1 - t0) ≤ c * g 1/4) :
    ∃ C : NNReal, LipschitzOnWith C (fun u => PhiF F L u (S u)) (Icc t0 t1) := by
  have g0 := G.pos 0
  have g1 := G.pos 1
  have g10 : g 1 ≤ g 0 := G.anti zero_le_one
  have c1 : c < 1 := by
    have m : t0 ∈ Icc t0 t1 := ⟨le_rfl, t01⟩
    have a := S01 t0 m
    have p := mul_nonneg t00.le g0.le
    have q := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 1 + t0 * g 0/2 by linarith) c0.le
    linarith [a.1, a.2]
  set qa := c * g 1/2 with hqa
  set qb := g 0/2 with hqb
  set lo := qa/2 with hlo
  set hi := qb + qa/2 with hhi
  have qa0 : 0 < qa := by positivity
  have lo0 : 0 < lo := by positivity
  have lohi : lo ≤ hi := by
    have : 0 ≤ qb := by positivity
    linarith
  set Cf := Max.max (|f lo|) (|f hi|) with hCf
  have Cf0 : 0 ≤ Cf := le_trans (abs_nonneg _) (le_max_left _ _)
  have fb : ∀ q ∈ Icc lo hi, ‖f q‖ ≤ Cf := fun q hq => by
    have a := h.mono.monotoneOn (mem_Ioi.2 lo0) (mem_Ioi.2 (lo0.trans_le hq.1)) hq.1
    have b := h.mono.monotoneOn (mem_Ioi.2 (lo0.trans_le hq.1)) (mem_Ioi.2 (lo0.trans_le lohi)) hq.2
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_trans (neg_le_neg (le_max_left _ _)) ((neg_abs_le _).trans a),
      b.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have Llip : ∀ a ∈ Icc lo hi, ∀ b ∈ Icc lo hi, |L b - L a| ≤ Cf * |b - a| := fun a ha b hb => by
    have := (convex_Icc lo hi).norm_image_sub_le_of_norm_hasDerivWithin_le (f := L) (f' := f)
      (fun q (hq : q ∈ Icc lo hi) => (h.Ld q (lo0.trans_le hq.1)).hasDerivWithinAt) fb ha hb
    rwa [Real.norm_eq_abs, Real.norm_eq_abs] at this
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn h.Lc.continuousOn (s := Icc lo hi)
  set C := B + t1 * Cf * ((K + qb)/t0) with hC
  have B0 : 0 ≤ B := le_trans (norm_nonneg _) (hB lo ⟨le_rfl, lohi⟩)
  have t10 : 0 < t1 := t00.trans_le t01
  have C0 : 0 ≤ C := by
    have : 0 ≤ (K + qb)/t0 := div_nonneg (by positivity) t00.le
    have := mul_nonneg (mul_nonneg t10.le Cf0) this
    linarith
  have one : ∀ u ∈ Icc t0 t1, ∀ v ∈ Icc t0 t1, PhiF F L v (S v) - PhiF F L u (S u) ≤ C * |v - u| := by
    intro u hu v hv
    have u0 : 0 < u := t00.trans_le hu.1
    have v0 : 0 < v := t00.trans_le hv.1
    have Su := S01 u hu
    have Sup : 0 < S u := lt_of_lt_of_le (mul_pos c0 (by have := mul_nonneg u0.le g0.le; linarith)) Su.1
    obtain ⟨ρ, m⟩ := exists_min h u Sup.le
    have m1 := M1 h G u0 Sup m
    have cρ : c ≤ ρ := by
      have a := M1_low h G u0 Sup.le m
      have p : 0 < 1 + u * g 0/2 := by have := mul_nonneg u0.le g0.le; linarith
      exact le_of_mul_le_mul_right (Su.1.trans a) p
    have ρ1 : ρ < 1 := m1.2.1.trans Su.2
    set q := (S u - ρ)/u with hq
    have qe : q = ρ * g (ρ^2)/2 := by
      have e := m1.2.2
      unfold Xc at e
      rw [hq, div_eq_iff u0.ne']
      linear_combination e
    have qlow : qa ≤ q := by
      rw [qe, hqa]
      have gv : g 1 ≤ g (ρ^2) := g1_le G _
      have := mul_le_mul cρ gv g1.le m1.1.le
      linarith
    have qup : q ≤ qb := by
      rw [qe, hqb]
      have gv : g (ρ^2) ≤ g 0 := G.anti (sq_nonneg _)
      have := mul_le_mul ρ1.le gv (G.pos _).le zero_le_one
      linarith
    set q' := (S v - ρ)/v with hq'
    have dq : |q' - q| ≤ (K + qb)/t0 * |v - u| := by
      have e : q' - q = (S v - S u - q * (v - u))/v := by
        have su : S u = u * q + ρ := by rw [hq]; field_simp; ring
        rw [hq', su]; field_simp; ring
      rw [e, abs_div, abs_of_pos v0, div_le_iff₀ v0]
      have a : |S v - S u - q * (v - u)| ≤ (K + qb) * |v - u| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (le_trans qa0.le qlow), add_mul]
        exact add_le_add (lS u hu v hv) (mul_le_mul_of_nonneg_right qup (abs_nonneg _))
      rw [show (K + qb)/t0 * |v - u| * v = (K + qb) * |v - u| * (v/t0) by ring]
      exact a.trans (le_mul_of_one_le_right (mul_nonneg (by positivity) (abs_nonneg _)) ((one_le_div t00).2 hv.1))
    have small : |q' - q| ≤ qa/2 := by
      refine dq.trans ?_
      have d : |v - u| ≤ t1 - t0 := by
        rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
      refine (mul_le_mul_of_nonneg_left d (div_nonneg (by positivity) t00.le)).trans (short.trans (le_of_eq ?_))
      rw [hqa]; ring
    have q'I : q' ∈ Icc lo hi := by
      have := abs_le.1 small
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have qI : q ∈ Icc lo hi := ⟨by linarith, by linarith⟩
    have ρS : ρ ∈ Icc 0 (S v) := by
      refine ⟨m1.1.le, ?_⟩
      have : 0 ≤ q' * v := mul_nonneg (lo0.le.trans q'I.1) v0.le
      rw [hq', div_mul_cancel₀ _ v0.ne'] at this
      linarith
    have up := PhiF_le h (t := v) ρS
    rw [PhiF_eq h m]
    refine (sub_le_sub_right up _).trans ?_
    unfold act
    rw [← hq, ← hq']
    have e : F ρ + v * L q' - (F ρ + u * L q) = (v - u) * L q' + u * (L q' - L q) := by ring
    rw [e, hC, add_mul]
    refine add_le_add ?_ ?_
    · refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hB q' q'I) (abs_nonneg _)
    · have a := (le_abs_self _).trans ((Llip q qI q' q'I).trans (mul_le_mul_of_nonneg_left dq Cf0))
      have b : 0 ≤ Cf * ((K + qb)/t0 * |v - u|) :=
        mul_nonneg Cf0 (mul_nonneg (div_nonneg (by positivity) t00.le) (abs_nonneg _))
      have c1' := mul_le_mul_of_nonneg_left a u0.le
      have c2 := mul_le_mul_of_nonneg_right hu.2 b
      have e : t1 * Cf * ((K + qb)/t0) * |v - u| = t1 * (Cf * ((K + qb)/t0 * |v - u|)) := by ring
      rw [e]; linarith
  refine ⟨C.toNNReal, LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_⟩
  rw [Real.coe_toNNReal _ C0, Real.dist_eq, Real.dist_eq, abs_le]
  have a := one u hu v hv
  have b := one v hv u hu
  rw [abs_sub_comm] at a
  constructor <;> linarith

/-- the derivative of Phi_f along a curve, through any minimiser -/
lemma Phi_der (h : Flux g f L F) (G : Cost g) {t D E ρ : ℝ} (t0 : 0 < t) {S : ℝ → ℝ} (S0 : 0 < S t)
    (dS : HasDerivAt S D t) (dP : HasDerivAt (fun u => PhiF F L u (S u)) E t) (m : IsMin F L t (S t) ρ) :
    E = L ((S t - ρ)/t) + f ((S t - ρ)/t) * (D - (S t - ρ)/t) := by
  have m1 := M1 h G t0 S0 m
  set q := (S t - ρ)/t with hq
  have q0 : 0 < q := div_pos (sub_pos.2 m1.2.1) t0
  have dq : HasDerivAt (fun u => (S u - ρ)/u) ((D - q)/t) t := by
    refine ((dS.sub_const ρ).div (hasDerivAt_id t) t0.ne').congr_deriv ?_
    have := t0.ne'
    simp only [id_eq]; rw [hq]; field_simp
    try ring
  have da : HasDerivAt (fun u => act F L ρ u (S u)) (L q + f q * (D - q)) t := by
    have k := ((hasDerivAt_id t).mul ((h.Ld q q0).comp t dq)).const_add (F ρ)
    refine k.congr_deriv ?_
    simp only [id_eq, Function.comp, ← hq]
    have := t0.ne'
    field_simp
  have mn : IsLocalMin (fun u => act F L ρ u (S u) - PhiF F L u (S u)) t := by
    have e0 : act F L ρ t (S t) - PhiF F L t (S t) = 0 := by rw [PhiF_eq h m, sub_self]
    have ev : ∀ᶠ u in 𝓝 t, ρ ≤ S u := (dS.continuousAt.eventually (eventually_gt_nhds m1.2.1)).mono
      fun _ h => h.le
    filter_upwards [ev] with u hu
    rw [e0, sub_nonneg]
    exact PhiF_le h ⟨m1.1.le, hu⟩
  have := mn.hasDerivAt_eq_zero (da.sub dP)
  linarith

/-- logarithmic mean below arithmetic mean: the two speeds of a shock differ -/
lemma means {a b : ℝ} (b0 : 0 < b) (ab : b < a) : 2*(a-b)/(a+b) < log (2*a) - log (2*b) := by
  have a0 : 0 < a := b0.trans ab
  have x0 : 0 < a/b - 1 := by rw [sub_pos, one_lt_div b0]; exact ab
  have k := lt_log_one_add_of_pos x0
  have e1 : 2*(a/b - 1)/(a/b - 1 + 2) = 2*(a-b)/(a+b) := by
    have : a/b - 1 + 2 = (a+b)/b := by field_simp; ring
    have e : a/b - 1 = (a-b)/b := by field_simp
    rw [this, e]; field_simp
  have e2 : log (1 + (a/b - 1)) = log (2*a) - log (2*b) := by
    rw [add_sub_cancel, ← log_div (by positivity) (by positivity), mul_div_mul_left _ _ two_ne_zero]
  rwa [e1, e2] at k

/-- **the jumps of z** (Theorem D, (a) implies (b), and (iii)): if the planner has two minimisers at (t0,s0), then
lam differs from z near that point, on a set of positive measure -/
theorem jump (G : Cost g) {ta t0 tb s0 a b : ℝ} (ta0 : 0 ≤ ta) (t0a : ta < t0) (t0b : t0 < tb) (s00 : 0 < s0)
    (s01 : s0 < 1) (ma : IsMin (Fp g) Lp t0 s0 a) (mb : IsMin (Fp g) Lp t0 s0 b) (ab : a < b) :
    ¬ ∀ᵐ t ∂volume.restrict (Ioo ta tb), gapX g t = 0 := by
  intro zero
  have hg := flux_game G
  have hp := flux_plan G
  have t00 : 0 < t0 := ta0.trans_lt t0a
  have a0 := (M1 hp G t00 s00 ma).1
  set r := (a+b)/2 with hr
  have r0 : 0 < r := by rw [hr]; linarith
  have B0 : Btw (Fp g) Lp t0 s0 r := ⟨s00, ⟨a, ma, by rw [hr]; linarith⟩, b, mb, by rw [hr]; linarith⟩
  set S := Sr (Fp g) Lp r with hS
  have St0 : S t0 = s0 := Sr_eq hp G t00 r0 B0
  have g0 := G.pos 0
  have g1 := G.pos 1
  set c := r / (1 + tb * g 0/2) with hc
  have tb0 : 0 < tb := t00.trans t0b
  have den : 0 < 1 + tb * g 0/2 := by have := mul_nonneg tb0.le g0.le; linarith
  have c0 : 0 < c := div_pos r0 den
  set K := r * (1/t0 + g 0/2) with hK
  have K0 : 0 ≤ K := by
    have : (0:ℝ) ≤ 1/t0 := by positivity
    exact mul_nonneg r0.le (by linarith)
  have lip := Sr_lip hp G r0 t00
  -- a short interval above t0
  have cont : ContinuousAt S t0 := by
    have l2 := Sr_lip hp G r0 (half_pos t00)
    exact l2.continuousOn.continuousAt (Ici_mem_nhds (half_lt_self t00))
  have short0 : Tendsto (fun t1 : ℝ => (K + g 0/2)/t0 * (t1 - t0)) (𝓝 t0) (𝓝 0) := by
    have k : Continuous fun t1 : ℝ => (K + g 0/2)/t0 * (t1 - t0) := by fun_prop
    have := k.tendsto t0
    simpa using this
  have cg : 0 < c * g 1/4 := by positivity
  have ev : ∀ᶠ t in 𝓝 t0, S t < 1 ∧ t < tb ∧ (K + g 0/2)/t0 * (t - t0) ≤ c * g 1/4 :=
    (cont.eventually (eventually_lt_nhds (St0 ▸ s01))).and ((eventually_lt_nhds t0b).and
      ((short0.eventually (eventually_lt_nhds cg)).mono fun _ h => h.le))
  obtain ⟨d, d0, hd⟩ := Metric.eventually_nhds_iff.1 ev
  set t1 := t0 + d/2 with ht1
  have t01 : t0 < t1 := by rw [ht1]; linarith
  have inI : ∀ u ∈ Icc t0 t1, S u < 1 ∧ u < tb ∧ (K + g 0/2)/t0 * (u - t0) ≤ c * g 1/4 := fun u hu => by
    refine hd ?_
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hu.1)]
    have := hu.2; rw [ht1] at this; linarith
  have m1 : t1 ∈ Icc t0 t1 := ⟨t01.le, le_rfl⟩
  have lS : ∀ u ∈ Icc t0 t1, ∀ v ∈ Icc t0 t1, |S v - S u| ≤ K * |v - u| := fun u hu v hv => by
    have := lip.dist_le_mul v hv.1 u hu.1
    rwa [Real.coe_toNNReal _ K0, Real.dist_eq, Real.dist_eq] at this
  have S01 : ∀ u ∈ Icc t0 t1, c * (1 + u * g 0/2) ≤ S u ∧ S u < 1 := fun u hu => by
    have u0 : 0 < u := t00.trans_le hu.1
    refine ⟨le_trans ?_ (Sr_bounds hp G u0 r0).1, (inI u hu).1⟩
    have k : 1 + u * g 0/2 ≤ 1 + tb * g 0/2 := by
      have := mul_le_mul_of_nonneg_right (inI u hu).2.1.le g0.le
      linarith
    have := mul_le_mul_of_nonneg_left k c0.le
    rwa [hc, div_mul_cancel₀ _ den.ne'] at this
  obtain ⟨CP, lP⟩ := Phi_lip hp G t00 t01.le c0 K0 lS S01 (inI t1 m1).2.2
  obtain ⟨CG, lG⟩ := Phi_lip hg G t00 t01.le c0 K0 lS S01 (inI t1 m1).2.2
  have lSl : LipschitzOnWith K.toNNReal S (Icc t0 t1) := lip.mono fun u hu => hu.1
  -- a good time
  have ne : volume (Ioo t0 t1) ≠ 0 := by
    rw [Real.volume_Ioo, Ne, ENNReal.ofReal_eq_zero, not_le]; linarith
  have sub : Ioo t0 t1 ⊆ Ioo ta tb := fun u hu =>
    ⟨t0a.trans hu.1, (inI u ⟨hu.1.le, hu.2.le⟩).2.1⟩
  have good : ∀ᵐ t ∂volume.restrict (Ioo t0 t1), gapX g t = 0 ∧
      DifferentiableWithinAt ℝ S (Icc t0 t1) t ∧
      DifferentiableWithinAt ℝ (fun u => PhiF (Fp g) Lp u (S u)) (Icc t0 t1) t ∧
      DifferentiableWithinAt ℝ (fun u => PhiF (LIM.Fc g) Lq u (S u)) (Icc t0 t1) t := by
    have z := ae_restrict_of_ae_restrict_of_subset sub zero
    have mem : ∀ᵐ t ∂volume.restrict (Ioo t0 t1), t ∈ Ioo t0 t1 := ae_restrict_mem measurableSet_Ioo
    filter_upwards [z, mem, ae_restrict_of_ae (lSl.ae_differentiableWithinAt_of_mem_real),
      ae_restrict_of_ae (lP.ae_differentiableWithinAt_of_mem_real),
      ae_restrict_of_ae (lG.ae_differentiableWithinAt_of_mem_real)] with t z m a b c
    have mm := Ioo_subset_Icc_self m
    exact ⟨z, a mm, b mm, c mm⟩
  obtain ⟨t, ht, gz, dS, dP, dG⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae ne good
  have tI := Ioo_subset_Icc_self ht
  have t0' : 0 < t := t00.trans ht.1
  have nh : Icc t0 t1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have dS' := (dS.differentiableAt nh).hasDerivAt
  have dP' := (dP.differentiableAt nh).hasDerivAt
  have dG' := (dG.differentiableAt nh).hasDerivAt
  have Sp : 0 < S t := lt_of_lt_of_le (mul_pos c0 (by have := mul_nonneg t0'.le g0.le; linarith)) (S01 t tI).1
  have S1' : S t < 1 := (S01 t tI).2
  -- two minimisers at (t, S t)
  have Bt : Btw (Fp g) Lp t (S t) r := Sr_btw hp G t0' r0
  have rnot : ¬ IsMin (Fp g) Lp t (S t) r := by
    intro m
    have e := (M1 hp G t0' Sp m).2.2
    have k := M3_min hp t00 ht.1 m
    have e2 : r + t0/t * (S t - r) = Xc g t0 r := by
      rw [e]; unfold Xc; have := t0'.ne'; field_simp; ring
    rw [e2] at k
    have X0 : 0 < Xc g t0 r := by
      have := mul_nonneg t00.le (G.pos (r^2)).le
      exact mul_pos r0 (by linarith)
    have S0 : S t0 = Xc g t0 r := Sr_eq hp G t00 r0 ⟨X0, ⟨r, k, le_rfl⟩, r, k, le_rfl⟩
    have X : s0 = Xc g t0 r := St0.symm.trans S0
    have only : ∀ ρ, IsMin (Fp g) Lp t0 s0 ρ → ρ = r := by
      intro ρ mρ
      rw [X, ← e2] at mρ
      exact M3' hp t00 ht.1 m mρ
    have := only a ma
    have := only b mb
    linarith
  set pa := rmin (Fp g) Lp t (S t) with hpa
  set pb := rmax (Fp g) Lp t (S t) with hpb
  have mpa := rmin_min hp t0'.ne' Sp.le
  have mpb := rmax_min hp t0'.ne' Sp.le
  rw [← hpa] at mpa
  rw [← hpb] at mpb
  have lt : pa < pb := by
    obtain ⟨_, ⟨u, mu, ur⟩, v, mv, rv⟩ := Bt
    have h1 : pa ≤ r := (rmin_le hp t0'.ne' mu).trans ur
    have h2 : r ≤ pb := rv.trans (le_rmax hp t0'.ne' mv)
    refine lt_of_le_of_ne (h1.trans h2) fun e => rnot ?_
    have : pa = r := le_antisymm h1 (e ▸ h2)
    rwa [this] at mpa
  have ae : ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), lamX g t x = zX g t x := by
    have il : IntervalIntegrable (fun x => |lamX g t x - zX g t x|) volume 0 1 :=
      (((val_anti hg G t0'.le).intervalIntegrable).sub ((val_anti hp G t0'.le).intervalIntegrable)).abs
    have z := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
      (Eventually.of_forall fun _ => abs_nonneg _) il).1 gz
    have z' := ae_restrict_of_ae_restrict_of_subset (μ := volume) (Ioo_subset_Ioc_self : Ioo (0:ℝ) 1 ⊆ Ioc 0 1) z
    filter_upwards [z'] with x hx
    exact sub_eq_zero.1 (abs_eq_zero.1 hx)
  obtain ⟨ga, gb⟩ := both_min G t0' Sp S1' ae
  rw [← hpa] at ga
  rw [← hpb] at gb
  set qa := (S t - pa)/t with hqa
  set qb := (S t - pb)/t with hqb
  have q1 : qb < qa := div_lt_div_of_pos_right (by linarith) t0'
  have qb0 : 0 < qb := div_pos (sub_pos.2 (M1 hp G t0' Sp mpb).2.1) t0'
  have p1 := Phi_der hp G t0' Sp dS' dP' mpa
  have p2 := Phi_der hp G t0' Sp dS' dP' mpb
  have g1' := Phi_der hg G t0' Sp dS' dG' ga
  have g2' := Phi_der hg G t0' Sp dS' dG' gb
  rw [← hqa] at p1 g1'
  rw [← hqb] at p2 g2'
  set D := deriv S t
  -- the planner's speed is the arithmetic mean
  have speed : D = (qa + qb)/2 := by
    have e := p1.symm.trans p2
    unfold Lp fp at e
    have : (qa - qb) * (D - (qa+qb)/2) = 0 := by linear_combination e/4
    rcases mul_eq_zero.1 this with k | k
    · linarith
    · linarith
  -- the game's speed is the logarithmic mean
  have e := g1'.symm.trans g2'
  unfold Lq fg at e
  have e' : D * (log (2*qa) - log (2*qb)) = qa - qb := by linear_combination e
  have m := means qb0 q1
  have pos : 0 < qa + qb := by linarith
  have h2 := mul_lt_mul_of_pos_left m (show 0 < (qa+qb)/2 by linarith)
  have e2 : (qa+qb)/2 * (2*(qa-qb)/(qa+qb)) = qa - qb := by field_simp
  rw [e2, ← speed, e'] at h2
  exact lt_irrefl _ h2

/-! ### Theorem D (ii) -/

/-- **Theorem D (iii)**: the error stays positive over every time interval in which z jumps -/
theorem D_iii (G : Cost g) {T ta t0 tb s0 a b : ℝ} (F_ : ThmF g T) (ta0 : 0 ≤ ta) (t0a : ta < t0) (t0b : t0 < tb)
    (tbT : tb ≤ T) (s00 : 0 < s0) (s01 : s0 < 1) (ma : IsMin (Fp g) Lp t0 s0 a) (mb : IsMin (Fp g) Lp t0 s0 b)
    (ab : a < b) : 0 < ∫ t in ta..tb, gapX g t := by
  have T0 : 0 < T := (ta0.trans_lt t0a).trans (t0b.trans_le tbT)
  have tab : ta ≤ tb := (t0a.trans t0b).le
  have int : IntervalIntegrable (gapX g) volume ta tb :=
    (err_tendsto G T0 F_).1.mono_set (by
      rw [uIcc_of_le tab, uIcc_of_le T0.le]; exact Icc_subset_Icc ta0 tbT)
  have nonneg : ∀ t, 0 ≤ gapX g t := fun t =>
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
  refine lt_of_le_of_ne (intervalIntegral.integral_nonneg tab fun t _ => nonneg t) fun e => ?_
  have z := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae tab
    (Eventually.of_forall nonneg) int).1 e.symm
  refine jump G ta0 t0a t0b s00 s01 ma mb ab ?_
  exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioc_self : Ioo ta tb ⊆ Ioc ta tb) z

/-- **Theorem D (ii)**, with Theorem F as hypothesis: (a) the lattice error tends to 0, (b) the planner has one
minimiser everywhere, (c) no crossing below share one -/
theorem D_ii {g' : ℝ → ℝ} (G : Cost g) (gd : ∀ y ∈ Ioo (0:ℝ) 1, HasDerivAt g (g' y) y) {T : ℝ} (T0 : 0 < T)
    (F_ : ThmF g T) :
    (Tendsto (fun M => ∫ t in (0:ℝ)..T, err g M t) atTop (𝓝 0) ↔ Unique g T) ∧
    (Unique g T ↔ CondC g g' T) := by
  have bc : Unique g T ↔ CondC g g' T := ⟨b_c G gd, c_b G gd⟩
  refine ⟨⟨fun A => ?_, fun U => ?_⟩, bc⟩
  · intro t ht s hs a b ma mb
    have z : ∫ t in (0:ℝ)..T, gapX g t = 0 := tendsto_nhds_unique (err_tendsto G T0 F_).2 A
    by_contra ne
    rcases lt_or_gt_of_ne ne with c | c
    · have := D_iii G F_ le_rfl ht.1 ht.2 le_rfl hs.1 hs.2 ma mb c
      linarith
    · have := D_iii G F_ le_rfl ht.1 ht.2 le_rfl hs.1 hs.2 mb ma c
      linarith
  · have C := bc.1 U
    have z : ∫ t in (0:ℝ)..T, gapX g t = 0 := by
      rw [intervalIntegral.integral_of_le T0.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => c_gap G gd C ht.1.le ht.2
    have := (err_tendsto G T0 F_).2
    rwa [z] at this

/-! ### (b) is the continuity of z -/

attribute [local irreducible] zX in
theorem z_cont (G : Cost g) {T : ℝ} :
    ContinuousOn (fun p : ℝ × ℝ => zX g p.1 p.2) (Set.Ioo 0 T ×ˢ Set.Ioo 0 1) ↔ Unique g T := by
  have h := flux_plan G
  have sq1 : ∀ x ∈ Set.Ioo (0:ℝ) 1, sqrt x ∈ Set.Ioo (0:ℝ) 1 := fun x hx =>
    ⟨sqrt_pos.2 hx.1, by rw [← sqrt_one]; exact sqrt_lt_sqrt hx.1.le hx.2⟩
  have zval : ∀ t x : ℝ, 0 < t → zX g t x = g ((rmin (Fp g) Lp t (sqrt x))^2)
      / (1 + t * g ((rmin (Fp g) Lp t (sqrt x))^2)/2) := fun t x t0 => by
    unfold zX val lab; rw [if_neg (not_le.2 t0)]
  constructor
  swap
  · intro U
    set D := Set.Ioo (0:ℝ) T ×ˢ Set.Ioo (0:ℝ) 1 with hD
    have rc : ContinuousOn (fun p : ℝ × ℝ => rmin (Fp g) Lp p.1 (sqrt p.2)) D := by
      intro p hp
      refine tendsto_of_subseq_tendsto fun u hu => ?_
      have ul : Tendsto u atTop (𝓝 p) := hu.mono_right nhdsWithin_le_nhds
      have uD : ∀ᶠ n in atTop, u n ∈ D := hu.eventually self_mem_nhdsWithin
      obtain ⟨N, hN⟩ := eventually_atTop.1 uD
      have m : ∀ n, IsMin (Fp g) Lp (u (n+N)).1 (sqrt (u (n+N)).2)
          (rmin (Fp g) Lp (u (n+N)).1 (sqrt (u (n+N)).2)) := fun n =>
        rmin_min h (hN (n+N) (Nat.le_add_left _ _)).1.1.ne' (sqrt_nonneg _)
      have mem : ∀ n, rmin (Fp g) Lp (u (n+N)).1 (sqrt (u (n+N)).2) ∈ Icc (0:ℝ) 1 := fun n =>
        ⟨(m n).1.1, (m n).1.2.trans (sq1 _ (hN (n+N) (Nat.le_add_left _ _)).2).2.le⟩
      obtain ⟨a, _, φ, φm, al⟩ := isCompact_Icc.tendsto_subseq mem
      have vl : Tendsto (fun n => u (φ n + N)) atTop (𝓝 p) :=
        ul.comp ((tendsto_add_atTop_nat N).comp φm.tendsto_atTop)
      have ma : IsMin (Fp g) Lp p.1 (sqrt p.2) a := isMin_limit h hp.1.1.ne' al
        ((continuous_fst.tendsto _).comp vl) (((continuous_sqrt.comp continuous_snd).tendsto _).comp vl)
        (Eventually.of_forall fun n => m (φ n))
      have e : a = rmin (Fp g) Lp p.1 (sqrt p.2) :=
        U _ hp.1 _ (sq1 _ hp.2) _ _ ma (rmin_min h hp.1.1.ne' (sqrt_nonneg _))
      refine ⟨fun n => φ n + N, ?_⟩
      show Tendsto _ atTop (𝓝 (rmin (Fp g) Lp p.1 (sqrt p.2)))
      rw [← e]; exact al
    have gc : ContinuousOn (fun p : ℝ × ℝ => g ((rmin (Fp g) Lp p.1 (sqrt p.2))^2)) D :=
      G.cont.comp_continuousOn (rc.pow 2)
    have den : ContinuousOn (fun p : ℝ × ℝ => 1 + p.1 * g ((rmin (Fp g) Lp p.1 (sqrt p.2))^2)/2) D :=
      continuousOn_const.add ((continuousOn_fst.mul gc).div_const 2)
    refine (gc.div den fun p hp => ?_).congr fun p hp => zval _ _ hp.1.1
    have := mul_nonneg hp.1.1.le (G.pos ((rmin (Fp g) Lp p.1 (sqrt p.2))^2)).le
    exact ne_of_gt (by linarith)
  · intro zc t ht s hs a b ma mb
    have t0 := ht.1
    -- the two one-sided limits of z are the values of the extreme labels
    have lim : ∀ (u : ℕ → ℝ), Tendsto u atTop (𝓝 s) → (∀ n, 0 < u n ∧ u n < 1) →
        ∀ c : ℝ, (∀ a, (∃ φ : ℕ → ℕ, Tendsto (fun n => rmin (Fp g) Lp t (u (φ n))) atTop (𝓝 a)) →
          IsMin (Fp g) Lp t s a → a = c) → zX g t (s^2) = g (c^2) / (1 + t * g (c^2)/2) := by
      intro u ul ub c uniq
      have mem : ∀ n, rmin (Fp g) Lp t (u n) ∈ Icc (0:ℝ) 1 := fun n => by
        have m := (rmin_min h t0.ne' (ub n).1.le).1
        exact ⟨m.1, m.2.trans (ub n).2.le⟩
      obtain ⟨a', _, φ, φm, al⟩ := isCompact_Icc.tendsto_subseq mem
      have mp : IsMin (Fp g) Lp t s a' := isMin_limit h t0.ne' al tendsto_const_nhds (ul.comp φm.tendsto_atTop)
        (Eventually.of_forall fun n => rmin_min h t0.ne' (ub (φ n)).1.le)
      have ac : a' = c := uniq a' ⟨φ, al⟩ mp
      have mem2 : (t, s^2) ∈ Set.Ioo (0:ℝ) T ×ˢ Set.Ioo (0:ℝ) 1 :=
        ⟨ht, by have := hs.1; positivity, by nlinarith [hs.1, hs.2]⟩
      have nh : ContinuousAt (fun p : ℝ × ℝ => zX g p.1 p.2) (t, s^2) :=
        zc.continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds mem2)
      have k2 : Tendsto (fun n => ((t, (u (φ n))^2) : ℝ × ℝ)) atTop (𝓝 (t, s^2)) :=
        (tendsto_const_nhds (x := t)).prodMk_nhds ((ul.comp φm.tendsto_atTop).pow 2)
      have l1 : Tendsto (fun n => zX g t ((u (φ n))^2)) atTop (𝓝 (zX g t (s^2))) :=
        Tendsto.comp (g := fun p : ℝ × ℝ => zX g p.1 p.2) nh.tendsto k2
      have gl : Tendsto (fun n => g ((rmin (Fp g) Lp t (u (φ n)))^2)) atTop (𝓝 (g (c^2))) :=
        (G.cont.tendsto _).comp ((ac ▸ al).pow 2)
      have den : (1 + t * g (c^2)/2) ≠ 0 := by
        have := mul_nonneg t0.le (G.pos (c^2)).le
        exact ne_of_gt (by linarith)
      have l2 := gl.div (((gl.const_mul t).div_const 2).const_add 1) den
      refine tendsto_nhds_unique l1 (l2.congr fun n => ?_)
      rw [zval _ _ t0, sqrt_sq (ub (φ n)).1.le]
      rfl
    have d0 : Tendsto (fun n : ℕ => 1/((n:ℝ)+2)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun n => ?_
      simp only [Function.comp]; push_cast; ring
    have s0 := hs.1
    have s1 := hs.2
    set e := Min.min s (1-s) with he
    have e0 : 0 < e := lt_min s0 (by linarith)
    have small : ∀ n : ℕ, 0 < e/((n:ℝ)+2) ∧ e/((n:ℝ)+2) < e := fun n => by
      have n2 : (1:ℝ) < (n:ℝ)+2 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
      exact ⟨by positivity, div_lt_self e0 n2⟩
    have el : Tendsto (fun n : ℕ => e/((n:ℝ)+2)) atTop (𝓝 0) := by
      have := d0.const_mul e
      rw [mul_zero] at this
      exact this.congr fun n => by rw [mul_one_div]
    have es : e ≤ s := min_le_left _ _
    have e1s : e ≤ 1 - s := min_le_right _ _
    have low : zX g t (s^2) = g ((rmin (Fp g) Lp t s)^2) / (1 + t * g ((rmin (Fp g) Lp t s)^2)/2) := by
      rw [zval _ _ t0, sqrt_sq s0.le]
    have high : zX g t (s^2) = g ((rmax (Fp g) Lp t s)^2) / (1 + t * g ((rmax (Fp g) Lp t s)^2)/2) := by
      have ub : ∀ n : ℕ, 0 < s + e/((n:ℝ)+2) ∧ s + e/((n:ℝ)+2) < 1 := fun n =>
        ⟨by linarith [(small n).1], by linarith [(small n).2]⟩
      have ul : Tendsto (fun n : ℕ => s + e/((n:ℝ)+2)) atTop (𝓝 s) := by simpa using el.const_add s
      refine lim _ ul ub _ fun a' ⟨φ, al⟩ m => ?_
      refine le_antisymm (le_rmax h t0.ne' m) (ge_of_tendsto al (Eventually.of_forall fun n => ?_))
      exact (M2 h G t0 s0.le (by linarith [(small (φ n)).1]) (rmax_min h t0.ne' s0.le)
        (rmin_min h t0.ne' (ub (φ n)).1.le)).le
    have eq := low.symm.trans high
    have mi := rmin_min h t0.ne' s0.le
    have ma' := rmax_min h t0.ne' s0.le
    have ge := Z_inj t0.le (G.pos _) (G.pos _) eq
    have c1 := (M1 h G t0 s0 mi).2.2
    have c2 := (M1 h G t0 s0 ma').2.2
    unfold Xc at c1 c2
    rw [ge] at c1
    have pos : 0 < 1 + t * g ((rmax (Fp g) Lp t s)^2)/2 := by
      have := mul_nonneg t0.le (G.pos ((rmax (Fp g) Lp t s)^2)).le
      linarith
    have ex := mul_right_cancel₀ pos.ne' (c1.symm.trans c2)
    have both : ∀ c, IsMin (Fp g) Lp t s c → c = rmin (Fp g) Lp t s := fun c m =>
      le_antisymm (ex ▸ le_rmax h t0.ne' m) (rmin_le h t0.ne' m)
    rw [both a ma, both b mb]

end LIMD

#print axioms LIMD.M4
#print axioms LIMD.M5
#print axioms LIMD.D_ii
#print axioms LIMD.D_iii
#print axioms LIMD.z_cont
