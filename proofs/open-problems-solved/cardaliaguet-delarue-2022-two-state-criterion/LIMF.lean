/- LIMF.lean: Theorem F of WIDE-L (L6) in the form L21 states it: `LIMD.ThmF g T`. The lattice lam_(floor xM)(t)
tends to lam(t,x) in L^1(0,1), uniformly for t in [0,T]. Uses LIM.theoremE and (M1), (M2) from LIMD. -/
import LIMD

set_option linter.all false
set_option maxHeartbeats 800000

namespace LIMF

open Set Real Filter MeasureTheory LIM LIMD
open scoped Topology

variable {g : ℝ → ℝ}

/-- a minimiser of the game action at (t,s) -/
def Min' (g : ℝ → ℝ) (t s r : ℝ) : Prop := IsMin (LIM.Fc g) Lq t s r

/-- increments of the action in s: convexity of L -/
lemma act_incr {t r s1 s2 : ℝ} (t0 : 0 < t) (h1 : r < s1) (h2 : r < s2) :
    LIM.Act g r t s1 + (s2 - s1) * log (2*((s1-r)/t)) ≤ LIM.Act g r t s2 := by
  have z1 : 0 < (s1-r)/t := div_pos (sub_pos.2 h1) t0
  have z2 : 0 ≤ (s2-r)/t := (div_pos (sub_pos.2 h2) t0).le
  set a := log (2*((s1-r)/t)) with ha
  have ea : exp a = 2*((s1-r)/t) := exp_log (by positivity)
  have e : t * Lq ((s1-r)/t) = a*(s1-r) - t * exp a/2 := by
    unfold Lq
    rw [← ha, ea]
    have := t0.ne'
    field_simp
  have c := mul_le_mul_of_nonneg_left (LIM.conj z2 a) t0.le
  have e2 : t * (a * ((s2-r)/t) - exp a/2) = a*(s2-r) - t * exp a/2 := by
    have := t0.ne'
    field_simp
  rw [e2] at c
  unfold LIM.Act
  linarith

/-- at a point with one minimiser, minimisers at nearby (t, s') converge to it -/
lemma min_tendsto (G : Cost g) {t s r : ℝ} (t0 : 0 < t) (s0 : 0 ≤ s) (m : Min' g t s r)
    (uniq : ∀ a, Min' g t s a → a = r) {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {rn tn sn : α → ℝ}
    {B : ℝ} (ht : Tendsto tn l (𝓝 t)) (hs : Tendsto sn l (𝓝 s)) (sB : ∀ᶠ a in l, sn a ≤ B)
    (mn : ∀ᶠ a in l, Min' g (tn a) (sn a) (rn a)) : Tendsto rn l (𝓝 r) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have mem : ∀ᶠ n in atTop, rn (ns n) ∈ Icc 0 B := by
    filter_upwards [hns.eventually (mn.and sB)] with n hn
    exact ⟨hn.1.1.1, hn.1.1.2.trans hn.2⟩
  obtain ⟨a, _, φ, φm, al⟩ := isCompact_Icc.tendsto_subseq' mem.frequently
  have c : Tendsto (fun n => ns (φ n)) atTop l := hns.comp φm.tendsto_atTop
  have ma : Min' g t s a := isMin_limit (flux_game G) t0.ne' al (ht.comp c) (hs.comp c) (c.eventually mn)
  exact ⟨φ, uniq a ma ▸ al⟩

/-- the facts at a minimiser -/
lemma min_facts (G : Cost g) {t s r : ℝ} (t0 : 0 < t) (s0 : 0 < s) (m : Min' g t s r) :
    0 < r ∧ r < s ∧ 2*((s-r)/t) = r * g (r^2) ∧ LIM.Phi g t s = LIM.Act g r t s := by
  obtain ⟨r0, rs, e⟩ := LIMD.M1 (flux_game G) G t0 s0 m
  refine ⟨r0, rs, ?_, ?_⟩
  · have : s - r = t * (r * g (r^2))/2 := by
      have e' : s = r * (1 + t * g (r^2)/2) := e
      rw [e']; ring
    rw [this]
    have := t0.ne'
    field_simp
  · unfold LIM.Phi
    rw [if_neg (not_le.2 t0)]
    exact IsLeast.csInf_eq ⟨⟨r, m.1, rfl⟩, by rintro _ ⟨r', hr', rfl⟩; exact m.2 r' hr'⟩

/-- the value difference in terms of the minimiser: s lam(t,s^2) = 2q -/
lemma lamX_min (G : Cost g) {t x r : ℝ} (t0 : 0 < t) (x0 : 0 < x) (m : Min' g t (sqrt x) r)
    (uniq : ∀ a, Min' g t (sqrt x) a → a = r) : log (sqrt x * lamX g t x) = log (2*((sqrt x - r)/t)) := by
  have s0 : 0 < sqrt x := sqrt_pos.2 x0
  have lb : lab (LIM.Fc g) Lq t (sqrt x) = r := by
    unfold lab
    rw [if_neg (not_le.2 t0)]
    exact uniq _ (rmin_min (flux_game G) t0.ne' s0.le)
  obtain ⟨r0, rs, e, _⟩ := min_facts G t0 s0 m
  have p := G.pos (r^2)
  have d : 0 < 1 + t * g (r^2)/2 := by have := mul_pos t0 p; linarith
  have sx : sqrt x = r * (1 + t * g (r^2)/2) := by
    have h : 2*(sqrt x - r) = t * (r * g (r^2)) := by
      have := congrArg (fun z => t * z) e
      have t' := t0.ne'
      field_simp at this
      linarith
    linear_combination h/2
  congr 1
  unfold lamX val
  rw [lb, e, sx]
  field_simp

/-- the action is differentiable in s where the minimiser is unique, with derivative ln (s lam) -/
lemma Phi_der (G : Cost g) {t x : ℝ} (t0 : 0 ≤ t) (x0 : 0 < x)
    (uniq : 0 < t → ∀ a b, Min' g t (sqrt x) a → Min' g t (sqrt x) b → a = b) :
    HasDerivAt (LIM.Phi g t) (log (sqrt x * lamX g t x)) (sqrt x) := by
  have s0 : 0 < sqrt x := sqrt_pos.2 x0
  set s := sqrt x with hs
  rcases t0.eq_or_lt with c | tp
  · subst c
    have e : LIM.Phi g 0 = LIM.Fc g := by funext y; simp [LIM.Phi]
    have l : lamX g 0 x = g (s^2) := by
      unfold lamX val lab
      rw [if_pos le_rfl, ← hs]
      simp
    rw [e, l]
    exact Fc_der G s0
  have h := flux_game G
  obtain ⟨r, m⟩ := exists_min h t s0.le
  have un : ∀ a, Min' g t s a → a = r := fun a ha => uniq tp a r ha m
  obtain ⟨r0, rs, _, Pr⟩ := min_facts G tp s0 m
  have L := lamX_min G tp x0 m un
  rw [← hs] at L
  rw [L, hasDerivAt_iff_tendsto_slope]
  set d := log (2*((s - r)/t)) with hd
  have qp : 0 < 2*((s - r)/t) := by have := div_pos (sub_pos.2 rs) tp; linarith
  -- a minimiser at every nearby point
  have ex : ∀ y, ∃ ρ, 0 ≤ y → Min' g t y ρ := fun y => by
    by_cases c : 0 ≤ y
    · obtain ⟨ρ, mρ⟩ := exists_min h t c
      exact ⟨ρ, fun _ => mρ⟩
    · exact ⟨0, fun k => absurd k c⟩
  choose ρ mρ using ex
  have near : ∀ᶠ y in 𝓝[≠] s, r < y ∧ 0 < y ∧ y ≤ s + 1 := by
    have a : ∀ᶠ y in 𝓝 s, r < y := lt_mem_nhds rs
    have b : ∀ᶠ y in 𝓝 s, y < s + 1 := gt_mem_nhds (by linarith)
    filter_upwards [nhdsWithin_le_nhds a, nhdsWithin_le_nhds b] with y h1 h2
    exact ⟨h1, r0.trans h1, h2.le⟩
  have yl : Tendsto (fun y : ℝ => y) (𝓝[≠] s) (𝓝 s) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have rl : Tendsto ρ (𝓝[≠] s) (𝓝 r) :=
    min_tendsto G tp s0.le m un (B := s+1) (tn := fun _ => t) tendsto_const_nhds yl
      (near.mono fun y hy => hy.2.2) (near.mono fun y hy => mρ y hy.2.1.le)
  have A : Tendsto (fun y => log (2*((s - ρ y)/t))) (𝓝[≠] s) (𝓝 d) :=
    (((tendsto_const_nhds.sub rl).div_const t).const_mul 2).log qp.ne'
  have B : Tendsto (fun y => log (2*((y - r)/t))) (𝓝[≠] s) (𝓝 d) :=
    (((yl.sub tendsto_const_nhds).div_const t).const_mul 2).log qp.ne'
  have mn := A.min B
  have mx := A.max B
  rw [min_self] at mn
  rw [max_self] at mx
  have ρs : ∀ᶠ y in 𝓝[≠] s, ρ y < s ∧ ρ y < y := by
    have a := rl.eventually (gt_mem_nhds (show r < (r+s)/2 by linarith))
    have b : ∀ᶠ y in 𝓝 s, (r+s)/2 < y := lt_mem_nhds (by linarith)
    filter_upwards [a, nhdsWithin_le_nhds b] with y h1 h2
    exact ⟨by linarith, by linarith⟩
  have both : ∀ᶠ y in 𝓝[≠] s, Min.min (log (2*((s - ρ y)/t))) (log (2*((y - r)/t))) ≤ slope (LIM.Phi g t) s y
      ∧ slope (LIM.Phi g t) s y ≤ Max.max (log (2*((s - ρ y)/t))) (log (2*((y - r)/t))) := by
    filter_upwards [near, ρs, self_mem_nhdsWithin] with y hy hρ ne
    have my := mρ y hy.2.1.le
    obtain ⟨_, _, _, Py⟩ := min_facts G tp hy.2.1 my
    have u1 : LIM.Phi g t y ≤ LIM.Act g r t y := Phi_le G tp ⟨r0.le, hy.1.le⟩
    have u2 : LIM.Phi g t s ≤ LIM.Act g (ρ y) t s := Phi_le G tp ⟨my.1.1, hρ.1.le⟩
    have i1 := act_incr (g := g) tp hρ.1 hρ.2
    have i2 := act_incr (g := g) tp hy.1 rs
    rw [← Py] at i1
    rw [← Pr] at i2
    have lo : (y - s) * log (2*((s - ρ y)/t)) ≤ LIM.Phi g t y - LIM.Phi g t s := by linarith
    have hi : LIM.Phi g t y - LIM.Phi g t s ≤ (y - s) * log (2*((y - r)/t)) := by
      have : (s - y) * log (2*((y - r)/t)) = -((y - s) * log (2*((y - r)/t))) := by ring
      linarith
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (show y ≠ s from ne) with c | c
    · have n : y - s < 0 := by linarith
      refine ⟨(min_le_right _ _).trans ?_, le_trans ?_ (le_max_left _ _)⟩
      · rw [le_div_iff_of_neg n, mul_comm]; exact hi
      · rw [div_le_iff_of_neg n, mul_comm]; exact lo
    · have n : 0 < y - s := by linarith
      refine ⟨(min_le_left _ _).trans ?_, le_trans ?_ (le_max_right _ _)⟩
      · rw [le_div_iff₀ n, mul_comm]; exact lo
      · rw [div_le_iff₀ n, mul_comm]; exact hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' mn mx (both.mono fun _ h => h.1) (both.mono fun _ h => h.2)

/-- lam(t_n,x) -> lam(t,x) where the minimiser is unique -/
lemma lamX_tendsto (G : Cost g) {t x T : ℝ} (t0 : 0 ≤ t) (x0 : 0 < x)
    (uniq : 0 < t → ∀ a b, Min' g t (sqrt x) a → Min' g t (sqrt x) b → a = b)
    {tn : ℕ → ℝ} (tI : ∀ n, tn n ∈ Icc 0 T) (tl : Tendsto tn atTop (𝓝 t)) :
    Tendsto (fun n => lamX g (tn n) x) atTop (𝓝 (lamX g t x)) := by
  have h := flux_game G
  have s0 : 0 < sqrt x := sqrt_pos.2 x0
  set s := sqrt x with hs
  have g0 := G.pos 0
  -- the chosen labels converge
  have labl : Tendsto (fun n => lab (LIM.Fc g) Lq (tn n) s) atTop (𝓝 (lab (LIM.Fc g) Lq t s)) := by
    rcases t0.eq_or_lt with c | tp
    · subst c
      have l0 : lab (LIM.Fc g) Lq 0 s = s := if_pos le_rfl
      rw [l0]
      have low : Tendsto (fun n => s / (1 + tn n * g 0/2)) atTop (𝓝 s) := by
        have d : Tendsto (fun n => 1 + tn n * g 0/2) atTop (𝓝 (1 + 0 * g 0/2)) :=
          ((tl.mul_const _).div_const 2).const_add 1
        have := (tendsto_const_nhds (x := s)).div d (by norm_num)
        simpa [Pi.div_def] using this
      have b : ∀ n, s / (1 + tn n * g 0/2) ≤ lab (LIM.Fc g) Lq (tn n) s ∧ lab (LIM.Fc g) Lq (tn n) s ≤ s := by
        intro n
        have d : 1 ≤ 1 + tn n * g 0/2 := by have := mul_nonneg (tI n).1 g0.le; linarith
        unfold lab
        split
        · exact ⟨div_le_self s0.le d, le_rfl⟩
        rename_i c
        have m := rmin_min h (not_le.1 c).ne' s0.le
        refine ⟨?_, m.1.2⟩
        rw [div_le_iff₀ (by linarith)]
        exact M1_low h G (not_le.1 c) s0.le m
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun n => (b n).1) (fun n => (b n).2)
    have pos : ∀ᶠ n in atTop, 0 < tn n := tl.eventually (lt_mem_nhds tp)
    have m := rmin_min h tp.ne' s0.le
    have e : lab (LIM.Fc g) Lq t s = rmin (LIM.Fc g) Lq t s := if_neg (not_le.2 tp)
    rw [e]
    have c := min_tendsto G tp s0.le m (fun a ha => uniq tp a _ ha m) (B := s) (sn := fun _ => s)
      (rn := fun n => rmin (LIM.Fc g) Lq (tn n) s) tl tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl)
      (pos.mono fun n hn => rmin_min h hn.ne' s0.le)
    refine c.congr' ?_
    filter_upwards [pos] with n hn
    exact (if_neg (not_le.2 hn)).symm
  have gl : Tendsto (fun n => g ((lab (LIM.Fc g) Lq (tn n) s)^2)) atTop (𝓝 (g ((lab (LIM.Fc g) Lq t s)^2))) :=
    (G.cont.tendsto _).comp (labl.pow 2)
  have p := G.pos ((lab (LIM.Fc g) Lq t s)^2)
  have d : (1:ℝ) + t * g ((lab (LIM.Fc g) Lq t s)^2)/2 ≠ 0 := by
    have := mul_nonneg t0 p.le
    positivity
  exact gl.div (((tl.mul gl).div_const 2).const_add 1) d

lemma PhiK_Ico (g : ℝ → ℝ) (M : ℕ) (t : ℝ) {a b : ℕ} (ab : a ≤ b) :
    PhiK g M b t - PhiK g M a t = ∑ j ∈ Finset.Ico a b, hM M j * log (sM M (j+1) * LIM.lam g M j t) := by
  unfold PhiK
  rw [Finset.sum_Ico_eq_sub _ ab]

lemma sum_hM (M : ℕ) {a b : ℕ} (ab : a ≤ b) : ∑ j ∈ Finset.Ico a b, hM M j = sM M b - sM M a := by
  rw [Finset.sum_Ico_eq_sub _ ab]
  unfold hM
  rw [Finset.sum_range_sub (sM M), Finset.sum_range_sub (sM M)]
  ring

/-- the discrete derivative of Phi_k against the lattice value at the end of a block -/
lemma block (G : Cost g) {M : ℕ} (M0 : 0 < M) {t : ℝ} (t0 : 0 ≤ t) {a b : ℕ} (ab : a ≤ b) :
    PhiK g M b t - PhiK g M a t ≤ (sM M b - sM M a) * log (sM M b * LIM.lam g M a t) ∧
    (0 < sM M a → (sM M b - sM M a) * log (sM M a * LIM.lam g M b t) ≤ PhiK g M b t - PhiK g M a t) := by
  rw [PhiK_Ico g M t ab, ← sum_hM M ab, Finset.sum_mul, Finset.sum_mul]
  refine ⟨Finset.sum_le_sum fun j hj => ?_, fun sa => Finset.sum_le_sum fun j hj => ?_⟩
  all_goals
    rw [Finset.mem_Ico] at hj
    refine mul_le_mul_of_nonneg_left ?_ (hM_pos M0 j).le
  · refine log_le_log (mul_pos (sM_pos M0 j) (lam_pos G M j t)) ?_
    exact mul_le_mul (sM_mono M0 (by omega : j+1 ≤ b)) (lam_anti G M hj.1 t0) (lam_pos G M j t).le (sM_nonneg _ _)
  · refine log_le_log (mul_pos sa (lam_pos G M b t)) ?_
    exact mul_le_mul (sM_mono M0 (by omega : a ≤ j+1)) (lam_anti G M hj.2.le t0) (lam_pos G M b t).le (sM_nonneg _ _)

/-- the lattice index of the share y^2, and its s -/
lemma sM_floor {Mn : ℕ → ℕ} (Ml : Tendsto Mn atTop atTop) {x : ℝ} (x0 : 0 ≤ x) :
    Tendsto (fun n => sM (Mn n) ⌊x * Mn n⌋₊) atTop (𝓝 (sqrt x)) := by
  have Mr : Tendsto (fun n => (Mn n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp Ml
  have k : Tendsto (fun n => (⌊x * Mn n⌋₊ : ℝ) / Mn n) atTop (𝓝 x) :=
    (tendsto_nat_floor_mul_div_atTop x0).comp Mr
  have k2 := k.sqrt
  have e : Tendsto (fun n => sqrt ((⌊x * Mn n⌋₊ : ℝ) / Mn n) - 1/(4 * sqrt (Mn n))) atTop (𝓝 (sqrt x - 0)) := by
    refine k2.sub ?_
    have : Tendsto (fun n => 4 * sqrt (Mn n)) atTop atTop :=
      (tendsto_sqrt_atTop.comp Mr).const_mul_atTop (by norm_num)
    exact Tendsto.div_atTop tendsto_const_nhds this
  rw [sub_zero] at e
  have pos : ∀ᶠ n in atTop, 0 < Mn n := Ml.eventually_gt_atTop 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' e k2 ?_ ?_
  · filter_upwards [pos] with n hn
    exact (sM_sqrt hn _).2
  · filter_upwards [pos] with n hn
    exact (sM_sqrt hn _).1

/-- Phi_k at the index of y^2 tends to Phi(t,y) -/
lemma PhiK_tendsto (G : Cost g) {T t y : ℝ} (T0 : 0 ≤ T) {Mn : ℕ → ℕ} (Ml : Tendsto Mn atTop atTop)
    {tn : ℕ → ℝ} (tI : ∀ n, tn n ∈ Icc 0 T) (tl : Tendsto tn atTop (𝓝 t)) (y0 : 0 ≤ y) (y2 : y ≤ 2) :
    Tendsto (fun n => PhiK g (Mn n) ⌊y^2 * Mn n⌋₊ (tn n)) atTop (𝓝 (LIM.Phi g t y)) := by
  have sl : Tendsto (fun n => sM (Mn n) ⌊y^2 * Mn n⌋₊) atTop (𝓝 y) := by
    have := sM_floor Ml (sq_nonneg y)
    rwa [sqrt_sq y0] at this
  have pos : ∀ᶠ n in atTop, 0 < Mn n := Ml.eventually_gt_atTop 0
  have le : ∀ᶠ n in atTop, sM (Mn n) ⌊y^2 * Mn n⌋₊ ≤ 3 := by
    filter_upwards [sl.eventually (gt_mem_nhds (show y < 3 by linarith))] with n hn
    exact hn.le
  have tI' : t ∈ Icc 0 T := isClosed_Icc.mem_of_tendsto tl (Eventually.of_forall tI)
  have cont := (Phi_cont G T (show (0:ℝ) ≤ 3 by norm_num)) (t, y) ⟨tI', y0, by linarith⟩
  have P : Tendsto (fun n => LIM.Phi g (tn n) (sM (Mn n) ⌊y^2 * Mn n⌋₊)) atTop (𝓝 (LIM.Phi g t y)) := by
    refine cont.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨tl.prodMk_nhds sl, ?_⟩)
    filter_upwards [le] with n hn
    exact ⟨tI n, sM_nonneg _ _, hn⟩
  have d : Tendsto (fun n => PhiK g (Mn n) ⌊y^2 * Mn n⌋₊ (tn n)
      - LIM.Phi g (tn n) (sM (Mn n) ⌊y^2 * Mn n⌋₊)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun e e0 => ?_
    have E := theoremE G (S := 3) (T := T) (e := e/2) (by norm_num) T0 (by linarith)
    filter_upwards [Ml.eventually E, le] with n hE hn
    rw [Real.dist_eq, sub_zero]
    exact (hE _ hn _ (tI n)).trans_lt (by linarith)
  have := d.add P
  rw [zero_add] at this
  exact this.congr fun n => by ring

/-- pointwise convergence along any sequence of times -/
lemma lam_tendsto (G : Cost g) {T t x : ℝ} (T0 : 0 ≤ T) {Mn : ℕ → ℕ} (Ml : Tendsto Mn atTop atTop)
    {tn : ℕ → ℝ} (tI : ∀ n, tn n ∈ Icc 0 T) (tl : Tendsto tn atTop (𝓝 t)) (x0 : 0 < x) (x1 : x < 1)
    (uniq : 0 < t → ∀ a b, Min' g t (sqrt x) a → Min' g t (sqrt x) b → a = b) :
    Tendsto (fun n => LIM.lam g (Mn n) ⌊x * Mn n⌋₊ (tn n)) atTop (𝓝 (lamX g t x)) := by
  have tI' : t ∈ Icc 0 T := isClosed_Icc.mem_of_tendsto tl (Eventually.of_forall tI)
  have t0 := tI'.1
  have s0 : 0 < sqrt x := sqrt_pos.2 x0
  set s := sqrt x with hs
  have s1 : s < 1 := by rw [hs, ← sqrt_one]; exact sqrt_lt_sqrt x0.le x1
  have sx : s^2 = x := sq_sqrt x0.le
  -- lam(t,x) > 0
  have lp : 0 < lamX g t x := by
    unfold lamX val
    have p := G.pos ((lab (LIM.Fc g) Lq t (sqrt x))^2)
    have := mul_nonneg t0 p.le
    exact div_pos p (by positivity)
  set d := log (s * lamX g t x) with hd
  have der := Phi_der G t0 x0 uniq
  rw [← hs, ← hd] at der
  have dl : d - log s = log (lamX g t x) := by
    rw [hd, log_mul s0.ne' lp.ne']; ring
  have main : Tendsto (fun n => log (LIM.lam g (Mn n) ⌊x * Mn n⌋₊ (tn n))) atTop (𝓝 (log (lamX g t x))) := by
    refine Metric.tendsto_nhds.2 fun e e0 => ?_
    -- a small step delta on either side
    have slope0 := hasDerivAt_iff_tendsto_slope_zero.1 der
    have right : Tendsto (fun δ => δ⁻¹ * (LIM.Phi g t (s+δ) - LIM.Phi g t s) - log (s+δ)) (𝓝[>] 0)
        (𝓝 (d - log s)) := by
      have a := slope0.mono_left (nhdsWithin_mono 0 (s := Ioi 0) (t := {0}ᶜ) fun y hy => ne_of_gt hy)
      have b : Tendsto (fun δ => log (s+δ)) (𝓝[>] (0:ℝ)) (𝓝 (log s)) := by
        have : Tendsto (fun δ : ℝ => s+δ) (𝓝[>] 0) (𝓝 (s+0)) :=
          tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.const_add s)
        rw [add_zero] at this
        exact this.log s0.ne'
      exact a.sub b
    have left : Tendsto (fun δ => δ⁻¹ * (LIM.Phi g t s - LIM.Phi g t (s-δ)) - log (s-δ)) (𝓝[>] 0)
        (𝓝 (d - log s)) := by
      have neg : Tendsto (fun δ : ℝ => -δ) (𝓝[>] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun δ : ℝ => -δ) (𝓝[>] 0) (𝓝 (-0)) :=
            tendsto_nhdsWithin_of_tendsto_nhds tendsto_id.neg
          rwa [neg_zero] at this
        · filter_upwards [self_mem_nhdsWithin] with y hy
          exact neg_ne_zero.2 (ne_of_gt hy)
      have a : Tendsto (fun δ => δ⁻¹ * (LIM.Phi g t s - LIM.Phi g t (s-δ))) (𝓝[>] 0) (𝓝 d) := by
        refine (slope0.comp neg).congr fun δ => ?_
        simp only [Function.comp, smul_eq_mul, inv_neg, ← sub_eq_add_neg]
        ring
      have b : Tendsto (fun δ => log (s-δ)) (𝓝[>] (0:ℝ)) (𝓝 (log s)) := by
        have : Tendsto (fun δ : ℝ => s-δ) (𝓝[>] 0) (𝓝 (s-0)) :=
          tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.const_sub s)
        rw [sub_zero] at this
        exact this.log s0.ne'
      exact a.sub b
    rw [dl] at right left
    have pick : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < s ∧
        log (lamX g t x) - e/2 < δ⁻¹ * (LIM.Phi g t (s+δ) - LIM.Phi g t s) - log (s+δ) ∧
        δ⁻¹ * (LIM.Phi g t s - LIM.Phi g t (s-δ)) - log (s-δ) < log (lamX g t x) + e/2 := by
      have small : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < s := nhdsWithin_le_nhds (gt_mem_nhds s0)
      filter_upwards [self_mem_nhdsWithin, small,
        right.eventually (lt_mem_nhds (show log (lamX g t x) - e/2 < log (lamX g t x) by linarith)),
        left.eventually (gt_mem_nhds (show log (lamX g t x) < log (lamX g t x) + e/2 by linarith))]
        with δ a b c f
      exact ⟨a, b, c, f⟩
    obtain ⟨δ, δ0, δs, hi, lo⟩ := pick.exists
    -- the three blocks
    have Pm := PhiK_tendsto G T0 Ml tI tl (y := s) s0.le (by linarith)
    have Pp := PhiK_tendsto G T0 Ml tI tl (y := s+δ) (by linarith) (by linarith)
    have Pl := PhiK_tendsto G T0 Ml tI tl (y := s-δ) (by linarith) (by linarith)
    have Sm : Tendsto (fun n => sM (Mn n) ⌊s^2 * Mn n⌋₊) atTop (𝓝 s) := by
      have := sM_floor Ml (sq_nonneg s); rwa [sqrt_sq s0.le] at this
    have Sp : Tendsto (fun n => sM (Mn n) ⌊(s+δ)^2 * Mn n⌋₊) atTop (𝓝 (s+δ)) := by
      have := sM_floor Ml (sq_nonneg (s+δ)); rwa [sqrt_sq (by linarith)] at this
    have Sl : Tendsto (fun n => sM (Mn n) ⌊(s-δ)^2 * Mn n⌋₊) atTop (𝓝 (s-δ)) := by
      have := sM_floor Ml (sq_nonneg (s-δ)); rwa [sqrt_sq (by linarith)] at this
    rw [sx] at Pm Sm
    have sdp : (s+δ) - s ≠ 0 := by rw [add_sub_cancel_left]; exact δ0.ne'
    have sdl : s - (s-δ) ≠ 0 := by rw [sub_sub_cancel]; exact δ0.ne'
    have Rp : Tendsto (fun n => (PhiK g (Mn n) ⌊(s+δ)^2 * Mn n⌋₊ (tn n) - PhiK g (Mn n) ⌊x * Mn n⌋₊ (tn n))
        / (sM (Mn n) ⌊(s+δ)^2 * Mn n⌋₊ - sM (Mn n) ⌊x * Mn n⌋₊) - log (sM (Mn n) ⌊(s+δ)^2 * Mn n⌋₊))
        atTop (𝓝 (δ⁻¹ * (LIM.Phi g t (s+δ) - LIM.Phi g t s) - log (s+δ))) := by
      have := ((Pp.sub Pm).div (Sp.sub Sm) sdp).sub (Sp.log (by linarith : (s+δ) ≠ 0))
      have e1 : (LIM.Phi g t (s+δ) - LIM.Phi g t s) / ((s+δ) - s) = δ⁻¹ * (LIM.Phi g t (s+δ) - LIM.Phi g t s) := by
        rw [add_sub_cancel_left, div_eq_inv_mul]
      rwa [e1] at this
    have Rl : Tendsto (fun n => (PhiK g (Mn n) ⌊x * Mn n⌋₊ (tn n) - PhiK g (Mn n) ⌊(s-δ)^2 * Mn n⌋₊ (tn n))
        / (sM (Mn n) ⌊x * Mn n⌋₊ - sM (Mn n) ⌊(s-δ)^2 * Mn n⌋₊) - log (sM (Mn n) ⌊(s-δ)^2 * Mn n⌋₊))
        atTop (𝓝 (δ⁻¹ * (LIM.Phi g t s - LIM.Phi g t (s-δ)) - log (s-δ))) := by
      have := ((Pm.sub Pl).div (Sm.sub Sl) sdl).sub (Sl.log (by linarith : (s-δ) ≠ 0))
      have e2 : (LIM.Phi g t s - LIM.Phi g t (s-δ)) / (s - (s-δ)) = δ⁻¹ * (LIM.Phi g t s - LIM.Phi g t (s-δ)) := by
        rw [sub_sub_cancel, div_eq_inv_mul]
      rwa [e2] at this
    have pos : ∀ᶠ n in atTop, 0 < Mn n := Ml.eventually_gt_atTop 0
    have o1 : ∀ᶠ n in atTop, sM (Mn n) ⌊x * Mn n⌋₊ < sM (Mn n) ⌊(s+δ)^2 * Mn n⌋₊ := by
      have := (Sp.sub Sm).eventually (lt_mem_nhds (show (0:ℝ) < (s+δ) - s by linarith))
      filter_upwards [this] with n hn
      linarith
    have o2 : ∀ᶠ n in atTop, sM (Mn n) ⌊(s-δ)^2 * Mn n⌋₊ < sM (Mn n) ⌊x * Mn n⌋₊ := by
      have := (Sm.sub Sl).eventually (lt_mem_nhds (show (0:ℝ) < s - (s-δ) by linarith))
      filter_upwards [this] with n hn
      linarith
    have o3 : ∀ᶠ n in atTop, 0 < sM (Mn n) ⌊(s-δ)^2 * Mn n⌋₊ :=
      Sl.eventually (lt_mem_nhds (by linarith))
    filter_upwards [pos, o1, o2, o3,
      Rp.eventually (lt_mem_nhds (show log (lamX g t x) - e < _ by linarith)),
      Rl.eventually (gt_mem_nhds (show _ < log (lamX g t x) + e by linarith))] with n M0 h1 h2 h3 up dn
    have i1 : ⌊x * Mn n⌋₊ ≤ ⌊(s+δ)^2 * Mn n⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right
        (by rw [← sx]; exact pow_le_pow_left₀ s0.le (by linarith) 2) (Nat.cast_nonneg _))
    have i2 : ⌊(s-δ)^2 * Mn n⌋₊ ≤ ⌊x * Mn n⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right
        (by rw [← sx]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2) (Nat.cast_nonneg _))
    have lpos := lam_pos G (Mn n) ⌊x * Mn n⌋₊ (tn n)
    have b1 := (block G M0 (tI n).1 i1).1
    have b2 := (block G M0 (tI n).1 i2).2 h3
    have c1 : (PhiK g (Mn n) ⌊(s+δ)^2 * Mn n⌋₊ (tn n) - PhiK g (Mn n) ⌊x * Mn n⌋₊ (tn n))
        / (sM (Mn n) ⌊(s+δ)^2 * Mn n⌋₊ - sM (Mn n) ⌊x * Mn n⌋₊)
        ≤ log (sM (Mn n) ⌊(s+δ)^2 * Mn n⌋₊ * LIM.lam g (Mn n) ⌊x * Mn n⌋₊ (tn n)) := by
      rw [div_le_iff₀ (sub_pos.2 h1)]; linarith [b1]
    have c2 : log (sM (Mn n) ⌊(s-δ)^2 * Mn n⌋₊ * LIM.lam g (Mn n) ⌊x * Mn n⌋₊ (tn n))
        ≤ (PhiK g (Mn n) ⌊x * Mn n⌋₊ (tn n) - PhiK g (Mn n) ⌊(s-δ)^2 * Mn n⌋₊ (tn n))
        / (sM (Mn n) ⌊x * Mn n⌋₊ - sM (Mn n) ⌊(s-δ)^2 * Mn n⌋₊) := by
      rw [le_div_iff₀ (sub_pos.2 h2), mul_comm]; exact b2
    rw [log_mul (h3.trans (h2.trans h1)).ne' lpos.ne'] at c1
    rw [log_mul h3.ne' lpos.ne'] at c2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have ex := main.rexp
  rw [exp_log lp] at ex
  exact ex.congr fun n => exp_log (lam_pos G _ _ _)

/-- at each positive time all but countably many shares have one minimiser -/
lemma nonuniq_countable (G : Cost g) {t : ℝ} (t0 : 0 < t) :
    {x : ℝ | 0 < x ∧ ¬ ∀ a b, Min' g t (sqrt x) a → Min' g t (sqrt x) b → a = b}.Countable := by
  have h := flux_game G
  set B := {s : ℝ | 0 < s ∧ rmin (LIM.Fc g) Lq t s < rmax (LIM.Fc g) Lq t s} with hB
  have disj : B.PairwiseDisjoint (fun s => Ioo (rmin (LIM.Fc g) Lq t s) (rmax (LIM.Fc g) Lq t s)) := by
    have key : ∀ a ∈ B, ∀ b ∈ B, a < b →
        Disjoint (Ioo (rmin (LIM.Fc g) Lq t a) (rmax (LIM.Fc g) Lq t a))
          (Ioo (rmin (LIM.Fc g) Lq t b) (rmax (LIM.Fc g) Lq t b)) := by
      intro a ha b hb ab
      have lt := M2 h G t0 ha.1.le ab (rmax_min h t0.ne' ha.1.le) (rmin_min h t0.ne' hb.1.le)
      exact Set.disjoint_left.2 fun y y1 y2 => by
        have := y1.2.trans (lt.trans y2.1)
        exact lt_irrefl _ this
    intro a ha b hb ne
    rcases lt_or_gt_of_ne ne with c | c
    · exact key a ha b hb c
    · exact (key b hb a ha c).symm
  have cb : B.Countable := disj.countable_of_isOpen (fun _ _ => isOpen_Ioo) fun s hs => nonempty_Ioo.2 hs.2
  refine (cb.image fun s => s^2).mono ?_
  rintro x ⟨x0, nu⟩
  have s0 : 0 < sqrt x := sqrt_pos.2 x0
  refine ⟨sqrt x, ⟨s0, ?_⟩, sq_sqrt x0.le⟩
  by_contra c
  refine nu fun a b ha hb => ?_
  have e : ∀ a, Min' g t (sqrt x) a → a = rmin (LIM.Fc g) Lq t (sqrt x) := fun a ha =>
    le_antisymm ((le_rmax h t0.ne' ha).trans (not_lt.1 c)) (rmin_le h t0.ne' ha)
  rw [e a ha, e b hb]

/-- **Theorem F** -/
theorem theoremF (G : Cost g) (T : ℝ) : ThmF g T := by
  intro e e0
  by_contra bad
  rw [Filter.not_eventually] at bad
  obtain ⟨Mn, Mm, hM'⟩ := extraction_of_frequently_atTop bad
  have ex : ∀ n, ∃ t ∈ Icc 0 T, e < ∫ x in (0:ℝ)..1, |LIM.lam g (Mn n) ⌊x * Mn n⌋₊ t - lamX g t x| := by
    intro n
    have := hM' n
    push Not at this
    exact this
  choose tn tI big using ex
  obtain ⟨t, tI', φ, φm, tl⟩ := isCompact_Icc.tendsto_subseq tI
  have T0 : 0 ≤ T := tI'.1.trans tI'.2
  have Ml : Tendsto (fun n => Mn (φ n)) atTop atTop := (Mm.comp φm).tendsto_atTop
  have g0 := G.pos 0
  have h := flux_game G
  have anti : ∀ n, Antitone (fun x : ℝ => LIM.lam g (Mn (φ n)) ⌊x * Mn (φ n)⌋₊ (tn (φ n)))
      ∧ Antitone (fun x => lamX g (tn (φ n)) x) := fun n =>
    ⟨lamF_anti G _ (tI _).1, val_anti h G (tI _).1⟩
  have lim : Tendsto (fun n => ∫ x in (0:ℝ)..1,
      |LIM.lam g (Mn (φ n)) ⌊x * Mn (φ n)⌋₊ (tn (φ n)) - lamX g (tn (φ n)) x|) atTop
      (𝓝 (∫ _ in (0:ℝ)..1, (0:ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => g 0 + g 0)
      (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => Eventually.of_forall fun x _ => ?_)
      intervalIntegrable_const ?_
    · exact (((anti n).1.measurable.sub (anti n).2.measurable).norm).aestronglyMeasurable
    · have a := lam_range G (Mn (φ n)) ⌊x * Mn (φ n)⌋₊ (tI (φ n)).1
      have b : 0 ≤ lamX g (tn (φ n)) x ∧ lamX g (tn (φ n)) x ≤ g 0 := val_bounds h G (tI (φ n)).1 x
      rw [Real.norm_eq_abs, abs_abs, abs_le]
      constructor <;> linarith [a.1, a.2, b.1, b.2]
    have null : ({1} ∪ {x : ℝ | 0 < t ∧ 0 < x ∧ ¬ ∀ a b, Min' g t (sqrt x) a → Min' g t (sqrt x) b → a = b}
        : Set ℝ).Countable := by
      refine (countable_singleton _).union ?_
      by_cases tp : 0 < t
      · exact (nonuniq_countable G tp).mono fun x hx => hx.2
      · exact countable_empty.mono fun x hx => tp hx.1
    filter_upwards [null.ae_notMem volume] with x hx hI
    rw [uIoc_of_le zero_le_one] at hI
    have x1 : x < 1 := lt_of_le_of_ne hI.2 fun c => hx (Or.inl c)
    have uniq : 0 < t → ∀ a b, Min' g t (sqrt x) a → Min' g t (sqrt x) b → a = b := fun tp => by
      by_contra c
      exact hx (Or.inr ⟨tp, hI.1, c⟩)
    have a := lam_tendsto G T0 Ml (fun n => tI (φ n)) tl hI.1 x1 uniq
    have b := lamX_tendsto G tI'.1 hI.1 uniq (fun n => tI (φ n)) tl
    have := (a.sub b).abs
    rwa [sub_self, abs_zero] at this
  rw [intervalIntegral.integral_zero] at lim
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds e0)).exists
  exact absurd (big (φ n)) (not_lt.2 hn.le)

/-! ## Theorem D without the hypothesis -/

/-- **Theorem D (ii)**: (a) the lattice error tends to 0, (b) the planner has one minimiser everywhere,
(c) no crossing below share one -/
theorem D_ii' {g' : ℝ → ℝ} (G : Cost g) (gd : ∀ y ∈ Ioo (0:ℝ) 1, HasDerivAt g (g' y) y) {T : ℝ} (T0 : 0 < T) :
    (Tendsto (fun M => ∫ t in (0:ℝ)..T, err g M t) atTop (𝓝 0) ↔ Unique g T) ∧
    (Unique g T ↔ CondC g g' T) :=
  D_ii G gd T0 (theoremF G T)

/-- **Theorem D (iii)**: the error stays positive over every time interval in which z jumps -/
theorem D_iii' (G : Cost g) {ta t0 tb s0 a b : ℝ} (ta0 : 0 ≤ ta) (t0a : ta < t0) (t0b : t0 < tb)
    (s00 : 0 < s0) (s01 : s0 < 1) (ma : IsMin (Fp g) Lp t0 s0 a) (mb : IsMin (Fp g) Lp t0 s0 b)
    (ab : a < b) : 0 < ∫ t in ta..tb, gapX g t :=
  D_iii G (theoremF G tb) ta0 t0a t0b le_rfl s00 s01 ma mb ab

end LIMF

#print axioms LIMF.D_ii'
#print axioms LIMF.D_iii'
#print axioms LIMF.theoremF
