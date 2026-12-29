/- MZPLAN.lean: the control problem for the mean-zero cost (PROOF.md section 4), on top of GENG. -/
import GENG
import MZ

set_option linter.all false
set_option maxHeartbeats 1000000

namespace Exit

open Set Real Finset Filter MeasureTheory
open scoped Topology NNReal

variable {m N : ℕ}

/-- running cost of a d-state flow -/
noncomputable def runD (T : ℝ) (mu : ℝ → Fin (m+1) → ℝ) (al : ℝ → Fin (m+1) → Fin (m+1) → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..T, (∑ i, mu t i * ∑ j ∈ univ.erase i, (al t i j)^2)/2

/-- all costs of the control problem with terminal cost G0(mu_0) -/
def costsG (G0 : ℝ → ℝ) (T : ℝ) (mu0 : Fin (m+1) → ℝ) : Set ℝ :=
  {c | ∃ mu al, AdmD T mu0 mu al ∧ c = runD T mu al + G0 (mu T 0)}

/-- the one dimensional cost of ending at share r^2 -/
noncomputable def fr (G0 : ℝ → ℝ) (x r : ℝ) : ℝ := G0 (r^2) + 2*(sqrt x - r)^2

/-- u(x) = the least of the one dimensional costs -/
noncomputable def uG (G0 : ℝ → ℝ) (x : ℝ) : ℝ := sInf (fr G0 x '' Icc 0 (sqrt x))

/-! ## Paths which attain the bound -/

lemma path_run {T x0 sg : ℝ} (T0 : 0 < T) (h1 : x0 ≤ 1) (h0 : 0 ≤ x0) (sg0 : 0 < sg) (sgs : sg ≤ sqrt x0) :
    ∃ x al : ℝ → ℝ, Adm T x0 x al (fun _ => 0) ∧ (∫ t in (0:ℝ)..T, (x t * (al t)^2 + (1 - x t) * (0:ℝ)^2)/2) = 2*(sqrt x0 - sg)^2/T ∧ x T = sg^2 := by
  set s := sqrt x0 with hs
  have ss : s^2 = x0 := sq_sqrt h0
  have s0 : 0 ≤ s := sqrt_nonneg _
  have s1 : s ≤ 1 := by have := sqrt_le_sqrt h1; rwa [sqrt_one] at this
  set r : ℝ → ℝ := fun t => s - (s - sg)*t/T with hr
  have rb : ∀ t ∈ Icc 0 T, sg ≤ r t ∧ r t ≤ s := by
    intro t ht
    have q0 : 0 ≤ t/T := div_nonneg ht.1 T0.le
    have q1 : t/T ≤ 1 := by rw [div_le_one T0]; exact ht.2
    have e : r t = s - (s-sg)*(t/T) := by simp only [hr]; ring
    have m1 := mul_le_mul_of_nonneg_left q1 (sub_nonneg.2 sgs)
    have m2 := mul_nonneg (sub_nonneg.2 sgs) q0
    rw [e]; constructor <;> linarith
  have rc : Continuous r := continuous_const.sub ((continuous_const.mul continuous_id).div_const T)
  have rd : ∀ t, HasDerivAt r (-((s-sg)/T)) t := by
    intro t
    refine ((((hasDerivAt_id t).const_mul (s-sg)).div_const T).const_sub s).congr_deriv ?_
    ring
  set x : ℝ → ℝ := fun t => (r t)^2 with hx
  set al : ℝ → ℝ := fun t => 2*(s-sg)/(T * r t) with hal
  have uI : uIcc (0:ℝ) T = Icc 0 T := Set.uIcc_of_le T0.le
  have alc : ContinuousOn al (uIcc 0 T) := by
    rw [uI]
    refine continuousOn_const.div (continuous_const.mul rc).continuousOn fun t ht => ?_
    exact (mul_pos T0 (lt_of_lt_of_le sg0 (rb t ht).1)).ne'
  have flux : ∀ t ∈ Icc 0 T, x t * al t = 2*(s-sg)/T * r t := by
    intro t ht
    have rp := (lt_of_lt_of_le sg0 (rb t ht).1).ne'
    have := T0.ne'
    simp only [hx, hal]; field_simp
  have adm : Adm T x0 x al (fun _ => 0) := by
    refine ⟨fun t ht => ?_, fun _ _ => le_rfl, alc.intervalIntegrable, intervalIntegrable_const,
      (alc.pow 2).intervalIntegrable, by simp, (rc.pow 2).continuousOn, fun t ht => ?_, fun t ht => ?_⟩
    · exact div_nonneg (by linarith) (mul_nonneg T0.le (le_trans sg0.le (rb t ht).1))
    · have q := rb t ht
      refine ⟨sq_nonneg _, ?_⟩
      exact pow_le_one₀ (le_trans sg0.le q.1) (q.2.trans s1)
    · have sub : uIcc 0 t ⊆ Icc 0 T := by
        rw [Set.uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2
      have i : ∫ u in (0:ℝ)..t, ((1 - x u) * 0 - x u * al u) = x t - x 0 := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => ?_) ?_
        · rw [mul_zero, zero_sub, flux u (sub hu)]
          refine ((rd u).pow 2).congr_deriv ?_
          simp; ring
        · refine ContinuousOn.intervalIntegrable ?_
          simp only [mul_zero, zero_sub]
          exact (((rc.pow 2).continuousOn).mul (alc.mono (by rw [uI]; exact sub))).neg
      have x00 : x 0 = x0 := by simp [hx, hr, ss]
      rw [i, x00]; ring
  refine ⟨x, al, adm, ?_⟩
  have run : ∫ t in (0:ℝ)..T, (x t * (al t)^2 + (1 - x t) * (0:ℝ)^2)/2 = 2*(s-sg)^2/T := by
    rw [intervalIntegral.integral_congr (g := fun _ => 2*(s-sg)^2/T^2) (fun t ht => by
      rw [uI] at ht
      have rp := (lt_of_lt_of_le sg0 (rb t ht).1).ne'
      have := T0.ne'
      simp only [hx, hal]; field_simp; ring)]
    have := T0.ne'
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp
  have xT : x T = sg^2 := by
    have : r T = sg := by simp only [hr]; rw [mul_div_cancel_right₀ _ T0.ne']; ring
    simp only [hx, this]
  exact ⟨run, xT⟩

lemma upperD_run (m0 : 0 < m) {T : ℝ} (T0 : 0 < T) {mu0 : Fin (m+1) → ℝ} (p0 : ∀ i, 0 ≤ mu0 i)
    (s0 : ∑ i, mu0 i = 1) {x al : ℝ → ℝ} (h : Adm ((m:ℝ)*T) (mu0 0) x al (fun _ => 0)) :
    ∃ mu be, AdmD T mu0 mu be ∧ mu T 0 = x (m*T) ∧
      (∫ t in (0:ℝ)..T, (∑ i, mu t i * ∑ j ∈ univ.erase i, (be t i j)^2)/2)
        = ∫ s in (0:ℝ)..((m:ℝ)*T), (x s * (al s)^2)/2 := by
  have mr : (0:ℝ) < m := by exact_mod_cast m0
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast m0
  have mT : (0:ℝ) < m*T := mul_pos mr T0
  have uI : uIcc (0:ℝ) T = Icc 0 T := uIcc_of_le T0.le
  set E : Finset (Fin (m+1)) := univ.erase 0 with hE
  have Ec : (E.card : ℝ) = m := by rw [hE, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; simp
  have mem : ∀ t ∈ Icc 0 T, (m:ℝ)*t ∈ Icc 0 ((m:ℝ)*T) := fun t ht =>
    ⟨mul_nonneg mr.le ht.1, mul_le_mul_of_nonneg_left ht.2 mr.le⟩
  have xc : ContinuousOn x (uIcc 0 ((m:ℝ)*T)) := by rw [uIcc_of_le mT.le]; exact h.cont
  have xal : IntervalIntegrable (fun s => x s * al s) volume 0 ((m:ℝ)*T) := h.al_int.continuousOn_mul xc
  -- x decreases
  have dec : ∀ s ∈ Icc 0 ((m:ℝ)*T), x s = mu0 0 - ∫ u in (0:ℝ)..s, x u * al u := by
    intro s hs
    have st := h.state s hs
    simp only [mul_zero, zero_sub] at st
    rw [intervalIntegral.integral_neg, ← sub_eq_add_neg] at st
    exact st
  have xle : ∀ s ∈ Icc 0 ((m:ℝ)*T), x s ≤ mu0 0 := by
    intro s hs
    have q : 0 ≤ ∫ u in (0:ℝ)..s, x u * al u :=
      intervalIntegral.integral_nonneg hs.1 fun u hu => by
        have uT : u ∈ Icc 0 ((m:ℝ)*T) := ⟨hu.1, hu.2.trans hs.2⟩
        exact mul_nonneg (h.share u uT).1 (h.al_nonneg u uT)
    rw [dec s hs]; linarith
  set mu : ℝ → Fin (m+1) → ℝ := fun t i => if i = 0 then x (m*t) else mu0 i + (mu0 0 - x (m*t))/m with hmu
  set be : ℝ → Fin (m+1) → Fin (m+1) → ℝ := fun t i j => if i = 0 ∧ j ≠ 0 then al (m*t) else 0 with hbe
  have scale : ∀ f : ℝ → ℝ, IntervalIntegrable f volume 0 ((m:ℝ)*T) →
      IntervalIntegrable (fun t => f (m*t)) volume 0 T := by
    intro f hf
    have := hf.comp_mul_left (c := (m:ℝ))
    have e : (m:ℝ)*T/m = T := by field_simp
    simpa only [zero_div, e] using this
  have ch : ∀ (f : ℝ → ℝ) (t : ℝ), ∫ s in (0:ℝ)..t, (m:ℝ) * f (m*s) = ∫ u in (0:ℝ)..(m*t), f u := by
    intro f t
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left f mr.ne',
      mul_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ mr.ne', one_mul]
  have m0' : ∀ i : Fin (m+1), i ∈ E ↔ i ≠ 0 := fun i => by simp [hE]
  have mu00 : ∀ t, mu t 0 = x (m*t) := fun t => by simp [hmu]
  have muj : ∀ t i, i ≠ 0 → mu t i = mu0 i + (mu0 0 - x (m*t))/m := fun t i hi => by simp [hmu, hi]
  have adm : AdmD T mu0 mu be := by
    refine ⟨fun t ht i j => ?_, fun i j => ?_, fun i j => ?_, fun i => ?_, fun t ht => ⟨fun i => ?_, ?_⟩,
      fun t ht i => ?_⟩
    · simp only [hbe]
      split
      · exact h.al_nonneg _ (mem t ht)
      · exact le_rfl
    · by_cases c : i = 0 ∧ j ≠ 0
      · simp only [hbe, if_pos c]; exact scale al h.al_int
      · simp only [hbe, if_neg c]; exact intervalIntegrable_const
    · by_cases c : i = 0 ∧ j ≠ 0
      · simp only [hbe, if_pos c]; exact scale (fun s => (al s)^2) h.al_sq
      · simp only [hbe, if_neg c]; exact intervalIntegrable_const
    · have cx : ContinuousOn (fun t => x (m*t)) (Icc 0 T) :=
        h.cont.comp (continuous_const.mul continuous_id).continuousOn mem
      by_cases c : i = 0
      · simp only [hmu, if_pos c]; exact cx
      · simp only [hmu, if_neg c]; exact continuousOn_const.add ((continuousOn_const.sub cx).div_const _)
    · by_cases c : i = 0
      · rw [c, mu00]; exact (h.share _ (mem t ht)).1
      · rw [muj t i c]
        exact add_nonneg (p0 i) (div_nonneg (sub_nonneg.2 (xle _ (mem t ht))) mr.le)
    · rw [← add_sum_erase univ (fun i => mu t i) (mem_univ 0), mu00,
        sum_congr rfl (fun i hi => muj t i (ne_of_mem_erase hi)), sum_add_distrib, sum_const, nsmul_eq_mul,
        ← hE, Ec]
      have r : mu0 0 + ∑ i ∈ E, mu0 i = 1 := by
        rw [hE, add_sum_erase univ mu0 (mem_univ 0)]; exact s0
      have e : (m:ℝ) * ((mu0 0 - x (m*t))/m) = mu0 0 - x (m*t) := by field_simp
      rw [e]; linarith
    · have d := dec _ (mem t ht)
      by_cases c : i = 0
      · have flux : ∀ s, ∑ j, (mu s j * be s j i - mu s i * be s i j)
            = -((m:ℝ) * (x (m*s) * al (m*s))) := by
          intro s
          have z : ∀ j, be s j 0 = 0 := fun j => by
            simp only [hbe]
            exact if_neg fun q => q.2 rfl
          rw [c, ← add_sum_erase univ (fun j => mu s j * be s j 0 - mu s 0 * be s 0 j) (mem_univ 0), ← hE]
          have o : ∀ j ∈ E, mu s j * be s j 0 - mu s 0 * be s 0 j = -(x (m*s) * al (m*s)) := by
            intro j hj
            rw [z j, mu00]
            simp only [hbe]
            rw [if_pos ⟨trivial, ne_of_mem_erase hj⟩]; ring
          rw [sum_congr rfl o, sum_const, nsmul_eq_mul, Ec]
          ring
        rw [c] at flux ⊢
        simp only [flux]
        rw [intervalIntegral.integral_neg, ch (fun u => x u * al u), mu00]
        linarith
      · have flux : ∀ s, ∑ j, (mu s j * be s j i - mu s i * be s i j) = x (m*s) * al (m*s) := by
          intro s
          rw [sum_eq_single (0 : Fin (m+1))]
          · have z : be s i 0 = 0 := by simp only [hbe]; exact if_neg fun q => c q.1
            rw [z, mu00]
            simp only [hbe]
            rw [if_pos ⟨trivial, c⟩]; ring
          · intro j _ j0
            have z1 : be s j i = 0 := by simp only [hbe]; exact if_neg fun q => j0 q.1
            have z2 : be s i j = 0 := by simp only [hbe]; exact if_neg fun q => c q.1
            rw [z1, z2]; ring
          · exact fun q => absurd (Finset.mem_univ _) q
        have q : ∫ s in (0:ℝ)..t, x (m*s) * al (m*s) = (mu0 0 - x (m*t))/m := by
          have k := ch (fun u => x u * al u) t
          rw [intervalIntegral.integral_const_mul] at k
          rw [eq_div_iff mr.ne', mul_comm, k]
          linarith
        rw [muj t i c]
        simp only [flux, q]
  refine ⟨mu, be, adm, mu00 T, ?_⟩
  set r : ℝ → ℝ := fun s => (x s * (al s)^2)/2 with hr
  have run : ∀ t, (∑ i, mu t i * ∑ j ∈ univ.erase i, (be t i j)^2)/2 = (m:ℝ) * r (m*t) := by
    intro t
    rw [sum_eq_single (0 : Fin (m+1))]
    · rw [mu00, ← hE]
      have o : ∀ j ∈ E, (be t 0 j)^2 = (al (m*t))^2 := fun j hj => by
        simp only [hbe]
        rw [if_pos ⟨trivial, ne_of_mem_erase hj⟩]
      rw [sum_congr rfl o, sum_const, nsmul_eq_mul, Ec]
      simp only [hr]; ring
    · intro i _ i0
      have o : ∀ j ∈ univ.erase i, (be t i j)^2 = 0 := fun j _ => by
        have z : be t i j = 0 := by simp only [hbe]; exact if_neg fun q => i0 q.1
        rw [z]; ring
      rw [sum_eq_zero o, mul_zero]
    · exact fun q => absurd (Finset.mem_univ _) q
  simp only [run]
  rw [ch r T]


lemma run_int {T : ℝ} (T0 : 0 ≤ T) {mu0 : Fin (m+1) → ℝ} {mu : ℝ → Fin (m+1) → ℝ}
    {al : ℝ → Fin (m+1) → Fin (m+1) → ℝ} (h : AdmD T mu0 mu al) :
    IntervalIntegrable (fun t => (∑ i, mu t i * ∑ j ∈ univ.erase i, (al t i j)^2)/2) volume 0 T := by
  have sqint : ∀ (s : Finset (Fin (m+1))) (f : Fin (m+1) → ℝ → ℝ),
      (∀ j ∈ s, IntervalIntegrable (f j) volume 0 T) → IntervalIntegrable (fun t => ∑ j ∈ s, f j t) volume 0 T := by
    intro s f hf
    have := IntervalIntegrable.sum s hf
    have e : (∑ i ∈ s, f i) = fun t => ∑ j ∈ s, f j t := by funext t; rw [Finset.sum_apply]
    rwa [e] at this
  refine (sqint univ (fun i t => mu t i * ∑ j ∈ univ.erase i, (al t i j)^2) fun i _ => ?_).div_const _
  exact (sqint _ (fun j t => (al t i j)^2) fun j _ => h.sq i j).continuousOn_mul
    (by rw [uIcc_of_le T0]; exact h.cont i)

/-- **The running cost is at least that of the straight way to the end share.** -/
theorem run_ge (m0 : 0 < m) {T : ℝ} (T0 : 0 < T) {mu0 : Fin (m+1) → ℝ} (p0 : ∀ i, 0 ≤ mu0 i)
    (s0 : ∑ i, mu0 i = 1) {mu : ℝ → Fin (m+1) → ℝ} {al : ℝ → Fin (m+1) → Fin (m+1) → ℝ}
    (h : AdmD T mu0 mu al) (le : mu T 0 ≤ mu0 0) :
    2*(sqrt (mu0 0) - sqrt (mu T 0))^2/((m:ℝ)*T) ≤ runD T mu al := by
  have mT : (0:ℝ) < m*T := mul_pos (by exact_mod_cast m0) T0
  have h1 : mu0 0 ≤ 1 := by
    rw [← s0]; exact single_le_sum (fun i _ => p0 i) (mem_univ 0)
  obtain ⟨x, a1, a0, adm, xT, cost⟩ := reduceG m0 T0 (p0 0) h
  have w0 : 0 ≤ mu T 0 := ((h.simplex T ⟨T0.le, le_rfl⟩).1 0)
  set run := ∫ t in (0:ℝ)..((m:ℝ)*T), (x t * (a1 t)^2 + (1 - x t) * (a0 t)^2)/2 with hrun
  have run0 := run_nonneg mT.le adm
  set big := run + 1 with hbig
  set G0 : ℝ → ℝ := fun y => if y ≤ mu T 0 then 0 else big with hG
  have mono : MonotoneOn G0 (Icc 0 1) := by
    intro a _ b _ ab
    simp only [hG]
    split_ifs with c d
    · exact le_rfl
    · linarith
    · exact absurd (ab.trans ‹b ≤ mu T 0›) c
    · exact le_rfl
  obtain ⟨y, hy, k⟩ := lower_two mono mT (p0 0) h1 adm
  have e : G0 (x ((m:ℝ)*T)) = 0 := by simp only [hG, xT]; rw [if_pos le_rfl]
  rw [e, add_zero, ← hrun] at k
  have yw : y ≤ mu T 0 := by
    by_contra c
    have e1 : G0 y = big := by simp only [hG]; rw [if_neg c]
    have : 0 ≤ 2*(sqrt (mu0 0) - sqrt y)^2/((m:ℝ)*T) := div_nonneg (by positivity) mT.le
    rw [e1] at k; linarith
  have e2 : G0 y = 0 := by simp only [hG]; rw [if_pos yw]
  rw [e2, zero_add] at k
  refine le_trans ?_ (k.trans cost)
  refine div_le_div_of_nonneg_right ?_ mT.le
  have a : sqrt y ≤ sqrt (mu T 0) := sqrt_le_sqrt yw
  have b : sqrt (mu T 0) ≤ sqrt (mu0 0) := sqrt_le_sqrt le
  have := pow_le_pow_left₀ (sub_nonneg.2 b) (show sqrt (mu0 0) - sqrt (mu T 0) ≤ sqrt (mu0 0) - sqrt y by linarith) 2
  linarith

/-- **The control problem**, any nondecreasing G0 and any x for which `fr G0 x` has a strict minimiser r0 inside
(0, sqrt x): the minimum is fr r0, it is attained, and every optimal flow ends at share r0^2 and never goes below. -/
theorem plan (m0 : 0 < m) {G0 : ℝ → ℝ} (mono : MonotoneOn G0 (Icc 0 1)) {x r0 : ℝ} (x0 : 0 ≤ x)
    (r00 : 0 < r0) (r0x : r0 < sqrt x)
    (strict : ∀ r ∈ Icc 0 (sqrt x), fr G0 x r ≤ fr G0 x r0 → r = r0)
    (min : ∀ r ∈ Icc 0 (sqrt x), fr G0 x r0 ≤ fr G0 x r)
    {mu0 : Fin (m+1) → ℝ} (p0 : ∀ i, 0 ≤ mu0 i) (s0 : ∑ i, mu0 i = 1) (hx : mu0 0 = x) :
    IsLeast (costsG G0 (1/m) mu0) (fr G0 x r0) ∧
    (∀ mu al, AdmD (1/m) mu0 mu al → runD (1/m) mu al + G0 (mu (1/m) 0) ≤ fr G0 x r0 →
      mu (1/m) 0 = r0^2 ∧ ∀ t ∈ Icc (0:ℝ) (1/m), r0^2 ≤ mu t 0) := by
  have mr : (0:ℝ) < m := by exact_mod_cast m0
  have T0 : (0:ℝ) < 1/m := by positivity
  have mT : (m:ℝ)*(1/m) = 1 := mul_one_div_cancel mr.ne'
  have x1 : x ≤ 1 := by
    rw [← hx, ← s0]; exact single_le_sum (fun i _ => p0 i) (mem_univ 0)
  have sx : sqrt x^2 = x := sq_sqrt x0
  have r02 : r0^2 < x := by rw [← sx]; exact pow_lt_pow_left₀ r0x r00.le two_ne_zero
  have inI : r0 ∈ Icc 0 (sqrt x) := ⟨r00.le, r0x.le⟩
  have endI : sqrt x ∈ Icc 0 (sqrt x) := ⟨sqrt_nonneg _, le_rfl⟩
  -- every admissible flow
  have key : ∀ mu al, AdmD (1/m) mu0 mu al → runD (1/m) mu al + G0 (mu (1/m) 0) ≤ fr G0 x r0 →
      mu (1/m) 0 = r0^2 ∧ mu (1/m) 0 ≤ x ∧ fr G0 x r0 ≤ runD (1/m) mu al + G0 (mu (1/m) 0) := by
    intro mu al h le
    set w := mu (1/m) 0 with hw
    have T1 : (1/m : ℝ) ∈ Icc (0:ℝ) (1/m) := ⟨T0.le, le_rfl⟩
    have w0 : 0 ≤ w := (h.simplex _ T1).1 0
    have w1 : w ≤ 1 := by
      rw [← (h.simplex _ T1).2]
      exact single_le_sum (f := fun i => mu (1/m) i) (fun i _ => (h.simplex _ T1).1 i) (mem_univ 0)
    have run0 : 0 ≤ runD (1/m) mu al := by
      refine intervalIntegral.integral_nonneg T0.le fun t ht => div_nonneg ?_ (by norm_num)
      exact sum_nonneg fun i _ => mul_nonneg ((h.simplex t ht).1 i) (sum_nonneg fun j _ => sq_nonneg _)
    have wx : w < x := by
      by_contra c
      push Not at c
      have h1 : G0 x ≤ G0 w := mono ⟨x0, x1⟩ ⟨w0, w1⟩ c
      have e : fr G0 x (sqrt x) = G0 x := by unfold fr; rw [sx]; simp
      have h2 : fr G0 x (sqrt x) ≤ fr G0 x r0 := by rw [e]; linarith
      exact r0x.ne' (strict _ endI h2)
    have rw' : sqrt w ∈ Icc 0 (sqrt x) := ⟨sqrt_nonneg _, sqrt_le_sqrt wx.le⟩
    have rg := run_ge m0 T0 p0 s0 h (by rw [hx]; exact wx.le)
    rw [mT, div_one, hx, ← hw] at rg
    have e : fr G0 x (sqrt w) = G0 w + 2*(sqrt x - sqrt w)^2 := by unfold fr; rw [sq_sqrt w0]
    have h2 : fr G0 x (sqrt w) ≤ fr G0 x r0 := by rw [e]; linarith
    have eq := strict _ rw' h2
    refine ⟨by rw [← eq, sq_sqrt w0], wx.le, ?_⟩
    have := min _ rw'
    rw [e] at this; linarith
  have value : ∀ mu al, AdmD (1/m) mu0 mu al → fr G0 x r0 ≤ runD (1/m) mu al + G0 (mu (1/m) 0) := by
    intro mu al h
    rcases le_total (runD (1/m) mu al + G0 (mu (1/m) 0)) (fr G0 x r0) with c | c
    · exact (key mu al h c).2.2
    · exact c
  refine ⟨⟨?_, ?_⟩, fun mu al h le => ?_⟩
  · -- the linear flow
    obtain ⟨y, a, adm, run, yT⟩ := path_run (T := (m:ℝ)*(1/m)) (x0 := x) (sg := r0) (by rw [mT]; norm_num) x1 x0
      r00 r0x.le
    have adm' : Adm ((m:ℝ)*(1/m)) (mu0 0) y a (fun _ => 0) := by rw [hx]; exact adm
    obtain ⟨mu, be, admD, muT, runD'⟩ := upperD_run m0 T0 p0 s0 adm'
    refine ⟨mu, be, admD, ?_⟩
    have e2 : (∫ s in (0:ℝ)..((m:ℝ)*(1/m)), (y s * (a s)^2)/2) = 2*(sqrt x - r0)^2 := by
      have : (∫ s in (0:ℝ)..((m:ℝ)*(1/m)), (y s * (a s)^2)/2)
          = ∫ t in (0:ℝ)..((m:ℝ)*(1/m)), (y t * (a t)^2 + (1 - y t) * (0:ℝ)^2)/2 :=
        intervalIntegral.integral_congr fun s _ => by ring
      rw [this, run, mT, div_one]
    unfold runD fr
    rw [runD', e2, muT, yT]; ring
  · rintro c ⟨mu, al, h, rfl⟩
    exact value mu al h
  · obtain ⟨wr, wx, _⟩ := key mu al h le
    refine ⟨wr, fun t ht => ?_⟩
    by_contra c
    push Not at c
    have t0 : 0 < t := by
      rcases ht.1.eq_or_lt with z | p
      · exfalso
        have i := h.state 0 ⟨le_rfl, T0.le⟩ 0
        rw [intervalIntegral.integral_same, add_zero] at i
        rw [← z, i, hx] at c
        linarith
      · exact p
    have sub : uIcc (0:ℝ) t ⊆ uIcc 0 (1/m) := by
      rw [uIcc_of_le t0.le, uIcc_of_le T0.le]; exact Icc_subset_Icc le_rfl ht.2
    have subI : Icc (0:ℝ) t ⊆ Icc 0 (1/m) := Icc_subset_Icc le_rfl ht.2
    have cut : AdmD t mu0 mu al :=
      ⟨fun s hs => h.nonneg s (subI hs), fun i j => (h.int i j).mono_set sub, fun i j => (h.sq i j).mono_set sub,
        fun i => (h.cont i).mono subI, fun s hs => h.simplex s (subI hs), fun s hs => h.state s (subI hs)⟩
    have z0 : 0 ≤ mu t 0 := (h.simplex t ht).1 0
    have zx : mu t 0 ≤ mu0 0 := by rw [hx]; linarith
    have rg := run_ge m0 t0 p0 s0 cut zx
    have mono' : runD t mu al ≤ runD (1/m) mu al := by
      refine intervalIntegral.integral_mono_interval le_rfl t0.le ht.2 ?_ (run_int T0.le h)
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_)
      have hs' : s ∈ Icc (0:ℝ) (1/m) := ⟨hs.1.le, hs.2⟩
      exact div_nonneg (sum_nonneg fun i _ => mul_nonneg ((h.simplex s hs').1 i)
        (sum_nonneg fun j _ => sq_nonneg _)) (by norm_num)
    have mt1 : (m:ℝ)*t ≤ 1 := by
      have := mul_le_mul_of_nonneg_left ht.2 mr.le
      rwa [mT] at this
    have mt0 : 0 < (m:ℝ)*t := mul_pos mr t0
    set w := mu (1/m) 0 with hw
    have w0 : 0 ≤ w := by rw [wr]; positivity
    have lt : sqrt (mu t 0) < sqrt w := sqrt_lt_sqrt z0 (by rw [wr]; exact c)
    have wle : sqrt w ≤ sqrt x := sqrt_le_sqrt wx
    rw [hx] at rg
    have big : 2*(sqrt x - sqrt (mu t 0))^2 ≤ runD (1/m) mu al := by
      refine le_trans ?_ (rg.trans mono')
      rw [le_div_iff₀ mt0]
      exact mul_le_of_le_one_right (by positivity) mt1
    have more : (sqrt x - sqrt w)^2 < (sqrt x - sqrt (mu t 0))^2 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
    have e : fr G0 x (sqrt w) = G0 w + 2*(sqrt x - sqrt w)^2 := by unfold fr; rw [sq_sqrt w0]
    have := min (sqrt w) ⟨sqrt_nonneg _, wle⟩
    rw [e] at this
    linarith

lemma uG_eq {G0 : ℝ → ℝ} {x r0 : ℝ} (inI : r0 ∈ Icc 0 (sqrt x))
    (min : ∀ r ∈ Icc 0 (sqrt x), fr G0 x r0 ≤ fr G0 x r) : uG G0 x = fr G0 x r0 := by
  refine IsLeast.csInf_eq ⟨⟨r0, inI, rfl⟩, ?_⟩
  rintro c ⟨r, hr, rfl⟩
  exact min r hr

/-! ## The step cost -/

/-- the integral of the step cost -/
noncomputable def Gstep (A y : ℝ) : ℝ := A * min y (1/(2*A)) + max (y - 1/(2*A)) 0

lemma Gstep_mono {A : ℝ} (A0 : 0 ≤ A) : Monotone (Gstep A) := fun a b h => by
  unfold Gstep
  exact add_le_add (mul_le_mul_of_nonneg_left (min_le_min h le_rfl) A0) (max_le_max (by linarith) le_rfl)

lemma Gstep_integral {A y : ℝ} (A0 : 0 < A) (y0 : 0 ≤ y) : Gstep A y = ∫ z in (0:ℝ)..y, MZ.gstep A z := by
  set c := 1/(2*A) with hc
  have c0 : 0 < c := by positivity
  have low : ∀ b, 0 ≤ b → b ≤ c → (∫ z in (0:ℝ)..b, MZ.gstep A z) = A*b := fun b b0 bc => by
    rw [intervalIntegral.integral_congr (g := fun _ => A) (fun z hz => ?_)]
    · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    · rw [uIcc_of_le b0] at hz
      unfold MZ.gstep; exact if_pos (hz.2.trans bc)
  unfold Gstep
  rcases le_total y c with h | h
  · rw [← hc, min_eq_left h, max_eq_right (by linarith), add_zero, low y y0 h]
  · have ae : ∀ᵐ z ∂volume, z ∈ uIoc c y → MZ.gstep A z = 1 := Eventually.of_forall fun z hz => by
      rw [uIoc_of_le h] at hz
      unfold MZ.gstep; exact if_neg (not_le.2 hz.1)
    have i1 : IntervalIntegrable (MZ.gstep A) volume 0 c := by
      refine (intervalIntegrable_const (c := A)).congr fun z hz => ?_
      rw [uIoc_of_le c0.le] at hz
      unfold MZ.gstep; exact (if_pos hz.2).symm
    have i2 : IntervalIntegrable (MZ.gstep A) volume c y := by
      refine (intervalIntegrable_const (c := (1:ℝ))).congr fun z hz => ?_
      rw [uIoc_of_le h] at hz
      unfold MZ.gstep; exact (if_neg (not_le.2 hz.1)).symm
    rw [← hc, min_eq_right h, max_eq_left (by linarith), ← intervalIntegral.integral_add_adjacent_intervals i1 i2,
      low c c0.le le_rfl, intervalIntegral.integral_congr_ae ae, intervalIntegral.integral_const, smul_eq_mul, mul_one]

lemma step_min {A x : ℝ} (A4 : 4000 ≤ A) (x4 : 2/5 ≤ x) (x1 : x ≤ 1) :
    0 < 2*sqrt x/3 ∧ 2*sqrt x/3 < sqrt x ∧ (2*sqrt x/3)^2 = 4*x/9 ∧
    fr (Gstep A) x (2*sqrt x/3) = 2*x/3 + (A-1)/(2*A) ∧
    ∀ r, r ≠ 2*sqrt x/3 → fr (Gstep A) x (2*sqrt x/3) < fr (Gstep A) x r := by
  have A0 : 0 < A := by linarith
  have x0 : 0 < x := by linarith
  have s0 : 0 < sqrt x := sqrt_pos.2 x0
  have s2 : sqrt x^2 = x := sq_sqrt x0.le
  set c := 1/(2*A) with hc
  have c0 : 0 < c := by positivity
  have cle : c ≤ 1/8000 := by rw [hc, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have Ac : A * c = 1/2 := by rw [hc]; field_simp
  have r2 : (2*sqrt x/3)^2 = 4*x/9 := by rw [div_pow, mul_pow, s2]; ring
  have G : ∀ y, c ≤ y → Gstep A y = 1/2 + y - c := fun y h => by
    unfold Gstep; rw [← hc, min_eq_right h, max_eq_left (by linarith), Ac]; ring
  have val : fr (Gstep A) x (2*sqrt x/3) = 2*x/3 + (1/2 - c) := by
    unfold fr; rw [r2, G _ (by linarith)]
    have : (sqrt x - 2*sqrt x/3)^2 = x/9 := by
      rw [show sqrt x - 2*sqrt x/3 = sqrt x/3 by ring, div_pow, s2]; ring
    rw [this]; ring
  have e : (A-1)/(2*A) = 1/2 - c := by rw [hc]; field_simp
  refine ⟨by positivity, by linarith, r2, by rw [val, e], fun r rne => ?_⟩
  rw [val]
  unfold fr
  rcases le_total c (r^2) with h | h
  · rw [G _ h]
    have pos : 0 < (r - 2*sqrt x/3)^2 := by
      have : r - 2*sqrt x/3 ≠ 0 := sub_ne_zero.2 rne
      positivity
    nlinarith
  · have Gr : Gstep A (r^2) = A * r^2 := by
      unfold Gstep; rw [← hc, min_eq_left h, max_eq_right (by linarith), add_zero]
    rw [Gr]
    have quad : 2*A*x ≤ (A+2) * (A * r^2 + 2*(sqrt x - r)^2) := by
      have : (A+2) * (A * r^2 + 2*(sqrt x - r)^2) - 2*A*x = ((A+2)*r - 2*sqrt x)^2 := by
        linear_combination (2*A) * s2
      nlinarith [sq_nonneg ((A+2)*r - 2*sqrt x)]
    have big : (A+2) * (2*x/3 + (1/2 - c)) < 2*A*x := by
      nlinarith [mul_nonneg (sub_nonneg.2 A4) (sub_nonneg.2 x4), Ac, c0, cle]
    exact lt_of_mul_lt_mul_left (lt_of_lt_of_le big quad) (by linarith)

/-- **Step cost.** -/
theorem plan_step (m0 : 0 < m) {x : ℝ} (x4 : 2/5 ≤ x) (x1 : x ≤ 1) {mu0 : Fin (m+1) → ℝ} (p0 : ∀ i, 0 ≤ mu0 i)
    (s0 : ∑ i, mu0 i = 1) (hx : mu0 0 = x) :
    IsLeast (costsG (Gstep (MZ.Astep (m+1))) (1/m) mu0) (uG (Gstep (MZ.Astep (m+1))) x) ∧
    (∀ mu al, AdmD (1/m) mu0 mu al →
      runD (1/m) mu al + Gstep (MZ.Astep (m+1)) (mu (1/m) 0) ≤ uG (Gstep (MZ.Astep (m+1))) x →
        mu (1/m) 0 = 4*x/9 ∧ ∀ t ∈ Icc (0:ℝ) (1/m), 4*x/9 ≤ mu t 0) ∧
    HasDerivAt (uG (Gstep (MZ.Astep (m+1)))) (2/3) x := by
  set A := MZ.Astep (m+1) with hA
  have A4 : 4000 ≤ A := MZ.Astep_ge (by omega)
  obtain ⟨r00, r0x, r2, val, strict⟩ := step_min A4 x4 x1
  have inI : 2*sqrt x/3 ∈ Icc 0 (sqrt x) := ⟨r00.le, r0x.le⟩
  have mn : ∀ r ∈ Icc 0 (sqrt x), fr (Gstep A) x (2*sqrt x/3) ≤ fr (Gstep A) x r := fun r _ => by
    rcases eq_or_ne r (2*sqrt x/3) with h | h
    · rw [h]
    · exact (strict r h).le
  have ue : uG (Gstep A) x = fr (Gstep A) x (2*sqrt x/3) := uG_eq inI mn
  have P := plan m0 ((Gstep_mono (by linarith : (0:ℝ) ≤ A)).monotoneOn _) (by linarith) r00 r0x
    (fun r _ le => by
      by_contra c
      exact absurd le (not_le.2 (strict r c))) mn p0 s0 hx
  rw [ue]
  refine ⟨P.1, fun mu al h le => ?_, ?_⟩
  · have := P.2 mu al h le
    rwa [r2] at this
  · -- near x the value is the same affine function
    have near : ∀ y ∈ Ioo (39/100 : ℝ) 2, uG (Gstep A) y = 2*y/3 + (A-1)/(2*A) := by
      intro y hy
      have y0 : 0 < y := by have := hy.1; linarith
      have s0' : 0 < sqrt y := sqrt_pos.2 y0
      have s2 : sqrt y^2 = y := sq_sqrt y0.le
      have A0 : 0 < A := by linarith
      set c := 1/(2*A) with hc
      have c0 : 0 < c := by positivity
      have cle : c ≤ 1/8000 := by rw [hc, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have Ac : A * c = 1/2 := by rw [hc]; field_simp
      have r2 : (2*sqrt y/3)^2 = 4*y/9 := by rw [div_pow, mul_pow, s2]; ring
      have G : ∀ z, c ≤ z → Gstep A z = 1/2 + z - c := fun z h => by
        unfold Gstep; rw [← hc, min_eq_right h, max_eq_left (by linarith), Ac]; ring
      have e : (A-1)/(2*A) = 1/2 - c := by rw [hc]; field_simp
      have val : fr (Gstep A) y (2*sqrt y/3) = 2*y/3 + (1/2 - c) := by
        unfold fr; rw [r2, G _ (by linarith [hy.1])]
        have : (sqrt y - 2*sqrt y/3)^2 = y/9 := by
          rw [show sqrt y - 2*sqrt y/3 = sqrt y/3 by ring, div_pow, s2]; ring
        rw [this]; ring
      have mn : ∀ r ∈ Icc 0 (sqrt y), fr (Gstep A) y (2*sqrt y/3) ≤ fr (Gstep A) y r := by
        intro r _
        rw [val]
        unfold fr
        rcases le_total c (r^2) with h | h
        · rw [G _ h]; nlinarith [sq_nonneg (r - 2*sqrt y/3)]
        · have Gr : Gstep A (r^2) = A * r^2 := by
            unfold Gstep; rw [← hc, min_eq_left h, max_eq_right (by linarith), add_zero]
          rw [Gr]
          have quad : 2*A*y ≤ (A+2) * (A * r^2 + 2*(sqrt y - r)^2) := by
            have : (A+2) * (A * r^2 + 2*(sqrt y - r)^2) - 2*A*y = ((A+2)*r - 2*sqrt y)^2 := by
              linear_combination (2*A) * s2
            nlinarith [sq_nonneg ((A+2)*r - 2*sqrt y)]
          have big : (A+2) * (2*y/3 + (1/2 - c)) ≤ 2*A*y := by
            have e : (A+2) * (2*y/3 + (1/2 - c)) = 2*A*y/3 + 4*y/3 + A/2 + 1/2 - 2*c := by
              linear_combination (-1:ℝ) * Ac
            have p : 0 ≤ (A - 4000) * (y - 39/100) := mul_nonneg (by linarith) (by linarith [hy.1])
            have q : (39:ℝ)/100 < y := hy.1
            rw [e]; linarith
          exact le_of_mul_le_mul_left (le_trans big quad) (by linarith)
      rw [uG_eq ⟨by positivity, by linarith⟩ mn, val, e]
    have d : HasDerivAt (fun y : ℝ => 2*y/3 + (A-1)/(2*A)) (2/3) x := by
      simpa using (((hasDerivAt_id x).const_mul 2).div_const 3).add_const ((A-1)/(2*A))
    refine d.congr_of_eventuallyEq ?_
    exact Filter.eventuallyEq_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) near

/-! ## The smooth cost -/

/-- the integral of the smooth cost -/
noncomputable def Gsm (A y : ℝ) : ℝ := y + (A-1)/(2*A) * (1 - exp (-(2*A*y)))

lemma Gsm_integral {A y : ℝ} (A0 : 0 < A) : Gsm A y = ∫ z in (0:ℝ)..y, MZ.gsm A z := by
  have d : ∀ z, HasDerivAt (Gsm A) (MZ.gsm A z) z := fun z => by
    have e : HasDerivAt (fun z : ℝ => exp (-(2*A*z))) (exp (-(2*A*z)) * -(2*A*1)) z :=
      ((hasDerivAt_id z).const_mul (2*A)).neg.exp
    refine ((hasDerivAt_id z).add ((e.const_sub 1).const_mul ((A-1)/(2*A)))).congr_deriv ?_
    unfold MZ.gsm; field_simp
  have c : Continuous (MZ.gsm A) := by unfold MZ.gsm; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => d z) (c.intervalIntegrable _ _)]
  simp [Gsm]

lemma Gsm_mono {A : ℝ} (A1 : 1 ≤ A) : Monotone (Gsm A) := fun a b h => by
  unfold Gsm
  have k : 0 ≤ (A-1)/(2*A) := div_nonneg (by linarith) (by linarith)
  have : exp (-(2*A*b)) ≤ exp (-(2*A*a)) := exp_le_exp.2 (by nlinarith)
  exact add_le_add h (mul_le_mul_of_nonneg_left (by linarith) k)

/-- half the derivative data of fr: h r = 4 sqrt x at a critical point -/
noncomputable def hs (A r : ℝ) : ℝ := 6*r + 4*A*((A-1)/(2*A)) * r * exp (-(2*A*r^2))

lemma exp_small {A : ℝ} (A2 : 24000 ≤ A) : 8 * A^2 * exp (-(0.32*A)) ≤ 1 := by
  have y0 : (0:ℝ) ≤ 0.32*A := by linarith
  have e := Real.pow_div_factorial_le_exp (0.32*A) y0 3
  have f : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [f] at e
  have big : 8 * A^2 ≤ exp (0.32*A) := by
    refine le_trans ?_ e
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left A2 (sq_nonneg A)]
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  linarith

lemma hs_mono {A a b : ℝ} (A2 : 24000 ≤ A) (ha : 2/5 ≤ a) (ab : a ≤ b) (hb : b ≤ 11/10) :
    2*(b - a) ≤ hs A b - hs A a := by
  have A0 : 0 < A := by linarith
  set K := 4*A*((A-1)/(2*A)) with hK
  have Ke : K = 2*(A-1) := by rw [hK]; field_simp; ring
  have d : ∀ r, HasDerivAt (hs A) (6 + (K * exp (-(2*A*r^2)) + K * r * (exp (-(2*A*r^2)) * -(2*A*(2*r))))) r := by
    intro r
    have e : HasDerivAt (fun r : ℝ => exp (-(2*A*r^2))) (exp (-(2*A*r^2)) * -(2*A*(2*r))) r := by
      have := ((hasDerivAt_pow 2 r).const_mul (2*A)).neg.exp
      simpa using this
    have := ((hasDerivAt_id r).const_mul (6:ℝ)).add (((hasDerivAt_id r).const_mul K).mul e)
    refine this.congr_deriv ?_
    simp only [id]; ring
  have mono : MonotoneOn (fun r => hs A r - 2*r) (Icc (2/5) (11/10)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun r _ => ((d r).sub ((hasDerivAt_id r).const_mul 2)).continuousAt.continuousWithinAt)
      (f' := fun r => 6 + (K * exp (-(2*A*r^2)) + K * r * (exp (-(2*A*r^2)) * -(2*A*(2*r)))) - 2*1)
      (fun r _ => ((d r).sub ((hasDerivAt_id r).const_mul 2)).hasDerivWithinAt) (fun r hr => ?_)
    rw [interior_Icc] at hr
    set E := exp (-(2*A*r^2)) with hE
    have E0 : 0 < E := exp_pos _
    have Es : E ≤ exp (-(0.32*A)) := by
      have r2 : (4/25:ℝ) ≤ r^2 := by nlinarith [hr.1]
      have := mul_le_mul_of_nonneg_left r2 (show (0:ℝ) ≤ 2*A by linarith)
      exact exp_le_exp.2 (by linarith)
    have small := exp_small A2
    have r2 : r^2 ≤ 121/100 := by nlinarith [hr.1, hr.2]
    have h1 : K * r * (E * -(2*A*(2*r))) = -(4*A*K*r^2*E) := by ring
    have h2 : 4*A*K*r^2*E ≤ 4 := by
      have K0 : 0 ≤ K := by rw [Ke]; linarith
      have s1 : K*r^2 ≤ 2*A*(121/100) := by
        refine mul_le_mul ?_ r2 (sq_nonneg _) (by linarith)
        rw [Ke]; linarith
      have s2 : 4*A*K*r^2 ≤ 8*A^2*(121/100) := by
        have := mul_le_mul_of_nonneg_left s1 (show (0:ℝ) ≤ 4*A by linarith)
        nlinarith
      have s3 := mul_le_mul s2 Es E0.le (by positivity)
      nlinarith [exp_pos (-(0.32*A))]
    have h3 : 0 ≤ K * E := mul_nonneg (by rw [Ke]; linarith) E0.le
    rw [h1]; linarith
  have := mono ⟨ha, ab.trans hb⟩ ⟨ha.trans ab, hb⟩ ab
  simp only at this; linarith

lemma fr_deriv {A x r : ℝ} (A0 : 0 < A) : HasDerivAt (fr (Gsm A) x) (hs A r - 4*sqrt x) r := by
  have e : HasDerivAt (fun r : ℝ => exp (-(2*A*r^2))) (exp (-(2*A*r^2)) * -(2*A*(2*r))) r := by
    have := ((hasDerivAt_pow 2 r).const_mul (2*A)).neg.exp
    simpa using this
  have d1 := (hasDerivAt_pow 2 r).add ((e.const_sub 1).const_mul ((A-1)/(2*A)))
  have d2 := (((hasDerivAt_id r).const_sub (sqrt x)).pow 2).const_mul (2:ℝ)
  refine (d1.add d2).congr_deriv ?_
  unfold hs; simp only [id]; push_cast; ring

/-- the minimiser for the smooth cost, x in [0.49, 1.01] -/
lemma smooth_min {A x : ℝ} (A2 : 24000 ≤ A) (x4 : 49/100 ≤ x) (x1 : x ≤ 101/100) :
    ∃ r0, 46/100 < r0 ∧ r0 < sqrt x ∧ r0 ≤ 1 ∧ hs A r0 = 4*sqrt x ∧ |r0 - 2*sqrt x/3| ≤ exp (-48) ∧
      (∀ r ∈ Icc 0 (sqrt x), fr (Gsm A) x r0 ≤ fr (Gsm A) x r) ∧
      (∀ r ∈ Icc 0 (sqrt x), fr (Gsm A) x r ≤ fr (Gsm A) x r0 → r = r0) := by
  have A0 : 0 < A := by linarith
  have x0 : 0 < x := by linarith
  have s0 : 0 < sqrt x := sqrt_pos.2 x0
  have s2 : sqrt x^2 = x := sq_sqrt x0.le
  have slo : 7/10 ≤ sqrt x := by
    rw [show (7/10:ℝ) = sqrt (49/100) by rw [show (49/100:ℝ) = (7/10)^2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt x4
  have shi : sqrt x ≤ 101/100 := by
    refine le_trans (sqrt_le_sqrt (show x ≤ (101/100)^2 by nlinarith)) ?_
    rw [sqrt_sq (by norm_num)]
  set k := (A-1)/(2*A) with hk
  have k0 : 0 ≤ k := div_nonneg (by linarith) (by linarith)
  have k1 : k ≤ 1/2 := by rw [hk, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set rs := 2*sqrt x/3 with hrs
  have rsI : rs ∈ Icc 0 (sqrt x) := ⟨by positivity, by rw [hrs]; linarith⟩
  have form : ∀ r, fr (Gsm A) x r = 2*x/3 + 3*(r - rs)^2 + k*(1 - exp (-(2*A*r^2))) := fun r => by
    unfold fr Gsm; rw [← hk, hrs]; linear_combination (2/3 : ℝ) * s2
  have e48 : exp (-48) ≤ 1/1000 := by
    have e := Real.pow_div_factorial_le_exp (48:ℝ) (by norm_num) 2
    have : (1000:ℝ) ≤ exp 48 := le_trans (by norm_num [Nat.factorial]) e
    rw [exp_neg, one_div]; exact inv_anti₀ (by norm_num) this
  -- every point which is no worse than rs
  have loc : ∀ r ∈ Icc 0 (sqrt x), fr (Gsm A) x r ≤ fr (Gsm A) x rs →
      |r - rs| ≤ exp (-48) ∧ 46/100 < r := by
    intro r hr le
    rw [form, form, sub_self] at le
    set E := exp (-(2*A*r^2)) with hE
    have E1 : E ≤ 1 := by
      rw [hE]; exact exp_le_one_iff.2 (by have := mul_nonneg A0.le (sq_nonneg r); linarith)
    have E0 : 0 < E := exp_pos _
    have main : 3*(r - rs)^2 ≤ E/2 := by
      have h1 : 0 ≤ k * exp (-(2*A*rs^2)) := mul_nonneg k0 (exp_pos _).le
      have h2 : k * E ≤ E/2 := by
        have := mul_le_mul_of_nonneg_right k1 E0.le; linarith
      have z : (3:ℝ)*0^2 = 0 := by norm_num
      nlinarith
    have rbig : 45/1000 < r := by
      by_contra c
      push Not at c
      have : 42/100 ≤ rs - r := by rw [hrs]; linarith
      have := pow_le_pow_left₀ (by norm_num) this 2
      nlinarith
    have E97 : E ≤ exp (-97) := by
      have r2 : (2025/1000000:ℝ) ≤ r^2 := by nlinarith
      have := mul_le_mul_of_nonneg_left r2 (show (0:ℝ) ≤ 2*A by linarith)
      exact exp_le_exp.2 (by linarith)
    have close : |r - rs| ≤ exp (-48) := by
      have h1 : (r - rs)^2 ≤ (exp (-48))^2 := by
        have e : (exp (-48))^2 = exp (-96) := by rw [pow_two, ← exp_add]; norm_num
        have : exp (-97) ≤ exp (-96) := exp_le_exp.2 (by norm_num)
        rw [e]; nlinarith [exp_pos (-96)]
      have := sq_le_sq.1 h1
      rwa [abs_of_pos (exp_pos _)] at this
    refine ⟨close, ?_⟩
    have := (abs_le.1 (close.trans e48)).1
    rw [hrs] at this; linarith
  have cont : ContinuousOn (fr (Gsm A) x) (Icc 0 (sqrt x)) := fun r _ => (fr_deriv A0).continuousAt.continuousWithinAt
  obtain ⟨r0, r0I, r0min⟩ := isCompact_Icc.exists_isMinOn ⟨rs, rsI⟩ cont
  have mn : ∀ r ∈ Icc 0 (sqrt x), fr (Gsm A) x r0 ≤ fr (Gsm A) x r := fun r hr => r0min hr
  -- every minimiser is a critical point inside (0.47, min(1, sqrt x))
  have crit : ∀ r ∈ Icc 0 (sqrt x), (∀ y ∈ Icc 0 (sqrt x), fr (Gsm A) x r ≤ fr (Gsm A) x y) →
      46/100 < r ∧ r < sqrt x ∧ r ≤ 1 ∧ hs A r = 4*sqrt x ∧ |r - rs| ≤ exp (-48) := by
    intro r hr hm
    obtain ⟨close, big⟩ := loc r hr (hm rs rsI)
    have c2 := (abs_le.1 (close.trans e48)).2
    have rlt : r < sqrt x := by rw [hrs] at c2; linarith
    have r1 : r ≤ 1 := by rw [hrs] at c2; linarith
    have lm : IsLocalMin (fr (Gsm A) x) r := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds (show 0 < r by linarith) rlt) fun y hy => ?_
      exact hm y ⟨hy.1.le, hy.2.le⟩
    have := lm.hasDerivAt_eq_zero (fr_deriv A0)
    exact ⟨big, rlt, r1, by linarith, close⟩
  obtain ⟨a, b, c, d, e⟩ := crit r0 r0I mn
  refine ⟨r0, a, b, c, d, e, mn, fun r hr le => ?_⟩
  obtain ⟨a', b', c', d', _⟩ := crit r hr (fun y hy => le.trans (mn y hy))
  rcases le_total r r0 with h | h
  · have := hs_mono A2 (a := r) (b := r0) (by linarith) h (by linarith)
    linarith
  · have := hs_mono A2 (a := r0) (b := r) (by linarith) h (by linarith)
    linarith

/-- the derivative of the value for the smooth cost (envelope) -/
lemma smooth_deriv {A x r0 : ℝ} (A2 : 24000 ≤ A) (x4 : 1/2 ≤ x) (x1 : x ≤ 1)
    (r0I : r0 ∈ Icc 0 (sqrt x)) (r0l : 46/100 < r0) (r01 : r0 ≤ 1) (h0 : hs A r0 = 4*sqrt x)
    (mn : ∀ r ∈ Icc 0 (sqrt x), fr (Gsm A) x r0 ≤ fr (Gsm A) x r) :
    HasDerivAt (uG (Gsm A)) (2*(1 - r0/sqrt x)) x := by
  have A0 : 0 < A := by linarith
  have x0 : 0 < x := by linarith
  have s0 : 0 < sqrt x := sqrt_pos.2 x0
  set φ : ℝ → ℝ := fun y => uG (Gsm A) x + 2*(y - x) - 4*r0*(sqrt y - sqrt x) with hφ
  have dφ : HasDerivAt φ (2*(1 - r0/sqrt x)) x := by
    have d := ((((hasDerivAt_id x).sub_const x).const_mul 2).const_add (uG (Gsm A) x)).sub
      (((hasDerivAt_sqrt x0.ne').sub_const (sqrt x)).const_mul (4*r0))
    refine d.congr_deriv ?_
    have := s0.ne'
    field_simp
    ring
  have err : ∀ y ∈ Ioo (49/100 : ℝ) (101/100), ‖uG (Gsm A) y - φ y‖ ≤ 8*(sqrt y - sqrt x)^2 := by
    intro y hy
    have y0 : 0 < y := by have := hy.1; linarith
    obtain ⟨r1, a1, b1, c1, d1, _, mn1, _⟩ := smooth_min A2 hy.1.le hy.2.le
    have r1I : r1 ∈ Icc 0 (sqrt y) := ⟨by linarith, b1.le⟩
    have ux := uG_eq r0I mn
    have uy := uG_eq r1I mn1
    have sq : ∀ z, 0 ≤ z → ∀ r, fr (Gsm A) z r = Gsm A (r^2) + 2*r^2 + 2*z - 4*r*sqrt z := fun z z0 r => by
      unfold fr; linear_combination (2:ℝ) * sq_sqrt z0
    -- r0 is a competitor at y
    have r0y : r0 ≤ sqrt y := by
      have : (7/10:ℝ) ≤ sqrt y := by
        rw [show (7/10:ℝ) = sqrt (49/100) by rw [show (49/100:ℝ) = (7/10)^2 by norm_num, sqrt_sq (by norm_num)]]
        exact sqrt_le_sqrt hy.1.le
      have h2 : r0 ≤ 68/100 := by
        have q := hs_mono A2 (a := 2/5) (b := r0) le_rfl (by linarith) (by linarith)
        have e1 : 6*r0 ≤ hs A r0 := by
          unfold hs
          have : 0 ≤ 4*A*((A-1)/(2*A)) * r0 * exp (-(2*A*r0^2)) := by
            have : 0 ≤ (A-1)/(2*A) := div_nonneg (by linarith) (by linarith)
            have : 0 ≤ r0 := by linarith
            positivity
          linarith
        have : sqrt x ≤ 1 := by rw [← sqrt_one]; exact sqrt_le_sqrt x1
        linarith
      linarith
    have up : uG (Gsm A) y ≤ φ y := by
      have h := mn1 r0 ⟨by linarith, r0y⟩
      rw [← uy] at h
      have e : fr (Gsm A) y r0 = φ y := by
        simp only [hφ]; rw [ux, sq y y0.le, sq x x0.le]; ring
      linarith
    have low : φ y - 8*(sqrt y - sqrt x)^2 ≤ uG (Gsm A) y := by
      have r1x : r1 ≤ sqrt x := by
        have h2 : r1 ≤ 68/100 := by
          have e1 : 6*r1 ≤ hs A r1 := by
            unfold hs
            have : 0 ≤ 4*A*((A-1)/(2*A)) * r1 * exp (-(2*A*r1^2)) := by
              have : 0 ≤ (A-1)/(2*A) := div_nonneg (by linarith) (by linarith)
              have : 0 ≤ r1 := by linarith
              positivity
            linarith
          have : sqrt y ≤ 101/100 := by
            refine le_trans (sqrt_le_sqrt (show y ≤ (101/100)^2 by nlinarith [hy.2])) ?_
            rw [sqrt_sq (by norm_num)]
          linarith
        have : (7/10:ℝ) ≤ sqrt x := by
          rw [show (7/10:ℝ) = sqrt (49/100) by rw [show (49/100:ℝ) = (7/10)^2 by norm_num, sqrt_sq (by norm_num)]]
          exact sqrt_le_sqrt (by linarith)
        linarith
      have h := mn r1 ⟨by linarith, r1x⟩
      have lip : |r1 - r0| ≤ 2*|sqrt y - sqrt x| := by
        rcases le_total r0 r1 with o | o
        · have q := hs_mono A2 (a := r0) (b := r1) (by linarith) o (by linarith)
          rw [abs_of_nonneg (sub_nonneg.2 o)]
          have := le_abs_self (sqrt y - sqrt x)
          linarith
        · have q := hs_mono A2 (a := r1) (b := r0) (by linarith) o (by linarith)
          rw [abs_of_nonpos (sub_nonpos.2 o)]
          have := neg_le_abs (sqrt y - sqrt x)
          linarith
      have prod : (r1 - r0) * (sqrt y - sqrt x) ≤ 2*(sqrt y - sqrt x)^2 := by
        refine le_trans (le_abs_self _) ?_
        rw [abs_mul]
        have := mul_le_mul_of_nonneg_right lip (abs_nonneg (sqrt y - sqrt x))
        nlinarith [sq_abs (sqrt y - sqrt x)]
      rw [uy]
      simp only [hφ]; rw [ux]
      rw [sq x x0.le, sq x x0.le] at h
      rw [sq x x0.le, sq y y0.le]
      nlinarith
    rw [Real.norm_eq_abs, abs_le]
    have := sq_nonneg (sqrt y - sqrt x)
    exact ⟨by linarith, by linarith⟩
  -- the error is o(y - x)
  have small : HasDerivAt (fun y => uG (Gsm A) y - φ y) 0 x := by
    have zero : uG (Gsm A) x - φ x = 0 := by simp [hφ]
    rw [hasDerivAt_iff_isLittleO]
    have bnd : (fun y => uG (Gsm A) y - φ y) =O[𝓝 x] (fun y => (y - x)^2) := by
      refine Asymptotics.IsBigO.of_bound 32 ?_
      refine Filter.eventually_of_mem (Ioo_mem_nhds (show (49/100:ℝ) < x by linarith)
        (show x < 101/100 by linarith)) fun y hy => ?_
      have y0 : 0 ≤ y := by have := hy.1; linarith
      refine (err y hy).trans ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have d : (sqrt y - sqrt x) * (sqrt y + sqrt x) = y - x := by
        linear_combination sq_sqrt y0 - sq_sqrt x0.le
      have big : 1/2 ≤ sqrt y + sqrt x := by
        have : (7/10:ℝ) ≤ sqrt x := by
          rw [show (7/10:ℝ) = sqrt (49/100) by rw [show (49/100:ℝ) = (7/10)^2 by norm_num, sqrt_sq (by norm_num)]]
          exact sqrt_le_sqrt (by linarith)
        have := sqrt_nonneg y
        linarith
      rw [← d, mul_pow]
      have := pow_le_pow_left₀ (by norm_num) big 2
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg (sqrt y - sqrt x))]
    have o : (fun y : ℝ => (y - x)^2) =o[𝓝 x] (fun y => y - x) :=
      (Asymptotics.isLittleO_pow_sub_sub x one_lt_two).congr_left fun y => by rw [Real.norm_eq_abs, sq_abs]
    simpa [zero] using bnd.trans_isLittleO o
  have := small.add dφ
  rw [zero_add] at this
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp

/-- **Smooth cost.** -/
theorem plan_smooth (m0 : 0 < m) {x : ℝ} (x4 : 1/2 ≤ x) (x1 : x ≤ 1) {mu0 : Fin (m+1) → ℝ} (p0 : ∀ i, 0 ≤ mu0 i)
    (s0 : ∑ i, mu0 i = 1) (hx : mu0 0 = x) :
    IsLeast (costsG (Gsm (MZ.Asm (m+1))) (1/m) mu0) (uG (Gsm (MZ.Asm (m+1))) x) ∧
    (∃ w, 44/100 * x ≤ w ∧ ∀ mu al, AdmD (1/m) mu0 mu al →
      runD (1/m) mu al + Gsm (MZ.Asm (m+1)) (mu (1/m) 0) ≤ uG (Gsm (MZ.Asm (m+1))) x →
        mu (1/m) 0 = w ∧ ∀ t ∈ Icc (0:ℝ) (1/m), w ≤ mu t 0) ∧
    ∃ u', HasDerivAt (uG (Gsm (MZ.Asm (m+1)))) u' x ∧ |u' - 2/3| < exp (-97) := by
  set A := MZ.Asm (m+1) with hA
  have A2 : 24000 ≤ A := MZ.Asm_ge (by omega)
  have A0 : 0 < A := by linarith
  have x0 : 0 < x := by linarith
  have s0' : 0 < sqrt x := sqrt_pos.2 x0
  obtain ⟨r0, a, b, c, d, e, mn, strict⟩ := smooth_min A2 (show 49/100 ≤ x by linarith) (show x ≤ 101/100 by linarith)
  have r00 : 0 < r0 := by linarith
  have inI : r0 ∈ Icc 0 (sqrt x) := ⟨r00.le, b.le⟩
  have ue : uG (Gsm A) x = fr (Gsm A) x r0 := uG_eq inI mn
  have P := plan m0 ((Gsm_mono (by linarith : (1:ℝ) ≤ A)).monotoneOn _) x0.le r00 b strict mn p0 s0 hx
  have e48 : exp (-48) ≤ 1/1000 := by
    have e := Real.pow_div_factorial_le_exp (48:ℝ) (by norm_num) 2
    have : (1000:ℝ) ≤ exp 48 := le_trans (by norm_num [Nat.factorial]) e
    rw [exp_neg, one_div]; exact inv_anti₀ (by norm_num) this
  have share : 44/100 * x ≤ r0^2 := by
    have s2 : sqrt x^2 = x := sq_sqrt x0.le
    have h1 := (abs_le.1 (e.trans e48)).1
    have slo : 7/10 ≤ sqrt x := by
      rw [show (7/10:ℝ) = sqrt (49/100) by rw [show (49/100:ℝ) = (7/10)^2 by norm_num, sqrt_sq (by norm_num)]]
      exact sqrt_le_sqrt (by linarith)
    have h2 : 664/1000 * sqrt x ≤ r0 := by linarith
    have := pow_le_pow_left₀ (by positivity) h2 2
    rw [mul_pow, s2] at this
    nlinarith
  rw [ue]
  refine ⟨P.1, ⟨r0^2, share, fun mu al h le => P.2 mu al h le⟩,
    _, smooth_deriv A2 x4 x1 inI a c d mn, ?_⟩
  have s2 : sqrt x ≠ 0 := s0'.ne'
  set E := exp (-(2*A*r0^2)) with hE
  set q := r0/sqrt x with hq
  have crit : 2*(1 - q) - 2/3 = 2/3 * ((A-1) * E * q) := by
    have h := d
    unfold hs at h
    have e1 : 4*A*((A-1)/(2*A)) = 2*(A-1) := by field_simp; ring
    rw [e1, ← hE] at h
    have h2 : r0 = q * sqrt x := by rw [hq]; field_simp
    have h3 : (6*q + 2*(A-1)*q*E - 4) * sqrt x = 0 := by
      rw [h2] at h; linear_combination h
    have h4 := (mul_eq_zero.1 h3).resolve_right s2
    linear_combination (-(1/3:ℝ)) * h4
  have q0 : 0 < q := div_pos r00 s0'
  have q1 : q ≤ 1 := by rw [hq, div_le_one s0']; exact b.le
  have E0 : 0 < E := exp_pos _
  rw [crit, abs_of_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by linarith) E0.le) q0.le))]
  have Es : E ≤ exp (-(0.42*A)) := by
    have r2 : (2116/10000:ℝ) ≤ r0^2 := by nlinarith
    have := mul_le_mul_of_nonneg_left r2 (show (0:ℝ) ≤ 2*A by linarith)
    exact exp_le_exp.2 (by linarith)
  have Ab : A ≤ exp (0.1*A) := by
    have e := Real.pow_div_factorial_le_exp (0.1*A) (by linarith) 2
    refine le_trans ?_ e
    norm_num [Nat.factorial]
    nlinarith
  have h1 : 2/3 * ((A-1) * E * q) ≤ (2/3) * (A * E) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have := mul_le_mul (mul_le_mul_of_nonneg_right (by linarith : A - 1 ≤ A) E0.le) q1 q0.le
      (mul_nonneg A0.le E0.le)
    linarith
  have h2 : A * E ≤ exp (-97) := by
    refine le_trans (mul_le_mul Ab Es E0.le (exp_pos _).le) ?_
    rw [← exp_add]; exact exp_le_exp.2 (by linarith)
  have := exp_pos (-97:ℝ)
  linarith

end Exit

#print axioms Exit.plan_step
#print axioms Exit.plan_smooth
#print axioms Exit.Gstep_integral
#print axioms Exit.Gsm_integral
