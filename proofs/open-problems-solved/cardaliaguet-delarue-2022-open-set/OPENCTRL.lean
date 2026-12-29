/- OPENCTRL.lean: Section O2 of the proof, the control side of Theorem O.
Potential Phi(mu) = G(mu_0) + psi(mu) with psi in the open set `OPEN.Pot`; d = m+1 states, horizon 1/m for
the bounds (existence holds for every horizon). Main statements: `exists_min`, `share_ge` (d),
`quotient_lt` (e), `deriv_lt` (e, derivative). -/
import OPENP
import MZPLAN

set_option linter.all false
set_option maxHeartbeats 1000000

namespace OPEN

open Set Real Finset Filter MeasureTheory Exit
open scoped Topology NNReal ENNReal InnerProductSpace

variable {m : ℕ}

/-- the base cost g of O1 (the same four fields as `OPEN.Base` of the game side) -/
structure GBase (A : ℝ) (g : ℝ → ℝ) : Prop where
  anti : AntitoneOn g (Icc 0 1)
  low : ∀ y ∈ Icc (0:ℝ) (1/(4*A)), g y = A
  high : ∀ y ∈ Icc (1/(2*A)) (1:ℝ), g y = 1
  lip : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |g x - g y| ≤ 8*A^2*|x - y|

noncomputable def Gpot (g : ℝ → ℝ) (y : ℝ) : ℝ := ∫ z in (0:ℝ)..y, g z

noncomputable def Phi (g : ℝ → ℝ) (ψ : (Fin (m+1) → ℝ) → ℝ) (nu : Fin (m+1) → ℝ) : ℝ := Gpot g (nu 0) + ψ nu

/-- the costs of the control problem -/
def costsO (g : ℝ → ℝ) (ψ : (Fin (m+1) → ℝ) → ℝ) (T : ℝ) (mu0 : Fin (m+1) → ℝ) : Set ℝ :=
  {c | ∃ mu al, AdmD T mu0 mu al ∧ c = runD T mu al + Phi g ψ (mu T)}

noncomputable def uO (g : ℝ → ℝ) (ψ : (Fin (m+1) → ℝ) → ℝ) (T : ℝ) (mu0 : Fin (m+1) → ℝ) : ℝ :=
  sInf (costsO g ψ T mu0)

/-! ## 1. The base cost -/

section base
variable {A : ℝ} {g : ℝ → ℝ} (B : GBase A g) (A1 : 10000 ≤ A)
include B A1

lemma cl : (1:ℝ)/(2*A) ≤ 1/20000 := by
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

lemma g_cont : ContinuousOn g (Icc 0 1) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := (8*A^2).toNNReal) fun x hx y hy => ?_).continuousOn
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
  exact B.lip x hx y hy

lemma g_one {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 1) : 1 ≤ g y := by
  have h := cl B A1
  have e : g 1 = 1 := B.high 1 ⟨by linarith, le_rfl⟩
  have := B.anti ⟨y0, y1⟩ ⟨zero_le_one, le_rfl⟩ y1
  linarith

lemma g_A {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 1) : g y ≤ A := by
  have h : (0:ℝ) ≤ 1/(4*A) := div_nonneg zero_le_one (by linarith)
  have e : g 0 = A := B.low 0 ⟨le_rfl, h⟩
  have := B.anti ⟨le_rfl, zero_le_one⟩ ⟨y0, y1⟩ y0
  linarith

lemma g_int {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) : IntervalIntegrable g volume a b :=
  ((g_cont B A1).mono (uIcc_subset_Icc ha hb)).intervalIntegrable

lemma Gpot_sub {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) : Gpot g b - Gpot g a = ∫ z in a..b, g z := by
  unfold Gpot
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals (g_int B A1 z ha) (g_int B A1 ha hb)]

/-- concavity of G -/
lemma Gpot_conc {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) : Gpot g b ≤ Gpot g a + g a * (b - a) := by
  have e := Gpot_sub B A1 ha hb
  rcases le_total a b with h | h
  · have : (∫ z in a..b, g z) ≤ ∫ _ in a..b, g a := by
      refine intervalIntegral.integral_mono_on h (g_int B A1 ha hb) intervalIntegrable_const fun z hz => ?_
      exact B.anti ha ⟨ha.1.trans hz.1, hz.2.trans hb.2⟩ hz.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  · have : (∫ _ in b..a, g a) ≤ ∫ z in b..a, g z := by
      refine intervalIntegral.integral_mono_on h intervalIntegrable_const (g_int B A1 hb ha) fun z hz => ?_
      exact B.anti ⟨hb.1.trans hz.1, hz.2.trans ha.2⟩ ha hz.2
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_symm] at this
    linarith

lemma Gpot_mono : MonotoneOn (Gpot g) (Icc 0 1) := fun a ha b hb h => by
  have e := Gpot_sub B A1 ha hb
  have : 0 ≤ ∫ z in a..b, g z := by
    refine intervalIntegral.integral_nonneg h fun z hz => ?_
    exact le_trans zero_le_one (g_one B A1 (ha.1.trans hz.1) (hz.2.trans hb.2))
  linarith

lemma Gpot_nonneg {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : 0 ≤ Gpot g y := by
  have := Gpot_mono B A1 ⟨le_rfl, zero_le_one⟩ hy hy.1
  simpa [Gpot] using this

/-- above 1/(2A) the function G is y + k, with 0 <= k <= 1/2 -/
lemma Gpot_high : ∃ k, 0 ≤ k ∧ k ≤ 1/2 ∧ ∀ y ∈ Icc (1/(2*A)) (1:ℝ), Gpot g y = y + k := by
  have h := cl B A1
  set c := 1/(2*A) with hc
  have c0 : 0 < c := by rw [hc]; exact div_pos one_pos (by linarith)
  have cI : c ∈ Icc (0:ℝ) 1 := ⟨c0.le, by linarith⟩
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have G0 : Gpot g 0 = 0 := by simp [Gpot]
  have lo : c ≤ Gpot g c := by
    have : (∫ _ in (0:ℝ)..c, (1:ℝ)) ≤ ∫ z in (0:ℝ)..c, g z := by
      refine intervalIntegral.integral_mono_on c0.le intervalIntegrable_const (g_int B A1 z cI) fun y hy => ?_
      exact g_one B A1 hy.1 (hy.2.trans cI.2)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at this
    exact this
  have hi : Gpot g c ≤ 1/2 := by
    have : (∫ z in (0:ℝ)..c, g z) ≤ ∫ _ in (0:ℝ)..c, A := by
      refine intervalIntegral.integral_mono_on c0.le (g_int B A1 z cI) intervalIntegrable_const fun y hy => ?_
      exact g_A B A1 hy.1 (hy.2.trans cI.2)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    have e : c * A = 1/2 := by
      have : A ≠ 0 := by intro q; linarith
      rw [hc]; field_simp
    unfold Gpot; linarith
  refine ⟨Gpot g c - c, by linarith, by linarith, fun y hy => ?_⟩
  have yI : y ∈ Icc (0:ℝ) 1 := ⟨c0.le.trans hy.1, hy.2⟩
  have e := Gpot_sub B A1 cI yI
  have one : (∫ z in c..y, g z) = y - c := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) (fun z hz => ?_)]
    · rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    · rw [Set.uIcc_of_le hy.1] at hz
      exact B.high z ⟨hz.1, hz.2.trans hy.2⟩
  linarith

end base

/-! ## 2. The perturbation -/

section pert
variable {ψ : (Fin (m+1) → ℝ) → ℝ} (P : Pot ψ)
include P

lemma pdiff : Differentiable ℝ ψ := P.smooth.differentiable (by norm_num)
lemma pcont : Continuous ψ := P.smooth.continuous

omit P in
lemma fd_sum (mu w : Fin (m+1) → ℝ) : fderiv ℝ ψ mu w = ∑ i, w i * fderiv ℝ ψ mu (Pi.single i 1) := by
  have e : w = ∑ i, w i • (Pi.single i (1:ℝ) : Fin (m+1) → ℝ) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ ij; simp [ij.symm]
    · simp
  conv_lhs => rw [e]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

/-- **Oscillation**: psi varies by at most 1/100 over the simplex -/
lemma osc {mu nu : Fin (m+1) → ℝ} (hm : mu ∈ stdSimplex ℝ (Fin (m+1))) (hn : nu ∈ stdSimplex ℝ (Fin (m+1))) :
    ψ nu - ψ mu ≤ 1/100 := by
  set w := nu - mu with hw
  have sw : ∑ i, w i = 0 := by
    simp only [hw, Pi.sub_apply, sum_sub_distrib, hn.2, hm.2, sub_self]
  have d : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ψ (mu + t • w)) (fderiv ℝ ψ (mu + t • w) w) t := by
    intro t
    have l : HasDerivAt (fun t : ℝ => mu + t • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add mu
    exact (pdiff P (mu + t • w)).hasFDerivAt.comp_hasDerivAt t l
  have seg : ∀ t ∈ Icc (0:ℝ) 1, mu + t • w ∈ stdSimplex ℝ (Fin (m+1)) := fun t ht => by
    have e : mu + t • w = (1-t) • mu + t • nu := by rw [hw]; module
    rw [e]
    exact convex_stdSimplex ℝ _ hm hn (by linarith [ht.2]) ht.1 (by ring)
  have bnd : ∀ t ∈ Icc (0:ℝ) 1, fderiv ℝ ψ (mu + t • w) w ≤ 1/100 := by
    intro t ht
    set z := mu + t • w with hz
    have e : fderiv ℝ ψ z w = ∑ i, w i * gmz ψ z i := by
      rw [fd_sum]
      unfold gmz
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, sw, zero_mul, sub_zero]
    rw [e]
    have s : ∑ i, |w i| ≤ 2 := by
      have : ∀ i, |w i| ≤ nu i + mu i := fun i => by
        rw [hw, Pi.sub_apply, abs_le]
        have := hm.1 i; have := hn.1 i
        constructor <;> linarith
      refine (sum_le_sum fun i _ => this i).trans ?_
      rw [sum_add_distrib, hn.2, hm.2]; norm_num
    have : ∀ i, w i * gmz ψ z i ≤ |w i| * (1/200) := fun i => by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (P.small z (seg t ht) i).le (abs_nonneg _)
    refine (sum_le_sum fun i _ => this i).trans ?_
    rw [← sum_mul]; linarith
  have mono : AntitoneOn (fun t : ℝ => ψ (mu + t • w) - t * (1/100)) (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t _ => ((d t).sub ((hasDerivAt_id t).mul_const (1/100))).continuousAt.continuousWithinAt)
      (f' := fun t => fderiv ℝ ψ (mu + t • w) w - 1 * (1/100))
      (fun t _ => ((d t).sub ((hasDerivAt_id t).mul_const (1/100))).hasDerivWithinAt) (fun t ht => ?_)
    rw [interior_Icc] at ht
    have := bnd t (Ioo_subset_Icc_self ht)
    linarith
  have := mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have e1 : mu + (1:ℝ) • w = nu := by rw [hw]; module
  simp only [e1, zero_smul, add_zero, zero_mul, sub_zero, one_mul] at this
  linarith

end pert

/-! ## 3. ODE tools -/

/-- global solutions for a right side which is Lipschitz in y -/
theorem odeG {ι : Type*} [Fintype ι] {T : ℝ} (T0 : 0 ≤ T) (F : ℝ → (ι → ℝ) → (ι → ℝ)) (K : ℝ≥0)
    (lip : ∀ t ∈ Icc 0 T, LipschitzWith K (F t)) (cont : ∀ y, ContinuousOn (fun t => F t y) (Icc 0 T))
    (F0 : ∀ t ∈ Icc 0 T, F t 0 = 0) (y0 : ι → ℝ) :
    ∃ y : ℝ → ι → ℝ, y 0 = y0 ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt y (F t (y t)) (Icc 0 T) t := by
  set R : ℝ := gronwallBound ‖y0‖ K 0 T + 1 with hR
  have gm : Monotone (gronwallBound ‖y0‖ (K:ℝ) 0) := gronwallBound_mono (norm_nonneg _) le_rfl K.2
  have g0 : 0 ≤ gronwallBound ‖y0‖ K 0 T := by
    have := gm T0
    rw [gronwallBound_x0] at this
    exact (norm_nonneg _).trans this
  have R0 : 0 ≤ R := by linarith
  set clp : (ι → ℝ) → (ι → ℝ) := fun y i => max (-R) (min R (y i)) with hcl
  have clip1 : ∀ a b : ℝ, |max (-R) (min R a) - max (-R) (min R b)| ≤ |a - b| := fun a b => by
    have h1 := abs_max_sub_max_le_max (-R) (min R a) (-R) (min R b)
    have h2 := abs_min_sub_min_le_max R a R b
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg (min R a - min R b))] at h1
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg (a - b))] at h2
    exact h1.trans h2
  have cl1 : LipschitzWith 1 clp := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [NNReal.coe_one, one_mul]
    refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
    refine le_trans ?_ (dist_le_pi_dist a b i)
    rw [Real.dist_eq, Real.dist_eq]
    exact clip1 _ _
  have clR : ∀ y, ‖clp y‖ ≤ R := fun y => (pi_norm_le_iff_of_nonneg R0).2 fun i => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have cl0 : clp 0 = 0 := by
    funext i; simp only [hcl, Pi.zero_apply, min_eq_right R0, max_eq_right (neg_nonpos.2 R0)]
  have cln : ∀ y, ‖clp y‖ ≤ ‖y‖ := fun y => by
    have := cl1.dist_le_mul y 0
    rwa [cl0, dist_zero_right, NNReal.coe_one, one_mul, dist_zero_right] at this
  have gr : ∀ t ∈ Icc 0 T, ∀ y, ‖F t (clp y)‖ ≤ K * ‖clp y‖ := fun t ht y => by
    have h1 := (lip t ht).dist_le_mul (clp y) 0
    rwa [F0 t ht, dist_zero_right, dist_zero_right] at h1
  set Bd : ℝ≥0 := ⟨K * R, by positivity⟩ with hB
  have pl : IsPicardLindelof (fun t y => F t (clp y)) (tmin := 0) (tmax := T) ⟨0, le_rfl, T0⟩ y0
      (Bd * T.toNNReal) 0 Bd K := by
    refine ⟨fun t ht => ?_, fun x _ => cont _, fun t ht x _ => ?_, ?_⟩
    · exact (mul_one K ▸ (lip t ht).comp cl1).lipschitzOnWith
    · refine (gr t ht x).trans ?_
      show (K:ℝ) * ‖clp x‖ ≤ K * R
      gcongr
      exact clR x
    · simp [Real.coe_toNNReal _ T0, max_eq_left T0]
  obtain ⟨u, u0, ud⟩ := IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀ pl
  have bound : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ gronwallBound ‖y0‖ K 0 (t - 0) := by
    refine norm_le_gronwallBound_of_norm_deriv_right_le (f' := fun t => F t (clp (u t)))
      (fun t ht => (ud t ht).continuousWithinAt) (fun t ht => ?_) (by rw [u0]) (fun t ht => ?_)
    · exact (ud t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
    · rw [add_zero]
      refine (gr t (Ico_subset_Icc_self ht) _).trans ?_
      gcongr
      exact cln _
  refine ⟨u, u0, fun t ht => ?_⟩
  have le : ‖u t‖ ≤ R := by
    have h1 := bound t ht
    rw [sub_zero] at h1
    have h2 := gm ht.2
    linarith
  have e : clp (u t) = u t := by
    funext i
    have h1 := (norm_le_pi_norm (u t) i).trans le
    rw [Real.norm_eq_abs, abs_le] at h1
    simp only [hcl, min_eq_right h1.2, max_eq_right h1.1]
  have := ud t ht
  rwa [e] at this

/-- rates which are continuous, nonnegative, bounded and zero on the diagonal -/
structure Rates (al : Fin (m+1) → Fin (m+1) → ℝ → ℝ) (Bd : ℝ) : Prop where
  cont : ∀ k l, Continuous (al k l)
  nonneg : ∀ k l t, 0 ≤ al k l t
  le : ∀ k l t, al k l t ≤ Bd
  diag : ∀ k t, al k k t = 0

/-- the right side of the forward equation -/
def fwdF (al : Fin (m+1) → Fin (m+1) → ℝ → ℝ) (t : ℝ) (y : Fin (m+1) → ℝ) (k : Fin (m+1)) : ℝ :=
  ∑ l, (y l * al l k t - y k * al k l t)

lemma fwdF_sum (al : Fin (m+1) → Fin (m+1) → ℝ → ℝ) (t : ℝ) (y : Fin (m+1) → ℝ) : ∑ k, fwdF al t y k = 0 := by
  unfold fwdF
  simp only [sum_sub_distrib]
  rw [sum_comm]; ring

/-- the flow with given rates from the nonnegative start nu0 -/
structure Flow (al : Fin (m+1) → Fin (m+1) → ℝ → ℝ) (T : ℝ) (nu0 : Fin (m+1) → ℝ)
    (eta : ℝ → Fin (m+1) → ℝ) : Prop where
  der : ∀ t ∈ Icc 0 T, ∀ k, HasDerivWithinAt (fun s => eta s k) (fwdF al t (eta t) k) (Icc 0 T) t
  init : ∀ k, eta 0 k = nu0 k
  nonneg : ∀ t ∈ Icc 0 T, ∀ k, 0 ≤ eta t k

section flows
variable {al : Fin (m+1) → Fin (m+1) → ℝ → ℝ} {Bd T : ℝ} {nu0 : Fin (m+1) → ℝ} {eta : ℝ → Fin (m+1) → ℝ}

lemma Flow.cont (h : Flow al T nu0 eta) (k : Fin (m+1)) : ContinuousOn (fun s => eta s k) (Icc 0 T) :=
  fun t ht => (h.der t ht k).continuousWithinAt

lemma Flow.sum (h : Flow al T nu0 eta) {t : ℝ} (ht : t ∈ Icc 0 T) : ∑ k, eta t k = ∑ k, nu0 k := by
  have d : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s => ∑ k, eta s k) 0 (Icc 0 T) s := fun s hs => by
    have := HasDerivWithinAt.fun_sum (u := univ) fun k _ => h.der s hs k
    rwa [fwdF_sum] at this
  have c := constant_of_has_deriv_right_zero (a := 0) (b := T) (f := fun s => ∑ k, eta s k)
    (fun s hs => (d s hs).continuousWithinAt) (fun s hs =>
      (d s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)) t ht
  rw [c]; exact sum_congr rfl fun k _ => h.init k

lemma flow_exists (R : Rates al Bd) (T0 : 0 ≤ T) (n0 : ∀ k, 0 ≤ nu0 k) : ∃ eta, Flow al T nu0 eta := by
  have Bd0 : 0 ≤ Bd := (R.nonneg 0 0 0).trans (R.le 0 0 0)
  set F : ℝ → (Fin (m+1) → ℝ) → (Fin (m+1) → ℝ) := fun t y k =>
    ∑ l, (max (y l) 0 * al l k t - y k * al k l t) with hF
  set K : ℝ≥0 := ⟨(m+1) * (2*Bd), by positivity⟩ with hK
  have lip : ∀ t ∈ Icc 0 T, LipschitzWith K (F t) := by
    intro t _
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    refine (dist_pi_le_iff (mul_nonneg K.2 dist_nonneg)).2 fun k => ?_
    have term : ∀ l, |(max (y l) 0 * al l k t - y k * al k l t)
        - (max (z l) 0 * al l k t - z k * al k l t)| ≤ 2*Bd*dist y z := by
      intro l
      have e : (max (y l) 0 * al l k t - y k * al k l t) - (max (z l) 0 * al l k t - z k * al k l t)
          = (max (y l) 0 - max (z l) 0) * al l k t - (y k - z k) * al k l t := by ring
      have h1 : |max (y l) 0 - max (z l) 0| ≤ dist y z := by
        refine (abs_max_sub_max_le_abs _ _ _).trans ?_
        rw [← Real.dist_eq]; exact dist_le_pi_dist y z l
      have h2 : |y k - z k| ≤ dist y z := by rw [← Real.dist_eq]; exact dist_le_pi_dist y z k
      have a1 : |al l k t| ≤ Bd := by rw [abs_of_nonneg (R.nonneg _ _ _)]; exact R.le _ _ _
      have a2 : |al k l t| ≤ Bd := by rw [abs_of_nonneg (R.nonneg _ _ _)]; exact R.le _ _ _
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      have p1 := mul_le_mul h1 a1 (abs_nonneg _) dist_nonneg
      have p2 := mul_le_mul h2 a2 (abs_nonneg _) dist_nonneg
      linarith
    rw [Real.dist_eq]
    simp only [hF, ← sum_sub_distrib (s := univ) (fun l => max (y l) 0 * al l k t - y k * al k l t)]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun l _ => term l).trans (le_of_eq ?_))
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hK]
    show ((m+1 : ℕ) : ℝ) * (2*Bd*dist y z) = ((m:ℝ)+1) * (2*Bd) * dist y z
    push_cast; ring
  have cont : ∀ y, ContinuousOn (fun t => F t y) (Icc 0 T) := fun y => by
    refine (continuous_pi fun k => ?_).continuousOn
    exact continuous_finsetSum _ fun l _ =>
      (continuous_const.mul (R.cont l k)).sub (continuous_const.mul (R.cont k l))
  obtain ⟨y, y0, yd⟩ := odeG T0 F K lip cont (fun t _ => by funext k; simp [hF]) nu0
  have dk : ∀ t ∈ Icc 0 T, ∀ k, HasDerivWithinAt (fun s => y s k) (F t (y t) k) (Icc 0 T) t :=
    fun t ht k => hasDerivWithinAt_pi.1 (yd t ht) k
  have pos : ∀ t ∈ Icc 0 T, ∀ k, 0 ≤ y t k := by
    intro t ht k
    have := MZ.le_zero_of_deriv (a := 0) (b := T) (C := 0) (v := fun s => -y s k)
      (v' := fun s => -F s (y s) k) (fun s hs => (dk s hs k).neg) (by simp only [y0]; linarith [n0 k])
      (fun s _ neg => by
        have yk : y s k < 0 := by linarith
        have : 0 ≤ F s (y s) k := by
          simp only [hF]
          refine sum_nonneg fun l _ => ?_
          have h1 := mul_nonneg (le_max_right (y s l) 0) (R.nonneg l k s)
          have h2 := mul_nonpos_of_nonpos_of_nonneg yk.le (R.nonneg k l s)
          linarith
        rw [zero_mul]; linarith) t ht
    linarith
  refine ⟨y, fun t ht k => (dk t ht k).congr_deriv ?_, fun k => by rw [y0], pos⟩
  simp only [hF, fwdF]
  exact sum_congr rfl fun l _ => by rw [max_eq_left (pos t ht l)]

/-- uniqueness of the forward equation -/
lemma flow_unique (R : Rates al Bd) {eta' : ℝ → Fin (m+1) → ℝ} (h : Flow al T nu0 eta) (h' : Flow al T nu0 eta') :
    ∀ t ∈ Icc 0 T, eta t = eta' t := by
  have Bd0 : 0 ≤ Bd := (R.nonneg 0 0 0).trans (R.le 0 0 0)
  set K : ℝ≥0 := ⟨(m+1) * (2*Bd), by positivity⟩ with hK
  have lip : ∀ t : ℝ, LipschitzWith K (fwdF al t) := by
    intro t
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    refine (dist_pi_le_iff (mul_nonneg K.2 dist_nonneg)).2 fun k => ?_
    have term : ∀ l, |(y l * al l k t - y k * al k l t) - (z l * al l k t - z k * al k l t)|
        ≤ 2*Bd*dist y z := by
      intro l
      have e : (y l * al l k t - y k * al k l t) - (z l * al l k t - z k * al k l t)
          = (y l - z l) * al l k t - (y k - z k) * al k l t := by ring
      have h1 : |y l - z l| ≤ dist y z := by rw [← Real.dist_eq]; exact dist_le_pi_dist y z l
      have h2 : |y k - z k| ≤ dist y z := by rw [← Real.dist_eq]; exact dist_le_pi_dist y z k
      have a1 : |al l k t| ≤ Bd := by rw [abs_of_nonneg (R.nonneg _ _ _)]; exact R.le _ _ _
      have a2 : |al k l t| ≤ Bd := by rw [abs_of_nonneg (R.nonneg _ _ _)]; exact R.le _ _ _
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      have p1 := mul_le_mul h1 a1 (abs_nonneg _) dist_nonneg
      have p2 := mul_le_mul h2 a2 (abs_nonneg _) dist_nonneg
      linarith
    rw [Real.dist_eq]
    unfold fwdF
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun l _ => term l).trans (le_of_eq ?_))
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hK]
    show ((m+1 : ℕ) : ℝ) * (2*Bd*dist y z) = ((m:ℝ)+1) * (2*Bd) * dist y z
    push_cast; ring
  have d : ∀ e : ℝ → Fin (m+1) → ℝ, Flow al T nu0 e → ContinuousOn e (Icc 0 T) ∧
      ∀ t ∈ Ico 0 T, HasDerivWithinAt e (fwdF al t (e t)) (Ici t) t := fun e he =>
    ⟨continuousOn_pi.2 fun k => he.cont k, fun t ht => (hasDerivWithinAt_pi.2 fun k =>
      he.der t (Ico_subset_Icc_self ht) k).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)⟩
  have eq := ODE_solution_unique_of_mem_Icc_right (v := fwdF al) (s := fun _ => univ) (a := 0) (b := T)
    (fun t _ => (lip t).lipschitzOnWith) (d eta h).1 (d eta h).2 (fun _ _ => mem_univ _)
    (d eta' h').1 (d eta' h').2 (fun _ _ => mem_univ _)
    (by funext k; rw [h.init, h'.init])
  exact fun t ht => eq ht

/-- a flow from a probability vector is admissible -/
lemma flow_adm (R : Rates al Bd) (T0 : 0 ≤ T) (s0 : ∑ k, nu0 k = 1) (h : Flow al T nu0 eta) :
    AdmD T nu0 eta (fun t i j => al i j t) := by
  refine ⟨fun t _ i j => R.nonneg i j t, fun i j => (R.cont i j).intervalIntegrable _ _,
    fun i j => ((R.cont i j).pow 2).intervalIntegrable _ _, fun i => h.cont i,
    fun t ht => ⟨h.nonneg t ht, (h.sum ht).trans s0⟩, fun t ht i => ?_⟩
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have c : ContinuousOn (fun s => fwdF al s (eta s) i) (Icc 0 t) := by
    refine continuousOn_finsetSum _ fun l _ => ContinuousOn.sub ?_ ?_
    · exact ((h.cont l).mono sub).mul (R.cont l i).continuousOn
    · exact ((h.cont i).mono sub).mul (R.cont i l).continuousOn
  have ftc : ∫ s in (0:ℝ)..t, fwdF al s (eta s) i = eta t i - eta 0 i := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 ((h.cont i).mono sub)
      (fun s hs => ?_) (c.intervalIntegrable_of_Icc ht.1)
    have sT : s ∈ Icc 0 T := sub (Ioo_subset_Icc_self hs)
    have sI : s ∈ Ico 0 T := ⟨hs.1.le, lt_of_lt_of_le hs.2 ht.2⟩
    exact ((h.der s sT i).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem sI)).mono Ioi_subset_Ici_self
  unfold fwdF at ftc
  rw [ftc, h.init]; ring

end flows

/-! ## 4. The dual form of the control problem, with fluxes w_kl = mu_k alpha_kl -/

noncomputable def mass (mu0 : Fin (m+1) → ℝ) (w : Fin (m+1) → Fin (m+1) → ℝ → ℝ) (t : ℝ) (k : Fin (m+1)) : ℝ :=
  mu0 k + ∫ s in (0:ℝ)..t, ∑ l, (w l k s - w k l s)

noncomputable def dual (T : ℝ) (mu0 : Fin (m+1) → ℝ) (w a : Fin (m+1) → Fin (m+1) → ℝ → ℝ) : ℝ :=
  ∫ s in (0:ℝ)..T, ∑ k, ∑ l, (a k l s * w k l s - mass mu0 w s k * (a k l s)^2/2)

noncomputable abbrev Pm (T : ℝ) : Measure ℝ := volume.restrict (Ioc 0 T)

/-- a flux whose running cost is at most R (dual form) -/
structure Flux (T : ℝ) (mu0 : Fin (m+1) → ℝ) (w : Fin (m+1) → Fin (m+1) → ℝ → ℝ) (R : ℝ) : Prop where
  mem : ∀ k l, MemLp (w k l) 2 (Pm T)
  pos : ∀ k l, ∀ᵐ s ∂(Pm T), 0 ≤ w k l s
  mass0 : ∀ t ∈ Icc 0 T, ∀ k, 0 ≤ mass mu0 w t k
  bound : ∀ a : Fin (m+1) → Fin (m+1) → ℝ → ℝ, (∀ k l, MemLp (a k l) ∞ (Pm T)) → dual T mu0 w a ≤ R

section flux
variable {T R : ℝ} {mu0 : Fin (m+1) → ℝ} {w a : Fin (m+1) → Fin (m+1) → ℝ → ℝ}

lemma wint (T0 : 0 ≤ T) (h : ∀ k l, MemLp (w k l) 2 (Pm T)) (k l : Fin (m+1)) :
    IntervalIntegrable (w k l) volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le T0).2 ((h k l).integrable (by norm_num))

lemma flint (T0 : 0 ≤ T) (h : ∀ k l, MemLp (w k l) 2 (Pm T)) (k : Fin (m+1)) :
    IntervalIntegrable (fun s => ∑ l, (w l k s - w k l s)) volume 0 T := by
  have := IntervalIntegrable.sum (μ := volume) (a := (0:ℝ)) (b := T) univ
    (f := fun l s => w l k s - w k l s) fun l _ => (wint T0 h l k).sub (wint T0 h k l)
  have e : (∑ l, fun s => w l k s - w k l s) = fun s => ∑ l, (w l k s - w k l s) := by
    funext s; rw [Finset.sum_apply]
  rwa [e] at this

lemma mass_cont (T0 : 0 ≤ T) (h : ∀ k l, MemLp (w k l) 2 (Pm T)) (k : Fin (m+1)) :
    ContinuousOn (fun t => mass mu0 w t k) (Icc 0 T) := by
  have := intervalIntegral.continuousOn_primitive_interval' (flint T0 h k) (left_mem_uIcc)
  rw [Set.uIcc_of_le T0] at this
  exact continuousOn_const.add this

lemma mass_sum (T0 : 0 ≤ T) (h : ∀ k l, MemLp (w k l) 2 (Pm T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∑ k, mass mu0 w t k = ∑ k, mu0 k := by
  unfold mass
  rw [sum_add_distrib, ← intervalIntegral.integral_finsetSum]
  · have z : ∀ s, ∑ k, ∑ l, (w l k s - w k l s) = 0 := fun s => by
      simp only [sum_sub_distrib]
      rw [sum_comm]; ring
    simp only [z, intervalIntegral.integral_zero, add_zero]
  · intro k _
    exact (flint T0 h k).mono_set (by
      rw [Set.uIcc_of_le T0, Set.uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)

lemma mass_le (T0 : 0 ≤ T) (s0 : ∑ k, mu0 k = 1) (h : Flux T mu0 w R) {t : ℝ} (ht : t ∈ Icc 0 T) (k : Fin (m+1)) :
    mass mu0 w t k ≤ 1 := by
  rw [← s0, ← mass_sum T0 h.mem ht]
  exact single_le_sum (f := fun k => mass mu0 w t k) (fun j _ => h.mass0 t ht j) (mem_univ k)

lemma mass_simplex (T0 : 0 ≤ T) (s0 : ∑ k, mu0 k = 1) (h : Flux T mu0 w R) {t : ℝ} (ht : t ∈ Icc 0 T) :
    mass mu0 w t ∈ stdSimplex ℝ (Fin (m+1)) :=
  ⟨h.mass0 t ht, (mass_sum T0 h.mem ht).trans s0⟩

/-- the parts of the dual cost -/
lemma dual_int (T0 : 0 ≤ T) (h : ∀ k l, MemLp (w k l) 2 (Pm T)) (ha : ∀ k l, MemLp (a k l) ∞ (Pm T))
    (k l : Fin (m+1)) :
    IntervalIntegrable (fun s => a k l s * w k l s) volume 0 T ∧
    IntervalIntegrable (fun s => mass mu0 w s k * (a k l s)^2) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T0, intervalIntegrable_iff_integrableOn_Ioc_of_le T0]
  have h1 : Integrable (w k l) (Pm T) := (h k l).integrable (by norm_num)
  refine ⟨h1.mul_of_top_right (ha k l), ?_⟩
  have m1 : Integrable (fun s => mass mu0 w s k) (Pm T) :=
    ((mass_cont T0 h k).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have a2 : MemLp (fun s => (a k l s)^2) ∞ (Pm T) := by
    have := (ha k l).mul (ha k l) (r := ∞)
    refine this.ae_eq (Eventually.of_forall fun s => ?_)
    simp [pow_two]
  exact m1.mul_of_top_left a2

lemma dual_split (T0 : 0 ≤ T) (h : ∀ k l, MemLp (w k l) 2 (Pm T)) (ha : ∀ k l, MemLp (a k l) ∞ (Pm T)) :
    dual T mu0 w a = ∑ k, ∑ l, ((∫ s in (0:ℝ)..T, a k l s * w k l s)
      - (∫ s in (0:ℝ)..T, mass mu0 w s k * (a k l s)^2)/2) := by
  unfold dual
  have i : ∀ k l, IntervalIntegrable (fun s => a k l s * w k l s - mass mu0 w s k * (a k l s)^2/2) volume 0 T :=
    fun k l => (dual_int (mu0 := mu0) T0 h ha k l).1.sub ((dual_int (mu0 := mu0) T0 h ha k l).2.div_const 2)
  have i2 : ∀ k, IntervalIntegrable (fun s => ∑ l, (a k l s * w k l s - mass mu0 w s k * (a k l s)^2/2))
      volume 0 T := fun k => by
    have := IntervalIntegrable.sum (μ := volume) (a := (0:ℝ)) (b := T) univ
      (f := fun l s => a k l s * w k l s - mass mu0 w s k * (a k l s)^2/2) fun l _ => i k l
    have e : (∑ l, fun s => a k l s * w k l s - mass mu0 w s k * (a k l s)^2/2)
        = fun s => ∑ l, (a k l s * w k l s - mass mu0 w s k * (a k l s)^2/2) := by
      funext s; rw [Finset.sum_apply]
    rwa [e] at this
  rw [intervalIntegral.integral_finsetSum fun k _ => i2 k]
  refine sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_finsetSum fun l _ => i k l]
  refine sum_congr rfl fun l _ => ?_
  rw [intervalIntegral.integral_sub (dual_int (mu0 := mu0) T0 h ha k l).1 ((dual_int (mu0 := mu0) T0 h ha k l).2.div_const 2),
    intervalIntegral.integral_div]

lemma R_nonneg (h : Flux T mu0 w R) : 0 ≤ R := by
  have := h.bound (fun _ _ _ => 0) (fun _ _ => memLp_const 0)
  simpa [dual] using this

/-- the fluxes are bounded in L^2 by the cost -/
lemma flux_sq (T0 : 0 ≤ T) (s0 : ∑ k, mu0 k = 1) (h : Flux T mu0 w R) :
    ∑ k, ∑ l, ∫ s in (0:ℝ)..T, (w k l s)^2 ≤ 2*R := by
  set a : ℕ → Fin (m+1) → Fin (m+1) → ℝ → ℝ := fun N k l s => max 0 (min (w k l s) N) with ha
  have am : ∀ N k l, AEStronglyMeasurable (a N k l) (Pm T) := fun N k l =>
    ((continuous_const.max (continuous_id.min continuous_const)).comp_aestronglyMeasurable (h.mem k l).aestronglyMeasurable)
  have atop : ∀ N k l, MemLp (a N k l) ∞ (Pm T) := fun N k l => by
    refine memLp_top_of_bound (am N k l) N (Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le (Nat.cast_nonneg _) (min_le_right _ _)
  have sqi : ∀ k l, IntervalIntegrable (fun s => (w k l s)^2) volume 0 T := fun k l =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T0).2 (h.mem k l).integrable_sq
  have le : ∀ N, ∑ k, ∑ l, ∫ s in (0:ℝ)..T, (a N k l s)^2 ≤ 2*R := by
    intro N
    have b := h.bound (a N) (atop N)
    rw [dual_split T0 h.mem (atop N)] at b
    have t : ∀ k l, (∫ s in (0:ℝ)..T, (a N k l s)^2)/2 ≤ (∫ s in (0:ℝ)..T, a N k l s * w k l s)
        - (∫ s in (0:ℝ)..T, mass mu0 w s k * (a N k l s)^2)/2 := by
      intro k l
      have i := dual_int (mu0 := mu0) T0 h.mem (atop N) k l
      have i2 : IntervalIntegrable (fun s => (a N k l s)^2) volume 0 T := by
        refine (intervalIntegrable_iff_integrableOn_Ioc_of_le T0).2 ?_
        exact ((atop N k l).mono_exponent le_top : MemLp (a N k l) 2 (Pm T)).integrable_sq
      have m1 : (∫ s in (0:ℝ)..T, mass mu0 w s k * (a N k l s)^2) ≤ ∫ s in (0:ℝ)..T, (a N k l s)^2 :=
        intervalIntegral.integral_mono_on T0 i.2 i2 fun s hs =>
          mul_le_of_le_one_left (sq_nonneg _) (mass_le T0 s0 h hs k)
      have m2 : (∫ s in (0:ℝ)..T, (a N k l s)^2) ≤ ∫ s in (0:ℝ)..T, a N k l s * w k l s := by
        refine intervalIntegral.integral_mono_ae_restrict T0 i2 i.1 ?_
        have : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), 0 ≤ w k l s := by
          rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]; exact h.pos k l
        filter_upwards [this] with s ws
        have a0 : 0 ≤ a N k l s := le_max_left _ _
        have aw : a N k l s ≤ w k l s := max_le ws (min_le_left _ _)
        rw [pow_two]; exact mul_le_mul_of_nonneg_left aw a0
      linarith
    have := sum_le_sum fun k (_ : k ∈ Finset.univ) => sum_le_sum fun l (_ : l ∈ Finset.univ) => t k l
    simp only [← sum_div] at this b ⊢
    linarith
  have lim : Tendsto (fun N => ∑ k, ∑ l, ∫ s in (0:ℝ)..T, (a N k l s)^2) atTop
      (𝓝 (∑ k, ∑ l, ∫ s in (0:ℝ)..T, (w k l s)^2)) := by
    refine tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ => ?_
    simp only [intervalIntegral.integral_of_le T0]
    refine tendsto_integral_of_dominated_convergence (fun s => (w k l s)^2)
      (fun N => (am N k l).pow 2) (h.mem k l).integrable_sq (fun N => ?_) ?_
    · filter_upwards [h.pos k l] with s ws
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (le_max_left _ _) (max_le ws (min_le_left _ _)) 2
    · filter_upwards [h.pos k l] with s ws
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈w k l s⌉₊] with N hN
      have : w k l s ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
      simp only [ha, min_eq_left this, max_eq_right ws]
  exact le_of_tendsto' lim le

/-- **every admissible flow is a flux** of no larger running cost, with the same mass -/
lemma adm_flux (T0 : 0 ≤ T) {mu : ℝ → Fin (m+1) → ℝ} {al : ℝ → Fin (m+1) → Fin (m+1) → ℝ}
    (h : AdmD T mu0 mu al) :
    ∃ w, Flux T mu0 w (runD T mu al) ∧ (∀ t ∈ Icc 0 T, mass mu0 w t = mu t) ∧
      ∀ k l s, w k l s = if k = l then 0 else mu s k * al s k l := by
  set w : Fin (m+1) → Fin (m+1) → ℝ → ℝ := fun k l s => if k = l then 0 else mu s k * al s k l with hw
  have uI : uIcc (0:ℝ) T = Icc 0 T := Set.uIcc_of_le T0
  have ae : ∀ᵐ s ∂(Pm T), s ∈ Icc (0:ℝ) T :=
    (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => Ioc_subset_Icc_self hs)
  have mu1 : ∀ s ∈ Icc 0 T, ∀ k, mu s k ≤ 1 := fun s hs k => by
    rw [← (h.simplex s hs).2]
    exact single_le_sum (f := fun k => mu s k) (fun j _ => (h.simplex s hs).1 j) (mem_univ k)
  have wmem : ∀ k l, MemLp (w k l) 2 (Pm T) := by
    intro k l
    by_cases kl : k = l
    · have e : w k l = fun _ => 0 := by funext s; simp only [hw, if_pos kl]
      rw [e]; exact memLp_const 0
    have e : w k l = fun s => mu s k * al s k l := by funext s; simp only [hw, if_neg kl]
    rw [e]
    have alm : AEStronglyMeasurable (fun s => al s k l) (Pm T) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le T0).1 (h.int k l)).1
    have al2 : MemLp (fun s => al s k l) 2 (Pm T) :=
      (memLp_two_iff_integrable_sq alm).2 ((intervalIntegrable_iff_integrableOn_Ioc_of_le T0).1 (h.sq k l))
    have mum : AEStronglyMeasurable (fun s => mu s k) (Pm T) :=
      (((h.cont k).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).1
    refine al2.mono (mum.mul alm) ?_
    filter_upwards [ae] with s hs
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_of_nonneg ((h.simplex s hs).1 k)]
    exact mu1 s hs k
  have ms : ∀ t ∈ Icc 0 T, mass mu0 w t = mu t := by
    intro t ht
    funext k
    unfold mass
    rw [h.state t ht k]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => sum_congr rfl fun l _ => ?_
    by_cases lk : l = k
    · subst lk; simp only [hw, if_pos rfl]; ring
    · simp only [hw, if_neg lk, if_neg (Ne.symm lk)]
  refine ⟨w, ⟨wmem, fun k l => ?_, fun t ht k => by rw [ms t ht]; exact (h.simplex t ht).1 k, ?_⟩, ms,
    fun _ _ _ => rfl⟩
  · filter_upwards [ae] with s hs
    simp only [hw]; split
    · exact le_rfl
    · exact mul_nonneg ((h.simplex s hs).1 k) (h.nonneg s hs k l)
  · intro a ha
    unfold dual runD
    have i : IntervalIntegrable (fun s => ∑ k, ∑ l, (a k l s * w k l s - mass mu0 w s k * (a k l s)^2/2))
        volume 0 T := by
      have i1 : ∀ k, IntervalIntegrable (fun s => ∑ l, (a k l s * w k l s - mass mu0 w s k * (a k l s)^2/2))
          volume 0 T := fun k => by
        have := IntervalIntegrable.sum (μ := volume) (a := (0:ℝ)) (b := T) univ
          (f := fun l s => a k l s * w k l s - mass mu0 w s k * (a k l s)^2/2)
          fun l _ => (dual_int (mu0 := mu0) T0 wmem ha k l).1.sub ((dual_int (mu0 := mu0) T0 wmem ha k l).2.div_const 2)
        have e : (∑ l, fun s => a k l s * w k l s - mass mu0 w s k * (a k l s)^2/2)
            = fun s => ∑ l, (a k l s * w k l s - mass mu0 w s k * (a k l s)^2/2) := by
          funext s; rw [Finset.sum_apply]
        rwa [e] at this
      have := IntervalIntegrable.sum (μ := volume) (a := (0:ℝ)) (b := T) univ
        (f := fun k s => ∑ l, (a k l s * w k l s - mass mu0 w s k * (a k l s)^2/2)) fun k _ => i1 k
      have e : (∑ k, fun s => ∑ l, (a k l s * w k l s - mass mu0 w s k * (a k l s)^2/2))
          = fun s => ∑ k, ∑ l, (a k l s * w k l s - mass mu0 w s k * (a k l s)^2/2) := by
        funext s; rw [Finset.sum_apply]
      rwa [e] at this
    refine intervalIntegral.integral_mono_on T0 i (run_int T0 h) fun s hs => ?_
    rw [sum_div]
    refine sum_le_sum fun k _ => ?_
    have p := (h.simplex s hs).1 k
    have e : mu s k * (∑ j ∈ univ.erase k, (al s k j)^2) / 2
        = ∑ l, (if k = l then 0 else mu s k * (al s k l)^2/2) := by
      rw [← add_sum_erase univ (fun l => if k = l then (0:ℝ) else mu s k * (al s k l)^2/2) (mem_univ k),
        if_pos rfl, zero_add, mul_sum, sum_div]
      exact sum_congr rfl fun l hl => (if_neg (ne_of_mem_erase hl).symm).symm
    rw [e]
    refine sum_le_sum fun l _ => ?_
    rw [ms s hs]
    by_cases kl : k = l
    · simp only [hw, if_pos kl, mul_zero, zero_sub]
      have := mul_nonneg p (sq_nonneg (a k l s))
      linarith
    · simp only [hw, if_neg kl]
      have := mul_nonneg p (sq_nonneg (al s k l - a k l s))
      nlinarith

end flux

/-! ## 5. Existence of a minimising flux -/

lemma inner_eq {T : ℝ} (f W : Lp ℝ 2 (Pm T)) : ⟪W, f⟫_ℝ = ∫ s, f s * W s ∂(Pm T) := by
  rw [L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun s => by simp)

section exist
variable {A T : ℝ} {g : ℝ → ℝ} {ψ : (Fin (m+1) → ℝ) → ℝ} {mu0 : Fin (m+1) → ℝ}
  (B : GBase A g) (A1 : 10000 ≤ A) (P : Pot ψ)
include B A1 P

lemma Phi_low : ∃ c, ∀ nu ∈ stdSimplex ℝ (Fin (m+1)), c ≤ Phi g ψ nu := by
  obtain ⟨c, hc⟩ := (isCompact_stdSimplex ℝ (Fin (m+1))).bddBelow_image (pcont P).continuousOn
  refine ⟨c, fun nu hn => ?_⟩
  have h1 : nu 0 ≤ 1 := by
    rw [← hn.2]; exact single_le_sum (fun i _ => hn.1 i) (mem_univ 0)
  have := Gpot_nonneg B A1 ⟨hn.1 0, h1⟩
  have := hc ⟨nu, hn, rfl⟩
  unfold Phi; linarith

lemma Phi_cont : ContinuousOn (Phi g ψ) (stdSimplex ℝ (Fin (m+1))) := by
  have Gc : ContinuousOn (Gpot g) (Icc 0 1) := by
    have := intervalIntegral.continuousOn_primitive_interval' (g_int B A1 (a := 0) (b := 1)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩) (left_mem_uIcc)
    rwa [Set.uIcc_of_le zero_le_one] at this
  refine (Gc.comp (continuous_apply 0).continuousOn fun nu hn => ?_).add (pcont P).continuousOn
  refine ⟨hn.1 0, ?_⟩
  rw [← hn.2]; exact single_le_sum (fun i _ => hn.1 i) (mem_univ 0)

/-- **a minimising flux exists** -/
theorem flux_min (T0 : 0 ≤ T) (p0 : ∀ i, 0 ≤ mu0 i) (s0 : ∑ i, mu0 i = 1) :
    ∃ w R, Flux T mu0 w R ∧ ∀ w' R', Flux T mu0 w' R' →
      R + Phi g ψ (mass mu0 w T) ≤ R' + Phi g ψ (mass mu0 w' T) := by
  have TT : T ∈ Icc 0 T := ⟨T0, le_rfl⟩
  set S : Set ℝ := {c | ∃ w R, Flux T mu0 w R ∧ c = R + Phi g ψ (mass mu0 w T)} with hS
  have ne : S.Nonempty := by
    have z : ∀ t k, mass mu0 (fun _ _ _ => 0) t k = mu0 k := fun t k => by simp [mass]
    refine ⟨_, fun _ _ _ => 0, 0, ⟨fun _ _ => memLp_const 0, fun _ _ => Eventually.of_forall fun _ => le_rfl,
      fun t _ k => by rw [z]; exact p0 k, fun a ha => ?_⟩, rfl⟩
    have neg : ∀ s, (∑ k, ∑ l, (a k l s * 0 - mass mu0 (fun _ _ _ => 0) s k * (a k l s)^2/2)) ≤ 0 := fun s => by
      refine sum_nonpos fun k _ => sum_nonpos fun l _ => ?_
      rw [z]
      have := mul_nonneg (p0 k) (sq_nonneg (a k l s))
      linarith
    have q := intervalIntegral.integral_nonneg (μ := volume)
      (f := fun s => -(∑ k, ∑ l, (a k l s * 0 - mass mu0 (fun _ _ _ => 0) s k * (a k l s)^2/2))) T0
      (fun s _ => neg_nonneg.2 (neg s))
    rw [intervalIntegral.integral_neg] at q
    unfold dual; linarith
  obtain ⟨c, hc⟩ := Phi_low B A1 P
  have bdd : BddBelow S := ⟨c, fun x ⟨w, R, h, e⟩ => by
    rw [e]
    have := hc _ (mass_simplex T0 s0 h TT)
    have := R_nonneg h
    linarith⟩
  obtain ⟨u, anti, tu, mem⟩ := exists_seq_tendsto_sInf ne bdd
  choose w R hF hu using mem
  have Rb : ∀ n, R n ≤ u 0 - c := fun n => by
    have := hc _ (mass_simplex T0 s0 (hF n) TT)
    have := anti (Nat.zero_le n)
    have := hu n
    linarith
  -- weak compactness in L^2
  haveI : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  set I := Fin (m+1) × Fin (m+1)
  set W : ℕ → I → Lp ℝ 2 (Pm T) := fun n p => ((hF n).mem p.1 p.2).toLp with hW
  have Wc : ∀ n p, (W n p : ℝ → ℝ) =ᵐ[Pm T] w n p.1 p.2 := fun n p => MemLp.coeFn_toLp _
  have Wn : ∀ n p, ‖W n p‖ ≤ 2*(u 0 - c) + 1 := by
    intro n p
    have sq : ‖W n p‖^2 = ∫ s in (0:ℝ)..T, (w n p.1 p.2 s)^2 := by
      rw [← real_inner_self_eq_norm_sq, inner_eq, intervalIntegral.integral_of_le T0]
      refine integral_congr_ae ?_
      filter_upwards [Wc n p] with s hs
      rw [hs, pow_two]
    have nn : ∀ k l, 0 ≤ ∫ s in (0:ℝ)..T, (w n k l s)^2 := fun k l =>
      intervalIntegral.integral_nonneg T0 fun s _ => sq_nonneg _
    have le : (∫ s in (0:ℝ)..T, (w n p.1 p.2 s)^2) ≤ 2 * R n := by
      refine le_trans ?_ (flux_sq T0 s0 (hF n))
      refine le_trans (single_le_sum (f := fun l => ∫ s in (0:ℝ)..T, (w n p.1 l s)^2)
        (fun l _ => nn _ _) (mem_univ p.2)) ?_
      exact single_le_sum (f := fun k => ∑ l, ∫ s in (0:ℝ)..T, (w n k l s)^2)
        (fun k _ => sum_nonneg fun l _ => nn _ _) (mem_univ p.1)
    have := Rb n
    have := norm_nonneg (W n p)
    have h0 := R_nonneg (hF n)
    nlinarith [sq_nonneg (‖W n p‖ - 1)]
  set φ : ℕ → StrongDual ℝ (I → Lp ℝ 2 (Pm T)) := fun n =>
    ∑ p, (InnerProductSpace.toDual ℝ (Lp ℝ 2 (Pm T)) (W n p)).comp (ContinuousLinearMap.proj p) with hφ
  have φv : ∀ n f, φ n f = ∑ p, ⟪W n p, f p⟫_ℝ := fun n f => by
    simp [hφ, InnerProductSpace.toDual_apply_apply]
  set ρ : ℝ := ∑ _p : I, (2*(u 0 - c) + 1) with hρ
  have φn : ∀ n, ‖φ n‖ ≤ ρ := by
    intro n
    refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h1 : ‖(ContinuousLinearMap.proj p : (I → Lp ℝ 2 (Pm T)) →L[ℝ] Lp ℝ 2 (Pm T))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
        rw [one_mul]; exact norm_le_pi_norm f p
    rw [LinearIsometryEquiv.norm_map]
    exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans (Wn n p)
  have cpt := WeakDual.isSeqCompact_closedBall (𝕜 := ℝ) (E := I → Lp ℝ 2 (Pm T)) 0 ρ
  obtain ⟨Φl, _, σ, σm, tl⟩ := cpt (x := fun n => StrongDual.toWeakDual (φ n)) (fun n => by
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    exact φn n)
  have ev : ∀ f, Tendsto (fun n => φ (σ n) f) atTop (𝓝 (Φl f)) := fun f =>
    ((WeakDual.eval_continuous f).tendsto Φl).comp tl
  set Wl : I → Lp ℝ 2 (Pm T) := fun p => (InnerProductSpace.toDual ℝ (Lp ℝ 2 (Pm T))).symm
    ((WeakDual.toStrongDual Φl).comp (ContinuousLinearMap.single ℝ (fun _ : I => Lp ℝ 2 (Pm T)) p)) with hWl
  have conv : ∀ p (f : Lp ℝ 2 (Pm T)), Tendsto (fun n => ⟪W (σ n) p, f⟫_ℝ) atTop (𝓝 ⟪Wl p, f⟫_ℝ) := by
    intro p f
    have e1 : ∀ n, φ n (Pi.single p f) = ⟪W n p, f⟫_ℝ := fun n => by
      rw [φv, sum_eq_single p]
      · rw [Pi.single_eq_same]
      · intro q _ qp; rw [Pi.single_eq_of_ne qp, inner_zero_right]
      · simp
    have e2 : ⟪Wl p, f⟫_ℝ = Φl (Pi.single p f) := by
      simp only [hWl, InnerProductSpace.toDual_symm_apply]
      rfl
    rw [e2]
    exact (ev _).congr fun n => e1 _
  set wl : Fin (m+1) → Fin (m+1) → ℝ → ℝ := fun k l => (Wl (k,l) : ℝ → ℝ) with hwl
  have wlm : ∀ k l, MemLp (wl k l) 2 (Pm T) := fun k l => Lp.memLp _
  have test : ∀ (k l : Fin (m+1)) (f : ℝ → ℝ), MemLp f 2 (Pm T) →
      Tendsto (fun n => ∫ s, f s * w (σ n) k l s ∂(Pm T)) atTop (𝓝 (∫ s, f s * wl k l s ∂(Pm T))) := by
    intro k l f hf
    have h := conv (k,l) hf.toLp
    have e : ∀ V : Lp ℝ 2 (Pm T), ∀ v : ℝ → ℝ, (V : ℝ → ℝ) =ᵐ[Pm T] v →
        ⟪V, hf.toLp⟫_ℝ = ∫ s, f s * v s ∂(Pm T) := fun V v hv => by
      rw [inner_eq]
      refine integral_congr_ae ?_
      filter_upwards [hv, hf.coeFn_toLp] with s a b
      rw [a, b]
    rw [e (Wl (k,l)) (wl k l) (Eventually.of_forall fun _ => rfl)] at h
    exact h.congr fun n => e _ _ (Wc _ (k,l))
  have wlp : ∀ k l, ∀ᵐ s ∂(Pm T), 0 ≤ wl k l s := by
    intro k l
    refine ae_nonneg_of_forall_setIntegral_nonneg ((wlm k l).integrable (by norm_num)) fun s hs _ => ?_
    have h := test k l (s.indicator fun _ => (1:ℝ)) ((memLp_const 1).indicator hs.nullMeasurableSet)
    have e : ∀ v : ℝ → ℝ, (∫ x, s.indicator (fun _ => (1:ℝ)) x * v x ∂(Pm T)) = ∫ x in s, v x ∂(Pm T) :=
      fun v => by
        rw [← integral_indicator hs]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases c : x ∈ s <;> simp [c]
    rw [e] at h
    refine ge_of_tendsto' h fun n => ?_
    rw [e]
    exact integral_nonneg_of_ae (ae_restrict_of_ae ((hF (σ n)).pos k l))
  have prim : ∀ (v : ℝ → ℝ) (t : ℝ), t ∈ Icc 0 T →
      (∫ s in (0:ℝ)..t, v s) = ∫ s, (Ioc 0 t).indicator (fun _ => (1:ℝ)) s * v s ∂(Pm T) := by
    intro v t ht
    have sub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc le_rfl ht.2
    have e : (fun s => (Ioc 0 t).indicator (fun _ => (1:ℝ)) s * v s) = (Ioc 0 t).indicator v := by
      funext s; by_cases c : s ∈ Ioc 0 t <;> simp [c]
    rw [intervalIntegral.integral_of_le ht.1, e, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 sub]
  have mconv : ∀ t ∈ Icc 0 T, ∀ k, Tendsto (fun n => mass mu0 (w (σ n)) t k) atTop (𝓝 (mass mu0 wl t k)) := by
    intro t ht k
    have split : ∀ v : Fin (m+1) → Fin (m+1) → ℝ → ℝ, (∀ a b, MemLp (v a b) 2 (Pm T)) →
        mass mu0 v t k = mu0 k + ∑ l, ((∫ s in (0:ℝ)..t, v l k s) - ∫ s in (0:ℝ)..t, v k l s) := by
      intro v hv
      have sub : uIcc (0:ℝ) t ⊆ uIcc 0 T := by
        rw [Set.uIcc_of_le T0, Set.uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2
      have i : ∀ a b, IntervalIntegrable (v a b) volume 0 t := fun a b => (wint T0 hv a b).mono_set sub
      unfold mass
      rw [intervalIntegral.integral_finsetSum (fun l _ => by exact (i l k).sub (i k l))]
      congr 1
      exact sum_congr rfl fun l _ => intervalIntegral.integral_sub (i l k) (i k l)
    rw [split wl wlm]
    have : Tendsto (fun n => mu0 k + ∑ l, ((∫ s in (0:ℝ)..t, w (σ n) l k s) - ∫ s in (0:ℝ)..t, w (σ n) k l s))
        atTop (𝓝 (mu0 k + ∑ l, ((∫ s in (0:ℝ)..t, wl l k s) - ∫ s in (0:ℝ)..t, wl k l s))) := by
      refine tendsto_const_nhds.add (tendsto_finsetSum _ fun l _ => ?_)
      simp only [prim _ t ht]
      exact (test l k _ ((memLp_const 1).indicator measurableSet_Ioc.nullMeasurableSet)).sub
        (test k l _ ((memLp_const 1).indicator measurableSet_Ioc.nullMeasurableSet))
    exact this.congr fun n => (split _ (hF (σ n)).mem).symm
  have m0l : ∀ t ∈ Icc 0 T, ∀ k, 0 ≤ mass mu0 wl t k := fun t ht k =>
    ge_of_tendsto' (mconv t ht k) fun n => (hF (σ n)).mass0 t ht k
  -- the limit cost
  have mT : Tendsto (fun n => mass mu0 (w (σ n)) T) atTop (𝓝 (mass mu0 wl T)) := tendsto_pi_nhds.2 (mconv T TT)
  have sT : mass mu0 wl T ∈ stdSimplex ℝ (Fin (m+1)) :=
    ⟨m0l T TT, (mass_sum T0 wlm TT).trans s0⟩
  have PhiT : Tendsto (fun n => Phi g ψ (mass mu0 (w (σ n)) T)) atTop (𝓝 (Phi g ψ (mass mu0 wl T))) :=
    ((Phi_cont B A1 P) _ sT).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨mT, Eventually.of_forall fun n => mass_simplex T0 s0 (hF (σ n)) TT⟩)
  set Rl := sInf S - Phi g ψ (mass mu0 wl T) with hRl
  have RT : Tendsto (fun n => R (σ n)) atTop (𝓝 Rl) := by
    have := (tu.comp σm.tendsto_atTop).sub PhiT
    refine this.congr fun n => ?_
    simp only [Function.comp]; rw [hu (σ n)]; ring
  have bnd : ∀ a : Fin (m+1) → Fin (m+1) → ℝ → ℝ, (∀ k l, MemLp (a k l) ∞ (Pm T)) → dual T mu0 wl a ≤ Rl := by
    intro a ha
    have dt : Tendsto (fun n => dual T mu0 (w (σ n)) a) atTop (𝓝 (dual T mu0 wl a)) := by
      simp only [dual_split T0 (hF _).mem ha, dual_split T0 wlm ha]
      refine tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ => Tendsto.sub ?_ (Tendsto.div_const ?_ _)
      · simp only [intervalIntegral.integral_of_le T0]
        exact test k l (a k l) ((ha k l).mono_exponent le_top)
      · simp only [intervalIntegral.integral_of_le T0]
        have a2 : Integrable (fun s => (a k l s)^2) (Pm T) :=
          ((ha k l).mono_exponent le_top : MemLp (a k l) 2 (Pm T)).integrable_sq
        have mm : ∀ v : Fin (m+1) → Fin (m+1) → ℝ → ℝ, (∀ a b, MemLp (v a b) 2 (Pm T)) →
            AEStronglyMeasurable (fun s => mass mu0 v s k * (a k l s)^2) (Pm T) := fun v hv =>
          ((((mass_cont T0 hv k).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).1).mul a2.1
        have ae : ∀ᵐ s ∂(Pm T), s ∈ Icc (0:ℝ) T :=
          (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => Ioc_subset_Icc_self hs)
        refine tendsto_integral_of_dominated_convergence (fun s => (a k l s)^2)
          (fun n => mm _ (hF (σ n)).mem) a2 (fun n => ?_) ?_
        · filter_upwards [ae] with s hs
          have h0 := (hF (σ n)).mass0 s hs k
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (sq_nonneg _))]
          exact mul_le_of_le_one_left (sq_nonneg _) (mass_le T0 s0 (hF (σ n)) hs k)
        · filter_upwards [ae] with s hs
          exact (mconv s hs k).mul_const _
    exact le_of_tendsto_of_tendsto' dt RT fun n => (hF (σ n)).bound a ha
  refine ⟨wl, Rl, ⟨wlm, wlp, m0l, bnd⟩, fun w' R' h' => ?_⟩
  have e : Rl + Phi g ψ (mass mu0 wl T) = sInf S := by rw [hRl]; ring
  rw [e]
  exact csInf_le bdd ⟨w', R', h', rfl⟩

end exist

/-! ## 6. The linearised problem, and the minimiser has bounded feedback rates -/

/-- integration by parts, f an integral and g continuously differentiable -/
lemma ibp {T f0 : ℝ} (T0 : 0 ≤ T) {h g g' : ℝ → ℝ} (hi : IntervalIntegrable h volume 0 T)
    (gd : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (g' t) (Icc 0 T) t) (gc : ContinuousOn g' (Icc 0 T)) :
    (f0 + ∫ s in (0:ℝ)..T, h s) * g T - f0 * g 0
      = ∫ t in (0:ℝ)..T, (h t * g t + (f0 + ∫ s in (0:ℝ)..t, h s) * g' t) := by
  have uI : uIcc (0:ℝ) T = Icc 0 T := Set.uIcc_of_le T0
  set Y : ℝ → ℝ := fun t => f0 + ∫ s in (0:ℝ)..t, h s with hY
  have Yac : AbsolutelyContinuousOnInterval Y 0 T := by
    have h1 := hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (left_mem_uIcc)
    have h2 : AbsolutelyContinuousOnInterval (fun _ : ℝ => f0) 0 T :=
      (LipschitzWith.const f0).lipschitzOnWith.absolutelyContinuousOnInterval
    exact h2.fun_add h1
  have gac : AbsolutelyContinuousOnInterval g 0 T := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn gc
    have : LipschitzOnWith C.toNNReal g (Icc 0 T) := by
      refine (convex_Icc (0:ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le gd fun t ht => ?_
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      exact (hC t ht).trans (Real.le_coe_toNNReal C)
    rw [← uI] at this
    exact this.absolutelyContinuousOnInterval
  have parts := gac.integral_deriv_mul_eq_sub Yac
  have ae : ∀ᵐ t, t ∈ uIoc 0 T → deriv g t * Y t + g t * deriv Y t = h t * g t + Y t * g' t := by
    have ne : ∀ᵐ t : ℝ, t ≠ T := by
      refine (MeasureTheory.ae_iff).2 ?_
      simp
    filter_upwards [hi.ae_hasDerivAt_integral, ne] with t ht tT htm
    have htu : t ∈ uIcc 0 T := uIoc_subset_uIcc htm
    rw [uIoc_of_le T0] at htm
    have tI : t ∈ Ioo 0 T := ⟨htm.1, lt_of_le_of_ne htm.2 tT⟩
    have d1 := ((gd t (Ioo_subset_Icc_self tI)).hasDerivAt (Icc_mem_nhds tI.1 tI.2)).deriv
    have d2 := ((ht htu 0 left_mem_uIcc).const_add f0).deriv
    rw [d1, show deriv Y t = h t from d2]; ring
  rw [intervalIntegral.integral_congr_ae ae] at parts
  have e0 : Y 0 = f0 := by simp [hY]
  rw [parts, e0]
  show Y T * g T - f0 * g 0 = g T * Y T - g 0 * f0
  ring

/-- the value of the problem with the linear final cost c: V' = sum ((V_k - V_l)+)^2/2 forward in time -/
lemma hj (c : Fin (m+1) → ℝ) {T : ℝ} (T0 : 0 ≤ T) :
    ∃ (V : ℝ → Fin (m+1) → ℝ) (al : Fin (m+1) → Fin (m+1) → ℝ → ℝ) (Bd : ℝ), Rates al Bd ∧
      (∀ k, V T k = c k) ∧ (∀ s ∈ Icc 0 T, ∀ k l, al k l s = max (V s k - V s l) 0) ∧
      (∀ s ∈ Icc 0 T, ∀ k, HasDerivWithinAt (fun s => V s k) (∑ l, (al k l s)^2/2) (Icc 0 T) s) := by
  set lo := univ.inf' univ_nonempty c with hlo
  set hi := univ.sup' univ_nonempty c with hhi
  have clo : ∀ k, lo ≤ c k := fun k => inf'_le c (mem_univ k)
  have chi : ∀ k, c k ≤ hi := fun k => le_sup' c (mem_univ k)
  have lohi : lo ≤ hi := (clo 0).trans (chi 0)
  set D := hi - lo with hD
  have D0 : 0 ≤ D := by rw [hD]; linarith
  set cl : ℝ → ℝ := fun y => max lo (min hi y) with hcl
  have clr : ∀ y, lo ≤ cl y ∧ cl y ≤ hi := fun y => ⟨le_max_left _ _, max_le lohi (min_le_left _ _)⟩
  have cl1 : ∀ a b : ℝ, |cl a - cl b| ≤ |a - b| := fun a b => by
    have h1 := abs_max_sub_max_le_max lo (min hi a) lo (min hi b)
    have h2 := abs_min_sub_min_le_max hi a hi b
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg (min hi a - min hi b))] at h1
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg (a - b))] at h2
    exact h1.trans h2
  set r : ℝ → ℝ → ℝ := fun a b => max (cl a - cl b) 0 with hr
  have rb : ∀ a b, 0 ≤ r a b ∧ r a b ≤ D := fun a b =>
    ⟨le_max_right _ _, max_le (by rw [hD]; linarith [(clr a).2, (clr b).1]) D0⟩
  set F : ℝ → (Fin (m+1) → ℝ) → (Fin (m+1) → ℝ) := fun _ y k => -(∑ l, (r (y k) (y l))^2/2) with hF
  set K : ℝ≥0 := ⟨(m+1) * (2*D), by positivity⟩ with hK
  have lip : ∀ t ∈ Icc 0 T, LipschitzWith K (F t) := by
    intro t _
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    refine (dist_pi_le_iff (mul_nonneg K.2 dist_nonneg)).2 fun k => ?_
    have term : ∀ l, |(r (y k) (y l))^2/2 - (r (z k) (z l))^2/2| ≤ 2*D*dist y z := by
      intro l
      have d1 : |cl (y k) - cl (z k)| ≤ dist y z := by
        refine (cl1 _ _).trans ?_
        rw [← Real.dist_eq]; exact dist_le_pi_dist y z k
      have d2 : |cl (y l) - cl (z l)| ≤ dist y z := by
        refine (cl1 _ _).trans ?_
        rw [← Real.dist_eq]; exact dist_le_pi_dist y z l
      have d3 : |r (y k) (y l) - r (z k) (z l)| ≤ 2 * dist y z := by
        refine (abs_max_sub_max_le_abs _ _ _).trans ?_
        have e : (cl (y k) - cl (y l)) - (cl (z k) - cl (z l))
            = (cl (y k) - cl (z k)) - (cl (y l) - cl (z l)) := by ring
        rw [e]; refine (abs_sub _ _).trans ?_; linarith
      have e : (r (y k) (y l))^2/2 - (r (z k) (z l))^2/2
          = (r (y k) (y l) - r (z k) (z l)) * ((r (y k) (y l) + r (z k) (z l))/2) := by ring
      rw [e, abs_mul]
      have s : |(r (y k) (y l) + r (z k) (z l))/2| ≤ D := by
        rw [abs_of_nonneg (by linarith [(rb (y k) (y l)).1, (rb (z k) (z l)).1])]
        linarith [(rb (y k) (y l)).2, (rb (z k) (z l)).2]
      refine (mul_le_mul d3 s (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    rw [Real.dist_eq]
    simp only [hF]
    rw [neg_sub_neg, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 2*D*dist y z) fun l _ => ?_).trans (le_of_eq ?_))
    · rw [abs_sub_comm]; exact term l
    · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hK]
      show ((m+1 : ℕ) : ℝ) * (2*D*dist y z) = ((m:ℝ)+1) * (2*D) * dist y z
      push_cast; ring
  obtain ⟨W, W0, Wd⟩ := odeG T0 F K lip (fun y => continuousOn_const)
    (fun t _ => by funext k; simp [hF, hr]) c
  have dk : ∀ t ∈ Icc 0 T, ∀ k, HasDerivWithinAt (fun s => W s k) (F t (W t) k) (Icc 0 T) t :=
    fun t ht k => hasDerivWithinAt_pi.1 (Wd t ht) k
  have range : ∀ t ∈ Icc 0 T, ∀ k, lo ≤ W t k ∧ W t k ≤ hi := by
    intro t ht k
    constructor
    · have := MZ.le_zero_of_deriv (a := 0) (b := T) (C := 0) (v := fun s => lo - W s k)
        (v' := fun s => -F s (W s) k) (fun s hs => (dk s hs k).const_sub lo)
        (by simp only [W0]; linarith [clo k])
        (fun s _ pos => by
          have low : W s k < lo := by linarith
          have e : cl (W s k) = lo := by
            simp only [hcl, min_eq_right (low.le.trans lohi), max_eq_left low.le]
          have z : F s (W s) k = 0 := by
            simp only [hF, neg_eq_zero]
            refine sum_eq_zero fun l _ => ?_
            have : r (W s k) (W s l) = 0 := by
              simp only [hr, e]
              exact max_eq_right (by linarith [(clr (W s l)).1])
            rw [this]; norm_num
          rw [z]; simp) t ht
      linarith
    · have := MZ.ge_init (S := T) (y := fun s => -W s k) (y' := fun s => -F s (W s) k)
        (fun s hs => (dk s hs k).neg) (fun s _ => by
          simp only [hF, neg_neg]
          exact sum_nonneg fun l _ => by positivity) 0 ⟨le_rfl, T0⟩ t ht ht.1
      simp only [W0] at this
      linarith [chi k]
  have Wc : ContinuousOn W (Icc 0 T) := fun t ht => (Wd t ht).continuousWithinAt
  set We : ℝ → Fin (m+1) → ℝ := IccExtend T0 ((Icc 0 T).restrict W) with hWe
  have Wec : Continuous We := Wc.restrict.Icc_extend'
  have We_eq : ∀ t ∈ Icc 0 T, We t = W t := fun t ht => IccExtend_of_mem T0 _ ht
  have We_range : ∀ t k, lo ≤ We t k ∧ We t k ≤ hi := fun t k => by
    have h := range _ (projIcc 0 T T0 t).2 k
    exact h
  set al : Fin (m+1) → Fin (m+1) → ℝ → ℝ := fun k l s => max (We (T-s) k - We (T-s) l) 0 with hal
  have flip : ∀ s ∈ Icc 0 T, T - s ∈ Icc 0 T := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨fun s => W (T-s), al, D, ⟨?_, fun k l t => le_max_right _ _, fun k l t => ?_, fun k t => ?_⟩,
    fun k => by simp only [sub_self, W0], fun s hs k l => by simp only [hal, We_eq _ (flip s hs)],
    fun s hs k => ?_⟩
  · intro k l
    have cs : Continuous (fun s => We (T-s)) := Wec.comp (continuous_const.sub continuous_id)
    exact (((continuous_apply k).comp cs).sub ((continuous_apply l).comp cs)).max continuous_const
  · refine max_le ?_ D0
    rw [hD]; linarith [(We_range (T-t) k).2, (We_range (T-t) l).1]
  · simp [hal]
  · have d := dk _ (flip s hs) k
    have inner : HasDerivWithinAt (fun s : ℝ => T - s) (-1) (Icc 0 T) s :=
      ((hasDerivAt_id s).const_sub T).hasDerivWithinAt
    refine (d.comp s inner (fun u hu => flip u hu)).congr_deriv ?_
    have e : F (T-s) (W (T-s)) k = -(∑ l, (al k l s)^2/2) := by
      simp only [hF]
      congr 1
      refine sum_congr rfl fun l _ => ?_
      have ek : cl (W (T-s) k) = W (T-s) k := by
        have h := range _ (flip s hs) k
        simp only [hcl, min_eq_right h.2, max_eq_right h.1]
      have el : cl (W (T-s) l) = W (T-s) l := by
        have h := range _ (flip s hs) l
        simp only [hcl, min_eq_right h.2, max_eq_right h.1]
      simp only [hr, hal, ek, el, We_eq _ (flip s hs)]
    rw [e]; ring

section verify
variable {T R Bd : ℝ} {mu0 : Fin (m+1) → ℝ} {w al : Fin (m+1) → Fin (m+1) → ℝ → ℝ}
  {V : ℝ → Fin (m+1) → ℝ} {c : Fin (m+1) → ℝ}

lemma rates_top (Ra : Rates al Bd) (T : ℝ) (k l : Fin (m+1)) : MemLp (al k l) ∞ (Pm T) := by
  refine memLp_top_of_bound (Ra.cont k l).aestronglyMeasurable Bd (Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Ra.nonneg _ _ _)]; exact Ra.le _ _ _

/-- the identity behind the verification argument -/
lemma verify (T0 : 0 ≤ T) (h : ∀ k l, MemLp (w k l) 2 (Pm T)) (Ra : Rates al Bd) (VT : ∀ k, V T k = c k)
    (alv : ∀ s ∈ Icc 0 T, ∀ k l, al k l s = max (V s k - V s l) 0)
    (Vd : ∀ s ∈ Icc 0 T, ∀ k, HasDerivWithinAt (fun s => V s k) (∑ l, (al k l s)^2/2) (Icc 0 T) s) :
    IntervalIntegrable (fun s => ∑ k, ∑ l, w k l s * (al k l s - (V s k - V s l))) volume 0 T ∧
    (∑ k, c k * mass mu0 w T k) - (∑ k, mu0 k * V 0 k)
      = -(dual T mu0 w al) + ∫ s in (0:ℝ)..T, ∑ k, ∑ l, w k l s * (al k l s - (V s k - V s l)) := by
  have uI : uIcc (0:ℝ) T = Icc 0 T := Set.uIcc_of_le T0
  have Vc : ∀ k, ContinuousOn (fun s => V s k) (uIcc 0 T) := fun k => by
    rw [uI]; exact fun t ht => (Vd t ht k).continuousWithinAt
  have fin : ∀ (f : Fin (m+1) → ℝ → ℝ), (∀ k, IntervalIntegrable (f k) volume 0 T) →
      IntervalIntegrable (fun s => ∑ k, f k s) volume 0 T := fun f hf => by
    have := IntervalIntegrable.sum (μ := volume) (a := (0:ℝ)) (b := T) univ (f := f) fun k _ => hf k
    have e : (∑ k, f k) = fun s => ∑ k, f k s := by funext s; rw [Finset.sum_apply]
    rwa [e] at this
  have aT := rates_top Ra T
  have Qi : IntervalIntegrable (fun s => ∑ k, ∑ l, w k l s * (al k l s - (V s k - V s l))) volume 0 T := by
    refine fin _ fun k => fin _ fun l => ?_
    exact (wint T0 h k l).mul_continuousOn
      ((Ra.cont k l).continuousOn.sub ((Vc k).sub (Vc l)))
  refine ⟨Qi, ?_⟩
  have one : ∀ k, c k * mass mu0 w T k - mu0 k * V 0 k = ∫ s in (0:ℝ)..T,
      ((∑ l, (w l k s - w k l s)) * V s k + mass mu0 w s k * ∑ l, (al k l s)^2/2) := by
    intro k
    have gc : ContinuousOn (fun s => ∑ l, (al k l s)^2/2) (Icc 0 T) :=
      (continuous_finsetSum _ fun l _ => ((Ra.cont k l).pow 2).div_const 2).continuousOn
    have := ibp (f0 := mu0 k) T0 (flint T0 h k) (g := fun s => V s k) (fun t ht => Vd t ht k) gc
    rw [← VT k]
    unfold mass
    rw [mul_comm]
    exact this
  have ii : ∀ k, IntervalIntegrable (fun s => (∑ l, (w l k s - w k l s)) * V s k
      + mass mu0 w s k * ∑ l, (al k l s)^2/2) volume 0 T := fun k => by
    refine ((flint T0 h k).mul_continuousOn (Vc k)).add (ContinuousOn.intervalIntegrable ?_)
    rw [uI]
    exact (mass_cont T0 h k).mul
      (continuous_finsetSum _ fun l _ => ((Ra.cont k l).pow 2).div_const 2).continuousOn
  have di : IntervalIntegrable (fun s => ∑ k, ∑ l, (al k l s * w k l s - mass mu0 w s k * (al k l s)^2/2))
      volume 0 T :=
    fin _ fun k => fin _ fun l => (dual_int (mu0 := mu0) T0 h aT k l).1.sub ((dual_int (mu0 := mu0) T0 h aT k l).2.div_const 2)
  rw [← sum_sub_distrib, sum_congr rfl (fun k _ => one k), ← intervalIntegral.integral_finsetSum fun k _ => ii k]
  unfold dual
  have di' : IntervalIntegrable (fun s => -(∑ k, ∑ l, (al k l s * w k l s - mass mu0 w s k * (al k l s)^2/2)))
      volume 0 T := di.neg
  rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_add di' Qi]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have swap : (∑ k, (∑ l, (w l k s - w k l s)) * V s k) = ∑ k, ∑ l, w k l s * (V s l - V s k) := by
    simp only [sum_mul, sub_mul, sum_sub_distrib, mul_sub]
    congr 1
    rw [sum_comm]
  show ∑ k, ((∑ l, (w l k s - w k l s)) * V s k + mass mu0 w s k * ∑ l, (al k l s)^2/2)
      = -(∑ k, ∑ l, (al k l s * w k l s - mass mu0 w s k * (al k l s)^2/2))
        + ∑ k, ∑ l, w k l s * (al k l s - (V s k - V s l))
  rw [sum_add_distrib, swap, ← sum_neg_distrib]
  simp only [mul_sum]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun l _ => by ring

end verify

section min
variable {A T : ℝ} {g : ℝ → ℝ} {ψ : (Fin (m+1) → ℝ) → ℝ} {mu0 : Fin (m+1) → ℝ}
  (B : GBase A g) (A1 : 10000 ≤ A) (P : Pot ψ)
include B A1 P

omit B A1 P in
lemma flux_mix (T0 : 0 ≤ T) {w w' : Fin (m+1) → Fin (m+1) → ℝ → ℝ} {R R' th : ℝ}
    (h : Flux T mu0 w R) (h' : Flux T mu0 w' R') (t0 : 0 ≤ th) (t1 : th ≤ 1) :
    Flux T mu0 (fun k l s => (1-th) * w k l s + th * w' k l s) ((1-th)*R + th*R') ∧
    ∀ t ∈ Icc 0 T, ∀ k, mass mu0 (fun k l s => (1-th) * w k l s + th * w' k l s) t k
      = (1-th) * mass mu0 w t k + th * mass mu0 w' t k := by
  have s0 : 0 ≤ 1 - th := by linarith
  have mem : ∀ k l, MemLp (fun s => (1-th) * w k l s + th * w' k l s) 2 (Pm T) := fun k l =>
    ((h.mem k l).const_mul (1-th)).add ((h'.mem k l).const_mul th)
  have ms : ∀ t ∈ Icc 0 T, ∀ k, mass mu0 (fun k l s => (1-th) * w k l s + th * w' k l s) t k
      = (1-th) * mass mu0 w t k + th * mass mu0 w' t k := by
    intro t ht k
    have sub : uIcc (0:ℝ) t ⊆ uIcc 0 T := by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le T0]; exact Icc_subset_Icc le_rfl ht.2
    have i1 := (flint T0 h.mem k).mono_set sub
    have i2 := (flint T0 h'.mem k).mono_set sub
    have e : (∫ s in (0:ℝ)..t, ∑ l, (((1-th) * w l k s + th * w' l k s) - ((1-th) * w k l s + th * w' k l s)))
        = (1-th) * (∫ s in (0:ℝ)..t, ∑ l, (w l k s - w k l s))
          + th * (∫ s in (0:ℝ)..t, ∑ l, (w' l k s - w' k l s)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _)]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun l _ => by ring
    unfold mass
    rw [e]; ring
  refine ⟨⟨mem, fun k l => ?_, fun t ht k => ?_, fun a ha => ?_⟩, ms⟩
  · filter_upwards [h.pos k l, h'.pos k l] with s p p'
    exact add_nonneg (mul_nonneg s0 p) (mul_nonneg t0 p')
  · rw [ms t ht k]; exact add_nonneg (mul_nonneg s0 (h.mass0 t ht k)) (mul_nonneg t0 (h'.mass0 t ht k))
  · have e : dual T mu0 (fun k l s => (1-th) * w k l s + th * w' k l s) a
        = (1-th) * dual T mu0 w a + th * dual T mu0 w' a := by
      rw [dual_split T0 mem ha, dual_split T0 h.mem ha, dual_split T0 h'.mem ha, mul_sum, mul_sum,
        ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun l _ => ?_
      have e1 : (∫ s in (0:ℝ)..T, a k l s * ((1-th) * w k l s + th * w' k l s))
          = (1-th) * (∫ s in (0:ℝ)..T, a k l s * w k l s) + th * (∫ s in (0:ℝ)..T, a k l s * w' k l s) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add ((dual_int (mu0 := mu0) T0 h.mem ha k l).1.const_mul _)
            ((dual_int (mu0 := mu0) T0 h'.mem ha k l).1.const_mul _)]
        exact intervalIntegral.integral_congr fun s _ => by ring
      have e2 : (∫ s in (0:ℝ)..T, mass mu0 (fun k l s => (1-th) * w k l s + th * w' k l s) s k * (a k l s)^2)
          = (1-th) * (∫ s in (0:ℝ)..T, mass mu0 w s k * (a k l s)^2)
            + th * (∫ s in (0:ℝ)..T, mass mu0 w' s k * (a k l s)^2) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add ((dual_int (mu0 := mu0) T0 h.mem ha k l).2.const_mul _)
            ((dual_int (mu0 := mu0) T0 h'.mem ha k l).2.const_mul _)]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le T0] at hs
        simp only [ms s hs k]; ring
      rw [e1, e2]; ring
    rw [e]
    exact add_le_add (mul_le_mul_of_nonneg_left (h.bound a ha) s0) (mul_le_mul_of_nonneg_left (h'.bound a ha) t0)

/-- **Existence of a minimiser**, every initial distribution and every horizon; it has continuous bounded rates. -/
theorem exists_min (T0 : 0 ≤ T) (p0 : ∀ i, 0 ≤ mu0 i) (s0 : ∑ i, mu0 i = 1) :
    ∃ al Bd mu, Rates al Bd ∧ Flow al T mu0 mu ∧ AdmD T mu0 mu (fun t i j => al i j t) ∧
      IsLeast (costsO g ψ T mu0) (runD T mu (fun t i j => al i j t) + Phi g ψ (mu T)) := by
  have TT : T ∈ Icc 0 T := ⟨T0, le_rfl⟩
  have uI : uIcc (0:ℝ) T = Icc 0 T := Set.uIcc_of_le T0
  obtain ⟨w, R, F, mn⟩ := flux_min B A1 P T0 p0 s0
  set nu := mass mu0 w T with hnu
  have nuS : nu ∈ stdSimplex ℝ (Fin (m+1)) := mass_simplex T0 s0 F TT
  set cv : Fin (m+1) → ℝ := fun k => (if k = 0 then g (nu 0) else 0) + fderiv ℝ ψ nu (Pi.single k 1) with hcv
  obtain ⟨V, al, Bd, Ra, VT, alv, Vd⟩ := hj cv T0
  obtain ⟨eta, Fl⟩ := flow_exists Ra T0 p0
  have adm := flow_adm Ra T0 s0 Fl
  obtain ⟨wf, Ff, mf, wfe⟩ := adm_flux T0 adm
  set Rf := runD T eta (fun t i j => al i j t) with hRf
  set etaT := eta T with hetaT
  have mfT : mass mu0 wf T = etaT := mf T TT
  have aT := rates_top Ra T
  set L := ∑ k, mu0 k * V 0 k with hL
  have wfv : ∀ k l s, wf k l s = eta s k * al k l s := fun k l s => by
    rw [wfe]; split
    · rename_i e; subst e; rw [Ra.diag, mul_zero]
    · rfl
  -- the feedback flow attains the linear value
  have dual_fb : dual T mu0 wf al = Rf := by
    rw [hRf]; unfold dual runD
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uI] at hs
    show ∑ k, ∑ l, (al k l s * wf k l s - mass mu0 wf s k * (al k l s)^2/2)
      = (∑ i, eta s i * ∑ j ∈ univ.erase i, (al i j s)^2)/2
    rw [sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_erase univ (by rw [Ra.diag]; norm_num), mul_sum, sum_div]
    refine sum_congr rfl fun l _ => ?_
    rw [wfv, mf s hs]; ring
  have Q_fb : (∫ s in (0:ℝ)..T, ∑ k, ∑ l, wf k l s * (al k l s - (V s k - V s l))) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun s hs => ?_).trans (by simp)
    rw [uI] at hs
    refine sum_eq_zero fun k _ => sum_eq_zero fun l _ => ?_
    rw [wfv, alv s hs]
    rcases le_total (V s k - V s l) 0 with h | h
    · rw [max_eq_right h]; ring
    · rw [max_eq_left h]; ring
  have val_fb : (∑ k, cv k * etaT k) - L = -Rf := by
    have h := (verify (mu0 := mu0) T0 Ff.mem Ra VT alv Vd).2
    rw [Q_fb, dual_fb, add_zero] at h
    simp only [mfT] at h
    exact h
  -- first order condition of the minimiser against the feedback flow
  have first : R - Rf ≤ (∑ k, cv k * etaT k) - (∑ k, cv k * nu k) := by
    set d : Fin (m+1) → ℝ := etaT - nu with hd
    have etaS : etaT ∈ stdSimplex ℝ (Fin (m+1)) := adm.simplex T TT
    have der : HasDerivAt (fun th : ℝ => ψ (nu + th • d)) (fderiv ℝ ψ nu d) 0 := by
      have h1 : HasDerivAt (fun th : ℝ => nu + th • d) d 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).smul_const d).const_add nu
      have h2 : HasFDerivAt ψ (fderiv ℝ ψ nu) (nu + (0:ℝ) • d) := by
        rw [zero_smul, add_zero]
        exact ((P.smooth.differentiable (by norm_num)) nu).hasFDerivAt
      exact h2.comp_hasDerivAt 0 h1
    have lin : fderiv ℝ ψ nu d = ∑ k, d k * fderiv ℝ ψ nu (Pi.single k 1) := by
      conv_lhs => rw [pi_eq_sum_univ' d]
      rw [map_sum]
      exact sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
    have le1 : ∀ i, nu i ≤ 1 ∧ etaT i ≤ 1 := fun i => by
      constructor
      · rw [← nuS.2]; exact single_le_sum (fun j _ => nuS.1 j) (mem_univ i)
      · rw [← etaS.2]; exact single_le_sum (fun j _ => etaS.1 j) (mem_univ i)
    have ev : ∀ th ∈ Ioc (0:ℝ) 1, R - Rf - g (nu 0) * d 0 ≤ slope (fun th : ℝ => ψ (nu + th • d)) 0 th := by
      intro th ht
      obtain ⟨Fm, mm⟩ := flux_mix T0 F Ff ht.1.le ht.2
      have mmT : mass mu0 (fun k l s => (1-th) * w k l s + th * wf k l s) T = nu + th • d := by
        funext k
        rw [mm T TT k, mfT]
        simp only [hd, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← hnu]; ring
      have h := mn _ _ Fm
      rw [mmT] at h
      have b0 : (nu + th • d) 0 = (1-th) * nu 0 + th * etaT 0 := by
        simp only [hd, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      have bI : (nu + th • d) 0 ∈ Icc (0:ℝ) 1 := by
        rw [b0]
        refine (convex_Icc (0:ℝ) 1) ⟨nuS.1 0, (le1 0).1⟩ ⟨etaS.1 0, (le1 0).2⟩ (sub_nonneg.2 ht.2) ht.1.le (sub_add_cancel 1 th)
      have conc := Gpot_conc B A1 ⟨nuS.1 0, (le1 0).1⟩ bI
      have e0 : (nu + th • d) 0 - nu 0 = th * d 0 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [e0] at conc
      unfold Phi at h
      rw [slope_def_field]
      simp only [zero_smul, add_zero, sub_zero]
      rw [le_div_iff₀ ht.1]
      nlinarith
    have lim := der.tendsto_slope.mono_left (nhdsWithin_mono (0:ℝ) (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun x hx => ne_of_gt hx))
    have := ge_of_tendsto lim (show ∀ᶠ th in 𝓝[Ioi (0:ℝ)] 0,
        R - Rf - g (nu 0) * d 0 ≤ slope (fun th : ℝ => ψ (nu + th • d)) 0 th from by
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with th ht using ev th ht)
    rw [lin] at this
    have e : (∑ k, cv k * etaT k) - (∑ k, cv k * nu k)
        = g (nu 0) * d 0 + ∑ k, d k * fderiv ℝ ψ nu (Pi.single k 1) := by
      have e1 : g (nu 0) * d 0 = ∑ k : Fin (m+1), (if k = 0 then g (nu 0) else 0) * d k := by
        rw [Fintype.sum_eq_single (0 : Fin (m+1)) (fun k hk => by rw [if_neg hk, zero_mul]), if_pos rfl]
      rw [e1, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      simp only [hcv, hd, Pi.sub_apply]; ring
    rw [e]; linarith
  -- so the minimiser has no defect and attains its dual cost at these rates
  obtain ⟨Qi, val⟩ := verify (mu0 := mu0) T0 F.mem Ra VT alv Vd
  have Q0 : 0 ≤ ∫ s in (0:ℝ)..T, ∑ k, ∑ l, w k l s * (al k l s - (V s k - V s l)) := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict T0 ?_
    have all : ∀ᵐ s ∂(Pm T), ∀ k l, 0 ≤ w k l s := by
      rw [ae_all_iff]; intro k; rw [ae_all_iff]; exact F.pos k
    have all' : ∀ᵐ s ∂(volume.restrict (Icc (0:ℝ) T)), ∀ k l, 0 ≤ w k l s := by
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]; exact all
    have mI : ∀ᵐ s ∂(volume.restrict (Icc (0:ℝ) T)), s ∈ Icc (0:ℝ) T := ae_restrict_mem measurableSet_Icc
    filter_upwards [all', mI] with s hs hm
    refine sum_nonneg fun k _ => sum_nonneg fun l _ => mul_nonneg (hs k l) ?_
    rw [alv s hm]
    linarith [le_max_left (V s k - V s l) 0]
  have dualR : dual T mu0 w al = R := by
    have := F.bound al aT
    have e : (∑ k, cv k * mass mu0 w T k) = ∑ k, cv k * nu k := rfl
    rw [e] at val
    change (∑ k, cv k * nu k) - L = _ at val
    linarith
  -- perturbing the rates in the dual cost
  have zero : ∀ k l, ∀ᵐ s ∂(Pm T), w k l s - mass mu0 w s k * al k l s = 0 := by
    intro k l
    have mm : MemLp (fun s => mass mu0 w s k * al k l s) 2 (Pm T) := by
      refine MemLp.of_bound ?_ Bd ?_
      · exact ((((mass_cont T0 F.mem k).mul (Ra.cont k l).continuousOn).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self).1
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have sI := Ioc_subset_Icc_self hs
        have m1 : mass mu0 w s k ≤ 1 := by
          rw [← (mass_simplex T0 s0 F sI).2]
          exact single_le_sum (f := mass mu0 w s) (fun j _ => F.mass0 s sI j) (mem_univ k)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (F.mass0 s sI k),
          abs_of_nonneg (Ra.nonneg _ _ _)]
        exact (mul_le_of_le_one_left (Ra.nonneg _ _ _) m1).trans (Ra.le _ _ _)
    have int : Integrable (fun s => w k l s - mass mu0 w s k * al k l s) (Pm T) :=
      ((F.mem k l).sub mm).integrable (by norm_num)
    refine int.ae_eq_zero_of_forall_setIntegral_eq_zero fun E hE _ => ?_
    set chi : ℝ → ℝ := E.indicator (fun _ => 1) with hchi
    have chiL : MemLp chi ∞ (Pm T) := (memLp_top_const (1:ℝ)).indicator hE.nullMeasurableSet
    set b : ℝ → Fin (m+1) → Fin (m+1) → ℝ → ℝ := fun e i j s => al i j s + e * (if i = k ∧ j = l then chi s else 0) with hb
    have bL : ∀ e i j, MemLp (b e i j) ∞ (Pm T) := by
      intro e i j
      refine (aT i j).add (MemLp.const_mul ?_ e)
      by_cases c : i = k ∧ j = l
      · simp only [if_pos c]; exact chiL
      · simp only [if_neg c]; exact memLp_const 0
    set X := ∫ s in (0:ℝ)..T, chi s * (w k l s - mass mu0 w s k * al k l s) with hX
    set Y := ∫ s in (0:ℝ)..T, mass mu0 w s k * (chi s)^2 with hY
    have chiF : ∀ (i j : Fin (m+1)), MemLp chi ∞ (Pm T) := fun _ _ => chiL
    have I1 := (dual_int (mu0 := mu0) (a := fun _ _ => chi) T0 F.mem chiF k l)
    have I2 := (dual_int (mu0 := mu0) T0 F.mem aT k l)
    have I3 : IntervalIntegrable (fun s => mass mu0 w s k * (chi s * al k l s)) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T0]
      have h := (chiL.mul (aT k l) (r := ∞))
      have m1 : Integrable (fun s => mass mu0 w s k) (Pm T) :=
        ((mass_cont T0 F.mem k).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      have h2 : MemLp (fun s => chi s * al k l s) ∞ (Pm T) := by
        refine h.ae_eq (Eventually.of_forall fun s => ?_)
        simp [mul_comm]
      exact m1.mul_of_top_left h2
    have XY : ∀ e : ℝ, e * X - e^2 * Y/2 ≤ 0 := by
      intro e
      have expand : dual T mu0 w (b e) = dual T mu0 w al + (e * X - e^2 * Y/2) := by
        have pt : ∀ s, (∑ i, ∑ j, (b e i j s * w i j s - mass mu0 w s i * (b e i j s)^2/2))
            = (∑ i, ∑ j, (al i j s * w i j s - mass mu0 w s i * (al i j s)^2/2))
              + (e * (chi s * w k l s - mass mu0 w s k * (chi s * al k l s))
                - e^2 * (mass mu0 w s k * (chi s)^2)/2) := by
          intro s
          have one : ∀ i j : Fin (m+1), b e i j s * w i j s - mass mu0 w s i * (b e i j s)^2/2
              = (al i j s * w i j s - mass mu0 w s i * (al i j s)^2/2)
                + (if i = k then (if j = l then e * (chi s * w k l s - mass mu0 w s k * (chi s * al k l s))
                    - e^2 * (mass mu0 w s k * (chi s)^2)/2 else 0) else 0) := by
            intro i j
            by_cases ik : i = k
            · by_cases jl : j = l
              · subst ik; subst jl; simp only [hb, and_self, if_true]; ring
              · simp only [hb, if_neg (show ¬(i = k ∧ j = l) from fun h => jl h.2), if_pos ik, if_neg jl]; ring
            · simp only [hb, if_neg (show ¬(i = k ∧ j = l) from fun h => ik h.1), if_neg ik]; ring
          simp only [one, sum_add_distrib]
          congr 1
          rw [Fintype.sum_eq_single k (fun i hi => sum_eq_zero fun j _ => if_neg hi),
            Fintype.sum_eq_single l (fun j hj => by rw [if_pos rfl, if_neg hj]), if_pos rfl, if_pos rfl]
        have i0 : IntervalIntegrable (fun s => ∑ i, ∑ j, (al i j s * w i j s - mass mu0 w s i * (al i j s)^2/2))
            volume 0 T := by
          have : IntervalIntegrable (∑ i, ∑ j, fun s => al i j s * w i j s - mass mu0 w s i * (al i j s)^2/2)
              volume 0 T :=
            IntervalIntegrable.sum _ fun i _ => IntervalIntegrable.sum _ fun j _ =>
              (dual_int (mu0 := mu0) T0 F.mem aT i j).1.sub ((dual_int (mu0 := mu0) T0 F.mem aT i j).2.div_const 2)
          refine this.congr fun s _ => ?_
          simp only [Finset.sum_apply]
        have j1 := (I1.1.sub I3).const_mul e
        have j2 := (I1.2.const_mul (e^2)).div_const 2
        have eX : (∫ s in (0:ℝ)..T, (chi s * w k l s - mass mu0 w s k * (chi s * al k l s))) = X := by
          rw [hX]; exact intervalIntegral.integral_congr fun s _ => by ring
        unfold dual
        simp only [pt]
        rw [intervalIntegral.integral_add i0 (j1.sub j2), intervalIntegral.integral_sub j1 j2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
          intervalIntegral.integral_const_mul, eX]
      have := F.bound (b e) (bL e)
      rw [expand, dualR] at this
      linarith
    have Y0 : 0 ≤ Y := by
      refine intervalIntegral.integral_nonneg T0 fun s hs => mul_nonneg (F.mass0 s hs k) (sq_nonneg _)
    have X0 : X = 0 := by
      by_contra ne
      have key := XY (X/(Y+1))
      have pos : 0 < X^2 := by positivity
      have e : X/(Y+1) * X - (X/(Y+1))^2 * Y/2 = X^2 * (Y+2) / (2*(Y+1)^2) := by
        field_simp; ring
      rw [e] at key
      have : 0 < X^2 * (Y+2) / (2*(Y+1)^2) := by
        have : 0 < Y + 2 := by linarith
        have : 0 < Y + 1 := by linarith
        positivity
      linarith
    have eX : X = ∫ s in E, (w k l s - mass mu0 w s k * al k l s) ∂(Pm T) := by
      rw [hX, intervalIntegral.integral_of_le T0, ← integral_indicator hE]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      by_cases h : s ∈ E
      · simp [hchi, h]
      · simp [hchi, h]
    rw [← eX]; exact X0
  -- hence the mass of the minimiser solves the forward equation with these rates
  have flm : Flow al T mu0 (mass mu0 w) := by
    have mc := mass_cont (mu0 := mu0) T0 F.mem
    have gc : ∀ k, ContinuousOn (fun s => fwdF al s (mass mu0 w s) k) (Icc 0 T) := fun k => by
      unfold fwdF
      exact continuousOn_finsetSum _ fun l _ =>
        ((mc l).mul (Ra.cont l k).continuousOn).sub ((mc k).mul (Ra.cont k l).continuousOn)
    have all : ∀ᵐ s ∂(Pm T), ∀ i j, w i j s - mass mu0 w s i * al i j s = 0 := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact zero i
    have all2 := (ae_restrict_iff' measurableSet_Ioc).1 all
    have eq : ∀ t ∈ Icc 0 T, ∀ k, mass mu0 w t k = mu0 k + ∫ s in (0:ℝ)..t, fwdF al s (mass mu0 w s) k := by
      intro t ht k
      conv_lhs => unfold mass
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [all2] with s hs hm
      rw [uIoc_of_le ht.1] at hm
      have h := hs ⟨hm.1, hm.2.trans ht.2⟩
      refine sum_congr rfl fun l _ => ?_
      rw [sub_eq_zero.1 (h l k), sub_eq_zero.1 (h k l)]
    refine ⟨fun t ht k => ?_, fun k => by simp [mass], F.mass0⟩
    have gi : IntervalIntegrable (fun s => fwdF al s (mass mu0 w s) k) volume 0 T :=
      ContinuousOn.intervalIntegrable (by rw [uI]; exact gc k)
    have d : HasDerivWithinAt (fun u => ∫ s in (0:ℝ)..u, fwdF al s (mass mu0 w s) k)
        (fwdF al t (mass mu0 w t) k) (Icc 0 T) t := by
      have : Fact (t ∈ Icc (0:ℝ) T) := ⟨ht⟩
      refine intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 T) (t := Icc 0 T) ?_ ?_ (gc k t ht)
      · exact gi.mono_set (by rw [Set.uIcc_of_le ht.1, uI]; exact Icc_subset_Icc le_rfl ht.2)
      · exact (gc k).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
    exact (d.const_add (mu0 k)).congr (fun u hu => eq u hu k) (eq t ht k)
  have same : ∀ t ∈ Icc 0 T, mass mu0 w t = eta t := flow_unique Ra flm Fl
  have nueta : nu = etaT := same T TT
  have RRf : R = Rf := by
    rw [← dualR, ← dual_fb]
    unfold dual
    refine intervalIntegral.integral_congr_ae ?_
    have all : ∀ᵐ s ∂(Pm T), ∀ i j, w i j s - mass mu0 w s i * al i j s = 0 := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact zero i
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 all] with s hs hm
    rw [uIoc_of_le T0] at hm
    have h := hs hm
    have sI := Ioc_subset_Icc_self hm
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sub_eq_zero.1 (h i j), wfv, mf s sI, same s sI]
  refine ⟨al, Bd, eta, Ra, Fl, adm, ⟨eta, _, adm, rfl⟩, fun c hc => ?_⟩
  obtain ⟨mu', al', h', rfl⟩ := hc
  obtain ⟨w', F', m', _⟩ := adm_flux T0 h'
  have := mn w' _ F'
  rw [m' T TT] at this
  have e1 : Phi g ψ (eta T) = Phi g ψ nu := by rw [nueta]
  rw [e1, ← hRf, ← RRf]
  exact this

end min

/-! ## 7. O2 (d) and (e) -/

lemma runD_nonneg {T : ℝ} (T0 : 0 ≤ T) {mu0 : Fin (m+1) → ℝ} {mu al} (h : AdmD T mu0 mu al) :
    0 ≤ runD T mu al := by
  refine intervalIntegral.integral_nonneg T0 fun t ht => div_nonneg (sum_nonneg fun i _ => ?_) zero_le_two
  exact mul_nonneg ((h.simplex t ht).1 i) (sum_nonneg fun j _ => sq_nonneg _)

section ctrl
variable {A : ℝ} {g : ℝ → ℝ} {ψ : (Fin (m+1) → ℝ) → ℝ} {mu0 : Fin (m+1) → ℝ}
  (B : GBase A g) (A1 : 10000 ≤ A) (P : Pot ψ) (m0 : 0 < m)
include B A1 P m0

omit P in
/-- the least cost of the base problem is 2x/3 + k: a lower bound, sharp up to a share condition -/
lemma base_bounds {k : ℝ} (k1 : k ≤ 1/2) (high : ∀ y ∈ Icc (1/(2*A)) (1:ℝ), Gpot g y = y + k)
    (s0 : ∑ i, mu0 i = 1) (p0 : ∀ i, 0 ≤ mu0 i) (x1 : 1/2 ≤ mu0 0) :
    (∀ mu al, AdmD (1/(m:ℝ)) mu0 mu al →
        2*mu0 0/3 + k ≤ runD (1/(m:ℝ)) mu al + Gpot g (mu (1/(m:ℝ)) 0) ∧
        (runD (1/(m:ℝ)) mu al + Gpot g (mu (1/(m:ℝ)) 0) ≤ 2*mu0 0/3 + k + 1/100 →
          34/100 * mu0 0 ≤ mu (1/(m:ℝ)) 0)) ∧
      ∃ mu al, AdmD (1/(m:ℝ)) mu0 mu al ∧ runD (1/(m:ℝ)) mu al + Gpot g (mu (1/(m:ℝ)) 0) = 2*mu0 0/3 + k := by
  have mr : (0:ℝ) < m := by exact_mod_cast m0
  set T : ℝ := 1/(m:ℝ) with hT
  have T0 : 0 < T := by rw [hT]; positivity
  have mT : (m:ℝ)*T = 1 := by rw [hT]; field_simp
  have TT : T ∈ Icc 0 T := ⟨T0.le, le_rfl⟩
  set x := mu0 0 with hx
  have x2 : x ≤ 1 := by rw [← s0]; exact single_le_sum (fun i _ => p0 i) (mem_univ 0)
  set y0 := 1/(2*A) with hy0
  have yy : y0 ≤ 1/20000 := by
    rw [hy0]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have y00 : 0 < y0 := by rw [hy0]; exact div_pos one_pos (by linarith)
  set s := sqrt x with hs
  have ss : s^2 = x := sq_sqrt (by linarith)
  have s0' : 0 ≤ s := sqrt_nonneg _
  have s7 : 707/1000 ≤ s := by nlinarith
  have s1 : s ≤ 1 := by have := sqrt_le_sqrt x2; rwa [sqrt_one] at this
  refine ⟨fun mu al h => ?_, ?_⟩
  · set w := mu T 0 with hw
    have w0 : 0 ≤ w := (h.simplex T TT).1 0
    have w1 : w ≤ 1 := by
      rw [← (h.simplex T TT).2]; exact single_le_sum (f := mu T) (fun i _ => (h.simplex T TT).1 i) (mem_univ 0)
    have run0 := runD_nonneg T0.le h
    set R := runD T mu al with hR
    have xhigh : x ∈ Icc y0 1 := ⟨by linarith, x2⟩
    rcases le_or_gt x w with xw | wx
    · have := Gpot_mono B A1 ⟨by linarith, x2⟩ ⟨w0, w1⟩ xw
      rw [high x xhigh] at this
      exact ⟨by linarith, fun _ => by linarith⟩
    have run := run_ge m0 T0 p0 s0 h (by rw [← hw, ← hx]; exact wx.le)
    rw [← hw, ← hx, ← hs, mT, div_one, ← hR] at run
    set r := sqrt w with hr
    have rr : r^2 = w := sq_sqrt w0
    have r0 : 0 ≤ r := sqrt_nonneg _
    rcases le_or_gt y0 w with hi | lo
    · rw [high w ⟨hi, w1⟩]
      have key : R + (w + k) ≥ 2*x/3 + k + 3*(r - 2*s/3)^2 := by
        have e : w + 2*(s - r)^2 = 2*x/3 + 3*(r - 2*s/3)^2 := by rw [← rr, ← ss]; ring
        linarith
      refine ⟨by nlinarith [sq_nonneg (r - 2*s/3)], fun le => ?_⟩
      have q : (r - 2*s/3)^2 ≤ (578/10000)^2 := by nlinarith
      have q' := (abs_le_of_sq_le_sq' q (by norm_num)).1
      have lb : 5831/10000 * s ≤ r := by linarith
      have := mul_self_le_mul_self (by positivity : (0:ℝ) ≤ 5831/10000 * s) lb
      nlinarith
    · have rs : r ≤ 708/100000 := by
        have : r^2 ≤ (708/100000)^2 := by rw [rr]; linarith [show (1:ℝ)/20000 ≤ (708/100000)^2 by norm_num]
        exact (abs_le_of_sq_le_sq' this (by norm_num)).2
      have Gw := Gpot_nonneg B A1 (y := w) ⟨w0, w1⟩
      have q : s * r ≤ 708/100000 := (mul_le_of_le_one_left r0 s1).trans rs
      have low : 2*x - 4*(708/100000) ≤ R := by
        refine le_trans ?_ run
        have e : 2*(s - r)^2 = 2*x - 4*(s*r) + 2*r^2 := by rw [← ss]; ring
        rw [e]; linarith [sq_nonneg r]
      exact ⟨by linarith, fun le => by linarith⟩
  · have sg0 : 0 < 2*s/3 := by linarith
    obtain ⟨y, a, adm, cost, yT⟩ := path_run (T := 1) (x0 := x) (sg := 2*s/3) one_pos x2 (by linarith) sg0
      (by rw [← hs]; linarith)
    rw [← mT] at adm cost yT
    obtain ⟨mu, be, h, muT, run⟩ := upperD_run m0 T0 p0 s0 adm
    refine ⟨mu, be, h, ?_⟩
    have e1 : mu T 0 = 4*x/9 := by rw [muT, yT, ← ss]; ring
    have e2 : runD T mu be = 2*x/9 := by
      have c2 : (∫ s in (0:ℝ)..((m:ℝ)*T), (y s * (a s)^2)/2)
          = ∫ s in (0:ℝ)..((m:ℝ)*T), (y s * (a s)^2 + ((m:ℝ)*T - y s) * (0:ℝ)^2)/2 :=
        intervalIntegral.integral_congr fun s _ => by ring
      unfold runD; rw [run, c2, cost, ← hs, mT, div_one, ← ss]; ring
    rw [e1, e2, high (4*x/9) ⟨by linarith, by linarith⟩]; ring

omit m0 in
/-- the value is attained and is below the cost of every admissible flow -/
lemma uO_spec {T : ℝ} (T0 : 0 ≤ T) (p0 : ∀ i, 0 ≤ mu0 i) (s0 : ∑ i, mu0 i = 1) :
    (∃ mu al, AdmD T mu0 mu al ∧ uO g ψ T mu0 = runD T mu al + Phi g ψ (mu T)) ∧
    ∀ mu al, AdmD T mu0 mu al → uO g ψ T mu0 ≤ runD T mu al + Phi g ψ (mu T) := by
  obtain ⟨al, Bd, mu, _, _, adm, least⟩ := exists_min B A1 P T0 p0 s0
  have e : uO g ψ T mu0 = runD T mu (fun t i j => al i j t) + Phi g ψ (mu T) := least.csInf_eq
  exact ⟨⟨mu, _, adm, e⟩, fun mu' al' h => e ▸ least.2 ⟨mu', al', h, rfl⟩⟩

/-- **O2 (d)**: every minimising flow ends with share at least 0.34 x of state 0 -/
theorem share_ge (p0 : ∀ i, 0 ≤ mu0 i) (s0 : ∑ i, mu0 i = 1) (x1 : 1/2 ≤ mu0 0)
    {mu al} (h : AdmD (1/(m:ℝ)) mu0 mu al)
    (min : runD (1/(m:ℝ)) mu al + Phi g ψ (mu (1/(m:ℝ))) ≤ uO g ψ (1/(m:ℝ)) mu0) :
    34/100 * mu0 0 ≤ mu (1/(m:ℝ)) 0 := by
  have T0 : (0:ℝ) ≤ 1/(m:ℝ) := by positivity
  have TT : (1/(m:ℝ)) ∈ Icc (0:ℝ) (1/(m:ℝ)) := ⟨T0, le_rfl⟩
  obtain ⟨k, _, k1, high⟩ := Gpot_high B A1
  obtain ⟨low, mu1, al1, h1, e1⟩ := base_bounds B A1 m0 k1 high s0 p0 x1
  have le := min.trans ((uO_spec B A1 P T0 p0 s0).2 mu1 al1 h1)
  refine (low mu al h).2 ?_
  unfold Phi at le
  have o := osc P (h.simplex _ TT) (h1.simplex _ TT)
  linarith

/-- **O2 (e)**, the difference quotient -/
theorem quotient_lt (p0 : ∀ i, 0 ≤ mu0 i) (s0 : ∑ i, mu0 i = 1) (x1 : 55/100 ≤ mu0 0)
    {j : Fin (m+1)} (j0 : j ≠ 0) :
    (uO g ψ (1/(m:ℝ)) mu0
        - uO g ψ (1/(m:ℝ)) (mu0 - (1/20 : ℝ) • (Pi.single 0 1 - Pi.single j 1))) / (1/20) < 87/100 := by
  have T0 : (0:ℝ) ≤ 1/(m:ℝ) := by positivity
  have TT : (1/(m:ℝ)) ∈ Icc (0:ℝ) (1/(m:ℝ)) := ⟨T0, le_rfl⟩
  set mu' := mu0 - (1/20 : ℝ) • (Pi.single 0 1 - Pi.single j 1) with hmu'
  have m'0 : mu' 0 = mu0 0 - 1/20 := by
    simp [hmu', Pi.single_eq_of_ne (Ne.symm j0)]
  have p' : ∀ i, 0 ≤ mu' i := fun i => by
    by_cases i0 : i = 0
    · rw [i0, m'0]; linarith
    · simp only [hmu', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne i0]
      have : (0:ℝ) ≤ (Pi.single j (1:ℝ) : Fin (m+1) → ℝ) i := by
        rw [Pi.single_apply]; split <;> norm_num
      linarith [p0 i]
  have one : ∀ k : Fin (m+1), ∑ i, (Pi.single k (1:ℝ) : Fin (m+1) → ℝ) i = 1 := fun k => by simp
  have s' : ∑ i, mu' i = 1 := by
    simp only [hmu', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum, one, s0]
    ring
  obtain ⟨k, _, k1, high⟩ := Gpot_high B A1
  obtain ⟨_, mu1, al1, h1, e1⟩ := base_bounds B A1 m0 k1 high s0 p0 (by linarith)
  obtain ⟨low', _⟩ := base_bounds B A1 m0 k1 high s' p' (by rw [m'0]; linarith)
  have up := (uO_spec B A1 P T0 p0 s0).2 mu1 al1 h1
  obtain ⟨mu2, al2, h2, e2⟩ := (uO_spec B A1 P T0 p' s').1
  have low := (low' mu2 al2 h2).1
  rw [m'0] at low
  have o := osc P (h2.simplex _ TT) (h1.simplex _ TT)
  unfold Phi at up e2
  rw [div_lt_iff₀ (by norm_num)]
  linarith

/-- **O2 (e)**, the derivative: the right derivative of t ↦ u(mu - t (e_0 - e_j)) is -D with D < 0.9 -/
theorem deriv_lt (psi2 : ContDiff ℝ 2 ψ)
    (second : ∀ nu ∈ stdSimplex ℝ (Fin (m+1)), ∀ a ∈ stdSimplex ℝ (Fin (m+1)), ∀ b ∈ stdSimplex ℝ (Fin (m+1)),
      fderiv ℝ (fderiv ℝ ψ) nu (a - b) (a - b) ≤ 1)
    (p0 : ∀ i, 0 ≤ mu0 i) (s0 : ∑ i, mu0 i = 1) (x1 : 55/100 ≤ mu0 0) {j : Fin (m+1)} (j0 : j ≠ 0) {D : ℝ}
    (der : HasDerivWithinAt (fun t : ℝ => uO g ψ (1/(m:ℝ)) (mu0 - t • (Pi.single 0 1 - Pi.single j 1)))
      (-D) (Ici 0) 0) : D < 9/10 := by
  set T : ℝ := 1/(m:ℝ) with hT
  have T0 : (0:ℝ) ≤ T := by rw [hT]; positivity
  have TT : T ∈ Icc (0:ℝ) T := ⟨T0, le_rfl⟩
  set v : Fin (m+1) → ℝ := Pi.single 0 1 - Pi.single j 1 with hv
  set h : ℝ := 1/20 with hh
  have h0 : (0:ℝ) < h := by rw [hh]; norm_num
  have e0S : (Pi.single 0 1 : Fin (m+1) → ℝ) ∈ stdSimplex ℝ (Fin (m+1)) := single_mem_stdSimplex ℝ 0
  have ejS : (Pi.single j 1 : Fin (m+1) → ℝ) ∈ stdSimplex ℝ (Fin (m+1)) := single_mem_stdSimplex ℝ j
  -- the start mu0 - t v splits as base + (h - t) e0 + t ej
  set base : Fin (m+1) → ℝ := mu0 - h • Pi.single 0 1 with hbase
  have split : ∀ t : ℝ, mu0 - t • v = base + (h - t) • (Pi.single 0 1 : Fin (m+1) → ℝ) + t • Pi.single j 1 := by
    intro t
    funext i
    simp only [hv, hbase, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have base0 : ∀ i, 0 ≤ base i := by
    intro i
    simp only [hbase, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases i0 : i = 0
    · rw [i0, Pi.single_eq_same, hh]; linarith
    · rw [Pi.single_eq_of_ne i0, mul_zero, sub_zero]; exact p0 i
  have one : ∀ k : Fin (m+1), ∑ i, (Pi.single k (1:ℝ) : Fin (m+1) → ℝ) i = 1 := fun k => by simp
  have pt : ∀ t ∈ Icc (0:ℝ) h, (∀ i, 0 ≤ (mu0 - t • v) i) ∧ ∑ i, (mu0 - t • v) i = 1 := by
    intro t ht
    constructor
    · intro i
      rw [split]
      exact add_nonneg (add_nonneg (base0 i) (mul_nonneg (by linarith [ht.2]) (e0S.1 i)))
        (mul_nonneg ht.1 (ejS.1 i))
    · simp only [hv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum, one, s0]
      ring
  set u : ℝ → ℝ := fun t => uO g ψ T (mu0 - t • v) with hu
  set phi : ℝ → ℝ := fun t => u t - t^2/2 with hphi
  have conc : ConcaveOn ℝ (Icc 0 h) phi := by
    refine ⟨convex_Icc _ _, fun t1 h1 t2 h2 a b a0 b0 ab => ?_⟩
    set t0 := a • t1 + b • t2 with ht0
    have h00 : t0 ∈ Icc (0:ℝ) h := (convex_Icc (0:ℝ) h) h1 h2 a0 b0 ab
    obtain ⟨al, Bd, mus, Ra, Fl, adm, least⟩ := exists_min B A1 P T0 (pt t0 h00).1 (pt t0 h00).2
    obtain ⟨S, FS⟩ := flow_exists Ra T0 base0
    obtain ⟨E0, F0⟩ := flow_exists Ra T0 e0S.1
    obtain ⟨Ej, Fj⟩ := flow_exists Ra T0 ejS.1
    set mt : ℝ → ℝ → Fin (m+1) → ℝ := fun t s => S s + (h - t) • E0 s + t • Ej s with hmt
    have Ft : ∀ t ∈ Icc (0:ℝ) h, Flow al T (mu0 - t • v) (mt t) := by
      intro t ht
      refine ⟨fun s hs k => ?_, fun k => ?_, fun s hs k => ?_⟩
      · have d := ((FS.der s hs k).add ((F0.der s hs k).const_mul (h - t))).add ((Fj.der s hs k).const_mul t)
        have e : fwdF al s (mt t s) k = fwdF al s (S s) k + (h - t) * fwdF al s (E0 s) k
            + t * fwdF al s (Ej s) k := by
          unfold fwdF
          rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
          refine sum_congr rfl fun l _ => ?_
          simp only [hmt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [e]
        exact d
      · rw [split]
        simp only [hmt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, FS.init, F0.init, Fj.init]
      · exact add_nonneg (add_nonneg (FS.nonneg s hs k) (mul_nonneg (by linarith [ht.2]) (F0.nonneg s hs k)))
          (mul_nonneg ht.1 (Fj.nonneg s hs k))
    have At : ∀ t ∈ Icc (0:ℝ) h, AdmD T (mu0 - t • v) (mt t) (fun s i j => al i j s) := fun t ht =>
      flow_adm Ra T0 (pt t ht).2 (Ft t ht)
    set J : ℝ → ℝ := fun t => runD T (mt t) (fun s i j => al i j s) + Phi g ψ (mt t T) with hJ
    have le : ∀ t ∈ Icc (0:ℝ) h, u t ≤ J t := fun t ht =>
      (uO_spec B A1 P T0 (pt t ht).1 (pt t ht).2).2 _ _ (At t ht)
    have eq : u t0 = J t0 := by
      have e : u t0 = runD T mus (fun s i j => al i j s) + Phi g ψ (mus T) := least.csInf_eq
      have same := flow_unique Ra (Ft t0 h00) Fl
      rw [e, hJ]
      have r : runD T mus (fun s i j => al i j s) = runD T (mt t0) (fun s i j => al i j s) := by
        unfold runD
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le T0] at hs
        simp only [same s hs]
      show _ = runD T (mt t0) (fun s i j => al i j s) + Phi g ψ (mt t0 T)
      rw [r, same T TT]
    -- the running cost is affine in t
    set run : (ℝ → Fin (m+1) → ℝ) → ℝ → ℝ := fun nu s =>
      (∑ i, nu s i * ∑ k ∈ univ.erase i, (al i k s)^2)/2 with hrun
    have runi : ∀ (nu : ℝ → Fin (m+1) → ℝ) (nu0 : Fin (m+1) → ℝ), Flow al T nu0 nu →
        IntervalIntegrable (run nu) volume 0 T := by
      intro nu nu0 F
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le T0]
      exact (continuousOn_finsetSum _ fun i _ => (F.cont i).mul
        (continuous_finsetSum _ fun k _ => (Ra.cont i k).pow 2).continuousOn).div_const _
    have aff : ∀ t, runD T (mt t) (fun s i j => al i j s)
        = (∫ s in (0:ℝ)..T, run S s) + (h - t) * (∫ s in (0:ℝ)..T, run E0 s)
          + t * (∫ s in (0:ℝ)..T, run Ej s) := by
      intro t
      have i1 := runi S _ FS
      have i2 := (runi E0 _ F0).const_mul (h - t)
      have i3 := (runi Ej _ Fj).const_mul t
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_add (i1.add i2) i3]
      unfold runD
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [hrun]
      rw [mul_div_assoc', mul_div_assoc', ← add_div, ← add_div, mul_sum, mul_sum, ← sum_add_distrib,
        ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      simp only [hmt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    -- the end point is affine in t
    set Pe : Fin (m+1) → ℝ := S T + h • E0 T with hPe
    set w : Fin (m+1) → ℝ := E0 T - Ej T with hw
    have endt : ∀ t, mt t T = Pe - t • w := by
      intro t; funext i
      simp only [hmt, hPe, hw, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have endS : ∀ t ∈ Icc (0:ℝ) h, Pe - t • w ∈ stdSimplex ℝ (Fin (m+1)) := fun t ht => by
      rw [← endt]; exact (At t ht).simplex T TT
    have E0S : E0 T ∈ stdSimplex ℝ (Fin (m+1)) :=
      ⟨F0.nonneg T TT, (F0.sum TT).trans e0S.2⟩
    have EjS : Ej T ∈ stdSimplex ℝ (Fin (m+1)) :=
      ⟨Fj.nonneg T TT, (Fj.sum TT).trans ejS.2⟩
    -- G is concave along the segment
    have Gpart : a * Gpot g ((Pe - t1 • w) 0) + b * Gpot g ((Pe - t2 • w) 0) ≤ Gpot g ((Pe - t0 • w) 0) := by
      have mem : ∀ t ∈ Icc (0:ℝ) h, (Pe - t • w) 0 ∈ Icc (0:ℝ) 1 := fun t ht => by
        refine ⟨(endS t ht).1 0, ?_⟩
        rw [← (endS t ht).2]
        exact single_le_sum (f := Pe - t • w) (fun i _ => (endS t ht).1 i) (mem_univ 0)
      have c1 := Gpot_conc B A1 (mem t0 h00) (mem t1 h1)
      have c2 := Gpot_conc B A1 (mem t0 h00) (mem t2 h2)
      have m1 := mul_le_mul_of_nonneg_left c1 a0
      have m2 := mul_le_mul_of_nonneg_left c2 b0
      have z : a * ((Pe - t1 • w) 0 - (Pe - t0 • w) 0) + b * ((Pe - t2 • w) 0 - (Pe - t0 • w) 0) = 0 := by
        simp only [ht0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have : b = 1 - a := by linarith
        rw [this]; ring
      have zz : g ((Pe - t0 • w) 0) * (a * ((Pe - t1 • w) 0 - (Pe - t0 • w) 0)
          + b * ((Pe - t2 • w) 0 - (Pe - t0 • w) 0)) = 0 := by rw [z, mul_zero]
      have one : a * Gpot g ((Pe - t0 • w) 0) + b * Gpot g ((Pe - t0 • w) 0) = Gpot g ((Pe - t0 • w) 0) := by
        rw [← add_mul, ab, one_mul]
      linarith
    -- psi minus t^2/2 is concave along the segment
    have psipart : ConcaveOn ℝ (Icc 0 h) (fun t => ψ (Pe - t • w) - t^2/2) := by
      have d1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Pe - t • w) (-w) t := fun t => by
        simpa using ((hasDerivAt_id t).smul_const w).const_sub Pe
      have dpsi : ContDiff ℝ 1 (fderiv ℝ ψ) := psi2.fderiv_right (by norm_num)
      set f' : ℝ → ℝ := fun t => fderiv ℝ ψ (Pe - t • w) (-w) - t with hf'
      set f'' : ℝ → ℝ := fun t => fderiv ℝ (fderiv ℝ ψ) (Pe - t • w) (-w) (-w) - 1 with hf''
      have D1 : ∀ t : ℝ, HasDerivAt (fun t => ψ (Pe - t • w) - t^2/2) (f' t) t := fun t => by
        have a1 := ((psi2.differentiable (by norm_num)) (Pe - t • w)).hasFDerivAt.comp_hasDerivAt t (d1 t)
        have a2 : HasDerivAt (fun t : ℝ => t^2/2) t t := by
          simpa using ((hasDerivAt_pow 2 t).div_const 2)
        exact a1.sub a2
      have D2 : ∀ t : ℝ, HasDerivAt f' (f'' t) t := fun t => by
        have a1 := ((dpsi.differentiable (by norm_num)) (Pe - t • w)).hasFDerivAt.comp_hasDerivAt t (d1 t)
        have a2 := a1.clm_apply (hasDerivAt_const t (-w))
        simp only [map_zero, add_zero] at a2
        exact a2.sub (hasDerivAt_id t)
      refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := f') (f'' := f'') (convex_Icc _ _)
        (fun t _ => (D1 t).continuousAt.continuousWithinAt)
        (fun t _ => (D1 t).hasDerivWithinAt) (fun t _ => (D2 t).hasDerivWithinAt) fun t ht => ?_
      have tI := interior_subset ht
      have s := second _ (endS t tI) _ E0S _ EjS
      rw [← hw] at s
      simp only [hf'', map_neg, ContinuousLinearMap.neg_apply, neg_neg]
      linarith
    have ps := psipart.2 h1 h2 a0 b0 ab
    rw [← ht0] at ps
    simp only [smul_eq_mul] at ps ⊢
    have l1 := mul_le_mul_of_nonneg_left (le t1 h1) a0
    have l2 := mul_le_mul_of_nonneg_left (le t2 h2) b0
    have Jv : ∀ t, J t = (∫ s in (0:ℝ)..T, run S s) + (h - t) * (∫ s in (0:ℝ)..T, run E0 s)
        + t * (∫ s in (0:ℝ)..T, run Ej s) + (Gpot g ((Pe - t • w) 0) + ψ (Pe - t • w)) := fun t => by
      simp only [hJ, aff, endt, Phi]
    have e0 : u t0 = J t0 := eq
    rw [Jv] at l1 l2 e0
    have t0v : t0 = a * t1 + b * t2 := by simp only [ht0, smul_eq_mul]
    have bv : b = 1 - a := by linarith
    have lin : a * ((∫ s in (0:ℝ)..T, run S s) + (h - t1) * (∫ s in (0:ℝ)..T, run E0 s)
          + t1 * (∫ s in (0:ℝ)..T, run Ej s))
        + b * ((∫ s in (0:ℝ)..T, run S s) + (h - t2) * (∫ s in (0:ℝ)..T, run E0 s)
          + t2 * (∫ s in (0:ℝ)..T, run Ej s))
        = (∫ s in (0:ℝ)..T, run S s) + (h - t0) * (∫ s in (0:ℝ)..T, run E0 s)
          + t0 * (∫ s in (0:ℝ)..T, run Ej s) := by
      rw [t0v, bv]; ring
    simp only [hphi]
    rw [e0]
    linear_combination l1 + l2 + Gpart + ps + lin
  have dphi : HasDerivWithinAt phi (-D) (Ioi 0) 0 := by
    have a2 : HasDerivAt (fun t : ℝ => t^2/2) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0:ℝ)).div_const 2)
    have := (der.mono Ioi_subset_Ici_self).sub a2.hasDerivWithinAt
    rw [sub_zero] at this
    exact this
  have sl := conc.slope_le_of_hasDerivWithinAt_Ioi (x := 0) (y := h) ⟨le_rfl, h0.le⟩ ⟨h0.le, le_rfl⟩ h0 dphi
  have q := quotient_lt B A1 P m0 p0 s0 x1 j0
  rw [← hT, ← hv, ← hh] at q
  have u0v : u 0 = uO g ψ T mu0 := by simp [hu]
  have uh : u h = uO g ψ T (mu0 - h • v) := rfl
  rw [slope_def_field, sub_zero, le_neg, ← neg_div, le_div_iff₀ h0] at sl
  rw [← u0v, ← uh, div_lt_iff₀ h0] at q
  have e : phi h - phi 0 = u h - u 0 - h^2/2 := by simp only [hphi]; ring
  rw [e, hh] at sl
  rw [hh] at q
  linarith

end ctrl

/-! ## 8. The hypotheses are not empty -/

lemma pot_zero : Pot (fun _ : Fin (m+1) → ℝ => (0:ℝ)) :=
  ⟨contDiff_const, fun mu _ i => by simp [gmz]⟩

/-- a base cost exists for every A: linear between 1/(4A) and 1/(2A) -/
lemma gbase_exists {A : ℝ} (A1 : 1 ≤ A) :
    GBase A (fun y => max 1 (min A (A - (A-1) * (4*A*y - 1)))) := by
  have A0 : 0 < A := by linarith
  have c : 0 ≤ (A-1) * (4*A) := mul_nonneg (by linarith) (by linarith)
  have e : ∀ y : ℝ, A - (A-1) * (4*A*y - 1) = A + (A-1) - (A-1)*(4*A)*y := fun y => by ring
  refine ⟨fun a _ b _ ab => ?_, fun y hy => ?_, fun y hy => ?_, fun x _ y _ => ?_⟩
  · simp only [e]
    have := mul_le_mul_of_nonneg_left ab c
    exact max_le_max le_rfl (min_le_min le_rfl (by linarith))
  · have h : 4*A*y ≤ 1 := by
      have := (le_div_iff₀ (by positivity)).1 hy.2; linarith
    have : A ≤ A - (A-1) * (4*A*y - 1) := by
      have := mul_nonneg (show (0:ℝ) ≤ A-1 by linarith) (show 0 ≤ 1 - 4*A*y by linarith); linarith
    show max 1 (min A (A - (A-1) * (4*A*y - 1))) = A
    rw [min_eq_left this, max_eq_right A1]
  · have h : 2 ≤ 4*A*y := by
      have := (div_le_iff₀ (by positivity)).1 hy.1; linarith
    have : A - (A-1) * (4*A*y - 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (show 1 ≤ 4*A*y - 1 by linarith) (show (0:ℝ) ≤ A-1 by linarith); linarith
    exact max_eq_left ((min_le_right _ _).trans this)
  · have k : ∀ a b : ℝ, |max 1 (min A a) - max 1 (min A b)| ≤ |a - b| := fun a b => by
      rw [max_comm 1, max_comm 1]
      refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max A a A b).trans_eq ?_)
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg (a - b))]
    refine (k _ _).trans ?_
    rw [e, e]
    have q : A + (A-1) - (A-1)*(4*A)*x - (A + (A-1) - (A-1)*(4*A)*y) = (A-1)*(4*A)*(y - x) := by ring
    rw [q, abs_mul, abs_of_nonneg c, abs_sub_comm y x]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    nlinarith

end OPEN

#print axioms OPEN.pot_zero
#print axioms OPEN.gbase_exists
#print axioms OPEN.exists_min
#print axioms OPEN.share_ge
#print axioms OPEN.quotient_lt
#print axioms OPEN.deriv_lt
