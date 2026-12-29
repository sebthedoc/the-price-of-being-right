/- EXITD.lean: the example of EXIT.lean with any number of states. States 0, 1, ..., m (d = m+1).
Every player may switch between any two states at a cost (sum of the squared rates)/2; the only other cost is
the terminal one, g(share of the others in state 0) in state 0 and nothing elsewhere. Main statement:
`Exit.exit_main_d`. -/
import EXIT

set_option linter.all false
set_option maxHeartbeats 800000

namespace Exit

open Set Real Finset Filter MeasureTheory
open scoped Topology NNReal

variable {m N : ℕ}

/-! ## 1. The N-player game with m+1 states. t = time to go. -/

/-- number of players other than i in state 0 -/
def othD (x : Fin N → Fin (m+1)) (i : Fin N) : ℕ := ((univ.erase i).filter fun j => x j = 0).card

/-- terminal cost: the gradient (g(mu_0), 0, ..., 0) of G(mu_0), at the empirical measure of the others -/
noncomputable def termD (i : Fin N) (x : Fin N → Fin (m+1)) : ℝ :=
  if x i = 0 then g ((othD x i : ℝ)/((N:ℝ)-1)) else 0

/-- the optimal rate at which player i moves to state k (quadratic switching cost); zero for k = x i -/
noncomputable def rateD (v : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ) (i : Fin N) (x : Fin N → Fin (m+1))
    (k : Fin (m+1)) (t : ℝ) : ℝ :=
  max (v i x t - v i (Function.update x i k) t) 0

structure NashSysD (T : ℝ) (v : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ) : Prop where
  eq : ∀ i x, ∀ t ∈ Icc 0 T, HasDerivWithinAt (v i x)
    (-(∑ k, (rateD v i x k t)^2)/2
      + ∑ j ∈ univ.erase i, ∑ k, rateD v j x k t * (v i (Function.update x j k) t - v i x t)) (Icc 0 T) t
  init : ∀ i x, v i x 0 = termD i x

/-! ## 2. The potential problem: paths mu in the simplex, al i j = rate from i to j -/

structure AdmD (T : ℝ) (mu0 : Fin (m+1) → ℝ) (mu : ℝ → Fin (m+1) → ℝ)
    (al : ℝ → Fin (m+1) → Fin (m+1) → ℝ) : Prop where
  nonneg : ∀ t ∈ Icc 0 T, ∀ i j, 0 ≤ al t i j
  int : ∀ i j, IntervalIntegrable (fun t => al t i j) volume 0 T
  sq : ∀ i j, IntervalIntegrable (fun t => (al t i j)^2) volume 0 T
  cont : ∀ i, ContinuousOn (fun t => mu t i) (Icc 0 T)
  simplex : ∀ t ∈ Icc 0 T, (∀ i, 0 ≤ mu t i) ∧ ∑ i, mu t i = 1
  state : ∀ t ∈ Icc 0 T, ∀ i,
    mu t i = mu0 i + ∫ s in (0:ℝ)..t, ∑ j, (mu s j * al s j i - mu s i * al s i j)

/-- running cost (no state cost) plus the potential G(mu_0) at the end -/
noncomputable def potCostD (T : ℝ) (mu : ℝ → Fin (m+1) → ℝ) (al : ℝ → Fin (m+1) → Fin (m+1) → ℝ) : ℝ :=
  (∫ t in (0:ℝ)..T, (∑ i, mu t i * ∑ j ∈ univ.erase i, (al t i j)^2)/2) + G (mu T 0)

def costsD (T : ℝ) (mu0 : Fin (m+1) → ℝ) : Set ℝ :=
  {c | ∃ mu al, AdmD T mu0 mu al ∧ c = potCostD T mu al}

/-- the value function of the potential problem on the simplex -/
noncomputable def uvalD (T : ℝ) (mu0 : Fin (m+1) → ℝ) : ℝ := sInf (costsD T mu0)

/-! ## 3. The potential problem reduces to the two-state one at horizon m T -/

lemma scale_int {f : ℝ → ℝ} {c T : ℝ} (c0 : 0 < c) (h : IntervalIntegrable f volume 0 T) :
    IntervalIntegrable (fun s => f (s/c)) volume 0 (c*T) := by
  have := h.comp_mul_left (c := c⁻¹)
  simp only [div_inv_eq_mul, zero_mul] at this
  rw [mul_comm]
  simpa only [div_eq_inv_mul] using this

lemma lowerD (m0 : 0 < m) {T : ℝ} (T1 : 1 ≤ (m:ℝ)*T) {mu0 : Fin (m+1) → ℝ} (h0 : 0 ≤ mu0 0)
    {mu : ℝ → Fin (m+1) → ℝ} {al : ℝ → Fin (m+1) → Fin (m+1) → ℝ} (h : AdmD T mu0 mu al) :
    min (a (m*T) * mu0 0) (b (m*T) * mu0 0 + 3/8) ≤ potCostD T mu al := by
  have mr : (0:ℝ) < m := by exact_mod_cast m0
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast m0
  have T0 : 0 < T := by
    by_contra c
    push Not at c
    have := mul_nonpos_of_nonneg_of_nonpos mr.le c
    linarith
  have uI : uIcc (0:ℝ) T = Icc 0 T := uIcc_of_le T0.le
  set E : Finset (Fin (m+1)) := univ.erase 0 with hE
  have Ec : (E.card : ℝ) = m := by rw [hE, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; simp
  set x : ℝ → ℝ := fun t => mu t 0 with hx
  set A : ℝ → ℝ := fun t => ∑ j ∈ E, al t 0 j with hA
  set I : ℝ → ℝ := fun t => ∑ j ∈ E, mu t j * al t j 0 with hI
  set A2 : ℝ → ℝ := fun t => A t/m with hA2
  set be : ℝ → ℝ := fun t => I t/(1 - x t) with hbe
  have rest : ∀ t ∈ Icc 0 T, ∑ j ∈ E, mu t j = 1 - x t := fun t ht => by
    have s := (h.simplex t ht).2
    rw [← add_sum_erase univ (fun i => mu t i) (mem_univ 0)] at s
    simp only [hx, hE]; linarith
  have share : ∀ t ∈ Icc 0 T, 0 ≤ x t ∧ x t ≤ 1 := fun t ht => by
    have p := (h.simplex t ht).1
    have q : 0 ≤ ∑ j ∈ E, mu t j := sum_nonneg fun j _ => p j
    rw [rest t ht] at q
    exact ⟨p 0, by linarith⟩
  have le1 : ∀ t ∈ Icc 0 T, ∀ j ∈ E, mu t j ≤ 1 - x t := fun t ht j hj => by
    rw [← rest t ht]
    exact single_le_sum (f := fun j => mu t j) (fun k _ => (h.simplex t ht).1 k) hj
  have Ipos : ∀ t ∈ Icc 0 T, 0 ≤ I t := fun t ht =>
    sum_nonneg fun j _ => mul_nonneg ((h.simplex t ht).1 j) (h.nonneg t ht j 0)
  -- the inflow into state 0
  have flux : ∀ t ∈ Icc 0 T, (1 - x t) * be t = I t := by
    intro t ht
    by_cases c : 1 - x t = 0
    · have z : I t = 0 := sum_eq_zero fun j hj => by
        have p := (h.simplex t ht).1 j
        have q := le1 t ht j hj
        rw [show mu t j = 0 by linarith, zero_mul]
      rw [c, zero_mul, z]
    · simp only [hbe]; field_simp
  have CS : ∀ t ∈ Icc 0 T, (I t)^2 ≤ (1 - x t) * ∑ j ∈ E, mu t j * (al t j 0)^2 := by
    intro t ht
    rw [← rest t ht]
    refine sum_sq_le_sum_mul_sum_of_sq_eq_mul E (fun j _ => (h.simplex t ht).1 j)
      (fun j _ => mul_nonneg ((h.simplex t ht).1 j) (sq_nonneg _)) (fun j _ => ?_)
    ring
  have becost : ∀ t ∈ Icc 0 T, (1 - x t) * (be t)^2 ≤ ∑ j ∈ E, mu t j * (al t j 0)^2 := by
    intro t ht
    have S0 : 0 ≤ ∑ j ∈ E, mu t j * (al t j 0)^2 :=
      sum_nonneg fun j _ => mul_nonneg ((h.simplex t ht).1 j) (sq_nonneg _)
    rcases (sub_nonneg.2 (share t ht).2).eq_or_lt with c | c
    · rw [← c, zero_mul]; exact S0
    · have e : (1 - x t) * (be t)^2 = (I t)^2/(1 - x t) := by
        have := c.ne'
        simp only [hbe]; field_simp
      rw [e, div_le_iff₀ c, mul_comm]
      exact CS t ht
  have besq : ∀ t ∈ Icc 0 T, (be t)^2 ≤ ∑ j ∈ E, (al t j 0)^2 := by
    intro t ht
    have S0 : 0 ≤ ∑ j ∈ E, (al t j 0)^2 := sum_nonneg fun j _ => sq_nonneg _
    rcases (sub_nonneg.2 (share t ht).2).eq_or_lt with c | c
    · simp only [hbe, ← c, div_zero]; simpa using S0
    · have w : ∑ j ∈ E, mu t j * (al t j 0)^2 ≤ (1 - x t) * ∑ j ∈ E, (al t j 0)^2 := by
        rw [mul_sum]
        exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (le1 t ht j hj) (sq_nonneg _)
      exact le_of_mul_le_mul_left ((becost t ht).trans w) c
  have Asq : ∀ t, (A t)^2 ≤ m * ∑ j ∈ E, (al t 0 j)^2 := fun t => by
    have := sq_sum_le_card_mul_sum_sq (s := E) (f := fun j => al t 0 j)
    rwa [Ec] at this
  have Apos : ∀ t ∈ Icc 0 T, 0 ≤ A t := fun t ht => sum_nonneg fun j _ => h.nonneg t ht 0 j
  -- integrability
  have Aint : IntervalIntegrable A volume 0 T := by
    have := IntervalIntegrable.sum E (f := fun j t => al t 0 j) (μ := volume) (a := 0) (b := T)
      (fun j _ => h.int 0 j)
    simpa only [Finset.sum_fn] using this
  have A2int : IntervalIntegrable A2 volume 0 T := Aint.div_const _
  have xc : ContinuousOn x (uIcc 0 T) := by rw [uI]; exact h.cont 0
  have Iint : IntervalIntegrable I volume 0 T := by
    have := IntervalIntegrable.sum E (f := fun j t => mu t j * al t j 0) (μ := volume) (a := 0) (b := T)
      (fun j _ => (h.int j 0).continuousOn_mul (by rw [uI]; exact h.cont j))
    simpa only [Finset.sum_fn] using this
  have inI : ∀ᵐ t ∂(volume.restrict (uIoc 0 T)), t ∈ Icc (0:ℝ) T := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [← uI]; exact uIoc_subset_uIcc ht
  have sqint : ∀ (F : Finset (Fin (m+1))) (f : Fin (m+1) → ℝ → ℝ), (∀ j ∈ F, IntervalIntegrable (f j) volume 0 T) →
      IntervalIntegrable (fun t => ∑ j ∈ F, f j t) volume 0 T := fun F f hf => by
    have := IntervalIntegrable.sum F (f := f) (μ := volume) (a := 0) (b := T) hf
    simpa only [Finset.sum_fn] using this
  have bem : AEStronglyMeasurable be (volume.restrict (uIoc 0 T)) := by
    have i1 : AEStronglyMeasurable I (volume.restrict (uIoc 0 T)) := Iint.def'.aestronglyMeasurable
    have x1 : AEStronglyMeasurable x (volume.restrict (uIoc 0 T)) :=
      (xc.intervalIntegrable).def'.aestronglyMeasurable
    exact (i1.aemeasurable.div (aemeasurable_const.sub x1.aemeasurable)).aestronglyMeasurable
  have besqint : IntervalIntegrable (fun t => (be t)^2) volume 0 T := by
    refine (sqint E (fun j t => (al t j 0)^2) fun j _ => h.sq j 0).mono_fun' (bem.pow 2) ?_
    filter_upwards [inI] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact besq t ht
  have beint : IntervalIntegrable be volume 0 T := by
    refine ((besqint.add (intervalIntegrable_const (c := (1:ℝ))))).mono_fun' bem ?_
    filter_upwards [inI] with t ht
    rw [Real.norm_eq_abs]
    have s := sq_nonneg (|be t| - 1/2)
    have e : |be t|^2 = (be t)^2 := sq_abs _
    have z := abs_nonneg (be t)
    show |be t| ≤ (be t)^2 + 1
    nlinarith
  have A2sqint : IntervalIntegrable (fun t => (A2 t)^2) volume 0 T := by
    refine (sqint E (fun j t => (al t 0 j)^2) fun j _ => h.sq 0 j).mono_fun'
      (A2int.def'.aestronglyMeasurable.pow 2) ?_
    filter_upwards [inI] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have s := Asq t
    have S0 : 0 ≤ ∑ j ∈ E, (al t 0 j)^2 := sum_nonneg fun j _ => sq_nonneg _
    simp only [hA2]
    rw [div_pow, div_le_iff₀ (pow_pos mr 2)]
    refine s.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by rw [pow_two]; exact le_mul_of_one_le_left mr.le m1) S0
  -- the two-state path at time scale m
  have mem : ∀ s ∈ Icc 0 ((m:ℝ)*T), s/m ∈ Icc 0 T := fun s hs =>
    ⟨div_nonneg hs.1 mr.le, by rw [div_le_iff₀ mr, mul_comm]; exact hs.2⟩
  set f : ℝ → ℝ := fun t => (1 - x t) * be t - x t * (m * A2 t) with hf
  have adm : Adm ((m:ℝ)*T) (mu0 0) (fun s => x (s/m)) (fun s => A2 (s/m)) (fun s => be (s/m)/m) := by
    refine ⟨fun s hs => div_nonneg (Apos _ (mem s hs)) mr.le,
      fun s hs => div_nonneg (div_nonneg (Ipos _ (mem s hs)) (sub_nonneg.2 (share _ (mem s hs)).2)) mr.le,
      scale_int mr A2int, (scale_int mr beint).div_const _, scale_int mr A2sqint, ?_, ?_,
      fun s hs => share _ (mem s hs), fun s hs => ?_⟩
    · have := (scale_int mr besqint).div_const ((m:ℝ)^2)
      simpa only [div_pow] using this
    · exact (h.cont 0).comp (continuous_id.div_const _).continuousOn mem
    · have st := h.state (s/m) (mem s hs) 0
      have e : ∫ u in (0:ℝ)..(s/m), ∑ j, (mu u j * al u j 0 - mu u 0 * al u 0 j)
          = ∫ u in (0:ℝ)..(s/m), f u := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        have uT : u ∈ Icc 0 T := by
          rw [uIcc_of_le (mem s hs).1] at hu
          exact ⟨hu.1, hu.2.trans (mem s hs).2⟩
        have split : ∑ j, (mu u j * al u j 0 - mu u 0 * al u 0 j)
            = ∑ j ∈ E, (mu u j * al u j 0 - mu u 0 * al u 0 j) := by
          rw [hE]; exact (sum_erase _ (by ring)).symm
        show _ = f u
        rw [split, sum_sub_distrib, ← mul_sum]
        have v : (m:ℝ) * A2 u = A u := by simp only [hA2]; field_simp
        simp only [hf]
        rw [flux u uT, v]
      have c : ∫ u in (0:ℝ)..s, f (u/m) = m * ∫ u in (0:ℝ)..(s/m), f u := by
        rw [intervalIntegral.integral_comp_div f mr.ne', zero_div, smul_eq_mul]
      have g1 : ∫ u in (0:ℝ)..s, ((1 - x (u/m)) * (be (u/m)/m) - x (u/m) * A2 (u/m))
          = ∫ u in (0:ℝ)..(s/m), f u := by
        have q : ∀ u : ℝ, (1 - x (u/m)) * (be (u/m)/m) - x (u/m) * A2 (u/m) = f (u/m)/m := fun u => by
          simp only [hf]; field_simp
        simp only [q]
        rw [intervalIntegral.integral_div, c]
        field_simp
      show x (s/m) = _
      rw [g1, ← e]
      exact st
  have low := lower T1 h0 adm
  refine low.trans ?_
  unfold potCost potCostD
  have xT : x ((m:ℝ)*T/m) = mu T 0 := by
    have : (m:ℝ)*T/m = T := by field_simp
    rw [this]
  beta_reduce
  rw [xT]
  refine add_le_add ?_ le_rfl
  set r : ℝ → ℝ := fun t => (x t * (A2 t)^2 + (1 - x t) * (be t/m)^2)/2 with hr
  have c : ∫ s in (0:ℝ)..((m:ℝ)*T), r (s/m) = m * ∫ t in (0:ℝ)..T, r t := by
    have e : (m:ℝ)*T/m = T := by field_simp
    rw [intervalIntegral.integral_comp_div r mr.ne', zero_div, smul_eq_mul, e]
  show ∫ s in (0:ℝ)..((m:ℝ)*T), r (s/m) ≤ _
  rw [c, ← intervalIntegral.integral_const_mul]
  have rint : IntervalIntegrable r volume 0 T := by
    refine IntervalIntegrable.div_const (IntervalIntegrable.add (A2sqint.continuousOn_mul xc) ?_) _
    have := (besqint.div_const ((m:ℝ)^2)).continuousOn_mul (continuousOn_const.sub xc : ContinuousOn (fun t => 1 - x t) (uIcc 0 T))
    refine this.congr fun t _ => ?_
    simp only [Pi.sub_apply, div_pow]
    rfl
  have dint : IntervalIntegrable (fun t => (∑ i, mu t i * ∑ j ∈ univ.erase i, (al t i j)^2)/2) volume 0 T := by
    refine (sqint univ (fun i t => mu t i * ∑ j ∈ univ.erase i, (al t i j)^2) fun i _ => ?_).div_const _
    exact (sqint _ (fun j t => (al t i j)^2) fun j _ => h.sq i j).continuousOn_mul (by rw [uI]; exact h.cont i)
  refine intervalIntegral.integral_mono_on T0.le (rint.const_mul _) dint fun t ht => ?_
  have p := (h.simplex t ht).1
  have split : ∑ i, mu t i * ∑ j ∈ univ.erase i, (al t i j)^2
      = x t * ∑ j ∈ E, (al t 0 j)^2 + ∑ i ∈ E, mu t i * ∑ j ∈ univ.erase i, (al t i j)^2 := by
    rw [hE]; exact (add_sum_erase univ (fun i => mu t i * ∑ j ∈ univ.erase i, (al t i j)^2) (mem_univ 0)).symm
  have back : ∑ j ∈ E, mu t j * (al t j 0)^2 ≤ ∑ i ∈ E, mu t i * ∑ j ∈ univ.erase i, (al t i j)^2 := by
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (p i)
    have i0 : i ≠ 0 := ne_of_mem_erase hi
    exact single_le_sum (f := fun j => (al t i j)^2) (fun _ _ => sq_nonneg _)
      (mem_erase.2 ⟨i0.symm, mem_univ _⟩)
  have out : m * (x t * (A2 t)^2) ≤ x t * ∑ j ∈ E, (al t 0 j)^2 := by
    have e : m * (x t * (A2 t)^2) = x t * ((A t)^2/m) := by simp only [hA2]; field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (share t ht).1
    rw [div_le_iff₀ mr, mul_comm]; exact Asq t
  have inn : m * ((1 - x t) * (be t/m)^2) ≤ ∑ j ∈ E, mu t j * (al t j 0)^2 := by
    have e : m * ((1 - x t) * (be t/m)^2) = ((1 - x t) * (be t)^2)/m := by field_simp
    rw [e]
    refine le_trans (div_le_self ?_ m1) (becost t ht)
    exact mul_nonneg (sub_nonneg.2 (share t ht).2) (sq_nonneg _)
  show m * r t ≤ _
  simp only [hr]
  rw [split]
  linarith

/-- an optimal two-state path (without back moves) gives a path with the same cost: every target gets the same rate -/
lemma upperD (m0 : 0 < m) {T : ℝ} (T0 : 0 < T) {mu0 : Fin (m+1) → ℝ} (p0 : ∀ i, 0 ≤ mu0 i)
    (s0 : ∑ i, mu0 i = 1) {x al : ℝ → ℝ} (h : Adm ((m:ℝ)*T) (mu0 0) x al (fun _ => 0)) :
    potCost ((m:ℝ)*T) x al (fun _ => 0) ∈ costsD T mu0 := by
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
  refine ⟨mu, be, adm, ?_⟩
  unfold potCost potCostD
  have mT0 : mu T 0 = x (m*T) := mu00 T
  rw [mT0]
  congr 1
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
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [hr]; ring

/-- the value function of the d-state potential problem, for m T >= 1 -/
theorem potentialD (m0 : 0 < m) {T : ℝ} (T1 : 1 ≤ (m:ℝ)*T) {mu0 : Fin (m+1) → ℝ} (p0 : ∀ i, 0 ≤ mu0 i)
    (s0 : ∑ i, mu0 i = 1) :
    IsLeast (costsD T mu0) (min (a (m*T) * mu0 0) (b (m*T) * mu0 0 + 3/8)) := by
  have mr : (0:ℝ) < m := by exact_mod_cast m0
  have T0 : 0 < T := by
    by_contra c
    push Not at c
    have := mul_nonpos_of_nonneg_of_nonpos mr.le c
    linarith
  have h1 : mu0 0 ≤ 1 := by
    rw [← s0]; exact single_le_sum (fun i _ => p0 i) (mem_univ 0)
  refine ⟨?_, ?_⟩
  · obtain ⟨x, al, h, e⟩ := potential_forward T1 (p0 0) h1
    rw [← e]
    exact upperD m0 T0 p0 s0 h
  · rintro c ⟨mu, al, h, rfl⟩
    exact lowerD m0 T1 (p0 0) h

/-- u_d(T, mu) = u(m T, mu_0) -/
theorem uvalD_eq (m0 : 0 < m) {T : ℝ} (T1 : 1 ≤ (m:ℝ)*T) {mu0 : Fin (m+1) → ℝ} (p0 : ∀ i, 0 ≤ mu0 i)
    (s0 : ∑ i, mu0 i = 1) : uvalD T mu0 = uval (m*T) (mu0 0) := by
  have h1 : mu0 0 ≤ 1 := by
    rw [← s0]; exact single_le_sum (fun i _ => p0 i) (mem_univ 0)
  unfold uvalD uval
  rw [(potentialD m0 T1 p0 s0).csInf_eq, (potential T1 (p0 0) h1).csInf_eq]

/-! ## 4. Existence and uniqueness for the d-state Nash system -/

lemma othD_update_self (x : Fin N → Fin (m+1)) (i : Fin N) (k : Fin (m+1)) :
    othD (Function.update x i k) i = othD x i := by
  unfold othD
  congr 1
  refine filter_congr fun j hj => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hj)]

lemma othD_both {x : Fin N → Fin (m+1)} {i j : Fin N} (hi : x i = 0) (hj : x j = 0) : othD x j = othD x i := by
  have e : ∀ k : Fin N, x k = 0 → othD x k + 1 = (univ.filter fun l => x l = 0).card := by
    intro k hk
    unfold othD
    rw [filter_erase, card_erase_add_one]
    simp [hk]
  have := e i hi
  have := e j hj
  omega

lemma othD_leave {x : Fin N → Fin (m+1)} {i j : Fin N} (h : j ≠ i) (hj : x j = 0) {k : Fin (m+1)} (k0 : k ≠ 0) :
    othD (Function.update x j k) i = othD x i - 1 := by
  unfold othD
  have e : ((univ.erase i).filter fun l => Function.update x j k l = 0)
      = ((univ.erase i).filter fun l => x l = 0).erase j := by
    ext l
    by_cases hl : l = j
    · subst hl; simp [k0]
    · simp [hl, Function.update_of_ne hl]
  rw [e, card_erase_of_mem (by simp [h, hj])]

/-- the symmetric solution: the two-state one at time m t -/
noncomputable def solD (gm : ℕ → ℝ) : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ :=
  fun i x t => if x i = 0 then lv gm (othD x i) (m*t) else 0

lemma sol_nashD {gm : ℕ → ℝ} (gp : ∀ n, 0 < gm n) (hg : ∀ n : ℕ, gm n = g ((n:ℝ)/((N:ℝ)-1))) (T : ℝ) :
    NashSysD T (solD gm : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ) := by
  set E : Finset (Fin (m+1)) := univ.erase 0 with hE
  have Ec : (E.card : ℝ) = m := by rw [hE, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; simp
  constructor
  · intro i x t ht
    have mt : 0 ≤ (m:ℝ)*t := mul_nonneg (Nat.cast_nonneg _) ht.1
    have pos : ∀ n, 0 < lv gm n (m*t) := fun n => (lv_props gp n).2.1 _
    have nonneg : ∀ (j : Fin N) (y : Fin N → Fin (m+1)), 0 ≤ (solD gm : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ) j y t := by
      intro j y; unfold solD; split
      · exact (pos _).le
      · exact le_rfl
    by_cases hi : x i = 0
    · set n := othD x i with hn
      set l := lv gm n (m*t) with hl
      have ratej : ∀ j : Fin N, x j = 0 → ∀ k, rateD (solD gm) j x k t = if k = 0 then 0 else lv gm (othD x j) (m*t) := by
        intro j hj k
        unfold rateD solD
        rw [if_pos hj, Function.update_self]
        by_cases k0 : k = 0
        · rw [if_pos k0, if_pos k0, othD_update_self]
          simp
        · rw [if_neg k0, if_neg k0, sub_zero]
          exact max_eq_left (pos _).le
      have own : ∑ k, (rateD (solD gm) i x k t)^2 = m * l^2 := by
        have o : ∀ k : Fin (m+1), (rateD (solD gm) i x k t)^2 = if k = 0 then 0 else l^2 := fun k => by
          rw [ratej i hi k, ← hn, ← hl]; split <;> simp
        rw [sum_congr rfl fun k _ => o k, ← add_sum_erase univ (fun k : Fin (m+1) => if k = 0 then (0:ℝ) else l^2) (mem_univ 0),
          if_pos rfl, zero_add, sum_congr rfl (fun k hk => if_neg (ne_of_mem_erase hk)), sum_const,
          nsmul_eq_mul, ← hE, Ec]
      have others : ∀ j ∈ univ.erase i, ∑ k, rateD (solD gm) j x k t
            * (solD gm i (Function.update x j k) t - solD gm i x t)
          = if x j = 0 then (m:ℝ) * (l * (lv gm (n-1) (m*t) - l)) else 0 := by
        intro j hj
        have ji := ne_of_mem_erase hj
        by_cases hx : x j = 0
        · rw [if_pos hx]
          have o : ∀ k : Fin (m+1), rateD (solD gm) j x k t
                * (solD gm i (Function.update x j k) t - solD gm i x t)
              = if k = 0 then 0 else l * (lv gm (n-1) (m*t) - l) := fun k => by
            rw [ratej j hx k, othD_both hi hx, ← hn, ← hl]
            by_cases k0 : k = 0
            · rw [if_pos k0, if_pos k0, zero_mul]
            · rw [if_neg k0, if_neg k0]
              unfold solD
              rw [Function.update_of_ne ji.symm, if_pos hi, if_pos hi, othD_leave ji hx k0, ← hn, ← hl]
          rw [sum_congr rfl fun k _ => o k, ← add_sum_erase univ
              (fun k : Fin (m+1) => if k = 0 then (0:ℝ) else l * (lv gm (n-1) (m*t) - l)) (mem_univ 0),
            if_pos rfl, zero_add, sum_congr rfl (fun k hk => if_neg (ne_of_mem_erase hk)), sum_const,
            nsmul_eq_mul, ← hE, Ec]
        · rw [if_neg hx]
          refine sum_eq_zero fun k _ => ?_
          have z : rateD (solD gm) j x k t = 0 := by
            unfold rateD
            have z0 : (solD gm : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ) j x t = 0 := by
              unfold solD; rw [if_neg hx]
            rw [z0, zero_sub]
            exact max_eq_right (neg_nonpos.2 (nonneg _ _))
          rw [z, zero_mul]
      have S : ∑ j ∈ univ.erase i, ∑ k, rateD (solD gm) j x k t
            * (solD gm i (Function.update x j k) t - solD gm i x t)
          = (n:ℝ) * ((m:ℝ) * (l * (lv gm (n-1) (m*t) - l))) := by
        rw [sum_congr rfl others, ← sum_filter, sum_const, nsmul_eq_mul]
        rfl
      have f : (solD gm : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ) i x = fun s => lv gm n (m*s) := by
        funext s; unfold solD; rw [if_pos hi, ← hn]
      rw [own, S, f]
      have d := ((lv_props gp n).2.2.2 (m*t) mt)
      have inner : HasDerivWithinAt (fun s : ℝ => (m:ℝ)*s) (m*1) (Icc 0 T) t :=
        ((hasDerivAt_id t).const_mul (m:ℝ)).hasDerivWithinAt
      have c := d.comp t inner (fun s hs => mul_nonneg (Nat.cast_nonneg _) hs.1)
      refine c.congr_deriv ?_
      rw [← hl]; ring
    · have z : ∀ y : Fin N → Fin (m+1), y i = x i → (solD gm : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ) i y = fun _ => 0 := by
        intro y hy; funext s; unfold solD; rw [if_neg (by rw [hy]; exact hi)]
      have own : ∑ k, (rateD (solD gm) i x k t)^2 = 0 := by
        refine sum_eq_zero fun k _ => ?_
        have q : rateD (solD gm) i x k t = 0 := by
          unfold rateD
          rw [z x rfl, zero_sub]
          exact max_eq_right (neg_nonpos.2 (nonneg _ _))
        rw [q]; ring
      have others : ∑ j ∈ univ.erase i, ∑ k, rateD (solD gm) j x k t
          * (solD gm i (Function.update x j k) t - solD gm i x t) = 0 := by
        refine sum_eq_zero fun j hj => sum_eq_zero fun k _ => ?_
        rw [z x rfl, z (Function.update x j k) (by rw [Function.update_of_ne (ne_of_mem_erase hj).symm])]
        simp
      rw [own, others, z x rfl]
      simpa using (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt
  · intro i x
    unfold solD termD
    rw [mul_zero, (lv_props gp _).2.2.1, hg]

theorem nash_uniqueD {T : ℝ} {v v' : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ}
    (h : NashSysD T v) (h' : NashSysD T v') : ∀ i x, ∀ t ∈ Icc 0 T, v i x t = v' i x t := by
  set I := Fin N × (Fin N → Fin (m+1))
  have bnd : ∀ v : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ, NashSysD T v →
      ∃ B, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ‖(fun q : I => v q.1 q.2 t)‖ ≤ B := by
    intro v h
    have c : ContinuousOn (fun t => fun q : I => v q.1 q.2 t) (Icc 0 T) :=
      continuousOn_pi.2 fun q t ht => (h.eq q.1 q.2 t ht).continuousWithinAt
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn c
    exact ⟨max C 0, le_max_right _ _, fun t ht => (hC t ht).trans (le_max_left _ _)⟩
  obtain ⟨B, B0, hB⟩ := bnd v h
  obtain ⟨B', B0', hB'⟩ := bnd v' h'
  set S : Set (I → ℝ) := Metric.closedBall 0 (B + B') with hS
  set R : (I → ℝ) → Fin N → (Fin N → Fin (m+1)) → Fin (m+1) → ℝ := fun y i x k =>
    max (y (i, x) - y (i, Function.update x i k)) 0 with hR
  set F : (I → ℝ) → (I → ℝ) := fun y q =>
    (-1/2) * (∑ k, R y q.1 q.2 k * R y q.1 q.2 k)
      + ∑ j ∈ univ.erase q.1, ∑ k, R y j q.2 k * (y (q.1, Function.update q.2 j k) - y (q.1, q.2)) with hF
  have coord : ∀ p : I, BL S (fun y => y p) := by
    intro p
    refine ⟨⟨B + B', by linarith, fun y hy => ?_⟩, 1, zero_le_one, fun y _ z _ => ?_⟩
    · rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm y p).trans (by simpa [hS] using hy)
    · rw [one_mul, ← Real.norm_eq_abs]
      exact norm_le_pi_norm (y - z) p
  have rb : ∀ i x k, BL S (fun y => R y i x k) := fun i x k => ((coord _).sub (coord _)).max0
  have hBL : ∀ q, BL S (fun y => F y q) := fun q =>
    ((BL.const _).mul (BL.sum _ fun k _ => (rb _ _ k).mul (rb _ _ k))).add
      (BL.sum _ fun j _ => BL.sum _ fun k _ => (rb _ _ k).mul ((coord _).sub (coord _)))
  choose K K0 hK using fun q => (hBL q).2
  have lip : LipschitzOnWith (∑ q, K q).toNNReal F S := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    have s0 : 0 ≤ ∑ q, K q := sum_nonneg fun q _ => K0 q
    rw [Real.coe_toNNReal _ s0, dist_eq_norm, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg s0 (norm_nonneg _))).2 fun q => ?_
    rw [Real.norm_eq_abs]
    refine (hK q y hy z hz).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact single_le_sum (f := K) (fun q _ => K0 q) (mem_univ q)
  have d : ∀ v : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ, NashSysD T v →
      (∀ t ∈ Icc 0 T, (fun q : I => v q.1 q.2 t) ∈ S) →
      ContinuousOn (fun t => fun q : I => v q.1 q.2 t) (Icc 0 T) ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => fun q : I => v q.1 q.2 t) (F (fun q => v q.1 q.2 t)) (Ici t) t) ∧
      ∀ t ∈ Ico 0 T, (fun q : I => v q.1 q.2 t) ∈ S := by
    intro v h mem
    have h1 : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => fun q : I => v q.1 q.2 t)
        (F (fun q => v q.1 q.2 t)) (Icc 0 T) t := by
      intro t ht
      refine hasDerivWithinAt_pi.2 fun q => (h.eq q.1 q.2 t ht).congr_deriv ?_
      simp only [hF, hR, rateD, pow_two]; ring
    exact ⟨fun t ht => (h1 t ht).continuousWithinAt,
      fun t ht => (h1 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht),
      fun t ht => mem t (Ico_subset_Icc_self ht)⟩
  have m1 := d v h fun t ht => by simpa [hS] using (hB t ht).trans (by linarith)
  have m2 := d v' h' fun t ht => by simpa [hS] using (hB' t ht).trans (by linarith)
  have eq := ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => S) (a := 0) (b := T)
    (fun _ _ => lip) m1.1 m1.2.1 m1.2.2 m2.1 m2.2.1 m2.2.2
    (by funext q; rw [h.init, h'.init])
  intro i x t ht
  exact congrFun (eq ht) (i, x)

/-! ## 5. The theorem -/

/-- V^0 - V^k of player i with n others in state 0 (the configuration cfg n says where everybody else is) -/
def ZD (v : Fin N → (Fin N → Fin (m+1)) → ℝ → ℝ) (T : ℝ) (i : Fin N) (k : Fin (m+1))
    (cfg : ℕ → Fin N → Fin (m+1)) (n : ℕ) : ℝ :=
  v i (Function.update (cfg n) i 0) T - v i (Function.update (cfg n) i k) T

/-- configurations with n others in state 0 exist for every n < N and every target of the rest -/
lemma cfg_existsD (i : Fin N) (k : Fin (m+1)) (k0 : k ≠ 0) :
    ∃ cfg : ℕ → Fin N → Fin (m+1), ∀ n < N, othD (cfg n) i = n := by
  obtain ⟨c, hc⟩ := cfg_exists i
  refine ⟨fun n l => if c n l = true then 0 else k, fun n hn => ?_⟩
  have h := hc n hn
  unfold oth at h
  unfold othD
  refine Eq.trans ?_ h
  congr 1
  refine filter_congr fun l _ => ?_
  by_cases q : c n l = true <;> simp [q, k0]

lemma ZD_eq {M : ℕ} (M0 : 0 < M) {T : ℝ} (T0 : 0 ≤ T) {v : Fin (M+1) → (Fin (M+1) → Fin (m+1)) → ℝ → ℝ}
    (hv : NashSysD T v) (i : Fin (M+1)) (k : Fin (m+1)) (k0 : k ≠ 0) (cfg : ℕ → Fin (M+1) → Fin (m+1))
    (hcfg : ∀ n < M+1, othD (cfg n) i = n) :
    ∀ n < M+1, ZD v T i k cfg n = lv (fun n : ℕ => g ((n:ℝ)/M)) n (m*T) := by
  have NM : (((M+1 : ℕ)):ℝ) - 1 = M := by push_cast; ring
  have gp : ∀ n : ℕ, 0 < g ((n:ℝ)/M) := fun n => g_pos _
  have sv : NashSysD T (solD (fun n : ℕ => g ((n:ℝ)/M)) : Fin (M+1) → (Fin (M+1) → Fin (m+1)) → ℝ → ℝ) :=
    sol_nashD gp (fun n => by rw [NM]) T
  have TT : T ∈ Icc 0 T := ⟨T0, le_rfl⟩
  intro n hn
  unfold ZD
  rw [nash_uniqueD hv sv i _ T TT, nash_uniqueD hv sv i _ T TT]
  unfold solD
  rw [Function.update_self, Function.update_self, if_pos rfl, if_neg k0, othD_update_self, hcfg n hn, sub_zero]

/-- **The bound on the finite game**, every number of states, every M >= 1 and every horizon with m T >= 1. -/
theorem game_boundD {M : ℕ} (M0 : 0 < M) {T : ℝ} (T1 : 1 ≤ (m:ℝ)*T)
    {v : Fin (M+1) → (Fin (M+1) → Fin (m+1)) → ℝ → ℝ} (hv : NashSysD T v) (T0 : 0 ≤ T) (i : Fin (M+1))
    (k : Fin (m+1)) (k0 : k ≠ 0) (cfg : ℕ → Fin (M+1) → Fin (m+1)) (hcfg : ∀ n < M+1, othD (cfg n) i = n) :
    (∑ n ∈ range (M+1), ZD v T i k cfg n)/M ≤ b (m*T) + (a (m*T) - b (m*T)) * Y (m*T) + Cst (m*T)/M := by
  rw [sum_congr rfl (fun n hn => ZD_eq M0 T0 hv i k k0 cfg hcfg n (mem_range.1 hn))]
  exact mean_bound M0 T1

/-- **Main theorem**, d = m+1 states, N = M+1 players with M >= 1000, horizon T = 3/m.
The two-state function `uval 3` is u_d(T, .) as a function of mu_0 (`uvalD_eq`). -/
theorem exit_main_d (m : ℕ) (m0 : 0 < m) (M : ℕ) (hM : 1000 ≤ M) (T : ℝ) (hT : T = 3/m) :
    (∃ v : Fin (M+1) → (Fin (M+1) → Fin (m+1)) → ℝ → ℝ, NashSysD T v) ∧
    (∀ v v' : Fin (M+1) → (Fin (M+1) → Fin (m+1)) → ℝ → ℝ, NashSysD T v → NashSysD T v' →
      ∀ i x, ∀ t ∈ Icc 0 T, v i x t = v' i x t) ∧
    (∀ mu : Fin (m+1) → ℝ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 → uvalD T mu = uval 3 (mu 0)) ∧
    (∀ mu : Fin (m+1) → ℝ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 → mu 0 = 0 →
      uvalD T (Pi.single (0 : Fin (m+1)) (1:ℝ)) - uvalD T mu = 23/40) ∧
    ∀ v : Fin (M+1) → (Fin (M+1) → Fin (m+1)) → ℝ → ℝ, NashSysD T v →
      ∀ (i : Fin (M+1)) (k : Fin (m+1)), k ≠ 0 →
      ∀ cfg : ℕ → Fin (M+1) → Fin (m+1), (∀ n < M+1, othD (cfg n) i = n) →
        (∑ n ∈ range (M+1), ZD v T i k cfg n)/M ≤ 23/40 - 59/1000 ∧
        59/1000 ≤ (∑ n ∈ range (M+1), |ZD v T i k cfg n - ux 3 ((n:ℝ)/M)|)/M ∧
        59/1000 ≤ ∫ x in (0:ℝ)..1, |ZD v T i k cfg ⌊x * ((M:ℝ)+1)⌋₊ - deriv (uval 3) x| := by
  have mr : (0:ℝ) < m := by exact_mod_cast m0
  have mT : (m:ℝ)*T = 3 := by rw [hT]; field_simp
  have T0 : 0 ≤ T := by rw [hT]; exact div_nonneg (by norm_num) mr.le
  have T1 : (1:ℝ) ≤ m*T := by rw [mT]; norm_num
  have M0 : 0 < M := by omega
  have NM : (((M+1 : ℕ)):ℝ) - 1 = M := by push_cast; ring
  have gp : ∀ n : ℕ, 0 < g ((n:ℝ)/M) := fun n => g_pos _
  have U : ∀ mu : Fin (m+1) → ℝ, (∀ i, 0 ≤ mu i) → ∑ i, mu i = 1 → uvalD T mu = uval 3 (mu 0) := by
    intro mu p s
    rw [uvalD_eq m0 T1 p s, mT]
  obtain ⟨_, _, U23, two⟩ := exit_main M hM
  refine ⟨⟨_, sol_nashD gp (fun n => by rw [NM]) T⟩, fun v v' h h' => nash_uniqueD h h', U, ?_, ?_⟩
  · intro mu p s z
    have p1 : ∀ i : Fin (m+1), 0 ≤ (Pi.single (0 : Fin (m+1)) (1:ℝ) : Fin (m+1) → ℝ) i := fun i => by
      rw [Pi.single_apply]; split <;> norm_num
    have s1 : ∑ i, (Pi.single (0 : Fin (m+1)) (1:ℝ) : Fin (m+1) → ℝ) i = 1 := by
      rw [sum_pi_single']; simp
    rw [U _ p1 s1, U mu p s, Pi.single_eq_same, z]
    exact U23
  · intro v hv i k k0 cfg hcfg
    have Zl := ZD_eq M0 T0 hv i k k0 cfg hcfg
    rw [mT] at Zl
    -- the same numbers are the value differences of the two-state game
    have gp2 : ∀ n : ℕ, 0 < g ((n:ℝ)/M) := gp
    have sv2 : NashSys 3 (sol (fun n : ℕ => g ((n:ℝ)/M)) : Fin (M+1) → (Fin (M+1) → Bool) → ℝ → ℝ) :=
      sol_nash gp2 (fun n => by rw [NM]) 3
    obtain ⟨c2, hc2⟩ := cfg_exists i
    have Z2 := Z_eq M0 (by norm_num : (0:ℝ) ≤ 3) sv2 i c2 hc2
    have same : ∀ n < M+1, ZD v T i k cfg n = Z (sol (fun n : ℕ => g ((n:ℝ)/M))) 3 i c2 n :=
      fun n hn => by rw [Zl n hn, Z2 n hn]
    have r := two _ sv2 i c2 hc2
    have e1 : ∑ n ∈ range (M+1), ZD v T i k cfg n
        = ∑ n ∈ range (M+1), Z (sol (fun n : ℕ => g ((n:ℝ)/M))) 3 i c2 n :=
      sum_congr rfl fun n hn => same n (mem_range.1 hn)
    have e2 : ∑ n ∈ range (M+1), |ZD v T i k cfg n - ux 3 ((n:ℝ)/M)|
        = ∑ n ∈ range (M+1), |Z (sol (fun n : ℕ => g ((n:ℝ)/M))) 3 i c2 n - ux 3 ((n:ℝ)/M)| :=
      sum_congr rfl fun n hn => by rw [same n (mem_range.1 hn)]
    rw [e1, e2]
    refine ⟨r.1, r.2.1, le_of_le_of_eq r.2.2 ?_⟩
    refine intervalIntegral.integral_congr_ae ?_
    have n1 : ∀ᵐ x : ℝ, x ≠ 1 := (Set.countable_singleton (1:ℝ)).ae_notMem _
    filter_upwards [n1] with x h1 hm
    rw [uIoc_of_le zero_le_one] at hm
    have x1 : x < 1 := lt_of_le_of_ne hm.2 h1
    have Nr : (0:ℝ) < (M:ℝ)+1 := by positivity
    have fl : ⌊x * ((M:ℝ)+1)⌋₊ < M+1 := by
      rw [Nat.floor_lt (mul_nonneg hm.1.le Nr.le)]
      push_cast
      have := mul_lt_mul_of_pos_right x1 Nr
      linarith
    rw [same _ fl]

end Exit

#print axioms Exit.potentialD
#print axioms Exit.game_boundD
#print axioms Exit.exit_main_d
