import Mathlib

open MeasureTheory intervalIntegral Set Finset Real

namespace Contest

noncomputable section

/-- binomial pmf: `i` of the `n-1` opponents above, each with probability `p` -/
def b (n i : ℕ) (p : ℝ) : ℝ := ((n-1).choose i : ℝ) * p^i * (1-p)^(n-1-i)
/-- expected reward `g_j` of the cut-off at `j`, written in `p = 1 - y` -/
def G (n j : ℕ) (p : ℝ) : ℝ := (∑ i ∈ range j, b n i p) / j
def psi (c t : ℝ) : ℝ := -log (1 - c*t)
def w (n k : ℕ) (p : ℝ) : ℝ := p^(k-1) * (1-p)^(n-k)
/-- the objective of the cut-off at `j`, up to a positive factor independent of `j` -/
def J (n k j : ℕ) (c : ℝ) : ℝ := ∫ p in (0:ℝ)..1, psi c (G n j p) * w n k p

/-! ### elementary facts on `G` -/

lemma b_nonneg {n i : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ b n i p := by
  have : 0 ≤ 1 - p := by linarith
  unfold b; positivity

lemma b_cont (n i : ℕ) : Continuous (b n i) := by unfold b; fun_prop
lemma G_cont (n j : ℕ) : Continuous (G n j) := by
  unfold G; exact (continuous_finsetSum _ fun i _ => b_cont n i).div_const _
lemma w_cont (n k : ℕ) : Continuous (w n k) := by unfold w; fun_prop

lemma sum_b_le_one {n j : ℕ} {p : ℝ} (hj : j ≤ n) (hn : 1 ≤ n) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∑ i ∈ range j, b n i p ≤ 1 := by
  have key : ∑ i ∈ range n, b n i p = 1 := by
    have h := add_pow p (1-p) (n-1)
    rw [show p + (1-p) = 1 by ring, one_pow, show n-1+1 = n by omega] at h
    rw [h]; refine sum_congr rfl fun i _ => ?_
    unfold b; ring
  rw [← key]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hj) fun i _ _ => b_nonneg h0 h1

lemma G_nonneg {n j : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ G n j p :=
  div_nonneg (sum_nonneg fun _ _ => b_nonneg h0 h1) (Nat.cast_nonneg _)

lemma G_le {n j : ℕ} {p : ℝ} (hj : j ≤ n) (hn : 1 ≤ n) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    G n j p ≤ 1 / j :=
  div_le_div_of_nonneg_right (sum_b_le_one hj hn h0 h1) (Nat.cast_nonneg _)

lemma G_le_one {n j : ℕ} {p : ℝ} (hj1 : 1 ≤ j) (hj : j ≤ n) (hn : 1 ≤ n) (h0 : 0 ≤ p)
    (h1 : p ≤ 1) : G n j p ≤ 1 := by
  refine (G_le hj hn h0 h1).trans ?_
  rw [div_le_one (by exact_mod_cast hj1)]; exact_mod_cast hj1

lemma G_one (n : ℕ) (p : ℝ) : G n 1 p = (1-p)^(n-1) := by simp [G, b]

lemma one_sub_G_ge {n j : ℕ} {p : ℝ} (hj1 : 1 ≤ j) (hj : j ≤ n) (hn : 2 ≤ n) (h0 : 0 ≤ p)
    (h1 : p ≤ 1) : p/2 ≤ 1 - G n j p := by
  rcases eq_or_lt_of_le hj1 with h | h
  · subst h
    rw [G_one]
    have : (1-p)^(n-1) ≤ (1-p)^1 := pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
    rw [pow_one] at this; linarith
  · have h2 : G n j p ≤ 1/2 := by
      refine (G_le hj (by omega) h0 h1).trans ?_
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)
    linarith

lemma G_lt_one {n j : ℕ} {p : ℝ} (hj1 : 1 ≤ j) (hj : j ≤ n) (hn : 2 ≤ n) (h0 : 0 < p)
    (h1 : p ≤ 1) : G n j p < 1 := by
  have := one_sub_G_ge hj1 hj hn h0.le h1; linarith

lemma pos_of_c {c t : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1) (ht0 : 0 ≤ t) (ht : t < 1) : 0 < 1 - c*t := by
  nlinarith [mul_le_mul_of_nonneg_right hc ht0]

/-! ### integrability, including the singular end `c = 1` -/

lemma integrable_psi {n j k : ℕ} {c : ℝ} (hj1 : 1 ≤ j) (hj : j ≤ n) (hn : 2 ≤ n)
    (hc0 : 0 ≤ c) (hc : c ≤ 1) :
    IntervalIntegrable (fun p => psi c (G n j p) * w n k p) volume 0 1 := by
  have hb : IntervalIntegrable (fun p : ℝ => log 2 - log p) volume 0 1 :=
    intervalIntegrable_const.sub intervalIntegrable_log'
  refine hb.mono_fun' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    have := (G_cont n j).measurable
    have := (w_cont n k).measurable
    unfold psi; fun_prop
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun p hp => ?_
    rw [uIoc_of_le zero_le_one] at hp
    obtain ⟨h0, h1⟩ := hp
    have hG0 : 0 ≤ G n j p := G_nonneg h0.le h1
    have hG1 : G n j p < 1 := G_lt_one hj1 hj hn h0 h1
    have hlow : p/2 ≤ 1 - c * G n j p := by
      have := one_sub_G_ge hj1 hj hn h0.le h1
      nlinarith [mul_le_mul_of_nonneg_right hc hG0]
    have hle : 1 - c * G n j p ≤ 1 := by nlinarith [mul_nonneg hc0 hG0]
    have hpos : 0 < 1 - c * G n j p := by linarith
    have hw0 : 0 ≤ w n k p := by
      unfold w; have : 0 ≤ 1 - p := by linarith
      positivity
    have hw1 : w n k p ≤ 1 := by
      unfold w; have : 0 ≤ 1 - p := by linarith
      exact mul_le_one₀ (pow_le_one₀ h0.le h1) (by positivity) (pow_le_one₀ this (by linarith))
    have hpsi : 0 ≤ psi c (G n j p) := by
      unfold psi; rw [neg_nonneg]; exact log_nonpos hpos.le hle
    have hpsi2 : psi c (G n j p) ≤ log 2 - log p := by
      have : log (p/2) ≤ log (1 - c * G n j p) := log_le_log (by linarith) hlow
      rw [log_div h0.ne' two_ne_zero] at this
      unfold psi; linarith
    rw [Real.norm_of_nonneg (mul_nonneg hpsi hw0)]
    calc psi c (G n j p) * w n k p ≤ psi c (G n j p) * 1 := mul_le_mul_of_nonneg_left hw1 hpsi
      _ ≤ _ := by rw [mul_one]; exact hpsi2

/-! ### single crossing -/

def S (n j : ℕ) (p : ℝ) : ℝ := j * b n j p - ∑ i ∈ range j, b n i p

lemma G_diff {n j : ℕ} (hj : 1 ≤ j) (p : ℝ) : G n (j+1) p - G n j p = S n j p / (j*(j+1)) := by
  have : (j:ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  have : (j:ℝ)+1 ≠ 0 := by positivity
  unfold G S; rw [sum_range_succ]; push_cast; field_simp; ring

lemma cross {n j : ℕ} (hj : 1 ≤ j) (hjn : j + 1 ≤ n) :
    ∃ p0 ∈ Ioo (0:ℝ) 1, (∀ p ∈ Ioo (0:ℝ) 1, p < p0 → S n j p < 0) ∧
      (∀ p ∈ Ioo (0:ℝ) 1, p0 < p → 0 < S n j p) ∧ S n j p0 = 0 := by
  set a : ℕ → ℝ := fun i => ((n-1).choose i : ℝ) / ((n-1).choose j : ℝ) with ha
  set F : ℝ → ℝ := fun x => (j:ℝ) - ∑ i ∈ range j, a i * x^(j-i) with hF
  have hCj : (0:ℝ) < ((n-1).choose j : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have ha0 : ∀ i ∈ range j, 0 < a i := fun i hi => by
    have : i ≤ n-1 := by simp at hi; omega
    exact div_pos (by exact_mod_cast Nat.choose_pos this) hCj
  have hSF : ∀ p ∈ Ioo (0:ℝ) 1, S n j p = b n j p * F ((1-p)/p) := by
    intro p hp
    have hp0 : p ≠ 0 := hp.1.ne'
    rw [hF]; simp only; unfold S
    rw [mul_sub, mul_comm (b n j p), mul_sum]; congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi' : i < j := by simpa using hi
    unfold b; rw [ha]; simp only
    rw [div_pow, show n-1-i = (n-1-j) + (j-i) by omega, pow_add]
    have e : p^j = p^i * p^(j-i) := by rw [← pow_add]; congr 1; omega
    rw [e]; field_simp
  have hFanti : ∀ x y : ℝ, 0 ≤ x → x < y → F y < F x := by
    intro x y hx hxy
    rw [hF]; simp only
    have : ∑ i ∈ range j, a i * x^(j-i) < ∑ i ∈ range j, a i * y^(j-i) := by
      refine sum_lt_sum_of_nonempty ⟨0, by simp; omega⟩ fun i hi => ?_
      have hi' : i < j := by simpa using hi
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx (by omega)) (ha0 i hi)
    linarith
  have hFc : Continuous F := by rw [hF]; fun_prop
  have hF0 : F 0 = j := by
    rw [hF]; simp only
    rw [sum_eq_zero, sub_zero]
    intro i hi
    have : i < j := by simpa using hi
    rw [zero_pow (by omega), mul_zero]
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ F M < 0 := by
    have h1 : 0 < a (j-1) := ha0 _ (by simp; omega)
    refine ⟨((j:ℝ)+1) / a (j-1), by positivity, ?_⟩
    have h2 : a (j-1) * (((j:ℝ)+1) / a (j-1))^(j-(j-1))
        ≤ ∑ i ∈ range j, a i * (((j:ℝ)+1) / a (j-1))^(j-i) :=
      single_le_sum (f := fun i => a i * (((j:ℝ)+1) / a (j-1))^(j-i))
        (fun i hi => mul_nonneg (ha0 i hi).le (by positivity)) (by simp; omega)
    rw [show j-(j-1) = 1 by omega, pow_one, mul_div_cancel₀ _ h1.ne'] at h2
    rw [hF]; simp only; linarith
  obtain ⟨x0, hx0, hx0F⟩ : ∃ x ∈ Icc 0 M, F x = 0 :=
    intermediate_value_Icc' hM0 hFc.continuousOn ⟨hM.le, by rw [hF0]; positivity⟩
  have hx00 : 0 < x0 := by
    rcases eq_or_lt_of_le hx0.1 with h | h
    · rw [← h, hF0] at hx0F
      have : (1:ℝ) ≤ j := by exact_mod_cast hj
      linarith
    · exact h
  have h1x : (0:ℝ) < 1 + x0 := by linarith
  have hp0 : 1/(1+x0) ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity, by rw [div_lt_one h1x]; linarith⟩
  have hx : (1 - 1/(1+x0)) / (1/(1+x0)) = x0 := by field_simp; ring
  have hbpos : ∀ p ∈ Ioo (0:ℝ) 1, 0 < b n j p := fun p hp => by
    have : 0 < 1 - p := by linarith [hp.2]
    have := hp.1
    unfold b; positivity
  have hX : ∀ p q : ℝ, 0 < p → p < q → (1-q)/q < (1-p)/p := by
    intro p q hp hpq
    have hq : 0 < q := hp.trans hpq
    rw [div_lt_div_iff₀ hq hp]; nlinarith
  refine ⟨_, hp0, fun p hp h => ?_, fun p hp h => ?_, ?_⟩
  · rw [hSF p hp]
    have h2 := hX p _ hp.1 h
    rw [hx] at h2
    have := hFanti x0 _ hx0.1 h2
    exact mul_neg_of_pos_of_neg (hbpos p hp) (by linarith)
  · rw [hSF p hp]
    have h2 := hX _ p hp0.1 h
    rw [hx] at h2
    have h3 : 0 ≤ (1-p)/p := div_nonneg (by linarith [hp.2]) hp.1.le
    have := hFanti _ x0 h3 h2
    exact mul_pos (hbpos p hp) (by linarith)
  · rw [hSF _ hp0, hx, hx0F, mul_zero]

lemma G_anti {n j : ℕ} (hj : 1 ≤ j) (hjn : j + 1 ≤ n) : AntitoneOn (G n j) (Icc 0 1) := by
  have hb : ∀ i p, b n i p = (bernsteinPolynomial ℝ (n-1) i).eval p := by
    intro i p; simp [b, bernsteinPolynomial]
  have hd : ∀ m : ℕ, Polynomial.derivative (∑ i ∈ range (m+1), bernsteinPolynomial ℝ (n-1) i)
      = -(( n-1 : ℕ) : Polynomial ℝ) * bernsteinPolynomial ℝ (n-1-1) m := by
    intro m
    induction m with
    | zero => simp [bernsteinPolynomial.derivative_zero]
    | succ m ih =>
      rw [sum_range_succ, map_add, ih, bernsteinPolynomial.derivative_succ]; ring
  have hf : G n j = fun p => (∑ i ∈ range j, bernsteinPolynomial ℝ (n-1) i).eval p / j := by
    funext p; unfold G; rw [Polynomial.eval_finsetSum]; simp only [hb]
  rw [hf]
  obtain ⟨m, rfl⟩ : ∃ m, j = m+1 := ⟨j-1, by omega⟩
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
  · exact ((Polynomial.continuous _).div_const _).continuousOn
  · exact ((Polynomial.differentiable _).div_const _).differentiableOn
  · intro x hx
    rw [interior_Icc] at hx
    rw [deriv_div_const, Polynomial.deriv, hd]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (Nat.cast_nonneg _)
    have h1 : 0 ≤ 1 - x := by linarith [hx.2]
    have := hx.1
    have : 0 ≤ (bernsteinPolynomial ℝ (n-1-1) m).eval x := by
      simp [bernsteinPolynomial]; positivity
    simp only [neg_mul, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_natCast]
    exact neg_nonpos.2 (mul_nonneg (Nat.cast_nonneg _) this)

/-- the crossing data in terms of `G` -/
lemma cross_G {n j : ℕ} (hj : 1 ≤ j) (hjn : j + 2 ≤ n) :
    ∃ p0 ∈ Ioo (0:ℝ) 1,
      (∀ p ∈ Ioo (0:ℝ) 1, p < p0 → G n (j+1) p ≤ G n j p ∧ G n j p0 ≤ G n (j+1) p) ∧
      (∀ p ∈ Ioo (0:ℝ) 1, p0 < p → G n j p ≤ G n (j+1) p ∧ G n (j+1) p ≤ G n j p0) := by
  obtain ⟨p0, hp0, hneg, hpos, h0⟩ := cross (n := n) hj (by omega)
  have hden : (0:ℝ) < j*(j+1) := by
    have : (0:ℝ) < j := by exact_mod_cast hj
    positivity
  have he : G n (j+1) p0 = G n j p0 := by
    have := G_diff (n := n) hj p0; rw [h0, zero_div] at this; linarith
  have ha := G_anti (n := n) (j := j+1) (by omega) (by omega)
  refine ⟨p0, hp0, fun p hp h => ?_, fun p hp h => ?_⟩
  · have d := G_diff (n := n) hj p
    have : S n j p / (j*(j+1)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (hneg p hp h).le hden.le
    refine ⟨by linarith, ?_⟩
    rw [← he]; exact ha (Ioo_subset_Icc_self hp) (Ioo_subset_Icc_self hp0) h.le
  · have d := G_diff (n := n) hj p
    have : 0 ≤ S n j p / (j*(j+1)) := div_nonneg (hpos p hp h).le hden.le
    refine ⟨by linarith, ?_⟩
    rw [← he]; exact ha (Ioo_subset_Icc_self hp0) (Ioo_subset_Icc_self hp) h.le


/-! ### Beta moments -/

def mom (a N : ℕ) : ℝ := ∫ p in (0:ℝ)..1, p^a * (1-p)^N

lemma mom_zero (N : ℕ) : mom 0 N = 1/(N+1) := by
  unfold mom
  simp only [pow_zero, one_mul]
  rw [integral_comp_sub_left (fun x : ℝ => x^N) 1]
  simp [integral_pow]

lemma mom_succ (a N : ℕ) : mom (a+1) N = (a+1)/(N+1) * mom a (N+1) := by
  have hN : (N:ℝ)+1 ≠ 0 := by positivity
  have hu : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt (fun p : ℝ => p^(a+1)) (((a:ℝ)+1) * x^a) x := by
    intro x _
    simpa using hasDerivAt_pow (a+1) x
  have hv : ∀ x ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun p : ℝ => -(1-p)^(N+1)/((N:ℝ)+1)) ((1-x)^N) x := by
    intro x _
    have h := ((((hasDerivAt_id x).const_sub 1).pow (N+1)).neg).div_const ((N:ℝ)+1)
    refine h.congr_deriv ?_
    simp only [id_eq, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    field_simp
  have h := integral_mul_deriv_eq_deriv_mul hu hv
    ((by fun_prop : Continuous fun x : ℝ => ((a:ℝ)+1) * x^a).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x : ℝ => (1-x)^N).intervalIntegrable _ _)
  unfold mom
  rw [h]
  have e : (fun x : ℝ => ((a:ℝ)+1) * x^a * (-(1-x)^(N+1)/((N:ℝ)+1)))
      = fun x => (-(((a:ℝ)+1)/((N:ℝ)+1))) * (x^a * (1-x)^(N+1)) := by
    funext x; ring
  rw [e, intervalIntegral.integral_const_mul]
  simp

lemma mom_eq (a N : ℕ) : mom a N = a.factorial * N.factorial / (a+N+1).factorial := by
  induction a generalizing N with
  | zero =>
    have : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
    have : (N:ℝ)+1 ≠ 0 := by positivity
    rw [mom_zero, Nat.zero_add, Nat.factorial_succ N]; push_cast [Nat.factorial_zero]; field_simp
  | succ a ih =>
    have : (N:ℝ)+1 ≠ 0 := by positivity
    have : ((a+1+N+1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    rw [mom_succ, ih, show a+(N+1)+1 = a+1+N+1 by omega, Nat.factorial_succ a, Nat.factorial_succ N]
    push_cast; field_simp

lemma mom_prod (a N : ℕ) : mom a N = a.factorial / ∏ i ∈ range (a+1), ((N:ℝ)+1+i) := by
  have h : N.factorial * (∏ i ∈ range (a+1), (N+1+i)) = (a+N+1).factorial := by
    rw [← Nat.ascFactorial_eq_prod_range, Nat.factorial_mul_ascFactorial]; congr 1; omega
  have h' : (N.factorial:ℝ) * (∏ i ∈ range (a+1), ((N:ℝ)+1+i)) = (a+N+1).factorial := by
    exact_mod_cast h
  have : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  rw [mom_eq, ← h', mul_comm (a.factorial:ℝ), mul_div_mul_left _ _ this]

def termFun (t : ℝ × ℕ × ℕ) (p : ℝ) : ℝ := t.1 * (p^t.2.1 * (1-p)^t.2.2)
def listFun (l : List (ℝ × ℕ × ℕ)) (p : ℝ) : ℝ := (l.map fun t => termFun t p).sum

lemma listFun_cont (l : List (ℝ × ℕ × ℕ)) : Continuous (listFun l) := by
  induction l with
  | nil => unfold listFun; simp; exact continuous_const
  | cons t l ih =>
    have : listFun (t::l) = fun p => termFun t p + listFun l p := by
      funext p; simp [listFun]
    rw [this]; exact (by unfold termFun; fun_prop : Continuous (termFun t)).add ih

lemma int_list (l : List (ℝ × ℕ × ℕ)) :
    ∫ p in (0:ℝ)..1, listFun l p = (l.map fun t => t.1 * mom t.2.1 t.2.2).sum := by
  induction l with
  | nil => simp [listFun]
  | cons t l ih =>
    have : listFun (t::l) = fun p => termFun t p + listFun l p := by
      funext p; simp [listFun]
    rw [this, intervalIntegral.integral_add
      ((by unfold termFun; fun_prop : Continuous (termFun t)).intervalIntegrable _ _)
      ((listFun_cont l).intervalIntegrable _ _), ih]
    simp [termFun, mom]

/-- a polynomial lower bound with positive integral -/
lemma pos_of_cert {l : List (ℝ × ℕ × ℕ)} {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hpos : 0 < (l.map fun t => t.1 * mom t.2.1 t.2.2).sum)
    (h : ∀ p ∈ Ioo (0:ℝ) 1, listFun l p ≤ f p) : 0 < ∫ p in (0:ℝ)..1, f p := by
  rw [← int_list] at hpos
  exact hpos.trans_le (integral_mono_on_of_le_Ioo zero_le_one
    ((listFun_cont l).intervalIntegrable _ _) hf h)


/-! ### certificates (generated by gen.py) -/

def cert2 (m : ℕ) : List (ℝ × ℕ × ℕ) :=
  [((-1/2 : ℝ), 2, 2*m+3),
    ((-1/4 : ℝ), 2, 3*m+5),
    ((-1/4 : ℝ), 2, 4*m+7),
    (((-m - 2)/2 : ℝ), 3, 2*m+3),
    (((-m - 2)/2 : ℝ), 3, 3*m+5),
    ((3*(-m - 2)/4 : ℝ), 3, 4*m+7),
    (((m^2 + 5*m + 6)/2 : ℝ), 4, 2*m+2),
    (((m^2 + 5*m + 6)/4 : ℝ), 4, 3*m+4),
    (((-m^2 - 4*m - 4)/4 : ℝ), 4, 3*m+5),
    (((m^2 + 5*m + 6)/8 : ℝ), 4, 4*m+6),
    ((3*(-m^2 - 4*m - 4)/4 : ℝ), 4, 4*m+7),
    (((m^3 + 7*m^2 + 16*m + 12)/4 : ℝ), 5, 3*m+4),
    (((m^3 + 7*m^2 + 16*m + 12)/4 : ℝ), 5, 4*m+6),
    (((-m^3 - 6*m^2 - 12*m - 8)/4 : ℝ), 5, 4*m+7),
    (((m^4 + 9*m^3 + 30*m^2 + 44*m + 24)/8 : ℝ), 6, 4*m+6)]

set_option maxHeartbeats 4000000 in
theorem cert2_pos (m : ℕ) : 0 < (((cert2 m).map fun t => t.1 * mom t.2.1 t.2.2).sum) := by
  have h : (((cert2 m).map fun t => t.1 * mom t.2.1 t.2.2).sum) = ((107900*m^10 + 5595696*m^9 + 95053199*m^8 + 840212929*m^7 + 4529280136*m^6 + 15948463459*m^5 + 37637189786*m^4 + 59233770586*m^3 + 59789610179*m^2 + 35067075330*m + 9095889600) / (48 * (m + 2)^1 * (m + 3)^1 * (2*m + 3)^1 * (2*m + 5)^1 * (2*m + 7)^1 * (3*m + 5)^1 * (3*m + 7)^1 * (3*m + 8)^1 * (3*m + 10)^1 * (4*m + 7)^1 * (4*m + 9)^1 * (4*m + 11)^1 * (4*m + 13)^1) : ℝ) := by
    simp only [cert2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mom_prod, prod_range_succ, prod_range_zero, Nat.factorial]
    push_cast
    field_simp
    ring
  rw [h]; positivity

def cert3 (m : ℕ) : List (ℝ × ℕ × ℕ) :=
  [((-1/3 : ℝ), 3, 2*m+3),
    ((-1/9 : ℝ), 3, 3*m+5),
    ((-1/18 : ℝ), 3, 4*m+7),
    (((-m - 2)/3 : ℝ), 4, 2*m+3),
    ((2*(-m - 2)/9 : ℝ), 4, 3*m+5),
    (((-m - 2)/6 : ℝ), 4, 4*m+7),
    (((-m^2 - 5*m - 6)/6 : ℝ), 5, 2*m+3),
    (((-2*m^2 - 9*m - 10)/9 : ℝ), 5, 3*m+5),
    (((-3*m^2 - 13*m - 14)/12 : ℝ), 5, 4*m+7),
    (((m^3 + 9*m^2 + 26*m + 24)/6 : ℝ), 6, 2*m+2),
    (((m^3 + 9*m^2 + 26*m + 24)/18 : ℝ), 6, 3*m+4),
    (((-m^3 - 7*m^2 - 16*m - 12)/9 : ℝ), 6, 3*m+5),
    (((-4*m^3 - 27*m^2 - 60*m - 44)/18 : ℝ), 6, 4*m+7),
    (((m^4 + 11*m^3 + 44*m^2 + 76*m + 48)/18 : ℝ), 7, 3*m+4),
    (((-m^4 - 10*m^3 - 37*m^2 - 60*m - 36)/36 : ℝ), 7, 3*m+5),
    (((-3*m^4 - 28*m^3 - 97*m^2 - 148*m - 84)/24 : ℝ), 7, 4*m+7),
    (((m^5 + 14*m^4 + 77*m^3 + 208*m^2 + 276*m + 144)/36 : ℝ), 8, 3*m+4),
    (((-m^5 - 12*m^4 - 57*m^3 - 134*m^2 - 156*m - 72)/24 : ℝ), 8, 4*m+7),
    (((-m^6 - 15*m^5 - 93*m^4 - 305*m^3 - 558*m^2 - 540*m - 216)/144 : ℝ), 9, 4*m+7)]

set_option maxHeartbeats 4000000 in
theorem cert3_pos (m : ℕ) : 0 < (((cert3 m).map fun t => t.1 * mom t.2.1 t.2.2).sum) := by
  have h : (((cert3 m).map fun t => t.1 * mom t.2.1 t.2.2).sum) = ((2089390412*m^14 + 101456478920*m^13 + 2247714811797*m^12 + 30177934594288*m^11 + 274742024179803*m^10 + 1796283888986274*m^9 + 8705286159147499*m^8 + 31789127498667340*m^7 + 87942485840102625*m^6 + 183483329056877546*m^5 + 284288206959295584*m^4 + 317257800772432032*m^3 + 241097685970400280*m^2 + 111688538169243600*m + 23796112420080000) / (864 * (m + 2)^1 * (m + 3)^1 * (m + 4)^1 * (2*m + 3)^1 * (2*m + 5)^1 * (2*m + 7)^1 * (2*m + 9)^1 * (3*m + 5)^1 * (3*m + 7)^1 * (3*m + 8)^1 * (3*m + 10)^1 * (3*m + 11)^1 * (3*m + 13)^1 * (4*m + 9)^1 * (4*m + 11)^1 * (4*m + 13)^1 * (4*m + 15)^1 * (4*m + 17)^1) : ℝ) := by
    simp only [cert3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mom_prod, prod_range_succ, prod_range_zero, Nat.factorial]
    push_cast
    field_simp
    ring
  rw [h]; positivity

def certOne (m : ℕ) : List (ℝ × ℕ × ℕ) :=
  [((-1/(3*(m + 3)) : ℝ), 1, 3*m+8),
    ((1/2 : ℝ), 2, 2*m+3),
    ((-1 : ℝ), 2, 2*m+4),
    ((1/8 : ℝ), 2, 3*m+5),
    ((-1/2 : ℝ), 2, 3*m+7),
    ((1/24 : ℝ), 2, 4*m+7),
    (((m + 2)/2 : ℝ), 3, 2*m+3),
    (((m + 2)/4 : ℝ), 3, 3*m+5),
    (((m + 2)/8 : ℝ), 3, 4*m+7),
    (((m^2 + 4*m + 4)/8 : ℝ), 4, 3*m+5),
    (((m^2 + 4*m + 4)/8 : ℝ), 4, 4*m+7),
    (((m^3 + 6*m^2 + 12*m + 8)/24 : ℝ), 5, 4*m+7)]

set_option maxHeartbeats 4000000 in
theorem certOne_pos (m : ℕ) : 0 < (((certOne m).map fun t => t.1 * mom t.2.1 t.2.2).sum) := by
  have h : (((certOne m).map fun t => t.1 * mom t.2.1 t.2.2).sum) = ((73518*m^8 + 2065797*m^7 + 24290192*m^6 + 158098897*m^5 + 627760319*m^4 + 1564772992*m^3 + 2399129051*m^2 + 2073576034*m + 774879840) / (288 * (m + 2)^1 * (2*m + 5)^1 * (2*m + 7)^1 * (3*m + 7)^1 * (3*m + 8)^1 * (3*m + 10)^1 * (4*m + 9)^1 * (4*m + 11)^1 * (4*m + 13)^1 * (m + 3)^2) : ℝ) := by
    simp only [certOne, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mom_prod, prod_range_succ, prod_range_zero, Nat.factorial]
    push_cast
    field_simp
    ring
  rw [h]; positivity

def certU (m : ℕ) : List (ℝ × ℕ × ℕ) :=
  [((1/2 : ℝ), 1, 2*m+4),
    ((1/8 : ℝ), 1, 3*m+6),
    ((1/24 : ℝ), 1, 4*m+8),
    ((1/32 : ℝ), 1, 5*m+10),
    (((m + 2)/2 : ℝ), 2, 2*m+4),
    (((m + 2)/4 : ℝ), 2, 3*m+6),
    (((m + 2)/8 : ℝ), 2, 4*m+8),
    (((m + 2)/8 : ℝ), 2, 5*m+10),
    (((m^2 + 4*m + 4)/8 : ℝ), 3, 3*m+6),
    (((m^2 + 4*m + 4)/8 : ℝ), 3, 4*m+8),
    ((3*(m^2 + 4*m + 4)/16 : ℝ), 3, 5*m+10),
    (((m^3 + 6*m^2 + 12*m + 8)/24 : ℝ), 4, 4*m+8),
    (((m^3 + 6*m^2 + 12*m + 8)/8 : ℝ), 4, 5*m+10),
    (((m^4 + 8*m^3 + 24*m^2 + 32*m + 16)/32 : ℝ), 5, 5*m+10)]

def certL (m : ℕ) : List (ℝ × ℕ × ℕ) :=
  [((1 : ℝ), 1, 2*m+5),
    ((1/2 : ℝ), 1, 3*m+8),
    ((1/3 : ℝ), 1, 4*m+11),
    ((1/4 : ℝ), 1, 5*m+14),
    ((1/5 : ℝ), 1, 6*m+17)]

set_option maxHeartbeats 4000000 in
theorem certLU_pos (m : ℕ) : 0 < (((certL m).map fun t => t.1 * mom t.2.1 t.2.2).sum - ((certU m).map fun t => t.1 * mom t.2.1 t.2.2).sum) := by
  have h : (((certL m).map fun t => t.1 * mom t.2.1 t.2.2).sum - ((certU m).map fun t => t.1 * mom t.2.1 t.2.2).sum) = ((2090880000*m^13 + 69282726204*m^12 + 1050474812612*m^11 + 9637819900789*m^10 + 59599142799699*m^9 + 261742619984985*m^8 + 837303581276490*m^7 + 1966659212179695*m^6 + 3368684580517135*m^5 + 4109898769070219*m^4 + 3401555410428144*m^3 + 1731682175994108*m^2 + 429086401017120*m + 16324135027200) / (480 * (m + 3)^1 * (2*m + 5)^1 * (2*m + 7)^1 * (3*m + 7)^1 * (3*m + 8)^1 * (3*m + 10)^1 * (4*m + 9)^1 * (4*m + 11)^1 * (4*m + 13)^1 * (5*m + 11)^1 * (5*m + 12)^1 * (5*m + 13)^1 * (5*m + 14)^1 * (5*m + 16)^1 * (6*m + 19)^1) : ℝ) := by
    simp only [certU, certL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mom_prod, prod_range_succ, prod_range_zero, Nat.factorial]
    push_cast
    field_simp
    ring
  rw [h]; positivity

def certThree  : List (ℝ × ℕ × ℕ) :=
  [((-1/26 : ℝ), 0, 26),
    ((1/2 : ℝ), 1, 2),
    ((-7/8 : ℝ), 1, 3),
    ((1/24 : ℝ), 1, 4),
    ((-31/64 : ℝ), 1, 5),
    ((1/160 : ℝ), 1, 6),
    ((-127/384 : ℝ), 1, 7),
    ((-1/4 : ℝ), 1, 9),
    ((-1/5 : ℝ), 1, 11),
    ((-1/6 : ℝ), 1, 13),
    ((-1/7 : ℝ), 1, 15),
    ((-1/8 : ℝ), 1, 17),
    ((-1/9 : ℝ), 1, 19),
    ((-1/10 : ℝ), 1, 21),
    ((-1/11 : ℝ), 1, 23),
    ((-1/12 : ℝ), 1, 25),
    ((1/2 : ℝ), 2, 2),
    ((1/4 : ℝ), 2, 3),
    ((1/8 : ℝ), 2, 4),
    ((1/16 : ℝ), 2, 5),
    ((1/32 : ℝ), 2, 6),
    ((1/64 : ℝ), 2, 7),
    ((1/8 : ℝ), 3, 3),
    ((1/8 : ℝ), 3, 4),
    ((3/32 : ℝ), 3, 5),
    ((1/16 : ℝ), 3, 6),
    ((5/128 : ℝ), 3, 7),
    ((1/24 : ℝ), 4, 4),
    ((1/16 : ℝ), 4, 5),
    ((1/16 : ℝ), 4, 6),
    ((5/96 : ℝ), 4, 7),
    ((1/64 : ℝ), 5, 5),
    ((1/32 : ℝ), 5, 6),
    ((5/128 : ℝ), 5, 7),
    ((1/160 : ℝ), 6, 6),
    ((1/64 : ℝ), 6, 7),
    ((1/384 : ℝ), 7, 7)]

set_option maxHeartbeats 4000000 in
theorem certThree_pos  : 0 < ((certThree.map fun t => t.1 * mom t.2.1 t.2.2).sum) := by
  have h : ((certThree.map fun t => t.1 * mom t.2.1 t.2.2).sum) = ((143022707) / 550720684800 : ℝ) := by
    simp only [certThree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mom_prod, prod_range_succ, prod_range_zero, Nat.factorial]
    norm_num [Nat.factorial]
  rw [h]; norm_num

def certF  : List (ℝ × ℕ × ℕ) :=
  [((97/100 : ℝ), 1, 5),
    ((9409/20000 : ℝ), 1, 8),
    ((912673/3000000 : ℝ), 1, 11),
    ((88529281/400000000 : ℝ), 1, 14),
    ((8587340257/50000000000 : ℝ), 1, 17),
    ((832972004929/6000000000000 : ℝ), 1, 20),
    ((80798284478113/700000000000000 : ℝ), 1, 23),
    ((7837433594376961/80000000000000000 : ℝ), 1, 26),
    ((760231058654565217/9000000000000000000 : ℝ), 1, 29),
    ((73742412689492826049/1000000000000000000000 : ℝ), 1, 32),
    ((7153014030880804126753/110000000000000000000000 : ℝ), 1, 35),
    ((693842360995438000295041/12000000000000000000000000 : ℝ), 1, 38)]

def certF2  : List (ℝ × ℕ × ℕ) :=
  [((97/200 : ℝ), 1, 4),
    ((9409/80000 : ℝ), 1, 6),
    ((912673/24000000 : ℝ), 1, 8),
    ((88529281/6400000000 : ℝ), 1, 10),
    ((8587340257/824000000000 : ℝ), 1, 12),
    ((97/100 : ℝ), 2, 4),
    ((9409/20000 : ℝ), 2, 6),
    ((912673/4000000 : ℝ), 2, 8),
    ((88529281/800000000 : ℝ), 2, 10),
    ((8587340257/82400000000 : ℝ), 2, 12),
    ((9409/20000 : ℝ), 3, 6),
    ((912673/2000000 : ℝ), 3, 8),
    ((265587843/800000000 : ℝ), 3, 10),
    ((8587340257/20600000000 : ℝ), 3, 12),
    ((912673/3000000 : ℝ), 4, 8),
    ((88529281/200000000 : ℝ), 4, 10),
    ((8587340257/10300000000 : ℝ), 4, 12),
    ((88529281/400000000 : ℝ), 5, 10),
    ((8587340257/10300000000 : ℝ), 5, 12),
    ((8587340257/25750000000 : ℝ), 6, 12)]

def certF3  : List (ℝ × ℕ × ℕ) :=
  [((1/3 : ℝ), 1, 5),
    ((1/18 : ℝ), 1, 8),
    ((1/81 : ℝ), 1, 11),
    ((1/324 : ℝ), 1, 14),
    ((1/1215 : ℝ), 1, 17),
    ((1/2916 : ℝ), 1, 20),
    ((1 : ℝ), 2, 4),
    ((1/3 : ℝ), 2, 7),
    ((1/9 : ℝ), 2, 10),
    ((1/27 : ℝ), 2, 13),
    ((1/81 : ℝ), 2, 16),
    ((1/162 : ℝ), 2, 19),
    ((1 : ℝ), 3, 3),
    ((5/6 : ℝ), 3, 6),
    ((4/9 : ℝ), 3, 9),
    ((11/54 : ℝ), 3, 12),
    ((7/81 : ℝ), 3, 15),
    ((17/324 : ℝ), 3, 18),
    ((1 : ℝ), 4, 5),
    ((1 : ℝ), 4, 8),
    ((2/3 : ℝ), 4, 11),
    ((10/27 : ℝ), 4, 14),
    ((5/18 : ℝ), 4, 17),
    ((1/2 : ℝ), 5, 4),
    ((4/3 : ℝ), 5, 7),
    ((17/12 : ℝ), 5, 10),
    ((29/27 : ℝ), 5, 13),
    ((55/54 : ℝ), 5, 16),
    ((1 : ℝ), 6, 6),
    ((2 : ℝ), 6, 9),
    ((11/5 : ℝ), 6, 12),
    ((49/18 : ℝ), 6, 15),
    ((1/3 : ℝ), 7, 5),
    ((11/6 : ℝ), 7, 8),
    ((29/9 : ℝ), 7, 11),
    ((587/108 : ℝ), 7, 14),
    ((1 : ℝ), 8, 7),
    ((10/3 : ℝ), 8, 10),
    ((49/6 : ℝ), 8, 13),
    ((1/4 : ℝ), 9, 6),
    ((7/3 : ℝ), 9, 9),
    ((55/6 : ℝ), 9, 12),
    ((1 : ℝ), 10, 8),
    ((15/2 : ℝ), 10, 11),
    ((1/5 : ℝ), 11, 7),
    ((17/4 : ℝ), 11, 10),
    ((3/2 : ℝ), 12, 9),
    ((1/4 : ℝ), 13, 8)]

set_option maxHeartbeats 4000000 in
theorem certF12_pos  : 0 < ((certF.map fun t => t.1 * mom t.2.1 t.2.2).sum - (certF2.map fun t => t.1 * mom t.2.1 t.2.2).sum) := by
  have h : ((certF.map fun t => t.1 * mom t.2.1 t.2.2).sum - (certF2.map fun t => t.1 * mom t.2.1 t.2.2).sum) = ((49048726141824602351946464964750251) / 55004691661920000000000000000000000000 : ℝ) := by
    simp only [certF, certF2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mom_prod, prod_range_succ, prod_range_zero, Nat.factorial]
    norm_num [Nat.factorial]
  rw [h]; norm_num

set_option maxHeartbeats 4000000 in
theorem certF13_pos  : 0 < ((certF.map fun t => t.1 * mom t.2.1 t.2.2).sum - (certF3.map fun t => t.1 * mom t.2.1 t.2.2).sum) := by
  have h : ((certF.map fun t => t.1 * mom t.2.1 t.2.2).sum - (certF3.map fun t => t.1 * mom t.2.1 t.2.2).sum) = ((32215869306674583522568514552975587) / 9982180787040000000000000000000000000 : ℝ) := by
    simp only [certF, certF3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mom_prod, prod_range_succ, prod_range_zero, Nat.factorial]
    norm_num [Nat.factorial]
  rw [h]; norm_num

/-! ### the two single-crossing transfers -/

lemma weighted {d r g : ℝ → ℝ} {p0 K : ℝ} (hd : IntervalIntegrable d volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) (he : ∀ p ∈ Ioo (0:ℝ) 1, g p = d p * r p)
    (h1 : ∀ p ∈ Ioo (0:ℝ) 1, p < p0 → d p ≤ 0 ∧ r p ≤ K)
    (h2 : ∀ p ∈ Ioo (0:ℝ) 1, p0 < p → 0 ≤ d p ∧ K ≤ r p) :
    K * ∫ p in (0:ℝ)..1, d p ≤ ∫ p in (0:ℝ)..1, g p := by
  rw [← intervalIntegral.integral_const_mul]
  refine integral_mono_ae_restrict zero_le_one (hd.const_mul K) hg ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [Measure.ae_ne volume p0, Measure.ae_ne volume 0, Measure.ae_ne volume 1]
    with p hp hp0 hp1 hI
  have hm : p ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hI.1 hp0.symm, lt_of_le_of_ne hI.2 hp1⟩
  rw [he p hm]
  rcases lt_or_gt_of_ne hp with h | h
  · obtain ⟨a, b⟩ := h1 p hm h
    nlinarith [mul_nonneg_of_nonpos_of_nonpos a (sub_nonpos.2 b)]
  · obtain ⟨a, b⟩ := h2 p hm h
    nlinarith [mul_nonneg a (sub_nonneg.2 b)]

/-- `J(j+1) - J(j)` -/
def D (n k j : ℕ) (c : ℝ) : ℝ := J n k (j+1) c - J n k j c
def dfun (n k j : ℕ) (c p : ℝ) : ℝ := (psi c (G n (j+1) p) - psi c (G n j p)) * w n k p

lemma dfun_int {n k j : ℕ} {c : ℝ} (hj : 1 ≤ j) (hjn : j + 2 ≤ n) (hc0 : 0 ≤ c) (hc : c ≤ 1) :
    IntervalIntegrable (dfun n k j c) volume 0 1 := by
  have h := (integrable_psi (k := k) (j := j+1) (by omega) (by omega : j+1 ≤ n) (by omega) hc0 hc).sub
    (integrable_psi (k := k) hj (by omega : j ≤ n) (by omega) hc0 hc)
  refine h.congr (fun p _ => ?_)
  simp only [dfun]; ring

lemma D_eq {n k j : ℕ} {c : ℝ} (hj : 1 ≤ j) (hjn : j + 2 ≤ n) (hc0 : 0 ≤ c) (hc : c ≤ 1) :
    D n k j c = ∫ p in (0:ℝ)..1, dfun n k j c p := by
  unfold D J
  rw [← intervalIntegral.integral_sub
    (integrable_psi (by omega) (by omega : j+1 ≤ n) (by omega) hc0 hc)
    (integrable_psi hj (by omega : j ≤ n) (by omega) hc0 hc)]
  exact intervalIntegral.integral_congr fun p _ => by simp only [dfun]; ring

lemma w_nonneg {n k : ℕ} {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) : 0 ≤ w n k p := by
  have : 0 ≤ 1 - p := by linarith [hp.2]
  have := hp.1
  unfold w; positivity

/-- from target rank `k0` to every worse target rank `k ≥ k0` -/
lemma step_k {n j k0 k : ℕ} {c : ℝ} (hj : 1 ≤ j) (hjn : j + 2 ≤ n) (hc0 : 0 ≤ c) (hc : c ≤ 1)
    (hk0 : 1 ≤ k0) (hk : k0 ≤ k) (hkn : k ≤ n) (h : 0 < D n k0 j c) : 0 < D n k j c := by
  obtain ⟨p0, hp0, h1, h2⟩ := cross_G hj hjn
  set r : ℝ → ℝ := fun p => (p/(1-p))^(k-k0) with hr
  have hK : 0 < r p0 := by
    have : 0 < 1 - p0 := by linarith [hp0.2]
    have := hp0.1
    simp only [hr]; positivity
  have hmono : ∀ x y : ℝ, 0 < x → x ≤ y → y < 1 → r x ≤ r y := by
    intro x y hx hxy hy
    have h1x : 0 < 1 - x := by linarith
    have h1y : 0 < 1 - y := by linarith
    refine pow_le_pow_left₀ (div_nonneg hx.le h1x.le) ?_ _
    rw [div_le_div_iff₀ h1x h1y]; nlinarith
  have hpsi : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b < 1 → psi c a ≤ psi c b := by
    intro a b ha hab hb
    unfold psi
    refine neg_le_neg (log_le_log (pos_of_c hc0 hc (ha.trans hab) hb) ?_)
    nlinarith [mul_le_mul_of_nonneg_left hab hc0]
  have hG : ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ G n j p ∧ G n j p < 1 ∧ 0 ≤ G n (j+1) p ∧ G n (j+1) p < 1 :=
    fun p hp => ⟨G_nonneg hp.1.le hp.2.le, G_lt_one hj (by omega) (by omega) hp.1 hp.2.le,
      G_nonneg hp.1.le hp.2.le, G_lt_one (by omega) (by omega) (by omega) hp.1 hp.2.le⟩
  rw [D_eq hj hjn hc0 hc] at h ⊢
  refine lt_of_lt_of_le (mul_pos hK h) (weighted (r := r) (p0 := p0) (dfun_int hj hjn hc0 hc)
    (dfun_int hj hjn hc0 hc) ?_ ?_ ?_)
  · intro p hp
    have h1p : (1:ℝ) - p ≠ 0 := by have := hp.2; linarith
    have e : w n k p = w n k0 p * r p := by
      simp only [w, hr]
      rw [div_pow, show k-1 = (k0-1) + (k-k0) by omega,
        show n-k0 = (n-k) + (k-k0) by omega, pow_add, pow_add]
      field_simp
    simp only [dfun, e]; ring
  · intro p hp hlt
    obtain ⟨a, b⟩ := h1 p hp hlt
    refine ⟨mul_nonpos_of_nonpos_of_nonneg ?_ (w_nonneg hp), hmono p p0 hp.1 hlt.le hp0.2⟩
    exact sub_nonpos.2 (hpsi _ _ (hG p hp).2.2.1 a (hG p hp).2.1)
  · intro p hp hlt
    obtain ⟨a, b⟩ := h2 p hp hlt
    refine ⟨mul_nonneg ?_ (w_nonneg hp), hmono p0 p hp0.1 hlt.le hp.2⟩
    exact sub_nonneg.2 (hpsi _ _ (hG p hp).1 a (hG p hp).2.2.2)

/-- convexity of `psi c'` as a function of `psi c`, for `c ≤ c'` -/
lemma psi_transfer {c c' t0 a b : ℝ} (hc0 : 0 < c) (hcc : c ≤ c') (hc1 : c' ≤ 1)
    (ht0 : 0 ≤ t0) (ht01 : t0 < 1) (ha : a < 1) (hb : b < 1) (hb0 : 0 ≤ b)
    (hab : (t0 ≤ a ∧ a ≤ b) ∨ (b ≤ a ∧ a ≤ t0)) :
    psi c' a - psi c' b ≤ (c'*(1-c*t0) / (c*(1-c'*t0))) * (psi c a - psi c b) := by
  set K := c'*(1-c*t0) / (c*(1-c'*t0)) with hK
  have hc'0 : 0 < c' := hc0.trans_le hcc
  have hc'1 : c ≤ 1 := hcc.trans hc1
  have d0 : 0 < 1 - c*t0 := pos_of_c hc0.le hc'1 ht0 ht01
  have d0' : 0 < 1 - c'*t0 := pos_of_c hc'0.le hc1 ht0 ht01
  set h : ℝ → ℝ := fun t => K * psi c t - psi c' t with hh
  have hpos : ∀ t ∈ Ico (0:ℝ) 1, 0 < 1 - c*t ∧ 0 < 1 - c'*t := fun t ht =>
    ⟨pos_of_c hc0.le hc'1 ht.1 ht.2, pos_of_c hc'0.le hc1 ht.1 ht.2⟩
  have hder : ∀ t ∈ Ico (0:ℝ) 1,
      HasDerivAt h (c' * (t0 - t) * (c' - c) / ((1-c'*t0) * (1-c*t) * (1-c'*t))) t := by
    intro t ht
    obtain ⟨d1, d2⟩ := hpos t ht
    have e1 : HasDerivAt (psi c) (c/(1-c*t)) t := by
      have := ((((hasDerivAt_id t).const_mul c).const_sub 1).log (by simpa using d1.ne')).neg
      unfold psi
      refine this.congr_deriv ?_
      simp [neg_div]
    have e2 : HasDerivAt (psi c') (c'/(1-c'*t)) t := by
      have := ((((hasDerivAt_id t).const_mul c').const_sub 1).log (by simpa using d2.ne')).neg
      unfold psi
      refine this.congr_deriv ?_
      simp [neg_div]
    refine ((e1.const_mul K).sub e2).congr_deriv ?_
    have := d0'.ne'; have := d1.ne'; have := d2.ne'; have := hc0.ne'
    rw [hK]; field_simp; ring
  have hsign : ∀ t ∈ Ico (0:ℝ) 1, 0 < (1-c'*t0) * (1-c*t) * (1-c'*t) := fun t ht =>
    mul_pos (mul_pos d0' (hpos t ht).1) (hpos t ht).2
  have key : h b ≤ h a := by
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hsub : Icc a b ⊆ Ico (0:ℝ) 1 := fun t ht =>
        ⟨(ht0.trans h1).trans ht.1, ht.2.trans_lt hb⟩
      have : AntitoneOn h (Icc a b) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
          (f' := fun t => c' * (t0 - t) * (c' - c) / ((1-c'*t0) * (1-c*t) * (1-c'*t)))
          (fun t ht => (hder t (hsub ht)).continuousAt.continuousWithinAt)
          (fun t ht => (hder t (hsub (interior_subset ht))).hasDerivWithinAt) (fun t ht => ?_)
        rw [interior_Icc] at ht
        refine div_nonpos_of_nonpos_of_nonneg ?_ (hsign t (hsub (Ioo_subset_Icc_self ht))).le
        refine mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc'0.le ?_)
          (by linarith)
        linarith [ht.1]
      exact this (left_mem_Icc.2 h2) (right_mem_Icc.2 h2) h2
    · have hsub : Icc b a ⊆ Ico (0:ℝ) 1 := fun t ht => ⟨hb0.trans ht.1, ht.2.trans_lt ha⟩
      have : MonotoneOn h (Icc b a) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc b a)
          (f' := fun t => c' * (t0 - t) * (c' - c) / ((1-c'*t0) * (1-c*t) * (1-c'*t)))
          (fun t ht => (hder t (hsub ht)).continuousAt.continuousWithinAt)
          (fun t ht => (hder t (hsub (interior_subset ht))).hasDerivWithinAt) (fun t ht => ?_)
        rw [interior_Icc] at ht
        refine div_nonneg ?_ (hsign t (hsub (Ioo_subset_Icc_self ht))).le
        refine mul_nonneg (mul_nonneg hc'0.le ?_) (by linarith)
        linarith [ht.2]
      exact this (left_mem_Icc.2 h1) (right_mem_Icc.2 h1) h1
  simp only [hh] at key
  linarith [mul_sub K (psi c a) (psi c b)]

/-- from drift parameter `c'` to a smaller one `c` -/
lemma step_c {n k j : ℕ} {c c' : ℝ} (hj : 1 ≤ j) (hjn : j + 2 ≤ n) (hc0 : 0 < c) (hcc : c ≤ c')
    (hc1 : c' ≤ 1) : ∃ K, 0 < K ∧ D n k j c' ≤ K * D n k j c := by
  obtain ⟨p0, hp0, h1, h2⟩ := cross_G hj hjn
  set t0 := G n j p0 with ht
  have ht0 : 0 ≤ t0 := G_nonneg hp0.1.le hp0.2.le
  have ht1 : t0 < 1 := G_lt_one hj (by omega) (by omega) hp0.1 hp0.2.le
  have hc'0 : 0 < c' := hc0.trans_le hcc
  have d0 : 0 < 1 - c*t0 := pos_of_c hc0.le (hcc.trans hc1) ht0 ht1
  have d0' : 0 < 1 - c'*t0 := pos_of_c hc'0.le hc1 ht0 ht1
  refine ⟨c'*(1-c*t0) / (c*(1-c'*t0)), div_pos (mul_pos hc'0 d0) (mul_pos hc0 d0'), ?_⟩
  rw [D_eq hj hjn hc'0.le hc1, D_eq hj hjn hc0.le (hcc.trans hc1),
    ← intervalIntegral.integral_const_mul]
  refine integral_mono_ae_restrict zero_le_one (dfun_int hj hjn hc'0.le hc1)
    ((dfun_int hj hjn hc0.le (hcc.trans hc1)).const_mul _) ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [Measure.ae_ne volume p0, Measure.ae_ne volume 0, Measure.ae_ne volume 1]
    with p hp hz ho hI
  have hm : p ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hI.1 hz.symm, lt_of_le_of_ne hI.2 ho⟩
  have ha : G n (j+1) p < 1 := G_lt_one (by omega) (by omega) (by omega) hm.1 hm.2.le
  have hb : G n j p < 1 := G_lt_one hj (by omega) (by omega) hm.1 hm.2.le
  have hb0 : 0 ≤ G n j p := G_nonneg hm.1.le hm.2.le
  simp only [dfun]
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (w_nonneg hm)
  refine psi_transfer hc0 hcc hc1 ht0 ht1 ha hb hb0 ?_
  rcases lt_or_gt_of_ne hp with h | h
  · obtain ⟨a, b⟩ := h1 p hm h
    exact Or.inl ⟨b, a⟩
  · obtain ⟨a, b⟩ := h2 p hm h
    exact Or.inr ⟨a, b⟩

lemma D_pos_of_D_one {n k j : ℕ} {c : ℝ} (hj : 1 ≤ j) (hjn : j + 2 ≤ n) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (h : 0 < D n k j 1) : 0 < D n k j c := by
  obtain ⟨K, hK, hle⟩ := step_c (k := k) hj hjn hc0 hc1 le_rfl
  exact pos_of_mul_pos_right (h.trans_le hle) hK.le

/-! ### the tangent bound, `j ≥ 2` -/

def efun (n j : ℕ) (c p : ℝ) : ℝ := S n j p * b n j p / (1 - c * G n j p)

lemma G_le_half {n j : ℕ} {p : ℝ} (hj : 2 ≤ j) (hjn : j ≤ n) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    G n j p ≤ 1/2 :=
  (G_le hjn (by omega) h0 h1).trans
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hj))

lemma efun_int {n j : ℕ} {c : ℝ} (hj : 2 ≤ j) (hjn : j ≤ n) (hc0 : 0 ≤ c) (hc : c ≤ 1) :
    IntervalIntegrable (efun n j c) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le zero_le_one]
  unfold efun
  refine ContinuousOn.div ?_ ?_ fun p hp => ?_
  · have : Continuous (S n j) := by
      unfold S
      exact (continuous_const.mul (b_cont n j)).sub (continuous_finsetSum _ fun i _ => b_cont n i)
    exact (this.mul (b_cont n j)).continuousOn
  · exact (continuous_const.sub (continuous_const.mul (G_cont n j))).continuousOn
  · have h := G_le_half hj hjn hp.1 hp.2
    have h' := G_nonneg (n := n) (j := j) hp.1 hp.2
    exact (pos_of_c hc0 hc h' (by linarith)).ne'

/-- the tangent of `psi c` at `G n j` -/
lemma D_of_efun {n j : ℕ} {c : ℝ} (hj : 2 ≤ j) (hjn : j + 2 ≤ n) (hc0 : 0 < c) (hc : c ≤ 1)
    (h : 0 < ∫ p in (0:ℝ)..1, efun n j c p) : 0 < D n (j+1) j c := by
  have hC : (0:ℝ) < ((n-1).choose j : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hj0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  set C := c / (j*(j+1) * ((n-1).choose j : ℝ)) with hCdef
  have hCpos : 0 < C := div_pos hc0 (by positivity)
  refine lt_of_lt_of_le (mul_pos hCpos h) ?_
  rw [D_eq (by omega) hjn hc0.le hc, ← intervalIntegral.integral_const_mul]
  refine integral_mono_on_of_le_Ioo zero_le_one
    ((efun_int hj (by omega) hc0.le hc).const_mul _) (dfun_int (by omega) hjn hc0.le hc)
    fun p hp => ?_
  have hb0 : 0 ≤ G n j p := G_nonneg hp.1.le hp.2.le
  have ha0 : 0 ≤ G n (j+1) p := G_nonneg hp.1.le hp.2.le
  have hb : G n j p < 1 := G_lt_one (by omega) (by omega) (by omega) hp.1 hp.2.le
  have ha : G n (j+1) p < 1 := G_lt_one (by omega) (by omega) (by omega) hp.1 hp.2.le
  have da := pos_of_c hc0.le hc ha0 ha
  have db := pos_of_c hc0.le hc hb0 hb
  have tan : c * (G n (j+1) p - G n j p) / (1 - c * G n j p)
      ≤ psi c (G n (j+1) p) - psi c (G n j p) := by
    have := log_le_sub_one_of_pos (div_pos da db)
    rw [log_div da.ne' db.ne'] at this
    have e : (1 - c * G n (j+1) p) / (1 - c * G n j p) - 1
        = -(c * (G n (j+1) p - G n j p) / (1 - c * G n j p)) := by
      rw [div_sub_one db.ne', ← neg_div]; congr 1; ring
    rw [e] at this
    unfold psi; linarith
  have ew : w n (j+1) p = b n j p / ((n-1).choose j : ℝ) := by
    unfold w b
    rw [show j+1-1 = j by omega, show n-(j+1) = n-1-j by omega]
    field_simp
  have key : C * efun n j c p
      = c * (G n (j+1) p - G n j p) / (1 - c * G n j p) * w n (j+1) p := by
    rw [G_diff (by omega : 1 ≤ j), ew, hCdef]
    unfold efun
    have := db.ne'; have := hC.ne'; have := hj0.ne'
    have : (j:ℝ)+1 ≠ 0 := by positivity
    field_simp
  rw [key]
  exact mul_le_mul_of_nonneg_right tan (w_nonneg hp)

/-- from `c = 1` to smaller `c` for the tangent integral -/
lemma efun_pos_of_one {n j : ℕ} {c : ℝ} (hj : 2 ≤ j) (hjn : j + 2 ≤ n) (hc0 : 0 ≤ c) (hc : c ≤ 1)
    (h : 0 < ∫ p in (0:ℝ)..1, efun n j 1 p) : 0 < ∫ p in (0:ℝ)..1, efun n j c p := by
  obtain ⟨p0, hp0, hneg, hpos, -⟩ := cross (n := n) (j := j) (by omega) (by omega)
  have hanti := G_anti (n := n) (j := j) (by omega) (by omega)
  set r : ℝ → ℝ := fun p => (1 - G n j p) / (1 - c * G n j p) with hr
  have hG : ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ G n j p ∧ G n j p ≤ 1/2 := fun p hp =>
    ⟨G_nonneg hp.1.le hp.2.le, G_le_half hj (by omega) hp.1.le hp.2.le⟩
  have den : ∀ p ∈ Ioo (0:ℝ) 1, 0 < 1 - c * G n j p := fun p hp =>
    pos_of_c hc0 hc (hG p hp).1 (by linarith [(hG p hp).2])
  have hmono : ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1, x ≤ y → r x ≤ r y := by
    intro x hx y hy hxy
    have hle : G n j y ≤ G n j x := hanti (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hxy
    simp only [hr]
    rw [div_le_div_iff₀ (den x hx) (den y hy)]
    nlinarith [mul_le_mul_of_nonneg_right hc (sub_nonneg.2 hle)]
  have hK : 0 < r p0 := div_pos (by linarith [(hG p0 hp0).2]) (den p0 hp0)
  refine lt_of_lt_of_le (mul_pos hK h) (weighted (r := r) (p0 := p0)
    (efun_int hj (by omega) zero_le_one le_rfl) (efun_int hj (by omega) hc0 hc) ?_ ?_ ?_)
  · intro p hp
    have := (den p hp).ne'
    have : 1 - G n j p ≠ 0 := by
      have := (hG p hp).2
      exact (by linarith : (0:ℝ) < 1 - G n j p).ne'
    simp only [efun, hr, one_mul]; field_simp
  all_goals
    intro p hp hlt
    have h2 := (hG p hp).2
    have d : 0 < 1 - 1 * G n j p := by linarith
    have hbj : 0 ≤ b n j p := b_nonneg hp.1.le hp.2.le
  · exact ⟨div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (hneg p hp hlt).le hbj) d.le, hmono p hp p0 hp0 hlt.le⟩
  · exact ⟨div_nonneg (mul_nonneg (hpos p hp hlt).le hbj) d.le, hmono p0 hp0 p hp hlt.le⟩

/-! ### `j ≥ 4`: Banach's matchbox identity and the central binomial bound -/

def F (m N : ℕ) : ℝ := ∑ i ∈ range (N+1), ((i+m).choose i : ℝ) / 2^i

lemma F_rec (m N : ℕ) : F (m+1) (N+1) = F m (N+1) + F (m+1) N / 2 := by
  unfold F
  rw [sum_range_succ' _ (N+1), sum_range_succ' (fun i => ((i+m).choose i : ℝ) / 2^i) (N+1),
    sum_div]
  have e : ∀ i, (((i+1)+(m+1)).choose (i+1) : ℝ) / 2^(i+1)
      = (((i+1)+m).choose (i+1) : ℝ) / 2^(i+1) + ((i+(m+1)).choose i : ℝ) / 2^i / 2 := by
    intro i
    rw [show (i+1)+(m+1) = (i+m+1)+1 by omega, Nat.choose_succ_succ',
      show (i+1)+m = i+m+1 by omega, show i+(m+1) = i+m+1 by omega, pow_succ]
    push_cast; ring
  rw [sum_congr rfl fun i _ => e i, sum_add_distrib]
  simp; ring

lemma F_diag (m : ℕ) : F m m = 2^m := by
  induction m with
  | zero => simp [F]
  | succ m ih =>
    have h1 := F_rec m m
    have e1 : F m (m+1) = F m m + ((2*m+1).choose (m+1) : ℝ) / 2^(m+1) := by
      unfold F; rw [sum_range_succ, show m+1+m = 2*m+1 by omega]
    have e2 : F (m+1) (m+1) = F (m+1) m + 2 * ((2*m+1).choose (m+1) : ℝ) / 2^(m+1) := by
      unfold F; rw [sum_range_succ]
      congr 2
      have h : (m+1+(m+1)).choose (m+1) = 2 * (2*m+1).choose (m+1) := by
        rw [show m+1+(m+1) = (2*m+1)+1 by omega, Nat.choose_succ_succ',
          Nat.choose_symm_half]; ring
      exact_mod_cast h
    rw [e1, ih] at h1
    rw [h1] at e2
    rw [h1, pow_succ (2:ℝ) m]
    linear_combination (-1:ℝ) * e2

def tau (j i : ℕ) : ℝ := ((i+j).choose i : ℝ) / 2^(i+j)
def T (n j i : ℕ) : ℝ := ((n-1).choose i : ℝ) * mom (i+j) (2*(n-1)-i-j)

lemma sum_tau (j : ℕ) : ∑ i ∈ range (j+1), tau j i = 1 := by
  have h := F_diag j
  unfold F at h
  have e : ∑ i ∈ range (j+1), tau j i = (∑ i ∈ range (j+1), ((i+j).choose i : ℝ) / 2^i) / 2^j := by
    rw [sum_div]; refine sum_congr rfl fun i _ => ?_
    unfold tau; rw [pow_add, div_div]
  rw [e, h, div_self (by positivity)]

lemma tau_pos (j i : ℕ) : 0 < tau j i :=
  div_pos (by exact_mod_cast Nat.choose_pos (by omega)) (by positivity)

lemma tau_succ (j i : ℕ) : tau j (i+1) * (2*(i+1)) = tau j i * (i+j+1) := by
  unfold tau
  have h := Nat.add_one_mul_choose_eq (i+j) i
  have h' : ((i:ℝ)+j+1) * ((i+j).choose i) = ((i+j+1).choose (i+1)) * ((i:ℝ)+1) := by
    exact_mod_cast h
  rw [show i+1+j = i+j+1 by omega, pow_succ]
  field_simp
  linear_combination (-1:ℝ) * h'

lemma T_succ {n j i : ℕ} (hi : i < j) (hjn : j + 2 ≤ n) :
    T n j (i+1) * ((i+1) * (2*(n:ℝ)-2-i-j)) = T n j i * (((n:ℝ)-1-i) * (i+j+1)) := by
  have hN : 2*(n-1)-i-j = (2*(n-1)-(i+1)-j) + 1 := by omega
  have hch : (((n-1).choose (i+1) : ℝ)) * ((i:ℝ)+1) = ((n-1).choose i : ℝ) * ((n:ℝ)-1-i) := by
    have h := Nat.choose_succ_right_eq (n-1) i
    have h' : (((n-1).choose (i+1) * (i+1) : ℕ) : ℝ) = (((n-1).choose i * (n-1-i) : ℕ) : ℝ) := by
      rw [h]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : i ≤ n-1),
      Nat.cast_sub (by omega : 1 ≤ n)] at h'
    push_cast at h'; exact h'
  set N := 2*(n-1)-(i+1)-j with hNdef
  have hNr : (N:ℝ) + 1 = 2*(n:ℝ)-2-i-j := by
    have : N + 1 + i + j + 2 = 2*n := by omega
    have : (N:ℝ) + 1 + i + j + 2 = 2*n := by exact_mod_cast this
    linarith
  have hm : mom (i+j+1) N = ((i:ℝ)+j+1)/((N:ℝ)+1) * mom (i+j) (N+1) := by
    have := mom_succ (i+j) N
    rw [this]; push_cast; ring
  unfold T
  rw [hN, show i+1+j = i+j+1 by omega, ← hNdef, hm, ← hNr]
  have : (N:ℝ)+1 ≠ 0 := by positivity
  field_simp
  linear_combination mom (i+j) (N+1) * hch

lemma T_pos {n j i : ℕ} (hi : i ≤ n-1) : 0 < T n j i := by
  unfold T
  refine mul_pos (by exact_mod_cast Nat.choose_pos hi) ?_
  rw [mom_eq]
  exact div_pos (mul_pos (by exact_mod_cast Nat.factorial_pos _)
    (by exact_mod_cast Nat.factorial_pos _)) (by exact_mod_cast Nat.factorial_pos _)

lemma T_ratio {n j i : ℕ} (hi : i < j) (hjn : j + 2 ≤ n) :
    T n j i * tau j (i+1) ≤ T n j (i+1) * tau j i := by
  have h1 := T_succ hi hjn
  have h2 := tau_succ j i
  have hin : (i:ℝ) + 1 ≤ j := by exact_mod_cast hi
  have hjn' : (j:ℝ) + 2 ≤ n := by exact_mod_cast hjn
  have hA : 0 < (n:ℝ)-1-i := by linarith
  have hB : 0 < 2*(n:ℝ)-2-i-j := by linarith
  have hC : (0:ℝ) < i+j+1 := by positivity
  have hD : (0:ℝ) < i+1 := by positivity
  have hle : 2*(n:ℝ)-2-i-j ≤ 2*((n:ℝ)-1-i) := by linarith
  have e : T n j (i+1) * tau j i * (((i:ℝ)+j+1) * ((i+1) * (2*(n:ℝ)-2-i-j)))
      = T n j i * tau j (i+1) * (((i:ℝ)+j+1) * ((i+1) * (2*((n:ℝ)-1-i)))) := by
    linear_combination (tau j i * ((i:ℝ)+j+1)) * h1 - (T n j i * ((n:ℝ)-1-i) * ((i:ℝ)+j+1)) * h2
  have hX : 0 ≤ T n j i * tau j (i+1) :=
    mul_nonneg (T_pos (by omega)).le (tau_pos _ _).le
  have : T n j i * tau j (i+1) * (((i:ℝ)+j+1) * ((i+1) * (2*(n:ℝ)-2-i-j)))
      ≤ T n j (i+1) * tau j i * (((i:ℝ)+j+1) * ((i+1) * (2*(n:ℝ)-2-i-j))) := by
    rw [e]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hD.le) hC.le) hX
  exact le_of_mul_le_mul_right this (mul_pos hC (mul_pos hD hB))

lemma sum_T_lt {n j : ℕ} (hj : 4 ≤ j) (hjn : j + 2 ≤ n) :
    ∑ i ∈ range j, T n j i < ((j:ℝ)-1) * T n j j := by
  have mono : ∀ i, i ≤ j → T n j i * tau j j ≤ T n j j * tau j i := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih =>
      have h1 := T_ratio hi hjn
      have a := tau_pos j i
      have b := tau_pos j (i+1)
      have c := tau_pos j j
      refine le_of_mul_le_mul_right ?_ b
      calc T n j i * tau j j * tau j (i+1) = T n j i * tau j (i+1) * tau j j := by ring
        _ ≤ T n j (i+1) * tau j i * tau j j := mul_le_mul_of_nonneg_right h1 c.le
        _ = T n j (i+1) * tau j j * tau j i := by ring
        _ ≤ T n j j * tau j (i+1) * tau j i := mul_le_mul_of_nonneg_right ih a.le
        _ = T n j j * tau j i * tau j (i+1) := by ring
  have hs : (∑ i ∈ range j, T n j i) * tau j j ≤ T n j j * (1 - tau j j) := by
    have e : ∑ i ∈ range j, tau j i = 1 - tau j j := by
      have := sum_tau j; rw [sum_range_succ] at this; linarith
    rw [sum_mul, ← e, mul_sum]
    exact sum_le_sum fun i hi => mono i (by simp at hi; omega)
  have hbig : 1 < (j:ℝ) * tau j j := by
    have h := Nat.four_pow_lt_mul_centralBinom j hj
    have h' : (4:ℝ)^j < j * ((j+j).choose j : ℝ) := by
      rw [Nat.centralBinom_eq_two_mul_choose, two_mul] at h
      exact_mod_cast h
    have e : (2:ℝ)^(j+j) = 4^j := by
      rw [pow_add, ← mul_pow]; norm_num
    unfold tau
    rw [e, ← mul_div_assoc, one_lt_div (by positivity)]
    exact h'
  have hT := T_pos (n := n) (j := j) (i := j) (by omega)
  have ht := tau_pos j j
  refine lt_of_mul_lt_mul_right (lt_of_le_of_lt hs ?_) ht.le
  have : 1 - tau j j < ((j:ℝ)-1) * tau j j := by nlinarith
  calc T n j j * (1 - tau j j) < T n j j * (((j:ℝ)-1) * tau j j) := mul_lt_mul_of_pos_left this hT
    _ = ((j:ℝ)-1) * T n j j * tau j j := by ring

lemma int_bb {n i j : ℕ} (hi : i ≤ n-1) (hj : j ≤ n-1) :
    ∫ p in (0:ℝ)..1, b n i p * b n j p = ((n-1).choose j : ℝ) * T n j i := by
  have e : (fun p => b n i p * b n j p)
      = fun p => (((n-1).choose i : ℝ) * ((n-1).choose j)) * (p^(i+j) * (1-p)^(2*(n-1)-i-j)) := by
    funext p
    unfold b
    rw [show 2*(n-1)-i-j = (n-1-i) + (n-1-j) by omega, pow_add, pow_add]; ring
  rw [e, intervalIntegral.integral_const_mul]
  unfold T mom; ring

lemma efun_pos_large {n j : ℕ} {c : ℝ} (hj : 4 ≤ j) (hjn : j + 2 ≤ n) (hc0 : 0 ≤ c) (hc : c ≤ 1) :
    0 < ∫ p in (0:ℝ)..1, efun n j c p := by
  have hj1 : (1:ℝ) < j := by exact_mod_cast (by omega : 1 < j)
  have hj10 : (0:ℝ) < j - 1 := by linarith
  set q : ℝ → ℝ := fun p =>
    j * (b n j p * b n j p) - (j/((j:ℝ)-1)) * ∑ i ∈ range j, b n i p * b n j p with hq
  have hsum : Continuous fun p => ∑ i ∈ range j, b n i p * b n j p :=
    continuous_finsetSum _ fun i _ => (b_cont n i).mul (b_cont n j)
  have h1 : Continuous fun p => (j:ℝ) * (b n j p * b n j p) :=
    continuous_const.mul ((b_cont n j).mul (b_cont n j))
  have h2 : Continuous fun p => (j/((j:ℝ)-1)) * ∑ i ∈ range j, b n i p * b n j p :=
    continuous_const.mul hsum
  have hqc : Continuous q := h1.sub h2
  have hqi : ∫ p in (0:ℝ)..1, q p
      = ((n-1).choose j : ℝ) * (j * T n j j - (j/((j:ℝ)-1)) * ∑ i ∈ range j, T n j i) := by
    simp only [hq]
    rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _)
        (h2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (f := fun i p => b n i p * b n j p) (fun i _ =>
        (((b_cont n i).mul (b_cont n j)).intervalIntegrable 0 1 :
          IntervalIntegrable (fun p => b n i p * b n j p) volume 0 1)),
      int_bb (by omega) (by omega),
      sum_congr rfl fun i hi => int_bb (n := n) (i := i) (j := j)
        (by simp at hi; omega) (by omega), ← mul_sum]
    ring
  have hpos : 0 < ∫ p in (0:ℝ)..1, q p := by
    rw [hqi]
    refine mul_pos (by exact_mod_cast Nat.choose_pos (by omega)) ?_
    have h := sum_T_lt hj hjn
    have e : j * T n j j - (j/((j:ℝ)-1)) * ∑ i ∈ range j, T n j i
        = (j/((j:ℝ)-1)) * (((j:ℝ)-1) * T n j j - ∑ i ∈ range j, T n j i) := by
      field_simp
    rw [e]
    exact mul_pos (div_pos (by linarith) hj10) (by linarith)
  refine lt_of_lt_of_le hpos (integral_mono_on_of_le_Ioo zero_le_one
    (hqc.intervalIntegrable _ _) (efun_int (by omega) (by omega) hc0 hc) fun p hp => ?_)
  have hb : 0 ≤ b n j p := b_nonneg hp.1.le hp.2.le
  have hG0 : 0 ≤ G n j p := G_nonneg hp.1.le hp.2.le
  have hGj : G n j p ≤ 1/j := G_le (by omega) (by omega) hp.1.le hp.2.le
  have hGh : G n j p ≤ 1/2 := G_le_half (by omega) (by omega) hp.1.le hp.2.le
  have d : 0 < 1 - c * G n j p := pos_of_c hc0 hc hG0 (by linarith)
  have hsumG : ∑ i ∈ range j, b n i p = j * G n j p := by
    unfold G; rw [mul_div_cancel₀]; positivity
  have qe : q p = j * (b n j p)^2 - (j/((j:ℝ)-1)) * (j * G n j p * b n j p) := by
    simp only [hq]; rw [← sum_mul, hsumG]; ring
  have ee : efun n j c p
      = j * (b n j p)^2 / (1 - c * G n j p) - j * G n j p * b n j p / (1 - c * G n j p) := by
    unfold efun S; rw [hsumG]; ring
  rw [qe, ee]
  refine sub_le_sub ?_ ?_
  · rw [le_div_iff₀ d]
    have : 0 ≤ (j:ℝ) * (b n j p)^2 := by positivity
    nlinarith [mul_nonneg this (mul_nonneg hc0 hG0)]
  · have hN : 0 ≤ (j:ℝ) * G n j p * b n j p := by positivity
    have key : 1 ≤ (j/((j:ℝ)-1)) * (1 - c * G n j p) := by
      rw [div_mul_eq_mul_div, one_le_div hj10]
      have : (j:ℝ) * (c * G n j p) ≤ 1 := by
        have h1 : c * G n j p ≤ 1/j := (mul_le_of_le_one_left hG0 hc).trans hGj
        rw [le_div_iff₀ (by linarith)] at h1
        linarith
      nlinarith
    rw [div_le_iff₀ d]
    nlinarith [mul_le_mul_of_nonneg_left key hN]

/-! ### series bounds for `-log (1 - t)` -/

def ser (d : ℕ) (t : ℝ) : ℝ := ∑ i ∈ range d, t^(i+1)/(i+1)

lemma ser_le {t : ℝ} (d : ℕ) (h0 : 0 ≤ t) (h1 : t < 1) : ser d t ≤ -log (1-t) :=
  sum_le_hasSum _ (fun _ _ => by positivity)
    (hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg h0]))

lemma le_ser {t : ℝ} (d : ℕ) (h0 : 0 ≤ t) (h1 : t < 1) :
    -log (1-t) ≤ ser d t + t^(d+1)/((d+1)*(1-t)) := by
  have h := (hasSum_nat_add_iff' d).2
    (hasSum_pow_div_log_of_abs_lt_one (x := t) (by rwa [abs_of_nonneg h0]))
  have g := (hasSum_geometric_of_lt_one h0 h1).mul_left (t^(d+1)/((d:ℝ)+1))
  have := hasSum_le (fun n => ?_) h g
  · have e : t^(d+1)/((d:ℝ)+1) * (1-t)⁻¹ = t^(d+1)/((d+1)*(1-t)) := by
      rw [← div_eq_mul_inv, div_div]
    rw [e] at this; unfold ser; linarith
  · rw [show n+d+1 = (d+1)+n by omega, pow_add, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]

lemma psi_one (t : ℝ) : psi 1 t = -log (1-t) := by simp [psi]

/-! ### explicit `g_2`, `g_3` -/

lemma G2_eq (m : ℕ) (p : ℝ) : G (m+4) 2 p = (1-p)^(m+2) * ((1+(m+2)*p)/2) := by
  simp only [G, b, sum_range_succ, sum_range_zero, show m+4-1 = m+3 by omega,
    Nat.choose_zero_right, Nat.choose_one_right, show m+3-0 = m+2+1 by omega,
    show m+3-1 = m+2 by omega]
  push_cast; ring

lemma G3_eq (m : ℕ) (p : ℝ) : G (m+5) 3 p
    = (1-p)^(m+2) * (((1-p)^2 + (m+4)*p*(1-p) + (m+4)*(m+3)/2*p^2)/3) := by
  simp only [G, b, sum_range_succ, sum_range_zero, show m+5-1 = m+4 by omega,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_choose_two,
    show m+4-0 = m+2+2 by omega, show m+4-1 = m+2+1 by omega, show m+4-2 = m+2 by omega]
  push_cast; ring

/-! ### `j = 2, 3` -/

lemma efun_two (m : ℕ) : 0 < ∫ p in (0:ℝ)..1, efun (m+4) 2 1 p := by
  set β : ℝ := ((m:ℝ)+3)*((m:ℝ)+2)/2 with hβ
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have h : 0 < ∫ p in (0:ℝ)..1, efun (m+4) 2 1 p / (2*β) := by
    refine pos_of_cert ((efun_int le_rfl (by omega) zero_le_one le_rfl).div_const _)
      (cert2_pos m) fun p hp => ?_
    have h1p : 0 < 1 - p := by linarith [hp.2]
    have hb : b (m+4) 2 p = β * p^2 * (1-p)^(m+1) := by
      unfold b
      rw [show m+4-1 = m+3 by omega, show m+3-2 = m+1 by omega, Nat.cast_choose_two, hβ]
      push_cast; ring
    have hG0 : 0 ≤ G (m+4) 2 p := G_nonneg hp.1.le hp.2.le
    have hG : G (m+4) 2 p ≤ 1/2 := G_le_half le_rfl (by omega) hp.1.le hp.2.le
    have hS : S (m+4) 2 p = 2 * (b (m+4) 2 p - G (m+4) 2 p) := by
      unfold S G; push_cast; ring
    set X := G (m+4) 2 p with hX
    set B := b (m+4) 2 p with hB
    have hB0 : 0 ≤ B := b_nonneg hp.1.le hp.2.le
    have e : listFun (cert2 m) p = p^2 * (1-p)^(m+1) * (B*(1+X+X^2) - (X+X^2+2*X^3)) := by
      rw [hb, hX, G2_eq]
      simp only [listFun, termFun, cert2, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, hβ]
      ring
    have e' : efun (m+4) 2 1 p / (2*β) = p^2 * (1-p)^(m+1) * ((B - X)/(1-X)) := by
      unfold efun
      rw [hS, ← hX, ← hB, one_mul]
      have : (1:ℝ) - X ≠ 0 := by linarith
      have := hβ0.ne'
      field_simp
      rw [hb]; ring
    rw [e, e']
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg hB0 (pow_nonneg hG0 3),
      mul_nonneg (pow_nonneg hG0 3) (by linarith : (0:ℝ) ≤ 1 - 2*X)]
  rw [intervalIntegral.integral_div] at h
  exact (div_pos_iff_of_pos_right (by positivity)).1 h

lemma efun_three (m : ℕ) : 0 < ∫ p in (0:ℝ)..1, efun (m+5) 3 1 p := by
  set β : ℝ := ((m:ℝ)+4)*((m:ℝ)+3)*((m:ℝ)+2)/6 with hβ
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have h : 0 < ∫ p in (0:ℝ)..1, efun (m+5) 3 1 p / (3*β) := by
    refine pos_of_cert ((efun_int (by norm_num) (by omega) zero_le_one le_rfl).div_const _)
      (cert3_pos m) fun p hp => ?_
    have h1p : 0 < 1 - p := by linarith [hp.2]
    have hC : ((m+4).choose 3 : ℝ) = β := by
      have h := Nat.descFactorial_eq_factorial_mul_choose (m+4) 3
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
        Nat.descFactorial_zero, show m+4-2 = m+2 by omega, show m+4-1 = m+3 by omega,
        show m+4-0 = m+4 by omega, show Nat.factorial 3 = 6 from rfl, mul_one] at h
      have h' : ((m:ℝ)+2) * (((m:ℝ)+3) * ((m:ℝ)+4)) = 6 * ((m+4).choose 3 : ℝ) := by
        exact_mod_cast h
      rw [hβ]; linear_combination (-1/6 : ℝ) * h'
    have hp0 := hp.1
    have hb : b (m+5) 3 p = β * p^3 * (1-p)^(m+1) := by
      unfold b
      rw [show m+5-1 = m+4 by omega, show m+4-3 = m+1 by omega, hC]
    have hG0 : 0 ≤ G (m+5) 3 p := G_nonneg hp.1.le hp.2.le
    have hG : G (m+5) 3 p ≤ 1/3 := by
      have := G_le (n := m+5) (j := 3) (p := p) (by omega) (by omega) hp.1.le hp.2.le
      simpa using this
    have hS : S (m+5) 3 p = 3 * (b (m+5) 3 p - G (m+5) 3 p) := by
      unfold S G; push_cast; ring
    set X := G (m+5) 3 p with hX
    set B := b (m+5) 3 p with hB
    have hB0 : 0 ≤ B := b_nonneg hp.1.le hp.2.le
    have e : listFun (cert3 m) p = p^3 * (1-p)^(m+1) * (B*(1+X) - (X+X^2+3/2*X^3)) := by
      rw [hb, hX, G3_eq]
      simp only [listFun, termFun, cert3, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, hβ]
      ring
    have e' : efun (m+5) 3 1 p / (3*β) = p^3 * (1-p)^(m+1) * ((B - X)/(1-X)) := by
      unfold efun
      rw [hS, ← hX, ← hB, one_mul]
      have : (1:ℝ) - X ≠ 0 := by linarith
      have := hβ0.ne'
      field_simp
      rw [hb]; ring
    rw [e, e']
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg hB0 (pow_nonneg hG0 2),
      mul_nonneg (pow_nonneg hG0 3) (by linarith : (0:ℝ) ≤ 1 - 3*X)]
  rw [intervalIntegral.integral_div] at h
  exact (div_pos_iff_of_pos_right (by positivity)).1 h

/-- moving one more prize towards the target rank helps, for `j ≥ 2` -/
theorem step_up {n k j : ℕ} {c : ℝ} (hj : 2 ≤ j) (hjk : j+1 ≤ k) (hkn : k+1 ≤ n)
    (hc0 : 0 < c) (hc : c ≤ 1) : J n k j c < J n k (j+1) c := by
  have he : 0 < ∫ p in (0:ℝ)..1, efun n j c p := by
    rcases Nat.lt_or_ge j 4 with h | h
    · refine efun_pos_of_one hj (by omega) hc0.le hc ?_
      interval_cases j
      · obtain ⟨m, rfl⟩ : ∃ m, n = m+4 := ⟨n-4, by omega⟩
        exact efun_two m
      · obtain ⟨m, rfl⟩ : ∃ m, n = m+5 := ⟨n-5, by omega⟩
        exact efun_three m
    · exact efun_pos_large h (by omega) hc0.le hc
  have h := step_k (k := k) (by omega : 1 ≤ j) (by omega : j+2 ≤ n) hc0.le hc (by omega) hjk
    (by omega) (D_of_efun hj (by omega) hc0 hc he)
  unfold D at h; linarith

/-! ### `j = 1` -/

lemma D_one_three (m : ℕ) : 0 < D (m+4) 3 1 1 := by
  rw [D_eq le_rfl (by omega) zero_le_one le_rfl]
  refine pos_of_cert (dfun_int le_rfl (by omega) zero_le_one le_rfl) (certOne_pos m) fun p hp => ?_
  have h1p : 0 < 1 - p := by linarith [hp.2]
  have hp0 := hp.1
  have h1 : G (m+4) 1 p = (1-p)^(m+3) := by rw [G_one]; rfl
  have h2 := G2_eq m p
  have hw : w (m+4) 3 p = p^2 * (1-p)^(m+1) := by
    unfold w; rw [show m+4-3 = m+1 by omega]
  have hX0 : 0 ≤ G (m+4) 1 p := G_nonneg hp.1.le hp.2.le
  have hX1 : G (m+4) 1 p < 1 := G_lt_one le_rfl (by omega) (by omega) hp.1 hp.2.le
  have hY0 : 0 ≤ G (m+4) 2 p := G_nonneg hp.1.le hp.2.le
  have hY1 : G (m+4) 2 p < 1 := G_lt_one (by omega) (by omega) (by omega) hp.1 hp.2.le
  have e : listFun (certOne m) p
      = (ser 3 (G (m+4) 2 p) - ser 2 (G (m+4) 1 p)) * (p^2 * (1-p)^(m+1))
        - p * (1-p)^(3*m+8) / (3*((m:ℝ)+3)) := by
    rw [h1, h2]
    simp only [listFun, termFun, certOne, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, ser, sum_range_succ, sum_range_zero]
    push_cast; ring
  have bern : ((m:ℝ)+3) * p * (1-p)^(m+2) ≤ 1 - (1-p)^(m+3) := by
    have key : ∀ N : ℕ, ((N:ℝ)+1) * p * (1-p)^N ≤ 1 - (1-p)^(N+1) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        have h3 : (1-p)^(N+1) ≤ 1 := pow_le_one₀ h1p.le (by linarith)
        have := mul_le_mul_of_nonneg_left ih h1p.le
        have e1 : (1-p)^(N+1) = (1-p)^N * (1-p) := pow_succ _ _
        have e2 : (1-p)^(N+1+1) = (1-p)^N * (1-p) * (1-p) := by rw [pow_succ, pow_succ]
        push_cast
        rw [e2, e1]
        rw [e1] at this h3
        set X := (1-p)^N
        nlinarith [mul_nonneg hp0.le (sub_nonneg.2 h3)]
    have := key (m+2)
    push_cast at this
    rw [show m+2+1 = m+3 from rfl] at this
    linarith
  have tail : (G (m+4) 1 p)^3 / (3*(1 - G (m+4) 1 p)) * (p^2 * (1-p)^(m+1))
      ≤ p * (1-p)^(3*m+8) / (3*((m:ℝ)+3)) := by
    rw [h1] at hX1 ⊢
    have d : 0 < 1 - (1-p)^(m+3) := by linarith
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have e1 : ((1-p)^(m+3))^3 * (p^2 * (1-p)^(m+1)) * (3*((m:ℝ)+3))
        = 3 * p * (1-p)^(3*m+8) * (((m:ℝ)+3) * p * (1-p)^(m+2)) := by ring
    have e2 : p * (1-p)^(3*m+8) * (3*(1 - (1-p)^(m+3)))
        = 3 * p * (1-p)^(3*m+8) * (1 - (1-p)^(m+3)) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left bern (by positivity)
  have l2 := ser_le 3 hY0 hY1
  have u1 := le_ser 2 hX0 hX1
  norm_num only [Nat.cast_ofNat] at u1
  rw [e]
  unfold dfun
  rw [hw, psi_one, psi_one]
  have hw0 : (0:ℝ) ≤ p^2 * (1-p)^(m+1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right l2 hw0, mul_le_mul_of_nonneg_right u1 hw0]

lemma D_three : 0 < D 3 2 1 1 := by
  rw [D_eq le_rfl (by omega) zero_le_one le_rfl]
  refine pos_of_cert (dfun_int le_rfl (by omega) zero_le_one le_rfl) certThree_pos fun p hp => ?_
  have h1p : 0 < 1 - p := by linarith [hp.2]
  have hp0 := hp.1
  have h1 : G 3 1 p = (1-p)^2 := by rw [G_one]
  have h2 : G 3 2 p = (1-p)*(1+p)/2 := by
    simp [G, b, sum_range_succ]; ring
  have hw : w 3 2 p = p * (1-p) := by simp [w]
  have hX0 : 0 ≤ G 3 1 p := G_nonneg hp.1.le hp.2.le
  have hX1 : G 3 1 p < 1 := G_lt_one le_rfl (by omega) (by omega) hp.1 hp.2.le
  have hY0 : 0 ≤ G 3 2 p := G_nonneg hp.1.le hp.2.le
  have hY1 : G 3 2 p < 1 := G_lt_one (by omega) (by omega) (by omega) hp.1 hp.2.le
  have e : listFun certThree p
      = (ser 6 (G 3 2 p) - ser 12 (G 3 1 p)) * (p * (1-p)) - (1-p)^26/26 := by
    rw [h1, h2]
    simp only [listFun, termFun, certThree, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, ser, sum_range_succ, sum_range_zero]
    push_cast; ring
  have tail : (G 3 1 p)^13 / (13*(1 - G 3 1 p)) * (p * (1-p)) ≤ (1-p)^26/26 := by
    rw [h1] at hX1 ⊢
    have d : 0 < 1 - (1-p)^2 := by linarith
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have e1 : ((1-p)^2)^13 * (p*(1-p)) * 26 = 13 * (1-p)^26 * (2*p*(1-p)) := by ring
    have e2 : (1-p)^26 * (13*(1 - (1-p)^2)) = 13 * (1-p)^26 * (1 - (1-p)^2) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have l2 := ser_le 6 hY0 hY1
  have u1 := le_ser 12 hX0 hX1
  norm_num only [Nat.cast_ofNat] at u1
  rw [e]
  unfold dfun
  rw [hw, psi_one, psi_one]
  have hw0 : (0:ℝ) ≤ p * (1-p) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right l2 hw0, mul_le_mul_of_nonneg_right u1 hw0]

/-! ## Main results -/

/-- **The lower bound `k ≤ j` holds for every `k ≥ 3`**: each cut-off `j < k` is strictly worse
than the cut-off at `k`. -/
theorem lower_bound {n k j : ℕ} {c : ℝ} (hk : 3 ≤ k) (hkn : k+1 ≤ n) (hj : 1 ≤ j) (hjk : j < k)
    (hc0 : 0 < c) (hc : c ≤ 1) : J n k j c < J n k k c := by
  have chain : ∀ a, 2 ≤ a → a ≤ k → J n k a c ≤ J n k k c ∧ (a < k → J n k a c < J n k k c) := by
    intro a ha hak
    induction hak using Nat.decreasingInduction with
    | self => exact ⟨le_rfl, fun h => absurd h (lt_irrefl _)⟩
    | of_succ a hak ih =>
      have h := (step_up ha hak hkn hc0 hc).trans_le (ih (by omega)).1
      exact ⟨h.le, fun _ => h⟩
  rcases eq_or_lt_of_le hj with h | h
  · subst h
    obtain ⟨m, rfl⟩ : ∃ m, n = m+4 := ⟨n-4, by omega⟩
    have h3 : 0 < D (m+4) 3 1 c := D_pos_of_D_one le_rfl (by omega) hc0 hc (D_one_three m)
    have h4 := step_k (k := k) le_rfl (by omega : 1+2 ≤ m+4) hc0.le hc (by omega) hk (by omega) h3
    unfold D at h4
    exact (by linarith : J (m+4) k 1 c < J (m+4) k 2 c).trans_le (chain 2 le_rfl (by omega)).1
  · exact (chain j h hjk.le).2 hjk

/-- `n = 3`, `k = 2`: the lower bound holds. -/
theorem three_players {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1) : J 3 2 1 c < J 3 2 2 c := by
  have h : 0 < D 3 2 1 c := D_pos_of_D_one le_rfl (by omega) hc0 hc D_three
  unfold D at h
  linarith

lemma J_eq_int {n k j : ℕ} {c : ℝ} :
    J n k j c = ∫ p in (0:ℝ)..1, psi c (G n j p) * w n k p := rfl

/-- **The conjecture fails for `k = 2` and every `n ≥ 4`**: for all `c` close to `1`, one prize
beats two. -/
theorem counterexample {n : ℕ} (hn : 4 ≤ n) :
    ∃ c0 ∈ Ioo (0:ℝ) 1, ∀ c, c0 ≤ c → c ≤ 1 → J n 2 2 c < J n 2 1 c := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+4 := ⟨n-4, by omega⟩
  set L := ((certL m).map fun t => t.1 * mom t.2.1 t.2.2).sum with hL
  set U := ((certU m).map fun t => t.1 * mom t.2.1 t.2.2).sum with hU
  have hUL : U < L := by have := certLU_pos m; rw [← hL, ← hU] at this; linarith
  have ev : ∀ᶠ c in nhdsWithin (1:ℝ) (Iio 1), U < c^5 * L ∧ c ∈ Ioo (0:ℝ) 1 := by
    refine Filter.Eventually.and ?_ (Ioo_mem_nhdsLT zero_lt_one)
    have : Filter.Tendsto (fun c : ℝ => c^5 * L) (nhdsWithin 1 (Iio 1)) (nhds (1^5 * L)) :=
      ((continuous_pow 5).mul continuous_const).continuousWithinAt
    rw [one_pow, one_mul] at this
    exact this.eventually_const_lt hUL
  obtain ⟨c0, hc0U, hc0⟩ := ev.exists
  refine ⟨c0, hc0, fun c hcc hc1 => ?_⟩
  have hc : 0 < c := hc0.1.trans_le hcc
  have facts : ∀ p ∈ Ioo (0:ℝ) 1,
      0 ≤ G (m+4) 1 p ∧ G (m+4) 1 p < 1 ∧ 0 ≤ G (m+4) 2 p ∧ G (m+4) 2 p ≤ 1/2
      ∧ w (m+4) 2 p = p * (1-p)^(m+2) := fun p hp =>
    ⟨G_nonneg hp.1.le hp.2.le, G_lt_one le_rfl (by omega) (by omega) hp.1 hp.2.le,
      G_nonneg hp.1.le hp.2.le, G_le_half le_rfl (by omega) hp.1.le hp.2.le,
      by unfold w; rw [show m+4-2 = m+2 by omega, show 2-1 = 1 from rfl, pow_one]⟩
  have up : J (m+4) 2 2 c ≤ U := by
    rw [hU, ← int_list, J_eq_int]
    refine integral_mono_on_of_le_Ioo zero_le_one
      (integrable_psi (by omega) (by omega) (by omega) hc.le hc1)
      ((listFun_cont _).intervalIntegrable _ _) fun p hp => ?_
    obtain ⟨_, _, hY0, hY, hw⟩ := facts p hp
    have h1p : 0 < 1 - p := by linarith [hp.2]
    have hp0 := hp.1
    have e : listFun (certU m) p
        = (ser 3 (G (m+4) 2 p) + (G (m+4) 2 p)^4/2) * (p * (1-p)^(m+2)) := by
      rw [G2_eq]
      simp only [listFun, termFun, certU, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, ser, sum_range_succ, sum_range_zero]
      push_cast; ring
    rw [e, hw]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    set Y := G (m+4) 2 p
    have h1 : psi c Y ≤ -log (1-Y) := by
      unfold psi
      exact neg_le_neg (log_le_log (by linarith) (by nlinarith))
    have h2 := le_ser 3 hY0 (by linarith : Y < 1)
    have h3 : Y^(3+1)/(((3:ℕ):ℝ)+1)/(1-Y) ≤ Y^4/2 := by
      rw [div_le_iff₀ (by linarith)]
      have := pow_nonneg hY0 4
      norm_num
      nlinarith
    rw [← div_div] at h2
    linarith
  have lo : c^5 * L ≤ J (m+4) 2 1 c := by
    rw [hL, ← int_list, J_eq_int, ← intervalIntegral.integral_const_mul]
    refine integral_mono_on_of_le_Ioo zero_le_one
      (((listFun_cont _).intervalIntegrable _ _).const_mul _)
      (integrable_psi le_rfl (by omega) (by omega) hc.le hc1) fun p hp => ?_
    obtain ⟨hX0, hX1, _, _, hw⟩ := facts p hp
    have h1p : 0 < 1 - p := by linarith [hp.2]
    have hp0 := hp.1
    have e : listFun (certL m) p = ser 5 (G (m+4) 1 p) * (p * (1-p)^(m+2)) := by
      rw [G_one, show m+4-1 = m+3 from rfl]
      simp only [listFun, termFun, certL, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, ser, sum_range_succ, sum_range_zero]
      push_cast; ring
    rw [e, hw, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    set X := G (m+4) 1 p
    have h1 : c^5 * ser 5 X ≤ ser 5 (c*X) := by
      unfold ser; rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      have : i+1 ≤ 5 := by simp at hi; omega
      rw [mul_pow, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc.le hc1 this) (by positivity)
    refine h1.trans (ser_le 5 (mul_nonneg hc.le hX0) ?_)
    exact lt_of_le_of_lt (mul_le_of_le_one_left hX0 hc1) hX1
  have : c0^5 * L ≤ c^5 * L := by
    have hL0 : 0 ≤ L := by
      have : 0 ≤ U := by
        refine le_trans ?_ up
        refine integral_nonneg zero_le_one fun p hp => ?_
        have hG0 : 0 ≤ G (m+4) 2 p := G_nonneg hp.1 hp.2
        have hG : G (m+4) 2 p ≤ 1/2 := G_le_half le_rfl (by omega) hp.1 hp.2
        have : 0 ≤ 1 - p := by linarith [hp.2]
        have := hp.1
        refine mul_nonneg ?_ (by unfold w; positivity)
        unfold psi
        exact neg_nonneg.2 (log_nonpos (by nlinarith) (by nlinarith))
      linarith
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc0.1.le hcc 5) hL0
  linarith

/-! ### a concrete game: `n = 4`, `x0 = σ = 1`, `μ = 7/50`, target rank `2` -/

/-- `c = n (1 - exp (-2 μ x0 / σ²))` -/
def cpar (n : ℕ) (μ x0 σ : ℝ) : ℝ := n * (1 - exp (-(2*μ*x0/σ^2)))

lemma cex : (97/100 : ℝ) ≤ cpar 4 (7/50) 1 1 ∧ cpar 4 (7/50) 1 1 < 1 := by
  have e : cpar 4 (7/50) 1 1 = 4 * (1 - (exp (7/25))⁻¹) := by
    unfold cpar; rw [← exp_neg]; norm_num
  have lo : (400/303 : ℝ) ≤ exp (7/25) := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 4)
    norm_num [sum_range_succ, Nat.factorial]
  have hi : exp (7/25) < (4/3 : ℝ) := by
    refine lt_of_le_of_lt (exp_bound' (by norm_num) (by norm_num) (n := 3) (by norm_num)) ?_
    norm_num [sum_range_succ, Nat.factorial]
  have pos := exp_pos (7/25 : ℝ)
  have a : (exp (7/25))⁻¹ ≤ 303/400 := by
    rw [inv_le_comm₀ pos (by norm_num)]; refine le_trans (by norm_num) lo
  have b' : (3/4:ℝ) < (exp (7/25))⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) pos]; refine lt_of_lt_of_le hi (by norm_num)
  rw [e]; constructor <;> linarith

lemma psi_mono_c {c c' t : ℝ} (hc : 0 ≤ c) (hcc : c ≤ c') (ht : 0 ≤ t) (h : c' * t < 1) :
    psi c t ≤ psi c' t := by
  unfold psi
  exact neg_le_neg (log_le_log (by linarith) (by nlinarith [mul_le_mul_of_nonneg_right hcc ht]))

lemma four_players {c : ℝ} (hc : (97/100 : ℝ) ≤ c) (hc1 : c ≤ 1) :
    J 4 2 2 c < J 4 2 1 c ∧ J 4 2 3 c < J 4 2 1 c := by
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) hc
  set c0 : ℝ := 97/100 with h0
  set F1 := (certF.map fun t => t.1 * mom t.2.1 t.2.2).sum with hF1
  have facts : ∀ p ∈ Ioo (0:ℝ) 1, w 4 2 p = p * (1-p)^2 ∧ G 4 1 p = (1-p)^3 ∧
      G 4 2 p = (1-p)^2 * ((1+2*p)/2) ∧ G 4 3 p = ((1-p)^3 + 3*p*(1-p)^2 + 3*p^2*(1-p))/3 := by
    intro p _
    refine ⟨by simp [w], by rw [G_one], by simpa using G2_eq 0 p, ?_⟩
    simp [G, b, sum_range_succ]
    try norm_num [Nat.choose]
    try ring
  have lo : F1 ≤ J 4 2 1 c0 := by
    rw [hF1, ← int_list, J_eq_int]
    refine integral_mono_on_of_le_Ioo zero_le_one ((listFun_cont _).intervalIntegrable _ _)
      (integrable_psi le_rfl (by omega) (by omega) (by norm_num [h0]) (by norm_num [h0]))
      fun p hp => ?_
    obtain ⟨hw, h1, _, _⟩ := facts p hp
    have h1p : 0 < 1 - p := by linarith [hp.2]
    have hp0 := hp.1
    have e : listFun certF p = ser 12 (c0 * G 4 1 p) * (p * (1-p)^2) := by
      rw [h1, h0]
      simp only [listFun, termFun, certF, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, ser, sum_range_succ, sum_range_zero]
      push_cast; ring
    have hX0 : 0 ≤ G 4 1 p := G_nonneg hp.1.le hp.2.le
    have hX1 : G 4 1 p < 1 := G_lt_one le_rfl (by omega) (by omega) hp.1 hp.2.le
    rw [e, hw]
    refine mul_le_mul_of_nonneg_right (ser_le 12 (mul_nonneg (by norm_num [h0]) hX0) ?_)
      (by positivity)
    rw [h0]; linarith
  have up2 : J 4 2 2 c0 ≤ (certF2.map fun t => t.1 * mom t.2.1 t.2.2).sum := by
    rw [← int_list, J_eq_int]
    refine integral_mono_on_of_le_Ioo zero_le_one
      (integrable_psi (by omega) (by omega) (by omega) (by norm_num [h0]) (by norm_num [h0]))
      ((listFun_cont _).intervalIntegrable _ _) fun p hp => ?_
    obtain ⟨hw, _, h2, _⟩ := facts p hp
    have h1p : 0 < 1 - p := by linarith [hp.2]
    have hp0 := hp.1
    have hY0 : 0 ≤ G 4 2 p := G_nonneg hp.1.le hp.2.le
    have hY : G 4 2 p ≤ 1/2 := G_le_half le_rfl (by omega) hp.1.le hp.2.le
    have e : listFun certF2 p = (ser 4 (c0 * G 4 2 p)
        + (c0 * G 4 2 p)^5 / (5 * (1 - c0/2))) * (p * (1-p)^2) := by
      rw [h2, h0]
      simp only [listFun, termFun, certF2, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, ser, sum_range_succ, sum_range_zero]
      push_cast; ring
    rw [e, hw]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    set Y := G 4 2 p
    have t0 : 0 ≤ c0 * Y := mul_nonneg (by norm_num [h0]) hY0
    have t1 : c0 * Y ≤ c0/2 := by rw [h0]; linarith
    have t2 : c0 * Y < 1 := lt_of_le_of_lt t1 (by norm_num [h0])
    have h := le_ser 4 t0 t2
    refine le_trans h (add_le_add le_rfl ?_)
    norm_num only [Nat.cast_ofNat]
    exact div_le_div_of_nonneg_left (pow_nonneg t0 5) (by norm_num [h0]) (by linarith)
  have up3 : J 4 2 3 c ≤ (certF3.map fun t => t.1 * mom t.2.1 t.2.2).sum := by
    rw [← int_list, J_eq_int]
    refine integral_mono_on_of_le_Ioo zero_le_one
      (integrable_psi (by omega) (by omega) (by omega) hc0.le hc1)
      ((listFun_cont _).intervalIntegrable _ _) fun p hp => ?_
    obtain ⟨hw, _, _, h3⟩ := facts p hp
    have h1p : 0 < 1 - p := by linarith [hp.2]
    have hp0 := hp.1
    have hY0 : 0 ≤ G 4 3 p := G_nonneg hp.1.le hp.2.le
    have hY : G 4 3 p ≤ 1/3 := by
      have := G_le (n := 4) (j := 3) (p := p) (by omega) (by omega) hp.1.le hp.2.le
      simpa using this
    have e : listFun certF3 p = (ser 5 (G 4 3 p)
        + (G 4 3 p)^6 / (6 * (1 - 1/3))) * (p * (1-p)^2) := by
      rw [h3]
      simp only [listFun, termFun, certF3, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, ser, sum_range_succ, sum_range_zero]
      push_cast; ring
    rw [e, hw]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    set Y := G 4 3 p
    have h1 : psi c Y ≤ psi 1 Y := psi_mono_c hc0.le hc1 hY0 (by linarith)
    rw [psi_one] at h1
    have h := le_ser 5 hY0 (by linarith : Y < 1)
    refine h1.trans (le_trans h (add_le_add le_rfl ?_))
    norm_num only [Nat.cast_ofNat]
    exact div_le_div_of_nonneg_left (pow_nonneg hY0 6) (by norm_num) (by linarith)
  have mono1 : J 4 2 1 c0 ≤ J 4 2 1 c := by
    rw [J_eq_int, J_eq_int]
    refine integral_mono_on_of_le_Ioo zero_le_one
      (integrable_psi le_rfl (by omega) (by omega) (by norm_num [h0]) (by norm_num [h0]))
      (integrable_psi le_rfl (by omega) (by omega) hc0.le hc1) fun p hp => ?_
    have hX0 : 0 ≤ G 4 1 p := G_nonneg hp.1.le hp.2.le
    have hX1 : G 4 1 p < 1 := G_lt_one le_rfl (by omega) (by omega) hp.1 hp.2.le
    refine mul_le_mul_of_nonneg_right (psi_mono_c (by norm_num [h0]) hc hX0 ?_) (w_nonneg hp)
    exact lt_of_le_of_lt (mul_le_of_le_one_left hX0 hc1) hX1
  refine ⟨?_, ?_⟩
  · have d0 : D 4 2 1 c0 < 0 := by
      have := certF12_pos; rw [← hF1] at this
      unfold D; show J 4 2 2 c0 - J 4 2 1 c0 < 0; linarith
    obtain ⟨K, hK, hle⟩ := step_c (n := 4) (k := 2) (j := 1) le_rfl (by omega)
      (by norm_num [h0] : (0:ℝ) < c0) hc hc1
    have : D 4 2 1 c < 0 := lt_of_le_of_lt hle (mul_neg_of_pos_of_neg hK d0)
    unfold D at this
    have e : J 4 2 (1+1) c = J 4 2 2 c := rfl
    linarith
  · have := certF13_pos; rw [← hF1] at this
    linarith

/-! ### all normalised reward vectors: convex combinations of cut-offs -/

/-- the objective for the reward `∑ j, l j • (cut-off at j)` -/
def Jmix (n k : ℕ) (l : ℕ → ℝ) (c : ℝ) : ℝ :=
  ∫ p in (0:ℝ)..1, psi c (∑ j ∈ Finset.Ico 1 n, l j * G n j p) * w n k p

lemma Jmix_le {n k : ℕ} {l : ℕ → ℝ} {c : ℝ} (hn : 2 ≤ n) (hl : ∀ j ∈ Finset.Ico 1 n, 0 ≤ l j)
    (h1 : ∑ j ∈ Finset.Ico 1 n, l j = 1) (hc0 : 0 ≤ c) (hc : c < 1) :
    Jmix n k l c ≤ ∑ j ∈ Finset.Ico 1 n, l j * J n k j c := by
  have hint : ∀ j ∈ Finset.Ico 1 n, IntervalIntegrable
      (fun p => l j * (psi c (G n j p) * w n k p)) volume 0 1 := fun j hj => by
    rw [Finset.mem_Ico] at hj
    exact (integrable_psi hj.1 hj.2.le hn hc0 hc.le).const_mul _
  unfold Jmix J
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum hint]
  have hG : ∀ p ∈ Icc (0:ℝ) 1, ∀ j ∈ Finset.Ico 1 n, 0 ≤ G n j p ∧ G n j p ≤ 1 := by
    intro p hp j hj
    rw [Finset.mem_Ico] at hj
    exact ⟨G_nonneg hp.1 hp.2, G_le_one hj.1 hj.2.le (by omega) hp.1 hp.2⟩
  have hmix : ∀ p ∈ Icc (0:ℝ) 1, 0 < 1 - c * ∑ j ∈ Finset.Ico 1 n, l j * G n j p := by
    intro p hp
    have a : ∑ j ∈ Finset.Ico 1 n, l j * G n j p ≤ 1 := h1 ▸ sum_le_sum fun j hj =>
      mul_le_of_le_one_right (hl j hj) (hG p hp j hj).2
    have b' : 0 ≤ ∑ j ∈ Finset.Ico 1 n, l j * G n j p := sum_nonneg fun j hj =>
      mul_nonneg (hl j hj) (hG p hp j hj).1
    nlinarith [mul_le_of_le_one_right hc0 a]
  have hcont : ContinuousOn (fun p => psi c (∑ j ∈ Finset.Ico 1 n, l j * G n j p) * w n k p)
      (uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    unfold psi
    refine ContinuousOn.mul (ContinuousOn.neg (ContinuousOn.log ?_ fun p hp => (hmix p hp).ne'))
      (w_cont n k).continuousOn
    exact (continuous_const.sub (continuous_const.mul (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (G_cont n j)))).continuousOn
  have hsumint : IntervalIntegrable
      (fun p => ∑ j ∈ Finset.Ico 1 n, l j * (psi c (G n j p) * w n k p)) volume 0 1 := by
    have := IntervalIntegrable.sum (Finset.Ico 1 n) hint
    simpa only [Finset.sum_fn] using this
  refine integral_mono_on_of_le_Ioo zero_le_one hcont.intervalIntegrable hsumint fun p hp => ?_
  have hp' := Ioo_subset_Icc_self hp
  have conv : ConvexOn ℝ (Iio (1/1 : ℝ)) (fun t => psi c t) := by
    have h := (strictConcaveOn_log_Ioi.concaveOn).neg
    refine ⟨convex_Iio _, fun x hx y hy a b' ha hb hab => ?_⟩
    have dx : 0 < 1 - c*x := by
      have : x < 1 := by simpa using hx
      nlinarith [mul_le_mul_of_nonneg_left this.le hc0]
    have dy : 0 < 1 - c*y := by
      have : y < 1 := by simpa using hy
      nlinarith [mul_le_mul_of_nonneg_left this.le hc0]
    have := h.2 (mem_Ioi.2 dx) (mem_Ioi.2 dy) ha hb hab
    have e : a • (1 - c*x) + b' • (1 - c*y) = 1 - c * (a • x + b' • y) := by
      simp only [smul_eq_mul]; linear_combination hab
    rw [e] at this
    simpa [psi] using this
  have hlt : ∀ j ∈ Finset.Ico 1 n, G n j p ∈ Iio (1/1 : ℝ) := fun j hj => by
    rw [Finset.mem_Ico] at hj
    simpa using G_lt_one hj.1 hj.2.le hn hp.1 hp.2.le
  have := conv.map_sum_le hl h1 hlt
  simp only [smul_eq_mul] at this
  refine le_trans (mul_le_mul_of_nonneg_right this (w_nonneg hp)) (le_of_eq ?_)
  rw [sum_mul]; exact sum_congr rfl fun j _ => by ring

/-- **The counterexample over all normalised reward vectors** of the game `n = 4`, `x0 = σ = 1`,
`μ = 7/50`, target rank `2`: every reward other than winner-takes-all is strictly worse. -/
theorem winner_takes_all_optimal {l : ℕ → ℝ} (hl : ∀ j ∈ Finset.Ico 1 4, 0 ≤ l j)
    (h1 : ∑ j ∈ Finset.Ico 1 4, l j = 1) (hne : l 1 < 1) :
    Jmix 4 2 l (cpar 4 (7/50) 1 1) < J 4 2 1 (cpar 4 (7/50) 1 1) := by
  obtain ⟨hc, hc1⟩ := cex
  obtain ⟨a, b'⟩ := four_players hc hc1.le
  have h := Jmix_le (k := 2) (by omega) hl h1 (le_trans (by norm_num) hc) hc1
  have e : Finset.Ico 1 4 = {1,2,3} := rfl
  rw [e] at h h1 hl
  simp at h h1
  have h2 := hl 2 (by simp)
  have h3 := hl 3 (by simp)
  refine lt_of_le_of_lt h ?_
  set c := cpar 4 (7/50) 1 1
  have : l 1 = 1 - l 2 - l 3 := by linarith
  rw [this]
  rcases eq_or_lt_of_le h2 with z | z
  · have : 0 < l 3 := by linarith
    nlinarith [mul_lt_mul_of_pos_left b' this]
  · nlinarith [mul_lt_mul_of_pos_left a z, mul_le_mul_of_nonneg_left b'.le h3]

/-! ### link with the paper's model -/

/-- expected `k`-th rank performance up to the factor `n * choose (n-1) (k-1)`: the quantile
`u⁻¹ (g (y))` integrated against the order-statistic weight (Lemma 3.9 (ii)) -/
def perf (n k j : ℕ) (μ x0 σ : ℝ) : ℝ :=
  ∫ p in (0:ℝ)..1, (-(σ^2/(2*μ)) * log (1 - cpar n μ x0 σ * G n j p)) * w n k p

lemma perf_eq (n k j : ℕ) (μ x0 σ : ℝ) :
    perf n k j μ x0 σ = σ^2/(2*μ) * J n k j (cpar n μ x0 σ) := by
  unfold perf J
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun p _ => ?_
  simp only [psi]; ring

/-- the drift condition `0 < μ < μ̄` for all reward schemes is exactly `0 < c < 1` -/
lemma cpar_mem {n : ℕ} {μ x0 σ : ℝ} (hn : 2 ≤ n) (hμ : 0 < μ) (hx : 0 < x0) (hσ : 0 < σ)
    (h : μ < σ^2/(2*x0) * log (n/(n-1))) : cpar n μ x0 σ ∈ Ioo (0:ℝ) 1 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0:ℝ) < n - 1 := by linarith
  have ht : 0 < 2*μ*x0/σ^2 := by positivity
  have ht2 : 2*μ*x0/σ^2 < log (n/(n-1)) := by
    rw [div_lt_iff₀ (by positivity)]
    have := mul_lt_mul_of_pos_left h (by positivity : (0:ℝ) < 2*x0)
    have e : 2*x0*(σ^2/(2*x0) * log (n/(n-1))) = log (n/(n-1)) * σ^2 := by field_simp
    nlinarith
  have h1 : exp (-(2*μ*x0/σ^2)) < 1 := by rw [exp_lt_one_iff]; linarith
  have h2 : ((n:ℝ)-1)/n < exp (-(2*μ*x0/σ^2)) := by
    have := exp_lt_exp.2 (neg_lt_neg ht2)
    rwa [exp_neg (log _), exp_log (div_pos (by linarith) hn1), inv_div] at this
  unfold cpar
  refine ⟨mul_pos (by linarith) (by linarith), ?_⟩
  rw [div_lt_iff₀ (by linarith)] at h2
  nlinarith

/-- `q = u⁻¹ ∘ g` indeed solves `u q = g`, with `u = h/n` and `h` the normalised scale function -/
lemma quantile_spec {n : ℕ} {μ x0 σ t : ℝ} (hμ : μ ≠ 0) (hσ : σ ≠ 0)
    (hB : exp (-(2*μ*x0/σ^2)) - 1 ≠ 0) (hn : n ≠ 0) (ht : 0 < 1 - cpar n μ x0 σ * t) :
    (exp (-(2*μ*(-(σ^2/(2*μ)) * log (1 - cpar n μ x0 σ * t))/σ^2)) - 1)
      / (exp (-(2*μ*x0/σ^2)) - 1) / n = t := by
  have e : -(2*μ*(-(σ^2/(2*μ)) * log (1 - cpar n μ x0 σ * t))/σ^2)
      = log (1 - cpar n μ x0 σ * t) := by field_simp
  have : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  rw [e, exp_log ht, div_div, div_eq_iff (mul_ne_zero hB this)]
  unfold cpar; ring

/-- nonvacuity: the concrete game satisfies the paper's standing assumption -/
example : (0:ℝ) < 7/50 ∧ (7/50:ℝ) < 1^2/(2*1) * log ((4:ℝ)/(4-1)) := by
  refine ⟨by norm_num, ?_⟩
  have : (7/25:ℝ) < log (4/3) := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    refine lt_of_le_of_lt (exp_bound' (by norm_num) (by norm_num) (n := 3) (by norm_num)) ?_
    norm_num [sum_range_succ, Nat.factorial]
  norm_num; linarith

/-- nonvacuity of `lower_bound`: the paper's example `(n, k) = (10, 5)`, `μ = 1/20`, `x0 = σ = 1`
(where they report the cut-off at `6`): each cut-off `j < 5` is strictly worse than `5`. -/
example (j : ℕ) (hj : 1 ≤ j) (hj5 : j < 5) :
    perf 10 5 j (1/20) 1 1 < perf 10 5 5 (1/20) 1 1 := by
  have hμ : (1/20:ℝ) < 1^2/(2*1) * log (((10:ℕ):ℝ)/(((10:ℕ):ℝ)-1)) := by
    have : (1/10:ℝ) < log (10/9) := by
      rw [lt_log_iff_exp_lt (by norm_num)]
      refine lt_of_le_of_lt (exp_bound' (by norm_num) (by norm_num) (n := 3) (by norm_num)) ?_
      norm_num [sum_range_succ, Nat.factorial]
    norm_num; linarith
  have hc := cpar_mem (n := 10) (μ := 1/20) (x0 := 1) (σ := 1) (by norm_num) (by norm_num)
    one_pos one_pos hμ
  rw [perf_eq, perf_eq]
  exact mul_lt_mul_of_pos_left
    (lower_bound (by norm_num) (by norm_num) hj hj5 hc.1 hc.2.le) (by norm_num)

end
end Contest

#print axioms Contest.lower_bound
#print axioms Contest.three_players
#print axioms Contest.counterexample
#print axioms Contest.winner_takes_all_optimal
#print axioms Contest.cpar_mem
#print axioms Contest.quantile_spec
