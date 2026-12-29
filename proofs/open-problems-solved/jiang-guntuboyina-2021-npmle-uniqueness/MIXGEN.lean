import Mathlib

/-!
Jiang and Guntuboyina, "A Nonparametric Maximum Likelihood Approach to Mixture of Regression",
arXiv 2108.09816v2, p.4: "We do not know if Ĝ will be unique if X is of full column rank."

Non-uniqueness for a design in general position: for every p ≥ 2 the n = p+1 rows
e_1, ..., e_p and -(e_1 + ... + e_p), of which any p are linearly independent, with all
responses equal to a suitable c in [0,1] and noise variance 1.
-/

set_option autoImplicit false
noncomputable section

namespace MIXGEN

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

variable {p n : ℕ}

/-! ## The paper's definitions, σ = 1 (as in MIXREG.lean, here in dimension p) -/

/- Standard normal density. -/
def φ (z : ℝ) : ℝ := gaussianPDFReal 0 1 z

/- Equation (8): f^G_{x_i}(y_i) = ∫ φ(y_i - x_i^T β) dG(β). -/
def dens (x : Fin p → ℝ) (y : ℝ) (G : Measure (Fin p → ℝ)) : ℝ :=
  ∫ β, φ (y - ∑ j, x j * β j) ∂G

/- The log likelihood of (9). -/
def loglik (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (G : Measure (Fin p → ℝ)) : ℝ :=
  ∑ i, Real.log (dens (x i) (y i) G)

/- Equation (9): "Ĝ ∈ argmax { Σ log f^G_{x_i}(y_i) : G is a probability supported on K }". -/
structure IsNPMLE (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (K : Set (Fin p → ℝ))
    (G : Measure (Fin p → ℝ)) : Prop where
  prob : IsProbabilityMeasure G
  supp : G Kᶜ = 0
  max : ∀ H : Measure (Fin p → ℝ), IsProbabilityMeasure H → H Kᶜ = 0 →
    loglik x y H ≤ loglik x y G

/- General position: any p of the rows are linearly independent. -/
def GeneralPosition (x : Fin n → Fin p → ℝ) : Prop :=
  ∀ f : Fin p → Fin n, Function.Injective f → LinearIndependent ℝ (fun j => x (f j))

/-! ## The design -/

/- Rows e_1, ..., e_p and -(e_1 + ... + e_p). -/
def X (p : ℕ) : Fin (p + 1) → Fin p → ℝ :=
  Fin.snoc (α := fun _ => Fin p → ℝ) (fun j => Pi.single j 1) (fun _ => -1)

/- The fitted values x_i · β: the first p are the coefficients, the last is minus their sum. -/
def s (b : Fin p → ℝ) : Fin (p + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) b (-∑ j, b j)

lemma s_cast (b : Fin p → ℝ) (j : Fin p) : s b j.castSucc = b j := by simp [s]
lemma s_last (b : Fin p → ℝ) : s b (Fin.last p) = -∑ j, b j := by simp [s]

lemma X_dot (b : Fin p → ℝ) (i : Fin (p + 1)) : ∑ j, X p i j * b j = s b i := by
  induction i using Fin.lastCases with
  | last => simp [X, s_last]
  | cast i => simp [X, s_cast, Pi.single_apply]

lemma sum_s (b : Fin p → ℝ) : ∑ i, s b i = 0 := by
  simp [Fin.sum_univ_castSucc, s_cast, s_last]

lemma s_zero (i : Fin (p + 1)) : s (0 : Fin p → ℝ) i = 0 := by
  induction i using Fin.lastCases with
  | last => simp [s_last]
  | cast i => simp [s_cast]

lemma s_cont (i : Fin (p + 1)) : Continuous fun b : Fin p → ℝ => s b i := by
  induction i using Fin.lastCases with
  | last => simp only [s_last]; fun_prop
  | cast i => simp only [s_cast]; fun_prop

theorem generalPosition (p : ℕ) : GeneralPosition (X p) := by
  intro f hf
  rw [Fintype.linearIndependent_iff]
  intro g hg
  classical
  set a : Fin (p + 1) → ℝ := fun i => ∑ j, if f j = i then g j else 0 with ha
  have rel : ∑ i, a i • X p i = 0 := by
    rw [← hg]
    simp only [ha, Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    simp
  have eq_last : ∀ k : Fin p, a k.castSucc = a (Fin.last p) := by
    intro k
    have := congrFun rel k
    simp only [Fin.sum_univ_castSucc, Finset.sum_apply, Pi.smul_apply, X,
      Fin.snoc_castSucc, Fin.snoc_last, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.zero_apply, mul_neg] at this
    linarith
  have af : ∀ j, a (f j) = g j := by
    intro j
    simp [ha, hf.eq_iff]
  obtain ⟨i0, hi0⟩ : ∃ i0, ∀ j, f j ≠ i0 := by
    by_contra h
    push Not at h
    have := Fintype.card_le_of_surjective f h
    simp at this
  have a0 : a i0 = 0 := Finset.sum_eq_zero fun j _ => ite_eq_right (hi0 j)
  have all : ∀ i, a i = a (Fin.last p) := by
    intro i
    induction i using Fin.lastCases with
    | last => rfl
    | cast k => exact eq_last k
  intro j
  rw [← af j, all, ← all i0, a0]

/-! ## The function F_c -/

def F (c : ℝ) (b : Fin p → ℝ) : ℝ := ∑ i, Real.exp (-(c - s b i) ^ 2 / 2)

lemma F_cont (c : ℝ) : Continuous fun b : Fin p → ℝ => F c b := by
  unfold F
  exact continuous_finsetSum _ fun i _ => by have := s_cont (p := p) i; fun_prop

lemma F_cont₂ : Continuous fun q : ℝ × (Fin p → ℝ) => F q.1 q.2 := by
  unfold F
  refine continuous_finsetSum _ fun i _ => ?_
  have : Continuous fun q : ℝ × (Fin p → ℝ) => s q.2 i := (s_cont i).comp continuous_snd
  fun_prop

lemma F_cont_c (b : Fin p → ℝ) : Continuous fun c => F c b := by
  unfold F
  exact continuous_finsetSum _ fun i _ => by fun_prop

/- The box that contains every maximiser. -/
def box (p : ℕ) : Set (Fin p → ℝ) := {b | ∀ i, |s b i| ≤ 3 * p}

/- (1) Outside the box F_c is below p; at b = (c, ..., c) it is at least p. -/
lemma F_lt {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) {b : Fin p → ℝ} (hb : b ∉ box p) : F c b < p := by
  simp only [box, mem_ofPred_eq, not_forall, not_le] at hb
  obtain ⟨j, hj⟩ := hb
  have p0 : 1 ≤ p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · subst h
      have : j = Fin.last 0 := Fin.ext (by have := j.isLt; simp)
      rw [this, s_last] at hj
      simp at hj
    · exact h
  have pR : (1:ℝ) ≤ p := by exact_mod_cast p0
  -- a second index with a large fitted value
  obtain ⟨i, hij, hi⟩ : ∃ i, i ≠ j ∧ 3 ≤ |s b i| := by
    by_contra h
    push Not at h
    have e : s b j = -∑ i ∈ Finset.univ.erase j, s b i := by
      have := Finset.add_sum_erase Finset.univ (s b) (Finset.mem_univ j)
      rw [sum_s] at this
      linarith
    have : |s b j| ≤ 3 * p := by
      rw [e, abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i hi => (h i (Finset.ne_of_mem_erase hi)).le).trans ?_
      simp [mul_comm]
    linarith
  have small : ∀ i, 3 ≤ |s b i| → Real.exp (-(c - s b i) ^ 2 / 2) < 1 / 2 := by
    intro i hi
    have h2 : 4 ≤ (c - s b i) ^ 2 := by
      have : 2 ≤ |c - s b i| := by
        have := abs_sub_abs_le_abs_sub (s b i) c
        rw [abs_sub_comm, abs_of_nonneg hc.1] at this
        linarith [hc.2]
      nlinarith [sq_abs (c - s b i)]
    have : Real.exp (-(c - s b i) ^ 2 / 2) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp (-2) < 1 / 2 := by
      have : (3:ℝ) ≤ Real.exp 2 := by
        have := Real.add_one_le_exp (2:ℝ)
        linarith
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ two_pos (by linarith)
    linarith
  have h1 := small i hi
  have h2 := small j (le_trans (by linarith) hj.le)
  have rest : ∑ k ∈ (Finset.univ.erase j).erase i, Real.exp (-(c - s b k) ^ 2 / 2) ≤
      ((p - 1 : ℕ) : ℝ) := by
    refine (Finset.sum_le_sum (g := fun _ => (1:ℝ)) fun k _ => ?_).trans ?_
    · exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (c - s b k)])
    · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩),
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      simp
  rw [F, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩)]
  have : ((p - 1 : ℕ) : ℝ) = p - 1 := by rw [Nat.cast_sub p0, Nat.cast_one]
  linarith

lemma F_const (c : ℝ) : (p:ℝ) ≤ F c (fun _ : Fin p => c) := by
  rw [F, Fin.sum_univ_castSucc]
  simp only [s_cast, sub_self]
  have := (Real.exp_pos (-(c - s (fun _ : Fin p => c) (Fin.last p)) ^ 2 / 2)).le
  simp
  linarith

lemma box_compact : IsCompact (box p) := by
  have closed : IsClosed (box p) := by
    have : box p = ⋂ i, {b : Fin p → ℝ | |s b i| ≤ 3 * p} := by
      ext b; simp [box]
    rw [this]
    exact isClosed_iInter fun i => isClosed_le (s_cont i).abs continuous_const
  refine (isCompact_univ_pi (fun _ : Fin p => isCompact_Icc
    (a := -(3 * p : ℝ)) (b := 3 * p))).of_isClosed_subset closed fun b hb j _ => ?_
  have := hb j.castSucc
  rw [s_cast] at this
  exact abs_le.1 this

/- Every F_c, c in [0,1], attains its maximum, and only in the box. -/
lemma exists_max {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    ∃ m ∈ box p, ∀ b : Fin p → ℝ, F c b ≤ F c m := by
  have inbox : (fun _ : Fin p => c) ∈ box p := by
    by_contra h
    exact absurd (F_lt hc h) (not_lt.2 (F_const c))
  obtain ⟨m, hm, hmax⟩ := box_compact.exists_isMaxOn ⟨_, inbox⟩ (F_cont c).continuousOn
  refine ⟨m, hm, fun b => ?_⟩
  by_cases hb : b ∈ box p
  · exact hmax hb
  · exact ((F_lt hc hb).le.trans (F_const c)).trans (hmax inbox)

/- F_c(b) = e^{-c²/2} Σ exp(c s_i - s_i²/2). -/
lemma F_factor (c : ℝ) (b : Fin p → ℝ) :
    F c b = Real.exp (-c ^ 2 / 2) * ∑ i, Real.exp (c * s b i - s b i ^ 2 / 2) := by
  rw [F, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Real.exp_add]
  ring_nf

lemma F_zero (c : ℝ) : F c (0 : Fin p → ℝ) = (p + 1) * Real.exp (-c ^ 2 / 2) := by
  simp [F, s_zero]

/- (2) At c = 0 the origin is a maximiser. -/
lemma F_at_zero (b : Fin p → ℝ) : F 0 b ≤ F 0 (0 : Fin p → ℝ) := by
  rw [F_zero]
  have : F 0 b ≤ ∑ _i : Fin (p + 1), (1:ℝ) :=
    Finset.sum_le_sum fun i _ => Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (0 - s b i)])
  simpa using this

/- (3) At c = 1 it is not: take s = (-1/2, 1/(2p), ..., 1/(2p)). -/
lemma exp_ge_cubic (x : ℝ) : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have pos : ∀ y : ℝ, 0 ≤ y → 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y := by
    intro y hy
    have := Real.sum_le_exp_of_nonneg hy 4
    simp [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  rcases le_total 0 x with h | h
  · exact pos x h
  · -- g(x) = e^x - cubic has derivative e^x - quadratic ≥ 0
    have quad : ∀ y : ℝ, y ≤ 0 → Real.exp y ≤ 1 + y + y ^ 2 / 2 := by
      intro y hy
      have := Real.quadratic_le_exp_of_nonneg (neg_nonneg.2 hy)
      have e : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
      have pos1 : 0 < 1 + -y + (-y) ^ 2 / 2 := by nlinarith
      have : Real.exp y * (1 + -y + (-y) ^ 2 / 2) ≤ 1 :=
        (mul_le_mul_of_nonneg_left this (Real.exp_pos y).le).trans_eq e
      have key : 1 ≤ (1 + y + y ^ 2 / 2) * (1 + -y + (-y) ^ 2 / 2) := by
        nlinarith [pow_nonneg (sq_nonneg y) 1, sq_nonneg (y ^ 2)]
      exact le_of_mul_le_mul_right (this.trans key) pos1
    have mono : AntitoneOn (fun y => Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6)) (Iic 0) := by
      have d : ∀ y : ℝ, HasDerivAt (fun y => Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6))
          (Real.exp y - (1 + y + y ^ 2 / 2)) y := by
        intro y
        have := (Real.hasDerivAt_exp y).sub
          ((((hasDerivAt_id y).const_add 1).add ((hasDerivAt_pow 2 y).div_const 2)).add
            ((hasDerivAt_pow 3 y).div_const 6))
        refine this.congr_deriv ?_
        simp; ring
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0)
        (fun y _ => (d y).continuousAt.continuousWithinAt)
        (fun y _ => (d y).hasDerivWithinAt) fun y hy => ?_
      rw [interior_Iic] at hy
      have := quad y (le_of_lt hy)
      linarith
    have := mono (mem_Iic.2 h) (mem_Iic.2 le_rfl) h
    simp at this
    linarith

lemma F_at_one (hp : 2 ≤ p) : ∃ b : Fin p → ℝ, F 1 (0 : Fin p → ℝ) < F 1 b := by
  have pR : (2:ℝ) ≤ p := by exact_mod_cast hp
  have p0 : (p:ℝ) ≠ 0 := by positivity
  let j0 : Fin p := ⟨0, by omega⟩
  set t : ℝ := 1 / 2 with ht
  set b : Fin p → ℝ := fun j => if j = j0 then -t else t / p with hb
  have sumb : ∑ j, b j = -(t / p) := by
    have : b = fun j => t / p + if j = j0 then -t - t / p else 0 := by
      funext j; by_cases h : j = j0 <;> simp [hb, h]
    rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_ite_eq' Finset.univ j0, ite_eq_left (Finset.mem_univ _), nsmul_eq_mul]
    field_simp
    ring
  set g : ℝ → ℝ := fun x => Real.exp (x - x ^ 2 / 2) with hg
  have total : ∑ i, g (s b i) = g (-t) + p * g (t / p) := by
    have e : (fun i => g (s b i)) =
        fun i => g (t / p) + if i = j0.castSucc then g (-t) - g (t / p) else 0 := by
      funext i
      induction i using Fin.lastCases with
      | last =>
        have : Fin.last p ≠ j0.castSucc := (Fin.castSucc_lt_last j0).ne'
        simp [s_last, sumb, this]
      | cast k =>
        by_cases h : k = j0
        · simp [s_cast, hb, h]
        · simp [s_cast, hb, h]
    rw [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_ite_eq' Finset.univ j0.castSucc, ite_eq_left (Finset.mem_univ _), nsmul_eq_mul]
    push_cast
    ring
  have P : ∀ u : ℝ, 1 + u - u ^ 3 / 3 - u ^ 4 / 8 + u ^ 5 / 8 - u ^ 6 / 48 ≤ g u := by
    intro u
    refine le_trans (le_of_eq ?_) (exp_ge_cubic (u - u ^ 2 / 2))
    ring
  have key : (p:ℝ) + 1 < g (-t) + p * g (t / p) := by
    have a := P (-t)
    have c := mul_le_mul_of_nonneg_left (P (t / p)) (show (0:ℝ) ≤ p by positivity)
    set q : ℝ := 1 / p with hq
    have q0 : 0 ≤ q := by positivity
    have q2 : q ≤ 1 / 2 := by
      rw [hq]; exact one_div_le_one_div_of_le two_pos pR
    have pq : (p:ℝ) * q = 1 := by rw [hq]; field_simp
    have tq : t / p = t * q := by rw [hq]; ring
    have e : (p:ℝ) * (1 + t * q - (t * q) ^ 3 / 3 - (t * q) ^ 4 / 8 + (t * q) ^ 5 / 8 -
        (t * q) ^ 6 / 48) = p + t - t ^ 3 * q ^ 2 / 3 - t ^ 4 * q ^ 3 / 8 + t ^ 5 * q ^ 4 / 8 -
        t ^ 6 * q ^ 5 / 48 := by
      linear_combination (t - t ^ 3 * q ^ 2 / 3 - t ^ 4 * q ^ 3 / 8 + t ^ 5 * q ^ 4 / 8 -
        t ^ 6 * q ^ 5 / 48) * pq
    rw [tq] at c ⊢
    rw [e] at c
    have h2 : q ^ 2 ≤ 1 / 4 := by nlinarith
    have h3 : q ^ 3 ≤ 1 / 8 := by
      have := pow_le_pow_left₀ q0 q2 3; norm_num at this; linarith
    have h5 : q ^ 5 ≤ 1 / 32 := by
      have := pow_le_pow_left₀ q0 q2 5; norm_num at this; linarith
    have h4 : 0 ≤ q ^ 4 := by positivity
    rw [ht] at a c ⊢
    norm_num at a c ⊢
    linarith
  refine ⟨b, ?_⟩
  rw [F_factor, F_factor]
  refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
  have z : ∑ i, Real.exp (1 * s (0 : Fin p → ℝ) i - s (0 : Fin p → ℝ) i ^ 2 / 2) = p + 1 := by
    simp [s_zero]
  have w : ∑ i, Real.exp (1 * s b i - s b i ^ 2 / 2) = ∑ i, g (s b i) := by
    simp only [hg, one_mul]
  rw [z, w, total]
  exact key

/- (4) The origin is a strict local maximiser, uniformly for 0 ≤ c ≤ c1 < 1. -/
lemma local_strict {c c1 : ℝ} (c0 : 0 ≤ c) (cc : c ≤ c1) (c11 : c1 < 1) {b : Fin p → ℝ}
    (hb : ∀ i, |s b i| ≤ (1 - c1 ^ 2) / 16) (hne : b ≠ 0) : F c b < F c (0 : Fin p → ℝ) := by
  have c10 : 0 ≤ c1 := c0.trans cc
  have gap : 0 < 1 - c1 ^ 2 := by nlinarith
  have c1le : c ≤ 1 := by linarith
  have csq : c ^ 2 ≤ c1 ^ 2 := pow_le_pow_left₀ c0 cc 2
  have bound : ∀ i, Real.exp (c * s b i - s b i ^ 2 / 2) ≤
      1 + c * s b i - (1 - c1 ^ 2) / 4 * s b i ^ 2 := by
    intro i
    set u := s b i with hu
    set d := |u| with hd
    have d0 : 0 ≤ d := abs_nonneg _
    have dle : d ≤ (1 - c1 ^ 2) / 16 := hb i
    have d16 : d ≤ 1 / 16 := by nlinarith [sq_nonneg c1]
    have u2 : u ^ 2 = d ^ 2 := (sq_abs u).symm
    have xle : |c * u - u ^ 2 / 2| ≤ 3 / 2 * d := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg c0, ← hd, abs_of_nonneg (by positivity : 0 ≤ u ^ 2 / 2), u2]
      have h1 := mul_le_mul_of_nonneg_right c1le d0
      have h2 : d ^ 2 ≤ d := by nlinarith
      linarith
    have x1 : |c * u - u ^ 2 / 2| ≤ 1 := by linarith
    have e := Real.exp_bound x1 (n := 3) (by norm_num)
    have e' := (abs_le.1 e).2
    simp [Finset.sum_range_succ, Nat.factorial] at e'
    have cube : |c * u - u ^ 2 / 2| ^ 3 ≤ (3 / 2 * d) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) xle 3
    have cross : -(c * u ^ 3) / 2 ≤ d ^ 3 / 2 := by
      have : |c * u ^ 3| ≤ d ^ 3 := by
        rw [abs_mul, abs_of_nonneg c0, abs_pow, ← hd]
        exact mul_le_of_le_one_left (by positivity) c1le
      have := (abs_le.1 this).1
      linarith
    have quart : u ^ 4 / 8 ≤ d ^ 3 / 8 := by
      have : u ^ 4 = d ^ 4 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, u2]; ring
      rw [this]
      have := mul_le_mul_of_nonneg_left (show d ≤ 1 by linarith) (pow_nonneg d0 3)
      nlinarith
    have sq : (c * u - u ^ 2 / 2) ^ 2 / 2 = c ^ 2 * u ^ 2 / 2 + -(c * u ^ 3) / 2 + u ^ 4 / 8 := by
      ring
    have d3 : 2 * d ^ 3 ≤ (1 - c1 ^ 2) / 8 * d ^ 2 := by
      have := mul_le_mul_of_nonneg_right dle (sq_nonneg d)
      nlinarith
    have cs : c ^ 2 * u ^ 2 ≤ c1 ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_right csq (sq_nonneg u)
    have gd : 0 ≤ (1 - c1 ^ 2) * d ^ 2 := mul_nonneg gap.le (sq_nonneg d)
    have main : Real.exp (c * u - u ^ 2 / 2) ≤
        1 + (c * u - u ^ 2 / 2) + (c * u - u ^ 2 / 2) ^ 2 / 2 +
          |c * u - u ^ 2 / 2| ^ 3 * (2 / 9) := by
      norm_num at e'
      linarith
    rw [sq] at main
    rw [u2] at main cube cs ⊢
    nlinarith [pow_nonneg d0 3]
  obtain ⟨i, hi⟩ : ∃ i, s b i ≠ 0 := by
    by_contra h
    push Not at h
    refine hne (funext fun j => ?_)
    have := h j.castSucc
    rwa [s_cast] at this
  rw [F_factor, F_factor]
  refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
  have z : ∑ i, Real.exp (c * s (0 : Fin p → ℝ) i - s (0 : Fin p → ℝ) i ^ 2 / 2) = p + 1 := by
    simp [s_zero]
  rw [z]
  have lt : ∑ i, Real.exp (c * s b i - s b i ^ 2 / 2) ≤
      ∑ i, (1 + c * s b i - (1 - c1 ^ 2) / 4 * s b i ^ 2) := Finset.sum_le_sum fun i _ => bound i
  have val : ∑ i, (1 + c * s b i - (1 - c1 ^ 2) / 4 * s b i ^ 2) =
      p + 1 - (1 - c1 ^ 2) / 4 * ∑ i, s b i ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_s]
    simp
  have pos : 0 < ∑ i, s b i ^ 2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by positivity⟩
  have := mul_pos (show 0 < (1 - c1 ^ 2) / 4 by linarith) pos
  linarith

attribute [local irreducible] F

/- The tie: some c in [0,1] where the origin and another point both maximise F_c. -/
theorem tie (hp : 2 ≤ p) : ∃ c ∈ Icc (0:ℝ) 1, ∃ m : Fin p → ℝ, m ≠ 0 ∧ m ∈ box p ∧
    F c m = F c (0 : Fin p → ℝ) ∧ ∀ b : Fin p → ℝ, F c b ≤ F c (0 : Fin p → ℝ) := by
  set A : Set ℝ := {c | ∀ b : Fin p → ℝ, F c b ≤ F c (0 : Fin p → ℝ)} with hA
  have Ac : IsClosed A := by
    have : A = ⋂ b : Fin p → ℝ, {c | F c b ≤ F c (0 : Fin p → ℝ)} := by
      ext c; simp [hA]
    rw [this]
    exact isClosed_iInter fun b => isClosed_le (F_cont_c b) (F_cont_c 0)
  set T : Set ℝ := {c | c ∈ Icc (0:ℝ) 1 ∧ Icc 0 c ⊆ A} with hT
  have T0 : (0:ℝ) ∈ T := by
    refine ⟨⟨le_rfl, zero_le_one⟩, fun c hc => ?_⟩
    have : c = 0 := le_antisymm hc.2 hc.1
    subst this
    exact F_at_zero
  have Tb : BddAbove T := ⟨1, fun c hc => hc.1.2⟩
  set cs := sSup T with hcs
  have cs0 : 0 ≤ cs := le_csSup Tb T0
  have cs1 : cs ≤ 1 := csSup_le ⟨0, T0⟩ fun c hc => hc.1.2
  have below : Ico 0 cs ⊆ A := by
    intro c hc
    obtain ⟨d, hd, cd⟩ := exists_lt_of_lt_csSup ⟨0, T0⟩ hc.2
    exact hd.2 ⟨hc.1, cd.le⟩
  have upto : Icc 0 cs ⊆ A := by
    rcases cs0.lt_or_eq with h | h
    · rw [← closure_Ico h.ne]
      exact closure_minimal below Ac
    · rw [← h]
      exact T0.2
  have csA : cs ∈ A := upto ⟨cs0, le_rfl⟩
  have cslt : cs < 1 := by
    refine lt_of_le_of_ne cs1 fun h => ?_
    obtain ⟨b, hb⟩ := F_at_one hp
    rw [h] at csA
    exact absurd (csA b) (not_le.2 hb)
  set c1 := (cs + 1) / 2 with hc1
  have c11 : c1 < 1 := by linarith
  -- points just above cs that are not in A
  have bad : ∀ k : ℕ, ∃ c, cs < c ∧ c ≤ c1 ∧ c ≤ cs + 1 / (k + 1) ∧ c ∉ A := by
    intro k
    by_contra h
    push Not at h
    set e := min c1 (cs + 1 / (k + 1)) with he
    have lt : cs < e := lt_min (by linarith) (by
      have : (0:ℝ) < 1 / (k + 1) := by positivity
      linarith)
    have : e ∈ T := by
      refine ⟨⟨by linarith, le_trans (min_le_left _ _) c11.le⟩, fun c hc => ?_⟩
      rcases le_or_gt c cs with h' | h'
      · exact upto ⟨hc.1, h'⟩
      · exact h c h' (le_trans hc.2 (min_le_left _ _)) (le_trans hc.2 (min_le_right _ _))
    exact absurd (le_csSup Tb this) (not_le.2 lt)
  choose ck ck1 ck2 ck3 ckA using bad
  have ck01 : ∀ k, ck k ∈ Icc (0:ℝ) 1 := fun k =>
    ⟨by linarith [ck1 k], le_trans (ck2 k) c11.le⟩
  choose bk bkbox bkmax using fun k => exists_max (p := p) (ck01 k)
  have bkgt : ∀ k, F (ck k) (0 : Fin p → ℝ) < F (ck k) (bk k) := by
    intro k
    have := ckA k
    simp only [hA, mem_ofPred_eq, not_forall, not_le] at this
    obtain ⟨b, hb⟩ := this
    exact hb.trans_le (bkmax k b)
  -- the maximisers stay away from the origin
  have gap : 0 < (1 - c1 ^ 2) / 16 := by
    have : 0 ≤ c1 := by linarith
    have : c1 ^ 2 < 1 := by nlinarith
    linarith
  set far : Set (Fin p → ℝ) := {b | ∃ i, (1 - c1 ^ 2) / 16 ≤ |s b i|} with hfar
  have farc : IsClosed far := by
    have : far = ⋃ i, {b : Fin p → ℝ | (1 - c1 ^ 2) / 16 ≤ |s b i|} := by
      ext b; simp [hfar]
    rw [this]
    exact isClosed_iUnion_of_finite fun i => isClosed_le continuous_const (s_cont i).abs
  have bkfar : ∀ k, bk k ∈ far := by
    intro k
    by_contra h
    simp only [hfar, mem_ofPred_eq, not_exists, not_le] at h
    have ne : bk k ≠ 0 := by
      intro e
      have := bkgt k
      rw [e] at this
      exact lt_irrefl _ this
    have := local_strict (ck01 k).1 (ck2 k) c11 (fun i => (h i).le) ne
    exact absurd (bkgt k) (not_lt.2 this.le)
  obtain ⟨m, hm, σ, σmono, conv⟩ :=
    (box_compact.inter_right farc).tendsto_subseq (x := bk) fun k => ⟨bkbox k, bkfar k⟩
  have cconv : Tendsto ck atTop (𝓝 cs) := by
    have up : Tendsto (fun k : ℕ => cs + 1 / ((k:ℝ) + 1)) atTop (𝓝 cs) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add cs
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up
      (fun k => (ck1 k).le) ck3
  have cconv' := cconv.comp σmono.tendsto_atTop
  have lim1 : Tendsto (fun k => F (ck (σ k)) (bk (σ k))) atTop (𝓝 (F cs m)) :=
    by
    have h : Tendsto (fun q : ℝ × (Fin p → ℝ) => F q.1 q.2) (𝓝 (cs, m)) (𝓝 (F cs m)) :=
      (F_cont₂ (p := p)).tendsto (cs, m)
    exact h.comp (cconv'.prodMk_nhds conv)
  have lim0 : Tendsto (fun k => F (ck (σ k)) (0 : Fin p → ℝ)) atTop
      (𝓝 (F cs (0 : Fin p → ℝ))) := ((F_cont_c 0).tendsto cs).comp cconv'
  have ge : F cs (0 : Fin p → ℝ) ≤ F cs m :=
    le_of_tendsto_of_tendsto' lim0 lim1 fun k => (bkgt (σ k)).le
  refine ⟨cs, ⟨cs0, cs1⟩, m, ?_, hm.1, le_antisymm (csA m) ge, csA⟩
  intro e
  obtain ⟨i, hi⟩ := hm.2
  rw [e, s_zero, abs_zero] at hi
  linarith

/-! ## (5) The two maximisers -/

lemma φ_pos (z : ℝ) : 0 < φ z := gaussianPDFReal_pos 0 1 z one_ne_zero

lemma φ_eq (z : ℝ) : φ z = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) := by
  simp [φ, gaussianPDFReal]

lemma φ_cont : Continuous φ := by
  have : φ = fun z => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) := funext φ_eq
  rw [this]; fun_prop

lemma φ_le (z : ℝ) : φ z ≤ φ 0 := by
  rw [φ_eq, φ_eq]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have := sq_nonneg z
  linarith

lemma φ_int (c : ℝ) (i : Fin (p + 1)) (H : Measure (Fin p → ℝ)) [IsFiniteMeasure H] :
    Integrable (fun b => φ (c - s b i)) H := by
  have : Continuous fun b : Fin p → ℝ => φ (c - s b i) :=
    φ_cont.comp (continuous_const.sub (s_cont i))
  exact Integrable.of_bound this.aestronglyMeasurable (φ 0)
    (ae_of_all _ fun b => by rw [Real.norm_of_nonneg (φ_pos _).le]; exact φ_le _)

lemma dens_X (i : Fin (p + 1)) (y : ℝ) (G : Measure (Fin p → ℝ)) :
    dens (X p i) y G = ∫ b, φ (y - s b i) ∂G := by
  simp only [dens, X_dot]

lemma sum_φ (c : ℝ) (b : Fin p → ℝ) :
    ∑ i, φ (c - s b i) = (Real.sqrt (2 * Real.pi))⁻¹ * F c b := by
  simp only [φ_eq, F, Finset.mul_sum]

/- If all fitted values of G equal φ(c) and the origin maximises F_c, then G maximises the
likelihood over all probability measures on R^p. -/
lemma optimal {c : ℝ} (hmax : ∀ b : Fin p → ℝ, F c b ≤ F c (0 : Fin p → ℝ))
    (G H : Measure (Fin p → ℝ)) [IsProbabilityMeasure H]
    (hG : ∀ i, dens (X p i) c G = φ c) :
    loglik (X p) (fun _ => c) H ≤ loglik (X p) (fun _ => c) G := by
  have dpos : ∀ i, 0 < dens (X p i) c H := by
    intro i
    rw [dens_X]
    refine (integral_pos_iff_support_of_nonneg (fun b => (φ_pos _).le) (φ_int c i H)).2 ?_
    have : Function.support (fun b : Fin p → ℝ => φ (c - s b i)) = univ := by
      ext b; simp [(φ_pos (c - s b i)).ne']
    simp [this]
  have each : ∀ i, Real.log (dens (X p i) c H) ≤
      Real.log (φ c) + (dens (X p i) c H / φ c - 1) := by
    intro i
    have := Real.log_le_sub_one_of_pos (div_pos (dpos i) (φ_pos c))
    rw [Real.log_div (dpos i).ne' (φ_pos c).ne'] at this
    linarith
  have total : ∑ i, dens (X p i) c H ≤ (p + 1) * φ c := by
    simp only [dens_X]
    rw [← integral_finsetSum _ fun i _ => φ_int c i H]
    have : ∀ b : Fin p → ℝ, ∑ i, φ (c - s b i) ≤ (p + 1) * φ c := by
      intro b
      rw [sum_φ, φ_eq]
      have := mul_le_mul_of_nonneg_left (hmax b)
        (show 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ by positivity)
      rw [F_zero] at this
      linarith
    have h := integral_mono (μ := H) (integrable_finsetSum _ fun i _ => φ_int c i H)
      (integrable_const ((p + 1) * φ c)) this
    simpa using h
  unfold loglik
  simp only [hG]
  refine (Finset.sum_le_sum fun i _ => each i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
  have : (∑ i, dens (X p i) c H) / φ c ≤ p + 1 := by
    rw [div_le_iff₀ (φ_pos c)]; exact total
  have one : ∑ _i : Fin (p + 1), (1:ℝ) = p + 1 := by simp
  linarith

/- The image of m under the k-th cyclic shift of the rows. -/
def orbit (m : Fin p → ℝ) (k : Fin (p + 1)) : Fin p → ℝ := fun j => s m (j.castSucc + k)

lemma s_orbit (m : Fin p → ℝ) (k i : Fin (p + 1)) : s (orbit m k) i = s m (i + k) := by
  induction i using Fin.lastCases with
  | cast j => rw [s_cast]; rfl
  | last =>
    have h : ∑ i, s m (i + k) = 0 := by
      rw [← sum_s m]
      exact Equiv.sum_comp (Equiv.addRight k) (s m)
    rw [Fin.sum_univ_castSucc] at h
    rw [s_last]
    unfold orbit
    linarith

/- The uniform distribution on the p+1 cyclic images of m. -/
def G2 (m : Fin p → ℝ) : Measure (Fin p → ℝ) :=
  ∑ k : Fin (p + 1), ((p + 1 : ℕ) : ENNReal)⁻¹ • Measure.dirac (orbit m k)

lemma G2_prob (m : Fin p → ℝ) : IsProbabilityMeasure (G2 m) := by
  refine ⟨?_⟩
  simp only [G2, FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ,
    smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _)

lemma G2_integral (m : Fin p → ℝ) (f : (Fin p → ℝ) → ℝ) :
    ∫ b, f b ∂G2 m = ((p:ℝ) + 1)⁻¹ * ∑ k, f (orbit m k) := by
  have i : ∀ k ∈ (Finset.univ : Finset (Fin (p + 1))), Integrable f
      (((p + 1 : ℕ) : ENNReal)⁻¹ • Measure.dirac (orbit m k)) := fun k _ =>
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [G2, integral_finsetSum_measure i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul]
  push_cast
  ring

/- Two different maximisers, for every p ≥ 2: on the box [-3p,3p]^p and over all probability
measures on R^p. -/
def cube (p : ℕ) : Set (Fin p → ℝ) := Set.univ.pi fun _ => Icc (-(3 * p : ℝ)) (3 * p)

theorem two_maximisers (hp : 2 ≤ p) : ∃ c ∈ Icc (0:ℝ) 1, ∃ G₁ G₂ : Measure (Fin p → ℝ),
    G₁ ≠ G₂ ∧
    IsNPMLE (X p) (fun _ => c) (cube p) G₁ ∧ IsNPMLE (X p) (fun _ => c) (cube p) G₂ ∧
    IsNPMLE (X p) (fun _ => c) univ G₁ ∧ IsNPMLE (X p) (fun _ => c) univ G₂ := by
  obtain ⟨c, hc, m, m0, mbox, meq, hmax⟩ := tie hp
  refine ⟨c, hc, Measure.dirac 0, G2 m, ?_⟩
  have := G2_prob m
  have d1 : ∀ i, dens (X p i) c (Measure.dirac 0) = φ c := by
    intro i
    rw [dens_X, integral_dirac, s_zero, sub_zero]
  have d2 : ∀ i, dens (X p i) c (G2 m) = φ c := by
    intro i
    rw [dens_X, G2_integral]
    simp only [s_orbit]
    have : ∑ k, φ (c - s m (i + k)) = ∑ j, φ (c - s m j) :=
      Equiv.sum_comp (Equiv.addLeft i) fun j => φ (c - s m j)
    rw [this, sum_φ, meq, F_zero, φ_eq]
    have : (p:ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have ne : Measure.dirac (0 : Fin p → ℝ) ≠ G2 m := by
    intro h
    have at0 : G2 m {0} = 1 := by rw [← h]; simp
    have : G2 m {0} = 0 := by
      have no : ∀ k, orbit m k ≠ 0 := by
        intro k e
        have all : ∀ i, s m (i + k) = 0 := fun i => by rw [← s_orbit, e, s_zero]
        refine m0 (funext fun j => ?_)
        have := all (j.castSucc - k)
        rwa [sub_add_cancel, s_cast] at this
      simp [G2, no]
    rw [this] at at0
    exact zero_ne_one at0
  have cubem : MeasurableSet (cube p) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have in0 : (0 : Fin p → ℝ) ∈ cube p := by
    intro j _
    have : (0:ℝ) ≤ 3 * p := by positivity
    exact ⟨by simp, this⟩
  have s1 : Measure.dirac (0 : Fin p → ℝ) (cube p)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ cubem.compl]
    simp [in0]
  have s2 : G2 m (cube p)ᶜ = 0 := by
    have : ∀ k, orbit m k ∈ cube p := fun k j _ => abs_le.1 (mbox _)
    simp only [G2, FunLike.coe_sum, Finset.sum_apply, smul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Measure.dirac_apply' _ cubem.compl]
    simp [this k]
  have un : ∀ G : Measure (Fin p → ℝ), G (univ : Set (Fin p → ℝ))ᶜ = 0 := by simp
  exact ⟨ne, ⟨inferInstance, s1, fun H hH _ => optimal hmax _ H d1⟩,
    ⟨this, s2, fun H hH _ => optimal hmax _ H d2⟩,
    ⟨inferInstance, un _, fun H hH _ => optimal hmax _ H d1⟩,
    ⟨this, un _, fun H hH _ => optimal hmax _ H d2⟩⟩

lemma cube_compact (p : ℕ) : IsCompact (cube p) := isCompact_univ_pi fun _ => isCompact_Icc

/- General position does not give uniqueness, in any dimension p ≥ 2. -/
theorem general_position_not_unique (hp : 2 ≤ p) (K : Set (Fin p → ℝ))
    (hK : K = cube p ∨ K = univ) :
    ¬ ∀ (n : ℕ) (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ), GeneralPosition x →
      ∀ G G', IsNPMLE x y K G → IsNPMLE x y K G' → G = G' := by
  intro h
  obtain ⟨c, -, G₁, G₂, ne, a, b, d, e⟩ := two_maximisers hp
  rcases hK with rfl | rfl
  · exact ne (h _ (X p) _ (generalPosition p) G₁ G₂ a b)
  · exact ne (h _ (X p) _ (generalPosition p) G₁ G₂ d e)

/-! ## The case p = 2 written out -/

/- Rows (1,0), (0,1), (-1,-1): any two are linearly independent. -/
lemma X2_rows : X 2 = ![![1, 0], ![0, 1], ![-1, -1]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [X, Fin.snoc]

lemma any_two (i j : Fin 3) (h : i ≠ j) : LinearIndependent ℝ ![X 2 i, X 2 j] := by
  have := generalPosition 2 ![i, j] (by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
    · exact h hab
    · exact h hab.symm)
  convert this using 1
  funext k
  fin_cases k <;> rfl

/- The negation of "any two rows linearly independent implies uniqueness", p = 2. -/
theorem two_rows_not_unique (K : Set (Fin 2 → ℝ)) (hK : K = cube 2 ∨ K = univ) :
    ¬ ∀ (n : ℕ) (x : Fin n → Fin 2 → ℝ) (y : Fin n → ℝ),
      (∀ i j, i ≠ j → LinearIndependent ℝ ![x i, x j]) →
      ∀ G G', IsNPMLE x y K G → IsNPMLE x y K G' → G = G' := by
  intro h
  obtain ⟨c, -, G₁, G₂, ne, a, b, d, e⟩ := two_maximisers (p := 2) le_rfl
  rcases hK with rfl | rfl
  · exact ne (h _ (X 2) _ any_two G₁ G₂ a b)
  · exact ne (h _ (X 2) _ any_two G₁ G₂ d e)

end MIXGEN

#print axioms MIXGEN.generalPosition
#print axioms MIXGEN.tie
#print axioms MIXGEN.two_maximisers
#print axioms MIXGEN.cube_compact
#print axioms MIXGEN.general_position_not_unique
#print axioms MIXGEN.X2_rows
#print axioms MIXGEN.any_two
#print axioms MIXGEN.two_rows_not_unique
