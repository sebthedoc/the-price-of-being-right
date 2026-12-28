import Mathlib

/-!
Matejka and McKay, "Rational inattention to discrete choices: a new foundation for the
multinomial logit model", American Economic Review 105(1) (2015) 272-298, with the online
appendix. Page numbers in the comments are those of the authors' manuscript (pages 1-25); in the
published article Proposition 3 is on p.289 and Proposition 5 on p.291.

Statements concerned: Proposition 3 (monotonicity) and Proposition 5 (similar actions). Neither
holds as stated with three actions. Two added conditions under which Proposition 3 holds are
proved; they are repairs, not the paper's statements.

All payoffs in the examples are natural logarithms of positive rationals, lambda = 1, so that
exp(v_i(s)/lambda) is that rational. Nothing is approximated.
-/

namespace MM35

open Finset

/-! ## The decision maker's original problem, pp.5-9 -/

section Model

variable {S A : Type} [Fintype S] [Fintype A]

/- Prior G, here on a finite set of states. -/
def IsPrior (g : S → ℝ) : Prop := (∀ s, 0 ≤ g s) ∧ ∑ s, g s = 1

/- (11)-(12), p.7: conditional choice probabilities P s i = P_i(v(s)). -/
def IsStrategy (P : S → A → ℝ) : Prop := (∀ s i, 0 ≤ P s i) ∧ ∀ s, ∑ i, P s i = 1

/- (7), p.7: unconditional probability P_i^0. -/
def marg (g : S → ℝ) (P : S → A → ℝ) (i : A) : ℝ := ∑ s, g s * P s i

/- (9), p.7: c(P,G) = lambda (-sum_i P_i^0 log P_i^0 + E sum_i P_i(v) log P_i(v)).
In Mathlib log 0 = 0, hence 0 log 0 = 0. -/
noncomputable def cost (lam : ℝ) (g : S → ℝ) (P : S → A → ℝ) : ℝ :=
  lam * (-(∑ i, marg g P i * Real.log (marg g P i)) + ∑ s, g s * ∑ i, P s i * Real.log (P s i))

/- The maximand of (10), p.7. v i s is the payoff of action i in state s. -/
noncomputable def objective (lam : ℝ) (g : S → ℝ) (v : A → S → ℝ) (P : S → A → ℝ) : ℝ :=
  (∑ s, g s * ∑ i, P s i * v i s) - cost lam g P

/- A solution of (10)-(12), Corollary 1, p.7. -/
def IsSolution (lam : ℝ) (g : S → ℝ) (v : A → S → ℝ) (P : S → A → ℝ) : Prop :=
  IsStrategy P ∧ ∀ Q : S → A → ℝ, IsStrategy Q → objective lam g v Q ≤ objective lam g v P

/- The solution is unique: every solution agrees with it in every state of positive probability
(conditional probabilities in states of probability zero do not enter the problem). -/
def UniqueSolution (lam : ℝ) (g : S → ℝ) (v : A → S → ℝ) (P : S → A → ℝ) : Prop :=
  IsSolution lam g v P ∧ ∀ Q, IsSolution lam g v Q → ∀ s, 0 < g s → Q s = P s

/-! ## The two published statements -/

end Model

/- PROPOSITION 3, p.15: "Assume λ > 0 and let {P_i^0} be the unique solution to the agent's
maximization problem with prior G(v). If Ĝ(v̂) is generated from G(v) by transforming v to v̂
such that v̂_i = v_i for all i > 1, v̂_1 ≥ v_1 for all v and v̂_1 > v_1 on a set of positive
measure, then P̂_1^0 ≥ P_1^0, where {P̂_i^0} is the solution to the problem with prior Ĝ. The
last inequality holds strictly if P_1^0 ∈ (0, 1)."
Finite states: the prior on value vectors is the pair (g, v), and the transformation replaces v
by v'. Action "1" is i1. -/
def Proposition3 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (lam : ℝ) (g : S → ℝ) (v v' : A → S → ℝ) (i1 : A),
    0 < lam → IsPrior g →
    (∀ i, i ≠ i1 → ∀ s, v' i s = v i s) →
    (∀ s, v i1 s ≤ v' i1 s) →
    (∃ s, 0 < g s ∧ v i1 s < v' i1 s) →
    ∀ P P' : S → A → ℝ, UniqueSolution lam g v P → UniqueSolution lam g v' P' →
      marg g P i1 ≤ marg g P' i1 ∧
      (0 < marg g P i1 → marg g P i1 < 1 → marg g P i1 < marg g P' i1)

/- The same with the payoff of action 1 strictly higher in every state: a weaker statement. -/
def Proposition3EveryState : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (lam : ℝ) (g : S → ℝ) (v v' : A → S → ℝ) (i1 : A),
    0 < lam → IsPrior g →
    (∀ i, i ≠ i1 → ∀ s, v' i s = v i s) →
    (∀ s, v i1 s < v' i1 s) →
    ∀ P P' : S → A → ℝ, UniqueSolution lam g v P → UniqueSolution lam g v' P' →
      marg g P i1 ≤ marg g P' i1

/- PROPOSITION 5, pp.16-17: "Assume λ > 0 and let {P_i^0} be the unique solution to the agent's
maximization problem with prior G(v). Let the prior G(.) be such that the there exist two states
of positive probabilities P_1 and P_2 with (v_1, v_2) = (H, L) in state 1, and (v_1, v_2) =
(L, H) in state 2, and let the payoff of any other action be equal in both states. If Ĝ(v̂) is
generated from G(.) by relocating probability mass Π ≤ min(P_1, P_2) from state 1 to state 3,
where (v_1, v_2) = (L, L), and relocating probability mass Π from state 2 to state 4, where
(v_1, v_2) = (H, H), then P̂_1^0 + P̂_2^0 < P_1^0 + P_2^0, where {P̂_i^0} is the solution to the
problem with prior Ĝ."
Added here, each only weakening the statement: L < H, Π > 0, and the other actions take the same
payoff in all four states (as the proof on appendix p.8 says). -/
def Proposition5 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] (lam : ℝ) (g : S → ℝ)
    (v : A → S → ℝ) (i1 i2 : A) (s1 s2 s3 s4 : S) (H L m : ℝ),
    0 < lam → IsPrior g → i1 ≠ i2 →
    s1 ≠ s2 → s1 ≠ s3 → s1 ≠ s4 → s2 ≠ s3 → s2 ≠ s4 → s3 ≠ s4 → L < H →
    v i1 s1 = H → v i2 s1 = L → v i1 s2 = L → v i2 s2 = H →
    v i1 s3 = L → v i2 s3 = L → v i1 s4 = H → v i2 s4 = H →
    (∀ i, i ≠ i1 → i ≠ i2 → v i s2 = v i s1 ∧ v i s3 = v i s1 ∧ v i s4 = v i s1) →
    0 < g s1 → 0 < g s2 → 0 < m → m ≤ g s1 → m ≤ g s2 →
    ∀ g' : S → ℝ,
      (∀ s, g' s = g s - (if s = s1 ∨ s = s2 then m else 0)
        + (if s = s3 ∨ s = s4 then m else 0)) →
      ∀ P P' : S → A → ℝ, UniqueSolution lam g v P → UniqueSolution lam g' v P' →
        marg g' P' i1 + marg g' P' i2 < marg g P i1 + marg g P i2

/-! ## The reduction: Gibbs inequality -/

section Theory

set_option linter.unusedSectionVars false

variable {S A : Type} [Fintype S] [Fintype A]

/- x_i(s) = exp(v_i(s)/lambda), D_p(s) = sum_i p_i x_i(s), F(p) = E log D_p (Lemma 2, p.10). -/
noncomputable def X (lam : ℝ) (v : A → S → ℝ) (s : S) (i : A) : ℝ := Real.exp (v i s / lam)

noncomputable def D (lam : ℝ) (v : A → S → ℝ) (p : A → ℝ) (s : S) : ℝ := ∑ i, p i * X lam v s i

noncomputable def Fobj (lam : ℝ) (g : S → ℝ) (v : A → S → ℝ) (p : A → ℝ) : ℝ :=
  ∑ s, g s * Real.log (D lam v p s)

noncomputable def logit (lam : ℝ) (v : A → S → ℝ) (p : A → ℝ) (s : S) (i : A) : ℝ :=
  p i * X lam v s i / D lam v p s

def IsDist (p : A → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

lemma X_pos (lam : ℝ) (v : A → S → ℝ) (s : S) (i : A) : 0 < X lam v s i := Real.exp_pos _

lemma exists_pos_of_sum_one {p : A → ℝ} (h1 : ∑ i, p i = 1) : ∃ i, 0 < p i := by
  by_contra h
  push Not at h
  have : ∑ i, p i ≤ 0 := sum_nonpos fun i _ => h i
  linarith

lemma D_pos (lam : ℝ) (v : A → S → ℝ) {p : A → ℝ} (hp : IsDist p) (s : S) : 0 < D lam v p s := by
  obtain ⟨j, hj⟩ := exists_pos_of_sum_one hp.2
  exact sum_pos' (fun i _ => mul_nonneg (hp.1 i) (X_pos ..).le)
    ⟨j, mem_univ _, mul_pos hj (X_pos ..)⟩

lemma marg_dist {g : S → ℝ} (hg : IsPrior g) {P : S → A → ℝ} (hP : IsStrategy P) :
    IsDist (marg g P) := by
  refine ⟨fun i => sum_nonneg fun s _ => mul_nonneg (hg.1 s) (hP.1 s i), ?_⟩
  unfold marg
  rw [sum_comm]
  simp only [← mul_sum, hP.2, mul_one]
  exact hg.2

/- Gibbs inequality in one state, with its equality case. -/
lemma gibbs {P x m : A → ℝ} (hP : ∀ i, 0 ≤ P i) (hP1 : ∑ i, P i = 1) (hx : ∀ i, 0 < x i)
    (hm : ∀ i, 0 ≤ m i) (hPm : ∀ i, 0 < P i → 0 < m i) :
    (∑ i, P i * (Real.log (x i) - Real.log (P i) + Real.log (m i)) ≤ Real.log (∑ i, m i * x i)) ∧
    (∑ i, P i * (Real.log (x i) - Real.log (P i) + Real.log (m i)) = Real.log (∑ i, m i * x i) →
      ∀ i, P i = m i * x i / ∑ j, m j * x j) := by
  set d := ∑ i, m i * x i with hd
  have hdpos : 0 < d := by
    obtain ⟨j, hj⟩ := exists_pos_of_sum_one hP1
    exact sum_pos' (fun i _ => mul_nonneg (hm i) (hx i).le)
      ⟨j, mem_univ _, mul_pos (hPm j hj) (hx j)⟩
  set sl : A → ℝ := fun i => P i * Real.log d + m i * x i / d - P i
    - P i * (Real.log (x i) - Real.log (P i) + Real.log (m i)) with hsl
  have key : ∀ i, 0 ≤ sl i ∧ (sl i = 0 → P i = m i * x i / d) := by
    intro i
    rcases (hP i).lt_or_eq with h | h
    · have hmi := hPm i h
      set t := m i * x i / (P i * d) with ht
      have htpos : 0 < t := div_pos (mul_pos hmi (hx i)) (mul_pos h hdpos)
      have hlog : Real.log t
          = Real.log (m i) + Real.log (x i) - Real.log (P i) - Real.log d := by
        rw [ht, Real.log_div (mul_pos hmi (hx i)).ne' (mul_pos h hdpos).ne',
          Real.log_mul hmi.ne' (hx i).ne', Real.log_mul h.ne' hdpos.ne']
        ring
      have hPt : P i * t = m i * x i / d := by
        rw [ht]; field_simp
      have e : sl i = P i * (t - 1 - Real.log t) := by
        simp only [hsl]
        rw [hlog, ← hPt]; ring
      refine ⟨?_, fun h0 => ?_⟩
      · rw [e]
        exact mul_nonneg h.le (by linarith [Real.log_le_sub_one_of_pos htpos])
      · have ht1 : t = 1 := by
          by_contra hne
          have := Real.log_lt_sub_one_of_pos htpos hne
          have : 0 < P i * (t - 1 - Real.log t) := mul_pos h (by linarith)
          linarith
        rw [← hPt, ht1, mul_one]
    · have e : sl i = m i * x i / d := by
        simp only [hsl, ← h]; ring
      refine ⟨?_, fun h0 => ?_⟩
      · rw [e]; exact div_nonneg (mul_nonneg (hm i) (hx i).le) hdpos.le
      · rw [← h, ← e, h0]
  have hsum : ∑ i, sl i
      = Real.log d - ∑ i, P i * (Real.log (x i) - Real.log (P i) + Real.log (m i)) := by
    simp only [hsl, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_div, hP1, ← hd,
      div_self hdpos.ne']
    ring
  refine ⟨?_, fun heq i => (key i).2 ?_⟩
  · have := sum_nonneg fun i (_ : i ∈ univ) => (key i).1
    linarith
  · have h0 : ∑ i, sl i = 0 := by rw [hsum, heq, sub_self]
    exact (sum_eq_zero_iff_of_nonneg fun i _ => (key i).1).1 h0 i (mem_univ _)

/- The objective divided by lambda, written state by state. -/
lemma objective_eq {lam : ℝ} (hlam : 0 < lam) (g : S → ℝ) (v : A → S → ℝ) (P : S → A → ℝ) :
    objective lam g v P = lam * ∑ s, g s * ∑ i, P s i *
      (Real.log (X lam v s i) - Real.log (P s i) + Real.log (marg g P i)) := by
  have hm : ∑ i, marg g P i * Real.log (marg g P i)
      = ∑ s, g s * ∑ i, P s i * Real.log (marg g P i) := by
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul]
    rfl
  unfold objective cost
  rw [hm]
  simp only [X, Real.log_exp, mul_add, mul_neg, mul_sum, ← sum_neg_distrib, ← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  refine sum_congr rfl fun i _ => ?_
  field_simp
  ring

lemma marg_pos_of {g : S → ℝ} (hg : IsPrior g) {P : S → A → ℝ} (hP : IsStrategy P) {s : S}
    (hs : 0 < g s) {i : A} (hi : 0 < P s i) : 0 < marg g P i :=
  sum_pos' (fun t _ => mul_nonneg (hg.1 t) (hP.1 t i)) ⟨s, mem_univ _, mul_pos hs hi⟩

lemma state_le {lam : ℝ} {g : S → ℝ} (hg : IsPrior g) (v : A → S → ℝ) {P : S → A → ℝ}
    (hP : IsStrategy P) (s : S) :
    g s * ∑ i, P s i * (Real.log (X lam v s i) - Real.log (P s i) + Real.log (marg g P i))
      ≤ g s * Real.log (D lam v (marg g P) s) := by
  rcases (hg.1 s).lt_or_eq with hs | hs
  · exact mul_le_mul_of_nonneg_left
      (gibbs (hP.1 s) (hP.2 s) (X_pos lam v s) (marg_dist hg hP).1
        (fun i hi => marg_pos_of hg hP hs hi)).1 hs.le
  · simp [← hs]

/- Any strategy: objective ≤ lambda F(its marginal). -/
lemma objective_le {lam : ℝ} (hlam : 0 < lam) {g : S → ℝ} (hg : IsPrior g) (v : A → S → ℝ)
    {P : S → A → ℝ} (hP : IsStrategy P) :
    objective lam g v P ≤ lam * Fobj lam g v (marg g P) := by
  rw [objective_eq hlam]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => state_le hg v hP s) hlam.le

lemma logit_strategy (lam : ℝ) (v : A → S → ℝ) {p : A → ℝ} (hp : IsDist p) :
    IsStrategy (logit lam v p) := by
  refine ⟨fun s i => div_nonneg (mul_nonneg (hp.1 i) (X_pos ..).le) (D_pos lam v hp s).le,
    fun s => ?_⟩
  unfold logit
  rw [← sum_div]
  exact div_self (D_pos lam v hp s).ne'

/- The logit strategy built on p does at least as well as lambda F(p). -/
lemma le_objective_logit {lam : ℝ} (hlam : 0 < lam) {g : S → ℝ} (hg : IsPrior g)
    (v : A → S → ℝ) {p : A → ℝ} (hp : IsDist p) :
    lam * Fobj lam g v p ≤ objective lam g v (logit lam v p) := by
  set P := logit lam v p with hPdef
  have hP : IsStrategy P := logit_strategy lam v hp
  set m := marg g P with hmdef
  have hm : IsDist m := marg_dist hg hP
  rw [objective_eq hlam, ← hmdef]
  refine mul_le_mul_of_nonneg_left ?_ hlam.le
  have e : ∀ s, ∑ i, P s i * (Real.log (X lam v s i) - Real.log (P s i) + Real.log (m i))
      = Real.log (D lam v p s) + ∑ i, P s i * (Real.log (m i) - Real.log (p i)) := by
    intro s
    have : ∀ i, P s i * (Real.log (X lam v s i) - Real.log (P s i) + Real.log (m i))
        = P s i * Real.log (D lam v p s) + P s i * (Real.log (m i) - Real.log (p i)) := by
      intro i
      rcases (hp.1 i).lt_or_eq with h | h
      · have : Real.log (P s i)
            = Real.log (p i) + Real.log (X lam v s i) - Real.log (D lam v p s) := by
          rw [hPdef]; unfold logit
          rw [Real.log_div (mul_pos h (X_pos ..)).ne' (D_pos lam v hp s).ne',
            Real.log_mul h.ne' (X_pos ..).ne']
        rw [this]; ring
      · have : P s i = 0 := by rw [hPdef]; unfold logit; rw [← h]; simp
        rw [this]; ring
    rw [sum_congr rfl fun i _ => this i, sum_add_distrib, ← sum_mul, hP.2 s, one_mul]
  have hswap : ∑ s, g s * ∑ i, P s i * (Real.log (m i) - Real.log (p i))
      = ∑ i, m i * (Real.log (m i) - Real.log (p i)) := by
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul]
    rfl
  have hkl : 0 ≤ ∑ i, m i * (Real.log (m i) - Real.log (p i)) := by
    have h : ∀ i, m i - p i ≤ m i * (Real.log (m i) - Real.log (p i)) := by
      intro i
      rcases (hm.1 i).lt_or_eq with hmi | hmi
      · have hpi : 0 < p i := by
          rcases (hp.1 i).lt_or_eq with h | h
          · exact h
          · have : m i = 0 := by
              rw [hmdef]; unfold marg
              refine sum_eq_zero fun s _ => ?_
              rw [hPdef]; unfold logit; rw [← h]; simp
            linarith
        have := Real.log_le_sub_one_of_pos (div_pos hpi hmi)
        rw [Real.log_div hpi.ne' hmi.ne'] at this
        have := mul_le_mul_of_nonneg_left this hmi.le
        have e2 : m i * (p i / m i - 1) = p i - m i := by field_simp
        nlinarith
      · rw [← hmi]; simp [hp.1 i]
    have := sum_le_sum fun i (_ : i ∈ univ) => h i
    rw [sum_sub_distrib, hm.2, hp.2, sub_self] at this
    exact this
  unfold Fobj
  rw [sum_congr rfl fun s (_ : s ∈ univ) => show
      g s * ∑ i, P s i * (Real.log (X lam v s i) - Real.log (P s i) + Real.log (m i))
        = g s * Real.log (D lam v p s)
          + g s * ∑ i, P s i * (Real.log (m i) - Real.log (p i)) by rw [e s, mul_add],
    sum_add_distrib, hswap]
  linarith

/- The marginal of a solution of the original problem maximises F over the simplex. -/
lemma marg_maximises {lam : ℝ} (hlam : 0 < lam) {g : S → ℝ} (hg : IsPrior g) {v : A → S → ℝ}
    {P : S → A → ℝ} (hP : IsSolution lam g v P) {q : A → ℝ} (hq : IsDist q) :
    Fobj lam g v q ≤ Fobj lam g v (marg g P) := by
  have h1 := le_objective_logit hlam hg v hq
  have h2 := hP.2 _ (logit_strategy lam v hq)
  have h3 := objective_le hlam hg v hP.1
  exact le_of_mul_le_mul_left (by linarith) hlam

/- Corollary 2 (17), p.10, derived from the original problem. -/
lemma normalization {lam : ℝ} (hlam : 0 < lam) {g : S → ℝ} (hg : IsPrior g) {v : A → S → ℝ}
    {P : S → A → ℝ} (hP : IsSolution lam g v P) {i : A} (hi : 0 < marg g P i) :
    ∑ s, g s * (X lam v s i / D lam v (marg g P) s) = 1 := by
  classical
  set p := marg g P with hpdef
  have hp : IsDist p := marg_dist hg hP.1
  set q : ℝ → A → ℝ := fun h j => p j + h * ((if j = i then 1 else 0) - p j) with hq
  have hD : ∀ h s, D lam v (q h) s
      = D lam v p s + h * (X lam v s i - D lam v p s) := by
    intro h s
    simp only [D, hq, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, sub_mul, sum_sub_distrib,
      ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  have hq0 : q 0 = p := by funext j; simp [hq]
  have hmax : IsLocalMax (fun h => Fobj lam g v (q h)) 0 := by
    have hev : ∀ᶠ h in nhds (0 : ℝ), h < 1 ∧ 0 < p i + h * (1 - p i) := by
      refine (eventually_lt_nhds zero_lt_one).and ?_
      have : Filter.Tendsto (fun h : ℝ => p i + h * (1 - p i)) (nhds 0)
          (nhds (p i + 0 * (1 - p i))) :=
        (tendsto_const_nhds.add (Filter.tendsto_id.mul_const _))
      rw [zero_mul, add_zero] at this
      exact this.eventually_const_lt hi
    refine hev.mono fun h hh => ?_
    have hdist : IsDist (q h) := by
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hj : j = i
        · simp only [hq, hj, ite_true]; exact hh.2.le
        · simp only [hq, ite_eq_right hj]
          have := mul_nonneg (sub_nonneg.2 hh.1.le) (hp.1 j)
          nlinarith
      · simp only [hq, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_ite_eq', mem_univ,
          ite_true, hp.2]
        ring
    have := marg_maximises hlam hg hP hdist
    simpa only [hq0] using this
  have hder : HasDerivAt (fun h => Fobj lam g v (q h))
      (∑ s, g s * ((X lam v s i - D lam v p s) / D lam v p s)) 0 := by
    unfold Fobj
    refine HasDerivAt.fun_sum fun s _ => HasDerivAt.const_mul _ ?_
    simp only [hD]
    have h1 : HasDerivAt (fun h : ℝ => D lam v p s + h * (X lam v s i - D lam v p s))
        (X lam v s i - D lam v p s) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (X lam v s i - D lam v p s)).const_add
        (D lam v p s)
    have h2 := h1.log (by simpa using (D_pos lam v hp s).ne')
    simpa using h2
  have h0 := hmax.hasDerivAt_eq_zero hder
  have e : ∀ s, g s * ((X lam v s i - D lam v p s) / D lam v p s)
      = g s * (X lam v s i / D lam v p s) - g s := by
    intro s
    rw [sub_div, div_self (D_pos lam v hp s).ne', mul_sub, mul_one]
  rw [sum_congr rfl fun s _ => e s, sum_sub_distrib, hg.2] at h0
  linarith

/- Sufficient conditions for an interior unique solution of the original problem. -/
theorem certificate {lam : ℝ} (hlam : 0 < lam) {g : S → ℝ} (hg : IsPrior g) (v : A → S → ℝ)
    {p : A → ℝ} (hp : IsDist p) (hfoc : ∀ i, ∑ s, g s * (X lam v s i / D lam v p s) = 1)
    (hind : ∀ c : A → ℝ, (∀ s, 0 < g s → ∑ i, c i * X lam v s i = 0) → ∀ i, c i = 0) :
    UniqueSolution lam g v (logit lam v p) ∧ marg g (logit lam v p) = p := by
  have hmarg : marg g (logit lam v p) = p := by
    funext i
    have : ∀ s, g s * logit lam v p s i = p i * (g s * (X lam v s i / D lam v p s)) := by
      intro s; unfold logit; ring
    unfold marg
    rw [sum_congr rfl fun s _ => this s, ← mul_sum, hfoc i, mul_one]
  have hD0 := D_pos lam v hp
  have hratio : ∀ q : A → ℝ, IsDist q → ∑ s, g s * (D lam v q s / D lam v p s) = 1 := by
    intro q hq
    have e : ∀ s, g s * (D lam v q s / D lam v p s)
        = ∑ i, q i * (g s * (X lam v s i / D lam v p s)) := by
      intro s
      unfold D
      rw [sum_div, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [sum_congr rfl fun s _ => e s, sum_comm]
    simp only [← mul_sum, hfoc, mul_one]
    exact hq.2
  have hterm : ∀ q : A → ℝ, IsDist q → ∀ s,
      g s * Real.log (D lam v q s)
        ≤ g s * (Real.log (D lam v p s) + D lam v q s / D lam v p s - 1) := by
    intro q hq s
    refine mul_le_mul_of_nonneg_left ?_ (hg.1 s)
    have := Real.log_le_sub_one_of_pos (div_pos (D_pos lam v hq s) (hD0 s))
    rw [Real.log_div (D_pos lam v hq s).ne' (hD0 s).ne'] at this
    linarith
  have hsum : ∀ q : A → ℝ, IsDist q →
      ∑ s, g s * (Real.log (D lam v p s) + D lam v q s / D lam v p s - 1) = Fobj lam g v p := by
    intro q hq
    simp only [mul_sub, mul_add, mul_one, sum_sub_distrib, sum_add_distrib, hratio q hq, hg.2,
      Fobj]
    ring
  have hF : ∀ q : A → ℝ, IsDist q → Fobj lam g v q ≤ Fobj lam g v p := fun q hq =>
    (sum_le_sum fun s _ => hterm q hq s).trans_eq (hsum q hq)
  have hbest := le_objective_logit hlam hg v hp
  have hsol : IsSolution lam g v (logit lam v p) := by
    refine ⟨logit_strategy lam v hp, fun Q hQ => ?_⟩
    have h1 := objective_le hlam hg v hQ
    have h2 := mul_le_mul_of_nonneg_left (hF _ (marg_dist hg hQ)) hlam.le
    linarith
  refine ⟨⟨hsol, fun Q hQ s hs => ?_⟩, hmarg⟩
  set q := marg g Q with hqdef
  have hq : IsDist q := marg_dist hg hQ.1
  have h1 := objective_le hlam hg v hQ.1
  rw [← hqdef] at h1
  have h2 := hQ.2 _ (logit_strategy lam v hp)
  have hFq : Fobj lam g v q = Fobj lam g v p :=
    le_antisymm (hF q hq) (le_of_mul_le_mul_left (by linarith) hlam)
  have hobj : objective lam g v Q = lam * Fobj lam g v q := by
    refine le_antisymm h1 ?_
    rw [hFq]; linarith
  -- equal denominators in every state of positive probability
  have hden : ∀ t, 0 < g t → D lam v q t = D lam v p t := by
    intro t ht
    have h3 : g t * Real.log (D lam v q t)
        = g t * (Real.log (D lam v p t) + D lam v q t / D lam v p t - 1) := by
      refine (sum_eq_sum_iff_of_le fun s _ => hterm q hq s).1 ?_ t (mem_univ _)
      rw [hsum q hq]; exact hFq
    have h4 := mul_left_cancel₀ ht.ne' h3
    by_contra hne
    have h5 : D lam v q t / D lam v p t ≠ 1 := by
      intro h
      exact hne ((div_eq_one_iff_eq (hD0 t).ne').1 h)
    have h6 := Real.log_lt_sub_one_of_pos (div_pos (D_pos lam v hq t) (hD0 t)) h5
    rw [Real.log_div (D_pos lam v hq t).ne' (hD0 t).ne'] at h6
    linarith
  have hqp : q = p := by
    have h := hind (fun i => q i - p i) (fun t ht => by
      simp only [sub_mul, sum_sub_distrib]
      exact sub_eq_zero.2 (hden t ht))
    funext i
    exact sub_eq_zero.1 (h i)
  -- equality in the Gibbs inequality
  have hgib : g s * ∑ i, Q s i * (Real.log (X lam v s i) - Real.log (Q s i) + Real.log (q i))
      = g s * Real.log (D lam v q s) := by
    refine (sum_eq_sum_iff_of_le fun t _ => state_le hg v hQ.1 t).1 ?_ s (mem_univ _)
    have h := hobj
    rw [objective_eq hlam] at h
    exact mul_left_cancel₀ hlam.ne' h
  have h7 := (gibbs (hQ.1.1 s) (hQ.1.2 s) (X_pos lam v s) hq.1
    (fun i hi => marg_pos_of hg hQ.1 hs hi)).2 (mul_left_cancel₀ hs.ne' hgib)
  funext i
  rw [h7 i, hqp]
  rfl

/-! ## Repairs of Proposition 3 (not the paper's statement: added conditions) -/

/- REPAIR 1: there are only two actions, a and b. No uniqueness is needed. -/
theorem repair_two_actions {lam : ℝ} (hlam : 0 < lam) {g : S → ℝ} (hg : IsPrior g)
    {v v' : A → S → ℝ} {a b : A} (hab : a ≠ b) (htwo : ∀ i, i = a ∨ i = b)
    (hb : ∀ s, v' b s = v b s) (hle : ∀ s, v a s ≤ v' a s)
    (hlt : ∃ s, 0 < g s ∧ v a s < v' a s)
    {P P' : S → A → ℝ} (hP : IsSolution lam g v P) (hP' : IsSolution lam g v' P') :
    marg g P a ≤ marg g P' a ∧
      (0 < marg g P a → marg g P a < 1 → marg g P a < marg g P' a) := by
  classical
  have huniv : (univ : Finset A) = {a, b} := by
    ext i; simpa using htwo i
  have hs2 : ∀ f : A → ℝ, ∑ i, f i = f a + f b := fun f => by rw [huniv, sum_pair hab]
  set p := marg g P with hpdef
  set p' := marg g P' with hp'def
  have hp : IsDist p := marg_dist hg hP.1
  have hp' : IsDist p' := marg_dist hg hP'.1
  have hpb : p b = 1 - p a := by have := hp.2; rw [hs2] at this; linarith
  have hp'b : p' b = 1 - p' a := by have := hp'.2; rw [hs2] at this; linarith
  have hXb : ∀ s, X lam v' s b = X lam v s b := fun s => by unfold X; rw [hb]
  have hXa : ∀ s, X lam v s a ≤ X lam v' s a := fun s =>
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (hle s) hlam.le)
  have hXa' : ∀ s, v a s < v' a s → X lam v s a < X lam v' s a := fun s h =>
    Real.exp_lt_exp.2 (div_lt_div_of_pos_right h hlam)
  have hD : ∀ (q : A → ℝ) (w : A → S → ℝ), (∀ s, X lam w s b = X lam v s b) → q b = 1 - q a →
      ∀ s, D lam w q s = q a * X lam w s a + (1 - q a) * X lam v s b := by
    intro q w hw hq s
    unfold D
    rw [hs2, hw, hq]
  have weak : p a ≤ p' a := by
    by_contra hcon
    push Not at hcon
    have h1 := marg_maximises hlam hg hP hp'
    have h2 := marg_maximises hlam hg hP' hp
    rw [← hpdef] at h1; rw [← hp'def] at h2
    -- log D'(p) - log D(p) > log D'(p') - log D(p') state by state, weighted
    have key : ∀ s, v a s ≤ v' a s →
        Real.log (D lam v' p' s) + Real.log (D lam v p s)
          ≤ Real.log (D lam v' p s) + Real.log (D lam v p' s) ∧
        (v a s < v' a s →
          Real.log (D lam v' p' s) + Real.log (D lam v p s)
            < Real.log (D lam v' p s) + Real.log (D lam v p' s)) := by
      intro s _
      have e1 := hD p v (fun _ => rfl) hpb s
      have e2 := hD p' v (fun _ => rfl) hp'b s
      have e3 := hD p v' hXb hpb s
      have e4 := hD p' v' hXb hp'b s
      have d1 := D_pos lam v hp s
      have d2 := D_pos lam v hp' s
      have d3 := D_pos lam v' hp s
      have d4 := D_pos lam v' hp' s
      have hdiff : D lam v' p s * D lam v p' s - D lam v' p' s * D lam v p s
          = (p a - p' a) * X lam v s b * (X lam v' s a - X lam v s a) := by
        rw [e1, e2, e3, e4]; ring
      have hc : 0 < (p a - p' a) * X lam v s b := mul_pos (by linarith) (X_pos ..)
      rw [← Real.log_mul d4.ne' d1.ne', ← Real.log_mul d3.ne' d2.ne']
      refine ⟨Real.log_le_log (mul_pos d4 d1) ?_, fun h => Real.log_lt_log (mul_pos d4 d1) ?_⟩
      · have := mul_nonneg hc.le (sub_nonneg.2 (hXa s))
        linarith
      · have := mul_pos hc (sub_pos.2 (hXa' s h))
        linarith
    have hsum : ∑ s, g s * (Real.log (D lam v' p' s) + Real.log (D lam v p s))
        < ∑ s, g s * (Real.log (D lam v' p s) + Real.log (D lam v p' s)) := by
      obtain ⟨t, ht, htv⟩ := hlt
      exact sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (key s (hle s)).1 (hg.1 s))
        ⟨t, mem_univ _, mul_lt_mul_of_pos_left ((key t (hle t)).2 htv) ht⟩
    simp only [mul_add, sum_add_distrib] at hsum
    unfold Fobj at h1 h2
    linarith
  refine ⟨weak, fun h0 h1 => lt_of_le_of_ne weak fun heq => ?_⟩
  have hpp : p' = p := by
    funext i
    rcases htwo i with rfl | rfl
    · exact heq.symm
    · rw [hp'b, hpb, heq]
  have f1 := normalization hlam hg hP (i := a) (by rwa [← hpdef])
  have f2 := normalization hlam hg hP' (i := a) (by rw [← hp'def, ← heq]; exact h0)
  rw [← hpdef] at f1; rw [← hp'def, hpp] at f2
  have key : ∀ s, X lam v s a / D lam v p s ≤ X lam v' s a / D lam v' p s ∧
      (v a s < v' a s → X lam v s a / D lam v p s < X lam v' s a / D lam v' p s) := by
    intro s
    have d1 := D_pos lam v hp s
    have d3 := D_pos lam v' hp s
    have hdiff : X lam v' s a * D lam v p s - X lam v s a * D lam v' p s
        = (1 - p a) * X lam v s b * (X lam v' s a - X lam v s a) := by
      rw [hD p v (fun _ => rfl) hpb s, hD p v' hXb hpb s]; ring
    have hc : 0 < (1 - p a) * X lam v s b := mul_pos (by linarith) (X_pos ..)
    refine ⟨?_, fun h => ?_⟩
    · rw [div_le_div_iff₀ d1 d3]
      have := mul_nonneg hc.le (sub_nonneg.2 (hXa s))
      linarith
    · rw [div_lt_div_iff₀ d1 d3]
      have := mul_pos hc (sub_pos.2 (hXa' s h))
      linarith
  obtain ⟨t, ht, htv⟩ := hlt
  have : ∑ s, g s * (X lam v s a / D lam v p s) < ∑ s, g s * (X lam v' s a / D lam v' p s) :=
    sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (key s).1 (hg.1 s))
      ⟨t, mem_univ _, mul_lt_mul_of_pos_left ((key t).2 htv) ht⟩
  linarith

/- REPAIR 2: the payoff of action i1 rises by the same c > 0 in all states. Any number of
actions, no uniqueness needed. -/
theorem repair_common_shift {lam : ℝ} (hlam : 0 < lam) {g : S → ℝ} (hg : IsPrior g)
    {v v' : A → S → ℝ} {i1 : A} {c : ℝ} (hc : 0 < c)
    (hother : ∀ i, i ≠ i1 → ∀ s, v' i s = v i s) (hshift : ∀ s, v' i1 s = v i1 s + c)
    {P P' : S → A → ℝ} (hP : IsSolution lam g v P) (hP' : IsSolution lam g v' P') :
    marg g P i1 ≤ marg g P' i1 ∧
      (0 < marg g P i1 → marg g P i1 < 1 → marg g P i1 < marg g P' i1) := by
  classical
  have hobj : ∀ Q : S → A → ℝ, objective lam g v' Q = objective lam g v Q + c * marg g Q i1 := by
    intro Q
    have e : ∀ s, g s * ∑ i, Q s i * v' i s = g s * ∑ i, Q s i * v i s + c * (g s * Q s i1) := by
      intro s
      have : ∀ i, Q s i * v' i s = Q s i * v i s + (if i = i1 then c * Q s i1 else 0) := by
        intro i
        by_cases hi : i = i1
        · subst hi; rw [hshift, ite_eq_left rfl]; ring
        · rw [hother i hi, ite_eq_right hi, add_zero]
      rw [sum_congr rfl fun i _ => this i, sum_add_distrib, sum_ite_eq' univ i1,
        ite_eq_left (mem_univ _)]
      ring
    unfold objective
    rw [sum_congr rfl fun s _ => e s, sum_add_distrib, ← mul_sum]
    unfold marg
    ring
  have h1 := hP'.2 P hP.1
  have h2 := hP.2 P' hP'.1
  rw [hobj, hobj] at h1
  have weak : marg g P i1 ≤ marg g P' i1 :=
    le_of_mul_le_mul_left (by linarith) hc
  refine ⟨weak, fun h0 hlt1 => lt_of_le_of_ne weak fun heq => ?_⟩
  have hPnew : IsSolution lam g v' P := by
    refine ⟨hP.1, fun Q hQ => (hP'.2 Q hQ).trans ?_⟩
    rw [hobj, hobj, ← heq]
    linarith
  set p := marg g P with hpdef
  have hp : IsDist p := marg_dist hg hP.1
  set k := Real.exp (c / lam) with hk
  have hk1 : 1 < k := Real.one_lt_exp_iff.2 (div_pos hc hlam)
  have hX : ∀ s, X lam v' s i1 = k * X lam v s i1 := by
    intro s
    unfold X
    rw [hk, ← Real.exp_add, hshift, add_div, add_comm]
  have hD : ∀ s, D lam v' p s = D lam v p s + (k - 1) * (p i1 * X lam v s i1) := by
    intro s
    have : ∀ i, p i * X lam v' s i
        = p i * X lam v s i + (if i = i1 then (k - 1) * (p i1 * X lam v s i1) else 0) := by
      intro i
      by_cases hi : i = i1
      · subst hi; rw [hX, ite_eq_left rfl]; ring
      · rw [ite_eq_right hi, add_zero]; unfold X; rw [hother i hi]
    unfold D
    rw [sum_congr rfl fun i _ => this i, sum_add_distrib, sum_ite_eq' univ i1,
      ite_eq_left (mem_univ _)]
  have f1 := normalization hlam hg hP (i := i1) h0
  have f2 := normalization hlam hg hPnew (i := i1) h0
  rw [← hpdef] at f1 f2
  have hge : ∀ s, p i1 * X lam v s i1 ≤ D lam v p s := fun s =>
    single_le_sum (f := fun i => p i * X lam v s i)
      (fun i _ => mul_nonneg (hp.1 i) (X_pos ..).le) (mem_univ i1)
  have hdiff : ∀ s, X lam v' s i1 * D lam v p s - X lam v s i1 * D lam v' p s
      = (k - 1) * X lam v s i1 * (D lam v p s - p i1 * X lam v s i1) := by
    intro s; rw [hX, hD]; ring
  have hcoef : ∀ s, 0 < (k - 1) * X lam v s i1 := fun s => mul_pos (by linarith) (X_pos ..)
  have hle : ∀ s ∈ (univ : Finset S),
      g s * (X lam v s i1 / D lam v p s) ≤ g s * (X lam v' s i1 / D lam v' p s) := by
    intro s _
    refine mul_le_mul_of_nonneg_left ?_ (hg.1 s)
    rw [div_le_div_iff₀ (D_pos lam v hp s) (D_pos lam v' hp s)]
    have := mul_nonneg (hcoef s).le (sub_nonneg.2 (hge s))
    have := hdiff s
    linarith
  have heq2 := (sum_eq_sum_iff_of_le hle).1 (by rw [f1, f2])
  have hall : ∀ s, g s * (X lam v s i1 / D lam v p s) = g s * (1 / p i1) := by
    intro s
    rcases (hg.1 s).lt_or_eq with hs | hs
    · have h3 := mul_left_cancel₀ hs.ne' (heq2 s (mem_univ _))
      rw [div_eq_div_iff (D_pos lam v hp s).ne' (D_pos lam v' hp s).ne'] at h3
      have h4 : (k - 1) * X lam v s i1 * (D lam v p s - p i1 * X lam v s i1) = 0 := by
        rw [← hdiff s]; linarith
      have h5 := (mul_eq_zero.1 h4).resolve_left (hcoef s).ne'
      have h6 : D lam v p s = p i1 * X lam v s i1 := sub_eq_zero.1 h5
      have h7 := (X_pos lam v s i1).ne'
      rw [h6]; congr 1; field_simp
    · simp [← hs]
  rw [sum_congr rfl fun s _ => hall s, ← sum_mul, hg.2, one_mul, div_eq_one_iff_eq h0.ne'] at f1
  linarith

end Theory

/-! ## Payoffs that are logarithms of positive numbers, lambda = 1 -/

section LogPayoffs

variable {S A : Type} [Fintype S] [Fintype A]

/- v_i(s) = ln a(s,i). Rows of the table a are states, columns are actions. -/
noncomputable def lv (a : S → A → ℝ) : A → S → ℝ := fun i s => Real.log (a s i)

lemma cert_log {g : S → ℝ} (hg : IsPrior g) (a : S → A → ℝ) (ha : ∀ s i, 0 < a s i)
    {p : A → ℝ} (hp : IsDist p)
    (hfoc : ∀ i, ∑ s, g s * (a s i / ∑ j, p j * a s j) = 1)
    (hind : ∀ c : A → ℝ, (∀ s, 0 < g s → ∑ i, c i * a s i = 0) → ∀ i, c i = 0) :
    UniqueSolution 1 g (lv a) (logit 1 (lv a) p) ∧ marg g (logit 1 (lv a) p) = p := by
  have hX : ∀ s i, X 1 (lv a) s i = a s i := fun s i => by
    unfold X lv; rw [div_one, Real.exp_log (ha s i)]
  refine certificate one_pos hg (lv a) hp (fun i => ?_) (fun c hc => hind c fun s hs => ?_)
  · simpa only [D, hX] using hfoc i
  · simpa only [hX] using hc s hs

end LogPayoffs

/-! ## Proposition 3: the example -/

noncomputable def g3 : Fin 3 → ℝ := ![9/19, 2/19, 8/19]

/- exp of the payoffs. -/
noncomputable def a0 : Fin 3 → Fin 3 → ℝ := ![![26, 1, 8], ![25, 19, 4], ![2, 17, 15]]
/- Action 1 raised in state 2 only, 25 to 105/4. -/
noncomputable def a1 : Fin 3 → Fin 3 → ℝ := ![![26, 1, 8], ![105/4, 19, 4], ![2, 17, 15]]
/- Action 1 raised in every state. -/
noncomputable def a2 : Fin 3 → Fin 3 → ℝ :=
  ![![26 * (10001/10000), 1, 8], ![105/4, 19, 4], ![2 * (10001/10000), 17, 15]]

noncomputable def p0 : Fin 3 → ℝ := ![1614401/3129585, 82633/1043195, 253457/625917]
noncomputable def p1 : Fin 3 → ℝ := ![39863084/77495015, 8940107/154990030, 13264751/30998006]
noncomputable def p2 : Fin 3 → ℝ :=
  ![3559380487889000/6918914539635917, 1999962471587272/34594572698179585,
    2113958255306759/4942081814025655]

lemma g3_prior : IsPrior g3 := by
  refine ⟨fun s => ?_, ?_⟩
  · fin_cases s <;> norm_num [g3]
  · norm_num [g3, Fin.sum_univ_three]

lemma g3_pos (s : Fin 3) : 0 < g3 s := by fin_cases s <;> norm_num [g3]

lemma sol0 : UniqueSolution 1 g3 (lv a0) (logit 1 (lv a0) p0) ∧
    marg g3 (logit 1 (lv a0) p0) = p0 := by
  refine cert_log g3_prior a0 (fun s i => ?_) ⟨fun i => ?_, ?_⟩ (fun i => ?_) (fun c hc => ?_)
  · fin_cases s <;> fin_cases i <;> norm_num [a0]
  · fin_cases i <;> norm_num [p0]
  · norm_num [p0, Fin.sum_univ_three]
  · fin_cases i <;> norm_num [g3, a0, p0, Fin.sum_univ_three]
  · have h0 := hc 0 (g3_pos 0)
    have h1 := hc 1 (g3_pos 1)
    have h2 := hc 2 (g3_pos 2)
    simp [a0, Fin.sum_univ_three] at h0 h1 h2
    have c0 : c 0 = 0 := by
      linear_combination (217/8371 : ℝ) * h0 + (11/761 : ℝ) * h1 + (-148/8371 : ℝ) * h2
    have c1 : c 1 = 0 := by linarith
    have c2 : c 2 = 0 := by linarith
    intro i; fin_cases i <;> assumption

lemma sol1 : UniqueSolution 1 g3 (lv a1) (logit 1 (lv a1) p1) ∧
    marg g3 (logit 1 (lv a1) p1) = p1 := by
  refine cert_log g3_prior a1 (fun s i => ?_) ⟨fun i => ?_, ?_⟩ (fun i => ?_) (fun c hc => ?_)
  · fin_cases s <;> fin_cases i <;> norm_num [a1]
  · fin_cases i <;> norm_num [p1]
  · norm_num [p1, Fin.sum_univ_three]
  · fin_cases i <;> norm_num [g3, a1, p1, Fin.sum_univ_three]
  · have h0 := hc 0 (g3_pos 0)
    have h1 := hc 1 (g3_pos 1)
    have h2 := hc 2 (g3_pos 2)
    simp [a1, Fin.sum_univ_three] at h0 h1 h2
    have c0 : c 0 = 0 := by
      linear_combination (868/34089 : ℝ) * h0 + (44/3099 : ℝ) * h1 + (-592/34089 : ℝ) * h2
    have c1 : c 1 = 0 := by linarith
    have c2 : c 2 = 0 := by linarith
    intro i; fin_cases i <;> assumption

lemma sol2 : UniqueSolution 1 g3 (lv a2) (logit 1 (lv a2) p2) ∧
    marg g3 (logit 1 (lv a2) p2) = p2 := by
  refine cert_log g3_prior a2 (fun s i => ?_) ⟨fun i => ?_, ?_⟩ (fun i => ?_) (fun c hc => ?_)
  · fin_cases s <;> fin_cases i <;> norm_num [a2]
  · fin_cases i <;> norm_num [p2]
  · norm_num [p2, Fin.sum_univ_three]
  · fin_cases i <;> norm_num [g3, a2, p2, Fin.sum_univ_three]
  · have h0 := hc 0 (g3_pos 0)
    have h1 := hc 1 (g3_pos 1)
    have h2 := hc 2 (g3_pos 2)
    simp [a2, Fin.sum_univ_three] at h0 h1 h2
    have c0 : c 0 = 0 := by
      linear_combination (1085000/42613923 : ℝ) * h0 + (55000/3873993 : ℝ) * h1 + (-740000/42613923 : ℝ) * h2
    have c1 : c 1 = 0 := by linarith
    have c2 : c 2 = 0 := by linarith
    intro i; fin_cases i <;> assumption

/- Distinct states have distinct payoff vectors, so a state is a payoff vector v as in the
paper, before and after, and v to v̂ is one to one. -/
lemma injective_of_col (a : Fin 3 → Fin 3 → ℝ) (ha : ∀ s i, 0 < a s i)
    (h01 : a 0 2 ≠ a 1 2) (h02 : a 0 2 ≠ a 2 2) (h12 : a 1 2 ≠ a 2 2) :
    Function.Injective (fun s => fun i => lv a i s) := by
  intro s t h
  have h2 : a s 2 = a t 2 := Real.log_injOn_pos (ha s 2) (ha t 2) (congrFun h 2)
  fin_cases s <;> fin_cases t <;> first
    | rfl
    | exact absurd h2 h01
    | exact absurd h2.symm h01
    | exact absurd h2 h02
    | exact absurd h2.symm h02
    | exact absurd h2 h12
    | exact absurd h2.symm h12

lemma states_distinct :
    Function.Injective (fun s => fun i => lv a0 i s) ∧
    Function.Injective (fun s => fun i => lv a1 i s) ∧
    Function.Injective (fun s => fun i => lv a2 i s) := by
  refine ⟨injective_of_col a0 (fun s i => ?_) ?_ ?_ ?_,
    injective_of_col a1 (fun s i => ?_) ?_ ?_ ?_, injective_of_col a2 (fun s i => ?_) ?_ ?_ ?_⟩
  all_goals first
    | (fin_cases s <;> fin_cases i <;> norm_num [a0, a1, a2])
    | norm_num [a0, a1, a2]

lemma others_unchanged (a b : Fin 3 → Fin 3 → ℝ) (h : ∀ s i, i ≠ 0 → b s i = a s i) :
    ∀ i : Fin 3, i ≠ 0 → ∀ s, lv b i s = lv a i s := fun i hi s => by
  unfold lv; rw [h s i hi]

/- p.15 adds "and therefore a higher probability in all states of the world". In the example the
conditional probability of action 1 falls in the first state. -/
theorem proposition3_conditional_falls :
    logit 1 (lv a1) p1 0 0 < logit 1 (lv a0) p0 0 0 := by
  have h : ∀ (a : Fin 3 → Fin 3 → ℝ), (∀ i, 0 < a 0 i) → ∀ i, X 1 (lv a) 0 i = a 0 i :=
    fun a ha i => by unfold X lv; rw [div_one, Real.exp_log (ha i)]
  have h0 := h a0 (fun i => by fin_cases i <;> norm_num [a0])
  have h1 := h a1 (fun i => by fin_cases i <;> norm_num [a1])
  simp only [logit, D, Fin.sum_univ_three, h0, h1]
  norm_num [a0, a1, p0, p1]

/- (1) The example: only action 1, only in state 2, is raised. Both solutions are unique and
interior, and the unconditional probability of action 1 falls by exactly
743410465/510583655829. -/
theorem proposition3_example :
    IsPrior g3 ∧ (∀ s, 0 < g3 s) ∧
    (∀ i, i ≠ 0 → ∀ s, lv a1 i s = lv a0 i s) ∧
    (∀ s, lv a0 0 s ≤ lv a1 0 s) ∧ lv a0 0 1 < lv a1 0 1 ∧
    UniqueSolution 1 g3 (lv a0) (logit 1 (lv a0) p0) ∧
    UniqueSolution 1 g3 (lv a1) (logit 1 (lv a1) p1) ∧
    marg g3 (logit 1 (lv a0) p0) = p0 ∧ marg g3 (logit 1 (lv a1) p1) = p1 ∧
    (∀ i, 0 < p0 i ∧ p0 i < 1) ∧ (∀ i, 0 < p1 i ∧ p1 i < 1) ∧
    p1 0 - p0 0 = -(743410465/510583655829) := by
  have hstr : lv a0 0 1 < lv a1 0 1 :=
    Real.log_lt_log (by norm_num [a0]) (by norm_num [a0, a1])
  refine ⟨g3_prior, g3_pos, others_unchanged a0 a1 (fun s i hi => ?_), fun s => ?_, hstr,
    sol0.1, sol1.1, sol0.2, sol1.2, fun i => ?_, fun i => ?_, ?_⟩
  · fin_cases s <;> fin_cases i <;> first
      | exact absurd rfl hi
      | simp [a0, a1]
  · refine Real.log_le_log ?_ ?_ <;> fin_cases s <;> norm_num [a0, a1]
  · fin_cases i <;> norm_num [p0]
  · fin_cases i <;> norm_num [p1]
  · norm_num [p0, p1]

/- (2) Action 1 strictly higher in every state. -/
theorem proposition3_every_state_example :
    (∀ i, i ≠ 0 → ∀ s, lv a2 i s = lv a0 i s) ∧
    (∀ s, lv a0 0 s < lv a2 0 s) ∧
    UniqueSolution 1 g3 (lv a0) (logit 1 (lv a0) p0) ∧
    UniqueSolution 1 g3 (lv a2) (logit 1 (lv a2) p2) ∧
    marg g3 (logit 1 (lv a0) p0) = p0 ∧ marg g3 (logit 1 (lv a2) p2) = p2 ∧
    (∀ i, 0 < p2 i ∧ p2 i < 1) ∧
    p2 0 - p0 0 = -(11555762026758037/8198913729468561645) := by
  refine ⟨others_unchanged a0 a2 (fun s i hi => ?_), fun s => ?_, sol0.1, sol2.1, sol0.2, sol2.2,
    fun i => ?_, ?_⟩
  · fin_cases s <;> fin_cases i <;> first
      | exact absurd rfl hi
      | simp [a0, a2]
  · refine Real.log_lt_log ?_ ?_ <;> fin_cases s <;> norm_num [a0, a2]
  · fin_cases i <;> norm_num [p2]
  · norm_num [p0, p2]

theorem proposition3_every_state_false : ¬ Proposition3EveryState := by
  intro H
  obtain ⟨hother, hstr, u0, u2, m0, m2, -, hfall⟩ := proposition3_every_state_example
  have h := H (Fin 3) (Fin 3) 1 g3 (lv a0) (lv a2) 0 one_pos g3_prior hother hstr _ _ u0 u2
  rw [m0, m2] at h
  linarith

theorem proposition3_false : ¬ Proposition3 := by
  intro H
  obtain ⟨hg, hpos, hother, hle, hstr, u0, u1, m0, m1, -, -, hfall⟩ := proposition3_example
  have h := (H (Fin 3) (Fin 3) 1 g3 (lv a0) (lv a1) 0 one_pos hg hother hle
    ⟨1, hpos 1, hstr⟩ _ _ u0 u1).1
  rw [m0, m1] at h
  linarith

/-! ## Proposition 5: the example

e^H = 28, e^L = 12, e^{v_3} = 20 in the first four. -/

noncomputable def a5 : Fin 6 → Fin 3 → ℝ :=
  ![![28, 12, 20], ![12, 28, 20], ![12, 12, 20], ![28, 28, 20], ![13, 21, 7], ![10, 1, 19]]

noncomputable def gOld : Fin 6 → ℝ :=
  ![91756/872875, 52047/6983000, 0, 0, 1467477/2793200, 202257/558640]

noncomputable def Pm : ℝ := 26733/4469120

noncomputable def gNew : Fin 6 → ℝ :=
  ![91756/872875 - 26733/4469120, 52047/6983000 - 26733/4469120, 26733/4469120, 26733/4469120,
    1467477/2793200, 202257/558640]

noncomputable def q0 : Fin 3 → ℝ := ![3/4, 1/20, 1/5]
noncomputable def q1 : Fin 3 → ℝ := ![4/5, 1/40, 7/40]

lemma a5_pos (s : Fin 6) (i : Fin 3) : 0 < a5 s i := by
  fin_cases s <;> fin_cases i <;> simp [a5]

lemma a5_states_distinct : Function.Injective (fun s => fun i => lv a5 i s) := by
  intro s t h
  have e : ∀ i, a5 s i = a5 t i := fun i =>
    Real.log_injOn_pos (a5_pos s i) (a5_pos t i) (congrFun h i)
  have e0 := e 0
  have e1 := e 1
  fin_cases s <;> fin_cases t <;> first
    | rfl
    | (exfalso; revert e0 e1; norm_num [a5])

lemma a5_indep (c : Fin 3 → ℝ) (g : Fin 6 → ℝ) (h0 : 0 < g 0) (h1 : 0 < g 1) (h4 : 0 < g 4)
    (hc : ∀ s, 0 < g s → ∑ i, c i * a5 s i = 0) : ∀ i, c i = 0 := by
  have e0 := hc 0 h0
  have e1 := hc 1 h1
  have e4 := hc 4 h4
  simp [a5, Fin.sum_univ_three] at e0 e1 e4
  have c0 : c 0 = 0 := by
    linear_combination (7/200 : ℝ) * e0 + (-21/400 : ℝ) * e1 + (1/20 : ℝ) * e4
  have c1 : c 1 = 0 := by linarith
  have c2 : c 2 = 0 := by linarith
  intro i; fin_cases i <;> assumption

lemma gOld_prior : IsPrior gOld := by
  refine ⟨fun s => ?_, ?_⟩
  · fin_cases s <;> norm_num [gOld]
  · norm_num [gOld, Fin.sum_univ_six]

lemma gNew_prior : IsPrior gNew := by
  refine ⟨fun s => ?_, ?_⟩
  · fin_cases s <;> norm_num [gNew]
  · norm_num [gNew, Fin.sum_univ_six]

lemma sol5old : UniqueSolution 1 gOld (lv a5) (logit 1 (lv a5) q0) ∧
    marg gOld (logit 1 (lv a5) q0) = q0 := by
  refine cert_log gOld_prior a5 a5_pos ⟨fun i => ?_, ?_⟩ (fun i => ?_) (fun c hc => ?_)
  · fin_cases i <;> norm_num [q0]
  · norm_num [q0, Fin.sum_univ_three]
  · fin_cases i <;> norm_num [gOld, a5, q0, Fin.sum_univ_three, Fin.sum_univ_six]
  · exact a5_indep c gOld (by norm_num [gOld]) (by norm_num [gOld]) (by norm_num [gOld]) hc

lemma sol5new : UniqueSolution 1 gNew (lv a5) (logit 1 (lv a5) q1) ∧
    marg gNew (logit 1 (lv a5) q1) = q1 := by
  refine cert_log gNew_prior a5 a5_pos ⟨fun i => ?_, ?_⟩ (fun i => ?_) (fun c hc => ?_)
  · fin_cases i <;> norm_num [q1]
  · norm_num [q1, Fin.sum_univ_three]
  · fin_cases i <;> norm_num [gNew, a5, q1, Fin.sum_univ_three, Fin.sum_univ_six]
  · exact a5_indep c gNew (by norm_num [gNew]) (by norm_num [gNew]) (by norm_num [gNew]) hc

/- (3) Mass Pm moves from states 1 and 2 to states 3 and 4. Both solutions are unique and
interior and P_1 + P_2 rises from 4/5 to 33/40. -/
theorem proposition5_example :
    IsPrior gOld ∧ IsPrior gNew ∧ 0 < Pm ∧ Pm ≤ gOld 0 ∧ Pm ≤ gOld 1 ∧
    (∀ s, gNew s = gOld s - (if s = 0 ∨ s = 1 then Pm else 0)
        + (if s = 2 ∨ s = 3 then Pm else 0)) ∧
    UniqueSolution 1 gOld (lv a5) (logit 1 (lv a5) q0) ∧
    UniqueSolution 1 gNew (lv a5) (logit 1 (lv a5) q1) ∧
    marg gOld (logit 1 (lv a5) q0) = q0 ∧ marg gNew (logit 1 (lv a5) q1) = q1 ∧
    (∀ i, 0 < q0 i ∧ q0 i < 1) ∧ (∀ i, 0 < q1 i ∧ q1 i < 1) ∧
    q0 0 + q0 1 = 4/5 ∧ q1 0 + q1 1 = 33/40 := by
  refine ⟨gOld_prior, gNew_prior, by norm_num [Pm], by norm_num [Pm, gOld],
    by norm_num [Pm, gOld], fun s => ?_, sol5old.1, sol5new.1, sol5old.2, sol5new.2,
    fun i => ?_, fun i => ?_, by norm_num [q0], by norm_num [q1]⟩
  · fin_cases s <;> simp [gNew, gOld, Pm, Fin.ext_iff]
  · fin_cases i <;> norm_num [q0]
  · fin_cases i <;> norm_num [q1]

theorem proposition5_false : ¬ Proposition5 := by
  intro H
  obtain ⟨hg, -, hm, hm1, hm2, hg', u0, u1, m0, m1, -, -, s0, s1⟩ := proposition5_example
  have h := H (Fin 6) (Fin 3) 1 gOld (lv a5) 0 1 0 1 2 3 (Real.log 28) (Real.log 12) Pm one_pos hg
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Real.log_lt_log (by norm_num) (by norm_num))
    (by simp [lv, a5]) (by simp [lv, a5]) (by simp [lv, a5]) (by simp [lv, a5])
    (by simp [lv, a5]) (by simp [lv, a5]) (by simp [lv, a5]) (by simp [lv, a5])
    (fun i h0 h1 => by
      fin_cases i
      · exact absurd rfl h0
      · exact absurd rfl h1
      · simp [lv, a5])
    (by norm_num [gOld]) (by norm_num [gOld]) hm hm1 hm2 gNew hg' _ _ u0 u1
  rw [m0, m1] at h
  linarith

/-! ### The same failure with all six states of positive probability before the move

In the example above, states 3 and 4 have prior probability zero before. Same payoffs and the same
two solutions; states 3 and 4 start with probability 1/1000. -/

noncomputable def hOld : Fin 6 → ℝ :=
  ![3146286892/30048721875, 261058577/36726215625, 1/1000, 1/1000,
    3426354567/6529105000, 38226235451/105771501000]

noncomputable def Pm' : ℝ := 1674753709/282057336000

noncomputable def hNew : Fin 6 → ℝ :=
  ![3146286892/30048721875 - 1674753709/282057336000,
    261058577/36726215625 - 1674753709/282057336000,
    1/1000 + 1674753709/282057336000, 1/1000 + 1674753709/282057336000,
    3426354567/6529105000, 38226235451/105771501000]

lemma hOld_prior : IsPrior hOld := by
  refine ⟨fun s => ?_, ?_⟩
  · fin_cases s <;> norm_num [hOld]
  · norm_num [hOld, Fin.sum_univ_six]

lemma hNew_prior : IsPrior hNew := by
  refine ⟨fun s => ?_, ?_⟩
  · fin_cases s <;> norm_num [hNew]
  · norm_num [hNew, Fin.sum_univ_six]

theorem proposition5_full_support_example :
    IsPrior hOld ∧ IsPrior hNew ∧ (∀ s, 0 < hOld s) ∧ (∀ s, 0 < hNew s) ∧
    0 < Pm' ∧ Pm' ≤ hOld 0 ∧ Pm' ≤ hOld 1 ∧
    (∀ s, hNew s = hOld s - (if s = 0 ∨ s = 1 then Pm' else 0)
        + (if s = 2 ∨ s = 3 then Pm' else 0)) ∧
    UniqueSolution 1 hOld (lv a5) (logit 1 (lv a5) q0) ∧
    UniqueSolution 1 hNew (lv a5) (logit 1 (lv a5) q1) ∧
    marg hOld (logit 1 (lv a5) q0) = q0 ∧ marg hNew (logit 1 (lv a5) q1) = q1 := by
  have o : UniqueSolution 1 hOld (lv a5) (logit 1 (lv a5) q0) ∧
      marg hOld (logit 1 (lv a5) q0) = q0 := by
    refine cert_log hOld_prior a5 a5_pos ⟨fun i => ?_, ?_⟩ (fun i => ?_) (fun c hc => ?_)
    · fin_cases i <;> norm_num [q0]
    · norm_num [q0, Fin.sum_univ_three]
    · fin_cases i <;> norm_num [hOld, a5, q0, Fin.sum_univ_three, Fin.sum_univ_six]
    · exact a5_indep c hOld (by norm_num [hOld]) (by norm_num [hOld]) (by norm_num [hOld]) hc
  have n : UniqueSolution 1 hNew (lv a5) (logit 1 (lv a5) q1) ∧
      marg hNew (logit 1 (lv a5) q1) = q1 := by
    refine cert_log hNew_prior a5 a5_pos ⟨fun i => ?_, ?_⟩ (fun i => ?_) (fun c hc => ?_)
    · fin_cases i <;> norm_num [q1]
    · norm_num [q1, Fin.sum_univ_three]
    · fin_cases i <;> norm_num [hNew, a5, q1, Fin.sum_univ_three, Fin.sum_univ_six]
    · exact a5_indep c hNew (by norm_num [hNew]) (by norm_num [hNew]) (by norm_num [hNew]) hc
  refine ⟨hOld_prior, hNew_prior, fun s => ?_, fun s => ?_, by norm_num [Pm'],
    by norm_num [Pm', hOld], by norm_num [Pm', hOld], fun s => ?_, o.1, n.1, o.2, n.2⟩
  · fin_cases s <;> norm_num [hOld]
  · fin_cases s <;> norm_num [hNew]
  · fin_cases s <;> simp [hNew, hOld, Pm', Fin.ext_iff]

end MM35

#print axioms MM35.proposition3_false
#print axioms MM35.proposition3_example
#print axioms MM35.proposition3_every_state_false
#print axioms MM35.proposition3_every_state_example
#print axioms MM35.proposition5_false
#print axioms MM35.proposition5_example
#print axioms MM35.proposition5_full_support_example
#print axioms MM35.repair_two_actions
#print axioms MM35.repair_common_shift
#print axioms MM35.certificate
#print axioms MM35.proposition3_conditional_falls
#print axioms MM35.states_distinct
#print axioms MM35.a5_states_distinct
