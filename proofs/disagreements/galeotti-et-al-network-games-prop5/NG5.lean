import Mathlib

/-!
Galeotti, Goyal, Jackson, Vega-Redondo, Yariv, "Network Games", Review of Economic Studies 77
(2010), 218-244. Statement concerned: Proposition 5, second sentence. Page numbers in the comments
below are those of the authors' copy "This version: January 2009".

The second sentence does not hold as stated: in a binary network game of substitutes where the
neighbors of a player share one common degree, the probability that a neighbor of the threshold
type chooses 1 rises from 10/19 to 13/20 under a dominance shift. The file also shows that the
sentence holds under independent neighbor degrees, taking t' <= t as given.
-/

set_option autoImplicit false

namespace NG5

open Finset

/-! ## The paper's definitions, pp.12-19, 24 -/

/- pp.15-16: "let the degrees of the neighbors of a player i of degree ki be denoted by k_N(i),
which is a vector of dimension ki. The information a player i of degree ki has ... is captured by
a distribution P(k_N(i) | ki) ... anonymous conditional distributions". Degrees are 0, ..., n-1.
w k d is the probability that the neighbors of a degree-k player have degrees d. -/
structure Beliefs (n : ℕ) where
  w : (k : Fin n) → (Fin k → Fin n) → ℝ
  nonneg : ∀ (k : Fin n) (d : Fin k → Fin n), 0 ≤ w k d
  sum_one : ∀ k : Fin n, ∑ d : Fin k → Fin n, w k d = 1
  anon : ∀ (k : Fin n) (d : Fin k → Fin n) (π : Equiv.Perm (Fin k)), w k (d ∘ π) = w k d

variable {n : ℕ}

/- Equation (5), p.16: expectation under P(·|k). -/
def E (P : Beliefs n) (k : Fin n) (f : (Fin k → Fin n) → ℝ) : ℝ := ∑ d, P.w k d * f d

/- p.16: "P exhibits positive neighbor affiliation if, for all k' > k, and any non-decreasing
f : {0,...,n-1}^k → R, E_P(·|k')[f] ≥ E_P(·|k)[f]. Analogously, P exhibits negative neighbor
affiliation if the reverse inequality holds". f is applied to the first k of the k' neighbors
(p.16: it "fixes some subset m ≤ ki of i's neighbors"; by anonymity the choice does not matter). -/
def NegAffiliation (P : Beliefs n) : Prop :=
  ∀ k k' : Fin n, ∀ h : k < k', ∀ f : (Fin k → Fin n) → ℝ, Monotone f →
    E P k' (fun d => f (d ∘ Fin.castLE h.le)) ≤ E P k f

/- p.17: "we say that P' dominates P if for all k, and any non-decreasing f : {0,...,n-1}^k → R
E_P'(·|k)[f] ≥ E_P(·|k)[f]." Proposition 5 uses it with the names exchanged, as written here. -/
def Dominates (P P' : Beliefs n) : Prop :=
  ∀ k : Fin n, ∀ f : (Fin k → Fin n) → ℝ, Monotone f → E P' k f ≤ E P k f

/- pp.12-13: X = {0,1} (false, true); v_k(x_i, x) depends on x "in an anonymous way". -/
abbrev Payoffs := (k : ℕ) → Bool → (Fin k → Bool) → ℝ

def Anonymous (v : Payoffs) : Prop := ∀ k a x (π : Equiv.Perm (Fin k)), v k a (x ∘ π) = v k a x

/- p.13: "strategic substitutes if it has decreasing differences: for all k, xi > xi', and x ≥ x':
v_k(xi,x) - v_k(xi',x) ≤ v_k(xi,x') - v_k(xi',x'). These notions are said to apply strictly if the
payoff inequalities are strict whenever x ≠ x'." With X = {0,1}, xi = 1 and xi' = 0. -/
def StrictSubstitutes (v : Payoffs) : Prop :=
  ∀ k (x x' : Fin k → Bool), x' ≤ x →
    v k true x - v k false x ≤ v k true x' - v k false x' ∧
    (x ≠ x' → v k true x - v k false x < v k true x' - v k false x')

/- p.14: "Property A v_{k+1}(xi; (x;0)) = v_k(xi; x)". -/
def PropertyA (v : Payoffs) : Prop := ∀ k a x, v (k + 1) a (Fin.snoc x false) = v k a x

/- p.24: "payoffs are of strict strategic substitutes and satisfy Property A and where P exhibits
negative neighbor affiliation as binary network games of substitutes". -/
structure BinaryGameOfSubstitutes (v : Payoffs) (P : Beliefs n) : Prop where
  anon : Anonymous v
  subst : StrictSubstitutes v
  propA : PropertyA v
  affil : NegAffiliation P

/- p.18: a symmetric strategy; σ k is the probability that a degree-k player chooses 1. The
probability of the neighbor profile y when the neighbors' degrees are d: independent mixing. -/
def mix (σ : Fin n → ℝ) {k : ℕ} (d : Fin k → Fin n) (y : Fin k → Bool) : ℝ :=
  ∏ j, if y j then σ (d j) else 1 - σ (d j)

/- Equation (7), p.18: expected payoff of action a for degree k. -/
def U (v : Payoffs) (P : Beliefs n) (σ : Fin n → ℝ) (k : Fin n) (a : Bool) : ℝ :=
  ∑ d, P.w k d * ∑ y, mix σ d y * v k a y

/- Condition (8), p.18: every action in the support of σ(k) is a best response. Required for every
degree k in {0, ..., n-1}. -/
structure Equilibrium (v : Payoffs) (P : Beliefs n) (σ : Fin n → ℝ) : Prop where
  prob : ∀ k, σ k ∈ Set.Icc (0 : ℝ) 1
  one : ∀ k, 0 < σ k → U v P σ k false ≤ U v P σ k true
  zero : ∀ k, σ k < 1 → U v P σ k true ≤ U v P σ k false

/- p.19: σ is non-increasing if σ(k) first-order stochastically dominates σ(k') for k' > k: with two
actions, the probability of 1 is non-increasing. -/
def NonIncreasing (σ : Fin n → ℝ) : Prop := Antitone σ

/- Proposition 4, p.24: the threshold t: σ(1|k) = 1 for k < t, 0 for k > t, and σ(1|t) ∈ (0,1]. -/
structure IsThreshold (σ : Fin n → ℝ) (t : Fin n) : Prop where
  below : ∀ k < t, σ k = 1
  above : ∀ k, t < k → σ k = 0
  at_pos : 0 < σ t
  at_le : σ t ≤ 1

/- The probability that neighbor j of a degree-k player chooses 1. -/
def neighborProb (P : Beliefs n) (σ : Fin n → ℝ) (k : Fin n) (j : Fin k) : ℝ :=
  E P k (fun d => σ (d j))

/- Proposition 5, second sentence, p.25: "for the threshold degree type t the probability that a
neighbor chooses 1 is lower under P". t is the threshold under P; P dominates P'. "Lower" is
written as ≤, so that the negation is the stronger statement. -/
def Prop5SecondSentence : Prop :=
  ∀ (n : ℕ) (v : Payoffs) (P P' : Beliefs n),
    BinaryGameOfSubstitutes v P → BinaryGameOfSubstitutes v P' → Dominates P P' →
    ∀ σ σ', Equilibrium v P σ → NonIncreasing σ → Equilibrium v P' σ' → NonIncreasing σ' →
    ∀ t t', IsThreshold σ t → IsThreshold σ' t' →
    ∀ j : Fin t, neighborProb P σ t j ≤ neighborProb P' σ' t j

lemma threshold_unique {σ : Fin n → ℝ} {t u : Fin n} (ht : IsThreshold σ t)
    (hu : IsThreshold σ u) : t = u := by
  rcases lt_trichotomy t u with h | h | h
  · exact absurd (ht.above u h) hu.at_pos.ne'
  · exact h
  · exact absurd (hu.above t h) ht.at_pos.ne'

/-! ## The binomial expectation -/

/-- H k g a = E g(Bin(k,a)). -/
def H : ℕ → (ℕ → ℝ) → ℝ → ℝ
  | 0, g, _ => g 0
  | k + 1, g, a => (1 - a) * H k g a + a * H k (fun m => g (m + 1)) a

def count {k : ℕ} (y : Fin k → Bool) : ℕ := ∑ j, if y j then 1 else 0

lemma sum_mix_count (a : ℝ) : ∀ (k : ℕ) (g : ℕ → ℝ),
    ∑ y : Fin k → Bool, (∏ j, if y j then a else 1 - a) * g (count y) = H k g a := by
  intro k
  induction k with
  | zero => intro g; simp [H, count]
  | succ k ih =>
    intro g
    have cons : ∀ (b : Bool) (z : Fin k → Bool),
        (∏ j, if (Fin.cons b z : Fin (k+1) → Bool) j then a else 1 - a) *
          g (count (Fin.cons b z : Fin (k+1) → Bool)) =
        (if b then a else 1 - a) *
          ((∏ j, if z j then a else 1 - a) * g ((if b then 1 else 0) + count z)) := by
      intro b z
      simp only [count, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
    have split : ∀ F : (Fin (k+1) → Bool) → ℝ, ∑ y, F y = ∑ b, ∑ z, F (Fin.cons b z) := fun F => by
      rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Bool)).sum_comp F, Fintype.sum_prod_type]; rfl
    rw [split, Fintype.sum_bool]
    simp only [cons, ← mul_sum]
    simp only [ite_true, Bool.false_eq_true, ite_false, zero_add, add_comm 1]
    rw [ih g, ih (fun m => g (m + 1)), H]
    ring

lemma H_at_zero (k : ℕ) (g : ℕ → ℝ) : H k g 0 = g 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [H, ih]

lemma H_at_one (k : ℕ) (g : ℕ → ℝ) : H k g 1 = g k := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih => simp [H, ih]

lemma H_le {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (k : ℕ) {f g : ℕ → ℝ} (h : ∀ m, f m ≤ g m) :
    H k f a ≤ H k g a := by
  induction k generalizing f g with
  | zero => exact h 0
  | succ k ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (ih h) (sub_nonneg.2 ha.2))
      (mul_le_mul_of_nonneg_left (ih fun m => h (m+1)) ha.1)

lemma H_lt {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (k : ℕ) {f g : ℕ → ℝ} (h : ∀ m, f m < g m) :
    H k f a < H k g a := by
  induction k generalizing f g with
  | zero => exact h 0
  | succ k ih =>
    have A := ih h
    have B := ih (f := fun m => f (m+1)) (g := fun m => g (m+1)) fun m => h (m+1)
    simp only [H]
    rcases ha.2.lt_or_eq with h1 | h1
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left A (sub_pos.2 h1))
        (mul_le_mul_of_nonneg_left B.le ha.1)
    · subst h1; simpa using B

lemma H_succ_le {g : ℕ → ℝ} (hg : StrictAnti g) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    H (k+1) g a ≤ H k g a := by
  have := H_le ha k (f := fun m => g (m+1)) (g := g) fun m => (hg (Nat.lt_succ_self m)).le
  have := mul_le_mul_of_nonneg_left this ha.1
  simp only [H]; linarith

lemma H_succ_lt {g : ℕ → ℝ} (hg : StrictAnti g) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (h0 : 0 < a)
    (k : ℕ) : H (k+1) g a < H k g a := by
  have := H_lt ha k (f := fun m => g (m+1)) (g := g) fun m => hg (Nat.lt_succ_self m)
  have := mul_lt_mul_of_pos_left this h0
  simp only [H]; linarith

lemma H_antitone_k {g : ℕ → ℝ} (hg : StrictAnti g) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    Antitone (fun k => H k g a) :=
  antitone_nat_of_succ_le fun k => H_succ_le hg ha k

lemma H_antitone_a (k : ℕ) {g : ℕ → ℝ} (hg : StrictAnti g) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) : H k g b ≤ H k g a := by
  induction k generalizing g with
  | zero => exact le_rfl
  | succ k ih =>
    have hg' : StrictAnti (fun m => g (m+1)) := fun x y h => hg (Nat.succ_lt_succ h)
    have A := ih hg
    have B := ih hg'
    have C := H_le (a := a) ⟨ha, hab.trans hb⟩ k (f := fun m => g (m+1)) (g := g)
      fun m => (hg (Nat.lt_succ_self m)).le
    simp only [H]
    nlinarith [mul_le_mul_of_nonneg_left A (sub_nonneg.2 hb),
      mul_le_mul_of_nonneg_left B (ha.trans hab),
      mul_le_mul_of_nonneg_left C (sub_nonneg.2 hab)]

lemma H_strictAnti_a (k : ℕ) {g : ℕ → ℝ} (hg : StrictAnti g) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) : H (k+1) g b < H (k+1) g a := by
  have hg' : StrictAnti (fun m => g (m+1)) := fun x y h => hg (Nat.succ_lt_succ h)
  have A := H_antitone_a k hg ha hab.le hb
  have B := H_antitone_a k hg' ha hab.le hb
  have C := H_lt (a := a) ⟨ha, hab.le.trans hb⟩ k (f := fun m => g (m+1)) (g := g)
    fun m => hg (Nat.lt_succ_self m)
  simp only [H]
  nlinarith [mul_le_mul_of_nonneg_left A (sub_nonneg.2 hb),
    mul_le_mul_of_nonneg_left B (ha.trans hab.le),
    mul_lt_mul_of_pos_left C (sub_pos.2 hab)]

/-! ## Payoffs of a binary game depend only on the number of neighbors choosing 1 -/

def gain (v : Payoffs) (k : ℕ) (y : Fin k → Bool) : ℝ := v k true y - v k false y

def gOf (v : Payoffs) (m : ℕ) : ℝ := gain v m (fun _ => true)

lemma count_comp {k : ℕ} (y : Fin k → Bool) (π : Equiv.Perm (Fin k)) : count (y ∘ π) = count y :=
  Equiv.sum_comp π (fun j => if y j then 1 else 0)

lemma count_snoc {k : ℕ} (y : Fin k → Bool) (b : Bool) :
    count (Fin.snoc y b : Fin (k+1) → Bool) = count y + (if b then 1 else 0) := by
  unfold count
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

lemma gain_eq_gOf {v : Payoffs} (hA : Anonymous v) (hP : PropertyA v) :
    ∀ k (y : Fin k → Bool), gain v k y = gOf v (count y) := by
  intro k
  induction k with
  | zero =>
    intro y
    have : y = fun _ => true := funext fun j => j.elim0
    rw [this]; rfl
  | succ k ih =>
    intro y
    by_cases h : ∀ j, y j = true
    · have e : y = fun _ => true := funext h
      have c : count y = k + 1 := by simp [e, count]
      rw [c, e]; rfl
    · push Not at h
      obtain ⟨j, hj⟩ := h
      set π := Equiv.swap j (Fin.last k)
      have hlast : (y ∘ π) (Fin.last k) = false := by
        simpa [π, Equiv.swap_apply_right] using hj
      have hs : y ∘ π = Fin.snoc (Fin.init (y ∘ π)) false := by
        conv_lhs => rw [← Fin.snoc_init_self (y ∘ π), hlast]
      have h1 : gain v (k+1) (y ∘ π) = gain v (k+1) y := by
        simp only [gain, hA (k+1) _ y π]
      have h2 : gain v (k+1) (y ∘ π) = gain v k (Fin.init (y ∘ π)) := by
        conv_lhs => rw [hs]
        simp only [gain, hP k]
      have h3 : count y = count (Fin.init (y ∘ π)) := by
        rw [← count_comp y π]
        conv_lhs => rw [hs]
        rw [count_snoc]; simp
      rw [← h1, h2, ih, h3]

lemma gOf_strictAnti {v : Payoffs} (hA : Anonymous v) (hS : StrictSubstitutes v)
    (hP : PropertyA v) : StrictAnti (gOf v) := by
  refine strictAnti_nat_of_succ_lt fun m => ?_
  set x : Fin (m+1) → Bool := fun _ => true
  set x' : Fin (m+1) → Bool := Fin.snoc (fun _ => true) false
  have hle : x' ≤ x := fun j => Bool.le_true _
  have hne : x ≠ x' := fun h => by
    have := congrFun h (Fin.last m)
    simp [x, x'] at this
  have := (hS (m+1) x x' hle).2 hne
  have e : gain v (m+1) x' = gOf v m := by
    rw [gain_eq_gOf hA hP, count_snoc]; simp [count]
  show gain v (m+1) x < gOf v m
  rw [← e]; exact this

/-- The gain from action 1 of a degree-k player. -/
def G (v : Payoffs) (P : Beliefs n) (σ : Fin n → ℝ) (k : Fin n) : ℝ :=
  U v P σ k true - U v P σ k false

lemma G_eq {v : Payoffs} (hA : Anonymous v) (hP : PropertyA v) (P : Beliefs n) (σ : Fin n → ℝ)
    (k : Fin n) : G v P σ k = E P k (fun d => ∑ y, mix σ d y * gOf v (count y)) := by
  unfold G U E
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sub, ← gain_eq_gOf hA hP]; rfl

lemma eq_one {v : Payoffs} {P : Beliefs n} {σ : Fin n → ℝ} (h : Equilibrium v P σ) {k : Fin n}
    (hG : 0 < G v P σ k) : σ k = 1 := by
  refine le_antisymm (h.prob k).2 (not_lt.1 fun c => ?_)
  have := h.zero k c
  unfold G at hG; linarith

lemma eq_zero {v : Payoffs} {P : Beliefs n} {σ : Fin n → ℝ} (h : Equilibrium v P σ) {k : Fin n}
    (hG : G v P σ k < 0) : σ k = 0 := by
  refine le_antisymm (not_lt.1 fun c => ?_) (h.prob k).1
  have := h.one k c
  unfold G at hG; linarith

lemma G_nonneg_of_pos {v : Payoffs} {P : Beliefs n} {σ : Fin n → ℝ} (h : Equilibrium v P σ)
    {k : Fin n} (hk : 0 < σ k) : 0 ≤ G v P σ k := by
  have := h.one k hk; unfold G; linarith

lemma G_nonpos_of_lt {v : Payoffs} {P : Beliefs n} {σ : Fin n → ℝ} (h : Equilibrium v P σ)
    {k : Fin n} (hk : σ k < 1) : G v P σ k ≤ 0 := by
  have := h.zero k hk; unfold G; linarith

lemma equilibrium_of {v : Payoffs} {P : Beliefs n} {σ : Fin n → ℝ}
    (hp : ∀ k, σ k ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ k, (0 < G v P σ k → σ k = 1) ∧ (G v P σ k < 0 → σ k = 0)) : Equilibrium v P σ := by
  refine ⟨hp, fun k hk => ?_, fun k hk => ?_⟩
  · by_contra c
    exact hk.ne' ((h k).2 (by unfold G; linarith))
  · by_contra c
    exact hk.ne ((h k).1 (by unfold G; linarith))

/-! ## Two kinds of beliefs -/

/-- All neighbors have one common degree: D1 with probability p, D2 otherwise, whatever the
player's own degree. -/
def common (D1 D2 : Fin n) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : Beliefs n where
  w k d := p * (if d = fun _ => D1 then 1 else 0) + (1 - p) * (if d = fun _ => D2 then 1 else 0)
  nonneg k d := by
    have := sub_nonneg.2 h1
    split <;> split <;> nlinarith
  sum_one k := by simp [sum_add_distrib]
  anon k d π := by
    have : ∀ D : Fin n, (d ∘ π = fun _ => D) ↔ (d = fun _ => D) := fun D => by
      constructor
      · intro h; funext j; simpa using congrFun h (π.symm j)
      · rintro rfl; rfl
    simp only [this]

lemma E_common (D1 D2 : Fin n) (p : ℝ) (h0 h1) (k : Fin n) (f : (Fin k → Fin n) → ℝ) :
    E (common D1 D2 p h0 h1) k f = p * f (fun _ => D1) + (1 - p) * f (fun _ => D2) := by
  simp [E, common, add_mul, sum_add_distrib]

/-- Independent neighbor degrees: the neighbors of a degree-k player are drawn from Q k. -/
def iid (Q : Fin n → Fin n → ℝ) (hQ : ∀ k a, 0 ≤ Q k a) (h1 : ∀ k, ∑ a, Q k a = 1) :
    Beliefs n where
  w k d := ∏ j, Q k (d j)
  nonneg k d := prod_nonneg fun j _ => hQ k _
  sum_one k := by
    rw [← Fintype.prod_sum (fun _ : Fin k => Q k)]
    simp [h1]
  anon k d π := Equiv.prod_comp π (fun j => Q k (d j))

/-- The probability that one neighbor chooses 1, under independent degrees. -/
def qbar (Q : Fin n → Fin n → ℝ) (σ : Fin n → ℝ) (k : Fin n) : ℝ := ∑ a, Q k a * σ a

section IID
variable {Q : Fin n → Fin n → ℝ} {hQ : ∀ k a, 0 ≤ Q k a} {h1 : ∀ k, ∑ a, Q k a = 1}

lemma neighborProb_iid (σ : Fin n → ℝ) (k : Fin n) (j : Fin k) :
    neighborProb (iid Q hQ h1) σ k j = qbar Q σ k := by
  have key : ∀ d : Fin k → Fin n, (∏ i, Q k (d i)) * σ (d j) =
      ∏ i, Q k (d i) * (if i = j then σ (d i) else 1) := fun d => by
    rw [prod_mul_distrib, prod_ite_eq' univ j (fun i => σ (d i))]
    simp
  unfold neighborProb E iid qbar
  simp only [key]
  rw [← Fintype.prod_sum (fun (i : Fin k) (a : Fin n) => Q k a * (if i = j then σ a else 1)),
    Fintype.prod_eq_single j]
  · simp
  · intro i hi; simp [hi, h1]

lemma qbar_mem {σ : Fin n → ℝ} (hσ : ∀ k, σ k ∈ Set.Icc (0:ℝ) 1) (k : Fin n)
    (hQ : ∀ k a, 0 ≤ Q k a) (h1 : ∀ k, ∑ a, Q k a = 1) : qbar Q σ k ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨sum_nonneg fun a _ => mul_nonneg (hQ k a) (hσ a).1, ?_⟩
  refine (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hσ a).2 (hQ k a)).trans ?_
  simp [h1]

lemma G_iid {v : Payoffs} (hA : Anonymous v) (hP : PropertyA v) (σ : Fin n → ℝ) (k : Fin n) :
    G v (iid Q hQ h1) σ k = H k (gOf v) (qbar Q σ k) := by
  rw [G_eq hA hP, ← sum_mix_count]
  unfold E iid mix
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [← mul_assoc, ← prod_mul_distrib, ← sum_mul]
  rw [← Fintype.prod_sum (fun (j : Fin k) (a : Fin n) => Q k a * (if y j then σ a else 1 - σ a))]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  split
  · rfl
  · simp only [mul_sub, mul_one, sum_sub_distrib, h1, qbar]

end IID

lemma G_common {v : Payoffs} (hA : Anonymous v) (hP : PropertyA v) (σ : Fin n → ℝ) (k : Fin n)
    (D1 D2 : Fin n) (p : ℝ) (h0 h1) :
    G v (common D1 D2 p h0 h1) σ k =
      p * H k (gOf v) (σ D1) + (1 - p) * H k (gOf v) (σ D2) := by
  rw [G_eq hA hP, E_common, ← sum_mix_count, ← sum_mix_count]
  rfl

/-- Common degree laws satisfy negative neighbor affiliation, with equality. -/
lemma common_affil (D1 D2 : Fin n) (p : ℝ) (h0 h1) : NegAffiliation (common D1 D2 p h0 h1) := by
  intro k k' h f _
  rw [E_common, E_common]
  exact le_rfl

/-! ## The payoffs of the examples -/

def payoffs (g : ℕ → ℝ) : Payoffs := fun _ a y => if a then g (count y) else 0

lemma payoffs_anon (g : ℕ → ℝ) : Anonymous (payoffs g) := fun k a x π => by
  simp only [payoffs, count_comp]

lemma payoffs_propA (g : ℕ → ℝ) : PropertyA (payoffs g) := fun k a x => by
  simp [payoffs, count_snoc]

lemma gOf_payoffs (g : ℕ → ℝ) : gOf (payoffs g) = g := by
  funext m; simp [gOf, gain, payoffs, count]

lemma payoffs_subst {g : ℕ → ℝ} (hg : StrictAnti g) : StrictSubstitutes (payoffs g) := by
  intro k x x' hle
  have hj : ∀ j, (if x' j then 1 else 0 : ℕ) ≤ (if x j then 1 else 0) := fun j => by
    have := hle j
    revert this
    cases x' j <;> cases x j <;> simp
  simp only [payoffs, ite_true, Bool.false_eq_true, ite_false, sub_zero]
  refine ⟨hg.antitone (sum_le_sum fun j _ => hj j), fun hne => hg ?_⟩
  obtain ⟨j, hne⟩ := Function.ne_iff.1 hne
  refine sum_lt_sum (fun j _ => hj j) ⟨j, mem_univ j, ?_⟩
  have := hle j
  revert this hne
  cases x' j <;> cases x j <;> simp

lemma game_of {g : ℕ → ℝ} (hg : StrictAnti g) {P : Beliefs n} (hP : NegAffiliation P) :
    BinaryGameOfSubstitutes (payoffs g) P :=
  ⟨payoffs_anon g, payoffs_subst hg, payoffs_propA g, hP⟩

/-! ## The main example -/

/-- g(m) = v(1,m) - v(0,m): 4, -1, -2, -21/10, -10, -11, ... -/
noncomputable def g : ℕ → ℝ
  | 0 => 4
  | 1 => -1
  | 2 => -2
  | 3 => -21/10
  | m + 4 => -10 - m

lemma g_strictAnti : StrictAnti g := by
  refine strictAnti_nat_of_succ_lt fun m => ?_
  match m with
  | 0 => norm_num [g]
  | 1 => norm_num [g]
  | 2 => norm_num [g]
  | 3 => norm_num [g]
  | m + 4 => simp only [g]; push_cast; linarith

lemma H1 (a : ℝ) : H 1 g a = 4 - 5 * a := by simp [H, g]; ring
lemma H2 (a : ℝ) : H 2 g a = 4 - 10 * a + 4 * a ^ 2 := by simp [H, g]; ring
lemma H3 (a : ℝ) : H 3 g a = 4 - 15 * a + 12 * a ^ 2 - 31/10 * a ^ 3 := by simp [H, g]; ring

section Example
variable (n : ℕ) (hn : 5 ≤ n)

def deg (i : ℕ) (hi : i < 5 := by omega) : Fin n := ⟨i, lt_of_lt_of_le hi hn⟩

/-- P': common neighbor degree 2 with probability 50/57, 3 with 7/57. -/
noncomputable def P' : Beliefs n := common (deg n hn 2) (deg n hn 3) (50/57) (by norm_num) (by norm_num)
/-- P: common neighbor degree 3 with probability 13/20, 4 with 7/20. -/
noncomputable def P : Beliefs n := common (deg n hn 3) (deg n hn 4) (13/20) (by norm_num) (by norm_num)

noncomputable def σ' : Fin n → ℝ := fun k => if k.val < 2 then 1 else if k.val = 2 then 3/5 else 0
def σ : Fin n → ℝ := fun k => if k.val ≤ 3 then 1 else 0

theorem game_P' : BinaryGameOfSubstitutes (payoffs g) (P' n hn) :=
  game_of g_strictAnti (common_affil _ _ _ _ _)

theorem game_P : BinaryGameOfSubstitutes (payoffs g) (P n hn) :=
  game_of g_strictAnti (common_affil _ _ _ _ _)

theorem dominates : Dominates (P n hn) (P' n hn) := by
  intro k f hf
  unfold P P'
  rw [E_common, E_common]
  have a : f (fun _ => deg n hn 2) ≤ f (fun _ => deg n hn 3) :=
    hf fun _ => show (2 : ℕ) ≤ 3 by omega
  have b : f (fun _ => deg n hn 3) ≤ f (fun _ => deg n hn 4) :=
    hf fun _ => show (3 : ℕ) ≤ 4 by omega
  linarith

lemma GP' (s : Fin n → ℝ) (k : Fin n) : G (payoffs g) (P' n hn) s k =
    50/57 * H k g (s (deg n hn 2)) + 7/57 * H k g (s (deg n hn 3)) := by
  unfold P'
  rw [G_common (payoffs_anon g) (payoffs_propA g), gOf_payoffs]
  norm_num

lemma GP (s : Fin n → ℝ) (k : Fin n) : G (payoffs g) (P n hn) s k =
    13/20 * H k g (s (deg n hn 3)) + 7/20 * H k g (s (deg n hn 4)) := by
  unfold P
  rw [G_common (payoffs_anon g) (payoffs_propA g), gOf_payoffs]
  norm_num

/-- Sign of the gain at every degree under P' when σ(2) = 3/5 and σ(3) = 0. -/
lemma signs' (s : Fin n → ℝ) (h2 : s (deg n hn 2) = 3/5) (h3 : s (deg n hn 3) = 0) (k : Fin n) :
    (k.val < 2 → 0 < G (payoffs g) (P' n hn) s k) ∧
    (k.val = 2 → G (payoffs g) (P' n hn) s k = 0) ∧
    (2 < k.val → G (payoffs g) (P' n hn) s k < 0) := by
  rw [GP', h2, h3, H_at_zero]
  have g0 : g 0 = 4 := rfl
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have : k.val = 0 ∨ k.val = 1 := by omega
    rcases this with h | h
    · rw [h]; simp [H, g0]; norm_num
    · rw [h, H1, g0]; norm_num
  · rw [h, H2, g0]; norm_num
  · have := H_antitone_k g_strictAnti (a := 3/5) ⟨by norm_num, by norm_num⟩ (show 3 ≤ k.val by omega)
    simp only [H3] at this
    rw [g0]; norm_num at this; linarith

lemma signs (s : Fin n → ℝ) (h3 : s (deg n hn 3) = 1) (h4 : s (deg n hn 4) = 0) (k : Fin n) :
    (k.val ≤ 3 → 0 < G (payoffs g) (P n hn) s k) ∧
    (3 < k.val → G (payoffs g) (P n hn) s k < 0) := by
  rw [GP, h3, h4, H_at_zero, H_at_one]
  have g0 : g 0 = 4 := rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := g_strictAnti.antitone h
    have e : g 3 = -21/10 := rfl
    rw [g0]; linarith
  · have := g_strictAnti.antitone (show 4 ≤ k.val by omega)
    have e : g 4 = -10 := by norm_num [g]
    rw [g0]; linarith

theorem equilibrium_P' : Equilibrium (payoffs g) (P' n hn) (σ' n) := by
  refine equilibrium_of (fun k => ?_) (fun k => ?_)
  · unfold σ'; split_ifs <;> constructor <;> norm_num
  · have s := signs' n hn (σ' n) (by simp [σ', deg]) (by simp [σ', deg]) k
    rcases lt_trichotomy k.val 2 with h | h | h
    · have := s.1 h
      exact ⟨fun _ => by simp [σ', h], fun c => by linarith⟩
    · have := s.2.1 h
      exact ⟨fun c => by linarith, fun c => by linarith⟩
    · have := s.2.2 h
      refine ⟨fun c => by linarith, fun _ => ?_⟩
      simp only [σ']; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem equilibrium_P : Equilibrium (payoffs g) (P n hn) (σ n) := by
  refine equilibrium_of (fun k => ?_) (fun k => ?_)
  · unfold σ; split_ifs <;> constructor <;> norm_num
  · have s := signs n hn (σ n) (by simp [σ, deg]) (by simp [σ, deg]) k
    rcases le_or_gt k.val 3 with h | h
    · have := s.1 h
      exact ⟨fun _ => by simp [σ, h], fun c => by linarith⟩
    · have := s.2 h
      exact ⟨fun c => by linarith, fun _ => by simp only [σ]; rw [ite_eq_right (by omega)]⟩

/-- The equilibrium under P' is unique among ALL symmetric (mixed) equilibria. -/
theorem unique_P' (s : Fin n → ℝ) (h : Equilibrium (payoffs g) (P' n hn) s) : s = σ' n := by
  set a := s (deg n hn 2) with ha
  set b := s (deg n hn 3) with hb
  have am : a ∈ Set.Icc (0:ℝ) 1 := h.prob _
  have bm : b ∈ Set.Icc (0:ℝ) 1 := h.prob _
  have G2 : G (payoffs g) (P' n hn) s (deg n hn 2) = 50/57 * H 2 g a + 7/57 * H 2 g b := GP' ..
  have G3 : G (payoffs g) (P' n hn) s (deg n hn 3) = 50/57 * H 3 g a + 7/57 * H 3 g b := GP' ..
  have b0 : b = 0 := by
    by_contra c
    have bpos : 0 < b := lt_of_le_of_ne bm.1 (Ne.symm c)
    have n3 := G_nonneg_of_pos h (hb ▸ bpos : 0 < s (deg n hn 3))
    have l1 := H_succ_le g_strictAnti am 2
    have l2 := H_succ_lt g_strictAnti bm bpos 2
    have a1 : a = 1 := eq_one h (by rw [G2]; rw [G3] at n3; norm_num at l1 l2; linarith)
    have e : H 3 g 1 = -21/10 := by rw [H_at_one]; rfl
    have u : H 3 g b ≤ 4 := by
      have := H_antitone_a 3 g_strictAnti le_rfl bm.1 bm.2
      rwa [H_at_zero] at this
    rw [G3, a1, e] at n3
    linarith
  have a35 : a = 3/5 := by
    have z : H 2 g b = 4 := by rw [b0, H_at_zero]; rfl
    have v35 : H 2 g (3/5) = -14/25 := by rw [H2]; norm_num
    rcases lt_trichotomy a (3/5) with c | c | c
    · have := H_strictAnti_a 1 g_strictAnti am.1 c (by norm_num)
      norm_num only at this
      have a1 : a = 1 := eq_one h (by rw [G2, z]; linarith)
      linarith
    · exact c
    · have := H_strictAnti_a 1 g_strictAnti (by norm_num) c am.2
      norm_num only at this
      have a1 : a = 0 := eq_zero h (by rw [G2, z]; linarith)
      linarith
  funext k
  have s' := signs' n hn s (ha ▸ a35) (hb ▸ b0) k
  rcases lt_trichotomy k.val 2 with c | c | c
  · rw [eq_one h (s'.1 c)]; simp [σ', c]
  · have : k = deg n hn 2 := Fin.ext c
    rw [this, ← ha, a35]; simp [σ', deg]
  · rw [eq_zero h (s'.2.2 c)]
    simp only [σ']; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The equilibrium under P is unique among ALL symmetric (mixed) equilibria. -/
theorem unique_P (s : Fin n → ℝ) (h : Equilibrium (payoffs g) (P n hn) s) : s = σ n := by
  set a := s (deg n hn 3) with ha
  set b := s (deg n hn 4) with hb
  have am : a ∈ Set.Icc (0:ℝ) 1 := h.prob _
  have bm : b ∈ Set.Icc (0:ℝ) 1 := h.prob _
  have G3 : G (payoffs g) (P n hn) s (deg n hn 3) = 13/20 * H 3 g a + 7/20 * H 3 g b := GP ..
  have G4 : G (payoffs g) (P n hn) s (deg n hn 4) = 13/20 * H 4 g a + 7/20 * H 4 g b := GP ..
  have e3 : H 3 g 1 = -21/10 := by rw [H_at_one]; rfl
  have e4 : H 4 g 1 = -10 := by rw [H_at_one]; norm_num [g]
  have b0 : b = 0 := by
    by_contra c
    have bpos : 0 < b := lt_of_le_of_ne bm.1 (Ne.symm c)
    have n4 := G_nonneg_of_pos h (hb ▸ bpos : 0 < s (deg n hn 4))
    have l1 := H_succ_le g_strictAnti am 3
    have l2 := H_succ_lt g_strictAnti bm bpos 3
    have a1 : a = 1 := eq_one h (by rw [G3]; rw [G4] at n4; norm_num at l1 l2; linarith)
    have u : H 4 g b ≤ 4 := by
      have := H_antitone_a 4 g_strictAnti le_rfl bm.1 bm.2
      rwa [H_at_zero] at this
    rw [G4, a1, e4] at n4
    linarith
  have a1 : a = 1 := by
    have z : H 3 g b = 4 := by rw [b0, H_at_zero]; rfl
    have := H_antitone_a 3 g_strictAnti am.1 am.2 le_rfl
    exact eq_one h (by rw [G3, z]; linarith)
  funext k
  have s' := signs n hn s (ha ▸ a1) (hb ▸ b0) k
  rcases le_or_gt k.val 3 with c | c
  · rw [eq_one h (s'.1 c)]; simp [σ, c]
  · rw [eq_zero h (s'.2 c)]; simp only [σ]; rw [ite_eq_right (by omega)]

lemma antitone_σ' : NonIncreasing (σ' n) := by
  intro a b hab
  have : a.val ≤ b.val := hab
  unfold σ'
  split_ifs <;> first | (exfalso; omega) | norm_num

lemma antitone_σ : NonIncreasing (σ n) := by
  intro a b hab
  have : a.val ≤ b.val := hab
  unfold σ
  split_ifs <;> first | (exfalso; omega) | norm_num

lemma threshold_σ' : IsThreshold (σ' n) (deg n hn 2) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, by norm_num [σ', deg], by norm_num [σ', deg]⟩
  · have : k.val < 2 := hk
    simp [σ', this]
  · have : 2 < k.val := hk
    simp only [σ']; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

lemma threshold_σ : IsThreshold (σ n) (deg n hn 3) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, by norm_num [σ, deg], by norm_num [σ, deg]⟩
  · have : k.val < 3 := hk
    simp only [σ]; rw [ite_eq_left (by omega)]
  · have : 3 < k.val := hk
    simp only [σ]; rw [ite_eq_right (by omega)]

/-- Under P' the probability is 10/19, whatever the player's own degree k ≥ 1. -/
theorem prob_P' (k : Fin n) (j : Fin k) : neighborProb (P' n hn) (σ' n) k j = 10/19 := by
  unfold neighborProb P'
  rw [E_common]
  norm_num [σ', deg]

theorem prob_P (k : Fin n) (j : Fin k) : neighborProb (P n hn) (σ n) k j = 13/20 := by
  unfold neighborProb P
  rw [E_common]
  norm_num [σ, deg]

/-- Everything together: both games are binary network games of substitutes, P dominates P', each
has exactly one symmetric equilibrium, it is non-increasing, the thresholds are t' = 2 and t = 3,
and the probability that a neighbor chooses 1 rises from 10/19 to 13/20. -/
theorem counterexample :
    BinaryGameOfSubstitutes (payoffs g) (P n hn) ∧ BinaryGameOfSubstitutes (payoffs g) (P' n hn) ∧
    Dominates (P n hn) (P' n hn) ∧
    (∀ s, Equilibrium (payoffs g) (P n hn) s ↔ s = σ n) ∧
    (∀ s, Equilibrium (payoffs g) (P' n hn) s ↔ s = σ' n) ∧
    NonIncreasing (σ n) ∧ NonIncreasing (σ' n) ∧
    IsThreshold (σ n) (deg n hn 3) ∧ IsThreshold (σ' n) (deg n hn 2) ∧
    (∀ (k : Fin n) (j : Fin k),
      neighborProb (P' n hn) (σ' n) k j = 10/19 ∧ neighborProb (P n hn) (σ n) k j = 13/20) :=
  ⟨game_P n hn, game_P' n hn, dominates n hn,
    fun s => ⟨unique_P n hn s, fun h => h ▸ equilibrium_P n hn⟩,
    fun s => ⟨unique_P' n hn s, fun h => h ▸ equilibrium_P' n hn⟩,
    antitone_σ n, antitone_σ' n, threshold_σ n hn, threshold_σ' n hn,
    fun k j => ⟨prob_P' n hn k j, prob_P n hn k j⟩⟩

end Example

/-- Proposition 5, second sentence, is false. -/
theorem prop5_second_sentence_false : ¬ Prop5SecondSentence := by
  intro h
  have hn : 5 ≤ 5 := le_rfl
  have := h 5 (payoffs g) (P 5 hn) (P' 5 hn) (game_P 5 hn) (game_P' 5 hn) (dominates 5 hn)
    (σ 5) (σ' 5) (equilibrium_P 5 hn) (antitone_σ 5) (equilibrium_P' 5 hn) (antitone_σ' 5)
    (deg 5 hn 3) (deg 5 hn 2) (threshold_σ 5 hn) (threshold_σ' 5 hn) ⟨0, show 0 < 3 by omega⟩
  rw [prob_P, prob_P'] at this
  norm_num at this

/-! ## The second sentence under independent neighbor degrees (repaired statement)

Not the paper's statement: neighbor degrees are independent given own degree (the law may depend
on own degree). The first sentence t' ≤ t is assumed, not proved; see the tie case below. -/

theorem repaired_independent (v : Payoffs) (hA : Anonymous v) (hS : StrictSubstitutes v)
    (hP : PropertyA v) (Q Q' : Fin n → Fin n → ℝ)
    (hQ : ∀ k a, 0 ≤ Q k a) (h1 : ∀ k, ∑ a, Q k a = 1)
    (hQ' : ∀ k a, 0 ≤ Q' k a) (h1' : ∀ k, ∑ a, Q' k a = 1)
    (haff : NegAffiliation (iid Q' hQ' h1'))
    (hdom : Dominates (iid Q hQ h1) (iid Q' hQ' h1'))
    (σ σ' : Fin n → ℝ) (heq : Equilibrium v (iid Q hQ h1) σ)
    (heq' : Equilibrium v (iid Q' hQ' h1') σ') (hmono : NonIncreasing σ')
    (t t' : Fin n) (ht : IsThreshold σ t) (ht' : IsThreshold σ' t') (htt : t' ≤ t)
    (j : Fin t) :
    neighborProb (iid Q hQ h1) σ t j ≤ neighborProb (iid Q' hQ' h1') σ' t j := by
  rw [neighborProb_iid, neighborProb_iid]
  have hg := gOf_strictAnti hA hS hP
  have ht1 : 1 ≤ t.val := by have := j.isLt; omega
  have qm := qbar_mem heq.prob t hQ h1
  -- U_k(q) is strictly decreasing in q for k ≥ 1
  have strict : ∀ k, 1 ≤ k → ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      H k (gOf v) b < H k (gOf v) a := by
    intro k hk a b ha hab hb
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact H_strictAnti_a m hg ha hab hb
  by_contra hc
  rw [not_le] at hc
  have Ut : 0 ≤ H t (gOf v) (qbar Q σ t) := by
    rw [← G_iid hA hP (hQ := hQ) (h1 := h1)]; exact G_nonneg_of_pos heq ht.at_pos
  rcases htt.lt_or_eq with hlt | rfl
  · have hs : t'.val + 1 < n := by have : t'.val < t.val := hlt; have := t.isLt; omega
    set u : Fin n := ⟨t'.val + 1, hs⟩ with hu
    have hut : u ≤ t := Nat.succ_le_of_lt (show t'.val < t.val from hlt)
    have t'u : t' < u := Nat.lt_succ_self t'.val
    have Uu : H u (gOf v) (qbar Q' σ' u) ≤ 0 := by
      rw [← G_iid hA hP (hQ := hQ') (h1 := h1')]
      exact G_nonpos_of_lt heq' (by rw [ht'.above u t'u]; exact one_pos)
    have mono : qbar Q' σ' u ≤ qbar Q' σ' t := by
      rcases hut.lt_or_eq with h | h
      · have hf : Monotone (fun d : Fin u.val → Fin n => -σ' (d ⟨0, Nat.succ_pos _⟩)) :=
          fun a b hab => neg_le_neg (hmono (hab _))
        have := haff u t h _ hf
        have e1 : E (iid Q' hQ' h1') t
            (fun d => -σ' ((d ∘ Fin.castLE h.le) ⟨0, Nat.succ_pos _⟩)) = -qbar Q' σ' t := by
          rw [← neighborProb_iid (hQ := hQ') (h1 := h1') σ' t
            (Fin.castLE h.le ⟨0, Nat.succ_pos _⟩)]
          simp [neighborProb, E]
        have e2 : E (iid Q' hQ' h1') u (fun d => -σ' (d ⟨0, Nat.succ_pos _⟩)) =
            -qbar Q' σ' u := by
          rw [← neighborProb_iid (hQ := hQ') (h1 := h1') σ' u ⟨0, Nat.succ_pos _⟩]
          simp [neighborProb, E]
        rw [e1, e2] at this
        linarith
      · rw [h]
    have q'm := qbar_mem heq'.prob u hQ' h1'
    have a := strict u (Nat.succ_pos _) _ _ q'm.1 (mono.trans_lt hc) qm.2
    have b : H t (gOf v) (qbar Q σ t) ≤ H u (gOf v) (qbar Q σ t) :=
      H_antitone_k hg qm (show u.val ≤ t.val from hut)
    linarith
  · have hf : Monotone (fun d : Fin t'.val → Fin n => -σ' (d j)) :=
      fun a b hab => neg_le_neg (hmono (hab j))
    have dom : qbar Q σ' t' ≤ qbar Q' σ' t' := by
      have := hdom t' _ hf
      have e : ∀ (R : Fin n → Fin n → ℝ) (hR : ∀ k a, 0 ≤ R k a) (hR1 : ∀ k, ∑ a, R k a = 1),
          E (iid R hR hR1) t' (fun d => -σ' (d j)) = -qbar R σ' t' := by
        intro R hR hR1
        rw [← neighborProb_iid (hQ := hR) (h1 := hR1) σ' t' j]
        simp [neighborProb, E]
      rw [e Q' hQ' h1', e Q hQ h1] at this
      linarith
    have key : σ' t' < σ t' := by
      by_contra c
      rw [not_lt] at c
      have le : ∀ a, σ a ≤ σ' a := by
        intro a
        rcases lt_trichotomy a t' with h | h | h
        · rw [ht.below a h, ht'.below a h]
        · rw [h]; exact c
        · rw [ht.above a h]; exact (heq'.prob a).1
      have : qbar Q σ t' ≤ qbar Q σ' t' :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (le a) (hQ t' a)
      linarith
    have U' : H t' (gOf v) (qbar Q' σ' t') ≤ 0 := by
      rw [← G_iid hA hP (hQ := hQ') (h1 := h1')]
      exact G_nonpos_of_lt heq' (key.trans_le ht.at_le)
    have q'm := qbar_mem heq'.prob t' hQ' h1'
    have a := strict t' ht1 _ _ q'm.1 hc qm.2
    linarith

end NG5

#print axioms NG5.counterexample
#print axioms NG5.unique_P
#print axioms NG5.unique_P'
#print axioms NG5.prop5_second_sentence_false
#print axioms NG5.repaired_independent
