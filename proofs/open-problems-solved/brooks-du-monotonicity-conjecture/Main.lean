import Mathlib

/-!
Brooks and Du, "A Strong Minimax Theorem for Informationally-Robust Auction Design",
working paper of 12 October 2020, section 5.4: "We conjecture that a monotone solution
always exists for the programs (5) and (6) for all k."  (Monotone: in an optimal solution
of (6), and of the dual (19) of (5), the allocation q_i(x) is non-decreasing in x_i.)

The conjecture is false: N = 2, k = 2, v1 ∈ {0,1}, v2 ∈ {0,2}, full-support prior
(30, 2, 1, 15)/48.  A grid point `a : G k` stands for the message a/k.
-/

set_option linter.all false

namespace BrooksDu

abbrev G (k : ℕ) := Fin (k * k + 1)

/-- Discrete upward derivative: `(k-1)(f(x+1/k) - f(x))`, zero at the top. -/
noncomputable def up (k : ℕ) (f : G k → ℝ) (a : G k) : ℝ :=
  if h : a.val < k * k then ((k : ℝ) - 1) * (f ⟨a.val + 1, by omega⟩ - f a) else 0

/-- Discrete downward derivative of program (19). -/
noncomputable def down (k : ℕ) (f : G k → ℝ) (a : G k) : ℝ :=
  if a.val = 0 then (k : ℝ) * f a
  else if a.val < k * k then (k : ℝ) * (f a - f ⟨a.val - 1, by omega⟩)
  else f a - f ⟨a.val - 1, by omega⟩

/-- The censored geometric distribution (4). -/
noncomputable def rho (k : ℕ) (a b : G k) : ℝ :=
  (1 - 1 / (k : ℝ)) ^ (a.val + b.val) *
    (1 / (k : ℝ)) ^ ((if a.val < k * k then 1 else 0) + (if b.val < k * k then 1 else 0))

variable {I J : Type} [Fintype I] [Fintype J]

/-- Constraints of program (6), two bidders with values `v1 i`, `v2 j`. -/
structure Feas6 (k : ℕ) (v1 : I → ℝ) (v2 : J → ℝ) (l : I → J → ℝ)
    (q1 q2 t1 t2 : G k → G k → ℝ) : Prop where
  ic : ∀ i j a b, l i j ≤ t1 a b + t2 a b
      + (v1 i * up k (fun x => q1 x b) a + v2 j * up k (fun y => q2 a y) b)
      - (up k (fun x => t1 x b) a + up k (fun y => t2 a y) b)
  q1n : ∀ a b, 0 ≤ q1 a b
  q2n : ∀ a b, 0 ≤ q2 a b
  cap : ∀ a b, q1 a b + q2 a b ≤ 1
  t1z : ∀ b, t1 0 b = 0
  t2z : ∀ a, t2 a 0 = 0

/-- Constraints of program (19), the dual of program (5). -/
structure Feas19 (k : ℕ) (v1 : I → ℝ) (v2 : J → ℝ) (l : I → J → ℝ)
    (X q1 q2 : G k → G k → ℝ) : Prop where
  ic : ∀ i j a b, X a b + l i j
      ≤ v1 i * down k (fun x => q1 x b) a + v2 j * down k (fun y => q2 a y) b
  q1n : ∀ a b, 0 ≤ q1 a b
  q2n : ∀ a b, 0 ≤ q2 a b
  cap : ∀ a b, q1 a b + q2 a b ≤ 1

def Obj6 (mu : I → J → ℝ) (l : I → J → ℝ) : ℝ := ∑ i, ∑ j, mu i j * l i j

noncomputable def Obj19 (k : ℕ) (mu : I → J → ℝ) (l : I → J → ℝ) (X : G k → G k → ℝ) : ℝ :=
  (∑ a, ∑ b, rho k a b * X a b) + ∑ i, ∑ j, mu i j * l i j

/-- Bidder i's allocation is non-decreasing in bidder i's message. -/
def Mono {k : ℕ} (q1 q2 : G k → G k → ℝ) : Prop :=
  (∀ a a' b, a ≤ a' → q1 a b ≤ q1 a' b) ∧ (∀ a b b', b ≤ b' → q2 a b ≤ q2 a b')

def Optimal6 (k : ℕ) (v1 : I → ℝ) (v2 : J → ℝ) (mu l : I → J → ℝ)
    (q1 q2 t1 t2 : G k → G k → ℝ) : Prop :=
  Feas6 k v1 v2 l q1 q2 t1 t2 ∧
    ∀ l' q1' q2' t1' t2', Feas6 k v1 v2 l' q1' q2' t1' t2' → Obj6 mu l' ≤ Obj6 mu l

def Optimal19 (k : ℕ) (v1 : I → ℝ) (v2 : J → ℝ) (mu l : I → J → ℝ)
    (X q1 q2 : G k → G k → ℝ) : Prop :=
  Feas19 k v1 v2 l X q1 q2 ∧
    ∀ l' X' q1' q2', Feas19 k v1 v2 l' X' q1' q2' → Obj19 k mu l' X' ≤ Obj19 k mu l X

lemma mono_of_steps {q1 q2 : G 2 → G 2 → ℝ}
    (h1 : ∀ (a b : G 2) (h : a.val < 4), q1 a b ≤ q1 ⟨a.val + 1, by omega⟩ b)
    (h2 : ∀ (a b : G 2) (h : b.val < 4), q2 a b ≤ q2 a ⟨b.val + 1, by omega⟩) :
    Mono q1 q2 := by
  have key : ∀ f : Fin 5 → ℝ, (∀ (a : Fin 5) (h : a.val < 4), f a ≤ f ⟨a.val + 1, by omega⟩) →
      Monotone f := fun f hf =>
    Fin.monotone_iff_le_succ.2 fun i => hf i.castSucc i.isLt
  exact ⟨fun a a' b h => key (fun x => q1 x b) (fun a h => h1 a b h) h,
    fun a b b' h => key (fun y => q2 a y) (fun b h => h2 a b h) h⟩

def v1 : Fin 2 → ℝ := ![0, 1]
def v2 : Fin 2 → ℝ := ![0, 2]
/-- Full-support prior. -/
noncomputable def mu : Fin 2 → Fin 2 → ℝ := ![![30/48, 2/48], ![1/48, 15/48]]


noncomputable def p6_free_l : Fin 2 → Fin 2 → ℝ := ![![(-11/160:ℝ), (1019/2400:ℝ)], ![(-11/160:ℝ), (1627/2400:ℝ)]]
noncomputable def p6_free_q1 : G 2 → G 2 → ℝ := ![![(0:ℝ), (0:ℝ), (0:ℝ), (0:ℝ), (0:ℝ)], ![(19/75:ℝ), (19/75:ℝ), (19/75:ℝ), (17/75:ℝ), (0:ℝ)], ![(38/75:ℝ), (38/75:ℝ), (11/25:ℝ), (1/15:ℝ), (0:ℝ)], ![(19/25:ℝ), (47/75:ℝ), (28/75:ℝ), (0:ℝ), (0:ℝ)], ![(1:ℝ), (47/75:ℝ), (19/75:ℝ), (0:ℝ), (0:ℝ)]]
noncomputable def p6_free_q2 : G 2 → G 2 → ℝ := ![![(0:ℝ), (37/150:ℝ), (37/75:ℝ), (37/50:ℝ), (1:ℝ)], ![(0:ℝ), (37/150:ℝ), (37/75:ℝ), (58/75:ℝ), (1:ℝ)], ![(0:ℝ), (37/150:ℝ), (14/25:ℝ), (14/15:ℝ), (1:ℝ)], ![(0:ℝ), (19/75:ℝ), (47/75:ℝ), (1:ℝ), (1:ℝ)], ![(0:ℝ), (28/75:ℝ), (56/75:ℝ), (1:ℝ), (1:ℝ)]]
noncomputable def p6_free_t1 : G 2 → G 2 → ℝ := ![![(0:ℝ), (0:ℝ), (0:ℝ), (0:ℝ), (0:ℝ)], ![(-4439/76800:ℝ), (-11/320:ℝ), (881/6400:ℝ), (0:ℝ), (1627/2400:ℝ)], ![(-1799/38400:ℝ), (0:ℝ), (-1/960:ℝ), (489/1600:ℝ), (1627/2400:ℝ)], ![(181/19200:ℝ), (0:ℝ), (0:ℝ), (0:ℝ), (1627/2400:ℝ)], ![(469/19200:ℝ), (0:ℝ), (0:ℝ), (0:ℝ), (1627/2400:ℝ)]]
noncomputable def p6_free_t2 : G 2 → G 2 → ℝ := ![![(0:ℝ), (9719/76800:ℝ), (13679/38400:ℝ), (3089/4800:ℝ), (1627/1200:ℝ)], ![(0:ℝ), (0:ℝ), (0:ℝ), (3313/9600:ℝ), (0:ℝ)], ![(0:ℝ), (-11/320:ℝ), (0:ℝ), (0:ℝ), (0:ℝ)], ![(0:ℝ), (1213/19200:ℝ), (1873/9600:ℝ), (1627/4800:ℝ), (0:ℝ)], ![(0:ℝ), (1789/19200:ℝ), (2449/9600:ℝ), (1627/4800:ℝ), (0:ℝ)]]
set_option maxHeartbeats 4000000 in
theorem p6_free_feas : Feas6 2 v1 v2 p6_free_l p6_free_q1 p6_free_q2 p6_free_t1 p6_free_t2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j a b
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> norm_num [p6_free_l, p6_free_q1, p6_free_q2, p6_free_t1, p6_free_t2, v1, v2, up, down]
  · intro a b; fin_cases a <;> fin_cases b <;> norm_num [p6_free_l, p6_free_q1, p6_free_q2, p6_free_t1, p6_free_t2, v1, v2, up, down]
  · intro a b; fin_cases a <;> fin_cases b <;> norm_num [p6_free_l, p6_free_q1, p6_free_q2, p6_free_t1, p6_free_t2, v1, v2, up, down]
  · intro a b; fin_cases a <;> fin_cases b <;> norm_num [p6_free_l, p6_free_q1, p6_free_q2, p6_free_t1, p6_free_t2, v1, v2, up, down]
  · intro b; fin_cases b <;> norm_num [p6_free_l, p6_free_q1, p6_free_q2, p6_free_t1, p6_free_t2, v1, v2, up, down]
  · intro a; fin_cases a <;> norm_num [p6_free_l, p6_free_q1, p6_free_q2, p6_free_t1, p6_free_t2, v1, v2, up, down]
theorem p6_free_value : Obj6 mu p6_free_l = (1333/7200:ℝ) := by
  norm_num [Obj6, mu, p6_free_l, Fin.sum_univ_two]
set_option maxHeartbeats 4000000 in
theorem p6_free_bound (l : Fin 2 → Fin 2 → ℝ) (q1 q2 t1 t2 : G 2 → G 2 → ℝ)
    (hf : Feas6 2 v1 v2 l q1 q2 t1 t2) : Obj6 mu l ≤ (1333/7200:ℝ) := by
  have c0 : (1:ℝ) * l 0 0 + (-2:ℝ) * t1 0 0 + (1:ℝ) * t1 1 0 + (-2:ℝ) * t2 0 0 + (1:ℝ) * t2 0 1 ≤ 0 := by
    have h := hf.ic 0 0 0 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c1 : (1:ℝ) * l 0 1 + (-2:ℝ) * t1 0 0 + (1:ℝ) * t1 1 0 + (-2:ℝ) * t2 0 0 + (-2:ℝ) * q2 0 1 + (2:ℝ) * q2 0 0 + (1:ℝ) * t2 0 1 ≤ 0 := by
    have h := hf.ic 0 1 0 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c3 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 0 0 + (-1:ℝ) * q1 1 0 + (1:ℝ) * q1 0 0 + (1:ℝ) * t1 1 0 + (-2:ℝ) * t2 0 0 + (-2:ℝ) * q2 0 1 + (2:ℝ) * q2 0 0 + (1:ℝ) * t2 0 1 ≤ 0 := by
    have h := hf.ic 1 1 0 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c4 : (1:ℝ) * l 0 0 + (-2:ℝ) * t1 0 1 + (1:ℝ) * t1 1 1 + (-2:ℝ) * t2 0 1 + (1:ℝ) * t2 0 2 ≤ 0 := by
    have h := hf.ic 0 0 0 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c5 : (1:ℝ) * l 0 1 + (-2:ℝ) * t1 0 1 + (1:ℝ) * t1 1 1 + (-2:ℝ) * t2 0 1 + (-2:ℝ) * q2 0 2 + (2:ℝ) * q2 0 1 + (1:ℝ) * t2 0 2 ≤ 0 := by
    have h := hf.ic 0 1 0 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c7 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 0 1 + (-1:ℝ) * q1 1 1 + (1:ℝ) * q1 0 1 + (1:ℝ) * t1 1 1 + (-2:ℝ) * t2 0 1 + (-2:ℝ) * q2 0 2 + (2:ℝ) * q2 0 1 + (1:ℝ) * t2 0 2 ≤ 0 := by
    have h := hf.ic 1 1 0 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c8 : (1:ℝ) * l 0 0 + (-2:ℝ) * t1 0 2 + (1:ℝ) * t1 1 2 + (-2:ℝ) * t2 0 2 + (1:ℝ) * t2 0 3 ≤ 0 := by
    have h := hf.ic 0 0 0 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c9 : (1:ℝ) * l 0 1 + (-2:ℝ) * t1 0 2 + (1:ℝ) * t1 1 2 + (-2:ℝ) * t2 0 2 + (-2:ℝ) * q2 0 3 + (2:ℝ) * q2 0 2 + (1:ℝ) * t2 0 3 ≤ 0 := by
    have h := hf.ic 0 1 0 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c11 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 0 2 + (-1:ℝ) * q1 1 2 + (1:ℝ) * q1 0 2 + (1:ℝ) * t1 1 2 + (-2:ℝ) * t2 0 2 + (-2:ℝ) * q2 0 3 + (2:ℝ) * q2 0 2 + (1:ℝ) * t2 0 3 ≤ 0 := by
    have h := hf.ic 1 1 0 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c12 : (1:ℝ) * l 0 0 + (-2:ℝ) * t1 0 3 + (1:ℝ) * t1 1 3 + (-2:ℝ) * t2 0 3 + (1:ℝ) * t2 0 4 ≤ 0 := by
    have h := hf.ic 0 0 0 3
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c15 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 0 3 + (-1:ℝ) * q1 1 3 + (1:ℝ) * q1 0 3 + (1:ℝ) * t1 1 3 + (-2:ℝ) * t2 0 3 + (-2:ℝ) * q2 0 4 + (2:ℝ) * q2 0 3 + (1:ℝ) * t2 0 4 ≤ 0 := by
    have h := hf.ic 1 1 0 3
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c19 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 0 4 + (-1:ℝ) * q1 1 4 + (1:ℝ) * q1 0 4 + (1:ℝ) * t1 1 4 + (-1:ℝ) * t2 0 4 ≤ 0 := by
    have h := hf.ic 1 1 0 4
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c20 : (1:ℝ) * l 0 0 + (-2:ℝ) * t1 1 0 + (1:ℝ) * t1 2 0 + (-2:ℝ) * t2 1 0 + (1:ℝ) * t2 1 1 ≤ 0 := by
    have h := hf.ic 0 0 1 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c21 : (1:ℝ) * l 0 1 + (-2:ℝ) * t1 1 0 + (1:ℝ) * t1 2 0 + (-2:ℝ) * t2 1 0 + (-2:ℝ) * q2 1 1 + (2:ℝ) * q2 1 0 + (1:ℝ) * t2 1 1 ≤ 0 := by
    have h := hf.ic 0 1 1 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c23 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 1 0 + (-1:ℝ) * q1 2 0 + (1:ℝ) * q1 1 0 + (1:ℝ) * t1 2 0 + (-2:ℝ) * t2 1 0 + (-2:ℝ) * q2 1 1 + (2:ℝ) * q2 1 0 + (1:ℝ) * t2 1 1 ≤ 0 := by
    have h := hf.ic 1 1 1 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c24 : (1:ℝ) * l 0 0 + (-2:ℝ) * t1 1 1 + (1:ℝ) * t1 2 1 + (-2:ℝ) * t2 1 1 + (1:ℝ) * t2 1 2 ≤ 0 := by
    have h := hf.ic 0 0 1 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c25 : (1:ℝ) * l 0 1 + (-2:ℝ) * t1 1 1 + (1:ℝ) * t1 2 1 + (-2:ℝ) * t2 1 1 + (-2:ℝ) * q2 1 2 + (2:ℝ) * q2 1 1 + (1:ℝ) * t2 1 2 ≤ 0 := by
    have h := hf.ic 0 1 1 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c27 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 1 1 + (-1:ℝ) * q1 2 1 + (1:ℝ) * q1 1 1 + (1:ℝ) * t1 2 1 + (-2:ℝ) * t2 1 1 + (-2:ℝ) * q2 1 2 + (2:ℝ) * q2 1 1 + (1:ℝ) * t2 1 2 ≤ 0 := by
    have h := hf.ic 1 1 1 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c28 : (1:ℝ) * l 0 0 + (-2:ℝ) * t1 1 2 + (1:ℝ) * t1 2 2 + (-2:ℝ) * t2 1 2 + (1:ℝ) * t2 1 3 ≤ 0 := by
    have h := hf.ic 0 0 1 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c31 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 1 2 + (-1:ℝ) * q1 2 2 + (1:ℝ) * q1 1 2 + (1:ℝ) * t1 2 2 + (-2:ℝ) * t2 1 2 + (-2:ℝ) * q2 1 3 + (2:ℝ) * q2 1 2 + (1:ℝ) * t2 1 3 ≤ 0 := by
    have h := hf.ic 1 1 1 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c35 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 1 3 + (-1:ℝ) * q1 2 3 + (1:ℝ) * q1 1 3 + (1:ℝ) * t1 2 3 + (-2:ℝ) * t2 1 3 + (-2:ℝ) * q2 1 4 + (2:ℝ) * q2 1 3 + (1:ℝ) * t2 1 4 ≤ 0 := by
    have h := hf.ic 1 1 1 3
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c39 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 1 4 + (-1:ℝ) * q1 2 4 + (1:ℝ) * q1 1 4 + (1:ℝ) * t1 2 4 + (-1:ℝ) * t2 1 4 ≤ 0 := by
    have h := hf.ic 1 1 1 4
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c40 : (1:ℝ) * l 0 0 + (-2:ℝ) * t1 2 0 + (1:ℝ) * t1 3 0 + (-2:ℝ) * t2 2 0 + (1:ℝ) * t2 2 1 ≤ 0 := by
    have h := hf.ic 0 0 2 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c41 : (1:ℝ) * l 0 1 + (-2:ℝ) * t1 2 0 + (1:ℝ) * t1 3 0 + (-2:ℝ) * t2 2 0 + (-2:ℝ) * q2 2 1 + (2:ℝ) * q2 2 0 + (1:ℝ) * t2 2 1 ≤ 0 := by
    have h := hf.ic 0 1 2 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c43 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 2 0 + (-1:ℝ) * q1 3 0 + (1:ℝ) * q1 2 0 + (1:ℝ) * t1 3 0 + (-2:ℝ) * t2 2 0 + (-2:ℝ) * q2 2 1 + (2:ℝ) * q2 2 0 + (1:ℝ) * t2 2 1 ≤ 0 := by
    have h := hf.ic 1 1 2 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c44 : (1:ℝ) * l 0 0 + (-2:ℝ) * t1 2 1 + (1:ℝ) * t1 3 1 + (-2:ℝ) * t2 2 1 + (1:ℝ) * t2 2 2 ≤ 0 := by
    have h := hf.ic 0 0 2 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c47 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 2 1 + (-1:ℝ) * q1 3 1 + (1:ℝ) * q1 2 1 + (1:ℝ) * t1 3 1 + (-2:ℝ) * t2 2 1 + (-2:ℝ) * q2 2 2 + (2:ℝ) * q2 2 1 + (1:ℝ) * t2 2 2 ≤ 0 := by
    have h := hf.ic 1 1 2 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c50 : (1:ℝ) * l 1 0 + (-2:ℝ) * t1 2 2 + (-1:ℝ) * q1 3 2 + (1:ℝ) * q1 2 2 + (1:ℝ) * t1 3 2 + (-2:ℝ) * t2 2 2 + (1:ℝ) * t2 2 3 ≤ 0 := by
    have h := hf.ic 1 0 2 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c51 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 2 2 + (-1:ℝ) * q1 3 2 + (1:ℝ) * q1 2 2 + (1:ℝ) * t1 3 2 + (-2:ℝ) * t2 2 2 + (-2:ℝ) * q2 2 3 + (2:ℝ) * q2 2 2 + (1:ℝ) * t2 2 3 ≤ 0 := by
    have h := hf.ic 1 1 2 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c55 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 2 3 + (-1:ℝ) * q1 3 3 + (1:ℝ) * q1 2 3 + (1:ℝ) * t1 3 3 + (-2:ℝ) * t2 2 3 + (-2:ℝ) * q2 2 4 + (2:ℝ) * q2 2 3 + (1:ℝ) * t2 2 4 ≤ 0 := by
    have h := hf.ic 1 1 2 3
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c59 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 2 4 + (-1:ℝ) * q1 3 4 + (1:ℝ) * q1 2 4 + (1:ℝ) * t1 3 4 + (-1:ℝ) * t2 2 4 ≤ 0 := by
    have h := hf.ic 1 1 2 4
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c60 : (1:ℝ) * l 0 0 + (-2:ℝ) * t1 3 0 + (1:ℝ) * t1 4 0 + (-2:ℝ) * t2 3 0 + (1:ℝ) * t2 3 1 ≤ 0 := by
    have h := hf.ic 0 0 3 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c63 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 3 0 + (-1:ℝ) * q1 4 0 + (1:ℝ) * q1 3 0 + (1:ℝ) * t1 4 0 + (-2:ℝ) * t2 3 0 + (-2:ℝ) * q2 3 1 + (2:ℝ) * q2 3 0 + (1:ℝ) * t2 3 1 ≤ 0 := by
    have h := hf.ic 1 1 3 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c64 : (1:ℝ) * l 0 0 + (-2:ℝ) * t1 3 1 + (1:ℝ) * t1 4 1 + (-2:ℝ) * t2 3 1 + (1:ℝ) * t2 3 2 ≤ 0 := by
    have h := hf.ic 0 0 3 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c66 : (1:ℝ) * l 1 0 + (-2:ℝ) * t1 3 1 + (-1:ℝ) * q1 4 1 + (1:ℝ) * q1 3 1 + (1:ℝ) * t1 4 1 + (-2:ℝ) * t2 3 1 + (1:ℝ) * t2 3 2 ≤ 0 := by
    have h := hf.ic 1 0 3 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c67 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 3 1 + (-1:ℝ) * q1 4 1 + (1:ℝ) * q1 3 1 + (1:ℝ) * t1 4 1 + (-2:ℝ) * t2 3 1 + (-2:ℝ) * q2 3 2 + (2:ℝ) * q2 3 1 + (1:ℝ) * t2 3 2 ≤ 0 := by
    have h := hf.ic 1 1 3 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c70 : (1:ℝ) * l 1 0 + (-2:ℝ) * t1 3 2 + (-1:ℝ) * q1 4 2 + (1:ℝ) * q1 3 2 + (1:ℝ) * t1 4 2 + (-2:ℝ) * t2 3 2 + (1:ℝ) * t2 3 3 ≤ 0 := by
    have h := hf.ic 1 0 3 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c71 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 3 2 + (-1:ℝ) * q1 4 2 + (1:ℝ) * q1 3 2 + (1:ℝ) * t1 4 2 + (-2:ℝ) * t2 3 2 + (-2:ℝ) * q2 3 3 + (2:ℝ) * q2 3 2 + (1:ℝ) * t2 3 3 ≤ 0 := by
    have h := hf.ic 1 1 3 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c75 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 3 3 + (-1:ℝ) * q1 4 3 + (1:ℝ) * q1 3 3 + (1:ℝ) * t1 4 3 + (-2:ℝ) * t2 3 3 + (-2:ℝ) * q2 3 4 + (2:ℝ) * q2 3 3 + (1:ℝ) * t2 3 4 ≤ 0 := by
    have h := hf.ic 1 1 3 3
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c79 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 3 4 + (-1:ℝ) * q1 4 4 + (1:ℝ) * q1 3 4 + (1:ℝ) * t1 4 4 + (-1:ℝ) * t2 3 4 ≤ 0 := by
    have h := hf.ic 1 1 3 4
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c82 : (1:ℝ) * l 1 0 + (-1:ℝ) * t1 4 0 + (-2:ℝ) * t2 4 0 + (1:ℝ) * t2 4 1 ≤ 0 := by
    have h := hf.ic 1 0 4 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c83 : (1:ℝ) * l 1 1 + (-1:ℝ) * t1 4 0 + (-2:ℝ) * t2 4 0 + (-2:ℝ) * q2 4 1 + (2:ℝ) * q2 4 0 + (1:ℝ) * t2 4 1 ≤ 0 := by
    have h := hf.ic 1 1 4 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c84 : (1:ℝ) * l 0 0 + (-1:ℝ) * t1 4 1 + (-2:ℝ) * t2 4 1 + (1:ℝ) * t2 4 2 ≤ 0 := by
    have h := hf.ic 0 0 4 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c86 : (1:ℝ) * l 1 0 + (-1:ℝ) * t1 4 1 + (-2:ℝ) * t2 4 1 + (1:ℝ) * t2 4 2 ≤ 0 := by
    have h := hf.ic 1 0 4 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c87 : (1:ℝ) * l 1 1 + (-1:ℝ) * t1 4 1 + (-2:ℝ) * t2 4 1 + (-2:ℝ) * q2 4 2 + (2:ℝ) * q2 4 1 + (1:ℝ) * t2 4 2 ≤ 0 := by
    have h := hf.ic 1 1 4 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c91 : (1:ℝ) * l 1 1 + (-1:ℝ) * t1 4 2 + (-2:ℝ) * t2 4 2 + (-2:ℝ) * q2 4 3 + (2:ℝ) * q2 4 2 + (1:ℝ) * t2 4 3 ≤ 0 := by
    have h := hf.ic 1 1 4 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c95 : (1:ℝ) * l 1 1 + (-1:ℝ) * t1 4 3 + (-2:ℝ) * t2 4 3 + (-2:ℝ) * q2 4 4 + (2:ℝ) * q2 4 3 + (1:ℝ) * t2 4 4 ≤ 0 := by
    have h := hf.ic 1 1 4 3
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c99 : (1:ℝ) * l 1 1 + (-1:ℝ) * t1 4 4 + (-1:ℝ) * t2 4 4 ≤ 0 := by
    have h := hf.ic 1 1 4 4
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c104 : (1:ℝ) * q1 0 4 + (1:ℝ) * q2 0 4 ≤ 1 := by
    have h := hf.cap 0 4
    linarith
  have c108 : (1:ℝ) * q1 1 3 + (1:ℝ) * q2 1 3 ≤ 1 := by
    have h := hf.cap 1 3
    linarith
  have c109 : (1:ℝ) * q1 1 4 + (1:ℝ) * q2 1 4 ≤ 1 := by
    have h := hf.cap 1 4
    linarith
  have c112 : (1:ℝ) * q1 2 2 + (1:ℝ) * q2 2 2 ≤ 1 := by
    have h := hf.cap 2 2
    linarith
  have c113 : (1:ℝ) * q1 2 3 + (1:ℝ) * q2 2 3 ≤ 1 := by
    have h := hf.cap 2 3
    linarith
  have c114 : (1:ℝ) * q1 2 4 + (1:ℝ) * q2 2 4 ≤ 1 := by
    have h := hf.cap 2 4
    linarith
  have c117 : (1:ℝ) * q1 3 2 + (1:ℝ) * q2 3 2 ≤ 1 := by
    have h := hf.cap 3 2
    linarith
  have c118 : (1:ℝ) * q1 3 3 + (1:ℝ) * q2 3 3 ≤ 1 := by
    have h := hf.cap 3 3
    linarith
  have c119 : (1:ℝ) * q1 3 4 + (1:ℝ) * q2 3 4 ≤ 1 := by
    have h := hf.cap 3 4
    linarith
  have c120 : (1:ℝ) * q1 4 0 + (1:ℝ) * q2 4 0 ≤ 1 := by
    have h := hf.cap 4 0
    linarith
  have c121 : (1:ℝ) * q1 4 1 + (1:ℝ) * q2 4 1 ≤ 1 := by
    have h := hf.cap 4 1
    linarith
  have c122 : (1:ℝ) * q1 4 2 + (1:ℝ) * q2 4 2 ≤ 1 := by
    have h := hf.cap 4 2
    linarith
  have c123 : (1:ℝ) * q1 4 3 + (1:ℝ) * q2 4 3 ≤ 1 := by
    have h := hf.cap 4 3
    linarith
  have c124 : (1:ℝ) * q1 4 4 + (1:ℝ) * q2 4 4 ≤ 1 := by
    have h := hf.cap 4 4
    linarith
  have n0 : (0:ℝ) ≤ q1 0 0 := hf.q1n 0 0
  have n1 : (0:ℝ) ≤ q1 0 1 := hf.q1n 0 1
  have n2 : (0:ℝ) ≤ q1 0 2 := hf.q1n 0 2
  have n3 : (0:ℝ) ≤ q1 0 3 := hf.q1n 0 3
  have n4 : (0:ℝ) ≤ q1 0 4 := hf.q1n 0 4
  have n5 : (0:ℝ) ≤ q1 1 4 := hf.q1n 1 4
  have n6 : (0:ℝ) ≤ q1 2 4 := hf.q1n 2 4
  have n7 : (0:ℝ) ≤ q1 3 3 := hf.q1n 3 3
  have n8 : (0:ℝ) ≤ q1 3 4 := hf.q1n 3 4
  have n9 : (0:ℝ) ≤ q1 4 3 := hf.q1n 4 3
  have n10 : (0:ℝ) ≤ q1 4 4 := hf.q1n 4 4
  have n11 : (0:ℝ) ≤ q2 0 0 := hf.q2n 0 0
  have n12 : (0:ℝ) ≤ q2 1 0 := hf.q2n 1 0
  have n13 : (0:ℝ) ≤ q2 2 0 := hf.q2n 2 0
  have n14 : (0:ℝ) ≤ q2 3 0 := hf.q2n 3 0
  have n15 : (0:ℝ) ≤ q2 4 0 := hf.q2n 4 0
  have z16 : t1 0 0 = 0 := hf.t1z 0
  have z17 : t1 0 1 = 0 := hf.t1z 1
  have z18 : t1 0 2 = 0 := hf.t1z 2
  have z19 : t1 0 3 = 0 := hf.t1z 3
  have z20 : t1 0 4 = 0 := hf.t1z 4
  have z21 : t2 0 0 = 0 := hf.t2z 0
  have z22 : t2 1 0 = 0 := hf.t2z 1
  have z23 : t2 2 0 = 0 := hf.t2z 2
  have z24 : t2 3 0 = 0 := hf.t2z 3
  have z25 : t2 4 0 = 0 := hf.t2z 4
  have e : Obj6 mu l = (5/8:ℝ) * l 0 0 + (1/24:ℝ) * l 0 1 + (1/48:ℝ) * l 1 0 + (5/16:ℝ) * l 1 1 := by
    simp [Obj6, mu, Fin.sum_univ_two]; ring
  rw [e]
  linear_combination (1631/7200:ℝ) * c0 + (1031/86400:ℝ) * c1 + (997/86400:ℝ) * c3 + (731/7200:ℝ) * c4 + (47/4800:ℝ) * c5 + (197/14400:ℝ) * c7 + (281/7200:ℝ) * c8 + (113/28800:ℝ) * c9 + (563/28800:ℝ) * c11 + (7/900:ℝ) * c12 + (169/7200:ℝ) * c15 + (1/32:ℝ) * c19 + (3037/28800:ℝ) * c20 + (173/21600:ℝ) * c21 + (997/86400:ℝ) * c23 + (1237/28800:ℝ) * c24 + (169/28800:ℝ) * c25 + (197/14400:ℝ) * c27 + (337/28800:ℝ) * c28 + (563/28800:ℝ) * c31 + (1/64:ℝ) * c35 + (1/64:ℝ) * c39 + (703/14400:ℝ) * c40 + (37/17280:ℝ) * c41 + (997/86400:ℝ) * c43 + (253/14400:ℝ) * c44 + (197/14400:ℝ) * c47 + (1/256:ℝ) * c50 + (3/256:ℝ) * c51 + (1/128:ℝ) * c55 + (1/128:ℝ) * c59 + (1703/86400:ℝ) * c60 + (997/86400:ℝ) * c63 + (7/3600:ℝ) * c64 + (37/17280:ℝ) * c66 + (997/86400:ℝ) * c67 + (31/172800:ℝ) * c70 + (1319/172800:ℝ) * c71 + (1/256:ℝ) * c75 + (1/256:ℝ) * c79 + (731/57600:ℝ) * c82 + (1069/57600:ℝ) * c83 + (43/21600:ℝ) * c84 + (331/172800:ℝ) * c86 + (3/256:ℝ) * c87 + (1/128:ℝ) * c91 + (1/256:ℝ) * c95 + (1/256:ℝ) * c99 + (169/3600:ℝ) * c104 + (113/14400:ℝ) * c108 + (1/32:ℝ) * c109 + (113/28800:ℝ) * c112 + (1/128:ℝ) * c113 + (1/64:ℝ) * c114 + (1/128:ℝ) * c117 + (161/21600:ℝ) * c118 + (1/128:ℝ) * c119 + (997/86400:ℝ) * c120 + (197/14400:ℝ) * c121 + (1/128:ℝ) * c122 + (1/128:ℝ) * c123 + (1/128:ℝ) * c124 + (997/86400:ℝ) * n0 + (197/14400:ℝ) * n1 + (563/28800:ℝ) * n2 + (169/7200:ℝ) * n3 + (563/7200:ℝ) * n4 + (1/64:ℝ) * n5 + (1/128:ℝ) * n6 + (613/172800:ℝ) * n7 + (1/256:ℝ) * n8 + (1/256:ℝ) * n9 + (1/256:ℝ) * n10 + (169/3600:ℝ) * n11 + (563/14400:ℝ) * n12 + (197/7200:ℝ) * n13 + (997/43200:ℝ) * n14 + (1051/21600:ℝ) * n15 + (1/2:ℝ) * z16 + (1/4:ℝ) * z17 + (1/8:ℝ) * z18 + (1/16:ℝ) * z19 + (1/16:ℝ) * z20 + (1/2:ℝ) * z21 + (1/4:ℝ) * z22 + (1/8:ℝ) * z23 + (1/16:ℝ) * z24 + (1/16:ℝ) * z25
noncomputable def p6_mono_l : Fin 2 → Fin 2 → ℝ := ![![(-43/640:ℝ), (1193/3200:ℝ)], ![(-151/3200:ℝ), (2153/3200:ℝ)]]
noncomputable def p6_mono_q1 : G 2 → G 2 → ℝ := ![![(0:ℝ), (0:ℝ), (0:ℝ), (0:ℝ), (0:ℝ)], ![(3/10:ℝ), (3/10:ℝ), (3/10:ℝ), (3/50:ℝ), (0:ℝ)], ![(3/5:ℝ), (3/5:ℝ), (8/25:ℝ), (3/50:ℝ), (0:ℝ)], ![(9/10:ℝ), (31/50:ℝ), (8/25:ℝ), (3/50:ℝ), (0:ℝ)], ![(1:ℝ), (16/25:ℝ), (8/25:ℝ), (3/50:ℝ), (0:ℝ)]]
noncomputable def p6_mono_q2 : G 2 → G 2 → ℝ := ![![(0:ℝ), (11/50:ℝ), (11/25:ℝ), (33/50:ℝ), (1:ℝ)], ![(0:ℝ), (11/50:ℝ), (11/25:ℝ), (4/5:ℝ), (1:ℝ)], ![(0:ℝ), (11/50:ℝ), (29/50:ℝ), (47/50:ℝ), (1:ℝ)], ![(0:ℝ), (8/25:ℝ), (17/25:ℝ), (47/50:ℝ), (1:ℝ)], ![(0:ℝ), (9/25:ℝ), (17/25:ℝ), (47/50:ℝ), (1:ℝ)]]
noncomputable def p6_mono_t1 : G 2 → G 2 → ℝ := ![![(0:ℝ), (0:ℝ), (0:ℝ), (0:ℝ), (0:ℝ)], ![(-7761/204800:ℝ), (633/51200:ℝ), (0:ℝ), (0:ℝ), (15071/25600:ℝ)], ![(-881/102400:ℝ), (0:ℝ), (-151/6400:ℝ), (1769/6400:ℝ), (6459/12800:ℝ)], ![(-183/3200:ℝ), (7207/25600:ℝ), (0:ℝ), (0:ℝ), (2153/6400:ℝ)], ![(-151/3200:ℝ), (133/320:ℝ), (0:ℝ), (0:ℝ), (0:ℝ)]]
noncomputable def p6_mono_t2 : G 2 → G 2 → ℝ := ![![(0:ℝ), (21521/204800:ℝ), (5427/20480:ℝ), (1223/2048:ℝ), (6459/5120:ℝ)], ![(0:ℝ), (0:ℝ), (2353/25600:ℝ), (703/2560:ℝ), (0:ℝ)], ![(0:ℝ), (5487/51200:ℝ), (0:ℝ), (0:ℝ), (0:ℝ)], ![(0:ℝ), (0:ℝ), (2747/12800:ℝ), (1769/6400:ℝ), (0:ℝ)], ![(0:ℝ), (0:ℝ), (49/128:ℝ), (1961/3200:ℝ), (2153/3200:ℝ)]]
set_option maxHeartbeats 4000000 in
theorem p6_mono_feas : Feas6 2 v1 v2 p6_mono_l p6_mono_q1 p6_mono_q2 p6_mono_t1 p6_mono_t2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j a b
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> norm_num [p6_mono_l, p6_mono_q1, p6_mono_q2, p6_mono_t1, p6_mono_t2, v1, v2, up, down]
  · intro a b; fin_cases a <;> fin_cases b <;> norm_num [p6_mono_l, p6_mono_q1, p6_mono_q2, p6_mono_t1, p6_mono_t2, v1, v2, up, down]
  · intro a b; fin_cases a <;> fin_cases b <;> norm_num [p6_mono_l, p6_mono_q1, p6_mono_q2, p6_mono_t1, p6_mono_t2, v1, v2, up, down]
  · intro a b; fin_cases a <;> fin_cases b <;> norm_num [p6_mono_l, p6_mono_q1, p6_mono_q2, p6_mono_t1, p6_mono_t2, v1, v2, up, down]
  · intro b; fin_cases b <;> norm_num [p6_mono_l, p6_mono_q1, p6_mono_q2, p6_mono_t1, p6_mono_t2, v1, v2, up, down]
  · intro a; fin_cases a <;> norm_num [p6_mono_l, p6_mono_q1, p6_mono_q2, p6_mono_t1, p6_mono_t2, v1, v2, up, down]
theorem p6_mono_isMono : Mono p6_mono_q1 p6_mono_q2 := by
  refine mono_of_steps ?_ ?_
  all_goals (intro a b h; fin_cases a <;> fin_cases b <;> first | (exfalso; simp at h; done) | norm_num [p6_mono_q1, p6_mono_q2])
theorem p6_mono_value : Obj6 mu p6_mono_l = (117/640:ℝ) := by
  norm_num [Obj6, mu, p6_mono_l, Fin.sum_univ_two]
set_option maxHeartbeats 4000000 in
theorem p6_mono_bound (l : Fin 2 → Fin 2 → ℝ) (q1 q2 t1 t2 : G 2 → G 2 → ℝ)
    (hf : Feas6 2 v1 v2 l q1 q2 t1 t2) (hm : Mono q1 q2) : Obj6 mu l ≤ (117/640:ℝ) := by
  have c0 : (1:ℝ) * l 0 0 + (-2:ℝ) * t1 0 0 + (1:ℝ) * t1 1 0 + (-2:ℝ) * t2 0 0 + (1:ℝ) * t2 0 1 ≤ 0 := by
    have h := hf.ic 0 0 0 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c1 : (1:ℝ) * l 0 1 + (-2:ℝ) * t1 0 0 + (1:ℝ) * t1 1 0 + (-2:ℝ) * t2 0 0 + (-2:ℝ) * q2 0 1 + (2:ℝ) * q2 0 0 + (1:ℝ) * t2 0 1 ≤ 0 := by
    have h := hf.ic 0 1 0 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c3 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 0 0 + (-1:ℝ) * q1 1 0 + (1:ℝ) * q1 0 0 + (1:ℝ) * t1 1 0 + (-2:ℝ) * t2 0 0 + (-2:ℝ) * q2 0 1 + (2:ℝ) * q2 0 0 + (1:ℝ) * t2 0 1 ≤ 0 := by
    have h := hf.ic 1 1 0 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c4 : (1:ℝ) * l 0 0 + (-2:ℝ) * t1 0 1 + (1:ℝ) * t1 1 1 + (-2:ℝ) * t2 0 1 + (1:ℝ) * t2 0 2 ≤ 0 := by
    have h := hf.ic 0 0 0 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c5 : (1:ℝ) * l 0 1 + (-2:ℝ) * t1 0 1 + (1:ℝ) * t1 1 1 + (-2:ℝ) * t2 0 1 + (-2:ℝ) * q2 0 2 + (2:ℝ) * q2 0 1 + (1:ℝ) * t2 0 2 ≤ 0 := by
    have h := hf.ic 0 1 0 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c7 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 0 1 + (-1:ℝ) * q1 1 1 + (1:ℝ) * q1 0 1 + (1:ℝ) * t1 1 1 + (-2:ℝ) * t2 0 1 + (-2:ℝ) * q2 0 2 + (2:ℝ) * q2 0 1 + (1:ℝ) * t2 0 2 ≤ 0 := by
    have h := hf.ic 1 1 0 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c8 : (1:ℝ) * l 0 0 + (-2:ℝ) * t1 0 2 + (1:ℝ) * t1 1 2 + (-2:ℝ) * t2 0 2 + (1:ℝ) * t2 0 3 ≤ 0 := by
    have h := hf.ic 0 0 0 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c9 : (1:ℝ) * l 0 1 + (-2:ℝ) * t1 0 2 + (1:ℝ) * t1 1 2 + (-2:ℝ) * t2 0 2 + (-2:ℝ) * q2 0 3 + (2:ℝ) * q2 0 2 + (1:ℝ) * t2 0 3 ≤ 0 := by
    have h := hf.ic 0 1 0 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c11 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 0 2 + (-1:ℝ) * q1 1 2 + (1:ℝ) * q1 0 2 + (1:ℝ) * t1 1 2 + (-2:ℝ) * t2 0 2 + (-2:ℝ) * q2 0 3 + (2:ℝ) * q2 0 2 + (1:ℝ) * t2 0 3 ≤ 0 := by
    have h := hf.ic 1 1 0 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c12 : (1:ℝ) * l 0 0 + (-2:ℝ) * t1 0 3 + (1:ℝ) * t1 1 3 + (-2:ℝ) * t2 0 3 + (1:ℝ) * t2 0 4 ≤ 0 := by
    have h := hf.ic 0 0 0 3
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c15 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 0 3 + (-1:ℝ) * q1 1 3 + (1:ℝ) * q1 0 3 + (1:ℝ) * t1 1 3 + (-2:ℝ) * t2 0 3 + (-2:ℝ) * q2 0 4 + (2:ℝ) * q2 0 3 + (1:ℝ) * t2 0 4 ≤ 0 := by
    have h := hf.ic 1 1 0 3
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c19 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 0 4 + (-1:ℝ) * q1 1 4 + (1:ℝ) * q1 0 4 + (1:ℝ) * t1 1 4 + (-1:ℝ) * t2 0 4 ≤ 0 := by
    have h := hf.ic 1 1 0 4
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c20 : (1:ℝ) * l 0 0 + (-2:ℝ) * t1 1 0 + (1:ℝ) * t1 2 0 + (-2:ℝ) * t2 1 0 + (1:ℝ) * t2 1 1 ≤ 0 := by
    have h := hf.ic 0 0 1 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c21 : (1:ℝ) * l 0 1 + (-2:ℝ) * t1 1 0 + (1:ℝ) * t1 2 0 + (-2:ℝ) * t2 1 0 + (-2:ℝ) * q2 1 1 + (2:ℝ) * q2 1 0 + (1:ℝ) * t2 1 1 ≤ 0 := by
    have h := hf.ic 0 1 1 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c23 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 1 0 + (-1:ℝ) * q1 2 0 + (1:ℝ) * q1 1 0 + (1:ℝ) * t1 2 0 + (-2:ℝ) * t2 1 0 + (-2:ℝ) * q2 1 1 + (2:ℝ) * q2 1 0 + (1:ℝ) * t2 1 1 ≤ 0 := by
    have h := hf.ic 1 1 1 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c24 : (1:ℝ) * l 0 0 + (-2:ℝ) * t1 1 1 + (1:ℝ) * t1 2 1 + (-2:ℝ) * t2 1 1 + (1:ℝ) * t2 1 2 ≤ 0 := by
    have h := hf.ic 0 0 1 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c25 : (1:ℝ) * l 0 1 + (-2:ℝ) * t1 1 1 + (1:ℝ) * t1 2 1 + (-2:ℝ) * t2 1 1 + (-2:ℝ) * q2 1 2 + (2:ℝ) * q2 1 1 + (1:ℝ) * t2 1 2 ≤ 0 := by
    have h := hf.ic 0 1 1 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c27 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 1 1 + (-1:ℝ) * q1 2 1 + (1:ℝ) * q1 1 1 + (1:ℝ) * t1 2 1 + (-2:ℝ) * t2 1 1 + (-2:ℝ) * q2 1 2 + (2:ℝ) * q2 1 1 + (1:ℝ) * t2 1 2 ≤ 0 := by
    have h := hf.ic 1 1 1 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c28 : (1:ℝ) * l 0 0 + (-2:ℝ) * t1 1 2 + (1:ℝ) * t1 2 2 + (-2:ℝ) * t2 1 2 + (1:ℝ) * t2 1 3 ≤ 0 := by
    have h := hf.ic 0 0 1 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c30 : (1:ℝ) * l 1 0 + (-2:ℝ) * t1 1 2 + (-1:ℝ) * q1 2 2 + (1:ℝ) * q1 1 2 + (1:ℝ) * t1 2 2 + (-2:ℝ) * t2 1 2 + (1:ℝ) * t2 1 3 ≤ 0 := by
    have h := hf.ic 1 0 1 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c31 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 1 2 + (-1:ℝ) * q1 2 2 + (1:ℝ) * q1 1 2 + (1:ℝ) * t1 2 2 + (-2:ℝ) * t2 1 2 + (-2:ℝ) * q2 1 3 + (2:ℝ) * q2 1 2 + (1:ℝ) * t2 1 3 ≤ 0 := by
    have h := hf.ic 1 1 1 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c35 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 1 3 + (-1:ℝ) * q1 2 3 + (1:ℝ) * q1 1 3 + (1:ℝ) * t1 2 3 + (-2:ℝ) * t2 1 3 + (-2:ℝ) * q2 1 4 + (2:ℝ) * q2 1 3 + (1:ℝ) * t2 1 4 ≤ 0 := by
    have h := hf.ic 1 1 1 3
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c39 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 1 4 + (-1:ℝ) * q1 2 4 + (1:ℝ) * q1 1 4 + (1:ℝ) * t1 2 4 + (-1:ℝ) * t2 1 4 ≤ 0 := by
    have h := hf.ic 1 1 1 4
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c40 : (1:ℝ) * l 0 0 + (-2:ℝ) * t1 2 0 + (1:ℝ) * t1 3 0 + (-2:ℝ) * t2 2 0 + (1:ℝ) * t2 2 1 ≤ 0 := by
    have h := hf.ic 0 0 2 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c41 : (1:ℝ) * l 0 1 + (-2:ℝ) * t1 2 0 + (1:ℝ) * t1 3 0 + (-2:ℝ) * t2 2 0 + (-2:ℝ) * q2 2 1 + (2:ℝ) * q2 2 0 + (1:ℝ) * t2 2 1 ≤ 0 := by
    have h := hf.ic 0 1 2 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c43 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 2 0 + (-1:ℝ) * q1 3 0 + (1:ℝ) * q1 2 0 + (1:ℝ) * t1 3 0 + (-2:ℝ) * t2 2 0 + (-2:ℝ) * q2 2 1 + (2:ℝ) * q2 2 0 + (1:ℝ) * t2 2 1 ≤ 0 := by
    have h := hf.ic 1 1 2 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c44 : (1:ℝ) * l 0 0 + (-2:ℝ) * t1 2 1 + (1:ℝ) * t1 3 1 + (-2:ℝ) * t2 2 1 + (1:ℝ) * t2 2 2 ≤ 0 := by
    have h := hf.ic 0 0 2 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c46 : (1:ℝ) * l 1 0 + (-2:ℝ) * t1 2 1 + (-1:ℝ) * q1 3 1 + (1:ℝ) * q1 2 1 + (1:ℝ) * t1 3 1 + (-2:ℝ) * t2 2 1 + (1:ℝ) * t2 2 2 ≤ 0 := by
    have h := hf.ic 1 0 2 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c47 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 2 1 + (-1:ℝ) * q1 3 1 + (1:ℝ) * q1 2 1 + (1:ℝ) * t1 3 1 + (-2:ℝ) * t2 2 1 + (-2:ℝ) * q2 2 2 + (2:ℝ) * q2 2 1 + (1:ℝ) * t2 2 2 ≤ 0 := by
    have h := hf.ic 1 1 2 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c50 : (1:ℝ) * l 1 0 + (-2:ℝ) * t1 2 2 + (-1:ℝ) * q1 3 2 + (1:ℝ) * q1 2 2 + (1:ℝ) * t1 3 2 + (-2:ℝ) * t2 2 2 + (1:ℝ) * t2 2 3 ≤ 0 := by
    have h := hf.ic 1 0 2 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c51 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 2 2 + (-1:ℝ) * q1 3 2 + (1:ℝ) * q1 2 2 + (1:ℝ) * t1 3 2 + (-2:ℝ) * t2 2 2 + (-2:ℝ) * q2 2 3 + (2:ℝ) * q2 2 2 + (1:ℝ) * t2 2 3 ≤ 0 := by
    have h := hf.ic 1 1 2 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c55 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 2 3 + (-1:ℝ) * q1 3 3 + (1:ℝ) * q1 2 3 + (1:ℝ) * t1 3 3 + (-2:ℝ) * t2 2 3 + (-2:ℝ) * q2 2 4 + (2:ℝ) * q2 2 3 + (1:ℝ) * t2 2 4 ≤ 0 := by
    have h := hf.ic 1 1 2 3
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c59 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 2 4 + (-1:ℝ) * q1 3 4 + (1:ℝ) * q1 2 4 + (1:ℝ) * t1 3 4 + (-1:ℝ) * t2 2 4 ≤ 0 := by
    have h := hf.ic 1 1 2 4
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c60 : (1:ℝ) * l 0 0 + (-2:ℝ) * t1 3 0 + (1:ℝ) * t1 4 0 + (-2:ℝ) * t2 3 0 + (1:ℝ) * t2 3 1 ≤ 0 := by
    have h := hf.ic 0 0 3 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c63 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 3 0 + (-1:ℝ) * q1 4 0 + (1:ℝ) * q1 3 0 + (1:ℝ) * t1 4 0 + (-2:ℝ) * t2 3 0 + (-2:ℝ) * q2 3 1 + (2:ℝ) * q2 3 0 + (1:ℝ) * t2 3 1 ≤ 0 := by
    have h := hf.ic 1 1 3 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c64 : (1:ℝ) * l 0 0 + (-2:ℝ) * t1 3 1 + (1:ℝ) * t1 4 1 + (-2:ℝ) * t2 3 1 + (1:ℝ) * t2 3 2 ≤ 0 := by
    have h := hf.ic 0 0 3 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c66 : (1:ℝ) * l 1 0 + (-2:ℝ) * t1 3 1 + (-1:ℝ) * q1 4 1 + (1:ℝ) * q1 3 1 + (1:ℝ) * t1 4 1 + (-2:ℝ) * t2 3 1 + (1:ℝ) * t2 3 2 ≤ 0 := by
    have h := hf.ic 1 0 3 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c67 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 3 1 + (-1:ℝ) * q1 4 1 + (1:ℝ) * q1 3 1 + (1:ℝ) * t1 4 1 + (-2:ℝ) * t2 3 1 + (-2:ℝ) * q2 3 2 + (2:ℝ) * q2 3 1 + (1:ℝ) * t2 3 2 ≤ 0 := by
    have h := hf.ic 1 1 3 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c71 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 3 2 + (-1:ℝ) * q1 4 2 + (1:ℝ) * q1 3 2 + (1:ℝ) * t1 4 2 + (-2:ℝ) * t2 3 2 + (-2:ℝ) * q2 3 3 + (2:ℝ) * q2 3 2 + (1:ℝ) * t2 3 3 ≤ 0 := by
    have h := hf.ic 1 1 3 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c75 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 3 3 + (-1:ℝ) * q1 4 3 + (1:ℝ) * q1 3 3 + (1:ℝ) * t1 4 3 + (-2:ℝ) * t2 3 3 + (-2:ℝ) * q2 3 4 + (2:ℝ) * q2 3 3 + (1:ℝ) * t2 3 4 ≤ 0 := by
    have h := hf.ic 1 1 3 3
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c79 : (1:ℝ) * l 1 1 + (-2:ℝ) * t1 3 4 + (-1:ℝ) * q1 4 4 + (1:ℝ) * q1 3 4 + (1:ℝ) * t1 4 4 + (-1:ℝ) * t2 3 4 ≤ 0 := by
    have h := hf.ic 1 1 3 4
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c82 : (1:ℝ) * l 1 0 + (-1:ℝ) * t1 4 0 + (-2:ℝ) * t2 4 0 + (1:ℝ) * t2 4 1 ≤ 0 := by
    have h := hf.ic 1 0 4 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c83 : (1:ℝ) * l 1 1 + (-1:ℝ) * t1 4 0 + (-2:ℝ) * t2 4 0 + (-2:ℝ) * q2 4 1 + (2:ℝ) * q2 4 0 + (1:ℝ) * t2 4 1 ≤ 0 := by
    have h := hf.ic 1 1 4 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c87 : (1:ℝ) * l 1 1 + (-1:ℝ) * t1 4 1 + (-2:ℝ) * t2 4 1 + (-2:ℝ) * q2 4 2 + (2:ℝ) * q2 4 1 + (1:ℝ) * t2 4 2 ≤ 0 := by
    have h := hf.ic 1 1 4 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c91 : (1:ℝ) * l 1 1 + (-1:ℝ) * t1 4 2 + (-2:ℝ) * t2 4 2 + (-2:ℝ) * q2 4 3 + (2:ℝ) * q2 4 2 + (1:ℝ) * t2 4 3 ≤ 0 := by
    have h := hf.ic 1 1 4 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c95 : (1:ℝ) * l 1 1 + (-1:ℝ) * t1 4 3 + (-2:ℝ) * t2 4 3 + (-2:ℝ) * q2 4 4 + (2:ℝ) * q2 4 3 + (1:ℝ) * t2 4 4 ≤ 0 := by
    have h := hf.ic 1 1 4 3
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c99 : (1:ℝ) * l 1 1 + (-1:ℝ) * t1 4 4 + (-1:ℝ) * t2 4 4 ≤ 0 := by
    have h := hf.ic 1 1 4 4
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c104 : (1:ℝ) * q1 0 4 + (1:ℝ) * q2 0 4 ≤ 1 := by
    have h := hf.cap 0 4
    linarith
  have c109 : (1:ℝ) * q1 1 4 + (1:ℝ) * q2 1 4 ≤ 1 := by
    have h := hf.cap 1 4
    linarith
  have c113 : (1:ℝ) * q1 2 3 + (1:ℝ) * q2 2 3 ≤ 1 := by
    have h := hf.cap 2 3
    linarith
  have c114 : (1:ℝ) * q1 2 4 + (1:ℝ) * q2 2 4 ≤ 1 := by
    have h := hf.cap 2 4
    linarith
  have c117 : (1:ℝ) * q1 3 2 + (1:ℝ) * q2 3 2 ≤ 1 := by
    have h := hf.cap 3 2
    linarith
  have c118 : (1:ℝ) * q1 3 3 + (1:ℝ) * q2 3 3 ≤ 1 := by
    have h := hf.cap 3 3
    linarith
  have c119 : (1:ℝ) * q1 3 4 + (1:ℝ) * q2 3 4 ≤ 1 := by
    have h := hf.cap 3 4
    linarith
  have c120 : (1:ℝ) * q1 4 0 + (1:ℝ) * q2 4 0 ≤ 1 := by
    have h := hf.cap 4 0
    linarith
  have c121 : (1:ℝ) * q1 4 1 + (1:ℝ) * q2 4 1 ≤ 1 := by
    have h := hf.cap 4 1
    linarith
  have c122 : (1:ℝ) * q1 4 2 + (1:ℝ) * q2 4 2 ≤ 1 := by
    have h := hf.cap 4 2
    linarith
  have c123 : (1:ℝ) * q1 4 3 + (1:ℝ) * q2 4 3 ≤ 1 := by
    have h := hf.cap 4 3
    linarith
  have c124 : (1:ℝ) * q1 4 4 + (1:ℝ) * q2 4 4 ≤ 1 := by
    have h := hf.cap 4 4
    linarith
  have c133 : (1:ℝ) * q1 1 3 + (-1:ℝ) * q1 2 3 ≤ 0 := by
    have h := hm.1 1 2 3 (by decide)
    linarith
  have c137 : (1:ℝ) * q1 2 2 + (-1:ℝ) * q1 3 2 ≤ 0 := by
    have h := hm.1 2 3 2 (by decide)
    linarith
  have c138 : (1:ℝ) * q1 2 3 + (-1:ℝ) * q1 3 3 ≤ 0 := by
    have h := hm.1 2 3 3 (by decide)
    linarith
  have c142 : (1:ℝ) * q1 3 2 + (-1:ℝ) * q1 4 2 ≤ 0 := by
    have h := hm.1 3 4 2 (by decide)
    linarith
  have c143 : (1:ℝ) * q1 3 3 + (-1:ℝ) * q1 4 3 ≤ 0 := by
    have h := hm.1 3 4 3 (by decide)
    linarith
  have c144 : (1:ℝ) * q1 3 4 + (-1:ℝ) * q1 4 4 ≤ 0 := by
    have h := hm.1 3 4 4 (by decide)
    linarith
  have n0 : (0:ℝ) ≤ q1 0 0 := hf.q1n 0 0
  have n1 : (0:ℝ) ≤ q1 0 1 := hf.q1n 0 1
  have n2 : (0:ℝ) ≤ q1 0 2 := hf.q1n 0 2
  have n3 : (0:ℝ) ≤ q1 0 3 := hf.q1n 0 3
  have n4 : (0:ℝ) ≤ q1 0 4 := hf.q1n 0 4
  have n5 : (0:ℝ) ≤ q1 1 4 := hf.q1n 1 4
  have n6 : (0:ℝ) ≤ q1 2 4 := hf.q1n 2 4
  have n7 : (0:ℝ) ≤ q1 3 4 := hf.q1n 3 4
  have n8 : (0:ℝ) ≤ q2 0 0 := hf.q2n 0 0
  have n9 : (0:ℝ) ≤ q2 1 0 := hf.q2n 1 0
  have n10 : (0:ℝ) ≤ q2 2 0 := hf.q2n 2 0
  have n11 : (0:ℝ) ≤ q2 3 0 := hf.q2n 3 0
  have n12 : (0:ℝ) ≤ q2 4 0 := hf.q2n 4 0
  have z13 : t1 0 0 = 0 := hf.t1z 0
  have z14 : t1 0 1 = 0 := hf.t1z 1
  have z15 : t1 0 2 = 0 := hf.t1z 2
  have z16 : t1 0 3 = 0 := hf.t1z 3
  have z17 : t1 0 4 = 0 := hf.t1z 4
  have z18 : t2 0 0 = 0 := hf.t2z 0
  have z19 : t2 1 0 = 0 := hf.t2z 1
  have z20 : t2 2 0 = 0 := hf.t2z 2
  have z21 : t2 3 0 = 0 := hf.t2z 3
  have z22 : t2 4 0 = 0 := hf.t2z 4
  have e : Obj6 mu l = (5/8:ℝ) * l 0 0 + (1/24:ℝ) * l 0 1 + (1/48:ℝ) * l 1 0 + (5/16:ℝ) * l 1 1 := by
    simp [Obj6, mu, Fin.sum_univ_two]; ring
  rw [e]
  linear_combination (647/2880:ℝ) * c0 + (29/1920:ℝ) * c1 + (59/5760:ℝ) * c3 + (287/2880:ℝ) * c4 + (17/1440:ℝ) * c5 + (13/960:ℝ) * c7 + (107/2880:ℝ) * c8 + (7/1440:ℝ) * c9 + (59/2880:ℝ) * c11 + (17/2880:ℝ) * c12 + (73/2880:ℝ) * c15 + (1/32:ℝ) * c19 + (7/64:ℝ) * c20 + (31/5760:ℝ) * c21 + (59/5760:ℝ) * c23 + (3/64:ℝ) * c24 + (1/480:ℝ) * c25 + (13/960:ℝ) * c27 + (31/2880:ℝ) * c28 + (7/1440:ℝ) * c30 + (1/64:ℝ) * c31 + (1/64:ℝ) * c35 + (1/64:ℝ) * c39 + (287/5760:ℝ) * c40 + (7/2880:ℝ) * c41 + (59/5760:ℝ) * c43 + (17/960:ℝ) * c44 + (1/1152:ℝ) * c46 + (73/5760:ℝ) * c47 + (17/5760:ℝ) * c50 + (73/5760:ℝ) * c51 + (1/128:ℝ) * c55 + (1/128:ℝ) * c59 + (121/5760:ℝ) * c60 + (59/5760:ℝ) * c63 + (1/480:ℝ) * c64 + (19/5760:ℝ) * c66 + (59/5760:ℝ) * c67 + (1/128:ℝ) * c71 + (1/256:ℝ) * c75 + (1/256:ℝ) * c79 + (17/1920:ℝ) * c82 + (43/1920:ℝ) * c83 + (1/64:ℝ) * c87 + (1/128:ℝ) * c91 + (1/256:ℝ) * c95 + (1/256:ℝ) * c99 + (73/1440:ℝ) * c104 + (1/32:ℝ) * c109 + (7/720:ℝ) * c113 + (1/64:ℝ) * c114 + (7/1440:ℝ) * c117 + (1/128:ℝ) * c118 + (1/128:ℝ) * c119 + (59/5760:ℝ) * c120 + (13/960:ℝ) * c121 + (1/64:ℝ) * c122 + (1/128:ℝ) * c123 + (1/128:ℝ) * c124 + (7/720:ℝ) * c133 + (7/1440:ℝ) * c137 + (1/128:ℝ) * c138 + (1/128:ℝ) * c142 + (1/256:ℝ) * c143 + (1/256:ℝ) * c144 + (59/5760:ℝ) * n0 + (13/960:ℝ) * n1 + (59/2880:ℝ) * n2 + (73/2880:ℝ) * n3 + (59/720:ℝ) * n4 + (1/64:ℝ) * n5 + (1/128:ℝ) * n6 + (1/128:ℝ) * n7 + (73/1440:ℝ) * n8 + (1/32:ℝ) * n9 + (73/2880:ℝ) * n10 + (59/2880:ℝ) * n11 + (317/5760:ℝ) * n12 + (1/2:ℝ) * z13 + (1/4:ℝ) * z14 + (1/8:ℝ) * z15 + (1/16:ℝ) * z16 + (1/16:ℝ) * z17 + (1/2:ℝ) * z18 + (1/4:ℝ) * z19 + (1/8:ℝ) * z20 + (1/16:ℝ) * z21 + (1/16:ℝ) * z22
noncomputable def p19_free_l : Fin 2 → Fin 2 → ℝ := ![![(-4/9:ℝ), (4/9:ℝ)], ![(-4/9:ℝ), (8/9:ℝ)]]
noncomputable def p19_free_q1 : G 2 → G 2 → ℝ := ![![(2/9:ℝ), (2/9:ℝ), (2/9:ℝ), (0:ℝ), (0:ℝ)], ![(4/9:ℝ), (4/9:ℝ), (2/9:ℝ), (0:ℝ), (0:ℝ)], ![(2/3:ℝ), (4/9:ℝ), (1/9:ℝ), (0:ℝ), (0:ℝ)], ![(2/3:ℝ), (1/3:ℝ), (0:ℝ), (0:ℝ), (0:ℝ)], ![(2/3:ℝ), (1/3:ℝ), (0:ℝ), (0:ℝ), (0:ℝ)]]
noncomputable def p19_free_q2 : G 2 → G 2 → ℝ := ![![(2/9:ℝ), (4/9:ℝ), (2/3:ℝ), (1:ℝ), (1:ℝ)], ![(2/9:ℝ), (4/9:ℝ), (7/9:ℝ), (1:ℝ), (1:ℝ)], ![(2/9:ℝ), (5/9:ℝ), (8/9:ℝ), (1:ℝ), (1:ℝ)], ![(1/3:ℝ), (2/3:ℝ), (1:ℝ), (1:ℝ), (1:ℝ)], ![(1/3:ℝ), (2/3:ℝ), (1:ℝ), (1:ℝ), (1:ℝ)]]
noncomputable def p19_free_X : G 2 → G 2 → ℝ := ![![(4/9:ℝ), (4/9:ℝ), (4/9:ℝ), (4/9:ℝ), (-8/9:ℝ)], ![(4/9:ℝ), (4/9:ℝ), (4/9:ℝ), (0:ℝ), (-8/9:ℝ)], ![(4/9:ℝ), (4/9:ℝ), (2/9:ℝ), (-4/9:ℝ), (-8/9:ℝ)], ![(4/9:ℝ), (2/9:ℝ), (2/9:ℝ), (-8/9:ℝ), (-8/9:ℝ)], ![(4/9:ℝ), (4/9:ℝ), (4/9:ℝ), (-8/9:ℝ), (-8/9:ℝ)]]
set_option maxHeartbeats 4000000 in
theorem p19_free_feas : Feas19 2 v1 v2 p19_free_l p19_free_X p19_free_q1 p19_free_q2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j a b
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> norm_num [p19_free_l, p19_free_X, p19_free_q1, p19_free_q2, v1, v2, up, down]
  · intro a b; fin_cases a <;> fin_cases b <;> norm_num [p19_free_l, p19_free_X, p19_free_q1, p19_free_q2, v1, v2, up, down]
  · intro a b; fin_cases a <;> fin_cases b <;> norm_num [p19_free_l, p19_free_X, p19_free_q1, p19_free_q2, v1, v2, up, down]
  · intro a b; fin_cases a <;> fin_cases b <;> norm_num [p19_free_l, p19_free_X, p19_free_q1, p19_free_q2, v1, v2, up, down]
theorem p19_free_value : Obj19 2 mu p19_free_l p19_free_X = (583/1728:ℝ) := by
  have e : ∀ f : G 2 → ℝ, ∑ a, f a = f 0 + f 1 + f 2 + f 3 + f 4 := fun f => Fin.sum_univ_five f
  simp only [Obj19, e, Fin.sum_univ_two]
  norm_num [mu, rho, p19_free_l, p19_free_X]
set_option maxHeartbeats 4000000 in
theorem p19_free_bound (l : Fin 2 → Fin 2 → ℝ) (X q1 q2 : G 2 → G 2 → ℝ)
    (hf : Feas19 2 v1 v2 l X q1 q2) : Obj19 2 mu l X ≤ (583/1728:ℝ) := by
  have c0 : (1:ℝ) * l 0 0 + (1:ℝ) * X 0 0 ≤ 0 := by
    have h := hf.ic 0 0 0 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c1 : (1:ℝ) * l 0 1 + (1:ℝ) * X 0 0 + (-4:ℝ) * q2 0 0 ≤ 0 := by
    have h := hf.ic 0 1 0 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c3 : (1:ℝ) * l 1 1 + (1:ℝ) * X 0 0 + (-2:ℝ) * q1 0 0 + (-4:ℝ) * q2 0 0 ≤ 0 := by
    have h := hf.ic 1 1 0 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c4 : (1:ℝ) * l 0 0 + (1:ℝ) * X 0 1 ≤ 0 := by
    have h := hf.ic 0 0 0 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c5 : (1:ℝ) * l 0 1 + (1:ℝ) * X 0 1 + (-4:ℝ) * q2 0 1 + (4:ℝ) * q2 0 0 ≤ 0 := by
    have h := hf.ic 0 1 0 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c7 : (1:ℝ) * l 1 1 + (1:ℝ) * X 0 1 + (-2:ℝ) * q1 0 1 + (-4:ℝ) * q2 0 1 + (4:ℝ) * q2 0 0 ≤ 0 := by
    have h := hf.ic 1 1 0 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c8 : (1:ℝ) * l 0 0 + (1:ℝ) * X 0 2 ≤ 0 := by
    have h := hf.ic 0 0 0 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c9 : (1:ℝ) * l 0 1 + (1:ℝ) * X 0 2 + (-4:ℝ) * q2 0 2 + (4:ℝ) * q2 0 1 ≤ 0 := by
    have h := hf.ic 0 1 0 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c11 : (1:ℝ) * l 1 1 + (1:ℝ) * X 0 2 + (-2:ℝ) * q1 0 2 + (-4:ℝ) * q2 0 2 + (4:ℝ) * q2 0 1 ≤ 0 := by
    have h := hf.ic 1 1 0 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c12 : (1:ℝ) * l 0 0 + (1:ℝ) * X 0 3 ≤ 0 := by
    have h := hf.ic 0 0 0 3
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c15 : (1:ℝ) * l 1 1 + (1:ℝ) * X 0 3 + (-2:ℝ) * q1 0 3 + (-4:ℝ) * q2 0 3 + (4:ℝ) * q2 0 2 ≤ 0 := by
    have h := hf.ic 1 1 0 3
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c19 : (1:ℝ) * l 1 1 + (1:ℝ) * X 0 4 + (-2:ℝ) * q1 0 4 + (-2:ℝ) * q2 0 4 + (2:ℝ) * q2 0 3 ≤ 0 := by
    have h := hf.ic 1 1 0 4
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c20 : (1:ℝ) * l 0 0 + (1:ℝ) * X 1 0 ≤ 0 := by
    have h := hf.ic 0 0 1 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c21 : (1:ℝ) * l 0 1 + (1:ℝ) * X 1 0 + (-4:ℝ) * q2 1 0 ≤ 0 := by
    have h := hf.ic 0 1 1 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c23 : (1:ℝ) * l 1 1 + (1:ℝ) * X 1 0 + (-2:ℝ) * q1 1 0 + (2:ℝ) * q1 0 0 + (-4:ℝ) * q2 1 0 ≤ 0 := by
    have h := hf.ic 1 1 1 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c24 : (1:ℝ) * l 0 0 + (1:ℝ) * X 1 1 ≤ 0 := by
    have h := hf.ic 0 0 1 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c25 : (1:ℝ) * l 0 1 + (1:ℝ) * X 1 1 + (-4:ℝ) * q2 1 1 + (4:ℝ) * q2 1 0 ≤ 0 := by
    have h := hf.ic 0 1 1 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c27 : (1:ℝ) * l 1 1 + (1:ℝ) * X 1 1 + (-2:ℝ) * q1 1 1 + (2:ℝ) * q1 0 1 + (-4:ℝ) * q2 1 1 + (4:ℝ) * q2 1 0 ≤ 0 := by
    have h := hf.ic 1 1 1 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c28 : (1:ℝ) * l 0 0 + (1:ℝ) * X 1 2 ≤ 0 := by
    have h := hf.ic 0 0 1 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c30 : (1:ℝ) * l 1 0 + (1:ℝ) * X 1 2 + (-2:ℝ) * q1 1 2 + (2:ℝ) * q1 0 2 ≤ 0 := by
    have h := hf.ic 1 0 1 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c31 : (1:ℝ) * l 1 1 + (1:ℝ) * X 1 2 + (-2:ℝ) * q1 1 2 + (2:ℝ) * q1 0 2 + (-4:ℝ) * q2 1 2 + (4:ℝ) * q2 1 1 ≤ 0 := by
    have h := hf.ic 1 1 1 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c35 : (1:ℝ) * l 1 1 + (1:ℝ) * X 1 3 + (-2:ℝ) * q1 1 3 + (2:ℝ) * q1 0 3 + (-4:ℝ) * q2 1 3 + (4:ℝ) * q2 1 2 ≤ 0 := by
    have h := hf.ic 1 1 1 3
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c39 : (1:ℝ) * l 1 1 + (1:ℝ) * X 1 4 + (-2:ℝ) * q1 1 4 + (2:ℝ) * q1 0 4 + (-2:ℝ) * q2 1 4 + (2:ℝ) * q2 1 3 ≤ 0 := by
    have h := hf.ic 1 1 1 4
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c40 : (1:ℝ) * l 0 0 + (1:ℝ) * X 2 0 ≤ 0 := by
    have h := hf.ic 0 0 2 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c43 : (1:ℝ) * l 1 1 + (1:ℝ) * X 2 0 + (-2:ℝ) * q1 2 0 + (2:ℝ) * q1 1 0 + (-4:ℝ) * q2 2 0 ≤ 0 := by
    have h := hf.ic 1 1 2 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c44 : (1:ℝ) * l 0 0 + (1:ℝ) * X 2 1 ≤ 0 := by
    have h := hf.ic 0 0 2 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c46 : (1:ℝ) * l 1 0 + (1:ℝ) * X 2 1 + (-2:ℝ) * q1 2 1 + (2:ℝ) * q1 1 1 ≤ 0 := by
    have h := hf.ic 1 0 2 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c47 : (1:ℝ) * l 1 1 + (1:ℝ) * X 2 1 + (-2:ℝ) * q1 2 1 + (2:ℝ) * q1 1 1 + (-4:ℝ) * q2 2 1 + (4:ℝ) * q2 2 0 ≤ 0 := by
    have h := hf.ic 1 1 2 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c50 : (1:ℝ) * l 1 0 + (1:ℝ) * X 2 2 + (-2:ℝ) * q1 2 2 + (2:ℝ) * q1 1 2 ≤ 0 := by
    have h := hf.ic 1 0 2 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c51 : (1:ℝ) * l 1 1 + (1:ℝ) * X 2 2 + (-2:ℝ) * q1 2 2 + (2:ℝ) * q1 1 2 + (-4:ℝ) * q2 2 2 + (4:ℝ) * q2 2 1 ≤ 0 := by
    have h := hf.ic 1 1 2 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c55 : (1:ℝ) * l 1 1 + (1:ℝ) * X 2 3 + (-2:ℝ) * q1 2 3 + (2:ℝ) * q1 1 3 + (-4:ℝ) * q2 2 3 + (4:ℝ) * q2 2 2 ≤ 0 := by
    have h := hf.ic 1 1 2 3
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c59 : (1:ℝ) * l 1 1 + (1:ℝ) * X 2 4 + (-2:ℝ) * q1 2 4 + (2:ℝ) * q1 1 4 + (-2:ℝ) * q2 2 4 + (2:ℝ) * q2 2 3 ≤ 0 := by
    have h := hf.ic 1 1 2 4
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c60 : (1:ℝ) * l 0 0 + (1:ℝ) * X 3 0 ≤ 0 := by
    have h := hf.ic 0 0 3 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c63 : (1:ℝ) * l 1 1 + (1:ℝ) * X 3 0 + (-2:ℝ) * q1 3 0 + (2:ℝ) * q1 2 0 + (-4:ℝ) * q2 3 0 ≤ 0 := by
    have h := hf.ic 1 1 3 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c66 : (1:ℝ) * l 1 0 + (1:ℝ) * X 3 1 + (-2:ℝ) * q1 3 1 + (2:ℝ) * q1 2 1 ≤ 0 := by
    have h := hf.ic 1 0 3 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c67 : (1:ℝ) * l 1 1 + (1:ℝ) * X 3 1 + (-2:ℝ) * q1 3 1 + (2:ℝ) * q1 2 1 + (-4:ℝ) * q2 3 1 + (4:ℝ) * q2 3 0 ≤ 0 := by
    have h := hf.ic 1 1 3 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c70 : (1:ℝ) * l 1 0 + (1:ℝ) * X 3 2 + (-2:ℝ) * q1 3 2 + (2:ℝ) * q1 2 2 ≤ 0 := by
    have h := hf.ic 1 0 3 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c71 : (1:ℝ) * l 1 1 + (1:ℝ) * X 3 2 + (-2:ℝ) * q1 3 2 + (2:ℝ) * q1 2 2 + (-4:ℝ) * q2 3 2 + (4:ℝ) * q2 3 1 ≤ 0 := by
    have h := hf.ic 1 1 3 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c75 : (1:ℝ) * l 1 1 + (1:ℝ) * X 3 3 + (-2:ℝ) * q1 3 3 + (2:ℝ) * q1 2 3 + (-4:ℝ) * q2 3 3 + (4:ℝ) * q2 3 2 ≤ 0 := by
    have h := hf.ic 1 1 3 3
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c79 : (1:ℝ) * l 1 1 + (1:ℝ) * X 3 4 + (-2:ℝ) * q1 3 4 + (2:ℝ) * q1 2 4 + (-2:ℝ) * q2 3 4 + (2:ℝ) * q2 3 3 ≤ 0 := by
    have h := hf.ic 1 1 3 4
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c80 : (1:ℝ) * l 0 0 + (1:ℝ) * X 4 0 ≤ 0 := by
    have h := hf.ic 0 0 4 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c83 : (1:ℝ) * l 1 1 + (1:ℝ) * X 4 0 + (-1:ℝ) * q1 4 0 + (1:ℝ) * q1 3 0 + (-4:ℝ) * q2 4 0 ≤ 0 := by
    have h := hf.ic 1 1 4 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c86 : (1:ℝ) * l 1 0 + (1:ℝ) * X 4 1 + (-1:ℝ) * q1 4 1 + (1:ℝ) * q1 3 1 ≤ 0 := by
    have h := hf.ic 1 0 4 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c87 : (1:ℝ) * l 1 1 + (1:ℝ) * X 4 1 + (-1:ℝ) * q1 4 1 + (1:ℝ) * q1 3 1 + (-4:ℝ) * q2 4 1 + (4:ℝ) * q2 4 0 ≤ 0 := by
    have h := hf.ic 1 1 4 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c91 : (1:ℝ) * l 1 1 + (1:ℝ) * X 4 2 + (-1:ℝ) * q1 4 2 + (1:ℝ) * q1 3 2 + (-4:ℝ) * q2 4 2 + (4:ℝ) * q2 4 1 ≤ 0 := by
    have h := hf.ic 1 1 4 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c95 : (1:ℝ) * l 1 1 + (1:ℝ) * X 4 3 + (-1:ℝ) * q1 4 3 + (1:ℝ) * q1 3 3 + (-4:ℝ) * q2 4 3 + (4:ℝ) * q2 4 2 ≤ 0 := by
    have h := hf.ic 1 1 4 3
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c99 : (1:ℝ) * l 1 1 + (1:ℝ) * X 4 4 + (-1:ℝ) * q1 4 4 + (1:ℝ) * q1 3 4 + (-2:ℝ) * q2 4 4 + (2:ℝ) * q2 4 3 ≤ 0 := by
    have h := hf.ic 1 1 4 4
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c103 : (1:ℝ) * q1 0 3 + (1:ℝ) * q2 0 3 ≤ 1 := by
    have h := hf.cap 0 3
    linarith
  have c104 : (1:ℝ) * q1 0 4 + (1:ℝ) * q2 0 4 ≤ 1 := by
    have h := hf.cap 0 4
    linarith
  have c107 : (1:ℝ) * q1 1 2 + (1:ℝ) * q2 1 2 ≤ 1 := by
    have h := hf.cap 1 2
    linarith
  have c108 : (1:ℝ) * q1 1 3 + (1:ℝ) * q2 1 3 ≤ 1 := by
    have h := hf.cap 1 3
    linarith
  have c109 : (1:ℝ) * q1 1 4 + (1:ℝ) * q2 1 4 ≤ 1 := by
    have h := hf.cap 1 4
    linarith
  have c111 : (1:ℝ) * q1 2 1 + (1:ℝ) * q2 2 1 ≤ 1 := by
    have h := hf.cap 2 1
    linarith
  have c112 : (1:ℝ) * q1 2 2 + (1:ℝ) * q2 2 2 ≤ 1 := by
    have h := hf.cap 2 2
    linarith
  have c113 : (1:ℝ) * q1 2 3 + (1:ℝ) * q2 2 3 ≤ 1 := by
    have h := hf.cap 2 3
    linarith
  have c114 : (1:ℝ) * q1 2 4 + (1:ℝ) * q2 2 4 ≤ 1 := by
    have h := hf.cap 2 4
    linarith
  have c115 : (1:ℝ) * q1 3 0 + (1:ℝ) * q2 3 0 ≤ 1 := by
    have h := hf.cap 3 0
    linarith
  have c116 : (1:ℝ) * q1 3 1 + (1:ℝ) * q2 3 1 ≤ 1 := by
    have h := hf.cap 3 1
    linarith
  have c117 : (1:ℝ) * q1 3 2 + (1:ℝ) * q2 3 2 ≤ 1 := by
    have h := hf.cap 3 2
    linarith
  have c118 : (1:ℝ) * q1 3 3 + (1:ℝ) * q2 3 3 ≤ 1 := by
    have h := hf.cap 3 3
    linarith
  have c119 : (1:ℝ) * q1 3 4 + (1:ℝ) * q2 3 4 ≤ 1 := by
    have h := hf.cap 3 4
    linarith
  have c120 : (1:ℝ) * q1 4 0 + (1:ℝ) * q2 4 0 ≤ 1 := by
    have h := hf.cap 4 0
    linarith
  have c121 : (1:ℝ) * q1 4 1 + (1:ℝ) * q2 4 1 ≤ 1 := by
    have h := hf.cap 4 1
    linarith
  have c122 : (1:ℝ) * q1 4 2 + (1:ℝ) * q2 4 2 ≤ 1 := by
    have h := hf.cap 4 2
    linarith
  have c123 : (1:ℝ) * q1 4 3 + (1:ℝ) * q2 4 3 ≤ 1 := by
    have h := hf.cap 4 3
    linarith
  have c124 : (1:ℝ) * q1 4 4 + (1:ℝ) * q2 4 4 ≤ 1 := by
    have h := hf.cap 4 4
    linarith
  have n0 : (0:ℝ) ≤ q1 0 3 := hf.q1n 0 3
  have n1 : (0:ℝ) ≤ q1 0 4 := hf.q1n 0 4
  have n2 : (0:ℝ) ≤ q1 1 3 := hf.q1n 1 3
  have n3 : (0:ℝ) ≤ q1 1 4 := hf.q1n 1 4
  have n4 : (0:ℝ) ≤ q1 2 3 := hf.q1n 2 3
  have n5 : (0:ℝ) ≤ q1 2 4 := hf.q1n 2 4
  have n6 : (0:ℝ) ≤ q1 3 2 := hf.q1n 3 2
  have n7 : (0:ℝ) ≤ q1 3 3 := hf.q1n 3 3
  have n8 : (0:ℝ) ≤ q1 3 4 := hf.q1n 3 4
  have n9 : (0:ℝ) ≤ q1 4 2 := hf.q1n 4 2
  have n10 : (0:ℝ) ≤ q1 4 3 := hf.q1n 4 3
  have n11 : (0:ℝ) ≤ q1 4 4 := hf.q1n 4 4
  have e5 : ∀ f : G 2 → ℝ, ∑ a, f a = f 0 + f 1 + f 2 + f 3 + f 4 := fun f => Fin.sum_univ_five f
  have e : Obj19 2 mu l X = (5/8:ℝ) * l 0 0 + (1/24:ℝ) * l 0 1 + (1/48:ℝ) * l 1 0 + (5/16:ℝ) * l 1 1 + (1/4:ℝ) * X 0 0 + (1/8:ℝ) * X 0 1 + (1/16:ℝ) * X 0 2 + (1/32:ℝ) * X 0 3 + (1/32:ℝ) * X 0 4 + (1/8:ℝ) * X 1 0 + (1/16:ℝ) * X 1 1 + (1/32:ℝ) * X 1 2 + (1/64:ℝ) * X 1 3 + (1/64:ℝ) * X 1 4 + (1/16:ℝ) * X 2 0 + (1/32:ℝ) * X 2 1 + (1/64:ℝ) * X 2 2 + (1/128:ℝ) * X 2 3 + (1/128:ℝ) * X 2 4 + (1/32:ℝ) * X 3 0 + (1/64:ℝ) * X 3 1 + (1/128:ℝ) * X 3 2 + (1/256:ℝ) * X 3 3 + (1/256:ℝ) * X 3 4 + (1/32:ℝ) * X 4 0 + (1/64:ℝ) * X 4 1 + (1/128:ℝ) * X 4 2 + (1/256:ℝ) * X 4 3 + (1/256:ℝ) * X 4 4 := by
    simp only [Obj19, e5, Fin.sum_univ_two]
    norm_num [mu, rho]
    ring
  rw [e]
  linear_combination (1537/6912:ℝ) * c0 + (215/13824:ℝ) * c1 + (167/13824:ℝ) * c3 + (673/6912:ℝ) * c4 + (13/1152:ℝ) * c5 + (113/6912:ℝ) * c7 + (241/6912:ℝ) * c8 + (65/6912:ℝ) * c9 + (7/384:ℝ) * c11 + (25/6912:ℝ) * c12 + (191/6912:ℝ) * c15 + (1/32:ℝ) * c19 + (83/768:ℝ) * c20 + (67/13824:ℝ) * c21 + (167/13824:ℝ) * c23 + (35/768:ℝ) * c24 + (1/1728:ℝ) * c25 + (113/6912:ℝ) * c27 + (5/384:ℝ) * c28 + (1/768:ℝ) * c30 + (13/768:ℝ) * c31 + (1/64:ℝ) * c35 + (1/64:ℝ) * c39 + (697/13824:ℝ) * c40 + (167/13824:ℝ) * c43 + (103/6912:ℝ) * c44 + (59/13824:ℝ) * c46 + (167/13824:ℝ) * c47 + (1/256:ℝ) * c50 + (3/256:ℝ) * c51 + (1/128:ℝ) * c55 + (1/128:ℝ) * c59 + (265/13824:ℝ) * c60 + (167/13824:ℝ) * c63 + (157/27648:ℝ) * c66 + (275/27648:ℝ) * c67 + (49/27648:ℝ) * c70 + (167/27648:ℝ) * c71 + (1/256:ℝ) * c75 + (1/256:ℝ) * c79 + (1/64:ℝ) * c80 + (1/64:ℝ) * c83 + (1/256:ℝ) * c86 + (3/256:ℝ) * c87 + (1/128:ℝ) * c91 + (1/256:ℝ) * c95 + (1/256:ℝ) * c99 + (83/1728:ℝ) * c103 + (1/16:ℝ) * c104 + (1/192:ℝ) * c107 + (1/32:ℝ) * c108 + (1/32:ℝ) * c109 + (5/3456:ℝ) * c111 + (1/64:ℝ) * c112 + (1/64:ℝ) * c113 + (1/64:ℝ) * c114 + (59/6912:ℝ) * c115 + (1/64:ℝ) * c116 + (59/6912:ℝ) * c117 + (1/128:ℝ) * c118 + (1/128:ℝ) * c119 + (1/64:ℝ) * c120 + (1/64:ℝ) * c121 + (1/64:ℝ) * c122 + (1/128:ℝ) * c123 + (1/128:ℝ) * c124 + (83/3456:ℝ) * n0 + (1/32:ℝ) * n1 + (1/64:ℝ) * n2 + (1/64:ℝ) * n3 + (1/128:ℝ) * n4 + (1/128:ℝ) * n5 + (5/6912:ℝ) * n6 + (1/256:ℝ) * n7 + (1/256:ℝ) * n8 + (1/128:ℝ) * n9 + (1/256:ℝ) * n10 + (1/256:ℝ) * n11
noncomputable def p19_mono_l : Fin 2 → Fin 2 → ℝ := ![![(-300/341:ℝ), (0:ℝ)], ![(-300/341:ℝ), (12/31:ℝ)]]
noncomputable def p19_mono_q1 : G 2 → G 2 → ℝ := ![![(6/31:ℝ), (6/31:ℝ), (50/341:ℝ), (0:ℝ), (0:ℝ)], ![(12/31:ℝ), (12/31:ℝ), (50/341:ℝ), (0:ℝ), (0:ℝ)], ![(18/31:ℝ), (12/31:ℝ), (50/341:ℝ), (0:ℝ), (0:ℝ)], ![(212/341:ℝ), (12/31:ℝ), (50/341:ℝ), (0:ℝ), (0:ℝ)], ![(240/341:ℝ), (12/31:ℝ), (50/341:ℝ), (0:ℝ), (0:ℝ)]]
noncomputable def p19_mono_q2 : G 2 → G 2 → ℝ := ![![(75/341:ℝ), (150/341:ℝ), (233/341:ℝ), (1:ℝ), (1:ℝ)], ![(75/341:ℝ), (150/341:ℝ), (258/341:ℝ), (1:ℝ), (1:ℝ)], ![(75/341:ℝ), (183/341:ℝ), (291/341:ℝ), (1:ℝ), (1:ℝ)], ![(101/341:ℝ), (19/31:ℝ), (291/341:ℝ), (1:ℝ), (1:ℝ)], ![(101/341:ℝ), (19/31:ℝ), (291/341:ℝ), (1:ℝ), (1:ℝ)]]
noncomputable def p19_mono_X : G 2 → G 2 → ℝ := ![![(300/341:ℝ), (300/341:ℝ), (300/341:ℝ), (300/341:ℝ), (-12/31:ℝ)], ![(300/341:ℝ), (300/341:ℝ), (300/341:ℝ), (200/341:ℝ), (-12/31:ℝ)], ![(300/341:ℝ), (300/341:ℝ), (300/341:ℝ), (68/341:ℝ), (-12/31:ℝ)], ![(300/341:ℝ), (300/341:ℝ), (196/341:ℝ), (68/341:ℝ), (-12/31:ℝ)], ![(300/341:ℝ), (300/341:ℝ), (196/341:ℝ), (68/341:ℝ), (-12/31:ℝ)]]
set_option maxHeartbeats 4000000 in
theorem p19_mono_feas : Feas19 2 v1 v2 p19_mono_l p19_mono_X p19_mono_q1 p19_mono_q2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j a b
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> norm_num [p19_mono_l, p19_mono_X, p19_mono_q1, p19_mono_q2, v1, v2, up, down]
  · intro a b; fin_cases a <;> fin_cases b <;> norm_num [p19_mono_l, p19_mono_X, p19_mono_q1, p19_mono_q2, v1, v2, up, down]
  · intro a b; fin_cases a <;> fin_cases b <;> norm_num [p19_mono_l, p19_mono_X, p19_mono_q1, p19_mono_q2, v1, v2, up, down]
  · intro a b; fin_cases a <;> fin_cases b <;> norm_num [p19_mono_l, p19_mono_X, p19_mono_q1, p19_mono_q2, v1, v2, up, down]
theorem p19_mono_isMono : Mono p19_mono_q1 p19_mono_q2 := by
  refine mono_of_steps ?_ ?_
  all_goals (intro a b h; fin_cases a <;> fin_cases b <;> first | (exfalso; simp at h; done) | norm_num [p19_mono_q1, p19_mono_q2])
theorem p19_mono_value : Obj19 2 mu p19_mono_l p19_mono_X = (1819/5456:ℝ) := by
  have e : ∀ f : G 2 → ℝ, ∑ a, f a = f 0 + f 1 + f 2 + f 3 + f 4 := fun f => Fin.sum_univ_five f
  simp only [Obj19, e, Fin.sum_univ_two]
  norm_num [mu, rho, p19_mono_l, p19_mono_X]
set_option maxHeartbeats 4000000 in
theorem p19_mono_bound (l : Fin 2 → Fin 2 → ℝ) (X q1 q2 : G 2 → G 2 → ℝ)
    (hf : Feas19 2 v1 v2 l X q1 q2) (hm : Mono q1 q2) : Obj19 2 mu l X ≤ (1819/5456:ℝ) := by
  have c0 : (1:ℝ) * l 0 0 + (1:ℝ) * X 0 0 ≤ 0 := by
    have h := hf.ic 0 0 0 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c1 : (1:ℝ) * l 0 1 + (1:ℝ) * X 0 0 + (-4:ℝ) * q2 0 0 ≤ 0 := by
    have h := hf.ic 0 1 0 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c3 : (1:ℝ) * l 1 1 + (1:ℝ) * X 0 0 + (-2:ℝ) * q1 0 0 + (-4:ℝ) * q2 0 0 ≤ 0 := by
    have h := hf.ic 1 1 0 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c4 : (1:ℝ) * l 0 0 + (1:ℝ) * X 0 1 ≤ 0 := by
    have h := hf.ic 0 0 0 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c5 : (1:ℝ) * l 0 1 + (1:ℝ) * X 0 1 + (-4:ℝ) * q2 0 1 + (4:ℝ) * q2 0 0 ≤ 0 := by
    have h := hf.ic 0 1 0 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c7 : (1:ℝ) * l 1 1 + (1:ℝ) * X 0 1 + (-2:ℝ) * q1 0 1 + (-4:ℝ) * q2 0 1 + (4:ℝ) * q2 0 0 ≤ 0 := by
    have h := hf.ic 1 1 0 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c8 : (1:ℝ) * l 0 0 + (1:ℝ) * X 0 2 ≤ 0 := by
    have h := hf.ic 0 0 0 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c11 : (1:ℝ) * l 1 1 + (1:ℝ) * X 0 2 + (-2:ℝ) * q1 0 2 + (-4:ℝ) * q2 0 2 + (4:ℝ) * q2 0 1 ≤ 0 := by
    have h := hf.ic 1 1 0 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c12 : (1:ℝ) * l 0 0 + (1:ℝ) * X 0 3 ≤ 0 := by
    have h := hf.ic 0 0 0 3
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c14 : (1:ℝ) * l 1 0 + (1:ℝ) * X 0 3 + (-2:ℝ) * q1 0 3 ≤ 0 := by
    have h := hf.ic 1 0 0 3
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c15 : (1:ℝ) * l 1 1 + (1:ℝ) * X 0 3 + (-2:ℝ) * q1 0 3 + (-4:ℝ) * q2 0 3 + (4:ℝ) * q2 0 2 ≤ 0 := by
    have h := hf.ic 1 1 0 3
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c19 : (1:ℝ) * l 1 1 + (1:ℝ) * X 0 4 + (-2:ℝ) * q1 0 4 + (-2:ℝ) * q2 0 4 + (2:ℝ) * q2 0 3 ≤ 0 := by
    have h := hf.ic 1 1 0 4
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c20 : (1:ℝ) * l 0 0 + (1:ℝ) * X 1 0 ≤ 0 := by
    have h := hf.ic 0 0 1 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c21 : (1:ℝ) * l 0 1 + (1:ℝ) * X 1 0 + (-4:ℝ) * q2 1 0 ≤ 0 := by
    have h := hf.ic 0 1 1 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c23 : (1:ℝ) * l 1 1 + (1:ℝ) * X 1 0 + (-2:ℝ) * q1 1 0 + (2:ℝ) * q1 0 0 + (-4:ℝ) * q2 1 0 ≤ 0 := by
    have h := hf.ic 1 1 1 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c24 : (1:ℝ) * l 0 0 + (1:ℝ) * X 1 1 ≤ 0 := by
    have h := hf.ic 0 0 1 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c25 : (1:ℝ) * l 0 1 + (1:ℝ) * X 1 1 + (-4:ℝ) * q2 1 1 + (4:ℝ) * q2 1 0 ≤ 0 := by
    have h := hf.ic 0 1 1 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c27 : (1:ℝ) * l 1 1 + (1:ℝ) * X 1 1 + (-2:ℝ) * q1 1 1 + (2:ℝ) * q1 0 1 + (-4:ℝ) * q2 1 1 + (4:ℝ) * q2 1 0 ≤ 0 := by
    have h := hf.ic 1 1 1 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c28 : (1:ℝ) * l 0 0 + (1:ℝ) * X 1 2 ≤ 0 := by
    have h := hf.ic 0 0 1 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c30 : (1:ℝ) * l 1 0 + (1:ℝ) * X 1 2 + (-2:ℝ) * q1 1 2 + (2:ℝ) * q1 0 2 ≤ 0 := by
    have h := hf.ic 1 0 1 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c31 : (1:ℝ) * l 1 1 + (1:ℝ) * X 1 2 + (-2:ℝ) * q1 1 2 + (2:ℝ) * q1 0 2 + (-4:ℝ) * q2 1 2 + (4:ℝ) * q2 1 1 ≤ 0 := by
    have h := hf.ic 1 1 1 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c35 : (1:ℝ) * l 1 1 + (1:ℝ) * X 1 3 + (-2:ℝ) * q1 1 3 + (2:ℝ) * q1 0 3 + (-4:ℝ) * q2 1 3 + (4:ℝ) * q2 1 2 ≤ 0 := by
    have h := hf.ic 1 1 1 3
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c39 : (1:ℝ) * l 1 1 + (1:ℝ) * X 1 4 + (-2:ℝ) * q1 1 4 + (2:ℝ) * q1 0 4 + (-2:ℝ) * q2 1 4 + (2:ℝ) * q2 1 3 ≤ 0 := by
    have h := hf.ic 1 1 1 4
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c40 : (1:ℝ) * l 0 0 + (1:ℝ) * X 2 0 ≤ 0 := by
    have h := hf.ic 0 0 2 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c41 : (1:ℝ) * l 0 1 + (1:ℝ) * X 2 0 + (-4:ℝ) * q2 2 0 ≤ 0 := by
    have h := hf.ic 0 1 2 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c43 : (1:ℝ) * l 1 1 + (1:ℝ) * X 2 0 + (-2:ℝ) * q1 2 0 + (2:ℝ) * q1 1 0 + (-4:ℝ) * q2 2 0 ≤ 0 := by
    have h := hf.ic 1 1 2 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c44 : (1:ℝ) * l 0 0 + (1:ℝ) * X 2 1 ≤ 0 := by
    have h := hf.ic 0 0 2 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c47 : (1:ℝ) * l 1 1 + (1:ℝ) * X 2 1 + (-2:ℝ) * q1 2 1 + (2:ℝ) * q1 1 1 + (-4:ℝ) * q2 2 1 + (4:ℝ) * q2 2 0 ≤ 0 := by
    have h := hf.ic 1 1 2 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c50 : (1:ℝ) * l 1 0 + (1:ℝ) * X 2 2 + (-2:ℝ) * q1 2 2 + (2:ℝ) * q1 1 2 ≤ 0 := by
    have h := hf.ic 1 0 2 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c51 : (1:ℝ) * l 1 1 + (1:ℝ) * X 2 2 + (-2:ℝ) * q1 2 2 + (2:ℝ) * q1 1 2 + (-4:ℝ) * q2 2 2 + (4:ℝ) * q2 2 1 ≤ 0 := by
    have h := hf.ic 1 1 2 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c55 : (1:ℝ) * l 1 1 + (1:ℝ) * X 2 3 + (-2:ℝ) * q1 2 3 + (2:ℝ) * q1 1 3 + (-4:ℝ) * q2 2 3 + (4:ℝ) * q2 2 2 ≤ 0 := by
    have h := hf.ic 1 1 2 3
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c59 : (1:ℝ) * l 1 1 + (1:ℝ) * X 2 4 + (-2:ℝ) * q1 2 4 + (2:ℝ) * q1 1 4 + (-2:ℝ) * q2 2 4 + (2:ℝ) * q2 2 3 ≤ 0 := by
    have h := hf.ic 1 1 2 4
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c60 : (1:ℝ) * l 0 0 + (1:ℝ) * X 3 0 ≤ 0 := by
    have h := hf.ic 0 0 3 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c63 : (1:ℝ) * l 1 1 + (1:ℝ) * X 3 0 + (-2:ℝ) * q1 3 0 + (2:ℝ) * q1 2 0 + (-4:ℝ) * q2 3 0 ≤ 0 := by
    have h := hf.ic 1 1 3 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c64 : (1:ℝ) * l 0 0 + (1:ℝ) * X 3 1 ≤ 0 := by
    have h := hf.ic 0 0 3 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c66 : (1:ℝ) * l 1 0 + (1:ℝ) * X 3 1 + (-2:ℝ) * q1 3 1 + (2:ℝ) * q1 2 1 ≤ 0 := by
    have h := hf.ic 1 0 3 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c67 : (1:ℝ) * l 1 1 + (1:ℝ) * X 3 1 + (-2:ℝ) * q1 3 1 + (2:ℝ) * q1 2 1 + (-4:ℝ) * q2 3 1 + (4:ℝ) * q2 3 0 ≤ 0 := by
    have h := hf.ic 1 1 3 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c71 : (1:ℝ) * l 1 1 + (1:ℝ) * X 3 2 + (-2:ℝ) * q1 3 2 + (2:ℝ) * q1 2 2 + (-4:ℝ) * q2 3 2 + (4:ℝ) * q2 3 1 ≤ 0 := by
    have h := hf.ic 1 1 3 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c75 : (1:ℝ) * l 1 1 + (1:ℝ) * X 3 3 + (-2:ℝ) * q1 3 3 + (2:ℝ) * q1 2 3 + (-4:ℝ) * q2 3 3 + (4:ℝ) * q2 3 2 ≤ 0 := by
    have h := hf.ic 1 1 3 3
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c79 : (1:ℝ) * l 1 1 + (1:ℝ) * X 3 4 + (-2:ℝ) * q1 3 4 + (2:ℝ) * q1 2 4 + (-2:ℝ) * q2 3 4 + (2:ℝ) * q2 3 3 ≤ 0 := by
    have h := hf.ic 1 1 3 4
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c80 : (1:ℝ) * l 0 0 + (1:ℝ) * X 4 0 ≤ 0 := by
    have h := hf.ic 0 0 4 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c83 : (1:ℝ) * l 1 1 + (1:ℝ) * X 4 0 + (-1:ℝ) * q1 4 0 + (1:ℝ) * q1 3 0 + (-4:ℝ) * q2 4 0 ≤ 0 := by
    have h := hf.ic 1 1 4 0
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c86 : (1:ℝ) * l 1 0 + (1:ℝ) * X 4 1 + (-1:ℝ) * q1 4 1 + (1:ℝ) * q1 3 1 ≤ 0 := by
    have h := hf.ic 1 0 4 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c87 : (1:ℝ) * l 1 1 + (1:ℝ) * X 4 1 + (-1:ℝ) * q1 4 1 + (1:ℝ) * q1 3 1 + (-4:ℝ) * q2 4 1 + (4:ℝ) * q2 4 0 ≤ 0 := by
    have h := hf.ic 1 1 4 1
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c91 : (1:ℝ) * l 1 1 + (1:ℝ) * X 4 2 + (-1:ℝ) * q1 4 2 + (1:ℝ) * q1 3 2 + (-4:ℝ) * q2 4 2 + (4:ℝ) * q2 4 1 ≤ 0 := by
    have h := hf.ic 1 1 4 2
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c95 : (1:ℝ) * l 1 1 + (1:ℝ) * X 4 3 + (-1:ℝ) * q1 4 3 + (1:ℝ) * q1 3 3 + (-4:ℝ) * q2 4 3 + (4:ℝ) * q2 4 2 ≤ 0 := by
    have h := hf.ic 1 1 4 3
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c99 : (1:ℝ) * l 1 1 + (1:ℝ) * X 4 4 + (-1:ℝ) * q1 4 4 + (1:ℝ) * q1 3 4 + (-2:ℝ) * q2 4 4 + (2:ℝ) * q2 4 3 ≤ 0 := by
    have h := hf.ic 1 1 4 4
    simp [v1, v2, up, down] at h ⊢
    linarith
  have c103 : (1:ℝ) * q1 0 3 + (1:ℝ) * q2 0 3 ≤ 1 := by
    have h := hf.cap 0 3
    linarith
  have c104 : (1:ℝ) * q1 0 4 + (1:ℝ) * q2 0 4 ≤ 1 := by
    have h := hf.cap 0 4
    linarith
  have c108 : (1:ℝ) * q1 1 3 + (1:ℝ) * q2 1 3 ≤ 1 := by
    have h := hf.cap 1 3
    linarith
  have c109 : (1:ℝ) * q1 1 4 + (1:ℝ) * q2 1 4 ≤ 1 := by
    have h := hf.cap 1 4
    linarith
  have c112 : (1:ℝ) * q1 2 2 + (1:ℝ) * q2 2 2 ≤ 1 := by
    have h := hf.cap 2 2
    linarith
  have c113 : (1:ℝ) * q1 2 3 + (1:ℝ) * q2 2 3 ≤ 1 := by
    have h := hf.cap 2 3
    linarith
  have c114 : (1:ℝ) * q1 2 4 + (1:ℝ) * q2 2 4 ≤ 1 := by
    have h := hf.cap 2 4
    linarith
  have c116 : (1:ℝ) * q1 3 1 + (1:ℝ) * q2 3 1 ≤ 1 := by
    have h := hf.cap 3 1
    linarith
  have c117 : (1:ℝ) * q1 3 2 + (1:ℝ) * q2 3 2 ≤ 1 := by
    have h := hf.cap 3 2
    linarith
  have c119 : (1:ℝ) * q1 3 4 + (1:ℝ) * q2 3 4 ≤ 1 := by
    have h := hf.cap 3 4
    linarith
  have c120 : (1:ℝ) * q1 4 0 + (1:ℝ) * q2 4 0 ≤ 1 := by
    have h := hf.cap 4 0
    linarith
  have c121 : (1:ℝ) * q1 4 1 + (1:ℝ) * q2 4 1 ≤ 1 := by
    have h := hf.cap 4 1
    linarith
  have c122 : (1:ℝ) * q1 4 2 + (1:ℝ) * q2 4 2 ≤ 1 := by
    have h := hf.cap 4 2
    linarith
  have c123 : (1:ℝ) * q1 4 3 + (1:ℝ) * q2 4 3 ≤ 1 := by
    have h := hf.cap 4 3
    linarith
  have c124 : (1:ℝ) * q1 4 4 + (1:ℝ) * q2 4 4 ≤ 1 := by
    have h := hf.cap 4 4
    linarith
  have c131 : (1:ℝ) * q1 1 1 + (-1:ℝ) * q1 2 1 ≤ 0 := by
    have h := hm.1 1 2 1 (by decide)
    linarith
  have c132 : (1:ℝ) * q1 1 2 + (-1:ℝ) * q1 2 2 ≤ 0 := by
    have h := hm.1 1 2 2 (by decide)
    linarith
  have c133 : (1:ℝ) * q1 1 3 + (-1:ℝ) * q1 2 3 ≤ 0 := by
    have h := hm.1 1 2 3 (by decide)
    linarith
  have c137 : (1:ℝ) * q1 2 2 + (-1:ℝ) * q1 3 2 ≤ 0 := by
    have h := hm.1 2 3 2 (by decide)
    linarith
  have c141 : (1:ℝ) * q1 3 1 + (-1:ℝ) * q1 4 1 ≤ 0 := by
    have h := hm.1 3 4 1 (by decide)
    linarith
  have c142 : (1:ℝ) * q1 3 2 + (-1:ℝ) * q1 4 2 ≤ 0 := by
    have h := hm.1 3 4 2 (by decide)
    linarith
  have c143 : (1:ℝ) * q1 3 3 + (-1:ℝ) * q1 4 3 ≤ 0 := by
    have h := hm.1 3 4 3 (by decide)
    linarith
  have c144 : (1:ℝ) * q1 3 4 + (-1:ℝ) * q1 4 4 ≤ 0 := by
    have h := hm.1 3 4 4 (by decide)
    linarith
  have c152 : (1:ℝ) * q2 1 3 + (-1:ℝ) * q2 1 4 ≤ 0 := by
    have h := hm.2 1 3 4 (by decide)
    linarith
  have c160 : (1:ℝ) * q2 3 3 + (-1:ℝ) * q2 3 4 ≤ 0 := by
    have h := hm.2 3 3 4 (by decide)
    linarith
  have n0 : (0:ℝ) ≤ q1 0 3 := hf.q1n 0 3
  have n1 : (0:ℝ) ≤ q1 0 4 := hf.q1n 0 4
  have n2 : (0:ℝ) ≤ q1 1 4 := hf.q1n 1 4
  have n3 : (0:ℝ) ≤ q1 2 4 := hf.q1n 2 4
  have n4 : (0:ℝ) ≤ q1 3 4 := hf.q1n 3 4
  have e5 : ∀ f : G 2 → ℝ, ∑ a, f a = f 0 + f 1 + f 2 + f 3 + f 4 := fun f => Fin.sum_univ_five f
  have e : Obj19 2 mu l X = (5/8:ℝ) * l 0 0 + (1/24:ℝ) * l 0 1 + (1/48:ℝ) * l 1 0 + (5/16:ℝ) * l 1 1 + (1/4:ℝ) * X 0 0 + (1/8:ℝ) * X 0 1 + (1/16:ℝ) * X 0 2 + (1/32:ℝ) * X 0 3 + (1/32:ℝ) * X 0 4 + (1/8:ℝ) * X 1 0 + (1/16:ℝ) * X 1 1 + (1/32:ℝ) * X 1 2 + (1/64:ℝ) * X 1 3 + (1/64:ℝ) * X 1 4 + (1/16:ℝ) * X 2 0 + (1/32:ℝ) * X 2 1 + (1/64:ℝ) * X 2 2 + (1/128:ℝ) * X 2 3 + (1/128:ℝ) * X 2 4 + (1/32:ℝ) * X 3 0 + (1/64:ℝ) * X 3 1 + (1/128:ℝ) * X 3 2 + (1/256:ℝ) * X 3 3 + (1/256:ℝ) * X 3 4 + (1/32:ℝ) * X 4 0 + (1/64:ℝ) * X 4 1 + (1/128:ℝ) * X 4 2 + (1/256:ℝ) * X 4 3 + (1/256:ℝ) * X 4 4 := by
    simp only [Obj19, e5, Fin.sum_univ_two]
    norm_num [mu, rho]
    ring
  rw [e]
  linear_combination (3653/16368:ℝ) * c0 + (289/16368:ℝ) * c1 + (25/2728:ℝ) * c3 + (1607/16368:ℝ) * c4 + (401/32736:ℝ) * c5 + (159/10912:ℝ) * c7 + (73/2046:ℝ) * c8 + (439/16368:ℝ) * c11 + (281/65472:ℝ) * c12 + (3/21824:ℝ) * c14 + (439/16368:ℝ) * c15 + (1/32:ℝ) * c19 + (7/64:ℝ) * c20 + (141/21824:ℝ) * c21 + (25/2728:ℝ) * c23 + (3/64:ℝ) * c24 + (23/21824:ℝ) * c25 + (159/10912:ℝ) * c27 + (145/32736:ℝ) * c28 + (733/65472:ℝ) * c30 + (1/64:ℝ) * c31 + (1/64:ℝ) * c35 + (1/64:ℝ) * c39 + (1607/32736:ℝ) * c40 + (139/32736:ℝ) * c41 + (25/2728:ℝ) * c43 + (73/4092:ℝ) * c44 + (439/32736:ℝ) * c47 + (145/65472:ℝ) * c50 + (439/32736:ℝ) * c51 + (1/128:ℝ) * c55 + (1/128:ℝ) * c59 + (241/10912:ℝ) * c60 + (25/2728:ℝ) * c63 + (23/21824:ℝ) * c64 + (59/10912:ℝ) * c66 + (25/2728:ℝ) * c67 + (1/128:ℝ) * c71 + (1/256:ℝ) * c75 + (1/256:ℝ) * c79 + (141/10912:ℝ) * c80 + (25/1364:ℝ) * c83 + (41/21824:ℝ) * c86 + (75/5456:ℝ) * c87 + (1/128:ℝ) * c91 + (1/256:ℝ) * c95 + (1/256:ℝ) * c99 + (733/16368:ℝ) * c103 + (1/16:ℝ) * c104 + (1/128:ℝ) * c108 + (7/128:ℝ) * c109 + (733/32736:ℝ) * c112 + (1/64:ℝ) * c113 + (1/64:ℝ) * c114 + (59/10912:ℝ) * c116 + (1/64:ℝ) * c117 + (1/64:ℝ) * c119 + (25/1364:ℝ) * c120 + (259/10912:ℝ) * c121 + (1/64:ℝ) * c122 + (1/128:ℝ) * c123 + (1/128:ℝ) * c124 + (19/8184:ℝ) * c131 + (733/32736:ℝ) * c132 + (1/128:ℝ) * c133 + (1/64:ℝ) * c137 + (177/21824:ℝ) * c141 + (1/128:ℝ) * c142 + (1/256:ℝ) * c143 + (1/256:ℝ) * c144 + (3/128:ℝ) * c152 + (1/128:ℝ) * c160 + (181/8184:ℝ) * n0 + (1/32:ℝ) * n1 + (5/128:ℝ) * n2 + (1/128:ℝ) * n3 + (1/64:ℝ) * n4

lemma mu_pos : ∀ i j, 0 < mu i j := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [mu]

lemma mu_sum : ∑ i, ∑ j, mu i j = 1 := by norm_num [mu, Fin.sum_univ_two]

/-- Program (6) has an optimal solution, and none of its optimal solutions is monotone. -/
theorem program6_has_no_monotone_solution :
    (∃ l q1 q2 t1 t2, Optimal6 2 v1 v2 mu l q1 q2 t1 t2) ∧
    ∀ l q1 q2 t1 t2, Optimal6 2 v1 v2 mu l q1 q2 t1 t2 → ¬ Mono q1 q2 := by
  constructor
  · exact ⟨_, _, _, _, _, p6_free_feas, fun l q1 q2 t1 t2 h => by
      rw [p6_free_value]; exact p6_free_bound l q1 q2 t1 t2 h⟩
  · intro l q1 q2 t1 t2 h hm
    have h1 := h.2 _ _ _ _ _ p6_free_feas
    have h2 := p6_mono_bound l q1 q2 t1 t2 h.1 hm
    rw [p6_free_value] at h1
    linarith

/-- The dual (19) of program (5) has an optimal solution, and none of them is monotone. -/
theorem program19_has_no_monotone_solution :
    (∃ l X q1 q2, Optimal19 2 v1 v2 mu l X q1 q2) ∧
    ∀ l X q1 q2, Optimal19 2 v1 v2 mu l X q1 q2 → ¬ Mono q1 q2 := by
  constructor
  · exact ⟨_, _, _, _, p19_free_feas, fun l X q1 q2 h => by
      rw [p19_free_value]; exact p19_free_bound l X q1 q2 h⟩
  · intro l X q1 q2 h hm
    have h1 := h.2 _ _ _ _ p19_free_feas
    have h2 := p19_mono_bound l X q1 q2 h.1 hm
    rw [p19_free_value] at h1
    linarith

/-- Nonvacuity: monotone feasible points exist, with the best monotone values. -/
example : Feas6 2 v1 v2 p6_mono_l p6_mono_q1 p6_mono_q2 p6_mono_t1 p6_mono_t2 ∧
    Mono p6_mono_q1 p6_mono_q2 ∧ Obj6 mu p6_mono_l = 117/640 :=
  ⟨p6_mono_feas, p6_mono_isMono, p6_mono_value⟩

example : Feas19 2 v1 v2 p19_mono_l p19_mono_X p19_mono_q1 p19_mono_q2 ∧
    Mono p19_mono_q1 p19_mono_q2 ∧ Obj19 2 mu p19_mono_l p19_mono_X = 1819/5456 :=
  ⟨p19_mono_feas, p19_mono_isMono, p19_mono_value⟩

/-- The conjecture of section 5.4, for two bidders, is false. -/
theorem monotonicity_conjecture_false :
    ¬ ∀ (k : ℕ), 2 ≤ k → ∀ (v1 v2 : Fin 2 → ℝ) (mu : Fin 2 → Fin 2 → ℝ),
      (∀ i, 0 ≤ v1 i) → (∀ i, 0 ≤ v2 i) → (∀ i j, 0 < mu i j) → (∑ i, ∑ j, mu i j = 1) →
      (∃ l q1 q2 t1 t2, Optimal6 k v1 v2 mu l q1 q2 t1 t2 ∧ Mono q1 q2) ∨
      (∃ l X q1 q2, Optimal19 k v1 v2 mu l X q1 q2 ∧ Mono q1 q2) := by
  intro h
  have hv1 : ∀ i, 0 ≤ v1 i := by intro i; fin_cases i <;> norm_num [v1]
  have hv2 : ∀ i, 0 ≤ v2 i := by intro i; fin_cases i <;> norm_num [v2]
  rcases h 2 le_rfl v1 v2 mu hv1 hv2 mu_pos mu_sum with
    ⟨l, q1, q2, t1, t2, ho, hm⟩ | ⟨l, X, q1, q2, ho, hm⟩
  · exact program6_has_no_monotone_solution.2 l q1 q2 t1 t2 ho hm
  · exact program19_has_no_monotone_solution.2 l X q1 q2 ho hm

end BrooksDu

#print axioms BrooksDu.program6_has_no_monotone_solution
#print axioms BrooksDu.program19_has_no_monotone_solution
#print axioms BrooksDu.monotonicity_conjecture_false
